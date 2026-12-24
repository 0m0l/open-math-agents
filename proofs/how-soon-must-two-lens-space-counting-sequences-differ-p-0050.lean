import OMAStatements.S_how_soon_must_two_lens_space_counting_sequences_differ_p_0050
import Mathlib

-- Problem: How soon must two lens-space counting sequences differ?
-- Upstream: formal-conjectures statements/how-soon-must-two-lens-space-counting-sequences-differ-p-0050.lean:0 (declaration OMA.S_how_soon_must_two_lens_space_counting_sequences_differ_p_0050.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace TeamWork
open OMA.S_how_soon_must_two_lens_space_counting_sequences_differ_p_0050

/-! ## Shared definitions (do not change)

`m = (X, -Y)` and `m' = (X', Y')` are two vectors of the lattice `L_q = {(x, y) : q x + y = 0 mod p}`.
`F p q k` counts the points of `L_q` with `x, y ≥ 1`, `x + y = k` (take `x = b`, `y = k - b`);
`F p (-q) k` counts the points `(x, -y)` of `L_q` with `x, y ≥ 1`, `x + y = k`. -/

/-- Normal form `Q = (X, Y, X', Y')` for the modulus `p`. -/
def NF (p X Y X' Y' : ℕ) : Prop :=
  1 ≤ Y ∧ Y ≤ X ∧ 1 ≤ X' ∧ X' ≤ Y' ∧ X' < X ∧ Y < Y' ∧ X * Y' + X' * Y = p ∧
    Nat.Coprime X X' ∧ Nat.Coprime Y Y'

/-- `Q` represents `q`: `(X, -Y)` and `(X', Y')` lie in `L_q`. -/
def Rep (p : ℕ) (q : ZMod p) (X Y X' Y' : ℕ) : Prop :=
  q * (X : ZMod p) - (Y : ZMod p) = 0 ∧ q * (X' : ZMod p) + (Y' : ZMod p) = 0

/-- A state of the Euclid loop, with sign `s` (which will be `1` or `-1`). -/
def St (p : ℕ) (q s : ZMod p) (X Y X' Y' : ℕ) : Prop :=
  1 ≤ X' ∧ X' < X ∧ 1 ≤ Y ∧ Y < Y' ∧ Y < X ∧ X * Y' + X' * Y = p ∧
    Nat.Coprime X X' ∧ Nat.Coprime Y Y' ∧
    q * (X : ZMod p) + s * (Y : ZMod p) = 0 ∧ q * (X' : ZMod p) - s * (Y' : ZMod p) = 0

/-- `a = min δ δ'` with `δ = X - Y`, `δ' = (X / X') * (X' + Y') - δ` (natural subtraction;
under `NF` no subtraction truncates). -/
def aQ (X Y X' Y' : ℕ) : ℕ := min (X - Y) ((X / X') * (X' + Y') - (X - Y))

/-- `b = min ε ε'` with `ε = Y' - X'`, `ε' = (Y' / Y) * (Y + X) - ε`: this is `aQ` of the
transposed form `(Y', X', Y, X)`. -/
def bQ (X Y X' Y' : ℕ) : ℕ := aQ Y' X' Y X

/-- `f` vanishes below `n`, is the indicator of the multiples of `n` on `[n, n + a)`, and at
`n + a` it exceeds that indicator. -/
def Profile (f : ℕ → ℕ) (n a : ℕ) : Prop :=
  (∀ k, k < n → f k = 0) ∧
  (∀ k, n ≤ k → k < n + a → f k = if n ∣ k then 1 else 0) ∧
  (if n ∣ n + a then 2 else 1) ≤ f (n + a)

/-! ## Lemmas that are already proved (use them freely, do not change) -/

lemma F_inv_aux (p k : ℕ) (c c' : ZMod p) (h : c * c' = 1) (b : ℕ) (hb : b ≤ k)
    (hc : (k : ZMod p) + (c' - 1) * (b : ZMod p) = 0) :
    (k : ZMod p) + (c - 1) * ((k - b : ℕ) : ZMod p) = 0 := by
  rw [Nat.cast_sub hb]
  have h2 : c * ((k : ZMod p) + (c' - 1) * (b : ZMod p)) = 0 := by rw [hc, mul_zero]
  linear_combination h2 - (b : ZMod p) * h

/-- `b ↦ k - b`: the count for `c'` equals the count for `c` when `c * c' = 1`. -/
lemma F_inv (p k : ℕ) (c c' : ZMod p) (h : c * c' = 1) : F p c' k = F p c k := by
  unfold F
  apply Finset.card_nbij' (fun b => k - b) (fun b => k - b)
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hb ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    exact ⟨⟨by omega, by omega⟩, F_inv_aux p k c c' h b (by omega) h3⟩
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hb ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    exact ⟨⟨by omega, by omega⟩, F_inv_aux p k c' c (by rw [mul_comm]; exact h) b (by omega) h3⟩
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hb
    dsimp only
    omega
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hb
    dsimp only
    omega

lemma S_inv (p k : ℕ) (q : (ZMod p)ˣ) :
    S p ((q⁻¹ : (ZMod p)ˣ) : ZMod p) k = S p (q : ZMod p) k := by
  unfold S
  have h1 : (q : ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by simp
  have h2 : (-(q : ZMod p)) * (-((q⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by rw [neg_mul_neg]; exact h1
  rw [F_inv p k _ _ h1, F_inv p k _ _ h2]

/-- The target follows from the classification statement. -/
theorem reduction
    (H : ∀ p : ℕ, 3 ≤ p → ∀ q r : (ZMod p)ˣ,
      (∀ k : ℕ, 2 ≤ k → 3 * k ≤ p + 4 → S p q k = S p r k) → r = q ∨ r = q⁻¹) :
    ∀ p : ℕ, 3 ≤ p → ∀ q r : (ZMod p)ˣ, ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ < p →
    S p q ℓ ≠ S p r ℓ → (∀ k : ℕ, 2 ≤ k → k < ℓ → S p q k = S p r k) → 3 * ℓ ≤ p + 4 := by
  intro p hp q r ℓ h2 hlt hne hag
  by_contra hcon
  have hcon' : p + 4 < 3 * ℓ := not_le.mp hcon
  rcases H p hp q r (fun k hk h3 => hag k hk (by omega)) with h | h
  · exact hne (by rw [h])
  · exact hne (by rw [h, S_inv])

/-- Cross lemma (Lemma 5), integer form with explicit floors `c1' = Y1' / Y1`, `c2 = X2 / X2'`. -/
theorem F2' (X1 Y1 X1' Y1' X2 Y2 X2' Y2' c1' c2 : ℤ)
    (hX1 : 0 ≤ X1) (_hX1' : 0 ≤ X1') (_hY2 : 0 ≤ Y2) (hY2' : 0 ≤ Y2')
    (hc1 : 1 ≤ c1') (hc2 : 1 ≤ c2)
    (hfl1 : Y1' < (c1' + 1) * Y1) (hfl2 : X2 < (c2 + 1) * X2')
    (h1 : c1' * (X1 + Y1) - (Y1' - X1') ≤ Y2' - X2')
    (h2 : c2 * (X2' + Y2') - (X2 - Y2) ≤ X1 - Y1)
    (hpos : 0 < X1' + Y2) : False := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hX1, mul_nonneg (sub_nonneg.mpr hc2) hY2']

/-- Visibility (V1): `n' > W` forces `X ≤ 2`. -/
theorem vis_n' (p W X Y X' Y' : ℕ) (hW : p + 2 ≤ 3 * W)
    (hY : 1 ≤ Y) (_hYX : Y ≤ X) (hX' : 1 ≤ X') (_hX'Y' : X' ≤ Y') (hX'X : X' < X) (hYY' : Y < Y')
    (hp : X * Y' + X' * Y = p) (hn : W < X' + Y') : X ≤ 2 := by
  by_contra hcon
  push Not at hcon
  have h3 : 3 ≤ X := hcon
  nlinarith [Nat.mul_le_mul_right Y' h3, Nat.mul_le_mul_left (X - 3) _hX'Y', Nat.mul_le_mul_left X' hY]

/-- Visibility (V3): `n' + δ > W`. -/
theorem vis_delta (p W X Y X' Y' : ℤ) (hW : p + 2 ≤ 3 * W)
    (hp : X * Y' + X' * Y = p) (hn : W < X' + Y' + (X - Y)) :
    (X - 3) * (Y' - 3) + X' * (Y - 3) + 3 * Y ≤ 4 := by
  nlinarith

/-- Lattice coordinates (Lemma 3). -/
theorem coords (p : ℕ) (hp0 : 0 < p) (q : ZMod p) (X Y X' Y' : ℤ) (hp : X * Y' + X' * Y = p)
    (hm : (q * (X : ZMod p) - (Y : ZMod p)) = 0) (hm' : (q * (X' : ZMod p) + (Y' : ZMod p)) = 0)
    (x y : ℤ) (h : (q * (x : ZMod p) + (y : ZMod p)) = 0) :
    ∃ i j : ℤ, x = i * X + j * X' ∧ y = -i * Y + j * Y' := by
  have h1 : ((x * Y' - y * X' : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (x : ZMod p) * hm' - (X' : ZMod p) * h
  have h2 : ((x * Y + y * X : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (X : ZMod p) * h - (x : ZMod p) * hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp0.ne'
  refine ⟨i, j, ?_, ?_⟩
  · have : (p : ℤ) * x = p * (i * X + j * X') := by
      have e1 : (p : ℤ) * (i * X + j * X') = (p * i) * X + (p * j) * X' := by ring
      rw [e1, ← hi, ← hj, ← hp]; ring
    exact mul_left_cancel₀ hpne this
  · have : (p : ℤ) * y = p * (-i * Y + j * Y') := by
      have e1 : (p : ℤ) * (-i * Y + j * Y') = -(p * i) * Y + (p * j) * Y' := by ring
      rw [e1, ← hi, ← hj, ← hp]; ring
    exact mul_left_cancel₀ hpne this

/-- Norm bound in the first quadrant (Lemma 4); use it with `c = X / X'`. -/
theorem normQ1 (X Y X' Y' c : ℤ) (hY : 1 ≤ Y) (hX' : 1 ≤ X') (hY' : 1 ≤ Y')
    (hc1 : 1 ≤ c) (hc : c * X' ≤ X) (hc' : X < (c + 1) * X') (hXY : Y ≤ X) (hX'Y' : X' ≤ Y')
    (i j : ℤ) (hx : 1 ≤ i * X + j * X') (hy : 1 ≤ -i * Y + j * Y') :
    (i = 0 ∧ 1 ≤ j) ∨
    (X' + Y') + (X - Y) ≤ i * (X - Y) + j * (X' + Y') ∨
    (X' + Y') + (c * (X' + Y') - (X - Y)) ≤ i * (X - Y) + j * (X' + Y') := by
  rcases lt_trichotomy i 0 with hi | hi | hi
  · right; right
    have hj : -i * c + 1 ≤ j := by
      by_contra hcon
      push Not at hcon
      have : j ≤ -i * c := by omega
      nlinarith [mul_le_mul_of_nonneg_right this (by omega : (0:ℤ) ≤ X'), mul_le_mul_of_nonneg_left hc (by omega : (0:ℤ) ≤ -i)]
    have hd' : 0 ≤ c * (X' + Y') - (X - Y) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hj (by omega : (0:ℤ) ≤ X' + Y'), mul_nonneg (by omega : (0:ℤ) ≤ -i - 1) hd']
  · left
    subst hi
    refine ⟨rfl, ?_⟩
    by_contra hcon
    push Not at hcon
    nlinarith
  · right; left
    have hj : 1 ≤ j := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ i) (by omega : (0:ℤ) ≤ Y), mul_nonneg (by omega : (0:ℤ) ≤ -j) (by omega : (0:ℤ) ≤ Y')]
    nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ i - 1) (by omega : (0:ℤ) ≤ X - Y), mul_nonneg (by omega : (0:ℤ) ≤ j - 1) (by omega : (0:ℤ) ≤ X' + Y')]

/-- One-sided sporadic analysis (Lemma C1): the only such pair is `(3,2,2,5)`, `(4,1,3,4)`, `p = 19`.
`hcop` stands for the coprimality of `Y1` and `Y1'`. -/
theorem C1 (X1 Y1 X1' Y1' X2 Y2 X2' Y2' p W : ℤ)
    (a1 : 1 ≤ Y1) (a2 : Y1 ≤ X1) (a3 : 1 ≤ X1') (a4 : X1' ≤ Y1') (a5 : X1' < X1) (a6 : Y1 < Y1')
    (a7 : X1 * Y1' + X1' * Y1 = p)
    (b1 : 1 ≤ Y2) (b2 : Y2 ≤ X2) (b3 : 1 ≤ X2') (b4 : X2' ≤ Y2') (b5 : X2' < X2) (b6 : Y2 < Y2')
    (b7 : X2 * Y2' + X2' * Y2 = p)
    (hW : p + 2 ≤ 3 * W)
    (hn : X1 + Y1 = X2 + Y2) (hn' : X1' + Y1' = X2' + Y2')
    (hn'W : X1' + Y1' ≤ W)
    (hδ : X1 - Y1 < X2 - Y2) (hε : Y2' - X2' < Y1' - X1')
    (hinv : W < X1' + Y1' + (X1 - Y1))
    (hcop : ¬ (Y1 = 2 ∧ Y1' = 4)) :
    X1 = 3 ∧ Y1 = 2 ∧ X1' = 2 ∧ Y1' = 5 ∧ X2 = 4 ∧ Y2 = 1 ∧ X2' = 3 ∧ Y2' = 4 := by
  have hvis : (X1 - 3) * (Y1' - 3) + X1' * (Y1 - 3) + 3 * Y1 ≤ 4 := by nlinarith
  have hY21 : Y2 < Y1 := by omega
  have hY1 : Y1 = 2 := by
    by_contra hne
    have h3 : 3 ≤ Y1 := by omega
    nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ X1 - 3) (by omega : (0:ℤ) ≤ Y1' - 3),
               mul_nonneg (by omega : (0:ℤ) ≤ X1') (by omega : (0:ℤ) ≤ Y1 - 3)]
  subst hY1
  have hY2 : Y2 = 1 := by omega
  subst hY2
  have hX2 : X2 = X1 + 1 := by omega
  subst hX2
  have hX1 : 3 ≤ X1 := by omega
  have hv2 : (X1 - 3) * (Y1' - 3) ≤ X1' - 2 := by nlinarith
  have hY1' : Y1' ≤ 5 := by
    by_contra hcon
    push Not at hcon
    rcases eq_or_lt_of_le hX1 with h | h
    · subst h
      have : X1' = 2 := by nlinarith
      subst this
      nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left (by omega : (3:ℤ) ≤ Y1' - 3) (by omega : (0:ℤ) ≤ X1 - 3)]
  have hX1' : 2 ≤ X1' := by
    nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ X1 - 3) (by omega : (0:ℤ) ≤ Y1' - 3)]
  have hX1'5 : X1' ≤ 5 := by omega
  have hX2'5 : X2' ≤ 5 := by omega
  have hY2'9 : Y2' ≤ 9 := by omega
  interval_cases Y1' <;> interval_cases X1' <;> interval_cases X2' <;> omega

/-- Transposition `(X, Y, X', Y') ↦ (Y', X', Y, X)` keeps normal forms. -/
lemma NF_swap (p X Y X' Y' : ℕ) (h : NF p X Y X' Y') : NF p Y' X' Y X := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨a3, a4, a1, a2, a6, a5, by rw [← a7]; ring, a9.symm, a8.symm⟩

/-- Size facts of a normal form. -/
lemma NF_bounds (p X Y X' Y' : ℕ) (h : NF p X Y X' Y') :
    2 ≤ X + Y ∧ 2 ≤ X' + Y' ∧ 2 ≤ X ∧ 2 ≤ Y' ∧ 0 < p := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have : 0 < X * Y' := Nat.mul_pos (by omega) (by omega)
  omega

/-- Bezout in `ZMod p`. -/
lemma bezout_zmod (p a b : ℕ) (hab : Nat.Coprime a b) (z : ZMod p)
    (ha : z * (a : ZMod p) = 0) (hb : z * (b : ZMod p) = 0) : z = 0 := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab] at h
  have h2 : ((1 : ℕ) : ZMod p) = (((a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b : ℤ) : ZMod p) := by
    rw [← h]; simp
  push_cast at h2
  have : z = z * 1 := by ring
  rw [this, h2]
  linear_combination (a.gcdA b : ZMod p) * ha + (a.gcdB b : ZMod p) * hb

/-- `r0 = min v (p - v)` with `v = qi.val`; then `q * r0 = 1` or `q * r0 = -1`. -/
lemma small_inverse (p : ℕ) (hp : 3 ≤ p) (q qi : ZMod p) (hq : q * qi = 1)
    (h1 : q ≠ 1) (hm1 : q ≠ -1) :
    ∃ (r0 : ℕ) (σ : ZMod p), (σ = 1 ∨ σ = -1) ∧ 2 ≤ r0 ∧ 2 * r0 ≤ p ∧ q * (r0 : ZMod p) = σ := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hv : ((qi.val : ℕ) : ZMod p) = qi := ZMod.natCast_zmod_val qi
  have hlt : qi.val < p := ZMod.val_lt qi
  by_cases hcase : 2 * qi.val ≤ p
  · refine ⟨qi.val, 1, Or.inl rfl, ?_, hcase, by rw [hv]; exact hq⟩
    by_contra hcon
    have h01 : qi.val = 0 ∨ qi.val = 1 := by omega
    rcases h01 with h0 | h0
    · rw [h0] at hv
      rw [← hv] at hq
      simp at hq
    · rw [h0] at hv
      rw [← hv] at hq
      simp at hq
      exact h1 hq
  · refine ⟨p - qi.val, -1, Or.inr rfl, ?_, by omega, ?_⟩
    · by_contra hcon
      have hval : qi.val = p - 1 := by omega
      have hqi : qi = -1 := by
        rw [← hv, hval, Nat.cast_sub (by omega)]; simp
      rw [hqi] at hq
      apply hm1
      linear_combination -hq
    · rw [Nat.cast_sub (le_of_lt hlt), hv, ZMod.natCast_self]
      linear_combination -hq

/-- A point `(b, k - b)` counted by `F p q k` is a multiple of `m'` or has norm `≥ n' + a`
(use `coords` and `normQ1` with `c = X / X'`). -/
lemma point_cases (p X Y X' Y' : ℕ) (q : ZMod p) (hNF : NF p X Y X' Y')
    (hRep : Rep p q X Y X' Y') (b k : ℕ) (hb1 : 1 ≤ b) (hbk : b < k)
    (h : (k : ZMod p) + (q - 1) * (b : ZMod p) = 0) :
    (∃ j : ℕ, 1 ≤ j ∧ b = j * X' ∧ k = j * (X' + Y')) ∨ X' + Y' + aQ X Y X' Y' ≤ k := by
  obtain ⟨-, -, -, -, hp0⟩ := NF_bounds p X Y X' Y' hNF
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hNF
  obtain ⟨r1, r2⟩ := hRep
  have hcong : q * (((b : ℤ)) : ZMod p) + ((((k : ℤ) - (b : ℤ)) : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination h
  obtain ⟨i, j, hx, hy⟩ := coords p hp0 q (X : ℤ) (Y : ℤ) (X' : ℤ) (Y' : ℤ)
    (by exact_mod_cast a7) (by push_cast; exact r1) (by push_cast; exact r2) (b : ℤ) ((k : ℤ) - b) hcong
  have hc1 : 1 ≤ X / X' := Nat.div_pos (le_of_lt a5) (by omega)
  have hc2 : X / X' * X' ≤ X := Nat.div_mul_le_self X X'
  have hc3 : X < (X / X' + 1) * X' := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ X (by omega)
  have ha1 : aQ X Y X' Y' ≤ X - Y := min_le_left _ _
  have ha2 : aQ X Y X' Y' ≤ (X / X') * (X' + Y') - (X - Y) := min_le_right _ _
  generalize X / X' = c at hc1 hc2 hc3 ha2
  have hd' : X - Y < c * (X' + Y') := by
    have h4 : c * X' ≤ c * Y' := Nat.mul_le_mul_left _ a4
    have h5 : Y' ≤ c * Y' := Nat.le_mul_of_pos_left _ hc1
    have e : c * (X' + Y') = c * X' + c * Y' := by ring
    have e2 : (c + 1) * X' = c * X' + X' := by ring
    omega
  have key := normQ1 (X : ℤ) Y X' Y' (c : ℤ) (by exact_mod_cast a1)
    (by exact_mod_cast a3) (by omega) (by exact_mod_cast hc1) (by exact_mod_cast hc2)
    (by exact_mod_cast hc3) (by exact_mod_cast a2) (by exact_mod_cast a4) i j
    (by omega) (by omega)
  have hk : (k : ℤ) = i * ((X : ℤ) - Y) + j * ((X' : ℤ) + Y') := by linarith
  rcases key with ⟨hi, hj⟩ | key | key
  · left
    subst hi
    obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
    refine ⟨j', by omega, ?_, ?_⟩
    · have : (b : ℤ) = (j' : ℤ) * X' := by linarith
      exact_mod_cast this
    · have : (k : ℤ) = (j' : ℤ) * ((X' : ℤ) + Y') := by linarith
      exact_mod_cast this
  · right
    have h6 : ((X' + Y' + (X - Y) : ℕ) : ℤ) ≤ k := by
      rw [hk]; push_cast [Nat.cast_sub a2]; linarith
    have h7 : X' + Y' + (X - Y) ≤ k := by exact_mod_cast h6
    omega
  · right
    have h6 : ((X' + Y' + (c * (X' + Y') - (X - Y)) : ℕ) : ℤ) ≤ k := by
      rw [hk]; push_cast [Nat.cast_sub a2, Nat.cast_sub (le_of_lt hd')]; linarith
    have h7 : X' + Y' + (c * (X' + Y') - (X - Y)) ≤ k := by exact_mod_cast h6
    omega

/-- The multiples `j * m'` satisfy the congruence of `F`. -/
lemma multiple_mem (p X Y X' Y' : ℕ) (q : ZMod p) (hRep : Rep p q X Y X' Y') (j : ℕ) :
    ((j * (X' + Y') : ℕ) : ZMod p) + (q - 1) * ((j * X' : ℕ) : ZMod p) = 0 := by
  obtain ⟨r1, r2⟩ := hRep
  push_cast
  linear_combination (j : ZMod p) * r2

/-- (A2). -/
lemma PA_mid (p X Y X' Y' : ℕ) (q : ZMod p) (hNF : NF p X Y X' Y') (hRep : Rep p q X Y X' Y')
    (k : ℕ) (hk1 : X' + Y' ≤ k) (hk2 : k < X' + Y' + aQ X Y X' Y') :
    F p q k = if (X' + Y') ∣ k then 1 else 0 := by
  have hpc := point_cases p X Y X' Y' q hNF hRep
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hNF
  unfold F
  split_ifs with hdvd
  · obtain ⟨j, rfl⟩ := hdvd
    rw [Finset.card_eq_one]
    refine ⟨j * X', ?_⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hb1, hb2⟩, hb3⟩
      rcases hpc b _ hb1 hb2 hb3 with ⟨j', hj1, hbj, hkj⟩ | hge
      · have hjj : j = j' := by
          have hpos : 0 < X' + Y' := by omega
          exact Nat.eq_of_mul_eq_mul_left hpos (by rw [hkj]; ring)
        rw [hjj]; exact hbj
      · omega
    · rintro rfl
      have hj : 1 ≤ j := by
        by_contra hj0
        have hj00 : j = 0 := by omega
        subst hj00
        omega
      refine ⟨⟨Nat.mul_pos hj a3, ?_⟩, ?_⟩
      · nlinarith
      · have hm := multiple_mem p X Y X' Y' q hRep j
        rw [Nat.mul_comm (X' + Y') j]; exact hm
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hb3
    rw [Finset.mem_Ico] at hb
    rcases hpc b k hb.1 hb.2 hb3 with ⟨j', hj1, hbj, hkj⟩ | hge
    · exact hdvd ⟨j', by rw [hkj]; ring⟩
    · omega

/-! ## End of the shared part -/

/-! # PACKAGE 1 : Euclid loop (Lemma 2) and Step 1 of AT -/

/-- The initial state of the Euclid loop. -/
lemma euclid_start (p : ℕ) (q σ : ZMod p) (r0 : ℕ) (hσ : σ = 1 ∨ σ = -1)
    (h2 : 2 ≤ r0) (hr : 2 * r0 ≤ p) (hq : q * (r0 : ZMod p) = σ) :
    St p q (-σ) r0 1 (p % r0) (p / r0) := by
  have hσ2 : σ * σ = 1 := by
    rcases hσ with e | e <;> rw [e] <;> ring
  have hunit : IsUnit ((r0 : ℕ) : ZMod p) :=
    ⟨⟨(r0 : ZMod p), σ * q, by linear_combination σ * hq + hσ2,
      by linear_combination σ * hq + hσ2⟩, rfl⟩
  have hcop : Nat.Coprime r0 p := (ZMod.isUnit_iff_coprime r0 p).mp hunit
  have hdm : r0 * (p / r0) + p % r0 = p := Nat.div_add_mod p r0
  have hmod : 1 ≤ p % r0 := by
    by_contra hcon
    have h0 : p % r0 = 0 := by omega
    have hdvd : r0 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have h1 : r0 = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd
    omega
  have hdiv : 2 ≤ p / r0 := (Nat.le_div_iff_mul_le (by omega)).mpr hr
  have hmlt : p % r0 < r0 := Nat.mod_lt _ (by omega)
  have hcop1 : Nat.Coprime r0 (p % r0) := by
    have h1 : Nat.gcd (p % r0) r0 = 1 := by
      rw [← Nat.gcd_rec]
      exact hcop
    exact Nat.Coprime.symm h1
  have hz : (r0 : ZMod p) * ((p / r0 : ℕ) : ZMod p) + ((p % r0 : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) hdm
    rw [ZMod.natCast_self] at h1
    exact_mod_cast h1
  generalize p / r0 = d at hdm hdiv hz ⊢
  generalize p % r0 = m at hdm hmod hmlt hcop1 hz ⊢
  refine ⟨hmod, hmlt, le_rfl, by omega, by omega, ?_, hcop1, Nat.coprime_one_left _, ?_, ?_⟩
  · rw [Nat.mul_one]
    exact hdm
  · push_cast
    linear_combination hq
  · linear_combination q * hz - (d : ZMod p) * hq

/-- One step of the Euclid loop. -/
lemma euclid_step (p : ℕ) (q s : ZMod p) (X Y X' Y' : ℕ) (h : St p q s X Y X' Y')
    (hlt : Y' < X') : St p q (-s) X' Y' (X % X') (Y + (X / X') * Y') := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := h
  have hdm : X' * (X / X') + X % X' = X := Nat.div_add_mod X X'
  have hc1 : 1 ≤ X / X' := Nat.div_pos (le_of_lt s2) (by omega)
  have hmod : 1 ≤ X % X' := by
    by_contra hcon
    have h0 : X % X' = 0 := by omega
    have hdvd : X' ∣ X := Nat.dvd_of_mod_eq_zero h0
    have h1 : X' = 1 := Nat.Coprime.eq_one_of_dvd s7.symm hdvd
    omega
  have hmlt : X % X' < X' := Nat.mod_lt _ (by omega)
  have hcop1 : Nat.Coprime X' (X % X') := by
    have h1 : Nat.gcd (X % X') X' = 1 := by
      rw [← Nat.gcd_rec]
      exact s7.symm
    exact Nat.Coprime.symm h1
  have hcop2 : Nat.Coprime Y' (Y + (X / X') * Y') :=
    (Nat.coprime_add_mul_right_right Y' Y (X / X')).mpr s8.symm
  generalize X / X' = c at hdm hc1 hcop2 ⊢
  generalize X % X' = m at hdm hmod hmlt hcop1 ⊢
  have hz : (X' : ZMod p) * (c : ZMod p) + (m : ZMod p) = (X : ZMod p) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hdm
  refine ⟨hmod, hmlt, by omega, ?_, hlt, ?_, hcop1, hcop2, ?_, ?_⟩
  · have h1 : Y' ≤ c * Y' := Nat.le_mul_of_pos_left _ hc1
    omega
  · rw [← s6, ← hdm]
    ring
  · linear_combination s10
  · push_cast
    linear_combination s9 - (c : ZMod p) * s10 + q * hz

/-- The loop ends in a state with `A' ≤ B'` (strong induction on `X'`, using `euclid_step`). -/
lemma euclid_loop (p : ℕ) (q : ZMod p) :
    ∀ (X' : ℕ) (s : ZMod p) (X Y Y' : ℕ), (s = 1 ∨ s = -1) → St p q s X Y X' Y' →
      ∃ (t : ZMod p) (A B A' B' : ℕ), (t = 1 ∨ t = -1) ∧ St p q t A B A' B' ∧ A' ≤ B' := by
  intro X'
  induction X' using Nat.strong_induction_on with
  | _ X' ih =>
    intro s X Y Y' hs hSt
    by_cases hle : X' ≤ Y'
    · exact ⟨s, X, Y, X', Y', hs, hSt, hle⟩
    · have hstep := euclid_step p q s X Y X' Y' hSt (by omega)
      have s1 : 1 ≤ X' := by
        obtain ⟨s1, -⟩ := hSt
        exact s1
      have hlt : X % X' < X' := Nat.mod_lt _ (by omega)
      have hs' : (-s = 1 ∨ -s = -1) := by
        rcases hs with e | e
        · right
          rw [e]
        · left
          rw [e, neg_neg]
      exact ih (X % X') hlt (-s) X' Y' (Y + (X / X') * Y') hs' hstep

/-- A final state with sign `-1` is a normal form representing `q`. -/
lemma euclid_finish_neg (p : ℕ) (q : ZMod p) (X Y X' Y' : ℕ) (h : St p q (-1) X Y X' Y')
    (hle : X' ≤ Y') : NF p X Y X' Y' ∧ Rep p q X Y X' Y' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := h
  refine ⟨⟨s3, le_of_lt s5, s1, hle, s2, s4, s6, s7, s8⟩, ?_, ?_⟩
  · linear_combination s9
  · linear_combination s10

/-- A final state with sign `1`, transposed, is a normal form representing the inverse `qi`. -/
lemma euclid_finish_pos (p : ℕ) (q qi : ZMod p) (hq : q * qi = 1) (X Y X' Y' : ℕ)
    (h : St p q 1 X Y X' Y') (hle : X' ≤ Y') : NF p Y' X' Y X ∧ Rep p qi Y' X' Y X := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := h
  refine ⟨⟨s1, hle, s3, le_of_lt s5, s4, s2, by rw [← s6]; ring, s8.symm, s7.symm⟩, ?_, ?_⟩
  · linear_combination (-qi) * s10 + (X' : ZMod p) * hq
  · linear_combination qi * s9 - (X : ZMod p) * hq

/-- AT, Step 1 (a): both `n'` exceed `W` (use `vis_n'`). -/
lemma AT_big_n' (p W : ℕ) (hW : p + 2 ≤ 3 * W) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (hb1 : W < X1' + Y1') (hb2 : W < X2' + Y2')
    (H2 : X1 + Y1 ≤ W ∨ X2 + Y2 ≤ W → X1 + Y1 = X2 + Y2) :
    X1 = X2 ∧ Y1 = Y2 ∧ X1' = X2' ∧ Y1' = Y2' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  have hx1 := vis_n' p W X1 Y1 X1' Y1' hW a1 a2 a3 a4 a5 a6 a7 hb1
  have hx2 := vis_n' p W X2 Y2 X2' Y2' hW b1 b2 b3 b4 b5 b6 b7 hb2
  have e1 : X1 = 2 := by omega
  have e2 : X1' = 1 := by omega
  have e3 : X2 = 2 := by omega
  have e4 : X2' = 1 := by omega
  subst e1 e2 e3 e4
  have hn : 2 + Y1 = 2 + Y2 := H2 (by omega)
  refine ⟨rfl, by omega, rfl, by omega⟩

/-- AT, Step 1 (b): both `n` exceed `W` (transpose and use `AT_big_n'`). -/
lemma AT_big_n (p W : ℕ) (hW : p + 2 ≤ 3 * W) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (hb1 : W < X1 + Y1) (hb2 : W < X2 + Y2)
    (H1 : X1' + Y1' ≤ W ∨ X2' + Y2' ≤ W → X1' + Y1' = X2' + Y2') :
    X1 = X2 ∧ Y1 = Y2 ∧ X1' = X2' ∧ Y1' = Y2' := by
  have h := AT_big_n' p W hW Y1' X1' Y1 X1 Y2' X2' Y2 X2 (NF_swap _ _ _ _ _ h1)
    (NF_swap _ _ _ _ _ h2) (by omega) (by omega)
    (fun hw => by
      have h3 := H1 (by omega)
      omega)
  obtain ⟨e1, e2, e3, e4⟩ := h
  exact ⟨e4, e3, e2, e1⟩

/-- From `δ1 ε1 = δ2 ε2`: if `δ1 < δ2` and `ε1 ≠ ε2` then `ε2 < ε1`. -/
lemma order_flip (p X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (hn : X1 + Y1 = X2 + Y2) (hn' : X1' + Y1' = X2' + Y2')
    (hd : Y2 < Y1) (hne : X1' ≠ X2') : X1' < X2' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  by_contra hcon
  have hlt : X2' < X1' := by omega
  have A7 : (X1 : ℤ) * Y1' + X1' * Y1 = p := by exact_mod_cast a7
  have B7 : (X2 : ℤ) * Y2' + X2' * Y2 = p := by exact_mod_cast b7
  have HN : (X1 : ℤ) = X2 + Y2 - Y1 := by omega
  have HN' : (Y1' : ℤ) = X2' + Y2' - X1' := by omega
  rw [HN, HN'] at A7
  have k1 : (0 : ℤ) < ((X2 : ℤ) - Y2) * ((X1' : ℤ) - X2') := mul_pos (by omega) (by omega)
  have k2 : (0 : ℤ) ≤ ((X2' : ℤ) + Y2' - 2 * X1') * ((Y1 : ℤ) - Y2) :=
    mul_nonneg (by omega) (by omega)
  nlinarith [k1, k2]

/-! # PACKAGE 2 : trivial units (Lemma 1), the profile of `F p q` (Lemma P), comparison of profiles (Lemma 8) -/

/-- `Ico 1 2 = {1}`; the condition is `2 + (c - 1) = 0`. -/
lemma F_two (p : ℕ) (c : ZMod p) : F p c 2 = if c = -1 then 1 else 0 := by
  unfold F
  have hI : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [hI, Finset.filter_singleton]
  have hiff : ((2 : ℕ) : ZMod p) + (c - 1) * ((1 : ℕ) : ZMod p) = 0 ↔ c = -1 := by
    push_cast
    constructor
    · intro h
      linear_combination h
    · intro h
      rw [h]
      ring
  by_cases hc : c = -1
  · rw [if_pos (hiff.mpr hc), if_pos hc]
    rfl
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
    rfl

/-- Lemma 1. -/
lemma trivial_units (p : ℕ) (q r : ZMod p) (h : S p q 2 = S p r 2)
    (ht : q = 1 ∨ q = -1 ∨ r = 1 ∨ r = -1) : q = r := by
  unfold S at h
  rw [F_two, F_two, F_two, F_two] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h2' : (q = 1 ↔ r = 1) := by
    simp only [neg_inj] at h2
    constructor
    · intro hq
      by_contra hr
      rw [if_pos hq, if_neg hr] at h2
      exact absurd h2 (by norm_num)
    · intro hr
      by_contra hq
      rw [if_neg hq, if_pos hr] at h2
      exact absurd h2 (by norm_num)
  have h1' : (q = -1 ↔ r = -1) := by
    constructor
    · intro hq
      by_contra hr
      rw [if_pos hq, if_neg hr] at h1
      exact absurd h1 (by norm_num)
    · intro hr
      by_contra hq
      rw [if_neg hq, if_pos hr] at h1
      exact absurd h1 (by norm_num)
  rcases ht with e | e | e | e
  · rw [e, h2'.mp e]
  · rw [e, h1'.mp e]
  · rw [e, h2'.mpr e]
  · rw [e, h1'.mpr e]

/-- (A1). -/
lemma PA_zero (p X Y X' Y' : ℕ) (q : ZMod p) (hNF : NF p X Y X' Y') (hRep : Rep p q X Y X' Y')
    (k : ℕ) (hk : k < X' + Y') : F p q k = 0 := by
  have hpc := point_cases p X Y X' Y' q hNF hRep
  unfold F
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hb3
  rw [Finset.mem_Ico] at hb
  rcases hpc b k hb.1 hb.2 hb3 with ⟨j', hj1, hbj, hkj⟩ | hge
  · have hle : X' + Y' ≤ j' * (X' + Y') := Nat.le_mul_of_pos_left _ hj1
    omega
  · omega

/-- A point of norm `n' + a` that is not a multiple of `m'`:
`b = X + X'` if `aQ = X - Y`, and `b = (X / X' + 1) * X' - X` otherwise. -/
lemma PA_witness (p X Y X' Y' : ℕ) (q : ZMod p) (hNF : NF p X Y X' Y')
    (hRep : Rep p q X Y X' Y') :
    ∃ b : ℕ, 1 ≤ b ∧ b < X' + Y' + aQ X Y X' Y' ∧
      ((X' + Y' + aQ X Y X' Y' : ℕ) : ZMod p) + (q - 1) * (b : ZMod p) = 0 ∧
      ∀ j : ℕ, ¬ (b = j * X' ∧ X' + Y' + aQ X Y X' Y' = j * (X' + Y')) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hNF
  obtain ⟨r1, r2⟩ := hRep
  have hc1 : 1 ≤ X / X' := Nat.div_pos (le_of_lt a5) (by omega)
  have hc2 : X / X' * X' ≤ X := Nat.div_mul_le_self X X'
  have hc3 : X < (X / X' + 1) * X' := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ X (by omega)
  have haQ : aQ X Y X' Y' = min (X - Y) ((X / X') * (X' + Y') - (X - Y)) := rfl
  generalize X / X' = c at hc1 hc2 hc3 haQ
  have e : c * (X' + Y') = c * X' + c * Y' := by ring
  have e2 : (c + 1) * X' = c * X' + X' := by ring
  have h4 : c * X' ≤ c * Y' := Nat.mul_le_mul_left _ a4
  have h5 : Y' ≤ c * Y' := Nat.le_mul_of_pos_left _ hc1
  have hd' : X - Y < c * (X' + Y') := by omega
  rcases le_total (X - Y) (c * (X' + Y') - (X - Y)) with hle | hle
  · have ha : aQ X Y X' Y' = X - Y := by rw [haQ]; exact min_eq_left hle
    rw [ha]
    refine ⟨X + X', by omega, by omega, ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_sub a2]
      push_cast
      linear_combination r1 + r2
    · rintro j ⟨hj1, hj2⟩
      have e3 : j * (X' + Y') = j * X' + j * Y' := by ring
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        omega
      · have h6 : Y' ≤ j * Y' := Nat.le_mul_of_pos_left _ hpos
        omega
  · have ha : aQ X Y X' Y' = c * (X' + Y') - (X - Y) := by rw [haQ]; exact min_eq_right hle
    rw [ha]
    refine ⟨(c + 1) * X' - X, by omega, by omega, ?_, ?_⟩
    · have hcast1 : (((c + 1) * X' - X : ℕ) : ZMod p) = ((c : ZMod p) + 1) * X' - X := by
        rw [Nat.cast_sub (le_of_lt hc3)]
        push_cast
        ring
      have hcast2 : ((X' + Y' + (c * (X' + Y') - (X - Y)) : ℕ) : ZMod p) =
          X' + Y' + ((c : ZMod p) * (X' + Y') - (X - Y)) := by
        rw [Nat.cast_add, Nat.cast_sub (le_of_lt hd'), Nat.cast_sub a2]
        push_cast
        ring
      rw [hcast1, hcast2]
      linear_combination ((c : ZMod p) + 1) * r2 - r1
    · rintro j ⟨hj1, hj2⟩
      have e3 : j * (X' + Y') = j * X' + j * Y' := by ring
      have e4 : (c + 1) * Y' = c * Y' + Y' := by ring
      have h1 : (c + 1) * Y' + Y = j * Y' := by omega
      have h2 : c + 2 ≤ j := by
        by_contra hcon
        have h7 : j ≤ c + 1 := by omega
        have h8 : j * Y' ≤ (c + 1) * Y' := Nat.mul_le_mul_right _ h7
        omega
      have h3 : (c + 2) * X' ≤ j * X' := Nat.mul_le_mul_right _ h2
      have e5 : (c + 2) * X' = c * X' + 2 * X' := by ring
      omega

/-- (A3). -/
lemma PA_top (p X Y X' Y' : ℕ) (q : ZMod p) (hNF : NF p X Y X' Y') (hRep : Rep p q X Y X' Y') :
    (if (X' + Y') ∣ (X' + Y' + aQ X Y X' Y') then 2 else 1) ≤
      F p q (X' + Y' + aQ X Y X' Y') := by
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := PA_witness p X Y X' Y' q hNF hRep
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hNF
  have hbmem : b ∈ (Finset.Ico 1 (X' + Y' + aQ X Y X' Y')).filter
      (fun b : ℕ => ((X' + Y' + aQ X Y X' Y' : ℕ) : ZMod p) + (q - 1) * (b : ZMod p) = 0) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hb1, hb2⟩, hb3⟩
  unfold F
  split_ifs with hdvd
  · obtain ⟨j, hj⟩ := hdvd
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        omega
      · exact h0
    have hmem2 : j * X' ∈ (Finset.Ico 1 (X' + Y' + aQ X Y X' Y')).filter
        (fun b : ℕ => ((X' + Y' + aQ X Y X' Y' : ℕ) : ZMod p) + (q - 1) * (b : ZMod p) = 0) := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.mul_pos hj1 a3, ?_⟩, ?_⟩
      · rw [hj]
        nlinarith
      · have hm := multiple_mem p X Y X' Y' q hRep j
        rw [hj, Nat.mul_comm (X' + Y') j]
        exact hm
    have hne : b ≠ j * X' := fun e => hb4 j ⟨e, by rw [hj]; ring⟩
    exact Finset.one_lt_card.mpr ⟨b, hbmem, j * X', hmem2, hne⟩
  · exact Finset.card_pos.mpr ⟨b, hbmem⟩

/-- If `Q` represents `q` then the transposed form represents `-qi`. -/
lemma Rep_swap (p X Y X' Y' : ℕ) (q qi : ZMod p) (hq : q * qi = 1) (h : Rep p q X Y X' Y') :
    Rep p (-qi) Y' X' Y X := by
  obtain ⟨r1, r2⟩ := h
  constructor
  · linear_combination (-qi) * r2 + (X' : ZMod p) * hq
  · linear_combination qi * r1 - (X : ZMod p) * hq

lemma profile_pos (f : ℕ → ℕ) (n a : ℕ) (hf : Profile f n a) : 1 ≤ f n := by
  obtain ⟨h1, h2, h3⟩ := hf
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rw [Nat.add_zero] at h3
    split_ifs at h3 <;> omega
  · have h4 := h2 n le_rfl (by omega)
    rw [if_pos (dvd_refl n)] at h4
    omega

lemma profile_n_le (f g : ℕ → ℕ) (n a m b W : ℕ) (hf : Profile f n a) (hg : Profile g m b)
    (hn : 2 ≤ n) (h : ∀ k, 2 ≤ k → k ≤ W → f k = g k) (hW : n ≤ W) : m ≤ n := by
  have h1 := profile_pos f n a hf
  have h2 := h n hn hW
  obtain ⟨g1, -, -⟩ := hg
  by_contra hcon
  have h3 := g1 n (by omega)
  omega

/-- (H1), (H2). -/
lemma profile_n (f g : ℕ → ℕ) (n a m b W : ℕ) (hf : Profile f n a) (hg : Profile g m b)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (h : ∀ k, 2 ≤ k → k ≤ W → f k = g k) (hW : n ≤ W ∨ m ≤ W) :
    n = m := by
  have h' : ∀ k, 2 ≤ k → k ≤ W → g k = f k := fun k hk hk' => (h k hk hk').symm
  rcases hW with hW | hW
  · have h1 := profile_n_le f g n a m b W hf hg hn h hW
    have h2 := profile_n_le g f m b n a W hg hf hm h' (by omega)
    omega
  · have h1 := profile_n_le g f m b n a W hg hf hm h' hW
    have h2 := profile_n_le f g n a m b W hf hg hn h (by omega)
    omega

lemma profile_a_lt (f g : ℕ → ℕ) (n a b W : ℕ) (hf : Profile f n a) (hg : Profile g n b)
    (hn : 2 ≤ n) (h : ∀ k, 2 ≤ k → k ≤ W → f k = g k) (hW : n + a ≤ W) : ¬ a < b := by
  intro hab
  obtain ⟨-, -, h1⟩ := hf
  obtain ⟨-, g2, -⟩ := hg
  have h2 := g2 (n + a) (by omega) (by omega)
  have h3 := h (n + a) (by omega) hW
  split_ifs at h1 h2 <;> omega

/-- (H3), (H4). -/
lemma profile_a (f g : ℕ → ℕ) (n a b W : ℕ) (hf : Profile f n a) (hg : Profile g n b)
    (hn : 2 ≤ n) (h : ∀ k, 2 ≤ k → k ≤ W → f k = g k) (hW : n + a ≤ W ∨ n + b ≤ W) :
    a = b := by
  have h' : ∀ k, 2 ≤ k → k ≤ W → g k = f k := fun k hk hk' => (h k hk hk').symm
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · exact absurd hlt (profile_a_lt f g n a b W hf hg hn h (by omega))
  · exact heq
  · exact absurd hgt (profile_a_lt g f n b a W hg hf hn h' (by omega))

/-! # PACKAGE 3 : units from normal forms (Lemma 7) and Case I of AT -/

/-- Lemma 7 (a). -/
lemma rep_unique (p X Y X' Y' : ℕ) (q r : ZMod p) (hNF : NF p X Y X' Y')
    (hq : Rep p q X Y X' Y') (hr : Rep p r X Y X' Y') : q = r := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hNF
  obtain ⟨q1, q2⟩ := hq
  obtain ⟨r1, r2⟩ := hr
  have h := bezout_zmod p X X' a8 (q - r) (by linear_combination q1 - r1)
    (by linear_combination q2 - r2)
  exact sub_eq_zero.mp h

/-- Lemma 7 (b). -/
lemma swap_h (p : ℕ) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ) (q1 q2 : ZMod p)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (r1 : Rep p q1 X1 Y1 X1' Y1') (r2 : Rep p q2 X2 Y2 X2' Y2')
    (e1 : X1 = Y1) (e2 : X2 = Y2) (e3 : X1 = X2) (e4 : X1' + Y1' = X2' + Y2')
    (e5 : (X1 : ℤ) ∣ (X1' : ℤ) + X2' - (X1' + Y1')) : q1 * q2 = 1 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  obtain ⟨u1, u2⟩ := r1
  obtain ⟨v1, v2⟩ := r2
  obtain ⟨t, ht⟩ := e5
  subst e1 e2 e3
  have hz : ((X2' : ℕ) : ZMod p) - (Y1' : ZMod p) = (X1 : ZMod p) * (t : ZMod p) := by
    have h3 := congrArg (Int.cast : ℤ → ZMod p) ht
    push_cast at h3
    linear_combination h3
  have hz2 : (X1' : ZMod p) + (Y1' : ZMod p) = (X2' : ZMod p) + (Y2' : ZMod p) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) e4
  have hA : (q1 * q2 - 1) * (X1 : ZMod p) = 0 := by
    linear_combination q1 * v1 + u1
  have hB : (q1 * q2 - 1) * (Y2' : ZMod p) = 0 := by
    linear_combination q2 * (u2 - (t : ZMod p) * u1 - q1 * (hz2 + hz) + hz) - v2
  exact sub_eq_zero.mp (bezout_zmod p X1 Y2' b9 (q1 * q2 - 1) hA hB)

/-- Lemma 7 (c). -/
lemma swap_h' (p : ℕ) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ) (q1 q2 : ZMod p)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (r1 : Rep p q1 X1 Y1 X1' Y1') (r2 : Rep p q2 X2 Y2 X2' Y2')
    (e1 : X1' = Y1') (e2 : X2' = Y2') (e3 : X1' = X2') (e4 : X1 + Y1 = X2 + Y2)
    (e5 : (X1' : ℤ) ∣ (Y1 : ℤ) + Y2 - (X1 + Y1)) : q1 * q2 = 1 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  obtain ⟨u1, u2⟩ := r1
  obtain ⟨v1, v2⟩ := r2
  obtain ⟨t, ht⟩ := e5
  subst e1 e2 e3
  have hz : ((Y2 : ℕ) : ZMod p) - (X1 : ZMod p) = (X1' : ZMod p) * (t : ZMod p) := by
    have h3 := congrArg (Int.cast : ℤ → ZMod p) ht
    push_cast at h3
    linear_combination h3
  have hz2 : (X1 : ZMod p) + (Y1 : ZMod p) = (X2 : ZMod p) + (Y2 : ZMod p) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) e4
  have hA : (q1 * q2 - 1) * (X2 : ZMod p) = 0 := by
    linear_combination q1 * v1 + (u1 + (t : ZMod p) * u2 + q1 * hz + (hz2 + hz))
  have hB : (q1 * q2 - 1) * (X1' : ZMod p) = 0 := by
    linear_combination q1 * v2 - u2
  exact sub_eq_zero.mp (bezout_zmod p X2 X1' b8 (q1 * q2 - 1) hA hB)

/-- Case I, both new norms visible: contradiction with the cross lemma `F2'`. -/
lemma caseI_sub (p W : ℕ) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (hn : X1 + Y1 = X2 + Y2) (hn' : X1' + Y1' = X2' + Y2')
    (hd : Y2 < Y1) (he : X1' < X2')
    (H3 : X1' + Y1' + aQ X1 Y1 X1' Y1' ≤ W ∨ X2' + Y2' + aQ X2 Y2 X2' Y2' ≤ W →
      aQ X1 Y1 X1' Y1' = aQ X2 Y2 X2' Y2')
    (H4 : X1 + Y1 + bQ X1 Y1 X1' Y1' ≤ W ∨ X2 + Y2 + bQ X2 Y2 X2' Y2' ≤ W →
      bQ X1 Y1 X1' Y1' = bQ X2 Y2 X2' Y2')
    (hA : X1' + Y1' + (X1 - Y1) ≤ W) (hB : X1 + Y1 + (Y2' - X2') ≤ W) : False := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  have ha1 : aQ X1 Y1 X1' Y1' ≤ X1 - Y1 := min_le_left _ _
  have ha2 : aQ X2 Y2 X2' Y2' = min (X2 - Y2) ((X2 / X2') * (X2' + Y2') - (X2 - Y2)) := rfl
  have hb2 : bQ X2 Y2 X2' Y2' ≤ Y2' - X2' := min_le_left _ _
  have hb1 : bQ X1 Y1 X1' Y1' = min (Y1' - X1') ((Y1' / Y1) * (Y1 + X1) - (Y1' - X1')) := rfl
  have e3 := H3 (Or.inl (by omega))
  have e4 := H4 (Or.inr (by omega))
  have hδ2' : (X2 / X2') * (X2' + Y2') - (X2 - Y2) ≤ X1 - Y1 := by
    rw [ha2] at e3
    rcases min_choice (X2 - Y2) ((X2 / X2') * (X2' + Y2') - (X2 - Y2)) with hm | hm
    · rw [hm] at e3
      omega
    · rw [hm] at e3
      omega
  have hε1' : (Y1' / Y1) * (Y1 + X1) - (Y1' - X1') ≤ Y2' - X2' := by
    rw [hb1] at e4
    rcases min_choice (Y1' - X1') ((Y1' / Y1) * (Y1 + X1) - (Y1' - X1')) with hm | hm
    · rw [hm] at e4
      omega
    · rw [hm] at e4
      omega
  have hc1 : 1 ≤ Y1' / Y1 := Nat.div_pos (le_of_lt a6) (by omega)
  have hfl1 : Y1' < (Y1' / Y1 + 1) * Y1 := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ Y1' (by omega)
  have hc2 : 1 ≤ X2 / X2' := Nat.div_pos (le_of_lt b5) (by omega)
  have hfl2 : X2 < (X2 / X2' + 1) * X2' := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ X2 (by omega)
  generalize Y1' / Y1 = c1 at hc1 hfl1 hε1'
  generalize X2 / X2' = c2 at hc2 hfl2 hδ2'
  have i1 : (c1 : ℤ) * ((X1 : ℤ) + Y1) - ((Y1' : ℤ) - X1') ≤ (Y2' : ℤ) - X2' := by
    obtain ⟨P, hP⟩ : ∃ P, P = c1 * (Y1 + X1) := ⟨_, rfl⟩
    rw [← hP] at hε1'
    have hPz : (c1 : ℤ) * ((X1 : ℤ) + Y1) = (P : ℤ) := by
      rw [hP]
      push_cast
      ring
    rw [hPz]
    omega
  have i2 : (c2 : ℤ) * ((X2' : ℤ) + Y2') - ((X2 : ℤ) - Y2) ≤ (X1 : ℤ) - Y1 := by
    obtain ⟨P, hP⟩ : ∃ P, P = c2 * (X2' + Y2') := ⟨_, rfl⟩
    rw [← hP] at hδ2'
    have hPz : (c2 : ℤ) * ((X2' : ℤ) + Y2') = (P : ℤ) := by
      rw [hP]
      push_cast
      ring
    rw [hPz]
    omega
  exact F2' (X1 : ℤ) Y1 X1' Y1' X2 Y2 X2' Y2' c1 c2 (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast hc1) (by exact_mod_cast hc2) (by exact_mod_cast hfl1)
    (by exact_mod_cast hfl2) i1 i2 (by omega)

/-- Case I, `n' + δ1 > W`: by `C1` the pair is `(3,2,2,5)`, `(4,1,3,4)`, refuted by `H4`. -/
lemma caseI_left (p W : ℕ) (hW : p + 2 ≤ 3 * W) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (hn : X1 + Y1 = X2 + Y2) (hn' : X1' + Y1' = X2' + Y2')
    (hn'W : X1' + Y1' ≤ W)
    (hd : Y2 < Y1) (he : X1' < X2')
    (H4 : X1 + Y1 + bQ X1 Y1 X1' Y1' ≤ W ∨ X2 + Y2 + bQ X2 Y2 X2' Y2' ≤ W →
      bQ X1 Y1 X1' Y1' = bQ X2 Y2 X2' Y2')
    (hA : W < X1' + Y1' + (X1 - Y1)) : False := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  have hcop : ¬ ((Y1 : ℤ) = 2 ∧ (Y1' : ℤ) = 4) := by
    rintro ⟨e1, e2⟩
    have e1' : Y1 = 2 := by exact_mod_cast e1
    have e2' : Y1' = 4 := by exact_mod_cast e2
    rw [e1', e2'] at a9
    exact absurd a9 (by decide)
  have key := C1 (X1 : ℤ) Y1 X1' Y1' X2 Y2 X2' Y2' p W (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by exact_mod_cast a7) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by exact_mod_cast b7) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hcop
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := key
  have e1 : X1 = 3 := by exact_mod_cast k1
  have e2 : Y1 = 2 := by exact_mod_cast k2
  have e3 : X1' = 2 := by exact_mod_cast k3
  have e4 : Y1' = 5 := by exact_mod_cast k4
  have e5 : X2 = 4 := by exact_mod_cast k5
  have e6 : Y2 = 1 := by exact_mod_cast k6
  have e7 : X2' = 3 := by exact_mod_cast k7
  have e8 : Y2' = 4 := by exact_mod_cast k8
  subst e1 e2 e3 e4 e5 e6 e7 e8
  have hWv : W = 7 := by omega
  subst hWv
  have hb : bQ 3 2 2 5 = bQ 4 1 3 4 := H4 (Or.inr (by decide))
  exact absurd hb (by decide)

/-- Case I, `n + ε2 > W`: by `C1` on the transposed pair, the pair is `(4,3,1,4)`, `(5,2,2,3)`,
refuted by `H3`. -/
lemma caseI_right (p W : ℕ) (hW : p + 2 ≤ 3 * W) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (hn : X1 + Y1 = X2 + Y2) (hn' : X1' + Y1' = X2' + Y2')
    (hnW : X1 + Y1 ≤ W)
    (hd : Y2 < Y1) (he : X1' < X2')
    (H3 : X1' + Y1' + aQ X1 Y1 X1' Y1' ≤ W ∨ X2' + Y2' + aQ X2 Y2 X2' Y2' ≤ W →
      aQ X1 Y1 X1' Y1' = aQ X2 Y2 X2' Y2')
    (hB : W < X1 + Y1 + (Y2' - X2')) : False := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  have hcop : ¬ ((X2' : ℤ) = 2 ∧ (X2 : ℤ) = 4) := by
    rintro ⟨e1, e2⟩
    have e1' : X2' = 2 := by exact_mod_cast e1
    have e2' : X2 = 4 := by exact_mod_cast e2
    rw [e1', e2'] at b8
    exact absurd b8 (by decide)
  have A7 : (Y2' : ℤ) * X2 + Y2 * X2' = p := by
    rw [← b7]
    push_cast
    ring
  have B7 : (Y1' : ℤ) * X1 + Y1 * X1' = p := by
    rw [← a7]
    push_cast
    ring
  have key := C1 (Y2' : ℤ) X2' Y2 X2 Y1' X1' Y1 X1 p W (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) A7 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) B7 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hcop
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := key
  have e1 : Y2' = 3 := by exact_mod_cast k1
  have e2 : X2' = 2 := by exact_mod_cast k2
  have e3 : Y2 = 2 := by exact_mod_cast k3
  have e4 : X2 = 5 := by exact_mod_cast k4
  have e5 : Y1' = 4 := by exact_mod_cast k5
  have e6 : X1' = 1 := by exact_mod_cast k6
  have e7 : Y1 = 3 := by exact_mod_cast k7
  have e8 : X1 = 4 := by exact_mod_cast k8
  subst e1 e2 e3 e4 e5 e6 e7 e8
  have hWv : W = 7 := by omega
  subst hWv
  have hb : aQ 4 3 1 4 = aQ 5 2 2 3 := H3 (Or.inl (by decide))
  exact absurd hb (by decide)

/-- Case I (`δ1 < δ2`, `ε2 < ε1`) is impossible. -/
lemma caseI (p W : ℕ) (hW : p + 2 ≤ 3 * W) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (hn : X1 + Y1 = X2 + Y2) (hn' : X1' + Y1' = X2' + Y2')
    (hnW : X1 + Y1 ≤ W) (hn'W : X1' + Y1' ≤ W)
    (hd : Y2 < Y1) (he : X1' < X2')
    (H3 : X1' + Y1' + aQ X1 Y1 X1' Y1' ≤ W ∨ X2' + Y2' + aQ X2 Y2 X2' Y2' ≤ W →
      aQ X1 Y1 X1' Y1' = aQ X2 Y2 X2' Y2')
    (H4 : X1 + Y1 + bQ X1 Y1 X1' Y1' ≤ W ∨ X2 + Y2 + bQ X2 Y2 X2' Y2' ≤ W →
      bQ X1 Y1 X1' Y1' = bQ X2 Y2 X2' Y2') : False := by
  by_cases hA : X1' + Y1' + (X1 - Y1) ≤ W
  · by_cases hB : X1 + Y1 + (Y2' - X2') ≤ W
    · exact caseI_sub p W _ _ _ _ _ _ _ _ h1 h2 hn hn' hd he H3 H4 hA hB
    · exact caseI_right p W hW _ _ _ _ _ _ _ _ h1 h2 hn hn' hnW hd he H3 (by omega)
  · exact caseI_left p W hW _ _ _ _ _ _ _ _ h1 h2 hn hn' hn'W hd he H4 (by omega)

/-! # PACKAGE 4 : Cases II and III of AT -/

/-- Case II, first step: `δ1 = δ2` and `ε1 ≠ ε2` force `δ = 0`. -/
lemma delta_zero (p X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (hn : X1 + Y1 = X2 + Y2) (hn' : X1' + Y1' = X2' + Y2')
    (hd : Y1 = Y2) (hne : X1' ≠ X2') : X1 = Y1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  have hX : X1 = X2 := by omega
  subst hd hX
  by_contra hcon
  have A7 : (X1 : ℤ) * Y1' + X1' * Y1 = p := by exact_mod_cast a7
  have B7 : (X1 : ℤ) * Y2' + X2' * Y1 = p := by exact_mod_cast b7
  have HN' : (Y1' : ℤ) = X2' + Y2' - X1' := by omega
  rw [HN'] at A7
  have key : ((X1 : ℤ) - Y1) * ((X2' : ℤ) - X1') = 0 := by linear_combination A7 - B7
  rcases mul_eq_zero.mp key with h | h <;> omega

/-- For `X = Y = h`: `b = n' - 2 * max X' (Y' % h)`. -/
lemma bQ_square (p h X' Y' : ℕ) (hNF : NF p h h X' Y') :
    bQ h h X' Y' + 2 * max X' (Y' % h) = X' + Y' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hNF
  have hb : bQ h h X' Y' = min (Y' - X') ((Y' / h) * (h + h) - (Y' - X')) := rfl
  have hdm : h * (Y' / h) + Y' % h = Y' := Nat.div_add_mod Y' h
  have hml : Y' % h < h := Nat.mod_lt _ (by omega)
  have hc : 1 ≤ Y' / h := Nat.div_pos (le_of_lt a6) (by omega)
  rw [hb]
  generalize Y' / h = c at hdm hc ⊢
  generalize Y' % h = m at hdm hml ⊢
  have e1 : c * (h + h) = 2 * (h * c) := by ring
  have e2 : h ≤ h * c := Nat.le_mul_of_pos_right _ hc
  rw [e1]
  simp only [min_def, max_def]
  split_ifs <;> omega

/-- Case II, branch `b1 = b2`. -/
lemma caseII_A (p h X1' Y1' X2' Y2' : ℕ) (h1 : NF p h h X1' Y1') (h2 : NF p h h X2' Y2')
    (hn' : X1' + Y1' = X2' + Y2') (hlt : X2' < X1')
    (hb : bQ h h X1' Y1' = bQ h h X2' Y2') :
    (h : ℤ) ∣ (X1' : ℤ) + X2' - (X1' + Y1') := by
  have s1 := bQ_square p h X1' Y1' h1
  have s2 := bQ_square p h X2' Y2' h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  have hd1 : h * (Y1' / h) + Y1' % h = Y1' := Nat.div_add_mod Y1' h
  have hd2 : h * (Y2' / h) + Y2' % h = Y2' := Nat.div_add_mod Y2' h
  rw [hb] at s1
  generalize bQ h h X2' Y2' = B at s1 s2
  generalize Y1' / h = c1 at hd1
  generalize Y1' % h = m1 at hd1 s1
  generalize Y2' / h = c2 at hd2
  generalize Y2' % h = m2 at hd2 s2
  have hmax : max X1' m1 = max X2' m2 := by omega
  have hn'z : (X1' : ℤ) + Y1' = X2' + Y2' := by exact_mod_cast hn'
  rcases le_or_gt m1 X1' with hle | hgt
  · have hm2 : m2 = X1' := by
      rw [max_eq_left hle] at hmax
      rcases le_total X2' m2 with h3 | h3
      · rw [max_eq_right h3] at hmax
        omega
      · rw [max_eq_left h3] at hmax
        omega
    refine ⟨-(c2 : ℤ), ?_⟩
    have h4 : (Y2' : ℤ) = h * c2 + X1' := by
      rw [← hm2]
      exact_mod_cast hd2.symm
    linarith
  · exfalso
    have hm2 : m2 = m1 := by
      rw [max_eq_right (le_of_lt hgt)] at hmax
      rcases le_total X2' m2 with h3 | h3
      · rw [max_eq_right h3] at hmax
        omega
      · rw [max_eq_left h3] at hmax
        omega
    subst hm2
    have h5 : h * c1 < h * c2 := by omega
    have hc : c1 < c2 := lt_of_mul_lt_mul_left h5 (Nat.zero_le h)
    have h6 : h * (c1 + 1) ≤ h * c2 := Nat.mul_le_mul_left h hc
    have e : h * (c1 + 1) = h * c1 + h := by ring
    omega

/-- Case II, branch `n + b1 > W` (visibility V4: `h ≤ 4`). -/
lemma caseII_B (p W : ℕ) (hW : p + 2 ≤ 3 * W) (h X1' Y1' X2' Y2' : ℕ)
    (h1 : NF p h h X1' Y1') (h2 : NF p h h X2' Y2')
    (hn' : X1' + Y1' = X2' + Y2') (hlt : X2' < X1')
    (hb : W < h + h + bQ h h X1' Y1') :
    (h : ℤ) ∣ (X1' : ℤ) + X2' - (X1' + Y1') := by
  have hbq : bQ h h X1' Y1' ≤ Y1' - X1' := min_le_left _ _
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  have A7 : (h : ℤ) * Y1' + X1' * h = p := by exact_mod_cast a7
  have hv : (h : ℤ) * Y1' + X1' * h + 5 ≤ 3 * (2 * h + Y1' - X1') := by omega
  have hh : h ≤ 4 := by
    by_contra hcon
    have h5 : (5 : ℤ) ≤ h := by omega
    have hY : (h : ℤ) + 1 ≤ Y1' := by omega
    have hX : (2 : ℤ) ≤ X1' := by omega
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ (h : ℤ) - 3) (by omega : (0 : ℤ) ≤ (Y1' : ℤ) - (h + 1)),
      mul_nonneg (by omega : (0 : ℤ) ≤ (h : ℤ) + 3) (by omega : (0 : ℤ) ≤ (X1' : ℤ) - 2),
      mul_pos (by omega : (0 : ℤ) < (h : ℤ) - 2) (by omega : (0 : ℤ) < (h : ℤ) - 4)]
  have hX1' : 2 ≤ X1' := by omega
  have h3 : 3 ≤ h := by omega
  interval_cases h
  · have e1 : X1' = 2 := by omega
    have e2 : X2' = 1 := by omega
    subst e1 e2
    have n1 : ¬ 3 ∣ Y1' := fun hd => by
      have h6 := Nat.Coprime.eq_one_of_dvd a9 hd
      omega
    have n2 : ¬ 3 ∣ Y2' := fun hd => by
      have h6 := Nat.Coprime.eq_one_of_dvd b9 hd
      omega
    push_cast
    omega
  · exfalso
    push_cast at hv
    have e1 : X1' = 2 := by omega
    subst e1
    exact absurd a8 (by decide)

/-- Case II (`δ1 = δ2`, `ε1 ≠ ε2`). -/
lemma caseII (p W : ℕ) (hW : p + 2 ≤ 3 * W) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (hn : X1 + Y1 = X2 + Y2) (hn' : X1' + Y1' = X2' + Y2')
    (hd : Y1 = Y2) (hne : X1' ≠ X2')
    (H4 : X1 + Y1 + bQ X1 Y1 X1' Y1' ≤ W ∨ X2 + Y2 + bQ X2 Y2 X2' Y2' ≤ W →
      bQ X1 Y1 X1' Y1' = bQ X2 Y2 X2' Y2') :
    X1 = Y1 ∧ X2 = Y2 ∧ X1 = X2 ∧ X1' + Y1' = X2' + Y2' ∧
      (X1 : ℤ) ∣ (X1' : ℤ) + X2' - (X1' + Y1') := by
  have hXY := delta_zero p X1 Y1 X1' Y1' X2 Y2 X2' Y2' h1 h2 hn hn' hd hne
  have hX : X1 = X2 := by omega
  have hXY2 : X2 = Y2 := by omega
  refine ⟨hXY, hXY2, hX, hn', ?_⟩
  subst hd hX
  subst hXY
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have key : (X1 : ℤ) ∣ (X2' : ℤ) + X1' - (X2' + Y2') := by
      by_cases hc : X1 + X1 + bQ X1 X1 X2' Y2' ≤ W ∨ X1 + X1 + bQ X1 X1 X1' Y1' ≤ W
      · exact caseII_A p X1 X2' Y2' X1' Y1' h2 h1 hn'.symm hlt (H4 hc.symm).symm
      · exact caseII_B p W hW X1 X2' Y2' X1' Y1' h2 h1 hn'.symm hlt (by omega)
    have e : (X1' : ℤ) + X2' - (X1' + Y1') = (X2' : ℤ) + X1' - (X2' + Y2') := by
      have hz : (X1' : ℤ) + Y1' = X2' + Y2' := by exact_mod_cast hn'
      linarith
    rw [e]
    exact key
  · by_cases hc : X1 + X1 + bQ X1 X1 X1' Y1' ≤ W ∨ X1 + X1 + bQ X1 X1 X2' Y2' ≤ W
    · exact caseII_A p X1 X1' Y1' X2' Y2' h1 h2 hn' hgt (H4 hc)
    · exact caseII_B p W hW X1 X1' Y1' X2' Y2' h1 h2 hn' hgt (by omega)

/-- Case III (`ε1 = ε2`, `δ1 ≠ δ2`): `caseII` for the transposed forms. -/
lemma caseIII (p W : ℕ) (hW : p + 2 ≤ 3 * W) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (hn : X1 + Y1 = X2 + Y2) (hn' : X1' + Y1' = X2' + Y2')
    (he : X1' = X2') (hne : Y1 ≠ Y2)
    (H3 : X1' + Y1' + aQ X1 Y1 X1' Y1' ≤ W ∨ X2' + Y2' + aQ X2 Y2 X2' Y2' ≤ W →
      aQ X1 Y1 X1' Y1' = aQ X2 Y2 X2' Y2') :
    X1' = Y1' ∧ X2' = Y2' ∧ X1' = X2' ∧ X1 + Y1 = X2 + Y2 ∧
      (X1' : ℤ) ∣ (Y1 : ℤ) + Y2 - (X1 + Y1) := by
  have h := caseII p W hW Y1' X1' Y1 X1 Y2' X2' Y2 X2 (NF_swap _ _ _ _ _ h1)
    (NF_swap _ _ _ _ _ h2) (by omega) (by omega) he hne
    (fun hw => H3 (by
      have e1 : bQ Y1' X1' Y1 X1 = aQ X1 Y1 X1' Y1' := rfl
      have e2 : bQ Y2' X2' Y2 X2 = aQ X2 Y2 X2' Y2' := rfl
      rw [e1, e2] at hw
      omega))
  obtain ⟨k1, k2, k3, k4, k5⟩ := h
  refine ⟨k1.symm, k2.symm, he, hn, ?_⟩
  rw [← k1]
  have e : (Y1 : ℤ) + Y2 - (X1 + Y1) = (Y1 : ℤ) + Y2 - (Y1 + X1) := by ring
  rw [e]
  exact k5

/-! # ASSEMBLY (written by the lead; nothing below needs work) -/

/-- Lemma 2. -/
lemma exists_NF (p : ℕ) (hp : 3 ≤ p) (q qi : ZMod p) (hq : q * qi = 1)
    (h1 : q ≠ 1) (hm1 : q ≠ -1) :
    ∃ X Y X' Y' : ℕ, NF p X Y X' Y' ∧ (Rep p q X Y X' Y' ∨ Rep p qi X Y X' Y') := by
  obtain ⟨r0, σ, hσ, h2, hr, hqr⟩ := small_inverse p hp q qi hq h1 hm1
  have hst := euclid_start p q σ r0 hσ h2 hr hqr
  have hσ' : (-σ = 1 ∨ -σ = -1) := by
    rcases hσ with e | e
    · right; rw [e]
    · left; rw [e, neg_neg]
  obtain ⟨t, A, B, A', B', ht, hSt, hle⟩ :=
    euclid_loop p q (p % r0) (-σ) r0 1 (p / r0) hσ' hst
  rcases ht with e | e
  · subst e
    obtain ⟨hNF, hRep⟩ := euclid_finish_pos p q qi hq A B A' B' hSt hle
    exact ⟨B', A', B, A, hNF, Or.inr hRep⟩
  · subst e
    obtain ⟨hNF, hRep⟩ := euclid_finish_neg p q A B A' B' hSt hle
    exact ⟨A, B, A', B', hNF, Or.inl hRep⟩

/-- Lemma P, first quadrant. -/
lemma PA (p X Y X' Y' : ℕ) (q : ZMod p) (hNF : NF p X Y X' Y') (hRep : Rep p q X Y X' Y') :
    Profile (F p q) (X' + Y') (aQ X Y X' Y') :=
  ⟨fun k hk => PA_zero p X Y X' Y' q hNF hRep k hk,
   fun k hk1 hk2 => PA_mid p X Y X' Y' q hNF hRep k hk1 hk2,
   PA_top p X Y X' Y' q hNF hRep⟩

/-- Lemma P, fourth quadrant: transposition and `F_inv`. -/
lemma PB (p X Y X' Y' : ℕ) (q qi : ZMod p) (hNF : NF p X Y X' Y') (hRep : Rep p q X Y X' Y')
    (hq : q * qi = 1) : Profile (F p (-q)) (X + Y) (bQ X Y X' Y') := by
  have h1 := PA p Y' X' Y X (-qi) (NF_swap p X Y X' Y' hNF) (Rep_swap p X Y X' Y' q qi hq hRep)
  have hF : F p (-qi) = F p (-q) := by
    funext k
    exact F_inv p k (-q) (-qi) (by rw [neg_mul_neg]; exact hq)
  rw [hF, Nat.add_comm Y X] at h1
  exact h1

/-- Theorem AT. -/
theorem AT (p W : ℕ) (hW : p + 2 ≤ 3 * W) (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (h1 : NF p X1 Y1 X1' Y1') (h2 : NF p X2 Y2 X2' Y2')
    (H1 : X1' + Y1' ≤ W ∨ X2' + Y2' ≤ W → X1' + Y1' = X2' + Y2')
    (H2 : X1 + Y1 ≤ W ∨ X2 + Y2 ≤ W → X1 + Y1 = X2 + Y2)
    (H3 : X1' + Y1' = X2' + Y2' →
      (X1' + Y1' + aQ X1 Y1 X1' Y1' ≤ W ∨ X2' + Y2' + aQ X2 Y2 X2' Y2' ≤ W) →
      aQ X1 Y1 X1' Y1' = aQ X2 Y2 X2' Y2')
    (H4 : X1 + Y1 = X2 + Y2 →
      (X1 + Y1 + bQ X1 Y1 X1' Y1' ≤ W ∨ X2 + Y2 + bQ X2 Y2 X2' Y2' ≤ W) →
      bQ X1 Y1 X1' Y1' = bQ X2 Y2 X2' Y2') :
    (X1 = X2 ∧ Y1 = Y2 ∧ X1' = X2' ∧ Y1' = Y2') ∨
    (X1 = Y1 ∧ X2 = Y2 ∧ X1 = X2 ∧ X1' + Y1' = X2' + Y2' ∧
      (X1 : ℤ) ∣ (X1' : ℤ) + X2' - (X1' + Y1')) ∨
    (X1' = Y1' ∧ X2' = Y2' ∧ X1' = X2' ∧ X1 + Y1 = X2 + Y2 ∧
      (X1' : ℤ) ∣ (Y1 : ℤ) + Y2 - (X1 + Y1)) := by
  by_cases hbig' : W < X1' + Y1' ∧ W < X2' + Y2'
  · exact Or.inl (AT_big_n' p W hW _ _ _ _ _ _ _ _ h1 h2 hbig'.1 hbig'.2 H2)
  have hn' : X1' + Y1' = X2' + Y2' := H1 (by omega)
  by_cases hbig : W < X1 + Y1 ∧ W < X2 + Y2
  · exact Or.inl (AT_big_n p W hW _ _ _ _ _ _ _ _ h1 h2 hbig.1 hbig.2 H1)
  have hn : X1 + Y1 = X2 + Y2 := H2 (by omega)
  have hn'W : X1' + Y1' ≤ W := by omega
  have hnW : X1 + Y1 ≤ W := by omega
  have H3' := H3 hn'
  have H4' := H4 hn
  by_cases hY : Y1 = Y2
  · by_cases hX : X1' = X2'
    · left
      omega
    · right; left
      exact caseII p W hW _ _ _ _ _ _ _ _ h1 h2 hn hn' hY hX H4'
  · by_cases hX : X1' = X2'
    · right; right
      exact caseIII p W hW _ _ _ _ _ _ _ _ h1 h2 hn hn' hX hY H3'
    · exfalso
      rcases Nat.lt_or_gt_of_ne hY with hlt | hgt
      · have he := order_flip p X2 Y2 X2' Y2' X1 Y1 X1' Y1' h2 h1 hn.symm hn'.symm hlt
          (Ne.symm hX)
        exact caseI p W hW X2 Y2 X2' Y2' X1 Y1 X1' Y1' h2 h1 hn.symm hn'.symm (by omega)
          (by omega) hlt he (fun hw => (H3' hw.symm).symm) (fun hw => (H4' hw.symm).symm)
      · have he := order_flip p X1 Y1 X1' Y1' X2 Y2 X2' Y2' h1 h2 hn hn' hgt hX
        exact caseI p W hW X1 Y1 X1' Y1' X2 Y2 X2' Y2' h1 h2 hn hn' hnW hn'W hgt he H3' H4'

/-- CLASSIFICATION for two units with given normal forms. -/
theorem core (p : ℕ) (q r : (ZMod p)ˣ) (W : ℕ) (hW : p + 2 ≤ 3 * W)
    (h : ∀ k : ℕ, 2 ≤ k → k ≤ W → S p (q : ZMod p) k = S p (r : ZMod p) k)
    (X1 Y1 X1' Y1' X2 Y2 X2' Y2' : ℕ)
    (hNF1 : NF p X1 Y1 X1' Y1') (hNF2 : NF p X2 Y2 X2' Y2')
    (hRep1 : Rep p (q : ZMod p) X1 Y1 X1' Y1') (hRep2 : Rep p (r : ZMod p) X2 Y2 X2' Y2') :
    r = q ∨ r = q⁻¹ := by
  have hqi : (q : ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by simp
  have hri : (r : ZMod p) * ((r⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by simp
  have PA1 := PA p X1 Y1 X1' Y1' (q : ZMod p) hNF1 hRep1
  have PA2 := PA p X2 Y2 X2' Y2' (r : ZMod p) hNF2 hRep2
  have PB1 := PB p X1 Y1 X1' Y1' (q : ZMod p) _ hNF1 hRep1 hqi
  have PB2 := PB p X2 Y2 X2' Y2' (r : ZMod p) _ hNF2 hRep2 hri
  have hA : ∀ k, 2 ≤ k → k ≤ W → F p (q : ZMod p) k = F p (r : ZMod p) k :=
    fun k h2 hk => congrArg Prod.fst (h k h2 hk)
  have hB : ∀ k, 2 ≤ k → k ≤ W → F p (-(q : ZMod p)) k = F p (-(r : ZMod p)) k :=
    fun k h2 hk => congrArg Prod.snd (h k h2 hk)
  obtain ⟨hn1, hn1', -, -, -⟩ := NF_bounds p X1 Y1 X1' Y1' hNF1
  obtain ⟨hn2, hn2', -, -, -⟩ := NF_bounds p X2 Y2 X2' Y2' hNF2
  have H1 : X1' + Y1' ≤ W ∨ X2' + Y2' ≤ W → X1' + Y1' = X2' + Y2' :=
    fun hw => profile_n _ _ _ _ _ _ W PA1 PA2 hn1' hn2' hA hw
  have H2 : X1 + Y1 ≤ W ∨ X2 + Y2 ≤ W → X1 + Y1 = X2 + Y2 :=
    fun hw => profile_n _ _ _ _ _ _ W PB1 PB2 hn1 hn2 hB hw
  have H3 : X1' + Y1' = X2' + Y2' →
      (X1' + Y1' + aQ X1 Y1 X1' Y1' ≤ W ∨ X2' + Y2' + aQ X2 Y2 X2' Y2' ≤ W) →
      aQ X1 Y1 X1' Y1' = aQ X2 Y2 X2' Y2' := by
    intro he hw
    rw [← he] at PA2 hw
    exact profile_a _ _ _ _ _ W PA1 PA2 hn1' hA hw
  have H4 : X1 + Y1 = X2 + Y2 →
      (X1 + Y1 + bQ X1 Y1 X1' Y1' ≤ W ∨ X2 + Y2 + bQ X2 Y2 X2' Y2' ≤ W) →
      bQ X1 Y1 X1' Y1' = bQ X2 Y2 X2' Y2' := by
    intro he hw
    rw [← he] at PB2 hw
    exact profile_a _ _ _ _ _ W PB1 PB2 hn1 hB hw
  rcases AT p W hW X1 Y1 X1' Y1' X2 Y2 X2' Y2' hNF1 hNF2 H1 H2 H3 H4 with
    ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩
  · left
    subst e1 e2 e3 e4
    exact Units.ext (rep_unique p X1 Y1 X1' Y1' _ _ hNF1 hRep2 hRep1)
  · right
    have hmul : (q : ZMod p) * (r : ZMod p) = 1 :=
      swap_h p X1 Y1 X1' Y1' X2 Y2 X2' Y2' _ _ hNF1 hNF2 hRep1 hRep2 e1 e2 e3 e4 e5
    have hmul' : q * r = 1 := Units.ext (by rw [Units.val_mul, hmul, Units.val_one])
    exact eq_inv_of_mul_eq_one_right hmul'
  · right
    have hmul : (q : ZMod p) * (r : ZMod p) = 1 :=
      swap_h' p X1 Y1 X1' Y1' X2 Y2 X2' Y2' _ _ hNF1 hNF2 hRep1 hRep2 e1 e2 e3 e4 e5
    have hmul' : q * r = 1 := Units.ext (by rw [Units.val_mul, hmul, Units.val_one])
    exact eq_inv_of_mul_eq_one_right hmul'

/-- CLASSIFICATION. -/
theorem classification (p : ℕ) (hp : 3 ≤ p) (q r : (ZMod p)ˣ)
    (h : ∀ k : ℕ, 2 ≤ k → 3 * k ≤ p + 4 → S p (q : ZMod p) k = S p (r : ZMod p) k) :
    r = q ∨ r = q⁻¹ := by
  by_cases htriv : (q : ZMod p) = 1 ∨ (q : ZMod p) = -1 ∨ (r : ZMod p) = 1 ∨ (r : ZMod p) = -1
  · left
    exact (Units.ext (trivial_units p _ _ (h 2 le_rfl (by omega)) htriv)).symm
  · have hq1 : (q : ZMod p) ≠ 1 := fun e => htriv (Or.inl e)
    have hqm1 : (q : ZMod p) ≠ -1 := fun e => htriv (Or.inr (Or.inl e))
    have hr1 : (r : ZMod p) ≠ 1 := fun e => htriv (Or.inr (Or.inr (Or.inl e)))
    have hrm1 : (r : ZMod p) ≠ -1 := fun e => htriv (Or.inr (Or.inr (Or.inr e)))
    have hqi : (q : ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by simp
    have hri : (r : ZMod p) * ((r⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by simp
    obtain ⟨X1, Y1, X1', Y1', hNF1, hRep1⟩ := exists_NF p hp _ _ hqi hq1 hqm1
    obtain ⟨X2, Y2, X2', Y2', hNF2, hRep2⟩ := exists_NF p hp _ _ hri hr1 hrm1
    have hW : p + 2 ≤ 3 * ((p + 4) / 3) := by omega
    have hk : ∀ k, k ≤ (p + 4) / 3 → 3 * k ≤ p + 4 := by
      intro k hk
      omega
    rcases hRep1 with hRep1 | hRep1 <;> rcases hRep2 with hRep2 | hRep2
    · exact core p q r _ hW (fun k h2 hk' => h k h2 (hk k hk')) _ _ _ _ _ _ _ _
        hNF1 hNF2 hRep1 hRep2
    · have hc := core p q r⁻¹ _ hW
        (fun k h2 hk' => by rw [S_inv]; exact h k h2 (hk k hk')) _ _ _ _ _ _ _ _
        hNF1 hNF2 hRep1 hRep2
      rcases hc with e | e
      · right
        rw [← e, inv_inv]
      · left
        exact inv_injective e
    · have hc := core p q⁻¹ r _ hW
        (fun k h2 hk' => by rw [S_inv]; exact h k h2 (hk k hk')) _ _ _ _ _ _ _ _
        hNF1 hNF2 hRep1 hRep2
      rcases hc with e | e
      · right
        exact e
      · left
        rw [e, inv_inv]
    · have hc := core p q⁻¹ r⁻¹ _ hW
        (fun k h2 hk' => by rw [S_inv, S_inv]; exact h k h2 (hk k hk')) _ _ _ _ _ _ _ _
        hNF1 hNF2 hRep1 hRep2
      rcases hc with e | e
      · left
        exact inv_injective e
      · right
        rw [inv_inv] at e
        rw [← e, inv_inv]

theorem final :
    type_of% @OMA.S_how_soon_must_two_lens_space_counting_sequences_differ_p_0050.main :=
  reduction (fun p hp q r h => classification p hp q r h)

end TeamWork

theorem OMA.solution : type_of% @OMA.S_how_soon_must_two_lens_space_counting_sequences_differ_p_0050.main := by
  exact TeamWork.final
