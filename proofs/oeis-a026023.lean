import OMAStatements.S_oeis_a026023
import Mathlib

-- Credit: @hermitokatt (Lean proof with Claude Code)

/-!
Proof of R. J. Mathar's recurrence for A026023 (nonnegative ±1 walks of length n from 3).

1. Splitting a walk at its last step gives a Pascal-like recursion for the number `c L y` of
   walks of length `L` from `3` to `y`; it vanishes for `L + y` even and for `y > L + 3`.
2. Reflection principle: `c L y = B L (m-1) - B L (m+3)` when `L + y = 2m + 1`.
3. `a n` is the sum of `c n y` over the end value `y`, and `S (L+1) + c L 0 = 2 S L`.
4. Hence `a (2k) = C(2k+2, k)` and `a (2k+1) = 2 C(2k+2, k)`; the recurrence is then a
   rational-function identity (`field_simp`, `ring`) in each parity case.
-/

namespace OMA.A026023Proof

open OMA.S_oeis_a026023

/-- Walks on `N` positions from `3` to `y` with steps `±1`, staying nonnegative. -/
def W (N y : ℕ) : Set (Fin N → ℕ) :=
  {s | (∀ i : Fin N, i.val = 0 → s i = 3) ∧
       (∀ i : Fin N, i.val = N - 1 → s i = y) ∧
       (∀ i j : Fin N, j.val = i.val + 1 → |(s j : ℤ) - (s i : ℤ)| = 1)}

/-- Extend a walk on `L+1` positions by a last value `y`. -/
def ext (L y : ℕ) (t : Fin (L + 1) → ℕ) : Fin (L + 2) → ℕ :=
  fun i => if h : i.val < L + 1 then t ⟨i.val, h⟩ else y

theorem ext_inj (L y : ℕ) : Function.Injective (ext L y) := by
  intro t t' h
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  simpa [ext, i.isLt] using this

theorem abs_one {a b : ℤ} : |a - b| = 1 ↔ a = b + 1 ∨ a + 1 = b := by
  rw [abs_eq zero_le_one]; omega

theorem mem_W_succ (L y : ℕ) (s : Fin (L + 2) → ℕ) :
    s ∈ W (L + 2) y ↔ ∃ z t, t ∈ W (L + 1) z ∧ |(y : ℤ) - z| = 1 ∧ ext L y t = s := by
  constructor
  · rintro ⟨h0, hN, hs⟩
    refine ⟨s ⟨L, by omega⟩, fun i => s ⟨i.val, by omega⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi; exact h0 _ hi
    · intro i hi; exact congrArg s (Fin.ext (by simp at hi ⊢; omega))
    · intro i j hij; exact hs _ _ hij
    · have h1 := hs ⟨L, by omega⟩ ⟨L + 1, by omega⟩ rfl
      rw [hN ⟨L + 1, by omega⟩ (by simp)] at h1
      exact h1
    · funext i
      by_cases h : i.val < L + 1
      · simp [ext, h]
      · simp only [ext, h, dite_false]
        exact (hN i (by omega)).symm
  · rintro ⟨z, t, ⟨h0, hN, hs⟩, hz, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [ext, show i.val < L + 1 by omega, dite_true]
      exact h0 _ hi
    · intro i hi
      simp only [ext, show ¬ i.val < L + 1 by omega, dite_false]
    · intro i j hij
      by_cases hj : j.val < L + 1
      · simp only [ext, hj, show i.val < L + 1 by omega, dite_true]
        exact hs ⟨i.val, by omega⟩ ⟨j.val, hj⟩ hij
      · simp only [ext, hj, show i.val < L + 1 by omega, dite_true, dite_false]
        rw [hN ⟨i.val, by omega⟩ (by simp; omega)]
        exact hz

theorem W_zero (L : ℕ) : W (L + 2) 0 = ext L 0 '' W (L + 1) 1 := by
  ext s
  rw [mem_W_succ]
  constructor
  · rintro ⟨z, t, ht, hz, rfl⟩
    rw [abs_one] at hz
    obtain rfl : z = 1 := by omega
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1, t, ht, by norm_num, rfl⟩

theorem W_pos (L y : ℕ) :
    W (L + 2) (y + 1) = ext L (y + 1) '' W (L + 1) (y + 2) ∪ ext L (y + 1) '' W (L + 1) y := by
  ext s
  rw [mem_W_succ]
  constructor
  · rintro ⟨z, t, ht, hz, rfl⟩
    rw [abs_one] at hz
    rcases hz with hz | hz
    · obtain rfl : z = y := by omega
      exact Or.inr ⟨t, ht, rfl⟩
    · obtain rfl : z = y + 2 := by omega
      exact Or.inl ⟨t, ht, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨y + 2, t, ht, by rw [abs_one]; push_cast; omega, rfl⟩
    · exact ⟨y, t, ht, by rw [abs_one]; push_cast; omega, rfl⟩

theorem W_finite (L : ℕ) : ∀ y, (W (L + 1) y).Finite := by
  induction L with
  | zero =>
    intro y
    apply Set.Subsingleton.finite
    intro s hs s' hs'
    funext i
    rw [hs.1 i (by omega), hs'.1 i (by omega)]
  | succ L ih =>
    intro y
    cases y with
    | zero => rw [W_zero]; exact (ih 1).image _
    | succ y => rw [W_pos]; exact ((ih _).image _).union ((ih _).image _)

/-- `c L y`: the number of walks on `L+1` positions from `3` to `y`. -/
noncomputable def c (L y : ℕ) : ℕ := (W (L + 1) y).ncard

theorem c_zero (L : ℕ) : c (L + 1) 0 = c L 1 := by
  unfold c
  rw [W_zero, Set.ncard_image_of_injective _ (ext_inj _ _)]

theorem c_pos (L y : ℕ) : c (L + 1) (y + 1) = c L (y + 2) + c L y := by
  unfold c
  rw [W_pos, Set.ncard_union_eq _ ((W_finite _ _).image _) ((W_finite _ _).image _),
    Set.ncard_image_of_injective _ (ext_inj _ _), Set.ncard_image_of_injective _ (ext_inj _ _)]
  rw [Set.disjoint_left]
  rintro s ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
  have e := congrFun h ⟨L, by omega⟩
  simp only [ext, show L < L + 1 by omega, dite_true] at e
  rw [ht.2.1 ⟨L, by omega⟩ (by simp), ht'.2.1 ⟨L, by omega⟩ (by simp)] at e
  omega

/-- Binomial coefficient with an integer lower index, zero below `0`. -/
def B (L : ℕ) (k : ℤ) : ℤ := if 0 ≤ k then (L.choose k.toNat : ℤ) else 0

theorem B_nat (L t : ℕ) : B L t = L.choose t := by simp [B]

theorem B_succ (L : ℕ) (k : ℤ) : B (L + 1) k = B L (k - 1) + B L k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · simp only [B, if_neg (show ¬ (0:ℤ) ≤ k by omega), if_neg (show ¬ (0:ℤ) ≤ k - 1 by omega)]
    ring
  · simp [B]
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 1 := ⟨(k - 1).toNat, by omega⟩
    rw [show (t : ℤ) + 1 - 1 = (t : ℤ) by ring, show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by push_cast; ring,
      B_nat, B_nat, B_nat, Nat.choose_succ_succ']
    push_cast; ring

theorem B_symm (L : ℕ) (k₁ k₂ : ℤ) (h : k₁ + k₂ = L) : B L k₁ = B L k₂ := by
  by_cases h₁ : 0 ≤ k₁
  · by_cases h₂ : 0 ≤ k₂
    · obtain ⟨t₁, rfl⟩ : ∃ t : ℕ, k₁ = t := ⟨k₁.toNat, by omega⟩
      obtain ⟨t₂, rfl⟩ : ∃ t : ℕ, k₂ = t := ⟨k₂.toNat, by omega⟩
      rw [B_nat, B_nat]
      exact_mod_cast Nat.choose_symm_of_eq_add (show L = t₁ + t₂ by omega)
    · simp only [B, h₁, h₂, if_true, if_false]
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · by_cases h₂ : 0 ≤ k₂
    · simp only [B, h₁, h₂, if_true, if_false]
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · simp [B, h₁, h₂]

theorem B_zero (k : ℤ) : B 0 k = if k = 0 then 1 else 0 := by
  by_cases h1 : 0 ≤ k
  · by_cases h2 : k = 0
    · subst h2; simp [B]
    · simp only [B, h1, h2, if_true, if_false]
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · simp [B, h1, show k ≠ 0 by omega]


theorem W1_ne (y : ℕ) (hy : y ≠ 3) : W 1 y = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hs
  exact hy ((hs.2.1 0 (by simp)).symm.trans (hs.1 0 rfl))

theorem W1_three : W 1 3 = {fun _ => 3} := by
  ext s
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hs; funext i; exact hs.1 i (by omega)
  · rintro rfl
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro i j hij; omega

theorem c0 (y : ℕ) : c 0 y = if y = 3 then 1 else 0 := by
  by_cases hy : y = 3
  · subst hy; simp [c, W1_three]
  · simp [c, W1_ne y hy, hy]

/-- Parity: a walk of length `L` from `3` ends at `y` only if `L + y` is odd. -/
theorem c_par (L : ℕ) : ∀ y, (L + y) % 2 = 0 → c L y = 0 := by
  induction L with
  | zero => intro y hy; rw [c0, if_neg (show y ≠ 3 by omega)]
  | succ L ih =>
    intro y hy
    cases y with
    | zero => rw [c_zero, ih 1 (by omega)]
    | succ y => rw [c_pos, ih (y + 2) (by omega), ih y (by omega)]

/-- A walk of length `L` from `3` ends at most at `L + 3`. -/
theorem c_top (L : ℕ) : ∀ y, L + 3 < y → c L y = 0 := by
  induction L with
  | zero => intro y hy; rw [c0, if_neg (show y ≠ 3 by omega)]
  | succ L ih =>
    intro y hy
    cases y with
    | zero => omega
    | succ y => rw [c_pos, ih (y + 2) (by omega), ih y (by omega)]

/-- The reflection principle: walks of length `L` from `3` to `y`. -/
theorem c_closed (L : ℕ) : ∀ (y : ℕ) (m : ℤ), (L : ℤ) + y = 2 * m + 1 →
    (c L y : ℤ) = B L (m - 1) - B L (m + 3) := by
  induction L with
  | zero =>
    intro y m h
    rw [c0, B_zero, B_zero]
    split_ifs <;> omega
  | succ L ih =>
    intro y m h
    cases y with
    | zero =>
      rw [c_zero, ih 1 m (by push_cast at h ⊢; omega), B_succ, B_succ,
        B_symm L (m - 1 - 1) (m + 3 - 1) (by push_cast at h; omega)]
      ring
    | succ y =>
      rw [c_pos]
      push_cast
      rw [ih (y + 2) m (by push_cast at h ⊢; omega), ih y (m - 1) (by push_cast at h ⊢; omega),
        B_succ, B_succ, show m - 1 + 3 = m + 3 - 1 by ring]
      ring

theorem mem_W_last (n : ℕ) (s : Fin (n + 1) → ℕ) (hs : s ∈ walks n) :
    s ∈ W (n + 1) (s (Fin.last n)) :=
  ⟨hs.1, fun i hi => congrArg s (Fin.ext (by rw [Fin.val_last]; omega)), hs.2⟩

theorem last_lt (n : ℕ) (s : Fin (n + 1) → ℕ) (hs : s ∈ walks n) : s (Fin.last n) < n + 4 := by
  by_contra hlt
  have h0 := c_top n (s (Fin.last n)) (by omega)
  rw [c, Set.ncard_eq_zero (W_finite n _)] at h0
  have hm := mem_W_last n s hs
  rw [h0] at hm
  exact hm

theorem walks_finite (n : ℕ) : (walks n).Finite := by
  apply ((Finset.range (n + 4)).finite_toSet.biUnion (fun y _ => W_finite n y)).subset
  intro s hs
  simp only [Finset.coe_range, Set.mem_Iio, Set.mem_iUnion, exists_prop]
  exact ⟨_, last_lt n s hs, mem_W_last n s hs⟩

/-- The total number of walks of length `L` from `3`. -/
noncomputable def S (L : ℕ) : ℤ := ∑ y ∈ Finset.range (L + 4), (c L y : ℤ)

theorem a_sum (n : ℕ) : a n = S n := by
  unfold a S
  rw [← Nat.cast_sum]
  congr 1
  rw [Set.ncard_eq_toFinset_card _ (walks_finite n),
    Finset.card_eq_sum_card_fiberwise (f := fun s => s (Fin.last n)) (t := Finset.range (n + 4))
      (fun s hs => Finset.mem_range.2 (last_lt n s ((walks_finite n).mem_toFinset.1 hs)))]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  unfold c
  rw [Set.ncard_eq_toFinset_card _ (W_finite n y)]
  congr 1
  ext s
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨hs, rfl⟩; exact mem_W_last n s hs
  · intro hs
    exact ⟨⟨hs.1, hs.2.2⟩, hs.2.1 _ (by simp)⟩

theorem t_succ (L : ℕ) :
    ∑ y ∈ Finset.range (L + 1 + 4), c (L + 1) y + c L 0 = 2 * ∑ y ∈ Finset.range (L + 4), c L y := by
  rw [show L + 1 + 4 = L + 4 + 1 by omega, Finset.sum_range_succ']
  simp only [c_pos, c_zero, Finset.sum_add_distrib]
  have e2 : ∑ y ∈ Finset.range (L + 6), c L y = ∑ y ∈ Finset.range (L + 5), c L (y + 1) + c L 0 :=
    Finset.sum_range_succ' _ _
  have e3 : ∑ y ∈ Finset.range (L + 5), c L (y + 1) =
      ∑ y ∈ Finset.range (L + 4), c L (y + 2) + c L 1 :=
    Finset.sum_range_succ' _ _
  have e4 : ∑ y ∈ Finset.range (L + 6), c L y = ∑ y ∈ Finset.range (L + 5), c L y + c L (L + 5) :=
    Finset.sum_range_succ _ _
  have e5 : ∑ y ∈ Finset.range (L + 5), c L y = ∑ y ∈ Finset.range (L + 4), c L y + c L (L + 4) :=
    Finset.sum_range_succ _ _
  rw [c_top L (L + 5) (by omega)] at e4
  rw [c_top L (L + 4) (by omega)] at e5
  omega

theorem S_succ (L : ℕ) : S (L + 1) + (c L 0 : ℤ) = 2 * S L := by
  unfold S
  exact_mod_cast t_succ L

theorem B_succ' (L : ℕ) (k j : ℤ) (h : j + 1 = k) : B (L + 1) k = B L j + B L k := by
  subst h; rw [B_succ, add_sub_cancel_right]

theorem key (k : ℕ) : (((2 * k + 4).choose (k + 1) : ℕ) : ℤ) =
    4 * (((2 * k + 2).choose k : ℕ) : ℤ) - B (2 * k + 1) ((k : ℤ) - 1) +
      B (2 * k + 1) ((k : ℤ) + 3) := by
  have h1 : (((2 * k + 4).choose (k + 1) : ℕ) : ℤ) = B (2 * k + 4) ((k : ℤ) + 1) := by
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, B_nat]
  have h2 : (((2 * k + 2).choose k : ℕ) : ℤ) = B (2 * k + 2) (k : ℤ) := (B_nat _ _).symm
  have s1 : B (2 * k + 4) ((k : ℤ) + 1) = B (2 * k + 3) (k : ℤ) + B (2 * k + 3) ((k : ℤ) + 1) :=
    B_succ' (2 * k + 3) _ _ rfl
  have s2 : B (2 * k + 3) (k : ℤ) = B (2 * k + 2) ((k : ℤ) - 1) + B (2 * k + 2) (k : ℤ) :=
    B_succ' (2 * k + 2) _ _ (by ring)
  have s3 : B (2 * k + 3) ((k : ℤ) + 1) = B (2 * k + 2) (k : ℤ) + B (2 * k + 2) ((k : ℤ) + 1) :=
    B_succ' (2 * k + 2) _ _ rfl
  have s4 : B (2 * k + 2) ((k : ℤ) - 1) =
      B (2 * k + 1) ((k : ℤ) - 2) + B (2 * k + 1) ((k : ℤ) - 1) :=
    B_succ' (2 * k + 1) _ _ (by ring)
  have s5 : B (2 * k + 2) (k : ℤ) = B (2 * k + 1) ((k : ℤ) - 1) + B (2 * k + 1) (k : ℤ) :=
    B_succ' (2 * k + 1) _ _ (by ring)
  have s6 : B (2 * k + 2) ((k : ℤ) + 1) = B (2 * k + 1) (k : ℤ) + B (2 * k + 1) ((k : ℤ) + 1) :=
    B_succ' (2 * k + 1) _ _ rfl
  have y1 : B (2 * k + 1) ((k : ℤ) - 2) = B (2 * k + 1) ((k : ℤ) + 3) :=
    B_symm _ _ _ (by push_cast; ring)
  have y2 : B (2 * k + 1) ((k : ℤ) + 1) = B (2 * k + 1) (k : ℤ) :=
    B_symm _ _ _ (by push_cast; ring)
  linarith

/-- `a (2k) = C(2k+2, k)` and `a (2k+1) = 2 C(2k+2, k)`. -/
theorem S_closed (k : ℕ) : S (2 * k) = (((2 * k + 2).choose k : ℕ) : ℤ) ∧
    S (2 * k + 1) = 2 * (((2 * k + 2).choose k : ℕ) : ℤ) := by
  induction k with
  | zero =>
    have h0 : S 0 = 1 := by simp [S, c0]
    refine ⟨by simpa using h0, ?_⟩
    have := S_succ 0
    rw [h0, c0] at this
    simp at this ⊢
    linarith
  | succ k ih =>
    have e1 := S_succ (2 * k + 1)
    rw [ih.2] at e1
    have hc := c_closed (2 * k + 1) 0 k (by omega)
    have hk := key k
    have h2 : S (2 * (k + 1)) = (((2 * (k + 1) + 2).choose (k + 1) : ℕ) : ℤ) := by
      rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      linarith
    refine ⟨h2, ?_⟩
    have e2 := S_succ (2 * (k + 1))
    rw [h2, c_par _ 0 (by omega)] at e2
    push_cast at e2
    linarith

theorem choose_step (i d : ℕ) :
    ((i + d + 2).choose (i + 1) : ℚ) =
      ((i + d).choose i : ℚ) * (((i : ℚ) + d + 2) * ((i : ℚ) + d + 1)) / (((i : ℚ) + 1) * ((d : ℚ) + 1)) := by
  rw [show i + d + 2 = (i + 1) + (d + 1) by ring, Nat.cast_add_choose, Nat.cast_add_choose,
    show (i + 1) + (d + 1) = (i + d) + 1 + 1 by ring]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

end OMA.A026023Proof

open OMA.S_oeis_a026023 OMA.A026023Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a026023.main := by
  intro n hn
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show 2 * (j + 2) - 1 = 2 * (j + 1) + 1 by omega, show 2 * (j + 2) - 2 = 2 * (j + 1) by omega,
      show 2 * (j + 2) - 3 = 2 * j + 1 by omega, a_sum, a_sum, a_sum, a_sum,
      (S_closed (j + 2)).1, (S_closed (j + 1)).2, (S_closed (j + 1)).1, (S_closed j).2]
    simp only [show 2 * (j + 2) + 2 = 2 * j + 6 by ring, show 2 * (j + 1) + 2 = 2 * j + 4 by ring]
    have p1 := choose_step j (j + 2)
    have p2 := choose_step (j + 1) (j + 3)
    simp only [show j + (j + 2) = 2 * j + 2 by ring, show 2 * j + 2 + 2 = 2 * j + 4 by ring,
      show j + 1 + (j + 3) = 2 * j + 4 by ring, show 2 * j + 4 + 2 = 2 * j + 6 by ring,
      show j + 1 + 1 = j + 2 by ring] at p1 p2
    push_cast at p1 p2 ⊢
    qify
    rw [p2, p1]
    field_simp
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (j + 1) + 1 - 1 = 2 * (j + 1) by omega, show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega,
      show 2 * (j + 1) + 1 - 3 = 2 * j by omega, a_sum, a_sum, a_sum, a_sum,
      (S_closed (j + 1)).2, (S_closed (j + 1)).1, (S_closed j).2, (S_closed j).1]
    simp only [show 2 * (j + 1) + 2 = 2 * j + 4 by ring]
    have p1 := choose_step j (j + 2)
    simp only [show j + (j + 2) = 2 * j + 2 by ring, show 2 * j + 2 + 2 = 2 * j + 4 by ring] at p1
    push_cast at p1 ⊢
    qify
    rw [p1]
    field_simp
    ring

