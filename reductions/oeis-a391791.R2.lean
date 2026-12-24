import OMAStatements.S_oeis_a391791

/-!
# Two baskets with a large lead

If every remaining coin c satisfies y + sum S ≤ x + 2 * c, assigning even one
coin to the first basket guarantees that basket wins or ties. The single
outcome in which every coin goes to the second basket has a payoff independent
of the player's choices. This gives an exact boundary value for the Bellman
recursion on basket differences.
-/

namespace OMA.R_oeis_a391791_R2
open OMA.S_oeis_a391791

private theorem supShift (S : Finset ℕ) (hS : S.Nonempty) (f g : ℕ → ℕ) (a b : ℕ)
    (h : ∀ c ∈ S, f c + a = g c + b) : S.sup f + a = S.sup g + b := by
  rw [Finset.sup_add hS, Finset.sup_add hS]
  apply le_antisymm
  · apply Finset.sup_le
    intro c hc
    rw [h c hc]
    exact Finset.le_sup (f := fun j => g j + b) hc
  · apply Finset.sup_le
    intro c hc
    rw [← h c hc]
    exact Finset.le_sup (f := fun j => f j + a) hc

theorem largeLead (k : ℕ) (S : Finset ℕ) (hk : S.card = k)
    (x y X Y : ℕ) (locked : Y + S.sum id ≤ X)
    (near : ∀ c ∈ S, y + S.sum id ≤ x + 2 * c) :
    U k S x y + 2 ^ k * X = U k S X Y + 2 ^ k * x + (y + S.sum id - x) := by
  induction k generalizing S x y X Y with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.mp hk
    subst S
    simp only [Finset.sum_empty, Nat.add_zero] at locked ⊢
    simp only [U, pow_zero, one_mul, max_eq_left locked]
    omega
  | succ k ih =>
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    have sum (c : ℕ) (hc : c ∈ S) : (S.erase c).sum id + c = S.sum id :=
      Finset.sum_erase_add _ _ hc
    have card (c : ℕ) (hc : c ∈ S) : (S.erase c).card = k := by
      rw [Finset.card_erase_of_mem hc, hk]; omega
    have left := supShift S hS
      (fun c => U k (S.erase c) (x + c) y) (fun c => U k (S.erase c) (X + c) Y)
      (2 ^ k * X) (2 ^ k * x) (by
        intro c hc
        have hs := sum c hc
        have hb := near c hc
        have e := ih (S.erase c) (card c hc) (x + c) y (X + c) Y (by omega)
          (fun j hj => by omega)
        simp only [Nat.mul_add] at e
        omega)
    have right := supShift S hS
      (fun c => U k (S.erase c) x (y + c)) (fun c => U k (S.erase c) X (Y + c))
      (2 ^ k * X) (2 ^ k * x + (y + S.sum id - x)) (by
        intro c hc
        have hs := sum c hc
        have e := ih (S.erase c) (card c hc) x (y + c) X (Y + c) (by omega)
          (fun j hj => by have := near j (Finset.mem_of_mem_erase hj); omega)
        omega)
    simp only [U, pow_succ', Nat.mul_assoc] at *
    omega

theorem lockedShift (k : ℕ) (S : Finset ℕ) (hk : S.card = k) (x y : ℕ)
    (h : y + S.sum id ≤ x) :
    U k S x y = U k S (S.sum id) 0 + 2 ^ k * (x - S.sum id) := by
  have eqn := largeLead k S hk x y (S.sum id) 0 (by simp) (fun _ _ => by omega)
  have split : 2 ^ k * x = 2 ^ k * S.sum id + 2 ^ k * (x - S.sum id) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

/-- The locked value needed at the boundary can be calculated once for each
unused set from strictly smaller sets, without storing a basket difference. -/
theorem lockedRec (k : ℕ) (S : Finset ℕ) (hk : S.card = k + 1) :
    U (k + 1) S (S.sum id) 0 =
      S.sup (fun c => U k (S.erase c) ((S.erase c).sum id) 0 + 2 ^ k * (2 * c)) +
      S.sup (fun c => U k (S.erase c) ((S.erase c).sum id) 0 + 2 ^ k * c) := by
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  have card (c : ℕ) (hc : c ∈ S) : (S.erase c).card = k := by
    rw [Finset.card_erase_of_mem hc, hk]; omega
  have sum (c : ℕ) (hc : c ∈ S) : (S.erase c).sum id + c = S.sum id :=
    Finset.sum_erase_add _ _ hc
  simp only [U, Nat.zero_add]
  congr 1
  · apply Finset.sup_congr rfl
    intro c hc
    have e := sum c hc
    rw [lockedShift _ _ (card c hc) _ _ (by omega),
        show S.sum id + c - (S.erase c).sum id = 2 * c by omega]
  · apply Finset.sup_congr rfl
    intro c hc
    have e := sum c hc
    rw [lockedShift _ _ (card c hc) _ _ (by omega),
        show S.sum id - (S.erase c).sum id = c by omega]

private theorem symmGame (k : ℕ) (S : Finset ℕ) (x y : ℕ) : U k S x y = U k S y x := by
  induction k generalizing S x y with
  | zero => exact max_comm _ _
  | succ k ih =>
    simp only [U]
    conv_lhs => congr <;> (arg 2; ext c; rw [ih])
    omega

private theorem translate (k : ℕ) (S : Finset ℕ) (hk : S.card = k) (x y t : ℕ) :
    U k S (x + t) (y + t) = U k S x y + 2 ^ k * t := by
  induction k generalizing S x y with
  | zero => simp [U]
  | succ k ih =>
    have hn : S.Nonempty := Finset.card_pos.mp (by omega)
    have h (c : ℕ) (hc : c ∈ S) : (S.erase c).card = k := by
      rw [Finset.card_erase_of_mem hc, hk]; omega
    have L := supShift S hn (fun c => U k (S.erase c) (x + t + c) (y + t))
      (fun c => U k (S.erase c) (x + c) y) 0 (2 ^ k * t) (by
        intro c hc
        rw [Nat.add_zero, show x + t + c = x + c + t by omega, ih _ (h c hc)])
    have R := supShift S hn (fun c => U k (S.erase c) (x + t) (y + t + c))
      (fun c => U k (S.erase c) x (y + c)) 0 (2 ^ k * t) (by
        intro c hc
        rw [Nat.add_zero, show y + t + c = y + c + t by omega, ih _ (h c hc)])
    simp only [U, pow_succ', Nat.mul_assoc] at *
    omega

theorem difference (k : ℕ) (S : Finset ℕ) (hk : S.card = k) (d c : ℕ) :
    U k S d c = U k S (d - c + (c - d)) 0 + 2 ^ k * min d c := by
  rcases le_total c d with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, min_eq_right h,
      ← translate k S hk (d - c) 0 c, Nat.zero_add, Nat.sub_add_cancel h]
  · rw [symmGame k S d c, Nat.sub_eq_zero_of_le h, Nat.zero_add, min_eq_left h,
      ← translate k S hk (c - d) 0 d, Nat.zero_add, Nat.sub_add_cancel h]


/-- An upper bound on difference states only needs Bellman inequalities below
the lead threshold. Above it one locked value per unused set suffices. -/
theorem certify (W : Finset ℕ → ℕ → ℕ)
    (high : ∀ S : Finset ℕ, ∀ d : ℕ, (∀ c ∈ S, S.sum id ≤ d + 2 * c) →
      U S.card S (S.sum id) 0 + 2 ^ S.card * d + (S.sum id - d) ≤ W S d + 2 ^ S.card * S.sum id)
    (low : ∀ S : Finset ℕ, ∀ d : ℕ, (∃ c ∈ S, d + 2 * c < S.sum id) →
      ∀ i ∈ S, ∀ j ∈ S,
      W (S.erase i) (d + i) + W (S.erase j) (d - j + (j - d)) + 2 ^ (S.card - 1) * min d j ≤ W S d)
    (k : ℕ) (S : Finset ℕ) (hk : S.card = k) (d : ℕ) : U k S d 0 ≤ W S d := by
  induction k generalizing S d with
  | zero =>
    have e : S = ∅ := Finset.card_eq_zero.mp hk
    subst S
    simpa [U] using high ∅ d (by simp)
  | succ k ih =>
    by_cases h : ∀ c ∈ S, S.sum id ≤ d + 2 * c
    · have eqn := largeLead (k + 1) S hk d 0 (S.sum id) 0 (by simp) (by simpa using h)
      have bound := high S d h
      rw [hk] at bound
      simp only [Nat.zero_add] at eqn
      omega
    · push Not at h
      have hS : S.Nonempty := Finset.card_pos.mp (by omega)
      have card (c : ℕ) (hc : c ∈ S) : (S.erase c).card = k := by
        rw [Finset.card_erase_of_mem hc, hk]; omega
      obtain ⟨i, hi, ei⟩ := Finset.exists_mem_eq_sup S hS (fun c => U k (S.erase c) (d + c) 0)
      obtain ⟨j, hj, ej⟩ := Finset.exists_mem_eq_sup S hS (fun c => U k (S.erase c) d c)
      have b := low S d h i hi j hj
      rw [hk, Nat.add_one_sub_one] at b
      have l := ih (S.erase i) (card i hi) (d + i)
      have r := ih (S.erase j) (card j hj) (d - j + (j - d))
      simp only [U, Nat.zero_add, ei, ej, difference k (S.erase j) (card j hj) d j]
      omega

/-- Domination outside the two central openings. An arbitrary upper-bound
table may be used, with a locked terminal value and one inequality per pair
of actions after the two possible toss results. -/
def H1 : Prop := ∀ n : ℕ, 9 < n →
  let A := Finset.Icc 1 n
  let lo := (n + 2) / 2
  let score := fun c => U (n - 1) (A.erase c) c 0
  ∃ W : Finset ℕ → ℕ → ℕ,
    (∀ S : Finset ℕ, ∀ d : ℕ, (∀ c ∈ S, S.sum id ≤ d + 2 * c) →
      U S.card S (S.sum id) 0 + 2 ^ S.card * d + (S.sum id - d) ≤ W S d + 2 ^ S.card * S.sum id) ∧
    (∀ S : Finset ℕ, ∀ d : ℕ, (∃ c ∈ S, d + 2 * c < S.sum id) →
      ∀ i ∈ S, ∀ j ∈ S,
      W (S.erase i) (d + i) + W (S.erase j) (d - j + (j - d)) + 2 ^ (S.card - 1) * min d j ≤ W S d) ∧
    ∀ c ∈ A, c ≠ lo → c ≠ lo + 1 → W (A.erase c) c ≤ max (score lo) (score (lo + 1))

/-- Compare the two central openings. Their order flips with the parity of n. -/
def H2 : Prop := ∀ n : ℕ, 9 < n →
  let score := fun c => U (n - 1) ((Finset.Icc 1 n).erase c) c 0
  score ((n + 2) / 2 + 1 - n % 2) ≤ score ((n + 3) / 2)

/-- The exact normalized value is itself an admissible upper-bound table.
Thus searching for such a table preserves the strength of the original conjecture. -/
theorem converse (sol : type_of% @OMA.S_oeis_a391791.main) : H1 ∧ H2 := by
  constructor
  · intro n hn
    refine ⟨fun S d => U S.card S d 0, ?_, ?_, ?_⟩
    · intro S d h
      exact le_of_eq (by simpa using
        (largeLead S.card S rfl d 0 (S.sum id) 0 (by simp) (by simpa using h)).symm)
    · intro S d _ i hi j hj
      dsimp only
      obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by
        have := Finset.card_pos.mpr (show S.Nonempty from ⟨i, hi⟩)
        omega⟩
      have card (c : ℕ) (hc : c ∈ S) : (S.erase c).card = k := by
        rw [Finset.card_erase_of_mem hc, hk]; omega
      rw [card i hi, card j hj, hk, Nat.add_one_sub_one, Nat.add_assoc,
        ← difference k _ (card j hj), U]
      simp only [Nat.zero_add]
      exact Nat.add_le_add
        (Finset.le_sup (f := fun c => U k (S.erase c) (d + c) 0) hi)
        (Finset.le_sup (f := fun c => U k (S.erase c) d c) hj)
    · intro c hc _ _
      dsimp only
      have card : ((Finset.Icc 1 n).erase c).card = n - 1 := by
        rw [Finset.card_erase_of_mem hc]; simp [Nat.card_Icc]
      rw [card]
      have h := sol n hn c hc
      by_cases ev : n % 2 = 0
      · rw [show (n + 3) / 2 = (n + 2) / 2 by omega] at h
        exact le_trans h (le_max_left _ _)
      · rw [show (n + 3) / 2 = (n + 2) / 2 + 1 by omega] at h
        exact le_trans h (le_max_right _ _)
  · intro n hn
    apply sol n hn
    rw [Finset.mem_Icc]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391791.main := by
  intro bound adjacent n hn c hc
  let A := Finset.Icc 1 n
  let lo := (n + 2) / 2
  let score := fun j => U (n - 1) (A.erase j) j 0
  change score c ≤ score ((n + 3) / 2)
  obtain ⟨W, high, low, outside⟩ := bound n hn
  have center := adjacent n hn
  change score (lo + 1 - n % 2) ≤ score ((n + 3) / 2) at center
  have pairBound : max (score lo) (score (lo + 1)) ≤ score ((n + 3) / 2) := by
    by_cases ev : n % 2 = 0
    · have a : (n + 3) / 2 = lo := by unfold lo; omega
      rw [a, max_le_iff]
      exact ⟨le_rfl, by simpa [ev, a] using center⟩
    · have a : (n + 3) / 2 = lo + 1 := by unfold lo; omega
      rw [a, max_le_iff]
      exact ⟨by simpa [a, show n % 2 = 1 by omega] using center, le_rfl⟩
  apply le_trans _ pairBound
  by_cases h0 : c = lo
  · rw [h0]; exact le_max_left _ _
  by_cases h1 : c = lo + 1
  · rw [h1]; exact le_max_right _ _
  have card : (A.erase c).card = n - 1 := by
    rw [Finset.card_erase_of_mem hc]
    simp [Nat.card_Icc]
  exact le_trans (certify W high low _ _ card c) (outside c hc h0 h1)

end OMA.R_oeis_a391791_R2
