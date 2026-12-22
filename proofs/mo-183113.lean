import OMAStatements.S_mo_183113
import Mathlib.Tactic

namespace OMA.P_mo_183113
open OMA.S_mo_183113

theorem countPrefix_eq {m : Nat} (S : Fin m → Bool) (k : Nat) (hk : k ≤ m) :
    countPrefix S k hk = ∑ i : Fin m, if i.1 < k ∧ S i = true then 1 else 0 := by
  induction k with
  | zero => simp [countPrefix]
  | succ k ih =>
    rw [countPrefix, ih (Nat.le_of_succ_le hk)]
    have e : ∀ i : Fin m, (if i.1 < k + 1 ∧ S i = true then 1 else 0) =
        (if i.1 < k ∧ S i = true then 1 else 0) +
          (if (⟨k, hk⟩ : Fin m) = i then (if S ⟨k, hk⟩ = true then 1 else 0) else 0) := by
      intro i
      by_cases h : (⟨k, hk⟩ : Fin m) = i
      · subst h; simp
      · have : i.1 ≠ k := fun h' => h (Fin.ext h'.symm)
        rw [if_neg h, add_zero]
        rcases Nat.lt_or_gt_of_ne this with h1 | h1
        · have h2 : i.1 < k + 1 := by omega
          simp only [h1, h2, true_and]
        · have h2 : ¬ i.1 < k + 1 := by omega
          have h3 : ¬ i.1 < k := by omega
          simp only [h2, h3, false_and, if_false]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp

theorem cellDim_eq {n : Nat} (S : Fin (n - 1) → Bool) :
    cellDim S = (Finset.univ.filter (fun i => S i = true)).card := by
  unfold cellDim
  rw [countPrefix_eq, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.2]

theorem set_eq {n : Nat} (S T : Fin (n - 1) → Bool) :
    S = T ↔ Finset.univ.filter (fun i => S i = true) = Finset.univ.filter (fun i => T i = true) := by
  constructor
  · rintro rfl; rfl
  · intro h
    funext i
    have := congrArg (fun s => i ∈ s) h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    cases hS : S i <;> cases hT : T i <;> simp_all

theorem filter_one {n : Nat} (i : Fin (n - 1)) :
    Finset.univ.filter (fun k => oneCell n i k = true) = {i} := by
  ext k; simp [oneCell]

theorem filter_two {n : Nat} (i j : Fin (n - 1)) :
    Finset.univ.filter (fun k => twoCell n i j k = true) = {i, j} := by
  ext k; simp [twoCell]

def xs {n : Nat} (S : Fin (n - 1) → Bool) : Nat → Int
  | 0 => 0
  | k + 1 => xs S k + (if h : k < n - 1 then (if S ⟨k, h⟩ then 0 else 1) else 1)

theorem xs_mono {n : Nat} (S : Fin (n - 1) → Bool) (a b : Nat) (h : a ≤ b) : xs S a ≤ xs S b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · have := ih (by omega)
      have hstep : xs S b ≤ xs S (b + 1) := by
        simp only [xs]; split_ifs <;> omega
      exact le_trans this hstep
    · have : a = b + 1 := by omega
      subst this; exact le_rfl

def realize {n : Nat} (S : Fin (n - 1) → Bool) : LexConfig n where
  pts := fun k => (xs S k.1, (k.1 : Int))
  strictlyOrdered := by
    intro i j hij
    unfold lexLt
    rcases lt_or_eq_of_le (xs_mono S i.1 j.1 hij.le) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simp only; omega⟩

theorem part1 (n : Nat) (S : Fin (n - 1) → Bool) : ∃ z : LexConfig n, fnStratum z = S := by
  refine ⟨realize S, ?_⟩
  funext i
  simp only [fnStratum, realize, xs, dif_pos i.2]
  cases S ⟨i.1, i.2⟩ <;> simp

theorem part8 (n : Nat) (hn : 2 ≤ n) : (n - 2) + choose2 (n - 2) = choose2 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [choose2, show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
  cases m with
  | zero => rfl
  | succ k =>
    rw [show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega,
      show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    omega

end OMA.P_mo_183113

/-- Count cells via the filter of `S`; realize any `S` by points `(x_k, k)` whose `x`-coordinate
increases exactly at the indices where `S` is false; the rest is finite case analysis and
`(n-2) + C(n-2,2) = C(n-1,2)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_183113.main := by
  open OMA.S_mo_183113 OMA.P_mo_183113 in
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_, ?_, part8⟩
  · intro n S
    rw [cellDim_eq, Finset.card_eq_zero, set_eq]
    simp
  · intro n S
    rw [cellDim_eq, Finset.card_eq_one]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, (set_eq _ _).2 (by rw [ha, filter_one])⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, filter_one a⟩
  · intro n i j h
    have := congrFun h i
    simpa [oneCell] using this
  · intro n S
    rw [cellDim_eq, Finset.card_eq_two]
    constructor
    · rintro ⟨x, y, hxy, hs⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
      · exact ⟨x, y, h, (set_eq _ _).2 (by rw [hs, filter_two])⟩
      · exact ⟨y, x, h, (set_eq _ _).2 (by rw [hs, filter_two, Finset.pair_comm])⟩
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨i, j, fun h => by rw [h] at hij; exact lt_irrefl _ hij, filter_two i j⟩
  · intro n i₁ j₁ i₂ j₂ h1 h2 h
    have a1 := congrFun h i₁
    have a2 := congrFun h j₁
    have a3 := congrFun h i₂
    have a4 := congrFun h j₂
    simp only [twoCell, decide_eq_decide] at a1 a2 a3 a4
    simp only [true_or, or_true, true_iff, iff_true] at a1 a2 a3 a4
    rcases a1 with e1 | e1 <;> rcases a2 with e2 | e2 <;> rcases a3 with e3 | e3 <;>
      rcases a4 with e4 | e4 <;> subst_vars <;> first | exact ⟨rfl, rfl⟩ | omega
  · intro n i j hij
    refine ⟨?_, ?_⟩
    · by_cases h : j.1 = i.1 + 1
      · left; simp [classifyTwoCell, boundaryWord, h]
      · right; refine ⟨by omega, ?_⟩; simp [classifyTwoCell, boundaryWord, h]
    · unfold boundaryWord
      split_ifs <;> simp [expSum]
