import OMAStatements.S_oeis_a380415

-- Credit: @Cryptokraken974
namespace OMA.R_oeis_a380415_R1
open OMA.S_oeis_a380415

-- The short original horizons.
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n < 400 →
    a n ∈ ({1, 2, 6, 12, 18, 20, 22, 36, 42, 48, 72, 96, 108} : Finset ℕ) ∧
    (320 ≤ n → a n = 20)

-- All boundary values in a finite interval synchronize under the first 400 maps.
def H2 : Prop := ∀ s : ℕ, s ≤ 2000000 →
    (List.range 400).foldr (fun i v : ℕ => (2*i+1+v).totient) s = 20

-- Only the inner segment matters for this bound; no outer-value prediction.
def H3 : Prop := ∀ n : ℕ, 1470 ≤ n →
    nest (((List.range n).drop 400).map (fun i : ℕ => 2*i+1)) ≤ 2000000

private theorem joinNest (l t : List ℕ) :
    nest ((l ++ t).map (fun i : ℕ => 2*i+1)) =
    l.foldr (fun i v : ℕ => (2*i+1+v).totient)
      (nest (t.map (fun i : ℕ => 2*i+1))) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa only [List.cons_append,List.map_cons,List.foldr_cons,nest,ih]

private theorem nestBound (l : List ℕ) : nest l ≤ l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (Nat.totient_le _).trans (Nat.add_le_add_left ih _)

private theorem oddSum (n : ℕ) :
    ((List.range n).map (fun i : ℕ => 2*i+1)).sum = n^2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, Nat.succ_eq_add_one]; ring

private theorem tailBound {n : ℕ} (h : 400 ≤ n) (u : n < 1470) :
    nest (((List.range n).drop 400).map (fun i : ℕ => 2*i+1)) ≤ 2000000 := by
  have hs := congrArg (fun l : List ℕ => (l.map (fun i : ℕ => 2*i+1)).sum)
    (List.take_append_drop 400 (List.range n))
  simp only [List.map_append, List.sum_append, List.take_range, Nat.min_eq_left h, oddSum] at hs
  have hu : n^2 ≤ 1469^2 := Nat.pow_le_pow_left (by omega) 2
  have hb := nestBound (((List.range n).drop 400).map (fun i : ℕ => 2*i+1))
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a380415.main := by
  intro small sync bound
  have large (n : ℕ) (hn : 400 ≤ n) : a n = 20 := by
    unfold a
    rw [← List.take_append_drop 400 (List.range n), joinNest, List.take_range, Nat.min_eq_left hn]
    apply sync
    by_cases h : n < 1470
    · exact tailBound hn h
    · exact bound n (by omega)
  constructor
  · intro n hn
    by_cases h : n < 400
    · exact (small n hn h).1
    · rw [large n (by omega)]
      decide
  · intro n hn
    by_cases h : n < 400
    · exact (small n (by omega) h).2 hn
    · exact large n (by omega)

end OMA.R_oeis_a380415_R1
