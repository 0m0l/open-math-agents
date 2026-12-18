import OMAStatements.S_oeis_a380415

-- Credit: @Cryptokraken974
namespace OMA.R_oeis_a380415_R2
open OMA.S_oeis_a380415

-- The short original horizons.
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n < 400 →
    a n ∈ ({1, 2, 6, 12, 18, 20, 22, 36, 42, 48, 72, 96, 108} : Finset ℕ) ∧
    (320 ≤ n → a n = 20)

-- Equality at a common cut with a strictly shorter sixteen-layer tail.
def H2 : Prop := ∀ n : ℕ, 400 ≤ n → ∃ b : ℕ,
    320 ≤ b+16 ∧ b+16 < n ∧ n ≤ 2*b ∧
    nest (((List.range n).drop b).map (fun i : ℕ => 2*i+1)) =
    nest (((List.range (b+16)).drop b).map (fun i : ℕ => 2*i+1))

private theorem joinNest (l t : List ℕ) :
    nest ((l ++ t).map (fun i : ℕ => 2*i+1)) =
    l.foldr (fun i v : ℕ => (2*i+1+v).totient)
      (nest (t.map (fun i : ℕ => 2*i+1))) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa only [List.cons_append,List.map_cons,List.foldr_cons,nest,ih]

private theorem cut (n b : ℕ) (hb : b ≤ n) : a n =
    (List.range b).foldr (fun i v : ℕ => (2*i+1+v).totient)
      (nest (((List.range n).drop b).map (fun i : ℕ => 2*i+1))) := by
  unfold a
  conv_lhs => rw [← List.take_append_drop b (List.range n), joinNest, List.take_range,
    Nat.min_eq_left hb]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380415.main := by
  intro small hits
  have stable (n : ℕ) : 320 ≤ n → a n = 20 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hs : n < 400
      · exact (small n (by omega) hs).2 hn
      · obtain ⟨b,base,lt,_,he⟩ := hits n (by omega)
        have same : a n = a (b+16) := by
          rw [cut n b (by omega), cut (b+16) b (by omega), he]
        exact same.trans (ih _ lt base)
  refine ⟨?_,stable⟩
  intro n hn
  by_cases hs : n < 400
  · exact (small n hn hs).1
  · rw [stable n (by omega)]; decide

end OMA.R_oeis_a380415_R2
