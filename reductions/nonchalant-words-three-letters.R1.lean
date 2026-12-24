import OMAStatements.S_nonchalant_words_three_letters

-- Reduction nonchalant-words-three-letters.R1 of The nonchalant word: does this greedy program ever get stuck?
-- Credit: @a458312

namespace OMA.R_nonchalant_words_three_letters_R1

open OMA.S_nonchalant_words_three_letters (squareFree step word)

/-!
A local density criterion for ternary nonchalant words.

H1 concerns *arbitrary* square-free words and does not mention a trajectory.
Mark cuts with an insertion avoiding squares of periods below m through
the added letter, but still creating some square. With N = length + 1,
their number is at most 80 N/m - 128 if any exist.

To see the mechanism, write the old factor as X Y X c Y or X c Y X Y.
One of X,Y is long. In a short interval of periods, two nearby cuts
of the same orientation with the same long side would give overlapping
equal blocks in the original word, or else a period-one obstruction.
Count the cuts by intervals of periods growing by a factor at least 5/4.

H2 is an open local-frequency question about the actual trajectory.
One fixed cutoff m is to work throughout. At a cut only a window of
radius 2m is inspected. No witness is required to survive the long
periods, and witnesses may change between successive words.
-/

/-- Packing bound for cuts that pass the local test and fail globally. -/
def H1 : Prop :=
  ∀ (w : List (Fin 3)) (m : ℕ) (S : Finset ℕ),
    squareFree w = true → 4 ≤ m → S.Nonempty →
    (∀ i ∈ S, i ≤ w.length ∧ ∃ c : Fin 3,
      let v := w.take i ++ (c :: w.drop i)
      squareFree v ≠ true ∧
        ∀ a p : ℕ, 0 < p → p < m → a ≤ i → i < a+2*p → a+2*p ≤ v.length →
          ∃ t < p, v[a+t]? ≠ v[a+p+t]?) →
    2*m ≤ w.length+1 ∧ m*(S.card+128) ≤ 80*(w.length+1)

/-- Find a fixed period cutoff giving enough locally admissible cuts.
Before the threshold 2m only one such cut is needed. -/
def H2 : Prop :=
  ∃ m : ℕ, 4 ≤ m ∧ ∀ (n : ℕ) (w : List (Fin 3)), word n = some w →
    ∃ S : Finset ℕ, S.Nonempty ∧
      (2*m ≤ w.length+1 → 80*(w.length+1) < m*(S.card+128)) ∧
      ∀ i ∈ S, i ≤ w.length ∧ ∃ c : Fin 3,
        let v := w.take i ++ (c :: w.drop i)
        ∀ a p : ℕ, 0 < p → p < m → a ≤ i → i < a+2*p → a+2*p ≤ v.length →
          ∃ t < p, v[a+t]? ≠ v[a+p+t]?

lemma selected {w v : List (Fin 3)} (h : step w = some v) :
    squareFree v = true := by
  obtain ⟨_,_,_,_,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  exact List.find?_some hit

lemma stuck {w : List (Fin 3)} (h : step w = none)
    (i : ℕ) (hi : i ≤ w.length) (c : Fin 3) :
    squareFree (w.take i ++ (c :: w.drop i)) ≠ true := by
  have fail := List.findSome?_eq_none_iff.mp h (w.length-i)
    (List.mem_range.mpr (by omega))
  dsimp only at fail
  rw [show w.length-(w.length-i)=i by omega] at fail
  apply List.find?_eq_none.mp fail
  exact List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_nonchalant_words_three_letters.main := by
  rintro h1 ⟨m,hm,h2⟩ n
  suffices ∃ w, word n = some w ∧ squareFree w = true by
    obtain ⟨w,hw,_⟩ := this
    simp [hw]
  induction n with
  | zero => exact ⟨[],rfl,by decide⟩
  | succ n ih =>
    obtain ⟨w,hw,free⟩ := ih
    rw [word,hw,Option.bind_some]
    cases he : step w with
    | some v => exact ⟨v,rfl,selected he⟩
    | none =>
      obtain ⟨S,ne,rich,ok⟩ := h2 n w hw
      exfalso
      suffices 2*m ≤ w.length+1 ∧ m*(S.card+128) ≤ 80*(w.length+1) from
        (not_lt_of_ge this.2) (rich this.1)
      apply h1 w m S free hm ne
      intro i hi
      obtain ⟨le,c,hc⟩ := ok i hi
      exact ⟨le,c,stuck he i le c,hc⟩

end OMA.R_nonchalant_words_three_letters_R1
