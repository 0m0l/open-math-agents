import OMAStatements.S_oeis_a133901

-- A133901. First solution @Sai-yr, earlier shortening @SwetoFill.
-- A three-block family, one member at each odd length >= 11. @green87945
namespace PalindromeSquares
open Nat OMA.S_oeis_a133901

-- Put t zeros on each side of a five-digit centre (including leading zeros).
def root (t c : ℕ) :=
  let x := 10^(t+3)
  111 + c*x + 11100*x^2

def frame (t : ℕ) (ds : List ℕ) : List ℕ :=
  [1,1,1] ++ List.replicate t 0 ++ ds ++ List.replicate t 0 ++ [1,1,1]

def word (t : ℕ) := frame t [1,0,9,0,1]

lemma read (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) (he : ds.getLast? = some 1) :
    digits 10 (ofDigits 10 ds) = ds := by
  apply digits_ofDigits 10 (by decide) _ h
  intro hn
  rw [List.getLast?_eq_some_getLast hn] at he
  simp_all

lemma framed (t) (ds : List ℕ) (hl : ds.length = 5) (hd : ∀ d ∈ ds, d < 10) :
    digits 10 (root t (ofDigits 10 ds)) = frame t ds := by
  have e : ofDigits 10 (frame t ds) = root t (ofDigits 10 ds) := by
    simp only [frame, List.append_assoc, ofDigits_append, ofDigits_replicate_zero,
      List.length_replicate, hl]
    simp [root, ofDigits_cons, pow_add]
    ring
  rw [← e]
  apply read
  · simp [frame]; grind
  · simp only [frame, List.getLast?_append]; rfl

-- The two decimal strings differ only at the centre: 10901 becomes 09911.
lemma root_digits (t) : digits 10 (root t 10901) = word t :=
  framed t [1,0,9,0,1] rfl (by simp)

lemma partner_digits (t) : digits 10 (root t 9911) = frame t [1,1,9,9,0] :=
  framed t [1,1,9,9,0] rfl (by simp)

-- Coefficients of the square, each in nine little-endian digits.
-- At t = k+6 the radix is 10^(k+9), leaving k zeros between them.
def blocks (k : ℕ) : List ℕ :=
  [1,2,3,2,1,0,0,0,0] ++ List.replicate k 0 ++
  [2,2,0,0,2,4,2,0,0] ++ List.replicate k 0 ++
  [1,0,0,6,9,2,1,2,1] ++ List.replicate k 0 ++
  [0,0,2,2,0,0,2,4,2] ++ List.replicate k 0 ++
  [0,0,0,0,1,2,3,2,1]

lemma evaluations (k : ℕ) :
    ofDigits 10 (blocks k) = (root (k+6) 10901)^2 ∧
    ofDigits 10 (blocks k).reverse = (root (k+6) 9911)^2 := by
  simp only [blocks, List.reverse_append, List.reverse_replicate, List.append_assoc,
    ofDigits_append, ofDigits_replicate_zero, List.length_replicate]
  constructor <;> simp [root, ofDigits_cons, pow_add] <;> ring

lemma reversal (t) : reverseDecimal ((root t 10901)^2) = (root t 9911)^2 := by
  by_cases h : t < 6
  · interval_cases t <;> decide +kernel
  obtain ⟨k, rfl⟩ : ∃ k, t = k+6 := ⟨t-6, by omega⟩
  obtain ⟨a, b⟩ := evaluations k
  rw [← a, reverseDecimal, read, b]
  · simp [blocks]; omega
  · simp only [blocks, List.getLast?_append]; rfl

lemma family (t) : root t 10901 ∈ terms ∧
    (digits 10 (root t 10901)).length = 2*t + 11 := by
  have less : root t 9911 < root t 10901 := by
    unfold root
    have : 0 < 10^(t+3) := by positivity
    dsimp only
    omega
  refine ⟨⟨by omega, ?_, ?_, root t 9911, reversal t⟩, ?_⟩
  · have e : (word t).reverse = word t := by simp [frame, word, List.append_assoc]
    rw [reverseDecimal, root_digits, e, ← root_digits, ofDigits_digits]
  · rw [reversal]
    exact (Nat.pow_lt_pow_left less (by decide : 2 ≠ 0)).ne
  · rw [root_digits]
    simp [frame, word]; omega

lemma odd_lengths (n : ℕ) (h : Odd n) (hn : 11 ≤ n) :
    ∃ p ∈ terms, (digits 10 p).length = n := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨mem, len⟩ := family (t-5)
  exact ⟨_, mem, by omega⟩

end PalindromeSquares

open PalindromeSquares in
theorem OMA.solution : type_of% @OMA.S_oeis_a133901.main := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  refine ⟨_, (family n).1, ?_⟩
  have : n+3 < 10^(n+3) := Nat.lt_pow_self (by decide)
  simp only [root]
  omega
