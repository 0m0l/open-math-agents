import OMAStatements.S_oeis_a357433
import Mathlib

-- Reduction oeis-a357433.R1 of A357433: binary string of a(n) plus the running sum appears in the binary concatenation.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving both of them closes the problem.

/-!
`main` proves everything except surjectivity:
* the greedy step is always defined. Let `C` be the concatenation `bin a(1) ++ ... ++ bin a(k)`
  and `X` its value in binary (`C` starts with `bin 1 = [1]`, so `bin X = C`, `bin_ofDigits`).
  Appending a term `x` gives `X' = x + 2^(len x) * X` (`val_cons`), and by induction
  `sum + y < X` for every earlier term `y` (`inv_step`). So `m = X - sum` is admissible:
  it is positive, it is not an earlier term, and `bin (m + sum) = bin X = C` is an infix of `C`
  (`adm_nonempty`). Hence `next` picks a positive number not used before (`inv`);
* `(terms k).reverse` is a prefix of every later `(terms (k + d)).reverse` (`prefix_getD`), so
  `a n` can be read off any later list, and these lists have no duplicates: `a` is injective on
  `n ≥ 1` and every term is positive (`a_pos`, `a_inj`).
Surjectivity is split at 20. `H1`: every `m ≤ 20` occurs; numerically all of them occur among
the first 26 terms, the largest of which is 33. `H2`: every `m > 20` occurs, the open part
(Shannon's permutation conjecture; numerically the least missing number after 1500 terms is 1122).
-/

namespace OMA.R_oeis_a357433_R1

open OMA.S_oeis_a357433

/-- The finite range of the permutation claim: every `m` in `[1, 20]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 20 → ∃ n : ℕ, a n = m

/-- The open tail of the permutation claim: every `m > 20` occurs. -/
def H2 : Prop := ∀ m : ℕ, 20 < m → ∃ n : ℕ, a n = m

/-- Every entry of a concatenation of binary strings is a bit. -/
theorem flat_lt (l : List ℕ) : ∀ d ∈ (l.reverse.map bin).flatten, d < 2 := by
  intro d hd
  simp only [List.mem_flatten, List.mem_map] at hd
  obtain ⟨_, ⟨x, _, rfl⟩, hd⟩ := hd
  simp only [bin, List.mem_reverse] at hd
  exact Nat.digits_lt_base (by norm_num) hd

/-- A bit string starting with 1 is the binary string of its value. -/
theorem bin_ofDigits (C : List ℕ) (hC : ∀ d ∈ C, d < 2) (h1 : C.head? = some 1) :
    bin (Nat.ofDigits 2 C.reverse) = C := by
  unfold bin
  rw [Nat.digits_ofDigits 2 (by norm_num) C.reverse (by simpa using hC)]
  · simp
  · intro hne
    rw [List.getLast_reverse]
    cases C with
    | nil => simp at h1
    | cons c C =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      simp [h1]

/-- Appending a term `x` to the concatenation: its value becomes `x + 2^(len x) * X`. -/
theorem val_cons (x : ℕ) (l : List ℕ) :
    Nat.ofDigits 2 (((x :: l).reverse.map bin).flatten).reverse =
      x + 2 ^ (Nat.digits 2 x).length * Nat.ofDigits 2 ((l.reverse.map bin).flatten).reverse := by
  simp only [List.reverse_cons, List.map_append, List.flatten_append, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.reverse_append]
  rw [Nat.ofDigits_append]
  simp [bin, Nat.ofDigits_digits]

/-- The value of the concatenation stays above the running sum plus any term. -/
theorem inv_step (l : List ℕ) (X : ℕ) (hX : ∀ y ∈ l, l.sum + y < X) (hne : l ≠ []) (x : ℕ) :
    ∀ y ∈ x :: l, (x :: l).sum + y < x + 2 ^ (Nat.digits 2 x).length * X := by
  have hpow : x < 2 ^ (Nat.digits 2 x).length := Nat.lt_base_pow_length_digits (by norm_num)
  obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil l hne
  have hX0 := hX y0 hy0
  have hmul : (x + 1) * X ≤ 2 ^ (Nat.digits 2 x).length * X := Nat.mul_le_mul_right X hpow
  rw [Nat.add_mul, one_mul] at hmul
  have hxX : x ≤ x * X := Nat.le_mul_of_pos_right x (by omega)
  intro y hy
  simp only [List.sum_cons]
  rcases List.mem_cons.mp hy with rfl | hy
  · omega
  · have := hX y hy
    omega

/-- The candidate set is nonempty: `X - sum` is admissible. -/
theorem adm_nonempty (s : List ℕ)
    (hX : ∀ y ∈ s ++ [2, 1], (s ++ [2, 1]).sum + y <
      Nat.ofDigits 2 (((s ++ [2, 1]).reverse.map bin).flatten).reverse) :
    {m : ℕ | 0 < m ∧ m ∉ s ++ [2, 1] ∧ List.IsInfix (bin (m + (s ++ [2, 1]).sum))
      ((s ++ [2, 1]).reverse.map bin).flatten}.Nonempty := by
  set l := s ++ [2, 1] with hl
  set X := Nat.ofDigits 2 ((l.reverse.map bin).flatten).reverse with hXdef
  have h1mem : (1 : ℕ) ∈ l := by simp [hl]
  have hlt := hX 1 h1mem
  have hhead : ((l.reverse.map bin).flatten).head? = some 1 := by
    have hb1 : bin 1 = [1] := by simp [bin]
    simp [hl, List.reverse_append, hb1]
  have hbin : bin X = (l.reverse.map bin).flatten := bin_ofDigits _ (flat_lt l) hhead
  refine ⟨X - l.sum, by omega, ?_, ?_⟩
  · intro hmem
    have := hX _ hmem
    omega
  · have he : X - l.sum + l.sum = X := by omega
    rw [he, hbin]

theorem len (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

/-- The invariant of the greedy process. -/
theorem inv (k : ℕ) :
    (∃ s, terms k = s ++ [2, 1]) ∧ (∀ y ∈ terms k, 0 < y) ∧ (terms k).Nodup ∧
      ∀ y ∈ terms k, (terms k).sum + y <
        Nat.ofDigits 2 (((terms k).reverse.map bin).flatten).reverse := by
  induction k with
  | zero =>
    refine ⟨⟨[], rfl⟩, by simp [terms], by simp [terms], ?_⟩
    have hb1 : bin 1 = [1] := by simp [bin]
    have hb2 : bin 2 = [1, 0] := by simp [bin]
    simp [terms, hb1, hb2, Nat.ofDigits]
  | succ k ih =>
    obtain ⟨⟨s, hs⟩, hpos, hnd, hX⟩ := ih
    have hne := adm_nonempty s (by rw [← hs]; exact hX)
    rw [← hs] at hne
    have hmem := Nat.sInf_mem hne
    have hnext : next (terms k) = sInf {m : ℕ | 0 < m ∧ m ∉ terms k ∧
        List.IsInfix (bin (m + (terms k).sum)) ((terms k).reverse.map bin).flatten} := rfl
    rw [← hnext] at hmem
    obtain ⟨hp, hn, _⟩ := hmem
    have hterms : terms (k + 1) = next (terms k) :: terms k := rfl
    have hlne : terms k ≠ [] := by rw [hs]; simp
    refine ⟨⟨next (terms k) :: s, by rw [hterms, hs]; rfl⟩, ?_, ?_, ?_⟩
    · rw [hterms]
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hp
      · exact hpos y hy
    · rw [hterms]
      exact List.nodup_cons.mpr ⟨hn, hnd⟩
    · rw [hterms, val_cons]
      exact inv_step (terms k) _ hX hlne (next (terms k))

/-- `(terms k).reverse` is a prefix of every later `(terms (k + d)).reverse`. -/
theorem prefix_getD (k d i : ℕ) (hi : i < k + 2) :
    (terms (k + d)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hterms : terms (k + (d + 1)) = next (terms (k + d)) :: terms (k + d) := rfl
    rw [hterms, List.reverse_cons, List.getD_append _ _ _ _ (by rw [List.length_reverse, len]; omega)]
    exact ih

theorem a_eq (n K : ℕ) (hn : 1 ≤ n) (hK : n ≤ K) :
    a n = (terms K).reverse.getD (n - 1) 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [prefix_getD n d (n - 1) (by omega)]
  rfl

theorem a_mem (n : ℕ) (hn : 1 ≤ n) : a n ∈ terms n := by
  rw [a_eq n n hn le_rfl]
  have hlt : n - 1 < (terms n).reverse.length := by rw [List.length_reverse, len]; omega
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.mem_reverse.mp (List.getElem_mem hlt)

theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := (inv n).2.1 _ (a_mem n hn)

theorem a_inj {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (he : a n = a n') : n = n' := by
  set K := max n n'
  rw [a_eq n K hn (le_max_left _ _), a_eq n' K hn' (le_max_right _ _)] at he
  have hlt : n - 1 < (terms K).reverse.length := by
    rw [List.length_reverse, len]; have := le_max_left n n'; omega
  have hlt' : n' - 1 < (terms K).reverse.length := by
    rw [List.length_reverse, len]; have := le_max_right n n'; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt'] at he
  have hnd : (terms K).reverse.Nodup := List.nodup_reverse.mpr (inv K).2.2.1
  have := (List.Nodup.getElem_inj_iff hnd).mp he
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357433.main := by
  intro h1 h2
  refine ⟨fun n hn => a_pos hn, fun n hn n' hn' he => a_inj hn hn' he, ?_⟩
  intro m hm
  have hm' : 1 ≤ m := hm
  obtain ⟨n, hn⟩ : ∃ n, a n = m := by
    rcases Nat.lt_or_ge 20 m with h | h
    · exact h2 m h
    · exact h1 m hm' h
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · -- `a 0` is the junk value `a 1`
    refine ⟨1, show 1 ≤ 1 from le_rfl, ?_⟩
    rw [← hn]
    rfl
  · exact ⟨n, hpos, hn⟩

end OMA.R_oeis_a357433_R1
