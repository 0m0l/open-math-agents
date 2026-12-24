import OMAReductions.R_oeis_a091675_R1

-- Credit: @para1lel
-- The regular pattern for 3 was observed by @survexman in root note 659202.
namespace OMA.R_oeis_a091675_R1_H1_R1

open OMA.S_oeis_a091675 Finset

theorem threes (n : ℕ) : 4 ^ n = Nat.ofDigits 4 (List.replicate n 3) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, List.replicate_succ, Nat.ofDigits_cons, ih]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
/-- From time 18 on, the terminal digit cycles through 0, 1, 2. The six
words are written least significant digit first. Both constant blocks grow
by one digit per six steps. -/
theorem terminal (k : ℕ) : R^[18+k] 3 % 4 = k % 3 := by
  let word (n i : ℕ) : List ℕ := match i with
    | 0 => [0,0] ++ List.replicate n 0 ++ [3,2,3] ++ List.replicate n 3 ++ [0,1]
    | 1 => [1,0] ++ List.replicate n 3 ++ [2,1,3] ++ List.replicate n 0 ++ [1,1]
    | 2 => [2,1] ++ List.replicate n 3 ++ [1,3,1] ++ List.replicate n 0 ++ [2,2]
    | 3 => [0,0] ++ List.replicate n 0 ++ [3,2,3,3] ++ List.replicate n 3 ++ [0,1]
    | 4 => [1,0] ++ List.replicate n 3 ++ [2,2,2,3] ++ List.replicate n 0 ++ [1,1]
    | _ => [2,1] ++ List.replicate n 3 ++ [1,1,1,2] ++ List.replicate n 0 ++ [2,2]
  have digits (n i : ℕ) (hi : i < 6) :
      Nat.digits 4 (Nat.ofDigits 4 (word n i)) = word n i := by
    apply Nat.digits_ofDigits 4 (by decide)
    · intro x hx
      interval_cases i <;> simp [word, List.mem_replicate] at hx <;> omega
    · intro h
      interval_cases i <;> simp [word]
  have advance (n i : ℕ) (hi : i < 6) :
      R (Nat.ofDigits 4 (word n i)) = Nat.ofDigits 4 (word (n + (i+1)/6) ((i+1)%6)) := by
    unfold R
    rw [digits n i hi]
    interval_cases i <;>
      norm_num [word, List.reverse_append, List.reverse_cons, List.reverse_replicate,
        List.replicate_succ, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_replicate_zero,
        Nat.ofDigits_nil, pow_add, pow_succ, threes n] <;> ring
  have cycle (m : ℕ) : R^[18+m] 3 = Nat.ofDigits 4 (word (3 + m/6) (m%6)) := by
    induction m with
    | zero => dsimp only [word]; decide +kernel
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, advance _ _ (by omega)]
      congr 2 <;> omega
  rw [cycle]
  generalize he : k % 6 = i
  have hi : i < 6 := by omega
  interval_cases i <;> simp [word, Nat.ofDigits_cons] <;> omega

/-- An arbitrary time offset changes the synchronized visit counts by a bounded amount. -/
theorem discrepancy {a b i j : ℕ} (he : R^[i] a = R^[j] b) (n : ℕ) :
    let visits (x t : ℕ) := ∑ u ∈ range t, if R^[u] x % 4 = 3 then 1 else (0 : ℕ)
    visits a n ≤ visits b n + (i+j) := by
  intro visits
  have shift (x t : ℕ) : visits x (t+n) = visits x t + visits (R^[t] x) n := by
    unfold visits
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro u _
    rw [Nat.add_comm t u, Function.iterate_add_apply]
  have bounded (x t m : ℕ) : visits x m ≤ visits x (t+m) ∧ visits x (t+m) ≤ visits x m + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h : visits x (t.succ+m) = visits x (t+m) +
          if R^[t+m] x % 4 = 3 then 1 else 0 := by
        unfold visits
        rw [Nat.succ_add, sum_range_succ]
      rw [h]
      split <;> omega
  have ha := bounded a i n
  have hb := bounded b j n
  have h := (bounded a i 0).2
  have hz : visits a 0 = 0 := by simp [visits]
  rw [Nat.add_zero, hz] at h
  rw [shift, he] at ha
  rw [shift] at hb
  omega

/-- The fourteen remaining seeds visit terminal digit 3 arbitrarily late. -/
def H1 : Prop := ∀ a ∈ terms, a % 3 = 0 → a ≠ 3 → ∀ M : ℕ, ∃ n ≥ M, R^[n] a % 4 = 3

/-- Among those seeds the synchronized visit counts have unbounded pairwise discrepancy. -/
def H2 : Prop := ∀ a ∈ terms, ∀ b ∈ terms, a % 3 = 0 → b % 3 = 0 → a ≠ 3 → b ≠ 3 → a ≠ b →
  let visits (x t : ℕ) := ∑ u ∈ range t, if R^[u] x % 4 = 3 then 1 else (0 : ℕ)
  ∀ B : ℕ, ∃ n : ℕ, visits a n + B < visits b n ∨ visits b n + B < visits a n

theorem main : H1 → H2 → OMA.R_oeis_a091675_R1.H1 := by
  intro h1 h2 a ha b hb hab h3a h3b i j _ he
  have avoid (x s t : ℕ) (hx : x ∈ terms) (hx3 : x % 3 = 0) (hn : x ≠ 3)
      (hit : R^[s] x = R^[t] 3) : False := by
    obtain ⟨n, hn, hd⟩ := h1 x hx hx3 hn (s+18)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show s+18+u = (18+u)+s by omega, Function.iterate_add_apply, hit,
      ← Function.iterate_add_apply, Nat.add_assoc, terminal] at hd
    omega
  by_cases ea : a = 3
  · subst a; exact avoid b j i hb h3b (Ne.symm hab) he.symm
  by_cases eb : b = 3
  · subst b; exact avoid a i j ha h3a hab he
  obtain ⟨n, hn⟩ := h2 a ha b hb h3a h3b ea eb hab (i+j)
  have h := discrepancy he.symm n
  rw [Nat.add_comm j i] at h
  exact hn.elim (Nat.not_lt_of_ge h) (Nat.not_lt_of_ge (discrepancy he n))

end OMA.R_oeis_a091675_R1_H1_R1
