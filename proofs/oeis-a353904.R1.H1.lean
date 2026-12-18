import OMAReductions.R_oeis_a353904_R1

/- The decimal digits of x and y are complementary if x+y+1 is a multiple
of a large enough power of ten. Choosing that multiple also divisible by x
gives arbitrarily large candidates coprime to x. -/

open OMA.S_oeis_a353904

private theorem complement (d x y t : ℕ) (hx : x < 10 ^ d)
    (hs : x + y + 1 = 10 ^ d * t) : DigitsDiffer x y := by
  induction d generalizing x y with
  | zero =>
    have hz : x = 0 := by simpa using hx
    simp [DigitsDiffer, hz]
  | succ d ih =>
    by_cases h0 : x = 0
    · simp [DigitsDiffer, h0]
    by_cases h1 : y = 0
    · simp [DigitsDiffer, h1]
    have eq : x + y + 1 = 10 * (10 ^ d * t) := by rw [hs, pow_succ]; ring
    have rest := ih (x / 10) (y / 10) (by rw [pow_succ] at hx; omega) (by omega)
    intro p hp
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h0,
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h1] at hp
    rcases List.mem_cons.mp hp with he | he
    · subst p
      change x % 10 ≠ y % 10
      omega
    · exact rest p he

private theorem available (a : ℕ → ℕ) (n : ℕ) (ha : 0 < a n) :
    {k | IsCandidate a n k}.Nonempty := by
  let x := a n
  let b := ∑ i ∈ Finset.range (n+1), a i
  let d := (Nat.digits 10 x).length
  let z := 10 ^ d * (b + 4)
  let y := x * (z-1) - 1
  have hx : 0 < x := ha
  have hz : b+4 ≤ z := Nat.le_mul_of_pos_left _ (by positivity)
  have hm : z-1 ≤ x * (z-1) := Nat.le_mul_of_pos_left _ hx
  have hy : y+1 = x * (z-1) := by dsimp [y]; omega
  have hi (i : ℕ) (h : i ≤ n) : a i ≤ b :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hadd : x + y + 1 = 10 ^ d * ((b+4)*x) := by
    calc
      x + y + 1 = x * ((z-1)+1) := by rw [Nat.mul_add, Nat.mul_one, ← hy]; omega
      _ = x*z := by congr 1; omega
      _ = _ := by dsimp [z]; ring
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro i h
    have := hi i h
    omega
  · exact Nat.Coprime.of_dvd_left (show x ∣ y+1 from ⟨_, hy⟩) (by simp)
  · have := hi n le_rfl
    omega
  · exact complement d x y _ (Nat.lt_base_pow_length_digits (by decide)) hadd

private noncomputable def history : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | n+1 => Function.update (history n) (n+1) (sInf {k | IsCandidate (history n) n k})

private theorem fixedEntry (i n : ℕ) (h : i ≤ n) : history n i = history i i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    by_cases e : i = n+1
    · rw [e]
    · rw [history, Function.update_of_ne e, ih (by omega)]

private theorem positiveEntry (n : ℕ) : 0 < history n n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [history, Function.update_self]
    exact (Nat.sInf_mem (available _ n ih)).1

theorem OMA.solution : OMA.R_oeis_a353904_R1.H1 := by
  let a := fun n => history n n
  refine ⟨a, rfl, ?_⟩
  intro n
  have same : {k | IsCandidate a n k} = {k | IsCandidate (history n) n k} := by
    ext k
    change IsCandidate a n k ↔ IsCandidate (history n) n k
    simp only [IsCandidate, a]
    constructor <;> rintro ⟨hp, h, hc, hn, hd⟩ <;> refine ⟨hp, ?_, hc, hn, hd⟩
    · intro i hi
      rw [fixedEntry i n hi]
      exact h i hi
    · intro i hi
      rw [← fixedEntry i n hi]
      exact h i hi
  change IsLeast {k | IsCandidate a n k} (history (n+1) (n+1))
  rw [same, history, Function.update_self]
  exact ⟨Nat.sInf_mem (available _ n (positiveEntry n)), fun _ h => Nat.sInf_le h⟩
