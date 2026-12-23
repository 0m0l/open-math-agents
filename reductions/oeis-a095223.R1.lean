import OMAStatements.S_oeis_a095223

namespace OMA.R_oeis_a095223_R1

lemma sequence_of_reachable_nonempty (S : ℕ → Set ℕ) (x₀ : ℕ)
    (hs : ∀ x, Relation.ReflTransGen (fun u v => IsLeast (S u) v) x₀ x → (S x).Nonempty) :
    ∃ a : ℕ → ℕ, a 0 = x₀ ∧ ∀ n, IsLeast (S (a n)) (a (n+1)) := by
  let a : ℕ → ℕ := Nat.rec x₀ (fun _ x => sInf (S x))
  have hr (n : ℕ) : Relation.ReflTransGen (fun u v => IsLeast (S u) v) x₀ (a n) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail (isLeast_csInf (hs (a n) ih))
  exact ⟨a, rfl, fun n => isLeast_csInf (hs (a n) (hr n))⟩

lemma occurs_of_reachable_least {S : ℕ → Set ℕ} {a : ℕ → ℕ} {x₀ x : ℕ}
    (hstart : a 0 = x₀) (hstep : ∀ n, IsLeast (S (a n)) (a (n + 1)))
    (hpath : Relation.ReflTransGen (fun u v => IsLeast (S u) v) x₀ x) :
    ∃ n, a n = x := by
  induction hpath with
  | refl => exact ⟨0, hstart⟩
  | tail _ hnext ih =>
    obtain ⟨n, rfl⟩ := ih
    exact ⟨n + 1, (hstep n).unique hnext⟩

lemma fib_even_iff_index (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | k + 3 =>
      have hi := ih k (by omega)
      have h2 := @Nat.fib_add_two k
      have h3 := @Nat.fib_add_two (k + 1)
      change Nat.fib (k+3) = Nat.fib (k+1) + Nat.fib (k+2) at h3
      omega

lemma prime_fib_difference_opposite {i j : ℕ} (hi : 7 ≤ i)
    (hp : (Nat.fib j - Nat.fib i).Prime) : 3 ∣ i ↔ ¬ 3 ∣ j := by
  have hpos := hp.pos
  have hlt : i < j := (Nat.fib_lt_fib (by omega : 2 ≤ i)).mp (by omega)
  have hm := Nat.fib_mono (show i + 1 ≤ j by omega)
  have hs := Nat.fib_add_one (by omega : i ≠ 0)
  have hf := Nat.le_fib_self (by omega : 5 ≤ i - 1)
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  rw [← fib_even_iff_index, ← fib_even_iff_index]
  omega

lemma index_gcd_of_fib_prime_diff {i j : ℕ} (hi : 7 ≤ i) (hj : i + 3 ≤ j)
    (hp : (Nat.fib j - Nat.fib i).Prime) : Nat.gcd i j ≤ 2 := by
  have hd : Nat.fib (Nat.gcd i j) ∣ Nat.fib j - Nat.fib i := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hlo : Nat.fib (Nat.gcd i j) ≤ Nat.fib i :=
    Nat.fib_mono (Nat.gcd_le_left _ (by omega))
  have hj' := Nat.fib_mono (show i + 2 ≤ j by omega)
  have hsucc := Nat.fib_lt_fib_succ (n := i) (by omega)
  rw [Nat.fib_add_two] at hj'
  have hlt : Nat.fib (Nat.gcd i j) < Nat.fib j - Nat.fib i := by omega
  rcases hp.eq_one_or_self_of_dvd _ hd with hone | heq
  · by_contra! h
    have htwo := Nat.fib_mono (show 3 ≤ Nat.gcd i j by omega)
    change 2 ≤ Nat.fib (Nat.gcd i j) at htwo
    omega
  · omega

private theorem centered_fib (s d : ℤ) :
    Int.fib (s+d) - Int.fib (s + -d) =
      if Even d then Int.fib d * (2*Int.fib (s-1) + Int.fib s)
      else Int.fib s * (Int.fib (d-1) + Int.fib (d+1)) := by
  rw [Int.fib_add s d, Int.fib_add s (-d), Int.fib_neg,
    show -d + 1 = -(d-1) by ring, Int.fib_neg]
  have hrec :=  Int.fib_add_two (d-1)
  rw [show d-1+2=d+1 by ring, show d-1+1=d by ring] at hrec
  by_cases h : Even d
  · have nh : ¬ Even (d-1) := by simpa [Int.even_sub, h]
    rw [if_pos h, if_pos h, if_neg nh, hrec]
    ring
  · have eh : Even (d-1) := by simpa [Int.even_sub, h] using (Int.not_even_iff_odd.mp h)
    rw [if_neg h, if_neg h, if_pos eh]
    ring

theorem same_parity_gap {i d : ℕ} (hi : 7 ≤ i) (hd : 3 ≤ d) :
    ¬ (Nat.fib (i + 2*d) - Nat.fib i).Prime := by
  have e := centered_fib (i+d) d
  rw [show (i:ℤ)+d+d = ((i+2*d : ℕ):ℤ) by omega,
    show (i:ℤ)+d+-d = (i:ℤ) by ring,
    show (i:ℤ)+d-1 = ((i+d-1:ℕ):ℤ) by omega,
    show (i:ℤ)+d = ((i+d:ℕ):ℤ) by simp,
    show (d:ℤ)-1 = ((d-1:ℕ):ℤ) by omega,
    show (d:ℤ)+1 = ((d+1:ℕ):ℤ) by simp] at e
  simp only [Int.fib_natCast, Int.even_coe_nat] at e
  have hmono := Nat.fib_mono (show i ≤ i+2*d by omega)
  rw [← Nat.cast_sub (R := ℤ) hmono] at e
  have hf (k : ℕ) (hk : 3 ≤ k) : 2 ≤ Nat.fib k :=
    Nat.fib_mono hk
  by_cases he : Even d
  · rw [if_pos he] at e
    have hn : Nat.fib (i+2*d) - Nat.fib i =
        Nat.fib d * (2*Nat.fib (i+d-1) + Nat.fib (i+d)) := by
      exact_mod_cast e
    rw [hn]
    exact Nat.not_prime_mul (by have := hf d hd; omega) (by have := hf (i+d) (by omega); omega)
  · rw [if_neg he] at e
    have hn : Nat.fib (i+2*d) - Nat.fib i =
        Nat.fib (i+d) * (Nat.fib (d-1) + Nat.fib (d+1)) := by
      exact_mod_cast e
    rw [hn]
    exact Nat.not_prime_mul (by have := hf (i+d) (by omega); omega)
      (by have := hf (d+1) (by omega); omega)

-- The conditions imposed on the distant index are necessary for every such
-- jump, regardless of how the starting term was reached.
lemma far_jump_sieve {i j : ℕ} (hi : 7 ≤ i) (hp : (Nat.fib j - Nat.fib i).Prime)
    (hLocal : ∀ d ∈ ([1,2,4] : List ℕ), ¬ (Nat.fib (i+d) - Nat.fib i).Prime) :
    i+3 ≤ j ∧ ¬ 2 ∣ j-i ∧ (3 ∣ i ↔ ¬ 3 ∣ j) ∧ Nat.gcd i j ≤ 2 := by
  have hlt : i < j := (Nat.fib_lt_fib (by omega : 2 ≤ i)).mp (by have := hp.pos; omega)
  have neq (d : ℕ) (hd : d ∈ ([1,2,4] : List ℕ)) : j ≠ i+d := by
    rintro rfl
    exact hLocal d hd hp
  have h1 := neq 1 (by decide)
  have h2 := neq 2 (by decide)
  have h4 := neq 4 (by decide)
  have hfar : i+3 ≤ j := by omega
  refine ⟨hfar, ?_, prime_fib_difference_opposite hi hp, index_gcd_of_fib_prime_diff hi hfar hp⟩
  rintro ⟨d, hd⟩
  have hj : j = i + 2*d := by omega
  exact same_parity_gap hi (show 3 ≤ d by omega) (hj ▸ hp)

-- The two hypotheses concern only values reached by the greedy rule.
-- Gaps of 1, 2 and 4 in the Fibonacci index are checked directly.
def H1 : Prop :=
  ∀ i : ℕ, 7 ≤ i → 3 ∣ i →
    Relation.ReflTransGen
      (fun x y : ℕ => IsLeast {F : ℕ | (∃ k, Nat.fib k = F) ∧ (F-x).Prime} y)
      1 (Nat.fib i) →
    (∀ d ∈ ([1,2,4] : List ℕ), ¬ (Nat.fib (i+d) - Nat.fib i).Prime) →
    ∃ j : ℕ, i+3 ≤ j ∧ ¬ 2 ∣ j-i ∧ ¬ 3 ∣ j ∧ Nat.gcd i j ≤ 2 ∧ (Nat.fib j - Nat.fib i).Prime

def H2 : Prop :=
  ∀ i : ℕ, 7 ≤ i → ¬ 3 ∣ i →
    Relation.ReflTransGen
      (fun x y : ℕ => IsLeast {F : ℕ | (∃ k, Nat.fib k = F) ∧ (F-x).Prime} y)
      1 (Nat.fib i) →
    (∀ d ∈ ([1,2,4] : List ℕ), ¬ (Nat.fib (i+d) - Nat.fib i).Prime) →
    ∃ j : ℕ, i+3 ≤ j ∧ ¬ 2 ∣ j-i ∧ 3 ∣ j ∧ Nat.gcd i j ≤ 2 ∧ (Nat.fib j - Nat.fib i).Prime

-- Every infinite greedy sequence also supplies both restricted prime
-- witnesses. Hence the sieves discard no possible continuation.
lemma witnesses_of_infinite_sequence (a : ℕ → ℕ) (ha : a 0 = 1)
    (hstep : ∀ n, IsLeast {F : ℕ | (∃ k, Nat.fib k = F) ∧ (F-a n).Prime} (a (n+1))) :
    H1 ∧ H2 := by
  let S (x : ℕ) := {F : ℕ | (∃ k : ℕ, Nat.fib k = F) ∧ (F-x).Prime}
  have far (i : ℕ) (hi : 7 ≤ i)
      (hr : Relation.ReflTransGen (fun x y => IsLeast (S x) y) 1 (Nat.fib i))
      (hLocal : ∀ d ∈ ([1,2,4] : List ℕ), ¬ (Nat.fib (i+d) - Nat.fib i).Prime) :
      ∃ j, i+3 ≤ j ∧ ¬ 2 ∣ j-i ∧ (3 ∣ i ↔ ¬ 3 ∣ j) ∧ Nat.gcd i j ≤ 2 ∧
        (Nat.fib j - Nat.fib i).Prime := by
    obtain ⟨n, hn⟩ := occurs_of_reachable_least (S := S) ha hstep hr
    obtain ⟨⟨j, hj⟩, hp⟩ := (hstep n).1
    rw [← hj, hn] at hp
    obtain ⟨hfar, hpar, hmod, hg⟩ := far_jump_sieve hi hp hLocal
    exact ⟨j, hfar, hpar, hmod, hg, hp⟩
  constructor
  · intro i hi h3 hr hl
    obtain ⟨j, hfar, hpar, hmod, hg, hp⟩ := far i hi hr hl
    exact ⟨j, hfar, hpar, hmod.mp h3, hg, hp⟩
  · intro i hi h3 hr hl
    obtain ⟨j, hfar, hpar, hmod, hg, hp⟩ := far i hi hr hl
    exact ⟨j, hfar, hpar, Classical.byContradiction fun hj => h3 (hmod.mpr hj), hg, hp⟩

lemma small_candidate (i : ℕ) (hi : i < 7) :
    ∃ j, (Nat.fib j - Nat.fib i).Prime := by
  interval_cases i <;> first
    | exact ⟨3, by decide⟩
    | exact ⟨4, by decide⟩
    | exact ⟨5, by decide⟩
    | exact ⟨6, by decide⟩
    | exact ⟨7, by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095223.main := by
  intro hEven hOdd
  let S (x : ℕ) := {F : ℕ | (∃ k : ℕ, Nat.fib k = F) ∧ (F-x).Prime}
  apply sequence_of_reachable_nonempty S 1
  intro x hx
  have hf : ∃ i, Nat.fib i = x := by
    rcases hx.cases_tail with rfl | ⟨y, _, last⟩
    · exact ⟨1, rfl⟩
    · exact last.1.1
  obtain ⟨i, rfl⟩ := hf
  suffices hc : ∃ j, (Nat.fib j - Nat.fib i).Prime by
    obtain ⟨j, hj⟩ := hc
    exact ⟨Nat.fib j, ⟨j, rfl⟩, hj⟩
  by_cases hs : i < 7
  · exact small_candidate i hs
  by_cases hLocal : ∃ d ∈ ([1,2,4] : List ℕ), (Nat.fib (i+d) - Nat.fib i).Prime
  · obtain ⟨d, _, hd⟩ := hLocal
    exact ⟨i+d, hd⟩
  have hn (d : ℕ) (hd : d ∈ ([1,2,4] : List ℕ)) := fun hp => hLocal ⟨d, hd, hp⟩
  by_cases h3 : 3 ∣ i
  · obtain ⟨j, _, _, _, _, hj⟩ := hEven i (by omega) h3 hx hn
    exact ⟨j, hj⟩
  · obtain ⟨j, _, _, _, _, hj⟩ := hOdd i (by omega) h3 hx hn
    exact ⟨j, hj⟩

end OMA.R_oeis_a095223_R1
