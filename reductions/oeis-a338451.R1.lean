import OMAStatements.S_oeis_a338451

-- Reduction oeis-a338451.R1 of A338451: a(n) is the least positive number that does not appear among the first n terms of A338338.
-- Credit: @brennanmceachran
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a338451_R1

-- The prime-debut dichotomy was previously derived by @MMexicann in the
-- A338338 team notes of 2026-11-29, including note 498482.
-- After a new prime finishes its first run, the required product is 1, 2 or 3.
-- Some one of these states occurs infinitely often; its multiples are all selected.
def H1 : Prop := ∀ a : ℕ → ℕ+, OMA.S_oeis_a338451.IsA338338 a →
    ∃ d : ℕ+, (d = 2 ∨ d = 3) ∧ ∀ m : ℕ+, ∃ i, a i = d * m

-- Descent along a single tower. For an omitted m it suffices to exhibit one
-- omitted positive power multiple for each base, without bounding its exponent.
def H2 : Prop := ∀ a : ℕ → ℕ+, OMA.S_oeis_a338451.IsA338338 a →
    ∀ d : ℕ+, (d = 2 ∨ d = 3) → ∀ m : ℕ+,
    (∀ j : ℕ, ∃ i, a i = d ^ (j + 1) * m) → ∃ i, a i = m

open OMA.S_oeis_a338451

private noncomputable def primeAt := Nat.nth Nat.Prime
private theorem primeAt_prime (n : ℕ) : (primeAt n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
private theorem primeAt_inj : Function.Injective primeAt :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

private noncomputable def seed (i : ℕ) : ℕ+ :=
  ⟨primeAt (i/3) ^ (i+1), pow_pos (primeAt_prime _).pos _⟩
private theorem seed_dvd {p i : ℕ} (hp : p.Prime) :
    p ∣ (seed i : ℕ) ↔ p = primeAt (i/3) := by
  constructor
  · exact Nat.prime_eq_prime_of_dvd_pow hp (primeAt_prime _)
  · rintro rfl; exact dvd_pow_self _ (by omega : i+1 ≠ 0)
private theorem seed_valid : Valid seed := by
  constructor
  · intro i j hij
    have hd : primeAt (i/3) ∣ (seed j : ℕ) := hij ▸ (seed_dvd (primeAt_prime _)).2 rfl
    have he := (seed_dvd (primeAt_prime _)).1 hd
    have hpow := congrArg (fun z : ℕ+ => (z : ℕ)) hij
    change primeAt (i/3) ^ (i+1) = primeAt (j/3) ^ (j+1) at hpow
    rw [he] at hpow
    have := (pow_right_strictMono₀ (primeAt_prime (j/3)).one_lt).injective hpow
    omega
  · intro p hp i hi
    have he := (seed_dvd hp).1 hi
    refine ⟨3*(i/3), by omega, by omega, ?_, ?_, ?_⟩
    · intro k hk; exact (seed_dvd hp).2 (he.trans (congrArg primeAt (by omega)))
    · by_cases hz : i/3=0
      · left; omega
      · right; intro hd
        have := primeAt_inj (he.symm.trans ((seed_dvd hp).1 hd))
        omega
    · intro hd
      have := primeAt_inj (he.symm.trans ((seed_dvd hp).1 hd))
      omega

private abbrev W := {a : ℕ → ℕ+ // Valid a}
private def Agrees (n : ℕ) (a b : ℕ → ℕ+) := ∀ i < n, a i = b i
private def feasible (a : W) (n k : ℕ) : Prop :=
  ∃ b : W, Agrees n a.val b.val ∧ (b.val n : ℕ) = k
private theorem possible (a : W) (n : ℕ) : ∃ k, feasible a n k :=
  ⟨_, a, fun _ _ => rfl, rfl⟩

noncomputable section
open Classical
private def next (a : W) (n : ℕ) : W := (Nat.find_spec (possible a n)).choose
private theorem next_spec (a : W) (n : ℕ) :
    Agrees n a.val (next a n).val ∧ ((next a n).val n : ℕ) = Nat.find (possible a n) :=
  (Nat.find_spec (possible a n)).choose_spec
private def witness : ℕ → W
  | 0 => ⟨seed, seed_valid⟩
  | n+1 => next (witness n) n
private def seq (i : ℕ) := (witness (i+1)).val i
private theorem stable {i n : ℕ} (h : i < n) : seq i = (witness n).val i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hi : i=n
    · subst i; rfl
    · exact (ih (by omega)).trans ((next_spec (witness n) n).1 i (by omega))

private theorem valid_seq : Valid seq := by
  constructor
  · intro i j hij
    let n := max i j + 1
    exact (witness n).property.1 ((stable (n:=n) (by dsimp [n]; omega)).symm.trans
      (hij.trans (stable (n:=n) (by dsimp [n]; omega))))
  · intro p hp i hi
    let n := i+4
    have h (k : ℕ) (hk : k<n) := stable (i:=k) hk
    obtain ⟨j,hj,hij,run,left,right⟩ := (witness n).property.2 p hp i
      (by rwa [← h i (by dsimp [n]; omega)])
    refine ⟨j,hj,hij,?_,?_,?_⟩
    · intro k hk; rw [h (j+k) (by dsimp [n]; omega)]; exact run k hk
    · rw [h (j-1) (by dsimp [n]; omega)]; exact left
    · rw [h (j+3) (by dsimp [n]; omega)]; exact right

theorem exists_sequence : ∃ a, IsA338338 a := by
  refine ⟨seq, valid_seq, ?_⟩
  intro b hb
  by_cases he : seq=b
  · exact Or.inl he
  · right
    have hd : ∃ i, seq i ≠ b i := by by_contra! h; exact he (funext h)
    let i := Nat.find hd
    have pref (j : ℕ) (hj : j < i) : seq j=b j := not_not.mp (Nat.find_min hd hj)
    refine ⟨i,pref,lt_of_le_of_ne ?_ (Nat.find_spec hd)⟩
    change ((next (witness i) i).val i : ℕ) ≤ (b i : ℕ)
    rw [(next_spec _ _).2]
    exact Nat.find_min' (possible (witness i) i)
      ⟨⟨b,hb⟩,fun j hj => (stable hj).symm.trans (pref j hj),rfl⟩
end

private theorem missing_unbounded (a : ℕ → ℕ+) (hs : Function.Surjective a) (B : ℕ) :
    ∃ n m : ℕ, 1 ≤ n ∧ LeastMissing a n m ∧ B < m := by
  classical
  let idx (j : ℕ) := (hs (⟨j+1, by omega⟩ : ℕ+)).choose
  have hit (j : ℕ) : (a (idx j) : ℕ) = j+1 := congrArg Subtype.val (hs _).choose_spec
  let n := (∑ j ∈ Finset.range B, idx j) + 1
  have idx_lt {j : ℕ} (hj : j < B) : idx j < n := by
    have h := Finset.single_le_sum (f := idx) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    dsimp [n]; omega
  let M := (∑ i ∈ Finset.range n, (a i : ℕ)) + 1
  have miss : ∃ k : ℕ, 0 < k ∧ ∀ i < n, (a i : ℕ) ≠ k := by
    refine ⟨M, by dsimp [M]; omega, ?_⟩
    intro i hi
    have h := Finset.single_le_sum (f := fun j => (a j : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)
    dsimp [M]; omega
  let m := Nat.find miss
  have hm := Nat.find_spec miss
  refine ⟨n,m,by dsimp [n]; omega,⟨hm,fun j hj => Nat.find_min' miss hj⟩,?_⟩
  by_contra! h
  have pos : 0 < m := hm.1
  have he := hit (m-1)
  exact hm.2 (idx (m-1)) (idx_lt (by omega)) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338451.main := by
  intro h1 h2
  refine ⟨exists_sequence, ?_⟩
  intro a ha
  obtain ⟨d,hd,cover⟩ := h1 a ha
  have hs : Function.Surjective a := by
    intro m
    apply h2 a ha d hd m
    intro j
    simpa only [pow_succ', mul_assoc] using cover (d ^ j * m)
  exact ⟨missing_unbounded a hs, hs⟩

end OMA.R_oeis_a338451_R1
