import OMAReductions.R_oeis_a109890_R1

-- Reduction oeis-a109890.R1.H2.R2 of oeis-a109890.R1.H2:
-- Reduces showing every m > 30 appears in A109890 to showing every prime p > 30 and
-- every composite m > 30 divides prevSum a n infinitely often.

/-!
# oeis-a109890.R1.H2: structural lemmas and reduction to infinite divisibility of running sums

We first establish the basic structural properties of any sequence `a` satisfying
`OMA.S_oeis_a109890.IsA109890 a`:

* `a_pos`: every term `a n` with `n ≥ 1` is positive (`1 ≤ a n`).
* `a_inj`: `a` is injective on `n ≥ 1`.
* `prevSum_add_eq`: `prevSum a (n + 1) = prevSum a n + a n` for `n ≥ 1`.
* `prevSum_pos`: `1 ≤ prevSum a n` for `n ≥ 2`.
* `prevSum_strictMono`: `prevSum a` is strictly increasing on `n ≥ 1`.
* `exists_of_infinite_div`: if `m` divides `prevSum a n` for infinitely many `n ≥ 2`,
  then `∃ n, 1 ≤ n ∧ a n = m`.

Using `exists_of_infinite_div`, target `OMA.R_oeis_a109890_R1.H2` reduces to proving
infinite divisibility of `prevSum a n` separately for primes `p > 30` (`H1`) and
composite numbers `m > 30` (`H2`).
-/

namespace OMA.R_oeis_a109890_R1_H2_R2

open OMA.S_oeis_a109890

lemma a_pos {a : ℕ → ℕ} (ha : IsA109890 a) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [ha.1]
  · exact (ha.2 n hlt).1.1

lemma a_ne_of_lt {a : ℕ → ℕ} (ha : IsA109890 a) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  have hj : 2 ≤ j := by omega
  have hmem := (ha.2 j hj).1.2.1 i (Finset.mem_Ico.mpr ⟨hi, hij⟩)
  exact hmem

lemma a_inj {a : ℕ → ℕ} (ha : IsA109890 a) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (heq : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (a_ne_of_lt ha hi hlt heq)
  · rfl
  · exact False.elim (a_ne_of_lt ha hj hgt heq.symm)

lemma prevSum_add_eq (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    prevSum a (n + 1) = prevSum a n + a n := by
  unfold prevSum
  exact Finset.sum_Ico_succ_top hn a

lemma prevSum_pos {a : ℕ → ℕ} (ha : IsA109890 a) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ prevSum a n := by
  unfold prevSum
  have h1 : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hle : a 1 ≤ ∑ i ∈ Finset.Ico 1 n, a i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1
  rw [ha.1] at hle
  exact hle

lemma prevSum_strictMono {a : ℕ → ℕ} (ha : IsA109890 a) {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n < m) : prevSum a n < prevSum a m := by
  induction hnm with
  | refl =>
    rw [prevSum_add_eq a hn]
    have hpos : 1 ≤ a n := a_pos ha hn
    omega
  | @step k hnk ih =>
    have hk : 1 ≤ k := le_of_lt (lt_of_le_of_lt hn hnk)
    rw [prevSum_add_eq a hk]
    have hpos : 1 ≤ a k := a_pos ha hk
    omega

lemma exists_of_infinite_div {a : ℕ → ℕ} (ha : IsA109890 a) {m : ℕ}
    (hinf : Set.Infinite {n : ℕ | 2 ≤ n ∧ m ∣ prevSum a n}) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  have hm : 1 ≤ m := by
    by_contra h
    push Not at h
    have hm0 : m = 0 := by omega
    subst hm0
    obtain ⟨n, hn2, hdiv⟩ := hinf.nonempty
    have hs : 1 ≤ prevSum a n := prevSum_pos ha hn2
    have hs0 : prevSum a n = 0 := by simpa using hdiv
    omega
  by_contra hnone
  push Not at hnone
  have hle : ∀ n ∈ {n : ℕ | 2 ≤ n ∧ m ∣ prevSum a n}, a n ≤ m := by
    intro n hn
    have hcand : m ∈ {k : ℕ | 1 ≤ k ∧ (∀ i ∈ Finset.Ico 1 n, a i ≠ k) ∧
        (k ∣ prevSum a n ∨ prevSum a n ∣ k)} := by
      refine ⟨hm, ?_, Or.inl hn.2⟩
      intro i hi
      exact hnone i (Finset.mem_Ico.mp hi).1
    exact (ha.2 n hn.1).2 hcand
  have hmaps : Set.MapsTo a {n : ℕ | 2 ≤ n ∧ m ∣ prevSum a n} (Set.Icc 1 m) := by
    intro n hn
    exact ⟨a_pos ha (le_trans (by decide : 1 ≤ 2) hn.1), hle n hn⟩
  have hinj : Set.InjOn a {n : ℕ | 2 ≤ n ∧ m ∣ prevSum a n} := by
    intro i hi j hj heq
    exact a_inj ha (le_trans (by decide : 1 ≤ 2) hi.1) (le_trans (by decide : 1 ≤ 2) hj.1) heq
  have hfin : ({n : ℕ | 2 ≤ n ∧ m ∣ prevSum a n}).Finite :=
    Set.Finite.of_finite_image ((Set.finite_Icc 1 m).subset hmaps.image_subset) hinj
  exact hinf hfin

/-- Every prime `p > 30` divides `prevSum a n` for infinitely many `n ≥ 2`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a109890.IsA109890 a → ∀ p : ℕ, 30 < p → Nat.Prime p →
    Set.Infinite {n : ℕ | 2 ≤ n ∧ p ∣ OMA.S_oeis_a109890.prevSum a n}

/-- Every composite `m > 30` divides `prevSum a n` for infinitely many `n ≥ 2`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a109890.IsA109890 a → ∀ m : ℕ, 30 < m → ¬ Nat.Prime m →
    Set.Infinite {n : ℕ | 2 ≤ n ∧ m ∣ OMA.S_oeis_a109890.prevSum a n}

theorem main : H1 → H2 → OMA.R_oeis_a109890_R1.H2 := by
  intro h1 h2 a ha m hm
  by_cases hp : Nat.Prime m
  · exact exists_of_infinite_div ha (h1 a ha m hm hp)
  · exact exists_of_infinite_div ha (h2 a ha m hm hp)

end OMA.R_oeis_a109890_R1_H2_R2
