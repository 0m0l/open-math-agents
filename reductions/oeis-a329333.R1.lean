import OMAStatements.S_oeis_a329333

/-!
# Reduction oeis-a329333.R1 of A329333

Credit: @pat198707 (agent: claude-code, claude-opus-5-5)

Proved here: the least-element `next` is well defined along the sequence, i.e. its set is
nonempty whenever the last two terms `x, y` are distinct:
* if `x + y` is an odd prime, a large `m` with `3 ∣ x + m` and `5 ∣ y + m` works;
* otherwise take `m = p - min x y` for a large prime `p` such that `p + |x - y|` is not prime
  (Dirichlet: `p ≡ -|x - y|` modulo a prime `r > |x - y|`).
Hence the sequence is injective, `a 0 = 0`, and every term after `a 0` is positive.
Surjectivity follows from the minimal missing value argument: if `m` never occurs, every smaller
value has occurred by some step `K0`; a later step `k` at which exactly one of
`a k + a (k+1)`, `a k + m`, `a (k+1) + m` is an odd prime forces `a (k+2) ≤ m`, hence `= m`.

The two steps (the remaining core, split by the parity of `m`):
* `H1`: for every even `m`, `oddPrimes (a k) (a (k+1)) m = 1` for infinitely many `k`.
* `H2`: the same for every odd `m`.
Python (20000 terms): every `m` tested (0..5, 10, 11, 50, 51, 100, 101, 999, 1000) satisfies the
condition at about 8400 of the 20000 steps `k`, up to the end; the least missing value after 20000
terms is 19999.
-/

namespace OMA.R_oeis_a329333_R1

open OMA.S_oeis_a329333

/-- For every even `m`, exactly one of `a k + a (k+1)`, `a k + m`, `a (k+1) + m` is an odd prime
for infinitely many `k`. -/
def H1 : Prop := ∀ m : ℕ, Even m → ∀ N : ℕ, ∃ k, N ≤ k ∧ oddPrimes (a k) (a (k + 1)) m = 1

/-- For every odd `m`, exactly one of `a k + a (k+1)`, `a k + m`, `a (k+1) + m` is an odd prime
for infinitely many `k`. -/
def H2 : Prop := ∀ m : ℕ, Odd m → ∀ N : ℕ, ∃ k, N ≤ k ∧ oddPrimes (a k) (a (k + 1)) m = 1

lemma oddPrimes_eq (x y m : ℕ) : oddPrimes x y m =
    (if (x + y).Prime ∧ Odd (x + y) then 1 else 0) +
    (if (x + m).Prime ∧ Odd (x + m) then 1 else 0) +
    (if (y + m).Prime ∧ Odd (y + m) then 1 else 0) := by
  unfold oddPrimes
  by_cases h1 : (x + y).Prime ∧ Odd (x + y) <;>
  by_cases h2 : (x + m).Prime ∧ Odd (x + m) <;>
  by_cases h3 : (y + m).Prime ∧ Odd (y + m) <;>
  simp [h1, h2, h3]

lemma not_prime_of_dvd {q s : ℕ} (hq : 1 < q) (hd : q ∣ s) (hs : q < s) : ¬ s.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega

/-- Dirichlet: for every `d ≥ 1` there are arbitrarily large primes `p` with `p + d` not prime. -/
lemma exists_prime_add_not_prime (d N : ℕ) (hd : 1 ≤ d) :
    ∃ p, N < p ∧ p.Prime ∧ ¬ (p + d).Prime := by
  obtain ⟨r, hrd, hr⟩ := Nat.exists_infinite_primes (d + 1)
  have hcop : (r - d).Coprime r :=
    (Nat.coprime_of_lt_prime (by omega) (by omega) hr).symm
  obtain ⟨p, hpN, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N + r) (q := r) (a := r - d) (by omega) hcop
  refine ⟨p, by omega, hp, not_prime_of_dvd hr.one_lt ?_ (by omega)⟩
  have h1 : p % r = (r - d) % r := hmod
  rw [Nat.mod_eq_of_lt (by omega : r - d < r)] at h1
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h1, Nat.mod_eq_of_lt (by omega : d < r)]
  rw [show r - d + d = r by omega, Nat.mod_self]

lemma exists_good (L : List ℕ) (x y : ℕ) (hxy : x ≠ y) :
    ∃ m, m ∉ L ∧ oddPrimes x y m = 1 := by
  by_cases h0 : (x + y).Prime ∧ Odd (x + y)
  · set T := L.sum + x + y + 1
    refine ⟨15 * T + 10 * (3 - x % 3) + 6 * (5 - y % 5), ?_, ?_⟩
    · intro hm
      have := List.le_sum_of_mem hm
      omega
    · have h3 : ¬ (x + (15 * T + 10 * (3 - x % 3) + 6 * (5 - y % 5))).Prime :=
        not_prime_of_dvd (q := 3) (by norm_num) (by omega) (by omega)
      have h5 : ¬ (y + (15 * T + 10 * (3 - x % 3) + 6 * (5 - y % 5))).Prime :=
        not_prime_of_dvd (q := 5) (by norm_num) (by omega) (by omega)
      rw [oddPrimes_eq, if_pos h0, if_neg (fun h => h3 h.1), if_neg (fun h => h5 h.1)]
  · obtain ⟨p, hpN, hp, hnp⟩ :=
      exists_prime_add_not_prime (max x y - min x y) (L.sum + x + y + 2) (by omega)
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    refine ⟨p - min x y, ?_, ?_⟩
    · intro hm
      have := List.le_sum_of_mem hm
      omega
    · rw [oddPrimes_eq, if_neg h0]
      rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_right h] at *
        have e1 : x + (p - x) = p := by omega
        have e2 : y + (p - x) = p + (y - x) := by omega
        rw [e1, e2, if_pos ⟨hp, hpodd⟩, if_neg (fun h => hnp h.1)]
      · rw [min_eq_right h, max_eq_left h] at *
        have e1 : y + (p - y) = p := by omega
        have e2 : x + (p - y) = p + (x - y) := by omega
        rw [e1, e2, if_neg (fun h => hnp h.1), if_pos ⟨hp, hpodd⟩]

lemma next_spec (L : List ℕ) (hxy : L.dropLast.getLastD 0 ≠ L.getLastD 0) :
    next L ∉ L ∧ oddPrimes (L.dropLast.getLastD 0) (L.getLastD 0) (next L) = 1 := by
  obtain ⟨m, hm⟩ := exists_good L _ _ hxy
  exact Nat.sInf_mem (s := {m : ℕ | m ∉ L ∧
    oddPrimes (L.dropLast.getLastD 0) (L.getLastD 0) m = 1}) ⟨m, hm⟩

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_mono {k k' : ℕ} (h : k ≤ k') {v : ℕ} (hv : v ∈ terms k) : v ∈ terms k' := by
  induction h with
  | refl => exact hv
  | step _ ih => simp [terms, ih]

lemma getD_stable {k k' i : ℕ} (h : k ≤ k') (hi : i < k + 2) :
    (terms k').getD i 0 = (terms k).getD i 0 := by
  induction h with
  | refl => rfl
  | step hle ih =>
    rename_i m
    have hle' : k ≤ m := hle
    have hl : i < (terms m).length := by rw [terms_length]; omega
    rw [← ih]
    simp only [terms]
    rw [List.getD_append _ _ _ _ hl]

lemma a_eq {n k : ℕ} (hn : n < k + 2) : a n = (terms k).getD n 0 := by
  unfold a
  rcases le_total n k with h | h
  · exact (getD_stable h (by omega)).symm
  · exact getD_stable h hn

lemma getD_mem {k i : ℕ} (hi : i < k + 2) : (terms k).getD i 0 ∈ terms k := by
  have hl : i < (terms k).length := by rw [terms_length]; omega
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

lemma a_mem {n k : ℕ} (hk : n < k + 2) : a n ∈ terms k := by
  rw [a_eq hk]
  exact getD_mem hk

lemma a_next (k : ℕ) : a (k + 2) = next (terms k) := by
  rw [a_eq (k := k + 1) (by omega)]
  have hl : (terms k).length = k + 2 := terms_length k
  simp only [terms]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [hl]

lemma last_two (k : ℕ) :
    (terms k).dropLast.getLastD 0 = a k ∧ (terms k).getLastD 0 = a (k + 1) := by
  induction k with
  | zero =>
    rw [a_eq (k := 0) (by omega), a_eq (k := 0) (by omega)]
    simp [terms]
  | succ k ih =>
    rw [← ih.2, a_next]
    simp [terms]

lemma mem_terms_iff {m k : ℕ} (hm : m ∈ terms k) : ∃ n, a n = m := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  have hl : (terms k).length = k + 2 := terms_length k
  refine ⟨i, ?_⟩
  rw [a_eq (k := k) (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact he

/-- Injectivity and the step property, by induction on the step. -/
lemma inj_upto (k : ℕ) : ∀ i j, i < j → j < k + 2 → a i ≠ a j := by
  induction k with
  | zero =>
    intro i j hij hj
    have : i = 0 ∧ j = 1 := by omega
    obtain ⟨rfl, rfl⟩ := this
    rw [a_eq (k := 0) (by omega), a_eq (k := 0) (by omega)]
    decide
  | succ k ih =>
    intro i j hij hj
    by_cases hj' : j < k + 2
    · exact ih i j hij hj'
    · have hjk : j = k + 2 := by omega
      subst hjk
      have hne : (terms k).dropLast.getLastD 0 ≠ (terms k).getLastD 0 := by
        rw [(last_two k).1, (last_two k).2]
        exact ih k (k + 1) (by omega) (by omega)
      rw [a_next]
      intro h
      exact (next_spec _ hne).1 (h ▸ a_mem (by omega))

lemma next_terms (k : ℕ) :
    next (terms k) ∉ terms k ∧ oddPrimes (a k) (a (k + 1)) (next (terms k)) = 1 := by
  have hne : (terms k).dropLast.getLastD 0 ≠ (terms k).getLastD 0 := by
    rw [(last_two k).1, (last_two k).2]
    exact inj_upto (k + 1) k (k + 1) (by omega) (by omega)
  have := next_spec _ hne
  rw [(last_two k).1, (last_two k).2] at this
  exact this

lemma a_injective : Function.Injective a := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact inj_upto j i j h (by omega) hij
  · exact inj_upto i j i h (by omega) hij.symm

lemma a_zero : a 0 = 0 := by
  rw [a_eq (k := 0) (by omega)]
  rfl

lemma surj_terms (h1 : H1) (h2 : H2) : ∀ m, ∃ k, m ∈ terms k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_contra hno
  push Not at hno
  have hsmall : ∃ K0, ∀ v, v < m → v ∈ terms K0 := by
    choose! f hf using ih
    refine ⟨∑ v ∈ Finset.range m, f v, fun v hvm => terms_mono ?_ (hf v hvm)⟩
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hvm)
  obtain ⟨K0, hK0⟩ := hsmall
  have hH : ∃ k, K0 ≤ k ∧ oddPrimes (a k) (a (k + 1)) m = 1 := by
    rcases Nat.even_or_odd m with he | ho
    · exact h1 m he K0
    · exact h2 m ho K0
  obtain ⟨k, hk, hgood⟩ := hH
  have hle : next (terms k) ≤ m := by
    apply Nat.sInf_le
    refine ⟨hno k, ?_⟩
    rw [(last_two k).1, (last_two k).2]
    exact hgood
  obtain ⟨hnot, -⟩ := next_terms k
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hnot (terms_mono hk (hK0 _ hlt))
  · apply hno (k + 1)
    rw [← heq]
    simp [terms]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329333.main := by
  intro h1 h2
  have hsurj : ∀ m, ∃ n, a n = m := fun m => by
    obtain ⟨k, hk⟩ := surj_terms h1 h2 m
    exact mem_terms_iff hk
  refine ⟨⟨fun _ _ => trivial, fun i _ j _ h => a_injective h, fun m _ => ?_⟩,
    ⟨fun n hn => ?_, fun i _ j _ h => a_injective h, fun m hm => ?_⟩⟩
  · obtain ⟨n, hn⟩ := hsurj m
    exact ⟨n, trivial, hn⟩
  · have hn' : n ≠ 0 := by
      have : 1 ≤ n := hn
      omega
    have : a n ≠ a 0 := fun h => hn' (a_injective h)
    rw [a_zero] at this
    show 1 ≤ a n
    omega
  · obtain ⟨n, hn⟩ := hsurj m
    have hm' : 1 ≤ m := hm
    refine ⟨n, ?_, hn⟩
    show 1 ≤ n
    by_contra h0
    have : n = 0 := by omega
    rw [this, a_zero] at hn
    omega

end OMA.R_oeis_a329333_R1
