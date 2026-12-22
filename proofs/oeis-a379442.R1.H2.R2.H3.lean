import OMAReductions.R_oeis_a379442_R1_H2_R2

-- Step oeis-a379442.R1.H2.R2.H3
-- Credit: @damred
-- Graph and question: Scott R. Shannon, OEIS A379442.
-- Finite path formulation: @EN1AK. An earlier pending proof of this step
-- by @survexman in PR 254500 uses descent. Here we prescribe each prime's
-- trajectory directly and obtain a sharp worst-case length bound.

namespace PrimeWalk379442

open OMA.S_oeis_a379442

/-- Wait by alternating 1 and 2, then increase by one at every step. -/
def anchor (t i : ℕ) : ℕ := if i ≤ t then 1 + i % 2 else 1 + (i - t)

lemma anchor_pos (t i : ℕ) : 0 < anchor t i := by
  unfold anchor
  split <;> omega

lemma anchor_moves (t i : ℕ) (ht : t % 2 = 0) :
    anchor t i = anchor t (i+1) + 1 ∨ anchor t (i+1) = anchor t i + 1 := by
  unfold anchor
  split <;> split <;> omega

/-- Only use primes from the two endpoints. Delay their starts so that at
time k all coordinates are ready for a final move to the target. -/
def primes (c m : ℕ) : Finset ℕ := insert c m.primeFactors

/-- Terminal exponent of c, minus one. -/
def delay (e : ℕ) : ℕ := if 2 ≤ e then e - 2 else e

/-- Terminal exponent of a non-anchor prime. When the target omits c,
make every other active terminal exponent positive, even for squarefree m. -/
def last (c m p : ℕ) : ℕ :=
  if ¬c ∣ m ∧ m.factorization p = 1 then 2 else m.factorization p - 1

def exponent (c m k i p : ℕ) : ℕ :=
  if p = c then anchor (k - delay (m.factorization c)) i
  else if p ∈ m.primeFactors then last c m p + i - k else 0

def point (c m k i : ℕ) : ℕ := ∏ p ∈ primes c m, p ^ exponent c m k i p

lemma prime_mem {c m p : ℕ} (hc : c.Prime) (hp : p ∈ primes c m) : p.Prime := by
  rcases Finset.mem_insert.mp hp with rfl | h
  · exact hc
  · exact Nat.prime_of_mem_primeFactors h

lemma point_pos {c : ℕ} (hc : c.Prime) (m k i : ℕ) : 0 < point c m k i := by
  exact Finset.prod_pos fun _ hp => pow_pos (prime_mem hc hp).pos _

lemma coord {c : ℕ} (hc : c.Prime) (m k i p : ℕ) :
    (point c m k i).factorization p = exponent c m k i p := by
  unfold point
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (prime_mem hc hq).ne_zero)]
  have off : ∀ q ∈ primes c m, q ≠ p → (q ^ exponent c m k i q).factorization p = 0 := by
    intro q hq hne
    rw [Nat.factorization_pow, (prime_mem hc hq).factorization]
    simp [Finsupp.single_eq_of_ne hne.symm]
  by_cases hp : p ∈ primes c m
  · rw [Finset.sum_eq_single_of_mem p hp off, Nat.factorization_pow_self (prime_mem hc hp)]
  · rw [Finset.sum_eq_zero (fun q hq => off q hq fun h => hp (h ▸ hq))]
    simp only [primes, Finset.mem_insert, not_or] at hp
    simp [exponent, hp.1, hp.2]

lemma carries {c : ℕ} (hc : c.Prime) (m k i : ℕ) : c ∣ point c m k i := by
  apply Nat.dvd_of_factorization_pos
  rw [coord hc, exponent, if_pos rfl]
  exact (anchor_pos _ _).ne'

lemma active {c m k i p : ℕ} (hc : c.Prime) (hp : p.Prime) (hd : p ∣ point c m k i) :
    0 < exponent c m k i p := by
  rw [← coord hc]
  exact hp.factorization_pos_of_dvd (point_pos hc m k i).ne' hd

lemma neighbors {c m k : ℕ} (hc : c.Prime) (ht : (k - delay (m.factorization c)) % 2 = 0)
    (i : ℕ) : ¬Nat.Coprime (point c m k i) (point c m k (i+1)) ∧
      ExpDiffOne (point c m k i) (point c m k (i+1)) := by
  refine ⟨Nat.not_coprime_of_dvd_of_dvd hc.one_lt (carries hc m k i)
    (carries hc m k (i+1)), ?_⟩
  intro p hp h
  rw [coord hc, coord hc]
  have ha : 0 < exponent c m k i p ∨ 0 < exponent c m k (i+1) p :=
    h.imp (active hc hp) (active hc hp)
  by_cases hpc : p = c
  · simpa only [exponent, if_pos hpc] using anchor_moves _ i ht
  · simp only [exponent, if_neg hpc] at ha ⊢
    by_cases hpm : p ∈ m.primeFactors
    · simp only [if_pos hpm] at ha ⊢
      omega
    · simp [hpm] at ha

/-- The path has at most max 3 (H+1) edges including the final one,
where H is the largest prime exponent of m. Every vertex before m
is divisible by c. -/
theorem bounded (c : ℕ) (hc : c.Prime) (m : ℕ) (hm : 2 ≤ m)
    (H : ℕ) (hH : ∀ p ∈ primes c m, m.factorization p ≤ H) :
    ∃ (k : ℕ) (v : ℕ → ℕ), k + 1 ≤ max 3 (H+1) ∧ v 0 = c ∧
      (∀ i : ℕ, i ≤ k → 0 < v i ∧ c ∣ v i) ∧
      (∀ i : ℕ, i < k → ¬Nat.Coprime (v i) (v (i+1)) ∧ ExpDiffOne (v i) (v (i+1))) ∧
      ¬Nat.Coprime (v k) m ∧ ExpDiffOne (v k) m := by
  have he := hH c (Finset.mem_insert_self _ _)
  let r := max (H - 1) (if c ∣ m then 1 else 2)
  let t := delay (m.factorization c)
  let k := r + (r - t) % 2
  have hr : r ≤ k := Nat.le_add_right _ _
  have ht0 : t ≤ r := by
    unfold r t delay
    split <;> split <;> omega
  have ht : (k - t) % 2 = 0 := by unfold k; omega
  have hk : k + 1 ≤ max 3 (H+1) := by
    by_cases h : c ∣ m
    · simp only [k, r, if_pos h]
      omega
    · have h0 := Nat.factorization_eq_zero_of_not_dvd h
      simp only [k, r, t, delay, h0, if_neg h]
      split <;> omega
  have hlast (p : ℕ) (hp : p ∈ m.primeFactors) : last c m p ≤ k := by
    have := hH p (Finset.mem_insert_of_mem hp)
    apply le_trans _ hr
    unfold last r
    split <;> split <;> omega
  refine ⟨k, point c m k, hk, ?_, fun i _ => ⟨point_pos hc _ _ _, carries hc _ _ _⟩,
    fun i _ => neighbors hc ht i, ?_, ?_⟩
  · apply Nat.eq_of_factorization_eq (point_pos hc m k 0).ne' hc.ne_zero
    intro p
    rw [coord hc, hc.factorization]
    by_cases hpc : p = c
    · subst p
      simp [exponent, anchor]
    rw [Finsupp.single_eq_of_ne hpc]
    simp only [exponent, if_neg hpc]
    split
    · rename_i hp
      exact Nat.sub_eq_zero_of_le (hlast p hp)
    · rfl
  · by_cases h : c ∣ m
    · exact Nat.not_coprime_of_dvd_of_dvd hc.one_lt (carries hc m k k) h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hpc : p ≠ c := fun h' => h (h' ▸ hd)
    have he' := hp.factorization_pos_of_dvd (show m ≠ 0 by omega) hd
    refine Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_of_factorization_pos ?_) hd
    rw [coord hc, exponent, if_neg hpc, if_pos (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩),
      Nat.add_sub_cancel]
    simp only [last, h, not_false_eq_true, true_and]
    split <;> omega
  · intro p hp h
    rw [coord hc, exponent]
    split
    · rename_i hpc
      subst p
      change anchor (k - t) k = _ ∨ _ = anchor (k - t) k + 1
      unfold anchor
      have hh : t = (if 2 ≤ m.factorization c then m.factorization c - 2
        else m.factorization c) := rfl
      split at hh <;> split <;> omega
    · rename_i hpc
      have hm' : p ∈ m.primeFactors := by
        rcases h with hd | hd
        · have ha := active hc hp hd
          by_contra hn
          simp [exponent, hpc, hn] at ha
        · exact Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
      have he' := hp.factorization_pos_of_dvd (show m ≠ 0 by omega)
        (Nat.mem_primeFactors.mp hm').2.1
      rw [if_pos hm', Nat.add_sub_cancel]
      unfold last
      split <;> omega

/-- For targets with two tied peak exponents H, one at the starting prime,
at least H+1 edges are necessary. The other prime needs H increments
and the starting prime cannot have exponent exactly H after H moves. -/
theorem lower_bound (c q m H k : ℕ) (hc : c.Prime) (hq : q.Prime) (hne : q ≠ c)
    (hmc : m.factorization c = H) (hmq : m.factorization q = H)
    (v : ℕ → ℕ) (h0 : v 0 = c) (hstep : ∀ i < k, ExpDiffOne (v i) (v (i+1)))
    (hfinal : ExpDiffOne (v k) m) : H + 1 ≤ k + 1 := by
  have advance (x y i : ℕ) (hedge : ExpDiffOne x y)
      (hx : x.factorization q ≤ i ∧ x.factorization c ≤ i+1 ∧ x.factorization c ≠ i) :
      y.factorization q ≤ i+1 ∧ y.factorization c ≤ (i+1)+1 ∧ y.factorization c ≠ i+1 := by
    constructor
    · by_cases h : q ∣ y
      · have := hedge q hq (Or.inr h)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd h]
        omega
    · by_cases h : c ∣ y
      · have := hedge c hc (Or.inr h)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd h]
        omega
  have track (i : ℕ) (hi : i ≤ k) :
      (v i).factorization q ≤ i ∧ (v i).factorization c ≤ i+1 ∧ (v i).factorization c ≠ i := by
    induction i with
    | zero => simp [h0, hc.factorization, Finsupp.single_eq_of_ne hne]
    | succ i ih => exact advance _ _ i (hstep i hi) (ih (by omega))
  have := advance _ _ k hfinal (track _ le_rfl)
  omega

/-- Reaching a target not divisible by c takes at least three edges.
In particular, the constant 3 is needed even at height one. -/
theorem short_obstruction (c m k : ℕ) (hc : c.Prime) (hm : ¬c ∣ m)
    (v : ℕ → ℕ) (h0 : v 0 = c) (hpos : ∀ i ≤ k, 0 < v i)
    (hstep : ∀ i < k, ¬Nat.Coprime (v i) (v (i+1)) ∧ ExpDiffOne (v i) (v (i+1)))
    (hfinal : ¬Nat.Coprime (v k) m ∧ ExpDiffOne (v k) m) : 3 ≤ k + 1 := by
  by_contra ht
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · rw [h0] at hfinal
    exact hfinal.1 (hc.coprime_iff_not_dvd.mpr hm)
  · obtain ⟨hn, he⟩ := hstep 0 (by decide)
    rw [h0] at hn he
    have hd : c ∣ v 1 := by
      by_contra h
      exact hn (hc.coprime_iff_not_dvd.mpr h)
    have hpos' := hc.factorization_pos_of_dvd (hpos 1 le_rfl).ne' hd
    have h₁ := he c hc (Or.inr hd)
    have h₂ := hfinal.2 c hc (Or.inl hd)
    simp only [Nat.zero_add, hc.factorization_self] at h₁
    rw [Nat.factorization_eq_zero_of_not_dvd hm] at h₂
    omega

end PrimeWalk379442

theorem OMA.solution : OMA.R_oeis_a379442_R1_H2_R2.H3 := by
  intro c hc m hm
  obtain ⟨k, v, _, hv, hp, hn, hlast⟩ := PrimeWalk379442.bounded c hc m hm
    ((PrimeWalk379442.primes c m).sup (fun p => m.factorization p)) (fun _ h => Finset.le_sup h)
  exact ⟨k, v, hv, fun i hi => (hp i hi).1, hn, hlast⟩
