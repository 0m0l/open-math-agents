import OMAReductions.R_oeis_a397340_R1

-- Reduction oeis-a397340.R1.H2.R1 of step oeis-a397340.R1.H2
-- Credit: @dywsy21

/-!
Write each term as the product of two consecutive labels. Start with 1 and 6.
Until the first failure, the next label is the least multiplier above 1 giving
a new squarefree product and coprime to the label two places back.

Both questions concern only finite prefixes ending when a new prime p enters.
For a visit y, q, z as in H2, each squarefree q * x below 2 * p with x > 1
satisfies x ≤ z and x < 2 * y. If y divides x then x = y, so the incoming
term suffices. Otherwise the greedy rule covers q * x by the time q leaves.
This accounts for every squarefree composite below 2 * p except twice a prime.

H1 lets us handle those remaining products by induction on prime introductions.
An odd incoming label forces a new prime to go straight to 2. Bertrand's
postulate then puts any candidate for a first failure within the covered range.
-/

namespace OMA.R_oeis_a397340_R1_H2_R1

/-- For consecutive primes above 3, at least one of their first appearances
has an odd incoming label. -/
def H1 : Prop :=
  ∀ (b : ℕ → ℕ) (j : ℕ),
  let a := fun n => b n * b (n + 1)
  let fresh := fun n p => Nat.Prime p ∧ b (n + 1) = p ∧ ∀ t < n, ¬p ∣ a t
  b 0 = 1 → b 1 = 6 →
  (∀ n, 0 < n → n ≤ j →
    1 < b (n + 1) ∧ Squarefree (a n) ∧ (b (n - 1)).Coprime (b (n + 1)) ∧
    (∀ k < n, a k ≠ a n) ∧
    ∀ d, 1 < d → d < b (n + 1) → Squarefree (b n * d) → (b (n - 1)).Coprime d →
      ∃ k < n, a k = b n * d) →
  ∀ i q p : ℕ, 0 < i → i < j → 3 < q → q < p → fresh i q → fresh j p →
    (∀ r : ℕ, q < r → r < p → ¬r.Prime) → 2 ∣ b i → ¬2 ∣ b j

/-- At the introduction of a prime p, each small odd prime q has already
received a prime label y and sent a label z with q * y ≥ p and q * (z + 1) ≥ 2 * p. -/
def H2 : Prop :=
  ∀ (b : ℕ → ℕ) (j : ℕ),
  let a := fun n => b n * b (n + 1)
  let fresh := fun n p => Nat.Prime p ∧ b (n + 1) = p ∧ ∀ t < n, ¬p ∣ a t
  b 0 = 1 → b 1 = 6 →
  (∀ n, 0 < n → n ≤ j →
    1 < b (n + 1) ∧ Squarefree (a n) ∧ (b (n - 1)).Coprime (b (n + 1)) ∧
    (∀ k < n, a k ≠ a n) ∧
    ∀ d, 1 < d → d < b (n + 1) → Squarefree (b n * d) → (b (n - 1)).Coprime d →
      ∃ k < n, a k = b n * d) →
  ∀ p : ℕ, 0 < j → 3 < p → fresh j p →
    ∀ q : ℕ, q.Prime → 2 < q → q * (q + 2) < 2 * p →
      ∃ i, 0 < i ∧ i ≤ j ∧ b i = q ∧ (b (i - 1)).Prime ∧
        p ≤ q * b (i - 1) ∧ 2 * p ≤ q * (b (i + 1) + 1)

/-- The label at the start is 1. The label after a term is the product of
the primes whose run starts there. Each term is the product of its two labels. -/
lemma walk_of_minima (a : ℕ → ℕ)
    (h : let available := fun (n z : ℕ) =>
           Squarefree z ∧ 1 < z ∧ ¬ z.Prime ∧ (∀ i < n, a i ≠ z) ∧
           ∀ i, n = i + 1 → ∀ p : ℕ, p.Prime → p ∣ a i →
             ((i ≠ 0 ∧ p ∣ a (i - 1)) ↔ ¬p ∣ z)
         ∀ n, available n (a n) ∧ ∀ z, available n z → a n ≤ z) :
    ∃ b : ℕ → ℕ, b 0 = 1 ∧
      (∀ n, b (n + 1) =
        ∏ p ∈ (a n).primeFactors.filter (fun p => ¬(n ≠ 0 ∧ p ∣ a (n - 1))), p) ∧
      (∀ n, a n = b n * b (n + 1)) ∧
      (∀ n, Squarefree (a n) ∧ 1 < a n ∧ ¬(a n).Prime ∧ (∀ i < n, a i ≠ a n)) ∧
      (∀ n, (b (n - 1)).Coprime (b (n + 1))) ∧
      ∀ n d, d < b (n + 1) → Squarefree (b n * d) → 1 < b n * d →
        ¬(b n * d).Prime → (b (n - 1)).Coprime d → ∃ j < n, a j = b n * d := by
  dsimp only at h
  let f := fun n => ∏ p ∈ (a n).primeFactors.filter
    (fun p => ¬(n ≠ 0 ∧ p ∣ a (n - 1))), p
  let b := fun n : ℕ => if n = 0 then 1 else f (n - 1)
  have b0 : b 0 = 1 := by simp [b]
  have hb (n : ℕ) : b (n + 1) = f n := by simp [b]
  have left (n : ℕ) : b n = ∏ p ∈ (a n).primeFactors.filter
      (fun p => n ≠ 0 ∧ p ∣ a (n - 1)), p := by
    cases n with
    | zero => simp [b0]
    | succ i =>
      rw [hb]
      have hsets : (a i).primeFactors.filter (fun p => ¬(i ≠ 0 ∧ p ∣ a (i - 1))) =
          (a (i + 1)).primeFactors.filter (fun p => i + 1 ≠ 0 ∧ p ∣ a (i + 1 - 1)) := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero (h i).1.1.ne_zero,
          Nat.mem_primeFactors_of_ne_zero (h (i + 1)).1.1.ne_zero,
          Nat.add_sub_cancel]
        constructor
        · rintro ⟨⟨hp, hi⟩, ho⟩
          refine ⟨⟨hp, ?_⟩, Nat.succ_ne_zero i, hi⟩
          by_contra hn
          exact ho (((h (i + 1)).1.2.2.2.2 i rfl p hp hi).2 hn)
        · rintro ⟨⟨hp, hn⟩, _, hi⟩
          exact ⟨⟨hp, hi⟩, fun ho => ((h (i + 1)).1.2.2.2.2 i rfl p hp hi).1 ho hn⟩
      unfold f
      rw [hsets]
  have factor (n : ℕ) : a n = b n * b (n + 1) := by
    rw [left, hb]
    unfold f
    rw [Finset.prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree (h n).1.1]
  have sf (n : ℕ) : Squarefree (b n * b (n + 1)) := factor n ▸ (h n).1.1
  have out (i p : ℕ) (hp : p.Prime) (hi : p ∣ a i) :
      (i ≠ 0 ∧ p ∣ a (i - 1)) ↔ p ∣ b i := by
    rw [← show p ∈ (b i).primeFactors ↔ p ∣ b i by
      rw [Nat.mem_primeFactors_of_ne_zero (sf i).of_mul_left.ne_zero, and_iff_right hp]]
    rw [left, Nat.primeFactors_prod (fun _ he =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp he).1), Finset.mem_filter,
      Nat.mem_primeFactors_of_ne_zero (h i).1.1.ne_zero, and_iff_right (And.intro hp hi)]
  refine ⟨b, b0, hb, factor, fun n => ⟨(h n).1.1, (h n).1.2.1, (h n).1.2.2.1,
    (h n).1.2.2.2.1⟩, ?_, ?_⟩
  · rintro (_ | i)
    · simp [b0]
    · rw [Nat.add_sub_cancel]
      apply Nat.coprime_of_dvd
      intro p hp hd he
      have hi : p ∣ a i := by rw [factor]; exact dvd_mul_of_dvd_left hd _
      apply ((h (i + 1)).1.2.2.2.2 i rfl p hp hi).1 ((out i p hp hi).2 hd)
      rw [factor]
      exact dvd_mul_of_dvd_right he _
  · intro n d hd hs hg hn hc
    by_contra hnew
    have hmin : a n ≤ b n * d := by
      refine (h n).2 _ ⟨hs, hg, hn, fun j hj he => hnew ⟨j, hj, he⟩, ?_⟩
      rintro i rfl p hp hi
      rw [out i p hp hi]
      constructor
      · intro hi' he
        have hbd := Nat.coprime_of_squarefree_mul (sf i)
        rcases hp.dvd_mul.mp he with ht | ht
        · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hi' ht hbd
        · rw [Nat.add_sub_cancel] at hc
          exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hi' ht hc
      · intro hnot
        rw [factor] at hi
        exact (hp.dvd_mul.mp hi).resolve_right fun hdiv => hnot (dvd_mul_of_dvd_left hdiv _)
    rw [factor] at hmin
    exact (Nat.mul_lt_mul_of_pos_left hd (Nat.pos_of_ne_zero (sf n).of_mul_left.ne_zero)).not_ge hmin

variable {a b : ℕ → ℕ}

/-- Each smaller squarefree label coprime to both preceding labels has a
witness in the earlier inventory. -/
lemma used_product (fac : ∀ n, a n = b n * b (n + 1))
    (sf : ∀ n, Squarefree (a n))
    (small : ∀ n d, d < b (n + 1) → Squarefree (b n * d) → 1 < b n * d →
        ¬(b n * d).Prime → (b (n - 1)).Coprime d → ∃ j < n, a j = b n * d)
    {n d : ℕ} (hu : 1 < b n) (hd : 1 < d) (hlt : d < b (n + 1))
    (hs : Squarefree d) (hc : (b n).Coprime d) (hw : (b (n - 1)).Coprime d) :
    ∃ j < n, a j = b n * d := by
  have he : Squarefree (b n * b (n + 1)) := fac n ▸ sf n
  exact small n d hlt (Nat.squarefree_mul_iff.mpr ⟨hc, he.of_mul_left, hs⟩)
    (Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, Or.inl hu⟩)
    (Nat.not_prime_mul hu.ne' hd.ne') hw

/-- A prime which has never occurred gives an upper bound on the next label. -/
lemma fresh_bound (fac : ∀ n, a n = b n * b (n + 1))
    (sf : ∀ n, Squarefree (a n))
    (small : ∀ n d, d < b (n + 1) → Squarefree (b n * d) → 1 < b n * d →
        ¬(b n * d).Prime → (b (n - 1)).Coprime d → ∃ j < n, a j = b n * d)
    {n p : ℕ} (hn : 0 < n) (hu : 1 < b n) (hp : p.Prime)
    (hf : ∀ i < n, ¬p ∣ a i) : b (n + 1) ≤ p := by
  have ho : ¬p ∣ b (n - 1) * b n := by
    have h := hf (n - 1) (by omega)
    rwa [fac, Nat.sub_add_cancel hn] at h
  have hc := Nat.coprime_mul_iff_left.mp (hp.coprime_iff_not_dvd.mpr ho).symm
  by_contra! hlt
  obtain ⟨i, hi, he⟩ := used_product fac sf small hu hp.one_lt hlt
    hp.prime.squarefree hc.2 hc.1
  exact hf i hi (he ▸ Nat.dvd_mul_left _ _)

lemma six_le {x : ℕ} (hs : Squarefree x) (hl : 1 < x) (hn : ¬x.Prime) : 6 ≤ x := by
  have h2 : x ≠ 2 := by rintro rfl; exact hn Nat.prime_two
  have h3 : x ≠ 3 := by rintro rfl; exact hn Nat.prime_three
  have h4 : x ≠ 4 := by
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two (by decide)
  have h5 : x ≠ 5 := by rintro rfl; exact hn (by decide)
  omega

lemma initial (b0 : b 0 = 1) (fac : ∀ n, a n = b n * b (n + 1))
    (ok : ∀ n, Squarefree (a n) ∧ 1 < a n ∧ ¬(a n).Prime ∧ (∀ i < n, a i ≠ a n))
    (small : ∀ n d, d < b (n + 1) → Squarefree (b n * d) → 1 < b n * d →
        ¬(b n * d).Prime → (b (n - 1)).Coprime d → ∃ j < n, a j = b n * d) :
    a 0 = 6 := by
  refine le_antisymm ?_ (six_le (ok 0).1 (ok 0).2.1 (ok 0).2.2.1)
  rw [fac, b0, one_mul]
  by_contra! h
  have hs : Squarefree (2 * 3 : ℕ) := Nat.squarefree_mul_iff.mpr
    ⟨by decide, Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩
  obtain ⟨i, hi, _⟩ := small 0 6 h (by rw [b0, one_mul]; exact hs)
    (by rw [b0]; decide) (by rw [b0]; decide) (by simp [b0])
  omega

/-- If a prime smaller than the next label is not among the initial primes,
it first entered the sequence as a label in its own right. -/
lemma first_prime (fac : ∀ n, a n = b n * b (n + 1)) (a0 : a 0 = 6)
    (sf : ∀ n, Squarefree (a n))
    (small : ∀ n d, d < b (n + 1) → Squarefree (b n * d) → 1 < b n * d →
        ¬(b n * d).Prime → (b (n - 1)).Coprime d → ∃ j < n, a j = b n * d)
    {n p : ℕ} (hn : 0 < n) (pos : ∀ i, 0 < i → i ≤ n → 1 < b i)
    (hp : p.Prime) (hg : 3 < p) (hlt : p < b (n + 1)) :
    ∃ i < n, 0 < i ∧ b (i + 1) = p ∧ ∀ k < i, ¬p ∣ a k := by
  classical
  have ex : ∃ i, p ∣ a i := by
    by_contra! h
    exact hlt.not_ge (fresh_bound fac sf small hn (pos n hn le_rfl) hp (fun i _ => h i))
  let i := Nat.find ex
  have hi : p ∣ a i := Nat.find_spec ex
  have hf : ∀ k < i, ¬p ∣ a k := fun _ hk => Nat.find_min ex hk
  have hi0 : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega, a0, show 6 = 2 * 3 by rfl] at hi
    rcases hp.dvd_mul.mp hi with h2 | h3
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
  have hin : i < n := by
    by_contra! h
    exact hlt.not_ge (fresh_bound fac sf small hn (pos n hn le_rfl) hp
      (fun k hk => hf k (hk.trans_le h)))
  have hnot : ¬ p ∣ b i := by
    intro hd
    apply hf (i - 1) (by omega)
    rw [fac, Nat.sub_add_cancel hi0]
    exact dvd_mul_of_dvd_right hd _
  rw [fac] at hi
  have hpos : 0 < b (i + 1) := Nat.pos_of_ne_zero
    (show Squarefree (b i * b (i + 1)) from fac i ▸ sf i).of_mul_right.ne_zero
  exact ⟨i, hin, hi0, le_antisymm (fresh_bound fac sf small hi0 (pos i hi0 hin.le) hp hf)
    (Nat.le_of_dvd hpos ((hp.dvd_mul.mp hi).resolve_left hnot)), hf⟩

lemma after_prime (fac : ∀ n, a n = b n * b (n + 1))
    (ok : ∀ n, Squarefree (a n) ∧ 1 < a n ∧ ¬(a n).Prime ∧ (∀ i < n, a i ≠ a n))
    {n : ℕ} (hp : (b n).Prime) : 1 < b (n + 1) := by
  have h := ok n
  rw [fac] at h
  have hn := h.1.of_mul_right.ne_zero
  have h1 : b (n + 1) ≠ 1 := by
    intro he
    exact h.2.2.1 (by rw [he, mul_one]; exact hp)
  omega

/-- At the first occurrence of a prime, an odd incoming label forces the
cheapest possible partner, 2. -/
lemma take_two (fac : ∀ n, a n = b n * b (n + 1))
    (ok : ∀ n, Squarefree (a n) ∧ 1 < a n ∧ ¬(a n).Prime ∧ (∀ i < n, a i ≠ a n))
    (small : ∀ n d, d < b (n + 1) → Squarefree (b n * d) → 1 < b n * d →
        ¬(b n * d).Prime → (b (n - 1)).Coprime d → ∃ j < n, a j = b n * d)
    {i : ℕ} (hp : (b (i + 1)).Prime) (hg : 3 < b (i + 1))
    (hf : ∀ k < i, ¬b (i + 1) ∣ a k) (ho : ¬2 ∣ b i) : b (i + 2) = 2 := by
  have ht := after_prime fac ok hp
  by_contra he
  have hgt : 2 < b (i + 1 + 1) := lt_of_le_of_ne ht (Ne.symm he)
  obtain ⟨k, hk, heq⟩ := used_product fac (fun m => (ok m).1) small hp.one_lt
    (by decide : 1 < 2) hgt Nat.prime_two.prime.squarefree
    (Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega)))
    (by rw [Nat.add_sub_cancel]; exact (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl | hki
  · apply hf k hl
    rw [heq]
    exact Nat.dvd_mul_right _ _
  · subst k
    rw [fac, mul_comm (b i)] at heq
    exact ho (by rw [Nat.eq_of_mul_eq_mul_left hp.pos heq])

/-- A prime arrival y at a label u covers all squarefree products u * x
with 1 < x < 2 * y and x at most the outgoing label. -/
lemma cover_from_visit (fac : ∀ n, a n = b n * b (n + 1))
    (sf : ∀ n, Squarefree (a n))
    (small : ∀ n d, d < b (n + 1) → Squarefree (b n * d) → 1 < b n * d →
        ¬(b n * d).Prime → (b (n - 1)).Coprime d → ∃ j < n, a j = b n * d)
    {i x : ℕ} (hi : 0 < i) (hu : 1 < b i) (hy : (b (i - 1)).Prime)
    (hx : 1 < x) (hs : Squarefree (b i * x)) (hin : x < 2 * b (i - 1))
    (hout : x ≤ b (i + 1)) : ∃ k ≤ i, a k = b i * x := by
  rcases hout.lt_or_eq with hlt | rfl
  · by_cases hd : b (i - 1) ∣ x
    · have he := Nat.eq_of_dvd_of_lt_two_mul hs.of_mul_right.ne_zero hd hin
      exact ⟨i - 1, by omega, by rw [fac, Nat.sub_add_cancel hi, he, mul_comm]⟩
    obtain ⟨k, hk, he⟩ := used_product fac sf small hu hx hlt hs.of_mul_right
      (Nat.coprime_of_squarefree_mul hs) (hy.coprime_iff_not_dvd.mpr hd)
    exact ⟨k, hk.le, he⟩
  · exact ⟨i, le_rfl, fac i⟩

/-- Except for twice a prime, a squarefree composite has at least two distinct
odd prime factors. The smaller of these gives a short list of labels to inspect. -/
lemma odd_factor {m : ℕ} (hs : Squarefree m) (hm : 1 < m) (hn : ¬m.Prime)
    (hex : ∀ t : ℕ, t.Prime → m ≠ 2 * t) :
    ∃ q x : ℕ, q.Prime ∧ 2 < q ∧ q + 2 ≤ x ∧ m = q * x := by
  have hodd : ∃ d : ℕ, d ∣ m ∧ 1 < d ∧ ¬d.Prime ∧ ¬2 ∣ d := by
    by_cases h2 : 2 ∣ m
    · obtain ⟨d,hd⟩ := h2
      have hsf : Squarefree (2 * d) := hd ▸ hs
      have hne : d ≠ 1 := by
        intro he
        exact hn (by rw [hd, he, mul_one]; exact Nat.prime_two)
      have hd0 := hsf.of_mul_right.ne_zero
      refine ⟨d, hd ▸ Nat.dvd_mul_left _ _, by omega, fun hp => hex d hp hd, ?_⟩
      exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hsf)
    exact ⟨m, dvd_refl _, hm, hn, h2⟩
  obtain ⟨d, hd, hgd, hnd, h2d⟩ := hodd
  let q := d.minFac
  have hq : q.Prime := Nat.minFac_prime hgd.ne'
  have hqd : q ∣ d := Nat.minFac_dvd _
  have hq2 : ¬2 ∣ q := fun hb => h2d (hb.trans hqd)
  have hqg : 2 < q := by have := hq.two_le; omega
  obtain ⟨e, he⟩ := hqd
  have he2 : ¬2 ∣ e := fun hb => h2d (he ▸ dvd_mul_of_dvd_right hb _)
  have hes : Squarefree (q * e) := he ▸ hs.squarefree_of_dvd hd
  have he0 := hes.of_mul_right.ne_zero
  have he1 : e ≠ 1 := by
    intro h
    exact hnd (by rw [he, h, mul_one]; exact hq)
  have hqe : q ≤ e := Nat.minFac_le_of_dvd (by omega) (he ▸ Nat.dvd_mul_left _ _)
  have hne : q ≠ e := by
    intro h
    exact hq.ne_one ((Nat.coprime_of_squarefree_mul hes).eq_one_of_dvd (dvd_of_eq h))
  have hstep : q + 2 ≤ e := by omega
  obtain ⟨t, ht⟩ := hd
  have ht0 : t ≠ 0 := by intro h; rw [ht, h, mul_zero] at hm; omega
  exact ⟨q, e * t, hq, hqg, hstep.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ht0)),
    by rw [ht, he, mul_assoc]⟩

/-- Apply the visit bounds to the least odd prime factor of m. -/
lemma covered_except_twice_prime (fac : ∀ n, a n = b n * b (n + 1)) (sf : ∀ n, Squarefree (a n))
    (small : ∀ n d, d < b (n + 1) → Squarefree (b n * d) → 1 < b n * d →
        ¬(b n * d).Prime → (b (n - 1)).Coprime d → ∃ j < n, a j = b n * d)
    {p j : ℕ} (visits : ∀ q : ℕ, q.Prime → 2 < q → q * (q + 2) < 2 * p →
      ∃ i, 0 < i ∧ i ≤ j ∧ b i = q ∧ (b (i - 1)).Prime ∧
        p ≤ q * b (i - 1) ∧ 2 * p ≤ q * (b (i + 1) + 1))
    {m : ℕ} (hs : Squarefree m) (hm : 1 < m) (hn : ¬m.Prime)
    (hex : ∀ t : ℕ, t.Prime → m ≠ 2 * t) (hbound : m < 2 * p) :
    ∃ k ≤ j, a k = m := by
  obtain ⟨q, x, hq, hg, hx, rfl⟩ := odd_factor hs hm hn hex
  obtain ⟨i, hi, hij, he, hy, hyq, hzq⟩ :=
    visits q hq hg ((Nat.mul_le_mul_left _ hx).trans_lt hbound)
  have hin : x < 2 * b (i - 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    rw [mul_left_comm]
    omega
  have hout : x ≤ b (i + 1) :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hbound.trans_le hzq))
  rw [← he] at hs ⊢
  obtain ⟨k, hk, heq⟩ := cover_from_visit fac sf small hi
    (by omega) hy (by omega : 1 < x) hs hin hout
  exact ⟨k, hk.trans hij, heq⟩

/-- Induct over the introductions of primes. When the next prime is reached,
every older odd prime q has already met 2 or is about to meet it in the
two steps through 2. The preceding coverage result rules out a smaller
composite partner on that departure from 2. -/
lemma covered_twice_prime (fac : ∀ n, a n = b n * b (n + 1)) (a0 : a 0 = 6)
    (ok : ∀ n, Squarefree (a n) ∧ 1 < a n ∧ ¬(a n).Prime ∧ (∀ i < n, a i ≠ a n))
    (small : ∀ n d, d < b (n + 1) → Squarefree (b n * d) → 1 < b n * d →
        ¬(b n * d).Prime → (b (n - 1)).Coprime d → ∃ j < n, a j = b n * d)
    {N : ℕ} (pos : ∀ i, 0 < i → i ≤ N → 1 < b i)
    (parity : ∀ i j q p : ℕ, 0 < i → i < j → j ≤ N →
        q.Prime → 3 < q → b (i + 1) = q → (∀ t < i, ¬q ∣ a t) →
        p.Prime → q < p → b (j + 1) = p → (∀ t < j, ¬p ∣ a t) →
        (∀ r : ℕ, q < r → r < p → ¬r.Prime) → 2 ∣ b i → ¬2 ∣ b j)
    (rest : ∀ j p : ℕ, 0 < j → j ≤ N → p.Prime → 3 < p → b (j + 1) = p →
        (∀ t < j, ¬p ∣ a t) →
        ∀ m : ℕ, Squarefree m → 1 < m → ¬m.Prime →
          (∀ t : ℕ, t.Prime → m ≠ 2 * t) → m < 2 * p → ∃ k ≤ j, a k = m) :
    ∀ j p : ℕ, 0 < j → j ≤ N → p.Prime → 3 < p → b (j + 1) = p →
      (∀ t < j, ¬p ∣ a t) →
      ∀ q : ℕ, q.Prime → 2 < q → q < p →
        (∃ k ≤ j + 1, a k = 2 * q) ∨ (b (j + 2) = 2 ∧ a (j + 2) = 2 * q) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro p hj hjN hp hp3 hjp hfp q hq hq2 hqp
    by_cases h3 : q = 3
    · exact Or.inl ⟨0, by omega, by rw [a0, h3]⟩
    have hq3 : 3 < q := by omega
    have earlier (r : ℕ) (hr : r.Prime) (hr3 : 3 < r) (hrp : r < p) :
        ∃ i < j, 0 < i ∧ b (i + 1) = r ∧ ∀ k < i, ¬r ∣ a k :=
      first_prime fac a0 (fun m => (ok m).1) small hj
        (fun k hk hl => pos k hk (hl.trans hjN)) hr hr3 (by omega)
    by_cases hmid : ∃ r : ℕ, q < r ∧ r < p ∧ r.Prime
    · obtain ⟨r, hqr, hrp, hr⟩ := hmid
      obtain ⟨i, hij, hi, hir, hfr⟩ := earlier r hr (by omega) hrp
      left
      rcases ih i hij r hi (by omega) hr (by omega) hir hfr q hq hq2 hqr with
        ⟨k, hk, he⟩ | ⟨_, he⟩
      · exact ⟨k, by omega, he⟩
      · exact ⟨i + 2, by omega, he⟩
    obtain ⟨i, hij, hi, hiq, hfq⟩ := earlier q hq hq3 hqp
    by_cases hb : 2 ∣ b i
    · have ho : ¬2 ∣ b j := parity i j q p hi hij hjN hq hq3 hiq hfq hp hqp hjp hfp
        (fun r hl hu hr => hmid ⟨r, hl, hu, hr⟩) hb
      have ht := take_two fac ok small (i := j) (by rwa [hjp]) (by omega)
        (by rwa [hjp]) ho
      by_cases hseen : ∃ k ≤ j + 1, a k = 2 * q
      · exact Or.inl hseen
      right
      refine ⟨ht, ?_⟩
      have hle : b (j + 2 + 1) ≤ q := by
        by_contra! hlt
        obtain ⟨k, hk, he⟩ := used_product fac (fun m => (ok m).1) small
          (n := j + 2) (by omega) hq.one_lt hlt hq.prime.squarefree
          (by rw [ht]; exact (hq.odd_of_ne_two (by omega)).coprime_two_left)
          (by
            rw [show j + 2 - 1 = j + 1 by omega, hjp]
            exact hp.coprime_iff_not_dvd.mpr fun hd => hqp.not_ge (Nat.le_of_dvd hq.pos hd))
        rw [ht] at he
        exact hseen ⟨k, by omega, he⟩
      have hterm : a (j + 2) = 2 * b (j + 2 + 1) := by rw [fac, ht]
      rcases hle.lt_or_eq with hlt | he
      · exfalso
        have hd := after_prime fac ok (n := j + 2) (by rw [ht]; exact Nat.prime_two)
        have hs := (ok (j + 2)).1
        rw [hterm] at hs
        have ho2 := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hs)
        have hg : 2 < b (j + 2 + 1) := by omega
        by_cases hdpr : (b (j + 2 + 1)).Prime
        · rcases ih i hij q hi (by omega) hq hq3 hiq hfq _ hdpr hg hlt with
            ⟨k, hk, he⟩ | ⟨_, he⟩
          · exact (ok (j + 2)).2.2.2 k (by omega) (he.trans hterm.symm)
          · exact (ok (j + 2)).2.2.2 (i + 2) (by omega) (he.trans hterm.symm)
        · obtain ⟨k, hk, he⟩ := rest j p hj hjN hp hp3 hjp hfp _ hs
            (by omega) (Nat.not_prime_mul (by decide) hd.ne')
            (fun t ht' he => hdpr ((Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he).symm ▸ ht'))
            (by omega)
          exact (ok (j + 2)).2.2.2 k (by omega) (he.trans hterm.symm)
      · rw [hterm, he]
    · have ht := take_two fac ok small (i := i) (by rwa [hiq]) (by omega)
        (by rwa [hiq]) hb
      exact Or.inl ⟨i + 1, by omega, by rw [fac, hiq, show b (i + 1 + 1) = 2 from ht, mul_comm]⟩

/-- A first failure would have to come strictly after the introduction of
a prime between half the missing label and the label itself. -/
lemma near_prime {m : ℕ} (hm : 6 < m) (hn : ¬m.Prime) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p < m ∧ m < 2 * p := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (m/2) (by omega)
  have he : p ≠ m := by intro h; exact hn (h ▸ hp)
  exact ⟨p, hp, by omega, by omega, by omega⟩

/-- A prime p strictly between m / 2 and m has already appeared before
the label m. A possible delay of two steps for twice a prime is harmless,
since the intervening label would be 2 and could not be m. -/
lemma before_gap (fac : ∀ n, a n = b n * b (n + 1)) (a0 : a 0 = 6)
    (ok : ∀ n, Squarefree (a n) ∧ 1 < a n ∧ ¬(a n).Prime ∧ (∀ i < n, a i ≠ a n))
    (small : ∀ n d, d < b (n + 1) → Squarefree (b n * d) → 1 < b n * d →
        ¬(b n * d).Prime → (b (n - 1)).Coprime d → ∃ j < n, a j = b n * d)
    {N : ℕ} (hN : 0 < N) (pos : ∀ i, 0 < i → i ≤ N → 1 < b i)
    (parity : ∀ i j q p : ℕ, 0 < i → i < j → j ≤ N →
        q.Prime → 3 < q → b (i + 1) = q → (∀ t < i, ¬q ∣ a t) →
        p.Prime → q < p → b (j + 1) = p → (∀ t < j, ¬p ∣ a t) →
        (∀ r : ℕ, q < r → r < p → ¬r.Prime) → 2 ∣ b i → ¬2 ∣ b j)
    (visits : ∀ j p : ℕ, 0 < j → j ≤ N → p.Prime → 3 < p → b (j + 1) = p →
        (∀ t < j, ¬p ∣ a t) →
        ∀ q : ℕ, q.Prime → 2 < q → q * (q + 2) < 2 * p →
          ∃ i, 0 < i ∧ i ≤ j ∧ b i = q ∧ (b (i - 1)).Prime ∧
            p ≤ q * b (i - 1) ∧ 2 * p ≤ q * (b (i + 1) + 1))
    (hm : 1 < b (N + 1)) (hn : ¬(b (N + 1)).Prime) : ∃ k ≤ N, a k = b (N + 1) := by
  have sf (i : ℕ) := (ok i).1
  have hs : Squarefree (b (N + 1)) :=
    (show Squarefree (b N * b (N + 1)) from fac N ▸ sf N).of_mul_right
  rcases (six_le hs hm hn).eq_or_lt with he | hg
  · exact ⟨0, by omega, a0.trans he⟩
  obtain ⟨p, hp, hp3, hlt, hu⟩ := near_prime hg hn
  obtain ⟨j, hjN, hj, hjp, hfp⟩ := first_prime fac a0 sf small hN pos hp hp3 hlt
  have rest := fun j p h1 h2 h3 h4 h5 h6 m =>
    @covered_except_twice_prime a b fac sf small p j (visits j p h1 h2 h3 h4 h5 h6) m
  by_cases h2 : ∃ q : ℕ, q.Prime ∧ b (N + 1) = 2 * q
  · obtain ⟨q, hq, he⟩ := h2
    have hq2 : 2 < q := by omega
    rcases covered_twice_prime fac a0 ok small pos parity (fun j p h1 h2 h3 h4 h5 h6 m =>
        rest j p h1 h2 h3 h4 h5 h6 m) j p hj hjN.le hp hp3 hjp hfp q hq hq2 (by omega) with
      ⟨k, hk, heq⟩ | ⟨ht, heq⟩
    · exact ⟨k, by omega, heq.trans he.symm⟩
    · have hne : j + 1 ≠ N := by
        intro hh
        have : b (j + 2) = b (N + 1) := by rw [← hh]
        omega
      exact ⟨j + 2, by omega, heq.trans he.symm⟩
  · obtain ⟨k, hk, he⟩ := rest j p hj hjN.le hp hp3 hjp hfp _ hs hm hn
      (fun t ht e => h2 ⟨t, ht, e⟩) hu
    exact ⟨k, hk.trans hjN.le, he⟩

/-- All labels through a first possible failure are greater than one, apart
from the initial label. A return to 1 would repeat an earlier term. -/
lemma no_return (b0 : b 0 = 1) (fac : ∀ n, a n = b n * b (n + 1))
    (ok : ∀ n, Squarefree (a n) ∧ 1 < a n ∧ ¬(a n).Prime ∧ (∀ i < n, a i ≠ a n))
    {N : ℕ} (past : ∀ k < N, 1 < b (k + 1) → ¬(b (k + 1)).Prime →
      ∃ t ≤ k, a t = b (k + 1)) :
    ∀ i, 0 < i → i ≤ N → 1 < b i := by
  rintro (_ | i) hi hiN
  · omega
  have hs : Squarefree (b i * b (i + 1)) := fac i ▸ (ok i).1
  have hp := hs.of_mul_right.ne_zero
  by_contra! h
  have he : a i = b i := by rw [fac, show b (i + 1) = 1 by omega, mul_one]
  have ha := (ok i).2.1
  have hn := (ok i).2.2.1
  rw [he] at ha hn
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨t, ht, heq⟩ := past i (by omega) ha hn
    exact (ok (i + 1)).2.2.2 t (by omega) (heq.trans he.symm)

theorem main : H1 → H2 → OMA.R_oeis_a397340_R1.H2 := by
  intro h₁ h₂ a h
  obtain ⟨b, b0, hb, fac, ok, apart, small⟩ := walk_of_minima a h
  have a0 := initial b0 fac ok small
  have b1 : b 1 = 6 := by simpa [fac 0, b0] using a0
  suffices hwalk : ∀ n, 1 < b (n + 1) → ¬(b (n + 1)).Prime → ∃ i ≤ n, a i = b (n + 1) by
    intro n
    specialize hwalk n
    rw [hb] at hwalk
    exact hwalk
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hg hn
    by_cases hz : n = 0
    · subst n
      exact ⟨0, le_rfl, a0.trans b1.symm⟩
    have pos := no_return b0 fac ok ih
    have walk (j : ℕ) (hj : j < n) : ∀ i, 0 < i → i ≤ j →
        1 < b (i + 1) ∧ Squarefree (b i * b (i + 1)) ∧ (b (i - 1)).Coprime (b (i + 1)) ∧
        (∀ k < i, b k * b (k + 1) ≠ b i * b (i + 1)) ∧
        ∀ d, 1 < d → d < b (i + 1) → Squarefree (b i * d) → (b (i - 1)).Coprime d →
          ∃ k < i, b k * b (k + 1) = b i * d := by
      intro i hi hij
      refine ⟨pos _ (by omega) (by omega), fac i ▸ (ok i).1, apart i, ?_, ?_⟩
      · intro k hk
        rw [← fac k, ← fac i]
        exact (ok i).2.2.2 k hk
      · intro d hd hl hs hc
        have hu := pos i hi (by omega)
        obtain ⟨k, hk, he⟩ := small i d hl hs
          (Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, Or.inl hu⟩)
          (Nat.not_prime_mul hu.ne' hd.ne') hc
        exact ⟨k, hk, (fac k).symm.trans he⟩
    have prior {j p : ℕ} (hjn : j ≤ n) (hp : p.Prime) (hjp : b (j + 1) = p) : j < n := by
      refine lt_of_le_of_ne hjn ?_
      rintro rfl
      exact hn (hjp.symm ▸ hp)
    apply before_gap fac a0 ok small (Nat.pos_of_ne_zero hz) pos _ _ hg hn
    · intro i j q p hi hij hjn hq hq3 hiq hfq hp hqp hjp hfp hnxt heven
      exact h₁ b j b0 b1 (walk j (prior hjn hp hjp)) i q p hi hij hq3 hqp
        ⟨hq, hiq, fun t ht => by simpa only [fac] using hfq t ht⟩
        ⟨hp, hjp, fun t ht => by simpa only [fac] using hfp t ht⟩ hnxt heven
    · intro j p hj hjn hp hp3 hjp hfp
      exact h₂ b j b0 b1 (walk j (prior hjn hp hjp)) p hj hp3
        ⟨hp, hjp, fun t ht => by simpa only [fac] using hfp t ht⟩

end OMA.R_oeis_a397340_R1_H2_R1
