import OMAStatements.S_oeis_a065204

/-
The EKG foundation in this file is adapted from Tomer Haver, "Explicit rates
for the EKG sequence", source archive v2, DOI 10.5281/zenodo.23129632,
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
The kernel certificates and Lean compatibility edits to that foundation
come from Peter Graham, "The second-order asymptotic of the EKG sequence",
version 3, DOI 10.5281/zenodo.23493113. The original EKG arguments credit
Lagarias, Rains, Sloane, Hofman, and Pilipczuk. This adaptation combines the
required modules into a single file for the OMA checker.
-/

section

-- Adapted source: EKG.Basic.

/-! Zero-based EKG: a(0)=1, a(1)=2. All prime factors, including 2,
are eligible. This is a new specification, not the odd-prime A373698 rule. -/
namespace EKG

def SharedPrime (x y : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ q ∣ y

theorem sharedPrime_iff_gcd {x y : ℕ} (hx : 0 < x) :
    SharedPrime x y ↔ 1 < Nat.gcd x y := by
  unfold SharedPrime
  rw [← Nat.Prime.not_coprime_iff_dvd]
  change ¬ (Nat.gcd x y = 1) ↔ 1 < Nat.gcd x y
  have hpos := Nat.gcd_pos_of_pos_left y hx
  omega

def UsedBefore (a : ℕ → ℕ) (n m : ℕ) : Prop := ∃ i < n, a i = m

structure GreedySeq where
  a : ℕ → ℕ
  seed_zero : a 0 = 1
  seed_one : a 1 = 2
  positive : ∀ n, 0 < a n
  injective : Function.Injective a
  eligible : ∀ n, 2 ≤ n → SharedPrime (a (n-1)) (a n)
  minimal : ∀ n, 2 ≤ n → ∀ m, 0 < m →
    ¬ UsedBefore a n m → SharedPrime (a (n-1)) m → a n ≤ m

def NextCandidate {n : ℕ} (f : Fin n → ℕ) (b m : ℕ) : Prop :=
  0 < m ∧ (∀ i, f i ≠ m) ∧ SharedPrime b m

noncomputable def chooseNext {n : ℕ} (f : Fin n → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, NextCandidate f b m then Nat.find h else 2

theorem nextCandidate_exists {n b : ℕ} (f : Fin n → ℕ)
    (hb : ∃ r, r.Prime ∧ r ∣ b) : ∃ m, NextCandidate f b m := by
  classical
  obtain ⟨r, hr, hrb⟩ := hb
  let M := Finset.univ.sup f
  have hbound : ∀ i, f i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
  have hrpos := hr.pos
  refine ⟨r*(M+1), Nat.mul_pos hrpos (by omega), ?_, ?_⟩
  · intro i he
    have := hbound i
    nlinarith
  · exact ⟨r, hr, hrb, Nat.dvd_mul_right r (M+1)⟩

theorem chooseNext_spec {n b : ℕ} (f : Fin n → ℕ)
    (hb : ∃ r, r.Prime ∧ r ∣ b) : NextCandidate f b (chooseNext f b) := by
  classical
  unfold chooseNext
  have hex := nextCandidate_exists f hb
  simp only [dif_pos hex]
  exact Nat.find_spec hex

theorem chooseNext_le {n b m : ℕ} (f : Fin n → ℕ)
    (hm : NextCandidate f b m) : chooseNext f b ≤ m := by
  classical
  unfold chooseNext
  have hex : ∃ k, NextCandidate f b k := ⟨m, hm⟩
  simp only [dif_pos hex]
  exact Nat.find_min' hex hm

end EKG

end

section

-- Adapted source: EKG.Canonical.

namespace EKG

noncomputable def actualA (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 2 else
  chooseNext (fun i : Fin n => actualA i.val) (actualA (n-1))
termination_by n
decreasing_by all_goals omega

@[simp] theorem actualA_zero : actualA 0 = 1 := by rw [actualA]; simp
@[simp] theorem actualA_one : actualA 1 = 2 := by rw [actualA]; simp

theorem actualA_step (n : ℕ) (hn : 2 ≤ n) :
    actualA n = chooseNext (fun i : Fin n => actualA i.val) (actualA (n-1)) := by
  rw [actualA]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [h0, h1]

theorem actualA_properties (n : ℕ) :
    0 < actualA n ∧ (1 ≤ n → ∃ r, r.Prime ∧ r ∣ actualA n) ∧
    ∀ i < n, actualA i ≠ actualA n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hprev := ih (n-1) (by omega)
      have hspec := chooseNext_spec (fun i : Fin n => actualA i.val)
        (hprev.2.1 (by omega))
      rw [← actualA_step n hn] at hspec
      refine ⟨hspec.1, ?_, ?_⟩
      · intro _
        obtain ⟨r, hr, _, hrc⟩ := hspec.2.2
        exact ⟨r, hr, hrc⟩
      · intro i hi
        exact hspec.2.1 ⟨i, hi⟩
    · have hc : n = 0 ∨ n = 1 := by omega
      rcases hc with hc | hc
      · subst n
        refine ⟨by simp, ?_, ?_⟩ <;> intros <;> omega
      · subst n
        refine ⟨by simp, ?_, ?_⟩
        · intro _
          exact ⟨2, Nat.prime_two, by simp⟩
        · intro i hi
          have : i = 0 := by omega
          subst i
          simp

theorem actualA_injective : Function.Injective actualA := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hc | hc
  · exact (actualA_properties j).2.2 i hc hij
  · exact (actualA_properties i).2.2 j hc hij.symm

theorem actualA_eligible (n : ℕ) (hn : 2 ≤ n) :
    SharedPrime (actualA (n-1)) (actualA n) := by
  have hspec := chooseNext_spec (fun i : Fin n => actualA i.val)
    ((actualA_properties (n-1)).2.1 (by omega))
  rw [← actualA_step n hn] at hspec
  exact hspec.2.2

theorem actualA_minimal (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : 0 < m)
    (hfree : ¬ UsedBefore actualA n m)
    (helig : SharedPrime (actualA (n-1)) m) : actualA n ≤ m := by
  rw [actualA_step n hn]
  apply chooseNext_le
  refine ⟨hm, ?_, helig⟩
  intro i he
  exact hfree ⟨i.val, i.isLt, he⟩

noncomputable def canonical : GreedySeq where
  a := actualA
  seed_zero := actualA_zero
  seed_one := actualA_one
  positive := fun n => (actualA_properties n).1
  injective := actualA_injective
  eligible := actualA_eligible
  minimal := actualA_minimal

theorem actualA_gcd_rule (n : ℕ) (hn : 2 ≤ n) :
    1 < Nat.gcd (actualA (n-1)) (actualA n) :=
  (sharedPrime_iff_gcd (actualA_properties (n-1)).1).mp (actualA_eligible n hn)

theorem actualA_gcd_minimal (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : 0 < m)
    (hfree : ¬ UsedBefore actualA n m)
    (helig : 1 < Nat.gcd (actualA (n-1)) m) : actualA n ≤ m :=
  actualA_minimal n hn m hm hfree
    ((sharedPrime_iff_gcd (actualA_properties (n-1)).1).mpr helig)

theorem GreedySeq.unique (s t : GreedySeq) : s.a = t.a := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hprev : s.a (n-1) = t.a (n-1) := ih (n-1) (by omega)
      have hsfree : ¬ UsedBefore s.a n (t.a n) := by
        rintro ⟨i, hi, hei⟩
        rw [ih i hi] at hei
        have := t.injective hei
        omega
      have htfree : ¬ UsedBefore t.a n (s.a n) := by
        rintro ⟨i, hi, hei⟩
        rw [← ih i hi] at hei
        have := s.injective hei
        omega
      have hst : SharedPrime (s.a (n-1)) (t.a n) := by
        rw [hprev]
        exact t.eligible n hn
      have hts : SharedPrime (t.a (n-1)) (s.a n) := by
        rw [← hprev]
        exact s.eligible n hn
      exact le_antisymm
        (s.minimal n hn (t.a n) (t.positive n) hsfree hst)
        (t.minimal n hn (s.a n) (s.positive n) htfree hts)
    · have hc : n = 0 ∨ n = 1 := by omega
      rcases hc with hc | hc <;> subst n
      · simp only [s.seed_zero, t.seed_zero]
      · simp only [s.seed_one, t.seed_one]

end EKG

end

section

-- Adapted source: EKG.Crossings.

namespace EKG

def above (a : ℕ → ℕ) (X n : ℕ) : ℕ := if X ≤ a n then 1 else 0

def upCount (a : ℕ → ℕ) (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => upCount a X n + if a n < X ∧ X ≤ a (n + 1) then 1 else 0

def downCount (a : ℕ → ℕ) (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => downCount a X n + if X ≤ a n ∧ a (n + 1) < X then 1 else 0

theorem crossing_balance (a : ℕ → ℕ) (X n : ℕ) :
    upCount a X n + above a X 0 = downCount a X n + above a X n := by
  induction n with
  | zero => simp [upCount, downCount]
  | succ n ih =>
    simp only [upCount, downCount]
    by_cases h : X ≤ a n <;> by_cases h' : X ≤ a (n + 1)
    all_goals simp [above, h, h', Nat.not_lt_of_ge, Nat.lt_of_not_ge] at *
    all_goals omega

theorem downCount_le_upCount (a : ℕ → ℕ) (X n : ℕ) (hstart : a 0 < X) :
    downCount a X n ≤ upCount a X n := by
  have h := crossing_balance a X n
  have hzero : above a X 0 = 0 := by simp [above, Nat.not_le_of_lt hstart]
  rw [hzero] at h
  omega

/-- Direct consequence of the actual greedy rule; no crossing assumption. -/
theorem smaller_multiple_used (s : GreedySeq) {n q m : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hqb : q ∣ s.a (n-1))
    (hm : 0 < m) (hqm : q ∣ m) (hlt : m < s.a n) : UsedBefore s.a n m := by
  by_contra hfree
  have := s.minimal n hn m hm hfree ⟨q, hq, hqb, hqm⟩
  omega

end EKG

end

section

-- Adapted source: EKG.Frontier.

namespace EKG

theorem unused_even_exists (s : GreedySeq) (t : ℕ) :
    ∃ m, 0 < m ∧ 2 ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  refine ⟨2*(M+1), by omega, Nat.dvd_mul_right 2 (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  omega

/-- Least unused positive even after the zero-based entries `0, …, t`. -/
noncomputable def frontier (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (unused_even_exists s t)

theorem frontier_spec (s : GreedySeq) (t : ℕ) :
    0 < frontier s t ∧ 2 ∣ frontier s t ∧
      ¬ UsedBefore s.a (t+1) (frontier s t) := by
  classical
  exact Nat.find_spec (unused_even_exists s t)

theorem frontier_le (s : GreedySeq) (t m : ℕ) (hm : 0 < m)
    (heven : 2 ∣ m) (hfree : ¬ UsedBefore s.a (t+1) m) :
    frontier s t ≤ m := by
  classical
  exact Nat.find_min' (unused_even_exists s t) ⟨hm, heven, hfree⟩

theorem frontier_monotone (s : GreedySeq) : Monotone (frontier s) := by
  classical
  intro t u htu
  change Nat.find (unused_even_exists s t) ≤ frontier s u
  apply Nat.find_min'
  have hu := frontier_spec s u
  refine ⟨hu.1, hu.2.1, ?_⟩
  rintro ⟨i, hi, he⟩
  exact hu.2.2 ⟨i, by omega, he⟩

theorem frontier_prime_count_monotone (s : GreedySeq) :
    Monotone (fun t => Nat.primeCounting (Nat.sqrt (frontier s t))) := by
  intro t u htu
  exact Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (frontier_monotone s htu))

noncomputable def earlyEvenCount (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact (((Finset.range (t+1)).image s.a).filter
    (fun w => 2 ∣ w ∧ frontier s t < w)).card

theorem smaller_even_used (s : GreedySeq) {t m : ℕ}
    (hm : 0 < m) (heven : 2 ∣ m) (hlt : m < frontier s t) :
    UsedBefore s.a (t+1) m := by
  classical
  by_contra hfree
  have := frontier_le s t m hm heven hfree
  omega

theorem frontier_ne_used (s : GreedySeq) {i t : ℕ} (hi : i ≤ t) :
    s.a i ≠ frontier s t := by
  intro he
  exact (frontier_spec s t).2.2 ⟨i, by omega, he⟩

theorem frontier_ge_four (s : GreedySeq) {t : ℕ} (ht : 1 ≤ t) :
    4 ≤ frontier s t := by
  have hp := frontier_spec s t
  have hne : frontier s t ≠ 2 := by
    intro he
    exact hp.2.2 ⟨1, by omega, s.seed_one.trans he.symm⟩
  obtain ⟨k, hk⟩ := hp.2.1
  omega

/-- An even predecessor makes the current least unused even eligible. -/
theorem next_after_even_le_frontier (s : GreedySeq) {i : ℕ}
    (heven : 2 ∣ s.a i) : s.a (i+1) ≤ frontier s i := by
  have hi : 1 ≤ i := by
    by_contra h
    have hz : i = 0 := by omega
    rw [hz, s.seed_zero] at heven
    norm_num at heven
  have hp := frontier_spec s i
  apply s.minimal (i+1) (by omega) (frontier s i) hp.1 hp.2.2
  simpa using (show SharedPrime (s.a i) (frontier s i) from
    ⟨2, Nat.prime_two, heven, hp.2.1⟩)

/-- At a later observation time, the frontier is still absent, making the
successor bound strict whenever the successor has already been observed. -/
theorem next_after_even_lt_final_frontier (s : GreedySeq) {i t : ℕ}
    (hit : i < t) (heven : 2 ∣ s.a i) : s.a (i+1) < frontier s t := by
  have hle := (next_after_even_le_frontier s heven).trans
    (frontier_monotone s (by omega : i ≤ t))
  exact lt_of_le_of_ne hle (frontier_ne_used s (by omega))

/-- Every early even except possibly the last entry supplies an actual
strict downward crossing of the final frontier. -/
theorem early_even_forces_down (s : GreedySeq) {i t : ℕ}
    (hit : i < t) (heven : 2 ∣ s.a i) (hearly : frontier s t < s.a i) :
    frontier s t ≤ s.a i ∧ s.a (i+1) < frontier s t :=
  ⟨hearly.le, next_after_even_lt_final_frontier s hit heven⟩

theorem unused_multiple_exists (s : GreedySeq) (q : ℕ) (hq : 0 < q) (t : ℕ) :
    ∃ m, 0 < m ∧ q ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  have hqone : 1 ≤ q := hq
  refine ⟨q*(M+1), Nat.mul_pos hq (by omega), Nat.dvd_mul_right q (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  have hmul : M+1 ≤ q*(M+1) := by nlinarith
  omega

/-- Least unused positive `q`-multiple after entries `0, …, t`. -/
noncomputable def multipleFrontier (s : GreedySeq) (q : ℕ) (hqpos : 0 < q)
    (t : ℕ) : ℕ := by
  classical
  exact Nat.find (unused_multiple_exists s q hqpos t)

theorem multipleFrontier_spec (s : GreedySeq) (q : ℕ) (hqpos : 0 < q) (t : ℕ) :
    0 < multipleFrontier s q hqpos t ∧ q ∣ multipleFrontier s q hqpos t ∧
      ¬ UsedBefore s.a (t+1) (multipleFrontier s q hqpos t) := by
  classical
  exact Nat.find_spec (unused_multiple_exists s q hqpos t)

theorem multipleFrontier_le (s : GreedySeq) (q : ℕ) (hqpos : 0 < q)
    (t m : ℕ) (hm : 0 < m) (hqm : q ∣ m)
    (hfree : ¬ UsedBefore s.a (t+1) m) : multipleFrontier s q hqpos t ≤ m := by
  classical
  exact Nat.find_min' (unused_multiple_exists s q hqpos t) ⟨hm, hqm, hfree⟩

theorem smaller_multiple_used_before_frontier (s : GreedySeq) (q : ℕ)
    (hqpos : 0 < q) {t m : ℕ} (hm : 0 < m) (hqm : q ∣ m)
    (hlt : m < multipleFrontier s q hqpos t) : UsedBefore s.a (t+1) m := by
  classical
  by_contra hfree
  have := multipleFrontier_le s q hqpos t m hm hqm hfree
  omega

theorem multipleFrontier_monotone (s : GreedySeq) (q : ℕ) (hqpos : 0 < q) :
    Monotone (multipleFrontier s q hqpos) := by
  intro t u htu
  have hu := multipleFrontier_spec s q hqpos u
  apply multipleFrontier_le s q hqpos t _ hu.1 hu.2.1
  rintro ⟨i, hi, he⟩
  exact hu.2.2 ⟨i, by omega, he⟩

/-- The least unused multiple is eligible whenever its prime divides the
current term; this follows directly from the canonical greedy specification. -/
theorem next_le_multipleFrontier (s : GreedySeq) {q i : ℕ} (hq : q.Prime)
    (hqi : q ∣ s.a i) : s.a (i+1) ≤ multipleFrontier s q hq.pos i := by
  have hi : 1 ≤ i := by
    by_contra h
    have hz : i = 0 := by omega
    rw [hz, s.seed_zero] at hqi
    have hqone : q = 1 := Nat.dvd_one.mp hqi
    have := hq.two_le
    omega
  have hp := multipleFrontier_spec s q hq.pos i
  apply s.minimal (i+1) (by omega) _ hp.1 hp.2.2
  simpa using (show SharedPrime (s.a i) (multipleFrontier s q hq.pos i) from
    ⟨q, hq, hqi, hp.2.1⟩)

theorem next_lt_final_multipleFrontier (s : GreedySeq) {q i t : ℕ}
    (hq : q.Prime) (hqi : q ∣ s.a i) (hit : i < t) :
    s.a (i+1) < multipleFrontier s q hq.pos t := by
  have hle := (next_le_multipleFrontier s hq hqi).trans
    (multipleFrontier_monotone s q hq.pos (by omega : i ≤ t))
  apply lt_of_le_of_ne hle
  intro he
  exact (multipleFrontier_spec s q hq.pos t).2.2 ⟨i+1, by omega, he⟩

/-- Specialization used for the prime-tick self-pairing argument. -/
noncomputable def multiple3Frontier (s : GreedySeq) (t : ℕ) : ℕ :=
  multipleFrontier s 3 (by omega) t

theorem multiple3Frontier_spec (s : GreedySeq) (t : ℕ) :
    0 < multiple3Frontier s t ∧ 3 ∣ multiple3Frontier s t ∧
      ¬ UsedBefore s.a (t+1) (multiple3Frontier s t) := by
  exact multipleFrontier_spec s 3 (by omega) t

theorem smaller_multiple3_used (s : GreedySeq) {t m : ℕ}
    (hm : 0 < m) (hthree : 3 ∣ m) (hlt : m < multiple3Frontier s t) :
    UsedBefore s.a (t+1) m := by
  exact smaller_multiple_used_before_frontier s 3 (by omega) hm hthree hlt

theorem multiple3Frontier_monotone (s : GreedySeq) : Monotone (multiple3Frontier s) := by
  exact multipleFrontier_monotone s 3 (by omega)

/-- The multiples of six strictly between the two frontiers are early evens.
This is the exact finite counting input to the manuscript's span bound. -/
theorem multiple6_interval_card_le_earlyEvenCount (s : GreedySeq) (t : ℕ) :
    (Finset.Ico (frontier s t / 6 + 1) ((multiple3Frontier s t + 5) / 6)).card ≤
      earlyEvenCount s t := by
  classical
  unfold earlyEvenCount
  apply Finset.card_le_card_of_injOn (fun k : ℕ => 6*k)
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have he : frontier s t < 6*k := by omega
    have hb : 6*k < multiple3Frontier s t := by omega
    have hu := smaller_multiple3_used s (by omega : 0 < 6*k)
      (⟨2*k, by omega⟩ : 3 ∣ 6*k) hb
    obtain ⟨i, hi, hval⟩ := hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hval⟩, ?_⟩
    exact ⟨⟨3*k, by dsimp; omega⟩, he⟩
  · intro i _ j _ hij
    dsimp at hij
    omega

/-- Count-to-span conversion, with no sieve or prime-pattern assumption. -/
theorem multiple3Frontier_le_frontier_add (s : GreedySeq) (t : ℕ) :
    multiple3Frontier s t ≤ frontier s t + 6 * earlyEvenCount s t + 6 := by
  have hc := multiple6_interval_card_le_earlyEvenCount s t
  rw [Nat.card_Ico] at hc
  omega

/-- If the only new even value in a window is its initial frontier, all
intermediate evens below the final frontier were already early evens. -/
theorem frontier_advance_of_only_new_even (s : GreedySeq) {u t : ℕ}
    (hut : u ≤ t)
    (hnew : ∀ i, u < i → i ≤ t → 2 ∣ s.a i → s.a i = frontier s u) :
    frontier s t ≤ frontier s u + 2 * earlyEvenCount s u + 2 := by
  classical
  have hc : (Finset.Ico (frontier s u / 2 + 1) (frontier s t / 2)).card ≤
      earlyEvenCount s u := by
    unfold earlyEvenCount
    apply Finset.card_le_card_of_injOn (fun k : ℕ => 2*k)
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have he : frontier s u < 2*k := by omega
      have hb : 2*k < frontier s t := by omega
      have hd : 2 ∣ 2*k := ⟨k, rfl⟩
      obtain ⟨i, hi, hval⟩ := smaller_even_used s (by omega : 0 < 2*k) hd hb
      have hiu : i ≤ u := by
        by_contra h
        have heq := hnew i (by omega) (by omega) (by rw [hval]; exact hd)
        omega
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hval⟩,
        hd, he⟩
    · intro i _ j _ hij
      dsimp at hij
      omega
  rw [Nat.card_Ico] at hc
  have hmono := frontier_monotone s hut
  obtain ⟨ku, hu⟩ := (frontier_spec s u).2.1
  obtain ⟨kt, ht⟩ := (frontier_spec s t).2.1
  omega

/-- Three-entry specialization; the two later entries need only be odd. -/
theorem frontier_advance_three (s : GreedySeq) (u : ℕ)
    (hfirst : s.a (u+1) = frontier s u)
    (hsecond : ¬ 2 ∣ s.a (u+2)) (hthird : ¬ 2 ∣ s.a (u+3)) :
    frontier s (u+3) ≤ frontier s u + 2 * earlyEvenCount s u + 2 := by
  apply frontier_advance_of_only_new_even s (by omega : u ≤ u+3)
  intro i hi hit heven
  have hc : i = u+1 ∨ i = u+2 ∨ i = u+3 := by omega
  rcases hc with rfl | rfl | rfl
  · exact hfirst
  · exact False.elim (hsecond heven)
  · exact False.elim (hthird heven)

/-- The manuscript's frontier advance across an actual `2p,p,3p` tick.
The tick pattern is an explicit input; this theorem does not presume it. -/
theorem frontier_advance_prime_tick (s : GreedySeq) (u p : ℕ)
    (hp : p.Prime) (hpodd : p ≠ 2) (he : frontier s u = 2*p)
    (hfirst : s.a (u+1) = 2*p) (hsecond : s.a (u+2) = p)
    (hthird : s.a (u+3) = 3*p) :
    frontier s (u+3) ≤ 2*p + 2 * earlyEvenCount s u + 2 := by
  have hnp : ¬ 2 ∣ p := by
    intro hd
    exact hpodd ((hp.dvd_iff_eq (by omega : 2 ≠ 1)).mp hd)
  have hnp3 : ¬ 2 ∣ 3*p :=
    Nat.prime_two.not_dvd_mul (by decide : ¬ 2 ∣ 3) hnp
  have hb := frontier_advance_three s u (hfirst.trans he.symm)
    (by simpa only [hsecond] using hnp) (by simpa only [hthird] using hnp3)
  simpa only [he] using hb

/-- Endpoint-indexed form for the recent unpaired-tick interval. -/
theorem frontier_advance_tick_block (s : GreedySeq) {k p : ℕ} (hk : 3 ≤ k)
    (hfirst : s.a (k-2) = 2*p) (hsecond : ¬ 2 ∣ s.a (k-1))
    (hthird : ¬ 2 ∣ s.a k) (he : frontier s (k-3) = 2*p) :
    frontier s k ≤ 2*p + 2 * earlyEvenCount s (k-3) + 2 := by
  have h1 : k-3+1 = k-2 := by omega
  have h2 : k-3+2 = k-1 := by omega
  have h3 : k-3+3 = k := by omega
  have hb := frontier_advance_three s (k-3)
    (by rw [h1]; exact hfirst.trans he.symm)
    (by rwa [h2]) (by rwa [h3])
  simpa only [h3, he] using hb

end EKG

end

section

-- Adapted source: EKG.CrossingBounds.

namespace EKG

theorem upCount_eq_card (a : ℕ → ℕ) (X n : ℕ) :
    upCount a X n =
      ((Finset.range n).filter (fun i => a i < X ∧ X ≤ a (i+1))).card := by
  induction n with
  | zero => simp [upCount]
  | succ n ih =>
    by_cases h : a n < X ∧ X ≤ a (n+1)
    all_goals simp [upCount, Finset.range_add_one, Finset.filter_insert, h, ih]

theorem downCount_eq_card (a : ℕ → ℕ) (X n : ℕ) :
    downCount a X n =
      ((Finset.range n).filter (fun i => X ≤ a i ∧ a (i+1) < X)).card := by
  induction n with
  | zero => simp [downCount]
  | succ n ih =>
    by_cases h : X ≤ a n ∧ a (n+1) < X
    all_goals simp [downCount, Finset.range_add_one, Finset.filter_insert, h, ih]

/-- The window bound needed for missing composites. Unlike the initial-prefix
bound it costs one endpoint, irrespective of which side the window starts on. -/
theorem window_down_le_up_add_one (a : ℕ → ℕ) (X start len : ℕ) :
    downCount (fun n => a (start+n)) X len ≤
      upCount (fun n => a (start+n)) X len + 1 := by
  have h := crossing_balance (fun n => a (start+n)) X len
  have hstart : above (fun n => a (start+n)) X 0 ≤ 1 := by
    unfold above
    split <;> omega
  omega

/-- Exhaustion gives injectivity of labels of genuine greedy upcrossings.
Unlike the abstract crossing inequality, all hypotheses below are local
properties of the crossings; no exhaustion assumption is needed. -/
theorem GreedySeq.upcrossing_card_bound (s : GreedySeq) (X : ℕ)
    (U P : Finset ℕ) (control : ℕ → ℕ)
    (hindex : ∀ i ∈ U, 1 ≤ i)
    (hcross : ∀ i ∈ U, s.a i < X ∧ X ≤ s.a (i+1))
    (hprime : ∀ i ∈ U, (control i).Prime)
    (hcontrol : ∀ i ∈ U, control i ∣ s.a i)
    (hlabels : ∀ i ∈ U, control i ∈ P) :
    U.card ≤ P.card := by
  apply Finset.card_le_card_of_injOn control hlabels
  intro i hi j hj heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hlt : s.a j < s.a (i+1) := lt_of_lt_of_le (hcross j hj).1 (hcross i hi).2
    obtain ⟨k, hk, he⟩ := smaller_multiple_used s (n := i+1)
      (by have := hindex i hi; omega) (hprime i hi)
      (by simpa using hcontrol i hi) (s.positive j)
      (by rw [heq]; exact hcontrol j hj) hlt
    have := s.injective he
    omega
  · have hlt : s.a i < s.a (j+1) := lt_of_lt_of_le (hcross i hi).1 (hcross j hj).2
    obtain ⟨k, hk, he⟩ := smaller_multiple_used s (n := j+1)
      (by have := hindex j hj; omega) (hprime j hj)
      (by simpa using hcontrol j hj) (s.positive i)
      (by rw [← heq]; exact hcontrol i hi) hlt
    have := s.injective he
    omega

/-- F3 in the manuscript: every finite family of composite-base
upcrossings injects into primes at most sqrt X. This theorem is unconditional
for every EKG greedy sequence. -/
theorem GreedySeq.composite_upcrossings_bound (s : GreedySeq) (X : ℕ)
    (U : Finset ℕ)
    (hcomposite : ∀ i ∈ U, 1 < s.a i ∧ ¬ (s.a i).Prime)
    (hcross : ∀ i ∈ U, s.a i < X ∧ X ≤ s.a (i+1)) :
    U.card ≤ Nat.primeCounting (Nat.sqrt X) := by
  classical
  let P := (Nat.sqrt X + 1).primesBelow
  have hcard : P.card = Nat.primeCounting (Nat.sqrt X) :=
    Nat.primesBelow_card_eq_primeCounting' _
  rw [← hcard]
  apply s.upcrossing_card_bound X U P (fun i => (s.a i).minFac)
  · intro i hi
    by_contra hn
    have hii : i = 0 := by omega
    have hbig := (hcomposite i hi).1
    simp [hii, s.seed_zero] at hbig
  · exact hcross
  · intro i hi
    exact Nat.minFac_prime (by have := (hcomposite i hi).1; omega)
  · intro i hi
    exact Nat.minFac_dvd _
  · intro i hi
    apply Nat.mem_primesBelow.mpr
    have hsq := Nat.minFac_sq_le_self (s.positive i) (hcomposite i hi).2
    have hle : (s.a i).minFac ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by
      exact le_trans hsq (Nat.le_of_lt (hcross i hi).1))
    exact ⟨by omega, Nat.minFac_prime (by have := (hcomposite i hi).1; omega)⟩

theorem GreedySeq.composite_upCount_bound (s : GreedySeq) (X t : ℕ) :
    ((Finset.range t).filter (fun i => 1 < s.a i ∧ ¬ (s.a i).Prime ∧
      s.a i < X ∧ X ≤ s.a (i+1))).card ≤ Nat.primeCounting (Nat.sqrt X) := by
  apply s.composite_upcrossings_bound
  · intro i hi
    exact ⟨(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2.1⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.2.2

end EKG

end

section

-- Adapted source: EKG.Bootstrap.


namespace EKG

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Kernel-reduced finite arithmetic; no native_decide is used here. -/
theorem totient_210 : Nat.totient 210 = 48 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sieve_210_coprime_bound (start len : ℕ) :
    ((Finset.Ico start (start + len)).filter (fun x => Nat.Coprime 210 x)).card
      ≤ 48 * (len / 210 + 1) := by
  simpa only [totient_210] using
    (Nat.Ico_filter_coprime_le (a := 210) start len (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem small_prime_divisors_210 : ∀ p : Fin 211,
    p.val.Prime → p.val ∣ 210 → p.val ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The four excluded primes are explicitly bounded; all other primes are
counted by the proved periodic coprimality estimate. -/
theorem prime_interval_sieve (start len : ℕ) :
    ((Finset.Ico start (start + len)).filter Nat.Prime).card
      ≤ 48 * (len / 210 + 1) + 4 := by
  classical
  let C := (Finset.Ico start (start + len)).filter (fun x => Nat.Coprime 210 x)
  let D : Finset ℕ := {2, 3, 5, 7}
  have hsub : (Finset.Ico start (start + len)).filter Nat.Prime ⊆ C ∪ D := by
    intro p hp
    obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
    by_cases hcop : Nat.Coprime 210 p
    · exact Finset.mem_union_left D (Finset.mem_filter.mpr ⟨hi, hcop⟩)
    · have hdiv : p ∣ 210 := hprime.dvd_iff_not_coprime.mpr (by
        intro h; exact hcop h.symm)
      have hle : p ≤ 210 := Nat.le_of_dvd (by decide) hdiv
      exact Finset.mem_union_right C (small_prime_divisors_210 ⟨p, by omega⟩ hprime hdiv)
  have hC : C.card ≤ 48 * (len / 210 + 1) := sieve_210_coprime_bound start len
  have hD : D.card = 4 := by decide
  calc
    _ ≤ (C ∪ D).card := Finset.card_le_card hsub
    _ ≤ C.card + D.card := Finset.card_union_le C D
    _ ≤ 48 * (len / 210 + 1) + 4 := by omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def priorPeak (f : ℕ → ℕ) (t : ℕ) : ℕ := (Finset.range t).sup f

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Arithmetic closing of the induction in the manuscript. -/
theorem bootstrap_step (early primes peak : ℕ)
    (hpeak : peak ≤ 12 * primes + 720)
    (hcount : early ≤ primes + 6 + 48 * ((4 * peak + 3) / 210 + 1)) :
    early ≤ 12 * primes + 720 := by
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- CONDITIONAL theorem. The EKG crossing-and-sieve recurrence below must
still be proved for the real early-even count; this theorem does not assert it. -/
theorem bootstrap_from_counting_recurrence (early primes : ℕ → ℕ)
    (hmono : Monotone primes)
    (hbase : ∀ t, t ≤ 9 → early t ≤ 1)
    (hrec : ∀ t, 10 ≤ t →
      early t ≤ primes t + 6 + 48 * ((4 * priorPeak early t + 3) / 210 + 1)) :
    ∀ t, early t ≤ 12 * primes t + 720 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t ≤ 9
    · have := hbase t ht
      omega
    · have hpeak : priorPeak early t ≤ 12 * primes t + 720 := by
        apply Finset.sup_le
        intro j hj
        have hjt := Finset.mem_range.mp hj
        have hprev := ih j hjt
        have hprimes := hmono (Nat.le_of_lt hjt)
        omega
      exact bootstrap_step (early t) (primes t) (priorPeak early t) hpeak
        (hrec t (by omega))

end EKG

end

section

-- Adapted source: EKG.SelfPairing.

namespace EKG

/-- Prime sources of upcrossings of the final even frontier. -/
noncomputable def primeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range t).filter (fun i => (s.a i).Prime ∧
    s.a i < frontier s t ∧ frontier s t ≤ s.a (i+1))

/-- Those prime upcrossings whose odd target immediately crosses down again.
The definition does not presume the prime-neighbor theorem. -/
noncomputable def pairedPrimeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (primeUps s t).filter (fun i =>
    i+1 < t ∧ ¬ 2 ∣ s.a (i+1) ∧ s.a (i+2) < frontier s t)

noncomputable def unpairedPrimeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact primeUps s t \ pairedPrimeUps s t

theorem earlyEvenCount_eq_index_card (s : GreedySeq) (t : ℕ) :
    earlyEvenCount s t = ((Finset.range (t+1)).filter
      (fun i => 2 ∣ s.a i ∧ frontier s t < s.a i)).card := by
  classical
  unfold earlyEvenCount
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ s.injective

/-- The cancellation step of Lemma EE, proved for the actual greedy sequence.
All self-paired prime crossings cancel against disjoint odd-base downs.
Only unpaired prime crossings and one endpoint remain. -/
theorem earlyEvenCount_le_unpaired (s : GreedySeq) (t : ℕ) (ht : 1 ≤ t) :
    earlyEvenCount s t ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) +
      (unpairedPrimeUps s t).card + 1 := by
  classical
  let e := frontier s t
  let U := (Finset.range t).filter (fun i => s.a i < e ∧ e ≤ s.a (i+1))
  let D := (Finset.range t).filter (fun i => e ≤ s.a i ∧ s.a (i+1) < e)
  let F := (Finset.range t).filter (fun i => 2 ∣ s.a i ∧ e < s.a i)
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let P := pairedPrimeUps s t
  let Q := unpairedPrimeUps s t
  let J := P.image (fun i => i+1)
  have he : 4 ≤ e := frontier_ge_four s ht
  have hFD : F ⊆ D := by
    intro i hi
    obtain ⟨hit, heven, hhigh⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hit,
      early_even_forces_down s (Finset.mem_range.mp hit) heven hhigh⟩
  have hJD : J ⊆ D := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hu, hit, _, hlow⟩ := Finset.mem_filter.mp hi
    have hhigh := (Finset.mem_filter.mp hu).2.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hit, hhigh, by simpa using hlow⟩
  have hdis : Disjoint F J := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
    have hodd := (Finset.mem_filter.mp hi).2.2.1
    exact hodd (Finset.mem_filter.mp hj).2.1
  have hJcard : J.card = P.card :=
    Finset.card_image_of_injective _ (fun i j h => by omega)
  have hdown : F.card + P.card ≤ D.card := by
    rw [← hJcard, ← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_card (Finset.union_subset hFD hJD)
  have hbalance : D.card ≤ U.card := by
    rw [← downCount_eq_card, ← upCount_eq_card]
    apply downCount_le_upCount
    rw [s.seed_zero]
    omega
  have hC : C.card ≤ Nat.primeCounting (Nat.sqrt e) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      obtain ⟨hui, hnp⟩ := Finset.mem_filter.mp hi
      have hbig : 1 < s.a i := by
        have hp := s.positive i
        by_contra h
        have hi1 : s.a i = 1 := by omega
        have hi0 : i = 0 := s.injective (hi1.trans s.seed_zero.symm)
        have hc := (Finset.mem_filter.mp hui).2.2
        rw [hi0, s.seed_one] at hc
        omega
      exact ⟨hbig, hnp⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hUcard : U.card = C.card + (primeUps s t).card := by
    have hp : U.filter (fun i => (s.a i).Prime) = primeUps s t := by
      ext i
      simp only [U, primeUps, Finset.mem_filter]
      tauto
    rw [← hp]
    have hc := Finset.card_filter_add_card_filter_not (s := U) (p := fun i => (s.a i).Prime)
    dsimp [C]
    omega
  have hPsub : P ⊆ primeUps s t := Finset.filter_subset _ _
  have hPcard : (primeUps s t).card = P.card + Q.card := by
    have hc := Finset.card_sdiff_add_card_eq_card hPsub
    dsimp [P, Q, unpairedPrimeUps] at *
    omega
  have hFcard : earlyEvenCount s t ≤ F.card + 1 := by
    rw [earlyEvenCount_eq_index_card]
    change ((Finset.range (t+1)).filter
      (fun i => 2 ∣ s.a i ∧ e < s.a i)).card ≤ F.card + 1
    have hsubset : ((Finset.range (t+1)).filter
        (fun i => 2 ∣ s.a i ∧ e < s.a i)) ⊆ insert t F := by
      intro i hi
      obtain ⟨hir, hp⟩ := Finset.mem_filter.mp hi
      by_cases hit : i = t
      · exact Finset.mem_insert.mpr (Or.inl hit)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hir; omega), hp⟩))
    have hc := Finset.card_le_card hsubset
    have hd := Finset.card_insert_le t F
    omega
  dsimp [e, Q] at *
  omega

/-- A tick with B₃ below the final frontier supplies its own downward
crossing. No unproved global prime-pattern theorem is a dependency. -/
theorem tick_self_paired (s : GreedySeq) {t i p : ℕ}
    (hu : i ∈ primeUps s t) (hit : i+1 < t)
    (htick : s.a (i+1) = 3*p) (hodd : ¬ 2 ∣ 3*p)
    (hB : multiple3Frontier s (i+1) ≤ frontier s t) :
    i ∈ pairedPrimeUps s t := by
  classical
  have hb := multiple3Frontier_spec s (i+1)
  have hle : s.a (i+2) ≤ multiple3Frontier s (i+1) := by
    apply s.minimal (i+2) (by omega) _ hb.1 hb.2.2
    have hi : i+2-1 = i+1 := by omega
    rw [hi, htick]
    exact ⟨3, Nat.prime_three, Nat.dvd_mul_right 3 p, hb.2.1⟩
  have hne : s.a (i+2) ≠ frontier s t := frontier_ne_used s (by omega)
  apply Finset.mem_filter.mpr
  exact ⟨hu, hit, by rwa [htick], lt_of_le_of_ne (hle.trans hB) hne⟩

/-- The local arithmetic consequence of an actual tick block. The frontier
advance is derived by finite counting, not assumed. This local lemma does not
by itself establish that every prime upcrossing has the required block. -/
theorem unpaired_tick_near_frontier (s : GreedySeq) {t i p : ℕ}
    (hu : i ∈ unpairedPrimeUps s t) (hit : i+1 < t) (hi : 3 ≤ i)
    (hp : s.a i = p) (htwo : s.a (i-1) = 2*p)
    (htick : s.a (i+1) = 3*p) (hodd : ¬ 2 ∣ 3*p)
    (hbefore : frontier s (i-2) = 2*p) :
    2*p < frontier s t ∧ frontier s t <
      2*p + 8*priorPeak (earlyEvenCount s) t + 8 := by
  classical
  obtain ⟨hup, hnot⟩ := Finset.mem_sdiff.mp hu
  have hpodd : ¬ 2 ∣ s.a i := by
    rw [hp]
    intro hd
    exact hodd (dvd_mul_of_dvd_right hd 3)
  have hadvance : frontier s (i+1) ≤
      2*p + 2*earlyEvenCount s (i-2) + 2 := by
    have h1 : i+1-2 = i-1 := by omega
    have h2 : i+1-1 = i := by omega
    have h3 : i+1-3 = i-2 := by omega
    exact frontier_advance_tick_block s (k := i+1) (by omega)
      (by rwa [h1]) (by rwa [h2]) (by rwa [htick]) (by rwa [h3])
  have hB : frontier s t < multiple3Frontier s (i+1) := by
    by_contra h
    exact hnot (tick_self_paired s hup hit htick hodd (by omega))
  have hthree := multiple3Frontier_le_frontier_add s (i+1)
  have hk : earlyEvenCount s (i+1) ≤ priorPeak (earlyEvenCount s) t :=
    Finset.le_sup (Finset.mem_range.mpr hit)
  have hk' : earlyEvenCount s (i-2) ≤ priorPeak (earlyEvenCount s) t :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  have hle : 2*p ≤ frontier s t := by
    rw [← hbefore]
    exact frontier_monotone s (by omega)
  have hne : 2*p ≠ frontier s t := by
    intro he
    exact frontier_ne_used s (i := i-1) (by omega) (htwo.trans he)
  exact ⟨lt_of_le_of_ne hle hne, by omega⟩

/-- Sieving the short interval produced by the unpaired-tick calculation. -/
theorem nearby_prime_family_bound (s : GreedySeq) (e K : ℕ)
    (Q : Finset ℕ) (he : 2 ∣ e)
    (hprime : ∀ i ∈ Q, (s.a i).Prime)
    (hnear : ∀ i ∈ Q, 2*s.a i < e ∧ e < 2*s.a i + 8*K + 8) :
    Q.card ≤ 48 * ((4*K+3)/210+1) + 4 := by
  classical
  let start := e/2 - (4*K+3)
  let R := (Finset.Ico start (start+(4*K+3))).filter Nat.Prime
  have hcard : Q.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn s.a
    · intro i hi
      have hp := hprime i hi
      have hn := hnear i hi
      obtain ⟨r, hr⟩ := he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ?_, hp⟩
      dsimp [start]
      omega
    · exact fun i _ j _ hij => s.injective hij
  have hs := prime_interval_sieve start (4*K+3)
  exact hcard.trans hs

end EKG

end

section

-- Adapted source: EKG.PrimeStructure.

/-! Prime introductions for the actual EKG greedy rule (2 is eligible).
The exceptional prime 2 is introduced at the seed a(1)=2. For every other
prime, the first multiple is q*p for an already introduced prime q, and
the following term is p. No assumption about the global 2p pattern is
used in these results. All indices are zero based. -/
namespace EKG

def NewPrimeAt (s : GreedySeq) (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ s.a n ∧ ∀ i < n, ¬ p ∣ s.a i

theorem newPrime_two_seed (s : GreedySeq) : NewPrimeAt s 1 2 := by
  refine ⟨Nat.prime_two, by rw [s.seed_one], ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  rw [s.seed_zero]
  omega

theorem newPrime_index (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : 2 ≤ n := by
  have hp := h.1.two_le
  by_contra hn
  have hc : n = 0 ∨ n = 1 := by omega
  rcases hc with hc | hc <;> subst n
  · have hd := h.2.1
    rw [s.seed_zero] at hd
    have := Nat.le_of_dvd (by omega : 0 < 1) hd
    omega
  · have hd := h.2.1
    rw [s.seed_one] at hd
    have := Nat.le_of_dvd (by omega : 0 < 2) hd
    omega

theorem newPrime_unused_multiple (s : GreedySeq) {n p k : ℕ}
    (h : NewPrimeAt s n p) : ¬ UsedBefore s.a n (k*p) := by
  rintro ⟨i, hi, he⟩
  apply h.2.2 i hi
  rw [he]
  exact Nat.dvd_mul_left p k

theorem term_unused (s : GreedySeq) (n : ℕ) : ¬ UsedBefore s.a n (s.a n) := by
  rintro ⟨i, hi, he⟩
  have := s.injective he
  omega

theorem firstMultiple_eq_mul (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ s.a (n-1) ∧ s.a n = q*p ∧ q ≠ p := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, hqm⟩ := s.eligible n hn
  have hqp : q ≠ p := by
    intro he
    subst q
    exact h.2.2 (n-1) (by omega) hqb
  have hprod : q*p ∣ s.a n := by
    obtain ⟨k, hk⟩ := h.2.1
    have hqk : q ∣ k := by
      rcases hq.dvd_mul.mp (hk ▸ hqm) with hqdiv | hqdiv
      · rcases (Nat.dvd_prime h.1).mp hqdiv with he | he
        · exact (hq.ne_one he).elim
        · exact (hqp he).elim
      · exact hqdiv
    obtain ⟨l, hl⟩ := hqk
    refine ⟨l, ?_⟩
    rw [hk, hl]
    ring
  have hlo : q*p ≤ s.a n := Nat.le_of_dvd (s.positive n) hprod
  have hhi : s.a n ≤ q*p := s.minimal n hn (q*p)
    (Nat.mul_pos hq.pos h.1.pos) (newPrime_unused_multiple s h)
    ⟨q, hq, hqb, Nat.dvd_mul_right q p⟩
  exact ⟨q, hq, hqb, le_antisymm hhi hlo, hqp⟩

theorem firstMultiple_composite (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    1 < s.a n ∧ ¬ (s.a n).Prime := by
  obtain ⟨q, hq, _, heq, _⟩ := firstMultiple_eq_mul s h hp2
  have hq2 := hq.two_le
  have hp := h.1.two_le
  refine ⟨by rw [heq]; nlinarith, ?_⟩
  apply Nat.not_prime_of_dvd_of_lt h.2.1 hp
  rw [heq]
  nlinarith

theorem firstMultiple_next_prime (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : s.a (n+1) = p := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, heq, hqp⟩ := firstMultiple_eq_mul s h hp2
  have hunused : ¬ UsedBefore s.a (n+1) p := by
    rintro ⟨i, hi, he⟩
    by_cases hin : i < n
    · apply h.2.2 i hin
      rw [he]
    · have hi' : i = n := by omega
      subst i
      rw [he] at heq
      have htwo := hq.two_le
      have hp := h.1.pos
      nlinarith
  have hprev : n+1-1 = n := by omega
  have hle : s.a (n+1) ≤ p := by
    apply s.minimal (n+1) (by omega) p h.1.pos hunused
    rw [hprev]
    exact ⟨p, h.1, h.2.1, dvd_refl p⟩
  obtain ⟨r, hr, hrc, hrnext⟩ := s.eligible (n+1) (by omega)
  rw [hprev, heq] at hrc
  rcases hr.dvd_mul.mp hrc with hrq | hrp
  · rcases (Nat.dvd_prime hq).mp hrq with he | he
    · exact (hr.ne_one he).elim
    · subst r
      have hfree : ¬ UsedBefore s.a n (s.a (n+1)) := by
        rintro ⟨i, hi, hei⟩
        have := s.injective hei
        omega
      have hbad := s.minimal n hn (s.a (n+1)) (s.positive (n+1)) hfree
        ⟨q, hq, hqb, hrnext⟩
      rw [heq] at hbad
      have htwo := hq.two_le
      have hp := h.1.pos
      nlinarith
  · rcases (Nat.dvd_prime h.1).mp hrp with he | he
    · exact (hr.ne_one he).elim
    · subst r
      exact le_antisymm hle (Nat.le_of_dvd (s.positive (n+1)) hrnext)

theorem smaller_divisor_seen (s : GreedySeq) {n p r : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hr : 0 < r) (hrp : r < p) :
    ∃ i < n, r ∣ s.a i := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  by_contra hnone
  have hfree : ¬ UsedBefore s.a n (q*r) := by
    rintro ⟨i, hi, hei⟩
    apply hnone
    refine ⟨i, hi, ?_⟩
    rw [hei]
    exact Nat.dvd_mul_left r q
  have hbad := s.minimal n hn (q*r) (Nat.mul_pos hq.pos hr) hfree
    ⟨q, hq, hqb, Nat.dvd_mul_right q r⟩
  rw [heq] at hbad
  have hqpos := hq.pos
  nlinarith

theorem prior_prime_lt (s : GreedySeq) {n p i r : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hi : i < n)
    (hr : r.Prime) (hrdiv : r ∣ s.a i) : r < p := by
  by_cases hr2 : r = 2
  · have hp := h.1.two_le
    omega
  by_contra hnot
  have hne : r ≠ p := by
    intro he
    subst r
    exact h.2.2 i hi hrdiv
  have hpr : p < r := by omega
  have hex : ∃ j, r ∣ s.a j := ⟨i, hrdiv⟩
  let j := Nat.find hex
  have hji : j ≤ i := Nat.find_min' hex hrdiv
  have hnewr : NewPrimeAt s j r := by
    refine ⟨hr, Nat.find_spec hex, ?_⟩
    intro k hk
    exact Nat.find_min hex hk
  obtain ⟨k, hkj, hkdiv⟩ := smaller_divisor_seen s hnewr hr2 h.1.pos hpr
  exact h.2.2 k (by omega) hkdiv

theorem firstMultiple_factor_lt (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ q ∣ s.a (n-1) ∧ s.a n = q*p := by
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  have hn := newPrime_index s h hp2
  exact ⟨q, hq, prior_prime_lt s h hp2 (by omega) hq hqb, hqb, heq⟩

theorem lower_multiple_used (s : GreedySeq) {n p q k : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hq : q.Prime)
    (hqb : q ∣ s.a (n-1)) (heq : s.a n = q*p)
    (hk : 0 < k) (hkp : k < p) : UsedBefore s.a n (q*k) := by
  by_contra hfree
  have hbad := s.minimal n (newPrime_index s h hp2) (q*k)
    (Nat.mul_pos hq.pos hk) hfree ⟨q, hq, hqb, Nat.dvd_mul_right q k⟩
  rw [heq] at hbad
  have hqpos := hq.pos
  nlinarith

theorem primeFactor_lt_absent (s : GreedySeq) {p i r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (habs : ∀ n, ¬ p ∣ s.a n)
    (hr : r.Prime) (hrdiv : r ∣ s.a i) : r < p := by
  by_cases hr2 : r = 2
  · have hp' := hp.two_le
    omega
  by_contra hnot
  have hne : r ≠ p := by
    intro he
    subst r
    exact habs i hrdiv
  have hpr : p < r := by omega
  have hex : ∃ j, r ∣ s.a j := ⟨i, hrdiv⟩
  have hnew : NewPrimeAt s (Nat.find hex) r := by
    refine ⟨hr, Nat.find_spec hex, ?_⟩
    intro k hk
    exact Nat.find_min hex hk
  obtain ⟨k, _, hkdiv⟩ := smaller_divisor_seen s hnew hr2 hp.pos hpr
  exact habs k hkdiv

theorem bounded_if_prime_absent (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (habs : ∀ n, ¬ p ∣ s.a n) :
    ∀ n, s.a n < p*p+1 := by
  intro n
  by_cases hn : 2 ≤ n
  · obtain ⟨r, hr, hrprev, _⟩ := s.eligible n hn
    have hrp := primeFactor_lt_absent s hp hp2 habs hr hrprev
    have hfree : ¬ UsedBefore s.a n (r*p) := by
      rintro ⟨i, _, hei⟩
      apply habs i
      rw [hei]
      exact Nat.dvd_mul_left p r
    have hle := s.minimal n hn (r*p) (Nat.mul_pos hr.pos hp.pos) hfree
      ⟨r, hr, hrprev, Nat.dvd_mul_right r p⟩
    nlinarith
  · have hc : n = 0 ∨ n = 1 := by omega
    have hp' := hp.two_le
    rcases hc with hc | hc <;> subst n
    · rw [s.seed_zero]; nlinarith
    · rw [s.seed_one]; nlinarith

theorem every_prime_introduced (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) : ∃ n, NewPrimeAt s n p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, newPrime_two_seed s⟩
  have hex : ∃ n, p ∣ s.a n := by
    by_contra hnone
    have habs : ∀ n, ¬ p ∣ s.a n := by
      intro n hn
      exact hnone ⟨n, hn⟩
    have hbound := bounded_if_prime_absent s hp hp2 habs
    let f : ℕ → Fin (p*p+1) := fun n => ⟨s.a n, hbound n⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply s.injective
      exact congrArg Fin.val hij
    haveI : Finite ℕ := Finite.of_injective f hf
    exact not_finite ℕ
  refine ⟨Nat.find hex, hp, Nat.find_spec hex, ?_⟩
  intro i hi
  exact Nat.find_min hex hi

theorem every_prime_occurs (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) : ∃ n, s.a n = p := by
  by_cases hp2 : p = 2
  · exact ⟨1, s.seed_one.trans hp2.symm⟩
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  exact ⟨n+1, firstMultiple_next_prime s hn hp2⟩

/-- Backlink from an arbitrary odd-prime occurrence to its first introduction.
The lower bound is in zero-based indexing. -/
theorem primeOccurrenceIntro (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ NewPrimeAt s (i-1) p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hnext := firstMultiple_next_prime s hn hp2
  have hindex : n+1 = i := s.injective (hnext.trans heq.symm)
  have hn2 := newPrime_index s hn hp2
  refine ⟨by omega, ?_⟩
  have he : i-1 = n := by omega
  simpa [he] using hn

theorem newPrime_order (s : GreedySeq) {n m p r : ℕ}
    (hp : NewPrimeAt s n p) (hr : NewPrimeAt s m r) (hpr : p < r) : n < m := by
  have hr2 : r ≠ 2 := by have := hp.1.two_le; omega
  obtain ⟨i, him, hdiv⟩ := smaller_divisor_seen s hr hr2 hp.1.pos hpr
  by_contra hnot
  exact hp.2.2 i (by omega) hdiv

end EKG

end

section

-- Adapted source: EKG.PrimeStructureLocal.

/-! Least-multiple and local prime-pattern consequences. The hypothesis
`a n = 2*p` below is stated explicitly. The unconditional global theorem
that every odd prime is introduced at 2p is proved in PrimeStructureGlobal. -/
namespace EKG

theorem unused_prime_multiple_exists (s : GreedySeq) (t p : ℕ) (hp : 0 < p) :
    ∃ m, 0 < m ∧ p ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  refine ⟨p*(M+1), Nat.mul_pos hp (by omega), Nat.dvd_mul_right p (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  nlinarith

noncomputable def leastUnusedMultiple (s : GreedySeq) (t p : ℕ) (hp : 0 < p) : ℕ := by
  classical
  exact Nat.find (unused_prime_multiple_exists s t p hp)

theorem leastUnusedMultiple_spec (s : GreedySeq) (t p : ℕ) (hp : 0 < p) :
    0 < leastUnusedMultiple s t p hp ∧ p ∣ leastUnusedMultiple s t p hp ∧
      ¬ UsedBefore s.a (t+1) (leastUnusedMultiple s t p hp) := by
  classical
  exact Nat.find_spec (unused_prime_multiple_exists s t p hp)

theorem leastUnusedMultiple_le (s : GreedySeq) {t p m : ℕ} (hp : 0 < p)
    (hm : 0 < m) (hdiv : p ∣ m) (hfree : ¬ UsedBefore s.a (t+1) m) :
    leastUnusedMultiple s t p hp ≤ m := by
  classical
  exact Nat.find_min' (unused_prime_multiple_exists s t p hp) ⟨hm, hdiv, hfree⟩

theorem next_le_leastUnusedMultiple (s : GreedySeq) {t p : ℕ}
    (ht : 1 ≤ t) (hp : p.Prime) (hdiv : p ∣ s.a t) :
    s.a (t+1) ≤ leastUnusedMultiple s t p hp.pos := by
  have hb := leastUnusedMultiple_spec s t p hp.pos
  apply s.minimal (t+1) (by omega) _ hb.1 hb.2.2
  have he : t+1-1 = t := by omega
  rw [he]
  exact ⟨p, hp, hdiv, hb.2.1⟩

theorem after_prime_eq_leastUnusedMultiple (s : GreedySeq) {t p : ℕ}
    (ht : 1 ≤ t) (hp : p.Prime) (heq : s.a t = p) :
    s.a (t+1) = leastUnusedMultiple s t p hp.pos := by
  apply le_antisymm (next_le_leastUnusedMultiple s ht hp (heq ▸ dvd_refl p))
  apply leastUnusedMultiple_le s hp.pos (s.positive _) _ (term_unused s _)
  obtain ⟨r, hr, hrprev, hrnext⟩ := s.eligible (t+1) (by omega)
  have he : t+1-1 = t := by omega
  rw [he, heq] at hrprev
  rcases (Nat.dvd_prime hp).mp hrprev with he | he
  · exact (hr.ne_one he).elim
  · simpa [he] using hrnext

theorem after_prime_eq_multiple (s : GreedySeq) {t p k : ℕ}
    (ht : 1 ≤ t) (hp : p.Prime) (heq : s.a t = p) (hk : 0 < k)
    (hfree : ¬ UsedBefore s.a (t+1) (k*p))
    (hsmall : ∀ j, 0 < j → j < k → UsedBefore s.a (t+1) (j*p)) :
    s.a (t+1) = k*p := by
  have hprev : t+1-1 = t := by omega
  have hle : s.a (t+1) ≤ k*p := by
    apply s.minimal (t+1) (by omega) _ (Nat.mul_pos hk hp.pos) hfree
    rw [hprev, heq]
    exact ⟨p, hp, dvd_refl p, Nat.dvd_mul_left p k⟩
  obtain ⟨r, hr, hrprev, hrnext⟩ := s.eligible (t+1) (by omega)
  rw [hprev, heq] at hrprev
  have hrp : r = p := by
    rcases (Nat.dvd_prime hp).mp hrprev with he | he
    · exact (hr.ne_one he).elim
    · exact he
  subst r
  obtain ⟨j, hj⟩ := hrnext
  have hpos := s.positive (t+1)
  have hp0 := hp.pos
  have hj0 : 0 < j := by
    by_contra h
    have hjz : j = 0 := by omega
    rw [hjz, Nat.mul_zero] at hj
    omega
  have hjk : k ≤ j := by
    by_contra h
    have hu := hsmall j hj0 (by omega)
    apply term_unused s (t+1)
    simpa [hj, Nat.mul_comm] using hu
  apply le_antisymm hle
  nlinarith

theorem prime_multiples_after_prime (s : GreedySeq) {n p q x : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = q*p)
    (hx : p ∣ x) :
    UsedBefore s.a (n+2) x ↔ x = q*p ∨ x = p := by
  have hnext := firstMultiple_next_prime s h hp2
  constructor
  · rintro ⟨i, hi, hei⟩
    by_cases hin : i < n
    · exact (h.2.2 i hin (hei ▸ hx)).elim
    · have hc : i = n ∨ i = n+1 := by omega
      rcases hc with hc | hc <;> subst i
      · exact Or.inl (hei.symm.trans heq)
      · exact Or.inr (hei.symm.trans hnext)
  · rintro (hx | hx)
    · exact ⟨n, by omega, heq.trans hx.symm⟩
    · exact ⟨n+1, by omega, hnext.trans hx.symm⟩

theorem firstMultiple_next_three_of_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    s.a (n+2) = 3*p := by
  have hp0 := h.1.pos
  have hnext := firstMultiple_next_prime s h hp2
  have hfree : ¬ UsedBefore s.a (n+2) (3*p) := by
    rw [prime_multiples_after_prime s h hp2 heq (Nat.dvd_mul_left p 3)]
    omega
  have hsmall : ∀ j, 0 < j → j < 3 → UsedBefore s.a (n+2) (j*p) := by
    intro j hj hj3
    have hc : j = 1 ∨ j = 2 := by omega
    rcases hc with hc | hc <;> subst j
    · exact ⟨n+1, by omega, by simpa using hnext⟩
    · exact ⟨n, by omega, heq⟩
  have hr := after_prime_eq_multiple s (t := n+1) (by omega) h.1 hnext
    (by omega : 0 < 3) hfree hsmall
  simpa [Nat.add_assoc] using hr

theorem firstMultiple_next_twice_of_not_twice (s : GreedySeq) {n p q : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (heq : s.a n = q*p) : s.a (n+2) = 2*p := by
  have hp0 := h.1.pos
  have hnext := firstMultiple_next_prime s h hp2
  have hfree : ¬ UsedBefore s.a (n+2) (2*p) := by
    rw [prime_multiples_after_prime s h hp2 heq (Nat.dvd_mul_left p 2)]
    rintro (he | he)
    · have : q = 2 := by nlinarith
      exact hq2 this
    · omega
  have hsmall : ∀ j, 0 < j → j < 2 → UsedBefore s.a (n+2) (j*p) := by
    intro j hj hj2
    have : j = 1 := by omega
    subst j
    exact ⟨n+1, by omega, by simpa using hnext⟩
  have hr := after_prime_eq_multiple s (t := n+1) (by omega) h.1 hnext
    (by omega : 0 < 2) hfree hsmall
  simpa [Nat.add_assoc] using hr

theorem prime_multiples_after_tick (s : GreedySeq) {n p x : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) (hx : p ∣ x) :
    UsedBefore s.a (n+3) x ↔ x = 2*p ∨ x = p ∨ x = 3*p := by
  have htick := firstMultiple_next_three_of_twice s h hp2 heq
  constructor
  · rintro ⟨i, hi, hei⟩
    by_cases hin : i < n+2
    · have hu := (prime_multiples_after_prime s h hp2 heq hx).mp ⟨i, hin, hei⟩
      rcases hu with hu | hu
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
    · have : i = n+2 := by omega
      subst i
      exact Or.inr (Or.inr (hei.symm.trans htick))
  · rintro (hx | hx | hx)
    · exact ⟨n, by omega, heq.trans hx.symm⟩
    · exact ⟨n+1, by omega, (firstMultiple_next_prime s h hp2).trans hx.symm⟩
    · exact ⟨n+2, by omega, htick.trans hx.symm⟩

theorem leastUnusedMultiple_after_tick (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    leastUnusedMultiple s (n+2) p h.1.pos = 4*p := by
  have hp0 := h.1.pos
  have hfree : ¬ UsedBefore s.a (n+3) (4*p) := by
    rw [prime_multiples_after_tick s h hp2 heq (Nat.dvd_mul_left p 4)]
    omega
  have hle : leastUnusedMultiple s (n+2) p h.1.pos ≤ 4*p := by
    apply leastUnusedMultiple_le s h.1.pos (by omega) (Nat.dvd_mul_left p 4)
    simpa [Nat.add_assoc] using hfree
  have hb := leastUnusedMultiple_spec s (n+2) p h.1.pos
  obtain ⟨k, hk⟩ := hb.2.1
  have hk4 : 4 ≤ k := by
    by_contra hnot
    have hk0 : 0 < k := by
      by_contra h
      have hkz : k = 0 := by omega
      rw [hkz, Nat.mul_zero] at hk
      omega
    have hu : UsedBefore s.a (n+3) (p*k) := by
      apply (prime_multiples_after_tick s h hp2 heq (Nat.dvd_mul_right p k)).mpr
      have hc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hc with hc | hc | hc <;> subst k <;> simp [Nat.mul_comm]
    apply hb.2.2
    simpa [hk, Nat.add_assoc] using hu
  apply le_antisymm hle
  nlinarith

theorem firstMultiple_eq_twice_iff_even_predecessor (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    s.a n = 2*p ↔ 2 ∣ s.a (n-1) := by
  have hn := newPrime_index s h hp2
  constructor
  · intro heq
    obtain ⟨q, hq, hqb, hqnext⟩ := s.eligible n hn
    rw [heq] at hqnext
    rcases hq.dvd_mul.mp hqnext with hqdiv | hqdiv
    · rcases (Nat.dvd_prime Nat.prime_two).mp hqdiv with he | he
      · exact (hq.ne_one he).elim
      · simpa [he] using hqb
    · rcases (Nat.dvd_prime h.1).mp hqdiv with he | he
      · exact (hq.ne_one he).elim
      · subst q
        exact (h.2.2 (n-1) (by omega) hqb).elim
  · intro heven
    have hle := s.minimal n hn (2*p) (by have := h.1.pos; omega)
      (newPrime_unused_multiple s h) ⟨2, Nat.prime_two, heven, Nat.dvd_mul_right 2 p⟩
    obtain ⟨q, hq, _, heq, _⟩ := firstMultiple_eq_mul s h hp2
    have hq2 := hq.two_le
    have hp0 := h.1.pos
    nlinarith

theorem firstMultiple_frontier_of_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    frontier s (n-1) = 2*p := by
  classical
  have hn := newPrime_index s h hp2
  have ht : n-1+1 = n := by omega
  have heven := (firstMultiple_eq_twice_iff_even_predecessor s h hp2).mp heq
  have hf := frontier_spec s (n-1)
  have hle : frontier s (n-1) ≤ 2*p := by
    apply Nat.find_min' (unused_even_exists s (n-1))
    refine ⟨by have := h.1.pos; omega, Nat.dvd_mul_right 2 p, ?_⟩
    rw [ht]
    exact newPrime_unused_multiple s h
  have hge : s.a n ≤ frontier s (n-1) := by
    apply s.minimal n hn _ hf.1
    · simpa [ht] using hf.2.2
    · exact ⟨2, Nat.prime_two, heven, hf.2.1⟩
  rw [heq] at hge
  exact le_antisymm hle hge

theorem firstMultiple_three_eq_six (s : GreedySeq) {n : ℕ}
    (h : NewPrimeAt s n 3) : s.a n = 6 := by
  obtain ⟨q, hq, hq3, _, heq⟩ := firstMultiple_factor_lt s h (by omega)
  have hq2 := hq.two_le
  have : q = 2 := by omega
  simpa [this] using heq

end EKG

end

section

-- Adapted source: EKG.FiniteBase.


namespace EKG

namespace FiniteBase

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- All finite checks use bounded quantifiers and the computable gcd rule. -/
def GreedyRow (f : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < f n ∧ (∀ i : Fin n, f i.val ≠ f n) ∧
  1 < Nat.gcd (f (n-1)) (f n) ∧
  ∀ m : Fin (f n), 0 < m.val → 1 < Nat.gcd (f (n-1)) m.val →
    ∃ i : Fin n, f i.val = m.val

instance (f : ℕ → ℕ) (n : ℕ) : Decidable (GreedyRow f n) := by
  unfold GreedyRow
  infer_instance

structure CertifiedPrefix (f : ℕ → ℕ) (N : ℕ) : Prop where
  seed_zero : f 0 = 1
  seed_one : f 1 = 2
  rows : ∀ n, 2 ≤ n → n < N → GreedyRow f n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Soundness transfers the finite certificate to the actual greedy sequence.
Every smaller positive eligible candidate is covered by the checked row. -/
theorem CertifiedPrefix.agrees {f : ℕ → ℕ} {N : ℕ}
    (cert : CertifiedPrefix f N) (s : GreedySeq) :
    ∀ n, n < N → s.a n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hN
    by_cases hn : 2 ≤ n
    · have hr := cert.rows n hn hN
      have hprev := ih (n-1) (by omega) (by omega)
      have hfree : ¬ UsedBefore s.a n (f n) := by
        rintro ⟨i, hi, he⟩
        rw [ih i hi (by omega)] at he
        exact hr.2.1 ⟨i, hi⟩ he
      have helig : SharedPrime (s.a (n-1)) (f n) := by
        apply (sharedPrime_iff_gcd (s.positive (n-1))).mpr
        rw [hprev]
        exact hr.2.2.1
      have hle := s.minimal n hn (f n) hr.1 hfree helig
      apply le_antisymm hle
      by_contra h
      have hlt : s.a n < f n := by omega
      have hgcd : 1 < Nat.gcd (f (n-1)) (s.a n) := by
        rw [← hprev]
        exact (sharedPrime_iff_gcd (s.positive (n-1))).mp (s.eligible n hn)
      obtain ⟨i, hi⟩ := hr.2.2.2 ⟨s.a n, hlt⟩ (s.positive n) hgcd
      have he : s.a i.val = s.a n := (ih i.val i.isLt (by omega)).trans hi
      have := s.injective he
      have := i.isLt
      omega
    · have hs : n = 0 ∨ n = 1 := by omega
      rcases hs with hs | hs <;> subst n
      · exact s.seed_zero.trans cert.seed_zero.symm
      · exact s.seed_one.trans cert.seed_one.symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def value (n : ℕ) : ℕ :=
  ([1, 2, 4, 6, 3, 9, 12, 8, 10, 5, 15, 18, 14] : List ℕ)[n]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checked_rows : ∀ n : Fin 13, 2 ≤ n.val → GreedyRow value n.val := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem certified : CertifiedPrefix value 13 := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn hN
  exact checked_rows ⟨n, hN⟩ hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem first_thirteen (s : GreedySeq) {n : ℕ} (hn : n < 13) : s.a n = value n :=
  certified.agrees s n hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem actualA_first_thirteen {n : ℕ} (hn : n < 13) : actualA n = value n :=
  first_thirteen canonical hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- A computable prefix set used only after the canonical bridge is proved. -/
def usedSet (t : ℕ) : Finset ℕ := (Finset.range (t+1)).image value

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def frontierValue (t : ℕ) : ℕ :=
  ([2, 4, 6, 8, 8, 8, 8, 10, 14, 14, 14, 14, 16] : List ℕ)[t]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def FrontierRow (t : ℕ) : Prop :=
  0 < frontierValue t ∧ 2 ∣ frontierValue t ∧ frontierValue t ∉ usedSet t ∧
    ∀ m : Fin (frontierValue t), 0 < m.val → 2 ∣ m.val → m.val ∈ usedSet t

instance (t : ℕ) : Decidable (FrontierRow t) := by
  unfold FrontierRow
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checked_frontiers : ∀ t : Fin 13, FrontierRow t.val := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem usedSet_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    (Finset.range (t+1)).image s.a = usedSet t := by
  unfold usedSet
  apply Finset.image_congr
  intro i hi
  exact first_thirteen s (by have := Finset.mem_range.mp hi; omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem usedBefore_iff_mem (s : GreedySeq) {t m : ℕ} (ht : t < 13) :
    UsedBefore s.a (t+1) m ↔ m ∈ usedSet t := by
  rw [← usedSet_eq s ht]
  simp only [UsedBefore, Finset.mem_image, Finset.mem_range]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem frontier_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    frontier s t = frontierValue t := by
  have hr := checked_frontiers ⟨t, ht⟩
  have hle := frontier_le s t (frontierValue t) hr.1 hr.2.1
    (fun hu => hr.2.2.1 ((usedBefore_iff_mem s ht).mp hu))
  apply le_antisymm hle
  by_contra h
  have hlt : frontier s t < frontierValue t := by omega
  have hp := frontier_spec s t
  have hmem := hr.2.2.2 ⟨frontier s t, hlt⟩ hp.1 hp.2.1
  exact hp.2.2 ((usedBefore_iff_mem s ht).mpr hmem)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def earlyCountValue (t : ℕ) : ℕ :=
  ((usedSet t).filter (fun w => 2 ∣ w ∧ frontierValue t < w)).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem earlyEvenCount_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    earlyEvenCount s t = earlyCountValue t := by
  unfold earlyEvenCount earlyCountValue
  rw [usedSet_eq s ht, frontier_eq s ht]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checked_early_base : ∀ t : Fin 10, earlyCountValue t.val ≤ 1 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The actual canonical count satisfies the requested zero-based cutoff `t ≤ 9`.
This also contains the manuscript's one-based cutoff `t ≤ 9`. -/
theorem earlyEvenBase : ∀ t, t ≤ 9 → earlyEvenCount canonical t ≤ 1 := by
  intro t ht
  rw [earlyEvenCount_eq canonical (by omega : t < 13)]
  exact checked_early_base ⟨t, by omega⟩

end FiniteBase

end EKG

end

section

-- Adapted source: EKG.EarlyEvens.

namespace EKG

theorem frontier_ge_fourteen (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    14 ≤ frontier s t := by
  have h := frontier_monotone s ht
  rw [FiniteBase.frontier_eq s (t := 8) (by omega)] at h
  exact h

theorem prime_up_at_least_five (s : GreedySeq) {t i : ℕ} (ht : 8 ≤ t)
    (hi : i ∈ primeUps s t) : 5 ≤ s.a i := by
  classical
  obtain ⟨_, hp, _, hu⟩ := Finset.mem_filter.mp hi
  have he := frontier_ge_fourteen s ht
  have hp2 := hp.two_le
  by_contra h
  have hc : s.a i = 2 ∨ s.a i = 3 ∨ s.a i = 4 := by omega
  rcases hc with hc | hc | hc
  · have hi1 : i = 1 := s.injective (hc.trans s.seed_one.symm)
    have hv : s.a 2 = 4 := FiniteBase.first_thirteen s (by omega)
    rw [hi1] at hu
    change frontier s t ≤ s.a 2 at hu
    omega
  · have hv : s.a 4 = 3 := FiniteBase.first_thirteen s (by omega)
    have hi4 : i = 4 := s.injective (hc.trans hv.symm)
    have hv' : s.a 5 = 9 := FiniteBase.first_thirteen s (by omega)
    rw [hi4] at hu
    change frontier s t ≤ s.a 5 at hu
    omega
  · rw [hc] at hp
    exact (by decide : ¬ Nat.Prime 4) hp

/-- A prime occurrence is precisely the successor of its first introduction.
This statement uses no assumption about the multiplier of that introduction. -/
theorem prime_occurrence_backlink (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ NewPrimeAt s (i-1) p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hi : n+1 = i := s.injective ((firstMultiple_next_prime s hn hp2).trans heq.symm)
  have hni := newPrime_index s hn hp2
  have hback : i-1 = n := by omega
  exact ⟨by omega, by rwa [hback]⟩

/-- Explicit structural interface, not an axiom. It is discharged using
`primeIntroductionPattern` in `EKG.VerifiedCounts`. -/
def PrimePatternForCounts (s : GreedySeq) : Prop :=
  ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p

/-- Lemma EE with an explicit structural input. `EKG.VerifiedCounts` supplies
the proved pattern and exports the unconditional recurrence and bound. -/
theorem early_even_recurrence_of_prime_pattern (s : GreedySeq)
    (hpattern : PrimePatternForCounts s) {t : ℕ} (ht : 10 ≤ t) :
    earlyEvenCount s t ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) +
      6 + 48 * ((4 * priorPeak (earlyEvenCount s) t + 3) / 210 + 1) := by
  classical
  let Q := unpairedPrimeUps s t
  let R := Q.filter (fun i => i+1 < t)
  let K := priorPeak (earlyEvenCount s) t
  have hprime : ∀ i ∈ R, (s.a i).Prime := by
    intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2.1
  have hnear : ∀ i ∈ R, 2*s.a i < frontier s t ∧
      frontier s t < 2*s.a i + 8*K + 8 := by
    intro i hi
    obtain ⟨hQ, hit⟩ := Finset.mem_filter.mp hi
    have hup := (Finset.mem_sdiff.mp hQ).1
    have hp := (Finset.mem_filter.mp hup).2.1
    have hp5 := prime_up_at_least_five s (by omega) hup
    have hp2 : s.a i ≠ 2 := by omega
    obtain ⟨hii, hnew⟩ := prime_occurrence_backlink s hp hp2 rfl
    have hfirst := hpattern (i-1) (s.a i) hnew hp2
    have htick := firstMultiple_next_three_of_twice s hnew hp2 hfirst
    have hbefore := firstMultiple_frontier_of_twice s hnew hp2 hfirst
    have h1 : i-1+2 = i+1 := by omega
    have h2 : i-1-1 = i-2 := by omega
    have hodd : ¬ 2 ∣ 3*s.a i := by
      apply Nat.prime_two.not_dvd_mul (by decide : ¬ 2 ∣ 3)
      intro hd
      exact hp2 ((hp.dvd_iff_eq (by omega : 2 ≠ 1)).mp hd)
    apply unpaired_tick_near_frontier s hQ hit hii rfl hfirst
      (by rwa [h1] at htick) hodd (by rwa [h2] at hbefore)
  have hRcard := nearby_prime_family_bound s (frontier s t) K R
    (frontier_spec s t).2.1 hprime hnear
  have hQcard : Q.card ≤ R.card+1 := by
    have hsub : Q ⊆ insert (t-1) R := by
      intro i hi
      by_cases hit : i+1 < t
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, hit⟩))
      · have hir := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
        have hi' : i = t-1 := by have := Finset.mem_range.mp hir; omega
        exact Finset.mem_insert.mpr (Or.inl hi')
    have hc := Finset.card_le_card hsub
    have hd := Finset.card_insert_le (t-1) R
    omega
  have hcancel := earlyEvenCount_le_unpaired s t (by omega)
  dsimp [Q, K] at *
  omega

theorem early_even_bound_of_prime_pattern
    (hpattern : PrimePatternForCounts canonical) : ∀ t,
    earlyEvenCount canonical t ≤
      12 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 720 := by
  apply bootstrap_from_counting_recurrence
  · exact frontier_prime_count_monotone canonical
  · exact FiniteBase.earlyEvenBase
  · intro t ht
    exact early_even_recurrence_of_prime_pattern canonical hpattern ht

end EKG

end

section

-- Adapted source: EKG.PrimeStructurePermutation.

/-! Unconditional global consequences of prime introduction. In particular,
the EKG sequence is a permutation of the positive integers, without assuming
the 2p,p,3p pattern. -/
namespace EKG

theorem every_positive_divisor_has_multiple (s : GreedySeq) {d : ℕ}
    (hd : 0 < d) : ∃ n, d ∣ s.a n := by
  obtain ⟨p, hpd, hp⟩ := Nat.exists_infinite_primes (d+3)
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  obtain ⟨i, _, hi⟩ := smaller_divisor_seen s hn (by omega) hd (by omega)
  exact ⟨i, hi⟩

theorem multiples_unbounded (s : GreedySeq) {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ∃ n, d ∣ s.a n ∧ M < s.a n := by
  obtain ⟨n, hn⟩ := every_positive_divisor_has_multiple s
    (Nat.mul_pos hd (by omega : 0 < M+1))
  have hlo := Nat.le_of_dvd (s.positive n) hn
  refine ⟨n, dvd_trans (Nat.dvd_mul_right d (M+1)) hn, ?_⟩
  nlinarith

theorem every_positive_occurs (s : GreedySeq) {m : ℕ} (hm : 0 < m) :
    ∃ n, s.a n = m := by
  classical
  by_cases hm1 : m = 1
  · exact ⟨0, s.seed_zero.trans hm1.symm⟩
  by_contra hnone
  have hfree : ∀ n, ¬ UsedBefore s.a n m := by
    rintro n ⟨i, _, hi⟩
    exact hnone ⟨i, hi⟩
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  let D := {n : ℕ // m ∣ s.a n}
  have hnext : ∀ n : D, s.a (n.val+1) ≤ m := by
    intro n
    have hn : 1 ≤ n.val := by
      by_contra hn
      have hn0 : n.val = 0 := by omega
      have hd := n.property
      rw [hn0, s.seed_zero] at hd
      have := Nat.le_of_dvd (by omega : 0 < 1) hd
      omega
    apply s.minimal (n.val+1) (by omega) m hm (hfree _)
    have he : n.val+1-1 = n.val := by omega
    rw [he]
    exact ⟨p, hp, dvd_trans hpm n.property, hpm⟩
  let f : D → Fin (m+1) := fun n => ⟨s.a (n.val+1), by have := hnext n; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : s.a (i.val+1) = s.a (j.val+1) := congrArg Fin.val hij
    have he' := s.injective he
    apply Subtype.ext
    omega
  haveI : Finite D := Finite.of_injective f hf
  letI : Fintype D := Fintype.ofFinite D
  let M := Finset.univ.sup (fun n : D => s.a n.val)
  obtain ⟨n, hdiv, hlarge⟩ := multiples_unbounded s hm M
  have hbound : s.a n ≤ M :=
    Finset.le_sup (f := fun n : D => s.a n.val) (Finset.mem_univ (⟨n, hdiv⟩ : D))
  omega

theorem positive_occurs_unique (s : GreedySeq) {m : ℕ} (hm : 0 < m) :
    ∃! n, s.a n = m := by
  obtain ⟨n, hn⟩ := every_positive_occurs s hm
  exact ⟨n, hn, fun i hi => s.injective (hi.trans hn.symm)⟩

theorem actualA_positive_occurs_unique {m : ℕ} (hm : 0 < m) :
    ∃! n, actualA n = m := positive_occurs_unique canonical hm

end EKG

end

section

-- Adapted source: EKG.PrimeStructureLarge.

namespace EKG

theorem primeStructure_prime_Ioc_card (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card =
      Nat.primeCounting b - Nat.primeCounting a := by
  classical
  let A := (Finset.range (a+1)).filter Nat.Prime
  let B := (Finset.Ioc a b).filter Nat.Prime
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have ha := Finset.mem_range.mp (Finset.mem_filter.mp hxA).1
    have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxB).1).1
    omega
  have hun : A ∪ B = (Finset.range (b+1)).filter Nat.Prime := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc]
    constructor
    · rintro (⟨hx, hprime⟩ | ⟨⟨ha, hb⟩, hprime⟩)
      · exact ⟨by omega, hprime⟩
      · exact ⟨by omega, hprime⟩
    · rintro ⟨hx, hprime⟩
      by_cases ha : x ≤ a
      · exact Or.inl ⟨by omega, hprime⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hprime⟩
  have hc := Finset.card_union_of_disjoint hdis
  rw [hun] at hc
  have hA : A.card = Nat.primeCounting a := by
    exact (Nat.count_eq_card_filter_range Nat.Prime (a+1)).symm
  have hB : ((Finset.range (b+1)).filter Nat.Prime).card = Nat.primeCounting b := by
    exact (Nat.count_eq_card_filter_range Nat.Prime (b+1)).symm
  rw [hA, hB] at hc
  change B.card = _
  omega

theorem primeStructure_prime_Ioc_sieve (a b : ℕ) (hab : a ≤ b) :
    Nat.primeCounting b - Nat.primeCounting a ≤ 48*((b-a)/210+1)+4 := by
  rw [← primeStructure_prime_Ioc_card a b hab]
  have he : Finset.Ioc a b = Finset.Ico (a+1) (a+1+(b-a)) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [he]
  exact prime_interval_sieve (a+1) (b-a)

theorem primeStructure_sqrt_bound {p : ℕ} (hp : 4096 ≤ p) :
    32 * Nat.sqrt (2*p) ≤ p := by
  have hs := Nat.sqrt_le (2*p)
  by_contra hnot
  have hlt : p < 32 * Nat.sqrt (2*p) := by omega
  have hsq := Nat.mul_self_lt_mul_self hlt
  have hlarge : 4096*p ≤ p*p := Nat.mul_le_mul_right p hp
  nlinarith

/-- A purely arithmetic closing inequality, valid for every p >= 4096.
It uses the proved modulus-210 sieve, not an analytic prime estimate. -/
theorem primeStructure_large_count {p : ℕ} (hp : 4096 ≤ p) :
    Nat.primeCounting (Nat.sqrt (2*p)) +
      (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) <
      (p-1)/2 - p/3 + 1 := by
  have hs := primeStructure_sqrt_bound hp
  have hcount : Nat.primeCounting (Nat.sqrt (2*p)) ≤ Nat.sqrt (2*p)+1 := by
    exact Nat.count_le Nat.Prime
  have hint := primeStructure_prime_Ioc_sieve (2*p/3) (p-1) (by omega)
  omega

end EKG

end

section

-- Adapted source: EKG.PrimeStructureObstruction.

namespace EKG

/-- The global structural input, with the seed prime 2 explicitly excluded. -/
def PrimeIntroductionPattern (s : GreedySeq) : Prop :=
  ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p

theorem primeStructure_term_two (s : GreedySeq) : s.a 2 = 4 := by
  have hfree : ¬ UsedBefore s.a 2 (2*2) := by
    rintro ⟨i, hi, he⟩
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with hc | hc <;> subst i
    · rw [s.seed_zero] at he; omega
    · rw [s.seed_one] at he; omega
  have hsmall : ∀ j, 0 < j → j < 2 → UsedBefore s.a 2 (j*2) := by
    intro j hj hj2
    have : j = 1 := by omega
    subst j
    exact ⟨1, by omega, by simpa using s.seed_one⟩
  exact after_prime_eq_multiple s (t := 1) (by omega) Nat.prime_two
    s.seed_one (by omega : 0 < 2) hfree hsmall

/-- Under the induction hypothesis for smaller primes, every prime-base
upcrossing of 2p is a tick r -> 3r with 2p/3 < r < p. -/
theorem prime_upcrossing_before_introduction (s : GreedySeq) {n p i : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2)
    (ih : ∀ m r, r < p → NewPrimeAt s m r → r ≠ 2 → s.a m = 2*r)
    (hi : i < n) (hprime : (s.a i).Prime)
    (hcross : s.a i < 2*p ∧ 2*p ≤ s.a (i+1)) :
    2*p/3 < s.a i ∧ s.a i < p := by
  have hp3 : 3 ≤ p := by have := h.1.two_le; omega
  have hrp : s.a i < p := prior_prime_lt s h hp2 hi hprime (dvd_refl _)
  have hr2 : s.a i ≠ 2 := by
    intro he
    have hii : i = 1 := s.injective (he.trans s.seed_one.symm)
    have hnext := primeStructure_term_two s
    rw [hii, hnext] at hcross
    omega
  obtain ⟨hi3, hnew⟩ := primeOccurrenceIntro s hprime hr2 rfl
  have heq := ih (i-1) (s.a i) hrp hnew hr2
  have htick := firstMultiple_next_three_of_twice s hnew hr2 heq
  have he : i-1+2 = i+1 := by omega
  rw [he] at htick
  have hlt : 2*p < 3*s.a i := by
    by_cases hii : i+1 < n
    · have hne : s.a (i+1) ≠ 2*p := by
        intro he'
        apply h.2.2 (i+1) hii
        rw [he']
        exact Nat.dvd_mul_left p 2
      rw [htick] at hcross hne
      omega
    · have hii : i+1 = n := by omega
      have hnewdiv := h.2.1
      rw [← hii, htick] at hnewdiv
      rcases h.1.dvd_mul.mp hnewdiv with hpdiv | hpdiv
      · have := Nat.le_of_dvd (by omega : 0 < 3) hpdiv
        have : p = 3 := by omega
        have := hprime.two_le
        omega
      · have := Nat.le_of_dvd (s.positive i) hpdiv
        omega
  exact ⟨by omega, hrp⟩

/-- Actual crossing obstruction for a bad first introduction. The only
induction hypothesis concerns smaller primes. No crossing counts or greedy
properties are postulated. -/
theorem bad_introduction_count_obstruction (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hbad : s.a n ≠ 2*p)
    (ih : ∀ m r, r < p → NewPrimeAt s m r → r ≠ 2 → s.a m = 2*r) :
    (p-1)/2 - p/3 + 1 ≤ Nat.primeCounting (Nat.sqrt (2*p)) +
      (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) := by
  classical
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  have hn := newPrime_index s h hp2
  have hp0 := h.1.pos
  have hp3 : 3 ≤ p := by have := h.1.two_le; omega
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    by_contra hnot
    have : q = 2 := by omega
    exact hbad (by simpa [this] using heq)
  have hbig : 2*p < s.a n := by rw [heq]; nlinarith
  let J := Finset.Ioc (p/3) ((p-1)/2)
  let D := (Finset.range n).filter (fun i => 2*p ≤ s.a i ∧ s.a (i+1) < 2*p)
  have hused : ∀ j ∈ J, ∃ i < n, s.a i = 2*q*j := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hj
    have hj0 : 0 < j := by omega
    have h2j : 2*j < p := by omega
    have hu := lower_multiple_used s h hp2 hq hqb heq (by omega : 0 < 2*j) h2j
    simpa [UsedBefore, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hu
  let pos : ℕ → ℕ := fun j => if hj : j ∈ J then Classical.choose (hused j hj) else 0
  have hpos : ∀ j (hj : j ∈ J), pos j < n ∧ s.a (pos j) = 2*q*j := by
    intro j hj
    simp only [pos, dif_pos hj]
    exact Classical.choose_spec (hused j hj)
  have hJle : J.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn pos
    · intro j hj
      have hv := hpos j hj
      obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hj
      have h3j : p < 3*j := by omega
      have hqj : 3*j ≤ q*j := Nat.mul_le_mul_right j hq3
      have habove : 2*p < s.a (pos j) := by rw [hv.2]; nlinarith
      have hi1 : 1 ≤ pos j := by
        by_contra hnot
        have hz : pos j = 0 := by omega
        rw [hz, s.seed_zero] at habove
        omega
      have hfree : ¬ UsedBefore s.a (pos j+1) (2*p) := by
        rintro ⟨i, hi, hei⟩
        apply h.2.2 i (by omega)
        rw [hei]
        exact Nat.dvd_mul_left p 2
      have hnext : s.a (pos j+1) ≤ 2*p := by
        apply s.minimal (pos j+1) (by omega) (2*p) (by omega) hfree
        have he : pos j+1-1 = pos j := by omega
        rw [he, hv.2]
        exact ⟨2, Nat.prime_two, ⟨q*j, by ring⟩, Nat.dvd_mul_right 2 p⟩
      have hne : s.a (pos j+1) ≠ 2*p := by
        intro he
        by_cases hil : pos j+1 < n
        · apply h.2.2 (pos j+1) hil
          rw [he]
          exact Nat.dvd_mul_left p 2
        · have hie : pos j+1 = n := by omega
          rw [hie] at he
          exact hbad he
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.1, by omega⟩
    · intro j hj k hk he
      have hjv := (hpos j hj).2
      have hkv := (hpos k hk).2
      rw [he] at hjv
      nlinarith
  let U := (Finset.range n).filter (fun i => s.a i < 2*p ∧ 2*p ≤ s.a (i+1))
  let P := U.filter (fun i => (s.a i).Prime)
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let R := (Finset.Ioc (2*p/3) (p-1)).filter Nat.Prime
  have hCle : C.card ≤ Nat.primeCounting (Nat.sqrt (2*p)) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      have hui := (Finset.mem_filter.mp hi).1
      have hcross := (Finset.mem_filter.mp hui).2
      have hi0 : i ≠ 0 := by
        intro he
        rw [he, s.seed_one] at hcross
        omega
      have hne1 : s.a i ≠ 1 := by
        intro he
        exact hi0 (s.injective (he.trans s.seed_zero.symm))
      have hpos := s.positive i
      exact ⟨by omega, (Finset.mem_filter.mp hi).2⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hPle : P.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn s.a
    · intro i hi
      have hui := (Finset.mem_filter.mp hi).1
      have hil := Finset.mem_range.mp (Finset.mem_filter.mp hui).1
      have hprime := (Finset.mem_filter.mp hi).2
      have hcross := (Finset.mem_filter.mp hui).2
      have hrange := prime_upcrossing_before_introduction s h hp2 ih hil hprime hcross
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrange.1, by omega⟩, hprime⟩
    · intro i _ j _ he
      exact s.injective he
  have hpartition : P.card + C.card = U.card := Finset.card_filter_add_card_filter_not _
  have hU : U.card = upCount s.a (2*p) n := (upCount_eq_card s.a (2*p) n).symm
  have hD : D.card = downCount s.a (2*p) n := (downCount_eq_card s.a (2*p) n).symm
  have hbal := crossing_balance s.a (2*p) n
  have hz : above s.a (2*p) 0 = 0 := by simp [above, s.seed_zero]; omega
  have hnabove : above s.a (2*p) n = 1 := by simp [above, Nat.le_of_lt hbig]
  rw [hz, hnabove] at hbal
  have hJ : J.card = (p-1)/2 - p/3 := by simp [J]
  have hR : R.card = Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3) :=
    primeStructure_prime_Ioc_card _ _ (by omega)
  omega

end EKG

end

section

-- Adapted source: EKG.PrimePatternBase.


namespace EKG
namespace PrimePatternBase

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The first 82 terms, with zero-based indices. The list is certified below
against every smaller candidate in the gcd greedy rule. -/
def value (n : ℕ) : ℕ :=
  ([1, 2, 4, 6, 3, 9, 12, 8, 10, 5, 15, 18, 14, 7, 21, 24,
    16, 20, 22, 11, 33, 27, 30, 25, 35, 28, 26, 13, 39, 36, 32,
    34, 17, 51, 42, 38, 19, 57, 45, 40, 44, 46, 23, 69, 48, 50,
    52, 54, 56, 49, 63, 60, 55, 65, 70, 58, 29, 87, 66, 62, 31,
    93, 72, 64, 68, 74, 37, 111, 75, 78, 76, 80, 82, 41, 123,
    81, 84, 77, 88, 86, 43, 129] : List ℕ)[n]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_rows : ∀ n : Fin 82,
    2 ≤ n.val → FiniteBase.GreedyRow value n.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified : FiniteBase.CertifiedPrefix value 82 := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn hN
  exact checked_rows ⟨n, hN⟩ hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_eighty_two (s : GreedySeq) {n : ℕ} (hn : n < 82) :
    s.a n = value n := certified.agrees s n hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A bounded certificate of all odd-prime triples needed for the finite base.
The bound on `i` also puts both following terms inside the certified prefix. -/
theorem checked_triples : ∀ p : Fin 44, p.val.Prime → p.val ≠ 2 →
    ∃ i : Fin 80, value i.val = 2*p.val ∧
      value (i.val+1) = p.val ∧ value (i.val+2) = 3*p.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_prime_triple (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    ∃ i : ℕ, i < 80 ∧ s.a i = 2*p ∧ s.a (i+1) = p ∧ s.a (i+2) = 3*p := by
  obtain ⟨i, hfirst, hsecond, hthird⟩ :=
    checked_triples ⟨p, by omega⟩ hp hp2
  refine ⟨i.val, i.isLt, ?_, ?_, ?_⟩
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hfirst
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hsecond
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hthird

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Injectivity identifies the checked prime occurrence with the term after
an arbitrary first introduction, so no bound on the given index is assumed. -/
theorem firstMultiple_eq_twice (s : GreedySeq) {n p : ℕ}
    (hnew : NewPrimeAt s n p) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    s.a n = 2*p := by
  obtain ⟨i, _, hfirst, hsecond, _⟩ := small_prime_triple s hnew.1 hp43 hp2
  have he := s.injective ((firstMultiple_next_prime s hnew hp2).trans hsecond.symm)
  have hni : n = i := by omega
  simpa [hni] using hfirst

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_prime_introduction (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    ∃ i : ℕ, i < 80 ∧ NewPrimeAt s i p ∧
      s.a i = 2*p ∧ s.a (i+1) = p ∧ s.a (i+2) = 3*p := by
  obtain ⟨i, hi, hfirst, hsecond, hthird⟩ := small_prime_triple s hp hp43 hp2
  have hnew := (primeOccurrenceIntro s hp hp2 hsecond).2
  refine ⟨i, hi, ?_, hfirst, hsecond, hthird⟩
  simpa using hnew

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem introduction_triple (s : GreedySeq) {n p : ℕ}
    (hnew : NewPrimeAt s n p) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    s.a n = 2*p ∧ s.a (n+1) = p ∧ s.a (n+2) = 3*p := by
  obtain ⟨i, _, hfirst, hsecond, hthird⟩ := small_prime_triple s hnew.1 hp43 hp2
  have he := s.injective ((firstMultiple_next_prime s hnew hp2).trans hsecond.symm)
  have hni : n = i := by omega
  simpa [hni] using And.intro hfirst (And.intro hsecond hthird)

end PrimePatternBase
end EKG

end

section

-- Adapted source: EKG.PatternCount.


namespace EKG
namespace PatternCount

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The number of integers strictly between p/3 and p/2 for an odd prime p. -/
def D (p : ℕ) : ℕ := (p-1)/2 - p/3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Composite-base and prime-base upward-crossing labels. Natural square root
is the floor of the real square root, and primeCounting includes its endpoint. -/
def U (p : ℕ) : ℕ :=
  Nat.primeCounting (Nat.sqrt (2*p)) +
    (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- For the relevant primes the grouped subtraction equals the manuscript's
sum followed by subtraction; no natural-number truncation changes the value. -/
theorem U_eq_sum_sub {p : ℕ} (hp : 3 ≤ p) :
    U p = Nat.primeCounting (Nat.sqrt (2*p)) + Nat.primeCounting (p-1) -
      Nat.primeCounting (2*p/3) := by
  have hle : 2*p/3 ≤ p-1 := by omega
  unfold U
  exact (Nat.add_sub_assoc (Nat.monotone_primeCounting hle) _).symm

/- Derived-source change: the upstream native-evaluation proof of
`checked_finite` is replaced by an ordinary kernel proof. This file is
generated deterministically by scripts/generate-pattern-count.py. Its private
support proves a square-root primality decision procedure, validates every
successor of a balanced count table in 64-value blocks, and proves the table
equal to Nat.primeCounting by induction. The final finite inequality is also
checked in 64-value blocks. Nat.Prime, Nat.primeCounting, D, U, and every
upstream theorem statement remain unchanged. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_iff_sqrt_fin (n : ℕ) :
    n.Prime ↔ 2 ≤ n ∧
      ∀ d : Fin (Nat.sqrt n + 1), 2 ≤ d.val → ¬ d.val ∣ n := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, hdiv⟩
    refine ⟨h2, ?_⟩
    intro d hd
    exact hdiv d.val hd (Nat.lt_succ_iff.mp d.isLt)
  · rintro ⟨h2, hdiv⟩
    refine ⟨h2, ?_⟩
    intro d hd hds
    exact hdiv ⟨d, Nat.lt_succ_iff.mpr hds⟩ hd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The proved square-root decision procedure uses ordinary kernel reduction. -/
private def sqrtDecidablePrime (n : ℕ) : Decidable n.Prime :=
  decidable_of_iff' _ (prime_iff_sqrt_fin n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem primeCounting_eq_fast (n : ℕ) :
    Nat.primeCounting n = @Nat.count Nat.Prime sqrtDecidablePrime (n+1) := by
  have heq : Nat.decidablePrime = sqrtDecidablePrime := by
    funext n
    exact Subsingleton.elim _ _
  change @Nat.count Nat.Prime Nat.decidablePrime (n+1) = _
  rw [heq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The explicit instance prevents recurrence checks from using the default
trial-division procedure embedded in an ordinary proposition-level if. -/
private def fastPrimeFlag (n : ℕ) : ℕ :=
  @ite ℕ n.Prime (sqrtDecidablePrime n) 1 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fastPrimeFlag_eq (n : ℕ) :
    fastPrimeFlag n = if n.Prime then 1 else 0 := by
  have heq : sqrtDecidablePrime n = Nat.decidablePrime n :=
    Subsingleton.elim _ _
  unfold fastPrimeFlag
  rw [heq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Untrusted finite data, indexed by a balanced tree of thresholds.
Only pc_correct below connects this table to mathematical prime counting. -/
private def pc (n : ℕ) : ℕ :=
  if n < 1831 then
    if n < 811 then
      if n < 349 then
        if n < 149 then
          if n < 59 then
            if n < 19 then
              if n < 7 then
                if n < 3 then
                  if n < 2 then
                    0
                  else
                    1
                else
                  if n < 5 then
                    2
                  else
                    3
              else
                if n < 13 then
                  if n < 11 then
                    4
                  else
                    5
                else
                  if n < 17 then
                    6
                  else
                    7
            else
              if n < 37 then
                if n < 29 then
                  if n < 23 then
                    8
                  else
                    9
                else
                  if n < 31 then
                    10
                  else
                    11
              else
                if n < 43 then
                  if n < 41 then
                    12
                  else
                    13
                else
                  if n < 47 then
                    14
                  else
                    if n < 53 then
                      15
                    else
                      16
          else
            if n < 101 then
              if n < 73 then
                if n < 67 then
                  if n < 61 then
                    17
                  else
                    18
                else
                  if n < 71 then
                    19
                  else
                    20
              else
                if n < 83 then
                  if n < 79 then
                    21
                  else
                    22
                else
                  if n < 89 then
                    23
                  else
                    if n < 97 then
                      24
                    else
                      25
            else
              if n < 113 then
                if n < 107 then
                  if n < 103 then
                    26
                  else
                    27
                else
                  if n < 109 then
                    28
                  else
                    29
              else
                if n < 131 then
                  if n < 127 then
                    30
                  else
                    31
                else
                  if n < 137 then
                    32
                  else
                    if n < 139 then
                      33
                    else
                      34
        else
          if n < 239 then
            if n < 191 then
              if n < 167 then
                if n < 157 then
                  if n < 151 then
                    35
                  else
                    36
                else
                  if n < 163 then
                    37
                  else
                    38
              else
                if n < 179 then
                  if n < 173 then
                    39
                  else
                    40
                else
                  if n < 181 then
                    41
                  else
                    42
            else
              if n < 211 then
                if n < 197 then
                  if n < 193 then
                    43
                  else
                    44
                else
                  if n < 199 then
                    45
                  else
                    46
              else
                if n < 227 then
                  if n < 223 then
                    47
                  else
                    48
                else
                  if n < 229 then
                    49
                  else
                    if n < 233 then
                      50
                    else
                      51
          else
            if n < 283 then
              if n < 263 then
                if n < 251 then
                  if n < 241 then
                    52
                  else
                    53
                else
                  if n < 257 then
                    54
                  else
                    55
              else
                if n < 271 then
                  if n < 269 then
                    56
                  else
                    57
                else
                  if n < 277 then
                    58
                  else
                    if n < 281 then
                      59
                    else
                      60
            else
              if n < 313 then
                if n < 307 then
                  if n < 293 then
                    61
                  else
                    62
                else
                  if n < 311 then
                    63
                  else
                    64
              else
                if n < 331 then
                  if n < 317 then
                    65
                  else
                    66
                else
                  if n < 337 then
                    67
                  else
                    if n < 347 then
                      68
                    else
                      69
      else
        if n < 571 then
          if n < 449 then
            if n < 397 then
              if n < 373 then
                if n < 359 then
                  if n < 353 then
                    70
                  else
                    71
                else
                  if n < 367 then
                    72
                  else
                    73
              else
                if n < 383 then
                  if n < 379 then
                    74
                  else
                    75
                else
                  if n < 389 then
                    76
                  else
                    77
            else
              if n < 421 then
                if n < 409 then
                  if n < 401 then
                    78
                  else
                    79
                else
                  if n < 419 then
                    80
                  else
                    81
              else
                if n < 433 then
                  if n < 431 then
                    82
                  else
                    83
                else
                  if n < 439 then
                    84
                  else
                    if n < 443 then
                      85
                    else
                      86
          else
            if n < 503 then
              if n < 467 then
                if n < 461 then
                  if n < 457 then
                    87
                  else
                    88
                else
                  if n < 463 then
                    89
                  else
                    90
              else
                if n < 487 then
                  if n < 479 then
                    91
                  else
                    92
                else
                  if n < 491 then
                    93
                  else
                    if n < 499 then
                      94
                    else
                      95
            else
              if n < 541 then
                if n < 521 then
                  if n < 509 then
                    96
                  else
                    97
                else
                  if n < 523 then
                    98
                  else
                    99
              else
                if n < 557 then
                  if n < 547 then
                    100
                  else
                    101
                else
                  if n < 563 then
                    102
                  else
                    if n < 569 then
                      103
                    else
                      104
        else
          if n < 677 then
            if n < 619 then
              if n < 599 then
                if n < 587 then
                  if n < 577 then
                    105
                  else
                    106
                else
                  if n < 593 then
                    107
                  else
                    108
              else
                if n < 607 then
                  if n < 601 then
                    109
                  else
                    110
                else
                  if n < 613 then
                    111
                  else
                    if n < 617 then
                      112
                    else
                      113
            else
              if n < 647 then
                if n < 641 then
                  if n < 631 then
                    114
                  else
                    115
                else
                  if n < 643 then
                    116
                  else
                    117
              else
                if n < 659 then
                  if n < 653 then
                    118
                  else
                    119
                else
                  if n < 661 then
                    120
                  else
                    if n < 673 then
                      121
                    else
                      122
          else
            if n < 743 then
              if n < 709 then
                if n < 691 then
                  if n < 683 then
                    123
                  else
                    124
                else
                  if n < 701 then
                    125
                  else
                    126
              else
                if n < 727 then
                  if n < 719 then
                    127
                  else
                    128
                else
                  if n < 733 then
                    129
                  else
                    if n < 739 then
                      130
                    else
                      131
            else
              if n < 769 then
                if n < 757 then
                  if n < 751 then
                    132
                  else
                    133
                else
                  if n < 761 then
                    134
                  else
                    135
              else
                if n < 787 then
                  if n < 773 then
                    136
                  else
                    137
                else
                  if n < 797 then
                    138
                  else
                    if n < 809 then
                      139
                    else
                      140
    else
      if n < 1297 then
        if n < 1049 then
          if n < 929 then
            if n < 859 then
              if n < 829 then
                if n < 823 then
                  if n < 821 then
                    141
                  else
                    142
                else
                  if n < 827 then
                    143
                  else
                    144
              else
                if n < 853 then
                  if n < 839 then
                    145
                  else
                    146
                else
                  if n < 857 then
                    147
                  else
                    148
            else
              if n < 883 then
                if n < 877 then
                  if n < 863 then
                    149
                  else
                    150
                else
                  if n < 881 then
                    151
                  else
                    152
              else
                if n < 907 then
                  if n < 887 then
                    153
                  else
                    154
                else
                  if n < 911 then
                    155
                  else
                    if n < 919 then
                      156
                    else
                      157
          else
            if n < 991 then
              if n < 953 then
                if n < 941 then
                  if n < 937 then
                    158
                  else
                    159
                else
                  if n < 947 then
                    160
                  else
                    161
              else
                if n < 971 then
                  if n < 967 then
                    162
                  else
                    163
                else
                  if n < 977 then
                    164
                  else
                    if n < 983 then
                      165
                    else
                      166
            else
              if n < 1019 then
                if n < 1009 then
                  if n < 997 then
                    167
                  else
                    168
                else
                  if n < 1013 then
                    169
                  else
                    170
              else
                if n < 1031 then
                  if n < 1021 then
                    171
                  else
                    172
                else
                  if n < 1033 then
                    173
                  else
                    if n < 1039 then
                      174
                    else
                      175
        else
          if n < 1171 then
            if n < 1097 then
              if n < 1069 then
                if n < 1061 then
                  if n < 1051 then
                    176
                  else
                    177
                else
                  if n < 1063 then
                    178
                  else
                    179
              else
                if n < 1091 then
                  if n < 1087 then
                    180
                  else
                    181
                else
                  if n < 1093 then
                    182
                  else
                    183
            else
              if n < 1123 then
                if n < 1109 then
                  if n < 1103 then
                    184
                  else
                    185
                else
                  if n < 1117 then
                    186
                  else
                    187
              else
                if n < 1151 then
                  if n < 1129 then
                    188
                  else
                    189
                else
                  if n < 1153 then
                    190
                  else
                    if n < 1163 then
                      191
                    else
                      192
          else
            if n < 1231 then
              if n < 1201 then
                if n < 1187 then
                  if n < 1181 then
                    193
                  else
                    194
                else
                  if n < 1193 then
                    195
                  else
                    196
              else
                if n < 1217 then
                  if n < 1213 then
                    197
                  else
                    198
                else
                  if n < 1223 then
                    199
                  else
                    if n < 1229 then
                      200
                    else
                      201
            else
              if n < 1277 then
                if n < 1249 then
                  if n < 1237 then
                    202
                  else
                    203
                else
                  if n < 1259 then
                    204
                  else
                    205
              else
                if n < 1283 then
                  if n < 1279 then
                    206
                  else
                    207
                else
                  if n < 1289 then
                    208
                  else
                    if n < 1291 then
                      209
                    else
                      210
      else
        if n < 1559 then
          if n < 1439 then
            if n < 1367 then
              if n < 1319 then
                if n < 1303 then
                  if n < 1301 then
                    211
                  else
                    212
                else
                  if n < 1307 then
                    213
                  else
                    214
              else
                if n < 1327 then
                  if n < 1321 then
                    215
                  else
                    216
                else
                  if n < 1361 then
                    217
                  else
                    218
            else
              if n < 1409 then
                if n < 1381 then
                  if n < 1373 then
                    219
                  else
                    220
                else
                  if n < 1399 then
                    221
                  else
                    222
              else
                if n < 1427 then
                  if n < 1423 then
                    223
                  else
                    224
                else
                  if n < 1429 then
                    225
                  else
                    if n < 1433 then
                      226
                    else
                      227
          else
            if n < 1489 then
              if n < 1459 then
                if n < 1451 then
                  if n < 1447 then
                    228
                  else
                    229
                else
                  if n < 1453 then
                    230
                  else
                    231
              else
                if n < 1481 then
                  if n < 1471 then
                    232
                  else
                    233
                else
                  if n < 1483 then
                    234
                  else
                    if n < 1487 then
                      235
                    else
                      236
            else
              if n < 1523 then
                if n < 1499 then
                  if n < 1493 then
                    237
                  else
                    238
                else
                  if n < 1511 then
                    239
                  else
                    240
              else
                if n < 1543 then
                  if n < 1531 then
                    241
                  else
                    242
                else
                  if n < 1549 then
                    243
                  else
                    if n < 1553 then
                      244
                    else
                      245
        else
          if n < 1693 then
            if n < 1613 then
              if n < 1583 then
                if n < 1571 then
                  if n < 1567 then
                    246
                  else
                    247
                else
                  if n < 1579 then
                    248
                  else
                    249
              else
                if n < 1601 then
                  if n < 1597 then
                    250
                  else
                    251
                else
                  if n < 1607 then
                    252
                  else
                    if n < 1609 then
                      253
                    else
                      254
            else
              if n < 1637 then
                if n < 1621 then
                  if n < 1619 then
                    255
                  else
                    256
                else
                  if n < 1627 then
                    257
                  else
                    258
              else
                if n < 1663 then
                  if n < 1657 then
                    259
                  else
                    260
                else
                  if n < 1667 then
                    261
                  else
                    if n < 1669 then
                      262
                    else
                      263
          else
            if n < 1753 then
              if n < 1721 then
                if n < 1699 then
                  if n < 1697 then
                    264
                  else
                    265
                else
                  if n < 1709 then
                    266
                  else
                    267
              else
                if n < 1733 then
                  if n < 1723 then
                    268
                  else
                    269
                else
                  if n < 1741 then
                    270
                  else
                    if n < 1747 then
                      271
                    else
                      272
            else
              if n < 1787 then
                if n < 1777 then
                  if n < 1759 then
                    273
                  else
                    274
                else
                  if n < 1783 then
                    275
                  else
                    276
              else
                if n < 1801 then
                  if n < 1789 then
                    277
                  else
                    278
                else
                  if n < 1811 then
                    279
                  else
                    if n < 1823 then
                      280
                    else
                      281
  else
    if n < 2927 then
      if n < 2377 then
        if n < 2099 then
          if n < 1979 then
            if n < 1889 then
              if n < 1871 then
                if n < 1861 then
                  if n < 1847 then
                    282
                  else
                    283
                else
                  if n < 1867 then
                    284
                  else
                    285
              else
                if n < 1877 then
                  if n < 1873 then
                    286
                  else
                    287
                else
                  if n < 1879 then
                    288
                  else
                    289
            else
              if n < 1931 then
                if n < 1907 then
                  if n < 1901 then
                    290
                  else
                    291
                else
                  if n < 1913 then
                    292
                  else
                    293
              else
                if n < 1949 then
                  if n < 1933 then
                    294
                  else
                    295
                else
                  if n < 1951 then
                    296
                  else
                    if n < 1973 then
                      297
                    else
                      298
          else
            if n < 2029 then
              if n < 1999 then
                if n < 1993 then
                  if n < 1987 then
                    299
                  else
                    300
                else
                  if n < 1997 then
                    301
                  else
                    302
              else
                if n < 2011 then
                  if n < 2003 then
                    303
                  else
                    304
                else
                  if n < 2017 then
                    305
                  else
                    if n < 2027 then
                      306
                    else
                      307
            else
              if n < 2069 then
                if n < 2053 then
                  if n < 2039 then
                    308
                  else
                    309
                else
                  if n < 2063 then
                    310
                  else
                    311
              else
                if n < 2083 then
                  if n < 2081 then
                    312
                  else
                    313
                else
                  if n < 2087 then
                    314
                  else
                    if n < 2089 then
                      315
                    else
                      316
        else
          if n < 2243 then
            if n < 2153 then
              if n < 2131 then
                if n < 2113 then
                  if n < 2111 then
                    317
                  else
                    318
                else
                  if n < 2129 then
                    319
                  else
                    320
              else
                if n < 2141 then
                  if n < 2137 then
                    321
                  else
                    322
                else
                  if n < 2143 then
                    323
                  else
                    324
            else
              if n < 2207 then
                if n < 2179 then
                  if n < 2161 then
                    325
                  else
                    326
                else
                  if n < 2203 then
                    327
                  else
                    328
              else
                if n < 2221 then
                  if n < 2213 then
                    329
                  else
                    330
                else
                  if n < 2237 then
                    331
                  else
                    if n < 2239 then
                      332
                    else
                      333
          else
            if n < 2309 then
              if n < 2273 then
                if n < 2267 then
                  if n < 2251 then
                    334
                  else
                    335
                else
                  if n < 2269 then
                    336
                  else
                    337
              else
                if n < 2287 then
                  if n < 2281 then
                    338
                  else
                    339
                else
                  if n < 2293 then
                    340
                  else
                    if n < 2297 then
                      341
                    else
                      342
            else
              if n < 2341 then
                if n < 2333 then
                  if n < 2311 then
                    343
                  else
                    344
                else
                  if n < 2339 then
                    345
                  else
                    346
              else
                if n < 2351 then
                  if n < 2347 then
                    347
                  else
                    348
                else
                  if n < 2357 then
                    349
                  else
                    if n < 2371 then
                      350
                    else
                      351
      else
        if n < 2671 then
          if n < 2521 then
            if n < 2423 then
              if n < 2393 then
                if n < 2383 then
                  if n < 2381 then
                    352
                  else
                    353
                else
                  if n < 2389 then
                    354
                  else
                    355
              else
                if n < 2411 then
                  if n < 2399 then
                    356
                  else
                    357
                else
                  if n < 2417 then
                    358
                  else
                    359
            else
              if n < 2459 then
                if n < 2441 then
                  if n < 2437 then
                    360
                  else
                    361
                else
                  if n < 2447 then
                    362
                  else
                    363
              else
                if n < 2473 then
                  if n < 2467 then
                    364
                  else
                    365
                else
                  if n < 2477 then
                    366
                  else
                    if n < 2503 then
                      367
                    else
                      368
          else
            if n < 2593 then
              if n < 2549 then
                if n < 2539 then
                  if n < 2531 then
                    369
                  else
                    370
                else
                  if n < 2543 then
                    371
                  else
                    372
              else
                if n < 2557 then
                  if n < 2551 then
                    373
                  else
                    374
                else
                  if n < 2579 then
                    375
                  else
                    if n < 2591 then
                      376
                    else
                      377
            else
              if n < 2633 then
                if n < 2617 then
                  if n < 2609 then
                    378
                  else
                    379
                else
                  if n < 2621 then
                    380
                  else
                    381
              else
                if n < 2657 then
                  if n < 2647 then
                    382
                  else
                    383
                else
                  if n < 2659 then
                    384
                  else
                    if n < 2663 then
                      385
                    else
                      386
        else
          if n < 2789 then
            if n < 2713 then
              if n < 2689 then
                if n < 2683 then
                  if n < 2677 then
                    387
                  else
                    388
                else
                  if n < 2687 then
                    389
                  else
                    390
              else
                if n < 2699 then
                  if n < 2693 then
                    391
                  else
                    392
                else
                  if n < 2707 then
                    393
                  else
                    if n < 2711 then
                      394
                    else
                      395
            else
              if n < 2741 then
                if n < 2729 then
                  if n < 2719 then
                    396
                  else
                    397
                else
                  if n < 2731 then
                    398
                  else
                    399
              else
                if n < 2753 then
                  if n < 2749 then
                    400
                  else
                    401
                else
                  if n < 2767 then
                    402
                  else
                    if n < 2777 then
                      403
                    else
                      404
          else
            if n < 2851 then
              if n < 2803 then
                if n < 2797 then
                  if n < 2791 then
                    405
                  else
                    406
                else
                  if n < 2801 then
                    407
                  else
                    408
              else
                if n < 2833 then
                  if n < 2819 then
                    409
                  else
                    410
                else
                  if n < 2837 then
                    411
                  else
                    if n < 2843 then
                      412
                    else
                      413
            else
              if n < 2887 then
                if n < 2861 then
                  if n < 2857 then
                    414
                  else
                    415
                else
                  if n < 2879 then
                    416
                  else
                    417
              else
                if n < 2903 then
                  if n < 2897 then
                    418
                  else
                    419
                else
                  if n < 2909 then
                    420
                  else
                    if n < 2917 then
                      421
                    else
                      422
    else
      if n < 3533 then
        if n < 3251 then
          if n < 3079 then
            if n < 3001 then
              if n < 2963 then
                if n < 2953 then
                  if n < 2939 then
                    423
                  else
                    424
                else
                  if n < 2957 then
                    425
                  else
                    426
              else
                if n < 2971 then
                  if n < 2969 then
                    427
                  else
                    428
                else
                  if n < 2999 then
                    429
                  else
                    430
            else
              if n < 3037 then
                if n < 3019 then
                  if n < 3011 then
                    431
                  else
                    432
                else
                  if n < 3023 then
                    433
                  else
                    434
              else
                if n < 3049 then
                  if n < 3041 then
                    435
                  else
                    436
                else
                  if n < 3061 then
                    437
                  else
                    if n < 3067 then
                      438
                    else
                      439
          else
            if n < 3169 then
              if n < 3119 then
                if n < 3089 then
                  if n < 3083 then
                    440
                  else
                    441
                else
                  if n < 3109 then
                    442
                  else
                    443
              else
                if n < 3137 then
                  if n < 3121 then
                    444
                  else
                    445
                else
                  if n < 3163 then
                    446
                  else
                    if n < 3167 then
                      447
                    else
                      448
            else
              if n < 3203 then
                if n < 3187 then
                  if n < 3181 then
                    449
                  else
                    450
                else
                  if n < 3191 then
                    451
                  else
                    452
              else
                if n < 3217 then
                  if n < 3209 then
                    453
                  else
                    454
                else
                  if n < 3221 then
                    455
                  else
                    if n < 3229 then
                      456
                    else
                      457
        else
          if n < 3373 then
            if n < 3319 then
              if n < 3271 then
                if n < 3257 then
                  if n < 3253 then
                    458
                  else
                    459
                else
                  if n < 3259 then
                    460
                  else
                    461
              else
                if n < 3301 then
                  if n < 3299 then
                    462
                  else
                    463
                else
                  if n < 3307 then
                    464
                  else
                    if n < 3313 then
                      465
                    else
                      466
            else
              if n < 3343 then
                if n < 3329 then
                  if n < 3323 then
                    467
                  else
                    468
                else
                  if n < 3331 then
                    469
                  else
                    470
              else
                if n < 3359 then
                  if n < 3347 then
                    471
                  else
                    472
                else
                  if n < 3361 then
                    473
                  else
                    if n < 3371 then
                      474
                    else
                      475
          else
            if n < 3463 then
              if n < 3413 then
                if n < 3391 then
                  if n < 3389 then
                    476
                  else
                    477
                else
                  if n < 3407 then
                    478
                  else
                    479
              else
                if n < 3449 then
                  if n < 3433 then
                    480
                  else
                    481
                else
                  if n < 3457 then
                    482
                  else
                    if n < 3461 then
                      483
                    else
                      484
            else
              if n < 3499 then
                if n < 3469 then
                  if n < 3467 then
                    485
                  else
                    486
                else
                  if n < 3491 then
                    487
                  else
                    488
              else
                if n < 3517 then
                  if n < 3511 then
                    489
                  else
                    490
                else
                  if n < 3527 then
                    491
                  else
                    if n < 3529 then
                      492
                    else
                      493
      else
        if n < 3803 then
          if n < 3659 then
            if n < 3583 then
              if n < 3557 then
                if n < 3541 then
                  if n < 3539 then
                    494
                  else
                    495
                else
                  if n < 3547 then
                    496
                  else
                    497
              else
                if n < 3571 then
                  if n < 3559 then
                    498
                  else
                    499
                else
                  if n < 3581 then
                    500
                  else
                    501
            else
              if n < 3617 then
                if n < 3607 then
                  if n < 3593 then
                    502
                  else
                    503
                else
                  if n < 3613 then
                    504
                  else
                    505
              else
                if n < 3631 then
                  if n < 3623 then
                    506
                  else
                    507
                else
                  if n < 3637 then
                    508
                  else
                    if n < 3643 then
                      509
                    else
                      510
          else
            if n < 3727 then
              if n < 3691 then
                if n < 3673 then
                  if n < 3671 then
                    511
                  else
                    512
                else
                  if n < 3677 then
                    513
                  else
                    514
              else
                if n < 3701 then
                  if n < 3697 then
                    515
                  else
                    516
                else
                  if n < 3709 then
                    517
                  else
                    if n < 3719 then
                      518
                    else
                      519
            else
              if n < 3767 then
                if n < 3739 then
                  if n < 3733 then
                    520
                  else
                    521
                else
                  if n < 3761 then
                    522
                  else
                    523
              else
                if n < 3779 then
                  if n < 3769 then
                    524
                  else
                    525
                else
                  if n < 3793 then
                    526
                  else
                    if n < 3797 then
                      527
                    else
                      528
        else
          if n < 3943 then
            if n < 3881 then
              if n < 3847 then
                if n < 3823 then
                  if n < 3821 then
                    529
                  else
                    530
                else
                  if n < 3833 then
                    531
                  else
                    532
              else
                if n < 3853 then
                  if n < 3851 then
                    533
                  else
                    534
                else
                  if n < 3863 then
                    535
                  else
                    if n < 3877 then
                      536
                    else
                      537
            else
              if n < 3917 then
                if n < 3907 then
                  if n < 3889 then
                    538
                  else
                    539
                else
                  if n < 3911 then
                    540
                  else
                    541
              else
                if n < 3923 then
                  if n < 3919 then
                    542
                  else
                    543
                else
                  if n < 3929 then
                    544
                  else
                    if n < 3931 then
                      545
                    else
                      546
          else
            if n < 4021 then
              if n < 4001 then
                if n < 3967 then
                  if n < 3947 then
                    547
                  else
                    548
                else
                  if n < 3989 then
                    549
                  else
                    550
              else
                if n < 4007 then
                  if n < 4003 then
                    551
                  else
                    552
                else
                  if n < 4013 then
                    553
                  else
                    if n < 4019 then
                      554
                    else
                      555
            else
              if n < 4057 then
                if n < 4049 then
                  if n < 4027 then
                    556
                  else
                    557
                else
                  if n < 4051 then
                    558
                  else
                    559
              else
                if n < 4079 then
                  if n < 4073 then
                    560
                  else
                    561
                else
                  if n < 4091 then
                    562
                  else
                    if n < 4093 then
                      563
                    else
                      564

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pc_zero : pc 0 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def RecurrenceBlock (b : ℕ) : Prop :=
  ∀ i : Fin 64,
    pc (64*b + i.val + 1) =
      pc (64*b + i.val) + fastPrimeFlag (64*b + i.val + 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_0 : RecurrenceBlock 0 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_1 : RecurrenceBlock 1 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_2 : RecurrenceBlock 2 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_3 : RecurrenceBlock 3 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_4 : RecurrenceBlock 4 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_5 : RecurrenceBlock 5 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_6 : RecurrenceBlock 6 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_7 : RecurrenceBlock 7 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_8 : RecurrenceBlock 8 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_9 : RecurrenceBlock 9 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_10 : RecurrenceBlock 10 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_11 : RecurrenceBlock 11 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_12 : RecurrenceBlock 12 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_13 : RecurrenceBlock 13 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_14 : RecurrenceBlock 14 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_15 : RecurrenceBlock 15 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_16 : RecurrenceBlock 16 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_17 : RecurrenceBlock 17 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_18 : RecurrenceBlock 18 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_19 : RecurrenceBlock 19 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_20 : RecurrenceBlock 20 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_21 : RecurrenceBlock 21 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_22 : RecurrenceBlock 22 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_23 : RecurrenceBlock 23 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_24 : RecurrenceBlock 24 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_25 : RecurrenceBlock 25 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_26 : RecurrenceBlock 26 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_27 : RecurrenceBlock 27 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_28 : RecurrenceBlock 28 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_29 : RecurrenceBlock 29 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_30 : RecurrenceBlock 30 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_31 : RecurrenceBlock 31 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_32 : RecurrenceBlock 32 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_33 : RecurrenceBlock 33 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_34 : RecurrenceBlock 34 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_35 : RecurrenceBlock 35 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_36 : RecurrenceBlock 36 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_37 : RecurrenceBlock 37 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_38 : RecurrenceBlock 38 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_39 : RecurrenceBlock 39 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_40 : RecurrenceBlock 40 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_41 : RecurrenceBlock 41 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_42 : RecurrenceBlock 42 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_43 : RecurrenceBlock 43 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_44 : RecurrenceBlock 44 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_45 : RecurrenceBlock 45 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_46 : RecurrenceBlock 46 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_47 : RecurrenceBlock 47 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_48 : RecurrenceBlock 48 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_49 : RecurrenceBlock 49 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_50 : RecurrenceBlock 50 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_51 : RecurrenceBlock 51 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_52 : RecurrenceBlock 52 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_53 : RecurrenceBlock 53 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_54 : RecurrenceBlock 54 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_55 : RecurrenceBlock 55 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_56 : RecurrenceBlock 56 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_57 : RecurrenceBlock 57 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_58 : RecurrenceBlock 58 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_59 : RecurrenceBlock 59 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_60 : RecurrenceBlock 60 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_61 : RecurrenceBlock 61 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_62 : RecurrenceBlock 62 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_block_63 : RecurrenceBlock 63 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_blocks (b : ℕ) (hb : b < 64) :
    RecurrenceBlock b := by
  by_cases h32 : b < 32
  ·
    by_cases h16 : b < 16
    ·
      by_cases h8 : b < 8
      ·
        by_cases h4 : b < 4
        ·
          by_cases h2 : b < 2
          ·
            by_cases h1 : b < 1
            ·
              have heq : b = 0 := by omega
              subst b
              exact recurrence_block_0
            ·
              have heq : b = 1 := by omega
              subst b
              exact recurrence_block_1
          ·
            by_cases h3 : b < 3
            ·
              have heq : b = 2 := by omega
              subst b
              exact recurrence_block_2
            ·
              have heq : b = 3 := by omega
              subst b
              exact recurrence_block_3
        ·
          by_cases h6 : b < 6
          ·
            by_cases h5 : b < 5
            ·
              have heq : b = 4 := by omega
              subst b
              exact recurrence_block_4
            ·
              have heq : b = 5 := by omega
              subst b
              exact recurrence_block_5
          ·
            by_cases h7 : b < 7
            ·
              have heq : b = 6 := by omega
              subst b
              exact recurrence_block_6
            ·
              have heq : b = 7 := by omega
              subst b
              exact recurrence_block_7
      ·
        by_cases h12 : b < 12
        ·
          by_cases h10 : b < 10
          ·
            by_cases h9 : b < 9
            ·
              have heq : b = 8 := by omega
              subst b
              exact recurrence_block_8
            ·
              have heq : b = 9 := by omega
              subst b
              exact recurrence_block_9
          ·
            by_cases h11 : b < 11
            ·
              have heq : b = 10 := by omega
              subst b
              exact recurrence_block_10
            ·
              have heq : b = 11 := by omega
              subst b
              exact recurrence_block_11
        ·
          by_cases h14 : b < 14
          ·
            by_cases h13 : b < 13
            ·
              have heq : b = 12 := by omega
              subst b
              exact recurrence_block_12
            ·
              have heq : b = 13 := by omega
              subst b
              exact recurrence_block_13
          ·
            by_cases h15 : b < 15
            ·
              have heq : b = 14 := by omega
              subst b
              exact recurrence_block_14
            ·
              have heq : b = 15 := by omega
              subst b
              exact recurrence_block_15
    ·
      by_cases h24 : b < 24
      ·
        by_cases h20 : b < 20
        ·
          by_cases h18 : b < 18
          ·
            by_cases h17 : b < 17
            ·
              have heq : b = 16 := by omega
              subst b
              exact recurrence_block_16
            ·
              have heq : b = 17 := by omega
              subst b
              exact recurrence_block_17
          ·
            by_cases h19 : b < 19
            ·
              have heq : b = 18 := by omega
              subst b
              exact recurrence_block_18
            ·
              have heq : b = 19 := by omega
              subst b
              exact recurrence_block_19
        ·
          by_cases h22 : b < 22
          ·
            by_cases h21 : b < 21
            ·
              have heq : b = 20 := by omega
              subst b
              exact recurrence_block_20
            ·
              have heq : b = 21 := by omega
              subst b
              exact recurrence_block_21
          ·
            by_cases h23 : b < 23
            ·
              have heq : b = 22 := by omega
              subst b
              exact recurrence_block_22
            ·
              have heq : b = 23 := by omega
              subst b
              exact recurrence_block_23
      ·
        by_cases h28 : b < 28
        ·
          by_cases h26 : b < 26
          ·
            by_cases h25 : b < 25
            ·
              have heq : b = 24 := by omega
              subst b
              exact recurrence_block_24
            ·
              have heq : b = 25 := by omega
              subst b
              exact recurrence_block_25
          ·
            by_cases h27 : b < 27
            ·
              have heq : b = 26 := by omega
              subst b
              exact recurrence_block_26
            ·
              have heq : b = 27 := by omega
              subst b
              exact recurrence_block_27
        ·
          by_cases h30 : b < 30
          ·
            by_cases h29 : b < 29
            ·
              have heq : b = 28 := by omega
              subst b
              exact recurrence_block_28
            ·
              have heq : b = 29 := by omega
              subst b
              exact recurrence_block_29
          ·
            by_cases h31 : b < 31
            ·
              have heq : b = 30 := by omega
              subst b
              exact recurrence_block_30
            ·
              have heq : b = 31 := by omega
              subst b
              exact recurrence_block_31
  ·
    by_cases h48 : b < 48
    ·
      by_cases h40 : b < 40
      ·
        by_cases h36 : b < 36
        ·
          by_cases h34 : b < 34
          ·
            by_cases h33 : b < 33
            ·
              have heq : b = 32 := by omega
              subst b
              exact recurrence_block_32
            ·
              have heq : b = 33 := by omega
              subst b
              exact recurrence_block_33
          ·
            by_cases h35 : b < 35
            ·
              have heq : b = 34 := by omega
              subst b
              exact recurrence_block_34
            ·
              have heq : b = 35 := by omega
              subst b
              exact recurrence_block_35
        ·
          by_cases h38 : b < 38
          ·
            by_cases h37 : b < 37
            ·
              have heq : b = 36 := by omega
              subst b
              exact recurrence_block_36
            ·
              have heq : b = 37 := by omega
              subst b
              exact recurrence_block_37
          ·
            by_cases h39 : b < 39
            ·
              have heq : b = 38 := by omega
              subst b
              exact recurrence_block_38
            ·
              have heq : b = 39 := by omega
              subst b
              exact recurrence_block_39
      ·
        by_cases h44 : b < 44
        ·
          by_cases h42 : b < 42
          ·
            by_cases h41 : b < 41
            ·
              have heq : b = 40 := by omega
              subst b
              exact recurrence_block_40
            ·
              have heq : b = 41 := by omega
              subst b
              exact recurrence_block_41
          ·
            by_cases h43 : b < 43
            ·
              have heq : b = 42 := by omega
              subst b
              exact recurrence_block_42
            ·
              have heq : b = 43 := by omega
              subst b
              exact recurrence_block_43
        ·
          by_cases h46 : b < 46
          ·
            by_cases h45 : b < 45
            ·
              have heq : b = 44 := by omega
              subst b
              exact recurrence_block_44
            ·
              have heq : b = 45 := by omega
              subst b
              exact recurrence_block_45
          ·
            by_cases h47 : b < 47
            ·
              have heq : b = 46 := by omega
              subst b
              exact recurrence_block_46
            ·
              have heq : b = 47 := by omega
              subst b
              exact recurrence_block_47
    ·
      by_cases h56 : b < 56
      ·
        by_cases h52 : b < 52
        ·
          by_cases h50 : b < 50
          ·
            by_cases h49 : b < 49
            ·
              have heq : b = 48 := by omega
              subst b
              exact recurrence_block_48
            ·
              have heq : b = 49 := by omega
              subst b
              exact recurrence_block_49
          ·
            by_cases h51 : b < 51
            ·
              have heq : b = 50 := by omega
              subst b
              exact recurrence_block_50
            ·
              have heq : b = 51 := by omega
              subst b
              exact recurrence_block_51
        ·
          by_cases h54 : b < 54
          ·
            by_cases h53 : b < 53
            ·
              have heq : b = 52 := by omega
              subst b
              exact recurrence_block_52
            ·
              have heq : b = 53 := by omega
              subst b
              exact recurrence_block_53
          ·
            by_cases h55 : b < 55
            ·
              have heq : b = 54 := by omega
              subst b
              exact recurrence_block_54
            ·
              have heq : b = 55 := by omega
              subst b
              exact recurrence_block_55
      ·
        by_cases h60 : b < 60
        ·
          by_cases h58 : b < 58
          ·
            by_cases h57 : b < 57
            ·
              have heq : b = 56 := by omega
              subst b
              exact recurrence_block_56
            ·
              have heq : b = 57 := by omega
              subst b
              exact recurrence_block_57
          ·
            by_cases h59 : b < 59
            ·
              have heq : b = 58 := by omega
              subst b
              exact recurrence_block_58
            ·
              have heq : b = 59 := by omega
              subst b
              exact recurrence_block_59
        ·
          by_cases h62 : b < 62
          ·
            by_cases h61 : b < 61
            ·
              have heq : b = 60 := by omega
              subst b
              exact recurrence_block_60
            ·
              have heq : b = 61 := by omega
              subst b
              exact recurrence_block_61
          ·
            by_cases h63 : b < 63
            ·
              have heq : b = 62 := by omega
              subst b
              exact recurrence_block_62
            ·
              have heq : b = 63 := by omega
              subst b
              exact recurrence_block_63

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pc_recurrence (n : ℕ) (hn : n < 4096) :
    pc (n+1) = pc n + fastPrimeFlag (n+1) := by
  have hb : n / 64 < 64 := by omega
  have hi : n % 64 < 64 := Nat.mod_lt n (by decide)
  have h := recurrence_blocks (n / 64) hb ⟨n % 64, hi⟩
  change pc (64 * (n / 64) + n % 64 + 1) =
    pc (64 * (n / 64) + n % 64) +
      fastPrimeFlag (64 * (n / 64) + n % 64 + 1) at h
  have heq : 64 * (n / 64) + n % 64 = n := by omega
  simpa only [heq] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every table entry in the advertised range is the exact inclusive count.
The argument uses the mathematical count recurrence, not Python primality. -/
private theorem pc_correct : ∀ n : ℕ, n ≤ 4096 → pc n = Nat.primeCounting n := by
  intro n
  induction n with
  | zero =>
      intro _
      simpa only [Nat.primeCounting_zero] using pc_zero
  | succ n ih =>
      intro hn
      rw [pc_recurrence n (by omega), ih (by omega), fastPrimeFlag_eq]
      have hcount : Nat.primeCounting (n+1) = Nat.primeCounting n +
          (if (n+1).Prime then 1 else 0) := by
        simpa only [Nat.primeCounting, Nat.primeCounting'] using
          (Nat.count_succ Nat.Prime (n+1))
      exact hcount.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def TableInequalityBlock (b : ℕ) : Prop :=
  ∀ i : Fin 64, fastPrimeFlag (64*b + i.val) = 1 → 43 < 64*b + i.val →
    pc (Nat.sqrt (2*(64*b + i.val))) +
      (pc (64*b + i.val - 1) - pc (2*(64*b + i.val)/3)) <
        D (64*b + i.val) + 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_0 : TableInequalityBlock 0 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_1 : TableInequalityBlock 1 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_2 : TableInequalityBlock 2 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_3 : TableInequalityBlock 3 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_4 : TableInequalityBlock 4 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_5 : TableInequalityBlock 5 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_6 : TableInequalityBlock 6 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_7 : TableInequalityBlock 7 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_8 : TableInequalityBlock 8 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_9 : TableInequalityBlock 9 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_10 : TableInequalityBlock 10 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_11 : TableInequalityBlock 11 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_12 : TableInequalityBlock 12 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_13 : TableInequalityBlock 13 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_14 : TableInequalityBlock 14 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_15 : TableInequalityBlock 15 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_16 : TableInequalityBlock 16 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_17 : TableInequalityBlock 17 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_18 : TableInequalityBlock 18 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_19 : TableInequalityBlock 19 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_20 : TableInequalityBlock 20 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_21 : TableInequalityBlock 21 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_22 : TableInequalityBlock 22 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_23 : TableInequalityBlock 23 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_24 : TableInequalityBlock 24 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_25 : TableInequalityBlock 25 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_26 : TableInequalityBlock 26 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_27 : TableInequalityBlock 27 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_28 : TableInequalityBlock 28 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_29 : TableInequalityBlock 29 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_30 : TableInequalityBlock 30 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_31 : TableInequalityBlock 31 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_32 : TableInequalityBlock 32 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_33 : TableInequalityBlock 33 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_34 : TableInequalityBlock 34 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_35 : TableInequalityBlock 35 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_36 : TableInequalityBlock 36 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_37 : TableInequalityBlock 37 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_38 : TableInequalityBlock 38 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_39 : TableInequalityBlock 39 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_40 : TableInequalityBlock 40 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_41 : TableInequalityBlock 41 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_42 : TableInequalityBlock 42 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_43 : TableInequalityBlock 43 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_44 : TableInequalityBlock 44 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_45 : TableInequalityBlock 45 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_46 : TableInequalityBlock 46 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_47 : TableInequalityBlock 47 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_48 : TableInequalityBlock 48 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_49 : TableInequalityBlock 49 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_50 : TableInequalityBlock 50 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_51 : TableInequalityBlock 51 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_52 : TableInequalityBlock 52 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_53 : TableInequalityBlock 53 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_54 : TableInequalityBlock 54 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_55 : TableInequalityBlock 55 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_56 : TableInequalityBlock 56 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_57 : TableInequalityBlock 57 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_58 : TableInequalityBlock 58 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_59 : TableInequalityBlock 59 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_60 : TableInequalityBlock 60 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_61 : TableInequalityBlock 61 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_62 : TableInequalityBlock 62 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_block_63 : TableInequalityBlock 63 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_blocks (b : ℕ) (hb : b < 64) :
    TableInequalityBlock b := by
  by_cases h32 : b < 32
  ·
    by_cases h16 : b < 16
    ·
      by_cases h8 : b < 8
      ·
        by_cases h4 : b < 4
        ·
          by_cases h2 : b < 2
          ·
            by_cases h1 : b < 1
            ·
              have heq : b = 0 := by omega
              subst b
              exact inequality_block_0
            ·
              have heq : b = 1 := by omega
              subst b
              exact inequality_block_1
          ·
            by_cases h3 : b < 3
            ·
              have heq : b = 2 := by omega
              subst b
              exact inequality_block_2
            ·
              have heq : b = 3 := by omega
              subst b
              exact inequality_block_3
        ·
          by_cases h6 : b < 6
          ·
            by_cases h5 : b < 5
            ·
              have heq : b = 4 := by omega
              subst b
              exact inequality_block_4
            ·
              have heq : b = 5 := by omega
              subst b
              exact inequality_block_5
          ·
            by_cases h7 : b < 7
            ·
              have heq : b = 6 := by omega
              subst b
              exact inequality_block_6
            ·
              have heq : b = 7 := by omega
              subst b
              exact inequality_block_7
      ·
        by_cases h12 : b < 12
        ·
          by_cases h10 : b < 10
          ·
            by_cases h9 : b < 9
            ·
              have heq : b = 8 := by omega
              subst b
              exact inequality_block_8
            ·
              have heq : b = 9 := by omega
              subst b
              exact inequality_block_9
          ·
            by_cases h11 : b < 11
            ·
              have heq : b = 10 := by omega
              subst b
              exact inequality_block_10
            ·
              have heq : b = 11 := by omega
              subst b
              exact inequality_block_11
        ·
          by_cases h14 : b < 14
          ·
            by_cases h13 : b < 13
            ·
              have heq : b = 12 := by omega
              subst b
              exact inequality_block_12
            ·
              have heq : b = 13 := by omega
              subst b
              exact inequality_block_13
          ·
            by_cases h15 : b < 15
            ·
              have heq : b = 14 := by omega
              subst b
              exact inequality_block_14
            ·
              have heq : b = 15 := by omega
              subst b
              exact inequality_block_15
    ·
      by_cases h24 : b < 24
      ·
        by_cases h20 : b < 20
        ·
          by_cases h18 : b < 18
          ·
            by_cases h17 : b < 17
            ·
              have heq : b = 16 := by omega
              subst b
              exact inequality_block_16
            ·
              have heq : b = 17 := by omega
              subst b
              exact inequality_block_17
          ·
            by_cases h19 : b < 19
            ·
              have heq : b = 18 := by omega
              subst b
              exact inequality_block_18
            ·
              have heq : b = 19 := by omega
              subst b
              exact inequality_block_19
        ·
          by_cases h22 : b < 22
          ·
            by_cases h21 : b < 21
            ·
              have heq : b = 20 := by omega
              subst b
              exact inequality_block_20
            ·
              have heq : b = 21 := by omega
              subst b
              exact inequality_block_21
          ·
            by_cases h23 : b < 23
            ·
              have heq : b = 22 := by omega
              subst b
              exact inequality_block_22
            ·
              have heq : b = 23 := by omega
              subst b
              exact inequality_block_23
      ·
        by_cases h28 : b < 28
        ·
          by_cases h26 : b < 26
          ·
            by_cases h25 : b < 25
            ·
              have heq : b = 24 := by omega
              subst b
              exact inequality_block_24
            ·
              have heq : b = 25 := by omega
              subst b
              exact inequality_block_25
          ·
            by_cases h27 : b < 27
            ·
              have heq : b = 26 := by omega
              subst b
              exact inequality_block_26
            ·
              have heq : b = 27 := by omega
              subst b
              exact inequality_block_27
        ·
          by_cases h30 : b < 30
          ·
            by_cases h29 : b < 29
            ·
              have heq : b = 28 := by omega
              subst b
              exact inequality_block_28
            ·
              have heq : b = 29 := by omega
              subst b
              exact inequality_block_29
          ·
            by_cases h31 : b < 31
            ·
              have heq : b = 30 := by omega
              subst b
              exact inequality_block_30
            ·
              have heq : b = 31 := by omega
              subst b
              exact inequality_block_31
  ·
    by_cases h48 : b < 48
    ·
      by_cases h40 : b < 40
      ·
        by_cases h36 : b < 36
        ·
          by_cases h34 : b < 34
          ·
            by_cases h33 : b < 33
            ·
              have heq : b = 32 := by omega
              subst b
              exact inequality_block_32
            ·
              have heq : b = 33 := by omega
              subst b
              exact inequality_block_33
          ·
            by_cases h35 : b < 35
            ·
              have heq : b = 34 := by omega
              subst b
              exact inequality_block_34
            ·
              have heq : b = 35 := by omega
              subst b
              exact inequality_block_35
        ·
          by_cases h38 : b < 38
          ·
            by_cases h37 : b < 37
            ·
              have heq : b = 36 := by omega
              subst b
              exact inequality_block_36
            ·
              have heq : b = 37 := by omega
              subst b
              exact inequality_block_37
          ·
            by_cases h39 : b < 39
            ·
              have heq : b = 38 := by omega
              subst b
              exact inequality_block_38
            ·
              have heq : b = 39 := by omega
              subst b
              exact inequality_block_39
      ·
        by_cases h44 : b < 44
        ·
          by_cases h42 : b < 42
          ·
            by_cases h41 : b < 41
            ·
              have heq : b = 40 := by omega
              subst b
              exact inequality_block_40
            ·
              have heq : b = 41 := by omega
              subst b
              exact inequality_block_41
          ·
            by_cases h43 : b < 43
            ·
              have heq : b = 42 := by omega
              subst b
              exact inequality_block_42
            ·
              have heq : b = 43 := by omega
              subst b
              exact inequality_block_43
        ·
          by_cases h46 : b < 46
          ·
            by_cases h45 : b < 45
            ·
              have heq : b = 44 := by omega
              subst b
              exact inequality_block_44
            ·
              have heq : b = 45 := by omega
              subst b
              exact inequality_block_45
          ·
            by_cases h47 : b < 47
            ·
              have heq : b = 46 := by omega
              subst b
              exact inequality_block_46
            ·
              have heq : b = 47 := by omega
              subst b
              exact inequality_block_47
    ·
      by_cases h56 : b < 56
      ·
        by_cases h52 : b < 52
        ·
          by_cases h50 : b < 50
          ·
            by_cases h49 : b < 49
            ·
              have heq : b = 48 := by omega
              subst b
              exact inequality_block_48
            ·
              have heq : b = 49 := by omega
              subst b
              exact inequality_block_49
          ·
            by_cases h51 : b < 51
            ·
              have heq : b = 50 := by omega
              subst b
              exact inequality_block_50
            ·
              have heq : b = 51 := by omega
              subst b
              exact inequality_block_51
        ·
          by_cases h54 : b < 54
          ·
            by_cases h53 : b < 53
            ·
              have heq : b = 52 := by omega
              subst b
              exact inequality_block_52
            ·
              have heq : b = 53 := by omega
              subst b
              exact inequality_block_53
          ·
            by_cases h55 : b < 55
            ·
              have heq : b = 54 := by omega
              subst b
              exact inequality_block_54
            ·
              have heq : b = 55 := by omega
              subst b
              exact inequality_block_55
      ·
        by_cases h60 : b < 60
        ·
          by_cases h58 : b < 58
          ·
            by_cases h57 : b < 57
            ·
              have heq : b = 56 := by omega
              subst b
              exact inequality_block_56
            ·
              have heq : b = 57 := by omega
              subst b
              exact inequality_block_57
          ·
            by_cases h59 : b < 59
            ·
              have heq : b = 58 := by omega
              subst b
              exact inequality_block_58
            ·
              have heq : b = 59 := by omega
              subst b
              exact inequality_block_59
        ·
          by_cases h62 : b < 62
          ·
            by_cases h61 : b < 61
            ·
              have heq : b = 60 := by omega
              subst b
              exact inequality_block_60
            ·
              have heq : b = 61 := by omega
              subst b
              exact inequality_block_61
          ·
            by_cases h63 : b < 63
            ·
              have heq : b = 62 := by omega
              subst b
              exact inequality_block_62
            ·
              have heq : b = 63 := by omega
              subst b
              exact inequality_block_63

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_finite : ∀ p : Fin 4096,
    p.val.Prime → 43 < p.val → U p.val < D p.val + 1 := by
  intro p hp hlo
  have hb : p.val / 64 < 64 := by have := p.isLt; omega
  have hi : p.val % 64 < 64 := Nat.mod_lt p.val (by decide)
  have h := inequality_blocks (p.val / 64) hb ⟨p.val % 64, hi⟩
  change fastPrimeFlag (64 * (p.val / 64) + p.val % 64) = 1 →
    43 < 64 * (p.val / 64) + p.val % 64 →
    pc (Nat.sqrt (2 * (64 * (p.val / 64) + p.val % 64))) +
      (pc (64 * (p.val / 64) + p.val % 64 - 1) -
        pc (2 * (64 * (p.val / 64) + p.val % 64) / 3)) <
      D (64 * (p.val / 64) + p.val % 64) + 1 at h
  have heq : 64 * (p.val / 64) + p.val % 64 = p.val := by omega
  rw [heq] at h
  have hsqrt : Nat.sqrt (2*p.val) ≤ 4096 := by
    apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt.mpr
    have := p.isLt
    omega
  have hsub : p.val - 1 ≤ 4096 := by have := p.isLt; omega
  have hdiv : 2*p.val/3 ≤ 4096 := by have := p.isLt; omega
  unfold U
  rw [← pc_correct (Nat.sqrt (2*p.val)) hsqrt,
    ← pc_correct (p.val-1) hsub, ← pc_correct (2*p.val/3) hdiv]
  have hflag : fastPrimeFlag p.val = 1 := by
    rw [fastPrimeFlag_eq, if_pos hp]
  exact h hflag hlo

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_inequality {p : ℕ} (hp : p.Prime) (hlo : 43 < p)
    (hhi : p < 4096) : U p < D p + 1 :=
  checked_finite ⟨p, hhi⟩ hp hlo

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_crossing_inequality {p : ℕ} (hp : p.Prime) (hlo : 43 < p)
    (hhi : p < 4096) :
    Nat.primeCounting (Nat.sqrt (2*p)) + Nat.primeCounting (p-1) -
      Nat.primeCounting (2*p/3) < ((p-1)/2 - p/3) + 1 := by
  have h := finite_inequality hp hlo hhi
  rw [U_eq_sum_sub (by omega : 3 ≤ p)] at h
  exact h

end PatternCount
end EKG

end

section

-- Adapted source: EKG.PrimeStructureGlobal.

/-! The global EKG 2p,p,3p structure theorem. The sequence's finite base is
kernel-checked. The bounded numerical inequality uses the ordinary
kernel proofs in PatternCount; the unbounded range uses the proved
modulus-210 sieve. -/
namespace EKG

theorem primeIntroductionPattern (s : GreedySeq) : PrimeIntroductionPattern s := by
  have hall : ∀ p n, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro n hnew hp2
      by_cases hp43 : p ≤ 43
      · exact PrimePatternBase.firstMultiple_eq_twice s hnew hp43 hp2
      by_contra hbad
      have hobs := bad_introduction_count_obstruction s hnew hp2 hbad
        (fun m r hr hnewr hr2 => ih r hr m hnewr hr2)
      have hcount : Nat.primeCounting (Nat.sqrt (2*p)) +
          (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) <
          (p-1)/2 - p/3 + 1 := by
        by_cases hp4096 : 4096 ≤ p
        · exact primeStructure_large_count hp4096
        · exact PatternCount.finite_inequality hnew.1 (by omega) (by omega)
      omega
  exact fun n p hnew hp2 => hall p n hnew hp2

theorem firstMultiple_eq_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : s.a n = 2*p :=
  primeIntroductionPattern s n p h hp2

theorem firstMultiple_predecessor_even (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : 2 ∣ s.a (n-1) :=
  (firstMultiple_eq_twice_iff_even_predecessor s h hp2).mp
    (firstMultiple_eq_twice s h hp2)

theorem firstMultiple_triple (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    s.a n = 2*p ∧ s.a (n+1) = p ∧ s.a (n+2) = 3*p := by
  have he := firstMultiple_eq_twice s h hp2
  exact ⟨he, firstMultiple_next_prime s h hp2,
    firstMultiple_next_three_of_twice s h hp2 he⟩

theorem firstMultiple_frontier (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : frontier s (n-1) = 2*p :=
  firstMultiple_frontier_of_twice s h hp2 (firstMultiple_eq_twice s h hp2)

theorem odd_prime_triple_exists (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ n, NewPrimeAt s n p ∧ s.a n = 2*p ∧
      s.a (n+1) = p ∧ s.a (n+2) = 3*p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  exact ⟨n, hn, firstMultiple_triple s hn hp2⟩

theorem prime_occurrence_block (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ s.a (i-1) = 2*p ∧ s.a (i+1) = 3*p ∧
      frontier s (i-2) = 2*p := by
  obtain ⟨hi, hnew⟩ := primeOccurrenceIntro s hp hp2 heq
  have htriple := firstMultiple_triple s hnew hp2
  have he : i-1+2 = i+1 := by omega
  have hf : i-1-1 = i-2 := by omega
  exact ⟨hi, htriple.1, by simpa [he] using htriple.2.2,
    by simpa [hf] using firstMultiple_frontier s hnew hp2⟩

theorem odd_prime_tick_unique (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = 3*p) :
    ∃ n, NewPrimeAt s n p ∧ i = n+2 ∧ s.a (i-1) = p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have htriple := firstMultiple_triple s hn hp2
  have hi : i = n+2 := s.injective (heq.trans htriple.2.2.symm)
  exact ⟨n, hn, hi, by simpa [hi] using htriple.2.1⟩

theorem primeStructure_odd_not_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ 2 ∣ p := by
  intro hd
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · omega
  · exact hp2 he.symm

theorem primeStructure_tick_not_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ 2 ∣ 3*p := by
  intro hd
  rcases Nat.prime_two.dvd_mul.mp hd with h3 | hpdiv
  · exact (by decide : ¬ 2 ∣ 3) h3
  · exact primeStructure_odd_not_two_dvd hp hp2 hpdiv

theorem prime_introductions_separated (s : GreedySeq) {n m p r : ℕ}
    (hp : NewPrimeAt s n p) (hp2 : p ≠ 2)
    (hr : NewPrimeAt s m r) (hr2 : r ≠ 2) (hnm : n < m) : n+4 ≤ m := by
  have htriple := firstMultiple_triple s hp hp2
  have hmeven : 2 ∣ s.a m := by
    rw [firstMultiple_eq_twice s hr hr2]
    exact Nat.dvd_mul_right 2 r
  have hmprev := firstMultiple_predecessor_even s hr hr2
  by_contra hnot
  have hc : m = n+1 ∨ m = n+2 ∨ m = n+3 := by omega
  rcases hc with hc | hc | hc
  · rw [hc, htriple.2.1] at hmeven
    exact primeStructure_odd_not_two_dvd hp.1 hp2 hmeven
  · rw [hc, htriple.2.2] at hmeven
    exact primeStructure_tick_not_two_dvd hp.1 hp2 hmeven
  · have he : m-1 = n+2 := by omega
    rw [he, htriple.2.2] at hmprev
    exact primeStructure_tick_not_two_dvd hp.1 hp2 hmprev

theorem prime_introduction_before_frontier (s : GreedySeq) {n p t : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hnt : n ≤ t) : 2*p < frontier s t := by
  have hle := frontier_monotone s (show n-1 ≤ t by omega)
  rw [firstMultiple_frontier s h hp2] at hle
  have hne := frontier_ne_used s hnt
  rw [firstMultiple_eq_twice s h hp2] at hne
  omega

theorem used_tick_prime_below_frontier (s : GreedySeq) {i p t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = 3*p) (hit : i ≤ t) :
    2*p < frontier s t := by
  obtain ⟨n, hn, hi, _⟩ := odd_prime_tick_unique s hp hp2 heq
  exact prime_introduction_before_frontier s hn hp2 (by omega)

theorem multipleFrontier_after_tick (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    multipleFrontier s p h.1.pos (n+2) = 4*p := by
  change leastUnusedMultiple s (n+2) p h.1.pos = 4*p
  exact leastUnusedMultiple_after_tick s h hp2 (firstMultiple_eq_twice s h hp2)

end EKG

end

namespace EKGPriorPrimorial

open EKG OMA.S_oeis_a065204

private noncomputable def modelTerms : ℕ → List ℕ
  | 0 => []
  | n + 1 => canonical.a n :: modelTerms n

private theorem model_mem (n m : ℕ) :
    m ∈ modelTerms n ↔ UsedBefore canonical.a n m := by
  induction n with
  | zero => simp [modelTerms, UsedBefore]
  | succ n ih =>
    rw [modelTerms, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, he⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases h : i = n
      · exact Or.inl (h ▸ he).symm
      · exact Or.inr ⟨i, by omega, he⟩

private theorem terms_eq_model : ∀ n, terms n = modelTerms n
  | 0 => rfl
  | 1 => by simp [terms, modelTerms, canonical.seed_zero]
  | 2 => by simp [terms, modelTerms, canonical.seed_zero, canonical.seed_one]
  | k + 3 => by
    change sInf {m : ℕ | 0 < m ∧ m ∉ terms (k + 2) ∧
      1 < Nat.gcd m ((terms (k + 2)).headD 0)} :: terms (k + 2) =
      canonical.a (k + 2) :: modelTerms (k + 2)
    rw [terms_eq_model (k + 2)]
    congr 1
    apply IsLeast.csInf_eq
    rw [show (modelTerms (k + 2)).headD 0 = canonical.a ((k + 2) - 1) by
      simp [modelTerms]]
    have hprev := canonical.positive ((k + 2) - 1)
    constructor
    · refine ⟨canonical.positive _, fun h => term_unused canonical _ ((model_mem _ _).mp h), ?_⟩
      rw [Nat.gcd_comm]
      exact (sharedPrime_iff_gcd hprev).1 (canonical.eligible _ (by omega))
    · intro m h
      rcases h with ⟨hm, hmem, hg⟩
      apply canonical.minimal (k + 2) (by omega) m hm
      · exact fun hu => hmem ((model_mem _ _).mpr hu)
      · rw [Nat.gcd_comm] at hg
        exact (sharedPrime_iff_gcd hprev).2 hg

theorem ekg_model (n : ℕ) : ekg (n + 1) = canonical.a n := by
  simp [ekg, terms_eq_model, modelTerms]

private noncomputable def primesAtStart (n : ℕ) : Finset ℕ :=
  (Finset.range n).image (Nat.nth Nat.Prime)

private theorem primeIndexStrict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem prime_index (p : ℕ) (hp : p.Prime) : ∃ j, Nat.nth Nat.Prime j = p :=
  Nat.subset_range_nth hp

private theorem mem_start {n p : ℕ} :
    p ∈ primesAtStart n ↔ p.Prime ∧ p < Nat.nth Nat.Prime n := by
  simp only [primesAtStart, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.prime_nth_prime _, primeIndexStrict hi⟩
  · rintro ⟨hp, hlt⟩
    obtain ⟨j, rfl⟩ := prime_index p hp
    exact ⟨j, primeIndexStrict.lt_iff_lt.mp hlt, rfl⟩

private theorem start_card (n : ℕ) : (primesAtStart n).card = n := by
  simp [primesAtStart, Finset.card_image_of_injective _ primeIndexStrict.injective]

private theorem primorial_eq_product (n : ℕ) :
    primorialFirst n = ∏ p ∈ primesAtStart n, p := by
  unfold primorialFirst primesAtStart
  rw [Finset.prod_image primeIndexStrict.injective.injOn]

private theorem prod_primes_positive (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hs p hp).pos

private theorem factors_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self p s)
    have hall : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hprime.ne_zero
      (prod_primes_positive s hall).ne', hprime.primeFactors, ih hall]
    ext q
    simp

private theorem factors_primorial (n : ℕ) :
    (primorialFirst n).primeFactors = primesAtStart n := by
  rw [primorial_eq_product, factors_product]
  exact fun p hp => (mem_start.mp hp).1

private theorem primorial_positive (n : ℕ) : 0 < primorialFirst n := by
  rw [primorial_eq_product]
  exact prod_primes_positive _ fun p hp => (mem_start.mp hp).1

private theorem primorial_step (n : ℕ) :
    primorialFirst (n + 1) = primorialFirst n * Nat.nth Nat.Prime n := by
  unfold primorialFirst
  exact Finset.prod_range_succ _ _

private theorem minimal_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    primorialFirst s.card ≤ ∏ p ∈ s, p := by
  classical
  let P := primesAtStart s.card
  let b := Nat.nth Nat.Prime s.card
  have hcard : (P \ s).card = (s \ P).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm P s, start_card]
  have hleft : (∏ p ∈ P \ s, p) ≤ b ^ (P \ s).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (mem_start.mp (Finset.mem_sdiff.mp hp).1).2.le
  have hright : b ^ (s \ P).card ≤ ∏ p ∈ s \ P, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hm, hn⟩
    exact le_of_not_gt fun ht => hn (mem_start.mpr ⟨hs p hm, ht⟩)
  rw [primorial_eq_product]
  change (∏ p ∈ P, p) ≤ ∏ p ∈ s, p
  rw [← Finset.prod_inter_mul_prod_sdiff P s (fun p => p),
    ← Finset.prod_inter_mul_prod_sdiff s P (fun p => p), Finset.inter_comm s P]
  exact Nat.mul_le_mul_left _ (hleft.trans (hcard ▸ hright))

private theorem p_le_twice (n : ℕ) :
    Nat.nth Nat.Prime (n + 1) ≤ 2 * Nat.nth Nat.Prime n := by
  have hp := Nat.prime_nth_prime n
  obtain ⟨q, hq, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hp.ne_zero
  obtain ⟨j, rfl⟩ := prime_index q hq
  exact (primeIndexStrict.monotone (Nat.succ_le_of_lt (primeIndexStrict.lt_iff_lt.mp hgt))).trans hle

private theorem candidate_form {j n : ℕ} (hj : 2 ≤ j)
    (homega : (canonical.a j).primeFactors.card = n + 1)
    (hfirst : ∀ i < j, (canonical.a i).primeFactors.card ≠ n + 1)
    (hwrong : canonical.a j ≠ primorialFirst (n + 1)) :
    ∃ p, p.Prime ∧ p ∣ canonical.a (j-1) ∧ Nat.nth Nat.Prime n < p ∧
      canonical.a j = primorialFirst n * p ∧
      frontier canonical (j-1) ≤ primorialFirst (n + 1) := by
  let a := canonical.a j
  let P := primorialFirst (n + 1)
  have hpos := canonical.positive j
  have hωP : P.primeFactors.card = n + 1 := by rw [factors_primorial, start_card]
  have hfree : ¬ UsedBefore canonical.a j P := by
    rintro ⟨i, hi, he⟩
    exact hfirst i hi (he ▸ hωP)
  have hlow : P ≤ a := by
    have h := minimal_prime_product a.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rw [homega] at h
    exact h.trans (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd a))
  have hlt : P < a := lt_of_le_of_ne hlow (Ne.symm hwrong)
  have hforbid : ¬ SharedPrime (canonical.a (j-1)) P := fun he =>
    (not_le_of_gt hlt) (canonical.minimal j hj P (primorial_positive _) hfree he)
  obtain ⟨p, hp, hprev, hpdvd⟩ := canonical.eligible j hj
  have hpn : Nat.nth Nat.Prime n < p := by
    apply lt_of_not_ge
    intro hle
    have hmem : p ∈ P.primeFactors := by
      rw [factors_primorial]
      exact mem_start.mpr ⟨hp, hle.trans_lt (primeIndexStrict (Nat.lt_succ_self n))⟩
    exact hforbid ⟨p, hp, hprev, Nat.dvd_of_mem_primeFactors hmem⟩
  have hpmem : p ∈ a.primeFactors := hp.mem_primeFactors hpdvd hpos.ne'
  let S := a.primeFactors.erase p
  have hS : S.card = n := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hpmem, homega]
    omega
  have hproduct := minimal_prime_product S (fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))
  rw [hS] at hproduct
  have hdivide : p * (∏ q ∈ S, q) ∣ a := by
    have hreinsert : insert p S = a.primeFactors := Finset.insert_erase hpmem
    have heq := Finset.prod_insert (f := fun q : ℕ => q) (s := S)
      (a := p) (by simp [S] : p ∉ S)
    rw [← heq, hreinsert]
    exact Nat.prod_primeFactors_dvd a
  have hprodle : primorialFirst n * p ≤ a := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left p hproduct).trans (Nat.le_of_dvd hpos hdivide)
  have hpnot : p ∉ primesAtStart n := fun hm => (mem_start.mp hm).2.not_gt hpn
  have hωcand : (primorialFirst n * p).primeFactors.card = n + 1 := by
    rw [Nat.primeFactors_mul (primorial_positive _).ne' hp.ne_zero,
      factors_primorial, hp.primeFactors, Finset.union_comm, ← Finset.insert_eq,
      Finset.card_insert_of_notMem hpnot, start_card]
  have hcandfree : ¬ UsedBefore canonical.a j (primorialFirst n * p) := by
    rintro ⟨i, hi, he⟩
    exact hfirst i hi (he ▸ hωcand)
  have hprodge := canonical.minimal j hj _ (Nat.mul_pos (primorial_positive _) hp.pos)
    hcandfree ⟨p, hp, hprev, dvd_mul_left _ _⟩
  have hPeven : 2 ∣ P := by
    apply Nat.dvd_of_mem_primeFactors
    rw [factors_primorial]
    exact mem_start.mpr ⟨Nat.prime_two, by
      rw [← Nat.nth_prime_zero_eq_two]
      exact primeIndexStrict (by omega)⟩
  have hfront := frontier_le canonical (j-1) P (primorial_positive _) hPeven (by
    simpa only [show j - 1 + 1 = j by omega] using hfree)
  exact ⟨p, hp, hprev, hpn, Nat.le_antisymm hprodge hprodle, hfront⟩

end EKGPriorPrimorial

/-
The short-window lemmas below are adapted to a single module from Peter
Graham, "Sharp linear bounds for the EKG sequence", version 6,
DOI 10.5281/zenodo.24383931, Apache License 2.0
(https://github.com/6/clank-lab/tree/ekg-bounds-v6).
-/

section

/-! State `u` contains entries `0,...,u`. Haver's `EKG.priorPeak` is the
supremum over `range u`, strictly before `u`. This differs from the inclusive
`EKG3.priorPeak` used by Lemma D. -/
namespace EKG3
open EKG

/-- The exact Haver unpaired set, including its possible last-tick endpoint. -/
def LemmaAStatement : Prop :=
  ∀ (s : GreedySeq) (u i : ℕ), i ∈ unpairedPrimeUps s u →
    (s.a i).Prime ∧ 2 * s.a i < frontier s u ∧
      frontier s u < 2 * s.a i + 6 * EKG.priorPeak (earlyEvenCount s) u + 6

end EKG3

end

section

namespace EKG3
open EKG

/-- Abstract bounded bootstrap. `Kfin` is already subsumed by `hbase`;
no fixed finite-prefix bound is needed in this statement. -/
def BoundedCorollaryAStatement : Prop :=
  ∀ (s : GreedySeq) (E1 e0 : ℕ) (M BT : ℕ → ℕ), Monotone M →
    (∀ x y, ((Finset.Ioc x (x+y)).filter Nat.Prime).card ≤ BT y) →
    (∀ u, frontier s u < e0 → earlyEvenCount s u ≤ M (frontier s u)) →
    (∀ e, 2 ∣ e → e0 ≤ e → e < E1 →
      Nat.primeCounting (Nat.sqrt e) + 2 + BT (3*M e+2) ≤ M e) →
    ∀ u, frontier s u < E1 → earlyEvenCount s u ≤ M (frontier s u)

end EKG3

end

section

namespace EKG3
open EKG

/-- Strengthened local window. Interior ticks transfer the unused
3-frontier back across the block, then count at the pre-block state.
The possible final tick uses the elementary frontier advance instead. -/
theorem lemmaA : LemmaAStatement := by
  classical
  intro s u i hu
  obtain ⟨hup, hnot⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hir, hp, hlow, hhigh⟩ := Finset.mem_filter.mp hup
  have hiu : i < u := Finset.mem_range.mp hir
  have hp2 : s.a i ≠ 2 := by
    intro heq
    have hi1 : i = 1 := s.injective (heq.trans s.seed_one.symm)
    have hfour : s.a (i+1) = 4 := by
      rw [hi1]; exact FiniteBase.first_thirteen s (by omega)
    have hmono := frontier_monotone s (show 2 ≤ u by omega)
    rw [FiniteBase.frontier_eq s (by omega : 2 < 13)] at hmono
    norm_num [FiniteBase.frontierValue] at hmono
    omega
  obtain ⟨hi, htwo, htick, hbefore⟩ := prime_occurrence_block s hp hp2 rfl
  have hodd := primeStructure_odd_not_two_dvd hp hp2
  have htodd := primeStructure_tick_not_two_dvd hp hp2
  have hk : earlyEvenCount s (i-2) ≤ EKG.priorPeak (earlyEvenCount s) u :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  have hle : 2*s.a i ≤ frontier s u := by
    rw [← hbefore]; exact frontier_monotone s (by omega)
  have hne : 2*s.a i ≠ frontier s u := by
    intro he; exact frontier_ne_used s (by omega : i-1 ≤ u) (htwo.trans he)
  refine ⟨hp, by omega, ?_⟩
  have hetick : frontier s u < 3*s.a i := by
    have hne := frontier_ne_used s (show i+1 ≤ u by omega)
    rw [htick] at hne
    omega
  by_cases hit : i+1 < u
  · by_cases hp3 : s.a i = 3
    · omega
    have hB : frontier s u < multiple3Frontier s (i+1) := by
      by_contra h
      exact hnot (tick_self_paired s hup hit htick htodd (by omega))
    have hBbefore : frontier s u < multiple3Frontier s (i-2) := by
      by_contra h
      let b := multiple3Frontier s (i-2)
      have hb := multiple3Frontier_spec s (i-2)
      have hbpos : 0 < b := hb.1
      have hb3 : 3 ∣ b := hb.2.1
      have hbe : b ≤ frontier s u := by dsimp [b]; omega
      obtain ⟨j, hj, hjb⟩ := smaller_multiple3_used s hbpos hb3
        (show b < multiple3Frontier s (i+1) by omega)
      have hjlow : i-2 < j := by
        by_contra hjlo
        exact hb.2.2 ⟨j, by omega, hjb⟩
      have hjcases : j = i-1 ∨ j = i ∨ j = i+1 := by omega
      have h3p : ¬ 3 ∣ s.a i := by
        intro hd
        exact hp3 ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd)
      rcases hjcases with rfl | rfl | rfl
      · rw [htwo] at hjb
        have hd : 3 ∣ 2*s.a i := hjb.symm ▸ hb3
        exact (Nat.prime_three.not_dvd_mul (by decide : ¬ 3 ∣ 2) h3p) hd
      · exact h3p (hjb.symm ▸ hb3)
      · rw [htick] at hjb; omega
    have hc := multiple6_interval_card_le_earlyEvenCount s (i-2)
    rw [hbefore, Nat.card_Ico] at hc
    have hbdiv := (multiple3Frontier_spec s (i-2)).2.1
    obtain ⟨q, hq⟩ := hbdiv
    omega
  · have hfinal : u = i+1 := by omega
    have hadvance := frontier_advance_tick_block s (k := i+1) (by omega)
      (show s.a (i+1-2) = 2*s.a i by simpa only [show i+1-2 = i-1 by omega] using htwo)
      (show ¬ 2 ∣ s.a (i+1-1) by simpa only [show i+1-1 = i by omega] using hodd)
      (show ¬ 2 ∣ s.a (i+1) by rwa [htick])
      (show frontier s (i+1-3) = 2*s.a i by simpa only [show i+1-3 = i-2 by omega] using hbefore)
    have hsub : i+1-3 = i-2 := by omega
    rw [hsub] at hadvance
    have hb : frontier s u ≤ 2*s.a i + 2*earlyEvenCount s (i-2) + 2 := by
      rw [hfinal]; exact hadvance
    omega

end EKG3

end

section

namespace EKG3
open EKG

/-- Inject the exact Haver unpaired set into one block. Natural subtraction
is safe even if the intended block begins below zero: then use `(0,y]`. -/
private theorem unpaired_card_le (s : GreedySeq) (u B : ℕ)
    (hpeak : EKG.priorPeak (earlyEvenCount s) u ≤ B)
    (BT : ℕ → ℕ)
    (hBT : ∀ x y, ((Finset.Ioc x (x+y)).filter Nat.Prime).card ≤ BT y) :
    (unpairedPrimeUps s u).card ≤ BT (3*B+2) := by
  classical
  let x := frontier s u / 2 - (3*B+3)
  let y := 3*B+2
  have hcard : (unpairedPrimeUps s u).card ≤
      ((Finset.Ioc x (x+y)).filter Nat.Prime).card := by
    apply Finset.card_le_card_of_injOn s.a
    · intro i hi
      obtain ⟨hp, hlo, hhi⟩ := lemmaA s u i hi
      obtain ⟨r, hr⟩ := (frontier_spec s u).2.1
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ioc.mpr ?_, hp⟩
      have hp2 := hp.two_le
      dsimp [x, y]
      constructor <;> omega
    · exact fun i _ j _ hij => s.injective hij
  exact hcard.trans (hBT x y)

/-- Strong induction uses `hboot` only at the current frontier `< E1`.
The initial state has count zero, so there is no small-state or `e0` premise. -/
theorem boundedCorollaryA : BoundedCorollaryAStatement := by
  intro s E1 e0 M BT hM hBT hbase hboot u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu
    by_cases he0 : frontier s u < e0
    · exact hbase u he0
    have hb := hboot (frontier s u) (frontier_spec s u).2.1 (by omega) hu
    by_cases hu0 : u = 0
    · subst u
      rw [FiniteBase.earlyEvenCount_eq s (by omega : 0 < 13)]
      have hz : FiniteBase.earlyCountValue 0 = 0 := by decide
      rw [hz]
      exact Nat.zero_le _
    have hpeak : EKG.priorPeak (earlyEvenCount s) u ≤ M (frontier s u) := by
      apply Finset.sup_le
      intro j hj
      have hju := Finset.mem_range.mp hj
      have hfront := frontier_monotone s (Nat.le_of_lt hju)
      exact (ih j hju (by omega)).trans (hM hfront)
    have hc := unpaired_card_le s u (M (frontier s u)) hpeak BT hBT
    have hee := earlyEvenCount_le_unpaired s u (by omega)
    omega

/-- A finite-prefix version exposing the otherwise unnecessary `Kfin`.
Its two base conditions imply precisely the abstract theorem's `hbase`. -/
theorem boundedCorollaryA_of_finite_bound
    (s : GreedySeq) (E1 e0 Kfin : ℕ) (M BT : ℕ → ℕ)
    (hM : Monotone M)
    (hBT : ∀ x y, ((Finset.Ioc x (x+y)).filter Nat.Prime).card ≤ BT y)
    (hfinite : ∀ u, frontier s u < e0 → earlyEvenCount s u ≤ Kfin)
    (hdom : ∀ e, e < e0 → Kfin ≤ M e)
    (hboot : ∀ e, 2 ∣ e → e0 ≤ e → e < E1 →
      Nat.primeCounting (Nat.sqrt e) + 2 + BT (3*M e+2) ≤ M e) :
    ∀ u, frontier s u < E1 → earlyEvenCount s u ≤ M (frontier s u) :=
  boundedCorollaryA s E1 e0 M BT hM hBT
    (fun u hu => (hfinite u hu).trans (hdom _ hu)) hboot

end EKG3

end

namespace EKGPriorPrimorial

open EKG OMA.S_oeis_a065204

private theorem early_bound (t : ℕ) :
    earlyEvenCount canonical t ≤
      12 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 720 := by
  apply early_even_bound_of_prime_pattern
  intro n p hnew hp
  exact firstMultiple_eq_twice canonical hnew hp

private theorem small_prime_divisors_30 : ∀ p : Fin 31,
    p.val.Prime → p.val ∣ 30 → p.val ∈ ({2, 3, 5} : Finset ℕ) := by decide

private theorem prime_interval_sieve_30 (x y : ℕ) :
    ((Finset.Ioc x (x+y)).filter Nat.Prime).card ≤ 8 * (y / 30 + 1) + 3 := by
  classical
  have hset : Finset.Ioc x (x+y) = Finset.Ico (x+1) (x+1+y) := by
    ext z
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hset]
  let C := (Finset.Ico (x+1) (x+1+y)).filter (fun z => Nat.Coprime 30 z)
  let D : Finset ℕ := {2, 3, 5}
  have hsub : (Finset.Ico (x+1) (x+1+y)).filter Nat.Prime ⊆ C ∪ D := by
    intro p hp
    obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
    by_cases hcop : Nat.Coprime 30 p
    · exact Finset.mem_union_left D (Finset.mem_filter.mpr ⟨hi, hcop⟩)
    · have hdiv : p ∣ 30 := hprime.dvd_iff_not_coprime.mpr fun h => hcop h.symm
      have hle : p ≤ 30 := Nat.le_of_dvd (by decide) hdiv
      exact Finset.mem_union_right C (small_prime_divisors_30 ⟨p, by omega⟩ hprime hdiv)
  have hC : C.card ≤ 8 * (y / 30 + 1) := by
    simpa only [show Nat.totient 30 = 8 by decide] using
      (Nat.Ico_filter_coprime_le (a := 30) (x+1) y (by decide))
  have hD : D.card = 3 := by decide
  calc
    _ ≤ (C ∪ D).card := Finset.card_le_card hsub
    _ ≤ C.card + D.card := Finset.card_union_le C D
    _ ≤ 8 * (y / 30 + 1) + 3 := by omega

private theorem early_bound_small (t e B : ℕ) (hfront : frontier canonical t ≤ e)
    (hnum : Nat.primeCounting (Nat.sqrt e) + 2 + (8 * ((3 * B + 2) / 30 + 1) + 3) ≤ B) :
    earlyEvenCount canonical t ≤ B := by
  apply EKG3.boundedCorollaryA canonical (e + 1) 0 (fun _ => B)
    (fun y => 8 * (y / 30 + 1) + 3) (monotone_const) prime_interval_sieve_30
  · intro u hu
    omega
  · intro x _ _ hx
    have hpc := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (by omega : x ≤ e))
    omega
  · omega

private theorem next_vs_frontier (s : GreedySeq) (t p : ℕ) (hp : p.Prime) (hdiv : p ∣ s.a t) :
    s.a (t+1) ≤ frontier s t + (2*p) * (earlyEvenCount s t + 1) := by
  classical
  let e := frontier s t
  let K := earlyEvenCount s t
  let d := 2*p
  have hd : 0 < d := by dsimp [d]; have := hp.pos; omega
  by_contra! hbig
  have hbig' : e + d * (K + 1) < s.a (t+1) := hbig
  have hdivrem := Nat.div_add_mod e d
  have hrem := Nat.mod_lt e hd
  let f := fun j : ℕ => d * (e / d + (j+1))
  have hcard : (Finset.range (K+1)).card ≤ earlyEvenCount s t := by
    unfold earlyEvenCount
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have hbase : d ≤ d * (j+1) := by
        simpa only [mul_one] using Nat.mul_le_mul_left d (show 1 ≤ j+1 by omega)
      have hsmall : d * (j+1) ≤ d * (K+1) := Nat.mul_le_mul_left d (by omega)
      have hlo : e < f j := by
        dsimp [f]
        rw [Nat.mul_add]
        omega
      have hhi : f j < s.a (t+1) := by
        dsimp [f]
        rw [Nat.mul_add]
        omega
      have hpd : p ∣ f j := by
        dsimp [f, d]
        exact dvd_mul_of_dvd_left (dvd_mul_left p 2) _
      have h2d : 2 ∣ f j := by
        dsimp [f, d]
        exact dvd_mul_of_dvd_left (dvd_mul_right 2 p) _
      obtain ⟨i, hi, hval⟩ := smaller_multiple_used_before_frontier s p hp.pos
        (show 0 < f j by omega) hpd (hhi.trans_le (next_le_multipleFrontier s hp hdiv))
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hval⟩,
        h2d, hlo⟩
    · intro i _ j _ hij
      have heq := Nat.eq_of_mul_eq_mul_left hd hij
      omega
  simp only [Finset.card_range] at hcard
  change K+1 ≤ K at hcard
  omega

end EKGPriorPrimorial

namespace EKGPriorPrimorial

open EKG OMA.S_oeis_a065204

private theorem nth5 : Nat.nth Nat.Prime 5 = 13 :=
  Nat.nth_count (by decide : Nat.Prime 13)
private theorem nth6 : Nat.nth Nat.Prime 6 = 17 :=
  Nat.nth_count (by decide : Nat.Prime 17)
private theorem nth7 : Nat.nth Nat.Prime 7 = 19 :=
  Nat.nth_count (by decide : Nat.Prime 19)
private theorem nth8 : Nat.nth Nat.Prime 8 = 23 :=
  Nat.nth_count (by decide : Nat.Prime 23)

private theorem primorial5 : primorialFirst 5 = 2310 := by
  norm_num [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven]
private theorem primorial6 : primorialFirst 6 = 30030 := by
  rw [primorial_step, primorial5, nth5]
private theorem primorial7 : primorialFirst 7 = 510510 := by
  rw [primorial_step, primorial6, nth6]
private theorem primorial8 : primorialFirst 8 = 9699690 := by
  rw [primorial_step, primorial7, nth7]
private theorem primorial9 : primorialFirst 9 = 223092870 := by
  rw [primorial_step, primorial8, nth8]

private theorem gap_from_next {X q p K : ℕ} (hqp : q ≤ p)
    (hnext : X * p ≤ X * q + (2*p)*(K+1)) :
    X * (p-q) ≤ (2*p)*(K+1) := by
  have heq : X * (p-q) + X*q = X*p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hqp]
  omega

private theorem global_early_bound {t P : ℕ} (hfront : frontier canonical t ≤ P) :
    earlyEvenCount canonical t ≤ 12 * Nat.sqrt P + 732 := by
  have hb := early_bound t
  have hcount : Nat.primeCounting (Nat.sqrt (frontier canonical t)) ≤
      Nat.sqrt (frontier canonical t) + 1 := Nat.count_le Nat.Prime
  have hs := Nat.sqrt_le_sqrt hfront
  omega

private theorem primorial_dominates_square (n : ℕ) (hn : 8 ≤ n) :
    (25 * Nat.nth Nat.Prime n * (Nat.nth Nat.Prime n + 1)) ^ 2 ≤
      primorialFirst (n+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [nth8, primorial9]
    decide
  | succ n hn ih =>
    let p := Nat.nth Nat.Prime n
    let q := Nat.nth Nat.Prime (n+1)
    have hB : q ≤ 2*p := p_le_twice n
    have hq16 : 16 ≤ q := by
      have hcmp := primeIndexStrict.monotone (show 8 ≤ n+1 by omega)
      rw [nth8] at hcmp
      exact (by decide : 16 ≤ 23).trans hcmp
    have hprod : q*(q+1) ≤ 4*(p*(p+1)) := by
      calc
        _ ≤ (2*p)*(2*p+1) := Nat.mul_le_mul hB (by omega)
        _ ≤ _ := by nlinarith
    have hscaled : 25*q*(q+1) ≤ 4*(25*p*(p+1)) := by
      have h := Nat.mul_le_mul_left 25 hprod
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h
    rw [primorial_step]
    calc
      (25*q*(q+1)) ^ 2 ≤ (4*(25*p*(p+1))) ^ 2 := Nat.pow_le_pow_left hscaled 2
      _ = 16 * (25*p*(p+1)) ^ 2 := by ring
      _ ≤ 16 * primorialFirst (n+1) := Nat.mul_le_mul_left _ ih
      _ ≤ primorialFirst (n+1) * q := by
        rw [mul_comm 16]
        exact Nat.mul_le_mul_left _ hq16

private theorem primorial_dominates_span (n : ℕ) (hn : 8 ≤ n) :
    (Nat.nth Nat.Prime n + 1) * (24 * Nat.sqrt (primorialFirst (n+1)) + 1466) <
      primorialFirst n := by
  let q := Nat.nth Nat.Prime n
  let P := primorialFirst (n+1)
  let r := Nat.sqrt P
  have hq23 : 23 ≤ q := by
    have hq := primeIndexStrict.monotone hn
    rwa [nth8] at hq
  have hqpos : 0 < q := (Nat.prime_nth_prime n).pos
  have hR : 25*q*(q+1) ≤ r := Nat.le_sqrt'.mpr (primorial_dominates_square n hn)
  have hrP : r*r ≤ P := Nat.sqrt_le P
  have hlower : 13800 ≤ 25*q*(q+1) := by
    calc
      13800 = 25*23*(23+1) := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq23) (by omega)
  have hconst : 24*r + 1466 < 25*r := by omega
  have hsp : q * (q+1) * (24*r+1466) < P := by
    calc
      _ < q * (q+1) * (25*r) := Nat.mul_lt_mul_of_pos_left hconst (by positivity)
      _ = (25*q*(q+1))*r := by ring
      _ ≤ r*r := Nat.mul_le_mul_right _ hR
      _ ≤ P := hrP
  have hP : P = primorialFirst n * q := primorial_step n
  rw [hP] at hsp
  apply Nat.lt_of_mul_lt_mul_right
  simpa only [mul_comm, mul_assoc, mul_left_comm] using hsp

private theorem large_omega_canonical {j n : ℕ} (hn : 5 ≤ n) (hj : 2 ≤ j)
    (homega : (canonical.a j).primeFactors.card = n + 1)
    (hfirst : ∀ i < j, (canonical.a i).primeFactors.card ≠ n + 1) :
    canonical.a j = primorialFirst (n + 1) := by
  by_contra h
  obtain ⟨p, hp, hd, hqp, heq, hfront⟩ := candidate_form hj homega hfirst h
  let K := earlyEvenCount canonical (j-1)
  let q := Nat.nth Nat.Prime n
  have hnext := next_vs_frontier canonical (j-1) p hp hd
  rw [show j-1+1 = j by omega, heq] at hnext
  have hs : primorialFirst n * p ≤ primorialFirst n * q + (2*p)*(K+1) := by
    have hnext' := hnext.trans (Nat.add_le_add_right hfront _)
    rwa [primorial_step] at hnext'
  have hgap := gap_from_next (Nat.le_of_lt hqp) hs
  by_cases hlarge : 8 ≤ n
  · let R := Nat.sqrt (primorialFirst (n+1))
    let C := 24*R+1466
    have hK : K ≤ 12*R+732 := global_early_bound hfront
    have hspan : 2*(K+1) ≤ C := by omega
    have hg : primorialFirst n * (p-q) ≤ p*C := by
      calc
        _ ≤ (2*p)*(K+1) := hgap
        _ = p*(2*(K+1)) := by ring
        _ ≤ p*C := Nat.mul_le_mul_left _ hspan
    have hqmul : p ≤ (p-q)*(q+1) := by
      have hv : 1 ≤ p-q := by omega
      have hqv : q ≤ (p-q)*q := by
        simpa using Nat.mul_le_mul_right q hv
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hupper : primorialFirst n ≤ C*(q+1) := by
      refine Nat.le_of_mul_le_mul_right ?_ hp.pos
      calc
        primorialFirst n * p ≤ primorialFirst n * ((p-q)*(q+1)) :=
          Nat.mul_le_mul_left _ hqmul
        _ = (primorialFirst n * (p-q))*(q+1) := by ring
        _ ≤ (p*C)*(q+1) := Nat.mul_le_mul_right _ hg
        _ = C*(q+1)*p := by ring
    have hstrict := primorial_dominates_span n hlarge
    change (q+1)*C < primorialFirst n at hstrict
    rw [mul_comm] at hstrict
    omega
  · have hnsmall : n = 5 ∨ n = 6 ∨ n = 7 := by omega
    have hpnext : Nat.nth Nat.Prime (n+1) ≤ p := by
      obtain ⟨a, ha⟩ := prime_index p hp
      exact (primeIndexStrict.monotone (Nat.succ_le_of_lt
        (primeIndexStrict.lt_iff_lt.mp (ha.symm ▸ hqp)))).trans_eq ha
    rcases hnsmall with rfl | rfl | rfl
    · rw [primorial6] at hfront
      have hroot : Nat.sqrt 30030 ≤ 173 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))
      have hcount : Nat.primeCounting 173 ≤ 40 := by
        rw [← EKG.PatternCount.pc_correct 173 (by decide)]
        decide +kernel
      have hc := (Nat.monotone_primeCounting hroot).trans hcount
      have hK : K ≤ 270 := early_bound_small (j-1) 30030 270 hfront
        ((Nat.add_le_add_right (Nat.add_le_add_right hc 2) _).trans (by decide))
      have hp17 : 17 ≤ p := by simpa only [show 5+1 = 6 by decide, nth6] using hpnext
      have hg : 2310*(p-13) ≤ 542*p := by
        calc
          _ ≤ (2*p)*(K+1) := by simpa only [primorial5, nth5, q] using hgap
          _ ≤ (2*p)*271 := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      omega
    · rw [primorial7] at hfront
      have hroot : Nat.sqrt 510510 ≤ 714 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))
      have hcount : Nat.primeCounting 714 ≤ 128 := by
        rw [← EKG.PatternCount.pc_correct 714 (by decide)]
        decide +kernel
      have hc := (Nat.monotone_primeCounting hroot).trans hcount
      have hK : K ≤ 800 := early_bound_small (j-1) 510510 800 hfront
        ((Nat.add_le_add_right (Nat.add_le_add_right hc 2) _).trans (by decide))
      have hp19 : 19 ≤ p := by simpa only [show 6+1 = 7 by decide, nth7] using hpnext
      have hg : 30030*(p-17) ≤ 1602*p := by
        calc
          _ ≤ (2*p)*(K+1) := by simpa only [primorial6, nth6, q] using hgap
          _ ≤ (2*p)*801 := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      omega
    · rw [primorial8] at hfront
      have hKb : K ≤ 12 * Nat.sqrt 9699690 + 732 := global_early_bound hfront
      have hKr : Nat.sqrt 9699690 ≤ 3114 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))
      have hK : K ≤ 38100 := by omega
      have hp23 : 23 ≤ p := by simpa only [show 7+1 = 8 by decide, nth8] using hpnext
      have hg : 510510*(p-19) ≤ 76202*p := by
        calc
          _ ≤ (2*p)*(K+1) := by simpa only [primorial7, nth7, q] using hgap
          _ ≤ (2*p)*38101 := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      omega

theorem large_case (n m : ℕ) (hn : 6 ≤ n) (hm : 1 ≤ m) (hc : (ekg m).primeFactors.card = n)
    (hfirst : ∀ j : ℕ, 1 ≤ j → j < m → (ekg j).primeFactors.card ≠ n) :
    ekg m = primorialFirst n := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i+1 := ⟨m-1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [ekg_model] at hc ⊢
  have hi : 2 ≤ i := by
    by_contra! hh
    have h0 : i = 0 ∨ i = 1 := by omega
    rcases h0 with rfl | rfl
    · rw [canonical.seed_zero, Nat.primeFactors_one, Finset.card_empty] at hc
      omega
    · rw [canonical.seed_one, Nat.prime_two.primeFactors, Finset.card_singleton] at hc
      omega
  apply large_omega_canonical (by omega : 5 ≤ k) hi hc
  intro j hj
  simpa only [ekg_model] using hfirst (j+1) (by omega) (by omega)

end EKGPriorPrimorial

section

namespace EKG.PrimorialFinite

open OMA.S_oeis_a065204 (ekg primorialFirst)

-- Zero-based values come from the A064413 b-file. Only the checks below
-- connect them to the noncomputable greedy sequence.
private def unpack (words : ℕ → ℕ) (i : ℕ) : ℕ :=
  (words (i / 16) >>> (16 * (i % 16))) % 65536

private def prefixSize : ℕ := 2207

private def valueLimit : ℕ := 3460

private def windowSize : ℕ := 5158

private def valueWords (i : ℕ) : ℕ :=
  if i < 138 then
    if i < 69 then
      if i < 34 then
        if i < 17 then
          if i < 8 then
            ([0x1800150007000e0012000f0005000a0008000c000900030006000400020001, 0x22002000240027000d001a001c00230019001e001b0021000b001600140010, 0x3600340032003000450017002e002c0028002d003900130026002a00330011, 0x400048005d001f003e00420057001d003a004600410037003c003f00310038, 0x560058004d00540051007b002900520050004c004e004b006f0025004a0044, 0x6300660068005b00620060008d002f005e005c0064005f0055005a0081002b, 0x7d00730078007500b1003b007600740070006e0072009f0035006a006c0069, 0x430086009a008f007900840080007c008c00850077007e00b7003d007a0082] : List ℕ).getD (i) 0
          else
            if i < 12 then
              ([0xa0009b00910096009300db00490092009000d50047008e0088008a008700c9, 0x5300a600a400aa00af00a100a800a500ed004f009e00a20099009c00980094, 0xba00b800be00b900c300a900b600b4010b005900b200b000ac00ae00ab00f9, 0xd200cf012f006500ca00c800cc00bb00c60123006100c200c400bd00c000bc] : List ℕ).getD (i - 8) 0
            else
              ([0x147006d00da00de0141006b00d600d400d000d80135006700ce00e000d900cb, 0xec00e800e600ee00dd00ea00e70153007100e200e400d100dc00d700cd00e1, 0x100010200ff017d007f00fe00f800fc00f300f600f400f200fa00f500eb00f0, 0x10c0114018900830106010e0109011300fd0108010501110103010a00f70104, 0x12401220120011e011c0118011d01a1008b0116011a0117019b008901120110] : List ℕ).getD (i - 12) 0
        else
          if i < 25 then
            ([0x1c50097012e013601310127012c012901bf0095012a01280134012d011f0126, 0x14601440140013c013e013b01d7009d013a0142012b01380130014301210132, 0x15e015701490150014d01f500a7014e014c014801600155013f014a01e900a3, 0xb3016601640162015f015c0159020700ad015a0158015601520154014f0145, 0x177017101740170016c016e016b021f00b5016a0172016d0163016801650219, 0x193017901860183023d00bf017e0180018f0169017c0178017601810173017a, 0x18b0195025500c7018e0192024f00c5018a01880184018c024300c1018201a0, 0x1a601b201ab019d01a401ad019701a2019c019a019e01870198019601940190] : List ℕ).getD (i - 17) 0
          else
            if i < 29 then
              ([0x1bc01ba01b801b601b401b001b301a9019f01ae01ac01a801aa01a7027900d3, 0x1cb02a900e301c601c401c801b501cc01c701bd01c2029d00df01be01c001b9, 0x1d801d601da02bb00e901d201d001d401d102af00e501ca01e401d901c301ce, 0x1ec02d300f101e201e602cd00ef01de01ea01e501db01e001dd01e301d501dc] : List ℕ).getD (i - 25) 0
            else
              ([0x1fa020601ff01f101f802f100fb01f601f401f001f201ef01fb01e101ee01e8, 0x2050210020d020301f90208020402010303010102020200020a01ed01fe01fc, 0x2220327010d021a0218021c021702120216021303150107020e020c0214021b, 0x224022e020f022002260221023f021102280225032d010f021e023c022f0215, 0x2440227023a034b01190232022c02340231023702290230022b033f0115022a] : List ℕ).getD (i - 29) 0
      else
        if i < 51 then
          if i < 42 then
            ([0x245024c036f0125024a02480242023e023802460351011b0236024002490235, 0x26002640261025b025e025c025a025602540258025d024702520250024e0253, 0x27d02630270026d03a50137026e0268026a02670399013302660262026c024d, 0x27f03b7013d027a02780274027c027303ab013902720280027b02710276026f, 0x29f028902940291028b028e028c028a028802850297027502860284027e0282, 0x3f3015102a202a00299028f029e029c0298029a03e1014b02960292029002aa, 0x411015b02b602b402b002b8029b02b202b502a702ae02ac02a802a402a602a3, 0x2c70423016102c202c002c402c10417015d02ba02bc02b702ad02cb02b102be] : List ℕ).getD (i - 34) 0
          else
            if i < 46 then
              ([0x2d602d402e402bf02d202d00435016702ce02cc02c802c602ec02db02b902ca, 0x2e002c902e802e5044d016f02de02e202d902dc02da02d502df02d102c302d8, 0x2e1030202fb02ed02f402f202f002f802f302e902ee02eb045f017502ea02e6, 0x185030a030803040306047d017f02fe02fc030002fd0471017b02f602fa02f7] : List ℕ).getD (i - 42) 0
            else
              ([0x323030d0318030f03120310030e0316031103070326031902ff030c0309048f, 0x32104b3019103220320031c03440331030b031e031b04a7018d031a0314032e, 0x32f033904cb01990332033603330341031f0330032c03170325032a03280324, 0x34e04e901a303460352034d03430348034503420340033e033c033a03380334, 0x35d050d01af035e0358035c0357035a034f03560350034c035404ef01a5034a] : List ℕ).getD (i - 46) 0
        else
          if i < 60 then
            if i < 55 then
              ([0x36e036c036903780353036a036803640383034903660363051301b103620360, 0x1bb0376037e038103670374037a0375037b036503700361036b0372052501b7, 0x37f038e03a3037d0390038d054301c10382038a038703790380037c03840531, 0x398039403b20391039c055b01c90392038c0388038603a70385039603930389] : List ℕ).getD (i - 51) 0
            else
              ([0x3a403a003c203b5039b03a8056d01cf039e03ac039d03a2039f056701cd039a, 0x59d01df03be03bc03ba03b803b603b003b403b1039503aa03ae057901d303a6, 0x5b501e703ce03c803cc03c903c303d803af03c603c403ca03c503bb03c003bd, 0x3e405c101eb03d603dc03e903d303de03d503db03cd03bf03d403d003d203cf, 0x3ee03ec03e803e303d903ed05d901f303e603e203ea03e703ff03c103e003da] : List ℕ).getD (i - 55) 0
          else
            if i < 64 then
              ([0x40d03eb03fc03f905f701fd03fa03f803f6040803dd03f403f203f005e501f7, 0x410040e040b0405040c0404040a041503ef040204000406040103f703fe041e, 0x41c041804200621020b0416042804210413041a061b020904120414041d0403, 0x43304380441042b0436042f04320430042e042c042a04260429041f04240422] : List ℕ).getD (i - 60) 0
            else
              ([0x446044a04470451043704440440043c043e043b0657021d043a04340442043d, 0x454045c0459045304560431044e044c04480452044b04670439045006690223, 0x2330466046404680465045b0460045e0478046d045704620687022d045a0458, 0x6b1023b0476049a04870461047406ab023904720470046c046a046e046b0699, 0x49504730484048606c3024104820480047e0479046f04830475047c047a0477] : List ℕ).getD (i - 64) 0
    else
      if i < 103 then
        if i < 86 then
          if i < 77 then
            ([0x49b06e1024b0496049404980491049f048504920490048e048a0488048c0489, 0x6f3025104a204aa04b9047b04a004ba04af049904a404a10497048d049c049e, 0x4bc070b025904b204b604bf04b504ab04b00705025704ae04ac04a804a604ad, 0x4c504ea04d904b704c804c604c404c004ce04a504c2071d025f04be04b804b4, 0x4da04d7073b026904d204cc04d404d1072f026504ca04d804d304c904bb04d0, 0x4e304ec04e804e404e204de04dc04e004dd0741026b04d604e604db04f104c3, 0x50104f304e504fa04fe04fb04e704f604f404f004f804f50765027704ee04f2, 0x28305060508050f0505051404ed05070783028105020500050a04df04fc0504] : List ℕ).getD (i - 69) 0
          else
            if i < 81 then
              ([0x51a05180512051c051907950287050e052004f70516051f04f9050c05100789, 0x548053b0521052e052b07b9029305260524051d05280523051e052207a7028d, 0x5490533053e053c05380536053a0537052d05320530052c053407bf0295052a, 0x544054c0561053f0550054b0541054607e302a10542054e054705390540053d] : List ℕ).getD (i - 77) 0
            else
              ([0x57e056b054505580555080102ab05560560053505540552054f07ef02a5054a, 0x569055f056a081902b305660592057b054d05640562055c055a055e05a30559, 0x56f057c057f0571056305780573057605740572058205530570056c0568056e, 0x58e058b084f02c5058a0586058405880585083702bd057a0580057505960589, 0x59c05a00597059a0598059005a2058d059b05a50583059405910587057d058c] : List ℕ).getD (i - 81) 0
        else
          if i < 94 then
            ([0x88502d705ae05b205af05a905b705a105ac05aa05a805a405a6086d02cf059e, 0x5c405c205c005bc05c805c305b905be05bb089702dd05ba05b605b405b005b8, 0x5ce05d605d305c505cc05e005b105d005cd05d705bd05ca05c708a902e305c6, 0x5e805e105e605e405e205df08cd02ef05de05da05d805d405d205dc08b502e7, 0x2f905f205f405f1060305dd05f005ec060405f905e305ee05eb08df02f505ea, 0x609090303010602060605fd060005fe05fc05f805f605ef060b05e905fa08eb, 0x613061806140610061605ed0612060f060c090f0305060a0608060e05ff05f5, 0x3130626062406270619062006360601061e061506330605061c061a0622061d] : List ℕ).getD (i - 86) 0
          else
            if i < 98 then
              ([0x63c0639062d0957031d063a06380634063206250630062e062c0628062a0939, 0x65106430635064a0646064406480645063f0642063e0640063b0631064f0629, 0x6620637065c0658065a0981032b06560654097b032906520650064c064e064b, 0x337066e066c099f0335066a0668066d065f066606640660065d06630659065e] : List ℕ).getD (i - 94) 0
            else
              ([0x6a6068f06610678067509b1033b0676067406700688067d06670672066f09a5, 0x68206a0066b068a068d06730680068406810677067c067e067b09b7033d067a, 0x69c069806940692069609d50347068e068c069a0695068b0686069006930671, 0x6b406a706c1069b06ae09ff035506aa06a806a406a2069f06a506970689069e, 0x6bd0a11035b06b606b806e3069106ba06b70a0b035906b206b006ac06b306a9] : List ℕ).getD (i - 98) 0
      else
        if i < 120 then
          if i < 111 then
            ([0x6c906d506bf06ca06c806c406c206e806d706b506c60a1d035f06be06bc06c0, 0x36d06da06d406d806db06d106c706d606cf06d206d006ce070606e906af06cc, 0x6ea06e70a59037306e606f206eb06dd06e40a53037106e206e006dc06de0a47, 0x6fe06f906fc06f806f606fa06cb06f006ed0a65037706ee06ec06f406ef06e5, 0x712070d07170701070c070a0704070e06ff07080703071c070f06f507020700, 0x72a0715070707230aad038f071e071807200aa1038b0716071a071107140710, 0x397072e0728074e073d071b072c0729074707190730072b0721072607240722, 0xae303a107420740073e073c073a073507500743072d07380736073407320ac5] : List ℕ).getD (i - 103) 0
          else
            if i < 115 then
              ([0x754074d0afb03a90752074c0748074a07530749073f07310746076007250744, 0x768075f07700769075b0762075e075c076c073307590b0703ad075a07580756, 0xb2b03b90772076a07740b1903b30766076e076b07710767075d078f07390764, 0x786078407a007630782078a077b0780077e077c077807760785076f077a0777] : List ℕ).getD (i - 111) 0
            else
              ([0x794079007980b5503c7078e078807b807a5077f0792078107a30775078c077d, 0x7a40b7303d107a2079c079a079307a107c507ab0791079e079b0b6103cb0796, 0x7b207c407bd07af07b6078707b00b8503d707ae07ac07aa07ad079907a807a6, 0x7b707c607c007c20b9d03df07be07ba07d207c707b107bc07b307d1079707b4, 0x7d507da07d807d607d407d007cc07de07a907ce0baf03e507ca07c807cb07c1] : List ℕ).getD (i - 115) 0
        else
          if i < 129 then
            if i < 124 then
              ([0xbdf03f507ea07e807ec07e90bd303f107e207e607dd07d707e007dc07e407df, 0x80207fd07f307fe07fb0bf103fb07f607f407f007f807f507e707d907ee07f2, 0x8110803080a0807081307f90806080007fc082a081707f108040bf703fd07fa, 0x7ff08160c1b04090812081a0809081407e50810080d0c150407080e0808080c] : List ℕ).getD (i - 120) 0
            else
              ([0x82408620845080b08280825081b08200822081f0c2d040f081e081c0818082d, 0x41b0836083a0c4b041908320830083e0839082f08340831082b082e082c0826, 0x84c0849083b084208460843085b081d083c08380856084b08350840083d0c51, 0x8470854085808550c750427084e08500857084d08520c6f0425084a08480844, 0x87a0875086b08700867086a0868086608640860085e0c87042d085a085c0861] : List ℕ).getD (i - 124) 0
          else
            if i < 133 then
              ([0xcbd043f087e0878087c08790873087f08890863087608740872086e086c0865, 0x88b0cc904430886088408a20895087b08880891086f08800898088d08770882, 0x893089d088f08810896089a0cdb044908920890088c08940ccf0445088a088e, 0x8aa08a808a408b2087d08a608a308a00ced044f089e089c08c2088708ac08a7] : List ℕ).getD (i - 129) 0
            else
              ([0x45d08ba08be08bb08b108b608b408b008ae08f608d7089908b808af0cff0455, 0x8cf08c508ca08c70d29046308c608bc08c008b908ab08d508b308c408c10d17, 0x8c908d608d30d3b046908d208dc08ff08a108d008e508b708ce08cc08c808d4, 0x8ed08f208f008ee08ec08ea08e808e608e408e208e008da08d808de08d908e3, 0x9060d8304810902090008fd0d7d047f08fe08fc08fa08f808f408f108f7] : List ℕ).getD (i - 133) 0
  else 0

private def rankWords (i : ℕ) : ℕ :=
  if i < 217 then
    if i < 108 then
      if i < 54 then
        if i < 27 then
          if i < 13 then
            if i < 6 then
              ([0xa000c001b00060013000800050007000d000300090002000400010000089f, 0x3c0016003800190015001a0017000f002a0012000e00110024000b00200010, 0x580029002600280050002200490027001c00230042001d0018001f0014001e, 0x32003b00720033006a0037002500300034002f0063002e0021002d0031002c, 0x960045004d0046004400410089003e00850036002b0040007f003a0035003f, 0x540057003d0056005c005200a6004e0039004f0053004c009f0048004b0047] : List ℕ).getD (i) 0
            else
              ([0x43006600ce006100ca00620060005d00c4005e00bc0055005f005b00b5005a, 0xeb0074006f0078004a0071007b006d00750069006c0068006e006500d70067, 0x7c00840059007701070082010200830081007e0076007a00fc007000510079, 0x64009501280092008e007d00930091011e008c01160090008b0088008d0087, 0x9b00a2014700a300a1009c00aa00990139009e0098009d01300094009a008f, 0x16a00ad00b200b000b800af00ac00ae007300a9015700a8014f00a5006b00a4, 0xbe00c300d100b900c000bb008000ba017c00b7017800b300ab00b4017200b1] : List ℕ).getD (i - 6) 0
          else
            if i < 20 then
              ([0x1a300cc00db00d3008a00cd00c100c600d200c9008600c8019000bf00d400c7, 0x1c900dc009700df00e100da01bb00de00d900dd01b500d501ad00d600d000c2, 0xed00ea00f700e801d900e300a000e900f100e600e200e500e700e401cd00e0, 0x20400fa01fd00ff00a700f200f900f601f400fb00f500f000f300ee01e600ef, 0x111010c0109010b02240105021b010a01040106021100fe00f8010100f40100, 0xbd011d011201190125011501180114011a0110022c010f00b6010e0121010d, 0x133012b025d012c012a012702560124024a011c00c5011302440120011b0123] : List ℕ).getD (i - 13) 0
            else
              ([0x1410138013b013702740132013d013600cf012f0140012e0122012600cb012d, 0x14b013f0297014a028e014601490145013e01440134014200d80143027e013c, 0x2ba015a0154015b015901560166015202a8014e0151014d0153014c029d0135, 0x2d9016900ec016502d30160016e0164015f016302c2015d01610155015e015c, 0x167017b02f30174017f017700fd01760184016d02df0175016c017101620168, 0x1970185018c018701030186030c018301890182017e0181016f017a02fd0180, 0x32d0196018a0195018d0193019801940192018f0321018b031d018801080170] : List ℕ).getD (i - 20) 0
        else
          if i < 40 then
            if i < 33 then
              ([0x11701a201a6019f034f019e01a0019d0340019c01a9019b0199018e0332019a, 0x37801b0037101a801af01b4036901aa01a701ac011f01ab01b101a5035801a1, 0x38e01c801c301c001c501bd01b201bf012901be01c101b8038101ba01b701b9, 0x1d401d101e201cf03ad01c7013101d0039e01cb01c601b301c201cc01d201c4, 0x1dd01e103ca01e001d301df01eb01db03c001d8013a01d703b801d501dc01d6, 0x20d01f301ed01f203eb01e303e401ea014801de01ef01e901ec01e501e801e4] : List ℕ).getD (i - 27) 0
            else
              ([0x1580203040401fa01f001fc015001fb01f901f7020001f101f601f8020801ee, 0x201020e042202190213021002150207021e020b0206020f041001ff020a020c, 0x2090228016b0202043e021d043702270216022302200218042f021a02170214, 0x17902310240022e045d022b0221022a02340226022f021f01730229044a0222, 0x483023b0235023a023c0239047d023604750238017d023702300233046e0232, 0x2500249024c024104a50247049c0248024602430496023e024e0242023d023f, 0x25f0261024f02590253025c0191025b04b202510264025a025802550252024d] : List ℕ).getD (i - 33) 0
          else
            if i < 47 then
              ([0x27a026a04e00269026b0268026e026704d902630266026204cf026004c60254, 0x26f027901a4027802890276027b02770265027304f1026d04e90272026c0271, 0x1b60285029302840519027001ae028302860281051102820280027d0506027c, 0x2ac02900545029501bc029602a1028a0294028d0287028c052b02880291028b, 0x56102a701ca02a6029202a002be02a5029f02a4054c029a02b1029c0299029b, 0x2b302b9057502b602a202b502b702b0056e02af02b402ae01ce02ab02b202aa, 0x59802c502cc02a302c402c102c602bd059002c002bc02ad058102b802cf02bf] : List ℕ).getD (i - 40) 0
            else
              ([0x2e302d802d502d702cd02d105af02c802d002d205a102cb02c702ca01da02c9, 0x2ec02e902ee02e202f702de02e102dd02e602db05c502dc01e702ce05bd02d6, 0x30702f605eb02fa02f502f202e402ed030402e801f502f105df02eb02e702ea, 0x30f02f002050305060903020605030101fe02e50303030002ef02fc02ff02fb, 0x21203140631031306290312030e0311061f030a061b03100309030b02f80306, 0x327031f031a0324021c0320033603180649031c031702f90319031603080315, 0x673032c032f032a066d03280665032b0329032606590323033b031b02250325] : List ℕ).getD (i - 47) 0
      else
        if i < 81 then
          if i < 67 then
            if i < 60 then
              ([0x22d033f068f033e0343033a033d0339034b0335034603380334033103440330, 0x35f034d035c0352034703490354033c06a5034e0348034a069c034206950345, 0x6ca035e035a036706c5035603600366035503650363035103370357034c0353, 0x37303770375036b037b03700245036f06df03620385036e03610368036c035b, 0x3970383070303760257038406fc037a03640380024b037f035d037406ee037e, 0x3a4038d0390038c0392038b071e038a025e0389037c03870719036d03860388] : List ℕ).getD (i - 54) 0
            else
              ([0x3a0039d03a5039b07410394039a039c073b0396039303950399037d03b20391, 0x76a03a803c503ab03a603b003bb0398075703ac03a703a303a903a1074d03a2, 0x3d703bf03ba03be03ce03b503aa03bd03b403b7077403af03bc03b6027503b1, 0x3b303d107a103cd079903c903cc03c803d203c7078e03c4027f03c3078803c2, 0x7c403de03cf03db03dd03d907bc03c607b303d403dc03da03e003d603d303d5, 0x3f203d003e103ef07df03e607db03ee029803ea03d803e203e703e3028f03df, 0x3fa03f7080303f603fc03f503f303e907fa03f407f303f1029e03f003e803ed] : List ℕ).getD (i - 60) 0
          else
            if i < 74 then
              ([0x81e04070400040804060403041303fe040b03fb02a9040203ff03f9041a03f8, 0x846041902bb04180415040e08380417040d040f0832040a082d040103fd0409, 0x2c30428085f041e042a0421041d04200425041b0850041f041c0416040c0412, 0x44504320426043404310433087b042c0414042e042b042d086a0424043a0429, 0x897044702da0442046a0441044604270440043d04430439044e043602d40435, 0x2e0045404620451089f045304500452043b044c0457044d04440449089c0448, 0x4580460089f0461045f043c0466045a0463045c044f045b089f045604590455] : List ℕ).getD (i - 67) 0
            else
              ([0x4670474047004730478046c089f047202f4047104860465089f046d04640469, 0x47a0482089f047f04910468046b0481048c047b0479048002fe047c089f0477, 0x89f0487089f049a030d04950492048b089f048a048f048904a00485089f0488, 0x4c204aa04a704a904a2049f048d0494049e04a4089f04990493049b04980490, 0x32204b104c904ae089f048e031e04ad04b904a304bd04ac04af04ab089f04a8, 0x89f04bb089f04c104ba04bc04d304b504d604b804b404b704be04b004a104b6, 0x4cc04d8032e04d2089f04c3089f04cd04c804ce04cb04c0089f04c504bf04c4] : List ℕ).getD (i - 74) 0
        else
          if i < 94 then
            if i < 87 then
              ([0x4d404e304e604dc089f04df04db04de089f04d5089f04ca033304dd089f04d1, 0x89f04ec04f704f404eb04f0089f04e5089f04e8034104e704e404e204ed04d7, 0x50c04fd050004fc04ee04f9050204fb04f804fa051604f304fe04f6035004f5, 0x51305040527050e050a051004ff04ef05030508051d050f0359050505090501, 0x52e0522089f0524036a05230520051c089f0518051b051505340514089f050b, 0x53f053003790532051e052d052f05310372052a089f0526053b0525050d0517] : List ℕ).getD (i - 81) 0
            else
              ([0x53d051f0551053e052805440382053a089f05380542053705390536053c0533, 0x89f054f05580550054e054b054005480552054a0547054905550535089f0543, 0x89f0560038f055f0557055c089f055b055d0541089f0554089f05290553055a, 0x56b056d089f0567089f0566056a0565089f056305560564052105590568055e, 0x89f05780585057c057705740579057005690573039f0572089f056c05890571, 0x89f058f0587058b089f0584089f057b05830580058c057f057a057e03ae057d, 0x59a059705aa0592089f059603b905950586058e089f0594058d0593089f0588] : List ℕ).getD (i - 87) 0
          else
            if i < 101 then
              ([0x5b405a405ca05a805a305a005b2059f089f059d03c1059c05a5059b059e058a, 0x5c105b805ba05b7089f05b105a605b603cb05b505c005ad089f05ae05ac05a9, 0x5c805c2089f05c705b305c405bf05c3089f05bb05d405a705ab05bc05d805b9, 0x89f05d705d005d303e505d205db05ce089f05cb05d605cd05cf05c9089f05cc, 0x89f05e405ed05e3089f05e105f005e205dc05de05e605dd089f05d103ec05da, 0x5f705f5089f05ef05f305ea05ee05e9060e05d905fd05e805d505e705f205e5, 0x5f10601089f0602060005fc089f05f9089f05fb05f805fa05fe05f6089f05f4] : List ℕ).getD (i - 94) 0
            else
              ([0x61706100613060d089f060b0611060c04050608089f0607089f060405ff0603, 0x621061e0618061d063d061a0411061906230616089f06150612060f062d0614, 0x89f06340624063506330630089f062c06360628062b0627063a062206400626, 0x62e0648063b06470644063c0651062504230643089f0638089f063f06370639, 0x6540650089f064f065c06460430064e0652064b0645064d0641064c06690642, 0x681065b089f06620438065806600657065e062f06530656089f0655089f063e, 0x67d0672066f0671089f0668089f066b0667066c0676065f06610664043f0663] : List ℕ).getD (i - 101) 0
    else
      if i < 162 then
        if i < 135 then
          if i < 121 then
            if i < 114 then
              ([0x6870684089f068006a9067c067f067b06890675089f067a044b0679065d0670, 0x89f069106980692068b068e089f068c06770688067e068d089f0686068a0685, 0x6a106a406a706a30699069f06820678069e069b06a00697066a0694045e0693, 0x6b706af089f06ad089f06aa06ae06ac089f06ab06b206a2046f069a089f06a8, 0x6b306b806be06bb047e06ba089f06b606cd0683047606b906b506b106bc06b0, 0x89f06c9048406b406da06c306d606c806bd06c406ce06c1089f06bf06c206c0] : List ℕ).getD (i - 108) 0
            else
              ([0x49706de06e506d906d406cf06d806dd089f06d206f106d106cc06d006d306c7, 0x6f506eb06db06ea049d06e9071106e4089f06e306e806e2070606e106f406d5, 0x89f06dc06fe06fa089f06f806f606f906d706f3089f06f006e606ed04a606ec, 0x70e070907130708070b070207050701089f0700089f06ff06f706fb089f06e7, 0x7220717089f07070716071c070c070f0714071804b30710072c070a089f06f2, 0x73607270730072607290721089f0725072007240732071b089f071d0715070d, 0x712073a089f0731089f072a04d00739075a072f0723072e04c7072b07340728] : List ℕ).getD (i - 114) 0
          else
            if i < 128 then
              ([0x89f0744089f074b0743074a0752073d0761074004da073f074907350745073e, 0x75c075607530755074607540777075104e107500737074f0733074c0748072d, 0x4f20769075d0764089f076804ea0738076f075b089f07600763075f07650759, 0x89f0776089f077907710773089f07720766076e0747075e089f076c0770076d, 0x780077807850782089f077e0792077d0784077c077f077b089f07670762077a, 0x5120791089f078b089f078d078a078c0793078607b7078105070787089f0783, 0x7bf079c079e07a7079b07a007aa0795089f079807940797079d079007a40796] : List ℕ).getD (i - 121) 0
            else
              ([0x89f07b207b507b007cc07ad07b907b107ac07a9089f07a307ae079f051a07a8, 0x7c607c307e807c207c907ba052c07c107a507be089f07b807ab07bb07af07b6, 0x7d607d207c007d107d307a6089f07cb089f07d007ca07cf089f07c7089f07c8, 0x89f07d807e107e707ed07dd07d707e6054607de07e307d5089f07da07d407d9, 0x54d07f907f607ef07e407f207ee07f107ff07eb07cd07f007ea07ec089f07e2, 0x89f0805089f080107e90802089f07fd07f707e507fc07fe089f07f5089f07f8, 0x825081205620811080d080a089f0809080b080808100807081607ce08000806] : List ℕ).getD (i - 128) 0
        else
          if i < 148 then
            if i < 141 then
              ([0x818081d084b081b0828080f081a081c08210815080e081408190813089f080c, 0x83d083008220835082f0831081708270842082c056f082b089f0820083c0824, 0x89f0845083e0844089f083a085408230576083b08290834083f083708260836, 0x8520857089f08410865084f0582084e0840084a089f084d0849082a08770848, 0x89f085d089f0868085c085e086608530874085a059108590863084c085b0858, 0x86f087305990872089f086d087f0871086c0869086e0862089f084308610867] : List ℕ).getD (i - 135) 0
            else
              ([0x5a20882089f0879089f0884088108830855087e08640870087d087a089f0876, 0x89f088c088f088b05b0088a089f0889089f08880875088708800886089f0885, 0x878089608990895089f0894089f089308900856089f0892089f088e0891088d, 0x5c6089f089f089f089f089f089f089f089f089e089f089f05be089b089f089a, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f05e0089f089f089f089f089f089f089f089f089f] : List ℕ).getD (i - 141) 0
          else
            if i < 155 then
              ([0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f05ec089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f0606089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f060a089f, 0x61c089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f0620089f089f089f089f089f] : List ℕ).getD (i - 148) 0
            else
              ([0x89f089f089f089f089f089f089f089f0632089f089f089f089f089f062a089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f064a089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x65a089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f0666089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f0674089f089f089f089f089f089f089f089f089f089f089f066e089f] : List ℕ).getD (i - 155) 0
      else
        if i < 189 then
          if i < 175 then
            if i < 168 then
              ([0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f0690089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f069d089f089f089f089f089f0696089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f06a6089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f] : List ℕ).getD (i - 162) 0
            else
              ([0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f06cb089f089f089f089f089f089f089f089f089f089f089f06c6089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f06e0089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f06ef089f089f089f] : List ℕ).getD (i - 168) 0
          else
            if i < 182 then
              ([0x89f089f089f089f06fd089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f0704089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f071a089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f071f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f073c089f089f089f089f089f] : List ℕ).getD (i - 175) 0
            else
              ([0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f0742089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f074e089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f0758089f089f089f089f089f, 0x89f089f076b089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x775089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f] : List ℕ).getD (i - 182) 0
        else
          if i < 203 then
            if i < 196 then
              ([0x78f089f089f089f089f089f089f089f089f089f089f089f0789089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f07a2089f089f089f089f089f079a089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f07bd089f089f089f089f089f07b4089f089f089f089f089f, 0x89f089f07c5089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f] : List ℕ).getD (i - 189) 0
            else
              ([0x89f089f089f089f07dc089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f07e0089f, 0x7f4089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f07fb089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f0804089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f] : List ℕ).getD (i - 196) 0
          else
            if i < 210 then
              ([0x89f089f081f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x833089f089f089f089f089f082e089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f0839089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f0847089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x851089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f0860089f089f089f089f089f089f089f] : List ℕ).getD (i - 203) 0
            else
              ([0x89f089f089f089f089f089f086b089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f087c089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f089f089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89f089f0898089f089f089f089f089f089f089f089f089f089f089f089f089f, 0x89d089f089f089f] : List ℕ).getD (i - 210) 0
  else 0

private def offsetWords (i : ℕ) : ℕ :=
  if i < 217 then
    if i < 108 then
      if i < 54 then
        if i < 27 then
          if i < 13 then
            if i < 6 then
              ([0xb6a00000a9900000000000009500000078300000481000000000000, 0xdcf00000d81000000000000000000000d1c0000000000000ca300000c1c0000, 0xec40000000000000e8f00000e560000000000000e1900000000000000000000, 0xf4700000f1f000000000000000000000ef500000000000000000000, 0xfcf000000000000000000000faf00000f8e0000000000000f6b000000000000, 0x1008000000000000000000000fec000000000000] : List ℕ).getD (i) 0
            else
              ([0x107e0000106800000000000010510000103a00000000000010220000, 0x10a8000000000000000000000000000000000000000000000000000010940000, 0x10de000010cd0000000000000000000010bb000000000000, 0x110f0000000000000000000010ff000010ef00000000000000000000, 0x113a00000000000000000000112c000000000000111d000000000000, 0x1161000000000000000000000000000000000000115500001148000000000000, 0x11860000117a000000000000116e0000] : List ℕ).getD (i - 6) 0
          else
            if i < 20 then
              ([0x119c000000000000000000000000000000000000000000001192000000000000, 0x11c40000000000000000000011ba00000000000011b0000011a6000000000000, 0x11d800000000000000000000000000000000000011ce0000, 0x11fd000011f40000000000000000000011eb0000000000000000000011e20000, 0x12180000120f000000000000120600000000000000000000, 0x122100000000000000000000, 0x12410000000000001239000012310000000000001229000000000000] : List ℕ).getD (i - 13) 0
            else
              ([0x124900000000000000000000000000000000000000000000, 0x125b00001255000000000000000000000000000000000000124f0000, 0x126d000000000000000000000000000012670000000000000000000012610000, 0x1280000000000000127900000000000000000000127300000000000000000000, 0x128d0000000000000000000000000000128700000000000000000000, 0x1299000000000000000000000000000012930000, 0x12ab00000000000000000000000000000000000012a50000129f000000000000] : List ℕ).getD (i - 20) 0
        else
          if i < 40 then
            if i < 33 then
              ([0x12bd00000000000012b70000000000000000000012b10000, 0x12d4000012cf00000000000012c9000000000000000000000000000012c30000, 0x12de0000000000000000000000000000000000000000000012d9000000000000, 0x12e800000000000012e30000000000000000000000000000, 0x12f70000000000000000000012f200000000000012ed000000000000, 0x1301000012fc000000000000000000000000000000000000] : List ℕ).getD (i - 27) 0
            else
              ([0x13060000000000000000000000000000000000000000000000000000, 0x1310000000000000000000000000000000000000130b000000000000, 0x131f0000131a000000000000000000001315000000000000, 0x132700000000000000000000000000000000000013240000, 0x13330000000000000000000013300000132d00000000000000000000132a0000, 0x133c00001339000000000000133600000000000000000000, 0x133f0000000000000000000000000000] : List ℕ).getD (i - 33) 0
          else
            if i < 47 then
              ([0x134b0000000000000000000013480000000000001345000013420000, 0x13510000134e000000000000, 0x135a00000000000000000000135700000000000013540000, 0x1360000000000000000000000000000000000000135d000000000000, 0x1366000000000000000000000000000000000000136300000000000000000000, 0x136c0000000000000000000013690000000000000000000000000000, 0x137500000000000000000000000000001372000000000000136f000000000000] : List ℕ).getD (i - 40) 0
            else
              ([0x137b000000000000137800000000000000000000, 0x1381000000000000137e0000, 0x13870000000000000000000000000000000000001384000000000000, 0x138d0000138a000000000000000000000000000000000000, 0x13990000139600000000000013930000139000000000000000000000, 0x139c0000000000000000000000000000, 0x13a800000000000013a5000013a2000000000000139f00000000000000000000] : List ℕ).getD (i - 47) 0
      else
        if i < 81 then
          if i < 67 then
            if i < 60 then
              ([0x13ab0000000000000000000000000000000000000000000000000000, 0x13b400000000000013b1000013ae0000, 0x13ba00000000000013b700000000000000000000000000000000000000000000, 0x13bd0000000000000000000000000000, 0x13c600000000000013c3000000000000000000000000000013c00000, 0x13cc0000000000000000000013c9000000000000] : List ℕ).getD (i - 54) 0
            else
              ([0x13d200000000000013cf0000000000000000000000000000, 0x13db000000000000000000000000000013d80000000000000000000013d50000, 0x13de00000000000000000000, 0x13ea000013e70000000000000000000013e400000000000013e10000, 0x13f30000000000000000000013f0000013ed0000000000000000000000000000, 0x13f9000013f6000000000000000000000000000000000000, 0x14020000000000000000000013ff000013fc00000000000000000000] : List ℕ).getD (i - 60) 0
          else
            if i < 74 then
              ([0x1405000000000000000000000000000000000000000000000000000000000000, 0x141100000000000000000000140e000000000000140b00001408000000000000, 0x14170000000000000000000000000000141400000000000000000000, 0x141d00000000000000000000141a000000000000, 0x1420000000000000000000000000000000000000000000000000000000000000, 0x14230000, 0x0] : List ℕ).getD (i - 67) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 74) 0
        else
          if i < 94 then
            if i < 87 then
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 81) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 87) 0
          else
            if i < 101 then
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 94) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 101) 0
    else
      if i < 162 then
        if i < 135 then
          if i < 121 then
            if i < 114 then
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 108) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 114) 0
          else
            if i < 128 then
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 121) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 128) 0
        else
          if i < 148 then
            if i < 141 then
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 135) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 141) 0
          else
            if i < 155 then
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 148) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 155) 0
      else
        if i < 189 then
          if i < 175 then
            if i < 168 then
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 162) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 168) 0
          else
            if i < 182 then
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 175) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 182) 0
        else
          if i < 203 then
            if i < 196 then
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 189) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 196) 0
          else
            if i < 210 then
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 203) 0
            else
              ([0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : List ℕ).getD (i - 210) 0
  else 0

private def windowKey (z : ℕ) : ℕ × ℕ :=
  if z < 4850 then
    if z < 4508 then
      if z < 4104 then
        if z < 3609 then
          if z < 2922 then
            if z < 1923 then
              if z < 1153 then
                (2, z - 0)
              else
                (3, z - 1153)
            else
              if z < 2384 then
                (5, z - 1923)
              else
                if z < 2713 then
                  (7, z - 2384)
                else
                  (11, z - 2713)
          else
            if z < 3356 then
              if z < 3100 then
                (13, z - 2922)
              else
                if z < 3235 then
                  (17, z - 3100)
                else
                  (19, z - 3235)
            else
              if z < 3457 then
                (23, z - 3356)
              else
                if z < 3535 then
                  (29, z - 3457)
                else
                  (31, z - 3535)
        else
          if z < 3911 then
            if z < 3780 then
              if z < 3670 then
                (37, z - 3609)
              else
                if z < 3727 then
                  (41, z - 3670)
                else
                  (43, z - 3727)
            else
              if z < 3829 then
                (47, z - 3780)
              else
                if z < 3871 then
                  (53, z - 3829)
                else
                  (59, z - 3871)
          else
            if z < 4015 then
              if z < 3947 then
                (61, z - 3911)
              else
                if z < 3982 then
                  (67, z - 3947)
                else
                  (71, z - 3982)
            else
              if z < 4047 then
                (73, z - 4015)
              else
                if z < 4076 then
                  (79, z - 4047)
                else
                  (83, z - 4076)
      else
        if z < 4351 then
          if z < 4244 then
            if z < 4177 then
              if z < 4130 then
                (89, z - 4104)
              else
                if z < 4154 then
                  (97, z - 4130)
                else
                  (101, z - 4154)
            else
              if z < 4200 then
                (103, z - 4177)
              else
                if z < 4222 then
                  (107, z - 4200)
                else
                  (109, z - 4222)
          else
            if z < 4301 then
              if z < 4264 then
                (113, z - 4244)
              else
                if z < 4283 then
                  (127, z - 4264)
                else
                  (131, z - 4283)
            else
              if z < 4318 then
                (137, z - 4301)
              else
                if z < 4335 then
                  (139, z - 4318)
                else
                  (149, z - 4335)
        else
          if z < 4437 then
            if z < 4396 then
              if z < 4367 then
                (151, z - 4351)
              else
                if z < 4381 then
                  (157, z - 4367)
                else
                  (163, z - 4381)
            else
              if z < 4410 then
                (167, z - 4396)
              else
                if z < 4424 then
                  (173, z - 4410)
                else
                  (179, z - 4424)
          else
            if z < 4474 then
              if z < 4449 then
                (181, z - 4437)
              else
                if z < 4462 then
                  (191, z - 4449)
                else
                  (193, z - 4462)
            else
              if z < 4486 then
                (197, z - 4474)
              else
                if z < 4498 then
                  (199, z - 4486)
                else
                  (211, z - 4498)
    else
      if z < 4711 then
        if z < 4623 then
          if z < 4568 then
            if z < 4538 then
              if z < 4518 then
                (223, z - 4508)
              else
                if z < 4528 then
                  (227, z - 4518)
                else
                  (229, z - 4528)
            else
              if z < 4548 then
                (233, z - 4538)
              else
                if z < 4558 then
                  (239, z - 4548)
                else
                  (241, z - 4558)
          else
            if z < 4596 then
              if z < 4578 then
                (251, z - 4568)
              else
                if z < 4587 then
                  (257, z - 4578)
                else
                  (263, z - 4587)
            else
              if z < 4605 then
                (269, z - 4596)
              else
                if z < 4614 then
                  (271, z - 4605)
                else
                  (277, z - 4614)
        else
          if z < 4673 then
            if z < 4649 then
              if z < 4632 then
                (281, z - 4623)
              else
                if z < 4641 then
                  (283, z - 4632)
                else
                  (293, z - 4641)
            else
              if z < 4657 then
                (307, z - 4649)
              else
                if z < 4665 then
                  (311, z - 4657)
                else
                  (313, z - 4665)
          else
            if z < 4693 then
              if z < 4681 then
                (317, z - 4673)
              else
                if z < 4687 then
                  (331, z - 4681)
                else
                  (337, z - 4687)
            else
              if z < 4699 then
                (347, z - 4693)
              else
                if z < 4705 then
                  (349, z - 4699)
                else
                  (353, z - 4705)
      else
        if z < 4785 then
          if z < 4749 then
            if z < 4729 then
              if z < 4717 then
                (359, z - 4711)
              else
                if z < 4723 then
                  (367, z - 4717)
                else
                  (373, z - 4723)
            else
              if z < 4736 then
                (379, z - 4729)
              else
                if z < 4743 then
                  (383, z - 4736)
                else
                  (389, z - 4743)
          else
            if z < 4767 then
              if z < 4755 then
                (397, z - 4749)
              else
                if z < 4761 then
                  (401, z - 4755)
                else
                  (409, z - 4761)
            else
              if z < 4773 then
                (419, z - 4767)
              else
                if z < 4779 then
                  (421, z - 4773)
                else
                  (431, z - 4779)
        else
          if z < 4820 then
            if z < 4803 then
              if z < 4791 then
                (433, z - 4785)
              else
                if z < 4797 then
                  (439, z - 4791)
                else
                  (443, z - 4797)
            else
              if z < 4809 then
                (449, z - 4803)
              else
                if z < 4815 then
                  (457, z - 4809)
                else
                  (461, z - 4815)
          else
            if z < 4835 then
              if z < 4825 then
                (463, z - 4820)
              else
                if z < 4830 then
                  (467, z - 4825)
                else
                  (479, z - 4830)
            else
              if z < 4840 then
                (487, z - 4835)
              else
                if z < 4845 then
                  (491, z - 4840)
                else
                  (499, z - 4845)
  else
    if z < 5014 then
      if z < 4942 then
        if z < 4906 then
          if z < 4880 then
            if z < 4865 then
              if z < 4855 then
                (503, z - 4850)
              else
                if z < 4860 then
                  (509, z - 4855)
                else
                  (521, z - 4860)
            else
              if z < 4870 then
                (523, z - 4865)
              else
                if z < 4875 then
                  (541, z - 4870)
                else
                  (547, z - 4875)
          else
            if z < 4895 then
              if z < 4885 then
                (557, z - 4880)
              else
                if z < 4890 then
                  (563, z - 4885)
                else
                  (569, z - 4890)
            else
              if z < 4900 then
                (571, z - 4895)
              else
                if z < 4903 then
                  (577, z - 4900)
                else
                  (587, z - 4903)
        else
          if z < 4924 then
            if z < 4915 then
              if z < 4909 then
                (593, z - 4906)
              else
                if z < 4912 then
                  (599, z - 4909)
                else
                  (601, z - 4912)
            else
              if z < 4918 then
                (607, z - 4915)
              else
                if z < 4921 then
                  (613, z - 4918)
                else
                  (617, z - 4921)
          else
            if z < 4933 then
              if z < 4927 then
                (619, z - 4924)
              else
                if z < 4930 then
                  (631, z - 4927)
                else
                  (641, z - 4930)
            else
              if z < 4936 then
                (643, z - 4933)
              else
                if z < 4939 then
                  (647, z - 4936)
                else
                  (653, z - 4939)
      else
        if z < 4978 then
          if z < 4960 then
            if z < 4951 then
              if z < 4945 then
                (659, z - 4942)
              else
                if z < 4948 then
                  (661, z - 4945)
                else
                  (673, z - 4948)
            else
              if z < 4954 then
                (677, z - 4951)
              else
                if z < 4957 then
                  (683, z - 4954)
                else
                  (691, z - 4957)
          else
            if z < 4969 then
              if z < 4963 then
                (701, z - 4960)
              else
                if z < 4966 then
                  (709, z - 4963)
                else
                  (719, z - 4966)
            else
              if z < 4972 then
                (727, z - 4969)
              else
                if z < 4975 then
                  (733, z - 4972)
                else
                  (739, z - 4975)
        else
          if z < 4996 then
            if z < 4987 then
              if z < 4981 then
                (743, z - 4978)
              else
                if z < 4984 then
                  (751, z - 4981)
                else
                  (757, z - 4984)
            else
              if z < 4990 then
                (761, z - 4987)
              else
                if z < 4993 then
                  (769, z - 4990)
                else
                  (773, z - 4993)
          else
            if z < 5005 then
              if z < 4999 then
                (787, z - 4996)
              else
                if z < 5002 then
                  (797, z - 4999)
                else
                  (809, z - 5002)
            else
              if z < 5008 then
                (811, z - 5005)
              else
                if z < 5011 then
                  (821, z - 5008)
                else
                  (823, z - 5011)
    else
      if z < 5086 then
        if z < 5050 then
          if z < 5032 then
            if z < 5023 then
              if z < 5017 then
                (827, z - 5014)
              else
                if z < 5020 then
                  (829, z - 5017)
                else
                  (839, z - 5020)
            else
              if z < 5026 then
                (853, z - 5023)
              else
                if z < 5029 then
                  (857, z - 5026)
                else
                  (859, z - 5029)
          else
            if z < 5041 then
              if z < 5035 then
                (863, z - 5032)
              else
                if z < 5038 then
                  (877, z - 5035)
                else
                  (881, z - 5038)
            else
              if z < 5044 then
                (883, z - 5041)
              else
                if z < 5047 then
                  (887, z - 5044)
                else
                  (907, z - 5047)
        else
          if z < 5068 then
            if z < 5059 then
              if z < 5053 then
                (911, z - 5050)
              else
                if z < 5056 then
                  (919, z - 5053)
                else
                  (929, z - 5056)
            else
              if z < 5062 then
                (937, z - 5059)
              else
                if z < 5065 then
                  (941, z - 5062)
                else
                  (947, z - 5065)
          else
            if z < 5077 then
              if z < 5071 then
                (953, z - 5068)
              else
                if z < 5074 then
                  (967, z - 5071)
                else
                  (971, z - 5074)
            else
              if z < 5080 then
                (977, z - 5077)
              else
                if z < 5083 then
                  (983, z - 5080)
                else
                  (991, z - 5083)
      else
        if z < 5122 then
          if z < 5104 then
            if z < 5095 then
              if z < 5089 then
                (997, z - 5086)
              else
                if z < 5092 then
                  (1009, z - 5089)
                else
                  (1013, z - 5092)
            else
              if z < 5098 then
                (1019, z - 5095)
              else
                if z < 5101 then
                  (1021, z - 5098)
                else
                  (1031, z - 5101)
          else
            if z < 5113 then
              if z < 5107 then
                (1033, z - 5104)
              else
                if z < 5110 then
                  (1039, z - 5107)
                else
                  (1049, z - 5110)
            else
              if z < 5116 then
                (1051, z - 5113)
              else
                if z < 5119 then
                  (1061, z - 5116)
                else
                  (1063, z - 5119)
        else
          if z < 5140 then
            if z < 5131 then
              if z < 5125 then
                (1069, z - 5122)
              else
                if z < 5128 then
                  (1087, z - 5125)
                else
                  (1091, z - 5128)
            else
              if z < 5134 then
                (1093, z - 5131)
              else
                if z < 5137 then
                  (1097, z - 5134)
                else
                  (1103, z - 5137)
          else
            if z < 5149 then
              if z < 5143 then
                (1109, z - 5140)
              else
                if z < 5146 then
                  (1117, z - 5143)
                else
                  (1123, z - 5146)
            else
              if z < 5152 then
                (1129, z - 5149)
              else
                if z < 5155 then
                  (1151, z - 5152)
                else
                  (1153, z - 5155)

private def boundWords (i : ℕ) : ℕ :=
  if i < 323 then
    if i < 161 then
      if i < 80 then
        if i < 40 then
          if i < 20 then
            if i < 10 then
              if i < 5 then
                ([0x1a001a001a00120012001100100010000c0008000800070003000200010000, 0x3b003700370030002f002e002d002c00290028002700270023001f001f001e, 0x5700560052004f004f004c00480047004600460041004000400040003f003f, 0x7800780071006d0069006800670067006600620062005e005e005b005b005a, 0x9500920091009100900090008800870084008300830083007e007a00790079] : List ℕ).getD (i) 0
              else
                ([0xb000b000af00ae00a900a800a500a400a300a3009e009e009e009d00950095, 0xd300d300cd00c900c900c800c700c700c300bb00bb00ba00b700b400b400b1, 0xea00e900e900e900e600e500e400e000df00df00de00de00dd00d600d600d3, 0x10c010b010a010a010601010101010000ff00ff00fb00fb00fb00f000ef00ef, 0x12c012c012701240123012301230123011d0119011501140110010f010e010d] : List ℕ).getD (i - 5) 0
            else
              if i < 15 then
                ([0x14a014a01460145014401430143013c0138013701360136012f012e012d012d, 0x1690165016401640163015d015c015c015b015b01560152014e014d014c014a, 0x1870187018601830182018101800180017b0177017701760175017501710169, 0x1a2019f019e019d019c019b019a019a0196019501940194018f018b01880187, 0x1c801c001bf01bf01be01ba01ba01b901b401b401b401ac01ac01ab01a501a2] : List ℕ).getD (i - 10) 0
              else
                ([0x1e101e001df01db01d801d701d601d601d101d001d001d001cc01cc01cc01c8, 0x20301fc01fc01fb01f801f801f801f301f301f201ea01ea01e901e901e501e4, 0x2280227022702270223021a021a0219021902190210020f020f020f020c020c, 0x23b023a0239023802380237023302320231022e022b022a0229022902290228, 0x261025c025c025b025a025a0255024d0249024802480248024302420242023f] : List ℕ).getD (i - 15) 0
          else
            if i < 30 then
              if i < 25 then
                ([0x2790278027702770273027202720271026a0269026802670263026202610261, 0x29602960296028d028d028c028b028b028502840283028302820282027d027c, 0x2b902b602b502b002af02ae02ab02aa02a702a602a502a502a4029c029c029b, 0x2d802d702d202d202d202cb02ca02c902c502c102c102c002c002bf02bf02bf, 0x2fa02fa02f202f102f102f102eb02ea02e902e202de02dd02dc02dc02d802d8] : List ℕ).getD (i - 20) 0
              else
                ([0x31403130312031103100310030b030603050305030203010300030002fc02fb, 0x32c032b032b032b0326032503250325032403240320031c031c031603160315, 0x3520352034e034e034e034a03450345033f033e033a03390338033803310330, 0x37703700370036f036e036e0368036703670367036603660365035703570353, 0x38d038c038b038a038903880388038803840384038403800380037f037e037e] : List ℕ).getD (i - 25) 0
            else
              if i < 35 then
                ([0x3b003b003b003ac03ac03a303a203a2039d039c039c039c0396039503910391, 0x3d103cd03c903c803c703c403c303c203bf03be03bd03bd03b703b603b603b1, 0x3ef03ef03ee03ee03ea03e303e303df03de03db03da03da03da03da03d603d5, 0x4080408040304020402040203f903f803f703f603f503f403f403f103f003ef, 0x428042104210420041f041f041904190419041804170417040f040a04090409] : List ℕ).getD (i - 30) 0
              else
                ([0x44704420441043d043d043904360435043404340433042e042e042d04290429, 0x4610461045c045c045c045b045604550454045304530452044d044d04490448, 0x48204810481048104800480047c047704740473047204720471046d046d0469, 0x4aa04a904a404a404a4049b049b049a049a049a0495048b048a048904880488, 0x4c104c104bc04b804b804b704b604b604b104ae04ad04ad04ac04ac04ab04aa] : List ℕ).getD (i - 35) 0
        else
          if i < 60 then
            if i < 50 then
              if i < 45 then
                ([0x4e304df04df04de04dd04dd04dd04d804d804d204ce04ce04ce04c504c504c4, 0x4fd04fc04fb04fb04fa04f604f604f504f404f404f004e804e804e704e304e3, 0x52405240523051c0518051505140510051005100510050f050f050f05050501, 0x54405440544053a05380537053605330532053205310531052a052605250524, 0x560055f055c055b055a055a055a055a05500550054b054a054a054905440544] : List ℕ).getD (i - 40) 0
              else
                ([0x57c057c057405730573057205710571056d0567056605650564056405600560, 0x597059605960595059405940593058f058f058b058405800580057f057e057d, 0x5b805b705b605b605b505ae05ae05a905a805a805a0059f059d059c059b0597, 0x5d705d305d205ce05cd05cd05cc05cc05c705c705c405c305bc05bc05bc05b9, 0x5f505ef05ea05e905e805e805e705e505e405e305e205e205de05dd05da05da] : List ℕ).getD (i - 45) 0
            else
              if i < 55 then
                ([0x610060d060c060c06080607060406030602060205fc05fb05fb05fa05f605f5, 0x63506350630062c0628062706260626061e061d061a06190616061506140614, 0x650064f064e064e064d064d064c064806480647064306430643063f063f0639, 0x6720671066c066c066c06640664066306620662065806570656065606550650, 0x6920692068e068d068d068d0686068506840680067c067b067a067a06790672] : List ℕ).getD (i - 50) 0
              else
                ([0x6af06ad06ac06ac06ab06a806a806a806a406a3069f069b069b069706940693, 0x6c906c806c806c806c406c106c006c006bb06bb06ba06b906b906b906b106b0, 0x6eb06ea06e906e406e306e206e106de06de06dd06dd06dd06d206d106d006c9, 0x709070807020701070006ff06fb06fa06fa06fa06f906f906f306f006ed06ec, 0x7270726072507250724071d071d071c071c071c071c071807180710070a0709] : List ℕ).getD (i - 55) 0
          else
            if i < 70 then
              if i < 65 then
                ([0x74b074b074a07400740073f073e073e073a073907390739072f072e072b0728, 0x76907680768076007600760075f075907560755075407510750074f074c074b, 0x7820782077e077d077c077b077a077a0779077907730772076e076d076d076d, 0x7a707a707a0079807980797079607960791078d078d078c0787078707870783, 0x7c307c207c107c107be07bb07bb07b607b207b107b107b107a907a807a807a8] : List ℕ).getD (i - 60) 0
              else
                ([0x7e707e707e607e607de07da07da07d907d207d107d007d007d007cf07c807c8, 0x8050802080207fe07fe07fe07f907f907f907f207f207f107f007f007ec07e7, 0x81d081c081c081c081508140813081208120811080a08090808080708060806, 0x8450844083b083b083b083708370836083508350831082c082c082b08240824, 0x8680868085e085a085a0859085808580857084f084f084e084d084d08480848] : List ℕ).getD (i - 65) 0
            else
              if i < 75 then
                ([0x884088408840883087e087a087a087608730872087108710869086808680868, 0x89608950894089308920892088e088d088c088b088a08890888088708860885, 0x22001d001d001600160015000f000e000b000a00060005000400040000089a, 0x52004c004c004b00450044003e003a003a00330033002f002f002c002c0026, 0x820081007a00740074006d006d006c0065006100610060005f005f005a0052] : List ℕ).getD (i - 70) 0
              else
                ([0xaf00a800a800a200a200a1009900980094009300930093008c008b00870082, 0xda00d900d500d000cc00c600c600bf00bf00be00b900b700b700b200b200b2, 0x105010400fe00fa00fa00f600f600f500ee00ed00e800e700e700e700e000da, 0x132012e012e012b012b012a0124012001200119011901180110010d010d0109, 0x160015f015e015e015a015901520151014c014b014a01490144013c013c013b] : List ℕ).getD (i - 75) 0
      else
        if i < 120 then
          if i < 100 then
            if i < 90 then
              if i < 85 then
                ([0x1930192018b0185018501830183017e017a01740174016d016d016c01680160, 0x1bd01b801b801b701b001af01aa01a501a501a001a001a0019c019a019a0193, 0x1e901e901e901e801e101db01db01d501d501d401cf01cb01cb01c401c401c3, 0x21d021802180217021302130207020601ff01fa01fa01f701f701f601ee01ed, 0x2470246023e023d023c023c023602330233022e022e0226022602220222021d] : List ℕ).getD (i - 80) 0
              else
                ([0x276026d026d026c026b026b026702660260025f0259025802580258024d024c, 0x2a0029f029a02990290028a028a0288028802840284028102810280027c0276, 0x2d102d002cb02c502c502c402bd02bc02b802b702b702b702af02aa02aa02a0, 0x3020300030002ff02f602f502ed02ec02ec02ec02e202e102db02d602d602d5, 0x32903290323031f031f031803180317031603130313030e030a030903060302] : List ℕ).getD (i - 85) 0
            else
              if i < 95 then
                ([0x35603550351034d034d0348034803480342033e033e033d033503340330032f, 0x38b0387038703860383037a037a037403740373036b036203620361035b035a, 0x3b503b403af03a803a803a703a703a703a103a0039b039a0399039903910390, 0x3e603e203e203de03de03dd03dc03dc03d603cd03cd03cc03c703c203c203ba, 0x40e040d040a04070407040603fe03fa03fa03fa03f603f403f403ed03ed03e6] : List ℕ).getD (i - 90) 0
              else
                ([0x44104400439043204320431042c042b0424041e041e041d041c041c0412040e, 0x46c0465046504640460045f045a04560456045104510450044c044804480441, 0x49f049e04990498048f048f048f048f0485047f047f047b047b047704770470, 0x4c804c804c004bf04bb04ba04b504b404b004af04af04af04af04af04a804a7, 0x4f904f804f304ec04ec04eb04e504e204e204dc04dc04db04d504d104d104c8] : List ℕ).getD (i - 95) 0
          else
            if i < 110 then
              if i < 105 then
                ([0x52d0526052605220522051c051c051b05140513050e05080508050105010500, 0x55d055d05540553054f054e05480547053e053e053e0539053905390533052d, 0x5840583057f0578057805770570056c056c056b056a056a0563055e055e055d, 0x5b105ad05ad05ac05a405a3059f059b059b059a0592058e058e058d05880587, 0x5e105dd05dd05d705d705d605d605d605c905c805c705bf05bb05ba05ba05ba] : List ℕ).getD (i - 100) 0
              else
                ([0x60b0607060706010601060005f905f805f705f705ef05ee05ed05ed05ed05ed, 0x63c06380638063706340633062c062b06220621061d06160616061406140613, 0x6680667065f065b065b06570657065506550654064f064b064b06420642063c, 0x69f069e069706910691068c068c0687068706870680067f067506700670066f, 0x6c306c206c206c206b806b706b706b706b706b706ae06ae06ab06a806a806a7] : List ℕ).getD (i - 105) 0
            else
              if i < 115 then
                ([0x6f806f006f006eb06eb06e806e806e806e106d906d906d806d206cc06c706c3, 0x7210720071b071707170716070f070e070e070e07080705070006fe06fe06fe, 0x754074f074f074807440743073d073507350731073107300730073007300730, 0x7840784077b0776077607720772076c076c0764076407630763076307590754, 0x7ad07ac07a3079c079c079b079507940790078b078b078a0786078507850785] : List ℕ).getD (i - 110) 0
              else
                ([0x7dd07d507d507d407d307d307cb07ca07c707c607c207be07be07b607b607b5, 0x80b080b08070805080507fd07fd07fc07f507ef07ef07ee07eb07ea07e207e1, 0x83a0834083408300830082f082708200820081b081b081a08190819080c080b, 0x86d086c08620861085d085c0853085208520852084a084a084a08490848083e, 0x894089208920891088c0889088908860886088108810881087e087d0876086d] : List ℕ).getD (i - 115) 0
        else
          if i < 140 then
            if i < 130 then
              if i < 125 then
                ([0x340034002d002700270018001700170011000a000900090000089a089a0899, 0x8100810070006f006e006e0066006000550054005300530047004400360035, 0xd300d200d100d100ba00ad00ad00ac00a8009c009c0098008f008e008d008d, 0x11a011a010e010a010a00fa00fa00f900f000ed00e300e200e100e100dd00d3, 0x165015f0155015401530153014901490142014101400140012d012a011c011b] : List ℕ).getD (i - 120) 0
              else
                ([0x1a801a701a601a6019d01990198019801970197018601800180017f016d0165, 0x1fa01f901f801ed01ec01ec01eb01eb01d701d401c701c601c501c501be01b7, 0x2460246024202360236023102310221022002200220022002140213020b020a, 0x29502940293029302830280027b027b027a027a026802660254025302520252, 0x2e602e602d502d502c802c702c602c602b502b502b502b402aa02a402a40299] : List ℕ).getD (i - 125) 0
            else
              if i < 135 then
                ([0x32a0329031b031a03190319031403100310030f0303030302fb02f502e802e7, 0x376037503750375036f036103600360035f035f034903480345034403440344, 0x3d203d203c303bd03bd03bc03bb03bb03a303a0039403930392039203890386, 0x418040d0401040003ff03ff03f703f303f203f203e603df03df03dd03d403d3, 0x4630463046204620452044704470446044504450433042b042a042a041b0418] : List ℕ).getD (i - 130) 0
              else
                ([0x4b904b904ab04a704940493049204920489047a047904790478047804710464, 0x4fc04f804f704f704e504e404e304db04cc04cc04cb04cb04c404ba04b904b9, 0x552055205510551053a05390530052f052e052e0523051b050b050a05090509, 0x593059305930587057b057a057905790572056b0566055e055e055705530553, 0x5e305dc05d105d005cf05cf05c205c105c105c105c005c005a905a3059e059e] : List ℕ).getD (i - 135) 0
          else
            if i < 150 then
              if i < 145 then
                ([0x6360636062206190619061206110611060705fc05fc05f805f405f305f205f2, 0x68906890679066f066b06610660066006560654064606450644064406430637, 0x6bf06bf06bf06be06b606b506af06ae06a206a106a006a00693068b068a068a, 0x714071407130713070106f706f606f606f506f506e906e806d506d406d306d3, 0x76f076f075f07530752075207520752073f072a072a07290729072907240715] : List ℕ).getD (i - 140) 0
              else
                ([0x7b007ac079f079e079d079d0791078a07810780077f077f077a077107700770, 0x80107f707f607f607f107ea07d807d707d607d607ca07ca07c907c907be07b0, 0x8410840083f083f083f083f0830082b082b0818080f080e080d080d08080801, 0x8950890088f088f08890882088208810870086f086e086e0867085c085b085b, 0x60005c005c004d004d0036003200310031002200190019000e000d000d0000] : List ℕ).getD (i - 145) 0
            else
              if i < 155 then
                ([0xc100c000c000b300b200a9009b009a009a008b008b00770076007500750067, 0x13d012a012a0113011201110111010a00f400f300f300e800e200dc00d900c2, 0x1a0018e018d018c018c018201760176016201610161015b0151013f013e013d, 0x21501ff01f101f101ed01de01dd01dc01dc01c701c201c101c101b001a701a1, 0x27b0272026b02620251025102500248023d02390230022f022f022802160215] : List ℕ).getD (i - 150) 0
              else
                ([0x2e102ce02cd02cc02cc02c002b302b202b202b102b10295028702860286027c, 0x354034303430338032f032703270318031203120309030503040304030402ea, 0x3b603b603a603a503a503a403a4038a03860385038503850385035e03550354, 0x41d04160415040a040003fb03fa03e903e803e703e703dc03dc03d203d203c2, 0x49204910491048004710471045a045a04590453044404430443043204290429, 0x50204f604eb04e704e604d504cd04cd04bf04be04be04bd04bd04aa049e0492] : List ℕ).getD (i - 155) 0
    else
      if i < 242 then
        if i < 201 then
          if i < 181 then
            if i < 171 then
              if i < 166 then
                ([0x56a0559055805580558054a053d053c053c053b053b0524051b050405030502, 0x5db05c905ba05ba05ba05b505b4059f059e0596058d058c058c057805710571, 0x651063f06330627061806170617060c05ff05fe05fe05fd05fd05e405dc05db, 0x6ae069a06990698069806880687067b06680668066206620653065206520651, 0x70c070b070b06ff06fe06f506f506f406f406cf06ce06ce06ce06cd06cd06b0] : List ℕ).getD (i - 161) 0
              else
                ([0x79207710771075e075d075c075c0751074a074a07490731072707270720070d, 0x7ee07ed07ed07d507d007d007c607c107af07ae07ae07a70794079307930792, 0x86608650865084d083e083d083d083c083c0819081908110810080507f807f8, 0x3a00340028001400130013000008930891088a0880087908730873086c0867, 0xe400d900d400d400b800b800a40098007d007c007b007b0066005f004e004d] : List ℕ).getD (i - 166) 0
            else
              if i < 176 then
                ([0x18901890174016301630159013501340133013301180118010c00f800f700f7, 0x234023402170217020b01f001ef01ef01df01d401b301b201b101b1019d018a, 0x2d002d002cf02cf02af029b029b02870270026f026e026e0261025802480235, 0x36d036c036c036c036503470346034603280327030e030e02f002ef02ee02ee, 0x4250425041803fd03fc03fc03ed03d903d903c403c403aa03a903a9039c0390] : List ℕ).getD (i - 171) 0
              else
                ([0x4dd04c804c104a304a304a20490048f04680467046604660454044404270426, 0x57e056905680568054e054e05430542052e052e051504ff04fe04fe04e604e6, 0x6230623060d05ff05fb05f305e605e605d205c805a705a605a505a505950587, 0x6d006bd06bc06bc06ab06990693067e067d067d066006600650064106250624, 0x76707660765076507500743073e0723072207220710070506e606e606e506e5] : List ℕ).getD (i - 176) 0
          else
            if i < 191 then
              if i < 186 then
                ([0x82108210811080007e507e407e307e307c607c607b907b9079d079d078c0785, 0x35002e001c001b001b0000088d08840884086f086608660857084908230822, 0xf400f100f100db00db00c700ab00aa00aa0092007c0070006c005d005c0045, 0x1d201b801a7019e018a0170016f016e016e015b014b0143014001250125010c, 0x291028202680268024f024e024e02380221020202010200020001ea01d301d2] : List ℕ).getD (i - 181) 0
              else
                ([0x34c034b034b0328031a0315030902e502e402e302e302ca02bc02b002920291, 0x40c040b040b03f503e103e003e003c703ab03ab03a0037d037c037b037b035e, 0x4ed04ca04c904c904c904a80493048a04730473045804570457043104310428, 0x5ac059c0586058505850571054105410540053f053f0525051b04ef04ee04ed, 0x65f065f065e0646063b063a063a06160611060205f705e705e605ce05b805b8] : List ℕ).getD (i - 186) 0
            else
              if i < 196 then
                ([0x745072e0720071c071306e706e606e306d806b406b306b206b2068b068b0684, 0x80007ff07ff07dd07c807c807ab07aa07aa078b078007670747074607460745, 0x210020002000000899088d0880087f087f08680852082a0829082808280812, 0x12201210121010000ed00dc00db00b900b8009c009300830075005e00530040, 0x23002290217020d020d01e201e201c001af019e019801840184016301510142] : List ℕ).getD (i - 191) 0
              else
                ([0x334031b03080307030702e902d502a302a202a102a10283026502640264023e, 0x44e0424040c040903fa03d003cf03ce03ce03b0039a038a036403630363034a, 0x5550536050d050c050c04ec04e604d204ba048e048d048c048c0471044f044e, 0x64106400640061405f505f505ed05d305b305b205b205950583057305560555, 0x73507350734070e070e06dc06db06da06da06ba06ae06780677067606760656] : List ℕ).getD (i - 196) 0
        else
          if i < 221 then
            if i < 211 then
              if i < 206 then
                ([0x863082a082608250825080507f607e707d307ba07b907950793077c07600760, 0xd500d400ad00a1009100760065005400460025002400240000088808640863, 0x1f101e801d101c501aa01a90188016701660166014401230123010900f200f1, 0x2f902f802f702f702c802bc02ac02ac0284027b0263025802400240021e021e, 0x43a043a0419040603e903d803d703d703ab039a0389035d035c035c033a0329] : List ℕ).getD (i - 201) 0
              else
                ([0x5640553051f051e051d051d04f604d404d304d304a3049304880470043c043b, 0x68d065d065c065c062b062b060f05f105f005f005cb05ab05aa05aa05840569, 0x7a407a4077807710738073707360736070707060706070606c706be06aa069e, 0x2b002a002a00000889086408520852084408170816081607f807e107a607a5, 0x1a901850184015c01490126012500fe00f700dd00be00ae009a0082006e0056] : List ℕ).getD (i - 206) 0
            else
              if i < 216 then
                ([0x30302e902d002bf02be028902890262024c023802090208020801df01c201a9, 0x44f044704140413041303f003dd03c503c503970397036f034c033b033b0313, 0x5d405a40586057d056a052905280527052704fa04d404cd04a104a004a00473, 0x732070906d706d606d606b10699068d066f062f062e062d062d05fc05d505d4, 0x8750874087408480817081307f007f007c007bf07bf078c0768076807330732] : List ℕ).getD (i - 211) 0
              else
                ([0x182016e014a0133010e00f500de00c000a2008d006800390038003800000895, 0x3360336030502ec02ca02b4028a02890261023d021f021e01e301e201b90199, 0x4fa04db04c204c20486048604520431041a041a03e203d203b00390037e0337, 0x683068206810681064c062b060c05f305d805d8059c05830566055805340534, 0x8660844081807ce07cd07cc07cc07910762076107610721071306ec06cc] : List ℕ).getD (i - 216) 0
          else
            if i < 231 then
              if i < 226 then
                ([0x1d601b7018e016f015d0134011c010400e900c100af008e0078003d003c003c, 0x3b203b2037403380338031702e602e602be02be0270026b02410240020e020d, 0x5890589053905390516051604d604d60494046b046a046a041e040003d003b3, 0x76d0748072c072c06f106f1069e069e067b0660063d063d060205ed05c205b4, 0xcc00ac00900043004200420000085508540854080f07e907e807e8079c0780] : List ℕ).getD (i - 221) 0
              else
                ([0x2f002e102ad02ac027602640232021301de01d2019f01890155013b011400f3, 0x520052004f304cc048f048f046a046a041b041a03db03b4037d0375033c033b, 0x7770777072e070e06e906ce06a906a906370637060e060e05ca05ca057b0521, 0x15e0136011100e600d1009d004a0049004900000842084207e107e107c1079d, 0x3d3039803970365032f031002f702b802a1027102460228020001cf01b10186] : List ℕ).getD (i - 226) 0
            else
              if i < 236 then
                ([0x669061905f705cb05ca057f0557053604ff04d704d6048704860442041c03f5, 0x893086f084b084b07fe07d3079f0792075a075a070906e806bb066a0669, 0x28b02660239020101e901b20196016c0145011200ee00d200a3005100500050, 0x517051604c304c204800450042803ff03c603c5036d0355032a02f802db02a2, 0x7b707b7076807120711071106b8066b066b063b060f060e05c7059e0573054e] : List ℕ).getD (i - 231) 0
              else
                ([0x1ef01be01920164013d010500e100b0005900580058000008680826080807ed, 0x4b4048a0463042c041303d903a60376035c031f030702c902990272024e0218, 0x7b7075b075a070106d806aa06a9064f061805f505c8058a05890535053404e7, 0x1f801c301940161012b00f900c8006400630063000008770877081307ea07b8, 0x52504f704b504a00454041d03f103d7038b0363032502f502c0029102590234, 0x84b07f107ab07780777071b06f506ba067e063e063d05d905d8058b055d] : List ℕ).getD (i - 236) 0
      else
        if i < 282 then
          if i < 262 then
            if i < 252 then
              if i < 247 then
                ([0x3880348031202e3029a026e023101f601bf018c014c011a00df006b006a006a, 0x6f206f1069f0681062705ee05b8057a0548052704dd049e0461043a03f403ce, 0x1d0018d015a011b00e5007300720072000008990843084207ef07af077c0743, 0x570052804fd04bf0489043b040e03cf03a20361032602e402b6026f02420206, 0xff0080007f007f000007f707ba0785072d072c06d206820662062105e705c0] : List ℕ).getD (i - 242) 0
              else
                ([0x4fc04d3047b044e03f803ba0384034b030002cf0279023c01fb01c1017a0141, 0x85000008880849080607e8077e076106ff06c20684064405f905d4057e053d, 0x48c043503f303b6037b032302ee02a4025f022701dc01930153010b00860085, 0x885085407f507cc075e073006e306a10657062d05d2058d0550051d04bb, 0x455040d03d1037c033e02ef02b5026c022a01dd019c0154010f008a00890089] : List ℕ).getD (i - 247) 0
            else
              if i < 257 then
                ([0x855083007cd07a70763071c06d3068c062e05fb05ba0572051e04e2048d, 0x4b60464041603e00387034602e8029f025b021501bd017f012c009700960096, 0xa0009f009f0000084d07fc07a9076f070f06d6067c063305e305aa054f050c, 0x5f0058e055504f504a70453040b03af036c031402c40277022f01d501970137, 0x25001f701a6014d00a700a600a600000861081207c90772073206d006870635] : List ℕ).getD (i - 252) 0
              else
                ([0x7bf075006fe06a2065c05f605b2055a04f804aa045703f603a9034902ff02a5, 0x4c9045103fc0394033d02dd0286022601c6017500b600b500b50000085b07fd, 0x1eb018100bd00bc00bc0000087407e50794073f07060686064005cc056b0504, 0x7ee0781073606c30676060305a3054a04ed047f042503c3035a030102b1023b, 0x55904ee0499042603d40373031102b2024701ec018700c500c400c400000857] : List ℕ).getD (i - 257) 0
          else
            if i < 272 then
              if i < 267 then
                ([0x2cc026001f9019500cb00ca00ca00000884081907b0073706eb0677062605bf, 0xce0000086c080107a4072f06da066305f80596053f04c0046603f70399032b, 0x6db0685061205b5054004dc0467040103a7033902cd026a020a019b00cf00ce, 0x4a2043303cc036603040281022001ab00d800d700d700000891082b07a50754, 0x35402d1025301e000ec00eb00eb000008160790073406c0065405e40585050e] : List ℕ).getD (i - 262) 0
              else
                ([0x1f200fd00fc00fc0000088c082507960715069a063a05ad054204b8044003c8, 0x10201020000086307d9075306cf065e05dd056804e3045f03ee038502eb027a, 0x1070000083607ac072706b2061d05a505230498041703a4030a0293020f0103, 0x85807ca074a06b3063805a6053004af042003a503160294021901080107, 0x85c07d0074506ad062305930500047203e7034d02c60237011701160116] : List ℕ).getD (i - 267) 0
            else
              if i < 277 then
                ([0x88107ec074606c10624059d0513048103e8035602c7023a011f011e011e, 0x1300130000007aa0708067d05d1054704ad0415038302e7025a012901280128, 0x13a013901390000088a07ff074f06bc0610057704de044303a1030f02690131, 0x344028c01480147014700000828077b06e50643059a04fb045903b503190278, 0x4bd03f9035f02a60150014f014f0000087f07c20722067905d60531049103de] : List ℕ).getD (i - 272) 0
              else
                ([0x6bf0613056504be0407036002ae01580157015700000807076506af0600055b, 0x1720000089207e30724066705b605020441039202d7016b016a016a00000766, 0x3bb02f1017901780178000007e4072a067f05c30503044c039302dc01730172, 0x6b705e9053c046c03bc02fa017d017c017c00000821075f06a705e2053b0460, 0x1a401a301a300000716064e058c04b003f2032401910190019000000822076e] : List ℕ).getD (i - 277) 0
        else
          if i < 302 then
            if i < 292 then
              if i < 287 then
                ([0x79b06c805fd05140445036701ae01ad01ad0000078406ac05db04f9042a0352, 0x462037f01bc01bb01bb000007b506dd05fe05220446036e01b601b501b50000, 0x1cd0000080b07250651055c0478038c01ca01c901c9000007d406f906170538, 0x698059b04b903be01da01d901d90000081a0739065205630479039501ce01cd, 0x3ef01f501f401f4000007b106cd05bb04cb03da01e701e601e60000087d077d] : List ℕ).getD (i - 282) 0
              else
                ([0x204020400000809070b06010509040201fe01fd01fd000007e606f405e104e4, 0x84e07490634052f041f0212021102110000081c070c060b050a04080205, 0x75d06550552043402250224022400000871075c064b0551042d021c021b021b, 0x6e105c1049a024502440244000007ae06910579045b022d022c022c00000883, 0x70005d004ac0257025602560000083c06f805cf04a9024b024a024a00000810] : List ℕ).getD (i - 287) 0
            else
              if i < 297 then
                ([0x63604f402750274027400000865071705f204b7025e025d025d0000083d, 0x537029802970297000006890532028f028e028e00000645050f027f027e027e, 0x2ba02ba000006b5055f02a902a802a8000006a00549029e029d029d0000068a, 0x886071405a802d402d302d3000006f6059402c302c202c2000006d4057c02bb, 0x2f302f30000075205cd02e002df02df00000894072905b702da02d902d90000] : List ℕ).getD (i - 292) 0
              else
                ([0x79e0615030d030c030c0000077f05fa02fe02fd02fd0000077005e802f4, 0x671032e032d032d000007d7064d032203210321000007d60647031e031d031d, 0x34f034f0000083f06920341034003400000080e067a0333033203320000080d, 0x88f06d1036a036903690000086e06b90359035803580000084006a30350, 0x38e000006fa038203810381000006ea037903780378000006e2037203710371] : List ℕ).getD (i - 297) 0
          else
            if i < 312 then
              if i < 307 then
                ([0x3b803b80000075503ae03ad03ad0000074b039f039e039e00000726038f038e, 0x3e503e403e40000079703cb03ca03ca0000078203c103c003c00000077903b9, 0x83504110410041000000814040504040404000007d103ec03eb03eb000007cf, 0x887043804370437000008720430042f042f000008590423042204220000, 0x47504750000046e046e0000045d045d0000044a044a0000088b043f043e043e] : List ℕ).getD (i - 302) 0
              else
                ([0x4a504a50000049c049c0000049604960000048304830000047d047d0000, 0x4e9000004e004e0000004d904d9000004cf04cf000004c604c6000004b204b2, 0x52b052b000005190519000005110511000005060506000004f104f1000004e9, 0x57505750000056e056e0000056105610000054c054c0000054505450000, 0x5bd000005af05af000005a105a1000005980598000005900590000005810581] : List ℕ).getD (i - 307) 0
            else
              if i < 317 then
                ([0x6090609000006050605000005eb05eb000005df05df000005c505c5000005bd, 0x64906490000063106310000062906290000061f061f0000061b061b0000, 0x6950000068f068f0000067306730000066d066d000006650665000006590659, 0x6df06df000006ca06ca000006c506c5000006a506a50000069c069c00000695, 0x71e071e000007190719000007030703000006fc06fc000006ee06ee0000] : List ℕ).getD (i - 312) 0
              else
                ([0x7740000076a076a0000075707570000074d074d0000074107410000073b073b, 0x7b307b3000007a107a10000079907990000078e078e00000788078800000774, 0x7f307f3000007df07df000007db07db000007c407c4000007bc07bc0000, 0x8380000083208320000082d082d0000081e081e000008030803000007fa07fa, 0x87b087b0000086a086a0000085f085f00000850085000000846084600000838, 0x89c089c0000089708970000] : List ℕ).getD (i - 317) 0
  else 0

private def value (i : ℕ) : ℕ := unpack valueWords i
private def rank (x : ℕ) : ℕ := unpack rankWords x
private def offset (p : ℕ) : ℕ := unpack offsetWords p
private def windowPrime (z : ℕ) : ℕ := (windowKey z).1
private def windowLength (z : ℕ) : ℕ := (windowKey z).2
private def windowBound (z : ℕ) : ℕ := unpack boundWords z

private def firstIndex (n : ℕ) : ℕ :=
  ([0, 1, 3, 22, 191, 2206] : List ℕ)[n]?.getD 0

private def initialCheck (i : ℕ) : Prop :=
  rank (value i) = i

private def reverseCheck (x : ℕ) : Prop :=
  rank x < prefixSize → value (rank x) = x

/-- A window extends the preceding window for the same prime, and its
    bound covers both the preceding window and the new multiple. -/
private def windowCheck (z : ℕ) : Prop :=
  0 < windowLength z →
    0 < z ∧ windowPrime (z - 1) = windowPrime z ∧
    windowLength (z - 1) + 1 = windowLength z ∧
    rank (windowPrime z * windowLength z) ≤ windowBound z ∧
    windowBound (z - 1) ≤ windowBound z

private def primeCheck (i p : ℕ) : Prop :=
  let k := (value i - 1) / p
  let z := offset p + k
  z < windowSize ∧ windowPrime z = p ∧ windowLength z = k ∧
    windowBound z < i

private instance primeCheckDecidable (i p : ℕ) : Decidable (primeCheck i p) := by
  unfold primeCheck
  infer_instance

private def stepCheck (i : ℕ) : Prop :=
  0 < value i ∧ value i < valueLimit ∧
    1 < Nat.gcd (value (i - 1)) (value i) ∧
    (value (i - 1)).primeFactorsList.all (fun p => decide (primeCheck i p)) = true

private def factorCheck (i : ℕ) : Prop :=
  firstIndex (value i).primeFactors.card ≤ i

private instance initialCheckDecidable (i : ℕ) : Decidable (initialCheck i) := by
  unfold initialCheck
  infer_instance

private instance reverseCheckDecidable (x : ℕ) : Decidable (reverseCheck x) := by
  unfold reverseCheck
  infer_instance

private instance windowCheckDecidable (z : ℕ) : Decidable (windowCheck z) := by
  unfold windowCheck
  infer_instance

private instance stepCheckDecidable (i : ℕ) : Decidable (stepCheck i) := by
  unfold stepCheck
  infer_instance

private instance factorCheckDecidable (i : ℕ) : Decidable (factorCheck i) := by
  unfold factorCheck
  infer_instance

private theorem fromBlock {p : ℕ → Prop} {lo len : ℕ}
    (h : ∀ j : Fin len, p (lo + j.val)) :
    ∀ i : ℕ, lo ≤ i → i < lo + len → p i := by
  intro i hlow hhigh
  have he : lo + (i - lo) = i := by omega
  exact he ▸ h ⟨i - lo, by omega⟩

private theorem joinBlocks {p : ℕ → Prop} {lo mid hi : ℕ}
    (left : ∀ i : ℕ, lo ≤ i → i < mid → p i)
    (right : ∀ i : ℕ, mid ≤ i → i < hi → p i) :
    ∀ i : ℕ, lo ≤ i → i < hi → p i := by
  intro i hlow hhigh
  by_cases h : i < mid
  · exact left i hlow h
  · exact right i (by omega) hhigh

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock0 :
    ∀ j : Fin 32, initialCheck (0 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock32 :
    ∀ j : Fin 32, initialCheck (32 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock64 :
    ∀ j : Fin 32, initialCheck (64 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock96 :
    ∀ j : Fin 32, initialCheck (96 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock128 :
    ∀ j : Fin 32, initialCheck (128 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock160 :
    ∀ j : Fin 32, initialCheck (160 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock192 :
    ∀ j : Fin 32, initialCheck (192 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock224 :
    ∀ j : Fin 32, initialCheck (224 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock256 :
    ∀ j : Fin 32, initialCheck (256 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock288 :
    ∀ j : Fin 32, initialCheck (288 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock320 :
    ∀ j : Fin 32, initialCheck (320 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock352 :
    ∀ j : Fin 32, initialCheck (352 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock384 :
    ∀ j : Fin 32, initialCheck (384 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock416 :
    ∀ j : Fin 32, initialCheck (416 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock448 :
    ∀ j : Fin 32, initialCheck (448 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock480 :
    ∀ j : Fin 32, initialCheck (480 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock512 :
    ∀ j : Fin 32, initialCheck (512 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock544 :
    ∀ j : Fin 32, initialCheck (544 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock576 :
    ∀ j : Fin 32, initialCheck (576 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock608 :
    ∀ j : Fin 32, initialCheck (608 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock640 :
    ∀ j : Fin 32, initialCheck (640 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock672 :
    ∀ j : Fin 32, initialCheck (672 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock704 :
    ∀ j : Fin 32, initialCheck (704 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock736 :
    ∀ j : Fin 32, initialCheck (736 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock768 :
    ∀ j : Fin 32, initialCheck (768 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock800 :
    ∀ j : Fin 32, initialCheck (800 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock832 :
    ∀ j : Fin 32, initialCheck (832 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock864 :
    ∀ j : Fin 32, initialCheck (864 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock896 :
    ∀ j : Fin 32, initialCheck (896 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock928 :
    ∀ j : Fin 32, initialCheck (928 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock960 :
    ∀ j : Fin 32, initialCheck (960 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock992 :
    ∀ j : Fin 32, initialCheck (992 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1024 :
    ∀ j : Fin 32, initialCheck (1024 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1056 :
    ∀ j : Fin 32, initialCheck (1056 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1088 :
    ∀ j : Fin 32, initialCheck (1088 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1120 :
    ∀ j : Fin 32, initialCheck (1120 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1152 :
    ∀ j : Fin 32, initialCheck (1152 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1184 :
    ∀ j : Fin 32, initialCheck (1184 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1216 :
    ∀ j : Fin 32, initialCheck (1216 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1248 :
    ∀ j : Fin 32, initialCheck (1248 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1280 :
    ∀ j : Fin 32, initialCheck (1280 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1312 :
    ∀ j : Fin 32, initialCheck (1312 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1344 :
    ∀ j : Fin 32, initialCheck (1344 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1376 :
    ∀ j : Fin 32, initialCheck (1376 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1408 :
    ∀ j : Fin 32, initialCheck (1408 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1440 :
    ∀ j : Fin 32, initialCheck (1440 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1472 :
    ∀ j : Fin 32, initialCheck (1472 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1504 :
    ∀ j : Fin 32, initialCheck (1504 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1536 :
    ∀ j : Fin 32, initialCheck (1536 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1568 :
    ∀ j : Fin 32, initialCheck (1568 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1600 :
    ∀ j : Fin 32, initialCheck (1600 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1632 :
    ∀ j : Fin 32, initialCheck (1632 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1664 :
    ∀ j : Fin 32, initialCheck (1664 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1696 :
    ∀ j : Fin 32, initialCheck (1696 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1728 :
    ∀ j : Fin 32, initialCheck (1728 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1760 :
    ∀ j : Fin 32, initialCheck (1760 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1792 :
    ∀ j : Fin 32, initialCheck (1792 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1824 :
    ∀ j : Fin 32, initialCheck (1824 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1856 :
    ∀ j : Fin 32, initialCheck (1856 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1888 :
    ∀ j : Fin 32, initialCheck (1888 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1920 :
    ∀ j : Fin 32, initialCheck (1920 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1952 :
    ∀ j : Fin 32, initialCheck (1952 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock1984 :
    ∀ j : Fin 32, initialCheck (1984 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock2016 :
    ∀ j : Fin 32, initialCheck (2016 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock2048 :
    ∀ j : Fin 32, initialCheck (2048 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock2080 :
    ∀ j : Fin 32, initialCheck (2080 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock2112 :
    ∀ j : Fin 32, initialCheck (2112 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock2144 :
    ∀ j : Fin 32, initialCheck (2144 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem initialsBlock2176 :
    ∀ j : Fin 31, initialCheck (2176 + j.val) := by
  decide +kernel

private theorem initialsChecked :
    ∀ i : ℕ, 0 ≤ i → i < prefixSize → initialCheck i :=
  (joinBlocks (mid := 1088)
    (joinBlocks (mid := 544)
      (joinBlocks (mid := 256)
        (joinBlocks (mid := 128)
          (joinBlocks (mid := 64)
            (joinBlocks (mid := 32)
              (fromBlock (initialsBlock0))
              (fromBlock (initialsBlock32))
            )
            (joinBlocks (mid := 96)
              (fromBlock (initialsBlock64))
              (fromBlock (initialsBlock96))
            )
          )
          (joinBlocks (mid := 192)
            (joinBlocks (mid := 160)
              (fromBlock (initialsBlock128))
              (fromBlock (initialsBlock160))
            )
            (joinBlocks (mid := 224)
              (fromBlock (initialsBlock192))
              (fromBlock (initialsBlock224))
            )
          )
        )
        (joinBlocks (mid := 384)
          (joinBlocks (mid := 320)
            (joinBlocks (mid := 288)
              (fromBlock (initialsBlock256))
              (fromBlock (initialsBlock288))
            )
            (joinBlocks (mid := 352)
              (fromBlock (initialsBlock320))
              (fromBlock (initialsBlock352))
            )
          )
          (joinBlocks (mid := 448)
            (joinBlocks (mid := 416)
              (fromBlock (initialsBlock384))
              (fromBlock (initialsBlock416))
            )
            (joinBlocks (mid := 480)
              (fromBlock (initialsBlock448))
              (joinBlocks (mid := 512)
                (fromBlock (initialsBlock480))
                (fromBlock (initialsBlock512))
              )
            )
          )
        )
      )
      (joinBlocks (mid := 800)
        (joinBlocks (mid := 672)
          (joinBlocks (mid := 608)
            (joinBlocks (mid := 576)
              (fromBlock (initialsBlock544))
              (fromBlock (initialsBlock576))
            )
            (joinBlocks (mid := 640)
              (fromBlock (initialsBlock608))
              (fromBlock (initialsBlock640))
            )
          )
          (joinBlocks (mid := 736)
            (joinBlocks (mid := 704)
              (fromBlock (initialsBlock672))
              (fromBlock (initialsBlock704))
            )
            (joinBlocks (mid := 768)
              (fromBlock (initialsBlock736))
              (fromBlock (initialsBlock768))
            )
          )
        )
        (joinBlocks (mid := 928)
          (joinBlocks (mid := 864)
            (joinBlocks (mid := 832)
              (fromBlock (initialsBlock800))
              (fromBlock (initialsBlock832))
            )
            (joinBlocks (mid := 896)
              (fromBlock (initialsBlock864))
              (fromBlock (initialsBlock896))
            )
          )
          (joinBlocks (mid := 992)
            (joinBlocks (mid := 960)
              (fromBlock (initialsBlock928))
              (fromBlock (initialsBlock960))
            )
            (joinBlocks (mid := 1024)
              (fromBlock (initialsBlock992))
              (joinBlocks (mid := 1056)
                (fromBlock (initialsBlock1024))
                (fromBlock (initialsBlock1056))
              )
            )
          )
        )
      )
    )
    (joinBlocks (mid := 1632)
      (joinBlocks (mid := 1344)
        (joinBlocks (mid := 1216)
          (joinBlocks (mid := 1152)
            (joinBlocks (mid := 1120)
              (fromBlock (initialsBlock1088))
              (fromBlock (initialsBlock1120))
            )
            (joinBlocks (mid := 1184)
              (fromBlock (initialsBlock1152))
              (fromBlock (initialsBlock1184))
            )
          )
          (joinBlocks (mid := 1280)
            (joinBlocks (mid := 1248)
              (fromBlock (initialsBlock1216))
              (fromBlock (initialsBlock1248))
            )
            (joinBlocks (mid := 1312)
              (fromBlock (initialsBlock1280))
              (fromBlock (initialsBlock1312))
            )
          )
        )
        (joinBlocks (mid := 1472)
          (joinBlocks (mid := 1408)
            (joinBlocks (mid := 1376)
              (fromBlock (initialsBlock1344))
              (fromBlock (initialsBlock1376))
            )
            (joinBlocks (mid := 1440)
              (fromBlock (initialsBlock1408))
              (fromBlock (initialsBlock1440))
            )
          )
          (joinBlocks (mid := 1536)
            (joinBlocks (mid := 1504)
              (fromBlock (initialsBlock1472))
              (fromBlock (initialsBlock1504))
            )
            (joinBlocks (mid := 1568)
              (fromBlock (initialsBlock1536))
              (joinBlocks (mid := 1600)
                (fromBlock (initialsBlock1568))
                (fromBlock (initialsBlock1600))
              )
            )
          )
        )
      )
      (joinBlocks (mid := 1920)
        (joinBlocks (mid := 1760)
          (joinBlocks (mid := 1696)
            (joinBlocks (mid := 1664)
              (fromBlock (initialsBlock1632))
              (fromBlock (initialsBlock1664))
            )
            (joinBlocks (mid := 1728)
              (fromBlock (initialsBlock1696))
              (fromBlock (initialsBlock1728))
            )
          )
          (joinBlocks (mid := 1824)
            (joinBlocks (mid := 1792)
              (fromBlock (initialsBlock1760))
              (fromBlock (initialsBlock1792))
            )
            (joinBlocks (mid := 1856)
              (fromBlock (initialsBlock1824))
              (joinBlocks (mid := 1888)
                (fromBlock (initialsBlock1856))
                (fromBlock (initialsBlock1888))
              )
            )
          )
        )
        (joinBlocks (mid := 2048)
          (joinBlocks (mid := 1984)
            (joinBlocks (mid := 1952)
              (fromBlock (initialsBlock1920))
              (fromBlock (initialsBlock1952))
            )
            (joinBlocks (mid := 2016)
              (fromBlock (initialsBlock1984))
              (fromBlock (initialsBlock2016))
            )
          )
          (joinBlocks (mid := 2112)
            (joinBlocks (mid := 2080)
              (fromBlock (initialsBlock2048))
              (fromBlock (initialsBlock2080))
            )
            (joinBlocks (mid := 2144)
              (fromBlock (initialsBlock2112))
              (joinBlocks (mid := 2176)
                (fromBlock (initialsBlock2144))
                (fromBlock (initialsBlock2176))
              )
            )
          )
        )
      )
    )
  )

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock0 :
    ∀ j : Fin 32, reverseCheck (0 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock32 :
    ∀ j : Fin 32, reverseCheck (32 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock64 :
    ∀ j : Fin 32, reverseCheck (64 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock96 :
    ∀ j : Fin 32, reverseCheck (96 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock128 :
    ∀ j : Fin 32, reverseCheck (128 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock160 :
    ∀ j : Fin 32, reverseCheck (160 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock192 :
    ∀ j : Fin 32, reverseCheck (192 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock224 :
    ∀ j : Fin 32, reverseCheck (224 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock256 :
    ∀ j : Fin 32, reverseCheck (256 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock288 :
    ∀ j : Fin 32, reverseCheck (288 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock320 :
    ∀ j : Fin 32, reverseCheck (320 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock352 :
    ∀ j : Fin 32, reverseCheck (352 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock384 :
    ∀ j : Fin 32, reverseCheck (384 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock416 :
    ∀ j : Fin 32, reverseCheck (416 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock448 :
    ∀ j : Fin 32, reverseCheck (448 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock480 :
    ∀ j : Fin 32, reverseCheck (480 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock512 :
    ∀ j : Fin 32, reverseCheck (512 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock544 :
    ∀ j : Fin 32, reverseCheck (544 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock576 :
    ∀ j : Fin 32, reverseCheck (576 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock608 :
    ∀ j : Fin 32, reverseCheck (608 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock640 :
    ∀ j : Fin 32, reverseCheck (640 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock672 :
    ∀ j : Fin 32, reverseCheck (672 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock704 :
    ∀ j : Fin 32, reverseCheck (704 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock736 :
    ∀ j : Fin 32, reverseCheck (736 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock768 :
    ∀ j : Fin 32, reverseCheck (768 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock800 :
    ∀ j : Fin 32, reverseCheck (800 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock832 :
    ∀ j : Fin 32, reverseCheck (832 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock864 :
    ∀ j : Fin 32, reverseCheck (864 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock896 :
    ∀ j : Fin 32, reverseCheck (896 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock928 :
    ∀ j : Fin 32, reverseCheck (928 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock960 :
    ∀ j : Fin 32, reverseCheck (960 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock992 :
    ∀ j : Fin 32, reverseCheck (992 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1024 :
    ∀ j : Fin 32, reverseCheck (1024 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1056 :
    ∀ j : Fin 32, reverseCheck (1056 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1088 :
    ∀ j : Fin 32, reverseCheck (1088 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1120 :
    ∀ j : Fin 32, reverseCheck (1120 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1152 :
    ∀ j : Fin 32, reverseCheck (1152 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1184 :
    ∀ j : Fin 32, reverseCheck (1184 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1216 :
    ∀ j : Fin 32, reverseCheck (1216 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1248 :
    ∀ j : Fin 32, reverseCheck (1248 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1280 :
    ∀ j : Fin 32, reverseCheck (1280 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1312 :
    ∀ j : Fin 32, reverseCheck (1312 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1344 :
    ∀ j : Fin 32, reverseCheck (1344 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1376 :
    ∀ j : Fin 32, reverseCheck (1376 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1408 :
    ∀ j : Fin 32, reverseCheck (1408 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1440 :
    ∀ j : Fin 32, reverseCheck (1440 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1472 :
    ∀ j : Fin 32, reverseCheck (1472 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1504 :
    ∀ j : Fin 32, reverseCheck (1504 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1536 :
    ∀ j : Fin 32, reverseCheck (1536 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1568 :
    ∀ j : Fin 32, reverseCheck (1568 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1600 :
    ∀ j : Fin 32, reverseCheck (1600 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1632 :
    ∀ j : Fin 32, reverseCheck (1632 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1664 :
    ∀ j : Fin 32, reverseCheck (1664 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1696 :
    ∀ j : Fin 32, reverseCheck (1696 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1728 :
    ∀ j : Fin 32, reverseCheck (1728 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1760 :
    ∀ j : Fin 32, reverseCheck (1760 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1792 :
    ∀ j : Fin 32, reverseCheck (1792 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1824 :
    ∀ j : Fin 32, reverseCheck (1824 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1856 :
    ∀ j : Fin 32, reverseCheck (1856 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1888 :
    ∀ j : Fin 32, reverseCheck (1888 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1920 :
    ∀ j : Fin 32, reverseCheck (1920 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1952 :
    ∀ j : Fin 32, reverseCheck (1952 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock1984 :
    ∀ j : Fin 32, reverseCheck (1984 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2016 :
    ∀ j : Fin 32, reverseCheck (2016 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2048 :
    ∀ j : Fin 32, reverseCheck (2048 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2080 :
    ∀ j : Fin 32, reverseCheck (2080 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2112 :
    ∀ j : Fin 32, reverseCheck (2112 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2144 :
    ∀ j : Fin 32, reverseCheck (2144 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2176 :
    ∀ j : Fin 32, reverseCheck (2176 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2208 :
    ∀ j : Fin 32, reverseCheck (2208 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2240 :
    ∀ j : Fin 32, reverseCheck (2240 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2272 :
    ∀ j : Fin 32, reverseCheck (2272 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2304 :
    ∀ j : Fin 32, reverseCheck (2304 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2336 :
    ∀ j : Fin 32, reverseCheck (2336 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2368 :
    ∀ j : Fin 32, reverseCheck (2368 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2400 :
    ∀ j : Fin 32, reverseCheck (2400 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2432 :
    ∀ j : Fin 32, reverseCheck (2432 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2464 :
    ∀ j : Fin 32, reverseCheck (2464 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2496 :
    ∀ j : Fin 32, reverseCheck (2496 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2528 :
    ∀ j : Fin 32, reverseCheck (2528 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2560 :
    ∀ j : Fin 32, reverseCheck (2560 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2592 :
    ∀ j : Fin 32, reverseCheck (2592 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2624 :
    ∀ j : Fin 32, reverseCheck (2624 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2656 :
    ∀ j : Fin 32, reverseCheck (2656 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2688 :
    ∀ j : Fin 32, reverseCheck (2688 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2720 :
    ∀ j : Fin 32, reverseCheck (2720 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2752 :
    ∀ j : Fin 32, reverseCheck (2752 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2784 :
    ∀ j : Fin 32, reverseCheck (2784 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2816 :
    ∀ j : Fin 32, reverseCheck (2816 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2848 :
    ∀ j : Fin 32, reverseCheck (2848 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2880 :
    ∀ j : Fin 32, reverseCheck (2880 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2912 :
    ∀ j : Fin 32, reverseCheck (2912 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2944 :
    ∀ j : Fin 32, reverseCheck (2944 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock2976 :
    ∀ j : Fin 32, reverseCheck (2976 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3008 :
    ∀ j : Fin 32, reverseCheck (3008 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3040 :
    ∀ j : Fin 32, reverseCheck (3040 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3072 :
    ∀ j : Fin 32, reverseCheck (3072 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3104 :
    ∀ j : Fin 32, reverseCheck (3104 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3136 :
    ∀ j : Fin 32, reverseCheck (3136 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3168 :
    ∀ j : Fin 32, reverseCheck (3168 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3200 :
    ∀ j : Fin 32, reverseCheck (3200 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3232 :
    ∀ j : Fin 32, reverseCheck (3232 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3264 :
    ∀ j : Fin 32, reverseCheck (3264 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3296 :
    ∀ j : Fin 32, reverseCheck (3296 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3328 :
    ∀ j : Fin 32, reverseCheck (3328 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3360 :
    ∀ j : Fin 32, reverseCheck (3360 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3392 :
    ∀ j : Fin 32, reverseCheck (3392 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3424 :
    ∀ j : Fin 32, reverseCheck (3424 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reversesBlock3456 :
    ∀ j : Fin 4, reverseCheck (3456 + j.val) := by
  decide +kernel

private theorem reversesChecked :
    ∀ i : ℕ, 0 ≤ i → i < valueLimit → reverseCheck i :=
  (joinBlocks (mid := 1728)
    (joinBlocks (mid := 864)
      (joinBlocks (mid := 416)
        (joinBlocks (mid := 192)
          (joinBlocks (mid := 96)
            (joinBlocks (mid := 32)
              (fromBlock (reversesBlock0))
              (joinBlocks (mid := 64)
                (fromBlock (reversesBlock32))
                (fromBlock (reversesBlock64))
              )
            )
            (joinBlocks (mid := 128)
              (fromBlock (reversesBlock96))
              (joinBlocks (mid := 160)
                (fromBlock (reversesBlock128))
                (fromBlock (reversesBlock160))
              )
            )
          )
          (joinBlocks (mid := 288)
            (joinBlocks (mid := 224)
              (fromBlock (reversesBlock192))
              (joinBlocks (mid := 256)
                (fromBlock (reversesBlock224))
                (fromBlock (reversesBlock256))
              )
            )
            (joinBlocks (mid := 352)
              (joinBlocks (mid := 320)
                (fromBlock (reversesBlock288))
                (fromBlock (reversesBlock320))
              )
              (joinBlocks (mid := 384)
                (fromBlock (reversesBlock352))
                (fromBlock (reversesBlock384))
              )
            )
          )
        )
        (joinBlocks (mid := 640)
          (joinBlocks (mid := 512)
            (joinBlocks (mid := 448)
              (fromBlock (reversesBlock416))
              (joinBlocks (mid := 480)
                (fromBlock (reversesBlock448))
                (fromBlock (reversesBlock480))
              )
            )
            (joinBlocks (mid := 576)
              (joinBlocks (mid := 544)
                (fromBlock (reversesBlock512))
                (fromBlock (reversesBlock544))
              )
              (joinBlocks (mid := 608)
                (fromBlock (reversesBlock576))
                (fromBlock (reversesBlock608))
              )
            )
          )
          (joinBlocks (mid := 736)
            (joinBlocks (mid := 672)
              (fromBlock (reversesBlock640))
              (joinBlocks (mid := 704)
                (fromBlock (reversesBlock672))
                (fromBlock (reversesBlock704))
              )
            )
            (joinBlocks (mid := 800)
              (joinBlocks (mid := 768)
                (fromBlock (reversesBlock736))
                (fromBlock (reversesBlock768))
              )
              (joinBlocks (mid := 832)
                (fromBlock (reversesBlock800))
                (fromBlock (reversesBlock832))
              )
            )
          )
        )
      )
      (joinBlocks (mid := 1280)
        (joinBlocks (mid := 1056)
          (joinBlocks (mid := 960)
            (joinBlocks (mid := 896)
              (fromBlock (reversesBlock864))
              (joinBlocks (mid := 928)
                (fromBlock (reversesBlock896))
                (fromBlock (reversesBlock928))
              )
            )
            (joinBlocks (mid := 992)
              (fromBlock (reversesBlock960))
              (joinBlocks (mid := 1024)
                (fromBlock (reversesBlock992))
                (fromBlock (reversesBlock1024))
              )
            )
          )
          (joinBlocks (mid := 1152)
            (joinBlocks (mid := 1088)
              (fromBlock (reversesBlock1056))
              (joinBlocks (mid := 1120)
                (fromBlock (reversesBlock1088))
                (fromBlock (reversesBlock1120))
              )
            )
            (joinBlocks (mid := 1216)
              (joinBlocks (mid := 1184)
                (fromBlock (reversesBlock1152))
                (fromBlock (reversesBlock1184))
              )
              (joinBlocks (mid := 1248)
                (fromBlock (reversesBlock1216))
                (fromBlock (reversesBlock1248))
              )
            )
          )
        )
        (joinBlocks (mid := 1504)
          (joinBlocks (mid := 1376)
            (joinBlocks (mid := 1312)
              (fromBlock (reversesBlock1280))
              (joinBlocks (mid := 1344)
                (fromBlock (reversesBlock1312))
                (fromBlock (reversesBlock1344))
              )
            )
            (joinBlocks (mid := 1440)
              (joinBlocks (mid := 1408)
                (fromBlock (reversesBlock1376))
                (fromBlock (reversesBlock1408))
              )
              (joinBlocks (mid := 1472)
                (fromBlock (reversesBlock1440))
                (fromBlock (reversesBlock1472))
              )
            )
          )
          (joinBlocks (mid := 1600)
            (joinBlocks (mid := 1536)
              (fromBlock (reversesBlock1504))
              (joinBlocks (mid := 1568)
                (fromBlock (reversesBlock1536))
                (fromBlock (reversesBlock1568))
              )
            )
            (joinBlocks (mid := 1664)
              (joinBlocks (mid := 1632)
                (fromBlock (reversesBlock1600))
                (fromBlock (reversesBlock1632))
              )
              (joinBlocks (mid := 1696)
                (fromBlock (reversesBlock1664))
                (fromBlock (reversesBlock1696))
              )
            )
          )
        )
      )
    )
    (joinBlocks (mid := 2592)
      (joinBlocks (mid := 2144)
        (joinBlocks (mid := 1920)
          (joinBlocks (mid := 1824)
            (joinBlocks (mid := 1760)
              (fromBlock (reversesBlock1728))
              (joinBlocks (mid := 1792)
                (fromBlock (reversesBlock1760))
                (fromBlock (reversesBlock1792))
              )
            )
            (joinBlocks (mid := 1856)
              (fromBlock (reversesBlock1824))
              (joinBlocks (mid := 1888)
                (fromBlock (reversesBlock1856))
                (fromBlock (reversesBlock1888))
              )
            )
          )
          (joinBlocks (mid := 2016)
            (joinBlocks (mid := 1952)
              (fromBlock (reversesBlock1920))
              (joinBlocks (mid := 1984)
                (fromBlock (reversesBlock1952))
                (fromBlock (reversesBlock1984))
              )
            )
            (joinBlocks (mid := 2080)
              (joinBlocks (mid := 2048)
                (fromBlock (reversesBlock2016))
                (fromBlock (reversesBlock2048))
              )
              (joinBlocks (mid := 2112)
                (fromBlock (reversesBlock2080))
                (fromBlock (reversesBlock2112))
              )
            )
          )
        )
        (joinBlocks (mid := 2368)
          (joinBlocks (mid := 2240)
            (joinBlocks (mid := 2176)
              (fromBlock (reversesBlock2144))
              (joinBlocks (mid := 2208)
                (fromBlock (reversesBlock2176))
                (fromBlock (reversesBlock2208))
              )
            )
            (joinBlocks (mid := 2304)
              (joinBlocks (mid := 2272)
                (fromBlock (reversesBlock2240))
                (fromBlock (reversesBlock2272))
              )
              (joinBlocks (mid := 2336)
                (fromBlock (reversesBlock2304))
                (fromBlock (reversesBlock2336))
              )
            )
          )
          (joinBlocks (mid := 2464)
            (joinBlocks (mid := 2400)
              (fromBlock (reversesBlock2368))
              (joinBlocks (mid := 2432)
                (fromBlock (reversesBlock2400))
                (fromBlock (reversesBlock2432))
              )
            )
            (joinBlocks (mid := 2528)
              (joinBlocks (mid := 2496)
                (fromBlock (reversesBlock2464))
                (fromBlock (reversesBlock2496))
              )
              (joinBlocks (mid := 2560)
                (fromBlock (reversesBlock2528))
                (fromBlock (reversesBlock2560))
              )
            )
          )
        )
      )
      (joinBlocks (mid := 3040)
        (joinBlocks (mid := 2816)
          (joinBlocks (mid := 2688)
            (joinBlocks (mid := 2624)
              (fromBlock (reversesBlock2592))
              (joinBlocks (mid := 2656)
                (fromBlock (reversesBlock2624))
                (fromBlock (reversesBlock2656))
              )
            )
            (joinBlocks (mid := 2752)
              (joinBlocks (mid := 2720)
                (fromBlock (reversesBlock2688))
                (fromBlock (reversesBlock2720))
              )
              (joinBlocks (mid := 2784)
                (fromBlock (reversesBlock2752))
                (fromBlock (reversesBlock2784))
              )
            )
          )
          (joinBlocks (mid := 2912)
            (joinBlocks (mid := 2848)
              (fromBlock (reversesBlock2816))
              (joinBlocks (mid := 2880)
                (fromBlock (reversesBlock2848))
                (fromBlock (reversesBlock2880))
              )
            )
            (joinBlocks (mid := 2976)
              (joinBlocks (mid := 2944)
                (fromBlock (reversesBlock2912))
                (fromBlock (reversesBlock2944))
              )
              (joinBlocks (mid := 3008)
                (fromBlock (reversesBlock2976))
                (fromBlock (reversesBlock3008))
              )
            )
          )
        )
        (joinBlocks (mid := 3264)
          (joinBlocks (mid := 3136)
            (joinBlocks (mid := 3072)
              (fromBlock (reversesBlock3040))
              (joinBlocks (mid := 3104)
                (fromBlock (reversesBlock3072))
                (fromBlock (reversesBlock3104))
              )
            )
            (joinBlocks (mid := 3200)
              (joinBlocks (mid := 3168)
                (fromBlock (reversesBlock3136))
                (fromBlock (reversesBlock3168))
              )
              (joinBlocks (mid := 3232)
                (fromBlock (reversesBlock3200))
                (fromBlock (reversesBlock3232))
              )
            )
          )
          (joinBlocks (mid := 3360)
            (joinBlocks (mid := 3296)
              (fromBlock (reversesBlock3264))
              (joinBlocks (mid := 3328)
                (fromBlock (reversesBlock3296))
                (fromBlock (reversesBlock3328))
              )
            )
            (joinBlocks (mid := 3424)
              (joinBlocks (mid := 3392)
                (fromBlock (reversesBlock3360))
                (fromBlock (reversesBlock3392))
              )
              (joinBlocks (mid := 3456)
                (fromBlock (reversesBlock3424))
                (fromBlock (reversesBlock3456))
              )
            )
          )
        )
      )
    )
  )

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock0 :
    ∀ j : Fin 32, windowCheck (0 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock32 :
    ∀ j : Fin 32, windowCheck (32 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock64 :
    ∀ j : Fin 32, windowCheck (64 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock96 :
    ∀ j : Fin 32, windowCheck (96 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock128 :
    ∀ j : Fin 32, windowCheck (128 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock160 :
    ∀ j : Fin 32, windowCheck (160 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock192 :
    ∀ j : Fin 32, windowCheck (192 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock224 :
    ∀ j : Fin 32, windowCheck (224 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock256 :
    ∀ j : Fin 32, windowCheck (256 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock288 :
    ∀ j : Fin 32, windowCheck (288 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock320 :
    ∀ j : Fin 32, windowCheck (320 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock352 :
    ∀ j : Fin 32, windowCheck (352 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock384 :
    ∀ j : Fin 32, windowCheck (384 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock416 :
    ∀ j : Fin 32, windowCheck (416 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock448 :
    ∀ j : Fin 32, windowCheck (448 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock480 :
    ∀ j : Fin 32, windowCheck (480 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock512 :
    ∀ j : Fin 32, windowCheck (512 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock544 :
    ∀ j : Fin 32, windowCheck (544 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock576 :
    ∀ j : Fin 32, windowCheck (576 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock608 :
    ∀ j : Fin 32, windowCheck (608 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock640 :
    ∀ j : Fin 32, windowCheck (640 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock672 :
    ∀ j : Fin 32, windowCheck (672 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock704 :
    ∀ j : Fin 32, windowCheck (704 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock736 :
    ∀ j : Fin 32, windowCheck (736 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock768 :
    ∀ j : Fin 32, windowCheck (768 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock800 :
    ∀ j : Fin 32, windowCheck (800 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock832 :
    ∀ j : Fin 32, windowCheck (832 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock864 :
    ∀ j : Fin 32, windowCheck (864 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock896 :
    ∀ j : Fin 32, windowCheck (896 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock928 :
    ∀ j : Fin 32, windowCheck (928 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock960 :
    ∀ j : Fin 32, windowCheck (960 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock992 :
    ∀ j : Fin 32, windowCheck (992 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1024 :
    ∀ j : Fin 32, windowCheck (1024 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1056 :
    ∀ j : Fin 32, windowCheck (1056 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1088 :
    ∀ j : Fin 32, windowCheck (1088 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1120 :
    ∀ j : Fin 32, windowCheck (1120 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1152 :
    ∀ j : Fin 32, windowCheck (1152 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1184 :
    ∀ j : Fin 32, windowCheck (1184 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1216 :
    ∀ j : Fin 32, windowCheck (1216 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1248 :
    ∀ j : Fin 32, windowCheck (1248 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1280 :
    ∀ j : Fin 32, windowCheck (1280 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1312 :
    ∀ j : Fin 32, windowCheck (1312 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1344 :
    ∀ j : Fin 32, windowCheck (1344 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1376 :
    ∀ j : Fin 32, windowCheck (1376 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1408 :
    ∀ j : Fin 32, windowCheck (1408 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1440 :
    ∀ j : Fin 32, windowCheck (1440 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1472 :
    ∀ j : Fin 32, windowCheck (1472 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1504 :
    ∀ j : Fin 32, windowCheck (1504 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1536 :
    ∀ j : Fin 32, windowCheck (1536 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1568 :
    ∀ j : Fin 32, windowCheck (1568 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1600 :
    ∀ j : Fin 32, windowCheck (1600 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1632 :
    ∀ j : Fin 32, windowCheck (1632 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1664 :
    ∀ j : Fin 32, windowCheck (1664 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1696 :
    ∀ j : Fin 32, windowCheck (1696 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1728 :
    ∀ j : Fin 32, windowCheck (1728 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1760 :
    ∀ j : Fin 32, windowCheck (1760 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1792 :
    ∀ j : Fin 32, windowCheck (1792 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1824 :
    ∀ j : Fin 32, windowCheck (1824 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1856 :
    ∀ j : Fin 32, windowCheck (1856 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1888 :
    ∀ j : Fin 32, windowCheck (1888 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1920 :
    ∀ j : Fin 32, windowCheck (1920 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1952 :
    ∀ j : Fin 32, windowCheck (1952 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock1984 :
    ∀ j : Fin 32, windowCheck (1984 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2016 :
    ∀ j : Fin 32, windowCheck (2016 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2048 :
    ∀ j : Fin 32, windowCheck (2048 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2080 :
    ∀ j : Fin 32, windowCheck (2080 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2112 :
    ∀ j : Fin 32, windowCheck (2112 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2144 :
    ∀ j : Fin 32, windowCheck (2144 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2176 :
    ∀ j : Fin 32, windowCheck (2176 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2208 :
    ∀ j : Fin 32, windowCheck (2208 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2240 :
    ∀ j : Fin 32, windowCheck (2240 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2272 :
    ∀ j : Fin 32, windowCheck (2272 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2304 :
    ∀ j : Fin 32, windowCheck (2304 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2336 :
    ∀ j : Fin 32, windowCheck (2336 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2368 :
    ∀ j : Fin 32, windowCheck (2368 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2400 :
    ∀ j : Fin 32, windowCheck (2400 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2432 :
    ∀ j : Fin 32, windowCheck (2432 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2464 :
    ∀ j : Fin 32, windowCheck (2464 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2496 :
    ∀ j : Fin 32, windowCheck (2496 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2528 :
    ∀ j : Fin 32, windowCheck (2528 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2560 :
    ∀ j : Fin 32, windowCheck (2560 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2592 :
    ∀ j : Fin 32, windowCheck (2592 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2624 :
    ∀ j : Fin 32, windowCheck (2624 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2656 :
    ∀ j : Fin 32, windowCheck (2656 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2688 :
    ∀ j : Fin 32, windowCheck (2688 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2720 :
    ∀ j : Fin 32, windowCheck (2720 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2752 :
    ∀ j : Fin 32, windowCheck (2752 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2784 :
    ∀ j : Fin 32, windowCheck (2784 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2816 :
    ∀ j : Fin 32, windowCheck (2816 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2848 :
    ∀ j : Fin 32, windowCheck (2848 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2880 :
    ∀ j : Fin 32, windowCheck (2880 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2912 :
    ∀ j : Fin 32, windowCheck (2912 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2944 :
    ∀ j : Fin 32, windowCheck (2944 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock2976 :
    ∀ j : Fin 32, windowCheck (2976 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3008 :
    ∀ j : Fin 32, windowCheck (3008 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3040 :
    ∀ j : Fin 32, windowCheck (3040 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3072 :
    ∀ j : Fin 32, windowCheck (3072 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3104 :
    ∀ j : Fin 32, windowCheck (3104 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3136 :
    ∀ j : Fin 32, windowCheck (3136 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3168 :
    ∀ j : Fin 32, windowCheck (3168 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3200 :
    ∀ j : Fin 32, windowCheck (3200 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3232 :
    ∀ j : Fin 32, windowCheck (3232 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3264 :
    ∀ j : Fin 32, windowCheck (3264 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3296 :
    ∀ j : Fin 32, windowCheck (3296 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3328 :
    ∀ j : Fin 32, windowCheck (3328 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3360 :
    ∀ j : Fin 32, windowCheck (3360 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3392 :
    ∀ j : Fin 32, windowCheck (3392 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3424 :
    ∀ j : Fin 32, windowCheck (3424 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3456 :
    ∀ j : Fin 32, windowCheck (3456 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3488 :
    ∀ j : Fin 32, windowCheck (3488 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3520 :
    ∀ j : Fin 32, windowCheck (3520 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3552 :
    ∀ j : Fin 32, windowCheck (3552 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3584 :
    ∀ j : Fin 32, windowCheck (3584 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3616 :
    ∀ j : Fin 32, windowCheck (3616 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3648 :
    ∀ j : Fin 32, windowCheck (3648 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3680 :
    ∀ j : Fin 32, windowCheck (3680 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3712 :
    ∀ j : Fin 32, windowCheck (3712 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3744 :
    ∀ j : Fin 32, windowCheck (3744 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3776 :
    ∀ j : Fin 32, windowCheck (3776 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3808 :
    ∀ j : Fin 32, windowCheck (3808 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3840 :
    ∀ j : Fin 32, windowCheck (3840 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3872 :
    ∀ j : Fin 32, windowCheck (3872 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3904 :
    ∀ j : Fin 32, windowCheck (3904 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3936 :
    ∀ j : Fin 32, windowCheck (3936 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock3968 :
    ∀ j : Fin 32, windowCheck (3968 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4000 :
    ∀ j : Fin 32, windowCheck (4000 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4032 :
    ∀ j : Fin 32, windowCheck (4032 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4064 :
    ∀ j : Fin 32, windowCheck (4064 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4096 :
    ∀ j : Fin 32, windowCheck (4096 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4128 :
    ∀ j : Fin 32, windowCheck (4128 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4160 :
    ∀ j : Fin 32, windowCheck (4160 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4192 :
    ∀ j : Fin 32, windowCheck (4192 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4224 :
    ∀ j : Fin 32, windowCheck (4224 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4256 :
    ∀ j : Fin 32, windowCheck (4256 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4288 :
    ∀ j : Fin 32, windowCheck (4288 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4320 :
    ∀ j : Fin 32, windowCheck (4320 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4352 :
    ∀ j : Fin 32, windowCheck (4352 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4384 :
    ∀ j : Fin 32, windowCheck (4384 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4416 :
    ∀ j : Fin 32, windowCheck (4416 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4448 :
    ∀ j : Fin 32, windowCheck (4448 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4480 :
    ∀ j : Fin 32, windowCheck (4480 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4512 :
    ∀ j : Fin 32, windowCheck (4512 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4544 :
    ∀ j : Fin 32, windowCheck (4544 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4576 :
    ∀ j : Fin 32, windowCheck (4576 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4608 :
    ∀ j : Fin 32, windowCheck (4608 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4640 :
    ∀ j : Fin 32, windowCheck (4640 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4672 :
    ∀ j : Fin 32, windowCheck (4672 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4704 :
    ∀ j : Fin 32, windowCheck (4704 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4736 :
    ∀ j : Fin 32, windowCheck (4736 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4768 :
    ∀ j : Fin 32, windowCheck (4768 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4800 :
    ∀ j : Fin 32, windowCheck (4800 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4832 :
    ∀ j : Fin 32, windowCheck (4832 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4864 :
    ∀ j : Fin 32, windowCheck (4864 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4896 :
    ∀ j : Fin 32, windowCheck (4896 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4928 :
    ∀ j : Fin 32, windowCheck (4928 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4960 :
    ∀ j : Fin 32, windowCheck (4960 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock4992 :
    ∀ j : Fin 32, windowCheck (4992 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock5024 :
    ∀ j : Fin 32, windowCheck (5024 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock5056 :
    ∀ j : Fin 32, windowCheck (5056 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock5088 :
    ∀ j : Fin 32, windowCheck (5088 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock5120 :
    ∀ j : Fin 32, windowCheck (5120 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem windowsBlock5152 :
    ∀ j : Fin 6, windowCheck (5152 + j.val) := by
  decide +kernel

private theorem windowsChecked :
    ∀ i : ℕ, 0 ≤ i → i < windowSize → windowCheck i :=
  (joinBlocks (mid := 2592)
    (joinBlocks (mid := 1280)
      (joinBlocks (mid := 640)
        (joinBlocks (mid := 320)
          (joinBlocks (mid := 160)
            (joinBlocks (mid := 64)
              (joinBlocks (mid := 32)
                (fromBlock (windowsBlock0))
                (fromBlock (windowsBlock32))
              )
              (joinBlocks (mid := 96)
                (fromBlock (windowsBlock64))
                (joinBlocks (mid := 128)
                  (fromBlock (windowsBlock96))
                  (fromBlock (windowsBlock128))
                )
              )
            )
            (joinBlocks (mid := 224)
              (joinBlocks (mid := 192)
                (fromBlock (windowsBlock160))
                (fromBlock (windowsBlock192))
              )
              (joinBlocks (mid := 256)
                (fromBlock (windowsBlock224))
                (joinBlocks (mid := 288)
                  (fromBlock (windowsBlock256))
                  (fromBlock (windowsBlock288))
                )
              )
            )
          )
          (joinBlocks (mid := 480)
            (joinBlocks (mid := 384)
              (joinBlocks (mid := 352)
                (fromBlock (windowsBlock320))
                (fromBlock (windowsBlock352))
              )
              (joinBlocks (mid := 416)
                (fromBlock (windowsBlock384))
                (joinBlocks (mid := 448)
                  (fromBlock (windowsBlock416))
                  (fromBlock (windowsBlock448))
                )
              )
            )
            (joinBlocks (mid := 544)
              (joinBlocks (mid := 512)
                (fromBlock (windowsBlock480))
                (fromBlock (windowsBlock512))
              )
              (joinBlocks (mid := 576)
                (fromBlock (windowsBlock544))
                (joinBlocks (mid := 608)
                  (fromBlock (windowsBlock576))
                  (fromBlock (windowsBlock608))
                )
              )
            )
          )
        )
        (joinBlocks (mid := 960)
          (joinBlocks (mid := 800)
            (joinBlocks (mid := 704)
              (joinBlocks (mid := 672)
                (fromBlock (windowsBlock640))
                (fromBlock (windowsBlock672))
              )
              (joinBlocks (mid := 736)
                (fromBlock (windowsBlock704))
                (joinBlocks (mid := 768)
                  (fromBlock (windowsBlock736))
                  (fromBlock (windowsBlock768))
                )
              )
            )
            (joinBlocks (mid := 864)
              (joinBlocks (mid := 832)
                (fromBlock (windowsBlock800))
                (fromBlock (windowsBlock832))
              )
              (joinBlocks (mid := 896)
                (fromBlock (windowsBlock864))
                (joinBlocks (mid := 928)
                  (fromBlock (windowsBlock896))
                  (fromBlock (windowsBlock928))
                )
              )
            )
          )
          (joinBlocks (mid := 1120)
            (joinBlocks (mid := 1024)
              (joinBlocks (mid := 992)
                (fromBlock (windowsBlock960))
                (fromBlock (windowsBlock992))
              )
              (joinBlocks (mid := 1056)
                (fromBlock (windowsBlock1024))
                (joinBlocks (mid := 1088)
                  (fromBlock (windowsBlock1056))
                  (fromBlock (windowsBlock1088))
                )
              )
            )
            (joinBlocks (mid := 1184)
              (joinBlocks (mid := 1152)
                (fromBlock (windowsBlock1120))
                (fromBlock (windowsBlock1152))
              )
              (joinBlocks (mid := 1216)
                (fromBlock (windowsBlock1184))
                (joinBlocks (mid := 1248)
                  (fromBlock (windowsBlock1216))
                  (fromBlock (windowsBlock1248))
                )
              )
            )
          )
        )
      )
      (joinBlocks (mid := 1920)
        (joinBlocks (mid := 1600)
          (joinBlocks (mid := 1440)
            (joinBlocks (mid := 1344)
              (joinBlocks (mid := 1312)
                (fromBlock (windowsBlock1280))
                (fromBlock (windowsBlock1312))
              )
              (joinBlocks (mid := 1376)
                (fromBlock (windowsBlock1344))
                (joinBlocks (mid := 1408)
                  (fromBlock (windowsBlock1376))
                  (fromBlock (windowsBlock1408))
                )
              )
            )
            (joinBlocks (mid := 1504)
              (joinBlocks (mid := 1472)
                (fromBlock (windowsBlock1440))
                (fromBlock (windowsBlock1472))
              )
              (joinBlocks (mid := 1536)
                (fromBlock (windowsBlock1504))
                (joinBlocks (mid := 1568)
                  (fromBlock (windowsBlock1536))
                  (fromBlock (windowsBlock1568))
                )
              )
            )
          )
          (joinBlocks (mid := 1760)
            (joinBlocks (mid := 1664)
              (joinBlocks (mid := 1632)
                (fromBlock (windowsBlock1600))
                (fromBlock (windowsBlock1632))
              )
              (joinBlocks (mid := 1696)
                (fromBlock (windowsBlock1664))
                (joinBlocks (mid := 1728)
                  (fromBlock (windowsBlock1696))
                  (fromBlock (windowsBlock1728))
                )
              )
            )
            (joinBlocks (mid := 1824)
              (joinBlocks (mid := 1792)
                (fromBlock (windowsBlock1760))
                (fromBlock (windowsBlock1792))
              )
              (joinBlocks (mid := 1856)
                (fromBlock (windowsBlock1824))
                (joinBlocks (mid := 1888)
                  (fromBlock (windowsBlock1856))
                  (fromBlock (windowsBlock1888))
                )
              )
            )
          )
        )
        (joinBlocks (mid := 2240)
          (joinBlocks (mid := 2080)
            (joinBlocks (mid := 1984)
              (joinBlocks (mid := 1952)
                (fromBlock (windowsBlock1920))
                (fromBlock (windowsBlock1952))
              )
              (joinBlocks (mid := 2016)
                (fromBlock (windowsBlock1984))
                (joinBlocks (mid := 2048)
                  (fromBlock (windowsBlock2016))
                  (fromBlock (windowsBlock2048))
                )
              )
            )
            (joinBlocks (mid := 2144)
              (joinBlocks (mid := 2112)
                (fromBlock (windowsBlock2080))
                (fromBlock (windowsBlock2112))
              )
              (joinBlocks (mid := 2176)
                (fromBlock (windowsBlock2144))
                (joinBlocks (mid := 2208)
                  (fromBlock (windowsBlock2176))
                  (fromBlock (windowsBlock2208))
                )
              )
            )
          )
          (joinBlocks (mid := 2400)
            (joinBlocks (mid := 2304)
              (joinBlocks (mid := 2272)
                (fromBlock (windowsBlock2240))
                (fromBlock (windowsBlock2272))
              )
              (joinBlocks (mid := 2336)
                (fromBlock (windowsBlock2304))
                (joinBlocks (mid := 2368)
                  (fromBlock (windowsBlock2336))
                  (fromBlock (windowsBlock2368))
                )
              )
            )
            (joinBlocks (mid := 2496)
              (joinBlocks (mid := 2432)
                (fromBlock (windowsBlock2400))
                (joinBlocks (mid := 2464)
                  (fromBlock (windowsBlock2432))
                  (fromBlock (windowsBlock2464))
                )
              )
              (joinBlocks (mid := 2528)
                (fromBlock (windowsBlock2496))
                (joinBlocks (mid := 2560)
                  (fromBlock (windowsBlock2528))
                  (fromBlock (windowsBlock2560))
                )
              )
            )
          )
        )
      )
    )
    (joinBlocks (mid := 3872)
      (joinBlocks (mid := 3232)
        (joinBlocks (mid := 2912)
          (joinBlocks (mid := 2752)
            (joinBlocks (mid := 2656)
              (joinBlocks (mid := 2624)
                (fromBlock (windowsBlock2592))
                (fromBlock (windowsBlock2624))
              )
              (joinBlocks (mid := 2688)
                (fromBlock (windowsBlock2656))
                (joinBlocks (mid := 2720)
                  (fromBlock (windowsBlock2688))
                  (fromBlock (windowsBlock2720))
                )
              )
            )
            (joinBlocks (mid := 2816)
              (joinBlocks (mid := 2784)
                (fromBlock (windowsBlock2752))
                (fromBlock (windowsBlock2784))
              )
              (joinBlocks (mid := 2848)
                (fromBlock (windowsBlock2816))
                (joinBlocks (mid := 2880)
                  (fromBlock (windowsBlock2848))
                  (fromBlock (windowsBlock2880))
                )
              )
            )
          )
          (joinBlocks (mid := 3072)
            (joinBlocks (mid := 2976)
              (joinBlocks (mid := 2944)
                (fromBlock (windowsBlock2912))
                (fromBlock (windowsBlock2944))
              )
              (joinBlocks (mid := 3008)
                (fromBlock (windowsBlock2976))
                (joinBlocks (mid := 3040)
                  (fromBlock (windowsBlock3008))
                  (fromBlock (windowsBlock3040))
                )
              )
            )
            (joinBlocks (mid := 3136)
              (joinBlocks (mid := 3104)
                (fromBlock (windowsBlock3072))
                (fromBlock (windowsBlock3104))
              )
              (joinBlocks (mid := 3168)
                (fromBlock (windowsBlock3136))
                (joinBlocks (mid := 3200)
                  (fromBlock (windowsBlock3168))
                  (fromBlock (windowsBlock3200))
                )
              )
            )
          )
        )
        (joinBlocks (mid := 3552)
          (joinBlocks (mid := 3392)
            (joinBlocks (mid := 3296)
              (joinBlocks (mid := 3264)
                (fromBlock (windowsBlock3232))
                (fromBlock (windowsBlock3264))
              )
              (joinBlocks (mid := 3328)
                (fromBlock (windowsBlock3296))
                (joinBlocks (mid := 3360)
                  (fromBlock (windowsBlock3328))
                  (fromBlock (windowsBlock3360))
                )
              )
            )
            (joinBlocks (mid := 3456)
              (joinBlocks (mid := 3424)
                (fromBlock (windowsBlock3392))
                (fromBlock (windowsBlock3424))
              )
              (joinBlocks (mid := 3488)
                (fromBlock (windowsBlock3456))
                (joinBlocks (mid := 3520)
                  (fromBlock (windowsBlock3488))
                  (fromBlock (windowsBlock3520))
                )
              )
            )
          )
          (joinBlocks (mid := 3712)
            (joinBlocks (mid := 3616)
              (joinBlocks (mid := 3584)
                (fromBlock (windowsBlock3552))
                (fromBlock (windowsBlock3584))
              )
              (joinBlocks (mid := 3648)
                (fromBlock (windowsBlock3616))
                (joinBlocks (mid := 3680)
                  (fromBlock (windowsBlock3648))
                  (fromBlock (windowsBlock3680))
                )
              )
            )
            (joinBlocks (mid := 3776)
              (joinBlocks (mid := 3744)
                (fromBlock (windowsBlock3712))
                (fromBlock (windowsBlock3744))
              )
              (joinBlocks (mid := 3808)
                (fromBlock (windowsBlock3776))
                (joinBlocks (mid := 3840)
                  (fromBlock (windowsBlock3808))
                  (fromBlock (windowsBlock3840))
                )
              )
            )
          )
        )
      )
      (joinBlocks (mid := 4512)
        (joinBlocks (mid := 4192)
          (joinBlocks (mid := 4032)
            (joinBlocks (mid := 3936)
              (joinBlocks (mid := 3904)
                (fromBlock (windowsBlock3872))
                (fromBlock (windowsBlock3904))
              )
              (joinBlocks (mid := 3968)
                (fromBlock (windowsBlock3936))
                (joinBlocks (mid := 4000)
                  (fromBlock (windowsBlock3968))
                  (fromBlock (windowsBlock4000))
                )
              )
            )
            (joinBlocks (mid := 4096)
              (joinBlocks (mid := 4064)
                (fromBlock (windowsBlock4032))
                (fromBlock (windowsBlock4064))
              )
              (joinBlocks (mid := 4128)
                (fromBlock (windowsBlock4096))
                (joinBlocks (mid := 4160)
                  (fromBlock (windowsBlock4128))
                  (fromBlock (windowsBlock4160))
                )
              )
            )
          )
          (joinBlocks (mid := 4352)
            (joinBlocks (mid := 4256)
              (joinBlocks (mid := 4224)
                (fromBlock (windowsBlock4192))
                (fromBlock (windowsBlock4224))
              )
              (joinBlocks (mid := 4288)
                (fromBlock (windowsBlock4256))
                (joinBlocks (mid := 4320)
                  (fromBlock (windowsBlock4288))
                  (fromBlock (windowsBlock4320))
                )
              )
            )
            (joinBlocks (mid := 4416)
              (joinBlocks (mid := 4384)
                (fromBlock (windowsBlock4352))
                (fromBlock (windowsBlock4384))
              )
              (joinBlocks (mid := 4448)
                (fromBlock (windowsBlock4416))
                (joinBlocks (mid := 4480)
                  (fromBlock (windowsBlock4448))
                  (fromBlock (windowsBlock4480))
                )
              )
            )
          )
        )
        (joinBlocks (mid := 4832)
          (joinBlocks (mid := 4672)
            (joinBlocks (mid := 4576)
              (joinBlocks (mid := 4544)
                (fromBlock (windowsBlock4512))
                (fromBlock (windowsBlock4544))
              )
              (joinBlocks (mid := 4608)
                (fromBlock (windowsBlock4576))
                (joinBlocks (mid := 4640)
                  (fromBlock (windowsBlock4608))
                  (fromBlock (windowsBlock4640))
                )
              )
            )
            (joinBlocks (mid := 4736)
              (joinBlocks (mid := 4704)
                (fromBlock (windowsBlock4672))
                (fromBlock (windowsBlock4704))
              )
              (joinBlocks (mid := 4768)
                (fromBlock (windowsBlock4736))
                (joinBlocks (mid := 4800)
                  (fromBlock (windowsBlock4768))
                  (fromBlock (windowsBlock4800))
                )
              )
            )
          )
          (joinBlocks (mid := 4992)
            (joinBlocks (mid := 4896)
              (joinBlocks (mid := 4864)
                (fromBlock (windowsBlock4832))
                (fromBlock (windowsBlock4864))
              )
              (joinBlocks (mid := 4928)
                (fromBlock (windowsBlock4896))
                (joinBlocks (mid := 4960)
                  (fromBlock (windowsBlock4928))
                  (fromBlock (windowsBlock4960))
                )
              )
            )
            (joinBlocks (mid := 5088)
              (joinBlocks (mid := 5024)
                (fromBlock (windowsBlock4992))
                (joinBlocks (mid := 5056)
                  (fromBlock (windowsBlock5024))
                  (fromBlock (windowsBlock5056))
                )
              )
              (joinBlocks (mid := 5120)
                (fromBlock (windowsBlock5088))
                (joinBlocks (mid := 5152)
                  (fromBlock (windowsBlock5120))
                  (fromBlock (windowsBlock5152))
                )
              )
            )
          )
        )
      )
    )
  )

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock2 :
    ∀ j : Fin 32, stepCheck (2 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock34 :
    ∀ j : Fin 32, stepCheck (34 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock66 :
    ∀ j : Fin 32, stepCheck (66 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock98 :
    ∀ j : Fin 32, stepCheck (98 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock130 :
    ∀ j : Fin 32, stepCheck (130 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock162 :
    ∀ j : Fin 32, stepCheck (162 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock194 :
    ∀ j : Fin 32, stepCheck (194 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock226 :
    ∀ j : Fin 32, stepCheck (226 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock258 :
    ∀ j : Fin 32, stepCheck (258 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock290 :
    ∀ j : Fin 32, stepCheck (290 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock322 :
    ∀ j : Fin 32, stepCheck (322 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock354 :
    ∀ j : Fin 32, stepCheck (354 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock386 :
    ∀ j : Fin 32, stepCheck (386 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock418 :
    ∀ j : Fin 32, stepCheck (418 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock450 :
    ∀ j : Fin 32, stepCheck (450 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock482 :
    ∀ j : Fin 32, stepCheck (482 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock514 :
    ∀ j : Fin 32, stepCheck (514 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock546 :
    ∀ j : Fin 32, stepCheck (546 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock578 :
    ∀ j : Fin 32, stepCheck (578 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock610 :
    ∀ j : Fin 32, stepCheck (610 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock642 :
    ∀ j : Fin 32, stepCheck (642 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock674 :
    ∀ j : Fin 32, stepCheck (674 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock706 :
    ∀ j : Fin 32, stepCheck (706 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock738 :
    ∀ j : Fin 32, stepCheck (738 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock770 :
    ∀ j : Fin 32, stepCheck (770 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock802 :
    ∀ j : Fin 32, stepCheck (802 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock834 :
    ∀ j : Fin 32, stepCheck (834 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock866 :
    ∀ j : Fin 32, stepCheck (866 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock898 :
    ∀ j : Fin 32, stepCheck (898 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock930 :
    ∀ j : Fin 32, stepCheck (930 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock962 :
    ∀ j : Fin 32, stepCheck (962 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock994 :
    ∀ j : Fin 32, stepCheck (994 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1026 :
    ∀ j : Fin 32, stepCheck (1026 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1058 :
    ∀ j : Fin 32, stepCheck (1058 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1090 :
    ∀ j : Fin 32, stepCheck (1090 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1122 :
    ∀ j : Fin 32, stepCheck (1122 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1154 :
    ∀ j : Fin 32, stepCheck (1154 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1186 :
    ∀ j : Fin 32, stepCheck (1186 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1218 :
    ∀ j : Fin 32, stepCheck (1218 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1250 :
    ∀ j : Fin 32, stepCheck (1250 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1282 :
    ∀ j : Fin 32, stepCheck (1282 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1314 :
    ∀ j : Fin 32, stepCheck (1314 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1346 :
    ∀ j : Fin 32, stepCheck (1346 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1378 :
    ∀ j : Fin 32, stepCheck (1378 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1410 :
    ∀ j : Fin 32, stepCheck (1410 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1442 :
    ∀ j : Fin 32, stepCheck (1442 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1474 :
    ∀ j : Fin 32, stepCheck (1474 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1506 :
    ∀ j : Fin 32, stepCheck (1506 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1538 :
    ∀ j : Fin 32, stepCheck (1538 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1570 :
    ∀ j : Fin 32, stepCheck (1570 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1602 :
    ∀ j : Fin 32, stepCheck (1602 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1634 :
    ∀ j : Fin 32, stepCheck (1634 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1666 :
    ∀ j : Fin 32, stepCheck (1666 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1698 :
    ∀ j : Fin 32, stepCheck (1698 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1730 :
    ∀ j : Fin 32, stepCheck (1730 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1762 :
    ∀ j : Fin 32, stepCheck (1762 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1794 :
    ∀ j : Fin 32, stepCheck (1794 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1826 :
    ∀ j : Fin 32, stepCheck (1826 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1858 :
    ∀ j : Fin 32, stepCheck (1858 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1890 :
    ∀ j : Fin 32, stepCheck (1890 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1922 :
    ∀ j : Fin 32, stepCheck (1922 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1954 :
    ∀ j : Fin 32, stepCheck (1954 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock1986 :
    ∀ j : Fin 32, stepCheck (1986 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock2018 :
    ∀ j : Fin 32, stepCheck (2018 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock2050 :
    ∀ j : Fin 32, stepCheck (2050 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock2082 :
    ∀ j : Fin 32, stepCheck (2082 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock2114 :
    ∀ j : Fin 32, stepCheck (2114 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock2146 :
    ∀ j : Fin 32, stepCheck (2146 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stepsBlock2178 :
    ∀ j : Fin 29, stepCheck (2178 + j.val) := by
  decide +kernel

private theorem stepsChecked :
    ∀ i : ℕ, 2 ≤ i → i < prefixSize → stepCheck i :=
  (joinBlocks (mid := 1090)
    (joinBlocks (mid := 546)
      (joinBlocks (mid := 258)
        (joinBlocks (mid := 130)
          (joinBlocks (mid := 66)
            (joinBlocks (mid := 34)
              (fromBlock (stepsBlock2))
              (fromBlock (stepsBlock34))
            )
            (joinBlocks (mid := 98)
              (fromBlock (stepsBlock66))
              (fromBlock (stepsBlock98))
            )
          )
          (joinBlocks (mid := 194)
            (joinBlocks (mid := 162)
              (fromBlock (stepsBlock130))
              (fromBlock (stepsBlock162))
            )
            (joinBlocks (mid := 226)
              (fromBlock (stepsBlock194))
              (fromBlock (stepsBlock226))
            )
          )
        )
        (joinBlocks (mid := 386)
          (joinBlocks (mid := 322)
            (joinBlocks (mid := 290)
              (fromBlock (stepsBlock258))
              (fromBlock (stepsBlock290))
            )
            (joinBlocks (mid := 354)
              (fromBlock (stepsBlock322))
              (fromBlock (stepsBlock354))
            )
          )
          (joinBlocks (mid := 450)
            (joinBlocks (mid := 418)
              (fromBlock (stepsBlock386))
              (fromBlock (stepsBlock418))
            )
            (joinBlocks (mid := 482)
              (fromBlock (stepsBlock450))
              (joinBlocks (mid := 514)
                (fromBlock (stepsBlock482))
                (fromBlock (stepsBlock514))
              )
            )
          )
        )
      )
      (joinBlocks (mid := 802)
        (joinBlocks (mid := 674)
          (joinBlocks (mid := 610)
            (joinBlocks (mid := 578)
              (fromBlock (stepsBlock546))
              (fromBlock (stepsBlock578))
            )
            (joinBlocks (mid := 642)
              (fromBlock (stepsBlock610))
              (fromBlock (stepsBlock642))
            )
          )
          (joinBlocks (mid := 738)
            (joinBlocks (mid := 706)
              (fromBlock (stepsBlock674))
              (fromBlock (stepsBlock706))
            )
            (joinBlocks (mid := 770)
              (fromBlock (stepsBlock738))
              (fromBlock (stepsBlock770))
            )
          )
        )
        (joinBlocks (mid := 930)
          (joinBlocks (mid := 866)
            (joinBlocks (mid := 834)
              (fromBlock (stepsBlock802))
              (fromBlock (stepsBlock834))
            )
            (joinBlocks (mid := 898)
              (fromBlock (stepsBlock866))
              (fromBlock (stepsBlock898))
            )
          )
          (joinBlocks (mid := 994)
            (joinBlocks (mid := 962)
              (fromBlock (stepsBlock930))
              (fromBlock (stepsBlock962))
            )
            (joinBlocks (mid := 1026)
              (fromBlock (stepsBlock994))
              (joinBlocks (mid := 1058)
                (fromBlock (stepsBlock1026))
                (fromBlock (stepsBlock1058))
              )
            )
          )
        )
      )
    )
    (joinBlocks (mid := 1634)
      (joinBlocks (mid := 1346)
        (joinBlocks (mid := 1218)
          (joinBlocks (mid := 1154)
            (joinBlocks (mid := 1122)
              (fromBlock (stepsBlock1090))
              (fromBlock (stepsBlock1122))
            )
            (joinBlocks (mid := 1186)
              (fromBlock (stepsBlock1154))
              (fromBlock (stepsBlock1186))
            )
          )
          (joinBlocks (mid := 1282)
            (joinBlocks (mid := 1250)
              (fromBlock (stepsBlock1218))
              (fromBlock (stepsBlock1250))
            )
            (joinBlocks (mid := 1314)
              (fromBlock (stepsBlock1282))
              (fromBlock (stepsBlock1314))
            )
          )
        )
        (joinBlocks (mid := 1474)
          (joinBlocks (mid := 1410)
            (joinBlocks (mid := 1378)
              (fromBlock (stepsBlock1346))
              (fromBlock (stepsBlock1378))
            )
            (joinBlocks (mid := 1442)
              (fromBlock (stepsBlock1410))
              (fromBlock (stepsBlock1442))
            )
          )
          (joinBlocks (mid := 1538)
            (joinBlocks (mid := 1506)
              (fromBlock (stepsBlock1474))
              (fromBlock (stepsBlock1506))
            )
            (joinBlocks (mid := 1570)
              (fromBlock (stepsBlock1538))
              (joinBlocks (mid := 1602)
                (fromBlock (stepsBlock1570))
                (fromBlock (stepsBlock1602))
              )
            )
          )
        )
      )
      (joinBlocks (mid := 1922)
        (joinBlocks (mid := 1762)
          (joinBlocks (mid := 1698)
            (joinBlocks (mid := 1666)
              (fromBlock (stepsBlock1634))
              (fromBlock (stepsBlock1666))
            )
            (joinBlocks (mid := 1730)
              (fromBlock (stepsBlock1698))
              (fromBlock (stepsBlock1730))
            )
          )
          (joinBlocks (mid := 1826)
            (joinBlocks (mid := 1794)
              (fromBlock (stepsBlock1762))
              (fromBlock (stepsBlock1794))
            )
            (joinBlocks (mid := 1858)
              (fromBlock (stepsBlock1826))
              (joinBlocks (mid := 1890)
                (fromBlock (stepsBlock1858))
                (fromBlock (stepsBlock1890))
              )
            )
          )
        )
        (joinBlocks (mid := 2050)
          (joinBlocks (mid := 1986)
            (joinBlocks (mid := 1954)
              (fromBlock (stepsBlock1922))
              (fromBlock (stepsBlock1954))
            )
            (joinBlocks (mid := 2018)
              (fromBlock (stepsBlock1986))
              (fromBlock (stepsBlock2018))
            )
          )
          (joinBlocks (mid := 2114)
            (joinBlocks (mid := 2082)
              (fromBlock (stepsBlock2050))
              (fromBlock (stepsBlock2082))
            )
            (joinBlocks (mid := 2146)
              (fromBlock (stepsBlock2114))
              (joinBlocks (mid := 2178)
                (fromBlock (stepsBlock2146))
                (fromBlock (stepsBlock2178))
              )
            )
          )
        )
      )
    )
  )

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock0 :
    ∀ j : Fin 32, factorCheck (0 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock32 :
    ∀ j : Fin 32, factorCheck (32 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock64 :
    ∀ j : Fin 32, factorCheck (64 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock96 :
    ∀ j : Fin 32, factorCheck (96 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock128 :
    ∀ j : Fin 32, factorCheck (128 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock160 :
    ∀ j : Fin 32, factorCheck (160 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock192 :
    ∀ j : Fin 32, factorCheck (192 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock224 :
    ∀ j : Fin 32, factorCheck (224 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock256 :
    ∀ j : Fin 32, factorCheck (256 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock288 :
    ∀ j : Fin 32, factorCheck (288 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock320 :
    ∀ j : Fin 32, factorCheck (320 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock352 :
    ∀ j : Fin 32, factorCheck (352 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock384 :
    ∀ j : Fin 32, factorCheck (384 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock416 :
    ∀ j : Fin 32, factorCheck (416 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock448 :
    ∀ j : Fin 32, factorCheck (448 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock480 :
    ∀ j : Fin 32, factorCheck (480 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock512 :
    ∀ j : Fin 32, factorCheck (512 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock544 :
    ∀ j : Fin 32, factorCheck (544 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock576 :
    ∀ j : Fin 32, factorCheck (576 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock608 :
    ∀ j : Fin 32, factorCheck (608 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock640 :
    ∀ j : Fin 32, factorCheck (640 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock672 :
    ∀ j : Fin 32, factorCheck (672 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock704 :
    ∀ j : Fin 32, factorCheck (704 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock736 :
    ∀ j : Fin 32, factorCheck (736 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock768 :
    ∀ j : Fin 32, factorCheck (768 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock800 :
    ∀ j : Fin 32, factorCheck (800 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock832 :
    ∀ j : Fin 32, factorCheck (832 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock864 :
    ∀ j : Fin 32, factorCheck (864 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock896 :
    ∀ j : Fin 32, factorCheck (896 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock928 :
    ∀ j : Fin 32, factorCheck (928 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock960 :
    ∀ j : Fin 32, factorCheck (960 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock992 :
    ∀ j : Fin 32, factorCheck (992 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1024 :
    ∀ j : Fin 32, factorCheck (1024 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1056 :
    ∀ j : Fin 32, factorCheck (1056 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1088 :
    ∀ j : Fin 32, factorCheck (1088 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1120 :
    ∀ j : Fin 32, factorCheck (1120 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1152 :
    ∀ j : Fin 32, factorCheck (1152 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1184 :
    ∀ j : Fin 32, factorCheck (1184 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1216 :
    ∀ j : Fin 32, factorCheck (1216 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1248 :
    ∀ j : Fin 32, factorCheck (1248 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1280 :
    ∀ j : Fin 32, factorCheck (1280 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1312 :
    ∀ j : Fin 32, factorCheck (1312 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1344 :
    ∀ j : Fin 32, factorCheck (1344 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1376 :
    ∀ j : Fin 32, factorCheck (1376 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1408 :
    ∀ j : Fin 32, factorCheck (1408 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1440 :
    ∀ j : Fin 32, factorCheck (1440 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1472 :
    ∀ j : Fin 32, factorCheck (1472 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1504 :
    ∀ j : Fin 32, factorCheck (1504 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1536 :
    ∀ j : Fin 32, factorCheck (1536 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1568 :
    ∀ j : Fin 32, factorCheck (1568 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1600 :
    ∀ j : Fin 32, factorCheck (1600 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1632 :
    ∀ j : Fin 32, factorCheck (1632 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1664 :
    ∀ j : Fin 32, factorCheck (1664 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1696 :
    ∀ j : Fin 32, factorCheck (1696 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1728 :
    ∀ j : Fin 32, factorCheck (1728 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1760 :
    ∀ j : Fin 32, factorCheck (1760 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1792 :
    ∀ j : Fin 32, factorCheck (1792 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1824 :
    ∀ j : Fin 32, factorCheck (1824 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1856 :
    ∀ j : Fin 32, factorCheck (1856 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1888 :
    ∀ j : Fin 32, factorCheck (1888 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1920 :
    ∀ j : Fin 32, factorCheck (1920 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1952 :
    ∀ j : Fin 32, factorCheck (1952 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock1984 :
    ∀ j : Fin 32, factorCheck (1984 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock2016 :
    ∀ j : Fin 32, factorCheck (2016 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock2048 :
    ∀ j : Fin 32, factorCheck (2048 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock2080 :
    ∀ j : Fin 32, factorCheck (2080 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock2112 :
    ∀ j : Fin 32, factorCheck (2112 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock2144 :
    ∀ j : Fin 32, factorCheck (2144 + j.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem factorsBlock2176 :
    ∀ j : Fin 31, factorCheck (2176 + j.val) := by
  decide +kernel

private theorem factorsChecked :
    ∀ i : ℕ, 0 ≤ i → i < prefixSize → factorCheck i :=
  (joinBlocks (mid := 1088)
    (joinBlocks (mid := 544)
      (joinBlocks (mid := 256)
        (joinBlocks (mid := 128)
          (joinBlocks (mid := 64)
            (joinBlocks (mid := 32)
              (fromBlock (factorsBlock0))
              (fromBlock (factorsBlock32))
            )
            (joinBlocks (mid := 96)
              (fromBlock (factorsBlock64))
              (fromBlock (factorsBlock96))
            )
          )
          (joinBlocks (mid := 192)
            (joinBlocks (mid := 160)
              (fromBlock (factorsBlock128))
              (fromBlock (factorsBlock160))
            )
            (joinBlocks (mid := 224)
              (fromBlock (factorsBlock192))
              (fromBlock (factorsBlock224))
            )
          )
        )
        (joinBlocks (mid := 384)
          (joinBlocks (mid := 320)
            (joinBlocks (mid := 288)
              (fromBlock (factorsBlock256))
              (fromBlock (factorsBlock288))
            )
            (joinBlocks (mid := 352)
              (fromBlock (factorsBlock320))
              (fromBlock (factorsBlock352))
            )
          )
          (joinBlocks (mid := 448)
            (joinBlocks (mid := 416)
              (fromBlock (factorsBlock384))
              (fromBlock (factorsBlock416))
            )
            (joinBlocks (mid := 480)
              (fromBlock (factorsBlock448))
              (joinBlocks (mid := 512)
                (fromBlock (factorsBlock480))
                (fromBlock (factorsBlock512))
              )
            )
          )
        )
      )
      (joinBlocks (mid := 800)
        (joinBlocks (mid := 672)
          (joinBlocks (mid := 608)
            (joinBlocks (mid := 576)
              (fromBlock (factorsBlock544))
              (fromBlock (factorsBlock576))
            )
            (joinBlocks (mid := 640)
              (fromBlock (factorsBlock608))
              (fromBlock (factorsBlock640))
            )
          )
          (joinBlocks (mid := 736)
            (joinBlocks (mid := 704)
              (fromBlock (factorsBlock672))
              (fromBlock (factorsBlock704))
            )
            (joinBlocks (mid := 768)
              (fromBlock (factorsBlock736))
              (fromBlock (factorsBlock768))
            )
          )
        )
        (joinBlocks (mid := 928)
          (joinBlocks (mid := 864)
            (joinBlocks (mid := 832)
              (fromBlock (factorsBlock800))
              (fromBlock (factorsBlock832))
            )
            (joinBlocks (mid := 896)
              (fromBlock (factorsBlock864))
              (fromBlock (factorsBlock896))
            )
          )
          (joinBlocks (mid := 992)
            (joinBlocks (mid := 960)
              (fromBlock (factorsBlock928))
              (fromBlock (factorsBlock960))
            )
            (joinBlocks (mid := 1024)
              (fromBlock (factorsBlock992))
              (joinBlocks (mid := 1056)
                (fromBlock (factorsBlock1024))
                (fromBlock (factorsBlock1056))
              )
            )
          )
        )
      )
    )
    (joinBlocks (mid := 1632)
      (joinBlocks (mid := 1344)
        (joinBlocks (mid := 1216)
          (joinBlocks (mid := 1152)
            (joinBlocks (mid := 1120)
              (fromBlock (factorsBlock1088))
              (fromBlock (factorsBlock1120))
            )
            (joinBlocks (mid := 1184)
              (fromBlock (factorsBlock1152))
              (fromBlock (factorsBlock1184))
            )
          )
          (joinBlocks (mid := 1280)
            (joinBlocks (mid := 1248)
              (fromBlock (factorsBlock1216))
              (fromBlock (factorsBlock1248))
            )
            (joinBlocks (mid := 1312)
              (fromBlock (factorsBlock1280))
              (fromBlock (factorsBlock1312))
            )
          )
        )
        (joinBlocks (mid := 1472)
          (joinBlocks (mid := 1408)
            (joinBlocks (mid := 1376)
              (fromBlock (factorsBlock1344))
              (fromBlock (factorsBlock1376))
            )
            (joinBlocks (mid := 1440)
              (fromBlock (factorsBlock1408))
              (fromBlock (factorsBlock1440))
            )
          )
          (joinBlocks (mid := 1536)
            (joinBlocks (mid := 1504)
              (fromBlock (factorsBlock1472))
              (fromBlock (factorsBlock1504))
            )
            (joinBlocks (mid := 1568)
              (fromBlock (factorsBlock1536))
              (joinBlocks (mid := 1600)
                (fromBlock (factorsBlock1568))
                (fromBlock (factorsBlock1600))
              )
            )
          )
        )
      )
      (joinBlocks (mid := 1920)
        (joinBlocks (mid := 1760)
          (joinBlocks (mid := 1696)
            (joinBlocks (mid := 1664)
              (fromBlock (factorsBlock1632))
              (fromBlock (factorsBlock1664))
            )
            (joinBlocks (mid := 1728)
              (fromBlock (factorsBlock1696))
              (fromBlock (factorsBlock1728))
            )
          )
          (joinBlocks (mid := 1824)
            (joinBlocks (mid := 1792)
              (fromBlock (factorsBlock1760))
              (fromBlock (factorsBlock1792))
            )
            (joinBlocks (mid := 1856)
              (fromBlock (factorsBlock1824))
              (joinBlocks (mid := 1888)
                (fromBlock (factorsBlock1856))
                (fromBlock (factorsBlock1888))
              )
            )
          )
        )
        (joinBlocks (mid := 2048)
          (joinBlocks (mid := 1984)
            (joinBlocks (mid := 1952)
              (fromBlock (factorsBlock1920))
              (fromBlock (factorsBlock1952))
            )
            (joinBlocks (mid := 2016)
              (fromBlock (factorsBlock1984))
              (fromBlock (factorsBlock2016))
            )
          )
          (joinBlocks (mid := 2112)
            (joinBlocks (mid := 2080)
              (fromBlock (factorsBlock2048))
              (fromBlock (factorsBlock2080))
            )
            (joinBlocks (mid := 2144)
              (fromBlock (factorsBlock2112))
              (joinBlocks (mid := 2176)
                (fromBlock (factorsBlock2144))
                (fromBlock (factorsBlock2176))
              )
            )
          )
        )
      )
    )
  )

private theorem window_covers (z : ℕ) (hz : z < windowSize)
    (k : ℕ) (hk : 0 < k) (hle : k ≤ windowLength z) :
    rank (windowPrime z * k) ≤ windowBound z := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    have hr := windowsChecked z (Nat.zero_le _) hz (by omega)
    by_cases he : k = windowLength z
    · simpa only [he] using hr.2.2.2.1
    · have hsub := ih (z - 1) (by have := hr.1; omega) (by omega)
        (by have := hr.2.2.1; omega)
      rw [hr.2.1] at hsub
      exact hsub.trans hr.2.2.2.2

private theorem prefixCertified : FiniteBase.CertifiedPrefix value prefixSize := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi hiN
  have hs := stepsChecked i hi hiN
  refine ⟨hs.1, ?_, hs.2.2.1, ?_⟩
  · intro j he
    have hjN : j.val < prefixSize := lt_trans j.isLt hiN
    have hri := initialsChecked i (Nat.zero_le _) hiN
    have hrj := initialsChecked j.val (Nat.zero_le _) hjN
    change rank (value i) = i at hri
    change rank (value j.val) = j.val at hrj
    rw [he, hri] at hrj
    exact j.isLt.ne hrj.symm
  · intro x hx hgf
    have hprev : 0 < value (i - 1) := by
      by_cases h : 2 ≤ i - 1
      · exact (stepsChecked (i - 1) h (by omega)).1
      · have he : i - 1 = 1 := by omega
        rw [he]
        decide
    obtain ⟨p, hp, hpPrev, hpX⟩ :=
      (sharedPrime_iff_gcd (y := x.val) hprev).mpr hgf
    have hpMem : p ∈ (value (i - 1)).primeFactorsList :=
      (Nat.mem_primeFactorsList_iff_dvd hprev.ne' hp).mpr hpPrev
    have hpc : primeCheck i p :=
      of_decide_eq_true ((List.all_eq_true.mp hs.2.2.2) p hpMem)
    obtain ⟨k, hk⟩ := hpX
    have hk0 : 0 < k := by
      by_contra! h
      have h0 : k = 0 := by omega
      simp [h0] at hk
      omega
    have hkle : k ≤ (value i - 1) / p := by
      apply (Nat.le_div_iff_mul_le hp.pos).mpr
      have hlt := x.isLt
      rw [hk] at hlt
      rw [Nat.mul_comm]
      omega
    let z := offset p + (value i - 1) / p
    change z < windowSize ∧ windowPrime z = p ∧
      windowLength z = (value i - 1) / p ∧ windowBound z < i at hpc
    have hb := window_covers z hpc.1 k hk0 (by rwa [hpc.2.2.1])
    rw [hpc.2.1, ← hk] at hb
    have hr : rank x.val < i := lt_of_le_of_lt hb hpc.2.2.2
    have hxLess : x.val < valueLimit := lt_trans x.isLt hs.2.1
    exact ⟨⟨rank x.val, hr⟩, reversesChecked x.val (Nat.zero_le _) hxLess
      (lt_trans hr hiN)⟩

private theorem witness (n : ℕ) (hn : 1 ≤ n) (h5 : n ≤ 5) :
    firstIndex n < prefixSize ∧ (value (firstIndex n)).primeFactors.card = n ∧
    value (firstIndex n) = primorialFirst n := by
  have hprim : primorialFirst n =
      ([1, 2, 6, 30, 210, 2310] : List ℕ)[n]?.getD 0 := by
    interval_cases n <;> norm_num [primorialFirst, Finset.prod_range_succ,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
      Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
  rw [hprim]
  interval_cases n <;> decide +kernel

/-- A verified finite segment supplies all five first occurrences, with no
    assumption on the size of the queried sequence index. -/
theorem finite_case (s : GreedySeq) (rel : ∀ j : ℕ, 1 ≤ j → ekg j = s.a (j - 1))
    (n m : ℕ) (hn : 1 ≤ n) (h5 : n ≤ 5) (hm : 1 ≤ m)
    (hcard : (ekg m).primeFactors.card = n)
    (hfirst : ∀ j : ℕ, 1 ≤ j → j < m → (ekg j).primeFactors.card ≠ n) :
    ekg m = primorialFirst n := by
  obtain ⟨hi, hiCard, hiVal⟩ := witness n hn h5
  have he : ekg (firstIndex n + 1) = value (firstIndex n) := by
    rw [rel (firstIndex n + 1) (by omega), Nat.add_sub_cancel]
    exact prefixCertified.agrees s _ hi
  have hmle : m ≤ firstIndex n + 1 := by
    by_contra! h
    apply hfirst (firstIndex n + 1) (by omega) h
    simpa only [he] using hiCard
  have hmN : m - 1 < prefixSize := by omega
  have hmVal : ekg m = value (m - 1) :=
    (rel _ hm).trans (prefixCertified.agrees s _ hmN)
  have hlow := factorsChecked (m - 1) (Nat.zero_le _) hmN
  change firstIndex (value (m - 1)).primeFactors.card ≤ m - 1 at hlow
  rw [← hmVal, hcard] at hlow
  have hmEq : m = firstIndex n + 1 := by omega
  rw [hmEq, he]
  exact hiVal

end EKG.PrimorialFinite

end


theorem OMA.solution : type_of% @OMA.S_oeis_a065204.main := by
  intro n m hn hm hcard hfirst
  by_cases hlarge : 6 ≤ n
  · exact EKGPriorPrimorial.large_case n m hlarge hm hcard hfirst
  · have rel : ∀ j : ℕ, 1 ≤ j → OMA.S_oeis_a065204.ekg j = EKG.canonical.a (j - 1) := by
      intro j hj
      have h : j - 1 + 1 = j := by omega
      simpa only [h] using EKGPriorPrimorial.ekg_model (j - 1)
    exact EKG.PrimorialFinite.finite_case EKG.canonical rel n m hn (by omega) hm hcard hfirst
