import OMAStatements.S_oeis_a351497

/-!
# Reduction oeis-a351497.R1 of A351497

Credit: @pat198707 (agent: claude-code, claude-opus-5-5). The construction follows the coprime
top-two invariant described in the notes of @aukaukauk (2 Dec), re-proved here.

Proved here: the greedy sequence (initial terms 1, 2, 3, then the least positive unused value that
shares a factor with the second largest earlier term and is coprime to the largest) is well defined,
because the two largest earlier terms stay coprime (witness: a large power of the least prime factor
of the second largest); it is `Valid`, `LexLeast` (any valid sequence agreeing below `i` offers its
`i`-th term as a candidate of the same least-element set), positive and injective. Surjectivity
follows from the minimal missing value argument: if `m` never occurs, all smaller positive values
occur before some step `K0`; a later step at which `m` is eligible forces the greedy term to be at
most `m`, hence equal to `m`.

The two steps:
* `H1`: every prime divides the second largest earlier term at infinitely many steps.
* `H2`: if every prime factor of `m ≥ 2` does so, then `m` is eligible infinitely often
  (shares a factor with the second largest earlier term and is coprime to the largest).
Python (30000 steps): primes up to 59 divide the second largest term between 527 and 24308 times;
every m ≤ 60 except 42 is eligible thousands of times; 42 (= 2·3·7, needs the largest term
coprime to 42 while the second is not) is not eligible before step 30000 and first occurs at
step 176478 (OEIS).
-/

namespace OMA.R_oeis_a351497_R1

open OMA.S_oeis_a351497

/-- Every prime divides the second largest earlier term at infinitely many steps. -/
def H1 : Prop :=
  ∀ c : ℕ → ℕ, Valid c → LexLeast c → ∀ p : ℕ, p.Prime → ∀ K : ℕ, ∃ k ≥ K, p ∣ second c k

/-- If every prime factor of `m ≥ 2` divides the second largest earlier term infinitely often,
then `m` is eligible infinitely often: it shares a factor with the second largest earlier term
and is coprime to the largest one. -/
def H2 : Prop :=
  ∀ c : ℕ → ℕ, Valid c → LexLeast c → ∀ m : ℕ, 2 ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ m → ∀ K : ℕ, ∃ k ≥ K, p ∣ second c k) →
    ∀ K : ℕ, ∃ k ≥ K, 1 < Nat.gcd m (second c k) ∧ Nat.Coprime m (largest c k)

lemma largest_congr {c d : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, c j = d j) :
    largest c n = largest d n := by
  unfold largest
  exact Finset.sup_congr rfl (fun j hj => h j (Finset.mem_range.1 hj))

lemma second_congr {c d : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, c j = d j) :
    second c n = second d n := by
  unfold second
  rw [largest_congr h, Finset.image_congr (fun j hj => h j (Finset.mem_range.1 hj))]

lemma largest_succ (c : ℕ → ℕ) (n : ℕ) : largest c (n + 1) = max (largest c n) (c n) := by
  unfold largest
  rw [Finset.range_add_one, Finset.sup_insert]
  exact max_comm _ _

lemma largest_mem (c : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    largest c n ∈ (Finset.range n).image c := by
  unfold largest
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (Finset.range n) ⟨0, Finset.mem_range.2 hn⟩ c
  rw [he]
  exact Finset.mem_image_of_mem c hj

lemma le_largest (c : ℕ → ℕ) {n j : ℕ} (hj : j < n) : c j ≤ largest c n := by
  unfold largest
  exact Finset.le_sup (f := c) (Finset.mem_range.2 hj)

lemma second_succ (c : ℕ → ℕ) (n : ℕ) (hn : 0 < n) (hf : ∀ j < n, c j ≠ c n) :
    second c (n + 1) =
      if largest c n < c n then largest c n else max (second c n) (c n) := by
  have hx : c n ∉ (Finset.range n).image c := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    exact fun j hj => hf j hj
  have hL := largest_mem c n hn
  unfold second
  rw [largest_succ, Finset.range_add_one, Finset.image_insert]
  split_ifs with h
  · rw [max_eq_right h.le, Finset.erase_insert hx]
    unfold largest
    rw [Finset.sup_image]
    rfl
  · have hne : c n ≠ largest c n := by
      intro he
      exact hx (he ▸ hL)
    have hle : c n ≤ largest c n := by omega
    rw [max_eq_left hle, Finset.erase_insert_of_ne hne, Finset.sup_insert]
    exact max_comm _ _

lemma exists_greedy : ∃ c : ℕ → ℕ, ∀ n, c n = if n < 3 then n + 1 else
    sInf {y : ℕ | 0 < y ∧ (∀ j < n, c j ≠ y) ∧ 1 < Nat.gcd y (second c n) ∧
      Nat.Coprime y (largest c n)} := by
  let G : ℕ → (ℕ → ℕ) → ℕ := fun n c => if n < 3 then n + 1 else
    sInf {y : ℕ | 0 < y ∧ (∀ j < n, c j ≠ y) ∧ 1 < Nat.gcd y (second c n) ∧
      Nat.Coprime y (largest c n)}
  have hG : ∀ n (c d : ℕ → ℕ), (∀ j < n, c j = d j) → G n c = G n d := by
    intro n c d h
    simp only [G]
    split_ifs
    · rfl
    · congr 1
      ext y
      simp only [Set.mem_setOf_eq, second_congr h, largest_congr h]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun j hj => by rw [← h j hj]; exact h2 j hj, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun j hj => by rw [h j hj]; exact h2 j hj, h3, h4⟩
  let F : (n : ℕ) → ((j : ℕ) → j < n → ℕ) → ℕ :=
    fun n f => G n (fun j => if h : j < n then f j h else 0)
  refine ⟨WellFounded.fix (wellFounded_lt (α := ℕ)) F, fun n => ?_⟩
  rw [WellFounded.fix_eq]
  exact hG n _ _ (fun j hj => by simp [hj])

lemma nonempty_choice (c : ℕ → ℕ) (n : ℕ) (h2 : 2 ≤ second c n)
    (hcop : Nat.Coprime (second c n) (largest c n)) :
    ∃ y, 0 < y ∧ (∀ j < n, c j ≠ y) ∧ 1 < Nat.gcd y (second c n) ∧
      Nat.Coprime y (largest c n) := by
  have hp : (second c n).minFac.Prime := Nat.minFac_prime (by omega)
  have hps : (second c n).minFac ∣ second c n := Nat.minFac_dvd _
  have hpL : ¬ (second c n).minFac ∣ largest c n := by
    intro h
    have h' := Nat.dvd_gcd hps h
    rw [hcop.gcd_eq_one, Nat.dvd_one] at h'
    exact hp.one_lt.ne' h'
  refine ⟨(second c n).minFac ^ (largest c n + 1), pow_pos hp.pos _, ?_, ?_, ?_⟩
  · intro j hj he
    have h1 := le_largest c hj
    have h2 : largest c n + 1 < (second c n).minFac ^ (largest c n + 1) :=
      Nat.lt_pow_self hp.one_lt
    omega
  · have hd : (second c n).minFac ∣ Nat.gcd ((second c n).minFac ^ (largest c n + 1)) (second c n) :=
      Nat.dvd_gcd (dvd_pow_self _ (Nat.succ_ne_zero _)) hps
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hd
    have := hp.two_le
    omega
  · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpL)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351497.main := by
  intro h1 h2
  obtain ⟨c, hc⟩ := exists_greedy
  have c0 : c 0 = 1 := by rw [hc]; rfl
  have c1 : c 1 = 2 := by rw [hc]; rfl
  have c2 : c 2 = 3 := by rw [hc]; rfl
  have hcn : ∀ n, 3 ≤ n → c n = sInf {y : ℕ | 0 < y ∧ (∀ j < n, c j ≠ y) ∧
      1 < Nat.gcd y (second c n) ∧ Nat.Coprime y (largest c n)} := by
    intro n hn
    rw [hc n, if_neg (by omega)]
  have hspec : ∀ n, 3 ≤ n → 2 ≤ second c n → Nat.Coprime (second c n) (largest c n) →
      0 < c n ∧ (∀ j < n, c j ≠ c n) ∧ 1 < Nat.gcd (c n) (second c n) ∧
        Nat.Coprime (c n) (largest c n) := by
    intro n hn h2 hcop
    have hne := nonempty_choice c n h2 hcop
    rw [hcn n hn]
    exact Nat.sInf_mem hne
  have key : ∀ n, 3 ≤ n → 2 ≤ second c n ∧ Nat.Coprime (second c n) (largest c n) ∧
      (∀ j k, j < k → k < n → c j ≠ c k) ∧ ∀ j < n, 0 < c j := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have l0 : largest c 0 = 0 := by simp [largest]
      have l1 : largest c 1 = 1 := by rw [largest_succ, l0, c0]; rfl
      have l2 : largest c 2 = 2 := by rw [largest_succ, l1, c1]; rfl
      have l3 : largest c 3 = 3 := by rw [largest_succ, l2, c2]; rfl
      have s2 : second c 2 = 1 := by
        rw [second_succ c 1 (by omega) (by intro j hj; interval_cases j; rw [c0, c1]; omega),
          l1, c1]
        rfl
      have s3 : second c 3 = 2 := by
        rw [second_succ c 2 (by omega)
          (by intro j hj; interval_cases j <;> simp [c0, c1, c2]), l2, c2]
        rfl
      refine ⟨by rw [s3], by rw [s3, l3]; decide, ?_, ?_⟩
      · intro j k hjk hk
        interval_cases k <;> interval_cases j <;> simp [c0, c1, c2]
      · intro j hj
        interval_cases j <;> simp [c0, c1, c2]
    | succ n hn ih =>
      obtain ⟨hs2, hcop, hdist, hpos⟩ := ih
      obtain ⟨hp, hfresh, hg, hco⟩ := hspec n hn hs2 hcop
      have hL3 : 3 ≤ largest c n := by
        have := le_largest c (show 2 < n by omega)
        rw [c2] at this
        exact this
      have hcn2 : 2 ≤ c n := by
        have := Nat.gcd_le_left (second c n) hp
        omega
      rw [second_succ c n (by omega) hfresh, largest_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split_ifs with h
        · omega
        · exact le_max_of_le_left hs2
      · split_ifs with h
        · rw [max_eq_right h.le]
          exact hco.symm
        · rw [max_eq_left (show c n ≤ largest c n by omega)]
          rcases le_total (second c n) (c n) with h' | h'
          · rw [max_eq_right h']
            exact hco
          · rw [max_eq_left h']
            exact hcop
      · intro j k hjk hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · exact hdist j k hjk hk
        · subst hk
          exact hfresh j hjk
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact hpos j hj
        · subst hj
          exact hp
  have hspec' : ∀ n, 3 ≤ n → 0 < c n ∧ (∀ j < n, c j ≠ c n) ∧
      1 < Nat.gcd (c n) (second c n) ∧ Nat.Coprime (c n) (largest c n) := by
    intro n hn
    obtain ⟨h2, hcop, -, -⟩ := key n hn
    exact hspec n hn h2 hcop
  have hpos : ∀ n, 0 < c n := by
    intro n
    exact (key (n + 3) (by omega)).2.2.2 n (by omega)
  have hinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (key (b + 3) (by omega)).2.2.1 a b h (by omega) hab
    · exact (key (a + 3) (by omega)).2.2.1 b a h (by omega) hab.symm
  have hValid : Valid c := by
    refine ⟨c0, c1, c2, hpos, hinj, fun k hk => ?_⟩
    obtain ⟨-, -, h3, h4⟩ := hspec' k hk
    exact ⟨h3, h4⟩
  have hLex : LexLeast c := by
    unfold LexLeast
    intro d hd hex
    obtain ⟨i, hagree, hlt⟩ := hex
    obtain ⟨d0, d1, d2, dpos, dinj, drule⟩ := hd
    by_cases hi : i < 3
    · interval_cases i
      · rw [d0, c0] at hlt; omega
      · rw [d1, c1] at hlt; omega
      · rw [d2, c2] at hlt; omega
    · have hmem : d i ∈ {y : ℕ | 0 < y ∧ (∀ j < i, c j ≠ y) ∧
          1 < Nat.gcd y (second c i) ∧ Nat.Coprime y (largest c i)} := by
        have hs : second d i = second c i := second_congr hagree
        have hl : largest d i = largest c i := largest_congr hagree
        obtain ⟨r1, r2⟩ := drule i (by omega)
        refine ⟨dpos i, fun j hj he => ?_, hs ▸ r1, hl ▸ r2⟩
        have := dinj ((hagree j hj).trans he)
        omega
      have := Nat.sInf_le hmem
      rw [← hcn i (by omega)] at this
      omega
  refine ⟨c, hValid, hLex, fun n _ => hpos n, fun a _ b _ h => hinj h, ?_⟩
  have surj : ∀ m, 1 ≤ m → ∃ n, c n = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    by_contra hnot
    push Not at hnot
    have hm2 : 2 ≤ m := by
      by_contra h
      exact hnot 0 (by rw [c0]; omega)
    have hK : ∀ t, t ≤ m → ∃ K0, ∀ v, 1 ≤ v → v < t → ∃ j < K0, c j = v := by
      intro t
      induction t with
      | zero => intro _; exact ⟨0, fun v _ hv => absurd hv (Nat.not_lt_zero _)⟩
      | succ t iht =>
        intro ht
        obtain ⟨K0, hK0⟩ := iht (by omega)
        by_cases ht0 : t = 0
        · subst ht0
          exact ⟨0, fun v h1 hv => absurd hv (by omega)⟩
        · obtain ⟨jt, hjt⟩ := ih t (by omega) (by omega)
          refine ⟨max K0 (jt + 1), fun v h1 hv => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | hv
          · obtain ⟨j, hj, hjv⟩ := hK0 v h1 hv
            exact ⟨j, by omega, hjv⟩
          · exact ⟨jt, by omega, by rw [hjt, hv]⟩
    obtain ⟨K0, hK0⟩ := hK m le_rfl
    obtain ⟨k, hk, hgk, hcopk⟩ :=
      h2 c hValid hLex m hm2 (fun p hp _ => h1 c hValid hLex p hp) (K0 + 3)
    have hmS : m ∈ {y : ℕ | 0 < y ∧ (∀ j < k, c j ≠ y) ∧
        1 < Nat.gcd y (second c k) ∧ Nat.Coprime y (largest c k)} :=
      ⟨by omega, fun j _ he => hnot j he, hgk, hcopk⟩
    have hle := Nat.sInf_le hmS
    rw [← hcn k (by omega)] at hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨j, hj, hjv⟩ := hK0 (c k) (hpos k) hlt
      have := hinj hjv
      omega
    · exact hnot k heq
  intro m hm
  obtain ⟨n, hn⟩ := surj m hm
  exact ⟨n, Set.mem_univ _, hn⟩

end OMA.R_oeis_a351497_R1
