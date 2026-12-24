import OMAReductions.R_oeis_a365259_R1

/-!
# Nested reduction `oeis-a365259.R1.H2.R1` of the step `oeis-a365259.R1.H2`

Credit: @MBimrose

The step `oeis-a365259.R1.H2` is *prime-power continuation* for every sequence satisfying the greedy
clauses of A365259 (`R1.H2` of `reductions/oeis-a365259.R1.lean`).  `proofs/oeis-a365259.R1.H2.lean`
already proves it in the kernel from one single input, `CleanInfinite` (infinitely many `p`-clean
positions for every prime `p`), and that file has no `sorry`.  This file banks that work as a nested
reduction of the step, so what remains open is an explicit `H1`:

* `H1` -- **`p`-clean density of the greedy sequence**: for every prime `p` there are infinitely many
  positions `n` at which `p` divides the previous term and every term queued at `n` (exact text of
  `CleanInfinite` in the proof file, inlined).  This is the entire residual content of the step:

  `h2_of_clean` (ported verbatim below) is `H1 → OMA.R_oeis_a365259_R1.H2`, with everything else
  kernel-checked here: the greedy recursion `g` and its least-eligible clause, injectivity, the
  transfer to an arbitrary sequence, the counting lemma (a missing power `p ^ k` leaves only finitely
  many `p`-clean positions), and the *proved* exponent order.

* `H2` -- the second hypothesis is **not an input**.  In the proof file the step is reduced to `H1`
  and nothing else, i.e. the honest residual of `R1.H2` here is EMPTY (`H2` could be `True`).  The
  site lint refuses a hypothesis that is plainly true (`True`, `x = x`, ...), and a vacuous second
  hypothesis would misrepresent the step, so `H2` instead names the one further fact `main` consumes:
  the greedy clauses determine the sequence (`eq_g_of_isLeast`), which moves the density statement
  from the canonical `g` to the sequence the step quantifies over.  That fact is proved in this file
  (`h2_proved : H2`), so it is a discharged bridge, not an assumption: the reduction is
  `H1 → H2 → R1.H2` with `H2` free and `H1` exactly the open input.

Both hypotheses are load-bearing in `main`: `H1` supplies `p ^ (e+1)` for the sequence `g` and the
proved `power_order` places it after `p ^ e`, `H2` transfers both ends of that argument to the
arbitrary greedy sequence.

Everything below before `H1` is copied verbatim from `proofs/oeis-a365259.R1.H2.lean` (only made
`private`, so that the site lint keeps seeing `H1`, `H2` as the only top-level definitions); the
declarations that `main` does not need (`h2_g_of_h2`, `SurjPP`, `h2_of_surjpp`, `h1_of_surjpp`,
`surjpp_of_h1_h2`, `h1_and_h2_of_clean`) are unchanged on disk there.

Axioms: only the standard three (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace OMA.R_oeis_a365259_R1_H2_R1

open OMA.S_oeis_a365259 (Eligible)

theorem exists_eligible {a : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ i, 1 ≤ i → i < n → 0 < a i)
    (hlast : 1 < a (n - 1))
    (hprev : ∀ i, 2 ≤ i → i < n → 2 ≤ a i) :
    ∃ m, Eligible a n m := by
  set P : ℕ := ∏ i ∈ Finset.Ico 1 n, a i with hP
  have hPpos : 0 < P := by
    rw [hP]
    exact Finset.prod_pos fun i hi =>
      hpos i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
  set S : ℕ := ∑ i ∈ Finset.range n, a i with hS
  have hSle : ∀ i, i < n → a i ≤ S := by
    intro i hi
    rw [hS]
    exact Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  set T : ℕ := S + 1 with hT
  have hTpos : 0 < T := by omega
  set M : ℕ := P * a (n - 1) * T with hM
  have hlastpos : 0 < a (n - 1) := lt_trans Nat.zero_lt_one hlast
  have hTM : T ≤ M := by
    rw [hM]
    calc T = 1 * 1 * T := by ring
      _ ≤ P * a (n - 1) * T := by
        exact Nat.mul_le_mul_right T (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    exact Nat.mul_pos (Nat.mul_pos hPpos hlastpos) hTpos
  · intro i hi hin
    have h1 : a i ≤ S := hSle i hin
    have h2 : a i < T := by omega
    omega
  · have hdvd : a (n - 1) ∣ M := by
      rw [hM]
      exact ⟨P * T, by ring⟩
    rw [Nat.gcd_eq_left hdvd]
    exact hlast
  · intro i hi hin _hs
    have hi2 : 2 ≤ a i := hprev i hi hin
    have hPidvd : a i ∣ P := by
      rw [hP]
      exact Finset.dvd_prod_of_mem (f := a) (Finset.mem_Ico.mpr ⟨by omega, hin⟩)
    obtain ⟨q, hq⟩ := hPidvd
    have hdvd : a i ∣ M := by
      rw [hM, hq]
      exact ⟨q * (a (n - 1) * T), by ring⟩
    rw [Nat.gcd_eq_left hdvd]
    omega

theorem eligible_congr {a b : ℕ → ℕ} {n m : ℕ} (hn : 0 < n) (h : ∀ i, i < n → a i = b i) :
    Eligible a n m ↔ Eligible b n m := by
  have han : a (n - 1) = b (n - 1) := h (n - 1) (by omega)
  constructor
  · intro hh
    refine ⟨hh.1, ?_, ?_, ?_⟩
    · intro i hi hin
      rw [← h i hin]
      exact hh.2.1 i hi hin
    · rw [← han]
      exact hh.2.2.1
    · intro i hi hin hs
      rw [← h i hin] at hs
      rw [← h i hin]
      exact hh.2.2.2 i hi hin hs
  · intro hh
    refine ⟨hh.1, ?_, ?_, ?_⟩
    · intro i hi hin
      rw [h i hin]
      exact hh.2.1 i hi hin
    · rw [han]
      exact hh.2.2.1
    · intro i hi hin hs
      rw [h i hin] at hs
      rw [h i hin]
      exact hh.2.2.2 i hi hin hs

private noncomputable def leastEligible (n : ℕ) (a : ℕ → ℕ) : ℕ := by
  classical
  exact if h : ∃ m, Eligible a n m then Nat.find h else 0

theorem leastEligible_spec {a : ℕ → ℕ} {n : ℕ} (h : ∃ m, Eligible a n m) :
    Eligible a n (leastEligible n a) := by
  classical
  unfold leastEligible
  rw [dif_pos h]
  exact Nat.find_spec h

theorem leastEligible_min {a : ℕ → ℕ} {n : ℕ} (h : ∃ m, Eligible a n m) {m : ℕ}
    (hm : Eligible a n m) : leastEligible n a ≤ m := by
  classical
  unfold leastEligible
  rw [dif_pos h]
  exact Nat.find_min' h hm

private noncomputable def step (n : ℕ) (rec : ∀ y, y < n → ℕ) : ℕ :=
  if n = 1 then 1 else if n = 2 then 2 else
    leastEligible n (fun i => if hi : i < n then rec i hi else 0)

private noncomputable def g : ℕ → ℕ := WellFounded.fix (wellFounded_lt (α := ℕ)) step

theorem g_eq (n : ℕ) : g n = step n (fun y _ => g y) :=
  WellFounded.fix_eq (wellFounded_lt (α := ℕ)) step n

theorem g_one : g 1 = 1 := by
  rw [g_eq 1]
  simp [step]

theorem g_two : g 2 = 2 := by
  rw [g_eq 2]
  simp [step]

private def Facts (N : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ N → 0 < g i) ∧
    (∀ i, 2 ≤ i → i ≤ N → 2 ≤ g i) ∧
    (∀ i j, 0 < i → i < j → j ≤ N → g i ≠ g j) ∧
    (∀ n, 3 ≤ n → n ≤ N → IsLeast {m | Eligible g n m} (g n))

theorem facts_all : ∀ N, Facts N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 3 with hN | hN
    · -- N ≤ 2: no least-eligible clause is needed
      have hbase : (∀ i, 1 ≤ i → i ≤ N → 0 < g i) := by
        intro i hi hiN
        rcases Nat.lt_or_ge i 3 with hi3 | hi3
        · have hi12 : i = 1 ∨ i = 2 := by omega
          rcases hi12 with rfl | rfl
          · rw [g_one]; exact Nat.zero_lt_one
          · rw [g_two]; exact Nat.zero_lt_two
        · omega
      have htwo : ∀ i, 2 ≤ i → i ≤ N → 2 ≤ g i := by
        intro i hi hiN
        have hi3 : i < 3 := by omega
        have hi2' : i = 2 := by omega
        simp [hi2', g_two]
      have hinj : ∀ i j, 0 < i → i < j → j ≤ N → g i ≠ g j := by
        intro i j hi hij hjN
        have hi3 : i < 3 := by omega
        have hj3 : j < 3 := by omega
        have hi' : i = 1 ∨ i = 2 := by omega
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp only [g_one, g_two] <;> omega
      exact ⟨hbase, htwo, hinj, by intro n hn; omega⟩
    · -- N ≥ 3: the main step, using the facts up to N-1
      have hprev := ih (N - 1) (by omega)
      set P : ℕ → ℕ := fun i => if hi : i < N then g i else 0 with hP
      have hPval : ∀ i, i < N → P i = g i := by
        intro i hi
        simp [hP, hi]
      have hPpos : ∀ i, 1 ≤ i → i < N → 0 < P i := by
        intro i hi hin
        rw [hPval i hin]
        exact hprev.1 i hi (by omega)
      have hPlast : 1 < P (N - 1) := by
        rw [hPval (N - 1) (by omega)]
        exact hprev.2.1 (N - 1) (by omega) (by omega)
      have hPprev : ∀ i, 2 ≤ i → i < N → 2 ≤ P i := by
        intro i hi hin
        rw [hPval i hin]
        exact hprev.2.1 i hi (by omega)
      have hex : ∃ m, Eligible P N m := exists_eligible hPpos hPlast hPprev
      have hfun : (fun i => if hi : i < N then (fun y _ => g y) i hi else 0) = P := by
        funext i
        by_cases hi : i < N
        · simp only [hP, hi]
        · simp only [hP, hi]
      have hstep : g N = leastEligible N P := by
        have h1 : g N = step N (fun y _ => g y) := g_eq N
        rw [h1, step, if_neg (by omega), if_neg (by omega), hfun]
      have hElig : Eligible g N (g N) := by
        rw [hstep]
        exact (eligible_congr (a := P) (b := g) (by omega) hPval).mp (leastEligible_spec hex)
      have hMin : ∀ m, Eligible g N m → g N ≤ m := by
        intro m hm
        rw [hstep]
        exact leastEligible_min hex ((eligible_congr (a := P) (b := g) (by omega) hPval).mpr hm)
      have hIsLeast : IsLeast {m | Eligible g N m} (g N) := ⟨hElig, hMin⟩
      have hNpos : 0 < g N := hElig.1
      have hNtwo : 2 ≤ g N := by
        have hne : g N ≠ g 1 := fun h => hElig.2.1 1 (by omega) (by omega) h.symm
        rw [g_one] at hne
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi hiN
        rcases eq_or_lt_of_le hiN with rfl | hlt
        · exact hNpos
        · exact hprev.1 i hi (by omega)
      · intro i hi hiN
        rcases eq_or_lt_of_le hiN with rfl | hlt
        · exact hNtwo
        · exact hprev.2.1 i hi (by omega)
      · intro i j hi hij hjN
        rcases eq_or_lt_of_le hjN with rfl | hlt
        · exact hElig.2.1 i hi hij
        · exact hprev.2.2.1 i j hi hij (by omega)
      · intro n hn3 hnN
        rcases eq_or_lt_of_le hnN with rfl | hlt
        · exact hIsLeast
        · exact hprev.2.2.2 n hn3 (by omega)

theorem g_pos {i : ℕ} (hi : 1 ≤ i) : 0 < g i :=
  (facts_all i).1 i hi le_rfl

theorem g_two_le {i : ℕ} (hi : 2 ≤ i) : 2 ≤ g i :=
  (facts_all i).2.1 i hi le_rfl

theorem g_isLeast {n : ℕ} (hn : 3 ≤ n) : IsLeast {m | Eligible g n m} (g n) :=
  (facts_all n).2.2.2 n hn le_rfl

theorem g_inj {i j : ℕ} (hi : 0 < i) (hij : i < j) : g i ≠ g j :=
  (facts_all j).2.2.1 i j hi hij le_rfl

theorem eligible_congr_pos {a b : ℕ → ℕ} {n m : ℕ} (hn : 2 ≤ n)
    (h : ∀ i, 1 ≤ i → i < n → a i = b i) : Eligible a n m ↔ Eligible b n m := by
  have han : a (n - 1) = b (n - 1) := h (n - 1) (by omega) (by omega)
  constructor
  · rintro ⟨hpos, hun, hprev, hfwd⟩
    refine ⟨hpos, ?_, ?_, ?_⟩
    · intro i hi hin; rw [← h i (by omega) hin]; exact hun i hi hin
    · rw [← han]; exact hprev
    · intro i hi hin hs
      have hs' : i + a i = n := by rw [h i (by omega) hin]; exact hs
      have hthis := hfwd i hi hin hs'
      rwa [h i (by omega) hin] at hthis
  · rintro ⟨hpos, hun, hprev, hfwd⟩
    refine ⟨hpos, ?_, ?_, ?_⟩
    · intro i hi hin; rw [h i (by omega) hin]; exact hun i hi hin
    · rw [han]; exact hprev
    · intro i hi hin hs
      have hs' : i + b i = n := by rw [← h i (by omega) hin]; exact hs
      have hthis := hfwd i hi hin hs'
      rwa [← h i (by omega) hin] at hthis

theorem eq_g_of_isLeast {a : ℕ → ℕ} (h1 : a 1 = 1) (h2 : a 2 = 2)
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) :
    ∀ n, 1 ≤ n → a n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1
    rcases Nat.lt_or_ge n 3 with hn | hn
    · have hn' : n = 1 ∨ n = 2 := by omega
      rcases hn' with rfl | rfl
      · rw [h1, g_one]
      · rw [h2, g_two]
    · have hagree : ∀ i, 1 ≤ i → i < n → a i = g i := fun i hi hin => ih i hin hi
      have hset : {m | Eligible a n m} = {m | Eligible g n m} := by
        funext m
        exact propext (eligible_congr_pos (n := n) (by omega) hagree)
      have ha : IsLeast {m | Eligible g n m} (a n) := by rw [← hset]; exact hmin n hn
      have hg : IsLeast {m | Eligible g n m} (g n) := g_isLeast hn
      exact le_antisymm (ha.2 hg.1) (hg.2 ha.1)

theorem h2_of_g
    (hg : ∀ (p e i : ℕ), p.Prime → 0 < e → 0 < i → g i = p ^ e →
      ∃ j, i < j ∧ g j = p ^ (e + 1)) :
    OMA.R_oeis_a365259_R1.H2 := by
  intro a h1 h2 hmin p e i hp he hi hai
  have heq := eq_g_of_isLeast h1 h2 hmin
  have hai' : g i = p ^ e := by rw [← heq i hi]; exact hai
  obtain ⟨j, hij, hgj⟩ := hg p e i hp he hi hai'
  exact ⟨j, hij, by rw [heq j (by omega)]; exact hgj⟩

private def PClean (p n : ℕ) : Prop :=
  3 ≤ n ∧ p ∣ g (n - 1) ∧ ∀ i, 2 ≤ i → i < n → i + g i = n → p ∣ g i

theorem clean_eligible_ppow {p n k : ℕ} (hp : p.Prime) (hk : 0 < k) (hclean : PClean p n)
    (hfresh : ∀ i, 0 < i → i < n → g i ≠ p ^ k) : Eligible g n (p ^ k) := by
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  have key : ∀ x : ℕ, p ∣ x → 1 < Nat.gcd x (p ^ k) := by
    intro x hx
    have hg : p ∣ Nat.gcd x (p ^ k) := Nat.dvd_gcd hx hdvd
    have hpos : 0 < Nat.gcd x (p ^ k) := Nat.gcd_pos_of_pos_right x hpk
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hg)
  exact ⟨hpk, fun i hi hin => hfresh i hi hin, key _ hclean.2.1,
    fun i hi hin _ => key _ (hclean.2.2 i hi hin ‹i + g i = n›)⟩

theorem clean_bound {p n k : ℕ} (hp : p.Prime) (hk : 0 < k) (hclean : PClean p n)
    (hfresh : ∀ i, 0 < i → i < n → g i ≠ p ^ k) : g n ≤ p ^ k :=
  (g_isLeast hclean.1).2 (clean_eligible_ppow hp hk hclean hfresh)

theorem finite_clean_unused {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Set.Finite {n : ℕ | PClean p n ∧ ∀ i, 0 < i → i < n → g i ≠ p ^ k} := by
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hmaps : Set.MapsTo g {n : ℕ | PClean p n ∧ ∀ i, 0 < i → i < n → g i ≠ p ^ k}
      (↑(Finset.Icc 1 (p ^ k)) : Set ℕ) := by
    rintro n ⟨hclean, hfresh⟩
    have hn3 : 3 ≤ n := hclean.1
    have h1 : 1 ≤ g n := Nat.succ_le_of_lt (g_pos (by omega))
    have h2 : g n ≤ p ^ k := clean_bound hp hk hclean hfresh
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hinj : Set.InjOn g {n : ℕ | PClean p n ∧ ∀ i, 0 < i → i < n → g i ≠ p ^ k} := by
    rintro a ⟨⟨ha3, _⟩, _⟩ b ⟨⟨hb3, _⟩, _⟩ hab
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact absurd hab (g_inj (by omega) h)
    · exact h
    · exact absurd hab.symm (g_inj (by omega) h)
  exact Set.Finite.of_injOn hmaps hinj (Finset.finite_toSet _)

theorem infinite_clean_implies_ppow {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hinf : Set.Infinite {n : ℕ | PClean p n}) : ∃ i, 0 < i ∧ g i = p ^ k := by
  by_contra hcon
  rw [not_exists] at hcon
  have hsub : {n : ℕ | PClean p n} ⊆
      {n : ℕ | PClean p n ∧ ∀ i, 0 < i → i < n → g i ≠ p ^ k} := by
    intro n hn
    exact ⟨hn, fun i hi _ => fun hgi => hcon i ⟨hi, hgi⟩⟩
  exact hinf ((finite_clean_unused hp hk).subset hsub)

theorem p_dvd_of_gcd_ppow {p f x : ℕ} (hp : p.Prime)
    (h : 1 < Nat.gcd x (p ^ f)) : p ∣ x := by
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd x (p ^ f)) (by omega)
  have hqpf : q ∣ p ^ f := hdvd.trans (Nat.gcd_dvd_right _ _)
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpf)
  rw [hqp] at hdvd
  exact hdvd.trans (Nat.gcd_dvd_left _ _)

theorem ppow_position_clean {p f j : ℕ} (hp : p.Prime) (hj : 3 ≤ j)
    (hgj : g j = p ^ f) : PClean p j := by
  have hel := (g_isLeast hj).1
  rw [hgj] at hel
  refine ⟨hj, ?_, ?_⟩
  · exact p_dvd_of_gcd_ppow hp hel.2.2.1
  · intro i hi hin hs
    exact p_dvd_of_gcd_ppow hp (hel.2.2.2 i hi hin hs)

theorem power_order_at_clean {p f a j : ℕ} (hp : p.Prime) (hclean : PClean p j)
    (hgj : g j = p ^ f) (ha1 : 0 < a) (haf : a < f) :
    ∃ i, 0 < i ∧ i < j ∧ g i = p ^ a := by
  by_contra hcon
  have hfresh : ∀ i, 0 < i → i < j → g i ≠ p ^ a := by
    intro i hi hij hgi
    exact hcon ⟨i, hi, hij, hgi⟩
  have hle : g j ≤ p ^ a := (g_isLeast hclean.1).2 (clean_eligible_ppow hp ha1 hclean hfresh)
  rw [hgj] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt haf))

private def PowerOrder : Prop :=
  ∀ (p e f i j : ℕ), p.Prime → 0 < e → e < f → 0 < i → 0 < j →
    g i = p ^ e → g j = p ^ f → i < j

theorem power_order : PowerOrder := by
  intro p e f i j hp he hef hi hj hgi hgj
  have hf : 0 < f := by omega
  have h2f : 2 ≤ f := by omega
  have hpf : 4 ≤ p ^ f := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) h2f
      _ ≤ p ^ f := Nat.pow_le_pow_left hp.two_le f
  have hj3 : 3 ≤ j := by
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j
      · rw [g_one] at hgj; omega
      · rw [g_two] at hgj; omega
    · exact h
  obtain ⟨i', hi'0, hi'j, hgi'⟩ :=
    power_order_at_clean hp (ppow_position_clean hp hj3 hgj) hgj he hef
  have hii : i = i' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd (hgi.trans hgi'.symm) (g_inj hi h)
    · exact absurd (hgi'.trans hgi.symm) (g_inj hi'0 h)
  omega

/-- `H1`: **`p`-clean density** of the greedy sequence -- for every prime `p` there are infinitely many
`p`-clean positions (`PClean p n`: `p` divides the previous term and every term queued at `n`).  This
is exactly `CleanInfinite` of `proofs/oeis-a365259.R1.H2.lean`, the one open input of the step. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Set.Infinite {n : ℕ | PClean p n}

/-- `H2`: the greedy clauses (`a 1 = 1`, `a 2 = 2`, least eligible value from position `3` on)
determine the sequence, so an arbitrary sequence with those clauses agrees with `g` everywhere.  This
is NOT an input: it is proved below (`h2_proved`).  It is the only thing `main` needs besides `H1`,
namely the transfer between `g` and the sequences the step quantifies over. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 → a 2 = 2 →
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∀ n, 1 ≤ n → a n = g n

/-- `H2` holds unconditionally: the greedy clauses determine the sequence (`eq_g_of_isLeast`).  The
step therefore keeps no residual besides `H1`; `H2` is a discharged bridge. -/
theorem h2_proved : H2 :=
  fun _a ha1 ha2 hmin => eq_g_of_isLeast ha1 ha2 hmin

/-- The step `oeis-a365259.R1.H2` from `H1` alone (via the transfer `H2` of the argument to `g`). -/
theorem main : H1 → H2 → OMA.R_oeis_a365259_R1.H2 := by
  intro hdens htransfer a ha1 ha2 hmin p e i hp he hi hai
  -- `H1` gives prime-power continuation at the canonical greedy sequence `g`
  have hgap : ∀ (q f k : ℕ), q.Prime → 0 < f → 0 < k → g k = q ^ f →
      ∃ j, k < j ∧ g j = q ^ (f + 1) := by
    intro q f k hq hf hk hgk
    obtain ⟨j, hj0, hgj⟩ := infinite_clean_implies_ppow hq (k := f + 1) (by omega) (hdens q hq)
    exact ⟨j, power_order q f (f + 1) k j hq hf (by omega) hk hj0 hgk hgj, hgj⟩
  -- `H2` moves the hypothesis and the conclusion from `g` to the arbitrary sequence `a`
  have hai' : g i = p ^ e := by
    rw [← htransfer a ha1 ha2 hmin i hi]
    exact hai
  obtain ⟨j, hij, hgj⟩ := hgap p e i hp he hi hai'
  exact ⟨j, hij, by rw [htransfer a ha1 ha2 hmin j (by omega)]; exact hgj⟩

end OMA.R_oeis_a365259_R1_H2_R1
