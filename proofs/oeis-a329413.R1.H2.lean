import OMAReductions.R_oeis_a329413_R1

open OMA.S_oeis_a329413 (primeSums IsValid)

-- Step oeis-a329413.R1.H2: hypothesis H2 of reduction oeis-a329413.R1
-- Credit: @phigrosgame

/-- Use a prime in a suitable arithmetic progression to create one prime sum
and force all the other sums in a finite set to be composite. -/
lemma exists_exactly_one_prime_sum
    (A : Finset ℕ) (a B : ℕ)
    (haB : a ≤ B)
    (hAB : ∀ v ∈ A, v ≤ B)
    (hAne : ∀ v ∈ A, v ≠ a) :
    ∃ x > B, Nat.Prime (x + a) ∧ ∀ v ∈ A, ¬ Nat.Prime (x + v) := by
  classical
  obtain ⟨P, hPbound, hPprime⟩ := Nat.exists_infinite_primes (B + 2)
  have hPB : B + 1 < P := by omega
  have hPa : a < P := by omega
  have hPgtB : B < P := by omega
  let M : ℕ := ∏ v ∈ A, (P - a + v)
  have hMpos : 0 < M := by
    dsimp [M]
    apply Finset.prod_pos
    intro v hv
    have := hAB v hv
    omega
  have hMcop : P.Coprime M := by
    dsimp [M]
    apply Nat.Coprime.prod_right
    intro v hv
    apply (Nat.Prime.coprime_iff_not_dvd hPprime).2
    intro hPdiv
    by_cases hav : a ≤ v
    · have hne : v ≠ a := hAne v hv
      have hsubpos : 0 < v - a := by omega
      have hsub_le : v - a ≤ v := Nat.sub_le _ _
      have hsublt : v - a < P := by have := hAB v hv; omega
      have heq : P - a + v = (v - a) + P := by omega
      have hsumdiv : P ∣ (v - a) + P := by simpa [heq] using hPdiv
      have hdiffdiv : P ∣ v - a :=
        (Nat.dvd_add_iff_left (dvd_refl P)).2 hsumdiv
      have hle := Nat.le_of_dvd hsubpos hdiffdiv
      omega
    · have hfactorpos : 0 < P - a + v := by omega
      have hlt : P - a + v < P := by omega
      have hle := Nat.le_of_dvd hfactorpos hPdiv
      omega
  obtain ⟨Q, hQgt, hQprime, hQmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (n := max P (B + a))
      (q := M) (a := P) (Nat.ne_of_gt hMpos) hMcop
  have hPQ : P < Q := by omega
  have hP_le_Q : P ≤ Q := le_of_lt hPQ
  have hBplus : B + a < Q := by omega
  let x : ℕ := Q - a
  have hx : B < x := by
    dsimp [x]
    omega
  refine ⟨x, hx, ?_, ?_⟩
  · dsimp [x]
    rw [Nat.sub_add_cancel (by omega : a ≤ Q)]
    exact hQprime
  · intro v hv
    let d : ℕ := P - a + v
    have hdpos : 0 < d := by
      dsimp [d]
      have := hAB v hv
      omega
    have hdgt1 : 1 < d := by
      dsimp [d]
      have := hAB v hv
      omega
    have hdM : d ∣ M := by
      dsimp [d, M]
      exact Finset.dvd_prod_of_mem (f := fun w : ℕ => P - a + w) hv
    have hPQdvd : M ∣ Q - P := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub hP_le_Q]
      exact Nat.ModEq.dvd hQmod.symm
    have hdDiff : d ∣ Q - P := dvd_trans hdM hPQdvd
    have hdBase : d ∣ P - a + v := by
      exact dvd_refl _
    have heq : (Q - P) + (P - a + v) = (Q - a) + v := by omega
    have hdtarget : d ∣ x + v := by
      dsimp [x]
      rw [← heq]
      exact Nat.dvd_add hdDiff hdBase
    have hdlt : d < x + v := by
      dsimp [d, x]
      omega
    intro hprime
    have hcases := hprime.eq_one_or_self_of_dvd d hdtarget
    rcases hcases with h | h <;> omega

set_option maxHeartbeats 0 in
/-- Expand the ten unordered pairs in a five-term window. -/
lemma primeSums_explicit (s : ℕ → ℕ) (i : ℕ) :
    primeSums s i =
      (if (s i + s (i+1)).Prime then 1 else 0) +
      (if (s i + s (i+2)).Prime then 1 else 0) +
      (if (s i + s (i+3)).Prime then 1 else 0) +
      (if (s i + s (i+4)).Prime then 1 else 0) +
      (if (s (i+1) + s (i+2)).Prime then 1 else 0) +
      (if (s (i+1) + s (i+3)).Prime then 1 else 0) +
      (if (s (i+1) + s (i+4)).Prime then 1 else 0) +
      (if (s (i+2) + s (i+3)).Prime then 1 else 0) +
      (if (s (i+2) + s (i+4)).Prime then 1 else 0) +
      (if (s (i+3) + s (i+4)).Prime then 1 else 0) := by
  unfold primeSums
  simp [Finset.card_filter, Finset.sum_product, Finset.sum_range_succ, -Finset.sum_boole]
  ac_rfl

def primeSumIndicator (a b : ℕ) : ℕ := if (a + b).Prime then 1 else 0

def primeEdge3 (a b c : ℕ) : ℕ :=
  primeSumIndicator a b + primeSumIndicator a c + primeSumIndicator b c

def primeEdge4 (a b c d : ℕ) : ℕ :=
  primeSumIndicator a b + primeSumIndicator a c + primeSumIndicator a d +
    primeSumIndicator b c + primeSumIndicator b d + primeSumIndicator c d

def primeStar4 (a b c d e : ℕ) : ℕ :=
  primeSumIndicator a b + primeSumIndicator a c + primeSumIndicator a d + primeSumIndicator a e

def primeLinks3 (x a b c : ℕ) : ℕ :=
  primeSumIndicator x a + primeSumIndicator x b + primeSumIndicator x c

def primeLinks4 (x a b c d : ℕ) : ℕ :=
  primeSumIndicator x a + primeSumIndicator x b + primeSumIndicator x c + primeSumIndicator x d

lemma primeSums_split (s : ℕ → ℕ) (i : ℕ) :
    primeSums s i =
      primeStar4 (s i) (s (i+1)) (s (i+2)) (s (i+3)) (s (i+4)) +
        primeEdge4 (s (i+1)) (s (i+2)) (s (i+3)) (s (i+4)) := by
  rw [primeSums_explicit]
  dsimp [primeStar4, primeEdge4, primeSumIndicator]
  ac_rfl

lemma primeSums_shifted_split (s : ℕ → ℕ) (i : ℕ) :
    primeSums s (i+1) =
      primeEdge4 (s (i+1)) (s (i+2)) (s (i+3)) (s (i+4)) +
        primeLinks4 (s (i+5)) (s (i+1)) (s (i+2)) (s (i+3)) (s (i+4)) := by
  rw [primeSums_explicit]
  dsimp [primeEdge4, primeLinks4, primeSumIndicator]
  ac_rfl

lemma primeEdge4_shifted_split (b c d x : ℕ) :
    primeEdge4 b c d x = primeEdge3 b c d + primeLinks3 x b c d := by
  dsimp [primeEdge4, primeEdge3, primeLinks3, primeSumIndicator]
  ac_rfl

lemma primeEdge3_pos_iff (a b c : ℕ) :
    0 < primeEdge3 a b c ↔ (a + b).Prime ∨ (a + c).Prime ∨ (b + c).Prime := by
  classical
  by_cases hab : (a + b).Prime <;> by_cases hac : (a + c).Prime <;>
    by_cases hbc : (b + c).Prime <;>
    simp [primeEdge3, primeSumIndicator, hab, hac, hbc]

lemma primeEdge4_pos_of_edge (a b c d : ℕ)
    (h : (a+b).Prime ∨ (a+c).Prime ∨ (a+d).Prime ∨
      (b+c).Prime ∨ (b+d).Prime ∨ (c+d).Prime) :
    0 < primeEdge4 a b c d := by
  rcases h with h | h | h | h | h | h
  all_goals simp [primeEdge4, primeSumIndicator, *]

lemma primeEdge4_pos_of_witness {s : ℕ → ℕ} {i : ℕ}
    (h : ∃ j k, i ≤ j ∧ j < k ∧ k ≤ i + 3 ∧ (s j + s k).Prime) :
    0 < primeEdge4 (s i) (s (i+1)) (s (i+2)) (s (i+3)) := by
  rcases h with ⟨j, k, hij, hjk, hki, hprime⟩
  have hj_cases : j = i ∨ j = i + 1 ∨ j = i + 2 := by omega
  have hk_cases : k = i + 1 ∨ k = i + 2 ∨ k = i + 3 := by omega
  rcases hj_cases with hj | hj | hj
  · subst j
    rcases hk_cases with hk | hk | hk
    · subst k
      exact primeEdge4_pos_of_edge _ _ _ _ (Or.inl hprime)
    · subst k
      exact primeEdge4_pos_of_edge _ _ _ _ (Or.inr (Or.inl hprime))
    · subst k
      exact primeEdge4_pos_of_edge _ _ _ _ (Or.inr (Or.inr (Or.inl hprime)))
  · subst j
    rcases hk_cases with hk | hk | hk
    · subst k
      omega
    · subst k
      exact primeEdge4_pos_of_edge _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl hprime))))
    · subst k
      exact primeEdge4_pos_of_edge _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hprime)))))
  · subst j
    rcases hk_cases with hk | hk | hk
    · subst k
      omega
    · subst k
      omega
    · subst k
      exact primeEdge4_pos_of_edge _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hprime)))))

lemma primeSums_update_first_new_window (s : ℕ → ℕ) (n x : ℕ) (hn : 4 ≤ n) :
    primeSums (Function.update s (n+1) x) (n-3) =
      primeEdge4 (s (n-3)) (s (n-2)) (s (n-1)) (s n) +
        primeLinks4 x (s (n-3)) (s (n-2)) (s (n-1)) (s n) := by
  have h := primeSums_shifted_split (s := Function.update s (n+1) x) (i := n-4)
  have h1 : n - 4 + 1 = n - 3 := by omega
  have h2 : n - 4 + 2 = n - 2 := by omega
  have h3 : n - 4 + 3 = n - 1 := by omega
  have h4 : n - 4 + 4 = n := by omega
  have h5 : n - 4 + 5 = n + 1 := by omega
  have hn1 : n - 3 ≠ n + 1 := by omega
  have hn2 : n - 2 ≠ n + 1 := by omega
  have hn3 : n - 1 ≠ n + 1 := by omega
  have hn4 : n ≠ n + 1 := by omega
  simpa [h1, h2, h3, h4, h5, Function.update_self, Function.update_of_ne,
    hn1, hn2, hn3, hn4] using h

inductive AppendBlock where
  | one (x : ℕ)
  | two (x z : ℕ)

def GoodAppendBlock (a b c d bound : ℕ) : AppendBlock → Prop
  | AppendBlock.one x =>
      bound < x ∧
      primeEdge4 a b c d + primeLinks4 x a b c d = 2 ∧
      0 < primeEdge4 b c d x
  | AppendBlock.two x z =>
      bound < z ∧ z < x ∧
      primeEdge4 a b c d + primeLinks4 x a b c d = 2 ∧
      primeEdge4 b c d x = 0 ∧
      primeEdge4 b c d x + primeLinks4 z b c d x = 2 ∧
      0 < primeEdge4 c d x z

lemma exists_good_append_block (a b c d bound : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≤ bound) (hbb : b ≤ bound) (hcb : c ≤ bound) (hdb : d ≤ bound)
    (habne : a ≠ b) (hbcne : b ≠ c) (hbdne : b ≠ d)
    (hrpos : 0 < primeEdge4 a b c d) (hrle : primeEdge4 a b c d ≤ 2) :
    ∃ block, GoodAppendBlock a b c d bound block := by
  classical
  by_cases hr1 : primeEdge4 a b c d = 1
  · let A : Finset ℕ := {a, c, d}
    have hAB : ∀ v ∈ A, v ≤ bound := by
      intro v hv
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hab
      · exact hcb
      · exact hdb
    have hAne : ∀ v ∈ A, v ≠ b := by
      intro v hv
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact habne
      · exact hbcne.symm
      · exact hbdne.symm
    obtain ⟨x, hx, hxb, hnot⟩ := exists_exactly_one_prime_sum A b bound hbb hAB hAne
    have hxa : ¬ (x + a).Prime := hnot a (by simp [A])
    have hxc : ¬ (x + c).Prime := hnot c (by simp [A])
    have hxd : ¬ (x + d).Prime := hnot d (by simp [A])
    have hlinks : primeLinks4 x a b c d = 1 := by
      simp [primeLinks4, primeSumIndicator, hxb, hxa, hxc, hxd]
    have hlinks3 : 0 < primeLinks3 x b c d := by
      have hxbI : primeSumIndicator x b = 1 := by simp [primeSumIndicator, hxb]
      unfold primeLinks3
      rw [hxbI]
      omega
    have hedge : 0 < primeEdge4 b c d x := by
      rw [primeEdge4_shifted_split]
      omega
    refine ⟨AppendBlock.one x, ?_⟩
    refine ⟨hx, ?_, hedge⟩
    rw [hr1, hlinks]
  · have hr2 : primeEdge4 a b c d = 2 := by omega
    by_cases h3zero : primeEdge3 b c d = 0
    · let A₁ : Finset ℕ := {c, d}
      have hA₁B : ∀ v ∈ A₁, v ≤ bound := by
        intro v hv
        simp only [A₁, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hcb
        · exact hdb
      have hA₁ne : ∀ v ∈ A₁, v ≠ b := by
        intro v hv
        simp only [A₁, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hbcne.symm
        · exact hbdne.symm
      obtain ⟨z, hz, hzb, hnotz⟩ := exists_exactly_one_prime_sum A₁ b bound hbb hA₁B hA₁ne
      let A₂ : Finset ℕ := {a, b, c, d}
      have hA₂B : ∀ v ∈ A₂, v ≤ max bound z := by
        intro v hv
        simp only [A₂, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact le_trans hab (Nat.le_max_left _ _)
        · exact le_trans hbb (Nat.le_max_left _ _)
        · exact le_trans hcb (Nat.le_max_left _ _)
        · exact le_trans hdb (Nat.le_max_left _ _)
      have hA₂ne : ∀ v ∈ A₂, v ≠ z := by
        intro v hv
        have hvB : v ≤ bound := by
          simp only [A₂, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact hab
          · exact hbb
          · exact hcb
          · exact hdb
        omega
      obtain ⟨x, hx, hxz, hnotx⟩ :=
        exists_exactly_one_prime_sum A₂ z (max bound z) (le_max_right _ _) hA₂B hA₂ne
      have hlinksx : primeLinks4 x a b c d = 0 := by
        simp [primeLinks4, primeSumIndicator, hnotx a (by simp [A₂]),
          hnotx b (by simp [A₂]), hnotx c (by simp [A₂]), hnotx d (by simp [A₂])]
      have hlinksx3 : primeLinks3 x b c d = 0 := by
        simp [primeLinks3, primeSumIndicator, hnotx b (by simp [A₂]),
          hnotx c (by simp [A₂]), hnotx d (by simp [A₂])]
      have hedgeNew : primeEdge4 b c d x = 0 := by
        rw [primeEdge4_shifted_split]
        rw [h3zero, hlinksx3]
      have hzc : ¬ (z + c).Prime := hnotz c (by simp [A₁])
      have hzd : ¬ (z + d).Prime := hnotz d (by simp [A₁])
      have hxz' : (z + x).Prime := by simpa [Nat.add_comm] using hxz
      have hlinksz : primeLinks4 z b c d x = 2 := by
        simp [primeLinks4, primeSumIndicator, hzb, hzc, hzd, hxz']
      have hedgeFinal : 0 < primeEdge4 c d x z := by
        have hxzI : primeSumIndicator x z = 1 := by simp [primeSumIndicator, hxz]
        unfold primeEdge4
        rw [hxzI]
        omega
      refine ⟨AppendBlock.two x z, ?_⟩
      refine ⟨hz, ?_, ?_, hedgeNew, ?_, hedgeFinal⟩
      · have hzltx : z < x := by omega
        exact hzltx
      · rw [hr2, hlinksx]
      · rw [hedgeNew, hlinksz]
    · have h3pos : 0 < primeEdge3 b c d := by omega
      let A : Finset ℕ := {a, b, c, d}
      have hAB : ∀ v ∈ A, v ≤ bound := by
        intro v hv
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hab
        · exact hbb
        · exact hcb
        · exact hdb
      have hAne : ∀ v ∈ A, v ≠ 0 := by
        intro v hv
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
      obtain ⟨x, hx, _, hnot⟩ := exists_exactly_one_prime_sum A 0 bound (Nat.zero_le _) hAB hAne
      have hlinks : primeLinks4 x a b c d = 0 := by
        simp [primeLinks4, primeSumIndicator, hnot a (by simp [A]),
          hnot b (by simp [A]), hnot c (by simp [A]), hnot d (by simp [A])]
      have hlinks3 : primeLinks3 x b c d = 0 := by
        simp [primeLinks3, primeSumIndicator, hnot b (by simp [A]),
          hnot c (by simp [A]), hnot d (by simp [A])]
      have hedge : 0 < primeEdge4 b c d x := by
        rw [primeEdge4_shifted_split, hlinks3]
        exact h3pos
      refine ⟨AppendBlock.one x, ?_⟩
      refine ⟨hx, ?_, hedge⟩
      rw [hr2, hlinks]

lemma primeSums_update_two_new_windows (s : ℕ → ℕ) (n x z : ℕ) (hn : 4 ≤ n) :
    primeSums (Function.update (Function.update s (n+1) x) (n+2) z) (n-3) =
        primeEdge4 (s (n-3)) (s (n-2)) (s (n-1)) (s n) +
          primeLinks4 x (s (n-3)) (s (n-2)) (s (n-1)) (s n) ∧
    primeSums (Function.update (Function.update s (n+1) x) (n+2) z) (n-2) =
        primeEdge4 (s (n-2)) (s (n-1)) (s n) x +
          primeLinks4 z (s (n-2)) (s (n-1)) (s n) x := by
  have hfirst := primeSums_update_first_new_window s n x hn
  have hsame : ∀ j, n-3 ≤ j → j ≤ n-3+4 →
      Function.update s (n+1) x j =
        Function.update (Function.update s (n+1) x) (n+2) z j := by
    intro j hj₁ hj₂
    have hj₂' : j ≤ n+1 := by omega
    symm
    exact Function.update_of_ne (by omega) _ _
  have hfirst' := OMA.R_oeis_a329413_R1.primeSums_congr_window
    (s := Function.update s (n+1) x)
    (t := Function.update (Function.update s (n+1) x) (n+2) z)
    (i := n-3) hsame
  have hsecond := primeSums_update_first_new_window
    (s := Function.update s (n+1) x) (n := n+1) z (by omega)
  constructor
  · rw [← hfirst', hfirst]
  · simpa [show n+1-3 = n-2 by omega,
      show n+1-2 = n-1 by omega,
      show n+1-1 = n by omega,
      show n+1-0 = n+1 by omega,
      Function.update_self, Function.update_of_ne,
      show n-2 ≠ n+1 by omega, show n-1 ≠ n+1 by omega,
      show n ≠ n+1 by omega] using hsecond

lemma injOn_update_fresh {s : ℕ → ℕ} {n x : ℕ}
    (hinj : Set.InjOn s {i | i ≤ n})
    (hfresh : ∀ j ≤ n, s j ≠ x) :
    Set.InjOn (Function.update s (n+1) x) {i | i ≤ n+1} := by
  intro i hi j hj hij
  simp only [Set.mem_setOf_eq] at hi hj
  by_cases hiNew : i = n+1
  · subst i
    by_cases hjNew : j = n+1
    · exact hjNew.symm
    · have hjOld : j ≤ n := by omega
      have heq : x = s j := by
        simpa [Function.update_self, Function.update_of_ne hjNew] using hij
      exact (hfresh j hjOld heq.symm).elim
  · by_cases hjNew : j = n+1
    · subst j
      have hiOld : i ≤ n := by omega
      have heq : s i = x := by
        simpa [Function.update_self, Function.update_of_ne hiNew] using hij
      exact (hfresh i hiOld heq).elim
    · have hiOld : i ≤ n := by omega
      have hjOld : j ≤ n := by omega
      exact hinj hiOld hjOld (by
        simpa [Function.update_of_ne hiNew, Function.update_of_ne hjNew] using hij)

lemma positivity_update {s : ℕ → ℕ} {n x : ℕ}
    (hpos : ∀ i ≤ n, 0 < s i) (hx : 0 < x) :
    ∀ i ≤ n+1, 0 < Function.update s (n+1) x i := by
  intro i hi
  by_cases h : i = n+1
  · subst i
    simpa using hx
  · have hlt : i < n+1 := Nat.lt_of_le_of_ne hi h
    have hle : i ≤ n := by omega
    simpa [Function.update_of_ne h] using hpos i hle

lemma old_windows_update {s : ℕ → ℕ} {n x : ℕ}
    (hwin : ∀ i, i + 4 ≤ n → primeSums s i = 2) :
    ∀ i, i + 4 ≤ n → primeSums (Function.update s (n+1) x) i = 2 := by
  intro i hi
  rw [OMA.R_oeis_a329413_R1.primeSums_congr_window
    (s := Function.update s (n+1) x) (t := s) (i := i)]
  · exact hwin i hi
  · intro j hij hji
    rw [Function.update_of_ne (by omega : j ≠ n+1)]

lemma primeEdge4_le_of_window {s : ℕ → ℕ} {i : ℕ}
    (h : primeSums s i = 2) :
    primeEdge4 (s (i+1)) (s (i+2)) (s (i+3)) (s (i+4)) ≤ 2 := by
  rw [primeSums_split] at h
  omega

lemma old_windows_update_two {s : ℕ → ℕ} {n x z : ℕ}
    (hwin : ∀ i, i + 4 ≤ n → primeSums s i = 2) :
    ∀ i, i + 4 ≤ n →
      primeSums (Function.update (Function.update s (n+1) x) (n+2) z) i = 2 := by
  intro i hi
  rw [OMA.R_oeis_a329413_R1.primeSums_congr_window
    (s := Function.update (Function.update s (n+1) x) (n+2) z)
    (t := s) (i := i)]
  · exact hwin i hi
  · intro j hij hji
    have hjn : j ≤ n := by omega
    rw [Function.update_of_ne (by omega : j ≠ n+2),
      Function.update_of_ne (by omega : j ≠ n+1)]

lemma primeEdge4_le_last_window (s : ℕ → ℕ) (n : ℕ) (hn : 4 ≤ n)
    (h : primeSums s (n-4) = 2) :
    primeEdge4 (s (n-3)) (s (n-2)) (s (n-1)) (s n) ≤ 2 := by
  have hle := primeEdge4_le_of_window h
  simpa [show n-4+1 = n-3 by omega,
    show n-4+2 = n-2 by omega,
    show n-4+3 = n-1 by omega,
    show n-4+4 = n by omega] using hle

structure PrefixStage where
  s : ℕ → ℕ
  n : ℕ
  B : ℕ
  hn : 4 ≤ n
  bound : ∀ i ≤ n, s i ≤ B
  pos : ∀ i ≤ n, 0 < s i
  inj : Set.InjOn s {i | i ≤ n}
  windows : ∀ i, i + 4 ≤ n → primeSums s i = 2
  edge_pos : 0 < primeEdge4 (s (n-3)) (s (n-2)) (s (n-1)) (s n)
  edge_le : primeEdge4 (s (n-3)) (s (n-2)) (s (n-1)) (s n) ≤ 2

lemma PrefixStage.exists_good_block (S : PrefixStage) :
    ∃ block, GoodAppendBlock (S.s (S.n-3)) (S.s (S.n-2))
      (S.s (S.n-1)) (S.s S.n) S.B block := by
  exact exists_good_append_block
    (S.s (S.n-3)) (S.s (S.n-2)) (S.s (S.n-1)) (S.s S.n) S.B
    (S.pos _ (by omega)) (S.pos _ (by omega)) (S.pos _ (by omega)) (S.pos _ le_rfl)
    (S.bound _ (by omega)) (S.bound _ (by omega)) (S.bound _ (by omega)) (S.bound _ le_rfl)
    (by intro h; have hn := S.hn; have hh := S.inj (show S.n-3 ≤ S.n by omega) (show S.n-2 ≤ S.n by omega) h; omega)
    (by intro h; have hn := S.hn; have hh := S.inj (show S.n-2 ≤ S.n by omega) (show S.n-1 ≤ S.n by omega) h; omega)
    (by intro h; have hn := S.hn; have hh := S.inj (show S.n-2 ≤ S.n by omega) (show S.n ≤ S.n by omega) h; omega)
    S.edge_pos S.edge_le

lemma PrefixStage.extend_exists (S : PrefixStage) :
    ∃ T : PrefixStage, S.n < T.n ∧ ∀ i ≤ S.n, T.s i = S.s i := by
  classical
  obtain ⟨block, hblock⟩ := S.exists_good_block
  cases block with
  | one x =>
      rcases hblock with ⟨hxB, hsum, hedge⟩
      have hN := S.hn
      let s' := Function.update S.s (S.n+1) x
      have hxpos : 0 < x := by omega
      have hwindow : primeSums s' ((S.n+1)-4) = 2 := by
        have hidx : (S.n+1)-4 = S.n-3 := by omega
        rw [hidx]
        change primeSums (Function.update S.s (S.n+1) x) (S.n-3) = 2
        rw [primeSums_update_first_new_window S.s S.n x S.hn]
        exact hsum
      refine ⟨⟨s', S.n+1, x, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro i hi
        by_cases hnew : i = S.n+1
        · subst i
          simp [s', Function.update_self]
        · have hiOld : i ≤ S.n := by omega
          have hval := S.bound i hiOld
          have hB : S.B ≤ x := Nat.le_of_lt hxB
          simpa [s', Function.update_of_ne hnew] using le_trans hval hB
      · exact positivity_update S.pos hxpos
      · apply injOn_update_fresh S.inj
        intro i hi
        have hval := S.bound i hi
        omega
      · intro i hi
        by_cases hold : i+4 ≤ S.n
        · exact old_windows_update S.windows i hold
        · have hiEq : i = S.n-3 := by omega
          subst i
          change primeSums (Function.update S.s (S.n+1) x) (S.n-3) = 2
          rw [primeSums_update_first_new_window S.s S.n x S.hn]
          exact hsum
      · have h1 : S.n+1-3 = S.n-2 := by omega
        have h2 : S.n+1-2 = S.n-1 := by omega
        have h3 : S.n+1-1 = S.n := by omega
        have hne1 : S.n-2 ≠ S.n+1 := by omega
        have hne2 : S.n-1 ≠ S.n+1 := by omega
        have hne3 : S.n ≠ S.n+1 := by omega
        simpa [s', h1, h2, h3, Function.update_self,
          Function.update_of_ne, hne1, hne2, hne3] using hedge
      · exact primeEdge4_le_last_window s' (S.n+1) (by omega) hwindow
      · change S.n < S.n+1
        exact Nat.lt_succ_self _
      · intro i hi
        change Function.update S.s (S.n+1) x i = S.s i
        exact Function.update_of_ne (by omega) _ _
  | two x z =>
      rcases hblock with ⟨hBz, hzx, hsum1, hedge0, hsum2, hedge⟩
      have hN := S.hn
      have hNne : S.n+1 ≠ S.n+2 := by omega
      let s1 := Function.update S.s (S.n+1) x
      let s' := Function.update s1 (S.n+2) z
      have hxpos : 0 < x := by omega
      have hzpos : 0 < z := by omega
      have hforms := primeSums_update_two_new_windows S.s S.n x z S.hn
      have hwindow : primeSums s' ((S.n+2)-4) = 2 := by
        have hidx : (S.n+2)-4 = S.n-2 := by omega
        rw [hidx]
        change primeSums (Function.update (Function.update S.s (S.n+1) x)
          (S.n+2) z) (S.n-2) = 2
        rw [hforms.2]
        exact hsum2
      have hinj1 : Set.InjOn s1 {i | i ≤ S.n+1} := by
        apply injOn_update_fresh S.inj
        intro i hi
        have hval := S.bound i hi
        omega
      have hfreshz : ∀ i ≤ S.n+1, s1 i ≠ z := by
        intro i hi
        by_cases hnew : i = S.n+1
        · subst i
          have hne : x ≠ z := by omega
          simpa [s1, Function.update_self] using hne
        · have hiOld : i ≤ S.n := by omega
          have hval := S.bound i hiOld
          have hne : S.s i ≠ z := by omega
          simpa [s1, Function.update_of_ne hnew] using hne
      have hinj2 : Set.InjOn s' {i | i ≤ S.n+2} :=
        injOn_update_fresh hinj1 hfreshz
      refine ⟨⟨s', S.n+2, x, by omega, ?_, ?_, hinj2, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro i hi
        by_cases hnew2 : i = S.n+2
        · subst i
          simpa [s', s1, Function.update_self] using Nat.le_of_lt hzx
        · by_cases hnew1 : i = S.n+1
          · subst i
            simpa [s', s1, Function.update_self, Function.update_of_ne hNne] using le_rfl
          · have hiOld : i ≤ S.n := by omega
            have hval := S.bound i hiOld
            have hBx : S.B ≤ x := Nat.le_of_lt (lt_trans hBz hzx)
            have hvalx : S.s i ≤ x := le_trans hval hBx
            simpa [s', s1, Function.update_of_ne hnew2,
              Function.update_of_ne hnew1] using hvalx
      · have hpos1 := positivity_update S.pos hxpos
        exact positivity_update hpos1 hzpos
      · intro i hi
        by_cases hold : i+4 ≤ S.n
        · exact old_windows_update_two S.windows i hold
        · have hcases : i = S.n-3 ∨ i = S.n-2 := by omega
          rcases hcases with h | h
          · subst i
            change primeSums (Function.update (Function.update S.s (S.n+1) x)
              (S.n+2) z) (S.n-3) = 2
            rw [hforms.1]
            exact hsum1
          · subst i
            change primeSums (Function.update (Function.update S.s (S.n+1) x)
              (S.n+2) z) (S.n-2) = 2
            rw [hforms.2]
            exact hsum2
      · have h1 : S.n+2-3 = S.n-1 := by omega
        have h2 : S.n+2-2 = S.n := by omega
        have h3 : S.n+2-1 = S.n+1 := by omega
        have hne1 : S.n-1 ≠ S.n+1 := by omega
        have hne2 : S.n ≠ S.n+1 := by omega
        have hne3 : S.n+1 ≠ S.n+2 := by omega
        have hne4 : S.n-1 ≠ S.n+2 := by omega
        simpa [s', s1, h1, h2, h3, Function.update_self,
          Function.update_of_ne, hne1, hne2, hne3, hne4] using hedge
      · exact primeEdge4_le_last_window s' (S.n+2) (by omega) hwindow
      · change S.n < S.n+2
        omega
      · intro i hi
        change Function.update (Function.update S.s (S.n+1) x) (S.n+2) z i = S.s i
        rw [Function.update_of_ne (by omega : i ≠ S.n+2)]
        exact Function.update_of_ne (by omega : i ≠ S.n+1) _ _

noncomputable def stage (I : PrefixStage) : ℕ → PrefixStage :=
  Nat.rec I (fun _ S => Classical.choose (PrefixStage.extend_exists S))

lemma stage_succ_spec (I : PrefixStage) (k : ℕ) :
    (stage I k).n < (stage I (k+1)).n ∧
      ∀ i ≤ (stage I k).n, (stage I (k+1)).s i = (stage I k).s i := by
  simpa [stage] using Classical.choose_spec (PrefixStage.extend_exists (stage I k))

lemma stage_mono (I : PrefixStage) (k l : ℕ) (hkl : k ≤ l) :
    (stage I k).n ≤ (stage I l).n := by
  induction hkl with
  | refl => exact le_rfl
  | @step l hkl ih =>
      exact le_trans ih (Nat.le_of_lt (stage_succ_spec I l).1)

lemma stage_agrees (I : PrefixStage) (k : ℕ) :
    ∀ l, k ≤ l → ∀ i ≤ (stage I k).n,
      (stage I l).s i = (stage I k).s i := by
  intro l
  induction l with
  | zero =>
      intro hkl i hi
      have hk : k = 0 := by omega
      subst k
      rfl
  | succ l ih =>
      intro hkl i hi
      by_cases hk : k ≤ l
      · have hi' : i ≤ (stage I l).n := le_trans hi (stage_mono I k l hk)
        calc
          (stage I (l+1)).s i = (stage I l).s i := (stage_succ_spec I l).2 i hi'
          _ = (stage I k).s i := ih hk i hi
      · have hkEq : k = l+1 := by omega
        subst k
        rfl

lemma stage_endpoint_lower (I : PrefixStage) (k : ℕ) :
    I.n + k ≤ (stage I k).n := by
  induction k with
  | zero => simp [stage]
  | succ k ih =>
      have h := (stage_succ_spec I k).1
      omega

lemma stage_endpoint_unbounded (I : PrefixStage) (i : ℕ) :
    i ≤ (stage I i).n := by
  have h := stage_endpoint_lower I i
  omega

noncomputable def limit (I : PrefixStage) (i : ℕ) : ℕ := (stage I i).s i

lemma limit_eq_stage (I : PrefixStage) (i k : ℕ) (hik : i ≤ k) :
    limit I i = (stage I k).s i := by
  change (stage I i).s i = (stage I k).s i
  exact (stage_agrees I i k hik i (stage_endpoint_unbounded I i)).symm

lemma limit_pos (I : PrefixStage) : ∀ i, 0 < limit I i := by
  intro i
  rw [limit_eq_stage I i i le_rfl]
  exact (stage I i).pos i (stage_endpoint_unbounded I i)

lemma limit_injective (I : PrefixStage) : Function.Injective (limit I) := by
  intro i j hij
  let k := max i j
  have hi : i ≤ (stage I k).n :=
    le_trans (le_max_left i j) (stage_endpoint_unbounded I k)
  have hj : j ≤ (stage I k).n :=
    le_trans (le_max_right i j) (stage_endpoint_unbounded I k)
  have hsi : (stage I k).s i = limit I i :=
    (limit_eq_stage I i k (le_max_left i j)).symm
  have hsj : (stage I k).s j = limit I j :=
    (limit_eq_stage I j k (le_max_right i j)).symm
  apply (stage I k).inj hi hj
  calc
    (stage I k).s i = limit I i := hsi
    _ = limit I j := hij
    _ = (stage I k).s j := hsj.symm

lemma limit_windows (I : PrefixStage) :
    ∀ i, primeSums (limit I) i = 2 := by
  intro i
  let k := i+4
  have hk : i+4 ≤ (stage I k).n := by
    exact le_trans le_rfl (stage_endpoint_unbounded I k)
  have hagree : ∀ j, i ≤ j → j ≤ i+4 → limit I j = (stage I k).s j := by
    intro j hij hjk
    have hjk' : j ≤ k := by dsimp [k]; omega
    exact limit_eq_stage I j k hjk'
  rw [OMA.R_oeis_a329413_R1.primeSums_congr_window
    (s := limit I) (t := (stage I k).s) (i := i) hagree]
  exact (stage I k).windows i hk

lemma limit_isValid (I : PrefixStage) : IsValid (limit I) :=
  ⟨limit_pos I, limit_injective I, limit_windows I⟩

lemma limit_agrees_initial (I : PrefixStage) (i : ℕ) (hi : i ≤ I.n) :
    limit I i = I.s i := by
  change (stage I i).s i = (stage I 0).s i
  have h := stage_agrees I 0 i (Nat.zero_le i) i (by simpa [stage] using hi)
  simpa [stage] using h

lemma make_initial_stage (t : ℕ → ℕ) (n : ℕ) (hn : 4 ≤ n)
    (hpos : ∀ i ≤ n, 0 < t i)
    (hinj : Set.InjOn t {i | i ≤ n})
    (hwin : ∀ i, i + 4 ≤ n → primeSums t i = 2)
    (hedge : ∃ i j, n-3 ≤ i ∧ i < j ∧ j ≤ n ∧ (t i + t j).Prime) :
    ∃ I : PrefixStage, I.s = t ∧ I.n = n := by
  classical
  let B : ℕ := ∑ i ∈ Finset.range (n+1), t i
  have hbound : ∀ i ≤ n, t i ≤ B := by
    intro i hi
    dsimp [B]
    apply Finset.single_le_sum
    · intro j hj
      exact Nat.zero_le _
    · exact Finset.mem_range.mpr (by omega)
  have hlast : primeSums t (n-4) = 2 := hwin (n-4) (by omega)
  have hedgeLe := primeEdge4_le_last_window t n hn hlast
  obtain ⟨i, j, hij, hjk, hjn, hprime⟩ := hedge
  have hWitness : ∃ j k, n-3 ≤ j ∧ j < k ∧ k ≤ (n-3)+3 ∧
      (t j + t k).Prime := by
    exact ⟨i, j, hij, hjk, by omega, hprime⟩
  have hedgePosRaw := primeEdge4_pos_of_witness (s := t) (i := n-3) hWitness
  have hedgePos : 0 < primeEdge4 (t (n-3)) (t (n-2)) (t (n-1)) (t n) := by
    simpa [show n-3+1 = n-2 by omega,
      show n-3+2 = n-1 by omega,
      show n-3+3 = n by omega] using hedgePosRaw
  refine ⟨⟨t, n, B, hn, hbound, hpos, hinj, hwin, hedgePos, hedgeLe⟩, rfl, rfl⟩

theorem OMA.solution : OMA.R_oeis_a329413_R1.H2 := by
  intro t n hn hpos hinj hwin hedge
  obtain ⟨I, hIs, hIn⟩ := make_initial_stage t n hn hpos hinj hwin hedge
  refine ⟨limit I, limit_isValid I, ?_⟩
  intro i hi
  have hiI : i ≤ I.n := by simpa [hIn] using hi
  rw [limit_agrees_initial I i hiI]
  simpa [hIs]
