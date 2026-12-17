import OMAStatements.S_oeis_a094287

-- Credit: @vavo. Retains @agchua's walk decomposition and uses powers of
-- the six-state transfer matrix to obtain both the recurrence and its initial terms.

/-- Sequences s(0..n) with values in lo..hi, s(0) = a, s(n) = k and R between consecutive
values. -/
def kB094287 (lo hi a : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (n k : ℕ) :
    Finset (Fin (n + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc lo hi).filter
    (fun s => s 0 = a ∧ s (Fin.last n) = k ∧ ∀ i : Fin n, R (s i.castSucc) (s i.succ))

theorem kmem094287 (lo hi a : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (n k : ℕ)
    (s : Fin (n + 1) → ℕ) :
    s ∈ kB094287 lo hi a R n k ↔ (∀ i, lo ≤ s i ∧ s i ≤ hi) ∧ s 0 = a ∧ s (Fin.last n) = k ∧
      ∀ i : Fin n, R (s i.castSucc) (s i.succ) := by
  unfold kB094287
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

theorem kstep094287 (lo hi a : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (n k : ℕ)
    (hk1 : lo ≤ k) (hk2 : k ≤ hi) :
    kB094287 lo hi a R (n + 1) k = ((Finset.Icc lo hi).filter (fun j => R j k)).biUnion
      (fun j => (kB094287 lo hi a R n j).image
        (fun t => (Fin.snoc t k : Fin (n + 1 + 1) → ℕ))) := by
  ext s
  rw [Finset.mem_biUnion]
  constructor
  · intro hs
    obtain ⟨hr, h0, hl, hst⟩ := (kmem094287 lo hi a R (n + 1) k s).1 hs
    have e1 : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
    have hlast := hst (Fin.last n)
    rw [e1, hl] at hlast
    refine ⟨s (Fin.last n).castSucc, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨hr _, hlast⟩
    · rw [Finset.mem_image]
      refine ⟨Fin.init s, ?_, ?_⟩
      · rw [kmem094287]
        refine ⟨fun i => hr i.castSucc, ?_, rfl, fun i => ?_⟩
        · show s (Fin.castSucc 0) = a
          rw [Fin.castSucc_zero]
          exact h0
        · show R (s i.castSucc.castSucc) (s i.succ.castSucc)
          have h := hst i.castSucc
          rw [Fin.succ_castSucc] at h
          exact h
      · show (Fin.snoc (Fin.init s) k : Fin (n + 1 + 1) → ℕ) = s
        rw [← hl]
        exact Fin.snoc_init_self s
  · rintro ⟨j, hj, hs⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [Finset.mem_image] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    obtain ⟨hr, h0, hl, hst⟩ := (kmem094287 lo hi a R n j t).1 ht
    rw [kmem094287]
    refine ⟨fun i => ?_, ?_, ?_, fun i => ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        exact hr i'
      · rw [Fin.snoc_last]
        exact ⟨hk1, hk2⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact h0
    · rw [Fin.snoc_last]
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hst i'
      · have e1 : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
        rw [e1, Fin.snoc_last, Fin.snoc_castSucc, hl]
        exact hj.2

/-- The transfer-matrix recursion. -/
theorem kcard094287 (lo hi a : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (n k : ℕ)
    (hk1 : lo ≤ k) (hk2 : k ≤ hi) :
    (kB094287 lo hi a R (n + 1) k).card =
      ∑ j ∈ (Finset.Icc lo hi).filter (fun j => R j k), (kB094287 lo hi a R n j).card := by
  rw [kstep094287 lo hi a R n k hk1 hk2, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.card_image_of_injective
    intro t t' h
    have h' : Fin.init (Fin.snoc t k : Fin (n + 1 + 1) → ℕ) =
        Fin.init (Fin.snoc t' k : Fin (n + 1 + 1) → ℕ) := congrArg Fin.init h
    rw [Fin.init_snoc, Fin.init_snoc] at h'
    exact h'
  · intro j _ j' _ hjj'
    exact Finset.disjoint_left.2 (fun s hs hs' => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨t', ht', e⟩ := Finset.mem_image.1 hs'
      have h1 := ((kmem094287 lo hi a R n j t).1 ht).2.2.1
      have h2 := ((kmem094287 lo hi a R n j' t').1 ht').2.2.1
      have h3 := congrFun e (Fin.last n).castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h3
      omega)

/-- Sequences of length one. -/
theorem kbase094287 (lo hi a : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (k : ℕ) :
    (kB094287 lo hi a R 0 k).card = if k = a ∧ lo ≤ a ∧ a ≤ hi then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hka, h1, h2⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨fun _ => k, ?_⟩
    ext s
    rw [kmem094287, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h0, -, -⟩
      funext i
      have hi0 : i = 0 := Fin.fin_one_eq_zero i
      rw [hi0]
      exact h0.trans hka.symm
    · rintro rfl
      refine ⟨fun _ => ?_, hka, rfl, fun i => i.elim0⟩
      show lo ≤ k ∧ k ≤ hi
      omega
  · rw [Finset.card_eq_zero]
    apply Finset.subset_empty.1
    intro s hs
    exfalso
    obtain ⟨hr, h0, hl, -⟩ := (kmem094287 lo hi a R 0 k s).1 hs
    have e : Fin.last 0 = 0 := Fin.fin_one_eq_zero _
    rw [e] at hl
    have hr0 := hr 0
    apply h
    omega

/-- The step relation of A094287. -/
abbrev kR094287 (x y : ℕ) : Prop := y ≤ x + 1 ∧ x ≤ y + 1

theorem kr094287 (m : ℕ) :
    (kB094287 1 6 1 kR094287 (m + 1) 1).card =
      (kB094287 1 6 1 kR094287 m 1).card + (kB094287 1 6 1 kR094287 m 2).card ∧
    (kB094287 1 6 1 kR094287 (m + 1) 2).card =
      (kB094287 1 6 1 kR094287 m 1).card + ((kB094287 1 6 1 kR094287 m 2).card +
        (kB094287 1 6 1 kR094287 m 3).card) ∧
    (kB094287 1 6 1 kR094287 (m + 1) 3).card =
      (kB094287 1 6 1 kR094287 m 2).card + ((kB094287 1 6 1 kR094287 m 3).card +
        (kB094287 1 6 1 kR094287 m 4).card) ∧
    (kB094287 1 6 1 kR094287 (m + 1) 4).card =
      (kB094287 1 6 1 kR094287 m 3).card + ((kB094287 1 6 1 kR094287 m 4).card +
        (kB094287 1 6 1 kR094287 m 5).card) ∧
    (kB094287 1 6 1 kR094287 (m + 1) 5).card =
      (kB094287 1 6 1 kR094287 m 4).card + ((kB094287 1 6 1 kR094287 m 5).card +
        (kB094287 1 6 1 kR094287 m 6).card) ∧
    (kB094287 1 6 1 kR094287 (m + 1) 6).card =
      (kB094287 1 6 1 kR094287 m 5).card + (kB094287 1 6 1 kR094287 m 6).card := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kcard094287 1 6 1 kR094287 m 1 (by norm_num) (by norm_num),
      show (Finset.Icc 1 6).filter (fun j => kR094287 j 1) = {1, 2} by decide,
      Finset.sum_pair (show (1 : ℕ) ≠ 2 by decide)]
  · rw [kcard094287 1 6 1 kR094287 m 2 (by norm_num) (by norm_num),
      show (Finset.Icc 1 6).filter (fun j => kR094287 j 2) = {1, 2, 3} by decide,
      Finset.sum_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
      Finset.sum_pair (show (2 : ℕ) ≠ 3 by decide)]
  · rw [kcard094287 1 6 1 kR094287 m 3 (by norm_num) (by norm_num),
      show (Finset.Icc 1 6).filter (fun j => kR094287 j 3) = {2, 3, 4} by decide,
      Finset.sum_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by decide),
      Finset.sum_pair (show (3 : ℕ) ≠ 4 by decide)]
  · rw [kcard094287 1 6 1 kR094287 m 4 (by norm_num) (by norm_num),
      show (Finset.Icc 1 6).filter (fun j => kR094287 j 4) = {3, 4, 5} by decide,
      Finset.sum_insert (show (3 : ℕ) ∉ ({4, 5} : Finset ℕ) by decide),
      Finset.sum_pair (show (4 : ℕ) ≠ 5 by decide)]
  · rw [kcard094287 1 6 1 kR094287 m 5 (by norm_num) (by norm_num),
      show (Finset.Icc 1 6).filter (fun j => kR094287 j 5) = {4, 5, 6} by decide,
      Finset.sum_insert (show (4 : ℕ) ∉ ({5, 6} : Finset ℕ) by decide),
      Finset.sum_pair (show (5 : ℕ) ≠ 6 by decide)]
  · rw [kcard094287 1 6 1 kR094287 m 6 (by norm_num) (by norm_num),
      show (Finset.Icc 1 6).filter (fun j => kR094287 j 6) = {5, 6} by decide,
      Finset.sum_pair (show (5 : ℕ) ≠ 6 by decide)]

namespace A094287Transfer

def step : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => if i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 then 1 else 0

theorem recurrence_row (j : Fin 6) :
    (step ^ 6) 0 j =
      6 * (step ^ 5) 0 j - 10 * (step ^ 4) 0 j + 9 * (step ^ 2) 0 j -
        2 * step 0 j - (1 : Matrix (Fin 6) (Fin 6) ℤ) 0 j := by
  revert j
  decide +kernel

def counts (n : ℕ) (i : Fin 6) : ℤ :=
  (kB094287 1 6 1 kR094287 n (i.val + 1)).card

theorem advance (n : ℕ) : counts (n + 1) = step.mulVec (counts n) := by
  funext i
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kr094287 n
  fin_cases i <;> norm_num [counts, step, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> omega

theorem column (n : ℕ) : counts n = fun i => (step ^ n) i 0 := by
  induction n with
  | zero =>
    funext i
    simp only [counts, kbase094287, pow_zero, Matrix.one_apply]
    fin_cases i <;> decide
  | succ n ih =>
    rw [advance, ih]
    funext i
    rw [pow_succ', Matrix.mul_apply]
    rfl

theorem entry (n : ℕ) : (OMA.S_oeis_a094287.a n : ℤ) = (step ^ n) 0 0 :=
  congrFun (column n) 0

theorem initial :
    (step ^ 1) 0 0 = 1 ∧ (step ^ 2) 0 0 = 2 ∧ (step ^ 3) 0 0 = 4 ∧
      (step ^ 4) 0 0 = 9 ∧ (step ^ 5) 0 0 = 21 ∧ (step ^ 6) 0 0 = 51 := by
  decide +kernel

end A094287Transfer

open OMA.S_oeis_a094287 A094287Transfer in
theorem OMA.solution : type_of% @OMA.S_oeis_a094287.main := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := initial
  rw [← entry 1] at v1
  rw [← entry 2] at v2
  rw [← entry 3] at v3
  rw [← entry 4] at v4
  rw [← entry 5] at v5
  rw [← entry 6] at v6
  have hrec : ∀ n : ℕ, 6 ≤ n → (a n : ℤ) = 6 * a (n - 1) - 10 * a (n - 2) + 9 * a (n - 4) -
      2 * a (n - 5) - a (n - 6) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, entry]
    have split (r : ℕ) : (step ^ (m + r)) 0 0 = ∑ i, (step ^ r) 0 i * (step ^ m) i 0 := by
      rw [Nat.add_comm, pow_add, Matrix.mul_apply]
    have split_zero := split 0
    rw [Nat.add_zero] at split_zero
    rw [split 6, split 5, split 4, split 2, split 1, split_zero]
    simp only [recurrence_row, pow_zero, pow_one, sub_mul, add_mul, mul_assoc,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨hrec, ?_⟩
  have q1 : (a 1 : ℚ) = 1 := by exact_mod_cast v1
  have q2 : (a 2 : ℚ) = 2 := by exact_mod_cast v2
  have q3 : (a 3 : ℚ) = 4 := by exact_mod_cast v3
  have q4 : (a 4 : ℚ) = 9 := by exact_mod_cast v4
  have q5 : (a 5 : ℚ) = 21 := by exact_mod_cast v5
  have q6 : (a 6 : ℚ) = 51 := by exact_mod_cast v6
  have e : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 2 - 4 * PowerSeries.X + 1) *
        (PowerSeries.X ^ 3 - PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1)) =
      PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
        - (PowerSeries.C : ℚ →+* PowerSeries ℚ) 6 *
          (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * PowerSeries.X ^ 1)
        + (PowerSeries.C : ℚ →+* PowerSeries ℚ) 10 *
          (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * PowerSeries.X ^ 2)
        - (PowerSeries.C : ℚ →+* PowerSeries ℚ) 9 *
          (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * PowerSeries.X ^ 4)
        + (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2 *
          (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * PowerSeries.X ^ 5)
        + PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * PowerSeries.X ^ 6 := by
    rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 6,
      map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 10,
      map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 9,
      map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2]
    ring
  have e2 : (-PowerSeries.X * (-1 + 4 * PowerSeries.X - 2 * PowerSeries.X ^ 2 -
      5 * PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5) : PowerSeries ℚ) =
      PowerSeries.X ^ 1
        - PowerSeries.X ^ 2 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4
        + PowerSeries.X ^ 3 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2
        + PowerSeries.X ^ 4 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 5
        - PowerSeries.X ^ 5 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2
        - PowerSeries.X ^ 6 := by
    rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4,
      map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2,
      map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 5]
    ring
  refine e.trans (Eq.trans ?_ e2.symm)
  ext m
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C,
    PowerSeries.coeff_X_pow]
  rcases Nat.lt_or_ge m 7 with hm | hm
  · interval_cases m
    · norm_num
    · norm_num [q1]
    · norm_num [q1, q2]
    · norm_num [q1, q2, q3]
    · norm_num [q2, q3, q4]
    · norm_num [q1, q3, q4, q5]
    · norm_num [q1, q2, q4, q5, q6]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
    have n0 : ¬ (k + 7 = 0) := by omega
    have n1 : ¬ (k + 7 = 1) := by omega
    have n6 : ¬ (k + 7 = 6) := by omega
    have p1 : 1 ≤ k + 7 := by omega
    have p2 : 2 ≤ k + 7 := by omega
    have p3 : 3 ≤ k + 7 := by omega
    have p4 : 4 ≤ k + 7 := by omega
    have p5 : 5 ≤ k + 7 := by omega
    have p6 : 6 ≤ k + 7 := by omega
    have m1 : ¬ (k + 7 - 1 = 0) := by omega
    have m2 : ¬ (k + 7 - 2 = 0) := by omega
    have m3 : ¬ (k + 7 - 3 = 0) := by omega
    have m4 : ¬ (k + 7 - 4 = 0) := by omega
    have m5 : ¬ (k + 7 - 5 = 0) := by omega
    have m6 : ¬ (k + 7 - 6 = 0) := by omega
    rw [if_neg n0, if_pos p1, if_neg m1, if_pos p2, if_pos p2, if_neg m2, if_neg m2,
      if_pos p4, if_pos p4, if_neg m4, if_neg m4, if_pos p5, if_pos p5, if_neg m5, if_neg m5,
      if_pos p6, if_neg m6, if_neg n1, if_pos p3, if_neg m3, if_neg n6,
      show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
      show k + 7 - 4 = k + 3 by omega, show k + 7 - 5 = k + 2 by omega,
      show k + 7 - 6 = k + 1 by omega]
    have h := hrec (k + 7) (by omega)
    rw [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
      show k + 7 - 4 = k + 3 by omega, show k + 7 - 5 = k + 2 by omega,
      show k + 7 - 6 = k + 1 by omega] at h
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    linear_combination hq
