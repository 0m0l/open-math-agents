import OMAStatements.S_mo_394240

open Finset
open OMA.S_mo_394240

namespace OMA

private noncomputable def survivors (ps : List ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter fun k => ∀ q ∈ ps, ¬ q ∣ k

private lemma mem_survivors {ps : List ℕ} {n k : ℕ} :
    k ∈ survivors ps n ↔ (1 ≤ k ∧ k ≤ n) ∧ ∀ q ∈ ps, ¬ q ∣ k := by
  classical
  simp [survivors]

/-- Multiplication by a new prime pairs the surviving quotients with the multiples removed. -/
private lemma sum_removed {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hp' : p ∉ ps)
    (hps : ∀ q ∈ ps, Nat.Prime q) (n : ℕ) :
    (∑ k ∈ (survivors ps n).filter (p ∣ ·), k) =
      p * ∑ k ∈ survivors ps (n / p), k := by
  have hmul {k : ℕ} :
      (∀ q ∈ ps, ¬ q ∣ p * k) ↔ ∀ q ∈ ps, ¬ q ∣ k := by
    constructor
    · intro h q hq hd
      exact h q hq (dvd_trans hd (dvd_mul_left k p))
    · intro h q hq hd
      rcases ((hps q hq).dvd_mul).mp hd with hd | hd
      · have heq := (Nat.prime_dvd_prime_iff_eq (hps q hq) hp).mp hd
        exact hp' (heq ▸ hq)
      · exact h q hq hd
  have hmem {k : ℕ} :
      p * k ∈ (survivors ps n).filter (p ∣ ·) ↔ k ∈ survivors ps (n / p) := by
    have hpos : 1 ≤ p * k ↔ 1 ≤ k := by
      change 0 < p * k ↔ 0 < k
      simp [Nat.pos_iff_ne_zero, hp.ne_zero]
    have hle : p * k ≤ n ↔ k ≤ n / p := by
      rw [Nat.le_div_iff_mul_le hp.pos, Nat.mul_comm k p]
    simp only [mem_filter, mem_survivors, hmul, hpos, hle, dvd_mul_right, and_true]
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => p * k) (fun _ hk => hmem.mpr hk) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp.pos hab
  · intro k hk
    obtain ⟨j, rfl⟩ := (mem_filter.mp hk).2
    exact ⟨j, hmem.mp hk, rfl⟩

/-- The recurrence sums the positive integers with no divisor in the list of primes. -/
private lemma roughSum_eq_sum (ps : List ℕ) (hnd : ps.Nodup)
    (hp : ∀ p ∈ ps, Nat.Prime p) (n : ℕ) :
    roughSum ps n = ∑ k ∈ survivors ps n, k := by
  induction ps generalizing n with
  | nil =>
    have hbase : survivors [] n = Icc 1 n := by
      ext k
      simp [mem_survivors]
    rw [roughSum, hbase]
    have hsum : (∑ k ∈ Icc 1 n, k) = ∑ k ∈ range (n + 1), k := by
      refine Finset.sum_subset ?_ ?_
      · intro k hk
        simp only [mem_Icc] at hk
        exact mem_range.mpr (by omega)
      · intro k hk hk'
        simp only [mem_range] at hk
        simp only [mem_Icc] at hk'
        omega
    rw [hsum, Finset.sum_range_id]
    simp [Nat.mul_comm]
  | cons p ps ih =>
    obtain ⟨hpNotMem, hnd'⟩ := List.nodup_cons.mp hnd
    have hpPrime : p.Prime := hp p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hkeep : (survivors ps n).filter (fun k => ¬ p ∣ k) = survivors (p :: ps) n := by
      ext k
      simp only [mem_filter, mem_survivors, List.mem_cons, forall_eq_or_imp]
      tauto
    have hsplit := Finset.sum_filter_add_sum_filter_not (survivors ps n) (p ∣ ·) id
    simp only [id_eq] at hsplit
    rw [hkeep, sum_removed hpPrime hpNotMem hps] at hsplit
    rw [roughSum, ih hnd' hps n, ih hnd' hps (n / p)]
    exact Nat.sub_eq_of_eq_add (by simpa only [add_comm] using hsplit.symm)

-- adapted from `composite_iff` in proofs/OeisA92243.conjecture2.R1.H1.lean
private lemma exists_small_prime_dvd {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hc : ¬ k.Prime) : ∃ p, p ≤ n.sqrt ∧ p.Prime ∧ p ∣ k := by
  have hs := Nat.minFac_sq_le_self (by omega : 0 < k) hc
  exact ⟨k.minFac, Nat.le_sqrt'.mpr (hs.trans hkn), Nat.minFac_prime (by omega),
    Nat.minFac_dvd k⟩

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_394240.main := by
  have hzero : ({0} : Finset ℕ).filter Nat.Prime = ∅ := by
    rw [Finset.filter_singleton, if_neg Nat.not_prime_zero]
  intro N
  cases N with
  | zero => simp [roughSum, Finset.range_one, hzero]
  | succ n =>
    by_cases hn : n = 0
    · subst n
      simp [roughSum, Finset.range_one, hzero]
    let small := (range (n.sqrt + 1)).filter Nat.Prime
    let primes := (range (n + 1)).filter Nat.Prime
    let ps := small.sort (· ≤ ·)
    let large := primes \ small
    change (∑ p ∈ primes, p) = (∑ p ∈ small, p) + (roughSum ps n - 1)
    have hsmall {p : ℕ} : p ∈ small ↔ p ≤ n.sqrt ∧ p.Prime := by
      simp [small]
    have hprimes {p : ℕ} : p ∈ primes ↔ p ≤ n ∧ p.Prime := by
      simp [primes]
    have hps {p : ℕ} : p ∈ ps ↔ p ∈ small := Finset.mem_sort _
    have hsub : small ⊆ primes := by
      intro p hp
      obtain ⟨hb, hp⟩ := hsmall.mp hp
      exact hprimes.mpr ⟨hb.trans (Nat.sqrt_le_self n), hp⟩
    have hcover : survivors ps n = insert 1 large := by
      ext k
      rw [mem_survivors, mem_insert, mem_sdiff]
      constructor
      · rintro ⟨⟨hk, hkn⟩, hrough⟩
        by_cases hk1 : k = 1
        · exact Or.inl hk1
        right
        have hprime : k.Prime := by
          by_contra hc
          obtain ⟨p, hb, hp, hd⟩ := exists_small_prime_dvd (by omega) hkn hc
          exact hrough p (hps.mpr (hsmall.mpr ⟨hb, hp⟩)) hd
        exact ⟨hprimes.mpr ⟨hkn, hprime⟩, fun hm => hrough k (hps.mpr hm) (dvd_refl k)⟩
      · rintro (rfl | ⟨hk, hk'⟩)
        · refine ⟨⟨le_rfl, by omega⟩, fun q hq hd => ?_⟩
          exact (hsmall.mp (hps.mp hq)).2.ne_one (Nat.dvd_one.mp hd)
        · obtain ⟨hkn, hk⟩ := hprimes.mp hk
          refine ⟨⟨hk.one_lt.le, hkn⟩, fun q hq hd => ?_⟩
          have heq := (Nat.prime_dvd_prime_iff_eq (hsmall.mp (hps.mp hq)).2 hk).mp hd
          exact hk' (heq ▸ hps.mp hq)
    have hone : 1 ∉ large := by
      intro h
      exact Nat.not_prime_one (hprimes.mp (mem_sdiff.mp h).1).2
    have htotal : (∑ p ∈ large, p) + ∑ p ∈ small, p = ∑ p ∈ primes, p :=
      Finset.sum_sdiff hsub
    rw [roughSum_eq_sum ps (Finset.sort_nodup _ _) (fun p hp => (hsmall.mp (hps.mp hp)).2) n,
      hcover, sum_insert hone]
    omega
