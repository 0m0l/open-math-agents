import OMAStatements.S_oeis_a179651

open OMA.S_oeis_a179651
open Filter

namespace OMA.P_oeis_a179651

lemma member_le {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : x ≤ ∑ i ∈ s, i :=
  Finset.single_le_sum (fun i _ => Nat.zero_le i) hx

lemma even_practical {n : ℕ} (hn : IsPractical n) (h : 2 ≤ n) : 2 ∣ n := by
  obtain ⟨s, hs, he⟩ := hn.2 2 h
  by_contra hnd
  have hsub : s ⊆ {1} := by
    intro x hx
    have hp := Nat.pos_of_mem_divisors (hs hx)
    have hl := member_le hx
    have hd := Nat.dvd_of_mem_divisors (hs hx)
    have hn2 : x ≠ 2 := by rintro rfl; exact hnd hd
    simp only [Finset.mem_singleton]
    omega
  have hb := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  simp [he] at hb

lemma practical_mul {n k : ℕ} (hn : IsPractical n) (hk : 0 < k)
    (hk' : k ≤ n + 1) : IsPractical (n * k) := by
  classical
  refine ⟨Nat.mul_pos hn.1 hk, fun m hm => ?_⟩
  obtain ⟨s, hs, hsum⟩ := hn.2 (m / k) (Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hm))
  have hmod := Nat.mod_lt m hk
  obtain ⟨t, ht, htsum⟩ := hn.2 (m % k) (by omega)
  have hpos : n * k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hn.1 hk)
  have hinj : Function.Injective (fun i : ℕ => i * k) := by
    intro x y hxy
    exact Nat.eq_of_mul_eq_mul_right hk hxy
  have hd : Disjoint (s.image (fun i => i * k)) t := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxt
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi1 := Nat.pos_of_mem_divisors (hs hi)
    have hh := member_le hxt
    rw [htsum] at hh
    nlinarith
  refine ⟨s.image (fun i => i * k) ∪ t, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors (hs hi)) k, hpos⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors (ht hx)) k, hpos⟩
  · rw [Finset.sum_union hd, Finset.sum_image (fun x _ y _ h => hinj h),
      ← Finset.sum_mul, hsum, htsum]
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div m k

lemma twins (N : ℕ) : ∃ m : ℕ, N ≤ m ∧ 2 ≤ m ∧ IsPractical (2*m) ∧ IsPractical (2*(m+1)) := by
  induction N with
  | zero =>
    refine ⟨2, by omega, by omega, ?_, ?_⟩
    · exact two_pow_isPractical 2
    · exact practical_mul (two_pow_isPractical 1) (by decide : 0 < 3) (by decide)
  | succ N ih =>
    obtain ⟨m, hm, hm2, hp, hq⟩ := ih
    refine ⟨m*(m+2), by nlinarith, by nlinarith, ?_, ?_⟩
    · convert practical_mul hp (show 0 < m+2 by omega) (show m+2 ≤ 2*m+1 by omega) using 1 <;> ring
    · convert practical_mul hq (show 0 < m+1 by omega) (show m+1 ≤ 2*(m+1)+1 by omega) using 1 <;> ring

lemma factorial_gap (B i : ℕ) (hi : 0 < i) (hiB : i ≤ B) :
    ¬ IsPractical (((B+1)^2).factorial + i) := by
  intro hp
  let M := (B+1)^2
  obtain ⟨s, hs, he⟩ := hp.2 M (by
    dsimp [M]
    exact (Nat.self_le_factorial _).trans (Nat.le_add_right _ _))
  have hbound : ∀ d ∈ s, d ≤ B := by
    intro d hd
    have hpos := Nat.pos_of_mem_divisors (hs hd)
    have hle := member_le hd
    rw [he] at hle
    have hdvd := Nat.dvd_factorial hpos hle
    have hdvd' := Nat.dvd_of_mem_divisors (hs hd)
    exact (Nat.le_of_dvd hi ((Nat.dvd_add_iff_right hdvd).mpr hdvd')).trans hiB
  have hc : s.card ≤ B+1 := by
    simpa using Finset.card_le_card (show s ⊆ Finset.range (B+1) from
      fun d hd => Finset.mem_range.mpr (by have := hbound d hd; omega))
  have hsum : M ≤ s.card * B := by
    rw [← he]
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s (fun i => i) B hbound
  have hh := Nat.mul_le_mul_right B hc
  dsimp [M] at hsum
  nlinarith

lemma practical_mono : StrictMono practical := Nat.nth_strictMono infinite_practicals

lemma practical_mem (n : ℕ) : IsPractical (practical n) :=
  Nat.nth_mem_of_infinite infinite_practicals n

end OMA.P_oeis_a179651

open OMA.P_oeis_a179651

theorem OMA.solution : type_of% @OMA.S_oeis_a179651.main := by
  classical
  change Filter.liminf (fun n : ℕ => (a n : ℝ)) atTop = 2 ∧ ¬ BddAbove (Set.range a)
  constructor
  · rw [Filter.liminf_eq]
    apply IsGreatest.csSup_eq
    constructor
    · apply eventually_atTop.mpr
      refine ⟨1, fun n hn => ?_⟩
      have h0 := (practical_mem 0).1
      have hn' := practical_mono (show 0 < n by omega)
      have hlt := practical_mono (show n < n+1 by omega)
      obtain ⟨k, hk⟩ := even_practical (practical_mem n) (by omega)
      obtain ⟨l, hl⟩ := even_practical (practical_mem (n+1)) (by omega)
      exact_mod_cast (show 2 ≤ a n by unfold a; omega)
    · intro b hb
      obtain ⟨K, hK⟩ := eventually_atTop.mp hb
      obtain ⟨m, hm, hm2, hp, hq⟩ := twins (practical K)
      obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := IsPractical) (show 2*m ∈ Set.ofPred IsPractical from hp)
      change practical j = 2*m at hj
      have hKj : K ≤ j := practical_mono.le_iff_le.mp (by omega)
      have hnext : practical (j+1) ≤ 2*(m+1) := by
        by_contra! h
        have hh := Nat.le_nth_of_lt_nth_succ h hq
        change 2*(m+1) ≤ practical j at hh
        omega
      exact (hK j hKj).trans (by exact_mod_cast (show a j ≤ 2 by unfold a; omega))
  · rintro ⟨B, hB⟩
    let L := ((B+1)^2).factorial
    have hL : 0 < L := Nat.factorial_pos _
    let c := Nat.count IsPractical (L+1)
    have hc : 0 < c := by
      by_contra! h
      have hh := Nat.count_iff_forall_not.mp (show c = 0 by omega)
      exact hh 1 (by omega) (two_pow_isPractical 0)
    have hleft : practical (c-1) < L+1 := Nat.nth_lt_of_lt_count (by exact show c-1 < c by omega)
    have hright : L+1 ≤ practical c := Nat.le_nth_count infinite_practicals _
    have hbig : L+B < practical c := by
      by_contra! h
      have hi : 0 < practical c - L := by omega
      have hh := factorial_gap B (practical c - L) hi (by omega)
      apply hh
      change IsPractical (L + (practical c - L))
      rw [Nat.add_sub_of_le (by omega : L ≤ practical c)]
      exact practical_mem c
    have hgap := hB (Set.mem_range_self (c-1))
    have heq : c-1+1 = c := by omega
    unfold a at hgap
    rw [heq] at hgap
    omega
