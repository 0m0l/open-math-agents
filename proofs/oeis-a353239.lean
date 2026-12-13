import OMAStatements.S_oeis_a353239

/- Shorter permutation proof, adapted from @fundedkaizen (#171991).
   We keep the sequence interface and the prime-power idea. Instead of proving
   unbounded primes then substituting into a first occurrence, we trap the
   entire sequence by bounding inherited and new factors simultaneously. -/
namespace HybridProof
open OMA.S_oeis_a353239

def Sset (n : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧
      ((1 < Nat.gcd x (a (n - 1))) ↔ ¬ (1 < Nat.gcd x (a (n - 2)))) ∧
      x.primeFactors ≠ (a (n - 1)).primeFactors}

theorem a_small (n : ℕ) (h : n ≤ 3) : a n = n := by
  rw [a]
  rw [dif_pos h]

theorem a_def (n : ℕ) (h : 4 ≤ n) : a n = sInf (Sset n) := by
  rw [a]
  rw [dif_neg (by omega)]
  rfl

theorem le_sum (N i : ℕ) (hi : i < N) : a i ≤ ∑ t ∈ Finset.range N, a t :=
  Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

theorem gcd_gt_one_of_dvd {q x y : ℕ} (hq : 2 ≤ q) (hx : q ∣ x) (hy : q ∣ y) (hy0 : 0 < y) :
    1 < Nat.gcd x y := by
  have h1 : q ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
  have h2 : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x hy0
  have := Nat.le_of_dvd h2 h1
  omega

lemma different {p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hd : p ∣ x)
    (hy : ¬ p ∣ y) : x.primeFactors ≠ y.primeFactors := by
  intro e
  have h := Nat.mem_primeFactors.mpr ⟨hp, hd, hx.ne'⟩
  rw [e] at h
  exact hy (Nat.mem_primeFactors.mp h).2.1

lemma test {r y : ℕ} (hr : r.Prime) (_hy : 0 < y) : 1 < r.gcd y ↔ r ∣ y := by
  constructor
  · intro h
    by_contra hn
    exact h.ne' (hr.coprime_iff_not_dvd.mpr hn)
  · intro h
    rw [Nat.gcd_eq_left h]
    exact hr.one_lt

/-- A distinguishing prime can be padded by a fresh power. -/
lemma pad {n r p E : ℕ} (_hn : 4 ≤ n) (hr : r.Prime) (hp : p.Prime) (he : 0 < E)
    (hv : 0 < a (n-1)) (hu : 0 < a (n-2))
    (sep : r ∣ a (n-1) ↔ ¬ r ∣ a (n-2))
    (pv : ¬ p ∣ a (n-1)) (pu : ¬ p ∣ a (n-2))
    (fresh : ∀ i, 0 < i → i < n → ¬ p^E ∣ a i) : r * p^E ∈ Sset n := by
  have pos := Nat.mul_pos hr.pos (pow_pos hp.pos E)
  refine ⟨pos, ?_, ?_, different hp pos ((dvd_pow_self p he.ne').trans (dvd_mul_left _ _)) pv⟩
  · intro i hi h
    apply fresh i hi i.isLt
    rw [h]
    exact dvd_mul_left _ _
  · rw [Nat.Coprime.gcd_mul_right_cancel r ((hp.coprime_iff_not_dvd.mpr pv).pow_left E),
        Nat.Coprime.gcd_mul_right_cancel r ((hp.coprime_iff_not_dvd.mpr pu).pow_left E),
        test hr hv, test hr hu]
    exact sep

theorem basic : ∀ n, 3 ≤ n → 0 < a n ∧ (a (n - 1)).primeFactors ≠ (a n).primeFactors ∧
    (4 ≤ n → a n ∈ Sset n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : 4 ≤ n
    · obtain ⟨hv, sep, _⟩ := ih (n-1) (by omega) (by omega)
      rw [show n-1-1 = n-2 by omega] at sep
      have pos : ∀ i, 0 < i → i < n → 0 < a i := by
        intro i hi hin
        by_cases hi3 : i ≤ 3
        · rwa [a_small i hi3]
        exact (ih i hin (by omega)).1
      have hu := pos (n-2) (by omega) (by omega)
      obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes ((∑ i ∈ Finset.range n, a i) + 1)
      have fresh : ∀ i, 0 < i → i < n → ¬ p ∣ a i := by
        intro i hi hin hd
        have := (Nat.le_of_dvd (pos i hi hin) hd).trans (le_sum n i hin)
        omega
      obtain ⟨r,hr⟩ : ∃ r, ¬ (r ∈ (a (n-2)).primeFactors ↔ r ∈ (a (n-1)).primeFactors) := by
        by_contra! he
        exact sep (Finset.ext he)
      simp only [Nat.mem_primeFactors, hu.ne', hv.ne', ne_eq, not_false_eq_true, and_true] at hr
      have hne : (Sset n).Nonempty := by
        refine ⟨_, pad (E:=1) h (r:=r) (by tauto) hp (by decide) hv hu (by tauto)
          (fresh _ (by omega) (by omega)) (fresh _ (by omega) (by omega)) ?_⟩
        simpa using fresh
      have hm : a n ∈ Sset n := by rw [a_def n h]; exact Nat.sInf_mem hne
      exact ⟨hm.1, Ne.symm hm.2.2.2, fun _ => hm⟩
    · obtain rfl : n = 3 := by omega
      refine ⟨by rw [a_small 3 le_rfl]; decide, ?_, by omega⟩
      change (a 2).primeFactors ≠ (a 3).primeFactors
      rw [a_small 2 (by decide), a_small 3 le_rfl, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      decide

theorem a_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [a_small n (by omega)]
    exact hn
  · exact (basic n h).1

theorem a_mem (n : ℕ) (h : 4 ≤ n) : a n ∈ Sset n := (basic n (by omega)).2.2 h

theorem a_ne {i n : ℕ} (hi : 0 < i) (h : i < n) : a i ≠ a n := by
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · rw [a_small n (by omega), a_small i (by omega)]
    omega
  · exact (a_mem n h4).2.1 ⟨i, h⟩ hi

theorem a_inj (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact a_ne hi h1 h
  · exact a_ne hj h1 h.symm

/-- The terms tend to infinity. -/
theorem eventually_large : ∀ B : ℕ, ∃ N, ∀ n, N ≤ n → B < a n := by
  intro B
  induction B with
  | zero => exact ⟨1, fun n hn => a_pos n (by omega)⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hex : ∃ n0, N ≤ n0 ∧ 0 < n0 ∧ a n0 = B + 1
    · obtain ⟨n0, hn0, hpos, he⟩ := hex
      refine ⟨n0 + 1, fun n hn => ?_⟩
      have h1 := hN n (by omega)
      have h2 : a n0 ≠ a n := a_ne hpos (by omega)
      omega
    · refine ⟨N + 1, fun n hn => ?_⟩
      have h1 := hN n (by omega)
      have h2 : a n ≠ B + 1 := fun he => hex ⟨n, by omega, by omega, he⟩
      omega

/-- If p disappeared, a fixed power would be fresh forever. At each late step
    keep a shared prime r and use that power as padding. Thus the cofactor is
    bounded, so no new large prime can enter and all terms are bounded. -/
lemma recurring (p : ℕ) (hp : p.Prime) (N : ℕ) : ∃ n, N ≤ n ∧ p ∣ a n := by
  by_contra! avoid
  let E := (∑ i ∈ Finset.range (N+4), a i) + 1
  let B := p^E
  have he : 0 < E := Nat.succ_pos _
  have hb : E < B := Nat.lt_pow_self hp.one_lt
  have small (i) (hi : i < N+4) : a i < B :=
    lt_trans (Nat.lt_succ_of_le (le_sum _ _ hi)) hb
  have fresh (i) (hi : 0 < i) : ¬ p^E ∣ a i := by
    intro hd
    by_cases h : i < N+4
    · exact (small i h).not_ge (Nat.le_of_dvd (a_pos i hi) hd)
    exact avoid i (by omega) ((dvd_pow_self p he.ne').trans hd)
  have bound (n : ℕ) : 0 < n → a n ≤ B*B ∧ ∀ q : ℕ, q.Prime → q ∣ a n → q ≤ B := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have pos := a_pos n hn
      by_cases h : n < N+4
      · have lo := (small n h).le
        exact ⟨lo.trans (Nat.le_mul_of_pos_right _ (by omega)),
          fun _ _ hd => (Nat.le_of_dvd pos hd).trans lo⟩
      have hv := a_pos (n-1) (by omega)
      have hu := a_pos (n-2) (by omega)
      have g := (a_mem n (by omega)).2.2.1
      have pick (y : ℕ) (hy : 1 < (a n).gcd y) :
          ∃ r : ℕ, r.Prime ∧ r ∣ a n ∧ r ∣ y := by
        obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hy.ne'
        exact ⟨r,hr,hd.trans (Nat.gcd_dvd_left _ _),hd.trans (Nat.gcd_dvd_right _ _)⟩
      obtain ⟨r,hr,hd,sep⟩ : ∃ r : ℕ, r.Prime ∧ r ∣ a n ∧ (r ∣ a (n-1) ↔ ¬ r ∣ a (n-2)) := by
        by_cases hv' : 1 < (a n).gcd (a (n-1))
        · obtain ⟨r,hr,hd,dv⟩ := pick _ hv'
          exact ⟨r,hr,hd,fun _ du => g.mp hv' (gcd_gt_one_of_dvd hr.two_le hd du hu),fun _ => dv⟩
        obtain ⟨r,hr,hd,du⟩ := pick (a (n-2)) (by tauto)
        exact ⟨r,hr,hd,fun dv => False.elim (hv' (gcd_gt_one_of_dvd hr.two_le hd dv hv)),
          fun nd => False.elim (nd du)⟩
      have rb : r ≤ B := by
        by_cases du : r ∣ a (n-2)
        · exact (ih _ (by omega : n-2 < n) (by omega)).2 r hr du
        exact (ih _ (by omega : n-1 < n) (by omega)).2 r hr (sep.mpr du)
      have cap : a n ≤ r*B := by
        rw [a_def n (by omega)]
        exact Nat.sInf_le (pad (by omega) hr hp he hv hu sep
          (avoid _ (by omega)) (avoid _ (by omega)) (fun i hi _ => fresh i hi))
      refine ⟨cap.trans (Nat.mul_le_mul_right _ rb), ?_⟩
      obtain ⟨t,ht⟩ := hd
      rw [ht] at cap pos ⊢
      intro q hq dq
      rcases hq.dvd_mul.mp dq with qr | qt
      · exact (Nat.le_of_dvd hr.pos qr).trans rb
      exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_left pos) qt).trans
        (le_of_mul_le_mul_left cap hr.pos)
  obtain ⟨j,hj⟩ := eventually_large (B*B)
  exact (hj (j+1) (by omega)).not_ge (bound _ (by omega : 0 < j+1)).1

/-- Once a sufficiently late term meets a missing number, the next must
    also meet it. Otherwise that number would win the following step. -/
lemma tail {m : ℕ} (hm : 1 < m) (miss : ∀ i, 0 < i → a i ≠ m) :
    ∃ j, 4 ≤ j ∧ ∀ n, j ≤ n → 1 < m.gcd (a n) := by
  have hp := Nat.minFac_prime hm.ne'
  have hd := Nat.minFac_dvd m
  obtain ⟨N,hN⟩ := eventually_large m
  obtain ⟨j,hj,hpj⟩ := recurring _ hp (N+4)
  refine ⟨j,by omega,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact gcd_gt_one_of_dvd hp.two_le hd hpj (a_pos _ (by omega))
  | succ i hi ih =>
    by_contra hn
    have ne := different hp (by omega : 0 < m) hd
      (show ¬ m.minFac ∣ a (i+1) from fun h =>
        hn (gcd_gt_one_of_dvd hp.two_le hd h (a_pos _ (by omega))))
    apply (hN (i+2) (by omega)).not_ge
    rw [a_def (i+2) (by omega)]
    exact Nat.sInf_le (show m ∈ Sset (i+2) from
      ⟨by omega,fun k hk => miss k hk,⟨fun h => False.elim (hn h),fun h => False.elim (h ih)⟩,ne⟩)

lemma prime_term {p : ℕ} (hp : p.Prime) : ∃ i, 0 < i ∧ a i = p := by
  by_contra! miss
  obtain ⟨j,hj,h⟩ := tail hp.one_lt miss
  have dvd (i) (hi : j ≤ i) := (test hp (a_pos i (by omega))).mp (h i hi)
  have both (k) (hk : j ≤ k) := gcd_gt_one_of_dvd hp.two_le
    (dvd (j+2) (by omega)) (dvd k hk) (a_pos k (by omega))
  exact (a_mem (j+2) (by omega)).2.2.1.mp (both (j+1) (by omega)) (both j le_rfl)

lemma all_occur (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ a n = m := by
  by_contra! miss
  have hm1 := miss 1 (by decide)
  rw [a_small 1 (by decide)] at hm1
  obtain ⟨j,hj,h⟩ := tail (by omega : 1 < m) miss
  obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes (m + (∑ i ∈ Finset.range j, a i) + 1)
  obtain ⟨i,hi,e⟩ := prime_term hp
  have ij : j ≤ i := by
    by_contra! lt
    have := le_sum j i lt
    omega
  have g := h i ij
  rw [e,Nat.gcd_comm,test hp hm] at g
  have := Nat.le_of_dvd hm g
  omega

end HybridProof

theorem OMA.solution : type_of% @OMA.S_oeis_a353239.main :=
  ⟨HybridProof.all_occur, HybridProof.a_inj⟩
