import OMAStatements.S_oeis_a257315

/-!
# A257315: split of the single-prime infection criterion at the prime 3

Reduction `oeis-a257315.R2` — Credit: @survexman. Sections 1-2 (Dirichlet, well-definedness,
injectivity and the single-prime infection theorem) are copied from the merged
reduction `oeis-a257315.R1` by @eoin-or. Same decomposition as the merged
`oeis-a257313.R1.H2.R1` for the sibling sequence A257313.

H1: the prime 3 divides infinitely many terms.
H2: if 3 divides only finitely many terms, some other odd prime divides infinitely many.
-/

namespace OMA.R_oeis_a257315_R2

open Finset Filter Set OMA.S_oeis_a257315

/- Section 1: Dirichlet's theorem modulo odd integers, well-definedness, and injectivity. -/

lemma exists_prime_add_32_dvd_gt {M : ℕ} (hM : Odd M) (B : ℕ) :
    ∃ p > B, p.Prime ∧ M ∣ p + 32 := by
  have hM0 : M ≠ 0 := by
    rintro rfl
    simp at hM
  have hcop2 : IsCoprime (2 : ℤ) (M : ℤ) := by
    obtain ⟨u, rfl⟩ := hM
    exact ⟨-(u : ℤ), 1, by push_cast; ring⟩
  have hcop : IsCoprime (-32 : ℤ) (M : ℤ) := by
    have hpow : IsCoprime ((2 : ℤ) ^ 5) (M : ℤ) := hcop2.pow_left
    have hneg : IsCoprime (-((2 : ℤ) ^ 5)) (M : ℤ) := hpow.neg_left
    simpa using hneg
  obtain ⟨p, hpB, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq B hM0 hcop
  refine ⟨p, hpB, hp, ?_⟩
  have hdvdZ : (M : ℤ) ∣ (-32 : ℤ) - (p : ℤ) := Int.modEq_iff_dvd.mp hmod
  have hdvdZ' : (M : ℤ) ∣ ((p + 32 : ℕ) : ℤ) := by
    have heq : (-32 : ℤ) - (p : ℤ) = -((p + 32 : ℕ) : ℤ) := by push_cast; ring
    rw [heq, dvd_neg] at hdvdZ
    exact hdvdZ
  exact Int.ofNat_dvd.mp hdvdZ'

lemma mem_L_34 (k : ℕ) : 34 ∈ L k := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    cases k with
    | zero => simp [L]
    | succ n => exact List.mem_cons_of_mem _ ih

lemma step_spec {l : List ℕ} (h34 : 34 ∈ l) (hodd : Odd l.headI) (hgt1 : 1 < l.headI) :
    (∃ p, p.Prime ∧ step l = p + 32) ∧
      step l ∉ l ∧
      1 < Nat.gcd (step l) l.headI ∧
      Odd (step l) ∧
      35 ≤ step l ∧
      ∀ m : ℕ, (∃ p, p.Prime ∧ m = p + 32) → m ∉ l → 1 < Nat.gcd m l.headI → step l ≤ m := by
  let S : Set ℕ := {m : ℕ | (∃ p, p.Prime ∧ m = p + 32) ∧ m ∉ l ∧ 1 < Nat.gcd m l.headI}
  have hne : S.Nonempty := by
    let q : ℕ := l.headI.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ l.headI := Nat.minFac_dvd l.headI
    have hq_odd : Odd q := hodd.of_dvd_nat hq_dvd
    obtain ⟨p, hp_gt, hp_prime, hq_p32⟩ := exists_prime_add_32_dvd_gt hq_odd l.sum
    refine ⟨p + 32, ⟨p, hp_prime, rfl⟩, ?_, ?_⟩
    · intro hmem
      have hle : p + 32 ≤ l.sum := List.le_sum_of_mem hmem
      omega
    · have hq_gcd : q ∣ Nat.gcd (p + 32) l.headI := Nat.dvd_gcd hq_p32 hq_dvd
      have hgcd_pos : 0 < Nat.gcd (p + 32) l.headI :=
        Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (by omega))
      exact lt_of_lt_of_le hq_prime.one_lt (Nat.le_of_dvd hgcd_pos hq_gcd)
  have hmem : step l ∈ S := Nat.sInf_mem hne
  rcases hmem with ⟨⟨p, hp, heq⟩, hnotmem, hgcd⟩
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    rw [show 2 + 32 = 34 by norm_num] at heq
    exact hnotmem (heq ▸ h34)
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  have hstep_odd : Odd (step l) := by
    rw [heq]
    obtain ⟨u, rfl⟩ := hp_odd
    exact ⟨u + 16, by ring⟩
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  refine ⟨⟨p, hp, heq⟩, hnotmem, hgcd, hstep_odd, by omega, ?_⟩
  intro m hm1 hm2 hm3
  exact Nat.sInf_le ⟨hm1, hm2, hm3⟩

lemma L_head_props : ∀ k : ℕ,
    (∀ m ∈ L k, ∃ p, p.Prime ∧ m = p + 32) ∧
      (1 ≤ k → Odd (L k).headI ∧ 35 ≤ (L k).headI)
  | 0 => by
    refine ⟨?_, by omega⟩
    intro m hm
    simp only [L, List.mem_singleton] at hm
    exact ⟨2, Nat.prime_two, by omega⟩
  | 1 => by
    refine ⟨?_, ?_⟩
    · intro m hm
      simp [L] at hm
      rcases hm with rfl | rfl
      · exact ⟨3, Nat.prime_three, rfl⟩
      · exact ⟨2, Nat.prime_two, rfl⟩
    · intro _
      refine ⟨⟨17, by norm_num [L]⟩, by simp [L]⟩
  | n + 2 => by
    obtain ⟨ih_mem, ih_head⟩ := L_head_props (n + 1)
    obtain ⟨hodd_prev, hge_prev⟩ := ih_head (by omega)
    obtain ⟨hp_step, _, _, hodd_step, hge_step, _⟩ :=
      step_spec (mem_L_34 (n + 1)) hodd_prev (by omega)
    refine ⟨?_, fun _ => ⟨hodd_step, hge_step⟩⟩
    intro m hm
    simp only [L, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact hp_step
    · exact ih_mem m hm'

lemma mem_L_iff_exists_a : ∀ k m : ℕ,
    m ∈ L k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 1 ∧ a i = m
  | 0, m => by
    simp only [L, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      have : i = 1 := by omega
      subst this
      rfl
  | 1, m => by
    simp [L]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨1, by omega, by omega, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      have hi : i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl
      · right; rfl
      · left; rfl
  | n + 2, m => by
    simp only [L, List.mem_cons, mem_L_iff_exists_a (n + 1)]
    constructor
    · rintro (rfl | ⟨i, hi1, hi2, rfl⟩)
      · exact ⟨n + 3, by omega, by omega, rfl⟩
      · exact ⟨i, hi1, by omega, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      rcases eq_or_lt_of_le hi2 with rfl | hlt
      · left; rfl
      · right; exact ⟨i, hi1, by omega, rfl⟩

lemma a_mem_L_self {n : ℕ} (hn : 1 ≤ n) : a n ∈ L (n - 1) :=
  (mem_L_iff_exists_a (n - 1) (a n)).mpr ⟨n, hn, by omega, rfl⟩

lemma a_prime_sub_32 {n : ℕ} (hn : 1 ≤ n) : ∃ p, p.Prime ∧ a n = p + 32 :=
  (L_head_props (n - 1)).1 (a n) (a_mem_L_self hn)

lemma a_odd_and_ge_35 {n : ℕ} (hn : 2 ≤ n) : Odd (a n) ∧ 35 ≤ a n :=
  (L_head_props (n - 1)).2 (by omega)

lemma a_succ_eq_step {n : ℕ} (hn : 2 ≤ n) : a (n + 1) = step (L (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp [a, L]

lemma a_step_props {n : ℕ} (hn : 2 ≤ n) :
    a (n + 1) ∉ L (n - 1) ∧
      1 < Nat.gcd (a (n + 1)) (a n) ∧
      ∀ m : ℕ, (∃ p, p.Prime ∧ m = p + 32) → m ∉ L (n - 1) → 1 < Nat.gcd m (a n) →
        a (n + 1) ≤ m := by
  obtain ⟨hodd, hge⟩ := a_odd_and_ge_35 hn
  rw [a] at hodd hge
  obtain ⟨_, hnot, hgcd, _, _, hle⟩ :=
    step_spec (mem_L_34 (n - 1)) hodd (by omega : 1 < (L (n - 1)).headI)
  rw [← a_succ_eq_step hn] at hnot hgcd hle
  exact ⟨hnot, hgcd, hle⟩

lemma a_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases eq_or_lt_of_le (show 2 ≤ j by omega) with rfl | hj3
  · have hi1 : i = 1 := by omega
    subst hi1
    simp [a, L]
  · have hjm1 : 2 ≤ j - 1 := by omega
    obtain ⟨hnot, _, _⟩ := a_step_props hjm1
    rw [show j - 1 + 1 = j by omega] at hnot
    intro heq
    apply hnot
    rw [← heq, mem_L_iff_exists_a]
    exact ⟨i, hi, by omega, rfl⟩

lemma a_injOn : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (a_ne_of_lt hi hlt heq).elim
  · rfl
  · exact (a_ne_of_lt hj hgt heq.symm).elim

lemma sub_32_injOn : Set.InjOn (fun n => a n - 32) (Set.Ici 1) := by
  intro i hi j hj heq
  dsimp only at heq
  obtain ⟨pi, _, hpi⟩ := a_prime_sub_32 hi
  obtain ⟨pj, _, hpj⟩ := a_prime_sub_32 hj
  apply a_injOn hi hj
  omega

lemma sub_32_mapsTo : Set.MapsTo (fun n => a n - 32) (Set.Ici 1) {p : ℕ | p.Prime} := by
  intro n hn
  obtain ⟨p, hp, heq⟩ := a_prime_sub_32 hn
  change (a n - 32).Prime
  rw [heq, Nat.add_sub_cancel]
  exact hp

/- Section 2: Infection / surjectivity from a single infinitely-occurring prime divisor. -/

lemma used_of_dvd_of_infinite {q : ℕ} (hq : q.Prime)
    (hq_inf : Set.Infinite {n : ℕ | 1 ≤ n ∧ q ∣ a n})
    {p : ℕ} (hp : p.Prime) (hq_dvd : q ∣ p + 32) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = p + 32 := by
  by_contra! hnever
  let S_le : Set ℕ := {k : ℕ | 1 ≤ k ∧ a k ≤ p + 32}
  have hS_fin : S_le.Finite := by
    have himg_sub : a '' S_le ⊆ Set.Iic (p + 32) := by
      rintro _ ⟨k, hk, rfl⟩
      exact hk.2
    exact ((Set.finite_Iic (p + 32)).subset himg_sub).of_finite_image
      (a_injOn.mono fun k hk => hk.1)
  obtain ⟨B, hB⟩ := hS_fin.bddAbove
  obtain ⟨n, hn_mem, hn_gt⟩ := Set.infinite_iff_exists_gt.mp hq_inf (max 2 B)
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 B) hn_gt.le
  have hnB : B < n + 1 := by
    have : B < n := lt_of_le_of_lt (le_max_right 2 B) hn_gt
    omega
  have hgt_an1 : p + 32 < a (n + 1) := by
    by_contra! hle
    have hmem_S : n + 1 ∈ S_le := ⟨by omega, hle⟩
    exact absurd (hB hmem_S) (by omega)
  obtain ⟨_, _, hmin⟩ := a_step_props hn2
  have hnotL : p + 32 ∉ L (n - 1) := by
    rw [mem_L_iff_exists_a]
    rintro ⟨i, hi1, _, heq⟩
    exact hnever i hi1 heq
  have hgcd : 1 < Nat.gcd (p + 32) (a n) := by
    have hd : q ∣ Nat.gcd (p + 32) (a n) := Nat.dvd_gcd hq_dvd hn_mem.2
    have hpos : 0 < Nat.gcd (p + 32) (a n) :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by omega))
    exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos hd)
  have hle_an1 : a (n + 1) ≤ p + 32 := hmin (p + 32) ⟨p, hp, rfl⟩ hnotL hgcd
  omega

theorem bijOn_of_exists_prime_infinite_dvd
    (hex : ∃ r : ℕ, r.Prime ∧ Set.Infinite {n : ℕ | 1 ≤ n ∧ r ∣ a n}) :
    Set.BijOn (fun n => a n - 32) (Set.Ici 1) {p : ℕ | p.Prime} := by
  obtain ⟨r, hr_prime, hr_inf⟩ := hex
  have hr_ne2 : r ≠ 2 := by
    rintro rfl
    have hsub : {n : ℕ | 1 ≤ n ∧ 2 ∣ a n} ⊆ {1} := by
      intro n ⟨hn1, h2dvd⟩
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · simp
      · obtain ⟨hodd, _⟩ := a_odd_and_ge_35 hn2
        rw [Nat.odd_iff] at hodd
        omega
    exact hr_inf ((Set.finite_singleton 1).subset hsub)
  have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
  have hall_odd_inf : ∀ q : ℕ, q.Prime → q ≠ 2 → Set.Infinite {n : ℕ | 1 ≤ n ∧ q ∣ a n} := by
    intro q hq_prime hq_ne2
    rw [Set.infinite_iff_exists_gt]
    intro B
    have hq_odd : Odd q := hq_prime.odd_of_ne_two hq_ne2
    have hqr_odd : Odd (q * r) := hq_odd.mul hr_odd
    obtain ⟨p, hp_gt, hp_prime, hqr_dvd⟩ := exists_prime_add_32_dvd_gt hqr_odd (L B).sum
    have hr_dvd : r ∣ p + 32 := dvd_of_mul_left_dvd hqr_dvd
    obtain ⟨n, hn1, han⟩ := used_of_dvd_of_infinite hr_prime hr_inf hp_prime hr_dvd
    have hn_gt : B < n := by
      by_contra! hle
      have hmemL : a n ∈ L B := (mem_L_iff_exists_a B (a n)).mpr ⟨n, hn1, by omega, rfl⟩
      have hsum_le : a n ≤ (L B).sum := List.le_sum_of_mem hmemL
      omega
    have hq_an : q ∣ a n := by
      rw [han]
      exact dvd_of_mul_right_dvd hqr_dvd
    exact ⟨n, ⟨hn1, hq_an⟩, hn_gt⟩
  refine ⟨sub_32_mapsTo, sub_32_injOn, ?_⟩
  intro p hp
  change p.Prime at hp
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨1, Set.mem_Ici.mpr le_rfl, by simp [a, L]⟩
  by_cases hp3 : p = 3
  · subst hp3
    exact ⟨2, Set.mem_Ici.mpr (by decide), by simp [a, L]⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp32_odd : Odd (p + 32) := by
    obtain ⟨u, rfl⟩ := hp_odd
    exact ⟨u + 16, by ring⟩
  let q : ℕ := (p + 32).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p + 32 := Nat.minFac_dvd (p + 32)
  have hq_odd : Odd q := hp32_odd.of_dvd_nat hq_dvd
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    rw [Nat.odd_iff, hq2] at hq_odd
    omega
  obtain ⟨n, hn1, han⟩ :=
    used_of_dvd_of_infinite hq_prime (hall_odd_inf q hq_prime hq_ne2) hp hq_dvd
  refine ⟨n, Set.mem_Ici.mpr hn1, ?_⟩
  dsimp only
  omega


/- Section 3: hypotheses and main. -/

/-- The prime 3 divides infinitely many terms. -/
def H1 : Prop := ∀ N : ℕ, ∃ n ≥ N, 3 ∣ OMA.S_oeis_a257315.a n

/-- If 3 divides only finitely many terms, some other odd prime divides infinitely many. -/
def H2 : Prop :=
  (∃ N : ℕ, ∀ n ≥ N, ¬ 3 ∣ OMA.S_oeis_a257315.a n) →
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ ∀ N : ℕ, ∃ n ≥ N, q ∣ OMA.S_oeis_a257315.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257315.main := by
  intro h3 hrest
  obtain ⟨q, hq, hi⟩ : ∃ q : ℕ, q.Prime ∧ ∀ N : ℕ, ∃ n ≥ N, q ∣ a n := by
    by_cases hf : ∃ N : ℕ, ∀ n ≥ N, ¬ 3 ∣ a n
    · obtain ⟨q, hq, _, _, hi⟩ := hrest hf
      exact ⟨q, hq, hi⟩
    · exact ⟨3, Nat.prime_three, h3⟩
  apply bijOn_of_exists_prime_infinite_dvd
  refine ⟨q, hq, ?_⟩
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  obtain ⟨n, hn, hd⟩ := hi (N + 1)
  exact ⟨n, ⟨by omega, hd⟩, by omega⟩

end OMA.R_oeis_a257315_R2
