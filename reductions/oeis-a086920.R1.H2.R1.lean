import OMAReductions.R_oeis_a086920_R1

/-!
A prime at a positive multiple of a repetition count also certifies that count:
group consecutive copies into a longer decimal block. Thus the open tail splits
into realizing arbitrarily large prime powers as divisors of successful counts,
and finding a successful common multiple for two coprime successful counts.
-/

namespace OMA.R_oeis_a086920_R1_H2_R1

open OMA.S_oeis_a086920 Finset

private theorem rep_succ (k n : ℕ) :
    repeated k (n+1) = repeated k n + k * 10^((Nat.digits 10 k).length*n) := by
  simp [repeated, sum_range_succ, Nat.mul_add]

private theorem rep_lt (k n : ℕ) : repeated k n < 10^((Nat.digits 10 k).length*n) := by
  have hk := Nat.lt_base_pow_length_digits (m := k) (by decide : 1 < 10)
  induction n with
  | zero => simp [repeated]
  | succ n ih =>
    rw [rep_succ, Nat.mul_succ, pow_add]
    nlinarith [Nat.mul_le_mul_left (10^((Nat.digits 10 k).length*n)) (Nat.succ_le_of_lt hk)]

theorem rep_length (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    (Nat.digits 10 (repeated k t)).length = (Nat.digits 10 k).length*t := by
  apply le_antisymm ((Nat.digits_length_le_iff (by decide) _).mpr (rep_lt k t))
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hk' := Nat.base_pow_length_digits_le 10 k (by decide) hk.ne'
  have low : 10^((Nat.digits 10 k).length*(s+1)) ≤ 10*repeated k (s+1) := by
    rw [Nat.mul_succ,pow_add,rep_succ]
    nlinarith [Nat.mul_le_mul_left (10^((Nat.digits 10 k).length*s)) hk']
  have up := Nat.lt_base_pow_length_digits (m := repeated k (s+1)) (by decide : 1 < 10)
  have hpow : 10^((Nat.digits 10 k).length*(s+1)) <
      10^((Nat.digits 10 (repeated k (s+1))).length+1) := by
    rw [pow_succ]; omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hpow)

private theorem rep_pos {k t : ℕ} (hk : 0 < k) (ht : 0 < t) : 0 < repeated k t := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [rep_succ]; positivity

private theorem rep_add (k m t : ℕ) : repeated k (m+t) =
    repeated k m + 10^((Nat.digits 10 k).length*m) * repeated k t := by
  simp only [repeated, sum_range_add, Nat.mul_add, pow_add, ← mul_sum]
  ring

theorem rep_group (k t n : ℕ) (hk : 0 < k) (ht : 0 < t) :
    repeated (repeated k t) n = repeated k (t*n) := by
  induction n with
  | zero => simp [repeated]
  | succ n ih =>
    rw [rep_succ, ih, rep_length k t hk ht, Nat.mul_succ, rep_add, Nat.mul_assoc]
    ring

theorem positive_iff (n : ℕ) : 0 < a n ↔ ∃ k : ℕ, 0 < k ∧ (followedByOne k n).Prime := by
  let S : Set ℕ := {k | 0 < k ∧ (followedByOne k n).Prime}
  change 0 < sInf S ↔ S.Nonempty
  constructor
  · intro h
    by_contra! he
    rw [he,Nat.sInf_empty] at h
    omega
  · intro h
    exact (Nat.sInf_mem h : sInf S ∈ S).1

theorem positive_of_dvd {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n) (h : 0 < a n) : 0 < a m := by
  obtain ⟨k,hk,hp⟩ := (positive_iff n).mp h
  obtain ⟨t,rfl⟩ := hmn
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  apply (positive_iff m).mpr
  refine ⟨repeated k t,rep_pos hk ht,?_⟩
  simpa only [followedByOne,rep_group k t m hk ht,Nat.mul_comm t m] using hp

/-- Every positive starting count has a period along which its candidate is
a proper divisor of each later candidate for the same block. -/
theorem composite_progression {k c : ℕ} (hk : 0 < k) (hc : 0 < c) :
    ∃ T : ℕ, 0 < T ∧ ∀ u : ℕ, 0 < u → T ∣ u → ¬ (followedByOne k (c+u)).Prime := by
  let B := 10 ^ (Nat.digits 10 k).length
  let q := followedByOne k c
  have hlen : 0 < (Nat.digits 10 k).length :=
    (Nat.lt_digits_length_iff (by decide) k).mpr (by simp; omega)
  have hB : 1 < B := one_lt_pow₀ (by decide : 1 < 10) hlen.ne'
  have hq : 1 < q := by
    dsimp [q,followedByOne]
    have := rep_pos hk hc
    omega
  have hcopq : B.Coprime q := by
    apply Nat.Coprime.pow_left
    dsimp [q,followedByOne]
    rw [Nat.add_comm, Nat.coprime_add_mul_left_right]
    simp
  have hcopB : B.Coprime (B-1) := by
    change Nat.gcd B (B-1) = 1
    nth_rw 1 [show B = 1+(B-1) by omega]
    simp
  have hcop := Nat.Coprime.mul_right hcopq hcopB
  refine ⟨(q*(B-1)).totient,Nat.totient_pos.mpr (Nat.mul_pos (by omega) (by omega)),?_⟩
  intro u hu hd
  obtain ⟨j,hj⟩ := hd
  have hpow : B^u ≡ 1 [MOD q*(B-1)] := by
    rw [hj,pow_mul]
    simpa using (Nat.ModEq.pow_totient hcop).pow j
  have hdvd := hpow.symm.dvd'
  rw [← geom_sum_mul_of_one_le hB.le] at hdvd
  have hs := (Nat.mul_dvd_mul_iff_right (by omega : 0 < B-1)).mp hdvd
  have hrep : q ∣ repeated k u := by
    simpa only [repeated,B,pow_mul] using dvd_mul_of_dvd_right hs k
  have hdiv : q ∣ followedByOne k (c+u) := by
    have eq : followedByOne k (c+u) =
        q + (10 * 10^((Nat.digits 10 k).length*c))*repeated k u := by
      dsimp [q,followedByOne]
      rw [rep_add];ring
    rw [eq]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_right hrep _)
  have hlt : q < followedByOne k (c+u) := by
    dsimp [q,followedByOne]
    rw [rep_add]
    have : 0 < 10^((Nat.digits 10 k).length*c) * repeated k u := Nat.mul_pos (by positivity) (rep_pos hk hu)
    omega
  intro hp
  exact (hp.eq_one_or_self_of_dvd q hdiv).elim (by omega) (by omega)

/-- In every progression of multiples of c, arbitrarily large counts defeat
every block up to K simultaneously. -/
theorem avoid_bounded_blocks (c K : ℕ) (hc : 0 < c) :
    ∃ T : ℕ, 0 < T ∧ ∀ j : ℕ, 0 < j →
      ∀ k : ℕ, 0 < k → k ≤ K → ¬ (followedByOne k (c*(1+T*j))).Prime := by
  choose t ht using fun i : ℕ => composite_progression (k := i+1) (by omega) hc
  let T := ∏ i ∈ range K, t i
  refine ⟨T,Finset.prod_pos (fun i _ => (ht i).1),?_⟩
  intro j hj k hk hK
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hdiv : t i ∣ T := Finset.dvd_prod_of_mem t (Finset.mem_range.mpr (by omega))
  rw [Nat.mul_add,Nat.mul_one]
  apply (ht i).2
  · have hT : 0 < T := Finset.prod_pos (fun i _ => (ht i).1)
    positivity
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv _) _

/-- A multiple of any positive sieve modulus, used as the decimal block,
produces a candidate coprime to the entire modulus. -/
theorem candidate_coprime (n M t : ℕ) : M.Coprime (followedByOne (M*t) n) := by
  unfold followedByOne repeated
  rw [show 10 * (M*t * ∑ i ∈ range n, 10 ^ ((Nat.digits 10 (M*t)).length*i)) + 1 =
      1 + M*(10*t* ∑ i ∈ range n, 10 ^ ((Nat.digits 10 (M*t)).length*i)) by ring]
  rw [Nat.coprime_add_mul_left_right]
  simp

/-- At 421, 841, 1261, and every subsequent count congruent to 1 modulo
420, all nine single-digit blocks produce composite numbers. -/
theorem single_digit_obstruction {k j : ℕ} (hk : 0 < k) (hk' : k < 10) (hj : 0 < j) :
    ¬ (followedByOne k (1+420*j)).Prime := by
  let M : ℕ := 1271585931 -- 3 * 7 * 11 * 31 * 41 * 61 * 71
  let q := M.gcd (10*k+1)
  have hq : 1 < q := by
    dsimp [q,M]
    interval_cases k <;> decide
  have hlen : (Nat.digits 10 k).length = 1 := by
    apply le_antisymm ((Nat.digits_length_le_iff (by decide) _).mpr (by simpa using hk'))
    apply (Nat.lt_digits_length_iff (k := 0) (by decide) _).mpr
    simpa using (show 1 ≤ k by omega)
  have hpow : 10^(420*j) ≡ 1 [MOD M*9] := by
    rw [pow_mul]
    have base : 10^420 ≡ 1 [MOD M*9] := by decide +kernel
    simpa only [one_pow] using base.pow j
  have hs := hpow.symm.dvd'
  rw [← geom_sum_mul_of_one_le (by decide : 1 ≤ 10)] at hs
  have hgeom : M ∣ ∑ i ∈ range (420*j), 10^i :=
    (Nat.mul_dvd_mul_iff_right (by decide : 0 < 9)).mp hs
  have hrep : q ∣ repeated k (420*j) := by
    simpa only [repeated,hlen,one_mul] using
      dvd_mul_of_dvd_right ((Nat.gcd_dvd_left M (10*k+1)).trans hgeom) k
  have eq : followedByOne k (1+420*j) = 10*k+1 + 100*repeated k (420*j) := by
    unfold followedByOne
    rw [rep_add]
    simp [repeated,hlen]
    ring
  have hd : q ∣ 10*k+1 := Nat.gcd_dvd_right _ _
  have hle := Nat.le_of_dvd (by positivity) hd
  have hpos := rep_pos hk (show 0 < 420*j by positivity)
  rw [eq]
  intro hp
  have hdiv := dvd_add hd (dvd_mul_of_dvd_right hrep 100)
  exact (hp.eq_one_or_self_of_dvd q hdiv).elim (by omega) (by omega)

/-- If the conjecture holds, the least witnesses on multiples of any c are
unbounded: choose a successful count in a progression avoiding small blocks. -/
theorem large_witness_on_multiples (h : OMA.R_oeis_a086920_R1.H2) (c K : ℕ) (hc : 0 < c) :
    ∃ n : ℕ, 7 < n ∧ c ∣ n ∧ K < a n := by
  obtain ⟨T,hT,avoid⟩ := avoid_bounded_blocks c K hc
  let n := c*(1+T*8)
  have hn : 7 < n := by dsimp [n]; nlinarith
  have hg := h n hn
  obtain ⟨w,hw,hp⟩ := (positive_iff n).mp hg
  have hleast : 0 < a n ∧ (followedByOne (a n) n).Prime :=
    Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ (followedByOne k n).Prime}) ⟨w,hw,hp⟩
  refine ⟨n,hn,dvd_mul_right _ _,?_⟩
  by_contra! hle
  exact avoid 8 (by decide) (a n) hg hle hleast.2

/-- Every prime power divides some successful positive repetition count. -/
def H1 : Prop := ∀ p j : ℕ, p.Prime →
  ∃ n : ℕ, 0 < n ∧ p^j ∣ n ∧ 0 < a n

/-- Two coprime successful counts greater than one admit a successful common multiple.
Only products greater than seven require an amalgamation. -/
def H2 : Prop := ∀ r s : ℕ, 1 < r → 1 < s → 7 < r*s → r.Coprime s →
  0 < a r → 0 < a s → ∃ n : ℕ, 0 < n ∧ r ∣ n ∧ s ∣ n ∧ 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a086920_R1.H2 := by
  intro h1 h2 n hn
  have allpos (m : ℕ) (hm : 0 < m) : 0 < a m := by
    induction m using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p j hp =>
      obtain ⟨N,hN,hd,hgood⟩ := h1 p j hp
      exact positive_of_dvd hN hd hgood
    | coprime r s hr hs hc ihr ihs =>
      by_cases h : 7 < r*s
      · obtain ⟨N,hN,dr,ds,hgood⟩ := h2 r s hr hs h hc (ihr (by omega)) (ihs (by omega))
        exact positive_of_dvd hN (hc.mul_dvd_of_dvd_of_dvd dr ds) hgood
      · have eq : r*s=6 := by
          have hr' : r ≤ 3 := by nlinarith
          have hs' : s ≤ 3 := by nlinarith
          interval_cases r <;> interval_cases s <;> norm_num at *
        rw [eq]
        apply (positive_iff 6).mpr
        exact ⟨3, by decide, by change Nat.Prime 3333331; norm_num⟩
  exact allpos n (by omega)

/-- Both hypotheses are also necessary for the open tail. -/
theorem necessary (h : OMA.R_oeis_a086920_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro p j hp
    obtain ⟨n,hn,hd,hK⟩ := large_witness_on_multiples h (p^j) 0 (pow_pos hp.pos _)
    exact ⟨n,by omega,hd,hK⟩
  · intro r s _ _ hrs _ _ _
    exact ⟨r*s,by omega,dvd_mul_right _ _,dvd_mul_left _ _,h _ hrs⟩

end OMA.R_oeis_a086920_R1_H2_R1
