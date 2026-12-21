import OMAReductions.R_oeis_a007504_R1

-- Reduction oeis-a007504.R1.H3.R1 of step oeis-a007504.R1.H3
-- Credit: @NotAnonymous33

namespace OMA.R_oeis_a007504_R1_H3_R1

open OMA.S_oeis_a007504 (a)
open Finset

/- For n = a(m)+r, a candidate k has n-a(k) = b*t with b good and
2 ≤ t ≤ b². Thus b is a proper divisor at least as large as the cube root.
If this fails the divisor inequalities, stripping small prime factors
leaves a single prime obstruction. Count indices, never factorizations.
H1 asks for finite product certificates. H2 and H3 concern different sets
and use a common threshold, tested numerically through n = 50000000. -/

def H1 : Prop :=
  let G := fun q : ℕ => 0 < q ∧
    ∀ d ∈ q.divisors, d ≤ 1 + ∑ e ∈ q.divisors.filter (fun e => e < d), e
  ∀ m r : ℕ, 0 < m → m < 1024 → r < Nat.nth Nat.Prime m → 13392 < a m + r → ¬ G r →
    ∃ k ∈ Set.Ico 1 m, ∃ b t : ℕ, a m + r - a k = b*t ∧ G b ∧
      2 ≤ t ∧ t ≤ 1 + ∑ e ∈ b.divisors, e

def H2 : Prop :=
  let G := fun q : ℕ => 0 < q ∧
    ∀ d ∈ q.divisors, d ≤ 1 + ∑ e ∈ q.divisors.filter (fun e => e < d), e
  ∀ m r : ℕ, 1024 ≤ m → r < Nat.nth Nat.Prime m → 13392 < a m + r → ¬ G r →
    m / (Nat.log 2 m + 3) <
      {k ∈ Set.Ico 1 m | ∃ b t : ℕ, a m + r - a k = b*t ∧ G b ∧
        2 ≤ t ∧ t ≤ b^2}.ncard

def H3 : Prop :=
  let G := fun q : ℕ => 0 < q ∧
    ∀ d ∈ q.divisors, d ≤ 1 + ∑ e ∈ q.divisors.filter (fun e => e < d), e
  ∀ m r : ℕ, 1024 ≤ m → r < Nat.nth Nat.Prime m → 13392 < a m + r → ¬ G r →
    {k ∈ Set.Ico 1 m | ∃ c p : ℕ, a m + r - a k = c*p ∧ G c ∧ p.Prime ∧
      (1 + ∑ e ∈ c.divisors, e) < p ∧ p ≤ c^2}.ncard ≤ m / (Nat.log 2 m + 3)

-- Direct version of Margenstern's multiplication lemma for divisor bounds.
-- For the related subset-sum proofs see LTS Wiki declarations 1025021, 1049660.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a209312.R1.H2.R2.lean#L80-L118 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a373616.R2.lean#L111-L142 (via LTS Wiki)
theorem prefix_bound {b c : ℕ} (hb : (0 < b ∧ ∀ d ∈ b.divisors, d ≤ 1 + ∑ e ∈ b.divisors.filter (fun e => e < d), e)) (hc : c ≤ 1 + ∑ e ∈ b.divisors, e) :
    c ≤ 1 + ∑ e ∈ b.divisors.filter (fun e => e < c), e := by
  let S := b.divisors.filter (fun e => c ≤ e)
  by_cases hs : S.Nonempty
  · have hd := min'_mem S hs
    obtain ⟨hdb, hcd⟩ := mem_filter.mp hd
    refine hcd.trans ((hb.2 _ hdb).trans (Nat.add_le_add_left ?_ 1))
    apply sum_le_sum_of_subset
    intro e he
    obtain ⟨heb, hed⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨heb, lt_of_not_ge fun hce =>
      hed.not_ge (min'_le S e (mem_filter.mpr ⟨heb, hce⟩))⟩
  · have heq : b.divisors.filter (fun e => e < c) = b.divisors :=
      filter_true_of_mem fun e he => lt_of_not_ge fun hce =>
        hs ⟨e, mem_filter.mpr ⟨he, hce⟩⟩
    rwa [heq]

theorem extend {b t : ℕ} (hb : (0 < b ∧ ∀ d ∈ b.divisors, d ≤ 1 + ∑ e ∈ b.divisors.filter (fun e => e < d), e)) (ht : 0 < t)
    (hbound : t ≤ 1 + ∑ e ∈ b.divisors, e) : (0 < (b * t) ∧ ∀ d ∈ (b * t).divisors, d ≤ 1 + ∑ e ∈ (b * t).divisors.filter (fun e => e < d), e) := by
  have hbt := Nat.mul_pos hb.1 ht
  refine ⟨hbt, ?_⟩
  intro d hd
  obtain ⟨x,c,hx,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
  have hx' := Nat.mem_divisors.mpr ⟨hx, hb.1.ne'⟩
  have px := Nat.pos_of_mem_divisors hx'
  have pc := Nat.pos_of_dvd_of_pos hc ht
  let A := b.divisors.filter (fun e => e < c)
  let B := b.divisors.filter (fun e => e < x)
  have hsub : A ∪ B.image (· * c) ⊆ (b*t).divisors.filter (fun e => e < x*c) := by
    intro e he
    rcases mem_union.mp he with ha | h
    · obtain ⟨hm, hlt⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hm).mul_right t, hbt.ne'⟩,
        hlt.trans_le (Nat.le_mul_of_pos_left c px)⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨hm,hlt⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hm) hc, hbt.ne'⟩,
        Nat.mul_lt_mul_of_pos_right hlt pc⟩
  have hdj : Disjoint A (B.image (· * c)) := by
    rw [disjoint_left]
    intro e ha he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp ha).2.not_ge (Nat.le_mul_of_pos_left c
      (Nat.pos_of_mem_divisors (mem_filter.mp hy).1))
  have hsum := sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  rw [sum_union hdj, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right pc h),
    ← sum_mul] at hsum
  have ha : c ≤ 1 + ∑ e ∈ A, e := prefix_bound hb ((Nat.le_of_dvd ht hc).trans hbound)
  have hb' : x ≤ 1 + ∑ e ∈ B, e := hb.2 x hx'
  have hxc := Nat.mul_le_mul_right c hb'
  rw [add_mul, one_mul] at hxc
  omega


theorem obstruction {b t : ℕ} (hb : (0 < b ∧ ∀ d ∈ b.divisors, d ≤ 1 + ∑ e ∈ b.divisors.filter (fun e => e < d), e)) (ht : 0 < t) (hs : t ≤ b ^ 2)
    (hfail : ¬ (0 < (b*t) ∧ ∀ d ∈ (b*t).divisors, d ≤ 1 + ∑ e ∈ (b*t).divisors.filter (fun e => e < d), e)) :
    ∃ c p : ℕ, b*t = c*p ∧ (0 < c ∧ ∀ d ∈ c.divisors, d ≤ 1 + ∑ e ∈ c.divisors.filter (fun e => e < d), e) ∧ p.Prime ∧ (1 + ∑ e ∈ c.divisors, e) < p ∧ p ≤ c ^ 2 := by
  induction t using Nat.strong_induction_on generalizing b with
  | h t ih =>
    have hbig : (1 + ∑ e ∈ b.divisors, e) < t :=
      lt_of_not_ge fun h => hfail (extend hb ht h)
    by_cases hp : t.Prime
    · exact ⟨b,t,rfl,hb,hp,hbig,hs⟩
    have ht1 : t ≠ 1 := by omega
    have hl : t.minFac ≤ b := by
      have h := (Nat.minFac_sq_le_self ht hp).trans hs
      exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h
    have hbσ : b ≤ ∑ e ∈ b.divisors, e :=
      single_le_sum (f := fun x : ℕ => x) (fun x _ => Nat.zero_le x)
        (Nat.mem_divisors.mpr ⟨dvd_refl _, hb.1.ne'⟩)
    have hmf := Nat.minFac_prime ht1
    have hnew := extend hb hmf.pos (hl.trans (by omega))
    obtain ⟨u, hu⟩ := Nat.minFac_dvd t
    have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ ht : 0 < t.minFac * u)
    have hut : u < t := by
      calc
        u = 1*u := (one_mul _).symm
        _ < t.minFac*u := Nat.mul_lt_mul_of_pos_right hmf.one_lt hu0
        _ = t := hu.symm
    have hu2 : u ≤ (b*t.minFac)^2 :=
      (hut.le.trans hs).trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hmf.pos) 2)
    have heq : b*t = b*t.minFac*u := by rw [mul_assoc, ← hu]
    rw [heq] at hfail ⊢
    exact ih u hut hnew hu0 hu2 hfail


theorem main : H1 → H2 → H3 → OMA.R_oeis_a007504_R1.H3 := by
  intro hsmall hmany hfew m r hm hr hn
  dsimp only
  intro hbad
  by_cases h : m < 1024
  · obtain ⟨k,hk,b,t,heq,hb,ht,ht'⟩ := hsmall m r hm h hr hn hbad
    refine ⟨k,hk,?_⟩
    rw [heq]
    exact extend hb (by omega) ht'
  have hm' := le_of_not_gt h
  have hlt := hmany m r hm' hr hn hbad
  have hle := hfew m r hm' hr hn hbad
  by_contra hnone
  apply (hle.trans_lt hlt).not_ge
  refine Set.ncard_le_ncard ?_ ?_
  · rintro k ⟨hk,b,t,heq,hb,ht,ht'⟩
    refine ⟨hk,?_⟩
    rw [heq]
    refine obstruction hb (by omega) ht' ?_
    intro hg
    apply hnone
    refine ⟨k,hk,?_⟩
    rw [heq]
    exact hg
  · exact (Set.finite_Ico 1 m).subset (fun _ hk => hk.1)

end OMA.R_oeis_a007504_R1_H3_R1
