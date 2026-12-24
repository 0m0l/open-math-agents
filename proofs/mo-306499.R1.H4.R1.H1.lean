import OMAReductions.R_mo_306499_R1_H4_R1

/-! Over one full period, the difference of two prime multiplicities scales
by the same ratio. If the ratio has a denominator, the difference must
have arbitrarily large multiplicity at a prime dividing that denominator. -/
open Finset Function Filter

private lemma period_product (g s d : ℕ → ℕ)
    (h : ∀ i, g i * d (i + 1) = s i * d i) (j t : ℕ) :
    (∏ i ∈ range t, g (j + i)) * d (j + t) =
      (∏ i ∈ range t, s (j + i)) * d j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ, prod_range_succ, mul_assoc, ← Nat.add_assoc, h,
      mul_left_comm _ (s (j + t)), ih, mul_left_comm, ← mul_assoc]

private lemma no_denominator (P Q : ℕ) (d : ℕ → ℕ) (hP : P ≠ 0)
    (h : ∀ i, P * d (i + 1) = Q * d i) (nd : ¬ P ∣ Q) :
    d 0 = 0 := by
  by_contra h0
  have hQ : Q ≠ 0 := fun he => nd (he ▸ dvd_zero _)
  have hex : ∃ p : ℕ, Q.factorization p < P.factorization p := by
    by_contra! hn
    exact nd ((Nat.factorization_le_iff_dvd hP hQ).1 hn)
  obtain ⟨p, hp⟩ := hex
  have hpow (i : ℕ) : P ^ i * d i = Q ^ i * d 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ, mul_assoc, h, mul_left_comm _ Q, ih, ← mul_assoc, mul_comm Q]
  have hpos (i : ℕ) : d i ≠ 0 := by
    intro hz
    have he := hpow i
    rw [hz, mul_zero] at he
    exact (mul_ne_zero (pow_ne_zero i hQ) h0) he.symm
  have heq (i : ℕ) :
      i * P.factorization p + (d i).factorization p =
      i * Q.factorization p + (d 0).factorization p := by
    have he := congrArg (fun x : ℕ => x.factorization p) (hpow i)
    simpa [Nat.factorization_mul (pow_ne_zero i hP) (hpos i),
      Nat.factorization_mul (pow_ne_zero i hQ) h0, Nat.factorization_pow] using he
  let i := (d 0).factorization p + 1
  have hlt := Nat.mul_le_mul_left i (Nat.succ_le_of_lt hp)
  rw [Nat.mul_succ] at hlt
  have := heq i
  dsimp only [i] at *
  omega

private lemma factorization_step {a g q : ℕ} (ha : g < a) (ha1 : 1 < a) (hg : g ≠ 0) :
    (∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x).factorization q =
      (∏ x ∈ g.divisors, x).factorization q +
        (∑ i ∈ g.properDivisors, i) * a.factorization q := by
  classical
  have hd : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    apply disjoint_left.mpr
    intro x hxd hxi
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hxi
    have hi1 : 1 ≤ i := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hi).1 (Nat.pos_of_ne_zero hg)
    have hleft : a ^ i ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero hg) (Nat.mem_divisors.mp hxd).1
    have hright := Nat.pow_le_pow_right (show 0 < a by omega) hi1
    rw [pow_one] at hright
    omega
  have hinj : Set.InjOn (fun e : ℕ => a ^ e) (g.properDivisors : Set ℕ) :=
    (pow_right_strictMono₀ ha1).injective.injOn
  have hprod : (∏ x ∈ g.divisors, x) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    exact (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx).1 (Nat.pos_of_ne_zero hg)).ne'
  rw [prod_union hd, prod_image (fun _ hi _ hj he => hinj hi hj he), Finset.prod_pow_eq_pow_sum,
    Nat.factorization_mul hprod (pow_ne_zero _ (by omega)), Nat.factorization_pow]
  rfl

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1.H1 := by
  classical
  intro f hf n hn
  rintro ⟨K, r, g, hr, hperiod, htail, hdvd⟩
  by_contra! hnone
  let orbit : ℕ → ℕ := fun k => f^[k] n
  have hinj : Injective orbit := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (hnone i (j - i) (by omega) (by
        change orbit (i + (j - i)) = orbit i
        rw [Nat.add_sub_of_le h.le]
        exact hij.symm))
    · exact h
    · exact False.elim (hnone j (i - j) (by omega) (by
        change orbit (j + (i - j)) = orbit j
        rwa [Nat.add_sub_of_le h.le]))
  have hper : Function.Periodic g r := hperiod
  let B := (range r).sup g
  have hB (i : ℕ) : g i ≤ B := by
    have hm := hper.nat_mul (i / r) (i % r)
    change g (i % r + (i / r) * r) = g (i % r) at hm
    rw [Nat.add_comm, Nat.mul_comm (i / r) r, Nat.div_add_mod] at hm
    rw [hm]
    exact Finset.le_sup (f := g) (mem_range.mpr (Nat.mod_lt i hr))
  obtain ⟨S, hlarge⟩ := Filter.eventually_atTop.mp
    (hinj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop (B ^ B)))
  let J := (K + S + 1) * r
  have hJ : K + S + 1 ≤ J := Nat.le_mul_of_pos_right _ hr
  have hperiodJ (i : ℕ) : g (J + i) = g i := by
    rw [Nat.add_comm]
    exact hper.nat_mul (K + S + 1) i
  choose a ha he using fun i : ℕ => htail (J + i) (by omega)
  have hrep (i : ℕ) : orbit (J + i) = a i ^ g i := by
    rw [← hperiodJ i]
    exact he i
  have ha1 (i : ℕ) : 1 < a i := by
    by_contra! h
    interval_cases hval : a i
    · exact (by decide : (2 : ℕ) ≠ 1) (ha i 0 2 (by simp [hval]))
    · exact (by decide : (2 : ℕ) ≠ 1) (ha i 1 2 (by simp [hval]))
  have hsmall (i : ℕ) : B < a i := by
    by_contra! h
    have hBpos : 0 < B := by have := ha1 i; omega
    have hle := (Nat.pow_le_pow_left h (g i)).trans (Nat.pow_le_pow_right hBpos (hB i))
    exact (not_le_of_gt (hlarge (J+i) (by omega))) ((hrep i).symm ▸ hle)
  have hg (i : ℕ) : g i ≠ 0 := by
    intro hz
    have hnow : orbit (J + i) = 1 := by rw [hrep, hz, pow_zero]
    have hfix : f 1 = 1 := by simpa using hf (a i) 0 (ha i)
    exact hnone (J + i) 1 (by decide) (by
      rw [Function.iterate_succ_apply']; change f (orbit (J+i)) = orbit (J+i)
      rw [hnow, hfix])
  have heq : orbit J = orbit (J + r) := by
    have hpos (i : ℕ) : orbit (J + i) ≠ 0 := by
      rw [hrep]
      exact pow_ne_zero _ (by have := ha1 i; omega)
    apply Nat.eq_of_factorization_eq (by simpa using hpos 0) (hpos r)
    intro q
    let u (i : ℕ) := (orbit (J + i)).factorization q
    let s (i : ℕ) := ∑ e ∈ (g i).properDivisors, e
    let c (i : ℕ) := (∏ x ∈ (g i).divisors, x).factorization q
    have hu (i : ℕ) : g i * u (i+1) = g i * c i + s i * u i := by
      have heq : orbit (J + (i + 1)) = f (a i ^ g i) := by
        unfold orbit
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        exact congrArg f (hrep i)
      have hcur : u i = g i * (a i).factorization q := by
        unfold u
        rw [hrep, Nat.factorization_pow]
        rfl
      have hnext : u (i+1) = c i + s i * (a i).factorization q := by
        unfold u
        rw [heq, hf _ _ (ha i)]
        exact factorization_step ((hB i).trans_lt (hsmall i)) (ha1 i) (hg i)
      rw [hnext, hcur]
      ring
    let d (i : ℕ) := ((u (i + r) : ℤ) - u i).natAbs
    have hds (i : ℕ) : g i * d (i + 1) = s i * d i := by
      have hleft : (g i : ℤ) * u ((i + r) + 1) =
          (g i : ℤ) * c i + (s i : ℤ) * u (i + r) := by
        have h' := hu (i + r)
        have hs : s (i+r) = s i := by simp only [s, hperiod]
        have hc : c (i+r) = c i := by simp only [c, hperiod]
        rw [hperiod, hc, hs] at h'
        exact_mod_cast h'
      have hright : (g i : ℤ) * u (i+1) = (g i : ℤ) * c i + (s i : ℤ) * u i := by
        exact_mod_cast hu i
      have hdiff : (g i : ℤ) * (u (i+1+r) - u (i+1)) =
          (s i : ℤ) * (u (i+r) - u i) := by
        rw [show i+1+r = i+r+1 by omega, mul_sub, mul_sub, hleft, hright]
        ring
      simpa [d, Int.natAbs_mul] using congrArg Int.natAbs hdiff
    let P := ∏ i ∈ range r, g i
    let Q := ∏ i ∈ range r, s i
    have hblocks (j : ℕ) : P * d ((j + 1) * r) = Q * d (j * r) := by
      have hgJ (i : ℕ) : g (j*r+i) = g i := by rw [Nat.add_comm]; exact hper.nat_mul j i
      have hsJ (i : ℕ) : s (j*r+i) = s i := by simp only [s, hgJ]
      simpa only [hgJ, hsJ, Nat.add_mul, one_mul] using period_product g s d hds (j*r) r
    have hz := no_denominator P Q (fun j => d (j * r))
      (Finset.prod_ne_zero_iff.mpr fun i _ => hg i) hblocks hdvd
    have hu0 : u r = u 0 := by
      change ((u (0 * r + r) : ℤ) - u (0 * r)).natAbs = 0 at hz
      simp only [zero_mul, zero_add, Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj] at hz
      exact hz
    simpa [u] using hu0.symm
  exact hnone J r hr heq.symm
