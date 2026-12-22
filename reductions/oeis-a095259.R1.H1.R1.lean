import OMAReductions.R_oeis_a095259_R1

/-!
# Density of multiples in the greedy divisor sequence A095258

Write T for 2 plus the current prefix sum, d for the next term and
q = T/d. For d = b*x, either q or q+1 divisible by p gives an
endpoint T or T+d divisible by b*p*x. The argument counts x by
value, regardless of how long it takes d to occur.

Take g = gcd(M,x) for a fixed M. Outside a set of small density,
g is large. Then b*p*(x/g) beats d. At the right endpoint it can
lose to a smaller next term, but distinct next terms give a uniform
bound on these losses. Each successful multiplier has at most M
preimages. This propagates positive upper density from the endpoint
sample for b to represented multipliers for b*p.

H1 and H2 are open estimates. For p = 2, H1 alone suffices.
The cofactor observations in notes #2556916 and #2556920 by
@brennanmceachran motivated the use of earlier divisors.

Sources https://oeis.org/A095258 and https://oeis.org/A095259
-/

namespace OMA.R_oeis_a095259_R1_H1_R1

open Finset OMA.S_oeis_a095259
open scoped Classical

/-- Positive upper density by value. No bound on the index of a
represented value is required. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, ∃ X ≥ N,
    X ≤ C * #{x ∈ range X | ∃ i, a095258 (i+1) = x}

/-- A relative lower bound on two quotient classes for odd primes.
The additive constant allows small or empty samples. -/
def H2 : Prop :=
  ∀ p r : ℕ, p.Prime → 2 < p → ∃ C : ℕ, ∀ X : ℕ,
    #{x ∈ range X | ∃ i, a095258 (i+1) = p^r * x} ≤
      C * (1 + #{x ∈ range X | ∃ i, a095258 (i+1) = p^r * x ∧
        (p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) ∨
         p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) + 1)})

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/229fe4201f97b50aa7bf739a50f1b02398e0ff14/reductions/oeis-a095259.R1.lean#L25-L43
-- Adapted from the private greedy lemma of R1, using desk note #504455.
lemma chosen (i : ℕ) :
    let d := a095258 (i+1)
    let T := 2 + (prefixA095258 i).sum
    0 < d ∧ d ∣ T ∧ ∀ z, 0 < z → z ∣ T → z ≤ d → ∃ j, a095258 (j+1) = z := by
  cases i with
  | zero =>
    refine ⟨by decide, by decide, ?_⟩
    intro z hz _ h
    change z ≤ 1 at h
    exact ⟨0, show 1 = z by omega⟩
  | succ i =>
    let L := prefixA095258 (i+1)
    let S := {d : ℕ | 1 ≤ d ∧ d ∉ L ∧ d ∣ 2 + L.sum}
    have ne : S.Nonempty := by
      refine ⟨2 + L.sum, by omega, ?_, dvd_rfl⟩
      intro h
      have := List.le_sum_of_mem h
      omega
    have eq : a095258 (i+1+1) = sInf S := by simp [a095258, prefixA095258, S, L]
    obtain ⟨hp, _, hd⟩ := Nat.sInf_mem ne
    dsimp only
    rw [eq]
    refine ⟨hp, hd, ?_⟩
    intro z hz hdiv hle
    by_cases h : z ∈ L
    · obtain ⟨j, _, e⟩ := (OMA.R_oeis_a095259_R1.in_prefix (i+1)).mp h
      exact ⟨j, e⟩
    exact ⟨i+1, eq.trans (le_antisymm (Nat.sInf_le (s := S) ⟨hz,h,hdiv⟩) hle)⟩

/-- Divide a represented multiplier by g and insert p. A hit at
the right endpoint can fail only if the following choice is small. -/
lemma lift_or_drop {b p i g u : ℕ} (hp : 0 < p) (hg : p < g)
    (h : a095258 (i+1) = b * (g*u))
    (hit : p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) ∨
           p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) + 1) :
    (∃ j, a095258 (j+1) = b*p*u) ∨ a095258 (i+1+1) < b*p*u := by
  let d := a095258 (i+1)
  let T := 2 + (prefixA095258 i).sum
  obtain ⟨hd, hdT, hmin⟩ := chosen i
  have hpos : 0 < b * (g*u) := h ▸ hd
  have hb := Nat.pos_of_mul_pos_right hpos
  have hu := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hpos)
  have hz : 0 < b*p*u := by positivity
  have divides (q : ℕ) (hq : p ∣ q) : b*p*u ∣ d*q := by
    obtain ⟨k,rfl⟩ := hq
    refine ⟨g*k, ?_⟩
    unfold d
    rw [h]
    ring
  rcases hit with hit | hit
  · have ht := divides (T / d) hit
    rw [Nat.mul_div_cancel' hdT] at ht
    apply Or.inl
    apply hmin _ hz ht
    rw [h, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg.le)
  · by_cases he : a095258 (i+1+1) < b*p*u
    · exact Or.inr he
    apply Or.inl
    apply (chosen (i+1)).2.2 _ hz _ (le_of_not_gt he)
    rw [OMA.R_oeis_a095259_R1.shifted_sum_step]
    exact divides _ hit

/-- A finite sieve with arbitrarily small coprime fraction. Squaring the
factorial gives exact weights φ(Q/j) = φ(Q)/j in the harmonic sum. -/
lemma small_totient (C : ℕ) : ∃ Q : ℕ, 0 < Q ∧ C * Q.totient ≤ Q := by
  let n := ⌊Real.exp (C : ℝ)⌋₊
  have hC : (C : ℚ) ≤ harmonic n := by
    have h := log_le_harmonic_floor (Real.exp (C : ℝ)) (Real.exp_pos _).le
    rw [Real.log_exp] at h
    change (C : ℝ) ≤ (harmonic n : ℝ) at h
    exact_mod_cast h
  let Q := n.factorial * n.factorial
  have pos : 0 < Q := Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos n)
  have fac (j : ℕ) (hj : j ∈ Icc 1 n) : j ∣ n.factorial :=
    Nat.dvd_factorial (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have sub : Icc 1 n ⊆ Q.divisors := by
    intro j hj
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (fac j hj) _, pos.ne'⟩
  have weight (j : ℕ) (hj : j ∈ Icc 1 n) :
      (j : ℚ)⁻¹ * Q.totient = ↑(Q / j).totient := by
    have jpos : 0 < j := (mem_Icc.mp hj).1
    have jdiv := (Nat.mem_divisors.mp (sub hj)).1
    have jsq : j ∣ Q / j := (Nat.dvd_div_iff_mul_dvd jdiv).mpr
      (Nat.mul_dvd_mul (fac j hj) (fac j hj))
    have h := Nat.totient_gcd_mul_totient_mul j (Q / j)
    rw [Nat.gcd_eq_left jsq, Nat.mul_div_cancel' jdiv, mul_assoc] at h
    have he := Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr jpos) h
    rw [inv_mul_eq_div, div_eq_iff (by positivity : (j : ℚ) ≠ 0)]
    exact_mod_cast he
  have bound : (∑ j ∈ Icc 1 n, (Q / j).totient) ≤ Q := by
    calc
      _ ≤ ∑ j ∈ Q.divisors, (Q / j).totient := sum_le_sum_of_subset sub
      _ = Q := (Nat.sum_div_divisors Q Nat.totient).trans (Nat.sum_totient Q)
  refine ⟨Q, pos, ?_⟩
  have hq : (C : ℚ) * Q.totient ≤ (Q : ℚ) := by
    calc
      _ ≤ harmonic n * Q.totient := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = ∑ j ∈ Icc 1 n, (↑(Q / j).totient : ℚ) := by
        rw [harmonic_eq_sum_Icc, sum_mul]
        exact sum_congr rfl weight
      _ ≤ Q := by exact_mod_cast bound
  exact_mod_cast hq

/-- On an interval of length X, most x have a large divisor from
a fixed finite menu. The small gcd case injects into a product. -/
lemma sift (K Q X : ℕ) (hQ : 0 < Q) :
    #{x ∈ range X | Nat.gcd (K.factorial * Q) x ≤ K} ≤
      (K + 1) * (Q.totient * (X / Q + 1)) := by
  let M := K.factorial * Q
  let R := (Ico 0 (0 + X)).filter fun y => Q.Coprime y
  have hm : 0 < M := Nat.mul_pos (Nat.factorial_pos K) hQ
  have sub : {x ∈ range X | Nat.gcd M x ≤ K} ⊆
      ((range (K+1)) ×ˢ R).image (fun z => z.1 * z.2) := by
    intro x hx
    obtain ⟨hx, hk⟩ := mem_filter.mp hx
    let g := Nat.gcd M x
    have hg : 0 < g := Nat.gcd_pos_of_pos_left x hm
    have hdiv : Q ∣ M / g := (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left M x)).mpr
      (Nat.mul_dvd_mul (Nat.dvd_factorial hg hk) dvd_rfl)
    have hc : Q.Coprime (x / g) :=
      Nat.Coprime.of_dvd_left hdiv (Nat.coprime_div_gcd_div_gcd hg)
    refine mem_image.mpr ⟨(g,x/g), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),
      mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, ?_⟩, hc⟩⟩, Nat.mul_div_cancel' (Nat.gcd_dvd_right M x)⟩
    simpa only [zero_add] using lt_of_le_of_lt (Nat.div_le_self x g) (mem_range.mp hx)
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left _ (Nat.Ico_filter_coprime_le 0 X hQ.ne')

/-- Count by the multiplier x with d = bx. Use the small gcd set,
the image of already represented multipliers at level bp, and the
predecessors of small next terms. The last map uses the true inverse
on terms and requires no surjectivity. -/
lemma endpoint_bound (b p D Q X : ℕ) (hb : 0 < b) (hp : 0 < p)
    (hD : 0 < D) (hQ : 0 < Q) :
    let K := D * (b*p)
    let M := K.factorial * Q;
    #{x ∈ range X | ∃ i, a095258 (i+1) = b*x ∧
      (p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) ∨
       p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) + 1)} ≤
      (K+1) * (Q.totient * (X/Q+1)) +
      (M+1) * #{x ∈ range X | ∃ i, a095258 (i+1) = b*p*x} + (X/D+1) := by
  intro K M
  let A := {x ∈ range X | Nat.gcd M x ≤ K}
  let B := {x ∈ range X | ∃ i, a095258 (i+1) = b*p*x}
  let U := ((range (M+1)) ×ˢ B).image fun z => z.1*z.2
  let V := (range (X/D+1)).image fun e => a095258 (a e - 1) / b
  have hm : 0 < M := Nat.mul_pos (Nat.factorial_pos K) hQ
  have hpk : p ≤ K := (Nat.le_mul_of_pos_left p hb).trans (Nat.le_mul_of_pos_left _ hD)
  have hA : A.card ≤ (K+1) * (Q.totient * (X/Q+1)) := sift K Q X hQ
  have hU : U.card ≤ (M+1) * B.card := by
    apply card_image_le.trans
    rw [card_product, card_range]
  have hV : V.card ≤ X/D+1 := card_image_le.trans (card_range _).le
  refine le_trans (b := ((A ∪ U) ∪ V).card) (card_le_card ?_)
    ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hA hU)) hV))
  intro x hx
  obtain ⟨hx, i, hi, hit⟩ := mem_filter.mp hx
  let g := Nat.gcd M x
  let u := x/g
  have e : g*u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right M x)
  by_cases hg : g ≤ K
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, hg⟩))
  have big : K < g := Nat.lt_of_not_le hg
  have huu := lt_of_le_of_lt (Nat.div_le_self x g) (mem_range.mp hx)
  have hd : a095258 (i+1) = b*(g*u) := by rw [e, hi]
  rcases lift_or_drop hp (hpk.trans_lt big) hd hit with prev | small
  · have gm : g ≤ M := Nat.le_of_dvd hm (Nat.gcd_dvd_left M x)
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(g,u),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le gm),
        mem_filter.mpr ⟨mem_range.mpr huu, prev⟩⟩, e⟩))
  · have le : a095258 (i+1+1) ≤ X / D := by
      apply (Nat.le_div_iff_mul_le hD).mpr
      calc
        _ ≤ b*p*u*D := Nat.mul_le_mul_right _ small.le
        _ = K*u := by unfold K; ring
        _ ≤ g*u := Nat.mul_le_mul_right _ big.le
        _ = x := e
        _ ≤ X := (mem_range.mp hx).le
    apply mem_union_right
    refine mem_image.mpr ⟨a095258 (i+1+1), mem_range.mpr (Nat.lt_succ_of_le le), ?_⟩
    rw [OMA.R_oeis_a095259_R1.inverse_on_terms, Nat.add_sub_cancel, hi,
      Nat.mul_div_cancel_left _ hb]

/-- A dense sample of endpoint hits at b gives positive upper
density at bp. All losses except a fixed multiplicity are absorbed
by choosing the divisor cutoff and then the sieve modulus. -/
lemma density_lift (b p : ℕ) (hb : 0 < b) (hp : 0 < p)
    (hits : ∃ C : ℕ, ∀ N : ℕ, ∃ X ≥ N,
      X ≤ C * #{x ∈ range X | ∃ i, a095258 (i+1) = b*x ∧
        (p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) ∨
         p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) + 1)}) :
    ∃ A : ℕ, ∀ N : ℕ, ∃ X ≥ N, X ≤ A * #{x ∈ range X | ∃ i, a095258 (i+1) = b*p*x} := by
  obtain ⟨C, hC⟩ := hits
  let D := 8*C + 1
  let K := D * (b*p)
  obtain ⟨Q, hQ, hφ⟩ := small_totient (8*C*(K+1))
  let M := K.factorial * Q
  refine ⟨2*C*(M+1), fun N => ?_⟩
  obtain ⟨X, hx, hx'⟩ := hC (N + Q + D)
  refine ⟨X, by omega, ?_⟩
  let A := (K+1) * (Q.totient * (X/Q+1))
  let B := (M+1) * #{x ∈ range X | ∃ i, a095258 (i+1) = b*p*x}
  have count : X ≤ C * (A + B + (X/D + 1)) :=
    hx'.trans (Nat.mul_le_mul_left _ (endpoint_bound b p D Q X hb hp (by unfold D; omega) hQ))
  have hA : 8*C*A ≤ X+X := by
    calc
      _ = (8*C*(K+1) * Q.totient) * (X/Q+1) := by unfold A; ring
      _ ≤ Q * (X/Q+1) := Nat.mul_le_mul_right _ hφ
      _ ≤ X+X := by rw [mul_add, mul_one]; exact Nat.add_le_add (Nat.mul_div_le X Q) (by omega)
  have hD : 8*C*(X/D+1) ≤ X+X := by
    calc
      _ ≤ D*(X/D+1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ X+X := by rw [mul_add, mul_one]; exact Nat.add_le_add (Nat.mul_div_le X D) (by omega)
  rw [mul_add, mul_add] at count
  rw [mul_assoc] at hA hD
  have h : X ≤ 2 * (C * B) := by omega
  simpa only [B, mul_assoc] using h

/-- Two consecutive integers cover zero modulo 2, so no information
about the distribution of the quotients is needed at that prime. -/
lemma ratio (p r : ℕ) (hp : p.Prime) (h : H2 ∨ p = 2) :
    ∃ C : ℕ, ∀ X : ℕ,
    #{x ∈ range X | ∃ i, a095258 (i+1) = p^r * x} ≤
      C * (1 + #{x ∈ range X | ∃ i, a095258 (i+1) = p^r * x ∧
        (p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) ∨
         p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) + 1)}) := by
  by_cases two : p = 2
  · subst p
    refine ⟨1, fun X => ?_⟩
    rw [one_mul]
    apply le_trans _ (Nat.le_add_left _ _)
    apply card_le_card
    intro x hx
    obtain ⟨hx, i, e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, i, e, by omega⟩
  exact h.resolve_right two p r hp (lt_of_le_of_ne hp.two_le (Ne.symm two))

/-- Positive upper density propagates to the represented multipliers
of every power. For 2 the initial density is the sole input. -/
lemma powers (h : H1) (p : ℕ) (hp : p.Prime) (hodd : H2 ∨ p = 2) (r : ℕ) :
    ∃ A : ℕ, ∀ N : ℕ, ∃ X ≥ N,
      X ≤ A * #{x ∈ range X | ∃ i, a095258 (i+1) = p^r * x} := by
  induction r with
  | zero => simpa only [H1, pow_zero, one_mul] using h
  | succ r ih =>
    rw [pow_succ]
    apply density_lift (p^r) p (pow_pos hp.pos _) hp.pos
    obtain ⟨A, hA⟩ := ih
    obtain ⟨C, hC⟩ := ratio p r hp hodd
    refine ⟨2*(A*C), fun N => ?_⟩
    obtain ⟨X, large, many⟩ := hA (N + 2*(A*C))
    refine ⟨X, by omega, ?_⟩
    have hle := many.trans (Nat.mul_le_mul_left A (hC X))
    rw [← mul_assoc, mul_add, mul_one] at hle
    rw [mul_assoc 2]
    omega

/-- Bounded positions can give only bounded multipliers. -/
lemma late_term (b : ℕ) (hb : 0 < b)
    (many : ∃ A : ℕ, ∀ N : ℕ, ∃ X ≥ N,
      X ≤ A * #{x ∈ range X | ∃ i, a095258 (i+1) = b*x}) (N : ℕ) :
    ∃ i ≥ N, b ∣ a095258 (i+1+1) := by
  obtain ⟨A, hA⟩ := many
  let B := (prefixA095258 (N+1)).sum + 1
  obtain ⟨X, hx, hX⟩ := hA (A*B+1)
  by_contra! absent
  have sub : {x ∈ range X | ∃ i, a095258 (i+1) = b*x} ⊆ range B := by
    intro x h
    obtain ⟨_, j, e⟩ := mem_filter.mp h
    have early : j < N + 1 := by
      by_contra! late
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      exact absent i (by omega) ⟨x,e⟩
    have hm := (OMA.R_oeis_a095259_R1.in_prefix (N+1)).mpr ⟨j, early, e⟩
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left x hb).trans
      (List.le_sum_of_mem hm)))
  have hu := hX.trans (Nat.mul_le_mul_left A (card_le_card sub))
  rw [card_range] at hu
  omega

/-- In particular the initial density assumption alone forces all
powers of 2 to occur, each with arbitrarily late multiples. -/
theorem dyadic (h : H1) (r : ℕ) :
    (∃ j, a095258 (j+1) = 2^r) ∧ ∀ N : ℕ, ∃ i ≥ N, 2^r ∣ a095258 (i+1+1) := by
  have late := late_term (2^r) (by positivity) (powers h 2 Nat.prime_two (Or.inr rfl) r)
  obtain ⟨i, _, hi⟩ := late 0
  obtain ⟨j, _, hj⟩ := OMA.R_oeis_a095259_R1.divisor_occurs hi
  exact ⟨⟨j, hj⟩, late⟩

theorem main : H1 → H2 → OMA.R_oeis_a095259_R1.H1 := by
  intro h1 h2 p r N hp _
  have pos := pow_pos hp.pos r
  obtain ⟨i, hi, hd⟩ := late_term _ pos (powers h1 p hp (Or.inl h2) r) N
  exact ⟨i, hi, (OMA.R_oeis_a095259_R1.quotient_test pos i).mp (hd.trans (chosen (i+1)).2.1)⟩

end OMA.R_oeis_a095259_R1_H1_R1
