import OMAReductions.R_oeis_a362809_R1

/-!
# A362809, removing the geometry and one prime power

Credit: @Cameron-Lyons (Codex, gpt-6.3-astra).

This is a reduction of H1 of the first reduction by @Air-crypto.
The original question is Hartmut F. W. Hoft's conjecture in
https://oeis.org/A362809 . His paper linked from A384149 relates the
component areas to paired divisor sums. See also the interval method of
Jonathan Hart Ellis in proofs/oeis-a384149.lean.

The transfer to a solution of A063906 coprime to 2310 was discussed by
@Air-crypto and @jh005479-sudo (desk notes 829441 and 864073). The parent
constructs a counterexample at 6v from such a solution. Here we prove the
other direction for the remaining branch, directly from the pinned widths.

Write n = 2^e b v and c = 2^(e+1). Starting with the odd part, absorb
any divisor of the remaining cofactor between 2 and cb into b. The
intervals [d,cd) for d dividing b cover [1,cb) at every stage. At
termination all nontrivial divisors of v exceed cb. We prove that these
intervals count the width up to the separator, that j = cb, and that
twice the area is (c-1) σ(b) (v+1). Cancelling gives 2σ(v) = 3(v+1).
A wide component requires b ≥ 3, hence cb ≥ 12.

An Euler product bound forces at least eleven prime factors in v, or
fourteen when 13 does not occur. We split according to the presence of
an exponent one. Both remaining tests take only a cofactor m as input.
For a removed factor p^a put x = 2σ(m) and D = 3m-x. If a = 1, pD = x-3.
Otherwise D(p-1) < x < Dp and p^a (x-D(p-1)) = x+3(p-1). Since p is
coprime to 3m, removing the entire p-part of the right hand side recovers
x-D(p-1). In this second branch we remove the least prime.

For related cofactor tests see Alekseyev, arXiv:2601.17832, §3.1 and
@sunidhiashtekar's separate reduction in PR 225148. Both arithmetic
exclusions below remain open.
-/

namespace OMA.R_oeis_a362809_R1_H1_R2

open Finset OMA.S_oeis_a362809 ArithmeticFunction

/-- Absorb a small divisor of the cofactor into the current block.
The intervals [d,cd) from the divisors of the enlarged block cover
everything up to its right endpoint. -/
private theorem grow {c b p : ℕ} (hp : 1 < p) (hp' : p ≤ c*b)
    (cover : ∀ k : ℕ, 1 ≤ k → k < c*b → ∃ d : ℕ, d ∣ b ∧ d ≤ k ∧ k < c*d) :
    ∀ k : ℕ, 1 ≤ k → k < c*(b*p) → ∃ d : ℕ, d ∣ b*p ∧ d ≤ k ∧ k < c*d := by
  intro k hk hk'
  by_cases lt : k < c*b
  · obtain ⟨d, hd, hdk, hkd⟩ := cover k hk lt
    exact ⟨d, dvd_mul_of_dvd_left hd p, hdk, hkd⟩
  have pp : 0 < p := by omega
  rw [← mul_assoc] at hk'
  obtain ⟨d,hd,hl,hu⟩ := cover (k/p)
    ((Nat.le_div_iff_mul_le pp).mpr (by omega)) ((Nat.div_lt_iff_lt_mul pp).mpr hk')
  refine ⟨d*p, Nat.mul_dvd_mul hd (dvd_refl p), (Nat.le_div_iff_mul_le pp).mp hl, ?_⟩
  rw [← mul_assoc]
  exact (Nat.div_lt_iff_lt_mul pp).mp hu

private theorem split_aux (c t a : ℕ) (ht : 0 < t)
    (cover : ∀ k : ℕ, 1 ≤ k → k < c*a → ∃ d : ℕ, d ∣ a ∧ d ≤ k ∧ k < c*d) :
    ∃ b v : ℕ, a*t = b*v ∧
      (∀ k : ℕ, 1 ≤ k → k < c*b → ∃ d : ℕ, d ∣ b ∧ d ≤ k ∧ k < c*d) ∧
      (∀ p : ℕ, 1 < p → p ∣ v → c*b < p) := by
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    by_cases done : ∀ p : ℕ, 1 < p → p ∣ t → c*a < p
    · exact ⟨a,t,rfl,cover,done⟩
    push Not at done
    obtain ⟨p,hp,⟨v,rfl⟩,hs⟩ := done
    have hv : 0 < v := Nat.pos_of_mul_pos_left ht
    have hlt : v < p*v := by simpa using Nat.mul_lt_mul_of_pos_right hp hv
    rw [← mul_assoc]
    exact ih v hlt (a*p) hv (grow hp hs cover)

private theorem split_block (c m : ℕ) (hm : 0 < m) :
    ∃ b v : ℕ, m = b*v ∧
      (∀ k : ℕ, 1 ≤ k → k < c*b → ∃ d : ℕ, d ∣ b ∧ d ≤ k ∧ k < c*d) ∧
      (∀ p : ℕ, 1 < p → p ∣ v → c*b < p) := by
  simpa using split_aux c m 1 hm (by
    intro k hk hk'
    exact ⟨1, dvd_refl _, hk, hk'⟩)

private theorem coprime_small {b c v d : ℕ}
    (rough : ∀ p : ℕ, 1 < p → p ∣ v → c*b < p) (hd : 0 < d) (hle : d ≤ c*b) :
    d.Coprime v := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpv
  exact (rough p hp.one_lt hpv).not_ge ((Nat.le_of_dvd hd hpd).trans hle)

private theorem small_dvd {b c v d : ℕ}
    (rough : ∀ p : ℕ, 1 < p → p ∣ v → c*b < p) (hd : 0 < d) (hle : d ≤ c*b) :
    d ∣ b*v ↔ d ∣ b :=
  ⟨(coprime_small rough hd hle).dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

private theorem within_row {n k : ℕ} (h : k ≤ rowLen n) : k ≤ n := by
  have hs := Nat.sqrt_le (8*n+1)
  unfold rowLen at h
  by_contra! h'
  have t : 2*(n+1)+1 ≤ Nat.sqrt (8*n+1) := by omega
  have t' := Nat.mul_self_le_mul_self t
  nlinarith

/-- A downward step occurs precisely at twice the full power of two
in n times an odd divisor. -/
private theorem drops {e m j : ℕ} (hm : Odd m) (hj : 1 ≤ j) (hj' : j ≤ 2^e*m)
    (he : j % 2 ≠ 1) :
    j ∣ 2^e*m - j/2 ↔ ∃ d : ℕ, d ∣ m ∧ 2^(e+1)*d = j := by
  have hp : 0 < 2^(e+1) := by positivity
  have hh : 2*(j/2) = j := by omega
  constructor
  · rintro ⟨r,hr⟩
    have e1 : 2^(e+1)*m = j*(2*r+1) := by
      rw [pow_succ, show 2^e*2*m = 2*(2^e*m) by ring,
          show j*(2*r+1) = 2*(j*r) + j by ring]
      omega
    have hodd : Odd (2*r+1) := ⟨r,rfl⟩
    have cp := (Nat.coprime_two_left.mpr hodd).pow_left (e+1)
    have hd : 2^(e+1) ∣ j := cp.dvd_of_dvd_mul_right ⟨m,e1.symm⟩
    obtain ⟨d,hd⟩ := hd
    refine ⟨d, ⟨2*r+1, ?_⟩,hd.symm⟩
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [e1,hd,mul_assoc]
  · rintro ⟨d,hd,hdj⟩
    obtain ⟨q,hq⟩ := hd
    obtain ⟨r,hr⟩ : Odd q := hm.of_dvd_nat (by rw [hq]; exact dvd_mul_left _ _)
    have eq : 2*(2^e*m) = j*(2*r+1) := by
      rw [←hdj,hq,hr,pow_succ]
      ring
    rw [show j*(2*r+1) = 2*(j*r)+j by ring] at eq
    exact ⟨r,by omega⟩

private theorem up_sum {b j : ℕ} (hb : 0 < b) :
    (∑ d ∈ b.divisors, if d = j then (1:ℤ) else 0) = if j ∣ b then 1 else 0 := by
  simp [Nat.mem_divisors,hb.ne']

private theorem down_sum {c b j : ℕ} (hc : 0 < c) :
    (∑ d ∈ b.divisors, if c*d = j then (1:ℤ) else 0) =
    if ∃ d ∈ b.divisors, c*d = j then 1 else 0 := by
  split
  next h =>
    obtain ⟨d,hd,rfl⟩ := h
    simp [Nat.mul_right_inj hc.ne',hd]
  next h =>
    exact sum_eq_zero fun d hd => if_neg (fun he => h ⟨d,hd,he⟩)

private theorem marker {e b v j : ℕ} (hm : Odd (b*v)) (hb : 0 < b)
    (rough : ∀ p : ℕ, 1 < p → p ∣ v → 2^(e+1)*b < p)
    (hj : 1 ≤ j) (hj' : j ≤ 2^e*(b*v)) (hcut : j ≤ 2^(e+1)*b) :
    (-1:ℤ)^(j+1) * A237048 (2^e*(b*v)) j =
    ∑ d ∈ b.divisors, ((if d = j then (1:ℤ) else 0) -
                       (if 2^(e+1)*d = j then (1:ℤ) else 0)) := by
  have hc : 0 < 2^(e+1) := by positivity
  rw [sum_sub_distrib,up_sum hb,down_sum hc]
  unfold A237048
  by_cases hj2 : j % 2 = 1
  · have hpow : (-1:ℤ)^(j+1) = 1 := (show Even (j+1) by exact Nat.even_iff.mpr (by omega)).neg_one_pow
    have hdown : ¬ ∃ d ∈ b.divisors, 2^(e+1)*d = j := by
      rintro ⟨d,_,hd⟩
      rw [pow_succ, mul_comm _ 2, mul_assoc] at hd
      omega
    have hcop := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hj2)).pow_right e
    have hu : j ∣ 2^e*(b*v) ↔ j ∣ b :=
      (show j ∣ 2^e*(b*v) ↔ j ∣ b*v from
        ⟨hcop.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩).trans
        (small_dvd rough hj hcut)
    rw [if_neg hdown]
    simp [hpow,hj2,hu]
  · have hpow : (-1:ℤ)^(j+1) = -1 := (Nat.odd_iff.mpr (by omega : (j+1)%2=1)).neg_one_pow
    have hup : ¬ j ∣ b := fun h => hj2 (Nat.odd_iff.mp
      (hm.of_dvd_nat (dvd_mul_of_dvd_left h v)))
    have hd : (∃ d : ℕ, d ∣ b*v ∧ 2^(e+1)*d=j) ↔
        ∃ d ∈ b.divisors, 2^(e+1)*d = j := by
      constructor
      · rintro ⟨d,h,e1⟩
        have hdpos : 0 < d := by by_contra! hle; simp [show d=0 by omega] at e1; omega
        have hle := Nat.le_of_dvd hj (show d ∣ j from ⟨2^(e+1),by rw [mul_comm]; exact e1.symm⟩)
        exact ⟨d,Nat.mem_divisors.mpr ⟨(small_dvd rough hdpos (hle.trans hcut)).mp h,hb.ne'⟩,e1⟩
      · rintro ⟨d,h,e1⟩
        exact ⟨d,dvd_mul_of_dvd_left (Nat.mem_divisors.mp h).1 _,e1⟩
    rw [hpow,if_neg hj2,if_neg hup,if_congr ((drops hm hj hj' hj2).trans hd) rfl rfl]
    ring

private theorem total_marker {k c d : ℕ} (hd : 0 < d) (hc : 0 < c) :
    (∑ j ∈ Icc 1 k, ((if d = j then (1:ℤ) else 0) -
                       (if c*d = j then (1:ℤ) else 0))) =
    if k ∈ Ico d (c*d) then 1 else 0 := by
  have hcd : 1 ≤ c*d := Nat.mul_pos hc hd
  have hd' := Nat.le_mul_of_pos_left d hc
  rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]
  simp only [mem_Icc,mem_Ico]
  split_ifs <;> omega

/-- The divisor intervals count the width exactly up to and including
the right endpoint of the first block, while within the upper half. -/
private theorem count_width {e b v k : ℕ} (hm : Odd (b*v)) (hb : 0 < b)
    (rough : ∀ p : ℕ, 1 < p → p ∣ v → 2^(e+1)*b < p)
    (hr : k ≤ rowLen (2^e*(b*v))) (hcut : k ≤ 2^(e+1)*b) :
    A249223 (2^e*(b*v)) k =
      ∑ d ∈ b.divisors, if k ∈ Ico d (2^(e+1)*d) then (1:ℤ) else 0 := by
  unfold A249223
  refine (sum_congr rfl (fun j hj =>
    marker hm hb rough (mem_Icc.mp hj).1
      ((mem_Icc.mp hj).2.trans (within_row hr)) ((mem_Icc.mp hj).2.trans hcut))).trans ?_
  rw [sum_comm]
  exact sum_congr rfl (fun d hd => total_marker (Nat.pos_of_mem_divisors hd) (by positivity))

private theorem separator {e b v j : ℕ} (hm : Odd (b*v)) (hb : 0 < b)
    (cover : ∀ k : ℕ, 1 ≤ k → k < 2^(e+1)*b → ∃ d : ℕ, d ∣ b ∧ d ≤ k ∧ k < 2^(e+1)*d)
    (rough : ∀ p : ℕ, 1 < p → p ∣ v → 2^(e+1)*b < p)
    (hj : 2 ≤ j) (hr : j ≤ rowLen (2^e*(b*v))) (hz : A249223 (2^e*(b*v)) j = 0)
    (hp : ∀ k ∈ Icc 1 (j-1), 0 < A249223 (2^e*(b*v)) k) :
    j = 2^(e+1)*b := by
  rcases lt_trichotomy j (2^(e+1)*b) with lt | eq | gt
  · obtain ⟨d,hd,h1,h2⟩ := cover j (by omega) lt
    have hd' : d ∈ b.divisors := Nat.mem_divisors.mpr ⟨hd,hb.ne'⟩
    rw [count_width hm hb rough hr lt.le] at hz
    have he : (0:ℤ) < ∑ i ∈ b.divisors, if j ∈ Ico i (2^(e+1)*i) then (1:ℤ) else 0 := by
      apply sum_pos' (fun i _ => by split <;> omega)
      exact ⟨d,hd',by rw [if_pos (mem_Ico.mpr ⟨h1,h2⟩)]; decide⟩
    omega
  · exact eq
  · have h1 : 1 ≤ 2^(e+1)*b := Nat.mul_pos (by positivity) hb
    have he := hp _ (mem_Icc.mpr ⟨h1,by omega⟩)
    rw [count_width hm hb rough (gt.le.trans hr) le_rfl] at he
    have hz' : (∑ d ∈ b.divisors, if 2^(e+1)*b ∈ Ico d (2^(e+1)*d) then (1:ℤ) else 0) = 0 := by
      apply sum_eq_zero
      intro d hd
      have hd' := Nat.le_of_dvd hb (Nat.mem_divisors.mp hd).1
      have hl := Nat.mul_le_mul_left (2^(e+1)) hd'
      exact if_neg fun h => (mem_Ico.mp h).2.not_ge hl
    omega

/-- On either kind of marker the ceiling becomes an integer expression. -/
private theorem marker_height {n j z : ℕ} (hj : 1 ≤ j) (he : 2*n=j*z) (ho : j%2 ≠ z%2) :
    2*A235791 n j = (z:ℤ) - j + 1 := by
  let w := ((z:ℤ) - j + 1)/2
  have hw : 2*w = (z:ℤ) - j + 1 := by dsimp [w]; omega
  have posj : (0:ℚ) < j := by positivity
  have wq : 2*(w:ℚ) = (z:ℚ) - j + 1 := by exact_mod_cast hw
  have hq : 2*(n:ℚ) = (j:ℚ)*z := by exact_mod_cast he
  have h : A235791 n j = w := by
    unfold A235791
    apply Int.ceil_eq_iff.mpr
    have j1 : (1:ℚ) ≤ (j:ℚ) := by exact_mod_cast hj
    have aux := congrArg (fun x : ℚ => x*j) wq
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ posj]
      linarith only [aux,hq]
    · rw [sub_le_iff_le_add,div_le_iff₀ posj]
      linarith only [aux,hq,j1]
  rw [h,hw]

private theorem leg_length {n k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ rowLen n) :
    (seg n k : ℤ) = A235791 n k - A235791 n (k+1) := by
  have hm : A235791 n (k+1) ≤ A235791 n k := by
    unfold A235791
    apply Int.ceil_mono
    push_cast
    apply sub_le_sub
    · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    · linarith
  rw [seg,if_pos hkr,A237591,Int.toNat_of_nonneg (sub_nonneg.mpr hm)]

private theorem interval_sum {n d u : ℕ} (hd : 1 ≤ d) (hdu : d ≤ u) (hrow : u ≤ rowLen n) :
    ∑ k ∈ Ico d u, (seg n k : ℤ) = A235791 n d - A235791 n u := by
  have h := sum_Ico_sub (fun i => - A235791 n i) hdu
  rw [neg_sub_neg] at h
  rw [← h]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  rw [neg_sub_neg,leg_length (hd.trans hl) (hu.le.trans hrow)]

private theorem block_height {e m d : ℕ} (hm : Odd m) (hd : 1 ≤ d) (hdm : d ∣ m)
    (hrow : 2^(e+1)*d ≤ rowLen (2^e*m)) :
    2 * (∑ k ∈ Ico d (2^(e+1)*d), (seg (2^e*m) k : ℤ)) =
      ((2:ℤ)^(e+1)-1) * ((m/d:ℕ) + (d:ℤ)) := by
  have div := Nat.mul_div_cancel' hdm
  have hodd := Nat.odd_iff.mp (hm.of_dvd_nat hdm)
  have hodd' := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.div_dvd_of_dvd hdm))
  have eq1 : 2*(2^e*m) = d * (2^(e+1)*(m/d)) := by
    rw [show d * (2^(e+1)*(m/d)) = 2^(e+1)*(d*(m/d)) by ring,div,pow_succ]
    ring
  have eq2 : 2*(2^e*m) = 2^(e+1)*d*(m/d) := eq1.trans (by ring)
  have hu : d ≤ 2^(e+1)*d := Nat.le_mul_of_pos_left d (by positivity)
  have ev (i : ℕ) : 2^(e+1)*i%2 = 0 := by rw [pow_succ]; simp [Nat.mul_mod]
  rw [interval_sum hd hu hrow, mul_sub,marker_height hd eq1 (by rw [hodd,ev]; decide),
      marker_height (hd.trans hu) eq2 (by rw [ev,hodd']; decide)]
  push_cast
  ring

/-- Swap the sum over legs and the sum over intervals. -/
private theorem double_count {e b v j : ℕ} (hm : Odd (b*v)) (hb : 0 < b)
    (rough : ∀ p : ℕ, 1 < p → p ∣ v → 2^(e+1)*b < p)
    (hr : j ≤ rowLen (2^e*(b*v))) (he : j = 2^(e+1)*b)
    (hp : ∀ k ∈ Icc 1 (j-1), 0 < A249223 (2^e*(b*v)) k) :
    ((∑ k ∈ Icc 1 (j-1), seg (2^e*(b*v)) k * (A249223 (2^e*(b*v)) k).toNat : ℕ) : ℤ) =
      ∑ d ∈ b.divisors, ∑ k ∈ Ico d (2^(e+1)*d), (seg (2^e*(b*v)) k : ℤ) := by
  let n := 2^e*(b*v)
  rw [Nat.cast_sum]
  calc
    _ = ∑ k ∈ Icc 1 (j-1), ∑ d ∈ b.divisors,
        if k ∈ Ico d (2^(e+1)*d) then (seg n k:ℤ) else 0 := by
      apply sum_congr rfl
      intro k hk
      have hkj : k ≤ j := by have := (mem_Icc.mp hk).2; omega
      rw [Nat.cast_mul, Int.toNat_of_nonneg (hp k hk).le,
          count_width hm hb rough (hkj.trans hr) (by omega), mul_sum]
      apply sum_congr rfl
      intro d _
      split <;> simp [n]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [←sum_filter]
      have hd1 := Nat.pos_of_mem_divisors hd
      have hd2 := Nat.le_of_dvd hb (Nat.mem_divisors.mp hd).1
      have hle := Nat.mul_le_mul_left (2^(e+1)) hd2
      have hf : (Icc 1 (j-1)).filter (fun k => k ∈ Ico d (2^(e+1)*d)) =
          Ico d (2^(e+1)*d) := by
        ext k
        simp only [mem_filter,mem_Icc,mem_Ico]
        omega
      rw [hf]

private theorem cofactor_sum {b v : ℕ} :
    (∑ d ∈ b.divisors, ((((b*v)/d:ℕ):ℤ) + d)) =
    (sigma 1 b:ℤ) * (v+1) := by
  have hsum := Nat.sum_div_divisors b (fun x => (x:ℤ))
  rw [sum_add_distrib, sigma_one_apply, Nat.cast_sum]
  have h : (∑ d ∈ b.divisors, (((b*v)/d:ℕ):ℤ)) =
      (∑ d ∈ b.divisors, ((b/d:ℕ):ℤ)) * v := by
    rw [sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [mul_comm b v, Nat.mul_div_assoc v (Nat.mem_divisors.mp hd).1, Nat.cast_mul, mul_comm]
  rw [h,hsum]
  ring

/-- Closed form for twice the area of this whole component. -/
private theorem twice_area {e b v j : ℕ} (hm : Odd (b*v)) (hb : 0 < b)
    (rough : ∀ p : ℕ, 1 < p → p ∣ v → 2^(e+1)*b < p)
    (hr : j ≤ rowLen (2^e*(b*v))) (he : j = 2^(e+1)*b)
    (hp : ∀ k ∈ Icc 1 (j-1), 0 < A249223 (2^e*(b*v)) k) :
    (2:ℤ)*((∑ k ∈ Icc 1 (j-1), seg (2^e*(b*v)) k * (A249223 (2^e*(b*v)) k).toNat : ℕ):ℤ)
      = ((2:ℤ)^(e+1)-1) * ((sigma 1 b:ℤ)*(v+1)) := by
  rw [double_count hm hb rough hr he hp,mul_sum,←cofactor_sum,mul_sum]
  apply sum_congr rfl
  intro d hd
  have hd2 := Nat.le_of_dvd hb (Nat.mem_divisors.mp hd).1
  have hle := Nat.mul_le_mul_left (2^(e+1)) hd2
  exact block_height hm (Nat.pos_of_mem_divisors hd)
    (dvd_mul_of_dvd_left (Nat.mem_divisors.mp hd).1 v) (by omega)

private theorem sigma_twopow (e : ℕ) : (sigma 1 (2^e) : ℤ) = 2^(e+1)-1 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 2)]
  have h : (∑ k ∈ range (e+1), (2:ℕ)^k) + 1 = 2^(e+1) := by
    simpa using geom_sum_mul_add (1:ℕ) (e+1)
  exact eq_sub_of_add_eq (by exact_mod_cast h)

private theorem cancel_area {e b v j : ℕ} (hm : Odd (b*v)) (hb : 0 < b)
    (rough : ∀ p : ℕ, 1 < p → p ∣ v → 2^(e+1)*b < p)
    (hr : j ≤ rowLen (2^e*(b*v))) (he : j = 2^(e+1)*b)
    (hp : ∀ k ∈ Icc 1 (j-1), 0 < A249223 (2^e*(b*v)) k)
    (area : 3 * (∑ k ∈ Icc 1 (j-1), seg (2^e*(b*v)) k *
      (A249223 (2^e*(b*v)) k).toNat) = sigma 1 (2^e*(b*v))) :
    2*sigma 1 v = 3*(v+1) := by
  have cop := (Nat.coprime_two_left.mpr hm).pow_left e
  have cop' := coprime_small rough hb (Nat.le_mul_of_pos_left b (by positivity))
  have ht := twice_area hm hb rough hr he hp
  rw [← sigma_twopow] at ht
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,
      isMultiplicative_sigma.map_mul_of_coprime cop'] at area
  have ha := congrArg (fun x : ℕ => (x:ℤ)) area
  push_cast at ha ht
  have htpos : 0 < (sigma 1 (2^e):ℤ) := by positivity
  have hbpos : 0 < (sigma 1 b:ℤ) := by positivity
  have hr' : 2*(sigma 1 v:ℤ) = 3*((v:ℤ)+1) := by
    apply mul_left_cancel₀ (mul_pos htpos hbpos).ne'
    linarith only [ha,ht]
  exact_mod_cast hr'

private theorem coprime_2310 {c b v : ℕ} (hc : 4 ≤ c) (hb : 3 ≤ b)
    (rough : ∀ p : ℕ, 1 < p → p ∣ v → c*b < p) : Nat.Coprime 2310 v := by
  have h : 12 ≤ c*b := Nat.mul_le_mul hc hb
  have hs (p : ℕ) (hp : 0 < p) (hp' : p ≤ 12) : p.Coprime v :=
    coprime_small rough hp (hp'.trans h)
  rw [show 2310 = 2*3*5*7*11 by decide]
  exact ((((hs 2 (by decide) (by decide)).mul_left (hs 3 (by decide) (by decide))).mul_left
    (hs 5 (by decide) (by decide))).mul_left (hs 7 (by decide) (by decide))).mul_left
    (hs 11 (by decide) (by decide))

/-- The forward transfer from a wide first part with a separator to A063906.
The reverse construction at n = 6v is proved in the parent reduction. -/
theorem wide_to_rough {n j : ℕ} (hn : 1 ≤ n) (hen : 2 ∣ n) (hj : 2 ≤ j)
    (hr : j ≤ rowLen n) (hz : A249223 n j = 0)
    (hp : ∀ k ∈ Icc 1 (j-1), 0 < A249223 n k)
    (area : 3*(∑ k ∈ Icc 1 (j-1), seg n k * (A249223 n k).toNat) = sigma 1 n)
    {k : ℕ} (hk : k ∈ Icc 1 (j-1)) (hwide : 1 < A249223 n k) :
    ∃ v : ℕ, 0 < v ∧ Nat.Coprime 2310 v ∧ 2*sigma 1 v = 3*(v+1) := by
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hmpos : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have hepos : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero,one_mul] at hen
    have := Nat.odd_iff.mp hm
    omega
  have hc : 4 ≤ 2^(e+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ e+1)
  obtain ⟨b,v,rfl,cover,rough⟩ := split_block (2^(e+1)) m hmpos
  have hb : 0 < b := Nat.pos_of_mul_pos_right hmpos
  have hv : 0 < v := Nat.pos_of_mul_pos_left hmpos
  have he := separator hm hb cover rough hj hr hz hp
  have hb3 : 3 ≤ b := by
    have ho := Nat.odd_iff.mp (hm.of_dvd_nat (dvd_mul_right b v))
    by_contra! h
    have hkj : k ≤ j := by have := (mem_Icc.mp hk).2; omega
    rw [count_width hm hb rough (hkj.trans hr) (by omega),show b=1 by omega] at hwide
    simp only [Nat.divisors_one,sum_singleton] at hwide
    split at hwide <;> omega
  exact ⟨v,hv,coprime_2310 hc hb3 rough,cancel_area hm hb rough hr he hp area⟩

private theorem sigma_ratio_bound {n : ℕ} (h : n ≠ 0) :
    (sigma 1 n : ℚ) / n ≤ ∏ p ∈ n.primeFactors, (p:ℚ)/(p-1) := by
  have hn : (n:ℚ) = ∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization h
  rw [sigma_one_apply,Nat.sum_divisors h,Nat.cast_prod,hn,←prod_div_distrib]
  apply prod_le_prod (fun x _ => by positivity)
  intro p hp
  have hp2 : (1:ℚ) < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : 0 < (p:ℚ) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  rw [geom_sum_mul,pow_succ,mul_comm (p:ℚ)]
  linarith

/-- For a fixed number of prime divisors the Euler product is largest
when the smallest permitted primes are used. Normalize at an integer
between the permitted block and the primes beyond it. -/
private theorem cap_product {A F : Finset ℕ} {L : ℕ}
    (hl : 1 < L) (ha : ∀ p ∈ A, 1 < p)
    (hf : ∀ p ∈ F, 1 < p ∧ p ≤ L)
    (hx : ∀ p ∈ A, p < L → p ∈ F) (hsize : A.card ≤ F.card) :
    (∏ p ∈ A, (p:ℚ)/(p-1)) ≤ ∏ p ∈ F, (p:ℚ)/(p-1) := by
  let g := fun p : ℕ => (p:ℚ)/(p-1)
  let f := fun p : ℕ => g p / g L
  have ant {p q : ℕ} (hp : 1 < p) (h : p ≤ q) : g q ≤ g p := by
    have xp : (1:ℚ) < p := by exact_mod_cast hp
    have xq : (p:ℚ) ≤ q := by exact_mod_cast h
    unfold g
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have one : 1 ≤ g L := by
    have x : (1:ℚ) < L := by exact_mod_cast hl
    unfold g
    rw [le_div_iff₀ (by linarith)]
    linarith
  have pos : 0 < g L := by linarith
  have fnn (p : ℕ) (hp : p ∈ A) : 0 ≤ f p := by
    have x : (1:ℚ) < p := by exact_mod_cast ha p hp
    exact div_nonneg (div_nonneg (by positivity) (by linarith)) pos.le
  have h₁ : (∏ p ∈ A, f p) ≤ ∏ p ∈ A ∩ F, f p := by
    apply prod_le_prod_of_subset_of_le_one inter_subset_left fnn
    intro p hp hx'
    have hle : L ≤ p := le_of_not_gt fun hlt =>
      hx' (mem_inter.mpr ⟨hp,hx p hp hlt⟩)
    exact (div_le_one pos).mpr (ant hl hle)
  have h₂ : (∏ p ∈ A ∩ F, f p) ≤ ∏ p ∈ F, f p := by
    refine prod_le_prod_of_subset_of_one_le inter_subset_right
      (fun p hp => fnn p (mem_inter.mp hp).1) ?_
    intro p hp _
    exact (one_le_div pos).mpr (ant (hf p hp).1 (hf p hp).2)
  have h := h₁.trans h₂
  unfold f at h
  rw [prod_div_distrib (s := A) g (fun _ => g L),
    prod_div_distrib (s := F) g (fun _ => g L),prod_const,prod_const] at h
  have np : 0 ≤ ∏ p ∈ F, g p := by
    apply prod_nonneg
    intro p hp
    have x : (1:ℚ) < p := by exact_mod_cast (hf p hp).1
    exact div_nonneg (by positivity) (by linarith)
  have le := div_le_div_of_nonneg_left np (pow_pos pos A.card)
    (pow_le_pow_right₀ one hsize)
  exact (div_le_div_iff_of_pos_right (pow_pos pos A.card)).mp (h.trans le)

private theorem require_many {n L : ℕ} (hn : 0 < n) (he : 2*sigma 1 n = 3*(n+1))
    (F : Finset ℕ) (hl : 1 < L)
    (hf : ∀ p ∈ F, 1 < p ∧ p ≤ L) (hx : ∀ p ∈ n.primeFactors, p < L → p ∈ F)
    (hprod : (∏ p ∈ F, (p:ℚ)/(p-1)) ≤ 3/2) :
    F.card < n.primeFactors.card := by
  by_contra! h
  have h1 := (sigma_ratio_bound hn.ne').trans ((cap_product hl
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt) hf hx h).trans hprod)
  have hnq : (0:ℚ) < n := by positivity
  have heq : 2*(sigma 1 n:ℚ) = 3*((n:ℚ)+1) := by exact_mod_cast he
  rw [div_le_iff₀ hnq] at h1
  linarith

set_option maxHeartbeats 800000 in
private theorem many_13 {n : ℕ} (hn : 0 < n) (he : 2*sigma 1 n = 3*(n+1))
    (hmin : 13 ≤ n.minFac) :
    11 ≤ n.primeFactors.card := by
  let F : Finset ℕ := {13,17,19,23,29,31,37,41,43,47}
  have size : F.card = 10 := by decide
  have h : F.card < n.primeFactors.card := by
    refine require_many (L := 47) hn he F (by decide) (by decide) ?_ ?_
    · intro p hp hlt
      have hsmall : ∀ q ∈ Ico 13 47, Nat.Prime q → q ∈ F := by decide
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
      exact hsmall p (mem_Ico.mpr ⟨hmin.trans (Nat.minFac_le_of_dvd pr.two_le dv),hlt⟩) pr
    · norm_num [F,prod_insert]
  omega

set_option maxHeartbeats 800000 in
private theorem many_17 {n : ℕ} (hn : 0 < n) (he : 2*sigma 1 n = 3*(n+1))
    (hmin : 17 ≤ n.minFac) :
    14 ≤ n.primeFactors.card := by
  let F : Finset ℕ := {17,19,23,29,31,37,41,43,47,53,59,61,67}
  have size : F.card = 13 := by decide
  have h : F.card < n.primeFactors.card := by
    refine require_many (L := 67) hn he F (by decide) (by decide) ?_ ?_
    · intro p hp hlt
      have hsmall : ∀ q ∈ Ico 17 67, Nat.Prime q → q ∈ F := by decide
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
      exact hsmall p (mem_Ico.mpr ⟨hmin.trans (Nat.minFac_le_of_dvd pr.two_le dv),hlt⟩) pr
    · norm_num [F,prod_insert]
  omega

/-- After taking out p^a from v, write x = 2σ(m) on the cofactor.
The two equations below recover the defect 3m - x. -/
private theorem defect {p a m x : ℕ} (ha : 0 < a) (hx : 3 < x)
    (he : (∑ i ∈ range (a+1), p^i) * x = 3 * (p^a*m+1)) :
    x < 3*m ∧ p^a * (3*m-x) + 3 = (∑ i ∈ range a, p^i)*x := by
  rw [sum_range_succ,add_mul] at he
  have hpos : 0 < ∑ i ∈ range a, p^i :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr ha,by simp⟩
  have hgt := Nat.mul_le_mul_right x (show 1 ≤ ∑ i ∈ range a, p^i from hpos)
  have hlt : x < 3*m := by
    by_contra! h
    have h2 := Nat.mul_le_mul_left (p^a) h
    nlinarith only [h2,he,hgt,hx]
  refine ⟨hlt,?_⟩
  rw [Nat.mul_sub]
  have hmul := Nat.mul_le_mul_left (p^a) hlt.le
  rw [show p^a * (3*m) = 3*(p^a*m) by ring] at hmul ⊢
  omega

/-- When a ≥ 2, strict inequalities determine p by integer division. -/
private theorem repeated_bounds {p a D x : ℕ} (hpp : p.Prime) (ha : 2 ≤ a) (hx : 3 < x)
    (he : p^a * D + 3 = (∑ i ∈ range a, p^i)*x) :
    D*(p-1) < x ∧ x < D*p ∧ p^a * (x - D*(p-1)) = x+3*(p-1) := by
  have hp := hpp.two_le
  have powpos := pow_pos hpp.pos a
  have hsum : (∑ i ∈ range a, p^i)*(p-1) + 1 = p^a := by
    simpa [Nat.sub_add_cancel hpp.one_lt.le] using geom_sum_mul_add (p-1) a
  have hmul := congrArg (fun z : ℕ => z*(p-1)) he
  have hg := congrArg (fun z : ℕ => z*x) hsum
  have id : p^a * (D*(p-1)) + (x+3*(p-1)) = p^a*x := by
    nlinarith only [hmul,hg]
  have hlt : D*(p-1) < x :=
    (Nat.mul_lt_mul_left powpos).mp (by omega)
  refine ⟨hlt, ?_, ?_⟩
  · obtain ⟨k,rfl⟩ : ∃ k, a=k+1 := ⟨a-1,by omega⟩
    have hpos : 0 < ∑ i ∈ range k, p^i :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (by omega),by simp⟩
    have hgt := Nat.mul_le_mul_right x (show 1 ≤ ∑ i ∈ range k, p^i from hpos)
    rw [sum_range_succ, add_mul, pow_succ] at he
    apply (Nat.mul_lt_mul_left (pow_pos hpp.pos k)).mp
    nlinarith only [he,hgt,hx]
  · rw [Nat.mul_sub]
    omega

private theorem repeated_test {p a m x : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : p.Coprime m)
    (ha : 2 ≤ a) (hx : 3 < x)
    (he : (∑ i ∈ range (a+1), p^i) * x = 3*(p^a*m+1)) :
    let D := 3*m-x
    let N := x+3*(p-1)
    0 < D ∧ p = x/D+1 ∧ 2 ≤ N.factorization p ∧
      N / p^(N.factorization p) = x - D*(p-1) := by
  have ⟨hlt,he'⟩ := defect (by omega) hx he
  obtain ⟨hl,hu,hx'⟩ := repeated_bounds hp ha hx he'
  let D := 3*m-x
  let u := x - D*(p-1)
  have hD : 0 < D := Nat.sub_pos_of_lt hlt
  have hpu : ¬ p ∣ u := by
    have h : u + p*D = 3*m := by
      have hmul : D*(p-1) + D = p*D := by
        rw [←Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le, mul_comm]
      dsimp [u,D] at *
      omega
    intro hd
    have hdiv : p ∣ 3*m := h ▸ dvd_add hd (dvd_mul_right p D)
    have h3 := hm.dvd_of_dvd_mul_right hdiv
    exact hp3.not_ge (Nat.le_of_dvd (by decide) h3)
  have hpos : 0 < u := Nat.sub_pos_of_lt hl
  have hp' : p = x/D+1 := by
    have h₁ := (Nat.div_lt_iff_lt_mul hD).mpr (show x < p*D from by rw [mul_comm]; exact hu)
    have h₂ := (Nat.le_div_iff_mul_le hD).mpr (show (p-1)*D ≤ x by rw [mul_comm]; exact hl.le)
    omega
  have hf : (x+3*(p-1)).factorization p = a := by
    rw [←hx']
    change (p^a*u).factorization p = a
    rw [Nat.factorization_mul (pow_pos hp.pos a).ne' hpos.ne',Finsupp.add_apply,
      Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hpu,add_zero]
  refine ⟨hD,hp',by rwa [hf],?_⟩
  rw [hf,←hx',Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]

private theorem factor_lower {v p : ℕ} (hc : Nat.Coprime 2310 v) (hp : p.Prime) (hd : p ∣ v) :
    13 ≤ p := by
  have hn : ¬p ∣ 2310 := hp.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left hd)
  by_contra! h
  have test : ∀ i ∈ range 13, Nat.Prime i → i ∣ 2310 := by decide
  exact hn (test p (mem_range.mpr h) hp)

private theorem supports {v : ℕ} (hv : 0 < v) (hc : Nat.Coprime 2310 v)
    (he : 2*sigma 1 v = 3*(v+1)) :
    11 ≤ v.primeFactors.card ∧ (¬13 ∣ v → 14 ≤ v.primeFactors.card) := by
  have h1 : v ≠ 1 := by
    rintro rfl
    revert he
    decide
  have hp := Nat.minFac_prime h1
  have hm := factor_lower hc hp (Nat.minFac_dvd v)
  refine ⟨many_13 hv he hm, fun hn => many_17 hv he ?_⟩
  by_contra! h
  have test : ∀ i ∈ Ico 13 17, Nat.Prime i → i = 13 := by decide
  exact hn (test _ (mem_Ico.mpr ⟨hm,h⟩) hp ▸ Nat.minFac_dvd v)

private theorem strip {v p : ℕ} (hv : 0 < v) (hc : Nat.Coprime 2310 v)
    (he : 2*sigma 1 v = 3*(v+1)) (hmem : p ∈ v.primeFactors) :
    let a := v.factorization p
    ∃ m : ℕ, v = p^a*m ∧ 1 < m ∧ Nat.Coprime 2310 m ∧ p.Coprime m ∧
      m.Coprime (sigma 1 m) ∧ 10 ≤ m.primeFactors.card ∧
      (p ≠ 13 → ¬ 13 ∣ m → 13 ≤ m.primeFactors.card) ∧
      3 < 2*sigma 1 m ∧
      (∑ i ∈ range (a+1), p^i) * (2*sigma 1 m) = 3*(p^a*m+1) := by
  let a := v.factorization p
  let m := v / p^a
  have heq : v = p^a*m := (Nat.ordProj_mul_ordCompl_eq_self v p).symm
  have hd : m ∣ v := ⟨p^a, by rw [mul_comm]; exact heq⟩
  obtain ⟨hp,hpv,_⟩ := Nat.mem_primeFactors.mp hmem
  have ha : 0 < a := hp.factorization_pos_of_dvd hv.ne' hpv
  have hmp : 0 < m := Nat.ordCompl_pos p hv.ne'
  have cp : p.Coprime m := Nat.coprime_ordCompl hp hv.ne'
  have supp : v.primeFactors = {p} ∪ m.primeFactors := by
    calc
      _ = (p^a*m).primeFactors := congrArg Nat.primeFactors heq
      _ = _ := by rw [(cp.pow_left a).primeFactors_mul,Nat.primeFactors_prime_pow ha.ne' hp]
  have hsize : v.primeFactors.card ≤ 1 + m.primeFactors.card := by
    rw [supp]
    simpa using card_union_le ({p} : Finset ℕ) m.primeFactors
  obtain ⟨hs,hs'⟩ := supports hv hc he
  have hs10 : 10 ≤ m.primeFactors.card := by omega
  have hm : 1 < m := by
    by_contra! h
    rw [show m=1 by omega] at hs10
    simp at hs10
  have hsm : sigma 1 v = sigma 1 (p^a) * sigma 1 m :=
    (congrArg (sigma 1) heq).trans (isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left a))
  have hco : v.Coprime (3*(v+1)) :=
    (hc.symm.of_dvd_right (by decide : 3 ∣ 2310)).mul_right
      (Nat.coprime_self_add_right.mpr (by simp))
  rw [← he] at hco
  have hd' : sigma 1 m ∣ 2*sigma 1 v := by
    rw [hsm]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hl : 1 < sigma 1 m := by
    have hne := (sigma_eq_one_iff 1 m).not.mpr hm.ne'
    have := sigma_pos 1 m hmp.ne'
    omega
  refine ⟨m,heq,hm,hc.of_dvd_right hd,cp,(hco.of_dvd_left hd).of_dvd_right hd',
    hs10,?_,by omega,?_⟩
  · intro hp13 hm13
    have hn : ¬13 ∣ v := by
      intro h
      have key := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 13 by decide,h,hv.ne'⟩
      rw [supp] at key
      rcases mem_union.mp key with l | r
      · exact hp13 (mem_singleton.mp l).symm
      · exact hm13 (Nat.mem_primeFactors.mp r).2.1
    have := hs' hn
    omega
  · change (∑ i ∈ range (a+1), p^i) * (2*sigma 1 m) = 3*(p^a*m+1)
    rw [←sigma_one_apply_prime_pow hp,←heq,←he,hsm]
    ring

/-- In the remaining branch, all exponents on the cofactor are at
least two, and each prime involved is larger than the removed prime. -/
private theorem powered_cofactor {v m p a : ℕ} (hv : 0 < v) (hp : Nat.Prime p)
    (hm : p.Coprime m) (hmin : p = v.minFac) (he : v = p^a*m)
    (h : ∀ q ∈ v.primeFactors, v.factorization q ≠ 1) :
    ∀ q ∈ m.primeFactors, p < q ∧ 2 ≤ m.factorization q := by
  intro q hq
  obtain ⟨hq',hqm,hm0⟩ := Nat.mem_primeFactors.mp hq
  have hqv : q ∣ v := he.symm ▸ dvd_mul_of_dvd_right hqm (p^a)
  have hpe : p ≠ q := by
    rintro rfl
    exact hp.coprime_iff_not_dvd.mp hm hqm
  have hl : p ≤ q := hmin.symm ▸ Nat.minFac_le_of_dvd hq'.two_le hqv
  have hh := h q (Nat.mem_primeFactors.mpr ⟨hq',hqv,hv.ne'⟩)
  have hnd : ¬ q ∣ p^a := by
    intro hd
    have : q ∣ p := hq'.dvd_of_dvd_pow hd
    exact hpe ((Nat.prime_dvd_prime_iff_eq hq' hp).mp this).symm
  rw [he,Nat.factorization_mul (pow_pos hp.pos a).ne' hm0,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hh
  have hf := hq'.factorization_pos_of_dvd hm0 hqm
  exact ⟨lt_of_le_of_ne hl hpe,by omega⟩

/-- A factor with exponent one. For each admissible cofactor m,
exclude the exact division giving a new prime p. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Nat.Coprime 2310 m → m.Coprime (sigma 1 m) →
    10 ≤ m.primeFactors.card →
    let x := 2*sigma 1 m
    let D := 3*m-x
    let p := (x-3)/D
    0 < D → 13 ≤ p → p.Prime → p.Coprime m →
    (p ≠ 13 → ¬ 13 ∣ m → 13 ≤ m.primeFactors.card) →
    ¬ D ∣ x-3

/-- All exponents at least two. The least prime p and the full
power of p removed from the solution are recovered from m. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Nat.Coprime 2310 m → m.Coprime (sigma 1 m) →
    10 ≤ m.primeFactors.card →
    let x := 2*sigma 1 m
    let D := 3*m-x
    let p := x/D+1
    let N := x+3*(p-1)
    0 < D → 13 ≤ p → p.Prime → p.Coprime m →
    (p ≠ 13 → ¬ 13 ∣ m → 13 ≤ m.primeFactors.card) →
    (∀ q ∈ m.primeFactors, p < q ∧ 2 ≤ m.factorization q) →
    2 ≤ N.factorization p →
    N / p^(N.factorization p) ≠ x - D*(p-1)

theorem main : H1 → H2 → OMA.R_oeis_a362809_R1.H1 := by
  intro h₁ h₂ n j hn hen hj hr hz hp ha k hk
  by_contra! hw
  obtain ⟨v,hv,hc,he⟩ := wide_to_rough hn hen hj hr hz hp ha hk hw
  by_cases linear : ∃ p ∈ v.primeFactors, v.factorization p = 1
  · obtain ⟨p,hmem,hpow⟩ := linear
    obtain ⟨m,_,hm,hcm,cp,hcop,hsize,hmore,hx,heq⟩ := strip hv hc he hmem
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hmem
    have h13 := factor_lower hc hpr hd
    rw [hpow] at heq
    have ⟨hlt,hdef⟩ := defect (by decide) hx heq
    simp only [pow_one,range_one,sum_singleton,pow_zero,one_mul] at hdef
    have hD : 0 < 3*m-2*sigma 1 m := by omega
    have hmul : 2*sigma 1 m-3 = p*(3*m-2*sigma 1 m) := by omega
    have prime : (2*sigma 1 m-3)/(3*m-2*sigma 1 m) = p := by
      rw [hmul,Nat.mul_div_cancel _ hD]
    have bad := h₁ m hm hcm hcop hsize
    dsimp only at bad
    rw [prime] at bad
    exact bad hD h13 hpr cp hmore (by rw [hmul]; exact dvd_mul_left _ _)
  · push Not at linear
    have hv1 : v ≠ 1 := by rintro rfl; revert he; decide
    let p := v.minFac
    have hpr : p.Prime := Nat.minFac_prime hv1
    have hd : p ∣ v := Nat.minFac_dvd v
    have h13 := factor_lower hc hpr hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hpr,hd,hv.ne'⟩
    have hpow : 2 ≤ v.factorization p := by
      have := hpr.factorization_pos_of_dvd hv.ne' hd
      have := linear p hmem
      omega
    obtain ⟨m,hmul,hm,hcm,cp,hcop,hsize,hmore,hx,heq⟩ := strip hv hc he hmem
    have hrest := powered_cofactor hv hpr cp rfl hmul linear
    obtain ⟨hD,hq,hval,hfree⟩ := repeated_test hpr (by omega) cp hpow hx heq
    have bad := h₂ m hm hcm hcop hsize
    dsimp only at bad
    rw [←hq] at bad
    exact bad hD h13 hpr cp hmore hrest hval hfree

end OMA.R_oeis_a362809_R1_H1_R2
