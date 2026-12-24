import OMAReductions.R_Erdos853_erdos_853_parts_ii_R3

-- Reduction Erdos853.erdos_853.parts.ii.R3.H2.R1 of step Erdos853.erdos_853.parts.ii.R3.H2
-- Credit: @NotAnonymous33

namespace OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1

open Filter Nat

/- A smaller initial budget for the descent in Erdős 853(ii).
The progression modulus already absorbs a fixed set of small primes.
Choosing the cutoff at a double-exponential boundary avoids rounding
in the sieve. Passing to the preceding boundary costs only a constant
factor in the allowable logarithmic scale.

Credits: @lastguru-net for the covering, two-site sieve and endpoint
argument in Erdos853.erdos_853.parts.ii.R3.H1, adapting @LordMike's
Brun sieve. This version uses a shorter progression, and an integer
strict power bound in place of the dyadic height argument. -/

/-- The CRT covering with an arbitrarily prescribed fixed initial set of primes. -/
def H1 : Prop :=
  ∀ C T : ℕ, ∀ᶠ y : ℕ in atTop, ∀ d : ℕ, 0 < d → 2 ∣ d → (d:ℝ) ≤ C * Real.log y →
    ∃ W r : ℕ, 0 < W ∧ 8*W ≤ y ∧ (∀ p : ℕ, p.Prime → p ≤ T → p ∣ W) ∧
      r < W ∧ r.Coprime W ∧ (r+d).Coprime W ∧
      ∀ j : ℕ, 0 < j → j < d → ¬ (r+j).Coprime W

/-- Two linear forms in a pre-sieved progression. Only cutoffs at the ends of
the blocks are needed. The length of the search is the twelfth power. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ n M B d : ℕ, 1 ≤ n → (∀ p : ℕ, p.Prime → p ≤ T → p ∣ M) →
    B.Coprime M → (B+d).Coprime M →
    ∃ k ∈ Finset.Icc 1 ((2^2^n)^12), ∀ p : ℕ, p.Prime → p ≤ 2^2^n →
      ¬p ∣ B+M*k ∧ ¬p ∣ (B+d)+M*k

/-- The remaining descent is only for a fixed total in the range 3 to 24.
Its threshold may depend on that total. -/
def H3 : Prop :=
  ∀ t ∈ Finset.Icc 3 24, ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ d : ℕ,
    0 < d → 2 ∣ d → (d : ℝ) ≤ C * Real.log N →
    ∀ a : ℕ, 2 ≤ a → a + d ≤ N → (∀ j : ℕ, 0 < j → j < d → ¬ (a + j).Prime) →
      a.primeFactorsList.length + (a + d).primeFactorsList.length = t →
      ∃ b : ℕ, 2 ≤ b ∧ b + d ≤ N ∧ (∀ j : ℕ, 0 < j → j < d → ¬ (b + j).Prime) ∧
        b.primeFactorsList.length + (b + d).primeFactorsList.length < t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos853.erdos_853.parts.ii.R3.H1.lean#L2782-L2796 (via LTS Wiki)
theorem factor_budget {a y : ℕ} (ha : 0 < a) (hy : 1 < y)
    (size : a < y^13) (rough : ∀ p : ℕ, p.Prime → p ≤ y → ¬p ∣ a) :
    a.primeFactorsList.length ≤ 12 := by
  have prod_bound (s : List ℕ) (large : ∀ p ∈ s, y ≤ p) : y^s.length ≤ s.prod := by
    induction s with
    | nil => simp
    | cons p s ih =>
      rw [List.length_cons, List.prod_cons, pow_succ, mul_comm (y^s.length)]
      exact Nat.mul_le_mul (large p (List.mem_cons_self ..))
        (ih fun q h => large q (List.mem_cons_of_mem _ h))
  have compare := prod_bound a.primeFactorsList (fun p h => by
    by_contra! small
    exact rough p (prime_of_mem_primeFactorsList h) small.le (dvd_of_mem_primeFactorsList h))
  rw [prod_primeFactorsList ha.ne'] at compare
  have := (pow_lt_pow_iff_right₀ hy).mp (compare.trans_lt size)
  omega

/-- Choose y = 2^(2^n) with y^13 ≤ N < y^26. -/
theorem scale (N : ℕ) (start : (2^2^1)^13 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ (2^2^n)^13 ≤ N ∧ N < (2^2^n)^26 := by
  have ex : ∃ k : ℕ, N < (2^2^k)^13 := by
    refine ⟨N, ?_⟩
    exact (Nat.lt_two_pow_self (n:=N)).trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.lt_two_pow_self (n:=N)).le).trans
        (Nat.le_self_pow (by decide) _))
  have hi := Nat.find_spec ex
  have bigger : 1 < Nat.find ex := by
    by_contra! h
    have small : (2^2^Nat.find ex)^13 ≤ (2^2^1)^13 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) h)) _
    exact (not_le_of_gt hi) (small.trans start)
  let n := Nat.find ex - 1
  have eq : Nat.find ex = n+1 := by dsimp [n]; omega
  refine ⟨n,by omega,le_of_not_gt (Nat.find_min ex (show n < Nat.find ex by omega)),?_⟩
  rw [eq,pow_succ 2 n,pow_mul (2:ℕ) (2^n),←pow_mul] at hi
  exact hi

theorem bounded (cover : H1) (sieve : H2) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → 2 ∣ d → (d : ℝ) ≤ C * Real.log N →
      ∃ b : ℕ, 2 ≤ b ∧ b+d ≤ N ∧ (∀ j : ℕ, 0 < j → j < d → ¬ (b+j).Prime) ∧
        b.primeFactorsList.length ≤ 12 ∧ (b+d).primeFactorsList.length ≤ 12 := by
  obtain ⟨T,avoid⟩ := sieve
  obtain ⟨Y,choose⟩ := eventually_atTop.1 (cover (26*C) T)
  filter_upwards [eventually_ge_atTop ((2^2^1)^13),eventually_ge_atTop (Y^26)] with N st nY
  intro d hd even size
  obtain ⟨n,hn,fit,near⟩ := scale N st
  let y : ℕ := 2^2^n
  change y^13 ≤ N at fit
  change N < y^26 at near
  have hy : 1 < y := one_lt_pow₀ (by decide) (by positivity)
  have yY : Y ≤ y := by
    by_contra! h
    exact (not_le_of_gt near) ((Nat.pow_le_pow_left h.le _).trans nY)
  have npos : 0 < (N:ℝ) := by
    exact_mod_cast (show 0 < N from lt_of_lt_of_le (by positivity : 0 < y^13) fit)
  have logs : Real.log N ≤ 26 * Real.log y := by
    have h := Real.log_le_log npos (show (N:ℝ) ≤ (y:ℝ)^26 by exact_mod_cast near.le)
    simpa [Real.log_pow] using h
  have len : (d:ℝ) ≤ ((26*C:ℕ):ℝ)*Real.log y := by
    push_cast
    linarith only [size, mul_le_mul_of_nonneg_left logs (Nat.cast_nonneg C (α:=ℝ))]
  obtain ⟨W,r,pos,tiny,pre,base,left,right,gap⟩ := choose y yY d hd even len
  have short : d ≤ W := by
    by_contra! bad
    exact gap W pos bad (by simpa only [Nat.coprime_add_self_left] using left)
  obtain ⟨k,hk,clean⟩ := avoid n W r d hn pre left right
  obtain ⟨k1,ku⟩ := Finset.mem_Icc.mp hk
  change k ≤ y^12 at ku
  let b := r+W*k
  have lo : W ≤ b := by
    have := Nat.mul_le_mul_left W k1
    dsimp [b]
    omega
  have two : 2 ≤ b := by
    have dv := Nat.le_of_dvd hd even
    omega
  have upper : b+d < y^13 := by
    have u := Nat.mul_le_mul_left W ku
    have a := Nat.mul_le_mul_right (y^12) tiny
    have t : W ≤ W*y^12 := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ]
    dsimp [b]
    nlinarith only [pos,base,short,u,a,t]
  have bm : b ≡ r [MOD W] := by simp [b,Nat.ModEq]
  have eq : b+d = (r+d)+W*k := by dsimp [b]; omega
  refine ⟨b,two,upper.le.trans fit,?_,factor_budget (by omega) hy (by omega)
    (fun p hp ps => (clean p hp ps).1),factor_budget (by omega) hy upper ?_⟩
  · intro j jp jd pr
    have unit : (b+j).Coprime W :=
      pr.coprime_iff_not_dvd.mpr fun dvd => (by have := Nat.le_of_dvd pos dvd; omega)
    apply gap j jp jd
    change (r+j).gcd W = 1
    rw [←(bm.add_right j).gcd_eq]
    exact unit
  · intro p pp ps
    rw [eq]
    exact (clean p pp ps).2

theorem main : H1 → H2 → H3 → OMA.R_Erdos853_erdos_853_parts_ii_R3.H2 := by
  intro cover sieve small C
  have together : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Finset.Icc 3 24, ∀ d : ℕ,
      0 < d → 2 ∣ d → (d : ℝ) ≤ C * Real.log N →
      ∀ a : ℕ, 2 ≤ a → a + d ≤ N → (∀ j : ℕ, 0 < j → j < d → ¬ (a + j).Prime) →
        a.primeFactorsList.length + (a + d).primeFactorsList.length = t →
        ∃ b : ℕ, 2 ≤ b ∧ b + d ≤ N ∧ (∀ j : ℕ, 0 < j → j < d → ¬ (b + j).Prime) ∧
          b.primeFactorsList.length + (b + d).primeFactorsList.length < t :=
    (eventually_all_finset _).2 fun t ht => small t ht C
  filter_upwards [bounded cover sieve C,together] with N supply improve
  intro d hd he len a lo hi gap total more _
  by_cases h : total ≤ 24
  · exact improve total (Finset.mem_Icc.mpr ⟨more,h⟩) d hd he len a lo hi gap rfl
  obtain ⟨b,hb,bN,bi,l,r⟩ := supply d hd he len
  exact ⟨b,hb,bN,bi,by omega⟩

end OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1
