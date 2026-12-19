import OMAStatements.S_oeis_a090780

/-!
The original disproof in #71489, subsequently shortened in #141602, established that
21 is a period for the Genocchi sequence modulo 21. Here we show that the proposed
lengths on powers of 3, 7 and 21 are incompatible for any rational sequence.
For the Genocchi sequence itself every prime p congruent to 1 modulo 6 gives a
strict overestimate at 3p. The generating series and integrality argument are
adapted from the two cited proofs. See https://oeis.org/A090780.
-/

namespace GenocchiPeriods

open OMA.S_oeis_a090780

def Returns (f : ℕ → ℚ) (m t : ℕ) : Prop :=
  ∃ b, ∀ k ≥ b, f (k + t) ≡ f k [PMOD (m : ℚ)]

noncomputable def leastPeriod (f : ℕ → ℚ) (m : ℕ) :=
  sInf {t : ℕ | 0 < t ∧ Returns f m t}

private theorem realizes {f : ℕ → ℚ} {m t : ℕ} (ht : 0 < t)
    (eq : leastPeriod f m = t) : Returns f m t := by
  let s := {j : ℕ | 0 < j ∧ Returns f m j}
  change sInf s = t at eq
  by_cases hs : s.Nonempty
  · exact eq ▸ (Nat.sInf_mem hs).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at eq
    omega

private theorem multiple {f : ℕ → ℚ} {m t : ℕ} (h : Returns f m t) (j : ℕ) :
    Returns f m (t * j) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun k hk => ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (hb (k + t*j) (by omega)).trans ih

private theorem combine {m n : ℕ} (cop : m.Coprime n) {x y : ℚ}
    (hm : x ≡ y [PMOD (m : ℚ)]) (hn : x ≡ y [PMOD (n : ℚ)]) :
    x ≡ y [PMOD ((m*n : ℕ) : ℚ)] := by
  obtain ⟨u, hu⟩ := AddCommGroup.modEq_iff_zsmul'.mp hm
  obtain ⟨v, hv⟩ := AddCommGroup.modEq_iff_zsmul'.mp hn
  obtain ⟨r, s, hrs⟩ := cop.isCoprime
  have bez : (r : ℚ)*m + (s : ℚ)*n = 1 := by exact_mod_cast hrs
  refine AddCommGroup.modEq_iff_zsmul'.mpr ⟨r*v+s*u, ?_⟩
  simp only [zsmul_eq_mul] at hu hv ⊢
  push_cast
  linear_combination (s : ℚ)*n*hu + (r : ℚ)*m*hv - (y-x)*bez

theorem product_bound {f : ℕ → ℚ} {m n t : ℕ} (cop : m.Coprime n) (ht : 0 < t)
    (hm : Returns f m t) (hn : Returns f n t) : leastPeriod f (m*n) ≤ t := by
  obtain ⟨b, hb⟩ := hm
  obtain ⟨c, hc⟩ := hn
  exact Nat.sInf_le ⟨ht, max b c, fun k hk =>
    combine cop (hb k (le_of_max_le_left hk)) (hc k (le_of_max_le_right hk))⟩

/-- The lengths predicted at these three powers cannot all hold for any rational sequence. -/
theorem incompatible (f : ℕ → ℚ) (e : ℕ) :
    let m := 3^(e+1)
    let n := 7^(e+1)
    ¬ (leastPeriod f m = m ∧ leastPeriod f n = 3*n ∧ leastPeriod f (m*n) = 3*(m*n)) := by
  intro m n
  rintro ⟨a, b, c⟩
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have cop : m.Coprime n := ((by decide : Nat.Coprime 3 7).pow_left _).pow_right _
  have p := multiple (realizes hm a) n
  have q := multiple (realizes (by omega : 0 < 3*n) b) (3^e)
  rw [show 3*n*3^e = m*n by dsimp [m]; ring] at q
  have pos := Nat.mul_pos hm hn
  have bound := product_bound cop pos p q
  omega

end GenocchiPeriods

namespace GenocchiResidues

open Finset PowerSeries OMA.S_oeis_a090780

noncomputable def allG (n : ℕ) : ℚ := 2*(1-2^n)*bernoulli n

private theorem allG_even (k : ℕ) : allG (2*k) = genocchi k := by
  norm_num [allG, genocchi, pow_mul]

theorem exp_sub_one_ne : (exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp at this

noncomputable def Gs : PowerSeries ℚ :=
  2 * bernoulliPowerSeries ℚ - 2 * rescale (2 : ℚ) (bernoulliPowerSeries ℚ)

theorem Gs_mul : Gs * (exp ℚ + 1) = 2 * X := by
  have h1 := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h2 := congrArg (rescale (2 : ℚ)) h1
  have he : rescale (2 : ℚ) (exp ℚ) = exp ℚ * exp ℚ := by
    have := exp_mul_exp_eq_exp_add (A := ℚ) 1 1
    rw [rescale_one, RingHom.id_apply] at this
    norm_num at this
    exact this.symm
  rw [map_mul, map_sub, map_one, rescale_X, he] at h2
  have h3 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
  rw [h3] at h2
  apply mul_right_cancel₀ exp_sub_one_ne
  unfold Gs
  linear_combination (2 * (exp ℚ + 1)) * h1 - 2 * h2

theorem dvd_two_mul (k q : ℕ) (hq : q.Prime) (hd : (q - 1) ∣ 2 * k) :
    (q : ℤ) ∣ 2 * (1 - 4 ^ k) := by
  have := Fact.mk hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  by_cases h2 : q = 2
  · subst h2
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · have hne : (2 : ZMod q) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
    obtain ⟨c, hc⟩ := hd
    have h4 : (4 : ZMod q) ^ k = 1 := by
      rw [show (4 : ZMod q) = 2 ^ 2 by norm_num, ← pow_mul, hc, pow_mul,
        ZMod.pow_card_sub_one_eq_one hne, one_pow]
    rw [h4]
    simp

theorem genocchi_int (k : ℕ) : ∃ g : ℤ, genocchi k = g := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set P := (range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  have hw : ∀ q ∈ P, (2 * (1 - 4 ^ k) : ℚ) / q = (((2 * (1 - 4 ^ k) : ℤ) / q : ℤ) : ℚ) := by
    intro q hq
    simp only [P, mem_filter] at hq
    rw [Int.cast_div (dvd_two_mul k q hq.2.1 hq.2.2)]
    · push_cast; rfl
    · exact_mod_cast hq.2.1.ne_zero
  refine ⟨2 * (1 - 4 ^ k) * z - ∑ q ∈ P, (2 * (1 - 4 ^ k) : ℤ) / q, ?_⟩
  have hb : bernoulli (2 * k) = z - ∑ q ∈ P, (1 : ℚ) / q := by rw [hz]; ring
  unfold genocchi
  rw [hb]
  push_cast
  rw [← sum_congr rfl hw, mul_sub, mul_sum]
  congr 1
  apply sum_congr rfl
  intro q _
  ring

private theorem integral (n : ℕ) : ∃ z : ℤ, allG n = z := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ho
  · rw [← two_mul, allG_even]
    exact genocchi_int k
  · by_cases hn : n = 1
    · subst n
      exact ⟨1, by norm_num [allG, bernoulli_one]⟩
    · refine ⟨0, ?_⟩
      have := ho.pos
      simp [allG, bernoulli_eq_zero_of_odd ho (by omega)]

noncomputable def g (n : ℕ) : ℤ := (integral n).choose

private theorem cast_g (n : ℕ) : (g n : ℚ) = allG n := (integral n).choose_spec.symm

private theorem coefficient (n : ℕ) : coeff n Gs = (g n : ℚ) / n.factorial := by
  rw [cast_g]
  simp only [Gs, ← map_ofNat C 2, map_sub, coeff_C_mul, coeff_rescale,
    bernoulliPowerSeries, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply, allG]
  ring

/-- The integer-valued Genocchi polynomial at x. -/
noncomputable def poly (n x : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), (n.choose i : ℤ)*g i*(x : ℤ)^(n-i)

private theorem translate (n x : ℕ) :
    coeff n (Gs * rescale (x : ℚ) (exp ℚ)) * n.factorial = (poly n x : ℚ) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  unfold poly
  push_cast
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using hi
  rw [coefficient, coeff_rescale, coeff_exp, Nat.cast_choose ℚ hi']
  simp
  field_simp

private theorem shift (n x : ℕ) :
    poly (n+1) (x+1) + poly (n+1) x = 2*(n+1 : ℤ)*x^n := by
  have he : rescale ((x : ℚ) + 1) (exp ℚ) = rescale (x : ℚ) (exp ℚ) * exp ℚ := by
    simpa only [rescale_one, RingHom.id_apply] using (exp_mul_exp_eq_exp_add (A := ℚ) (x : ℚ) 1).symm
  have hs : Gs * rescale ((x : ℚ)+1) (exp ℚ) + Gs * rescale (x : ℚ) (exp ℚ) =
      (2 : PowerSeries ℚ)* (X * rescale (x : ℚ) (exp ℚ)) := by
    rw [he, show (2 : PowerSeries ℚ)*(X * rescale (x : ℚ) (exp ℚ)) =
      (Gs*(exp ℚ+1))*rescale (x : ℚ) (exp ℚ) by rw [Gs_mul]; ring]
    ring
  have hh := congrArg (fun F => coeff (n+1) F * ((n+1).factorial : ℚ)) hs
  change coeff (n+1) _ * _ = coeff (n+1) _ * _ at hh
  rw [map_add, add_mul, ← Nat.cast_succ, translate, translate,
    ← map_ofNat C 2, coeff_C_mul, coeff_succ_X_mul, coeff_rescale, coeff_exp,
    Nat.factorial_succ] at hh
  push_cast at hh
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp at hh
  exact_mod_cast (show (poly (n+1) (x+1) : ℚ) + poly (n+1) x =
    2*((n : ℚ)+1)*x^n by linear_combination hh)

def alternating (m n : ℕ) : ℤ := ∑ i ∈ range m, (-1)^i*(i : ℤ)^n

private theorem telescope (n m : ℕ) :
    (-1 : ℤ)^m * poly (n+1) m =
      poly (n+1) 0 - 2*(n+1)*alternating m n := by
  induction m with
  | zero => simp [alternating]
  | succ m ih =>
    simp only [alternating, sum_range_succ, pow_succ] at *
    linear_combination ih - (-1 : ℤ)^m * shift n m

private theorem at_multiple (n m : ℕ) : (poly n m : ZMod m) = (g n : ZMod m) := by
  unfold poly
  push_cast
  rw [ZMod.natCast_self, sum_range_succ, sum_eq_zero]
  · simp
  · intro i hi
    simp [zero_pow (by have := mem_range.mp hi; omega : n-i ≠ 0)]

private theorem at_zero (n : ℕ) : poly n 0 = g n := by
  unfold poly
  rw [sum_range_succ, sum_eq_zero]
  · simp
  · intro i hi
    simp [zero_pow (by have := mem_range.mp hi; omega : n-i ≠ 0)]

private theorem residue (p n : ℕ) [Fact p.Prime] (oddp : Odd p) :
    (g (n+1) : ZMod p) = (n+1)*(alternating p n : ZMod p) := by
  have h := telescope n p
  rw [oddp.neg_one_pow, at_zero] at h
  have hc := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at hc
  rw [at_multiple] at hc
  have nonzero : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
    have eq := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd
    exact (by decide : ¬ Odd 2) (eq ▸ oddp)
  apply mul_left_cancel₀ nonzero
  linear_combination -hc

/-- Euler's theorem makes p*(p-1)/2 a period at every odd prime. -/
theorem prime_period (p h : ℕ) (hp : p.Prime) (he : p=2*h+1) :
    GenocchiPeriods.Returns genocchi p (p*h) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have oddp : Odd p := ⟨h,he⟩
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
  let n := 2*j+1
  let t := p*h
  have power (x : ZMod p) : x^(n+2*t) = x^n := by
    by_cases hx : x = 0
    · simp [hx, n]
    · rw [pow_add, show 2*t = (p-1)*p by dsimp [t]; rw [he]; simp; ring,
        pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]
  have sums : (alternating p (n+2*t) : ZMod p) = alternating p n := by
    simp [alternating, power]
  have eq : (g ((n+2*t)+1) : ZMod p) = g (n+1) := by
    rw [residue _ _ oddp, residue _ _ oddp, sums]
    simp [t]
  have hz : ((g (n+1) - g (n+2*t+1) : ℤ) : ZMod p) = 0 := by push_cast; rw [eq]; simp
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  have idx : n+1=2*(j+1) := by dsimp [n]; omega
  have idx' : n+2*t+1=2*(j+1+p*h) := by dsimp [n,t]; omega
  rw [idx,idx'] at hq
  apply AddCommGroup.modEq_iff_zsmul'.mpr
  refine ⟨q, ?_⟩
  have hh := congrArg (Int.cast : ℤ → ℚ) hq
  push_cast at hh
  rw [cast_g, cast_g, allG_even, allG_even] at hh
  simpa only [zsmul_eq_mul, mul_comm (q : ℚ)] using hh

end GenocchiResidues
namespace GenocchiResidues

open OMA.S_oeis_a090780 GenocchiPeriods

/-- Every prime congruent to one modulo six yields a specific failed prediction at 3p. -/
theorem triple_prime (p j : ℕ) (hp : p.Prime) (he : p=6*j+1) :
    (periodLength (3*p) : ℚ) ≤ (p : ℚ)*(3*j) ∧
      a (3*p) = 3*((p : ℚ)*(3*j)) := by
  have hj : 0 < j := by have := hp.two_le; omega
  have cop : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd).mpr (by omega)
  have p3 := GenocchiPeriods.multiple (prime_period 3 1 (by decide) rfl) (p*j)
  have pp := prime_period p (3*j) hp (by omega)
  have pos : 0 < p*(3*j) := by have := hp.pos; positivity
  have factor : (3*1)*(p*j) = p*(3*j) := by ring
  rw [factor] at p3
  refine ⟨?_, ?_⟩
  · exact_mod_cast (product_bound cop pos p3 pp)
  · rw [a, Nat.primeFactors_mul (by decide) hp.ne_zero, Nat.prime_three.primeFactors,
      hp.primeFactors]
    have hne : (3 : ℕ) ≠ p := by omega
    simp [hne]
    rw [he]
    push_cast
    ring

theorem unbounded_counterexamples (B : ℕ) :
    ∃ m : ℕ, B < m ∧ Odd m ∧ (periodLength m : ℚ) < a m := by
  obtain ⟨p, hp, big, congr⟩ := Nat.exists_prime_gt_modEq_one B (by decide : 6 ≠ 0)
  change p % 6 = 1 % 6 at congr
  let j := p / 6
  have eq : p = 6*j+1 := by dsimp [j]; omega
  have hj : 0 < j := by have := hp.two_le; omega
  obtain ⟨bound, value⟩ := triple_prime p j hp eq
  refine ⟨3*p, by omega, ⟨3*(3*j)+1, by omega⟩, ?_⟩
  rw [value]
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hj' : (0 : ℚ) < j := by exact_mod_cast hj
  linarith [show 0 < (p : ℚ)*(3*j) by positivity]

end GenocchiResidues

open OMA.S_oeis_a090780 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090780.main) := by
  intro proposed
  obtain ⟨m, _, ⟨n, rfl⟩, h⟩ := GenocchiResidues.unbounded_counterexamples 0
  exact h.ne (proposed n)
