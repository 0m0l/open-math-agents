import OMAStatements.S_mo_216271

-- Problem: mo-216271
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_216271
open Finset

namespace SymPower

variable {α β : ℕ → ℂ} {r j p l : ℕ} {t : ℝ} {s : ℂ}

lemma dir_eq (f g : ℕ → ℂ) : dirMul f g = LSeries.convolution f g := by
  rw [LSeries.convolution_def]
  funext n
  exact (Nat.sum_divisorsAntidiagonal fun i j => f i * g j).symm

-- At a prime power, weighted Dirichlet convolution is the Cauchy product.
lemma pp_mul (hp : p.Prime) (f g : ℕ → ℂ) (z : ℂ) (m : ℕ) :
    dirMul f g (p ^ m) * z ^ m =
      ∑ i ∈ range (m + 1), (f (p ^ i) * z ^ i) * (g (p ^ (m - i)) * z ^ (m - i)) := by
  rw [dirMul, Nat.sum_divisors_prime_pow hp, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.pow_div hi' hp.pos, mul_mul_mul_comm (f _) (z ^ i), ← pow_add, Nat.add_sub_of_le hi']

lemma sat_pp (hp : p.Prime) (m : ℕ) :
    satakeFactor α β r j (p ^ m) = (α p ^ j * β p ^ (r - j)) ^ m := by
  rw [satakeFactor, if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (by simp)]

lemma aux_one (α β : ℕ → ℂ) (r l : ℕ) : symPowAux α β r l 1 = 1 := by
  induction l with
  | zero => simp [symPowAux]
  | succ l ih => simp [symPowAux, dirMul, satakeFactor, ih]

lemma aux_prime (hp : p.Prime) (α β : ℕ → ℂ) (r l : ℕ) :
    symPowAux α β r l p = ∑ j ∈ range l, α p ^ j * β p ^ (r - j) := by
  induction l with
  | zero => simp [symPowAux, hp.ne_one]
  | succ l ih =>
    have ha : satakeFactor α β r l p = α p ^ l * β p ^ (r - l) := by
      simpa using sat_pp (α := α) (β := β) (r := r) (j := l) hp 1
    have hb : satakeFactor α β r l 1 = 1 := by simp [satakeFactor]
    simp [symPowAux, dirMul, hp.divisors, Ne.symm hp.ne_one, Nat.div_self hp.pos,
      ha, hb, aux_one, ih, sum_range_succ]

lemma sat_bound (h : ∀ p : ℕ, p.Prime → ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ t)
    {n : ℕ} (hn : n ≠ 0) : ‖satakeFactor α β r j n‖ ≤ (n : ℝ) ^ t := by
  rw [satakeFactor, if_neg hn, Finsupp.prod, norm_prod]
  calc
    _ ≤ ∏ p ∈ n.factorization.support, ((p : ℝ) ^ n.factorization p) ^ t := by
      refine prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => ?_
      rw [norm_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm _ t,
        Real.rpow_mul_natCast (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (h p (Nat.prime_of_mem_primeFactors hp)) _
    _ = _ := by
      rw [Real.finset_prod_rpow _ _ (by intros; positivity)]
      congr 1
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn

-- Control one multiplicative factor at a time, then convolve.
lemma global_aux (h : ∀ j ≤ r, ∀ p : ℕ, p.Prime →
      ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ t)
    (hs : 1 + t < s.re) (hl : l ≤ r + 1) :
    LSeriesSummable (symPowAux α β r l) s := by
  induction l with
  | zero =>
    change Summable (LSeries.term LSeries.delta s)
    rw [funext (LSeries.term_delta s)]
    exact (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).summable
  | succ l ih =>
    rw [symPowAux, dir_eq]
    refine LSeriesSummable.convolution ?_ (ih (by omega))
    refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n hn => ?_⟩
    rw [one_mul, add_sub_cancel_left]
    exact sat_bound (h l (by omega)) hn

lemma global_sum (h : ∀ j ≤ r, ∀ p : ℕ, p.Prime →
      ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ t)
    (hs : 1 + t < s.re) :
    Summable (fun n : ℕ => ‖symPowCoeff α β r n * (n : ℂ) ^ (-s)‖) := by
  have hz : symPowCoeff α β r 0 = 0 := by simp [symPowCoeff, symPowAux, dirMul]
  have hx : Summable (LSeries.term (symPowCoeff α β r) s) :=
    global_aux h hs le_rfl
  rw [funext (LSeries.term_def₀ hz s)] at hx
  exact hx.norm

lemma local_aux (hp : p.Prime) {z : ℂ}
    (h : ∀ j ≤ r, ‖α p ^ j * β p ^ (r - j) * z‖ < 1) (hl : l ≤ r + 1) :
    HasSum (fun m : ℕ => symPowAux α β r l (p ^ m) * z ^ m)
      (∏ j ∈ range l, (1 - α p ^ j * β p ^ (r - j) * z)⁻¹) := by
  induction l with
  | zero =>
    simp only [symPowAux, pow_eq_one_iff_right hp.ne_one, prod_range_zero, ite_mul,
      zero_mul, one_mul]
    simpa using hasSum_single (f := fun m : ℕ => if m = 0 then z ^ m else 0) 0
      (fun m hm => if_neg hm)
  | succ l ih =>
    have hg := hasSum_geometric_of_norm_lt_one (h l (by omega))
    have ht := ih (by omega)
    have ha := hasSum_sum_range_mul_of_summable_norm hg.summable.norm ht.summable.norm
    rw [hg.tsum_eq, ht.tsum_eq] at ha
    rw [prod_range_succ, mul_comm]
    simp_rw [symPowAux, pp_mul hp, sat_pp hp, ← mul_pow]
    exact ha

lemma ratio_lt (h : ∀ j ≤ r, ∀ p : ℕ, p.Prime →
      ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ t)
    (hp : p.Prime) (hs : 1 + t < s.re) (hj : j ≤ r) :
    ‖α p ^ j * β p ^ (r - j) * (p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h j hj p hp) (by positivity)) ?_
  rw [← Real.rpow_add (by exact_mod_cast hp.pos : 0 < (p : ℝ))]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

lemma prime_bound (h : ∀ j ≤ r, ∀ p : ℕ, p.Prime →
      ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ t)
    (hp : p.Prime) :
    ‖symPowCoeff α β r p‖ ≤ (r + 1 : ℝ) * (p : ℝ) ^ t := by
  rw [symPowCoeff, aux_prime hp]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := range (r + 1))
    (fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj)) p hp)

lemma local_sum (h : ∀ j ≤ r, ∀ p : ℕ, p.Prime →
      ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ t)
    (hp : p.Prime) (hs : 1 + t < s.re) :
    ∑' m : ℕ, symPowCoeff α β r (p ^ m) * (p : ℂ) ^ (-(m : ℂ) * s) =
      ∏ j ∈ range (r + 1), (1 - α p ^ j * β p ^ (r - j) * (p : ℂ) ^ (-s))⁻¹ := by
  simp_rw [neg_mul, ← mul_neg, Complex.cpow_nat_mul]
  exact (local_aux hp (fun _ hj => ratio_lt h hp hs hj) le_rfl).tsum_eq

lemma weights {a : ℝ}
    (h : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ (p : ℝ) ^ a ∧ ‖β p‖ ≤ (p : ℝ) ^ a)
    (hj : j ≤ r) (hp : p.Prime) :
    ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ (a * r) := by
  rw [norm_mul, norm_pow, norm_pow, Real.rpow_mul_natCast (by positivity)]
  calc
    _ ≤ ((p : ℝ) ^ a) ^ j * ((p : ℝ) ^ a) ^ (r - j) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h p hp).1 _)
        (pow_le_pow_left₀ (norm_nonneg _) (h p hp).2 _) (by positivity) (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj]

lemma extremal_prime (a : ℝ) (r : ℕ) (hp : p.Prime) :
    symPowCoeff (fun n => ((n : ℝ) ^ a : ℝ)) (fun n => ((n : ℝ) ^ a : ℝ)) r p =
      ((r + 1 : ℝ) * (p : ℝ) ^ (a * r) : ℝ) := by
  rw [symPowCoeff, aux_prime hp]
  push_cast
  rw [Real.rpow_mul_natCast (by positivity)]
  simp only [Complex.ofReal_pow]
  trans ∑ _j ∈ range (r + 1), ((↑((p : ℝ) ^ a) : ℂ) ^ r)
  · refine sum_congr rfl fun j hj => ?_
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  · simp

-- At the boundary the prime terms alone contribute (r + 1) / p.
lemma sharp (a : ℝ) (r : ℕ) :
    ¬ Summable (fun n : ℕ =>
      ‖symPowCoeff (fun p => ((p : ℝ) ^ a : ℝ)) (fun p => ((p : ℝ) ^ a : ℝ))
        r n * (n : ℂ) ^ (-(1 + (↑(a * r) : ℂ)))‖) := by
  intro h
  apply Nat.Primes.not_summable_one_div
  refine (h.comp_injective (i := fun p : Nat.Primes => p.val) Subtype.val_injective).of_nonneg_of_le
    (fun _ => by positivity) ?_
  rintro ⟨p, hp⟩
  unfold Function.comp
  simp only [extremal_prime a r hp, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (r + 1 : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) ^ (a * r)),
    Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Complex.add_re, Complex.one_re,
    Complex.ofReal_re]
  rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast hp.pos : 0 < (p : ℝ)),
    show a * r + -(1 + a * r) = -1 by ring, Real.rpow_neg_one, one_div]
  exact le_mul_of_one_le_left (by positivity) (by simp)

end SymPower

open SymPower

theorem OMA.solution : type_of% @OMA.S_mo_216271.main := by
  intro k r _
  dsimp only
  rw [show ((k : ℝ) - 1) * r / 2 = ((k : ℝ) - 1) / 2 * r by ring]
  refine ⟨?_, ?_, sharp _ _⟩
  · intro α β h
    have hw := fun j (hj : j ≤ r) p (hp : Nat.Prime p) => weights h hj hp
    exact ⟨fun _ hp => prime_bound hw hp, fun _ hs => global_sum hw hs,
      fun _ hp _ hs => local_sum hw hp hs⟩
  · intro α β h
    have hb : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ (p : ℝ) ^ (0 : ℝ) ∧
        ‖β p‖ ≤ (p : ℝ) ^ (0 : ℝ) := by simpa using h
    have hw := fun j (hj : j ≤ r) p (hp : Nat.Prime p) => weights hb hj hp
    constructor
    · intro p hp
      simpa using prime_bound hw hp
    · intro s hs
      exact global_sum hw (by simpa using hs)
