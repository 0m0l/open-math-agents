import OMAReductions.R_oeis_a360589_R1
import Mathlib

/-!
# An effective finiteness theorem for squareful records of A355432

Credit: @Valdemar1703. The smooth cofactor identity and the asymptotic
record-shape argument are due to @minimumnz (parent reduction, PR 133705).
We use two finite generating-function bounds. One forces a large support
at a record. The other gives too few smooth integers with large divisor
counts to support a squareful record. The proof does not assume any
asymptotic estimates for smooth numbers.
-/

namespace RadRecord
open Finset OMA.S_oeis_a360589

/- The smooth cofactors up to the cutoff. -/
lemma mem_smooth {P : Finset ℕ} {S t : ℕ} :
    t ∈ ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ P) ↔ 0 < t ∧ t ≤ S ∧ t.primeFactors ⊆ P := by
  simp only [mem_filter, mem_Icc, Nat.one_le_iff_ne_zero,
    ← Nat.pos_iff_ne_zero, and_assoc]

lemma score {n S : ℕ} (hn : 0 < n) (h : rad n * S = n) :
    ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors).card = f n + S.divisors.card := by
  have hs : 0 < S := by by_contra! h'; rw [show S = 0 by omega, mul_zero] at h; omega
  have hd : S ∣ n := h ▸ dvd_mul_left _ _
  have sub : S.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd hn.ne'
  have eq : ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors).filter (· ∣ S) = S.divisors := by
    ext x
    rw [mem_filter, mem_smooth, Nat.mem_divisors]
    exact ⟨fun h' => ⟨h'.2,hs.ne'⟩,fun h' =>
      ⟨⟨Nat.pos_of_dvd_of_pos h'.1 hs, Nat.le_of_dvd hs h'.1,
        (Nat.primeFactors_mono h'.1 hs.ne').trans sub⟩,h'.1⟩⟩
  have hf : f n = ((Icc 1 S).filter (fun t => t.primeFactors ⊆ n.primeFactors ∧ ¬ t ∣ S)).card :=
    OMA.R_oeis_a360589_R1.smooth_nondivisors hn h
  have hc := Finset.card_filter_add_card_filter_not (s := ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors)) (· ∣ S)
  rw [eq] at hc
  rw [hf, ←hc]
  simp only [Finset.filter_filter, add_comm]

lemma alt_score {P : Finset ℕ} {S : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : 0 < S) (hS : S.primeFactors ⊆ P) :
    ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ P).card = f ((∏ p ∈ P, p) * S) + S.divisors.card := by
  have hpos : 0 < ∏ p ∈ P, p := prod_pos fun p h => (hp p h).pos
  have he : ((∏ p ∈ P, p) * S).primeFactors = P := by
    rw [Nat.primeFactors_mul hpos.ne' hs.ne', Nat.primeFactors_prod hp,
      Finset.union_eq_left.mpr hS]
  have hrad : rad ((∏ p ∈ P, p) * S) = ∏ p ∈ P, p := by simp [rad,he]
  simpa only [he] using score (Nat.mul_pos hpos hs) (by rw [hrad])

/-- The gap to a lower divisor count has to be paid for by
other smooth numbers of comparably large divisor count. -/
lemma rank_gap {n S : ℕ} (hn : IsRecord n) (h : rad n * S = n) :
    S.divisors.card ≤ 2 * (((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors).filter
      (fun t => S.divisors.card ≤ 2 * t.divisors.card)).card := by
  let A := ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors)
  let good := fun t : ℕ => S.divisors.card ≤ 2 * t.divisors.card
  let B := A.filter (fun t => ¬ good t)
  have he : (A.filter good).card + B.card = A.card :=
    Finset.card_filter_add_card_filter_not good
  have hn0 : 0 < n := hn.1
  have hs : A.card = f n + S.divisors.card := score hn0 h
  change _ ≤ 2 * (A.filter good).card
  by_contra! hsmall
  have hb : B.Nonempty := card_pos.mp (by omega)
  let t := B.max' hb
  obtain ⟨htA,htb⟩ := mem_filter.mp (show t ∈ B from max'_mem _ _)
  have hlt : 2 * t.divisors.card < S.divisors.card := lt_of_not_ge htb
  obtain ⟨ht,hle,hsub⟩ := mem_smooth.mp htA
  have htS : t < S := lt_of_le_of_ne hle fun e => by rw [e] at hlt; omega
  have hB : B ⊆ ((Icc 1 t).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors) := by
    intro x hx
    obtain ⟨hx0,_,hxP⟩ := mem_smooth.mp (mem_filter.mp hx).1
    exact mem_smooth.mpr ⟨hx0,le_max' _ _ hx,hxP⟩
  have hc := card_le_card hB
  have hh : ∀ p ∈ n.primeFactors, Nat.Prime p := fun _ h' => Nat.prime_of_mem_primeFactors h'
  rw [alt_score hh ht hsub] at hc
  have hp : 0 < rad n := prod_pos fun p h' => (hh p h').pos
  have hm := hn.2 (rad n * t) (Nat.mul_pos hp ht)
    ((Nat.mul_lt_mul_of_pos_left htS hp).trans_eq h)
  change f ((∏ p ∈ n.primeFactors, p) * t) < f n at hm
  omega

lemma rank_moment {n S : ℕ} (hn : IsRecord n) (h : rad n * S = n) :
    (S.divisors.card : ℝ)^15 ≤
      2^15 * ∑ t ∈ ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors), (t.divisors.card : ℝ)^14 := by
  let A := ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors)
  let B := A.filter fun t => S.divisors.card ≤ 2 * t.divisors.card
  have hc : (S.divisors.card : ℝ) ≤ 2 * B.card := by exact_mod_cast rank_gap hn h
  have hx : (S.divisors.card : ℝ) ^ 14 * B.card ≤
      ∑ t ∈ A, (2 * t.divisors.card : ℝ)^14 := by
    calc
      _ = ∑ _t ∈ B, (S.divisors.card : ℝ) ^ 14 := by simp [mul_comm]
      _ ≤ ∑ t ∈ B, (2 * t.divisors.card : ℝ)^14 := by
        exact Finset.sum_le_sum fun t ht =>
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (mem_filter.mp ht).2) 14
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  calc
    _ = (S.divisors.card : ℝ) ^ 14 * S.divisors.card := pow_succ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * ((S.divisors.card : ℝ) ^ 14 * B.card) := by ring
    _ ≤ 2 * (∑ t ∈ A, (2 * t.divisors.card : ℝ)^14) := by gcongr
    _ = _ := by simp only [A, mul_pow, ← Finset.mul_sum]; ring

lemma exp_zero {p t : ℕ} (h : p ∉ t.primeFactors) : t.factorization p = 0 := by
  by_contra hn
  exact h (Finsupp.mem_support_iff.mpr hn)

lemma factor_form {P : Finset ℕ} {t : ℕ} (ht : 0 < t) (h : t.primeFactors ⊆ P) :
    (∏ p ∈ P, p ^ t.factorization p) = t := by
  rw [← prod_subset h (fun p _ hp => by rw [exp_zero hp, pow_zero])]
  exact Nat.prod_factorization_pow_eq_self ht.ne'

lemma tau_form {P : Finset ℕ} {t : ℕ} (ht : 0 < t) (h : t.primeFactors ⊆ P) :
    (∏ p ∈ P, (t.factorization p + 1)) = t.divisors.card := by
  rw [← prod_subset h (fun p _ hp => by rw [exp_zero hp, zero_add])]
  exact (Nat.card_divisors ht.ne').symm

lemma tau_large {n S : ℕ} (hs : 0 < S) (h : rad n ∣ S) :
    2 ^ n.primeFactors.card ≤ S.divisors.card := by
  have sub := (Nat.prod_primeFactors_dvd_iff hs.ne').mp h
  calc
    _ ≤ 2 ^ S.primeFactors.card := Nat.pow_le_pow_right (by decide) (card_le_card sub)
    _ = ∏ _p ∈ S.primeFactors, (2 : ℕ) := by simp
    _ ≤ _ := by
      rw [Nat.card_divisors hs.ne']
      exact prod_le_prod' fun p hp => by
        have hn : S.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
        omega

lemma restricted_exp {t n : ℕ} (ht : 0 < t) (hle : t ≤ n)
    (hs : t.primeFactors ⊆ n.primeFactors) {p : ℕ} (hp : p ∈ n.primeFactors) :
    t.factorization p ≤ Nat.log 2 n := by
  have hd : p ^ t.factorization p ∣ t := by
    conv_rhs => rw [← factor_form ht hs]
    exact Finset.dvd_prod_of_mem _ hp
  exact Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _).trans
      ((Nat.le_of_dvd ht hd).trans hle))

lemma exponent_budget {n S d t : ℕ} (_hn : 0 < n) (he : rad n * S = n)
    (hd : 0 < d) (ht : t ∈ ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors)) :
    (n.primeFactors.filter fun p => 2^d ≤ p).card + (∑ p ∈ (n.primeFactors.filter fun p => 2^d ≤ p), t.factorization p) ≤ Nat.log 2 n / d := by
  obtain ⟨ht0,htS,hP⟩ := mem_smooth.mp ht
  have hh : (n.primeFactors.filter fun p => 2^d ≤ p) ⊆ n.primeFactors := filter_subset _ _
  have bound : 2 ^ ((n.primeFactors.filter fun p => 2^d ≤ p).card * d + (∑ p ∈ (n.primeFactors.filter fun p => 2^d ≤ p), t.factorization p)*d) ≤ n := by
    rw [pow_add]
    refine le_trans (b := rad n * t) ?_ ((Nat.mul_le_mul_left _ htS).trans_eq he)
    apply Nat.mul_le_mul
    · rw [mul_comm, pow_mul, ← Finset.prod_const]
      exact le_trans (prod_le_prod' fun p hp => (mem_filter.mp hp).2)
        (Nat.le_of_dvd (show 0 < rad n from
          prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
          (Finset.prod_dvd_prod_of_subset _ _ _ hh))
    · rw [mul_comm, pow_mul, ← Finset.prod_pow_eq_pow_sum]
      apply le_trans (b := ∏ p ∈ (n.primeFactors.filter fun p => 2^d ≤ p), p ^ t.factorization p)
      · exact prod_le_prod' fun p hp => Nat.pow_le_pow_left (mem_filter.mp hp).2 _
      apply Nat.le_of_dvd ht0
      conv_rhs => rw [← factor_form ht0 hP]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hh
  rw [Nat.le_div_iff_mul_le hd, add_mul]
  exact Nat.le_log_of_pow_le (by decide) bound

lemma generating_product {n S : ℕ} (hS : S ≤ n)
    (w : ℕ → ℕ → ℝ) (hw : ∀ p j, 0 ≤ w p j) :
    (∑ t ∈ ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors), ∏ p ∈ n.primeFactors, w p (t.factorization p)) ≤
      ∏ p ∈ n.primeFactors, ∑ j ∈ range (Nat.log 2 n + 1), w p j := by
  classical
  let P := n.primeFactors
  let g : ℕ → P → ℕ := fun t p => t.factorization p.val
  let W : (P → ℕ) → ℝ := fun v => ∏ p : P, w p.val (v p)
  let A := ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ P)
  let R : P → Finset ℕ := fun _ => range (Nat.log 2 n + 1)
  have ginj : Set.InjOn g A := by
    intro t ht u hu e
    obtain ⟨ht0,_,htP⟩ := mem_smooth.mp ht
    obtain ⟨hu0,_,huP⟩ := mem_smooth.mp hu
    exact (factor_form ht0 htP).symm.trans ((Finset.prod_congr rfl fun p hp => by
      have hh : t.factorization p = u.factorization p := congrFun e ⟨p,hp⟩
      rw [hh]).trans (factor_form hu0 huP))
  have sub : A.image g ⊆ Fintype.piFinset R := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨ht0,htS,htP⟩ := mem_smooth.mp ht
    exact Fintype.mem_piFinset.mpr fun p => mem_range.mpr
      (Nat.lt_succ_iff.mpr (restricted_exp ht0 (htS.trans hS) htP p.property))
  calc
    _ = ∑ v ∈ A.image g, W v := by
      rw [sum_image ginj]
      exact sum_congr rfl fun t _ => Finset.prod_subtype P (fun _ => Iff.rfl)
        (fun p => w p (t.factorization p))
    _ ≤ ∑ v ∈ Fintype.piFinset R, W v := sum_le_sum_of_subset_of_nonneg sub
        fun _ _ _ => prod_nonneg fun _ _ => hw _ _
    _ = _ := by
      rw [Finset.prod_subtype P (fun _ => Iff.rfl) (fun p => ∑ j ∈ range
        (Nat.log 2 n + 1), w p j)]
      exact (Finset.prod_univ_sum R (fun p j => w p.val j)).symm

lemma one_cost {n S d t a : ℕ} (hn : 0 < n) (he : rad n * S = n)
    (hd : 0 < d) (ht : t ∈ ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors)) {z : ℝ} (hz : 1 ≤ z) :
    (t.divisors.card : ℝ)^a * z^(n.primeFactors.filter fun p => 2^d ≤ p).card ≤
      z^(Nat.log 2 n / d) * ∏ p ∈ n.primeFactors,
        ((t.factorization p : ℝ)+1)^a / (if 2^d ≤ p then z^(t.factorization p) else 1) := by
  obtain ⟨ht0,_,htP⟩ := mem_smooth.mp ht
  have hz0 : 0 < z := by linarith
  rw [Finset.prod_div_distrib, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow, ← tau_form ht0 htP, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  rw [mul_comm (z ^ (Nat.log 2 n / d))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (exponent_budget hn he hd ht))
    (by positivity)

lemma one_weight {a d p L : ℕ} {z C : ℝ}
    (hC : (∑ j ∈ range (L+1), ((j:ℝ)+1)^a / z^j) ≤ C) :
    (∑ j ∈ range (L+1), ((j:ℝ)+1)^a / (if 2^d ≤ p then z^j else 1)) ≤
      if 2^d ≤ p then C else ((L:ℝ)+1)^(a+1) := by
  by_cases h : 2^d ≤ p
  · simpa [h] using hC
  simp only [h, ↓reduceIte, div_one]
  calc
    _ ≤ ∑ _j ∈ range (L+1), ((L:ℝ)+1)^a :=
      sum_le_sum fun j hj => by
        have hle : (j:ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
        gcongr
    _ = _ := by simp [pow_succ, mul_comm]

/-- The factor 2^d separates cheap small primes from the primes
whose exponents share a common total budget. -/
lemma smooth_moment {n S d a : ℕ} (hn : 0 < n) (he : rad n * S = n)
    (hd : 0 < d) {z C : ℝ} (hz : 1 ≤ z) (hc : 0 ≤ C)
    (hC : (∑ j ∈ range (Nat.log 2 n + 1), ((j:ℝ)+1)^a / z^j) ≤ C) :
    (∑ t ∈ ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors), (t.divisors.card : ℝ)^a) * z^(n.primeFactors.filter fun p => 2^d ≤ p).card ≤
      z^(Nat.log 2 n / d) * (C^(n.primeFactors.filter fun p => 2^d ≤ p).card *
        ((Nat.log 2 n:ℝ)+1)^((a+1)*2^d)) := by
  let w := fun p j : ℕ => ((j:ℝ)+1)^a / (if 2^d ≤ p then z^j else 1)
  have hz0 : 0 < z := by linarith
  have hw : ∀ p j, 0 ≤ w p j := by
    intro p j
    unfold w
    split <;> positivity
  have hS : S ≤ n := Nat.le_of_dvd hn (he ▸ dvd_mul_left _ _)
  have hb : (n.primeFactors.filter fun p => ¬2^d ≤ p).card ≤ 2^d := by
    refine le_trans (Finset.card_le_card (t := range (2^d)) ?_) (card_range _).le
    intro p hp
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  calc
    _ ≤ z^(Nat.log 2 n / d) * ∑ t ∈ ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors),
        ∏ p ∈ n.primeFactors, w p (t.factorization p) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact sum_le_sum fun t ht => one_cost hn he hd ht hz
    _ ≤ z^(Nat.log 2 n / d) * ∏ p ∈ n.primeFactors, ∑ j ∈ range (Nat.log 2 n + 1), w p j :=
      mul_le_mul_of_nonneg_left (generating_product hS w hw) (by positivity)
    _ ≤ z^(Nat.log 2 n / d) * ∏ p ∈ n.primeFactors,
        (if 2^d ≤ p then C else ((Nat.log 2 n:ℝ)+1)^(a+1)) :=
      mul_le_mul_of_nonneg_left (prod_le_prod (fun p _ => sum_nonneg fun j _ => hw p j)
        (fun _ _ => one_weight hC)) (by positivity)
    _ ≤ _ := by
      rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => 2^d ≤ p)]
      simp only [Finset.prod_congr rfl (fun p hp => if_pos (mem_filter.mp hp).2),
        Finset.prod_congr rfl (fun p hp => if_neg (mem_filter.mp hp).2)]
      simp only [prod_const, ← pow_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (Nat.mul_le_mul_left _ hb))
          (by positivity)) (by positivity)

lemma plain_series (m : ℕ) :
    (∑ j ∈ range m, ((j:ℝ)+1)^0 / (100/51 : ℝ)^j) ≤ 100/49 := by
  simp only [pow_zero]
  have h : (∑ j ∈ range m, 1 / (100/51 : ℝ)^j) + (100/49)/(100/51)^m = 100/49 := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      apply Eq.trans _ ih
      ring
  exact (le_add_of_nonneg_right (by positivity)).trans h.le

lemma weighted_series (m : ℕ) :
    (∑ j ∈ range m, ((j:ℝ)+1)^14 / (2187 : ℝ)^j) ≤ (13/10)*2^14/2187 := by
  let w := fun j : ℕ => ((j:ℝ)+1)^14 / (2187 : ℝ)^j
  have hw (j : ℕ) : 0 ≤ w j := by unfold w; positivity
  have decay (j : ℕ) (hj : 2 ≤ j) : 10 * w (j+1) ≤ w j := by
    have hh : 3 * ((↑(j+1 : ℕ):ℝ)+1) ≤ 4*((j:ℝ)+1) := by
      push_cast; linarith [show (2:ℝ) ≤ j by exact_mod_cast hj]
    have hpow := pow_le_pow_left₀ (by positivity) hh 14
    rw [mul_pow, mul_pow] at hpow
    unfold w
    rw [pow_succ (2187:ℝ)]
    field_simp
    linarith [show 0 ≤ ((j:ℝ)+1)^14 by positivity]
  suffices hh : (∑ j ∈ range (m+2), w j) + 10/9 * w (m+2) ≤ (13/10)*2^14/2187 by
    have he := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show m ≤ m+2 by omega)) (f := w) (fun j _ _ => hw j)
    change (∑ j ∈ range m, w j) ≤ _
    exact he.trans ((le_add_of_nonneg_right (by have := hw (m+2); positivity)).trans hh)
  induction m with
  | zero => norm_num [w, sum_range_succ]
  | succ m ih =>
    rw [show m.succ + 2 = m+2+1 by omega, sum_range_succ]
    linarith [decay (m+2) (by omega)]

/-- Elementary control of the gap between the two prime cutoffs. -/
lemma overhead (u : ℕ) (hu : 100 ≤ u) : 10^24*u^2 ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    rw [pow_succ 2]
    nlinarith [Nat.mul_le_mul_left (10^24) (show (u+1)^2 ≤ u^2*2 by nlinarith)]

/- The cutoffs d and D are base-two logarithms. For L = log₂ n and t = log₂ L
we have d,D close to t. The target support size J is nearly K/2, and E
bounds the overhead of small primes in the two generating functions. -/
lemma scales {L : ℕ} (ht : 10000000 ≤ Nat.log 2 L) :
    ∃ d D J K E,
    (0 < d ∧ 0 < D ∧ (2*J+2)*D < L) ∧
    (24999*K ≤ 25000*(2*J) ∧ 1000000 * E ≤ K ∧ Nat.log 2 L+1 ≤ E) ∧
    (L+1 ≤ 2^(Nat.log 2 L+1) ∧ (L+1)*(D+1) ≤ 2^D) ∧ E = (Nat.log 2 L+1)*2^d ∧ K = L / d := by
  let t := Nat.log 2 L
  change 10000000 ≤ t at ht
  have hp : 0 < L := by
    by_contra! h
    have hh : t = 0 := by simp [t,show L = 0 by omega]
    omega
  have hL : 2^t ≤ L := Nat.pow_log_le_self _ hp.ne'
  have hU : L+1 ≤ 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  let u := t/100000
  let d := t-u
  let D := t+u
  let K := L / d
  let E := (t+1)*2^d
  let J := (L-1)/(2*D) - 1
  have hd : 0 < d := by omega
  have hD : 0 < D := by omega
  have huo : 10^8*(t+1)^2 ≤ 2^u := by
    have hsq := Nat.pow_le_pow_left (show t+1 ≤ 200000*u by omega) 2
    exact le_trans (by linarith only [hsq,Nat.zero_le (u^2)]) (overhead u (by omega))
  have hsm : 1000000*E ≤ K := by
    apply (Nat.le_div_iff_mul_le hd).2
    refine le_trans ?_ hL
    conv_rhs => rw [show t = d+u by omega, pow_add]
    have hcost : 1000000*(t+1)*d ≤ 2^u := by
      nlinarith [show d ≤ t by omega]
    unfold E
    linarith only [Nat.mul_le_mul_left (2^d) hcost]
  have hm : t+1 ≤ E := Nat.le_mul_of_pos_right _ (by positivity)
  have hc : (2*J+2)*D < L := by
    have hk : K*d ≤ L := Nat.div_mul_le_self L d
    have hz : 2*D ≤ L-1 := by
      have hd' : D ≤ 2*d := by omega
      have := (Nat.mul_le_mul_right d (show 5 ≤ K by omega)).trans hk
      omega
    have hj : 1 ≤ (L-1)/(2*D) :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by simpa using hz)
    have hmul := Nat.div_mul_le_self (L-1) (2*D)
    rw [show 2*J+2 = (L-1)/(2*D)*2 by omega, mul_assoc]
    omega
  have hgap : (L+1)*(D+1) ≤ 2^D := by
    rw [show D = t+u by rfl, pow_add]
    refine le_trans (Nat.mul_le_mul_right _ hU) ?_
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith only [huo,show u ≤ t by omega])
  have hloss : 24999*K ≤ 25000*(2*J) := by
    have hk : K*d ≤ L := Nat.div_mul_le_self L d
    have hj : L ≤ (2*J+4)*D := by
      have hl := Nat.lt_mul_div_succ (L-1) (show 0 < 2*D by omega)
      have := Nat.mul_le_mul_left (2*D) (show (L-1)/(2*D)+1 ≤ J+2 by omega)
      rw [show (2*J+4)*D = 2*D*(J+2) by ring]
      omega
    have hd' := Nat.mul_le_mul_left K (show 49999*D ≤ 50000*d by omega)
    have hkn := Nat.mul_le_mul_right D (show 200000 ≤ K by omega)
    apply le_of_mul_le_mul_right _ hD
    linarith only [hk,hj,hd',hkn]
  exact ⟨d,D,J,K,E,⟨hd,hD,hc⟩,⟨hloss,hsm,hm⟩,⟨hU,hgap⟩,rfl,rfl⟩

lemma enough_primes {L D : ℕ} (hD : 0 < D) (hgap : (L+1)*(D+1) ≤ 2^D) :
    L ≤ (2^D).primeCounting := by
  have hh : (1:ℝ) < 2 ^ D := one_lt_pow₀ (by norm_num) hD.ne'
  have h := Chebyshev.pi_ge (2^D)
  have he : (↑((2:ℕ)^D):ℝ) = 2^D := by push_cast; rfl
  rw [he] at h
  suffices (L:ℝ) ≤ ((2^D:ℕ).primeCounting:ℝ) by exact_mod_cast this
  refine le_trans ?_ h
  apply (le_div_iff₀ (Real.log_pos hh)).2
  have hx : Real.log ((2:ℝ)^D + 1) ≤ Real.log (2^(D+1)) :=
    Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
  rw [Real.log_pow] at hx ⊢
  push_cast at hx
  have h' : (L+1:ℝ)*(D+1) ≤ 2^D := by exact_mod_cast hgap
  linarith only [hx, mul_le_mul_of_nonneg_right h' (Real.log_pos (by norm_num : (1:ℝ)<2)).le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

lemma many_smooth {Q : Finset ℕ} {D J : ℕ}
    (hp : ∀ p ∈ Q, Nat.Prime p) (hb : ∀ p ∈ Q, p ≤ 2^D) (hc : Q.card = J+1) :
    (2*J).choose J ≤ ((Icc 1 (2^(D*J))).filter fun k : ℕ => k.primeFactors ⊆ Q).card := by
  let v (s : Sym Q J) : Multiset ℕ := (s : Multiset Q).map Subtype.val
  have hs (s : Sym Q J) : ∀ p ∈ v s, p ∈ Q := by
    intro p h
    obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp h
    exact q.property
  have he (s : Sym Q J) : v s = ((v s).prod.primeFactorsList : Multiset ℕ) := by
    have hu := Nat.primeFactorsList_unique (Multiset.prod_toList (v s))
      fun p h => hp p (hs s p (Multiset.mem_toList.mp h))
    exact (Multiset.coe_toList _).symm.trans (Multiset.coe_eq_coe.mpr hu)
  have hm (s : Sym Q J) : (v s).prod ∈ ((Icc 1 (2^(D*J))).filter fun k : ℕ => k.primeFactors ⊆ Q) := by
    have hpos : 0 < (v s).prod := Multiset.prod_pos fun p h => (hp p (hs s p h)).pos
    refine mem_smooth.mpr ⟨hpos, ?_, ?_⟩
    · have h := Multiset.prod_le_pow_card (v s) (2^D) fun p h => hb p (hs s p h)
      simpa only [v, Multiset.card_map, Sym.card_coe, pow_mul] using h
    · intro p h
      apply hs s p
      rw [he, Multiset.mem_coe]
      exact (Nat.mem_primeFactorsList hpos.ne').mpr
        ⟨Nat.prime_of_mem_primeFactors h,Nat.dvd_of_mem_primeFactors h⟩
  let g : Sym Q J → ↥(((Icc 1 (2^(D*J))).filter fun k : ℕ => k.primeFactors ⊆ Q)) := fun s => ⟨_, hm s⟩
  have gi : Function.Injective g := by
    intro s t h
    have heq : (v s).prod = (v t).prod := congrArg Subtype.val h
    apply Sym.ext
    apply Multiset.map_injective (Subtype.val_injective (p := fun p => p ∈ Q))
    change v s = v t
    rw [he s, he t, heq]
  have h := Fintype.card_le_of_injective g gi
  rw [Sym.card_sym_eq_choose, Fintype.card_coe, Fintype.card_coe, hc,
    show J+1+J-1 = 2*J by omega] at h
  exact h

/-- Compare against a primorial-like integer with only 2 repeated. -/
lemma lower_score {n L t d D J K E : ℕ} (hn : IsRecord n)
    (hl : L = Nat.log 2 n) (h :
      (0 < d ∧ 0 < D ∧ (2*J+2)*D < L) ∧
      (24999*K ≤ 25000*(2*J) ∧ 1000000 * E ≤ K ∧ t+1 ≤ E) ∧
      (L+1 ≤ 2^(t+1) ∧ (L+1)*(D+1) ≤ 2^D) ∧ E = (t+1)*2^d ∧ K = L / d) :
    (2*J).choose J ≤ f n + (L+1) := by
  let P := (2^D).primesLE
  have hD := h.1.2.1
  have h2 : 2 ∈ P := Nat.mem_primesLE.mpr
    ⟨le_self_pow₀ (by decide) hD.ne',Nat.prime_two⟩
  have hcost := h.1.2.2
  have hJ : 2*J+2 < L := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hD) hcost
  have hav : J ≤ (P.erase 2).card := by
    rw [card_erase_of_mem h2]
    have hc : L ≤ P.card := by
      unfold P
      rw [Nat.primesLE_card_eq_primeCounting]
      exact enough_primes hD h.2.2.1.2
    omega
  obtain ⟨R,hR,hr⟩ := Finset.exists_subset_card_eq hav
  let Q := insert 2 R
  have sub : Q ⊆ P := insert_subset h2 (hR.trans (erase_subset _ _))
  have hp : ∀ p ∈ Q, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (sub hp)).2
  have hb : ∀ p ∈ Q, p ≤ 2^D := fun p hp => (Nat.mem_primesLE.mp (sub hp)).1
  have hc : Q.card = J+1 := by
    exact (card_insert_of_notMem (show 2 ∉ R from fun h' => (notMem_erase _ _) (hR h'))).trans
      (by rw [hr])
  have ht : (2^(D*J)).primeFactors ⊆ Q := by
    by_cases hz : D*J = 0
    · simp [hz]
    · rw [Nat.primeFactors_prime_pow hz Nat.prime_two]
      exact singleton_subset_iff.mpr (mem_insert_self _ _)
  have hlo := many_smooth hp hb hc
  rw [alt_score hp (by positivity) ht, Nat.divisors_prime_pow Nat.prime_two, card_map,
    card_range] at hlo
  have hpos : 0 < ∏ p ∈ Q, p := prod_pos fun p hv => (hp p hv).pos
  have hlt : (∏ p ∈ Q, p) * 2^(D*J) < n := by
    calc
      _ ≤ (∏ _p ∈ Q, 2^D) * 2^(D*J) :=
        Nat.mul_le_mul_right _ (prod_le_prod' hb)
      _ = 2^((2*J+1)*D) := by rw [prod_const,hc,←pow_mul,←pow_add]; congr 1; ring
      _ < 2^L := Nat.pow_lt_pow_right (by decide) (by nlinarith)
      _ ≤ n := hl.symm ▸ (Nat.pow_log_le_self _ (show n ≠ 0 from Nat.ne_of_gt hn.1))
  have hh := hn.2 _ (Nat.mul_pos hpos (by positivity)) hlt
  have hdj : D*J ≤ L := by nlinarith
  omega

lemma lower_count {n S L t d D J K E : ℕ} (hn : IsRecord n) (he : rad n * S = n)
    (hl : L = Nat.log 2 n) (h :
      (0 < d ∧ 0 < D ∧ (2*J+2)*D < L) ∧
      (24999*K ≤ 25000*(2*J) ∧ 1000000 * E ≤ K ∧ t+1 ≤ E) ∧
      (L+1 ≤ 2^(t+1) ∧ (L+1)*(D+1) ≤ 2^D) ∧ E = (t+1)*2^d ∧ K = L / d) :
    (2:ℝ)^(2*J) ≤ 2^(2*(t+1)+1) * (((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors).card:ℝ) := by
  have hc := lower_score hn hl h
  let F := ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors).card
  have hn0 : 0 < n := hn.1
  have hs : 0 < S := by by_contra! h'; rw [show S = 0 by omega, mul_zero] at he; omega
  have hf : F = f n + S.divisors.card := score hn0 he
  have hpos : 1 ≤ F := Finset.card_pos.mpr
    ⟨1,mem_smooth.mpr ⟨by decide,hs,by simp⟩⟩
  have hJ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h.1.2.1) h.1.2.2
  have hab : (2*J).choose J ≤ 2*((L+1)*F) := by
    have := Nat.mul_le_mul_left (L+1) hpos
    have := Nat.le_mul_of_pos_left F (show 0 < L+1 by omega)
    omega
  have hu : 2^(2*J) ≤ 2^(2*(t+1)+1) * F := by
    calc
      _ = 4^J := by rw [pow_mul]; rfl
      _ ≤ (2*J+1) * (2*J).choose J := Nat.four_pow_le_two_mul_add_one_mul_central_binom J
      _ ≤ 2^(t+1) * (2*(2^(t+1)*F)) :=
        Nat.mul_le_mul ((show 2*J+1 ≤ L+1 by omega).trans h.2.2.1.1)
          (hab.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.2.2.1.1)))
      _ = _ := by rw [pow_succ 2 (2*(t+1)), mul_comm 2 (t+1), pow_mul]; ring
  exact_mod_cast hu

lemma cheap {L t d D J K E a : ℕ} (h :
      (0 < d ∧ 0 < D ∧ (2*J+2)*D < L) ∧
      (24999*K ≤ 25000*(2*J) ∧ 1000000 * E ≤ K ∧ t+1 ≤ E) ∧
      (L+1 ≤ 2^(t+1) ∧ (L+1)*(D+1) ≤ 2^D) ∧ E = (t+1)*2^d ∧ K = L / d) :
    ((L:ℝ)+1)^((a+1)*2^d) ≤ 2^((a+1)*E) := by
  calc
    _ ≤ ((2:ℝ)^(t+1))^((a+1)*2^d) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast h.2.2.1.1) _
    _ = _ := by rw [←pow_mul,h.2.2.2.1]; congr 1; ring

/-- A tilted geometric series penalizes a small support. -/
lemma support_penalty {K r : ℕ} (hr : 100*r ≤ 49*K) :
    (2:ℝ)^K * (((100/51)^K*(51/49)^r)^100)^100 ≤ ((2^K)^100)^100 := by
  have hc : (100/51:ℝ)^100 * (51/49)^49 ≤ (2:ℝ)^100 * (99/100) := by norm_num
  have hd : (2:ℝ) * (99/100)^100 ≤ 1 := by norm_num
  have hb : ((100/51:ℝ)^K*(51/49)^r)^100 ≤ ((2:ℝ)^K)^100 * (99/100)^K := by
    calc
      _ = ((100/51:ℝ)^100)^K * (51/49)^(100*r) := by
        rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm K,mul_comm r]
      _ ≤ ((100/51:ℝ)^100)^K * (51/49)^(49*K) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
      _ = ((100/51:ℝ)^100 * (51/49)^49)^K := by rw [mul_pow,pow_mul (51/49:ℝ)]
      _ ≤ ((2:ℝ)^100 * (99/100))^K := pow_le_pow_left₀ (by positivity) hc K
      _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm K]
  calc
    _ ≤ (2:ℝ)^K * (((2:ℝ)^K)^100 * (99/100)^K)^100 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    _ = (((2:ℝ)^K)^100)^100 * (2*(99/100)^100)^K := by
      rw [mul_pow,mul_pow,←pow_mul (99/100:ℝ),←pow_mul (99/100:ℝ),mul_comm K]
      rw [←mul_assoc,mul_comm ((2:ℝ)^K) _,mul_assoc]
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) hd)

lemma support_forced {L t d D J K E r : ℕ} (h :
      (0 < d ∧ 0 < D ∧ (2*J+2)*D < L) ∧
      (24999*K ≤ 25000*(2*J) ∧ 1000000 * E ≤ K ∧ t+1 ≤ E) ∧
      (L+1 ≤ 2^(t+1) ∧ (L+1)*(D+1) ≤ 2^D) ∧ E = (t+1)*2^d ∧ K = L / d)
    {F : ℝ} (hlo : (2:ℝ)^(2*J) ≤ 2^(2*(t+1)+1) * F)
    (hu : F ≤ (100/51)^K * (51/49)^r * 2^E) :
    49*K < 100*r := by
  by_contra! hr
  let T := 2*(t+1)+1+E
  have hx : (2:ℝ)^(2*J) ≤ 2^T * ((100/51)^K * (51/49)^r) := by
    refine hlo.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
    unfold T
    rw [pow_add (2:ℝ) _ E, mul_assoc _ ((2:ℝ)^E), mul_comm ((2:ℝ)^E)]
  have hy : (2:ℝ)^K * ((2^(2*J))^100)^100 ≤ ((2^T)^100)^100 * ((2^K)^100)^100 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx 100) 100)
      (by positivity)) ?_
    rw [mul_pow,mul_pow,← mul_assoc, mul_comm ((2:ℝ)^K), mul_assoc]
    exact mul_le_mul_of_nonneg_left (support_penalty hr) (by positivity)
  simp only [←pow_mul,←pow_add] at hy
  have hlt := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hy
  have := h.2.1.2.1
  have := h.2.1.1
  have := h.2.1.2.2
  omega

lemma record_support {n S L t d D J K E : ℕ} (hn : IsRecord n) (he : rad n * S = n)
    (hl : L = Nat.log 2 n) (h :
      (0 < d ∧ 0 < D ∧ (2*J+2)*D < L) ∧
      (24999*K ≤ 25000*(2*J) ∧ 1000000 * E ≤ K ∧ t+1 ≤ E) ∧
      (L+1 ≤ 2^(t+1) ∧ (L+1)*(D+1) ≤ 2^D) ∧ E = (t+1)*2^d ∧ K = L / d) :
    49*K < 100*(n.primeFactors.filter fun p => 2^d ≤ p).card := by
  apply support_forced h (lower_count hn he hl h)
  have hh := smooth_moment (a := 0) hn.1 he h.1.1 (by norm_num : (1:ℝ) ≤ 100/51)
    (by norm_num : (0:ℝ) ≤ 100/49) (plain_series _)
  simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one,←hl,←h.2.2.2.2] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (100/51:ℝ)^(n.primeFactors.filter fun p => 2^d ≤ p).card)
  refine hh.trans ?_
  have hsmall : ((L:ℝ)+1)^(1*2^d) ≤ 2^E := by simpa using cheap (a := 0) h
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)) ?_
  rw [show (100/49:ℝ) = 51/49 * (100/51) by norm_num,mul_pow]
  exact le_of_eq (by ring)

/-- With many primes the fourteenth divisor moment has a
uniform exponential penalty for a very large divisor count. -/
lemma moment_penalty {K r : ℕ} (hr : 49*K < 100*r) :
    (2:ℝ)^(8*r) * ((2187:ℝ)^K*(13/20)^r)^49 ≤ ((2187:ℝ)^(2*r))^49 := by
  have hc : (2:ℝ)^8*(2187^2*(13/20)^49) ≤ 1 := by norm_num
  have ht := pow_le_one₀ (by positivity) hc (n := r)
  calc
    _ = (2:ℝ)^(8*r) * ((2187:ℝ)^(49*K)*(13/20)^(49*r)) := by
      rw [mul_pow,←pow_mul,←pow_mul,mul_comm K,mul_comm r]
    _ ≤ (2:ℝ)^(8*r) * ((2187:ℝ)^(100*r)*(13/20)^(49*r)) := by
      gcongr
      norm_num
    _ = ((2187:ℝ)^(2*r))^49 * (2^8*(2187^2*(13/20)^49))^r := by
      rw [show 100*r = 2*r*49 + 2*r by omega, pow_add, pow_mul _ (2*r),
        pow_mul _ 8, pow_mul _ 49, pow_mul _ 2 r, mul_pow, mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht

lemma repeated_bound {L t d D J K E r u : ℕ} (h :
      (0 < d ∧ 0 < D ∧ (2*J+2)*D < L) ∧
      (24999*K ≤ 25000*(2*J) ∧ 1000000 * E ≤ K ∧ t+1 ≤ E) ∧
      (L+1 ≤ 2^(t+1) ∧ (L+1)*(D+1) ≤ 2^D) ∧ E = (t+1)*2^d ∧ K = L / d)
    (hr : 49*K < 100*r)
    (hu : (2:ℝ)^(15*u)*2187^(2*r) ≤ 2^(15*(r+E+1))*(2187^K*(13/20)^r)) :
    100*u < 99*r := by
  have hp := pow_le_pow_left₀ (by positivity) hu 49
  rw [mul_pow,mul_pow] at hp
  have he : (2:ℝ)^(15*u*49+8*r) ≤ 2^(15*(r+E+1)*49) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ((2187:ℝ)^(2*r))^49)
    rw [pow_add,pow_mul 2 (15*u),pow_mul 2 (15*(r+E+1))]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hp
      (by positivity : (0:ℝ) ≤ 2^(8*r))).trans ?_)
    · exact le_of_eq (by ring)
    rw [←mul_assoc,mul_comm ((2:ℝ)^(8*r)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (moment_penalty hr) (by positivity)
  have hx := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp he
  have := h.2.1.2.1
  have := h.2.1.2.2
  omega

lemma record_repetitions {n S L t d D J K E : ℕ} (hn : IsRecord n) (he : rad n * S = n)
    (hl : L = Nat.log 2 n) (h :
      (0 < d ∧ 0 < D ∧ (2*J+2)*D < L) ∧
      (24999*K ≤ 25000*(2*J) ∧ 1000000 * E ≤ K ∧ t+1 ≤ E) ∧
      (L+1 ≤ 2^(t+1) ∧ (L+1)*(D+1) ≤ 2^D) ∧ E = (t+1)*2^d ∧ K = L / d) :
    100 * S.primeFactors.card < 99 * (n.primeFactors.filter fun p => 2^d ≤ p).card := by
  let r := (n.primeFactors.filter fun p => 2^d ≤ p).card
  let u := S.primeFactors.card
  have hn0 : 0 < n := hn.1
  have hs : 0 < S := by by_contra! h'; rw [show S = 0 by omega, mul_zero] at he; omega
  have htau : (2:ℝ)^u ≤ S.divisors.card := by
    exact_mod_cast tau_large (n := S) hs (Nat.prod_primeFactors_dvd S)
  have hc := smooth_moment (a := 14) hn0 he h.1.1 (by norm_num : (1:ℝ) ≤ 2187)
    (by norm_num : (0:ℝ) ≤ (13/10)*2^14/2187) (weighted_series _)
  rw [←hl,←h.2.2.2.2] at hc
  have hmoment := (pow_le_pow_left₀ (by positivity) htau 15).trans (rank_moment hn he)
  have hp := mul_le_mul_of_nonneg_right hmoment (by positivity : 0 ≤ (2187:ℝ)^r)
  rw [mul_assoc] at hp
  have hx := hp.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have hy : (2:ℝ)^15 * (2187^K * (((13/10)*2^14/2187)^r * ((L:ℝ)+1)^((14+1)*2^d))) ≤
      2^15 * (2187^K * (((13/10)*2^14/2187)^r * 2^((14+1)*E))) := by
    gcongr
    exact cheap h
  apply repeated_bound h (record_support hn he hl h)
  change (2:ℝ)^(15*u)*2187^(2*r) ≤ 2^(15*(r+E+1))*(2187^K*(13/20)^r)
  calc
    _ = ((2:ℝ)^u)^15 * 2187^r * 2187^r := by
      rw [mul_comm 15 u, pow_mul, mul_comm 2 r, pow_mul 2187, pow_two, mul_assoc]
    _ ≤ 2^15 * (2187^K * (((13/10)*2^14/2187)^r * 2^((14+1)*E))) * 2187^r :=
      mul_le_mul_of_nonneg_right (hx.trans hy) (by positivity)
    _ = _ := by
      rw [show (13/10:ℝ)*2^14/2187 = ((13/20)*2^15)/2187 by norm_num,
        div_pow, mul_pow, ←pow_mul, show 15*(r+E+1) = 15*r+(14+1)*E+15 by ring,
        pow_add 2 (15*r+(14+1)*E) 15, pow_add 2 (15*r)]
      field_simp

lemma repeated_fraction {n S : ℕ} (hn : IsRecord n) (he : rad n * S = n)
    (hbig : 10000000 ≤ Nat.log 2 (Nat.log 2 n)) :
    100 * S.primeFactors.card < 99 * n.primeFactors.card := by
  obtain ⟨d,D,J,K,E,h⟩ := scales hbig
  exact lt_of_lt_of_le (record_repetitions hn he rfl h)
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))

lemma rad_cofactor (n : ℕ) : rad n * (n / rad n) = n :=
  Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd _)

lemma factor_rad {n p : ℕ} (hp : p ∈ n.primeFactors) : (rad n).factorization p = 1 := by
  have hh : ∀ q ∈ n.primeFactors, Nat.Prime q := fun _ h => Nat.prime_of_mem_primeFactors h
  unfold rad
  rw [Nat.factorization_prod_apply (fun q h => (hh q h).ne_zero),
    Finset.sum_eq_single_of_mem p hp]
  · exact (hh p hp).factorization_self
  · intro q hq hne
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun h => hne (((hh q hq).dvd_iff_eq (hh p hp).ne_one).mp h))

/-- More than one percent of all distinct prime factors occur only once. -/
theorem singletons {n : ℕ} (hn : IsRecord n)
    (hbig : 10000000 ≤ Nat.log 2 (Nat.log 2 n)) :
    n.primeFactors.card <
      100*(n.primeFactors.filter (fun p => n.factorization p = 1)).card := by
  let S := n / rad n
  have he : rad n * S = n := rad_cofactor n
  have hn0 : 0 < n := hn.1
  have hs : 0 < S := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h', mul_zero] at he
    exact hn0.ne' he.symm
  have hr : 0 < rad n := prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have hd : S ∣ n := he ▸ dvd_mul_left _ _
  have sub : S.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd hn0.ne'
  have hu : n.primeFactors \ S.primeFactors ⊆
      n.primeFactors.filter (fun p => n.factorization p = 1) := by
    intro p hp
    obtain ⟨hp',hps⟩ := mem_sdiff.mp hp
    refine mem_filter.mpr ⟨hp',?_⟩
    have hh := Nat.factorization_mul hr.ne' hs.ne'
    rw [he] at hh
    rw [hh,Finsupp.add_apply,factor_rad hp',exp_zero hps,add_zero]
  have hc := card_le_card hu
  rw [card_sdiff_of_subset sub] at hc
  have := repeated_fraction hn he hbig
  omega

open Filter

lemma large_logs (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C ≤ Nat.log 2 (Nat.log 2 n) := by
  refine eventually_atTop.mpr ⟨2^(2^C), fun n hn => ?_⟩
  exact Nat.le_log_of_pow_le (by decide)
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn)

theorem eventually_singletons :
    ∀ᶠ n : ℕ in atTop, IsRecord n → n.primeFactors.card <
      100*(n.primeFactors.filter (fun p => n.factorization p = 1)).card :=
  (large_logs 10000000).mono fun _ hb hn => singletons hn hb

lemma small_of_record {n S : ℕ} (hn : IsRecord n) (he : rad n * S = n)
    (hd : rad n ∣ S) : Nat.log 2 (Nat.log 2 n) < 10000000 := by
  have hn0 : 0 < n := hn.1
  have hs : 0 < S := by by_contra! h'; rw [show S = 0 by omega, mul_zero] at he; omega
  have hsub : n.primeFactors ⊆ S.primeFactors :=
    (Nat.prod_primeFactors_dvd_iff hs.ne').mp hd
  by_contra! hbig
  have := repeated_fraction hn he hbig
  have := card_le_card hsub
  omega

theorem finite_squareful_records :
    {n : ℕ | IsRecord n ∧ rad n ^ 2 ∣ n}.Finite := by
  have hev : ∀ᶠ n : ℕ in cofinite, ¬ (IsRecord n ∧ rad n ^ 2 ∣ n) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [large_logs 10000000] with n hn
    rintro ⟨hr,hd⟩
    have hp : 0 < rad n := prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
    have hd' : rad n ∣ n / rad n := by
      apply (Nat.mul_dvd_mul_iff_left hp).mp
      rw [rad_cofactor, ←pow_two]
      exact hd
    exact (small_of_record hr (rad_cofactor n) hd').not_ge hn
  simpa only [not_not] using eventually_cofinite.mp hev


/-- Local condition for a candidate to survive comparison with
every smaller smooth cofactor on exactly the same prime support. -/
lemma local_gap {n S : ℕ} (hn : IsRecord n) (he : rad n * S = n)
    (t : ℕ) (ht : 0 < t) (hlt : t < S) (htp : t.primeFactors ⊆ n.primeFactors) :
    S.divisors.card < t.divisors.card +
      ((Ioc t S).filter fun u => u.primeFactors ⊆ n.primeFactors).card := by
  have hp : ∀ p ∈ n.primeFactors, Nat.Prime p := fun p h => Nat.prime_of_mem_primeFactors h
  have hr : 0 < rad n := prod_pos fun p hv => (hp p hv).pos
  have hlt' := hn.2 (rad n * t) (Nat.mul_pos hr ht)
    ((Nat.mul_lt_mul_of_pos_left hlt hr).trans_eq he)
  have heq : ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors) \ ((Icc 1 t).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors) =
      (Ioc t S).filter fun u => u.primeFactors ⊆ n.primeFactors := by
    ext x
    by_cases h : x.primeFactors ⊆ n.primeFactors <;> simp [h]
    omega
  have hle : ((Icc 1 t).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors) ⊆ ((Icc 1 S).filter fun k : ℕ => k.primeFactors ⊆ n.primeFactors) := by
    intro x h
    obtain ⟨hx,hxt,hp⟩ := mem_smooth.mp h
    exact mem_smooth.mpr ⟨hx,hxt.trans hlt.le,hp⟩
  rw [←heq,card_sdiff_of_subset hle, score hn.1 he,alt_score hp ht htp]
  unfold rad at hlt'
  omega

end RadRecord


namespace OMA.R_oeis_a360589_R1_H1_R2
open Finset OMA.S_oeis_a360589

/-- Finite range near the primorial, after testing all smaller
cofactors on the same support. -/
def H1 : Prop := ∀ S : ℕ, 0 < S →
    Nat.log 2 (Nat.log 2 (rad S * S)) < 10000000 →
    (∀ p ∈ S.primeFactors, ∀ q : ℕ, q.Prime → q < p → q ∣ S) →
    S ≤ (rad S)^2 → 2 ≤ f (rad S * S) →
    (∀ t : ℕ, 0 < t → t < S → t.primeFactors ⊆ S.primeFactors →
      S.divisors.card < t.divisors.card +
        ((Ioc t S).filter fun u => u.primeFactors ⊆ S.primeFactors).card) →
    ∃ m, 0 < m ∧ m < rad S * S ∧ f (rad S * S) ≤ f m

/-- Finite range of large cofactors. Here enlarging the prime
support may help to construct the required competitor. -/
def H2 : Prop := ∀ S : ℕ, 0 < S →
    Nat.log 2 (Nat.log 2 (rad S * S)) < 10000000 →
    (∀ p ∈ S.primeFactors, ∀ q : ℕ, q.Prime → q < p → q ∣ S) →
    (rad S)^2 < S → 2 ≤ f (rad S * S) →
    (∀ t : ℕ, 0 < t → t < S → t.primeFactors ⊆ S.primeFactors →
      S.divisors.card < t.divisors.card +
        ((Ioc t S).filter fun u => u.primeFactors ⊆ S.primeFactors).card) →
    ∃ m, 0 < m ∧ m < rad S * S ∧ f (rad S * S) ≤ f m

theorem main : H1 → H2 → OMA.R_oeis_a360589_R1.H1 := by
  intro small large n S hn he hd init hscore
  have hh := OMA.R_oeis_a360589_R1.smooth_nondivisors hn he
  rw [←hh] at hscore ⊢
  by_contra hno
  have hr : IsRecord n := ⟨hn, fun m hm hlt =>
    lt_of_not_ge (fun h => hno ⟨m,hm,hlt,h⟩)⟩
  have hb := RadRecord.small_of_record hr he hd
  have hs : 0 < S := by by_contra! h'; rw [show S = 0 by omega, mul_zero] at he; omega
  have hf : n.primeFactors = S.primeFactors := Finset.Subset.antisymm
    ((Nat.prod_primeFactors_dvd_iff hs.ne').mp hd)
    (Nat.primeFactors_mono (he ▸ dvd_mul_left _ _) hn.ne')
  have key : rad S * S = n := by rwa [show rad S = rad n by simp [rad,hf]]
  have ini : ∀ p ∈ S.primeFactors, ∀ q : ℕ, q.Prime → q < p → q ∣ S := by
    intro p hp q hq hlt
    have dn : q ∣ n := init p (hf.symm ▸ hp) q hq hlt
    have hq' := Nat.mem_primeFactors.mpr ⟨hq,dn,hn.ne'⟩
    exact Nat.dvd_of_mem_primeFactors (hf ▸ hq')
  have gap := RadRecord.local_gap hr he
  rw [hf] at gap
  apply hno
  rw [←key] at hb hscore ⊢
  rcases le_or_gt S ((rad S)^2) with h|h
  · exact small S hs hb ini h hscore gap
  · exact large S hs hb ini h hscore gap

end OMA.R_oeis_a360589_R1_H1_R2
