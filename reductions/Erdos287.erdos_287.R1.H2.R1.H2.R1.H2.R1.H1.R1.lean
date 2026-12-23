import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1_H2_R1_H2_R1

/-!
For each prime `p > 11` with every denominator below `4p`, the only possible
multiples of `p` are `p`, `2p`, and `3p`. The nonempty subsums of their
reciprocals have numerator at most `11` over `6p`, so none can occur.
When `2r+1 = 3p` for a second prime `r`, this removes consecutive entries
`2r` and `3p` in the denominator interval. The kernel certificates use
this obstruction through the stated exponent cutoff.

For larger exponents the obstruction still excludes every such prime pair
in the window. The highest remaining dyadic layer in `R` is empty or has
at least two denominators. Clearing denominators makes its cardinality even.
-/

open Finset

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1_H2_R1_H1_R1

private theorem prime_not_dvd_lcm {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (h : ∀ d ∈ S, ¬ p ∣ d) : ¬ p ∣ S.lcm id := by
  induction S using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert d S hd ih =>
    rw [Finset.lcm_insert, id_eq]
    change ¬ p ∣ Nat.lcm d (S.lcm id)
    rw [hp.dvd_lcm]
    exact not_or.mpr ⟨h d (mem_insert_self _ _), ih (fun x hx => h x (mem_insert_of_mem hx))⟩

/-- When the only possible multiples of `p` are `p`, `2p`, and `3p`,
their nonempty subsums have numerators between 1 and 11 over `6p`. -/
private theorem no_large_prime_multiple (S : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hB : ∀ d ∈ S, 0 < d ∧ d < 4*p)
    (hs : ∑ d ∈ S, 1/(d:ℝ) = 1) : ∀ d ∈ S, ¬ p ∣ d := by
  intro d hd hpd
  let C := S.filter (fun t => p ∣ t)
  let A := S.filter (fun t => ¬ p ∣ t)
  let L := A.lcm id
  let Q := 6*p
  let K := ∑ t ∈ C, Q/t
  have hC (t : ℕ) (ht : t ∈ C) : t = p ∨ t = 2*p ∨ t = 3*p := by
    obtain ⟨htS, k, rfl⟩ := mem_filter.mp ht
    have ⟨hpos,hlt⟩ := hB _ htS
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left hpos
    have hlt' : p*k < p*4 := by simpa [Nat.mul_comm] using hlt
    have hk4 : k < 4 := Nat.lt_of_mul_lt_mul_left hlt'
    interval_cases k <;> simp [Nat.mul_comm]
  have hp0 := hp.pos
  have hdiv (t : ℕ) (ht : t ∈ C) : t ∣ Q := by
    rcases hC t ht with rfl | rfl | rfl
    · exact ⟨6, Nat.mul_comm _ _⟩
    · exact ⟨3, by dsimp [Q]; ring⟩
    · exact ⟨2, by dsimp [Q]; ring⟩
  have hlo : 0 < K := by
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨d, mem_filter.mpr ⟨hd,hpd⟩, ?_⟩
    exact Nat.div_pos (Nat.le_of_dvd (by dsimp [Q]; omega) (hdiv d (mem_filter.mpr ⟨hd,hpd⟩)))
      (hB d hd).1
  have hhi : K ≤ 11 := by
    have hsub : C ⊆ ({p, 2*p, 3*p} : Finset ℕ) := by
      intro t ht
      simpa only [mem_insert, mem_singleton] using hC t ht
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans ?_
    rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]
    have e1 : Q/p = 6 := Nat.mul_div_cancel _ hp0
    have e2 : Q/(2*p) = 3 := by
      rw [show Q = 3*(2*p) by dsimp [Q]; ring, Nat.mul_div_cancel _ (by omega)]
    have e3 : Q/(3*p) = 2 := by
      rw [show Q = 2*(3*p) by dsimp [Q]; ring, Nat.mul_div_cancel _ (by omega)]
    rw [e1,e2,e3]
    decide
  have hL : ¬ p ∣ L := prime_not_dvd_lcm hp A (fun t ht => (mem_filter.mp ht).2)
  have heq : K*L + Q * (∑ t ∈ A, L/t) = Q*L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have hsum : (∑ t ∈ C, 1/(t:ℝ)) + (∑ t ∈ A, 1/(t:ℝ)) = 1 :=
      (sum_filter_add_sum_filter_not S (fun t => p ∣ t) _).trans hs
    have scaled := congrArg (fun r : ℝ => (Q:ℝ)*(L:ℝ)*r) hsum
    rw [mul_add, mul_one] at scaled
    have hfirst : (K:ℝ)*(L:ℝ) = (Q:ℝ)*(L:ℝ)*(∑ t ∈ C, 1/(t:ℝ)) := by
      dsimp only [K]
      rw [Nat.cast_sum, sum_mul, mul_sum]
      apply sum_congr rfl
      intro t ht
      rw [Nat.cast_div (hdiv t ht) (by exact_mod_cast (hB t (mem_filter.mp ht).1).1.ne')]
      ring
    have hsecond : (Q:ℝ)*(∑ t ∈ A, ((L/t:ℕ):ℝ)) = (Q:ℝ)*(L:ℝ)*(∑ t ∈ A, 1/(t:ℝ)) := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro t ht
      have hl : t ∣ L := dvd_lcm ht
      rw [Nat.cast_div hl (by exact_mod_cast (hB t (mem_filter.mp ht).1).1.ne')]
      ring
    rw [hfirst,hsecond]
    exact scaled
  have hQ : p ∣ Q := dvd_mul_left _ _
  have hK := (Nat.dvd_add_left (dvd_mul_of_dvd_left hQ (∑ t ∈ A, L/t))).mp
    (heq ▸ dvd_mul_of_dvd_left hQ L)
  have hk := (hp.dvd_mul.mp hK).resolve_right hL
  have := Nat.le_of_dvd hlo hk
  omega

private theorem gap_pair_obstruction (S : Finset ℕ) {p r a B : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hp11 : 11 < p) (hrel : 2*r+1 = 3*p)
    (ha : a ∈ S) (hB : B ∈ S) (hab : a ≤ 2*r) (hlow : 3*p ≤ B) (hhigh : B < 4*p)
    (hpos : ∀ d ∈ S, 0 < d) (hmax : ∀ d ∈ S, d ≤ B)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a ≤ x → x < b → x ∈ S ∨ x+1 ∈ S)
    (hs : ∑ d ∈ S, 1/(d:ℝ) = 1) : False := by
  have missingp := no_large_prime_multiple S hp hp11 (fun d hd =>
    ⟨hpos d hd,(hmax d hd).trans_lt hhigh⟩) hs
  have missingr := no_large_prime_multiple S hr (by omega : 11 < r) (fun d hd =>
    ⟨hpos d hd, by have := hmax d hd; omega⟩) hs
  rcases hgap a ha B hB (2*r) hab (by omega) with h | h
  · exact missingr _ h (dvd_mul_left _ _)
  · rw [hrel] at h
    exact missingp _ h (dvd_mul_left _ _)

private theorem minimum_bound (R : Finset ℕ) {A B : ℕ}
    (hA : ∀ d ∈ R, A ≤ d) (hB : ∀ d ∈ R, d ≤ B) (hpos : ∀ d ∈ R, 0 < d)
    (hs : ∑ d ∈ R, 1/(d:ℝ) = 1) : 2*A ≤ B+1 := by
  have hR : (A:ℝ) ≤ R.card := calc
    (A:ℝ) = (A:ℝ) * ∑ d ∈ R, 1/(d:ℝ) := by rw [hs, mul_one]
    _ ≤ ∑ _ ∈ R, (1:ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro d hd
      have hd0 : (0:ℝ) < d := by exact_mod_cast hpos d hd
      rw [mul_one_div, div_le_one hd0]
      exact_mod_cast hA d hd
    _ = R.card := by simp
  have ha : A ≤ R.card := by exact_mod_cast hR
  have hc : R.card ≤ (Icc A B).card := card_le_card
    (fun d hd => mem_Icc.mpr ⟨hA d hd,hB d hd⟩)
  rw [Nat.card_Icc] at hc
  omega

private theorem cleared_sum (R : Finset ℕ) (hpos : ∀ d ∈ R, 0 < d) :
    (∑ d ∈ R, ((R.lcm id / d : ℕ):ℝ)) = ((R.lcm id : ℕ) : ℝ) * ∑ d ∈ R, 1/(d:ℝ) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  have hdiv : d ∣ R.lcm id := dvd_lcm hd
  rw [Nat.cast_div hdiv (by exact_mod_cast (hpos d hd).ne')]
  ring

private theorem sum_normal_form {q : ℕ} (R : Finset ℕ)
    (h : (∑ d ∈ R, 3*q*R.lcm id/d) + 4*R.lcm id = 3*q*R.lcm id) :
    3*q*(∑ d ∈ R, R.lcm id/d) + 4*R.lcm id = 3*q*R.lcm id := by
  rw [mul_sum]
  convert h using 2
  apply sum_congr rfl
  intro d hd
  exact (Nat.mul_div_assoc _ (show d ∣ R.lcm id from dvd_lcm hd)).symm

private theorem augmented_unit_sum {q : ℕ} (R : Finset ℕ) (hq : 0 < q)
    (hpos : ∀ d ∈ R, 0 < d) (hcap : ∀ d ∈ R, ¬ q ∣ d)
    (h : (∑ d ∈ R, 3*q*R.lcm id/d) + 4*R.lcm id = 3*q*R.lcm id) :
    ∑ d ∈ insert q (insert (3*q) R), 1/(d:ℝ) = 1 := by
  have hqn : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hL : R.lcm id ≠ 0 := lcm_ne_zero_iff.mpr (fun d hd => (hpos d hd).ne')
  have hL' : ((R.lcm id : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hL
  have hc := congrArg (fun n : ℕ => (n:ℝ)) (sum_normal_form R h)
  push_cast at hc
  rw [cleared_sum R hpos] at hc
  have hc' : (3*(q:ℝ))*(∑ d ∈ R, 1/(d:ℝ)) + 4 = 3*q := by
    apply mul_left_cancel₀ hL'
    linear_combination hc
  have h1 : q ∉ insert (3*q) R := by
    intro hmem
    rcases mem_insert.mp hmem with he | hm
    · omega
    · exact hcap q hm (dvd_refl q)
  have h2 : 3*q ∉ R := fun hm => hcap _ hm (dvd_mul_left q 3)
  rw [sum_insert h1, sum_insert h2]
  push_cast
  apply mul_left_cancel₀ (show (3*(q:ℝ)) ≠ 0 by positivity)
  field_simp [hqn]
  linear_combination hc'

private theorem scaled_sum_even {q n : ℕ} (R : Finset ℕ) (hn : 0 < n) (hne : Even n)
    (he : q = 2*n) (hd : n ∣ R.lcm id)
    (h : (∑ d ∈ R, 3*q*R.lcm id/d) + 4*R.lcm id = 3*q*R.lcm id) :
    Even (∑ d ∈ R, R.lcm id/d) := by
  let L := R.lcm id
  let S := ∑ d ∈ R, L/d
  obtain ⟨k,hk⟩ := hd
  change L = n*k at hk
  have hform : 3*q*S + 4*L = 3*q*L := sum_normal_form R h
  have hcancel : n*(6*S+4*k) = n*(6*L) := by
    calc
      n*(6*S+4*k) = 3*q*S+4*L := by rw [he,hk]; ring
      _ = 3*q*L := hform
      _ = n*(6*L) := by rw [he]; ring
  have hrel := Nat.eq_of_mul_eq_mul_left hn hcancel
  have hEven : Even L := by rw [hk]; exact hne.mul_right _
  rw [Nat.even_iff] at hEven ⊢
  change S % 2 = 0
  omega

private theorem highLayer_even (R : Finset ℕ) (s : ℕ)
    (hpos : ∀ d ∈ R, 0 < d) (hcap : ∀ d ∈ R, ¬ 2^(s+1) ∣ d)
    (hsum : Even (∑ d ∈ R, R.lcm id / d)) :
    Even ((R.filter (fun d => 2^s ∣ d)).card) := by
  let L := R.lcm id
  let S := R.filter (fun d => 2^s ∣ d)
  rcases S.eq_empty_or_nonempty with hempty | ⟨d, hd⟩
  · change Even S.card
    rw [hempty, card_empty]
    exact ⟨0,rfl⟩
  have hL0 : L ≠ 0 := lcm_ne_zero_iff.mpr (fun d hd => (hpos d hd).ne')
  have hLd : 2^s ∣ L := (mem_filter.mp hd).2.trans (dvd_lcm (mem_filter.mp hd).1)
  have hfL : L.factorization 2 = s := by
    have hlo := (Nat.prime_two.pow_dvd_iff_le_factorization hL0).mp hLd
    have hhi : L.factorization 2 ≤ s := by
      change (R.lcm id).factorization 2 ≤ s
      rw [Finset.factorization_lcm (f := id) (fun d hd => (hpos d hd).ne') 2]
      apply Finset.sup_le
      intro x hx
      exact Nat.lt_succ_iff.mp (Nat.lt_of_not_ge (fun h =>
        hcap x hx ((Nat.prime_two.pow_dvd_iff_le_factorization (hpos x hx).ne').mpr h)))
    exact le_antisymm hhi hlo
  have hpar : (∑ x ∈ R, L/x) ≡ (∑ x ∈ R, if 2^s ∣ x then 1 else 0) [MOD 2] := by
    apply Nat.ModEq.sum
    intro x hx
    have hdiv : x ∣ L := dvd_lcm hx
    have hd0 : L/x ≠ 0 := (Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hdiv) (hpos x hx)).ne'
    have hfactor : (L/x).factorization 2 = s-x.factorization 2 := by
      rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, hfL]
    have iff₁ := Nat.prime_two.pow_dvd_iff_le_factorization (k := s) (hpos x hx).ne'
    have iff₂ := Nat.prime_two.dvd_iff_one_le_factorization hd0
    change (L/x)%2 = (if (2:ℕ)^s ∣ x then 1 else 0)%2
    split_ifs with h
    · have hxv := iff₁.mp h
      have hn : ¬ 2 ∣ L/x := by rw [iff₂, hfactor]; omega
      rw [Nat.dvd_iff_mod_eq_zero] at hn
      omega
    · have hxv := mt iff₁.mpr h
      have hy : 2 ∣ L/x := by rw [iff₂,hfactor]; omega
      rw [Nat.dvd_iff_mod_eq_zero] at hy
      omega
  rw [← sum_filter] at hpar
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.ModEq] at hpar
  rw [Nat.even_iff] at hsum ⊢
  exact hpar.symm.trans hsum

private theorem highLayer_empty_or_two (R : Finset ℕ) (s : ℕ)
    (hpos : ∀ d ∈ R, 0 < d) (hcap : ∀ d ∈ R, ¬ 2^(s+1) ∣ d)
    (hsum : Even (∑ d ∈ R, R.lcm id / d)) :
    (∀ d ∈ R, ¬ 2^s ∣ d) ∨
      ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ 2^s ∣ a ∧ 2^s ∣ b := by
  classical
  let S := R.filter (fun d => 2^s ∣ d)
  have hpar : Even S.card := highLayer_even R s hpos hcap hsum
  by_cases h : S.Nonempty
  · have hcard : 0 < S.card := card_pos.mpr h
    rw [Nat.even_iff] at hpar
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
    exact Or.inr ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,hab,
      (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
  · left
    intro d hd hdvd
    exact h ⟨d,mem_filter.mpr ⟨hd,hdvd⟩⟩

private theorem iterated_squaring_mod (p a s : ℕ) :
    Nat.rec (a % p) (fun _ x => x ^ 2 % p) s = a ^ (2 ^ s) % p := by
  induction s with
  | zero => simp
  | succ s ih =>
    change (Nat.rec (a % p) (fun _ x => x ^ 2 % p) s) ^ 2 % p = a ^ (2 ^ (s+1)) % p
    rw [ih, pow_succ 2, pow_mul, ← Nat.pow_mod]

private theorem prime_from_squares {n k s a : ℕ} (hk : 0 < k) (hlarge : k < (1 <<< (s+1)))
    (hn : n = k * (1 <<< (s+1)) + 1)
    (hres : Nat.rec (a % n) (fun _ x => x ^ 2 % n) s = n - 1) : n.Prime := by
  simp only [Nat.shiftLeft_eq, one_mul] at hlarge hn
  let Q : ℕ := 2 ^ (s+1)
  have hQ : 0 < Q := Nat.two_pow_pos _
  have hQ2 : 2 ≤ Q := by dsimp [Q]; rw [pow_succ]; have := Nat.two_pow_pos s; omega
  have hn3 : 3 ≤ n := by
    have hmul := Nat.mul_le_mul_right Q (show 1 ≤ k by omega)
    change n = k*Q+1 at hn
    simp only [one_mul] at hmul
    omega
  have n_odd : ¬ 2 ∣ n := by
    have two_dvd : 2 ∣ k * Q := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k
    change n = k*Q+1 at hn
    omega
  have hmod : a ^ (2 ^ s) ≡ n-1 [MOD n] := by
    unfold Nat.ModEq
    rw [← iterated_squaring_mod n a s, hres, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  by_contra hcomp
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrn : r ∣ n := Nat.minFac_dvd n
  have hr2 : r ≠ 2 := fun h => n_odd (h ▸ hrn)
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnz : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff n r).mpr hrn
  have hrpow : (a : ZMod r) ^ (2 ^ s) = -1 := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod.of_dvd hrn)
    simpa [Nat.cast_sub (show 1 ≤ n by omega), hnz] using he
  have hnot : (-1 : ZMod r) ≠ 1 := by
    intro h
    have he : (2 : ZMod r) = 0 := by linear_combination -h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast he)))
  have ha : (a : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.two_pow_pos s).ne'] at hrpow
    exact neg_ne_zero.mpr one_ne_zero hrpow.symm
  have hfull : (a : ZMod r) ^ (2 ^ (s+1)) = 1 := by
    rw [pow_succ 2, pow_mul, hrpow]
    norm_num
  have hord : orderOf (a : ZMod r) = Q :=
    orderOf_eq_prime_pow (by simpa [hrpow] using hnot) hfull
  have hdiv : Q ∣ r - 1 := hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
  have hqr : Q < r := by
    have := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < r - 1) hdiv
    omega
  have hr_sq : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  change k < Q at hlarge
  change n = k * Q + 1 at hn
  nlinarith [Nat.mul_lt_mul_of_pos_right hlarge hQ, Nat.pow_lt_pow_left hqr (by decide : 2 ≠ 0)]



private def smallPowMod (a m k : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ v => (v*v*(if b then a else 1)) % m) k

private theorem smallPowMod_eq (a m k : ℕ) : smallPowMod a m k = a^k % m := by
  induction k using Nat.binaryRec with
  | zero => simp [smallPowMod]
  | bit b k ih =>
    have step : smallPowMod a m (Nat.bit b k) =
        (smallPowMod a m k * smallPowMod a m k * (if b then a else 1)) % m := by
      unfold smallPowMod
      rw [Nat.binaryRec_eq]
      left
      simp only [Bool.false_eq_true, if_false, mul_one]
      rw [← Nat.mul_mod, one_mul]
    rw [step, ih]
    cases b
    · simp only [Bool.false_eq_true, if_false, mul_one, Nat.bit_false, two_mul, pow_add]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [if_true, Nat.bit_true, two_mul, pow_succ, pow_add]
      rw [Nat.mul_mod _ a, ← Nat.mul_mod]
      rw [Nat.mul_mod (a^k * a^k) a, Nat.mul_mod (a^k) (a^k)]
      exact Nat.mul_mod _ _ _

private abbrev Certificate := ℕ × ℕ × ℕ × ℕ

private def candidate (c : Certificate) : ℕ := c.1 * (1 <<< (c.2.1+2)) + 1

private def verifyPair (c : Certificate) : Bool :=
  let ⟨k,s,a,b⟩ := c
  let p := candidate c
  let r := (3*k)*(1 <<< (s+1))+1
  decide (0 < k ∧ k < (1 <<< (s+2)) ∧ 3*k < (1 <<< (s+1)) ∧ 11 < p) &&
    (Nat.rec (smallPowMod a p k) (fun _ x => x^2 % p) (s+1) == p-1) &&
    (Nat.rec (smallPowMod b r (3*k)) (fun _ x => x^2 % r) s == r-1)

private theorem verifyPair_sound (c : Certificate) (h : verifyPair c = true) :
    ∃ r : ℕ, (candidate c).Prime ∧ r.Prime ∧ 11 < candidate c ∧ 2*r+1 = 3*candidate c := by
  rcases c with ⟨k,s,a,b⟩
  let p := k*(1 <<< (s+2))+1
  let r := (3*k)*(1 <<< (s+1))+1
  change (decide (0 < k ∧ k < (1 <<< (s+2)) ∧ 3*k < (1 <<< (s+1)) ∧ 11 < p) &&
    (Nat.rec (smallPowMod a p k) (fun _ x => x^2 % p) (s+1) == p-1) &&
    (Nat.rec (smallPowMod b r (3*k)) (fun _ x => x^2 % r) s == r-1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hk,hkp,hkr,h11⟩,ha⟩,hb⟩ := h
  rw [smallPowMod_eq] at ha hb
  change ∃ r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p
  refine ⟨r, prime_from_squares hk hkp rfl ha,
    prime_from_squares (by omega : 0 < 3*k) hkr rfl hb, h11, ?_⟩
  dsimp only [p,r]
  simp only [Nat.shiftLeft_eq, one_mul, show s+2 = (s+1)+1 by omega, pow_succ]
  ring

private def verifyRow (i : ℕ) (row : Certificate × Certificate) : Bool :=
  let q := 1 <<< (2*i)
  let A := candidate row.1
  let B := candidate row.2
  decide (3*A ≤ 3*q ∧ 3*B ≤ 4*A ∧ 4*q ≤ 4*B) &&
    verifyPair row.1 && verifyPair row.2


private theorem verifyBlock_sound (first : ℕ) (rows : List (Certificate × Certificate))
    (verified : (rows.zipIdx first).all (fun (row, i) => verifyRow i row) = true)
    (i : ℕ) (hlo : first ≤ i) (hhi : i < first+rows.length)
    (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
  have hn : i-first < rows.length := by omega
  let row := rows[i-first]
  have hm : (row, first+(i-first)) ∈ rows.zipIdx first := by
    rw [List.mk_add_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hn
  rw [Nat.add_sub_of_le hlo] at hm
  have h := List.all_eq_true.mp verified _ hm
  change verifyRow i row = true at h
  simp only [verifyRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb,hc⟩,hA⟩,hC⟩ := h
  by_cases hB' : B < 4*candidate row.1
  · obtain ⟨r,hp,hr,h11,hrp⟩ := verifyPair_sound _ hA
    exact ⟨candidate row.1,r,hp,hr,h11,hrp,ha.trans hB0.le,hB'⟩
  obtain ⟨r,hp,hr,h11,hrp⟩ := verifyPair_sound _ hC
  exact ⟨candidate row.2,r,hp,hr,h11,hrp,hb.trans (Nat.le_of_not_gt hB'),
    hB1.trans_le hc⟩


set_option maxRecDepth 4096 in
set_option maxHeartbeats 40000000 in
private theorem certified_window (i : ℕ) (lo : 257 ≤ i) (hi : i ≤ 512)
    (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
  have certify_257_264 (i : ℕ) (lo : 257 ≤ i) (hi : i ≤ 264)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3380953, 490, 3, 5), (1086267, 492, 17, 5)),
      ((3367602, 492, 19, 5), (270987, 496, 11, 5)),
      ((211722, 498, 5, 17), (265590, 498, 7, 7)),
      ((850110, 498, 17, 7), (273742, 500, 3, 5)),
      ((3368833, 498, 3, 5), (268390, 502, 3, 13)),
      ((215313, 504, 5, 19), (1073350, 502, 3, 7)),
      ((871318, 504, 3, 11), (269092, 506, 3, 11)),
      ((3360378, 504, 5, 17), (1052923, 506, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 257 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_265_272 (i : ℕ) (lo : 265 ≤ i) (hi : i ≤ 272)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3390637, 506, 3, 13), (1070247, 508, 13, 5)),
      ((3357438, 508, 5, 11), (4197067, 508, 3, 5)),
      ((844305, 512, 13, 13), (1057147, 512, 3, 5)),
      ((216955, 516, 3, 11), (1057105, 514, 3, 11)),
      ((212478, 518, 13, 5), (1068643, 516, 3, 7)),
      ((3371302, 516, 3, 5), (265300, 520, 3, 11)),
      ((13492, 526, 3, 11), (277218, 522, 7, 5)),
      ((860313, 522, 13, 5), (1116642, 522, 5, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 265 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_273_280 (i : ℕ) (lo : 273 ≤ i) (hi : i ≤ 280)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3367903, 522, 3, 5), (265053, 526, 7, 5)),
      ((845845, 526, 3, 29), (269595, 528, 7, 11)),
      ((213525, 530, 11, 7), (4206658, 526, 3, 5)),
      ((854683, 530, 3, 5), (1049370, 530, 11, 11)),
      ((854733, 532, 5, 7), (1055658, 532, 5, 11)),
      ((852357, 534, 5, 7), (275107, 536, 3, 5)),
      ((3370653, 534, 19, 5), (1052605, 536, 3, 11)),
      ((857715, 538, 7, 7), (271693, 540, 3, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 273 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_281_288 (i : ℕ) (lo : 281 ≤ i) (hi : i ≤ 288)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((210670, 542, 3, 11), (1090407, 540, 7, 5)),
      ((212292, 544, 11, 5), (278958, 544, 5, 7)),
      ((849753, 544, 5, 13), (1087005, 544, 29, 11)),
      ((3419242, 544, 3, 5), (1082727, 546, 5, 7)),
      ((13507233, 544, 5, 7), (1050582, 548, 7, 5)),
      ((209902, 552, 3, 5), (1089102, 550, 5, 11)),
      ((3467653, 550, 3, 5), (1055137, 552, 3, 5)),
      ((866458, 554, 3, 5), (1100923, 554, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 281 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_289_296 (i : ℕ) (lo : 289 ≤ i) (hi : i ≤ 296)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((871078, 556, 3, 7), (4214517, 554, 5, 7)),
      ((215425, 560, 3, 11), (266040, 560, 11, 23)),
      ((217707, 562, 5, 11), (1087675, 560, 3, 17)),
      ((3361503, 560, 5, 11), (1092210, 562, 11, 11)),
      ((865137, 564, 17, 5), (1070437, 564, 3, 5)),
      ((3450730, 564, 3, 7), (1078278, 566, 11, 5)),
      ((3361327, 566, 3, 7), (266052, 570, 5, 7)),
      ((843387, 570, 5, 13), (269422, 572, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 289 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_297_304 (i : ℕ) (lo : 297 ≤ i) (hi : i ≤ 304)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((13429207, 568, 3, 5), (1050085, 572, 3, 11)),
      ((862858, 574, 3, 5), (1091818, 574, 3, 5)),
      ((839547, 576, 19, 5), (4201318, 574, 3, 5)),
      ((3392763, 576, 5, 7), (4239778, 576, 3, 11)),
      ((848895, 580, 7, 7), (1085185, 580, 3, 11)),
      ((3356563, 580, 3, 11), (1094982, 582, 5, 11)),
      ((854047, 584, 3, 5), (4227345, 582, 7, 7)),
      ((3392025, 584, 17, 17), (1098387, 586, 5, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 297 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_305_312 (i : ℕ) (lo : 305 ≤ i) (hi : i ≤ 312)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((855925, 588, 3, 11), (272958, 590, 11, 5)),
      ((843207, 590, 5, 11), (273588, 592, 5, 19)),
      ((3425043, 590, 7, 5), (265407, 594, 5, 7)),
      ((846045, 594, 7, 11), (1063785, 594, 11, 7)),
      ((865227, 596, 7, 5), (1070577, 596, 11, 5)),
      ((846778, 598, 3, 5), (4360795, 596, 3, 11)),
      ((214290, 602, 7, 7), (4243162, 598, 3, 17)),
      ((213495, 604, 7, 11), (1063818, 602, 11, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 305 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_313_320 (i : ℕ) (lo : 313 ≤ i) (hi : i ≤ 320)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((218182, 606, 3, 17), (1083082, 604, 3, 5)),
      ((13449918, 602, 7, 5), (1086795, 606, 7, 7)),
      ((3394537, 606, 3, 19), (4217013, 606, 7, 5)),
      ((841353, 610, 7, 5), (1055682, 610, 5, 7)),
      ((862245, 612, 11, 11), (4262910, 610, 11, 7)),
      ((868770, 614, 11, 13), (16897, 620, 3, 5)),
      ((3399967, 614, 3, 7), (274707, 618, 5, 11)),
      ((840178, 618, 3, 5), (273517, 620, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 313 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_321_328 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 328)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((853327, 620, 3, 5), (16533, 626, 7, 5)),
      ((842710, 622, 3, 7), (271515, 624, 11, 11)),
      ((841390, 624, 3, 29), (4219413, 622, 7, 5)),
      ((861435, 626, 7, 13), (1093153, 626, 3, 5)),
      ((3427582, 626, 3, 7), (278865, 630, 11, 13)),
      ((847983, 630, 7, 5), (1087947, 630, 5, 11)),
      ((846537, 632, 7, 5), (1111473, 632, 5, 7)),
      ((13423350, 630, 7, 7), (274917, 636, 17, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 321 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_329_336 (i : ℕ) (lo : 329 ≤ i) (hi : i ≤ 336)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((13432525, 632, 3, 13), (1090777, 636, 3, 5)),
      ((3451137, 636, 7, 5), (4240690, 636, 3, 13)),
      ((212817, 642, 5, 7), (272422, 642, 3, 7)),
      ((3369450, 640, 11, 11), (267555, 644, 7, 11)),
      ((3406858, 642, 3, 5), (1048657, 644, 3, 5)),
      ((3364275, 644, 11, 11), (270750, 648, 7, 11)),
      ((209748, 650, 13, 5), (264270, 650, 7, 7)),
      ((13173, 656, 5, 7), (4200417, 648, 7, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 329 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_337_344 (i : ℕ) (lo : 337 ≤ i) (hi : i ≤ 344)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((862030, 652, 3, 7), (1062015, 652, 11, 11)),
      ((3402163, 652, 3, 11), (1060762, 654, 3, 7)),
      ((3371227, 654, 3, 11), (4199785, 654, 3, 7)),
      ((862305, 658, 29, 11), (1073893, 658, 3, 5)),
      ((13435713, 656, 5, 7), (276667, 662, 3, 7)),
      ((210427, 664, 3, 5), (267897, 664, 11, 5)),
      ((857955, 664, 13, 17), (4223737, 662, 3, 13)),
      ((846145, 666, 3, 13), (1056355, 666, 3, 13))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 337 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_345_352 (i : ℕ) (lo : 345 ≤ i) (hi : i ≤ 352)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3468390, 666, 11, 7), (266875, 670, 3, 13)),
      ((845085, 670, 11, 11), (1052718, 670, 7, 5)),
      ((850647, 672, 13, 5), (273663, 674, 11, 5)),
      ((3355935, 672, 13, 7), (4238455, 672, 3, 17)),
      ((3435573, 674, 7, 5), (268750, 678, 3, 13)),
      ((3357193, 676, 3, 11), (4211047, 676, 3, 5)),
      ((217012, 682, 3, 7), (1057830, 680, 11, 7)),
      ((859218, 682, 11, 5), (1086843, 682, 7, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 345 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_353_360 (i : ℕ) (lo : 353 ≤ i) (hi : i ≤ 360)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((210055, 686, 3, 7), (262702, 686, 3, 7)),
      ((13342, 692, 3, 5), (1059357, 686, 5, 11)),
      ((843225, 688, 7, 7), (1050267, 688, 11, 5)),
      ((862467, 690, 5, 11), (1095042, 690, 5, 11)),
      ((3424138, 690, 3, 5), (272230, 694, 3, 11)),
      ((3386563, 692, 3, 23), (17263, 700, 3, 7)),
      ((852450, 696, 7, 11), (4194387, 694, 5, 7)),
      ((862015, 698, 3, 13), (262893, 700, 5, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 353 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_361_368 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 368)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3367623, 698, 11, 5), (4215453, 698, 19, 5)),
      ((217788, 704, 5, 7), (274068, 704, 5, 7)),
      ((863542, 704, 3, 5), (4203177, 702, 5, 19)),
      ((13275, 712, 11, 11), (271977, 708, 23, 5)),
      ((3373533, 706, 7, 5), (1079778, 708, 5, 11)),
      ((843462, 710, 5, 7), (270342, 712, 7, 5)),
      ((869485, 712, 3, 7), (1095867, 712, 13, 5)),
      ((855873, 714, 7, 5), (4217178, 712, 5, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 361 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_369_376 (i : ℕ) (lo : 369 ≤ i) (hi : i ≤ 376)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3416290, 714, 3, 7), (1064595, 716, 11, 11)),
      ((867898, 718, 3, 5), (1098015, 718, 7, 11)),
      ((858970, 720, 3, 11), (1051837, 720, 3, 5)),
      ((213852, 724, 7, 5), (4247442, 720, 7, 5)),
      ((3447315, 722, 17, 7), (1070203, 724, 3, 7)),
      ((3460690, 724, 3, 11), (263865, 728, 13, 11)),
      ((844390, 728, 3, 11), (4230657, 726, 5, 11)),
      ((13455885, 726, 11, 7), (1116865, 730, 3, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 369 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_377_384 (i : ℕ) (lo : 377 ≤ i) (hi : i ≤ 384)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((841243, 732, 3, 31), (1084950, 732, 11, 11)),
      ((844638, 734, 11, 5), (1092253, 734, 3, 5)),
      ((839245, 736, 3, 7), (4226830, 734, 3, 7)),
      ((871405, 738, 3, 7), (16480, 744, 3, 7)),
      ((871647, 740, 11, 5), (4198665, 738, 11, 7)),
      ((854950, 742, 3, 7), (4235917, 740, 3, 5)),
      ((13468323, 740, 5, 17), (267372, 746, 5, 11)),
      ((3375787, 744, 3, 5), (16875, 752, 11, 19))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 377 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_385_392 (i : ℕ) (lo : 385 ≤ i) (hi : i ≤ 392)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3421482, 746, 5, 17), (1051398, 748, 5, 7)),
      ((13465843, 746, 3, 5), (17208, 756, 5, 7)),
      ((857745, 752, 11, 11), (1097542, 752, 3, 5)),
      ((3468927, 752, 13, 5), (4230163, 752, 3, 11)),
      ((859665, 756, 11, 7), (267175, 758, 3, 7)),
      ((214837, 760, 3, 5), (4336833, 756, 5, 11)),
      ((846345, 760, 11, 13), (1062097, 760, 3, 5)),
      ((215643, 764, 5, 19), (275217, 764, 11, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 385 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_393_400 (i : ℕ) (lo : 393 ≤ i) (hi : i ≤ 400)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((840138, 764, 5, 11), (4226253, 762, 7, 5)),
      ((3441285, 764, 7, 13), (270235, 768, 3, 19)),
      ((3462942, 766, 5, 11), (1061157, 768, 11, 5)),
      ((13444695, 766, 7, 7), (276822, 772, 19, 5)),
      ((843418, 772, 3, 13), (4242945, 770, 11, 11)),
      ((854590, 774, 3, 7), (4201255, 772, 3, 11)),
      ((3366223, 774, 3, 5), (1069242, 776, 7, 5)),
      ((3377637, 776, 13, 5), (1055085, 778, 11, 13))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 393 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_401_408 (i : ℕ) (lo : 401 ≤ i) (hi : i ≤ 408)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((865377, 780, 11, 5), (16410, 786, 11, 7)),
      ((842535, 782, 7, 29), (273463, 784, 3, 7)),
      ((3371922, 782, 5, 13), (4200802, 782, 3, 7)),
      ((212007, 788, 13, 5), (4363747, 784, 3, 5)),
      ((213622, 790, 3, 11), (1089477, 788, 19, 5)),
      ((3368350, 788, 3, 7), (272988, 792, 5, 7)),
      ((852610, 792, 3, 7), (268750, 794, 3, 7)),
      ((13450323, 790, 7, 5), (266887, 796, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 401 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_409_416 (i : ℕ) (lo : 409 ≤ i) (hi : i ≤ 416)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3413617, 794, 3, 7), (4200747, 794, 5, 17)),
      ((3469195, 796, 3, 11), (1109563, 798, 3, 5)),
      ((3363835, 798, 3, 13), (4252450, 798, 3, 11)),
      ((212145, 804, 7, 7), (1110517, 802, 3, 13)),
      ((3479413, 802, 3, 5), (4242418, 802, 3, 5)),
      ((211932, 808, 11, 5), (4235497, 804, 3, 5)),
      ((841533, 808, 5, 13), (1097497, 808, 3, 5)),
      ((13535205, 806, 11, 11), (1074133, 810, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 409 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_417_424 (i : ℕ) (lo : 417 ≤ i) (hi : i ≤ 424)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3367275, 810, 11, 7), (1107363, 812, 5, 13)),
      ((844662, 814, 5, 11), (17052, 820, 13, 5)),
      ((3387387, 814, 5, 17), (4378183, 814, 3, 5)),
      ((3386173, 816, 3, 11), (1092298, 818, 3, 5)),
      ((3355735, 818, 3, 13), (4196038, 818, 3, 5)),
      ((3416023, 820, 3, 23), (4234825, 820, 3, 11)),
      ((3416997, 822, 5, 7), (1049677, 824, 3, 5)),
      ((3368313, 824, 5, 7), (1052595, 826, 7, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 417 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_425_432 (i : ℕ) (lo : 425 ≤ i) (hi : i ≤ 432)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3360462, 826, 5, 11), (1084387, 828, 3, 5)),
      ((861795, 830, 13, 7), (4205793, 828, 5, 37)),
      ((3394033, 830, 3, 5), (1099383, 832, 5, 7)),
      ((3392205, 832, 7, 7), (1062613, 834, 3, 5)),
      ((3370125, 834, 7, 7), (1094917, 836, 3, 5)),
      ((3440227, 836, 3, 5), (268237, 840, 3, 5)),
      ((13443507, 836, 29, 5), (4376325, 838, 7, 11)),
      ((13447, 848, 3, 5), (4266465, 840, 11, 19))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 425 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_433_440 (i : ℕ) (lo : 433 ≤ i) (hi : i ≤ 440)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3452155, 842, 3, 11), (1102858, 844, 3, 7)),
      ((868405, 846, 3, 11), (4226167, 844, 3, 5)),
      ((841783, 848, 3, 11), (1068705, 848, 7, 43)),
      ((866062, 850, 3, 7), (262845, 852, 13, 7)),
      ((217833, 854, 29, 5), (4310950, 850, 3, 13)),
      ((214585, 856, 3, 19), (17340, 860, 7, 19)),
      ((217087, 858, 3, 7), (262642, 858, 3, 7)),
      ((3370482, 856, 17, 5), (1086273, 858, 11, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 433 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_441_448 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 448)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3466585, 858, 3, 7), (1049698, 860, 3, 7)),
      ((852133, 862, 3, 5), (1088467, 862, 3, 11)),
      ((3356922, 862, 5, 11), (1073215, 864, 3, 7)),
      ((3466255, 864, 3, 7), (4326297, 864, 7, 5)),
      ((3368650, 866, 3, 11), (267015, 870, 13, 11)),
      ((845683, 870, 3, 5), (267532, 872, 3, 5)),
      ((843730, 872, 3, 7), (4264987, 870, 3, 11)),
      ((3384477, 872, 11, 5), (267157, 876, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 441 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_449_456 (i : ℕ) (lo : 449 ≤ i) (hi : i ≤ 456)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((216742, 878, 3, 13), (1104975, 876, 7, 13)),
      ((3414883, 876, 3, 7), (4204738, 876, 3, 11)),
      ((3403285, 878, 3, 7), (4328365, 878, 3, 7)),
      ((839653, 882, 3, 5), (1056513, 882, 7, 5)),
      ((3383853, 882, 7, 5), (1116730, 884, 3, 7)),
      ((848793, 886, 13, 5), (1088235, 886, 13, 7)),
      ((216333, 890, 11, 5), (1057303, 888, 3, 7)),
      ((3365023, 888, 3, 13), (1063270, 890, 3, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 449 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_457_464 (i : ℕ) (lo : 457 ≤ i) (hi : i ≤ 464)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((211980, 894, 13, 13), (1058038, 892, 3, 11)),
      ((3374947, 892, 3, 5), (1051137, 894, 5, 7)),
      ((13542123, 892, 5, 29), (1109422, 896, 3, 5)),
      ((3395490, 896, 13, 11), (273672, 900, 11, 5)),
      ((3364875, 898, 13, 11), (4377465, 898, 13, 7)),
      ((3374305, 900, 3, 13), (1083090, 902, 7, 11)),
      ((212247, 906, 5, 11), (4283178, 902, 11, 5)),
      ((3417135, 904, 13, 7), (271950, 908, 13, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 457 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_465_472 (i : ℕ) (lo : 465 ≤ i) (hi : i ≤ 472)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3365667, 906, 5, 19), (4471525, 906, 3, 7)),
      ((853182, 910, 5, 7), (16976803, 906, 3, 5)),
      ((3422265, 910, 23, 19), (267078, 914, 13, 5)),
      ((3414030, 912, 7, 17), (16560, 920, 11, 19)),
      ((3386263, 914, 3, 5), (4267617, 914, 5, 7)),
      ((3389433, 916, 5, 7), (1092202, 918, 3, 11)),
      ((842085, 920, 7, 7), (1060773, 920, 5, 11)),
      ((13454118, 918, 11, 5), (1084830, 922, 7, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 465 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_473_480 (i : ℕ) (lo : 473 ≤ i) (hi : i ≤ 480)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3377433, 922, 11, 5), (4278090, 922, 7, 7)),
      ((213505, 928, 3, 7), (4211263, 924, 3, 19)),
      ((3412690, 926, 3, 11), (16905193, 924, 3, 11)),
      ((849673, 930, 3, 5), (1087470, 930, 11, 11)),
      ((215883, 934, 11, 5), (16967242, 928, 3, 5)),
      ((3396082, 932, 3, 5), (1055670, 934, 13, 13)),
      ((3423145, 934, 3, 7), (272707, 938, 3, 11)),
      ((3374343, 936, 5, 11), (1081245, 938, 13, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 473 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_481_488 (i : ℕ) (lo : 481 ≤ i) (hi : i ≤ 488)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((13512673, 936, 3, 13), (1060897, 940, 3, 5)),
      ((13522317, 938, 5, 7), (267498, 944, 5, 13)),
      ((3355470, 942, 11, 11), (4252405, 942, 3, 7)),
      ((3443115, 944, 11, 7), (4429683, 944, 5, 7)),
      ((3357462, 946, 5, 13), (1084377, 948, 13, 5)),
      ((3433377, 948, 7, 5), (263625, 952, 7, 7)),
      ((13438110, 948, 13, 11), (16786438, 948, 3, 13)),
      ((3439698, 952, 5, 11), (1065690, 954, 7, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 481 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_489_496 (i : ℕ) (lo : 489 ≤ i) (hi : i ≤ 496)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3376587, 954, 5, 11), (1059517, 956, 3, 5)),
      ((3429615, 956, 11, 11), (4251895, 956, 3, 7)),
      ((3422170, 958, 3, 11), (4352995, 958, 3, 17)),
      ((3378685, 960, 3, 7), (4207702, 960, 3, 5)),
      ((13817127, 960, 11, 5), (1067505, 964, 7, 7)),
      ((857962, 966, 3, 11), (1051003, 966, 3, 5)),
      ((218310, 970, 11, 7), (263398, 970, 3, 5)),
      ((3393093, 968, 5, 7), (1088013, 970, 11, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 489 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_497_504 (i : ℕ) (lo : 497 ≤ i) (hi : i ≤ 504)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((13440678, 968, 5, 7), (1093638, 972, 5, 17)),
      ((3368935, 972, 3, 7), (4259175, 972, 7, 11)),
      ((13527147, 972, 7, 5), (4403818, 974, 3, 5)),
      ((13644127, 974, 3, 11), (1057410, 978, 7, 17)),
      ((842343, 980, 5, 11), (1109163, 980, 5, 7)),
      ((3404842, 980, 3, 5), (4215057, 980, 13, 5)),
      ((13635825, 980, 11, 31), (272727, 986, 5, 11)),
      ((3408943, 984, 3, 13), (1052077, 986, 3, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 497 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_505_512 (i : ℕ) (lo : 505 ≤ i) (hi : i ≤ 512)
      (B : ℕ) (hB0 : 3*(1 <<< (2*i)) < B) (hB1 : B < 4*(1 <<< (2*i))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((3486538, 986, 3, 5), (1072018, 988, 3, 29)),
      ((13673658, 986, 11, 5), (4238593, 988, 3, 11)),
      ((13525183, 988, 3, 11), (4243773, 990, 19, 5)),
      ((13485037, 990, 3, 13), (4290298, 992, 3, 23)),
      ((3407293, 994, 3, 5), (4205910, 994, 7, 11)),
      ((13603570, 994, 3, 7), (271890, 1000, 11, 11)),
      ((215257, 1002, 3, 11), (4258030, 998, 3, 11)),
      ((3461955, 1000, 13, 11), (4209903, 1000, 5, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 505 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1

  by_cases h : i ≤ 264
  · exact certify_257_264 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 272
  · exact certify_265_272 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 280
  · exact certify_273_280 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 288
  · exact certify_281_288 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 296
  · exact certify_289_296 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 304
  · exact certify_297_304 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 312
  · exact certify_305_312 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 320
  · exact certify_313_320 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 328
  · exact certify_321_328 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 336
  · exact certify_329_336 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 344
  · exact certify_337_344 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 352
  · exact certify_345_352 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 360
  · exact certify_353_360 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 368
  · exact certify_361_368 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 376
  · exact certify_369_376 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 384
  · exact certify_377_384 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 392
  · exact certify_385_392 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 400
  · exact certify_393_400 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 408
  · exact certify_401_408 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 416
  · exact certify_409_416 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 424
  · exact certify_417_424 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 432
  · exact certify_425_432 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 440
  · exact certify_433_440 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 448
  · exact certify_441_448 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 456
  · exact certify_449_456 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 464
  · exact certify_457_464 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 472
  · exact certify_465_472 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 480
  · exact certify_473_480 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 488
  · exact certify_481_488 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 496
  · exact certify_489_496 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 504
  · exact certify_497_504 i (by omega) h B hB0 hB1
  exact certify_505_512 i (by omega) hi B hB0 hB1

/-- The highest remaining dyadic layer is empty. -/
def H1 : Prop :=
  ∀ e : ℕ, 1024 < e → Even e → let q := 2^e
    ∀ B : ℕ, 3*q < B → B < 4*q →
    (∀ p, 3 < p → q < p → 2*p < B → B < 3*p → p.Prime →
      ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
    (∀ p r : ℕ, 11 < p → p.Prime → 2*r+1 = 3*p →
      3*p ≤ B → B < 4*p → ¬ r.Prime) →
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R → B ∈ R → (∀ d ∈ R, d ≤ B) →
    (∀ p ∈ R, p.Prime → 3 < p → ∃ d ∈ R, 3*p ≤ d) →
    let T := insert q (insert (3*q) R)
    (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x+1 ∈ T) →
    (∀ d ∈ R, ¬ 2^(e-1) ∣ d) →
    let L := R.lcm id
    (∑ d ∈ R, 3*q*L/d) + 4*L ≠ 3*q*L

/-- The highest remaining dyadic layer has at least two denominators. -/
def H2 : Prop :=
  ∀ e : ℕ, 1024 < e → Even e → let q := 2^e
    ∀ B : ℕ, 3*q < B → B < 4*q →
    (∀ p, 3 < p → q < p → 2*p < B → B < 3*p → p.Prime →
      ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
    (∀ p r : ℕ, 11 < p → p.Prime → 2*r+1 = 3*p →
      3*p ≤ B → B < 4*p → ¬ r.Prime) →
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R → B ∈ R → (∀ d ∈ R, d ≤ B) →
    (∀ p ∈ R, p.Prime → 3 < p → ∃ d ∈ R, 3*p ≤ d) →
    let T := insert q (insert (3*q) R)
    (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x+1 ∈ T) →
    (∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ 2^(e-1) ∣ a ∧ 2^(e-1) ∣ b) →
    let L := R.lcm id
    (∑ d ∈ R, 3*q*L/d) + 4*L ≠ 3*q*L

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro noLayer twoLayer e he hpar
  dsimp only
  intro B hBlo hBhi hnopairs R hR hlo hhi hBR hmax hsmall hgap hsum
  let q : ℕ := 2^e
  let T := insert q (insert (3*q) R)
  have hq : 0 < q := Nat.two_pow_pos _
  have hpos : ∀ d ∈ R, 0 < d := fun d hd => by have := (hR d hd).1; omega
  have hcap : ∀ d ∈ R, ¬ q ∣ d := fun d hd => (hR d hd).2.2
  have hTpos : ∀ d ∈ T, 0 < d := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact hq
    rcases mem_insert.mp hd with rfl | hd
    · omega
    exact hpos d hd
  have hTmax : ∀ d ∈ T, d ≤ B := by
    have h3 : 3*q ≤ B := by have := hBlo; omega
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · omega
    rcases mem_insert.mp hd with rfl | hd
    · exact h3
    exact hmax d hd
  have hTmem : B ∈ T := mem_insert_of_mem (mem_insert_of_mem hBR)
  have hTsum : ∑ d ∈ T, 1/(d:ℝ) = 1 := augmented_unit_sum R hq hpos hcap hsum
  obtain ⟨A,hAT,hmin⟩ := Finset.exists_min_image T id ⟨B,hTmem⟩
  have hAB : 2*A ≤ B+1 := minimum_bound T hmin hTmax hTpos hTsum
  have newPrimeGap (p r : ℕ) (hp11 : 11 < p) (hp : p.Prime)
      (hrel : 2*r+1 = 3*p) (hlow : 3*p ≤ B) (hhigh : B < 4*p) : ¬ r.Prime := by
    intro hr
    exact gap_pair_obstruction T hp hr hp11 hrel hAT hTmem (by omega)
      hlow hhigh hTpos hTmax hgap hTsum
  obtain ⟨i,hi⟩ := hpar
  have hidx : e = 2*i := by omega
  have hpar₀ : Even e := ⟨i,hi⟩
  by_cases hcert : e ≤ 1024
  · obtain ⟨p,r,hp,hr,hp11,hrel,hlo,hhi⟩ := certified_window i
      (by omega : 257 ≤ i) (by omega : i ≤ 512) B
        (by simpa only [Nat.shiftLeft_eq, one_mul, ← hidx] using hBlo)
        (by simpa only [Nat.shiftLeft_eq, one_mul, ← hidx] using hBhi)
    exact newPrimeGap p r hp11 hp hrel hlo hhi hr
  let v : ℕ := 2^(e-1)
  by_cases hempty : ∀ d ∈ R, ¬ v ∣ d
  · exact noLayer e (by omega) hpar₀ B hBlo hBhi hnopairs newPrimeGap R hR hlo hhi hBR hmax hsmall hgap hempty hsum
  have hsome : ∃ d ∈ R, v ∣ d := by
    by_contra! h
    exact hempty h
  obtain ⟨d,hd,hvd⟩ := hsome
  have hvL : v ∣ R.lcm id := hvd.trans (dvd_lcm hd)
  have hvEven : Even v := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hsucc : e-1+1 = e := by omega
  have hvpos : 0 < v := Nat.two_pow_pos _
  have hqv : q = 2*v := by dsimp [q,v]; rw [← pow_succ', hsucc]
  have hsumEven := scaled_sum_even R hvpos hvEven hqv hvL hsum
  have hcap' : ∀ d ∈ R, ¬ 2^(e-1+1) ∣ d := by
    rw [hsucc]
    exact hcap
  have htwo := (highLayer_empty_or_two R (e-1) hpos hcap' hsumEven).resolve_left hempty
  exact twoLayer e (by omega) hpar₀ B hBlo hBhi hnopairs newPrimeGap R hR hlo hhi hBR hmax hsmall hgap htwo hsum


end OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1_H2_R1_H1_R1
