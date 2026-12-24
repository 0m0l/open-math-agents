import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1_H2_R1_H1_R1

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

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1_H1_R1_H2_R1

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

private def verifyRow (i : ℕ) (row : Certificate) : Bool :=
  let q := 1 <<< (2*i+1)
  let p := candidate row
  decide (3*p ≤ 3*q ∧ 3*q < 4*p) && verifyPair row


private theorem verifyBlock_sound (first : ℕ) (rows : List (Certificate))
    (verified : (rows.zipIdx first).all (fun (row, i) => verifyRow i row) = true)
    (i : ℕ) (hlo : first ≤ i) (hhi : i < first+rows.length)
    (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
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
  obtain ⟨⟨hlo,hhi⟩,cert⟩ := h
  obtain ⟨r,hp,hr,h11,hrp⟩ := verifyPair_sound row cert
  exact ⟨candidate row,r,hp,hr,h11,hrp,hB ▸ hlo,hB ▸ hhi⟩


set_option maxRecDepth 4096 in
set_option maxHeartbeats 40000000 in
private theorem certified_window (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 511)
    (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
  have certify_256_263 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 263)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (843675, 491, 11, 19),
      (210594, 495, 17, 5),
      (873086, 495, 3, 19),
      (210845, 499, 3, 7),
      (845490, 499, 7, 41),
      (841409, 501, 3, 7),
      (13356, 509, 23, 5),
      (217346, 507, 3, 7)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 256 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_264_271 (i : ℕ) (lo : 264 ≤ i) (hi : i ≤ 271)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (857889, 507, 7, 5),
      (839199, 509, 5, 7),
      (213096, 513, 11, 5),
      (854945, 513, 3, 11),
      (13115, 521, 3, 7),
      (3386670, 515, 11, 11),
      (3460871, 517, 3, 5),
      (839285, 521, 3, 7)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 264 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_272_279 (i : ℕ) (lo : 272 ≤ i) (hi : i ≤ 279)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (846170, 523, 3, 29),
      (3371606, 523, 3, 11),
      (3369881, 525, 3, 5),
      (868019, 529, 3, 7),
      (873414, 531, 7, 5),
      (846186, 533, 13, 5),
      (866271, 535, 5, 11),
      (857201, 537, 3, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 272 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_280_287 (i : ℕ) (lo : 280 ≤ i) (hi : i ≤ 287)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3437651, 537, 3, 5),
      (3389814, 539, 7, 5),
      (840459, 543, 7, 5),
      (214494, 547, 23, 5),
      (3388215, 545, 11, 43),
      (853226, 549, 3, 5),
      (3366650, 549, 3, 13),
      (868101, 553, 17, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 280 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_288_295 (i : ℕ) (lo : 288 ≤ i) (hi : i ≤ 295)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3398354, 553, 3, 7),
      (3379751, 555, 3, 11),
      (867029, 559, 3, 5),
      (857654, 561, 3, 11),
      (851549, 563, 3, 5),
      (215795, 567, 3, 11),
      (3401669, 565, 3, 7),
      (3369681, 567, 5, 13)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 288 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_296_303 (i : ℕ) (lo : 296 ≤ i) (hi : i ≤ 303)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (871214, 571, 3, 5),
      (217124, 575, 3, 5),
      (842535, 575, 7, 11),
      (211796, 579, 3, 11),
      (214421, 581, 3, 5),
      (854126, 581, 3, 5),
      (839846, 583, 3, 11),
      (850059, 585, 5, 11)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 296 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_304_311 (i : ℕ) (lo : 304 ≤ i) (hi : i ≤ 311)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3377049, 585, 5, 17),
      (3395699, 587, 3, 5),
      (3424379, 589, 3, 11),
      (847046, 593, 3, 5),
      (843129, 595, 11, 5),
      (211166, 599, 3, 7),
      (860859, 599, 7, 5),
      (215235, 603, 17, 17)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 304 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_312_319 (i : ℕ) (lo : 312 ≤ i) (hi : i ≤ 319)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3398621, 601, 3, 5),
      (853214, 605, 3, 11),
      (3408146, 605, 3, 5),
      (844185, 609, 17, 17),
      (215841, 613, 11, 5),
      (216495, 615, 11, 11),
      (3374241, 613, 11, 5),
      (3389430, 615, 13, 7)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 312 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_320_327 (i : ℕ) (lo : 320 ≤ i) (hi : i ≤ 327)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (855569, 619, 3, 5),
      (3395675, 619, 3, 13),
      (217614, 625, 5, 7),
      (3414941, 623, 3, 13),
      (859511, 627, 3, 7),
      (13484091, 625, 7, 5),
      (842745, 631, 11, 7),
      (217034, 635, 3, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 320 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_328_335 (i : ℕ) (lo : 328 ≤ i) (hi : i ≤ 335)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3396686, 633, 3, 5),
      (840414, 637, 5, 7),
      (3397445, 637, 3, 13),
      (3420066, 639, 5, 23),
      (212726, 645, 3, 5),
      (3413889, 643, 11, 5),
      (860909, 647, 3, 5),
      (13581, 655, 5, 7)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 328 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_336_343 (i : ℕ) (lo : 336 ≤ i) (hi : i ≤ 343)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3357509, 649, 3, 7),
      (854606, 653, 3, 5),
      (857234, 655, 3, 5),
      (842321, 657, 3, 5),
      (3362099, 657, 3, 17),
      (3359885, 659, 3, 7),
      (3362654, 661, 3, 7),
      (3437949, 663, 7, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 336 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_344_351 (i : ℕ) (lo : 344 ≤ i) (hi : i ≤ 351)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (862715, 667, 3, 19),
      (209810, 671, 3, 7),
      (3388626, 669, 7, 5),
      (210759, 675, 7, 5),
      (853841, 675, 3, 7),
      (855911, 677, 3, 5),
      (212166, 681, 7, 5),
      (218124, 683, 11, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 344 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_352_359 (i : ℕ) (lo : 352 ≤ i) (hi : i ≤ 359)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (212079, 685, 5, 11),
      (3362981, 683, 3, 7),
      (3479345, 685, 3, 11),
      (3411195, 687, 7, 13),
      (843774, 691, 11, 5),
      (3410606, 691, 3, 11),
      (3433679, 693, 3, 11),
      (3381881, 695, 3, 7)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 352 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_360_367 (i : ℕ) (lo : 360 ≤ i) (hi : i ≤ 367)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3356321, 697, 3, 5),
      (217341, 703, 5, 7),
      (213891, 705, 11, 5),
      (3458966, 703, 3, 11),
      (852810, 707, 11, 11),
      (3453531, 707, 5, 7),
      (3358721, 709, 3, 5),
      (873614, 713, 3, 11)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 360 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_368_375 (i : ℕ) (lo : 368 ≤ i) (hi : i ≤ 375)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (869430, 715, 7, 11),
      (3421941, 715, 5, 7),
      (13419, 725, 5, 11),
      (3359810, 719, 3, 7),
      (3366090, 721, 11, 17),
      (3389411, 723, 3, 11),
      (3363359, 725, 3, 7),
      (3379106, 727, 3, 11)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 368 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_376_383 (i : ℕ) (lo : 376 ≤ i) (hi : i ≤ 383)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (847529, 731, 3, 5),
      (3355794, 731, 7, 5),
      (856085, 735, 3, 11),
      (870401, 737, 3, 5),
      (872594, 739, 3, 5),
      (3367535, 739, 3, 11),
      (213540, 745, 7, 7),
      (848111, 745, 3, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 376 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_384_391 (i : ℕ) (lo : 384 ≤ i) (hi : i ≤ 391)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (855570, 747, 11, 7),
      (3396581, 747, 3, 11),
      (3455165, 749, 3, 19),
      (843689, 753, 3, 31),
      (3356814, 753, 5, 11),
      (3359759, 755, 3, 5),
      (857801, 759, 3, 17),
      (839091, 761, 7, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 384 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_392_399 (i : ℕ) (lo : 392 ≤ i) (hi : i ≤ 399)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (863469, 763, 7, 5),
      (3362625, 763, 11, 13),
      (3375806, 765, 3, 5),
      (212039, 771, 3, 5),
      (3371261, 769, 3, 5),
      (863526, 773, 7, 5),
      (3424919, 773, 3, 11),
      (862031, 777, 3, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 392 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_400_407 (i : ℕ) (lo : 400 ≤ i) (hi : i ≤ 407)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3448626, 777, 13, 5),
      (857489, 781, 3, 11),
      (212535, 785, 7, 11),
      (853991, 785, 3, 5),
      (3451694, 785, 3, 11),
      (3464001, 787, 5, 11),
      (3429009, 789, 5, 7),
      (216359, 795, 3, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 400 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_408_415 (i : ℕ) (lo : 408 ≤ i) (hi : i ≤ 415)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3363431, 793, 3, 5),
      (13537715, 793, 3, 11),
      (212019, 801, 5, 7),
      (3444506, 799, 3, 23),
      (3471086, 801, 3, 5),
      (3455841, 803, 5, 7),
      (3375239, 805, 3, 11),
      (3377829, 807, 17, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 408 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_416_423 (i : ℕ) (lo : 416 ≤ i) (hi : i ≤ 423)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (13601175, 807, 13, 11),
      (848085, 813, 19, 11),
      (3368061, 813, 7, 5),
      (842649, 817, 5, 11),
      (3383205, 817, 11, 11),
      (3385599, 819, 11, 5),
      (3394265, 821, 3, 11),
      (839351, 825, 3, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 416 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_424_431 (i : ℕ) (lo : 424 ≤ i) (hi : i ≤ 431)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (13623554, 823, 3, 5),
      (865719, 829, 5, 7),
      (210630, 833, 11, 13),
      (3385875, 831, 7, 7),
      (3364074, 833, 5, 11),
      (3425331, 835, 5, 11),
      (215469, 841, 5, 11),
      (13514171, 837, 3, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 424 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_432_439 (i : ℕ) (lo : 432 ≤ i) (hi : i ≤ 439)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (216591, 845, 11, 5),
      (210155, 847, 3, 7),
      (215450, 849, 3, 11),
      (3428055, 847, 17, 7),
      (3363110, 849, 3, 7),
      (3407765, 851, 3, 7),
      (3359090, 853, 3, 13),
      (214854, 859, 23, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 432 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_440_447 (i : ℕ) (lo : 440 ≤ i) (hi : i ≤ 447)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (842369, 859, 3, 5),
      (214484, 863, 3, 5),
      (3370895, 861, 3, 7),
      (3404454, 863, 19, 5),
      (862451, 867, 3, 7),
      (860195, 869, 3, 11),
      (3417329, 869, 3, 7),
      (3489554, 871, 3, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 440 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_448_455 (i : ℕ) (lo : 448 ≤ i) (hi : i ≤ 455)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3460649, 873, 3, 7),
      (3447374, 875, 3, 5),
      (3441434, 877, 3, 13),
      (862439, 881, 3, 7),
      (871986, 883, 5, 11),
      (863589, 885, 5, 11),
      (214994, 889, 3, 37),
      (869174, 889, 3, 7)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 448 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_456_463 (i : ℕ) (lo : 456 ≤ i) (hi : i ≤ 463)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3378879, 889, 5, 11),
      (3459369, 891, 7, 5),
      (3363246, 893, 13, 5),
      (861270, 897, 7, 11),
      (13628085, 895, 7, 11),
      (3356295, 899, 11, 17),
      (13466619, 899, 13, 5),
      (851225, 905, 3, 7)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 456 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_464_471 (i : ℕ) (lo : 464 ≤ i) (hi : i ≤ 471)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3416039, 905, 3, 7),
      (13589694, 905, 5, 7),
      (852786, 911, 5, 7),
      (3416015, 911, 3, 11),
      (846834, 915, 13, 5),
      (3485334, 915, 11, 5),
      (868619, 919, 3, 5),
      (210249, 923, 11, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 464 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_472_479 (i : ℕ) (lo : 472 ≤ i) (hi : i ≤ 479)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3456830, 921, 3, 17),
      (3370641, 923, 5, 11),
      (13534626, 923, 5, 17),
      (3379530, 927, 13, 17),
      (3424166, 929, 3, 5),
      (3367359, 931, 7, 5),
      (13611666, 931, 5, 7),
      (3463586, 935, 3, 13)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 472 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_480_487 (i : ℕ) (lo : 480 ≤ i) (hi : i ≤ 487)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3363705, 937, 7, 13),
      (3405734, 939, 3, 5),
      (13685289, 939, 23, 5),
      (863526, 945, 11, 5),
      (211521, 949, 7, 5),
      (3419274, 947, 11, 5),
      (13477989, 947, 13, 5),
      (3395630, 951, 3, 11)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 480 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_488_495 (i : ℕ) (lo : 488 ≤ i) (hi : i ≤ 495)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3391595, 953, 3, 7),
      (3440634, 955, 13, 5),
      (3469361, 957, 3, 5),
      (13489451, 957, 3, 5),
      (3361206, 961, 7, 5),
      (860910, 965, 7, 13),
      (3393545, 965, 3, 11),
      (3466235, 967, 3, 11)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 488 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_496_503 (i : ℕ) (lo : 496 ≤ i) (hi : i ≤ 503)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (209751, 973, 13, 5),
      (860511, 973, 17, 5),
      (864854, 975, 3, 5),
      (3493706, 975, 3, 13),
      (3421965, 977, 7, 11),
      (3471569, 979, 3, 5),
      (851310, 983, 13, 19),
      (3383979, 983, 11, 5)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 496 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB


  have certify_504_511 (i : ℕ) (lo : 504 ≤ i) (hi : i ≤ 511)
      (B : ℕ) (hB : B = 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate) := [
      (3407826, 985, 7, 5),
      (210015, 991, 17, 7),
      (3440330, 989, 3, 11),
      (3376595, 991, 3, 7),
      (852725, 995, 3, 7),
      (3403299, 995, 13, 5),
      (13507094, 995, 3, 5),
      (864365, 1001, 3, 11)]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 504 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB

  by_cases h : i ≤ 263
  · exact certify_256_263 i (by omega) h B hB
  by_cases h : i ≤ 271
  · exact certify_264_271 i (by omega) h B hB
  by_cases h : i ≤ 279
  · exact certify_272_279 i (by omega) h B hB
  by_cases h : i ≤ 287
  · exact certify_280_287 i (by omega) h B hB
  by_cases h : i ≤ 295
  · exact certify_288_295 i (by omega) h B hB
  by_cases h : i ≤ 303
  · exact certify_296_303 i (by omega) h B hB
  by_cases h : i ≤ 311
  · exact certify_304_311 i (by omega) h B hB
  by_cases h : i ≤ 319
  · exact certify_312_319 i (by omega) h B hB
  by_cases h : i ≤ 327
  · exact certify_320_327 i (by omega) h B hB
  by_cases h : i ≤ 335
  · exact certify_328_335 i (by omega) h B hB
  by_cases h : i ≤ 343
  · exact certify_336_343 i (by omega) h B hB
  by_cases h : i ≤ 351
  · exact certify_344_351 i (by omega) h B hB
  by_cases h : i ≤ 359
  · exact certify_352_359 i (by omega) h B hB
  by_cases h : i ≤ 367
  · exact certify_360_367 i (by omega) h B hB
  by_cases h : i ≤ 375
  · exact certify_368_375 i (by omega) h B hB
  by_cases h : i ≤ 383
  · exact certify_376_383 i (by omega) h B hB
  by_cases h : i ≤ 391
  · exact certify_384_391 i (by omega) h B hB
  by_cases h : i ≤ 399
  · exact certify_392_399 i (by omega) h B hB
  by_cases h : i ≤ 407
  · exact certify_400_407 i (by omega) h B hB
  by_cases h : i ≤ 415
  · exact certify_408_415 i (by omega) h B hB
  by_cases h : i ≤ 423
  · exact certify_416_423 i (by omega) h B hB
  by_cases h : i ≤ 431
  · exact certify_424_431 i (by omega) h B hB
  by_cases h : i ≤ 439
  · exact certify_432_439 i (by omega) h B hB
  by_cases h : i ≤ 447
  · exact certify_440_447 i (by omega) h B hB
  by_cases h : i ≤ 455
  · exact certify_448_455 i (by omega) h B hB
  by_cases h : i ≤ 463
  · exact certify_456_463 i (by omega) h B hB
  by_cases h : i ≤ 471
  · exact certify_464_471 i (by omega) h B hB
  by_cases h : i ≤ 479
  · exact certify_472_479 i (by omega) h B hB
  by_cases h : i ≤ 487
  · exact certify_480_487 i (by omega) h B hB
  by_cases h : i ≤ 495
  · exact certify_488_495 i (by omega) h B hB
  by_cases h : i ≤ 503
  · exact certify_496_503 i (by omega) h B hB
  exact certify_504_511 i (by omega) hi B hB

/-- The highest remaining dyadic layer is empty. -/
def H1 : Prop :=
  ∀ e : ℕ, 1024 < e → Odd e → let q := 2^e
    (∀ p, q < p → 2*p < 3*q → p.Prime →
      ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
    (∀ p r : ℕ, 11 < p → p.Prime → 2*r+1 = 3*p →
      3*p ≤ (3*q) → (3*q) < 4*p → ¬ r.Prime) →
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 3*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R →
    (∀ p ∈ R, p.Prime → 3 < p → p < q) →
    let T := insert q (insert (3*q) R)
    (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x+1 ∈ T) →
    (∀ d ∈ R, ¬ 2^(e-1) ∣ d) →
    let L := R.lcm id
    (∑ d ∈ R, 3*q*L/d) + 4*L ≠ 3*q*L

/-- The highest remaining dyadic layer has at least two denominators. -/
def H2 : Prop :=
  ∀ e : ℕ, 1024 < e → Odd e → let q := 2^e
    (∀ p, q < p → 2*p < 3*q → p.Prime →
      ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
    (∀ p r : ℕ, 11 < p → p.Prime → 2*r+1 = 3*p →
      3*p ≤ (3*q) → (3*q) < 4*p → ¬ r.Prime) →
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 3*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R →
    (∀ p ∈ R, p.Prime → 3 < p → p < q) →
    let T := insert q (insert (3*q) R)
    (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x+1 ∈ T) →
    (∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ 2^(e-1) ∣ a ∧ 2^(e-1) ∣ b) →
    let L := R.lcm id
    (∑ d ∈ R, 3*q*L/d) + 4*L ≠ 3*q*L

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro noLayer twoLayer e he hpar
  dsimp only
  intro hnopairs R hR hlo hhi hsmall hgap hsum
  let q : ℕ := 2^e
  let B : ℕ := 3*q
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
    have h3 : 3*q ≤ B := by omega
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · omega
    rcases mem_insert.mp hd with rfl | hd
    · exact h3
    exact (hR d hd).2.1.le
  have hTmem : B ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have hTsum : ∑ d ∈ T, 1/(d:ℝ) = 1 := augmented_unit_sum R hq hpos hcap hsum
  obtain ⟨A,hAT,hmin⟩ := Finset.exists_min_image T id ⟨B,hTmem⟩
  have hAB : 2*A ≤ B+1 := minimum_bound T hmin hTmax hTpos hTsum
  have newPrimeGap (p r : ℕ) (hp11 : 11 < p) (hp : p.Prime)
      (hrel : 2*r+1 = 3*p) (hlow : 3*p ≤ B) (hhigh : B < 4*p) : ¬ r.Prime := by
    intro hr
    exact gap_pair_obstruction T hp hr hp11 hrel hAT hTmem (by omega)
      hlow hhigh hTpos hTmax hgap hTsum
  obtain ⟨i,hi⟩ := hpar
  have hidx : e = 2*i+1 := by omega
  have hpar₀ : Odd e := ⟨i,hi⟩
  by_cases hcert : e ≤ 1024
  · obtain ⟨p,r,hp,hr,hp11,hrel,hlo,hhi⟩ := certified_window i
      (by omega : 256 ≤ i) (by omega : i ≤ 511) B (by simp only [B, q, Nat.shiftLeft_eq, one_mul, ← hidx])
    exact newPrimeGap p r hp11 hp hrel hlo hhi hr
  let v : ℕ := 2^(e-1)
  by_cases hempty : ∀ d ∈ R, ¬ v ∣ d
  · exact noLayer e (by omega) hpar₀ hnopairs newPrimeGap R hR hlo hhi hsmall hgap hempty hsum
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
  exact twoLayer e (by omega) hpar₀ hnopairs newPrimeGap R hR hlo hhi hsmall hgap htwo hsum


end OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1_H1_R1_H2_R1
