import OMAStatements.S_mo_434445

namespace OMA.S_mo_434445

def lg (p a : ℕ) : ℤ :=
  if (a % p) ^ (p / 2) % p = 0 then 0 else if (a % p) ^ (p / 2) % p = 1 then 1 else -1

def cc (n : ℕ) : ℤ := lg 13 n * lg 733 n

lemma fund : fundDisc 9529 = 9529 := by decide

lemma lg_eq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a : ℕ) :
    legendreSym p (a : ℤ) = lg p a := by
  have h1 := legendreSym.eq_pow p (a : ℤ)
  have hp1 : 1 < p := hp.out.one_lt
  have hp3 : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
  have hcast : (((a % p) ^ (p / 2) % p : ℕ) : ZMod p) = ((a : ℤ) : ZMod p) ^ (p / 2) := by
    simp [Nat.cast_pow, ZMod.natCast_mod]
  have hlt : (a % p) ^ (p / 2) % p < p := Nat.mod_lt _ (by omega)
  unfold lg
  rw [← hcast] at h1
  generalize (a % p) ^ (p / 2) % p = r at h1 hlt
  by_cases h0 : ((a : ℤ) : ZMod p) = 0
  · have hl : legendreSym p a = 0 := (legendreSym.eq_zero_iff p _).2 h0
    rw [hl] at h1 ⊢
    have : r = 0 := by
      have h2 : ((r : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using h1.symm
      rw [ZMod.natCast_eq_natCast_iff'] at h2
      rw [Nat.mod_eq_of_lt hlt] at h2; simpa using h2
    simp [this]
  · rcases legendreSym.eq_one_or_neg_one p h0 with hl | hl
    · rw [hl] at h1 ⊢
      have : r = 1 := by
        have h2 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1.symm
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp1] at h2
        exact h2
      simp [this]
    · rw [hl] at h1 ⊢
      haveI : Fact (2 < p) := ⟨hp3⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp at h1
      have hr1 : r ≠ 1 := by
        rintro rfl
        simp at h1
        exact ZMod.neg_one_ne_one h1
      simp [hr0, hr1]

lemma prod_apply_unit {R R' ι : Type*} [CommMonoid R] [CommMonoidWithZero R'] (s : Finset ι)
    (f : ι → MulChar R R') (u : Rˣ) : (∏ i ∈ s, f i) (u : R) = ∏ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MulChar.coeToFun_mul, Pi.mul_apply, ih]

lemma pf : Nat.primeFactors 9529 = {13, 733} := by
  have h : (9529 : ℕ) = 13 * 733 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  rfl

instance f13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance f733 : Fact (Nat.Prime 733) := ⟨by norm_num⟩

lemma kInt_unit (n : ℕ) (hc : Nat.Coprime n 9529) :
    kroneckerInt 9529 (n : ZMod (fundDisc 9529)) = cc n := by
  have hc' : Nat.Coprime n (fundDisc 9529) := by rw [fund]; exact hc
  have hu : ((ZMod.unitOfCoprime n hc' : (ZMod (fundDisc 9529))ˣ) : ZMod (fundDisc 9529)) = n :=
    ZMod.coe_unitOfCoprime n hc'
  rw [← hu]
  unfold kroneckerInt
  simp only [MulChar.coeToFun_mul, Pi.mul_apply]
  rw [prod_apply_unit]
  rw [dif_neg (by norm_num : ¬ (9529:ℕ) = 0), dif_pos trivial, MulChar.one_apply_coe, mul_one]
  have hcz : IsCoprime (n : ℤ) ((fundDisc 9529 : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd_natCast_natCast] using hc'
  have key : ∀ i ∈ (Nat.primeFactors 9529).attach,
      (oddPrimeChar i.1 (fundDisc 9529) (Nat.prime_of_mem_primeFactors i.2)
        (by
          have hpd : i.1 ∣ 9529 := Nat.dvd_of_mem_primeFactors i.2
          rw [fund]; exact hpd)) (ZMod.unitOfCoprime n hc' : ZMod (fundDisc 9529))
        = (fun p : ℕ => if p = 13 then legendreSym 13 n else legendreSym 733 n) i.1 := by
    rintro ⟨p, hp⟩ _
    have hp' := hp
    rw [pf] at hp'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rw [hu, ← Int.cast_natCast]
    rcases hp' with rfl | rfl
    · simp only [oddPrimeChar, if_neg (by norm_num : (13:ℕ) ≠ 2), if_pos rfl]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcz]
      rfl
    · simp only [oddPrimeChar, if_neg (by norm_num : (733:ℕ) ≠ 2), if_neg (by norm_num : (733:ℕ) ≠ 13)]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcz]
      rfl
  rw [Finset.prod_congr rfl key, Finset.prod_attach (f := fun p : ℕ => if p = 13 then legendreSym 13 n else legendreSym 733 n), pf, Finset.prod_pair (by norm_num)]
  simp only [if_pos rfl, if_neg (by norm_num : (733:ℕ) ≠ 13)]
  rw [lg_eq 13 (by norm_num), lg_eq 733 (by norm_num)]
  rfl

lemma lg_zero (p a : ℕ) (hp : 2 ≤ p) (h : p ∣ a) : lg p a = 0 := by
  unfold lg
  have : a % p = 0 := Nat.mod_eq_zero_of_dvd h
  rw [this, zero_pow (by omega)]
  simp

lemma kInt_eq (n : ℕ) : kroneckerInt 9529 (n : ZMod (fundDisc 9529)) = cc n := by
  by_cases hc : Nat.Coprime n 9529
  · exact kInt_unit n hc
  · have hnu : ¬ IsUnit (n : ZMod (fundDisc 9529)) := by
      rw [ZMod.isUnit_iff_coprime, fund]; exact hc
    rw [MulChar.map_nonunit _ hnu]
    have h : (9529 : ℕ) = 13 * 733 := by norm_num
    rw [h, Nat.coprime_mul_iff_right, not_and_or] at hc
    unfold cc
    rcases hc with h1 | h1
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num), not_not] at h1
      rw [lg_zero 13 n (by norm_num) h1]; simp
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num), not_not] at h1
      rw [lg_zero 733 n (by norm_num) h1]; simp

lemma kchar (n : ℕ) : kroneckerChar 9529 (n : ZMod (fundDisc 9529)) = ((cc n : ℤ) : ℂ) := by
  unfold kroneckerChar
  rw [MulChar.ringHomComp_apply, kInt_eq]
  simp

def Ws (g : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, a, m => if m = 1 then g a else 0
  | fuel + 1, a, m => if m = 0 then 0 else if m = 1 then g a else
      Ws g fuel a (m / 2) + Ws g fuel (a + m / 2) (m - m / 2)

lemma Ws_eq (g : ℕ → ℤ) : ∀ fuel a m, m ≤ 2 ^ fuel → Ws g fuel a m = ∑ i ∈ Finset.range m, g (a + i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a m hm
    simp only [pow_zero] at hm
    interval_cases m <;> simp [Ws]
  | succ k ih =>
    intro a m hm
    simp only [Ws]
    by_cases h0 : m = 0
    · subst h0; simp
    by_cases h1 : m = 1
    · subst h1; simp
    rw [if_neg h0, if_neg h1, ih a (m/2) (by rw [pow_succ] at hm; omega),
      ih (a + m/2) (m - m/2) (by rw [pow_succ] at hm; omega)]
    have : m = m / 2 + (m - m / 2) := by omega
    conv_rhs => rw [this, Finset.sum_range_add]
    simp [add_assoc]

def hg (q i : ℕ) : ℤ := ((q / (i + 1) : ℕ) : ℤ) + 1

lemma harm_le (q : ℕ) (hq : 0 < q) (n : ℕ) :
    (harmonic n : ℝ) ≤ (∑ i ∈ Finset.range n, hg q i : ℤ) / (q : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [add_div]
    have : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (hg q n : ℝ) / q := by
      unfold hg
      have hQ : (0:ℝ) < q := by exact_mod_cast hq
      rw [le_div_iff₀ hQ]
      have h1 := Nat.lt_div_mul_add (a := q) (show 0 < n + 1 by omega)
      generalize q / (n+1) = k at h1 ⊢
      have h2 : (q : ℝ) ≤ ((k : ℝ) + 1) * ((n : ℝ) + 1) := by
        have : q ≤ (k + 1) * (n + 1) := by nlinarith
        exact_mod_cast this
      have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
      push_cast
      rw [inv_mul_le_iff₀ hn]
      nlinarith
    push_cast at this
    linarith

lemma harm1024 : (harmonic 1024 : ℝ) ≤ 7509176213 / 1000000000 := by
  have h := harm_le 1000000000 (by norm_num) 1024
  have h2 := Ws_eq (hg 1000000000) 11 0 1024 (by norm_num)
  simp only [zero_add] at h2
  rw [← h2] at h
  have hc : Ws (hg 1000000000) 11 0 1024 = 7509176213 := by decide +kernel
  rw [hc] at h
  exact le_of_le_of_eq h (by norm_num)

lemma gamma_lt : Real.eulerMascheroniConstant < 0.5778 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024
  have e : Real.eulerMascheroniSeq' 1024 = (harmonic 1024 : ℝ) - Real.log (1024 : ℕ) := by
    unfold Real.eulerMascheroniSeq'
    rw [if_neg (by norm_num)]
  rw [e] at h
  have hl : Real.log (1024 : ℕ) = 10 * Real.log 2 := by
    rw [show ((1024:ℕ):ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  rw [hl] at h
  have h1 := harm1024
  have h2 := Real.log_two_gt_d9
  generalize (harmonic 1024 : ℝ) = H at h h1
  norm_num at h1 h2 ⊢
  linarith

lemma exp_gamma_lt : Real.exp Real.eulerMascheroniConstant < 1.7822 := by
  have h1 : Real.exp Real.eulerMascheroniConstant < Real.exp 0.5778 := Real.exp_lt_exp.2 gamma_lt
  have h2 := Real.exp_bound' (x := 0.5778) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

lemma loglog_lt : Real.log (Real.log 9529) < 2.2153 := by
  have hl3 := Real.log_three_lt_d9
  have hl2 := Real.log_two_lt_d9
  have hl5 := Real.log_five_lt_d9
  have h9600 : Real.log 9600 = 7 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
    rw [show (9600:ℝ) = 2^7 * 3 * 5^2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hsplit : Real.log 9529 = Real.log 9600 + Real.log (9529/9600) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hle := Real.log_le_sub_one_of_pos (x := 9529/9600) (by norm_num)
  have hL1 : Real.log 9529 ≤ 9.1622 := by
    norm_num at hl3 hl2 hl5 hle ⊢
    linarith
  have hpos : 0 < Real.log 9529 := Real.log_pos (by norm_num)
  have h2 : Real.log (Real.log 9529) ≤ Real.log 9.1622 := Real.log_le_log hpos hL1
  have h9 : Real.log 9.1622 = Real.log 9 + Real.log (9.1622 / 9) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]; push_cast; ring
  have hle2 := Real.log_le_sub_one_of_pos (x := 9.1622/9) (by norm_num)
  norm_num at hl3 hle2 h9 h2 ⊢
  linarith

lemma numeric : Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 9529) < 3.95 := by
  have h1 := exp_gamma_lt
  have h2 := loglog_lt
  have h3 : 0 < Real.log (Real.log 9529) := Real.log_pos (by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢; linarith)
  have h4 := Real.exp_pos Real.eulerMascheroniConstant
  nlinarith

lemma lg_vals (p a : ℕ) : lg p a = 0 ∨ lg p a = 1 ∨ lg p a = -1 := by
  unfold lg; split_ifs <;> simp

lemma cc_vals (n : ℕ) : cc n = 0 ∨ cc n = 1 ∨ cc n = -1 := by
  unfold cc
  rcases lg_vals 13 n with h | h | h <;> rcases lg_vals 733 n with h' | h' | h' <;> simp [h, h']

lemma cc_zero : cc 0 = 0 := by decide

lemma cc_per (n : ℕ) : cc (n + 9529) = cc n := by
  unfold cc lg
  have h1 : (n + 9529) % 13 = n % 13 := by omega
  have h2 : (n + 9529) % 733 = n % 733 := by omega
  rw [h1, h2]

def Mt : ℕ → ℕ → ℕ → ℤ × ℤ
  | 0, a, m => if m = 1 then (cc a, min 0 (cc a)) else (0, 0)
  | f + 1, a, m => if m = 0 then (0, 0) else if m = 1 then (cc a, min 0 (cc a)) else
      ((Mt f a (m / 2)).1 + (Mt f (a + m / 2) (m - m / 2)).1,
        min (Mt f a (m / 2)).2 ((Mt f a (m / 2)).1 + (Mt f (a + m / 2) (m - m / 2)).2))

lemma Mt_spec : ∀ f a m, m ≤ 2 ^ f → (Mt f a m).1 = ∑ i ∈ Finset.range m, cc (a + i) ∧
    ∀ j ≤ m, (Mt f a m).2 ≤ ∑ i ∈ Finset.range j, cc (a + i) := by
  intro f
  induction f with
  | zero =>
    intro a m hm
    simp only [pow_zero] at hm
    interval_cases m
    · simp [Mt]
    · refine ⟨by simp [Mt], ?_⟩
      intro j hj
      interval_cases j <;> simp [Mt]
  | succ k ih =>
    intro a m hm
    by_cases h0 : m = 0
    · subst h0; simp [Mt]
    by_cases h1 : m = 1
    · subst h1
      refine ⟨by simp [Mt], ?_⟩
      intro j hj
      interval_cases j <;> simp [Mt]
    have hA := ih a (m/2) (by rw [pow_succ] at hm; omega)
    have hB := ih (a + m/2) (m - m/2) (by rw [pow_succ] at hm; omega)
    simp only [Mt, if_neg h0, if_neg h1]
    have hm2 : m = m / 2 + (m - m / 2) := by omega
    constructor
    · rw [hA.1, hB.1]
      conv_rhs => rw [hm2, Finset.sum_range_add]
      simp [add_assoc]
    · intro j hj
      by_cases hj2 : j ≤ m / 2
      · exact le_trans (min_le_left _ _) (hA.2 j hj2)
      · have hj3 : j = m / 2 + (j - m / 2) := by omega
        have := hB.2 (j - m/2) (by omega)
        refine le_trans (min_le_right _ _) ?_
        rw [hj3, Finset.sum_range_add, hA.1]
        simp only [add_assoc] at this ⊢
        linarith

lemma Mt_val : Mt 14 0 9529 = (0, -53) := by decide +kernel

lemma T_period : ∑ i ∈ Finset.range 9529, cc i = 0 := by
  have := (Mt_spec 14 0 9529 (by norm_num)).1
  rw [Mt_val] at this
  simpa using this.symm

lemma T_min (r : ℕ) (hr : r ≤ 9529) : -53 ≤ ∑ i ∈ Finset.range r, cc i := by
  have := (Mt_spec 14 0 9529 (by norm_num)).2 r hr
  rw [Mt_val] at this
  simpa using this

lemma T_shift (n : ℕ) : ∑ i ∈ Finset.range (n + 9529), cc i = ∑ i ∈ Finset.range n, cc i := by
  rw [add_comm, Finset.sum_range_add, T_period, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm, cc_per]

lemma T_ge (n : ℕ) : -53 ≤ ∑ i ∈ Finset.range n, cc i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 9529
    · exact T_min n h
    · have := ih (n - 9529) (by omega)
      rw [← T_shift] at this
      rwa [show n - 9529 + 9529 = n by omega] at this

lemma T_N : ∑ i ∈ Finset.range 47248, cc i = -53 := by
  have h := Ws_eq (fun i => cc i) 16 0 47248 (by norm_num)
  simp only [zero_add] at h
  rw [← h]
  decide +kernel

def ff (q n : ℕ) : ℤ :=
  if cc n = 1 then ((q / n : ℕ) : ℤ) else if cc n = -1 then -((q / n : ℕ) : ℤ) - 1 else 0

lemma ff_le (q : ℕ) (hq : 0 < q) (n : ℕ) : (ff q n : ℝ) / q ≤ (cc n : ℝ) / n := by
  have hQ : (0:ℝ) < q := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ff, cc_zero]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := Nat.lt_div_mul_add (a := q) hn
  have h3 := Nat.div_mul_le_self q n
  unfold ff
  generalize q / n = k at h1 h3
  have h1' : (q:ℝ) < k * n + n := by exact_mod_cast h1
  have h3' : (k:ℝ) * n ≤ q := by exact_mod_cast h3
  rcases cc_vals n with h | h | h <;> simp only [h] <;> rw [div_le_div_iff₀ hQ hn'] <;> push_cast <;> norm_num <;> nlinarith

lemma partial_lb : (3950319796 : ℝ) / 1000000000 ≤ ∑ n ∈ Finset.range 47248, (cc n : ℝ) / n := by
  have h := Ws_eq (ff 1000000000) 16 0 47248 (by norm_num)
  simp only [zero_add] at h
  have hc : Ws (ff 1000000000) 16 0 47248 = 3950319796 := by decide +kernel
  rw [hc] at h
  have : ((3950319796 : ℤ) : ℝ) / (1000000000 : ℕ) = ∑ n ∈ Finset.range 47248, (ff 1000000000 n : ℝ) / (1000000000 : ℕ) := by
    rw [h]; push_cast; rw [Finset.sum_div]
  norm_num at this ⊢
  rw [this]
  apply Finset.sum_le_sum
  intro n _
  have := ff_le 1000000000 (by norm_num) n
  norm_num at this
  exact this

lemma tail_ind (x : ℝ) (hx : 0 < x) : ∀ M, 47248 ≤ M →
    ((∑ i ∈ Finset.range M, (cc i : ℝ)) + 53) * (M : ℝ) ^ (-x) ≤
      ∑ n ∈ Finset.range M, (cc n : ℝ) * (n : ℝ) ^ (-x) -
        ∑ n ∈ Finset.range 47248, (cc n : ℝ) * (n : ℝ) ^ (-x) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    have h := T_N
    have : (∑ i ∈ Finset.range 47248, (cc i : ℝ)) = -53 := by exact_mod_cast h
    rw [this]; simp
  | succ M hM ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hT : (-53 : ℝ) ≤ ∑ i ∈ Finset.range (M+1), (cc i : ℝ) := by exact_mod_cast T_ge (M+1)
    rw [Finset.sum_range_succ] at hT
    have hMpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hmono : ((M + 1 : ℕ) : ℝ) ^ (-x) ≤ (M : ℝ) ^ (-x) :=
      Real.rpow_le_rpow_of_nonpos hMpos (by push_cast; linarith) (by linarith)
    have hnn : 0 ≤ (∑ i ∈ Finset.range M, (cc i : ℝ)) + (cc M : ℝ) + 53 := by linarith
    have := mul_le_mul_of_nonneg_left hmono hnn
    nlinarith

lemma ne_one : kroneckerChar 9529 ≠ 1 := by
  intro h
  have h1 := kchar 19
  rw [h, MulChar.one_apply] at h1
  · have : cc 19 = -1 := by decide
    rw [this] at h1
    norm_num at h1
  · rw [ZMod.isUnit_iff_coprime, fund]; norm_num

lemma term_eq (x : ℝ) (n : ℕ) :
    LSeries.term (fun n : ℕ => kroneckerChar 9529 n) (x : ℂ) n
      = (((cc n : ℝ) * (n : ℝ) ^ (-x) : ℝ) : ℂ) := by
  rw [LSeries.term_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cc_zero]
  · rw [if_neg (by omega), kchar, Real.rpow_neg (Nat.cast_nonneg _)]
    push_cast
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    ring

lemma L_ge (x : ℝ) (hx : 1 < x) :
    ∑ n ∈ Finset.range 47248, (cc n : ℝ) * (n : ℝ) ^ (-x) ≤
      ((kroneckerChar 9529).LFunction (x : ℂ)).re := by
  have hs : 1 < (x : ℂ).re := by simpa using hx
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
  have hsum := (DirichletCharacter.LSeriesSummable_of_one_lt_re (kroneckerChar 9529) hs).LSeriesHasSum
  have h2 : HasSum (fun n : ℕ => (cc n : ℝ) * (n : ℝ) ^ (-x))
      (LSeries (fun n : ℕ => kroneckerChar 9529 n) (x : ℂ)).re := by
    have := Complex.hasSum_re hsum
    simpa [term_eq] using this
  apply ge_of_tendsto h2.tendsto_sum_nat
  rw [Filter.eventually_atTop]
  refine ⟨47248, fun M hM => ?_⟩
  have := tail_ind x (by linarith) M hM
  have hT : (-53 : ℝ) ≤ ∑ i ∈ Finset.range M, (cc i : ℝ) := by exact_mod_cast T_ge M
  have hp : 0 ≤ (M : ℝ) ^ (-x) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith

lemma L_one_ge : (3950319796 : ℝ) / 1000000000 ≤ ((kroneckerChar 9529).LFunction 1).re := by
  have hP : Continuous (fun x : ℝ => ∑ n ∈ Finset.range 47248, (cc n : ℝ) * (n : ℝ) ^ (-x)) := by
    apply continuous_finset_sum
    intro n _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cc_zero]; exact continuous_const
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      exact continuous_const.mul (continuous_const.rpow continuous_neg (fun _ => Or.inl hn'))
  have hL : ContinuousAt (fun x : ℝ => ((kroneckerChar 9529).LFunction (x : ℂ)).re) 1 := by
    have hd := (DirichletCharacter.differentiableAt_LFunction (kroneckerChar 9529) 1
      (Or.inr ne_one)).continuousAt
    have hc : ContinuousAt (fun x : ℝ => (x : ℂ)) 1 := Complex.continuous_ofReal.continuousAt
    have : ContinuousAt (fun x : ℝ => (kroneckerChar 9529).LFunction (x : ℂ)) 1 := by
      apply ContinuousAt.comp (g := (kroneckerChar 9529).LFunction) _ hc
      simpa using hd
    exact Complex.continuous_re.continuousAt.comp this
  have hF : ContinuousAt (fun x : ℝ => ((kroneckerChar 9529).LFunction (x : ℂ)).re -
      ∑ n ∈ Finset.range 47248, (cc n : ℝ) * (n : ℝ) ^ (-x)) 1 := hL.sub hP.continuousAt
  have hlim := hF.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hge : 0 ≤ ((kroneckerChar 9529).LFunction ((1:ℝ) : ℂ)).re -
      ∑ n ∈ Finset.range 47248, (cc n : ℝ) * (n : ℝ) ^ (-(1:ℝ)) := by
    apply ge_of_tendsto hlim
    apply eventually_nhdsWithin_of_forall
    intro x hx
    have := L_ge x hx
    simp only [sub_nonneg]; exact this
  have h1 : ∑ n ∈ Finset.range 47248, (cc n : ℝ) * (n : ℝ) ^ (-(1:ℝ)) =
      ∑ n ∈ Finset.range 47248, (cc n : ℝ) / n := by
    apply Finset.sum_congr rfl; intro n _; rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [h1] at hge
  have := partial_lb
  simp only [Complex.ofReal_one] at hge
  linarith

end OMA.S_mo_434445

theorem OMA.solution : type_of% @OMA.S_mo_434445.main := by
  refine ⟨9529, by norm_num, ?_, ?_, ?_⟩
  · rw [show (9529:ℕ) = 13 * 733 by norm_num, Nat.squarefree_mul_iff]
    refine ⟨by norm_num, (Nat.prime_iff.mp (by norm_num)).irreducible.squarefree,
      (Nat.prime_iff.mp (by norm_num)).irreducible.squarefree⟩
  · exact ⟨379465748318930788550239559708334138106032, 3887307693334796135921404100418383757565,
      by norm_num⟩
  · have h1 := OMA.S_mo_434445.numeric
    have h2 := OMA.S_mo_434445.L_one_ge
    have h3 : ((OMA.S_mo_434445.fundDisc 9529 : ℕ) : ℝ) = 9529 := by
      rw [OMA.S_mo_434445.fund]; norm_num
    rw [h3]
    norm_num at h1 h2 ⊢
    linarith
