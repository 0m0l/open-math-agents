import OMAReductions.R_oeis_a117339_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a117339.lean (author @schwein-zheng)
-- The declarations below are copied verbatim from that merged proof (all of it except its final OMA.solution), followed by this step's proof.
/-! Formal proof of OEIS A117339 ultimate periodicity via the 3-term Mahler S-unit
    finiteness theorem, 192-state automaton, Lyapunov contraction, and unified potential. -/
alias Qa:=mul_le_mul_of_nonneg_right
alias Qb:=mul_le_mul_of_nonneg_left
alias Qc:=le_trans
alias Qd:=Classical.choose_spec
alias Qe:=Nat.cast_nonneg
alias Qf:=dvd_mul_of_dvd_right
alias Qg:=Nat.prime_iff_prime_int
alias Qh:=mul_le_mul
alias Qi:=pow_add
alias Qj:=Finset.mem_range
alias Qk:=le_max_right
alias Ql:=le_max_left
alias Qm:=beq_iff_eq
alias Qn:=of_decide_eq_true
alias Qo:=Nat.sub_add_cancel
alias Qp:=abs_nonneg
alias Qq:=dvd_mul_of_dvd_left
alias Qr:=le_refl
alias Qs:=mul_nonpos_of_nonpos_of_nonneg
alias Qt:=mul_nonneg
alias Qu:=Prime.dvd_of_dvd_pow
alias Qv:=dvd_trans
alias Qw:=Polynomial.coeff_derivative
alias Qx:=Int.cast_ne_zero
alias Qy:=pow_ne_zero
alias Qz:=if_pos
alias Q0:=Int.cast_abs
alias Q1:=Nat.mul_div_cancel'
alias Q2:=abs_of_nonneg
alias Q3:=Real.log_le_log
alias Q4:=abs_of_pos
alias Q5:=Nat.le_mul_of_pos_left
alias Q6:=Real.log_nonneg
alias Q7:=List.mem_append_right
alias Q8:=mul_nonpos_of_nonneg_of_nonpos
alias Q9:=continuous_apply
alias QA:=List.all_eq_true
alias QB:=Nat.pow_lt_pow_iff_right
alias QC:=Finset.mem_insert_of_mem
alias QD:=Finset.sum_eq_single
alias QE:=Nat.mul_le_mul_left
alias QF:=Real.log_mul
alias QG:=Nat.le_of_dvd
alias QH:=Finset.sum_congr
alias QI:=lt_of_le_of_lt
alias QJ:=Finset.abs_sum_le_sum_abs
alias QK:=Nat.gcd_dvd_right
alias QL:=Finset.sum_le_sum
alias QM:=Finset.mem_filter
alias QN:=if_neg
alias QO:=Nat.add_assoc
alias QP:=Nat.succ_ne_zero
alias QQ:=Nat.gcd_dvd_left
alias QR:=mul_ne_zero
alias QS:=WellFounded.not_lt_min
alias QT:=Nat.cast_sub
alias QU:=Nat.cast_one
alias QV:=Finset.sum_eq_zero
alias QW:=le_of_lt
alias QX:=Nat.pow_le_pow_right
alias QY:=List.mem_append_left
alias QZ:=Polynomial.eval_eq_sum_range'
alias Za:=abs_le
alias Zb:=WellFounded.min_mem
alias Zc:=one_div_le_one_div_of_le
alias Zd:=mul_comm
alias Ze:=Nat.factorial_succ
alias Zf:=Nat.gcd_pos_of_pos_left
alias Zg:=Finset.mul_sum
alias Zh:=Finset.mem_insert_self
alias Zi:=Nat.choose_le_two_pow
alias Zj:=add_le_add
alias Zk:=Nat.Prime.dvd_iff_eq
alias Zl:=Finset.mem_univ
alias Zm:=dvd_sub
alias Zn:=dvd_pow_self
alias Zo:=Real.log_pos
alias Zp:=lt_of_lt_of_le
alias Zq:=List.mem_singleton
alias Zr:=zero_le_one
alias Zs:=pow_pos
alias Zt:=div_ne_zero
alias Zu:=Polynomial.finset_sum_coeff
alias Zv:=Nat.mul_pos
alias Zw:=Nat.mul_div_right
alias Zx:=max_le
alias Zy:=Nat.exists_eq_add_of_le
alias Zz:=List.cons_ne_nil
alias Z2:=pow_mul
alias Z3:=le_of_mul_le_mul_right
alias Z4:=dif_pos
alias Z5:=abs_add_le
alias Z6:=Real.dist_eq
alias Z7:=Finset.sum_sub_distrib
alias Z8:=Finset.sum_range_succ'
alias Z9:=le_of_mul_le_mul_left
alias ZA:=Nat.factorial_ne_zero
alias ZB:=pow_dvd_pow
alias ZC:=mul_right_comm
alias ZD:=Nat.dvd_gcd
alias ZE:=Nat.choose_mul_factorial_mul_factorial
alias ZF:=Finset.mem_singleton
alias ZG:=mul_one
alias ZH:=div_pow
alias ZI:=tendsto_const_nhds
alias ZJ:=div_nonneg
alias ZK:=Nat.coprime_primes
alias ZL:=Finset.prod_nonneg
alias ZM:=Finset.prod_insert
alias ZN:=min_le_right
alias ZO:=min_eq_right
alias ZP:=dvd_add
alias ZQ:=Nat.add_sub_of_le
alias ZR:=Finset.sum_filter
alias ZS:=Finset.card_range
alias ZT:=mul_dvd_mul_left
alias ZU:=div_nonpos_of_nonpos_of_nonneg
alias ZV:=max_eq_left
alias ZW:=Nat.factorization_le_iff_dvd
alias ZX:=List.mem_filter
alias ZY:=Finset.prod_pos
alias ZZ:=lt_or_gt_of_ne
alias Xa:=Nat.mul_le_mul
alias Xb:=Nat.coprime_add_self_right
alias Xc:=div_le_div_of_nonneg_left
alias Xd:=Nat.eq_of_mul_eq_mul_left
alias Xe:=dvd_mul_right
alias Xf:=Nat.choose_succ_right_eq
alias Xg:=Finset.le_sup
alias Xh:=mul_lt_mul_of_pos_right
alias Xi:=Nat.le_mul_of_pos_right
alias Xj:=Finset.prod_mul_distrib
alias Xk:=nsmul_eq_mul
alias Xl:=dif_neg
alias Xm:=abs_sub_comm
alias Xn:=abs_lt
alias Xo:=Nat.eq_zero_of_not_pos
alias Xp:=Nat.cast_pos
alias Xq:=Nat.sub_eq_zero_of_le
alias Xr:=Nat.factorization_pow
alias Xs:=Nat.factorization_mul
alias Xt:=Nat.factorization_gcd
alias Xu:=Nat.factorization_def
alias Xv:=mul_eq_zero
alias Xw:=mul_dvd_mul_iff_left
alias Xx:=min_le_left
alias Xy:=min_eq_left
alias Xz:=Nat.zero_le
alias X2:=Nat.le_succ
alias X3:=Nat.le_ceil
alias X4:=Nat.choose_le_choose
alias X5:=Finset.card_image_le
alias X6:=tendsto_nhds_unique
alias X7:=add_sub_cancel_left
alias X8:=Nat.lt_two_pow_self
alias X9:=Finset.card_le_card
alias XA:=div_mul_eq_mul_div
alias XB:=add_nonpos
alias XC:=Fintype.sum_option
alias XD:=mul_pos
alias XE:=abs_sub
alias XF:=Function.comp_def
alias XG:=Finset.prod_congr
alias XH:=mul_div_mul_left
alias XI:=Nat.lt_succ_self
alias XJ:=Nat.gcd_mul_left
alias XK:=Nat.dvd_add_left
alias XL:=Fintype.card_pos
alias XM:=Finset.mem_image
namespace A117339Proof
open OMA.S_oeis_a117339
def lpf (s : ℕ) : ℕ :=
  s.primeFactorsList.getLastD 1
lemma lpf_prime_of_two_le {s : ℕ} (hs : 2 ≤ s) : (lpf s).Prime := by
  unfold lpf
  have d5 : s.primeFactorsList ≠ [] := by
    intro h
    have k8 := Nat.prod_primeFactorsList (by omega : s ≠ 0)
    rw [h] at k8
    simp at k8
    omega
  rw [List.getLastD_eq_getLast? , List.getLast?_eq_some_getLast d5]
  simp only [Option.getD_some]
  exact Nat.prime_of_mem_primeFactorsList (List.getLast_mem d5)
lemma lpf_dvd_of_two_le {s : ℕ} (hs : 2 ≤ s) : lpf s ∣ s := by
  unfold lpf
  have d5 : s.primeFactorsList ≠ [] := by
    intro h
    have k8 := Nat.prod_primeFactorsList (by omega : s ≠ 0)
    rw [h] at k8
    simp at k8
    omega
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast d5]
  simp only [Option.getD_some]
  exact Nat.dvd_of_mem_primeFactorsList (List.getLast_mem d5)
lemma le_getLast_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≤ ·)) {p : ℕ}
    (hp : p ∈ l) (d5 : l ≠ []) : p ≤ l.getLast d5 := by
  induction l with
  | nil => exact absurd rfl d5
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [Zq] at hp
      subst hp; simp
    | cons b tl' =>
      rw [List.getLast_cons (Zz b tl')]
      rw [List.pairwise_cons] at h
      simp only [List.mem_cons] at hp
      rcases hp with rfl | m8
      · exact h.1 _ (List.getLast_mem (Zz b tl'))
      · exact ih h.2 (List.mem_cons.2 m8) (Zz b tl')
lemma le_lpf_of_prime_dvd {s p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hd : p ∣ s) : p ≤ lpf s := by
  unfold lpf
  have m8 : p ∈ s.primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega : s ≠ 0)).2 ⟨hp, hd⟩
  have d5 : s.primeFactorsList ≠ [] := List.ne_nil_of_mem m8
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast d5]
  simp only [Option.getD_some]
  exact le_getLast_of_pairwise (Nat.primeFactorsList_sorted s).pairwise m8 d5
lemma lpf_lt_of_not_prime {s : ℕ} (hs : 2 ≤ s) (i7 : ¬ s.Prime) : lpf s < s := by
  have o3 := lpf_dvd_of_two_le hs
  have d1 : lpf s ≤ s := QG (by omega) o3
  have d5 : lpf s ≠ s := by
    intro b2
    have hp := lpf_prime_of_two_le hs
    rw [b2] at hp
    exact i7 hp
  omega
lemma two_le_reduceSum {s : ℕ} (hs : 2 ≤ s) : 2 ≤ reduceSum s := by
  unfold reduceSum
  split_ifs with hp
  · exact hs
  · have d0 := lpf_lt_of_not_prime hs hp
    have o3 := lpf_dvd_of_two_le hs
    have f0 : 0 < lpf s := (lpf_prime_of_two_le hs).pos
    have b3 : lpf s * (s / lpf s) = s := Q1 o3
    change 2 ≤ s / lpf s
    by_contra h
    push Not at h
    have xw : s / lpf s ≤ 1 := by omega
    have : s ≤ lpf s := by
      calc s = lpf s * (s / lpf s) := b3.symm
        _ ≤ lpf s * 1 := QE _ xw
        _ = lpf s := Nat.mul_one _
    omega
lemma reduceSum_dvd (s : ℕ) : reduceSum s ∣ s := by
  unfold reduceSum
  split_ifs
  · exact dvd_refl s
  · by_cases hs : 2 ≤ s
    · exact Nat.div_dvd_of_dvd (lpf_dvd_of_two_le hs)
    · interval_cases s
      · simp
      · simp [Nat.primeFactorsList_one]
lemma redMulLpf {s : ℕ} (hs : 2 ≤ s) (i7 : ¬ s.Prime) :
    reduceSum s * lpf s = s := by
  unfold reduceSum
  rw [QN i7]
  exact Nat.div_mul_cancel (lpf_dvd_of_two_le hs)
lemma reduceSum_prime_eq {s : ℕ} (hp : s.Prime) : reduceSum s = s := by
  unfold reduceSum
  rw [Qz hp]
lemma reduceSum_le_half {s : ℕ} (hs : 2 ≤ s) (i7 : ¬ s.Prime) :
    2 * reduceSum s ≤ s := by
  have b3 := redMulLpf hs i7
  have g2 : 2 ≤ lpf s := (lpf_prime_of_two_le hs).two_le
  calc 2 * reduceSum s = reduceSum s * 2 := Nat.mul_comm _ _
    _ ≤ reduceSum s * lpf s := QE _ g2
    _ = s := b3
lemma term_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : ∀ n, 0 < term a b n
  | 0 => ha
  | 1 => hb
  | n + 2 => by
      have h1 := term_pos a b ha hb n
      have h2 := term_pos a b ha hb (n + 1)
      have hs : 2 ≤ term a b n + term a b (n + 1) := by omega
      have hr := two_le_reduceSum hs
      simp only [term]
      omega
lemma term_ge_two (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : ∀ n ≥ 2, 2 ≤ term a b n := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [term]
  have h1 := term_pos a b ha hb k
  have h2 := term_pos a b ha hb (k + 1)
  exact two_le_reduceSum (by omega)
def sumAt (a b n : ℕ) : ℕ :=
  term a b n + term a b (n + 1)
lemma sumAt_ge_four (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    4 ≤ sumAt a b n := by
  unfold sumAt
  have h1 := term_ge_two a b ha hb n hn
  have h2 := term_ge_two a b ha hb (n + 1) (by omega)
  omega
lemma term_add_two (a b n : ℕ) : term a b (n + 2) = reduceSum (sumAt a b n) := rfl
lemma eventually_periodic_of_pair_eq (a b i j : ℕ) (hij : i < j)
    (h1 : term a b i = term a b j) (h2 : term a b (i + 1) = term a b (j + 1)) :
    ∃ start period : ℕ, 0 < period ∧
      ∀ n ≥ start, term a b (n + period) = term a b n := by
  refine ⟨i, j - i, by omega, ?_⟩
  have b33    : ∀ k : ℕ, term a b (i + k + (j - i)) = term a b (i + k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 =>
        have : i + 0 + (j - i) = j := by omega
        rw [this, Nat.add_zero]
        exact h1.symm
      | 1 =>
        have : i + 1 + (j - i) = j + 1 := by omega
        rw [this]
        exact h2.symm
      | m + 2 =>
        have eq1 : i + (m + 2) + (j - i) = (i + m + (j - i)) + 2 := by omega
        have eq2 : i + (m + 2) = (i + m) + 2 := by omega
        rw [eq1, eq2, term_add_two, term_add_two]
        unfold sumAt
        have hm0 := ih m (by omega)
        have t2 := ih (m + 1) (by omega)
        have eq3 : i + m + (j - i) + 1 = i + (m + 1) + (j - i) := by omega
        have eq4 : i + (m + 1) = i + m + 1 := by omega
        rw [eq3, hm0, t2, eq4]
  intro n hn
  obtain ⟨k, rfl⟩ := Zy hn
  exact b33 k
lemma eventually_periodic_of_inf_bounded (a b B : ℕ)
    (aq : ∀ N, ∃ n ≥ N, term a b n ≤ B ∧ term a b (n + 1) ≤ B) :
    ∃ start period : ℕ, 0 < period ∧
      ∀ n ≥ start, term a b (n + period) = term a b n := by
  have hex : ∀ k : ℕ, ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ m, term a b (f m) ≤ B ∧ term a b (f m + 1) ≤ B := by
    intro _
    let step : ℕ → ℕ := λ n ↦ Classical.choose (aq (n + 1))
    have ec : ∀ n, n + 1 ≤ step n := λ n ↦ (Qd (aq (n + 1))).1
    have ke : ∀ n, term a b (step n) ≤ B ∧ term a b (step n + 1) ≤ B :=
      λ n ↦ (Qd (aq (n + 1))).2
    let f : ℕ → ℕ := Nat.rec (step 0) (λ _ prev ↦ step prev)
    refine ⟨f, strictMono_nat_of_lt_succ (λ m ↦ ?_), λ m ↦ ?_⟩
    · change f m < step (f m)
      have := ec (f m)
      omega
    · cases m with
      | zero => exact ke 0
      | succ m => exact ke (f m)
  obtain ⟨f, pf, a06⟩ := hex 0
  let g : ℕ → Fin (B + 1) × Fin (B + 1) :=
    λ   m ↦  (⟨term a b (f m), by have := (a06 m).1; omega⟩,
              ⟨term a b (f m + 1), by have := (a06 m).2; omega⟩)
  obtain ⟨m1, m2, d5, b2⟩ := Finite.exists_ne_map_eq_of_infinite g
  have h1 : term a b (f m1) = term a b (f m2) := congrArg (λ p ↦ p.1.val) b2
  have h2 : term a b (f m1 + 1) = term a b (f m2 + 1) := congrArg (λ p ↦ p.2.val) b2
  rcases ZZ d5 with d0 | n0
  · exact eventually_periodic_of_pair_eq a b (f m1) (f m2) (pf d0) h1 h2
  · exact eventually_periodic_of_pair_eq a b (f m2) (f m1) (pf n0) h1.symm h2.symm
lemma eventually_periodic_of_bounded (a b B : ℕ) (hB : ∀ n, term a b n ≤ B) :
    ∃ start period : ℕ, 0 < period ∧
      ∀ n ≥ start, term a b (n + period) = term a b n :=
  eventually_periodic_of_inf_bounded a b B (λ N ↦ ⟨N, Qr _, hB N, hB (N + 1)⟩)
lemma gcd_succ_dvd (a b n : ℕ) :
    Nat.gcd (term a b (n + 1)) (term a b (n + 2)) ∣ Nat.gcd (term a b n) (term a b (n + 1)) := by
  have h1 : Nat.gcd (term a b (n + 1)) (term a b (n + 2)) ∣ term a b (n + 1) := QQ _ _
  have h2 : Nat.gcd (term a b (n + 1)) (term a b (n + 2)) ∣ term a b (n + 2) := QK _ _
  have h3 : term a b (n + 2) ∣ term a b n + term a b (n + 1) := reduceSum_dvd _
  have e02 : Nat.gcd (term a b (n + 1)) (term a b (n + 2)) ∣ term a b n + term a b (n + 1) :=
    Qv h2 h3
  have h0 : Nat.gcd (term a b (n + 1)) (term a b (n + 2)) ∣ term a b n :=
    (XK h1).1 e02
  exact ZD h0 h1
lemma gcd_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < Nat.gcd (term a b n) (term a b (n + 1)) :=
  Zf _ (term_pos a b ha hb n)
lemma gcd_antitone (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∀ {m n}, m ≤ n → Nat.gcd (term a b n) (term a b (n + 1)) ≤ Nat.gcd (term a b m) (term a b (m + 1)) := by
  intro m n uk
  induction uk with
  | refl => exact Qr _
  | @step k _ ih =>
    exact Qc (QG (gcd_pos a b ha hb k) (gcd_succ_dvd a b k)) ih
lemma gcd_eventually_const (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ N₀ ≥ 2, ∀ n ≥ N₀,
      Nat.gcd (term a b n) (term a b (n + 1)) = Nat.gcd (term a b N₀) (term a b (N₀ + 1)) := by
  let S : Set ℕ := { d | ∃ n ≥ 2, d = Nat.gcd (term a b n) (term a b (n + 1)) }
  have d5 : S.Nonempty := ⟨Nat.gcd (term a b 2) (term a b 3), 2, Qr 2, rfl⟩
  let g := WellFounded.min Nat.lt_wfRel.wf S d5
  have b83 : g ∈ S := Zb Nat.lt_wfRel.wf S d5
  obtain ⟨N₀, hN₀, jk⟩ := b83
  refine ⟨N₀, hN₀, λ n hn ↦ ?_⟩
  have d1 := gcd_antitone a b ha hb hn
  have m8 : Nat.gcd (term a b n) (term a b (n + 1)) ∈ S := ⟨n, Qc hN₀ hn, rfl⟩
  have b56 : ¬ Nat.gcd (term a b n) (term a b (n + 1)) < g :=
    QS Nat.lt_wfRel.wf S m8
  rw [jk] at b56
  omega
lemma periodic_of_stable_gcd_gt_one (a b N₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hN₀ : 2 ≤ N₀)
    (bv : ∀ n ≥ N₀, Nat.gcd (term a b n) (term a b (n + 1)) = Nat.gcd (term a b N₀) (term a b (N₀ + 1)))
    (n0 : 1 < Nat.gcd (term a b N₀) (term a b (N₀ + 1))) :
    ∃ start period : ℕ, 0 < period ∧
      ∀ n ≥ start, term a b (n + period) = term a b n := by
  let g := Nat.gcd (term a b N₀) (term a b (N₀ + 1))
  let M : ℕ → ℕ := λ n ↦ max (term a b n) (term a b (n + 1))
  have mw : ∀ n ≥ N₀, M (n + 1) ≤ M n := by
    intro n hn
    have jk : Nat.gcd (term a b n) (term a b (n + 1)) = g := bv n hn
    have hga : g ∣ term a b n := jk ▸ QQ _ _
    have gb : g ∣ term a b (n + 1) := jk ▸ QK _ _
    have hgs : g ∣ sumAt a b n := ZP hga gb
    have h1 : g ≤ term a b n := QG (term_pos a b ha hb n) hga
    have h2 : g ≤ term a b (n + 1) := QG (term_pos a b ha hb (n + 1)) gb
    have g26 : 2 * g ≤ sumAt a b n := by unfold sumAt; omega
    have i7 : ¬ (sumAt a b n).Prime := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd g hgs with qc | g23
      · omega
      · omega
    have g35 : 2 * term a b (n + 2) ≤ sumAt a b n :=
      reduceSum_le_half (sumAt_ge_four a b ha hb (Qc hN₀ hn) |>.trans' (by omega)) i7
    have xz : n + 1 + 1 = n + 2 := rfl
    unfold M sumAt at *
    rw [xz]
    omega
  have ut : ∀ k, M (N₀ + k) ≤ M N₀ := by
    intro k
    induction k with
    | zero => exact Qr _
    | succ k ih => exact Qc (mw (N₀ + k) (by omega)) ih
  refine eventually_periodic_of_inf_bounded a b (M N₀) (λ N ↦ ?_)
  refine ⟨max N N₀, Ql _ _, ?_, ?_⟩
  · have h := ut (max N N₀ - N₀)
    have b2 : N₀ + (max N N₀ - N₀) = max N N₀ := by omega
    rw [b2] at h
    exact Qc (Ql _ _) h
  · have h := ut (max N N₀ - N₀)
    have b2 : N₀ + (max N N₀ - N₀) = max N N₀ := by omega
    rw [b2] at h
    exact Qc (Qk _ _) h
structure EscOrb (a b : ℕ) where
  ha : 0 < a
  hb : 0 < b
  N₀ : ℕ
  hN₀ : 2 ≤ N₀
  coprime : ∀ n ≥ N₀, Nat.Coprime (term a b n) (term a b (n + 1))
  unbounded : ∀ B, ∃ N ≥ N₀, ∀ n ≥ N, B < max (term a b n) (term a b (n + 1))
lemma escaping_of_not_periodic (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i7 : ¬ ∃ start period : ℕ, 0 < period ∧ ∀ n ≥ start, term a b (n + period) = term a b n) :
    Nonempty (EscOrb a b) := by
  obtain ⟨N₀, hN₀, bv⟩ := gcd_eventually_const a b ha hb
  have hg1 : Nat.gcd (term a b N₀) (term a b (N₀ + 1)) = 1 := by
    have f0 := gcd_pos a b ha hb N₀
    by_contra d5
    have n0 : 1 < Nat.gcd (term a b N₀) (term a b (N₀ + 1)) := by omega
    exact i7 (periodic_of_stable_gcd_gt_one a b N₀ ha hb hN₀ bv n0)
  refine ⟨⟨ha, hb, N₀, hN₀, λ n hn ↦ ?_, λ B ↦ ?_⟩⟩
  · exact (bv n hn).trans hg1
  · by_contra h
    push Not at h
    apply i7
    refine eventually_periodic_of_inf_bounded a b B (λ N ↦ ?_)
    obtain ⟨n, hn, b69⟩ := h (max N N₀) (Qk _ _)
    exact ⟨n, Qc (Ql _ _) hn, Qc (Ql _ _) b69, Qc (Qk _ _) b69⟩
lemma not_three_consec_prime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n)
    (zv : (sumAt a b n).Prime) (dm : (sumAt a b (n + 1)).Prime)
    (g2 : (sumAt a b (n + 2)).Prime) : False := by
  have g65 : 5 ≤ sumAt a b n := by
    have h4 := sumAt_ge_four a b ha hb (n := n) hn
    have ky : sumAt a b n ≠ 4 := λ h ↦ by rw [h] at zv; exact absurd zv (by decide)
    omega
  have ar : 5 ≤ sumAt a b (n + 1) := by
    have h4 := sumAt_ge_four a b ha hb (n := n + 1) (by omega)
    have ky : sumAt a b (n + 1) ≠ 4 := λ h ↦ by rw [h] at dm; exact absurd dm (by decide)
    omega
  have b81 : 5 ≤ sumAt a b (n + 2) := by
    have h4 := sumAt_ge_four a b ha hb (n := n + 2) (by omega)
    have ky : sumAt a b (n + 2) ≠ 4 := λ h ↦ by rw [h] at g2; exact absurd g2 (by decide)
    omega
  obtain ⟨k0, o9⟩ := Nat.Prime.odd_of_ne_two zv (by omega)
  obtain ⟨k1, f7⟩ := Nat.Prime.odd_of_ne_two dm (by omega)
  obtain ⟨k2, z7⟩ := Nat.Prime.odd_of_ne_two g2 (by omega)
  have q7 : term a b (n + 2) = sumAt a b n := by rw [term_add_two, reduceSum_prime_eq zv]
  have ht3 : term a b (n + 3) = sumAt a b (n + 1) := by rw [term_add_two, reduceSum_prime_eq dm]
  have o7 : sumAt a b (n + 2) = term a b (n + 2) + term a b (n + 3) := rfl
  rw [q7, ht3] at o7
  omega
section Part2_SUnit3
private abbrev natAnti (n : ℕ) : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal n
private lemma memNatAnti {n : ℕ} {x : ℕ × ℕ} : x ∈ natAnti n ↔ x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal
open Polynomial
def IsSUnit (S : Finset ℕ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ p, p.Prime → p ∣ m → p ∈ S
def genBinom (α : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => genBinom α k * (α - (k : ℚ)) / ((k + 1 : ℕ) : ℚ)
@[simp] lemma genBinom_zero (α : ℚ) : genBinom α 0 = 1 := rfl
lemma genBinom_succ (α : ℚ) (k : ℕ) :
    genBinom α (k + 1) = genBinom α k * (α - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) := rfl
lemma abs_genBinom_third_le_one (k : ℕ) : |genBinom (1 / 3 : ℚ) k| ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [genBinom_succ, abs_div, abs_mul]
    have f0 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    rw [Q4 f0, div_le_iff₀ f0]
    have i8 : |(1 / 3 : ℚ) - (k : ℚ)| ≤ ((k + 1 : ℕ) : ℚ) := by
      rw [Za]
      constructor <;> push_cast <;> linarith
    calc |genBinom (1 / 3 : ℚ) k| * |(1 / 3 : ℚ) - (k : ℚ)|
        ≤ 1 * ((k + 1 : ℕ) : ℚ) := Qh ih i8 (Qp _) Zr
lemma absGBAdd (n : ℕ) :
    ∀ k ≤ n, |genBinom ((n : ℚ) + 1 / 3) k| ≤ (Nat.choose (n + 1) k : ℚ) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [genBinom_succ, abs_div, abs_mul]
    have f0 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    rw [Q4 f0, div_le_iff₀ f0]
    have d1 : |(n : ℚ) + 1 / 3 - (k : ℚ)| ≤ ((n + 1 - k : ℕ) : ℚ) := by
      rw [Za]
      have g9 : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
        rw [QT (by omega)]
        push_cast
        ring
      rw [g9]
      have uu : (k : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hk
      constructor <;> linarith
    have ij : (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) =
        (Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      have e3 := Xf (n + 1) k
      exact_mod_cast e3.symm
    calc |genBinom ((n : ℚ) + 1 / 3) k| * |(n : ℚ) + 1 / 3 - (k : ℚ)|
        ≤ (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) :=
          Qh (ih (by omega)) d1 (Qp _) (by positivity)
      _ = (Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := ij
lemma absGBSub (n : ℕ) :
    ∀ k ≤ n, |genBinom ((n : ℚ) - 1 / 3) k| ≤ (Nat.choose (n + 1) k : ℚ) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [genBinom_succ, abs_div, abs_mul]
    have f0 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    rw [Q4 f0, div_le_iff₀ f0]
    have d1 : |(n : ℚ) - 1 / 3 - (k : ℚ)| ≤ ((n + 1 - k : ℕ) : ℚ) := by
      rw [Za]
      have g9 : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
        rw [QT (by omega)]
        push_cast
        ring
      rw [g9]
      have uu : (k : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hk
      constructor <;> linarith
    have ij : (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) =
        (Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      have e3 := Xf (n + 1) k
      exact_mod_cast e3.symm
    calc |genBinom ((n : ℚ) - 1 / 3) k| * |(n : ℚ) - 1 / 3 - (k : ℚ)|
        ≤ (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) :=
          Qh (ih (by omega)) d1 (Qp _) (by positivity)
      _ = (Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := ij
lemma int_modEq_prod_range {m : ℤ} {f g : ℕ → ℤ} {k : ℕ}
    (h : ∀ j ∈ Finset.range k, f j ≡ g j [ZMOD m]) :
    (∏ j ∈ Finset.range k, f j) ≡ (∏ j ∈ Finset.range k, g j) [ZMOD m] := by
  induction k with
  | zero => simp [Int.ModEq.rfl]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact (ih (λ j hj ↦ h j (Qj.2 (by have := Qj.1 hj; omega)))).mul
      (h k (Qj.2 (XI k)))
lemma genBinom_eq_prod_div_factorial (m : ℤ) (k : ℕ) :
    (3 : ℚ) ^ (2 * k) * genBinom ((m : ℚ) / 3) k =
      (((3 : ℤ) ^ k * ∏ j ∈ Finset.range k, (m - 3 * (j : ℤ)) : ℤ) : ℚ) / (k.factorial : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [genBinom_succ, Finset.prod_range_succ, Ze]
    have d6 : (3 : ℚ) ^ (2 * (k + 1)) = 9 * (3 : ℚ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Qi]
      ring
    have b39 : (3 : ℚ) ^ (2 * (k + 1)) * (genBinom ((m : ℚ) / 3) k * ((m : ℚ) / 3 - (k : ℚ)) / ((k + 1 : ℕ) : ℚ)) =
        ((3 : ℚ) ^ (2 * k) * genBinom ((m : ℚ) / 3) k) * (9 * ((m : ℚ) / 3 - (k : ℚ)) / ((k + 1 : ℕ) : ℚ)) := by
      rw [d6]; ring
    rw [b39, ih]
    push_cast
    have hf : (k.factorial : ℚ) ≠ 0 := by positivity
    have f7 : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring
lemma int_prod_descFactorial (m k : ℕ) (h : k ≤ m) :
    ∏ j ∈ Finset.range k, ((m : ℤ) - (j : ℤ)) = ((Nat.descFactorial m k : ℕ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.descFactorial_succ, ih (by omega)]
    push_cast
    rw [QT (by omega)]
    ring
lemma factorial_dvd_int_descProd (a : ℤ) (k : ℕ) :
    (k.factorial : ℤ) ∣ ∏ j ∈ Finset.range k, (a - (j : ℤ)) := by
  let M : ℕ := k.factorial
  have hM : 0 < M := Nat.factorial_pos k
  let s : ℕ := a.natAbs + k
  let b : ℕ := (a + (s : ℤ) * (M : ℤ)).toNat
  have p9    : (b : ℤ) = a + (s : ℤ) * (M : ℤ) := by
    have a55 : 0 ≤ a + (s : ℤ) * (M : ℤ) := by
      have h1 : (a.natAbs : ℤ) ≤ (s : ℤ) * (M : ℤ) := by
        have ts : a.natAbs ≤ s := by omega
        have : a.natAbs ≤ s * M := Qc ts (Xi s hM)
        exact_mod_cast this
      have h2 : - (a.natAbs : ℤ) ≤ a := by rw [← Int.abs_eq_natAbs]; exact neg_abs_le a
      linarith
    exact Int.toNat_of_nonneg a55
  have mx     : (M : ℤ) ∣ (∏ j ∈ Finset.range k, (b - (j : ℤ))) - (∏ j ∈ Finset.range k, (a - (j : ℤ))) := by
    have c68 : ∀ j ∈ Finset.range k, (b : ℤ) - (j : ℤ) ≡ a - (j : ℤ) [ZMOD (M : ℤ)] := by
      intro j _
      rw [Int.modEq_iff_dvd]
      refine ⟨-s, ?_⟩
      rw [p9]
      ring
    have k8 := int_modEq_prod_range c68
    rw [Int.modEq_iff_dvd] at k8
    have k4 : (∏ j ∈ Finset.range k, ((b : ℤ) - (j : ℤ))) - (∏ j ∈ Finset.range k, (a - (j : ℤ))) =
        -((∏ j ∈ Finset.range k, (a - (j : ℤ))) - (∏ j ∈ Finset.range k, ((b : ℤ) - (j : ℤ)))) := by ring
    rw [k4]
    exact dvd_neg.2 k8
  have d33   : k ≤ b := by
    have h1 : (k : ℤ) ≤ (b : ℤ) := by
      rw [p9]
      have h2 : - |a| ≤ a := neg_abs_le a
      have h3 : ((a.natAbs + k : ℕ) : ℤ) ≤ (s : ℤ) * (M : ℤ) := by
        have : s ≤ s * M := Xi s hM
        exact_mod_cast this
      push_cast at h3
      linarith
    exact_mod_cast h1
  have b92 : (M : ℤ) ∣ ∏ j ∈ Finset.range k, ((b : ℤ) - (j : ℤ)) := by
    rw [int_prod_descFactorial b k d33]
    have ex : k.factorial ∣ Nat.descFactorial b k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Xe _ _
    exact_mod_cast ex
  have := Zm b92 mx
  simpa using this
lemma padicValNat_three_factorial_le (k : ℕ) : padicValNat 3 k.factorial ≤ k := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have i8    : ∀ m : ℕ, padicValNat 3 m.factorial = m / 3 + padicValNat 3 (m / 3).factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Ze, padicValNat.mul (by positivity) (ZA m), ihm]
      by_cases h3 : 3 ∣ m + 1
      · obtain ⟨q, hq⟩ := h3
        have g27 : 0 < q := by omega
        have d19 : (m + 1) / 3 = q := by omega
        have rp : m / 3 = q - 1 := by omega
        rw [d19, rp, hq]
        have d14 : q.factorial = q * (q - 1).factorial := by
          cases q with
          | zero => omega
          | succ r => simp [Ze]
        rw [d14, padicValNat.mul (by omega) (ZA _),
            padicValNat.mul (by decide) (by omega)]
        have v5 : padicValNat 3 3 = 1 := padicValNat.self (by decide)
        omega
      · have w0 : (m + 1) / 3 = m / 3 := by omega
        have th : padicValNat 3 (m + 1) = 0 := padicValNat.eq_zero_of_not_dvd h3
        rw [w0, th, zero_add]
  have h : ∀ n : ℕ, 2 * padicValNat 3 n.factorial ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · rw [i8 n]
        have d0 : n / 3 < n := Nat.div_lt_self (by omega) (by decide)
        have b6 := ih (n / 3) d0
        omega
  have := h k
  omega
lemma three_pow_mul_genBinom_int (m : ℤ) (k : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (3 : ℚ) ^ (2 * k) * genBinom ((m : ℚ) / 3) k := by
  rw [genBinom_eq_prod_div_factorial]
  suffices hd : (k.factorial : ℤ) ∣ (3 : ℤ) ^ k * ∏ j ∈ Finset.range k, (m - 3 * (j : ℤ)) by
    obtain ⟨z, hz⟩ := hd
    refine ⟨z, ?_⟩
    have hf : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [eq_div_iff hf, Zd]
    exact_mod_cast hz.symm
  set N : ℤ := (3 : ℤ) ^ k * ∏ j ∈ Finset.range k, (m - 3 * (j : ℤ))
  by_cases hN : N = 0
  · rw [hN]; exact dvd_zero _
  rw [← Int.natAbs_dvd_natAbs]
  rw [Int.natAbs_natCast]
  rw [← ZW (ZA k) (Int.natAbs_ne_zero.2 hN)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Xu _ hp, Xu _ hp]
    set e := padicValNat p k.factorial
    suffices hpe : (p : ℤ) ^ e ∣ N by
      have a49 : p ^ e ∣ N.natAbs := by
        have := Int.natAbs_dvd_natAbs.2 hpe
        simpa [Int.natAbs_pow] using this
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.2 hN)).1 a49
    by_cases v5 : p = 3
    · subst v5
      have rm : e ≤ k := padicValNat_three_factorial_le k
      exact Qq (ZB (3 : ℤ) rm) _
    · have f3 : Nat.Coprime 3 (p ^ e) :=
        (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2
          (λ h ↦ v5 ((Zk hp (by decide)).1 h)) |>.pow_right e
      have e51 : ∃ u : ℤ, (p : ℤ) ^ e ∣ 3 * u - 1 := by
        refine ⟨Nat.gcdA 3 (p ^ e), ?_⟩
        have h := Nat.gcd_eq_gcd_ab 3 (p ^ e)
        rw [f3.gcd_eq_one] at h
        refine ⟨- Nat.gcdB 3 (p ^ e), ?_⟩
        push_cast at h ⊢
        linarith
      obtain ⟨u, hu⟩ := e51
      let a : ℤ := u * m
      have mx : ∀ j ∈ Finset.range k,
          m - 3 * (j : ℤ) ≡ 3 * (a - (j : ℤ)) [ZMOD (p : ℤ) ^ e] := by
        intro j _
        rw [Int.modEq_iff_dvd]
        obtain ⟨t, ht⟩ := hu
        refine ⟨t * m, ?_⟩
        have : 3 * a - m = m * (3 * u - 1) := by dsimp [a]; ring
        calc 3 * (a - (j : ℤ)) - (m - 3 * (j : ℤ)) = 3 * a - m := by ring
          _ = m * (3 * u - 1) := this
          _ = m * ((p : ℤ) ^ e * t) := by rw [ht]
          _ = (p : ℤ) ^ e * (t * m) := by ring
      have k8 := int_modEq_prod_range mx
      rw [Xj, Finset.prod_const, ZS] at k8
      have a51 : p ^ e ∣ k.factorial := pow_padicValNat_dvd
      have og : (p : ℤ) ^ e ∣ (k.factorial : ℤ) := by exact_mod_cast a51
      have wx : (p : ℤ) ^ e ∣ ∏ j ∈ Finset.range k, (a - (j : ℤ)) :=
        Qv og (factorial_dvd_int_descProd a k)
      have a48 : (p : ℤ) ^ e ∣ (3 : ℤ) ^ k * ∏ j ∈ Finset.range k, (a - (j : ℤ)) :=
        Qf wx _
      rw [Int.modEq_iff_dvd] at k8
      have a50 : (p : ℤ) ^ e ∣ ∏ j ∈ Finset.range k, (m - 3 * (j : ℤ)) := by
        have := Zm a48 k8
        simpa using this
      exact Qf a50 _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
noncomputable def polyS (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (N + 1), C (genBinom (1 / 3 : ℚ) k * (-1 : ℚ) ^ k) * X ^ k
noncomputable def polyP (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    C (genBinom ((n : ℚ) + 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k) * X ^ k
noncomputable def polyQ (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    C (genBinom ((n : ℚ) - 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k) * X ^ k
lemma coeff_polyS (N k : ℕ) :
    (polyS N).coeff k = if k ≤ N then genBinom (1 / 3 : ℚ) k * (-1 : ℚ) ^ k else 0 := by
  unfold polyS
  rw [Zu]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [QD k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exfalso; exact h (Qj.2 (by omega))
  · apply QV
    intro b hb
    have : k ≠ b := by rw [Qj] at hb; omega
    simp [this]
lemma coeff_polyP (n k : ℕ) :
    (polyP n).coeff k =
      if k ≤ n then genBinom ((n : ℚ) + 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k else 0 := by
  unfold polyP
  rw [Zu]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [QD k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exfalso; exact h (Qj.2 (by omega))
  · apply QV
    intro b hb
    have : k ≠ b := by rw [Qj] at hb; omega
    simp [this]
lemma coeff_polyQ (n k : ℕ) :
    (polyQ n).coeff k =
      if k ≤ n then genBinom ((n : ℚ) - 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k else 0 := by
  unfold polyQ
  rw [Zu]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [QD k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exfalso; exact h (Qj.2 (by omega))
  · apply QV
    intro b hb
    have : k ≠ b := by rw [Qj] at hb; omega
    simp [this]
lemma natDegree_polyS_le (N : ℕ) : (polyS N).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_polyS, QN (by omega)]
lemma natDegree_polyP_le (n : ℕ) : (polyP n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_polyP, QN (by omega)]
lemma natDegree_polyQ_le (n : ℕ) : (polyQ n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_polyQ, QN (by omega)]
lemma coeff_X_mul_eq (p : Polynomial ℚ) (k : ℕ) :
    (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simp
lemma coeff_one_sub_X_mul (p : Polynomial ℚ) (k : ℕ) :
    ((1 - X) * p).coeff k = p.coeff k - (if k = 0 then 0 else p.coeff (k - 1)) := by
  rw [sub_mul, one_mul, coeff_sub, coeff_X_mul_eq]
lemma coeff_mul_eq_zero_of_lt {p q : Polynomial ℚ} {N : ℕ}
    (hq : ∀ k < N, q.coeff k = 0) : ∀ k < N, (p * q).coeff k = 0 := by
  intro k hk
  rw [coeff_mul]
  apply QV
  intro x hx
  rw [memNatAnti] at hx
  rw [hq x.2 (by omega), mul_zero]
lemma polyS_ode (N : ℕ) :
    ∀ k < N, (C (3 : ℚ) * (1 - X) * (polyS N).derivative + polyS N).coeff k = 0 := by
  intro k hk
  rw [coeff_add, mul_assoc, coeff_C_mul, coeff_one_sub_X_mul, Qw]
  have h1 : (polyS N).coeff (k + 1) = genBinom (1 / 3 : ℚ) (k + 1) * (-1 : ℚ) ^ (k + 1) := by
    rw [coeff_polyS, Qz (by omega)]
  have h0 : (polyS N).coeff k = genBinom (1 / 3 : ℚ) k * (-1 : ℚ) ^ k := by
    rw [coeff_polyS, Qz (by omega)]
  have a76 : (if k = 0 then 0 else (polyS N).derivative.coeff (k - 1)) =
      (k : ℚ) * (polyS N).coeff k := by
    cases k with
    | zero => simp
    | succ m =>
      simp only [QP, ↓reduceIte, Nat.add_sub_cancel, Qw]
      push_cast
      ring
  rw [a76, h1, h0, genBinom_succ, pow_succ]
  have f7 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
lemma sCubSub0 (N : ℕ) :
    ∀ k ≤ N, ((polyS N) ^ 3 - (1 - X)).coeff k = 0 := by
  set S := polyS N
  set T := S ^ 3 - (1 - X)
  have c21 : (1 - X) * T.derivative + T = S ^ 2 * (C (3 : ℚ) * (1 - X) * S.derivative + S) := by
    have hT' : T.derivative = C (3 : ℚ) * S ^ 2 * S.derivative + 1 := by
      dsimp [T]
      simp [derivative_sub, derivative_pow]
    rw [hT']
    dsimp [T]
    ring
  intro k hk
  induction k with
  | zero =>
    dsimp [T, S]
    simp [coeff_polyS, pow_succ]
  | succ k ih =>
    have jf : ((1 - X) * T.derivative + T).coeff k = 0 := by
      rw [c21]
      exact coeff_mul_eq_zero_of_lt (polyS_ode N) k (by omega)
    rw [coeff_add, coeff_one_sub_X_mul, Qw] at jf
    have p5 : (if k = 0 then 0 else T.derivative.coeff (k - 1)) = (k : ℚ) * T.coeff k := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [QP, ↓reduceIte, Nat.add_sub_cancel, Qw]
        push_cast
        ring
    rw [p5, ih (by omega)] at jf
    have f7 : ((k : ℚ) + 1) ≠ 0 := by positivity
    nlinarith
noncomputable def L_op (n : ℕ) (y : Polynomial ℚ) : Polynomial ℚ :=
  X * (1 - X) * y.derivative.derivative +
    (C (-2 * (n : ℚ)) + C (2 * (n : ℚ) - 2 / 3) * X) * y.derivative -
    C ((n : ℚ) * ((n : ℚ) + 1 / 3)) * y
noncomputable def L_op_Q (n : ℕ) (q : Polynomial ℚ) : Polynomial ℚ :=
  X * (1 - X) * q.derivative.derivative +
    (C (-2 * (n : ℚ)) + C (2 * (n : ℚ) - 4 / 3) * X) * q.derivative -
    C ((n : ℚ) * ((n : ℚ) - 1 / 3)) * q
lemma coeff_L_op (n : ℕ) (y : Polynomial ℚ) (k : ℕ) :
    (L_op n y).coeff k =
      ((k : ℚ) + 1) * ((k : ℚ) - 2 * (n : ℚ)) * y.coeff (k + 1) -
      ((k : ℚ) - (n : ℚ)) * ((k : ℚ) - (n : ℚ) - 1 / 3) * y.coeff k := by
  unfold L_op
  have h1 : (X * (1 - X) * y.derivative.derivative).coeff k =
      ((k : ℚ) + 1) * (k : ℚ) * y.coeff (k + 1) - (k : ℚ) * ((k : ℚ) - 1) * y.coeff k := by
    have n9 : X * (1 - X) * y.derivative.derivative =
        X * y.derivative.derivative - X * (X * y.derivative.derivative) := by ring
    rw [n9, coeff_sub]
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero =>
        simp [Qw]
        ring
      | succ r =>
        simp [Qw]
        push_cast
        ring
  have h2 : ((C (-2 * (n : ℚ)) + C (2 * (n : ℚ) - 2 / 3) * X) * y.derivative).coeff k =
      (-2 * (n : ℚ)) * ((k : ℚ) + 1) * y.coeff (k + 1) + (2 * (n : ℚ) - 2 / 3) * (k : ℚ) * y.coeff k := by
    rw [add_mul, coeff_add, coeff_C_mul, mul_assoc (C (2 * (n : ℚ) - 2 / 3)), coeff_C_mul, coeff_X_mul_eq, Qw]
    cases k with
    | zero => simp
    | succ m =>
      simp only [QP, ↓reduceIte, Nat.add_sub_cancel, Qw]
      push_cast
      ring
  rw [coeff_sub, coeff_add, h1, h2, coeff_C_mul]
  ring
lemma coeff_L_op_Q (n : ℕ) (q : Polynomial ℚ) (k : ℕ) :
    (L_op_Q n q).coeff k =
      ((k : ℚ) + 1) * ((k : ℚ) - 2 * (n : ℚ)) * q.coeff (k + 1) -
      ((k : ℚ) - (n : ℚ)) * ((k : ℚ) - (n : ℚ) + 1 / 3) * q.coeff k := by
  unfold L_op_Q
  have h1 : (X * (1 - X) * q.derivative.derivative).coeff k =
      ((k : ℚ) + 1) * (k : ℚ) * q.coeff (k + 1) - (k : ℚ) * ((k : ℚ) - 1) * q.coeff k := by
    have n9 : X * (1 - X) * q.derivative.derivative =
        X * q.derivative.derivative - X * (X * q.derivative.derivative) := by ring
    rw [n9, coeff_sub]
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp [Qw]; ring
      | succ r => simp [Qw]; push_cast; ring
  have h2 : ((C (-2 * (n : ℚ)) + C (2 * (n : ℚ) - 4 / 3) * X) * q.derivative).coeff k =
      (-2 * (n : ℚ)) * ((k : ℚ) + 1) * q.coeff (k + 1) + (2 * (n : ℚ) - 4 / 3) * (k : ℚ) * q.coeff k := by
    rw [add_mul, coeff_add, coeff_C_mul, mul_assoc (C (2 * (n : ℚ) - 4 / 3)), coeff_C_mul, coeff_X_mul_eq, Qw]
    cases k with
    | zero => simp
    | succ m =>
      simp only [QP, ↓reduceIte, Nat.add_sub_cancel, Qw]
      push_cast
      ring
  rw [coeff_sub, coeff_add, h1, h2, coeff_C_mul]
  ring
lemma choose_shift_identity (n k : ℕ) (hk : k < n) :
    ((2 * n - k : ℕ) : ℚ) * (Nat.choose (2 * n - (k + 1)) n : ℚ) =
      ((n - k : ℕ) : ℚ) * (Nat.choose (2 * n - k) n : ℚ) := by
  have h1 : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
  have h2 : (2 * n - k) * Nat.choose (2 * n - (k + 1)) n = (2 * n - k - n) * Nat.choose (2 * n - k) n := by
    have vj     : (2 * n - (k + 1) + 1) * Nat.choose (2 * n - (k + 1)) n =
        (2 * n - (k + 1) + 1 - n) * Nat.choose (2 * n - (k + 1) + 1) n := by
      set m := 2 * n - (k + 1)
      have uk : n ≤ m := by omega
      have fp : m + 1 - n = (m - n) + 1 := by omega
      have hf1 := ZE uk
      have hf2 := ZE (by omega : n ≤ m + 1)
      have a71 : (m + 1).factorial = (m + 1) * m.factorial := Ze m
      have vb : (m + 1 - n).factorial = (m + 1 - n) * (m - n).factorial := by
        rw [fp, Ze]
      have f0 : 0 < n.factorial * (m - n).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right f0
      calc (m + 1) * m.choose n * (n.factorial * (m - n).factorial)
          = (m + 1) * (m.choose n * n.factorial * (m - n).factorial) := by ring
        _ = (m + 1) * m.factorial := by rw [hf1]
        _ = (m + 1).factorial := a71.symm
        _ = (m + 1).choose n * n.factorial * (m + 1 - n).factorial := hf2.symm
        _ = (m + 1).choose n * n.factorial * ((m + 1 - n) * (m - n).factorial) := by rw [vb]
        _ = (m + 1 - n) * (m + 1).choose n * (n.factorial * (m - n).factorial) := by ring
    rw [← h1] at vj
    exact vj
  have e4 : 2 * n - k - n = n - k := by omega
  rw [e4] at h2
  exact_mod_cast h2
lemma L_op_polyP_eq_zero (n : ℕ) : L_op n (polyP n) = 0 := by
  ext k
  rw [coeff_L_op, coeff_zero]
  by_cases hk : k < n
  · rw [coeff_polyP, Qz (by omega), coeff_polyP, Qz (by omega), genBinom_succ, pow_succ]
    have vh := choose_shift_identity n k hk
    have fp : ((2 * n - k : ℕ) : ℚ) = 2 * (n : ℚ) - (k : ℚ) := by
      rw [QT (by omega)]; push_cast; ring
    have ql : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
      rw [QT (by omega)]
    rw [fp, ql] at vh
    have f7 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have e41 : ((k : ℚ) + 1) ≠ 0 := by positivity
    calc ((k : ℚ) + 1) * ((k : ℚ) - 2 * (n : ℚ)) *
          (genBinom ((n : ℚ) + 1 / 3) k * ((n : ℚ) + 1 / 3 - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) *
            (Nat.choose (2 * n - (k + 1)) n : ℚ) * ((-1 : ℚ) ^ k * -1)) -
          ((k : ℚ) - (n : ℚ)) * ((k : ℚ) - (n : ℚ) - 1 / 3) *
          (genBinom ((n : ℚ) + 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k)
        = genBinom ((n : ℚ) + 1 / 3) k * (-1 : ℚ) ^ k * ((n : ℚ) + 1 / 3 - (k : ℚ)) *
          ((2 * (n : ℚ) - (k : ℚ)) * (Nat.choose (2 * n - (k + 1)) n : ℚ) -
            ((n : ℚ) - (k : ℚ)) * (Nat.choose (2 * n - k) n : ℚ)) := by
            push_cast; field_simp; ring
      _ = 0 := by rw [vh, sub_self, mul_zero]
  · by_cases uu : k = n
    · subst uu
      rw [coeff_polyP, QN (by omega), coeff_polyP, Qz (Qr _)]
      ring
    · rw [coeff_polyP, QN (by omega), coeff_polyP, QN (by omega)]
      ring
lemma L_op_Q_polyQ_eq_zero (n : ℕ) : L_op_Q n (polyQ n) = 0 := by
  ext k
  rw [coeff_L_op_Q, coeff_zero]
  by_cases hk : k < n
  · rw [coeff_polyQ, Qz (by omega), coeff_polyQ, Qz (by omega), genBinom_succ, pow_succ]
    have vh := choose_shift_identity n k hk
    have fp : ((2 * n - k : ℕ) : ℚ) = 2 * (n : ℚ) - (k : ℚ) := by
      rw [QT (by omega)]; push_cast; ring
    have ql : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
      rw [QT (by omega)]
    rw [fp, ql] at vh
    have f7 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have e41 : ((k : ℚ) + 1) ≠ 0 := by positivity
    calc ((k : ℚ) + 1) * ((k : ℚ) - 2 * (n : ℚ)) *
          (genBinom ((n : ℚ) - 1 / 3) k * ((n : ℚ) - 1 / 3 - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) *
            (Nat.choose (2 * n - (k + 1)) n : ℚ) * ((-1 : ℚ) ^ k * -1)) -
          ((k : ℚ) - (n : ℚ)) * ((k : ℚ) - (n : ℚ) + 1 / 3) *
          (genBinom ((n : ℚ) - 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k)
        = genBinom ((n : ℚ) - 1 / 3) k * (-1 : ℚ) ^ k * ((n : ℚ) - 1 / 3 - (k : ℚ)) *
          ((2 * (n : ℚ) - (k : ℚ)) * (Nat.choose (2 * n - (k + 1)) n : ℚ) -
            ((n : ℚ) - (k : ℚ)) * (Nat.choose (2 * n - k) n : ℚ)) := by
            push_cast; field_simp; ring
      _ = 0 := by rw [vh, sub_self, mul_zero]
  · by_cases uu : k = n
    · subst uu
      rw [coeff_polyQ, QN (by omega), coeff_polyQ, Qz (Qr _)]
      ring
    · rw [coeff_polyQ, QN (by omega), coeff_polyQ, QN (by omega)]
      ring
lemma three_mul_L_op_mul (n : ℕ) (S Q : Polynomial ℚ) :
    let E1 := C (3 : ℚ) * (1 - X) * S.derivative + S
    C (3 : ℚ) * L_op n (S * Q) =
      C (3 : ℚ) * S * L_op_Q n Q + X * Q * E1.derivative +
        C (2 : ℚ) * (X * Q.derivative - C (n : ℚ) * Q) * E1 := by
  intro E1
  have e70 : E1.derivative = C (3 : ℚ) * (1 - X) * S.derivative.derivative - C (2 : ℚ) * S.derivative := by
    dsimp [E1]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub, derivative_one, derivative_X, zero_sub]
    simp only [map_ofNat]
    ring
  have c22 : (S * Q).derivative = S.derivative * Q + S * Q.derivative := derivative_mul
  have d41 : (S * Q).derivative.derivative =
      S.derivative.derivative * Q + C (2 : ℚ) * S.derivative * Q.derivative + S * Q.derivative.derivative := by
    rw [c22, derivative_add, derivative_mul, derivative_mul]
    simp only [map_ofNat]
    ring
  unfold L_op L_op_Q
  rw [d41, c22, e70]
  dsimp [E1]
  have e76 : C (3 : ℚ) * C (2 * (n : ℚ) - 2 / 3) = C (6 * (n : ℚ) - 2) := by
    rw [← map_mul]; congr 1; ring
  have e75 : C (3 : ℚ) * C (2 * (n : ℚ) - 4 / 3) = C (6 * (n : ℚ) - 4) := by
    rw [← map_mul]; congr 1; ring
  have e74 : C (3 : ℚ) * C ((n : ℚ) * ((n : ℚ) + 1 / 3)) = C (3 * (n : ℚ) ^ 2 + (n : ℚ)) := by
    rw [← map_mul]; congr 1; ring
  have e73 : C (3 : ℚ) * C ((n : ℚ) * ((n : ℚ) - 1 / 3)) = C (3 * (n : ℚ) ^ 2 - (n : ℚ)) := by
    rw [← map_mul]; congr 1; ring
  have h1 : C (2 * (n : ℚ) - 2 / 3) = C (2 * (n : ℚ)) - C (2 / 3 : ℚ) := map_sub _ _ _
  have h2 : C (2 * (n : ℚ) - 4 / 3) = C (2 * (n : ℚ)) - C (4 / 3 : ℚ) := map_sub _ _ _
  have h3 : C (-2 * (n : ℚ)) = -(2 : Polynomial ℚ) * C (n : ℚ) := by simp [map_neg, map_mul, map_ofNat]
  have h4 : C (2 * (n : ℚ)) = (2 : Polynomial ℚ) * C (n : ℚ) := by simp [map_mul, map_ofNat]
  have h5 : C (3 : ℚ) * C (2 / 3 : ℚ) = 2 := by
    rw [← map_mul, show (3 : ℚ) * (2 / 3) = 2 by norm_num, map_ofNat]
  have h6 : C (3 : ℚ) * C (4 / 3 : ℚ) = 4 := by
    rw [← map_mul, show (3 : ℚ) * (4 / 3) = 4 by norm_num, map_ofNat]
  have h7 : C (3 : ℚ) * C ((n : ℚ) * ((n : ℚ) + 1 / 3)) = 3 * C (n : ℚ) ^ 2 + C (n : ℚ) := by
    rw [e74]; simp [map_add, map_mul, map_pow, map_ofNat]
  have h8 : C (3 : ℚ) * C ((n : ℚ) * ((n : ℚ) - 1 / 3)) = 3 * C (n : ℚ) ^ 2 - C (n : ℚ) := by
    rw [e73]; simp [map_sub, map_mul, map_pow, map_ofNat]
  have h9 : C (3 : ℚ) = 3 := map_ofNat C 3
  have q8 : C (2 : ℚ) = 2 := map_ofNat C 2
  have wi : C (3 : ℚ) * (C (2 * (n : ℚ) - 2 / 3) * X) = (6 * C (n : ℚ) - 2) * X := by
    rw [← mul_assoc, e76]; simp [map_sub, map_mul, map_ofNat]
  have j9 : C (3 : ℚ) * (C (2 * (n : ℚ) - 4 / 3) * X) = (6 * C (n : ℚ) - 4) * X := by
    rw [← mul_assoc, e75]; simp [map_sub, map_mul, map_ofNat]
  calc C (3 : ℚ) *
        (X * (1 - X) * (S.derivative.derivative * Q + C 2 * S.derivative * Q.derivative + S * Q.derivative.derivative) +
          (C (-2 * ↑n) + C (2 * ↑n - 2 / 3) * X) * (S.derivative * Q + S * Q.derivative) -
          C (↑n * (↑n + 1 / 3)) * (S * Q))
      = C 3 * (X * (1 - X) * (S.derivative.derivative * Q + C 2 * S.derivative * Q.derivative + S * Q.derivative.derivative)) +
        (C 3 * C (-2 * ↑n) + C 3 * (C (2 * ↑n - 2 / 3) * X)) * (S.derivative * Q + S * Q.derivative) -
        (C 3 * C (↑n * (↑n + 1 / 3))) * (S * Q) := by ring
    _ = 3 * (X * (1 - X) * (S.derivative.derivative * Q + 2 * S.derivative * Q.derivative + S * Q.derivative.derivative)) +
        (3 * (-(2 : Polynomial ℚ) * C (n : ℚ)) + (6 * C (n : ℚ) - 2) * X) * (S.derivative * Q + S * Q.derivative) -
        (3 * C (n : ℚ) ^ 2 + C (n : ℚ)) * (S * Q) := by rw [wi, h7, h3, h9, q8]
    _ = 3 * S * (X * (1 - X) * Q.derivative.derivative) +
        S * (3 * (-(2 : Polynomial ℚ) * C (n : ℚ)) + (6 * C (n : ℚ) - 4) * X) * Q.derivative -
        S * (3 * C (n : ℚ) ^ 2 - C (n : ℚ)) * Q +
        X * Q * (3 * (1 - X) * S.derivative.derivative - 2 * S.derivative) +
        2 * (X * Q.derivative - C (n : ℚ) * Q) * (3 * (1 - X) * S.derivative + S) := by ring
    _ = C 3 * S *
        (X * (1 - X) * Q.derivative.derivative + (C (-2 * ↑n) + C (2 * ↑n - 4 / 3) * X) * Q.derivative -
          C (↑n * (↑n - 1 / 3)) * Q) +
        X * Q * (C 3 * (1 - X) * S.derivative.derivative - C 2 * S.derivative) +
        C 2 * (X * Q.derivative - C ↑n * Q) * (C 3 * (1 - X) * S.derivative + S) := by
          rw [← j9, ← h8, ← h3, ← h9, ← q8]; ring
lemma pSubSQ0 (n : ℕ) :
    ∀ k ≤ 2 * n, (polyP n - polyS (2 * n) * polyQ n).coeff k = 0 := by
  set R := polyP n - polyS (2 * n) * polyQ n
  have hLR : ∀ k < 2 * n, (L_op n R).coeff k = 0 := by
    intro k hk
    have e37 : L_op n R = L_op n (polyP n) - L_op n (polyS (2 * n) * polyQ n) := by
      unfold L_op
      dsimp [R]
      simp only [derivative_sub]
      ring
    rw [e37, L_op_polyP_eq_zero, zero_sub, coeff_neg]
    suffices h0 : (C (3 : ℚ) * L_op n (polyS (2 * n) * polyQ n)).coeff k = 0 by
      rw [coeff_C_mul] at h0
      linarith
    rw [three_mul_L_op_mul, L_op_Q_polyQ_eq_zero, mul_zero, zero_add]
    set E1 := C (3 : ℚ) * (1 - X) * (polyS (2 * n)).derivative + polyS (2 * n)
    have hE1 : ∀ j < 2 * n, E1.coeff j = 0 := polyS_ode (2 * n)
    have d39 : ∀ j < 2 * n, (X * E1.derivative).coeff j = 0 := by
      intro j hj
      rw [coeff_X_mul_eq]
      cases j with
      | zero => simp
      | succ m =>
        simp only [QP, ↓reduceIte, Nat.add_sub_cancel, Qw]
        rw [hE1 (m + 1) (by omega), zero_mul]
    rw [coeff_add]
    have w6 : (X * polyQ n * E1.derivative).coeff k = 0 := by
      have : X * polyQ n * E1.derivative = polyQ n * (X * E1.derivative) := by ring
      rw [this]
      exact coeff_mul_eq_zero_of_lt d39 k hk
    have q7 : (C (2 : ℚ) * (X * (polyQ n).derivative - C (n : ℚ) * polyQ n) * E1).coeff k = 0 :=
      coeff_mul_eq_zero_of_lt hE1 k hk
    rw [w6, q7, add_zero]
  intro k hk
  induction k with
  | zero =>
    dsimp [R]
    rw [coeff_sub, mul_coeff_zero, coeff_polyP, coeff_polyS, coeff_polyQ]
    simp
  | succ k ih =>
    have h0 := hLR k (by omega)
    rw [coeff_L_op, ih (by omega), mul_zero, sub_zero] at h0
    have re : ((k : ℚ) + 1) ≠ 0 := by positivity
    have b62 : ((k : ℚ) - 2 * (n : ℚ)) ≠ 0 := by
      have : (k : ℚ) < 2 * (n : ℚ) := by exact_mod_cast (show k < 2 * n by omega)
      linarith
    rcases Xv.1 h0 with j9 | hR
    · rcases Xv.1 j9 with h1 | h2
      · exact absurd h1 re
      · exact absurd h2 b62
    · exact hR
lemma genBinom_succ_succ (α : ℚ) (n : ℕ) :
    genBinom (α + 1) (n + 1) = (α + 1) / ((n + 1 : ℕ) : ℚ) * genBinom α n := by
  induction n with
  | zero =>
    simp [genBinom]
  | succ k ih =>
    rw [genBinom_succ, ih, genBinom_succ]
    have f7 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have z7 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
lemma genBinom_nat_add_third_pos (n : ℕ) : 0 < genBinom ((n : ℚ) + 1 / 3) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℚ) + 1 / 3 = ((n : ℚ) + 1 / 3) + 1 := by push_cast; ring
    rw [h1, genBinom_succ_succ]
    positivity
lemma genBinom_nat_sub_third_pos (n : ℕ) : 0 < genBinom ((n : ℚ) - 1 / 3) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℚ) - 1 / 3 = ((n : ℚ) - 1 / 3) + 1 := by push_cast; ring
    rw [h1, genBinom_succ_succ]
    have f0 : (0 : ℚ) < (n : ℚ) - 1 / 3 + 1 := by linarith [Qe (α := ℚ) n]
    positivity
lemma polyS_sub_coeff_eq_zero (n : ℕ) :
    ∀ k ≤ 2 * n, (polyS (2 * (n + 1)) - polyS (2 * n)).coeff k = 0 := by
  intro k hk
  rw [coeff_sub, coeff_polyS, coeff_polyS, Qz (by omega), Qz hk, sub_self]
lemma wronskian_eq_monomial (n : ℕ) :
    ∃ c : ℚ, 0 < c ∧
      polyP n * polyQ (n + 1) - polyP (n + 1) * polyQ n = C c * X ^ (2 * n + 1) := by
  set W := polyP n * polyQ (n + 1) - polyP (n + 1) * polyQ n
  have ez : W.natDegree ≤ 2 * n + 1 := by
    refine Qc (natDegree_sub_le _ _) (Zx ?_ ?_)
    · refine Qc (natDegree_mul_le) ?_
      have := natDegree_polyP_le n
      have := natDegree_polyQ_le (n + 1)
      omega
    · refine Qc (natDegree_mul_le) ?_
      have := natDegree_polyP_le (n + 1)
      have := natDegree_polyQ_le n
      omega
  have e36  : ∀ k < 2 * n + 1, W.coeff k = 0 := by
    intro k hk
    have r3 : W =
        (polyP n - polyS (2 * n) * polyQ n) * polyQ (n + 1) -
        (polyP (n + 1) - polyS (2 * (n + 1)) * polyQ (n + 1)) * polyQ n -
        (polyS (2 * (n + 1)) - polyS (2 * n)) * (polyQ n * polyQ (n + 1)) := by
      dsimp [W]; ring
    rw [r3, coeff_sub, coeff_sub]
    have w6 : ((polyP n - polyS (2 * n) * polyQ n) * polyQ (n + 1)).coeff k = 0 := by
      rw [Zd]
      exact coeff_mul_eq_zero_of_lt (λ j hj ↦ pSubSQ0 n j (by omega)) k hk
    have q7 : ((polyP (n + 1) - polyS (2 * (n + 1)) * polyQ (n + 1)) * polyQ n).coeff k = 0 := by
      rw [Zd]
      exact coeff_mul_eq_zero_of_lt (λ j hj ↦ pSubSQ0 (n + 1) j (by omega)) k hk
    have ht3 : ((polyS (2 * (n + 1)) - polyS (2 * n)) * (polyQ n * polyQ (n + 1))).coeff k = 0 := by
      rw [Zd]
      exact coeff_mul_eq_zero_of_lt (λ j hj ↦ polyS_sub_coeff_eq_zero n j (by omega)) k hk
    rw [w6, q7, ht3]
    ring
  have wm   : W.coeff (2 * n + 1) =
      (2 : ℚ) / (3 * ((n + 1 : ℕ) : ℚ)) *
        genBinom ((n : ℚ) + 1 / 3) n * genBinom ((n : ℚ) - 1 / 3) n := by
    dsimp [W]
    rw [coeff_sub, coeff_mul, coeff_mul]
    have qk    : ∑ x ∈ natAnti (2 * n + 1), (polyP n).coeff x.1 * (polyQ (n + 1)).coeff x.2 =
        (polyP n).coeff n * (polyQ (n + 1)).coeff (n + 1) := by
      rw [QD (n, n + 1)]
      · intro b hb d5
        rw [memNatAnti] at hb
        by_cases h1 : b.1 ≤ n
        · have re : b.1 ≠ n := λ h ↦ d5 (Prod.ext h (by omega))
          have h2 : n + 1 < b.2 := by omega
          rw [coeff_polyQ, QN (by omega), mul_zero]
        · rw [coeff_polyP, QN h1, zero_mul]
      · intro h; exfalso; exact h (memNatAnti.2 (by omega))
    have jg    : ∑ x ∈ natAnti (2 * n + 1), (polyP (n + 1)).coeff x.1 * (polyQ n).coeff x.2 =
        (polyP (n + 1)).coeff (n + 1) * (polyQ n).coeff n := by
      rw [QD (n + 1, n)]
      · intro b hb d5
        rw [memNatAnti] at hb
        by_cases h1 : b.1 ≤ n + 1
        · have re : b.1 ≠ n + 1 := λ h ↦ d5 (Prod.ext h (by omega))
          have h2 : n < b.2 := by omega
          rw [coeff_polyQ, QN (by omega), mul_zero]
        · rw [coeff_polyP, QN h1, zero_mul]
      · intro h; exfalso; exact h (memNatAnti.2 (by omega))
    rw [qk, jg, coeff_polyP, Qz (Qr _), coeff_polyQ, Qz (Qr _),
      coeff_polyP, Qz (Qr _), coeff_polyQ, Qz (Qr _)]
    have ca : 2 * n - n = n := by omega
    have jc : 2 * (n + 1) - (n + 1) = n + 1 := by omega
    rw [ca, jc, Nat.choose_self, Nat.choose_self]
    have dm : ((n + 1 : ℕ) : ℚ) + 1 / 3 = ((n : ℚ) + 1 / 3) + 1 := by push_cast; ring
    have tx : ((n + 1 : ℕ) : ℚ) - 1 / 3 = ((n : ℚ) - 1 / 3) + 1 := by push_cast; ring
    rw [dm, tx, genBinom_succ_succ, genBinom_succ_succ]
    have d6 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + 1) = -1 := by
      rw [← Qi, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, Z2]
      norm_num
    have zt : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ n = -1 := by rw [Zd, d6]
    have o8 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    calc genBinom ((n : ℚ) + 1 / 3) n * 1 * (-1 : ℚ) ^ n *
          (((n : ℚ) - 1 / 3 + 1) / ((n : ℚ) + 1) * genBinom ((n : ℚ) - 1 / 3) n * 1 * (-1 : ℚ) ^ (n + 1)) -
        (((n : ℚ) + 1 / 3 + 1) / ((n : ℚ) + 1) * genBinom ((n : ℚ) + 1 / 3) n * 1 * (-1 : ℚ) ^ (n + 1)) *
          (genBinom ((n : ℚ) - 1 / 3) n * 1 * (-1 : ℚ) ^ n)
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + 1)) *
          genBinom ((n : ℚ) + 1 / 3) n * genBinom ((n : ℚ) - 1 / 3) n *
          (((n : ℚ) - 1 / 3 + 1) / ((n : ℚ) + 1) - ((n : ℚ) + 1 / 3 + 1) / ((n : ℚ) + 1)) := by ring
      _ = 2 / (3 * ((n : ℚ) + 1)) * genBinom ((n : ℚ) + 1 / 3) n * genBinom ((n : ℚ) - 1 / 3) n := by
          rw [d6]; field_simp; ring
  refine ⟨W.coeff (2 * n + 1), ?_, ?_⟩
  · rw [wm]
    have h1 := genBinom_nat_add_third_pos n
    have h2 := genBinom_nat_sub_third_pos n
    positivity
  · ext k
    rw [coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk; rfl
    · by_cases d0 : k < 2 * n + 1
      · exact e36 k d0
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
lemma exists_pair_eval_ne_zero (n : ℕ) (p_val q_val : ℤ) (hq : q_val ≠ 0) (z : ℚ) (hz : z ≠ 0) :
    (q_val : ℚ) * (polyP n).eval z - (p_val : ℚ) * (polyQ n).eval z ≠ 0 ∨
    (q_val : ℚ) * (polyP (n + 1)).eval z - (p_val : ℚ) * (polyQ (n + 1)).eval z ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c, d29, hW⟩ := wronskian_eq_monomial n
  have hev := congrArg (Polynomial.eval z) hW
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hev
  have jf    : (q_val : ℚ) * (c * z ^ (2 * n + 1)) = 0 := by
    rw [← hev]
    calc (q_val : ℚ) * ((polyP n).eval z * (polyQ (n + 1)).eval z -
          (polyP (n + 1)).eval z * (polyQ n).eval z)
        = ((q_val : ℚ) * (polyP n).eval z - (p_val : ℚ) * (polyQ n).eval z) * (polyQ (n + 1)).eval z -
          ((q_val : ℚ) * (polyP (n + 1)).eval z - (p_val : ℚ) * (polyQ (n + 1)).eval z) * (polyQ n).eval z := by ring
      _ = 0 := by rw [h1, h2]; ring
  have pa : (q_val : ℚ) ≠ 0 := Qx.2 hq
  have hcz : c * z ^ (2 * n + 1) ≠ 0 := QR d29.ne' (Qy _ hz)
  exact QR pa hcz jf
noncomputable def polyR (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range n, C ((polyP n - polyS (2 * n) * polyQ n).coeff (2 * n + 1 + j)) * X ^ j
noncomputable def polyU (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (4 * n), C (((polyS (2 * n)) ^ 3 - (1 - X)).coeff (2 * n + 1 + j)) * X ^ j
lemma coeff_polyR (n j : ℕ) :
    (polyR n).coeff j = if j < n then (polyP n - polyS (2 * n) * polyQ n).coeff (2 * n + 1 + j) else 0 := by
  unfold polyR
  rw [Zu]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [QD j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exfalso; exact h (Qj.2 hj)
  · apply QV
    intro b hb
    have : j ≠ b := by rw [Qj] at hb; omega
    simp [this]
lemma coeff_polyU (n j : ℕ) :
    (polyU n).coeff j = if j < 4 * n then ((polyS (2 * n)) ^ 3 - (1 - X)).coeff (2 * n + 1 + j) else 0 := by
  unfold polyU
  rw [Zu]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [QD j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exfalso; exact h (Qj.2 hj)
  · apply QV
    intro b hb
    have : j ≠ b := by rw [Qj] at hb; omega
    simp [this]
lemma polyP_sub_SQ_eq (n : ℕ) (hn : 1 ≤ n) :
    polyP n - polyS (2 * n) * polyQ n = X ^ (2 * n + 1) * polyR n := by
  ext k
  rw [coeff_X_pow_mul']
  split_ifs with hk
  · rw [coeff_polyR]
    split_ifs with d0
    · congr 1; omega
    · apply coeff_eq_zero_of_natDegree_lt
      have a10 := natDegree_polyP_le n
      have a09 : (polyS (2 * n) * polyQ n).natDegree ≤ 3 * n := by
        refine Qc natDegree_mul_le ?_
        have := natDegree_polyS_le (2 * n)
        have := natDegree_polyQ_le n
        omega
      have ez : (polyP n - polyS (2 * n) * polyQ n).natDegree ≤ 3 * n :=
        Qc (natDegree_sub_le _ _) (Zx (by omega) a09)
      omega
  · exact pSubSQ0 n k (by omega)
lemma polyS_cube_sub_eq (n : ℕ) (hn : 1 ≤ n) :
    (polyS (2 * n)) ^ 3 - (1 - X) = X ^ (2 * n + 1) * polyU n := by
  ext k
  rw [coeff_X_pow_mul']
  split_ifs with hk
  · rw [coeff_polyU]
    split_ifs with d0
    · congr 1; omega
    · apply coeff_eq_zero_of_natDegree_lt
      have g40 := natDegree_polyS_le (2 * n)
      have a10 : ((polyS (2 * n)) ^ 3).natDegree ≤ 6 * n := by
        refine Qc (natDegree_pow_le) ?_
        omega
      have a09 : (1 - X : Polynomial ℚ).natDegree ≤ 1 := by
        refine Qc (natDegree_sub_le _ _) (Zx (by simp) (by simp))
      have ez : ((polyS (2 * n)) ^ 3 - (1 - X)).natDegree ≤ 6 * n :=
        Qc (natDegree_sub_le _ _) (Zx a10 (by omega))
      omega
  · exact sCubSub0 (2 * n) k (by omega)
def HasThreeDenom (e : ℕ) (p : Polynomial ℚ) : Prop :=
  ∀ k : ℕ, ∃ z : ℤ, (z : ℚ) = (3 : ℚ) ^ e * p.coeff k
lemma hasThreeDenom_mono {e1 e2 : ℕ} {p : Polynomial ℚ} (d1 : e1 ≤ e2)
    (hp : HasThreeDenom e1 p) : HasThreeDenom e2 p := by
  intro k
  obtain ⟨z, hz⟩ := hp k
  refine ⟨(3 : ℤ) ^ (e2 - e1) * z, ?_⟩
  push_cast
  rw [hz, ← mul_assoc, ← Qi, Qo d1]
lemma hasThreeDenom_sub {e : ℕ} {p q : Polynomial ℚ}
    (hp : HasThreeDenom e p) (hq : HasThreeDenom e q) : HasThreeDenom e (p - q) := by
  intro k
  obtain ⟨zp, oo⟩ := hp k
  obtain ⟨zq, hzq⟩ := hq k
  refine ⟨zp - zq, ?_⟩
  rw [coeff_sub, mul_sub, ← oo, ← hzq]
  push_cast
  rfl
lemma hasThreeDenom_mul {e1 e2 : ℕ} {p q : Polynomial ℚ}
    (hp : HasThreeDenom e1 p) (hq : HasThreeDenom e2 q) : HasThreeDenom (e1 + e2) (p * q) := by
  intro k
  choose zp oo using hp
  choose zq hzq using hq
  refine ⟨∑ x ∈ natAnti k, zp x.1 * zq x.2, ?_⟩
  rw [coeff_mul, Zg]
  push_cast
  apply QH rfl
  intro x _
  rw [oo x.1, hzq x.2, Qi]
  ring
lemma hasThreeDenom_polyP (n : ℕ) : HasThreeDenom (2 * n) (polyP n) := by
  intro k
  rw [coeff_polyP]
  split_ifs with hk
  · have fd : ((n : ℚ) + 1 / 3) = (((3 * (n : ℤ) + 1 : ℤ) : ℚ) / 3) := by push_cast; ring
    obtain ⟨z, hz⟩ := three_pow_mul_genBinom_int (3 * (n : ℤ) + 1) k
    refine ⟨(3 : ℤ) ^ (2 * n - 2 * k) * z * (Nat.choose (2 * n - k) n : ℤ) * (-1 : ℤ) ^ k, ?_⟩
    push_cast
    rw [hz, ← fd]
    have d6 : (3 : ℚ) ^ (2 * n - 2 * k) * (3 : ℚ) ^ (2 * k) = (3 : ℚ) ^ (2 * n) := by
      rw [← Qi, Qo (by omega)]
    rw [← d6]
    ring
  · exact ⟨0, by simp⟩
lemma hasThreeDenom_polyQ (n : ℕ) : HasThreeDenom (2 * n) (polyQ n) := by
  intro k
  rw [coeff_polyQ]
  split_ifs with hk
  · have fd : ((n : ℚ) - 1 / 3) = (((3 * (n : ℤ) - 1 : ℤ) : ℚ) / 3) := by push_cast; ring
    obtain ⟨z, hz⟩ := three_pow_mul_genBinom_int (3 * (n : ℤ) - 1) k
    refine ⟨(3 : ℤ) ^ (2 * n - 2 * k) * z * (Nat.choose (2 * n - k) n : ℤ) * (-1 : ℤ) ^ k, ?_⟩
    push_cast
    rw [hz, ← fd]
    have d6 : (3 : ℚ) ^ (2 * n - 2 * k) * (3 : ℚ) ^ (2 * k) = (3 : ℚ) ^ (2 * n) := by
      rw [← Qi, Qo (by omega)]
    rw [← d6]
    ring
  · exact ⟨0, by simp⟩
lemma hasThreeDenom_polyS (n : ℕ) : HasThreeDenom (4 * n) (polyS (2 * n)) := by
  intro k
  rw [coeff_polyS]
  split_ifs with hk
  · have fd : (1 / 3 : ℚ) = (((1 : ℤ) : ℚ) / 3) := by norm_num
    rw [fd]
    obtain ⟨z, hz⟩ := three_pow_mul_genBinom_int 1 k
    refine ⟨(3 : ℤ) ^ (4 * n - 2 * k) * z * (-1 : ℤ) ^ k, ?_⟩
    push_cast
    rw [hz]
    have d6 : (3 : ℚ) ^ (4 * n - 2 * k) * (3 : ℚ) ^ (2 * k) = (3 : ℚ) ^ (4 * n) := by
      rw [← Qi, Qo (by omega)]
    calc (3 : ℚ) ^ (4 * n - 2 * k) * ((3 : ℚ) ^ (2 * k) * genBinom ((1 : ℚ) / 3) k) * (-1 : ℚ) ^ k
        = ((3 : ℚ) ^ (4 * n - 2 * k) * (3 : ℚ) ^ (2 * k)) * (genBinom ((1 : ℚ) / 3) k * (-1 : ℚ) ^ k) := by ring
      _ = (3 : ℚ) ^ (4 * n) * (genBinom ((1 : ℚ) / 3) k * (-1 : ℚ) ^ k) := by rw [d6]
  · exact ⟨0, by simp⟩
lemma hasThreeDenom_polyR (n : ℕ) : HasThreeDenom (6 * n) (polyR n) := by
  have e4 : HasThreeDenom (6 * n) (polyP n - polyS (2 * n) * polyQ n) := by
    apply hasThreeDenom_sub
    · exact hasThreeDenom_mono (by omega) (hasThreeDenom_polyP n)
    · have h := hasThreeDenom_mul (hasThreeDenom_polyS n) (hasThreeDenom_polyQ n)
      exact hasThreeDenom_mono (by omega) h
  intro j
  rw [coeff_polyR]
  split_ifs
  · exact e4 (2 * n + 1 + j)
  · exact ⟨0, by simp⟩
lemma hasThreeDenom_polyU (n : ℕ) : HasThreeDenom (12 * n) (polyU n) := by
  have hS3 : HasThreeDenom (12 * n) ((polyS (2 * n)) ^ 3) := by
    have h1 := hasThreeDenom_mul (hasThreeDenom_polyS n) (hasThreeDenom_polyS n)
    have h2 := hasThreeDenom_mul h1 (hasThreeDenom_polyS n)
    rw [show polyS (2 * n) ^ 3 = polyS (2 * n) * polyS (2 * n) * polyS (2 * n) by ring]
    exact hasThreeDenom_mono (by omega) h2
  have h1X : HasThreeDenom (12 * n) (1 - X) := by
    intro k
    have hc : (1 - X : Polynomial ℚ).coeff k = if k = 0 then 1 else if k = 1 then -1 else 0 := by
      cases k with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp [coeff_one, coeff_X]
        | succ r => simp [coeff_one, coeff_X]
    rw [hc]
    split_ifs
    · exact ⟨(3 : ℤ) ^ (12 * n), by push_cast; ring⟩
    · exact ⟨-(3 : ℤ) ^ (12 * n), by push_cast; ring⟩
    · exact ⟨0, by simp⟩
  have e4 := hasThreeDenom_sub hS3 h1X
  intro j
  rw [coeff_polyU]
  split_ifs
  · exact e4 (2 * n + 1 + j)
  · exact ⟨0, by simp⟩
lemma abs_coeff_polyS_le_one (N k : ℕ) : |(polyS N).coeff k| ≤ 1 := by
  rw [coeff_polyS]
  split_ifs
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, ZG]
    exact abs_genBinom_third_le_one k
  · simp
lemma abs_coeff_polyP_le (n k : ℕ) (hn : 1 ≤ n) : |(polyP n).coeff k| ≤ (16 : ℚ) ^ n := by
  rw [coeff_polyP]
  split_ifs with hk
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, ZG]
    have h1 := absGBAdd n k hk
    have h2 : (Nat.choose (n + 1) k : ℚ) ≤ (2 : ℚ) ^ (n + 1) := by
      exact_mod_cast Zi (n + 1) k
    have h3 : (Nat.choose (2 * n - k) n : ℚ) ≤ (2 : ℚ) ^ (2 * n) := by
      have d1 : Nat.choose (2 * n - k) n ≤ Nat.choose (2 * n) n :=
        X4 n (by omega)
      exact_mod_cast Qc d1 (Zi (2 * n) n)
    have yq : |(Nat.choose (2 * n - k) n : ℚ)| = (Nat.choose (2 * n - k) n : ℚ) :=
      Q2 (by positivity)
    rw [yq]
    calc |genBinom ((n : ℚ) + 1 / 3) k| * (Nat.choose (2 * n - k) n : ℚ)
        ≤ (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (2 * n) :=
          Qh (Qc h1 h2) h3 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ (3 * n + 1) := by rw [← Qi]; congr 1; omega
      _ ≤ (2 : ℚ) ^ (4 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (16 : ℚ) ^ n := by rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← Z2]
  · simp
lemma abs_coeff_polyQ_le (n k : ℕ) (hn : 1 ≤ n) : |(polyQ n).coeff k| ≤ (16 : ℚ) ^ n := by
  rw [coeff_polyQ]
  split_ifs with hk
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, ZG]
    have h1 := absGBSub n k hk
    have h2 : (Nat.choose (n + 1) k : ℚ) ≤ (2 : ℚ) ^ (n + 1) := by
      exact_mod_cast Zi (n + 1) k
    have h3 : (Nat.choose (2 * n - k) n : ℚ) ≤ (2 : ℚ) ^ (2 * n) := by
      have d1 : Nat.choose (2 * n - k) n ≤ Nat.choose (2 * n) n :=
        X4 n (by omega)
      exact_mod_cast Qc d1 (Zi (2 * n) n)
    have yq : |(Nat.choose (2 * n - k) n : ℚ)| = (Nat.choose (2 * n - k) n : ℚ) :=
      Q2 (by positivity)
    rw [yq]
    calc |genBinom ((n : ℚ) - 1 / 3) k| * (Nat.choose (2 * n - k) n : ℚ)
        ≤ (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (2 * n) :=
          Qh (Qc h1 h2) h3 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ (3 * n + 1) := by rw [← Qi]; congr 1; omega
      _ ≤ (2 : ℚ) ^ (4 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (16 : ℚ) ^ n := by rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← Z2]
  · simp
lemma abs_eval_le_of_coeff_bound {p : Polynomial ℚ} {d : ℕ} {M : ℚ}
    (ez : p.natDegree ≤ d) (hM : 0 ≤ M) (hc : ∀ k, |p.coeff k| ≤ M)
    {z : ℚ} (hz : |z| ≤ 1) :
    |p.eval z| ≤ ((d + 1 : ℕ) : ℚ) * M := by
  rw [QZ (by omega : p.natDegree < d + 1)]
  calc |∑ k ∈ Finset.range (d + 1), p.coeff k * z ^ k|
      ≤ ∑ k ∈ Finset.range (d + 1), |p.coeff k * z ^ k| := QJ _ _
    _ ≤ ∑ _k ∈ Finset.range (d + 1), M := by
        apply QL
        intro k _
        rw [abs_mul, abs_pow]
        have ff : |z| ^ k ≤ 1 := pow_le_one₀ (Qp _) hz
        calc |p.coeff k| * |z| ^ k ≤ M * 1 := Qh (hc k) ff (by positivity) hM
          _ = M := ZG _
    _ = ((d + 1 : ℕ) : ℚ) * M := by simp
lemma abs_homog_eval_le {p : Polynomial ℚ} {n : ℕ} {M : ℚ}
    (ez : p.natDegree ≤ n) (hM : 0 ≤ M) (hc : ∀ k, |p.coeff k| ≤ M)
    {N D : ℤ} (hD : D ≠ 0) {H : ℚ} (hHN : |(N : ℚ)| ≤ H) (hHD : |(D : ℚ)| ≤ H) :
    |(D : ℚ) ^ n * p.eval ((N : ℚ) / (D : ℚ))| ≤ ((n + 1 : ℕ) : ℚ) * M * H ^ n := by
  have hH0 : 0 ≤ H := Qc (Qp _) hHD
  have du : (D : ℚ) ≠ 0 := Qx.2 hD
  rw [QZ (by omega : p.natDegree < n + 1), Zg]
  calc |∑ k ∈ Finset.range (n + 1), (D : ℚ) ^ n * (p.coeff k * ((N : ℚ) / (D : ℚ)) ^ k)|
      ≤ ∑ k ∈ Finset.range (n + 1), |(D : ℚ) ^ n * (p.coeff k * ((N : ℚ) / (D : ℚ)) ^ k)| :=
        QJ _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), M * H ^ n := by
        apply QL
        intro k hk
        rw [Qj] at hk
        have bh : (D : ℚ) ^ n * (p.coeff k * ((N : ℚ) / (D : ℚ)) ^ k) =
            p.coeff k * (D : ℚ) ^ (n - k) * (N : ℚ) ^ k := by
          rw [ZH]
          have d6 : (D : ℚ) ^ n = (D : ℚ) ^ (n - k) * (D : ℚ) ^ k := by
            rw [← Qi, Qo (by omega)]
          rw [d6]
          field_simp
        rw [bh, abs_mul, abs_mul, abs_pow, abs_pow]
        have h1 : |(D : ℚ)| ^ (n - k) ≤ H ^ (n - k) := pow_le_pow_left₀ (Qp _) hHD _
        have h2 : |(N : ℚ)| ^ k ≤ H ^ k := pow_le_pow_left₀ (Qp _) hHN _
        calc |p.coeff k| * |(D : ℚ)| ^ (n - k) * |(N : ℚ)| ^ k
            ≤ M * H ^ (n - k) * H ^ k := by
              have ha := Qh (hc k) h1 (by positivity) hM
              exact Qh ha h2 (by positivity) (by positivity)
          _ = M * H ^ n := by rw [mul_assoc, ← Qi, Qo (by omega)]
    _ = ((n + 1 : ℕ) : ℚ) * (M * H ^ n) := by simp
    _ = ((n + 1 : ℕ) : ℚ) * M * H ^ n := by ring
lemma polyS_eval_ge_two_thirds (N : ℕ) {z : ℚ} (hz : |z| ≤ 1 / 4) :
    (2 / 3 : ℚ) ≤ (polyS N).eval z := by
  rw [QZ (by have := natDegree_polyS_le N; omega : (polyS N).natDegree < N + 1)]
  rw [Z8]
  have h0 : (polyS N).coeff 0 * z ^ 0 = 1 := by simp [coeff_polyS]
  rw [h0]
  have c69   : |∑ k ∈ Finset.range N, (polyS N).coeff (k + 1) * z ^ (k + 1)| ≤ 1 / 3 := by
    calc |∑ k ∈ Finset.range N, (polyS N).coeff (k + 1) * z ^ (k + 1)|
        ≤ ∑ k ∈ Finset.range N, |(polyS N).coeff (k + 1) * z ^ (k + 1)| :=
          QJ _ _
      _ ≤ ∑ k ∈ Finset.range N, (1 / 4 : ℚ) ^ (k + 1) := by
          apply QL
          intro k _
          rw [abs_mul, abs_pow]
          calc |(polyS N).coeff (k + 1)| * |z| ^ (k + 1)
              ≤ 1 * (1 / 4 : ℚ) ^ (k + 1) :=
                Qh         (abs_coeff_polyS_le_one N (k + 1)) (pow_le_pow_left₀ (Qp         _) hz _)
                  (by positivity) Zr
            _ = (1 / 4 : ℚ) ^ (k + 1) := one_mul _
      _ ≤ 1 / 3 := by
          have d10 : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / 4 : ℚ) ^ (k + 1) =
              (1 / 3 : ℚ) * (1 - (1 / 4 : ℚ) ^ M) := by
            intro M
            induction M with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, ih, pow_succ]
              ring
          rw [d10 N]
          have : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ N := by positivity
          linarith
  have := (Za.1 c69).1
  linarith
lemma nat_sq_le_eight_pow (n : ℕ) (hn : 1 ≤ n) : (n + 1) * (n + 2) ≤ 8 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have b6 := ih (by omega)
      have h8 : 8 ^ (r + 2) = 8 * 8 ^ (r + 1) := by rw [pow_succ]; ring
      nlinarith
lemma abs_eval_polyR_le (n : ℕ) (hn : 1 ≤ n) {z : ℚ} (hz : |z| ≤ 1) :
    |(polyR n).eval z| ≤ (128 : ℚ) ^ n := by
  have ez : (polyR n).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyR, QN (by omega)]
  have hc : ∀ j, |(polyR n).coeff j| ≤ ((n + 2 : ℕ) : ℚ) * (16 : ℚ) ^ n := by
    intro j
    rw [coeff_polyR]
    split_ifs with hj
    · rw [coeff_sub, coeff_mul]
      have hP := abs_coeff_polyP_le n (2 * n + 1 + j) hn
      have hSQ : |∑ x ∈ natAnti (2 * n + 1 + j), (polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2| ≤
          ((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n := by
        have e4 : (natAnti (2 * n + 1 + j)).filter (λ x ↦ x.2 ≤ n) ⊆
            (Finset.range (n + 1)).image (λ b ↦ (2 * n + 1 + j - b, b)) := by
          intro x hx
          rw [QM, memNatAnti] at hx
          rw [XM]
          exact ⟨x.2, Qj.2 (by omega), by ext <;> dsimp <;> omega⟩
        calc |∑ x ∈ natAnti (2 * n + 1 + j), (polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2|
            ≤ ∑ x ∈ natAnti (2 * n + 1 + j), |(polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2| :=
              QJ _ _
          _ = ∑ x ∈ (natAnti (2 * n + 1 + j)).filter (λ x ↦ x.2 ≤ n),
                |(polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2| := by
              rw [ZR]
              apply QH rfl
              intro x _
              split_ifs with hx2
              · rfl
              · rw [coeff_polyQ, QN hx2, mul_zero, abs_zero]
          _ ≤ ∑ _x ∈ (natAnti (2 * n + 1 + j)).filter (λ x ↦ x.2 ≤ n), (16 : ℚ) ^ n := by
              apply QL
              intro x _
              rw [abs_mul]
              calc |(polyS (2 * n)).coeff x.1| * |(polyQ n).coeff x.2|
                  ≤ 1 * (16 : ℚ) ^ n := Qh (abs_coeff_polyS_le_one _ _) (abs_coeff_polyQ_le n _ hn) (Qp _) Zr
                _ = (16 : ℚ) ^ n := one_mul _
          _ ≤ ((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n := by
              rw [Finset.sum_const, Xk]
              have sh    : ((natAnti (2 * n + 1 + j)).filter (λ x ↦ x.2 ≤ n)).card ≤ n + 1 := by
                calc _ ≤ ((Finset.range (n + 1)).image (λ b ↦ (2 * n + 1 + j - b, b))).card :=
                      X9 e4
                  _ ≤ (Finset.range (n + 1)).card := X5
                  _ = n + 1 := ZS _
              have c09 : (((natAnti (2 * n + 1 + j)).filter (λ x ↦ x.2 ≤ n)).card : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by
                exact_mod_cast sh
              gcongr
      calc |(polyP n).coeff (2 * n + 1 + j) -
            ∑ x ∈ natAnti (2 * n + 1 + j), (polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2|
          ≤ |(polyP n).coeff (2 * n + 1 + j)| +
            |∑ x ∈ natAnti (2 * n + 1 + j), (polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2| := XE _ _
        _ ≤ (16 : ℚ) ^ n + ((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n := Zj hP hSQ
        _ = ((n + 2 : ℕ) : ℚ) * (16 : ℚ) ^ n := by push_cast; ring
    · simp; positivity
  have r8 := abs_eval_le_of_coeff_bound ez (by positivity) hc hz
  have g30 : ((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) ≤ (8 : ℚ) ^ n := by
    exact_mod_cast nat_sq_le_eight_pow n hn
  calc |(polyR n).eval z|
      ≤ ((n + 1 : ℕ) : ℚ) * (((n + 2 : ℕ) : ℚ) * (16 : ℚ) ^ n) := r8
    _ = (((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ)) * (16 : ℚ) ^ n := by ring
    _ ≤ (8 : ℚ) ^ n * (16 : ℚ) ^ n := by gcongr
    _ = (128 : ℚ) ^ n := by rw [← mul_pow]; norm_num
lemma absCMul {p q : Polynomial ℚ} {dp : ℕ} {Mp Mq : ℚ}
    (hdp : p.natDegree ≤ dp) (hMp : 0 ≤ Mp) (hMq : 0 ≤ Mq)
    (hp : ∀ k, |p.coeff k| ≤ Mp) (hq : ∀ k, |q.coeff k| ≤ Mq) (m : ℕ) :
    |(p * q).coeff m| ≤ ((dp + 1 : ℕ) : ℚ) * Mp * Mq := by
  rw [coeff_mul]
  have e4 : (natAnti m).filter (λ x ↦ x.1 ≤ dp) ⊆
      (Finset.range (dp + 1)).image (λ a ↦ (a, m - a)) := by
    intro x hx
    rw [QM, memNatAnti] at hx
    rw [XM]
    exact ⟨x.1, Qj.2 (by omega), by ext <;> dsimp <;> omega⟩
  calc |∑ x ∈ natAnti m, p.coeff x.1 * q.coeff x.2|
      ≤ ∑ x ∈ natAnti m, |p.coeff x.1 * q.coeff x.2| := QJ _ _
    _ = ∑ x ∈ (natAnti m).filter (λ x ↦ x.1 ≤ dp), |p.coeff x.1 * q.coeff x.2| := by
        rw [ZR]
        apply QH rfl
        intro x _
        split_ifs with hx1
        · rfl
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < x.1), zero_mul, abs_zero]
    _ ≤ ∑ _x ∈ (natAnti m).filter (λ x ↦ x.1 ≤ dp), Mp * Mq := by
        apply QL
        intro x _
        rw [abs_mul]
        exact Qh (hp x.1) (hq x.2) (Qp _) hMp
    _ ≤ ((dp + 1 : ℕ) : ℚ) * (Mp * Mq) := by
        rw [Finset.sum_const, Xk]
        have sh : ((natAnti m).filter (λ x ↦ x.1 ≤ dp)).card ≤ dp + 1 := by
          calc _ ≤ ((Finset.range (dp + 1)).image (λ a ↦ (a, m - a))).card := X9 e4
            _ ≤ (Finset.range (dp + 1)).card := X5
            _ = dp + 1 := ZS _
        have c09 : (((natAnti m).filter (λ x ↦ x.1 ≤ dp)).card : ℚ) ≤ ((dp + 1 : ℕ) : ℚ) := by
          exact_mod_cast sh
        gcongr
    _ = ((dp + 1 : ℕ) : ℚ) * Mp * Mq := by ring
lemma abs_eval_polyU_le (n : ℕ) (hn : 1 ≤ n) {z : ℚ} (hz : |z| ≤ 1) :
    |(polyU n).eval z| ≤ (128 : ℚ) ^ n := by
  have jl : (polyU n).natDegree ≤ 4 * n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyU, QN (by omega)]
  have hS2 : ∀ m, |((polyS (2 * n)) * (polyS (2 * n))).coeff m| ≤ ((2 * n + 1 : ℕ) : ℚ) := by
    intro m
    have := absCMul (natDegree_polyS_le (2 * n)) Zr Zr
      (abs_coeff_polyS_le_one (2 * n)) (abs_coeff_polyS_le_one (2 * n)) m
    simpa using this
  have hS3 : ∀ m, |((polyS (2 * n)) ^ 3).coeff m| ≤ ((2 * n + 1 : ℕ) : ℚ) ^ 2 := by
    intro m
    rw [show (polyS (2 * n)) ^ 3 = polyS (2 * n) * (polyS (2 * n) * polyS (2 * n)) by ring]
    have := absCMul (natDegree_polyS_le (2 * n)) Zr (by positivity)
      (abs_coeff_polyS_le_one (2 * n)) hS2 m
    simpa [sq] using this
  have hcU : ∀ j, |(polyU n).coeff j| ≤ ((2 * n + 1 : ℕ) : ℚ) ^ 2 + 1 := by
    intro j
    rw [coeff_polyU]
    split_ifs with hj
    · rw [coeff_sub]
      have h1X : |(1 - X : Polynomial ℚ).coeff (2 * n + 1 + j)| ≤ 1 := by
        have n0 : 1 < 2 * n + 1 + j := by omega
        have h0 : (1 - X : Polynomial ℚ).coeff (2 * n + 1 + j) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          have : (1 - X : Polynomial ℚ).natDegree ≤ 1 :=
            Qc (natDegree_sub_le _ _) (Zx (by simp) (by simp))
          omega
        rw [h0, abs_zero]
        norm_num
      calc |((polyS (2 * n)) ^ 3).coeff (2 * n + 1 + j) - (1 - X : Polynomial ℚ).coeff (2 * n + 1 + j)|
          ≤ |((polyS (2 * n)) ^ 3).coeff (2 * n + 1 + j)| + |(1 - X : Polynomial ℚ).coeff (2 * n + 1 + j)| := XE _ _
        _ ≤ ((2 * n + 1 : ℕ) : ℚ) ^ 2 + 1 := Zj (hS3 _) h1X
    · simp; positivity
  have r8 := abs_eval_le_of_coeff_bound jl (by positivity) hcU hz
  have e3   : (4 * n + 1) * ((2 * n + 1) ^ 2 + 1) ≤ 128 ^ n := by
    clear r8 hcU hS3 hS2 jl hz
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => decide
      | succ r =>
        have b6 := ih (by omega)
        have e92 : 128 ^ (r + 2) = 128 * 128 ^ (r + 1) := by rw [pow_succ]; ring
        nlinarith
  calc |(polyU n).eval z|
      ≤ ((4 * n + 1 : ℕ) : ℚ) * (((2 * n + 1 : ℕ) : ℚ) ^ 2 + 1) := r8
    _ ≤ (128 : ℚ) ^ n := by exact_mod_cast e3
lemma eval_poly_scaled_int {p : Polynomial ℚ} {d e : ℕ} (ez : p.natDegree ≤ d)
    (f9 : HasThreeDenom e p) (N D : ℤ) (hD : D ≠ 0) :
    ∃ w : ℤ, (w : ℚ) = (3 : ℚ) ^ e * (D : ℚ) ^ d * p.eval ((N : ℚ) / (D : ℚ)) := by
  choose c hc using f9
  refine ⟨∑ k ∈ Finset.range (d + 1), c k * D ^ (d - k) * N ^ k, ?_⟩
  rw [QZ (by omega : p.natDegree < d + 1), Zg]
  push_cast
  apply QH rfl
  intro k hk
  rw [Qj] at hk
  rw [hc k, ZH]
  have du : (D : ℚ) ≠ 0 := Qx.2 hD
  have d6 : (D : ℚ) ^ d = (D : ℚ) ^ (d - k) * (D : ℚ) ^ k := by
    rw [← Qi, Qo (by omega)]
  rw [d6]
  field_simp
lemma intDvdCopP {q : ℕ} (hq : q.Prime) {c x : ℤ} {m : ℕ}
    (hc : ¬ (q : ℤ) ∣ c) (hd : (q : ℤ) ^ m ∣ c * x) : (q : ℤ) ^ m ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have tu : Prime (q : ℤ) := Qg.1 hq
    have tv : (q : ℤ) ∣ c * x := Qv (Zn (q : ℤ) (QP m)) hd
    have wr : (q : ℤ) ∣ x := (tu.dvd_or_dvd tv).resolve_left hc
    obtain ⟨y, rfl⟩ := wr
    have hd' : (q : ℤ) ^ m * (q : ℤ) ∣ (c * y) * (q : ℤ) := by
      have : c * ((q : ℤ) * y) = (c * y) * (q : ℤ) := by ring
      rw [← this, ← pow_succ]; exact hd
    have hqm : (q : ℤ) ^ m ∣ c * y := (mul_dvd_mul_iff_right tu.ne_zero).1 hd'
    have hqy : (q : ℤ) ^ m ∣ y := ih hqm
    rw [pow_succ, Zd ((q : ℤ) ^ m)]
    exact ZT (q : ℤ) hqy
lemma int_pow_sub_dvd_of_pow_mul_dvd {q : ℕ} (hq : q.Prime) {a b : ℕ} {x : ℤ}
    (hd : (q : ℤ) ^ b ∣ (q : ℤ) ^ a * x) : (q : ℤ) ^ (b - a) ∣ x := by
  by_cases pk : b ≤ a
  · rw [Xq pk, pow_zero]; exact one_dvd x
  · have oz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    obtain ⟨t, ht⟩ := hd
    refine ⟨t, ?_⟩
    have d6 : (q : ℤ) ^ b = (q : ℤ) ^ a * (q : ℤ) ^ (b - a) := by
      rw [← Qi, ZQ (by omega)]
    rw [d6] at ht
    have b3 : (q : ℤ) ^ a * x = (q : ℤ) ^ a * ((q : ℤ) ^ (b - a) * t) := by linarith
    exact mul_left_cancel₀ (Qy a oz) b3
lemma eval_polyS_scaled_int_ne_three (n : ℕ) {q : ℕ} (hq : q.Prime) (oy : q ≠ 3)
    {N0 D0 : ℤ} (du : D0 ≠ 0) {e0 : ℕ} (pg : 1 ≤ e0) (px : (q : ℤ) ^ e0 ∣ N0) :
    ∃ A : ℤ, (A : ℚ) = (3 : ℚ) ^ (4 * n) * (D0 : ℚ) ^ (2 * n) * (polyS (2 * n)).eval ((N0 : ℚ) / (D0 : ℚ)) ∧
      (q : ℤ) ∣ A - (3 : ℤ) ^ (4 * n) * D0 ^ (2 * n) := by
  have f9 := hasThreeDenom_polyS n
  choose c hc using f9
  let A : ℤ := ∑ k ∈ Finset.range (2 * n + 1), c k * D0 ^ (2 * n - k) * N0 ^ k
  have t8 : (A : ℚ) = (3 : ℚ) ^ (4 * n) * (D0 : ℚ) ^ (2 * n) * (polyS (2 * n)).eval ((N0 : ℚ) / (D0 : ℚ)) := by
    dsimp [A]
    rw [QZ (by have := natDegree_polyS_le (2 * n); omega : (polyS (2 * n)).natDegree < 2 * n + 1),
      Zg]
    push_cast
    apply QH rfl
    intro k hk
    rw [Qj] at hk
    rw [hc k, ZH]
    have e72 : (D0 : ℚ) ≠ 0 := Qx.2 du
    have d6 : (D0 : ℚ) ^ (2 * n) = (D0 : ℚ) ^ (2 * n - k) * (D0 : ℚ) ^ k := by
      rw [← Qi, Qo (by omega)]
    rw [d6]
    field_simp
  refine ⟨A, t8, ?_⟩
  have na : c 0 = (3 : ℤ) ^ (4 * n) := by
    have h := hc 0
    rw [coeff_polyS] at h
    simp at h
    exact_mod_cast h
  have n9 : A = c 0 * D0 ^ (2 * n) + ∑ k ∈ Finset.range (2 * n), c (k + 1) * D0 ^ (2 * n - (k + 1)) * N0 ^ (k + 1) := by
    dsimp [A]
    rw [Z8]
    simp [add_comm]
  rw [n9, na, X7]
  apply Finset.dvd_sum
  intro k _
  have hqN : (q : ℤ) ∣ N0 := Qv (Zn (q : ℤ) (by omega : e0 ≠ 0)) px
  have e14 : (q : ℤ) ∣ N0 ^ (k + 1) := Qv hqN (Zn N0 (QP k))
  exact Qf e14 _
lemma eval_polyS_scaled_int_three (n : ℕ)
    {N0 D0 : ℤ} (du : D0 ≠ 0) {e0 : ℕ} (pg : 4 ≤ e0) (px : (3 : ℤ) ^ e0 ∣ N0) :
    ∃ A : ℤ, (A : ℚ) = (D0 : ℚ) ^ (2 * n) * (polyS (2 * n)).eval ((N0 : ℚ) / (D0 : ℚ)) ∧
      (9 : ℤ) ∣ A - D0 ^ (2 * n) := by
  obtain ⟨M0, hM0⟩ := px
  have c10 : ∀ k : ℕ, ∃ z : ℤ, (z : ℚ) = (3 : ℚ) ^ (2 * k) * (polyS (2 * n)).coeff k := by
    intro k
    rw [coeff_polyS]
    split_ifs with hk
    · have fd : (1 / 3 : ℚ) = (((1 : ℤ) : ℚ) / 3) := by norm_num
      rw [fd]
      obtain ⟨z, hz⟩ := three_pow_mul_genBinom_int 1 k
      refine ⟨z * (-1 : ℤ) ^ k, ?_⟩
      push_cast
      rw [hz]
      ring
    · exact ⟨0, by simp⟩
  choose c hc using c10
  let A : ℤ := ∑ k ∈ Finset.range (2 * n + 1), c k * (3 : ℤ) ^ (k * (e0 - 2)) * D0 ^ (2 * n - k) * M0 ^ k
  have t8    : (A : ℚ) = (D0 : ℚ) ^ (2 * n) * (polyS (2 * n)).eval ((N0 : ℚ) / (D0 : ℚ)) := by
    dsimp [A]
    rw [QZ (by have := natDegree_polyS_le (2 * n); omega : (polyS (2 * n)).natDegree < 2 * n + 1),
      Zg]
    push_cast
    apply QH rfl
    intro k hk
    rw [Qj] at hk
    rw [hc k, hM0]
    push_cast
    rw [mul_div_assoc, mul_pow, ZH]
    have e72 : (D0 : ℚ) ≠ 0 := Qx.2 du
    have c83 : (D0 : ℚ) ^ (2 * n) = (D0 : ℚ) ^ (2 * n - k) * (D0 : ℚ) ^ k := by
      rw [← Qi, Qo (by omega)]
    have c84   : (3 : ℚ) ^ (2 * k) * (3 : ℚ) ^ (k * (e0 - 2)) = ((3 : ℚ) ^ e0) ^ k := by
      rw [← Qi, ← Z2]
      congr 1
      have : 2 * k + k * (e0 - 2) = e0 * k := by
        have h1 : e0 = (e0 - 2) + 2 := by omega
        calc 2 * k + k * (e0 - 2) = ((e0 - 2) + 2) * k := by ring
          _ = e0 * k := by rw [← h1]
      exact this
    rw [c83]
    calc (3 : ℚ) ^ (2 * k) * (polyS (2 * n)).coeff k * (3 : ℚ) ^ (k * (e0 - 2)) *
          (D0 : ℚ) ^ (2 * n - k) * (M0 : ℚ) ^ k
        = ((3 : ℚ) ^ (2 * k) * (3 : ℚ) ^ (k * (e0 - 2))) * (polyS (2 * n)).coeff k *
          (D0 : ℚ) ^ (2 * n - k) * (M0 : ℚ) ^ k := by ring
      _ = ((3 : ℚ) ^ e0) ^ k * (polyS (2 * n)).coeff k * (D0 : ℚ) ^ (2 * n - k) * (M0 : ℚ) ^ k := by
          rw [c84]
      _ = (D0 : ℚ) ^ (2 * n - k) * (D0 : ℚ) ^ k *
          ((polyS (2 * n)).coeff k * (((3 : ℚ) ^ e0) ^ k * ((M0 : ℚ) ^ k / (D0 : ℚ) ^ k))) := by
          field_simp
  refine ⟨A, t8, ?_⟩
  have na : c 0 = 1 := by
    have h := hc 0
    rw [coeff_polyS] at h
    simp at h
    exact_mod_cast h
  have n9 : A = D0 ^ (2 * n) +
      ∑ k ∈ Finset.range (2 * n), c (k + 1) * (3 : ℤ) ^ ((k + 1) * (e0 - 2)) * D0 ^ (2 * n - (k + 1)) * M0 ^ (k + 1) := by
    dsimp [A]
    rw [Z8, na]
    simp [add_comm]
  rw [n9, X7]
  apply Finset.dvd_sum
  intro k _
  have h2 : 2 ≤ (k + 1) * (e0 - 2) := by
    have he2 : 2 ≤ e0 - 2 := by omega
    calc 2 = 1 * 2 := by omega
      _ ≤ (k + 1) * (e0 - 2) := Xa (by omega) he2
  have h9 : (9 : ℤ) ∣ (3 : ℤ) ^ ((k + 1) * (e0 - 2)) := by
    have : (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
    rw [this]
    exact ZB (3 : ℤ) h2
  exact Qq (Qq (Qf h9 _) _) _
lemma prime_dvd_W {q : ℕ} (hq : q.Prime) {n : ℕ} (hn : 1 ≤ n)
    {N0 D0 N0r D0r N1r D1r P_pair Q_pair W : ℤ}
    (du : D0 ≠ 0) (ip : D0r ≠ 0) (e71 : D1r ≠ 0)
    (cv : ¬ (q : ℤ) ∣ D0r) (zr : ¬ (q : ℤ) ∣ D1r)
    (c61 : (N0 : ℚ) / (D0 : ℚ) = (N0r : ℚ) / (D0r : ℚ))
    (a94 : D0r ∣ D0)
    (hP : ¬ (q : ℤ) ∣ P_pair) (hQ : ¬ (q : ℤ) ∣ Q_pair)
    (de : (if q = 3 then (9 : ℤ) else (q : ℤ)) ∣ P_pair - Q_pair)
    (qq   : (Q_pair : ℚ) ^ 3 * (1 - (N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ) ^ 3 =
      -(P_pair : ℚ) ^ 3 * ((N1r : ℚ) / (D1r : ℚ)))
    {e0 e1 : ℕ} (pg : if q = 3 then 4 ≤ e0 else 1 ≤ e0)
    (yw : (q : ℤ) ^ e0 ∣ N0r) (e66 : (q : ℤ) ^ e1 ∣ N1r)
    (hW : (W : ℚ) = (3 : ℚ) ^ (2 * n) * (D0 : ℚ) ^ n *
      ((Q_pair : ℚ) * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ)) -
       (P_pair : ℚ) * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))) :
    (q : ℤ) ^ (if q = 3 then min ((2 * n + 1) * e0) e1 - (18 * n + 1) else min ((2 * n + 1) * e0) e1) ∣ W := by
  set z : ℚ := (N0r : ℚ) / (D0r : ℚ)
  have c20 : (W : ℚ) = (3 : ℚ) ^ (2 * n) * (D0 : ℚ) ^ n *
      ((Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z) := by
    rw [hW, c61]
  obtain ⟨D0q, c38⟩ := a94
  obtain ⟨Q_int, wa⟩ := eval_poly_scaled_int (natDegree_polyQ_le n) (hasThreeDenom_polyQ n) N0r D0r ip
  have d23 : (polyR n).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro k hk; rw [coeff_polyR, QN (by omega)]
  have jl : (polyU n).natDegree ≤ 4 * n := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro k hk; rw [coeff_polyU, QN (by omega)]
  obtain ⟨R_int, vz⟩ := eval_poly_scaled_int d23 (hasThreeDenom_polyR n) N0r D0r ip
  obtain ⟨U_int, vx⟩ := eval_poly_scaled_int jl (hasThreeDenom_polyU n) N0r D0r ip
  have jq : (polyP n).eval z - (polyS (2 * n)).eval z * (polyQ n).eval z =
      z ^ (2 * n + 1) * (polyR n).eval z := by
    have h := congrArg (Polynomial.eval z) (polyP_sub_SQ_eq n hn)
    simpa [eval_sub, eval_mul, eval_pow, eval_X] using h
  have jo : ((polyS (2 * n)).eval z) ^ 3 - (1 - z) = z ^ (2 * n + 1) * (polyU n).eval z := by
    have h := congrArg (Polynomial.eval z) (polyS_cube_sub_eq n hn)
    simpa [eval_sub, eval_pow, eval_one, eval_X, eval_mul] using h
  have gs : (D0r : ℚ) ≠ 0 := Qx.2 ip
  have wg : (D1r : ℚ) ≠ 0 := Qx.2 e71
  set M := min ((2 * n + 1) * e0) e1
  have df : (q : ℤ) ^ M ∣ N0r ^ (2 * n + 1) := by
    have h1 : (q : ℤ) ^ ((2 * n + 1) * e0) ∣ N0r ^ (2 * n + 1) := by
      rw [Zd, Z2]; exact pow_dvd_pow_of_dvd yw (2 * n + 1)
    exact Qv (ZB (q : ℤ) (Xx _ _)) h1
  have pp : (q : ℤ) ^ M ∣ N1r :=
    Qv (ZB (q : ℤ) (ZN _ _)) e66
  by_cases oy : q = 3
  ·
    simp only [oy, ↓reduceIte] at pg de ⊢
    subst oy
    obtain ⟨A_int, t8, nw⟩ := eval_polyS_scaled_int_three n ip pg yw
    set B_int : ℤ := D0r ^ (2 * n)
    have h3B : ¬ (3 : ℤ) ∣ B_int := λ h ↦ cv (Qu (Qg.1 (by decide)) h)
    set u := Q_pair * A_int
    set v := P_pair * B_int
    set F := u ^ 2 + u * v + v ^ 2
    have u2 : (9 : ℤ) ∣ u - v := by
      have h1 : u - v = Q_pair * (A_int - B_int) - B_int * (P_pair - Q_pair) := by dsimp [u, v]; ring
      rw [h1]
      exact Zm (Qf nw _) (Qf de _)
    have a86 : ¬ (9 : ℤ) ∣ F := by
      have gq : F = (u - v) ^ 2 + 3 * (u - v) * v + 3 * v ^ 2 := by dsimp [F]; ring
      intro h9F
      have e79 : (9 : ℤ) ∣ (u - v) ^ 2 := Qv u2 (Zn _ (by decide))
      have e78 : (9 : ℤ) ∣ 3 * (u - v) * v := Qq (Qf u2 _) _
      have e77 : (9 : ℤ) ∣ 3 * v ^ 2 := by
        have bh : 3 * v ^ 2 = F - (u - v) ^ 2 - 3 * (u - v) * v := by rw [gq]; ring
        rw [bh]; exact Zm (Zm h9F e79) e78
      have e83 : (3 : ℤ) ∣ v ^ 2 := by
        obtain ⟨t, ht⟩ := e77
        exact ⟨t, by linarith⟩
      have h3v : (3 : ℤ) ∣ v := Qu (Qg.1 (by decide)) e83
      rcases (Qg.1 (by decide : Nat.Prime 3)).dvd_or_dvd h3v with h3P | e88
      · exact hP h3P
      · exact h3B e88
    have h3F : (3 : ℤ) ∣ F := by
      have gq : F = (u - v) ^ 2 + 3 * (u - v) * v + 3 * v ^ 2 := by dsimp [F]; ring
      rw [gq]
      have e85 : (3 : ℤ) ∣ u - v := Qv (by decide : (3 : ℤ) ∣ 9) u2
      exact ZP (ZP (Qv e85 (Zn _ (by decide))) (Qq (Xe 3 _) _))
        (Xe 3 _)
    obtain ⟨F0, hF0⟩ := h3F
    have zb : ¬ (3 : ℤ) ∣ F0 := λ h ↦ a86 (by obtain ⟨t, ht⟩ := h; exact ⟨t, by linarith⟩)
    have fb       : (3 : ℤ) ^ (12 * n) * D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) =
        Q_pair ^ 3 * N0r ^ (2 * n + 1) * (D0r ^ (6 * n) * D1r * U_int) -
        P_pair ^ 3 * N1r * ((3 : ℤ) ^ (12 * n) * D0r ^ (12 * n + 1)) := by
      have r1      : (((3 : ℤ) ^ (12 * n) * D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) : ℤ) : ℚ) =
          (((Q_pair ^ 3 * N0r ^ (2 * n + 1) * (D0r ^ (6 * n) * D1r * U_int) -
            P_pair ^ 3 * N1r * ((3 : ℤ) ^ (12 * n) * D0r ^ (12 * n + 1)) : ℤ) : ℚ)) := by
        dsimp [u, v, B_int]
        push_cast
        rw [t8, vx]
        have i8    : ((Q_pair : ℚ) * ((D0r : ℚ) ^ (2 * n) * (polyS (2 * n)).eval z)) ^ 3 -
            ((P_pair : ℚ) * (D0r : ℚ) ^ (2 * n)) ^ 3 =
            (D0r : ℚ) ^ (6 * n) * ((Q_pair : ℚ) ^ 3 * (((polyS (2 * n)).eval z) ^ 3 - (1 - z)) +
              ((Q_pair : ℚ) ^ 3 * (1 - z) - (P_pair : ℚ) ^ 3)) := by ring
        rw [i8, jo, qq]
        dsimp [z]
        have t7 : (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) =
            (D0r : ℚ) ^ (10 * n) * (N0r : ℚ) ^ (2 * n + 1) := by
          rw [ZH, ← Qi, show 6 * n + 1 + 6 * n = 10 * n + (2 * n + 1) by omega, Qi]
          rw [ZC, mul_div_assoc', div_mul_cancel₀ _ (Qy _ gs)]
        have zc : (D1r : ℚ) * ((N1r : ℚ) / (D1r : ℚ)) = (N1r : ℚ) := mul_div_cancel₀ _ wg
        calc (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n + 1) * (D1r : ℚ) *
              ((D0r : ℚ) ^ (6 * n) * ((Q_pair : ℚ) ^ 3 * (((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) * (polyU n).eval ((N0r : ℚ) / (D0r : ℚ))) +
                -(P_pair : ℚ) ^ 3 * ((N1r : ℚ) / (D1r : ℚ))))
            = (3 : ℚ) ^ (12 * n) * (D1r : ℚ) * (Q_pair : ℚ) ^ 3 *
                ((D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1)) *
                (polyU n).eval ((N0r : ℚ) / (D0r : ℚ)) -
              (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * (P_pair : ℚ) ^ 3 *
                ((D1r : ℚ) * ((N1r : ℚ) / (D1r : ℚ))) := by ring
          _ = (3 : ℚ) ^ (12 * n) * (D1r : ℚ) * (Q_pair : ℚ) ^ 3 *
                ((D0r : ℚ) ^ (10 * n) * (N0r : ℚ) ^ (2 * n + 1)) *
                (polyU n).eval ((N0r : ℚ) / (D0r : ℚ)) -
              (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * (P_pair : ℚ) ^ 3 * (N1r : ℚ) := by
              rw [t7, zc]
          _ = _ := by
              have q8 : (D0r : ℚ) ^ (10 * n) = (D0r : ℚ) ^ (6 * n) * (D0r : ℚ) ^ (4 * n) := by rw [← Qi]; congr 1; omega
              have j9 : (D0r : ℚ) ^ (12 * n + 1) = (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) := by rw [← Qi]; congr 1; omega
              rw [q8, j9]; ring
      exact_mod_cast r1
    have s5 : (3 : ℤ) ^ M ∣ (3 : ℤ) ^ (12 * n) * D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) := by
      rw [fb]
      exact Zm (Qq (Qf df _) _)
        (Qq (Qf pp _) _)
    have gx : u ^ 3 - v ^ 3 = (u - v) * (3 * F0) := by
      have : u ^ 3 - v ^ 3 = (u - v) * F := by dsimp [F]; ring
      rw [this, hF0]
    rw [gx] at s5
    have rn : (3 : ℤ) ^ M ∣ (3 : ℤ) ^ (12 * n + 1) * (D0r ^ (6 * n + 1) * D1r * F0 * (u - v)) := by
      convert s5 using 1
      rw [pow_succ]; ring
    have ms := int_pow_sub_dvd_of_pow_mul_dvd (by decide : Nat.Prime 3) rn
    have av : ¬ (3 : ℤ) ∣ D0r ^ (6 * n + 1) * D1r * F0 := by
      intro h
      rcases (Qg.1 (by decide : Nat.Prime 3)).dvd_or_dvd h with j9 | h3
      · rcases (Qg.1 (by decide : Nat.Prime 3)).dvd_or_dvd j9 with h1 | h2
        · exact cv (Qu (Qg.1 (by decide)) h1)
        · exact zr h2
      · exact zb h3
    have ii : (3 : ℤ) ^ (M - (12 * n + 1)) ∣ u - v :=
      intDvdCopP (by decide : Nat.Prime 3) av ms
    have ni     : (3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W =
        (3 : ℤ) ^ (2 * n) * D0q ^ n *
          (Q_pair * N0r ^ (2 * n + 1) * (D0r ^ (2 * n) * R_int) +
           (3 : ℤ) ^ (4 * n) * D0r ^ (2 * n + 1) * Q_int * (u - v)) := by
      have r1      : (((3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W : ℤ) : ℚ) =
          (((3 : ℤ) ^ (2 * n) * D0q ^ n *
            (Q_pair * N0r ^ (2 * n + 1) * (D0r ^ (2 * n) * R_int) +
             (3 : ℤ) ^ (4 * n) * D0r ^ (2 * n + 1) * Q_int * (u - v)) : ℤ) : ℚ) := by
        dsimp [u, v, B_int]
        push_cast
        rw [c20, c38, vz, wa, t8]
        push_cast
        have r3 : (Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z =
            (Q_pair : ℚ) * ((polyP n).eval z - (polyS (2 * n)).eval z * (polyQ n).eval z) +
            (polyQ n).eval z * ((Q_pair : ℚ) * (polyS (2 * n)).eval z - (P_pair : ℚ)) := by ring
        rw [r3, jq]
        dsimp [z]
        have t7 : (D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) =
            (D0r : ℚ) ^ (3 * n) * (N0r : ℚ) ^ (2 * n + 1) := by
          rw [ZH, ← Qi, show 4 * n + 1 + n = 3 * n + (2 * n + 1) by omega, Qi]
          rw [ZC, mul_div_assoc', div_mul_cancel₀ _ (Qy _ gs)]
        have gt : (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) = (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (6 * n) := by ring
        have nx : (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (4 * n) * (3 : ℚ) ^ (2 * n) = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) := by
          rw [← Qi, ← Qi, ← Qi]; congr 1; omega
        have x9 : (D0r : ℚ) ^ (3 * n) = (D0r : ℚ) ^ (2 * n) * (D0r : ℚ) ^ n := by rw [← Qi]; congr 1; omega
        have hD5 : (D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n = (D0r : ℚ) ^ (2 * n + 1) * (D0r : ℚ) ^ n * (D0r : ℚ) ^ (2 * n) := by
          rw [← Qi, ← Qi, ← Qi]; congr 1; omega
        calc (3 : ℚ) ^ (6 * n) * (D0r : ℚ) ^ (4 * n + 1) *
              ((3 : ℚ) ^ (2 * n) * ((D0r : ℚ) * (D0q : ℚ)) ^ n *
                ((Q_pair : ℚ) * (((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) * (polyR n).eval ((N0r : ℚ) / (D0r : ℚ))) +
                 (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) * ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ))))
            = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n * (Q_pair : ℚ) *
                ((D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1)) *
                (polyR n).eval ((N0r : ℚ) / (D0r : ℚ)) +
              (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n *
                ((D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n) * (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) *
                ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ)) := by rw [mul_pow]; ring
          _ = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n * (Q_pair : ℚ) *
                ((D0r : ℚ) ^ (2 * n) * (D0r : ℚ) ^ n * (N0r : ℚ) ^ (2 * n + 1)) *
                (polyR n).eval ((N0r : ℚ) / (D0r : ℚ)) +
              (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (4 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n *
                ((D0r : ℚ) ^ (2 * n + 1) * (D0r : ℚ) ^ n * (D0r : ℚ) ^ (2 * n)) *
                (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) *
                ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ)) := by
              rw [t7, x9, hD5, ← nx]
          _ = _ := by ring
      exact_mod_cast r1
    have ey : (3 : ℤ) ^ (M - (12 * n + 1)) ∣ (3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W := by
      rw [ni]
      apply Qf
      apply ZP
      · have d1 : M - (12 * n + 1) ≤ M := Nat.sub_le _ _
        exact Qq (Qf (Qv (ZB 3 d1) df) _) _
      · exact Qf ii _
    have ph : (3 : ℤ) ^ (M - (12 * n + 1) - 6 * n) ∣ D0r ^ (4 * n + 1) * W :=
      int_pow_sub_dvd_of_pow_mul_dvd (by decide : Nat.Prime 3) (by rw [← mul_assoc]; exact ey)
    have hg : M - (12 * n + 1) - 6 * n = M - (18 * n + 1) := by omega
    rw [hg] at ph
    have c04 : ¬ (3 : ℤ) ∣ D0r ^ (4 * n + 1) :=
      λ h ↦ cv (Qu (Qg.1 (by decide)) h)
    exact intDvdCopP (by decide : Nat.Prime 3) c04 ph
  ·
    simp only [oy, ↓reduceIte] at pg de ⊢
    have ho : ¬ (q : ℤ) ∣ (3 : ℤ) := by
      intro h
      have e3 : q ∣ 3 := by exact_mod_cast h
      have := (Zk (by decide : Nat.Prime 3) hq.ne_one).1 e3
      exact oy this.symm
    obtain ⟨A_int, t8, nw⟩ := eval_polyS_scaled_int_ne_three n hq oy ip pg yw
    set B_int : ℤ := (3 : ℤ) ^ (4 * n) * D0r ^ (2 * n)
    have hqB : ¬ (q : ℤ) ∣ B_int := by
      intro h
      rcases (Qg.1 hq).dvd_or_dvd h with h1 | h2
      · exact ho (Qu (Qg.1 hq) h1)
      · exact cv (Qu (Qg.1 hq) h2)
    set u := Q_pair * A_int
    set v := P_pair * B_int
    set F := u ^ 2 + u * v + v ^ 2
    have u2 : (q : ℤ) ∣ u - v := by
      have h1 : u - v = Q_pair * (A_int - B_int) - B_int * (P_pair - Q_pair) := by dsimp [u, v]; ring
      rw [h1]
      exact Zm (Qf nw _) (Qf de _)
    have hqF : ¬ (q : ℤ) ∣ F := by
      have gq : F = (u - v) ^ 2 + 3 * (u - v) * v + 3 * v ^ 2 := by dsimp [F]; ring
      intro e15
      have tx : (q : ℤ) ∣ (u - v) ^ 2 := Qv u2 (Zn _ (by decide))
      have hq2 : (q : ℤ) ∣ 3 * (u - v) * v := Qq (Qf u2 _) _
      have e16 : (q : ℤ) ∣ 3 * v ^ 2 := by
        have bh : 3 * v ^ 2 = F - (u - v) ^ 2 - 3 * (u - v) * v := by rw [gq]; ring
        rw [bh]; exact Zm (Zm e15 tx) hq2
      rcases (Qg.1 hq).dvd_or_dvd e16 with h3 | hv2
      · exact ho h3
      · have hqv : (q : ℤ) ∣ v := Qu (Qg.1 hq) hv2
        rcases (Qg.1 hq).dvd_or_dvd hqv with hP' | hB'
        · exact hP hP'
        · exact hqB hB'
    have fb       : D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) =
        Q_pair ^ 3 * N0r ^ (2 * n + 1) * (D0r ^ (6 * n) * D1r * U_int) -
        P_pair ^ 3 * N1r * ((3 : ℤ) ^ (12 * n) * D0r ^ (12 * n + 1)) := by
      have r1      : ((D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) : ℤ) : ℚ) =
          (((Q_pair ^ 3 * N0r ^ (2 * n + 1) * (D0r ^ (6 * n) * D1r * U_int) -
            P_pair ^ 3 * N1r * ((3 : ℤ) ^ (12 * n) * D0r ^ (12 * n + 1)) : ℤ) : ℚ)) := by
        dsimp [u, v, B_int]
        push_cast
        rw [t8, vx]
        have i8    : ((Q_pair : ℚ) * ((3 : ℚ) ^ (4 * n) * (D0r : ℚ) ^ (2 * n) * (polyS (2 * n)).eval z)) ^ 3 -
            ((P_pair : ℚ) * ((3 : ℚ) ^ (4 * n) * (D0r : ℚ) ^ (2 * n))) ^ 3 =
            (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n) *
              ((Q_pair : ℚ) ^ 3 * (((polyS (2 * n)).eval z) ^ 3 - (1 - z)) +
               ((Q_pair : ℚ) ^ 3 * (1 - z) - (P_pair : ℚ) ^ 3)) := by ring
        rw [i8, jo, qq]
        dsimp [z]
        have t7 : (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) =
            (D0r : ℚ) ^ (10 * n) * (N0r : ℚ) ^ (2 * n + 1) := by
          rw [ZH, ← Qi, show 6 * n + 1 + 6 * n = 10 * n + (2 * n + 1) by omega, Qi]
          rw [ZC, mul_div_assoc', div_mul_cancel₀ _ (Qy _ gs)]
        have zc : (D1r : ℚ) * ((N1r : ℚ) / (D1r : ℚ)) = (N1r : ℚ) := mul_div_cancel₀ _ wg
        calc (D0r : ℚ) ^ (6 * n + 1) * (D1r : ℚ) *
              ((3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n) * ((Q_pair : ℚ) ^ 3 * (((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) * (polyU n).eval ((N0r : ℚ) / (D0r : ℚ))) +
                -(P_pair : ℚ) ^ 3 * ((N1r : ℚ) / (D1r : ℚ))))
            = (3 : ℚ) ^ (12 * n) * (D1r : ℚ) * (Q_pair : ℚ) ^ 3 *
                ((D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1)) *
                (polyU n).eval ((N0r : ℚ) / (D0r : ℚ)) -
              (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * (P_pair : ℚ) ^ 3 *
                ((D1r : ℚ) * ((N1r : ℚ) / (D1r : ℚ))) := by ring
          _ = (3 : ℚ) ^ (12 * n) * (D1r : ℚ) * (Q_pair : ℚ) ^ 3 *
                ((D0r : ℚ) ^ (10 * n) * (N0r : ℚ) ^ (2 * n + 1)) *
                (polyU n).eval ((N0r : ℚ) / (D0r : ℚ)) -
              (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * (P_pair : ℚ) ^ 3 * (N1r : ℚ) := by
              rw [t7, zc]
          _ = _ := by
              have q8 : (D0r : ℚ) ^ (10 * n) = (D0r : ℚ) ^ (6 * n) * (D0r : ℚ) ^ (4 * n) := by rw [← Qi]; congr 1; omega
              have j9 : (D0r : ℚ) ^ (12 * n + 1) = (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) := by rw [← Qi]; congr 1; omega
              rw [q8, j9]; ring
      exact_mod_cast r1
    have s5 : (q : ℤ) ^ M ∣ D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) := by
      rw [fb]
      exact Zm (Qq (Qf df _) _)
        (Qq (Qf pp _) _)
    have gx : u ^ 3 - v ^ 3 = (u - v) * F := by dsimp [F]; ring
    rw [gx] at s5
    have av : ¬ (q : ℤ) ∣ D0r ^ (6 * n + 1) * D1r * F := by
      intro h
      rcases (Qg.1 hq).dvd_or_dvd h with j9 | h3
      · rcases (Qg.1 hq).dvd_or_dvd j9 with h1 | h2
        · exact cv (Qu (Qg.1 hq) h1)
        · exact zr h2
      · exact hqF h3
    have ii : (q : ℤ) ^ M ∣ u - v :=
      intDvdCopP hq av (by convert s5 using 1; ring)
    have ni     : (3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W =
        (3 : ℤ) ^ (2 * n) * D0q ^ n *
          (Q_pair * N0r ^ (2 * n + 1) * (D0r ^ (2 * n) * R_int) +
           D0r ^ (2 * n + 1) * Q_int * (u - v)) := by
      have r1      : (((3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W : ℤ) : ℚ) =
          (((3 : ℤ) ^ (2 * n) * D0q ^ n *
            (Q_pair * N0r ^ (2 * n + 1) * (D0r ^ (2 * n) * R_int) +
             D0r ^ (2 * n + 1) * Q_int * (u - v)) : ℤ) : ℚ) := by
        dsimp [u, v, B_int]
        push_cast
        rw [c20, c38, vz, wa, t8]
        push_cast
        have r3 : (Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z =
            (Q_pair : ℚ) * ((polyP n).eval z - (polyS (2 * n)).eval z * (polyQ n).eval z) +
            (polyQ n).eval z * ((Q_pair : ℚ) * (polyS (2 * n)).eval z - (P_pair : ℚ)) := by ring
        rw [r3, jq]
        dsimp [z]
        have t7 : (D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) =
            (D0r : ℚ) ^ (3 * n) * (N0r : ℚ) ^ (2 * n + 1) := by
          rw [ZH, ← Qi, show 4 * n + 1 + n = 3 * n + (2 * n + 1) by omega, Qi]
          rw [ZC, mul_div_assoc', div_mul_cancel₀ _ (Qy _ gs)]
        have gt : (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) = (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (6 * n) := by ring
        have nx : (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (4 * n) * (3 : ℚ) ^ (2 * n) = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) := by
          rw [← Qi, ← Qi, ← Qi]; congr 1; omega
        have x9 : (D0r : ℚ) ^ (3 * n) = (D0r : ℚ) ^ (2 * n) * (D0r : ℚ) ^ n := by rw [← Qi]; congr 1; omega
        have hD5 : (D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n = (D0r : ℚ) ^ (2 * n + 1) * (D0r : ℚ) ^ n * (D0r : ℚ) ^ (2 * n) := by
          rw [← Qi, ← Qi, ← Qi]; congr 1; omega
        calc (3 : ℚ) ^ (6 * n) * (D0r : ℚ) ^ (4 * n + 1) *
              ((3 : ℚ) ^ (2 * n) * ((D0r : ℚ) * (D0q : ℚ)) ^ n *
                ((Q_pair : ℚ) * (((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) * (polyR n).eval ((N0r : ℚ) / (D0r : ℚ))) +
                 (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) * ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ))))
            = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n * (Q_pair : ℚ) *
                ((D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1)) *
                (polyR n).eval ((N0r : ℚ) / (D0r : ℚ)) +
              (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n *
                ((D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n) * (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) *
                ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ)) := by rw [mul_pow]; ring
          _ = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n * (Q_pair : ℚ) *
                ((D0r : ℚ) ^ (2 * n) * (D0r : ℚ) ^ n * (N0r : ℚ) ^ (2 * n + 1)) *
                (polyR n).eval ((N0r : ℚ) / (D0r : ℚ)) +
              (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (4 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n *
                ((D0r : ℚ) ^ (2 * n + 1) * (D0r : ℚ) ^ n * (D0r : ℚ) ^ (2 * n)) *
                (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) *
                ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ)) := by
              rw [t7, x9, hD5, ← nx]
          _ = _ := by ring
      exact_mod_cast r1
    have ey : (q : ℤ) ^ M ∣ (3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W := by
      rw [ni]
      apply Qf
      exact ZP (Qq (Qf df _) _)
        (Qf ii _)
    have c03 : ¬ (q : ℤ) ∣ (3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) := by
      intro h
      rcases (Qg.1 hq).dvd_or_dvd h with h1 | h2
      · exact ho (Qu (Qg.1 hq) h1)
      · exact cv (Qu (Qg.1 hq) h2)
    exact intDvdCopP hq c03 ey
lemma arch_bound_W_trivial {n : ℕ} (hn : 1 ≤ n) {N0 D0 P_pair Q_pair W : ℤ}
    (du : D0 ≠ 0) {H0 PQ_bd : ℚ}
    (hH0 : 0 ≤ H0) (ce : 0 ≤ PQ_bd)
    (px : |(N0 : ℚ)| ≤ H0) (q6 : |(D0 : ℚ)| ≤ H0)
    (hP : |(P_pair : ℚ)| ≤ PQ_bd) (hQ : |(Q_pair : ℚ)| ≤ PQ_bd)
    (hW : (W : ℚ) = (3 : ℚ) ^ (2 * n) * (D0 : ℚ) ^ n *
      ((Q_pair : ℚ) * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ)) -
       (P_pair : ℚ) * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))) :
    |(W : ℚ)| ≤ (1024 : ℚ) ^ n * H0 ^ n * PQ_bd := by
  have a14 := abs_homog_eval_le (natDegree_polyP_le n) (by positivity)
    (λ k ↦ abs_coeff_polyP_le n k hn) du px q6
  have jp := abs_homog_eval_le (natDegree_polyQ_le n) (by positivity)
    (λ k ↦ abs_coeff_polyQ_le n k hn) du px q6
  have bh : (W : ℚ) = (3 : ℚ) ^ (2 * n) *
      ((Q_pair : ℚ) * ((D0 : ℚ) ^ n * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ))) -
       (P_pair : ℚ) * ((D0 : ℚ) ^ n * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))) := by
    rw [hW]; ring
  have e89  : 2 * ((n + 1 : ℕ) : ℚ) * (9 : ℚ) ^ n * (16 : ℚ) ^ n ≤ (1024 : ℚ) ^ n := by
    have e3   : 2 * (n + 1) ≤ 4 ^ n := by
      clear hW bh a14 jp
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => decide
        | succ r =>
          have b6 := ih (by omega)
          have h4 : 4 ^ (r + 2) = 4 * 4 ^ (r + 1) := by rw [pow_succ]; ring
          nlinarith
    have hq : 2 * ((n + 1 : ℕ) : ℚ) ≤ (4 : ℚ) ^ n := by exact_mod_cast e3
    calc 2 * ((n + 1 : ℕ) : ℚ) * (9 : ℚ) ^ n * (16 : ℚ) ^ n
        ≤ (4 : ℚ) ^ n * (9 : ℚ) ^ n * (16 : ℚ) ^ n := by gcongr
      _ = (576 : ℚ) ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ (1024 : ℚ) ^ n := by gcongr; norm_num
  rw [bh, abs_mul]
  have gt : |(3 : ℚ) ^ (2 * n)| = (9 : ℚ) ^ n := by
    rw [Q2 (by positivity), Z2]; norm_num
  rw [gt]
  have e4   : |(Q_pair : ℚ) * ((D0 : ℚ) ^ n * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ))) -
      (P_pair : ℚ) * ((D0 : ℚ) ^ n * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))| ≤
      2 * (((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n * H0 ^ n) * PQ_bd := by
    calc _ ≤ |(Q_pair : ℚ) * ((D0 : ℚ) ^ n * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ)))| +
             |(P_pair : ℚ) * ((D0 : ℚ) ^ n * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))| := XE _ _
      _ = |(Q_pair : ℚ)| * |(D0 : ℚ) ^ n * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ))| +
          |(P_pair : ℚ)| * |(D0 : ℚ) ^ n * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ))| := by
            rw [abs_mul (Q_pair : ℚ), abs_mul (P_pair : ℚ)]
      _ ≤ PQ_bd * (((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n * H0 ^ n) +
          PQ_bd * (((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n * H0 ^ n) :=
            Zj         (Qh         hQ a14 (Qp         _) ce)
              (Qh hP jp (Qp _) ce)
      _ = 2 * (((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n * H0 ^ n) * PQ_bd := by ring
  calc (9 : ℚ) ^ n * |(Q_pair : ℚ) * ((D0 : ℚ) ^ n * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ))) -
        (P_pair : ℚ) * ((D0 : ℚ) ^ n * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))|
      ≤ (9 : ℚ) ^ n * (2 * (((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n * H0 ^ n) * PQ_bd) :=
        Qb e4 (by positivity)
    _ = (2 * ((n + 1 : ℕ) : ℚ) * (9 : ℚ) ^ n * (16 : ℚ) ^ n) * H0 ^ n * PQ_bd := by ring
    _ ≤ (1024 : ℚ) ^ n * H0 ^ n * PQ_bd :=
        Qa (Qa e89 (by positivity)) ce
lemma arch_bound_W_small_z {n : ℕ} (hn : 1 ≤ n) {N0 D0 N1 D1 P_pair Q_pair W : ℤ}
    (du : D0 ≠ 0) (dt : D1 ≠ 0)
    (d45 : 0 < P_pair) (d43 : 0 < Q_pair)
    {H0 PQ_bd : ℚ} (hH0 : 0 ≤ H0) (ce : 0 ≤ PQ_bd)
    (q6 : |(D0 : ℚ)| ≤ H0)
    (g44 : (P_pair : ℚ) ≤ PQ_bd) (d44 : (Q_pair : ℚ) ≤ PQ_bd)
    (wb : (Q_pair : ℚ) ≤ 2 * (P_pair : ℚ))
    (jw : |(N0 : ℚ) / (D0 : ℚ)| ≤ 1 / 4)
    (qq   : (Q_pair : ℚ) ^ 3 * (1 - (N0 : ℚ) / (D0 : ℚ)) - (P_pair : ℚ) ^ 3 =
      -(P_pair : ℚ) ^ 3 * ((N1 : ℚ) / (D1 : ℚ)))
    (hW : (W : ℚ) = (3 : ℚ) ^ (2 * n) * (D0 : ℚ) ^ n *
      ((Q_pair : ℚ) * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ)) -
       (P_pair : ℚ) * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))) :
    |(W : ℚ)| ≤ (1000000 : ℚ) ^ n * H0 ^ n * PQ_bd *
      max (|(N0 : ℚ) / (D0 : ℚ)| ^ (2 * n + 1)) (|(N1 : ℚ) / (D1 : ℚ)|) := by
  set z : ℚ := (N0 : ℚ) / (D0 : ℚ)
  set z1 : ℚ := (N1 : ℚ) / (D1 : ℚ)
  set α : ℚ := (polyS (2 * n)).eval z
  have g22 : (2 / 3 : ℚ) ≤ α := polyS_eval_ge_two_thirds (2 * n) jw
  have nn : (0 : ℚ) < (P_pair : ℚ) := by exact_mod_cast d45
  have cc : (0 : ℚ) < (Q_pair : ℚ) := by exact_mod_cast d43
  have a18 : (P_pair : ℚ) ^ 2 ≤ ((Q_pair : ℚ) * α) ^ 2 + ((Q_pair : ℚ) * α) * (P_pair : ℚ) + (P_pair : ℚ) ^ 2 := by
    have h1 : 0 ≤ ((Q_pair : ℚ) * α) ^ 2 := by positivity
    have h2 : 0 ≤ ((Q_pair : ℚ) * α) * (P_pair : ℚ) := by positivity
    linarith
  have jo : α ^ 3 - (1 - z) = z ^ (2 * n + 1) * (polyU n).eval z := by
    have h := congrArg (Polynomial.eval z) (polyS_cube_sub_eq n hn)
    simpa [eval_sub, eval_pow, eval_one, eval_X, eval_mul] using h
  have jq : (polyP n).eval z - α * (polyQ n).eval z = z ^ (2 * n + 1) * (polyR n).eval z := by
    have h := congrArg (Polynomial.eval z) (polyP_sub_SQ_eq n hn)
    simpa [eval_sub, eval_mul, eval_pow, eval_X] using h
  have fg : |z| ≤ 1 := Qc jw (by norm_num)
  have d40 : |(polyU n).eval z| ≤ (128 : ℚ) ^ n := abs_eval_polyU_le n hn fg
  have d42 : |(polyR n).eval z| ≤ (128 : ℚ) ^ n := abs_eval_polyR_le n hn fg
  have jp : |(polyQ n).eval z| ≤ (32 : ℚ) ^ n := by
    have h := abs_eval_le_of_coeff_bound (natDegree_polyQ_le n) (by positivity)
      (λ k ↦ abs_coeff_polyQ_le n k hn) fg
    have e3 : n + 1 ≤ 2 ^ n := X8
    have hq : ((n + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ n := by exact_mod_cast e3
    calc |(polyQ n).eval z| ≤ ((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n := h
      _ ≤ (2 : ℚ) ^ n * (16 : ℚ) ^ n := by gcongr
      _ = (32 : ℚ) ^ n := by rw [← mul_pow]; norm_num
  set M := max (|z| ^ (2 * n + 1)) |z1|
  have hM0 : 0 ≤ M := Qc (Qp _) (Qk _ _)
  have d27   : ((Q_pair : ℚ) * α) ^ 3 - (P_pair : ℚ) ^ 3 =
      (Q_pair : ℚ) ^ 3 * (z ^ (2 * n + 1) * (polyU n).eval z) - (P_pair : ℚ) ^ 3 * z1 := by
    calc ((Q_pair : ℚ) * α) ^ 3 - (P_pair : ℚ) ^ 3
        = (Q_pair : ℚ) ^ 3 * (α ^ 3 - (1 - z)) + ((Q_pair : ℚ) ^ 3 * (1 - z) - (P_pair : ℚ) ^ 3) := by ring
      _ = (Q_pair : ℚ) ^ 3 * (z ^ (2 * n + 1) * (polyU n).eval z) + -(P_pair : ℚ) ^ 3 * z1 := by
          rw [jo, qq]
      _ = _ := by ring
  have e64  : |(Q_pair : ℚ) * α - (P_pair : ℚ)| ≤ 9 * (128 : ℚ) ^ n * PQ_bd * M := by
    have ex : ((Q_pair : ℚ) * α) ^ 3 - (P_pair : ℚ) ^ 3 =
        ((Q_pair : ℚ) * α - (P_pair : ℚ)) * (((Q_pair : ℚ) * α) ^ 2 + ((Q_pair : ℚ) * α) * (P_pair : ℚ) + (P_pair : ℚ) ^ 2) := by
      ring
    have d52 : 0 < ((Q_pair : ℚ) * α) ^ 2 + ((Q_pair : ℚ) * α) * (P_pair : ℚ) + (P_pair : ℚ) ^ 2 :=
      Zp (by positivity) a18
    have e23  : |((Q_pair : ℚ) * α) ^ 3 - (P_pair : ℚ) ^ 3| ≤
        (P_pair : ℚ) ^ 2 * (9 * (128 : ℚ) ^ n * PQ_bd * M) := by
      rw [d27]
      have hQ3 : (Q_pair : ℚ) ^ 3 ≤ 8 * (P_pair : ℚ) ^ 3 := by
        have h1 : (Q_pair : ℚ) ^ 3 ≤ (2 * (P_pair : ℚ)) ^ 3 := pow_le_pow_left₀ cc.le wb 3
        linarith
      have w6  : |(Q_pair : ℚ) ^ 3 * (z ^ (2 * n + 1) * (polyU n).eval z)| ≤
          8 * (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, Q4 cc]
        have ff : |z| ^ (2 * n + 1) ≤ M := Ql _ _
        calc (Q_pair : ℚ) ^ 3 * (|z| ^ (2 * n + 1) * |(polyU n).eval z|)
            ≤ (8 * (P_pair : ℚ) ^ 3) * (M * (128 : ℚ) ^ n) :=
              Qh hQ3 (Qh ff d40 (Qp _) hM0) (by positivity) (by positivity)
          _ = 8 * (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) := by ring
      have q7  : |(P_pair : ℚ) ^ 3 * z1| ≤ (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) := by
        rw [abs_mul, Q4 (Zs nn 3)]
        have e90 : (1 : ℚ) ≤ (128 : ℚ) ^ n := one_le_pow₀ (by norm_num)
        calc (P_pair : ℚ) ^ 3 * |z1| ≤ (P_pair : ℚ) ^ 3 * (1 * M) := by
              rw [one_mul]; exact Qb (Qk _ _) (by positivity)
          _ ≤ (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) := by gcongr
      calc |(Q_pair : ℚ) ^ 3 * (z ^ (2 * n + 1) * (polyU n).eval z) - (P_pair : ℚ) ^ 3 * z1|
          ≤ |(Q_pair : ℚ) ^ 3 * (z ^ (2 * n + 1) * (polyU n).eval z)| + |(P_pair : ℚ) ^ 3 * z1| := XE _ _
        _ ≤ 8 * (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) + (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) := Zj w6 q7
        _ = (P_pair : ℚ) ^ 2 * (9 * (128 : ℚ) ^ n * (P_pair : ℚ) * M) := by ring
        _ ≤ (P_pair : ℚ) ^ 2 * (9 * (128 : ℚ) ^ n * PQ_bd * M) := by gcongr
    have e98     : |(Q_pair : ℚ) * α - (P_pair : ℚ)| * (P_pair : ℚ) ^ 2 ≤
        (P_pair : ℚ) ^ 2 * (9 * (128 : ℚ) ^ n * PQ_bd * M) := by
      calc |(Q_pair : ℚ) * α - (P_pair : ℚ)| * (P_pair : ℚ) ^ 2
          ≤ |(Q_pair : ℚ) * α - (P_pair : ℚ)| *
            (((Q_pair : ℚ) * α) ^ 2 + ((Q_pair : ℚ) * α) * (P_pair : ℚ) + (P_pair : ℚ) ^ 2) :=
            Qb a18 (Qp _)
        _ = |((Q_pair : ℚ) * α) ^ 3 - (P_pair : ℚ) ^ 3| := by
            rw [ex, abs_mul, Q4 d52]
        _ ≤ (P_pair : ℚ) ^ 2 * (9 * (128 : ℚ) ^ n * PQ_bd * M) := e23
    have f82 : (0 : ℚ) < (P_pair : ℚ) ^ 2 := by positivity
    nlinarith
  have r3 : (Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z =
      (Q_pair : ℚ) * (z ^ (2 * n + 1) * (polyR n).eval z) +
      (polyQ n).eval z * ((Q_pair : ℚ) * α - (P_pair : ℚ)) := by
    rw [← jq]; ring
  have b79    : |(Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z| ≤
      10 * (4096 : ℚ) ^ n * PQ_bd * M := by
    rw [r3]
    have w6  : |(Q_pair : ℚ) * (z ^ (2 * n + 1) * (polyR n).eval z)| ≤
        (128 : ℚ) ^ n * PQ_bd * M := by
      rw [abs_mul, abs_mul, abs_pow, Q4 cc]
      have ff : |z| ^ (2 * n + 1) ≤ M := Ql _ _
      calc (Q_pair : ℚ) * (|z| ^ (2 * n + 1) * |(polyR n).eval z|)
          ≤ PQ_bd * (M * (128 : ℚ) ^ n) :=
            Qh d44 (Qh ff d42 (Qp _) hM0) (by positivity) ce
        _ = (128 : ℚ) ^ n * PQ_bd * M := by ring
    have q7  : |(polyQ n).eval z * ((Q_pair : ℚ) * α - (P_pair : ℚ))| ≤
        9 * (4096 : ℚ) ^ n * PQ_bd * M := by
      rw [abs_mul]
      calc |(polyQ n).eval z| * |(Q_pair : ℚ) * α - (P_pair : ℚ)|
          ≤ (32 : ℚ) ^ n * (9 * (128 : ℚ) ^ n * PQ_bd * M) :=
            Qh jp e64 (Qp _) (by positivity)
        _ = 9 * ((32 : ℚ) * 128) ^ n * PQ_bd * M := by rw [mul_pow]; ring
        _ = 9 * (4096 : ℚ) ^ n * PQ_bd * M := by norm_num
    have e92 : (128 : ℚ) ^ n ≤ (4096 : ℚ) ^ n := by gcongr; norm_num
    calc |(Q_pair : ℚ) * (z ^ (2 * n + 1) * (polyR n).eval z) +
          (polyQ n).eval z * ((Q_pair : ℚ) * α - (P_pair : ℚ))|
        ≤ |(Q_pair : ℚ) * (z ^ (2 * n + 1) * (polyR n).eval z)| +
          |(polyQ n).eval z * ((Q_pair : ℚ) * α - (P_pair : ℚ))| := Z5 _ _
      _ ≤ (128 : ℚ) ^ n * PQ_bd * M + 9 * (4096 : ℚ) ^ n * PQ_bd * M := Zj w6 q7
      _ ≤ (4096 : ℚ) ^ n * PQ_bd * M + 9 * (4096 : ℚ) ^ n * PQ_bd * M := by gcongr
      _ = 10 * (4096 : ℚ) ^ n * PQ_bd * M := by ring
  rw [hW, abs_mul, abs_mul, abs_pow, abs_pow, Q4 (by norm_num : (0 : ℚ) < 3)]
  have gt : (3 : ℚ) ^ (2 * n) = (9 : ℚ) ^ n := by rw [Z2]; norm_num
  rw [gt]
  have t7 : |(D0 : ℚ)| ^ n ≤ H0 ^ n := pow_le_pow_left₀ (Qp _) q6 n
  have bv     : 10 * (9 : ℚ) ^ n * (4096 : ℚ) ^ n ≤ (1000000 : ℚ) ^ n := by
    have q8 : (10 : ℚ) ≤ (10 : ℚ) ^ n := le_self_pow₀ (by norm_num) (by omega)
    calc 10 * (9 : ℚ) ^ n * (4096 : ℚ) ^ n
        ≤ (10 : ℚ) ^ n * (9 : ℚ) ^ n * (4096 : ℚ) ^ n := by gcongr
      _ = (368640 : ℚ) ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ (1000000 : ℚ) ^ n := by gcongr; norm_num
  calc (9 : ℚ) ^ n * |(D0 : ℚ)| ^ n * |(Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z|
      ≤ (9 : ℚ) ^ n * H0 ^ n * (10 * (4096 : ℚ) ^ n * PQ_bd * M) :=
        Qh (Qb t7 (by positivity)) b79 (Qp _) (by positivity)
    _ = (10 * (9 : ℚ) ^ n * (4096 : ℚ) ^ n) * H0 ^ n * PQ_bd * M := by ring
    _ ≤ (1000000 : ℚ) ^ n * H0 ^ n * PQ_bd * M := by gcongr
lemma extract_subseq_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ a : α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, f (φ k) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have aq : ∀ N : ℕ, ∃ n ≥ N, f n = a := by
    intro N
    by_contra h
    push Not at h
    have e4 : f ⁻¹' {a} ⊆ Set.Iio N := by
      intro n hn
      by_contra d0
      exact h n (not_lt.1 d0) hn
    exact (Set.infinite_coe_iff.1 ha) ((Set.finite_Iio N).subset e4)
  let step : ℕ → ℕ := λ n ↦ Classical.choose (aq (n + 1))
  have ec : ∀ n, n + 1 ≤ step n := λ n ↦ (Qd (aq (n + 1))).1
  have kd : ∀ n, f (step n) = a := λ n ↦ (Qd (aq (n + 1))).2
  let φ : ℕ → ℕ := Nat.rec (step 0) (λ _ prev ↦ step prev)
  refine ⟨a, φ, strictMono_nat_of_lt_succ (λ k ↦ ?_), λ k ↦ ?_⟩
  · change φ k < step (φ k)
    have := ec (φ k)
    omega
  · cases k with
    | zero => exact kd 0
    | succ k => exact kd (φ k)
lemma nat_prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {q : ℕ}
    (hq : q.Prime) (h : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd (QG Nat.zero_lt_one h) (by have := hq.two_le; omega)
  | @insert a s ha ih =>
    rw [ZM ha] at h
    rcases hq.dvd_mul.1 h with h1 | h2
    · exact ⟨a, Zh a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, QC hi, hid⟩
lemma nat_coprime_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {a : ℕ}
    (h : ∀ i ∈ s, Nat.Coprime a (f i)) : Nat.Coprime a (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [ZM hb]
    exact (h b (Zh b s)).mul_right (ih λ i hi ↦ h i (QC hi))
lemma nat_finset_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {n : ℕ}
    (f3 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (o3 : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [ZM ha]
    have c02 : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      nat_coprime_finset_prod λ i hi ↦
        f3 a (Zh a s) i (QC hi) (λ h ↦ ha (h ▸ hi))
    exact c02.mul_dvd_of_dvd_of_dvd (o3 a (Zh a s))
      (ih (λ i hi j hj hij ↦ f3 i (QC hi) j (QC hj) hij)
          (λ i hi ↦ o3 i (QC hi)))
lemma nat_prod_factorization_eq_of_subset {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (e4 : ∀ p, p.Prime → p ∣ m → p ∈ S) :
    m = ∏ p ∈ S, p ^ (m.factorization p) := by
  have ex := Nat.factorization_prod_pow_eq_self hm.ne'
  have c73 : m.factorization.support ⊆ S := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact e4 p hp.1 hp.2.1
  conv_lhs => rw [← ex]; rw [Finsupp.prod]
  exact Finset.prod_subset c73 (f := λ p ↦ p ^ (m.factorization p)) (λ p _ hp ↦ by
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.1 hp
    rw [h0, pow_zero])
lemma cube_decomp_of_isSUnit {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {m : ℕ} (hm : IsSUnit S m) :
    ∃ r t : ℕ, IsSUnit S r ∧ IsSUnit S t ∧ m = r * t ^ 3 ∧ r ≤ ∏ p ∈ S, p ^ 2 := by
  let r : ℕ := ∏ p ∈ S, p ^ (m.factorization p % 3)
  let t : ℕ := ∏ p ∈ S, p ^ (m.factorization p / 3)
  have b41 : 0 < r := ZY (λ p hp ↦ Zs (hS p hp).pos _)
  have b27 : 0 < t := ZY (λ p hp ↦ Zs (hS p hp).pos _)
  have c76 : IsSUnit S r := by
    refine ⟨b41, λ q hq o3 ↦ ?_⟩
    obtain ⟨p, tz, bl⟩ := nat_prime_dvd_finset_prod hq o3
    have p4 := hq.dvd_of_dvd_pow bl
    rcases (hS p tz).eq_one_or_self_of_dvd q p4 with h1 | b2
    · exact absurd h1 hq.ne_one
    · rw [b2]; exact tz
  have c71 : IsSUnit S t := by
    refine ⟨b27, λ q hq o3 ↦ ?_⟩
    obtain ⟨p, tz, bl⟩ := nat_prime_dvd_finset_prod hq o3
    have p4 := hq.dvd_of_dvd_pow bl
    rcases (hS p tz).eq_one_or_self_of_dvd q p4 with h1 | b2
    · exact absurd h1 hq.ne_one
    · rw [b2]; exact tz
  have b3 : m = r * t ^ 3 := by
    have a61 : m = ∏ p ∈ S, p ^ (m.factorization p) :=
      nat_prod_factorization_eq_of_subset hm.1 hm.2
    conv_lhs => rw [a61]
    dsimp [r, t]
    rw [← Finset.prod_pow, ← Xj]
    apply XG rfl
    intro p _
    rw [← Z2, ← Qi, Zd (m.factorization p / 3) 3, Nat.mod_add_div]
  have qs : r ≤ ∏ p ∈ S, p ^ 2 := by
    dsimp [r]
    apply Finset.prod_le_prod'
    intro p hp
    exact QX (hS p hp).pos (by omega)
  exact ⟨r, t, c76, c71, b3, qs⟩
lemma log_nat_eq_sum_factorization {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (e4 : ∀ p, p.Prime → p ∣ m → p ∈ S) (hS : ∀ p ∈ S, p.Prime) :
    Real.log (m : ℝ) = ∑ p ∈ S, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have k8 := nat_prod_factorization_eq_of_subset hm e4
  have g9 : (m : ℝ) = ∏ p ∈ S, ((p : ℝ) ^ (m.factorization p)) := by
    conv_lhs => rw [k8]
    push_cast
    rfl
  rw [g9, Real.log_prod (λ p hp ↦ Qy _ (by exact_mod_cast (hS p hp).ne_zero))]
  apply QH rfl
  intro p _
  exact Real.log_pow (p : ℝ) (m.factorization p)
lemma int_eq_pow_mul_coprime (q : ℕ) (hq : q.Prime) (x : ℤ) (hx : x ≠ 0) :
    ∃ xr : ℤ, x = (q : ℤ) ^ (x.natAbs.factorization q) * xr ∧ ¬ (q : ℤ) ∣ xr ∧ xr ≠ 0 := by
  set v := x.natAbs.factorization q
  have yj : q ^ v ∣ x.natAbs := Nat.ordProj_dvd x.natAbs q
  have o3 : (q : ℤ) ^ v ∣ x :=
    Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using yj : ((q : ℤ) ^ v).natAbs ∣ x.natAbs)
  obtain ⟨xr, hxr⟩ := o3
  have b10 : xr ≠ 0 := λ h ↦ hx (by rw [hxr, h, mul_zero])
  have a54 : ¬ (q : ℤ) ∣ xr := by
    intro e13
    have qy : (q : ℤ) ^ (v + 1) ∣ x := by
      rw [hxr, pow_succ]
      exact ZT _ e13
    have ty : q ^ (v + 1) ∣ x.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 qy
      simpa [Int.natAbs_pow] using this
    have d1 := (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hx)).1 ty
    omega
  exact ⟨xr, hxr, a54, b10⟩
lemma sunit3_log_contradiction {S1 : Finset ℕ} (b7 : ∀ p ∈ S1, p.Prime)
    (p0 : 3 ∈ S1) {T_fin : Finset S1}
    {H0_v H1_v : ℕ} (py : 2 ≤ H0_v) (r4 : 2 ≤ H1_v)
    (s7 : Real.log (10 ^ 20 : ℝ) ≤ Real.log (H0_v : ℝ) / 10)
    {N0 D0 N1 D1 P_pair Q_pair W : ℤ}
    (j3 : D0 ≠ 0) (s6 : D1 ≠ 0) (cg : N0 ≠ 0) (cf : N1 ≠ 0)
    (cd : 0 < P_pair) (z9 : 0 < Q_pair) (jn : W ≠ 0)
    {PQ_bd : ℚ} (q5 : (0 : ℝ) < (PQ_bd : ℝ))
    (ay : (P_pair : ℚ) ≤ PQ_bd) (ax : (Q_pair : ℚ) ≤ PQ_bd)
    (io : (PQ_bd : ℝ) ^ 3 ≤ (H0_v : ℝ) * (H1_v : ℝ))
    (np : |(N0 : ℚ)| ≤ (H0_v : ℚ)) (q6 : |(D0 : ℚ)| ≤ (H0_v : ℚ))
    (z4      : (Q_pair : ℚ) ^ 3 * (1 - (N0 : ℚ) / (D0 : ℚ)) - (P_pair : ℚ) ^ 3 =
      -(P_pair : ℚ) ^ 3 * ((N1 : ℚ) / (D1 : ℚ)))
    {n_base n' : ℕ} (ic : 50 ≤ n_base) (fu : n_base ≤ n') (kz : n' ≤ n_base + 1)
    (er : Real.log (H1_v : ℝ) ≤ (2 * (n_base : ℝ) + 2) * Real.log (H0_v : ℝ))
    (es : (2 * (n_base : ℝ)) * Real.log (H0_v : ℝ) ≤ Real.log (H1_v : ℝ))
    (dd    : (W : ℚ) = (3 : ℚ) ^ (2 * n') * (D0 : ℚ) ^ n' *
      ((Q_pair : ℚ) * (polyP n').eval ((N0 : ℚ) / (D0 : ℚ)) -
       (P_pair : ℚ) * (polyQ n').eval ((N0 : ℚ) / (D0 : ℚ))))
    {e0 e1 : S1 → ℕ} {lam_star : Option S1 → ℝ}
    (ap : ∀ v, 0 ≤ lam_star v)
    (o6 : ∑ v : Option S1, lam_star v = 1)
    (nm : T_fin = Finset.univ.filter (λ p ↦ 0 < lam_star (some p)))
    (yn       : ∀ p ∈ T_fin,
      (lam_star (some p) - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H0_v : ℝ) ≤
        (e0 p : ℝ) * Real.log (p.1 : ℝ) ∧
      (lam_star (some p) - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H1_v : ℝ) ≤
        (e1 p : ℝ) * Real.log (p.1 : ℝ))
    (oj          : 0 < lam_star none →
      |(N0 : ℚ) / (D0 : ℚ)| ≤ 1 / 4 ∧ |(N1 : ℚ) / (D1 : ℚ)| ≤ 1 / 4 ∧
      (H0_v : ℝ) / 2 ≤ (D0.natAbs : ℝ) ∧ (H1_v : ℝ) / 2 ≤ (D1.natAbs : ℝ) ∧
      (lam_star none - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H0_v : ℝ) ≤
        Real.log (H0_v : ℝ) - Real.log (N0.natAbs : ℝ) ∧
      (lam_star none - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H1_v : ℝ) ≤
        Real.log (H1_v : ℝ) - Real.log (N1.natAbs : ℝ))
    (bt        : ∀ p ∈ T_fin, (p.1 : ℤ) ^
      (if p.1 = 3 then min ((2 * n' + 1) * e0 p) (e1 p) - (18 * n' + 1)
       else min ((2 * n' + 1) * e0 p) (e1 p)) ∣ W) : False := by
  let s_card : ℕ := Fintype.card (Option S1)
  have tr : 0 < s_card := XL
  let δ : ℝ := 1 / (100 * (s_card : ℝ))
  have y8 : 0 < δ := by dsimp [δ]; positivity
  have ma : 50 ≤ n' := Qc ic fu
  have z6 : 1 ≤ n' := by omega
  have za : (0 : ℝ) < (H0_v : ℝ) := by exact_mod_cast (show 0 < H0_v by omega)
  have yz : (0 : ℝ) < (H1_v : ℝ) := by exact_mod_cast (show 0 < H1_v by omega)
  have m9 : 0 < Real.log (H0_v : ℝ) := Zo (by exact_mod_cast (show 1 < H0_v by omega))
  have ur : 0 < Real.log (H1_v : ℝ) := Zo (by exact_mod_cast (show 1 < H1_v by omega))
  let M_exp : S1 → ℕ := λ p ↦
    if p.1 = 3 then min ((2 * n' + 1) * e0 p) (e1 p) - (18 * n' + 1)
    else min ((2 * n' + 1) * e0 p) (e1 p)
  have of          : (∏ p ∈ T_fin, p.1 ^ (M_exp p)) ∣ W.natAbs := by
    apply nat_finset_prod_dvd_of_coprime
    · intro p _ q _ d5
      exact ((ZK (b7 p.1 p.2) (b7 q.1 q.2)).2
        (λ h ↦ d5 (Subtype.ext h))).pow _ _
    · intro p hp
      have h1 : (p.1 : ℤ) ^ (M_exp p) ∣ W := bt p hp
      have h2 := Int.natAbs_dvd_natAbs.2 h1
      simpa [Int.natAbs_pow] using h2
  have qw : ((∏ p ∈ T_fin, p.1 ^ (M_exp p) : ℕ) : ℝ) ≤ (W.natAbs : ℝ) := by
    exact_mod_cast QG (Int.natAbs_pos.2 jn) of
  have mi : ∑ p ∈ T_fin, (M_exp p : ℝ) * Real.log (p.1 : ℝ) ≤ Real.log (W.natAbs : ℝ) := by
    have h1 : Real.log ((∏ p ∈ T_fin, p.1 ^ (M_exp p) : ℕ) : ℝ) ≤ Real.log (W.natAbs : ℝ) :=
      Q3 (by exact_mod_cast ZY (λ (p : S1) _ ↦ Zs (b7 p.1 p.2).pos _)) qw
    rw [Nat.cast_prod, Real.log_prod (λ (p : S1) _ ↦ by exact_mod_cast (Zs (b7 p.1 p.2).pos _).ne')] at h1
    simpa [Real.log_pow] using h1
  have ae : (0 : ℝ) ≤ 2 * (n' : ℝ) - 2 := by
    have h50 : (50 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast ma
    linarith
  have h2n : (2 * (n' : ℝ) - 2) * Real.log (H0_v : ℝ) ≤ Real.log (H1_v : ℝ) := by
    have d1 : (2 * (n' : ℝ) - 2) ≤ 2 * (n_base : ℝ) := by
      have mp : (n' : ℝ) ≤ (n_base : ℝ) + 1 := by exact_mod_cast kz
      linarith
    exact Qc (Qa d1 m9.le) es
  have a60     : ∀ p ∈ T_fin,
      (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ) ≤
        ((min ((2 * n' + 1) * e0 p) (e1 p) : ℕ) : ℝ) * Real.log (p.1 : ℝ) := by
    intro p hp
    have ⟨h0, h1⟩ := yn p hp
    have et : 0 ≤ Real.log (p.1 : ℝ) := Q6 (by exact_mod_cast (b7 p.1 p.2).one_lt.le)
    rw [Nat.cast_min, min_mul_of_nonneg _ _ et]
    apply le_min
    · push_cast
      by_cases aj : 0 ≤ lam_star (some p) - δ
      · have ei       : 0 ≤ (lam_star (some p) - δ) * Real.log (H0_v : ℝ) := Qt aj    m9.le
        have i8 : (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ) ≤
            (2 * (n' : ℝ) + 1) * ((lam_star (some p) - δ) * Real.log (H0_v : ℝ)) := by
          rw [mul_assoc]
          exact Qa (by linarith) ei
        calc (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ)
            ≤ (2 * (n' : ℝ) + 1) * ((lam_star (some p) - δ) * Real.log (H0_v : ℝ)) := i8
          _ ≤ (2 * (n' : ℝ) + 1) * ((e0 p : ℝ) * Real.log (p.1 : ℝ)) :=
              Qb h0 (by positivity)
          _ = _ := by ring
      · push Not at aj
        have kr : 0 ≤ (2 * (n' : ℝ) + 1) * (e0 p : ℝ) * Real.log (p.1 : ℝ) := by positivity
        have k4 : (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ) ≤ 0 :=
          Qs (Q8 ae aj.le) m9.le
        exact Qc k4 kr
    · by_cases aj : 0 ≤ lam_star (some p) - δ
      · calc (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ)
            = (lam_star (some p) - δ) * ((2 * (n' : ℝ) - 2) * Real.log (H0_v : ℝ)) := by ring
          _ ≤ (lam_star (some p) - δ) * Real.log (H1_v : ℝ) := Qb h2n aj
          _ ≤ (e1 p : ℝ) * Real.log (p.1 : ℝ) := h1
      · push Not at aj
        have kr : 0 ≤ (e1 p : ℝ) * Real.log (p.1 : ℝ) := by positivity
        have k4 : (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ) ≤ 0 :=
          Qs (Q8 ae aj.le) m9.le
        exact Qc k4 kr
  have ga         : (2 * (n' : ℝ) - 2) * (∑ p ∈ T_fin, (lam_star (some p) - δ)) * Real.log (H0_v : ℝ) -
      (18 * (n' : ℝ) + 1) * Real.log 3 ≤ ∑ p ∈ T_fin, (M_exp p : ℝ) * Real.log (p.1 : ℝ) := by
    have a34     : ∀ p ∈ T_fin,
        ((min ((2 * n' + 1) * e0 p) (e1 p) : ℕ) : ℝ) * Real.log (p.1 : ℝ) -
        (if p.1 = 3 then (18 * (n' : ℝ) + 1) * Real.log 3 else 0) ≤ (M_exp p : ℝ) * Real.log (p.1 : ℝ) := by
      intro p _
      dsimp [M_exp]
      split_ifs with v5
      · rw [v5]; simp only [Nat.cast_ofNat]
        have h1 : ((min ((2 * n' + 1) * e0 p) (e1 p) : ℕ) : ℝ) - (18 * (n' : ℝ) + 1) ≤
            ((min ((2 * n' + 1) * e0 p) (e1 p) - (18 * n' + 1) : ℕ) : ℝ) := by
          by_cases d1 : 18 * n' + 1 ≤ min ((2 * n' + 1) * e0 p) (e1 p)
          · rw [QT d1]; push_cast; linarith
          · push Not at d1
            have : min ((2 * n' + 1) * e0 p) (e1 p) - (18 * n' + 1) = 0 := Xq d1.le
            rw [this, Nat.cast_zero]
            have d0 : ((min ((2 * n' + 1) * e0 p) (e1 p) : ℕ) : ℝ) < (18 * (n' : ℝ) + 1) := by exact_mod_cast d1
            linarith
        have zy : 0 ≤ Real.log 3 := Q6 (by norm_num)
        nlinarith only [h1, zy]
      · linarith
    have wn       : ∑ p ∈ T_fin, (if p.1 = 3 then (18 * (n' : ℝ) + 1) * Real.log 3 else 0) ≤
        (18 * (n' : ℝ) + 1) * Real.log 3 := by
      have e4 : T_fin.filter (λ p : S1 ↦ p.1 = 3) ⊆ {⟨3, p0⟩} := by
        intro p hp; rw [QM] at hp; rw [ZF]; exact Subtype.ext hp.2
      rw [← ZR]
      calc ∑ _p ∈ T_fin.filter (λ p : S1 ↦ p.1 = 3), (18 * (n' : ℝ) + 1) * Real.log 3
          ≤ ∑ _p ∈ ({⟨3, p0⟩} : Finset S1), (18 * (n' : ℝ) + 1) * Real.log 3 :=
            Finset.sum_le_sum_of_subset_of_nonneg e4 (λ _ _ _ ↦ Qt (by positivity) (Q6 (by norm_num)))
        _ = (18 * (n' : ℝ) + 1) * Real.log 3 := by simp
    have qk := QL a60
    have jg := QL a34
    rw [Z7] at jg
    have ex : ∑ p ∈ T_fin, ((2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ)) =
        (2 * (n' : ℝ) - 2) * (∑ p ∈ T_fin, (lam_star (some p) - δ)) * Real.log (H0_v : ℝ) := by
      rw [Zg, Finset.sum_mul]
    linarith only [qk, jg, wn, ex]
  have pd      : Real.log (PQ_bd : ℝ) ≤ (Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ)) / 3 := by
    have zy : 3 * Real.log (PQ_bd : ℝ) ≤ Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ) := by
      calc 3 * Real.log (PQ_bd : ℝ) = Real.log ((PQ_bd : ℝ) ^ 3) := (Real.log_pow _ 3).symm
        _ ≤ Real.log ((H0_v : ℝ) * (H1_v : ℝ)) := Q3 (by positivity) io
        _ = Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ) := QF za.ne' yz.ne'
    linarith
  have bp        : Real.log (W.natAbs : ℝ) ≤
      (n' : ℝ) * Real.log 1000000 + (n' : ℝ) * Real.log (H0_v : ℝ) +
      (Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ)) / 3 -
      (if 0 < lam_star none then (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) - (2 * (n' : ℝ) + 1) * Real.log 2 else 0) := by
    have nj : (0 : ℝ) < (W.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 jn
    have no : (0 : ℚ) ≤ PQ_bd := by exact_mod_cast q5.le
    split_ifs with f8
    · obtain ⟨jx,     sx,     c40,    c39,    d04,   d03⟩   := oj          f8
      have a82     : (Q_pair : ℚ) ≤ 2 * (P_pair : ℚ) := by
        have ve : (Q_pair : ℚ) ^ 3 * (1 - (N0 : ℚ) / (D0 : ℚ)) = (P_pair : ℚ) ^ 3 * (1 - (N1 : ℚ) / (D1 : ℚ)) := by
          linarith [z4]
        have c56 : (3 / 4 : ℚ) ≤ 1 - (N0 : ℚ) / (D0 : ℚ) := by linarith [(Za.1 jx).2]
        have c55 : 1 - (N1 : ℚ) / (D1 : ℚ) ≤ 5 / 4 := by linarith [(Za.1 sx).1]
        have nn : (0 : ℚ) < (P_pair : ℚ) := by exact_mod_cast cd
        have cc : (0 : ℚ) < (Q_pair : ℚ) := by exact_mod_cast z9
        have a77     : (Q_pair : ℚ) ^ 3 ≤ (2 * (P_pair : ℚ)) ^ 3 := by
          have hP3 : 0 < (P_pair : ℚ) ^ 3 := Zs nn 3
          have hQ3 : 0 < (Q_pair : ℚ) ^ 3 := Zs cc 3
          have h34 : (3 / 4 : ℚ) * (Q_pair : ℚ) ^ 3 ≤ (5 / 4 : ℚ) * (P_pair : ℚ) ^ 3 := by
            calc (3 / 4 : ℚ) * (Q_pair : ℚ) ^ 3
                ≤ (Q_pair : ℚ) ^ 3 * (1 - (N0 : ℚ) / (D0 : ℚ)) := by nlinarith only [c56, hQ3]
              _ = (P_pair : ℚ) ^ 3 * (1 - (N1 : ℚ) / (D1 : ℚ)) := ve
              _ ≤ (5 / 4 : ℚ) * (P_pair : ℚ) ^ 3 := by nlinarith only [c55, hP3]
          have h8 : (2 * (P_pair : ℚ)) ^ 3 = 8 * (P_pair : ℚ) ^ 3 := by ring
          linarith only [h34, hP3, h8]
        by_contra n0; push Not at n0
        have e45 : (2 * (P_pair : ℚ)) ^ 3 < (Q_pair : ℚ) ^ 3 := pow_lt_pow_left₀ n0 (by positivity) (by decide)
        exact not_lt_of_ge a77 e45
      have gl := arch_bound_W_small_z z6 j3 s6 cd z9
        (by positivity) no q6 ay ax a82 jx z4 dd
      have im : (W.natAbs : ℝ) ≤ (1000000 : ℝ) ^ n' * (H0_v : ℝ) ^ n' * (PQ_bd : ℝ) *
          max (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) |(N1 : ℝ) / (D1 : ℝ)| := by
        have h1 : (W.natAbs : ℚ) = |(W : ℚ)| := by rw [← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [← h1] at gl; exact_mod_cast gl
      have c25 : 0 < max (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) |(N1 : ℝ) / (D1 : ℝ)| :=
        Zp (abs_pos.2 (Zt (by exact_mod_cast cf) (by exact_mod_cast s6))) (Qk _ _)
      have bq := Q3 nj im
      rw [QF (by positivity) c25.ne', QF (by positivity) q5.ne',
          QF (by positivity) (by positivity), Real.log_pow, Real.log_pow] at bq
      have ao : 0 ≤ Real.log 2 := Q6 (by norm_num)
      have pv : (0 : ℝ) < (N0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 cg
      have pt : (0 : ℝ) < (N1.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 cf
      have a92 : (0 : ℝ) < (D0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 j3
      have a88 : (0 : ℝ) < (D1.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 s6
      have a66     : Real.log (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) ≤
          (2 * (n' : ℝ) + 1) * Real.log 2 - (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) := by
        by_cases hs : 0 ≤ lam_star none - δ
        · have fh     : |(N0 : ℝ) / (D0 : ℝ)| ≤ 2 * ((N0.natAbs : ℝ) / (H0_v : ℝ)) := by
            rw [abs_div, ← Q0, ← Q0, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
                Int.cast_natCast, Int.cast_natCast, div_le_iff₀ a92]
            calc (N0.natAbs : ℝ) = 2 * ((N0.natAbs : ℝ) / (H0_v : ℝ)) * ((H0_v : ℝ) / 2) := by field_simp
              _ ≤ 2 * ((N0.natAbs : ℝ) / (H0_v : ℝ)) * (D0.natAbs : ℝ) :=
                  Qb c40 (by positivity)
          have a44 : 0 < |(N0 : ℝ) / (D0 : ℝ)| := abs_pos.2 (Zt (by exact_mod_cast cg) (by exact_mod_cast j3))
          have rk : Real.log |(N0 : ℝ) / (D0 : ℝ)| ≤ Real.log 2 + Real.log (N0.natAbs : ℝ) - Real.log (H0_v : ℝ) := by
            have h := Q3 a44 fh
            rw [QF (by norm_num) (Zt pv.ne' za.ne'), Real.log_div pv.ne' za.ne'] at h
            linarith only [h]
          rw [Real.log_pow]; push_cast
          have b75 : Real.log |(N0 : ℝ) / (D0 : ℝ)| ≤ Real.log 2 - (lam_star none - δ) * Real.log (H0_v : ℝ) := by
            linarith only [rk, d04]
          have a97 : (0 : ℝ) ≤ 2 * (n' : ℝ) + 1 := by positivity
          have t2 : (2 * (n' : ℝ) + 1) * Real.log |(N0 : ℝ) / (D0 : ℝ)| ≤
              (2 * (n' : ℝ) + 1) * (Real.log 2 - (lam_star none - δ) * Real.log (H0_v : ℝ)) :=
            Qb b75 a97
          have ei : 0 ≤ (lam_star none - δ) * Real.log (H0_v : ℝ) := Qt hs m9.le
          have p6 : (2 * (n' : ℝ) - 2) * ((lam_star none - δ) * Real.log (H0_v : ℝ)) ≤
              (2 * (n' : ℝ) + 1) * ((lam_star none - δ) * Real.log (H0_v : ℝ)) :=
            Qa (by linarith) ei
          linarith only [t2, p6]
        · push Not at hs
          have a25 : |(N0 : ℝ) / (D0 : ℝ)| ≤ 1 := by
            have : |(N0 : ℚ) / (D0 : ℚ)| ≤ 1 := Qc jx (by norm_num)
            exact_mod_cast this
          have eu : Real.log (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) ≤ 0 := by
            rw [Real.log_pow]; exact Q8 (Qe _) (Real.log_nonpos (Qp _) a25)
          have k4 : (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) ≤ 0 :=
            Qs (Q8 ae hs.le) m9.le
          have qz : 0 ≤ (2 * (n' : ℝ) + 1) * Real.log 2 := by positivity
          linarith only [eu, k4, qz]
      have a65     : Real.log |(N1 : ℝ) / (D1 : ℝ)| ≤
          (2 * (n' : ℝ) + 1) * Real.log 2 - (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) := by
        by_cases hs : 0 ≤ lam_star none - δ
        · have u6     : |(N1 : ℝ) / (D1 : ℝ)| ≤ 2 * ((N1.natAbs : ℝ) / (H1_v : ℝ)) := by
            rw [abs_div, ← Q0, ← Q0, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
                Int.cast_natCast, Int.cast_natCast, div_le_iff₀ a88]
            calc (N1.natAbs : ℝ) = 2 * ((N1.natAbs : ℝ) / (H1_v : ℝ)) * ((H1_v : ℝ) / 2) := by field_simp
              _ ≤ 2 * ((N1.natAbs : ℝ) / (H1_v : ℝ)) * (D1.natAbs : ℝ) :=
                  Qb c39 (by positivity)
          have a43 : 0 < |(N1 : ℝ) / (D1 : ℝ)| := abs_pos.2 (Zt (by exact_mod_cast cf) (by exact_mod_cast s6))
          have rk : Real.log |(N1 : ℝ) / (D1 : ℝ)| ≤ Real.log 2 + Real.log (N1.natAbs : ℝ) - Real.log (H1_v : ℝ) := by
            have h := Q3 a43 u6
            rw [QF (by norm_num) (Zt pt.ne' yz.ne'), Real.log_div pt.ne' yz.ne'] at h
            linarith only [h]
          have d59 : (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) ≤ (lam_star none - δ) * Real.log (H1_v : ℝ) := by
            calc _ = (lam_star none - δ) * ((2 * (n' : ℝ) - 2) * Real.log (H0_v : ℝ)) := by ring
              _ ≤ _ := Qb h2n hs
          nlinarith only [rk, d03, d59, ao, ae]
        · push Not at hs
          have a24 : |(N1 : ℝ) / (D1 : ℝ)| ≤ 1 := by
            have : |(N1 : ℚ) / (D1 : ℚ)| ≤ 1 := Qc sx (by norm_num)
            exact_mod_cast this
          have eu : Real.log |(N1 : ℝ) / (D1 : ℝ)| ≤ 0 := Real.log_nonpos (Qp _) a24
          have k4 : (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) ≤ 0 :=
            Qs (Q8 ae hs.le) m9.le
          have qz : 0 ≤ (2 * (n' : ℝ) + 1) * Real.log 2 := by positivity
          linarith only [eu, k4, qz]
      have xq : Real.log (max (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) |(N1 : ℝ) / (D1 : ℝ)|) ≤
          (2 * (n' : ℝ) + 1) * Real.log 2 - (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) := by
        rcases max_choice (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) |(N1 : ℝ) / (D1 : ℝ)| with h | h <;> rw [h]
        · exact a66
        · exact a65
      linarith only [bq, pd, xq]
    · have gl := arch_bound_W_trivial z6 j3 (by positivity) no
        np q6 (by rw [Q4 (by exact_mod_cast cd)]; exact ay)
        (by rw [Q4 (by exact_mod_cast z9)]; exact ax) dd
      have im : (W.natAbs : ℝ) ≤ (1000000 : ℝ) ^ n' * (H0_v : ℝ) ^ n' * (PQ_bd : ℝ) := by
        have h1 : (W.natAbs : ℚ) = |(W : ℚ)| := by rw [← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [← h1] at gl
        have d61 : (1024 : ℚ) ^ n' ≤ (1000000 : ℚ) ^ n' := by gcongr; norm_num
        have h2 : (W.natAbs : ℚ) ≤ (1000000 : ℚ) ^ n' * (H0_v : ℚ) ^ n' * PQ_bd :=
          Qc gl (Qa (Qa d61 (by positivity)) no)
        exact_mod_cast h2
      have bq := Q3 nj im
      rw [QF (by positivity) q5.ne', QF (by positivity) (by positivity),
          Real.log_pow, Real.log_pow] at bq
      linarith only [bq, pd]
  have ob          : 1 - (s_card : ℝ) * δ ≤
      (∑ p ∈ T_fin, (lam_star (some p) - δ)) + (if 0 < lam_star none then lam_star none - δ else 0) := by
    have n9 : ∑ v : Option S1, lam_star v = lam_star none + ∑ p ∈ T_fin, lam_star (some p) := by
      rw [XC]; congr 1
      rw [nm, Finset.sum_subset (Finset.filter_subset _ _)]
      intro p _ hp
      rw [QM] at hp
      have o1 : 0 ≤ lam_star (some p) := ap (some p)
      have e40 : lam_star (some p) ≤ 0 := by
        by_contra n0; push Not at n0; exact hp ⟨Zl p, n0⟩
      linarith only [o1, e40]
    have xj : 0 ≤ lam_star none := ap none
    have mz : (T_fin.card : ℝ) + (if 0 < lam_star none then (1 : ℝ) else 0) ≤ (s_card : ℝ) := by
      have h1 : T_fin.card ≤ Fintype.card S1 := Finset.card_le_univ _
      have h2 : s_card = Fintype.card S1 + 1 := Fintype.card_option
      split_ifs
      · have : T_fin.card + 1 ≤ s_card := by omega
        exact_mod_cast this
      · have : T_fin.card ≤ s_card := by omega
        have g9 : (T_fin.card : ℝ) ≤ (s_card : ℝ) := by exact_mod_cast this
        linarith only [g9]
    rw [Z7, Finset.sum_const, Xk]
    split_ifs with f8
    · have c07 : (T_fin.card : ℝ) + 1 ≤ (s_card : ℝ) := by simpa [f8] using mz
      have wk : (T_fin.card : ℝ) * δ + δ ≤ (s_card : ℝ) * δ := by nlinarith only [c07, y8]
      linarith only [o6, n9, wk]
    · have h0 : lam_star none = 0 := by linarith only [xj, f8]
      have c08 : (T_fin.card : ℝ) ≤ (s_card : ℝ) := by simpa [f8] using mz
      have wk : (T_fin.card : ℝ) * δ ≤ (s_card : ℝ) * δ := by nlinarith only [c08, y8]
      linarith only [o6, n9, h0, wk]
  have hsδ : (s_card : ℝ) * δ = 1 / 100 := by
    dsimp [δ]
    have g49 : (s_card : ℝ) ≠ 0 := by exact_mod_cast tr.ne'
    field_simp
  have se    : (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) ≤
      (n' : ℝ) * Real.log 1000000 + (18 * (n' : ℝ) + 1) * Real.log 3 + (2 * (n' : ℝ) + 1) * Real.log 2 +
      (n' : ℝ) * Real.log (H0_v : ℝ) + (Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ)) / 3 := by
    have h1 : (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) ≤
        (2 * (n' : ℝ) - 2) * ((∑ p ∈ T_fin, (lam_star (some p) - δ)) +
          (if 0 < lam_star none then lam_star none - δ else 0)) * Real.log (H0_v : ℝ) := by
      have h99 : (99 / 100 : ℝ) ≤ (∑ p ∈ T_fin, (lam_star (some p) - δ)) +
          (if 0 < lam_star none then lam_star none - δ else 0) := by linarith only [ob, hsδ]
      exact Qa (Qb h99 ae) m9.le
    have ao : 0 ≤ Real.log 2 := Q6 (by norm_num)
    split_ifs at h1 bp with f8
    · linarith only [h1, ga, mi, bp]
    · have h2p : 0 ≤ (2 * (n' : ℝ) + 1) * Real.log 2 := by positivity
      linarith only [h1, ga, mi, bp, h2p]
  have sc         : (n' : ℝ) * Real.log 1000000 + (18 * (n' : ℝ) + 1) * Real.log 3 + (2 * (n' : ℝ) + 1) * Real.log 2 ≤
      (n' : ℝ) * Real.log (10 ^ 20 : ℝ) := by
    have aw : (1000000 : ℝ) * (3 : ℝ) ^ 19 * (2 : ℝ) ^ 3 ≤ (10 ^ 20 : ℝ) := by norm_num
    have xs       : Real.log 1000000 + 19 * Real.log 3 + 3 * Real.log 2 ≤ Real.log (10 ^ 20 : ℝ) := by
      have h := Q3 (by positivity) aw
      rw [QF (by positivity) (by positivity), QF (by positivity) (by positivity),
          Real.log_pow, Real.log_pow] at h
      push_cast at h; linarith only [h]
    have e26 : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast z6
    have xt : 0 ≤ Real.log 3 := Q6 (by norm_num)
    have ao : 0 ≤ Real.log 2 := Q6 (by norm_num)
    nlinarith only [xs, e26, xt, ao]
  have a58 : (n_base : ℝ) ≤ (n' : ℝ) := by exact_mod_cast fu
  have mb : (50 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast ma
  have b65 : (0 : ℝ) ≤ (n' : ℝ) := by linarith only [mb]
  have a96 : (n' : ℝ) * Real.log (10 ^ 20 : ℝ) ≤ (n' : ℝ) * (Real.log (H0_v : ℝ) / 10) :=
    Qb s7 b65
  have d51 : Real.log (H1_v : ℝ) ≤ (2 * (n' : ℝ) + 2) * Real.log (H0_v : ℝ) :=
    Qc er (Qa (by linarith only [a58]) m9.le)
  have c05 : (53 / 30 * (n' : ℝ) + 1) < (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) := by
    linarith only [mb]
  have hh : (53 / 30 * (n' : ℝ) + 1) * Real.log (H0_v : ℝ) <
      (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) :=
    Xh c05 m9
  have rj         : (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) <
      (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) := by
    calc (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ)
        ≤ ((n' : ℝ) * Real.log 1000000 + (18 * (n' : ℝ) + 1) * Real.log 3 + (2 * (n' : ℝ) + 1) * Real.log 2) +
          (n' : ℝ) * Real.log (H0_v : ℝ) + (Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ)) / 3 := se
      _ ≤ (n' : ℝ) * (Real.log (H0_v : ℝ) / 10) +
          (n' : ℝ) * Real.log (H0_v : ℝ) + (Real.log (H0_v : ℝ) + (2 * (n' : ℝ) + 2) * Real.log (H0_v : ℝ)) / 3 := by
            have h1 := Qc sc a96
            have h2 : (Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ)) / 3 ≤
                (Real.log (H0_v : ℝ) + (2 * (n' : ℝ) + 2) * Real.log (H0_v : ℝ)) / 3 :=
              div_le_div_of_nonneg_right (Zj le_rfl d51) (by norm_num)
            exact Zj (Zj h1 le_rfl) h2
      _ = (53 / 30 * (n' : ℝ) + 1) * Real.log (H0_v : ℝ) := by ring
      _ < (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) := hh
  exact lt_irrefl _ rj
private def redPart (m q : ℕ) : ℕ := m / q ^ m.factorization q
private lemma sunit3_pair_contra {S1 : Finset ℕ} (b7 : ∀ p ∈ S1, p.Prime) (p0 : 3 ∈ S1)
    {A B C_int : ℤ} (y3 : A ≠ 0) (y2 : C_int ≠ 0)
    {x0 y0 z0 x1 y1 z1 H0_v H1_v : ℕ}
    (gv : 0 < x0) (gu : 0 < z0) (op : 0 < x1) (ck : 0 < z1)
    (e50 : A * (x0 : ℤ) ^ 3 + B * (y0 : ℤ) ^ 3 = C_int * (z0 : ℤ) ^ 3)
    (e49 : A * (x1 : ℤ) ^ 3 + B * (y1 : ℤ) ^ 3 = C_int * (z1 : ℤ) ^ 3)
    (py : 2 ≤ H0_v) (r4 : 2 ≤ H1_v) (fe : H0_v ^ 100 ≤ H1_v)
    (s7 : Real.log (10 ^ 20 : ℝ) ≤ Real.log (H0_v : ℝ) / 10)
    (nu : 0 < (B * (y0 : ℤ) ^ 3).natAbs) (zf : 0 < (C_int * (z0 : ℤ) ^ 3).natAbs)
    (nt : 0 < (B * (y1 : ℤ) ^ 3).natAbs) (ze : 0 < (C_int * (z1 : ℤ) ^ 3).natAbs)
    (gp : (A * (x0 : ℤ) ^ 3).natAbs ≤ H0_v ∧ (B * (y0 : ℤ) ^ 3).natAbs ≤ H0_v ∧ (C_int * (z0 : ℤ) ^ 3).natAbs ≤ H0_v)
    (wd : (A * (x1 : ℤ) ^ 3).natAbs ≤ H1_v ∧ (B * (y1 : ℤ) ^ 3).natAbs ≤ H1_v ∧ (C_int * (z1 : ℤ) ^ 3).natAbs ≤ H1_v)
    {lam_star : Option S1 → ℝ} (a68 : ∀ v, 0 ≤ lam_star v) (o6 : ∑ v : Option S1, lam_star v = 1)
    {T_fin : Finset S1} (nm : T_fin = Finset.univ.filter (λ p : S1 ↦ 0 < lam_star (some p)))
    {e0 e1 : S1 → ℕ}
    (fm : ∀ p ∈ T_fin, x0.factorization p.1 = x1.factorization p.1)
    (fl : ∀ p ∈ T_fin, z0.factorization p.1 = z1.factorization p.1)
    (eg : ∀ p ∈ T_fin, ((redPart x0 p.1 : ℕ) : ZMod (9 * p.1)) = ((redPart x1 p.1 : ℕ) : ZMod (9 * p.1)))
    (ef : ∀ p ∈ T_fin, ((redPart z0 p.1 : ℕ) : ZMod (9 * p.1)) = ((redPart z1 p.1 : ℕ) : ZMod (9 * p.1)))
    (b88    : ∀ p ∈ T_fin,
      (C_int * (z0 : ℤ) ^ 3).natAbs.factorization p.1 + e0 p = (B * (y0 : ℤ) ^ 3).natAbs.factorization p.1 ∧
      (C_int * (z1 : ℤ) ^ 3).natAbs.factorization p.1 + e1 p = (B * (y1 : ℤ) ^ 3).natAbs.factorization p.1 ∧
      4 ≤ e0 p)
    (a70     : ∀ p ∈ T_fin,
      (lam_star (some p) - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H0_v : ℝ) ≤ (e0 p : ℝ) * Real.log (p.1 : ℝ) ∧
      (lam_star (some p) - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H1_v : ℝ) ≤ (e1 p : ℝ) * Real.log (p.1 : ℝ))
    (a69     : 0 < lam_star none →
      |((B * (y0 : ℤ) ^ 3 : ℤ) : ℚ) / ((C_int * (z0 : ℤ) ^ 3 : ℤ) : ℚ)| ≤ 1 / 4 ∧
      |((B * (y1 : ℤ) ^ 3 : ℤ) : ℚ) / ((C_int * (z1 : ℤ) ^ 3 : ℤ) : ℚ)| ≤ 1 / 4 ∧
      (H0_v : ℝ) / 2 ≤ ((C_int * (z0 : ℤ) ^ 3).natAbs : ℝ) ∧
      (H1_v : ℝ) / 2 ≤ ((C_int * (z1 : ℤ) ^ 3).natAbs : ℝ) ∧
      (lam_star none - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H0_v : ℝ) ≤
        Real.log (H0_v : ℝ) - Real.log ((B * (y0 : ℤ) ^ 3).natAbs : ℝ) ∧
      (lam_star none - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H1_v : ℝ) ≤
        Real.log (H1_v : ℝ) - Real.log ((B * (y1 : ℤ) ^ 3).natAbs : ℝ)) :
    False := by
  set N0 : ℤ := B * (y0 : ℤ) ^ 3
  set D0 : ℤ := C_int * (z0 : ℤ) ^ 3
  set N1 : ℤ := B * (y1 : ℤ) ^ 3
  set D1 : ℤ := C_int * (z1 : ℤ) ^ 3
  have j3 : D0 ≠ 0 := Int.natAbs_ne_zero.1 zf.ne'
  have s6 : D1 ≠ 0 := Int.natAbs_ne_zero.1 ze.ne'
  have cg : N0 ≠ 0 := Int.natAbs_ne_zero.1 nu.ne'
  have cf : N1 ≠ 0 := Int.natAbs_ne_zero.1 nt.ne'
  have m9 : 0 < Real.log (H0_v : ℝ) := Zo (by exact_mod_cast (show 1 < H0_v by omega))
  have ur : 0 < Real.log (H1_v : ℝ) := Zo (by exact_mod_cast (show 1 < H1_v by omega))
  let denom_T : ℕ := ∏ p ∈ T_fin, p.1 ^ (x0.factorization p.1 + z0.factorization p.1)
  have mv           : denom_T ∣ x0 * z1 := by
    dsimp [denom_T]
    apply nat_finset_prod_dvd_of_coprime
    · intro p _ q _ d5
      exact ((ZK (b7 p.1 p.2) (b7 q.1 q.2)).2
        (λ h ↦ d5 (Subtype.ext h))).pow _ _
    · intro p hp; rw [Qi, fl p hp]; exact mul_dvd_mul (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _)
  have mu           : denom_T ∣ z0 * x1 := by
    dsimp [denom_T]
    apply nat_finset_prod_dvd_of_coprime
    · intro p _ q _ d5
      exact ((ZK (b7 p.1 p.2) (b7 q.1 q.2)).2
        (λ h ↦ d5 (Subtype.ext h))).pow _ _
    · intro p hp; rw [Qi, Zd (p.1 ^ _), fm p hp]; exact mul_dvd_mul (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _)
  let P_nat : ℕ := x0 * z1 / denom_T
  let Q_nat : ℕ := z0 * x1 / denom_T
  let P_pair : ℤ := (P_nat : ℤ)
  let Q_pair : ℤ := (Q_nat : ℤ)
  have gn : denom_T * P_nat = x0 * z1 := Q1 mv
  have gm : denom_T * Q_nat = z0 * x1 := Q1 mu
  have cd : 0 < P_pair := by
    have su : 0 < P_nat := by
      have bi : 0 < x0 * z1 := Zv gv ck
      by_contra h0
      have hP0 : P_nat = 0 := Xo h0
      rw [hP0, mul_zero] at gn
      exact bi.ne gn
    dsimp only [P_pair]; exact_mod_cast su
  have z9 : 0 < Q_pair := by
    have ss : 0 < Q_nat := by
      have bi : 0 < z0 * x1 := Zv gu op
      by_contra h0
      have hQ0 : Q_nat = 0 := Xo h0
      rw [hQ0, mul_zero] at gm
      exact bi.ne gm
    dsimp only [Q_pair]; exact_mod_cast ss
  have d80 : (P_pair : ℚ) * ((z0 : ℚ) * (x1 : ℚ)) = (Q_pair : ℚ) * ((x0 : ℚ) * (z1 : ℚ)) := by
    have e3 : P_nat * (z0 * x1) = Q_nat * (x0 * z1) := by rw [← gm, ← gn]; ring
    dsimp only [P_pair, Q_pair]; exact_mod_cast e3
  have z4      : (Q_pair : ℚ) ^ 3 * (1 - (N0 : ℚ) / (D0 : ℚ)) - (P_pair : ℚ) ^ 3 =
      -(P_pair : ℚ) ^ 3 * ((N1 : ℚ) / (D1 : ℚ)) := by
    have g46 : (D0 : ℚ) ≠ 0 := Qx.2 j3
    have g45 : (D1 : ℚ) ≠ 0 := Qx.2 s6
    have q8 : 1 - (N0 : ℚ) / (D0 : ℚ) = (A : ℚ) * (x0 : ℚ) ^ 3 / (D0 : ℚ) := by
      have g39 : (A : ℚ) * (x0 : ℚ) ^ 3 + (N0 : ℚ) = (D0 : ℚ) := by exact_mod_cast e50
      field_simp; linarith
    have wi : 1 - (N1 : ℚ) / (D1 : ℚ) = (A : ℚ) * (x1 : ℚ) ^ 3 / (D1 : ℚ) := by
      have g38 : (A : ℚ) * (x1 : ℚ) ^ 3 + (N1 : ℚ) = (D1 : ℚ) := by exact_mod_cast e49
      field_simp; linarith
    have g43 : (z0 : ℚ) ≠ 0 := by exact_mod_cast gu.ne'
    have g42 : (z1 : ℚ) ≠ 0 := by exact_mod_cast ck.ne'
    have b40 : (Q_pair : ℚ) * (x0 : ℚ) / (z0 : ℚ) = (P_pair : ℚ) * (x1 : ℚ) / (z1 : ℚ) := by
      field_simp; linarith
    rw [q8]
    have e38  : (Q_pair : ℚ) ^ 3 * ((A : ℚ) * (x0 : ℚ) ^ 3 / (D0 : ℚ)) =
        (P_pair : ℚ) ^ 3 * ((A : ℚ) * (x1 : ℚ) ^ 3 / (D1 : ℚ)) := by
      have a95 : (D0 : ℚ) = (C_int : ℚ) * (z0 : ℚ) ^ 3 := by dsimp [D0]; push_cast; rfl
      have a90 : (D1 : ℚ) = (C_int : ℚ) * (z1 : ℚ) ^ 3 := by dsimp [D1]; push_cast; rfl
      rw [a95, a90]
      calc (Q_pair : ℚ) ^ 3 * ((A : ℚ) * (x0 : ℚ) ^ 3 / ((C_int : ℚ) * (z0 : ℚ) ^ 3))
          = ((A : ℚ) / (C_int : ℚ)) * ((Q_pair : ℚ) * (x0 : ℚ) / (z0 : ℚ)) ^ 3 := by ring
        _ = ((A : ℚ) / (C_int : ℚ)) * ((P_pair : ℚ) * (x1 : ℚ) / (z1 : ℚ)) ^ 3 := by rw [b40]
        _ = (P_pair : ℚ) ^ 3 * ((A : ℚ) * (x1 : ℚ) ^ 3 / ((C_int : ℚ) * (z1 : ℚ) ^ 3)) := by ring
    rw [e38, ← wi]; ring
  have yt       : ∀ p ∈ T_fin, ¬ (p.1 : ℤ) ∣ P_pair ∧ ¬ (p.1 : ℤ) ∣ Q_pair ∧
      ((if p.1 = 3 then (9 : ℤ) else (p.1 : ℤ)) ∣ P_pair - Q_pair) := by
    intro p hp
    have b4 := b7 p.1 p.2
    let rest_denom : ℕ := ∏ q ∈ T_fin.erase p, q.1 ^ (x0.factorization q.1 + z0.factorization q.1)
    have bu : denom_T = p.1 ^ (x0.factorization p.1 + z0.factorization p.1) * rest_denom := by
      dsimp [denom_T, rest_denom]; exact (Finset.mul_prod_erase T_fin _ hp).symm
    have dl : ¬ p.1 ∣ rest_denom := by
      intro hd
      obtain ⟨q, b46, fr⟩ := nat_prime_dvd_finset_prod b4 hd
      have p4 := b4.dvd_of_dvd_pow fr
      have d5 : q ≠ p := (Finset.mem_erase.1 b46).1
      rcases (b7 q.1 q.2).eq_one_or_self_of_dvd p.1 p4 with h1 | b2
      · exact b4.ne_one h1
      · exact d5 (Subtype.ext b2.symm)
    have vw : x0 = p.1 ^ (x0.factorization p.1) * redPart x0 p.1 :=
      (Q1 (Nat.ordProj_dvd _ _)).symm
    have vn : z1 = p.1 ^ (z1.factorization p.1) * redPart z1 p.1 :=
      (Q1 (Nat.ordProj_dvd _ _)).symm
    have vo : z0 = p.1 ^ (z0.factorization p.1) * redPart z0 p.1 :=
      (Q1 (Nat.ordProj_dvd _ _)).symm
    have vv : x1 = p.1 ^ (x1.factorization p.1) * redPart x1 p.1 :=
      (Q1 (Nat.ordProj_dvd _ _)).symm
    have ou : rest_denom * P_nat = redPart x0 p.1 * redPart z1 p.1 := by
      have h1 := gn
      conv_lhs at h1 => rw [bu]
      conv_rhs at h1 => rw [vw, vn]
      rw [← fl p hp] at h1
      have ej : 0 < p.1 ^ (x0.factorization p.1 + z0.factorization p.1) := Zs b4.pos _
      apply Xd ej
      calc _ = p.1 ^ (x0.factorization p.1 + z0.factorization p.1) * rest_denom * P_nat := by ring
        _ = _ := by rw [h1, Qi]; ring
    have ot : rest_denom * Q_nat = redPart z0 p.1 * redPart x1 p.1 := by
      have h1 := gm
      conv_lhs at h1 => rw [bu]
      conv_rhs at h1 => rw [vo, vv]
      rw [← fm p hp] at h1
      have ej : 0 < p.1 ^ (x0.factorization p.1 + z0.factorization p.1) := Zs b4.pos _
      apply Xd ej
      calc _ = p.1 ^ (x0.factorization p.1 + z0.factorization p.1) * rest_denom * Q_nat := by ring
        _ = _ := by rw [h1, Qi]; ring
    have an : ∀ m, 0 < m → ¬ p.1 ∣ redPart m p.1 := λ m hm h ↦ by
      have qy : p.1 ^ (m.factorization p.1 + 1) ∣ m := by
        rw [pow_succ]
        conv_rhs => rw [← Q1 (Nat.ordProj_dvd m p.1)]
        exact ZT _ h
      have := (b4.pow_dvd_iff_le_factorization hm.ne').1 qy; omega
    have c91 : ¬ (p.1 : ℤ) ∣ P_pair := by
      intro h; dsimp only [P_pair] at h; have hn : p.1 ∣ P_nat := by exact_mod_cast h
      have b3 : p.1 ∣ redPart x0 p.1 * redPart z1 p.1 := by rw [← ou]; exact Qf hn _
      rcases b4.dvd_mul.1 b3 with h1 | h2
      · exact an x0 gv h1
      · exact an z1 ck h2
    have c90 : ¬ (p.1 : ℤ) ∣ Q_pair := by
      intro h; dsimp only [Q_pair] at h; have hn : p.1 ∣ Q_nat := by exact_mod_cast h
      have b3 : p.1 ∣ redPart z0 p.1 * redPart x1 p.1 := by rw [← ot]; exact Qf hn _
      rcases b4.dvd_mul.1 b3 with h1 | h2
      · exact an z0 gu h1
      · exact an x1 op h2
    have pz      : (9 * (p.1 : ℤ)) ∣ (rest_denom : ℤ) * (P_pair - Q_pair) := by
      have c58 : (((rest_denom * P_nat : ℕ) : ZMod (9 * p.1))) = ((rest_denom * Q_nat : ℕ) : ZMod (9 * p.1)) := by
        rw [ou, ot]; push_cast; rw [eg p hp, ef p hp]; ring
      have bm : rest_denom * P_nat ≡ rest_denom * Q_nat [MOD 9 * p.1] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).1 c58
      have mc : ((rest_denom * P_nat : ℕ) : ℤ) ≡ ((rest_denom * Q_nat : ℕ) : ℤ) [ZMOD (9 * p.1 : ℤ)] := by
        exact_mod_cast bm
      rw [Int.modEq_iff_dvd] at mc
      have hg : (rest_denom : ℤ) * (P_pair - Q_pair) =
          -(((rest_denom * Q_nat : ℕ) : ℤ) - ((rest_denom * P_nat : ℕ) : ℤ)) := by
        dsimp [P_pair, Q_pair]; push_cast; ring
      rw [hg]; exact dvd_neg.2 mc
    refine ⟨c91, c90, ?_⟩
    split_ifs with v5
    · have c42 : (3 : ℤ) ^ 2 ∣ (rest_denom : ℤ) * (P_pair - Q_pair) :=
        Qv ⟨(p.1 : ℤ), by ring⟩ pz
      have ol : ¬ (3 : ℤ) ∣ (rest_denom : ℤ) := λ h ↦ by
        have c47 : (3 : ℤ) = (p.1 : ℤ) := by exact_mod_cast v5.symm
        rw [c47] at h; exact dl (by exact_mod_cast h)
      simpa using intDvdCopP (by decide : Nat.Prime 3) ol c42
    · have bl : (p.1 : ℤ) ^ 1 ∣ (rest_denom : ℤ) * (P_pair - Q_pair) :=
        Qv ⟨9, by ring⟩ pz
      have ks : ¬ (p.1 : ℤ) ∣ (rest_denom : ℤ) := λ h ↦ dl (by exact_mod_cast h)
      simpa using intDvdCopP b4 ks bl
  let n_base : ℕ := Nat.floor (Real.log (H1_v : ℝ) / (2 * Real.log (H0_v : ℝ)))
  have ic      : 50 ≤ n_base := by
    dsimp only [n_base]
    apply Nat.le_floor
    have f02 : 100 * Real.log (H0_v : ℝ) ≤ Real.log (H1_v : ℝ) := by
      have g9 : ((H0_v : ℝ) ^ 100) ≤ (H1_v : ℝ) := by exact_mod_cast fe
      calc 100 * Real.log (H0_v : ℝ) = Real.log ((H0_v : ℝ) ^ 100) := (Real.log_pow _ _).symm
        _ ≤ Real.log (H1_v : ℝ) := Q3 (by positivity) g9
    push_cast
    rw [le_div_iff₀ (by linarith)]; linarith
  have er : Real.log (H1_v : ℝ) ≤ (2 * (n_base : ℝ) + 2) * Real.log (H0_v : ℝ) := by
    have d0 : Real.log (H1_v : ℝ) / (2 * Real.log (H0_v : ℝ)) < (n_base : ℝ) + 1 :=
      Nat.lt_floor_add_one (Real.log (H1_v : ℝ) / (2 * Real.log (H0_v : ℝ)))
    rw [div_lt_iff₀ (by linarith)] at d0; linarith
  have es : (2 * (n_base : ℝ)) * Real.log (H0_v : ℝ) ≤ Real.log (H1_v : ℝ) := by
    have d1 : (n_base : ℝ) ≤ Real.log (H1_v : ℝ) / (2 * Real.log (H0_v : ℝ)) :=
      Nat.floor_le (ZJ ur.le (by linarith))
    rw [le_div_iff₀ (by linarith)] at d1; linarith
  have c59 : (N0 : ℚ) / (D0 : ℚ) ≠ 0 := Zt (Qx.2 cg) (Qx.2 j3)
  have b61 := exists_pair_eval_ne_zero n_base P_pair Q_pair z9.ne' ((N0 : ℚ) / (D0 : ℚ)) c59
  obtain ⟨n', fu, kz, hW_eval_ne⟩ : ∃ n' : ℕ, n_base ≤ n' ∧ n' ≤ n_base + 1 ∧
      (Q_pair : ℚ) * (polyP n').eval ((N0 : ℚ) / (D0 : ℚ)) -
      (P_pair : ℚ) * (polyQ n').eval ((N0 : ℚ) / (D0 : ℚ)) ≠ 0 := by
    rcases b61 with h1 | h2
    · exact ⟨n_base, Qr _, X2 _, h1⟩
    · exact ⟨n_base + 1, X2 _, Qr _, h2⟩
  have z6 : 1 ≤ n' := by omega
  obtain ⟨WP, hWP⟩ := eval_poly_scaled_int (natDegree_polyP_le n') (hasThreeDenom_polyP n') N0 D0 j3
  obtain ⟨WQ, hWQ⟩ := eval_poly_scaled_int (natDegree_polyQ_le n') (hasThreeDenom_polyQ n') N0 D0 j3
  let W : ℤ := Q_pair * WP - P_pair * WQ
  have dd : (W : ℚ) = (3 : ℚ) ^ (2 * n') * (D0 : ℚ) ^ n' *
      ((Q_pair : ℚ) * (polyP n').eval ((N0 : ℚ) / (D0 : ℚ)) -
       (P_pair : ℚ) * (polyQ n').eval ((N0 : ℚ) / (D0 : ℚ))) := by
    dsimp [W]; push_cast; rw [hWP, hWQ]; ring
  have jn : W ≠ 0 := by
    intro h0
    have oz : (W : ℚ) = 0 := by exact_mod_cast h0
    rw [dd] at oz
    have h1 : (3 : ℚ) ^ (2 * n') * (D0 : ℚ) ^ n' ≠ 0 :=
      QR (by positivity) (Qy _ (Qx.2 j3))
    exact hW_eval_ne ((Xv.1 oz).resolve_left h1)
  let M_exp : S1 → ℕ := λ p ↦
    if p.1 = 3 then min ((2 * n' + 1) * e0 p) (e1 p) - (18 * n' + 1)
    else min ((2 * n' + 1) * e0 p) (e1 p)
  have bt        : ∀ p ∈ T_fin, (p.1 : ℤ) ^ (M_exp p) ∣ W := by
    intro p hp
    have b4 := b7 p.1 p.2
    set v0 := D0.natAbs.factorization p.1
    set v1 := D1.natAbs.factorization p.1
    obtain ⟨D0r, a93, xh, a91⟩ := int_eq_pow_mul_coprime p.1 b4 D0 j3
    obtain ⟨D1r, a89, xg, a87⟩ := int_eq_pow_mul_coprime p.1 b4 D1 s6
    have nr : D0 = (p.1 : ℤ) ^ v0 * D0r := a93
    have zd : D1 = (p.1 : ℤ) ^ v1 * D1r := a89
    have va := b88 p hp
    have b18 : v0 ≤ N0.natAbs.factorization p.1 := by have := va.1; omega
    have b17 : v1 ≤ N1.natAbs.factorization p.1 := by have := va.2.1; omega
    have a84 : (p.1 : ℤ) ^ v0 ∣ N0 :=
      Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (b4.pow_dvd_iff_le_factorization nu.ne').2 b18)
    have a83 : (p.1 : ℤ) ^ v1 ∣ N1 :=
      Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (b4.pow_dvd_iff_le_factorization nt.ne').2 b17)
    obtain ⟨N0r, pw⟩ := a84
    obtain ⟨N1r, pu⟩ := a83
    have sy : (N0 : ℚ) / (D0 : ℚ) = (N0r : ℚ) / (D0r : ℚ) := by
      rw [pw, nr]
      have qt : ((p.1 : ℚ) ^ v0) ≠ 0 := Qy _ (by exact_mod_cast b4.ne_zero)
      push_cast; rw [XH _ _ qt]
    have b03 : (N1 : ℚ) / (D1 : ℚ) = (N1r : ℚ) / (D1r : ℚ) := by
      rw [pu, zd]
      have qt : ((p.1 : ℚ) ^ v1) ≠ 0 := Qy _ (by exact_mod_cast b4.ne_zero)
      push_cast; rw [XH _ _ qt]
    have yv : (p.1 : ℤ) ^ (e0 p) ∣ N0r := by
      have gc : (p.1 : ℤ) ^ (v0 + e0 p) ∣ N0 := by
        rw [va.1]; exact Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using Nat.ordProj_dvd N0.natAbs p.1)
      rw [pw, Qi] at gc
      exact (Xw (Qy _ (by exact_mod_cast b4.ne_zero))).1 gc
    have yu : (p.1 : ℤ) ^ (e1 p) ∣ N1r := by
      have gc : (p.1 : ℤ) ^ (v1 + e1 p) ∣ N1 := by
        rw [va.2.1]; exact Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using Nat.ordProj_dvd N1.natAbs p.1)
      rw [pu, Qi] at gc
      exact (Xw (Qy _ (by exact_mod_cast b4.ne_zero))).1 gc
    have b91 : if p.1 = 3 then 4 ≤ e0 p else 1 ≤ e0 p := by
      have h4 := va.2.2; split_ifs <;> omega
    have sv := yt p hp
    have b38 : (Q_pair : ℚ) ^ 3 * (1 - (N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ) ^ 3 =
        -(P_pair : ℚ) ^ 3 * ((N1r : ℚ) / (D1r : ℚ)) := by
      rw [← sy, ← b03]; exact z4
    exact prime_dvd_W b4 z6 j3 a91 a87 xh xg
      sy ⟨(p.1 : ℤ) ^ v0, by rw [nr, Zd]⟩
      sv.1 sv.2.1 sv.2.2 b38 b91 yv yu dd
  let PQ_bd : ℚ := ((max (x0 * z1) (z0 * x1) : ℕ) : ℚ)
  have q5 : (0 : ℝ) < (PQ_bd : ℝ) := by
    dsimp [PQ_bd]; push_cast
    exact_mod_cast Zp (Zv gv ck) (Ql _ _)
  have ay : (P_pair : ℚ) ≤ PQ_bd := by
    have d1 : P_nat ≤ x0 * z1 := Nat.div_le_self _ _
    dsimp only [P_pair, PQ_bd]; exact_mod_cast Qc d1 (Ql _ _)
  have ax : (Q_pair : ℚ) ≤ PQ_bd := by
    have d1 : Q_nat ≤ z0 * x1 := Nat.div_le_self _ _
    dsimp only [Q_pair, PQ_bd]; exact_mod_cast Qc d1 (Qk _ _)
  have io : (PQ_bd : ℝ) ^ 3 ≤ (H0_v : ℝ) * (H1_v : ℝ) := by
    have hx0 : x0 ^ 3 ≤ H0_v := by
      have h1 : x0 ^ 3 ≤ A.natAbs * x0 ^ 3 := Q5 _ (Int.natAbs_pos.2 y3)
      have h2 : A.natAbs * x0 ^ 3 = (A * (x0 : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
      exact Qc h1 (h2 ▸ gp.1)
    have hz0 : z0 ^ 3 ≤ H0_v := by
      have h1 : z0 ^ 3 ≤ C_int.natAbs * z0 ^ 3 := Q5 _ (Int.natAbs_pos.2 y2)
      have h2 : C_int.natAbs * z0 ^ 3 = (C_int * (z0 : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
      exact Qc h1 (h2 ▸ gp.2.2)
    have hx1 : x1 ^ 3 ≤ H1_v := by
      have h1 : x1 ^ 3 ≤ A.natAbs * x1 ^ 3 := Q5 _ (Int.natAbs_pos.2 y3)
      have h2 : A.natAbs * x1 ^ 3 = (A * (x1 : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
      exact Qc h1 (h2 ▸ wd.1)
    have fg : z1 ^ 3 ≤ H1_v := by
      have h1 : z1 ^ 3 ≤ C_int.natAbs * z1 ^ 3 := Q5 _ (Int.natAbs_pos.2 y2)
      have h2 : C_int.natAbs * z1 ^ 3 = (C_int * (z1 : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
      exact Qc h1 (h2 ▸ wd.2.2)
    have c94 : (max (x0 * z1) (z0 * x1)) ^ 3 ≤ H0_v * H1_v := by
      rcases max_choice (x0 * z1) (z0 * x1) with h | h <;> rw [h, mul_pow]
      · exact Xa hx0 fg
      · exact Xa hz0 hx1
    dsimp [PQ_bd]; push_cast; exact_mod_cast c94
  have np : |(N0 : ℚ)| ≤ (H0_v : ℚ) := by
    rw [← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast gp.2.1
  have q6 : |(D0 : ℚ)| ≤ (H0_v : ℚ) := by
    rw [← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast gp.2.2
  exact sunit3_log_contradiction b7 p0 py r4 s7
    j3 s6 cg cf cd z9 jn q5 ay ax io
    np q6 z4 ic fu kz er es dd
    a68 o6 nm a70 a69 bt
theorem sunit3_finite (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (G : ℕ) (hG : 0 < G) :
    { t : ℕ × ℕ × ℕ | IsSUnit S t.1 ∧ IsSUnit S t.2.1 ∧ IsSUnit S t.2.2 ∧
      a * (t.1 : ℤ) + b * (t.2.1 : ℤ) = c * (t.2.2 : ℤ) ∧
      Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ G }.Finite := by
  by_contra aq
  have d08 : { t : ℕ × ℕ × ℕ | IsSUnit S t.1 ∧ IsSUnit S t.2.1 ∧ IsSUnit S t.2.2 ∧
      a * (t.1 : ℤ) + b * (t.2.1 : ℤ) = c * (t.2.2 : ℤ) ∧
      Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ G }.Infinite := aq
  let emb := d08.natEmbedding
  let seq : ℕ → ℕ × ℕ × ℕ := λ k ↦ (emb k).1
  have wp : Function.Injective seq := λ i j hij ↦ emb.injective (Subtype.ext hij)
  have m6 : ∀ k, IsSUnit S (seq k).1 ∧ IsSUnit S (seq k).2.1 ∧ IsSUnit S (seq k).2.2 ∧
      a * ((seq k).1 : ℤ) + b * ((seq k).2.1 : ℤ) = c * ((seq k).2.2 : ℤ) ∧
      Nat.gcd (seq k).1 (Nat.gcd (seq k).2.1 (seq k).2.2) ≤ G :=
    λ k ↦ (emb k).2
  have w3 : ∀ k, ∃ r t, IsSUnit S r ∧ IsSUnit S t ∧ (seq k).1 = r * t ^ 3 ∧ r ≤ ∏ p ∈ S, p ^ 2 :=
    λ k ↦ cube_decomp_of_isSUnit hS (m6 k).1
  have w2 : ∀ k, ∃ r t, IsSUnit S r ∧ IsSUnit S t ∧ (seq k).2.1 = r * t ^ 3 ∧ r ≤ ∏ p ∈ S, p ^ 2 :=
    λ k ↦ cube_decomp_of_isSUnit hS (m6 k).2.1
  have w1 : ∀ k, ∃ r t, IsSUnit S r ∧ IsSUnit S t ∧ (seq k).2.2 = r * t ^ 3 ∧ r ≤ ∏ p ∈ S, p ^ 2 :=
    λ k ↦ cube_decomp_of_isSUnit hS (m6 k).2.2.1
  let Rmax : ℕ := ∏ p ∈ S, p ^ 2
  let coset : ℕ → Fin (Rmax + 1) × Fin (Rmax + 1) × Fin (Rmax + 1) := λ k ↦
    (⟨Classical.choose (w3 k), by have := (Qd (Qd (w3 k))).2.2.2; omega⟩,
     ⟨Classical.choose (w2 k), by have := (Qd (Qd (w2 k))).2.2.2; omega⟩,
     ⟨Classical.choose (w1 k), by have := (Qd (Qd (w1 k))).2.2.2; omega⟩)
  obtain ⟨⟨rx, ry, rz⟩, φ1, hφ1_mono, y7⟩ := extract_subseq_of_finite coset
  let A : ℤ := a * (rx.val : ℤ)
  let B : ℤ := b * (ry.val : ℤ)
  let C_int : ℤ := c * (rz.val : ℤ)
  have a39 : 0 < rx.val := by
    have h0 := congrArg (λ p ↦ p.1.val) (y7 0)
    have tj := (Qd (Qd (w3 (φ1 0)))).1
    rw [← h0]; exact tj.1
  have a38 : 0 < ry.val := by
    have h0 := congrArg (λ p ↦ p.2.1.val) (y7 0)
    have tj := (Qd (Qd (w2 (φ1 0)))).1
    rw [← h0]; exact tj.1
  have a37 : 0 < rz.val := by
    have h0 := congrArg (λ p ↦ p.2.2.val) (y7 0)
    have tj := (Qd (Qd (w1 (φ1 0)))).1
    rw [← h0]; exact tj.1
  have y3 : A ≠ 0 := QR ha (by exact_mod_cast a39.ne')
  have jt : B ≠ 0 := QR hb (by exact_mod_cast a38.ne')
  have y2 : C_int ≠ 0 := QR hc (by exact_mod_cast a37.ne')
  let X0 : ℕ → ℕ := λ k ↦ Classical.choose (Qd (w3 (φ1 k)))
  let Y0 : ℕ → ℕ := λ k ↦ Classical.choose (Qd (w2 (φ1 k)))
  let Z0 : ℕ → ℕ := λ k ↦ Classical.choose (Qd (w1 (φ1 k)))
  have gk : ∀ k, IsSUnit S (X0 k) := λ k ↦ (Qd (Qd (w3 (φ1 k)))).2.1
  have vt : ∀ k, IsSUnit S (Y0 k) := λ k ↦ (Qd (Qd (w2 (φ1 k)))).2.1
  have gi : ∀ k, IsSUnit S (Z0 k) := λ k ↦ (Qd (Qd (w1 (φ1 k)))).2.1
  have nh : ∀ k, (seq (φ1 k)).1 = rx.val * (X0 k) ^ 3 := λ k ↦ by
    have b2 : Classical.choose (w3 (φ1 k)) = rx.val := congrArg (λ p ↦ p.1.val) (y7 k)
    have h := (Qd (Qd (w3 (φ1 k)))).2.2.1
    rw [← b2]; exact h
  have cb : ∀ k, (seq (φ1 k)).2.1 = ry.val * (Y0 k) ^ 3 := λ k ↦ by
    have b2 : Classical.choose (w2 (φ1 k)) = ry.val := congrArg (λ p ↦ p.2.1.val) (y7 k)
    have h := (Qd (Qd (w2 (φ1 k)))).2.2.1
    rw [← b2]; exact h
  have nf : ∀ k, (seq (φ1 k)).2.2 = rz.val * (Z0 k) ^ 3 := λ k ↦ by
    have b2 : Classical.choose (w1 (φ1 k)) = rz.val := congrArg (λ p ↦ p.2.2.val) (y7 k)
    have h := (Qd (Qd (w1 (φ1 k)))).2.2.1
    rw [← b2]; exact h
  have x5 : ∀ k, A * (X0 k : ℤ) ^ 3 + B * (Y0 k : ℤ) ^ 3 = C_int * (Z0 k : ℤ) ^ 3 := λ k ↦ by
    have h := (m6 (φ1 k)).2.2.2.1
    rw [nh k, cb k, nf k] at h
    push_cast at h
    dsimp [A, B, C_int]
    linarith
  let S1 : Finset ℕ := S ∪ A.natAbs.primeFactors ∪ B.natAbs.primeFactors ∪ C_int.natAbs.primeFactors ∪ {3}
  have b7 : ∀ p ∈ S1, p.Prime := by
    intro p hp
    simp only [S1, Finset.mem_union, ZF] at hp
    rcases hp with (((h1 | h2) | h3) | h4) | h5
    · exact hS p h1
    · exact Nat.prime_of_mem_primeFactors h2
    · exact Nat.prime_of_mem_primeFactors h3
    · exact Nat.prime_of_mem_primeFactors h4
    · rw [h5]; decide
  have p0 : 3 ∈ S1 := by simp [S1]
  have vy : S ⊆ S1 := λ p hp ↦ by simp [S1, hp]
  have wu : ∀ (K : ℤ) (hK : K ≠ 0) (a17 : K.natAbs.primeFactors ⊆ S1) (m : ℕ),
      IsSUnit S m → ∀ p, p.Prime → p ∣ (K * (m : ℤ) ^ 3).natAbs → p ∈ S1 := by
    intro K hK a17 m hm p hp o3
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at o3
    rcases hp.dvd_mul.1 o3 with h1 | h2
    · exact a17 (Nat.mem_primeFactors.2 ⟨hp, h1, Int.natAbs_ne_zero.2 hK⟩)
    · exact vy (hm.2 p hp (hp.dvd_of_dvd_pow h2))
  let g0 : ℕ := max 1 (A.natAbs * B.natAbs * C_int.natAbs * G)
  have f04 : 0 < g0 := Zp Nat.zero_lt_one (Ql _ _)
  have yf       : ∀ k, Nat.gcd (A * (X0 k : ℤ) ^ 3).natAbs
      (Nat.gcd (B * (Y0 k : ℤ) ^ 3).natAbs (C_int * (Z0 k : ℤ) ^ 3).natAbs) ≤ g0 := by
    intro k
    set d := Nat.gcd (A * (X0 k : ℤ) ^ 3).natAbs
      (Nat.gcd (B * (Y0 k : ℤ) ^ 3).natAbs (C_int * (Z0 k : ℤ) ^ 3).natAbs)
    have hd1 : d ∣ A.natAbs * (X0 k) ^ 3 := by
      have h : d ∣ (A * (X0 k : ℤ) ^ 3).natAbs := QQ _ _
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    have hd2 : d ∣ B.natAbs * (Y0 k) ^ 3 := by
      have h : d ∣ (B * (Y0 k : ℤ) ^ 3).natAbs := Qv (QK _ _) (QQ _ _)
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    have hd3 : d ∣ C_int.natAbs * (Z0 k) ^ 3 := by
      have h : d ∣ (C_int * (Z0 k : ℤ) ^ 3).natAbs := Qv (QK _ _) (QK _ _)
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    have zg : 0 < A.natAbs * B.natAbs * C_int.natAbs :=
      Zv (Zv (Int.natAbs_pos.2 y3) (Int.natAbs_pos.2 jt)) (Int.natAbs_pos.2 y2)
    have ui : d ∣ (A.natAbs * B.natAbs * C_int.natAbs) * (seq (φ1 k)).1 := by
      rw [nh k]
      exact Qv hd1 ⟨B.natAbs * C_int.natAbs * rx.val, by ring⟩
    have uh : d ∣ (A.natAbs * B.natAbs * C_int.natAbs) * (seq (φ1 k)).2.1 := by
      rw [cb k]
      exact Qv hd2 ⟨A.natAbs * C_int.natAbs * ry.val, by ring⟩
    have ug : d ∣ (A.natAbs * B.natAbs * C_int.natAbs) * (seq (φ1 k)).2.2 := by
      rw [nf k]
      exact Qv hd3 ⟨A.natAbs * B.natAbs * rz.val, by ring⟩
    have b93 : d ∣ (A.natAbs * B.natAbs * C_int.natAbs) *
        Nat.gcd (seq (φ1 k)).1 (Nat.gcd (seq (φ1 k)).2.1 (seq (φ1 k)).2.2) := by
      rw [← XJ, ← XJ]
      exact ZD ui (ZD uh ug)
    have ye : 0 < Nat.gcd (seq (φ1 k)).1 (Nat.gcd (seq (φ1 k)).2.1 (seq (φ1 k)).2.2) :=
      Zf _ (m6 (φ1 k)).1.1
    have xv : d ≤ (A.natAbs * B.natAbs * C_int.natAbs) *
        Nat.gcd (seq (φ1 k)).1 (Nat.gcd (seq (φ1 k)).2.1 (seq (φ1 k)).2.2) :=
      QG (Zv zg ye) b93
    exact Qc xv (Qc (QE _ (m6 (φ1 k)).2.2.2.2) (Qk _ _))
  let H0 : ℕ → ℕ := λ k ↦
    max (A * (X0 k : ℤ) ^ 3).natAbs (max (B * (Y0 k : ℤ) ^ 3).natAbs (C_int * (Z0 k : ℤ) ^ 3).natAbs)
  have ds          : Filter.Tendsto H0 Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    have yh : { k : ℕ | H0 k < M }.Finite := by
      let box : Set (ℕ × ℕ × ℕ) :=
        (Set.Iic (rx.val * M)) ×ˢ ((Set.Iic (ry.val * M)) ×ˢ (Set.Iic (rz.val * M)))
      have yo : box.Finite :=
        (Set.finite_Iic _).prod ((Set.finite_Iic _).prod (Set.finite_Iic _))
      have e44 : Function.Injective (λ k ↦ seq (φ1 k)) := wp.comp hφ1_mono.injective
      refine (yo.preimage (e44.injOn)).subset ?_
      intro k hk
      simp only [Set.mem_setOf_eq] at hk
      simp only [Set.mem_preimage, box, Set.mem_prod, Set.mem_Iic]
      have hx3 : (X0 k) ^ 3 ≤ H0 k := by
        have h1 : (X0 k) ^ 3 ≤ A.natAbs * (X0 k) ^ 3 := Q5 _ (Int.natAbs_pos.2 y3)
        have h2 : A.natAbs * (X0 k) ^ 3 = (A * (X0 k : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
        exact Qc h1 (h2 ▸ Ql _ _)
      have hy3 : (Y0 k) ^ 3 ≤ H0 k := by
        have h1 : (Y0 k) ^ 3 ≤ B.natAbs * (Y0 k) ^ 3 := Q5 _ (Int.natAbs_pos.2 jt)
        have h2 : B.natAbs * (Y0 k) ^ 3 = (B * (Y0 k : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
        exact Qc h1 (h2 ▸ Qc (Ql _ _) (Qk _ _))
      have hz3 : (Z0 k) ^ 3 ≤ H0 k := by
        have h1 : (Z0 k) ^ 3 ≤ C_int.natAbs * (Z0 k) ^ 3 := Q5 _ (Int.natAbs_pos.2 y2)
        have h2 : C_int.natAbs * (Z0 k) ^ 3 = (C_int * (Z0 k : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
        exact Qc h1 (h2 ▸ Qc (Qk _ _) (Qk _ _))
      refine ⟨?_, ?_, ?_⟩
      · rw [nh k]; exact QE _ (Qc hx3 (QW hk))
      · rw [cb k]; exact QE _ (Qc hy3 (QW hk))
      · rw [nf k]; exact QE _ (Qc hz3 (QW hk))
    obtain ⟨K, hK⟩ := yh.bddAbove
    refine ⟨K + 1, λ k hk ↦ ?_⟩
    by_contra d0
    push_neg at d0
    have := hK d0
    omega
  obtain ⟨K_start, yy⟩ := (Filter.tendsto_atTop_atTop.1 ds) 2
  let X1 : ℕ → ℕ := λ k ↦ X0 (k + K_start)
  let Y1 : ℕ → ℕ := λ k ↦ Y0 (k + K_start)
  let Z1 : ℕ → ℕ := λ k ↦ Z0 (k + K_start)
  let H1 : ℕ → ℕ := λ k ↦ H0 (k + K_start)
  have r4 : ∀ k, 2 ≤ H1 k := λ k ↦ yy (k + K_start) (by omega)
  have y6 : Filter.Tendsto H1 Filter.atTop Filter.atTop :=
    ds.comp (Filter.tendsto_add_atTop_nat K_start)
  let g_val : ℕ → ℕ := λ k ↦
    Nat.gcd (A * (X1 k : ℤ) ^ 3).natAbs (Nat.gcd (B * (Y1 k : ℤ) ^ 3).natAbs (C_int * (Z1 k : ℤ) ^ 3).natAbs)
  let e_val : ℕ → S1 → ℕ := λ k p ↦
    (B * (Y1 k : ℤ) ^ 3).natAbs.factorization p.1 - (g_val k).factorization p.1
  let lam : ℕ → Option S1 → ℝ := λ k v ↦
    match v with
    | none => (Real.log (H1 k : ℝ) - Real.log ((B * (Y1 k : ℤ) ^ 3).natAbs : ℝ)) / Real.log (H1 k : ℝ)
    | some p => ((e_val k p : ℝ) * Real.log (p.1 : ℝ)) / Real.log (H1 k : ℝ)
  have f4 : ∀ k, 0 < Real.log (H1 k : ℝ) := λ k ↦
    Zo (by exact_mod_cast (show 1 < H1 k by have := r4 k; omega))
  have g6 : ∀ k, 0 < (B * (Y1 k : ℤ) ^ 3).natAbs := λ k ↦
    Int.natAbs_pos.2 (QR jt (Qy 3 (by exact_mod_cast (vt (k + K_start)).1.ne')))
  have dg : ∀ k, 0 < (A * (X1 k : ℤ) ^ 3).natAbs := λ k ↦
    Int.natAbs_pos.2 (QR y3 (Qy 3 (by exact_mod_cast (gk (k + K_start)).1.ne')))
  have u4 : ∀ k, 0 < (C_int * (Z1 k : ℤ) ^ 3).natAbs := λ k ↦
    Int.natAbs_pos.2 (QR y2 (Qy 3 (by exact_mod_cast (gi (k + K_start)).1.ne')))
  have bs : ∀ k, 0 < g_val k := λ k ↦ Zf _ (dg k)
  have a04 : ∀ k, g_val k ≤ g0 := λ k ↦ yf (k + K_start)
  have jb : ∀ k, g_val k ∣ (B * (Y1 k : ℤ) ^ 3).natAbs := λ k ↦
    Qv (QK _ _) (QQ _ _)
  have v7 : ∀ k (p : S1), (g_val k).factorization p.1 ≤ (B * (Y1 k : ℤ) ^ 3).natAbs.factorization p.1 :=
    λ k p ↦ (ZW (bs k).ne' (g6 k).ne').2 (jb k) p.1
  have ap       : ∀ k, lam k ∈ Set.pi Set.univ (λ _ : Option S1 ↦ Set.Icc (0 : ℝ) 1) := by
    intro k v _
    have p7 := f4 k
    cases v with
    | none =>
      dsimp [lam]
      have c41 : (B * (Y1 k : ℤ) ^ 3).natAbs ≤ H1 k := Qc (Ql _ _) (Qk _ _)
      have f01 : Real.log ((B * (Y1 k : ℤ) ^ 3).natAbs : ℝ) ≤ Real.log (H1 k : ℝ) :=
        Q3 (by exact_mod_cast g6 k) (by exact_mod_cast c41)
      have f00 : 0 ≤ Real.log ((B * (Y1 k : ℤ) ^ 3).natAbs : ℝ) :=
        Q6 (by exact_mod_cast (g6 k : 1 ≤ _))
      exact ⟨ZJ (by linarith) p7.le, (div_le_one p7).2 (by linarith)⟩
    | some p =>
      dsimp [lam]
      have b55 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (b7 p.1 p.2).one_lt.le
      have et : 0 ≤ Real.log (p.1 : ℝ) := Q6 b55
      refine ⟨ZJ (Qt (Qe _) et) p7.le, ?_⟩
      rw [div_le_one p7]
      have rm : e_val k p ≤ (B * (Y1 k : ℤ) ^ 3).natAbs.factorization p.1 := Nat.sub_le _ _
      have wv : p.1 ^ (e_val k p) ∣ (B * (Y1 k : ℤ) ^ 3).natAbs :=
        Qv (Nat.pow_dvd_pow _ rm) (Nat.ordProj_dvd _ _)
      have a42 : p.1 ^ (e_val k p) ≤ H1 k :=
        Qc (QG (g6 k) wv) (Qc (Ql _ _) (Qk _ _))
      have xp : (e_val k p : ℝ) * Real.log (p.1 : ℝ) = Real.log (((p.1 ^ (e_val k p) : ℕ) : ℝ)) := by
        push_cast; rw [Real.log_pow]
      rw [xp]
      exact Q3 (by exact_mod_cast Zs (b7 p.1 p.2).pos _) (by exact_mod_cast a42)
  have xx       : ∀ k, ∑ v : Option S1, lam k v = 1 - Real.log (g_val k : ℝ) / Real.log (H1 k : ℝ) := by
    intro k
    rw [XC]
    dsimp [lam]
    have p7 := (f4 k).ne'
    have d56 : B.natAbs.primeFactors ⊆ S1 := λ p hp ↦ by simp [S1, hp]
    have wh : ∀ p, p.Prime → p ∣ (B * (Y1 k : ℤ) ^ 3).natAbs → p ∈ S1 :=
      wu B jt d56 (Y1 k) (vt (k + K_start))
    have d12 : ∀ p, p.Prime → p ∣ g_val k → p ∈ S1 :=
      λ p hp hd ↦ wh p hp (Qv hd (jb k))
    have b74 := log_nat_eq_sum_factorization (g6 k) wh b7
    have c98 := log_nat_eq_sum_factorization (bs k) d12 b7
    have b29    : ∑ p ∈ S1.attach, ((e_val k p : ℝ) * Real.log (p.1 : ℝ)) =
        Real.log ((B * (Y1 k : ℤ) ^ 3).natAbs : ℝ) - Real.log (g_val k : ℝ) := by
      rw [b74, c98, ← Z7, ← Finset.sum_attach S1]
      apply QH rfl
      intro p _
      have e4 : (e_val k p : ℝ) = ((B * (Y1 k : ℤ) ^ 3).natAbs.factorization p.1 : ℝ) -
          ((g_val k).factorization p.1 : ℝ) := by
        dsimp [e_val]; rw [QT (v7 k p)]
      rw [e4]; ring
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, b29]
    field_simp
    ring
  have sd : IsCompact (Set.pi Set.univ (λ _ : Option S1 ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (λ _ ↦ isCompact_Icc)
  obtain ⟨lam_star, je, φ2, dv, y4⟩ := sd.tendsto_subseq ap
  have o6        : ∑ v : Option S1, lam_star v = 1 := by
    have h1 : Filter.Tendsto (λ k ↦ ∑ v : Option S1, lam (φ2 k) v) Filter.atTop
        (nhds (∑ v : Option S1, lam_star v)) :=
      tendsto_finset_sum _ (λ v _ ↦ (Q9 v).continuousAt.tendsto.comp y4)
    have h2 : Filter.Tendsto (λ k ↦ 1 - Real.log (g_val (φ2 k) : ℝ) / Real.log (H1 (φ2 k) : ℝ))
        Filter.atTop (nhds 1) := by
      have d20 : Filter.Tendsto (λ k ↦ Real.log (g_val (φ2 k) : ℝ) / Real.log (H1 (φ2 k) : ℝ))
          Filter.atTop (nhds 0) := by
        have ci : Filter.Tendsto (λ k ↦ Real.log (H1 (φ2 k) : ℝ)) Filter.atTop Filter.atTop :=
          Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (y6.comp dv.tendsto_atTop))
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.1 ci) ((Real.log (g0 : ℝ) + 1) / ε)
        refine ⟨N, λ k hk ↦ ?_⟩
        rw [Z6, sub_zero, Q2 (ZJ (Q6 (by exact_mod_cast bs _)) (f4 _).le)]
        have d73 : Real.log (g_val (φ2 k) : ℝ) ≤ Real.log (g0 : ℝ) :=
          Q3 (by exact_mod_cast bs _) (by exact_mod_cast a04 _)
        have p7 := f4 (φ2 k)
        have aw := hN k hk
        rw [div_lt_iff₀ p7]
        have b3 : (Real.log (g0 : ℝ) + 1) / ε * ε ≤ Real.log (H1 (φ2 k) : ℝ) * ε :=
          Qa aw hε.le
        rw [div_mul_cancel₀ _ hε.ne'] at b3
        linarith
      simpa using ZI.sub d20
    have b86 : (λ k ↦ ∑ v : Option S1, lam (φ2 k) v) =
        (λ k ↦ 1 - Real.log (g_val (φ2 k) : ℝ) / Real.log (H1 (φ2 k) : ℝ)) :=
      funext (λ k ↦ xx (φ2 k))
    rw [b86] at h1
    exact X6 h1 h2
  let T_fin : Finset S1 := Finset.univ.filter (λ p ↦ 0 < lam_star (some p))
  have oi          : ∃ K_e : ℕ, ∀ k ≥ K_e, ∀ p ∈ T_fin, 4 ≤ e_val (φ2 k) p := by
    have bk   : ∀ p ∈ T_fin, ∃ Kp, ∀ k ≥ Kp, 4 ≤ e_val (φ2 k) p := by
      intro p hp
      have f38 : 0 < lam_star (some p) := (QM.1 hp).2
      have qj : Filter.Tendsto (λ k ↦ lam (φ2 k) (some p)) Filter.atTop (nhds (lam_star (some p))) :=
        (Q9 (some p)).continuousAt.tendsto.comp y4
      obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.1 qj) (lam_star (some p) / 2) (by linarith)
      have ci : Filter.Tendsto (λ k ↦ Real.log (H1 (φ2 k) : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (y6.comp dv.tendsto_atTop))
      obtain ⟨K2, hK2⟩ := (Filter.tendsto_atTop_atTop.1 ci) (8 * Real.log (p.1 : ℝ) / lam_star (some p))
      refine ⟨max K1 K2, λ k hk ↦ ?_⟩
      have h1 := hK1 k (Qc (Ql _ _) hk)
      rw [Z6] at h1
      have r2 : lam_star (some p) / 2 < lam (φ2 k) (some p) := by have := (Xn.1 h1).1; linarith
      dsimp [lam] at r2
      have p7 := f4 (φ2 k)
      rw [lt_div_iff₀ p7] at r2
      have up : 0 < Real.log (p.1 : ℝ) := Zo (by exact_mod_cast (b7 p.1 p.2).one_lt)
      have h2 := hK2 k (Qc (Qk _ _) hk)
      have b3 : (lam_star (some p) / 2) * (8 * Real.log (p.1 : ℝ) / lam_star (some p)) ≤
          (lam_star (some p) / 2) * Real.log (H1 (φ2 k) : ℝ) :=
        Qb h2 (by linarith)
      have qo : (lam_star (some p) / 2) * (8 * Real.log (p.1 : ℝ) / lam_star (some p)) = 4 * Real.log (p.1 : ℝ) := by
        field_simp; ring
      rw [qo] at b3
      have e31 : (4 : ℝ) * Real.log (p.1 : ℝ) < (e_val (φ2 k) p : ℝ) * Real.log (p.1 : ℝ) := QI b3 r2
      have d16 : (4 : ℝ) < (e_val (φ2 k) p : ℝ) := lt_of_mul_lt_mul_right e31 up.le
      have : 4 < e_val (φ2 k) p := by exact_mod_cast d16
      omega
    choose Kp hKp using bk
    refine ⟨T_fin.sup (λ p ↦ if h : p ∈ T_fin then Kp p h else 0), λ k hk p hp ↦ ?_⟩
    have d1 : Kp p hp ≤ T_fin.sup (λ q ↦ if h : q ∈ T_fin then Kp q h else 0) := by
      have := Xg (f := λ q ↦ if h : q ∈ T_fin then Kp q h else 0) hp
      simpa [hp] using this
    exact hKp p hp k (Qc d1 hk)
  obtain ⟨K_e, c33⟩ := oi
  have ag       : ∀ k ≥ K_e, ∀ p ∈ T_fin,
      (X1 (φ2 k)).factorization p.1 ≤ g0 ∧ (Z1 (φ2 k)).factorization p.1 ≤ g0 ∧
      (C_int * (Z1 (φ2 k) : ℤ) ^ 3).natAbs.factorization p.1 = (g_val (φ2 k)).factorization p.1 := by
    intro k hk p hp
    have he4 := c33 k hk p hp
    have b4 := b7 p.1 p.2
    set m := φ2 k
    set vg := (g_val m).factorization p.1
    set vA := (A * (X1 m : ℤ) ^ 3).natAbs.factorization p.1
    set vB := (B * (Y1 m : ℤ) ^ 3).natAbs.factorization p.1
    set vC := (C_int * (Z1 m : ℤ) ^ 3).natAbs.factorization p.1
    have fk     : vg = min vA (min vB vC) := by
      dsimp [vg, g_val, vA, vB, vC]
      rw [Xt (dg m).ne' (Zf _ (g6 m)).ne',
          Xt (g6 m).ne' (u4 m).ne']
      simp
    have be : vg < vB := by dsimp [e_val] at he4; omega
    have iu        : vA = vC := by
      have g36 := x5 (m + K_start)
      by_contra d5
      rcases ZZ d5 with d0 | n0
      · have d64 : vA < vB := by
          by_contra h
          have d1 : vB ≤ vA := by omega
          have fx : min vB vC = vB := Xy (by omega)
          have fw : min vA vB = vB := ZO d1
          rw [fk, fx, fw] at be
          omega
        have hdB : (p.1 : ℤ) ^ (vA + 1) ∣ B * (Y1 m : ℤ) ^ 3 :=
          Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (b4.pow_dvd_iff_le_factorization (g6 m).ne').2 (by omega : vA + 1 ≤ vB))
        have hdC : (p.1 : ℤ) ^ (vA + 1) ∣ C_int * (Z1 m : ℤ) ^ 3 :=
          Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (b4.pow_dvd_iff_le_factorization (u4 m).ne').2 (by omega : vA + 1 ≤ vC))
        have hdA : (p.1 : ℤ) ^ (vA + 1) ∣ A * (X1 m : ℤ) ^ 3 := by
          have : A * (X1 m : ℤ) ^ 3 = C_int * (Z1 m : ℤ) ^ 3 - B * (Y1 m : ℤ) ^ 3 := by dsimp [X1, Y1, Z1]; linarith
          rw [this]; exact Zm hdC hdB
        have g61 : vA + 1 ≤ vA :=
          (b4.pow_dvd_iff_le_factorization (dg m).ne').1 (by have := Int.natAbs_dvd_natAbs.2 hdA; simpa [Int.natAbs_pow] using this)
        omega
      · have it : vC < vB := by
          by_contra h
          have d1 : vB ≤ vC := by omega
          have fx : min vB vC = vB := Xy d1
          have fw : min vA vB = vB := ZO (by omega)
          rw [fk, fx, fw] at be
          omega
        have hdB : (p.1 : ℤ) ^ (vC + 1) ∣ B * (Y1 m : ℤ) ^ 3 :=
          Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (b4.pow_dvd_iff_le_factorization (g6 m).ne').2 (by omega : vC + 1 ≤ vB))
        have hdA : (p.1 : ℤ) ^ (vC + 1) ∣ A * (X1 m : ℤ) ^ 3 :=
          Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (b4.pow_dvd_iff_le_factorization (dg m).ne').2 (by omega : vC + 1 ≤ vA))
        have hdC : (p.1 : ℤ) ^ (vC + 1) ∣ C_int * (Z1 m : ℤ) ^ 3 := by
          have : C_int * (Z1 m : ℤ) ^ 3 = A * (X1 m : ℤ) ^ 3 + B * (Y1 m : ℤ) ^ 3 := by dsimp [X1, Y1, Z1]; linarith
          rw [this]; exact ZP hdA hdB
        have g60 : vC + 1 ≤ vC :=
          (b4.pow_dvd_iff_le_factorization (u4 m).ne').1 (by have := Int.natAbs_dvd_natAbs.2 hdC; simpa [Int.natAbs_pow] using this)
        omega
    have it : vC < vB := by
      by_contra h
      have d1 : vB ≤ vC := by omega
      have fx : min vB vC = vB := Xy d1
      have fw : min vA vB = vB := ZO (by omega)
      rw [fk, fx, fw] at be
      omega
    have bf : vC = vg := by
      rw [fk, iu, ZO (QW it), min_self]
    have tg : vA = vg := by rw [iu, bf]
    have ir : vg ≤ g0 := by
      have h1 : vg < 2 ^ vg := X8
      have h2 : 2 ^ vg ≤ p.1 ^ vg := Nat.pow_le_pow_left b4.two_le vg
      have h3 : p.1 ^ vg ≤ g_val m := QG (bs m) (Nat.ordProj_dvd _ _)
      have h4 := a04 m
      omega
    have b16    : (X1 m).factorization p.1 ≤ vA := by
      dsimp [vA, X1]
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
          Xs (Int.natAbs_ne_zero.2 y3) (Qy 3 (gk (m + K_start)).1.ne'),
          Xr]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    have b15    : (Z1 m).factorization p.1 ≤ vC := by
      dsimp [vC, Z1]
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
          Xs (Int.natAbs_ne_zero.2 y2) (Qy 3 (gi (m + K_start)).1.ne'),
          Xr]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    exact ⟨Qc b16 (tg ▸ ir), Qc b15 (bf ▸ ir), bf⟩
  let shift : ℕ → ℕ := λ k ↦ φ2 (k + K_e)
  have oe : StrictMono shift := dv.comp (λ _ _ h ↦ by omega)
  let modData : ℕ → (p : S1) → Fin (g0 + 1) × Fin (g0 + 1) × ZMod (9 * p.1) × ZMod (9 * p.1) :=
    λ   k p ↦
      if hp : p ∈ T_fin then
        (⟨(X1 (shift k)).factorization p.1, by dsimp only [shift]; have := (ag (k + K_e) (by omega) p hp).1; omega⟩,
         ⟨(Z1 (shift k)).factorization p.1, by dsimp only [shift]; have := (ag (k + K_e) (by omega) p hp).2.1; omega⟩,
         ((redPart (X1 (shift k)) p.1 : ℕ) : ZMod (9 * p.1)),
         ((redPart (Z1 (shift k)) p.1 : ℕ) : ZMod (9 * p.1)))
      else (⟨0, by omega⟩, ⟨0, by omega⟩, 0, 0)
  haveI : ∀ p : S1, NeZero (9 * p.1) := λ p ↦ ⟨by have := (b7 p.1 p.2).ne_zero; omega⟩
  obtain ⟨d_star, φ3, ju, r9⟩ := extract_subseq_of_finite modData
  let idx : ℕ → ℕ := λ k ↦ shift (φ3 k)
  have uy : StrictMono idx := oe.comp ju
  have mn : Filter.Tendsto (λ k ↦ lam (idx k)) Filter.atTop (nhds lam_star) :=
    y4.comp ((Filter.tendsto_add_atTop_nat K_e).comp ju.tendsto_atTop)
  have mo : Filter.Tendsto (λ k ↦ H1 (idx k)) Filter.atTop Filter.atTop :=
    y6.comp uy.tendsto_atTop
  let s_card : ℕ := Fintype.card (Option S1)
  have tr : 0 < s_card := XL
  let δ : ℝ := 1 / (100 * (s_card : ℝ))
  have y8 : 0 < δ := by dsimp [δ]; positivity
  have vf : ∃ K_cl, ∀ k ≥ K_cl, ∀ v : Option S1, |lam (idx k) v - lam_star v| < δ := by
    have bk : ∀ v : Option S1, ∃ Kv, ∀ k ≥ Kv, |lam (idx k) v - lam_star v| < δ := λ v ↦ by
      have ht := (Q9 v).continuousAt.tendsto.comp mn
      obtain ⟨Kv, hKv⟩ := (Metric.tendsto_atTop.1 ht) δ y8
      exact ⟨Kv, λ k hk ↦ by simpa [Z6] using hKv k hk⟩
    choose Kv hKv using bk
    exact ⟨Finset.univ.sup Kv, λ k hk v ↦ hKv v k (Qc (Xg (Zl v)) hk)⟩
  obtain ⟨K_cl, js⟩ := vf
  have od          : ∃ K_z, ∀ k ≥ K_z, 0 < lam_star none →
      |(B * (Y1 (idx k) : ℤ) ^ 3 : ℚ) / (C_int * (Z1 (idx k) : ℤ) ^ 3 : ℚ)| ≤ 1 / 4 ∧
      (H1 (idx k) : ℝ) / 2 ≤ ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by
    by_cases f8 : 0 < lam_star none
    · have ht := (Q9 (none : Option S1)).continuousAt.tendsto.comp mn
      obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.1 ht) (lam_star none / 2) (by linarith)
      have ci : Filter.Tendsto (λ k ↦ Real.log (H1 (idx k) : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp mo)
      obtain ⟨K2, hK2⟩ := (Filter.tendsto_atTop_atTop.1 ci) (2 * Real.log 10 / lam_star none)
      refine ⟨max K1 K2, λ k hk _ ↦ ?_⟩
      have h1 := hK1 k (Qc (Ql _ _) hk)
      simp only [Function.comp_apply, Z6] at h1
      have r2 : lam_star none / 2 < lam (idx k) none := by have := (Xn.1 h1).1; linarith
      dsimp [lam] at r2
      have p7 := f4 (idx k)
      rw [lt_div_iff₀ p7] at r2
      have h2 := hK2 k (Qc (Qk _ _) hk)
      have b3 : (lam_star none / 2) * (2 * Real.log 10 / lam_star none) ≤
          (lam_star none / 2) * Real.log (H1 (idx k) : ℝ) :=
        Qb h2 (by linarith)
      have qo : (lam_star none / 2) * (2 * Real.log 10 / lam_star none) = Real.log 10 := by field_simp
      rw [qo] at b3
      have c99 : Real.log 10 < Real.log (H1 (idx k) : ℝ) - Real.log ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) :=
        QI b3 r2
      have g18 : 10 * ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) < (H1 (idx k) : ℝ) := by
        have c85 : (0 : ℝ) < ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by exact_mod_cast g6 (idx k)
        have b84 := Real.exp_lt_exp.2 (show Real.log (10 * ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ)) < Real.log (H1 (idx k) : ℝ) by
          rw [QF (by norm_num) c85.ne']; linarith)
        rw [Real.exp_log (by positivity), Real.exp_log (by exact_mod_cast (show 0 < H1 (idx k) by have := r4 (idx k); omega))] at b84
        exact b84
      have g37 := x5 (idx k + K_start)
      have f07     : (H1 (idx k) : ℝ) - ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) ≤ ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by
        have c67   : ((A * (X1 (idx k) : ℤ) ^ 3).natAbs : ℝ) ≤
            ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) + ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by
          have e4 : A * (X1 (idx k) : ℤ) ^ 3 = C_int * (Z1 (idx k) : ℤ) ^ 3 - B * (Y1 (idx k) : ℤ) ^ 3 := by
            dsimp [X1, Y1, Z1]; linarith
          have e3 : (A * (X1 (idx k) : ℤ) ^ 3).natAbs ≤
              (C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs + (B * (Y1 (idx k) : ℤ) ^ 3).natAbs := by
            rw [e4]; exact Int.natAbs_sub_le _ _
          exact_mod_cast e3
        have d50 : (H1 (idx k) : ℝ) = max ((A * (X1 (idx k) : ℤ) ^ 3).natAbs : ℝ)
            (max ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ)) := by
          dsimp [H1, H0, X1, Y1, Z1]; push_cast; rfl
        rw [d50]
        have : max ((A * (X1 (idx k) : ℤ) ^ 3).natAbs : ℝ)
            (max ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ)) ≤
            ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) + ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) :=
          Zx c67 (Zx (by linarith) (by linarith))
        linarith
      have d55 : (H1 (idx k) : ℝ) / 2 ≤ ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by linarith
      refine ⟨?_, d55⟩
      have uf        : 4 * (B * (Y1 (idx k) : ℤ) ^ 3).natAbs ≤ (C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs := by
        have hr : (4 : ℝ) * ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) ≤
            ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by linarith
        exact_mod_cast hr
      have e96 : 4 * ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℚ) ≤
          ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℚ) := by exact_mod_cast uf
      have d54 : (0 : ℚ) < ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℚ) := by exact_mod_cast u4 (idx k)
      have a52     : |(B * (Y1 (idx k) : ℤ) ^ 3 : ℚ)| = ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℚ) := by
        rw [show (B * (Y1 (idx k) : ℤ) ^ 3 : ℚ) = ((B * (Y1 (idx k) : ℤ) ^ 3 : ℤ) : ℚ) by push_cast; rfl,
            ← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
      have a75     : |(C_int * (Z1 (idx k) : ℤ) ^ 3 : ℚ)| = ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℚ) := by
        rw [show (C_int * (Z1 (idx k) : ℤ) ^ 3 : ℚ) = ((C_int * (Z1 (idx k) : ℤ) ^ 3 : ℤ) : ℚ) by push_cast; rfl,
            ← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [abs_div, a52, a75, div_le_iff₀ d54]
      linarith
    · exact ⟨0, λ _ _ h ↦ absurd h f8⟩
  obtain ⟨K_z, c32⟩ := od
  have uq : Filter.Tendsto (λ k ↦ Real.log (H1 (idx k) : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp mo)
  obtain ⟨K_big, c34⟩ := (Filter.tendsto_atTop_atTop.1 uq) (10 * Real.log (10 ^ 20 : ℝ))
  let k0 : ℕ := max K_cl (max K_z K_big)
  obtain ⟨K_1, e68⟩ := (Filter.tendsto_atTop_atTop.1 mo) ((H1 (idx k0)) ^ 100)
  let k1 : ℕ := max (k0 + 1) K_1
  have ml : K_cl ≤ k0 := Ql _ _
  have uw : K_cl ≤ k1 := Qc ml (by omega)
  have zz : K_z ≤ k0 := Qc (Ql _ _) (Qk _ _)
  have d07 : K_z ≤ k1 := Qc zz (by omega)
  have s7 : Real.log (10 ^ 20 : ℝ) ≤ Real.log (H1 (idx k0) : ℝ) / 10 := by
    have h : 10 * Real.log (10 ^ 20 : ℝ) ≤ Real.log (H1 (idx k0) : ℝ) :=
      c34 k0 (Qc (Qk _ _) (Qk _ _))
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10), Zd]
    exact h
  have fe : (H1 (idx k0)) ^ 100 ≤ H1 (idx k1) := e68 k1 (Qk _ _)
  set m0 := idx k0
  set m1 := idx k1
  have fm : ∀ p ∈ T_fin, (X1 m0).factorization p.1 = (X1 m1).factorization p.1 := by
    intro p hp
    have h0 := congrArg (λ f ↦ (f p).1.val) (r9 k0)
    have h1 := congrArg (λ f ↦ (f p).1.val) (r9 k1)
    have b2 := h0.trans h1.symm
    dsimp [modData] at b2; rw [Z4 hp, Z4 hp] at b2; exact b2
  have fl : ∀ p ∈ T_fin, (Z1 m0).factorization p.1 = (Z1 m1).factorization p.1 := by
    intro p hp
    have h0 := congrArg (λ f ↦ (f p).2.1.val) (r9 k0)
    have h1 := congrArg (λ f ↦ (f p).2.1.val) (r9 k1)
    have b2 := h0.trans h1.symm
    dsimp [modData] at b2; rw [Z4 hp, Z4 hp] at b2; exact b2
  have eg : ∀ p ∈ T_fin, ((redPart (X1 m0) p.1 : ℕ) : ZMod (9 * p.1)) =
      ((redPart (X1 m1) p.1 : ℕ) : ZMod (9 * p.1)) := by
    intro p hp
    have h0 := congrArg (λ f ↦ (f p).2.2.1) (r9 k0)
    have h1 := congrArg (λ f ↦ (f p).2.2.1) (r9 k1)
    have b2 := h0.trans h1.symm
    dsimp [modData] at b2; rw [Z4 hp, Z4 hp] at b2; exact b2
  have ef : ∀ p ∈ T_fin, ((redPart (Z1 m0) p.1 : ℕ) : ZMod (9 * p.1)) =
      ((redPart (Z1 m1) p.1 : ℕ) : ZMod (9 * p.1)) := by
    intro p hp
    have h0 := congrArg (λ f ↦ (f p).2.2.2) (r9 k0)
    have h1 := congrArg (λ f ↦ (f p).2.2.2) (r9 k1)
    have b2 := h0.trans h1.symm
    dsimp [modData] at b2; rw [Z4 hp, Z4 hp] at b2; exact b2
  exact sunit3_pair_contra b7 p0 y3 y2
    (gk (m0 + K_start)).1 (gi (m0 + K_start)).1
    (gk (m1 + K_start)).1 (gi (m1 + K_start)).1
    (x5 (m0 + K_start)) (x5 (m1 + K_start))
    (r4 m0) (r4 m1) fe s7
    (g6 m0) (u4 m0) (g6 m1) (u4 m1)
    ⟨Ql _ _, Qc (Ql _ _) (Qk _ _), Qc (Qk _ _) (Qk _ _)⟩
    ⟨Ql _ _, Qc (Ql _ _) (Qk _ _), Qc (Qk _ _) (Qk _ _)⟩
    (λ v ↦ (je v trivial).1) o6 rfl
    fm fl eg ef
    (λ   p hp ↦  by
      have d96 := (ag (φ3 k0 + K_e) (by omega) p hp).2.2
      have d95 := (ag (φ3 k1 + K_e) (by omega) p hp).2.2
      exact ⟨by rw [d96]; exact ZQ (v7 m0 p),
             by rw [d95]; exact ZQ (v7 m1 p),
             c33 (φ3 k0 + K_e) (by omega) p hp⟩)
    (λ   p _ ↦  by
      have na := (Xn.1 (js k0 ml (some p))).1
      have ca := (Xn.1 (js k1 uw (some p))).1
      dsimp [lam, δ, s_card] at na ca
      exact ⟨QW ((lt_div_iff₀ (f4 m0)).1 (by linarith)),
             QW ((lt_div_iff₀ (f4 m1)).1 (by linarith))⟩)
    (λ   f8       ↦  by
      obtain ⟨hz0, hC0⟩ := c32 k0 zz f8
      obtain ⟨fg, hC1⟩ := c32 k1 d07 f8
      have na := (Xn.1 (js k0 ml none)).1
      have ca := (Xn.1 (js k1 uw none)).1
      dsimp [lam, δ, s_card] at na ca
      refine ⟨?_, ?_, hC0, hC1,
             QW ((lt_div_iff₀ (f4 m0)).1 (by linarith)),
             QW ((lt_div_iff₀ (f4 m1)).1 (by linarith))⟩
      · dsimp [m0]; push_cast; exact hz0
      · dsimp [m1]; push_cast; exact fg)
end Part2_SUnit3
def smoothPrimes (K0 : ℕ) : Finset ℕ :=
  (Finset.Icc 2 K0).filter Nat.Prime
lemma smoothPrimes_prime (K0 : ℕ) : ∀ p ∈ smoothPrimes K0, p.Prime := λ _ hp ↦
  (QM.1 hp).2
def IsSm (K0 m : ℕ) : Prop :=
  IsSUnit (smoothPrimes K0) m
lemma isSmooth_of_lpf_le {K0 s : ℕ} (hs : 2 ≤ s) (mg : lpf s ≤ K0) : IsSm K0 s := by
  refine ⟨by omega, λ p hp hd ↦ ?_⟩
  have d1 : p ≤ lpf s := le_lpf_of_prime_dvd hs hp hd
  exact QM.2 ⟨Finset.mem_Icc.2 ⟨hp.two_le, Qc d1 mg⟩, hp⟩
lemma isSmooth_dvd {K0 m d : ℕ} (hm : IsSm K0 m) (hd : d ∣ m) (ro : 0 < d) :
    IsSm K0 d :=
  ⟨ro, λ p hp zu ↦ hm.2 p hp (Qv zu hd)⟩
lemma isSmooth_reduceSum_of_lpf_le {K0 s : ℕ} (hs : 2 ≤ s) (mg : lpf s ≤ K0) :
    IsSm K0 (reduceSum s) :=
  isSmooth_dvd (isSmooth_of_lpf_le hs mg) (reduceSum_dvd s) (by have := two_le_reduceSum hs; omega)
lemma coprime_validMod6 {X Y : ℕ} (f3 : Nat.Coprime X Y) :
    ¬ (X % 6 % 2 = 0 ∧ Y % 6 % 2 = 0) ∧ ¬ (X % 6 % 3 = 0 ∧ Y % 6 % 3 = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    have d2X : 2 ∣ X := by omega
    have d2Y : 2 ∣ Y := by omega
    have := ZD d2X d2Y
    rw [f3.gcd_eq_one] at this
    omega
  · rintro ⟨h1, h2⟩
    have d3X : 3 ∣ X := by omega
    have d3Y : 3 ∣ Y := by omega
    have := ZD d3X d3Y
    rw [f3.gcd_eq_one] at this
    omega
inductive SSt : Type
  | U2 | U1_x | U1_y0 | U1_y1 | U1_y2 | U0_0 | U0_p1 | U0_p2
  deriving DecidableEq
def SSt.all : List SSt :=
  [.U2, .U1_x, .U1_y0, .U1_y1, .U1_y2, .U0_0, .U0_p1, .U0_p2]
lemma SSt.mem_all (sb : SSt) : sb ∈ SSt.all := by
  cases sb <;> decide
inductive SKind : Type
  | pr | p2 | p3_odd | p3_ev | pq | Ib
  deriving DecidableEq
def validMod6 (i j : ℕ) : Bool :=
  i < 6 && j < 6 && !(i % 2 == 0 && j % 2 == 0) && !(i % 3 == 0 && j % 3 == 0)
def negMod6 (x : ℕ) : ℕ :=
  (6 - x % 6) % 6
def smMod6Choices (sm : ℕ) : List ℕ :=
  let ns := negMod6 sm
  if sm == ns then [sm] else [sm, ns]
def prMap : SSt → Option SSt
  | .U2 => some .U2
  | .U1_x => some .U1_y0
  | .U1_y0 => some .U1_y1
  | .U1_y1 => some .U1_y2
  | .U1_y2 => none
  | .U0_0 => some .U0_p1
  | .U0_p1 => some .U0_p2
  | .U0_p2 => none
def ibMap : SSt → SSt
  | .U2 => .U2
  | .U1_x => .U1_y0
  | .U1_y0 => .U2
  | .U1_y1 => .U2
  | .U1_y2 => .U2
  | .U0_0 => .U1_y0
  | .U0_p1 => .U2
  | .U0_p2 => .U2
def smMap : SSt → Option SSt
  | .U2 => some .U1_x
  | .U1_x => some .U0_0
  | .U1_y0 => some .U0_0
  | .U1_y1 => some .U0_0
  | .U1_y2 => some .U0_0
  | .U0_0 => none
  | .U0_p1 => none
  | .U0_p2 => none
structure ASt where
  i : ℕ
  j : ℕ
  sb : SSt
  deriving DecidableEq
def allMod6Pairs : List (ℕ × ℕ) :=
  (List.range 6).flatMap λ i ↦
    (List.range 6).filterMap λ j ↦
      if validMod6 i j then some (i, j) else none
def allAutoStates : List ASt :=
  allMod6Pairs.flatMap λ p ↦
    SSt.all.map λ sb ↦ ⟨p.1, p.2, sb⟩
lemma mem_allMod6Pairs_iff (i j : ℕ) : (i, j) ∈ allMod6Pairs ↔ validMod6 i j = true := by
  simp only [allMod6Pairs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    by_cases hv : validMod6 a b = true
    · rw [Qz hv] at h; cases h; exact hv
    · rw [QN hv] at h; cases h
  · intro hv
    have hi : i < 6 := by
      unfold validMod6 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1.1
    have hj : j < 6 := by
      unfold validMod6 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1.2
    exact ⟨i, hi, j, hj, by simp [hv]⟩
lemma mem_allAutoStates_iff (st : ASt) :
    st ∈ allAutoStates ↔ validMod6 st.i st.j = true := by
  simp only [allAutoStates, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hp, sb, _, h⟩
    rw [mem_allMod6Pairs_iff] at hp
    cases h; exact hp
  · intro hv
    exact ⟨(st.i, st.j), (mem_allMod6Pairs_iff _ _).2 hv, st.sb, SSt.mem_all st.sb, by cases st; rfl⟩
def nonIbEdges (st : ASt) : List (ASt × SKind) :=
  let sm := (st.i + st.j) % 6
  let prList : List (ASt × SKind) :=
    if (sm == 1 || sm == 5) && validMod6 st.j sm then
      match prMap st.sb with
      | some nsb => [(⟨st.j, sm, nsb⟩, .pr)]
      | none => []
    else []
  let smList : List (ASt × SKind) :=
    match smMap st.sb with
    | none => []
    | some nsb =>
      let p2List : List (ASt × SKind) :=
        if sm == 2 || sm == 4 then
          let zm := if sm == 2 then 4 else 2
          if validMod6 st.j zm then [(⟨st.j, zm, nsb⟩, .p2)] else []
        else []
      let p3List : List (ASt × SKind) :=
        if sm == 3 then
          if validMod6 st.j 3 then [(⟨st.j, 3, nsb⟩, .p3_odd)] else []
        else if sm == 0 then
          ([0, 2, 4].filter (validMod6 st.j)).map (λ zm ↦ (⟨st.j, zm, nsb⟩, .p3_ev))
        else []
      let pqList : List (ASt × SKind) :=
        ((smMod6Choices sm).filter (validMod6 st.j)).map (λ zm ↦ (⟨st.j, zm, nsb⟩, .pq))
      p2List ++ p3List ++ pqList
  prList ++ smList
def ibEdges (st : ASt) : List ASt :=
  let sm := (st.i + st.j) % 6
  ((smMod6Choices sm).filter (validMod6 st.j)).map (λ zm ↦ ⟨st.j, zm, ibMap st.sb⟩)
def stateLevel : SSt → ℕ
  | .U2 => 2
  | .U1_x | .U1_y0 | .U1_y1 | .U1_y2 => 1
  | .U0_0 | .U0_p1 | .U0_p2 => 0
def prCap (i j : ℕ) : ℕ :=
  if (i + j) % 6 == 1 || (i + j) % 6 == 5 then
    if (i + 2 * j) % 6 == 1 || (i + 2 * j) % 6 == 5 then 2 else 1
  else 0
def dagRank (st : ASt) : ℕ :=
  3 * stateLevel st.sb + prCap st.i st.j
lemma dagRank_le_eight (st : ASt) : dagRank st ≤ 8 := by
  unfold dagRank prCap stateLevel
  cases st.sb <;> dsimp only <;> split_ifs <;> omega
lemma dag_nonIb_check :
    allAutoStates.all (λ st ↦
      (nonIbEdges st).all (λ e ↦ decide (dagRank e.1 < dagRank st) && validMod6 e.1.i e.1.j)) = true := by
  decide
lemma dag_ib_valid_check :
    allAutoStates.all (λ st ↦ (ibEdges st).all (λ st' ↦ validMod6 st'.i st'.j)) = true := by
  decide
lemma dagRank_lt_of_mem_nonIb {st : ASt} (hv : validMod6 st.i st.j = true)
    {e : ASt × SKind} (he : e ∈ nonIbEdges st) :
    dagRank e.1 < dagRank st ∧ validMod6 e.1.i e.1.j = true := by
  have h1 := QA.1 dag_nonIb_check st ((mem_allAutoStates_iff st).2 hv)
  have h2 := QA.1 h1 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2
lemma pow_two_of_lpf_eq_two {s : ℕ} (hs : 2 ≤ s) (i7 : ¬ s.Prime) (mg : lpf s = 2) :
    ∃ m : ℕ, 2 ≤ m ∧ s = 2 ^ m := by
  have ik   : ∀ n, 1 ≤ n → (∀ p, p.Prime → p ∣ n → p = 2) → ∃ m, n = 2 ^ m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn g2
      by_cases h1 : n = 1
      · exact ⟨0, h1⟩
      · have rh : n.minFac.Prime := Nat.minFac_prime h1
        have fv : n.minFac ∣ n := Nat.minFac_dvd n
        have md : n.minFac = 2 := g2 n.minFac rh fv
        have h2d : 2 ∣ n := md ▸ fv
        obtain ⟨k, rfl⟩ := h2d
        have f7 : 1 ≤ k := by omega
        obtain ⟨m, rfl⟩ := ih k (by omega) f7 (λ p hp hd ↦ g2 p hp (Qf hd 2))
        exact ⟨m + 1, by ring⟩
  obtain ⟨m, hm⟩ := ik s (by omega) (λ p hp hd ↦ by
    have d1 := le_lpf_of_prime_dvd hs hp hd
    have h2 := hp.two_le
    omega)
  have p6 : 2 ≤ m := by
    by_contra d0
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · simp at hm; omega
    · simp at hm; exact i7 (hm ▸ Nat.prime_two)
  exact ⟨m, p6, hm⟩
lemma pow_three_of_lpf_eq_three_odd {s : ℕ} (hs : 2 ≤ s) (i7 : ¬ s.Prime)
    (mg : lpf s = 3) (kw : s % 6 = 3) :
    ∃ b : ℕ, 2 ≤ b ∧ s = 3 ^ b := by
  have ik   : ∀ n, 1 ≤ n → (∀ p, p.Prime → p ∣ n → p = 3) → ∃ b, n = 3 ^ b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn v5
      by_cases h1 : n = 1
      · exact ⟨0, h1⟩
      · have rh : n.minFac.Prime := Nat.minFac_prime h1
        have fv : n.minFac ∣ n := Nat.minFac_dvd n
        have md : n.minFac = 3 := v5 n.minFac rh fv
        have h3d : 3 ∣ n := md ▸ fv
        obtain ⟨k, rfl⟩ := h3d
        have f7 : 1 ≤ k := by omega
        obtain ⟨b, rfl⟩ := ih k (by omega) f7 (λ p hp hd ↦ v5 p hp (Qf hd 3))
        exact ⟨b + 1, by ring⟩
  obtain ⟨b, hb⟩ := ik s (by omega) (λ p hp hd ↦ by
    have d1 := le_lpf_of_prime_dvd hs hp hd
    have h2 := hp.two_le
    have b62 : p ≠ 2 := by
      intro g2; subst g2; omega
    omega)
  have nc : 2 ≤ b := by
    by_contra d0
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl
    · simp at hb; omega
    · simp at hb; exact i7 (hb ▸ Nat.prime_three)
  exact ⟨b, nc, hb⟩
lemma pow_two_mod_six (m : ℕ) (hm : 1 ≤ m) :
    (2 ^ m % 6 = 2 ∧ 2 ^ (m + 1) % 6 = 4) ∨ (2 ^ m % 6 = 4 ∧ 2 ^ (m + 1) % 6 = 2) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => left; decide
    | succ r =>
      rcases ih (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        refine ⟨h2, ?_⟩
        have : 2 ^ (r + 1 + 1 + 1) = 2 * 2 ^ (r + 1 + 1) := by ring
        omega
      · left
        refine ⟨h2, ?_⟩
        have : 2 ^ (r + 1 + 1 + 1) = 2 * 2 ^ (r + 1 + 1) := by ring
        omega
lemma pow_three_mod_six (b : ℕ) (hb : 1 ≤ b) : 3 ^ b % 6 = 3 := by
  induction b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ r =>
      have h := ih (by omega)
      have : 3 ^ (r + 1 + 1) = 3 * 3 ^ (r + 1) := by ring
      omega
lemma prime_ge_five_mod_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := λ h ↦ by
    have := (Zk hp (by decide : 2 ≠ 1)).1 h
    omega
  have h3 : ¬ 3 ∣ p := λ h ↦ by
    have := (Zk hp (by decide : 3 ≠ 1)).1 h
    omega
  omega
lemma div_prime_ge_five_mod_six {s q Z : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (b3 : Z * q = s) :
    Z % 6 ∈ smMod6Choices (s % 6) := by
  have c77 := prime_ge_five_mod_six hq h5
  have bm : (Z % 6 * (q % 6)) % 6 = s % 6 := by
    rw [← Nat.mul_mod, b3]
  unfold smMod6Choices negMod6
  dsimp only
  rcases c77 with h1 | h5'
  · rw [h1] at bm
    have hz : Z % 6 = s % 6 := by omega
    split_ifs <;> simp [hz]
  · rw [h5'] at bm
    have hz : Z % 6 = (6 - s % 6) % 6 := by omega
    split_ifs with b2
    · simp only [Qm] at b2
      simp only [hz, Zq]
      omega
    · simp [hz]
noncomputable def classifyStep (K0 X Y : ℕ) : SKind :=
  let s := X + Y
  if s.Prime then .pr
  else if K0 < lpf s then .Ib
  else if lpf s = 2 then .p2
  else if lpf s = 3 then (if s % 6 = 3 then .p3_odd else .p3_ev)
  else .pq
def U0Base (K0 X Y : ℕ) : Prop :=
  ∃ (D a : ℕ) (b : ℤ) (v₁ w₂ : ℕ),
    1 ≤ D ∧ D ≤ 3 ∧ a ≤ 2 * K0 ∧ (b = 1 ∨ b = -1) ∧
    IsSm K0 v₁ ∧ IsSm K0 w₂ ∧
    (D : ℤ) * (X : ℤ) = (a : ℤ) * (w₂ : ℤ) + b * (v₁ : ℤ) ∧
    Y = w₂
def StInv (K0 X Y : ℕ) : SSt → Prop
  | .U2 => True
  | .U1_x => IsSm K0 Y
  | .U1_y0 => IsSm K0 X
  | .U1_y1 => (∃ v, IsSm K0 v ∧ X + v = Y) ∧ Y % 2 = 1
  | .U1_y2 => (∃ v, IsSm K0 v ∧ Y + v = 2 * X) ∧ X % 2 = 1 ∧ Y % 2 = 1
  | .U0_0 => U0Base K0 X Y
  | .U0_p1 => (∃ X₀, X₀ + X = Y ∧ U0Base K0 X₀ X) ∧ Y % 2 = 1
  | .U0_p2 => (∃ X₀ Y₀, X₀ + Y₀ = X ∧ Y₀ + X = Y ∧ U0Base K0 X₀ Y₀) ∧ X % 2 = 1 ∧ Y % 2 = 1
private abbrev NoU0Sm (a b K0 N1 : ℕ) : Prop :=
  ∀ n ≥ N1, ¬ (IsSm K0 (sumAt a b n) ∧
    (StInv K0 (term a b n) (term a b (n + 1)) .U0_0 ∨
     StInv K0 (term a b n) (term a b (n + 1)) .U0_p1 ∨
     StInv K0 (term a b n) (term a b (n + 1)) .U0_p2))

lemma u0Base_gcd_le {X Y D a : ℕ} {b : ℤ} {v₁ w₂ : ℕ}
    (f3 : Nat.Coprime X Y) (dt : 1 ≤ D) (x9 : D ≤ 3) (hb : b = 1 ∨ b = -1)
    (b2 : (D : ℤ) * (X : ℤ) = (a : ℤ) * (w₂ : ℤ) + b * (v₁ : ℤ)) (hY : Y = w₂) (v₃ : ℕ) :
    Nat.gcd w₂ (Nat.gcd v₁ v₃) ≤ 3 := by
  set g := Nat.gcd w₂ (Nat.gcd v₁ v₃)
  have hgw : g ∣ w₂ := QQ _ _
  have hgv : g ∣ v₁ := Qv (QK _ _) (QQ _ _)
  have hgY : g ∣ Y := hY ▸ hgw
  have e46 : (g : ℤ) ∣ b * (v₁ : ℤ) := Qf (Int.natCast_dvd_natCast.2 hgv) b
  have e47 : (g : ℤ) ∣ (a : ℤ) * (w₂ : ℤ) := Qf (Int.natCast_dvd_natCast.2 hgw) _
  have yg : (g : ℤ) ∣ (D : ℤ) * (X : ℤ) := b2 ▸ ZP e47 e46
  have e48 : g ∣ D * X := by exact_mod_cast yg
  have hgD : g ∣ D := by
    have a78 : Nat.Coprime g X := f3.symm.coprime_dvd_left hgY
    exact a78.dvd_of_dvd_mul_right e48
  exact Qc (QG (by omega) hgD) x9
lemma u0_sm_finite_single (K0 D : ℕ) (c_w c_v : ℤ) (hcw : c_w ≠ 0) (hcv : c_v ≠ 0)
    (hD : 1 ≤ D) (f : ℕ × ℕ × ℕ → ℕ × ℕ) :
    (f '' { t : ℕ × ℕ × ℕ | IsSUnit (smoothPrimes K0) t.1 ∧ IsSUnit (smoothPrimes K0) t.2.1 ∧
      IsSUnit (smoothPrimes K0) t.2.2 ∧
      c_w * (t.1 : ℤ) + c_v * (t.2.1 : ℤ) = (D : ℤ) * (t.2.2 : ℤ) ∧
      Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ 3 }).Finite :=
  (sunit3_finite (smoothPrimes K0) (smoothPrimes_prime K0) c_w c_v (D : ℤ) hcw hcv
    (by exact_mod_cast (show D ≠ 0 by omega)) 3 (by decide)).image f
lemma u0_sm_pairs_finite (K0 : ℕ) :
    { p : ℕ × ℕ | Nat.Coprime p.1 p.2 ∧ IsSm K0 (p.1 + p.2) ∧
      (StInv K0 p.1 p.2 .U0_0 ∨ StInv K0 p.1 p.2 .U0_p1 ∨ StInv K0 p.1 p.2 .U0_p2) }.Finite := by
  let params : Finset (ℕ × ℕ × Bool × Fin 3) :=
    (Finset.Icc 1 3) ×ˢ ((Finset.Icc 0 (2 * K0)) ×ˢ (Finset.univ ×ˢ Finset.univ))
  let mkSet : (ℕ × ℕ × Bool × Fin 3) → Set (ℕ × ℕ) := λ ⟨D, a, bpos, mode⟩ ↦
    let b : ℤ := if bpos then 1 else -1
    match mode with
    | ⟨0, _⟩ =>
      let f : ℕ × ℕ × ℕ → ℕ × ℕ := λ t ↦ (((a : ℤ) * t.1 + b * t.2.1).toNat / D, t.1)
      f '' { t : ℕ × ℕ × ℕ | IsSUnit (smoothPrimes K0) t.1 ∧ IsSUnit (smoothPrimes K0) t.2.1 ∧
        IsSUnit (smoothPrimes K0) t.2.2 ∧
        ((a + D : ℕ) : ℤ) * t.1 + b * t.2.1 = (D : ℤ) * t.2.2 ∧
        Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ 3 }
    | ⟨1, _⟩ =>
      let f : ℕ × ℕ × ℕ → ℕ × ℕ := λ t ↦ (t.1, (((a + D : ℕ) : ℤ) * t.1 + b * t.2.1).toNat / D)
      f '' { t : ℕ × ℕ × ℕ | IsSUnit (smoothPrimes K0) t.1 ∧ IsSUnit (smoothPrimes K0) t.2.1 ∧
        IsSUnit (smoothPrimes K0) t.2.2 ∧
        ((a + 2 * D : ℕ) : ℤ) * t.1 + b * t.2.1 = (D : ℤ) * t.2.2 ∧
        Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ 3 }
    | ⟨2, _⟩ =>
      let f : ℕ × ℕ × ℕ → ℕ × ℕ := λ t ↦
        ((((a + D : ℕ) : ℤ) * t.1 + b * t.2.1).toNat / D,
         (((a + 2 * D : ℕ) : ℤ) * t.1 + b * t.2.1).toNat / D)
      f '' { t : ℕ × ℕ × ℕ | IsSUnit (smoothPrimes K0) t.1 ∧ IsSUnit (smoothPrimes K0) t.2.1 ∧
        IsSUnit (smoothPrimes K0) t.2.2 ∧
        ((2 * a + 3 * D : ℕ) : ℤ) * t.1 + (2 * b) * t.2.1 = (D : ℤ) * t.2.2 ∧
        Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ 3 }
  have qg : (⋃ q ∈ (params : Set _), mkSet q).Finite := by
    refine params.finite_toSet.biUnion λ ⟨D, a, bpos, mode⟩ hq ↦ ?_
    have hD : 1 ≤ D := (Finset.mem_Icc.1 (Finset.mem_product.1 hq).1).1
    have sk : (if bpos then (1 : ℤ) else -1) ≠ 0 := by cases bpos <;> decide
    match mode with
    | ⟨0, _⟩ =>
      exact u0_sm_finite_single K0 D ((a + D : ℕ) : ℤ) _ (by exact_mod_cast (show a + D ≠ 0 by omega)) sk hD _
    | ⟨1, _⟩ =>
      exact u0_sm_finite_single K0 D ((a + 2 * D : ℕ) : ℤ) _ (by exact_mod_cast (show a + 2 * D ≠ 0 by omega)) sk hD _
    | ⟨2, _⟩ =>
      exact u0_sm_finite_single K0 D ((2 * a + 3 * D : ℕ) : ℤ) _ (by exact_mod_cast (show 2 * a + 3 * D ≠ 0 by omega)) (QR (by decide) sk) hD _
  refine qg.subset ?_
  rintro ⟨X, Y⟩ ⟨f3, cr, e5⟩
  dsimp only at f3 cr e5
  rw [Set.mem_iUnion₂]
  rcases e5 with h0 | ⟨⟨X₀, hX0Y, r8⟩, _⟩ | ⟨⟨X₀, Y₀, hX0Y0, hY0X, r8⟩, _⟩
  · rcases h0 with ⟨D, a, b, v₁, w₂, dt, x9, ha, hb, tf, ka, b2, hY⟩
    let bpos : Bool := decide (b = 1)
    have p9 : (if bpos then (1 : ℤ) else -1) = b := by
      rcases hb with rfl | rfl <;> simp [bpos]
    refine ⟨⟨D, a, bpos, ⟨0, by decide⟩⟩, ?_, ?_⟩
    · simp [params, dt, x9, ha]
    · refine ⟨(w₂, v₁, X + Y), ⟨ka, tf, cr, ?_, u0Base_gcd_le f3 dt x9 hb b2 hY (X + Y)⟩, ?_⟩
      · rw [p9]; push_cast; rw [hY] at *; linarith
      · dsimp; rw [p9, ← b2]; ext
        · dsimp
          have o1 : (0 : ℤ) ≤ (D : ℤ) * (X : ℤ) := by positivity
          have : ((D : ℤ) * (X : ℤ)).toNat = D * X := by
            have g9 : ((D * X : ℕ) : ℤ) = (D : ℤ) * (X : ℤ) := by push_cast; rfl
            rw [← g9, Int.toNat_natCast]
          rw [this, Zw X (by omega)]
        · exact hY.symm
  · rcases r8    with ⟨D, a, b, v₁, w₂, dt,  x9,  ha, hb, tf,  ka,  b2,  hX⟩
    have ru : Nat.Coprime X₀ X := by
      have : Nat.Coprime X (X₀ + X) := hX0Y ▸ f3
      exact (Xb.1 this).symm
    let bpos : Bool := decide (b = 1)
    have p9 : (if bpos then (1 : ℤ) else -1) = b := by
      rcases hb with rfl | rfl <;> simp [bpos]
    refine ⟨⟨D, a, bpos, ⟨1, by decide⟩⟩, ?_, ?_⟩
    · simp [params, dt, x9, ha]
    · have gr  : (D : ℤ) * (Y : ℤ) = ((a + D : ℕ) : ℤ) * (w₂ : ℤ) + b * (v₁ : ℤ) := by
        have ys : (Y : ℤ) = (X₀ : ℤ) + (X : ℤ) := by exact_mod_cast hX0Y.symm
        rw [ys, mul_add, b2, hX]; push_cast; ring
      refine ⟨(w₂, v₁, X + Y), ⟨ka, tf, cr, ?_, u0Base_gcd_le ru dt x9 hb b2 hX (X + Y)⟩, ?_⟩
      · dsimp only; rw [p9]; push_cast at gr ⊢; rw [mul_add, gr, hX]; ring
      · dsimp; push_cast at gr ⊢; rw [p9, ← gr]; ext
        · exact hX.symm
        · dsimp
          have : ((D : ℤ) * (Y : ℤ)).toNat = D * Y := by
            have g9 : ((D * Y : ℕ) : ℤ) = (D : ℤ) * (Y : ℤ) := by push_cast; rfl
            rw [← g9, Int.toNat_natCast]
          rw [this, Zw Y (by omega)]
  · rcases r8    with ⟨D, a, b, v₁, w₂, dt,  x9,  ha, hb, tf,  ka,  b2,  hY0⟩
    have ru : Nat.Coprime X₀ Y₀ := by
      have h1 : Nat.Coprime X (Y₀ + X) := hY0X ▸ f3
      have h2 : Nat.Coprime X Y₀ := Xb.1 h1
      have h3 : Nat.Coprime (X₀ + Y₀) Y₀ := hX0Y0 ▸ h2
      exact Nat.coprime_add_self_left.1 h3
    let bpos : Bool := decide (b = 1)
    have p9 : (if bpos then (1 : ℤ) else -1) = b := by
      rcases hb with rfl | rfl <;> simp [bpos]
    refine ⟨⟨D, a, bpos, ⟨2, by decide⟩⟩, ?_, ?_⟩
    · simp [params, dt, x9, ha]
    · have we  : (D : ℤ) * (X : ℤ) = ((a + D : ℕ) : ℤ) * (w₂ : ℤ) + b * (v₁ : ℤ) := by
        have e62 : (X : ℤ) = (X₀ : ℤ) + (Y₀ : ℤ) := by exact_mod_cast hX0Y0.symm
        rw [e62, mul_add, b2, hY0]; push_cast; ring
      have gr : (D : ℤ) * (Y : ℤ) = ((a + 2 * D : ℕ) : ℤ) * (w₂ : ℤ) + b * (v₁ : ℤ) := by
        have ys : (Y : ℤ) = (Y₀ : ℤ) + (X : ℤ) := by exact_mod_cast hY0X.symm
        rw [ys, mul_add, we, hY0]; push_cast; ring
      refine ⟨(w₂, v₁, X + Y), ⟨ka, tf, cr, ?_, u0Base_gcd_le ru dt x9 hb b2 hY0 (X + Y)⟩, ?_⟩
      · dsimp only; rw [p9]; push_cast at we gr ⊢; rw [mul_add, we, gr]; ring
      · dsimp; push_cast at we gr ⊢; rw [p9, ← we, ← gr]; ext
        · dsimp
          have : ((D : ℤ) * (X : ℤ)).toNat = D * X := by
            have g9 : ((D * X : ℕ) : ℤ) = (D : ℤ) * (X : ℤ) := by push_cast; rfl
            rw [← g9, Int.toNat_natCast]
          rw [this, Zw X (by omega)]
        · dsimp
          have : ((D : ℤ) * (Y : ℤ)).toNat = D * Y := by
            have g9 : ((D * Y : ℕ) : ℤ) = (D : ℤ) * (Y : ℤ) := by push_cast; rfl
            rw [← g9, Int.toNat_natCast]
          rw [this, Zw Y (by omega)]
lemma exists_N1_no_u0_sm {a b : ℕ} (orb : EscOrb a b) (K0 : ℕ) :
    ∃ N₁ ≥ orb.N₀, ∀ n ≥ N₁,
      ¬ (IsSm K0 (sumAt a b n) ∧
        (StInv K0 (term a b n) (term a b (n + 1)) .U0_0 ∨
         StInv K0 (term a b n) (term a b (n + 1)) .U0_p1 ∨
         StInv K0 (term a b n) (term a b (n + 1)) .U0_p2)) := by
  have yh := u0_sm_pairs_finite K0
  have e52 : ((λ p : ℕ × ℕ ↦ max p.1 p.2) '' { p : ℕ × ℕ | Nat.Coprime p.1 p.2 ∧ IsSm K0 (p.1 + p.2) ∧
      (StInv K0 p.1 p.2 .U0_0 ∨ StInv K0 p.1 p.2 .U0_p1 ∨ StInv K0 p.1 p.2 .U0_p2) }).Finite :=
    yh.image _
  obtain ⟨B, hB⟩ := e52.bddAbove
  obtain ⟨N₁, a0, n0⟩ := orb.unbounded B
  refine ⟨N₁, a0, λ n hn ⟨hsm, e5⟩ ↦ ?_⟩
  have f3 := orb.coprime n (Qc a0 hn)
  have m8   : max (term a b n) (term a b (n + 1)) ∈
      (λ   p : ℕ × ℕ ↦  max p.1 p.2) '' { p : ℕ × ℕ | Nat.Coprime p.1 p.2 ∧ IsSm K0 (p.1 + p.2) ∧
        (StInv K0 p.1 p.2 .U0_0 ∨ StInv K0 p.1 p.2 .U0_p1 ∨ StInv K0 p.1 p.2 .U0_p2) } :=
    ⟨(term a b n, term a b (n + 1)), ⟨f3, hsm, e5⟩, rfl⟩
  have d1 : max (term a b n) (term a b (n + 1)) ≤ B := hB m8
  have d0 := n0 n hn
  omega
noncomputable def stepSub (K0 X Y : ℕ) (sb : SSt) : SSt :=
  match classifyStep K0 X Y with
  | .Ib => ibMap sb
  | .pr => (prMap sb).getD .U2
  | .p2 | .p3_odd | .p3_ev | .pq => (smMap sb).getD .U2
lemma validMod6_of_coprime {X Y : ℕ} (f3 : Nat.Coprime X Y) :
    validMod6 (X % 6) (Y % 6) = true := by
  have ⟨h2, h3⟩ := coprime_validMod6 f3
  unfold validMod6
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, beq_eq_false_iff_ne]
  refine ⟨⟨⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩, ?_⟩, ?_⟩
  · by_contra h; push Not at h; exact h2 h
  · by_contra h; push Not at h; exact h3 h
lemma stateInv_sm_step {K0 X Y : ℕ} {sb : SSt}
    (e99 : lpf (X + Y) ≤ K0) (b3 : reduceSum (X + Y) * lpf (X + Y) = X + Y)
    (n3 : IsSm K0 (reduceSum (X + Y))) (e5 : StInv K0 X Y sb)
    (c9 : sb ≠ .U0_0 ∧ sb ≠ .U0_p1 ∧ sb ≠ .U0_p2) :
    StInv K0 Y (reduceSum (X + Y)) ((smMap sb).getD .U2) := by
  have g31 : (lpf (X + Y) : ℤ) * (reduceSum (X + Y) : ℤ) = (X : ℤ) + (Y : ℤ) := by
    rw [Zd]; exact_mod_cast b3
  cases sb with
  | U2 => exact n3
  | U1_x => exact ⟨1, 0, 1, Y, reduceSum (X + Y), by omega, by omega, by omega, Or.inl rfl, e5, n3, by ring, rfl⟩
  | U1_y0 =>
    exact ⟨1, lpf (X + Y), -1, X, reduceSum (X + Y), by omega, by omega, by omega, Or.inr rfl, e5, n3,
      by push_cast; linarith, rfl⟩
  | U1_y1 =>
    obtain ⟨⟨v, hv, hxv⟩, _⟩ := e5
    have g48 : (X : ℤ) + (v : ℤ) = (Y : ℤ) := by exact_mod_cast hxv
    exact ⟨2, lpf (X + Y), 1, v, reduceSum (X + Y), by omega, by omega, by omega, Or.inl rfl, hv, n3,
      by push_cast; linarith, rfl⟩
  | U1_y2 =>
    obtain ⟨⟨v, hv, hyv⟩, _⟩ := e5
    have g47 : (Y : ℤ) + (v : ℤ) = 2 * (X : ℤ) := by exact_mod_cast hyv
    exact ⟨3, 2 * lpf (X + Y), -1, v, reduceSum (X + Y), by omega, by omega, by omega, Or.inr rfl, hv, n3,
      by push_cast; linarith, rfl⟩
  | U0_0 => exact absurd rfl c9.1
  | U0_p1 => exact absurd rfl c9.2.1
  | U0_p2 => exact absurd rfl c9.2.2
lemma stateInv_step {K0 X Y : ℕ} (a4 : 5 ≤ K0) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (f3 : Nat.Coprime X Y) (gh : Nat.Coprime Y (reduceSum (X + Y)))
    {sb : SSt} (e5 : StInv K0 X Y sb)
    (x2        : ¬ (IsSm K0 (X + Y) ∧
      (StInv K0 X Y .U0_0 ∨ StInv K0 X Y .U0_p1 ∨ StInv K0 X Y .U0_p2))) :
    let k := classifyStep K0 X Y
    let Z := reduceSum (X + Y)
    let sb' := stepSub K0 X Y sb
    StInv K0 Y Z sb' ∧
    (k = .Ib → (⟨Y % 6, Z % 6, sb'⟩ : ASt) ∈ ibEdges ⟨X % 6, Y % 6, sb⟩) ∧
    (k ≠ .Ib → ((⟨Y % 6, Z % 6, sb'⟩ : ASt), k) ∈ nonIbEdges ⟨X % 6, Y % 6, sb⟩) := by
  have hs4 : 4 ≤ X + Y := by omega
  have o7 : 2 ≤ X + Y := by omega
  have di : validMod6 (Y % 6) (reduceSum (X + Y) % 6) = true := validMod6_of_coprime gh
  dsimp only [stepSub, classifyStep]
  split_ifs with o0 hIb g2 v5 el
  ·
    have hZ : reduceSum (X + Y) = X + Y := reduceSum_prime_eq o0
    have hs5 : 5 ≤ X + Y := by
      have ky : X + Y ≠ 4 := λ h ↦ by rw [h] at o0; exact absurd o0 (by decide)
      omega
    have b66 : (X + Y) % 6 = 1 ∨ (X + Y) % 6 = 5 := prime_ge_five_mod_six o0 hs5
    have kw : (X + Y) % 2 = 1 := by omega
    have pb : sb ≠ .U1_y2 := by
      rintro rfl; obtain ⟨_, hxo, sz⟩ := e5; omega
    have pc : sb ≠ .U0_p2 := by
      rintro rfl; obtain ⟨_, hxo, sz⟩ := e5; omega
    have p8 : StInv K0 Y (reduceSum (X + Y)) ((prMap sb).getD .U2) := by
      rw [hZ]
      cases sb with
      | U2 => trivial
      | U1_x => exact e5
      | U1_y0 => exact ⟨⟨X, e5, by omega⟩, kw⟩
      | U1_y1 =>
        obtain ⟨⟨v, hv, hxv⟩, sz⟩ := e5
        exact ⟨⟨v, hv, by omega⟩, sz, kw⟩
      | U1_y2 => exact absurd rfl pb
      | U0_0 => exact ⟨⟨X, rfl, e5⟩, kw⟩
      | U0_p1 =>
        obtain ⟨⟨X₀, hX0, hb⟩, sz⟩ := e5
        exact ⟨⟨X₀, X, hX0, rfl, hb⟩, sz, kw⟩
      | U0_p2 => exact absurd rfl pc
    refine ⟨p8, (λ h ↦ by cases h), λ _ ↦ ?_⟩
    unfold nonIbEdges
    apply QY
    have j7 : (X % 6 + Y % 6) % 6 = (X + Y) % 6 := by omega
    have g8 : (((X % 6 + Y % 6) % 6 == 1 || (X % 6 + Y % 6) % 6 == 5) &&
        validMod6 (Y % 6) ((X % 6 + Y % 6) % 6)) = true := by
      rw [j7]; simp only [Bool.and_eq_true, Bool.or_eq_true, Qm]
      exact ⟨b66, hZ ▸ di⟩
    rw [Qz g8, j7]
    cases sb with
    | U1_y2 => exact absurd rfl pb
    | U0_p2 => exact absurd rfl pc
    | U2 | U1_x | U1_y0 | U1_y1 | U0_0 | U0_p1 => simp [prMap, hZ]
  ·
    have p8 : StInv K0 Y (reduceSum (X + Y)) (ibMap sb) := by
      cases sb with
      | U2 | U1_y0 | U1_y1 | U1_y2 | U0_p1 | U0_p2 => trivial
      | U1_x => exact e5
      | U0_0 =>
        obtain ⟨_, _, _, _, w₂, _, _, _, _, _, ka, _, hYw⟩ := e5
        exact hYw ▸ ka
    refine ⟨p8, λ _ ↦ ?_, λ h ↦ absurd rfl h⟩
    unfold ibEdges
    rw [List.mem_map]
    refine ⟨reduceSum (X + Y) % 6, ZX.2 ⟨?_, di⟩, rfl⟩
    have j7 : (X % 6 + Y % 6) % 6 = (X + Y) % 6 := by omega
    rw [j7]
    exact div_prime_ge_five_mod_six (lpf_prime_of_two_le o7) (by omega) (redMulLpf o7 o0)
  ·
    have ai : IsSm K0 (X + Y) := isSmooth_of_lpf_le o7 (by omega)
    have n3 : IsSm K0 (reduceSum (X + Y)) := isSmooth_reduceSum_of_lpf_le o7 (by omega)
    have c9 : sb ≠ .U0_0 ∧ sb ≠ .U0_p1 ∧ sb ≠ .U0_p2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact x2 ⟨ai, by simp [e5]⟩
    have b3 := redMulLpf o7 o0
    have p8 : StInv K0 Y (reduceSum (X + Y)) ((smMap sb).getD .U2) :=
      stateInv_sm_step (by omega) b3 n3 e5 c9
    refine ⟨p8, (λ h ↦ by cases h), λ _ ↦ ?_⟩
    obtain ⟨m, p6, d6⟩ := pow_two_of_lpf_eq_two o7 o0 g2
    have jm    : reduceSum (X + Y) = 2 ^ (m - 1) := by
      have h1 : reduceSum (X + Y) * 2 = 2 ^ (m - 1) * 2 := by
        calc reduceSum (X + Y) * 2 = reduceSum (X + Y) * lpf (X + Y) := by rw [g2]
          _ = X + Y := b3
          _ = 2 ^ m := d6
          _ = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Qo (by omega)]
      omega
    have uj := pow_two_mod_six (m - 1) (by omega)
    rw [Qo (by omega)] at uj
    have j7 : (X % 6 + Y % 6) % 6 = (X + Y) % 6 := by omega
    unfold nonIbEdges
    apply Q7
    cases sb with
    | U0_0 => exact absurd rfl c9.1
    | U0_p1 => exact absurd rfl c9.2.1
    | U0_p2 => exact absurd rfl c9.2.2
    | U2 | U1_x | U1_y0 | U1_y1 | U1_y2 =>
      dsimp only [smMap, Option.getD]
      apply QY
      apply QY
      rw [j7]
      rcases uj with ⟨hz2, hs4'⟩ | ⟨hz4, e06⟩
      · have h1 : (X + Y) % 6 = 4 := d6 ▸ hs4'
        have h2 : reduceSum (X + Y) % 6 = 2 := jm ▸ hz2
        rw [h2] at di; rw [h1, h2]; simp [di]
      · have h1 : (X + Y) % 6 = 2 := d6 ▸ e06
        have h2 : reduceSum (X + Y) % 6 = 4 := jm ▸ hz4
        rw [h2] at di; rw [h1, h2]; simp [di]
  ·
    have ai : IsSm K0 (X + Y) := isSmooth_of_lpf_le o7 (by omega)
    have n3 : IsSm K0 (reduceSum (X + Y)) := isSmooth_reduceSum_of_lpf_le o7 (by omega)
    have c9 : sb ≠ .U0_0 ∧ sb ≠ .U0_p1 ∧ sb ≠ .U0_p2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact x2 ⟨ai, by simp [e5]⟩
    have b3 := redMulLpf o7 o0
    have p8 : StInv K0 Y (reduceSum (X + Y)) ((smMap sb).getD .U2) :=
      stateInv_sm_step (by omega) b3 n3 e5 c9
    refine ⟨p8, (λ h ↦ by cases h), λ _ ↦ ?_⟩
    obtain ⟨b, nc, d6⟩ := pow_three_of_lpf_eq_three_odd o7 o0 v5 el
    have jm    : reduceSum (X + Y) = 3 ^ (b - 1) := by
      have h1 : reduceSum (X + Y) * 3 = 3 ^ (b - 1) * 3 := by
        calc reduceSum (X + Y) * 3 = reduceSum (X + Y) * lpf (X + Y) := by rw [v5]
          _ = X + Y := b3
          _ = 3 ^ b := d6
          _ = 3 ^ (b - 1) * 3 := by rw [← pow_succ, Qo (by omega)]
      omega
    have a12 : reduceSum (X + Y) % 6 = 3 := jm ▸ pow_three_mod_six (b - 1) (by omega)
    have j7 : (X % 6 + Y % 6) % 6 = 3 := by omega
    unfold nonIbEdges
    apply Q7
    cases sb with
    | U0_0 => exact absurd rfl c9.1
    | U0_p1 => exact absurd rfl c9.2.1
    | U0_p2 => exact absurd rfl c9.2.2
    | U2 | U1_x | U1_y0 | U1_y1 | U1_y2 =>
      dsimp only [smMap, Option.getD]
      apply QY
      apply Q7
      rw [a12] at di; rw [j7, a12]
      simp [di]
  ·
    have ai : IsSm K0 (X + Y) := isSmooth_of_lpf_le o7 (by omega)
    have n3 : IsSm K0 (reduceSum (X + Y)) := isSmooth_reduceSum_of_lpf_le o7 (by omega)
    have c9 : sb ≠ .U0_0 ∧ sb ≠ .U0_p1 ∧ sb ≠ .U0_p2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact x2 ⟨ai, by simp [e5]⟩
    have b3 := redMulLpf o7 o0
    have p8 : StInv K0 Y (reduceSum (X + Y)) ((smMap sb).getD .U2) :=
      stateInv_sm_step (by omega) b3 n3 e5 c9
    refine ⟨p8, (λ h ↦ by cases h), λ _ ↦ ?_⟩
    have h3d : 3 ∣ X + Y := v5 ▸ lpf_dvd_of_two_le o7
    have tt : (X + Y) % 6 = 0 := by omega
    have e59 : reduceSum (X + Y) % 6 ∈ ([0, 2, 4] : List ℕ) := by
      have g32 : reduceSum (X + Y) * 3 = X + Y := v5 ▸ b3
      have : reduceSum (X + Y) % 6 = 0 ∨ reduceSum (X + Y) % 6 = 2 ∨ reduceSum (X + Y) % 6 = 4 := by omega
      simpa using this
    have j7 : (X % 6 + Y % 6) % 6 = 0 := by omega
    unfold nonIbEdges
    apply Q7
    cases sb with
    | U0_0 => exact absurd rfl c9.1
    | U0_p1 => exact absurd rfl c9.2.1
    | U0_p2 => exact absurd rfl c9.2.2
    | U2 | U1_x | U1_y0 | U1_y1 | U1_y2 =>
      dsimp only [smMap, Option.getD]
      apply QY
      apply Q7
      rw [j7]
      simp only [show ((0 : ℕ) == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
        show ((0 : ℕ) == 0) = true by decide, List.mem_map, ZX]
      exact ⟨reduceSum (X + Y) % 6, ⟨e59, di⟩, rfl⟩
  ·
    have fz := lpf_prime_of_two_le o7
    have c96 : 5 ≤ lpf (X + Y) := by
      have h2 := fz.two_le
      have ky : lpf (X + Y) ≠ 4 := λ h ↦ by rw [h] at fz; exact absurd fz (by decide)
      omega
    have ai : IsSm K0 (X + Y) := isSmooth_of_lpf_le o7 (by omega)
    have n3 : IsSm K0 (reduceSum (X + Y)) := isSmooth_reduceSum_of_lpf_le o7 (by omega)
    have c9 : sb ≠ .U0_0 ∧ sb ≠ .U0_p1 ∧ sb ≠ .U0_p2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact x2 ⟨ai, by simp [e5]⟩
    have b3 := redMulLpf o7 o0
    have p8 : StInv K0 Y (reduceSum (X + Y)) ((smMap sb).getD .U2) :=
      stateInv_sm_step (by omega) b3 n3 e5 c9
    refine ⟨p8, (λ h ↦ by cases h), λ _ ↦ ?_⟩
    have j7 : (X % 6 + Y % 6) % 6 = (X + Y) % 6 := by omega
    unfold nonIbEdges
    apply Q7
    cases sb with
    | U0_0 => exact absurd rfl c9.1
    | U0_p1 => exact absurd rfl c9.2.1
    | U0_p2 => exact absurd rfl c9.2.2
    | U2 | U1_x | U1_y0 | U1_y1 | U1_y2 =>
      dsimp only [smMap, Option.getD]
      apply Q7
      rw [List.mem_map]
      refine ⟨reduceSum (X + Y) % 6, ZX.2 ⟨?_, di⟩, rfl⟩
      rw [j7]
      exact div_prime_ge_five_mod_six fz c96 b3
noncomputable def orbS (a b K0 N₁ : ℕ) : ℕ → SSt
  | 0 => .U2
  | k + 1 => stepSub K0 (term a b (N₁ + k)) (term a b (N₁ + k + 1)) (orbS a b K0 N₁ k)
noncomputable def orbA (a b K0 N₁ : ℕ) (k : ℕ) : ASt :=
  ⟨term a b (N₁ + k) % 6, term a b (N₁ + k + 1) % 6, orbS a b K0 N₁ k⟩
noncomputable def orbK (a b K0 N₁ : ℕ) (k : ℕ) : SKind :=
  classifyStep K0 (term a b (N₁ + k)) (term a b (N₁ + k + 1))
lemma orbit_track {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ} (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁) :
    ∀ k : ℕ,
      StInv K0 (term a b (N₁ + k)) (term a b (N₁ + k + 1)) (orbS a b K0 N₁ k) ∧
      validMod6 (orbA a b K0 N₁ k).i (orbA a b K0 N₁ k).j = true ∧
      (orbK a b K0 N₁ k = .Ib → orbA a b K0 N₁ (k + 1) ∈ ibEdges (orbA a b K0 N₁ k)) ∧
      (orbK a b K0 N₁ k ≠ .Ib →
        (orbA a b K0 N₁ (k + 1), orbK a b K0 N₁ k) ∈ nonIbEdges (orbA a b K0 N₁ k)) := by
  have mm       : ∀ k, StInv K0 (term a b (N₁ + k)) (term a b (N₁ + k + 1)) (orbS a b K0 N₁ k) := by
    intro k
    induction k with
    | zero => trivial
    | succ k ih =>
      have br := term_ge_two a b orb.ha orb.hb (N₁ + k) (by have := orb.hN₀; omega)
      have ar := term_ge_two a b orb.ha orb.hb (N₁ + k + 1) (by have := orb.hN₀; omega)
      have f3 := orb.coprime (N₁ + k) (by omega)
      have gh := orb.coprime (N₁ + k + 1) (by omega)
      have i8 := stateInv_step a4 br ar f3 gh ih (a5 (N₁ + k) (by omega))
      have w6 : N₁ + (k + 1) = N₁ + k + 1 := by omega
      have q7 : term a b (N₁ + (k + 1) + 1) = reduceSum (term a b (N₁ + k) + term a b (N₁ + k + 1)) := by
        rw [show N₁ + (k + 1) + 1 = (N₁ + k) + 2 by omega, term_add_two]; rfl
      rw [q7, w6]
      exact i8.1
  intro k
  have br := term_ge_two a b orb.ha orb.hb (N₁ + k) (by have := orb.hN₀; omega)
  have ar := term_ge_two a b orb.ha orb.hb (N₁ + k + 1) (by have := orb.hN₀; omega)
  have f3 := orb.coprime (N₁ + k) (by omega)
  have gh := orb.coprime (N₁ + k + 1) (by omega)
  have hv : validMod6 (orbA a b K0 N₁ k).i (orbA a b K0 N₁ k).j = true :=
    validMod6_of_coprime f3
  have i8 := stateInv_step a4 br ar f3 gh (mm k) (a5 (N₁ + k) (by omega))
  have w6 : N₁ + (k + 1) = N₁ + k + 1 := by omega
  have q7 : term a b (N₁ + (k + 1) + 1) = reduceSum (term a b (N₁ + k) + term a b (N₁ + k + 1)) := by
    rw [show N₁ + (k + 1) + 1 = (N₁ + k) + 2 by omega, term_add_two]; rfl
  refine ⟨mm k, hv, ?_, ?_⟩
  · intro x4
    dsimp only [orbA]
    rw [q7, w6]
    exact i8.2.1 x4
  · intro n6
    dsimp only [orbA, orbK]
    rw [q7, w6]
    exact i8.2.2 n6
lemma exists_next_ib {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ} (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁) :
    ∀ k : ℕ, ∃ d : ℕ, d ≤ dagRank (orbA a b K0 N₁ k) ∧
      orbK a b K0 N₁ (k + d) = .Ib ∧
      ∀ j < d, orbK a b K0 N₁ (k + j) ≠ .Ib := by
  have t1 := orbit_track orb a4 a0 a5
  suffices ∀ r k, dagRank (orbA a b K0 N₁ k) = r →
      ∃ d ≤ r, orbK a b K0 N₁ (k + d) = .Ib ∧
        ∀ j < d, orbK a b K0 N₁ (k + j) ≠ .Ib from
    λ k ↦ this _ k rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro k hr
    by_cases x4 : orbK a b K0 N₁ k = .Ib
    · exact ⟨0, Xz _, by simpa using x4, λ j hj ↦ by omega⟩
    · have gd := (t1 k).2.2.2 x4
      have d0 := (dagRank_lt_of_mem_nonIb (t1 k).2.1 gd).1
      rw [hr] at d0
      obtain ⟨d', g41, d26, d25⟩ := ih _ d0 (k + 1) rfl
      refine ⟨d' + 1, by omega, by simpa [QO, Nat.add_comm, Nat.add_left_comm] using d26, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using x4
      | succ j' =>
        have : k + (j' + 1) = (k + 1) + j' := by omega
        rw [this]
        exact d25 j' (by omega)
noncomputable def nxtIb {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    (k : ℕ) : ℕ :=
  Classical.choose (exists_next_ib orb a4 a0 a5 k)
noncomputable def epIdx {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁) : ℕ → ℕ
  | 0 => nxtIb orb a4 a0 a5 0 + 1
  | j + 1 =>
    let cur := epIdx orb a4 a0 a5 j
    cur + nxtIb orb a4 a0 a5 cur + 1
lemma epSp {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁) (j : ℕ) :
    let t := epIdx orb a4 a0 a5
    let d := nxtIb orb a4 a0 a5 (t j)
    0 < t j ∧
    orbK a b K0 N₁ (t j - 1) = .Ib ∧
    (orbS a b K0 N₁ (t j) = .U2 ∨ orbS a b K0 N₁ (t j) = .U1_y0) ∧
    t (j + 1) = t j + d + 1 ∧
    d ≤ 8 ∧
    orbK a b K0 N₁ (t j + d) = .Ib ∧
    ∀ r < d, orbK a b K0 N₁ (t j + r) ≠ .Ib := by
  have p5 : 0 < epIdx orb a4 a0 a5 j ∧ orbK a b K0 N₁ (epIdx orb a4 a0 a5 j - 1) = .Ib := by
    cases j with
    | zero =>
      dsimp only [epIdx]
      have hs := Qd (exists_next_ib orb a4 a0 a5 0)
      exact ⟨by omega, by simpa [nxtIb] using hs.2.1⟩
    | succ j =>
      dsimp only [epIdx]
      have hs := Qd (exists_next_ib orb a4 a0 a5 (epIdx orb a4 a0 a5 j))
      exact ⟨by omega, by simpa [nxtIb, Nat.add_sub_cancel] using hs.2.1⟩
  have e4 : orbS a b K0 N₁ (epIdx orb a4 a0 a5 j) = .U2 ∨
      orbS a b K0 N₁ (epIdx orb a4 a0 a5 j) = .U1_y0 := by
    obtain ⟨m, hm⟩ : ∃ m, epIdx orb a4 a0 a5 j = m + 1 := ⟨epIdx orb a4 a0 a5 j - 1, by omega⟩
    have x4 : orbK a b K0 N₁ m = .Ib := by simpa [hm] using p5.2
    rw [hm]
    unfold orbS stepSub
    unfold orbK at x4
    rw [x4]
    cases orbS a b K0 N₁ m <;> simp [ibMap]
  have hs := Qd (exists_next_ib orb a4 a0 a5 (epIdx orb a4 a0 a5 j))
  refine ⟨p5.1, p5.2, e4, rfl, Qc hs.1 (dagRank_le_eight _), hs.2.1, hs.2.2⟩
structure Poly2 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c12 : ℕ
  deriving DecidableEq
namespace Poly2
def zero : Poly2 := ⟨0, 0, 0, 0⟩
def one : Poly2 := ⟨18, 0, 0, 0⟩
def add (A B : Poly2) : Poly2 :=
  ⟨A.c0 + B.c0, A.c1 + B.c1, A.c2 + B.c2, A.c12 + B.c12⟩
def div2 (A : Poly2) : Poly2 :=
  ⟨A.c0 / 2, A.c1 / 2, A.c2 / 2, A.c12 / 2⟩
def div3 (A : Poly2) : Poly2 :=
  ⟨A.c0 / 3, A.c1 / 3, A.c2 / 3, A.c12 / 3⟩
def even (A : Poly2) : Bool :=
  A.c0 % 2 == 0 && A.c1 % 2 == 0 && A.c2 % 2 == 0 && A.c12 % 2 == 0
def div3Ok (A : Poly2) : Bool :=
  A.c0 % 3 == 0 && A.c1 % 3 == 0 && A.c2 % 3 == 0 && A.c12 % 3 == 0
def isConst (A : Poly2) : Bool :=
  A.c1 == 0 && A.c2 == 0 && A.c12 == 0
def noU1 (A : Poly2) : Bool :=
  A.c2 == 0 && A.c12 == 0
def mulVar (nv : ℕ) (A : Poly2) : Poly2 :=
  if nv == 0 then ⟨0, A.c0, 0, 0⟩ else ⟨0, 0, A.c0, A.c1⟩
noncomputable def evalR (A : Poly2) (u0 u1 : ℝ) : ℝ :=
  ((A.c0 : ℝ) + (A.c1 : ℝ) * u0 + (A.c2 : ℝ) * u1 + (A.c12 : ℝ) * u0 * u1) / 18
def evalCapNum (A : Poly2) (q₀ q₁ : ℕ) : ℕ :=
  A.c0 * q₀ * q₁ + A.c1 * q₁ + A.c2 * q₀ + A.c12
lemma evalR_zero (u0 u1 : ℝ) : zero.evalR u0 u1 = 0 := by
  simp [zero, evalR]
lemma evalR_one (u0 u1 : ℝ) : one.evalR u0 u1 = 1 := by
  simp [one, evalR]
lemma evalR_add (A B : Poly2) (u0 u1 : ℝ) :
    (A.add B).evalR u0 u1 = A.evalR u0 u1 + B.evalR u0 u1 := by
  simp only [add, evalR]; push_cast; ring
lemma evalR_div2 {A : Poly2} (he : A.even = true) (u0 u1 : ℝ) :
    A.div2.evalR u0 u1 = A.evalR u0 u1 / 2 := by
  unfold even at he
  simp only [Bool.and_eq_true, Qm] at he
  rcases he with ⟨⟨⟨h0, h1⟩, h2⟩, j9⟩
  have e0 : ((A.c0 / 2 : ℕ) : ℝ) * 2 = (A.c0 : ℝ) := by exact_mod_cast (show A.c0 / 2 * 2 = A.c0 by omega)
  have e1 : ((A.c1 / 2 : ℕ) : ℝ) * 2 = (A.c1 : ℝ) := by exact_mod_cast (show A.c1 / 2 * 2 = A.c1 by omega)
  have e2 : ((A.c2 / 2 : ℕ) : ℝ) * 2 = (A.c2 : ℝ) := by exact_mod_cast (show A.c2 / 2 * 2 = A.c2 by omega)
  have e12 : ((A.c12 / 2 : ℕ) : ℝ) * 2 = (A.c12 : ℝ) := by exact_mod_cast (show A.c12 / 2 * 2 = A.c12 by omega)
  unfold div2 evalR; dsimp
  rw [← e0, ← e1, ← e2, ← e12]; ring
lemma evalR_div3 {A : Poly2} (hd : A.div3Ok = true) (u0 u1 : ℝ) :
    A.div3.evalR u0 u1 = A.evalR u0 u1 / 3 := by
  unfold div3Ok at hd
  simp only [Bool.and_eq_true, Qm] at hd
  rcases hd with ⟨⟨⟨h0, h1⟩, h2⟩, j9⟩
  have e0 : ((A.c0 / 3 : ℕ) : ℝ) * 3 = (A.c0 : ℝ) := by exact_mod_cast (show A.c0 / 3 * 3 = A.c0 by omega)
  have e1 : ((A.c1 / 3 : ℕ) : ℝ) * 3 = (A.c1 : ℝ) := by exact_mod_cast (show A.c1 / 3 * 3 = A.c1 by omega)
  have e2 : ((A.c2 / 3 : ℕ) : ℝ) * 3 = (A.c2 : ℝ) := by exact_mod_cast (show A.c2 / 3 * 3 = A.c2 by omega)
  have e12 : ((A.c12 / 3 : ℕ) : ℝ) * 3 = (A.c12 : ℝ) := by exact_mod_cast (show A.c12 / 3 * 3 = A.c12 by omega)
  unfold div3 evalR; dsimp
  rw [← e0, ← e1, ← e2, ← e12]; ring
lemma evalR_mulVar0 {A : Poly2} (hc : A.isConst = true) (u0 u1 : ℝ) :
    (A.mulVar 0).evalR u0 u1 = A.evalR u0 u1 * u0 := by
  unfold isConst at hc
  simp only [Bool.and_eq_true, Qm] at hc
  rcases hc with ⟨⟨h1, h2⟩, j9⟩
  unfold mulVar evalR; simp [h1, h2, j9]; ring
lemma evalR_mulVar1 {A : Poly2} (hc : A.noU1 = true) (u0 u1 : ℝ) :
    (A.mulVar 1).evalR u0 u1 = A.evalR u0 u1 * u1 := by
  unfold noU1 at hc
  simp only [Bool.and_eq_true, Qm] at hc
  rcases hc with ⟨h2, j9⟩
  unfold mulVar evalR; simp [h2, j9]; ring
lemma evalR_nonneg (A : Poly2) {u0 u1 : ℝ} (h0 : 0 ≤ u0) (h1 : 0 ≤ u1) :
    0 ≤ A.evalR u0 u1 := by
  unfold evalR; positivity
lemma evalR_mono (A : Poly2) {u0 u1 v₀ v₁ : ℝ}
    (m5 : 0 ≤ u0) (iv : 0 ≤ u1) (h0 : u0 ≤ v₀) (h1 : u1 ≤ v₁) :
    A.evalR u0 u1 ≤ A.evalR v₀ v₁ := by
  unfold evalR
  have th : 0 ≤ v₀ := Qc m5 h0
  have hv1 : 0 ≤ v₁ := Qc iv h1
  have j9 : u0 * u1 ≤ v₀ * v₁ := Qh h0 h1 iv th
  have ca : (A.c1 : ℝ) * u0 ≤ (A.c1 : ℝ) * v₀ := Qb h0 (Qe _)
  have jc : (A.c2 : ℝ) * u1 ≤ (A.c2 : ℝ) * v₁ := Qb h1 (Qe _)
  have g67 : (A.c12 : ℝ) * (u0 * u1) ≤ (A.c12 : ℝ) * (v₀ * v₁) := Qb j9 (Qe _)
  linarith
lemma evalR_le_cap (A : Poly2) {u0 u1 : ℝ} {q₀ q₁ : ℕ}
    (oz : 0 < q₀) (tx : 0 < q₁)
    (h0l : 0 ≤ u0) (h0u : u0 ≤ 1 / (q₀ : ℝ))
    (h1l : 0 ≤ u1) (h1u : u1 ≤ 1 / (q₁ : ℝ)) :
    A.evalR u0 u1 ≤ (A.evalCapNum q₀ q₁ : ℝ) / (18 * (q₀ : ℝ) * (q₁ : ℝ)) := by
  have hm := A.evalR_mono h0l h1l h0u h1u
  have eh : (q₀ : ℝ) ≠ 0 := by exact_mod_cast oz.ne'
  have wt : (q₁ : ℝ) ≠ 0 := by exact_mod_cast tx.ne'
  have b2 : A.evalR (1 / (q₀ : ℝ)) (1 / (q₁ : ℝ)) =
      (A.evalCapNum q₀ q₁ : ℝ) / (18 * (q₀ : ℝ) * (q₁ : ℝ)) := by
    unfold evalR evalCapNum; push_cast; field_simp
  exact b2 ▸ hm
lemma evalR_eq_of_isConst {A : Poly2} (hc : A.isConst = true) (u0 u1 v₀ v₁ : ℝ) :
    A.evalR u0 u1 = A.evalR v₀ v₁ := by
  unfold isConst at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  unfold evalR; simp [hc.1.1, hc.1.2, hc.2]
lemma evalR_eq_of_noU1 {A : Poly2} (hc : A.noU1 = true) (u0 u1 v₁ : ℝ) :
    A.evalR u0 u1 = A.evalR u0 v₁ := by
  unfold noU1 at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  unfold evalR; simp [hc.1, hc.2]
end Poly2
inductive TTag : Type
  | NORM | PR_END | P3O
  deriving DecidableEq
structure TNode where
  i : ℕ
  j : ℕ
  sb : SSt
  tag : TTag
  deriving DecidableEq
def TNode.toAuto (n : TNode) : ASt :=
  ⟨n.i, n.j, n.sb⟩
def valT (n : TNode) : Bool :=
  validMod6 n.i n.j &&
  ((n.sb == .U1_y0 && n.tag == .NORM) || n.sb == .U2)
def allTNs : List TNode :=
  allMod6Pairs.flatMap λ p ↦
    [⟨p.1, p.2, .U1_y0, .NORM⟩,
     ⟨p.1, p.2, .U2, .NORM⟩,
     ⟨p.1, p.2, .U2, .PR_END⟩,
     ⟨p.1, p.2, .U2, .P3O⟩]
lemma memTNs (n : TNode) :
    n ∈ allTNs ↔ valT n = true := by
  simp only [allTNs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨a, b⟩, hp, h⟩
    rw [mem_allMod6Pairs_iff] at hp
    rcases h with rfl | rfl | rfl | rfl <;> simp [valT, hp]
  · intro hv
    unfold valT at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, Qm] at hv
    rcases hv with ⟨bm, ⟨iw, u9⟩ | iw⟩
    · refine ⟨(n.i, n.j), (mem_allMod6Pairs_iff _ _).2 bm, Or.inl ?_⟩; cases n; simp_all
    · cases n with | mk i j sb tag =>
      dsimp at iw bm; subst iw
      have hp := (mem_allMod6Pairs_iff i j).2 bm
      cases tag
      · exact ⟨(i, j), hp, Or.inr (Or.inl rfl)⟩
      · exact ⟨(i, j), hp, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨(i, j), hp, Or.inr (Or.inr (Or.inr rfl))⟩
def lyapRow (i j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match i, j with
  | 0, 1 | 0, 5 => (28, 31, 31, 31)
  | 1, 0 | 5, 0 => (32, 39, 39, 32)
  | 1, 1 | 5, 5 => (10, 10, 10, 10)
  | 1, 2 | 5, 4 => (10, 11, 11, 11)
  | 1, 3 | 5, 3 => (16, 22, 22, 22)
  | 1, 4 | 5, 2 => (23, 29, 27, 27)
  | 1, 5 | 5, 1 => (19, 20, 20, 20)
  | 2, 1 | 4, 5 => (22, 22, 22, 22)
  | 2, 3 | 4, 3 => (28, 31, 31, 31)
  | 2, 5 | 4, 1 => (46, 51, 51, 51)
  | 3, 1 | 3, 5 => (10, 10, 10, 10)
  | 3, 2 | 3, 4 => (64, 70, 70, 70)
  | _, _ => (10, 10, 10, 10)
def lyapV (n : TNode) : ℕ :=
  let r := lyapRow n.i n.j
  if n.sb == .U1_y0 then r.1
  else match n.tag with
  | .NORM => r.2.1
  | .PR_END => r.2.2.1
  | .P3O => r.2.2.2
def mAnyRow (i j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match i, j with
  | 0, 1 | 0, 5 => (450, 490, 490, 490)
  | 1, 0 | 5, 0 => (630, 630, 630, 630)
  | 1, 1 | 5, 5 => (315, 315, 315, 315)
  | 1, 2 | 5, 4 => (150, 210, 210, 210)
  | 1, 3 | 5, 3 => (315, 360, 360, 360)
  | 1, 4 | 5, 2 => (360, 546, 450, 450)
  | 1, 5 | 5, 1 => (300, 315, 315, 315)
  | 2, 1 | 4, 5 => (350, 350, 350, 350)
  | 2, 3 | 4, 3 => (450, 490, 490, 490)
  | 2, 5 | 4, 1 => (750, 945, 945, 945)
  | 3, 1 | 3, 5 => (315, 315, 315, 315)
  | 3, 2 | 3, 4 => (1050, 1260, 1260, 1260)
  | _, _ => (1260, 1260, 1260, 1260)
def mAnyNum (n : TNode) : ℕ :=
  let r := mAnyRow n.i n.j
  if n.sb == .U1_y0 then r.1
  else match n.tag with
  | .NORM => r.2.1
  | .PR_END => r.2.2.1
  | .P3O => r.2.2.2
noncomputable def mAnyR (n : TNode) : ℝ :=
  (mAnyNum n : ℝ) / 315
private lemma lyapRow_bounds (i j : ℕ) :
    let r := lyapRow i j
    (10 ≤ r.1 ∧ r.1 ≤ 70) ∧ (10 ≤ r.2.1 ∧ r.2.1 ≤ 70) ∧
    (10 ≤ r.2.2.1 ∧ r.2.2.1 ≤ 70) ∧ (10 ≤ r.2.2.2 ∧ r.2.2.2 ≤ 70) := by
  dsimp only; unfold lyapRow; split <;> decide
private lemma mAnyRow_le (i j : ℕ) :
    let r := mAnyRow i j
    r.1 ≤ 1260 ∧ r.2.1 ≤ 1260 ∧ r.2.2.1 ≤ 1260 ∧ r.2.2.2 ≤ 1260 := by
  dsimp only; unfold mAnyRow; split <;> decide
lemma lyapV_bounds (n : TNode) : 10 ≤ lyapV n ∧ lyapV n ≤ 70 := by
  have h := lyapRow_bounds n.i n.j
  unfold lyapV; dsimp only
  cases n.sb <;> cases n.tag <;> simp only [beq_self_eq_true, ↓reduceIte,
    show (SSt.U2 == SSt.U1_y0) = false by decide,
    show (SSt.U1_x == SSt.U1_y0) = false by decide,
    show (SSt.U1_y1 == SSt.U1_y0) = false by decide,
    show (SSt.U1_y2 == SSt.U1_y0) = false by decide,
    show (SSt.U0_0 == SSt.U1_y0) = false by decide,
    show (SSt.U0_p1 == SSt.U1_y0) = false by decide,
    show (SSt.U0_p2 == SSt.U1_y0) = false by decide,
    Bool.false_eq_true] <;> omega
lemma mAnyNum_le (n : TNode) : mAnyNum n ≤ 1260 := by
  have h := mAnyRow_le n.i n.j
  unfold mAnyNum; dsimp only
  cases n.sb <;> cases n.tag <;> simp only [beq_self_eq_true, ↓reduceIte,
    show (SSt.U2 == SSt.U1_y0) = false by decide,
    show (SSt.U1_x == SSt.U1_y0) = false by decide,
    show (SSt.U1_y1 == SSt.U1_y0) = false by decide,
    show (SSt.U1_y2 == SSt.U1_y0) = false by decide,
    show (SSt.U0_0 == SSt.U1_y0) = false by decide,
    show (SSt.U0_p1 == SSt.U1_y0) = false by decide,
    show (SSt.U0_p2 == SSt.U1_y0) = false by decide,
    Bool.false_eq_true] <;> omega
structure SymSt where
  cur : ASt
  path : List SKind
  nv : ℕ
  q0 : ℕ
  q1 : ℕ
  xa : Poly2
  xb : Poly2
  ya : Poly2
  yb : Poly2
  p2Data : Option (Poly2 × Poly2)
  deriving DecidableEq
def SymSt.init (s0 : TNode) : SymSt :=
  ⟨s0.toAuto, [], 0, 1, 1, Poly2.one, Poly2.zero, Poly2.zero, Poly2.one, none⟩
def stepSym (s0 : TNode) (st : SymSt) (sp : ASt) (lbl : SKind) : SymSt :=
  let sa := st.xa.add st.ya
  let sb := st.xb.add st.yb
  match lbl with
  | .pr => ⟨sp, st.path ++ [.pr], st.nv, st.q0, st.q1, st.ya, st.yb, sa, sb, st.p2Data⟩
  | .p3_odd => ⟨sp, st.path ++ [.p3_odd], st.nv, st.q0, st.q1, st.ya, st.yb, sa.div3, sb.div3, st.p2Data⟩
  | .p3_ev => ⟨sp, st.path ++ [.p3_ev], st.nv, st.q0, st.q1, st.ya, st.yb, sa.div3, sb.div3, st.p2Data⟩
  | .p2 => ⟨sp, st.path ++ [.p2], st.nv, st.q0, st.q1, st.ya, st.yb, sa.div2, sb.div2, some (sa, sb)⟩
  | .pq =>
    let q := if (st.path == [.pr, .p3_odd] || st.path == [.pr, .p3_ev]) &&
                (s0.tag == .PR_END || s0.tag == .P3O) then 7 else 5
    let nq0 := if st.nv == 0 then q else st.q0
    let nq1 := if st.nv == 0 then st.q1 else q
    ⟨sp, st.path ++ [.pq], st.nv + 1, nq0, nq1, st.ya, st.yb, sa.mulVar st.nv, sb.mulVar st.nv, st.p2Data⟩
  | .Ib => st
def isS12 (s0 : TNode) : Bool :=
  s0.sb == .U2 && ((s0.i == 2 && s0.j == 1) || (s0.i == 4 && s0.j == 5))
def isLS (n : TNode) : Bool :=
  n.sb == .U1_y0 && n.tag == .NORM && ((n.i == 3 && n.j == 2) || (n.i == 3 && n.j == 4))
def isLM1 (n : TNode) : Bool :=
  n.sb == .U2 && n.tag == .PR_END && ((n.i == 1 && n.j == 4) || (n.i == 5 && n.j == 2))
def isLM2O (n : TNode) : Bool :=
  n.sb == .U2 && n.tag == .P3O && ((n.i == 1 && n.j == 0) || (n.i == 5 && n.j == 0))
def isLM2R (n : TNode) : Bool :=
  n.sb == .U2 && n.tag == .PR_END && ((n.i == 1 && n.j == 0) || (n.i == 5 && n.j == 0))
def effCaps (s0 : TNode) (st : SymSt) : ℕ × ℕ :=
  if s0.tag == .P3O && st.path == [.pr, .pr, .pq, .pr, .p3_odd] then (17, 1) else (st.q0, st.q1)
def nextTag (st : SymSt) : TTag :=
  if st.p2Data.isNone && st.path == [.pr, .p3_odd, .pq, .pr, .pr] then .P3O
  else if st.path.getLast? == some .pr then .PR_END
  else .NORM
def nxtT (st : SymSt) (sp : ASt) : TNode :=
  ⟨sp.i, sp.j, sp.sb, if sp.sb == .U2 then nextTag st else .NORM⟩
def checkTransitionOk (st : SymSt) (lbl : SKind) : Bool :=
  let sa := st.xa.add st.ya
  let sb := st.xb.add st.yb
  match lbl with
  | .pr => true
  | .p2 => st.p2Data.isNone && sa.even && sb.even
  | .p3_odd | .p3_ev => sa.div3Ok && sb.div3Ok
  | .pq => (st.nv == 0 && sa.isConst && sb.isConst) || (st.nv == 1 && sa.noU1 && sb.noU1)
  | .Ib => false
def chkP2 (s0 : TNode) (st : SymSt) (sa sb : Poly2) : Bool :=
  let k0 : ℤ := (st.yb.c0 : ℤ) * sa.c0 - (st.ya.c0 : ℤ) * sb.c0
  let k1 : ℤ := (st.yb.c0 : ℤ) * sa.c1 + (st.yb.c1 : ℤ) * sa.c0 -
                (st.ya.c0 : ℤ) * sb.c1 - (st.ya.c1 : ℤ) * sb.c0
  let k2 : ℤ := (st.yb.c1 : ℤ) * sa.c1 - (st.ya.c1 : ℤ) * sb.c1
  let posBeta := decide (0 ≤ k0 ∧ 0 ≤ k1 ∧ 0 ≤ k2)
  let negBeta := decide (k0 ≤ 0 ∧ k1 ≤ 0 ∧ k2 ≤ 0 ∧ (k0 < 0 ∨ k1 < 0 ∨ k2 < 0))
  let alphaNum := if sa.c0 == 0 then st.ya.c1 else st.ya.c0 * st.q0 + st.ya.c1
  let alphaDen := if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1
  let betaBdOk :=
    if sa.c0 == 0 then
      decide (k0 = 0 ∧ k1.natAbs * st.q0 + k2.natAbs ≤ 3 * sa.c1 * st.q0 * 18)
    else
      decide (k0.natAbs * st.q0 * st.q0 + k1.natAbs * st.q0 + k2.natAbs ≤
        3 * sa.c0 * st.q0 * st.q0 * 18)
  let b4InOk :=
    (if isLS s0 then
      decide (2 * sa.evalCapNum st.q0 1 * 100 < 198 * 3 * 18 * st.q0) else true) &&
    (if isLM1 s0 then
      decide (14 * sa.evalCapNum st.q0 1 * 100 < 198 * 9 * 18 * st.q0) ||
      (sa == ⟨24, 0, 0, 0⟩) else true) &&
    (if isLM2O s0 then
      decide (10 * sa.evalCapNum st.q0 1 * 100 < 198 * 9 * 18 * st.q0) ||
      (sa == ⟨36, 0, 0, 0⟩) else true) &&
    (if isLM2R s0 then
      decide (238 * sa.evalCapNum st.q0 1 * 100 < 198 * 225 * 18 * st.q0) ||
      (sa == ⟨36, 0, 0, 0⟩) else true)
  let negFilterOk :=
    if negBeta then
      (ibEdges st.cur).all λ sp ↦
        let spN := nxtT st sp
        decide (alphaNum * mAnyNum spN * 100 < 198 * alphaDen * 315) ||
        (isS12 s0 && decide (alphaNum * mAnyNum spN ≤ 4 * alphaDen * 315)) ||
        (isLS spN && sa.c1 == 0 && st.ya.c1 == 0 && 3 * st.ya.c0 == 2 * sa.c0)
    else true
  decide (st.nv ≤ 1) && sa.noU1 && sb.noU1 && st.ya.noU1 && st.yb.noU1 &&
  st.xa.noU1 && st.xb.noU1 &&
  (decide (0 < sa.c0) || (decide (0 < sa.c1) && st.ya.c0 == 0)) &&
  decide (st.ya.c0 * sa.c1 ≤ st.ya.c1 * sa.c0) &&
  decide (alphaNum ≤ 2 * alphaDen) &&
  decide (sa.evalCapNum st.q0 1 ≤ 4 * 18 * st.q0) &&
  decide (18 ≤ sb.c0) &&
  decide (sb.evalCapNum st.q0 1 ≤ 7 * 18 * st.q0) &&
  decide (sa.evalCapNum st.q0 1 * 315 ≤ mAnyNum s0 * 18 * st.q0) &&
  (posBeta || negBeta) && betaBdOk && b4InOk && negFilterOk &&
  (ibEdges st.cur).all λ sp ↦
    !(sp.sb == .U2 && ((sp.i == 2 && sp.j == 1) || (sp.i == 4 && sp.j == 5)))
def chkNP2 (s0 : TNode) (st : SymSt) : Bool :=
  if st.path.isEmpty then true
  else
    let (eq0, eq1) := effCaps s0 st
    let yaC := st.ya.evalCapNum eq0 eq1
    let ybC := st.yb.evalCapNum eq0 eq1
    decide (ybC * 5 ≤ 27 * 18 * eq0 * eq1) &&
    (ibEdges st.cur).all λ sp ↦
      let spN := nxtT st sp
      let lyapOk := decide ((1000 * yaC + ybC) * lyapV spN * 100 ≤
        99 * lyapV s0 * 1000 * 18 * eq0 * eq1)
      let mAnyOk := decide (yaC * mAnyNum spN ≤ mAnyNum s0 * 18 * eq0 * eq1)
      let noS12 := !(sp.sb == .U2 && ((sp.i == 2 && sp.j == 1) || (sp.i == 4 && sp.j == 5)))
      let b4Ok :=
        (if isLS s0 then
          decide (2 * yaC * mAnyNum spN * 100 < 198 * 3 * 315 * 18 * eq0 * eq1) ||
          (isLM1 spN && st.ya == ⟨42, 0, 0, 0⟩) else true) &&
        (if isLM1 s0 then
          decide (14 * yaC * mAnyNum spN * 100 < 198 * 9 * 315 * 18 * eq0 * eq1) ||
          (isLM2O spN && st.ya == ⟨6, 48, 0, 0⟩ && eq0 == 7) ||
          (isLM2R spN && st.ya == ⟨0, 18, 36, 36⟩ && eq0 == 5 && eq1 == 5) else true) &&
        (if isLM2O s0 then
          decide (10 * yaC * mAnyNum spN * 100 < 198 * 9 * 315 * 18 * eq0 * eq1) else true) &&
        (if isLM2R s0 then
          decide (238 * yaC * mAnyNum spN * 100 < 198 * 225 * 315 * 18 * eq0 * eq1) ||
          (isLS spN && st.ya == ⟨6, 24, 0, 0⟩ && eq0 == 5) else true)
      lyapOk && mAnyOk && noS12 && b4Ok
def chkNode (s0 : TNode) (st : SymSt) : Bool :=
  let xC := st.xa.evalCapNum st.q0 st.q1 + st.xb.evalCapNum st.q0 st.q1
  let yC := st.ya.evalCapNum st.q0 st.q1 + st.yb.evalCapNum st.q0 st.q1
  let sC := ((st.xa.add st.xb).add (st.ya.add st.yb)).evalCapNum st.q0 st.q1
  decide (st.nv ≤ 2 ∧ 0 < st.q0 ∧ 0 < st.q1) &&
  decide (xC * 6 ≤ 71 * 18 * st.q0 * st.q1) &&
  decide (yC * 6 ≤ 71 * 18 * st.q0 * st.q1) &&
  decide (sC * 3 ≤ 52 * 18 * st.q0 * st.q1) &&
  match st.p2Data with
  | none => chkNP2 s0 st
  | some (sa, sb) => chkP2 s0 st sa sb
def chkTree (s0 : TNode) : ℕ → SymSt → Bool
  | 0, st => chkNode s0 st && (nonIbEdges st.cur).isEmpty
  | fuel + 1, st =>
    chkNode s0 st &&
    (nonIbEdges st.cur).all λ e ↦
      checkTransitionOk st e.2 &&
      chkTree s0 fuel (stepSym s0 st e.1 e.2)
def chkM6 (p : ℕ × ℕ) : Bool :=
  chkTree ⟨p.1, p.2, .U1_y0, .NORM⟩ 8 (SymSt.init ⟨p.1, p.2, .U1_y0, .NORM⟩) &&
  chkTree ⟨p.1, p.2, .U2, .NORM⟩ 8 (SymSt.init ⟨p.1, p.2, .U2, .NORM⟩) &&
  chkTree ⟨p.1, p.2, .U2, .PR_END⟩ 8 (SymSt.init ⟨p.1, p.2, .U2, .PR_END⟩) &&
  chkTree ⟨p.1, p.2, .U2, .P3O⟩ 8 (SymSt.init ⟨p.1, p.2, .U2, .P3O⟩)
private lemma sym_p01 : chkM6 (0, 1) = true := by decide
private lemma sym_p05 : chkM6 (0, 5) = true := by decide
private lemma sym_p10 : chkM6 (1, 0) = true := by decide
private lemma sym_p11 : chkM6 (1, 1) = true := by decide
private lemma sym_p12 : chkM6 (1, 2) = true := by decide
private lemma sym_p13 : chkM6 (1, 3) = true := by decide
private lemma sym_p14 : chkM6 (1, 4) = true := by decide
private lemma sym_p15 : chkM6 (1, 5) = true := by decide
private lemma sym_p21 : chkM6 (2, 1) = true := by decide
private lemma sym_p23 : chkM6 (2, 3) = true := by decide
private lemma sym_p25 : chkM6 (2, 5) = true := by decide
private lemma sym_p31 : chkM6 (3, 1) = true := by decide
private lemma sym_p32 : chkM6 (3, 2) = true := by decide
private lemma sym_p34 : chkM6 (3, 4) = true := by decide
private lemma sym_p35 : chkM6 (3, 5) = true := by decide
private lemma sym_p41 : chkM6 (4, 1) = true := by decide
private lemma sym_p43 : chkM6 (4, 3) = true := by decide
private lemma sym_p45 : chkM6 (4, 5) = true := by decide
private lemma sym_p50 : chkM6 (5, 0) = true := by decide
private lemma sym_p51 : chkM6 (5, 1) = true := by decide
private lemma sym_p52 : chkM6 (5, 2) = true := by decide
private lemma sym_p53 : chkM6 (5, 3) = true := by decide
private lemma sym_p54 : chkM6 (5, 4) = true := by decide
private lemma sym_p55 : chkM6 (5, 5) = true := by decide
private lemma allMod6Pairs_eq :
    allMod6Pairs = [(0, 1), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
      (2, 1), (2, 3), (2, 5), (3, 1), (3, 2), (3, 4), (3, 5),
      (4, 1), (4, 3), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)] := by
  decide
theorem all_sym_trees_ok :
    allTNs.all (λ s0 ↦ chkTree s0 8 (SymSt.init s0)) = true := by
  have ik : allMod6Pairs.all chkM6 = true := by
    rw [allMod6Pairs_eq]
    simp only [List.all_cons, List.all_nil, Bool.and_true,
      sym_p01, sym_p05, sym_p10, sym_p11, sym_p12, sym_p13, sym_p14, sym_p15,
      sym_p21, sym_p23, sym_p25, sym_p31, sym_p32, sym_p34, sym_p35,
      sym_p41, sym_p43, sym_p45, sym_p50, sym_p51, sym_p52, sym_p53, sym_p54, sym_p55]
  rw [QA] at ik ⊢
  intro s0 tt
  simp only [allTNs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at tt
  rcases tt with ⟨p, hp, h⟩
  have pj := ik p hp
  unfold chkM6 at pj
  simp only [Bool.and_eq_true] at pj
  rcases h with rfl | rfl | rfl | rfl
  · exact pj.1.1.1
  · exact pj.1.1.2
  · exact pj.1.2
  · exact pj.2
lemma rule_PR_END {Y₀ z₀ : ℕ} (b51 : Y₀.Prime) (g63 : 5 < Y₀)
    (tm : 3 ∣ Y₀ + 2 * z₀)
    (i4 : (lpf (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3)).Prime)
    (f31 : 5 ≤ lpf (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3))
    (fr : lpf (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3) ∣ (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3)) :
    7 ≤ lpf (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3) := by
  set q := lpf (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3)
  have g55 : q ≠ 5 := by
    intro h5
    rw [h5] at fr
    have b3 : 3 * (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3) = 4 * Y₀ + 5 * z₀ := by
      have w0 := Q1 tm; omega
    have h5d : 5 ∣ 4 * Y₀ + 5 * z₀ := b3 ▸ Qf fr 3
    have d57 : 5 ∣ 4 * Y₀ := (XK ⟨z₀, by ring⟩).1 h5d
    have e81 : 5 ∣ Y₀ := (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).1 d57 |>.resolve_left (by decide)
    rcases b51.eq_one_or_self_of_dvd 5 e81 with h | h <;> omega
  have g54 : q ≠ 6 := λ h ↦ by rw [h] at i4; exact absurd i4 (by decide)
  omega
lemma p3o_ratio_gap {q₁ q2 : ℕ} (dm : q₁.Prime) (h51 : 5 ≤ q₁)
    (g2 : q2.Prime) (h52 : 5 ≤ q2) (g70 : q2 < 17) :
    |(1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) - 1 / 3| > 3 / 1000 ∧
    |(1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) - 1| > 3 / 1000 := by
  have ix : q2 = 5 ∨ q2 = 7 ∨ q2 = 11 ∨ q2 = 13 := by
    interval_cases q2 <;> simp_all <;> exact absurd g2 (by decide)
  constructor
  · have h1 : (1 : ℝ) < 1 + 8 / (q₁ : ℝ) := by
      have : (0 : ℝ) < 8 / (q₁ : ℝ) := by positivity
      linarith
    have h2 : (17 / 13 : ℝ) ≤ 1 + 4 / (q2 : ℝ) := by
      rcases ix with rfl | rfl | rfl | rfl <;> norm_num
    have n0 : (1 / 3 : ℝ) + 3 / 1000 < (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) := by
      nlinarith
    rw [Q4 (by linarith)]; linarith
  · by_cases e91 : 17 ≤ q₁
    · have e90 : 1 + 8 / (q₁ : ℝ) ≤ 25 / 17 := by
        have : (17 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast e91
        have : 8 / (q₁ : ℝ) ≤ 8 / 17 := by gcongr
        linarith
      have c50 : 1 + 4 / (q2 : ℝ) ≤ 9 / 5 := by
        have : (5 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast h52
        have : 4 / (q2 : ℝ) ≤ 4 / 5 := by gcongr
        linarith
      have d0 : (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) < 1 - 3 / 1000 := by
        have g29 : (0 : ℝ) ≤ 1 + 8 / (q₁ : ℝ) := by positivity
        nlinarith
      rw [abs_of_neg (by linarith)]; linarith
    · have tw : q₁ = 5 ∨ q₁ = 7 ∨ q₁ = 11 ∨ q₁ = 13 := by
        interval_cases q₁ <;> simp_all <;> exact absurd dm (by decide)
      rcases tw with rfl | rfl | rfl | rfl <;>
        rcases ix with rfl | rfl | rfl | rfl <;> norm_num
lemma rule_P3O {v₁ v₄ q₁ q2 z_p z₁ Y₁ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (dm : q₁.Prime) (h51 : 5 ≤ q₁) (g2 : q2.Prime) (h52 : 5 ≤ q2)
    (a27 : ∃ a : ℕ, v₁ = 3 ^ a) (gw : ∃ c : ℕ, v₄ = 3 ^ c)
    (j8 : (Y₁ : ℝ) = (1 + 8 / (q₁ : ℝ)) * (v₁ : ℝ) - (2 / (q₁ : ℝ)) * (z_p : ℝ))
    (oo : (z_p : ℝ) ≤ 3 * ε * (v₁ : ℝ)) (fg : (z₁ : ℝ) ≤ ε * (Y₁ : ℝ))
    (u8     : (v₄ : ℝ) = (1 / 3 : ℝ) * (1 + 4 / (q2 : ℝ)) * (Y₁ : ℝ) +
      (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) * (z₁ : ℝ)) :
    17 ≤ q2 := by
  by_contra d0
  push Not at d0
  obtain ⟨a, rfl⟩ := a27
  obtain ⟨c, rfl⟩ := gw
  push_cast at j8 oo u8
  have r0 : (0 : ℝ) < (3 ^ a : ℝ) := by positivity
  have b50 : (5 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast h51
  have f35 : (5 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast h52
  have c44 : 8 / (q₁ : ℝ) ≤ 8 / 5 := by gcongr
  have g69 : 2 / (q₁ : ℝ) ≤ 2 / 5 := by gcongr
  have c46 : 4 / (q2 : ℝ) ≤ 4 / 5 := by gcongr
  have e86 : 3 / (q2 : ℝ) ≤ 3 / 5 := by gcongr
  have q4 : (Y₁ : ℝ) ≤ (13 / 5 : ℝ) * (3 ^ a : ℝ) := by
    have o1 : 0 ≤ (2 / (q₁ : ℝ)) * (z_p : ℝ) := by positivity
    nlinarith only [j8, c44, r0, o1]
  have u6 : (z₁ : ℝ) ≤ (13 / 5 : ℝ) * ε * (3 ^ a : ℝ) := by
    have h1 := Qb q4 hε.le
    linarith only [fg, h1]
  have yl : (3 ^ c : ℝ) - (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) * (3 ^ a : ℝ) =
      -(2 / (3 * (q₁ : ℝ))) * (1 + 4 / (q2 : ℝ)) * (z_p : ℝ) +
      (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) * (z₁ : ℝ) := by
    rw [u8, j8]; ring
  have a57 : (2 / (3 * (q₁ : ℝ))) * (1 + 4 / (q2 : ℝ)) * (z_p : ℝ) ≤ 3 * ε * (3 ^ a : ℝ) := by
    have h1 : 2 / (3 * (q₁ : ℝ)) ≤ 2 / 15 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [b50]
    have h2 : (2 / (3 * (q₁ : ℝ))) * (1 + 4 / (q2 : ℝ)) ≤ (2 / 15) * (9 / 5) :=
      Qh h1 (by linarith only [c46]) (by positivity) (by positivity)
    have h3 : (2 / (3 * (q₁ : ℝ))) * (1 + 4 / (q2 : ℝ)) * (z_p : ℝ) ≤ (2 / 15) * (9 / 5) * (3 * ε * (3 ^ a : ℝ)) :=
      Qh h2 oo (by positivity) (by positivity)
    have f0 : 0 ≤ ε * (3 ^ a : ℝ) := by positivity
    linarith only [h3, f0]
  have a47 : (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) * (z₁ : ℝ) ≤ 3 * ε * (3 ^ a : ℝ) := by
    have h1 : (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) ≤ (2 / 3) * (8 / 5) := by linarith only [e86]
    have h2 : (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) * (z₁ : ℝ) ≤ (2 / 3) * (8 / 5) * ((13 / 5 : ℝ) * ε * (3 ^ a : ℝ)) :=
      Qh h1 u6 (by positivity) (by positivity)
    have f0 : 0 ≤ ε * (3 ^ a : ℝ) := by positivity
    linarith only [h2, f0]
  have x7        : |(3 ^ c : ℝ) / (3 ^ a : ℝ) - (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ))| ≤ 3 / 1000 := by
    have w0 : (3 ^ c : ℝ) / (3 ^ a : ℝ) - (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) =
        ((3 ^ c : ℝ) - (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) * (3 ^ a : ℝ)) / (3 ^ a : ℝ) := by
      field_simp
    rw [w0, abs_div, Q4 r0, div_le_iff₀ r0, Za]
    have a56 : 0 ≤ (2 / (3 * (q₁ : ℝ))) * (1 + 4 / (q2 : ℝ)) * (z_p : ℝ) := by positivity
    have a45 : 0 ≤ (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) * (z₁ : ℝ) := by positivity
    have h3e : 3 * ε * (3 ^ a : ℝ) ≤ (3 / 1000 : ℝ) * (3 ^ a : ℝ) := by
      exact Qa (by linarith only [a6]) r0.le
    constructor <;> linarith only [yl, a57, a47, a56, a45, h3e]
  have e28 : (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) := by
    have h1 : 1 ≤ 1 + 8 / (q₁ : ℝ) := by linarith only [show (0 : ℝ) ≤ 8 / (q₁ : ℝ) by positivity]
    have h2 : 1 ≤ 1 + 4 / (q2 : ℝ) := by linarith only [show (0 : ℝ) ≤ 4 / (q2 : ℝ) by positivity]
    nlinarith only [h1, h2]
  have e29 : (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) ≤ 39 / 25 := by
    have h1 : 1 + 8 / (q₁ : ℝ) ≤ 13 / 5 := by linarith only [c44]
    have h2 : 1 + 4 / (q2 : ℝ) ≤ 9 / 5 := by linarith only [c46]
    have f0 : 0 ≤ 1 + 8 / (q₁ : ℝ) := by positivity
    nlinarith only [h1, h2, f0]
  have ov : (1 / 3 : ℝ) - 3 / 1000 ≤ (3 ^ c : ℝ) / (3 ^ a : ℝ) := by
    linarith [(Za.1 x7).1]
  have ow : (3 ^ c : ℝ) / (3 ^ a : ℝ) ≤ 39 / 25 + 3 / 1000 := by
    linarith [(Za.1 x7).2]
  have bw     : (3 ^ c : ℝ) / (3 ^ a : ℝ) = 1 / 3 ∨ (3 ^ c : ℝ) / (3 ^ a : ℝ) = 1 := by
    by_cases hca : c = a
    · right; subst hca; exact div_self r0.ne'
    · by_cases b73 : c < a
      · have d1 : c + 1 ≤ a := b73
        by_cases h1 : c + 1 = a
        · left; subst h1; rw [pow_succ]; field_simp
        · have b81 : c + 2 ≤ a := by omega
          have d6 : (3 ^ (c + 2) : ℝ) ≤ (3 ^ a : ℝ) := by
            exact_mod_cast QX (by decide : 1 ≤ 3) b81
          have g62 : (3 ^ c : ℝ) / (3 ^ a : ℝ) ≤ 1 / 9 := by
            rw [div_le_iff₀ r0]
            have : (3 ^ (c + 2) : ℝ) = 9 * (3 ^ c : ℝ) := by rw [Qi]; norm_num; ring
            linarith
          linarith
      · have ar : a + 1 ≤ c := by omega
        have d6 : (3 ^ (a + 1) : ℝ) ≤ (3 ^ c : ℝ) := by
          exact_mod_cast QX (by decide : 1 ≤ 3) ar
        have g64 : 3 ≤ (3 ^ c : ℝ) / (3 ^ a : ℝ) := by
          rw [le_div_iff₀ r0]
          have : (3 ^ (a + 1) : ℝ) = 3 * (3 ^ a : ℝ) := by rw [pow_succ]; ring
          linarith
        linarith
  obtain ⟨hg1, hg2⟩ := p3o_ratio_gap dm h51 g2 h52 d0
  rcases bw with b2 | b2
  · rw [b2, Xm] at x7; linarith
  · rw [b2, Xm] at x7; linarith
structure P2Spec (s0 : TNode) (st : SymSt) (sa sb : Poly2) : Prop where
  nv_le1 : st.nv ≤ 1
  sa_noU1 : sa.noU1 = true
  sb_noU1 : sb.noU1 = true
  ya_noU1 : st.ya.noU1 = true
  yb_noU1 : st.yb.noU1 = true
  xa_noU1 : st.xa.noU1 = true
  xb_noU1 : st.xb.noU1 = true
  den_pos : 0 < sa.c0 ∨ (0 < sa.c1 ∧ st.ya.c0 = 0)
  inc : st.ya.c0 * sa.c1 ≤ st.ya.c1 * sa.c0
  alpha_le2 : (if sa.c0 == 0 then st.ya.c1 else st.ya.c0 * st.q0 + st.ya.c1) ≤
      2 * (if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1)
  sa_le4 : sa.evalCapNum st.q0 1 ≤ 4 * 18 * st.q0
  sb_ge1 : 18 ≤ sb.c0
  sb_le7 : sb.evalCapNum st.q0 1 ≤ 7 * 18 * st.q0
  sa_le_mAny : sa.evalCapNum st.q0 1 * 315 ≤ mAnyNum s0 * 18 * st.q0
  beta_sign :
    let k0 : ℤ := (st.yb.c0 : ℤ) * sa.c0 - (st.ya.c0 : ℤ) * sb.c0
    let k1 : ℤ := (st.yb.c0 : ℤ) * sa.c1 + (st.yb.c1 : ℤ) * sa.c0 -
                  (st.ya.c0 : ℤ) * sb.c1 - (st.ya.c1 : ℤ) * sb.c0
    let k2 : ℤ := (st.yb.c1 : ℤ) * sa.c1 - (st.ya.c1 : ℤ) * sb.c1
    (0 ≤ k0 ∧ 0 ≤ k1 ∧ 0 ≤ k2) ∨ (k0 ≤ 0 ∧ k1 ≤ 0 ∧ k2 ≤ 0 ∧ (k0 < 0 ∨ k1 < 0 ∨ k2 < 0))
  beta_bd :
    let k0 : ℤ := (st.yb.c0 : ℤ) * sa.c0 - (st.ya.c0 : ℤ) * sb.c0
    let k1 : ℤ := (st.yb.c0 : ℤ) * sa.c1 + (st.yb.c1 : ℤ) * sa.c0 -
                  (st.ya.c0 : ℤ) * sb.c1 - (st.ya.c1 : ℤ) * sb.c0
    let k2 : ℤ := (st.yb.c1 : ℤ) * sa.c1 - (st.ya.c1 : ℤ) * sb.c1
    if sa.c0 = 0 then k0 = 0 ∧ k1.natAbs * st.q0 + k2.natAbs ≤ 3 * sa.c1 * st.q0 * 18
    else k0.natAbs * st.q0 * st.q0 + k1.natAbs * st.q0 + k2.natAbs ≤ 3 * sa.c0 * st.q0 * st.q0 * 18
  b4_ls : isLS s0 = true → 2 * sa.evalCapNum st.q0 1 * 100 < 198 * 3 * 18 * st.q0
  b4_m1 : isLM1 s0 = true →
      14 * sa.evalCapNum st.q0 1 * 100 < 198 * 9 * 18 * st.q0 ∨ sa = ⟨24, 0, 0, 0⟩
  b4_m2p3o : isLM2O s0 = true →
      10 * sa.evalCapNum st.q0 1 * 100 < 198 * 9 * 18 * st.q0 ∨ sa = ⟨36, 0, 0, 0⟩
  b4_m2pr : isLM2R s0 = true →
      238 * sa.evalCapNum st.q0 1 * 100 < 198 * 225 * 18 * st.q0 ∨ sa = ⟨36, 0, 0, 0⟩
  neg_filter :
    let k0 : ℤ := (st.yb.c0 : ℤ) * sa.c0 - (st.ya.c0 : ℤ) * sb.c0
    let k1 : ℤ := (st.yb.c0 : ℤ) * sa.c1 + (st.yb.c1 : ℤ) * sa.c0 -
                  (st.ya.c0 : ℤ) * sb.c1 - (st.ya.c1 : ℤ) * sb.c0
    let k2 : ℤ := (st.yb.c1 : ℤ) * sa.c1 - (st.ya.c1 : ℤ) * sb.c1
    (k0 ≤ 0 ∧ k1 ≤ 0 ∧ k2 ≤ 0 ∧ (k0 < 0 ∨ k1 < 0 ∨ k2 < 0)) →
    ∀ sp ∈ ibEdges st.cur,
      let spN := nxtT st sp
      let alphaNum := if sa.c0 == 0 then st.ya.c1 else st.ya.c0 * st.q0 + st.ya.c1
      let alphaDen := if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1
      alphaNum * mAnyNum spN * 100 < 198 * alphaDen * 315 ∨
      (isS12 s0 = true ∧ alphaNum * mAnyNum spN ≤ 4 * alphaDen * 315) ∨
      (isLS spN = true ∧ sa.c1 = 0 ∧ st.ya.c1 = 0 ∧ 3 * st.ya.c0 = 2 * sa.c0)
  no_s12 : ∀ sp ∈ ibEdges st.cur, isS12 (nxtT st sp) = false
lemma chkP2Sp {s0 : TNode} {st : SymSt} {sa sb : Poly2}
    (h : chkP2 s0 st sa sb = true) : P2Spec s0 st sa sb := by
  unfold chkP2 at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, q8⟩, wi⟩, j9⟩, h13⟩, h14⟩, h15⟩, qb⟩, qa⟩, h18⟩, h19⟩
  refine ⟨Qn h1, h2, h3, h4, h5, h6, h7, ?_, Qn h9, Qn q8,
    Qn wi, Qn j9, Qn h13, Qn h14, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Qm] at h8; exact h8
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at h15; exact h15
  · split_ifs with h0
    · have hb : (sa.c0 == 0) = true := Qm.2 h0
      rw [Qz hb] at qb; exact Qn qb
    · have hb : (sa.c0 == 0) = false := beq_false_of_ne h0
      rw [QN (by simp [hb])] at qb; exact Qn qb
  · intro ja; rcases qa with ⟨⟨⟨ha, _⟩, _⟩, _⟩; rw [Qz ja] at ha; exact Qn ha
  · intro t2; rcases qa with ⟨⟨⟨_, hb⟩, _⟩, _⟩; rw [Qz t2] at hb
    simp only [Bool.or_eq_true, decide_eq_true_eq, Qm] at hb; exact hb
  · intro p6; rcases qa with ⟨⟨_, hc⟩, _⟩; rw [Qz p6] at hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, Qm] at hc; exact hc
  · intro hm3; rcases qa with ⟨_, hd⟩; rw [Qz hm3] at hd
    simp only [Bool.or_eq_true, decide_eq_true_eq, Qm] at hd; exact hd
  · dsimp only
    intro k4 sp b9
    rw [Qz (decide_eq_true k4), QA] at h18
    have ki := h18 sp b9
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ki
    rcases ki with (ha | hb) | ⟨⟨⟨ca, jc⟩, hc3⟩, hc4⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨ca, Qm.1 jc, Qm.1 hc3, Qm.1 hc4⟩)
  · intro sp b9
    rw [QA] at h19
    have ki := h19 sp b9
    unfold isS12 nxtT; dsimp only
    rw [Bool.not_eq_true'] at ki
    exact ki
structure NP2Spec (s0 : TNode) (st : SymSt) : Prop where
  yb_le :
    let (eq0, eq1) := effCaps s0 st
    st.yb.evalCapNum eq0 eq1 * 5 ≤ 27 * 18 * eq0 * eq1
  edge : ∀ sp ∈ ibEdges st.cur,
    let (eq0, eq1) := effCaps s0 st
    let yaC := st.ya.evalCapNum eq0 eq1
    let ybC := st.yb.evalCapNum eq0 eq1
    let spN := nxtT st sp
    (1000 * yaC + ybC) * lyapV spN * 100 ≤ 99 * lyapV s0 * 1000 * 18 * eq0 * eq1 ∧
    yaC * mAnyNum spN ≤ mAnyNum s0 * 18 * eq0 * eq1 ∧
    isS12 spN = false ∧
    (isLS s0 = true →
      2 * yaC * mAnyNum spN * 100 < 198 * 3 * 315 * 18 * eq0 * eq1 ∨
      (isLM1 spN = true ∧ st.ya = ⟨42, 0, 0, 0⟩)) ∧
    (isLM1 s0 = true →
      14 * yaC * mAnyNum spN * 100 < 198 * 9 * 315 * 18 * eq0 * eq1 ∨
      (isLM2O spN = true ∧ st.ya = ⟨6, 48, 0, 0⟩ ∧ eq0 = 7) ∨
      (isLM2R spN = true ∧ st.ya = ⟨0, 18, 36, 36⟩ ∧ eq0 = 5 ∧ eq1 = 5)) ∧
    (isLM2O s0 = true →
      10 * yaC * mAnyNum spN * 100 < 198 * 9 * 315 * 18 * eq0 * eq1) ∧
    (isLM2R s0 = true →
      238 * yaC * mAnyNum spN * 100 < 198 * 225 * 315 * 18 * eq0 * eq1 ∨
      (isLS spN = true ∧ st.ya = ⟨6, 24, 0, 0⟩ ∧ eq0 = 5))
lemma chkNP2Sp {s0 : TNode} {st : SymSt}
    (d5 : st.path.isEmpty = false) (h : chkNP2 s0 st = true) : NP2Spec s0 st := by
  unfold chkNP2 at h
  simp only [d5, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bool.and_eq_true, QA] at h
  refine ⟨Qn h.1, λ sp b9 ↦ ?_⟩
  have he := h.2 sp b9
  rcases he with ⟨⟨⟨zx, hmA⟩, e6⟩, ⟨⟨⟨hb1, nc⟩, hb3⟩, vk⟩⟩
  refine ⟨Qn zx, Qn hmA, ?_, ?_, ?_, ?_, ?_⟩
  · unfold isS12 nxtT; dsimp only; rw [Bool.not_eq_true'] at e6; exact e6
  · intro ja; rw [Qz ja] at hb1
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Qm] at hb1; exact hb1
  · intro t2; rw [Qz t2] at nc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Qm] at nc
    rcases nc with (ha | ⟨⟨hb, hc⟩, hd⟩) | ⟨⟨⟨he1, he2⟩, he3⟩, he4⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl ⟨hb, hc, hd⟩)
    · exact Or.inr (Or.inr ⟨he1, he2, he3, he4⟩)
  · intro p6; rw [Qz p6] at hb3; exact Qn hb3
  · intro hm3; rw [Qz hm3] at vk
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Qm] at vk
    rcases vk with ha | ⟨⟨hb, hc⟩, hd⟩
    · exact Or.inl ha
    · exact Or.inr ⟨hb, hc, hd⟩
structure SymSpec (s0 : TNode) (st : SymSt) : Prop where
  nv_le2 : st.nv ≤ 2
  q0_pos : 0 < st.q0
  q1_pos : 0 < st.q1
  x_cap : (st.xa.evalCapNum st.q0 st.q1 + st.xb.evalCapNum st.q0 st.q1) * 6 ≤ 71 * 18 * st.q0 * st.q1
  y_cap : (st.ya.evalCapNum st.q0 st.q1 + st.yb.evalCapNum st.q0 st.q1) * 6 ≤ 71 * 18 * st.q0 * st.q1
  s_cap : ((st.xa.add st.xb).add (st.ya.add st.yb)).evalCapNum st.q0 st.q1 * 3 ≤ 52 * 18 * st.q0 * st.q1
  nonP2 : st.p2Data = none → st.path.isEmpty = false → NP2Spec s0 st
  p2 : ∀ sa sb, st.p2Data = some (sa, sb) → P2Spec s0 st sa sb
lemma chkNdSp {s0 : TNode} {st : SymSt} (h : chkNode s0 st = true) :
    SymSpec s0 st := by
  unfold chkNode at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have qc := Qn h1
  refine ⟨qc.1, qc.2.1, qc.2.2, Qn h2, Qn h3, Qn h4, ?_, ?_⟩
  · intro jj d5; rw [jj] at h5; exact chkNP2Sp d5 h5
  · intro sa sb p3; rw [p3] at h5; exact chkP2Sp h5
def TagInv (ε : ℝ) (Y₀ z₀ : ℕ) : TTag → Prop
  | .NORM => True
  | .PR_END => Y₀.Prime ∧ 5 < Y₀
  | .P3O => Y₀.Prime ∧ 5 < Y₀ ∧ ((z₀ : ℝ) ≤ ε * (Y₀ : ℝ) →
      ∃ (a q₁ z_p : ℕ), q₁.Prime ∧ 5 ≤ q₁ ∧
        (Y₀ : ℝ) = (1 + 8 / (q₁ : ℝ)) * (3 ^ a : ℝ) - (2 / (q₁ : ℝ)) * (z_p : ℝ) ∧
        (z_p : ℝ) ≤ 3 * ε * (3 ^ a : ℝ))
noncomputable def exSym (a b K0 N₁ : ℕ) (s0 : TNode) (start : ℕ) :
    ℕ → SymSt × ℝ × ℝ
  | 0 => (SymSt.init s0, 0, 0)
  | r + 1 =>
    let (st, u0, u1) := exSym a b K0 N₁ s0 start r
    let idx := start + r
    let lbl := orbK a b K0 N₁ idx
    let sp := orbA a b K0 N₁ (idx + 1)
    let st' := stepSym s0 st sp lbl
    let s := sumAt a b (N₁ + idx)
    let u := (1 : ℝ) / (lpf s : ℝ)
    let u₀' := if lbl = .pq ∧ st.nv = 0 then u else u0
    let u₁' := if lbl = .pq ∧ st.nv = 1 then u else u1
    (st', u₀', u₁')
lemma checkSymTree_step {s0 : TNode} {fuel : ℕ} {st : SymSt}
    (h : chkTree s0 (fuel + 1) st = true) {e : ASt × SKind}
    (he : e ∈ nonIbEdges st.cur) :
    chkNode s0 st = true ∧ checkTransitionOk st e.2 = true ∧
    chkTree s0 fuel (stepSym s0 st e.1 e.2) = true := by
  unfold chkTree at h
  simp only [Bool.and_eq_true, QA] at h
  exact ⟨h.1, (h.2 e he).1, (h.2 e he).2⟩
lemma chkTrNd {s0 : TNode} {fuel : ℕ} {st : SymSt}
    (h : chkTree s0 fuel st = true) : chkNode s0 st = true := by
  cases fuel <;> (unfold chkTree at h; simp only [Bool.and_eq_true] at h; exact h.1)
structure ExInv (a b K0 N₁ : ℕ) (s0 : TNode) (start r : ℕ) : Prop where
  cur_eq : (exSym a b K0 N₁ s0 start r).1.cur = orbA a b K0 N₁ (start + r)
  path_len : (exSym a b K0 N₁ s0 start r).1.path.length = r
  tree_ok : chkTree s0 (8 - r) (exSym a b K0 N₁ s0 start r).1 = true
  u0_nonneg : 0 ≤ (exSym a b K0 N₁ s0 start r).2.1
  u0_le : (exSym a b K0 N₁ s0 start r).2.1 ≤ 1 / ((exSym a b K0 N₁ s0 start r).1.q0 : ℝ)
  u1_nonneg : 0 ≤ (exSym a b K0 N₁ s0 start r).2.2
  u1_le : (exSym a b K0 N₁ s0 start r).2.2 ≤ 1 / ((exSym a b K0 N₁ s0 start r).1.q1 : ℝ)
  nv0 : (exSym a b K0 N₁ s0 start r).1.nv = 0 →
    (exSym a b K0 N₁ s0 start r).2.1 = 0 ∧ (exSym a b K0 N₁ s0 start r).2.2 = 0 ∧
    (exSym a b K0 N₁ s0 start r).1.xa.isConst = true ∧ (exSym a b K0 N₁ s0 start r).1.xb.isConst = true ∧
    (exSym a b K0 N₁ s0 start r).1.ya.isConst = true ∧ (exSym a b K0 N₁ s0 start r).1.yb.isConst = true ∧
    ∀ sa sb, (exSym a b K0 N₁ s0 start r).1.p2Data = some (sa, sb) →
      sa.isConst = true ∧ sb.isConst = true
  nv1 : (exSym a b K0 N₁ s0 start r).1.nv = 1 →
    (exSym a b K0 N₁ s0 start r).2.2 = 0 ∧
    (exSym a b K0 N₁ s0 start r).1.xa.noU1 = true ∧ (exSym a b K0 N₁ s0 start r).1.xb.noU1 = true ∧
    (exSym a b K0 N₁ s0 start r).1.ya.noU1 = true ∧ (exSym a b K0 N₁ s0 start r).1.yb.noU1 = true ∧
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ (exSym a b K0 N₁ s0 start r).1.q0 ≤ q ∧
      (exSym a b K0 N₁ s0 start r).2.1 = 1 / (q : ℝ)
  nv2 : (exSym a b K0 N₁ s0 start r).1.nv = 2 →
    ∃ q₀ q₁ : ℕ, q₀.Prime ∧ q₁.Prime ∧ 5 ≤ q₀ ∧ 5 ≤ q₁ ∧
      (exSym a b K0 N₁ s0 start r).1.q0 ≤ q₀ ∧ (exSym a b K0 N₁ s0 start r).1.q1 ≤ q₁ ∧
      (exSym a b K0 N₁ s0 start r).2.1 = 1 / (q₀ : ℝ) ∧
      (exSym a b K0 N₁ s0 start r).2.2 = 1 / (q₁ : ℝ)
  x_eq : (term a b (N₁ + start + r) : ℝ) =
    (exSym a b K0 N₁ s0 start r).1.xa.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 *
      (term a b (N₁ + start) : ℝ) +
    (exSym a b K0 N₁ s0 start r).1.xb.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 *
      (term a b (N₁ + start + 1) : ℝ)
  y_eq : (term a b (N₁ + start + r + 1) : ℝ) =
    (exSym a b K0 N₁ s0 start r).1.ya.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 *
      (term a b (N₁ + start) : ℝ) +
    (exSym a b K0 N₁ s0 start r).1.yb.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 *
      (term a b (N₁ + start + 1) : ℝ)
  p2_eq : ∀ sa sb, (exSym a b K0 N₁ s0 start r).1.p2Data = some (sa, sb) →
    ∃ m : ℕ, 2 ≤ m ∧ ((2 ^ m : ℕ) : ℝ) =
      sa.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 * (term a b (N₁ + start) : ℝ) +
      sb.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 * (term a b (N₁ + start + 1) : ℝ)
lemma exSnd {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ} (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    {start : ℕ} {s0 : TNode}
    (s3 : valT s0 = true)
    (o2 : orbA a b K0 N₁ start = s0.toAuto)
    (u9 : TagInv ε (term a b (N₁ + start)) (term a b (N₁ + start + 1)) s0.tag)
    {r : ℕ} (hr8 : r ≤ 8)
    (n6 : ∀ i < r, orbK a b K0 N₁ (start + i) ≠ .Ib) :
    ExInv a b K0 N₁ s0 start r := by
  have t1 := orbit_track orb a4 a0 a5
  have e7 : ∀ {A B : Poly2}, A.isConst = true → B.isConst = true → (A.add B).isConst = true := by
    intro A B hA hB; unfold Poly2.isConst Poly2.add at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have dq : ∀ {A : Poly2}, A.isConst = true → A.div2.isConst = true := by
    intro A hA; unfold Poly2.isConst Poly2.div2 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have r7 : ∀ {A : Poly2}, A.isConst = true → A.div3.isConst = true := by
    intro A hA; unfold Poly2.isConst Poly2.div3 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have j4 : ∀ {A B : Poly2}, A.noU1 = true → B.noU1 = true → (A.add B).noU1 = true := by
    intro A B hA hB; unfold Poly2.noU1 Poly2.add at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have gf : ∀ {A : Poly2}, A.noU1 = true → A.div2.noU1 = true := by
    intro A hA; unfold Poly2.noU1 Poly2.div2 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have t3 : ∀ {A : Poly2}, A.noU1 = true → A.div3.noU1 = true := by
    intro A hA; unfold Poly2.noU1 Poly2.div3 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have dr : ∀ {A : Poly2}, A.isConst = true → A.noU1 = true := by
    intro A hA; unfold Poly2.isConst Poly2.noU1 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have bb : ∀ {A : Poly2}, A.isConst = true → (A.mulVar 0).noU1 = true := by
    intro A _; rfl
  induction r with
  | zero =>
    have b23 : chkTree s0 8 (SymSt.init s0) = true :=
      QA.1 all_sym_trees_ok s0 ((memTNs s0).2 s3)
    refine ⟨?_, rfl, b23, Qr 0, by norm_num [exSym, SymSt.init], Qr 0, by norm_num [exSym, SymSt.init],
      λ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, λ _ _ h ↦ by cases h⟩,
      λ h ↦ by simp [exSym, SymSt.init] at h, λ h ↦ by simp [exSym, SymSt.init] at h,
      ?_, ?_, λ _ _ h ↦ by cases h⟩
    · simp [exSym, SymSt.init, o2]
    · simp [exSym, SymSt.init, Poly2.evalR_one, Poly2.evalR_zero]
    · simp [exSym, SymSt.init, Poly2.evalR_one, Poly2.evalR_zero]
  | succ r ih =>
    have b6 := ih (by omega) (λ i hi ↦ n6 i (by omega))
    set res := exSym a b K0 N₁ s0 start r
    set st := res.1
    set u0 := res.2.1
    set u1 := res.2.2
    set idx := start + r
    set lbl := orbK a b K0 N₁ idx
    set sp := orbA a b K0 N₁ (idx + 1)
    have ue : lbl ≠ .Ib := n6 r (by omega)
    have gd : (sp, lbl) ∈ nonIbEdges st.cur := b6.cur_eq ▸ (t1 idx).2.2.2 ue
    have d13 : 8 - r = (8 - (r + 1)) + 1 := by omega
    have w5 := b6.tree_ok
    rw [d13] at w5
    obtain ⟨zw, f5, e8⟩ := checkSymTree_step w5 gd
    have f75 : 2 ≤ term a b (N₁ + idx) := term_ge_two a b orb.ha orb.hb _ (by have := orb.hN₀; omega)
    have f73 : 2 ≤ term a b (N₁ + idx + 1) := term_ge_two a b orb.ha orb.hb _ (by have := orb.hN₀; omega)
    have b36 : 4 ≤ sumAt a b (N₁ + idx) := by unfold sumAt; omega
    have m7        : (sumAt a b (N₁ + idx) : ℝ) =
        (st.xa.add st.ya).evalR u0 u1 * (term a b (N₁ + start) : ℝ) +
        (st.xb.add st.yb).evalR u0 u1 * (term a b (N₁ + start + 1) : ℝ) := by
      unfold sumAt; push_cast
      rw [show N₁ + idx = N₁ + start + r by omega, show N₁ + start + r + 1 = N₁ + start + r + 1 from rfl,
          b6.x_eq, b6.y_eq, Poly2.evalR_add, Poly2.evalR_add]
      ring
    have da : N₁ + start + (r + 1) = N₁ + start + r + 1 := by omega
    have cz : N₁ + start + (r + 1) + 1 = N₁ + idx + 2 := by omega
    have c7 : orbK a b K0 N₁ (start + r) = classifyStep K0 (term a b (N₁ + idx)) (term a b (N₁ + idx + 1)) := rfl
    cases a8 : orbK a b K0 N₁ (start + r) with
    | Ib => exact absurd a8 ue
    | pr =>
      dsimp only [sp, lbl, idx] at e8; rw [a8] at e8
      have o0 : (sumAt a b (N₁ + idx)).Prime := by
        rw [a8] at c7; dsimp only [classifyStep] at c7
        by_contra i7; unfold sumAt at i7; rw [if_neg i7] at c7
        split_ifs at c7 <;> cases c7
      have q7 : term a b (N₁ + idx + 2) = sumAt a b (N₁ + idx) := by
        rw [term_add_two, reduceSum_prime_eq o0]
      refine ⟨by simp only [exSym, stepSym, a8, QO],
        by simp only [exSym, stepSym, a8, List.length_append, List.length_singleton, b6.path_len],
        by simpa only [exSym, a8] using e8,
        by simpa only [exSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u0_nonneg,
        by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u0_le,
        by simpa only [exSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u1_nonneg,
        by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u1_le,
        ?_, ?_, by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.nv2,
        ?_, ?_, by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.p2_eq⟩
      · intro h0
        obtain ⟨h1, h2, t0, s9, k6, k5, en⟩ := b6.nv0 (by simpa only [exSym, stepSym, a8] using h0)
        simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using ⟨h1, h2, k6, k5, e7 t0 k6, e7 s9 k5, en⟩
      · intro h1
        obtain ⟨dz, t0, s9, k6, k5, hq⟩ := b6.nv1 (by simpa only [exSym, stepSym, a8] using h1)
        simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using ⟨dz, k6, k5, j4 t0 k6, j4 s9 k5, hq⟩
      · simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte, da] using b6.y_eq
      · rw [cz, q7]; simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using m7
    | p2 =>
      dsimp only [sp, lbl, idx] at e8; rw [a8] at e8
      have g8 : ¬ (sumAt a b (N₁ + idx)).Prime ∧ lpf (sumAt a b (N₁ + idx)) = 2 := by
        rw [a8] at c7; dsimp only [classifyStep] at c7
        split_ifs at c7 with h1 h2 h3 h4 h5
        all_goals try cases c7
        exact ⟨h1, h3⟩
      have b3 : term a b (N₁ + idx + 2) * 2 = sumAt a b (N₁ + idx) := by
        rw [term_add_two, ← g8.2]; exact redMulLpf (by omega) g8.1
      have rp : (term a b (N₁ + idx + 2) : ℝ) = (sumAt a b (N₁ + idx) : ℝ) / 2 := by
        have : (term a b (N₁ + idx + 2) : ℝ) * 2 = (sumAt a b (N₁ + idx) : ℝ) := by exact_mod_cast b3
        linarith
      obtain ⟨m, p6, zt⟩ := pow_two_of_lpf_eq_two (by omega) g8.1 g8.2
      unfold checkTransitionOk at f5; dsimp only [lbl, idx] at f5; rw [a8] at f5
      simp only [Bool.and_eq_true] at f5
      refine ⟨by simp only [exSym, stepSym, a8, QO],
        by simp only [exSym, stepSym, a8, List.length_append, List.length_singleton, b6.path_len],
        by simpa only [exSym, a8] using e8,
        by simpa only [exSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u0_nonneg,
        by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u0_le,
        by simpa only [exSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u1_nonneg,
        by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u1_le,
        ?_, ?_, by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.nv2, ?_, ?_, ?_⟩
      · intro h0
        obtain ⟨h1, h2, t0, s9, k6, k5, _⟩ := b6.nv0 (by simpa only [exSym, stepSym, a8] using h0)
        simp only [exSym, stepSym, a8, reduceCtorEq, ↓reduceIte, false_and]
        refine ⟨h1, h2, k6, k5, dq (e7 t0 k6), dq (e7 s9 k5), ?_⟩
        intro sa sb p3
        simp only [Option.some.injEq, Prod.mk.injEq] at p3
        rcases p3 with ⟨rfl, rfl⟩
        exact ⟨e7 t0 k6, e7 s9 k5⟩
      · intro h1
        obtain ⟨dz, t0, s9, k6, k5, hq⟩ := b6.nv1 (by simpa only [exSym, stepSym, a8] using h1)
        simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using ⟨dz, k6, k5, gf (j4 t0 k6), gf (j4 s9 k5), hq⟩
      · simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte, da] using b6.y_eq
      · rw [cz, rp, m7]
        simp only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte, Poly2.evalR_div2 f5.1.2, Poly2.evalR_div2 f5.2]
        ring
      · intro sa sb p3
        simp only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at p3 ⊢
        rcases p3 with ⟨rfl, rfl⟩
        exact ⟨m, p6, by rw [← zt]; exact m7⟩
    | p3_odd =>
      dsimp only [sp, lbl, idx] at e8; rw [a8] at e8
      have g8 : ¬ (sumAt a b (N₁ + idx)).Prime ∧ lpf (sumAt a b (N₁ + idx)) = 3 := by
        rw [a8] at c7; dsimp only [classifyStep] at c7
        split_ifs at c7 with h1 h2 h3 h4 h5
        all_goals try cases c7
        exact ⟨h1, h4⟩
      have b3 : term a b (N₁ + idx + 2) * 3 = sumAt a b (N₁ + idx) := by
        rw [term_add_two, ← g8.2]; exact redMulLpf (by omega) g8.1
      have ge : (term a b (N₁ + idx + 2) : ℝ) = (sumAt a b (N₁ + idx) : ℝ) / 3 := by
        have : (term a b (N₁ + idx + 2) : ℝ) * 3 = (sumAt a b (N₁ + idx) : ℝ) := by exact_mod_cast b3
        linarith
      unfold checkTransitionOk at f5; dsimp only [lbl, idx] at f5; rw [a8] at f5
      simp only [Bool.and_eq_true] at f5
      refine ⟨by simp only [exSym, stepSym, a8, QO],
        by simp only [exSym, stepSym, a8, List.length_append, List.length_singleton, b6.path_len],
        by simpa only [exSym, a8] using e8,
        by simpa only [exSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u0_nonneg,
        by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u0_le,
        by simpa only [exSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u1_nonneg,
        by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u1_le,
        ?_, ?_, by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.nv2,
        ?_, ?_, by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.p2_eq⟩
      · intro h0
        obtain ⟨h1, h2, t0, s9, k6, k5, en⟩ := b6.nv0 (by simpa only [exSym, stepSym, a8] using h0)
        simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using ⟨h1, h2, k6, k5, r7 (e7 t0 k6), r7 (e7 s9 k5), en⟩
      · intro h1
        obtain ⟨dz, t0, s9, k6, k5, hq⟩ := b6.nv1 (by simpa only [exSym, stepSym, a8] using h1)
        simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using ⟨dz, k6, k5, t3 (j4 t0 k6), t3 (j4 s9 k5), hq⟩
      · simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte, da] using b6.y_eq
      · rw [cz, ge, m7]
        simp only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte, Poly2.evalR_div3 f5.1, Poly2.evalR_div3 f5.2]
        ring
    | p3_ev =>
      dsimp only [sp, lbl, idx] at e8; rw [a8] at e8
      have g8 : ¬ (sumAt a b (N₁ + idx)).Prime ∧ lpf (sumAt a b (N₁ + idx)) = 3 := by
        rw [a8] at c7; dsimp only [classifyStep] at c7
        split_ifs at c7 with h1 h2 h3 h4 h5
        all_goals try cases c7
        exact ⟨h1, h4⟩
      have b3 : term a b (N₁ + idx + 2) * 3 = sumAt a b (N₁ + idx) := by
        rw [term_add_two, ← g8.2]; exact redMulLpf (by omega) g8.1
      have ge : (term a b (N₁ + idx + 2) : ℝ) = (sumAt a b (N₁ + idx) : ℝ) / 3 := by
        have : (term a b (N₁ + idx + 2) : ℝ) * 3 = (sumAt a b (N₁ + idx) : ℝ) := by exact_mod_cast b3
        linarith
      unfold checkTransitionOk at f5; dsimp only [lbl, idx] at f5; rw [a8] at f5
      simp only [Bool.and_eq_true] at f5
      refine ⟨by simp only [exSym, stepSym, a8, QO],
        by simp only [exSym, stepSym, a8, List.length_append, List.length_singleton, b6.path_len],
        by simpa only [exSym, a8] using e8,
        by simpa only [exSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u0_nonneg,
        by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u0_le,
        by simpa only [exSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u1_nonneg,
        by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.u1_le,
        ?_, ?_, by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.nv2,
        ?_, ?_, by simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using b6.p2_eq⟩
      · intro h0
        obtain ⟨h1, h2, t0, s9, k6, k5, en⟩ := b6.nv0 (by simpa only [exSym, stepSym, a8] using h0)
        simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using ⟨h1, h2, k6, k5, r7 (e7 t0 k6), r7 (e7 s9 k5), en⟩
      · intro h1
        obtain ⟨dz, t0, s9, k6, k5, hq⟩ := b6.nv1 (by simpa only [exSym, stepSym, a8] using h1)
        simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte] using ⟨dz, k6, k5, t3 (j4 t0 k6), t3 (j4 s9 k5), hq⟩
      · simpa only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte, da] using b6.y_eq
      · rw [cz, ge, m7]
        simp only [exSym, stepSym, a8, reduceCtorEq, false_and, ↓reduceIte, Poly2.evalR_div3 f5.1, Poly2.evalR_div3 f5.2]
        ring
    | pq =>
      dsimp only [sp, lbl, idx] at e8; rw [a8] at e8
      have g8 : ¬ (sumAt a b (N₁ + idx)).Prime ∧ lpf (sumAt a b (N₁ + idx)) ≠ 2 ∧ lpf (sumAt a b (N₁ + idx)) ≠ 3 := by
        rw [a8] at c7; dsimp only [classifyStep] at c7
        split_ifs at c7 with h1 h2 h3 h4 h5
        all_goals try cases c7
        exact ⟨h1, h3, h4⟩
      set q := lpf (sumAt a b (N₁ + idx))
      have i4 : q.Prime := lpf_prime_of_two_le (by omega)
      have dk : 5 ≤ q := by
        have h2 := i4.two_le
        have ky : q ≠ 4 := λ h ↦ by rw [h] at i4; exact absurd i4 (by decide)
        omega
      have b3 : term a b (N₁ + idx + 2) * q = sumAt a b (N₁ + idx) := by
        rw [term_add_two]; exact redMulLpf (by omega) g8.1
      have a08 : (term a b (N₁ + idx + 2) : ℝ) = (sumAt a b (N₁ + idx) : ℝ) * (1 / (q : ℝ)) := by
        have g51 : (q : ℝ) ≠ 0 := by exact_mod_cast i4.ne_zero
        have : (term a b (N₁ + idx + 2) : ℝ) * (q : ℝ) = (sumAt a b (N₁ + idx) : ℝ) := by exact_mod_cast b3
        field_simp; linarith
      set q_cap := if (st.path == [.pr, .p3_odd] || st.path == [.pr, .p3_ev]) &&
                      (s0.tag == .PR_END || s0.tag == .P3O) then 7 else 5
      have w8        : q_cap ≤ q := by
        dsimp only [q_cap]
        split_ifs with n4
        · simp only [Bool.and_eq_true, Bool.or_eq_true, Qm] at n4
          have pn : (term a b (N₁ + start)).Prime ∧ 5 < term a b (N₁ + start) := by
            rcases n4.2 with ht | ht <;> rw [ht] at u9
            · exact u9
            · exact ⟨u9.1, u9.2.1⟩
          have hr2 : r = 2 := by
            rcases n4.1 with hp | hp <;> (have hpl := b6.path_len; rw [hp] at hpl; exact hpl.symm)
          have n8 : orbK a b K0 N₁ start = .pr := by
            have h2 := hr2; subst h2
            dsimp [st, res, exSym, stepSym] at n4
            cases o9 : orbK a b K0 N₁ start <;> cases f7 : orbK a b K0 N₁ (start + 1) <;>
              simp [o9, f7, SymSt.init] at n4
            all_goals rfl
          have oc : orbK a b K0 N₁ (start + 1) = .p3_odd ∨ orbK a b K0 N₁ (start + 1) = .p3_ev := by
            have h2 := hr2; subst h2
            dsimp [st, res, exSym, stepSym] at n4
            cases o9 : orbK a b K0 N₁ start <;> cases f7 : orbK a b K0 N₁ (start + 1) <;>
              simp [o9, f7, SymSt.init] at n4
            · left; rfl
            · right; rfl
          have zi : (sumAt a b (N₁ + start)).Prime := by
            unfold orbK at n8; dsimp only [classifyStep] at n8
            by_contra i7; unfold sumAt at i7; rw [if_neg i7] at n8
            split_ifs at n8 <;> cases n8
          have c51 : term a b (N₁ + start + 2) = term a b (N₁ + start) + term a b (N₁ + start + 1) := by
            rw [term_add_two, reduceSum_prime_eq zi]; rfl
          have c52 : ¬ (sumAt a b (N₁ + start + 1)).Prime ∧ lpf (sumAt a b (N₁ + start + 1)) = 3 := by
            rcases oc with h1 | h1 <;> (
              unfold orbK at h1; dsimp only [classifyStep] at h1
              rw [show N₁ + (start + 1) = N₁ + start + 1 by omega] at h1
              split_ifs at h1 with c1 c2 c3 c4 c5
              all_goals try cases h1
              exact ⟨c1, c4⟩)
          have c47 : term a b (N₁ + start + 3) * 3 = term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := by
            have hm := redMulLpf (sumAt_ge_four a b orb.ha orb.hb (by have := orb.hN₀; omega) |>.trans' (by omega)) c52.1
            rw [c52.2] at hm
            have ts : sumAt a b (N₁ + start + 1) = term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := by
              unfold sumAt; rw [c51]; omega
            rw [← ts]; exact hm
          have ji : sumAt a b (N₁ + idx) =
              term a b (N₁ + start) + term a b (N₁ + start + 1) +
              (term a b (N₁ + start) + 2 * term a b (N₁ + start + 1)) / 3 := by
            have : N₁ + idx = N₁ + start + 2 := by omega
            rw [this]; unfold sumAt
            rw [show N₁ + start + 2 + 1 = N₁ + start + 3 by omega, c51]
            have ge : term a b (N₁ + start + 3) = (term a b (N₁ + start) + 2 * term a b (N₁ + start + 1)) / 3 := by omega
            rw [ge]
          have d58 : 3 ∣ term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := ⟨term a b (N₁ + start + 3), by omega⟩
          have ox := rule_PR_END pn.1 pn.2 d58 (ji ▸ i4) (ji ▸ dk) (ji ▸ lpf_dvd_of_two_le (by omega))
          rw [← ji] at ox
          exact ox
        · exact dk
      unfold checkTransitionOk at f5; dsimp only [lbl, idx] at f5; rw [a8] at f5
      simp only [Bool.or_eq_true, Bool.and_eq_true, Qm] at f5
      rcases f5 with ⟨⟨d4, ct⟩, cs⟩ | ⟨⟨d4, ct⟩, cs⟩
      · obtain ⟨_, cn, _, _, j6, w4, en⟩ := b6.nv0 d4
        have a30 : 0 ≤ (1 : ℝ) / (q : ℝ) := by positivity
        have a31 : (1 : ℝ) / (q : ℝ) ≤ 1 / (q_cap : ℝ) := by
          have hqc : 0 < q_cap := by dsimp [q_cap]; split_ifs <;> decide
          exact Zc (by exact_mod_cast hqc) (by exact_mod_cast w8)
        refine ⟨by simp only [exSym, stepSym, a8, QO],
          by simp only [exSym, stepSym, a8, List.length_append, List.length_singleton, b6.path_len],
          by simpa only [exSym, a8] using e8,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [exSym, a8, d4, and_self, ↓reduceIte] using a30
        · simpa only [exSym, stepSym, a8, d4, beq_self_eq_true, and_self, ↓reduceIte] using a31
        · simpa only [exSym, a8, d4, show (0 = 1) = False by decide, and_false, ↓reduceIte] using b6.u1_nonneg
        · simpa only [exSym, stepSym, a8, d4, beq_self_eq_true, show (0 = 1) = False by decide, and_false, ↓reduceIte] using b6.u1_le
        · intro h; simp [exSym, stepSym, a8, d4] at h
        · intro _; simp only [exSym, stepSym, a8, d4, ↓reduceIte, and_self, show (0 = 1) = False by decide, and_false, beq_self_eq_true]
          exact ⟨cn, dr j6, dr w4, bb ct, bb cs,
            q, i4, dk, w8, rfl⟩
        · intro h; simp [exSym, stepSym, a8, d4] at h
        · simp only [exSym, stepSym, a8, d4, ↓reduceIte, and_self, show (0 = 1) = False by decide, and_false, beq_self_eq_true, da]
          rw [b6.y_eq, Poly2.evalR_eq_of_isConst j6 u0 u1 (1 / (q : ℝ)) u1,
              Poly2.evalR_eq_of_isConst w4 u0 u1 (1 / (q : ℝ)) u1]
        · rw [cz, a08, m7]
          simp only [exSym, stepSym, a8, d4, ↓reduceIte, and_self, show (0 = 1) = False by decide, and_false, beq_self_eq_true]
          rw [Poly2.evalR_mulVar0 ct, Poly2.evalR_mulVar0 cs,
              Poly2.evalR_eq_of_isConst ct (1 / (q : ℝ)) u1 u0 u1,
              Poly2.evalR_eq_of_isConst cs (1 / (q : ℝ)) u1 u0 u1]
          ring
        · intro sa sb p3
          have fq : st.p2Data = some (sa, sb) := by simpa only [exSym, stepSym, a8, d4] using p3
          obtain ⟨m, p6, d6⟩ := b6.p2_eq sa sb fq
          obtain ⟨e04, e03⟩ := en sa sb fq
          refine ⟨m, p6, ?_⟩
          simp only [exSym, a8, d4, ↓reduceIte, and_self, show (0 = 1) = False by decide, and_false]
          rw [d6, Poly2.evalR_eq_of_isConst e04 u0 u1 (1 / (q : ℝ)) u1,
              Poly2.evalR_eq_of_isConst e03 u0 u1 (1 / (q : ℝ)) u1]
      · obtain ⟨_, _, _, cm, cl, q₀, v4, qv, c81, c66⟩ := b6.nv1 d4
        have a28 : 0 ≤ (1 : ℝ) / (q : ℝ) := by positivity
        have a29 : (1 : ℝ) / (q : ℝ) ≤ 1 / (q_cap : ℝ) := by
          have hqc : 0 < q_cap := by dsimp [q_cap]; split_ifs <;> decide
          exact Zc (by exact_mod_cast hqc) (by exact_mod_cast w8)
        refine ⟨by simp only [exSym, stepSym, a8, QO],
          by simp only [exSym, stepSym, a8, List.length_append, List.length_singleton, b6.path_len],
          by simpa only [exSym, a8] using e8,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [exSym, a8, d4, show (1 = 0) = False by decide, and_false, ↓reduceIte] using b6.u0_nonneg
        · simpa only [exSym, stepSym, a8, d4, show (1 == 0) = false by decide, Bool.false_eq_true, show (1 = 0) = False by decide, and_false, ↓reduceIte] using b6.u0_le
        · simpa only [exSym, a8, d4, and_self, ↓reduceIte] using a28
        · simpa only [exSym, stepSym, a8, d4, show (1 == 0) = false by decide, Bool.false_eq_true, and_self, ↓reduceIte] using a29
        · intro h; simp [exSym, stepSym, a8, d4] at h
        · intro h; simp [exSym, stepSym, a8, d4] at h
        · intro _; simp only [exSym, stepSym, a8, d4, show (1 == 0) = false by decide, Bool.false_eq_true,
            show (1 = 0) = False by decide, ↓reduceIte, and_false, and_self]
          exact ⟨q₀, q, v4, i4, qv, dk, c81, w8, c66, rfl⟩
        · simp only [exSym, stepSym, a8, d4, show (1 == 0) = false by decide, Bool.false_eq_true,
            show (1 = 0) = False by decide, ↓reduceIte, and_false, and_self, da]
          rw [b6.y_eq, Poly2.evalR_eq_of_noU1 cm u0 u1 (1 / (q : ℝ)),
              Poly2.evalR_eq_of_noU1 cl u0 u1 (1 / (q : ℝ))]
        · rw [cz, a08, m7]
          simp only [exSym, stepSym, a8, d4, show (1 == 0) = false by decide, Bool.false_eq_true,
            show (1 = 0) = False by decide, ↓reduceIte, and_false, and_self]
          rw [Poly2.evalR_mulVar1 ct, Poly2.evalR_mulVar1 cs,
              Poly2.evalR_eq_of_noU1 ct u0 (1 / (q : ℝ)) u1,
              Poly2.evalR_eq_of_noU1 cs u0 (1 / (q : ℝ)) u1]
          ring
        · intro sa sb p3
          have e6 := chkNdSp (chkTrNd e8)
          have fq : (stepSym s0 (exSym a b K0 N₁ s0 start r).1 (orbA a b K0 N₁ (start + r + 1)) .pq).p2Data = some (sa, sb) := by
            simpa only [exSym, a8] using p3
          have g3 := e6.p2 sa sb fq
          have g52 : (stepSym s0 (exSym a b K0 N₁ s0 start r).1 (orbA a b K0 N₁ (start + r + 1)) .pq).nv = 2 := by
            simp [stepSym, d4]
          have := g3.nv_le1; omega
lemma execSym_path_eq_map (a b K0 N₁ : ℕ) (s0 : TNode) (start : ℕ) :
    ∀ r : ℕ, (∀ i < r, orbK a b K0 N₁ (start + i) ≠ .Ib) →
      (exSym a b K0 N₁ s0 start r).1.path =
        (List.range r).map (λ i ↦ orbK a b K0 N₁ (start + i)) := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro n6
    have p5 := ih (λ i hi ↦ n6 i (by omega))
    have hr := n6 r (by omega)
    dsimp only [exSym]
    rw [List.range_succ, List.map_append, List.map_singleton, ← p5]
    cases hk : orbK a b K0 N₁ (start + r) with
    | Ib => exact absurd hk hr
    | pr | p2 | p3_odd | p3_ev | pq => rfl
lemma tagInv_step {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ} (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {start d : ℕ} {s0 : TNode}
    (s3 : valT s0 = true)
    (o2 : orbA a b K0 N₁ start = s0.toAuto)
    (u9 : TagInv ε (term a b (N₁ + start)) (term a b (N₁ + start + 1)) s0.tag)
    (hd8 : d ≤ 8) (n6 : ∀ i < d, orbK a b K0 N₁ (start + i) ≠ .Ib) :
    let res := exSym a b K0 N₁ s0 start d
    let st := res.1
    let Y₀ := term a b (N₁ + start)
    let z₀ := term a b (N₁ + start + 1)
    let Y₁ := term a b (N₁ + start + d + 1)
    let z₁ := term a b (N₁ + start + d + 2)
    let sp := orbA a b K0 N₁ (start + d + 1)
    let effTag : TTag :=
      if sp.sb == .U2 then
        if (z₁ : ℝ) ≤ ε * (Y₁ : ℝ) then
          if (z₀ : ℝ) ≤ ε * (Y₀ : ℝ) then nextTag st
          else if st.path.getLast? == some .pr then .PR_END
          else .NORM
        else .NORM
      else .NORM
    TagInv ε Y₁ z₁ effTag := by
  have a9 := exSnd orb a4 a0 a5 hε a6 s3 o2 u9 hd8 n6
  have k9 := execSym_path_eq_map a b K0 N₁ s0 start d n6
  set res := exSym a b K0 N₁ s0 start d
  set st := res.1
  set u0 := res.2.1
  set u1 := res.2.2
  have ev       : st.path.getLast? = some .pr → (term a b (N₁ + start + d + 1)).Prime := by
    intro rl
    have f59 : 1 ≤ d := by
      by_contra h0; have : d = 0 := by omega
      subst this; simp [st, res, exSym, SymSt.init] at rl
    have um        : st.path.getLast? = some (orbK a b K0 N₁ (start + (d - 1))) := by
      rw [k9, show d = (d - 1) + 1 by omega, List.range_succ, List.map_append,
          List.map_singleton, List.getLast?_append_of_ne_nil _ (Zz _ _)]
      rfl
    rw [um] at rl
    have hk : orbK a b K0 N₁ (start + (d - 1)) = .pr := Option.some.inj rl
    have o0 : (sumAt a b (N₁ + (start + (d - 1)))).Prime := by
      unfold orbK at hk; dsimp only [classifyStep] at hk
      by_contra i7; unfold sumAt at i7; rw [if_neg i7] at hk
      split_ifs at hk <;> cases hk
    have xz : N₁ + start + d + 1 = N₁ + (start + (d - 1)) + 2 := by omega
    rw [xz, term_add_two, reduceSum_prime_eq o0]
    exact o0
  have x8              : (term a b (N₁ + start + d + 2) : ℝ) ≤ ε * (term a b (N₁ + start + d + 1) : ℝ) →
      5 < term a b (N₁ + start + d + 1) := by
    intro o8
    have d1 : term a b (N₁ + start + d + 2) ≤ term a b (N₁ + start + d + 1) := by
      have : (term a b (N₁ + start + d + 2) : ℝ) ≤ (term a b (N₁ + start + d + 1) : ℝ) := by
        nlinarith only [o8, a6, Qe (α := ℝ) (term a b (N₁ + start + d + 1))]
      exact_mod_cast this
    have hm := b0 (N₁ + start + d + 1) (by omega)
    rw [show N₁ + start + d + 1 + 1 = N₁ + start + d + 2 by omega, ZV d1] at hm
    exact hm
  dsimp only
  split_ifs with iw uc b57 o0
  ·
    have pm := x8 uc
    unfold nextTag
    split_ifs with el n4
    ·
      simp only [Bool.and_eq_true, Qm] at el
      have cw : st.path = [.pr, .p3_odd, .pq, .pr, .pr] := el.2
      refine ⟨ev (by rw [cw]; rfl), pm, λ _ ↦ ?_⟩
      have hd5 : d = 5 := by have := a9.path_len; rw [cw] at this; exact this.symm
      subst hd5
      rw [cw] at k9
      have o9 : orbK a b K0 N₁ start = .pr := by
        have := congrArg (λ l ↦ l[0]?) k9; simpa using this.symm
      have f7 : orbK a b K0 N₁ (start + 1) = .p3_odd := by
        have := congrArg (λ l ↦ l[1]?) k9; simpa using this.symm
      have z7 : orbK a b K0 N₁ (start + 2) = .pq := by
        have := congrArg (λ l ↦ l[2]?) k9; simpa using this.symm
      have uv : orbK a b K0 N₁ (start + 3) = .pr := by
        have := congrArg (λ l ↦ l[3]?) k9; simpa using this.symm
      have dn : orbK a b K0 N₁ (start + 4) = .pr := by
        have := congrArg (λ l ↦ l[4]?) k9; simpa using this.symm
      have zi : (sumAt a b (N₁ + start)).Prime := by
        unfold orbK at o9; dsimp only [classifyStep] at o9
        by_contra i7; unfold sumAt at i7; rw [if_neg i7] at o9; split_ifs at o9 <;> cases o9
      have q7 : term a b (N₁ + start + 2) = term a b (N₁ + start) + term a b (N₁ + start + 1) := by
        rw [term_add_two, reduceSum_prime_eq zi]; rfl
      have nz : ¬ (sumAt a b (N₁ + start + 1)).Prime ∧ lpf (sumAt a b (N₁ + start + 1)) = 3 ∧
          sumAt a b (N₁ + start + 1) % 6 = 3 := by
        unfold orbK at f7; dsimp only [classifyStep] at f7
        rw [show N₁ + (start + 1) = N₁ + start + 1 by omega] at f7
        split_ifs at f7 with c1 c2 c3 c4 c5
        all_goals try cases f7
        exact ⟨c1, c4, c5⟩
      have e95 : 4 ≤ sumAt a b (N₁ + start + 1) := sumAt_ge_four a b orb.ha orb.hb (by have := orb.hN₀; omega)
      obtain ⟨b_exp, nc, d32⟩ := pow_three_of_lpf_eq_three_odd (by omega) nz.1 nz.2.1 nz.2.2
      have e84 : 3 * (3 ^ (b_exp - 1) : ℕ) = term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := by
        have ts : sumAt a b (N₁ + start + 1) = term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := by
          unfold sumAt; rw [q7]; omega
        calc 3 * 3 ^ (b_exp - 1) = 3 ^ (b_exp - 1 + 1) := by rw [pow_succ]; ring
          _ = 3 ^ b_exp := by rw [Qo (by omega)]
          _ = sumAt a b (N₁ + start + 1) := d32.symm
          _ = term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := ts
      have xd : st.nv = 1 := by
        simp [st, res, exSym, stepSym, o9, f7, z7, uv, dn, SymSt.init]
      obtain ⟨cn, _, _, _, _, q₁, ko, am, _, fo⟩ := a9.nv1 xd
      have tn : st.ya = ⟨6, 48, 0, 0⟩ ∧ st.yb = ⟨12, 60, 0, 0⟩ := by
        simp [st, res, exSym, stepSym, o9, f7, z7, uv, dn, SymSt.init,
          Poly2.add, Poly2.div3, Poly2.mulVar, Poly2.zero, Poly2.one]
      have j8 := a9.y_eq
      rw [tn.1, tn.2, fo, cn] at j8
      unfold Poly2.evalR at j8; dsimp at j8
      have po : (term a b (N₁ + start) : ℝ) = 3 * (3 ^ (b_exp - 1) : ℝ) - 2 * (term a b (N₁ + start + 1) : ℝ) := by
        have : (3 : ℝ) * ((3 ^ (b_exp - 1) : ℕ) : ℝ) = (term a b (N₁ + start) : ℝ) + 2 * (term a b (N₁ + start + 1) : ℝ) := by
          exact_mod_cast e84
        push_cast at this; linarith only [this]
      refine ⟨b_exp - 1, q₁, term a b (N₁ + start + 1), ko, am, ?_, ?_⟩
      · rw [j8, po]; ring
      · have gj : (term a b (N₁ + start) : ℝ) ≤ 3 * (3 ^ (b_exp - 1) : ℝ) := by
          linarith only [po, Qe (α := ℝ) (term a b (N₁ + start + 1))]
        have h1 := Qb gj hε.le
        linarith only [b57, h1]
    · exact ⟨ev (Qm.1 n4), pm⟩
    · trivial
  · exact ⟨ev (Qm.1 o0), x8 uc⟩
  · trivial
  · trivial
  · trivial
lemma efCpSnd {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ} (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    {start d : ℕ} {s0 : TNode}
    (s3 : valT s0 = true)
    (o2 : orbA a b K0 N₁ start = s0.toAuto)
    (rd : (term a b (N₁ + start + 1) : ℝ) ≤ ε * (term a b (N₁ + start) : ℝ))
    (u9 : TagInv ε (term a b (N₁ + start)) (term a b (N₁ + start + 1)) s0.tag)
    (hd8 : d ≤ 8) (n6 : ∀ i < d, orbK a b K0 N₁ (start + i) ≠ .Ib) :
    let res := exSym a b K0 N₁ s0 start d
    let st := res.1
    let (eq0, eq1) := effCaps s0 st
    0 < eq0 ∧ 0 < eq1 ∧ res.2.1 ≤ 1 / (eq0 : ℝ) ∧ res.2.2 ≤ 1 / (eq1 : ℝ) := by
  have a9 := exSnd orb a4 a0 a5 hε a6 s3 o2 u9 hd8 n6
  have e6 := chkNdSp (chkTrNd a9.tree_ok)
  dsimp only [effCaps]
  split_ifs with el
  · simp only [Bool.and_eq_true, Qm] at el
    rcases el with ⟨a32, cw⟩
    have hd5 : d = 5 := by have := a9.path_len; rw [cw] at this; exact this.symm
    subst hd5
    have k9 := execSym_path_eq_map a b K0 N₁ s0 start 5 n6
    rw [cw] at k9
    have o9 : orbK a b K0 N₁ start = .pr := by have := congrArg (λ l ↦ l[0]?) k9; simpa using this.symm
    have f7 : orbK a b K0 N₁ (start + 1) = .pr := by have := congrArg (λ l ↦ l[1]?) k9; simpa using this.symm
    have z7 : orbK a b K0 N₁ (start + 2) = .pq := by have := congrArg (λ l ↦ l[2]?) k9; simpa using this.symm
    have uv : orbK a b K0 N₁ (start + 3) = .pr := by have := congrArg (λ l ↦ l[3]?) k9; simpa using this.symm
    have dn : orbK a b K0 N₁ (start + 4) = .p3_odd := by have := congrArg (λ l ↦ l[4]?) k9; simpa using this.symm
    have xd : (exSym a b K0 N₁ s0 start 5).1.nv = 1 := by
      simp [exSym, stepSym, o9, f7, z7, uv, dn, SymSt.init]
    obtain ⟨cn, _, _, _, _, q2, hw, qu, _, fo⟩ := a9.nv1 xd
    have cj : ¬ (sumAt a b (N₁ + start + 4)).Prime ∧ lpf (sumAt a b (N₁ + start + 4)) = 3 ∧
        sumAt a b (N₁ + start + 4) % 6 = 3 := by
      unfold orbK at dn; dsimp only [classifyStep] at dn
      rw [show N₁ + (start + 4) = N₁ + start + 4 by omega] at dn
      split_ifs at dn with c1 c2 c3 c4 c5
      all_goals try cases dn
      exact ⟨c1, c4, c5⟩
    have e94 : 4 ≤ sumAt a b (N₁ + start + 4) := sumAt_ge_four a b orb.ha orb.hb (by have := orb.hN₀; omega)
    obtain ⟨c_exp, jc, d28⟩ := pow_three_of_lpf_eq_three_odd (by omega) cj.1 cj.2.1 cj.2.2
    have gw      : term a b (N₁ + start + 6) = 3 ^ (c_exp - 1) := by
      have h1 : term a b (N₁ + start + 6) * 3 = 3 ^ (c_exp - 1) * 3 := by
        calc term a b (N₁ + start + 6) * 3
            = reduceSum (sumAt a b (N₁ + start + 4)) * lpf (sumAt a b (N₁ + start + 4)) := by
                rw [cj.2.1]; rfl
          _ = sumAt a b (N₁ + start + 4) := redMulLpf (by omega) cj.1
          _ = 3 ^ c_exp := d28
          _ = 3 ^ (c_exp - 1) * 3 := by rw [← pow_succ, Qo (by omega)]
      omega
    have zn : (exSym a b K0 N₁ s0 start 5).1.ya = ⟨6, 24, 0, 0⟩ ∧
        (exSym a b K0 N₁ s0 start 5).1.yb = ⟨12, 36, 0, 0⟩ := by
      simp [exSym, stepSym, o9, f7, z7, uv, dn, SymSt.init,
        Poly2.add, Poly2.div3, Poly2.mulVar, Poly2.zero, Poly2.one]
    have u8 := a9.y_eq
    rw [zn.1, zn.2, fo, cn] at u8
    unfold Poly2.evalR at u8; dsimp at u8
    rw [a32] at u9
    obtain ⟨a_exp, q₁, z_p, ko, am, cb, b02⟩ := u9.2.2 rd
    have qa : 17 ≤ q2 := rule_P3O hε a6 ko am hw qu ⟨a_exp, rfl⟩ ⟨c_exp - 1, gw⟩
      (by push_cast; exact cb) (by push_cast; exact b02) rd (by rw [u8]; ring)
    refine ⟨by decide, by decide, ?_, by rw [cn]; norm_num⟩
    rw [fo]
    exact Zc (by norm_num) (by exact_mod_cast qa)
  · exact ⟨e6.q0_pos, e6.q1_pos, a9.u0_le, a9.u1_le⟩
noncomputable def epNd {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    (ε : ℝ) : ℕ → TNode
  | 0 =>
    let au := orbA a b K0 N₁ (epIdx orb a4 a0 a5 0)
    ⟨au.i, au.j, au.sb, .NORM⟩
  | j + 1 =>
    let s0 := epNd orb a4 a0 a5 ε j
    let start := epIdx orb a4 a0 a5 j
    let d := nxtIb orb a4 a0 a5 start
    let st := (exSym a b K0 N₁ s0 start d).1
    let sp := orbA a b K0 N₁ (start + d + 1)
    let Y₀ := term a b (N₁ + start)
    let z₀ := term a b (N₁ + start + 1)
    let Y₁ := term a b (N₁ + start + d + 1)
    let z₁ := term a b (N₁ + start + d + 2)
    let effTag : TTag :=
      if sp.sb == .U2 then
        if (z₁ : ℝ) ≤ ε * (Y₁ : ℝ) then
          if (z₀ : ℝ) ≤ ε * (Y₀ : ℝ) then nextTag st
          else if st.path.getLast? == some .pr then .PR_END
          else .NORM
        else .NORM
      else .NORM
    ⟨sp.i, sp.j, sp.sb, effTag⟩
lemma epNdSp {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) :
    ∀ j : ℕ,
      let s := epNd orb a4 a0 a5 ε j
      let start := epIdx orb a4 a0 a5 j
      valT s = true ∧
      orbA a b K0 N₁ start = s.toAuto ∧
      TagInv ε (term a b (N₁ + start)) (term a b (N₁ + start + 1)) s.tag := by
  have t1 := orbit_track orb a4 a0 a5
  intro j
  induction j with
  | zero =>
    have b9 := epSp orb a4 a0 a5 0
    have hv := (t1 (epIdx orb a4 a0 a5 0)).2.1
    refine ⟨?_, ?_, trivial⟩
    · unfold valT epNd; dsimp only
      simp only [Bool.and_eq_true, Bool.or_eq_true, Qm]
      exact ⟨hv, by rcases b9.2.2.1 with h | h <;> [exact Or.inr h; exact Or.inl ⟨h, trivial⟩]⟩
    · unfold epNd TNode.toAuto; cases orbA a b K0 N₁ (epIdx orb a4 a0 a5 0); rfl
  | succ j ih =>
    obtain ⟨th, e56, c70⟩ := ih
    have b9 := epSp orb a4 a0 a5 j
    have i2 := epSp orb a4 a0 a5 (j + 1)
    have eq : epIdx orb a4 a0 a5 (j + 1) =
        epIdx orb a4 a0 a5 j + nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j) + 1 :=
      b9.2.2.2.1
    have hv1 := (t1 (epIdx orb a4 a0 a5 (j + 1))).2.1
    refine ⟨?_, ?_, ?_⟩
    · unfold valT epNd; dsimp only
      rw [← eq]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Qm]
      refine ⟨hv1, ?_⟩
      rcases i2.2.2.1 with h | h
      · exact Or.inr h
      · left; refine ⟨h, ?_⟩
        simp only [orbA, h, reduceCtorEq, ↓reduceIte]
    · unfold epNd TNode.toAuto; dsimp only; rw [← eq]
    · rw [eq]
      have ht := tagInv_step orb a4 a0 a5 hε a6 b0 th e56 c70
        b9.2.2.2.2.1 b9.2.2.2.2.2.2
      simpa [epNd, QO] using ht
noncomputable def lyapFun (ε : ℝ) (s : TNode) (Y z : ℕ) : ℝ :=
  if (z : ℝ) ≤ ε * (Y : ℝ) then (lyapV s : ℝ) * (Y : ℝ)
  else 1750 * max (Y : ℝ) (z : ℝ)
lemma tenMaxLy {ε : ℝ} (hε1 : ε ≤ 1) (s : TNode) (Y z : ℕ) :
    10 * max (Y : ℝ) (z : ℝ) ≤ lyapFun ε s Y z := by
  unfold lyapFun
  split_ifs with hn
  · have hV : (10 : ℝ) ≤ (lyapV s : ℝ) := by exact_mod_cast (lyapV_bounds s).1
    have d88 : (z : ℝ) ≤ (Y : ℝ) := Qc hn (by nlinarith [Qe (α := ℝ) Y])
    rw [ZV d88]
    nlinarith [Qe (α := ℝ) Y]
  · nlinarith [Ql (Y : ℝ) (z : ℝ), Qe (α := ℝ) Y]
def isRegP2 {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    (ε : ℝ) (j : ℕ) : Prop :=
  let start := epIdx orb a4 a0 a5 j
  let d := nxtIb orb a4 a0 a5 start
  let s0 := epNd orb a4 a0 a5 ε j
  let res := exSym a b K0 N₁ s0 start d
  let Y₀ := term a b (N₁ + start)
  let z₀ := term a b (N₁ + start + 1)
  let Y₁ := term a b (N₁ + start + d + 1)
  let z₁ := term a b (N₁ + start + d + 2)
  (z₀ : ℝ) ≤ ε * (Y₀ : ℝ) ∧
  (z₁ : ℝ) ≤ ε * (Y₁ : ℝ) ∧
  ∃ sa sb, res.1.p2Data = some (sa, sb) ∧
    (Y₀ : ℝ) ≤ 1000000 * (sa.evalR res.2.1 res.2.2 * (Y₀ : ℝ) + sb.evalR res.2.1 res.2.2 * (z₀ : ℝ))
lemma epGlobBd {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) (j : ℕ) :
    let start := epIdx orb a4 a0 a5 j
    let d := nxtIb orb a4 a0 a5 start
    let Y₀ := term a b (N₁ + start)
    let z₀ := term a b (N₁ + start + 1)
    let Y₁ := term a b (N₁ + start + d + 1)
    let z₁ := term a b (N₁ + start + d + 2)
    (Y₁ : ℝ) ≤ (71 / 6 : ℝ) * max (Y₀ : ℝ) (z₀ : ℝ) ∧
    (z₁ : ℝ) ≤ (52 / 3 : ℝ) * max (Y₀ : ℝ) (z₀ : ℝ) / (K0 : ℝ) ∧
    ∀ r ≤ d, (term a b (N₁ + start + r) : ℝ) ≤ (71 / 6 : ℝ) * max (Y₀ : ℝ) (z₀ : ℝ) := by
  have b1 := epNdSp orb a4 a0 a5 hε a6 b0 j
  have b9 := epSp orb a4 a0 a5 j
  set start := epIdx orb a4 a0 a5 j
  set d := nxtIb orb a4 a0 a5 start
  set s0 := epNd orb a4 a0 a5 ε j
  set M0 : ℝ := max (term a b (N₁ + start) : ℝ) (term a b (N₁ + start + 1) : ℝ)
  have aa : 0 ≤ M0 := Qc (Qe _) (Ql _ _)
  have gj : (term a b (N₁ + start) : ℝ) ≤ M0 := Ql _ _
  have fh : (term a b (N₁ + start + 1) : ℝ) ≤ M0 := Qk _ _
  have a9 := exSnd orb a4 a0 a5 hε a6 b1.1 b1.2.1
    b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
  have e6 := chkNdSp (chkTrNd a9.tree_ok)
  set st := (exSym a b K0 N₁ s0 start d).1
  set u0 := (exSym a b K0 N₁ s0 start d).2.1
  set u1 := (exSym a b K0 N₁ s0 start d).2.2
  have n1 : (0 : ℝ) < 18 * (st.q0 : ℝ) * (st.q1 : ℝ) := by have := e6.q0_pos; have := e6.q1_pos; positivity
  have b07 := st.ya.evalR_le_cap e6.q0_pos e6.q1_pos a9.u0_nonneg a9.u0_le a9.u1_nonneg a9.u1_le
  have b06 := st.yb.evalR_le_cap e6.q0_pos e6.q1_pos a9.u0_nonneg a9.u0_le a9.u1_nonneg a9.u1_le
  have c18    : (term a b (N₁ + start + d + 1) : ℝ) ≤ (71 / 6 : ℝ) * M0 := by
    rw [a9.y_eq]
    have ib := st.ya.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
    have ia := st.yb.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
    have gz      : st.ya.evalR u0 u1 + st.yb.evalR u0 u1 ≤ 71 / 6 := by
      have e3   : ((st.ya.evalCapNum st.q0 st.q1 + st.yb.evalCapNum st.q0 st.q1 : ℕ) : ℝ) * 6 ≤
          71 * (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) := by
        have : ((st.ya.evalCapNum st.q0 st.q1 + st.yb.evalCapNum st.q0 st.q1) * 6 : ℕ) ≤ 71 * 18 * st.q0 * st.q1 := e6.y_cap
        have hr : (((st.ya.evalCapNum st.q0 st.q1 + st.yb.evalCapNum st.q0 st.q1) * 6 : ℕ) : ℝ) ≤
            ((71 * 18 * st.q0 * st.q1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hr ⊢; linarith only [hr]
      push_cast at e3
      have w0 : ((st.ya.evalCapNum st.q0 st.q1 : ℝ) + (st.yb.evalCapNum st.q0 st.q1 : ℝ)) /
          (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) ≤ 71 / 6 := by
        rw [div_le_iff₀ n1]; linarith only [e3]
      linarith only [b07, b06, w0, add_div (st.ya.evalCapNum st.q0 st.q1 : ℝ) (st.yb.evalCapNum st.q0 st.q1 : ℝ) (18 * (st.q0 : ℝ) * (st.q1 : ℝ))]
    nlinarith only [gj, fh, ib, ia, gz, aa]
  have b04    : (term a b (N₁ + start + d + 2) : ℝ) ≤ (52 / 3 : ℝ) * M0 / (K0 : ℝ) := by
    have x4 : orbK a b K0 N₁ (start + d) = .Ib := b9.2.2.2.2.2.1
    have g8 : ¬ (sumAt a b (N₁ + start + d)).Prime ∧ K0 < lpf (sumAt a b (N₁ + start + d)) := by
      unfold orbK at x4; dsimp only [classifyStep] at x4
      rw [show N₁ + (start + d) = N₁ + start + d by omega] at x4
      split_ifs at x4 with c1 c2 c3 c4 c5
      all_goals try cases x4
      exact ⟨c1, c2⟩
    have b36 : 4 ≤ sumAt a b (N₁ + start + d) := sumAt_ge_four a b orb.ha orb.hb (by have := orb.hN₀; omega)
    have b3 : term a b (N₁ + start + d + 2) * lpf (sumAt a b (N₁ + start + d)) = sumAt a b (N₁ + start + d) := by
      rw [term_add_two]; exact redMulLpf (by omega) g8.1
    have f06 : (term a b (N₁ + start + d + 2) : ℝ) * (K0 : ℝ) ≤ (sumAt a b (N₁ + start + d) : ℝ) := by
      have : term a b (N₁ + start + d + 2) * K0 ≤ sumAt a b (N₁ + start + d) := by
        rw [← b3]; exact QE _ (QW g8.2)
      exact_mod_cast this
    have e93     : (sumAt a b (N₁ + start + d) : ℝ) ≤ (52 / 3 : ℝ) * M0 := by
      have kk : (sumAt a b (N₁ + start + d) : ℝ) =
          (st.xa.evalR u0 u1 + st.ya.evalR u0 u1) * (term a b (N₁ + start) : ℝ) +
          (st.xb.evalR u0 u1 + st.yb.evalR u0 u1) * (term a b (N₁ + start + 1) : ℝ) := by
        unfold sumAt; push_cast
        rw [a9.x_eq, a9.y_eq]; ring
      rw [kk]
      have qi := ((st.xa.add st.xb).add (st.ya.add st.yb)).evalR_le_cap e6.q0_pos e6.q1_pos
        a9.u0_nonneg a9.u0_le a9.u1_nonneg a9.u1_le
      rw [Poly2.evalR_add, Poly2.evalR_add, Poly2.evalR_add] at qi
      have e3   : (((st.xa.add st.xb).add (st.ya.add st.yb)).evalCapNum st.q0 st.q1 : ℝ) * 3 ≤
          52 * (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) := by
        have hr : ((((st.xa.add st.xb).add (st.ya.add st.yb)).evalCapNum st.q0 st.q1 * 3 : ℕ) : ℝ) ≤
            ((52 * 18 * st.q0 * st.q1 : ℕ) : ℝ) := by exact_mod_cast e6.s_cap
        push_cast at hr; linarith
      have w0 : (((st.xa.add st.xb).add (st.ya.add st.yb)).evalCapNum st.q0 st.q1 : ℝ) /
          (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) ≤ 52 / 3 := by
        rw [div_le_iff₀ n1]; linarith
      have ib := st.xa.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
      have ia := st.xb.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
      have b60 := st.ya.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
      have g53 := st.yb.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
      nlinarith
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < K0 by omega))]
    linarith
  refine ⟨c18, b04, λ r hr ↦ ?_⟩
  have k7 := exSnd orb a4 a0 a5 hε a6 b1.1 b1.2.1
    b1.2.2 (Qc hr b9.2.2.2.2.1) (λ i hi ↦ b9.2.2.2.2.2.2 i (Zp hi hr))
  have eo := chkNdSp (chkTrNd k7.tree_ok)
  set str := (exSym a b K0 N₁ s0 start r).1
  set u0r := (exSym a b K0 N₁ s0 start r).2.1
  set u1r := (exSym a b K0 N₁ s0 start r).2.2
  have d21 : (0 : ℝ) < 18 * (str.q0 : ℝ) * (str.q1 : ℝ) := by have := eo.q0_pos; have := eo.q1_pos; positivity
  have d92 := str.xa.evalR_le_cap eo.q0_pos eo.q1_pos k7.u0_nonneg k7.u0_le k7.u1_nonneg k7.u1_le
  have d91 := str.xb.evalR_le_cap eo.q0_pos eo.q1_pos k7.u0_nonneg k7.u0_le k7.u1_nonneg k7.u1_le
  rw [k7.x_eq]
  have ib := str.xa.evalR_nonneg k7.u0_nonneg k7.u1_nonneg
  have ia := str.xb.evalR_nonneg k7.u0_nonneg k7.u1_nonneg
  have e3   : ((str.xa.evalCapNum str.q0 str.q1 + str.xb.evalCapNum str.q0 str.q1 : ℕ) : ℝ) * 6 ≤
      71 * (18 * (str.q0 : ℝ) * (str.q1 : ℝ)) := by
    have dj : (((str.xa.evalCapNum str.q0 str.q1 + str.xb.evalCapNum str.q0 str.q1) * 6 : ℕ) : ℝ) ≤
        ((71 * 18 * str.q0 * str.q1 : ℕ) : ℝ) := by exact_mod_cast eo.x_cap
    push_cast at dj ⊢; linarith only [dj]
  push_cast at e3
  have w0 : ((str.xa.evalCapNum str.q0 str.q1 : ℝ) + (str.xb.evalCapNum str.q0 str.q1 : ℝ)) /
      (18 * (str.q0 : ℝ) * (str.q1 : ℝ)) ≤ 71 / 6 := by
    rw [div_le_iff₀ d21]; linarith only [e3]
  have gz : str.xa.evalR u0r u1r + str.xb.evalR u0r u1r ≤ 71 / 6 := by
    linarith only [d92, d91, w0, add_div (str.xa.evalCapNum str.q0 str.q1 : ℝ) (str.xb.evalCapNum str.q0 str.q1 : ℝ) (18 * (str.q0 : ℝ) * (str.q1 : ℝ))]
  nlinarith only [gj, fh, ib, ia, gz, aa]
theorem lyapCtr {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (c6 : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) (j : ℕ)
    (c89 : ¬ isRegP2 orb a4 a0 a5 ε j) :
    let t := epIdx orb a4 a0 a5
    let s0 := epNd orb a4 a0 a5 ε j
    let s1 := epNd orb a4 a0 a5 ε (j + 1)
    lyapFun ε s1 (term a b (N₁ + t (j + 1))) (term a b (N₁ + t (j + 1) + 1)) ≤
      (99 / 100 : ℝ) * lyapFun ε s0 (term a b (N₁ + t j)) (term a b (N₁ + t j + 1)) := by
  have t1 := orbit_track orb a4 a0 a5
  have b1 := epNdSp orb a4 a0 a5 hε a6 b0 j
  have b9 := epSp orb a4 a0 a5 j
  have gb := epGlobBd orb a4 a0 a5 hε a6 b0 j
  set start := epIdx orb a4 a0 a5 j
  set d := nxtIb orb a4 a0 a5 start
  set s0 := epNd orb a4 a0 a5 ε j
  set s1 := epNd orb a4 a0 a5 ε (j + 1)
  have w6 : epIdx orb a4 a0 a5 (j + 1) = start + d + 1 := b9.2.2.2.1
  set Y₀ := term a b (N₁ + start)
  set z₀ := term a b (N₁ + start + 1)
  set Y₁ := term a b (N₁ + start + d + 1)
  set z₁ := term a b (N₁ + start + d + 2)
  have i1 : (0 : ℝ) ≤ (Y₀ : ℝ) := Qe _
  have jy : (0 : ℝ) ≤ (z₀ : ℝ) := Qe _
  have vs : (0 : ℝ) ≤ (Y₁ : ℝ) := Qe _
  have f12 : (0 : ℝ) ≤ (z₁ : ℝ) := Qe _
  set M0 : ℝ := max (Y₀ : ℝ) (z₀ : ℝ)
  have aa : 0 ≤ M0 := Qc i1 (Ql _ _)
  have q9 : (z₁ : ℝ) ≤ (52 / 3 : ℝ) * ε / 10 ^ 8 * M0 := by
    have e69 : (0 : ℝ) < (K0 : ℝ) := by exact_mod_cast (show 0 < K0 by omega)
    have h1 : (52 / 3 : ℝ) * M0 / (K0 : ℝ) ≤ (52 / 3 : ℝ) * M0 / ((10 ^ 8 : ℝ) / ε) :=
      Xc (by positivity) (by positivity) c6
    have h2 : (52 / 3 : ℝ) * M0 / ((10 ^ 8 : ℝ) / ε) = (52 / 3 : ℝ) * ε / 10 ^ 8 * M0 := by
      field_simp
    exact Qc gb.2.1 (h2 ▸ h1)
  have nl : (10 : ℝ) ≤ (lyapV s0 : ℝ) := by exact_mod_cast (lyapV_bounds s0).1
  have nk : (lyapV s1 : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds s1).2
  change lyapFun ε s1 (term a b (N₁ + epIdx orb a4 a0 a5 (j + 1)))
      (term a b (N₁ + epIdx orb a4 a0 a5 (j + 1) + 1)) ≤ (99 / 100 : ℝ) * lyapFun ε s0 Y₀ z₀
  rw [w6, show N₁ + (start + d + 1) = N₁ + start + d + 1 by omega,
      show N₁ + start + d + 1 + 1 = N₁ + start + d + 2 by omega]
  change lyapFun ε s1 Y₁ z₁ ≤ (99 / 100 : ℝ) * lyapFun ε s0 Y₀ z₀
  by_cases ba : (z₀ : ℝ) ≤ ε * (Y₀ : ℝ)
  ·
    have wc : M0 = (Y₀ : ℝ) := ZV (by nlinarith only [ba, a6, i1])
    by_cases o8 : (z₁ : ℝ) ≤ ε * (Y₁ : ℝ)
    ·
      unfold lyapFun; rw [if_pos o8, if_pos ba]
      have a9 := exSnd orb a4 a0 a5 hε a6 b1.1 b1.2.1
        b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
      set st := (exSym a b K0 N₁ s0 start d).1
      set u0 := (exSym a b K0 N₁ s0 start d).2.1
      set u1 := (exSym a b K0 N₁ s0 start d).2.2
      have e6 := chkNdSp (chkTrNd a9.tree_ok)
      cases g2 : st.p2Data with
      | none =>
        by_cases hd0 : d = 0
        · have j8 : (Y₁ : ℝ) = (z₀ : ℝ) := by dsimp [Y₁, z₀]; rw [hd0]
          rw [j8]
          have h1 : (z₀ : ℝ) ≤ (1 / 1000 : ℝ) * (Y₀ : ℝ) :=
            Qc ba (Qa a6 i1)
          have h2 : (lyapV s1 : ℝ) * (z₀ : ℝ) ≤ 70 * ((1 / 1000 : ℝ) * (Y₀ : ℝ)) :=
            Qh nk h1 jy (by norm_num)
          have h3 : (10 : ℝ) * (Y₀ : ℝ) ≤ (lyapV s0 : ℝ) * (Y₀ : ℝ) :=
            Qa nl i1
          linarith only [h2, h3, i1]
        · have wy       : st.path.isEmpty = false := by
            cases hpe : st.path
            · have := a9.path_len; rw [hpe] at this; simp at this; omega
            · rfl
          have i6 := efCpSnd orb a4 a0 a5 hε a6 b1.1 b1.2.1
            ba b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
          set eq0 := (effCaps s0 st).1
          set eq1 := (effCaps s0 st).2
          have j6 : st.ya.evalR u0 u1 ≤ (st.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
            st.ya.evalR_le_cap i6.1 i6.2.1 a9.u0_nonneg i6.2.2.1 a9.u1_nonneg i6.2.2.2
          have w4 : st.yb.evalR u0 u1 ≤ (st.yb.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
            st.yb.evalR_le_cap i6.1 i6.2.1 a9.u0_nonneg i6.2.2.1 a9.u1_nonneg i6.2.2.2
          have u3 : orbA a b K0 N₁ (start + d + 1) ∈ ibEdges st.cur := by
            rw [a9.cur_eq]; exact (t1 (start + d)).2.2.1 b9.2.2.2.2.2.1
          have b37 : s1 = nxtT st (orbA a b K0 N₁ (start + d + 1)) := by
            dsimp [s1, epNd, nxtT]
            rw [Qz o8, Qz ba]
          have xf := e6.nonP2 g2 wy
          have iy := (xf.edge (orbA a b K0 N₁ (start + d + 1)) u3).1
          rw [← b37] at iy
          have a63     : ((1000 * (st.ya.evalCapNum eq0 eq1 : ℝ) + (st.yb.evalCapNum eq0 eq1 : ℝ)) * (lyapV s1 : ℝ)) * 100 ≤
              99 * (lyapV s0 : ℝ) * 1000 * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by
            have : (((1000 * st.ya.evalCapNum eq0 eq1 + st.yb.evalCapNum eq0 eq1) * lyapV s1 * 100 : ℕ) : ℝ) ≤
                ((99 * lyapV s0 * 1000 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast iy
            push_cast at this; linarith only [this]
          have n1 : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) := by
            have := i6.1; have := i6.2.1; positivity
          have se    : (st.ya.evalR u0 u1 + (1 / 1000 : ℝ) * st.yb.evalR u0 u1) * (lyapV s1 : ℝ) ≤
              (99 / 100 : ℝ) * (lyapV s0 : ℝ) := by
            have h1 : st.ya.evalR u0 u1 + (1 / 1000 : ℝ) * st.yb.evalR u0 u1 ≤
                (1000 * (st.ya.evalCapNum eq0 eq1 : ℝ) + (st.yb.evalCapNum eq0 eq1 : ℝ)) /
                  (1000 * (18 * (eq0 : ℝ) * (eq1 : ℝ))) := by
              have e57 : (st.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) +
                  (1 / 1000 : ℝ) * ((st.yb.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ))) =
                  (1000 * (st.ya.evalCapNum eq0 eq1 : ℝ) + (st.yb.evalCapNum eq0 eq1 : ℝ)) /
                  (1000 * (18 * (eq0 : ℝ) * (eq1 : ℝ))) := by field_simp
              linarith only [j6, w4, e57]
            have h2 : (1000 * (st.ya.evalCapNum eq0 eq1 : ℝ) + (st.yb.evalCapNum eq0 eq1 : ℝ)) /
                (1000 * (18 * (eq0 : ℝ) * (eq1 : ℝ))) * (lyapV s1 : ℝ) ≤ (99 / 100 : ℝ) * (lyapV s0 : ℝ) := by
              rw [XA, div_le_iff₀ (by positivity)]
              linarith only [a63]
            exact Qc (Qa h1 (Qe _)) h2
          have q4 : (Y₁ : ℝ) ≤ (st.ya.evalR u0 u1 + (1 / 1000 : ℝ) * st.yb.evalR u0 u1) * (Y₀ : ℝ) := by
            rw [show (Y₁ : ℝ) = st.ya.evalR u0 u1 * (Y₀ : ℝ) + st.yb.evalR u0 u1 * (z₀ : ℝ) from a9.y_eq]
            have y9 : 0 ≤ st.yb.evalR u0 u1 := st.yb.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
            have dy : (z₀ : ℝ) ≤ (1 / 1000 : ℝ) * (Y₀ : ℝ) :=
              Qc ba (Qa a6 i1)
            have c62 := Qb dy y9
            linarith only [c62]
          calc (lyapV s1 : ℝ) * (Y₁ : ℝ)
              ≤ (lyapV s1 : ℝ) * ((st.ya.evalR u0 u1 + (1 / 1000 : ℝ) * st.yb.evalR u0 u1) * (Y₀ : ℝ)) :=
                Qb q4 (Qe _)
            _ = ((st.ya.evalR u0 u1 + (1 / 1000 : ℝ) * st.yb.evalR u0 u1) * (lyapV s1 : ℝ)) * (Y₀ : ℝ) := by ring
            _ ≤ ((99 / 100 : ℝ) * (lyapV s0 : ℝ)) * (Y₀ : ℝ) := Qa se i1
            _ = (99 / 100 : ℝ) * ((lyapV s0 : ℝ) * (Y₀ : ℝ)) := by ring
      | some p =>
        rcases p with ⟨sa, sb⟩
        have kj : 1000000 * (sa.evalR u0 u1 * (Y₀ : ℝ) + sb.evalR u0 u1 * (z₀ : ℝ)) < (Y₀ : ℝ) := by
          by_contra br; push Not at br
          exact c89 ⟨ba, o8, sa, sb, g2, br⟩
        have g3 := e6.p2 sa sb g2
        have vr        : (Y₁ : ℝ) ≤ 2 * (sa.evalR u0 u1 * (Y₀ : ℝ) + sb.evalR u0 u1 * (z₀ : ℝ)) + 12 * (z₀ : ℝ) := by
          have wl       : st.yb.evalR u0 u1 ≤ 71 / 6 := by
            have w4 : st.yb.evalR u0 u1 ≤ (st.yb.evalCapNum st.q0 st.q1 : ℝ) / (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) :=
              st.yb.evalR_le_cap e6.q0_pos e6.q1_pos a9.u0_nonneg a9.u0_le a9.u1_nonneg a9.u1_le
            have e3 : (st.yb.evalCapNum st.q0 st.q1 : ℝ) * 6 ≤ 71 * (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) := by
              have d02 : st.yb.evalCapNum st.q0 st.q1 * 6 ≤ 71 * 18 * st.q0 * st.q1 :=
                Nat.le_trans (Nat.mul_le_mul_right 6 (Nat.le_add_left _ _)) e6.y_cap
              have hr : ((st.yb.evalCapNum st.q0 st.q1 * 6 : ℕ) : ℝ) ≤ ((71 * 18 * st.q0 * st.q1 : ℕ) : ℝ) := by exact_mod_cast d02
              push_cast at hr; linarith only [hr]
            have f9 : (0 : ℝ) < 18 * (st.q0 : ℝ) * (st.q1 : ℝ) := by have := e6.q0_pos; have := e6.q1_pos; positivity
            have w0 : (st.yb.evalCapNum st.q0 st.q1 : ℝ) / (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) ≤ 71 / 6 := by
              rw [div_le_iff₀ f9]; linarith only [e3]
            linarith only [w4, w0]
          have qd         : st.ya.evalR u0 u1 ≤ 2 * sa.evalR u0 u1 := by
            have ta : st.ya.c2 = 0 ∧ st.ya.c12 = 0 := by
              have h := g3.ya_noU1; unfold Poly2.noU1 at h; simpa only [Bool.and_eq_true, beq_iff_eq] using h
            have tp : sa.c2 = 0 ∧ sa.c12 = 0 := by
              have h := g3.sa_noU1; unfold Poly2.noU1 at h; simpa only [Bool.and_eq_true, beq_iff_eq] using h
            have b21 : 0 ≤ u0 := a9.u0_nonneg
            have b22 : u0 ≤ 1 / (st.q0 : ℝ) := a9.u0_le
            unfold Poly2.evalR; rw [ta.1, ta.2, tp.1, tp.2]; simp only [Nat.cast_zero, zero_mul, add_zero]
            by_cases i3 : sa.c0 = 0
            · have jz : st.ya.c0 = 0 := by
                rcases g3.den_pos with h | h
                · exact absurd h (by omega)
                · exact h.2
              have d1 : st.ya.c1 ≤ 2 * sa.c1 := by have := g3.alpha_le2; simpa [i3] using this
              rw [i3, jz]; simp only [Nat.cast_zero, zero_add]
              have hcr : (st.ya.c1 : ℝ) ≤ 2 * (sa.c1 : ℝ) := by exact_mod_cast d1
              have hm := Qa hcr b21
              linarith only [hm]
            · have d1  : st.ya.c0 * st.q0 + st.ya.c1 ≤ 2 * (sa.c0 * st.q0 + sa.c1) := by
                have := g3.alpha_le2; simpa [i3] using this
              have a59 : (st.ya.c0 : ℝ) * (sa.c1 : ℝ) ≤ (st.ya.c1 : ℝ) * (sa.c0 : ℝ) := by exact_mod_cast g3.inc
              have d01 : (st.ya.c0 : ℝ) * (st.q0 : ℝ) + (st.ya.c1 : ℝ) ≤ 2 * ((sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ)) := by
                exact_mod_cast d1
              have e05 : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast (show 0 < sa.c0 by omega)
              have c82 : (0 : ℝ) < (st.q0 : ℝ) := by exact_mod_cast e6.q0_pos
              have h1 : ((st.ya.c0 : ℝ) + (st.ya.c1 : ℝ) * u0) * ((sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ)) ≤
                  ((st.ya.c0 : ℝ) * (st.q0 : ℝ) + (st.ya.c1 : ℝ)) * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0) := by
                have a40 : u0 * (st.q0 : ℝ) ≤ 1 := by
                  have := (le_div_iff₀ c82).1 b22; linarith only [this]
                have gg : ((st.ya.c0 : ℝ) * (st.q0 : ℝ) + (st.ya.c1 : ℝ)) * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0) -
                    ((st.ya.c0 : ℝ) + (st.ya.c1 : ℝ) * u0) * ((sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ)) =
                    (1 - u0 * (st.q0 : ℝ)) * ((st.ya.c1 : ℝ) * (sa.c0 : ℝ) - (st.ya.c0 : ℝ) * (sa.c1 : ℝ)) := by ring
                have o1 : 0 ≤ (1 - u0 * (st.q0 : ℝ)) * ((st.ya.c1 : ℝ) * (sa.c0 : ℝ) - (st.ya.c0 : ℝ) * (sa.c1 : ℝ)) :=
                  Qt (by linarith only [a40]) (by linarith only [a59])
                linarith only [gg, o1]
              have ww : 0 < (sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ) := by positivity
              have b35 : 0 ≤ (sa.c0 : ℝ) + (sa.c1 : ℝ) * u0 := by positivity
              have h2 : ((st.ya.c0 : ℝ) + (st.ya.c1 : ℝ) * u0) * ((sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ)) ≤
                  2 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0) * ((sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ)) := by
                have hm := Qa d01 b35
                linarith only [h1, hm]
              have h3 : (st.ya.c0 : ℝ) + (st.ya.c1 : ℝ) * u0 ≤ 2 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0) :=
                Z3 h2 ww
              linarith only [h3]
          have b34 : 0 ≤ sb.evalR u0 u1 := sb.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
          rw [show (Y₁ : ℝ) = st.ya.evalR u0 u1 * (Y₀ : ℝ) + st.yb.evalR u0 u1 * (z₀ : ℝ) from a9.y_eq]
          have h1 := Qa qd i1
          have h2 := Qa wl jy
          have h3 : 0 ≤ sb.evalR u0 u1 * (z₀ : ℝ) := Qt b34 jy
          linarith only [h1, h2, h3]
        have dy : (z₀ : ℝ) ≤ (1 / 1000 : ℝ) * (Y₀ : ℝ) :=
          Qc ba (Qa a6 i1)
        have o5 : (Y₁ : ℝ) ≤ (1 / 50 : ℝ) * (Y₀ : ℝ) := by
          linarith only [vr, kj, dy]
        have h1 : (lyapV s1 : ℝ) * (Y₁ : ℝ) ≤ 70 * ((1 / 50 : ℝ) * (Y₀ : ℝ)) :=
          Qh nk o5 vs (by norm_num)
        have h2 : (10 : ℝ) * (Y₀ : ℝ) ≤ (lyapV s0 : ℝ) * (Y₀ : ℝ) :=
          Qa nl i1
        linarith only [h1, h2, i1]
    · push Not at o8
      unfold lyapFun; rw [if_neg (not_le.2 o8), if_pos ba]
      have o5 : (Y₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y₀ : ℝ) := by
        rw [wc] at q9
        have : ε * (Y₁ : ℝ) ≤ ε * ((52 / 3 : ℝ) / 10 ^ 8 * (Y₀ : ℝ)) := by linarith only [o8, q9]
        exact Z9 this hε
      have u6 : (z₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y₀ : ℝ) := by
        rw [wc] at q9
        have h1 : (52 / 3 : ℝ) * ε / 10 ^ 8 * (Y₀ : ℝ) ≤ (52 / 3 : ℝ) * 1 / 10 ^ 8 * (Y₀ : ℝ) := by
          have : ε ≤ 1 := by linarith only [a6]
          have hm := Qa (Qb this (by norm_num : (0 : ℝ) ≤ 52 / 3 / 10 ^ 8)) i1
          linarith only [hm]
        linarith only [q9, h1]
      have ig : max (Y₁ : ℝ) (z₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y₀ : ℝ) := Zx o5 u6
      have h2 : (10 : ℝ) * (Y₀ : ℝ) ≤ (lyapV s0 : ℝ) * (Y₀ : ℝ) := Qa nl i1
      linarith only [ig, h2, i1]
  · push Not at ba
    by_cases o8 : (z₁ : ℝ) ≤ ε * (Y₁ : ℝ)
    · unfold lyapFun; rw [if_pos o8, if_neg (not_le.2 ba)]
      have q4 : (Y₁ : ℝ) ≤ (71 / 6 : ℝ) * M0 := gb.1
      have h1 : (lyapV s1 : ℝ) * (Y₁ : ℝ) ≤ 70 * ((71 / 6 : ℝ) * M0) :=
        Qh nk q4 vs (by norm_num)
      linarith only [h1, aa]
    · push Not at o8
      unfold lyapFun; rw [if_neg (not_le.2 o8), if_neg (not_le.2 ba)]
      have o5 : (Y₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * M0 := by
        have : ε * (Y₁ : ℝ) ≤ ε * ((52 / 3 : ℝ) / 10 ^ 8 * M0) := by linarith only [o8, q9]
        exact Z9 this hε
      have u6 : (z₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * M0 := by
        have : ε ≤ 1 := by linarith only [a6]
        have hm := Qa (Qb this (by norm_num : (0 : ℝ) ≤ 52 / 3 / 10 ^ 8)) aa
        linarith only [q9, hm]
      have ig : max (Y₁ : ℝ) (z₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * M0 := Zx o5 u6
      linarith only [ig, aa]
theorem exInfRP2 {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (c6 : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) :
    ∀ J : ℕ, ∃ j ≥ J, isRegP2 orb a4 a0 a5 ε j := by
  intro J
  by_contra jj
  push Not at jj
  set t := epIdx orb a4 a0 a5
  set L : ℕ → ℝ := λ k ↦
    lyapFun ε (epNd orb a4 a0 a5 ε k) (term a b (N₁ + t k)) (term a b (N₁ + t k + 1))
  have d48 : ∀ m : ℕ, L (J + m) ≤ L J := by
    intro m
    induction m with
    | zero => exact Qr _
    | succ m ih =>
      have hc := lyapCtr orb a4 a0 a5 hε a6 c6 b0 (J + m) (jj (J + m) (by omega))
      have jr : 0 ≤ L (J + m) := Qc (by positivity) (tenMaxLy (by linarith) _ _ _)
      have : L (J + (m + 1)) = L (J + m + 1) := rfl
      rw [this]; nlinarith
  have a33 : ∀ m : ℕ, t J + m ≤ t (J + m) := by
    intro m
    induction m with
    | zero => exact Qr _
    | succ m ih =>
      have b9 := epSp orb a4 a0 a5 (J + m)
      have : t (J + (m + 1)) = t (J + m) + nxtIb orb a4 a0 a5 (t (J + m)) + 1 := b9.2.2.2.1
      omega
  obtain ⟨N_big, _, aw⟩ := orb.unbounded (Nat.ceil (L J / 10) + 1)
  let m := N_big
  have br : N_big ≤ N₁ + t (J + m) := by have := a33 m; omega
  have n0 := aw (N₁ + t (J + m)) br
  have q8 := tenMaxLy (by linarith : ε ≤ 1) (epNd orb a4 a0 a5 ε (J + m))
    (term a b (N₁ + t (J + m))) (term a b (N₁ + t (J + m) + 1))
  have ul : (max (term a b (N₁ + t (J + m))) (term a b (N₁ + t (J + m) + 1)) : ℝ) =
      max (term a b (N₁ + t (J + m)) : ℝ) (term a b (N₁ + t (J + m) + 1) : ℝ) := by
    push_cast; rfl
  have c95 : ((Nat.ceil (L J / 10) + 1 : ℕ) : ℝ) <
      max (term a b (N₁ + t (J + m)) : ℝ) (term a b (N₁ + t (J + m) + 1) : ℝ) := by
    rw [← ul]; exact_mod_cast n0
  have a11 : L J / 10 ≤ (Nat.ceil (L J / 10) : ℝ) := X3 _
  have hLJ := d48 m
  push_cast at c95
  linarith
def D_nat : Set ℝ :=
  Set.insert (0 : ℝ) (Set.range (λ n : ℕ ↦ (1 : ℝ) / ((n + 5 : ℕ) : ℝ)))
lemma zero_mem_D_nat : (0 : ℝ) ∈ D_nat :=
  Set.mem_insert 0 _
lemma inv_nat_mem_D_nat {q : ℕ} (hq : 5 ≤ q) : (1 : ℝ) / (q : ℝ) ∈ D_nat := by
  refine Set.mem_insert_of_mem _ ⟨q - 5, ?_⟩
  dsimp only
  have : q - 5 + 5 = q := by omega
  rw [this]
lemma D_nat_nonneg {x : ℝ} (hx : x ∈ D_nat) : 0 ≤ x := by
  rcases hx with rfl | ⟨n, rfl⟩
  · exact Qr 0
  · positivity
lemma isCompact_D_nat : IsCompact D_nat := by
  have qj : Filter.Tendsto (λ n : ℕ ↦ (1 : ℝ) / ((n + 5 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (λ n : ℕ ↦ ((n + 5 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      have : (λ n : ℕ ↦ ((n + 5 : ℕ) : ℝ)) = (λ n : ℕ ↦ (n : ℝ)) ∘ (λ n ↦ n + 5) := rfl
      rw [this]
      exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 5)
    simpa [one_div, XF] using tendsto_inv_atTop_zero.comp h1
  exact qj.isCompact_insert_range
lemma D_nat_isolated (n : ℕ) :
    ∃ r > 0, ∀ x ∈ D_nat, |x - 1 / ((n + 5 : ℕ) : ℝ)| < r → x = 1 / ((n + 5 : ℕ) : ℝ) := by
  let r : ℝ := 1 / (((n + 5 : ℕ) : ℝ) * ((n + 6 : ℕ) : ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, λ x hx d0 ↦ ?_⟩
  rcases hx with rfl | ⟨m, rfl⟩
  · exfalso
    rw [zero_sub, abs_neg, Q4 (by positivity)] at d0
    have h1 : r ≤ 1 / ((n + 5 : ℕ) : ℝ) := by
      dsimp [r]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 6 by omega)
      nlinarith [show (0 : ℝ) < ((n + 5 : ℕ) : ℝ) by positivity]
    linarith
  · by_contra d5
    have uk : m ≠ n := λ h ↦ d5 (by rw [h])
    have f37 : (0 : ℝ) < ((m + 5 : ℕ) : ℝ) := by positivity
    have b54 : (0 : ℝ) < ((n + 5 : ℕ) : ℝ) := by positivity
    have a46 : (0 : ℝ) < ((n + 6 : ℕ) : ℝ) := by positivity
    rcases ZZ uk with g56 | g57
    · have d1  : ((m + 5 : ℕ) : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (show m + 5 ≤ n + 4 by omega)
      have gg : 1 / ((m + 5 : ℕ) : ℝ) - 1 / ((n + 5 : ℕ) : ℝ) =
          (((n + 5 : ℕ) : ℝ) - ((m + 5 : ℕ) : ℝ)) / (((m + 5 : ℕ) : ℝ) * ((n + 5 : ℕ) : ℝ)) := by
        field_simp
      have ar : (1 : ℝ) ≤ ((n + 5 : ℕ) : ℝ) - ((m + 5 : ℕ) : ℝ) := by
        have : ((m + 5 : ℕ) : ℝ) + 1 ≤ ((n + 5 : ℕ) : ℝ) := by exact_mod_cast (show m + 5 + 1 ≤ n + 5 by omega)
        linarith
      have d11   : r ≤ 1 / ((m + 5 : ℕ) : ℝ) - 1 / ((n + 5 : ℕ) : ℝ) := by
        rw [gg]; dsimp [r]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have e27 : ((m + 5 : ℕ) : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast (show m + 5 ≤ n + 6 by omega)
        have t2 : 1 * (((m + 5 : ℕ) : ℝ) * ((n + 5 : ℕ) : ℝ)) ≤
            (((n + 5 : ℕ) : ℝ) - ((m + 5 : ℕ) : ℝ)) * (((n + 5 : ℕ) : ℝ) * ((n + 6 : ℕ) : ℝ)) :=
          Qh ar (by nlinarith only [e27, b54]) (by positivity) (by linarith only [ar])
        linarith only [t2]
      rw [Q4 (by linarith)] at d0
      linarith
    · have d11 : r ≤ 1 / ((n + 5 : ℕ) : ℝ) - 1 / ((m + 5 : ℕ) : ℝ) := by
        have h1 : 1 / ((m + 5 : ℕ) : ℝ) ≤ 1 / ((n + 6 : ℕ) : ℝ) :=
          Zc a46 (by exact_mod_cast (show n + 6 ≤ m + 5 by omega))
        have h2 : 1 / ((n + 5 : ℕ) : ℝ) - 1 / ((n + 6 : ℕ) : ℝ) = r := by
          dsimp [r]; field_simp; push_cast; ring
        linarith
      rw [Xm, Q4 (by linarith)] at d0
      linarith
theorem rwo_compactness {r : ℕ} {f : (Fin r → ℝ) → ℝ}
    (rv : ContinuousOn f (Set.pi Set.univ λ _ : Fin r ↦ D_nat))
    (rg : ∀ u v : Fin r → ℝ, (∀ i, u i ∈ D_nat) → (∀ i, v i ∈ D_nat) → (∀ i, u i ≤ v i) → f u ≤ f v)
    (T : ℝ) :
    ∃ δ > 0, ∀ u : Fin r → ℝ, (∀ i, u i ∈ D_nat) → f u < T → f u + δ ≤ T := by
  by_contra h
  push Not at h
  have hex : ∀ k : ℕ, ∃ u : Fin r → ℝ, (∀ i, u i ∈ D_nat) ∧ f u < T ∧ T - 1 / ((k + 1 : ℕ) : ℝ) < f u := by
    intro k
    obtain ⟨u, fn, d0, n0⟩ := h (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
    exact ⟨u, fn, d0, by linarith⟩
  choose u fn zl c65 using hex
  have sd : IsCompact (Set.pi Set.univ λ _ : Fin r ↦ D_nat) :=
    isCompact_univ_pi (λ _ ↦ isCompact_D_nat)
  obtain ⟨u_star, y5, φ, a22, om⟩ := sd.tendsto_subseq (λ k ↦ λ i _ ↦ fn k i)
  have a72     : Filter.Tendsto (λ k ↦ f (u (φ k))) Filter.atTop (nhds (f u_star)) :=
    (rv    u_star y5).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ om
        (Filter.Eventually.of_forall λ k i _ ↦ fn (φ k) i))
  have a81     : Filter.Tendsto (λ k ↦ f (u (φ k))) Filter.atTop (nhds T) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := λ k ↦ T - 1 / (((φ k) + 1 : ℕ) : ℝ)) (h := λ _ ↦ T) ?_ ZI
      (λ k ↦ QW (c65 (φ k))) (λ k ↦ QW (zl (φ k)))
    have h0 : Filter.Tendsto (λ k ↦ 1 / (((φ k) + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have wm : Filter.Tendsto (λ k ↦ (((φ k) + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        have : (λ k ↦ (((φ k) + 1 : ℕ) : ℝ)) = (λ n : ℕ ↦ (n : ℝ)) ∘ (λ n ↦ n + 1) ∘ φ := rfl
        rw [this]
        exact tendsto_natCast_atTop_atTop.comp ((Filter.tendsto_add_atTop_nat 1).comp a22.tendsto_atTop)
      simpa [one_div, XF] using tendsto_inv_atTop_zero.comp wm
    simpa using ZI.sub h0
  have f05 : f u_star = T := X6 a72 a81
  have uz        : ∀ i : Fin r, ∃ Ki : ℕ, ∀ k ≥ Ki, u_star i ≤ u (φ k) i := by
    intro i
    have b80 : u_star i ∈ D_nat := y5 i trivial
    rcases b80 with h0 | ⟨n, hn⟩
    · exact ⟨0, λ k _ ↦ by rw [h0]; exact D_nat_nonneg (fn (φ k) i)⟩
    · obtain ⟨rad, e11, e43⟩ := D_nat_isolated n
      have hci : Filter.Tendsto (λ k ↦ u (φ k) i) Filter.atTop (nhds (u_star i)) :=
        (Q9 i).continuousAt.tendsto.comp om
      obtain ⟨Ki, hKi⟩ := (Metric.tendsto_atTop.1 hci) rad e11
      refine ⟨Ki, λ k hk ↦ ?_⟩
      have hd := hKi k hk
      rw [Z6, ← hn] at hd
      have b2 := e43 (u (φ k) i) (fn (φ k) i) hd
      dsimp only at hn
      rw [b2, hn]
  choose Ki hKi using uz
  let K : ℕ := Finset.univ.sup Ki
  have a79 : ∀ i : Fin r, u_star i ≤ u (φ K) i := λ i ↦ hKi i K (Xg (Zl i))
  have g66 := rg u_star (u (φ K)) (λ i ↦ y5 i trivial) (λ i ↦ fn (φ K) i) a79
  have g58 := zl (φ K)
  linarith
noncomputable def p2Alpha (sa ya : Poly2) (u : ℝ) : ℝ :=
  if sa.c0 == 0 then (ya.c1 : ℝ) / (sa.c1 : ℝ)
  else ((ya.c0 : ℝ) + (ya.c1 : ℝ) * u) / ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u)
noncomputable def p2Beta (sa sb ya yb : Poly2) (u : ℝ) : ℝ :=
  yb.evalR u 0 - p2Alpha sa ya u * sb.evalR u 0
lemma p2Alpha_nonneg (sa ya : Poly2) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ p2Alpha sa ya u := by
  unfold p2Alpha; split_ifs <;> positivity
lemma p2Alpha_mono {sa ya : Poly2}
    (f9 : 0 < sa.c0 ∨ (0 < sa.c1 ∧ ya.c0 = 0))
    (xy : ya.c0 * sa.c1 ≤ ya.c1 * sa.c0)
    {u v : ℝ} (hu : 0 ≤ u) (oq : u ≤ v) :
    p2Alpha sa ya u ≤ p2Alpha sa ya v := by
  unfold p2Alpha
  split_ifs with h0
  · exact Qr _
  · have i3 : 0 < sa.c0 := by
      simp only [Qm] at h0
      rcases f9 with h | h <;> omega
    have hdu : 0 < (sa.c0 : ℝ) + (sa.c1 : ℝ) * u := by
      have : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast i3
      have : (0 : ℝ) ≤ (sa.c1 : ℝ) * u := by positivity
      linarith
    have hdv : 0 < (sa.c0 : ℝ) + (sa.c1 : ℝ) * v := by
      have hv : 0 ≤ v := Qc hu oq
      have : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast i3
      have : (0 : ℝ) ≤ (sa.c1 : ℝ) * v := by positivity
      linarith
    rw [div_le_div_iff₀ hdu hdv]
    have f48 : (ya.c0 : ℝ) * (sa.c1 : ℝ) ≤ (ya.c1 : ℝ) * (sa.c0 : ℝ) := by exact_mod_cast xy
    nlinarith
lemma p2Alpha_continuousOn {sa ya : Poly2} (f9 : 0 < sa.c0 ∨ (0 < sa.c1 ∧ ya.c0 = 0)) :
    ContinuousOn (p2Alpha sa ya) D_nat := by
  unfold p2Alpha
  split_ifs with h0
  · exact continuousOn_const
  · have i3 : 0 < sa.c0 := by
      simp only [Qm] at h0
      rcases f9 with h | h <;> omega
    refine ContinuousOn.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) (λ u hu ↦ ?_)
    have o1 := D_nat_nonneg hu
    have : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast i3
    have : (0 : ℝ) ≤ (sa.c1 : ℝ) * u := by positivity
    linarith
def collectSym (s0 : TNode) : ℕ → SymSt → List SymSt
  | 0, st => [st]
  | fuel + 1, st =>
    st :: (nonIbEdges st.cur).flatMap (λ e ↦ collectSym s0 fuel (stepSym s0 st e.1 e.2))
lemma checkSymNode_of_mem_collectSym {s0 : TNode} {fuel : ℕ} {st : SymSt}
    (w5 : chkTree s0 fuel st = true) :
    ∀ x ∈ collectSym s0 fuel st, chkNode s0 x = true := by
  induction fuel generalizing st with
  | zero =>
    intro x hx
    simp only [collectSym, Zq] at hx
    subst hx; exact chkTrNd w5
  | succ fuel ih =>
    intro x hx
    simp only [collectSym, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨e, he, m8⟩
    · exact chkTrNd w5
    · exact ih (checkSymTree_step w5 he).2.2 x m8
lemma mem_collectSym_mono {s0 : TNode} {fuel : ℕ} {st x : SymSt}
    (hx : x ∈ collectSym s0 fuel st) : x ∈ collectSym s0 (fuel + 1) st := by
  induction fuel generalizing st with
  | zero =>
    simp only [collectSym, Zq] at hx
    subst hx; simp [collectSym]
  | succ fuel ih =>
    rw [collectSym] at hx
    rw [collectSym]
    simp only [List.mem_cons, List.mem_flatMap] at hx ⊢
    rcases hx with rfl | ⟨e, he, m8⟩
    · left; rfl
    · right; exact ⟨e, he, ih m8⟩
lemma exMemCol {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {start : ℕ} {s0 : TNode} (o2 : orbA a b K0 N₁ start = s0.toAuto)
    {r : ℕ} (hr8 : r ≤ 8) (n6 : ∀ i < r, orbK a b K0 N₁ (start + i) ≠ .Ib) :
    (exSym a b K0 N₁ s0 start r).1 ∈ collectSym s0 8 (SymSt.init s0) := by
  have t1 := orbit_track orb a4 a0 a5
  have ym : ∀ m ≤ r, (exSym a b K0 N₁ s0 start m).1.cur = orbA a b K0 N₁ (start + m) := by
    intro m hm
    induction m with
    | zero => simp [exSym, SymSt.init, o2]
    | succ m ih =>
      have hn := n6 m (by omega)
      dsimp only [exSym]
      cases hk : orbK a b K0 N₁ (start + m) with
      | Ib => exact absurd hk hn
      | pr | p2 | p3_odd | p3_ev | pq => simp [stepSym, QO]
  have tk        : ∀ k m, m + k = r →
      (exSym a b K0 N₁ s0 start r).1 ∈ collectSym s0 k (exSym a b K0 N₁ s0 start m).1 := by
    intro k
    induction k with
    | zero =>
      intro m hm; have : m = r := by omega
      subst this; simp [collectSym]
    | succ k ih =>
      intro m hm
      have b6 := ih (m + 1) (by omega)
      have hn : orbK a b K0 N₁ (start + m) ≠ .Ib := n6 m (by omega)
      have gd : (orbA a b K0 N₁ (start + m + 1), orbK a b K0 N₁ (start + m)) ∈
          nonIbEdges (exSym a b K0 N₁ s0 start m).1.cur := by
        rw [ym m (by omega)]
        exact (t1 (start + m)).2.2.2 hn
      simp only [collectSym, List.mem_cons, List.mem_flatMap]
      right
      refine ⟨(orbA a b K0 N₁ (start + m + 1), orbK a b K0 N₁ (start + m)), gd, ?_⟩
      exact b6
  have r8 := tk r 0 (by omega)
  have e22 : ∀ (n : ℕ) {f : ℕ} {x : SymSt}, x ∈ collectSym s0 f (SymSt.init s0) →
      x ∈ collectSym s0 (f + n) (SymSt.init s0) := by
    intro n
    induction n with
    | zero => intro _ _ hx; exact hx
    | succ n ih => intro f x hx; exact mem_collectSym_mono (ih hx)
  have h8 : r + (8 - r) = 8 := by omega
  rw [← h8]
  exact e22 (8 - r) r8
def reachSet : Set (TNode × SymSt) :=
  { p | p.1 ∈ allTNs ∧ p.2 ∈ collectSym p.1 8 (SymSt.init p.1) }
lemma reachFin : reachSet.Finite := by
  refine (allTNs.finite_toSet.biUnion λ s0 _ ↦
    ((collectSym s0 8 (SymSt.init s0)).map λ st ↦ (s0, st)).finite_toSet).subset ?_
  rintro ⟨s0, st⟩ ⟨tt, hst⟩
  exact Set.mem_biUnion tt (List.mem_map.2 ⟨st, hst, rfl⟩)
noncomputable def allReach : Finset (TNode × SymSt) :=
  reachFin.toFinset
lemma memReach (s0 : TNode) (st : SymSt) :
    (s0, st) ∈ allReach ↔ s0 ∈ allTNs ∧ st ∈ collectSym s0 8 (SymSt.init s0) := by
  unfold allReach
  rw [Set.Finite.mem_toFinset]
  rfl
noncomputable def p2Outs : Finset (Poly2 × Poly2) :=
  allReach.biUnion λ p ↦
    match p.2.p2Data with
    | none => ∅
    | some (sa, _) => {(sa, p.2.ya)}
noncomputable def np2Yas : Finset Poly2 :=
  allReach.image λ p ↦ p.2.ya
noncomputable def p2Ins : Finset Poly2 :=
  allReach.biUnion λ p ↦
    match p.2.p2Data with
    | none => ∅
    | some (sa, _) => {sa}
lemma allP2OutPairs_ok : ∀ q ∈ p2Outs,
    (0 < q.1.c0 ∨ (0 < q.1.c1 ∧ q.2.c0 = 0)) ∧ q.2.c0 * q.1.c1 ≤ q.2.c1 * q.1.c0 := by
  intro q hq
  unfold p2Outs at hq
  rw [Finset.mem_biUnion] at hq
  obtain ⟨⟨s0, st⟩, m8, pa⟩ := hq
  cases g2 : st.p2Data with
  | none => rw [g2] at pa; simp at pa
  | some ps =>
    rcases ps with ⟨sa, sb⟩
    rw [g2, ZF] at pa
    subst pa
    obtain ⟨e07, a35⟩ := (memReach s0 st).1 m8
    have w5 := QA.1 all_sym_trees_ok s0 e07
    have e6 := chkNdSp (checkSymNode_of_mem_collectSym w5 st a35)
    have g3 := e6.p2 sa sb g2
    exact ⟨g3.den_pos, g3.inc⟩
noncomputable def dyadicTarget : Fin 7 → ℝ
  | ⟨0, _⟩ => 1 / 8
  | ⟨1, _⟩ => 1 / 4
  | ⟨2, _⟩ => 1 / 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 8
lemma exists_dyadicTarget_of_pow_two_ratio {m₀ m₁ : ℕ}
    (pe : (1 / 16 : ℝ) < ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ))
    (mp : ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) < 16) :
    ∃ i : Fin 7, ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) = dyadicTarget i := by
  have c49 : (0 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) := by positivity
  have xu : ((2 ^ m₀ : ℕ) : ℝ) < 16 * ((2 ^ m₁ : ℕ) : ℝ) := by
    rw [lt_div_iff₀ c49] at pe; linarith
  have yc : ((2 ^ m₁ : ℕ) : ℝ) < 16 * ((2 ^ m₀ : ℕ) : ℝ) := by
    rw [div_lt_iff₀ c49] at mp; linarith
  have d00 : 2 ^ m₀ < 2 ^ (m₁ + 4) := by
    have : ((2 ^ m₀ : ℕ) : ℝ) < ((2 ^ (m₁ + 4) : ℕ) : ℝ) := by
      push_cast at xu ⊢; rw [Qi]; norm_num; linarith
    exact_mod_cast this
  have d09 : 2 ^ m₁ < 2 ^ (m₀ + 4) := by
    have : ((2 ^ m₁ : ℕ) : ℝ) < ((2 ^ (m₀ + 4) : ℕ) : ℝ) := by
      push_cast at yc ⊢; rw [Qi]; norm_num; linarith
    exact_mod_cast this
  have f43 : m₀ < m₁ + 4 := (QB (by decide : 1 < 2)).1 d00
  have f42 : m₁ < m₀ + 4 := (QB (by decide : 1 < 2)).1 d09
  have bw : (m₁ + 3 = m₀) ∨ (m₁ + 2 = m₀) ∨ (m₁ + 1 = m₀) ∨ (m₁ = m₀) ∨
      (m₁ = m₀ + 1) ∨ (m₁ = m₀ + 2) ∨ (m₁ = m₀ + 3) := by omega
  rcases bw with h | h | h | h | h | h | h
  · refine ⟨⟨0, by decide⟩, ?_⟩; rw [← h]; push_cast; rw [Qi]; norm_num [dyadicTarget]; field_simp
  · refine ⟨⟨1, by decide⟩, ?_⟩; rw [← h]; push_cast; rw [Qi]; norm_num [dyadicTarget]; field_simp
  · refine ⟨⟨2, by decide⟩, ?_⟩; rw [← h]; push_cast; rw [Qi]; norm_num [dyadicTarget]; field_simp
  · refine ⟨⟨3, by decide⟩, ?_⟩; rw [h]; norm_num [dyadicTarget]
  · refine ⟨⟨4, by decide⟩, ?_⟩; rw [h]; push_cast; rw [Qi]; norm_num [dyadicTarget]
  · refine ⟨⟨5, by decide⟩, ?_⟩; rw [h]; push_cast; rw [Qi]; norm_num [dyadicTarget]
  · refine ⟨⟨6, by decide⟩, ?_⟩; rw [h]; push_cast; rw [Qi]; norm_num [dyadicTarget]
theorem exists_delta1 :
    ∃ Δ₁ : ℝ, 0 < Δ₁ ∧
      ∀ (pOut : Poly2 × Poly2) (_ : pOut ∈ p2Outs)
        (t : ℕ) (_ : t ≤ 800)
        (seq : Fin t → Poly2) (_ : ∀ i, seq i ∈ np2Yas)
        (pIn : Poly2) (_ : pIn ∈ p2Ins)
        (u0 : ℝ) (_ : u0 ∈ D_nat)
        (us : Fin t → ℝ × ℝ) (_ : ∀ i, (us i).1 ∈ D_nat ∧ (us i).2 ∈ D_nat)
        (u_end : ℝ) (_ : u_end ∈ D_nat)
        (ti : Fin 7),
        let M := p2Alpha pOut.1 pOut.2 u0 * (∏ i : Fin t, (seq i).evalR (us i).1 (us i).2) * pIn.evalR u_end 0
        M < dyadicTarget ti → M + Δ₁ ≤ dyadicTarget ti := by
  let Cfg := p2Outs × (Σ t : Fin 801, Fin t.val → np2Yas) × p2Ins × Fin 7
  have bk   : ∀ cfg : Cfg, ∃ δ > 0,
      ∀ (u : Fin (2 * cfg.2.1.1.val + 2) → ℝ), (∀ k, u k ∈ D_nat) →
        let M := p2Alpha cfg.1.1.1 cfg.1.1.2 (u ⟨0, by omega⟩) *
          (∏ i : Fin cfg.2.1.1.val, (cfg.2.1.2 i).1.evalR (u ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val + 2, by omega⟩)) *
          cfg.2.2.1.1.evalR (u ⟨2 * cfg.2.1.1.val + 1, by omega⟩) 0
        M < dyadicTarget cfg.2.2.2 → M + δ ≤ dyadicTarget cfg.2.2.2 := by
    rintro ⟨⟨pOut, ft⟩, ⟨⟨t, ht⟩, seq⟩, ⟨pIn, rb⟩, ti⟩
    have ek := allP2OutPairs_ok pOut ft
    let f : (Fin (2 * t + 2) → ℝ) → ℝ := λ u ↦
      p2Alpha pOut.1 pOut.2 (u ⟨0, by omega⟩) *
      (∏ i : Fin t, (seq i).1.evalR (u ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val + 2, by omega⟩)) *
      pIn.evalR (u ⟨2 * t + 1, by omega⟩) 0
    have rv    : ContinuousOn f (Set.pi Set.univ λ _ : Fin (2 * t + 2) ↦ D_nat) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · exact (p2Alpha_continuousOn ek.1).comp (Q9 _).continuousOn (λ u hu ↦ hu _ trivial)
      · refine continuousOn_finsetProd _ λ i _ ↦ ?_
        unfold Poly2.evalR
        have ca : ContinuousOn (λ u : Fin (2 * t + 2) → ℝ ↦ u ⟨2 * i.val + 1, by omega⟩)
            (Set.pi Set.univ λ _ : Fin (2 * t + 2) ↦ D_nat) :=
          (Q9 _).continuousOn
        have jc : ContinuousOn (λ u : Fin (2 * t + 2) → ℝ ↦ u ⟨2 * i.val + 2, by omega⟩)
            (Set.pi Set.univ λ _ : Fin (2 * t + 2) ↦ D_nat) :=
          (Q9 _).continuousOn
        exact (((continuousOn_const.add (continuousOn_const.mul ca)).add
          (continuousOn_const.mul jc)).add ((continuousOn_const.mul ca).mul jc)).div_const 18
      · unfold Poly2.evalR
        have hc : ContinuousOn (λ u : Fin (2 * t + 2) → ℝ ↦ u ⟨2 * t + 1, by omega⟩)
            (Set.pi Set.univ λ _ : Fin (2 * t + 2) ↦ D_nat) :=
          (Q9 _).continuousOn
        exact (((continuousOn_const.add (continuousOn_const.mul hc)).add
          continuousOn_const).add ((continuousOn_const.mul hc).mul continuousOn_const)).div_const 18
    have rg    : ∀ u v : Fin (2 * t + 2) → ℝ, (∀ k, u k ∈ D_nat) → (∀ k, v k ∈ D_nat) →
        (∀ k, u k ≤ v k) → f u ≤ f v := by
      intro u v hu hv oq
      dsimp only [f]
      have h1 := p2Alpha_mono ek.1 ek.2 (D_nat_nonneg (hu ⟨0, by omega⟩)) (oq ⟨0, by omega⟩)
      have h2 : ∏ i : Fin t, (seq i).1.evalR (u ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val + 2, by omega⟩) ≤
          ∏ i : Fin t, (seq i).1.evalR (v ⟨2 * i.val + 1, by omega⟩) (v ⟨2 * i.val + 2, by omega⟩) :=
        Finset.prod_le_prod (λ i _ ↦ (seq i).1.evalR_nonneg (D_nat_nonneg (hu _)) (D_nat_nonneg (hu _)))
          (λ i _ ↦ (seq i).1.evalR_mono (D_nat_nonneg (hu _)) (D_nat_nonneg (hu _)) (oq _) (oq _))
      have h3 := pIn.evalR_mono (D_nat_nonneg (hu ⟨2 * t + 1, by omega⟩)) (Qr 0) (oq ⟨2 * t + 1, by omega⟩) (Qr 0)
      have c53 := p2Alpha_nonneg pOut.1 pOut.2 (D_nat_nonneg (hu ⟨0, by omega⟩))
      have c48 : 0 ≤ ∏ i : Fin t, (seq i).1.evalR (u ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val + 2, by omega⟩) :=
        ZL (λ i _ ↦ (seq i).1.evalR_nonneg (D_nat_nonneg (hu _)) (D_nat_nonneg (hu _)))
      have e87 := pIn.evalR_nonneg (D_nat_nonneg (hu ⟨2 * t + 1, by omega⟩)) (Qr 0)
      exact Qh (Qh h1 h2 c48 (Qc c53 h1)) h3 e87
        (Qt (Qc c53 h1) (Qc c48 h2))
    exact rwo_compactness rv rg (dyadicTarget ti)
  choose δ y8 a23 using bk
  by_cases d5 : (Finset.univ : Finset Cfg).Nonempty
  · refine ⟨(Finset.univ : Finset Cfg).inf' d5 δ, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]; intro c _; exact y8 c
    · intro pOut ft t ht seq kk pIn rb u0 m5 us hus u_end c64 ti
      dsimp only
      intro d0
      let cfg : Cfg := (⟨pOut, ft⟩, ⟨⟨t, by omega⟩, λ i ↦ ⟨seq i, kk i⟩⟩, ⟨pIn, rb⟩, ti)
      let u : Fin (2 * t + 2) → ℝ := λ k ↦
        if h0 : k.val = 0 then u0
        else if hend : k.val = 2 * t + 1 then u_end
        else if k.val % 2 = 1 then (us ⟨(k.val - 1) / 2, by omega⟩).1
        else (us ⟨(k.val - 2) / 2, by omega⟩).2
      have fn : ∀ k, u k ∈ D_nat := by
        intro k; dsimp only [u]
        split_ifs
        · exact m5
        · exact c64
        · exact (hus _).1
        · exact (hus _).2
      have b1 := a23 cfg u fn
      have ch   : p2Alpha pOut.1 pOut.2 (u ⟨0, by omega⟩) *
          (∏ i : Fin t, (seq i).evalR (u ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val + 2, by omega⟩)) *
          pIn.evalR (u ⟨2 * t + 1, by omega⟩) 0 =
          p2Alpha pOut.1 pOut.2 u0 * (∏ i : Fin t, (seq i).evalR (us i).1 (us i).2) * pIn.evalR u_end 0 := by
        congr 1
        · congr 1
          apply XG rfl; intro i _
          have h1 : u ⟨2 * i.val + 1, by omega⟩ = (us i).1 := by
            dsimp only [u]
            rw [Xl (by omega), Xl (by omega), Qz (by omega)]
            congr 2; exact Fin.ext (by dsimp only; omega)
          have h2 : u ⟨2 * i.val + 2, by omega⟩ = (us i).2 := by
            dsimp only [u]
            rw [Xl (by omega), Xl (by omega), QN (by omega)]
            congr 2; exact Fin.ext (by dsimp only; omega)
          rw [h1, h2]
        · congr 1; dsimp only [u]; rw [Xl (by omega), Z4 rfl]
      have f03 : (Finset.univ : Finset Cfg).inf' d5 δ ≤ δ cfg := Finset.inf'_le δ (Zl cfg)
      dsimp only [cfg] at b1
      rw [ch] at b1
      linarith [b1 d0]
  · refine ⟨1, zero_lt_one, λ pOut ft t ht seq kk pIn rb _ _ _ _ _ _ ti ↦ ?_⟩
    exfalso
    exact d5 ⟨(⟨pOut, ft⟩, ⟨⟨t, by omega⟩, λ i ↦ ⟨seq i, kk i⟩⟩, ⟨pIn, rb⟩, ti), Zl _⟩
lemma pow_two_ratio_le_one_of_lt_two {m₀ m₁ : ℕ}
    (d0 : ((2 ^ m₁ : ℕ) : ℝ) < 2 * ((2 ^ m₀ : ℕ) : ℝ)) :
    ((2 ^ m₁ : ℕ) : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ) := by
  have e3 : 2 ^ m₁ < 2 ^ (m₀ + 1) := by
    have : ((2 ^ m₁ : ℕ) : ℝ) < ((2 ^ (m₀ + 1) : ℕ) : ℝ) := by push_cast at d0 ⊢; rw [pow_succ]; linarith
    exact_mod_cast this
  have hm : m₁ ≤ m₀ := by
    have := (QB (by decide : 1 < 2)).1 e3; omega
  exact_mod_cast QX (by decide : 1 ≤ 2) hm
lemma pow_two_ratio_le_four_of_lt_eight {m₀ m₁ : ℕ}
    (d0 : ((2 ^ m₁ : ℕ) : ℝ) < 8 * ((2 ^ m₀ : ℕ) : ℝ)) :
    ((2 ^ m₁ : ℕ) : ℝ) ≤ 4 * ((2 ^ m₀ : ℕ) : ℝ) := by
  have e3 : 2 ^ m₁ < 2 ^ (m₀ + 3) := by
    have : ((2 ^ m₁ : ℕ) : ℝ) < ((2 ^ (m₀ + 3) : ℕ) : ℝ) := by push_cast at d0 ⊢; rw [Qi]; norm_num; linarith
    exact_mod_cast this
  have hm : m₁ ≤ m₀ + 2 := by
    have := (QB (by decide : 1 < 2)).1 e3; omega
  have d6 : 2 ^ m₁ ≤ 2 ^ (m₀ + 2) := QX (by decide : 1 ≤ 2) hm
  have : ((2 ^ m₁ : ℕ) : ℝ) ≤ ((2 ^ (m₀ + 2) : ℕ) : ℝ) := by exact_mod_cast d6
  push_cast at this ⊢; rw [Qi] at this; norm_num at this; linarith
lemma not_pow_two_between_two_and_four {m₀ m₁ : ℕ}
    (pe : 2 * ((2 ^ m₀ : ℕ) : ℝ) < ((2 ^ m₁ : ℕ) : ℝ))
    (mp : ((2 ^ m₁ : ℕ) : ℝ) < 4 * ((2 ^ m₀ : ℕ) : ℝ)) : False := by
  have h1 : 2 ^ (m₀ + 1) < 2 ^ m₁ := by
    have : ((2 ^ (m₀ + 1) : ℕ) : ℝ) < ((2 ^ m₁ : ℕ) : ℝ) := by push_cast at pe ⊢; rw [pow_succ]; linarith
    exact_mod_cast this
  have h2 : 2 ^ m₁ < 2 ^ (m₀ + 2) := by
    have : ((2 ^ m₁ : ℕ) : ℝ) < ((2 ^ (m₀ + 2) : ℕ) : ℝ) := by push_cast at mp ⊢; rw [Qi]; norm_num; linarith
    exact_mod_cast this
  have t2 := (QB (by decide : 1 < 2)).1 h1
  have p6 := (QB (by decide : 1 < 2)).1 h2
  omega
lemma pow_99_100_800_le : ((99 / 100 : ℝ) ^ 800) ≤ 1 / 2000 := by
  have h70 : ((99 / 100 : ℝ) ^ 70) ≤ 1 / 2 := by norm_num
  have e80 : ((99 / 100 : ℝ) ^ 770) ≤ (1 / 2 : ℝ) ^ 11 := by
    rw [show (770 : ℕ) = 70 * 11 by decide, Z2]
    exact pow_le_pow_left₀ (by positivity) h70 11
  have h30 : ((99 / 100 : ℝ) ^ 30) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have zh : ((99 / 100 : ℝ) ^ 800) = ((99 / 100 : ℝ) ^ 770) * ((99 / 100 : ℝ) ^ 30) := by
    rw [← Qi]
  rw [zh]
  have d60 : (1 / 2 : ℝ) ^ 11 ≤ 1 / 2000 := by norm_num
  have b3 := Qh e80 h30 (by positivity) (by positivity)
  rw [ZG] at b3
  exact Qc b3 d60
lemma p2_node_decomp {s0 : TNode} {st : SymSt} {sa sb : Poly2} {u0 u1 Y₀ z₀ Y₁ P2 : ℝ}
    (zw : chkNode s0 st = true) (g2 : st.p2Data = some (sa, sb))
    (ea : 0 ≤ u0) (b19 : u0 ≤ 1 / (st.q0 : ℝ))
    (hY1 : Y₁ = st.ya.evalR u0 u1 * Y₀ + st.yb.evalR u0 u1 * z₀)
    (hP2 : P2 = sa.evalR u0 u1 * Y₀ + sb.evalR u0 u1 * z₀) :
    Y₁ = p2Alpha sa st.ya u0 * P2 + p2Beta sa sb st.ya st.yb u0 * z₀ ∧
    0 ≤ p2Alpha sa st.ya u0 ∧ p2Alpha sa st.ya u0 ≤ 2 ∧
    |p2Beta sa sb st.ya st.yb u0| ≤ 3 ∧
    (0 ≤ p2Beta sa sb st.ya st.yb u0 ∨
      (p2Beta sa sb st.ya st.yb u0 ≤ 0 ∧
        ∀ sp ∈ ibEdges st.cur,
          let spN := nxtT st sp
          p2Alpha sa st.ya u0 * mAnyR spN < 198 / 100 ∨
          (isS12 s0 = true ∧ p2Alpha sa st.ya u0 * mAnyR spN ≤ 4) ∨
          (isLS spN = true ∧ p2Alpha sa st.ya u0 = 2 / 3))) := by
  have e6 := chkNdSp zw
  have g3 := e6.p2 sa sb g2
  have eh : (0 : ℝ) < (st.q0 : ℝ) := by exact_mod_cast e6.q0_pos
  have qh : u0 * (st.q0 : ℝ) ≤ 1 := by
    have := (le_div_iff₀ eh).1 b19; linarith
  have os := g3.sa_noU1
  have or := g3.sb_noU1
  have cm := g3.ya_noU1
  have cl := g3.yb_noU1
  have d7 := g3.den_pos
  have xy := g3.inc
  have vl := g3.alpha_le2
  have si := g3.beta_sign
  have nb := g3.beta_bd
  have b08    : st.ya.evalR u0 u1 = p2Alpha sa st.ya u0 * sa.evalR u0 u1 := by
    rw [Poly2.evalR_eq_of_noU1 cm u0 u1 0, Poly2.evalR_eq_of_noU1 os u0 u1 0]
    unfold Poly2.evalR p2Alpha
    have c00 : st.ya.c2 = 0 ∧ st.ya.c12 = 0 := by unfold Poly2.noU1 at cm; simp_all
    have c01 : sa.c2 = 0 ∧ sa.c12 = 0 := by unfold Poly2.noU1 at os; simp_all
    rw [c00.1, c00.2, c01.1, c01.2]; simp only [Nat.cast_zero, zero_mul, add_zero]
    split_ifs with h0
    · simp only [Qm] at h0
      have jz : st.ya.c0 = 0 := by rcases d7 with h | h <;> omega
      have kl : (sa.c1 : ℝ) ≠ 0 := by
        have : 0 < sa.c1 := by rcases d7 with h | h <;> omega
        exact_mod_cast this.ne'
      rw [h0, jz]; simp only [Nat.cast_zero, zero_add]; field_simp
    · simp only [Qm] at h0
      have i3 : 0 < sa.c0 := by rcases d7 with h | h <;> omega
      have n1 : (0 : ℝ) < (sa.c0 : ℝ) + (sa.c1 : ℝ) * u0 := by
        have : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast i3
        have : (0 : ℝ) ≤ (sa.c1 : ℝ) * u0 := by positivity
        linarith
      field_simp [n1.ne']
  have sr : Y₁ = p2Alpha sa st.ya u0 * P2 + p2Beta sa sb st.ya st.yb u0 * z₀ := by
    rw [hY1, hP2, b08]
    unfold p2Beta
    rw [Poly2.evalR_eq_of_noU1 cl u0 u1 0, Poly2.evalR_eq_of_noU1 or u0 u1 0]
    ring
  have bd : p2Alpha sa st.ya u0 ≤
      ((if sa.c0 == 0 then st.ya.c1 else st.ya.c0 * st.q0 + st.ya.c1 : ℕ) : ℝ) /
      ((if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1 : ℕ) : ℝ) := by
    have hm := p2Alpha_mono d7 xy ea b19
    refine Qc hm ?_
    unfold p2Alpha
    split_ifs with h0
    · exact Qr _
    · push_cast; field_simp [eh.ne']; exact Qr _
  have sl         : p2Alpha sa st.ya u0 ≤ 2 := by
    refine Qc bd ?_
    have vd : (0 : ℝ) < ((if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1 : ℕ) : ℝ) := by
      split_ifs with h0
      · simp only [Qm] at h0; exact_mod_cast (by rcases d7 with h | h <;> omega : 0 < sa.c1)
      · simp only [Qm] at h0
        have i3 : 0 < sa.c0 := by rcases d7 with h | h <;> omega
        have v4 : 0 < st.q0 := e6.q0_pos
        exact_mod_cast (show 0 < sa.c0 * st.q0 + sa.c1 by nlinarith only [i3, v4])
    rw [div_le_iff₀ vd]
    exact_mod_cast vl
  set k0 : ℤ := (st.yb.c0 : ℤ) * sa.c0 - (st.ya.c0 : ℤ) * sb.c0
  set k1 : ℤ := (st.yb.c0 : ℤ) * sa.c1 + (st.yb.c1 : ℤ) * sa.c0 -
                (st.ya.c0 : ℤ) * sb.c1 - (st.ya.c1 : ℤ) * sb.c0
  set k2 : ℤ := (st.yb.c1 : ℤ) * sa.c1 - (st.ya.c1 : ℤ) * sb.c1
  have g5            : (sa.c0 = 0 → p2Beta sa sb st.ya st.yb u0 = ((k1 : ℝ) + (k2 : ℝ) * u0) / (18 * (sa.c1 : ℝ))) ∧
      (sa.c0 ≠ 0 → p2Beta sa sb st.ya st.yb u0 =
        ((k0 : ℝ) + (k1 : ℝ) * u0 + (k2 : ℝ) * u0 ^ 2) / (18 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0))) := by
    have rs : st.yb.c2 = 0 ∧ st.yb.c12 = 0 := by unfold Poly2.noU1 at cl; simp_all
    have rt : sb.c2 = 0 ∧ sb.c12 = 0 := by unfold Poly2.noU1 at or; simp_all
    constructor
    · intro h0
      have jz : st.ya.c0 = 0 := by rcases d7 with h | h <;> omega
      have kl : (sa.c1 : ℝ) ≠ 0 := by exact_mod_cast (show sa.c1 ≠ 0 by rcases d7 with h | h <;> omega)
      unfold p2Beta p2Alpha Poly2.evalR
      simp only [h0, rs.1, rs.2, rt.1, rt.2, beq_self_eq_true, ↓reduceIte,
        Nat.cast_zero, zero_mul, mul_zero, add_zero]
      dsimp only [k1, k2]; rw [h0, jz]; push_cast; field_simp; ring
    · intro h0
      have i3 : 0 < sa.c0 := by omega
      have n1 : (0 : ℝ) < (sa.c0 : ℝ) + (sa.c1 : ℝ) * u0 := by
        have : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast i3
        have : (0 : ℝ) ≤ (sa.c1 : ℝ) * u0 := by positivity
        linarith
      unfold p2Beta p2Alpha Poly2.evalR
      rw [QN (by simp [h0]), rs.1, rs.2, rt.1, rt.2]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      dsimp only [k0, k1, k2]; push_cast; field_simp [n1.ne']; ring
  have vi        : |p2Beta sa sb st.ya st.yb u0| ≤ 3 := by
    by_cases h0 : sa.c0 = 0
    · rw [g5.1 h0]
      have g24 : (0 : ℝ) < (sa.c1 : ℝ) := by exact_mod_cast (show 0 < sa.c1 by rcases d7 with h | h <;> omega)
      rw [abs_div, Q4 (by positivity : (0 : ℝ) < 18 * (sa.c1 : ℝ)), div_le_iff₀ (by positivity)]
      have hbd : k1.natAbs * st.q0 + k2.natAbs ≤ 3 * sa.c1 * st.q0 * 18 := by
        have := nb; dsimp only at this; rw [if_pos h0] at this; exact this.2
      have sj : |(k1 : ℝ)| * (st.q0 : ℝ) + |(k2 : ℝ)| ≤ 3 * (sa.c1 : ℝ) * (st.q0 : ℝ) * 18 := by
        have h1 : |(k1 : ℝ)| = (k1.natAbs : ℝ) := by rw [← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
        have h2 : |(k2 : ℝ)| = (k2.natAbs : ℝ) := by rw [← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1, h2]; exact_mod_cast hbd
      have bg : |(k1 : ℝ) + (k2 : ℝ) * u0| ≤ |(k1 : ℝ)| + |(k2 : ℝ)| * u0 := by
        calc |(k1 : ℝ) + (k2 : ℝ) * u0| ≤ |(k1 : ℝ)| + |(k2 : ℝ) * u0| := Z5 _ _
          _ = |(k1 : ℝ)| + |(k2 : ℝ)| * u0 := by rw [abs_mul, Q2 ea]
      have b3 : (|(k1 : ℝ)| + |(k2 : ℝ)| * u0) * (st.q0 : ℝ) ≤ |(k1 : ℝ)| * (st.q0 : ℝ) + |(k2 : ℝ)| := by
        have hm := Qb qh (Qp (k2 : ℝ))
        linarith only [hm]
      have mq : (|(k1 : ℝ) + (k2 : ℝ) * u0|) * (st.q0 : ℝ) ≤ (3 * (18 * (sa.c1 : ℝ))) * (st.q0 : ℝ) := by
        have hm := Qa bg eh.le
        linarith only [hm, b3, sj]
      exact Z3 mq eh
    · rw [g5.2            h0]
      have c75 : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast (show 0 < sa.c0 by omega)
      have n1 : (0 : ℝ) < (sa.c0 : ℝ) + (sa.c1 : ℝ) * u0 := by
        have o1 : (0 : ℝ) ≤ (sa.c1 : ℝ) * u0 := by positivity
        linarith only [c75, o1]
      rw [abs_div, Q4 (by positivity : (0 : ℝ) < 18 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0)),
          div_le_iff₀ (by positivity)]
      have hbd : k0.natAbs * st.q0 * st.q0 + k1.natAbs * st.q0 + k2.natAbs ≤
          3 * sa.c0 * st.q0 * st.q0 * 18 := by
        have := nb; dsimp only at this; rw [if_neg h0] at this; exact this
      have sj    : |(k0 : ℝ)| * (st.q0 : ℝ) ^ 2 + |(k1 : ℝ)| * (st.q0 : ℝ) + |(k2 : ℝ)| ≤
          3 * (sa.c0 : ℝ) * (st.q0 : ℝ) ^ 2 * 18 := by
        have h0' : |(k0 : ℝ)| = (k0.natAbs : ℝ) := by rw [← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
        have qc : |(k1 : ℝ)| = (k1.natAbs : ℝ) := by rw [← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
        have h2' : |(k2 : ℝ)| = (k2.natAbs : ℝ) := by rw [← Q0, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h0', qc, h2']
        have : ((k0.natAbs * st.q0 * st.q0 + k1.natAbs * st.q0 + k2.natAbs : ℕ) : ℝ) ≤
            ((3 * sa.c0 * st.q0 * st.q0 * 18 : ℕ) : ℝ) := by exact_mod_cast hbd
        push_cast at this; linarith only [this]
      have bg : |(k0 : ℝ) + (k1 : ℝ) * u0 + (k2 : ℝ) * u0 ^ 2| ≤ |(k0 : ℝ)| + |(k1 : ℝ)| * u0 + |(k2 : ℝ)| * u0 ^ 2 := by
        calc _ ≤ |(k0 : ℝ) + (k1 : ℝ) * u0| + |(k2 : ℝ) * u0 ^ 2| := Z5 _ _
          _ ≤ |(k0 : ℝ)| + |(k1 : ℝ) * u0| + |(k2 : ℝ) * u0 ^ 2| := by linarith only [Z5 (k0 : ℝ) ((k1 : ℝ) * u0)]
          _ = |(k0 : ℝ)| + |(k1 : ℝ)| * u0 + |(k2 : ℝ)| * u0 ^ 2 := by rw [abs_mul, abs_mul, Q2 ea, Q2 (sq_nonneg u0)]
      have hw : (0 : ℝ) < (st.q0 : ℝ) ^ 2 := sq_pos_of_pos eh
      have b20 : u0 ^ 2 * (st.q0 : ℝ) ^ 2 ≤ 1 := by
        have h1 : (u0 * (st.q0 : ℝ)) ^ 2 ≤ 1 ^ 2 := by nlinarith only [qh, Qt ea eh.le]
        linarith only [h1]
      have b3 : (|(k0 : ℝ)| + |(k1 : ℝ)| * u0 + |(k2 : ℝ)| * u0 ^ 2) * (st.q0 : ℝ) ^ 2 ≤
          |(k0 : ℝ)| * (st.q0 : ℝ) ^ 2 + |(k1 : ℝ)| * (st.q0 : ℝ) + |(k2 : ℝ)| := by
        have h1 : |(k1 : ℝ)| * u0 * (st.q0 : ℝ) ^ 2 = |(k1 : ℝ)| * (st.q0 : ℝ) * (u0 * (st.q0 : ℝ)) := by ring
        have h2 : |(k1 : ℝ)| * (st.q0 : ℝ) * (u0 * (st.q0 : ℝ)) ≤ |(k1 : ℝ)| * (st.q0 : ℝ) * 1 :=
          Qb qh (by positivity)
        have h3 : |(k2 : ℝ)| * u0 ^ 2 * (st.q0 : ℝ) ^ 2 ≤ |(k2 : ℝ)| * 1 := by
          rw [mul_assoc]; exact Qb b20 (Qp _)
        linarith only [h1, h2, h3]
      have a74 : (sa.c0 : ℝ) ≤ (sa.c0 : ℝ) + (sa.c1 : ℝ) * u0 := by linarith only [show (0 : ℝ) ≤ (sa.c1 : ℝ) * u0 by positivity]
      have mq : |(k0 : ℝ) + (k1 : ℝ) * u0 + (k2 : ℝ) * u0 ^ 2| * (st.q0 : ℝ) ^ 2 ≤
          (3 * (18 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0))) * (st.q0 : ℝ) ^ 2 := by
        have t2 := Qa bg hw.le
        have p6 : 3 * (sa.c0 : ℝ) * (st.q0 : ℝ) ^ 2 * 18 ≤ (3 * (18 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0))) * (st.q0 : ℝ) ^ 2 := by
          have := Qa a74 (show 0 ≤ 54 * (st.q0 : ℝ) ^ 2 by positivity)
          linarith only [this]
        linarith only [t2, b3, sj, p6]
      exact Z3 mq hw
  refine ⟨sr, p2Alpha_nonneg sa st.ya ea, sl, vi, ?_⟩
  rcases si with f0 | k4
  · left
    by_cases h0 : sa.c0 = 0
    · rw [g5.1 h0]
      have f7 : (0 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast f0.2.1
      have z7 : (0 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast f0.2.2
      have kl : (0 : ℝ) < (sa.c1 : ℝ) := by exact_mod_cast (show 0 < sa.c1 by rcases d7 with h | h <;> omega)
      positivity
    · rw [g5.2 h0]
      have o9 : (0 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast f0.1
      have f7 : (0 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast f0.2.1
      have z7 : (0 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast f0.2.2
      have i3 : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast (show 0 < sa.c0 by omega)
      positivity
  · right
    refine ⟨?_, λ sp b9 ↦ ?_⟩
    · by_cases h0 : sa.c0 = 0
      · rw [g5.1 h0]
        have f7 : (k1 : ℝ) ≤ 0 := by exact_mod_cast k4.2.1
        have z7 : (k2 : ℝ) ≤ 0 := by exact_mod_cast k4.2.2.1
        have kl : (0 : ℝ) < (sa.c1 : ℝ) := by exact_mod_cast (show 0 < sa.c1 by rcases d7 with h | h <;> omega)
        exact ZU (XB f7 (Qs z7 ea)) (by positivity)
      · rw [g5.2 h0]
        have o9 : (k0 : ℝ) ≤ 0 := by exact_mod_cast k4.1
        have f7 : (k1 : ℝ) ≤ 0 := by exact_mod_cast k4.2.1
        have z7 : (k2 : ℝ) ≤ 0 := by exact_mod_cast k4.2.2.1
        have i3 : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast (show 0 < sa.c0 by omega)
        exact ZU
          (XB         (XB         o9 (Qs                             f7 ea))
            (Qs z7 (sq_nonneg u0))) (by positivity)
    · have b32    := g3.neg_filter   k4   sp b9
      set alphaNum := if sa.c0 == 0 then st.ya.c1 else st.ya.c0 * st.q0 + st.ya.c1
      set alphaDen := if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1
      have vd : (0 : ℝ) < (alphaDen : ℝ) := by
        dsimp only [alphaDen]; split_ifs with h0
        · simp only [Qm] at h0; exact_mod_cast (by rcases d7 with h | h <;> omega : 0 < sa.c1)
        · simp only [Qm] at h0
          have i3 : 0 < sa.c0 := by rcases d7 with h | h <;> omega
          have v4 : 0 < st.q0 := e6.q0_pos
          exact_mod_cast (show 0 < sa.c0 * st.q0 + sa.c1 by nlinarith only [i3, v4])
      have kp : p2Alpha sa st.ya u0 * mAnyR (nxtT st sp) ≤
          ((alphaNum : ℝ) / (alphaDen : ℝ)) * ((mAnyNum (nxtT st sp) : ℝ) / 315) :=
        Qa bd (by unfold mAnyR; positivity)
      rcases b32 with bo | ⟨wq, hle4⟩ | ⟨c97, kl, d90, h32⟩
      · left
        have h1 : ((alphaNum : ℝ) / (alphaDen : ℝ)) * ((mAnyNum (nxtT st sp) : ℝ) / 315) < 198 / 100 := by
          rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
          have : ((alphaNum * mAnyNum (nxtT st sp) * 100 : ℕ) : ℝ) < ((198 * alphaDen * 315 : ℕ) : ℝ) := by
            exact_mod_cast bo
          push_cast at this; linarith
        exact QI kp h1
      · right; left; refine ⟨wq, Qc kp ?_⟩
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
        have : ((alphaNum * mAnyNum (nxtT st sp) : ℕ) : ℝ) ≤ ((4 * alphaDen * 315 : ℕ) : ℝ) := by
          exact_mod_cast hle4
        push_cast at this; linarith
      · right; right; refine ⟨c97, ?_⟩
        have i3 : sa.c0 ≠ 0 := by rcases d7 with h | h <;> omega
        unfold p2Alpha; rw [if_neg (by simp [i3]), kl, d90]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have g68 : 3 * (st.ya.c0 : ℝ) = 2 * (sa.c0 : ℝ) := by exact_mod_cast h32
        have g25 : (sa.c0 : ℝ) ≠ 0 := by exact_mod_cast i3
        field_simp; linarith
noncomputable def nxtRP2 {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (c6 : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) (J : ℕ) : ℕ :=
  WellFounded.min Nat.lt_wfRel.wf { j | J ≤ j ∧ isRegP2 orb a4 a0 a5 ε j }
    (exInfRP2 orb a4 a0 a5 hε a6 c6 b0 J)
lemma nxtRP2Sp {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (c6 : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) (J : ℕ) :
    let e := nxtRP2 orb a4 a0 a5 hε a6 c6 b0 J
    J ≤ e ∧ isRegP2 orb a4 a0 a5 ε e ∧
    ∀ j, J ≤ j → j < e → ¬ isRegP2 orb a4 a0 a5 ε j := by
  have m8 := Zb Nat.lt_wfRel.wf { j | J ≤ j ∧ isRegP2 orb a4 a0 a5 ε j }
    (exInfRP2 orb a4 a0 a5 hε a6 c6 b0 J)
  refine ⟨m8.1, m8.2, λ j hj d0 e10 ↦ ?_⟩
  exact QS Nat.lt_wfRel.wf { j | J ≤ j ∧ isRegP2 orb a4 a0 a5 ε j }
    (show j ∈ { j | J ≤ j ∧ isRegP2 orb a4 a0 a5 ε j } from ⟨hj, e10⟩) d0
noncomputable def regP2Seq {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (c6 : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) : ℕ → ℕ
  | 0 => nxtRP2 orb a4 a0 a5 hε a6 c6 b0 0
  | k + 1 => nxtRP2 orb a4 a0 a5 hε a6 c6 b0
      (regP2Seq orb a4 a0 a5 hε a6 c6 b0 k + 1)
private noncomputable abbrev epR {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁) (a5 : NoU0Sm a b K0 N₁) (ε : ℝ) (j : ℕ) :=
  exSym a b K0 N₁ (epNd orb a4 a0 a5 ε j) (epIdx orb a4 a0 a5 j)
    (nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j))
private lemma neNilLen {α : Type*} {l : List α} {n : ℕ}
    (e39 : l.length = n) (f0 : 1 ≤ n) : l.isEmpty = false := by
  cases l with
  | nil => simp at e39; omega
  | cons _ _ => rfl
private lemma mAnyR_nonneg (s : TNode) : 0 ≤ mAnyR s :=
  ZJ (Qe _) (by norm_num)
private lemma ep_next_terms {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁) (j : ℕ) :
    let ep := epIdx orb a4 a0 a5
    let d := nxtIb orb a4 a0 a5 (ep j)
    term a b (N₁ + ep (j + 1)) = term a b (N₁ + ep j + d + 1) ∧
    term a b (N₁ + ep (j + 1) + 1) = term a b (N₁ + ep j + d + 2) := by
  have b9 := epSp orb a4 a0 a5 j
  refine ⟨?_, ?_⟩
  · rw [b9.2.2.2.1]; congr 1; omega
  · rw [b9.2.2.2.1]; congr 1; omega
private lemma regP2C0 {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (a7 : 0 < ε) (n7 : ε ≤ 1 / 1000000)
    (c6 : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 m₀ m₁ : ℕ} (x3 : j0 < j1)
    (r5 : isRegP2 orb a4 a0 a5 ε j0)
    (cu : isRegP2 orb a4 a0 a5 ε j1)
    (w9 : ∀ j, j0 < j → j < j1 → ¬ isRegP2 orb a4 a0 a5 ε j)
    (go     : ∀ a_idx b_idx, j0 < a_idx → a_idx ≤ b_idx → b_idx ≤ j1 →
      lyapFun ε (epNd orb a4 a0 a5 ε b_idx) (term a b (N₁ + epIdx orb a4 a0 a5 b_idx))
        (term a b (N₁ + epIdx orb a4 a0 a5 b_idx + 1)) ≤
      (99 / 100 : ℝ) ^ (b_idx - a_idx) *
      lyapFun ε (epNd orb a4 a0 a5 ε a_idx) (term a b (N₁ + epIdx orb a4 a0 a5 a_idx))
        (term a b (N₁ + epIdx orb a4 a0 a5 a_idx + 1)))
    (ab      : ∀ a_idx b_idx, j0 < a_idx → a_idx ≤ b_idx → b_idx ≤ j1 →
      lyapFun ε (epNd orb a4 a0 a5 ε b_idx) (term a b (N₁ + epIdx orb a4 a0 a5 b_idx))
        (term a b (N₁ + epIdx orb a4 a0 a5 b_idx + 1)) ≤
      lyapFun ε (epNd orb a4 a0 a5 ε a_idx) (term a b (N₁ + epIdx orb a4 a0 a5 a_idx))
        (term a b (N₁ + epIdx orb a4 a0 a5 a_idx + 1)))
    (t6         : lyapFun ε (epNd orb a4  a0  a5  ε (j0 + 1))
      (term a b (N₁ + epIdx orb a4 a0 a5 (j0 + 1)))
      (term a b (N₁ + epIdx orb a4 a0 a5 (j0 + 1) + 1)) ≤ 210 * ((2 ^ m₀ : ℕ) : ℝ))
    (g7            : ((2 ^ m₁ : ℕ) : ℝ) ≤ (1 / 2 : ℝ) *
      lyapFun ε (epNd orb a4 a0 a5 ε j1)
        (term a b (N₁ + epIdx orb a4 a0 a5 j1))
        (term a b (N₁ + epIdx orb a4 a0 a5 j1 + 1)))
    (j5 : ∀ j, j0 < j → j ≤ j1 → (term a b (N₁ + epIdx orb a4 a0 a5 j) : ℝ) ≤ 21 * ((2 ^ m₀ : ℕ) : ℝ))
    (bz     : 800 ≤ j1 - (j0 + 1) ∨
      (∃ j, j0 + 1 ≤ j ∧ j < j1 ∧
        (ε * (term a b (N₁ + epIdx orb a4 a0 a5 j) : ℝ) < (term a b (N₁ + epIdx orb a4 a0 a5 j + 1) : ℝ) ∨
         nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j) = 0 ∨
         (epR orb a4 a0 a5 ε j).1.p2Data.isSome = true))) :
    ((2 ^ m₁ : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by
  have a6 : ε ≤ 1 / 1000 := Qc n7 (by norm_num)
  set ep := epIdx orb a4 a0 a5
  set nd := epNd orb a4 a0 a5 ε
  set Y : ℕ → ℕ := λ j ↦ term a b (N₁ + ep j)
  set Z : ℕ → ℕ := λ j ↦ term a b (N₁ + ep j + 1)
  set L : ℕ → ℝ := λ j ↦ lyapFun ε (nd j) (Y j) (Z j)
  set D : ℕ → ℕ := λ j ↦ nxtIb orb a4 a0 a5 (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := λ j ↦ exSym a b K0 N₁ (nd j) (ep j) (D j)
  have u5 : (0 : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ) := by positivity
  rcases bz with c72 | ⟨j, e42, b77, e55⟩
  · have d6 := go (j0 + 1) j1 (by omega) (by omega) (Qr j1)
    have zh : (99 / 100 : ℝ) ^ (j1 - (j0 + 1)) ≤ (99 / 100 : ℝ) ^ 800 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) c72
    have h99 := pow_99_100_800_le
    have jr : 0 ≤ L (j0 + 1) := Qc (by positivity) (tenMaxLy (by linarith only [a6]) _ _ _)
    have h1 : (99 / 100 : ℝ) ^ (j1 - (j0 + 1)) * L (j0 + 1) ≤ (1 / 2000 : ℝ) * (210 * ((2 ^ m₀ : ℕ) : ℝ)) :=
      Qh (Qc zh h99) t6 jr (by norm_num)
    linarith only [g7, d6, h1, u5]
  · by_cases my   : ∃ i, j0 + 1 ≤ i ∧ i < j1 ∧ ε * (Y i : ℝ) < (Z i : ℝ)
    · let S_col : Set ℕ := { i | j0 + 1 ≤ i ∧ i < j1 ∧ ε * (Y i : ℝ) < (Z i : ℝ) }
      let i0 := WellFounded.min Nat.lt_wfRel.wf S_col my
      have hi0 : j0 + 1 ≤ i0 ∧ i0 < j1 ∧ ε * (Y i0 : ℝ) < (Z i0 : ℝ) :=
        Zb Nat.lt_wfRel.wf S_col my
      have f50 : j0 + 1 < i0 := by
        have s4 := ep_next_terms orb a4 a0 a5 j0
        have o8 : (Z (j0 + 1) : ℝ) ≤ ε * (Y (j0 + 1) : ℝ) := by
          dsimp only [Y, Z]; rw [s4.1, s4.2]; exact r5.2.1
        by_contra d1; have : i0 = j0 + 1 := by omega
        rw [this] at hi0; linarith only [o8, hi0.2.2]
      have qx : (Z (i0 - 1) : ℝ) ≤ ε * (Y (i0 - 1) : ℝ) := by
        by_contra n0; push Not at n0
        exact QS Nat.lt_wfRel.wf S_col
          (show i0 - 1 ∈ S_col from ⟨by omega, by omega, n0⟩) (show i0 - 1 < i0 by omega)
      have gb := epGlobBd orb a4 a0 a5 a7 a6 b0 (i0 - 1)
      have vp : (0 : ℝ) ≤ (Y (i0 - 1) : ℝ) := Qe _
      have d47 : max (Y (i0 - 1) : ℝ) (Z (i0 - 1) : ℝ) = (Y (i0 - 1) : ℝ) :=
        ZV (Qc qx (by nlinarith only [a6, vp]))
      have zj    : (Z i0 : ℝ) ≤ (52 / 3 : ℝ) * ε / 10 ^ 8 * (Y (i0 - 1) : ℝ) := by
        have h1 := gb.2.1
        have s4 := ep_next_terms orb a4 a0 a5 (i0 - 1)
        have e60 : Z i0 = term a b (N₁ + ep (i0 - 1) + D (i0 - 1) + 2) := by
          rw [show i0 = (i0 - 1) + 1 by omega]; exact s4.2
        rw [e60]
        rw [d47] at h1
        have e69 : (0 : ℝ) < (K0 : ℝ) := by exact_mod_cast (show 0 < K0 by omega)
        have h2 : (52 / 3 : ℝ) * (Y (i0 - 1) : ℝ) / (K0 : ℝ) ≤
            (52 / 3 : ℝ) * (Y (i0 - 1) : ℝ) / ((10 ^ 8 : ℝ) / ε) :=
          Xc (by positivity) (by positivity) c6
        have h3 : (52 / 3 : ℝ) * (Y (i0 - 1) : ℝ) / ((10 ^ 8 : ℝ) / ε) =
            (52 / 3 : ℝ) * ε / 10 ^ 8 * (Y (i0 - 1) : ℝ) := by field_simp
        exact Qc h1 (h3 ▸ h2)
      have d36 : (Y i0 : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y (i0 - 1) : ℝ) := by
        have : ε * (Y i0 : ℝ) ≤ ε * ((52 / 3 : ℝ) / 10 ^ 8 * (Y (i0 - 1) : ℝ)) := by linarith only [hi0.2.2, zj]
        exact Z9 this a7
      have d49 : L i0 ≤ 1750 * ((52 / 3 : ℝ) / 10 ^ 8 * (Y (i0 - 1) : ℝ)) := by
        dsimp only [L]; unfold lyapFun; rw [if_neg (not_le.2 hi0.2.2)]
        have c60 : (Z i0 : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y (i0 - 1) : ℝ) := by
          have h1 : ε ≤ 1 := by linarith only [a6]
          have hm := Qa (Qb h1 (by norm_num : (0 : ℝ) ≤ 52 / 3 / 10 ^ 8)) vp
          linarith only [zj, hm]
        have hmx : max (Y i0 : ℝ) (Z i0 : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y (i0 - 1) : ℝ) := Zx d36 c60
        linarith only [hmx]
      have c17 := j5 (i0 - 1) (by omega) (by omega)
      have hLm := ab i0 j1 (by omega) (by omega) (Qr j1)
      linarith only [g7, hLm, d49, c17, u5]
    · push Not at my
      have cy : (Z j : ℝ) ≤ ε * (Y j : ℝ) := my j e42 b77
      have ew : (Z (j + 1) : ℝ) ≤ ε * (Y (j + 1) : ℝ) := by
        by_cases b2 : j + 1 = j1
        · rw [b2]; exact cu.1
        · exact my (j + 1) (by omega) (by omega)
      have hYj := j5 j (by omega) (by omega)
      have vq : (0 : ℝ) ≤ (Y j : ℝ) := Qe _
      have vm : (0 : ℝ) ≤ (Z j : ℝ) := Qe _
      have hLm := ab (j + 1) j1 (by omega) (by omega) (Qr j1)
      have hV : (lyapV (nd (j + 1)) : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds _).2
      rcases e55 with yp | hd0 | ku
      · linarith only [cy, yp]
      · have s4 := ep_next_terms orb a4 a0 a5 j
        have j8 : Y (j + 1) = Z j := by dsimp only [Y, Z]; rw [s4.1, hd0]
        have il : (Z j : ℝ) ≤ (1 / 1000000 : ℝ) * (Y j : ℝ) :=
          Qc cy (Qa n7 vq)
        have hL1 : L (j + 1) ≤ 70 * ((1 / 1000000 : ℝ) * (Y j : ℝ)) := by
          dsimp only [L]; unfold lyapFun; rw [if_pos ew, j8]
          exact Qh hV il vm (by norm_num)
        linarith only [g7, hLm, hL1, hYj, u5]
      · cases xc : (R j).1.p2Data with
        | none => rw [xc] at ku; cases ku
        | some ps =>
          rcases ps with ⟨saj, sbj⟩
          have a53 := w9 j (by omega) b77
          have s4 := ep_next_terms orb a4 a0 a5 j
          have kj : 1000000 * (saj.evalR (R j).2.1 (R j).2.2 * (Y j : ℝ) +
              sbj.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ)) < (Y j : ℝ) := by
            by_contra br; push Not at br
            refine a53 ⟨cy, ?_, saj, sbj, xc, br⟩
            rw [← s4.1, ← s4.2]; exact ew
          have kf := epNdSp orb a4 a0 a5 a7 a6 b0 j
          have b31 := epSp orb a4 a0 a5 j
          have w7 := exSnd orb a4 a0 a5 a7 a6 kf.1 kf.2.1
            kf.2.2 b31.2.2.2.2.1 b31.2.2.2.2.2.2
          have a80 : (Y (j + 1) : ℝ) = (R j).1.ya.evalR (R j).2.1 (R j).2.2 * (Y j : ℝ) +
              (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
            dsimp only [Y]; rw [s4.1]; exact w7.y_eq
          have rq := p2_node_decomp (chkTrNd w7.tree_ok) xc w7.u0_nonneg w7.u0_le a80 rfl
          have q4 : (Y (j + 1) : ℝ) ≤ 2 * (saj.evalR (R j).2.1 (R j).2.2 * (Y j : ℝ) +
              sbj.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ)) + 3 * (Z j : ℝ) := by
            have hb := (Za.1 rq.2.2.2.1).2
            have e65 : 0 ≤ saj.evalR (R j).2.1 (R j).2.2 * (Y j : ℝ) + sbj.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
              have := saj.evalR_nonneg w7.u0_nonneg w7.u1_nonneg
              have := sbj.evalR_nonneg w7.u0_nonneg w7.u1_nonneg
              positivity
            have h1 := Qa rq.2.2.1 e65
            have h2 := Qa hb vm
            linarith only [rq.1, h1, h2]
          have il : (Z j : ℝ) ≤ (1 / 1000000 : ℝ) * (Y j : ℝ) :=
            Qc cy (Qa n7 vq)
          have o5 : (Y (j + 1) : ℝ) ≤ 5 / 1000000 * (Y j : ℝ) := by
            linarith only [q4, kj, il]
          have hL1 : L (j + 1) ≤ 70 * (5 / 1000000 * (Y j : ℝ)) := by
            dsimp only [L]; unfold lyapFun; rw [if_pos ew]
            exact Qh hV o5 (Qe _) (by norm_num)
          linarith only [g7, hLm, hL1, hYj, u5]
private lemma regP2ChS {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (a7 : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) (j : ℕ)
    (ub : (term a b (N₁ + epIdx orb a4 a0 a5 j + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb a4 a0 a5 j) : ℝ))
    (hy : (term a b (N₁ + epIdx orb a4 a0 a5 (j + 1) + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb a4 a0 a5 (j + 1)) : ℝ))
    (ro : 1 ≤ nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j))
    (xf : (epR orb a4 a0 a5 ε j).1.p2Data = none) :
    let ep := epIdx orb a4 a0 a5
    let nd := epNd orb a4 a0 a5 ε
    let D := nxtIb orb a4 a0 a5 (ep j)
    let R := exSym a b K0 N₁ (nd j) (ep j) D
    nd (j + 1) = nxtT R.1 (orbA a b K0 N₁ (ep j + D + 1)) ∧
    orbA a b K0 N₁ (ep j + D + 1) ∈ ibEdges R.1.cur ∧
    (lyapV (nd (j + 1)) : ℝ) * R.1.ya.evalR R.2.1 R.2.2 ≤ (lyapV (nd j) : ℝ) ∧
    R.1.yb.evalR R.2.1 R.2.2 ≤ 27 / 5 ∧
    R.1.ya.evalR R.2.1 R.2.2 * mAnyR (nd (j + 1)) ≤ mAnyR (nd j) ∧
    isS12 (nd (j + 1)) = false := by
  have t1 := orbit_track orb a4 a0 a5
  set ep := epIdx orb a4 a0 a5
  set nd := epNd orb a4 a0 a5 ε
  set D := nxtIb orb a4 a0 a5 (ep j)
  set R := exSym a b K0 N₁ (nd j) (ep j) D
  have b1 := epNdSp orb a4 a0 a5 a7 a6 b0 j
  have b9 := epSp orb a4 a0 a5 j
  have a9 := exSnd orb a4 a0 a5 a7 a6 b1.1 b1.2.1
    b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
  have s4 := ep_next_terms orb a4 a0 a5 j
  have xi : (term a b (N₁ + ep j + D + 2) : ℝ) ≤ ε * (term a b (N₁ + ep j + D + 1) : ℝ) := by
    rw [← s4.1, ← s4.2]; exact hy
  have i6 := efCpSnd orb a4 a0 a5 a7 a6 b1.1 b1.2.1
    ub b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
  set eq0 := (effCaps (nd j) R.1).1
  set eq1 := (effCaps (nd j) R.1).2
  have u3 : orbA a b K0 N₁ (ep j + D + 1) ∈ ibEdges R.1.cur := by
    rw [a9.cur_eq]; exact (t1 (ep j + D)).2.2.1 b9.2.2.2.2.2.1
  have rf : nd (j + 1) = nxtT R.1 (orbA a b K0 N₁ (ep j + D + 1)) := by
    dsimp [nd, epNd, nxtT]; rw [Qz xi, Qz ub]
  have e6 := chkNdSp (chkTrNd a9.tree_ok)
  have e20 : R.1.path.isEmpty = false :=
    neNilLen a9.path_len ro
  have c06 := e6.nonP2 xf e20
  have cp := c06.edge (orbA a b K0 N₁ (ep j + D + 1)) u3
  rw [← rf] at cp
  have j6 : R.1.ya.evalR R.2.1 R.2.2 ≤ (R.1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
    R.1.ya.evalR_le_cap i6.1 i6.2.1 a9.u0_nonneg i6.2.2.1 a9.u1_nonneg i6.2.2.2
  have w4 : R.1.yb.evalR R.2.1 R.2.2 ≤ (R.1.yb.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
    R.1.yb.evalR_le_cap i6.1 i6.2.1 a9.u0_nonneg i6.2.2.1 a9.u1_nonneg i6.2.2.2
  have f9 : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) := by have := i6.1; have := i6.2.1; positivity
  refine ⟨rf, u3, ?_, ?_, ?_, cp.2.2.1⟩
  · have zx : (((1000 * R.1.ya.evalCapNum eq0 eq1 + R.1.yb.evalCapNum eq0 eq1) * lyapV (nd (j + 1)) * 100 : ℕ) : ℝ) ≤
        ((99 * lyapV (nd j) * 1000 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast cp.1
    push_cast at zx
    have c93 : (0 : ℝ) ≤ (R.1.yb.evalCapNum eq0 eq1 : ℝ) * (lyapV (nd (j + 1)) : ℝ) := by positivity
    have c92 : (0 : ℝ) ≤ (lyapV (nd j) : ℝ) * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by positivity
    have h1 : (R.1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * (lyapV (nd (j + 1)) : ℝ) ≤ (lyapV (nd j) : ℝ) := by
      rw [XA, div_le_iff₀ f9]; linarith only [zx, c93, c92]
    have h2 := Qb j6 (Qe (α := ℝ) (lyapV (nd (j + 1))))
    linarith only [h1, h2]
  · have zk : ((R.1.yb.evalCapNum eq0 eq1 * 5 : ℕ) : ℝ) ≤ ((27 * 18 * eq0 * eq1 : ℕ) : ℝ) := by
      exact_mod_cast c06.yb_le
    push_cast at zk
    have h1 : (R.1.yb.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) ≤ 27 / 5 := by
      rw [div_le_iff₀ f9]; linarith only [zk]
    exact Qc w4 h1
  · have c24 : ((R.1.ya.evalCapNum eq0 eq1 * mAnyNum (nd (j + 1)) : ℕ) : ℝ) ≤
        ((mAnyNum (nd j) * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast cp.2.1
    push_cast at c24
    have h1 : (R.1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * mAnyR (nd (j + 1)) ≤ mAnyR (nd j) := by
      unfold mAnyR; rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      linarith only [c24]
    exact Qc (Qa j6 (by unfold mAnyR; positivity)) h1
private lemma regP2ChP {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (a7 : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 m₀ m₁ : ℕ} {sa0 sb0 sa1 sb1 : Poly2} (x3 : j0 < j1)
    (co : j1 - (j0 + 1) < 800)
    (qr : (term a b (N₁ + epIdx orb a4 a0 a5 j1 + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb a4 a0 a5 j1) : ℝ))
    (d3        : ∀ j, j0 + 1 ≤ j → j < j1 →
      (term a b (N₁ + epIdx orb a4 a0 a5 j + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb a4 a0 a5 j) : ℝ))
    (j5 : ∀ j, j0 < j → j ≤ j1 → (term a b (N₁ + epIdx orb a4 a0 a5 j) : ℝ) ≤ 21 * ((2 ^ m₀ : ℕ) : ℝ))
    (z8 : (term a b (N₁ + epIdx orb a4 a0 a5 j0 + 1) : ℝ) ≤ 1000000 * ε * ((2 ^ m₀ : ℕ) : ℝ))
    (fa       : (term a b (N₁ + epIdx orb a4  a0  a5  (j0 + 1)) : ℝ) =
      p2Alpha sa0 (epR orb a4 a0 a5 ε j0).1.ya
        (epR orb a4 a0 a5 ε j0).2.1 * ((2 ^ m₀ : ℕ) : ℝ) +
      p2Beta sa0 sb0 (epR orb a4 a0 a5 ε j0).1.ya
        (epR orb a4 a0 a5 ε j0).1.yb
        (epR orb a4 a0 a5 ε j0).2.1 *
        (term a b (N₁ + epIdx orb a4 a0 a5 j0 + 1) : ℝ))
    (rr         : |p2Beta sa0 sb0
      (epR orb a4 a0 a5 ε j0).1.ya
      (epR orb a4 a0 a5 ε j0).1.yb
      (epR orb a4 a0 a5 ε j0).2.1| ≤ 3)
    (v6     : ((2 ^ m₁ : ℕ) : ℝ) =
      sa1.evalR (epR orb a4 a0 a5 ε j1).2.1
        (epR orb a4 a0 a5 ε j1).2.2 *
        (term a b (N₁ + epIdx orb a4 a0 a5 j1) : ℝ) +
      sb1.evalR (epR orb a4 a0 a5 ε j1).2.1
        (epR orb a4 a0 a5 ε j1).2.2 *
        (term a b (N₁ + epIdx orb a4 a0 a5 j1 + 1) : ℝ))
    (al       : sa1.evalR (epR orb a4  a0  a5  ε j1).2.1
      (epR orb a4 a0 a5 ε j1).2.2 ≤ 4)
    (ak       : sb1.evalR (epR orb a4  a0  a5  ε j1).2.1
      (epR orb a4 a0 a5 ε j1).2.2 ≤ 7)
    (qm         : ∀ r < j1 - (j0 + 1),
      let j := j0 + 1 + r
      let R := epR orb a4 a0 a5 ε j
      (lyapV (epNd orb a4 a0 a5 ε (j + 1)) : ℝ) * R.1.ya.evalR R.2.1 R.2.2 ≤
        (lyapV (epNd orb a4 a0 a5 ε j) : ℝ) ∧
      R.1.yb.evalR R.2.1 R.2.2 ≤ 27 / 5) :
    let ep := epIdx orb a4 a0 a5
    let nd := epNd orb a4 a0 a5 ε
    let R := λ j ↦ exSym a b K0 N₁ (nd j) (ep j) (nxtIb orb a4 a0 a5 (ep j))
    let t := j1 - (j0 + 1)
    let wProd := p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
      (∏ i ∈ Finset.range t, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)
    |((2 ^ m₁ : ℕ) : ℝ) - (wProd * sa1.evalR (R j1).2.1 (R j1).2.2) * ((2 ^ m₀ : ℕ) : ℝ)| ≤
      10 ^ 8 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
  set ep := epIdx orb a4 a0 a5
  set nd := epNd orb a4 a0 a5 ε
  set Y : ℕ → ℕ := λ j ↦ term a b (N₁ + ep j)
  set Z : ℕ → ℕ := λ j ↦ term a b (N₁ + ep j + 1)
  set D : ℕ → ℕ := λ j ↦ nxtIb orb a4 a0 a5 (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := λ j ↦ exSym a b K0 N₁ (nd j) (ep j) (D j)
  set t := j1 - (j0 + 1)
  let wStep : ℕ → ℝ := λ r ↦ (R (j0 + 1 + r)).1.ya.evalR (R (j0 + 1 + r)).2.1 (R (j0 + 1 + r)).2.2
  let wProd : ℕ → ℝ := λ r ↦ p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range r, wStep i)
  have u5 : (0 : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ) := by positivity
  have dx : 0 ≤ ε * ((2 ^ m₀ : ℕ) : ℝ) := Qt a7.le u5
  have d53   : ∀ r ≤ t,
      (lyapV (nd (j0 + 1 + r)) : ℝ) * |(Y (j0 + 1 + r) : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)| ≤
        (210000000 + (r : ℝ) * 8820) * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, wProd, Finset.range_zero,
        Finset.prod_empty, ZG]
      have gg : (Y (j0 + 1) : ℝ) - p2Alpha sa0 (R j0).1.ya (R j0).2.1 * ((2 ^ m₀ : ℕ) : ℝ) =
          p2Beta sa0 sb0 (R j0).1.ya (R j0).1.yb (R j0).2.1 * (Z j0 : ℝ) := by linarith only [fa]
      rw [gg, abs_mul, Q2 (Qe (α := ℝ) (Z j0))]
      have hV : (lyapV (nd (j0 + 1)) : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds _).2
      have h1 : |p2Beta sa0 sb0 (R j0).1.ya (R j0).1.yb (R j0).2.1| * (Z j0 : ℝ) ≤
          3 * (1000000 * ε * ((2 ^ m₀ : ℕ) : ℝ)) :=
        Qh rr z8 (Qe _) (by norm_num)
      have h2 := Qh hV h1 (Qt (Qp _) (Qe _)) (by norm_num)
      linarith only [h2]
    | succ r ih =>
      have b6 := ih (by omega)
      set j := j0 + 1 + r
      have b9 := epSp orb a4 a0 a5 j
      have b1 := epNdSp orb a4 a0 a5 a7 a6 b0 j
      have a9 := exSnd orb a4 a0 a5 a7 a6 b1.1 b1.2.1
        b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
      have o0 := qm r (by omega)
      have d8 : wProd (r + 1) = wProd r * wStep r := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      have s4 := ep_next_terms orb a4 a0 a5 j
      have ng : (Y (j + 1) : ℝ) = wStep r * (Y j : ℝ) +
          (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
        dsimp only [Y]; rw [s4.1]; exact a9.y_eq
      have e4 : (Y (j + 1) : ℝ) - wProd (r + 1) * ((2 ^ m₀ : ℕ) : ℝ) =
          wStep r * ((Y j : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)) +
          (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
        rw [ng, d8]; ring
      have s2 : 0 ≤ wStep r := (R j).1.ya.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
      have y9 := (R j).1.yb.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
      have bg   : |(Y (j + 1) : ℝ) - wProd (r + 1) * ((2 ^ m₀ : ℕ) : ℝ)| ≤
          wStep r * |(Y j : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)| +
          (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
        rw [e4]
        have h1 := Z5 (wStep r * ((Y j : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)))
          ((R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ))
        rw [abs_mul, Q2 s2,
            Q2 (Qt y9 (Qe _))] at h1
        exact h1
      have hV1 : (lyapV (nd (j + 1)) : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds _).2
      have hZj : (Z j : ℝ) ≤ 21 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
        have h1 := d3 j (by omega) (by omega)
        have h2 := Qb (j5 j (by omega) (by omega)) a7.le
        linarith only [h1, h2]
      have b25    : (lyapV (nd (j + 1)) : ℝ) * ((R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ)) ≤
          8820 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
        have h1 : (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) ≤ (27 / 5 : ℝ) * (21 * ε * ((2 ^ m₀ : ℕ) : ℝ)) :=
          Qh o0.2 hZj (Qe _) (by norm_num)
        have h2 : (lyapV (nd (j + 1)) : ℝ) * ((R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ)) ≤
            70 * ((27 / 5 : ℝ) * (21 * ε * ((2 ^ m₀ : ℕ) : ℝ))) :=
          Qh hV1 h1 (Qt y9 (Qe _)) (by norm_num)
        linarith only [h2, dx]
      have b26 : (lyapV (nd (j + 1)) : ℝ) * (wStep r * |(Y j : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)|) ≤
          (lyapV (nd j) : ℝ) * |(Y j : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)| := by
        rw [← mul_assoc]
        exact Qa o0.1 (Qp _)
      have b3 := Qb bg (Qe (α := ℝ) (lyapV (nd (j + 1))))
      rw [mul_add] at b3
      rw [show j0 + 1 + (r + 1) = j + 1 by omega, Nat.cast_add, QU]
      have e08 : (210000000 + ((r : ℝ) + 1) * 8820) * ε * ((2 ^ m₀ : ℕ) : ℝ) =
          (210000000 + (r : ℝ) * 8820) * ε * ((2 ^ m₀ : ℕ) : ℝ) + 8820 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by ring
      linarith only [b3, b26, b25, b6, e08]
  have hEt := d53 t (Qr t)
  rw [show j0 + 1 + t = j1 by omega] at hEt
  have e63 : (10 : ℝ) ≤ (lyapV (nd j1) : ℝ) := by exact_mod_cast (lyapV_bounds _).1
  have e01 : (t : ℝ) ≤ 800 := by exact_mod_cast (QW co)
  have yr       : |(Y j1 : ℝ) - wProd t * ((2 ^ m₀ : ℕ) : ℝ)| ≤ 22000000 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
    have h1 : 10 * |(Y j1 : ℝ) - wProd t * ((2 ^ m₀ : ℕ) : ℝ)| ≤
        (lyapV (nd j1) : ℝ) * |(Y j1 : ℝ) - wProd t * ((2 ^ m₀ : ℕ) : ℝ)| :=
      Qa e63 (Qp _)
    have h2 : (210000000 + (t : ℝ) * 8820) * (ε * ((2 ^ m₀ : ℕ) : ℝ)) ≤ 220000000 * (ε * ((2 ^ m₀ : ℕ) : ℝ)) :=
      Qa (by linarith only [e01]) dx
    linarith only [h1, hEt, h2]
  have d2 := epNdSp orb a4 a0 a5 a7 a6 b0 j1
  have i2 := epSp orb a4 a0 a5 j1
  have b8 := exSnd orb a4 a0 a5 a7 a6 d2.1 d2.2.1
    d2.2.2 i2.2.2.2.2.1 i2.2.2.2.2.2.2
  have yk : ((2 ^ m₁ : ℕ) : ℝ) - (wProd t * sa1.evalR (R j1).2.1 (R j1).2.2) * ((2 ^ m₀ : ℕ) : ℝ) =
      sa1.evalR (R j1).2.1 (R j1).2.2 * ((Y j1 : ℝ) - wProd t * ((2 ^ m₀ : ℕ) : ℝ)) +
      sb1.evalR (R j1).2.1 (R j1).2.2 * (Z j1 : ℝ) := by
    rw [v6]; ring
  dsimp only
  rw [yk]
  have hl := sa1.evalR_nonneg b8.u0_nonneg b8.u1_nonneg
  have a36 := sb1.evalR_nonneg b8.u0_nonneg b8.u1_nonneg
  have bg := Z5 (sa1.evalR (R j1).2.1 (R j1).2.2 * ((Y j1 : ℝ) - wProd t * ((2 ^ m₀ : ℕ) : ℝ)))
    (sb1.evalR (R j1).2.1 (R j1).2.2 * (Z j1 : ℝ))
  rw [abs_mul, Q2 hl, abs_mul, Q2 a36, Q2 (Qe (α := ℝ) (Z j1))] at bg
  have c14 : (Z j1 : ℝ) ≤ 21 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
    have h2 := Qb (j5 j1 (by omega) (Qr j1)) a7.le
    linarith only [qr, h2]
  have t2 := Qh al yr (Qp _) (by norm_num)
  have p6 := Qh ak c14 (Qe _) (by norm_num)
  linarith only [bg, t2, p6, dx]
private lemma regP2BrA {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {Δ₁ ε : ℝ} (t9 : 0 < Δ₁)
    (sw  : ∀ (pOut : Poly2 × Poly2) (_ : pOut ∈ p2Outs)
        (t : ℕ) (_ : t ≤ 800)
        (seq : Fin t → Poly2) (_ : ∀ i, seq i ∈ np2Yas)
        (pIn : Poly2) (_ : pIn ∈ p2Ins)
        (u0 : ℝ) (_ : u0 ∈ D_nat)
        (us : Fin t → ℝ × ℝ) (_ : ∀ i, (us i).1 ∈ D_nat ∧ (us i).2 ∈ D_nat)
        (u_end : ℝ) (_ : u_end ∈ D_nat)
        (ti : Fin 7),
        let M := p2Alpha pOut.1 pOut.2 u0 * (∏ i : Fin t, (seq i).evalR (us i).1 (us i).2) * pIn.evalR u_end 0
        M < dyadicTarget ti → M + Δ₁ ≤ dyadicTarget ti)
    (a7 : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (dw : 10 ^ 8 * ε ≤ min Δ₁ (1 / 100) / 2)
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 m₀ m₁ : ℕ} {sa0 sb0 sa1 sb1 : Poly2} (x3 : j0 < j1)
    (co : j1 - (j0 + 1) < 800)
    (cx : (epR orb a4 a0 a5 ε j0).1.p2Data = some (sa0, sb0))
    (m3 : (epR orb a4 a0 a5 ε j1).1.p2Data = some (sa1, sb1))
    (v6     : ((2 ^ m₁ : ℕ) : ℝ) =
      sa1.evalR (epR orb a4 a0 a5 ε j1).2.1
        (epR orb a4 a0 a5 ε j1).2.2 *
        (term a b (N₁ + epIdx orb a4 a0 a5 j1) : ℝ) +
      sb1.evalR (epR orb a4 a0 a5 ε j1).2.1
        (epR orb a4 a0 a5 ε j1).2.2 *
        (term a b (N₁ + epIdx orb a4 a0 a5 j1 + 1) : ℝ))
    (ee       : 1 ≤ sb1.evalR (epR orb a4  a0  a5  ε j1).2.1
      (epR orb a4 a0 a5 ε j1).2.2)
    (fa       : (term a b (N₁ + epIdx orb a4  a0  a5  (j0 + 1)) : ℝ) =
      p2Alpha sa0 (epR orb a4 a0 a5 ε j0).1.ya
        (epR orb a4 a0 a5 ε j0).2.1 * ((2 ^ m₀ : ℕ) : ℝ) +
      p2Beta sa0 sb0 (epR orb a4 a0 a5 ε j0).1.ya
        (epR orb a4 a0 a5 ε j0).1.yb
        (epR orb a4 a0 a5 ε j0).2.1 *
        (term a b (N₁ + epIdx orb a4 a0 a5 j0 + 1) : ℝ))
    (bj        : 0 ≤ p2Beta sa0 sb0
      (epR orb a4 a0 a5 ε j0).1.ya
      (epR orb a4 a0 a5 ε j0).1.yb
      (epR orb a4 a0 a5 ε j0).2.1)
    (nq     : (p2Alpha sa0 (epR orb a4  a0  a5  ε j0).1.ya
        (epR orb a4 a0 a5 ε j0).2.1 *
      (∏ i ∈ Finset.range (j1 - (j0 + 1)),
        (epR orb a4 a0 a5 ε (j0 + 1 + i)).1.ya.evalR
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.1
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.2) *
      sa1.evalR (epR orb a4 a0 a5 ε j1).2.1
        (epR orb a4 a0 a5 ε j1).2.2) ≤ 8)
    (fs    : |((2 ^ m₁ : ℕ) : ℝ) -
      (p2Alpha sa0 (epR orb a4 a0 a5 ε j0).1.ya
        (epR orb a4 a0 a5 ε j0).2.1 *
      (∏ i ∈ Finset.range (j1 - (j0 + 1)),
        (epR orb a4 a0 a5 ε (j0 + 1 + i)).1.ya.evalR
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.1
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.2) *
      sa1.evalR (epR orb a4 a0 a5 ε j1).2.1
        (epR orb a4 a0 a5 ε j1).2.2) * ((2 ^ m₀ : ℕ) : ℝ)| ≤
      10 ^ 8 * ε * ((2 ^ m₀ : ℕ) : ℝ)) :
    ((2 ^ m₁ : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by
  set ep := epIdx orb a4 a0 a5
  set nd := epNd orb a4 a0 a5 ε
  set Y : ℕ → ℕ := λ j ↦ term a b (N₁ + ep j)
  set Z : ℕ → ℕ := λ j ↦ term a b (N₁ + ep j + 1)
  set D : ℕ → ℕ := λ j ↦ nxtIb orb a4 a0 a5 (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := λ j ↦ exSym a b K0 N₁ (nd j) (ep j) (D j)
  set t := j1 - (j0 + 1)
  let wStep : ℕ → ℝ := λ r ↦ (R (j0 + 1 + r)).1.ya.evalR (R (j0 + 1 + r)).2.1 (R (j0 + 1 + r)).2.2
  let wProd : ℕ → ℝ := λ r ↦ p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range r, wStep i)
  let Mg : ℝ := wProd t * sa1.evalR (R j1).2.1 (R j1).2.2
  have c8 : (0 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) := by positivity
  have z3 := epNdSp orb a4 a0 a5 a7 a6 b0 j0
  have ed := epSp orb a4 a0 a5 j0
  have d2 := epNdSp orb a4 a0 a5 a7 a6 b0 j1
  have i2 := epSp orb a4 a0 a5 j1
  have b8 := exSnd orb a4 a0 a5 a7 a6 d2.1 d2.2.1
    d2.2.2 i2.2.2.2.2.1 i2.2.2.2.2.2.2
  have f2 := (chkNdSp (chkTrNd b8.tree_ok)).p2 sa1 sb1 m3
  have d37   : ∀ r ≤ t, wProd r * ((2 ^ m₀ : ℕ) : ℝ) ≤ (Y (j0 + 1 + r) : ℝ) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.add_zero, wProd, Finset.range_zero, Finset.prod_empty, ZG]
      have o1 := Qt bj (Qe (α := ℝ) (Z j0))
      linarith only [fa, o1]
    | succ r ih =>
      have b6 := ih (by omega)
      set j := j0 + 1 + r
      have b9 := epSp orb a4 a0 a5 j
      have b1 := epNdSp orb a4 a0 a5 a7 a6 b0 j
      have a9 := exSnd orb a4 a0 a5 a7 a6 b1.1 b1.2.1
        b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
      have s4 := ep_next_terms orb a4 a0 a5 j
      have ng : (Y (j + 1) : ℝ) = wStep r * (Y j : ℝ) +
          (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
        dsimp only [Y]; rw [s4.1]; exact a9.y_eq
      have d8 : wProd (r + 1) = wProd r * wStep r := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      have d93 : 0 ≤ wStep r := (R j).1.ya.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
      have y9 := (R j).1.yb.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
      rw [show j0 + 1 + (r + 1) = j + 1 by omega, d8, ng]
      have t2 := Qb b6 d93
      have p6 := Qt y9 (Qe (α := ℝ) (Z j))
      linarith only [t2, p6]
  have hh : Mg * ((2 ^ m₀ : ℕ) : ℝ) < ((2 ^ m₁ : ℕ) : ℝ) := by
    have hYt := d37 t (Qr t)
    rw [show j0 + 1 + t = j1 by omega] at hYt
    have hl := sa1.evalR_nonneg b8.u0_nonneg b8.u1_nonneg
    have pl : (0 : ℝ) < (Z j1 : ℝ) := by exact_mod_cast term_pos a b orb.ha orb.hb _
    dsimp only [Mg]; rw [v6]
    have h1 := Qb hYt hl
    have h2 : (Z j1 : ℝ) ≤ sb1.evalR (R j1).2.1 (R j1).2.2 * (Z j1 : ℝ) := by
      have := Qa ee pl.le; linarith only [this]
    linarith only [h1, h2, pl]
  by_contra a03
  push Not at a03
  have ov : (1 / 16 : ℝ) < ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) := by
    rw [lt_div_iff₀ c8]; linarith only [a03]
  have ow : ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) < 16 := by
    rw [div_lt_iff₀ c8]
    have kb := (Za.1 fs).2
    have wj : 10 ^ 8 * ε ≤ 1 / 200 := Qc dw (by linarith only [ZN Δ₁ (1 / 100 : ℝ)])
    have h1 := Qa nq c8.le
    have h2 := Qa wj c8.le
    linarith only [kb, h1, h2, c8]
  obtain ⟨ti, hti⟩ := exists_dyadicTarget_of_pow_two_ratio ov ow
  have gy : ∀ j, (R j).2.1 ∈ D_nat ∧ (R j).2.2 ∈ D_nat := λ j ↦ by
    have b1 := epNdSp orb a4 a0 a5 a7 a6 b0 j
    have b9 := epSp orb a4 a0 a5 j
    have a9 := exSnd orb a4 a0 a5 a7 a6 b1.1 b1.2.1
      b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
    have e97 : (R j).1.nv ≤ 2 := (chkNdSp (chkTrNd a9.tree_ok)).nv_le2
    have bw : (R j).1.nv = 0 ∨ (R j).1.nv = 1 ∨ (R j).1.nv = 2 := by omega
    rcases bw with h0 | h1 | h2
    · obtain ⟨m5, iv, _⟩ := a9.nv0 h0
      exact ⟨m5 ▸ zero_mem_D_nat, iv ▸ zero_mem_D_nat⟩
    · obtain ⟨iv, _, _, _, _, q, _, dk, _, m5⟩ := a9.nv1 h1
      exact ⟨m5 ▸ inv_nat_mem_D_nat dk, iv ▸ zero_mem_D_nat⟩
    · obtain ⟨q₀, q₁, _, _, qv, am, _, _, m5, iv⟩ := a9.nv2 h2
      exact ⟨m5 ▸ inv_nat_mem_D_nat qv, iv ▸ inv_nat_mem_D_nat am⟩
  have ua : (sa0, (R j0).1.ya) ∈ p2Outs := by
    unfold p2Outs; rw [Finset.mem_biUnion]
    refine ⟨(nd j0, (R j0).1), (memReach _ _).2
      ⟨(memTNs _).2 z3.1,
       exMemCol orb a4 a0 a5 z3.2.1 ed.2.2.2.2.1 ed.2.2.2.2.2.2⟩, ?_⟩
    rw [cx]; simp
  have m6 : ∀ i : Fin t, (R (j0 + 1 + i.val)).1.ya ∈ np2Yas := λ i ↦ by
    unfold np2Yas; rw [Finset.mem_image]
    have b1 := epNdSp orb a4 a0 a5 a7 a6 b0 (j0 + 1 + i.val)
    have b9 := epSp orb a4 a0 a5 (j0 + 1 + i.val)
    refine ⟨(nd (j0 + 1 + i.val), (R (j0 + 1 + i.val)).1), (memReach _ _).2
      ⟨(memTNs _).2 b1.1,
       exMemCol orb a4 a0 a5 b1.2.1 b9.2.2.2.2.1 b9.2.2.2.2.2.2⟩, rfl⟩
  have wz : sa1 ∈ p2Ins := by
    unfold p2Ins; rw [Finset.mem_biUnion]
    refine ⟨(nd j1, (R j1).1), (memReach _ _).2
      ⟨(memTNs _).2 d2.1,
       exMemCol orb a4 a0 a5 d2.2.1 i2.2.2.2.2.1 i2.2.2.2.2.2.2⟩, ?_⟩
    rw [m3]; simp
  have jd        : Mg = p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
      (∏ i : Fin t, (R (j0 + 1 + i.val)).1.ya.evalR (R (j0 + 1 + i.val)).2.1 (R (j0 + 1 + i.val)).2.2) *
      sa1.evalR (R j1).2.1 0 := by
    dsimp only [Mg, wProd]
    rw [Fin.prod_univ_eq_prod_range (λ k ↦ (R (j0 + 1 + k)).1.ya.evalR (R (j0 + 1 + k)).2.1 (R (j0 + 1 + k)).2.2) t,
        Poly2.evalR_eq_of_noU1 f2.sa_noU1 _ _ 0]
  have yx : Mg < dyadicTarget ti := by
    rw [← hti, lt_div_iff₀ c8]; exact hh
  have b82 := sw (sa0, (R j0).1.ya) ua t (QW co)
    (λ i ↦ (R (j0 + 1 + i.val)).1.ya) m6 sa1 wz
    (R j0).2.1 (gy j0).1
    (λ i ↦ ((R (j0 + 1 + i.val)).2.1, (R (j0 + 1 + i.val)).2.2)) (λ i ↦ gy (j0 + 1 + i.val))
    (R j1).2.1 (gy j1).1 ti (jd ▸ yx)
  rw [← jd, ← hti] at b82
  have kb := (Za.1 fs).2
  have c57 : 10 ^ 8 * ε ≤ Δ₁ / 2 := Qc dw (by linarith only [Xx Δ₁ (1 / 100 : ℝ)])
  have a73 : ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) ≤ Mg + 10 ^ 8 * ε := by
    rw [div_le_iff₀ c8]; linarith only [kb]
  linarith only [b82, a73, c57, t9]
private lemma regP2M2O {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (a7 : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 r : ℕ} {sa0 sa1 sb1 : Poly2} (z5 : r + 1 < j1 - (j0 + 1))
    (m3 : (epR orb a4 a0 a5 ε j1).1.p2Data = some (sa1, sb1))
    (d3        : ∀ j, j0 + 1 ≤ j → j < j1 →
      (term a b (N₁ + epIdx orb a4 a0 a5 j + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb a4 a0 a5 j) : ℝ))
    (f1 : ∀ j, j0 + 1 ≤ j → j < j1 → 1 ≤ nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j))
    (f6       : ∀ j, j0 + 1 ≤ j → j < j1 →
      (epR orb a4 a0 a5 ε j).1.p2Data = none)
    (b5          : ∀ r' < j1 - (j0 + 1),
      let j := j0 + 1 + r'
      let R := epR orb a4 a0 a5 ε j
      epNd orb a4 a0 a5 ε (j + 1) =
        nxtT R.1 (orbA a b K0 N₁ (epIdx orb a4 a0 a5 j + nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j) + 1)) ∧
      orbA a b K0 N₁ (epIdx orb a4 a0 a5 j + nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j) + 1) ∈ ibEdges R.1.cur)
    (k3      : ∀ r' ≤ j1 - (j0 + 1),
      let R := λ j ↦ epR orb a4 a0 a5 ε j
      let wP := λ k ↦ p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
        (∏ i ∈ Finset.range k, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)
      wP (j1 - (j0 + 1)) * sa1.evalR (R j1).2.1 (R j1).2.2 ≤ wP r' * mAnyR (epNd orb a4 a0 a5 ε (j0 + 1 + r')))
    (d9        : 0 ≤ p2Alpha sa0 (epR orb a4  a0  a5  ε j0).1.ya
      (epR orb a4 a0 a5 ε j0).2.1 *
      (∏ i ∈ Finset.range r,
        (epR orb a4 a0 a5 ε (j0 + 1 + i)).1.ya.evalR
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.1
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.2))
    (m4   : p2Alpha sa0 (epR orb a4  a0  a5  ε j0).1.ya
      (epR orb a4 a0 a5 ε j0).2.1 *
      (∏ i ∈ Finset.range r,
        (epR orb a4 a0 a5 ε (j0 + 1 + i)).1.ya.evalR
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.1
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.2) ≤ 2 / 3)
    (dh  :
      let R := λ j ↦ epR orb a4 a0 a5 ε j;
      let wP := p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
        (∏ i ∈ Finset.range r, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2);
      wP = 2 / 3 ∨ wP = 238 / 375 ∨ wP = 28322 / 46875)
    (n2      : (epR orb a4  a0  a5  ε (j0 + 1 + r)).1.ya.evalR
      (epR orb a4 a0 a5 ε (j0 + 1 + r)).2.1
      (epR orb a4 a0 a5 ε (j0 + 1 + r)).2.2 = 7 / 3)
    (un : isLM2O (epNd orb a4 a0 a5 ε (j0 + 1 + (r + 1) + 1)) = true)
    (u7 : (epR orb a4 a0 a5 ε (j0 + 1 + (r + 1))).1.ya = ⟨6, 48, 0, 0⟩)
    (mr     : (effCaps (epNd orb a4  a0  a5  ε (j0 + 1 + (r + 1)))
      (epR orb a4 a0 a5 ε (j0 + 1 + (r + 1))).1).1 = 7) :
    let R := λ j ↦ epR orb a4 a0 a5 ε j
    let Mg := (p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
      (∏ i ∈ Finset.range (j1 - (j0 + 1)), (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)) *
      sa1.evalR (R j1).2.1 (R j1).2.2
    Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100) := by
  set ep := epIdx orb a4 a0 a5
  set nd := epNd orb a4 a0 a5 ε
  set D : ℕ → ℕ := λ j ↦ nxtIb orb a4 a0 a5 (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := λ j ↦ exSym a b K0 N₁ (nd j) (ep j) (D j)
  set t := j1 - (j0 + 1)
  let wStep : ℕ → ℝ := λ k ↦ (R (j0 + 1 + k)).1.ya.evalR (R (j0 + 1 + k)).2.1 (R (j0 + 1 + k)).2.2
  let wProd : ℕ → ℝ := λ k ↦ p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range k, wStep i)
  let Mg : ℝ := wProd t * sa1.evalR (R j1).2.1 (R j1).2.2
  change Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100)
  change wProd r = 2 / 3 ∨ wProd r = 238 / 375 ∨ wProd r = 28322 / 46875 at dh
  change wStep r = 7 / 3 at n2
  change wProd r ≤ 2 / 3 at m4
  change 0 ≤ wProd r at d9
  set jB := j0 + 1 + (r + 1)
  have e9 := epNdSp orb a4 a0 a5 a7 a6 b0 jB
  have s8 := epSp orb a4 a0 a5 jB
  have g1 := exSnd orb a4 a0 a5 a7 a6 e9.1 e9.2.1
    e9.2.2 s8.2.2.2.2.1 s8.2.2.2.2.2.2
  have x6 := efCpSnd orb a4 a0 a5 a7 a6 e9.1 e9.2.1
    (d3 jB (by omega) (by omega)) e9.2.2 s8.2.2.2.2.1 s8.2.2.2.2.2.2
  have kx := chkNdSp (chkTrNd g1.tree_ok)
  have d2 := epNdSp orb a4 a0 a5 a7 a6 b0 j1
  have i2 := epSp orb a4 a0 a5 j1
  have b8 := exSnd orb a4 a0 a5 a7 a6 d2.1 d2.2.1
    d2.2.2 i2.2.2.2.2.1 i2.2.2.2.2.2.2
  have i5 := chkNdSp (chkTrNd b8.tree_ok)
  have f2 := i5.p2 sa1 sb1 m3
  have p1 : wProd (r + 1) = (7 / 3 : ℝ) * wProd r := by
    dsimp [wProd]; rw [Finset.prod_range_succ, n2]; ring
  have af : 0 ≤ wStep (r + 1) := (R jB).1.ya.evalR_nonneg g1.u0_nonneg g1.u1_nonneg
  have eb : (R jB).2.1 ≤ 1 / (7 : ℝ) := by
    have m5 : (R jB).2.1 ≤ 1 / ((effCaps (nd jB) (R jB).1).1 : ℝ) := x6.2.2.1
    rw [mr] at m5; push_cast at m5; exact m5
  have qf : wStep (r + 1) ≤ 5 / 7 := by
    dsimp only [wStep]; rw [u7]; unfold Poly2.evalR
    norm_num; linarith only [eb]
  have te : wProd (r + 2) ≤ 10 / 9 := by
    have d8 : wProd (r + 2) = wProd (r + 1) * wStep (r + 1) := by
      dsimp [wProd]; rw [Finset.prod_range_succ]; ring
    rw [d8, p1]
    have h1 := Qh (by linarith only [m4] : (7 / 3 : ℝ) * wProd r ≤ 14 / 9) qf af (by norm_num)
    linarith only [h1]
  by_cases km : r + 2 = t
  · have me     : isLM2O (nd j1) = true := by rwa [show j1 = jB + 1 by omega]
    rcases f2.b4_m2p3o me with mf | qp
    · left
      have o4 := sa1.evalR_le_cap i5.q0_pos (by decide : 0 < 1) b8.u0_nonneg b8.u0_le (Qr 0) (by norm_num)
      simp only [QU] at o4
      rw [← Poly2.evalR_eq_of_noU1 f2.sa_noU1 (R j1).2.1 (R j1).2.2 0] at o4
      have fc : 10 * (sa1.evalCapNum (R j1).1.q0 1 : ℝ) * 100 < 198 * 9 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
        have : ((10 * sa1.evalCapNum (R j1).1.q0 1 * 100 : ℕ) : ℝ) < ((198 * 9 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by
          exact_mod_cast mf
        push_cast at this; linarith only [this]
      have v3 : (10 / 9 : ℝ) * sa1.evalR (R j1).2.1 (R j1).2.2 < 198 / 100 := by
        have v4 : (0 : ℝ) < ((R j1).1.q0 : ℝ) := Xp.2 i5.q0_pos
        have f9 : (0 : ℝ) < 9 * (18 * ((R j1).1.q0 : ℝ) * 1) := by linarith only [v4]
        have h1 : (10 / 9 : ℝ) * ((sa1.evalCapNum (R j1).1.q0 1 : ℝ) / (18 * ((R j1).1.q0 : ℝ) * 1)) < 198 / 100 := by
          rw [div_mul_div_comm, div_lt_iff₀ f9]; linarith only [fc]
        have h2 := Qb o4 (by norm_num : (0 : ℝ) ≤ 10 / 9)
        linarith only [h1, h2]
      dsimp only [Mg]; rw [← km]
      have hm := Qa te (sa1.evalR_nonneg b8.u0_nonneg b8.u1_nonneg)
      linarith only [hm, v3]
    · have c78   : ∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ (R jB).2.1 = 1 / (q : ℝ) := by
        have b76 : (R jB).1.nv ≤ 2 := kx.nv_le2
        have b63 : (R jB).1.nv ≠ 0 := λ h0 ↦ by
          have hc := (g1.nv0 h0).2.2.2.2.1; rw [u7] at hc; cases hc
        have j9 : (R jB).1.nv = 1 ∨ (R jB).1.nv = 2 := by omega
        have ox : ∀ q : ℕ, (1 : ℝ) / (q : ℝ) ≤ 1 / (7 : ℝ) → 0 < q → 7 ≤ q := λ q d1 p4 ↦ by
          have h1 : (7 : ℝ) ≤ (q : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast p4) (by norm_num)] at d1; linarith only [d1]
          exact_mod_cast h1
        rcases j9 with h1 | h2
        · obtain ⟨_, _, _, _, _, q, p4, _, _, m5⟩ := g1.nv1 h1
          have hu := eb; rw [m5] at hu
          exact ⟨q, p4, ox q hu p4.pos, m5⟩
        · obtain ⟨q, _, p4, _, _, _, _, _, m5, _⟩ := g1.nv2 h2
          have hu := eb; rw [m5] at hu
          exact ⟨q, p4, ox q hu p4.pos, m5⟩
      obtain ⟨q, p4, ox, d98⟩ := c78
      have ch : Mg = (14 / 9 : ℝ) * (1 + 8 / (q : ℝ)) * wProd r := by
        dsimp only [Mg]; rw [← km]
        have d8 : wProd (r + 2) = wProd (r + 1) * wStep (r + 1) := by
          dsimp [wProd]; rw [Finset.prod_range_succ]; ring
        rw [d8, p1, qp]; dsimp only [wStep]; rw [u7, d98]
        unfold Poly2.evalR; norm_num; ring
      by_cases b47 : q = 7
      · rw [ch, b47]; right
        rcases dh with b2 | b2 | b2 <;> rw [b2] <;> norm_num
      · left
        have e19 : 11 ≤ q := by
          by_contra d0; push Not at d0
          have hq8 : 8 ≤ q := by omega
          interval_cases q <;> exact absurd p4 (by decide)
        have h8q : 8 / (q : ℝ) ≤ 8 / 11 := by
          have : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast e19
          gcongr
        rw [ch]
        have hm := Qh (by linarith only [h8q] : (14 / 9 : ℝ) * (1 + 8 / (q : ℝ)) ≤ (14 / 9 : ℝ) * (19 / 11))
          m4 d9 (by norm_num)
        linarith only [hm]
  · left
    have kn : r + 2 < t := by omega
    set jC := j0 + 1 + (r + 2)
    have kq := b5 (r + 2) kn
    have j2 := epNdSp orb a4 a0 a5 a7 a6 b0 jC
    have ah := epSp orb a4 a0 a5 jC
    have i9 := exSnd orb a4 a0 a5 a7 a6 j2.1 j2.2.1
      j2.2.2 ah.2.2.2.2.1 ah.2.2.2.2.2.2
    have n5 := efCpSnd orb a4 a0 a5 a7 a6 j2.1 j2.2.1
      (d3 jC (by omega) (by omega)) j2.2.2 ah.2.2.2.2.1 ah.2.2.2.2.2.2
    have rc := chkNdSp (chkTrNd i9.tree_ok)
    have ra : (R jC).1.path.isEmpty = false :=
      neNilLen i9.path_len (f1 jC (by omega) (by omega))
    have sg := rc.nonP2 (f6 jC (by omega) (by omega)) ra
    have v2 := sg.edge _ kq.2
    rw [← kq.1] at v2
    have a62 : isLM2O (nd jC) = true := by rwa [show jC = jB + 1 by omega]
    have d34 := v2.2.2.2.2.2.1 a62
    set eq0 := (effCaps (nd jC) (R jC).1).1
    set eq1 := (effCaps (nd jC) (R jC).1).2
    have j6 : wStep (r + 2) ≤ ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
      (R jC).1.ya.evalR_le_cap n5.1 n5.2.1 i9.u0_nonneg n5.2.2.1 i9.u1_nonneg n5.2.2.2
    have f9 : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) :=
      XD (XD (by norm_num) (Xp.2 n5.1)) (Xp.2 n5.2.1)
    have hrC : 10 * ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) * (mAnyNum (nd (jC + 1)) : ℝ) * 100 <
        198 * 9 * 315 * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by
      have : ((10 * (R jC).1.ya.evalCapNum eq0 eq1 * mAnyNum (nd (jC + 1)) * 100 : ℕ) : ℝ) <
          ((198 * 9 * 315 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast d34
      push_cast at this; linarith only [this]
    have hw3 : wProd (r + 3) * mAnyR (nd (jC + 1)) < 198 / 100 := by
      have d8 : wProd (r + 3) = wProd (r + 2) * wStep (r + 2) := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      rw [d8]
      have h1 : (10 / 9 : ℝ) * (wStep (r + 2) * mAnyR (nd (jC + 1))) < 198 / 100 := by
        have h2 : wStep (r + 2) * mAnyR (nd (jC + 1)) ≤
            ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * ((mAnyNum (nd (jC + 1)) : ℝ) / 315) :=
          Qa j6 (mAnyR_nonneg _)
        have d22 : (0 : ℝ) < 9 * (18 * (eq0 : ℝ) * (eq1 : ℝ) * 315) :=
          XD (by norm_num) (XD f9 (by norm_num))
        have h3 : (10 / 9 : ℝ) * (((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) *
            ((mAnyNum (nd (jC + 1)) : ℝ) / 315)) < 198 / 100 := by
          rw [div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ d22]; linarith only [hrC]
        have h4 := Qb h2 (by norm_num : (0 : ℝ) ≤ 10 / 9)
        linarith only [h3, h4]
      have o1 : 0 ≤ wStep (r + 2) * mAnyR (nd (jC + 1)) :=
        Qt ((R jC).1.ya.evalR_nonneg i9.u0_nonneg i9.u1_nonneg) (mAnyR_nonneg _)
      have h5 := Qa te o1
      linarith only [h1, h5]
    have hM3 : Mg ≤ wProd (r + 3) * mAnyR (nd (jC + 1)) := by
      rw [show jC + 1 = j0 + 1 + (r + 3) by omega]; exact k3 (r + 3) (by omega)
    exact QI hM3 hw3
private lemma regP2M2R {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (a7 : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 r : ℕ} {sa0 sa1 sb1 : Poly2} (z5 : r + 1 < j1 - (j0 + 1))
    (m3 : (epR orb a4 a0 a5 ε j1).1.p2Data = some (sa1, sb1))
    (d3        : ∀ j, j0 + 1 ≤ j → j < j1 →
      (term a b (N₁ + epIdx orb a4 a0 a5 j + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb a4 a0 a5 j) : ℝ))
    (f1 : ∀ j, j0 + 1 ≤ j → j < j1 → 1 ≤ nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j))
    (f6       : ∀ j, j0 + 1 ≤ j → j < j1 →
      (epR orb a4 a0 a5 ε j).1.p2Data = none)
    (b5          : ∀ r' < j1 - (j0 + 1),
      let j := j0 + 1 + r'
      let R := epR orb a4 a0 a5 ε j
      epNd orb a4 a0 a5 ε (j + 1) =
        nxtT R.1 (orbA a b K0 N₁ (epIdx orb a4 a0 a5 j + nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j) + 1)) ∧
      orbA a b K0 N₁ (epIdx orb a4 a0 a5 j + nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j) + 1) ∈ ibEdges R.1.cur)
    (k3      : ∀ r' ≤ j1 - (j0 + 1),
      let R := λ j ↦ epR orb a4 a0 a5 ε j
      let wP := λ k ↦ p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
        (∏ i ∈ Finset.range k, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)
      wP (j1 - (j0 + 1)) * sa1.evalR (R j1).2.1 (R j1).2.2 ≤ wP r' * mAnyR (epNd orb a4 a0 a5 ε (j0 + 1 + r')))
    (d9        : 0 ≤ p2Alpha sa0 (epR orb a4  a0  a5  ε j0).1.ya
      (epR orb a4 a0 a5 ε j0).2.1 *
      (∏ i ∈ Finset.range r,
        (epR orb a4 a0 a5 ε (j0 + 1 + i)).1.ya.evalR
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.1
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.2))
    (m4   : p2Alpha sa0 (epR orb a4  a0  a5  ε j0).1.ya
      (epR orb a4 a0 a5 ε j0).2.1 *
      (∏ i ∈ Finset.range r,
        (epR orb a4 a0 a5 ε (j0 + 1 + i)).1.ya.evalR
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.1
          (epR orb a4 a0 a5 ε (j0 + 1 + i)).2.2) ≤ 2 / 3)
    (dh  :
      let R := λ j ↦ epR orb a4 a0 a5 ε j;
      let wP := p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
        (∏ i ∈ Finset.range r, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2);
      wP = 2 / 3 ∨ wP = 238 / 375 ∨ wP = 28322 / 46875)
    (n2      : (epR orb a4  a0  a5  ε (j0 + 1 + r)).1.ya.evalR
      (epR orb a4 a0 a5 ε (j0 + 1 + r)).2.1
      (epR orb a4 a0 a5 ε (j0 + 1 + r)).2.2 = 7 / 3)
    (fy : isLM2R (epNd orb a4 a0 a5 ε (j0 + 1 + (r + 1) + 1)) = true)
    (u7 : (epR orb a4 a0 a5 ε (j0 + 1 + (r + 1))).1.ya = ⟨0, 18, 36, 36⟩) :
    let R := λ j ↦ epR orb a4 a0 a5 ε j
    let wP := λ k ↦ p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
      (∏ i ∈ Finset.range k, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)
    let Mg := wP (j1 - (j0 + 1)) * sa1.evalR (R j1).2.1 (R j1).2.2
    (Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100)) ∨
    (r + 3 ≤ j1 - (j0 + 1) ∧ isLS (epNd orb a4 a0 a5 ε (j0 + 1 + (r + 3))) = true ∧
      wP (r + 3) ≤ 2 / 3 ∧
      (wP (r + 3) < 297 / 500 ∨ wP (r + 3) = 2 / 3 ∨ wP (r + 3) = 238 / 375 ∨ wP (r + 3) = 28322 / 46875)) := by
  set ep := epIdx orb a4 a0 a5
  set nd := epNd orb a4 a0 a5 ε
  set D : ℕ → ℕ := λ j ↦ nxtIb orb a4 a0 a5 (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := λ j ↦ exSym a b K0 N₁ (nd j) (ep j) (D j)
  set t := j1 - (j0 + 1)
  let wStep : ℕ → ℝ := λ k ↦ (R (j0 + 1 + k)).1.ya.evalR (R (j0 + 1 + k)).2.1 (R (j0 + 1 + k)).2.2
  let wProd : ℕ → ℝ := λ k ↦ p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range k, wStep i)
  let Mg : ℝ := wProd t * sa1.evalR (R j1).2.1 (R j1).2.2
  change (Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100)) ∨
    (r + 3 ≤ t ∧ isLS (nd (j0 + 1 + (r + 3))) = true ∧
      wProd (r + 3) ≤ 2 / 3 ∧
      (wProd (r + 3) < 297 / 500 ∨ wProd (r + 3) = 2 / 3 ∨ wProd (r + 3) = 238 / 375 ∨ wProd (r + 3) = 28322 / 46875))
  change wProd r = 2 / 3 ∨ wProd r = 238 / 375 ∨ wProd r = 28322 / 46875 at dh
  change wStep r = 7 / 3 at n2
  change wProd r ≤ 2 / 3 at m4
  change 0 ≤ wProd r at d9
  set jB := j0 + 1 + (r + 1)
  have e9 := epNdSp orb a4 a0 a5 a7 a6 b0 jB
  have s8 := epSp orb a4 a0 a5 jB
  have g1 := exSnd orb a4 a0 a5 a7 a6 e9.1 e9.2.1
    e9.2.2 s8.2.2.2.2.1 s8.2.2.2.2.2.2
  have kx := chkNdSp (chkTrNd g1.tree_ok)
  have d2 := epNdSp orb a4 a0 a5 a7 a6 b0 j1
  have i2 := epSp orb a4 a0 a5 j1
  have b8 := exSnd orb a4 a0 a5 a7 a6 d2.1 d2.2.1
    d2.2.2 i2.2.2.2.2.1 i2.2.2.2.2.2.2
  have i5 := chkNdSp (chkTrNd b8.tree_ok)
  have f2 := i5.p2 sa1 sb1 m3
  have p1 : wProd (r + 1) = (7 / 3 : ℝ) * wProd r := by
    dsimp [wProd]; rw [Finset.prod_range_succ, n2]; ring
  have af : 0 ≤ wStep (r + 1) := (R jB).1.ya.evalR_nonneg g1.u0_nonneg g1.u1_nonneg
  have c88 : (R jB).1.nv = 2 := by
    have b76 : (R jB).1.nv ≤ 2 := kx.nv_le2
    have b63 : (R jB).1.nv ≠ 0 := λ h0 ↦ by
      have hc := (g1.nv0 h0).2.2.2.2.1; rw [u7] at hc; cases hc
    have re : (R jB).1.nv ≠ 1 := λ h1 ↦ by
      have hc := (g1.nv1 h1).2.2.2.1; rw [u7] at hc; cases hc
    omega
  obtain ⟨q₁, q2, ko, hw, am, qu, _, _, e00, d97⟩ := g1.nv2 c88
  have fi : wStep (r + 1) = 1 / (q₁ : ℝ) + 2 / (q2 : ℝ) + 2 / ((q₁ : ℝ) * (q2 : ℝ)) := by
    dsimp only [wStep]; rw [u7, e00, d97]; unfold Poly2.evalR; norm_num; ring
  have xl : mAnyR (nd (jB + 1)) = 2 := by
    unfold isLM2R at fy; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at fy
    rcases fy with ⟨⟨iw, htg⟩, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ <;>
      (unfold mAnyR mAnyNum mAnyRow; rw [hi, hj, iw, htg]; norm_num)
  by_cases ws : q₁ = 5 ∧ q2 = 5
  · have fj     : wProd (r + 2) = (119 / 75 : ℝ) * wProd r := by
      have d8 : wProd (r + 2) = wProd (r + 1) * wStep (r + 1) := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      rw [d8, p1, fi, ws.1, ws.2]; norm_num; ring
    by_cases km : r + 2 = t
    · left
      have me : isLM2R (nd j1) = true := by rwa [show j1 = jB + 1 by omega]
      rcases f2.b4_m2pr me with mf | qp
      · left
        have o4 := sa1.evalR_le_cap i5.q0_pos (by decide : 0 < 1) b8.u0_nonneg b8.u0_le (Qr 0) (by norm_num)
        simp only [QU] at o4
        rw [← Poly2.evalR_eq_of_noU1 f2.sa_noU1 (R j1).2.1 (R j1).2.2 0] at o4
        have fc : 238 * (sa1.evalCapNum (R j1).1.q0 1 : ℝ) * 100 < 198 * 225 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
          have : ((238 * sa1.evalCapNum (R j1).1.q0 1 * 100 : ℕ) : ℝ) < ((198 * 225 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by
            exact_mod_cast mf
          push_cast at this; linarith only [this]
        have v3 : (238 / 225 : ℝ) * sa1.evalR (R j1).2.1 (R j1).2.2 < 198 / 100 := by
          have v4 := i5.q0_pos
          have h1 : (238 / 225 : ℝ) * ((sa1.evalCapNum (R j1).1.q0 1 : ℝ) / (18 * ((R j1).1.q0 : ℝ) * 1)) < 198 / 100 := by
            rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [fc]
          have h2 := Qb o4 (by norm_num : (0 : ℝ) ≤ 238 / 225)
          linarith only [h1, h2]
        dsimp only [Mg]; rw [← km, fj]
        have hm := Qa (by linarith only [m4] : (119 / 75 : ℝ) * wProd r ≤ 238 / 225)
          (sa1.evalR_nonneg b8.u0_nonneg b8.u1_nonneg)
        linarith only [hm, v3]
      · have ch : Mg = (238 / 75 : ℝ) * wProd r := by
          dsimp only [Mg]; rw [← km, fj, qp]; unfold Poly2.evalR; norm_num; ring
        rw [ch]
        rcases dh with b2 | b2 | b2 <;> rw [b2]
        · right; norm_num
        · right; norm_num
        · left; norm_num
    · have kn     : r + 2 < t := by omega
      set jC := j0 + 1 + (r + 2)
      have kq := b5 (r + 2) kn
      have j2 := epNdSp orb a4 a0 a5 a7 a6 b0 jC
      have ah := epSp orb a4 a0 a5 jC
      have i9 := exSnd orb a4 a0 a5 a7 a6 j2.1 j2.2.1
        j2.2.2 ah.2.2.2.2.1 ah.2.2.2.2.2.2
      have n5 := efCpSnd orb a4 a0 a5 a7 a6 j2.1 j2.2.1
        (d3 jC (by omega) (by omega)) j2.2.2 ah.2.2.2.2.1 ah.2.2.2.2.2.2
      have rc := chkNdSp (chkTrNd i9.tree_ok)
      have ra : (R jC).1.path.isEmpty = false :=
        neNilLen i9.path_len (f1 jC (by omega) (by omega))
      have sg := rc.nonP2 (f6 jC (by omega) (by omega)) ra
      have v2 := sg.edge _ kq.2
      rw [← kq.1] at v2
      have b71 : isLM2R (nd jC) = true := by rwa [show jC = jB + 1 by omega]
      rcases v2.2.2.2.2.2.2 b71 with mf | ⟨e33, b09, _heq0_5C⟩
      · left; left
        set eq0 := (effCaps (nd jC) (R jC).1).1
        set eq1 := (effCaps (nd jC) (R jC).1).2
        have j6 : wStep (r + 2) ≤ ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
          (R jC).1.ya.evalR_le_cap n5.1 n5.2.1 i9.u0_nonneg n5.2.2.1 i9.u1_nonneg n5.2.2.2
        have f9 : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) := by have := n5.1; have := n5.2.1; positivity
        have hrC : 238 * ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) * (mAnyNum (nd (jC + 1)) : ℝ) * 100 <
            198 * 225 * 315 * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by
          have : ((238 * (R jC).1.ya.evalCapNum eq0 eq1 * mAnyNum (nd (jC + 1)) * 100 : ℕ) : ℝ) <
              ((198 * 225 * 315 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast mf
          push_cast at this; linarith only [this]
        have hw3 : wProd (r + 3) * mAnyR (nd (jC + 1)) < 198 / 100 := by
          have d8 : wProd (r + 3) = wProd (r + 2) * wStep (r + 2) := by
            dsimp [wProd]; rw [Finset.prod_range_succ]; ring
          rw [d8, fj]
          have h1 : (238 / 225 : ℝ) * (wStep (r + 2) * mAnyR (nd (jC + 1))) < 198 / 100 := by
            have h2 : wStep (r + 2) * mAnyR (nd (jC + 1)) ≤
                ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * ((mAnyNum (nd (jC + 1)) : ℝ) / 315) :=
              Qa j6 (by unfold mAnyR; positivity)
            have h3 : (238 / 225 : ℝ) * (((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) *
                ((mAnyNum (nd (jC + 1)) : ℝ) / 315)) < 198 / 100 := by
              rw [div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [hrC]
            have h4 := Qb h2 (by norm_num : (0 : ℝ) ≤ 238 / 225)
            linarith only [h3, h4]
          have o1 : 0 ≤ wStep (r + 2) * mAnyR (nd (jC + 1)) :=
            Qt ((R jC).1.ya.evalR_nonneg i9.u0_nonneg i9.u1_nonneg) (by unfold mAnyR; positivity)
          have h5 := Qa (by linarith only [m4] : (119 / 75 : ℝ) * wProd r ≤ 238 / 225) o1
          linarith only [h1, h5]
        have hM3 : Mg ≤ wProd (r + 3) * mAnyR (nd (jC + 1)) := by
          rw [show jC + 1 = j0 + 1 + (r + 3) by omega]; exact k3 (r + 3) (by omega)
        exact QI hM3 hw3
      · right
        have b48 : ∃ q3 : ℕ, q3.Prime ∧ 5 ≤ q3 ∧ (R jC).2.1 = 1 / (q3 : ℝ) := by
          have b76 : (R jC).1.nv ≤ 2 := rc.nv_le2
          have b63 : (R jC).1.nv ≠ 0 := λ h0 ↦ by
            have hc := (i9.nv0 h0).2.2.2.2.1; rw [b09] at hc; cases hc
          have j9 : (R jC).1.nv = 1 ∨ (R jC).1.nv = 2 := by omega
          rcases j9 with h1 | h2
          · obtain ⟨_, _, _, _, _, q, p4, dk, _, m5⟩ := i9.nv1 h1
            exact ⟨q, p4, dk, m5⟩
          · obtain ⟨q, _, p4, _, dk, _, _, _, m5, _⟩ := i9.nv2 h2
            exact ⟨q, p4, dk, m5⟩
        obtain ⟨q3, e17, g28, d99⟩ := b48
        have qe : wStep (r + 2) = (1 / 3 : ℝ) * (1 + 4 / (q3 : ℝ)) := by
          dsimp only [wStep]; rw [b09, d99]; unfold Poly2.evalR; norm_num; ring
        have tc : wProd (r + 3) = (119 / 225 : ℝ) * (1 + 4 / (q3 : ℝ)) * wProd r := by
          have d8 : wProd (r + 3) = wProd (r + 2) * wStep (r + 2) := by
            dsimp [wProd]; rw [Finset.prod_range_succ]; ring
          rw [d8, fj, qe]; ring
        have iz : isLS (nd (j0 + 1 + (r + 3))) = true := by
          rwa [show j0 + 1 + (r + 3) = jC + 1 by omega]
        by_cases b49 : q3 = 5
        · have iq : wProd (r + 3) = (119 / 125 : ℝ) * wProd r := by
            rw [tc, b49]; norm_num
          refine ⟨by omega, iz, by rw [iq]; linarith only [m4], ?_⟩
          rw [iq]
          rcases dh with b2 | b2 | b2 <;> rw [b2]
          · right; right; left; norm_num
          · right; right; right; norm_num
          · left; norm_num
        · have c79 : 7 ≤ q3 := by
            by_contra d0; push Not at d0
            have : q3 = 6 := by omega
            subst this; exact absurd e17 (by decide)
          have e82 : 4 / (q3 : ℝ) ≤ 4 / 7 := by
            have : (7 : ℝ) ≤ (q3 : ℝ) := by exact_mod_cast c79
            gcongr
          have tb : wProd (r + 3) < 297 / 500 := by
            rw [tc]
            have hm := Qh
              (by linarith only [e82] : (119 / 225 : ℝ) * (1 + 4 / (q3 : ℝ)) ≤ (119 / 225 : ℝ) * (11 / 7))
              m4 d9 (by norm_num)
            linarith only [hm]
          exact ⟨by omega, iz, by linarith only [tb], Or.inl tb⟩
  · left; left
    have h7 : 7 ≤ q₁ ∨ 7 ≤ q2 := by
      by_contra h; push Not at h
      have h1 : q₁ = 5 ∨ q₁ = 6 := by omega
      have h2 : q2 = 5 ∨ q2 = 6 := by omega
      rcases h1 with rfl | rfl
      · rcases h2 with rfl | rfl
        · exact ws ⟨rfl, rfl⟩
        · exact absurd hw (by decide)
      · exact absurd ko (by decide)
    have oa          : wStep (r + 1) ≤ 3 / 5 := by
      rw [fi]
      have wt : (5 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast am
      have e18 : (5 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast qu
      rcases h7 with h71 | h72
      · have zs : (7 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast h71
        have a1 : 1 / (q₁ : ℝ) ≤ 1 / 7 := by gcongr
        have a2 : 2 / (q2 : ℝ) ≤ 2 / 5 := by gcongr
        have a3 : 2 / ((q₁ : ℝ) * (q2 : ℝ)) ≤ 2 / 35 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have := Qh zs e18 (by norm_num) (by linarith only [zs])
          linarith only [this]
        linarith only [a1, a2, a3]
      · have c80 : (7 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast h72
        have a1 : 1 / (q₁ : ℝ) ≤ 1 / 5 := by gcongr
        have a2 : 2 / (q2 : ℝ) ≤ 2 / 7 := by gcongr
        have a3 : 2 / ((q₁ : ℝ) * (q2 : ℝ)) ≤ 2 / 35 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have := Qh wt c80 (by norm_num) (by linarith only [wt])
          linarith only [this]
        linarith only [a1, a2, a3]
    have b14 : wProd (r + 2) * mAnyR (nd (jB + 1)) < 198 / 100 := by
      have d8 : wProd (r + 2) = wProd (r + 1) * wStep (r + 1) := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      rw [d8, p1, xl]
      have hm := Qh (by linarith only [m4] : (7 / 3 : ℝ) * wProd r ≤ 14 / 9)
        oa af (by norm_num)
      linarith only [hm]
    have hM2 : Mg ≤ wProd (r + 2) * mAnyR (nd (jB + 1)) := by
      rw [show jB + 1 = j0 + 1 + (r + 2) by omega]; exact k3 (r + 2) (by omega)
    exact QI hM2 b14
private lemma regP2Lp {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {ε : ℝ} (a7 : 0 < ε) (a6 : ε ≤ 1 / 1000)
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 : ℕ} {sa0 sa1 sb1 : Poly2} (x3 : j0 < j1)
    (m3 : (epR orb a4 a0 a5 ε j1).1.p2Data = some (sa1, sb1))
    (d3        : ∀ j, j0 + 1 ≤ j → j < j1 →
      (term a b (N₁ + epIdx orb a4 a0 a5 j + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb a4 a0 a5 j) : ℝ))
    (f1 : ∀ j, j0 + 1 ≤ j → j < j1 → 1 ≤ nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j))
    (f6       : ∀ j, j0 + 1 ≤ j → j < j1 →
      (epR orb a4 a0 a5 ε j).1.p2Data = none)
    (b5          : ∀ r < j1 - (j0 + 1),
      let j := j0 + 1 + r
      let R := epR orb a4 a0 a5 ε j
      epNd orb a4 a0 a5 ε (j + 1) =
        nxtT R.1 (orbA a b K0 N₁ (epIdx orb a4 a0 a5 j + nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j) + 1)) ∧
      orbA a b K0 N₁ (epIdx orb a4 a0 a5 j + nxtIb orb a4 a0 a5 (epIdx orb a4 a0 a5 j) + 1) ∈ ibEdges R.1.cur ∧
      R.1.ya.evalR R.2.1 R.2.2 * mAnyR (epNd orb a4 a0 a5 ε (j + 1)) ≤ mAnyR (epNd orb a4 a0 a5 ε j))
    (t5         :
      let R := λ j ↦ epR orb a4 a0 a5 ε j;
      let wP := p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
        (∏ i ∈ Finset.range (j1 - (j0 + 1)), (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2);
      wP * sa1.evalR (R j1).2.1 (R j1).2.2 ≤ wP * mAnyR (epNd orb a4 a0 a5 ε j1))
    (mh : isLS (epNd orb a4 a0 a5 ε (j0 + 1)) = true)
    (dc      : p2Alpha sa0 (epR orb a4  a0  a5  ε j0).1.ya
      (epR orb a4 a0 a5 ε j0).2.1 = 2 / 3) :
    let R := λ j ↦ epR orb a4 a0 a5 ε j
    let Mg := (p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
      (∏ i ∈ Finset.range (j1 - (j0 + 1)), (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)) *
      sa1.evalR (R j1).2.1 (R j1).2.2
    Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100) := by
  set ep := epIdx orb a4 a0 a5
  set nd := epNd orb a4 a0 a5 ε
  set D : ℕ → ℕ := λ j ↦ nxtIb orb a4 a0 a5 (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := λ j ↦ exSym a b K0 N₁ (nd j) (ep j) (D j)
  set t := j1 - (j0 + 1)
  let wStep : ℕ → ℝ := λ k ↦ (R (j0 + 1 + k)).1.ya.evalR (R (j0 + 1 + k)).2.1 (R (j0 + 1 + k)).2.2
  let wProd : ℕ → ℝ := λ k ↦ p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range k, wStep i)
  let Mg : ℝ := wProd t * sa1.evalR (R j1).2.1 (R j1).2.2
  change Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100)
  have hw0 : wProd 0 = 2 / 3 := by
    dsimp [wProd, R, nd, ep, D]; rw [ZG]; exact dc
  have s2 : ∀ k < t, 0 ≤ wStep k := λ k hk ↦ by
    have b1 := epNdSp orb a4 a0 a5 a7 a6 b0 (j0 + 1 + k)
    have b9 := epSp orb a4 a0 a5 (j0 + 1 + k)
    have a9 := exSnd orb a4 a0 a5 a7 a6 b1.1 b1.2.1
      b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
    exact (R (j0 + 1 + k)).1.ya.evalR_nonneg a9.u0_nonneg a9.u1_nonneg
  have d9 : ∀ k ≤ t, 0 ≤ wProd k := λ k hk ↦
    Qt         (by rw [dc]; norm_num)
      (ZL λ i hi ↦ s2 i (by rw [Qj] at hi; omega))
  have k3      : ∀ r' ≤ t, Mg ≤ wProd r' * mAnyR (nd (j0 + 1 + r')) := by
    intro r' dj
    have a67     : ∀ k, r' + k ≤ t → wProd (r' + k) * mAnyR (nd (j0 + 1 + (r' + k))) ≤
        wProd r' * mAnyR (nd (j0 + 1 + r')) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        have p5 := ihk (by omega)
        have hst := (b5 (r' + k) (by omega)).2.2
        have d8 : wProd (r' + (k + 1)) = wProd (r' + k) * wStep (r' + k) := by
          dsimp [wProd]; rw [show r' + (k + 1) = (r' + k) + 1 by omega, Finset.prod_range_succ]; ring
        rw [d8, show j0 + 1 + (r' + (k + 1)) = j0 + 1 + (r' + k) + 1 by omega, mul_assoc]
        exact Qc (Qb hst (d9 (r' + k) (by omega))) p5
    have qi := a67 (t - r') (by omega)
    rw [Nat.add_sub_cancel' dj, show j0 + 1 + t = j1 by omega] at qi
    exact Qc t5 qi
  have d2 := epNdSp orb a4 a0 a5 a7 a6 b0 j1
  have i2 := epSp orb a4 a0 a5 j1
  have b8 := exSnd orb a4 a0 a5 a7 a6 d2.1 d2.2.1
    d2.2.2 i2.2.2.2.2.1 i2.2.2.2.2.2.2
  have i5 := chkNdSp (chkTrNd b8.tree_ok)
  have f2 := i5.p2 sa1 sb1 m3
  suffices hloop_step : ∀ rem r, t - r = rem → r ≤ t →
      isLS (nd (j0 + 1 + r)) = true →
      wProd r ≤ 2 / 3 →
      (wProd r < 297 / 500 ∨ wProd r = 2 / 3 ∨ wProd r = 238 / 375 ∨ wProd r = 28322 / 46875) →
      Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100) from
    hloop_step t 0 (Nat.sub_zero t) (Xz t) (by simpa using mh)
      (by rw [hw0]) (Or.inr (Or.inl hw0))
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro r g50 hr ja m4 a26
    have xm : mAnyR (nd (j0 + 1 + r)) = 10 / 3 := by
      unfold isLS at ja; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ja
      rcases ja with ⟨⟨iw, htg⟩, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ <;>
        (unfold mAnyR mAnyNum mAnyRow; rw [hi, hj, iw]; norm_num)
    rcases a26 with d94 | dh
    · left; have h1 := k3 r hr; rw [xm] at h1; linarith only [h1, d94]
    by_cases hrt : r = t
    · left
      have e35 : isLS (nd j1) = true := by rwa [show j1 = j0 + 1 + r by omega]
      have vk := f2.b4_ls e35
      have o4 := sa1.evalR_le_cap i5.q0_pos (by decide : 0 < 1) b8.u0_nonneg b8.u0_le (Qr 0) (by norm_num)
      simp only [QU] at o4
      rw [← Poly2.evalR_eq_of_noU1 f2.sa_noU1 (R j1).2.1 (R j1).2.2 0] at o4
      have fc : 2 * (sa1.evalCapNum (R j1).1.q0 1 : ℝ) * 100 < 198 * 3 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
        have : ((2 * sa1.evalCapNum (R j1).1.q0 1 * 100 : ℕ) : ℝ) < ((198 * 3 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by
          exact_mod_cast vk
        push_cast at this; linarith only [this]
      have v3 : (2 / 3 : ℝ) * sa1.evalR (R j1).2.1 (R j1).2.2 < 198 / 100 := by
        have v4 := i5.q0_pos
        have h1 : (2 / 3 : ℝ) * ((sa1.evalCapNum (R j1).1.q0 1 : ℝ) / (18 * ((R j1).1.q0 : ℝ) * 1)) < 198 / 100 := by
          rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [fc]
        have h2 := Qb o4 (by norm_num : (0 : ℝ) ≤ 2 / 3)
        linarith only [h1, h2]
      dsimp only [Mg]; rw [← hrt]
      have hm := Qa m4 (sa1.evalR_nonneg b8.u0_nonneg b8.u1_nonneg)
      linarith only [hm, v3]
    · have zo    : r < t := by omega
      set jA := j0 + 1 + r
      have b53 := b5 r zo
      have z2 := epNdSp orb a4 a0 a5 a7 a6 b0 jA
      have qn := epSp orb a4 a0 a5 jA
      have jh := exSnd orb a4 a0 a5 a7 a6 z2.1 z2.2.1
        z2.2.2 qn.2.2.2.2.1 qn.2.2.2.2.2.2
      have db := efCpSnd orb a4 a0 a5 a7 a6 z2.1 z2.2.1
        (d3 jA (by omega) (by omega)) z2.2.2 qn.2.2.2.2.1 qn.2.2.2.2.2.2
      have e24 := chkNdSp (chkTrNd jh.tree_ok)
      have c87 : (R jA).1.path.isEmpty = false :=
        neNilLen jh.path_len (f1 jA (by omega) (by omega))
      have d31 := e24.nonP2 (f6 jA (by omega) (by omega)) c87
      have kh := d31.edge _ b53.2.1
      rw [← b53.1] at kh
      rcases kh.2.2.2.1 ja with e30 | ⟨g33, d89⟩
      · left
        set eq0 := (effCaps (nd jA) (R jA).1).1
        set eq1 := (effCaps (nd jA) (R jA).1).2
        have j6 : wStep r ≤ ((R jA).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
          (R jA).1.ya.evalR_le_cap db.1 db.2.1 jh.u0_nonneg db.2.2.1 jh.u1_nonneg db.2.2.2
        have f9 : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) := by have := db.1; have := db.2.1; positivity
        have hrA : 2 * ((R jA).1.ya.evalCapNum eq0 eq1 : ℝ) * (mAnyNum (nd (jA + 1)) : ℝ) * 100 <
            198 * 3 * 315 * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by
          have : ((2 * (R jA).1.ya.evalCapNum eq0 eq1 * mAnyNum (nd (jA + 1)) * 100 : ℕ) : ℝ) <
              ((198 * 3 * 315 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast e30
          push_cast at this; linarith only [this]
        have hw1 : wProd (r + 1) * mAnyR (nd (jA + 1)) < 198 / 100 := by
          have d8 : wProd (r + 1) = wProd r * wStep r := by
            dsimp [wProd]; rw [Finset.prod_range_succ]; ring
          rw [d8]
          have h1 : (2 / 3 : ℝ) * (wStep r * mAnyR (nd (jA + 1))) < 198 / 100 := by
            have h2 : wStep r * mAnyR (nd (jA + 1)) ≤
                ((R jA).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * ((mAnyNum (nd (jA + 1)) : ℝ) / 315) :=
              Qa j6 (by unfold mAnyR; positivity)
            have h3 : (2 / 3 : ℝ) * (((R jA).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) *
                ((mAnyNum (nd (jA + 1)) : ℝ) / 315)) < 198 / 100 := by
              rw [div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [hrA]
            have h4 := Qb h2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
            linarith only [h3, h4]
          have o1 : 0 ≤ wStep r * mAnyR (nd (jA + 1)) := Qt (s2 r zo) (by unfold mAnyR; positivity)
          have h5 := Qa m4 o1
          linarith only [h1, h5]
        have hM1 : Mg ≤ wProd (r + 1) * mAnyR (nd (jA + 1)) := by
          rw [show jA + 1 = j0 + 1 + (r + 1) by omega]; exact k3 (r + 1) (by omega)
        exact QI hM1 hw1
      · have n2      : wStep r = 7 / 3 := by
          dsimp only [wStep]; rw [d89]; unfold Poly2.evalR; norm_num
        have p1 : wProd (r + 1) = (7 / 3 : ℝ) * wProd r := by
          dsimp [wProd]; rw [Finset.prod_range_succ, n2]; ring
        by_cases b44 : r + 1 = t
        · have b72    : isLM1 (nd j1) = true := by rwa [show j1 = jA + 1 by omega]
          rcases f2.b4_m1 b72 with xo | c74
          · left
            have o4 := sa1.evalR_le_cap i5.q0_pos (by decide : 0 < 1) b8.u0_nonneg b8.u0_le (Qr 0) (by norm_num)
            simp only [QU] at o4
            rw [← Poly2.evalR_eq_of_noU1 f2.sa_noU1 (R j1).2.1 (R j1).2.2 0] at o4
            have fc : 14 * (sa1.evalCapNum (R j1).1.q0 1 : ℝ) * 100 < 198 * 9 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
              have : ((14 * sa1.evalCapNum (R j1).1.q0 1 * 100 : ℕ) : ℝ) < ((198 * 9 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by
                exact_mod_cast xo
              push_cast at this; linarith only [this]
            have v3 : (14 / 9 : ℝ) * sa1.evalR (R j1).2.1 (R j1).2.2 < 198 / 100 := by
              have v4 := i5.q0_pos
              have h1 : (14 / 9 : ℝ) * ((sa1.evalCapNum (R j1).1.q0 1 : ℝ) / (18 * ((R j1).1.q0 : ℝ) * 1)) < 198 / 100 := by
                rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [fc]
              have h2 := Qb o4 (by norm_num : (0 : ℝ) ≤ 14 / 9)
              linarith only [h1, h2]
            dsimp only [Mg]; rw [← b44, p1]
            have hm := Qa (by linarith only [m4] : (7 / 3 : ℝ) * wProd r ≤ 14 / 9)
              (sa1.evalR_nonneg b8.u0_nonneg b8.u1_nonneg)
            linarith only [hm, v3]
          · have ch : Mg = (28 / 9 : ℝ) * wProd r := by
              dsimp only [Mg]; rw [← b44, p1, c74]; unfold Poly2.evalR; norm_num; ring
            rw [ch]
            rcases dh with b2 | b2 | b2 <;> rw [b2]
            · right; norm_num
            · left; norm_num
            · left; norm_num
        · have z5     : r + 1 < t := by omega
          set jB := j0 + 1 + (r + 1)
          have b52 := b5 (r + 1) z5
          have e9 := epNdSp orb a4 a0 a5 a7 a6 b0 jB
          have s8 := epSp orb a4 a0 a5 jB
          have g1 := exSnd orb a4 a0 a5 a7 a6 e9.1 e9.2.1
            e9.2.2 s8.2.2.2.2.1 s8.2.2.2.2.2.2
          have x6 := efCpSnd orb a4 a0 a5 a7 a6 e9.1 e9.2.1
            (d3 jB (by omega) (by omega)) e9.2.2 s8.2.2.2.2.1 s8.2.2.2.2.2.2
          have kx := chkNdSp (chkTrNd g1.tree_ok)
          have c86 : (R jB).1.path.isEmpty = false :=
            neNilLen g1.path_len (f1 jB (by omega) (by omega))
          have d30 := kx.nonP2 (f6 jB (by omega) (by omega)) c86
          have kg := d30.edge _ b52.2.1
          rw [← b52.1] at kg
          have b67 : isLM1 (nd jB) = true := by rwa [show jB = jA + 1 by omega]
          rcases kg.2.2.2.2.1 b67 with xo | ⟨un, u7, mr⟩ | ⟨fy, u7, _heq0_5, _heq1_5⟩
          · left
            set eq0 := (effCaps (nd jB) (R jB).1).1
            set eq1 := (effCaps (nd jB) (R jB).1).2
            have j6 : wStep (r + 1) ≤ ((R jB).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
              (R jB).1.ya.evalR_le_cap x6.1 x6.2.1 g1.u0_nonneg x6.2.2.1 g1.u1_nonneg x6.2.2.2
            have f9 : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) := by have := x6.1; have := x6.2.1; positivity
            have hrB : 14 * ((R jB).1.ya.evalCapNum eq0 eq1 : ℝ) * (mAnyNum (nd (jB + 1)) : ℝ) * 100 <
                198 * 9 * 315 * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by
              have : ((14 * (R jB).1.ya.evalCapNum eq0 eq1 * mAnyNum (nd (jB + 1)) * 100 : ℕ) : ℝ) <
                  ((198 * 9 * 315 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast xo
              push_cast at this; linarith only [this]
            have hw2 : wProd (r + 2) * mAnyR (nd (jB + 1)) < 198 / 100 := by
              have d8 : wProd (r + 2) = wProd (r + 1) * wStep (r + 1) := by
                dsimp [wProd]; rw [Finset.prod_range_succ]; ring
              rw [d8, p1]
              have h1 : (14 / 9 : ℝ) * (wStep (r + 1) * mAnyR (nd (jB + 1))) < 198 / 100 := by
                have h2 : wStep (r + 1) * mAnyR (nd (jB + 1)) ≤
                    ((R jB).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * ((mAnyNum (nd (jB + 1)) : ℝ) / 315) :=
                  Qa j6 (by unfold mAnyR; positivity)
                have h3 : (14 / 9 : ℝ) * (((R jB).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) *
                    ((mAnyNum (nd (jB + 1)) : ℝ) / 315)) < 198 / 100 := by
                  rw [div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [hrB]
                have h4 := Qb h2 (by norm_num : (0 : ℝ) ≤ 14 / 9)
                linarith only [h3, h4]
              have o1 : 0 ≤ wStep (r + 1) * mAnyR (nd (jB + 1)) := Qt (s2 (r + 1) z5) (by unfold mAnyR; positivity)
              have h5 := Qa (by linarith only [m4] : (7 / 3 : ℝ) * wProd r ≤ 14 / 9) o1
              linarith only [h1, h5]
            have hM2 : Mg ≤ wProd (r + 2) * mAnyR (nd (jB + 1)) := by
              rw [show jB + 1 = j0 + 1 + (r + 2) by omega]; exact k3 (r + 2) (by omega)
            exact QI hM2 hw2
          · exact regP2M2O orb a4 a0 a5 a7 a6 b0 z5 m3
              d3 f1 f6 (λ r' dj ↦ ⟨(b5 r' dj).1, (b5 r' dj).2.1⟩)
              k3 (d9 r hr) m4 dh n2 un u7 mr
          · have a41 := regP2M2R orb a4 a0 a5 a7 a6 b0 z5 m3
              d3 f1 f6 (λ r' dj ↦ ⟨(b5 r' dj).1, (b5 r' dj).2.1⟩)
              k3 (d9 r hr) m4 dh n2 fy u7
            rcases a41 with d18 | ⟨b43, e34, b12, td⟩
            · exact d18
            · exact ih (t - (r + 3)) (by omega) (r + 3) rfl b43 e34 b12 td
theorem regP2Step {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (a4 : 5 ≤ K0) (a0 : orb.N₀ ≤ N₁)
    (a5 : NoU0Sm a b K0 N₁)
    {Δ₁ ε : ℝ}
    (t9 : 0 < Δ₁)
    (sw  : ∀ (pOut : Poly2 × Poly2) (_ : pOut ∈ p2Outs)
        (t : ℕ) (_ : t ≤ 800)
        (seq : Fin t → Poly2) (_ : ∀ i, seq i ∈ np2Yas)
        (pIn : Poly2) (_ : pIn ∈ p2Ins)
        (u0 : ℝ) (_ : u0 ∈ D_nat)
        (us : Fin t → ℝ × ℝ) (_ : ∀ i, (us i).1 ∈ D_nat ∧ (us i).2 ∈ D_nat)
        (u_end : ℝ) (_ : u_end ∈ D_nat)
        (ti : Fin 7),
        let M := p2Alpha pOut.1 pOut.2 u0 * (∏ i : Fin t, (seq i).evalR (us i).1 (us i).2) * pIn.evalR u_end 0
        M < dyadicTarget ti → M + Δ₁ ≤ dyadicTarget ti)
    (a7 : 0 < ε)
    (n7 : ε ≤ 1 / 1000000)
    (dw : 10 ^ 8 * ε ≤ min Δ₁ (1 / 100) / 2)
    (c6 : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 : ℕ} (x3 : j0 < j1)
    (r5 : isRegP2 orb a4 a0 a5 ε j0)
    (cu : isRegP2 orb a4 a0 a5 ε j1)
    (w9 : ∀ j, j0 < j → j < j1 → ¬ isRegP2 orb a4 a0 a5 ε j)
    {m₀ m₁ : ℕ} {sa0 sb0 sa1 sb1 : Poly2}
    (cx : (epR orb a4 a0 a5 ε j0).1.p2Data = some (sa0, sb0))
    (uo     : ((2 ^ m₀ : ℕ) : ℝ) =
      sa0.evalR (epR orb a4 a0 a5 ε j0).2.1
        (epR orb a4 a0 a5 ε j0).2.2 *
        (term a b (N₁ + epIdx orb a4 a0 a5 j0) : ℝ) +
      sb0.evalR (epR orb a4 a0 a5 ε j0).2.1
        (epR orb a4 a0 a5 ε j0).2.2 *
        (term a b (N₁ + epIdx orb a4 a0 a5 j0 + 1) : ℝ))
    (m3 : (epR orb a4 a0 a5 ε j1).1.p2Data = some (sa1, sb1))
    (v6     : ((2 ^ m₁ : ℕ) : ℝ) =
      sa1.evalR (epR orb a4 a0 a5 ε j1).2.1
        (epR orb a4 a0 a5 ε j1).2.2 *
        (term a b (N₁ + epIdx orb a4 a0 a5 j1) : ℝ) +
      sb1.evalR (epR orb a4 a0 a5 ε j1).2.1
        (epR orb a4 a0 a5 ε j1).2.2 *
        (term a b (N₁ + epIdx orb a4 a0 a5 j1 + 1) : ℝ)) :
    (if isS12 (epNd orb a4 a0 a5 ε j1) then (4 : ℝ) else 1) * ((2 ^ m₁ : ℕ) : ℝ) ≤
      (if isS12 (epNd orb a4 a0 a5 ε j0) then (4 : ℝ) else 1) * ((2 ^ m₀ : ℕ) : ℝ) := by
  have a6 : ε ≤ 1 / 1000 := Qc n7 (by norm_num)
  have jv : 10 ^ 8 * ε ≤ 1 / 200 := Qc dw (by linarith only [ZN Δ₁ (1 / 100 : ℝ)])
  have t1 := orbit_track orb a4 a0 a5
  set ep := epIdx orb a4 a0 a5
  set nd := epNd orb a4 a0 a5 ε
  set Y : ℕ → ℕ := λ j ↦ term a b (N₁ + ep j)
  set Z : ℕ → ℕ := λ j ↦ term a b (N₁ + ep j + 1)
  set L : ℕ → ℝ := λ j ↦ lyapFun ε (nd j) (Y j) (Z j)
  set D : ℕ → ℕ := λ j ↦ nxtIb orb a4 a0 a5 (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := λ j ↦ exSym a b K0 N₁ (nd j) (ep j) (D j)
  have c8 : (0 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) := by positivity
  have go     : ∀ a_idx b_idx, j0 < a_idx → a_idx ≤ b_idx → b_idx ≤ j1 →
      L b_idx ≤ (99 / 100 : ℝ) ^ (b_idx - a_idx) * L a_idx := by
    intro a_idx b_idx ha pk hb
    obtain ⟨k, rfl⟩ := Zy pk
    clear pk
    rw [Nat.add_sub_cancel_left]
    induction k with
    | zero => simp
    | succ k ih =>
      have b6 := ih (by omega)
      have hc := lyapCtr orb a4 a0 a5 a7 a6 c6 b0 (a_idx + k)
        (w9 (a_idx + k) (by omega) (by omega))
      have : a_idx + (k + 1) = (a_idx + k) + 1 := rfl
      rw [this, pow_succ']
      calc L ((a_idx + k) + 1) ≤ (99 / 100 : ℝ) * L (a_idx + k) := hc
        _ ≤ (99 / 100 : ℝ) * ((99 / 100 : ℝ) ^ k * L a_idx) := Qb b6 (by positivity)
        _ = (99 / 100 : ℝ) * (99 / 100 : ℝ) ^ k * L a_idx := by ring
  have ab : ∀ a_idx b_idx, j0 < a_idx → a_idx ≤ b_idx → b_idx ≤ j1 → L b_idx ≤ L a_idx := λ a_idx b_idx ha pk hb ↦ by
    have h := go a_idx b_idx ha pk hb
    have d6 : (99 / 100 : ℝ) ^ (b_idx - a_idx) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have jr : 0 ≤ L a_idx := Qc (by positivity) (tenMaxLy (by linarith only [a6]) _ _ _)
    have hm := Qa d6 jr
    linarith only [h, hm]
  have z3 := epNdSp orb a4 a0 a5 a7 a6 b0 j0
  have ed := epSp orb a4 a0 a5 j0
  have cq := exSnd orb a4 a0 a5 a7 a6 z3.1 z3.2.1
    z3.2.2 ed.2.2.2.2.1 ed.2.2.2.2.2.2
  have ud := chkTrNd cq.tree_ok
  have e25 := chkNdSp ud
  have xe := ep_next_terms orb a4 a0 a5 j0
  have ok : (Y (j0 + 1) : ℝ) = (R j0).1.ya.evalR (R j0).2.1 (R j0).2.2 * (Y j0 : ℝ) +
      (R j0).1.yb.evalR (R j0).2.1 (R j0).2.2 * (Z j0 : ℝ) := by
    dsimp only [Y]; rw [xe.1]; exact cq.y_eq
  have t4 := p2_node_decomp ud cx cq.u0_nonneg cq.u0_le ok uo
  have vu : (Y j0 : ℝ) ≤ 1000000 * ((2 ^ m₀ : ℕ) : ℝ) := by
    obtain ⟨_, _, sa', sb', kv, mj⟩ := r5
    have b2 : sa' = sa0 ∧ sb' = sb0 := Prod.mk.inj (Option.some.inj (kv.symm.trans cx))
    rw [b2.1, b2.2] at mj
    linarith only [mj, uo]
  have z8 : (Z j0 : ℝ) ≤ 1000000 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
    have h1 := Qb vu a7.le
    linarith only [r5.1, h1]
  have so : (Y (j0 + 1) : ℝ) ≤ 3 * ((2 ^ m₀ : ℕ) : ℝ) := by
    have hb := (Za.1 t4.2.2.2.1).2
    have c16 : (Z j0 : ℝ) ≤ (1 / 3 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by
      have h1 : 1000000 * ε ≤ 1 / 3 := by linarith only [jv]
      have h2 := Qa h1 c8.le
      linarith only [z8, h2]
    have h1 := Qa t4.2.2.1 c8.le
    have h2 : p2Beta sa0 sb0 (R j0).1.ya (R j0).1.yb (R j0).2.1 * (Z j0 : ℝ) ≤ 3 * ((1 / 3 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ)) := by
      have h2a := Qa hb (Qe (α := ℝ) (Z j0))
      linarith only [h2a, c16]
    linarith only [t4.1, h1, h2]
  have t6 : L (j0 + 1) ≤ 210 * ((2 ^ m₀ : ℕ) : ℝ) := by
    have o8 : (Z (j0 + 1) : ℝ) ≤ ε * (Y (j0 + 1) : ℝ) := by
      dsimp only [Y, Z]; rw [xe.1, xe.2]; exact r5.2.1
    dsimp only [L]; unfold lyapFun; rw [if_pos o8]
    have hV : (lyapV (nd (j0 + 1)) : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds _).2
    have hm := Qh hV so (Qe _) (by norm_num)
    linarith only [hm]
  have d2 := epNdSp orb a4 a0 a5 a7 a6 b0 j1
  have i2 := epSp orb a4 a0 a5 j1
  have b8 := exSnd orb a4 a0 a5 a7 a6 d2.1 d2.2.1
    d2.2.2 i2.2.2.2.2.1 i2.2.2.2.2.2.2
  have b58 := chkTrNd b8.tree_ok
  have i5 := chkNdSp b58
  have f2 := i5.p2 sa1 sb1 m3
  have al : sa1.evalR (R j1).2.1 (R j1).2.2 ≤ 4 := by
    rw [Poly2.evalR_eq_of_noU1 f2.sa_noU1 _ _ 0]
    have hc := sa1.evalR_le_cap i5.q0_pos (by decide : 0 < 1) b8.u0_nonneg b8.u0_le (Qr 0) (by norm_num)
    simp only [QU] at hc
    have hr : (sa1.evalCapNum (R j1).1.q0 1 : ℝ) ≤ 4 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
      have : ((sa1.evalCapNum (R j1).1.q0 1 : ℕ) : ℝ) ≤ ((4 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by exact_mod_cast f2.sa_le4
      push_cast at this; linarith only [this]
    have f9 : (0 : ℝ) < 18 * ((R j1).1.q0 : ℝ) * 1 := by have := i5.q0_pos; positivity
    exact Qc hc (by rw [div_le_iff₀ f9]; linarith only [hr])
  have ee : 1 ≤ sb1.evalR (R j1).2.1 (R j1).2.2 := by
    have h18 : (18 : ℝ) ≤ (sb1.c0 : ℝ) := by exact_mod_cast f2.sb_ge1
    unfold Poly2.evalR
    have ib : 0 ≤ (sb1.c1 : ℝ) * (R j1).2.1 := Qt (Qe _) b8.u0_nonneg
    have ia : 0 ≤ (sb1.c2 : ℝ) * (R j1).2.2 := Qt (Qe _) b8.u1_nonneg
    have b60 : 0 ≤ (sb1.c12 : ℝ) * (R j1).2.1 * (R j1).2.2 := by
      have := b8.u0_nonneg; have := b8.u1_nonneg; positivity
    linarith only [h18, ib, ia, b60]
  have ak : sb1.evalR (R j1).2.1 (R j1).2.2 ≤ 7 := by
    rw [Poly2.evalR_eq_of_noU1 f2.sb_noU1 _ _ 0]
    have hc := sb1.evalR_le_cap i5.q0_pos (by decide : 0 < 1) b8.u0_nonneg b8.u0_le (Qr 0) (by norm_num)
    simp only [QU] at hc
    have hr : (sb1.evalCapNum (R j1).1.q0 1 : ℝ) ≤ 7 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
      have : ((sb1.evalCapNum (R j1).1.q0 1 : ℕ) : ℝ) ≤ ((7 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by exact_mod_cast f2.sb_le7
      push_cast at this; linarith only [this]
    have f9 : (0 : ℝ) < 18 * ((R j1).1.q0 : ℝ) * 1 := by have := i5.q0_pos; positivity
    exact Qc hc (by rw [div_le_iff₀ f9]; linarith only [hr])
  have g7 : ((2 ^ m₁ : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * L j1 := by
    have hZ1 : (Z j1 : ℝ) ≤ ε * (Y j1 : ℝ) := cu.1
    have c13 : (Z j1 : ℝ) ≤ (1 / 1000 : ℝ) * (Y j1 : ℝ) :=
      Qc hZ1 (Qa a6 (Qe _))
    have c50 : ((2 ^ m₁ : ℕ) : ℝ) ≤ 5 * (Y j1 : ℝ) := by
      rw [v6]
      have h1 := Qa al (Qe (α := ℝ) (Y j1))
      have h2 := Qa ak (Qe (α := ℝ) (Z j1))
      linarith only [h1, h2, c13]
    have q8 := tenMaxLy (by linarith only [a6] : ε ≤ 1) (nd j1) (Y j1) (Z j1)
    have sn : (Y j1 : ℝ) ≤ max (Y j1 : ℝ) (Z j1 : ℝ) := Ql _ _
    dsimp only [L]; linarith only [c50, q8, sn]
  have v8 : ((2 ^ m₁ : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) →
      (if isS12 (nd j1) then (4 : ℝ) else 1) * ((2 ^ m₁ : ℕ) : ℝ) ≤
      (if isS12 (nd j0) then (4 : ℝ) else 1) * ((2 ^ m₀ : ℕ) : ℝ) := λ qb ↦ by
    split_ifs <;> linarith only [qb, c8]
  have j5 : ∀ j, j0 < j → j ≤ j1 → (Y j : ℝ) ≤ 21 * ((2 ^ m₀ : ℕ) : ℝ) := λ j hj1 hj2 ↦ by
    have q8 := tenMaxLy (by linarith only [a6] : ε ≤ 1) (nd j) (Y j) (Z j)
    have hm := ab (j0 + 1) j (by omega) (by omega) hj2
    have hYl : (Y j : ℝ) ≤ max (Y j : ℝ) (Z j : ℝ) := Ql _ _
    dsimp only [L] at hm; linarith only [q8, hm, hYl, t6]
  set t := j1 - (j0 + 1)
  by_cases bz : 800 ≤ t ∨
      (∃ j, j0 + 1 ≤ j ∧ j < j1 ∧
        (ε * (Y j : ℝ) < (Z j : ℝ) ∨ D j = 0 ∨ (R j).1.p2Data.isSome = true))
  · exact v8 (regP2C0 orb a4 a0 a5 a7 n7 c6 b0
      x3 r5 cu w9 go ab t6 g7 j5 bz)
  push Not at bz
  rcases bz with ⟨co, ie⟩
  have d3 : ∀ j, j0 + 1 ≤ j → j < j1 → (Z j : ℝ) ≤ ε * (Y j : ℝ) := λ j h1 h2 ↦ (ie j h1 h2).1
  have f1 : ∀ j, j0 + 1 ≤ j → j < j1 → 1 ≤ D j := λ j h1 h2 ↦ by have := (ie j h1 h2).2.1; omega
  have f6 : ∀ j, j0 + 1 ≤ j → j < j1 → (R j).1.p2Data = none := λ j h1 h2 ↦ by
    have := (ie j h1 h2).2.2; cases h : (R j).1.p2Data <;> simp_all
  have b5 : ∀ r < t,
      let j := j0 + 1 + r
      nd (j + 1) = nxtT (R j).1 (orbA a b K0 N₁ (ep j + D j + 1)) ∧
      orbA a b K0 N₁ (ep j + D j + 1) ∈ ibEdges (R j).1.cur ∧
      (lyapV (nd (j + 1)) : ℝ) * (R j).1.ya.evalR (R j).2.1 (R j).2.2 ≤ (lyapV (nd j) : ℝ) ∧
      (R j).1.yb.evalR (R j).2.1 (R j).2.2 ≤ 27 / 5 ∧
      (R j).1.ya.evalR (R j).2.1 (R j).2.2 * mAnyR (nd (j + 1)) ≤ mAnyR (nd j) ∧
      isS12 (nd (j + 1)) = false := λ r hr ↦ by
    set j := j0 + 1 + r
    have hy : (Z (j + 1) : ℝ) ≤ ε * (Y (j + 1) : ℝ) := by
      by_cases b2 : j + 1 = j1
      · rw [b2]; exact cu.1
      · exact d3 (j + 1) (by omega) (by omega)
    exact regP2ChS orb a4 a0 a5 a7 a6 b0 j
      (d3 j (by omega) (by omega)) hy (f1 j (by omega) (by omega)) (f6 j (by omega) (by omega))
  have oh          : isS12 (nd j1) = false := by
    by_cases ht0 : t = 0
    · have b78 : j1 = j0 + 1 := by omega
      rw [b78]
      have u3 : orbA a b K0 N₁ (ep j0 + D j0 + 1) ∈ ibEdges (R j0).1.cur := by
        rw [cq.cur_eq]; exact (t1 (ep j0 + D j0)).2.2.1 ed.2.2.2.2.2.1
      have rf : nd (j0 + 1) = nxtT (R j0).1 (orbA a b K0 N₁ (ep j0 + D j0 + 1)) := by
        dsimp [nd, epNd, nxtT]; rw [Qz r5.2.1, Qz r5.1]
      rw [rf]; exact (e25.p2 sa0 sb0 cx).no_s12 _ u3
    · have p5 := (b5 (t - 1) (by omega)).2.2.2.2.2
      rwa [show j0 + 1 + (t - 1) + 1 = j1 by omega] at p5
  let wStep : ℕ → ℝ := λ r ↦ (R (j0 + 1 + r)).1.ya.evalR (R (j0 + 1 + r)).2.1 (R (j0 + 1 + r)).2.2
  let wProd : ℕ → ℝ := λ r ↦ p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range r, wStep i)
  have d9        : ∀ r ≤ t, 0 ≤ wProd r := λ r hr ↦
    Qt         t4.2.1 (ZL                 λ   i hi ↦  by
      have hi' : i < t := by rw [Qj] at hi; omega
      have b1 := epNdSp orb a4 a0 a5 a7 a6 b0 (j0 + 1 + i)
      have b9 := epSp orb a4 a0 a5 (j0 + 1 + i)
      have a9 := exSnd orb a4 a0 a5 a7 a6 b1.1 b1.2.1
        b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
      exact (R (j0 + 1 + i)).1.ya.evalR_nonneg a9.u0_nonneg a9.u1_nonneg)
  have xn       : ∀ r ≤ t, wProd r * mAnyR (nd (j0 + 1 + r)) ≤
      p2Alpha sa0 (R j0).1.ya (R j0).2.1 * mAnyR (nd (j0 + 1)) := by
    intro r hr
    induction r with
    | zero => simp [wProd]
    | succ r ih =>
      have b6 := ih (by omega)
      have i8 := (b5 r (by omega)).2.2.2.2.1
      have d8 : wProd (r + 1) = wProd r * wStep r := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      rw [d8, mul_assoc]
      exact Qc (Qb i8 (d9 r (by omega))) b6
  let Mg : ℝ := wProd t * sa1.evalR (R j1).2.1 (R j1).2.2
  have t5         : Mg ≤ wProd t * mAnyR (nd j1) := by
    have tq : sa1.evalR (R j1).2.1 (R j1).2.2 ≤ mAnyR (nd j1) := by
      rw [Poly2.evalR_eq_of_noU1 f2.sa_noU1 _ _ 0]
      have hc := sa1.evalR_le_cap i5.q0_pos (by decide : 0 < 1) b8.u0_nonneg b8.u0_le (Qr 0) (by norm_num)
      simp only [QU] at hc
      have hmr : ((sa1.evalCapNum (R j1).1.q0 1 * 315 : ℕ) : ℝ) ≤ ((mAnyNum (nd j1) * 18 * (R j1).1.q0 : ℕ) : ℝ) := by
        exact_mod_cast f2.sa_le_mAny
      push_cast at hmr
      have v4 := i5.q0_pos
      exact Qc hc (by unfold mAnyR; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hmr])
    exact Qb tq (d9 t (Qr t))
  have az : Mg ≤ p2Alpha sa0 (R j0).1.ya (R j0).2.1 * mAnyR (nd (j0 + 1)) := by
    have h1 := xn t (Qr t)
    rw [show j0 + 1 + t = j1 by omega] at h1
    exact Qc t5 h1
  have fs : |((2 ^ m₁ : ℕ) : ℝ) - Mg * ((2 ^ m₀ : ℕ) : ℝ)| ≤ 10 ^ 8 * ε * ((2 ^ m₀ : ℕ) : ℝ) :=
    regP2ChP orb a4 a0 a5 a7 a6 b0 x3 co cu.1 d3 j5
      z8 t4.1 t4.2.2.2.1 v6 al ak
      (λ r hr ↦ ⟨(b5 r hr).2.2.1, (b5 r hr).2.2.2.1⟩)
  rcases t4.2.2.2.2 with bj | ⟨_hneg_beta, xk⟩
  · have nq : Mg ≤ 8 := by
      have hm4 : mAnyR (nd (j0 + 1)) ≤ 4 := by
        unfold mAnyR; have : (mAnyNum (nd (j0 + 1)) : ℝ) ≤ 1260 := by exact_mod_cast mAnyNum_le _
        linarith only [this]
      have hm := Qh t4.2.2.1 hm4 (by unfold mAnyR; positivity) (by norm_num)
      linarith only [az, hm]
    exact v8 (regP2BrA orb a4 a0 a5 t9 sw a7 a6 dw b0
      x3 co cx m3 v6 ee t4.1 bj nq fs)
  · have r6          : |((2 ^ m₁ : ℕ) : ℝ) - Mg * ((2 ^ m₀ : ℕ) : ℝ)| ≤ (1 / 200 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) :=
      Qc fs (Qa jv c8.le)
    have wo : orbA a b K0 N₁ (ep j0 + D j0 + 1) ∈ ibEdges (R j0).1.cur := by
      rw [cq.cur_eq]; exact (t1 (ep j0 + D j0)).2.2.1 ed.2.2.2.2.2.1
    have b64 : nd (j0 + 1) = nxtT (R j0).1 (orbA a b K0 N₁ (ep j0 + D j0 + 1)) := by
      dsimp [nd, epNd, nxtT]; rw [Qz r5.2.1, Qz r5.1]
    have a05 := xk (orbA a b K0 N₁ (ep j0 + D j0 + 1)) wo
    rw [← b64] at a05
    rw [oh]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have bc : Mg < 198 / 100 →
        ((2 ^ m₁ : ℕ) : ℝ) ≤ (if isS12 (nd j0) then (4 : ℝ) else 1) * ((2 ^ m₀ : ℕ) : ℝ) := λ d0 ↦ by
      have kb := (Za.1 r6).2
      have e32 : ((2 ^ m₁ : ℕ) : ℝ) < 2 * ((2 ^ m₀ : ℕ) : ℝ) := by
        have hm := Xh d0 c8
        linarith only [kb, hm, c8]
      have xw := pow_two_ratio_le_one_of_lt_two e32
      split_ifs <;> linarith only [xw, c8]
    rcases a05 with bo | ⟨wq, hle4⟩ | ⟨mh, dc⟩
    · exact bc (QI az bo)
    · rw [wq]; simp only [↓reduceIte]
      have kb := (Za.1 r6).2
      have hM4 : Mg ≤ 4 := Qc az hle4
      have h1 := Qa hM4 c8.le
      exact pow_two_ratio_le_four_of_lt_eight (by linarith only [kb, h1, c8])
    · have e09 := regP2Lp orb a4 a0 a5 a7 a6 b0 x3 m3
        d3 f1 f6
        (λ r hr ↦ ⟨(b5 r hr).1, (b5 r hr).2.1, (b5 r hr).2.2.2.2.1⟩)
        t5 mh dc
      rcases e09 with bo | ⟨pe, mp⟩
      · exact bc bo
      · exfalso
        change 201 / 100 ≤ Mg at pe
        change Mg ≤ 399 / 100 at mp
        have h1 := (Za.1 r6).1
        have h2 := (Za.1 r6).2
        have xu := Qa pe c8.le
        have yc := Qa mp c8.le
        exact not_pow_two_between_two_and_four (m₀ := m₀) (m₁ := m₁) (by linarith only [h1, xu, c8])
          (by linarith only [h2, yc, c8])
theorem not_escapingOrbit {a b : ℕ} (orb : EscOrb a b) : False := by
  obtain ⟨Δ₁, t9, sw⟩ := exists_delta1
  let Δ : ℝ := min Δ₁ (1 / 100)
  have f08 : 0 < Δ := lt_min t9 (by norm_num)
  let ε : ℝ := min (1 / 1000000) (Δ / (2 * 10 ^ 8))
  have a7 : 0 < ε := lt_min (by norm_num) (by positivity)
  have n7 : ε ≤ 1 / 1000000 := Xx _ _
  have g4 : ε ≤ 1 / 1000 := Qc n7 (by norm_num)
  have dw : 10 ^ 8 * ε ≤ min Δ₁ (1 / 100) / 2 := by
    have h1 : ε ≤ Δ / (2 * 10 ^ 8) := ZN _ _
    dsimp only [Δ] at h1 ⊢
    linarith
  let K0 : ℕ := max 5 (Nat.ceil ((10 ^ 8 : ℝ) / ε))
  have a4 : 5 ≤ K0 := Ql _ _
  have c6 : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ) := by
    have h1 : (Nat.ceil ((10 ^ 8 : ℝ) / ε) : ℝ) ≤ (K0 : ℝ) := Nat.cast_le.2 (Qk 5 _)
    exact Qc (X3 _) h1
  obtain ⟨N_u0, d46, b59⟩ := exists_N1_no_u0_sm orb K0
  obtain ⟨N_gt5, _, yd⟩ := orb.unbounded 5
  let N₁ : ℕ := max N_u0 N_gt5
  have a0 : orb.N₀ ≤ N₁ := Qc d46 (Ql _ _)
  have a5 : ∀ n ≥ N₁, ¬ (IsSm K0 (sumAt a b n) ∧
      (StInv K0 (term a b n) (term a b (n + 1)) .U0_0 ∨
       StInv K0 (term a b n) (term a b (n + 1)) .U0_p1 ∨
       StInv K0 (term a b n) (term a b (n + 1)) .U0_p2)) :=
    λ n hn ↦ b59 n (Qc (Ql _ _) hn)
  have b0 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)) :=
    λ n hn ↦ yd n (Qc (Qk _ _) hn)
  set e := regP2Seq orb a4 a0 a5 a7 g4 c6 b0
  set ep := epIdx orb a4 a0 a5
  set nd := epNd orb a4 a0 a5 ε
  set D : ℕ → ℕ := λ j ↦ nxtIb orb a4 a0 a5 (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := λ j ↦ exSym a b K0 N₁ (nd j) (ep j) (D j)
  have v9 : ∀ k, isRegP2 orb a4 a0 a5 ε (e k) := by
    intro k; cases k with
    | zero => exact (nxtRP2Sp orb a4 a0 a5 a7 g4 c6 b0 0).2.1
    | succ k => exact (nxtRP2Sp orb a4 a0 a5 a7 g4 c6 b0 (e k + 1)).2.1
  have a07 : ∀ k, e k < e (k + 1) := λ k ↦ by
    have h1 := (nxtRP2Sp orb a4 a0 a5 a7 g4 c6 b0 (e k + 1)).1
    change e k < nxtRP2 orb a4 a0 a5 a7 g4 c6 b0 (e k + 1)
    omega
  have vc : ∀ k j, e k < j → j < e (k + 1) → ¬ isRegP2 orb a4 a0 a5 ε j := λ k j h1 h2 ↦
    (nxtRP2Sp orb a4 a0 a5 a7 g4 c6 b0 (e k + 1)).2.2 j (by omega) h2
  have d15   : ∀ k, ∃ (m : ℕ) (sa sb : Poly2),
      (R (e k)).1.p2Data = some (sa, sb) ∧
      ((2 ^ m : ℕ) : ℝ) = sa.evalR (R (e k)).2.1 (R (e k)).2.2 * (term a b (N₁ + ep (e k)) : ℝ) +
        sb.evalR (R (e k)).2.1 (R (e k)).2.2 * (term a b (N₁ + ep (e k) + 1) : ℝ) := by
    intro k
    obtain ⟨_, _, sa, sb, g2, _⟩ := v9 k
    have b1 := epNdSp orb a4 a0 a5 a7 g4 b0 (e k)
    have b9 := epSp orb a4 a0 a5 (e k)
    have a9 := exSnd orb a4 a0 a5 a7 g4 b1.1 b1.2.1
      b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
    obtain ⟨m, _, md⟩ := a9.p2_eq sa sb g2
    exact ⟨m, sa, sb, g2, md⟩
  choose mk sak sbk kt bn using d15
  let Ψ : ℕ → ℝ := λ k ↦
    (if isS12 (nd (e k)) then (4 : ℝ) else 1) * ((2 ^ mk k : ℕ) : ℝ)
  have a99 : ∀ k, Ψ (k + 1) ≤ Ψ k := λ k ↦
    regP2Step orb a4 a0 a5 t9 sw a7 n7 dw c6 b0
      (a07 k) (v9 k) (v9 (k + 1)) (vc k) (kt k) (bn k) (kt (k + 1)) (bn (k + 1))
  have a98 : ∀ k, Ψ k ≤ Ψ 0 := by
    intro k
    induction k with
    | zero => exact Qr _
    | succ k ih => exact Qc (a99 k) ih
  have ny : ∀ k, ((2 ^ mk k : ℕ) : ℝ) ≤ Ψ 0 := λ k ↦ by
    have h1 : ((2 ^ mk k : ℕ) : ℝ) ≤ Ψ k := by
      dsimp only [Ψ]
      split_ifs <;> linarith [show (0 : ℝ) < ((2 ^ mk k : ℕ) : ℝ) by positivity]
    exact Qc h1 (a98 k)
  have yi       : ∀ j ≥ e 0, ∃ k, e k ≤ j ∧ j < e (k + 1) := by
    intro j hj
    have d17 : ∀ k, e 0 + k ≤ e k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => have := a07 k; omega
    let S_k : Set ℕ := { k | j < e (k + 1) }
    have d5 : S_k.Nonempty := ⟨j, by show j < e (j + 1); have := d17 (j + 1); omega⟩
    let k := WellFounded.min Nat.lt_wfRel.wf S_k d5
    have d05 : j < e (k + 1) := Zb Nat.lt_wfRel.wf S_k d5
    have d06 : e k ≤ j := by
      cases o9 : k with
      | zero => exact hj
      | succ k' =>
        by_contra d0; push Not at d0
        have a64 : k' < k := by rw [o9]; exact XI k'
        exact QS Nat.lt_wfRel.wf S_k (by show j < e (k' + 1); exact d0) a64
    exact ⟨k, d06, d05⟩
  have ri         : ∀ j ≥ e 0,
      max (term a b (N₁ + ep j) : ℝ) (term a b (N₁ + ep j + 1) : ℝ) ≤ 1000000 * Ψ 0 := by
    intro j hj
    obtain ⟨k, d1, d0⟩ := yi j hj
    by_cases hje : j = e k
    · subst hje
      obtain ⟨rd, _, sa', sb', kv, e61⟩ := v9 k
      have b2 : sa' = sak k ∧ sb' = sbk k := by
        have : some (sa', sb') = some (sak k, sbk k) := kv.symm.trans (kt k)
        exact Prod.mk.inj (Option.some.inj this)
      rw [b2.1, b2.2, ← bn k] at e61
      have sn : (term a b (N₁ + ep (e k)) : ℝ) ≤ 1000000 * Ψ 0 := by linarith [ny k]
      have d35 : (term a b (N₁ + ep (e k) + 1) : ℝ) ≤ 1000000 * Ψ 0 := by nlinarith
      exact Zx sn d35
    ·
      have q8 := tenMaxLy (by linarith : ε ≤ 1) (nd j)
        (term a b (N₁ + ep j)) (term a b (N₁ + ep j + 1))
      have a85     : ∀ d_step, e k + 1 + d_step < e (k + 1) →
          lyapFun ε (nd (e k + 1 + d_step)) (term a b (N₁ + ep (e k + 1 + d_step))) (term a b (N₁ + ep (e k + 1 + d_step) + 1)) ≤
          lyapFun ε (nd (e k + 1)) (term a b (N₁ + ep (e k + 1))) (term a b (N₁ + ep (e k + 1) + 1)) := by
        intro d_step
        induction d_step with
        | zero => intro _; simp
        | succ d_step ih =>
          intro g59
          have b6 := ih (by omega)
          have hc := lyapCtr orb a4 a0 a5 a7 g4 c6 b0
            (e k + 1 + d_step) (vc k (e k + 1 + d_step) (by omega) (by omega))
          have o1 : 0 ≤ lyapFun ε (nd (e k + 1 + d_step)) (term a b (N₁ + ep (e k + 1 + d_step)))
              (term a b (N₁ + ep (e k + 1 + d_step) + 1)) :=
            Qc (by positivity) (tenMaxLy (by linarith) _ _ _)
          change lyapFun ε (nd (e k + 1 + d_step + 1)) (term a b (N₁ + ep (e k + 1 + d_step + 1)))
              (term a b (N₁ + ep (e k + 1 + d_step + 1) + 1)) ≤ _
          linarith only [hc, b6, o1]
      have e67 : lyapFun ε (nd j) (term a b (N₁ + ep j)) (term a b (N₁ + ep j + 1)) ≤
          lyapFun ε (nd (e k + 1)) (term a b (N₁ + ep (e k + 1))) (term a b (N₁ + ep (e k + 1) + 1)) := by
        obtain ⟨d_step, d24⟩ := Zy (show e k + 1 ≤ j by omega)
        rw [d24]; exact a85 d_step (by omega)
      have b1 := epNdSp orb a4 a0 a5 a7 g4 b0 (e k)
      have b9 := epSp orb a4 a0 a5 (e k)
      have a9 := exSnd orb a4 a0 a5 a7 g4 b1.1 b1.2.1
        b1.2.2 b9.2.2.2.2.1 b9.2.2.2.2.2.2
      have c63 : (term a b (N₁ + ep (e k + 1)) : ℝ) =
          (R (e k)).1.ya.evalR (R (e k)).2.1 (R (e k)).2.2 * (term a b (N₁ + ep (e k)) : ℝ) +
          (R (e k)).1.yb.evalR (R (e k)).2.1 (R (e k)).2.2 * (term a b (N₁ + ep (e k) + 1) : ℝ) := by
        rw [show N₁ + ep (e k + 1) = N₁ + ep (e k) + D (e k) + 1 by have := b9.2.2.2.1; dsimp [ep, D]; omega]
        exact a9.y_eq
      have mw := p2_node_decomp (chkTrNd a9.tree_ok) (kt k) a9.u0_nonneg a9.u0_le
        c63 (bn k)
      have vu : (term a b (N₁ + ep (e k)) : ℝ) ≤ 1000000 * ((2 ^ mk k : ℕ) : ℝ) := by
        obtain ⟨_, _, sa', sb', kv, mj⟩ := v9 k
        have b2 : sa' = sak k ∧ sb' = sbk k := Prod.mk.inj (Option.some.inj (kv.symm.trans (kt k)))
        rw [b2.1, b2.2, ← bn k] at mj; exact mj
      have z8 : (term a b (N₁ + ep (e k) + 1) : ℝ) ≤ 1000000 * ε * ((2 ^ mk k : ℕ) : ℝ) := by
        have := (v9 k).1; nlinarith
      have q4     : (term a b (N₁ + ep (e k + 1)) : ℝ) ≤ 5 * ((2 ^ mk k : ℕ) : ℝ) := by
        have hb := (Za.1 mw.2.2.2.1).2
        have h2p : (0 : ℝ) < ((2 ^ mk k : ℕ) : ℝ) := by positivity
        have e58 : (0 : ℝ) ≤ (term a b (N₁ + ep (e k) + 1) : ℝ) := Qe _
        have h1 := Qa mw.2.2.1 h2p.le
        have hZ1 : (term a b (N₁ + ep (e k) + 1) : ℝ) ≤ ((2 ^ mk k : ℕ) : ℝ) := by
          have := Qa n7 h2p.le
          linarith only [z8, this]
        have h2 : p2Beta (sak k) (sbk k) (R (e k)).1.ya (R (e k)).1.yb (R (e k)).2.1 *
            (term a b (N₁ + ep (e k) + 1) : ℝ) ≤ 3 * ((2 ^ mk k : ℕ) : ℝ) :=
          Qc (Qa hb e58) (by linarith only [hZ1])
        linarith only [mw.1, h1, h2]
      have c28 : lyapFun ε (nd (e k + 1)) (term a b (N₁ + ep (e k + 1))) (term a b (N₁ + ep (e k + 1) + 1)) ≤
          350 * Ψ 0 := by
        have o8 : (term a b (N₁ + ep (e k + 1) + 1) : ℝ) ≤ ε * (term a b (N₁ + ep (e k + 1)) : ℝ) := by
          have := (v9 k).2.1
          have h1 : N₁ + ep (e k + 1) = N₁ + ep (e k) + D (e k) + 1 := by have := b9.2.2.2.1; dsimp [ep, D]; omega
          have h2 : N₁ + ep (e k + 1) + 1 = N₁ + ep (e k) + D (e k) + 2 := by omega
          rw [h2, h1]; exact this
        unfold lyapFun; rw [if_pos o8]
        have hV : (lyapV (nd (e k + 1)) : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds _).2
        have d38 : (term a b (N₁ + ep (e k + 1)) : ℝ) ≤ 5 * Ψ 0 := by linarith only [q4, ny k]
        have b3 := Qh hV d38 (Qe (α := ℝ) (term a b (N₁ + ep (e k + 1)))) (by norm_num)
        linarith only [b3]
      have b00 : 0 ≤ Ψ 0 := Qc (by positivity) (ny 0)
      linarith only [q8, e67, c28, b00]
  have kc       : ∀ n ≥ N₁ + ep (e 0), (term a b n : ℝ) ≤ 12000000 * Ψ 0 := by
    intro n hn
    have b87 : ∀ d, ep (e 0) + d ≤ ep (e 0 + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have b9 := epSp orb a4 a0 a5 (e 0 + d)
        have h1 : ep (e 0 + d + 1) = ep (e 0 + d) + D (e 0 + d) + 1 := b9.2.2.2.1
        rw [show e 0 + (d + 1) = e 0 + d + 1 by omega, h1]
        omega
    let S_j : Set ℕ := { j | e 0 ≤ j ∧ n < N₁ + ep (j + 1) }
    have d5 : S_j.Nonempty := ⟨e 0 + n, Nat.le_add_right (e 0) n, by
      show n < N₁ + ep (e 0 + n + 1)
      have := b87 (n + 1)
      rw [show e 0 + (n + 1) = e 0 + n + 1 by omega] at this
      omega⟩
    let j := WellFounded.min Nat.lt_wfRel.wf S_j d5
    have ux : e 0 ≤ j ∧ n < N₁ + ep (j + 1) := Zb Nat.lt_wfRel.wf S_j d5
    have g34   : N₁ + ep j ≤ n := by
      by_cases hj0 : j = e 0
      · rw [hj0]; exact hn
      · by_contra d0; push Not at d0
        exact QS Nat.lt_wfRel.wf S_j
          (show j - 1 ∈ S_j from ⟨by omega, by rwa [Qo (by omega)]⟩) (show j - 1 < j by omega)
    have b9 := epSp orb a4 a0 a5 j
    have gb := epGlobBd orb a4 a0 a5 a7 g4 b0 j
    have qs : n - (N₁ + ep j) ≤ D j := by
      have : ep (j + 1) = ep j + D j + 1 := b9.2.2.2.1
      have := ux.2
      omega
    have b24 := gb.2.2 (n - (N₁ + ep j)) qs
    rw [show N₁ + ep j + (n - (N₁ + ep j)) = n by omega] at b24
    have hmb := ri j ux.1
    nlinarith
  obtain ⟨N_big, _, aw⟩ := orb.unbounded (Nat.ceil (12000000 * Ψ 0) + 1)
  let n := max N_big (N₁ + ep (e 0))
  have n0 := aw n (Ql _ _)
  have e54 := kc n (Qk _ _)
  have e53 := kc (n + 1) (Qc (Qk _ _) (X2 _))
  have b68 : (max (term a b n) (term a b (n + 1)) : ℝ) ≤ 12000000 * Ψ 0 := by
    push_cast; exact Zx e54 e53
  have a02 : ((Nat.ceil (12000000 * Ψ 0) + 1 : ℕ) : ℝ) < (max (term a b n) (term a b (n + 1)) : ℝ) := by
    exact_mod_cast n0
  have a11 : 12000000 * Ψ 0 ≤ (Nat.ceil (12000000 * Ψ 0) : ℝ) := X3 _
  rw [Nat.cast_add, QU] at a02
  linarith only [a02, b68, a11]
theorem main_proof :
    ∀ first second : ℕ, 0 < first → 0 < second →
      ∃ start period : ℕ, 0 < period ∧
        ∀ n ≥ start, term first second (n + period) = term first second n := by
  intro first second h1 h2
  by_contra i7
  obtain ⟨orb⟩ := escaping_of_not_periodic first second h1 h2 i7
  exact not_escapingOrbit orb
end A117339Proof

-- Step proof (proverF2r for @YevhenDiachenko0): the copied periodicity theorem bounds every term, so every sum s is bounded.
namespace F2rA117339

/-- An eventually periodic sequence is bounded by the sum of its values before the end
of the first period. -/
theorem bounded_of_periodic (f : ℕ → ℕ) (start period : ℕ) (hp : 0 < period)
    (h : ∀ n ≥ start, f (n + period) = f n) :
    ∀ n, f n ≤ ∑ k ∈ Finset.range (start + period), f k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < start + period
    · exact Finset.single_le_sum (λ i _ ↦ Xz (f i)) (Qj.mpr hn)
    · have h1 : n = (n - period) + period := by omega
      rw [h1, h (n - period) (by omega)]
      exact ih (n - period) (by omega)

end F2rA117339

open OMA.S_oeis_a117339 in
theorem OMA.solution : OMA.R_oeis_a117339_R3.H1 := by
  intro a b ha hb _
  obtain ⟨st, per, bk, zu⟩ := A117339Proof.main_proof a b ha hb
  refine ⟨2 * ∑ k ∈ Finset.range (st + per), term a b k, λ i ↦ ?_⟩
  intro s q e21 aw
  clear aw e21
  have h1 := F2rA117339.bounded_of_periodic (term a b) st per bk zu i
  have h2 := F2rA117339.bounded_of_periodic (term a b) st per bk zu (i + 1)
  show term a b i + term a b (i + 1) ≤ 2 * ∑ k ∈ Finset.range (st + per), term a b k
  rw [two_mul]
  exact Nat.add_le_add h1 h2
