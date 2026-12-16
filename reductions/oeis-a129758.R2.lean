import OMAStatements.S_oeis_a129758

/-!
Credit: @vick33, Codex. Source: https://oeis.org/A129758.
Primes lacking a short centered progression form a three-progression-free
set in every short interval. We use only a weak dyadic consequence of the
ordinary quantitative Roth theorem (Bloom–Sisask, arXiv:2309.02353), and
an elementary Chebyshev bound on prime indices.
-/

namespace OMA.R_oeis_a129758_R2

open Finset OMA.S_oeis_a129758

theorem prime_good (i : ℕ) : (prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem prime_monotone : Monotone prime :=
  fun _ _ h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right h 1)

theorem prime_inj_Icc {a b : ℕ} (ha : 1 ≤ a) :
    Set.InjOn prime (Finset.Icc a b : Finset ℕ) := by
  intro i hi j hj eq
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq
  have hi' := (Finset.mem_Icc.mp hi).1
  have hj' := (Finset.mem_Icc.mp hj).1
  change i-1 = j-1 at h
  omega

theorem a_le (i : ℕ) : a i ≤ prime i :=
  (Nat.findGreatest_le (P := fun p : ℕ => p.Prime ∧ (2*prime i-p).Prime) (prime i-1)).trans
    (Nat.sub_le _ _)

theorem block_estimate (n t V : ℕ) (hV : prime (n+2) ≤ V)
    (hroth : ∀ (b : ℕ) (T : Finset ℕ), T ⊆ Ico b (b+2^t) →
      (∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u+w=2*v → u=v) →
      T.card * (t+1)^4 ≤ 2^t) :
    (((Icc 3 n).filter (fun i => 2^t < prime i - a i)).card) * (t+1)^4 ≤ V+2^t := by
  classical
  let Q : ℕ := 2^t
  have hQ : 0 < Q := by positivity
  let I := (Icc 3 n).filter fun i => Q < prime i - a i
  let B := I.image prime
  let block := fun j : ℕ => B.filter fun p => p / Q = j
  have memB {p : ℕ} (hp : p ∈ B) :
      p.Prime ∧ p ≤ V ∧ ∃ i ∈ I, prime i = p := by
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hp
    obtain ⟨hIi, _⟩ := Finset.mem_filter.mp hi
    have hh := (mem_Icc.mp hIi).2
    exact ⟨e ▸ prime_good i, e ▸ (prime_monotone (show i≤n+2 by omega)).trans hV, i,hi,e⟩
  have hbin (j : ℕ) : block j ⊆ Ico (j*Q) (j*Q+Q) := by
    intro p hp
    have h := (mem_filter.mp hp).2
    change p/Q=j at h
    have low := Nat.div_mul_le_self p Q
    have up := Nat.mod_lt p hQ
    have add := Nat.mod_add_div p Q
    rw [h] at low add
    rw [Nat.mul_comm Q j] at add
    exact mem_Ico.mpr ⟨low,by omega⟩
  have noAff (j u v w : ℕ) (hu : u ∈ block j) (hv : v ∈ block j)
      (hw : w ∈ block j) (huv : u<v) (e : u+w=2*v) : False := by
    obtain ⟨i, hi, hvi⟩ := (memB (mem_filter.mp hv).1).2.2
    have hup := (memB (mem_filter.mp hu).1).1
    have hwp := (memB (mem_filter.mp hw).1).1
    have ha : u ≤ a i := Nat.le_findGreatest (show u≤prime i-1 by omega)
      ⟨hup,by simpa only [show 2*prime i-u=w by omega] using hwp⟩
    have hbad := (mem_filter.mp hi).2
    have h1 := (mem_Ico.mp (hbin j hu)).1
    have h2 := (mem_Ico.mp (hbin j hv)).2
    omega
  have bound (j : ℕ) : (block j).card * (t+1)^4 ≤ Q := by
    apply hroth (j*Q) _ (hbin j)
    intro u hu v hv w hw e
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact noAff j u v w hu hv hw h e
    · exact noAff j w v u hw hv hu (by omega) (by omega)
  let J := range (V/Q+1)
  have incl : B ⊆ J.biUnion block := by
    intro p hp
    exact mem_biUnion.mpr ⟨p/Q,mem_range.mpr (by
      have h : p/Q ≤ V/Q := Nat.div_le_div_right (memB hp).2.1; omega),mem_filter.mpr ⟨hp,rfl⟩⟩
  have ncard : B.card = I.card :=
    Finset.card_image_iff.mpr ((prime_inj_Icc (a:=3) (b:=n) (by omega)).mono (by
      intro i hi; exact (mem_filter.mp hi).1))
  change I.card * (t+1)^4 ≤ V+Q
  rw [← ncard]
  calc
    B.card * (t+1)^4 ≤ (∑ j ∈ J, (block j).card) * (t+1)^4 :=
      Nat.mul_le_mul_right _ ((card_le_card incl).trans card_biUnion_le)
    _ = ∑ j ∈ J, (block j).card * (t+1)^4 := sum_mul _ _ _
    _ ≤ ∑ _j ∈ J, Q := sum_le_sum (fun j _ => bound j)
    _ ≤ V+Q := by simp [J, Nat.add_mul]; exact Nat.div_mul_le_self _ _

theorem endpoints {n : ℕ} (hn : 2 ≤ n) :
    (∑ i ∈ Icc 1 n, prime (i+2)) =
      (∑ i ∈ Icc 3 n, prime i) + prime (n+1) + prime (n+2) := by
  induction n, hn using Nat.le_induction with
  | base => simp [sum_Icc_succ_top]
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), sum_Icc_succ_top (by omega : 3 ≤ n+1), ih]

theorem denom_growth (n : ℕ) :
    n^2 ≤ 2*(∑ i ∈ Icc 1 n, prime (i+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    have h : n+2 ≤ prime (n+1+2) := by
      simpa [prime] using (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (n+2)
    nlinarith

theorem total_budget (n t C : ℕ) (hn : 2 ≤ n) (hsize : 4^t ≤ n)
    (hV : prime (n+2) ≤ C*4^t*(t+1))
    (hroth : ∀ (b : ℕ) (T : Finset ℕ), T ⊆ Ico b (b+2^t) →
      (∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u+w=2*v → u=v) →
      T.card * (t+1)^4 ≤ 2^t) :
    let A := ∑ i ∈ Icc 3 n, a i
    let D := ∑ i ∈ Icc 1 n, prime (i+2)
    A ≤ D ∧ (D-A)*(t+1) ≤ (C*(C+1)+2*C+1)*n^2 := by
  classical
  let I := Icc 3 n
  let V := prime (n+2)
  let Q : ℕ := 2^t
  let T := t+1
  let G := fun i : ℕ => prime i - a i
  let B := I.filter fun i => Q < G i
  let gap := ∑ i ∈ I, G i
  have hQT : T ≤ Q := by
    exact Nat.lt_two_pow_self
  have hQQ : Q*Q ≤ n := by
    change 2^t*2^t ≤ n
    rw [← mul_pow]; exact hsize
  have hQn : Q ≤ n := (Nat.le_mul_of_pos_right _ (show 0<Q by dsimp [Q]; positivity)).trans hQQ
  have hT : 0 < T := by dsimp [T]; omega
  have hT2 : T*T ≤ n := (Nat.mul_le_mul hQT hQT).trans hQQ
  have hV' : V ≤ C*n*T := hV.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsize))
  have hb : B.card * T^4 ≤ V+Q := block_estimate n t V le_rfl hroth
  have hb' : B.card*T^2 ≤ (C+1)*n := by
    apply Nat.le_of_mul_le_mul_right _ hT
    calc
      B.card*T^2*T ≤ B.card*T^4 := by
        have h1 : 1 ≤ T := hT
        calc
          _ = B.card*T^3 := by ring
          _ ≤ (B.card*T^3)*T := Nat.le_mul_of_pos_right _ hT
          _ = _ := by ring
      _ ≤ V+Q := hb
      _ ≤ (C+1)*n*T := by nlinarith [Nat.mul_le_mul_left n (show 1≤T from hT)]
  have heq : (∑ i ∈ I, a i) + gap = ∑ i ∈ I, prime i := by
    dsimp [gap]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    exact Nat.add_sub_of_le (a_le i)
  have hg : gap ≤ n*Q + B.card*V := by
    calc
      gap ≤ ∑ i ∈ I, (Q + if Q < G i then V else 0) := by
        apply sum_le_sum
        intro i hi
        have hni := (mem_Icc.mp hi).2
        have hpi : prime i ≤ V := prime_monotone (by omega : i ≤ n+2)
        by_cases h : Q < G i
        · have hg : G i ≤ V := (Nat.sub_le _ _).trans hpi
          simp [h]; omega
        · simp [h]; omega
      _ = I.card*Q + B.card*V := by rw [sum_add_distrib, ← sum_filter]; simp [B]
      _ ≤ _ := by
        have hI : I.card ≤ n := by simp [I,Nat.card_Icc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hI) _
  have ep := endpoints hn
  change (∑ i ∈ Icc 1 n, prime (i+2)) = (∑ i ∈ I, prime i) + prime (n+1) + V at ep
  have hl : prime (n+1) ≤ V := prime_monotone (by omega : n+1≤n+2)
  dsimp only
  constructor
  · change (∑ i ∈ I, a i) ≤ _; omega
  · change ((∑ i ∈ Icc 1 n, prime (i+2)) - (∑ i ∈ I, a i))*T ≤ _
    have hdiff : (∑ i ∈ Icc 1 n, prime (i+2)) - (∑ i ∈ I, a i) ≤ n*Q+B.card*V+2*V := by omega
    have hg1 : n*Q*T ≤ n^2 := by nlinarith [Nat.mul_le_mul_left n ((Nat.mul_le_mul_left Q hQT).trans hQQ)]
    have hg2 : B.card*V*T ≤ C*(C+1)*n^2 := by
      calc
        _ ≤ B.card*(C*n*T)*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV')
        _ = C*n*(B.card*T^2) := by ring
        _ ≤ C*n*((C+1)*n) := Nat.mul_le_mul_left _ hb'
        _ = _ := by ring
    have hg3 : 2*V*T ≤ 2*C*n^2 := by
      calc
        _ ≤ 2*(C*n*T)*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV')
        _ = 2*C*n*(T*T) := by ring
        _ ≤ 2*C*n*n := Nat.mul_le_mul_left _ hT2
        _ = _ := by ring
    calc
      _ ≤ (n*Q+B.card*V+2*V)*T := Nat.mul_le_mul_right _ hdiff
      _ ≤ _ := by nlinarith
/-- A weak dyadic prime growth bound, proved by Chebyshev's inequality. -/
def H1 : Prop := ∃ C : ℕ, ∀ n ≥ 2, ∀ t : ℕ, n ≤ 4^(t+1) →
  prime (n+2) ≤ C*4^t*(t+1)

/-- A weak special case of the quantitative Roth theorem of Bloom and Sisask,
    arXiv:2309.02353, Theorem 1. The underlying sets are arbitrary integers
    in an interval, and neither primality nor OEIS is part of this input. -/
def H2 : Prop := ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ (b : ℕ) (T : Finset ℕ), T ⊆ Ico b (b+2^t) →
  (∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u+w=2*v → u=v) →
  T.card * (t+1)^4 ≤ 2^t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129758.main := by
  rintro ⟨C,hC⟩ ⟨t₀,ht₀⟩
  let K := C*(C+1)+2*C+1
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt ((2*(K:ℝ))/ε)
  refine ⟨max 2 (4^max t₀ j), ?_⟩
  intro n hn
  have hn' : 2 ≤ n := (le_max_left _ _).trans hn
  let t := Nat.log 4 n
  have ht : max t₀ j ≤ t := Nat.le_log_of_pow_le (by decide)
    ((le_max_right _ _).trans hn)
  have size := Nat.pow_log_le_self 4 (show n≠0 by omega)
  have upper := Nat.lt_pow_succ_log_self (by decide : 1<4) n
  let A := ∑ i ∈ Icc 3 n, a i
  let D := ∑ i ∈ Icc 1 n, prime (i+2)
  have ha := total_budget n t C hn' size (hC n hn' t upper.le) (ht₀ t ((le_max_left _ _).trans ht))
  change A ≤ D ∧ (D-A)*(t+1) ≤ K*n^2 at ha
  have hd : n^2 ≤ 2*D := denom_growth n
  have hdpos : 0 < D := by nlinarith
  have hcalc : (D-A)*(t+1) ≤ 2*K*D :=
    ha.2.trans ((Nat.mul_le_mul_left K hd).trans_eq (by ring))
  have hr : ((D:ℝ)-(A:ℝ))*((t:ℝ)+1) ≤ 2*(K:ℝ)*(D:ℝ) := by
    have hh : ((D-A : ℕ):ℝ)*((t:ℝ)+1) ≤ 2*(K:ℝ)*(D:ℝ) := by exact_mod_cast hcalc
    rwa [Nat.cast_sub ha.1] at hh
  have hj' : 2*(K:ℝ) < ε*((t:ℝ)+1) := by
    have e := (div_lt_iff₀ hε).mp hj
    have hjt : (j:ℝ) ≤ t := by exact_mod_cast ((le_max_right _ _).trans ht : j ≤ t)
    nlinarith [mul_le_mul_of_nonneg_right hjt hε.le]
  have hD : 0 < (D:ℝ) := by exact_mod_cast hdpos
  have hA : (A:ℝ) ≤ D := by exact_mod_cast ha.1
  change dist ((A:ℝ)/(D:ℝ)) 1 < ε
  rw [Real.dist_eq, abs_of_nonpos (by rw [sub_nonpos, div_le_iff₀ hD]; simpa using hA)]
  have he : ((D:ℝ)-(A:ℝ))*((t:ℝ)+1) < ε*(D:ℝ)*((t:ℝ)+1) :=
    hr.trans_lt ((mul_lt_mul_of_pos_right hj' hD).trans_eq (by ring))
  have hdif : (D:ℝ)-(A:ℝ) < ε*(D:ℝ) :=
    lt_of_mul_lt_mul_right he (by positivity : 0≤(t:ℝ)+1)
  have : ((D:ℝ)-(A:ℝ))/(D:ℝ) < ε := (div_lt_iff₀ hD).mpr hdif
  convert this using 1
  field_simp
  ring

end OMA.R_oeis_a129758_R2
