import OMAStatements.S_oeis_a069198

/-!
Sufficient quantitative alternative to unboundedness: the Collatz-Fibonacci step
with divisor d has multiplicative potential x*y^2 changing by at least 4/d^2.
For the seed (1,6), adjacent pairs are coprime. If there are only finitely many
undivided steps, pick a smallest eventual maximum of adjacent terms; /2 and /3
strictly decrease it within two steps unless the pair is (1,1). In the other
case a prefix frequency inequality drives the potential exponentially to infinity.
Earlier note by @vick33 gives the separate unboundedness-to-divergence reduction.
-/
namespace OMA.R_oeis_a069198_R2
open OMA.S_oeis_a069198 Filter

/-- The sequence never enters the constant primitive fixed point. -/
def H1 : Prop := ∀ n : ℕ, ¬ (a (n+1) = 1 ∧ a (n+2) = 1)

/-- Eventually the number of division-by-three steps is at most five thirds
of the number of undivided steps in the prefix. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
    3 * ((Finset.range n).filter fun i => 3 ∣ a (i+2)+a (i+1)).card ≤
    5 * ((Finset.range n).filter fun i => ¬3 ∣ a (i+2)+a (i+1) ∧ ¬2 ∣ a (i+2)+a (i+1)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069198.main := by
  intro h1 h2
  classical
  let divs (s : ℕ) : ℕ := if 3 ∣ s then 3 else if 2 ∣ s then 2 else 1

  have divs_step (s : ℕ) : divs s * step s = s := by
    unfold divs step
    split_ifs with h3 h2
    · exact Nat.mul_div_cancel' h3
    · exact Nat.mul_div_cancel' h2
    · simp

  have step_pos (s : ℕ) (hs : 0 < s) : 0 < step s := by
    have h := divs_step s
    by_contra! hz
    have : step s = 0 := by omega
    simp_all

  have adjacent_positive (n : ℕ) : 0 < a (n+1) ∧ 0 < a (n+2) := by
    induction n with
    | zero => decide
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [show n+1+2 = n+3 by omega,a]
      exact step_pos _ (by omega)

  have adjacent_coprime (n : ℕ) : Nat.Coprime (a (n+1)) (a (n+2)) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+2 = n+3 by omega,a]
      apply Nat.coprime_iff_gcd_eq_one.mpr
      let g := Nat.gcd (a (n+2)) (step (a (n+2)+a (n+1)))
      have hb : g ∣ a (n+2) := Nat.gcd_dvd_left _ _
      have hc : g ∣ step (a (n+2)+a (n+1)) := Nat.gcd_dvd_right _ _
      have hs : g ∣ a (n+2)+a (n+1) := by
        rw [← divs_step (a (n+2)+a (n+1))]
        exact dvd_mul_of_dvd_right hc _
      have ha : g ∣ a (n+1) := by
        have h := Nat.dvd_sub hs hb
        simpa using h
      have hg := Nat.dvd_gcd ha hb
      rw [ih.gcd_eq_one] at hg
      exact Nat.dvd_one.mp hg

  let potential (n : ℕ) : ℕ := a (n+1) * a (n+2)^2

  let divProd (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, divs (a (i+2)+a (i+1))

  have one_step (n : ℕ) : 4 * potential n ≤ divs (a (n+2)+a (n+1))^2 * potential (n+1) := by
    let x := a (n+1)
    let y := a (n+2)
    let d := divs (y+x)
    let z := step (y+x)
    have hdz : d*z = y+x := divs_step _
    have h : 4*x*y ≤ (x+y)^2 := by
      zify
      nlinarith [sq_nonneg ((x:ℤ)-(y:ℤ))]
    have h' : 4*(x*y^2) ≤ y*(x+y)^2 := by
      calc
        _ = y*(4*x*y) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h
    rw [show x+y = d*z by omega] at h'
    change 4*(x*y^2) ≤ d^2*(y*a (n+1+2)^2)
    rw [show n+1+2 = n+3 by omega,a]
    change 4*(x*y^2) ≤ d^2*(y*z^2)
    calc
      _ ≤ y*(d*z)^2 := h'
      _ = _ := by ring

  have potential_bound (n : ℕ) : 4^n * potential 0 ≤ (divProd n)^2 * potential n := by
    induction n with
    | zero => simp [divProd]
    | succ n ih =>
      have h1 := Nat.mul_le_mul_left 4 ih
      have h2 := Nat.mul_le_mul_left ((divProd n)^2) (one_step n)
      calc
        _ = 4 * (4^n * potential 0) := by rw [pow_succ]; ring
        _ ≤ 4 * ((divProd n)^2 * potential n) := h1
        _ = (divProd n)^2 * (4 * potential n) := by ring
        _ ≤ (divProd n)^2*(divs (a (n+2)+a (n+1))^2*potential (n+1)) := h2
        _ = _ := by unfold divProd; rw [Finset.prod_range_succ]; ring


  let cnt (d n : ℕ) : ℕ := ((Finset.range n).filter fun i => divs (a (i+2)+a (i+1)) = d).card

  have cnt_succ (d n : ℕ) : cnt d (n+1) = cnt d n + if divs (a (n+2)+a (n+1)) = d then 1 else 0 := by
    unfold cnt
    rw [Finset.range_add_one,Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]
      simp
    · simp

  have divs_cases (s : ℕ) : divs s = 1 ∨ divs s = 2 ∨ divs s = 3 := by
    unfold divs
    split_ifs <;> decide

  have cnt_sum (n : ℕ) : cnt 1 n + cnt 2 n + cnt 3 n = n := by
    induction n with
    | zero => simp [cnt]
    | succ n ih =>
      rw [cnt_succ 1,cnt_succ 2,cnt_succ 3]
      rcases divs_cases (a (n+2)+a (n+1)) with h|h|h <;> simp [h] <;> omega

  have divProd_factor (n : ℕ) : divProd n = 2^(cnt 2 n)*3^(cnt 3 n) := by
    induction n with
    | zero => simp [divProd,cnt]
    | succ n ih =>
      have h : divProd (n+1) = divProd n * divs (a (n+2)+a (n+1)) := by simp [divProd,Finset.prod_range_succ]
      rw [h,ih,cnt_succ 2,cnt_succ 3]
      rcases divs_cases (a (n+2)+a (n+1)) with h|h|h <;> simp [h,pow_succ] <;> ring

  have cnt_mono (d : ℕ) : Monotone (cnt d) := by
    intro m n h
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hdi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h),hdi⟩

  have potential_growth (n : ℕ) (h : 3*cnt 3 n ≤ 5*cnt 1 n) : (65536/59049 : ℝ)^(cnt 1 n) ≤ (potential n : ℝ)^3 := by
    have hpot : (4 : ℝ)^n * (potential 0 : ℝ) ≤ (divProd n : ℝ)^2 * (potential n : ℝ) := by exact_mod_cast potential_bound n
    have hp0 : potential 0 = 36 := by decide
    rw [hp0,divProd_factor] at hpot
    push_cast at hpot
    have hn := cnt_sum n
    have h4 : (4 : ℝ)^n = 4^(cnt 1 n)*4^(cnt 2 n)*4^(cnt 3 n) := by rw [←pow_add,←pow_add,hn]
    rw [h4] at hpot
    have hd : ((2:ℝ)^cnt 2 n * 3^cnt 3 n)^2 = 4^cnt 2 n * 9^cnt 3 n := by
      rw [mul_pow,← pow_mul,← pow_mul]
      rw [Nat.mul_comm (cnt 2 n) 2,Nat.mul_comm (cnt 3 n) 2,pow_mul,pow_mul]
      norm_num
    rw [hd] at hpot
    have h4pos : 0 < (4:ℝ)^cnt 2 n := by positivity
    have horig : (4:ℝ)^cnt 1 n * 4^cnt 3 n ≤ 9^cnt 3 n * (potential n : ℝ) := by
      have h' : (4:ℝ)^cnt 2 n * (4^cnt 1 n * 4^cnt 3 n) ≤ 4^cnt 2 n * (9^cnt 3 n * (potential n : ℝ)) := by nlinarith [show 0 ≤ (4:ℝ)^cnt 1 n * 4^cnt 2 n * 4^cnt 3 n by positivity]
      exact le_of_mul_le_mul_left h' h4pos
    have hratio : (4:ℝ)^cnt 1 n * (4/9)^cnt 3 n ≤ (potential n : ℝ) := by
      rw [div_pow,←mul_div_assoc, div_le_iff₀ (by positivity : 0 < (9:ℝ)^cnt 3 n)]
      exact horig.trans_eq (mul_comm _ _)
    have h3 : ((4:ℝ)^cnt 1 n * (4/9)^cnt 3 n)^3 ≤ (potential n : ℝ)^3 := pow_le_pow_left₀ (by positivity) hratio _
    rw [mul_pow,←pow_mul,←pow_mul] at h3
    have hant : (4/9:ℝ)^(5*cnt 1 n) ≤ (4/9:ℝ)^(cnt 3 n*3) := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    calc
      _ = (4:ℝ)^(cnt 1 n*3)*(4/9)^(5*cnt 1 n) := by
        rw [Nat.mul_comm (cnt 1 n) 3,pow_mul,pow_mul,←mul_pow]
        norm_num
      _ ≤ _ := (mul_le_mul_of_nonneg_left hant (by positivity)).trans h3

  have previous_le (n : ℕ) : a (n+1) ≤ 3*a (n+2) := by
    cases n with
    | zero => decide
    | succ n =>
      rw [show n+1+2 = n+3 by omega, a]
      have hd := divs_step (a (n+2)+a (n+1))
      have hle : divs (a (n+2)+a (n+1)) ≤ 3 := by rcases divs_cases (a (n+2)+a (n+1)) with h|h|h <;> omega
      have h := Nat.mul_le_mul_right (step (a (n+2)+a (n+1))) hle
      rw [hd] at h
      change a (n+2) ≤ 3 * step (a (n+2)+a (n+1))
      omega

  have conditional (h1 : ∀ K : ℕ, ∃ n : ℕ, K ≤ cnt 1 n)
      (h2 : ∀ᶠ n : ℕ in atTop, 3*cnt 3 n ≤ 5*cnt 1 n) : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro M
    have hpow : Tendsto (fun k : ℕ => (65536/59049:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨K,hK⟩ := eventually_atTop.1 (tendsto_atTop.1 hpow ((3*(M:ℝ)^3)^3+1))
    obtain ⟨N,hN⟩ := h1 K
    obtain ⟨N',hN'⟩ := eventually_atTop.1 h2
    apply eventually_atTop.2
    refine ⟨max N N'+2,?_⟩
    intro m hm
    let j := m-2
    have hmj : m = j+2 := by dsimp [j]; omega
    have hjN : N ≤ j := by dsimp [j] at *; omega
    have hjN' : N' ≤ j := by dsimp [j] at *; omega
    have hcount : K ≤ cnt 1 j := hN.trans (cnt_mono 1 hjN)
    have hg := potential_growth j (hN' j hjN')
    have hbig := hK (cnt 1 j) hcount
    by_contra! hs
    rw [hmj] at hs
    have hp : potential j ≤ 3*M^3 := by
      unfold potential
      have hy : a (j+2) ≤ M := hs.le
      have hx : a (j+1) ≤ 3*M := (previous_le j).trans (Nat.mul_le_mul_left 3 hy)
      calc
        _ ≤ (3*M)*M^2 := Nat.mul_le_mul hx (Nat.pow_le_pow_left hy _)
        _ = _ := by ring
    have hp' : (potential j : ℝ) ≤ 3*(M:ℝ)^3 := by exact_mod_cast hp
    have hple := pow_le_pow_left₀ (by positivity : 0 ≤ (potential j:ℝ)) hp' 3
    linarith

  have undivided_unbounded (hAvoid : ∀ n : ℕ, ¬ (a (n+1) = 1 ∧ a (n+2) = 1)) : ∀ K : ℕ, ∃ n : ℕ, K ≤ cnt 1 n := by
    classical
    by_contra! h
    obtain ⟨K,hK⟩ := h
    let S := (Finset.range K).filter fun m => ∃ n : ℕ, cnt 1 n = m
    have hmem (n : ℕ) : cnt 1 n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hK n),⟨n,rfl⟩⟩
    obtain ⟨M,hMs,hM⟩ := Finset.exists_max_image S id ⟨_,hmem 0⟩
    obtain ⟨N,hN⟩ := (Finset.mem_filter.mp hMs).2
    have hmax (n : ℕ) (hn : N ≤ n) : cnt 1 n = M := le_antisymm (hM _ (hmem n)) (hN ▸ cnt_mono 1 hn)
    have hno (n : ℕ) (hn : N ≤ n) : divs (a (n+2)+a (n+1)) ≠ 1 := by
      intro hdiv
      have hs := cnt_succ 1 n
      rw [hmax n hn,hmax (n+1) (by omega),hdiv,if_pos rfl] at hs
      omega
    let maxv (n : ℕ) := max (a (n+1)) (a (n+2))
    have hstep (n : ℕ) (hn : N ≤ n) : a (n+3) ≤ maxv n ∧ (a (n+1) ≠ a (n+2) → a (n+3) < maxv n) := by
      have hdiv : 2 ≤ divs (a (n+2)+a (n+1)) := by rcases divs_cases (a (n+2)+a (n+1)) with h|h|h <;> have := hno n hn <;> omega
      have hsum : divs (a (n+2)+a (n+1)) * a (n+3) = a (n+2)+a (n+1) := by rw [a]; exact divs_step _
      have hmul := Nat.mul_le_mul_right (a (n+3)) hdiv
      rw [hsum] at hmul
      dsimp [maxv]
      constructor
      · omega
      · intro hne
        omega
    have hex : ∃ m : ℕ, ∃ n ≥ N, maxv n = m := ⟨maxv N,N,le_rfl,rfl⟩
    let m := Nat.find hex
    obtain ⟨n,hn,hm⟩ := Nat.find_spec hex
    change maxv n = m at hm
    have hminimal (j : ℕ) (hj : N ≤ j) : m ≤ maxv j := Nat.find_min' hex ⟨j,hj,rfl⟩
    have hy : a (n+2) = m := by
      have hle : a (n+2) ≤ m := by
        rw [← hm]
        exact le_max_right _ _
      by_contra! hne
      have hlt : a (n+2) < m := by omega
      have hx : a (n+1) = m := by dsimp [maxv] at hm; omega
      have hz := (hstep n hn).2 (by omega : a (n+1) ≠ a (n+2))
      have hnext := hminimal (n+1) (by omega)
      change m ≤ max (a (n+1+1)) (a (n+1+2)) at hnext
      rw [show n+1+1=n+2 by omega,show n+1+2=n+3 by omega] at hnext
      omega
    have hx : a (n+1) = m := by
      by_contra hne
      have hz : a (n+3) < m := by
        rw [← hm]
        exact (hstep n hn).2 (by omega)
      have heq : a (n+1+1) ≠ a (n+1+2) := by rw [show n+1+1=n+2 by omega,show n+1+2=n+3 by omega]; omega
      have hw := (hstep (n+1) (by omega)).2 heq
      have hnmax : maxv (n+1) = m := by dsimp [maxv]; rw [show n+1+1=n+2 by omega,show n+1+2=n+3 by omega]; omega
      have hnext := hminimal (n+2) (by omega)
      change m ≤ max (a (n+2+1)) (a (n+2+2)) at hnext
      rw [show n+2+1=n+3 by omega,show n+2+2=n+1+3 by omega] at hnext
      omega
    have hc := adjacent_coprime n
    rw [hx,hy,Nat.coprime_self] at hc
    exact hAvoid n ⟨hx.trans hc,hy.trans hc⟩
  have hdiv1 (s : ℕ) : divs s = 1 ↔ ¬ 3 ∣ s ∧ ¬ 2 ∣ s := by
    dsimp [divs]
    split_ifs <;> simp_all
  have hdiv3 (s : ℕ) : divs s = 3 ↔ 3 ∣ s := by
    dsimp [divs]
    split_ifs <;> simp_all
  have h2' : ∀ᶠ n : ℕ in atTop, 3*cnt 3 n ≤ 5*cnt 1 n := by
    simpa [H2,cnt,hdiv1,hdiv3] using h2
  exact conditional (undivided_unbounded h1) h2'
end OMA.R_oeis_a069198_R2
