import OMAStatements.S_oeis_a209237

/-!
# An elementary quadratic bound for the practical numbers
Credit: @Oceanswave

The product of a practical number a with any positive b ≤ a + 1 is practical.
Represent the quotient and remainder separately. Every selected remainder
divisor is less than b, so the two sets of divisors are disjoint.
This gives a monotone, quadratically bounded supply of practical numbers.
-/
namespace OMA.R_oeis_a209237_R1
open OMA.S_oeis_a209237 Filter Topology

private lemma practical_mul {a b : ℕ} (ha : IsPractical a) (hb : 0 < b)
    (hba : b ≤ a + 1) : IsPractical (a*b) := by
  classical
  refine ⟨Nat.mul_pos ha.1 hb, fun k hk => ?_⟩
  have hr := Nat.mod_lt k hb
  have hq : k / b ≤ a := by
    apply Nat.div_le_of_le_mul
    simpa [Nat.mul_comm] using hk
  obtain ⟨r,dr,sr⟩ := ha.2 (k%b) (by omega)
  obtain ⟨q,dq,sq⟩ := ha.2 (k/b) hq
  let f : ℕ → ℕ := fun x => b*x
  have inj : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_left hb h
  have dis : Disjoint r (q.image f) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y,hyq,rfl⟩ := Finset.mem_image.mp hy
    have yp : 0 < y := Nat.pos_of_mem_divisors (dq hyq)
    have le : f y ≤ r.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    have b_le : b ≤ f y := by dsimp [f]; nlinarith
    omega
  refine ⟨r ∪ q.image f, ?_, ?_⟩
  · intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_, (Nat.mul_pos ha.1 hb).ne'⟩
    rcases Finset.mem_union.mp hx with h|h
    · exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp (dr h)).1 _
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa [f,Nat.mul_comm] using Nat.mul_dvd_mul_left b (Nat.mem_divisors.mp (dq hy)).1
  · rw [Finset.sum_union dis, Finset.sum_image (f := id) (fun _ _ _ _ he => inj he), sr]
    change k % b + (∑ i ∈ q, b * i) = k
    rw [← Finset.mul_sum]
    change k % b + b * q.sum id = k
    rw [sq, Nat.mod_add_div]

private lemma practical_one : IsPractical 1 := by
  refine ⟨by decide, fun k hk => ?_⟩
  interval_cases k
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma practical_two_pow (k : ℕ) : IsPractical (2^k) := by
  induction k with
  | zero => simpa using practical_one
  | succ k ih =>
    rw [pow_succ]
    exact practical_mul ih (by decide) (by have := ih.1; omega)

private lemma dense (n : ℕ) :
    IsPractical ((n+1) * 2^(Nat.log 2 (n+1)+1)) := by
  rw [Nat.mul_comm]
  apply practical_mul (practical_two_pow _) (by omega)
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
  omega

private lemma dense_mono : StrictMono (fun n : ℕ => (n+1) * 2^(Nat.log 2 (n+1)+1)) := by
  intro i j hij
  apply Nat.mul_lt_mul_of_lt_of_le (by omega) _ (by positivity)
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add_right (Nat.log_monotone (by omega)) 1

private lemma bound (n : ℕ) : Nat.nth IsPractical n ≤ 2 * (n+1)^2 := by
  have h := Nat.nth_le_of_strictMonoOn_of_mapsTo _ (p := IsPractical)
    (fun i _ => dense i) (dense_mono.strictMonoOn (s := _)) (n := n)
  apply h.trans
  rw [pow_succ]
  have hpow := Nat.pow_log_le_self 2 (by omega : n+1 ≠ 0)
  nlinarith [Nat.mul_le_mul_left (n+1) hpow]

private lemma infinite_practical : (Set.ofPred IsPractical).Infinite :=
  (Set.infinite_range_of_injective dense_mono.injective).mono (by rintro _ ⟨n,rfl⟩; exact dense n)

private lemma root_limit : Tendsto practicalRoot atTop (𝓝 1) := by
  have upper : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ)) *
      (n : ℝ) ^ (1 / (n : ℝ)) * (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h := tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
    simpa using (h.mul h).mul h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards with n
    apply Real.one_le_rpow _ (by positivity)
    exact_mod_cast (Nat.nth_mem_of_infinite infinite_practical (n-1)).1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h := bound (n-1)
    rw [Nat.sub_add_cancel (by omega)] at h
    have hb : Nat.nth IsPractical (n-1) ≤ n*n*n := by nlinarith [Nat.mul_le_mul_right (n*n) hn]
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast hb

/-- Along each odd part (in fact, along every positive part), practicality
starts at a finite exponent and persists at every greater exponent. -/
private lemma threshold (m : ℕ) (hm : 0 < m) :
    ∃ t : ℕ, ∀ k : ℕ, IsPractical (2^k*m) ↔ t ≤ k := by
  classical
  have hex : ∃ k : ℕ, IsPractical (2^k*m) := by
    refine ⟨Nat.log 2 m + 1, practical_mul (practical_two_pow _) hm ?_⟩
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    omega
  refine ⟨Nat.find hex, fun k => ⟨fun h => Nat.find_min' hex h, fun h => ?_⟩⟩
  induction k, h using Nat.le_induction with
  | base => exact Nat.find_spec hex
  | succ k hk ih =>
    have h := practical_mul ih (by decide : 0 < 2) (by have := ih.1; omega)
    simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- The first-order logarithmic bound settles any endpoint with a sufficiently
close earlier practical number. The inequality is strict even at equality in
the first-order test, since log u < u - 1 for u > 1. -/
private lemma short_gap {x q n : ℕ} (hx : 0 < x) (hxq : x < q) (hn : 0 < n)
    (hs : (n : ℝ) * (q - (x : ℝ)) ≤ x * Real.log x) :
    q^n < x^(n+1) := by
  have xx : (0 : ℝ) < x := by exact_mod_cast hx
  have qq : (0 : ℝ) < q := by exact_mod_cast hx.trans hxq
  have hh : (1 : ℝ) < q / (x : ℝ) := (one_lt_div xx).2 (by exact_mod_cast hxq)
  have h := Real.log_lt_sub_one_of_pos (div_pos qq xx) hh.ne'
  rw [Real.log_div qq.ne' xx.ne'] at h
  have h' : (Real.log q - Real.log x) * x < q - x := by
    have ht := mul_lt_mul_of_pos_right h xx
    simpa only [sub_mul, div_mul_cancel₀ _ xx.ne', one_mul] using ht
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : (n : ℝ) * Real.log q < ((n : ℝ)+1) * Real.log x := by
    apply lt_of_mul_lt_mul_right (a := (x : ℝ))
    · nlinarith [mul_lt_mul_of_pos_left h' nn]
    · exact xx.le
  have he : (q : ℝ)^n < (x : ℝ)^(n+1) := by
    apply (Real.log_lt_log_iff (pow_pos qq _) (pow_pos xx _)).mp
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using hg
  exact_mod_cast he


private lemma practical_initial {a : ℕ} (ha : a ≤ 12) :
    IsPractical a ↔ a ∈ ({1,2,4,6,8,12} : Finset ℕ) := by
  have test : IsPractical a ↔ 0 < a ∧ ∀ k ∈ Finset.range (a+1),
      ∃ s ∈ a.divisors.powerset, s.sum id = k := by
    simp [IsPractical]
  rw [test]
  have all : ∀ m ∈ Finset.range 13,
      (0 < m ∧ ∀ k ∈ Finset.range (m+1), ∃ s ∈ m.divisors.powerset, s.sum id = k) ↔
      m ∈ ({1,2,4,6,8,12} : Finset ℕ) := by decide
  exact all a (Finset.mem_range.mpr (by omega))

private lemma first_values :
    Nat.nth IsPractical 2 = 4 ∧ Nat.nth IsPractical 3 = 6 ∧
    Nat.nth IsPractical 4 = 8 ∧ Nat.nth IsPractical 5 = 12 := by
  classical
  let s : Finset ℕ := {1,2,4,6,8,12}
  have eval (a : ℕ) (h : a ∈ s) (ha : a ≤ 12) :
      Nat.nth IsPractical ((Finset.range a).filter (· ∈ s)).card = a := by
    have eqc : Nat.count IsPractical a = ((Finset.range a).filter (· ∈ s)).card := by
      rw [Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro i hi
      exact practical_initial (by have := Finset.mem_range.mp hi; omega)
    rw [← eqc, Nat.nth_count ((practical_initial ha).mpr h)]
  exact ⟨eval 4 (by decide) (by decide), eval 6 (by decide) (by decide),
    eval 8 (by decide) (by decide),eval 12 (by decide) (by decide)⟩

/-- For a doubled practical endpoint, find a preceding practical witness in
the exceptional case left over by the first-order estimate. The exponent is
the count strictly below the endpoint. -/
def H1 : Prop := by
  classical
  exact ∀ m : ℕ, IsPractical m →
    let q := 2*m
    let n := Nat.count IsPractical q
    6 ≤ n →
    (∀ x < q, IsPractical x → x * Real.log x < (n : ℝ) * (q - (x : ℝ))) →
    ∃ x < q, IsPractical x ∧ q^n < x^(n+1)

/-- The same short-interval witness at the first practical multiple of
an odd part by a power of two. Each odd part contributes exactly one such
endpoint. -/
def H2 : Prop := by
  classical
  exact ∀ m k : ℕ, Odd m → IsPractical (2^k*m) →
    (∀ j < k, ¬IsPractical (2^j*m)) →
    let q := 2^k*m
    let n := Nat.count IsPractical q
    6 ≤ n →
    (∀ x < q, IsPractical x → x * Real.log x < (n : ℝ) * (q - (x : ℝ))) →
    ∃ x < q, IsPractical x ∧ q^n < x^(n+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209237.main := by
  classical
  intro doubles firstTerm
  refine ⟨strictAntiOn_of_add_one_lt Set.ordConnected_Ici ?_, root_limit⟩
  intro n _ hn _
  change 3 ≤ n at hn
  let q := Nat.nth IsPractical n
  let p := Nat.nth IsPractical (n-1)
  have eqn : Nat.count IsPractical q = n := Nat.count_nth_of_infinite infinite_practical n
  have hq : IsPractical q := Nat.nth_mem_of_infinite infinite_practical n
  have hp : IsPractical p := Nat.nth_mem_of_infinite infinite_practical (n-1)
  have cert : ∃ x < q, IsPractical x ∧ q^n < x^(n+1) := by
    by_cases later : 6 ≤ n
    swap
    · have ⟨i2,i3,i4,i5⟩ := first_values
      have cases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases cases with rfl | rfl | rfl
      · exact ⟨4, by simp [q,i3], (practical_initial (by decide)).mpr (by decide), by simp [q,i3]⟩
      · exact ⟨6, by simp [q,i4], (practical_initial (by decide)).mpr (by decide), by simp [q,i4]⟩
      · exact ⟨8, by simp [q,i5], (practical_initial (by decide)).mpr (by decide), by simp [q,i5]⟩
    by_cases easy : ∃ x < q, IsPractical x ∧ (n : ℝ) * (q - (x : ℝ)) ≤ x * Real.log x
    · obtain ⟨x,hx,px,h⟩ := easy
      exact ⟨x,hx,px,short_gap px.1 hx (by omega) h⟩
    have hard : ∀ x < q, IsPractical x → x * Real.log x < (n : ℝ) * (q - (x : ℝ)) :=
      fun x hx px => lt_of_not_ge (fun h => easy ⟨x,hx,px,h⟩)
    obtain ⟨k,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd hq.1.ne'
    obtain ⟨t,ht⟩ := threshold m (by rw [fac] at hq; exact Nat.pos_of_mul_pos_left hq.1)
    have tk : t ≤ k := (ht k).mp (fac ▸ hq)
    by_cases start : t = k
    · have w := firstTerm m k odd (fac ▸ hq) (fun j hj h => by have := (ht j).mp h; omega)
      dsimp only at w
      rw [← fac,eqn] at w
      exact w later hard
    · have predOK := (ht (k-1)).mpr (by omega)
      have doubleEq : 2 * (2^(k-1)*m) = q := by
        obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
        rw [fac,pow_succ]
        simp [Nat.mul_left_comm,Nat.mul_comm]
      have w := doubles _ predOK
      change 6 ≤ Nat.count IsPractical (2 * (2^(k-1)*m)) → _ at w
      rw [doubleEq,eqn] at w
      exact w later hard
  obtain ⟨x,hx,px,win⟩ := cert
  have idx : n-1+1 = n := by omega
  have xp : x ≤ p := Nat.le_nth_of_lt_nth_succ (k := n-1) (by simpa only [idx] using hx) px
  have win' : q^n < p^(n+1) := win.trans_le (Nat.pow_le_pow_left xp _)
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.1
  have qq : (0 : ℝ) < q := by exact_mod_cast hq.1
  have cmp : (q : ℝ)^n < (p : ℝ)^(n+1) := by exact_mod_cast win'
  have logs := Real.log_lt_log (pow_pos qq n) cmp
  simp only [Real.log_pow,Nat.cast_add,Nat.cast_one] at logs
  simp only [practicalRoot,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  change (q : ℝ) ^ (1 / ((n : ℝ)+1)) < (p : ℝ) ^ (1/(n : ℝ))
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos qq _) (Real.rpow_pos_of_pos pp _)).mp
  rw [Real.log_rpow qq,Real.log_rpow pp,one_div_mul_eq_div,one_div_mul_eq_div]
  exact (div_lt_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < n by omega))).mpr (by linarith)

end OMA.R_oeis_a209237_R1
