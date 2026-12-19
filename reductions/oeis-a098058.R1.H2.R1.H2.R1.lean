import OMAReductions.R_oeis_a098058_R1_H2_R1

/-!
# Isolating alternating prime progressions by counting extra offsets

Sondow's conjecture concerns consecutive primes. We use equally spaced
admissible tuples of length L+1 with step 2 modulo 4. The first analytic
input is a lower bound of the prime-tuples conjecture's order on arbitrarily
large dyadic scales, for unbounded L. It is conjectural. The second is an
upper-bound sieve estimate for each augmented tuple of L+2 distinct shifts.
For the standard analytic upper bound see T. Tao, 254A Notes 4 (2015),
Exercise 24, https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/.

The extra factor of 1/log X in the upper bound survives the finite union
over intervening offsets, for fixed L. Removing contaminated tuples leaves
a prime progression with no intervening primes. Odd offsets cannot interfere
above 2. We prove local admissibility even after adding an even offset and
derive the consecutive indices using Nat.count and Nat.nth.
-/
namespace OMA.R_oeis_a098058_R1_H2_R1_H2_R1
open Finset
/-- The step contains each small odd prime and exactly one factor of two. -/
theorem step_properties (L : ℕ) :
    let D := 2 * ∏ j ∈ range (L+2), (2*j+1)
    D % 4 = 2 ∧ (∀ p : ℕ, p.Prime → p ≤ L+2 → p ∣ D) := by
  intro D
  have ho : Odd (∏ j ∈ range (L+2), (2*j+1)) := by
    generalize range (L+2) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [prod_insert hj]
      exact (show Odd (2*j+1) from ⟨j,rfl⟩).mul ih
  constructor
  · obtain ⟨k,hk⟩ := ho
    dsimp [D]
    rw [hk]
    omega
  · intro p hp hb
    rcases hp.eq_two_or_odd' with rfl | ⟨j,hj⟩
    · exact dvd_mul_right _ _
    · have hjm : j ∈ range (L+2) := mem_range.mpr (by omega)
      exact dvd_mul_of_dvd_right (hj ▸ Finset.dvd_prod_of_mem (fun z : ℕ => 2*z+1) hjm) _

/-- An even extra offset, as well as all progression positions, can be
avoided simultaneously modulo any one prime. -/
theorem admissible {L D h : ℕ} (hsmall : ∀ p : ℕ, p.Prime → p ≤ L+2 → p ∣ D)
    (he : Even h) (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, (∀ i ≤ L, ¬p ∣ t+i*D) ∧ ¬p ∣ t+h := by
  by_cases hd : p ∣ D
  · have at_one : ∀ i ≤ L, ¬p ∣ 1+i*D := by
      intro i _ hh
      have H := Nat.dvd_sub hh (dvd_mul_of_dvd_right hd i)
      exact hp.not_dvd_one (by simpa using H)
    by_cases bad : p ∣ 1+h
    · have hp2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨z,hz⟩ := he
        omega
      have hn2 : ¬ p ∣ 2 := by
        intro H
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp H)
      refine ⟨2, ?_, ?_⟩
      · intro i _ hh
        exact hn2 (by simpa using Nat.dvd_sub hh (dvd_mul_of_dvd_right hd i))
      · intro H
        have hh := Nat.dvd_sub H bad
        rw [show 2+h-(1+h)=1 by omega] at hh
        exact hp.not_dvd_one hh
    · exact ⟨1,at_one,bad⟩
  · have hb : L+2 < p := lt_of_not_ge (fun h => hd (hsmall p hp h))
    have safe (a : ℕ) (ha : 0 < a) (ha2 : a ≤ 2) (i : ℕ) (hi : i ≤ L) :
        ¬p ∣ a*D+i*D := by
      rw [← add_mul]
      exact fun hh => (hp.dvd_mul.mp hh).elim
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hd
    by_cases h1 : p ∣ D+h
    · refine ⟨2*D, safe 2 (by decide) (by decide), ?_⟩
      intro h2
      have hh := Nat.dvd_sub h2 h1
      rw [show 2*D+h-(D+h)=D by omega] at hh
      exact hd hh
    · exact ⟨D, by simpa using safe 1 (by decide) (by decide), h1⟩

/-- A union bound with one extra logarithmic factor left over. -/
theorem isolate {A E : Finset ℕ} (B : ℕ → Finset ℕ) {w X c u L : ℕ}
    (hx : 0 < X) (hw : c*E.card*u < w)
    (lower : X ≤ c*w^(L+1)*A.card)
    (upper : ∀ h ∈ E, w^(L+2)*(B h).card ≤ u*X) :
    ∃ t ∈ A, ∀ h ∈ E, t ∉ B h := by
  by_contra! bad
  have hsub : A ⊆ E.biUnion B := fun t ht => by
    obtain ⟨h,he,hb⟩ := bad t ht
    exact mem_biUnion.mpr ⟨h,he,hb⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have ub : w^(L+2)*A.card ≤ E.card*(u*X) := by
    calc
      _ ≤ w^(L+2)*(∑ h ∈ E, (B h).card) := Nat.mul_le_mul_left _ hc
      _ = ∑ h ∈ E, w^(L+2)*(B h).card := Finset.mul_sum ..
      _ ≤ ∑ _h ∈ E, u*X := sum_le_sum upper
      _ = _ := by simp
  have bridge : w*X ≤ (c*E.card*u)*X := by
    calc
      _ ≤ w*(c*w^(L+1)*A.card) := Nat.mul_le_mul_left _ lower
      _ = c*(w^(L+2)*A.card) := by ring
      _ ≤ c*(E.card*(u*X)) := Nat.mul_le_mul_left _ ub
      _ = _ := by ring
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hw hx)) bridge

theorem count_on_empty_interval {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m, a ≤ m → m < b → ¬m.Prime) : Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [Nat.count_succ,if_neg (h b hab (by omega)),add_zero]
    exact ih (fun m hm1 hm2 => h m hm1 (by omega))

/-- An isolated prime progression gives consecutive, zero-based prime indices. -/
theorem enumerate {t D L : ℕ} (hD : 0 < D)
    (pr : ∀ i ≤ L, (t+i*D).Prime)
    (away : ∀ j < L*D, ¬D ∣ j → ¬(t+j).Prime) :
    ∀ i ≤ L, Nat.nth Nat.Prime (Nat.count Nat.Prime t+i) = t+i*D := by
  have counts : ∀ i ≤ L, Nat.count Nat.Prime (t+i*D) = Nat.count Nat.Prime t+i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hb : t+i*D+1 ≤ t+(i+1)*D := by rw [Nat.add_mul]; omega
      have he := count_on_empty_interval hb (by
        intro m hm hm' hP
        let j := m-t
        have htj : t+j=m := by dsimp [j]; omega
        have hjl : j < (i+1)*D := by omega
        have hju : j < L*D := hjl.trans_le (Nat.mul_le_mul_right _ hi)
        have hjd : ¬ D ∣ j := by
          rintro ⟨k,hk⟩
          have hlo : i*D < k*D := by rw [mul_comm k D, ← hk]; omega
          have hup : k*D < (i+1)*D := by rwa [mul_comm k D, ← hk]
          have := (Nat.mul_lt_mul_right hD).mp hlo
          have := (Nat.mul_lt_mul_right hD).mp hup
          omega
        exact away j hju hjd (htj.symm ▸ hP))
      rw [he,Nat.count_succ,if_pos (pr i (by omega)),ih (by omega),Nat.add_assoc]
  intro i hi
  rw [← counts i hi,Nat.nth_count (pr i hi)]


/-- A positive upper-limit prime-tuple count along unbounded tuple lengths.
The exponent k parametrizes the dyadic interval [2^k,2^(k+1)). -/
def H1 : Prop := ∀ threshold : ℕ, ∃ L : ℕ, threshold ≤ L ∧
    let D := 2 * ∏ j ∈ range (L+2), (2*j+1)
    ∃ c : ℕ, ∀ K : ℕ, ∃ k ≥ K,
      2^k ≤ c*(k+1)^(L+1)*((Ico (2^k) (2^(k+1))).filter (fun t => ∀ i : Fin (L+1), (t+i.val*D).Prime)).card

/-- Upper-bound sieve estimate for one additional even offset between
progression positions. The constant and starting scale may depend on L. -/
def H2 : Prop := ∀ L : ℕ,
    let D := 2 * ∏ j ∈ range (L+2), (2*j+1)
    ∃ u K : ℕ, ∀ k ≥ K, ∀ h < L*D, Even h → ¬D ∣ h →
      (k+1)^(L+2)*(((Ico (2^k) (2^(k+1))).filter (fun t => ∀ i : Fin (L+1), (t+i.val*D).Prime)).filter
        (fun t => (t+h).Prime)).card ≤ u*2^k

theorem find_progression (lower : H1) (upper : H2) (threshold bound : ℕ) :
    ∃ L D t : ℕ, threshold ≤ L ∧ bound ≤ t ∧ D % 4 = 2 ∧
      (∀ i ≤ L, (t+i*D).Prime) ∧
      (∀ j < L*D, ¬D ∣ j → ¬(t+j).Prime) := by
  obtain ⟨L,hL,c,hc⟩ := lower threshold
  let D := 2 * ∏ j ∈ range (L+2), (2*j+1)
  let E := (range (L*D)).filter (fun j => Even j ∧ ¬D ∣ j)
  obtain ⟨u,K,hu⟩ := upper L
  obtain ⟨k,hk,hlo⟩ := hc (max (max K bound) (c*E.card*u+2))
  have hkK : K ≤ k := (le_max_left K bound).trans ((le_max_left ..).trans hk)
  have hbk : bound ≤ k := (le_max_right K bound).trans ((le_max_left ..).trans hk)
  have hsize : c*E.card*u+2 ≤ k := (le_max_right ..).trans hk
  let A := (Ico (2^k) (2^(k+1))).filter (fun t => ∀ i : Fin (L+1), (t+i.val*D).Prime)
  let B := fun h => A.filter (fun t => (t+h).Prime)
  have hhi (h) (he : h ∈ E) : (k+1)^(L+2)*(B h).card ≤ u*2^k := by
    obtain ⟨hr,hev,hd⟩ := mem_filter.mp he
    exact hu k hkK h (mem_range.mp hr) hev hd
  obtain ⟨t,ht,hclean⟩ := isolate (A := A) B (by positivity) (by omega) hlo hhi
  obtain ⟨hI,hP⟩ := mem_filter.mp ht
  have hpr (i) (hi : i ≤ L) := hP (⟨i,by omega⟩ : Fin (L+1))
  have hbt : bound ≤ t := hbk.trans ((Nat.le_of_lt (Nat.lt_two_pow_self (n := k))).trans (mem_Ico.mp hI).1)
  refine ⟨L,D,t,hL,hbt,(step_properties L).1,hpr,?_⟩
  intro j hj hnd hprime
  have ht0 : t.Prime := by simpa using hpr 0 (by omega)
  have h4 : 4 ≤ t := (show 2^2 ≤ 2^k from Nat.pow_le_pow_right (by decide) (by omega)).trans (mem_Ico.mp hI).1
  have ho := (ht0.eq_two_or_odd.resolve_left (by omega))
  have hjodd := hprime.eq_two_or_odd.resolve_left (by omega)
  have hje : Even j := Nat.even_iff.mpr (by omega)
  exact hclean j (mem_filter.mpr ⟨mem_range.mpr hj,hje,hnd⟩) (mem_filter.mpr ⟨ht,hprime⟩)



/-- Check a chain without computing prime counts below its first entry. -/
theorem certify_chain {len : ℕ} (v : ℕ → ℕ)
    (pr : ∀ i ≤ len, (v i).Prime)
    (rise : ∀ i < len, v i < v (i+1))
    (skip : ∀ i < len, ∀ m, v i < m → m < v (i+1) → ¬m.Prime)
    (gap : ∀ i < len, ¬ 4 ∣ v (i+1)-v i) :
    ∃ start, ∀ i < len, ¬4 ∣ OMA.S_oeis_a098058.primeGapAt (start+i) := by
  have hc : ∀ i ≤ len, Nat.count Nat.Prime (v i) = Nat.count Nat.Prime (v 0)+i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h := count_on_empty_interval (rise i hi : v i+1 ≤ v (i+1))
        (fun m h1 h2 => skip i hi m h1 h2)
      rw [h,Nat.count_succ,if_pos (pr i (by omega)),ih (by omega),Nat.add_assoc]
  have hx (i) (hi : i ≤ len) : Nat.nth Nat.Prime (Nat.count Nat.Prime (v 0)+i) = v i := by
    rw [← hc i hi,Nat.nth_count (pr i hi)]
  refine ⟨Nat.count Nat.Prime (v 0),?_⟩
  intro i hi
  unfold OMA.S_oeis_a098058.primeGapAt
  rw [Nat.add_assoc,hx _ (by omega),hx _ (by omega)]
  exact gap i hi

/- An unconditional run of 28 gaps from 701575297 to 701575789. The
integer W collects small factors of the intervening composite numbers. -/
set_option maxRecDepth 60000 in
set_option maxHeartbeats 3200000 in
theorem run_twenty_eight :
    ∃ start, ∀ i < 28, ¬4 ∣ OMA.S_oeis_a098058.primeGapAt (start+i) := by
  let V : List ℕ := [701575297,701575319,701575321,701575331,701575393,701575411,701575421,701575423,701575429,701575447,701575481,701575531,701575561,701575571,701575577,701575591,701575597,701575603,701575613,701575619,701575649,701575711,701575717,701575727,701575733,701575751,701575753,701575783,701575789]
  let v := fun i : ℕ => V[i]!
  let W : ℕ := 206243950834408305446839911491092354744174738314146786364341383920421344999073945161340076898065493836875832512462812124762752495902160870
  have allp : ∀ z ∈ V, Nat.Prime z := by
    intro z hz
    simp only [V,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  have members : ∀ i : Fin 29, v i ∈ V := by decide +kernel
  have cert : ∀ i : Fin 28, v i < v (i.val+1) ∧ v (i.val+1)-v i ≤ 62 ∧
      ¬4 ∣ v (i.val+1)-v i ∧
      ∀ d : Fin 62, 0 < d.val → d.val < v (i.val+1)-v i →
        let g := Nat.gcd (v i+d) W
        1 < g ∧ g < v i+d := by decide +kernel
  apply certify_chain v (fun i hi => allp _ (members ⟨i,by omega⟩))
      (fun i hi => (cert ⟨i,hi⟩).1) ?_ (fun i hi => (cert ⟨i,hi⟩).2.2.1)
  intro i hi m hlo hhi
  obtain ⟨_,hmax,_,h⟩ := cert ⟨i,hi⟩
  change v (i+1)-v i ≤ 62 at hmax
  let d : Fin 62 := ⟨m-v i,by omega⟩
  have hd : v i + d = m := by dsimp [d]; omega
  have hpos : 0 < d.val := by dsimp [d]; omega
  have hdlt : d.val < v (i+1)-v i := by dsimp [d]; omega
  obtain ⟨g1,g2⟩ := h d hpos hdlt
  change 1 < Nat.gcd (v i + d) W at g1
  change Nat.gcd (v i + d) W < v i+d at g2
  rw [hd] at g1 g2
  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left m W) g1 g2

/-- The length restriction in the parent is cofinal: truncating one long
run gives every shorter length, even after skipping any fixed prefix. -/
theorem all_lengths_of_parent (runs : OMA.R_oeis_a098058_R1_H2_R1.H2) (len bound : ℕ) :
    ∃ start ≥ bound, ∀ i < len, ¬4 ∣ OMA.S_oeis_a098058.primeGapAt (start+i) := by
  let n := 4*(len+bound+15)+2
  obtain ⟨s,hs⟩ := runs n (Nat.even_iff.mpr (by dsimp [n]; omega))
    (by dsimp [n]; omega) (by dsimp [n]; omega)
  refine ⟨s+bound, by omega, ?_⟩
  intro i hi
  simpa only [Nat.add_assoc] using hs (bound+i) (by dsimp [n]; omega)

theorem main : H1 → H2 → OMA.R_oeis_a098058_R1_H2_R1.H2 := by
  intro lower upper length _ _ _
  by_cases short : length ≤ 28
  · obtain ⟨s,hs⟩ := run_twenty_eight
    exact ⟨s,fun i hi => hs i (hi.trans_le short)⟩
  obtain ⟨L,D,t,hL,_,hmod,hpr,haway⟩ := find_progression lower upper length 0
  have indices := enumerate (by omega : 0 < D) hpr haway
  refine ⟨Nat.count Nat.Prime t, ?_⟩
  intro i hi
  unfold OMA.S_oeis_a098058.primeGapAt
  rw [Nat.add_assoc, indices (i+1) (by omega), indices i (by omega),Nat.add_mul,one_mul]
  have he : t+(i*D+D)-(t+i*D)=D := by omega
  rw [he]
  intro h
  have := Nat.mod_eq_zero_of_dvd h
  omega

end OMA.R_oeis_a098058_R1_H2_R1_H2_R1

