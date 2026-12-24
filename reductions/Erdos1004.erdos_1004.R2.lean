import FormalConjectures.ErdosProblems.«1004»

-- Credit: @yuka30240
/-!
# A polynomial cutoff for the same-support obstruction in Erdős 1004

See Graham–Holt–Pomerance and Pollack–Pomerance–Treviño,
"Sets of monotonicity for Euler's totient function", Section 3.
For the full off-diagonal estimate compare also E. Li, arXiv:2606.23681.
The interval coverage strategy appears in https://erdosproblemaday.com/report/1004.
Here the prime multipliers are tested only for polynomially many coefficients.
We give a quantitative two-sided comparison with an abundant-start variant
and a separate obstruction for the original, weaker existence question.
-/
namespace OMA.R_Erdos1004_erdos_1004_R2
open Finset Filter
open scoped Classical

/-- Prime-pair avoidance, with no totient function. For each exponent,
allow a fixed polynomial loss in the density of starts. A test at shift h
uses only j up to K^(2A+3). The primes are determined by the two endpoints. -/
def H1 : Prop :=
  let G (m h j : ℕ) := 0 < j ∧ j.primeFactors = (j+h).primeFactors ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ j.Coprime p ∧ (j+h).Coprime q ∧
      m = j*p ∧ m+h = (j+h)*q
  ∀ c > (0 : ℝ), ∃ A : ℕ, ∀ᶠ X : ℕ in atTop,
    let K := ⌊(Real.log (X:ℝ)) ^ c⌋₊
    4*(X+K) < K^A * ((range (X+1)).filter fun n =>
      ∀ i ∈ Icc 1 K, ∀ h ∈ Icc 1 K, i+h ≤ K →
        ∀ j ≤ K*(K^A*K)^2, ¬ G (n+i) h j).card

/-- Uniform logarithmic saving only outside the prime-pair family.
This is the range of Pollack–Pomerance–Treviño, Theorem 3.1.
No arbitrary logarithmic saving on the whole equal-value set is assumed. -/
def H2 : Prop :=
  let G (m h j : ℕ) := 0 < j ∧ j.primeFactors = (j+h).primeFactors ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ j.Coprime p ∧ (j+h).Coprime q ∧
      m = j*p ∧ m+h = (j+h)*q
  ∀ᶠ Y : ℕ in atTop, ∀ h : ℕ, 0 < h →
    (h:ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/3:ℝ)) →
    Real.exp ((Real.log (Y:ℝ)) ^ (1/3:ℝ)) *
      (((Icc 1 Y).filter fun m => Nat.totient m = Nat.totient (m+h) ∧
        ¬ ∃ j, G m h j).card : ℝ) ≤ Y

-- Credit: @rickmanelius
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbf294432bbc691732bc9029273a71c713ea7c4f/reductions/Erdos418.erdos_418.variants.odd_noncototient.R1.lean#L60-L79 (via LTS Wiki)
lemma totient_mul_of_dvd_rad {m P : ℕ} (h : ∀ p, p.Prime → p ∣ m → p ∣ P) :
    Nat.totient (m * P) = m * Nat.totient P := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> simp
    · have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
      obtain ⟨m', hm'⟩ := Nat.minFac_dvd m
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | h0
        · rw [h0] at hm'; omega
        · exact h0
      have hlt : m' < m := by
        rw [hm']
        have := hp.two_le
        nlinarith
      have h' : ∀ p, p.Prime → p ∣ m' → p ∣ P := fun p pp hpm =>
        h p pp (hm' ▸ dvd_mul_of_dvd_right hpm _)
      have hpP : Nat.minFac m ∣ m' * P := dvd_mul_of_dvd_right (h _ hp (Nat.minFac_dvd m)) _
      rw [hm', mul_assoc, Nat.totient_mul_of_prime_of_dvd hp hpP, ih m' hlt h', mul_assoc]

lemma support_ratio {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : a.primeFactors = b.primeFactors) :
    a * Nat.totient b = b * Nat.totient a := by
  have ha' : ∀ p, Nat.Prime p → p ∣ a → p ∣ b := by
    intro p hp hd
    have hh : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,ha.ne'⟩
    rw [he] at hh
    exact (Nat.mem_primeFactors.mp hh).2.1
  have hb' : ∀ p, Nat.Prime p → p ∣ b → p ∣ a := by
    intro p hp hd
    have hh : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hb.ne'⟩
    rw [← he] at hh
    exact (Nat.mem_primeFactors.mp hh).2.1
  rw [← totient_mul_of_dvd_rad ha',mul_comm a b,totient_mul_of_dvd_rad hb']

/-- Graham–Holt–Pomerance in a form without the auxiliary progression
parameter. The shift itself forces the equality of the scaled predecessors. -/
lemma prime_match {m h j : ℕ} (g : 0 < j ∧ j.primeFactors = (j+h).primeFactors ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ j.Coprime p ∧ (j+h).Coprime q ∧
      m = j*p ∧ m+h = (j+h)*q) :
    m.totient = (m+h).totient := by
  obtain ⟨hj,he,p,q,hp,hq,hc,hd,hm,hn⟩ := g
  have hr := support_ratio hj (by omega : 0 < j+h) he
  have hs : j*(p-1) = (j+h)*(q-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,← hm,← hn]
    omega
  rw [hn,hm,Nat.totient_mul hc,Nat.totient_mul hd,Nat.totient_prime hp,Nat.totient_prime hq]
  apply Nat.eq_of_mul_eq_mul_left hj
  calc
    j * (j.totient * (p-1)) = j*(p-1)*j.totient := by ring
    _ = (j+h)*j.totient*(q-1) := by rw [hs]; ring
    _ = j*((j+h).totient*(q-1)) := by rw [← hr,mul_assoc]

/-- A particularly simple obstruction, which does not use either
asymptotic hypothesis. Each prime pair gives equal values two apart. -/
lemma prime_obstruction {q : ℕ} (hq : q.Prime) (h : 3 ≤ q) (hp : (2*q-1).Prime) :
    (2*(2*q-1)).totient = (4*q).totient := by
  have ha : Nat.Coprime 2 (2*q-1) := Nat.coprime_two_left.mpr ⟨q-1,by omega⟩
  have hb : Nat.Coprime 4 q :=
    (Nat.coprime_two_left.mpr (hq.odd_of_ne_two (by omega))).pow_left 2
  rw [Nat.totient_mul ha,Nat.totient_mul hb,Nat.totient_prime hp,Nat.totient_prime hq,
    Nat.totient_two,show Nat.totient 4 = 2 by decide]
  omega

/-- A run forces a gap in the prime pairs (q,2q-1), without any
assumption on the other classes of collisions. -/
lemma forced_gap {n K L : ℕ} (hrun : Erdos1004.IsDistinctTotientRun n L)
    (hsize : 4*K+8 ≤ L) :
    ∀ q ∈ Set.Icc (n/4+3) (n/4+2+K), Nat.Prime q → ¬ Nat.Prime (2*q-1) := by
  rintro q ⟨hl,hu⟩ hq hp
  have h₁ : 2*(2*q-1) ∈ Set.Icc (n+1) (n+L) := ⟨by omega,by omega⟩
  have h₂ : 4*q ∈ Set.Icc (n+1) (n+L) := ⟨by omega,by omega⟩
  have := hrun h₁ h₂ (prime_obstruction hq (by omega) hp)
  omega

-- Credit: @ddanila
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbf294432bbc691732bc9029273a71c713ea7c4f/proofs/oeis-a398490.lean#L1586-L1606 (via LTS Wiki)
theorem exists_squarefree_factor (n : ℕ) (hn : n ≠ 0) :
    ∃ d b : ℕ, Squarefree d ∧ n = d * b^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hsf, by simp⟩
    · have hbad : ∃ p : ℕ, ∃ _ : p.Prime, p * p ∣ n := by
        simpa only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] using hsf
      obtain ⟨p, hp, m, hm⟩ := hbad
      have hm0 : m ≠ 0 := by
        intro he
        apply hn
        simp [hm, he]
      have hlt : m < n := by
        rw [hm]
        have hp' := hp.two_le
        calc
          m = 1 * m := by simp
          _ < (p * p) * m := Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.pos_of_ne_zero hm0)
      obtain ⟨d, b, hd, hb⟩ := ih m hlt hm0
      exact ⟨d, p * b, hd, by rw [hm, hb]; ring⟩

/-- The squarefree part of a repeated-support coefficient divides the shift. -/
lemma support_square {j h : ℕ} (hj : j ≠ 0) (hh : h ≠ 0)
    (he : j.primeFactors = (j+h).primeFactors) :
    ∃ d s : ℕ, s ∣ h ∧ j = s*d^2 := by
  obtain ⟨s,d,hs,hf⟩ := exists_squarefree_factor j hj
  refine ⟨d,s,?_,hf⟩
  have hsub : s.primeFactors ⊆ h.primeFactors := by
    intro p hp
    obtain ⟨hpp,hps,-⟩ := Nat.mem_primeFactors.mp hp
    have hd : p ∣ j := dvd_trans hps (dvd_of_mul_right_eq _ hf.symm)
    have h' : p ∈ (j+h).primeFactors := he ▸ Nat.mem_primeFactors.mpr ⟨hpp,hd,hj⟩
    exact Nat.mem_primeFactors.mpr ⟨hpp,(Nat.dvd_add_iff_right hd).mpr
      (Nat.mem_primeFactors.mp h').2.1,hh⟩
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _)

/-- Beyond a polynomial cutoff, a common-support diagonal forces the
first endpoint to have a large square divisor. -/
lemma big_coefficient {m j h K D : ℕ} (hm : j ∣ m) (hh : 0 < h) (hk : h ≤ K)
    (hj : K*D^2 < j) (he : j.primeFactors = (j+h).primeFactors) :
    ∃ d, D < d ∧ d^2 ∣ m := by
  obtain ⟨d,s,hs,hf⟩ := support_square (by omega : j ≠ 0) hh.ne' he
  refine ⟨d,?_,dvd_trans (by rw [hf]; exact dvd_mul_left _ _) hm⟩
  have hle := (Nat.le_of_dvd hh hs).trans hk
  by_contra! hn
  exact hj.not_ge (hf.le.trans (Nat.mul_le_mul hle (Nat.pow_le_pow_left hn _)))

/-- Integer telescoping keeps every floor and introduces no error per modulus. -/
lemma floor_step (Y d : ℕ) (hd : 0 < d) :
    Y/(d+1)^2 + Y/(d+1) ≤ Y/d := by
  have h : (Y/(d+1)^2) * (d+1) ≤ Y/(d+1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    rw [mul_assoc, ← pow_two]
    exact Nat.div_mul_le_self _ _
  rw [Nat.le_div_iff_mul_le hd,add_mul]
  have h' := (Nat.mul_le_mul_left (Y/(d+1)^2) (Nat.le_succ d)).trans h
  apply (Nat.add_le_add_right h' _).trans
  rw [add_comm, ← Nat.mul_succ]
  exact Nat.div_mul_le_self _ _

lemma square_tail (Y D : ℕ) (hd : 0 < D) :
    (∑ d ∈ Ico D Y, Y/(d+1)^2) ≤ Y/D := by
  by_cases he : Y ≤ D
  · simp [Ico_eq_empty_of_le he]
  have aux (b : ℕ) (hb : D ≤ b) :
      (∑ d ∈ Ico D b, Y/(d+1)^2) + Y/b ≤ Y/D := by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn,add_assoc]
      exact (Nat.add_le_add_left (floor_step Y n (by omega)) _).trans ih
  exact (Nat.le_add_right _ _).trans (aux Y (by omega))

lemma multiple_bound (Y d : ℕ) (hd : 0 < d) :
    ((Icc 1 Y).filter fun m => d ∣ m).card ≤ Y/d := by
  have b : ((Icc 1 Y).filter fun m => d ∣ m).card ≤ (Icc 1 (Y/d)).card := by
    refine card_le_card_of_injOn (fun m => m/d) ?_ ?_
    · intro m hm
      obtain ⟨hr,hs⟩ := mem_filter.mp hm
      obtain ⟨hl,hu⟩ := mem_Icc.mp hr
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hs) hd,Nat.div_le_div_right hu⟩
    · intro a ha b hb he
      have he' : a/d = b/d := he
      rw [← Nat.div_mul_cancel (mem_filter.mp ha).2,← Nat.div_mul_cancel (mem_filter.mp hb).2,he']
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using b

lemma square_count (Y D : ℕ) (hd : 0 < D) :
    D * ((Icc 1 Y).filter (fun m => ∃ d, D < d ∧ d^2 ∣ m)).card ≤ Y := by
  let E (d : ℕ) := (Icc 1 Y).filter fun m => (d+1)^2 ∣ m
  have sub : ((Icc 1 Y).filter fun m => ∃ d, D < d ∧ d^2 ∣ m) ⊆ (Ico D Y).biUnion E := by
    intro m hm
    obtain ⟨hr,d,hbig,hdiv⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hr
    have hdY := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans ((Nat.le_of_dvd hl hdiv).trans hu)
    cases d with
    | zero => omega
    | succ d => exact mem_biUnion.mpr ⟨d,mem_Ico.mpr (by omega),mem_filter.mpr ⟨hr,hdiv⟩⟩
  rw [mul_comm,← Nat.le_div_iff_mul_le hd]
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum fun d _ => multiple_bound Y ((d+1)^2) (by positivity)).trans
    (square_tail Y D hd)

lemma translated_cover (S E : Finset ℕ) (K : ℕ) :
    (S.filter fun n => ∃ i ∈ Icc 1 K, n+i ∈ E).card ≤ K * E.card := by
  let B (i : ℕ) := S.filter fun n => n+i ∈ E
  have sub : (S.filter fun n => ∃ i ∈ Icc 1 K, n+i ∈ E) ⊆ (Icc 1 K).biUnion B := by
    intro n hn
    obtain ⟨hs,i,hi,h⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hs,h⟩⟩
  have hb (i) : (B i).card ≤ E.card := by
    refine card_le_card_of_injOn (fun n => n+i) (fun _ hn => (mem_filter.mp hn).2) ?_
    exact fun _ _ _ _ he => Nat.add_right_cancel he
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  apply (sum_le_sum (s := Icc 1 K) (fun i _ => hb i)).trans
  simp [Nat.card_Icc]

lemma weighted_cover (B : ℕ → Finset ℕ) (K W Y : ℕ) (hk : 0 < K)
    (h : ∀ t ∈ Icc 1 K, W*K*(B t).card ≤ Y) :
    W*((Icc 1 K).biUnion B).card ≤ Y := by
  have hsum : K*(W*((Icc 1 K).biUnion B).card) ≤ K*Y := by
    calc
      _ ≤ (W*K)*(∑ t ∈ Icc 1 K, (B t).card) := by
        rw [← mul_assoc,mul_comm K W]
        exact Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ t ∈ Icc 1 K, W*K*(B t).card := by rw [mul_sum]
      _ ≤ ∑ _t ∈ Icc 1 K, Y := sum_le_sum h
      _ = K*Y := by simp [Nat.card_Icc]
  exact Nat.le_of_mul_le_mul_left hsum hk

lemma collision {n K : ℕ} (h : ¬ Erdos1004.IsDistinctTotientRun n K) :
    ∃ i ∈ Icc 1 K, ∃ t ∈ Icc 1 K, i+t ≤ K ∧
      Nat.totient (n+i) = Nat.totient (n+i+t) := by
  have pair (a b : ℕ) (ha : a ∈ Set.Icc (n+1) (n+K)) (hb : b ∈ Set.Icc (n+1) (n+K))
      (he : Nat.totient a = Nat.totient b) (hlt : a < b) :
      ∃ i ∈ Icc 1 K, ∃ t ∈ Icc 1 K, i+t ≤ K ∧
        Nat.totient (n+i) = Nat.totient (n+i+t) := by
    obtain ⟨ha,ha'⟩ := ha
    obtain ⟨hb,hb'⟩ := hb
    refine ⟨a-n,mem_Icc.mpr (by omega),b-a,mem_Icc.mpr (by omega),by omega,?_⟩
    rwa [show n+(a-n)+(b-a) = b by omega,show n+(a-n) = a by omega]
  unfold Erdos1004.IsDistinctTotientRun Set.InjOn at h
  push Not at h
  obtain ⟨a,ha,b,hb,he,hne⟩ := h
  rcases lt_or_gt_of_ne hne with hab|hab
  · exact pair a b ha hb he hab
  · exact pair b a hb ha he.symm hab

/-- Quantitative finite estimate. With a tolerance parameter M, only
coefficients j up to K(MK)^2 have to be tested. The two discarded sets
each cost at most (X+K)/M starts, including endpoints near X. -/
lemma comparison (X K M : ℕ) (hk : 0 < K) (hm : 0 < M)
    (G : ℕ → ℕ → ℕ → Prop)
    (hg : ∀ m h j, G m h j → j ∣ m ∧ j.primeFactors = (j+h).primeFactors)
    (F : ℕ → Prop) [DecidablePred F]
    (hF : ∀ n, F n → ∀ i ∈ Icc 1 K, ∀ h ∈ Icc 1 K, i+h ≤ K →
      ∀ j ≤ K*(M*K)^2, ¬ G (n+i) h j)
    (hoff : ∀ h ∈ Icc 1 K, M*K*K *
      ((Icc 1 (X+K)).filter fun m => Nat.totient m = Nat.totient (m+h) ∧
        ¬ ∃ j, G m h j).card ≤ X+K) :
    M*((range (X+1)).filter F).card ≤
      M*((range (X+1)).filter fun n => Erdos1004.IsDistinctTotientRun n K).card + 2*(X+K) := by
  let Z := (Icc 1 (X+K)).filter fun m => ∃ d, M*K < d ∧ d^2 ∣ m
  let B (h : ℕ) := (Icc 1 (X+K)).filter fun m => Nat.totient m = Nat.totient (m+h) ∧
        ¬ ∃ j, G m h j
  let E := Z ∪ (Icc 1 K).biUnion B
  have he : M*K*E.card ≤ 2*(X+K) := by
    refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
    rw [mul_add,two_mul]
    exact Nat.add_le_add (square_count _ _ (Nat.mul_pos hm hk)) (weighted_cover B K _ _ hk hoff)
  let S := range (X+1)
  let A := S.filter fun n => Erdos1004.IsDistinctTotientRun n K
  let T := S.filter fun n => ∃ i ∈ Icc 1 K, n+i ∈ E
  have sub : S.filter F ⊆ A ∪ T := by
    intro n hn
    obtain ⟨hr,hfree⟩ := mem_filter.mp hn
    by_cases run : Erdos1004.IsDistinctTotientRun n K
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,run⟩)
    obtain ⟨i,hi,h,hh,hbound,hcol⟩ := collision run
    refine mem_union_right _ (mem_filter.mpr ⟨hr,i,hi,?_⟩)
    have hnX := mem_range.mp hr
    have hi' := mem_Icc.mp hi
    have hh' := mem_Icc.mp hh
    have hz : n+i ∈ Icc 1 (X+K) := mem_Icc.mpr (by omega)
    by_cases hg' : ∃ j, G (n+i) h j
    · obtain ⟨j,hj⟩ := hg'
      obtain ⟨hd,hs⟩ := hg _ _ _ hj
      have hb : K*(M*K)^2 < j :=
        lt_of_not_ge (fun hle => hF n hfree i hi h hh hbound j hle hj)
      exact mem_union_left _ (mem_filter.mpr ⟨hz,big_coefficient hd hh'.1 hh'.2 hb hs⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨hz,hcol,hg'⟩⟩)
  have upper := (card_le_card sub).trans (card_union_le _ _)
  apply (Nat.mul_le_mul_left M upper).trans
  rw [mul_add]
  refine Nat.add_le_add (le_refl _) ((Nat.mul_le_mul_left M (translated_cover S E K)).trans ?_)
  rw [← mul_assoc]
  exact he

/-- The exponential saving absorbs any fixed power of the run length,
uniformly even when the endpoint is increased from X to Y. -/
lemma absorb_log (c : ℝ) (hc : 0 < c) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X ≤ Y →
      let K := ⌊(Real.log (X:ℝ)) ^ c⌋₊
      ((K^A*K*K:ℕ):ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/3:ℝ)) := by
  let t := c*((A+2 : ℕ):ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).bound
    (by positivity : 0 < 1/t)
  filter_upwards [hlog.eventually he, eventually_ge_atTop 2] with X h hx
  intro Y hy K
  have hX : (1:ℝ) < X := by exact_mod_cast hx
  have hu : 0 < Real.log (X:ℝ) := Real.log_pos hX
  have huv := Real.log_le_log (show (0:ℝ) < X by linarith) (show (X:ℝ) ≤ Y by exact_mod_cast hy)
  have hneg := Real.rpow_nonneg hu.le (1/3:ℝ)
  simp only [Real.norm_eq_abs,abs_of_nonneg hneg] at h
  have hh : Real.log (Real.log (X:ℝ)) * t ≤ (Real.log (X:ℝ)) ^ (1/3:ℝ) := by
    apply (le_div_iff₀ ht).mp
    rw [div_eq_mul_inv,mul_comm,← one_div]
    exact (le_abs_self _).trans h
  calc
    ((K^A*K*K:ℕ):ℝ) = (K:ℝ)^(A+2) := by push_cast; rw [pow_succ,pow_succ]
    _ ≤ ((Real.log (X:ℝ))^c)^(A+2) :=
      pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
    _ = (Real.log (X:ℝ))^t := (Real.rpow_mul_natCast hu.le c (A+2)).symm
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hu,Real.exp_le_exp]
      exact hh.trans (Real.rpow_le_rpow hu.le huv (by norm_num))

lemma off_diagonal (off : H2) :
  let G (m h j : ℕ) := 0 < j ∧ j.primeFactors = (j+h).primeFactors ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ j.Coprime p ∧ (j+h).Coprime q ∧
      m = j*p ∧ m+h = (j+h)*q
  ∀ c > (0 : ℝ), ∀ A : ℕ, ∀ᶠ X : ℕ in atTop,
    let K := ⌊(Real.log (X:ℝ)) ^ c⌋₊
    ∀ h ∈ Icc 1 K, K^A*K*K *
      ((Icc 1 (X+K)).filter fun m => Nat.totient m = Nat.totient (m+h) ∧
        ¬ ∃ j, G m h j).card ≤ X+K := by
  intro G c hc A
  unfold H2 at off
  obtain ⟨N,hN⟩ := eventually_atTop.mp off
  filter_upwards [eventually_ge_atTop N,absorb_log c hc A] with X hx hscale
  intro K h hh
  obtain ⟨hl,hu⟩ := mem_Icc.mp hh
  have hpos : 0 < K := hl.trans hu
  have hs : ((K^A*K*K:ℕ):ℝ) ≤ Real.exp ((Real.log ((X+K:ℕ):ℝ)) ^ (1/3:ℝ)) :=
    hscale (X+K) (by omega)
  have hk : h ≤ K^A*K*K := by
    rw [← pow_succ,← pow_succ]
    exact hu.trans (Nat.le_self_pow (by omega) _)
  have hoff := hN (X+K) (by omega) h hl ((show (h:ℝ) ≤ (↑(K^A*K*K:ℕ):ℝ) by exact_mod_cast hk).trans hs)
  have hle := (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans hoff
  exact_mod_cast hle

lemma scale_two {X K A : ℕ} (F : ℕ → Prop) [DecidablePred F] (hx : 1 ≤ X)
    (h : 2*(X+K) < K^A * ((range (X+1)).filter F).card) : 2 ≤ K := by
  by_contra! hk
  have hpow : K^A ≤ 1 := by
    simpa using Nat.pow_le_pow_left (show K ≤ 1 by omega) A
  have hcard := card_filter_le (range (X+1)) F
  rw [card_range] at hcard
  have := (Nat.mul_le_mul hpow hcard)
  omega

/-- The off-diagonal estimate makes the bounded prime test equivalent
to existence with polynomially many starts relative to the chosen length. -/
theorem abundant_iff (hoff : H2) :
    H1 ↔ ∀ c > (0 : ℝ), ∃ A : ℕ, ∀ᶠ X : ℕ in atTop,
      let K := ⌊(Real.log (X:ℝ)) ^ c⌋₊
      2*(X+K) < K^A *
        ((range (X+1)).filter fun n => Erdos1004.IsDistinctTotientRun n K).card := by
  let G (m h j : ℕ) := 0 < j ∧ j.primeFactors = (j+h).primeFactors ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ j.Coprime p ∧ (j+h).Coprime q ∧
      m = j*p ∧ m+h = (j+h)*q
  have hg (m h j) (e : G m h j) : j ∣ m ∧ j.primeFactors = (j+h).primeFactors := by
    obtain ⟨-,he,p,q,-,-,-,-,hm,-⟩ := e
    exact ⟨⟨p,hm⟩,he⟩
  let F (K A n : ℕ) := ∀ i ∈ Icc 1 K, ∀ h ∈ Icc 1 K, i+h ≤ K →
    ∀ j ≤ K*(K^A*K)^2, ¬ G (n+i) h j
  constructor
  · intro h c hc
    obtain ⟨A,ha⟩ := h c hc
    refine ⟨A,?_⟩
    filter_upwards [ha,off_diagonal hoff c hc A,eventually_ge_atTop 1] with X hx hX hlarge
    let K := ⌊(Real.log (X:ℝ)) ^ c⌋₊
    change 4*(X+K) < K^A * ((range (X+1)).filter (F K A)).card at hx
    have hk := scale_two (K := K) (A := A) (F K A) hlarge (by omega)
    have hcmp := comparison X K (K^A) (by omega) (by positivity) G hg
      (F K A) (fun _ e => e) hX
    change 2*(X+K) < K^A *
      ((range (X+1)).filter fun n => Erdos1004.IsDistinctTotientRun n K).card
    omega
  · intro h c hc
    obtain ⟨A,ha⟩ := h c hc
    refine ⟨A+1,?_⟩
    filter_upwards [ha,eventually_ge_atTop 1] with X hx hlarge
    let K := ⌊(Real.log (X:ℝ)) ^ c⌋₊
    let R (n : ℕ) := Erdos1004.IsDistinctTotientRun n K
    change 2*(X+K) < K^A * ((range (X+1)).filter R).card at hx
    have hk := scale_two R hlarge hx
    have hsub : (range (X+1)).filter R ⊆ (range (X+1)).filter (F K (A+1)) := by
      intro n hn
      obtain ⟨hn,hr⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hn,?_⟩
      intro i hi t ht ht' j _ hpair
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      obtain ⟨h₃,h₄⟩ := mem_Icc.mp ht
      have he : n+i = n+i+t :=
        hr (show n+i ∈ Set.Icc (n+1) (n+K) from ⟨by omega,by omega⟩)
          (show n+i+t ∈ Set.Icc (n+1) (n+K) from ⟨by omega,by omega⟩) (prime_match hpair)
      omega
    change 4*(X+K) < K^(A+1) * ((range (X+1)).filter (F K (A+1))).card
    conv_rhs => lhs; rw [pow_succ']
    rw [mul_assoc]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul hk (Nat.mul_le_mul_left (K^A) (card_le_card hsub)))
    omega

/-- The gap obstruction applies even if only one start is required. -/
theorem pair_gaps (h : ∀ c > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∃ n ≤ X,
    Erdos1004.IsDistinctTotientRun n ⌊(Real.log (X:ℝ)) ^ c⌋₊)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∃ s ≤ X/4+2, ∀ q ∈ Set.Icc (s+1) (s+⌊(Real.log (X:ℝ)) ^ c⌋₊),
      Nat.Prime q → ¬ Nat.Prime (2*q-1) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h (c+1) (by positivity),hlog.eventually (eventually_ge_atTop 12)]
    with X hs hX
  obtain ⟨n,hn,hr⟩ := hs
  have hx : (12:ℝ) ≤ Real.log (X:ℝ) := hX
  have h1 := Real.one_le_rpow (by linarith : 1 ≤ Real.log (X:ℝ)) hc.le
  have hsiz : 4*⌊(Real.log (X:ℝ)) ^ c⌋₊+8 ≤ ⌊(Real.log (X:ℝ)) ^ (c+1)⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    push_cast
    rw [Real.rpow_add (by linarith : 0 < Real.log (X:ℝ)),Real.rpow_one]
    have hf := Nat.floor_le (by positivity : 0 ≤ (Real.log (X:ℝ))^c)
    nlinarith only [hf,h1,hx]
  exact ⟨n/4+2,by omega,forced_gap hr hsiz⟩

theorem main : H1 → H2 → type_of% @Erdos1004.erdos_1004 := by
  intro free off c hc
  obtain ⟨A,ha⟩ := (abundant_iff off).mp free c hc
  filter_upwards [ha] with X hx
  let K := ⌊(Real.log (X:ℝ)) ^ c⌋₊
  let S := (range (X+1)).filter fun n => Erdos1004.IsDistinctTotientRun n K
  change 2*(X+K) < K^A*S.card at hx
  have hpos : 0 < S.card := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hx)
  obtain ⟨n,hn⟩ := card_pos.mp hpos
  obtain ⟨h1,h2⟩ := mem_filter.mp hn
  exact ⟨n,Nat.le_of_lt_succ (mem_range.mp h1),h2⟩

end OMA.R_Erdos1004_erdos_1004_R2
