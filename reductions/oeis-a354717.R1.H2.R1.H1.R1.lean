import OMAReductions.R_oeis_a354717_R1_H2_R1
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# A354717: covering almost all small values by testing single blocks

The target is the prefix coverage hypothesis in PR #300917. A test looks
only at a large third core output and the multiplicative exclusions of the
isolate immediately before the block. It needs no gcd condition on the two
core parents. Separately we ask that their sizes divided by prefix length
form a tight family. Both dynamical estimates are hypotheses.

The finite arithmetic argument is unconditional. Two dense sets of
integers have a prime p capturing many multiples in BOTH. The lower
bound for one side depends only on its own density, even when the other
set is extremely sparse. This separation matters since the density of
the test blocks can depend on the allowed exclusion rate.

Apply this twice, first to the holes and the first parents, then to the
quotients of the holes by p and the remaining second parents. Greed at
the last core slot forces the resulting holes to share factors with the
isolate. Dividing out the two selected primes preserves this obstruction.
The isolate test rules it out.

Source: https://oeis.org/A354717. Uses the greedy theorem of #163027
and the counting of complete periods from #300917.
-/

namespace OMA.R_oeis_a354717_R1_H2_R1_H1_R1
open OMA.S_oeis_a354717 Finset

/-- For any requested accuracy there are arbitrarily long prefixes where
a positive fraction of blocks end near or above the prefix length and
their isolates exclude few integers in every initial interval. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ D : ℕ, 0 < D → ∃ A : ℕ, 0 < A ∧
    ∀ R : ℕ, ∃ N ≥ R, ∃ M ≤ N, D * (N-M) ≤ N ∧
      ∃ I : Finset ℕ, N ≤ A * I.card ∧
        ∀ k ∈ I, 0 < k ∧ 4*k+3 < N ∧ M ≤ a (4*k+3) ∧
          ∀ t : ℕ, D * ((Icc 1 t).filter fun j => ¬ (a (4*k)).Coprime j).card ≤ t

/-- Only the first and second core outputs in each aligned block are
tested for tightness. No pointwise growth bound is needed. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ D : ℕ, 0 < D →
    ∃ C : ℕ, 0 < C ∧ ∃ L : ℕ, ∀ N ≥ L, ∃ E : Finset ℕ, D * E.card ≤ N ∧
      ∀ k : ℕ, 4*k+3 < N → k ∉ E → a (4*k+1) < C*N ∧ a (4*k+2) < C*N

lemma prime_pool (L : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ L < ∑ p ∈ P, (1:ℝ) / p := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := L) ?_ ?_
  · intro p
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.zero_apply]
    split <;> positivity
  · intro P
    simp only [Set.indicator, Set.mem_ofPred_eq, ← sum_filter]
    exact h _ (fun p hp => (mem_filter.mp hp).2)

lemma totient_bound (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (1 + ∑ p ∈ P, (1:ℝ)/p) * ((∏ p ∈ P, p).totient : ℝ) ≤ (∏ p ∈ P, p : ℕ) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hout ih =>
    have pp := hp p (mem_insert_self ..)
    have ps : ∀ r ∈ P, r.Prime := fun r hr => hp r (mem_insert_of_mem hr)
    have hc : p.Coprime (∏ r ∈ P, r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      apply pp.coprime_iff_not_dvd.mpr
      intro h
      have eq := ((ps r hr).dvd_iff_eq pp.ne_one).mp h
      exact hout (eq ▸ hr)
    rw [sum_insert hout, prod_insert hout, Nat.totient_mul hc, Nat.totient_prime pp]
    push_cast [Nat.cast_sub pp.one_le]
    let x : ℝ := (∏ r ∈ P, r).totient
    let y : ℝ := (∏ r ∈ P, r : ℕ)
    have hxy : x ≤ y := by unfold x y; exact_mod_cast Nat.totient_le (∏ r ∈ P, r)
    have h0 : 0 ≤ x := by unfold x; positivity
    have h1 : 0 ≤ (p:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast pp.one_le)
    have h2 : 1 / (p:ℝ) * (p-1:ℝ) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by exact_mod_cast pp.pos : (0:ℝ) < p)]
      linarith
    have h3 := mul_le_mul_of_nonneg_right (ih ps) h1
    have h4 := mul_le_mul_of_nonneg_right h2 h0
    dsimp [x,y] at hxy h4
    push_cast at hxy h4 h3
    linarith only [hxy,h4,h3]

lemma trim {P : Finset ℕ} {b : ℝ} (hb : 0 < b)
    (large : b ≤ ∑ p ∈ P, (1:ℝ)/p) :
    ∃ Q ⊆ P, b ≤ ∑ p ∈ Q, (1:ℝ)/p ∧ (∑ p ∈ Q, (1:ℝ)/p) ≤ b+1 := by
  classical
  let F := P.powerset.filter fun Q : Finset ℕ => b ≤ ∑ p ∈ Q, (1:ℝ)/p
  obtain ⟨Q,hQ,mn⟩ := exists_min_image F Finset.card
    ⟨P,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),large⟩⟩
  obtain ⟨sub,mass⟩ := mem_filter.mp hQ
  have ne : Q.Nonempty := by
    by_contra! h
    simp [h] at mass
    linarith
  obtain ⟨p,hp⟩ := ne
  have small : (∑ q ∈ Q.erase p, (1:ℝ)/q) < b := by
    by_contra! ge
    exact (card_erase_lt_of_mem hp).not_ge (mn _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset p Q).trans (mem_powerset.mp sub)),ge⟩))
  have one : (1:ℝ)/p ≤ 1 := by
    rcases Nat.eq_zero_or_pos p with e | h
    · simp [e]
    · apply div_le_self (by norm_num)
      exact_mod_cast h
  refine ⟨Q,mem_powerset.mp sub,mass,?_⟩
  rw [← add_sum_erase Q _ hp]
  linarith

lemma clear_count (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (D n : ℕ)
    (large : 4*(D:ℝ) ≤ ∑ p ∈ P, (1:ℝ)/p)
    (big : (∏ p ∈ P, p) ≤ n) :
    4*D*((range n).filter fun x => (∏ p ∈ P, p).Coprime x).card ≤ 2*n := by
  let M := ∏ p ∈ P, p
  have pos : 0 < M := prod_pos (fun p h => (hp p h).pos)
  have rank : 4*D*M.totient ≤ M := by
    have h := totient_bound P hp
    have g : 4*(D:ℝ) ≤ 1 + ∑ p ∈ P, (1:ℝ)/p := by linarith
    have w := (mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ M.totient)).trans h
    change 4*(D:ℝ) * (M.totient : ℝ) ≤ M at w
    exact_mod_cast w
  let t := n/M+1
  have lo : n ≤ M*t := (Nat.lt_mul_div_succ n pos).le
  have hi : M*t ≤ 2*n := by
    unfold t
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le n M
    change M ≤ n at big
    omega
  calc
    _ ≤ 4*D*((range (M*t)).filter fun x => M.Coprime x).card := by
      exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (range_mono lo)))
    _ = 4*D*(M.totient*t) := by rw [OMA.R_oeis_a354717_R1_H2_R1.periods]
    _ ≤ 2*n := by rw [← Nat.mul_assoc]; exact (Nat.mul_le_mul_right t rank).trans hi

/-- Primes whose multiples are underrepresented in U have bounded
reciprocal sum, with a cutoff depending only on the density of U. -/
lemma sparse_sum (P U : Finset ℕ) (D n : ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hd : 0 < D) (hn : 0 < n)
    (big : (∏ p ∈ P, p) ≤ n) (sub : U ⊆ range n) (den : n ≤ D * U.card)
    (bad : ∀ p ∈ P, 4*D*(4*D+1)*p*(U.filter fun i => p ∣ i).card < n) :
    (∑ p ∈ P, (1:ℝ)/p) < 4*D := by
  by_contra! ge
  obtain ⟨Q,inc,hl,hu⟩ := trim (by positivity) ge
  have bq : (∏ p ∈ Q, p) ≤ n :=
    (Nat.le_of_dvd (prod_pos (fun p h => (hp p h).pos))
      (prod_dvd_prod_of_subset Q P id inc)).trans big
  have low := clear_count Q (fun p h => hp p (inc h)) D n hl bq
  let V := fun p : ℕ => U.filter fun i => p ∣ i
  have low' : 4*D*(∑ p ∈ Q, (V p).card) ≤ n := by
    have loc (p : ℕ) (h : p ∈ Q) :
        (4*(D:ℝ)+1)*(4*D*(V p).card) ≤ n * ((1:ℝ)/p) := by
      rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast (hp p (inc h)).pos : (0:ℝ)<p)]
      have aux : 4*(D:ℝ)*(4*D+1)*p*(V p).card ≤ n := by
        exact_mod_cast (bad p (inc h)).le
      linarith only [aux]
    have total := sum_le_sum loc
    rw [← mul_sum, ← mul_sum, ← mul_sum] at total
    have h := total.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))
    rw [mul_comm (n:ℝ)] at h
    have h' := (mul_le_mul_iff_right₀ (by positivity : 0 < 4*(D:ℝ)+1)).mp h
    exact_mod_cast h'
  have pack : U ⊆ ((range n).filter fun x => (∏ p ∈ Q, p).Coprime x) ∪ Q.biUnion V := by
    intro x hx
    by_cases h : ∃ p ∈ Q, p ∣ x
    · obtain ⟨p,hp',dv⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp',mem_filter.mpr ⟨hx,dv⟩⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨sub hx,?_⟩)
      apply Nat.Coprime.symm
      apply Nat.Coprime.prod_right
      intro p hp'
      exact ((hp p (inc hp')).coprime_iff_not_dvd.mpr (fun d => h ⟨p,hp',d⟩)).symm
  have hc := (card_le_card pack).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have spend := Nat.mul_le_mul_left (4*D) hc
  rw [Nat.mul_add, Nat.mul_assoc 4 D U.card] at spend
  omega

/-- Uniform common prime, with independent losses on the two sides. -/
lemma shared (D E : ℕ) (hd : 0 < D) (he : 0 < E) :
    ∃ B : ℕ, 0 < B ∧ ∀ n m : ℕ, B ≤ n → B ≤ m →
    ∀ U V : Finset ℕ, U ⊆ range n → V ⊆ range m → n ≤ D*U.card → m ≤ E*V.card →
    ∃ p ≤ B, Nat.Prime p ∧
      n ≤ 4*D*(4*D+1)*p*(U.filter fun i => p ∣ i).card ∧
      m ≤ 4*E*(4*E+1)*p*(V.filter fun j => p ∣ j).card := by
  obtain ⟨P,hp,large⟩ := prime_pool (4*D + 4*(E:ℝ))
  let B := ∏ p ∈ P, p
  have bp : 0 < B := prod_pos (fun p h => (hp p h).pos)
  refine ⟨B,bp,?_⟩
  intro n m bn bm U V hu hv du dv
  by_contra fail
  let Q := P.filter fun p => 4*D*(4*D+1)*p*(U.filter fun i => p ∣ i).card < n
  have inc : Q ⊆ P := filter_subset _ _
  have first := sparse_sum Q U D n (fun p h => hp p (inc h)) hd (bp.trans_le bn)
    ((Nat.le_of_dvd bp (prod_dvd_prod_of_subset Q P id inc)).trans bn) hu du
    (fun p h => (mem_filter.mp h).2)
  have sub : P \ Q ⊆ P := sdiff_subset
  have second := sparse_sum (P \ Q) V E m (fun p h => hp p (sub h)) he (bp.trans_le bm)
    ((Nat.le_of_dvd bp (prod_dvd_prod_of_subset _ _ id sub)).trans bm) hv dv
    (by
      intro p h
      obtain ⟨inside,out⟩ := mem_sdiff.mp h
      by_contra! many
      exact fail ⟨p,Nat.le_of_dvd bp (dvd_prod_of_mem id inside),hp p inside,
        le_of_not_gt (fun lt => out (mem_filter.mpr ⟨inside,lt⟩)),many⟩)
  rw [← sum_sdiff inc] at large
  linarith

/-- Use the first prime to thin the blocks and rescale the missing values.
The second prime need not differ from the first. -/
lemma double_shared (D A C : ℕ) (hd : 0 < D) (ha : 0 < A) (hc : 0 < C) :
    let L := 4*D*(4*D+1)
    let J := 2*L
    let G := 4*J*(4*J+1)
    ∃ B : ℕ, 0 < B ∧ ∀ n ≥ B, ∀ U I : Finset ℕ,
      U ⊆ range n → n ≤ D*U.card → n ≤ A*I.card →
      ∀ f g : ℕ → ℕ, Function.Injective f → Function.Injective g →
      (∀ i ∈ I, f i < C*n ∧ g i < C*n) →
      ∃ i ∈ I, ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ∣ f i ∧ q ∣ g i ∧
        ∃ W : Finset ℕ, n ≤ G*(p*q)*W.card ∧ ∀ w ∈ W, p*q*w ∈ U := by
  intro L J G
  let E := C*A
  let K := 4*E*(4*E+1)
  obtain ⟨B,hb,test⟩ := shared D E hd (by unfold E; positivity)
  obtain ⟨B',hb',test'⟩ := shared J (K*B) (by unfold J L; positivity)
    (by unfold K E; positivity)
  refine ⟨B*B',by positivity,?_⟩
  intro n enough U I u du di f g inj inj' bound
  have bn := (Nat.le_mul_of_pos_right B hb').trans enough
  have bn' := (Nat.le_mul_of_pos_left B' hb).trans enough
  have nC := Nat.le_mul_of_pos_left n hc
  have fs : I.image f ⊆ range (C*n) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (bound i hi).1
  have df : C*n ≤ E*(I.image f).card := by
    rw [card_image_of_injective _ inj]
    exact (Nat.mul_le_mul_left C di).trans_eq (Nat.mul_assoc C A I.card).symm
  obtain ⟨p,pb,pp,up,fp⟩ := test n (C*n) bn (bn.trans nC) U (I.image f) u fs du df
  let T := I.filter fun i => p ∣ f i
  have cover : ((I.image f).filter fun i => p ∣ i) ⊆ T.image f := by
    intro x hx
    obtain ⟨h,d⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,d⟩,rfl⟩
  have dt : C*n ≤ K*B*(T.image g).card := by
    rw [card_image_of_injective _ inj']
    exact fp.trans (Nat.mul_le_mul (Nat.mul_le_mul_left K pb)
      ((card_le_card cover).trans card_image_le))
  have gs : T.image g ⊆ range (C*n) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (bound i (mem_filter.mp hi).1).2
  let V := (range (n/p+1)).filter fun x => p*x ∈ U
  have sub : (U.filter fun i => p ∣ i) ⊆ V.image (p * ·) := by
    intro x hx
    obtain ⟨h,d⟩ := mem_filter.mp hx
    have lt := mem_range.mp (u h)
    exact mem_image.mpr ⟨x/p,mem_filter.mpr ⟨mem_range.mpr
      (by have := Nat.div_le_div_right lt.le (c := p); omega),
      by rw [Nat.mul_div_cancel' d]; exact h⟩,Nat.mul_div_cancel' d⟩
  have dvd := (card_le_card sub).trans card_image_le
  have vden : n/p+1 ≤ J*V.card := by
    have l : n ≤ L*p*V.card := up.trans (Nat.mul_le_mul_left _ dvd)
    have d : n/p ≤ L*V.card := by
      have t := (Nat.div_mul_le_self n p).trans l
      rw [Nat.mul_right_comm L p V.card] at t
      exact le_of_mul_le_mul_right t pp.pos
    have h := Nat.div_pos (pb.trans bn) pp.pos
    unfold J
    rw [Nat.mul_assoc]
    omega
  have good : B' ≤ n/p+1 := by
    have bound' := (Nat.le_div_iff_mul_le pp.pos).mpr
      (show B'*p ≤ n by rw [Nat.mul_comm];exact (Nat.mul_le_mul_right B' pb).trans enough)
    omega
  obtain ⟨q,_,pq,vq,gq⟩ := test' _ _ good (bn'.trans nC) V (T.image g)
    (filter_subset _ _) gs vden dt
  have ne : ((T.image g).filter fun i => q ∣ i).Nonempty := by
    by_contra! e
    rw [e,card_empty,Nat.mul_zero] at gq
    exact (hb'.trans_le (bn'.trans nC)).not_ge gq
  obtain ⟨r,hr⟩ := ne
  obtain ⟨hg,dg⟩ := mem_filter.mp hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  obtain ⟨ii,fi⟩ := mem_filter.mp hi
  let W := (V.filter fun i => q ∣ i).image (· / q)
  refine ⟨i,ii,p,q,pp,pq,fi,dg,W,?_,?_⟩
  · have h : (V.filter fun i => q ∣ i) ⊆ W.image (q * ·) := by
      intro x hx
      exact mem_image.mpr ⟨x/q,mem_image_of_mem _ hx,Nat.mul_div_cancel' (mem_filter.mp hx).2⟩
    calc
      n ≤ p*(n/p+1) := (Nat.lt_mul_div_succ n pp.pos).le
      _ ≤ p*(G*q*W.card) := Nat.mul_le_mul_left _ (vq.trans
        (Nat.mul_le_mul_left _ ((card_le_card h).trans card_image_le)))
      _ = _ := by ring
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hv,dv⟩ := mem_filter.mp hx
    rw [Nat.mul_assoc,Nat.mul_div_cancel' dv]
    exact (mem_filter.mp hv).2

/-- Every small missing multiple of a factor from each of the two
parents is blocked by the isolate, even after removing these factors. -/
lemma blocked {a : ℕ → ℕ} (ha : LexLeast a) {k p q w N : ℕ}
    (hk : 0 < k) (kn : 4*k+3 < N) (pp : p.Prime) (pq : q.Prime)
    (df : p ∣ a (4*k+1)) (dg : q ∣ a (4*k+2))
    (pos : 0 < p*q*w) (lt : p*q*w < a (4*k+3))
    (miss : p*q*w ∉ (range N).image a) : ¬ (a (4*k)).Coprime w := by
  intro ok
  have good : a 0 = 1 := by
    rw [FourCoprime.unique ha]
    exact FourCoprime.start (by decide : 0 < 4)
  have cp : (a (4*k)).Coprime p :=
    Nat.Coprime.of_dvd_right df ((FourCoprime.local_rule ha.1 good
      (show 4*k < 4*k+1 by omega) (by omega)).mpr (Or.inl (by omega)))
  have cq : (a (4*k)).Coprime q :=
    Nat.Coprime.of_dvd_right dg ((FourCoprime.local_rule ha.1 good
      (show 4*k < 4*k+2 by omega) (by omega)).mpr (Or.inl (by omega)))
  rw [FourCoprime.unique ha] at df dg lt miss ok cp cq
  apply lt.not_ge
  apply FourCoprime.least_admissible (by omega) pos
  · exact fun j hj e => miss (mem_image.mpr ⟨j,mem_range.mpr (by omega),e⟩)
  intro j hj near
  have cases : j = 4*k ∨ j = 4*k+1 ∨ j = 4*k+2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact iff_of_true ((cp.mul_right cq).mul_right ok) (Or.inl (by omega))
  · exact iff_of_false (Nat.not_coprime_of_dvd_of_dvd pp.one_lt df
      (dvd_mul_of_dvd_left (dvd_mul_right p q) w)) (by omega)
  · exact iff_of_false (Nat.not_coprime_of_dvd_of_dvd pq.one_lt dg
      (dvd_mul_of_dvd_left (dvd_mul_left q p) w)) (by omega)

lemma small_holes {a : ℕ → ℕ} (ha : LexLeast a) (D A C : ℕ)
    (hd : 0 < D) (hA : 0 < A) (hc : 0 < C) :
    let L := 4*D*(4*D+1)
    let J := 2*L
    let G := 4*J*(4*J+1)
    ∃ B : ℕ, 0 < B ∧ ∀ n ≥ B, ∀ M ≤ n, ∀ I : Finset ℕ,
      n ≤ A*I.card →
      (∀ i ∈ I, 0 < i ∧ 4*i+3 < n ∧ M ≤ a (4*i+3) ∧
        a (4*i+1) < C*n ∧ a (4*i+2) < C*n ∧
        ∀ t : ℕ, (G+1)*((Icc 1 t).filter fun j => ¬ (a (4*i)).Coprime j).card ≤ t) →
      D*((Ico 1 M \ (range n).image a).card) < n := by
  intro L J G
  obtain ⟨B,bp,sieve⟩ := double_shared D A C hd hA hc
  refine ⟨B,bp,?_⟩
  intro n bn M mn I many props
  by_contra! dense
  let U := Ico 1 M \ (range n).image a
  obtain ⟨i,hi,p,q,pp,pq,df,dg,W,weight,sub⟩ := sieve n bn U I
    (by
      intro x hx
      exact mem_range.mpr ((mem_Ico.mp (mem_sdiff.mp hx).1).2.trans_le mn))
    dense many (fun i => a (4*i+1)) (fun i => a (4*i+2))
    (by intro i j h; have := ha.1.1 h; omega)
    (by intro i j h; have := ha.1.1 h; omega)
    (fun i hi => ⟨(props i hi).2.2.2.1,(props i hi).2.2.2.2.1⟩)
  obtain ⟨h0,hn,cut,_,_,thin⟩ := props i hi
  have positive := Nat.mul_pos pp.pos pq.pos
  have inc : W ⊆ (Icc 1 (n/(p*q))).filter fun j => ¬ (a (4*i)).Coprime j := by
    intro w hw
    obtain ⟨size,miss⟩ := mem_sdiff.mp (sub w hw)
    obtain ⟨pos,lt⟩ := mem_Ico.mp size
    have lo : 1 ≤ w := by
      by_contra! z
      rw [show w=0 by omega,Nat.mul_zero] at pos
      omega
    have up : w ≤ n/(p*q) := by
      rw [Nat.le_div_iff_mul_le positive,Nat.mul_comm]
      exact lt.le.trans mn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,up⟩,
      blocked ha h0 hn pp pq df dg pos (lt.trans_le cut) miss⟩
  have bill := (Nat.mul_le_mul_left (G+1) (card_le_card inc)).trans (thin _)
  have spend := (Nat.mul_le_mul_left (p*q) bill).trans (Nat.mul_div_le n (p*q))
  change n ≤ G*(p*q)*W.card at weight
  rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_comm (p*q) G] at spend
  have nz : 0 < W.card := by
    by_contra! h
    rw [show W.card = 0 by omega,Nat.mul_zero] at weight
    omega
  have := Nat.mul_pos positive nz
  omega

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H2_R1.H1 := by
  intro peaks tight a ha D R
  let d := 4*(D+1)
  let L := 4*d*(4*d+1)
  let J := 2*L
  let G := 4*J*(4*J+1)
  have hd : 0 < d := by unfold d; omega
  obtain ⟨A,hA,peak⟩ := peaks a ha (G+1+d) (by omega)
  obtain ⟨C,hc,B₀,tail⟩ := tight a ha (2*A) (by omega)
  obtain ⟨B,_,test⟩ := small_holes ha d (2*A) C hd (by omega) hc
  obtain ⟨n,hn,M,mn,near,I,many,props⟩ := peak (R+B₀+B+d)
  obtain ⟨E,err,bd⟩ := tail n (by omega)
  have count : n ≤ 2*A*(I \ E).card := by
    have h : I ⊆ (I \ E) ∪ E := by
      intro i hi
      by_cases e : i ∈ E
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,e⟩)
    have b := Nat.mul_le_mul_left A ((card_le_card h).trans (card_union_le _ _))
    rw [Nat.mul_add] at b
    rw [Nat.mul_assoc] at err ⊢
    omega
  have few := test n (by omega) M mn (I \ E) count (by
    intro i hi
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hi
    obtain ⟨lo,cap,high,cost⟩ := props i mem
    exact ⟨lo,cap,high,(bd i cap ne).1,(bd i cap ne).2,fun t =>
      (Nat.mul_le_mul_right _ (Nat.le_add_right (G+1) d)).trans (cost t)⟩)
  let H := range n \ (range n).image a
  let S := Ico 1 M \ (range n).image a
  have cov : H ⊆ S ∪ (Ico M n ∪ {0}) := by
    intro x hx
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hx
    have := mem_range.mp mem
    by_cases e : x = 0
    · exact mem_union_right _ (mem_union_right _ (mem_singleton.mpr e))
    by_cases l : x < M
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,l⟩,ne⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_Ico.mpr ⟨by omega,this⟩))
  have h := (card_le_card cov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [Nat.card_Ico,card_singleton] at h
  have h' := Nat.mul_le_mul_left d h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h'
  have mid : d*(n-M) ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left d (G+1))).trans near
  change d*S.card < n at few
  refine ⟨n,by omega,?_⟩
  change D*H.card ≤ n
  have eq : d*H.card = 4*(D*H.card+H.card) := by unfold d; ring
  omega

end OMA.R_oeis_a354717_R1_H2_R1_H1_R1
