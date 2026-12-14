import OMAReductions.R_oeis_a352976_R1

/-!
# The running maximum and holes in A352976

Scott R. Shannon, OEIS A352976. The larger of the two preceding terms
selects the least unused positive integer sharing a prime with it.

Unconditionally, the maximum of the first n terms is asymptotic to n.
See Recur.records. This sharpens the linear bound in the earlier reduction
on the even case. Here is the argument.

* A high output has a parent whose every prime factor avoids every
  still missing smaller value. Two sets of positive density in a common
  interval cannot be coprime across the sets. A second moment estimate
  and divergence of the reciprocal sum of the primes prove this uniformly.
  Thus only o(n) outputs can lie above (1+ε)n in a linearly bounded prefix.
* For primes with all multiples used through (1+2ε)n, count the multiples
  in the extra slice. The same second moment bounds their reciprocal sum.
  If a small prime r were saturated through (1+3ε)n, many labels in this
  row would need parents in the same row. Almost every such parent would
  require a second factor from the small reciprocal sum. This is impossible,
  since one parent can only serve twice.
* Apply both estimates just before the first crossing. A composite parent
  has a small prime factor. A rising prime can never generate a record
  after the initial segment, by the unused product in rising_barrier.

If p never divides late maxima, every large pq with q prime must have
an earlier multiple of q at least (p+1)q. Count these delayed products
together with the primes delayed by the need for an earlier double or
larger multiple. The resulting estimate is Recur.obstruction.

The open dynamical issue is now an upper estimate along a subsequence
for the fraction of holes relative to the prime count. The other input
is the classical prime number theorem at fixed rational scales.
Neither estimate is used in the running maximum or finite counting bounds.

See the original split by 7fff-zip, the notes 1194818 and 1196577 on this
step, and the independent crossing argument in PR 277094 on the sibling.
The adapted second moment and elementary lemmas are credited in place.
-/

namespace OMA.R_oeis_a352976_R1_H2_R1

namespace Recur
open Finset OMA.S_oeis_a352976 OMA.R_oeis_a352976_R1

-- Elementary facts from the earlier work on the even case. The no-double-descent
-- argument was also discussed in desk note 1196577.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L36-L38 (via LTS Wiki)
lemma selected (n : ℕ) :
    0 < a (n+3) ∧ a (n+3) ∉ terms n ∧ 1 < (a (n+3)).gcd ((max (a (n+2)) (a (n+1)))) :=
  ⟨(spec_aux n (two_le_max n)).1,(spec_aux n (two_le_max n)).2.1,(spec_aux n (two_le_max n)).2.2.1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L40-L43 (via LTS Wiki)
lemma candidate {n p x : ℕ} (hp : p.Prime) (hx : 0 < x) (free : x ∉ terms n)
    (hc : p ∣ (max (a (n+2)) (a (n+1)))) (hd : p ∣ x) : a (n+3) ≤ x := by
  apply (spec_aux n (two_le_max n)).2.2.2 x hx free
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hd hc))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L45-L55 (via LTS Wiki)
lemma shared (n : ℕ) :
    ∃ p, p.Prime ∧ p ∣ (max (a (n+2)) (a (n+1))) ∧ p ∣ a (n+3) ∧ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i=p := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (selected n).2.2.ne'
  have hc := hd.trans (Nat.gcd_dvd_right _ _)
  have hv := hd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨p,hp,hc,hv,?_⟩
  by_cases used : p ∈ terms n
  · obtain ⟨i,hi,hb,he⟩ := (mem_terms n p).mp used
    exact ⟨i,hi,by omega,he⟩
  · exact ⟨n+3,by omega,le_rfl,le_antisymm (candidate hp hp.pos used hc dvd_rfl)
       (Nat.le_of_dvd (selected n).1 hv)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L656-L665 (via LTS Wiki)
lemma rising_same {n : ℕ} (he : (max (a (n+2)) (a (n+1))) = (max (a (n+3)) (a (n+2)))) : a (n+3) < a (n+4) := by
  have h : a (n+4) ∉ terms n := by
    intro hx
    obtain ⟨i,hi,hb,hi'⟩ := (mem_terms _ _).mp hx
    exact a_ne i (n+4) hi (by omega) hi'
  have hg := (selected (n+1)).2.2
  change 1 < (a (n+4)).gcd ((max (a (n+3)) (a (n+2)))) at hg
  rw [← he] at hg
  exact lt_of_le_of_ne ((spec_aux n (two_le_max n)).2.2.2 _ (a_pos _ (by omega)) h hg)
    (a_ne (n+3) (n+4) (by omega) (by omega))

/-- The max rule never makes two consecutive descents. This argument was
suggested in the A352976 project note by 7fff-zip. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L669-L679 (via LTS Wiki)
lemma rebound (n : ℕ) : a (n+2) < a (n+1) → a (n+2) < a (n+3) := by
  induction n with
  | zero => simp [a_two,a_one]
  | succ n ih =>
    intro h
    change a (n+3) < a (n+2) at h
    have before : a (n+1) ≤ a (n+2) := by
      by_contra! ht
      exact h.not_gt (ih ht)
    apply rising_same
    rw [max_eq_left before,max_eq_right h.le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L681-L684 (via LTS Wiki)
lemma later_fresh {i n : ℕ} (hi : n+2 < i) : a i ∉ terms n := by
  intro hx
  obtain ⟨j,hj,hb,he⟩ := (mem_terms _ _).mp hx
  exact a_ne j i hj (by omega) he

/-- A prime term can never have a smaller successor. -/
lemma prime_up {i : ℕ} (hi : 1 ≤ i) (hp : (a i).Prime) : a i < a (i+1) := by
  by_cases hl : i=1
  · subst i; rw [a_one] at hp; exact (Nat.not_prime_one hp).elim
  obtain ⟨n,rfl⟩ : ∃ n, i=n+2 := ⟨i-2,by omega⟩
  by_cases drop : a (n+2) < a (n+1)
  · exact rebound n drop
  obtain ⟨p,pr,div,d,_⟩ := shared n
  rw [max_eq_left (le_of_not_gt drop)] at div
  have eq := ((Nat.dvd_prime hp).mp div).resolve_left pr.ne_one
  rw [eq] at d
  exact lt_of_le_of_ne (Nat.le_of_dvd (a_pos _ (by omega)) d)
    (a_ne _ _ (by omega) (by omega))

lemma free_prod {n t : ℕ} (pt : t.Prime) (hp : (a (n+4)).Prime)
    (tz : t ∣ a (n+3)) (hr : a (n+3) < a (n+4)) :
    t * a (n+4) ∉ terms (n+2) := by
  have zlt : a (n+3) < t * a (n+4) := hr.trans_le (Nat.le_mul_of_pos_left _ pt.pos)
  intro used
  obtain ⟨i,hi,bi,ei⟩ := (mem_terms _ _).mp used
  have lo : 2 < a i := by rw [ei]; have := hp.two_le; have := pt.two_le; nlinarith
  have far : 3 ≤ i := by
    by_contra! h
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · rw [a_one] at lo; omega
    · rw [a_two] at lo; omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  have hv : a (n+4) < t * a (n+4) := by nlinarith [hp.pos,pt.two_le]
  have kb : k+3 ≤ n+2 := by
    by_contra! h
    rcases (show k=n ∨ k=n+1 by omega) with rfl|rfl
    · exact zlt.ne ei
    · exact hv.ne ei
  obtain ⟨r,pr,rc,rd,_⟩ := shared k
  rw [ei] at rd
  rcases pr.dvd_mul.mp rd with rt|rv
  · rw [((Nat.dvd_prime pt).mp rt).resolve_left pr.ne_one] at rc
    have h := candidate pt (a_pos (n+3) (by omega)) (later_fresh (n:=k) (i:=n+3) (by omega)) rc tz
    omega
  · rw [((Nat.dvd_prime hp).mp rv).resolve_left pr.ne_one] at rc
    have h := candidate hp hp.pos (later_fresh (n:=k) (by omega)) rc dvd_rfl
    omega

/-- Before a rising prime v the two terms u,z satisfy z < v < u.
Some prime t divides both z and u. The unused tv blocks a new record. -/
lemma rising_barrier (n : ℕ) (hp : (a (n+4)).Prime) (hr : a (n+3) < a (n+4)) :
    a (n+5) ≤ a (n+2) := by
  obtain ⟨p,pp,pc,pv,_⟩ := shared (n+1)
  change p ∣ max (a (n+3)) (a (n+2)) at pc
  have pe := ((Nat.dvd_prime hp).mp pv).resolve_left pp.ne_one
  rw [pe] at pc
  have hu := Nat.le_of_dvd (lt_of_lt_of_le (a_pos _ (by omega)) (le_max_right _ _)) pc
  have ul : a (n+4) < a (n+2) := by
    have := a_ne (n+2) (n+4) (by omega) (by omega)
    omega
  rw [max_eq_right (by omega)] at pc
  have rise : a (n+1) ≤ a (n+2) := by
    by_contra! h
    have := rebound n h
    omega
  obtain ⟨t,pt,tc,tz,_⟩ := shared n
  rw [max_eq_left rise] at tc
  have tv : t ≠ a (n+4) := ((Nat.le_of_dvd (a_pos _ (by omega)) tz).trans_lt hr).ne
  have prod := ((Nat.coprime_primes pt hp).mpr tv).mul_dvd_of_dvd_of_dvd tc pc
  have h := candidate (n:=n+2) hp (Nat.mul_pos pt.pos hp.pos) (free_prod pt hp tz hr)
    (by change a (n+4) ∣ max (a (n+4)) (a (n+3)); rw [max_eq_left hr.le]) (dvd_mul_left _ _)
  exact h.trans (Nat.le_of_dvd (a_pos _ (by omega)) prod)

/-- The larger predecessor producing a record above the initial segment is composite. -/
lemma record_composite (n : ℕ) (hn : 2 ≤ n) (recHigh : a n < a (n+3)) :
    ¬ (max (a (n+2)) (a (n+1))).Prime := by
  intro h
  rcases lt_or_gt_of_ne (a_ne (n+1) (n+2) (by omega) (by omega)) with h1|h1
  · rw [max_eq_left h1.le] at h
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    exact recHigh.not_ge (rising_barrier k h h1)
  · rw [max_eq_right h1.le] at h
    exact h1.not_ge (prime_up (by omega) h).le

/-- A second moment inequality for divisibilities in U inside [1,X]. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L123-L237 (via LTS Wiki)
lemma moment {S U : Finset ℕ} {X : ℕ} (prime : ∀ r ∈ S, r.Prime)
    (inc : U ⊆ Ioc 0 X) :
    (∑ r ∈ S, (((U.filter (fun x => r ∣ x)).card : ℕ) : ℝ))^2 ≤
      U.card * ((X:ℝ)*(∑ r ∈ S, (1:ℝ)/r) + X*(∑ r ∈ S, (1:ℝ)/r)^2) := by
  classical
  let I := Ioc 0 X
  let b (r x : ℕ) : ℝ := if r ∣ x then 1 else 0
  let w (x : ℕ) := ∑ r ∈ S, b r x
  let σ := ∑ r ∈ S, (1:ℝ)/r
  let Q := ∑ x ∈ I, (w x)^2
  have total (r : ℕ) : ∑ x ∈ I, b r x = ((X/r : ℕ) : ℝ) := by
    simp only [b,I,sum_boole,Nat.Ioc_filter_dvd_card_eq_div]
  have pair (r s : ℕ) (hr : r ∈ S) (hs : s ∈ S) :
      (∑ x ∈ I, b r x*b s x) ≤
        (if r=s then (X:ℝ)*(1/r) else 0) + (X:ℝ)*((1/r)*(1/s)) := by
    by_cases he : r=s
    · subst s
      have idem (x : ℕ) : b r x*b r x=b r x := by by_cases h : r∣x <;> simp [b,h]
      simp_rw [idem]
      rw [total]
      simp only [if_true, mul_one_div]
      have e : ((X/r:ℕ):ℝ) ≤ X/(r:ℝ) := Nat.cast_div_le
      exact e.trans (le_add_of_nonneg_right (by positivity))
    · have cop := (Nat.coprime_primes (prime r hr) (prime s hs)).mpr he
      have cross (x : ℕ) : b r x*b s x=b (r*s) x := by
        by_cases h : r∣x ∧ s∣x
        · simp [b,h.1,h.2,cop.mul_dvd_of_dvd_of_dvd h.1 h.2]
        · have ne : ¬ r*s∣x := fun hh => h ⟨(dvd_mul_right _ _).trans hh,(dvd_mul_left _ _).trans hh⟩
          rcases not_and_or.mp h with h|h <;> simp [b,h,ne]
      simp_rw [cross]
      rw [total,if_neg he,zero_add]
      have upper : ((X/(r*s):ℕ):ℝ) ≤ X/((r*s:ℕ):ℝ) := Nat.cast_div_le
      push_cast at upper
      convert upper using 1; ring
  have highQ : Q ≤ X*σ+X*σ^2 := by
    have expansion : Q=∑ r ∈ S, ∑ s ∈ S, ∑ x ∈ I, b r x*b s x := by
      dsimp only [Q,w]
      simp_rw [sq,Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    rw [expansion]
    apply le_trans (sum_le_sum (fun r hr => sum_le_sum (fun s hs => pair r s hr hs)))
    simp_rw [sum_add_distrib]
    have diag : (∑ r ∈ S, ∑ s ∈ S, if r=s then (X:ℝ)*(1/r) else 0)=X*σ := by
      rw [show (X:ℝ)*σ=∑ r ∈ S, (X:ℝ)*(1/r) by exact mul_sum _ _ _]
      exact sum_congr rfl (fun r hr => by simp [hr])
    rw [diag]
    apply le_of_eq
    congr 1
    dsimp only [σ]
    simp_rw [←mul_assoc (X:ℝ),←mul_sum,←sum_mul,←mul_sum]
    ring
  have hs : (∑ x ∈ U, w x) = ∑ r ∈ S, (((U.filter (fun x => r ∣ x)).card : ℕ) : ℝ) := by
    dsimp only [w]
    rw [sum_comm]
    simp only [b,sum_boole]
  rw [←hs]
  apply (sq_sum_le_card_mul_sum_sq (s:=U) (f:=w)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg inc (fun x _ _ => sq_nonneg (w x))).trans highQ

lemma floor_bound (r X : ℕ) (hr : 0 < r) :
    (X:ℝ)*(1/r) ≤ ((X/r:ℕ):ℝ)+1 := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  rw [mul_one_div,div_le_iff₀ rp]
  have h := Nat.lt_mul_div_succ X hr
  rw [mul_comm] at h
  exact_mod_cast h.le

lemma avoid {S E : Finset ℕ} {X : ℕ} (hx : 0 < X)
    (hs : ∀ r ∈ S, r.Prime ∧ r ≤ X)
    (he : E ⊆ Ioc 0 X) (ha : ∀ r ∈ S, ∀ x ∈ E, ¬ r ∣ x) :
    (E.card:ℝ) * (∑ r ∈ S, (1:ℝ)/r) ≤ 3*X := by
  let U := Ioc 0 X \ E
  let σ := ∑ r ∈ S, (1:ℝ)/r
  let A := ∑ r ∈ S, (((U.filter (fun x => r ∣ x)).card : ℕ) : ℝ)
  have hX : (0:ℝ) < X := by exact_mod_cast hx
  have hσ : 0 ≤ σ := sum_nonneg fun _ _ => by positivity
  have hu : (U.card:ℝ)+E.card=X := by
    exact_mod_cast (card_sdiff_add_card_eq_card he).trans (by simp)
  have hcs : A^2 ≤ U.card*((X:ℝ)*σ + X*σ^2) :=
    moment (fun r hr => (hs r hr).1) sdiff_subset
  have lo : (X:ℝ)*σ ≤ A+X := by
    have hbound (r) (hr : r ∈ S) :
        (X:ℝ)*(1/r) ≤ (((U.filter (fun x => r ∣ x)).card : ℕ) : ℝ)+1 := by
      have eq : U.filter (fun x => r ∣ x) = (Ioc 0 X).filter (fun x => r ∣ x) := by
        ext x
        simp only [mem_filter,U,mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun e => ha r hr x e h.2⟩,h.2⟩⟩
      rw [eq,Nat.Ioc_filter_dvd_card_eq_div]
      exact floor_bound r X (hs r hr).1.pos
    have count : (S.card:ℝ) ≤ X := by
      exact_mod_cast (card_le_card (show S ⊆ Ioc 0 X from fun r hr =>
        mem_Ioc.mpr ⟨(hs r hr).1.pos,(hs r hr).2⟩)).trans (by simp)
    have h := sum_le_sum hbound
    rw [←mul_sum,sum_add_distrib] at h
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      h.trans (add_le_add_right (show ∑ _r ∈ S,(1:ℝ) ≤ (X:ℝ) by simpa using count) A)
  by_cases hz : σ=0
  · change (E.card:ℝ)*σ ≤ _
    rw [hz,mul_zero]; positivity
  have pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hz)
  have hu' : (U.card:ℝ) ≤ X := by linarith [Nat.cast_nonneg (α:=ℝ) E.card]
  have hu'' : (E.card:ℝ) ≤ X := by linarith [Nat.cast_nonneg (α:=ℝ) U.card]
  by_cases le : σ ≤ 1
  · change (E.card:ℝ)*σ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) E.card),hu'',hX]
  have hil : ((X:ℝ)*σ-X)^2 ≤ A^2 :=
    pow_le_pow_left₀ (by nlinarith) (by linarith) 2
  have hsq := hil.trans hcs
  change (E.card:ℝ)*σ ≤ _
  apply le_of_mul_le_mul_left _ (mul_pos hX pos)
  nlinarith only [hsq,congrArg (fun y : ℝ => y * ((X:ℝ)*σ^2)) hu,
    mul_le_mul_of_nonneg_right hu' (mul_pos hX pos).le, sq_nonneg (X:ℝ)]

lemma separated {C B : ℕ} (_hB : 0 < B) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ E F : Finset ℕ, E ⊆ Ioc 0 (C*n) → F ⊆ Ioc 0 (C*n) →
      n ≤ E.card → (∀ e ∈ E, ∀ f ∈ F, Nat.Coprime e f) → B*F.card < n := by
  classical
  obtain ⟨S,prime,large⟩ : ∃ S : Finset ℕ, (∀ r ∈ S, Nat.Prime r) ∧
      (3:ℝ)*C*(B+1) < ∑ r ∈ S, (1:ℝ)/r := by
    by_contra! bound
    apply not_summable_one_div_on_primes
    apply summable_of_sum_le (c:=(3:ℝ)*C*(B+1))
    · intro n; simp only [Set.indicator_apply]; split <;> positivity
    intro T
    simpa only [sum_filter,Set.indicator_apply, Set.mem_ofPred_eq] using
      bound (T.filter Nat.Prime) (fun r hr => (mem_filter.mp hr).2)
  refine ⟨S.sup id + 1,fun n hn E F he hf hne hdis => ?_⟩
  by_contra! big
  have hnx : n ≤ C*n := hne.trans ((card_le_card he).trans (by simp))
  have hx : 0 < C*n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let P := fun r : ℕ => ∀ e ∈ E, ¬ r ∣ e
  have hs (r) (hr : r ∈ S) : r.Prime ∧ r ≤ C*n :=
    ⟨prime r hr, (le_sup (f:=id) hr).trans ((Nat.le_of_succ_le hn).trans hnx)⟩
  have h₁ := avoid (E:=E) (S:=S.filter P) hx
    (fun r hr => hs r (mem_filter.mp hr).1) he (fun _ hr => (mem_filter.mp hr).2)
  have h₂ := avoid (E:=F) (S:=S.filter (fun r => ¬P r)) hx
    (fun r hr => hs r (mem_filter.mp hr).1) hf (by
      intro r hr f hff hd
      apply (mem_filter.mp hr).2
      intro e hee he'
      exact (prime r (mem_filter.mp hr).1).not_dvd_one
        (by simpa only [(hdis e hee f hff).gcd_eq_one] using Nat.dvd_gcd he' hd))
  have r1 := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ E.card by exact_mod_cast hne)
    (show 0 ≤ ∑ r ∈ S.filter P,(1:ℝ)/r from sum_nonneg fun _ _ => by positivity)
  have r2 := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (B:ℝ)*F.card by exact_mod_cast big)
    (show 0 ≤ ∑ r ∈ S.filter (fun r => ¬P r),(1:ℝ)/r from sum_nonneg fun _ _ => by positivity)
  rw [←sum_filter_add_sum_filter_not S P] at large
  push_cast at h₁ h₂
  nlinarith only [r1,r2,h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) B),
    mul_lt_mul_of_pos_left large hn']

lemma slice {X Y b r : ℕ} (h : X+2*b ≤ Y) (hr : 0 < r) (hrb : r ≤ b) :
    (b:ℝ)*(1/r) ≤ (((Ioc X Y).filter fun x => r ∣ x).card:ℝ) := by
  have sub : (Ioc 0 Y).filter (fun x => r ∣ x) ⊆
      (Ioc 0 X).filter (fun x => r ∣ x) ∪ (Ioc X Y).filter (fun x => r ∣ x) := by
    intro x hx
    simp only [mem_union,mem_filter,mem_Ioc] at *
    rcases le_or_gt x X with l|l
    · exact Or.inl ⟨⟨hx.1.1,l⟩,hx.2⟩
    · exact Or.inr ⟨⟨l,hx.1.2⟩,hx.2⟩
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div] at c
  have ub : ((Y/r:ℕ):ℝ) ≤ ((X/r:ℕ):ℝ) + (((Ioc X Y).filter fun x => r ∣ x).card:ℝ) :=
    by exact_mod_cast c
  have h1 : (X:ℝ)+2*b ≤ Y := by exact_mod_cast h
  have h2 : 1 ≤ (b:ℝ)*(1/r) := by
    rw [mul_one_div]
    exact (one_le_div (by exact_mod_cast hr)).mpr (by exact_mod_cast hrb)
  have h3 : ((X/r:ℕ):ℝ) ≤ (X:ℝ)*(1/r) := by rw [mul_one_div]; exact Nat.cast_div_le
  linarith only [ub,h2,h3,floor_bound r Y hr,mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1:ℝ)/r by positivity)]

/-- Few high labels force a small reciprocal sum of primes whose multiples
saturate the next slice. -/
lemma tiny {b C X Y : ℕ} {S U : Finset ℕ}
    (hb : 0 < b) (hc : 1 ≤ C) (hxy : X + 2*b ≤ Y) (hy : Y ≤ C*b)
    (prime : ∀ r ∈ S, r.Prime ∧ r ≤ b) (sub : U ⊆ Ioc 0 Y)
    (mult : ∀ r ∈ S, ∀ x ∈ Ioc X Y, r ∣ x → x ∈ U)
    (few : 200*C*C*U.card < b) : (100:ℝ)*C*(∑ r ∈ S,(1:ℝ)/r) < 1 := by
  let σ := ∑ r ∈ S,(1:ℝ)/r
  let A := ∑ r ∈ S, (((U.filter (fun x => r ∣ x)).card : ℕ) : ℝ)
  have lo : (b:ℝ)*σ ≤ A := by
    dsimp [σ,A]
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    apply (slice hxy (prime r hr).1.pos (prime r hr).2).trans
    apply Nat.cast_le.mpr
    exact card_le_card fun x hx => by
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mult r hr x h1 h2,h2⟩
  have high : A^2 ≤ U.card*((Y:ℝ)*σ + Y*σ^2) := moment (fun r hr => (prime r hr).1) sub
  have cp : (1:ℝ) ≤ C := by exact_mod_cast hc
  have f : (200:ℝ)*C*C*U.card < b := by exact_mod_cast few
  have y : (Y:ℝ) ≤ (C:ℝ)*b := by exact_mod_cast hy
  have bs : (0:ℝ) < b := by exact_mod_cast hb
  have sn : 0 ≤ σ := sum_nonneg fun _ _ => by positivity
  have sq := (pow_le_pow_left₀ (mul_nonneg bs.le sn) lo 2).trans high
  by_cases hz : σ=0
  · change (100:ℝ)*C*σ < 1
    rw [hz,mul_zero];norm_num
  have hs : 0 < σ := lt_of_le_of_ne sn (Ne.symm hz)
  have bound : (b:ℝ)*σ ≤ U.card*C*(1+σ) := by
    apply le_of_mul_le_mul_left _ (mul_pos bs hs)
    nlinarith only [sq,mul_le_mul_of_nonneg_right y
      (show 0 ≤ (U.card:ℝ)*(σ+σ^2) by positivity)]
  change (100:ℝ)*C*σ < 1
  apply lt_of_mul_lt_mul_left _ bs.le
  nlinarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ (200:ℝ)*C by positivity),
    mul_lt_mul_of_pos_right f (show 0 < 1+σ by positivity),
    mul_le_mul_of_nonneg_right cp (mul_pos bs hs).le]

/-- Each label has at most two children in the sequence. -/
lemma twice {P C : Finset ℕ} (cover : ∀ x ∈ P, ∃ v ∈ C, ∃ i : ℕ, a i=v ∧
    (a (i+1) = x ∨ a (i+2) = x)) : P.card ≤ 2*C.card := by
  classical
  let j := Function.invFun a
  have sub : P ⊆ C.image (fun v => a (j v+1)) ∪ C.image (fun v => a (j v+2)) := by
    intro x hx
    obtain ⟨v,hv,i,rfl,he⟩ := cover x hx
    have eq : j (a i) = i := Function.leftInverse_invFun a_injective i
    rcases he with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨_,hv,by rw [eq]; exact h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hv,by rw [eq]; exact h⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

/-- A child above X has a parent v whose every prime factor is saturated
through X in the prefix U. -/
lemma parent {X L : ℕ} (hx : 2 ≤ X) (U : Finset ℕ)
    (hu : ∀ x, x ∈ U ↔ ∃ i, 1 ≤ i ∧ i ≤ L ∧ a i=x) {x : ℕ} (mem : x ∈ U)
    (large : X < x) :
    ∃ v ∈ U, 1 < v ∧ 1 < x.gcd v ∧
      (∀ r : ℕ, r.Prime → r ∣ v → ∀ y ∈ Ioc 0 X, r ∣ y → y ∈ U) ∧
      ∃ i, a i = v ∧ (a (i+1) = x ∨ a (i+2) = x) := by
  obtain ⟨j,hj,bj,rfl⟩ := (hu x).mp mem
  have hj3 : 3 ≤ j := by
    by_contra! h
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
    · rw [a_one] at large; omega
    · rw [a_two] at large; omega
  obtain ⟨n,rfl⟩ : ∃ n, j=n+3 := ⟨j-3,by omega⟩
  let v := max (a (n+2)) (a (n+1))
  obtain ⟨i,hi,hb,e,adj⟩ : ∃ i, 1 ≤ i ∧ i ≤ L ∧ a i=v ∧
      (a (i+1) = a (n+3) ∨ a (i+2) = a (n+3)) := by
    rcases max_choice (a (n+2)) (a (n+1)) with hv|hv
    · exact ⟨n+2,by omega,by omega,hv.symm,Or.inl rfl⟩
    · exact ⟨n+1,by omega,by omega,hv.symm,Or.inr rfl⟩
  refine ⟨v,(hu v).mpr ⟨i,hi,hb,e⟩,two_le_max n,(selected n).2.2,?_,i,e,adj⟩
  intro r pr dv y hy dy
  obtain ⟨pos,by'⟩ := mem_Ioc.mp hy
  by_contra free
  have miss : y ∉ terms n := by
    intro old
    obtain ⟨k,hk,bk,eq⟩ := (mem_terms _ _).mp old
    exact free ((hu y).mpr ⟨k,hk,by omega,eq⟩)
  exact large.not_ge ((candidate pr pos miss dv dy).trans by')

lemma sparse {C B : ℕ} (hB : 0 < B) : ∃ n₀, ∀ n ≥ n₀, ∀ L X : ℕ,
    2 ≤ X → L+n ≤ X → X ≤ C*n → ∀ U : Finset ℕ,
    (∀ x, x ∈ U ↔ ∃ i, 1 ≤ i ∧ i ≤ L ∧ a i=x) → U ⊆ Ioc 0 (C*n) →
    B*(U.filter (fun x => X < x)).card < n := by
  obtain ⟨n₀,h₀⟩ := separated (C:=C) (B:=B*2) (by positivity)
  refine ⟨n₀,fun n hn L X hx hl hx' U hu bound => ?_⟩
  let E := Ioc 0 X \ U
  let F := U.filter (fun v => ∀ e ∈ E, Nat.Coprime e v)
  have cardU : U.card ≤ L := by
    have sub : U ⊆ (Ioc 0 L).image a := by
      intro x h
      obtain ⟨i,hi,bi,eq⟩ := (hu _).mp h
      exact mem_image.mpr ⟨i,mem_Ioc.mpr ⟨hi,bi⟩,eq⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have cardE : n ≤ E.card := by
    have := card_le_card_sdiff_add_card (s:=Ioc 0 X) (t:=U)
    simp only [Nat.card_Ioc,Nat.sub_zero] at this
    unfold E
    omega
  have few := h₀ n hn E F (sdiff_subset.trans (Ioc_subset_Ioc_right hx'))
    ((filter_subset _ U).trans bound) cardE (fun e he _ hf => (mem_filter.mp hf).2 e he)
  have c : (U.filter (fun x => X < x)).card ≤ 2*F.card := by
    apply twice
    intro x h
    obtain ⟨hu',gt⟩ := mem_filter.mp h
    obtain ⟨v,hv,_,_,sat,adj⟩ := parent hx U hu hu' gt
    refine ⟨v,mem_filter.mpr ⟨hv,?_⟩,adj⟩
    intro e he
    have he' := mem_sdiff.mp he
    exact Nat.coprime_of_dvd (fun p hp pe pv => he'.2 (sat p hp pv e he'.1 pe))
  rw [Nat.mul_assoc] at few
  exact lt_of_le_of_lt (Nat.mul_le_mul_left B c) few

lemma cover_count {S : Finset ℕ} {Z r : ℕ} :
    let V := S.biUnion (fun t => ((Ioc 0 (Z/r)).filter (fun x => t ∣ x)).image (fun u => r*u))
    (V.card:ℝ) ≤ (Z:ℝ)/r*(∑ t ∈ S,(1:ℝ)/t) := by
  intro V
  rw [mul_sum]
  refine (Nat.cast_le.mpr (show V.card ≤ ∑ t ∈ S,
      (((Ioc 0 (Z/r)).filter (fun x => t ∣ x)).image (fun u => r*u)).card from card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun t _ => ?_
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [Nat.Ioc_filter_dvd_card_eq_div,mul_one_div]
  exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right Nat.cast_div_le (by positivity))

lemma lower_guard {S : Finset ℕ} {C r : ℕ} (prime : ∀ t ∈ S, t.Prime) (mem : r ∈ S)
    (small : (100:ℝ)*C*(∑ t ∈ S,(1:ℝ)/t) < 1) : C < r := by
  by_contra! h
  have hr : (0:ℝ) < r := by exact_mod_cast (prime r mem).pos
  have le : (1:ℝ)/r ≤ ∑ t ∈ S,(1:ℝ)/t := single_le_sum (f:=fun t : ℕ => (1:ℝ)/t) (fun _ _ => by positivity) mem
  have lt := (mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ 100*C by positivity)).trans_lt small
  rw [mul_one_div,div_lt_iff₀ hr,one_mul] at lt
  linarith [show (r:ℝ) ≤ C by exact_mod_cast h]

/-- If an entire row r is filled by the end of the prefix, a multiple in the
last slice is either covered by another fast prime or has a parent which
is itself such a multiple, apart from the single possible parent r. -/
lemma no_fast {C b Y Z L r : ℕ} {U : Finset ℕ} (hc : 1 ≤ C)
    (hy : 2 ≤ Y) (gap : Y + 8*b ≤ Z) (hz : Z = C*b)
    (hu : ∀ x, x ∈ U ↔ ∃ i, 1 ≤ i ∧ i ≤ L ∧ a i=x) (lim : U ⊆ Ioc 0 Z)
    (pr : r.Prime) (rb : r ≤ b) (full : ∀ x ∈ Ioc 0 Z, r ∣ x → x ∈ U)
    (S : Finset ℕ) (hs : ∀ t, t ∈ S ↔ t.Prime ∧ t ≤ b ∧ ∀ x ∈ Ioc 0 Y, t ∣ x → x ∈ U)
    (small : (100:ℝ)*C*(∑ t ∈ S,(1:ℝ)/t) < 1) : False := by
  have sr : r ∈ S :=
    (hs r).mpr ⟨pr,rb,fun x hx => full x ((Ioc_subset_Ioc_right (by omega : Y ≤ Z)) hx)⟩
  have cr := lower_guard (fun t ht => ((hs t).mp ht).1) sr small
  have rp := pr.pos
  have zrb : Z/r ≤ b := by
    have := Nat.mul_div_le Z r
    exact Nat.le_of_mul_le_mul_left (this.trans (hz.le.trans (Nat.mul_le_mul_right b cr.le))) rp
  let V := S.biUnion (fun t => ((Ioc 0 (Z/r)).filter (fun x => t ∣ x)).image (fun u => r*u))
  have mark (x s : ℕ) (px : 0 < x) (bx : x ≤ Z) (dx : r ∣ x)
      (ps : s.Prime) (ds : s ∣ x/r) (sat : ∀ u ∈ Ioc 0 Y, s ∣ u → u ∈ U) : x ∈ V := by
    have xeq := Nat.mul_div_cancel' dx
    have pos : 0 < x/r := by by_contra! q; rw [Nat.eq_zero_of_le_zero q,mul_zero] at xeq; omega
    have up : x/r ≤ Z/r := Nat.div_le_div_right bx
    have sb := (Nat.le_of_dvd pos ds).trans (up.trans zrb)
    exact mem_biUnion.mpr ⟨s,(hs s).mpr ⟨ps,sb,sat⟩,mem_image.mpr
      ⟨x/r,mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,up⟩,ds⟩,xeq⟩⟩
  let P := (Ioc Y Z).filter (fun x => r ∣ x)
  have cover : (P \ V).card ≤ 2*(insert r V).card := by
    apply twice
    intro x hx
    obtain ⟨hx,notin⟩ := mem_sdiff.mp hx
    obtain ⟨hh,dx⟩ := mem_filter.mp hx
    obtain ⟨yx,xz⟩ := mem_Ioc.mp hh
    have px : 0 < x := by omega
    obtain ⟨v,hv,pv,g,sat,adj⟩ := parent hy U hu (full x (mem_Ioc.mpr ⟨px,xz⟩) dx) yx
    have rv : r ∣ v := by
      obtain ⟨s,ps,ds⟩ := Nat.exists_prime_and_dvd g.ne'
      have sx := ds.trans (Nat.gcd_dvd_left _ _)
      have sv := ds.trans (Nat.gcd_dvd_right _ _)
      rw [←Nat.mul_div_cancel' dx] at sx
      rcases ps.dvd_mul.mp sx with sr'|sx'
      · rwa [←((Nat.dvd_prime pr).mp sr').resolve_left ps.ne_one]
      exact False.elim (notin (mark x s px xz dx ps sx' (sat s ps sv)))
    refine ⟨v,?_,adj⟩
    by_cases eq : v=r
    · simp [eq]
    apply mem_insert_of_mem
    have nv : v/r ≠ 1 := by
      intro h
      have := Nat.mul_div_cancel' rv
      rw [h,mul_one] at this
      exact eq this.symm
    obtain ⟨s,ps,ds⟩ := Nat.exists_prime_and_dvd nv
    apply mark v s (by omega) (mem_Ioc.mp (lim hv)).2 rv ps ds
    exact sat s ps (ds.trans (Nat.div_dvd_of_dvd rv))
  have pc : P.card ≤ 2+3*V.card := by
    have c := card_le_card_sdiff_add_card (s:=P) (t:=V)
    have := card_insert_le r V
    omega
  have count : (P.card:ℝ) ≤ 2+3*(V.card:ℝ) := by exact_mod_cast pc
  have lb : ((4*b:ℕ):ℝ)*(1/r) ≤ (P.card:ℝ) := slice (by omega) rp (by omega)
  have vc : (V.card:ℝ) ≤ (Z:ℝ)/r*(∑ t ∈ S,(1:ℝ)/t) := cover_count
  have rr : (0:ℝ) < r := by exact_mod_cast rp
  rw [←mul_div_right_comm,le_div_iff₀ rr,hz] at vc
  push_cast at vc lb
  rw [mul_one_div,div_le_iff₀ rr] at lb
  have pos : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have up : (r:ℝ) ≤ b := by exact_mod_cast rb
  nlinarith only [vc,lb,mul_le_mul_of_nonneg_right count rr.le,up,pos,
    mul_lt_mul_of_pos_left small pos]

/-- Near-linear envelope, with a fixed additive slack in the coefficient. -/
theorem envelope (k : ℕ) : ∃ b₀, ∀ b ≥ b₀, ∀ i ≤ k*b, a i ≤ (k+11)*b := by
  classical
  let C := k+11
  let B := 200*C*C
  have hc : 1 ≤ C := by unfold C; omega
  obtain ⟨m,hm⟩ := sparse (C:=C) (B:=B) (by unfold B; positivity)
  let early := (range 5).sup a
  refine ⟨m+C+early,fun b hb => ?_⟩
  let X := k*b+b
  let Y := X+2*b
  let Z := C*b
  have pos : 0 < b := by omega
  have x2 : 2 ≤ X := by unfold X; unfold C at hb; omega
  have eq : Z = Y+8*b := by unfold Z C Y X; ring
  have bz : b ≤ Z := Nat.le_mul_of_pos_left b hc
  have zsq : Z ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_right b (by omega : C ≤ b)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    change a i ≤ Z
    by_contra! gt
    have big : 5 ≤ i := by
      by_contra! h
      have ai : a i ≤ early := le_sup (f:=a) (mem_range.mpr h)
      omega
    obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
    have prev (j : ℕ) (hj : j < n+3) : a j ≤ Z := ih j hj (hj.le.trans hi)
    let U := (Ioc 0 (n+2)).image a
    have hu (x : ℕ) : x ∈ U ↔ ∃ j, 1 ≤ j ∧ j ≤ n+2 ∧ a j=x := by
      simp only [U,mem_image,mem_Ioc,and_assoc,Nat.succ_le_iff]
    have lim : U ⊆ Ioc 0 Z := by
      intro x hx
      obtain ⟨j,hj,bj,rfl⟩ := (hu x).mp hx
      exact mem_Ioc.mpr ⟨a_pos _ hj,prev j (by omega)⟩
    have hthin : B*(U.filter (fun x => X < x)).card < b :=
      hm b (by omega) (n+2) X x2 (by unfold X; omega) (by change X ≤ Z;omega) U hu lim
    let S := (Nat.primesLE b).filter (fun t => ∀ x ∈ Ioc 0 Y, t ∣ x → x ∈ U)
    have hs (t) : t ∈ S ↔ Nat.Prime t ∧ t ≤ b ∧ ∀ x ∈ Ioc 0 Y, t ∣ x → x ∈ U := by
      simp only [S,mem_filter,Nat.mem_primesLE]; tauto
    let W := U.filter (fun x => X < x ∧ x ≤ Y)
    have few : B*W.card < b := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left B (card_le_card ?_)) hthin
      exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
    have small : (100:ℝ)*C*(∑ r ∈ S,(1:ℝ)/r) < 1 :=
      tiny (X:=X) (Y:=Y) (U:=W) pos hc le_rfl (by change Y ≤ Z;omega)
        (fun r hr => ⟨((hs r).mp hr).1,((hs r).mp hr).2.1⟩)
        (fun x hx => mem_Ioc.mpr ⟨(mem_Ioc.mp (lim (mem_filter.mp hx).1)).1,(mem_filter.mp hx).2.2⟩)
        (fun r hr x hx d => mem_filter.mpr ⟨((hs r).mp hr).2.2 x
          (mem_Ioc.mpr ⟨lt_trans (by omega : 0 < X) (mem_Ioc.mp hx).1,(mem_Ioc.mp hx).2⟩) d,mem_Ioc.mp hx⟩) few
    let v := max (a (n+2)) (a (n+1))
    have v2 : 2 ≤ v := two_le_max n
    have vz : v ≤ Z := max_le (prev _ (by omega)) (prev _ (by omega))
    have nonprime : ¬v.Prime := record_composite n (by omega) ((prev n (by omega)).trans_lt gt)
    have sm := (Nat.minFac_sq_le_self (by omega : 0 < v) nonprime).trans (vz.trans zsq)
    have rb : v.minFac ≤ b := by nlinarith
    have pr := Nat.minFac_prime (by omega : v ≠ 1)
    refine no_fast (Y:=Y) hc (by unfold Y;omega) eq.ge rfl hu lim pr rb ?_ S hs small
    intro x hx d
    by_contra free
    have notold : x ∉ terms n := by
      intro h
      exact free ((hu x).mpr ((mem_terms n x).mp h))
    exact gt.not_ge ((candidate pr (mem_Ioc.mp hx).1 notold (Nat.minFac_dvd v) d).trans (mem_Ioc.mp hx).2)

/-- In particular, the running record divided by the prefix length tends to one.
The reverse bound follows by counting the distinct positive terms. -/
theorem records (d : ℕ) (hd : 0 < d) :
    ∃ N, ∀ n ≥ N, ∀ i ≤ n, d * a i ≤ (d+1)*n := by
  let k := 22*d
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨B,cert⟩ := envelope k
  refine ⟨k*(B+2*d+2),fun n hn i hi => ?_⟩
  let b := n/k+1
  have bn : k*(b-1) ≤ n := by simpa [b] using Nat.mul_div_le n k
  have nb : n < k*b := Nat.lt_mul_div_succ n hk
  have hb : B+2*d+2 < b := Nat.lt_of_mul_lt_mul_left (hn.trans_lt nb)
  have upper := cert b (by omega) i (hi.trans nb.le)
  have kn : k*b ≤ n+k := by dsimp [b]; rw [mul_add,mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n k) _
  have hk' : k=22*d := rfl
  have want : 2*(d+1) ≤ b := by omega
  rw [hk'] at kn upper
  nlinarith only [Nat.mul_le_mul_left d upper,
    Nat.mul_le_mul_left (d+1) kn, Nat.mul_le_mul_left (11*d) want]

/-- A prime needs an earlier multiple distinct from itself. -/
lemma prior_prime {q i : ℕ} (hq : q.Prime) (big : 2 < q) (hi : 1 ≤ i)
    (hit : a i=q) : ∃ j < i, 2*q ≤ a j := by
  have far : 3 ≤ i := by
    by_contra! h
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · rw [a_one] at hit;omega
    · rw [a_two] at hit;omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  obtain ⟨p,pp,pv,pd,_⟩ := shared k
  rw [hit] at pd
  rw [((Nat.dvd_prime hq).mp pd).resolve_left pp.ne_one] at pv
  obtain ⟨j,hj,bj,d⟩ : ∃ j, 1 ≤ j ∧ j < k+3 ∧ q ∣ a j := by
    rcases max_choice (a (k+2)) (a (k+1)) with h|h
    · rw [h] at pv; exact ⟨k+2,by omega,by omega,pv⟩
    · rw [h] at pv; exact ⟨k+1,by omega,by omega,pv⟩
  refine ⟨j,bj,?_⟩
  obtain ⟨t,ht⟩ := d
  have pos := a_pos _ hj
  have ne := a_ne _ _ hj bj
  have tw : 2 ≤ t := by
    by_contra! h
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp_all
  rw [ht,mul_comm q]
  exact Nat.mul_le_mul_right _ tw

/-- If p becomes inactive, a late pq requires an earlier q-multiple at least
(p+1)q. This is independent of whether q ever recurs. -/
lemma prior_pair {p q N i : ℕ} (off : ∀ j ≥ N, ¬p ∣ max (a j) (a (j+1)))
    (pp : p.Prime) (pq : q.Prime) (far : N+4 ≤ i) (hit : a i=p*q) :
    ∃ j < i, (p+1)*q ≤ a j := by
  obtain ⟨n,rfl⟩ : ∃ n, i=n+4 := ⟨i-4,by omega⟩
  have down : a (n+4) < a (n+3) := by
    by_contra! h
    apply off (n+3) (by omega)
    rw [max_eq_right h,hit]
    exact dvd_mul_right _ _
  have up : a (n+2) ≤ a (n+3) := by
    by_contra! h
    exact down.not_gt (rebound (n+1) h)
  obtain ⟨s,ps,sc,sv,_⟩ := shared (n+1)
  change s ∣ max (a (n+3)) (a (n+2)) at sc
  change s ∣ a (n+4) at sv
  rw [hit] at sv
  have sq : s=q := by
    rcases ps.dvd_mul.mp sv with d|d
    · rw [((Nat.dvd_prime pp).mp d).resolve_left ps.ne_one,max_comm] at sc
      exact (off (n+2) (by omega) sc).elim
    · exact ((Nat.dvd_prime pq).mp d).resolve_left ps.ne_one
  rw [sq,max_eq_left up] at sc
  refine ⟨n+3,by omega,?_⟩
  obtain ⟨r,hr⟩ := sc
  rw [hit,hr,mul_comm q] at down
  rw [hr,mul_comm q]
  exact Nat.mul_le_mul_right _ ((Nat.mul_lt_mul_right pq.pos).mp down)

/-- Count two disjoint intervals of forced omissions in the first n terms,
one consisting of primes and the other of products of two primes. -/
theorem obstruction {p N : ℕ} (hp : p.Prime)
    (off : ∀ j ≥ N, ¬ p ∣ max (a j) (a (j+1))) (d : ℕ) (hd : 0 < d) :
    ∃ n₀, ∀ n ≥ n₀,
    n.primeCounting + (n/p).primeCounting ≤
      (Ioc 0 n \ (Ioc 0 n).image a).card +
      ((d+1)*n / (d*2)).primeCounting + ((d+1)*n / (d*(p+1))).primeCounting := by
  obtain ⟨n₁,max_estimate⟩ := records d hd
  let u := (range (N+4)).sup a
  refine ⟨n₁+4*d+u*(d*(p+1)),fun n hn => ?_⟩
  let X := (d+1)*n/(d*2)
  let Y := (d+1)*n/(d*(p+1))
  let P := Nat.primesLE n \ Nat.primesLE X
  let Q := Nat.primesLE (n/p) \ Nat.primesLE Y
  let f : ℕ → ℕ := fun q => p*q
  have hx : 2 ≤ X := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact (show 2*(d*2) ≤ n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hy : u ≤ Y := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact (show u*(d*(p+1)) ≤ n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have dp (q) (h : q ∈ P) : q ≤ n ∧ q.Prime ∧ X < q := by
    simp only [P,mem_sdiff,Nat.mem_primesLE] at h
    exact ⟨h.1.1,h.1.2,lt_of_not_ge (fun l => h.2 ⟨l,h.1.2⟩)⟩
  have dq (q) (h : q ∈ Q) : p*q ≤ n ∧ q.Prime ∧ Y < q := by
    simp only [Q,mem_sdiff,Nat.mem_primesLE] at h
    exact ⟨by rw [mul_comm];exact (Nat.le_div_iff_mul_le hp.pos).mp h.1.1,
      h.1.2,lt_of_not_ge (fun l => h.2 ⟨l,h.1.2⟩)⟩
  have disj : Disjoint P (Q.image f) := by
    apply disjoint_left.mpr
    intro v h1 h2
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h2
    obtain ⟨_,pr,_⟩ := dp _ h1
    have eq := ((Nat.dvd_prime pr).mp (dvd_mul_right p q)).resolve_left hp.ne_one
    have lt := (Nat.mul_lt_mul_left hp.pos).mpr (dq q hq).2.1.one_lt
    rw [mul_one] at lt
    exact lt.ne eq
  have b := max_estimate n (by omega)
  have sub : P ∪ Q.image f ⊆ (Ioc 0 n \ (Ioc 0 n).image a) := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨le,pr,low⟩ := dp _ h
      refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨pr.pos,le⟩,?_⟩
      intro used
      obtain ⟨i,hi,hit⟩ := mem_image.mp used
      obtain ⟨j,hj,jb⟩ := prior_prime pr (by omega) (mem_Ioc.mp hi).1 hit
      apply low.not_ge
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [mul_comm v,mul_assoc]
      exact (Nat.mul_le_mul_left d jb).trans (b j (hj.le.trans (mem_Ioc.mp hi).2))
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      obtain ⟨le,pr,low⟩ := dq _ hq
      refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos pr.pos,le⟩,?_⟩
      intro used
      obtain ⟨i,hi,hit⟩ := mem_image.mp used
      change a i=p*q at hit
      have far : N+4 ≤ i := by
        by_contra! small
        have up : a i ≤ u := le_sup (f:=a) (mem_range.mpr small)
        exact low.not_ge ((Nat.le_mul_of_pos_left q hp.pos).trans (hit.ge.trans (up.trans hy)))
      obtain ⟨j,hj,jb⟩ := prior_pair off hp pr far hit
      apply low.not_ge
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [mul_comm q,mul_assoc]
      exact (Nat.mul_le_mul_left d jb).trans (b j (hj.le.trans (mem_Ioc.mp hi).2))
  have inj : Function.Injective f := fun _ _ => Nat.eq_of_mul_eq_mul_left hp.pos
  have total := card_le_card sub
  rw [card_union_of_disjoint disj,card_image_of_injective _ inj] at total
  have a1 := card_le_card_sdiff_add_card (s:=Nat.primesLE n) (t:=Nat.primesLE X)
  have a2 := card_le_card_sdiff_add_card (s:=Nat.primesLE (n/p)) (t:=Nat.primesLE Y)
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at a1 a2
  change n.primeCounting + (n/p).primeCounting ≤ _ + X.primeCounting + Y.primeCounting
  unfold P Q at total
  omega

end Recur

open Finset Filter Topology OMA.S_oeis_a352976

/-- At arbitrarily late prefixes, the number of missing labels in [1,n]
is at most half the prime count, up to an arbitrarily small relative error. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
    ((Ioc 0 n \ (Ioc 0 n).image a).card : ℝ) / n.primeCounting < 1/2 + ε

/-- The standard fixed-scale ratio consequence of the prime number theorem. -/
def H2 : Prop := ∀ u v : ℕ, 0 < u → 0 < v →
  Tendsto (fun n : ℕ => ((u*n/v).primeCounting : ℝ) / n.primeCounting)
    atTop (𝓝 ((u:ℝ) / v))

lemma room {p d : ℕ} (hp : 0 < p) (dval : d = 4*(p+1)^2) :
    (1:ℝ)/2 < 1 + 1/(p:ℝ) - ((d:ℝ)+1)/(d*2) - ((d:ℝ)+1)/(d*(p+1)) := by
  subst d
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  push_cast
  field_simp
  nlinarith [sq_nonneg (p:ℝ)]

/-- The loss from any inactive p is bounded away from zero on the scale
of the prime count. In particular the obstruction cannot be confined to
a sparse subsequence of prefix lengths. -/
theorem excess (ratios : H2) {p N : ℕ} (hp : p.Prime)
    (off : ∀ j ≥ N, ¬p ∣ max (a j) (a (j+1))) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀, ∀ n ≥ n₀, 1/2 + ε <
      ((Ioc 0 n \ (Ioc 0 n).image a).card : ℝ) / n.primeCounting := by
  let d := 4*(p+1)^2
  have hd : 0 < d := by dsimp [d]; positivity
  let c := (1:ℝ) + 1/(p:ℝ) - ((d:ℝ)+1)/(d*2) - ((d:ℝ)+1)/(d*(p+1))
  have big : 1/2 < c := room hp.pos rfl
  let ε := (c-1/2)/2
  have he : 1/2+ε < c := by dsimp [ε];linarith
  refine ⟨ε,by dsimp [ε];linarith,?_⟩
  have cc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have u := cc.add (ratios 1 p (by decide) hp.pos)
  have t := (u.sub (ratios (d+1) (d*2) (by omega) (by positivity))).sub
    (ratios (d+1) (d*(p+1)) (by omega) (by positivity))
  simp only [Nat.cast_one,one_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at t
  obtain ⟨M,hM⟩ := Recur.obstruction hp off d hd
  apply eventually_atTop.1
  filter_upwards [t.eventually (lt_mem_nhds he), eventually_ge_atTop M,
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with n h hn hpi
  have pos : (0:ℝ) < n.primeCounting := by exact_mod_cast hpi
  have count : (n.primeCounting:ℝ) + (n/p).primeCounting ≤
      ((Ioc 0 n \ (Ioc 0 n).image a).card:ℝ) + ((d+1)*n/(d*2)).primeCounting +
      ((d+1)*n/(d*(p+1))).primeCounting := by exact_mod_cast hM n hn
  refine lt_of_lt_of_le h ?_
  rw [←div_self pos.ne',←add_div,←sub_div,←sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [count]) pos.le

theorem main : H1 → H2 → OMA.R_oeis_a352976_R1.H2 := by
  intro holes ratios _ p hp _ N
  by_contra! off
  obtain ⟨ε,he,n,h⟩ := excess ratios hp off
  obtain ⟨m,hm,hm'⟩ := holes ε he n
  exact (h m hm).not_ge hm'.le

end OMA.R_oeis_a352976_R1_H2_R1
