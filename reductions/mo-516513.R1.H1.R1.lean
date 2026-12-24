import OMAReductions.R_mo_516513_R1
import Mathlib.Data.Nat.ModEq

/-!
# A square-gap reduction for the repeated-prime branch

For an odd primitive abundant input with least prime at least 2^20,
a counterexample must have consecutive support primes p,q with p^2 < q.
This reduction isolates the bounded least-prime and large-gap branches.
It allows arbitrary positive exponents and unbounded rank.

The argument differs from the fixed 105 seed of @dotneet (#114342),
the perfect/deficiency split of @sunidhiashtekar (#224169), and the
low-rank and smooth 3-free route (#290190). Here a dyadic mass bound
locates a dense prime band. Disjoint pairs first build an arithmetic
progression and two greedy batches enlarge it. A residue reserve and
a single scaled copy give a central interval; unused products absorb
all remaining proper weights. Finally two coprime divisor rectangles
transfer this interval through the large and small prime cofactors.
-/

namespace OMA.R_mo_516513_R1_H1_R1

open OMA.S_mo_516513 Finset

/-- Uniform digit division, with a possibly shorter last column. -/
theorem digit {d R W z : ℕ} (hd : 0 < d) (hr : d ≤ R+1)
    (hz : z ≤ R + d*W) : ∃ a ≤ R, ∃ b ≤ W, z = a + d*b := by
  by_cases h : z ≤ d*W
  · refine ⟨z%d, ?_, z/d, ?_, (Nat.mod_add_div z d).symm⟩
    · have := Nat.mod_lt z hd
      omega
    · exact (Nat.div_le_div_right h).trans (by simp [hd.ne'])
  · exact ⟨z - d*W, by omega, W, le_rfl, by omega⟩

/-- Join the scaled copies of the same proper-divisor interval. -/
theorem columns {T A W L : ℕ} (hc : T.Coprime A)
    (seed : ∀ z ≤ W, ∃ s ⊆ T.properDivisors, ∑ u ∈ s, u = L+z)
    (S : Finset ℕ) (hS : S ⊆ A.divisors)
    (pred : ∀ d ∈ S, 1 < d → ∃ e ∈ S, e < d ∧ d ≤ W*e) :
    ∀ z ≤ W*(∑ d ∈ S,d), ∃ s : Finset ℕ,
      (∀ x ∈ s, ∃ d ∈ S, ∃ u ∈ T.properDivisors, x = d*u) ∧
      ∑ x ∈ s,x = L*(∑ d ∈ S,d)+z := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro z hz
    simp at hz
    exact ⟨∅, by simp, by simp [hz]⟩
  | insert d S hlt ih =>
    have hnd : d ∉ S := fun h => (lt_irrefl d) (hlt d h)
    have hd := hS (mem_insert_self d S)
    have hp := Nat.pos_of_mem_divisors hd
    have hsub : S ⊆ A.divisors := fun _ h => hS (mem_insert_of_mem h)
    have pick : ∀ a ∈ insert d S, 1 < a → ∃ e ∈ S, e < a ∧ a ≤ W*e := by
      intro a ha ha1
      obtain ⟨e, he, hea, heW⟩ := pred a ha ha1
      refine ⟨e, ?_, hea, heW⟩
      rcases mem_insert.mp he with rfl | he
      · rcases mem_insert.mp ha with rfl | ha
        · omega
        · have := hlt a ha
          omega
      · exact he
    have hsize : d ≤ W*(∑ e ∈ S,e)+1 := by
      by_cases h : 1 < d
      · obtain ⟨e, he, _, hle⟩ := pick d (mem_insert_self d S) h
        have he' := single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) he
        exact hle.trans ((Nat.mul_le_mul_left W he').trans (Nat.le_succ _))
      · omega
    intro z hz
    rw [sum_insert hnd, mul_add, Nat.add_comm, Nat.mul_comm W d] at hz
    obtain ⟨a,ha,b,hb,hz'⟩ := digit hp hsize hz
    obtain ⟨s,hs,es⟩ := ih hsub (fun i hi => pick i (mem_insert_of_mem hi)) a ha
    obtain ⟨t,ht,et⟩ := seed b hb
    have hj : Disjoint s (t.image (fun u => d*u)) := by
      refine disjoint_left.mpr ?_
      intro x hx hx'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx'
      obtain ⟨e,he,u,hu,eq⟩ := hs _ hx
      have cop := (hc.symm.coprime_dvd_left (Nat.mem_divisors.mp hd).1).coprime_dvd_right
        (Nat.mem_properDivisors.mp hu).1
      have dd : d ∣ e*u := eq ▸ dvd_mul_right d v
      exact (hlt e he).not_ge (Nat.le_of_dvd (Nat.pos_of_mem_divisors (hsub he))
        (cop.dvd_of_dvd_mul_right dd))
    refine ⟨s ∪ t.image (fun u => d*u), ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨e,he,u,hu,eq⟩ := hs x hx
        exact ⟨e,mem_insert_of_mem he,u,hu,eq⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        exact ⟨d,mem_insert_self _ _,u,ht hu,rfl⟩
    · rw [sum_union hj, sum_image, ← Finset.mul_sum, es, et, sum_insert hnd, hz']
      · ring
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h

/-- Unused top faces supply single optional weights. -/
theorem top_faces {T A R L : ℕ} (hp : 0 < T)
    (band : ∀ z ≤ R, ∃ s ⊆ (T*A).properDivisors, (∀ x ∈ s, ¬ T ∣ x) ∧
      ∑ x ∈ s, x = L+z)
    (S : Finset ℕ) (sub : S ⊆ A.properDivisors)
    (limit : ∀ e ∈ S, T*e ≤ R) :
    ∀ z ≤ R + T*(∑ e ∈ S,e), ∃ s ⊆ (T*A).properDivisors,
      (∀ x ∈ s, T ∣ x → ∃ e ∈ S, x = T*e) ∧ ∑ x ∈ s,x = L+z := by
  induction S using Finset.induction_on with
  | empty =>
    intro z hz
    simp only [sum_empty, mul_zero, add_zero] at hz
    obtain ⟨s,hs,ns,es⟩ := band z hz
    exact ⟨s, hs, fun x hx h => (ns x hx h).elim, es⟩
  | @insert e S hne ih =>
    have ht := limit e (mem_insert_self _ _)
    have ih' := ih (fun _ h => sub (mem_insert_of_mem h))
      (fun x h => limit x (mem_insert_of_mem h))
    intro z hz
    by_cases low : z ≤ R + T*(∑ i ∈ S,i)
    · obtain ⟨s,hs,ns,es⟩ := ih' z low
      refine ⟨s,hs,?_,es⟩
      intro x hx h
      obtain ⟨i,hi,eq⟩ := ns x hx h
      exact ⟨i,mem_insert_of_mem hi,eq⟩
    · rw [sum_insert hne, mul_add] at hz
      obtain ⟨s,hs,ns,es⟩ := ih' (z-T*e) (by omega)
      have hn : T*e ∉ s := by
        intro h
        obtain ⟨i,hi,eq⟩ := ns _ h (dvd_mul_right T e)
        exact hne ((Nat.eq_of_mul_eq_mul_left hp eq).symm ▸ hi)
      refine ⟨insert (T*e) s,?_,?_,?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · have he := Nat.mem_properDivisors.mp (sub (mem_insert_self e S))
          exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left T he.1,
            Nat.mul_lt_mul_of_pos_left he.2 hp⟩
        · exact hs hx
      · intro x hx h
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨e,mem_insert_self _ _,rfl⟩
        · obtain ⟨i,hi,eq⟩ := ns x hx h
          exact ⟨i,mem_insert_of_mem hi,eq⟩
      · rw [sum_insert hn,es]
        omega

theorem ds_mul {T A : ℕ} (hc : T.Coprime A) :
    (∑ d ∈ (T*A).divisors, d) = (∑ d ∈ T.divisors,d)*(∑ d ∈ A.divisors,d) := by
  rw [← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]

/-- Lift an exact interval, with no restriction on prime-power exponents. -/
theorem rectangle {T A W L : ℕ} (hp : 0 < T) (ha : 0 < A) (hc : T.Coprime A)
    (eq : (∑ d ∈ T.divisors, d) = T + 2*L + W)
    (seed : ∀ z ≤ W, ∃ s ⊆ T.properDivisors, ∑ u ∈ s, u = L+z)
    (pred : ∀ d ∈ A.divisors, 1 < d → ∃ e ∈ A.divisors, e < d ∧ d ≤ W*e)
    (bound : ∀ e ∈ A.properDivisors, T*e ≤ W*A) :
    ∃ V ≥ W, (∑ d ∈ (T*A).divisors, d) = T*A + 2*(L*(∑ d ∈ A.divisors,d)) + V ∧
      ∀ z ≤ V, ∃ s ⊆ (T*A).properDivisors, ∑ u ∈ s,u = L*(∑ d ∈ A.divisors,d)+z := by
  have hsum : A ≤ ∑ d ∈ A.divisors,d := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have band : ∀ z ≤ W*(∑ d ∈ A.divisors,d), ∃ s ⊆ (T*A).properDivisors,
       (∀ x ∈ s, ¬ T ∣ x) ∧ ∑ x ∈ s,x = L*(∑ d ∈ A.divisors,d)+z := by
    intro z hz
    obtain ⟨s,hs,es⟩ := columns hc seed A.divisors Subset.rfl pred z hz
    refine ⟨s,?_,?_,es⟩
    · intro x hx
      obtain ⟨d,hd,u,hu,rfl⟩ := hs x hx
      have hd' := (Nat.mem_divisors.mp hd).1
      have hu' := Nat.mem_properDivisors.mp hu
      rw [Nat.mul_comm d u]
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hu'.1 hd',
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu'.2 (Nat.pos_of_mem_divisors hd))
          (Nat.mul_le_mul_left T (Nat.le_of_dvd ha hd'))⟩
    · intro x hx h
      obtain ⟨d,hd,u,hu,rfl⟩ := hs x hx
      exact (Nat.mem_properDivisors.mp hu).2.not_ge
        (Nat.le_of_dvd (Nat.pos_of_mem_properDivisors hu)
          ((hc.coprime_dvd_right (Nat.mem_divisors.mp hd).1).dvd_of_dvd_mul_left h))
  refine ⟨W*(∑ d ∈ A.divisors,d) + T*(∑ d ∈ A.properDivisors,d), ?_, ?_, ?_⟩
  · exact (Nat.le_mul_of_pos_right W (ha.trans_le hsum)).trans (Nat.le_add_right _ _)
  · rw [ds_mul hc, eq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    ring
  · intro z hz
    obtain ⟨s,hs,_,es⟩ := top_faces hp band A.properDivisors Subset.rfl
      (fun e he => (bound e he).trans (Nat.mul_le_mul_left W hsum)) z hz
    exact ⟨s,hs,es⟩

/-- Separate *full* prime powers above a cut from those below. -/
theorem split_at {n : ℕ} (hn : 0 < n) (Y : ℕ) :
    ∃ B F : ℕ, n = B*F ∧ 0 < B ∧ 0 < F ∧ B.Coprime F ∧
      B.primeFactors = n.primeFactors.filter (Y ≤ ·) ∧
      F.primeFactors = n.primeFactors.filter (· < Y) := by
  classical
  let S := n.divisors.filter (fun b => ∀ p ∈ b.primeFactors, Y ≤ p)
  have ne : S.Nonempty := by
    exact ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,by simp⟩⟩
  let B := S.max' ne
  have hB := mem_filter.mp (show B ∈ S from max'_mem _ _)
  have hbn := (Nat.mem_divisors.mp hB.1).1
  have hb := Nat.pos_of_mem_divisors hB.1
  obtain ⟨F,heq⟩ := hbn
  have hf : 0 < F := Nat.pos_of_ne_zero (by rintro rfl; simp at heq; omega)
  have bottom : ∀ p ∈ F.primeFactors, p < Y := by
    intro p hp
    by_contra! big
    have pp := Nat.mem_primeFactors.mp hp
    have hh : B*p ∈ S := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩,?_⟩
      · rw [heq]; exact Nat.mul_dvd_mul_left B pp.2.1
      · intro q hq
        have qq := Nat.mem_primeFactors.mp hq
        rcases qq.1.dvd_mul.mp qq.2.1 with h | h
        · exact hB.2 q (Nat.mem_primeFactors.mpr ⟨qq.1,h,hb.ne'⟩)
        · rwa [(Nat.prime_dvd_prime_iff_eq qq.1 pp.1).mp h]
    exact (lt_mul_of_one_lt_right hb pp.1.one_lt).not_ge (le_max' _ _ hh)
  have hu : n.primeFactors = B.primeFactors ∪ F.primeFactors := by
    rw [heq,Nat.primeFactors_mul hb.ne' hf.ne']
  refine ⟨B,F,heq,hb,hf,?_,?_,?_⟩
  · refine Nat.coprime_of_dvd (fun p pp pd pf => ?_)
    exact (bottom p (Nat.mem_primeFactors.mpr ⟨pp,pf,hf.ne'⟩)).not_ge
      (hB.2 p (Nat.mem_primeFactors.mpr ⟨pp,pd,hb.ne'⟩))
  · ext p
    rw [hu,mem_filter,mem_union]
    constructor
    · exact fun h => ⟨Or.inl h,hB.2 p h⟩
    · rintro ⟨h | h,hl⟩
      · exact h
      · exact ((bottom p h).not_ge hl).elim
  · ext p
    rw [hu,mem_filter,mem_union]
    constructor
    · exact fun h => ⟨Or.inr h,bottom p h⟩
    · rintro ⟨h | h,hl⟩
      · exact (hl.not_ge (hB.2 p h)).elim
      · exact h

theorem small_predecessor {A W d : ℕ} (hall : ∀ p ∈ A.primeFactors, p ≤ W)
    (hd : d ∈ A.divisors) (hd1 : 1 < d) :
    ∃ e ∈ A.divisors, e < d ∧ d ≤ W*e := by
  have hp := Nat.minFac_prime hd1.ne'
  have hv := Nat.minFac_dvd d
  have ha := Nat.mem_divisors.mp hd
  have le := hall _ (Nat.mem_primeFactors.mpr ⟨hp,hv.trans ha.1,ha.2⟩)
  refine ⟨d / d.minFac, Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hv).trans ha.1,ha.2⟩,
    Nat.div_lt_self (by omega) hp.one_lt, ?_⟩
  exact (Nat.mul_div_cancel' hv).symm.le.trans (Nat.mul_le_mul_right _ le)

/-- A missing predecessor would give a gap strictly larger than a square
between consecutive support primes. -/
theorem high_predecessor {n Y A W : ℕ} (hY : 0 < Y)
    (hbase : ∃ p ∈ n.primeFactors, p < 2*Y)
    (support : A.primeFactors = n.primeFactors.filter (2*Y ≤ ·))
    (bound : 4*Y^2 ≤ W)
    (chain : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
      (∀ r ∈ n.primeFactors, r ≤ p ∨ q ≤ r) → q ≤ p^2)
    (d : ℕ) (hd : d ∈ A.divisors) (hd1 : 1 < d) :
    ∃ e ∈ A.divisors, e < d ∧ d ≤ W*e := by
  classical
  have ha := Nat.mem_divisors.mp hd
  let S := A.divisors.filter (fun u => u < d ∧
    (∃ p ∈ n.primeFactors, d ≤ u*p) ∧ ∀ r ∈ u.primeFactors, d ≤ u*r)
  have ne : S.Nonempty := by
    have hp := Nat.minFac_prime hd1.ne'
    have hv := Nat.minFac_dvd d
    have hv' := Nat.div_dvd_of_dvd hv
    have hm : d.minFac ∈ A.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp,hv.trans ha.1,ha.2⟩
    rw [support] at hm
    have he := Nat.div_mul_cancel hv
    refine ⟨d/d.minFac,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv'.trans ha.1,ha.2⟩,
      Nat.div_lt_self (by omega) hp.one_lt, ⟨_,(mem_filter.mp hm).1,he.symm.le⟩,?_⟩⟩
    intro r hr
    have h := Nat.mem_primeFactors.mp hr
    exact he.symm.le.trans (Nat.mul_le_mul_left _ (Nat.minFac_le_of_dvd h.1.two_le
      (h.2.1.trans hv')))
  let u := S.max' ne
  have hu := mem_filter.mp (show u ∈ S from max'_mem _ _)
  have hup := Nat.pos_of_mem_divisors hu.1
  refine ⟨u,hu.1,hu.2.1,?_⟩
  by_contra! fail
  rw [Nat.mul_comm W u] at fail
  let below := n.primeFactors.filter (fun p => u*p < d)
  let above := n.primeFactors.filter (fun p => d ≤ u*p)
  have hb : below.Nonempty := by
    obtain ⟨p,hp,hpy⟩ := hbase
    have hw : p ≤ W := by nlinarith
    exact ⟨p,mem_filter.mpr ⟨hp,(Nat.mul_le_mul_left u hw).trans_lt fail⟩⟩
  have ht : above.Nonempty := by
    obtain ⟨p,hp,le⟩ := hu.2.2.1
    exact ⟨p,mem_filter.mpr ⟨hp,le⟩⟩
  let r := below.max' hb
  let q := above.min' ht
  have hr := mem_filter.mp (show r ∈ below from max'_mem _ _)
  have hq := mem_filter.mp (show q ∈ above from min'_mem _ _)
  have hstep : q ≤ r^2 := by
    apply chain r hr.1 q hq.1
    intro p hp
    rcases lt_or_ge (u*p) d with h|h
    · exact Or.inl (le_max' below p (mem_filter.mpr ⟨hp,h⟩))
    · exact Or.inr (min'_le above p (mem_filter.mpr ⟨hp,h⟩))
  have huq : d ≤ u*r*r := by
    rw [Nat.mul_assoc,← sq]
    exact hq.2.trans (Nat.mul_le_mul_left u hstep)
  have hwq : W < q := lt_of_mul_lt_mul_left (fail.trans_le hq.2) (Nat.zero_le _)
  have hrr : 2*Y ≤ r := by nlinarith
  have hra : r ∈ A.primeFactors := by rw [support]; exact mem_filter.mpr ⟨hr.1,hrr⟩
  have pr := Nat.mem_primeFactors.mp hra
  have nd : ¬r ∣ u := fun h => hr.2.not_ge
    (hu.2.2.2 r (Nat.mem_primeFactors.mpr ⟨pr.1,h,hup.ne'⟩))
  have cop := (pr.1.coprime_iff_not_dvd.mpr nd).symm
  have huw : u*r ∈ S := by
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨cop.mul_dvd_of_dvd_of_dvd
      (Nat.mem_divisors.mp hu.1).1 pr.2.1,ha.2⟩,hr.2,⟨r,hr.1,huq⟩,?_⟩
    intro p hp
    have pm := Nat.mem_primeFactors.mp hp
    rcases pm.1.dvd_mul.mp pm.2.1 with h|h
    · exact (hu.2.2.2 p (Nat.mem_primeFactors.mpr ⟨pm.1,h,hup.ne'⟩)).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pr.1.pos))
    · rwa [(Nat.prime_dvd_prime_iff_eq pm.1 pr.1).mp h]
  exact (lt_mul_of_one_lt_right hup pr.1.one_lt).not_ge (le_max' _ _ huw)

/-- The individual top faces fit once the least cofactor prime is large
enough compared to the inverse relative width. -/
theorem top_limit {A T W Y : ℕ} (hA : 0 < A) (hle : T ≤ Y*W)
    (hall : ∀ p ∈ A.primeFactors, Y ≤ p) (e : ℕ) (he : e ∈ A.properDivisors) :
    T*e ≤ W*A := by
  obtain ⟨k,hk,eq⟩ := (Nat.mem_properDivisors_iff_exists hA.ne').mp he
  have hk' := Nat.minFac_prime hk.ne'
  have hdiv : k.minFac ∣ A := by rw [eq]; exact (Nat.minFac_dvd k).trans (dvd_mul_left ..)
  have hY := (hall _ (Nat.mem_primeFactors.mpr ⟨hk',hdiv,hA.ne'⟩)).trans (Nat.minFac_le (by omega))
  calc T*e ≤ Y*W*e := Nat.mul_le_mul_right e hle
       _ ≤ k*W*e := Nat.mul_le_mul_right e (Nat.mul_le_mul_right W hY)
       _ = W*A := by rw [eq]; ring

theorem geomEuler {n : ℕ} (hn : n ≠ 0) :
    (∑ d∈n.divisors,d)*(∏ p∈n.primeFactors,(p-1)) ≤ (∏ p∈n.primeFactors,p)*n := by
  rw [Nat.sum_divisors hn]
  have ht : ∀ p ∈ n.primeFactors,
      (∑ i∈range (n.factorization p+1),p^i)*(p-1) ≤ p*p^(n.factorization p) := by
    intro p hp
    have hl := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have hh := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel hl,pow_succ'] at hh
    omega
  have hz := prod_le_prod (f:=fun p => (∑ i∈range (n.factorization p+1), p^i)*(p-1))
    (fun _ _ => Nat.zero_le _) ht
  rw [prod_mul_distrib,prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn] at hz
  exact hz

/-- Elementary union bound for the reciprocal Euler product. -/
theorem prod_lower (S : Finset ℕ) (pos : ∀ p ∈ S, 1 ≤ p) :
    (1 - ∑ p ∈ S, (1:ℚ)/p) * ↑(∏ p ∈ S,p) ≤ (↑(∏ p ∈ S,(p-1)) : ℚ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hp := pos p (mem_insert_self _ _)
    have hpQ : 0 < (p:ℚ) := by exact_mod_cast (show 0 < p by omega)
    have ih' := ih fun i hi => pos i (mem_insert_of_mem hi)
    rw [sum_insert hn,prod_insert hn,prod_insert hn,Nat.cast_mul,Nat.cast_mul,
        Nat.cast_sub hp,Nat.cast_one]
    have hp' : 0 ≤ (p:ℚ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hp)
    apply le_trans _ (mul_le_mul_of_nonneg_left ih' hp')
    have ez : (1:ℚ)/p * (p * ↑(∏ p ∈ S,p)) = ↑(∏ p ∈ S,p) := by
      rw [← mul_assoc,div_mul_cancel₀ _ hpQ.ne',one_mul]
    have nn : 0 ≤ (∑ p ∈ S,(1:ℚ)/p) * ↑(∏ p ∈ S,p) := by positivity
    linarith only [ez,nn]

theorem sparse_sigma {n : ℕ} (hn : n ≠ 0)
    (mass : (∑ p ∈ n.primeFactors,(1:ℚ)/p) ≤ 2/5) :
    3*(∑ d ∈ n.divisors,d) ≤ 5*n := by
  have hb := prod_lower n.primeFactors fun _ h => (Nat.prime_of_mem_primeFactors h).one_lt.le
  have hp : 0 < ∏ p ∈ n.primeFactors,p := prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have hp' : 0 < (↑(∏ p ∈ n.primeFactors,p) : ℚ) := by exact_mod_cast hp
  have hd : 3*(∏ p ∈ n.primeFactors,p) ≤ 5*(∏ p ∈ n.primeFactors,(p-1)) := by
    have ha := mul_le_mul_of_nonneg_right
      (show (3:ℚ)/5 ≤ 1 - ∑ p ∈ n.primeFactors,(1:ℚ)/p by linarith only [mass]) hp'.le
    have hx : (3:ℚ)*↑(∏ p ∈ n.primeFactors,p) ≤ 5*↑(∏ p ∈ n.primeFactors,(p-1)) := by
      linarith only [ha,hb]
    exact_mod_cast hx
  apply le_of_mul_le_mul_right _ hp
  linarith only [Nat.mul_le_mul_left (∑ d ∈ n.divisors,d) hd,geomEuler hn]

/-- The shell count bound is geometric, without real roots or logarithms. -/
theorem shell_bound {i t : ℕ}
    (sparse : t^3 < 512 * (2^20 * 2^i)^2) :
    (t:ℚ)/(2^20*2^i) ≤ (2/25)*(4/5)^i := by
  have hw : (512:ℚ) ≤ ((2/25)*(4/5)^i)^3 * (2^20*2^i) := by
    have er : ((2/25:ℚ)*(4/5)^i)^3 * (2^20*2^i)
        = ((2/25)^3*2^20)*(((4/5)^3*2)^i) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm i 3, pow_mul, mul_pow ((4/5:ℚ)^3)]
      ring
    rw [er]
    have h₁ := one_le_pow₀ (show (1:ℚ) ≤ (4/5)^3*2 by norm_num) (n:=i)
    linarith only [h₁]
  apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^20*2^i)).mpr
  have sp : (t:ℚ)^3 < 512 * (2^20*2^i)^2 := by exact_mod_cast sparse
  by_contra! he
  have h := pow_le_pow_left₀ (by positivity) he.le 3
  have hd := mul_le_mul_of_nonneg_right hw (sq_nonneg ((2:ℚ)^20*2^i))
  linarith only [h,hd,sp]

theorem shell_mass (S : Finset ℕ) (hS : ∀ p ∈ S, 2^20 ≤ p) (i : ℕ)
    (sparse : ∀ j < i, (S.filter (fun p => 2^20*2^j ≤ p ∧ p < 2*(2^20*2^j))).card^3 <
       512*(2^20*2^j)^2) :
    (∑ p ∈ S.filter (· < 2^20*2^i), (1:ℚ)/p) ≤ (2/5)*(1-(4/5)^i) := by
  induction i with
  | zero =>
    have e : S.filter (· < 2^20*2^0) = ∅ := by
      ext p
      simp only [pow_zero,mul_one,mem_filter,notMem_empty,iff_false]
      exact fun h => h.2.not_ge (hS p h.1)
    rw [e]
    simp
  | succ i ih =>
    let Y : ℕ := 2^20*2^i
    let B := S.filter (fun p => Y ≤ p ∧ p < 2*Y)
    have split : S.filter (· < 2^20*2^(i+1)) = S.filter (· < Y) ∪ B := by
      ext p
      change p ∈ S.filter (· < 2^20*2^(i+1)) ↔ _
      rw [show 2^20*2^(i+1) = 2*Y by dsimp [Y];rw [pow_succ];ring]
      simp only [B,mem_filter,mem_union]
      constructor
      · rintro ⟨hp,h⟩
        rcases lt_or_ge p Y with hy|hy
        · exact Or.inl ⟨hp,hy⟩
        · exact Or.inr ⟨hp,hy,h⟩
      · rintro (⟨hp,h⟩|⟨hp,_,h⟩)
        · exact ⟨hp,by omega⟩
        · exact ⟨hp,h⟩
    have dis : Disjoint (S.filter (· < Y)) B := by
      exact disjoint_left.mpr fun _ a b => (mem_filter.mp a).2.not_ge (mem_filter.mp b).2.1
    have hi := ih fun j hj => sparse j (by omega)
    have hs := shell_bound (i:=i) (t:=B.card) (sparse i (by omega))
    have yp : 0 < Y := by dsimp [Y]; positivity
    have hm : (∑ p ∈ B,(1:ℚ)/p) ≤ (B.card:ℚ)/Y := by
      have hz := sum_le_card_nsmul B (fun p:ℕ => (1:ℚ)/p) ((1:ℚ)/Y) (by
        intro p hp
        exact one_div_le_one_div_of_le (by exact_mod_cast yp : (0:ℚ) < Y)
          (by exact_mod_cast (mem_filter.mp hp).2.1))
      simpa only [nsmul_eq_mul,mul_one_div] using hz
    dsimp only [Y] at hm
    push_cast at hm
    rw [split, sum_union dis,pow_succ (4/5:ℚ)]
    dsimp only [Y]
    linarith only [hi,hs,hm]

theorem first_block {n : ℕ} (hn : 0 < n) (hb : IsAbundant n) (hm : 2^20 ≤ n.minFac) :
    ∃ Y : ℕ, 2^20 ≤ Y ∧
      512*Y^2 ≤ (n.primeFactors.filter (fun p => Y ≤ p ∧ p < 2*Y)).card^3 ∧
      (∑ p ∈ n.primeFactors.filter (· < Y), (1:ℚ)/p) ≤ 2/5 := by
  classical
  have big : ∀ p ∈ n.primeFactors, 2^20 ≤ p := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact hm.trans (Nat.minFac_le_of_dvd h.1.two_le h.2.1)
  let thick := fun i : ℕ => 512*(2^20*2^i)^2 ≤ (n.primeFactors.filter
    (fun p => 2^20*2^i ≤ p ∧ p < 2*(2^20*2^i))).card^3
  have low : ∀ i, (∀ j < i, ¬thick j) →
      (∑ p ∈ n.primeFactors.filter (· < 2^20*2^i), (1:ℚ)/p) ≤ 2/5 := by
    intro i hi
    have h := shell_mass _ big i fun j hj => lt_of_not_ge (hi j hj)
    exact h.trans (by linarith only [show (0:ℚ) ≤ (4/5)^i by positivity])
  have ex : ∃ i, thick i := by
    by_contra! failure
    have h := low n fun j _ => failure j
    have he : n.primeFactors.filter (· < 2^20*2^n) = n.primeFactors := by
      refine filter_true_of_mem fun p hp => ?_
      exact (Nat.le_of_dvd hn (Nat.mem_primeFactors.mp hp).2.1).trans_lt
        ((Nat.lt_two_pow_self (n:=n)).trans_le (Nat.le_mul_of_pos_left _ (by decide)))
    rw [he] at h
    have hs := sparse_sigma hn.ne' h
    have hh := Nat.abundant_iff_sum_divisors.mp (show n.Abundant from hb)
    omega
  refine ⟨2^20*2^(Nat.find ex), Nat.le_mul_of_pos_right _ (by positivity),
    Nat.find_spec ex,low _ (fun _ h => Nat.find_min ex h)⟩

/-- A central progression of step d starts with the empty set. -/
theorem step_nil (d : ℕ) : (∃ l : ℕ, (∑ x ∈ (∅ : Finset ℕ),x) = 2*l + d*0 ∧
      ∀ i ≤ 0, ∃ s ⊆ (∅ : Finset ℕ), ∑ x ∈ s,x = l + d*i) := by
  refine ⟨0,by simp,?_⟩
  intro i hi
  exact ⟨∅,by simp,by simp [show i = 0 by omega]⟩

theorem step_add {d H k a b : ℕ} {C : Finset ℕ} (cur : (∃ l : ℕ, (∑ x ∈ C,x) = 2*l + d*H ∧
      ∀ i ≤ H, ∃ s ⊆ C, ∑ x ∈ s,x = l + d*i))
    (na : a ∉ C) (nb : b ∉ C) (ab : a < b) (eq : b = a+d*k) (hk : k ≤ H+1) :
    (∃ l : ℕ, (∑ x ∈ (insert a (insert b C)),x) = 2*l + d*(H+k) ∧
      ∀ i ≤ (H+k), ∃ s ⊆ (insert a (insert b C)), ∑ x ∈ s,x = l + d*i) := by
  obtain ⟨L,hL,fill⟩ := cur
  refine ⟨a+L,?_,?_⟩
  · rw [sum_insert (by simp [ab.ne,na]),sum_insert nb,hL,eq]
    ring
  intro i hi
  by_cases h : i ≤ H
  · obtain ⟨s,hs,es⟩ := fill i h
    refine ⟨insert a s,?_,?_⟩
    · exact insert_subset_insert a (hs.trans (subset_insert _ _))
    · rw [sum_insert (fun h => na (hs h)),es]
      ring
  · obtain ⟨s,hs,es⟩ := fill (i-k) (by omega)
    refine ⟨insert b s,?_,?_⟩
    · exact (insert_subset_insert b hs).trans (subset_insert _ _)
    · rw [sum_insert (fun h => nb (hs h)),es,eq]
      have hd : d*(i-k)+d*k = d*i := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
      omega

theorem max_fiber {α β : Type} [DecidableEq β]
    (S : Finset α) (U : Finset β) (f : α → β)
    (ne : U.Nonempty) (maps : ∀ a ∈ S, f a ∈ U) :
    ∃ y ∈ U, S.card ≤ U.card * (S.filter (fun a => f a = y)).card := by
  obtain ⟨y,hy,hy'⟩ := exists_max_image U (fun y => (S.filter (fun a => f a = y)).card) ne
  refine ⟨y,hy,?_⟩
  have h := sum_le_card_nsmul U (fun y => (S.filter (fun a => f a = y)).card)
    (S.filter (fun a => f a = y)).card hy'
  rw [card_eq_sum_card_fiberwise (f:=f) (s:=S) (t:=U) (fun a ha => maps a ha)]
  simpa only [smul_eq_mul] using h

theorem near_pair {S : Finset ℕ} {Y D : ℕ}
    (rangeS : ∀ p ∈ S, Y ≤ p ∧ p < 2*Y)
    (card : Y/(D+1)+1 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a+D := by
  let f := fun p => (p-Y)/(D+1)
  obtain ⟨y,_,hc⟩ := max_fiber S (range (Y/(D+1)+1)) f nonempty_range_add_one
    (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (show p-Y ≤ Y by have := rangeS p hp;omega))))
  let X := S.filter (fun p => f p = y)
  have big : 1 < X.card := by
    rw [card_range] at hc
    by_contra! h
    have := Nat.mul_le_mul_left (Y/(D+1)+1) h
    change S.card ≤ _ * X.card at hc
    omega
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp big
  have cl : ∀ p ∈ X, Y + y*(D+1) ≤ p ∧ p ≤ Y + y*(D+1) + D := by
    intro p hp
    have hw := (rangeS p (mem_filter.mp hp).1).1
    have hq := (mem_filter.mp hp).2
    have h1 := Nat.mod_add_div (p-Y) (D+1)
    have h2 := Nat.mod_lt (p-Y) (by omega : 0 < D+1)
    dsimp [f] at hq
    rw [hq,mul_comm (D+1) y] at h1
    omega
  have hx := cl a ha
  have hy := cl b hb
  rcases lt_or_gt_of_ne n with h|h
  · exact ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,h,by omega⟩
  · exact ⟨b,(mem_filter.mp hb).1,a,(mem_filter.mp ha).1,h,by omega⟩

/-- Many pairwise disjoint close pairs. -/
theorem initial_pairs {Y D : ℕ} (k : ℕ) (S : Finset ℕ)
    (rangeS : ∀ p ∈ S,Y ≤ p ∧ p < 2*Y)
    (card : Y/(D+1)+1+2*k ≤ S.card) :
    ∃ C : Finset (ℕ × ℕ), C.card = k ∧
      (∀ i ∈ C, i.1 ∈ S ∧ i.2 ∈ S ∧ i.1 < i.2 ∧ i.2 ≤ i.1 + D) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → i.1 ≠ j.1 ∧ i.1 ≠ j.2 ∧ i.2 ≠ j.1 ∧ i.2 ≠ j.2) := by
  induction k generalizing S with
  | zero => exact ⟨∅,rfl, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,b,hb,hab,hba⟩ := near_pair (D:=D) rangeS (by omega)
    let U := (S.erase a).erase b
    have hsub : U ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hS : 1 < S.card := one_lt_card.mpr ⟨a,ha,b,hb,hab.ne⟩
    have cu : U.card + 2 = S.card := by
      dsimp [U]
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.ne',hb⟩),card_erase_of_mem ha]
      omega
    obtain ⟨C,cc,hw,hj⟩ := ih U (fun p h => rangeS p (hsub h)) (by omega)
    have ea : a ∉ U := by simp [U]
    have eb : b ∉ U := by simp [U]
    have neq : (a,b) ∉ C := fun h => ea (hw (a,b) h).1
    refine ⟨insert (a,b) C,by rw [card_insert_of_notMem neq,cc],?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨ha,hb,hab,hba⟩
      · exact ⟨hsub (hw i hi).1,hsub (hw i hi).2.1,(hw i hi).2.2⟩
    · intro i hi j hj' n
      rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj' with rfl|hj'
      · exact (n rfl).elim
      · exact ⟨ne_of_mem_of_not_mem (hw _ hj').1 ea |>.symm,
          ne_of_mem_of_not_mem (hw _ hj').2.1 ea |>.symm,
          ne_of_mem_of_not_mem (hw _ hj').1 eb |>.symm,
          ne_of_mem_of_not_mem (hw _ hj').2.1 eb |>.symm⟩
      · exact ⟨ne_of_mem_of_not_mem (hw _ hi).1 ea,
          ne_of_mem_of_not_mem (hw _ hi).1 eb,
          ne_of_mem_of_not_mem (hw _ hi).2.1 ea,
          ne_of_mem_of_not_mem (hw _ hi).2.1 eb⟩
      · exact hj i hi j hj' n

/-- Equal-gap subfamily gives the first progression. -/
theorem equal_gap {d : ℕ} (hd : 0 < d) (C : Finset (ℕ × ℕ))
    (gap : ∀ i ∈ C, i.2 = i.1+d)
    (apart : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → i.1 ≠ j.1 ∧ i.1 ≠ j.2 ∧ i.2 ≠ j.1 ∧ i.2 ≠ j.2) :
    ∃ V : Finset ℕ, (∀ x ∈ V, ∃ i ∈ C, x = i.1 ∨ x = i.2) ∧
       V.card = 2*C.card ∧ (∃ l : ℕ, (∑ x ∈ V,x) = 2*l + d*C.card ∧
      ∀ i ≤ C.card, ∃ s ⊆ V, ∑ x ∈ s,x = l + d*i) := by
  induction C using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,step_nil d⟩
  | @insert i C hi ih =>
    obtain ⟨V,hV,cV,h⟩ := ih (fun j hj => gap j (mem_insert_of_mem hj))
       (fun j hj k hk => apart j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have gi := gap i (mem_insert_self _ _)
    have ab : i.1 < i.2 := by omega
    have dist : ∀ x ∈ V, i.1 ≠ x ∧ i.2 ≠ x := by
      intro x hx
      obtain ⟨j,hj,rfl|rfl⟩ := hV _ hx
      · have hj' := apart i (mem_insert_self _ _) j (mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj hi).symm
        exact ⟨hj'.1,hj'.2.2.1⟩
      · have hj' := apart i (mem_insert_self _ _) j (mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj hi).symm
        exact ⟨hj'.2.1,hj'.2.2.2⟩
    have na : i.1 ∉ V := fun hx => (dist _ hx).1 rfl
    have nb : i.2 ∉ V := fun hx => (dist _ hx).2 rfl
    refine ⟨insert i.1 (insert i.2 V),?_,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨i,mem_insert_self _ _,Or.inl rfl⟩
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨i,mem_insert_self _ _,Or.inr rfl⟩
      obtain ⟨j,hj,hx⟩ := hV _ hx
      exact ⟨j,mem_insert_of_mem hj,hx⟩
    · rw [card_insert_of_notMem (by simp [ab.ne,na]),card_insert_of_notMem nb,
        card_insert_of_notMem hi,cV]
      omega
    · rw [card_insert_of_notMem hi]
      exact step_add h na nb ab (by simpa using gi) (by omega)

theorem starting {Y D H : ℕ} (S : Finset ℕ)
    (rangeS : ∀ p ∈ S,Y ≤ p ∧ p < 2*Y)
    (card : Y/(D+1)+1+2*(H*D) ≤ S.card) (hD : 0 < D) :
    ∃ d, 0 < d ∧ d ≤ D ∧ ∃ V ⊆ S, V.card = 2*H ∧ (∃ l : ℕ, (∑ x ∈ V,x) = 2*l + d*H ∧
      ∀ i ≤ H, ∃ s ⊆ V, ∑ x ∈ s,x = l + d*i) := by
  obtain ⟨C,hc,hw,hj⟩ := initial_pairs (H*D) S rangeS card
  let f := fun i : ℕ × ℕ => i.2 - i.1 - 1
  have rangef : ∀ i ∈ C, f i ∈ range D := by
    intro i hi
    have h := hw i hi
    dsimp [f]
    exact mem_range.mpr (by omega)
  obtain ⟨u,hu,cl⟩ := max_fiber C (range D) f (nonempty_range_iff.mpr hD.ne') rangef
  rw [hc,card_range,mul_comm H] at cl
  obtain ⟨X,hX,cX⟩ := exists_subset_card_eq (le_of_mul_le_mul_left cl hD)
  have sub := hX.trans (filter_subset _ _)
  have ga : ∀ i ∈ X, i.2 = i.1+(u+1) := by
    intro i hi
    have h := hw i (sub hi)
    have he := (mem_filter.mp (hX hi)).2
    dsimp [f] at he
    omega
  obtain ⟨V,hV,cV,st⟩ := equal_gap (Nat.succ_pos u) X ga
    (fun i hi j hj' => hj i (sub hi) j (sub hj'))
  rw [cX] at cV st
  refine ⟨u+1,Nat.succ_pos _,mem_range.mp hu,V,?_,cV,st⟩
  intro x hx
  obtain ⟨i,hi,rfl|rfl⟩ := hV _ hx
  · exact (hw i (sub hi)).1
  · exact (hw i (sub hi)).2.1

theorem fiber_extremes {X : Finset ℕ} {Y d H : ℕ} (hd : 0 < d) (hh : 0 < H)
    (lo : ∀ p ∈ X,Y ≤ p) (ne : X.Nonempty)
    (same : ∀ p ∈ X, ∀ q ∈ X, p%d=q%d ∧ (p-Y)/(d*H)=(q-Y)/(d*H)) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ k ≤ H, X.card ≤ k+1 ∧ b = a+d*k := by
  let a := X.min' ne
  let b := X.max' ne
  have ha : a ∈ X := min'_mem _ _
  have hb : b ∈ X := max'_mem _ _
  have hab : a ≤ b := min'_le _ _ hb
  have hdiv : a/d ≤ b/d := Nat.div_le_div_right hab
  let k := b/d - a/d
  have hk : b = a+d*k := by
    have ea := Nat.mod_add_div a d
    have eb := Nat.mod_add_div b d
    rw [(same a ha b hb).1] at ea
    have hdv : d*k+d*(a/d) = d*(b/d) := by
      rw [← mul_add]
      exact congrArg (d * ·) (Nat.sub_add_cancel hdiv)
    omega
  have card : X.card ≤ k+1 := by
    have hsub : X.image (·/d) ⊆ Icc (a/d) (b/d) := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le X i hi),Nat.div_le_div_right (le_max' X i hi)⟩
    have hc := card_le_card hsub
    rw [card_image_of_injOn, Nat.card_Icc] at hc
    · dsimp [k];omega
    · intro i hi j hj e
      have ei := Nat.mod_add_div i d
      have ej := Nat.mod_add_div j d
      change i/d=j/d at e
      rw [(same i hi j hj).1,e,ej] at ei
      exact ei.symm
  refine ⟨a,ha,b,hb,k,?_,card,hk⟩
  have ea := Nat.mod_add_div (a-Y) (d*H)
  have eb := Nat.mod_add_div (b-Y) (d*H)
  rw [(same a ha b hb).2] at ea
  have he := Nat.mod_lt (b-Y) (Nat.mul_pos hd hh)
  have := lo a ha
  exact le_of_mul_le_mul_left (by omega : d*k ≤ d*H) hd

theorem grow_pair {X : Finset ℕ} {Y t d H : ℕ} (hd : 0 < d) (hY : 0 < Y)
    (ht : 12*d ≤ t) (hh : 32*Y ≤ t*H)
    (between : ∀ p ∈ X, Y ≤ p ∧ p < 2*Y) (count : t ≤ 3*X.card) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ k ≤ H, a < b ∧ b = a+d*k ∧
      (d*H ≤ Y → t*H ≤ 8*Y*k) ∧ (Y < d*H → t ≤ 4*d*k) := by
  have hH : 0 < H := Nat.pos_of_ne_zero (by rintro rfl; simp at hh;omega)
  let U := range d ×ˢ range (Y/(d*H)+1)
  let f := fun p : ℕ => (p%d,(p-Y)/(d*H))
  have ne : U.Nonempty := ⟨(0,0),mem_product.mpr
    ⟨mem_range.mpr hd,mem_range.mpr (Nat.succ_pos _)⟩⟩
  have sub : ∀ p ∈ X,f p ∈ U := by
    intro p hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt p hd),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
       (show p-Y ≤ Y by have := between p hp;omega)))⟩
  obtain ⟨i,_,ci⟩ := max_fiber X U f ne sub
  let V := X.filter (fun p => f p = i)
  let C := d*(Y/(d*H)+1)
  change X.card ≤ U.card * V.card at ci
  rw [show U.card=C by simp [U,C]] at ci
  have vn : V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero] at ci
    omega
  have vs : V ⊆ X := filter_subset _ _
  obtain ⟨a,ha,b,hb,k,hk,cv,eq⟩ := fiber_extremes (d:=d) (H:=H) hd hH
    (fun p hp => (between p (vs hp)).1) vn (by
      intro p hp q hq
      have e := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      exact Prod.mk.inj e)
  have big : t ≤ 3*(C*(k+1)) :=
    count.trans (Nat.mul_le_mul_left 3 (ci.trans (Nat.mul_le_mul_left C cv)))
  have s1 : d*H ≤ Y → t*H ≤ 8*Y*k := by
    intro low
    have ch : H*C ≤ 2*Y := by
      dsimp [C]
      linarith only [Nat.div_mul_le_self Y (d*H),low]
    linarith only [Nat.mul_le_mul_right H big,Nat.mul_le_mul_right (k+1) ch,hh]
  have s2 : Y < d*H → t ≤ 4*d*k := by
    intro high
    rw [show C=d by dsimp [C];rw [Nat.div_eq_of_lt high,zero_add,mul_one]] at big
    linarith only [big,ht]
  have kp : 0 < k := by
    by_contra! h
    rcases le_or_gt (d*H) Y with h₁|h₁
    · have e := s1 h₁; rw [show k=0 by omega,mul_zero] at e;omega
    · have e := s2 h₁; rw [show k=0 by omega,mul_zero] at e;omega
  exact ⟨a,vs ha,b,vs hb,k,hk,by have := Nat.mul_pos hd kp;omega,eq,s1,s2⟩

theorem growing {Y t d H : ℕ} (hd : 0 < d) (hY : 0 < Y)
    (ht : 12*d ≤ t) (hh : 32*Y ≤ t*H)
    {X C : Finset ℕ} (between : ∀ p ∈ X, Y ≤ p ∧ p < 2*Y)
    (start : (∃ l : ℕ, (∑ x ∈ C,x) = 2*l + d*H ∧
      ∀ i ≤ H, ∃ s ⊆ C, ∑ x ∈ s,x = l + d*i)) (used : C ⊆ X)
    (b : ℕ) (size : t+3*C.card+6*b ≤ 3*X.card) :
    ∃ V ⊆ X, ∃ K ≥ H, (∃ l : ℕ, (∑ x ∈ V,x) = 2*l + d*K ∧
      ∀ i ≤ K, ∃ s ⊆ V, ∑ x ∈ s,x = l + d*i) ∧ V.card = C.card+2*b ∧
      (d*H ≤ Y → b*(t*H) ≤ 8*Y*K) ∧ (Y < d*H → b*t ≤ 4*d*K) := by
  induction b with
  | zero => exact ⟨C,used,H,le_rfl,start, by simp⟩
  | succ b ih =>
    obtain ⟨V,sub,K,hK,st,cv,sa,sb⟩ := ih (by omega)
    have left : t ≤ 3*(X \ V).card := by
      have := card_sdiff_add_card_eq_card sub
      omega
    obtain ⟨a,ha,b',hb,k,hk,e,eq,la,lb⟩ := grow_pair hd hY ht hh
      (fun i h => between i (mem_sdiff.mp h).1) left
    obtain ⟨ha,na⟩ := mem_sdiff.mp ha
    obtain ⟨hb,nb⟩ := mem_sdiff.mp hb
    refine ⟨insert a (insert b' V),insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,sub⟩⟩,
      K+k,by omega,step_add st na nb e eq (by omega),?_,?_,?_⟩
    · rw [card_insert_of_notMem (by simp [e.ne,na]),card_insert_of_notMem nb]; omega
    · intro low
      linarith only [sa low,la low]
    · intro high
      linarith only [sb high,lb high]

theorem batch {Y t d H : ℕ} (hd : 0 < d) (hY : 0 < Y)
    (ht : 12*d ≤ t) (hh : 32*Y ≤ t*H)
    (hdt : d*t ≤ 4*Y) (hty : 512*Y^2 ≤ t^3)
    {X C : Finset ℕ} (between : ∀ p ∈ X, Y ≤ p ∧ p < 2*Y)
    (start : (∃ l : ℕ, (∑ x ∈ C,x) = 2*l + d*H ∧
      ∀ i ≤ H, ∃ s ⊆ C, ∑ x ∈ s,x = l + d*i)) (used : C ⊆ X)
    {b : ℕ} (len : t ≤ 8*b) (size : t+3*C.card+6*b ≤ 3*X.card) :
    ∃ V ⊆ X, ∃ K ≥ H, (∃ l : ℕ, (∑ x ∈ V,x) = 2*l + d*K ∧
      ∀ i ≤ K, ∃ s ⊆ V, ∑ x ∈ s,x = l + d*i) ∧ V.card = C.card+2*b ∧
      (t^2*H ≤ 64*Y*K ∨ 4*Y ≤ K) := by
  obtain ⟨V,sub,K,hK,st,cv,sa,sb⟩ := growing hd hY ht hh between start used b size
  refine ⟨V,sub,K,hK,st,cv,?_⟩
  rcases le_or_gt (d*H) Y with low|high
  · left; linarith only [sa low,Nat.mul_le_mul_right (t*H) len]
  · right
    have pos : 0 < d*t := Nat.mul_pos hd (by omega)
    apply le_of_mul_le_mul_left _ pos
    have bound : t^3 ≤ 32*d*t*K := by
      linarith only [Nat.mul_le_mul_right (t^2) len, Nat.mul_le_mul_right t (sb high)]
    linarith only [bound,hty,Nat.mul_le_mul_right Y hdt]

theorem two_batches {Y t d H : ℕ} (hd : 0 < d) (hY : 0 < Y)
    (ht : 12*d ≤ t) (hh : 32*Y ≤ t*H) (hh' : t^2 ≤ 15*Y*H)
    (hdt : d*t ≤ 4*Y) (hty : 512*Y^2 ≤ t^3)
    {X C : Finset ℕ} (between : ∀ p ∈ X, Y ≤ p ∧ p < 2*Y)
    (start : (∃ l : ℕ, (∑ x ∈ C,x) = 2*l + d*H ∧
      ∀ i ≤ H, ∃ s ⊆ C, ∑ x ∈ s,x = l + d*i)) (used : C ⊆ X)
    {b : ℕ} (len : t ≤ 8*b) (size : t+3*C.card+12*b ≤ 3*X.card) :
    ∃ V ⊆ X, ∃ K ≥ 4*Y, (∃ l : ℕ, (∑ x ∈ V,x) = 2*l + d*K ∧
      ∀ i ≤ K, ∃ s ⊆ V, ∑ x ∈ s,x = l + d*i) ∧ V.card = C.card+4*b := by
  obtain ⟨V,sub,K,hK,st,cv,sa⟩ := batch hd hY ht hh hdt hty between start used len (by omega)
  obtain ⟨U,sub',R,hR,st',cu,sb⟩ := batch hd hY ht (hh.trans (Nat.mul_le_mul_left t hK)) hdt hty
    between st sub len (by omega)
  refine ⟨U,sub',R,?_,st',by omega⟩
  rcases sa with sa|sa
  · rcases sb with sb|sb
    · have h₁ : t^4 ≤ 960*Y^2*K := by
        linarith only [Nat.mul_le_mul_right (t^2) hh',Nat.mul_le_mul_left Y sa]
      have h₂ : t^6 ≤ 61440*Y^3*R := by
        linarith only [Nat.mul_le_mul_right (t^2) h₁,Nat.mul_le_mul_left (Y^2) sb]
      have h₃ := Nat.pow_le_pow_left hty 2
      exact le_of_mul_le_mul_left
        (by linarith only [h₂,h₃,show 0 ≤ Y^4 from Nat.zero_le _] : Y^3*(4*Y) ≤ Y^3*R)
        (by positivity : 0 < Y^3)
    · exact sb
  · exact sa.trans hR

theorem sum_mod {d w : ℕ} (S : Finset ℕ) (same : ∀ p ∈ S,p ≡ w [MOD d]) :
    (∑ p ∈ S,p) ≡ S.card*w [MOD d] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert p S hp ih =>
    rw [sum_insert hp,card_insert_of_notMem hp,add_mul,one_mul,add_comm _ w]
    exact (same p (mem_insert_self _ _)).add (ih (fun q hq => same q (mem_insert_of_mem hq)))

theorem match_mod {d w : ℕ} (hd : 0 < d) (hw : d.Coprime w)
    (R : Finset ℕ) (card : R.card+1=d) (same : ∀ p ∈ R,p ≡ w [MOD d])
    (k : ℕ) : ∃ T ⊆ R, (∑ p ∈ T,p) ≡ k [MOD d] := by
  let f := fun i => i*w%d
  have eq : (range d).image f = range d := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ hd)
    · rw [card_image_of_injOn]
      · intro i hi j hj h
        have e := Nat.ModEq.cancel_right_of_coprime hw (show i*w ≡ j*w [MOD d] from h)
        simpa only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hi),
          Nat.mod_eq_of_lt (mem_range.mp hj)] using e
  have hk : k%d ∈ (range d).image f := by rw [eq];exact mem_range.mpr (Nat.mod_lt _ hd)
  obtain ⟨i,hi,e⟩ := mem_image.mp hk
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (show i ≤ R.card by have := mem_range.mp hi;omega)
  have est := sum_mod T (fun p hp => same p (sub hp))
  rw [ct] at est
  exact ⟨T,sub,est.trans (show i*w ≡ k [MOD d] from e)⟩

theorem reserve {Y d H : ℕ} {C X : Finset ℕ}
    (hd : 0 < d) (hy : d < Y) (hh : 4*Y ≤ H)
    (pr : ∀ p ∈ X, p.Prime ∧ Y ≤ p ∧ p < 2*Y)
    (sub : C ⊆ X) (st : (∃ l : ℕ, (∑ x ∈ C,x) = 2*l + d*H ∧
      ∀ i ≤ H, ∃ s ⊆ C, ∑ x ∈ s,x = l + d*i)) (enough : d^2 ≤ (X \ C).card) :
    ∃ S ⊆ X, ∃ L W : ℕ, 4*Y ≤ W ∧ ((∑ x ∈ S,x) = 2*L+W ∧
      ∀ z ≤ W, ∃ s ⊆ S, ∑ x ∈ s,x = L+z) := by
  let U := X \ C
  obtain ⟨r,_,hr⟩ := max_fiber U (range d) (· % d) (nonempty_range_iff.mpr hd.ne')
    (fun p _ => mem_range.mpr (Nat.mod_lt _ hd))
  rw [card_range] at hr
  let V := U.filter (fun p => p%d=r)
  have cv : d ≤ V.card := le_of_mul_le_mul_left
    ((show d*d ≤ U.card by rwa [←sq]).trans hr) hd
  obtain ⟨w,hw⟩ := card_pos.mp (hd.trans_le cv)
  have hsub : V ⊆ X := (filter_subset _ _).trans sdiff_subset
  have wp := pr w (hsub hw)
  have cop : d.Coprime w := (wp.1.coprime_iff_not_dvd.mpr
    (fun h => (hy.trans_le wp.2.1).not_ge (Nat.le_of_dvd hd h))).symm
  obtain ⟨R,sr,cr⟩ := exists_subset_card_eq (show d-1 ≤ V.card by omega)
  have dj : Disjoint C R := disjoint_sdiff.mono_right (sr.trans (filter_subset _ _))
  have same : ∀ p ∈ R, p ≡ w [MOD d] := fun _ h =>
    (mem_filter.mp (sr h)).2.trans (mem_filter.mp hw).2.symm
  let Q := ∑ p ∈ R,p
  have hQ : Q ≤ R.card*(2*Y) := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul R (fun p:ℕ => p) (2*Y)
      (fun p hp => (pr p (hsub (sr hp))).2.2.le)
  have hq' : R.card+1=d := by omega
  have ample : Q + 4*Y ≤ d*H := by
    linarith only [hQ,Nat.mul_le_mul_left d hh,congrArg (· * Y) hq',
      show 0 ≤ R.card*Y from Nat.zero_le _]
  obtain ⟨L,eq,hit⟩ := st
  refine ⟨C ∪ R,union_subset sub (sr.trans hsub),L+Q,d*H-Q,by omega,?_,?_⟩
  · rw [sum_union dj,eq]
    change 2*L+d*H+Q=_
    omega
  intro z hz
  obtain ⟨T,hT,ht⟩ := match_mod hd cop R hq' same (Q+z)
  have le : (∑ p ∈ T,p) ≤ Q := sum_le_sum_of_subset hT
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' (le.trans (Nat.le_add_right Q z))).mp ht
  have small : i ≤ H := le_of_mul_le_mul_left (by omega : d*i ≤ d*H) hd
  obtain ⟨B,hB,hb⟩ := hit i small
  exact ⟨B ∪ T, union_subset_union hB hT, by rw [sum_union (dj.mono hB hT),hb];omega⟩

theorem above_floor (n k : ℕ) (hp : 0 < k) : n < (n/k+1)*k := by
  have h := Nat.mod_add_div n k
  have m := Nat.mod_lt n hp
  rw [add_mul,one_mul,mul_comm (n/k) k]
  omega

/-- The first interval requires only a subset of the singleton weights,
leaving one specified prime outside the construction. -/
theorem first_interval {Y t : ℕ} (hY : 2^20 ≤ Y) (upper : t ≤ Y)
    (mass : 512*Y^2 ≤ t^3)
    (X : Finset ℕ) (pr : ∀ p ∈ X,p.Prime ∧ Y ≤ p ∧ p < 2*Y)
    (cx : X.card+1=t) :
    ∃ S ⊆ X, ∃ L W : ℕ, 4*Y ≤ W ∧ ((∑ x ∈ S,x) = 2*L+W ∧
      ∀ z ≤ W, ∃ s ⊆ S, ∑ x ∈ s,x = L+z) := by
  have ht : 65536 ≤ t := by
    apply (Nat.pow_le_pow_iff_left (n:=3) (by decide)).mp
    exact (show 65536^3 ≤ 512*(2^20)^2 by decide).trans
      ((Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hY 2)).trans mass)
  have tp : 0 < t := by omega
  have yp : 0 < Y := by omega
  have ht2 : 512*Y ≤ t^2 := by
    apply le_of_mul_le_mul_right _ tp
    linarith only [mass, Nat.mul_le_mul_left Y upper]
  let D := 4*Y/t
  let H := t^2/(14*Y)
  let b := (t+7)/8
  have hd : D*t ≤ 4*Y := Nat.div_mul_le_self _ _
  have hd' : 4*Y < (D+1)*t := above_floor _ _ tp
  have dp : 0 < D := by
    by_contra e
    rw [Nat.eq_zero_of_not_pos e] at hd'
    omega
  have htD : 12*D ≤ t := by
    apply le_of_mul_le_mul_right _ tp
    linarith only [hd,ht2,yp]
  have d2 : 32*D^2 ≤ t := by
    apply le_of_mul_le_mul_right _ (pow_pos tp 2)
    linarith only [Nat.pow_le_pow_left hd 2,mass]
  have hlo : H*(14*Y) ≤ t^2 := Nat.div_mul_le_self _ _
  have hhi : t^2 < (H+1)*(14*Y) := above_floor _ _ (by omega)
  have hH : t^2 ≤ 15*Y*H := by
    have m : 14 ≤ H := by
      apply le_of_mul_le_mul_right _ yp
      linarith only [hhi,ht2,yp]
    linarith only [hhi,Nat.mul_le_mul_right Y m]
  have hh : 32*Y ≤ t*H := by
    apply le_of_mul_le_mul_right _ yp
    linarith only [Nat.mul_le_mul_right t hH,mass,show 0 ≤ Y^2 from Nat.zero_le _]
  have hHt : 14*H ≤ t := by
    apply le_of_mul_le_mul_right _ yp
    linarith only [hlo,Nat.mul_le_mul_left t upper]
  have init : Y/(D+1)+1+2*(H*D) ≤ X.card := by
    have gap : 4*(Y/(D+1)) ≤ t := by
      apply le_of_mul_le_mul_right _ (Nat.succ_pos D)
      linarith only [Nat.div_mul_le_self Y (D+1),hd']
    have hdH : 7*(H*D) ≤ 2*t := by
      apply le_of_mul_le_mul_right _ yp
      linarith only [Nat.mul_le_mul_right D hlo,Nat.mul_le_mul_left t hd]
    omega
  have between : ∀ p ∈ X, Y ≤ p ∧ p < 2*Y := fun p hp => (pr p hp).2
  obtain ⟨d,hp,hD,C,sub,cc,st⟩ := starting X between init dp
  have len : t ≤ 8*b := by dsimp [b];omega
  have size : t+3*C.card+12*b ≤ 3*X.card := by dsimp [b];omega
  obtain ⟨V,sv,K,hk,vk,cv⟩ := two_batches hp yp (by omega) hh hH
    ((Nat.mul_le_mul_right t hD).trans hd) mass between st sub len size
  apply reserve hp (by omega) hk pr sv vk
  have hdd := Nat.pow_le_pow_left hD 2
  have := card_sdiff_add_card_eq_card sv
  omega

/-- Distinct cross-products of primes chosen from two disjoint groups. -/
theorem cross {Y D K : ℕ} (E : Finset ℕ) (ct : 2*K ≤ E.card)
    (base : ∀ p ∈ E,p.Prime ∧ p ∣ D ∧ Y ≤ p ∧ p < 2*Y) :
    ∃ G : Finset ℕ, G.card = K^2 ∧ ∀ g ∈ G,
      g ∣ D ∧ Y^2 ≤ g ∧ g ≤ 4*Y^2 ∧ ∃ a ∈ E, ∃ b ∈ E, g = a*b := by
  obtain ⟨U,su,cu⟩ := exists_subset_card_eq (show K ≤ E.card by omega)
  have rem := card_sdiff_add_card_eq_card su
  obtain ⟨V,sv,cv⟩ := exists_subset_card_eq (show K ≤ (E \ U).card by omega)
  have sv' : V ⊆ E := sv.trans sdiff_subset
  have diff : ∀ a ∈ U, ∀ b ∈ V, a ≠ b := fun a ha b hb =>
    ne_of_mem_of_not_mem ha (mem_sdiff.mp (sv hb)).2
  refine ⟨(U ×ˢ V).image (fun i => i.1*i.2),?_,?_⟩
  · rw [card_image_of_injOn, card_product,cu,cv,sq]
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    change a*b=c*d at eq
    have pa := (base a (su ha)).1
    have ac : a = c := by
      have h : a ∣ c*d := eq ▸ dvd_mul_right a b
      rcases pa.dvd_mul.mp h with h|h
      · exact (Nat.prime_dvd_prime_iff_eq pa (base c (su hc)).1).mp h
      · exact (diff a ha d hd ((Nat.prime_dvd_prime_iff_eq pa (base d (sv' hd)).1).mp h)).elim
    subst c
    have := Nat.eq_of_mul_eq_mul_left pa.pos eq
    exact Prod.ext rfl this
  · intro g hg
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hg
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have h1 := base a (su ha)
    have h2 := base b (sv' hb)
    have hcop := (Nat.coprime_primes h1.1 h2.1).mpr (diff a ha b hb)
    refine ⟨hcop.mul_dvd_of_dvd_of_dvd h1.2.1 h2.2.1,?_,?_,a,su ha,b,sv' hb,rfl⟩
    · rw [sq]; exact Nat.mul_le_mul h1.2.2.1 h2.2.2.1
    · exact (Nat.mul_le_mul h1.2.2.2.le h2.2.2.2.le).trans (by ring_nf;exact le_rfl)

theorem uniform_factor {Y T u : ℕ} (bounds : ∀ p ∈ T.primeFactors, Y ≤ p ∧ p < 2*Y)
    (tpos : 0 < T) (hu : u ∣ T) (big : 1 < u) :
    ∃ p ∈ T.primeFactors, p ∣ u ∧ Y ≤ p ∧ p < 2*Y := by
  have h := Nat.minFac_prime big.ne'
  have hv := Nat.minFac_dvd u
  have he : u.minFac ∈ T.primeFactors := Nat.mem_primeFactors.mpr ⟨h,hv.trans hu,tpos.ne'⟩
  exact ⟨u.minFac,he,hv,bounds _ he⟩

theorem remove_three {Y T u : ℕ} (bounds : ∀ p ∈ T.primeFactors, Y ≤ p ∧ p < 2*Y)
    (hy : 2^20 ≤ Y) (tpos : 0 < T) (hu : u ∣ T) (big : 16*Y^3 < u) :
    ∃ h c : ℕ, u = h*c ∧ Y ≤ h ∧ Y^3 ≤ c ∧ c ≤ 8*Y^3 := by
  have yy : 1 ≤ Y := by omega
  have y2 : Y ≤ Y^2 := by nlinarith
  have y3 : Y^2 ≤ Y^3 := by linarith only [Nat.mul_le_mul_left Y y2]
  obtain ⟨p,_,pd,pl,pu⟩ := uniform_factor bounds tpos hu (by omega)
  obtain ⟨V,hv⟩ := pd
  have vd : V ∣ T := (show V ∣ u by rw [hv];exact dvd_mul_left ..).trans hu
  have vb : 1 < V := by
    by_contra! e
    have := Nat.mul_le_mul_left p e
    omega
  obtain ⟨q,_,qd,ql,qu⟩ := uniform_factor bounds tpos vd vb
  obtain ⟨X,hx⟩ := qd
  have xd : X ∣ T := (show X ∣ V by rw [hx];exact dvd_mul_left ..).trans vd
  have pq : p*q ≤ 4*Y^2 := (Nat.mul_le_mul pu.le qu.le).trans (by ring_nf;exact le_rfl)
  have ex : u = p*q*X := by rw [hv,hx,mul_assoc]
  have xb : 1 < X := by
    by_contra! e
    have := Nat.mul_le_mul_left (p*q) e
    omega
  obtain ⟨r,_,rd,rl,ru⟩ := uniform_factor bounds tpos xd xb
  obtain ⟨h,eh⟩ := rd
  have hd : h ∣ T := (show h ∣ X by rw [eh];exact dvd_mul_left ..).trans xd
  have pqr : p*q*r ≤ 8*Y^3 := (Nat.mul_le_mul pq ru.le).trans (by ring_nf;exact le_rfl)
  have eu : u = p*q*r*h := by rw [ex,eh,mul_assoc (p*q)]
  have hb : 1 < h := by
    by_contra! e
    have := Nat.mul_le_mul_left (p*q*r) e
    omega
  obtain ⟨s,_,sd,sl,_⟩ := uniform_factor bounds tpos hd hb
  exact ⟨h,p*q*r,eu.trans (mul_comm _ _),sl.trans (Nat.le_of_dvd (by omega) sd),
    by rw [pow_succ,sq];exact Nat.mul_le_mul (Nat.mul_le_mul pl ql) rl, pqr⟩

theorem high_aux {T Y K u v : ℕ} (hy : 2^20 ≤ Y) (tpos : 0 < T)
    (bounds : ∀ p ∈ T.primeFactors, Y ≤ p ∧ p < 2*Y)
    (cap : 4*K ≤ T.primeFactors.card) (eu : T = u*v) (vp : 1 < v)
    (large : 16*Y^3 < u) :
    ∃ G : Finset ℕ, G.card = K^2 ∧ ∀ g ∈ G,
      g ∣ T ∧ 4*Y^2 < g ∧ g < u ∧ u ≤ 16*Y*g := by
  have up : 0 < u := by omega
  have yp : 0 < Y := by omega
  have yd : 4*Y^2 < Y^3 := by
    rw [pow_succ]
    rw [mul_comm 4]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have ud : u ∣ T := ⟨v,eu⟩
  have vd : v ∣ T := by rw [eu];exact dvd_mul_left ..
  have oct : ∀ D : ℕ, D ∣ T → 2*K ≤ D.primeFactors.card →
      ∃ G : Finset ℕ, G.card = K^2 ∧ ∀ g ∈ G, g ∣ D ∧ Y^2 ≤ g ∧ g ≤ 4*Y^2 := by
    intro D hd hD
    obtain ⟨G,cg,alg⟩ := cross (Y:=Y) (D:=D) D.primeFactors hD (by
      intro p hp
      have h := Nat.mem_primeFactors.mp hp
      exact ⟨h.1,h.2.1,bounds p (Nat.mem_primeFactors.mpr ⟨h.1,h.2.1.trans hd,tpos.ne'⟩)⟩)
    exact ⟨G,cg,fun g hg => ⟨(alg g hg).1,(alg g hg).2.1,(alg g hg).2.2.1⟩⟩
  by_cases rich : 2*K ≤ v.primeFactors.card
  · obtain ⟨G,cg,alg⟩ := oct v vd rich
    obtain ⟨h,c,eq,hl,cl,cu⟩ := remove_three bounds hy tpos ud large
    have hp : 0 < h := by omega
    refine ⟨G.image (h*·),?_,?_⟩
    · rw [card_image_of_injOn, cg]
      exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    obtain ⟨gd,gl,gu⟩ := alg g hg
    have wel : h*g ∣ T := by
      rw [eu]
      exact Nat.mul_dvd_mul ⟨c,eq⟩ gd
    have min : Y^3 ≤ h*g := by
      rw [pow_succ']
      exact Nat.mul_le_mul hl gl
    refine ⟨wel,yd.trans_le min,(Nat.mul_lt_mul_of_pos_left (gu.trans_lt (yd.trans_le cl)) hp).trans_eq eq.symm,?_⟩
    have hc : c ≤ 16*Y*g := by
      linarith only [Nat.mul_le_mul_left Y gl,cu,show 0 ≤ Y^3 from Nat.zero_le _]
    rw [eq, mul_left_comm (16*Y) h]
    exact Nat.mul_le_mul_left h hc
  · have rich' : 2*K ≤ u.primeFactors.card := by
      rw [eu,Nat.primeFactors_mul up.ne' (show v ≠ 0 by omega)] at cap
      have := card_union_le u.primeFactors v.primeFactors
      omega
    obtain ⟨G,cg,alg⟩ := oct u ud rich'
    obtain ⟨p,_,pd,pl,pu⟩ := uniform_factor bounds tpos vd vp
    have pp : 0 < p := by omega
    have up' := Nat.mul_pos up pp
    have div : u*p ∣ T := by rw [eu];exact Nat.mul_dvd_mul_left u pd
    let f := fun g => (u*p)/g
    have feq : ∀ g ∈ G,g*f g = u*p := fun g hg =>
      Nat.mul_div_cancel' ((alg g hg).1.trans (dvd_mul_right u p))
    have fp : ∀ g ∈ G,0 < f g := by
      intro g hg
      have h := feq g hg
      exact Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at h;omega)
    refine ⟨G.image f,?_,?_⟩
    · rw [card_image_of_injOn,cg]
      intro a ha b hb he
      have h := feq a ha
      rw [he,← feq b hb] at h
      exact Nat.eq_of_mul_eq_mul_right (fp b hb) h
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    obtain ⟨gd,gl,gu⟩ := alg g hg
    have land : u ≤ 4*Y*f g := by
      apply le_of_mul_le_mul_left _ yp
      linarith only [Nat.mul_le_mul_left u pl,feq g hg,Nat.mul_le_mul_right (f g) gu]
    have less : f g < u := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
      rw [feq g hg,mul_comm g u]
      exact Nat.mul_lt_mul_of_pos_left (by nlinarith only [hy,gl,pu]) up
    have bot : 4*Y^2 < f g := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*Y from Nat.zero_le _)
      linarith only [large,land]
    exact ⟨(show f g ∣ u*p from ⟨g,by rw [mul_comm (f g) g,feq g hg]⟩).trans div,bot,less,
      by linarith only [land,show 0 ≤ Y*f g from Nat.zero_le _]⟩

theorem earlier {T Y K p : ℕ} (hy : 2^20 ≤ Y) (tpos : 0 < T)
    (bounds : ∀ q ∈ T.primeFactors, Y ≤ q ∧ q < 2*Y)
    (cap : 4*K ≤ T.primeFactors.card) (kp : 0 < K) (hp : p ∈ T.primeFactors)
    {S : Finset ℕ} (used : ∀ x ∈ S, x ≤ 4*Y^2 ∧ (x < Y^2 ∨ p ∣ x))
    (u : ℕ) (hu : u ∈ T.properDivisors) (big : 4*Y^2 < u) :
    ∃ G ⊆ T.properDivisors \ S, G.card = K^2 ∧ ∀ g ∈ G, g < u ∧ u ≤ 16*Y*g := by
  have lu := (Nat.mem_properDivisors.mp hu).2
  by_cases large : 16*Y^3 < u
  · obtain ⟨v,hv,eu⟩ := (Nat.mem_properDivisors_iff_exists tpos.ne').mp hu
    obtain ⟨G,cg,alg⟩ := high_aux hy tpos bounds cap eu hv large
    refine ⟨G,?_,cg,fun g hg => (alg g hg).2.2⟩
    intro g hg
    obtain ⟨div,lg,sm,_⟩ := alg g hg
    exact mem_sdiff.mpr ⟨Nat.mem_properDivisors.mpr ⟨div,sm.trans lu⟩,fun h => lg.not_ge (used g h).1⟩
  · let E := T.primeFactors.erase p
    have ct : 2*K ≤ E.card := by dsimp [E];rw [card_erase_of_mem hp];omega
    obtain ⟨G,cg,alg⟩ := cross (D:=T) (Y:=Y) E ct (by
      intro q hq
      have h := (mem_erase.mp hq).2
      have hb := Nat.mem_primeFactors.mp h
      exact ⟨hb.1,hb.2.1,bounds q h⟩)
    have np : ∀ q ∈ E, ¬ p ∣ q := by
      intro q hq h
      have hpr := Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
      exact (mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hpr).mp h).symm
    refine ⟨G,?_,cg,?_⟩
    · intro g hg
      obtain ⟨div,gl,gu,a,ha,b,hb,eq⟩ := alg g hg
      refine mem_sdiff.mpr ⟨Nat.mem_properDivisors.mpr ⟨div,gu.trans_lt (big.trans lu)⟩,?_⟩
      intro h
      have pg := (used g h).2.resolve_left gl.not_gt
      rw [eq] at pg
      exact ((Nat.prime_of_mem_primeFactors hp).dvd_mul.mp pg).elim (np a ha) (np b hb)
    · intro g hg
      obtain ⟨_,gl,gu,_⟩ := alg g hg
      exact ⟨gu.trans_lt big, by linarith only [le_of_not_gt large,Nat.mul_le_mul_left Y gl]⟩

theorem append_weight {S : Finset ℕ} {L W u : ℕ} (h : ((∑ x ∈ S,x) = 2*L+W ∧
      ∀ z ≤ W, ∃ s ⊆ S, ∑ x ∈ s,x = L+z)) (nu : u ∉ S)
    (small : u ≤ W) : ((∑ x ∈ (insert u S),x) = 2*L+(W+u) ∧
      ∀ z ≤ (W+u), ∃ s ⊆ (insert u S), ∑ x ∈ s,x = L+z) := by
  refine ⟨by rw [sum_insert nu,h.1];omega,?_⟩
  intro z hz
  rcases le_or_gt z W with he|he
  · obtain ⟨T,st,ht⟩ := h.2 z he
    exact ⟨T,st.trans (subset_insert _ _),ht⟩
  · obtain ⟨T,st,ht⟩ := h.2 (z-u) (by omega)
    exact ⟨insert u T,insert_subset_insert u st,by rw [sum_insert (fun h => nu (st h)),ht];omega⟩

theorem absorb {Y K L W : ℕ} (yp : 0 < Y) (kp : 16*Y ≤ K^2)
    {S : Finset ℕ} (h : ((∑ x ∈ S,x) = 2*L+W ∧
      ∀ z ≤ W, ∃ s ⊆ S, ∑ x ∈ s,x = L+z)) (wide : 4*Y^2 ≤ W)
    (R : Finset ℕ) (dis : Disjoint S R)
    (gate : ∀ u ∈ R, 4*Y^2 < u →
      ∃ G ⊆ R, G.card = K^2 ∧ ∀ g ∈ G, g < u ∧ u ≤ 16*Y*g) :
    ((∑ x ∈ (S ∪ R),x) = 2*L+(W+∑ u ∈ R,u) ∧
      ∀ z ≤ (W+∑ u ∈ R,u), ∃ s ⊆ (S ∪ R), ∑ x ∈ s,x = L+z) := by
  induction R using Finset.induction_on_max with
  | empty => simpa using h
  | insert u R lt ih =>
    have fresh : u ∉ R := fun h => (lt _ h).ne rfl
    have pred : ∀ v ∈ insert u R, 4*Y^2 < v →
        ∃ G ⊆ R, G.card = K^2 ∧ ∀ g ∈ G,g < v ∧ v ≤ 16*Y*g := by
      intro v hv large
      obtain ⟨G,sub,cg,alg⟩ := gate v hv large
      refine ⟨G,?_,cg,alg⟩
      intro x hx
      rcases mem_insert.mp (sub hx) with he|h
      · have small := (alg x hx).1
        rcases mem_insert.mp hv with he'|h'
        · omega
        · have := lt v h';omega
      · exact h
    have prev := ih (dis.mono_right (subset_insert _ _))
      (fun v hv => pred v (mem_insert_of_mem hv))
    rw [union_insert,sum_insert fresh,add_comm u,←add_assoc W]
    apply append_weight prev
    · exact fun m => (mem_union.mp m).elim (fun hs => disjoint_left.mp dis hs
        (mem_insert_self _ _)) fresh
    rcases le_or_gt u (4*Y^2) with low|high
    · omega
    obtain ⟨G,sub,cg,alg⟩ := pred u (mem_insert_self _ _) high
    have hs := sum_le_sum (s:=G) (f:=fun _ => u) (g:=fun g => 16*Y*g)
      (fun g hg => (alg g hg).2)
    rw [sum_const,smul_eq_mul,cg,← Finset.mul_sum] at hs
    have hle : u ≤ ∑ x ∈ G,x := le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right u kp).trans hs) (by omega)
    exact (hle.trans (sum_le_sum_of_subset sub)).trans (Nat.le_add_left _ _)

theorem scale_band {S : Finset ℕ} {L W p : ℕ}
    (h : ((∑ x ∈ S,x) = 2*L+W ∧
      ∀ z ≤ W, ∃ s ⊆ S, ∑ x ∈ s,x = L+z)) (pp : 0 < p) (pW : p ≤ W)
    (dj : Disjoint S (S.image (p*·))) :
    ((∑ x ∈ (S ∪ S.image (p*·)),x) = 2*(L+p*L)+(W+p*W) ∧
      ∀ z ≤ (W+p*W), ∃ s ⊆ (S ∪ S.image (p*·)), ∑ x ∈ s,x = (L+p*L)+z) := by
  refine ⟨?_,?_⟩
  · rw [sum_union dj,sum_image,← Finset.mul_sum,h.1]
    · ring
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pp e
  intro z hz
  obtain ⟨a,ha,b,hb,eq⟩ := OMA.R_mo_516513_R1_H1_R1.digit pp (pW.trans (Nat.le_succ _)) hz
  obtain ⟨A,sa,ea⟩ := h.2 a ha
  obtain ⟨B,sb,eb⟩ := h.2 b hb
  have sb' := image_subset_image (f:=fun x => p*x) sb
  refine ⟨A ∪ B.image (p*·),union_subset_union sa sb',?_⟩
  rw [sum_union (dj.mono sa sb'),sum_image,← Finset.mul_sum,ea,eb,eq]
  · ring
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pp e

theorem product_base {Y T : ℕ} (hy : 2^20 ≤ Y) (tp : 0 < T)
    (bounds : ∀ p ∈ T.primeFactors, Y ≤ p ∧ p < 2*Y)
    (mass : 512*Y^2 ≤ T.primeFactors.card^3) :
    65536 ≤ T.primeFactors.card ∧ T.primeFactors.card ≤ Y ∧ Y^5 ≤ T := by
  have ct : 65536 ≤ T.primeFactors.card := by
    apply (Nat.pow_le_pow_iff_left (n:=3) (by decide)).mp
    exact (show 65536^3 ≤ 512*(2^20)^2 by decide).trans
      ((Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hy 2)).trans mass)
  have cu : T.primeFactors.card ≤ Y := by
    have sub : T.primeFactors ⊆ Ico Y (2*Y) := fun _ h => mem_Ico.mpr (bounds _ h)
    have h := card_le_card sub
    rw [Nat.card_Ico] at h
    omega
  have low := prod_le_prod (s:=T.primeFactors) (f:=fun _ => Y) (g:=fun p => p)
    (fun _ _ => Nat.zero_le _) (fun p hp => (bounds p hp).1)
  rw [prod_const] at low
  exact ⟨ct,cu,(Nat.pow_le_pow_right (by omega : 0 < Y) (by omega : 5 ≤ T.primeFactors.card)).trans
    (low.trans (Nat.le_of_dvd tp (Nat.prod_primeFactors_dvd T)))⟩

theorem width_of_loss {Y T L W : ℕ} (hy : 2^20 ≤ Y) (tp : 0 < T)
    (bounds : ∀ p ∈ T.primeFactors, Y ≤ p ∧ p < 2*Y)
    (ct : 65536 ≤ T.primeFactors.card) (hh : Y^5 ≤ T)
    (loss : L ≤ 2*Y^3) (eq : (∑ x ∈ T.properDivisors,x) = 2*L+W) :
    1000*L ≤ T ∧ T ≤ Y*W := by
  have div : ∀ p ∈ T.primeFactors,p ∣ T := fun _ h => (Nat.mem_primeFactors.mp h).2.1
  have sub : T.primeFactors.image (T/·) ⊆ T.properDivisors := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd (div p hp),
       Nat.div_lt_self tp (Nat.prime_of_mem_primeFactors hp).one_lt⟩
  have upper := sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  have inj : Set.InjOn (fun p => T/p) ↑T.primeFactors := by
    intro a ha b hb e
    change T/a = T/b at e
    have d := Nat.mul_div_cancel' (div a ha)
    rw [e] at d
    have bp : 0 < T/b := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at d;omega)
    exact Nat.eq_of_mul_eq_mul_right bp (d.trans (Nat.mul_div_cancel' (div b hb)).symm)
  rw [sum_image inj,eq] at upper
  have le : T.primeFactors.card*T ≤ 2*Y*(2*L+W) := by
    apply le_trans _ (Nat.mul_le_mul_left (2*Y) upper)
    rw [Finset.mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => (Nat.mul_div_cancel' (div p hp)).symm.le.trans
       (Nat.mul_le_mul_right _ (bounds p hp).2.le)
  have y2 : 2000 ≤ Y^2 := (show 2000 ≤ (2^20)^2 by decide).trans (Nat.pow_le_pow_left hy 2)
  constructor
  · linarith only [loss,hh,Nat.mul_le_mul_right (Y^3) y2]
  · have big : 8*Y^4 ≤ Y^5 := by
      linarith only [Nat.mul_le_mul_right (Y^4) (show 8 ≤ Y by omega)]
    linarith only [le,Nat.mul_le_mul_right T (show 3 ≤ T.primeFactors.card by omega),
       Nat.mul_le_mul_left Y loss,big,hh]

/-- A second copy uses products with just the reserved prime p. -/
theorem doubled {Y T t p : ℕ} (hy : 2^20 ≤ Y) (pT : p ∈ T.primeFactors)
    (bounds : ∀ q ∈ T.primeFactors, Y ≤ q ∧ q < 2*Y)
    (ct : T.primeFactors.card = t) (cu : t ≤ Y)
    (hh : Y^5 ≤ T) (mass : 512*Y^2 ≤ t^3) :
    ∃ S ⊆ T.properDivisors, ∃ L W, L ≤ 2*Y^3 ∧ 4*Y^2 ≤ W ∧
      ((∑ x ∈ S,x) = 2*L+W ∧
      ∀ z ≤ W, ∃ s ⊆ S, ∑ x ∈ s,x = L+z) ∧ (∀ x ∈ S,x ≤ 4*Y^2 ∧ (x < Y^2 ∨ p ∣ x)) := by
  let X := T.primeFactors.erase p
  have cx : X.card+1=t := by
    have he := card_pos.mpr (show T.primeFactors.Nonempty from ⟨p,pT⟩)
    dsimp [X]
    rw [card_erase_of_mem pT];omega
  have pr : ∀ q ∈ X,q.Prime ∧ Y ≤ q ∧ q < 2*Y := by
    intro q hq
    have h := (mem_erase.mp hq).2
    exact ⟨Nat.prime_of_mem_primeFactors h,bounds q h⟩
  obtain ⟨U,sub,L,W,wide,hit⟩ := first_interval hy cu mass X pr cx
  have pp := Nat.prime_of_mem_primeFactors pT
  obtain ⟨pl,pu⟩ := bounds p pT
  have dj : Disjoint U (U.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro x hx hh'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hh'
    have he := (Nat.prime_dvd_prime_iff_eq pp (pr _ (sub hx)).1).mp (dvd_mul_right p q)
    exact (mem_erase.mp (sub hx)).1 he.symm
  have w' := scale_band hit pp.pos (by omega) dj
  have hc : (∑ x ∈ U,x) ≤ U.card*(2*Y) := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul U (fun p:ℕ => p) (2*Y)
      (fun q hq => (pr q (sub hq)).2.2.le)
  have hl : L ≤ Y^2 := by
    have c := card_le_card sub
    linarith only [hc,hit.1,Nat.mul_le_mul_right Y (show U.card ≤ Y by omega),Nat.zero_le W]
  have yl : 2*Y < Y^2 := by nlinarith only [hy]
  have ys : 4*Y^2 < T := by
    have h3 : 4 < Y^3 := (show 4 < (2^20)^3 by decide).trans_le (Nat.pow_le_pow_left hy 3)
    have h2 : 0 < Y^2 := by omega
    linarith only [Nat.mul_lt_mul_of_pos_right h3 h2,hh]
  have all : ∀ x ∈ U ∪ U.image (p*·),x ∣ T ∧ x ≤ 4*Y^2 ∧ (x < Y^2 ∨ p ∣ x) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · have hd := (Nat.mem_primeFactors.mp (mem_erase.mp (sub hx)).2).2.1
      have le := (pr x (sub hx)).2.2
      exact ⟨hd,by omega,Or.inl (le.trans yl)⟩
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨nq,pq⟩ := mem_erase.mp (sub hq)
      have cop := (Nat.coprime_primes pp (Nat.prime_of_mem_primeFactors pq)).mpr nq.symm
      have hd := cop.mul_dvd_of_dvd_of_dvd (Nat.mem_primeFactors.mp pT).2.1
        (Nat.mem_primeFactors.mp pq).2.1
      exact ⟨hd,(Nat.mul_le_mul pu.le (pr q (sub hq)).2.2.le).trans (by ring_nf; exact le_rfl),
        Or.inr (dvd_mul_right _ _)⟩
  refine ⟨_,fun x hx => Nat.mem_properDivisors.mpr ⟨(all x hx).1,(all x hx).2.1.trans_lt ys⟩,
    _,_,?_,?_,w',fun x h => (all x h).2⟩
  · linarith only [Nat.mul_le_mul (show 1+p ≤ 2*Y by omega) hl]
  · linarith only [Nat.mul_le_mul pl wide,Nat.zero_le W]

/-- Every sufficiently dense dyadic prime band yields a central proper-divisor interval. -/
theorem local_seed :
  ∀ Y T : ℕ, 2^20 ≤ Y → 0 < T →
    (∀ p ∈ T.primeFactors, Y ≤ p ∧ p < 2*Y) →
    512*Y^2 ≤ T.primeFactors.card^3 →
    ∃ L W : ℕ, 1000*L ≤ T ∧ (∑ d ∈ T.divisors,d) = T + 2*L + W ∧
      4*Y^2 ≤ W ∧ T ≤ Y*W ∧
      ∀ z ≤ W, ∃ s ⊆ T.properDivisors, ∑ d ∈ s,d = L+z := by
  intro Y T hy tp bounds mass
  obtain ⟨ct,cu,hh⟩ := product_base hy tp bounds mass
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < T.primeFactors.card by omega)
  obtain ⟨S,sub,L,W,low,wide,hit,used⟩ := doubled hy hp bounds rfl cu hh mass
  let K := T.primeFactors.card/4
  have kp : 0 < K := by dsimp [K];omega
  have cap : 4*K ≤ T.primeFactors.card := by dsimp [K];omega
  have dense : 16*Y ≤ K^2 := by
    have h₂ : 512*Y ≤ T.primeFactors.card^2 := by
      apply le_of_mul_le_mul_right _ (by omega : 0 < T.primeFactors.card)
      linarith only [mass,Nat.mul_le_mul_left Y cu]
    have cmp : T.primeFactors.card ≤ 5*K := by dsimp [K];omega
    linarith only [h₂,Nat.pow_le_pow_left cmp 2,Nat.zero_le Y]
  have result := absorb (by omega : 0 < Y) dense hit wide (T.properDivisors \ S)
    disjoint_sdiff (fun u hu => earlier hy tp bounds cap kp hp used u (mem_sdiff.mp hu).1)
  rw [union_sdiff_of_subset sub] at result
  let V := W+∑ u ∈ T.properDivisors \ S,u
  obtain ⟨hlo,wh⟩ := width_of_loss hy tp bounds ct hh low result.1
  refine ⟨L,V,hlo,?_,wide.trans (Nat.le_add_right _ _),wh,result.2⟩
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,result.1]
  dsimp [V]
  omega

/-- The repeated-prime branch with bounded least prime. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ Squarefree n → Odd n → IsAbundant n →
    (∀ d ∈ n.properDivisors, ¬ IsAbundant d) → n.minFac < 2^20 →
    ∃ s ⊆ n.divisors, ∑ d ∈ s,d = (n+1)/2

/-- The large-least-prime branch with at least one strict square jump. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ Squarefree n → Odd n → IsAbundant n →
    (∀ d ∈ n.properDivisors, ¬ IsAbundant d) → 2^20 ≤ n.minFac →
    (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p^2 < q ∧
       ∀ r ∈ n.primeFactors, r ≤ p ∨ q ≤ r) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s,d = (n+1)/2

/-- A large-prime cofactor can be joined first, and then a small-prime
cofactor, when the latter's reciprocal mass is at most two fifths. -/
theorem both_sides {T A F Y L W : ℕ} (hY : 2^20 ≤ Y)
    (ht : 1 < T) (ha : 0 < A) (hf : 0 < F) (hc : T.Coprime A)
    (hc' : (T*A).Coprime F) (hb : IsAbundant (T*A*F))
    (prim : ∀ d ∈ (T*A*F).properDivisors, ¬ IsAbundant d)
    (hs : 3*(∑ d ∈ F.divisors,d) ≤ 5*F)
    (high : ∀ p ∈ A.primeFactors, 2*Y ≤ p)
    (low : ∀ p ∈ F.primeFactors, 2^20 ≤ p ∧ p < Y)
    (pred : ∀ d ∈ A.divisors, 1 < d → ∃ e ∈ A.divisors, e < d ∧ d ≤ W*e)
    (cal : 1000*L ≤ T)
    (eq : (∑ d ∈ T.divisors,d) = T + 2*L + W)
    (hw : 4*Y^2 ≤ W) (htw : T ≤ Y*W)
    (seed : ∀ z ≤ W, ∃ s ⊆ T.properDivisors, ∑ d ∈ s,d = L+z) :
    ∃ s ⊆ (T*A*F).divisors, ∑ d ∈ s,d = (T*A*F+1)/2 := by
  have hT : 0 < T := by omega
  obtain ⟨V,hv,eq',seed'⟩ := rectangle hT ha hc eq seed pred
    (top_limit ha htw (fun p hp => by have := high p hp; omega))
  have small : (∑ d ∈ A.divisors,d) ≤ 2*A := by
    have hp : A ∈ (T*A*F).properDivisors := Nat.mem_properDivisors.mpr
      ⟨(dvd_mul_left A T).trans (dvd_mul_right ..),
       (lt_mul_of_one_lt_left ha ht).trans_le (Nat.le_mul_of_pos_right _ hf)⟩
    have nh : ¬ A.Abundant := prim A hp
    exact le_of_not_gt (fun ha' => nh (Nat.abundant_iff_sum_divisors.mpr ha'))
  have loss : 1000*(L*(∑ d ∈ A.divisors,d)) ≤ 2*(T*A) := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul cal small).trans (by ring_nf; exact le_rfl)
  have ab := Nat.abundant_iff_sum_divisors.mp (show (T*A*F).Abundant from hb)
  have mass : 6*(T*A) < 5*(∑ d ∈ (T*A).divisors,d) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le F)
    rw [ds_mul hc'] at ab
    linarith only [Nat.mul_le_mul_left (∑ d ∈ (T*A).divisors,d) hs,ab]
  have top : T*A ≤ 20*V := by omega
  have big : Y ≤ V := by nlinarith only [show 1 ≤ Y by omega,hw,hv]
  obtain ⟨U,_,eq'',seed''⟩ := rectangle (Nat.mul_pos hT ha) hf hc' eq' seed'
    (fun _ => small_predecessor (fun p hp => ((low p hp).2.le.trans big)))
    (top_limit hf top (fun p hp => by have := (low p hp).1; omega))
  have loss' : 1000*(L*(∑ d ∈ A.divisors,d)*(∑ d ∈ F.divisors,d)) ≤ 4*(T*A*F) := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul loss (show (∑ d ∈ F.divisors,d) ≤ 2*F by omega)).trans
      (by ring_nf; exact le_rfl)
  let ℓ := L*(∑ d ∈ A.divisors,d)*(∑ d ∈ F.divisors,d)
  obtain ⟨s,hs',es⟩ := seed'' ((T*A*F+1)/2-ℓ) (by dsimp [ℓ];omega)
  exact ⟨s,hs'.trans Nat.properDivisors_subset_divisors,by dsimp [ℓ] at es;omega⟩

theorem square_steps {n : ℕ} (hn : 0 < n)
    (hb : IsAbundant n) (prim : ∀ d ∈ n.properDivisors, ¬ IsAbundant d)
    (hm : 2^20 ≤ n.minFac)
    (chain : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
      (∀ r ∈ n.primeFactors, r ≤ p ∨ q ≤ r) → q ≤ p^2) :
    ∃ s ⊆ n.divisors, ∑ d ∈ s,d = (n+1)/2 := by
  obtain ⟨Y,hY,thick,hs⟩ := first_block hn hb hm
  obtain ⟨B,F,en,hB,hF,hBF,esB,esF⟩ := split_at hn Y
  obtain ⟨A,T,eB,hA,hT,hAT,esA,esT⟩ := split_at hB (2*Y)
  have eA : A.primeFactors = n.primeFactors.filter (2*Y ≤ ·) := by
    rw [esA,esB]
    ext p
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  have eT : T.primeFactors = n.primeFactors.filter (fun p => Y ≤ p ∧ p < 2*Y) := by
    rw [esT,esB]
    ext p
    simp only [mem_filter,and_assoc]
  rw [← eT] at thick
  have hband : ∀ p ∈ T.primeFactors, Y ≤ p ∧ p < 2*Y := by
    rw [eT]
    exact fun _ h => (mem_filter.mp h).2
  obtain ⟨L,W,cal,eq,hw,htw,seed⟩ := local_seed Y T hY hT hband thick
  have ne : T.primeFactors.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty] at thick
    have hp : 0 < 512*Y^2 := by
      have : 0 < Y := by omega
      positivity
    omega
  obtain ⟨p,hp⟩ := ne
  have ht : 1 < T := (Nat.prime_of_mem_primeFactors hp).one_lt.trans_le
    (Nat.le_of_dvd hT (Nat.mem_primeFactors.mp hp).2.1)
  have base : ∃ p ∈ n.primeFactors, p < 2*Y := by
    exact ⟨p,(mem_filter.mp (eT ▸ hp)).1,(hband p hp).2⟩
  have pred := high_predecessor (by omega : 0 < Y) base eA hw chain
  have high : ∀ p ∈ A.primeFactors, 2*Y ≤ p := by
    rw [eA]; exact fun _ h => (mem_filter.mp h).2
  have low : ∀ p ∈ F.primeFactors, 2^20 ≤ p ∧ p < Y := by
    rw [esF]
    intro p hp
    have h := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact ⟨hm.trans (Nat.minFac_le_of_dvd h.1.two_le h.2.1),(mem_filter.mp hp).2⟩
  have sparse := sparse_sigma hF.ne' (by rw [esF];exact hs)
  rw [mul_comm A T] at eB
  rw [en,eB] at hb prim ⊢
  rw [eB] at hBF
  exact both_sides hY ht hA hF hAT.symm hBF hb prim sparse high low pred cal eq hw htw seed

theorem main : H1 → H2 → OMA.R_mo_516513_R1.H1 := by
  intro small jumps n repeated odd abundant primitive
  rcases lt_or_ge n.minFac (2^20) with hm|hm
  · exact small n repeated odd abundant primitive hm
  by_cases h : ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p^2 < q ∧
      ∀ r ∈ n.primeFactors, r ≤ p ∨ q ≤ r
  · exact jumps n repeated odd abundant primitive hm h
  refine square_steps (by obtain ⟨k,rfl⟩ := odd; omega) abundant primitive hm ?_
  intro p hp q hq adjacent
  exact le_of_not_gt fun large => h ⟨p,hp,q,hq,large,adjacent⟩
end OMA.R_mo_516513_R1_H1_R1
