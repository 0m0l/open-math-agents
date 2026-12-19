import OMAReductions.R_oeis_a362855_R1

/-!
In A362855 the primes that have divided any term so far are precisely the
primes of the last two terms. They form an initial segment of the primes.
Every prime p is introduced by index p * (product of primes < p) + 3:
while p is absent the controller divides that product and its unused
multiple k*p bounds the next selection. Novelty gives the finite bound.

Write a selection after x,y as z=k*d, where k=kOf x y. Every unintroduced
prime bounds d. The next controller divides p exactly when kOf y p divides d:
the latter product contains just the distinct prime factors of y other than p.
This gives a finite test even when the terms themselves are large.

H1 seeks the first successful test after p debuts inside a composite.
A prime debuting alone supplies its own test. H2 seeks a second success
after a new prime has entered. Together these force every multiple of p
to occur. Conversely surjectivity implies both steps, by applying the
test at arbitrarily late powers of p.
-/

namespace OMA.R_oeis_a362855_R1_H2_R1
open OMA.S_oeis_a362855

lemma controller_pos (x y : ℕ) : 0 < kOf x y := by
  unfold kOf
  exact Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos

lemma controller_dvd_iff {x y m : ℕ} (hm : m ≠ 0) :
    kOf x y ∣ m ↔ ∀ p ∈ x.primeFactors, ¬ p ∣ y → p ∣ m := by
  constructor
  · intro hd p hp hy
    have hmem : p ∈ (x.primeFactors.filter fun z => ¬ z ∣ y) := Finset.mem_filter.mpr ⟨hp,hy⟩
    exact (Finset.dvd_prod_of_mem id hmem).trans hd
  · intro h
    have hs : (x.primeFactors.filter fun p => ¬ p ∣ y) ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hx).1,h p hx hy,hm⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd m)

lemma le_sum_of_entry {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · exact (ih h).trans (by simp)

lemma selection (L : List ℕ) :
    0 < next L ∧ next L ∉ L ∧
      kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) ∣ next L := by
  let k := kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0)
  have hk : 0 < k := controller_pos _ _
  have hb : L.sum < k*(L.sum+1) := by
    have := Nat.mul_le_mul_right (L.sum+1) (show 1 ≤ k from hk)
    simpa using (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simpa using this : L.sum+1 ≤ k*(L.sum+1)))
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ k ∣ m})
  exact ⟨k*(L.sum+1),by omega,fun hn => hb.not_ge (le_sum_of_entry hn),dvd_mul_right k _⟩

lemma size_tab (n : ℕ) : (tab n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma tab_stable {u v i : ℕ} (huv : u ≤ v) (hi : i < (tab u).length) :
    (tab v).getD i 0 = (tab u).getD i 0 := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v hv ih =>
    rw [tab, List.getD_append, ih]
    rw [size_tab] at *
    omega

lemma value_tab {n i : ℕ} (hi : i < n+3) : (tab n).getD i 0 = a (i+1) := by
  change _ = (tab (i+1)).getD i 0
  rcases le_total n (i+1) with h|h
  · exact (tab_stable h (by simpa [size_tab] using hi)).symm
  · exact tab_stable h (by rw [size_tab]; omega)

lemma history_iff {v n : ℕ} :
    v ∈ tab n ↔ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i = v := by
  constructor
  · intro hv
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hv
    have hj' := hj
    rw [size_tab] at hj'
    exact ⟨j+1,by omega,by omega,(value_tab hj').symm.trans ((List.getD_eq_getElem _ 0 hj).trans he)⟩
  · rintro ⟨i,hi,hj,he⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hj' : j < n+3 := by omega
    have hj'' : j < (tab n).length := by rwa [size_tab]
    rw [← he, ← value_tab hj', List.getD_eq_getElem _ 0 hj'']
    exact List.getElem_mem _

lemma next_eq_term (n : ℕ) : next (tab n) = a (n+4) := by
  have he := value_tab (n := n+1) (i := n+3) (by omega)
  rw [tab, List.getD_append_right, size_tab, Nat.sub_self] at he
  · exact he
  · rw [size_tab]

lemma selected (n : ℕ) :
    0 < a (n+4) ∧ a (n+4) ∉ tab n ∧ kOf (a (n+2)) (a (n+3)) ∣ a (n+4) := by
  have h := selection (tab n)
  rw [next_eq_term, size_tab, show n+3-2=n+1 by omega, show n+3-1=n+2 by omega,
    value_tab (show n+1<n+3 by omega), value_tab (show n+2<n+3 by omega)] at h
  exact h

lemma eligible {n m : ℕ} (hm : 0 < m) (hnew : m ∉ tab n)
    (hdiv : kOf (a (n+2)) (a (n+3)) ∣ m) : a (n+4) ≤ m := by
  rw [← next_eq_term]
  apply Nat.sInf_le
  refine ⟨hm,hnew,?_⟩
  rw [size_tab, show n+3-2=n+1 by omega, show n+3-1=n+2 by omega,
    value_tab (show n+1<n+3 by omega), value_tab (show n+2<n+3 by omega)]
  exact hdiv

lemma seed_one : a 1 = 1 := (value_tab (n:=0) (i:=0) (by decide)).symm
lemma seed_two : a 2 = 2 := (value_tab (n:=0) (i:=1) (by decide)).symm
lemma seed_three : a 3 = 3 := (value_tab (n:=0) (i:=2) (by decide)).symm

lemma positive {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  by_cases h : 4 ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h
    exact (selected j).1
  · interval_cases i <;> simp [seed_one, seed_two, seed_three]

lemma future_distinct : Function.Injective (fun n => a (n+4)) := by
  have hd {i j : ℕ} (h : i<j) : a (i+4) ≠ a (j+4) := by
    intro he
    exact (selected j).2.1 (history_iff.mpr ⟨i+4,by omega,by omega,he⟩)
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (hd h he).elim
  · exact h
  · exact (hd h he.symm).elim

lemma escape (m : ℕ) : ∃ N, ∀ n ≥ N, m < a (n+4) :=
  Filter.eventually_atTop.mp (future_distinct.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop m))

lemma earlier_mem {n j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ n+3) : a j ∈ tab n :=
  history_iff.mpr ⟨j,hj,hj',rfl⟩

lemma history_mono {u v x : ℕ} (huv : u ≤ v) (hx : x ∈ tab u) : x ∈ tab v := by
  obtain ⟨i,hi,hb,he⟩ := history_iff.mp hx
  exact history_iff.mpr ⟨i,hi,by omega,he⟩

lemma controller_dvd_left {x y : ℕ} (hx : 0 < x) : kOf x y ∣ x :=
  (controller_dvd_iff hx.ne').mpr fun _ hp _ => (Nat.mem_primeFactors.mp hp).2.1

lemma pair_support {n p : ℕ} (hp : p.Prime) :
    (∃ x ∈ tab n, p ∣ x) ↔ p ∣ a (n+2) ∨ p ∣ a (n+3) := by
  induction n with
  | zero =>
    simp only [tab, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨x,rfl|rfl|rfl,hd⟩
      · exact (hp.not_dvd_one hd).elim
      · exact Or.inl hd
      · exact Or.inr hd
    · rintro (h|h)
      · exact ⟨2,Or.inr (Or.inl rfl),h⟩
      · exact ⟨3,Or.inr (Or.inr rfl),h⟩
  | succ n ih =>
    constructor
    · rintro ⟨x,hx,hd⟩
      rw [tab, List.mem_append, List.mem_singleton, next_eq_term] at hx
      rcases hx with hx|rfl
      · rcases ih.mp ⟨x,hx,hd⟩ with h|h
        · by_cases hy : p ∣ a (n+3)
          · exact Or.inl hy
          · have hm := Nat.mem_primeFactors.mpr ⟨hp,h,(positive (i:=n+2) (by omega)).ne'⟩
            exact Or.inr ((controller_dvd_iff (selected n).1.ne').mp (selected n).2.2 p hm hy)
        · exact Or.inl h
      · exact Or.inr hd
    · rintro (h|h)
      · exact ⟨_,earlier_mem (by omega) (by omega),h⟩
      · exact ⟨_,earlier_mem (by omega) (by omega),h⟩

lemma debut {n p : ℕ} (hp : p.Prime) (fresh : ∀ x ∈ tab n, ¬ p ∣ x) (hd : p ∣ a (n+4)) :
    a (n+4) = kOf (a (n+2)) (a (n+3)) * p ∧
      ∀ d, 0 < d → d < p → kOf (a (n+2)) (a (n+3))*d ∈ tab n := by
  let k := kOf (a (n+2)) (a (n+3))
  have hk : 0 < k := controller_pos _ _
  have free : k*p ∉ tab n := fun h => fresh _ h (dvd_mul_left p k)
  have ub' : a (n+4) ≤ k*p :=
    eligible (Nat.mul_pos hk hp.pos) free (dvd_mul_right k p)
  obtain ⟨b, hb⟩ := (selected n).2.2
  change a (n+4) = k*b at hb
  have hpk : ¬p ∣ k := fun h => fresh _ (earlier_mem (j:=n+2) (by omega) (by omega))
    (h.trans (controller_dvd_left (positive (by omega))))
  have hpb : p ∣ b := (hp.dvd_mul.mp (hb ▸ hd)).resolve_left hpk
  have hbpos : 0 < b := by
    by_contra! hh
    have : b = 0 := by omega
    have := (selected n).1
    simp_all
  have hb1 := Nat.le_of_dvd hbpos hpb
  have hb2 : b ≤ p := Nat.le_of_mul_le_mul_left (hb ▸ ub') hk
  have he : a (n+4) = k*p := by rwa [show b=p by omega] at hb
  refine ⟨he,fun d hdp hlt => ?_⟩
  by_contra hnew
  have hh := eligible (Nat.mul_pos hk hdp) hnew (dvd_mul_right k d)
  exact (Nat.mul_lt_mul_of_pos_left hlt hk).not_ge (he ▸ hh)

lemma ordered_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (n : ℕ) :
    (∃ x ∈ tab n, q ∣ x) → ∃ x ∈ tab n, p ∣ x := by
  induction n with
  | zero =>
    rintro ⟨x,hx,hd⟩
    have hxpos : 0 < x := by simp [tab] at hx; rcases hx with rfl|rfl|rfl <;> decide
    have hxb : x ≤ 3 := by simp [tab] at hx; rcases hx with rfl|rfl|rfl <;> decide
    have := Nat.le_of_dvd hxpos hd
    have := hp.two_le
    have he : p=2 := by omega
    exact ⟨2,by simp [tab],by rw [he]⟩
  | succ n ih =>
    rintro ⟨x,hx,hd⟩
    by_cases old : ∃ z ∈ tab n, q ∣ z
    · obtain ⟨z,hz,hh⟩ := ih old
      exact ⟨z,history_mono (by omega) hz,hh⟩
    push Not at old
    rw [tab,List.mem_append,List.mem_singleton,next_eq_term] at hx
    rcases hx with hx|rfl
    · exact (old _ hx hd).elim
    · have hs := (debut hq old hd).2 p hp.pos hlt
      exact ⟨_,history_mono (by omega) hs,dvd_mul_left p _⟩

lemma factor_by {p : ℕ} (hp : p.Prime) :
    ∃ x ∈ tab (p * ((Finset.range p).filter Nat.Prime).prod id), p ∣ x := by
  classical
  let R := ((Finset.range p).filter Nat.Prime).prod id
  let B := p*R
  have hR : 0 < R := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  by_contra! hmiss
  have bound (n : ℕ) (hn : n ≤ B) : a (n+4) ≤ B := by
    let k := kOf (a (n+2)) (a (n+3))
    have habs : ∀ x ∈ tab n, ¬ p ∣ x := fun x hx => hmiss x (history_mono hn hx)
    have hk : k ∣ R := by
      apply (controller_dvd_iff hR.ne').mpr
      intro q hq _
      have hqp := (Nat.mem_primeFactors.mp hq).1
      have hqv := (Nat.mem_primeFactors.mp hq).2.1
      have hx : a (n+2) ∈ tab n := earlier_mem (by omega) (by omega)
      have hlt : q < p := by
        rcases lt_trichotomy q p with hh|rfl|hh
        · exact hh
        · exact (habs _ hx hqv).elim
        · obtain ⟨v,hv,hpv⟩ := ordered_factors hp hqp hh n ⟨_,hx,hqv⟩
          exact (habs _ hv hpv).elim
      exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hqp⟩)
    have free : k*p ∉ tab n := fun hn => habs _ hn (dvd_mul_left p k)
    have ub := eligible (Nat.mul_pos (controller_pos (a (n+2)) (a (n+3))) hp.pos) free (dvd_mul_right k p)
    exact ub.trans (by simpa [B,Nat.mul_comm] using Nat.mul_le_mul_right p (Nat.le_of_dvd hR hk))
  let f : Fin (B+1) → Fin B := fun i => ⟨a (i.val+4)-1,by
    have := bound i.val (by omega)
    have := (selected i.val).1
    omega⟩
  have hin : Function.Injective f := by
    intro i j he
    have hv := congrArg Fin.val he
    change a (i.val+4)-1 = a (j.val+4)-1 at hv
    have := (selected i.val).1
    have := (selected j.val).1
    have ht : a (i.val+4) = a (j.val+4) := by omega
    exact Fin.ext (future_distinct ht)
  have hh := Fintype.card_le_of_injective f hin
  simp at hh

lemma controller_factors (x y : ℕ) :
    (kOf x y).primeFactors = x.primeFactors.filter fun q => ¬ q ∣ y :=
  Nat.primeFactors_prod fun _ hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1

lemma cofactor_test {x y z p d : ℕ} (hp : 0 < p) (hd : 0 < d)
    (he : z = kOf x y*d) :
    kOf y z ∣ p ↔ kOf y p ∣ d := by
  rw [controller_dvd_iff hp.ne',controller_dvd_iff hd.ne']
  have cancel {q : ℕ} (hq : q ∈ y.primeFactors) : q ∣ z ↔ q ∣ d := by
    obtain ⟨hq',hy,_⟩ := Nat.mem_primeFactors.mp hq
    have hnot : ¬q ∣ kOf x y := by
      intro h
      have hm := Nat.mem_primeFactors.mpr ⟨hq',h,(controller_pos _ _).ne'⟩
      rw [controller_factors] at hm
      exact (Finset.mem_filter.mp hm).2 hy
    rw [he,hq'.dvd_mul]
    simp [hnot]
  constructor
  · intro h q hq hqp
    by_contra hqd
    exact hqp (h q hq (fun hz => hqd ((cancel hq).mp hz)))
  · intro h q hq hqz
    by_contra hqp
    exact hqz ((cancel hq).mpr (h q hq hqp))

lemma multiplier_spec (n : ℕ) :
    let k := kOf (a (n+2)) (a (n+3))
    let d := a (n+4)/k
    0 < d ∧ a (n+4) = k*d ∧
      ∀ q, q.Prime → (∀ v ∈ tab n, ¬ q ∣ v) → d ≤ q := by
  dsimp only
  let k := kOf (a (n+2)) (a (n+3))
  have hk : 0 < k := controller_pos _ _
  obtain ⟨d,he⟩ := (selected n).2.2
  change a (n+4) = k*d at he
  have he' : a (n+4)/k = d := by rw [he,Nat.mul_div_cancel_left _ hk]
  change 0 < a (n+4)/k ∧ a (n+4) = k*(a (n+4)/k) ∧ _
  rw [he']
  refine ⟨?_,he,fun q hq fresh => ?_⟩
  · by_contra! h
    have : d=0 := by omega
    have := (selected n).1
    simp_all
  · have free : k*q ∉ tab n := fun h => fresh _ h (dvd_mul_left q k)
    have hb := eligible (Nat.mul_pos hk hq.pos) free (dvd_mul_right k q)
    exact Nat.le_of_mul_le_mul_left (he ▸ hb) hk

lemma step_test {n p : ℕ} (hp : 0 < p) :
    kOf (a (n+3)) (a (n+4)) ∣ p ↔
      kOf (a (n+3)) p ∣ a (n+4)/kOf (a (n+2)) (a (n+3)) :=
  cofactor_test hp (multiplier_spec n).1 (multiplier_spec n).2.1

lemma impossible_large {n p q : ℕ} (hq : q.Prime) (fresh : ∀ v ∈ tab n, ¬ q ∣ v)
    (large : q < kOf (a (n+3)) p) :
    ¬ kOf (a (n+3)) p ∣ a (n+4)/kOf (a (n+2)) (a (n+3)) := by
  intro hd
  exact large.not_ge ((Nat.le_of_dvd (multiplier_spec n).1 hd).trans ((multiplier_spec n).2.2 q hq fresh))

lemma fourth : a 4 = 4 := by
  have h := selected 0
  have hl : a 4 ≤ 4 := eligible (n:=0) (by decide) (by decide) (by
    change kOf (a 2) (a 3) ∣ 4
    rw [seed_two,seed_three]
    exact (controller_dvd_left (by decide : 0 < 2)).trans (by decide : 2 ∣ 4))
  change 0 < a 4 ∧ a 4 ∉ [1,2,3] ∧ _ at h
  simp only [List.mem_cons,not_or] at h
  omega

lemma fresh_prime (n : ℕ) : ∃ q, q.Prime ∧ ∀ v ∈ tab n, ¬ q ∣ v := by
  obtain ⟨q,hb,hq⟩ := Nat.exists_infinite_primes ((tab n).sum+1)
  refine ⟨q,hq,fun v hv hqv => ?_⟩
  obtain ⟨i,hi,_,he⟩ := history_iff.mp hv
  have h := (Nat.le_of_dvd (he ▸ positive hi) hqv).trans (le_sum_of_entry hv)
  omega

lemma power_controller (p e : ℕ) : kOf (p^e) p = 1 := by
  apply Nat.dvd_one.mp
  apply (controller_dvd_iff (by decide : (1:ℕ) ≠ 0)).mpr
  intro q hq hqp
  obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
  exact (hqp (hq'.dvd_of_dvd_pow hd)).elim

/-- At the first occurrence of p as a factor of a composite, find a later
selection whose multiplier contains all prime factors of its predecessor other than p. -/
def H1 : Prop := ∀ n p, p.Prime →
  (∀ v ∈ tab n, ¬ p ∣ v) → p ∣ a (n+4) → 1 < kOf (a (n+2)) (a (n+3)) →
  ∃ j ≥ n, kOf (a (j+3)) p ∣ a (j+4) / kOf (a (j+2)) (a (j+3))

/-- Once this divisibility holds for a previously introduced prime, it holds
again after the set of introduced prime factors has strictly increased. -/
def H2 : Prop := ∀ p j, p.Prime → (∃ v ∈ tab (j+1), p ∣ v) →
  kOf (a (j+3)) p ∣ a (j+4) / kOf (a (j+2)) (a (j+3)) →
  ∃ t q, q.Prime ∧ (∀ v ∈ tab (j+1), ¬ q ∣ v) ∧ (∃ v ∈ tab (t+1), q ∣ v) ∧
    kOf (a (t+3)) p ∣ a (t+4) / kOf (a (t+2)) (a (t+3))

lemma first_return (h1 : H1) {p : ℕ} (hp : p.Prime) :
    ∃ j, (∃ v ∈ tab (j+1), p ∣ v) ∧
      kOf (a (j+3)) p ∣ a (j+4)/kOf (a (j+2)) (a (j+3)) := by
  classical
  have hex : ∃ n, ∃ v ∈ tab n, p ∣ v := ⟨_,factor_by hp⟩
  have hmin := Nat.find_spec hex
  cases hidx : Nat.find hex with
  | zero =>
    rw [hidx] at hmin
    obtain ⟨x,hx,hd⟩ := hmin
    have hxpos : 0 < x := by simp [tab] at hx; rcases hx with rfl|rfl|rfl <;> decide
    have hxb : x ≤ 3 := by simp [tab] at hx; rcases hx with rfl|rfl|rfl <;> decide
    have := Nat.le_of_dvd hxpos hd
    have := hp.two_le
    rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
    · refine ⟨1,⟨x,history_mono (by omega) hx,hd⟩,?_⟩
      change kOf (a 4) 2 ∣ _
      rw [fourth,show (4:ℕ)=2^2 by decide,power_controller]
      exact one_dvd _
    · refine ⟨0,⟨x,history_mono (by omega) hx,hd⟩,?_⟩
      change kOf (a 3) 3 ∣ _
      rw [seed_three,show kOf 3 3=1 by simpa using power_controller 3 1]
      exact one_dvd _
  | succ n =>
    rw [hidx] at hmin
    have old : ∀ v ∈ tab n, ¬ p ∣ v := fun v hv hd =>
      Nat.find_min hex (show n < Nat.find hex by omega) ⟨v,hv,hd⟩
    obtain ⟨x,hx,hd⟩ := hmin
    rw [tab,List.mem_append,List.mem_singleton,next_eq_term] at hx
    rcases hx with hx|rfl
    · exact (old _ hx hd).elim
    · have hfactor : ∃ v ∈ tab (n+1), p ∣ v :=
        ⟨a (n+4),earlier_mem (by omega) (by omega),hd⟩
      by_cases comp : 1 < kOf (a (n+2)) (a (n+3))
      · obtain ⟨j,hj,hh⟩ := h1 n p hp old hd comp
        obtain ⟨v,hv,hpv⟩ := hfactor
        exact ⟨j,⟨v,history_mono (by omega) hv,hpv⟩,hh⟩
      · have hk := controller_pos (a (n+2)) (a (n+3))
        have he := (debut hp old hd).1
        rw [show kOf (a (n+2)) (a (n+3))=1 by omega,one_mul] at he
        obtain ⟨v,hv,hpv⟩ := hfactor
        refine ⟨n+1,⟨v,history_mono (by omega) hv,hpv⟩,?_⟩
        change kOf (a (n+4)) p ∣ _
        rw [he,show kOf p p=1 by simpa using power_controller p 1]
        exact one_dvd _

lemma recurring (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ j ≥ N, (∃ v ∈ tab (j+1), p ∣ v) ∧
      kOf (a (j+3)) p ∣ a (j+4)/kOf (a (j+2)) (a (j+3)) := by
  induction N with
  | zero =>
    obtain ⟨j,hs,hh⟩ := first_return h1 hp
    exact ⟨j,Nat.zero_le _,hs,hh⟩
  | succ N ih =>
    obtain ⟨j,hj,hs,hh⟩ := ih
    obtain ⟨t,q,_,fresh,⟨w,hw,hqw⟩,ht⟩ := h2 p j hp hs hh
    have hlt : j < t := by
      by_contra! h
      exact fresh _ (history_mono (by omega) hw) hqw
    obtain ⟨v,hv,hpv⟩ := hs
    exact ⟨t,by omega,⟨v,history_mono (by omega) hv,hpv⟩,ht⟩

/-- Surjectivity forces arbitrarily late successful multiplier tests for each p,
since sufficiently large powers of p exceed the entire current table. -/
lemma necessary_returns (surj : OMA.R_oeis_a362855_R1.H2) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ j ≥ N, kOf (a (j+3)) p ∣ a (j+4)/kOf (a (j+2)) (a (j+3)) := by
  let e := (tab N).sum+1
  have large : (tab N).sum < p^e := by
    have h1 := Nat.lt_two_pow_self (n:=e)
    have h2 := Nat.pow_le_pow_left hp.two_le e
    exact (Nat.lt_succ_self _).trans (h1.trans_le h2)
  obtain ⟨i,hi,he⟩ := surj (p^e) (Nat.pow_pos hp.pos)
  have hidx : N+3 < i := by
    by_contra! h
    exact large.not_ge (le_sum_of_entry (history_iff.mpr ⟨i,hi,h,he⟩))
  let j := i-3
  have hj : j+3=i := by dsimp [j]; omega
  refine ⟨j,by dsimp [j]; omega,?_⟩
  rw [hj,he,power_controller]
  exact one_dvd _

lemma necessary_steps (surj : OMA.R_oeis_a362855_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n p hp _ _ _
    exact necessary_returns surj hp n
  · intro p j hp _ _
    obtain ⟨q,hq,fresh⟩ := fresh_prime (j+1)
    obtain ⟨v,hv,hqv⟩ := factor_by hq
    obtain ⟨t,ht,hh⟩ := necessary_returns surj hp (q*((Finset.range q).filter Nat.Prime).prod id)
    exact ⟨t,q,hq,fresh,⟨v,history_mono (by omega) hv,hqv⟩,hh⟩

theorem main : H1 → H2 → OMA.R_oeis_a362855_R1.H2 := by
  intro h1 h2 m hm
  by_cases hm1 : m=1
  · exact ⟨1,by decide,seed_one.trans hm1.symm⟩
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨N,hN⟩ := escape m
  obtain ⟨j,hj,_,hit⟩ := recurring h1 h2 hp N
  by_cases used : m ∈ tab (j+1)
  · obtain ⟨i,hi,_,he⟩ := history_iff.mp used
    exact ⟨i,hi,he⟩
  · have hd := ((step_test hp.pos).mpr hit).trans hpm
    have hb := eligible (n:=j+1) hm used hd
    exact ((hN (j+1) (by omega)).not_ge hb).elim

end OMA.R_oeis_a362855_R1_H2_R1
