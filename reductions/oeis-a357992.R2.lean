import OMAStatements.S_oeis_a357992
-- David James Sycamore proposed A357992; Sudharsan Rajendiran registered its statement.
-- Michael De Vlieger computed terms. Survexman (#154717) observed how recurrent prime losses imply surjectivity.
-- This alternative reduction proves surjectivity outright and splits prime order at first appearances as divisors.
/-! A357992 is David James Sycamore's sequence, formalized by Sudharsan
Rajendiran. The earlier reduction #154717 also uses the distinction between
the fresh-prime case and radical fallback. -/
namespace Lag357992
open OMA.S_oeis_a357992
open scoped Classical

variable {a : ℕ → ℕ}

theorem pos_term (h : IsSeq a) (i : ℕ) : 0 < a i := by
  by_cases hi : 3 ≤ i
  · obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
    exact (h.2.2.2 k).1.1
  · interval_cases i <;> simp [h.1,h.2.1,h.2.2.1]

theorem earlier_ne (h : IsSeq a) {i j : ℕ} (lt : i < j) : a i ≠ a j := by
  by_cases hj : 3 ≤ j
  · obtain ⟨k,rfl⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
    exact (h.2.2.2 k).1.2.1 i (by omega)
  · interval_cases j <;> interval_cases i <;> simp_all [h.1,h.2.1,h.2.2.1]

theorem seq_injective (h : IsSeq a) : Function.Injective a := by
  intro i j e
  rcases lt_trichotomy i j with lt|eq|lt
  · exact False.elim (earlier_ne h lt e)
  · exact eq
  · exact False.elim (earlier_ne h lt e.symm)

theorem one_lt_term (h : IsSeq a) {i : ℕ} (hi : 0 < i) : 1 < a i := by
  have p := pos_term h i
  have ne := earlier_ne h hi
  rw [h.1] at ne
  omega

theorem eventually_above (h : IsSeq a) (B : ℕ) : ∃ N : ℕ, ∀ i ≥ N, B < a i := by
  have avoids (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, a i ≠ m := by
    by_cases hit : ∃ j, a j = m
    · obtain ⟨j,rfl⟩ := hit
      exact ⟨j+1,fun i hi eq => by have := seq_injective h eq; omega⟩
    · exact ⟨0,fun i _ eq => hit ⟨i,eq⟩⟩
  induction B with
  | zero => exact ⟨0,fun i _ => pos_term h i⟩
  | succ b ih =>
    obtain ⟨N,prev⟩ := ih
    obtain ⟨M,skip⟩ := avoids (b+1)
    exact ⟨max M N,fun i hi => by have := prev i (by omega); have := skip i (by omega); omega⟩

theorem selector_exists (h : IsSeq a) (n : ℕ) :
    ∃ r, 1 < r ∧ Squarefree r ∧ r ∣ a (n+1) ∧ r ∣ a (n+3) ∧
      (r ∈ newPrimes (a (n+1)) (a (n+2)) ∨ (newPrimes (a (n+1)) (a (n+2)) = ∅ ∧ r = rad (a (n+1)))) := by
  have hi := (h.2.2.2 n).1.2.2
  rcases hi with ⟨r,mem,dv⟩|⟨empty,dv⟩
  · have hm := Finset.mem_filter.mp mem
    have pp := Nat.prime_of_mem_primeFactors hm.1
    exact ⟨r,pp.one_lt,pp.squarefree,Nat.dvd_of_mem_primeFactors hm.1,dv,Or.inl mem⟩
  · have hx : 1 < a (n+1) := one_lt_term h (by omega)
    refine ⟨rad (a (n+1)),?_,?_,Nat.prod_primeFactors_dvd _,dv,Or.inr ⟨empty,rfl⟩⟩
    · simpa [rad,← Nat.radical_eq_prod_primeFactors] using Nat.one_lt_radical_iff.mpr hx
    · simpa [rad,← Nat.radical_eq_prod_primeFactors] using
        (UniqueFactorizationMonoid.squarefree_radical (a := a (n+1)))


theorem sel_spec (h : IsSeq a) (n : ℕ) :
    1 < (selector_exists h n).choose ∧ Squarefree ((selector_exists h n).choose) ∧ (selector_exists h n).choose ∣ a (n+1) ∧ (selector_exists h n).choose ∣ a (n+3) ∧
      (((selector_exists h n).choose) ∈ newPrimes (a (n+1)) (a (n+2)) ∨ (newPrimes (a (n+1)) (a (n+2)) = ∅ ∧ ((selector_exists h n).choose) = rad (a (n+1)))) := (selector_exists h n).choose_spec

theorem smaller_seen (h : IsSeq a) {n r v : ℕ}
    (choose : (r ∈ newPrimes (a (n+1)) (a (n+2)) ∨ (newPrimes (a (n+1)) (a (n+2)) = ∅ ∧ r = rad (a (n+1)))))
    (pos : 0 < v) (hd : r ∣ v) (lt : v < a (n+3)) : ∃ k ≤ n+2, a k = v := by
  by_contra! none
  apply (not_le_of_gt lt) ((h.2.2.2 n).2 ?_)
  refine ⟨pos,none,?_⟩
  rcases choose with mem|⟨empty,rfl⟩
  · exact Or.inl ⟨r,mem,hd⟩
  · exact Or.inr ⟨empty,hd⟩

theorem unbounded_prime_factor (h : IsSeq a) (B : ℕ) :
    ∃ p, B < p ∧ p.Prime ∧ ∃ i, p ∣ a i := by
  by_contra! allsmall
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨N,hN⟩ := eventually_above h (primorial B*q)
  obtain ⟨hr,sq,_,dv,leg⟩ := sel_spec h N
  have rb : (selector_exists h N).choose ≤ primorial B := by
    apply Nat.le_of_dvd (primorial_pos _)
    rw [← Nat.prod_primeFactors_of_squarefree sq]
    apply Finset.prod_primes_dvd
    · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      have bd : p ≤ B := by
        by_contra! bad
        exact allsmall p bad pr (N+3) ((Nat.dvd_of_mem_primeFactors hp).trans dv)
      exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pr⟩)
  have lt := lt_of_le_of_lt (Nat.mul_le_mul_right q rb) (hN (N+3) (by omega))
  obtain ⟨j,_,eq⟩ := smaller_seen h leg (Nat.mul_pos (by omega) pq.pos) (dvd_mul_right ..) lt
  exact allsmall q (by omega) pq j (eq ▸ dvd_mul_left q _)

theorem first_factor_form (h : IsSeq a) {n q : ℕ} (hq : q.Prime)
    (fresh : ∀ j ≤ n+2, ¬ q ∣ a j) (div : q ∣ a (n+3)) :
    a (n+3) = (selector_exists h n).choose * q := by
  obtain ⟨hr,_,source,output,leg⟩ := sel_spec h n
  have qr : ¬ q ∣ (selector_exists h n).choose := fun d => fresh (n+1) (by omega) (d.trans source)
  obtain ⟨u,eu⟩ := output
  have qu : q ∣ u := (hq.dvd_mul.mp (eu ▸ div)).resolve_left qr
  have hu : 0 < u := by
    exact Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (pos_term h (n+3)) eu)
  have bd := Nat.le_of_dvd hu qu
  by_contra ne
  have gt : q < u := by by_contra! le; exact ne (eu.trans (congrArg (fun t => (selector_exists h n).choose * t) (by omega)))
  have lt : (selector_exists h n).choose * q < a (n+3) := lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left gt (by omega)) eu.symm
  obtain ⟨j,hj,ej⟩ := smaller_seen h leg (Nat.mul_pos (by omega) hq.pos) (dvd_mul_right ..) lt
  exact fresh j hj (ej ▸ dvd_mul_left q _)

theorem unbounded_multiples (h : IsSeq a) {m : ℕ} (hm : 0 < m) (B : ℕ) :
    ∃ j, B < j ∧ m ∣ a j := by
  let cap := (Finset.range (B+1)).sup a
  let w := m * (cap+1)
  have hw : 0 < w := Nat.mul_pos hm (by omega)
  obtain ⟨q,big,hq,has⟩ := unbounded_prime_factor h (max 3 w)
  let i := Nat.find has
  have div : q ∣ a i := Nat.find_spec has
  have fresh : ∀ j < i, ¬ q ∣ a j := fun j hj => Nat.find_min has hj
  have hi : 3 ≤ i := by
    by_contra! small
    have bound := Nat.le_of_dvd (pos_term h i) div
    have le : a i ≤ 3 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with eq|eq|eq <;>
        simp [eq,h.1,h.2.1,h.2.2.1]
    omega
  obtain ⟨n,en⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
  have fq : ∀ j ≤ n+2, ¬ q ∣ a j := fun j hj => fresh j (by omega)
  have e := first_factor_form h hq fq (en ▸ div)
  obtain ⟨hr,_,_,_,leg⟩ := sel_spec h n
  have lt : (selector_exists h n).choose*w < a (n+3) := lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) e.symm
  obtain ⟨j,_,ej⟩ := smaller_seen h leg (Nat.mul_pos (by omega) hw) (dvd_mul_right ..) lt
  have vbig : cap < (selector_exists h n).choose*w := by
    have hc : cap+1 ≤ w := Nat.le_mul_of_pos_left _ hm
    have hv : w ≤ (selector_exists h n).choose*w := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have jb : B < j := by
    by_contra! small
    have le : a j ≤ cap := Finset.le_sup (f:=a) (Finset.mem_range.mpr (show j < B+1 by omega))
    rw [ej] at le
    omega
  exact ⟨j,jb,ej ▸ dvd_mul_of_dvd_right (dvd_mul_right m _) _⟩

end Lag357992

namespace Lagged.Monotone
open OMA.S_oeis_a357992

private theorem positive {a : ℕ → ℕ} (h : IsSeq a) : ∀ i, 0 < a i
  | 0 => by rw [h.1]; decide
  | 1 => by rw [h.2.1]; decide
  | 2 => by rw [h.2.2.1]; decide
  | n+3 => (h.2.2.2 n).1.1

private theorem no_new {x y : ℕ} (sub : x.primeFactors ⊆ y.primeFactors) :
    newPrimes x y = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p mem
  obtain ⟨hx, hn⟩ := Finset.mem_filter.mp mem
  exact hn (Nat.dvd_of_mem_primeFactors (sub hx))

private theorem fallback {a : ℕ → ℕ} (h : IsSeq a) (n : ℕ)
    (sub : (a (n+1)).primeFactors ⊆ (a (n+2)).primeFactors) :
    rad (a (n+1)) ∣ a (n+3) ∧
    ∀ m, 0 < m → (∀ k ≤ n+2, a k ≠ m) → rad (a (n+1)) ∣ m → a (n+3) ≤ m := by
  have empty := no_new sub
  obtain ⟨hadm,least⟩ := h.2.2.2 n
  refine ⟨?_, fun m hm fresh divides => least ⟨hm,fresh,Or.inr ⟨empty,divides⟩⟩⟩
  rcases hadm.2.2 with ⟨p,mem,_⟩ | ⟨_,dvd⟩
  · simp [empty] at mem
  · exact dvd

/-- Crossing any finite prefix bound supplies a prime larger than every
prime factor of every prior term. -/
private theorem record_factor {a : ℕ → ℕ} (h : IsSeq a)
    (unbounded : ∀ B, ∃ i p, p.Prime ∧ B < p ∧ p ∣ a i) (N : ℕ) :
    ∃ n ≥ N, ∃ q, q.Prime ∧ q ∣ a (n+3) ∧
      ∀ j < n+3, ∀ t, t.Prime → q ≤ t → ¬ t ∣ a j := by
  classical
  let B := (Finset.range (N+3)).sup a
  have ex : ∃ i, ∃ p, p.Prime ∧ B < p ∧ p ∣ a i := unbounded B
  let i := Nat.find ex
  obtain ⟨q,hq,bq,qi⟩ := Nat.find_spec ex
  have hi : N+3 ≤ i := by
    by_contra! small
    have upper : a i ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr small)
    have := Nat.le_of_dvd (positive h i) qi
    omega
  have eq : i-3+3=i := by omega
  refine ⟨i-3,by omega,q,hq,by simpa only [eq] using qi,?_⟩
  rw [eq]
  intro j hj t ht qt td
  exact Nat.find_min ex hj ⟨t,ht,lt_of_lt_of_le bq qt,td⟩

/-- Bertrand's postulate prevents the prime supports of the lagged sequence
from being nested along an entire tail. -/
theorem no_eventually_nested {a : ℕ → ℕ} (h : IsSeq a)
    (unbounded : ∀ B, ∃ i p, p.Prime ∧ B < p ∧ p ∣ a i) :
    ¬ ∃ N, ∀ i ≥ N, (a i).primeFactors ⊆ (a (i+1)).primeFactors := by
  rintro ⟨N, nested⟩
  obtain ⟨n,hn,q,hq,qx,fresh⟩ := record_factor h unbounded N
  let r := rad (a (n+1))
  have rd : r ∣ a (n+1) := Nat.prod_primeFactors_dvd _
  have rp : 0 < r := Nat.pos_of_dvd_of_pos rd (positive h _)
  have qr : ¬ q ∣ r := fun d => fresh (n+1) (by omega) q hq le_rfl (d.trans rd)
  obtain ⟨dx,least⟩ := fallback h n (nested _ (by omega))
  change r ∣ a (n+3) at dx
  obtain ⟨k,k_eq⟩ := dx
  have qk := (hq.dvd_mul.mp (k_eq ▸ qx : q ∣ r*k)).resolve_left qr
  have fresh_rq : ∀ j ≤ n+2, a j ≠ r*q := by
    intro j hj eq
    exact fresh j (by omega) q hq le_rfl (eq ▸ dvd_mul_left _ _)
  have upper := least (r*q) (Nat.mul_pos rp hq.pos) fresh_rq (dvd_mul_right _ _)
  rw [k_eq] at upper
  have kle := Nat.le_of_mul_le_mul_left upper rp
  have kp : 0 < k := by
    by_contra! z
    have := positive h (n+3)
    simp [k_eq,show k=0 by omega] at this
  have qle := Nat.le_of_dvd kp qk
  have xr : a (n+3)=r*q := by rwa [show k=q by omega] at k_eq
  have supp : (a (n+2)).primeFactors = (a (n+1)).primeFactors := by
    apply Finset.Subset.antisymm _ (nested _ (by omega))
    intro p pm
    have pd := Nat.dvd_of_mem_primeFactors (nested (n+2) (by omega) pm)
    have pp := Nat.prime_of_mem_primeFactors pm
    rw [xr] at pd
    rcases pp.dvd_mul.mp pd with pr|pq
    · exact pp.mem_primeFactors (pr.trans rd) (positive h _).ne'
    · have eq := (Nat.prime_dvd_prime_iff_eq pp hq).mp pq
      subst p
      exact False.elim (fresh (n+2) (by omega) q hq le_rfl (Nat.dvd_of_mem_primeFactors pm))
  have radical : rad (a (n+2)) = r := by simp only [r,rad,supp]
  obtain ⟨dy,nextLeast⟩ := fallback h (n+1) (nested _ (by omega))
  rw [show n+1+1=n+2 by omega,radical] at dy nextLeast
  obtain ⟨l,yl⟩ := dy
  have qy := Nat.dvd_of_mem_primeFactors
    (nested (n+3) (by omega) (hq.mem_primeFactors qx (positive h _).ne'))
  have ql := (hq.dvd_mul.mp (yl ▸ qy : q ∣ r*l)).resolve_left qr
  obtain ⟨v,lv⟩ := ql
  have vp : 2 ≤ v := by
    have pos := positive h (n+1+3)
    have diff := (h.2.2.2 (n+1)).1.2.1 (n+3) (by omega)
    by_contra! small
    interval_cases v <;> simp_all
  obtain ⟨t,ht,qt,tle⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have strict : t < 2*q := by
    apply lt_of_le_of_ne tle
    intro eq
    have divides : 2 ∣ t := eq ▸ dvd_mul_right _ _
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp divides
    have := hq.two_le
    omega
  have ft : ∀ j ≤ n+1+2, a j ≠ r*t := by
    intro j hj je
    by_cases jj : j = n+3
    · subst j
      rw [xr] at je
      exact qt.ne (Nat.eq_of_mul_eq_mul_left rp je)
    · exact fresh j (by omega) t ht qt.le (je ▸ dvd_mul_left _ _)
  have bound := nextLeast (r*t) (Nat.mul_pos rp ht.pos) ft (dvd_mul_right _ _)
  rw [yl] at bound
  have small := Nat.le_of_mul_le_mul_left bound rp
  have big := Nat.mul_le_mul_left q vp
  omega

/-- Direct form for the branch predicate used in the registered recurrence. -/
theorem no_eventually_empty {a : ℕ → ℕ} (h : IsSeq a)
    (unbounded : ∀ B, ∃ i p, p.Prime ∧ B < p ∧ p ∣ a i) :
    ¬ ∃ N, ∀ n ≥ N, newPrimes (a (n+1)) (a (n+2)) = ∅ := by
  rintro ⟨N, empty⟩
  apply no_eventually_nested h unbounded
  refine ⟨N+1, ?_⟩
  intro i hi p pm
  have hn := empty (i-1) (by omega)
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at hn
  have pd : p ∣ a (i+1) := by
    by_contra missing
    have mem : p ∈ newPrimes (a i) (a (i+1)) := Finset.mem_filter.mpr ⟨pm,missing⟩
    simpa [hn] using mem
  exact (Nat.prime_of_mem_primeFactors pm).mem_primeFactors pd (positive h _).ne'

end Lagged.Monotone

namespace Lag357992
open OMA.S_oeis_a357992

/-- If all late values are multiples of p, any earlier value coprime to p
in the sense of nondivisibility is bounded by the sum of the finite prefix. -/
theorem nested_of_eventual_dvd {a : ℕ → ℕ} (ha : IsSeq a) {p : ℕ} (hp : p.Prime)
    (allbig : ∀ K : ℕ, ∃ T, ∀ i ≥ T, K < a i)
    (starts : ∃ N : ℕ, ∀ i ≥ N, p ∣ a i) :
    ∃ T : ℕ, ∀ n ≥ T, newPrimes (a (n+1)) (a (n+2)) = ∅ := by
  classical
  obtain ⟨N,hN⟩ := starts
  let B := ∑ j ∈ Finset.range N, a j
  have bounded {i : ℕ} (h : ¬p ∣ a i) : a i ≤ B := by
    have hi : i < N := by by_contra! hn; exact h (hN i hn)
    exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  let u := p*(B+1)+1
  have hu : ¬p ∣ u := by
    intro hd
    have h : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right p (B+1))).mpr hd
    exact hp.not_dvd_one h
  obtain ⟨T,hT⟩ := allbig (B*u)
  refine ⟨max T N, fun n hn => ?_⟩
  by_contra h
  obtain ⟨h0,h1,h2,rule⟩ := ha
  have step := rule n
  obtain ⟨pos, novel, ⟨r,hr,hd⟩ | ⟨empty,_⟩⟩ := step.1
  swap
  · exact h empty
  have hr' := Finset.mem_filter.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hr'.1
  have diff : r ≠ p := by rintro rfl; exact hr'.2 (hN (n+2) (by omega))
  have nd : ¬p ∣ r := fun d => diff ((Nat.prime_dvd_prime_iff_eq hp hrp).mp d).symm
  have le_of_novel {v : ℕ} (hv : 0<v) (dv : r ∣ v) (nv : ∀ i ≤ n+2, a i ≠ v) :
      a (n+3) ≤ v := step.2 ⟨hv,nv,Or.inl ⟨r,hr,dv⟩⟩
  have rb : r ≤ B := by
    by_contra! hlarge
    have hh := le_of_novel hrp.pos (dvd_refl r) (by
      intro i hi e
      have := bounded (i:=i) (by simpa [e] using nd)
      omega)
    have eq := Nat.le_antisymm hh (Nat.le_of_dvd pos hd)
    exact nd (eq ▸ hN (n+3) (by omega))
  have vnd : ¬ p ∣ r*u := fun hdiv => (hp.dvd_mul.mp hdiv).elim nd hu
  have vbig : B < r*u := by
    have hpu := hp.pos
    have ru := Nat.le_mul_of_pos_left u hrp.pos
    dsimp [u] at *
    nlinarith
  have vpos : 0 < r*u := by omega
  have small := le_of_novel vpos (dvd_mul_right r u) (by
    intro i hi e
    have := bounded (i:=i) (by simpa [e] using vnd)
    omega)
  have ub := Nat.mul_le_mul_right u rb
  have lb := hT (n+3) (by omega)
  omega

/-- Recurrent multiples plus failure of recurrent losses forces a divisible tail. -/
theorem drops_of_mixed {a : ℕ → ℕ} {p : ℕ}
    (hits : ∀ N : ℕ, ∃ i ≥ N, p ∣ a i)
    (misses : ¬ ∃ N : ℕ, ∀ i ≥ N, p ∣ a i) :
    ∀ N : ℕ, ∃ i ≥ N, p ∣ a i ∧ ¬p ∣ a (i+1) := by
  intro N
  by_contra! h
  obtain ⟨i,hi,hd⟩ := hits N
  apply misses
  refine ⟨i,fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact hd
  | succ k hk ih => exact h k (by omega) ih
end Lag357992

namespace Lag357992
open OMA.S_oeis_a357992

theorem recurrent {a : ℕ → ℕ} (h : IsSeq a) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ n ≥ N, p ∈ newPrimes (a (n+1)) (a (n+2)) := by
  have mixed : ¬ ∃ M, ∀ i ≥ M, p ∣ a i := by
    intro tail
    apply Lagged.Monotone.no_eventually_empty h _ (nested_of_eventual_dvd h hp (eventually_above h) tail)
    intro B
    obtain ⟨q,bq,hq,i,hd⟩ := unbounded_prime_factor h B
    exact ⟨i,q,hq,bq,hd⟩
  obtain ⟨i,hi,yes,no⟩ := drops_of_mixed (p:=p) (a:=a) (fun M => by
    obtain ⟨j,hj,hd⟩ := unbounded_multiples h hp.pos M
    exact ⟨j,by omega,hd⟩) mixed (N+1)
  refine ⟨i-1,by omega,?_⟩
  rw [show i-1+1 = i by omega, show i-1+2 = i+1 by omega]
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,yes,(pos_term h _).ne'⟩,no⟩
end Lag357992

namespace Lag357992
open OMA.S_oeis_a357992
open scoped Classical

theorem factor_occurs {a : ℕ → ℕ} (h : IsSeq a) {p : ℕ} (hp : p.Prime) : ∃ j, p ∣ a j := by
  obtain ⟨j,_,hd⟩ := unbounded_multiples h hp.pos 0
  exact ⟨j,hd⟩

theorem birth_div {a : ℕ → ℕ} (h : IsSeq a) (p : ℕ) (hp : p.Prime) :
    p ∣ a ((Nat.find (factor_occurs h hp))) := by
  exact Nat.find_spec (p := fun k : ℕ => p ∣ a k) _

theorem birth_le {a : ℕ → ℕ} (h : IsSeq a) {p i : ℕ} (hp : p.Prime)
    (hd : p ∣ a i) : (Nat.find (factor_occurs h hp)) ≤ i := Nat.find_min' _ hd

theorem birth_strict {a : ℕ → ℕ} (h : IsSeq a) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) : (Nat.find (factor_occurs h hp)) < (Nat.find (factor_occurs h hq)) := by
  let j := (Nat.find (factor_occurs h hq))
  have dj : q ∣ a j := birth_div h q hq
  have fresh : ∀ k < j, ¬ q ∣ a k := fun k hk hd => (Nat.not_le_of_lt hk) (birth_le h hq hd)
  by_cases small : j ≤ 2
  · have h2 := hp.two_le
    have bound := Nat.le_of_dvd (pos_term h j) dj
    have j2 : j = 2 := by
      by_contra ne
      rcases (show j = 0 ∨ j = 1 by omega) with he | he <;> simp [he,h.1,h.2.1] at bound <;> omega
    have q3 : q = 3 := by rw [j2,h.2.2.1] at bound; omega
    have p2 : p = 2 := by omega
    have pd : p ∣ a 1 := by rw [p2,h.2.1]
    have := birth_le h hp pd
    change (Nat.find (factor_occurs h hp)) < j
    omega
  obtain ⟨n,en⟩ : ∃ n, j = n+3 := ⟨j-3,by omega⟩
  have eq := first_factor_form h hq (n:=n) (fun k hk => fresh k (by omega)) (en ▸ dj)
  have s := sel_spec h n
  have lt : (selector_exists h n).choose*p < a (n+3) := lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left pq (by have := s.1; omega)) eq.symm
  obtain ⟨k,hk,ek⟩ := smaller_seen h s.2.2.2.2 (Nat.mul_pos (by have := s.1; omega) hp.pos)
    (dvd_mul_right ..) lt
  have bk := birth_le h hp (i:=k) (ek ▸ dvd_mul_left p _)
  change (Nat.find (factor_occurs h hp)) < j
  omega

theorem birth_lag_lower {a : ℕ → ℕ} (h : IsSeq a) {p i : ℕ}
    (hp : p.Prime) (p5 : 5 ≤ p) (e : a i = p) : (Nat.find (factor_occurs h hp)) + 2 ≤ i := by
  have i3 : 3 ≤ i := by
    by_contra! sm
    interval_cases i <;> simp [h.1,h.2.1,h.2.2.1] at e <;> omega
  obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
  have s := sel_spec h n
  have d := (congrArg (fun t => (selector_exists h n).choose ∣ t) e).mp s.2.2.2.1
  have eq := ((Nat.dvd_prime hp).mp d).resolve_left (by have := s.1; omega)
  have b := birth_le h hp (i:=n+1) (eq ▸ s.2.2.1)
  omega


end Lag357992

namespace Lag357992
open OMA.S_oeis_a357992

/-- If the second carrier still contains the newly introduced prime p, its
other factors are old. Thus a prime larger than p cannot enter one place
after p, even when p's incoming selector is composite. -/
theorem no_larger_in_second_carrier {a : ℕ → ℕ} (h : IsSeq a) {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (b : (Nat.find (factor_occurs h hp)) = n+3)
    (shape : a (n+4) = (selector_exists h (n+1)).choose * p) : ¬ q ∣ a (n+4) := by
  intro hd
  rw [shape] at hd
  rcases hq.dvd_mul.mp hd with ds|dp
  · have sd := (sel_spec h (n+1)).2.2.1
    have early := birth_le h hq (ds.trans sd)
    have ord := birth_strict h hp hq pq
    omega
  · exact pq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp dp).symm

/-- A delay of four is harmless if no larger prime was introduced in the
immediately following term. Any such larger prime needs two additional
positions from its own first appearance as a factor. -/
theorem before_larger_of_window {a : ℕ → ℕ} (h : IsSeq a) {p q i j : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (q5 : 5 ≤ q) (ei : a i = p) (ej : a j = q)
    (window : i ≤ (Nat.find (factor_occurs h hp)) + 3 ∨ (i ≤ (Nat.find (factor_occurs h hp)) + 4 ∧ ¬q ∣ a ((Nat.find (factor_occurs h hp)) + 1))) :
    i < j := by
  have ord := birth_strict h hp hq pq
  have lower := birth_lag_lower h hq q5 ej
  have ne : i ≠ j := by rintro rfl; omega
  rcases window with short | ⟨late,absent⟩
  · omega
  · have sep : (Nat.find (factor_occurs h hq)) ≠ (Nat.find (factor_occurs h hp)) + 1 := by
      intro eq
      exact absent (eq ▸ birth_div h q hq)
    omega
end Lag357992

namespace Lag357992
open OMA.S_oeis_a357992

variable {a : ℕ → ℕ}

/-- A fresh prime that disappears immediately is eligible two steps after
its introduction. The only competitors below it come from a prime dividing
the incoming selector and absent from the intervening term. -/
theorem birth_two_or_competitor (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (miss : ¬ p ∣ a (n+4)) :
    a (n+5) = p ∨ (a (n+5) < p ∧ ∃ s, s.Prime ∧ s ∣ (selector_exists h n).choose ∧
      ¬ s ∣ a (n+4) ∧ s ∣ a (n+5) ∧ s ≠ (selector_exists h n).choose) := by
  have birth := first_factor_form h hp fresh div
  have hr := (sel_spec h n).1
  have newp : p ∈ newPrimes (a (n+3)) (a (n+4)) :=
    Finset.mem_filter.mpr ⟨hp.mem_primeFactors div (pos_term h _).ne',miss⟩
  have novel : ∀ k ≤ n+4, a k ≠ p := by
    intro k hk eq
    rcases (show k ≤ n+2 ∨ k=n+3 ∨ k=n+4 by omega) with early|rfl|rfl
    · exact fresh k early (eq ▸ dvd_refl _)
    · have gt : p < (selector_exists h n).choose * p := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr hp.pos
      omega
    · exact miss (eq ▸ dvd_refl _)
  have rule := h.2.2.2 (n+2)
  have upper : a (n+5) ≤ p := rule.2 ⟨hp.pos,novel,Or.inl ⟨p,newp,dvd_refl _⟩⟩
  by_cases eq : a (n+5)=p
  · exact Or.inl eq
  have lt : a (n+5)<p := by omega
  refine Or.inr ⟨lt,?_⟩
  rcases rule.1.2.2 with ⟨s,mem,sv⟩|⟨empty,_⟩
  · obtain ⟨sx,sm⟩ := Finset.mem_filter.mp mem
    have hs := Nat.prime_of_mem_primeFactors sx
    have sb : s ∣ a (n+3) := Nat.dvd_of_mem_primeFactors sx
    rw [birth] at sb
    have sr : s ∣ (selector_exists h n).choose := by
      rcases hs.dvd_mul.mp sb with sr|sp
      · exact sr
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).mp sp
        have lower := Nat.le_of_dvd (pos_term h (n+5)) sv
        omega
    refine ⟨s,hs,sr,sm,sv,?_⟩
    rintro rfl
    have svlt : a (n+5) < a (n+3) := by
      have large : p ≤ (selector_exists h n).choose*p := Nat.le_mul_of_pos_left p (by omega)
      omega
    obtain ⟨k,hk,eq⟩ := smaller_seen h (sel_spec h n).2.2.2.2 (pos_term h _) sv svlt
    exact earlier_ne h (show k < n+5 by omega) eq
  · have e : newPrimes (a (n+3)) (a (n+4)) = ∅ := empty
    simp [e] at newp

theorem prime_selector_birth (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (div : p ∣ a (n+3))
    (prime_sel : ((selector_exists h n).choose).Prime) (miss : ¬ p ∣ a (n+4)) : a (n+5) = p := by
  rcases birth_two_or_competitor h hp fresh div miss with eq|⟨_,s,hs,sr,_,_,ne⟩
  · exact eq
  · exact False.elim (ne ((Nat.prime_dvd_prime_iff_eq hs prime_sel).mp sr))


end Lag357992

namespace Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

private theorem cap_by {n d v : ℕ} (h : IsSeq a)
    (leg : (d ∈ newPrimes (a (n+1)) (a (n+2)) ∨ (newPrimes (a (n+1)) (a (n+2)) = ∅ ∧ d = rad (a (n+1)))))
    (hv : 0 < v) (dv : d ∣ v) (fresh : ∀ i ≤ n+2, a i ≠ v) : a (n+3) ≤ v := by
  by_contra! bad
  obtain ⟨i,hi,he⟩ := smaller_seen h leg hv dv bad
  exact fresh i hi he

private theorem fresh_bound {r p v : ℕ} (hp : p.Prime)
    (rp : ¬ p ∣ r) (rv : r ∣ v) (pv : p ∣ v) (hv : 0 < v) (lt : v < r*(2*p)) :
    v = r*p := by
  obtain ⟨u,rfl⟩ := rv
  obtain ⟨k,hk⟩ := (hp.dvd_mul.mp pv).resolve_left rp
  have small := Nat.lt_of_mul_lt_mul_left lt
  have kp : 0 < k := by by_contra! z; simp [hk,show k=0 by omega] at hv
  have k1 : k=1 := by
    by_contra ne
    have ux := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
    omega
  simp [hk,k1]

/-- Two consecutive multiples at the first appearance of p must have the
precise form r*p, s*p, with distinct incoming selectors, regardless of whether
either selector is prime. A prime in (p,2p) is still absent at the first term. -/
theorem joint_second_form (h : IsSeq a) {p n : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬ p ∣ a j) (d1 : p ∣ a (n+3)) (d2 : p ∣ a (n+4)) :
    a (n+4) = (selector_exists h (n+1)).choose*p ∧ (selector_exists h n).choose ≠ (selector_exists h (n+1)).choose ∧
    ∃ t, t.Prime ∧ p < t ∧ t < 2*p ∧ ∀ i ≤ n+3, ¬t ∣ a i := by
  let r := (selector_exists h n).choose
  let s := (selector_exists h (n+1)).choose
  have R := sel_spec h n
  have S := sel_spec h (n+1)
  have rd : r ∣ a (n+1) := R.2.2.1
  have sd : s ∣ a (n+2) := S.2.2.1
  have rp : ¬ p ∣ r := fun hd => fresh _ (by omega) (hd.trans rd)
  have sp : ¬ p ∣ s := fun hd => fresh _ (by omega) (hd.trans sd)
  have x : a (n+3)=r*p := first_factor_form h hp fresh d1
  obtain ⟨t,ht,pt,le⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have tlt : t < 2*p := by
    apply lt_of_le_of_ne le
    intro eq
    have nd := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp
      (show 2 ∣ t from eq ▸ dvd_mul_right _ _)
    have := hp.two_le
    omega
  have bi : (Nat.find (factor_occurs h hp)) = n+3 := by
    apply le_antisymm (birth_le h hp d1)
    by_contra! sm
    exact fresh _ (by omega) (birth_div h p hp)
  have td0 : ∀ i ≤ n+3, ¬ t ∣ a i := by
    intro i hi hd
    have := birth_strict h hp ht pt
    have := birth_le h ht hd
    omega
  have ycap := cap_by h S.2.2.2.2 (Nat.mul_pos (show 0 < s by have := S.1; dsimp [s]; omega) ht.pos)
    (dvd_mul_right s t) (fun i hi eq => td0 i hi (eq ▸ dvd_mul_left _ _))
  have y : a (n+4)=s*p := fresh_bound hp sp S.2.2.2.1 d2 (pos_term h _)
    (lt_of_le_of_lt ycap (Nat.mul_lt_mul_of_pos_left tlt (show 0 < s by have := S.1; dsimp [s]; omega)))
  have rs : r ≠ s := by
    intro eq
    exact earlier_ne h (show n+3<n+4 by omega) (by rw [x,y,eq])
  exact ⟨y,rs,t,ht,pt,tlt,td0⟩


end Lag357992

namespace OMA.R_oeis_a357992_R2
open OMA.S_oeis_a357992 Lag357992

/-- Consecutive multiples at the first appearance of a prime: the prime
itself is a term within four more positions. -/
def H1 : Prop := ∀ (a : ℕ → ℕ), IsSeq a → ∀ n p : ℕ, p.Prime → 5 ≤ p →
    (∀ j ≤ n+2, ¬p ∣ a j) → p ∣ a (n+3) → p ∣ a (n+4) →
    ∃ k ≤ n+7, a k = p

/-- The isolated first appearance through a composite selector. Every
smaller competing positive multiple of a proper prime divisor of that
selector has already appeared by the next decision. -/
def H2 : Prop := ∀ (a : ℕ → ℕ) (h : IsSeq a) (n p : ℕ), p.Prime → 5 ≤ p →
    (∀ j ≤ n+2, ¬p ∣ a j) → p ∣ a (n+3) → ¬p ∣ a (n+4) →
    newPrimes (a (n+1)) (a (n+2)) = ∅ → ¬(rad (a (n+1))).Prime →
    ∀ s, s.Prime → s ∣ rad (a (n+1)) → s ≠ rad (a (n+1)) →
    ¬s ∣ a (n+4) → ∀ v, 0 < v → v < p → s ∣ v → ∃ k ≤ n+4, a k = v

theorem included {a : ℕ → ℕ} (h : IsSeq a) (m : ℕ) (hm : 0 < m) : ∃ i, a i = m := by
  by_cases one : m = 1
  · exact ⟨0,h.1.trans one.symm⟩
  have hp := Nat.minFac_prime one
  obtain ⟨T,hT⟩ := eventually_above h m
  obtain ⟨n,hn,mem⟩ := recurrent h hp T
  by_contra! missing
  have bound := (h.2.2.2 n).2 (show Admissible a n m from
    ⟨hm,fun k _ => missing k,Or.inl ⟨m.minFac,mem,Nat.minFac_dvd m⟩⟩)
  have above := hT (n+3) (by omega)
  omega

theorem small_order {a : ℕ → ℕ} (h : IsSeq a) {i j : ℕ}
    (pi : (a i).Prime) (lt : a i < a j) (sm : a i < 5) : i < j := by
  have lo := pi.two_le
  have ne4 : a i ≠ 4 := by rintro he; rw [he] at pi; exact (by decide : ¬Nat.Prime 4) pi
  have ne0 : j ≠ 0 := by rintro rfl; simp [h.1] at lt; omega
  rcases (show a i = 2 ∨ a i = 3 by omega) with he|he
  · have ei := seq_injective h (he.trans h.2.1.symm)
    have ne : j ≠ 1 := by rintro rfl; rw [h.2.1] at lt; omega
    omega
  · have ei := seq_injective h (he.trans h.2.2.1.symm)
    have ne1 : j ≠ 1 := by rintro rfl; rw [h.2.1] at lt; omega
    have ne2 : j ≠ 2 := by rintro rfl; rw [h.2.2.1] at lt; omega
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357992.main := by
  intro jointBound isolated a h
  refine ⟨included h,?_⟩
  intro i j pi pj lt
  by_cases big : 5 ≤ a i
  swap
  · exact small_order h pi lt (by omega)
  let b := (Nat.find (factor_occurs h pi))
  have div := birth_div h (a i) pi
  have bn : 3 ≤ b := by
    by_contra! sm
    have bd := Nat.le_of_dvd (pos_term h b) div
    interval_cases b <;> simp [h.1,h.2.1,h.2.2.1] at bd <;> omega
  obtain ⟨n,bn⟩ : ∃ n, b = n+3 := ⟨b-3,by omega⟩
  change (Nat.find (factor_occurs h pi)) = n+3 at bn
  rw [bn] at div
  have fresh : ∀ k ≤ n+2, ¬a i ∣ a k := by
    intro k hk dk
    have := birth_le h pi dk
    omega
  apply before_larger_of_window h pi pj lt (by omega) rfl rfl
  by_cases adj : a i ∣ a (n+4)
  · obtain ⟨k,bk,ek⟩ := jointBound a h n (a i) pi big fresh div adj
    obtain ⟨shape,_,_⟩ := joint_second_form h pi fresh div adj
    have eq := seq_injective h ek
    refine Or.inr ⟨by omega,?_⟩
    rw [bn]
    exact no_larger_in_second_carrier h pi pj lt bn shape
  · have hit : a (n+5) = a i := by
      by_cases prime : ((selector_exists h n).choose).Prime
      · exact prime_selector_birth h pi fresh div prime adj
      rcases birth_two_or_competitor h pi fresh div adj with done|⟨below,s,hs,d1,nd,d2,ne⟩
      · exact done
      obtain ⟨empty,radical⟩ : newPrimes (a (n+1)) (a (n+2)) = ∅ ∧
          (selector_exists h n).choose = rad (a (n+1)) := by
        rcases (sel_spec h n).2.2.2.2 with mem|fallback
        · exact False.elim (prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1))
        · exact fallback
      rw [radical] at prime d1 ne
      obtain ⟨k,hk,eq⟩ := isolated a h n (a i) pi big fresh div adj empty prime s hs d1 ne nd
        (a (n+5)) (pos_term h _) below d2
      exact False.elim (earlier_ne h (by omega : k<n+5) eq)
    have eq := seq_injective h hit
    exact Or.inl (by omega)
end OMA.R_oeis_a357992_R2

