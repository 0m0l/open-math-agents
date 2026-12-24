import OMAStatements.S_oeis_a357992
import Mathlib

-- A357992. David James Sycamore's sequence. Statement by Sudharsan Rajendiran.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb02f5fb46dc1799a1afac6f54209eb081f33004/reductions/oeis-a357992.R2.lean (via LTS Wiki)
-- Credit: @loredan1994 for the surjectivity and birth lemmas below, including
-- the recurrent-prime-loss argument of Survexman (#154717).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb02f5fb46dc1799a1afac6f54209eb081f33004/proofs/oeis-a357992.R2.H1.lean (via LTS Wiki)
-- Credit: @nunukim for hit_prime and the analysis of adjacent multiples,
-- generalized here to pairs that need not occur at a prime's debut.
/-!
To prove prime order we stop just as a larger prime t < 2p first divides a term.
Its selector K has used K*p. The key is to study this particular multiple
of p, even if it is far from the first. If p is missing, K is composite,
and the rule would have to return to radical K after K*p. But no selector
properly dividing K can get past K*p while t is fresh. This excludes re-entry
by descent and avoids a time bound for the delay from p's first appearance.
-/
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

namespace PrimeOrder357992
open OMA.S_oeis_a357992 Lag357992
open scoped Classical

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

/-- If `p` is a new prime at a step, `p` itself is unused, and every other new prime has
no unused multiple below `p`, then the step outputs `p`. -/
theorem hit_prime {a : ℕ → ℕ} (h : IsSeq a) {m p : ℕ}
    (pnew : p ∈ newPrimes (a (m+1)) (a (m+2)))
    (unused : ∀ k ≤ m+2, a k ≠ p)
    (others : ∀ u ∈ newPrimes (a (m+1)) (a (m+2)), u ≠ p →
      ∀ v, 0 < v → u ∣ v → v < p → ∃ k ≤ m+2, a k = v) : a (m+3) = p := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp pnew).1
  have rule := h.2.2.2 m
  have upper : a (m+3) ≤ p := rule.2 ⟨hp.pos, unused, Or.inl ⟨p, pnew, dvd_refl _⟩⟩
  by_contra ne
  have lt : a (m+3) < p := lt_of_le_of_ne upper ne
  rcases rule.1.2.2 with ⟨u, mem, uv⟩ | ⟨empty, _⟩
  · by_cases up : u = p
    · rw [up] at uv
      have := Nat.le_of_dvd (pos_term h (m+3)) uv
      omega
    · obtain ⟨k, hk, ek⟩ := others u mem up (a (m+3)) (pos_term h _) uv lt
      exact earlier_ne h (show k < m+3 by omega) ek
  · rw [empty] at pnew; simp at pnew

variable {a : ℕ → ℕ}


/-- Any fresh divisor t caps every step from above. -/
theorem cap (h : IsSeq a) {t n : ℕ} (ht : 0 < t)
    (fresh : ∀ i ≤ n+2, ¬ t ∣ a i) :
    a (n+3) ≤ (selector_exists h n).choose * t := by
  have S := sel_spec h n
  by_contra! high
  obtain ⟨i,hi,he⟩ := smaller_seen h S.2.2.2.2
    (Nat.mul_pos (by have := S.1; omega) ht) (dvd_mul_right _ t) high
  exact fresh i hi (by rw [he]; exact dvd_mul_left _ _)

/-- If p is missing and a step is a multiple of p, then the controller
cannot contain p while its successor is free of p. -/
theorem controller (h : IsSeq a) {p n : ℕ} (hp : p.Prime)
    (unused : ∀ j ≤ n+3, a j ≠ p) (dv : p ∣ a (n+3))
    (miss : ¬ p ∣ a (n+2)) : ¬ p ∣ a (n+1) := by
  intro pd
  have mem : p ∈ newPrimes (a (n+1)) (a (n+2)) :=
    Finset.mem_filter.mpr ⟨hp.mem_primeFactors pd (pos_term h _).ne', miss⟩
  have bound : a (n+3) ≤ p := (h.2.2.2 n).2
    ⟨hp.pos,fun i hi => unused i (by omega),Or.inl ⟨p,mem,dvd_refl p⟩⟩
  exact unused _ le_rfl (le_antisymm bound (Nat.le_of_dvd (pos_term h _) dv))

theorem carrier (h : IsSeq a) {p t n : ℕ} (hp : p.Prime) (ht : t.Prime)
    (t2 : t < 2*p) (tfresh : ∀ i ≤ n+2, ¬ t ∣ a i)
    (pr : ¬ p ∣ a (n+1)) (d : p ∣ a (n+3)) :
    a (n+3) = (selector_exists h n).choose * p := by
  have R := sel_spec h n
  exact fresh_bound hp (fun f => pr (f.trans R.2.2.1)) R.2.2.2.1 d (pos_term h _)
    (lt_of_le_of_lt (cap h ht.pos tfresh)
      (Nat.mul_lt_mul_of_pos_left t2 (by have := R.1; omega)))


/-- Local version of @nunukim's argument. It suffices that the two terms
before the pair are p-free, not the entire prefix. We have t available
because we work before the first term divisible by t. -/
theorem exclude_pair (h : IsSeq a) {p t n : ℕ} (hp : p.Prime) (ht : t.Prime)
    (pt : p < t) (t2 : t < 2*p) (tfresh : ∀ i ≤ n+3, ¬ t ∣ a i)
    (unused : ∀ j ≤ n+7, a j ≠ p) (miss : ¬ p ∣ a (n+2))
    (d1 : p ∣ a (n+3)) (d2 : p ∣ a (n+4)) : False := by
  have pm := controller h hp (fun j hj => unused j (by omega)) d1 miss
  have x := carrier h hp ht t2 (fun i hi => tfresh i (by omega)) pm d1
  have shape := carrier h hp ht t2 (n:=n+1) tfresh miss d2
  change a (n+4) = _ at shape
  have rs : (selector_exists h n).choose ≠ (selector_exists h (n+1)).choose := by
    intro eq
    exact earlier_ne h (show n+3<n+4 by omega) (by rw [x,shape,eq])
  have R := sel_spec h n
  have S := sel_spec h (n+1)
  generalize (selector_exists h n).choose = r at R x rs
  generalize (selector_exists h (n+1)).choose = s at S shape rs
  obtain ⟨r1, -, rd, -, rleg⟩ := R
  obtain ⟨s1, -, sd, -, sleg'⟩ := S
  have sd : s ∣ a (n+2) := sd
  have pr : ¬ p ∣ r := fun d => pm (d.trans rd)
  have ps : ¬ p ∣ s := fun d => miss (d.trans sd)
  have pos3 := pos_term h (n+3)
  have pos4 := pos_term h (n+4)
  have rad_dvd : ∀ z m : ℕ, (∀ q ∈ z.primeFactors, q ∣ m) → rad z ∣ m := fun z m hm =>
    Finset.prod_primes_dvd m (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime) hm
  have dvd_rad : ∀ z q : ℕ, q ∈ z.primeFactors → q ∣ rad z := fun z q hq =>
    Finset.dvd_prod_of_mem (fun q => q) hq
  -- Step 1: the second selector is a genuine new prime.
  have sleg : s ∈ newPrimes (a (n+2)) (a (n+3)) := by
    rcases sleg' with mem | ⟨empty, srad⟩
    · exact mem
    · exfalso
      have empty : newPrimes (a (n+2)) (a (n+3)) = ∅ := empty
      have srad : s = rad (a (n+2)) := srad
      have sr : s ∣ r := by
        rw [srad]
        apply rad_dvd
        intro q hq
        have qp := Nat.prime_of_mem_primeFactors hq
        have qd : q ∣ a (n+3) := by
          by_contra nd
          have : q ∈ newPrimes (a (n+2)) (a (n+3)) := Finset.mem_filter.mpr ⟨hq, nd⟩
          rw [empty] at this; simp at this
        rw [x] at qd
        rcases qp.dvd_mul.mp qd with h1 | h2
        · exact h1
        · have e := (Nat.prime_dvd_prime_iff_eq qp hp).mp h2
          exact False.elim (miss (by rw [← e]; exact Nat.dvd_of_mem_primeFactors hq))
      rcases rleg with mem | ⟨empty', rrad⟩
      · have rp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
        rcases (Nat.dvd_prime rp).mp sr with e | e
        · omega
        · exact rs e.symm
      · have rs' : r ∣ s := by
          rw [rrad, srad]
          apply rad_dvd
          intro q hq
          apply dvd_rad
          have qp := Nat.prime_of_mem_primeFactors hq
          have qd : q ∣ a (n+2) := by
            by_contra nd
            have : q ∈ newPrimes (a (n+1)) (a (n+2)) := Finset.mem_filter.mpr ⟨hq, nd⟩
            rw [empty'] at this; simp at this
          exact qp.mem_primeFactors qd (pos_term h _).ne'
        exact rs (Nat.dvd_antisymm rs' sr)
  have sp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp sleg).1
  have snd : ¬ s ∣ a (n+3) := (Finset.mem_filter.mp sleg).2
  have snr : ¬ s ∣ r := fun d => snd (by rw [x]; exact d.trans (dvd_mul_right r p))
  have spne : s ≠ p := fun e => ps (dvd_of_eq e.symm)
  have t4 : ¬ t ∣ a (n+4) := by
    rw [shape]; intro d
    rcases ht.dvd_mul.mp d with d | d
    · exact tfresh (n+2) (by omega) (d.trans sd)
    · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp d; omega
  have s1' : p < s*p := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right s1 hp.pos
  by_cases d5 : p ∣ a (n+5)
  swap
  · -- Sub-case I: p is a new prime two steps after its second multiple.
    apply unused (n+6) (by omega)
    apply hit_prime h (m := n+3)
    · exact Finset.mem_filter.mpr ⟨hp.mem_primeFactors d2 pos4.ne', d5⟩
    · exact fun k hk => unused k (by omega)
    · intro u mem up v hv uv lt
      have hu := Finset.mem_filter.mp mem
      have upr := Nat.prime_of_mem_primeFactors hu.1
      have ud : u ∣ a (n+4) := Nat.dvd_of_mem_primeFactors hu.1
      rw [shape] at ud
      have us : u = s := by
        rcases upr.dvd_mul.mp ud with d | d
        · exact (Nat.prime_dvd_prime_iff_eq upr sp').mp d
        · exact False.elim (up ((Nat.prime_dvd_prime_iff_eq upr hp).mp d))
      rw [us] at uv
      obtain ⟨k, hk, ek⟩ := smaller_seen h (n := n+1) (Or.inl sleg) hv uv
        (by have : a (n+1+3) = s*p := shape
            omega)
      exact ⟨k, by omega, ek⟩
  · -- Sub-case II: a third consecutive multiple of p.
    have rule2 := h.2.2.2 (n+2)
    have hq : ∃ q, q ∈ newPrimes (a (n+3)) (a (n+4)) ∧ q ∣ a (n+5) := by
      rcases rule2.1.2.2 with ⟨q, mem, qd⟩ | ⟨empty, _⟩
      · exact ⟨q, mem, qd⟩
      · exfalso
        have empty : newPrimes (a (n+3)) (a (n+4)) = ∅ := empty
        have q0p := Nat.minFac_prime (show r ≠ 1 by omega)
        have q0r := Nat.minFac_dvd r
        have : r.minFac ∈ newPrimes (a (n+3)) (a (n+4)) := by
          refine Finset.mem_filter.mpr ⟨q0p.mem_primeFactors
            (by rw [x]; exact q0r.trans (dvd_mul_right r p)) pos3.ne', ?_⟩
          rw [shape]; intro d
          rcases q0p.dvd_mul.mp d with d | d
          · have e := (Nat.prime_dvd_prime_iff_eq q0p sp').mp d
            exact snr (by rw [← e]; exact q0r)
          · have e := (Nat.prime_dvd_prime_iff_eq q0p hp).mp d
            exact pr (by rw [← e]; exact q0r)
        rw [empty] at this; simp at this
    obtain ⟨q, qmem, qd⟩ := hq
    have hqm := Finset.mem_filter.mp qmem
    have qp := Nat.prime_of_mem_primeFactors hqm.1
    have qd3 : q ∣ a (n+3) := Nat.dvd_of_mem_primeFactors hqm.1
    have qn4 : ¬ q ∣ a (n+4) := hqm.2
    have qnp : q ≠ p := by
      intro e; apply qn4; rw [shape, e]; exact dvd_mul_left p s
    have qr : q ∣ r := by
      rw [x] at qd3
      rcases qp.dvd_mul.mp qd3 with d | d
      · exact d
      · exact False.elim (qnp ((Nat.prime_dvd_prime_iff_eq qp hp).mp d))
    have pq : ¬ p ∣ q := fun d => qnp ((Nat.prime_dvd_prime_iff_eq hp qp).mp d).symm
    have tq : ¬ t ∣ q := fun d => tfresh (n+1) (by omega) (d.trans (qr.trans rd))
    have qs : q ≠ s := fun e => snr (by rw [← e]; exact qr)
    have un5 : ∀ k ≤ n+2+2, a k ≠ q*t := by
      intro k hk e
      have td : t ∣ a k := by rw [e]; exact dvd_mul_left t q
      rcases (show k ≤ n+3 ∨ k = n+4 by omega) with c | c
      · exact tfresh k c td
      · subst c; exact t4 td
    have cap5 : a (n+5) ≤ q*t :=
      rule2.2 ⟨Nat.mul_pos qp.pos ht.pos, un5, Or.inl ⟨q, qmem, dvd_mul_right q t⟩⟩
    have y5 : a (n+5) = q*p := fresh_bound hp pq qd d5 (pos_term h _)
      (lt_of_le_of_lt cap5 (Nat.mul_lt_mul_of_pos_left t2 qp.pos))
    have q1' : p < q*p := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right qp.one_lt hp.pos
    have smem : s ∈ newPrimes (a (n+4)) (a (n+5)) := by
      refine Finset.mem_filter.mpr ⟨sp'.mem_primeFactors
        (by rw [shape]; exact dvd_mul_right s p) pos4.ne', ?_⟩
      rw [y5]; intro d
      rcases sp'.dvd_mul.mp d with d | d
      · exact qs ((Nat.prime_dvd_prime_iff_eq sp' qp).mp d).symm
      · exact spne ((Nat.prime_dvd_prime_iff_eq sp' hp).mp d)
    have t5 : ¬ t ∣ a (n+5) := by
      rw [y5]; intro d
      rcases ht.dvd_mul.mp d with d | d
      · exact tq d
      · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp d; omega
    have d6 : ¬ p ∣ a (n+6) := by
      intro d6
      have rule3 := h.2.2.2 (n+3)
      have un : ∀ k ≤ n+3+2, a k ≠ s*t := by
        intro k hk e
        have td : t ∣ a k := by rw [e]; exact dvd_mul_left t s
        rcases (show k ≤ n+3 ∨ k = n+4 ∨ k = n+5 by omega) with c | c | c
        · exact tfresh k c td
        · subst c; exact t4 td
        · subst c; exact t5 td
      have cap6 : a (n+6) ≤ s*t :=
        rule3.2 ⟨Nat.mul_pos sp'.pos ht.pos, un, Or.inl ⟨s, smem, dvd_mul_right s t⟩⟩
      have sd6 : s ∣ a (n+6) := by
        rcases rule3.1.2.2 with ⟨u, mem, ud⟩ | ⟨empty, _⟩
        · have hu := Finset.mem_filter.mp mem
          have upr := Nat.prime_of_mem_primeFactors hu.1
          have ud4 : u ∣ a (n+4) := Nat.dvd_of_mem_primeFactors hu.1
          have un5 : ¬ u ∣ a (n+5) := hu.2
          rw [shape] at ud4
          rcases upr.dvd_mul.mp ud4 with d | d
          · have e := (Nat.prime_dvd_prime_iff_eq upr sp').mp d
            rw [← e]; exact ud
          · have e := (Nat.prime_dvd_prime_iff_eq upr hp).mp d
            exact False.elim (un5 (by rw [y5, e]; exact dvd_mul_left p q))
        · have empty : newPrimes (a (n+4)) (a (n+5)) = ∅ := empty
          rw [empty] at smem; simp at smem
      have y6 : a (n+6) = s*p := fresh_bound hp ps sd6 d6 (pos_term h _)
        (lt_of_le_of_lt cap6 (Nat.mul_lt_mul_of_pos_left t2 sp'.pos))
      exact earlier_ne h (show n+4 < n+6 by omega) (by rw [shape, y6])
    apply unused (n+7) le_rfl
    apply hit_prime h (m := n+4)
    · exact Finset.mem_filter.mpr ⟨hp.mem_primeFactors d5 (pos_term h _).ne', d6⟩
    · exact fun k hk => unused k (by omega)
    · intro u mem up v hv uv lt
      have hu := Finset.mem_filter.mp mem
      have upr := Nat.prime_of_mem_primeFactors hu.1
      have ud : u ∣ a (n+5) := Nat.dvd_of_mem_primeFactors hu.1
      rw [y5] at ud
      have uq : u = q := by
        rcases upr.dvd_mul.mp ud with d | d
        · exact (Nat.prime_dvd_prime_iff_eq upr qp).mp d
        · exact False.elim (up ((Nat.prime_dvd_prime_iff_eq upr hp).mp d))
      rw [uq] at uv
      obtain ⟨k, hk, ek⟩ := smaller_seen h (n := n+2) (Or.inl qmem) hv uv
        (by have : a (n+2+3) = q*p := y5
            omega)
      exact ⟨k, by omega, ek⟩


theorem past_start (h : IsSeq a) {p i : ℕ} (p5 : 5 ≤ p) (dv : p ∣ a i) : 3 ≤ i := by
  have b := Nat.le_of_dvd (pos_term h _) dv
  by_contra! sm
  interval_cases i <;> simp [h.1,h.2.1,h.2.2.1] at b <;> omega

/-- Apply the local argument to the first pair before the t barrier. -/
theorem no_pair (h : IsSeq a) {p t k : ℕ} (hp : p.Prime) (p5 : 5 ≤ p) (ht : t.Prime)
    (pt : p < t) (t2 : t < 2*p) (tfresh : ∀ i < k, ¬ t ∣ a i)
    (unused : ∀ j ≤ k+2, a j ≠ p) :
    ∀ i, i+1 < k → p ∣ a i → ¬ p ∣ a (i+1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro ik d1 d2
    have := past_start h p5 d1
    obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
    exact exclude_pair h hp ht pt t2 (n := n)
      (fun j hj => tfresh j (by omega)) (fun j hj => unused j (by omega))
      (fun d => ih (n+2) (by omega) (by omega) d d1) d1 d2

/-- Every squarefree selector of an output divides the output's radical. -/
theorem selector_dvd_rad (h : IsSeq a) (n : ℕ) :
    (selector_exists h n).choose ∣ rad (a (n+3)) := by
  have S := sel_spec h n
  have dv := S.2.2.2.1
  rcases S.2.2.2.2 with mem|⟨_,eq⟩
  · have pp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
    exact Finset.dvd_prod_of_mem (fun q => q) (pp.mem_primeFactors dv (pos_term h _).ne')
  · rw [eq] at dv ⊢
    apply Finset.prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime)
    intro q hq
    have qd : q ∣ rad (a (n+1)) := Finset.dvd_prod_of_mem (fun z => z) hq
    exact Finset.dvd_prod_of_mem (fun z => z)
      ((Nat.prime_of_mem_primeFactors hq).mem_primeFactors (qd.trans dv) (pos_term h _).ne')

theorem radical_selector (h : IsSeq a) {K n : ℕ}
    (comp : ¬ Nat.Prime K) (s : (selector_exists h n).choose = K) :
    rad (a (n+1)) = K := by
  rcases (sel_spec h n).2.2.2.2 with mem | ⟨_,eq⟩
  · have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
    exact False.elim (comp (s ▸ hp))
  · exact eq.symm.trans s


/-- The factor 2 separating a proper divisor from K is exactly what
Bertrand's inequality buys us. -/
theorem selector_forced (h : IsSeq a) {p t K n : ℕ} (ht : t.Prime)
    (t2 : t < 2*p) (tfresh : ∀ i ≤ n+2, ¬ t ∣ a i)
    (eq : rad (a (n+3)) = K) (high : K*p ≤ a (n+3)) :
    (selector_exists h n).choose = K := by
  let U := (selector_exists h n).choose
  have up : 0 < U := lt_trans Nat.zero_lt_one (sel_spec h n).1
  have ud : U ∣ K := (selector_dvd_rad h n).trans (dvd_of_eq eq)
  have kp : 0 < K := by
    rw [← eq]
    exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have L : K * p < U * (2*p) :=
    lt_of_le_of_lt (high.trans (cap h ht.pos tfresh)) (Nat.mul_lt_mul_of_pos_left t2 up)
  obtain ⟨v,hv⟩ := ud
  by_contra ne
  have lo : 2 ≤ v := by
    by_contra! sm
    interval_cases v
    · simp [hv] at kp
    · simp only [mul_one] at hv; exact ne hv.symm
  have le : U*2 ≤ K := hv.symm ▸ Nat.mul_le_mul_left U lo
  rw [← mul_assoc] at L
  exact (not_le_of_gt L) (Nat.mul_le_mul_right p le)

/-- Descent on the index. After K*p has been selected, every output with
radical K must itself have selector K, so its controller two terms earlier
also has radical K. Neither of the first two indices permits this. -/
theorem no_return (h : IsSeq a) {n k p t K : ℕ} (hp : p.Prime) (ht : t.Prime)
    (t2 : t < 2*p) (tfresh : ∀ i < k, ¬ t ∣ a i)
    (comp : ¬ Nat.Prime K) (pK : ¬ p ∣ K)
    (s : (selector_exists h n).choose = K) (form : a (n+3) = K*p)
    (miss : ¬ K ∣ a (n+4)) :
    ∀ b, n+3 ≤ b → b < k → rad (a b) ≠ K := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro lo hi eq
    rcases (show b=n+3 ∨ b=n+4 ∨ n+5≤b by omega) with e|e|e
    · subst b
      have pd : p ∣ a (n+3) := by rw [form]; exact dvd_mul_left _ _
      apply pK
      rw [← eq]
      exact Finset.dvd_prod_of_mem (fun z => z) (hp.mem_primeFactors pd (pos_term h _).ne')
    · subst b
      exact miss (eq ▸ Nat.prod_primeFactors_dvd _)
    · obtain ⟨m,rfl⟩ : ∃ m, b = m+3 := ⟨b-3,by omega⟩
      have high : K*p ≤ a (m+3) := by
        by_contra! sm
        have dv : (selector_exists h n).choose ∣ a (m+3) := by
          rw [s,← eq]
          exact Nat.prod_primeFactors_dvd _
        obtain ⟨j,hj,ej⟩ := smaller_seen h (sel_spec h n).2.2.2.2
          (pos_term h _) dv (sm.trans_eq form.symm)
        exact earlier_ne h (show j < m+3 by omega) ej
      have forced := selector_forced h ht t2 (fun i hi' => tfresh i (by omega)) eq high
      exact ih (m+1) (by omega) (by omega) (by omega) (radical_selector h comp forced)


/-- Delaying p past an isolated K*p requires a competitor, a prime
dividing K but missing from the following term. It cannot be K itself:
all smaller multiples of the selector have already been used. -/
theorem delay (h : IsSeq a) {p K n : ℕ} (hp : p.Prime)
    (unused : ∀ j ≤ n+5, a j ≠ p) (miss : ¬ p ∣ a (n+4))
    (s : (selector_exists h n).choose = K) (form : a (n+3) = K*p) :
    ¬ Nat.Prime K ∧ ¬ K ∣ a (n+4) := by
  by_contra bad
  apply unused (n+5) le_rfl
  apply hit_prime h (m:=n+2)
  · exact Finset.mem_filter.mpr ⟨hp.mem_primeFactors
      (show p ∣ a (n+3) by rw [form]; exact dvd_mul_left _ _) (pos_term h _).ne', miss⟩
  · exact fun i hi => unused i (by omega)
  · intro u mem ne v hv uv small
    have hu := Finset.mem_filter.mp mem
    have pp := Nat.prime_of_mem_primeFactors hu.1
    have ud : u ∣ a (n+3) := Nat.dvd_of_mem_primeFactors hu.1
    rw [form] at ud
    have uk := (pp.dvd_mul.mp ud).resolve_right (fun d => ne ((Nat.prime_dvd_prime_iff_eq pp hp).mp d))
    have primeK : Nat.Prime K := by
      by_contra np
      exact bad ⟨np,fun d => hu.2 (uk.trans d)⟩
    have us : u = (selector_exists h n).choose :=
      ((Nat.prime_dvd_prime_iff_eq pp primeK).mp uk).trans s.symm
    have pd : p ∣ a (n+3) := by rw [form]; exact dvd_mul_left _ _
    rw [us] at uv
    obtain ⟨i,hi,eq⟩ := smaller_seen h (sel_spec h n).2.2.2.2 hv uv
      (lt_of_lt_of_le small (Nat.le_of_dvd (pos_term h _) pd))
    exact ⟨i,by omega,eq⟩

/-- While the singleton p is absent, any selector divisible by p would
require both preceding terms to be multiples of p, unless it chose p. -/
theorem final_coprime (h : IsSeq a) {p m : ℕ} (hp : p.Prime)
    (unused : ∀ j ≤ m+3, a j ≠ p)
    (sep : p ∣ a (m+1) → ¬ p ∣ a (m+2)) :
    ¬ p ∣ (selector_exists h m).choose := by
  intro d
  have S := sel_spec h m
  have pd := d.trans S.2.2.1
  exact controller h hp unused (d.trans S.2.2.2.1) (sep pd) pd


/-- If t is a larger prime less than 2p, the singleton p occurs at
latest two positions after t first appears as a divisor. -/
theorem barrier (h : IsSeq a) {p t k : ℕ} (hp : p.Prime) (p5 : 5 ≤ p) (ht : t.Prime)
    (pt : p < t) (t2 : t < 2*p) (tfresh : ∀ i < k, ¬ t ∣ a i)
    (td : t ∣ a k) (unused : ∀ j ≤ k+2, a j ≠ p) : False := by
  have sep := no_pair h hp p5 ht pt t2 tfresh unused
  have := past_start h (by omega : 5 ≤ t) td
  obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
  let K := (selector_exists h m).choose
  have S := sel_spec h m
  have Kpos : 0 < K := lt_trans Nat.zero_lt_one S.1
  have pK : ¬ p ∣ K := final_coprime h hp (m:=m)
    (fun j hj => unused j (by omega)) (sep (m+1) (by omega))
  have top : a (m+3) = K*t := first_factor_form h ht (fun i hi => tfresh i (by omega)) td
  have low : K*p < a (m+3) := by
    rw [top]
    exact Nat.mul_lt_mul_of_pos_left pt Kpos
  obtain ⟨i,hi,form⟩ := smaller_seen h S.2.2.2.2 (Nat.mul_pos Kpos hp.pos)
    (dvd_mul_right K p) low
  have pd : p ∣ a i := by rw [form]; exact dvd_mul_left _ _
  have := past_start h p5 pd
  obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
  have miss : ¬ p ∣ a (n+2) := fun d => sep (n+2) (by omega) d pd
  have pm := controller h hp (fun j hj => unused j (by omega)) pd miss
  have same := carrier h hp ht t2 (fun i hi' => tfresh i (by omega)) pm pd
  have s : (selector_exists h n).choose = K :=
    Nat.eq_of_mul_eq_mul_right hp.pos (same.symm.trans form)
  have miss' : ¬ p ∣ a (n+4) := by
    by_cases early : n+4 < m+3
    · exact sep (n+3) early pd
    · rw [show n+4 = m+3 by omega,top]
      intro d
      have := (Nat.prime_dvd_prime_iff_eq hp ht).mp ((hp.dvd_mul.mp d).resolve_left pK)
      omega
  obtain ⟨comp,away⟩ := delay h hp (fun j hj => unused j (by omega)) miss' s form
  have lo : n+3 ≤ m+1 := by
    by_contra! no
    apply away
    rw [show n+4 = m+3 by omega,top]
    exact dvd_mul_right K t
  exact no_return h hp ht t2 tfresh comp pK s form away (m+1) lo (by omega)
    (radical_selector h comp rfl)


theorem order (h : IsSeq a) {i j : ℕ} (hp : (a i).Prime) (hq : (a j).Prime)
    (pq : a i < a j) : i < j := by
  by_cases p5 : 5 ≤ a i
  swap
  · exact small_order h hp pq (by omega)
  obtain ⟨t,ht,pt,t2,tq⟩ : ∃ t, t.Prime ∧ a i < t ∧ t < 2*(a i) ∧ t ≤ a j := by
    by_cases sm : a j < 2*(a i)
    · exact ⟨a j,hq,pq,sm,le_rfl⟩
    obtain ⟨t,ht,pt,le⟩ := Nat.exists_prime_lt_and_le_two_mul (a i) hp.ne_zero
    have t2 : t < 2*(a i) := by
      apply lt_of_le_of_ne le
      intro eq
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp
        (show 2 ∣ t from eq ▸ dvd_mul_right _ _)
      omega
    exact ⟨t,ht,pt,t2,by omega⟩
  let k := Nat.find (factor_occurs h ht)
  have lim : k + 2 ≤ j := by
    have lag := birth_lag_lower h hq (by omega) rfl
    rcases tq.eq_or_lt with rfl|lt
    · exact lag
    · have b : k < Nat.find (factor_occurs h hq) := birth_strict h ht hq lt
      omega
  by_contra! rev
  apply barrier h hp p5 ht pt t2 (k:=k)
    (fun z hz d => (Nat.not_le_of_lt hz) (birth_le h ht d)) (birth_div h t ht)
  intro z hz e
  have := seq_injective h e
  have ij : i = j := by omega
  exact (ne_of_lt pq) (congrArg a ij)

end PrimeOrder357992

theorem OMA.solution : type_of% @OMA.S_oeis_a357992.main := by
  intro a h
  exact ⟨PrimeOrder357992.included h, fun _ _ hp hq lt => PrimeOrder357992.order h hp hq lt⟩
