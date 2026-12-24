import OMAReductions.R_oeis_a379505_R1_H1_R2
import Mathlib

-- Reduction oeis-a379505.R1.H1.R2.H2.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A379505
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351599

/-!
# An abundant odd part forces many large prime factors

Let n = 2^k m, with k positive and m odd and abundant. The unconditional
theorem lower_bound rules out unique partitions for n < 2765023813602050.
We also get three stronger necessary conditions, used in the reduction.

Take a coprime factorization n = M v, with M even and every integer in
[0, σ(M)] a subset sum of divisors of M. For each z dividing v, the
divisors z times the divisors of M constitute a block. A carry or borrow
between the blocks at d and dp (d > 1, 2p ≤ σ(M)+1) keeps the divisor 2
untouched. Thus uniqueness forces a nonempty upper block to be full,
and the lower block to contribute at least half its weight.

The theorem weight propagates this down a divisor lattice. If v = t u
with t,u > 1 and u supported on such small primes, uniqueness implies
2t σ(u) < σ(v) + t. For coprime t,u this puts a lower bound on σ(t)/t.
If every prime is small, taking t to be an entire prime power gives
a contradiction. For a nontrivial rough part t the Euler product bound
for σ(t)/t forces many distinct large prime divisors. When 3 divides m
we can start with M = 2^k times the full 3-part of m.

The residual cases of the abundant odd part problem remain open.
-/

namespace OMA.R_oeis_a379505_R1_H1_R2_H2_R1

open Finset ArithmeticFunction OMA.S_oeis_a379505

/-- The odd part contains 3. The smoothness cutoff here also depends on k. -/
def H1 : Prop :=
  ∀ k m : ℕ, 0 < k → 1 < m → Odd m → IsSquare m →
    (∀ p j : ℕ, p.Prime → m ≠ p^j) → 2*m < m.divisors.sum id →
    3 ∣ m → 12 ≤ (m.primeFactors.filter fun p => 13*2^k-6 < p).card →
    3308724288153581660635510494058972905961 ≤ m → a (2^k*m) ≠ 1

/-- Low binary exponent and no factor 3. -/
def H2 : Prop :=
  ∀ k m : ℕ, 0 < k → k ≤ 2 → 1 < m → Odd m → IsSquare m →
    (∀ p j : ℕ, p.Prime → m ≠ p^j) → 2*m < m.divisors.sum id →
    ¬3 ∣ m → 7 ≤ (m.primeFactors.filter fun p => 4 < p).card →
    1382511906801025 ≤ m → a (2^k*m) ≠ 1

/-- High binary exponent and no factor 3. -/
def H3 : Prop :=
  ∀ k m : ℕ, 3 ≤ k → 1 < m → Odd m → IsSquare m →
    (∀ p j : ℕ, p.Prime → m ≠ p^j) → 2*m < m.divisors.sum id →
    ¬3 ∣ m → 21 ≤ (m.primeFactors.filter fun p => 2^k < p).card →
    120536136879181028275917507552308234524376627510960757059061829251289 ≤ m → a (2^k*m) ≠ 1

theorem binary_sum (k : ℕ) : (2^k : ℕ).divisors.sum id+1=2*2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.sum_divisors_prime_pow (f:=id) Nat.prime_two,Finset.sum_range_succ]
    rw [Nat.sum_divisors_prime_pow (f:=id) Nat.prime_two] at ih
    dsimp only [id] at ih ⊢
    rw [pow_succ]
    omega

private theorem binary (k t : ℕ) (ht : t < 2*2^k) :
    ∃ T ⊆ (2^k : ℕ).divisors, T.sum id=t := by
  induction k generalizing t with
  | zero =>
    norm_num at ht
    interval_cases t
    · exact ⟨∅,empty_subset _,by simp⟩
    · exact ⟨{1},by simp,by simp⟩
  | succ k ih =>
    have hp : 0 < 2^(k+1) := by positivity
    have sub : (2^k : ℕ).divisors ⊆ (2^(k+1) : ℕ).divisors := by
      intro i hi
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hi).trans (pow_dvd_pow _ (by omega)),hp.ne'⟩
    by_cases he : t < 2^(k+1)
    · obtain ⟨T,hT,e⟩ := ih t (by rwa [←pow_succ'])
      exact ⟨T,hT.trans sub,e⟩
    obtain ⟨T,hT,e⟩ := ih (t-2^(k+1)) (by rw [←pow_succ']; omega)
    have miss : 2^(k+1) ∉ T := by
      intro h
      have := Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors (hT h))
      rw [pow_succ] at this
      have : 0 < 2^k := by positivity
      omega
    refine ⟨insert (2^(k+1)) T,insert_subset (Nat.mem_divisors_self _ hp.ne') (hT.trans sub),?_⟩
    rw [sum_insert miss,e,id]
    omega

private theorem replace_part {B S W A : Finset ℕ}
    (s : S ⊆ B) (w : W ⊆ B) (sub : A ⊆ W) :
    ∃ T ⊆ B, T.sum id=A.sum id+(S \ W).sum id ∧
      (∀ x ∈ W, x ∈ T ↔ x ∈ A) ∧ (∀ x ∉ W, x ∈ T ↔ x ∈ S) := by
  refine ⟨A ∪ (S \ W),?_,?_,?_,?_⟩
  · exact union_subset (sub.trans w) (sdiff_subset.trans s)
  · apply sum_union
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (sub hx)
  · intro x hx
    simp [hx]
  · intro x hx
    have : x ∉ A := fun h => hx (sub h)
    simp [hx,this]

private theorem transfer {n q u v h p : ℕ} {B S U V : Finset ℕ}
    (su : U ⊆ B) (sv : V ⊆ B) (st : S ⊆ B) (ds : Disjoint U V)
    (two : 2 ∈ B) (keep : 2 ∉ U ∪ V) (q2 : q ≤ 2)
    (bal : 2*(q+S.sum id)=n.divisors.sum id+1)
    (uniq : ∀ (r : ℕ) (T : Finset ℕ), r ≤ 2 → T ⊆ B →
      2*(r+T.sum id)=n.divisors.sum id+1 → (r=q ∧ T=S) ∨ (r+q=2 ∧ T=B \ S))
    (ratio : u=v*p) (pu : 0 < u) (small : 2*p ≤ h)
    (du : u ∣ (S ∩ U).sum id) (dv : v ∣ (S ∩ V).sum id)
    (hu : ∀ j < h, ∃ A ⊆ U, A.sum id=u*j)
    (hv : ∀ j < h, ∃ A ⊆ V, A.sum id=v*j)
    (lo : 0 < (S ∩ U).sum id) (hi : (S ∩ U).sum id < u*h)
    (top : (S ∩ V).sum id < v*h) :
    (S ∩ U).sum id + u = u*h ∧ v*(h-p) ≤ (S ∩ V).sum id := by
  by_contra bad
  obtain ⟨i,ei⟩ := du
  obtain ⟨j,ej⟩ := dv
  rw [ei] at lo hi
  rw [ej] at top
  rw [ei,ej] at bad
  have pos : 0 < i := Nat.pos_of_mul_pos_left lo
  have up : i < h := Nat.lt_of_mul_lt_mul_left hi
  have vup : j < h := Nat.lt_of_mul_lt_mul_left top
  obtain ⟨i',j',hi',hj',hne,eq⟩ :
      ∃ i' j', i'<h ∧ j'<h ∧ i'≠i ∧ u*i'+v*j'=u*i+v*j := by
    by_cases g : h ≤ j+p
    · have e : i+1 < h := by
        by_contra! fail
        apply bad
        refine ⟨?_,Nat.mul_le_mul_left _ (by omega)⟩
        rw [← Nat.mul_succ,show i.succ=h by omega]
      refine ⟨i+1,j-p,e,by omega,by omega,?_⟩
      rw [mul_add,mul_one,← show p+(j-p)=j by omega]
      rw [Nat.add_sub_cancel_left,mul_add,←ratio]
      omega
    · refine ⟨i-1,j+p,by omega,by omega,by omega,?_⟩
      have e : u*(i-1)+u=u*i := by rw [←Nat.mul_succ,show (i-1).succ=i by omega]
      rw [mul_add,←ratio]
      omega
  obtain ⟨A,hA,a⟩ := hu i' hi'
  obtain ⟨C,hC,c⟩ := hv j' hj'
  obtain ⟨T,sub,sm,inside,outside⟩ :=
    replace_part st (union_subset su sv) (union_subset_union hA hC)
  have eqT : T.sum id=S.sum id := by
    rw [sm,sum_union (ds.mono hA hC),a,c,eq,←ei,←ej]
    have sum := sum_inter_add_sum_sdiff S (U ∪ V) id
    rw [inter_union_distrib_left,sum_union (ds.mono inter_subset_right inter_subset_right)] at sum
    exact sum
  rcases uniq q T q2 sub (by rwa [eqT]) with H|H
  · have eqU : S ∩ U = A := by
      rw [←H.2]
      ext x
      by_cases h : x ∈ U
      · rw [mem_inter,inside _ (mem_union_left _ h),mem_union]
        have miss : x ∉ C := fun w => disjoint_left.mp ds h (hC w)
        simp [h,miss]
      · have : x ∉ A := fun w => h (hA w)
        simp [h,this]
    rw [eqU,a] at ei
    exact hne (Nat.eq_of_mul_eq_mul_left pu ei)
  · have e := outside 2 keep
    rw [H.2,mem_sdiff] at e
    tauto

private theorem scaled (M u : ℕ) (hu : 0 < u)
    (complete : ∀ j ≤ M.divisors.sum id, ∃ T ⊆ M.divisors, T.sum id=j) :
    let U := M.divisors.image (u*·)
    (∀ x, x ∈ U ↔ ∃ d ∈ M.divisors, u*d=x) ∧
    U.sum id=u*M.divisors.sum id ∧
    (∀ S : Finset ℕ, u ∣ (S ∩ U).sum id) ∧
    (∀ j < M.divisors.sum id + 1, ∃ T ⊆ U, T.sum id=u*j) := by
  let f := fun i : ℕ => u*i
  have hf : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_left hu e
  have each (D : Finset ℕ) : (D.image f).sum id = u*D.sum id := by
    rw [sum_image hf.injOn,Finset.mul_sum]
    rfl
  dsimp only
  refine ⟨fun _ => mem_image,each _,?_,?_⟩
  · intro S
    apply Finset.dvd_sum
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    exact dvd_mul_right _ _
  · intro j hj
    obtain ⟨T,hT,e⟩ := complete j (by omega)
    exact ⟨T.image f,image_mono f hT,(each T).trans (congrArg (u*·) e)⟩

private theorem disjoint_blocks {M m u v : ℕ}
    (cop : M.Coprime m) (du : u ∣ m) (dv : v ∣ m) (ne : u≠v) :
    Disjoint (M.divisors.image (u*·)) (M.divisors.image (v*·)) := by
  rw [disjoint_left]
  intro z hu hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,e⟩ := mem_image.mp hv
  have cu := (cop.symm.coprime_dvd_left du).coprime_dvd_right (Nat.dvd_of_mem_divisors hj)
  have cv := (cop.symm.coprime_dvd_left dv).coprime_dvd_right (Nat.dvd_of_mem_divisors hi)
  exact ne (Nat.dvd_antisymm (cu.dvd_of_dvd_mul_right ⟨_,e⟩)
    (cv.dvd_of_dvd_mul_right ⟨_,e.symm⟩))

private theorem forced {n q M m d p : ℕ} {S : Finset ℕ}
    (en : n=M*m) (hM : 1 < M) (even : 2 ∣ M) (hm : 1 < m) (odd : Odd m)
    (cop : M.Coprime m)
    (complete : ∀ j ≤ M.divisors.sum id, ∃ T ⊆ M.divisors, T.sum id=j)
    (q2 : q ≤ 2) (sub : S ⊆ n.divisors.erase 1)
    (bal : 2*(q+S.sum id)=n.divisors.sum id+1)
    (uniq : ∀ (r : ℕ) (T : Finset ℕ), r ≤ 2 → T ⊆ n.divisors.erase 1 →
      2*(r+T.sum id)=n.divisors.sum id+1 →
      (r=q ∧ T=S) ∨ (r+q=2 ∧ T=(n.divisors.erase 1) \ S))
    (hd : 1 < d) (hp : 1 < p) (sm : 2*p ≤ M.divisors.sum id+1) (dvd : d*p ∣ m)
    (touched : 0 < (S ∩ M.divisors.image (d*p*·)).sum id) :
    (S ∩ M.divisors.image (d*p*·)).sum id=(d*p)*M.divisors.sum id ∧
    d*(M.divisors.sum id+1) ≤ 2*(S ∩ M.divisors.image (d*·)).sum id := by
  let U := M.divisors.image (d*p*·)
  let V := M.divisors.image (d*·)
  let h := M.divisors.sum id+1
  have big : 1<n := by rw [en];exact one_lt_mul_of_lt_of_le hM (by omega)
  have facts (u : ℕ) (hu : 1 < u) (dv : u ∣ m) :
      M.divisors.image (u*·) ⊆ n.divisors.erase 1 ∧
      2 ∉ M.divisors.image (u*·) := by
    constructor
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have lo := Nat.le_mul_of_pos_right u (Nat.pos_of_mem_divisors hi)
      exact mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨by
        rw [en,mul_comm u]
        exact mul_dvd_mul (Nat.dvd_of_mem_divisors hi) dv,by omega⟩⟩
    · intro e
      obtain ⟨i,_,eq⟩ := mem_image.mp e
      exact (ne_of_gt hu) (Nat.eq_one_of_dvd_coprimes
        (Nat.coprime_two_right.mpr odd) dv ⟨i,eq.symm⟩)
  have dd : d ∣ m := (dvd_mul_right d p).trans dvd
  have dp : 1<d*p := one_lt_mul_of_lt_of_le hd (by omega)
  obtain ⟨su,u2⟩ := facts _ dp dvd
  obtain ⟨sv,v2⟩ := facts _ hd dd
  have ds : Disjoint U V := disjoint_blocks cop dvd dd
    (ne_of_gt (lt_mul_of_one_lt_right (by omega) hp))
  have two : 2 ∈ n.divisors.erase 1 := mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr
    ⟨by rw [en];exact dvd_mul_of_dvd_left even m,by omega⟩⟩
  obtain ⟨_,sumU,du,au⟩ := scaled M (d*p) (by omega) complete
  obtain ⟨_,sumV,dv,av⟩ := scaled M d (by omega) complete
  have su' : (S ∩ U).sum id ≤ U.sum id := sum_le_sum_of_subset inter_subset_right
  have sv' : (S ∩ V).sum id ≤ V.sum id := sum_le_sum_of_subset inter_subset_right
  change U.sum id=_ at sumU
  change V.sum id=_ at sumV
  have f := transfer su sv sub ds two (by simp only [mem_union];tauto) q2 bal uniq
    (show d*p=d*p from rfl) (by omega) sm (du S) (dv S) au av touched
    (by change (S ∩ U).sum id < _;rw [mul_add,mul_one];omega)
    (by change (S ∩ V).sum id < _;rw [mul_add,mul_one];omega)
  constructor
  · rw [mul_add,mul_one] at f
    omega
  · have u := Nat.mul_le_mul_left d (show M.divisors.sum id+1 ≤ 2*(M.divisors.sum id+1-p)
      by omega)
    rw [mul_left_comm] at u
    exact u.trans (Nat.mul_le_mul_left _ f.2)

private theorem carry {n q M m : ℕ} {S : Finset ℕ}
    (en : n=M*m) (hM : 1 < M) (even : 2 ∣ M) (hm : 1 < m) (odd : Odd m)
    (cop : M.Coprime m)
    (complete : ∀ j ≤ M.divisors.sum id, ∃ T ⊆ M.divisors, T.sum id=j)
    (q2 : q ≤ 2) (sub : S ⊆ n.divisors.erase 1)
    (bal : 2*(q+S.sum id)=n.divisors.sum id+1)
    (uniq : ∀ (r : ℕ) (T : Finset ℕ), r ≤ 2 → T ⊆ n.divisors.erase 1 →
      2*(r+T.sum id)=n.divisors.sum id+1 →
      (r=q ∧ T=S) ∨ (r+q=2 ∧ T=(n.divisors.erase 1) \ S))
    (big : n ∈ S)
    (c d : ℕ) (hd : 1 < d) (eq : m=d*c)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ c → 2*p ≤ M.divisors.sum id+1) :
    0 < (S ∩ M.divisors.image (d*·)).sum id := by
  induction c using Nat.strong_induction_on generalizing d with
  | h c ih =>
    by_cases h : c=1
    · subst c
      rw [mul_one] at eq
      have e : n ∈ M.divisors.image (d*·) :=
        mem_image.mpr ⟨M,Nat.mem_divisors_self M (by omega),by rw [en,eq,mul_comm]⟩
      have lo : ({n} : Finset ℕ).sum id ≤ (S ∩ M.divisors.image (d*·)).sum id :=
        sum_le_sum_of_subset (singleton_subset_iff.mpr (mem_inter.mpr ⟨big,e⟩))
      rw [sum_singleton,id] at lo
      exact lt_of_lt_of_le (by rw [en];positivity) lo
    have hc : 0<c := by
      by_contra! f
      rw [show c=0 by omega,mul_zero] at eq
      omega
    obtain ⟨p,hp,u,hu⟩ := Nat.exists_prime_and_dvd h
    have less : u<c := by
      rw [hu] at hc ⊢
      exact lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hc) hp.one_lt
    have eu : m=(d*p)*u := by rw [eq,hu,mul_assoc]
    have high := ih u less (d*p) (one_lt_mul_of_lt_of_le hd hp.pos) eu
      fun a ha hv => smooth _ ha (hv.trans ⟨p,by rw [hu,mul_comm]⟩)
    have b := (forced en hM even hm odd cop complete q2 sub bal uniq hd hp.one_lt
      (smooth p hp ⟨u,hu⟩) ⟨u,eu⟩ high).2
    have pos : 0 < d*(M.divisors.sum id+1) := by positivity
    exact Nat.pos_of_mul_pos_left (pos.trans_le b)

set_option maxHeartbeats 2200000 in
theorem weight {M m : ℕ} (hM : 1 < M) (even : 2 ∣ M) (hm : 1 < m) (odd : Odd m)
    (cop : M.Coprime m)
    (complete : ∀ j ≤ M.divisors.sum id, ∃ T ⊆ M.divisors, T.sum id=j)
    (ha : a (M*m)=1) (t u : ℕ) (ht : 1<t) (hu : 1 < u) (eu : m=t*u)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ u → 2*p ≤ M.divisors.sum id+1) :
    2*t*u.divisors.sum id < m.divisors.sum id+t := by
  let n := M*m
  have hn : 1<n := one_lt_mul_of_lt_of_le hM (by omega)
  obtain ⟨q,S,q2,sub,top,bal,uniq⟩ := OMA.R_oeis_a379505_R1_H1_R2.rigid hn ha
  let W := M.divisors.sum id
  have hW : 0 < W := by
    have h : ({1} : Finset ℕ).sum id ≤ W :=
      sum_le_sum_of_subset (singleton_subset_iff.mpr (Nat.one_mem_divisors.mpr (by omega)))
    rw [sum_singleton,id] at h
    exact h
  let D := u.divisors.erase 1
  let block := fun z => S ∩ M.divisors.image (z*·)
  let pick := fun z => block (t*z)
  have mem {z} (hz : z ∈ D) : 1<z ∧ z ∣ u := by
    obtain ⟨ne,mz⟩ := mem_erase.mp hz
    have := Nat.pos_of_mem_divisors mz
    exact ⟨by omega,Nat.dvd_of_mem_divisors mz⟩
  have tag := carry (n:=n) rfl hM even hm odd cop complete q2 sub bal uniq top
  have prod_m {z} (hz : z ∈ D) : t*z ∣ m := by
    obtain ⟨r,e⟩ := (mem hz).2
    exact ⟨r,by rw [eu,e,mul_assoc]⟩
  have stop (d p : ℕ) := forced (n:=n) (d:=d) (p:=p) rfl hM even hm odd cop complete q2 sub bal uniq
  have first : t*(W+1) ≤ 2*(block t).sum id := by
    obtain ⟨p,hp,v,hv⟩ := Nat.exists_prime_and_dvd (ne_of_gt hu)
    have eq : m=t*p*v := by rw [eu,hv,mul_assoc]
    have tj := tag v (t*p) (one_lt_mul_of_lt_of_le ht hp.pos) eq
      (fun r hr dv => smooth r hr (dv.trans (by rw [hv];exact dvd_mul_left _ _)))
    exact (stop t p ht hp.one_lt (smooth _ hp ⟨v,hv⟩) ⟨v,eq⟩ tj).2
  have full (z) (hz : z ∈ D) : (pick z).sum id = t*W*z := by
    obtain ⟨z1,zv⟩ := mem hz
    obtain ⟨r,er⟩ := zv
    have e : m=(t*z)*r := by rw [eu,er,mul_assoc]
    have tj := tag r (t*z) (one_lt_mul_of_lt_of_le ht (by omega)) e
      (fun p hp dv => smooth p hp (dv.trans (by rw [er];exact dvd_mul_left _ _)))
    obtain ⟨p,hp,v,hv⟩ := Nat.exists_prime_and_dvd (ne_of_gt z1)
    have vm : 0 < v := by
      by_contra! le;rw [show v=0 by omega,mul_zero] at hv;omega
    have ep : t*z=(t*v)*p := by rw [hv];ring
    have vd : t*v*p ∣ m := by rw [←ep];exact prod_m hz
    have w := stop (t*v) p (one_lt_mul_of_lt_of_le ht vm) hp.one_lt
      (smooth p hp (Nat.dvd_trans (show p ∣ z from ⟨v,hv⟩) ⟨r,er⟩)) vd (by rwa [←ep])
    have eq := w.1
    rw [←ep] at eq
    exact eq.trans (show t*z*W=t*W*z by ring)
  have disj : (D:Set ℕ).PairwiseDisjoint pick := by
    intro i hi j hj ne
    exact (disjoint_blocks cop (prod_m hi) (prod_m hj)
      (show t*i≠t*j from fun e => ne (Nat.eq_of_mul_eq_mul_left (by omega) e))).mono
        inter_subset_right inter_subset_right
  have sep : Disjoint (D.biUnion pick) (block t) := by
    rw [disjoint_left]
    intro i hi hit
    obtain ⟨z,hz,ih⟩ := mem_biUnion.mp hi
    have ne : t*z≠t := ne_of_gt (lt_mul_of_one_lt_right (by omega) (mem hz).1)
    exact disjoint_left.mp (disjoint_blocks cop (prod_m hz) ⟨u,eu⟩ ne)
      (mem_inter.mp ih).2 (mem_inter.mp hit).2
  have subset : (D.biUnion pick) ∪ block t ⊆ S := by
    apply union_subset _ inter_subset_left
    intro i hi
    obtain ⟨z,_,ih⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp ih).1
  have wsum : (D.biUnion pick).sum id=t*W*D.sum id := by
    rw [sum_biUnion disj,mul_sum]
    exact sum_congr rfl full
  have wle : ((D.biUnion pick) ∪ block t).sum id ≤ S.sum id := sum_le_sum_of_subset subset
  rw [sum_union sep,wsum] at wle
  have ed : D.sum id+1=u.divisors.sum id :=
    sum_erase_add _ id (Nat.one_mem_divisors.mpr (by omega : u≠0))
  have em : n.divisors.sum id=W*m.divisors.sum id := cop.sum_divisors_mul
  rw [em] at bal
  by_contra! notlt
  have w0 := Nat.mul_le_mul_left W notlt
  rw [←ed] at w0
  nlinarith

private theorem tri_sum (k e : ℕ) :
    (2^k*3^e : ℕ).divisors.sum id=(2^k : ℕ).divisors.sum id*(3^e : ℕ).divisors.sum id :=
  (((show Nat.Coprime 2 3 by decide).pow_right e).pow_left k).sum_divisors_mul

/- Divisors of 2^k * 3^e form a complete sequence when k is positive.
Add one layer 3^(e+1) times the binary block at each step. -/
set_option maxHeartbeats 1000000 in
theorem complete_three (k e : ℕ) (hk : 0 < k) :
    ∀ j ≤ (2^k*3^e : ℕ).divisors.sum id,
      ∃ T ⊆ (2^k*3^e : ℕ).divisors, T.sum id=j := by
  have b : ∀ j ≤ (2^k : ℕ).divisors.sum id, ∃ T ⊆ (2^k : ℕ).divisors, T.sum id=j := by
    intro j hj
    exact binary k j (by have := binary_sum k;omega)
  induction e with
  | zero => simpa using b
  | succ e ih =>
    let d := 3^(e+1)
    let S := (2^k*3^e : ℕ).divisors
    let W := (2^k : ℕ).divisors.sum id
    let U := (2^k : ℕ).divisors.image (d*·)
    have pd : 0 < d := by positivity
    have epos : 0 < (3:ℕ)^e := by positivity
    have room : d ≤ S.sum id := by
      have lhs : ({3^e} : Finset ℕ).sum id ≤ (3^e : ℕ).divisors.sum id :=
        sum_le_sum_of_subset (singleton_subset_iff.mpr (Nat.mem_divisors_self _ (by positivity)))
      rw [sum_singleton,id] at lhs
      have hi : 1 < (2:ℕ)^k := Nat.one_lt_two_pow_iff.mpr hk.ne'
      have ge : 3 ≤ W := by unfold W;have := binary_sum k;omega
      unfold S d
      rw [tri_sum,pow_succ']
      exact Nat.mul_le_mul ge lhs
    have su : S ⊆ (2^k*d).divisors := by
      intro i hi
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hi).trans
        (mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))),by positivity⟩
    have uu : U ⊆ (2^k*d).divisors := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      rw [mul_comm d]
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors hx) d,by positivity⟩
    have disj : Disjoint S U := by
      rw [disjoint_left]
      intro x hx ux
      obtain ⟨y,_,rfl⟩ := mem_image.mp ux
      have dvd := (dvd_mul_right d y).trans (Nat.dvd_of_mem_divisors hx)
      have c := ((show Nat.Coprime 3 2 by decide).pow_right k).pow_left (e+1)
      have h : d ∣ 3^e := c.dvd_of_dvd_mul_left dvd
      have := Nat.le_of_dvd epos h
      unfold d at this
      rw [pow_succ] at this
      omega
    have total : (2^k*d).divisors.sum id=S.sum id+d*W := by
      unfold S d W
      rw [tri_sum,tri_sum,Nat.sum_divisors_prime_pow Nat.prime_three,
        Nat.sum_divisors_prime_pow Nat.prime_three,sum_range_succ]
      dsimp only [id]
      ring
    obtain ⟨_,_,_,r⟩ := scaled _ d pd b
    intro j hj
    have lim : j ≤ S.sum id+d*W := hj.trans total.le
    let q := min W (j/d)
    have qW : q ≤ W := min_le_left _ _
    have qj : d*q ≤ j := (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
    have rem : j-d*q ≤ S.sum id := by
      unfold q
      rcases le_total W (j/d) with e|e
      · rw [min_eq_left e];omega
      · rw [min_eq_right e]
        have := Nat.mod_add_div j d
        have := Nat.mod_lt j pd
        omega
    obtain ⟨X,sx,hx⟩ := ih _ rem
    obtain ⟨Y,sy,hy⟩ := r q (by change q < W+1;omega)
    refine ⟨X ∪ Y,union_subset (sx.trans su) (sy.trans uu),?_⟩
    rw [sum_union (disj.mono sx sy),hx,hy]
    omega

/-- Replacing factors below a threshold by at least as many factors above it
can only increase a nonnegative product. -/
private theorem compare_products {R : Type} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {s t : Finset ℕ} {f : ℕ → R} {c : R}
    (one : 1 ≤ c) (size : s.card ≤ t.card)
    (pos : ∀ p ∈ s, 0 ≤ f p)
    (lhs : ∀ p ∈ s, p ∉ t → f p ≤ c)
    (rhs : ∀ p ∈ t, p ∉ s → c ≤ f p) :
    (∏ p ∈ s, f p) ≤ ∏ p ∈ t, f p := by
  rw [← prod_inter_mul_prod_sdiff s t f,← prod_inter_mul_prod_sdiff t s f,inter_comm t]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p h => pos p (mem_inter.mp h).1)
  calc
    _ ≤ ∏ _p ∈ s \ t, c := prod_le_prod
      (fun p h => pos p (mem_sdiff.mp h).1)
      (fun p h => lhs p (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
    _ ≤ ∏ _p ∈ t \ s, c := by
      rw [prod_const,prod_const]
      exact pow_le_pow_right₀ one (card_sdiff_le_card_sdiff_iff.mpr size)
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one.trans one)
      (fun p h => rhs p (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)

private theorem prime_ratios {s t : Finset ℕ} {lo hi : ℕ} (h : 1 < hi)
    (size : s.card ≤ t.card) (large : ∀ p ∈ s, p.Prime ∧ lo ≤ p)
    (input : ∀ p : Fin hi, (p:ℕ).Prime → lo ≤ (p:ℕ) → (p:ℕ) ∈ t)
    (output : ∀ p ∈ t, 1 < p ∧ p ≤ hi) :
    (∏ p ∈ s, (p:ℚ)/((p:ℚ)-1)) ≤ ∏ p ∈ t, (p:ℚ)/((p:ℚ)-1) := by
  have gt : 1 < (hi:ℚ) := by exact_mod_cast h
  have hh : 0 < (hi:ℚ)-1 := by linarith
  have pt (p : ℕ) (hp : p ∈ s) : 1 < (p:ℚ) := by exact_mod_cast (large p hp).1.one_lt
  refine compare_products (c:=(hi:ℚ)/(hi-1)) ((le_div_iff₀ hh).mpr (by linarith)) size ?_ ?_ ?_
  · intro p hp
    exact div_nonneg (by positivity) (by have := pt p hp;linarith)
  · intro p hp hn
    have ge : hi ≤ p := by
      by_contra! e
      exact hn (input ⟨p,e⟩ (large p hp).1 (large p hp).2)
    rw [div_le_div_iff₀ (by have := pt p hp;linarith) hh]
    linarith [show (hi:ℚ) ≤ p by exact_mod_cast ge]
  · intro p hp _
    have pl : 1 < (p:ℚ) := by exact_mod_cast (output p hp).1
    rw [div_le_div_iff₀ hh (by linarith)]
    linarith [show (p:ℚ) ≤ hi by exact_mod_cast (output p hp).2]

private theorem product_lower {s t : Finset ℕ} {lo hi : ℕ} (h : 1 ≤ hi)
    (size : t.card ≤ s.card) (large : ∀ p ∈ s, p.Prime ∧ lo ≤ p)
    (input : ∀ p : Fin hi, (p:ℕ).Prime → lo ≤ (p:ℕ) → (p:ℕ) ∈ t)
    (output : ∀ p ∈ t, p ≤ hi) :
    (∏ p ∈ t, p) ≤ ∏ p ∈ s, p := by
  refine compare_products h size (fun _ _ => Nat.zero_le _) (fun p hp _ => output p hp) ?_
  intro p hp hn
  by_contra! e
  exact hn (input ⟨p,e⟩ (large p hp).1 (large p hp).2)

set_option maxHeartbeats 1000000 in
private theorem abundant_few (s : Finset ℕ) (small : s.card ≤ 6)
    (lo : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    (∏ p ∈ s, (p:ℚ)/((p:ℚ)-1)) ≤ 2/1 := by
  let t : Finset ℕ := {5,7,11,13,17,19}
  refine (prime_ratios (t:=t) (hi:=19) (by decide)
    (small.trans (by decide +kernel)) lo (by decide +kernel) (by decide +kernel)).trans ?_
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem high_factors (s : Finset ℕ) (small : s.card ≤ 11)
    (lo : ∀ p ∈ s, p.Prime ∧ 20 ≤ p) :
    (∏ p ∈ s, (p:ℚ)/((p:ℚ)-1)) ≤ 4/3 := by
  let t : Finset ℕ := {23,29,31,37,41,43,47,53,59,61,67}
  refine (prime_ratios (t:=t) (hi:=67) (by decide)
    (small.trans (by decide +kernel)) lo (by decide +kernel) (by decide +kernel)).trans ?_
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem moderate_factors (s : Finset ℕ) (small : s.card ≤ 20)
    (lo : ∀ p ∈ s, p.Prime ∧ 9 ≤ p) :
    (∏ p ∈ s, (p:ℚ)/((p:ℚ)-1)) ≤ 17/9 := by
  let t : Finset ℕ := {11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89}
  refine (prime_ratios (t:=t) (hi:=89) (by decide)
    (small.trans (by decide +kernel)) lo (by decide +kernel) (by decide +kernel)).trans ?_
  decide +kernel
set_option maxHeartbeats 900000 in
private theorem sigma_upper {t a b : ℕ} (ht : t≠0)
    (hb : 0 < b) (large : ∀ p ∈ t.primeFactors, 5 ≤ p)
    (bound : (∏ p ∈ t.primeFactors, (p:ℚ)/((p:ℚ)-1)) ≤ (a:ℚ)/b) :
    b*t.divisors.sum id ≤ a*t := by
  let P (p : ℕ) := t.factorization p
  have upper (p : ℕ) (h : p ∈ t.primeFactors) :
      (∑ j ∈ range (P p+1), (p:ℚ)^j) ≤ ((p:ℚ)/(p-1))*(p:ℚ)^(P p) := by
    have gt : 1 < (p:ℚ) := by exact_mod_cast (show 1<p by have := large p h;omega)
    have geom (k : ℕ) : ((p:ℚ)-1)*(∑ j ∈ range (k+1), (p:ℚ)^j) + 1 = p*(p:ℚ)^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ,pow_succ]
        linear_combination ih
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : (0:ℚ)<p-1)]
    linarith [geom (P p)]
  have u := Finset.prod_le_prod (fun p h => sum_nonneg (fun _ _ => by positivity)) upper
  rw [prod_mul_distrib] at u
  have a : ∏ p ∈ t.primeFactors, (p:ℚ)^(P p) = (t:ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization ht).symm
  have bsum : (∏ p ∈ t.primeFactors, ∑ j ∈ range (P p+1), (p:ℚ)^j) =
      ((t.divisors.sum id : ℕ) : ℚ) := by
    have e : t.divisors.sum id = ∏ p ∈ t.primeFactors,
        ∑ j ∈ range (P p+1), p^j := by
      simpa [P,ArithmeticFunction.sigma_one_apply] using
        (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) ht)
    rw [e]
    push_cast
    rfl
  rw [a,bsum] at u
  have v := u.trans (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg t))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (b:ℚ)),mul_comm _ (b:ℚ)] at v
  exact_mod_cast v

private theorem thin {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (j : ℕ) :
    2*(p^j).divisors.sum id+1 ≤ 3*p^j := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have bound : 3*p^j ≤ p^(j+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ h3
    dsimp only [id] at ih ⊢
    omega

private theorem parts (m A : ℕ) (pos : m≠0) :
    ∃ t u : ℕ, m=t*u ∧ (∀ p : ℕ, p.Prime → p ∣ t → A<p) ∧
      ∀ p : ℕ, p.Prime → p ∣ u → p≤A := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases large : ∀ p : ℕ, p.Prime → p ∣ m → A<p
    · exact ⟨m,1,(mul_one m).symm,large,fun p hp dv =>
        (hp.ne_one (Nat.eq_one_of_dvd_one dv)).elim⟩
    push Not at large
    obtain ⟨p,hp,dv,lo⟩ := large
    obtain ⟨e,v,no,r⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos _ hp.ne_one
    have e0 : e ≠ 0 := by
      intro h
      rw [h,pow_zero,one_mul] at r
      exact no (r ▸ dv)
    have v0 : 0<v := by by_contra! h;exact no (by rw [show v=0 by omega];simp)
    have le : v < m := by
      rw [r]
      exact lt_mul_of_one_lt_left v0 (one_lt_pow₀ hp.one_lt e0)
    obtain ⟨t,u,eq,L,S⟩ := ih v le v0.ne'
    refine ⟨t,u*p^e,by rw [r,eq];ring,L,?_⟩
    intro a ha da
    rcases ha.dvd_mul.mp da with d|d
    · exact S _ ha d
    · have := (Nat.dvd_prime hp).mp (ha.dvd_of_dvd_pow d)
      rcases this with e|e
      · exact (ha.ne_one e).elim
      · exact e.symm ▸ lo

private theorem ratio {m t u : ℕ} (fac : m=t*u) (cop : t.Coprime u)
    (hu : 1 < u) (ineq : 2*t*u.divisors.sum id < m.divisors.sum id+t) :
    3*t < 2*t.divisors.sum id ∧
      (9 ≤ u → 17*t < 9*t.divisors.sum id) := by
  have eq : m.divisors.sum id=t.divisors.sum id*u.divisors.sum id := by
    rw [fac]; exact cop.sum_divisors_mul
  rw [eq] at ineq
  have one : ({u}:Finset ℕ).sum id ≤ u.divisors.sum id :=
    sum_le_sum_of_subset (singleton_subset_iff.mpr (Nat.mem_divisors_self u (by omega)))
  rw [sum_singleton,id] at one
  constructor
  · by_contra! le
    nlinarith [Nat.mul_le_mul_right (u.divisors.sum id) le, Nat.mul_le_mul_left t one]
  · intro large
    by_contra! le
    nlinarith [Nat.mul_le_mul_right (u.divisors.sum id) le, Nat.mul_le_mul_left t one]

private theorem extract {m A : ℕ} (hm : 1 < m) (odd : Odd m)
    (many : ∀ p j : ℕ, p.Prime → m ≠ p^j)
    (ob : ∀ t u : ℕ, 1<t → 1 < u → m=t*u →
      (∀ p : ℕ, p.Prime → p ∣ u → p≤A) →
      2*t*u.divisors.sum id < m.divisors.sum id+t) :
    ∃ t u : ℕ, 1<t ∧ m=t*u ∧ t.Coprime u ∧
      (∀ p : ℕ, p.Prime → p ∣ t → A<p) ∧
      (1 < u → 3*t < 2*t.divisors.sum id ∧
        (9 ≤ u → 17*t < 9*t.divisors.sum id)) := by
  obtain ⟨t,u,fac,big,small⟩ := parts m A (by omega)
  have ht : 0<t := by
    by_contra! h
    rw [show t=0 by omega,zero_mul] at fac
    omega
  by_cases e : t=1
  · rw [e,one_mul] at fac
    subst u
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
    obtain ⟨j,v,vp,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m≠0 by omega) _ hp.ne_one
    have j0 : j≠0 := by
      intro h
      rw [h,pow_zero,one_mul] at f
      exact vp (f ▸ dv)
    have vv : 1 < v := by
      have v0 : v≠0 := by intro z;rw [z,mul_zero] at f;omega
      have v1 : v≠1 := by intro z;rw [z,mul_one] at f;exact many _ _ hp f
      omega
    have pc := (hp.coprime_iff_not_dvd.mpr vp).pow_left j
    have ineq := ob _ _ (one_lt_pow₀ hp.one_lt j0) vv f
      (fun a ha d => small a ha (d.trans ⟨p^j,by rw [f,mul_comm]⟩))
    have b := thin hp (hp.odd_iff.mp (odd.of_dvd_nat dv)) j
    have c := (ratio f pc vv ineq).1
    omega
  have cp : t.Coprime u :=
    Nat.coprime_of_dvd fun p hp pt pu => (big p hp pt).not_ge (small p hp pu)
  exact ⟨t,u,by omega,fac,cp,big,fun g => ratio fac cp g (ob t u (by omega) g fac small)⟩

private theorem nine {m t u : ℕ} (odd : Odd m) (sq : IsSquare m)
    (fac : m=t*u) (cop : t.Coprime u) (ne : u≠1) : 9 ≤ u := by
  have dv : u ∣ m := ⟨t,by rw [fac,mul_comm]⟩
  have ho := Nat.odd_iff.mp (odd.of_dvd_nat dv)
  by_contra! l
  have hp : u.Prime := by
    rcases (show u=3 ∨ u=5 ∨ u=7 by omega) with h|h|h <;> rw [h] <;> decide
  obtain ⟨b,hb⟩ := sq
  have hd : u ∣ b*b := hb ▸ dv
  have w := (hp.dvd_mul.mp hd).elim id id
  have ut : u ∣ t := by
    have d : u*u ∣ u*t := by rw [mul_comm u t,←fac,hb];exact mul_dvd_mul w w
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos d
  exact ne (Nat.eq_one_of_dvd_coprimes cop ut dvd_rfl)

private theorem four_thirds {p : ℕ} (hp : p.Prime) (lo : 4 ≤ p) (e : ℕ) :
    3*(p^e).divisors.sum id+1 ≤ 4*p^e := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ]
    have h : 4*p^e≤p^(e+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ lo
    dsimp only [id] at ih ⊢
    omega

set_option maxHeartbeats 1600000 in
theorem many_three {k m : ℕ} (hk : 0 < k) (hm : 1 < m) (odd : Odd m) (sq : IsSquare m)
    (multi : ∀ p j : ℕ, p.Prime → m ≠ p^j)
    (ab : 2*m < m.divisors.sum id) (three : 3 ∣ m) (ha : a (2^k*m)=1) :
    12 ≤ (m.primeFactors.filter fun p => 13*2^k-6 < p).card := by
  by_contra! small
  obtain ⟨e,v,no,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m≠0 by omega) 3 (by decide)
  have pos : 1 < v := by
    have v0 : v≠0 := by intro z;rw [z,mul_zero] at f;omega
    have v1 : v≠1 := by intro z;rw [z,mul_one] at f;exact multi _ _ Nat.prime_three f
    omega
  have ex : 2≤e := by
    obtain ⟨b,hb⟩ := sq
    have d := ((Nat.prime_three).dvd_mul.mp (show 3 ∣ b*b from hb ▸ three)).elim id id
    have d9 : 3*3 ∣ m := by rw [hb];exact mul_dvd_mul d d
    by_contra! lt
    interval_cases e
    · rw [pow_zero,one_mul] at f
      exact no (f ▸ three)
    · rw [f,pow_one] at d9
      exact no (Nat.dvd_of_mul_dvd_mul_left (by decide) d9)
  have dv : v ∣ m := ⟨3^e,by rw [f,mul_comm]⟩
  have ov := odd.of_dvd_nat dv
  have cp : Nat.Coprime (3^e) v := (Nat.prime_three.coprime_iff_not_dvd.mpr no).pow_left _
  have f4 : 4*v < 3*v.divisors.sum id := by
    have sig : m.divisors.sum id=(3^e : ℕ).divisors.sum id*v.divisors.sum id := by
      rw [f];exact cp.sum_divisors_mul
    have lim := thin Nat.prime_three (by decide) e
    rw [sig,f] at ab
    by_contra! fail
    have w : 2*(3^e : ℕ).divisors.sum id ≤ 3*3^e := by omega
    linarith only [ab,Nat.mul_le_mul_left (3^e) fail,
      Nat.mul_le_mul_right (v.divisors.sum id) w]
  have manyv : ∀ p j : ℕ, p.Prime → v≠p^j := by
    intro p j hp eq
    have j0 : j≠0 := by intro z;rw [z,pow_zero] at eq;omega
    have d : p ∣ v := by rw [eq];exact dvd_pow_self _ j0
    have ne : p≠3 := fun z => no (z ▸ d)
    have hh := Nat.odd_iff.mp (ov.of_dvd_nat d)
    have := hp.two_le
    have ub := four_thirds hp (by omega) j
    rw [eq] at f4
    omega
  let M := 2^k*3^e
  let A := 13*2^k-6
  have hk' : 1 < (2:ℕ)^k := Nat.one_lt_two_pow_iff.mpr hk.ne'
  have A20 : 20 ≤ A := by unfold A;omega
  have mp : 1 < M := one_lt_mul_of_lt_of_le hk' (by exact (show 0 < (3:ℕ)^e by positivity))
  have hW : 2*A ≤ M.divisors.sum id+1 := by
    have s : (3^2 : ℕ).divisors ⊆ (3^e : ℕ).divisors := by
      intro i hi
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hi).trans
        (pow_dvd_pow _ ex),by positivity⟩
    have h13 : 13 ≤ (3^e : ℕ).divisors.sum id :=
      le_trans (by decide : 13 ≤ (3^2 : ℕ).divisors.sum id) (sum_le_sum_of_subset s)
    have zz := Nat.mul_le_mul_left ((2^k : ℕ).divisors.sum id) h13
    unfold M A
    rw [tri_sum]
    have := binary_sum k
    omega
  have co : M.Coprime v := ((Nat.coprime_two_left.mpr ov).pow_left k).mul_left cp
  have ha' : a (M*v)=1 := by rw [f,←mul_assoc] at ha;exact ha
  have ev : 2 ∣ M := dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') _
  obtain ⟨t,u,ht,fac,_,big,ineq⟩ := extract (A:=A) pos ov manyv
    (fun t u ht hu eq h => weight mp ev pos ov co (complete_three k e hk)
      ha' t u ht hu eq (fun p hp d => by have := h _ hp d;omega))
  have dt : t ∣ v := ⟨u,fac⟩
  have beyond (p : ℕ) (ph : p ∈ t.primeFactors) := big p
    (Nat.prime_of_mem_primeFactors ph) (Nat.dvd_of_mem_primeFactors ph)
  have sub : t.primeFactors ⊆ m.primeFactors.filter fun p => 13*2^k-6 < p := by
    intro p ph
    exact mem_filter.mpr ⟨Nat.primeFactors_mono (dt.trans dv) (by omega) ph,beyond p ph⟩
  have ct : t.primeFactors.card ≤ 11 := le_trans (card_le_card sub) (by omega)
  have b := high_factors _ ct (fun p h => ⟨Nat.prime_of_mem_primeFactors h,by have := beyond p h;omega⟩)
  have le := sigma_upper (a:=4) (b:=3) (by omega : t≠0) (by decide)
    (fun p h => by have := beyond p h;omega) (by simpa only [Nat.cast_ofNat] using b)
  by_cases h : u=1
  · rw [h,mul_one] at fac
    rw [←fac] at le
    omega
  have u0 : u≠0 := by intro g; rw [g,mul_zero] at fac;omega
  have := (ineq (by omega)).1
  omega

theorem many_small {m : ℕ} (hm : 1 < m) (odd : Odd m)
    (ab : 2*m < m.divisors.sum id) (no : ¬3 ∣ m) :
    7 ≤ (m.primeFactors.filter fun p => 4 < p).card := by
  have large (p) (ph : p ∈ m.primeFactors) : 5 ≤ p := by
    have d := Nat.dvd_of_mem_primeFactors ph
    have := Nat.odd_iff.mp (odd.of_dvd_nat d)
    have ne : p ≠ 3 := fun z => no (z ▸ d)
    have := (Nat.prime_of_mem_primeFactors ph).two_le
    omega
  by_contra! small
  have ct : m.primeFactors.card ≤ 6 := by
    refine le_trans (card_le_card ?_) (show (m.primeFactors.filter fun p => 4<p).card ≤ 6 by omega)
    intro p ph
    exact mem_filter.mpr ⟨ph,large p ph⟩
  have b := abundant_few _ ct (fun p h => ⟨Nat.prime_of_mem_primeFactors h,large _ h⟩)
  have le := sigma_upper (a:=2) (b:=1) (by omega : m≠0) (by decide) large
    (by simpa only [Nat.cast_ofNat,Nat.cast_one] using b)
  omega

theorem many_large {k m : ℕ} (hk : 3 ≤ k) (hm : 1 < m) (odd : Odd m)
    (sq : IsSquare m) (multi : ∀ p j : ℕ, p.Prime → m ≠ p^j)
    (ab : 2*m < m.divisors.sum id)
    (ha : a (2^k*m)=1) :
    21 ≤ (m.primeFactors.filter fun p => 2^k < p).card := by
  by_contra! small
  have hk0 : 0 < k := by omega
  have eight : (2:ℕ)^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have pos : 1 < (2:ℕ)^k := Nat.one_lt_two_pow_iff.mpr hk0.ne'
  have table : ∀ j ≤ (2^k : ℕ).divisors.sum id, ∃ T ⊆ (2^k : ℕ).divisors, T.sum id=j := by
    intro j hj
    exact binary k j (by have := binary_sum k;omega)
  have co := (Nat.coprime_two_left.mpr odd).pow_left k
  obtain ⟨t,u,ht,fac,cp,big,ineq⟩ := extract (A:=2^k) hm odd multi
    (fun t u ht hu eq h => weight pos (dvd_pow_self _ hk0.ne') hm odd co table ha t u ht hu eq
      (fun p hp d => by have := h _ hp d;have := binary_sum k;omega))
  have dv : t ∣ m := ⟨u,fac⟩
  have valid (p : ℕ) (ph : p ∈ t.primeFactors) := big p
    (Nat.prime_of_mem_primeFactors ph) (Nat.dvd_of_mem_primeFactors ph)
  have large (p) (ph : p ∈ t.primeFactors) : 9 ≤ p := by
    have gt := valid p ph
    omega
  have ct : t.primeFactors.card ≤ 20 := by
    refine le_trans (card_le_card ?_) (show (m.primeFactors.filter fun p => 2^k<p).card ≤ 20 by omega)
    intro p ph
    exact mem_filter.mpr ⟨Nat.primeFactors_mono dv (by omega) ph,valid p ph⟩
  have bound := moderate_factors _ ct fun p h => ⟨Nat.prime_of_mem_primeFactors h,large _ h⟩
  have le := sigma_upper (a:=17) (b:=9) (by omega : t≠0) (by decide) (fun p h => by have := large p h;omega)
    (by simpa only [Nat.cast_ofNat] using bound)
  by_cases e : u=1
  · rw [e,mul_one] at fac
    rw [←fac] at le
    omega
  have hi := nine odd sq fac cp e
  exact (ineq (by omega)).2 hi |>.not_ge le

private theorem size_bound {m A B : ℕ} {t : Finset ℕ} (hm : 1 < m)
    (sq : IsSquare m) (hB : 1 ≤ B)
    (ct : t.card ≤ (m.primeFactors.filter fun p => A < p).card)
    (inp : ∀ p : Fin B, (p:ℕ).Prime → A+1 ≤ (p:ℕ) → (p:ℕ) ∈ t)
    (out : ∀ p ∈ t, p ≤ B) :
    (∏ p ∈ t, p)^2 ≤ m := by
  let s := m.primeFactors.filter fun p => A < p
  have lower := product_lower hB ct (fun _ e =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp e).1,(mem_filter.mp e).2⟩) inp out
  obtain ⟨y,hy⟩ := sq
  have pos : 0 < y := by by_contra! h;rw [show y=0 by omega,zero_mul] at hy;omega
  have sub : s ⊆ y.primeFactors := by
    intro p h
    have e := (mem_filter.mp h).1
    have pr := Nat.prime_of_mem_primeFactors e
    have d := Nat.dvd_of_mem_primeFactors e
    rw [hy] at d
    exact Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp d).elim id id,pos.ne'⟩
  have dvd : (∏ p ∈ s,p) ∣ y := (prod_dvd_prod_of_subset s y.primeFactors (fun p => p) sub).trans
    (Nat.prod_primeFactors_dvd y)
  have w := lower.trans (Nat.le_of_dvd pos dvd)
  rw [hy,pow_two]
  exact Nat.mul_le_mul w w

set_option maxHeartbeats 1200000 in
private theorem floor1 {m A : ℕ} (hm : 1 < m) (sq : IsSquare m)
    (ha : 20 ≤ A) (ct : 12 ≤ (m.primeFactors.filter fun p => A < p).card) :
    3308724288153581660635510494058972905961 ≤ m := by
  let t : Finset ℕ := {23,29,31,37,41,43,47,53,59,61,67,71}
  have le : t.card ≤ (m.primeFactors.filter fun p => 20 < p).card := by
    refine le_trans (show t.card ≤ 12 by decide +kernel) (ct.trans (card_le_card ?_))
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,ha.trans_lt (mem_filter.mp hp).2⟩
  exact le_trans (by decide +kernel : 3308724288153581660635510494058972905961 ≤ (∏ p ∈ t, p)^2)
    (size_bound (B:=71) hm sq (by decide) le (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1200000 in
private theorem floor2 {m A : ℕ} (hm : 1 < m) (sq : IsSquare m)
    (ha : 4 ≤ A) (ct : 7 ≤ (m.primeFactors.filter fun p => A < p).card) :
    1382511906801025 ≤ m := by
  let t : Finset ℕ := {5,7,11,13,17,19,23}
  have le : t.card ≤ (m.primeFactors.filter fun p => 4 < p).card := by
    refine le_trans (show t.card ≤ 7 by decide +kernel) (ct.trans (card_le_card ?_))
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,ha.trans_lt (mem_filter.mp hp).2⟩
  exact le_trans (by decide +kernel : 1382511906801025 ≤ (∏ p ∈ t, p)^2)
    (size_bound (B:=23) hm sq (by decide) le (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1200000 in
private theorem floor3 {m A : ℕ} (hm : 1 < m) (sq : IsSquare m)
    (ha : 8 ≤ A) (ct : 21 ≤ (m.primeFactors.filter fun p => A < p).card) :
    120536136879181028275917507552308234524376627510960757059061829251289 ≤ m := by
  let t : Finset ℕ := {11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}
  have le : t.card ≤ (m.primeFactors.filter fun p => 8 < p).card := by
    refine le_trans (show t.card ≤ 21 by decide +kernel) (ct.trans (card_le_card ?_))
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,ha.trans_lt (mem_filter.mp hp).2⟩
  exact le_trans (by decide +kernel : 120536136879181028275917507552308234524376627510960757059061829251289 ≤ (∏ p ∈ t, p)^2)
    (size_bound (B:=97) hm sq (by decide) le (by decide +kernel) (by decide +kernel))

/-- In particular there is no unique partition below this bound for
even numbers whose odd part is abundant. No residual hypothesis is used. -/
theorem lower_bound {k m : ℕ} (hk : 0 < k) (hm : 1 < m) (ho : Odd m)
    (ab : 2*m < m.divisors.sum id) (ha : a (2^k*m)=1) :
    1382511906801025 ≤ m ∧ 2765023813602050 ≤ 2^k*m := by
  obtain ⟨sq,multi,_⟩ := OMA.R_oeis_a379505_R1_H1_R2.necessary hm ho ha
  have e : 1 < (2:ℕ)^k := Nat.one_lt_two_pow_iff.mpr hk.ne'
  have v : 1382511906801025 ≤ m := by
    by_cases d : 3 ∣ m
    · have c := many_three hk hm ho sq multi ab d ha
      exact le_trans (by decide) (floor1 hm sq (by omega) c)
    exact floor2 hm sq (by decide) (many_small hm ho ab d)
  exact ⟨v,Nat.mul_le_mul (show 2 ≤ 2^k from e) v⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a379505_R1_H1_R2.H2 := by
  intro three small large k m hk hm ho sq multi ab ha
  by_cases d : 3 ∣ m
  · have c := many_three hk hm ho sq multi ab d ha
    have := Nat.one_lt_two_pow_iff.mpr hk.ne'
    exact three k m hk hm ho sq multi ab d c (floor1 hm sq (by omega) c) ha
  by_cases l : k ≤ 2
  · have c := many_small hm ho ab d
    exact small k m hk l hm ho sq multi ab d c (floor2 hm sq (by decide) c) ha
  have h3 : 3 ≤ k := by omega
  have c := many_large h3 hm ho sq multi ab ha
  have ge : (2:ℕ)^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) h3
  exact large k m h3 hm ho sq multi ab d c (floor3 hm sq ge c) ha

end OMA.R_oeis_a379505_R1_H1_R2_H2_R1
