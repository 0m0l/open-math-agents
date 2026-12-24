import OMAReductions.R_oeis_a379505_R1_H1_R2
import Mathlib

-- Reduction oeis-a379505.R1.H1.R2.H3.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A379505
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351599
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352297

/-!
# Leading prime factors of a deficient odd part

Write n = A m with A = 2^k, k > 0 and m odd, deficient and square.
Let p be the least prime factor of m and write m = p^(j+2) v, p ∤ v.
Here v > 1, and q and s denote its least prime and its number of distinct
prime factors. The parent reduction already gave A < p under uniqueness.

I extend the block exchange of the abundant case to a one-sided transfer.
If p < 2A, the block below the top must contribute at least (2A-p)m/p.
Also M = A p^(j+2) has complete divisor subset sums. Applying a second
exchange to M and v gives 2q > σ(M)+1. Combining these restrictions with
q (σ(v)-v) ≤ s σ(v) gives the new lower bounds on s, in particular s ≥ A.
The covering inequality follows by grouping proper divisors according to
a prime factor of the complementary divisor.

If 2A < p, that same inequality and the geometric sum for p give
(p-2A)q < 2A(p-1)s and p < 2A(s+1). For k ≤ 2 and s = 1 these conditions
leave nine triples (k,p,q), still with unbounded positive even exponents.
All three residual statements concern infinite families.
-/

namespace OMA.R_oeis_a379505_R1_H1_R2_H3_R1

open Finset ArithmeticFunction OMA.S_oeis_a379505

/-- A prime in the intermediate interval forces a large, many-prime tail. -/
def H1 : Prop :=
  ∀ k p j v : ℕ, 0 < k → p.Prime → 2^k < p → p < 2*2^k →
    Even j → 1 < v → Odd v → IsSquare v → p < v.minFac →
    (p^(j+2)*v).divisors.sum id < 2*(p^(j+2)*v) →
    (2*2^k-1)*(p^(j+2)).divisors.sum id+1 < 2*v.minFac →
    2^k ≤ v.primeFactors.card →
    p*((2*2^k-p)*(p^(j+1)-(p^j).divisors.sum id)+1) < (2*p+1)*v.primeFactors.card →
    a (2^k*(p^(j+2)*v)) ≠ 1

/-- Just nine possible triples (k,p,q), with both exponents unbounded. -/
def H2 : Prop :=
  ∀ k p q i l : ℕ, 0 < k → k ≤ 2 → p.Prime → q.Prime →
    2*2^k < p → p < q → p < 2*2^k*2 → (p-2*2^k)*q < 2*2^k*(p-1) →
    a (2^k*(p^(i+i+2)*q^(l+l+2))) ≠ 1

/-- With no intermediate prime, both leading primes satisfy upper bounds. -/
def H3 : Prop :=
  ∀ k p j v : ℕ, 0 < k → p.Prime → 2*2^k < p →
    Even j → 1 < v → Odd v → IsSquare v → p < v.minFac →
    (p^(j+2)*v).divisors.sum id < 2*(p^(j+2)*v) →
    2*(2^k*(p^(j+2)*v)) ≤ (2*2^k-1)*(p^(j+2)*v).divisors.sum id+1 →
    (3 ≤ k ∨ 2 ≤ v.primeFactors.card) →
    p < 2*2^k*(v.primeFactors.card+1) →
    (p-2*2^k)*v.minFac < 2*2^k*(p-1)*v.primeFactors.card →
    a (2^k*(p^(j+2)*v)) ≠ 1

/-- Cover the proper divisors of v by the sets of divisors of v/p.
Multiplication by p embeds each set back into the divisors of v. -/
theorem cover {v Q : ℕ} (hv : 1 < v) (lo : ∀ p ∈ v.primeFactors, Q ≤ p) :
    Q * (v.divisors.sum id - v) ≤ v.primeFactors.card * v.divisors.sum id := by
  let D := v.divisors.erase v
  let f := fun (p d : ℕ) => if p*d ∣ v then d else 0
  have mem (d) (hd : d ∈ D) : ∃ p ∈ v.primeFactors, p*d ∣ v := by
    obtain ⟨ne,dv⟩ := mem_erase.mp hd
    obtain ⟨x,hx⟩ := Nat.dvd_of_mem_divisors dv
    have np : x ≠ 1 := by intro h;rw [h,mul_one] at hx;exact ne hx.symm
    obtain ⟨p,hp,px⟩ := Nat.exists_prime_and_dvd np
    have pd : p*d ∣ v := by rw [hx,mul_comm p];exact mul_dvd_mul_left d px
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right p d).trans pd,by omega⟩,pd⟩
  have top : D.sum id ≤ ∑ d ∈ D, ∑ p ∈ v.primeFactors, f p d := by
    refine sum_le_sum ?_
    intro d hd
    obtain ⟨p,hp,dv⟩ := mem d hd
    refine le_trans ?_ (single_le_sum (f:=fun p => f p d) (fun _ _ => Nat.zero_le _) hp)
    simp only [f,id,if_pos dv,le_refl]
  have row (p) (h : p ∈ v.primeFactors) : Q*(∑ d ∈ D, f p d) ≤ v.divisors.sum id := by
    let U := D.filter (fun d => p*d ∣ v)
    have sub : U.image (p*·) ⊆ v.divisors := by
      intro i hi
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,by omega⟩
    have pos := (Nat.prime_of_mem_primeFactors h).pos
    have inj : Function.Injective (fun d => p*d) := fun _ _ e => Nat.eq_of_mul_eq_mul_left pos e
    have u := sum_le_sum_of_subset (f:=id) sub
    rw [sum_image inj.injOn] at u
    refine le_trans (Nat.mul_le_mul_right _ (lo p h)) ?_
    unfold f
    rw [←sum_filter,mul_sum]
    exact u
  have ed : D.sum id+v=v.divisors.sum id := sum_erase_add _ id
    (Nat.mem_divisors_self _ (by omega : v≠0))
  have eq : v.divisors.sum id - v = D.sum id := by omega
  rw [sum_comm] at top
  rw [eq]
  refine (Nat.mul_le_mul_left _ top).trans ?_
  rw [mul_sum]
  exact (sum_le_sum row).trans (by rw [sum_const,smul_eq_mul])

private theorem geom {p : ℕ} (pr : p.Prime) (e : ℕ) :
    (p-1)*(p^e).divisors.sum id+1=p*p^e := by
  rw [Nat.sum_divisors_prime_pow pr]
  induction e with
  | zero => simp;have := pr.two_le;omega
  | succ e ih =>
    rw [sum_range_succ,mul_add]
    dsimp only [id] at *
    have := Nat.sub_add_cancel (show 1 ≤ p from pr.pos)
    have z := congrArg (· * p^(e+1)) this
    rw [add_mul,one_mul] at z
    rw [← pow_succ'] at ih
    omega

/- In the large least-prime case even the second prime must be small
relative to the number of remaining prime divisors. -/
set_option maxHeartbeats 750000 in
theorem second_prime {A p e v : ℕ} (hA : 1 < A)
    (pr : p.Prime) (gt : 2*A < p) (hv : 1 < v) (le : p ≤ v)
    (limit : 2*(A*(p^e*v)) ≤ (2*A-1)*((p^e).divisors.sum id*v.divisors.sum id)+1) :
    (p-2*A)*v.minFac < 2*A*(p-1)*v.primeFactors.card := by
  let V := v.divisors.sum id
  let S := (p^e).divisors.sum id
  have hV : v ≤ V := by
    have x : ({v}:Finset ℕ).sum id ≤ V := sum_le_sum_of_subset
      (singleton_subset_iff.mpr (Nat.mem_divisors_self _ (by omega)))
    rw [sum_singleton,id] at x
    exact x
  have w : (p-1)*S+1=p*p^e := geom pr e
  have l : p-1 < (2*A-1)*V := by have := Nat.mul_le_mul_right V (by omega : 1 ≤ 2*A-1);omega
  change 2*(A*(p^e*v)) ≤ (2*A-1)*(S*V)+1 at limit
  have high : (2*A*(p-1))*v < (2*A-1)*p*V := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p^e)
    have z := Nat.mul_le_mul_left (p-1) limit
    have y := congrArg (fun a => (2*A-1)*a*V) w
    linarith only [l,z,y]
  have b := cover (Q:=v.minFac) hv (fun p h => Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactors h).two_le (Nat.dvd_of_mem_primeFactors h))
  change v.minFac*(V-v) ≤ _*V at b
  have h : (p-2*A)*V < 2*A*(p-1)*(V-v) := by
    have c := congrArg (· * V) (Nat.sub_add_cancel (show 2*A ≤ p by omega))
    have d := congrArg (fun t => 2*A*t*V) (Nat.sub_add_cancel pr.pos)
    have y := congrArg (2*A*(p-1)*·) (Nat.sub_add_cancel hV)
    have e := congrArg (fun t => t*p*V) (Nat.sub_add_cancel (by omega : 1 ≤ 2*A))
    linarith only [high,c,d,y,e]
  have g := Nat.mul_lt_mul_of_pos_left h (Nat.minFac_pos v)
  apply Nat.lt_of_mul_lt_mul_right (a:=V)
  linarith only [g,Nat.mul_le_mul_left (2*A*(p-1)) b]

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
    (ratio : u=v*p) (pu : 0 < u)
    (du : u ∣ (S ∩ U).sum id) (dv : v ∣ (S ∩ V).sum id)
    (hu : ∀ j < h, ∃ A ⊆ U, A.sum id=u*j)
    (hv : ∀ j < h, ∃ A ⊆ V, A.sum id=v*j)
    (lo : 0 < (S ∩ U).sum id) (hi : (S ∩ U).sum id < u*h)
    (top : (S ∩ V).sum id < v*h) :
    (2*p ≤ h → (S ∩ U).sum id + u = u*h) ∧ v*(h-p) ≤ (S ∩ V).sum id := by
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
    · have sm : 2*p ≤ h := by
        by_contra fail
        exact bad ⟨fun sm => (fail sm).elim,Nat.mul_le_mul_left _ (by omega)⟩
      have e : i+1 < h := by
        by_contra! fail
        apply bad
        refine ⟨fun _ => ?_,Nat.mul_le_mul_left _ (by omega)⟩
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
    (hd : 1 < d) (hp : 1 < p) (dvd : d*p ∣ m)
    (touched : 0 < (S ∩ M.divisors.image (d*p*·)).sum id) :
    (2*p ≤ M.divisors.sum id+1 →
      (S ∩ M.divisors.image (d*p*·)).sum id=(d*p)*M.divisors.sum id) ∧
    d*(M.divisors.sum id+1-p) ≤ (S ∩ M.divisors.image (d*·)).sum id := by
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
    (show d*p=d*p from rfl) (by omega) (du S) (dv S) au av touched
    (by change (S ∩ U).sum id < _;rw [mul_add,mul_one];omega)
    (by change (S ∩ V).sum id < _;rw [mul_add,mul_one];omega)
  refine ⟨fun small => ?_, f.2⟩
  have w := f.1 small
  rw [mul_add,mul_one] at w
  omega

private theorem power_sum {p : ℕ} (co : Nat.Coprime 2 p) (k e : ℕ) :
    (2^k*p^e : ℕ).divisors.sum id=(2^k : ℕ).divisors.sum id*(p^e : ℕ).divisors.sum id :=
  ((co.pow_right e).pow_left k).sum_divisors_mul

/- Divisors of 2^k * p^e form a complete sequence when k > 0 and p < 2^(k+1).
Add one layer p^(e+1) times the binary block at each step. -/
set_option maxHeartbeats 1000000 in
theorem complete_power {p : ℕ} (pr : p.Prime) (co : Nat.Coprime 2 p) (k e : ℕ)
    (hk : 0 < k) (small : p < 2*2^k) :
    ∀ j ≤ (2^k*p^e : ℕ).divisors.sum id,
      ∃ T ⊆ (2^k*p^e : ℕ).divisors, T.sum id=j := by
  have b : ∀ j ≤ (2^k : ℕ).divisors.sum id, ∃ T ⊆ (2^k : ℕ).divisors, T.sum id=j := by
    intro j hj
    exact binary k j (by have := binary_sum k;omega)
  have pp := pr.pos
  induction e with
  | zero => simpa using b
  | succ e ih =>
    let d := p^(e+1)
    let S := (2^k*p^e : ℕ).divisors
    let W := (2^k : ℕ).divisors.sum id
    let U := (2^k : ℕ).divisors.image (d*·)
    have pd : 0 < d := by positivity
    have epos : 0 < p^e := by positivity
    have room : d ≤ S.sum id := by
      have lhs : ({p^e} : Finset ℕ).sum id ≤ (p^e : ℕ).divisors.sum id :=
        sum_le_sum_of_subset (singleton_subset_iff.mpr (Nat.mem_divisors_self _ (by positivity)))
      rw [sum_singleton,id] at lhs
      have hi : 1 < (2:ℕ)^k := Nat.one_lt_two_pow_iff.mpr hk.ne'
      have ge : p ≤ W := by unfold W;have := binary_sum k;omega
      unfold S d
      rw [power_sum co,pow_succ']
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
      have c := (co.symm.pow_right k).pow_left (e+1)
      have h : d ∣ p^e := c.dvd_of_dvd_mul_left dvd
      have := Nat.le_of_dvd epos h
      unfold d at this
      rw [pow_succ] at this
      exact (lt_mul_of_one_lt_right epos pr.one_lt).not_ge this
    have total : (2^k*d).divisors.sum id=S.sum id+d*W := by
      unfold S d W
      rw [power_sum co,power_sum co,Nat.sum_divisors_prime_pow pr,
        Nat.sum_divisors_prime_pow pr,sum_range_succ]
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

/-- The binary carry argument for two blocks extends to a one-sided
exchange even when 2p is larger than the number of available coefficients. -/
theorem top_block {M v d p : ℕ} (hM : 1 < M) (ev : 2 ∣ M)
    (hv : 1 < v) (odd : Odd v) (co : M.Coprime v)
    (complete : ∀ j ≤ M.divisors.sum id, ∃ T ⊆ M.divisors, T.sum id=j)
    (hd : 1 < d) (hp : 1 < p) (e : v=d*p)
    (ha : a (M*v)=1) :
    let W := M.divisors.sum id
    2*(M*v+d*(W+1-p)) ≤ W*v.divisors.sum id+1 ∧
    (v.divisors.sum id < 2*v → W+1 < 2*p) := by
  intro W
  let n := M*v
  have hn : 1 < n := one_lt_mul_of_lt_of_le hM (by omega)
  obtain ⟨q,S,q2,sub,top,bal,uniq⟩ := OMA.R_oeis_a379505_R1_H1_R2.rigid hn ha
  let U := M.divisors.image (v*·)
  let V := M.divisors.image (d*·)
  have nu : n ∈ U := mem_image.mpr ⟨M,Nat.mem_divisors_self _ (by omega),mul_comm _ _⟩
  have lo : ({n}:Finset ℕ).sum id ≤ (S ∩ U).sum id :=
    sum_le_sum_of_subset (singleton_subset_iff.mpr (mem_inter.mpr ⟨top,nu⟩))
  rw [sum_singleton,id] at lo
  have ds : Disjoint U V := disjoint_blocks co dvd_rfl ⟨p,e⟩
    (show v≠d by rw [e];exact ne_of_gt (lt_mul_of_one_lt_right (by omega) hp))
  have cap := forced (n:=n) (d:=d) (p:=p) rfl hM ev hv odd co complete q2 sub bal uniq
    hd hp (dvd_of_eq e.symm) (by rw [←e];exact lt_of_lt_of_le (by omega : 0 < n) lo)
  have prod : n.divisors.sum id=W*v.divisors.sum id := co.sum_divisors_mul
  rw [prod] at bal
  constructor
  · have size : (insert n (S ∩ V)).sum id ≤ S.sum id :=
      sum_le_sum_of_subset (insert_subset top inter_subset_left)
    have miss : n ∉ S ∩ V := fun h => disjoint_left.mp ds nu (mem_inter.mp h).2
    rw [sum_insert miss] at size
    change n+(S ∩ V).sum id ≤ S.sum id at size
    have pay : d*(W+1-p) ≤ (S ∩ V).sum id := cap.2
    change 2*(n+_) ≤ _
    omega
  intro low
  by_contra! h
  have all := cap.1 h
  rw [←e] at all
  have weigh : v*W ≤ S.sum id := by rw [← show (S ∩ U).sum id=v*W from all];exact sum_le_sum_of_subset inter_subset_left
  have ge : 1 < W := by
    have b : ({M}:Finset ℕ).sum id ≤ W :=
      sum_le_sum_of_subset (singleton_subset_iff.mpr (Nat.mem_divisors_self M (by omega)))
    rw [sum_singleton,id] at b
    omega
  linarith only [weigh,bal,Nat.zero_le q,ge,Nat.mul_le_mul_left W low]

private theorem charge {v W p E : ℕ} (hv : 1 < v) (pp : 0 < p)
    (large : W+1 < 2*v.minFac)
    (part : 2*p*E ≤ W)
    (cost : (W+E)*v ≤ W*v.divisors.sum id+1) :
    p*E < (2*p+1)*v.primeFactors.card := by
  let V := v.divisors.sum id
  let s := v.primeFactors.card
  let d := V-v
  have big : v+1 ≤ V := by
    have sub : ({v,1}:Finset ℕ) ⊆ v.divisors :=
      insert_subset (Nat.mem_divisors_self _ (by omega))
        (singleton_subset_iff.mpr (Nat.one_mem_divisors.mpr (by omega)))
    have h := sum_le_sum_of_subset (f:=id) sub
    rw [sum_insert (by simp [show v≠1 by omega]),sum_singleton,id,id] at h
    exact h
  have c : v.minFac*d ≤ s*V := cover hv fun t h => Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactors h).two_le (Nat.dvd_of_mem_primeFactors h)
  change (W+E)*v ≤ W*V+1 at cost
  have ed : d+v=V := Nat.sub_add_cancel (by omega)
  have hd : 1 ≤ d := by omega
  have w : W*d+2 ≤ 2*s*V := by
    have u := Nat.mul_le_mul_right d (show W+2 ≤ 2*v.minFac by omega)
    linarith only [u,c,hd]
  have b : E*v < 2*s*V := by
    have h := congrArg (W*·) ed
    linarith only [w,cost,h]
  have z := Nat.mul_lt_mul_of_pos_left b pp
  have y := Nat.mul_le_mul_right d part
  have q := congrArg (fun t => p*E*t) ed
  apply Nat.lt_of_mul_lt_mul_right (a:=V)
  change p*E*V < (2*p+1)*s*V
  linarith only [q,z,y,w]

private theorem step_gap {p : ℕ} (pr : p.Prime) (big : 3 ≤ p) (j : ℕ) :
    (p^j).divisors.sum id+(p-1) ≤ p^(j+1) := by
  rw [Nat.sum_divisors_prime_pow pr]
  induction j with
  | zero => simp;omega
  | succ j ih =>
    rw [sum_range_succ]
    dsimp only [id] at *
    have d : 2*p^(j+1) ≤ p^(j+1+1) := by rw [pow_succ' p (j+1)];exact Nat.mul_le_mul_right _ pr.two_le
    omega

set_option maxHeartbeats 1200000 in
private theorem price {v W A p j : ℕ} (hv : 1 < v) (hA : 1 < A) (pr : p.Prime)
    (low : A < p) (up : p < 2*A)
    (large : W+1 < 2*v.minFac)
    (eq : W=(2*A-1)*(p^(j+2)).divisors.sum id)
    (pay : 2*(A*(p^(j+2)*v)+p^(j+1)*v*(2*A-p)) ≤ W*v.divisors.sum id+1) :
    p*((2*A-p)*(p^(j+1)-(p^j).divisors.sum id)+1) < (2*p+1)*v.primeFactors.card := by
  let X := p^(j+1)
  let T := (p^j).divisors.sum id
  let L := 2*A-p
  let E := L*(X-T)+1
  have pt := pr.pos
  have ht : 1 ≤ T := by
    have sub : ({1}:Finset ℕ) ⊆ (p^j).divisors :=
      singleton_subset_iff.mpr (Nat.one_mem_divisors.mpr (by positivity))
    have h := sum_le_sum_of_subset (f:=id) sub
    rw [sum_singleton,id] at h
    exact h
  have lt : 1 ≤ L := by unfold L;omega
  have et : T+(p-1) ≤ X := step_gap pr (by omega) j
  have s : (p^(j+2)).divisors.sum id=T+X+p*X := by
    unfold T X
    rw [Nat.sum_divisors_prime_pow pr,Nat.sum_divisors_prime_pow pr,sum_range_succ,
      sum_range_succ,pow_succ' p (j+1)]
    rfl
  have gx : (p-1)*T+1=X := by unfold T X;rw [geom pr j,pow_succ']
  have le : E ≤ L*X := by
    have h := congrArg (L*·) (Nat.sub_add_cancel (show T ≤ X by omega))
    have ge : 1 ≤ L*T := Nat.mul_le_mul lt ht
    unfold E
    linarith only [h,ge]
  have part : 2*p*E ≤ W := by
    have l : 2*L ≤ 2*A-1 := by unfold L;omega
    calc
      _ ≤ 2*p*(L*X) := Nat.mul_le_mul_left _ le
      _ = (2*L)*(p*X) := by ring
      _ ≤ (2*A-1)*(T+X+p*X) := Nat.mul_le_mul l (by omega)
      _ = W := by rw [eq,s]
  have identity : W+E=2*(A*(p*X)+X*L) := by
    have l : L+p=2*A := Nat.sub_add_cancel up.le
    have g : 2*A-1+1=2*A := Nat.sub_add_cancel (by omega)
    have d := congrArg (L*·) (Nat.sub_add_cancel (show T ≤ X by omega))
    have f := congrArg (· * T) (Nat.sub_add_cancel pr.pos)
    have a := congrArg (· * (T+X)) l
    have b := congrArg (· * (T+X+p*X)) g
    unfold E
    rw [eq,s]
    linarith only [a,b,f,d,gx]
  refine charge hv pt large part ?_
  rw [identity]
  rw [show p^(j+2)=p*X from pow_succ' _ (j+1)] at pay
  change 2*(A*(p*X*v)+X*v*L) ≤ W*v.divisors.sum id+1 at pay
  linarith only [pay]

private theorem card_floor {p A s j : ℕ} (pr : p.Prime) (_hA : 1 < A)
    (lo : A < p) (hi : p < 2*A)
    (cost : p*((2*A-p)*(p^(j+1)-(p^j).divisors.sum id)+1) < (2*p+1)*s) : A ≤ s := by
  let L := 2*A-p
  let X := p^(j+1)-(p^j).divisors.sum id
  have ge : p-1 ≤ X := by unfold X;have := step_gap pr (by omega) j;omega
  have le : 1 ≤ L := by unfold L;omega
  have plus : L+p=2*A := Nat.sub_add_cancel hi.le
  have low : 2*A ≤ L*X+2 := by
    have v : L*(p-1) ≤ L*X := Nat.mul_le_mul_left _ ge
    have z : L*(p-1)+L=L*p := by rw [← Nat.mul_succ,show (p-1).succ=p by omega]
    have y := Nat.mul_le_mul_right (p-2) le
    have t := congrArg (L*·) (Nat.sub_add_cancel (show 2 ≤ p from pr.two_le))
    have u := Nat.sub_add_cancel (show 2 ≤ p from pr.two_le)
    linarith only [plus,v,z,y,t,u]
  by_contra! h
  have v := Nat.mul_le_mul_left p low
  have u := Nat.mul_le_mul_left (2*p+1) (show s+1 ≤ A by omega)
  change p*(L*X+1) < (2*p+1)*s at cost
  linarith only [cost,v,u,lo]

private theorem split_square {m : ℕ} (hm : 1 < m) (sq : IsSquare m)
    (multi : ∀ p j : ℕ, p.Prime → m ≠ p^j) :
    let p := m.minFac
    ∃ j v : ℕ, Even j ∧ 1 < v ∧ IsSquare v ∧ p < v.minFac ∧ ¬p ∣ v ∧ m=p^(j+2)*v := by
  intro p
  have pr : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨b,hb⟩ := sq
  have b0 : b≠0 := by intro z;rw [z,mul_zero] at hb;omega
  have db := (pr.dvd_mul.mp (show p ∣ b*b from hb ▸ Nat.minFac_dvd m)).elim id id
  obtain ⟨e,w,no,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd b0 p pr.ne_one
  have e0 : e≠0 := by intro z;rw [z,pow_zero,one_mul] at f;exact no (f ▸ db)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e0
  let v := w*w
  have eq : m=p^(j+j+2)*v := by
    rw [hb,f,show j+j+2=j.succ+j.succ by omega,pow_add]
    unfold v
    ring
  have v0 : v≠0 := by intro z;rw [z,mul_zero] at eq;omega
  have v1 : v≠1 := by intro z;rw [z,mul_one] at eq;exact multi _ _ pr eq
  have nv : ¬p ∣ v := fun h => (pr.dvd_mul.mp h).elim no no
  have dv : v ∣ m := ⟨_,eq.trans (mul_comm _ _)⟩
  have pv : p ≤ v.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime v1).two_le
    ((Nat.minFac_dvd v).trans dv)
  have ne : p≠v.minFac := fun h => nv (h.symm ▸ Nat.minFac_dvd v)
  exact ⟨j+j,v,⟨j,rfl⟩,by omega,⟨w,rfl⟩,by omega,nv,eq⟩

private theorem proper_factor {v : ℕ} (hv : 1 < v) (sq : IsSquare v) :
    ∃ d : ℕ, 1 < d ∧ v=d*v.minFac := by
  obtain ⟨x,hx⟩ := Nat.minFac_dvd v
  refine ⟨x,?_,hx.trans (mul_comm _ _)⟩
  obtain ⟨y,hy⟩ := sq
  have pr := Nat.minFac_prime (show v≠1 by omega)
  have d := (pr.dvd_mul.mp (show v.minFac ∣ y*y from (Nat.minFac_dvd v).trans (dvd_of_eq hy))).elim id id
  have dvd : v.minFac*v.minFac ∣ v.minFac*x := by
    rw [←hx]
    exact (show v.minFac*v.minFac ∣ y*y from mul_dvd_mul d d).trans (dvd_of_eq hy.symm)
  have e := Nat.dvd_of_mul_dvd_mul_left pr.pos dvd
  have pos : 0 < x := by by_contra! h;rw [show x=0 by omega,mul_zero] at hx;omega
  exact lt_of_lt_of_le pr.one_lt (Nat.le_of_dvd pos e)

/-- If the least odd prime p lies between A and 2A with A = 2^k,
then the other prime factors are numerous and individually large. -/
theorem middle {k m p j v : ℕ} (hk : 0 < k) (hm : 1 < m) (odd : Odd m)
    (defic : m.divisors.sum id < 2*m) (pr : p.Prime) (low : 2^k < p) (up : p < 2*2^k)
    (hv : 1 < v) (sq : IsSquare v) (np : ¬p ∣ v) (eq : m=p^(j+2)*v)
    (ha : a (2^k*m)=1) :
    (2*2^k-1)*(p^(j+2)).divisors.sum id+1 < 2*v.minFac ∧
    p*((2*2^k-p)*(p^(j+1)-(p^j).divisors.sum id)+1) < (2*p+1)*v.primeFactors.card ∧
    2^k ≤ v.primeFactors.card := by
  let A := 2^k
  let M := A*p^(j+2)
  let W := (2*A-1)*(p^(j+2)).divisors.sum id
  have hA : 1 < A := Nat.one_lt_two_pow_iff.mpr hk.ne'
  have pp := pr.pos
  have u : 0 < p^(j+2) := by positivity
  have hM : 1 < M := one_lt_mul_of_lt_of_le hA u
  have ev : 2 ∣ A := dvd_pow_self _ hk.ne'
  have dv : v ∣ m := ⟨p^(j+2),eq.trans (mul_comm _ _)⟩
  have hp : p ∣ m := (dvd_pow_self p (show j+2≠0 by omega)).trans (dvd_mul_of_dvd_left
    (dvd_refl _) v |>.trans (dvd_of_eq eq.symm))
  have ov := odd.of_dvd_nat dv
  have co := Nat.coprime_two_left.mpr (odd.of_dvd_nat hp)
  have cp : (p^(j+2)).Coprime v := (pr.coprime_iff_not_dvd.mpr np).pow_left _
  have cm : M.Coprime v := ((Nat.coprime_two_left.mpr ov).pow_left k).mul_left cp
  have sig : m.divisors.sum id=(p^(j+2)).divisors.sum id*v.divisors.sum id := by
    rw [eq];exact cp.sum_divisors_mul
  have defv : v.divisors.sum id < 2*v := by
    have h : ({p^(j+2)}: Finset ℕ).sum id ≤ (p^(j+2)).divisors.sum id :=
      sum_le_sum_of_subset (singleton_subset_iff.mpr (Nat.mem_divisors_self _ u.ne'))
    rw [sum_singleton,id] at h
    rw [sig,eq] at defic
    apply Nat.lt_of_mul_lt_mul_left (a:=p^(j+2))
    linarith only [defic,Nat.mul_le_mul_right (v.divisors.sum id) h]
  have b : A.divisors.sum id=2*A-1 := by unfold A;have := binary_sum k;omega
  have ww : M.divisors.sum id=W := by
    unfold M W
    rw [power_sum co,b]
  have big : W+1 < 2*v.minFac := by
    obtain ⟨d,hd,f⟩ := proper_factor hv sq
    have a' : a (M*v)=1 := by rw [eq,←mul_assoc] at ha;exact ha
    have tb := top_block hM (dvd_mul_of_dvd_left ev _) hv ov cm (complete_power pr co k _ hk up)
      hd (Nat.minFac_prime (show v≠1 by omega)).one_lt f a'
    rw [←ww]
    exact tb.2 defv
  have t : 1 < p^(j+1)*v := one_lt_mul_of_lt_of_le (one_lt_pow₀ pr.one_lt (by omega)) (by omega)
  have fac : m=p^(j+1)*v*p := by rw [eq,pow_succ p (j+1)];ring
  have bin : ∀ i ≤ A.divisors.sum id, ∃ T ⊆ A.divisors, T.sum id=i := by
    intro i h
    exact binary k i (by unfold A at *;have := binary_sum k;omega)
  have pay := (top_block hA ev hm odd ((Nat.coprime_two_left.mpr odd).pow_left k)
    bin t pr.one_lt fac ha).1
  change 2*(A*m+p^(j+1)*v*(A.divisors.sum id+1-p)) ≤ A.divisors.sum id*m.divisors.sum id+1 at pay
  rw [sig,eq,b,show 2*A-1+1=2*A by omega,←mul_assoc (2*A-1)] at pay
  have c := price (j:=j) hv hA pr low up big rfl pay
  exact ⟨big,c,card_floor pr hA low up c⟩

private theorem first_prime {A p q s : ℕ} (hp : 2*A < p) (hq : p < q)
    (bound : (p-2*A)*q < 2*A*(p-1)*s) : p < 2*A*(s+1) := by
  have b := Nat.mul_le_mul_left (p-2*A) hq.le
  have e := congrArg (· * p) (Nat.sub_add_cancel hp.le)
  have z := Nat.mul_le_mul_right s (Nat.mul_le_mul_left (2*A) (Nat.sub_le p 1))
  apply Nat.lt_of_mul_lt_mul_right (a:=p)
  linarith only [bound,b,e,z]

private theorem one_factor {v : ℕ} (hv : 1 < v) (sq : IsSquare v)
    (ct : v.primeFactors.card ≤ 1) :
    ∃ l : ℕ, v=v.minFac^(l+l+2) := by
  let q := v.minFac
  have pr : q.Prime := Nat.minFac_prime (by omega)
  have mem : q ∈ v.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,Nat.minFac_dvd v,by omega⟩
  obtain ⟨y,hy⟩ := sq
  have y0 : y≠0 := by intro z;rw [z,mul_zero] at hy;omega
  have d := (pr.dvd_mul.mp (show q ∣ y*y from
    (Nat.minFac_dvd v).trans (dvd_of_eq hy))).elim id id
  obtain ⟨e,u,no,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd y0 q pr.ne_one
  have ez : e≠0 := by intro z;rw [z,pow_zero,one_mul] at f;exact no (f ▸ d)
  have u1 : u=1 := by
    by_contra h
    obtain ⟨t,ht,dt⟩ := Nat.exists_prime_and_dvd h
    have tv : t ∣ v := by rw [hy,f];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dt _) _
    have tm : t ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨ht,tv,by omega⟩
    have z := card_le_one.mp ct t tm q mem
    exact no (z ▸ dt)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ez
  refine ⟨l,?_⟩
  change v=q^(l+l+2)
  rw [u1,mul_one] at f
  rw [show l+l+2=l.succ+l.succ by omega,pow_add,←f]
  exact hy

theorem main : H1 → H2 → H3 → OMA.R_oeis_a379505_R1_H1_R2.H3 := by
  intro mid pair high k m hk hm ho sq multi low defic limit ha
  let p := m.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have op := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.minFac_dvd m))
  obtain ⟨j,v,even,hv,sv,above,no,eq⟩ := split_square hm sq multi
  have ov := ho.of_dvd_nat (show v ∣ m from ⟨p^(j+2),eq.trans (mul_comm _ _)⟩)
  change m=p^(j+2)*v at eq
  change p < v.minFac at above
  change 2^k < p at low
  by_cases up : p < 2*2^k
  · obtain ⟨big,cost,count⟩ := middle hk hm ho defic pr low up hv sv no eq ha
    rw [eq] at defic ha
    exact mid k p j v hk pr low up even hv ov sv above defic big count cost ha
  have gt : 2*2^k < p := by change p%2=1 at op;omega
  have cp : (p^(j+2)).Coprime v := (pr.coprime_iff_not_dvd.mpr no).pow_left _
  rw [eq] at defic limit ha
  have bound := second_prime (e:=j+2) (Nat.one_lt_two_pow_iff.mpr hk.ne') pr gt hv
    (above.le.trans (Nat.minFac_le (by omega : 0 < v))) (by
      rw [show (p^(j+2)).divisors.sum id*v.divisors.sum id=(p^(j+2)*v).divisors.sum id
        from cp.sum_divisors_mul.symm]
      exact limit)
  have bp := first_prime gt above bound
  by_cases other : 3 ≤ k ∨ 2 ≤ v.primeFactors.card
  · exact high k p j v hk pr gt even hv ov sv above defic limit other bp bound ha
  have ct : v.primeFactors.card ≤ 1 := by omega
  obtain ⟨l,ve⟩ := one_factor hv sv ct
  obtain ⟨i,ie⟩ := even
  have small : p < 2*2^k*2 := bp.trans_le (Nat.mul_le_mul_left _ (by omega))
  have tight := bound.trans_le (show 2*2^k*(p-1)*v.primeFactors.card ≤ 2*2^k*(p-1) by
    simpa only [mul_one] using Nat.mul_le_mul_left (2*2^k*(p-1)) ct)
  apply pair k p v.minFac i l hk (by omega) pr (Nat.minFac_prime (by omega)) gt above small tight
  rw [←ie,←ve]
  exact ha

end OMA.R_oeis_a379505_R1_H1_R2_H3_R1
