import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R3 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2
-- Credit: @SeokhunEom

/-!
Observe just the smaller prime in each state of the quintic box.
H1 asks for a short common list of consecutive triples of these observations.
H2 is a uniform inverse bound for one prescribed triple. It loses arbitrarily
little in the exponent. In particular it does not assume which primes occur
as the minima. Unique factorization converts a recovered state to its next
signed difference. The lemma multiples_iff gives an equivalent form
of H1 involving divisibility by the minima for entries in a list of integers.
The optional lemma pair_iff transfers H1 to two observations given
a corresponding inverse estimate. The optional lemma large_products_iff
restricts H1 to large products given a bounded-gap state estimate.
The reduction below uses only H1 and H2.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R3

open Finset
open scoped Classical

/-- A common list that hits every sufficiently long chain in three consecutive minima. -/
def H1 : Prop :=
  ∃ L d T : ℕ, 2 ≤ L ∧ 0 < d ∧
    ∀ N ≥ T, ∃ U : Finset (ℕ × ℕ × ℕ), U.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∃ i, i+2 ≤ L ∧ (min (q i) (a i),min (q (i+1)) (a (i+1)),min (q (i+2)) (a (i+2))) ∈ U

/-- Three consecutive minima allow a subpolynomial number of initial states. -/
def H2 : Prop :=
  ∀ h : ℕ, 0 < h → ∃ T : ℕ, ∀ N ≥ T, ∀ x y z : ℕ,
    ∃ S : Finset (ℕ × ℕ), S.card^h ≤ N ∧
    ∀ q a r b s c : ℕ,
      q.Prime → a.Prime → r.Prime → b.Prime → s.Prime → c.Prime →
      N < q → N < a → N < r → N < b → N < s → N < c →
      a*q^2 ≤ N^5 → b*r^2 ≤ N^5 → c*s^2 ≤ N^5 →
      r%3=2 → s%3=2 →
      b*r^2+1=(a+1)*(q^2+q+1) → c*s^2+1=(b+1)*(r^2+r+1) →
      min q a=x → min r b=y → min s c=z → (q,a) ∈ S

lemma large_factors {N m M : ℕ} (n : 1 < N) (nz : 0 < m) (bound : m ≤ N^M) :
    (m.primeFactors.filter (N < ·)).card ≤ M := by
  let A := m.primeFactors.filter (N < ·)
  have r : ∏ p ∈ A, p ∣ m :=
    dvd_trans (prod_dvd_prod_of_subset A m.primeFactors id (filter_subset _ _))
      (Nat.prod_primeFactors_dvd m)
  apply (Nat.pow_le_pow_iff_right n).mp
  calc
    N^A.card = ∏ _p ∈ A, N := (prod_const N).symm
    _ ≤ ∏ p ∈ A, p := prod_le_prod' (fun p t => le_of_lt (show N < p from (mem_filter.mp t).2))
    _ ≤ m := Nat.le_of_dvd nz r
    _ ≤ N^M := bound

lemma triples_from_multiples {N M : ℕ} (n : 1 < N)
    (U : Finset ℕ) (size : ∀ m ∈ U, 0 < m ∧ m ≤ N^M) :
    ∃ T : Finset (ℕ × ℕ × ℕ), T.card ≤ U.card*M^3 ∧
      ∀ m ∈ U, ∀ x y z : ℕ, x.Prime → y.Prime → z.Prime →
        N < x → N < y → N < z → x ∣ m → y ∣ m → z ∣ m → (x,y,z) ∈ T := by
  let A := fun m : ℕ => m.primeFactors.filter (N < ·)
  let B := fun m : ℕ => A m ×ˢ (A m ×ˢ A m)
  refine ⟨U.biUnion B,?_,?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _m ∈ U, M^3 := by
        apply sum_le_sum
        intro m t
        have h : (A m).card ≤ M := large_factors n (size m t).1 (size m t).2
        simp only [B,card_product,show M^3=M*(M*M) by ring]
        exact Nat.mul_le_mul h (Nat.mul_le_mul h h)
      _ = _ := by simp
  intro m t x y z px py pz hx hy hz dx dy dz
  have b (p : ℕ) (q : p.Prime) (l : N < p) (d : p ∣ m) : p ∈ A m :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨q,d,(size m t).1.ne'⟩,l⟩
  exact mem_biUnion.mpr ⟨m,t,mem_product.mpr ⟨b x px hx dx,
    mem_product.mpr ⟨b y py hy dy,b z pz hz dz⟩⟩⟩

lemma min_prime {x y : ℕ} (p : x.Prime) (q : y.Prime) : (min x y).Prime := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

/-- It suffices to hit each chain with a positive common multiple of three
consecutive minima. The size of the multiple can be any fixed power of N.
The prime factors do not have to be ordered or occur with multiplicity. -/
lemma common_multiples {L d M T : ℕ} (l : 2 ≤ L)
    (hits : ∀ N ≥ T, ∃ U : Finset ℕ, U.card^(d+1) ≤ N^d ∧
      (∀ m ∈ U, 0 < m ∧ m ≤ N^M) ∧
      ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∃ i, i+2 ≤ L ∧ ∃ m ∈ U, min (q i) (a i) ∣ m ∧
        min (q (i+1)) (a (i+1)) ∣ m ∧ min (q (i+2)) (a (i+2)) ∣ m) : H1 := by
  refine ⟨L,2*d+1,max (max T 2) ((M^3)^(2*(d+1))),l,by omega,?_⟩
  intro N n
  obtain ⟨U,b,s,h⟩ := hits N (by omega)
  obtain ⟨V,c,g⟩ := triples_from_multiples (by omega : 1 < N) U s
  refine ⟨V,?_,?_⟩
  · apply (Nat.pow_le_pow_left c _).trans
    rw [show 2*d+1+1=2*(d+1) by omega,mul_pow]
    have e : U.card^(2*(d+1)) ≤ N^(2*d) := by
      rw [Nat.mul_comm 2 (d+1),Nat.mul_comm 2 d,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left b 2
    rw [pow_succ N]
    exact Nat.mul_le_mul e (by omega)
  intro a q box step
  obtain ⟨i,r,m,t,x,y,z⟩ := h a q box step
  have p (j) (u : j ≤ L) : (min (q j) (a j)).Prime ∧ N < min (q j) (a j) := by
    obtain ⟨pa,pq,_,_,_,na,nq,_⟩ := box j u
    exact ⟨min_prime pq pa,lt_min nq na⟩
  obtain ⟨p0,n0⟩ := p i (by omega)
  obtain ⟨p1,n1⟩ := p (i+1) (by omega)
  obtain ⟨p2,n2⟩ := p (i+2) r
  exact ⟨i,r,g m t _ _ _ p0 p1 p2 n0 n1 n2 x y z⟩

/-- Conversely one can always take exponent five for the common multiples.
The product of the observations has cube at most the product of the states. -/
lemma multiples_iff : H1 ↔ ∃ L d M T : ℕ, 2 ≤ L ∧
    ∀ N ≥ T, ∃ U : Finset ℕ, U.card^(d+1) ≤ N^d ∧
      (∀ m ∈ U, 0 < m ∧ m ≤ N^M) ∧
      ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∃ i, i+2 ≤ L ∧ ∃ m ∈ U, min (q i) (a i) ∣ m ∧
        min (q (i+1)) (a (i+1)) ∣ m ∧ min (q (i+2)) (a (i+2)) ∣ m := by
  constructor
  · rintro ⟨L,d,T,l,_,f⟩
    refine ⟨L,d,5,T,l,?_⟩
    intro N n
    obtain ⟨U,b,h⟩ := f N n
    let g (z : ℕ × ℕ × ℕ) := z.1*z.2.1*z.2.2
    let S := (U.image g).filter (fun z => 0 < z ∧ z ≤ N^5)
    have small : S.card ≤ U.card := (card_filter_le _ _).trans card_image_le
    refine ⟨S,(Nat.pow_le_pow_left small _).trans b,fun _ t => (mem_filter.mp t).2,?_⟩
    intro a q box step
    obtain ⟨i,r,t⟩ := h a q box step
    let z (j) := min (q j) (a j)
    have p (j) (u : j ≤ L) : 0 < z j ∧ z j^3 ≤ N^5 := by
      obtain ⟨pa,pq,_,_,_,_,_,w⟩ := box j u
      refine ⟨lt_min pq.pos pa.pos,?_⟩
      rw [show z j^3=z j*(z j)^2 by ring]
      exact (Nat.mul_le_mul (min_le_right _ _) (Nat.pow_le_pow_left (min_le_left _ _) 2)).trans w
    obtain ⟨p0,n0⟩ := p i (by omega)
    obtain ⟨p1,n1⟩ := p (i+1) (by omega)
    obtain ⟨p2,n2⟩ := p (i+2) r
    have size : z i*z (i+1)*z (i+2) ≤ N^5 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
      rw [mul_pow,mul_pow,show (N^5)^3=N^5*N^5*N^5 by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul n0 n1) n2
    refine ⟨i,r,z i*z (i+1)*z (i+2),mem_filter.mpr ⟨mem_image.mpr ⟨_,t,rfl⟩,
      Nat.mul_pos (Nat.mul_pos p0 p1) p2,size⟩,?_,?_,Nat.dvd_mul_left _ _⟩
    · exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
    exact dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  rintro ⟨L,d,M,T,l,h⟩
  exact common_multiples l h

-- Unique factorization and the image bound are also used in our fixed-curve reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/287683
lemma unique_pair {q a x b : ℕ} (p : q.Prime) (r : a.Prime) (g : x.Prime)
    (w : b*x^2=a*q^2) : x=q ∧ b=a := by
  have v : x^2 ∣ a*q^2 := w ▸ dvd_mul_left _ _
  have e : x ∣ q := by
    have d := g.dvd_mul.mp (dvd_trans (dvd_pow_self x (by decide : 2≠0)) v)
    rcases d with k|k
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq g r).mp k
      rw [pow_two x] at v
      exact g.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left g.pos v)
    exact g.dvd_of_dvd_pow k
  obtain rfl := (Nat.prime_dvd_prime_iff_eq g p).mp e
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (pow_pos g.pos 2) w⟩

lemma exceptional (B : Finset (ℕ × ℕ)) :
    ∃ E : Finset (ℤ × ℤ), E.card ≤ B.card ∧
      ∀ q a v b : ℕ, (q,a) ∈ B → v.Prime → b.Prime → b*v^2+1=(a+1)*(q^2+q+1) →
        ((v:ℤ)-q,(b:ℤ)-a) ∈ E := by
  let nextPair (z y : ℕ × ℕ) := y.1.Prime ∧ y.2*y.1^2+1=(z.2+1)*(z.1^2+z.1+1)
  let f (z : ℕ × ℕ) : ℤ × ℤ :=
    if h : ∃ y, nextPair z y then ((h.choose.1:ℤ)-z.1,(h.choose.2:ℤ)-z.2) else (0,0)
  refine ⟨B.image f,card_image_le,?_⟩
  intro q a v b u p r t
  refine mem_image.mpr ⟨(q,a),u,?_⟩
  unfold f
  split
  · rename_i h
    obtain ⟨l,m⟩ := unique_pair p r h.choose_spec.1
      (Nat.add_right_cancel (h.choose_spec.2.trans t.symm))
    rw [l,m]
  · rename_i h
    exact (h ⟨(v,b),p,t⟩).elim

lemma union_bound {ι : Type} {N d : ℕ} {U : Finset ι}
    (f : ι → Finset (ℕ × ℕ)) (small : U.card^(d+1) ≤ N^d)
    (inv : ∀ z, (f z).card^(2*(d+1)) ≤ N) :
    (U.biUnion f).card^(2*d+1+1) ≤ N^(2*d+1) := by
  rcases U.eq_empty_or_nonempty with e|l
  · simp [e]
  obtain ⟨w,_,h⟩ := exists_mem_eq_sup U l (fun z => (f z).card)
  have r : (U.biUnion f).card ≤ U.card*(f w).card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _z ∈ U, (f w).card := by
        apply sum_le_sum
        intro z t
        exact (le_sup (f:=fun z => (f z).card) t).trans h.le
      _ = _ := by simp
  apply (Nat.pow_le_pow_left r _).trans
  rw [show 2*d+1+1=2*(d+1) by omega,mul_pow]
  have g : U.card^(2*(d+1)) ≤ N^(2*d) := by
    rw [Nat.mul_comm 2 (d+1),Nat.mul_comm 2 d,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left small _
  rw [pow_succ N]
  exact Nat.mul_le_mul g (inv w)

/-- With the stronger inverse estimate from two observed minima, one can seek
a list of pairs. A hit on the very last transition is allowed. In the reverse
direction request one more transition, then recover both following rows. -/
lemma pair_iff (inverse :
    ∀ h : ℕ, 0 < h → ∃ T : ℕ, ∀ N ≥ T, ∀ x y : ℕ,
    ∃ S : Finset (ℕ × ℕ), S.card^h ≤ N ∧
    ∀ q a r b s c : ℕ,
      q.Prime → a.Prime → r.Prime → b.Prime → s.Prime → c.Prime →
      N < q → N < a → N < r → N < b → N < s → N < c →
      a*q^2 ≤ N^5 → b*r^2 ≤ N^5 → c*s^2 ≤ N^5 →
      r%3=2 → s%3=2 →
      b*r^2+1=(a+1)*(q^2+q+1) → c*s^2+1=(b+1)*(r^2+r+1) →
      min q a=x → min r b=y → (q,a) ∈ S) :
    H1 ↔
  ∃ L d T : ℕ, 0 < L ∧
    ∀ N ≥ T, ∃ U : Finset (ℕ × ℕ), U.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∃ i < L, (min (q i) (a i),min (q (i+1)) (a (i+1))) ∈ U := by
  constructor
  · rintro ⟨L,d,T,l,_,m⟩
    refine ⟨L,d,T,by omega,?_⟩
    intro N n
    obtain ⟨U,b,h⟩ := m N n
    refine ⟨U.image (fun z => (z.1,z.2.1)),(Nat.pow_le_pow_left card_image_le _).trans b,?_⟩
    intro a q box step
    obtain ⟨i,r,t⟩ := h a q box step
    exact ⟨i,by omega,mem_image.mpr ⟨_,t,rfl⟩⟩
  rintro ⟨L,d,T,l,m⟩
  obtain ⟨V,u⟩ := inverse (2*(d+1)) (by omega)
  refine ⟨L+1,2*d+1,max T V,by omega,by omega,?_⟩
  intro N n
  obtain ⟨U,b,h⟩ := m N (by omega)
  choose f s g using fun z : ℕ × ℕ => u N (by omega) z.1 z.2
  let takeRow (z y : ℕ × ℕ) := y.1.Prime ∧ y.2*y.1^2+1=(z.2+1)*(z.1^2+z.1+1)
  let nxt (z : ℕ × ℕ) := if h : ∃ y, takeRow z y then h.choose else (0,0)
  have eq (q a r w : ℕ) (pr : r.Prime) (pw : w.Prime)
      (e : w*r^2+1=(a+1)*(q^2+q+1)) : nxt (q,a)=(r,w) := by
    unfold nxt
    split
    · rename_i t
      obtain ⟨l,m⟩ := unique_pair pr pw t.choose_spec.1
        (Nat.add_right_cancel (t.choose_spec.2.trans e.symm))
      exact Prod.ext l m
    · rename_i t
      exact (t ⟨(r,w),pr,e⟩).elim
  let obs (z : ℕ × ℕ) := min z.1 z.2
  let tri (z : ℕ × ℕ) := (obs z,obs (nxt z),obs (nxt (nxt z)))
  refine ⟨(U.biUnion f).image tri,(Nat.pow_le_pow_left card_image_le _).trans
    (union_bound f b s),?_⟩
  intro a q box step
  obtain ⟨i,r,t⟩ := h a q (fun i hi => box i (by omega)) (fun i hi => step i (by omega))
  obtain ⟨pa,pq,_,_,_,na,nq,w⟩ := box i (by omega)
  obtain ⟨pb,pr,_,_,tr,nb,nr,w'⟩ := box (i+1) (by omega)
  obtain ⟨pc,ps,_,_,ts,nc,ns,w''⟩ := box (i+2) (by omega)
  have e := step i (by omega)
  have e' := step (i+1) (by omega)
  refine ⟨i,by omega,mem_image.mpr ⟨(q i,a i),mem_biUnion.mpr ⟨_,t,?_⟩,?_⟩⟩
  · exact g _ _ _ _ _ _ _ pq pa pr pb ps pc nq na nr nb ns nc w w' w'' tr ts e e' rfl rfl
  unfold tri
  rw [eq _ _ _ _ pr pb e,eq _ _ _ _ ps pc e']

/-- A common exponent for a union of two lists with different savings. -/
lemma merge_size {ι : Type} [DecidableEq ι] {U V : Finset ι} {N d e k : ℕ}
    (a : U.card^(d+1) ≤ N^d) (b : V.card^(e+1) ≤ N^e)
    (t : k=d+e+1) (g : 2^(2*k) ≤ N) :
    (U∪V).card^(2*k) ≤ N^(2*k-1) := by
  have n : 0 < N := lt_of_lt_of_le (by positivity) g
  have relax (x u : ℕ) (l : u < k) (s : x^(u+1) ≤ N^u) : x^k ≤ N^(k-1) := by
    have w : x ≤ N := (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero u)).mp
      (s.trans (Nat.pow_le_pow_right n (by omega)))
    rw [show k=u+1+(k-(u+1)) by omega, pow_add,
        show u+1+(k-(u+1))-1=u+(k-(u+1)) by omega, pow_add N]
    exact Nat.mul_le_mul s (Nat.pow_le_pow_left w _)
  have y : (U∪V).card ≤ 2*max U.card V.card := (card_union_le _ _).trans (by omega)
  have u : (max U.card V.card)^k ≤ N^(k-1) := by
    rcases le_total U.card V.card with l|l
    · rw [max_eq_right l]
      exact relax _ e (by omega) b
    rw [max_eq_left l]
    exact relax _ d (by omega) a
  apply (Nat.pow_le_pow_left y _).trans
  rw [mul_pow,mul_comm 2 k,pow_mul (max _ _)]
  rw [mul_comm 2 k] at g
  apply (Nat.mul_le_mul g (Nat.pow_le_pow_left u 2)).trans
  rw [←pow_mul,←pow_succ',show (k-1)*2+1=k*2-1 by omega]

/-- A bounded-gap list of states allows us to test H1 on chains with all
cofactor products large. One extra edge supplies two more rows even if the
state is hit at the last permitted index. The external state estimate for
α < β is SigmaOak.cover, with reproduction details at
https://github.com/SeokhunEom/open-math-agents/blob/4a253fda9e52e4fd79de0f482243e1bb635812e0/research/Erdos409Sigma/OAK.md
This lemma keeps the estimate as an explicit premise. -/
lemma large_products_iff {α β : ℕ} (marks :
  ∀ h : ℕ, ∃ M e T : ℕ, h < M ∧
    ∀ N ≥ T, ∃ E : Finset ℕ, E.card^(e+1) ≤ N^e ∧
    ∀ a q : ℕ → ℕ,
      (∀ i ≤ M, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < M, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      (∀ i, i+h < M → ∃ j ≤ h, (a (i+j)*a (i+j+1))^β ≤ N^(2*(β+α))) →
      ∃ i < M, a i*q i^2 ∈ E) :
    H1 ↔
  ∃ L d T : ℕ, 2 ≤ L ∧ 0 < d ∧
    ∀ N ≥ T, ∃ U : Finset (ℕ × ℕ × ℕ), U.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      (∀ i < L, N^(2*(β+α)) < (a i*a (i+1))^β) →
      ∃ i, i+2 ≤ L ∧ (min (q i) (a i),min (q (i+1)) (a (i+1)),min (q (i+2)) (a (i+2))) ∈ U := by
  constructor
  · rintro ⟨L,d,T,l,p,m⟩
    refine ⟨L,d,T,l,p,?_⟩
    intro N n
    obtain ⟨U,b,h⟩ := m N n
    exact ⟨U,b,fun a q box step _ => h a q box step⟩
  rintro ⟨L,d,T,l,p,m⟩
  obtain ⟨M,e,V,_,u⟩ := marks L
  let k := d+e+1
  have kp : 0 < k := Nat.succ_pos _
  refine ⟨M+1,2*k-1,max (max T V) (2^(2*k)),by omega,by omega,?_⟩
  intro N n
  obtain ⟨U,b,h⟩ := m N (by omega)
  obtain ⟨E,c,w⟩ := u N (by omega)
  let row (z : ℕ) (y : ℕ × ℕ) := y.1.Prime ∧ y.2*y.1^2=z
  let get (z : ℕ) := if f : ∃ y, row z y then f.choose else (0,0)
  have eq (q a : ℕ) (pq : q.Prime) (pa : a.Prime) : get (a*q^2)=(q,a) := by
    unfold get
    split
    · rename_i f
      obtain ⟨s,t⟩ := unique_pair pq pa f.choose_spec.1 f.choose_spec.2
      exact Prod.ext s t
    · rename_i f
      exact (f ⟨(q,a),pq,rfl⟩).elim
  let obs (z : ℕ) := min (get z).1 (get z).2
  let nxt (z : ℕ) := ((get z).2+1)*((get z).1^2+(get z).1+1)-1
  let tri (z : ℕ) := (obs z,obs (nxt z),obs (nxt (nxt z)))
  refine ⟨U ∪ E.image tri,?_,?_⟩
  · rw [show 2*k-1+1=2*k by omega]
    exact merge_size b ((Nat.pow_le_pow_left card_image_le _).trans c) rfl (by omega)
  intro a q box step
  by_cases s : ∀ i, i+L < M → ∃ j ≤ L, (a (i+j)*a (i+j+1))^β ≤ N^(2*(β+α))
  · obtain ⟨i,r,t⟩ := w a q (fun i hi => box i (by omega)) (fun i hi => step i (by omega)) s
    have f (j : ℕ) (hj : j ≤ M+1) := eq (q j) (a j) (box j hj).2.1 (box j hj).1
    have g (j : ℕ) (hj : j < M+1) : nxt (a j*q j^2)=a (j+1)*q (j+1)^2 := by
      unfold nxt
      rw [f j hj.le]
      exact congrArg (· - 1) (step j hj).symm
    refine ⟨i,by omega,mem_union_right _ (mem_image.mpr ⟨_,t,?_⟩)⟩
    unfold tri obs
    rw [g i (by omega),g (i+1) (by omega),f i (by omega),f (i+1) (by omega),f (i+2) (by omega)]
  push Not at s
  obtain ⟨i,r,t⟩ := s
  obtain ⟨j,wj,tj⟩ := h (fun j => a (i+j)) (fun j => q (i+j))
    (fun j hj => box (i+j) (by omega))
    (fun j hj => by simpa only [← Nat.add_assoc] using step (i+j) (by omega))
    (fun j hj => by simpa only [← Nat.add_assoc] using t j hj.le)
  exact ⟨i+j,by omega,mem_union_left _ (by simpa only [← Nat.add_assoc] using tj)⟩

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3.H2 := by
  rintro ⟨L,d,T,l,_,m⟩ inv
  obtain ⟨V,u⟩ := inv (2*(d+1)) (by omega)
  refine ⟨L,2*d+1,max T V,by omega,by omega,?_⟩
  intro N n
  obtain ⟨U,b,h⟩ := m N (by omega)
  choose f s g using fun z : ℕ × ℕ × ℕ => u N (by omega) z.1 z.2.1 z.2.2
  obtain ⟨E,c,v⟩ := exceptional (U.biUnion f)
  refine ⟨E,(Nat.pow_le_pow_left c _).trans (union_bound f b s),?_⟩
  intro a q box step
  obtain ⟨i,r,t⟩ := h a q box step
  obtain ⟨pa,pq,_,_,_,na,nq,w⟩ := box i (by omega)
  obtain ⟨pb,pr,_,_,tr,nb,nr,w'⟩ := box (i+1) (by omega)
  obtain ⟨pc,ps,_,_,ts,nc,ns,w''⟩ := box (i+2) r
  have e := step i (by omega)
  refine ⟨i,by omega,v _ _ _ _ (mem_biUnion.mpr ⟨_,t,?_⟩) pr pb e⟩
  exact g _ _ _ _ _ _ _ pq pa pr pb ps pc nq na nr nb ns nc w w' w'' tr ts
    e (step (i+1) (by omega)) rfl rfl rfl

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R3
