import OMAStatements.S_oeis_a375281

/-!
# A375281 via complementary prime supports and two local gap tests

Following the greedy extension of @jh005479-sudo (desk note 804386)
and the product comparison and initial entries of @koganei (PR 275321,
desk note 2491789). This approach uses no first factor-count records.

Complementing the prime factors up to their maximum gives another
support in the sequence whenever the two cardinalities differ. A strict
majority of small primes, all present or all absent, survives this
operation. The maximum strictly decreases until an initial segment
occurs. For order, a skipped smaller prime forces a gap above the
larger prime two or three positions before it.
-/

namespace OMA.R_oeis_a375281_R2

open OMA.S_oeis_a375281 Nat Finset

/-- For arbitrarily large b, some term has all or none of the primes
up to b as factors, and these primes are a strict majority of the
primes up to the term's largest prime factor. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ B : ℕ, ∃ b n r : ℕ, B ≤ b ∧
    r ∈ (a n).primeFactors ∧ (a n).primeFactors ⊆ primesLE r ∧
    (primesLE r).card < 2 * (primesLE b).card ∧
    (primesLE b ⊆ (a n).primeFactors ∨ Disjoint (primesLE b) (a n).primeFactors)

/-- Two and three places before a prime p ≥ 7, filling in the primes
through p leaves an initial segment in each of the two supports. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ n : ℕ, (a (n+3)).Prime → 7 ≤ a (n+3) →
    ∀ j ∈ ({n, n+1} : Finset ℕ), ∃ b, (a j).primeFactors ∪ primesLE (a (n+3)) = primesLE b

variable {a : ℕ → ℕ} {n p q b r : ℕ}

-- Source: https://github.com/jh005479-sudo/open-math-agents/blob/1236bca7f3b3dfc337f7a1b6c6b861e3ff982032/reductions/oeis-a375281.R1.lean

theorem adjacency {x y : ℕ} (xp : 0< x) (yp : 0< y) :
    Adj x y ↔ x.primeFactors.card≠y.primeFactors.card ∧
      ∃k : ℕ,x.primeFactors ∪ y.primeFactors = primesLE k := by
  unfold Adj rad
  rw [Nat.primeFactors_mul xp.ne' yp.ne']
  refine and_congr_right fun _ => exists_congr fun k => ?_
  constructor
  · intro h
    have e := congrArg Nat.primeFactors h
    rwa [Nat.primeFactors_prod (fun p hp => (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors),primeFactors_primorial] at e
  · intro h
    rw [h,primorial_eq_prod_primesLE]

theorem far {x p : ℕ} (xp : 0< x) (pp : p.Prime) (lt : x< p) : Adj x (primorial p) := by
  have sub : x.primeFactors ⊆ primesLE p := by
    intro r hr
    exact mem_primesLE.mpr ⟨(le_of_mem_primeFactors hr).trans lt.le,prime_of_mem_primeFactors hr⟩
  have proper : x.primeFactors ⊂ primesLE p := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
    intro e
    have key : p ∈ x.primeFactors := e ▸ mem_primesLE.mpr ⟨le_rfl,pp⟩
    exact (not_le_of_gt lt) (le_of_mem_primeFactors key)⟩
  rw [adjacency xp (primorial_pos p),primeFactors_primorial]
  exact ⟨(card_lt_card proper).ne,⟨p,Finset.union_eq_right.mpr sub⟩⟩

theorem local_le {a : ℕ→ℕ} (lex : IsLexEarliest a) (n x : ℕ) (xp : 0< x)
    (fresh : ∀i< n, a i≠x) (prev : ∀i, i+1=n → Adj (a i) x) : a n≤ x := by
  let jump (k : ℕ) := primorial (Classical.choose (Nat.exists_infinite_primes (k+1)))
  have jump_gt (k : ℕ) : k< jump k :=
    lt_of_lt_of_le (Classical.choose_spec (Nat.exists_infinite_primes (k+1))).1 le_primorial_self
  have jump_adj {u k : ℕ} (up : 0< u) (uk : u≤ k) : Adj u (jump k) :=
    far up (Classical.choose_spec (Nat.exists_infinite_primes (k+1))).2
      (lt_of_le_of_lt uk (Classical.choose_spec (Nat.exists_infinite_primes (k+1))).1)
  let tower (m k : ℕ) := jump^[k] m
  have nextTower (m k : ℕ) : tower m (k+1)=jump (tower m k) := Function.iterate_succ_apply' _ _ _
  have tower_mono (m : ℕ) : StrictMono (tower m) :=
    strictMono_nat_of_lt_succ (fun k => (nextTower m k).symm ▸ jump_gt _)
  let B := max x ((range n).sup a)
  let f (i:ℕ) := if i< n then a i else if i=n then x else tower B (i-n)
  have bpos : 0< B := lt_of_lt_of_le xp (le_max_left _ _)
  have sep (i) (hi : i< n) : a i≤ B := (Finset.le_sup (mem_range.mpr hi)).trans (le_max_right _ _)
  have head (i) (hi : i< n) : f i=a i := if_pos hi
  have mid : f n=x := by simp [f]
  have tail (i) (hi : n< i) : f i=tower B (i-n) := by simp [f,show ¬i< n by omega,hi.ne']
  have top (i) (hi : n< i) : B< f i := by
    rw [tail i hi]
    exact tower_mono B (show 0< i-n by omega)
  have left (i) (hi : i≤ n) : f i≤ B := by
    rcases eq_or_lt_of_le hi with rfl|lt
    · rw [mid];exact le_max_left _ _
    · rw [head _ lt];exact sep _ lt
  have pos (i) : 0< f i := by
    rcases lt_trichotomy i n with lt|rfl|gt
    · rw [head _ lt];exact lex.1.1 i
    · simpa only [mid] using xp
    · exact bpos.trans (top _ gt)
  have diff (i j:ℕ) (lt:i< j) : f i≠f j := by
    by_cases jn : j< n
    · rw [head _ (by omega),head _ jn]
      exact fun e => lt.ne (lex.1.2.1 e)
    by_cases eqn : j=n
    · subst j
      rw [head _ lt,mid]
      exact fresh i lt
    have jgt : n< j := by omega
    by_cases in_ : i≤ n
    · exact (lt_of_le_of_lt (left _ in_) (top _ jgt)).ne
    · rw [tail _ (by omega),tail _ jgt]
      exact (tower_mono B (show i-n< j-n by omega)).ne
  have full : Valid f := by
    refine ⟨pos,(fun {i j} e => by rcases lt_trichotomy i j with h|h|h;exact False.elim (diff _ _ h e);exact h;exact False.elim (diff _ _ h e.symm)),?_⟩
    intro i
    rcases lt_trichotomy (i+1) n with h|h|h
    · rw [head _ (by omega),head _ h];exact lex.1.2.2 i
    · rw [head _ (by omega),h,mid];exact prev i h
    · by_cases eqn : i=n
      · subst i;rw [mid,tail _ h];simp only [Nat.add_sub_cancel_left,nextTower]
        change Adj x (jump B)
        exact jump_adj xp (le_max_left _ _)
      · have gt : n< i := by omega
        rw [tail _ gt,tail _ h,show i+1-n=(i-n)+1 by omega,nextTower]
        exact jump_adj (by simpa only [tail _ gt] using pos i) le_rfl
  rw [lex.2 n]
  exact Nat.sInf_le ⟨f,full,head,mid⟩

lemma smaller_used (ha : IsLexEarliest a) {v : ℕ} (hv : 0 < v)
    (adj : Adj (a n) v) (lt : v < a (n+1)) : ∃ j ≤ n, a j = v := by
  by_contra! miss
  apply lt.not_ge
  apply local_le ha _ _ hv (fun j hj => miss j (by omega))
  intro i e
  rwa [Nat.succ.inj e]

lemma divides_next (ha : IsLexEarliest a) (hq : q.Prime)
    (absent : q ∉ (a n).primeFactors)
    (above : ∃ r ∈ (a n).primeFactors, q < r) : q ∣ a (n+1) := by
  obtain ⟨r,hr,lt⟩ := above
  obtain ⟨_,k,eq⟩ := (adjacency (ha.1.1 _) (ha.1.1 _)).mp (ha.1.2.2 n)
  have hk : r ∈ primesLE k := eq ▸ mem_union_left (a (n+1)).primeFactors hr
  have h : q ∈ primesLE k := mem_primesLE.mpr ⟨lt.le.trans (mem_primesLE.mp hk).1,hq⟩
  rw [← eq] at h
  exact dvd_of_mem_primeFactors ((mem_union.mp h).resolve_left absent)

-- Reuse the escape argument of @jh005479-sudo, desk note #804386.
theorem escapes {a : ℕ→ℕ} (inj : Function.Injective a) (x:ℕ) : ∃N : ℕ,∀i≥ N,x< a i := by
  have f : {i:ℕ | a i≤ x}.Finite := (Set.finite_Iic x).preimage inj.injOn
  obtain ⟨K,hK⟩ := f.bddAbove
  refine ⟨K+1,?_⟩
  intro i hi
  by_contra! bad
  exact (by have := hK (show i ∈ {i:ℕ | a i≤ x} from bad);omega)

theorem frequent_neighbor {a : ℕ→ℕ} (lex : IsLexEarliest a) {x : ℕ} (xp : 0< x)
    (freq : ∀B : ℕ,∃i≥ B,Adj (a i) x) : ∃j,a j=x := by
  by_contra! gone
  obtain ⟨B,big⟩ := escapes lex.1.2.1 x
  obtain ⟨i,ib,hit⟩ := freq B
  have le := local_le lex (i+1) x xp (fun j _ => gone j) (by
    rintro j e
    have ji : j=i := by omega
    simpa only [ji] using hit)
  have := big (i+1) (by omega)
  omega

/-- Every unbalanced support forces its entire complement as an earlier
    or immediately following term, without assuming it is a record. -/
theorem complement (ha : IsLexEarliest a) (hr : r ∈ (a n).primeFactors)
    (top : (a n).primeFactors ⊆ primesLE r)
    (ne : (a n).primeFactors.card ≠ (primesLE r \ (a n).primeFactors).card) :
    ∃ j ≤ n+1, a j = ∏ t ∈ primesLE r \ (a n).primeFactors, t := by
  let S := primesLE r \ (a n).primeFactors
  let x := ∏ t ∈ S, t
  have primeS : ∀ t ∈ S, Nat.Prime t :=
    fun _ h => (mem_primesLE.mp (mem_sdiff.mp h).1).2
  have pos : 0 < x := prod_pos fun t h => (primeS t h).pos
  have pf : x.primeFactors = S := Nat.primeFactors_prod primeS
  have adj : Adj (a n) x := by
    rw [adjacency (ha.1.1 _) pos,pf]
    exact ⟨ne,r,union_sdiff_of_subset top⟩
  have sub : S ⊆ (a (n+1)).primeFactors := by
    obtain ⟨_,b,e⟩ := (adjacency (ha.1.1 _) (ha.1.1 _)).mp (ha.1.2.2 n)
    have rb : r ∈ primesLE b := by rw [← e];exact mem_union_left _ hr
    intro t ht
    obtain ⟨h,o⟩ := mem_sdiff.mp ht
    obtain ⟨tr,pt⟩ := mem_primesLE.mp h
    have tb := mem_primesLE.mpr ⟨tr.trans (mem_primesLE.mp rb).1,pt⟩
    rw [← e] at tb
    exact (mem_union.mp tb).resolve_left o
  have ub : x ≤ a (n+1) :=
    Nat.le_of_dvd (ha.1.1 _) (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
      (a (n+1)).prod_primeFactors_dvd)
  rcases ub.eq_or_lt with e|l
  · exact ⟨n+1,le_rfl,e.symm⟩
  obtain ⟨j,hj,e⟩ := smaller_used ha pos adj l
  exact ⟨j,by omega,e⟩

/-- Complement the support up to its greatest prime. A monochromatic
    majority of small primes persists, and the greatest prime decreases. -/
theorem descend (ha : IsLexEarliest a)
    (hr : r ∈ (a n).primeFactors) (top : (a n).primeFactors ⊆ primesLE r)
    (many : (primesLE r).card < 2 * (primesLE b).card)
    (mono : primesLE b ⊆ (a n).primeFactors ∨
      Disjoint (primesLE b) (a n).primeFactors) :
    ∃ i t, (a i).primeFactors = primesLE t ∧ primesLE b ⊆ primesLE t := by
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    have sub : primesLE b ⊆ primesLE r := by
      rcases mono with h|h
      · exact h.trans top
      have br : b < r := by
        by_contra! le
        exact Finset.disjoint_left.mp h
          (mem_primesLE.mpr ⟨le,prime_of_mem_primeFactors hr⟩) hr
      exact fun _ h => mem_primesLE.mpr ⟨(mem_primesLE.mp h).1.trans br.le,(mem_primesLE.mp h).2⟩
    let S := primesLE r \ (a n).primeFactors
    by_cases full : (a n).primeFactors = primesLE r
    · exact ⟨n,r,full,sub⟩
    have ne : S.Nonempty := sdiff_nonempty.mpr
      (fun h => full (Subset.antisymm top h))
    have alt : primesLE b ⊆ S ∨ Disjoint (primesLE b) S := by
      rcases mono with h|h
      · exact Or.inr (Finset.disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 (h x))
      exact Or.inl fun _ x => mem_sdiff.mpr ⟨sub x,fun y => Finset.disjoint_left.mp h x y⟩
    have diff : (a n).primeFactors.card ≠ S.card := by
      have size : S.card = (primesLE r).card - (a n).primeFactors.card :=
        card_sdiff_of_subset top
      have := card_le_card top
      rcases mono with h|h
      · have := card_le_card h
        omega
      have low : primesLE b ⊆ S :=
        fun _ x => mem_sdiff.mpr ⟨sub x,fun y => Finset.disjoint_left.mp h x y⟩
      have := card_le_card low
      omega
    obtain ⟨j,_,e⟩ := complement ha hr top diff
    have pf : (a j).primeFactors = S := by
      rw [e]
      exact Nat.primeFactors_prod (fun _ h => (mem_primesLE.mp (mem_sdiff.mp h).1).2)
    let t := S.max' ne
    have ht : t ∈ S := max'_mem _ ne
    have lt : t < r := by
      obtain ⟨x,y⟩ := mem_sdiff.mp ht
      exact lt_of_le_of_ne (mem_primesLE.mp x).1 (fun e => y (e.symm ▸ hr))
    have bd : primesLE t ⊆ primesLE r :=
      fun _ h => mem_primesLE.mpr ⟨(mem_primesLE.mp h).1.trans lt.le,(mem_primesLE.mp h).2⟩
    refine ih t lt (n:=j) (by rwa [pf]) ?_ ((card_le_card bd).trans_lt many) (by rwa [pf])
    rw [pf]
    exact fun i h => mem_primesLE.mpr ⟨le_max' _ _ h,(mem_primesLE.mp (mem_sdiff.mp h).1).2⟩

theorem covers (rich : H1) (ha : IsLexEarliest a) (x : ℕ) (hx : 1 ≤ x) : ∃ j, a j = x := by
  apply frequent_neighbor ha hx
  intro N
  obtain ⟨s,hs,ps⟩ := Nat.exists_infinite_primes (x+(range N).sup a+1)
  obtain ⟨b,n,r,bs,hr,top,many,mono⟩ := rich a ha s
  obtain ⟨j,t,e,sub⟩ := descend ha hr top many mono
  have st : s ∈ primesLE t := sub (mem_primesLE.mpr ⟨bs,ps⟩)
  have ge : N ≤ j := by
    by_contra! bad
    have sj : s ∈ (a j).primeFactors := by rwa [e]
    have := (le_of_mem_primeFactors sj).trans (Finset.le_sup (f:=a) (mem_range.mpr bad))
    omega
  have prop : x.primeFactors ⊂ primesLE t := by
    refine (ssubset_iff_of_subset ?_).mpr ⟨s,st,?_⟩
    · intro u hu
      exact sub (mem_primesLE.mpr ⟨by have := le_of_mem_primeFactors hu;omega,prime_of_mem_primeFactors hu⟩)
    intro h
    have := le_of_mem_primeFactors h
    omega
  refine ⟨j,ge,?_⟩
  rw [adjacency (ha.1.1 _) hx,e]
  exact ⟨(card_lt_card prop).ne',t,union_eq_left.mpr (Finset.ssubset_iff_subset_ne.mp prop).1⟩

/-- The q multiples of a primorial give q distinct successors below q
if q is skipped. -/
lemma low_forced (ha : IsLexEarliest a) (hq : q.Prime) (lt : q < p)
    (rank : (primesBelow p).card ≠ 1)
    (diff : (a n).primeFactors.card ≠ (primesBelow p).card)
    (cont : ∃ b, (a n).primeFactors ∪ primesBelow p = primesLE b)
    (cost : q * primorial (p-1) < a (n+1)) :
    ∃ i ≤ n+1, a i = q := by
  classical
  by_contra! miss
  let u := primorial (p-1)
  have pos : 0 < u := primorial_pos _
  have pf : ∀ j ∈ Icc 1 q, (j*u).primeFactors = primesBelow p := by
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    rw [Nat.primeFactors_mul (Nat.ne_of_gt lo) pos.ne']
    unfold u
    rw [primeFactors_primorial,← primesBelow_eq_primesLE_sub_one]
    apply union_eq_right.mpr
    intro r hr
    exact mem_primesBelow.mpr ⟨(le_of_mem_primeFactors hr).trans_lt (hi.trans_lt lt),
      prime_of_mem_primeFactors hr⟩
  have used : ∀ j ∈ Icc 1 q, ∃ i ≤ n, a i = j*u := by
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    have jp := Nat.mul_pos lo pos
    apply smaller_used ha jp _ ((Nat.mul_le_mul_right u hi).trans_lt cost)
    rw [adjacency (ha.1.1 _) jp,pf j hj]
    exact ⟨diff,cont⟩
  choose! i hi eq using used
  have send : ∀ j ∈ Icc 1 q, a (i j+1) ∈ Ico 1 q := by
    intro j hj
    have adj : Adj (a (i j)) q := by
      rw [adjacency (ha.1.1 _) hq.pos, eq j hj, pf j hj,hq.primeFactors,card_singleton]
      refine ⟨rank,p-1,?_⟩
      rw [← primesBelow_eq_primesLE_sub_one]
      exact union_eq_left.mpr (singleton_subset_iff.mpr (mem_primesBelow.mpr ⟨lt,hq⟩))
    have ub := local_le ha (i j+1) q hq.pos (fun k hk => miss k (by have := hi j hj;omega))
      (by intro k e; rwa [Nat.succ.inj e])
    exact mem_Ico.mpr ⟨ha.1.1 _,lt_of_le_of_ne ub (miss _ (by have := hi j hj;omega))⟩
  have inj : Set.InjOn (fun j => a (i j+1)) (Icc 1 q) := by
    intro j hj k hk e
    have h := Nat.succ.inj (ha.1.2.1 e)
    exact mul_right_cancel₀ pos.ne' ((eq j hj).symm.trans ((congrArg a h).trans (eq k hk)))
  have cnt := Finset.card_le_card_of_injOn (fun j => a (i j+1)) send inj
  rw [Nat.card_Icc,Nat.card_Ico] at cnt
  have := hq.pos
  omega

theorem inversion_gap (ha : IsLexEarliest a) (hp : p.Prime)
    (hq : q.Prime) (lt : q < p) (hit : a (n+1) = p)
    (miss : ∀ i ≤ n, a i ≠ q) :
    p ∉ (a n).primeFactors ∧ (∃ r ∈ (a n).primeFactors, p < r) ∧
    primesBelow p ⊆ (a n).primeFactors := by
  have adj := ha.1.2.2 n
  rw [hit,adjacency (ha.1.1 n) hp.pos,hp.primeFactors,card_singleton] at adj
  obtain ⟨rank,k,eq⟩ := adj
  have kp : p ∈ primesLE k := by rw [← eq];simp
  have sub : primesBelow p ⊆ (a n).primeFactors := by
    intro r hr
    obtain ⟨rp,pr⟩ := mem_primesBelow.mp hr
    have rk : r ∈ primesLE k := mem_primesLE.mpr ⟨rp.le.trans (mem_primesLE.mp kp).1,pr⟩
    rw [← eq] at rk
    exact (mem_union.mp rk).resolve_right (by simp [rp.ne])
  have no : ¬ ∃ b, (a n).primeFactors = primesLE b := by
    rintro ⟨b,hb⟩
    have allow : Adj (a n) q := by
      rw [adjacency (ha.1.1 _) hq.pos,hq.primeFactors,card_singleton]
      refine ⟨rank,b,?_⟩
      rw [union_eq_left.mpr (singleton_subset_iff.mpr (sub (mem_primesBelow.mpr ⟨lt,hq⟩)))]
      exact hb
    obtain ⟨i,hi,e⟩ := smaller_used ha hq.pos allow (by rwa [hit])
    exact miss i hi e
  refine ⟨fun h => no ⟨k,by rwa [union_eq_left.mpr (singleton_subset_iff.mpr h)] at eq⟩,?_,sub⟩
  by_contra! all
  apply no
  refine ⟨p-1,?_⟩
  rw [← primesBelow_eq_primesLE_sub_one]
  apply Subset.antisymm _ sub
  intro r hr
  have ne : r ≠ p := by
    rintro rfl
    exact no ⟨k,by rwa [union_eq_left.mpr (singleton_subset_iff.mpr hr)] at eq⟩
  exact mem_primesBelow.mpr ⟨lt_of_le_of_ne (all r hr) ne, prime_of_mem_primeFactors hr⟩

theorem inversion_barrier {a : ℕ → ℕ} {n p q : ℕ} (ha : IsLexEarliest a)
    (hp : p.Prime) (hq : q.Prime) (lt : q < p) (hit : a (n+2) = p)
    (miss : ∀ i ≤ n+1, a i ≠ q) (rank : (primesBelow p).card ≠ 1) :
    p ∈ (a n).primeFactors ∧
      ((a n).primeFactors.card = (primesBelow p).card ∨
        ¬ ∃ b, (a n).primeFactors ∪ primesBelow p = primesLE b) := by
  obtain ⟨absent,⟨r,hr,pr⟩,sub⟩ := inversion_gap ha hp hq lt hit miss
  have cost : q * primorial (p-1) < a (n+1) := by
    have nr : r ∉ primesBelow p := fun h => pr.not_ge (mem_primesBelow.mp h).1.le
    have hsub : insert r (primesBelow p) ⊆ (a (n+1)).primeFactors := insert_subset hr sub
    have div := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (a (n+1)).prod_primeFactors_dvd
    rw [prod_insert nr,primesBelow_eq_primesLE_sub_one,← primorial_eq_prod_primesLE] at div
    exact (Nat.mul_lt_mul_of_pos_right (lt.trans pr) (primorial_pos _)).trans_le
      (Nat.le_of_dvd (ha.1.1 _) div)
  constructor
  · obtain ⟨_,b,eq⟩ := (adjacency (ha.1.1 _) (ha.1.1 _)).mp (ha.1.2.2 n)
    have rb : r ∈ primesLE b := by rw [← eq]; exact mem_union_right _ hr
    have pb := mem_primesLE.mpr ⟨pr.le.trans (mem_primesLE.mp rb).1,hp⟩
    rw [← eq] at pb
    exact (mem_union.mp pb).resolve_right absent
  · apply or_iff_not_imp_left.mpr
    intro diff cont
    obtain ⟨j,hj,e⟩ := low_forced ha hq lt rank diff cont cost
    exact miss j hj e

-- Initial term from @jh005479-sudo's extension proof, desk #804386.
theorem start {a : ℕ→ℕ} (lex : IsLexEarliest a) : a 0=1 := by
  have h := local_le lex 0 1 (by decide) (by omega) (by omega)
  have := lex.1.1 0
  omega

/-- In the equal-cardinality case, delete q and use the first q−1
multiples. Their successors cannot use 1 since it occurs first. -/
lemma deletion (ha : IsLexEarliest a) (hq : q.Prime) (lt : q < p)
    (rank : 3 ≤ (primesBelow p).card)
    (has : q ∈ (a n).primeFactors)
    (equal : (a n).primeFactors.card = (primesBelow p).card)
    (cont : ∃ b, (a n).primeFactors ∪ primesBelow p = primesLE b)
    (cost : primorial (p-1) ≤ a (n+1)) :
    ∃ i ≤ n+1, a i = q := by
  classical
  by_contra! miss
  let S := (primesBelow p).erase q
  let u := ∏ r ∈ S, r
  have mem : q ∈ primesBelow p := mem_primesBelow.mpr ⟨lt,hq⟩
  have fac : q*u = primorial (p-1) := by
    rw [primorial_eq_prod_primesLE, ← primesBelow_eq_primesLE_sub_one]
    exact mul_prod_erase (primesBelow p) id mem
  have pos : 0 < u := Nat.pos_of_mul_pos_left (fac.symm ▸ primorial_pos _)
  have size : S.card = (primesBelow p).card - 1 := card_erase_of_mem mem
  have pf : ∀ j ∈ Ico 1 q, (j*u).primeFactors = S := by
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Ico.mp hj
    have pu : u.primeFactors = S :=
      Nat.primeFactors_prod (fun r hr => (mem_primesBelow.mp (mem_of_mem_erase hr)).2)
    rw [Nat.primeFactors_mul (Nat.ne_of_gt lo) pos.ne',pu]
    apply union_eq_right.mpr
    intro r hr
    have l := (le_of_mem_primeFactors hr).trans_lt hi
    exact mem_erase.mpr ⟨l.ne,mem_primesBelow.mpr ⟨l.trans lt,prime_of_mem_primeFactors hr⟩⟩
  have used : ∀ j ∈ Ico 1 q, ∃ i ≤ n, a i = j*u := by
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Ico.mp hj
    have jp := Nat.mul_pos lo pos
    apply smaller_used ha jp _ ((Nat.mul_lt_mul_of_pos_right hi pos).trans_le (fac.le.trans cost))
    rw [adjacency (ha.1.1 _) jp,pf j hj]
    obtain ⟨b,hb⟩ := cont
    refine ⟨by omega,b,?_⟩
    rw [← hb]
    ext r
    by_cases h : r=q
    · simp [h,has]
    · simp [S,h]
  choose! i hi eq using used
  have send : ∀ j ∈ Ico 1 q, a (i j+1) ∈ Ico 2 q := by
    intro j hj
    have adj : Adj (a (i j)) q := by
      rw [adjacency (ha.1.1 _) hq.pos, eq j hj, pf j hj,hq.primeFactors,card_singleton]
      refine ⟨by omega,p-1,?_⟩
      rw [← primesBelow_eq_primesLE_sub_one]
      ext r
      by_cases h : r=q
      · simp [h,mem]
      · simp [S,h]
    have ub := local_le ha (i j+1) q hq.pos (fun k hk => miss k (by have := hi j hj;omega))
      (by intro k e; rwa [Nat.succ.inj e])
    have ne : a (i j+1) ≠ 1 := by
      intro e
      have := ha.1.2.1 (e.trans (start ha).symm)
      omega
    exact mem_Ico.mpr ⟨by have := ha.1.1 (i j+1); omega,
      lt_of_le_of_ne ub (miss _ (by have := hi j hj;omega))⟩
  have inj : Set.InjOn (fun j => a (i j+1)) (Ico 1 q) := by
    intro j hj k hk e
    have h := Nat.succ.inj (ha.1.2.1 e)
    exact mul_right_cancel₀ pos.ne' ((eq j hj).symm.trans ((congrArg a h).trans (eq k hk)))
  have cnt := Finset.card_le_card_of_injOn (fun j => a (i j+1)) send inj
  rw [Nat.card_Ico,Nat.card_Ico] at cnt
  have := hq.two_le
  omega

-- By @koganei in PR #275321, desk #2491789.
/-- Among all sets of this cardinality the initial set of primes is the
unique minimizer of the product. -/
lemma least_product (T : Finset ℕ) (pr : ∀ q ∈ T, Nat.Prime q)
    (card : T.card = (primesBelow p).card)
    (prod : (∏ q ∈ T, q) ≤ ∏ q ∈ primesBelow p, q) :
    T = primesBelow p := by
  let B := primesBelow p
  have cr : (B \ T).card = (T \ B).card := by
    rw [card_sdiff,card_sdiff,inter_comm,card]
  by_contra h
  have ne : (B \ T).Nonempty := by
    by_contra! empty
    have sub : B ⊆ T := by
      intro q hq
      by_contra bad
      exact (Finset.not_nonempty_iff_eq_empty.mpr empty) ⟨q,mem_sdiff.mpr ⟨hq,bad⟩⟩
    exact h (eq_of_subset_of_card_le sub card.le).symm
  have less : (∏ q ∈ B \ T, q) < ∏ q ∈ T \ B, q := by
    calc
      _ < ∏ _q ∈ B \ T, p :=
        prod_lt_prod_of_nonempty (fun _ h => (mem_primesBelow.mp (mem_sdiff.mp h).1).2.pos)
          (fun _ h => (mem_primesBelow.mp (mem_sdiff.mp h).1).1) ne
      _ = ∏ _q ∈ T \ B, p := by simp [cr]
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro q hq
        by_contra! bad
        exact (mem_sdiff.mp hq).2 (mem_primesBelow.mpr ⟨bad,pr _ (mem_sdiff.mp hq).1⟩)
  have positive : 0 < ∏ q ∈ B ∩ T, q :=
    prod_pos fun q hq => (pr _ (mem_inter.mp hq).2).pos
  have fin := Nat.mul_lt_mul_of_pos_right less positive
  rw [← prod_union (disjoint_sdiff_inter B T),sdiff_union_inter,inter_comm,
    ← prod_union (disjoint_sdiff_inter T B),sdiff_union_inter] at fin
  exact (not_lt_of_ge prod) fin

lemma below_add (hp : p.Prime) : primesBelow (p+1) = insert p (primesBelow p) := by
  ext i
  simp only [mem_primesBelow,mem_insert]
  constructor
  · rintro ⟨a,b⟩
    by_cases h : i=p
    · exact Or.inl h
    · exact Or.inr ⟨by omega,b⟩
  rintro (rfl|⟨a,b⟩)
  · exact ⟨by omega,hp⟩
  · exact ⟨by omega,b⟩

lemma before_hole (ha : IsLexEarliest a) (hp : p.Prime) (hq : q.Prime)
    (lt : q < p) (rank : 3 ≤ (primesBelow p).card)
    (eq : (a (n+1)).primeFactors.card = (primesBelow p).card)
    (inp : p ∈ (a (n+1)).primeFactors)
    (out : q ∉ (a (n+1)).primeFactors)
    (miss : ∀ i ≤ n+2, a i ≠ q) :
    ¬ ∃ b, (a n).primeFactors ∪ primesLE p = primesLE b := by
  rintro ⟨b,hb⟩
  obtain ⟨diff,c,hc⟩ := (adjacency (ha.1.1 _) (ha.1.1 _)).mp (ha.1.2.2 n)
  have pc : p ∈ primesLE c := hc ▸ mem_union_right (a n).primeFactors inp
  have qc : q ∈ primesLE c := mem_primesLE.mpr ⟨lt.le.trans (mem_primesLE.mp pc).1,hq⟩
  rw [← hc] at qc
  have has := (mem_union.mp qc).resolve_right out
  have nq : q ∈ primesLE p := mem_primesLE.mpr ⟨lt.le,hq⟩
  have pe : primesBelow (p+1) = primesLE p := by
    rw [primesBelow_eq_primesLE_sub_one, Nat.add_sub_cancel]
  have np : p ∉ primesBelow p := fun h => (mem_primesBelow.mp h).1.false
  have len : (primesLE p).card = (primesBelow p).card + 1 := by
    rw [← pe,below_add hp,card_insert_of_notMem np]
  let S := (primesLE p).erase q
  let t := ∏ i ∈ S, i
  have sz : S.card = (primesBelow p).card := by
    unfold S
    rw [card_erase_of_mem nq,len,Nat.add_sub_cancel]
  have pos : 0 < t := prod_pos fun i h => (mem_primesLE.mp (mem_of_mem_erase h)).2.pos
  have tf : t.primeFactors = S :=
    Nat.primeFactors_prod (fun i h => (mem_primesLE.mp (mem_of_mem_erase h)).2)
  have upper : t ≤ a (n+1) := by
    by_contra! bad
    have hcard : (insert q (a (n+1)).primeFactors).card = (primesBelow (p+1)).card := by
      rw [card_insert_of_notMem out,eq,pe,len]
    have smaller : (∏ i ∈ insert q (a (n+1)).primeFactors, i) < ∏ i ∈ primesBelow (p+1), i := by
      rw [prod_insert out,pe]
      have fac : q*t = ∏ i ∈ primesLE p, i := mul_prod_erase (primesLE p) id nq
      rw [← fac]
      exact Nat.mul_lt_mul_of_pos_left
        ((Nat.le_of_dvd (ha.1.1 _) (a (n+1)).prod_primeFactors_dvd).trans_lt bad) hq.pos
    have e := least_product _ (fun i h => (mem_insert.mp h).elim
      (fun e => e.symm ▸ hq) prime_of_mem_primeFactors) hcard smaller.le
    rw [e] at smaller
    exact smaller.false
  have prior : ∃ i ≤ n+1, a i = t := by
    rcases upper.eq_or_lt with e|l
    · exact ⟨n+1,le_rfl,e.symm⟩
    have adj : Adj (a n) t := by
      rw [adjacency (ha.1.1 _) pos,tf]
      refine ⟨by omega,b,?_⟩
      rw [← hb]
      ext i
      by_cases h : i=q
      · simp [h,has]
      · simp [S,h]
    obtain ⟨j,hj,e⟩ := smaller_used ha pos adj l
    exact ⟨j,by omega,e⟩
  obtain ⟨j,hj,e⟩ := prior
  have adj : Adj (a j) q := by
    rw [adjacency (ha.1.1 _) hq.pos,e,tf,hq.primeFactors,card_singleton]
    refine ⟨by omega,p,?_⟩
    ext i
    by_cases h : i=q
    · simp [h,nq]
    · simp [S,h]
  have div := divides_next (n:=j) ha hq (by rw [e,tf];exact notMem_erase _ _)
    (by rw [e,tf];exact ⟨p,mem_erase.mpr ⟨lt.ne',mem_primesLE.mpr ⟨le_rfl,hp⟩⟩,lt⟩)
  have ub := local_le ha (j+1) q hq.pos (fun i hi => miss i (by omega))
    (by intro i h; rwa [Nat.succ.inj h])
  exact miss _ (show j+1 ≤ n+2 by omega) (le_antisymm ub (Nat.le_of_dvd (ha.1.1 _) div))

theorem order_step (ha : IsLexEarliest a) (hp : p.Prime) (hq : q.Prime)
    (lt : q < p) (hit : a (n+3) = p) (miss : ∀ i ≤ n+2, a i ≠ q)
    (rank : 3 ≤ (primesBelow p).card)
    (initialSet : ∀ j ∈ ({n, n+1} : Finset ℕ), ∃ b, (a j).primeFactors ∪ primesLE p = primesLE b) :
    False := by
  obtain ⟨inp,alt⟩ := inversion_barrier (n := n+1) ha hp hq lt hit miss (by omega)
  have cont : ∃ b, (a (n+1)).primeFactors ∪ primesBelow p = primesLE b := by
    obtain ⟨b,hb⟩ := initialSet (n+1) (by simp)
    refine ⟨b,?_⟩
    have pe : primesBelow (p+1) = primesLE p := by
      rw [primesBelow_eq_primesLE_sub_one, Nat.add_sub_cancel]
    rw [← hb, ← pe, below_add hp]
    ext t
    by_cases h : t = p
    · simp [h,inp]
    · simp [h]
  have eq := alt.resolve_right (fun h => h cont)
  have absent : q ∉ (a (n+1)).primeFactors := by
    intro has
    obtain ⟨_,_,sub⟩ := inversion_gap (n := n+2) ha hp hq lt hit miss
    have cost : primorial (p-1) ≤ a (n+2) := by
      rw [primorial_eq_prod_primesLE, ← primesBelow_eq_primesLE_sub_one]
      exact Nat.le_of_dvd (ha.1.1 _) (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
        (a (n+2)).prod_primeFactors_dvd)
    obtain ⟨i,hi,e⟩ := deletion ha hq lt rank has eq cont cost
    exact miss i hi e
  exact before_hole ha hp hq lt rank eq inp absent miss (initialSet n (by simp))

-- The first four entries of @koganei's initial-segment check, PR #275321.
set_option maxHeartbeats 4000000 in
theorem initial_eq (lex : IsLexEarliest a) (i : ℕ) (hi : i ≤ 3) : a i = [1,2,6,3][i]?.getD 0 := by
  let compatible (x y : ℕ) : Bool :=
    decide (x.primeFactors.card ≠ y.primeFactors.card) &&
      (List.range (max x y + 1)).any fun r =>
        decide (x.primeFactors ∪ y.primeFactors = primesLE r)

  have compatible_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
      compatible x y = true ↔ Adj x y := by
    rw [adjacency hx hy]
    simp only [compatible,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range]
    apply and_congr_right
    intro _
    constructor
    · exact fun ⟨r,_,e⟩ => ⟨r,e⟩
    rintro ⟨r,hr⟩
    refine ⟨min r (max x y),by omega,?_⟩
    ext p
    constructor
    · intro hp
      have b : p ≤ max x y := (mem_union.mp hp).elim
        (fun h => (le_of_mem_primeFactors h).trans (le_max_left _ _))
        (fun h => (le_of_mem_primeFactors h).trans (le_max_right _ _))
      obtain ⟨l,t⟩ := mem_primesLE.mp (hr ▸ hp)
      exact mem_primesLE.mpr ⟨le_min l b,t⟩
    intro hp
    obtain ⟨l,t⟩ := mem_primesLE.mp hp
    rw [hr]
    exact mem_primesLE.mpr ⟨l.trans (min_le_left _ _),t⟩

  let initial (i : ℕ) : ℕ := [1,2,6,3][i]?.getD 0

  let initialTest (i : ℕ) : Bool :=
    let x := initial i
    let y := initial (i+1)
    decide (0 < y) && compatible x y &&
      ((List.range (i+1)).all fun j => decide (initial j ≠ y)) &&
      ((List.range y).all fun z => decide (z=0) || !compatible x z ||
        (List.range (i+1)).any fun j => decide (initial j = z))

  have start_checked : (List.range 3).all initialTest = true := by decide +kernel

  change a i = initial i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [start lex];rfl
    | succ i =>
      have hs := List.all_eq_true.mp start_checked i (List.mem_range.mpr (by omega))
      simp only [initialTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
        List.mem_range,Bool.or_eq_true,List.any_eq_true] at hs
      obtain ⟨⟨⟨pos,ok⟩,fresh⟩,small⟩ := hs
      have e := ih i (by omega) (by omega)
      have pi := lex.1.1 i
      rw [e] at pi
      apply Nat.le_antisymm
      · apply local_le lex _ _ pos
        · intro j hj
          rw [ih j hj (by omega)]
          exact fresh j hj
        rintro j eq
        have : j=i := by omega
        subst j
        rw [e]
        exact (compatible_iff pi pos).mp ok
      by_contra! bad
      have nz := lex.1.1 (i+1)
      have ed := lex.1.2.2 i
      rw [e] at ed
      rcases small _ bad with (z|nc)|⟨j,hj,eq⟩
      · omega
      · simp [(compatible_iff pi nz).mpr ed] at nc
      · rw [← ih j hj (by omega)] at eq
        have := lex.1.2.1 eq
        omega

theorem three (hp : 7 ≤ p) : 3 ≤ (primesBelow p).card := by
  have s : primesBelow 7 ⊆ primesBelow p := by
    intro i hi
    obtain ⟨x,t⟩ := mem_primesBelow.mp hi
    exact mem_primesBelow.mpr ⟨x.trans_le hp,t⟩
  exact (show 3 ≤ (primesBelow 7).card by decide).trans (card_le_card s)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375281.main := by
  intro rich gap a ha
  refine ⟨covers rich ha,?_⟩
  intro i j pi pj lt
  have e0 := start ha
  have e1 : a 1 = 2 := initial_eq ha 1 (by decide)
  have e2 : a 2 = 6 := initial_eq ha 2 (by decide)
  have e3 : a 3 = 3 := initial_eq ha 3 (by decide)
  have small : a i < 5 → i < j := by
    intro l
    have opt : a i = 2 ∨ a i = 3 := by
      have := pi.two_le
      have ne : a i ≠ 4 := by intro h;rw [h] at pi;exact (by decide : ¬Nat.Prime 4) pi
      omega
    have not2 : j ≠ 2 := by
      rintro rfl
      rw [e2] at pj
      exact (by decide : ¬Nat.Prime 6) pj
    have distinct : i ≠ j := by rintro rfl;omega
    rcases opt with e|e
    · have first := ha.1.2.1 (e.trans e1.symm)
      have : j ≠ 0 := by rintro rfl;omega
      omega
    have third := ha.1.2.1 (e.trans e3.symm)
    have forbidden : j ≠ 0 ∧ j ≠ 1 := by
      constructor <;> rintro rfl <;> omega
    omega
  by_cases l : a i < 5
  · exact small l
  have ne : a j ≠ 6 := by intro e;rw [e] at pj;exact (by decide : ¬Nat.Prime 6) pj
  have high : 7 ≤ a j := by omega
  have low : 3 ≤ j := by
    by_contra! h
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  obtain ⟨n,rfl⟩ : ∃ n, j = n+3 := ⟨j-3,by omega⟩
  by_contra! bad
  have miss : ∀ k ≤ n+2, a k ≠ a i := by
    intro k hk e
    have := ha.1.2.1 e
    omega
  exact order_step (n:=n) ha pj pi lt rfl miss (three high) (gap a ha n pj high)

end OMA.R_oeis_a375281_R2
