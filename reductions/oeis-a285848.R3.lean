import OMAStatements.S_oeis_a285848

-- Reduction oeis-a285848.R3
-- Credit: @Cameron-Lyons
/-!
# A local prime-load criterion for A285848

The only input about this particular sequence is H1. It allows a fraction
5/p of odd rows to carry a fixed prime p ≥ 7, compared with the predicted
3/p. It gives no information about 3 or 5.

H2 is a finite incidence problem on two adjacent intervals. A product
measure argument is in LeftToSolve notes 2936231 through 2936236.
H3 is a coprimality sieve for disjoint sparse sets. It is used first
with singleton sets of missing targets and then with ancestor chains.

The parity argument follows @koganei (PR 200822). The ancestor counting
idea is also in PR 269013. The two uses of the sieve follow @mariebks's
density criterion on the A285848 board. Here the density estimate comes
from averaging over finitely many dyadic windows at a record of excess.
-/

namespace OMA.R_oeis_a285848_R3

open OMA.S_oeis_a285848 Finset Filter

/-- A mark means that p divides the row or one of its predecessors. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA285848 a → ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∀ D : ℕ, ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, m ≤ N → N < 2*m →
      ∀ T : Finset ℕ, T ⊆ Ioc m N →
        (∀ i ∈ T, Odd i ∧ 2*m < a i ∧
          ∃ x j : ℕ, 0 < x ∧ p ∣ x ∧ a^[j] x = i) →
        D*(2*p*T.card) ≤ D*(5*(N-m)) + N

/-- The left interval contains ranks j with odd labels 2j-1. The right
interval contains rows i carrying pairwise disjoint sets S i of witnesses.
Large prime incidences are controlled by disjointness. Only finitely many
individual bounds are requested, with a uniform error allowance. -/
def H2 : Prop :=
  ∀ k C : ℕ, 0 < k → ∃ P D L : ℕ, ∀ N m w : ℕ, L ≤ N →
    0 < w → m + w = N → N < 2*m → N ≤ C*w →
    ∀ A B : Finset ℕ, A ⊆ Ioc m N → B ⊆ Ioc (m-w) m →
    ∀ S : ℕ → Finset ℕ, (∀ i ∈ A, S i ⊆ Icc 1 N) →
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (S i) (S j)) →
    (∀ i ∈ A, Even i → ∀ x ∈ S i, x = i) →
    (∀ i ∈ A, ∀ j ∈ B, ∃ x ∈ S i, ¬ Nat.Coprime (2*j-1) x) →
    (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ P → ∀ T : Finset ℕ, T ⊆ A →
      (∀ i ∈ T, Odd i ∧ ∃ x ∈ S i, p ∣ x) → D*(2*p*T.card) ≤ D*(5*w) + N) →
    k*(A.card + B.card) ≤ k*w + w

/-- A short queue clears. On each step where some surviving set is coprime
to the slot 2(t+r+1)-d, the number waiting must strictly decrease. At an
even slot all the labels are odd. Each set grows geometrically above b. -/
def H3 : Prop :=
  ∀ b k : ℕ, 0 < k → ∃ D L : ℕ, 0 < D ∧ ∀ N t d : ℕ,
    L ≤ N → t ≤ N → d ≤ 1 → ∀ U S : ℕ → Finset ℕ,
    D*(U 0).card ≤ N →
    (∀ i ∈ U 0, S i ⊆ Icc 1 (2*N)) →
    (∀ i ∈ U 0, ∀ j ∈ U 0, i ≠ j → Disjoint (S i) (S j)) →
    (∀ i ∈ U 0, ∀ x ∈ S i, d = 0 → Odd x) →
    (∀ i ∈ U 0, ∀ x ∈ S i, ∀ y ∈ S i, b ≤ x → x < y → 3*x ≤ 2*y) →
    (∀ r < N/k, U (r+1) ⊆ U r) →
    (∀ r < N/k, ∀ i ∈ U (r+1), (∀ x ∈ S i, Nat.Coprime (2*(t+r+1)-d) x) →
      (U (r+1)).card < (U r).card) → U (N/k) = ∅

variable {a : ℕ → ℕ}

private lemma it_pos {f : ℕ → ℕ} (hf : ∀ i, 0 < i → 0 < f i)
    {x : ℕ} (hx : 0 < x) (j : ℕ) : 0 < f^[j] x := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact hf _ ih

/-- Fresh prime extension, in the spirit of @koganei (PR 200822).
A proposed y at index n is legal if it is coprime to every earlier
ancestor whose path stays inside the prefix. -/
private lemma greedy (ha : IsA285848 a) {n y : ℕ} (hn : 0 < n)
    (hy : n ≤ y) (heq : n = y → n = 1)
    (fresh : ∀ i, 0 < i → i < n → a i ≠ y)
    (cop : ∀ x k : ℕ, 0 < x → x ≤ n → a^[k] x = n →
      (∀ r < k, a^[r] x < n) → Nat.Coprime y x) : a n ≤ y := by
  classical
  let B := y + (range n).sup a
  let p := fun i : ℕ => Nat.nth Nat.Prime (B+i)
  have big (i : ℕ) : B+i < p i := by
    have := Nat.add_two_le_nth_prime (B+i)
    dsimp [p]
    omega
  have grow : StrictMono p := fun _ _ hab =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_left hab B)
  let f (i : ℕ) := if i < n then a i else if i = n then y else p i
  have old {i} (hi : i < n) : f i = a i := if_pos hi
  have mid : f n = y := by simp [f]
  have new {i} (hi : n < i) : f i = p i := by simp [f, hi.ne', hi.not_gt]
  have high {i} (hi : n < i) : B + i < f i := (new hi).symm ▸ big i
  have low {i} (hi : i ≤ n) : f i ≤ B := by
    rcases hi.eq_or_lt with rfl | lt
    · rw [mid]; exact Nat.le_add_right _ _
    · rw [old lt]
      exact (Finset.le_sup (f := a) (Finset.mem_range.mpr lt)).trans (Nat.le_add_left _ _)
  have fp (i) (hi : 0 < i) : 0 < f i := by
    rcases lt_trichotomy i n with l | rfl | g
    · rw [old l]; exact ha.1.1 _ hi
    · rw [mid]; omega
    · have := high g; omega
  have noeq (i j) (hi : 0 < i) (lt : i < j) : f i ≠ f j := by
    rcases lt_or_ge n j with hj | hj
    · rcases lt_or_ge n i with g | l
      · rw [new g, new hj]; exact (grow lt).ne
      · have := low l; have := high hj; omega
    · rw [old (lt.trans_le hj)]
      rcases hj.eq_or_lt with rfl | jl
      · rw [mid]; exact fresh i hi lt
      · rw [old jl]; exact fun e => lt.ne (ha.1.2.1 i j hi (by omega) e)
  have bound (x k : ℕ) : x ≤ n ∨ x ≤ f^[k] x := by
    by_cases h : x ≤ n
    · exact .inl h
    right
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := high (show n < f^[k] x by omega)
      omega
  have history (x k : ℕ) (hk : f^[k] x ≤ n) :
      a^[k] x = f^[k] x ∧ (∀ r < k, a^[r] x < n) ∨ n = 1 := by
    by_cases h1 : n = 1
    · exact .inr h1
    left
    induction k with
    | zero => exact ⟨rfl,by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hk
      have lt : f^[k] x < n := by
        rcases lt_trichotomy (f^[k] x) n with l | e | g
        · exact l
        · rw [e,mid] at hk; exact (h1 (heq (hy.antisymm hk))).elim
        · have := high g; omega
      obtain ⟨eq,h⟩ := ih lt.le
      refine ⟨?_,fun r hr => ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eq, old lt]
      · rcases (Nat.le_of_lt_succ hr).eq_or_lt with rfl | rlt
        · exact eq.trans_lt lt
        · exact h _ rlt
  have from_start (x : ℕ) (hx : 0 < x) (k : ℕ) : Nat.Coprime (f^[k+1] x) x := by
    rw [Function.iterate_succ_apply']
    rcases lt_trichotomy (f^[k] x) n with l | e | g
    · obtain ⟨eq,_⟩ | one := history x k l.le
      · have h := ha.1.2.2 x hx (k+1) 0 (Nat.zero_lt_succ k)
        rw [Function.iterate_succ_apply', eq] at h
        rw [old l]; exact h
      · have := it_pos fp hx k; omega
    · have xle : x ≤ n := by have := bound x k; omega
      rw [e,mid]
      obtain ⟨eq,h⟩ | one := history x k e.le
      · exact cop x k hx xle (eq.trans e) h
      · rw [show x = 1 by omega]; simp
    · rw [new g]
      apply (Nat.prime_nth_prime _).coprime_iff_not_dvd.mpr
      intro dvd
      have h := Nat.le_of_dvd hx dvd
      change p (f^[k] x) ≤ x at h
      have := big (f^[k] x)
      have := bound x k
      omega
  have ok : Admissible f := by
    refine ⟨fp,?_,?_⟩
    · intro i j hi hj he
      exact le_antisymm (le_of_not_gt fun g => noeq j i hj g he.symm)
        (le_of_not_gt fun l => noeq i j hi l he)
    · intro x hx i j h
      rw [show i = (i-j-1+1)+j by omega, Function.iterate_add_apply]
      exact from_start _ (it_pos fp hx j) _
  by_contra! bad
  obtain ⟨i,hi,hagree,lt⟩ := ha.2 f ok ⟨n,hn,by omega⟩
  rcases lt_trichotomy i n with l | rfl | g
  · exact lt.ne (old l).symm
  · omega
  · have := hagree n hn g; omega



lemma one (ha : IsA285848 a) : a 1 = 1 := by
  refine le_antisymm (greedy ha (by decide) le_rfl (by simp) ?_ ?_) (ha.1.1 1 (by decide))
  · intros; omega
  · intros; simp

-- The odd values through n+1 are covered before the next row.
lemma initial (ha : IsA285848 a) {n : ℕ} (hn : 0 < n) :
    (∀ i, 0 < i → i ≤ n → Odd (a i)) ∧
    (∀ y : ℕ, Odd y → y ≤ n+1 → ∃ i, 0 < i ∧ i ≤ n ∧ a i = y) ∧
    (∀ i, 1 < i → i ≤ n → ∃ x j : ℕ, 0 < x ∧ Even x ∧ a^[j] x = i) := by
  have first := one ha
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨?_,?_,?_⟩
    · intro i hi le
      simp [show i = 1 by omega,first]
    · rintro y ⟨j,hj⟩ le
      exact ⟨1,by omega,by omega,by omega⟩
    · intros; omega
  | succ n hn ih =>
    have root : ∃ x j : ℕ, 0 < x ∧ Even x ∧ a^[j] x = n+1 := by
      rcases Nat.even_or_odd (n+1) with h|h
      · exact ⟨n+1,0,by omega,h,rfl⟩
      obtain ⟨i,ip,le,eq⟩ := ih.2.1 _ h le_rfl
      have hi : 1 < i := by
        by_contra! small
        rw [show i = 1 by omega,first] at eq
        omega
      obtain ⟨x,j,pos,ev,rfl⟩ := ih.2.2 i hi le
      exact ⟨x,j+1,pos,ev,by rw [Function.iterate_succ_apply',eq]⟩
    have od : Odd (a (n+1)) := by
      obtain ⟨x,j,hx,ev,eq⟩ := root
      have cp := ha.1.2.2 x hx (j+1) 0 (by omega)
      rw [Function.iterate_succ_apply',eq] at cp
      change Nat.Coprime (a (n+1)) x at cp
      exact (cp.coprime_dvd_right (even_iff_two_dvd.mp ev)).odd_of_right
    refine ⟨?_,?_,?_⟩
    · intro i hi le
      rcases le.eq_or_lt with rfl|lt
      · exact od
      · exact ih.1 i hi (by omega)
    · intro y oy le
      by_cases seen : ∃ i, 0 < i ∧ i ≤ n ∧ a i = y
      · obtain ⟨i,ip,small,eq⟩ := seen
        exact ⟨i,ip,by omega,eq⟩
      have gt : n+1 < y := lt_of_not_ge fun small => seen (ih.2.1 y oy small)
      have big : n+1 < a (n+1) := by
        by_contra! small
        obtain ⟨i,ip,ile,eq⟩ := ih.2.1 _ od small
        have := ha.1.2.1 _ _ ip (Nat.succ_pos n) eq
        omega
      have upper : a (n+1) ≤ y := by
        apply greedy ha (by omega) gt.le (by omega)
        · exact fun i ip lt eq => seen ⟨i,ip,by omega,eq⟩
        · rintro x (_|k) xp xle eq hist
          · change x = n+1 at eq
            rw [eq,show y = n+1+1 by omega]
            simp [Nat.Coprime]
          · rw [Function.iterate_succ_apply'] at eq
            have hp := ih.1 _ (it_pos ha.1.1 xp k) (Nat.le_of_lt_succ (hist k (by omega)))
            rw [eq] at hp
            obtain ⟨t,ht⟩ := hp
            obtain ⟨u,hu⟩ := oy
            omega
      exact ⟨n+1,by omega,le_rfl,by omega⟩
    · intro i hi le
      rcases le.eq_or_lt with rfl|lt
      · exact root
      · exact ih.2.2 i hi (by omega)

lemma output_odd (ha : IsA285848 a) {i : ℕ} (ip : 0 < i) : Odd (a i) :=
  (initial ha ip).1 i ip le_rfl

lemma strictly_above (ha : IsA285848 a) {i : ℕ} (hi : 1 < i) : i < a i := by
  by_contra! small
  obtain ⟨x,xp,lt,eq⟩ := (initial ha (n := i-1) (by omega)).2.1
    (a i) (output_odd ha (by omega)) (by omega)
  have := ha.1.2.1 _ _ xp (by omega) eq
  omega

lemma it_up (ha : IsA285848 a) (x r s : ℕ) (le : r ≤ s) :
    a^[r] x ≤ a^[s] x := by
  induction s, le using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans ?_
    rcases lt_trichotomy (a^[s] x) 1 with h|h|h
    · omega
    · rw [h,one ha]
    · exact (strictly_above ha h).le

lemma even_start (ha : IsA285848 a) {x i j : ℕ} (xp : 0 < x)
    (e : Even i) (eq : a^[j] x = i) : x = i := by
  cases j with
  | zero => exact eq
  | succ j =>
    rw [Function.iterate_succ_apply'] at eq
    have o := output_odd ha (it_pos ha.1.1 xp j)
    rw [eq] at o
    exact (Nat.not_odd_iff_even.mpr e o).elim

/-- Every overlooked smaller legal value has a blocking ancestor. -/
lemma blocker (ha : IsA285848 a) {n y : ℕ} (hn : 0 < n) (hy : n < y)
    (lt : y < a n) (unused : ∀ i, 0 < i → i < n → a i ≠ y) :
    ∃ x j : ℕ, 0 < x ∧ x ≤ n ∧ a^[j] x = n ∧ ¬ Nat.Coprime y x := by
  by_contra! bad
  exact lt.not_ge (greedy ha hn hy.le (by omega) unused
    (fun x j xp le eq _ => bad x j xp le eq))

variable {Q : ℕ → ℕ → Finset ℕ} {S : ℕ → Finset ℕ}
  (ha : IsA285848 a)
  (hq : ∀ L n j, j ∈ Q L n ↔ 0 < j ∧ j ≤ L ∧ ∀ i, 0 < i → i ≤ n → a i ≠ 2*j-1)
  (hs : ∀ i x, x ∈ S i ↔ 0 < x ∧ x ≤ i ∧ ∃ j : ℕ, a^[j] x = i)

include ha hs in
lemma chain_disjoint {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (ai : N < a i)
    (aj : N < a j) (ne : i ≠ j) : Disjoint (S i) (S j) := by
  refine Finset.disjoint_left.mpr ?_
  intro x xi xj
  obtain ⟨_,_,r,ri⟩ := (hs i x).mp xi
  obtain ⟨_,_,s,sj⟩ := (hs j x).mp xj
  rcases lt_trichotomy r s with lt|eq|gt
  · have le := it_up ha x (r+1) s lt
    rw [Function.iterate_succ_apply', ri, sj] at le
    omega
  · subst s
    exact ne (ri.symm.trans sj)
  · have le := it_up ha x (s+1) r gt
    rw [Function.iterate_succ_apply', sj, ri] at le
    omega

include ha hq in
lemma hole_large {L n j : ℕ} (np : 0 < n) (mem : j ∈ Q L n) : n+1 < 2*j-1 := by
  obtain ⟨jp,_,unused⟩ := (hq L n j).mp mem
  by_contra! le
  obtain ⟨i,ip,hi,h⟩ := (initial ha np).2.1 _ ⟨j-1, by omega⟩ le
  exact unused i ip hi h

include ha hq hs in
lemma window (h1 : H1) (h2 : H2) (k C : ℕ) (kp : 0 < k) :
    ∀ᶠ N : ℕ in atTop, ∀ m w : ℕ, 0 < w → m + w = N → N < 2*m → N ≤ C*w →
      k*(((Ioc m N).filter (fun i => 2*m < a i)).card +
        ((Q N N).filter (fun j => m-w < j ∧ j ≤ m)).card) ≤ k*w + w := by
  obtain ⟨P,D,L,core⟩ := h2 k C kp
  have few : ∀ᶠ N : ℕ in atTop, ∀ p ∈ Iic P, p.Prime → 7 ≤ p →
      ∀ m : ℕ, m ≤ N → N < 2*m → ∀ T : Finset ℕ, T ⊆ Ioc m N →
        (∀ i ∈ T, Odd i ∧ 2*m < a i ∧
          ∃ x j : ℕ, 0 < x ∧ p ∣ x ∧ a^[j] x = i) →
        D*(2*p*T.card) ≤ D*(5*(N-m)) + N := by
    rw [eventually_all_finset]
    intro p _
    by_cases ok : p.Prime ∧ 7 ≤ p
    · filter_upwards [h1 a ha p ok.1 ok.2 D] with N good _ _
      exact good
    · exact Eventually.of_forall fun _ pr ge => (ok ⟨pr,ge⟩).elim
  filter_upwards [few, eventually_ge_atTop L] with N hN NL m w wp eq half cw
  let A := (Ioc m N).filter (fun i => 2*m < a i)
  let B := (Q N N).filter (fun j => m-w < j ∧ j ≤ m)
  have row (i : ℕ) (mi : i ∈ A) : (m < i ∧ i ≤ N) ∧ 2*m < a i :=
    ⟨mem_Ioc.mp (mem_filter.mp mi).1,(mem_filter.mp mi).2⟩
  have sub : A ⊆ Ioc m N := filter_subset _ _
  refine core N m w NL wp eq half cw A B sub (fun j mj =>
    mem_Ioc.mpr (mem_filter.mp mj).2) S ?_ ?_ ?_ ?_ ?_
  · intro i mi x mx
    obtain ⟨xp,xi,_⟩ := (hs i x).mp mx
    exact mem_Icc.mpr ⟨xp,xi.trans (row i mi).1.2⟩
  · intro i mi j mj ne
    exact chain_disjoint ha hs (row i mi).1.2 (row j mj).1.2
      (half.trans (row i mi).2) (half.trans (row j mj).2) ne
  · intro i mi e x mx
    obtain ⟨xp,_,j,ji⟩ := (hs i x).mp mx
    exact even_start ha xp e ji
  · intro i mi j mj
    obtain ⟨⟨im,in'⟩,ai⟩ := row i mi
    obtain ⟨miss,_,jm⟩ := mem_filter.mp mj
    have large := hole_large ha hq (by omega) miss
    have free := ((hq N N j).mp miss).2.2
    obtain ⟨x,r,xp,xi,ri,bad⟩ := blocker ha (n := i) (y := 2*j-1)
      (by omega) (by omega) (by omega) (fun l lp li => free l lp (by omega))
    exact ⟨x,(hs i x).mpr ⟨xp,xi,r,ri⟩,bad⟩
  · intro p hp p7 pP T subT marked
    rw [show w = N-m by omega]
    apply hN p (mem_Iic.mpr pP) hp p7 m (by omega) half T (subT.trans sub)
    intro i mi
    obtain ⟨oi,x,mx,div⟩ := marked i mi
    obtain ⟨xp,_,j,ji⟩ := (hs i x).mp mx
    exact ⟨oi,(row i (subT mi)).2,x,j,xp,div,ji⟩

include ha hq in
lemma hole_gain {N m w : ℕ} (eq : m+w = N) :
    (Q N N).card + w ≤ (Q m m).card + ((Q N N).filter (fun j => m < j)).card +
      ((Ioc m N).filter (fun i => 2*m < a i)).card := by
  let old := (Q N N).filter (fun j => ¬m < j)
  let low := (Ioc m N).filter (fun i => ¬2*m < a i)
  have sub : old ⊆ Q m m := by
    intro j mj
    obtain ⟨mj,jm⟩ := mem_filter.mp mj
    obtain ⟨jp,_,free⟩ := (hq N N j).mp mj
    exact (hq m m j).mpr ⟨jp,by omega,fun i ip im => free i ip (by omega)⟩
  have rank (i : ℕ) (mi : i ∈ low) :
      (m < i ∧ i ≤ N) ∧ 0 < (a i+1)/2 ∧ (a i+1)/2 ≤ m ∧ a i = 2*((a i+1)/2)-1 := by
    obtain ⟨mi,le⟩ := mem_filter.mp mi
    obtain ⟨lt,hi⟩ := mem_Ioc.mp mi
    obtain ⟨z,hz⟩ := output_odd ha (i := i) (by omega)
    omega
  have cnt : low.card ≤ (Q m m \ old).card := by
    refine card_le_card_of_injOn (fun i => (a i+1)/2) ?_ ?_
    · intro i mi
      obtain ⟨⟨im,in'⟩,pos,le,e⟩ := rank i mi
      refine mem_sdiff.mpr ⟨(hq _ _ _).mpr ⟨pos,le,?_⟩,?_⟩
      · intro j jp jm h
        have := ha.1.2.1 j i jp (by omega) (h.trans e.symm)
        omega
      · intro h
        exact ((hq _ _ _).mp (mem_filter.mp h).1).2.2 i (by omega) in' e
    · intro i mi j mj same
      obtain ⟨⟨im,_⟩,_,_,e⟩ := rank i mi
      obtain ⟨⟨jm,_⟩,_,_,f⟩ := rank j mj
      change (a i+1)/2 = (a j+1)/2 at same
      exact ha.1.2.1 i j (by omega) (by omega) (by omega)
  have sum1 := card_sdiff_add_card_eq_card sub
  have sum2 := card_filter_add_card_filter_not (s := Q N N) (fun j => m < j)
  have sum3 := card_filter_add_card_filter_not (s := Ioc m N) (fun i => 2*m < a i)
  rw [Nat.card_Ioc] at sum3
  unfold low old at *
  omega

include hq in
lemma high_card (N : ℕ) : ((Ioc 0 N).filter (fun i => 2*N < a i)).card ≤ (Q N N).card := by
  have sub : Q N N ⊆ Ioc 0 N := fun j jh =>
    mem_Ioc.mpr ⟨((hq N N j).mp jh).1,((hq N N j).mp jh).2.1⟩
  have seen (j : ℕ) (mj : j ∈ Ioc 0 N \ Q N N) : ∃ i, 0 < i ∧ i ≤ N ∧ a i = 2*j-1 := by
    obtain ⟨mem,non⟩ := mem_sdiff.mp mj
    obtain ⟨jp,le⟩ := mem_Ioc.mp mem
    by_contra! h
    exact non ((hq N N j).mpr ⟨jp,le,h⟩)
  choose! f hf using seen
  have cnt : (Ioc 0 N \ Q N N).card ≤ ((Ioc 0 N).filter (fun i => ¬2*N < a i)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro j mj
      obtain ⟨jp,le⟩ := mem_Ioc.mp (mem_sdiff.mp mj).1
      obtain ⟨ip,hi,eq⟩ := hf j mj
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ip,hi⟩,by omega⟩
    · intro i mi j mj eq
      have pi := (mem_Ioc.mp (mem_sdiff.mp mi).1).1
      have pj := (mem_Ioc.mp (mem_sdiff.mp mj).1).1
      have fi := (hf i mi).2.2
      rw [eq, (hf j mj).2.2] at fi
      omega
  have sum1 := card_sdiff_add_card_eq_card sub
  have sum2 := card_filter_add_card_filter_not (s := Ioc 0 N) (fun i => 2*N < a i)
  omega

lemma double_tail (U : Finset ℕ) {N m w : ℕ} (eq : m+w = N) :
    (U.filter (fun j => m < j)).card + (U.filter (fun j => m-w < j ∧ j ≤ m)).card =
      (U.filter (fun j => N-2*w < j)).card := by
  have aux := card_filter_add_card_filter_not (s := U.filter (fun j => N-2*w < j)) (fun j => m < j)
  rw [filter_filter, filter_filter] at aux
  convert aux using 2
  · congr 1
    ext j
    simp only [mem_filter]
    apply and_congr_right
    intro _
    omega
  · congr 1
    ext j
    simp only [mem_filter]
    apply and_congr_right
    intro _
    omega

/-- At a record of H(n)-2n/K the normalized tail F(w)/w drops at
least 1/2 on every doubling. There cannot be 2K+1 such doublings. -/
lemma no_doublings (K N M : ℕ) (hM : M = 2*K+1) (hn : 2^(M+1) ≤ N)
    (F : ℕ → ℕ) (bound : ∀ w, F w ≤ K*w)
    (drop : ∀ w : ℕ, 0 < w → 2*w < N → N ≤ 2^(M+2)*w →
      F (2*w) + w ≤ 2*F w) : False := by
  let t := N / 2^(M+1)
  have tp : 0 < t := Nat.div_pos hn (by positivity)
  have top : 2^(M+1)*t ≤ N := Nat.mul_div_le _ _
  have base : N ≤ 2^(M+2)*t := by
    have eq := Nat.div_add_mod N (2^(M+1))
    have lt := Nat.mod_lt N (show 0 < 2^(M+1) by positivity)
    have ge := Nat.mul_le_mul_left (2^(M+1)) tp
    change 2^(M+1) * t + _ = _ at eq
    rw [pow_succ, mul_right_comm]
    omega
  have step (j : ℕ) (hj : j ≤ M) :
      2*F (2^j*t) + j*(2^j*t) ≤ 2*K*(2^j*t) := by
    induction j with
    | zero =>
      simp only [pow_zero,one_mul,zero_mul,add_zero,mul_assoc]
      exact Nat.mul_le_mul_left 2 (bound t)
    | succ j ih =>
      specialize ih (by omega)
      have wp : 0 < 2^j*t := by positivity
      have hi : 2*(2^j*t) < N := by
        have le := Nat.mul_le_mul_right t (Nat.pow_le_pow_right
          (show 0 < 2 by decide) (show j+2 ≤ M+1 by omega))
        rw [pow_succ, pow_succ] at le
        have aux : 2^j * 2 * 2 * t = 4*(2^j*t) := by ring
        rw [aux] at le
        omega
      have lo := Nat.mul_le_mul_left (2^(M+2))
        (show t ≤ 2^j*t from Nat.le_mul_of_pos_left _ (by positivity))
      have next := drop _ wp hi (base.trans lo)
      rw [show 2^(j+1)*t = 2*(2^j*t) by rw [pow_succ]; ring]
      linarith only [ih,next]
  have endp := step M le_rfl
  have pos : 0 < 2^M*t := by positivity
  have late : M*(2^M*t) = 2*K*(2^M*t) + 2^M*t := by
    rw [hM, add_mul, one_mul]
  rw [late] at endp
  omega

include ha hq hs in
lemma no_record (h1 : H1) (h2 : H2) (K : ℕ) (kp : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ¬ ∀ m ≤ N,
      K*(Q m m).card + 2*N ≤ K*(Q N N).card + 2*m := by
  let M := 2*K+1
  filter_upwards [window ha hq hs h1 h2 K (2^(M+2)) kp,
    eventually_ge_atTop (2^(M+1))] with N win hn record
  let F (w : ℕ) := K*((Q N N).filter (fun j => N-w < j)).card
  refine no_doublings K N M rfl hn F ?_ ?_
  · intro w
    have sub : (Q N N).filter (fun j => N-w < j) ⊆ Ioc (N-w) N := by
      intro j hj
      obtain ⟨u,v⟩ := mem_filter.mp hj
      exact mem_Ioc.mpr ⟨v,((hq _ _ _).mp u).2.1⟩
    have c := card_le_card sub
    rw [Nat.card_Ioc] at c
    exact Nat.mul_le_mul_left K (by omega)
  · intro w wp half cw
    let m := N-w
    have eq : m+w = N := by unfold m; omega
    have inc := win m w wp eq (by omega) cw
    have recm := record m (by omega)
    have gain := Nat.mul_le_mul_left K (hole_gain ha hq eq)
    have tail := congrArg (K*·) (double_tail (Q N N) eq)
    simp only [mul_add] at inc gain tail
    change K*((Q N N).filter (fun j => N-2*w < j)).card + w ≤
      2*(K*((Q N N).filter (fun j => m < j)).card)
    omega

include ha hq hs in
lemma sparse (h1 : H1) (h2 : H2) (k : ℕ) (kp : 0 < k) :
    ∀ᶠ N : ℕ in atTop, k*(Q N N).card ≤ N := by
  let K := 4*k
  obtain ⟨L,small⟩ := eventually_atTop.1 (no_record ha hq hs h1 h2 K (by unfold K; omega))
  have bound (n : ℕ) : K*(Q n n).card ≤ 2*n + K*L := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases large : L ≤ n
      · have h := small n large
        push Not at h
        obtain ⟨m,mn,more⟩ := h
        have lt : m < n := by
          by_contra! ge
          obtain rfl : m = n := by omega
          omega
        have := ih m lt
        omega
      · have sub : Q n n ⊆ Ioc 0 L := by
          intro j h
          obtain ⟨jp,le,_⟩ := (hq n n j).mp h
          exact mem_Ioc.mpr ⟨jp,by omega⟩
        have le := card_le_card sub
        rw [Nat.card_Ioc,Nat.sub_zero] at le
        exact (Nat.mul_le_mul_left K le).trans (Nat.le_add_left _ _)
  filter_upwards [eventually_ge_atTop (K*L)] with N large
  have h := bound N
  unfold K at h large
  rw [mul_assoc] at h
  omega

include ha hq in
lemma use_even {N r i : ℕ} (surv : i ∈ Q N (N+2*(r+1)))
    (cop : Nat.Coprime (2*(N/2+r+1)) (2*i-1)) :
    (Q N (N+2*(r+1))).card < (Q N (N+2*r)).card := by
  let s := 2*(N/2+r+1)
  have sp : 0 < s := by unfold s; omega
  have hi : N+2*r < s := by unfold s; omega
  have lo : s ≤ N+2*(r+1) := by unfold s; omega
  have sz := hole_large ha hq (by omega) surv
  obtain ⟨_,lim,free⟩ := (hq _ _ _).mp surv
  have lt : a s < 2*i-1 := by
    by_contra! bad
    have diff := free s sp lo
    obtain ⟨x,j,xp,_,eq,deny⟩ := blocker ha (n := s) (y := 2*i-1)
      sp (by omega) (by omega) (fun t tp ts => free t tp (by omega))
    have same := even_start ha xp (show Even s from ⟨N/2+r+1,by unfold s; omega⟩) eq
    rw [same] at deny
    exact deny cop.symm
  have sub : Q N (N+2*(r+1)) ⊆ Q N (N+2*r) := by
    intro j mj
    obtain ⟨jp,le,hj⟩ := (hq _ _ _).mp mj
    exact (hq _ _ _).mpr ⟨jp,le,fun x xp hx => hj x xp (by omega)⟩
  obtain ⟨z,hz⟩ := output_odd ha sp
  refine card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr ⟨z+1,?_,?_⟩)
  · refine (hq _ _ _).mpr ⟨by omega,by omega,?_⟩
    intro j jp le eq
    have := ha.1.2.1 j s jp sp (by omega)
    omega
  · intro h
    exact ((hq _ _ _).mp h).2.2 s sp lo (by omega)

include ha hq hs in
lemma clear_missing (h1 : H1) (h2 : H2) (h3 : H3) (k : ℕ) (kp : 0 < k) :
    ∀ᶠ N : ℕ in atTop, Q N (N+2*(N/k)) = ∅ := by
  obtain ⟨D,L,dp,core⟩ := h3 0 k kp
  filter_upwards [sparse ha hq hs h1 h2 D dp,eventually_ge_atTop L] with N cnt large
  let U (r : ℕ) := Q N (N+2*r)
  let T (i : ℕ) : Finset ℕ := {2*i-1}
  have mem (i : ℕ) (mi : i ∈ U 0) : 0 < i ∧ i ≤ N := by
    obtain ⟨ip,le,_⟩ := (hq N (N+2*0) i).mp mi
    exact ⟨ip,le⟩
  refine core N (N/2) 0 large (by omega) (by decide) U T (by simpa [U] using cnt) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i mi x hx
    obtain ⟨ip,le⟩ := mem i mi
    have := mem_singleton.mp hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i mi j mj ne
    refine Finset.disjoint_left.mpr ?_
    intro x xi xj
    have h := mem_singleton.mp xi
    have g := mem_singleton.mp xj
    have := (mem i mi).1
    have := (mem j mj).1
    omega
  · intro i mi x hx _
    have := (mem i mi).1
    have := mem_singleton.mp hx
    exact ⟨i-1,by omega⟩
  · intro i mi x hx y hy _ xy
    have := mem_singleton.mp hx
    have := mem_singleton.mp hy
    omega
  · intro r _ j mj
    obtain ⟨jp,le,hj⟩ := (hq N (N+2*(r+1)) j).mp mj
    exact (hq _ _ _).mpr ⟨jp,le,fun x xp hx => hj x xp (by omega)⟩
  · intro r _ i mi cop
    exact use_even ha hq mi (cop (2*i-1) (mem_singleton_self _))

include ha hq hs in
lemma inverse_bound (h1 : H1) (h2 : H2) (h3 : H3) (k : ℕ) (kp : 0 < k) :
    ∀ᶠ i : ℕ in atTop, i ≤ (a i+1)/2 + 2*((a i+1)/2/k) := by
  obtain ⟨L,clear⟩ := eventually_atTop.1 (clear_missing ha hq hs h1 h2 h3 k kp)
  filter_upwards [eventually_ge_atTop (2*L+2)] with i hi
  have above := strictly_above ha (i := i) (by omega)
  let j := (a i+1)/2
  have large : L ≤ j := by unfold j; omega
  have eq : a i = 2*j-1 := by
    obtain ⟨z,hz⟩ := output_odd ha (i := i) (by omega)
    unfold j
    omega
  by_contra! late
  have miss : j ∈ Q j (j+2*(j/k)) := by
    refine (hq _ _ _).mpr ⟨by omega,le_rfl,?_⟩
    intro x xp le val
    have same := ha.1.2.1 x i xp (by omega) (val.trans eq.symm)
    change j + 2*(j/k) < i at late
    omega
  rw [clear j large] at miss
  exact notMem_empty _ miss

include ha hs in
lemma spaced {b : ℕ} (growth : ∀ z, b ≤ z → 3*z ≤ 2*a z)
    {i x y : ℕ} (hx : x ∈ S i) (hy : y ∈ S i) (bx : b ≤ x) (xy : x < y) :
    3*x ≤ 2*y := by
  obtain ⟨xp,_,r,ri⟩ := (hs i x).mp hx
  obtain ⟨yp,_,s,si⟩ := (hs i y).mp hy
  have cancel (u v : ℕ) (up : 0 < u) (vp : 0 < v)
      (j : ℕ) (e : a^[j] u = a^[j] v) : u = v := by
    induction j with
    | zero => exact e
    | succ j ih =>
      rw [Function.iterate_succ_apply'] at e
      rw [Function.iterate_succ_apply'] at e
      exact ih (ha.1.2.1 _ _ (up.trans_le (it_up ha u 0 j (Nat.zero_le _)))
        (vp.trans_le (it_up ha v 0 j (Nat.zero_le _))) e)
  rcases le_or_gt r s with le|lt
  · have e : a^[r] x = a^[r] (a^[s-r] y) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le le, ri, si]
    have gy : y ≤ a^[s-r] y := it_up ha y 0 _ (Nat.zero_le _)
    have := cancel _ _ xp (yp.trans_le gy) r e
    omega
  · have e : a^[s] y = a^[s] (a^[r-s] x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le lt.le, ri, si]
    have gx : a x ≤ a^[r-s] x := it_up ha x 1 _ (by omega)
    have := cancel _ _ yp ((ha.1.1 x xp).trans_le gx) s e
    have := growth x bx
    omega

include ha hs in
lemma use_odd {N r i : ℕ} (surv : i ∈ (Ioc 0 N).filter (fun j => 2*(N+(r+1)) < a j))
    (cop : ∀ x ∈ S i, Nat.Coprime (2*(N+r+1)-1) x) :
    ((Ioc 0 N).filter (fun j => 2*(N+(r+1)) < a j)).card <
      ((Ioc 0 N).filter (fun j => 2*(N+r) < a j)).card := by
  obtain ⟨mi,ai⟩ := mem_filter.mp surv
  obtain ⟨ip,in'⟩ := mem_Ioc.mp mi
  let y := 2*(N+r+1)-1
  have yl : i < y := by unfold y; omega
  have ya : y < a i := by unfold y; omega
  have spot : ∃ j, 0 < j ∧ j < i ∧ a j = y := by
    by_contra! free
    obtain ⟨x,t,xp,le,e,bad⟩ := blocker ha ip yl ya free
    exact bad (cop x ((hs _ _).mpr ⟨xp,le,t,e⟩))
  obtain ⟨j,jp,ji,eq⟩ := spot
  have sub : (Ioc 0 N).filter (fun j => 2*(N+(r+1)) < a j) ⊆
      (Ioc 0 N).filter (fun j => 2*(N+r) < a j) := by
    intro x hx
    obtain ⟨mx,v⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mx,by omega⟩
  unfold y at eq
  refine card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr ⟨j,?_,?_⟩)
  · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨jp,by omega⟩,by omega⟩
  · intro h
    have := (mem_filter.mp h).2
    omega

include ha hq hs in
lemma forward_bound (h1 : H1) (h2 : H2) (h3 : H3) (k : ℕ) (kp : 0 < k) :
    ∀ᶠ N : ℕ in atTop, a N ≤ 2*(N+N/k) := by
  obtain ⟨L₀,inv⟩ := eventually_atTop.1 (inverse_bound ha hq hs h1 h2 h3 12 (by decide))
  let b := L₀+10
  have growth (z : ℕ) (ge : b ≤ z) : 3*z ≤ 2*a z := by
    unfold b at ge
    have := inv z (by omega)
    omega
  obtain ⟨D,L,dp,core⟩ := h3 b k kp
  filter_upwards [sparse ha hq hs h1 h2 D dp,eventually_ge_atTop L,
    eventually_gt_atTop 0] with N cnt large np
  let U (r : ℕ) := (Ioc 0 N).filter (fun i => 2*(N+r) < a i)
  have mem (i : ℕ) (mi : i ∈ U 0) : i ≤ N ∧ N < a i := by
    obtain ⟨h,l⟩ := mem_filter.mp mi
    exact ⟨(mem_Ioc.mp h).2,by omega⟩
  have size : D*(U 0).card ≤ N := by
    simpa [U] using (Nat.mul_le_mul_left D (high_card hq N)).trans cnt
  have clear : U (N/k) = ∅ := by
    refine core N N 1 large le_rfl le_rfl U S size ?_ ?_ ?_ ?_ ?_ ?_
    · intro i mi x hx
      obtain ⟨xp,xi,_⟩ := (hs _ _).mp hx
      have := (mem i mi).1
      exact mem_Icc.mpr ⟨xp,by omega⟩
    · intro i mi j mj ne
      exact chain_disjoint ha hs (mem i mi).1 (mem j mj).1 (mem i mi).2 (mem j mj).2 ne
    · intros; omega
    · intro i _ x hx y hy bx xy
      exact spaced ha hs growth hx hy bx xy
    · intro r _ x hx
      obtain ⟨mx,val⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mx,by omega⟩
    · intro r _ i mi cop
      exact use_odd ha hs mi cop
  by_contra! gt
  have bad : N ∈ U (N/k) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨np,le_rfl⟩,gt⟩
  rw [clear] at bad
  exact notMem_empty _ bad

include ha hq hs in
lemma equiv (h1 : H1) (h2 : H2) (h3 : H3) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 2 * (n : ℝ)) := by
  have nz : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one nz).2
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨k,hk⟩ := exists_nat_gt (5 / ε)
  have pos : 0 < (k : ℝ) := (by positivity : (0 : ℝ) < 5 / ε).trans hk
  have kp : 0 < k := by exact_mod_cast pos
  have ek := (div_lt_iff₀ ep).mp hk
  filter_upwards [forward_bound ha hq hs h1 h2 h3 k kp,
    inverse_bound ha hq hs h1 h2 h3 k kp,eventually_ge_atTop k] with n upper lower ge
  have np : 0 < n := kp.trans_le ge
  have del : (5 : ℝ) * (↑(n/k) : ℝ) < (n : ℝ)*ε := by
    have divp : 0 < n/k := Nat.div_pos ge kp
    have lim : (k : ℝ) * (↑(n/k) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n k
    calc
      _ < k*ε*(↑(n/k) : ℝ) := mul_lt_mul_of_pos_right ek (by positivity)
      _ = (k : ℝ)*(↑(n/k) : ℝ)*ε := by ring
      _ ≤ (n : ℝ)*ε := mul_le_mul_of_nonneg_right lim ep.le
  have u : a n ≤ 2*n + 5*(n/k) := by omega
  have l : 2*n ≤ a n + 5*(n/k) := by
    by_cases gt : 2*n ≤ a n
    · omega
    have aux : (a n+1)/2/k ≤ n/k := Nat.div_le_div_right (by omega)
    have divp := Nat.div_pos ge kp
    omega
  have ur : (a n : ℝ) ≤ 2*n + 5*(↑(n/k) : ℝ) := by exact_mod_cast u
  have lr : 2*(n : ℝ) ≤ a n + 5*(↑(n/k) : ℝ) := by exact_mod_cast l
  have dn : (0 : ℝ) < 2*n := by positivity
  change dist ((a n : ℝ) / (2*n)) 1 < ε
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ dn,div_lt_iff₀ dn]
  have pos' : 0 < (n : ℝ)*ε := by positivity
  constructor <;> linarith only [del,ur,lr,pos']

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a285848.main := by
  classical
  intro h1 h2 h3 a ha
  let Q (L n : ℕ) := (Ioc 0 L).filter (fun j => ∀ i, 0 < i → i ≤ n → a i ≠ 2*j-1)
  let S (i : ℕ) := (Ioc 0 i).filter (fun x => ∃ j : ℕ, a^[j] x = i)
  apply equiv (Q := Q) (S := S) ha _ _ h1 h2 h3
  · simp [Q,and_assoc]
  · simp [S,and_assoc]

end OMA.R_oeis_a285848_R3
