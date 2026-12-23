import OMAStatements.S_oeis_a360519

/-!
# Prime recurrences in the modified Enots Wolley sequence

Scott R. Shannon and N. J. A. Sloane ask whether their sequence exhausts the
integers having at least two distinct prime divisors, together with one. A
fresh prime guarantees an eligible unused term at each step. The resulting
sequence is injective, and every prime divides arbitrarily late entries.

For the prime recurrence argument, infinitely many multiples of one prime
force infinitely many multiples of every prime by testing powers of products.
If no prime recurs, take a late term whose prime divisors all exceed every
early even term. Twice its smallest prime absent at the previous step is
eligible, yet the actual next odd composite is at least three times that
prime. This gives the contradiction.

The first post-seed multiple of a new prime and its immediate successor are
products of two specified primes. New prime divisors appear in increasing order. Exhaustion of an entire fixed prime support
is equivalent to arbitrarily late admissible windows in adjacent entries.
The two unresolved obligations ask for these windows for pairs of primes
and for larger supports, using only the two preceding entries in each test.

Proof: @jh005479-sudo. Registry statement: @max-otc. Earlier R1 by @Ciphore
separated the range and injectivity conjuncts. On the distinct squarefree
variant A361321, @Brean0 studied prime births and recurrence. Greedy
prime-multiple arguments for the classical EKG sequence go back to
J. C. Lagarias, E. M. Rains and N. J. A. Sloane, The EKG Sequence (2002).
-/

namespace ParallelA360519

open OMA.S_oeis_a360519

theorem modified_enots_wolley_facts :
    (∀ n : ℕ, InC (a (n+1))) ∧
    (∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ p : ℕ,p.Prime → ∀ u : ℕ,∃ n ≥ u,p ∣ a (n+1)) ∧
    (∀ p n : ℕ,p.Prime → (∀ i < n+2, ¬p ∣ a (i+1)) → p ∣ a (n+3) →
        ∃ r, r.Prime ∧ r ∣ a (n+2) ∧ ¬r ∣ a (n+1) ∧ a (n+3) = r*p ∧
          ∀ s, s.Prime → s ∣ a (n+2) → ¬s ∣ a (n+1) → r ≤ s) ∧
    (∀ p q n : ℕ, p.Prime → q.Prime → q < p → (∀ i < n+2, ¬p ∣ a (i+1)) → p ∣ a (n+3) → ∃ i < n+2, q ∣ a (i+1)) ∧
    (∀ p n : ℕ,p.Prime → (∀ i < n+2, ¬p ∣ a (i+1)) → p ∣ a (n+3) →
        ∃ q, q.Prime ∧ ¬q ∣ p*a (n+2) ∧ a (n+4) = p*q ∧
          ∀ s, s.Prime → ¬s ∣ p*a (n+2) → q ≤ s) ∧
    (∀ m : ℕ, 2 ≤ m.primeFactors.card → ((∀ u : ℕ, ∃ n ≥ u, (a (n+1)).primeFactors = m.primeFactors) ↔ (∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors))) ∧
    (∀ m : ℕ, 2 ≤ m.primeFactors.card → (∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors) → ∃ i : ℕ,a (i+1)=m) ∧
    ((type_of% @OMA.S_oeis_a360519.main) ↔ (∀ m : ℕ, m.primeFactors.card = 2 → ∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors) ∧ (∀ m : ℕ, 3 ≤ m.primeFactors.card → ∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors)) := by
  classical
  let v (n : ℕ) : ℕ :=
    Nat.casesOn n 1 (fun j => Nat.casesOn j 6 (fun k => OMA.S_oeis_a360519.next (build k)))

  let rule (x y m : ℕ) : Prop := InC m ∧ 1 < Nat.gcd m x ∧ m.Coprime y ∧
    ¬ m.primeFactors ⊆ x.primeFactors

  let unused (n m : ℕ) : Prop := ∀ i < n, v i ≠ m

  have history (n : ℕ) : (build n).reverse = (List.range (n+2)).map v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (OMA.S_oeis_a360519.next (build n) :: build n).reverse = _
      rw [List.reverse_cons,ih,show n+1+2=(n+2)+1 by omega,(List.range_succ : List.range (n+2+1) = _),List.map_append]
      rfl

  have original (n : ℕ) : a (n+1) = v n := by
    unfold a
    rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
    simp

  have earlier (k m : ℕ) : m ∉ build k ↔ unused (k+2) m := by
    have eq : m ∈ build k ↔ ∃ i < k+2, v i = m := by
      rw [← List.mem_reverse,history,List.mem_map]
      simp only [List.mem_range]
    unfold unused
    rw [eq]
    push Not
    rfl

  have shape (k : ℕ) : ∃ l, build k = v (k+1) :: v k :: l := by
    induction k with
    | zero => exact ⟨[],rfl⟩
    | succ k ih =>
      obtain ⟨l,hl⟩ := ih
      exact ⟨v k :: l,by change v (k+2) :: build k = v (k+2) :: v (k+1) :: v k :: l; rw [hl]⟩

  have positive_of_C {m : ℕ} (h : InC m) : 0 < m := by
    rcases h with rfl | h
    · decide
    · by_contra! z
      obtain rfl : m = 0 := by omega
      simp at h

  have pair_rule {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
      (px : p ∣ x) (py : ¬p ∣ y) (qx : ¬q ∣ x) (qy : ¬q ∣ y) :
      rule x y (p*q) := by
    have supp : (p*q).primeFactors = {p,q} := by rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero];simp [hp,hq]
    refine ⟨Or.inr (by rw [supp];simp [hpq]),?_,?_,?_⟩
    · exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos hq.pos))
        (Nat.dvd_gcd (dvd_mul_right p q) px))
    · exact (hp.coprime_iff_not_dvd.mpr py).mul_left (hq.coprime_iff_not_dvd.mpr qy)
    · intro h
      exact qx (Nat.dvd_of_mem_primeFactors (h (by rw [supp];simp : q ∈ (p*q).primeFactors)))

  have fresh (n : ℕ) (px : 0 < v (n+1)) (py : 0 < v n)
      (outside : ¬(v (n+1)).primeFactors ⊆ (v n).primeFactors) :
      ∃ m, rule (v (n+1)) (v n) m ∧ unused (n+2) m := by
    obtain ⟨p,hp,hpy⟩ := Finset.not_subset.mp outside
    have prime := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have ndiv : ¬p ∣ v n := fun h => hpy (Nat.mem_primeFactors.mpr ⟨prime,h,py.ne'⟩)
    let M := (Finset.range (n+2)).sup v
    obtain ⟨q,hq,primeq⟩ := Nat.exists_infinite_primes (M+1)
    have bigger (i : ℕ) (hi : i < n+2) : v i < q := by
      have z : v i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
      omega
    have xp := bigger (n+1) (by omega)
    have yp := bigger n (by omega)
    have pp : p < q := (Nat.le_of_dvd px hd).trans_lt xp
    refine ⟨p*q,pair_rule prime primeq pp.ne hd ndiv (fun z => xp.not_ge (Nat.le_of_dvd px z))
      (fun z => yp.not_ge (Nat.le_of_dvd py z)),?_⟩
    intro i hi e
    have qle : q ≤ p*q := Nat.le_mul_of_pos_left q prime.pos
    have b := bigger i hi
    omega

  have chosen (n : ℕ) (h : ∃ m, rule (v (n+1)) (v n) m ∧ unused (n+2) m) :
      (rule (v (n+1)) (v n) (v (n+2)) ∧ unused (n+2) (v (n+2))) ∧
      ∀ m, rule (v (n+1)) (v n) m → unused (n+2) m → v (n+2) ≤ m := by
    obtain ⟨l,hl⟩ := shape n
    let S := {m : ℕ | InC m ∧ m ∉ build n ∧ 1 < Nat.gcd m (v (n+1)) ∧ m.Coprime (v n) ∧
      ¬m.primeFactors ⊆ (v (n+1)).primeFactors}
    have equiv (m : ℕ) : m ∈ S ↔ rule (v (n+1)) (v n) m ∧ unused (n+2) m := by
      change (InC m ∧ m ∉ build n ∧ _) ↔ _
      rw [earlier]
      unfold rule
      tauto
    have nonempty : S.Nonempty := by obtain ⟨m,hm⟩ := h;exact ⟨m,(equiv m).mpr hm⟩
    have eq : v (n+2) = sInf S := by
      change OMA.S_oeis_a360519.next (build n) = sInf S
      dsimp only [S]
      rw [hl];rfl
    rw [eq]
    exact ⟨(equiv _).mp (Nat.sInf_mem nonempty),fun m hr hu => Nat.sInf_le ((equiv m).mpr ⟨hr,hu⟩)⟩

  have invariants (n : ℕ) : 0 < v n ∧ 0 < v (n+1) ∧ ¬(v (n+1)).primeFactors ⊆ (v n).primeFactors := by
    induction n with
    | zero =>
      change 0<1 ∧ 0<6 ∧ ¬Nat.primeFactors 6 ⊆ Nat.primeFactors 1
      refine ⟨by decide,by decide,fun h => ?_⟩
      have e := h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by decide,by decide⟩ : 2 ∈ Nat.primeFactors 6)
      simp at e
    | succ n ih =>
      have h := (chosen n (fresh n ih.2.1 ih.1 ih.2.2)).1.1
      exact ⟨ih.2.1,positive_of_C h.1,h.2.2.2⟩

  have greedy (n : ℕ) :
      (rule (v (n+1)) (v n) (v (n+2)) ∧ unused (n+2) (v (n+2))) ∧
      ∀ m, rule (v (n+1)) (v n) m → unused (n+2) m → v (n+2) ≤ m :=
    chosen n (fresh n (invariants n).2.1 (invariants n).1 (invariants n).2.2)

  have v_inj : Function.Injective v := by
    have diff {i j : ℕ} (h : i < j) : v i ≠ v j := by
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          have z : i=0 := by omega
          rw [z]
          exact (by decide : (1:ℕ) ≠ 6)
        | succ k => exact (greedy k).1.2 i h
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (diff h e)
    · exact h
    · exact False.elim (diff h e.symm)

  have large (B : ℕ) : ∃ K, ∀ n ≥ K, B < v n := by
    induction B with
    | zero => exact ⟨0,fun i _ => (invariants i).1⟩
    | succ B ih =>
      obtain ⟨K,hK⟩ := ih
      rcases Classical.em (∃ j ≥ K,v j=B+1) with h|h
      · obtain ⟨j,hj,eq⟩ := h
        refine ⟨j+1,?_⟩
        intro i hi
        have ne : v i ≠ v j := fun e => (by omega : i ≠ j) (v_inj e)
        have := hK i (by omega)
        omega
      · refine ⟨K,fun i hi => ?_⟩
        have ne : v i ≠ B+1 := fun e => h ⟨i,hi,e⟩
        have := hK i hi
        omega

  have same_rule {m t x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : rule x y m)
      (eq : t.primeFactors = m.primeFactors) : rule x y t := by
    have hm := positive_of_C h.1
    have c : 2 ≤ m.primeFactors.card := by
      rcases h.1 with e|hc
      · have bad := h.2.1
        simp [e] at bad
      · exact hc
    have ct : InC t := Or.inr (eq ▸ c)
    have ht := positive_of_C ct
    have cp (z : ℕ) (hz : 0 < z) : t.Coprime z ↔ m.Coprime z := by
      rw [← Nat.disjoint_primeFactors ht.ne' hz.ne',← Nat.disjoint_primeFactors hm.ne' hz.ne',eq]
    refine ⟨ct,?_,(cp y hy).mpr h.2.2.1,by simpa [eq] using h.2.2.2⟩
    have noncop : ¬t.Coprime x := fun e => (by have := h.2.1;omega : m.gcd x ≠ 1) ((cp x hx).mp e)
    have pos := Nat.gcd_pos_of_pos_left x ht
    change Nat.gcd t x ≠ 1 at noncop
    omega

  have captured {m : ℕ} (regular : ∀ u, ∃ n ≥ u, rule (v (n+1)) (v n) m) :
      ∃ k, v k = m := by
    apply Classical.byContradiction
    intro absent
    push Not at absent
    obtain ⟨K,hK⟩ := large m
    obtain ⟨n,hn,hr⟩ := regular K
    have z := (greedy n).2 m hr (fun i _ => absent i)
    have := hK (n+2) (by omega)
    omega

  let recurs (p : ℕ) : Prop := ∀ u, ∃ n ≥ u, p ∣ v n

  have starts {p : ℕ} (hp : p.Prime) (h : recurs p) (u : ℕ) :
      ∃ n ≥ u, p ∣ v (n+1) ∧ ¬p ∣ v n := by
    obtain ⟨j,hj,hpdiv⟩ := h (u+2)
    obtain ⟨k,rfl⟩ : ∃ k,j=k+2 := ⟨j-2,by omega⟩
    by_cases earlier : p ∣ v (k+1)
    · refine ⟨k,by omega,earlier,fun d => ?_⟩
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpdiv,d⟩) (greedy k).1.1.2.2.1
    · exact ⟨k+1,by omega,hpdiv,earlier⟩

  have overdue {p : ℕ} (h : ¬recurs p) : ∃ N,∀ n ≥ N,¬p ∣ v n := by
    simpa [recurs] using h

  have propagate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : recurs q) :
      recurs p := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨N,hN⟩ := overdue absent
    have diff : q ≠ p := fun e => absent (e ▸ hr)
    let B := (Finset.range N).sup v
    let m := (q*p)^(B+1)
    have support : m.primeFactors = (q*p).primeFactors := Nat.primeFactors_pow_succ _ _
    have big : B < m := by
      have b : 1 < q*p := by have := hp.one_lt;have := hq.one_lt;nlinarith
      have e : B+1 < (q*p)^(B+1) := Nat.lt_pow_self b
      exact Nat.lt_trans (Nat.lt_succ_self _) e
    obtain ⟨k,eq⟩ : ∃ k,v k=m := by
      apply captured
      intro u
      obtain ⟨n,hn,hd,non⟩ := starts hq hr (max u N)
      refine ⟨n,by omega,same_rule (invariants n).2.1 (invariants n).1 ?_ support⟩
      exact pair_rule hq hp diff hd non (hN (n+1) (by omega)) (hN n (by omega))
    by_cases lt : k < N
    · have z : v k ≤ B := Finset.le_sup (Finset.mem_range.mpr lt)
      omega
    · apply hN k (by omega)
      rw [eq]
      exact dvd_trans (dvd_mul_left p q) (dvd_pow_self _ (by omega : B+1 ≠ 0))

  have rough (none : ∀ p,p.Prime → ¬recurs p) (B : ℕ) :
      ∃ K,∀ n ≥ K,∀ p ≤ B,p.Prime → ¬p ∣ v n := by
    induction B with
    | zero => exact ⟨0,fun _ _ p h hp => False.elim (by have := hp.one_lt;omega)⟩
    | succ B ih =>
      obtain ⟨K,hK⟩ := ih
      by_cases hp : (B+1).Prime
      · obtain ⟨L,hL⟩ := overdue (none _ hp)
        refine ⟨max K L,?_⟩
        intro n hn p hb prime
        rcases lt_or_eq_of_le hb with lt|rfl
        · exact hK n (by omega) p (by omega) prime
        · exact hL n (by omega)
      · refine ⟨K,?_⟩
        intro n hn p hb prime
        have ne : p ≠ B+1 := fun eq => hp (eq ▸ prime)
        exact hK n hn p (by omega) prime

  have some_recurs : ∃ p,p.Prime ∧ recurs p := by
    apply Classical.byContradiction
    intro none
    push Not at none
    obtain ⟨N,hN⟩ := overdue (none 2 Nat.prime_two)
    let B := max 6 ((Finset.range N).sup v)
    obtain ⟨K,hK⟩ := rough none B
    let n := max K N
    let F := (v (n+1)).primeFactors \ (v n).primeFactors
    have non : F.Nonempty := by
      obtain ⟨p,ha,hb⟩ := Finset.not_subset.mp (invariants n).2.2
      exact ⟨p,Finset.mem_sdiff.mpr ⟨ha,hb⟩⟩
    let r := F.min' non
    have hr := Finset.mem_sdiff.mp (Finset.min'_mem F non)
    have pr : r.Prime := Nat.prime_of_mem_primeFactors hr.1
    have rx : r ∣ v (n+1) := Nat.dvd_of_mem_primeFactors hr.1
    have ry : ¬r ∣ v n := fun d => hr.2 (Nat.mem_primeFactors.mpr ⟨pr,d,(invariants n).1.ne'⟩)
    have rb : B < r := by
      by_contra! z
      exact hK (n+1) (by dsimp [n];omega) r z pr rx
    have six : 6 ≤ B := le_max_left _ _
    have hrule := pair_rule pr Nat.prime_two (by omega) rx ry (hN (n+1) (by dsimp [n];omega)) (hN n (le_max_right _ _))
    have has : unused (n+2) (r*2) := by
      intro i _ eq
      by_cases lt : i < N
      · have E : v i ≤ B := le_trans (Finset.le_sup (Finset.mem_range.mpr lt)) (le_max_right _ _)
        omega
      · exact hN i (by omega) (eq ▸ dvd_mul_left 2 r)
    have upper := (greedy n).2 (r*2) hrule has
    have rulez := (greedy n).1.1
    have share : ¬ (v (n+2)).Coprime (v (n+1)) := by
      intro e
      have := rulez.2.1
      change (v (n+2)).gcd (v (n+1)) = 1 at e
      omega
    obtain ⟨s,ps,sz,sx⟩ := Nat.Prime.not_coprime_iff_dvd.mp share
    have sy : ¬ s ∣ v n := fun d => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨s,ps,sz,d⟩) rulez.2.2.1
    have mem : s ∈ F := Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨ps,sx,(invariants n).2.1.ne'⟩,
      fun d => sy (Nat.dvd_of_mem_primeFactors d)⟩
    have rs : r ≤ s := Finset.min'_le F s mem
    obtain ⟨k,hk⟩ := sz
    have c : 2 ≤ (v (n+2)).primeFactors.card := by
      rcases rulez.1 with e|h
      · have bad := rulez.2.1;simp [e] at bad
      · exact h
    have one : k ≠ 1 := by
      intro e
      simp [hk,e,ps] at c
    have two : k ≠ 2 := by
      intro e
      apply hN (n+2) (by dsimp [n];omega)
      rw [hk,e]
      exact dvd_mul_left _ _
    have pos := (invariants (n+2)).1
    have kpos : k ≠ 0 := by intro e;simp [hk,e] at pos
    have kl : 3 ≤ k := by omega
    have low := Nat.mul_le_mul rs kl
    have rr := pr.pos
    omega

  have all_recur (p : ℕ) (hp : p.Prime) : recurs p := by
    obtain ⟨q,hq,h⟩ := some_recurs
    exact propagate hp hq h

  have birth {p n : ℕ} (hp : p.Prime) (first : ∀ i < n+2, ¬ p ∣ v i) (born : p ∣ v (n+2)) :
      ∃ r, r.Prime ∧ r ∣ v (n+1) ∧ ¬r ∣ v n ∧ v (n+2) = r*p ∧
        ∀ s, s.Prime → s ∣ v (n+1) → ¬s ∣ v n → r ≤ s := by
    have actual := (greedy n).1.1
    have common : ¬ (v (n+2)).Coprime (v (n+1)) := by
      intro e
      change Nat.gcd _ _ = 1 at e
      have := actual.2.1
      omega
    obtain ⟨r,hr,rz,rx⟩ := Nat.Prime.not_coprime_iff_dvd.mp common
    have ry : ¬r ∣ v n := fun d => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,rz,d⟩) actual.2.2.1
    have px := first (n+1) (by omega)
    have py := first n (by omega)
    have bound (s : ℕ) (hs : s.Prime) (sx : s ∣ v (n+1)) (sy : ¬s ∣ v n) : v (n+2) ≤ s*p := by
      have ne : s ≠ p := fun e => px (e ▸ sx)
      exact (greedy n).2 _ (pair_rule hs hp ne sx sy px py) (fun i hi eq => first i hi (eq ▸ dvd_mul_left p s))
    have ne : r ≠ p := fun e => px (e ▸ rx)
    have dr : r*p ∣ v (n+2) := (hr.coprime_iff_not_dvd.mpr (fun d => ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp d))).mul_dvd_of_dvd_of_dvd rz born
    have eq := le_antisymm (bound r hr rx ry) (Nat.le_of_dvd (invariants (n+2)).1 dr)
    refine ⟨r,hr,rx,ry,eq,fun s hs sx sy => ?_⟩
    exact Nat.le_of_mul_le_mul_right (eq ▸ bound s hs sx sy) hp.pos

  have order_birth {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : q<p)
      (first : ∀ i < n+2, ¬p ∣ v i) (born : p ∣ v (n+2)) : ∃ i < n+2,q ∣ v i := by
    apply Classical.byContradiction
    intro absent
    push Not at absent
    obtain ⟨r,hr,rx,ry,eq,_⟩ := birth hp first born
    have qx := absent (n+1) (by omega)
    have qy := absent n (by omega)
    have ne : r ≠ q := fun e => qx (e ▸ rx)
    have hrule := pair_rule hr hq ne rx ry qx qy
    have bound := (greedy n).2 _ hrule (fun i hi e => absent i hi (e ▸ dvd_mul_left q r))
    rw [eq] at bound
    exact lt.not_ge (Nat.le_of_mul_le_mul_left bound hr.pos)

  have birth_next {p n : ℕ} (hp : p.Prime) (first : ∀ i < n+2, ¬p ∣ v i) (born : p ∣ v (n+2)) :
      ∃ q, q.Prime ∧ ¬q ∣ p*v (n+1) ∧ v (n+3) = p*q ∧
        ∀ s, s.Prime → ¬s ∣ p*v (n+1) → q ≤ s := by
    obtain ⟨r,hr,rx,_,erz,_⟩ := birth hp first born
    have px := first (n+1) (by omega)
    have actual := (greedy (n+1)).1.1
    have common : ¬ (v (n+3)).Coprime (v (n+2)) := by
      intro e
      change Nat.gcd _ _ = 1 at e
      have z : 1 < (v (n+3)).gcd (v (n+2)) := actual.2.1
      omega
    obtain ⟨s,hs,sw,sz⟩ := Nat.Prime.not_coprime_iff_dvd.mp common
    have nr : ¬r ∣ v (n+3) := fun d => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,d,rx⟩) actual.2.2.1
    have pw : p ∣ v (n+3) := by
      rw [erz] at sz
      rcases hs.dvd_mul.mp sz with d|d
      · exact False.elim (nr (((Nat.prime_dvd_prime_iff_eq hs hr).mp d) ▸ sw))
      · exact ((Nat.prime_dvd_prime_iff_eq hs hp).mp d) ▸ sw
    obtain ⟨q,qw,qz⟩ := Finset.not_subset.mp actual.2.2.2
    have hq := Nat.prime_of_mem_primeFactors qw
    have qdw := Nat.dvd_of_mem_primeFactors qw
    have qx : ¬q ∣ v (n+1) := fun d => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,qdw,d⟩) actual.2.2.1
    have qp : ¬q ∣ p := fun d => qz (Nat.mem_primeFactors.mpr ⟨hq,dvd_trans d born,(invariants (n+2)).1.ne'⟩)
    have qoutside : ¬q ∣ p*v (n+1) := fun d => (hq.dvd_mul.mp d).elim qp qx
    have bound (s : ℕ) (hs : s.Prime) (out : ¬s ∣ p*v (n+1)) : v (n+3) ≤ p*s := by
      have sx : ¬s ∣ v (n+1) := fun d => out (dvd_mul_of_dvd_right d _)
      have sp : ¬s ∣ p := fun d => out (dvd_mul_of_dvd_left d _)
      have diff : p ≠ s := fun e => sp (e ▸ dvd_refl s)
      have sz : ¬s ∣ v (n+2) := by
        rw [erz]
        exact fun h => (hs.dvd_mul.mp h).elim (fun d => sx (dvd_trans d rx)) sp
      apply (greedy (n+1)).2 _ (pair_rule hp hs diff born px sz sx)
      intro i hi eq
      by_cases lt : i < n+2
      · exact first i lt (eq ▸ dvd_mul_right p s)
      · obtain rfl : i=n+2 := by omega
        exact sz (eq ▸ dvd_mul_left s p)
    have d : q*p ∣ v (n+3) := (hq.coprime_iff_not_dvd.mpr qp).mul_dvd_of_dvd_of_dvd qdw pw
    rw [Nat.mul_comm] at d
    have eq := le_antisymm (bound q hq qoutside) (Nat.le_of_dvd (invariants (n+3)).1 d)
    exact ⟨q,hq,qoutside,eq,fun s hs out => Nat.le_of_mul_le_mul_left (eq ▸ bound s hs out) hp.pos⟩

  let supports (m : ℕ) : Prop := ∀ u,∃ n ≥ u,(v n).primeFactors = m.primeFactors

  have support_occurs {m : ℕ} (h : supports m) : ∃ n,v n=m := by
    apply captured
    intro u
    obtain ⟨j,hj,eq⟩ := h (u+2)
    obtain ⟨k,rfl⟩ : ∃ k,j=k+2 := ⟨j-2,by omega⟩
    exact ⟨k,by omega,same_rule (invariants k).2.1 (invariants k).1 (greedy k).1.1 eq.symm⟩

  have support_necessary (h : type_of% @OMA.S_oeis_a360519.main) {m : ℕ} (hm : 2 ≤ m.primeFactors.card) :
      supports m := by
    intro u
    let B := (Finset.range u).sup v
    have big : 1 < m := by
      by_contra! e
      rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> simp at hm
    let t := m^(B+1)
    have eq : t.primeFactors = m.primeFactors := Nat.primeFactors_pow_succ _ _
    obtain ⟨n,hn,e⟩ := (h.1 t).mp (Or.inr (eq ▸ hm))
    obtain ⟨i,rfl⟩ : ∃ i,n=i+1 := ⟨n-1,by omega⟩
    rw [original] at e
    refine ⟨i,?_,e ▸ eq⟩
    by_contra! hi
    have le : v i ≤ B := Finset.le_sup (Finset.mem_range.mpr hi)
    have bound : B+1 < t := Nat.lt_pow_self big
    omega

  have v_InC (i : ℕ) : InC (v i) := by
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      cases i with
      | zero =>
        apply Or.inr
        change 2 ≤ (Nat.primeFactors (2*3)).card
        rw [Nat.primeFactors_mul (by decide) (by decide)]
        simp [Nat.prime_two,Nat.prime_three]
      | succ k => exact (greedy k).1.1.1

  have perm_injective : ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j := by
    intro i j hi hj h
    obtain ⟨i,rfl⟩ : ∃ k,i=k+1 := ⟨i-1,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ k,j=k+1 := ⟨j-1,by omega⟩
    rw [original,original] at h
    rw [v_inj h]

  have criterion : (type_of% @OMA.S_oeis_a360519.main) ↔
      (∀ m,m.primeFactors.card=2 → supports m) ∧ (∀ m,3 ≤ m.primeFactors.card → supports m) := by
    constructor
    · exact fun h => ⟨fun m c => support_necessary h (by omega),fun m c => support_necessary h (by omega)⟩
    · rintro ⟨pairs,bigger⟩
      refine ⟨fun m => ⟨?_,?_⟩,perm_injective⟩
      · intro hm
        rcases hm with rfl|hm
        · exact ⟨1,by decide,(original 0).trans rfl⟩
        · have hs := if c : m.primeFactors.card=2 then pairs m c else bigger m (by omega)
          obtain ⟨i,e⟩ := support_occurs hs
          exact ⟨i+1,by omega,(original i).trans e⟩
      · rintro ⟨n,hn,rfl⟩
        obtain ⟨i,rfl⟩ : ∃ i,n=i+1 := ⟨n-1,by omega⟩
        rw [original]
        exact v_InC i

  have windows_iff {m : ℕ} (hm : 2 ≤ m.primeFactors.card) :
      supports m ↔ ∀ u,∃ n ≥ u,rule (v (n+1)) (v n) m := by
    constructor
    · intro hs u
      obtain ⟨j,hj,eq⟩ := hs (u+2)
      obtain ⟨k,rfl⟩ : ∃ k,j=k+2 := ⟨j-2,by omega⟩
      exact ⟨k,by omega,same_rule (invariants k).2.1 (invariants k).1 (greedy k).1.1 eq.symm⟩
    · intro hw u
      let B := (Finset.range u).sup v
      have big : 1 < m := by
        by_contra! e
        rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> simp at hm
      let t := m^(B+1)
      have eq : t.primeFactors = m.primeFactors := Nat.primeFactors_pow_succ _ _
      obtain ⟨k,hk⟩ : ∃ k,v k=t := by
        apply captured
        intro j
        obtain ⟨n,hn,hr⟩ := hw j
        exact ⟨n,hn,same_rule (invariants n).2.1 (invariants n).1 hr eq⟩
      refine ⟨k,?_,hk ▸ eq⟩
      by_contra! hi
      have le : v k ≤ B := Finset.le_sup (Finset.mem_range.mpr hi)
      have bound : B+1 < t := Nat.lt_pow_self big
      omega

  have window_equiv (m : ℕ) (hm : 2 ≤ m.primeFactors.card) :
      (∀ u : ℕ, ∃ n ≥ u, (a (n+1)).primeFactors = m.primeFactors) ↔ (∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors) := by
    have w (n : ℕ) : rule (v (n+1)) (v n) m ↔
        1 < m.gcd (v (n+1)) ∧ m.Coprime (v n) ∧ ¬m.primeFactors ⊆ (v (n+1)).primeFactors :=
      ⟨fun h => h.2,fun h => ⟨Or.inr hm,h⟩⟩
    simpa only [supports,original,w] using windows_iff hm
  have exhaustion : (type_of% @OMA.S_oeis_a360519.main) ↔ (∀ m : ℕ, m.primeFactors.card = 2 → ∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors) ∧ (∀ m : ℕ, 3 ≤ m.primeFactors.card → ∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors) := by
    rw [criterion]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨fun m c => (window_equiv m (by omega)).mp (by simpa only [original] using h m c),
        fun m c => (window_equiv m (by omega)).mp (by simpa only [original] using k m c)⟩
    · rintro ⟨h,k⟩
      exact ⟨fun m c => by simpa only [original] using (window_equiv m (by omega)).mpr (h m c),
        fun m c => by simpa only [original] using (window_equiv m (by omega)).mpr (k m c)⟩

  exact ⟨by simpa only [original] using v_InC,
    perm_injective,
    by simpa only [original,recurs] using all_recur,
    by intro p n; simpa only [original] using @birth p n,
    by intro p q n; simpa only [original] using @order_birth p q n,
    by intro p n; simpa only [original] using @birth_next p n,
    window_equiv,
    by
    intro m hm hw
    have hsp : supports m := by simpa only [original] using (window_equiv m hm).mpr hw
    have occ := support_occurs hsp
    simpa only [original] using occ,
    exhaustion⟩

theorem entries_are_eligible :
    ∀ n : ℕ, InC (a (n+1)) :=
  modified_enots_wolley_facts.1

theorem no_repeated_entries :
    ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j :=
  modified_enots_wolley_facts.2.1

theorem prime_recurrence :
    ∀ p : ℕ,p.Prime → ∀ u : ℕ,∃ n ≥ u,p ∣ a (n+1) :=
  modified_enots_wolley_facts.2.2.1

theorem first_multiple_of_a_new_prime :
    ∀ p n : ℕ,p.Prime → (∀ i < n+2, ¬p ∣ a (i+1)) → p ∣ a (n+3) →
        ∃ r, r.Prime ∧ r ∣ a (n+2) ∧ ¬r ∣ a (n+1) ∧ a (n+3) = r*p ∧
          ∀ s, s.Prime → s ∣ a (n+2) → ¬s ∣ a (n+1) → r ≤ s :=
  modified_enots_wolley_facts.2.2.2.1

theorem new_primes_arrive_in_order :
    ∀ p q n : ℕ, p.Prime → q.Prime → q < p → (∀ i < n+2, ¬p ∣ a (i+1)) → p ∣ a (n+3) → ∃ i < n+2, q ∣ a (i+1) :=
  modified_enots_wolley_facts.2.2.2.2.1

theorem next_multiple_of_a_new_prime :
    ∀ p n : ℕ,p.Prime → (∀ i < n+2, ¬p ∣ a (i+1)) → p ∣ a (n+3) →
        ∃ q, q.Prime ∧ ¬q ∣ p*a (n+2) ∧ a (n+4) = p*q ∧
          ∀ s, s.Prime → ¬s ∣ p*a (n+2) → q ≤ s :=
  modified_enots_wolley_facts.2.2.2.2.2.1

theorem prime_support_window_criterion :
    ∀ m : ℕ, 2 ≤ m.primeFactors.card → ((∀ u : ℕ, ∃ n ≥ u, (a (n+1)).primeFactors = m.primeFactors) ↔ (∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors)) :=
  modified_enots_wolley_facts.2.2.2.2.2.2.1

theorem recurring_windows_force_occurrence :
    ∀ m : ℕ, 2 ≤ m.primeFactors.card → (∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors) → ∃ i : ℕ,a (i+1)=m :=
  modified_enots_wolley_facts.2.2.2.2.2.2.2.1

theorem permutation_iff_prime_windows :
    (type_of% @OMA.S_oeis_a360519.main) ↔ (∀ m : ℕ, m.primeFactors.card = 2 → ∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors) ∧ (∀ m : ℕ, 3 ≤ m.primeFactors.card → ∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors) :=
  modified_enots_wolley_facts.2.2.2.2.2.2.2.2

end ParallelA360519

namespace OMA.R_oeis_a360519_R2

open OMA.S_oeis_a360519 ParallelA360519

/-- Every pair of primes has arbitrarily late admissible windows. -/
def H1 : Prop :=
  ∀ m : ℕ, m.primeFactors.card = 2 → ∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors

/-- Every support of three or more primes has arbitrarily late admissible windows. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m.primeFactors.card → ∀ u : ℕ, ∃ n ≥ u, 1 < m.gcd (a (n+2)) ∧ m.Coprime (a (n+1)) ∧ ¬m.primeFactors ⊆ (a (n+2)).primeFactors

theorem necessary (h : type_of% @OMA.S_oeis_a360519.main) : H1 ∧ H2 :=
  permutation_iff_prime_windows.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360519.main :=
  fun pairs larger => permutation_iff_prime_windows.mpr ⟨pairs,larger⟩

end OMA.R_oeis_a360519_R2
