import OMAReductions.R_oeis_a237049_R1

/- Choose a dyadic interval containing enough primes. For every odd prime
up to its upper endpoint, remove the prime factor of its successor above
the square root, if present. Pair equal removed factors, then pigeonhole
the valuations of the remaining factors. -/

private theorem piBound (m : ℕ) (hm : 0 < m) :
    2^m ≤ Nat.primeCounting (2^m) * m + (m+1) := by
  have one : (1:ℝ) < 2^m := one_lt_pow₀ (by norm_num) hm.ne'
  have h := Chebyshev.pi_ge (2^m)
  rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (Real.log_pos one)] at h
  have l := Real.log_le_log (show (0:ℝ) < 2^m + 1 by positivity)
    (show (2:ℝ)^m + 1 ≤ 2^(m+1) by rw [pow_succ]; linarith)
  rw [Real.log_pow] at h
  rw [Real.log_pow] at l
  have t : (2:ℝ)^m ≤ (Nat.primeCounting (2^m) : ℝ) * m + (m+1) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (show (1:ℝ) < 2 by norm_num))
    push_cast at l
    linarith
  exact_mod_cast t

private theorem primeGap (C : ℕ) : ∃ n j : ℕ, 1 ≤ n ∧ j < 2*n ∧
    Nat.primeCounting (2^j) + C*n*2^n < Nat.primeCounting (2^(j+1)) := by
  have grow : ∃ n : ℕ, 1 ≤ n ∧ (4*C+4)*n^3 < 2^n := by
    have e := (tendsto_pow_const_div_const_pow_of_one_lt 3
      (show (1:ℝ) < 2 by norm_num)).eventually
        (gt_mem_nhds (show (0:ℝ) < 1 / (4*C+4) by positivity))
    obtain ⟨n,hn,le⟩ := (e.and (Filter.eventually_ge_atTop 1)).exists
    refine ⟨n, le, ?_⟩
    change (n:ℝ)^3/2^n < 1/(4*C+4) at hn
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at hn
    exact_mod_cast hn
  obtain ⟨n,hn,big⟩ := grow
  let D := C*n*2^n
  by_contra! h
  have bound : ∀ i ≤ 2*n, Nat.primeCounting (2^i) ≤ i * D := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [Nat.succ_mul]
      exact (h n i hn hi).trans (Nat.add_le_add_right (ih (by omega)) _)
  have f := (piBound (2*n) (by omega)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (2*n) (bound (2*n) le_rfl)) (2*n+1))
  have small : 2*n+1 ≤ 4*n^3*2^n := by
    have hn' : n ≤ n^3 := Nat.le_self_pow (by decide : 3 ≠ 0) n
    exact le_trans (show 2*n+1 ≤ 4*n^3 by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have g : 2^(2*n) > 2*n*D*(2*n)+(2*n+1) := by
    rw [show 2^(2*n) = 2^n * 2^n by rw [two_mul, pow_add]]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right big (show 0 < 2^n by positivity))
    dsimp [D]
    nlinarith only [small]
  exact g.not_ge f

private theorem pairChoices (b : ℕ → ℕ) (Q : Finset ℕ) (r : ℕ) (P : Finset ℕ)
    (into : ∀ p ∈ P, b p ∈ Q) (size : Q.card + 2*r ≤ P.card) :
    ∃ (W : Finset (Finset ℕ)) (v : ℕ), W.card = 2^r ∧
      ∀ S ∈ W, S ⊆ P ∧ ∏ p ∈ S, b p = v := by
  induction r generalizing P with
  | zero => exact ⟨{∅},1,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨p,hp,q,hq,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (show Q.card < P.card by omega) into
    let T := (P.erase p).erase q
    have tq : q ∈ P.erase p := Finset.mem_erase.mpr ⟨ne.symm,hq⟩
    have sub : T ⊆ P := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have pt : p ∉ T := fun h => Finset.notMem_erase p P (Finset.mem_of_mem_erase h)
    have qt : q ∉ T := Finset.notMem_erase _ _
    have bound : Q.card + 2*r ≤ T.card := by
      unfold T
      rw [Finset.card_erase_of_mem tq, Finset.card_erase_of_mem hp]
      omega
    obtain ⟨W,v,hw,ok⟩ := ih T (fun x hx => into x (sub hx)) bound
    let add := fun a => W.image (fun S => insert a S)
    have card : ∀ a ∉ T, (add a).card = 2^r := by
      intro a ha
      unfold add
      rw [Finset.card_image_of_injOn,hw]
      intro S hS U hU h
      have es : a ∉ S := fun hs => ha ((ok S hS).1 hs)
      have eu : a ∉ U := fun hu => ha ((ok U hU).1 hu)
      simpa only [Finset.erase_insert es, Finset.erase_insert eu] using
        congrArg (fun A : Finset ℕ => A.erase a) h
    have dis : Disjoint (add p) (add q) := by
      rw [Finset.disjoint_left]
      intro A ha hb
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨U,hu,h⟩ := Finset.mem_image.mp hb
      have mem : p ∈ insert q U := h.symm ▸ Finset.mem_insert_self _ _
      exact pt ((ok U hu).1 ((Finset.mem_insert.mp mem).resolve_left ne))
    have valid : ∀ a ∈ P, a ∉ T → ∀ A ∈ add a, A ⊆ P ∧ ∏ i ∈ A, b i = b a * v := by
      intro a ha no A hA
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hA
      have t := ok S hs
      exact ⟨Finset.insert_subset ha (t.1.trans sub), by
        rw [Finset.prod_insert (fun h => no (t.1 h)), t.2]⟩
    refine ⟨add p ∪ add q,b p * v,?_,?_⟩
    · rw [Finset.card_union_of_disjoint dis,card p pt,card q qt,pow_succ,mul_two]
    intro A h
    rcases Finset.mem_union.mp h with h | h
    · exact valid p hp pt A h
    · rw [eq]
      exact valid q hq qt A h

private theorem separateFactor (n j p : ℕ) (hn : 1 ≤ n) (hj : j < 2*n)
    (hp : p.Prime) (hp2 : 2 < p) (le : p < 2^(j+1)) :
    ∃ a b : ℕ, b ∈ insert 1 (Nat.primesLE (2^j)) ∧ p+1 = a * b ∧
      0 < a ∧ a ≤ 2^(2*n) ∧ ∀ q > 2^n, a.factorization q = 0 := by
  have bound : p+1 ≤ 2^(2*n) := (show p+1 ≤ 2^(j+1) from le).trans
    (Nat.pow_le_pow_right (by decide) hj)
  by_cases h : ∃ q : ℕ, 2^n < q ∧ q.Prime ∧ q ∣ p+1
  · obtain ⟨q,hq,pq,a,eq⟩ := h
    have qa : p+1 = a * q := eq.trans (mul_comm q a)
    have ap : 0 < a := Nat.pos_of_ne_zero (by intro e; simp [e] at eq)
    have alim : a ≤ 2^n := by
      by_contra! h
      rw [qa, two_mul, pow_add] at bound
      exact (Nat.mul_lt_mul_of_lt_of_lt h hq).not_ge bound
    have an : a ≠ 1 := by
      intro he
      rw [he,mul_one] at eq
      have even : 2 ∣ p+1 := by
        obtain ⟨t,ht⟩ := hp.odd_of_ne_two hp2.ne'
        exact ⟨t+1,by omega⟩
      rw [eq] at even
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pq).mp even
      omega
    have qlim : q ≤ 2^j := by
      have : 2*q ≤ 2^(j+1) := (Nat.mul_le_mul_right q (show 2 ≤ a by omega)).trans
        (qa ▸ (show p+1 ≤ 2^(j+1) from le))
      rw [pow_succ] at this
      omega
    exact ⟨a,q,Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨qlim,pq⟩),qa,
      ap,alim.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      fun _ hh => Nat.factorization_eq_zero_of_lt (alim.trans_lt hh)⟩
  refine ⟨p+1,1,Finset.mem_insert_self _ _, (mul_one _).symm, by omega, bound, ?_⟩
  intro q hq
  by_cases prime : q.Prime
  · exact Nat.factorization_eq_zero_of_not_dvd fun dv => h ⟨q,hq,prime,dv⟩
  · exact Nat.factorization_eq_zero_of_not_prime _ prime

private theorem pool (k B : ℕ) (gap : ∀ C : ℕ, ∃ n j : ℕ, 1 ≤ n ∧ j < 2*n ∧
    Nat.primeCounting (2^j) + C*n*2^n < Nat.primeCounting (2^(j+1))) :
    ∃ (n j : ℕ) (P : Finset ℕ), 1 ≤ n ∧ j < 2*n ∧
      (∀ p ∈ P, p.Prime ∧ B < p ∧ 2 < p ∧ p < 2^(j+1)) ∧
      (insert 1 (Nat.primesLE (2^j))).card + 2*((4*n+1)*(2^n+1)+k) ≤ P.card := by
  obtain ⟨n,j,hn,hj,big⟩ := gap (B+2*k+30)
  let A := Nat.primesLE (2^(j+1))
  let D := insert (2^(j+1)) (Finset.range (B+3))
  refine ⟨n,j,A \ D,hn,hj,?_,?_⟩
  · intro p h
    obtain ⟨ha,hd⟩ := Finset.mem_sdiff.mp h
    obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp ha
    simp only [D, Finset.mem_insert, Finset.mem_range,not_or] at hd
    exact ⟨hp,by omega,by omega,by omega⟩
  have dcard : D.card ≤ B+3+1 := by
    unfold D
    exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_range])
  have qcard := Finset.card_insert_le 1 (Nat.primesLE (2^j))
  rw [Nat.primesLE_card_eq_primeCounting] at qcard
  have acard : A.card = Nat.primeCounting (2^(j+1)) := Nat.primesLE_card_eq_primeCounting _
  have small : 2*((4*n+1)*(2^n+1)+k) + (B+3+1) + 1 ≤ (B+2*k+30)*n*2^n := by
    have one : 1 ≤ 2^n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have t : 1 ≤ n * 2^n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith [Nat.mul_le_mul_left (B+2*k) t, Nat.mul_le_mul_left n one,
      Nat.mul_le_mul_right (2^n) hn]
  have low := Finset.le_card_sdiff D A
  omega

private theorem sameSmall (n k : ℕ) (a : ℕ → ℕ) (W : Finset (Finset ℕ))
    (size : W.card = 2^((4*n+1)*(2^n+1)+k))
    (good : ∀ S ∈ W, S.card ≤ 2^(2*n) ∧ ∀ p ∈ S, 0 < a p ∧ a p ≤ 2^(2*n) ∧
      ∀ q > 2^n, (a p).factorization q = 0) :
    ∃ U : Finset (Finset ℕ), U ⊆ W ∧ k ≤ U.card ∧ ∀ S ∈ U, ∀ T ∈ U, S.prod a = T.prod a := by
  classical
  let L := 2^(4*n+1)
  have lp : 0 < L := by unfold L; positivity
  let f := fun (S : Finset ℕ) (q : Fin (2^n+1)) =>
    (⟨(S.prod a).factorization q.val % L, Nat.mod_lt _ lp⟩ : Fin L)
  have pos : ∀ S ∈ W, 0 < S.prod a :=
    fun S hS => Finset.prod_pos fun p hp => ((good S hS).2 p hp).1
  have large : ∀ S ∈ W, ∀ q > 2^n, (S.prod a).factorization q = 0 := by
    intro S hS q hq
    rw [Nat.factorization_prod_apply (fun p hp => ((good S hS).2 p hp).1.ne')]
    exact Finset.sum_eq_zero fun p hp => ((good S hS).2 p hp).2.2 q hq
  have small : ∀ S ∈ W, ∀ q : ℕ, (S.prod a).factorization q < L := by
    intro S hS q
    by_cases h : q.Prime
    · rw [Nat.factorization_prod_apply (fun p hp => ((good S hS).2 p hp).1.ne')]
      calc
        _ ≤ ∑ _p ∈ S, 2^(2*n) := by
          apply Finset.sum_le_sum
          intro p hp
          exact (Nat.factorization_le_of_le_pow (((good S hS).2 p hp).2.1.trans
            (Nat.pow_le_pow_left h.two_le _))).trans (Nat.lt_two_pow_self).le
        _ = S.card * 2^(2*n) := by simp
        _ ≤ 2^(2*n) * 2^(2*n) := Nat.mul_le_mul_right _ (good S hS).1
        _ < L := by
          unfold L
          rw [← pow_add]
          exact Nat.pow_lt_pow_right (by decide) (by omega)
    · rw [Nat.factorization_eq_zero_of_not_prime _ h]
      exact lp
  let D := Finset.univ (α := Fin (2^n+1) → Fin L)
  have bound : D.card * k ≤ W.card := by
    unfold D L
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      size, pow_add _ _ k, pow_mul]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  obtain ⟨y,_,many⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (s := W) (t := D) (fun _ _ => Finset.mem_univ _)
    ⟨fun _ => ⟨0,lp⟩, Finset.mem_univ _⟩ bound
  refine ⟨_, Finset.filter_subset _ _, many, ?_⟩
  intro S hs T ht
  obtain ⟨hS,es⟩ := Finset.mem_filter.mp hs
  obtain ⟨hT,et⟩ := Finset.mem_filter.mp ht
  apply Nat.eq_of_factorization_eq (pos S hS).ne' (pos T hT).ne'
  intro q
  by_cases h : 2^n < q
  · rw [large S hS q h,large T hT q h]
  have e := congrArg Fin.val (congrFun (es.trans et.symm) ⟨q,by omega⟩)
  change (S.prod a).factorization q % L = (T.prod a).factorization q % L at e
  rwa [Nat.mod_eq_of_lt (small S hS q),Nat.mod_eq_of_lt (small T hT q)] at e

private theorem shiftedProduct (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p) :
    (∑ a ∈ (∏ p ∈ S, p).divisors, a) = ∏ p ∈ S, (p+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    have hp := h p (Finset.mem_insert_self _ _)
    have rest : ∀ q ∈ S, Nat.Prime q := fun q hq => h q (Finset.mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply hp.coprime_iff_not_dvd.mpr
      intro dv
      exact out (((Nat.prime_dvd_prime_iff_eq hp (rest q hq)).mp dv).symm ▸ hq)
    have sum : ∑ a ∈ p.divisors, a = p+1 := by
      rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]
    rw [Finset.prod_insert out, cop.sum_divisors_mul, sum, ih rest, Finset.prod_insert out]

theorem OMA.solution : OMA.R_oeis_a237049_R1.H1 := by
  intro k B hk hB
  obtain ⟨n,j,P,hn,hj,primes,size⟩ := pool k B primeGap
  choose! a b fact using fun p hp => separateFactor n j p hn hj
    (primes p hp).1 (primes p hp).2.2.1 (primes p hp).2.2.2
  obtain ⟨W,v,hw,pairs⟩ := pairChoices b _ _ P (fun p hp => (fact p hp).1) size
  have good : ∀ S ∈ W, S.card ≤ 2^(2*n) ∧ ∀ p ∈ S, 0 < a p ∧ a p ≤ 2^(2*n) ∧
      ∀ q > 2^n, (a p).factorization q = 0 := by
    intro S hs
    have sub := (pairs S hs).1
    refine ⟨?_,fun p hp => (fact p (sub hp)).2.2⟩
    rw [← Finset.card_range (2^(2*n))]
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_range.mpr ((primes p (sub hp)).2.2.2.trans_le
      (Nat.pow_le_pow_right (by decide) hj))
  obtain ⟨U,sub,many,same⟩ := sameSmall n k a W hw good
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card U by simpa using many)
  let S := fun i : Fin k => (e i).val
  have mem : ∀ i, S i ∈ U := fun i => (e i).property
  have incl : ∀ i, S i ⊆ P := fun i => (pairs _ (sub (mem i))).1
  have ps : ∀ i, ∀ p ∈ S i, Nat.Prime p := fun i p hp => (primes p (incl i hp)).1
  let i₀ : Fin k := ⟨0,by omega⟩
  refine ⟨fun i => ∏ p ∈ S i, p, ?_, ?_, (S i₀).prod a * v, ?_⟩
  · intro i j h
    apply e.injective
    apply Subtype.ext
    exact (Nat.primeFactors_prod (ps i)).symm.trans
      ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (ps j)))
  · intro i
    refine ⟨Finset.prod_pos fun p hp => (ps i p hp).pos, Nat.coprime_prod_left_iff.mpr ?_⟩
    intro p hp
    exact (ps i p hp).coprime_iff_not_dvd.mpr fun dv =>
      (primes p (incl i hp)).2.1.not_ge (Nat.le_of_dvd hB dv)
  intro i
  rw [shiftedProduct (S i) (ps i)]
  calc
    _ = ∏ p ∈ S i, a p * b p := Finset.prod_congr rfl fun p hp => (fact p (incl i hp)).2.1
    _ = (S i₀).prod a * v := by
      rw [Finset.prod_mul_distrib, same _ (mem i) _ (mem i₀), (pairs _ (sub (mem i))).2]
