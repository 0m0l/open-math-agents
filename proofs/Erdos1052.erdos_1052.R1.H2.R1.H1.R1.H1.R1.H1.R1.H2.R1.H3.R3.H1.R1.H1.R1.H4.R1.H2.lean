import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1

/-! The four cases p = 61, 103, 127, 151. In each, the supply is 3² times the remaining odd
factors and p, with every new prime above p. A least remaining prime consumes the odd part of
its successor from the supply (with multiplicity) and joins it. Each state is closed by the
cutoff, path and Mersenne bounds, or split over its possible least primes. Candidates below the
cutoff come from a finite table of rows indexed by odd part: discarded multiples carry a gcd or
factor certificate, and kept ones store their exponent. All table rows and all search branches
are checked in the kernel.

The search framework (resource budget with repeated supply primes, chain weights, sealed
search and row tables) is copied from the accepted proof of the leaf ending R1.H3.R2.H3 and
the work credited there: @adammcarter's parent reduction, @nocluetoday's resource view,
@alanaut24's Bernoulli cutoff and @ruben-deev's note 348709. The tables and traversal here
are specific to this leaf.
-/
-- uses note #348709

namespace LeastNew
open Finset
open scoped BigOperators

private def fixed : Finset ℕ := {137, 547}

private theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

private theorem factorBudget {R F : Finset ℕ} (prime : ∀ q ∈ R ∪ F, q.Prime)
    (separate : Disjoint R F) {a : ℕ}
    (ledger : (∏ q ∈ R,(q+1)) ∣ 2^a * (∏ q ∈ F,q) * ∏ q ∈ R,q)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0 := by
  have target : (∏ q ∈ R,(q+1)) ∣ 2^a * ∏ q ∈ R ∪ F,q := by
    rw [Finset.prod_union separate]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using ledger
  have npos := Finset.prod_ne_zero_iff.mpr (fun q hq => (prime q hq).ne_zero)
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have tp : 2^a * (∏ q ∈ R ∪ F,q) ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr target r
  simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity : 2^a ≠ 0) npos, Finsupp.add_apply, zero, zero_add,
    factorProduct (R ∪ F) prime r] using val

private theorem listFactor : ∀ (O : List ℕ), (∀ q ∈ O, q.Prime) → ∀ r : ℕ,
    O.prod.factorization r = O.count r
  | [], _, r => by simp
  | c :: cs, pr, r => by
    have pc := pr c List.mem_cons_self
    have rest : ∀ q ∈ cs, q.Prime := fun q h => pr q (List.mem_cons_of_mem _ h)
    have nz : cs.prod ≠ 0 := List.prod_ne_zero (fun h => Nat.not_prime_zero (rest 0 h))
    rw [List.prod_cons, Nat.factorization_mul pc.ne_zero nz, Finsupp.add_apply, listFactor cs rest r,
      pc.factorization, Finsupp.single_apply, List.count_cons]
    by_cases h : c = r
    · subst h; simp; omega
    · simp [h]

private theorem factorBudgetL {R : Finset ℕ} {O : List ℕ} (primeR : ∀ q ∈ R, q.Prime)
    (primeO : ∀ q ∈ O, q.Prime) {a : ℕ}
    (ledger : (∏ q ∈ R,(q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ O.count r + if r ∈ R then 1 else 0 := by
  have npos := Finset.prod_ne_zero_iff.mpr (fun q hq => (primeR q hq).ne_zero)
  have opos : O.prod ≠ 0 := List.prod_ne_zero (fun h => Nat.not_prime_zero (primeO 0 h))
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have bp : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have tp : 2^a * O.prod * (∏ q ∈ R,q) ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero bp opos) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr ledger r
  simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (Nat.mul_ne_zero bp opos) npos, Nat.factorization_mul bp opos,
    Finsupp.add_apply, zero, zero_add, listFactor O primeO r, factorProduct R primeR r] using val

private theorem fiber_count {R V : Finset ℕ} {O : List ℕ} (g : ℕ → ℕ) (sub : V ⊆ R)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ O.count r + if r ∈ R then 1 else 0)
    (hg : ∀ p ∈ V, (g p).Prime ∧ g p ≠ 2 ∧ g p ∣ p+1 ∧ g p ∉ R) : V.card ≤ O.length := by
  classical
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have mem : ∀ p ∈ V, g p ∈ O.toFinset := by
    intro p hp
    obtain ⟨hr,h2,hd,hn⟩ := hg p hp
    have b := budget (g p) hr h2
    rw [if_neg hn] at b
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p))
      (fun q _ => Nat.zero_le _) (sub hp)
    have pos : 0 < O.count (g p) := by omega
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp pos)
  rw [Finset.card_eq_sum_card_fiberwise mem]
  calc ∑ r ∈ O.toFinset, (V.filter (fun p => g p = r)).card
      ≤ ∑ r ∈ O.toFinset, O.count r := by
        apply Finset.sum_le_sum
        intro r _
        rcases (V.filter (fun p => g p = r)).eq_empty_or_nonempty with h|⟨p0,hp0⟩
        · rw [h, Finset.card_empty]; exact Nat.zero_le _
        obtain ⟨hv0,e0⟩ := Finset.mem_filter.mp hp0
        obtain ⟨hr,h2,_,hn⟩ := hg p0 hv0
        rw [e0] at hr h2 hn
        have b := budget r hr h2
        rw [if_neg hn] at b
        calc (V.filter (fun p => g p = r)).card = ∑ p ∈ V.filter (fun p => g p = r), 1 := by simp
          _ ≤ ∑ p ∈ V.filter (fun p => g p = r), (p+1).factorization r := by
            apply Finset.sum_le_sum
            intro p hp
            obtain ⟨hv,e⟩ := Finset.mem_filter.mp hp
            have hd := (hg p hv).2.2.1
            rw [e] at hd
            exact demand hd hr
          _ ≤ ∑ q ∈ R, (q+1).factorization r :=
            Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans sub)
              (fun _ _ _ => Nat.zero_le _)
          _ ≤ O.count r := by omega
    _ = O.length := by
        have h := Multiset.toFinset_sum_count_eq (O : Multiset ℕ)
        simpa using h

private def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- Each nonbinary path has a different unused prime at its lower end. The
remaining roots are Mersenne numbers and are separated by at least a factor of two. -/
private theorem tailEstimate {R : Finset ℕ} {O : List ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (primeR : ∀ q ∈ R, q.Prime) (free : ∀ q ∈ O, q ∉ R)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ O.count r + if r ∈ R then 1 else 0) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ O.length * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have pr (p : ℕ) (hp : p ∈ R) := primeR p hp
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    exact ⟨hr,h2,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hne : g p ≠ 1) (hin : g p ∈ R)
      (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,_⟩ := info p hp hne
    have dp := demand (hg p).1 hr
    have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget (g p) hr h2
    rw [if_pos hin, List.count_eq_zero_of_not_mem (fun h => free _ h hin)] at b
    omega
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have k := (info p hp (internal h)).2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq (internal h) h eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ O.length := fiber_count g
    (fun p hp => inR (Finset.mem_filter.mp hp).1) budget (fun p hp => by
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr,h2,_⟩ := info p (inR hb) hne
      exact ⟨hr,h2,(hg p).1,(Finset.mem_filter.mp hb).2⟩)
  have hV : ∏ p ∈ V, weight p ≤ weight N ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (large p (inR (Finset.mem_filter.mp hp).1))
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ N rfl (by omega) (fun q h => large q (inR (Finset.mem_filter.mp h).1))
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one : 1 ≤ weight N := by
    have nn : (5:ℚ) ≤ N := by exact_mod_cast hN
    unfold weight
    rw [le_div_iff₀ (by linarith)]
    linarith
  have nonneg : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos)
  calc
    _ ≤ ∏ p ∈ B, weight p := paths
    _ = (∏ p ∈ V, weight p) * ∏ p ∈ M, weight p := (Finset.prod_filter_mul_prod_filter_not B (fun p => g p ≠ 1) weight).symm
    _ ≤ _ := mul_le_mul (hV.trans (pow_le_pow_right₀ one cardV)) hM nonneg (pow_nonneg (zero_le_one.trans one) _)

/-- A partition records its selected product and the reserves that were left unused. -/
private def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

private theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
    ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
  | [], _, w, hw => by
    have h : w = 1 := Nat.dvd_one.mp hw
    exact ⟨[], by simp [splits,h]⟩
  | c :: cs, prime, w, hw => by
    have pc := prime c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hw
    by_cases hc : c ∣ w
    · obtain ⟨d,rfl⟩ := hc
      obtain ⟨F,hF⟩ := split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
      exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
    · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
      obtain ⟨F,hF⟩ := split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
      exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩

private theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
    (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
  | [], _, _, h => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | c::cs, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩

private structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^64 * A * (∏ q ∈ R,q) ≤ (2^64+1) * B * ∏ q ∈ R,(q+1)

private theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    have bound := two_mul_le (s.primes q hq).1 (by have := (s.primes q hq).2; omega)
      pr (by omega) hdvd
    have := least q hq
    omega)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

private theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact (s.primes _ hp).1
    · exact s.reserves q (sub.subset h)
  · intro q hq hR
    rcases List.mem_cons.mp hq with rfl|h
    · exact (Finset.mem_erase.mp hR).1 rfl
    · exact s.free q (sub.subset h) (Finset.mem_of_mem_erase hR)
  · exact fun q hq h => s.absent q hq (Finset.mem_of_mem_erase h)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have := least q mem
    omega
  · obtain ⟨a,k,hk⟩ := s.ledger
    have dp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at eq
    refine ⟨a,2^i*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
      _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
  · have h := s.below
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
  · have h := s.near
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
private def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^64*A / (A*2^64-B*(2^64+1))
private def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^64+1)*B*(U+1)^(E+1) < 2^64*A*(U-1)^E*(U-3))
/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
private theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

private theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^64+1) < A*2^64) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^64
  let b := B*(2^64+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^64*A = (2*e+4)*(A*2^64) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

private theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  obtain ⟨a,hled⟩ := s.ledger
  have tail := tailEstimate h5 no (fun q hq => (s.primes q hq).1) s.free
    (fun r hr h2 => factorBudgetL (fun q hq => (s.primes q hq).1) s.reserves hled hr h2)
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^64+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^64*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

private theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
    (hp : p ∈ R) : B / (A-B) < p := by
  have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.primes q (Finset.mem_of_mem_erase h)).1.pos)
  have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
    Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have large := s.below
  rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
  have step : B*(p+1) < A*p := by
    have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
      (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
    exact Nat.lt_of_mul_lt_mul_right st
  have pos : 0 < A-B := by
    by_contra! h
    have e : A ≤ B := by omega
    nlinarith only [step,Nat.mul_le_mul_right p e]
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
  nlinarith only [step]
/-- Small prime factors are checked in bulk. Larger factors in a row are stored
as base-64 digits, with the seventh bit indicating a following digit. -/
private def readFactor : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0,s)
  | k+1, s =>
    let v := s%128
    if v < 64 then (v,s/128) else
      let tail := readFactor k (s/128)
      (v%64 + 64*tail.1,tail.2)

private def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)

private theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

private def smallP : ℕ := 1203914594293071947027859878588534472710996843355561850008714936932493122716058548993681173695214007103209640253414271055512275013812954973284983748123889548756867132787002962025393760304108479036240027207974200954446015030713121721243894717674810318073260170091267295656918827216831511361604639538713700822981636245151463207541784909327485329149774091398436645530969812113940049385388758729878655956582822688730136895519226934682254377010799453120336612037247767859331311284957451163389106480393405712715976385749209909249159316540861734793182311253035165594833153385348300441152504290832724153505048124175621107035375435262770194816302091434597711666798897674364261583030107119033138212110956062888666113566783294152431824045531848558046621648807342973220362317375323219496422314824084846622503125154821026247955026662525482755381826272358269469160145068062455724356876533304403463637906391633612222610863145441779899494959630077492123499253599733489847429144788640200992682192404085835653560292502805178604325584812465701837943420761452535692233224879813968943516869212625984782664303785176111487814414757602918732692756244537976752509560706440586112581760113922696175340682657545311951868927766672143299915528080417165822902526811292288168986895072939171876177359720739881760245963313420929915871477959173502859145145471669357495827273283672758028500165371848642604827171256762148357097918430088955731073776960447076634186306738209760103349302030423090436147097180660135306558298332952255202815029248435980640982412467393370803158427382465041038794618973312066730307466724656856504254334276221965307101039125575493234571983245748615492409025401499971934486222185720070988132252215199568024119074497556388084447761509381108623156788854266062940790

private def verifyCell (p s : ℕ) (hits : List ℕ) : Bool × ℕ :=
  if p ∈ hits then (true,s) else
    let g := Nat.gcd p smallP
    if properFactor p g then (true,s) else
      let factor := readFactor 12 s
      (properFactor p factor.1,factor.2)

private theorem verifyCell_sound {p s : ℕ} {hits : List ℕ} (hp : p.Prime)
    (ok : (verifyCell p s hits).1 = true) : p ∈ hits := by
  by_contra h
  simp [verifyCell,h,noFactor hp] at ok

private def verifyRow (hits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, b, cert =>
    let cell := verifyCell (b-1) cert hits
    cell.1 && verifyRow hits k (2*b) cell.2

private theorem verifyRow_sound {hits : List ℕ} : ∀ k b cert j : ℕ,
    j < k → verifyRow hits k b cert = true → (2^j*b-1).Prime → 2^j*b-1 ∈ hits
  | 0, _, _, _, h, _, _ => by omega
  | k+1, b, cert, 0, _, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    simp only [pow_zero,one_mul] at hp ⊢
    exact verifyCell_sound hp h.1
  | k+1, b, cert, j+1, small, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    have eq : 2^(j+1)*b = 2^j*(2*b) := by rw [pow_succ]; ring
    rw [eq] at hp ⊢
    exact verifyRow_sound k (2*b) _ j (by omega) h.2 hp

private structure RowData where
  w : ℕ
  k : ℕ
  hits : List ℕ
  cert : ℕ
  deriving Inhabited

private def knownComposite (n : ℕ) : Bool := properFactor n (Nat.gcd n smallP)
private def jump (p : ℕ) : ℕ :=
  if knownComposite (2*p-1) then
    if knownComposite (4*p-1) then
      if knownComposite (6*p-1) then 4 else 3
    else 2
  else 1

private def hitPrime (w z : ℕ) := 2^(z/4+1)*w-1
private def hitJump (z : ℕ) := z%4+1

private def RowData.valid (r : RowData) : Bool :=
  verifyRow (r.hits.map (hitPrime r.w)) r.k (2*r.w) r.cert &&
    r.hits.all (fun z => hitJump z == jump (hitPrime r.w z))

private theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (3*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (3*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 3*O.prod*p = d*(3*(p::F.reverse).prod) := by
    rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
  have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h), 
    fun q h => x.free q (perm.mem_iff.mpr h),x.absent,x.floor,?_,?_,?_⟩
  · simpa only [←prodEq] using x.ledger
  · have h := x.below
    rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := x.near
    rw [scaleA,scaleB] at h
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

private def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (3*O.prod) (2^t)

private theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    exact no q hq hdvd)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

private theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem jump_pos (p : ℕ) : 1 ≤ jump p := by
  unfold jump
  repeat' split
  all_goals decide

private theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) :
    ¬ (2*j*p-1).Prime := by
  intro prime
  have bad (n : ℕ) (h : knownComposite n = true) : ¬n.Prime := fun hp =>
    Bool.false_ne_true ((noFactor hp _).symm.trans h)
  by_cases a : knownComposite (2*p-1) = true
  · by_cases b : knownComposite (4*p-1) = true
    · by_cases c : knownComposite (6*p-1) = true
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
        · exact bad _ c prime
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2) with rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
    · simp [jump,a,b] at lt
      obtain rfl : j=1 := by omega
      exact bad _ a prime
  · simp [jump,a] at lt
    omega

private theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
    (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
  obtain ⟨m,hm⟩ := hd
  have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
  obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
  have eq : q+1=2*j*r := by rw [hm,hj]; ring
  have pos : 1 ≤ j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    simp at eq
  have bound : jump r ≤ j := by
    by_contra! hjump
    exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
  have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
  omega

private def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

private theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

private theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
  have hf := jump_floor hp
  have floor : 2 ≤ 2*p-1 := by omega
  have hw := B_anti floor hf
  have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
  have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold chainWeight
  calc
    _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
    _ = weight p := by
      unfold weight
      push_cast [Nat.cast_sub (by omega : 1≤2*p)]
      have u : (p:ℚ) ≠ 0 := by linarith
      have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
        apply (eq_div_iff u).2
        rw [add_mul,one_mul,div_mul_cancel₀ _ u]
      rw [frac,div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
      ring

private theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

private theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

private theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

private theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
    chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
  have j := jump_pos p
  have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
  have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
  unfold chainWeight weight
  rw [Nat.mul_assoc 2 (jump p) p]
  push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
  have u : (p:ℚ) ≠ 0 := by linarith
  have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
    apply (eq_div_iff u).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ u]
  rw [frac,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
  ring

private theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
    (cp : ∀ p ∈ C, 2 ≤ p)
    (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  let F := O.toFinset
  obtain ⟨a,hled⟩ := s.ledger
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := factorBudgetL pr s.reserves hled hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    refine ⟨?_, two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
    by_contra h
    have nR : r ∉ R := fun h' => h (Finset.mem_union_left _ h')
    have nO : r ∉ O := fun h' => h (Finset.mem_union_right _ (List.mem_toFinset.mpr h'))
    rw [if_neg nR, List.count_eq_zero_of_not_mem nO] at b
    omega
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hR : r ∈ R)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos hR, List.count_eq_zero_of_not_mem (fun h => s.free _ h hR)] at b
    omega
  obtain ⟨g,hg⟩ := exists_child F
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
    exact (info hp hr h2 (hg p).1).2
  have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact unique hp hq hr h2 h (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => chain_base (pr p hp).two_le)
    (fun p hp h => chain_step (pr _ h) (pr p hp) (s.primes _ h).2 (s.primes p hp).2 (hg p).1)
  let T := R.filter (fun p => g p ∉ R)
  have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
    obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
    have eq : g p = 1 := by
      by_contra h
      obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
      exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
    intro q hq hd
    exact s.free q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.primes q hq).2; omega) hd)) hq
  let small := T.filter (fun p => p < H)
  let big := T.filter (fun p => ¬p < H)
  have bigR {p : ℕ} (hp : p ∈ big) : p ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have bigH {p : ℕ} (hp : p ∈ big) : H ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have sm : small ⊆ C := fun p hp => cover p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_filter.mp hp).2 (term (Finset.mem_filter.mp hp).1)
  have sml : ∏ p ∈ small, chainWeight p ≤ ∏ p ∈ C, chainWeight p := by
    apply Finset.prod_le_prod_of_subset_of_one_le sm
    · intro p hp; exact zero_le_one.trans (chain_one (cp p (sm hp)))
    · intro p hp _; exact chain_one (cp p hp)
  obtain ⟨f,hf⟩ := exists_child ∅
  let V := big.filter (fun p => f p ≠ 1)
  let M := big.filter (fun p => ¬f p ≠ 1)
  have cV' : V.card ≤ O.length := fiber_count f
    (fun p hp => bigR (Finset.mem_filter.mp hp).1) budget (fun p hp => by
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
      exact ⟨hr,h2,(hf p).1,fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1⟩)
  have hV : ∏ p ∈ V, weight p ≤ weight H ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (bigH (Finset.mem_filter.mp hp).1)
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hf q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
    apply tail_bound _ _ H rfl (by omega) (fun q h => bigH (Finset.mem_filter.mp h).1)
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one := weight_one (show 2 ≤ H by omega)
  have nnM : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos)
  have nnB : 0 ≤ ∏ p ∈ big, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR hp)).pos)
  have bigBound : ∏ p ∈ big, weight p ≤ weight H^O.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
    rw [←Finset.prod_filter_mul_prod_filter_not big (fun p => f p ≠ 1) weight]
    exact mul_le_mul (hV.trans (pow_le_pow_right₀ one cV')) hM nnM (pow_nonneg (zero_le_one.trans one) _)
  have partialBig : (∏ p ∈ big, chainWeight p) ≤ ∏ p ∈ big, weight p :=
    Finset.prod_le_prod (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le))
      (fun p hp => chain_le (pr p (bigR hp)).two_le)
  calc
    _ ≤ ∏ p ∈ T, chainWeight p := paths
    _ = (∏ p ∈ small, chainWeight p) * ∏ p ∈ big, chainWeight p :=
      (Finset.prod_filter_mul_prod_filter_not T (fun p => p < H) chainWeight).symm
    _ ≤ _ := mul_le_mul sml (partialBig.trans bigBound)
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le)))
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (cp p hp))))
private structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ

private def entries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (((r.hits.filter (fun z => let p := hitPrime r.w z; decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)))).map
      (fun z => ⟨hitPrime r.w z,w,kept,hitJump z⟩)))
  else none

private theorem entries_complete {r : RowData} {w L H p i : ℕ} {kept : List ℕ} {xs : List Entry}
    (ok : r.valid = true) (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (out : entries r w L H kept = some xs) :
    (⟨p,w,kept,jump p⟩ : Entry) ∈ xs := by
  unfold entries at out
  split at out
  · rename_i yes
    cases out
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    obtain ⟨tag,cap⟩ := yes
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    have small : j < r.k := by
      by_contra! h
      have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) (by omega : r.k+1 ≤ j+1))
      omega
    have peq : 2^j*(2*r.w)-1=p := by rw [tag,←mul_assoc,←pow_succ,←eq]; omega
    simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    have mem := verifyRow_sound r.k (2*r.w) r.cert j small ok.1 (peq ▸ hp)
    rw [peq] at mem
    obtain ⟨z,hz,val⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp [val,lo,hi,nf]⟩,
      by simp only [ok.2 z hz,val]⟩
  · contradiction

private def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,kept => f d kept
  | c::cs,d,kept => do
    let left ← gather f H cs d (c::kept)
    if H < 2*(c*d) then return left
    let right ← gather f H cs (c*d) kept
    return left ++ right

private theorem gather_sound {f : ℕ → List ℕ → Option (List Entry)} {H : ℕ} :
    ∀ {O : List ℕ} {d w : ℕ} {F kept : List ℕ} {xs : List Entry}, (∀ c ∈ O, 0 < c) →
      (w,F) ∈ splits O → 2*(d*w) ≤ H → gather f H O d kept = some xs →
      ∃ ys, f (d*w) (F.reverse ++ kept) = some ys ∧ ∀ e ∈ ys, e ∈ xs
  | [],d,_,_,kept,xs,_,h,_,yes => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨xs,by simpa [gather] using yes,fun _ h => h⟩
  | c::cs,d,_,_,kept,xs,pos,h,le,yes => by
    have ps : ∀ z ∈ cs, 0 < z := fun z hz => pos z (List.mem_cons_of_mem c hz)
    cases el : gather f H cs d (c::kept) with
    | none => simp [gather,el] at yes
    | some left =>
      have lsub : ∀ e ∈ left, e ∈ xs := by
        by_cases cut : H < 2*(c*d)
        · simp [gather,el,cut] at yes
          exact fun e he => yes ▸ he
        · cases er : gather f H cs (c*d) kept with
          | none => simp [gather,el,cut,er] at yes
          | some right =>
            simp [gather,el,cut,er] at yes
            exact fun e he => yes ▸ List.mem_append_left _ he
      rcases List.mem_append.mp h with h|h
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        obtain ⟨ys,ey,sub⟩ := gather_sound ps hw le el
        exact ⟨ys,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ey,
          fun e he => lsub e (sub e he)⟩
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        have hv : 0 < v := by
          have rhs : cs.prod = v*W.prod := (split_resources hw).2
          apply Nat.pos_of_ne_zero
          intro hz
          exact (Nat.ne_of_gt (List.prod_pos ps)) (rhs.trans (by rw [hz,zero_mul]))
        have eq : d*(c*v)=(c*d)*v := by ring
        rw [eq] at le ⊢
        have low : 2*(c*d) ≤ H := (Nat.le_mul_of_pos_right _ hv).trans (by simpa only [mul_assoc] using le)
        cases er : gather f H cs (c*d) kept with
        | none => simp [gather,el,er,not_lt_of_ge low] at yes
        | some right =>
          simp [gather,el,er,not_lt_of_ge low] at yes
          obtain ⟨ys,ey,sub⟩ := gather_sound ps hw le er
          exact ⟨ys,ey,fun z hz => yes ▸ List.mem_append_right _ (sub z hz)⟩

private def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => entries (pool w) w L H kept) H O 1 []

private theorem gather_agree {f : ℕ → List ℕ → Option (List Entry)} (H : ℕ)
    (leaf : ∀ w kept xs, f w kept = some xs → ∀ e ∈ xs, e.j = jump e.p) :
    ∀ O d kept xs, gather f H O d kept = some xs → ∀ e ∈ xs, e.j = jump e.p
  | [],d,kept,xs,yes => leaf d kept xs yes
  | c::cs,d,kept,xs,yes => by
    intro e he
    cases el : gather f H cs d (c::kept) with
    | none => simp [gather,el] at yes
    | some l =>
      by_cases small : H < 2*(c*d)
      · simp [gather,el,small] at yes
        exact gather_agree H leaf cs d (c::kept) l el e (yes.symm ▸ he)
      · cases er : gather f H cs (c*d) kept with
        | none => simp [gather,el,small,er] at yes
        | some r =>
          simp [gather,el,small,er] at yes
          rw [←yes] at he
          exact (List.mem_append.mp he).elim (gather_agree H leaf cs d (c::kept) l el e)
            (gather_agree H leaf cs (c*d) kept r er e)

private theorem collect_agree {pool : ℕ → RowData} (ok : ∀ w, (pool w).valid = true)
    {L H : ℕ} {O : List ℕ} {xs : List Entry} (yes : collect pool L H O = some xs) :
    ∀ e ∈ xs, e.j = jump e.p := by
  apply gather_agree H _ O 1 [] xs yes
  intro w kept ys out
  unfold entries at out
  split at out
  · cases out
    intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    have val := ok w
    simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at val
    exact val.2 z (List.mem_filter.mp hz).1
  · contradiction

private theorem collect_complete {pool : ℕ → RowData} (valid : ∀ w, (pool w).valid = true)
    {O F : List ℕ} {L H p i w : ℕ} {xs : List Entry} (pos : ∀ c ∈ O, 0 < c)
    (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (yes : collect pool L H O = some xs) :
    (⟨p,w,F.reverse,jump p⟩ : Entry) ∈ xs := by
  have b := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
  simp only [pow_one] at b
  have le : 2*(1*w) ≤ H := by simp only [one_mul]; omega
  obtain ⟨ys,ey,sub⟩ := gather_sound pos sp le yes
  simp only [one_mul,List.append_nil] at ey
  exact sub _ (entries_complete (valid w) ip eq hp lo hi nf ey)
private theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := chain_one (ok q (by simp))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
    by_cases present : q ∈ qs.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
      exact rest.trans (le_mul_of_one_le_left pos hq)
    · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

private theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

private theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^64*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^64+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
  classical
  have rtail := roots_bound s high qs.toFinset (fun q hq => cp q (List.mem_toFinset.mp hq))
    (fun q hq hh hn => List.mem_toFinset.mpr (cover q hq hh hn))
  have hH : (5:ℚ) ≤ H := by exact_mod_cast high
  have nonneg : 0 ≤ weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3)) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _) (div_nonneg (by linarith) (by linarith))
  have tail := rtail.trans (mul_le_mul_of_nonneg_right (weight_list qs cp) nonneg)
  have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
    have : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←prodR] at near
  have near' : 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ posR
    norm_num [mul_assoc] at near ⊢
    exact near
  have total := near'.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have dp : 0 < (qs.map (fun q => jump q*q-1)).prod := List.prod_pos (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hpos := (Nat.le_mul_of_pos_left x (jump_pos x)).trans' (cp x hx)
    omega)
  let num := (qs.map (fun q => jump q*(q+1))).prod
  let den := (qs.map (fun q => jump q*q-1)).prod
  have dpos : (0:ℚ) < den := by exact_mod_cast dp
  have h1 : (0:ℚ) < (H:ℚ)-1 := by linarith
  have h3 : (0:ℚ) < (H:ℚ)-3 := by linarith
  rw [weight_quotient qs cp] at total
  change 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^64*A*(H-1)^O.length*(H-3)*den ≤ (2^64+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]
private def descending (a b : Entry) : Prop := b.p ≤ a.p
private instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
private instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
private instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

private def sweep (test : Entry → Bool) (U : ℕ) : List Entry → ℕ → ℕ → Bool
  | [],_,_ => true
  | e::es,X,Y =>
    let X' := X*(e.j*e.p-1)
    let Y' := Y*(e.j*(e.p+1))
    (decide (U ≤ e.p) || decide (Y' < X') || test e) && sweep test U es X' Y'

private def lowerProd (xs : List Entry) := (xs.map (fun z => z.j*z.p-1)).prod
private def upperProd (xs : List Entry) := (xs.map (fun z => z.j*(z.p+1))).prod

private theorem sweep_find {test : Entry → Bool} {U : ℕ} {e : Entry} (hi : e.p < U) :
    ∀ {xs X Y}, e ∈ xs → (∀ a b, xs = a ++ e::b →
      X*lowerProd (e::a) ≤ Y*upperProd (e::a)) → sweep test U xs X Y = true → test e = true
  | [],_,_,h,_,_ => by simp at h
  | z::zs,X,Y,mem,bound,yes => by
    simp only [sweep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at yes
    rcases List.mem_cons.mp mem with eq|inTail
    · subst z
      have ok := bound [] zs rfl
      simp only [lowerProd,upperProd,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one] at ok
      exact yes.1.resolve_left (fun bad => bad.elim (not_le_of_gt hi) (not_lt_of_ge ok))
    · apply sweep_find hi inTail _ yes.2
      intro a b eq
      have lend := bound (z::a) b (by simpa only [List.cons_append,List.cons.injEq,true_and] using eq)
      simpa only [lowerProd,upperProd,List.map_cons,List.prod_cons,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lend

private theorem sorted_reach {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (e : Entry) (low : 2 ≤ e.p)
    (cs : List Entry) (agree : ∀ z ∈ cs, z.j=jump z.p) (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) →
      e.p ≤ q ∧ ∃ z ∈ cs, z.p=q) :
    ∀ a b, cs.insertionSort descending = a ++ e::b →
      (2^64*A*(H-1)^O.length*(H-3))*lowerProd (e::a) ≤
      ((2^64+1)*B*(H+1)^(O.length+1))*upperProd (e::a) := by
  intro a b eq
  have sorted := List.pairwise_insertionSort descending cs
  rw [eq] at sorted
  obtain ⟨_,right,cross⟩ := List.pairwise_append.mp sorted
  have pa : ∀ z ∈ a, e.p ≤ z.p := fun z hz => cross z hz e (by simp)
  have rightOrder := (List.pairwise_cons.mp right).1
  let qs := (e::a).map Entry.p
  have qlow : ∀ q ∈ qs, 2 ≤ q := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    rcases List.mem_cons.mp hz with rfl|rest
    · exact low
    · exact low.trans (pa _ rest)
  have qc : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := by
    intro q hq hh hn
    obtain ⟨le,z,hz,eqz⟩ := cover q hq hh hn
    have hz' := (List.perm_insertionSort descending cs).mem_iff.mpr hz
    rw [eq] at hz'
    rcases List.mem_append.mp hz' with first|rest
    · exact List.mem_map.mpr ⟨z,List.mem_cons_of_mem _ first,eqz⟩
    rcases List.mem_cons.mp rest with he|last
    · exact List.mem_map.mpr ⟨e,by simp,he ▸ eqz⟩
    · have zle := rightOrder z last
      exact List.mem_map.mpr ⟨e,by simp,le_antisymm le (eqz ▸ zle)⟩
  have correct (z : Entry) (hz : z ∈ e::a) : z.j=jump z.p := by
    apply agree z
    apply (List.perm_insertionSort descending cs).mem_iff.mp
    rw [eq]
    rcases List.mem_cons.mp hz with hz|hz
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl hz))
    · exact List.mem_append_left _ hz
  have minus : ((e::a).map (fun z => z.j*z.p-1)) = (e::a).map (fun z => jump z.p*z.p-1) :=
    List.map_congr_left (fun z hz => by rw [correct z hz])
  have plus : ((e::a).map (fun z => z.j*(z.p+1))) = (e::a).map (fun z => jump z.p*(z.p+1)) :=
    List.map_congr_left (fun z hz => by rw [correct z hz])
  have h := reach_numbers s high qs qlow qc
  simp only [lowerProd,upperProd,minus,plus]
  simpa only [qs,List.map_map,Function.comp_def] using h
private def ordered (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0,_,_,_ => false
  | k+1,N,t,O =>
    if cut N t O then true else
      let A := 3*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      let X := 2^64*A*(H-1)^O.length*(H-3)
      let Y := (2^64+1)*B*(H+1)^(O.length+1)
      decide (B*(2^64+1) < A*2^64) && (decide (U ≤ L) ||
        match collect pool L H O with
        | none => false
        | some cs => sweep (fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (cs.insertionSort descending) X Y)

private theorem ordered_sound (pool : ℕ → RowData) (valid : ∀ w, (pool w).valid = true)
    (cut : ℕ → ℕ → List ℕ → Bool) (closed : ∀ N t O, cut N t O = true → Dead N t O) :
    ∀ k N t O, ordered pool cut k N t O = true → Dead N t O
  | 0,_,_,_,h => by simp [ordered] at h
  | k+1,N,t,O,h => by
    intro R s
    by_cases done : cut N t O = true
    · exact closed N t O done R s
    let A := 3*O.prod
    let B := 2^t
    let U := cutoff A B O.length
    let L := max N (B/(A-B)+1)
    let H := 8*U
    simp only [ordered,if_neg done,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨margin,run⟩ := h
    obtain ⟨z,hz,hzU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
    let p := R.min' ⟨z,hz⟩
    have hp : p ∈ R := R.min'_mem _
    have least : ∀ q ∈ R, p ≤ q := fun q hq => R.min'_le q hq
    have hi : p < U := (least z hz).trans_lt hzU
    have lb : ∀ q ∈ R, L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
    have hU : 4 ≤ U := Nat.le_add_right 4 _
    have high : 5 ≤ H := by dsimp only [H]; omega
    have uH : U ≤ H := by dsimp only [H]; omega
    have pass := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
    change (match collect pool L H O with
      | none => false
      | some cs => sweep (fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (cs.insertionSort descending) (2^64*A*(H-1)^O.length*(H-3)) ((2^64+1)*B*(H+1)^(O.length+1))) = true at pass
    cases ec : collect pool L H O with
    | none => simp [ec] at pass
    | some cs =>
      rw [ec] at pass
      have pos : ∀ c ∈ O, 0<c := fun c h => (s.reserves c h).pos
      have free : ∀ q ∈ R, q ∉ fixed := fun q h hq => s.absent q hq h
      have cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → p ≤ q ∧ ∃ z ∈ cs, z.p=q := by
        intro q hq hh hn
        obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq hn
        have he := collect_complete valid pos sp ip eq (s.primes q hq).1 (lb q hq) hh (free q hq) ec
        exact ⟨least q hq,_,he,rfl⟩
      obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
      have he := collect_complete valid pos sp ip eq (s.primes p hp).1 (lb p hp) (hi.trans_le uH) (free p hp) ec
      let e : Entry := ⟨p,w,F.reverse,jump p⟩
      have reach := sorted_reach s high e (s.primes p hp).1.two_le cs (collect_agree valid ec) cover
      have recur := sweep_find (e:=e) hi ((List.perm_insertionSort descending cs).mem_iff.mpr he) reach pass
      exact ordered_sound pool valid cut closed k _ _ _ recur _ (next_dyadic s hp least sp eq)


private inductive RowTree where
  | x
  | n (row : RowData) (left right : RowTree)

private def RowTree.valid : RowTree → Bool
  | .x => true
  | .n r l h => r.valid && l.valid && h.valid

private def RowTree.seek (w : ℕ) : RowTree → RowData
  | .x => default
  | .n r l h => if w = r.w then r else if w < r.w then l.seek w else h.seek w

private theorem RowTree.seek_valid (w : ℕ) : ∀ t : RowTree, t.valid = true → (t.seek w).valid = true
  | .x,_ => rfl
  | .n r l h,yes => by
    simp only [RowTree.valid,Bool.and_eq_true] at yes
    unfold RowTree.seek
    split
    · exact yes.1.1
    · split
      · exact l.seek_valid w yes.1.2
      · exact h.seek_valid w yes.2

private structure GoodTree where
  tree : RowTree
  valid : tree.valid = true

private def GoodTree.join (r : RowData) (l h : GoodTree) (hr : r.valid = true) : GoodTree :=
  ⟨.n r l.tree h.tree, by simp only [RowTree.valid,hr,l.valid,h.valid,Bool.and_true]⟩


/-- Rows are stored flat as `w, k, cert, n, hit₁, …, hitₙ`. -/
private def decode : ℕ → List ℕ → List RowData
  | 0, _ => []
  | f+1, w :: k :: c :: n :: rest => ⟨w,k,rest.take n,c⟩ :: decode f (rest.drop n)
  | _+1, _ => []

/-- A balanced search tree over a sorted list of rows. -/
private def build : ℕ → List RowData → RowTree
  | 0, _ => .x
  | f+1, rs => match rs.drop (rs.length/2) with
    | [] => .x
    | r :: hs => .n r (build f (rs.take (rs.length/2))) (build f hs)

private def rows (xs : List ℕ) : RowTree := build 24 (decode xs.length xs)



private def keepHit (w L H z : ℕ) : Bool :=
  Nat.ble L (hitPrime w z) && Nat.blt (hitPrime w z) H &&
    (Nat.blt 547 (hitPrime w z) || !(Nat.beq (hitPrime w z) 137 || Nat.beq (hitPrime w z) 547))

private noncomputable def hitsF (rw w L H : ℕ) (kept : List ℕ) (hs : List ℕ) : List Entry :=
  List.rec (motive := fun _ => List Entry) [] (fun z _ ih =>
       cond (keepHit rw L H z) (⟨hitPrime rw z, w, kept, hitJump z⟩ :: ih) ih) hs

private noncomputable def entF (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  cond (Nat.beq r.w w && Nat.blt H (2^(r.k+1)*w)) (some (hitsF r.w w L H kept r.hits)) none

private noncomputable def appF (xs ys : List Entry) : List Entry :=
  List.rec (motive := fun _ => List Entry) ys (fun x _ ih => x :: ih) xs

private noncomputable def gatherF (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) (O : List ℕ) : ℕ → List ℕ → Option (List Entry) :=
  List.rec (motive := fun _ => ℕ → List ℕ → Option (List Entry)) (fun d kept => f d kept)
    (fun c _ ih d kept => Option.rec none (fun left =>
        cond (Nat.blt H (2*(c*d))) (some left)
          (Option.rec none (fun right => some (appF left right)) (ih (c*d) kept))) (ih d (c::kept))) O

private noncomputable def collectF (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gatherF (fun w kept => entF (pool w) w L H kept) H O 1 []

private noncomputable def insF (e : Entry) (xs : List Entry) : List Entry :=
  List.rec (motive := fun _ => List Entry) [e] (fun b bs ih => cond (Nat.ble b.p e.p) (e :: b :: bs) (b :: ih)) xs

private noncomputable def sortF (xs : List Entry) : List Entry :=
  List.rec (motive := fun _ => List Entry) [] (fun a _ ih => insF a ih) xs

private noncomputable def sweepF (test : Entry → Bool) (U : ℕ) (xs : List Entry) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun e _ ih X Y =>
      (fun X' Y' => (Nat.ble U e.p || Nat.blt Y' X' || test e) && ih X' Y')
        (X*(e.j*e.p-1)) (Y*(e.j*(e.p+1)))) xs

private noncomputable def prodF (O : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 1 (fun a _ ih => a*ih) O
private noncomputable def lenF (O : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => ih+1) O

private noncomputable def orderedF (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : ℕ) : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool) (fun _ _ _ => false)
    (fun _ ih N t O => cut N t O ||
      (fun A B e => (fun U L => (fun H =>
        Nat.blt (B*(2^64+1)) (A*2^64) && (Nat.ble U L ||
          Option.rec false (fun cs => sweepF (fun e => ih (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
             U (sortF cs) (2^64*A*(H-1)^e*(H-3)) ((2^64+1)*B*(H+1)^(e+1)))
           (collectF pool L H O))) (8*U))
        (cutoff A B e) (max N (B/(A-B)+1)))
      (3*prodF O) (2^t) (lenF O)) k


private theorem blt_dec (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]
private theorem ble_dec (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]
private theorem beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

private theorem hitsF_eq (rw w L H : ℕ) (kept hs : List ℕ) :
    hitsF rw w L H kept hs = (hs.filter (fun z => let p := hitPrime rw z;
      decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)))).map
      (fun z => (⟨hitPrime rw z,w,kept,hitJump z⟩ : Entry)) := by
  induction hs with
  | nil => rfl
  | cons z zs ih =>
    have key : keepHit rw L H z = (decide (L ≤ hitPrime rw z ∧ hitPrime rw z < H) &&
        (decide (547 < hitPrime rw z) || decide (hitPrime rw z ∉ fixed))) := by
      simp only [keepHit, fixed, Finset.mem_insert, Finset.mem_singleton, blt_dec, ble_dec, beq_dec]
      simp only [Bool.decide_and, Bool.decide_or, Bool.not_or, decide_not]
    simp only [hitsF] at ih ⊢
    rw [List.filter_cons]
    rw [key]
    split
    · rename_i hk; simp only [hk, cond_true, List.map_cons, ih]
    · rename_i hk; simp only [Bool.not_eq_true] at hk; simp only [hk, cond_false, ih]

private theorem entF_eq (r : RowData) (w L H : ℕ) (kept : List ℕ) : entF r w L H kept = entries r w L H kept := by
  unfold entF entries
  rw [hitsF_eq]
  simp only [blt_dec, beq_dec, Bool.cond_eq_ite, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]

private theorem appF_eq (xs ys : List Entry) : appF xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [appF] at ih ⊢; simp [ih]

private theorem gatherF_eq (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    ∀ (O : List ℕ) (d : ℕ) (kept : List ℕ), gatherF f H O d kept = gather f H O d kept
  | [], d, kept => rfl
  | c::cs, d, kept => by
    have ih := gatherF_eq f H cs
    simp only [gatherF] at ih ⊢
    rw [gather, ih, ih]
    cases gather f H cs d (c::kept) with
    | none => rfl
    | some left =>
      simp only [blt_dec, Bool.cond_decide]
      by_cases hc : H < 2*(c*d)
      · simp [hc]
      · simp only [hc, if_false]
        cases gather f H cs (c*d) kept with
        | none => rfl
        | some right => simp [appF_eq]

private theorem collectF_eq (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) :
    collectF pool L H O = collect pool L H O := by
  unfold collectF collect
  rw [gatherF_eq]
  simp only [entF_eq]

private theorem insF_eq (e : Entry) (xs : List Entry) : insF e xs = xs.orderedInsert descending e := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [insF] at ih ⊢
    rw [List.orderedInsert_cons, ← ih]
    simp only [ble_dec, Bool.cond_decide, descending]

private theorem sortF_eq (xs : List Entry) : sortF xs = xs.insertionSort descending := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sortF] at ih ⊢
    rw [List.insertionSort_cons, ← ih, insF_eq]

private theorem sweepF_eq (test : Entry → Bool) (U : ℕ) :
    ∀ (xs : List Entry) (X Y : ℕ), sweepF test U xs X Y = sweep test U xs X Y
  | [], X, Y => rfl
  | e::es, X, Y => by
    have ih := sweepF_eq test U es
    simp only [sweepF] at ih ⊢
    rw [sweep, ih]
    simp only [ble_dec, blt_dec]

private theorem prodF_eq (O : List ℕ) : prodF O = O.prod := by
  induction O with
  | nil => rfl
  | cons a as ih => simp only [prodF] at ih ⊢; simp [ih]

private theorem lenF_eq (O : List ℕ) : lenF O = O.length := by
  induction O with
  | nil => rfl
  | cons a as ih => simp only [lenF] at ih ⊢; simp [ih]

private theorem orderedF_eq (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) :
    ∀ (k N t : ℕ) (O : List ℕ), orderedF pool cut k N t O = ordered pool cut k N t O
  | 0, N, t, O => rfl
  | k+1, N, t, O => by
    have ih := orderedF_eq pool cut k
    simp only [orderedF] at ih ⊢
    rw [ordered]
    simp only [ih]
    simp only [prodF_eq, lenF_eq, collectF_eq, ble_dec, blt_dec]
    by_cases hc : cut N t O = true
    · simp [hc]
    · simp only [hc, Bool.false_or]
      congr 1
      congr 1
      cases collect pool _ _ O with
      | none => rfl
      | some cs => simp only [sortF_eq, sweepF_eq]


/-- Row tables: a search tree whose leaves hold a few rows stored flat as `w, k, cert, n, hit₁, …, hitₙ`. -/
private inductive FTree where
  | leaf (f : ℕ) (xs : List ℕ)
  | node (r : RowData) (l h : FTree)

private noncomputable def dropF (n : ℕ) (xs : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun xs => xs) (fun _ ih xs => ih xs.tail) n xs

private noncomputable def scanF (w f : ℕ) : List ℕ → RowData :=
  Nat.rec (motive := fun _ => List ℕ → RowData) (fun _ => default)
    (fun _ ih xs => match xs with
      | a :: k :: c :: n :: rest => cond (Nat.beq w a) ⟨a,k,rest.take n,c⟩ (ih (dropF n rest))
      | _ => default) f

private noncomputable def validFlat (f : ℕ) : List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun _ ih xs => match xs with
      | a :: k :: c :: n :: rest => RowData.valid ⟨a,k,rest.take n,c⟩ && ih (dropF n rest)
      | _ => true) f

private theorem default_valid : (default : RowData).valid = true := rfl

private theorem scanF_valid (w : ℕ) : ∀ (f : ℕ) (xs : List ℕ), validFlat f xs = true → (scanF w f xs).valid = true
  | 0, _, _ => default_valid
  | f+1, xs, h => by
    rcases xs with _ | ⟨a, _ | ⟨k, _ | ⟨c, _ | ⟨n, rest⟩⟩⟩⟩
    · exact default_valid
    · exact default_valid
    · exact default_valid
    · exact default_valid
    · change (RowData.valid ⟨a,k,rest.take n,c⟩ && validFlat f (dropF n rest)) = true at h
      change (cond (Nat.beq w a) ⟨a,k,rest.take n,c⟩ (scanF w f (dropF n rest))).valid = true
      rw [Bool.and_eq_true] at h
      cases Nat.beq w a
      · exact scanF_valid w f _ h.2
      · exact h.1

private noncomputable def seekT (t : FTree) : ℕ → RowData :=
  FTree.rec (motive := fun _ => ℕ → RowData) (fun f xs w => scanF w f xs)
    (fun r _ _ il ih w => cond (Nat.beq w r.w) r (cond (Nat.blt w r.w) (il w) (ih w))) t

private noncomputable def validT (t : FTree) : Bool :=
  FTree.rec (motive := fun _ => Bool) (fun f xs => validFlat f xs) (fun r _ _ il ih => r.valid && il && ih) t

private theorem seekT_valid (w : ℕ) (t : FTree) (ok : validT t = true) : (seekT t w).valid = true := by
  induction t with
  | leaf f xs => exact scanF_valid w f xs ok
  | node r l h il ih =>
    change (r.valid && validT l && validT h) = true at ok
    change (cond (Nat.beq w r.w) r (cond (Nat.blt w r.w) (seekT l w) (seekT h w))).valid = true
    simp only [Bool.and_eq_true] at ok
    cases Nat.beq w r.w
    · cases Nat.blt w r.w
      · exact ih ok.2
      · exact il ok.1.2
    · exact ok.1.1

private structure GoodF where
  t : FTree
  ok : validT t = true

private def GoodF.join (r : RowData) (l h : GoodF) (hr : r.valid = true) : GoodF :=
  ⟨.node r l.t h.t, by
    change (r.valid && validT l.t && validT h.t) = true
    simp only [hr, l.ok, h.ok, Bool.and_self]⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab62 : GoodF := ⟨(.node ⟨7459313197213,1,[],0⟩ (.node ⟨2593596032569,2,[],0⟩ (.leaf 7 [1626053860279,1,41691,0,2084519499031,1,0,0,2091256500481,1,0,0,2198745383689,1,0,0,2199001759777,1,0,0,2374607972161,3,0,1,3,2377783088203,1,0,0]) (.leaf 7 [2805041029459,7,239203,1,19,2805062433457,1,0,0,3457928250709,1,0,0,3866343016513,3,0,0,4150347694081,4,0,0,4604290341439,3,0,0,5187205780033,9,0,0])) (.node ⟨23636524138453,4,[],0⟩ (.leaf 7 [8382720507937,2,0,0,9499600570723,1,0,0,9646489742881,4,0,2,3,11,10291491260353,1,0,0,10292127344833,1,0,0,10374493498657,1,0,0,15344648719201,2,0,0]) (.leaf 7 [35184094183423,8,0,0,56617720610713,2,0,0,72522936444313,1,0,0,132367162121377,6,0,0,199543233041281,6,0,1,8,839194547688481,2,0,0,1327765468474657,3,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab61 : GoodF := ⟨(.node ⟨704106179071,7,[],61173⟩ (.node ⟨549686607871,9,[],21739742459865⟩ (.leaf 8 [409713834307,6,0,0,409765417729,4,210673,0,414349019659,3,61055,0,438389399191,1,0,0,441788876833,5,0,0,455521953529,3,2013716855111,0,479520272479,5,0,0,518728415551,3,0,1,3]) (.leaf 7 [578129214503,1,0,0,593653474123,2,0,0,593656068139,3,0,1,3,643338946111,1,685907,0,648319239283,5,0,0,648396548161,4,0,0,684157683623,1,0,0])) (.node ⟨1045754908801,2,[3],0⟩ (.leaf 7 [776861592853,1,0,0,813026930161,1,0,0,871288497643,2,0,0,883576068163,6,0,0,883687311361,4,388075,0,1034118454111,4,0,0,1045623263683,1,0,0]) (.leaf 7 [1091133981709,2,0,0,1099364566081,1,0,0,1219766173699,1,0,0,1233411030433,13,0,0,1252927831381,1,0,0,1317333523201,4,16186325,0,1427401621537,1,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab60 : GoodF := GoodF.join ⟨1558743638623,2,[],0⟩ tab61 tab62 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab59 : GoodF := ⟨(.node ⟨272730423169,7,[],97239⟩ (.node ⟨203282410553,3,[],0⟩ (.leaf 8 [163000801459,11,66025175137,0,170832668833,2,0,0,175294332469,4,0,0,179808327221,3,0,0,179830965287,3,0,0,183207184387,1,0,0,203256732551,2,0,0,203282322797,2,0,0]) (.leaf 7 [204857307937,5,0,0,208479990583,3,0,0,210121564489,2,0,0,221190182809,1,0,0,221190815641,5,3318509,1,10,245083837343,2,0,0,260563594273,7,0,0])) (.node ⟨296863367167,7,[],0⟩ (.leaf 7 [274842181897,6,0,1,19,274842255427,3,0,0,274842517603,3,97513,0,274842779647,15,29177677,0,274842779713,7,0,0,290034141113,2,0,0,296862550603,2,0,0]) (.leaf 7 [303829579843,1,0,0,304904028193,3,0,0,310720272937,3,0,0,321628979677,5,0,2,3,18,321669473119,2,0,0,324161491327,9,914127,1,34,324270030697,4,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab58 : GoodF := ⟨(.node ⟨122258976769,2,[],0⟩ (.node ⟨108060885313,4,[],0⟩ (.leaf 8 [88905367921,2,0,0,89904335111,4,0,0,91608668149,1,0,0,91608668191,4,0,0,91620196363,3,292325,0,92341532629,2,0,0,92341796821,6,0,0,92341796863,7,0,0]) (.leaf 7 [108898000993,3,0,1,10,108911711371,5,226521,1,0,108920748913,4,0,0,108933632341,1,0,0,110580750403,3,0,0,116551805759,3,0,0,120824005663,9,273275,0])) (.node ⟨141646360243,11,[],0⟩ (.leaf 7 [130451596153,1,0,0,136364134561,9,585305,1,35,137420996737,1,25435,0,137421389857,7,0,1,2,137421905953,2,0,0,137437872127,7,0,0,141174983233,5,0,0]) (.leaf 7 [143884181281,4,0,1,3,148431056419,4,27845,0,152471338937,3,0,0,154514663971,2,0,0,160814796607,1,0,0,162080470177,2,0,0,162099948643,3,0,1,11]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab57 : GoodF := GoodF.join ⟨162100180777,7,[],24955⟩ tab58 tab59 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab56 : GoodF := GoodF.join ⟨350632804201,2,[3],0⟩ tab57 tab60 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab55 : GoodF := ⟨(.node ⟨72266194687,4,[3],0⟩ (.node ⟨62175660193,3,[10],0⟩ (.leaf 8 [54449104363,1,0,0,54460375093,3,0,0,54792103141,4,0,1,11,54799001527,4,0,0,55293074593,2,0,0,55297281121,7,967559766783991,1,24,58279637231,2,0,0,62171436673,2,5,0]) (.leaf 7 [64719455113,2,0,0,65233512313,12,59203,0,65359324993,5,0,0,65490247681,3,0,0,68182084489,2,0,0,68710170691,5,29121,0,70587713347,5,0,1,19])) (.node ⟨75630412111,4,[],0⟩ (.leaf 7 [72513161881,2,0,0,73636038529,1,0,0,74206507321,7,0,1,8,74206768609,1,0,0,74216112127,6,0,0,74296934689,1,0,0,75373593601,2,0,0]) (.leaf 7 [76235067353,1,0,0,80416936063,8,3,0,81050571073,4,0,0,81066887857,7,0,0,81690268927,3,0,0,85524584381,1,0,0,87533700607,5,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab54 : GoodF := ⟨(.node ⟨37686273847,2,[],0⟩ (.node ⟨36249852061,9,[19],24931⟩ (.leaf 8 [30631805693,5,0,1,15,30635662271,5,0,0,31088082793,4,0,1,9,32420750521,5,434941,0,32424591361,6,0,0,32679903103,11,58552805,1,27,34355150881,2,0,0,35850807521,5,0,0]) (.leaf 7 [36254254657,10,28111,0,36256508621,2,0,0,36818015137,2,0,0,36862711009,2,0,0,37107924991,7,391,1,19,37107949897,1,0,0,37152968191,6,59377,0])) (.node ⟨40517633593,4,[],73965⟩ (.leaf 7 [37815206053,7,1013875,0,37819741607,5,0,0,37820006647,6,13,0,38117543297,5,0,1,7,38543818099,6,0,0,38633439331,3,322519,0,38633729161,4,0,0]) (.leaf 7 [40750129591,3,0,0,43565398777,2,29763,0,43766690881,3,0,0,43829023081,4,0,0,44001097243,3,0,1,11,44606594047,5,0,0,46170533749,1,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab53 : GoodF := GoodF.join ⟨54030517537,5,[],0⟩ tab54 tab55 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab52 : GoodF := ⟨(.node ⟨19271916841,2,[],30327⟩ (.node ⟨18409072219,2,[],25063⟩ (.leaf 8 [16340961631,11,0,0,17176674313,3,0,0,17648053561,4,3,0,17985515591,6,0,0,18066548671,7,3514763,0,18127127329,7,0,2,0,19,18128167381,4,0,2,2,10,18128271599,1,0,0]) (.leaf 7 [18551656969,6,11,0,18553992643,7,0,0,18576572407,10,0,1,19,18907603027,7,191445,1,3,18910003201,4,425445,0,19055411203,1,0,0,19165888897,4,0,1,2])) (.node ⟨23085272701,7,[],30933⟩ (.leaf 7 [19316801407,7,0,0,19316827963,2,0,0,20258824987,1,0,0,20260053523,1,0,0,20262523201,8,0,0,21712460893,6,0,0,22904913931,6,0,1,16]) (.leaf 7 [25320816643,2,0,0,25518621151,4,0,1,3,26265193249,2,0,0,27015064459,7,112227,0,27233408053,13,6311952261,1,11,27399536767,19,0,1,19,27610224643,4,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab51 : GoodF := ⟨(.node ⟨12802849027,1,[],0⟩ (.node ⟨10892636203,7,[],0⟩ (.leaf 8 [9560747071,4,0,0,9636023713,9,0,0,9658414057,1,0,0,9658432327,7,31,0,10130030857,1,0,1,3,10130090083,5,0,0,10133361001,6,420175,0,10593533803,9,8790464062339,0]) (.leaf 7 [10893324601,1,0,0,10957255807,6,4077899,1,2,10978404949,2,0,0,11450433667,1,0,0,11451132673,1,0,0,12138462389,6,0,0,12179939641,7,0,1,8])) (.node ⟨16158109609,5,[],0⟩ (.leaf 7 [12805109363,6,143827,0,13507532251,3,0,0,13615093633,5,0,0,13615126249,2,0,0,13805955073,10,0,0,13807621609,1,588247,0,13822725247,5,0,1,3]) (.leaf 7 [16213220071,1,123615,0,16306496191,5,0,1,3,16308455869,5,189505,0,16337949601,6,0,0,16337956993,1,0,0,16338015769,4,0,0,16339913059,8,3,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab50 : GoodF := GoodF.join ⟨16340879329,4,[],0⟩ tab51 tab52 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab49 : GoodF := GoodF.join ⟨27615079441,4,[],0⟩ tab50 tab53 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab48 : GoodF := GoodF.join ⟨87657532309,1,[],0⟩ tab49 tab56 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab47 : GoodF := ⟨(.node ⟨8168935843,2,[],0⟩ (.node ⟨6808384489,6,[],0⟩ (.leaf 8 [6089584019,7,0,0,6352579243,4,0,0,6379618783,1,0,0,6402599509,3,5619347,0,6489237973,5,0,0,6565521181,2,106879,0,6753766147,2,0,1,3,6807566371,6,21323711275655,0]) (.leaf 7 [6911675521,5,112609,0,6912160153,4,241,0,7226052859,10,0,0,7658871743,1,0,0,8106610279,2,0,0,8142664993,11,0,1,43,8154251113,8,0,0])) (.node ⟨9062465063,1,[],0⟩ (.leaf 7 [8169964321,1,0,0,8170488121,5,0,1,19,8522760577,4,0,0,8522760703,6,0,0,8588345347,2,0,0,8588877823,11,408941,0,8979949183,6,0,0]) (.leaf 7 [9204531883,3,0,0,9204536521,7,308443,1,10,9204537301,3,0,0,9215677657,5,0,0,9275846179,3,0,0,9275873377,2,0,0,9287116849,5,349,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab46 : GoodF := ⟨(.node ⟨4764692921,3,[],0⟩ (.node ⟨4643571763,6,[],0⟩ (.leaf 8 [4294434817,5,32073,0,4411734253,2,0,0,4496669209,2,0,0,4532041967,1,0,0,4602264481,1,37,0,4637641291,1,0,0,4638471619,1,0,0,4643568001,6,0,0]) (.leaf 7 [4643576089,1,0,0,4644129817,7,479629177707,0,4710218167,8,0,1,17,4726900757,8,0,3,4,15,31,4727468701,1,0,0,4727495879,8,0,0,4727500831,9,0,2,8,32])) (.node ⟨5344984583,1,[],0⟩ (.leaf 7 [4829216617,6,0,1,3,5065656163,9,0,1,27,5065660993,10,0,0,5066679217,6,193529,0,5105606419,1,0,0,5296766977,8,27241,1,19,5304481891,1,0,0]) (.leaf 7 [5446669849,7,0,1,27,5470820899,2,0,0,5500137163,3,0,0,5557263721,7,321653,0,5557263871,6,48343,0,5619723553,8,0,2,11,27,5725566337,1,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab45 : GoodF := GoodF.join ⟨5726257153,3,[],0⟩ tab46 tab47 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab44 : GoodF := ⟨(.node ⟨3294101401,16,[11],0⟩ (.node ⟨2863132543,9,[27],0⟩ (.leaf 8 [2552811887,2,0,1,6,2572919513,2,0,1,7,2610912763,2,0,0,2722836967,1,0,0,2750076481,1,0,1,3,2750406979,1,0,1,2,2862770881,9,222325,1,19,2863131307,9,0,0]) (.leaf 7 [2885151361,2,0,0,2885659093,6,0,0,3016701679,10,615517,1,16,3165102763,8,0,0,3176288161,2,0,0,3176288287,7,0,0,3237103339,5,0,0])) (.node ⟨3790716313,16,[],0⟩ (.leaf 7 [3294101443,6,0,0,3376902817,1,0,0,3451885033,10,0,0,3456079201,1,0,0,3613026481,3,0,0,3642244933,3,0,0,3775750177,21,1468038811527675,1,19]) (.leaf 7 [4076612383,10,0,0,4084475713,10,0,0,4084987903,8,0,0,4093609411,2,0,1,0,4260632449,3,0,0,4260888607,7,0,0,4261379209,6,305479,1,3]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab43 : GoodF := ⟨(.node ⟨2322060511,8,[],47817⟩ (.node ⟨2130434143,13,[],0⟩ (.leaf 8 [2022482977,4,0,0,2030829187,2,0,1,3,2035651819,4,0,0,2038547263,6,0,0,2042479393,5,0,0,2042609977,9,0,1,3,2046804187,1,0,0,2046820351,6,45169,0]) (.leaf 7 [2130702241,8,0,0,2147074051,4,3,1,3,2147477503,13,0,0,2147483647,14,43097,0,2244987331,7,48589,1,11,2248174993,3,0,0,2321787709,1,0,0])) (.node ⟨2408991553,10,[27],111303⟩ (.leaf 7 [2322067123,1,0,0,2322071509,5,157639,1,3,2322071551,10,3,1,11,2363454887,2,0,0,2363734343,2,0,0,2381928377,5,0,0,2382345857,4,0,1,15]) (.leaf 7 [2409202813,3,0,0,2414304421,2,0,0,2414607931,6,0,0,2532355171,2,0,0,2532511651,13,0,2,24,40,2532830497,12,0,1,3,2533340287,13,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab42 : GoodF := GoodF.join ⟨2533354633,8,[27],0⟩ tab43 tab44 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab41 : GoodF := GoodF.join ⟨4261412863,13,[],3⟩ tab42 tab45 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab40 : GoodF := ⟨(.node ⟨1588143833,7,[],0⟩ (.node ⟨1393955993,2,[7],0⟩ (.leaf 8 [1266258241,13,224913302259,0,1266520351,8,0,1,19,1361418727,4,3975,0,1367709241,2,0,0,1369652899,1,0,1,3,1372301311,7,3945361,0,1375207381,18,0,1,35,1393947047,1,0,0]) (.leaf 7 [1431388171,6,0,0,1431557419,1,0,0,1442396833,4,0,1,11,1442576341,1,0,0,1442829181,12,0,0,1508350861,2,0,0,1582532053,18,6317907,0])) (.node ⟨1646843413,2,[],0⟩ (.leaf 7 [1588145963,4,0,0,1600446713,9,3617613,0,1600639009,3,0,0,1600648211,9,0,0,1600649887,6,0,0,1609635211,9,86337726073,0,1641574729,11,0,0]) (.leaf 7 [1647050443,2,0,0,1701886723,11,46949,0,1712158501,2,3,0,1725742939,3,591,0,1727908993,4,0,0,1728049849,2,0,0,1873128461,9,30327,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab39 : GoodF := ⟨(.node ⟨1073733343,21,[59],7⟩ (.node ⟨957365449,10,[3],418785163⟩ (.leaf 8 [844226869,6,80487,0,851044003,7,11,0,856131511,1,0,0,862871881,5,27987,0,862975579,9,189173625717,0,910561439,5,0,0,933402121,3,128759,0,949860511,4,159735,0]) (.leaf 7 [968328631,5,42359,0,971428753,2,0,0,1013148469,3,0,0,1015414657,2,0,0,1017826321,6,0,0,1023408163,2,0,0,1073602561,4,0,1,3])) (.node ⟨1191032383,10,[],14199939⟩ (.leaf 7 [1117965193,8,0,0,1150562977,14,5891403,0,1150563103,5,195,0,1151959723,9,0,0,1160889619,15,123985,1,51,1181723761,5,159185,0,1181867207,3,44799,0]) (.leaf 7 [1191172963,7,0,0,1191178927,9,0,0,1191179993,10,0,1,39,1204571611,9,0,1,10,1204572097,8,195279,0,1207294981,6,26585,0,1207304041,9,107465,1,11]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab38 : GoodF := GoodF.join ⟨1266254881,3,[1],0⟩ tab39 tab40 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab37 : GoodF := ⟨(.node ⟨687517153,3,[],0⟩ (.node ⟨628257313,12,[27],0⟩ (.leaf 8 [588777271,9,0,1,10,588856201,8,0,1,24,590813527,4,11,1,3,590938111,4,0,1,3,593492863,12,5,0,598933651,5,23,1,16,598935937,3,0,0,602286049,8,25719,1,0]) (.leaf 7 [633204001,4,31,0,633334921,5,0,1,3,633335071,19,0,1,67,641656159,5,0,0,643229641,3,0,0,662095891,3,0,1,8,683874319,1,0,1,2])) (.node ⟨791276929,5,[],0⟩ (.leaf 7 [687603583,7,0,0,696973201,4,0,1,0,700136113,6,0,1,11,715778731,3,0,1,3,721283713,2,0,0,721329463,11,3,0,721418869,10,0,1,32]) (.leaf 7 [794073017,8,240077,1,12,809342719,5,0,2,11,18,811157203,1,0,0,817029481,3,0,1,0,820839961,11,7,1,43,823519093,2,0,0,823525273,1,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab36 : GoodF := ⟨(.node ⟨505620631,2,[],0⟩ (.node ⟨432009913,3,[],0⟩ (.leaf 8 [380552443,1,0,0,380623129,7,0,0,397036501,5,0,1,19,400159763,3,0,0,405578623,1,0,0,428605663,9,0,0,431433883,11,56797330939,0,431488201,13,3500353,0]) (.leaf 7 [448327003,1,0,0,451628323,2,0,0,466723333,7,0,1,11,471966323,1,0,0,478624703,2,0,1,4,485751193,3,0,0,504940951,11,57721,0])) (.node ⟨553303489,2,[],0⟩ (.leaf 7 [510655051,11,0,2,19,35,511701181,5,42607,0,532610821,9,0,1,19,532672417,12,0,0,536866807,14,3,0,551466787,5,0,0,551501689,4,147319,0]) (.leaf 7 [562032061,3,0,1,11,562047517,5,3,1,3,566405837,9,0,2,23,31,566509081,8,0,1,19,575282761,6,0,1,11,579707209,2,3,0,579811327,12,24313483,1,19]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab35 : GoodF := GoodF.join ⟨580513459,9,[19],0⟩ tab36 tab37 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab34 : GoodF := GoodF.join ⟨844221451,4,[],0⟩ tab35 tab38 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab33 : GoodF := GoodF.join ⟨1914730897,10,[],0⟩ tab34 tab41 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab32 : GoodF := GoodF.join ⟨9421514551,1,[],0⟩ tab33 tab48 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab31 : GoodF := ⟨(.node ⟨295460863,6,[],0⟩ (.node ⟨266305411,10,[3],734291⟩ (.leaf 8 [252810391,5,0,1,3,253317121,13,0,2,40,48,254510953,1,0,0,255311743,25,5873753,1,27,255327769,7,0,1,18,255850531,3,0,0,255850591,6,0,2,0,19,255852511,12,198078164959,1,0]) (.leaf 7 [274486243,1,0,0,282289823,12,0,2,20,28,289871299,2,0,0,289905631,9,7,1,24,290223469,3,7,0,290257567,12,11,1,19,290258431,12,5256323,1,26])) (.node ⟨319102613,12,[31],0⟩ (.leaf 7 [296746159,2,3,0,297758947,8,0,1,18,297793241,12,25285,1,7,314128531,16,435149,1,58,314128657,15,0,1,3,316630843,8,0,1,11,318360949,5,0,0]) (.leaf 7 [326364091,4,0,0,326364109,1,0,0,340416409,6,0,1,11,343034521,5,3,0,343799233,4,0,0,343801813,3,0,0,357826687,7,7,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab30 : GoodF := ⟨(.node ⟨190299553,15,[],4938003153779139⟩ (.node ⟨157064329,10,[0],16065411⟩ (.leaf 8 [147730423,7,391,0,147734401,14,0,2,18,48,148354543,3,0,0,148373221,2,0,0,148879403,6,0,0,148897663,16,0,0,150912511,13,8448489124767,1,27,150912967,8,329,0]) (.leaf 7 [158315497,11,0,0,158334523,12,107617,0,170964259,14,51803,1,35,175615163,10,92094367,1,39,180353653,14,0,0,188543863,4,0,0,188824997,3,13,0])) (.node ⟨205881343,12,[],0⟩ (.leaf 7 [197818981,2,0,0,197819221,1,0,0,198476701,6,19,1,11,199376509,10,0,1,18,202788559,2,0,0,202789333,6,61897,0,204257341,2,0,1,0]) (.leaf 7 [212716957,6,0,1,2,212762623,9,389,0,214058881,18,39660679,1,26,214059007,8,0,0,215717353,12,0,0,215979979,5,42607,1,19,237465127,7,5,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab29 : GoodF := GoodF.join ⟨242874721,5,[],0⟩ tab30 tab31 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab28 : GoodF := ⟨(.node ⟨108003019,12,[],96029837214287⟩ (.node ⟨101394301,6,[],0⟩ (.leaf 8 [87807617,8,17,1,23,89456641,4,3,1,3,89456671,12,3,1,43,90144643,8,272713,0,90166183,13,0,1,9,90166399,10,454279559,0,98903533,8,0,0,99259009,17,6057715,1,19]) (.leaf 7 [101803453,6,0,0,102128701,3,26869,0,102598471,8,19,0,105550057,9,0,0,106358479,6,0,1,0,107871433,9,0,0,107990041,12,0,1,24])) (.node ⟨127926013,9,[26],0⟩ (.leaf 7 [118735033,7,5942151,0,119670713,13,217,1,28,121041079,7,0,1,11,121428613,2,0,0,127228393,7,11,1,11,127640353,7,0,0,127910473,5,0,0]) (.leaf 7 [133152769,11,41,2,19,43,133168771,11,11,1,42,137875057,6,0,0,140511911,5,3,1,4,141618233,13,233692016993,0,143820769,6,29269,0,144953257,14,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab27 : GoodF := ⟨(.node ⟨74448683,11,[14,31],0⟩ (.node ⟨70259977,3,[],0⟩ (.leaf 8 [63955267,7,23,0,63962953,7,11,1,8,63963007,9,35220867,2,2,18,66572383,18,18375045,0,66576067,20,5,1,19,66584449,15,237,0,67108351,14,10005387,1,9,70155853,17,0,1,27]) (.leaf 7 [72476629,16,243889783009,1,3,72555877,12,643,0,72564391,14,25731,2,16,32,73607041,13,177131,0,73858247,4,0,0,74177413,2,0,0,74439737,8,19,1,7])) (.node ⟨79167337,12,[],11⟩ (.leaf 7 [75281473,11,0,0,75285817,14,17,0,75447301,3,0,0,75456361,6,0,1,3,75456487,8,933,1,19,79136611,1,0,0,79157371,10,0,1,35]) (.leaf 7 [80403737,7,139493,0,83414533,1,0,0,85098763,10,0,1,27,85104223,5,0,0,85603561,12,0,1,24,85753249,4,467,0,85768789,15,14728259,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab26 : GoodF := GoodF.join ⟨87517033,8,[],0⟩ tab27 tab28 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab25 : GoodF := GoodF.join ⟨147707477,6,[],46403⟩ tab26 tab29 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab24 : GoodF := ⟨(.node ⟨49629497,8,[],33384583⟩ (.node ⟨43416601,4,[],3⟩ (.leaf 8 [37224163,13,5,1,11,37224377,15,51042759975555,0,37433377,14,0,0,39570721,8,0,1,27,39578761,18,0,1,19,40795519,7,3484555,0,42639361,3,0,1,8,42639427,4,0,0]) (.leaf 7 [43561127,15,2439,1,38,44731051,9,6791,0,45083221,13,0,0,45083263,12,0,0,45088639,13,3,0,47574899,6,0,0,49451767,12,0,1,3])) (.node ⟨53179303,6,[11],0⟩ (.leaf 7 [50011193,5,0,0,50020309,11,26623,3,11,19,35,50697193,3,0,0,50901727,8,0,1,3,51464053,2,0,0,51470233,3,0,0,53179261,9,0,1,24]) (.leaf 7 [53184163,2,0,0,53994763,6,5,0,53995063,6,0,0,54001561,6,0,1,3,54001663,15,7418309,0,59696869,5,0,0,63463297,4,403,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab23 : GoodF := ⟨(.node ⟨31977481,6,[19],3341955⟩ (.node ⟨25347313,1,[],0⟩ (.leaf 8 [22368223,16,3,2,27,59,22368253,11,486027,0,22541503,16,3971,0,22544341,17,395,0,23752423,6,0,0,24922069,15,31183016619587,1,56,25007123,6,0,0,25010143,20,13,0]) (.leaf 7 [26382091,15,26463,1,51,26789761,15,28721794837835,0,26997433,22,7,0,28456871,4,0,0,29683141,9,26221,2,10,19,30359353,4,0,1,11,31852393,11,944849499,0])) (.node ⟨34581571,4,[3],0⟩ (.leaf 7 [31981507,5,0,1,19,31981567,23,5,0,33288097,20,0,0,33292033,9,0,0,33548287,13,3,0,33554167,19,5,1,18,34581529,2,467,0]) (.leaf 7 [35077927,16,0,1,2,35354563,2,0,0,35955097,10,3,1,18,36238303,13,6316901,0,36277939,7,0,3,1,8,19,36803071,23,3,0,37093093,5,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab22 : GoodF := GoodF.join ⟨37219691,15,[22],3⟩ tab23 tab24 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab21 : GoodF := ⟨(.node ⟨15990781,13,[],194553⟩ (.node ⟨12867583,6,[],5⟩ (.leaf 8 [10854031,15,1339803253,1,32,10975961,10,415,0,11184127,17,3857302393752469705,1,0,11270773,22,70660485,2,11,43,12674293,16,5,1,59,12766801,5,0,1,11,12824809,12,0,1,8,12867523,7,3,0]) (.leaf 7 [13393927,12,0,1,19,13481563,11,82821,0,13500313,14,0,1,42,14224429,5,0,0,14700109,5,0,2,11,18,14749043,16,0,1,63,15988771,9,94343,0])) (.node ⟨18864121,10,[8],20522655⟩ (.leaf 7 [16646017,14,3,2,2,35,16777183,17,296312948869,0,17234443,8,25853,0,17290813,9,0,0,18466303,9,5,1,10,18609881,16,0,1,21,18824263,10,0,0]) (.leaf 7 [19633057,10,10563673,0,19633183,17,0,0,19791721,16,199854054692190373,2,19,27,20098483,6,0,1,11,20100881,8,3,0,20853643,6,3,0,21484993,3,0,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab20 : GoodF := ⟨(.node ⟨6741193,11,[42],3⟩ (.node ⟨6181471,10,[8,32],0⟩ (.leaf 8 [5350231,13,3385731,0,5427091,4,13,1,11,5446117,7,11,0,5469823,7,3,0,5591041,10,45277,0,5636053,16,3517315,0,5946757,1,0,0,5947243,6,0,0]) (.leaf 7 [6203569,1,0,0,6203653,11,0,1,26,6230527,12,0,1,35,6383401,6,3,2,3,10,6433303,10,5,0,6647413,13,3,1,11,6647623,9,2908799183,0])) (.node ⟨7977547,16,[],49543⟩ (.leaf 7 [6749383,8,0,1,11,7349623,15,32747,0,7403743,15,3,0,7420991,17,7,2,22,54,7589713,8,387,1,27,7589863,7,3,1,27,7951003,1,0,0]) (.leaf 7 [7995331,13,638501040219,1,16,7995391,16,11,3,3,16,42,8645407,6,0,1,3,9059551,21,14722439,3,19,58,64,9070549,16,0,3,9,16,59,9233407,18,0,0,9306041,11,0,1,7]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab19 : GoodF := GoodF.join ⟨9432061,12,[3,8,35],7⟩ tab20 tab21 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab18 : GoodF := GoodF.join ⟨21487573,5,[],0⟩ tab19 tab22 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab17 : GoodF := GoodF.join ⟨63831577,9,[19],0⟩ tab18 tab25 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab16 : GoodF := ⟨(.node ⟨3348481,9,[35],49567⟩ (.node ⟨2664841,1,[],0⟩ (.leaf 8 [2352697,6,7,0,2353033,9,3,1,11,2358007,17,0,1,3,2473453,23,3,0,2473531,2,7,0,2512619,19,1004192643,1,31,2606713,3,0,0,2659507,10,7,2,19,34]) (.leaf 7 [2664967,5,82311,0,2679961,5,7,0,2795521,13,0,4,2,17,27,43,2969053,8,180613,2,10,26,3090883,14,1836204709,0,3101467,9,11,0,3168433,7,3598211,0])) (.node ⟨4401499,2,[],0⟩ (.leaf 7 [3701923,2,0,0,3730789,2,3,0,3975913,20,901,0,4194271,21,21916419192707,2,10,58,4384519,2,37,0,4384741,10,3502979,1,8,4391279,11,3,1,30]) (.leaf 7 [4425571,22,138246446428872323,0,4494403,18,0,0,4528969,12,28263,1,43,4600447,7,3,1,19,4636663,16,3,1,26,4704907,2,0,0,4716013,12,64605,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab15 : GoodF := ⟨(.node ⟨1550881,4,[8],49549⟩ (.node ⟨1253407,4,[3],0⟩ (.leaf 8 [1132447,15,0,1,19,1163051,17,82321,0,1163263,21,643,1,27,1169797,9,408995551,0,1176583,7,5,1,27,1226947,4,13,0,1236727,17,116103,1,2,1236841,18,3496919431,0]) (.leaf 7 [1342933,1,0,0,1361567,1,3,0,1397761,8,0,2,0,16,1484557,1,0,0,1486811,10,0,1,6,1545463,9,0,0,1550797,3,0,0])) (.node ⟨1983103,6,[],5⟩ (.leaf 7 [1595779,2,0,1,2,1674241,12,387,2,0,11,1685503,25,899,0,1778089,3,3,0,1837519,5,0,0,1975231,3,19,0,1979041,21,24902104487500499425,0]) (.leaf 7 [1990633,12,0,1,43,1994623,21,0,2,27,43,2080387,12,0,1,16,2096893,21,91999,0,2161309,8,449,1,16,2192401,4,3,0,2318053,4,5253,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab14 : GoodF := GoodF.join ⟨2339443,4,[],7⟩ tab15 tab16 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab13 : GoodF := ⟨(.node ⟨685931,2,[7],0⟩ (.node ⟨566869,7,[8],0⟩ (.leaf 8 [396073,14,3,0,400801,16,508817,2,51,56,415423,5,0,0,499651,10,3587715,0,499711,14,973204219389591917,1,24,524221,27,49577,2,75,107,524287,25,11645063,2,2,16,562483,5,643,1,10]) (.leaf 7 [566911,20,3,1,35,579583,20,0,2,10,43,581561,15,505004419,0,613537,25,6192287,2,19,99,666199,7,395,0,668779,22,415,2,10,59,670069,17,6341755,1,40])) (.node ⟨824611,9,[],3⟩ (.leaf 7 [698881,7,3,1,0,699007,17,0,1,18,704383,14,389,1,43,742309,5,29319,0,781567,34,82315,1,18,797941,4,0,0,804163,10,0,1,8]) (.leaf 7 [830953,11,115079,2,11,43,843673,13,3,1,11,948733,14,389,1,9,994183,11,10461831,1,27,1040257,14,3,0,1048447,22,3,3,2,50,67,1048573,24,3,2,43,91]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab12 : GoodF := ⟨(.node ⟨147073,17,[8],7792523141⟩ (.node ⟨61849,19,[],3496560007⟩ (.leaf 8 [42733,13,643,2,10,25,48673,23,387,0,48847,8,6373843,0,50161,1,0,0,50263,15,0,0,52159,1,201,0,52321,6,49741,1,16,58433,24,134170683844260388483,0]) (.leaf 7 [71881,22,1574317507049,1,33,73537,7,647,1,0,97687,7,1411,0,104521,23,3,2,42,88,124273,13,0,1,10,131071,24,695945213,4,19,35,75,91,144271,18,81035,0])) (.node ⟨294751,22,[8,32],3⟩ (.leaf 7 [154591,27,24311934502531,1,8,167863,8,0,1,27,207733,24,50051,0,210943,22,10530435,0,262111,29,13434563356877,2,3,83,270169,14,927,1,16,283111,25,943598723,3,16,42,64]) (.leaf 7 [333121,8,407,2,8,16,335743,10,46733,0,341863,16,4741,1,59,343001,22,8475327382341,0,352213,24,19,2,27,91,387731,21,395,0,390713,7,387,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab11 : GoodF := GoodF.join ⟨390751,5,[8,19],0⟩ tab12 tab13 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab10 : GoodF := GoodF.join ⟨1106393,14,[5,55],42091⟩ tab11 tab14 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab9 : GoodF := ⟨(.node ⟨15553,28,[],815842947⟩ (.node ⟨9253,1,[],5⟩ (.leaf 8 [6331,1,11,0,6493,29,815824771,2,59,107,7313,3,0,1,4,7747,16,1428205187,2,1,51,8191,31,4844483411755907,3,2,16,24,8213,1,0,0,9017,27,3686723,4,4,12,39,60,9211,23,415,4,17,32,75,83]) (.leaf 7 [9661,14,5981059,0,10721,8,6348419,1,22,12169,16,7937910685891,4,0,34,43,59,12211,10,45443,4,3,9,18,33,13081,11,301459370371,1,0,13183,24,7752894435070373380679,0,15493,12,5251,1,24])) (.node ⟨24421,18,[],51751796943⟩ (.leaf 7 [15583,28,64781233034826465669,1,26,16381,25,44152736098696872327,1,41,17263,11,82311,1,26,19177,18,49541,0,20941,19,17270773477596525703,0,20983,14,49543,1,10,24337,7,49795,1,1]) (.leaf 7 [26101,1,0,1,1,26161,7,50061,1,0,29149,9,14729441,1,25,31231,7,0,0,34577,23,31165112598915,0,35389,26,387,4,11,19,83,89,35941,14,109699,3,0,27,51]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab8 : GoodF := ⟨(.node ⟨2483,1,[],3⟩ (.node ⟨1957,3,[],508295⟩ (.leaf 8 [1461,3,3991,1,4,1469,2,3,0,1651,3,6019,1,0,1677,1,7,0,1767,1,0,1,1,1821,2,11,1,4,1851,2,11,1,0,1951,5,5587375,1,10]) (.leaf 7 [1963,3,5251,0,2223,1,7,0,2283,1,11,0,2379,1,195,0,2413,3,28803,0,2451,1,0,0,2469,2,0,1,2])) (.node ⟨4331,3,[],2179⟩ (.leaf 7 [2623,21,62174642565,3,8,26,75,3053,28,28192895014590610522499,5,4,12,28,79,103,3093,1,5,0,3341,1,3,0,3477,1,17,0,3629,1,3,0,3679,2,7,0]) (.leaf 7 [4383,1,5,0,4429,36,51790959551846169304023441,2,25,75,4831,41,99644591,2,1,18,4859,1,3,0,5377,2,3,1,0,5461,28,14729411,3,26,40,96,5503,22,4077230449869215,1,74]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab7 : GoodF := GoodF.join ⟨6283,21,[10,42,59],180871⟩ tab8 tab9 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab6 : GoodF := ⟨(.node ⟨773,3,[],1411⟩ (.node ⟨607,6,[2,16],49795⟩ (.leaf 8 [403,3,1415,0,453,5,645,3,4,9,13,467,3,3,1,4,487,31,46334753874704482695,2,16,115,549,4,5,3,0,8,12,559,4,51331,1,0,573,4,3559045,1,8,589,2,395,0]) (.leaf 7 [617,4,3,2,4,12,677,3,3,1,4,681,3,1671,1,0,683,3,3,1,4,741,2,0,2,1,5,761,4,401,0,771,3,919,1,5])) (.node ⟨1143,3,[],672645⟩ (.leaf 7 [793,4,389,1,8,817,5,213655,0,823,32,241334436231,1,42,923,3,3,1,5,927,3,83345,0,933,2,901,0,1031,3,391,0]) (.leaf 7 [1149,3,901,1,0,1151,3,3,1,4,1159,4,6317191,0,1209,1,0,1,1,1213,6,50079,0,1333,1,5,0,1349,3,643,0]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab5 : GoodF := ⟨(.node ⟨129,6,[1,9,13,17],645⟩ (.node ⟨57,7,[1,4,12,17],82823⟩ (.leaf 8 [1,53,2479384405543914305643548647012874697425283,9,0,4,8,16,24,48,67,72,120,3,12,3030468229,7,1,4,9,12,20,25,41,9,10,1377944965,3,0,8,24,13,10,6341251,2,8,26,19,10,103496598915,3,0,8,16,31,7,50819,3,2,16,24,39,7,241921278599,1,9,43,43,64927840128571851141,2,24,123]) (.leaf 7 [61,32,540920566403,7,8,16,34,48,64,75,99,71,34,4221495849547101946499,2,4,53,93,5,901,2,9,12,103,41,102953698487844855864969828319621,4,8,26,41,74,113,6,1885553035,0,117,5,2443,3,0,4,12,127,39,83667340805003,1,99])) (.node ⟨257,6,[12,20],49549⟩ (.leaf 7 [151,36,1702698720217223,1,16,171,5,651,3,4,8,16,183,6,10602629,1,12,191,6,4573938563,0,227,5,3,2,6,12,233,4,3,1,12,247,4,401,0]) (.leaf 7 [279,3,2949,1,0,283,22,3255779973565740728709,1,42,309,5,909,3,1,12,17,311,4,395,0,339,4,1413,2,0,8,381,5,3293835,2,1,4,383,5,50563,1,4]))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab4 : GoodF := GoodF.join ⟨387,4,[0],672391⟩ tab5 tab6 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab3 : GoodF := GoodF.join ⟨1359,2,[],651⟩ tab4 tab7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab2 : GoodF := GoodF.join ⟨36067,18,[32,50],1537294773⟩ tab3 tab10 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab1 : GoodF := GoodF.join ⟨4716031,15,[0,24],427770081⟩ tab2 tab17 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab0 : GoodF := GoodF.join ⟨377069731,1,[],43⟩ tab1 tab32 (by decide +kernel)

private noncomputable def pool (w : ℕ) : RowData := seekT tab0.t w

private theorem pool_valid (w : ℕ) : (pool w).valid = true := seekT_valid w tab0.t tab0.ok

private structure Seal where
  N : ℕ
  t : ℕ
  O : List ℕ
  dead : Dead N t O

private def cached (cs : List Seal) (N t : ℕ) (O : List ℕ) : Bool :=
  cs.any (fun c => c.N == N && c.t == t && c.O == O)

private theorem cached_sound (cs : List Seal) (N t : ℕ) (O : List ℕ) :
    cached cs N t O = true → Dead N t O := by
  intro yes
  obtain ⟨c,_,h⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hn,ht⟩,ho⟩ := h
  simpa only [←hn,←ht,←ho] using c.dead

private def pack {N t : ℕ} {O : List ℕ} (h : Dead N t O) : Seal := ⟨N,t,O,h⟩

private theorem replay {N t : ℕ} {O : List ℕ} (cs : List Seal)
    (yes : orderedF pool (cached cs) 42 N t O = true) : Dead N t O := by
  have h := orderedF_eq pool (cached cs) 42 N t O
  rw [yes] at h
  exact ordered_sound pool pool_valid (cached cs) (cached_sound cs) 42 N t O h.symm


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done0 : Dead 152 26 [3,3,13,31,43,151] := replay [] (by decide +kernel)
private def seal0 := pack done0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done1 : Dead 128 30 [3,3,13,19,31,43,127] := replay [] (by decide +kernel)
private def seal1 := pack done1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done2 : Dead 104 26 [3,3,19,31,43,103] := replay [] (by decide +kernel)
private def seal2 := pack done2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done3 : Dead 128 34 [127,3,3,19,43,61,103] := replay [] (by decide +kernel)
private def seal3 := pack done3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done4 : Dead 1048574 107 [1048573,154591,16381,487,127,71,43,823,131071] := replay [] (by decide +kernel)
private def seal4 := pack done4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done5 : Dead 131072 82 [131071,823,43,71,127,487,4831,16381] := replay [seal4] (by decide +kernel)
private def seal5 := pack done5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done6 : Dead 524222 80 [524221,154591,823,43,71,127,15583] := replay [] (by decide +kernel)
private def seal6 := pack done6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done7 : Dead 262112 79 [262111,15583,127,71,43,823,154591] := replay [seal6] (by decide +kernel)
private def seal7 := pack done7

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done8 : Dead 524288 110 [524287,131071,823,43,71,127,4831,15583,262111] := replay [] (by decide +kernel)
private def seal8 := pack done8

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done9 : Dead 154592 91 [154591,15583,127,71,43,823,8191,131071] := replay [] (by decide +kernel)
private def seal9 := pack done9

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done10 : Dead 262112 91 [262111,15583,4831,127,71,43,823,131071] := replay [seal8] (by decide +kernel)
private def seal10 := pack done10

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done11 : Dead 131072 86 [131071,8191,823,43,71,127,4831,15583] := replay [seal9,seal10] (by decide +kernel)
private def seal11 := pack done11

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done12 : Dead 154592 74 [154591,8191,823,43,71,127,15583] := replay [seal7] (by decide +kernel)
private def seal12 := pack done12

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done13 : Dead 8192 64 [8191,823,43,71,127,487,4831] := replay [seal11,seal12,seal5] (by decide +kernel)
private def seal13 := pack done13

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done14 : Dead 5504 53 [5503,487,127,71,151,823] := replay [] (by decide +kernel)
private def seal14 := pack done14

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done15 : Dead 294752 93 [294751,210943,43,127,283,131071,262111] := replay [] (by decide +kernel)
private def seal15 := pack done15

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done16 : Dead 210944 83 [210943,8191,151,43,61,127,283,131071] := replay [seal15] (by decide +kernel)
private def seal16 := pack done16

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done17 : Dead 1048448 99 [1048447,131071,151,103,43,61,71881,524287] := replay [] (by decide +kernel)
private def seal17 := pack done17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done18 : Dead 262112 78 [262111,71881,61,43,103,151,131071] := replay [] (by decide +kernel)
private def seal18 := pack done18

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done19 : Dead 131072 73 [131071,8191,151,103,43,61,71881] := replay [seal18,seal17] (by decide +kernel)
private def seal19 := pack done19

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done20 : Dead 71882 56 [71881,61,43,103,151,8191] := replay [seal19] (by decide +kernel)
private def seal20 := pack done20

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done21 : Dead 8192 55 [8191,151,103,43,61,127,283] := replay [seal20,seal16] (by decide +kernel)
private def seal21 := pack done21

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done22 : Dead 284 42 [283,127,61,43,103,151] := replay [seal21] (by decide +kernel)
private def seal22 := pack done22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done23 : Dead 72 27 [71,61,43,19,13] := replay [seal22,seal14,seal13] (by decide +kernel)
private def seal23 := pack done23

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done24 : Dead 62 24 [3,3,13,19,43,61] := replay [seal23,seal3] (by decide +kernel)
private def seal24 := pack done24

theorem leaf_holds : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1.H2 := by
  intro p T hp prime ledger below near
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · apply done24 T
    refine ⟨fun q hq => ⟨(prime q hq).1, by have := (prime q hq).2.1; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · intro q h hq
      have := (prime q hq).2.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · intro q h hq
      have := (prime q hq).2.2
      simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> exact this (by decide)
    · intro q hq
      have := (prime q hq).2.1
      omega
    · obtain ⟨a,ha⟩ := ledger
      have e : ([3,3,13,19,43,61] : List ℕ).prod = 5830929 := by decide
      exact ⟨a, by rw [e]; exact ha⟩
    · have e : 3*([3,3,13,19,43,61] : List ℕ).prod = 17492787 := by decide
      rw [e]
      change 16777216*(∏ q ∈ T,(q+1)) < 17492787*∏ q ∈ T,q
      change 520093696*(∏ q ∈ T,(q+1)) < 542276397*(∏ q ∈ T,q) at below
      omega
    · have e : 3*([3,3,13,19,43,61] : List ℕ).prod = 17492787 := by decide
      rw [e]
      change 322684964924913486284193792*(∏ q ∈ T,q) ≤ 309485009821345068741558272*∏ q ∈ T,(q+1)
      change 62791316952714304404041962624252292368139251952728814764364824490135951430138401390592*(∏ q ∈ T,q) ≤ 60222735658997601198503319111529086105914612010616325158806184701906032841361983537152*(∏ q ∈ T,(q+1)) at near
      change 520093696*(∏ q ∈ T,(q+1)) < 542276397*(∏ q ∈ T,q) at below
      omega
  · apply done2 T
    refine ⟨fun q hq => ⟨(prime q hq).1, by have := (prime q hq).2.1; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · intro q h hq
      have := (prime q hq).2.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · intro q h hq
      have := (prime q hq).2.2
      simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> exact this (by decide)
    · intro q hq
      have := (prime q hq).2.1
      omega
    · obtain ⟨a,ha⟩ := ledger
      have e : ([3,3,19,31,43,103] : List ℕ).prod = 23478129 := by decide
      exact ⟨a, by rw [e]; exact ha⟩
    · have e : 3*([3,3,19,31,43,103] : List ℕ).prod = 70434387 := by decide
      rw [e]
      change 67108864*(∏ q ∈ T,(q+1)) < 70434387*∏ q ∈ T,q
      change 872415232*(∏ q ∈ T,(q+1)) < 915647031*(∏ q ∈ T,q) at below
      omega
    · have e : 3*([3,3,19,31,43,103] : List ℕ).prod = 70434387 := by decide
      rw [e]
      change 1299285110977615084117819392*(∏ q ∈ T,q) ≤ 1237940039285380274966233088*∏ q ∈ T,(q+1)
      change 106024682723435628747808559840950592031448245100509310175894703647278737660725497430016*(∏ q ∈ T,q) ≤ 101018782395737911687812019154822983145405155630711255105094245306423022830671714320384*(∏ q ∈ T,(q+1)) at near
      change 872415232*(∏ q ∈ T,(q+1)) < 915647031*(∏ q ∈ T,q) at below
      omega
  · apply done1 T
    refine ⟨fun q hq => ⟨(prime q hq).1, by have := (prime q hq).2.1; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · intro q h hq
      have := (prime q hq).2.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · intro q h hq
      have := (prime q hq).2.2
      simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> exact this (by decide)
    · intro q hq
      have := (prime q hq).2.1
      omega
    · obtain ⟨a,ha⟩ := ledger
      have e : ([3,3,13,19,31,43,127] : List ℕ).prod = 376333893 := by decide
      exact ⟨a, by rw [e]; exact ha⟩
    · have e : 3*([3,3,13,19,31,43,127] : List ℕ).prod = 1129001679 := by decide
      rw [e]
      change 1073741824*(∏ q ∈ T,(q+1)) < 1129001679*∏ q ∈ T,q
      change 1073741824*(∏ q ∈ T,(q+1)) < 1129001679*(∏ q ∈ T,q) at below
      omega
    · have e : 3*([3,3,13,19,31,43,127] : List ℕ).prod = 1129001679 := by decide
      rw [e]
      change 20826405031301383532801163264*(∏ q ∈ T,q) ≤ 19807040628566084399459729408*∏ q ∈ T,(q+1)
      change 130729463163847814087103758250492477553339098327812450411054634594217472649632409452544*(∏ q ∈ T,q) ≤ 124330809102446660538845562036705210025114037699336929360115994223289874253134417625088*(∏ q ∈ T,(q+1)) at near
      change 1073741824*(∏ q ∈ T,(q+1)) < 1129001679*(∏ q ∈ T,q) at below
      omega
  · apply done0 T
    refine ⟨fun q hq => ⟨(prime q hq).1, by have := (prime q hq).2.1; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · intro q h hq
      have := (prime q hq).2.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · intro q h hq
      have := (prime q hq).2.2
      simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> exact this (by decide)
    · intro q hq
      have := (prime q hq).2.1
      omega
    · obtain ⟨a,ha⟩ := ledger
      have e : ([3,3,13,31,43,151] : List ℕ).prod = 23550111 := by decide
      exact ⟨a, by rw [e]; exact ha⟩
    · have e : 3*([3,3,13,31,43,151] : List ℕ).prod = 70650333 := by decide
      rw [e]
      change 67108864*(∏ q ∈ T,(q+1)) < 70650333*∏ q ∈ T,q
      change 1275068416*(∏ q ∈ T,(q+1)) < 1342356327*(∏ q ∈ T,q) at below
      omega
    · have e : 3*([3,3,13,31,43,151] : List ℕ).prod = 70650333 := by decide
      rw [e]
      change 1303268611573356366951088128*(∏ q ∈ T,q) ≤ 1237940039285380274966233088*∏ q ∈ T,(q+1)
      change 155434243604259999426398956660034363075229951555115590646214565541156207638539321475072*(∏ q ∈ T,q) ≤ 147642835809155409389879104918587436904822919767962603615137743140156725675597120929792*(∏ q ∈ T,(q+1)) at near
      change 1275068416*(∏ q ∈ T,(q+1)) < 1342356327*(∏ q ∈ T,q) at below
      omega

end LeastNew

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1.H2 :=
  LeastNew.leaf_holds
