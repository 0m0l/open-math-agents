import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2

/-! The supply here is 3²·11·13·37·61, with every remaining prime above 61. A least remaining prime
consumes the odd part of its successor from the supply (with multiplicity) and joins it.
Each state is closed by the cutoff, path and Mersenne bounds, or split over its possible least
primes. Candidates below the cutoff come from a finite table of rows indexed by odd part:
discarded multiples carry a gcd or factor certificate, and kept ones store their exponent.
All table rows and all search branches are checked in the kernel.

The framework (resource budget, chain weights, sealed search, and the row tables) follows the
accepted proof of the nearby leaf ending R1.H1.R1.H2 and the work credited there:
@adammcarter's parent reduction, @nocluetoday's resource view, @alanaut24's Bernoulli cutoff,
and @ruben-deev's note 348709. Here the budget allows repeated supply primes, and the tables and
traversal are specific to this leaf.
-/
-- uses note #348709

namespace Supply61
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
private def tab5 : GoodF := ⟨(.node ⟨6311,4,[4],3⟩ (.node ⟨1627,9,[0,33],389⟩ (.node ⟨487,38,[16,115],114516252952721572684185991⟩ (.node ⟨183,18,[12,43],47344661160999897221⟩ (.leaf 18 [1,61,128517769810823680748703591762851704876703452086659,10,0,4,8,16,24,48,67,72,120,243,3,47,388647018281993969148462699784318719444613,11,1,4,9,12,20,25,41,71,135,149,170,9,12,1684693709866373,3,0,8,24,11,50,228341795080994401156383107,3,4,103,199,13,16,55572480643,2,8,26,33,35,66462428872742162591701381761157,7,5,9,21,29,38,87,138,37,12,108185862533,1,0,39,9,2955219216545989255,1,9,61,41,10172413911215760265859,8,8,16,34,48,64,75,99,155,71,28,1702835093815939,2,4,53,73,50,272912153300877701,3,24,43,74,99,8,82821,5,0,12,16,25,28,103,36,7108212085365637698896261,4,8,26,41,74,111,7,6797,4,4,9,20,25,117,6,2437,4,0,4,12,20,127,45,74871247782539,1,99,131,36,6673123550085368259551478403,3,4,52,135,143,11,6324099,4,4,12,20,30]) (.leaf 17 [191,45,1125497099150620773625521816451,0,197,34,107292083970497366915,4,5,63,76,87,219,35,249616075177151486434461843,1,27,233,5,387,1,12,263,42,14730115,3,4,20,103,283,15,1702150042796421,1,42,309,24,997789385605,5,1,12,17,25,28,311,7,27312523,0,333,4,901,1,9,381,35,37258392548739243930960523,8,1,4,25,33,41,65,83,107,383,34,12611481566797636003850493343769347459,4,4,28,44,60,393,6,115589,2,5,13,407,8,8328069507,1,4,429,5,943,2,0,13,443,4,39895939,0,467,4,3971,1,4,481,4,3,1,9])) (.node ⟨933,3,[],279429⟩ (.leaf 18 [523,31,13298567987589,4,25,59,88,107,549,5,1413,3,0,8,12,571,17,390588318087,2,8,32,573,30,22502077410629551011126806420741574277,3,8,21,54,617,38,71713553291440919079339395,4,4,12,28,53,657,5,48321165,1,16,671,33,6341251,3,4,20,69,761,34,369880695092035985,2,87,119,781,24,11980654010759,2,10,32,787,33,14604237324931,2,16,32,789,7,213651,2,8,17,793,6,389,1,8,803,36,12577582727872922468739,2,47,60,823,42,109813366563021203985351045,1,42,857,4,52099,1,12,887,3,3,1,4,923,8,311683,3,5,14,28,927,4,83345,1,15]) (.leaf 17 [949,9,5106614663,2,8,16,1051,34,96374670219,1,49,1097,4,5251,1,12,1133,24,18388539945307011,4,14,28,55,78,1143,5,672645,1,12,1149,7,16385557381,2,0,16,1151,5,643,1,4,1221,3,19,2,0,8,1287,2,31,1,4,1329,2,5,1,0,1397,32,421605055371789419429,3,46,71,119,1443,2,3717,0,1461,28,13976380938832135831,3,4,17,20,1523,23,809156995,2,4,55,1531,34,7735370911595450389123,6,0,17,24,42,83,96,1569,5,1671,2,1,18,1583,4,312963,0]))) (.node ⟨3663,1,[],0⟩ (.node ⟨2561,1,[],0⟩ (.leaf 18 [1651,9,61264254850947,1,0,1663,17,1710944528941749,2,40,58,1703,5,180611,0,1713,3,25485,0,1851,4,1675,1,0,1951,42,3852520580370634173180813934083785135,9,10,24,40,64,83,88,107,115,131,2013,8,169393373395,2,8,21,2101,36,6180356483,7,0,16,24,42,51,64,136,2111,19,2828117053391235,1,4,2257,4,5,1,1,2283,4,117637,1,15,2287,21,172614566289,0,2297,7,50563,1,4,2379,2,82115,0,2409,22,1347896197,8,1,13,31,43,48,61,66,75,2467,24,456445013217614034420355,2,0,32,2469,33,0,10,2,9,12,25,45,77,82,91,95,125,2483,5,3,2,4,12]) (.leaf 17 [2563,1,0,0,2571,1,53,0,2627,3,899,0,2661,1,17,0,2683,27,133418795397,1,26,2847,3,59,1,1,2927,30,8197650279091075,1,12,3061,33,928231194679171,2,0,128,3113,5,3,2,4,12,3137,4,6787,1,4,3153,24,154291071234153532139455877,4,4,22,53,87,3167,3,6787,0,3253,12,6838399621765,0,3301,19,215640995641049479,1,8,3399,5,115335,1,9,3419,2,3,0,3421,2,0,1,0])) (.node ⟨4933,32,[42],811682181⟩ (.leaf 17 [3679,2,7,0,3691,10,6406531,1,8,3811,5,43,2,0,19,4191,26,27350157,5,5,27,37,41,70,4201,38,820201631,3,51,75,115,4213,30,845202051,3,8,58,75,4331,6,2179,1,20,4383,3,6021,0,4453,35,1348518277,2,25,138,4567,21,430757167547,2,0,51,4569,3,0,2,1,9,4583,17,7474591615875,3,12,20,47,4593,8,705413,2,4,30,4699,5,387,2,0,8,4817,9,4739,1,4,4847,2,0,1,4,4873,1,5,0]) (.leaf 17 [4937,31,12593538385283,2,22,36,4943,5,2179,1,12,4953,2,1413,0,4979,3,49795,0,5109,1,17,0,5183,19,2042610051,2,5,20,5291,1,3,0,5357,29,17044915669321171843,3,12,21,63,5843,18,49539,5,4,12,23,39,46,5853,22,7251794941061,3,26,55,63,6039,2,13,0,6091,33,6341005,5,16,43,72,91,112,6121,31,402979908816532631,4,0,25,43,72,6143,35,416564384712672647,4,4,30,44,54,6247,17,651,1,34,6283,11,82565,2,10,42,6303,18,657295755397,5,11,13,21,27,61])))) (.node ⟨18161,4,[6],0⟩ (.node ⟨10153,5,[8],82309⟩ (.node ⟨8371,25,[1,26,64,83],15844852071⟩ (.leaf 18 [6331,6,49547,2,8,19,6333,2,25733,0,6343,3,901,0,6787,31,3235784075296993,1,66,6799,4,237,1,0,7067,2,2947,0,7227,2,5390561,0,7313,10,0,2,4,39,7401,2,0,0,7407,2,13,1,1,7449,1,0,1,2,7519,30,14730123,2,19,24,7591,7,401,2,8,17,7621,4,425,1,0,7747,29,1559143276129923,2,1,51,7991,4,643,1,5,8049,9,48554877274501,3,2,30,35,8191,42,509247641677251459,5,2,16,24,144,163]) (.leaf 17 [8443,9,1348682117,0,8447,26,144110904322083213,3,12,47,87,8723,2,2947,0,8781,1,17,0,9017,18,195,4,4,12,39,60,9053,34,7291267,1,12,9133,16,172614533509,2,9,26,9151,6,115091,1,0,9183,21,418106245,2,23,28,9187,5,403,1,16,9271,36,2001185448922693146263939,4,0,8,58,123,9343,37,2893125829842053,1,59,9397,4,387,1,2,9563,30,1749283546120605,0,9871,18,820036499,2,24,43,9887,19,6471879,3,38,63,69,9893,1,3,0])) (.node ⟨14767,4,[],0⟩ (.leaf 18 [10197,1,0,1,0,10439,5,5,1,15,10471,3,7651755,0,11651,34,2283223908849074845,0,12017,4,49351,1,12,12241,36,44362153318571622787,7,2,11,16,25,48,67,75,12451,3,421,1,8,12573,1,5,0,12603,27,2853440089078427525,4,7,9,59,71,12611,13,173700834435,0,12639,3,7,1,9,12661,1,0,1,0,13081,29,87785265181027771424502147,2,0,64,13183,37,7752894435069836476999,0,13359,6,10043859,2,1,9,13493,2,3971,0,13943,34,709970347,4,14,23,47,71,14381,15,22096950379159,0]) (.leaf 17 [15493,29,1339939673219,1,24,15583,39,16185935977240977001687400837,2,26,123,15607,37,14987436561411399043,1,16,16043,5,3,2,4,15,16071,22,81050728293036900563,5,0,5,19,25,49,16097,6,3,0,16103,4,54403,0,16381,37,5692023370078799118013928559031874900273185159,1,41,16637,2,0,0,16741,26,106038354819,3,35,43,91,16753,16,103890874243,1,27,16763,15,403,2,12,22,16831,29,20203286474408361,1,74,16841,23,10538883,1,22,17263,2,0,0,18019,3,0,1,0,18127,29,115077,1,83]))) (.node ⟨27159,13,[11,26,33,46],2053206173⟩ (.node ⟨23363,5,[],49393⟩ (.leaf 18 [18293,13,6407143,2,23,36,18301,6,9683345,1,8,18363,3,41,0,18371,7,3,2,4,23,18541,29,812073355,8,24,35,48,58,64,90,107,115,18849,2,651,0,19199,21,606419,1,79,19267,16,1210106507,0,19351,1,0,0,19673,8,3,1,5,19751,26,104964604359,3,21,55,102,19903,1,5,0,20291,1,0,0,20731,19,312195,1,43,21461,19,6595971,2,5,55,22557,7,492913093,2,4,21,22703,1,0,0,23241,11,949,1,18]) (.leaf 17 [23371,31,77645227,2,19,72,24257,28,72597033239427,2,12,47,24481,26,196098441559,3,35,51,59,24571,30,1116245632139613,2,19,91,24573,20,556049481211429347,2,11,61,24827,1,0,0,25019,15,10538883,0,25021,20,828424547,3,25,56,74,25113,1,0,0,25183,25,645,0,25267,3,3,0,25363,1,0,0,26161,25,670230954893,2,0,33,26407,24,643,3,1,32,83,26717,5,3,1,4,27089,23,48284037,1,46,27137,19,224686819715,4,12,20,31,70])) (.node ⟨34577,19,[],31165112598915⟩ (.leaf 17 [27813,25,20170210297635288412807,1,57,27959,17,389,1,30,28029,22,162900771717789,2,17,27,28031,23,389,3,21,38,53,29149,6,49377,0,29251,7,7954547091,1,8,29527,14,49797,1,0,30367,3,643,1,0,30451,1,0,1,2,31231,29,2435,0,31903,18,2822784315113861,0,32141,6,387,2,7,20,32197,19,389,2,34,64,33401,6,182403,0,33671,30,7235587588995,1,4,33703,19,5,3,9,27,43,33791,8,82307,1,21]) (.leaf 17 [34831,2,0,1,0,34953,4,5,0,35551,24,10453922219081953,3,8,42,83,35941,8,2435,2,0,27,36067,17,1537294773,2,32,50,36311,14,82563,1,39,36671,26,2949,3,4,55,86,36723,2,5,1,5,37637,27,22257384091069315,2,63,71,38179,18,967069,2,40,48,38543,15,115031,1,36,39243,13,82565,3,4,29,37,39449,17,811712901,1,31,39503,25,2947,2,68,92,39549,7,6275731,1,9,39551,8,173688275545,0,39793,1,5,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab6 : GoodF := ⟨(.node ⟨157951,22,[10,16],548655284455⟩ (.node ⟨82709,13,[47],49541⟩ (.node ⟨57013,15,[],5497477⟩ (.node ⟨49143,17,[9],608389⟩ (.leaf 18 [40601,6,901,0,41683,4,1667,0,41829,8,1507816817287,0,41921,1,0,0,42943,16,2959589765,2,8,42,45041,31,1348518083,2,39,119,46421,19,3,2,5,23,46479,26,14230349989,5,2,11,27,50,57,46749,12,6864160901,3,1,28,34,46751,9,0,1,4,46821,4,124829,0,46831,19,241338204645,2,51,75,47641,2,343,0,48007,2,0,1,1,48641,27,811647413,0,48767,24,811647201,1,20,48983,21,6504839,2,4,47,48991,30,14471867941481705091,2,32,83]) (.leaf 17 [50161,22,61876519299,5,8,16,42,56,67,50203,23,7848325,1,75,50263,10,0,0,50411,9,3,0,50413,14,0,2,27,42,50423,21,217294342390400643,1,68,50523,5,10533253,0,51689,1,3,0,52321,16,49741,3,16,24,35,52813,15,10570115,2,43,58,53869,5,23,1,16,54263,18,1969408652247083041155,2,22,30,54307,21,815982467,0,54373,1,5,0,54381,1,0,1,1,55553,19,387,0,55623,17,119869014043338629,1,25])) (.node ⟨69113,3,[],7⟩ (.leaf 18 [57451,18,3,2,0,11,57597,1,0,0,59019,1,0,1,2,59053,6,645,0,60079,31,6494712914919811,3,0,48,114,61849,28,3496560007,0,63797,20,3,1,15,64111,13,387,3,0,24,51,64273,7,39958405,0,64283,14,90227079,1,46,64383,9,14741893,0,66421,2,49351,0,66943,31,52867,0,67001,25,115331,1,6,67231,28,7419294040491,4,8,25,48,75,67331,21,11711133,1,55,67379,2,5,0,67573,10,49541,1,24]) (.leaf 17 [69641,2,3,1,6,71881,8,180713,0,72517,6,3,1,18,72771,15,64653574795,4,9,21,35,51,73063,12,6415491,1,42,73327,20,13,0,73483,7,5,1,9,74167,30,815841939,2,51,83,76723,25,35734465,1,43,78359,26,3,1,30,78383,10,6860675,1,28,78483,11,201,1,4,78691,6,51331,0,79103,5,311683,0,80443,6,389,0,81061,19,37044703,1,42,81211,3,3715,0]))) (.node ⟨118073,11,[],1885402243⟩ (.node ⟨100729,14,[40],86385555⟩ (.leaf 18 [83501,2,1145,0,83877,1,483,0,85217,22,35826051,5,31,55,63,76,86,85711,23,258975231141,0,85843,19,3,2,25,75,90101,31,2849473241858815,2,23,71,90227,4,3,1,7,92903,4,407,0,92957,4,7,0,93487,24,361984706958410101,0,93497,7,50173,2,7,23,93503,18,3,0,93693,5,96901,2,7,11,97927,36,3,3,34,83,130,98047,22,6431785309,0,99187,11,391,0,99893,16,3496076931,2,7,55,99949,26,6341021,4,35,51,64,75]) (.leaf 17 [100823,19,6486663,2,23,44,100847,11,3,1,4,101013,17,974439751,2,7,23,101057,2,343,0,101981,24,0,2,7,23,102773,25,53123,4,13,39,55,79,104521,32,3,4,42,88,107,115,106483,3,5,1,9,106653,17,9880197,3,7,29,55,107813,14,17,2,4,31,108253,18,834421125,0,108581,14,0,2,5,55,111179,6,643,0,111763,14,6800003,0,114901,13,379019,1,18,117221,1,0,0,117847,30,1595083482808711,1,34])) (.node ⟨144271,5,[],11⟩ (.leaf 17 [120157,31,143380886918906215,2,35,83,120523,2,5,0,121399,11,278915,3,0,18,40,121459,2,869,0,128081,11,387,2,20,38,128161,13,282257,0,128221,12,387,3,3,8,35,128771,8,401,0,128829,2,0,1,2,131071,38,5437069,4,19,35,75,91,133477,27,3,2,3,99,134651,17,389,1,38,134683,27,266786254964612885870725,1,27,135151,23,340995218434539849,3,27,56,74,137821,6,0,2,0,8,138521,15,6603395,1,38,142423,25,3195271,0]) (.leaf 17 [144847,25,6472083,2,35,51,145013,31,3,1,14,145351,4,3,2,0,8,146683,17,6373765,3,10,27,59,146949,1,597,0,146973,3,7,1,4,149503,31,6341271,1,91,150483,15,5895301,2,9,41,150487,15,5,2,0,18,150609,8,5718663,1,9,153373,28,10535301,2,8,59,154103,13,3,1,4,156869,4,0,0,156963,10,11238768263,1,13,156971,15,3,1,23,157193,22,1693,2,28,63,157693,10,19,0])))) (.node ⟨279563,4,[],0⟩ (.node ⟨216403,3,[],13⟩ (.node ⟨194911,25,[27,96],13260973720521⟩ (.leaf 18 [162131,22,815874421,1,71,162377,5,3,1,4,162437,1,0,0,166951,11,0,1,19,167581,2,0,1,0,170423,13,49539,1,39,171413,26,2035643511260741,2,55,79,171677,13,3,1,36,180091,9,207,2,0,8,180191,23,0,2,7,55,180237,25,49192886248700872979727459,3,7,28,53,185547,19,437803665,0,185683,11,387,1,43,186521,24,12529235575437,1,87,186721,1,0,0,187003,18,1348944261,1,27,190493,1,3,0,194437,24,403,1,32]) (.leaf 17 [195071,24,115079,2,23,87,195859,15,2191056220315785044611,2,3,40,195931,13,54411,2,0,51,195967,27,13368897388959,0,196583,14,387,2,12,47,200143,26,271237,1,41,200953,18,6407377,1,43,201693,23,6332991857,3,10,47,87,201791,22,6343043,1,37,202081,4,0,1,0,202579,2,0,1,1,203951,17,13246117495429,1,22,206629,2,13,0,210943,35,20731696821350019,0,211201,10,0,2,10,18,212953,1,5,0,213671,14,3,3,6,23,37])) (.node ⟨256441,12,[19,43],43⟩ (.leaf 18 [216449,16,5,1,15,217261,17,49539,1,0,217271,13,49795,1,36,217433,1,3,0,222501,24,3176869,7,1,4,11,19,33,51,81,223087,24,6021,2,34,66,223453,22,6454147,1,26,228041,14,7,0,230169,10,937,4,1,12,27,33,234371,11,50563,0,240607,17,23,1,16,240973,11,389,0,241033,1,5,0,247777,24,115788297105621589,1,19,249727,30,82323,2,35,50,255581,4,64899,0,255651,1,0,0,256261,22,116697485,1,0]) (.leaf 17 [257081,24,307369133007,1,87,257133,7,2437,0,257529,12,1946336987636815119577,2,11,30,262111,30,13434563356877,2,3,83,266827,24,14729859,0,266953,25,31201,0,268003,23,115335,0,268097,4,0,1,6,268207,7,50077,0,268927,25,6342019,1,3,269291,16,63605,0,269443,2,3,0,269623,20,104969105027,0,270281,19,490389891,3,6,23,70,270303,16,1481687727,3,13,43,55,275641,5,49359,1,0,276349,2,0,0]))) (.node ⟨343423,36,[75],189205627870882447567⟩ (.node ⟨313563,25,[5,23,38,47,53,63,93],657⟩ (.leaf 18 [284407,22,6938794443399,2,19,82,290047,21,3,2,3,35,290449,4,49495,0,290477,19,387,3,15,47,54,290893,1,0,0,292351,9,397,1,19,293311,10,6472071,1,35,293837,1,0,0,300479,8,5390979,0,300913,11,5,0,300973,11,645,0,301157,3,0,0,305943,15,2437,2,37,41,306673,25,6612869,1,59,307549,4,2139,0,308319,6,213895,0,308341,4,0,0,313309,17,3,4,0,17,27,67]) (.leaf 17 [313931,15,387,0,315209,4,25477,0,315283,6,389,1,11,315967,24,450807415,1,16,316031,23,10511239,1,87,316391,4,13,0,321761,3,0,0,324257,8,3,2,4,20,324759,14,31237633819275,0,324797,10,3,1,4,331711,12,395,1,8,333391,7,49535,0,334559,2,0,0,335059,4,0,1,8,335289,1,0,1,1,340741,19,387,5,0,11,24,35,51,342847,22,3,0])) (.node ⟨384347,20,[12,21,38,54],452551043⟩ (.leaf 17 [343541,17,647,1,22,343543,13,6375045,0,360109,13,6406581,2,25,48,360181,19,12322718091,3,1,8,16,360401,13,0,2,6,21,360471,23,334381312015252613,6,6,9,21,43,55,59,370607,13,91144373891,2,22,39,371551,7,1913,1,27,371729,17,49795,1,14,371831,12,6019,1,20,372641,16,857791684199907,1,39,373381,2,991,0,373951,16,3,0,373987,5,3,1,16,374723,15,6996355,2,20,47,374783,19,65210990979,2,15,21,380347,15,5,2,0,35]) (.leaf 17 [388111,28,5390203,5,3,8,32,42,56,388747,21,49607,0,391061,18,211,3,7,39,71,391711,23,875461947433105762463157,3,0,42,67,391717,15,3973,0,391861,13,1667,2,0,16,393143,23,14729607,0,393213,17,240990513291,1,39,399571,8,61,0,399871,11,3971,2,0,11,400431,10,27083,3,1,19,35,400549,2,11,0,400801,21,6729582789521,2,51,56,400991,11,2947,1,6,401287,15,387,1,0,402943,14,389,0,403201,12,33432845468527,1,17]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab4 : GoodF := GoodF.join ⟨40541,6,[],5⟩ tab5 tab6 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab8 : GoodF := ⟨(.node ⟨828013,18,[],92639⟩ (.node ⟨601829,11,[],3⟩ (.node ⟨511837,25,[83],3⟩ (.node ⟨444643,27,[],1851507109⟩ (.leaf 18 [403387,23,395,2,51,67,403391,9,7,0,404049,19,7277569622917,1,1,404051,13,5,0,407923,16,819741315,1,27,413131,5,0,2,11,16,414007,14,3,3,2,16,51,426539,9,82563,0,426611,14,0,0,427269,11,705729,1,27,430429,21,989975462725,2,35,43,431251,29,0,4,0,24,35,99,432703,9,387,0,434191,8,3,3,3,8,27,434323,9,899,0,434521,8,49555,1,25,434533,13,49541,0,434541,10,2183,2,1,10]) (.leaf 17 [445001,11,3,2,4,22,446833,22,49797,1,59,448439,24,534411141,2,44,63,448509,13,3973,2,31,35,456031,9,3,1,3,458659,4,3,1,3,459607,10,0,0,460119,4,967239,0,460337,6,19,0,460441,1,0,0,468757,3,83693,0,471579,9,6079115,2,1,27,495451,21,27312541,2,8,59,499423,21,5,1,24,499651,23,3587715,2,51,67,499711,32,16119939907788784615861,3,24,107,120,510631,1,0,1,0])) (.node ⟨551281,5,[],86033099⟩ (.leaf 18 [512453,16,469424882563,1,47,512521,18,49559,2,10,48,513113,30,113965081420419,2,44,62,514239,6,475767,0,514261,2,397,0,514271,8,0,0,515141,13,56707,1,5,524221,34,92159318674412454313,2,75,107,524287,34,11645061,3,2,16,114,533527,26,6341005,1,67,533849,1,0,0,535051,23,1227,6,8,19,35,67,75,91,536437,20,477807237,1,35,536447,12,0,2,15,47,537847,25,643,1,2,537853,28,699810181,0,538901,19,10691157,2,5,39,540573,1,0,0]) (.leaf 17 [551771,12,1995,0,552233,4,387,1,4,559057,21,6341253,1,2,565531,17,87407510919,0,569923,18,5,0,569983,20,13822595,0,580009,10,0,0,580093,19,643,1,75,580943,10,55939,0,581561,9,3,0,582041,10,387,0,582167,11,63608747403,0,583309,1,0,1,2,583311,1,0,0,587577,2,0,1,4,587711,12,3,0,597943,23,3,0]))) (.node ⟨743711,8,[],0⟩ (.node ⟨649583,3,[],0⟩ (.leaf 18 [602131,8,0,1,11,611083,15,5,0,611759,2,3,0,611853,6,475353,1,23,616411,9,98617333,0,616631,5,19,0,616703,9,0,1,23,626303,20,39136953581955,1,71,626491,25,0,4,8,58,88,96,626617,17,1773,1,51,626999,19,49797,0,627373,19,0,0,630463,12,899,0,632729,13,5,1,45,632829,9,669,1,1,643441,3,3,1,3,648443,9,6321027,0,648467,3,0,0]) (.leaf 17 [658241,9,0,0,660869,16,5,1,63,663353,13,60387674243,1,23,666709,2,0,1,3,669261,7,0,3,3,9,27,670359,12,17,1,30,680339,22,17,0,681481,15,280789,2,11,48,720361,18,50819,1,64,720583,11,643,1,9,720763,32,0,1,75,720947,15,0,1,12,721751,9,7,0,721821,2,0,0,741701,2,3,0,742061,11,3,2,4,23,743331,10,957,0])) (.node ⟨793369,1,[0],0⟩ (.leaf 17 [745597,24,0,2,19,67,746701,13,32193,0,747233,23,811779459,0,747871,13,53,0,749181,24,3492382843521937855594332765061,2,3,33,749183,15,4739,2,30,55,760693,9,7813,0,768783,6,5,0,776221,29,425,3,27,35,106,780161,21,145235,2,5,20,780287,30,545449723753,2,31,71,783421,29,429605789,3,10,75,99,783487,24,387,0,783721,12,58752681189,0,786271,26,3,3,43,67,99,786333,11,378245,1,26,786431,26,10545539,0]) (.leaf 17 [799741,14,51597,1,40,799811,2,43,0,800481,5,663,2,4,11,800713,3,0,1,8,800859,8,0,0,800861,8,0,1,4,801851,13,792163567717,0,802573,15,1669,0,804163,13,0,1,8,806597,15,39899011,0,806761,11,0,0,806781,10,126958571302254011,1,23,806783,10,0,1,36,808097,7,5507,2,5,12,808313,3,391,0,809881,8,11,1,11,815837,17,103615578499,1,52])))) (.node ⟨1195813,19,[26],5⟩ (.node ⟨1028533,4,[11],389⟩ (.node ⟨920603,3,[],3⟩ (.leaf 18 [843673,15,3,1,11,850523,27,808862087,0,853221,8,55602007947,0,854683,20,13260633981591,0,861949,22,54480946065,3,19,32,67,862213,3,0,0,862501,16,951895037,0,864973,21,52758136451,0,865601,1,0,0,868381,9,3371907,0,869081,14,437,0,890003,19,899,3,14,23,39,892351,27,3,1,24,893593,30,157548594567,0,896927,21,3,2,5,79,912061,10,11,1,34,920019,1,1495,0,920599,3,7,0]) (.leaf 17 [935993,10,1643,2,15,23,942967,4,0,0,943157,7,0,2,4,23,944627,3,0,0,944861,11,3,1,6,954913,23,720684237443,3,26,43,91,962329,12,3,2,11,40,962359,29,25352790714496348615,1,16,962431,23,7,1,3,999241,16,3,2,16,35,1020373,16,5,2,11,58,1020751,15,387,2,8,32,1021201,3,0,1,3,1022223,2,2181,0,1025767,17,651,0,1028357,18,541914226616877285,2,36,52,1028467,2,3,1,3])) (.node ⟨1118113,21,[43],0⟩ (.leaf 18 [1028541,5,13,2,6,11,1030269,2,29,0,1040257,27,64438915,1,66,1048447,33,427189891,3,2,50,67,1048573,35,3,2,43,91,1071487,21,3,1,83,1072261,2,29,0,1072769,11,387,0,1073021,8,0,2,4,20,1075693,20,0,4,11,27,42,75,1077197,31,0,3,15,63,108,1077823,21,2372949247,0,1078517,14,2559,5,15,23,31,47,52,1081123,14,5,0,1106393,6,0,1,5,1108097,6,0,0,1113769,8,0,1,8,1117923,8,15314309,3,15,21,24]) (.leaf 17 [1130989,11,447080907167,2,8,19,1131001,5,17,0,1137559,23,16974642965443035533,2,35,59,1139311,12,0,2,10,18,1149731,21,387,0,1159891,7,0,0,1163051,10,401,0,1163263,20,643,1,27,1163381,7,0,0,1164333,11,3975,1,15,1165091,11,7,0,1166241,14,7836338197353921365209,1,26,1169023,9,0,2,10,27,1173183,13,483,0,1173313,9,643,1,26,1173463,27,294085771651,0,1186561,28,633,4,48,67,88,99]))) (.node ⟨1440727,8,[0],387⟩ (.node ⟨1260823,5,[],1667⟩ (.leaf 18 [1201429,13,3,4,0,11,16,48,1202403,10,488360869,0,1203861,13,515719815,1,6,1203863,12,43,3,7,20,31,1204811,3,11,0,1204871,6,505364881,0,1222093,14,5,0,1223699,8,5,0,1223769,10,1413,1,12,1223933,14,16722563,1,23,1226983,22,389,2,11,27,1228663,21,0,1,59,1229393,8,0,1,7,1253429,1,0,0,1253617,8,27237,1,3,1254251,15,0,2,4,38,1255649,12,972341637,0,1260013,13,11,0]) (.leaf 17 [1263103,22,473907845,1,9,1263487,19,4777132445,1,67,1263607,38,88784388485,1,35,1264063,11,3,1,43,1265657,7,3703,0,1287017,11,0,2,20,31,1296317,20,3,2,6,55,1297027,11,647,2,17,35,1298803,7,0,1,8,1298933,2,0,0,1299187,11,815843417,0,1316411,7,23,1,23,1321727,13,7,0,1323271,10,0,0,1335389,7,0,0,1338521,7,0,0,1436129,1,0,0])) (.node ⟨1564481,15,[],691650947⟩ (.leaf 17 [1441603,11,5,1,10,1441781,25,0,2,71,86,1441823,14,52246376689,1,36,1441883,11,14235523,0,1479677,21,6349699,0,1484711,23,3,4,6,23,55,71,1490707,21,454641217,1,18,1493341,6,29,1,19,1498361,19,3,0,1498831,1,0,0,1499133,9,85893,0,1523731,7,0,2,10,19,1535437,15,0,0,1535511,15,59,4,3,11,27,51,1537359,2,5,0,1537563,8,37,1,27,1564243,19,0,1,26]) (.leaf 17 [1566653,12,13,1,20,1566847,22,25475,0,1568767,19,10568071,2,17,67,1572607,33,403751301,1,50,1572663,8,0,0,1572861,23,19,4,1,35,41,75,1584211,3,3,0,1598861,1,3,0,1600581,9,5,3,3,7,23,1600673,1,0,0,1601597,2,0,0,1601933,11,11,0,1603571,13,4039555,0,1603963,12,5,0,1605049,11,6316275,2,11,24,1605151,20,391,3,3,24,48,1605673,28,12299139,4,11,26,75,90]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab9 : GoodF := ⟨(.node ⟨3145327,9,[34],1345417619⟩ (.node ⟨2328663,7,[12],0⟩ (.node ⟨1909753,11,[10],3⟩ (.node ⟨1737353,9,[14],50051⟩ (.leaf 18 [1607587,10,13,0,1613541,13,23094515,1,23,1613543,7,13,0,1613559,22,227173445034155,2,43,83,1613627,17,97259,0,1644367,30,49795,0,1644533,18,1513898883,2,39,71,1674241,17,387,2,0,11,1674271,18,104637677959,0,1685503,34,643,0,1687243,20,2017570712482435,1,59,1689607,18,0,0,1706083,2,0,0,1709769,5,377043,0,1724323,8,3,0,1729123,18,7,1,43,1733593,18,115335,0,1736767,8,7,0]) (.leaf 17 [1737461,15,47,1,55,1770761,20,5386891,0,1780003,9,5,1,24,1780007,17,19,1,47,1784513,13,0,0,1787113,12,3,2,11,42,1793683,9,5,1,11,1793829,13,0,2,1,11,1793983,15,643,1,11,1826387,8,387,2,6,28,1826533,2,5,0,1838359,5,3,0,1840571,3,0,0,1874897,5,3,1,12,1885361,7,0,0,1889339,4,5,0,1909723,11,5,1,11])) (.node ⟨2096893,31,[],91999⟩ (.leaf 18 [1924861,13,0,1,17,1927711,9,3,0,1979041,17,13297908763105,0,1981001,1,0,0,1982089,30,16002435,0,1982607,7,0,2,16,21,1983103,22,5,0,1994623,30,0,2,27,43,2041017,15,43,3,13,19,23,2041373,20,7330948418940269,0,2041763,12,0,1,7,2044517,5,0,1,12,2050501,13,181891,1,11,2051731,21,3019,0,2057087,11,93405,2,6,22,2060231,12,10513491,0,2060563,11,10535811,1,43,2080387,30,0,2,16,51]) (.leaf 17 [2135293,1,0,0,2137537,21,387,0,2138807,16,0,3,4,20,31,2144021,17,0,1,54,2144383,11,3,1,10,2145781,7,0,2,17,26,2145911,13,5,0,2146303,23,2181,0,2154233,11,6094723,0,2155603,13,2435,0,2155637,20,0,1,55,2208109,17,3,2,18,43,2210483,1,0,0,2279863,9,0,1,10,2320207,22,395,1,66,2320373,30,975183,2,7,14,2323211,6,45447,0]))) (.node ⟨2746997,22,[15],17518024502399⟩ (.node ⟨2508377,15,[23],103772439435⟩ (.leaf 18 [2328919,10,3,1,11,2329421,11,0,1,22,2332853,2,0,0,2350381,5,13,1,19,2350847,20,3476144515,3,23,36,47,2373247,20,5,1,3,2402371,7,522142109,1,3,2402857,13,11,0,2404319,13,0,2,14,31,2407719,10,0,3,9,19,25,2408921,16,82307,1,6,2446909,9,0,0,2447511,9,25553,2,7,35,2453957,14,3,0,2457209,11,0,0,2457983,17,15840899,1,46,2460319,6,3,0,2507233,12,14122119,0]) (.leaf 17 [2511407,9,19,1,7,2517953,12,43754119,1,4,2519203,18,0,2,24,43,2521543,18,0,1,11,2524121,11,23,0,2531019,6,657,1,14,2578081,5,3,1,3,2592817,11,30591,1,0,2593849,4,0,1,2,2632837,8,49799,1,19,2632891,8,23,0,2646677,7,3,2,4,13,2653687,12,387,2,0,19,2676983,11,0,0,2677053,3,120153,0,2725547,7,41,0,2725927,20,9593221,0])) (.node ⟨2986981,4,[8],0⟩ (.leaf 17 [2747501,12,82145,0,2879777,10,3452803,1,31,2881447,12,85719,0,2881453,9,115077,1,27,2883221,26,0,0,2883719,11,0,1,14,2883767,11,3,3,7,22,38,2886987,7,17,1,15,2887193,4,3,1,14,2887223,1,0,0,2959163,9,7,0,2966317,21,0,1,19,2968117,20,0,1,2,2968243,5,5,0,2970943,7,0,1,8,2980927,20,5,1,34,2980937,14,395,2,13,39]) (.leaf 17 [2991641,16,14727555,0,2997723,4,7,1,13,3042289,7,0,1,10,3071021,12,643,0,3074579,7,7,0,3075193,1,0,0,3104887,25,3226311,1,0,3109087,17,1671,0,3120517,22,1085467029451,1,3,3120643,19,3,0,3120771,13,23,3,11,43,51,3121087,33,647,0,3128477,12,0,1,39,3128771,17,3,0,3134839,8,0,0,3135487,22,6416005,1,16,3137153,10,0,2,23,39])))) (.node ⟨4083523,12,[10,27],0⟩ (.node ⟨3476351,7,[],3⟩ (.node ⟨3289087,25,[],3⟩ (.leaf 18 [3145341,19,184969431194037629,3,3,26,71,3145719,22,11427609342341,3,3,41,49,3145721,23,19,1,23,3196961,19,0,1,6,3197531,2,0,0,3198241,16,6943654275,2,16,40,3198463,8,0,1,26,3198967,16,0,0,3201161,8,3,1,22,3201283,1,0,0,3202687,6,3,1,18,3203443,9,5,1,27,3207011,4,0,0,3210301,21,0,4,10,19,24,67,3226421,1,0,0,3227057,7,4739,0,3227079,15,129345,2,1,9,3232387,8,3,1,17]) (.leaf 17 [3305269,4,6316153,0,3348481,10,49567,1,35,3388733,6,0,1,12,3405823,10,901,0,3446399,12,3,0,3449193,6,0,2,7,11,3457423,28,0,0,3462257,12,0,1,37,3463183,7,3,0,3467129,6,4741,0,3467299,1,0,0,3468113,1,0,0,3472831,22,101663852375,1,51,3473527,6,5553541,1,3,3475637,19,0,2,44,68,3476327,10,14734723,1,38,3476341,9,899,0])) (.node ⟨3730789,1,[],0⟩ (.leaf 18 [3541331,11,0,0,3550793,10,0,1,7,3559683,12,27589,0,3559937,8,61921,2,4,12,3559991,17,0,1,38,3576343,12,3,0,3578369,20,10595669,0,3587657,9,6340825,1,23,3587707,28,643,2,19,67,3587711,17,7,0,3648821,8,0,1,6,3652577,11,0,0,3661753,3,5,0,3664819,8,0,2,11,19,3669199,4,237,0,3676831,5,3,1,11,3680879,7,323,0,3682703,7,387,2,13,22]) (.leaf 17 [3749723,7,3,1,4,3749929,7,5427557,1,27,3771809,7,5,0,3772441,12,62695,1,17,3772627,18,792609195,0,3779443,9,0,0,3819433,10,49797,1,10,3855349,1,0,0,3884767,7,241,0,3961199,1,0,0,3963607,17,5483143,0,3964411,5,59,2,0,10,3965181,4,0,1,5,3966337,20,3,1,34,3989017,22,260052333699973763,1,65,3995647,29,1626226042334893271,0,4076677,2,13,0]))) (.node ⟨4693061,5,[],0⟩ (.node ⟨4324847,6,[14],391⟩ (.leaf 18 [4089019,9,391,0,4098329,12,647,0,4099051,7,0,1,8,4100167,17,225454351319,0,4101091,7,397,0,4113689,2,0,0,4194271,34,71826243523490935427,2,10,58,4269221,16,0,2,7,23,4276217,13,13,0,4280281,9,3256973,0,4280407,7,5,1,1,4283893,11,3521923,2,10,25,4291583,6,7,1,23,4292083,7,59781,1,27,4302847,23,179709,1,66,4308203,5,0,1,7,4308821,16,3,1,39,4313983,11,0,2,11,27]) (.leaf 17 [4325343,8,0,1,31,4391279,9,3,1,30,4408811,9,643,0,4414157,5,43,0,4472121,12,0,0,4472947,3,0,0,4514977,16,3,2,3,19,4524187,11,31,0,4550041,23,31,3,8,35,56,4647631,11,6406339,1,35,4657181,2,37,0,4657217,15,387,1,7,4657343,7,0,2,4,23,4658081,14,0,1,55,4680103,6,5,0,4692721,7,0,0,4692729,6,24785,0])) (.node ⟨4895011,5,[],7⟩ (.leaf 17 [4746493,21,341,1,27,4779899,20,643,1,62,4781363,2,0,0,4804741,7,0,0,4815147,5,0,0,4815353,1,0,0,4815443,6,0,0,4815451,9,3,1,35,4815453,10,86661,1,36,4815583,9,5,0,4817019,12,8154503,2,18,41,4817047,6,3,1,19,4876283,8,3,1,7,4886389,18,8338819,2,11,43,4886839,1,0,0,4891073,16,750665,1,20,4894961,6,3,0]) (.leaf 17 [4907863,12,47183,0,4915163,9,0,1,12,4917571,7,7,0,4932829,1,0,0,4933599,3,0,0,4933631,6,0,1,23,5010023,10,0,1,28,5011927,11,391,0,5012893,12,0,0,5016881,12,389,0,5017003,13,34907781,1,10,5037583,15,0,0,5046073,1,5,0,5053847,18,1133002813880707917,0,5054431,27,3719,1,35,5055487,21,207,0,5055689,21,462745989,1,46]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab7 : GoodF := GoodF.join ⟨1607521,8,[19],31⟩ tab8 tab9 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab3 : GoodF := GoodF.join ⟨403381,9,[3],29571⟩ tab4 tab7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab12 : GoodF := ⟨(.node ⟨8167051,10,[16],3⟩ (.node ⟨6403837,1,[],0⟩ (.node ⟨5972011,6,[11],0⟩ (.node ⟨5722111,26,[35,80],60155⟩ (.leaf 18 [5184583,6,0,1,9,5185267,21,74109401705861,0,5185633,17,5,2,27,43,5187369,6,0,0,5188787,19,2905722499,1,23,5307373,15,5,0,5312283,2,5,0,5333599,1,0,1,3,5334853,4,0,0,5342431,10,0,0,5353921,8,15903462140575,0,5451847,12,0,0,5453761,7,0,0,5493653,9,5334915,0,5496161,14,22772101,1,39,5496821,21,0,2,39,54,5720207,19,0,1,31,5721959,2,5,0]) (.leaf 17 [5729169,8,0,2,19,27,5729259,2,0,0,5764631,6,643,1,23,5764663,5,387,1,11,5766431,21,0,3,6,55,70,5766463,31,396171632478640287048661,1,123,5767157,22,6794373004423,1,31,5917453,12,3,1,27,5936233,11,6321481,1,26,5937123,4,29,0,5938843,16,0,1,26,5947663,18,5,0,5949309,7,659,0,5949311,7,3,0,5961367,12,0,1,0,5965121,10,0,0,5968289,5,0,1,15])) (.node ⟨6256903,10,[],2179⟩ (.leaf 18 [5973547,8,217,0,5983231,11,715,0,5983869,6,59,0,5996527,6,3,1,19,6085481,5,3,0,6093473,10,13,0,6094853,3,0,0,6140993,6,3585155,1,15,6141557,4,0,0,6149551,14,47,2,26,35,6149627,10,3,0,6150203,7,0,0,6209773,21,57627691909,1,59,6220841,7,0,1,23,6221857,14,3,1,51,6233351,16,81035,1,39,6241033,20,647,0,6241161,10,76157,3,3,11,35]) (.leaf 17 [6266539,8,41169,1,3,6267367,22,0,1,17,6269153,1,0,0,6269813,15,7,2,7,55,6273923,17,0,2,15,47,6290679,13,4071565,3,3,35,43,6290681,22,12133081,0,6291437,20,43,3,22,36,71,6370447,11,0,2,17,35,6375781,11,132210778491,1,19,6397171,3,0,0,6398123,1,0,0,6401641,8,0,1,0,6402197,1,3,0,6402323,17,2183,0,6402451,7,9512067,0,6403721,14,0,0]))) (.node ⟨7188667,19,[2],568808468613⟩ (.node ⟨6880343,16,[],387⟩ (.leaf 18 [6420121,21,28507,1,0,6433303,7,5,0,6446273,20,899,3,7,28,63,6446317,11,0,0,6452671,12,7,1,26,6452863,13,5,1,8,6454157,11,2485,1,4,6456293,18,3,0,6464821,7,49483,1,19,6464831,5,3,0,6479047,6,28121,0,6526783,13,643,1,11,6577373,20,92234892931,4,23,31,71,79,6697087,17,13,1,19,6741193,22,3,1,42,6749383,18,32199,1,11,6758431,6,0,0,6825719,8,0,1,31]) (.leaf 17 [6889333,6,3,0,6891401,10,13,1,22,6892787,12,387,1,15,6894709,10,378689054529,2,3,35,6896989,7,48243,1,27,6901103,10,0,0,6935093,7,0,0,6947071,12,387,0,6951881,14,6175875,1,23,7101203,6,7,1,23,7110023,12,2939372477,1,31,7119741,10,0,1,23,7119743,9,0,1,4,7120031,12,5,0,7148671,21,5390535,3,10,67,83,7157431,12,0,1,24,7157503,4,0,1,11])) (.node ⟨7689289,22,[50],12020813578435⟩ (.leaf 17 [7240651,5,0,1,16,7292189,10,5,0,7296277,11,899,0,7296883,6,389,0,7305547,8,0,1,19,7329577,11,0,0,7352941,1,0,1,0,7353217,5,0,0,7361713,8,11,1,26,7361831,1,3,0,7361871,1,0,1,1,7373949,9,11498975903951,1,1,7545073,18,28531,2,42,59,7557609,8,0,2,11,18,7558547,12,0,1,39,7630033,24,8140845853059,1,74,7639201,6,3,2,1,10]) (.leaf 17 [7698631,17,0,2,24,33,7699423,16,531808901,1,11,7870349,7,5,0,7902469,3,0,1,2,7926413,7,10413699,0,7928821,4,3,1,3,7928863,17,643,0,7930417,6,0,0,7977547,19,49543,0,7995331,15,638501040219,1,16,7995391,25,11,5,3,16,42,75,83,8142097,3,0,1,3,8152867,8,3,1,3,8162461,5,0,1,3,8162983,7,0,0,8163941,7,0,0,8166007,10,94069,1,3])))) (.node ⟨9815863,16,[27],389⟩ (.node ⟨8911597,3,[],0⟩ (.node ⟨8583157,5,[2],0⟩ (.leaf 18 [8196151,5,0,0,8196697,6,0,0,8197183,5,645,0,8201567,8,3,0,8202113,7,3,0,8206111,11,241363,0,8206207,9,0,1,3,8226581,6,13,1,5,8228347,10,0,0,8240991,7,43,2,1,26,8241013,2,0,0,8538337,21,0,0,8538431,17,109699,0,8555227,20,77517,1,2,8560813,8,387,0,8567263,16,3,2,8,43,8571391,14,7501699,0,8581771,3,241,0]) (.leaf 17 [8583167,5,3307907,1,4,8602831,17,260685,0,8605543,23,0,2,27,58,8605567,19,49795,2,19,50,8608741,19,517358481,2,51,75,8609791,20,49539,1,75,8617631,16,16396677,1,4,8618357,16,6399672707,2,4,31,8619329,4,5,1,15,8648981,16,0,2,22,55,8650741,9,0,0,8827849,18,15811821955,0,8828233,4,0,0,8835667,2,0,0,8908691,4,3,0,8910151,8,5730193,1,11,8910217,10,0,2,3,19])) (.node ⟨9355753,7,[27],3⟩ (.leaf 18 [8944721,11,5,0,9029467,20,10568069,2,19,35,9029953,8,3,0,9047911,5,0,1,0,9101023,17,11,0,9114487,9,5,2,19,35,9119683,16,25799,3,11,27,43,9233407,4,0,0,9279001,5,0,1,8,9280403,5,0,1,13,9281491,18,252742592530269059,0,9306041,8,0,1,7,9312529,4,0,0,9314497,16,4741,1,2,9314661,5,0,0,9315401,9,0,1,23,9352183,9,0,0,9353551,3,17,0]) (.leaf 17 [9360133,5,0,0,9383029,7,11,1,2,9388031,20,5,0,9401513,11,77819,1,15,9492991,19,899,1,59,9568183,26,32485052592271097219,0,9588773,2,0,0,9611431,10,0,0,9618737,2,0,0,9630903,10,77533,2,26,39,9632087,5,0,0,9635011,16,161785,1,19,9635683,18,195,0,9743821,3,37,0,9790033,5,0,0,9790043,10,3,1,23,9815861,18,90569,2,23,71]))) (.node ⟨10614713,8,[],16040835⟩ (.node ⟨10110943,22,[27,43],5⟩ (.leaf 18 [9819493,14,0,2,11,42,9829523,10,0,0,9831859,4,3,0,9866197,1,0,0,9867261,6,0,1,19,10019663,1,0,0,10025887,15,643,1,18,10032263,12,0,1,20,10045627,7,0,1,19,10046207,5,0,1,7,10071811,11,29181,2,0,27,10074343,6,3,0,10086481,17,240343,2,8,51,10095997,6,949,0,10098943,13,0,0,10102783,17,3,1,10,10104823,17,491932035,0,10108927,26,3695747,2,18,51]) (.leaf 17 [10113017,20,88283851987,3,5,28,36,10113023,15,53,0,10124287,11,5,1,35,10294747,11,0,0,10295923,6,0,0,10372269,6,0,0,10372637,1,0,0,10374727,4,3,0,10375021,9,23123853,1,35,10375087,7,0,1,3,10391237,6,0,1,7,10393471,7,391,0,10573831,3,0,1,2,10585619,9,195,0,10585949,17,3390851,0,10586707,5,0,1,1,10586741,17,0,2,20,55])) (.node ⟨11872849,3,[],49377⟩ (.leaf 17 [10707859,10,11,0,10885297,13,0,0,10902061,9,0,4,0,11,27,35,10987903,23,387,1,27,11442827,18,9937323,1,20,11458299,4,0,0,11475089,8,24525187,1,14,11525791,14,7,1,11,11530423,10,0,1,26,11532823,8,7,0,11532917,16,4510106499,1,4,11534303,29,861569104789379,1,4,11535067,7,0,0,11535151,21,0,3,0,35,75,11834803,6,5,0,11835563,6,11,1,15,11858663,6,395,0]) (.leaf 17 [11876927,17,91361,3,14,23,28,11883541,5,3,0,11889571,6,46723,0,11899331,5,0,0,11922247,18,0,0,11922733,17,389,0,11942071,14,29929,2,27,43,11966077,17,647,1,67,11967051,11,20576923265413,3,4,21,39,11986941,21,927,1,7,12170323,2,0,0,12189847,4,0,0,12282709,11,80847,1,11,12284087,7,0,0,12297153,1,0,0,12299243,8,0,1,28,12300501,11,5,2,1,6]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab13 : GoodF := ⟨(.node ⟨17216431,15,[27],211⟩ (.node ⟨14228503,9,[],5⟩ (.node ⟨13052863,17,[],3⟩ (.node ⟨12803281,11,[3,26],869⟩ (.leaf 18 [12465941,15,217,0,12474367,32,0,2,66,98,12482321,6,0,0,12484543,14,17,0,12513149,20,7742083,1,13,12532421,6,47,0,12533077,6,0,0,12534271,28,7,3,48,64,96,12535807,21,13,1,35,12539551,6,3,1,3,12540421,21,162119194126399419109,3,11,48,59,12581357,9,0,0,12582813,20,615734337873,3,27,31,71,12740407,7,0,1,3,12750739,12,3,1,27,12787843,18,1583334019,0,12793561,3,7,0,12795893,6,1233,0]) (.leaf 17 [12803563,4,0,1,11,12804521,11,93827,0,12807569,4,0,0,12807663,1,0,0,12808391,8,49809,0,12824809,18,0,2,8,59,12828437,4,0,1,7,12828651,10,86673,0,12840241,17,0,2,0,26,12840391,17,136630551427,1,43,12844561,16,1323837711743,1,59,12845383,18,453231,0,12867523,12,3,0,12902431,15,3,0,12908541,5,1890238805,0,12910591,14,915,0,13052171,18,5,1,55])) (.node ⟨13789787,3,[],0⟩ (.leaf 18 [13153943,12,79162972741763,1,47,13215719,6,0,0,13226433,4,0,1,5,13248223,16,389,1,8,13394431,14,387,0,13481563,26,82821,0,13500313,11,0,1,42,13520383,14,389,1,10,13544931,10,7582093,1,1,13554859,5,31,0,13608307,17,407,1,32,13650123,13,5,2,21,29,13651097,6,0,1,7,13674943,15,41797,1,26,13748131,10,720617713,1,18,13760423,4,23,0,13777843,10,643,0,13789417,16,80983,0]) (.leaf 17 [13794647,14,960218519,1,47,13795949,4,5,1,14,13796761,4,0,0,13796771,4,3,0,13851913,4,3,1,10,13855333,4,0,0,13860143,8,59873,0,13869053,1,0,0,13872349,3,7,0,13891327,5,0,0,13894133,18,0,3,7,31,62,13898357,3,3,0,13899677,30,3726539139,4,4,15,79,108,13904693,4,3,1,12,13905407,4,0,1,7,14165897,21,0,2,4,21,14193901,7,909,0]))) (.node ⟨15860053,10,[],0⟩ (.node ⟨14730743,6,[],2435⟩ (.leaf 18 [14229389,8,0,1,31,14239479,11,5,0,14239747,9,5511,0,14240047,6,19,0,14240183,6,0,0,14296903,11,0,2,11,42,14304133,21,32073,2,43,59,14349463,7,0,0,14350631,4,0,0,14351863,10,3,0,14377333,17,1361200577017,0,14379649,1,0,0,14591767,7,808600195,1,3,14592427,6,0,1,18,14595283,9,19,1,10,14610439,7,0,0,14669569,10,67807280623,1,0,14723589,9,5,1,31]) (.leaf 17 [14747897,4,0,1,6,14966569,18,51249489666445,0,14975887,7,0,0,14995271,4,0,0,14998891,6,11,1,11,15259243,13,43257,1,11,15259939,17,114917,0,15277783,8,29693,0,15278023,10,0,0,15278401,6,3,0,15398809,16,0,4,0,18,43,59,15398839,21,47343491,4,2,16,24,75,15417673,3,0,0,15740567,6,0,2,6,12,15800777,7,3,1,23,15856741,4,0,0,15857633,5,19,0])) (.node ⟨16404547,9,[3],0⟩ (.leaf 17 [15860713,2,0,0,15980641,7,3,0,15988771,23,94343,0,15990781,22,194553,0,16276447,6,0,1,19,16283143,4,0,1,11,16284067,5,13,0,16284133,10,3,0,16305733,8,3,0,16331821,10,190339,0,16332013,6,0,0,16333813,4,0,0,16377733,10,3796357,0,16396013,10,3,1,31,16397777,10,49387,0,16402957,13,395,0,16404007,10,1348533883,0]) (.leaf 17 [16412413,11,52770666579,0,16481669,6,3,0,16481971,16,343,2,2,51,16481981,9,26715,0,16484863,15,13,0,16646017,25,3,2,2,35,16777183,37,296312948869,0,17076883,16,63683,1,26,17104741,14,3,1,19,17110453,14,0,1,10,17137663,14,49795,0,17164177,14,3,0,17166313,4,195,0,17166333,4,5,0,17170301,10,0,0,17209291,6,0,1,3,17211391,16,0,0])))) (.node ⟨20068031,11,[],0⟩ (.node ⟨18631351,8,[],0⟩ (.node ⟨18087721,10,[],0⟩ (.leaf 18 [17235151,27,1702119579316267469,0,17235317,10,0,3,4,13,31,17239423,15,856508029563543,0,17256271,8,0,0,17256437,9,25447,0,17297983,10,5,1,11,17298677,4,49619,0,17299327,17,28407,0,17299389,4,0,0,17301471,16,42263551654462778711,1,55,17564629,6,0,0,17655539,6,643,0,17656661,3,0,0,17662403,5,0,0,17683457,5,0,0,17730617,8,7,1,12,17818483,5,0,1,11,17820433,7,0,0]) (.leaf 17 [18228193,19,0,1,59,18230071,10,6318785,0,18238903,14,3,1,11,18395569,13,0,5,11,18,24,34,51,18466303,10,5,1,10,18540533,20,15042616831168791119,0,18559673,8,0,1,4,18563071,15,3,2,8,27,18585677,10,3,2,4,23,18609881,2,0,0,18628741,8,29,1,3,18628867,9,0,0,18628993,13,29523,0,18629319,5,211,1,13,18629327,6,0,0,18629371,6,397,1,11,18630041,16,0,1,23])) (.node ⟨19505131,8,[],7⟩ (.leaf 18 [18707053,4,0,0,18720193,6,0,0,18732817,4,27773,0,18766057,14,0,0,18771967,7,0,1,19,18775423,23,3395142027,0,18799617,1,0,0,18986881,20,62429,1,10,19125349,2,0,0,19127343,1,0,0,19134103,22,0,1,27,19234333,18,47,0,19261309,1,0,0,19261751,5,11,0,19277891,10,93295,1,5,19478371,14,28115,0,19486591,19,228577,4,16,27,35,75,19487569,8,0,0]) (.leaf 17 [19564219,11,3549059,3,8,19,27,19580033,5,0,1,4,19580077,5,0,1,19,19580303,8,6019,1,12,19580349,4,13,0,19584893,10,11,0,19629643,1,0,0,19631671,10,0,1,35,19658243,4,0,0,19682479,10,3,2,0,27,19730513,5,0,0,19732119,9,933,2,15,19,19734527,3,3,1,7,19963511,10,201,0,20038943,2,3,1,7,20059777,14,60919,1,3,20059903,20,0,1,11]))) (.node ⟨22916963,7,[20],387⟩ (.node ⟨20750173,7,[10],0⟩ (.leaf 18 [20075833,10,5,0,20077709,9,5,0,20091261,4,907,0,20092313,4,3,0,20143621,12,0,2,3,24,20147863,15,0,0,20172343,11,59233,1,10,20207197,11,0,0,20215807,14,5,1,18,20221933,19,0,0,20223579,6,5,2,9,14,20248149,4,42991,0,20590637,5,0,1,7,20592283,3,3,1,11,20594257,2,0,0,20621347,4,199,0,20623867,1,0,1,0,20738971,3,0,0]) (.leaf 17 [20782729,1,0,1,0,20784473,3,0,0,21173431,1,0,1,3,21173471,2,3,0,21204821,1,0,0,21769451,11,3,1,7,21802979,4,0,1,14,21804121,14,747204821429,2,11,34,21814133,11,0,0,21815551,9,12251783,0,21940853,22,13,0,21966649,4,0,1,11,21976453,14,0,1,27,21986623,19,0,2,27,43,22871557,2,13,0,22884257,11,103499909251,0,22890099,15,5,2,3,14])) (.node ⟨23857573,14,[27],403⟩ (.leaf 17 [22949987,19,3,1,31,23049181,9,118407,0,23065723,22,5,0,23065823,19,43,4,4,23,52,68,23067867,9,310465,1,23,23069513,14,0,2,7,15,23070143,10,102443827531,0,23070263,13,8105859,2,7,31,23070301,6,13,0,23095893,4,0,0,23674771,17,703743363,1,24,23688167,17,3,4,6,39,47,55,23718847,8,0,0,23732909,9,7,1,31,23767543,5,389,0,23786589,8,0,1,17,23797183,8,5,0]) (.leaf 17 [23858617,2,0,1,2,23859103,15,387,1,11,23894317,4,3,1,3,23894371,6,0,1,11,23932927,7,0,0,23936383,13,5,1,27,23975057,8,0,1,7,23981723,12,0,1,12,23982271,16,0,2,1,33,23985993,1,0,0,23986111,17,387,1,9,24342137,4,597,0,24598207,10,7649155,1,19,24601001,4,0,1,6,24874093,8,389,1,11,24883237,5,0,0,24883303,8,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab11 : GoodF := GoodF.join ⟨12451969,9,[11],0⟩ tab12 tab13 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab15 : GoodF := ⟨(.node ⟨32842603,7,[],0⟩ (.node ⟨27736973,8,[7],31⟩ (.node ⟨25816629,8,[31],0⟩ (.node ⟨25521031,10,[8],51587⟩ (.leaf 18 [24948263,7,255,1,4,24948607,25,212829,1,18,24952831,13,211,0,24966167,4,0,1,12,25027831,9,387,2,0,18,25034561,20,0,1,71,25067269,10,0,1,18,25069879,14,6317155,2,8,32,25072651,17,899,2,3,11,25078493,6,0,0,25078639,6,0,2,0,16,25079251,16,0,0,25079311,9,0,0,25083391,27,7482247,1,19,25100287,16,0,1,3,25161727,21,64931344981147807433157,0,25480327,4,0,1,3,25480813,8,3,1,27]) (.leaf 17 [25588291,8,0,0,25606561,8,65515,0,25615011,16,17516830171271,1,3,25615293,1,0,0,25622293,14,0,0,25627457,3,7,0,25630471,8,24975543156581,0,25680481,14,401,3,27,43,48,25682407,15,3161221,1,35,25703113,9,11,0,25719931,6,0,1,11,25720033,14,3,1,43,25721881,11,1528021581,0,25785091,17,6693104676685,2,24,42,25786361,14,3,1,22,25806743,22,20098179,2,23,55,25816627,8,7,1,19])) (.node ⟨27089859,3,[],5⟩ (.leaf 18 [25816631,5,0,1,4,25816701,7,0,0,25820987,7,0,0,25824121,8,0,1,0,25826223,6,0,0,25829373,12,0,2,7,25,25856267,6,1477493123,0,25859317,7,5,0,26105717,12,25173,1,36,26431427,3,0,0,26447509,5,0,0,26495831,4,323,0,26498131,10,0,3,3,24,32,26788351,8,0,1,27,26789761,9,28721794837835,0,26997433,11,5,0,27038491,4,7,0,27088401,6,5,1,4]) (.leaf 17 [27089861,3,3,1,6,27123223,1,0,0,27136217,7,0,2,7,23,27202793,4,0,1,14,27298423,2,5,0,27303167,3,0,1,6,27354779,2,5,0,27495211,6,43,0,27496159,8,58087,0,27579563,3,0,1,7,27582367,10,0,0,27592147,10,44265,0,27593543,3,0,0,27600127,8,0,0,27604309,2,0,0,27665777,15,822475784017,2,20,47,27711233,4,3,0]))) (.node ⟨30180233,8,[],3⟩ (.node ⟨29168683,2,[],0⟩ (.leaf 18 [27737569,9,46191,3,2,11,27,27752437,6,0,0,27765331,6,0,1,8,27797647,6,0,0,28057331,2,0,1,7,28332049,14,3,1,43,28332103,22,0,2,10,75,28378531,11,25311,2,11,40,28386271,9,6108266887,0,28478971,21,94726301165,2,0,83,28478973,7,0,0,28480063,6,0,0,28555073,15,0,2,36,55,28594903,9,7,0,28598923,14,0,0,28601983,16,0,2,11,59,28703743,7,0,0,28704549,5,17,1,19]) (.leaf 17 [29183533,7,5355397,0,29190557,8,2901,0,29190583,5,3,1,11,29258473,7,5,0,29293921,5,0,0,29293951,4,0,0,29318551,5,0,0,29339137,8,683,0,29414839,8,6207619,0,29433673,5,5,1,11,29446813,2,0,0,29447251,1,53,0,29458479,3,0,0,29460581,2,0,0,29495723,6,808776067,1,23,29497777,5,0,1,19,30168641,7,387,2,7,21])) (.node ⟨31975711,10,[27],225⟩ (.leaf 17 [30222511,6,7,2,8,16,30227447,2,0,0,30555463,7,5386883,0,30557089,7,0,2,2,16,30795487,17,0,1,2,30797617,13,7,0,30797677,21,0,1,19,30841243,4,0,1,11,31421317,4,0,0,31481323,22,433497475,0,31587319,1,0,0,31601291,8,0,1,5,31705579,3,0,1,11,31715329,22,254363909841547,0,31720889,4,5,0,31720909,5,0,1,16,31959331,15,0,5,3,19,40,51,59]) (.leaf 17 [31977481,19,9267981672241211571843,2,19,43,31981507,18,3240325,1,19,31981567,25,5,0,32545147,13,45443,1,2,32568007,5,1413,0,32629487,12,94147666541,0,32649287,17,49523,5,15,20,28,44,63,32656271,10,7942787,1,7,32661691,8,0,1,27,32668183,16,62187,1,11,32705723,5,3,1,12,32706183,5,0,2,7,11,32792407,4,7,0,32808667,4,0,0,32809033,7,47749,0,32809093,10,0,0,32837281,18,0,0])))) (.node ⟨38443261,7,[],67274588563⟩ (.node ⟨36173491,8,[],49381⟩ (.node ⟨34416481,13,[3],2192457352067⟩ (.leaf 18 [32963709,14,497,1,34,32963941,10,147321,2,8,35,33288097,20,0,0,33292033,21,3,0,33548287,30,8007555,0,33554167,31,37697925,1,18,34153729,10,28151,2,3,16,34153757,13,93571,1,39,34199957,3,0,1,4,34242121,9,0,2,8,35,34285567,14,0,0,34325687,5,115075,1,7,34327073,2,0,0,34328481,9,8584837574035,1,6,34331957,4,1405,0,34336541,14,25475,1,54,34410391,22,31589,1,51,34414591,36,146181810786251351367,0]) (.leaf 17 [34418581,5,0,0,34470523,21,5,0,34471673,9,0,1,4,34490357,15,3,4,5,28,39,47,34508683,6,110981,0,34511863,8,0,1,27,34598751,2,0,0,34598911,15,0,0,34602909,5,0,1,17,34602931,4,17,0,35313241,2,0,0,35313311,2,0,0,35342089,1,0,0,35459033,6,0,0,35781001,14,31827,0,36119329,4,0,1,0,36119689,4,0,0])) (.node ⟨37364101,6,[3],19⟩ (.leaf 18 [36191647,13,7,2,35,48,36400327,20,31352709,1,1,36457879,4,3,0,36457951,11,27367,2,19,24,36474523,12,389,0,36478903,20,0,1,43,37125967,11,0,0,37219691,7,3,1,22,37224163,8,5,1,11,37224377,3,0,0,37228001,7,5,0,37250497,3,0,0,37257317,2,0,0,37257481,17,194397,0,37258561,5,0,0,37258751,6,3,0,37282151,8,0,0,37283011,11,0,3,3,19,27]) (.leaf 17 [37408297,2,6320115,0,37412863,10,0,1,27,37414033,8,5,0,37422821,4,0,0,37457249,1,0,0,37464053,3,0,0,37541783,2,0,0,37618201,17,13846567555,1,35,38172521,1,0,0,38215951,1,0,0,38221221,2,0,2,2,7,38221231,1,0,0,38250143,1,0,0,38252217,4,0,1,15,38268133,28,516217,0,38272951,28,3,6,19,27,59,80,99,104,38273023,28,0,2,75,90]))) (.node ⟨41176627,2,[],0⟩ (.node ⟨39464227,3,[],0⟩ (.leaf 18 [38445727,4,0,1,3,38469103,12,5,0,38516953,2,5,0,38536149,10,0,0,38541913,9,0,0,38947471,10,11,1,3,38954641,4,0,1,3,39091111,9,3,1,10,39140051,3,0,1,4,39159901,12,3,3,11,35,43,39160631,5,0,1,7,39249943,18,206957,1,26,39262831,7,74337,0,39263269,7,0,2,0,11,39319289,8,0,0,39339773,2,30567,0,39362059,17,0,1,32,39364957,8,3,1,3]) (.leaf 17 [39468031,6,3,1,3,40103551,8,5482371,0,40119553,12,0,1,42,40127809,10,397,0,40135241,14,28239,1,22,40135937,13,3,2,12,36,40136023,16,93389,0,40241407,14,627,2,34,51,40287241,13,42601,1,24,40319593,20,0,0,40346233,7,0,0,40411927,10,2885370251,0,40438967,15,1885336451,0,40444689,7,0,0,40446181,4,7551627,0,40452067,15,5507,0,40500939,2,0,0])) (.node ⟨42818969,4,[],0⟩ (.leaf 17 [41180639,1,0,0,41244393,2,0,0,41246953,1,0,0,41249219,3,0,0,41489899,2,0,1,2,41498129,11,583,0,41498761,4,26735,0,41498897,14,139391,1,47,41503129,4,3,0,41504863,7,12122243,0,41573873,3,387,0,42346789,6,0,0,42454591,7,0,0,42457087,8,3,1,18,42497691,11,3202711,2,3,11,42669481,1,0,0,42732437,2,0,0]) (.leaf 17 [42902903,5,757,1,7,43541569,13,0,0,43614721,17,12837009503721,1,43,43614847,10,0,1,0,43629707,4,0,1,12,43629961,5,0,0,43879187,12,7,0,43933517,1,0,0,43951951,8,3,0,43952117,13,0,0,45720119,6,0,0,45733843,1,0,0,45742987,7,0,0,45743041,3,0,1,0,45761039,6,0,0,45770927,6,45039,1,15,45779817,8,5509,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab16 : GoodF := ⟨(.node ⟨57394049,7,[],0⟩ (.node ⟨51261593,8,[],0⟩ (.node ⟨49196219,6,[],0⟩ (.node ⟨47694991,7,[19],3⟩ (.leaf 18 [45798229,2,0,1,2,45833349,4,31,1,13,46089019,4,3,1,11,46121983,21,5,1,75,46126391,11,0,0,46131667,20,180565,0,46136981,22,1364209797,0,46137211,19,1415,2,3,43,46139503,14,5,0,46140671,9,4177283,0,47325407,3,0,1,6,47339521,3,0,1,11,47349481,11,1889527683,0,47491777,8,0,1,19,47589821,8,2179,1,5,47597441,6,0,0,47597507,3,0,0,47690449,2,0,0]) (.leaf 17 [47697857,15,0,0,47699563,14,0,0,47702623,19,11742827,3,11,27,59,47762431,1,37,0,47788681,8,111819,0,47868203,8,418465155,1,4,47938021,13,47053,1,3,47947187,16,3,2,31,63,47947763,9,0,1,14,47964541,13,508803,1,51,47972291,3,0,0,48304069,3,0,1,3,48812069,1,0,0,49132033,13,26581,0,49133199,1,0,1,1,49188039,4,80115,1,3,49193331,8,11191371,1,0])) (.node ⟨50145301,17,[8,32],41⟩ (.leaf 18 [49202003,15,28919,1,20,49664747,11,79317,3,14,20,39,49748059,6,3,2,11,19,49748113,8,0,1,10,49766057,2,0,0,49766347,2,0,0,49891381,14,0,1,40,49929161,14,19,0,49929287,14,52099,1,23,49930303,16,5,0,49938051,9,7,1,23,49938431,14,653,0,50050451,16,7401349,1,39,50055661,8,0,2,1,16,50063201,22,0,1,71,50137111,18,13,4,11,41,51,56,50138623,18,5963375,0,50142241,10,387,0]) (.leaf 17 [50157277,5,237,0,50200193,5,0,1,7,50200543,12,387,0,50200573,12,3423633,0,50317313,22,387,0,50331549,17,139463,2,2,63,50901727,12,0,1,3,50963449,6,3,1,19,51169177,3,0,0,51173761,5,23,0,51173887,10,5,0,51174173,1,0,0,51229387,2,0,0,51230021,8,0,0,51230149,16,3470157,1,27,51238891,6,0,1,19,51244201,4,0,0]))) (.node ⟨54690359,7,[],3⟩ (.node ⟨52719211,10,[],53848619761⟩ (.leaf 18 [51311543,3,0,0,51314141,5,0,0,51314223,9,1669,1,27,51314477,6,0,0,51439483,5,0,0,51440569,1,0,0,51634173,6,0,2,7,23,51635867,6,0,0,51648241,9,0,1,3,51658751,12,0,2,7,23,51718269,3,0,0,52211423,14,359,1,23,52214143,13,0,0,52214263,21,695385219,0,52504931,5,0,1,4,52578889,4,74363,0,52615699,18,59,3,32,43,67,52625407,20,41,1,51]) (.leaf 17 [52763353,3,577,0,52850639,8,3,0,52883687,1,0,0,52904909,5,3,0,52991933,9,0,1,15,52996261,11,147401,0,53994763,10,5,0,53995063,15,0,0,54001561,15,3309187,1,3,54001663,19,7418309,1,75,54073681,3,0,1,11,54179597,6,0,0,54263163,4,0,0,54269507,8,0,0,54433411,2,0,0,54548009,6,0,0,54690213,6,0,0])) (.node ⟨55598707,15,[2],28141⟩ (.leaf 17 [54712547,2,0,0,54989371,2,25699,0,55094089,21,6187907,1,48,55131197,7,0,0,55142257,1,0,0,55159021,2,0,1,3,55184167,1,0,0,55185691,6,3,2,3,19,55186707,3,0,0,55187033,4,24701,0,55200127,15,23,1,19,55331113,16,5,1,42,55381783,9,1348509801,0,55413413,2,0,0,55478009,6,0,0,55576531,10,0,2,11,35,55592317,12,3,0]) (.leaf 17 [55598741,12,0,2,23,39,55610357,14,0,0,55621599,15,5,4,15,19,27,45,56663587,14,143201,2,3,51,56664133,20,5,1,42,56754001,2,0,0,56908213,13,26407319,1,27,56951753,12,0,2,4,15,56957941,16,19938179,1,0,56960191,8,3,0,56960643,5,0,0,56960951,18,191318219107377539,1,23,57110527,21,3,1,51,57188503,16,0,1,26,57189367,11,5,2,19,35,57189733,13,11,2,27,43,57194551,15,1683,0])))) (.node ⟨68440427,2,[],0⟩ (.node ⟨63926143,23,[27],442199173⟩ (.node ⟨60460871,5,[],5⟩ (.leaf 18 [57409463,15,3,3,4,28,47,57501551,2,0,0,58370089,3,0,0,58381093,7,0,1,26,58381103,11,11680975184855,0,58459773,6,11,0,58516459,6,0,1,16,58535123,3,3,0,58587829,4,0,1,3,58703899,7,13,0,58893553,5,5,0,59121313,2,0,0,59890533,2,5,0,60337663,16,24833669,0,60348121,7,0,0,60361921,3,0,1,10,60444949,11,0,1,19,60457811,13,0,0]) (.leaf 17 [61039441,18,68198831,2,26,48,61114177,8,0,0,61520383,21,5,1,24,61588129,8,43993,1,16,61590973,22,0,1,11,61595383,15,0,0,61595551,11,3,2,8,19,62922277,11,0,1,19,62962573,10,389,0,63143029,15,0,2,35,59,63411293,1,0,0,63426721,13,3,0,63455677,16,3,0,63463297,21,82323,1,83,63463423,13,5,1,11,63831577,18,27083,1,19,63918661,9,241,1,32])) (.node ⟨65575037,8,[],155997⟩ (.leaf 17 [63955267,12,23,0,63962953,14,5,1,8,63963007,21,4300563942043011,3,2,18,83,65003299,12,0,0,65081531,9,4739,0,65086093,17,0,1,27,65090167,8,0,0,65090293,9,91969,0,65226071,8,0,0,65298563,5,0,0,65312417,1,0,0,65312543,6,0,2,12,23,65327273,6,3,0,65412363,4,0,2,9,13,65424293,10,140675,1,30,65424413,6,3,2,7,12,65565007,2,0,0]) (.leaf 17 [65590621,17,19,2,3,43,65593793,27,0,3,14,63,71,65616331,2,0,0,65616713,6,0,1,5,65617273,9,0,0,65651179,1,0,1,0,65678201,15,3,1,7,65927423,4,0,0,66572383,13,18375045,0,66576067,19,5,1,19,66584449,25,237,1,88,67108351,29,10005387,2,9,56,68306569,13,0,1,0,68307331,18,0,2,0,40,68307457,13,5,0,68307503,14,27292007,1,30,68433031,5,0,0]))) (.node ⟨74238589,6,[3],3⟩ (.node ⟨70366717,4,[],0⟩ (.leaf 18 [68538103,7,645,0,68550133,7,1534706051,0,68566861,5,3,1,8,68651363,14,7,1,7,68672951,4,0,1,5,68681597,10,23,0,68816581,24,44757,1,24,68832961,7,0,0,68849961,1,0,1,3,68935193,8,0,1,15,68941037,6,3,1,6,68941267,27,2021214568624359,0,69013153,10,0,1,11,69023743,9,0,0,69025087,11,29145,0,69197469,2,0,1,1,69197491,1,0,0,69205807,2,41,0]) (.leaf 17 [70540153,10,659,1,27,70540489,13,0,0,70621331,12,10043013,0,70648789,6,365,0,70659487,12,5,1,17,71000239,4,0,0,71269517,1,0,0,71545121,1,0,0,72380221,8,3,0,72387841,11,407919179625,1,16,72800653,18,1792262787,2,11,58,72807961,17,66548956231,0,72808447,16,0,1,19,72944593,3,0,0,72957463,12,0,0,74153123,15,0,2,15,46,74161663,19,5,0])) (.node ⟨75217953,8,[7,23],0⟩ (.leaf 17 [74238691,6,397,0,74243213,2,0,0,74342707,7,0,1,3,74342741,1,0,0,74439737,2,0,1,7,74448683,6,0,1,14,74522447,2,0,1,7,74559931,19,0,2,16,51,74639297,5,0,0,74728201,6,7,0,74817947,2,0,0,74845451,1,0,0,74845963,4,0,0,75074123,3,0,0,75103683,5,0,1,7,75197393,3,0,0,75207173,11,0,0]) (.leaf 17 [75938761,15,208461,1,35,76432283,4,0,0,76440981,1,0,0,76470637,1,0,0,76528513,19,0,2,8,75,76536631,23,77279,1,32,76545829,23,8519345929347,3,11,56,75,76796491,1,0,1,3,76870939,4,0,0,76933271,9,3,0,76939801,6,7,0,76964999,6,0,1,14,76989331,18,88845904765,4,19,24,51,58,77047007,5,0,0,77047221,5,41,0,77047231,7,3,1,0,77051759,10,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab14 : GoodF := GoodF.join ⟨45780197,9,[],0⟩ tab15 tab16 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab10 : GoodF := GoodF.join ⟨24887809,20,[8,59],3467907⟩ tab11 tab14 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab2 : GoodF := GoodF.join ⟨5056509,26,[1,13,35],475934360259398714757⟩ tab3 tab10 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab20 : GoodF := ⟨(.node ⟨100335583,20,[43],5⟩ (.node ⟨91536917,8,[23,31],0⟩ (.node ⟨82485633,1,[],0⟩ (.node ⟨80297653,19,[],442239⟩ (.leaf 18 [77072707,13,0,1,35,77080027,8,659,0,77894941,12,77269,1,10,77913293,8,1661,0,77949517,7,0,1,2,78190591,12,12320395,0,78218551,6,0,1,0,78320341,2,26581,0,78321281,2,0,1,7,78330533,2,0,0,78331711,9,0,2,19,35,78525589,12,0,0,78526537,9,0,1,0,78555943,21,90158742225,0,78635381,17,0,1,38,78681079,2,0,0,78729913,7,0,0,79075337,3,0,0]) (.leaf 17 [80356583,5,29037,0,80369283,1,5,0,80593921,9,193903,1,35,80691847,13,28903,2,3,19,80692363,8,0,0,80791169,3,0,0,80807473,18,0,1,11,80822263,21,7,1,11,80870807,15,213575,2,23,31,80872997,9,7,0,80904143,18,6797060500551,1,71,80992299,4,0,1,15,81002393,8,45265,3,4,12,20,81305137,2,0,0,82368941,1,0,0,82369087,6,413,1,2,82485229,6,0,1,18])) (.node ⟨85651849,2,[],3⟩ (.leaf 18 [82955693,1,0,0,82977329,8,5365891,0,82995803,2,0,0,82997081,1,0,0,82997331,3,0,0,83000633,3,0,0,83133699,1,0,0,83144017,8,0,0,83145301,6,0,0,83930363,3,13,0,84582179,15,43083,0,84684941,9,0,0,84693653,2,0,0,84917983,12,0,0,84918199,3,59,1,11,84995191,4,0,0,84995381,4,0,0,85135593,5,0,0]) (.leaf 17 [85662799,7,0,0,85665219,5,76867,0,85796769,3,0,1,11,85805949,1,0,1,2,87077803,13,5,1,27,87216487,12,0,0,87217493,2,0,0,87229693,21,5,1,27,87753017,12,91493,1,20,87775419,2,7,0,87947263,7,0,0,87948641,5,0,0,87949301,16,654183555137,1,39,91439477,6,0,0,91485847,8,0,0,91514041,1,0,0,91536901,20,415,1,16]))) (.node ⟨95581441,13,[42],7⟩ (.node ⟨94812619,1,[3],0⟩ (.leaf 18 [91560269,8,0,0,91560323,6,7,0,91980949,2,0,0,92206327,9,5,1,35,92206519,4,29121,0,92234551,4,25421,0,92243311,21,0,1,51,92243351,13,58585,0,92263291,23,0,3,3,43,72,92274421,16,1352633181288818627,0,92276599,1,0,0,92278051,7,2157,0,92281051,13,0,2,35,51,92383481,5,0,0,94631141,12,10576999,0,94678477,4,0,0,94690819,9,7419581,2,16,35,94752667,9,0,0]) (.leaf 17 [94898591,15,0,1,23,94916053,18,0,1,26,94921657,14,3,1,35,94922143,12,387,0,94979617,2,25935,0,95021503,17,0,0,95144417,8,0,1,7,95145987,15,128233,3,13,20,31,95146241,8,0,0,95173499,2,0,0,95383543,9,41,0,95389793,6,3,1,23,95433341,3,11,0,95435929,17,422111,1,16,95444801,21,0,0,95530447,3,0,1,2,95577667,2,0,0])) (.node ⟨99356671,19,[24],0⟩ (.leaf 17 [95645441,1,0,0,95726369,2,0,0,95735921,4,0,0,95876041,7,29,0,95895551,6,0,0,95900227,11,0,1,19,95929027,4,0,1,3,97347001,1,0,1,0,98271653,3,0,0,98272217,4,349,0,98375273,2,0,0,98386661,5,3,0,98388293,12,0,1,23,98391931,5,7,1,19,99324137,8,0,1,7,99329483,5,0,0,99356287,14,0,0]) (.leaf 17 [99551743,9,389,0,99615751,8,0,1,11,99745031,14,0,0,99776671,14,6322681,1,19,99856417,14,7077265240643,0,99876099,11,225,1,43,99876737,15,0,0,100111253,7,0,0,100126211,16,0,2,7,38,100138817,20,602859,2,47,63,100259357,4,0,0,100265791,8,3787,1,0,100266031,8,60847047,0,100268101,13,388473,1,26,100278271,21,4998972107,2,32,75,100316513,5,0,0,100323367,6,146019,0])))) (.node ⟨111198197,15,[6,39,47],831459⟩ (.node ⟨105985121,2,[],19⟩ (.node ⟨102636797,15,[22,52],0⟩ (.leaf 18 [100382767,22,0,1,83,100628483,5,3,0,100644861,3,0,0,100646911,17,3272309,1,27,100650623,5,0,1,15,100662501,14,0,2,1,10,100663097,13,0,2,29,44,101567477,1,0,0,101803453,11,0,1,43,102343711,6,49867,0,102366451,1,0,0,102458647,3,0,0,102459467,12,41943,3,23,31,47,102471661,3,0,0,102489733,4,0,1,11,102493763,5,11,0,102517621,2,0,0,102598471,11,5449107,1,43]) (.leaf 17 [102729241,4,0,0,102729631,18,31,1,67,102729727,14,0,1,35,102815683,10,3,1,26,102854887,1,211,0,103152877,9,77433,1,3,103243773,10,218241014212697,1,7,103266623,12,17,1,47,103268341,17,925236249475,1,19,103284539,13,0,0,103317491,11,0,1,23,104422901,7,7,0,105157651,3,0,1,10,105239551,18,1057545632369,0,105250013,18,0,2,4,15,105525883,1,0,0,105725741,5,0,0])) (.node ⟨109851571,8,[],3⟩ (.leaf 18 [105985783,12,5,0,105986549,8,387,0,105992513,12,0,2,7,23,107146471,3,0,0,107871433,22,226383,1,75,107981953,23,1894940549,0,107990041,8,0,1,24,108003019,14,96029834854991,0,108003121,15,0,1,32,108016421,3,0,0,108163063,12,0,0,108353603,4,3,1,14,108383903,6,45181,1,5,108544741,7,0,1,8,108544867,5,0,1,19,108821611,6,0,0,108866753,7,90324355,0,109200981,9,0,1,1]) (.leaf 17 [110228567,10,24901,0,110284387,2,0,0,110284591,11,17,1,32,110284757,7,0,1,23,110354893,3,0,1,11,110371381,6,7,0,110373287,3,0,0,110411557,15,3,0,110844109,7,0,2,3,11,110947891,7,0,0,110951291,3,0,0,110955367,14,90741,1,35,110956543,11,41165,2,27,42,111055967,2,0,0,111130613,3,0,0,111153053,3,0,0,111197413,8,0,0]))) (.node ⟨120889427,4,[],17⟩ (.node ⟨114806623,10,[],0⟩ (.leaf 18 [111220373,15,0,1,47,111229273,13,20948867,0,111243187,17,80487,2,3,32,111243253,1,0,0,112086901,6,497,0,112092303,1,0,0,113327173,8,5,0,113328577,11,0,0,113771783,14,3,0,113909729,11,3,0,113920511,6,0,2,7,22,114138677,1,0,0,114220543,21,46409,1,11,114220927,13,721,1,35,114367663,7,74491,0,114379831,11,6662885,1,43,114519991,5,3,1,11,114800311,12,30894483,1,0]) (.leaf 17 [114818303,5,3,1,12,114818853,7,0,2,11,23,114819069,17,25699,2,51,67,116750057,3,46287,0,116762263,12,23,0,117168577,3,5,0,117214129,15,14712161,0,117353851,2,0,0,117658861,6,0,0,117734501,1,0,0,117749829,8,17,0,117788493,5,0,0,119962097,8,0,0,119997347,4,0,1,15,120718111,11,3,1,19,120720109,7,35698775,0,120764773,12,7813,0])) (.node ⟨126886661,3,[],0⟩ (.leaf 17 [122073943,11,0,0,122215783,1,0,0,122221783,5,0,0,122228737,4,0,0,122228863,4,0,0,123040969,19,3,1,27,123041719,16,19105111467248874139556888949,1,11,123168739,3,0,1,0,123168769,6,29505,1,18,123341311,4,0,1,8,126225979,5,0,0,126285007,12,0,0,126405163,11,6039427,1,27,126552289,10,0,1,19,126826769,3,0,0,126834653,4,0,0,126861053,2,0,1,4]) (.leaf 17 [126903163,3,0,1,11,126903607,7,77417,0,127640353,10,0,0,127648057,12,7485870143981,0,127836937,24,389,0,127860223,19,0,2,27,75,127910473,16,0,1,27,127926013,23,913639,2,26,90,130006111,4,0,1,10,130162871,5,11,0,130272409,8,0,0,130445293,2,0,0,130517461,3,0,0,130605793,9,3187333,0,130607221,1,195,0,130625087,11,1496693516263,0,130646197,4,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab21 : GoodF := ⟨(.node ⟨161280841,16,[],1867⟩ (.node ⟨148724213,9,[],3⟩ (.node ⟨137944631,9,[7],0⟩ (.node ⟨136971659,5,[],3⟩ (.leaf 18 [131167681,8,1517961607,0,131181241,11,0,3,9,27,32,131201431,4,0,0,131223541,7,3,0,131306401,3,0,0,131362781,1,0,0,131626847,8,3,0,131629601,12,3,0,131637561,7,0,0,131653567,5,0,0,131653631,13,47969,0,131855853,3,0,0,133152769,15,41,2,19,43,133168771,23,32800651,1,42,136613011,13,0,1,3,136613137,8,60249,0,136614661,18,4028561,1,19,136883521,5,0,2,2,19]) (.leaf 17 [137125351,7,0,1,2,137125531,8,0,2,8,19,137218037,24,1495084310342019,2,76,95,137302621,3,0,1,3,137313923,14,160251,0,137346557,13,62205,0,137363063,16,413098883,2,14,63,137644679,12,30927,0,137665733,3,3,0,137688703,29,79196805,3,10,27,91,137755621,17,345392158089568493,2,43,59,137870123,6,0,1,14,137876981,3,0,1,6,137882623,18,427552421,0,137886691,13,3619213,2,11,35,137887481,10,0,1,20,137893877,11,371432926425,0])) (.node ⟨143107869,6,[1],80717⟩ (.leaf 18 [137961427,28,643,2,51,83,138051583,6,0,0,138370307,9,0,2,23,31,138383863,14,5,0,138394927,1,0,0,138410943,1,0,0,138411633,4,0,0,138412031,13,5,0,140258129,3,0,0,141072899,13,0,1,15,141242651,1,0,0,141244301,5,5,0,141290171,2,0,0,141299213,2,30055,0,141618233,2,78177,0,141845503,6,0,0,142000351,12,48845,1,26,143093571,3,0,0]) (.leaf 17 [143131673,2,0,0,144469993,8,5,0,144479263,11,0,1,11,144692497,2,195,0,144699817,11,0,0,144751099,15,1063247491,2,19,59,145591969,12,5507,1,24,145607479,17,168550333819,1,19,145816201,9,96987,2,10,35,147164551,29,65206853731,1,107,147730423,8,391,0,148297193,9,124027,0,148477177,6,0,0,148478257,7,643,0,148503443,3,0,0,148504063,17,391,1,42,148504567,17,0,1,2]))) (.node ⟨156040201,10,[3],0⟩ (.node ⟨151887871,18,[3],27093⟩ (.leaf 18 [148879403,2,0,0,148897663,10,0,0,148994241,6,0,1,23,149010751,2,3,0,149020229,14,586059,1,14,149029801,7,0,0,149034817,7,0,0,149113771,12,0,1,35,149130887,11,0,2,6,36,149278847,13,0,1,22,149691377,6,0,1,20,150167351,5,0,0,150208321,13,1781532811893,1,43,150424207,10,0,0,150435903,12,10576465,0,150454207,7,0,0,151868251,5,0,0,151869331,6,113011,0]) (.leaf 17 [151895047,22,983706159312459,0,152581483,2,0,0,152705181,1,0,1,3,152884397,6,3,1,12,152941213,4,0,0,153047683,17,0,0,153064063,19,0,4,11,27,43,58,153073189,22,23769318846722273519,1,18,153595133,5,0,0,153875929,10,27471,0,154069121,5,0,1,7,154094461,10,791515152851,0,154144607,13,0,0,154187447,3,0,0,155824867,9,0,1,34,155826841,15,3,1,3,155899033,7,0,1,27])) (.node ⟨157876221,6,[11,22],32605⟩ (.leaf 17 [156132911,1,0,0,156411163,6,11,0,156437101,6,0,1,3,156513533,3,0,1,6,156513751,13,0,2,3,51,156523279,3,0,1,8,156615827,8,1547616643,0,156640517,2,0,0,156642429,3,0,1,11,156680119,10,46935,0,157053073,7,5,1,9,157053823,18,27999,0,157127653,16,5827717,1,11,157252033,4,3,0,157345463,8,5307783,0,157359019,1,0,0,157844093,3,0,0]) (.leaf 17 [157876223,7,0,1,5,158150011,3,41289,0,158150483,1,3,0,158150663,2,0,1,7,158157633,5,0,0,158161837,2,0,0,160021651,6,0,0,160411753,6,0,0,160414081,15,142061,2,3,58,160462849,8,387,0,160478089,16,0,2,0,51,160479223,15,31,0,160527623,13,0,1,23,160536001,2,74727,0,160536127,17,0,1,35,160543433,14,8411641062497,0,161191957,5,3,1,3])))) (.node ⟨191164951,1,[],0⟩ (.node ⟨171611831,5,[6],0⟩ (.node ⟨165927959,4,[13],0⟩ (.leaf 18 [161373103,22,41837019015239,3,11,59,75,161378743,17,91103,0,161383693,6,0,0,161583001,12,0,0,161722487,19,38231407360899,0,161978521,6,3,1,10,162004683,5,7,0,162004989,8,129871,2,1,11,164632259,13,5,1,15,164717689,6,0,2,11,19,164717989,3,0,0,164722429,4,3,0,164734697,5,41,0,164734757,2,3,0,164737691,8,0,1,23,164976521,4,0,0,164996749,4,0,1,3,164999099,1,0,0]) (.leaf 17 [165952103,2,7,0,165993339,14,0,1,19,165994471,3,0,1,3,166001383,5,0,0,166012141,6,3,1,19,166012927,7,0,0,167851673,5,229,0,167859329,2,0,0,168500537,1,0,0,169360561,13,0,1,35,169369801,4,0,1,3,169375111,10,0,1,35,169386899,7,5,1,15,169387229,17,76481,1,47,169807621,4,0,0,169990573,1,0,0,169990761,3,0,1,5])) (.node ⟨183601423,4,[],0⟩ (.leaf 18 [171611903,4,0,0,174432967,8,0,0,174459391,6,25705,0,175851233,5,0,1,14,175876481,3,28493,0,175898591,15,0,2,37,55,175898623,21,707962243,0,182969989,7,95203,1,11,182972329,1,0,0,183028009,2,0,0,183083581,1,0,0,183101927,3,0,1,6,183106187,14,0,0,183111521,7,20374917,0,183118323,15,133120982397,3,15,23,27,183119141,4,82819,0,183332711,3,0,0,183600601,6,129137,0]) (.leaf 17 [183810569,5,0,0,183901819,5,77161,0,184526581,20,0,2,43,72,184533593,6,0,0,184549013,15,0,1,6,184561149,13,28009,1,9,189319789,12,7,0,189357709,2,57851,0,189398107,10,49980859,1,3,190042247,5,0,0,190291847,1,0,0,190359223,12,0,0,190359283,6,3,0,190389891,2,0,0,190751503,14,0,0,190763257,11,0,0,190872823,14,0,0]))) (.node ⟨200523871,1,[],0⟩ (.node ⟨198658501,3,[],0⟩ (.leaf 18 [191431861,17,2192348369113604812917,3,3,11,19,191472811,8,17,2,8,24,191494731,4,52498068453,0,191790847,10,0,1,19,191888887,5,3,1,19,194737663,11,94551,1,42,195000499,8,24827,1,0,195014621,4,0,0,195258279,14,5,3,15,43,47,195270501,1,0,0,196522279,3,13,0,196535149,15,408309,0,196540153,2,0,0,196545407,5,158697,0,196770263,3,77695,0,196771863,10,0,3,5,14,39,196772837,4,129007,0,196785137,4,0,1,15]) (.leaf 17 [198658861,5,0,0,198689087,8,0,0,198712831,14,0,1,3,198992671,6,0,0,198992743,5,0,1,8,199102471,13,0,2,3,43,199233409,6,0,0,199466471,6,5,0,199717149,7,5,1,1,199721089,23,29049,1,18,199753347,15,0,1,6,199753471,14,360043,1,51,200210383,8,3,0,200223103,8,0,1,11,200253377,13,0,0,200277443,25,3745469827,1,15,200519821,6,0,0])) (.node ⟨204024991,5,[],77433⟩ (.leaf 17 [200548351,13,948187,0,200555743,18,37725827,1,11,200559031,5,43,0,200581207,17,81127,0,200627933,11,7,0,200634307,14,44353,1,19,200634367,11,5,0,200669701,16,508620207851,0,200801921,1,0,0,201261061,7,53,0,201325001,19,41289,1,7,201325053,14,485093,2,7,47,201326143,16,0,0,203841223,3,0,0,203854177,5,3,0,203854303,6,3636099,0,203920471,14,3,1,43]) (.leaf 17 [204168247,14,143065,2,3,35,204851461,5,0,2,3,19,204918923,10,63477,1,15,204919707,5,643643242333,1,15,204921993,11,30545,0,204930451,1,0,0,205019621,1,0,0,205256957,6,371027,0,205284973,6,53,0,205430689,22,0,1,27,205446169,13,100053069689,1,16,205459327,11,42187,1,19,205525321,14,12471404357191,0,205526143,19,665285,0,205747081,1,0,0,206281357,8,0,0,206305753,6,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab19 : GoodF := GoodF.join ⟨131144717,4,[7],3⟩ tab20 tab21 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab23 : GoodF := ⟨(.node ⟨273936967,8,[19],93305⟩ (.node ⟨229601921,9,[23],0⟩ (.node ⟨220658933,13,[12,28],3336429⟩ (.node ⟨215717353,13,[],0⟩ (.leaf 18 [206491637,2,7,0,206544059,4,139349,0,206568881,4,0,0,206569471,26,622703426468345637881920945013,1,83,206608733,4,0,0,206635003,10,0,0,208834609,17,6614310576386905,0,208855691,6,0,0,210019237,3,0,0,210475133,17,1776726206407,0,210902803,4,0,0,211577663,14,12016930545989,1,44,211621467,2,751,0,211946367,2,0,1,5,211966031,1,0,0,214058881,23,39660679,2,26,90,214059007,23,0,0,214284751,1,0,0]) (.leaf 17 [215950723,13,0,0,215979979,9,42607,1,19,216018899,2,0,0,216433727,1,0,0,216541141,10,53081089123,0,216878839,1,27255,0,217086809,10,0,1,15,218355253,18,0,0,218425341,13,48615,0,218799103,4,3,0,218850127,1,0,0,219598621,3,0,0,219702319,12,397,1,16,220166311,11,434781,2,3,27,220379647,15,0,0,220569409,1,0,0,220657547,8,3,1,6])) (.node ⟨224171851,2,[],0⟩ (.leaf 18 [220696603,12,0,0,220800511,16,0,0,220800893,16,32666765,2,7,39,220834163,7,0,1,7,220854799,2,0,0,221326921,2,0,0,221626493,1,3,0,221688217,12,3358447,0,221701093,2,0,0,221760757,8,0,1,3,221895773,6,0,0,221899729,5,3,0,221900551,10,877752610421,1,26,222279167,6,3,1,15,222373877,11,0,0,222394831,8,349,0,222441263,5,46051,0,222486373,7,0,0]) (.leaf 17 [224184533,1,0,0,224444267,1,0,0,226633151,4,0,0,226656751,14,0,2,11,27,226656823,12,389,1,43,227028247,12,0,2,19,35,227797741,2,0,0,227806939,10,0,1,19,227807011,7,3,2,0,19,227816283,6,392189,1,11,227835841,8,0,0,227839351,3,0,1,2,228725983,7,0,1,27,228815863,7,201,1,27,228890551,7,0,1,0,229566853,14,643,0,229600621,18,3,3,3,16,59]))) (.node ⟨255311743,28,[27],5873753⟩ (.node ⟨241813433,4,[],0⟩ (.leaf 18 [229637487,12,0,0,229637633,3,0,1,4,229637851,11,17,1,2,233378153,7,0,0,233487799,1,11,0,233524591,4,6365553,0,233525177,4,0,1,6,234426307,5,45891,0,235575161,1,0,0,235576767,8,10515317,1,13,239464487,18,145753,1,31,239561941,6,42611,1,19,239994311,3,0,0,241326017,4,0,0,241348937,19,10386687595,0,241436033,3,0,0,241778237,3,0,0,241780027,9,387,0]) (.leaf 17 [241855657,1,26061,0,244422223,8,5,0,244426003,2,0,0,244444441,10,0,0,244457347,4,0,0,248625079,1,57923,0,251688491,5,3,1,7,252391879,14,31589,1,35,252449857,6,0,0,252877957,2,13,0,253092527,2,0,0,253317121,9,0,0,253540991,5,0,0,253773311,2,0,0,253790833,1,0,0,255265123,14,5,1,24,255295627,13,1480060805,1,3])) (.node ⟨261345463,11,[],61893⟩ (.leaf 17 [255327769,16,3488979,1,18,255658267,23,132240913279,0,255719521,13,0,1,48,255721471,19,0,1,0,255850531,19,158573,1,27,255850591,8,0,2,0,19,255852511,16,198078164959,1,0,260413627,5,0,1,3,260422481,5,0,0,260569837,14,5,0,260875003,5,114051,0,261198229,5,3,0,261217829,1,0,0,261249689,3,0,0,261250049,4,0,0,261295613,6,0,1,7,261344903,10,14707797,0]) (.leaf 17 [261345631,10,23,1,19,261649337,4,0,1,12,262277473,1,0,0,262361371,4,0,0,262433303,8,12219317,2,14,28,262450133,10,0,1,39,262463077,11,0,0,262473667,8,0,0,262681417,3,5,1,2,262712803,5,0,0,263711527,12,0,1,3,266305411,21,734291,3,3,64,72,273226021,11,6187907,0,273230143,8,3,0,273296773,3,5,0,273761581,2,0,0,273765899,11,5,0])))) (.node ⟨307779833,12,[],0⟩ (.node ⟨286215257,3,[],0⟩ (.node ⟨275774699,13,[30],0⟩ (.leaf 18 [273946111,4,0,1,11,274202101,5,0,0,274234321,10,50125,0,274250701,13,0,1,35,274430893,1,0,0,274434677,12,0,0,274481141,2,0,1,7,274605451,10,3,0,274655743,7,0,1,27,274692983,8,0,0,275378143,15,94447,0,275380171,17,916845,4,3,26,43,67,275382271,9,0,1,0,275399653,3,0,0,275478661,7,0,2,3,19,275708611,1,0,0,275741561,6,3,0,275765071,11,899,0]) (.leaf 17 [275799161,10,14630531,0,275870761,1,0,0,275872421,2,0,1,7,275917301,1,0,0,276052229,1,0,0,276100351,8,0,0,276103157,5,29393,0,276690881,2,0,0,280429843,4,0,0,282163081,12,13,0,282473041,6,0,0,282596497,4,0,0,282637129,15,172531,3,27,43,59,282908089,6,0,1,11,282919241,1,0,0,283690937,3,0,0,286186951,11,7,0])) (.node ⟨299759377,1,[],0⟩ (.leaf 18 [286215737,6,0,1,5,288924403,9,479,0,288942943,11,0,1,27,291198241,5,0,2,2,11,291680353,14,143485,0,291682231,23,231,2,51,91,291791233,14,5,0,295424797,1,0,0,296938387,7,3,0,297009133,10,0,0,297793241,3,0,1,7,297793303,5,0,1,11,298070013,3,97647,0,298092071,9,147307,0,298557569,8,0,0,298911757,3,7,0,299230723,1,0,0,299312191,2,0,0]) (.leaf 17 [300367937,1,0,0,300372161,5,0,0,300416451,2,0,0,300871811,7,0,0,300951713,4,0,0,303720121,9,0,0,303775741,23,21910496800247,4,10,26,43,67,303792127,16,0,0,305162479,4,58225,0,305162839,6,2289418637,0,305348513,1,0,0,305530651,3,0,0,305932967,7,0,2,6,20,306016913,2,0,0,306151423,29,681,0,306181783,26,208826705219435397,0,306683543,7,0,0]))) (.node ⟨320956177,7,[3],3⟩ (.node ⟨313028671,8,[],3303815⟩ (.leaf 18 [308139023,4,3,0,308188893,9,0,2,7,9,308189181,5,25424337875069,1,3,308281201,2,0,0,308284667,2,0,0,308320291,9,58675217271,1,3,308320351,13,0,6,11,19,24,32,43,48,308321687,15,0,2,12,23,308397029,3,0,0,311575567,6,0,0,311652539,7,0,0,311653133,9,113174173,0,311653681,10,3,0,312080401,11,1011,0,312163841,7,189718931821,0,312248981,5,0,0,312728887,9,0,0,312762367,6,43983,0]) (.leaf 17 [313284847,5,0,1,3,313285631,5,0,1,6,314105803,8,14708179,0,314107831,8,0,0,314543933,5,0,1,7,314621813,7,7,1,15,315612727,2,0,0,315713903,5,0,0,315752447,5,0,0,316301287,4,42477,0,316315163,1,0,0,316317581,11,0,0,316323613,5,0,1,11,319415353,4,3,0,319938781,9,0,0,320828161,7,0,2,19,27,320828383,7,29763,0])) (.node ⟨323614299,4,[14],0⟩ (.leaf 17 [321088511,10,44631,0,321843203,1,0,0,321931073,13,0,0,322378153,4,0,1,11,322381231,10,97637,0,322383091,3,0,0,322457983,12,2437,0,322733023,12,0,0,322955161,3,0,0,323051173,2,0,0,323352157,3,0,0,323444357,14,5882243,1,39,323485079,18,0,0,323485663,18,7776379,0,323548717,4,0,0,323569073,6,13,0,323600383,11,0,0]) (.leaf 17 [323970123,2,0,1,5,324009057,2,0,1,3,324009263,2,0,0,324009363,4,0,1,15,324009571,8,3617159,0,324009977,9,41169,0,326464833,3,0,0,329922811,1,0,0,329941481,5,0,0,331834423,2,0,0,331855051,2,43591,0,331855301,3,0,0,331987489,11,0,2,18,24,331987501,13,0,0,332044091,9,0,0,332533973,3,0,0,335720629,2,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab24 : GoodF := ⟨(.node ⟨411551641,5,[10],0⟩ (.node ⟨383580671,5,[6],3⟩ (.node ⟨367743559,3,[],0⟩ (.node ⟨351642387,1,[3],0⟩ (.leaf 18 [338750357,8,13,0,338773787,7,0,0,338774447,5,0,1,7,338775961,12,11,1,19,339594511,2,0,0,339976841,4,0,0,339980573,2,0,0,339981337,3,0,0,340039913,3,0,0,342650753,7,128501,0,348932627,5,77907,0,349048771,16,86068970371,1,19,351011581,12,43633,1,11,351076351,20,240225,0,351100853,4,0,0,351101189,4,5,0,351552641,5,0,1,6,351617023,6,0,0]) (.leaf 17 [351663493,5,0,0,351679511,9,26611,0,351699539,10,0,0,351752291,1,0,0,351754243,8,0,0,351796577,8,3,2,7,20,351797237,13,637783811575,1,39,365731679,3,3,0,365941189,2,0,0,365944531,2,0,1,3,366169067,14,190843437023,1,54,366212363,6,3,0,366215167,19,1538545069192671,0,366232313,3,0,0,366238409,4,0,0,366241219,3,7,1,3,366241583,5,0,0])) (.node ⟨380577667,12,[],389⟩ (.leaf 18 [368823901,5,0,0,368930831,6,3,0,368973463,17,0,2,27,58,369031157,18,704855008245,2,15,63,369065297,14,691695763,1,44,369076529,1,0,0,369095837,16,25315,2,31,60,369112207,10,0,0,369122907,3,0,0,369125157,5,0,0,369532673,2,0,1,7,369534233,4,0,0,378524491,15,2445,0,378796153,11,0,1,42,378796213,9,29,0,379938407,9,3,0,380060903,2,0,0,380280071,10,5,1,38]) (.leaf 17 [380583521,3,0,1,7,380755967,14,17446310274241,0,381487423,8,0,0,381526027,15,0,1,2,381558169,3,0,1,3,381584383,11,261923991635,1,26,381620983,11,0,0,382074967,12,0,0,382309387,4,0,0,382331617,7,5,1,3,382863721,12,0,1,8,382889893,14,7,0,382913977,12,11,1,35,382944171,2,59713,1,3,382991897,13,0,1,31,383479597,6,391,0,383580669,13,189413,2,27,43]))) (.node ⟨400446463,6,[],0⟩ (.node ⟨393612931,5,[10,19],0⟩ (.leaf 18 [383582207,6,0,0,383592721,6,43201,0,383639551,8,0,0,383644817,4,0,0,383707567,19,0,2,2,35,389473867,1,0,0,390000997,11,3,2,3,19,390028481,5,0,0,390478993,15,389,1,26,390501437,1,0,0,393022501,5,0,0,393031081,10,29297,0,393504121,4,37,0,393543723,6,0,1,9,393550489,4,0,0,393567533,4,3,0,393571327,6,7,0,393591011,9,257649,0]) (.leaf 17 [397296547,6,0,0,397353917,6,0,1,15,397425151,16,749809,3,10,19,43,397425661,16,304663818717,1,48,397984831,4,0,0,397984903,5,0,0,398124553,1,0,0,398133763,4,0,0,398204941,17,63305,1,64,398206849,12,0,1,3,398418431,2,0,0,398932181,5,63695,0,398982407,12,17280061845635,2,5,47,399434297,6,146387,1,7,399506313,15,0,3,10,12,37,399506567,11,0,1,36,400403597,15,0,2,23,28])) (.node ⟨407708227,10,[1],8103968026063⟩ (.leaf 17 [400504843,18,0,0,400506563,19,165074682243,3,15,23,44,401023261,5,0,0,401037461,2,0,1,7,401096887,10,0,0,401116549,6,927,1,16,401162407,10,0,1,2,401208331,7,780797,1,19,401219753,6,3,1,7,401267933,12,0,1,14,401285281,10,0,1,27,401291941,13,13,0,401603459,14,26739,0,402497551,16,3747697,2,19,40,402603647,13,3,1,47,402650111,12,0,1,38,402651967,14,3,1,34]) (.leaf 17 [409836421,4,0,0,409839033,6,10515913,0,409839411,6,7,2,11,21,409843983,13,4076933,1,47,409869001,6,1351,1,19,409892863,13,3,1,26,409943873,1,0,0,410103661,1,0,0,410113121,1,0,0,410513149,1,0,0,410868751,6,3,0,410918527,9,64239,2,3,19,411025129,5,0,0,411212773,1,0,0,411262153,18,809242878405,0,411500281,1,0,0,411549793,3,0,0])))) (.node ⟨454195561,1,[],11⟩ (.node ⟨432539521,3,[],999⟩ (.node ⟨420951871,14,[],433367179⟩ (.leaf 18 [411551743,12,0,1,27,412561927,7,5,0,412585721,4,0,0,412613869,13,398238786037,0,412971007,11,13,0,412975091,6,0,0,412975103,9,0,1,12,413000033,5,0,1,7,413066109,12,90311,2,18,30,413087921,13,0,0,413800211,2,0,0,413826977,10,0,0,417714049,13,90724924871,0,417714103,15,31591,0,420037987,5,0,0,420577249,4,25311,0,420949463,6,13,0,420951799,24,3637185,1,59]) (.leaf 17 [421000051,6,0,1,2,421002461,14,3,2,23,38,421003253,21,25063043,1,46,421748819,1,0,0,421752637,1,0,0,421804783,8,5,1,27,422127887,1,0,0,422902997,1,0,0,423155207,2,0,0,423160133,1,0,0,423895721,1,0,0,423961043,2,0,0,423967169,4,0,0,423970051,6,0,0,431433883,17,56797330939,0,431488201,20,3500353,0,432009913,12,0,0])) (.node ⟨441487651,10,[],160071⟩ (.leaf 18 [432573067,10,44993,0,433437789,7,0,1,13,433535539,3,0,0,433535611,4,3,0,434099451,5,32767,0,434179399,1,0,1,0,434253297,7,7,0,435179791,1,0,0,436803449,10,210293,0,437595281,7,0,1,7,439092721,15,0,1,58,439940191,5,0,0,440332621,6,7,0,441049537,13,0,1,35,441139061,3,3,0,441315083,3,0,0,441317887,17,56570036425,1,51,441405899,5,0,0]) (.leaf 17 [441493529,3,0,0,441496253,2,0,0,442648081,5,0,2,0,19,442653019,16,567537,0,442655477,9,0,1,31,443287289,1,0,0,443376667,14,0,1,3,443521513,8,0,0,444173707,1,0,0,444531197,1,0,0,444612247,20,0,0,444792787,14,0,1,34,444823529,2,0,0,444828637,5,0,0,444920383,16,3,1,27,453290177,2,0,0,453313429,14,95544262605,0]))) (.node ⟨483555857,3,[],0⟩ (.node ⟨459275701,9,[10,19],0⟩ (.leaf 18 [454452863,13,65277,0,455034623,1,0,0,455570911,9,3,2,3,35,455595409,5,3,1,19,455607881,5,0,0,455607993,2,0,1,7,455614021,15,27293049,2,27,35,455638789,20,23,1,43,455639297,4,0,0,455663613,5,79317,0,457517791,5,0,0,457628683,1,5,0,457722913,16,0,0,457781101,9,14741325,0,459143049,4,199,0,459201241,6,0,0,459259903,11,3,0,459274901,11,42611,0]) (.leaf 17 [460103911,9,209657,0,467027957,4,0,0,467471633,1,0,0,467474601,1,0,0,467529659,3,0,0,468654223,2,0,0,468668833,10,0,0,469046629,4,0,0,469096009,5,7,0,469631119,1,0,0,470577929,3,0,0,470581141,4,0,0,471153461,5,0,0,478881503,4,0,0,478928357,11,933103,1,4,479100007,3,5,1,3,479989261,2,61537,0])) (.node ⟨507341813,7,[],0⟩ (.leaf 17 [483665851,6,124523,0,483745477,10,0,1,18,483768449,13,343887,0,488888779,6,225,0,492107089,4,0,2,3,11,492167167,18,0,2,2,35,492704959,5,0,0,492727783,12,41,0,492761887,6,7,0,492762847,17,387,1,3,492764407,5,29145,0,502257149,1,0,0,502265039,3,0,0,503313757,4,0,0,503378089,3,0,0,504779557,18,2849096095,0,506605159,10,0,0]) (.leaf 17 [507447169,20,26969,1,11,507534533,2,0,0,507707383,10,3,1,26,510591253,14,0,0,510593689,14,0,0,510655051,16,0,3,19,35,59,511378561,4,0,1,0,511442941,17,12189587,0,511595011,15,0,0,511611391,9,0,0,511701181,9,42607,0,511703623,11,389,0,511705021,18,0,2,3,35,520652057,5,0,0,520721209,9,0,1,16,520825303,4,5,0,520844291,4,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab22 : GoodF := GoodF.join ⟨337001003,4,[7],0⟩ tab23 tab24 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab18 : GoodF := GoodF.join ⟨206449743,2,[7],0⟩ tab19 tab22 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab27 : GoodF := ⟨(.node ⟨642177021,11,[3],918466700391⟩ (.node ⟨596055371,5,[],0⟩ (.node ⟨550689121,2,[],0⟩ (.node ⟨526550233,4,[],5⟩ (.leaf 18 [522388591,20,0,2,35,67,522624511,10,33338243,1,1,522690943,5,0,0,524585849,4,0,0,524676427,4,0,1,2,524676577,11,0,1,3,524695193,11,3,1,31,524728853,14,0,2,15,47,524772691,2,0,1,0,524893573,1,0,0,524898757,8,0,1,3,524899801,11,390981,0,524938123,3,0,0,524939587,9,0,1,19,525193849,5,0,1,11,525196261,5,0,1,0,525197251,3,0,0,526506901,4,29,0]) (.leaf 17 [527419057,3,0,0,532610821,19,614873,3,19,51,67,532672417,17,0,0,536866807,23,3,1,67,546461569,10,37,0,547351711,9,123087,1,11,547534591,9,20361112581077,0,547875841,2,0,0,548330113,5,0,0,548337781,4,31,1,11,548403679,4,397,0,548500643,1,0,0,548805191,9,0,0,549322741,9,0,3,0,10,35,549449501,7,32755,0,550580567,5,30823,0,550629271,15,2179,1,51])) (.node ⟨553534783,12,[],5⟩ (.leaf 18 [550695211,18,0,2,11,58,550756351,19,63427,1,11,550760341,17,11,1,64,550764541,9,124375,3,2,19,35,550790329,1,0,1,3,550956271,4,0,1,11,550957321,10,0,1,19,551025637,11,124728165115,0,551482859,15,0,0,551508221,1,0,0,551524853,11,0,1,23,551598311,13,0,0,551773931,2,0,0,551778523,13,0,1,26,552088843,5,5,0,552105223,11,0,0,552205973,5,0,0,552206303,6,0,0]) (.leaf 17 [553580543,5,0,0,559918997,1,0,0,560858863,4,27585,0,566509081,2,0,0,567959367,5,260603,1,17,577855207,12,0,0,578806999,11,0,0,582360931,8,3,1,27,582405223,16,0,0,582430207,15,0,0,583659163,2,0,0,583663543,16,0,0,588658207,7,0,1,19,593187949,9,53123,0,594017171,4,146257,0,594018293,10,0,2,30,36,595975503,1,0,0]))) (.node ⟨616578429,7,[2,11],0⟩ (.node ⟨607551103,16,[27],155891⟩ (.leaf 18 [596127617,24,281251913163251,0,596183381,4,0,0,596233607,12,0,0,596473357,12,0,0,596575853,2,0,0,597112331,6,13,0,598601257,2,0,0,598754249,1,0,0,598767643,10,5,0,599046103,4,0,0,599052133,2,0,0,599053111,1,0,0,600596069,1,0,0,600669331,4,0,0,600817663,12,0,1,11,600832329,9,74847,1,31,601743621,12,136757800840913385,0,607501897,4,0,0]) (.leaf 17 [607551487,15,0,0,607576063,18,0,1,11,610758053,2,32335,0,610820237,6,0,0,611761413,1,0,0,612228103,13,35124101,0,612366631,21,17974525381338587,0,613626331,4,0,0,614370397,4,0,0,615131161,13,0,1,24,615497833,2,0,0,615505663,6,0,1,11,616269763,3,0,0,616272793,2,0,0,616575963,12,28009,0,616576481,12,3,1,23,616577609,6,0,0])) (.node ⟨628215617,13,[],44397⟩ (.leaf 17 [616640581,10,0,0,616644547,17,25075,2,3,67,623159527,10,0,1,19,623298601,3,0,0,623299457,10,0,1,31,623305463,9,502235,0,624163961,8,3,0,625448449,10,188649,2,2,11,625711543,5,0,0,625990343,7,0,1,5,626055007,7,0,0,626571263,4,0,1,7,628062103,15,0,0,628139233,14,52250571201,0,628204639,12,45525,1,2,628206391,8,3,0,628215103,13,0,1,42]) (.leaf 17 [628215797,14,0,1,4,628514743,10,0,0,629083037,4,0,0,629087063,5,0,0,629140061,6,0,1,22,631427807,4,5288067,0,631504891,6,3,1,11,638829883,2,0,0,641838569,7,0,0,641912353,10,0,2,11,27,641912737,6,0,0,642046849,9,211161,1,19,642064831,7,0,1,2,642072503,9,306505,0,642174991,10,0,3,3,25,35,642176201,14,0,0,642176643,11,552005,0])))) (.node ⟨738191861,11,[],5⟩ (.node ⟨679947967,1,[],0⟩ (.node ⟨652975649,5,[],0⟩ (.leaf 18 [644755483,15,0,0,644809801,5,0,2,10,16,645538801,1,0,0,645848353,5,0,0,646573243,15,6273415,0,646578103,9,112859,0,646891799,9,5,0,646905823,10,0,0,646966783,9,7,0,646969541,14,0,0,647097527,11,25163,1,31,647101033,15,0,1,59,647232713,12,107227,2,14,31,647939937,3,0,1,1,647940143,3,0,0,648018011,3,0,0,650438809,3,0,0,650441023,1,0,0]) (.leaf 17 [658528909,14,1976442579915,1,11,658975949,9,1369154435,0,663714293,4,0,0,663761023,11,53105215455,0,663829331,1,0,0,663964303,1,0,0,663966119,3,0,0,663970651,4,0,1,3,663978457,2,0,0,664004993,3,11,0,664998179,3,5,0,665035921,5,7,0,671433851,3,0,0,676724213,3,0,0,677500703,7,0,0,677548843,7,28629,0,677551423,14,5,0])) (.node ⟨732336737,13,[15,39],478501011163⟩ (.leaf 18 [679958281,2,0,0,681084741,2,0,0,682780201,4,31435,1,10,685094161,5,0,0,698012447,1,0,0,698096267,12,3,1,6,698097653,2,0,0,702058801,2,0,0,702147347,10,6464707,1,39,703187573,3,3,0,703243813,3,217,0,703355803,2,0,0,703404109,5,13,0,703507937,6,26591,1,15,703592483,6,29,0,703593077,10,0,0,731876287,1,0,0,732296213,4,0,2,4,14]) (.leaf 17 [732340801,10,12710707803267,1,0,732340927,16,4715660021,1,35,732355199,5,5,0,732428939,11,0,1,31,732472469,6,0,0,733333323,1,0,0,733333529,2,0,0,734404873,3,0,0,735242203,3,0,0,735480997,7,3,1,3,736498027,1,0,0,737498299,6,0,0,737503159,3,43859,0,737652079,4,3,0,737951671,19,7,2,59,75,738124451,18,3520895,1,7,738170921,8,27479,1,23]))) (.node ⟨786141793,1,[],0⟩ (.node ⟨763426753,9,[],161302474213⟩ (.leaf 18 [738196051,14,96099,0,738197503,26,32581,0,738244607,12,0,1,22,738250241,1,0,0,738250679,3,3,0,751516531,5,11,1,3,757048511,1,0,0,757048937,4,0,0,757099411,2,0,1,3,757433983,5,0,0,759870337,3,0,0,760123327,9,5,1,35,760171903,9,0,0,760422401,2,0,1,7,761557123,1,0,0,763052053,12,474181,0,763054489,4,0,0,763168577,9,48997,0]) (.leaf 17 [763940609,2,0,0,763989529,4,11,0,764616613,1,0,0,764663233,9,75125,0,765859609,5,0,1,19,765891263,5,0,1,7,765983307,9,0,2,3,6,767158563,3,0,0,767164207,6,0,1,17,767164413,10,25287,3,7,13,27,767198897,5,0,0,767376901,15,128091,1,19,767415133,11,0,1,10,780001993,10,0,1,27,780058423,6,0,0,780939077,3,7,0,781002629,1,0,0])) (.node ⟨799014911,9,[],0⟩ (.leaf 17 [787008037,12,0,0,787087451,4,0,1,6,787142459,8,3,1,15,787142527,9,0,1,35,794626681,1,0,0,794635951,13,0,0,794851327,17,30879621,1,35,796266251,4,3,0,796413697,13,5,1,50,796788221,8,45801,0,797868167,4,0,1,4,797964053,10,0,1,39,798353461,10,206068364993,1,35,798355423,21,5,1,11,798489101,1,0,0,799012499,12,0,0,799013387,8,0,0]) (.leaf 17 [800797873,7,254951,0,800806729,9,6367051,0,800807183,12,3,0,800887571,9,0,0,800892917,13,363614748139,0,801105761,18,77553,1,39,802116919,1,0,0,802120057,2,0,0,802152607,5,0,0,802193407,11,0,0,802224127,13,6318019,0,802285591,5,0,0,802324813,8,0,0,802521571,15,13701962823381,1,11,802532093,4,0,1,14,802582351,12,3,1,11,802668511,11,7,1,19]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab28 : GoodF := ⟨(.node ⟨1023408223,19,[8],0⟩ (.node ⟨910013693,5,[4,15],0⟩ (.node ⟨841902941,10,[],0⟩ (.node ⟨820158331,5,[],64363⟩ (.leaf 18 [805169153,13,54654006765,1,4,805300003,11,0,0,805300007,9,0,0,805300211,17,0,0,805304831,16,0,1,22,816573847,2,0,0,816672889,4,0,0,818676671,12,0,1,7,818682259,4,0,0,818782207,7,0,1,19,819449263,2,0,0,819489217,4,0,1,3,819493271,8,0,0,819513601,3,0,0,819677939,2,0,0,819678063,9,0,0,819888127,5,29143,0,819949211,11,0,0]) (.leaf 17 [820159241,4,0,1,7,820839961,16,7,1,43,821837053,12,5,1,11,822375343,4,5,1,11,822838609,4,0,0,825127789,12,0,3,18,27,43,825226951,5,0,0,826271387,10,0,1,7,826277887,9,536641,0,826370821,7,0,1,19,826435983,1,0,0,826538981,3,0,0,827397483,4,60924927,0,835326371,11,0,2,7,39,839766979,7,237,0,841154437,10,0,0,841813643,12,32377,2,7,15])) (.node ⟨883203571,11,[11],2508995087579506143⟩ (.leaf 18 [842004119,16,0,0,843504223,3,0,1,11,846265981,4,0,1,3,847870927,5,0,0,847880297,4,0,1,12,856131511,14,6403063,1,19,857171641,11,57823,1,16,862871881,12,27987,0,862975579,15,189173625717,0,868293571,3,0,1,0,870359509,2,28629,0,873594723,2,0,0,873607871,10,3,1,7,875046693,13,0,0,881518591,11,0,1,35,882278017,3,29297,0,882630187,6,0,0,882853273,2,0,0]) (.leaf 17 [883274183,10,75249,0,883336651,5,0,0,885295339,10,0,2,11,34,886171543,13,0,1,27,886753333,6,0,1,11,886808473,5,0,0,887048329,3,0,1,3,887615993,5,232156998859,0,889578877,12,0,0,889585663,13,3384197,0,889764229,5,391,1,8,889945573,13,861171,0,889945583,6,3,1,14,896637757,2,0,0,906617407,13,643,1,18,908342131,8,3,0,908953601,1,0,0]))) (.node ⟨958246059,2,[],0⟩ (.node ⟨918545349,3,[],0⟩ (.leaf 18 [910622773,14,0,0,910628791,23,0,1,59,911141821,8,0,0,911228047,8,0,0,911327223,6,64965,2,15,23,911363071,21,508595286115,2,8,43,911371639,3,0,1,0,911376381,5,41,2,1,11,911376383,12,3,2,7,12,912960709,12,6824327668547,1,32,913764343,13,0,0,914931961,4,26957,1,3,915001783,2,0,0,915107863,8,0,1,27,915113911,8,757,1,19,916151167,6,390479,1,2,918396929,11,0,1,15,918454269,11,0,1,19]) (.leaf 17 [918550823,4,0,0,920206999,2,0,1,3,930035101,2,0,0,930803947,2,0,0,930856279,3,59723,0,934097813,6,391503,0,935059121,8,0,0,936211057,5,0,0,936491523,2,0,0,937337593,3,0,0,937348543,9,140489,0,937405369,3,0,0,937712959,11,3368777,2,0,27,941877463,2,0,0,941989289,6,3,1,15,942670277,3,0,0,958224271,4,0,0])) (.node ⟨985525663,13,[],0⟩ (.leaf 17 [959935469,3,0,0,965396321,5,0,0,965760049,3,0,0,965793219,9,222065,3,11,19,30,967120279,10,0,2,3,8,967370891,1,0,0,967489079,13,41695,0,976539703,11,11,1,27,977778073,9,0,0,977793463,5,0,0,977826721,5,0,0,984154099,10,0,0,984205987,18,6829270105551,0,984333751,14,0,0,984334333,24,230793750601,0,985424767,10,59840447734601,1,35,985522849,3,19,0]) (.leaf 17 [985525693,9,0,0,986987959,2,42211,0,1005782539,4,42569,0,1006627441,8,11,0,1006906087,4,0,0,1011514981,3,0,0,1013148469,4,0,0,1014676421,16,0,0,1014676861,6,0,1,0,1015407037,3,79443,0,1015414657,12,0,1,19,1021186891,14,3,1,11,1022698591,10,0,1,27,1022755171,5,0,0,1022883937,10,0,0,1023279391,9,0,1,24,1023408163,17,0,0])))) (.node ⟨1144862489,9,[],566391⟩ (.node ⟨1093443457,10,[],0⟩ (.node ⟨1049545309,11,[40],0⟩ (.leaf 18 [1023410041,17,0,3,19,24,35,1041302777,3,3,0,1041689863,5,0,1,11,1042176097,2,0,0,1042279337,2,0,0,1044076583,10,47079,0,1044138227,8,44397,2,15,23,1044143573,9,32247,0,1045000069,3,0,1,1,1045236533,6,3,1,4,1045249021,10,3,1,8,1045249561,8,0,0,1045397443,3,0,1,11,1049339497,1,0,1,2,1049351203,4,0,1,11,1049353153,15,0,0,1049449927,7,64899,0,1049454667,5,7,0]) (.leaf 17 [1049795219,5,0,0,1049797513,9,0,0,1049892811,11,7,1,32,1049894851,1,0,0,1050855161,4,0,0,1053037567,9,0,1,3,1053229053,11,0,3,9,15,21,1073602561,17,59889,1,3,1073733343,22,5,1,59,1092559537,8,3,0,1092903961,11,3,0,1092907009,7,0,0,1092919157,8,3,0,1092919327,6,191711,0,1092923201,14,5,2,7,54,1092923381,13,0,0,1093310107,3,0,0])) (.node ⟨1102050223,14,[],410710917⟩ (.leaf 18 [1095773261,3,0,0,1096593283,4,25085,0,1097004247,5,41949,1,3,1097203711,7,81653,0,1097543381,9,0,0,1097722049,1,0,0,1098420587,8,0,3,4,23,31,1098645501,10,0,1,21,1098645503,5,0,0,1101128311,3,0,0,1101311011,13,854360957139,2,43,51,1101388321,3,0,0,1101394433,7,617321,0,1101509503,12,25677,0,1101509623,15,1568075651,0,1101526987,6,0,1,3,1101529081,15,42487,1,58,1101917797,11,0,0]) (.leaf 17 [1102926341,3,0,0,1102949111,7,126649155051,0,1103060981,13,0,0,1103093273,4,0,0,1103093527,8,240459,0,1103151103,8,276453,0,1103488153,4,0,1,11,1103557037,3,0,0,1103691413,14,225194341985,2,28,39,1104210437,2,0,0,1107156737,4,48343,0,1129928113,9,0,0,1129940809,11,0,1,8,1130026997,1,0,0,1136003633,10,0,1,20,1136055211,2,0,0,1140503209,1,42601,0]))) (.node ⟨1220651737,3,[],0⟩ (.node ⟨1188034331,8,[],5⟩ (.leaf 18 [1144862949,4,0,1,9,1144990501,1,0,0,1155771289,11,0,1,19,1155829921,1,0,0,1155834103,8,0,0,1157524369,9,0,2,3,19,1157539849,1,7,0,1158199741,5,4043403,0,1166529607,11,195,1,35,1166654431,9,469627,1,10,1167180283,16,0,2,11,42,1167319423,9,26865,0,1167327013,13,3,0,1186441777,5,0,1,3,1186449967,15,2181,0,1186585763,6,19,1,14,1186586623,10,0,1,11,1187801483,18,745048973951,2,4,31]) (.leaf 17 [1189793693,3,0,0,1189793791,8,0,1,11,1192222933,3,0,0,1192279937,3,3,0,1193050231,3,0,1,11,1193056351,7,113149,0,1193150183,3,29,0,1197037721,3,0,0,1197531931,1,0,0,1197534283,3,0,0,1198106149,3,0,0,1199044369,1,0,0,1201339389,3,0,0,1203487221,5,0,2,3,10,1203780901,9,903,1,27,1214929627,8,0,0,1215159241,19,478849054027,1,35])) (.node ⟨1246612459,2,[],29⟩ (.leaf 17 [1223646397,8,3,0,1223654083,2,0,0,1223731741,9,0,0,1223731867,5,0,0,1224512503,11,3,0,1224579073,15,3736388483,1,10,1224596353,15,3,0,1224734359,26,0,0,1224734431,17,16543741,0,1226851861,9,0,1,19,1227991441,1,11,0,1232755571,10,680171,0,1232787037,1,0,0,1233151103,9,0,0,1233156857,8,0,0,1233289093,22,0,1,74,1246529971,1,0,0]) (.leaf 17 [1246614347,3,0,1,4,1246614601,9,7,0,1246615553,2,0,1,7,1247075611,6,3,1,16,1248327659,4,0,0,1250896897,11,0,1,19,1251049399,3,0,0,1256409277,11,94285,0,1256425973,12,371685,1,28,1256430197,4,1913,0,1256431543,9,106595,0,1256799463,1,0,0,1257021223,11,0,1,26,1258166023,9,63173,0,1258178141,2,0,0,1258343269,13,2121,1,24,1262715793,9,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab26 : GoodF := GoodF.join ⟨802683397,12,[],0⟩ tab27 tab28 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab30 : GoodF := ⟨(.node ⟨1604452351,11,[],7175538177229⟩ (.node ⟨1464945761,1,[],0⟩ (.node ⟨1316889419,2,[],0⟩ (.node ⟨1287567863,3,[],0⟩ (.leaf 18 [1263007383,3,193995,0,1263009759,5,176251,0,1263009791,3,0,0,1282667783,11,101382646391,1,14,1283053441,3,0,1,11,1283312521,2,0,1,0,1283833729,12,6481605,0,1284089761,11,456827,0,1284129661,8,3454321,1,19,1284349981,10,0,0,1284353159,3,0,0,1284353921,7,0,1,6,1284354041,7,5,0,1284354047,9,157005,0,1284853813,8,0,0,1284859801,2,114263,0,1285784449,3,0,1,0,1287371989,1,0,0]) (.leaf 17 [1289515081,1,0,1,3,1290971641,11,0,2,3,26,1290984823,9,0,1,27,1291188121,2,0,0,1293416029,2,0,0,1293776641,5,0,2,10,19,1293782981,17,13,0,1294042007,5,0,1,15,1294200703,15,0,0,1294201703,2,0,0,1294255561,18,30567,1,58,1294464603,12,5,0,1295879771,1,0,0,1296038287,4,0,1,3,1296039911,5,0,0,1305856271,2,0,0,1316879149,2,0,1,3])) (.node ⟨1404031891,2,[3],0⟩ (.leaf 18 [1317651277,8,0,1,19,1319583067,3,5,0,1327646231,5,3,0,1327944243,3,19,1,11,1327959057,12,61397,1,19,1342813373,2,0,1,4,1353305521,7,90953,0,1353314041,10,0,1,11,1353450659,6,0,1,15,1353458909,5,0,0,1356754421,1,0,0,1359898093,2,0,0,1359907291,2,0,0,1359916489,5,192887,0,1359925921,4,0,0,1370605879,8,62955,0,1395463681,3,0,0,1396195327,9,0,1,34]) (.leaf 17 [1404043883,4,0,0,1404128627,9,178649,2,4,22,1406451583,18,0,2,26,43,1406462453,10,0,0,1406484943,3,27391,0,1406567597,4,556011,0,1406662021,5,0,0,1407015203,10,206153,1,23,1407186143,11,0,2,14,30,1407186307,7,0,0,1463775457,2,0,0,1464363721,2,0,0,1464372919,8,190805,2,11,27,1464372991,10,5501551,0,1464680459,5,0,0,1464681601,7,11847405256539,1,3,1464856481,12,3,0]))) (.node ⟨1531454887,24,[],24925⟩ (.node ⟨1514865607,1,[2],0⟩ (.leaf 18 [1464964177,14,330417595633,0,1464966263,1,0,0,1465537237,5,0,0,1466580053,1,0,0,1466666337,2,0,1,3,1470484333,1,0,0,1470961993,7,0,0,1475736193,6,0,0,1475753911,4,0,0,1476212671,19,270693,1,32,1476392191,18,6548334509582833,0,1476448009,3,0,1,0,1476489191,9,7,0,1476501501,6,0,0,1478136161,1,0,0,1503033061,3,0,0,1514091469,2,0,0,1514412833,1,0,0]) (.leaf 17 [1517908103,1,0,0,1519691779,5,0,0,1519815477,4,0,1,15,1522335791,13,15606631,1,7,1522339937,4,0,0,1522341507,13,13,1,31,1523023871,7,0,1,7,1525996441,9,7,1,11,1526234623,8,0,1,11,1526982169,10,210519,0,1527108221,3,0,0,1527119681,10,91227,1,23,1527866401,2,0,0,1528578967,6,0,2,3,19,1528583137,4,0,0,1528585087,9,0,1,19,1531410547,8,3,1,0])) (.node ⟨1574463383,1,[],0⟩ (.leaf 17 [1531781067,1,0,0,1531782487,5,7,0,1531965153,1,0,0,1531966127,14,44483,1,55,1531966613,9,0,0,1534014721,10,0,0,1534326881,9,0,0,1534328823,12,48837,3,5,11,31,1534394867,5,0,1,6,1534588049,4,26634115,0,1534865347,11,0,1,19,1561915709,3,0,0,1562163627,2,0,1,2,1574186559,3,0,0,1574211323,1,0,0,1574278169,1,0,0,1574295731,5,5,0]) (.leaf 17 [1589169923,4,0,0,1589271893,5,0,0,1591852417,16,0,0,1592633467,8,0,0,1595735573,13,11,1,23,1595929627,9,3,0,1596516001,2,42831,0,1596518101,8,0,1,27,1596976679,3,0,0,1598017251,11,0,2,10,26,1601682269,13,29807,0,1601784823,6,0,0,1601785369,12,62077,0,1604142187,11,0,1,35,1604381431,2,0,0,1604440111,12,179041,1,0,1604445943,19,3,1,75])))) (.node ⟨1750392703,8,[11],3⟩ (.node ⟨1655199313,2,[],0⟩ (.node ⟨1639892279,4,[],0⟩ (.leaf 18 [1604842507,14,0,0,1604879011,4,0,0,1605023479,7,0,1,27,1605165697,8,0,1,3,1605172357,9,0,2,19,34,1605365263,14,452573,0,1610147873,2,0,0,1610283007,25,0,0,1610600063,6,0,0,1610600421,12,28795,1,26,1628750743,8,41,0,1631259247,4,0,0,1631363641,11,0,0,1632093769,2,0,0,1632094591,8,6531273,0,1638819967,6,0,0,1639371313,1,0,0,1639645057,1,0,0]) (.leaf 17 [1640251481,3,0,0,1641574729,6,0,0,1642055133,5,94953204221,0,1642067317,7,3,0,1643550847,8,0,0,1643675647,6,96235,1,19,1650245887,10,48893,0,1650254791,4,0,0,1650327103,9,0,0,1651581563,1,0,0,1651593743,10,3,0,1651631551,12,0,0,1651932901,11,13694467651013,0,1652269053,2,0,0,1652809957,3,0,1,3,1653076911,5,27509,1,7,1654794933,9,405275642429750867,0])) (.node ⟨1712158501,13,[],3⟩ (.leaf 18 [1658635801,1,0,0,1670562641,1,3,0,1670766581,6,23,0,1670845517,8,442189,1,15,1683524513,1,0,0,1683704693,9,28139,1,7,1683797779,8,0,1,24,1683805079,10,191485,0,1683807487,9,0,0,1683832831,13,501613,0,1684000207,10,0,0,1684001791,9,0,1,24,1686906499,1,0,0,1687013701,6,0,1,3,1687562323,2,0,0,1692635219,1,0,0,1692982601,1,0,0,1695570113,2,0,0]) (.leaf 17 [1714539751,3,75727,0,1714552831,10,44903,1,3,1725742939,19,190201315669,0,1727908993,14,0,0,1728049849,10,0,0,1728254989,8,0,1,3,1728258283,6,0,0,1732323037,3,0,0,1733342467,1,161633,0,1733565621,2,0,0,1736395853,3,0,0,1736420997,2,32613,0,1736717761,2,0,1,0,1742665703,11,0,0,1747169029,5,0,0,1747215257,2,0,1,4,1750381123,7,0,0]))) (.node ⟨1837099893,8,[25,31],27231⟩ (.node ⟨1821053473,3,[],0⟩ (.leaf 18 [1764554891,11,0,1,39,1765258979,11,0,0,1765271453,10,15298139,0,1765677527,1,0,0,1765897397,14,4976099731,1,47,1766404063,7,26977,0,1766407369,8,0,1,27,1771463653,2,0,0,1772933759,1,0,0,1774089251,6,0,0,1775104133,3,0,0,1775122729,1,0,0,1775166173,6,0,0,1778947357,2,0,0,1779891167,4,0,1,15,1813161281,5,93181,0,1813254007,8,0,1,18,1816624891,6,0,1,8]) (.leaf 17 [1821248311,8,0,2,19,26,1822548353,6,118766211,1,7,1822653309,5,0,0,1822728189,9,0,0,1822728191,7,0,0,1822752761,4,0,1,7,1827305617,5,0,0,1827522953,14,0,1,28,1830059743,12,0,0,1830066223,4,0,0,1830303523,4,0,0,1830919681,12,101961543921,0,1831087543,2,5,0,1832302333,6,0,0,1832320951,10,3,1,3,1836806071,9,16411549,0,1836806143,8,5,0])) (.node ⟨1915713427,9,[3,35],0⟩ (.leaf 17 [1840415453,10,0,1,23,1863035263,3,0,1,11,1867747561,8,0,1,16,1867883831,1,0,0,1869895803,2,0,0,1869898213,3,0,0,1870119227,9,0,0,1872406531,2,0,0,1874675113,4,0,0,1877697313,4,0,0,1878524707,2,0,0,1882311643,11,0,0,1882404353,4,3,0,1883892239,11,3,0,1884613771,2,0,1,0,1884613917,2,0,0,1887730933,1,0,0]) (.leaf 17 [1915715279,9,0,0,1930805057,16,17,0,1931586247,13,1132703310591,1,51,1934240557,9,0,1,19,1934747081,9,0,0,1953182281,2,0,0,1955549623,1,0,0,1955648743,2,0,0,1955661823,8,0,0,1968291817,8,0,1,3,1970812609,3,106607,0,1970840449,1,0,0,1970898049,13,42469,1,43,1971051391,17,48879,3,3,27,43,1971057631,8,43853,0,2007118873,1,0,0,2013512791,1,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab31 : GoodF := ⟨(.node ⟨2402678751,9,[17],1705⟩ (.node ⟨2197810973,2,[],3⟩ (.node ⟨2098290991,9,[10],0⟩ (.node ⟨2046804187,12,[],0⟩ (.leaf 18 [2014226731,3,142031,1,11,2019615653,1,0,0,2024739953,3,0,1,7,2029353721,6,29,0,2029366679,11,3,0,2030573917,8,17,0,2030764543,14,6435401,1,27,2030814013,2,0,0,2030829187,15,0,1,3,2042479393,5,0,0,2042609977,9,0,1,3,2042610463,16,811746784617,1,43,2045513857,1,0,0,2045520097,2,75881,0,2045625097,16,534647,0,2045763583,20,0,1,58,2045765923,13,0,1,43,2046445507,4,0,0]) (.leaf 17 [2046816223,19,0,1,43,2046820351,16,6336625,1,51,2079972091,2,0,0,2082293651,2,0,1,7,2082517679,3,0,0,2082600943,3,0,0,2083175539,5,0,1,9,2083308889,2,0,0,2083377469,1,28867,0,2083379177,2,0,1,7,2088281077,6,30319,0,2089554367,7,0,1,3,2089723381,4,0,0,2090696833,2,0,0,2093577601,3,0,0,2096348773,1,0,0,2098266533,3,0,0])) (.node ⟨2130702241,20,[],175443⟩ (.leaf 18 [2098395827,7,3,1,7,2098677043,3,0,0,2098689473,15,3,0,2099007487,4,0,0,2099033851,9,224075,1,0,2099285911,18,0,2,51,59,2099290051,8,3761503,1,10,2099601053,6,0,0,2099691361,11,6763830387091,1,16,2101710847,9,97586836565,0,2101918543,2,0,0,2105750471,11,17,1,22,2106004981,5,0,1,10,2106058033,1,0,0,2106075133,8,7,0,2106200921,3,0,0,2109673301,3,0,1,7,2130434143,21,0,0]) (.leaf 17 [2147074051,15,10219907,1,3,2147205121,16,3,1,26,2147477503,25,0,1,58,2147483647,30,43097,0,2185841023,9,0,0,2185841141,10,0,0,2185846657,9,140485,0,2186486737,7,0,1,19,2186612023,12,3,0,2189406721,5,0,1,19,2190127181,5,0,0,2193603733,8,0,0,2194259611,7,80847,1,27,2197014529,7,0,1,27,2197022781,3,0,1,1,2197286817,7,0,1,3,2197809007,11,3,0]))) (.node ⟨2333199361,5,[19],31⟩ (.node ⟨2213908531,2,[],0⟩ (.leaf 18 [2202252421,19,13,2,24,35,2202529687,18,5,1,19,2202533887,17,274265,0,2202781057,3,0,0,2203019263,16,0,1,10,2203051873,16,5,0,2203053973,5,0,0,2203703167,7,0,0,2203834543,6,0,0,2205718031,2,0,0,2206031861,7,0,1,7,2206113173,2,0,0,2206299391,15,0,1,11,2206393277,5,0,0,2206818767,1,0,0,2207366711,6,0,1,22,2208825343,10,91591,0,2213871671,1,0,0]) (.leaf 17 [2214592509,6,86025313,0,2243437921,3,0,0,2259737579,9,714945,0,2259907859,2,0,0,2260627129,5,0,2,11,19,2261103583,8,3,0,2271998867,1,0,0,2289895423,9,0,0,2311542091,8,0,1,10,2314980511,3,0,0,2315048737,7,0,0,2315219017,3,0,0,2316410911,8,0,2,0,11,2329620991,13,8613177373147,0,2329705249,10,28015,0,2329870303,8,0,0,2333031163,2,0,0])) (.node ⟨2383907783,3,[],0⟩ (.leaf 17 [2333293321,5,238275,0,2334356113,4,0,0,2334650011,7,0,1,0,2334654391,10,1391743516229,1,27,2334654403,13,45301,1,10,2354632831,7,26865,0,2354647691,11,0,0,2354649077,8,0,0,2372738707,6,30165,0,2372890883,5,6334669,0,2375457953,8,24915,0,2375779769,2,0,0,2375924017,3,0,1,3,2376073087,10,130043,0,2381952551,3,0,0,2382345857,1,0,0,2383289239,6,0,0]) (.leaf 17 [2383907853,2,5,0,2384303443,2,0,0,2384323663,8,0,0,2384478721,12,208331,0,2384547713,4,0,0,2385905551,1,47475,0,2385911701,3,125297,0,2385917791,7,0,1,3,2387954899,1,0,0,2388458507,1,0,0,2394117307,2,3,0,2394246523,3,0,0,2394498583,6,0,0,2395059409,1,0,0,2395063789,3,0,0,2397121513,3,0,0,2401907783,10,25085,0])))) (.node ⟨2588934143,13,[7,12,36],0⟩ (.node ⟨2502829723,2,[],0⟩ (.node ⟨2462022169,8,[27],23⟩ (.leaf 18 [2406974439,6,0,1,3,2407265291,10,287977,0,2407267327,13,14912100115964298813765,0,2430031081,8,15967875,1,0,2430187411,3,3,0,2430205927,11,0,0,2430205951,13,58428783699,1,3,2430318409,11,491101,0,2442760291,11,0,2,27,42,2446131983,1,0,0,2447292733,6,5,1,11,2448292157,3,0,0,2448903073,8,0,0,2449008643,12,207451,0,2449024951,13,0,1,0,2449165183,11,0,0,2449454191,25,19,3,3,48,72,2453302921,6,41695,1,19]) (.leaf 17 [2462519883,8,0,1,23,2463653659,8,0,1,3,2463658591,12,8086147,0,2465127547,1,0,0,2465511143,6,0,1,7,2465651351,1,0,0,2466562807,6,0,0,2466578431,8,0,1,24,2493222217,1,0,1,3,2493224261,3,0,1,6,2493225053,3,0,0,2494141879,11,0,0,2494282597,1,0,0,2494283647,11,0,0,2496656633,2,0,0,2497310717,6,0,0,2499650401,1,0,0])) (.node ⟨2569706521,9,[],3⟩ (.leaf 17 [2502846391,3,123733,1,8,2502995207,8,0,1,20,2503961371,5,3931011,0,2504370941,2,0,0,2505979113,2,0,0,2506567493,7,0,0,2512265143,25,130960964547,1,11,2512584961,3,0,0,2516348179,2,0,0,2517796061,3,306165,0,2530540451,1,0,0,2565007567,8,5,1,3,2566314019,4,0,2,0,11,2568185491,9,0,0,2568289189,8,0,0,2568655423,7,0,0,2569511713,12,0,1,11]) (.leaf 17 [2574978533,7,0,0,2580505093,12,0,2,27,43,2580505801,9,473165,0,2581943281,16,75985,0,2585329561,8,0,2,3,8,2586307771,7,19,1,0,2586829591,4,0,0,2587865207,16,20069727,1,52,2587868671,11,0,0,2588079077,5,0,0,2588085697,6,0,1,3,2588404919,6,0,0,2588783321,4,0,0,2588926737,12,0,2,15,19,2588928383,8,0,1,7,2588932351,14,273249,1,3,2588932607,13,13,1,39]))) (.node ⟨2813440963,4,[],0⟩ (.node ⟨2786488331,2,[7],0⟩ (.leaf 18 [2591657881,3,0,0,2601763897,1,0,1,3,2633778647,6,0,0,2634109357,6,111849,0,2634116143,7,0,0,2639687371,8,0,0,2654838307,15,0,1,51,2654856599,11,6957685,0,2655864373,10,0,0,2655886017,3,0,0,2656022009,5,3,0,2706918601,8,0,2,3,11,2710040881,2,30203,0,2710195591,4,29,1,3,2717384633,3,0,0,2719852221,10,1253978759,1,1,2721597023,1,0,0,2745493547,10,341,2,7,28]) (.leaf 17 [2786668057,8,0,0,2791009531,4,5644959,0,2791350271,9,0,1,24,2792385067,16,5,0,2807916353,9,83818371,2,5,31,2808092647,8,0,1,19,2808251897,3,26747,0,2808259777,7,0,1,2,2808267481,5,0,1,0,2808429173,20,3,2,4,55,2808430591,12,75881,1,43,2808605459,9,100410499,0,2812936181,5,0,0,2812977793,11,0,0,2812983301,7,43591,0,2812985983,7,0,0,2813321359,3,0,1,8])) (.node ⟨2929929679,1,[],0⟩ (.leaf 17 [2814031687,4,27223,0,2814287743,12,0,0,2814355841,3,0,1,6,2814369871,1,57443,0,2814377621,9,23,0,2914515413,1,0,0,2927245987,2,0,0,2928727369,3,0,0,2929180831,8,404605,1,3,2929346821,8,0,0,2929359521,11,0,0,2929363201,9,0,1,26,2929619109,1,0,0,2929720831,22,16204515321439,2,27,75,2929893167,7,64343,1,15,2929908161,3,0,1,6,2929923401,2,0,0]) (.leaf 17 [2933334013,7,0,0,2937622711,8,0,0,2940968593,2,0,0,2941563517,1,0,0,2952079681,4,25447,0,2952249343,10,0,1,26,2952497803,8,0,1,11,2952677633,9,0,0,2952682861,17,11,0,2952686153,2,0,0,2953001253,2,0,1,7,2953002999,7,14885441,0,2953003007,11,0,1,7,3006070871,1,0,0,3029911771,1,0,0,3030106081,5,24945,0,3030370687,6,0,1,3]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab29 : GoodF := GoodF.join ⟨2013512863,6,[],0⟩ tab30 tab31 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab25 : GoodF := GoodF.join ⟨1262855613,3,[7],74363⟩ tab26 tab29 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab17 : GoodF := GoodF.join ⟨522065701,10,[8],6370633⟩ tab18 tab25 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab1 : GoodF := GoodF.join ⟨77070353,9,[],0⟩ tab2 tab17 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab36 : GoodF := ⟨(.node ⟨3455409313,6,[],0⟩ (.node ⟨3208880221,8,[0],3⟩ (.node ⟨3148401229,3,[],0⟩ (.node ⟨3062909767,10,[],107221⟩ (.leaf 18 [3039383071,6,0,0,3040493311,6,0,1,3,3040687367,4,3,0,3041975977,1,0,1,3,3045678821,5,110679,0,3045748417,9,0,1,19,3045748483,2,3,0,3046236097,7,0,0,3052207729,10,0,0,3053753761,1,0,1,0,3053767813,1,0,0,3053769343,7,0,1,26,3053855261,15,60485,0,3053949727,18,9495539,2,3,51,3054239171,10,0,0,3055400501,4,13,0,3060664417,2,0,0,3062821093,14,5,2,11,27]) (.leaf 17 [3063260341,11,3,1,3,3063560673,4,32239,0,3063561647,12,0,0,3063929819,11,0,1,31,3063933227,6,0,0,3068657651,12,0,1,23,3069173171,7,5,0,3069356093,2,0,0,3069724673,12,0,1,7,3124132463,7,0,0,3144214691,6,31815,0,3144574189,2,206027,0,3148053609,3,227277,0,3148056461,1,0,0,3148349781,4,0,1,1,3148349807,6,0,0,3148373107,2,0,1,2])) (.node ⟨3191840231,7,[6],0⟩ (.leaf 18 [3148416503,5,0,0,3148553411,1,0,0,3148608833,7,94563,0,3148928191,16,6164309279276887,0,3178168433,2,0,0,3178372373,5,0,0,3178543807,5,26215,0,3179017201,9,0,1,19,3179389247,10,3,1,7,3179401207,11,0,0,3183874633,7,0,0,3183883831,2,0,0,3184226677,8,0,0,3185062723,2,0,0,3185064877,1,13,0,3185070043,8,0,0,3185590657,15,110715,0,3187736449,8,4161091,0]) (.leaf 17 [3191865343,15,3728267,0,3192837091,9,6691527683821,1,27,3192853471,11,23,1,19,3193030111,8,13,0,3193432117,14,0,0,3193438207,22,7779659,1,3,3195458051,7,0,0,3195539329,14,51793411955,0,3196050503,11,0,0,3203180651,1,0,0,3203219521,4,0,0,3204439087,18,122675567620940761,1,67,3204441953,16,0,2,39,62,3208504541,6,0,0,3208504801,5,26065,0,3208601089,3,0,0,3208749151,9,325245,1,3]))) (.node ⟨3288417481,15,[35],0⟩ (.node ⟨3266678887,3,[0],0⟩ (.leaf 18 [3209160727,9,0,0,3209166847,16,0,2,3,19,3209296267,8,0,0,3209703563,3,0,0,3210135427,1,0,0,3210149827,1,211429,0,3210331393,8,0,1,10,3210739711,26,0,2,10,19,3220289603,11,24901,1,30,3220545541,10,0,1,19,3220676611,19,1590910383023185,3,3,35,74,3220695041,10,0,0,3221200029,10,55471827933,1,15,3221200127,7,0,0,3221219327,11,0,2,4,20,3261665689,2,0,0,3264295351,1,57977,0,3266444191,2,0,0]) (.leaf 17 [3273293633,7,0,0,3274706557,10,0,1,3,3274706683,7,3,0,3277456361,8,0,0,3277985687,18,53,2,28,70,3278702767,7,0,0,3278711629,1,0,0,3279663367,1,0,0,3279795793,5,0,0,3280624723,7,76915,0,3280758521,2,0,0,3282960991,8,0,1,0,3283361791,13,128310144499,1,27,3286941817,2,0,0,3287101567,9,0,1,19,3287124769,16,0,2,43,59,3288416353,7,0,0])) (.node ⟨3341713397,8,[],0⟩ (.leaf 17 [3292151041,8,0,0,3292187401,7,0,0,3300491647,8,0,1,2,3300891277,6,0,1,3,3303796631,7,0,1,20,3303800831,7,3,0,3304528869,13,122464105354261961,0,3304568831,10,0,0,3304586911,8,0,0,3305085547,7,0,1,18,3305105051,10,5,0,3306160063,14,37,1,43,3309589921,3,2895,0,3340921331,3,178757,0,3341305483,6,243693,0,3341531071,18,0,2,11,67,3341533151,5,0,1,7]) (.leaf 17 [3367254571,7,0,0,3367611691,6,0,2,10,19,3367665653,11,0,1,39,3367999613,7,46577,0,3368016403,7,48833,0,3374026351,11,0,2,35,43,3374437441,8,26999,0,3377022833,1,0,0,3382239943,4,0,1,8,3383223577,3,0,0,3385578163,3,254425,0,3391523201,1,0,0,3391538557,12,175833,1,3,3428673991,3,0,0,3429079399,1,0,0,3429105661,9,3240029,1,35,3451885033,14,0,0])))) (.node ⟨3749224441,1,[],0⟩ (.node ⟨3558319423,6,[],7⟩ (.node ⟨3513553679,2,[],0⟩ (.leaf 18 [3455457283,11,0,0,3455473561,9,387563,1,16,3456079201,9,0,0,3456509977,5,0,0,3456512113,2,3,0,3461191897,5,3,0,3467502309,5,0,1,15,3473388943,9,0,1,27,3481426087,1,0,1,3,3482068099,8,891428939,2,3,27,3482291479,11,58953316981,0,3483742147,1,0,0,3494370701,1,0,0,3494378819,1,0,0,3494431487,6,25541,0,3500186699,2,0,0,3501405569,3,0,0,3501597569,6,0,0]) (.leaf 17 [3519241399,3,0,1,8,3522735353,5,0,1,7,3525643939,2,0,0,3529112213,3,0,0,3530542487,9,488827,1,23,3530542927,15,31,1,51,3532376941,8,0,0,3533083549,1,0,0,3533151697,2,0,0,3541243081,12,32501,1,43,3541243903,6,0,0,3550463869,9,0,0,3550465327,1,0,0,3550582319,1,0,0,3552293809,6,25285,0,3556898047,8,0,0,3557907671,6,31685,1,23])) (.node ⟨3659755873,3,[],0⟩ (.leaf 18 [3558335869,6,0,0,3558342293,11,3,1,36,3558406931,6,0,0,3559035637,3,0,0,3559604213,8,130927,0,3626121073,12,0,1,27,3626494271,3,0,0,3632063221,7,3959427,0,3632451841,4,0,0,3633424147,8,27999,0,3633441157,9,0,1,16,3642070813,8,0,0,3644912119,2,0,0,3645430783,6,0,0,3645500863,7,0,1,11,3645505463,3,0,1,7,3654613673,13,64115,2,20,31,3655073791,15,813001,0]) (.leaf 17 [3659982943,9,0,0,3660009103,9,0,0,3660119479,4,0,1,11,3660606973,10,61,0,3664639639,1,0,1,0,3664641901,10,0,2,8,32,3673135049,3,0,0,3674051201,3,0,0,3674203293,2,0,0,3674205607,9,3,0,3680597443,1,5,0,3681012389,1,0,0,3726070399,1,0,1,3,3735693751,3,536927,0,3739791533,2,0,0,3740714563,2,0,0,3744683743,6,79963,0]))) (.node ⟨4061140087,10,[35],0⟩ (.node ⟨3941617699,2,[2],0⟩ (.leaf 18 [3749233297,1,0,0,3749337481,3,46541,0,3749378881,2,0,0,3752743363,10,62319,0,3764934049,7,0,0,3767990327,4,31,0,3775029807,5,0,1,5,3831426853,9,29901,1,11,3831429941,8,517699,0,3831441473,2,324199,0,3839262311,3,0,1,7,3862979551,8,290807,0,3868474621,6,6192259,0,3870148189,1,0,0,3906363739,3,19,0,3911297359,6,7,0,3911304979,9,0,1,3,3936583633,9,0,0]) (.leaf 17 [3941639599,3,0,0,3941699071,8,28452995,1,8,3942102781,10,0,0,3942113953,2,5,0,3942121369,2,0,0,3942121399,1,0,1,3,4021498147,8,0,0,4029609271,1,0,0,4039171249,2,0,0,4042870159,2,0,1,3,4043172631,1,0,0,4049673247,5,0,0,4058239141,3,0,1,11,4058708093,5,0,1,14,4058835037,1,0,0,4059577351,15,0,0,4060376727,1,0,1,1])) (.node ⟨4166395549,8,[19],0⟩ (.leaf 17 [4061651389,7,0,1,27,4061658373,15,0,1,43,4061659009,14,160455,0,4084475713,11,160847,0,4084987903,19,47215,1,43,4085219953,10,472131,1,10,4090773793,2,0,0,4090777987,7,0,0,4091038243,20,0,1,10,4091543551,10,767217,1,16,4093132801,8,128859,0,4093140991,11,225003,0,4093478401,9,0,2,3,35,4093609411,7,1330590970597,1,0,4159928599,2,0,0,4164587111,1,0,0,4166335471,8,0,0]) (.leaf 17 [4166754811,3,0,0,4166754877,3,0,0,4166757683,5,0,0,4166758343,1,0,0,4170334687,10,0,0,4176290749,7,0,2,18,27,4176525607,9,13,0,4179108733,12,0,0,4181589493,1,0,0,4192968217,4,0,0,4196786297,6,0,0,4197502523,3,0,1,7,4197811441,3,0,0,4197830813,2,0,1,4,4198059511,4,60623,0,4198067701,10,391,2,0,35,4199067601,2,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab37 : GoodF := ⟨(.node ⟨5038699609,2,[],0⟩ (.node ⟨4668730753,7,[],0⟩ (.node ⟨4405553093,13,[7],113265⟩ (.node ⟨4372957093,8,[],3⟩ (.leaf 18 [4201535209,1,0,0,4211500931,7,0,1,7,4211788823,5,0,0,4212053747,3,0,0,4219354749,16,0,1,41,4260632449,11,923353803845,0,4260888607,10,0,0,4261379209,17,265603414839568711,2,3,43,4261412863,27,34611331,0,4294148101,16,53651798895,2,16,51,4294434817,14,32073,0,4370119657,13,3,0,4370653057,19,0,2,50,67,4370893087,2,65389,0,4371669151,8,0,0,4371676661,6,0,1,23,4371682271,8,0,1,7,4371692803,12,0,0]) (.leaf 17 [4378813687,9,5,0,4380254351,9,0,0,4380275339,5,0,0,4387241983,13,5,0,4388000251,2,0,1,0,4388806477,6,0,1,3,4390157143,6,3,0,4390167433,3,0,0,4393682347,7,206709,0,4394573633,7,0,1,23,4394581927,9,0,0,4394825597,2,0,0,4395595877,8,0,1,31,4404525847,9,0,0,4404649399,4,0,0,4405055173,16,0,0,4405293187,1,0,1,3])) (.node ⟨4519752001,7,[],600285⟩ (.leaf 18 [4405553923,2,0,0,4405561687,12,0,1,34,4405572193,11,0,2,27,43,4406277347,9,121234324063,0,4408178821,9,7,0,4412232703,10,0,0,4412399129,10,0,1,30,4412786477,2,0,1,4,4413420203,2,0,0,4414211351,4,3,0,4416694363,2,0,0,4417485913,1,0,0,4417638049,10,125511,0,4427473061,5,174419,0,4427647109,7,3,0,4428627967,14,2627,0,4429176573,4,0,0,4486870081,2,0,0]) (.leaf 17 [4519802401,2,0,0,4522204549,3,0,0,4522207231,8,0,1,19,4544187127,7,7,0,4580021617,7,173929,0,4622841529,8,57929,0,4623086617,6,0,0,4623087103,11,89336603841,0,4630204897,1,0,0,4632035167,8,27731,0,4632820681,13,0,1,40,4632821821,10,192967,2,1,35,4658871067,3,0,0,4659439327,9,989144983509,0,4659705121,6,4552114417,0,4666109089,8,0,0,4668239293,1,0,0]))) (.node ⟨4885519759,1,[],0⟩ (.node ⟨4771817311,13,[10],3672284862590339⟩ (.leaf 18 [4668734491,4,0,0,4668799873,8,0,0,4669295569,4,0,0,4669299511,11,42075,0,4669300021,8,2179,2,3,19,4709297353,8,45123,1,27,4745772713,4,27479,0,4745799049,5,0,0,4746370211,4,0,0,4751205931,7,98992586317,1,3,4751259907,1,0,0,4752710873,1,0,0,4758303737,4,0,0,4759175167,5,0,0,4765183937,2,0,1,7,4767815679,2,0,0,4768442837,2,0,0,4768891721,1,0,0]) (.leaf 17 [4771835581,7,0,0,4777511527,10,0,0,4790118757,1,0,0,4794508673,1,0,0,4806541303,9,0,0,4813256389,3,0,0,4814527521,2,0,0,4815105157,9,0,0,4859783959,1,75367,0,4859800051,5,226513,1,19,4860052891,10,209867,0,4860062161,9,471711389,1,3,4860411901,11,0,0,4860608503,13,0,0,4860664777,9,0,0,4860673921,18,0,2,35,43,4882606969,3,0,0])) (.node ⟨4933146991,21,[3,43],477740785⟩ (.leaf 17 [4887667789,6,0,0,4892185483,4,3,1,11,4894926649,7,0,1,8,4897796803,9,7,1,11,4898049901,17,3424107,1,3,4898342047,15,0,0,4898413441,17,193115,1,67,4898908381,13,32109,1,19,4898909623,11,1048414616685,0,4898937727,18,0,0,4920734941,2,0,0,4921048801,1,0,0,4924029241,7,0,0,4930158043,1,0,0,4930205939,2,0,0,4931296969,3,0,0,4933119227,1,0,0]) (.leaf 17 [4933156247,14,3,2,23,29,4933467281,1,0,0,4984742761,6,0,1,3,4986447719,5,0,1,14,4988564143,5,0,0,4998981493,10,0,1,27,5003587591,10,305389,1,27,5004159709,1,0,0,5011280021,2,0,0,5011549499,2,0,0,5013756581,3,0,0,5013766013,2,0,0,5023992703,10,3958147,0,5025160579,2,0,0,5025726463,13,156783,0,5032712491,2,0,0,5035592111,2,94817,0])))) (.node ⟨5858051657,4,[],0⟩ (.node ⟨5311764421,8,[3,16],0⟩ (.node ⟨5172615541,9,[3],12836820581751⟩ (.leaf 18 [5061080473,4,0,0,5110643179,6,0,0,5110658689,1,0,0,5120588311,1,0,0,5130015133,9,0,0,5136370159,11,16856335261,0,5137416191,19,0,3,6,23,71,5155357163,2,45287,0,5158043041,10,0,0,5158142551,1,0,0,5159324683,9,0,0,5159327743,11,68186501,2,11,27,5163926113,9,129137,0,5164278169,1,0,0,5169399737,1,0,0,5170655929,2,0,0,5170659019,5,324075,0,5170659121,9,29156661292481,1,19]) (.leaf 17 [5175731647,15,0,0,5175855427,3,0,0,5176182839,7,0,0,5176804901,3,0,0,5176903811,8,3,0,5177697713,2,0,0,5177852651,8,0,0,5177864701,13,0,1,8,5177868287,14,0,1,28,5267557153,1,0,0,5268211927,4,0,0,5268231271,9,9925343,1,11,5269111829,7,0,0,5270262383,4,0,1,4,5278332197,1,0,0,5279368621,2,0,0,5310548233,1,0,0])) (.node ⟨5584781311,7,[],0⟩ (.leaf 18 [5311771211,1,0,0,5311786847,7,0,0,5312177569,6,0,0,5313316837,7,0,1,19,5320324361,2,3,0,5320851353,4,0,1,15,5321212151,3,0,1,6,5321452939,9,0,1,35,5371542409,2,46973,0,5413837201,12,254425,0,5413838837,5,0,1,12,5420005613,7,13,0,5420380757,2,0,0,5420391317,2,0,0,5439704441,6,0,1,6,5442874963,13,25853,0,5482424513,3,0,1,4,5572656749,2,0,0]) (.leaf 17 [5616176707,1,0,0,5616193087,7,0,1,3,5616503783,11,112850563,1,23,5616514507,10,238297,0,5616519553,6,0,0,5616530579,1,0,0,5617205561,9,74573443,0,5625612163,5,0,0,5625872351,7,0,0,5626841971,2,0,1,3,5626844411,1,0,0,5628060751,11,0,0,5628739681,4,3,1,3,5628739853,5,7,0,5628744703,9,0,0,5628755231,6,0,0,5857491841,1,0,0]))) (.node ⟨6107899453,11,[43],0⟩ (.node ⟨6057627839,2,[],0⟩ (.leaf 18 [5858361661,5,0,1,11,5858719031,14,96213,0,5858721709,8,0,0,5859396587,6,226685,0,5859425797,6,24901,1,3,5859716881,7,0,0,5859865217,2,0,0,5861728669,9,0,1,3,5875196671,10,0,0,5886611587,9,0,1,34,5903568911,9,0,0,5904498511,9,0,1,11,5905534877,8,0,0,5905817009,2,0,0,5905956863,7,0,0,5905997311,9,0,0,5906002439,10,0,0,6056387471,7,43,0]) (.leaf 17 [6057844501,3,13,1,10,6058233121,12,0,0,6059445901,3,0,1,0,6060733507,4,0,0,6073509823,5,0,0,6075016729,9,29763,1,27,6080986621,6,0,0,6088128667,4,0,1,3,6089343167,9,21629743702659,0,6089365901,1,0,0,6091496707,2,0,0,6104032513,3,0,0,6104938009,7,41069,0,6105541003,2,0,0,6105935743,9,0,0,6107185027,11,25191,0,6107698871,9,0,0])) (.node ⟨6356407277,9,[31],26975⟩ (.leaf 17 [6108467837,11,6339839,0,6108479297,7,0,0,6116974531,1,41673,0,6125819551,24,1264981146553045829941750446561,0,6126520681,12,0,0,6137290749,10,0,2,3,13,6137315291,8,7,0,6139321063,15,26343,0,6139461571,4,141021,1,11,6239768191,1,0,0,6240015181,1,0,0,6247553037,1,0,1,3,6248654381,6,0,0,6296068419,6,0,0,6296112731,2,0,0,6296850751,9,862299,2,27,35,6297141247,9,622553,0]) (.leaf 17 [6356927737,1,0,0,6358026211,9,0,2,11,27,6358026527,7,0,0,6358778303,2,0,0,6368453227,8,25445,0,6375468961,2,0,1,3,6382951423,6,59123,0,6386090677,7,25197,0,6386843383,15,68696179,0,6386858143,8,0,0,6386876413,19,47510857,1,26,6390298751,7,0,1,7,6391074847,11,25841,0,6392101007,9,3,2,6,15,6406457453,8,0,1,7,6406732277,12,549879,0,6407722817,6,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab35 : GoodF := GoodF.join ⟨4199424997,1,[],0⟩ tab36 tab37 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab39 : GoodF := ⟨(.node ⟨7665831031,6,[],30557⟩ (.node ⟨6736032941,15,[],3860055⟩ (.node ⟨6559325683,2,[],0⟩ (.node ⟨6420658807,11,[],0⟩ (.leaf 18 [6408845897,14,0,1,39,6416617891,6,0,0,6417001411,1,0,0,6417008737,6,0,1,3,6417498301,7,0,1,16,6417542017,2,0,1,3,6417544087,7,0,1,19,6417760441,11,2943,2,19,24,6417797167,14,11302561136243,0,6417809407,9,0,0,6418315333,11,0,0,6418333183,12,0,0,6418333693,9,0,1,27,6418589473,2,3,0,6420172567,10,45265,0,6420286927,7,0,0,6420297823,16,74863,0,6420298973,8,0,2,23,28]) (.leaf 17 [6421299361,3,0,1,3,6440329381,11,258916509515,0,6440345761,7,156505,1,19,6440609921,1,0,0,6441353221,9,0,2,11,35,6441383939,11,0,0,6441656321,5,0,0,6442431487,10,0,1,2,6442432509,16,0,1,33,6442432511,12,0,1,7,6442450941,16,2866802827,2,19,35,6525454249,6,3844207,0,6533108047,7,0,0,6549997567,6,17,0,6555527161,2,0,1,0,6557405887,7,5,0,6558569677,6,0,0])) (.node ⟨6610170899,5,[15],0⟩ (.leaf 18 [6565521181,5,106879,0,6565921981,13,11945036085097,2,0,27,6568755007,11,23,0,6569833483,3,0,0,6574277407,6,28543,1,19,6574652431,2,0,0,6574696423,6,3,0,6574698463,9,0,1,11,6574702591,9,0,2,8,35,6580206793,9,0,1,11,6587690113,2,0,0,6600983293,8,62293,0,6601375481,2,0,0,6601782553,6,0,0,6606522007,13,76489,0,6607601647,8,140495,1,3,6607601661,8,3587453,0,6609057789,6,45531,1,19]) (.leaf 17 [6611503629,3,0,0,6611505731,12,0,0,6612300287,10,0,2,15,28,6612319423,7,422767,0,6619179831,3,0,1,5,6683062133,6,32723,0,6683066357,2,0,0,6683336693,11,353111,2,4,36,6683426689,6,307663,0,6695339797,1,0,0,6720184333,3,5,0,6721482973,1,0,0,6734088709,5,0,0,6734509133,9,467697,1,23,6734818771,7,76543,0,6735220243,16,0,0,6736032733,6,0,0]))) (.node ⟨7116634613,2,[],0⟩ (.node ⟨6967453183,9,[10,27],5⟩ (.leaf 18 [6766442771,9,3,0,6783077113,10,0,0,6783090017,3,0,0,6783520831,11,144603,2,11,43,6857334901,1,0,0,6857373001,2,0,0,6858198247,1,0,0,6858211201,9,0,1,11,6910805443,8,0,2,11,26,6911675521,17,69800171262761667062249441,0,6928871869,8,0,0,6929316439,1,0,1,3,6934626273,2,5,0,6936569719,4,0,0,6940078763,2,0,0,6964136197,6,455,0,6966112771,10,0,1,27,6967453123,9,43871,0]) (.leaf 17 [6967470473,10,3,0,6988862973,5,0,1,5,7027051351,9,0,1,3,7030474207,18,0,2,3,19,7050857449,6,26221,0,7054254793,4,0,0,7058219437,3,0,0,7062515339,2,0,0,7063943073,5,539553691113,0,7064322631,3,429733887477,0,7064745691,2,0,0,7065628567,7,6026629,0,7080798103,10,0,0,7082361889,8,0,1,0,7082381641,1,0,0,7085857993,11,0,1,11,7115809789,6,521983,0])) (.node ⟨7319502403,3,[],0⟩ (.leaf 17 [7116664951,10,25305,1,19,7119564671,6,3252289,0,7252232803,1,0,0,7253008951,7,58873,1,11,7253036929,12,0,0,7253036983,7,0,2,10,27,7266880783,2,0,0,7283696983,3,0,0,7284251263,8,0,0,7290221441,10,0,2,23,39,7290617781,4,272099,0,7291001801,8,0,1,23,7309213403,5,7,0,7309247041,11,108273,0,7310133641,7,0,0,7310147393,12,92373,0,7319420263,1,0,0]) (.leaf 17 [7320119041,2,0,0,7320285823,6,208895,0,7320313783,11,12268933,1,10,7324301473,2,0,0,7346129953,9,0,0,7347219871,7,0,1,3,7347224503,8,0,1,11,7347624833,6,0,1,15,7348362573,7,61693,0,7361505383,2,0,0,7489688383,1,0,0,7492486181,8,0,0,7498467259,7,19,1,11,7505499109,6,31473,0,7536035771,1,0,0,7538389769,3,3,0,7662883201,1,0,0])))) (.node ⟨8781888071,6,[],140905⟩ (.node ⟨8330411821,5,[8,16],0⟩ (.node ⟨8117411149,1,[],0⟩ (.leaf 18 [7678141997,3,0,1,7,7726344797,5,0,1,15,7726345751,7,0,0,7736962231,15,5861977,2,3,26,7812731593,9,0,0,7813048447,7,0,0,7813088641,14,0,1,24,7822609957,5,96071,0,7874609023,18,5,1,27,7874614609,8,3995751,1,2,7882682569,7,567649,2,3,27,7884220387,8,0,0,8043670051,1,0,0,8081442739,1,0,0,8092093573,1,0,0,8106610279,3,0,0,8111662411,12,0,3,8,16,26,8112481289,1,0,0]) (.leaf 17 [8117468381,5,5,1,7,8118620161,11,26739,0,8123295031,5,0,1,19,8123301889,11,11819618133375,0,8168935843,11,42953,0,8169495127,7,0,0,8169964321,11,0,1,27,8170488121,8,3945347,1,19,8170488607,10,0,0,8182546303,10,0,0,8182547209,6,44491,0,8183022721,6,288839,0,8185765891,6,7,0,8187218821,8,92822069349,0,8187265783,9,5,0,8330008867,6,0,0,8330411711,1,3,0])) (.node ⟨8424803893,1,[],5⟩ (.leaf 18 [8331019903,11,0,0,8333393671,2,0,1,3,8358217471,7,63683,1,11,8361992167,7,7907207,0,8374324733,1,0,0,8393572583,6,0,0,8393583307,6,0,0,8393599379,1,0,0,8394854347,6,3746535,0,8395599001,6,418001,0,8395606501,2,502233,0,8395661647,7,0,0,8396135401,11,0,2,3,35,8398859137,6,0,0,8399010883,1,0,0,8407338463,1,0,0,8424093637,1,0,1,2,8424117721,1,0,0]) (.leaf 17 [8425816377,3,0,0,8522758417,16,0,0,8522760577,9,532309895,0,8522760703,16,5,0,8588345347,16,4193871,0,8588861443,14,0,0,8588877823,16,30307,0,8739705787,7,0,0,8743364597,7,241,0,8760550667,10,3,0,8760551941,5,0,0,8764670431,3,0,0,8766186049,1,126427,0,8774285953,2,0,0,8777088667,2,0,0,8777604583,1,0,0,8777612953,6,0,0]))) (.node ⟨9317745769,4,[8],0⟩ (.node ⟨8828405861,4,[],0⟩ (.leaf 18 [8781909653,6,0,1,15,8789147257,3,0,0,8789164021,3,375537,0,8791193981,1,0,0,8808522367,16,657,1,18,8809047493,5,0,0,8810569993,2,0,0,8812034401,9,7,2,11,27,8812163371,1,0,0,8812207301,6,92797,0,8812567957,1,0,0,8812605761,1,0,0,8824127443,6,141269,0,8824291327,9,0,1,19,8824465397,3,3,1,6,8824745921,9,0,0,8825572943,3,0,0,8827737281,4,0,0]) (.leaf 17 [8829517367,4,29805,0,8829531391,10,23,1,0,8857296131,6,0,1,7,8858353141,3,0,0,8958599431,3,0,1,11,8958642103,2,0,0,9029239571,4,0,0,9040215577,5,0,0,9051224699,1,0,0,9087916031,4,25693,0,9157912717,6,0,0,9245682931,5,81787,0,9246611047,1,0,1,2,9246672769,9,1526317397,0,9265597801,1,0,0,9265597867,1,0,1,3,9265643641,7,9877635,0])) (.node ⟨9536876593,1,[],0⟩ (.leaf 17 [9333796279,2,3,0,9335908663,1,0,0,9337442263,10,0,0,9337464529,5,0,0,9338598949,8,814311,0,9338600041,8,0,1,16,9417446621,6,3651975,0,9418531201,12,3,0,9489969817,10,0,1,35,9492692983,6,0,0,9492731369,6,3176261,0,9502411861,13,0,1,40,9502503433,5,0,0,9503118973,7,0,0,9503750449,5,415,0,9533344939,1,0,0,9535631351,2,0,0]) (.leaf 17 [9539749127,2,323271,0,9543665077,5,193015,0,9552680031,1,0,1,3,9580237453,1,0,0,9610715063,2,0,0,9611872481,2,0,1,7,9613317261,6,0,0,9629051981,5,26735,0,9629069311,12,45181,0,9719121151,6,0,0,9719581561,1,0,0,9720124321,6,0,0,9720152137,9,0,0,9720307711,24,66988636305,0,9720805267,7,0,1,19,9721142857,12,3358045,0,9721320283,14,0,1,43]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab40 : GoodF := ⟨(.node ⟨12276631217,5,[],0⟩ (.node ⟨10619203681,3,[],3236559⟩ (.node ⟨10051236193,1,[],0⟩ (.node ⟨9972749803,3,[],336371⟩ (.leaf 18 [9777645037,11,925935,0,9785573393,3,0,0,9788233789,1,0,0,9792185003,2,0,1,4,9795640321,11,1943714494459,0,9796099801,12,130407,1,11,9796632583,8,0,0,9796817539,17,27223,1,19,9823931041,1,0,0,9839475259,4,0,1,3,9847453751,10,0,0,9854634367,6,7,0,9865071707,8,3893445005,0,9865252443,11,0,0,9866293981,17,70966434467588734453,0,9866311877,5,0,0,9866313727,7,0,0,9867965377,5,0,0]) (.leaf 17 [9972791477,5,549189,0,9972870199,2,0,0,9972901313,5,25799,0,9972924233,14,0,0,9976604761,7,189677,0,9977134591,7,0,1,8,10007324671,7,0,0,10010150623,1,0,0,10015839397,3,0,0,10016850503,1,0,0,10016916701,11,0,0,10022560031,1,0,0,10023916379,1,0,0,10025140191,1,0,0,10026298661,6,0,0,10027503599,10,0,0,10049060863,10,0,0])) (.node ⟨10298321627,1,[],0⟩ (.leaf 18 [10051275319,18,5251301,0,10051407773,8,3566709,0,10051452737,13,3324551,0,10065170407,3,0,0,10065431479,2,0,0,10065786113,2,0,0,10065805049,9,0,1,31,10066253021,1,0,0,10067895307,8,0,1,19,10104078263,2,0,0,10122285851,4,0,0,10123312323,1,5,0,10262549071,11,0,1,40,10266398773,5,0,0,10270592489,8,0,0,10273767871,9,0,1,11,10274778889,3,0,0,10274826161,11,0,1,39]) (.leaf 17 [10301800447,7,0,1,18,10316963863,4,0,0,10316969161,2,403039,0,10327839043,11,0,0,10350204937,2,11,0,10351521911,9,387,0,10354044929,1,0,0,10354170833,6,1844892400255,0,10355192537,7,0,0,10355474431,11,498360937573,1,16,10355655099,9,1403911174755,2,1,18,10355713531,6,0,1,11,10355723407,6,0,0,10355729407,11,163366352381,0,10355736571,14,0,2,27,35,10538120783,1,0,0,10618700713,5,926587,0]))) (.node ⟨11763875843,4,[],0⟩ (.node ⟨11234226481,5,[],0⟩ (.leaf 18 [10619428247,2,3,0,10623599647,9,0,0,10625416393,5,0,0,10640625637,1,0,1,3,10642379869,4,0,1,11,10741936733,7,0,0,10826512327,12,0,1,18,10827671261,3,0,1,7,10839672437,5,0,0,10840830751,8,0,1,26,11169560671,6,0,0,11169561227,9,0,1,6,11231649829,13,117954151966629226451,0,11231665411,9,3,0,11232386173,9,0,0,11233007101,5,0,1,16,11233055801,7,0,0,11233716691,8,174419,1,3]) (.leaf 17 [11253229093,5,0,0,11254478089,5,0,1,2,11256121441,6,866263,1,19,11257489793,1,0,0,11257490453,7,0,0,11257510451,8,0,1,22,11658533231,4,0,0,11710203529,1,0,0,11714900497,10,0,1,35,11714983279,7,59,1,3,11716720439,4,0,0,11717387791,6,0,0,11717437957,15,54158929,1,3,11718851467,5,0,0,11719137271,6,851649,0,11719693477,6,0,1,2,11723457337,10,142415,0])) (.node ⟨12178732053,6,[],156227⟩ (.leaf 17 [11780236519,16,0,1,3,11800233541,1,0,1,0,11801171329,9,0,0,11805741551,7,0,0,11809628171,3,0,0,11811066773,14,469299853,0,11811913727,5,0,0,11812012027,12,0,0,12018154907,3,0,0,12115267123,1,0,0,12118943671,1,0,0,12120362983,10,0,0,12121094641,1,0,0,12121482691,4,0,2,3,11,12121489727,8,3,1,4,12149248693,5,0,0,12149254783,11,734445,0]) (.leaf 17 [12208049443,4,0,0,12209077921,8,81221,1,3,12209087383,7,257731,0,12209893313,1,0,0,12210381037,8,5,1,18,12226374463,5,0,1,11,12227881609,5,0,1,8,12251568991,10,0,1,19,12252460993,3,0,1,11,12252969089,6,3,0,12253111477,8,0,0,12253134847,24,0,2,3,50,12253761049,1,0,0,12271331497,4,0,0,12274581497,6,0,0,12274630583,6,0,0,12274630607,7,201,0])))) (.node ⟨13160412763,8,[],0⟩ (.node ⟨12835389817,10,[],0⟩ (.node ⟨12767436263,5,[],0⟩ (.leaf 18 [12278898691,7,0,1,24,12278922751,11,3,1,35,12480031903,7,0,0,12495012991,1,0,0,12495313211,4,0,1,6,12496039963,3,0,0,12576678623,9,0,0,12713484179,3,0,0,12714175133,2,0,0,12715276201,4,62063,0,12716028797,8,0,0,12717556987,10,0,0,12717604831,10,0,0,12717621247,16,0,1,3,12717629759,6,5,0,12717653887,7,0,1,2,12742619041,9,3976323,1,1,12748611409,7,9879895,0]) (.leaf 17 [12772175263,9,0,1,26,12781881347,3,0,0,12782157697,8,0,0,12784137627,6,0,1,13,12784138007,4,0,0,12784238589,7,0,0,12814051633,6,0,0,12817695041,19,14070351,0,12833219401,7,190589,0,12833454301,7,3456727,0,12833786029,2,0,0,12834039727,7,0,0,12834043777,4,0,0,12834300547,10,0,0,12834316927,7,0,0,12835070047,7,7,0,12835082053,3,0,1,8])) (.node ⟨13030005817,3,[],0⟩ (.leaf 18 [12835582093,5,0,0,12835778047,6,259453,0,12838663531,6,0,0,12840597143,7,5630973,0,12840599479,7,911051,1,3,12841080001,2,0,1,0,12848993921,9,3,0,12879905251,10,10183811,1,27,12879921631,11,0,2,27,35,12880634191,7,525415555,0,12881223937,12,6373231,0,12882255877,7,0,0,12882526211,5,0,0,12882796543,13,0,1,42,12882804607,27,0,1,19,12883304451,1,0,0,12884862973,14,141795,0,12884877307,6,45931,0]) (.leaf 17 [13046663137,11,0,0,13046675329,5,62202243,0,13057591741,3,0,0,13100415379,2,0,0,13100515327,12,7,1,34,13109821243,4,0,0,13110559717,5,0,0,13114861121,4,0,0,13115007453,5,0,0,13116355867,1,0,0,13118618881,3,0,0,13131843961,8,61,0,13133447167,7,29,0,13136453501,2,0,0,13137520663,4,0,0,13147749871,2,0,0,13149392383,8,0,0]))) (.node ⟨13924859719,7,[],5792233⟩ (.node ⟨13472078741,9,[],0⟩ (.leaf 18 [13168046233,2,0,0,13202750699,4,0,1,15,13203119521,6,0,0,13213577541,6,665827,0,13218115487,12,0,3,15,38,44,13238359431,1,0,0,13241589911,2,0,0,13363666783,6,0,0,13365422977,11,7943301,0,13366751651,3,0,0,13440353083,1,0,0,13461053107,2,0,0,13469010097,3,0,0,13469018287,8,0,0,13469637533,3,0,0,13470440413,10,0,0,13470559883,6,205563,1,4,13472077949,7,0,0]) (.leaf 17 [13564662133,6,0,0,13566084691,2,0,0,13566180023,2,5775747,0,13566238769,7,0,0,13567042249,1,0,0,13699671991,15,38894577,0,13716383413,7,0,0,13716396367,1,41691,0,13805955073,15,3586933,0,13805963263,12,0,1,27,13807621609,16,588247,2,16,59,13821676801,17,206401,4,3,11,35,51,13823337859,11,467153,1,35,13826066203,1,0,0,13844846809,5,0,0,13868524587,1,0,0,13869258877,4,0,0])) (.node ⟨14200688051,4,[],19⟩ (.leaf 17 [13927675501,5,0,0,13933383337,1,0,0,13941325241,6,0,1,7,14000731831,2,0,0,14054102701,12,0,1,11,14077546981,3,0,0,14109345613,5,0,1,11,14122171019,8,0,1,15,14124987371,5,24697,0,14126117671,4,0,0,14132380837,6,0,0,14164723777,12,11,0,14164877633,6,0,0,14164974793,2,0,0,14169122713,1,0,0,14188045129,2,0,0,14188828963,1,0,0]) (.leaf 17 [14202329173,5,0,1,11,14202437369,1,0,0,14231612791,10,0,0,14236207733,6,0,2,7,14,14237346121,8,177907,1,3,14237443841,5,0,0,14506008961,12,0,2,3,24,14506036663,7,0,0,14506057729,6,0,0,14578250611,2,0,1,3,14579639497,1,0,0,14580441121,3,0,0,14581825509,8,0,1,30,14582003383,8,5,1,27,14582021763,9,0,1,26,14607333707,8,7037783,0,14620253339,14,898905,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab38 : GoodF := GoodF.join ⟨9774710921,7,[7],0⟩ tab39 tab40 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab34 : GoodF := GoodF.join ⟨6408105007,21,[83],0⟩ tab35 tab38 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab43 : GoodF := ⟨(.node ⟨18675236803,2,[],0⟩ (.node ⟨16660820959,4,[3],0⟩ (.node ⟨15645189841,1,[],0⟩ (.node ⟨14998439479,4,[],0⟩ (.leaf 18 [14640569239,12,3,1,8,14641823743,6,0,0,14658320641,1,0,0,14658567809,9,0,0,14692561187,2,0,1,7,14694350863,11,0,1,43,14694438851,1,0,0,14694514753,2,0,0,14695240323,3,0,0,14696288897,1,0,0,14696725073,1,0,0,14696725143,9,0,1,21,14904282031,4,46323,0,14959081379,1,0,0,14965692429,1,0,0,14996440297,7,408137,0,14997402169,3,42613,0,14997562273,6,0,0]) (.leaf 17 [15003408439,5,0,0,15071957107,16,0,0,15331661239,2,46707,0,15332523743,6,0,1,4,15335296129,6,0,1,3,15337126171,5,0,2,8,19,15358718413,4,0,0,15446324137,7,3,0,15452173129,12,5384407,1,43,15473897867,7,237,0,15473924461,7,0,1,11,15477974049,1,0,1,3,15479853733,2,0,0,15626203063,10,11038583,0,15626298313,8,0,1,27,15626307511,10,3668053,2,3,8,15645009481,5,0,0])) (.node ⟨16244630071,6,[],0⟩ (.leaf 18 [15747654529,14,3290433,1,43,15749229217,9,0,1,18,15749244031,13,4029841,1,35,15764402779,2,0,0,15765365137,7,0,1,19,15765582211,6,0,1,16,16072140703,3,0,0,16108102901,4,3,0,16118437303,7,0,0,16118465189,9,0,0,16179860729,7,0,0,16211303239,2,0,0,16213220071,12,123615,0,16234822663,2,0,0,16234938367,5,0,0,16235290999,1,0,0,16238248321,4,0,0,16243589371,5,241,0]) (.leaf 17 [16245541489,1,0,0,16246603651,8,0,0,16337949601,19,450909,2,26,67,16337956993,7,0,0,16338015769,9,0,1,35,16339913059,12,3,0,16340879329,8,0,0,16340961631,12,0,0,16363112329,4,0,0,16365078811,4,0,0,16366108543,11,5339987,0,16366174207,8,0,1,3,16372540543,9,24671,0,16374529663,27,789114321497,0,16374560767,25,235382347797447958779,2,35,99,16658349017,4,3302753,0,16660017607,1,93791,0]))) (.node ⟨17548829341,6,[],0⟩ (.node ⟨16845516017,4,[],25441⟩ (.leaf 18 [16666787281,5,0,1,10,16706211631,4,0,0,16714730113,2,0,0,16720011137,4,276569,0,16748618897,8,0,1,20,16785960851,4,0,0,16787144701,7,0,0,16789395937,8,1014489,0,16789414393,6,0,0,16794320407,5,0,0,16796417377,1,0,0,16796803859,1,0,0,16797687043,4,0,0,16797702241,4,0,0,16798066723,2,0,0,16798316491,7,0,0,16803089227,2,0,0,16806310831,7,591,0]) (.leaf 17 [16846003757,7,0,0,16848580481,3,0,0,16851632743,1,0,0,16851664847,8,31359,0,17042530303,10,0,0,17043546271,12,28275,0,17176674313,10,0,0,17480874233,5,0,0,17480907551,12,0,1,39,17486465281,18,0,0,17486720767,6,0,0,17486729083,8,0,1,27,17494963867,10,0,1,3,17515381771,4,0,0,17518968137,2,0,1,4,17521101229,12,29111171,1,11,17545754101,5,0,0])) (.node ⟨17655818563,1,[],0⟩ (.leaf 17 [17552028547,7,0,0,17555225897,5,0,1,6,17578327937,6,0,0,17618472401,13,3765999,0,17620132471,10,0,0,17622212371,8,374271,0,17624153983,15,0,0,17624154103,8,44501,0,17624414411,5,0,0,17630634271,12,0,1,43,17632819333,10,0,0,17645564057,5,0,0,17648532163,9,3,0,17649496313,2,0,0,17649631231,9,0,1,27,17653035493,1,0,0,17653267577,11,55271588127727,0]) (.leaf 17 [17659062781,7,0,1,0,17670551813,1,0,0,17709867673,4,0,0,17713113077,10,0,1,39,18086620819,4,0,0,18172583647,1,0,1,2,18315809053,7,0,0,18518657527,2,0,1,3,18520825441,5,0,2,3,19,18521502409,5,483,0,18528131329,9,0,1,3,18634353979,1,0,0,18635762689,1,0,0,18637757239,20,301132278241,1,19,18638927137,5,147439,0,18638962201,6,0,1,11,18667667383,7,158325,0])))) (.node ⟨21238949489,9,[],0⟩ (.node ⟨20052908929,1,[],0⟩ (.node ⟨19441591993,8,[],0⟩ (.leaf 18 [18677088763,13,0,1,11,18677233303,7,0,0,18677235223,6,32635,0,18983090029,9,0,0,18985241137,4,0,0,19004815537,9,7,0,19006237843,5,29143,0,19006998923,1,0,0,19105359681,4,24827,0,19160577691,1,0,0,19169322733,7,0,0,19219813297,2,0,0,19255787777,5,0,0,19258088657,3,899573,0,19260518911,6,0,1,19,19437055741,10,0,2,3,19,19439255827,8,0,0,19440295003,15,0,0]) (.leaf 17 [19591271299,9,7033283739211,1,27,19592200063,12,0,1,27,19595507713,9,0,0,19730105777,7,0,1,4,19732587967,15,0,1,19,19732589819,7,0,0,19732625443,10,0,0,19732626839,7,0,0,19945508809,8,0,0,19945835521,6,6320333,1,19,19955211931,6,0,0,19982873801,1,0,0,19983916243,5,0,0,20020301173,1,5,0,20046197923,1,0,0,20046817409,1,0,0,20052587759,1,0,0])) (.node ⟨20682636487,6,[],500847⟩ (.leaf 18 [20098121143,10,0,0,20102604439,3,0,0,20102752483,11,0,2,11,27,20132501527,3,0,0,20243120347,1,0,0,20244569983,5,0,0,20532703561,2,0,0,20538755849,5,5,1,15,20549664767,13,0,0,20556093703,7,76401,1,27,20603443703,5,1045849,0,20632242223,4,29,0,20632510417,5,192449,1,3,20634791773,5,0,0,20643630793,11,0,0,20655744001,6,0,0,20656480153,6,0,0,20657015161,18,47709,2,27,51]) (.leaf 17 [20682636929,9,0,0,20690890243,5,0,0,20702795521,4,0,0,20702921039,12,58713,1,31,20702926591,12,0,1,19,20707115927,7,0,0,20707211263,15,20657029,0,20708101321,2,0,0,20708102143,9,0,0,20710909361,1,0,0,20711310197,12,128069,1,31,20711473151,12,0,0,21072847697,3,0,0,21072868069,4,0,1,3,21081154053,7,5694597,0,21087147139,4,0,2,3,11,21238857727,7,0,0]))) (.node ⟨23614455191,6,[],63427⟩ (.node ⟨22514846057,3,[],0⟩ (.leaf 18 [21242394309,7,31177,1,13,21246979771,1,0,0,21247448717,9,2388347267,1,12,21655061041,4,0,0,21655348807,6,0,0,21677690161,6,0,1,19,21679878539,4,0,0,22339121057,8,0,1,6,22339125121,4,458215,0,22339125187,5,0,0,22465795921,2,0,0,22466121829,4,16770695,0,22467433381,10,0,0,22468715093,4,0,0,22468821757,9,0,0,22503399413,5,851957,0,22507483151,7,0,1,23,22510149253,4,785775,0]) (.leaf 17 [22514978287,10,0,0,22514978453,6,191103,0,22515023861,6,0,0,23429966557,7,63729,0,23434775573,4,0,0,23434875787,1,0,0,23434875913,10,0,0,23437724651,7,0,0,23439145341,3,0,1,3,23439265923,4,0,1,15,23439386953,6,0,0,23500825079,5,0,0,23536913629,1,25823,0,23560473037,10,570609,0,23611438061,5,0,1,7,23614410767,6,63067,0,23614453399,8,0,0])) (.node ⟨24416180143,4,[10],0⟩ (.leaf 17 [23617814561,4,93905795,0,23619256331,2,0,0,23619436543,12,39433723,1,27,23622252533,18,324929,1,31,23622320117,18,290919,1,44,23622827959,3,439401,0,23623827069,6,0,0,24048566771,2,17,0,24237771799,6,0,0,24242965321,8,41455,1,16,24311846347,7,3,0,24325505023,7,0,0,24333516071,1,0,0,24337972487,2,0,0,24357343393,2,0,0,24357372671,12,0,0,24416176801,4,0,0]) (.leaf 17 [24418155841,10,403930722895,0,24420761587,5,225989,0,24421302593,10,24925,0,24430795423,9,0,0,24433868483,3,0,0,24447664441,1,0,0,24484983169,4,0,1,11,24506269693,11,0,1,11,24511465821,6,13,1,3,24556029601,6,17,0,24556060831,9,222325,0,24959963923,8,10286079,0,24993059709,6,0,0,25157138533,3,46571,0,25157811737,2,0,0,25426718641,1,0,0,25428334081,1,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab44 : GoodF := ⟨(.node ⟨29957469121,6,[3,11],0⟩ (.node ⟨26939237887,5,[],10857797⟩ (.node ⟨25685917687,11,[],0⟩ (.node ⟨25625830901,6,[23],6776151⟩ (.leaf 18 [25435235261,6,0,0,25435307773,11,7,1,26,25473813289,8,0,1,19,25480556989,7,0,1,2,25480560283,4,0,1,10,25485052027,4,0,0,25485238081,7,3,1,26,25530246407,6,0,0,25547304661,9,0,0,25561186813,6,0,0,25561195003,6,0,0,25568151041,4,0,0,25568275127,12,27211611,1,7,25568275251,8,619867,1,27,25568404027,10,0,1,19,25568420161,5,0,0,25624170961,3,0,0,25625829811,8,0,0]) (.leaf 17 [25628573209,1,0,1,2,25632420031,16,306265,1,48,25663635769,17,339939,0,25666520707,4,0,1,3,25670115613,6,0,0,25673132791,8,32199,1,11,25674394111,8,0,1,3,25678059739,1,0,0,25678064131,4,0,0,25681150121,2,0,1,7,25681198301,3,0,1,7,25681198957,8,0,0,25682774017,3,199,0,25685344417,5,3866463,0,25685392351,9,893815,0,25685590657,4,0,1,3,25685867173,6,0,0])) (.node ⟨26298809881,9,[16],0⟩ (.leaf 18 [25761391237,7,0,0,25764487183,9,0,0,25765406753,5,0,0,25766600711,4,0,0,25766633469,6,26491,1,15,25769730043,15,0,0,25769730047,7,0,1,4,26101715767,7,0,0,26101820161,5,0,0,26113497979,8,26611,0,26189503751,5,0,0,26220985957,4,0,0,26244729781,5,0,0,26265193249,10,113769,0,26295115009,6,0,0,26295128191,10,0,2,8,19,26297120767,10,0,1,19,26298760207,2,0,0]) (.leaf 17 [26302529413,5,359,0,26320780261,4,193501,0,26320829641,1,0,0,26339311513,5,3,1,11,26404089247,6,0,1,19,26430326837,3,0,0,26436123401,2,0,0,26444975077,7,109183,0,26476718829,1,0,0,26730341891,4,0,0,26732248567,9,0,0,26733346771,9,17030830908103,2,3,24,26733707191,3,244077,0,26870363201,7,585835,0,26936375827,16,0,1,35,26937933803,5,0,1,5,26939095073,4,0,1,15]))) (.node ⟨28324763863,1,[],0⟩ (.node ⟨27643340419,10,[],0⟩ (.leaf 18 [26939274461,9,48343,0,26940817013,8,927169,1,23,26940911617,12,0,1,19,26943996101,6,0,1,6,26944157503,6,0,0,26992209757,3,643,0,27065770597,1,0,0,27082243859,4,0,0,27087718713,1,0,0,27132360007,4,0,0,27396103831,3,0,0,27396208351,7,0,0,27399343159,12,57721,3,8,18,35,27399536767,13,0,1,19,27429492511,7,275275,1,27,27610224643,10,0,0,27610240201,12,25693,0,27615079441,17,26178704370507,1,24]) (.leaf 17 [27643353601,21,0,2,11,48,27648509953,11,0,0,27652119169,2,0,0,27700648847,3,0,0,27714299731,4,3239107,0,27731117131,4,0,0,27740018307,3,0,0,27785984657,4,0,1,6,27850800961,7,0,0,27851399971,4,0,0,28154403559,5,604531,0,28163616139,1,0,0,28217021641,1,0,0,28255209653,3,0,0,28264628843,4,0,0,28319751793,3,0,0,28323208393,14,0,0])) (.node ⟨29139779233,8,[],0⟩ (.leaf 17 [28385556023,3,0,0,28385563811,5,0,0,28401376091,9,30421,0,28401653887,6,0,2,0,19,28403432569,4,0,0,28449431551,14,0,0,28463238539,1,0,0,28466517277,5,3,1,3,28466555381,5,3,1,6,28474692241,8,0,0,28478255861,6,0,1,7,28478258677,1,43,0,28692407437,1,0,0,29011757023,14,0,0,29011953977,11,396691073001,0,29012036023,7,27371,0,29012073253,7,0,0]) (.leaf 17 [29154990331,5,0,2,3,16,29159278867,8,0,0,29163960849,5,0,1,1,29236853539,11,0,4,3,19,27,43,29236979099,8,0,0,29240394751,6,6321003,0,29240459263,8,0,0,29280072751,4,0,0,29294855041,7,0,0,29317135207,6,19,1,3,29386920963,1,0,0,29388898303,11,193501,0,29390471303,3,0,1,7,29390536607,9,633799,0,29393593591,3,90353,0,29785725481,3,0,0,29931398521,1,0,1,3])))) (.node ⟨35121388181,3,[],0⟩ (.node ⟨32493269023,7,[],0⟩ (.node ⟨32216200271,12,[39],68434819⟩ (.leaf 18 [29994803851,1,0,0,30022137169,7,0,0,30120869101,7,0,0,30153825957,6,25971,1,3,30651314999,4,0,0,30651414823,15,0,0,30651531593,5,0,0,30662906863,6,0,0,30888995017,12,0,1,19,31250911123,3,0,1,10,31252615021,6,0,1,19,31290589081,1,0,0,31494471427,8,0,1,3,31494673459,7,7,0,31498697929,13,372079,0,31533592567,7,42607,0,31536611329,8,60832348779,1,8,32216126231,3,0,0]) (.leaf 17 [32302703089,8,210921,1,19,32313849821,2,0,0,32368295467,3,0,0,32422544629,5,0,1,11,32424591361,12,0,1,43,32426626663,9,424545,0,32446660033,6,0,0,32465904937,3,0,0,32468599909,16,0,1,43,32469873451,8,340075,0,32469876119,4,0,0,32476379167,6,0,0,32476626817,6,688097,0,32485210243,8,123613,0,32489260081,7,0,0,32493017437,1,0,0,32493268897,2,0,0])) (.node ⟨33445838333,1,[],0⟩ (.leaf 18 [32673919363,7,0,0,32673935743,16,901,0,32675883619,8,0,0,32679903103,15,58552805,1,27,32681759623,10,0,0,32681766937,6,0,0,32728305943,7,0,1,11,32728344577,4,0,0,32731967617,8,0,0,32732284033,17,0,0,32732348413,12,0,0,32747983363,6,0,0,32748867967,6,0,0,32748875227,7,10823927,1,19,32749121311,12,524239,0,33316696697,1,0,0,33332810779,3,0,1,0,33334155709,1,0,0]) (.leaf 17 [33452153473,12,331,1,43,33588637591,1,0,0,33596630881,6,0,0,33627238649,2,0,0,33691032023,3,0,0,33692007437,3,0,0,33695863751,2,0,1,7,34355150881,5,0,0,34355273761,15,0,0,34961770061,2,0,0,34973024161,5,0,0,34973281717,7,0,0,34973413277,4,24819,0,34989926683,6,3,0,35097344641,3,3,1,3,35110518773,3,32767,0,35121208001,3,0,0]))) (.node ⟨37354364491,4,[],3765627⟩ (.node ⟨35429007137,1,[],0⟩ (.leaf 18 [35123526133,2,0,0,35127753287,4,0,1,7,35127820277,13,0,1,47,35158589443,6,0,1,11,35236814737,3,0,0,35237195159,4,3374529,0,35248339297,9,0,1,19,35248406527,14,30629965,1,35,35248661887,8,0,0,35248829957,7,0,2,12,22,35248861483,6,24655,0,35259249637,6,62171,0,35265429517,4,603509,0,35300835317,3,0,1,7,35310900133,7,0,2,11,27,35317956607,9,0,1,34,35318125561,10,7583790643799,1,24,35318136821,3,0,0]) (.leaf 17 [35433412597,7,0,0,35894915383,8,0,1,10,35895019081,1,0,0,36116729881,4,0,0,36155785681,5,0,0,36172206769,5,0,0,36172592291,4,0,0,36177552511,7,0,0,36982305043,2,0,0,36984681247,6,352851,0,37043404831,7,306913,2,3,8,37043643337,13,1028421,2,3,51,37057486591,7,0,1,19,37269385831,9,42731,0,37275533311,11,25491060990791,1,26,37335334693,10,0,1,10,37354364479,3,0,2,2,11])) (.node ⟨38880645631,7,[],0⟩ (.leaf 17 [37354466533,3,0,1,11,37970924653,4,0,1,11,38007310867,3,0,1,3,38010030113,4,0,0,38015074303,9,0,0,38073110867,2,0,1,6,38152912961,5,0,0,38302749089,3,0,0,38305206269,7,0,0,38307860281,4,0,0,38321152637,6,0,1,4,38447599937,4,194045,0,38874111481,8,0,0,38876159107,3,763753,0,38878493113,2,0,0,38878524163,4,0,1,10,38880589933,12,79083,1,27]) (.leaf 17 [38881230721,15,0,1,16,38884793929,4,175449,0,38885086441,5,49493,0,39088038791,1,0,0,39098843683,5,3,0,39104957011,8,9795549,1,0,39156684577,3,0,1,2,39156854249,6,0,0,39156931991,4,0,0,39182374423,11,0,0,39186380833,6,0,0,39186755071,13,6978403,0,39187073953,10,0,2,11,27,39191276911,10,1099,0,39391890613,9,7596133,0,39400317641,6,0,0,39452991283,1,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab42 : GoodF := GoodF.join ⟨25432129417,12,[],0⟩ tab43 tab44 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab46 : GoodF := ⟨(.node ⟨51364466977,1,[],0⟩ (.node ⟨47123320351,2,[],0⟩ (.node ⟨41422946287,12,[3],0⟩ (.node ⟨41082605033,4,[],0⟩ (.leaf 18 [39465175319,7,0,0,39890943451,11,0,0,39891694537,1,0,0,40062778943,1,0,0,40099738613,3,0,0,40195936783,3,0,1,11,40200750403,9,844135,0,40205393281,3,0,1,11,40205504893,4,0,0,40205811493,3,0,0,40205811701,7,0,0,40255748527,4,0,0,40266676703,1,0,0,40488650171,6,0,0,40493248469,5,0,0,40885270337,4,0,1,15,40942416337,2,0,0,41077433339,6,0,0]) (.leaf 17 [41082679201,11,13,0,41091803201,4,0,0,41097248641,3,0,0,41099328713,4,0,1,14,41264677411,7,6684775739761,0,41400694561,4,0,0,41400844321,3,0,0,41405852567,7,0,1,15,41409494017,7,0,0,41411148599,4,5,0,41414494213,9,29901,0,41416801841,5,0,0,41421779219,5,0,0,41422499201,5,0,0,41422827791,5,0,0,41422864827,7,4142327,0,41422917607,5,75497,0])) (.node ⟨44937163057,1,[],0⟩ (.leaf 18 [41422946303,13,0,0,41463580519,2,0,0,42145729351,4,0,0,42162308103,9,0,0,42162411103,3,0,0,42162412627,6,0,0,42494689823,10,161818566863,0,43362896641,4,0,1,0,43542555061,1,0,0,44586696577,5,0,0,44663297897,2,0,0,44678242103,8,1254317125631,1,4,44678244907,9,0,1,35,44678249099,3,0,0,44929232843,1,0,0,44931506131,4,0,0,44932222717,5,0,0,44934866933,7,0,2,7,23]) (.leaf 17 [44937299137,5,600403,0,44937643027,2,0,0,45010083113,2,0,0,45013181989,3,237,0,45014754671,3,0,0,45015051931,8,0,0,45028603903,10,973,0,45030047683,7,0,0,46634132101,4,0,0,46817011463,7,92025,0,46866956939,7,0,0,46869811201,5,0,1,19,46871292719,2,0,0,46875171299,7,0,1,12,46875541493,18,649557798527,1,23,46878862673,5,0,0,46892361421,1,0,1,3]))) (.node ⟨49989093643,1,[],0⟩ (.node ⟨48675848327,5,[7],3554119⟩ (.leaf 18 [47224125079,4,0,0,47228575159,3,0,1,3,47228776493,5,0,0,47233415041,7,0,0,47235629111,10,0,0,47238782987,7,0,1,23,47242963587,2,0,0,47247582593,2,0,0,47247654847,10,0,0,47247988049,3,0,0,48072610357,8,0,0,48478836941,1,0,0,48485930947,5,0,1,3,48485958907,7,91373,1,3,48591238777,4,0,0,48623692567,2,0,1,3,48630075079,3,31219,0,48639660213,2,0,1,7]) (.leaf 17 [48730768113,4,63991,1,15,48730861009,5,0,0,48830565187,1,0,1,3,48835517977,2,0,0,48860293921,4,0,0,48863428921,3,696929,0,48867451421,12,0,0,48867829601,7,0,1,7,48886407529,9,0,0,49014018769,4,0,2,0,11,49015045657,3,0,0,49022931641,5,0,0,49098325631,6,29021,0,49106814641,1,0,0,49115691103,8,7089789,1,10,49849502761,2,3,0,49986058397,1,0,0])) (.node ⟨51136564097,1,[],0⟩ (.leaf 17 [50368187811,5,353141,0,50368901657,2,0,0,50377129787,1,3,0,50377741457,1,0,0,50380237787,2,0,1,4,50851256819,3,0,0,50864250643,4,0,1,11,50864333501,7,0,0,50870096881,8,0,0,50961027491,1,0,0,50961113977,8,0,0,50964076507,6,0,0,51003639293,7,0,1,23,51069455111,3,0,0,51095011327,11,635253,0,51117188977,4,0,0,51120301303,3,0,0]) (.leaf 17 [51136799809,5,0,0,51136954367,8,0,0,51251661337,8,0,0,51251661823,7,1027955,0,51253832597,3,0,0,51332780809,4,0,1,0,51334037533,5,128873,0,51341853049,5,0,0,51342071311,5,0,0,51342344191,7,0,1,16,51342474751,15,56575195481,1,16,51348788221,5,46423,1,11,51354957163,3,0,0,51362294621,4,0,0,51362300231,1,0,0,51362412547,5,3418957,0,51362427397,5,9663333,0])))) (.node ⟨56933048117,5,[],0⟩ (.node ⟨53878548911,7,[],0⟩ (.node ⟨52597620223,6,[],0⟩ (.leaf 18 [51365106337,5,0,0,51370639843,6,0,0,51371429677,2,0,0,51371835391,20,42766338122357,2,3,59,51530825767,9,3,0,51539200463,6,0,0,51539607551,11,0,0,52230293431,9,0,1,3,52401961363,5,533233,0,52442236981,3,0,1,3,52444552003,10,0,0,52447317889,4,3,0,52459395843,4,0,0,52465484311,1,0,0,52466286463,9,0,0,52489990421,2,0,0,52533387871,3,0,1,11,52597587703,10,764249,0]) (.leaf 17 [52597620727,11,0,1,3,52639944193,9,0,0,52641554761,8,1707405482896941689,0,52672009561,3,0,0,52678622923,7,0,0,52807866367,8,0,1,18,52814272237,3,0,0,52872337477,5,0,0,52872461949,7,649187,0,52872740863,7,0,0,53460683771,6,0,0,53461683073,5,0,0,53466693533,8,0,0,53466693541,9,18314327,0,53467312547,5,0,0,53770428259,3,0,1,11,53878534147,5,0,1,19])) (.node ⟨55739625463,11,[],0⟩ (.leaf 18 [53881762517,5,0,1,12,53887992191,7,3697511,0,53888311723,3,0,0,53888314997,5,7582537,0,53888417719,18,1590544238376277,0,54035263729,5,0,1,19,54164321651,2,0,1,7,54264616901,6,0,1,7,54789071209,3,0,1,3,54792103141,9,0,1,11,54799001527,13,92899,0,54865689607,7,0,0,55230172873,8,0,1,27,55293074593,14,0,0,55297597951,7,163451,0,55474038023,2,0,0,55707361783,3,0,0,55739624923,4,0,0]) (.leaf 17 [55916886603,3,0,1,11,56327232151,1,0,0,56465755369,5,0,0,56488683949,6,7157113,1,11,56488686847,6,141901,0,56500071749,4,0,0,56533350817,2,0,0,56533561681,4,0,1,3,56636046163,14,3832405,0,56686863943,5,225987,0,56748604063,2,0,0,56752571513,3,0,0,56755747813,9,0,0,56803187243,3,0,0,56809147903,5,0,1,9,56888444611,6,121473363151,0,56926450547,7,0,0]))) (.node ⟨61785650089,11,[27],181268751897772429⟩ (.node ⟨58562510263,16,[],0⟩ (.leaf 18 [56933317757,1,0,0,56938011229,1,0,0,56949809023,6,0,0,56956511711,4,0,0,56956511743,8,5,1,11,58017909139,5,0,0,58021166531,1,0,0,58024146871,7,31,0,58024296257,3,0,0,58279802653,1,0,0,58279945879,10,456401,0,58309971319,4,0,0,58318594687,9,29545,0,58327227977,7,444408707,0,58327912427,4,0,0,58480720553,11,0,2,23,39,58556009881,5,0,0,58561969633,6,0,0]) (.leaf 17 [58770228367,14,0,1,34,58777348169,5,0,0,58780895891,2,0,0,58786900219,1,0,0,58889442217,5,0,1,19,59816903789,4,0,0,59843820977,2,0,0,59862795991,6,25977,0,59914937419,5,0,1,3,59920951903,2,0,0,60307566661,5,0,1,16,61302829079,2,5,0,61302908671,11,8221047,1,10,61303066007,2,0,0,61404273901,2,0,0,61438593023,7,76771,0,61777872187,6,778457,1,3])) (.node ⟨64651541089,11,[],0⟩ (.leaf 17 [61785761633,9,57409,0,61831558843,9,0,1,11,61895503379,1,0,0,62505230209,8,240247,0,62577763609,1,0,0,62982966199,6,0,0,62988942853,19,503663,0,62990655487,14,25435,0,62997217267,6,5318983,0,63073762993,4,0,0,64107003739,3,0,1,3,64107536443,2,0,0,64288887983,2,0,1,4,64441984631,5,0,0,64473860683,5,3,0,64479015359,2,0,0,64626559747,2,44903,0]) (.leaf 17 [64845089131,4,0,0,64845398503,1,0,0,64853191477,6,3,0,64939258021,3,0,0,64939753399,7,0,1,0,64952756383,5,0,0,64953253507,8,0,0,64966026829,7,0,0,64972566397,4,0,0,64986537667,11,240117,0,65359324993,7,0,0,65452693507,5,0,2,3,19,65452707937,4,0,1,3,65456193697,2,0,0,65459987497,1,0,0,65464179817,2,733899,0,65489881087,6,0,1,19]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab47 : GoodF := ⟨(.node ⟨82520647123,1,[],0⟩ (.node ⟨74708241793,1,[],0⟩ (.node ⟨70246997447,1,[],0⟩ (.node ⟨67406659097,3,[],0⟩ (.leaf 18 [65490255871,6,0,0,65497620481,6,0,0,65497733923,9,0,1,10,66640564331,5,0,1,7,66662142139,1,0,0,66668315261,8,26623,0,66871880501,3,0,0,67148837401,7,0,2,3,10,67164835627,3,29381,0,67165293173,4,0,1,4,67174611949,3,0,0,67177270981,1,0,1,0,67186698049,3,0,1,3,67187214949,6,0,0,67190123551,7,0,1,3,67381970581,3,0,1,8,67384015061,17,942577,0,67392941281,5,0,0]) (.leaf 17 [67406659391,5,4010723,0,68182084489,5,730191,0,68706353251,11,3877851,0,68710170691,7,29121,0,68718821377,13,0,1,35,68718952447,17,110659,0,69929917417,4,0,0,69930450943,10,0,0,69938288321,4,0,1,7,69938291797,3,0,0,69946563307,3,0,0,69947096707,1,0,0,69967574533,2,0,0,70052985497,5,0,0,70075872421,2,0,0,70117363321,4,0,0,70130204671,7,114301,0])) (.node ⟨70857912337,4,[],0⟩ (.leaf 18 [70255277213,4,0,1,15,70255439573,3,0,0,70255640543,2,0,0,70298917441,4,141293,0,70474075031,11,9595245,0,70480945783,14,242003,0,70480949983,11,0,1,10,70489155077,4,0,0,70497304867,4,0,1,3,70522798081,2,176599,0,70530876901,3,256197,1,10,70582796801,2,0,0,70587273583,13,0,0,70595182591,13,0,1,43,70601665013,4,0,0,70601670623,2,44117,0,70612546021,5,43585,0,70627650943,9,0,0]) (.leaf 17 [71669136337,11,3844591,0,72618406477,2,0,0,72690334397,4,0,0,72698798489,4,0,0,73275154241,1,0,0,73279466677,2,0,0,73965463321,9,0,0,73968636289,2,0,0,73972887889,2,0,0,74083291027,1,0,0,74086809661,7,876867,0,74087286673,7,0,0,74125269961,4,0,0,74542198681,4,3402619,0,74670667873,7,0,1,11,74700377533,1,0,0,74700938113,3,59735,0]))) (.node ⟨78920423107,6,[3],0⟩ (.node ⟨76642175203,5,[],5⟩ (.leaf 18 [74708293633,7,0,0,74708793343,14,0,0,74708795899,11,744356227,0,74708800279,13,0,0,74708800291,7,12149332159041,0,74708932993,8,0,0,75941399089,4,0,0,75941848483,3,900441,0,76019281729,13,63967,2,27,32,76028430731,4,0,0,76043490661,2,0,0,76217590559,2,0,0,76348782721,5,0,1,3,76355600407,5,0,1,3,76355600437,8,0,0,76421439867,4,0,1,3,76605498167,3,0,0,76641984353,6,0,0]) (.leaf 17 [77023182333,4,0,0,77042051077,6,0,0,77752301833,3,0,0,77752969081,6,631005,0,77765978611,1,0,1,3,77769513691,9,5579651,0,77770562137,7,0,0,78121657447,6,0,0,78209914021,9,201,1,0,78305147301,5,0,1,3,78340493937,5,26049,2,2,13,78372612163,4,0,0,78382479361,10,272323,0,78382534039,15,7909475,1,27,78543769567,2,0,0,78591447841,7,0,0,78736788607,7,111557,0])) (.node ⟨80410193719,6,[],0⟩ (.leaf 17 [78920761841,5,0,0,78921982717,3,0,0,78929852161,2,0,0,78930350021,3,0,0,79763887081,8,0,0,79773682591,4,0,1,3,79781989153,5,0,0,79783383359,6,0,0,79783393673,8,0,0,79783406219,6,0,0,79783406813,3,0,0,79931485861,3,0,0,80043938209,2,0,0,80187294977,2,0,0,80401717451,5,0,0,80401812481,1,0,0,80409740041,2,0,0]) (.leaf 17 [80410202479,6,3518791,1,19,80410637059,3,0,0,80411621323,3,0,0,80411622913,2,0,0,80441277313,4,3550657,0,80520138847,3,44483,0,80523451613,4,3761751,0,82114801861,8,11631177,1,3,82165131707,4,1011417,0,82181831191,4,0,0,82190142967,11,0,0,82198554551,2,0,0,82198610301,5,0,3,1,7,11,82230608569,4,0,0,82414246391,3,111741,0,82478593207,4,25973,0,82485679057,1,0,0])))) (.node ⟨98196651983,7,[7],0⟩ (.node ⟨90060084223,6,[],0⟩ (.node ⟨86725643779,1,[2],0⟩ (.leaf 18 [82574477473,8,0,0,82576184809,8,0,1,3,82761843739,8,839310070123654013,0,82802221057,7,0,1,18,82812329983,11,63457,0,82813932547,4,209993,0,82828952471,7,306913,1,22,82832407753,4,5,0,82841046521,4,0,0,82845238323,3,0,1,7,82845655583,9,3669873,0,82845892573,15,0,1,10,84324141341,2,0,0,84945854173,3,0,0,84988430729,3,0,0,85003175597,3,0,1,6,86604719791,6,0,1,0,86612150473,4,0,0]) (.leaf 17 [86940077113,1,0,0,87035271069,12,0,2,3,33,89167655713,2,0,0,89322948607,11,0,0,89356484227,11,0,0,89858792929,13,3,1,27,89863970017,3,0,0,89864446397,2,468675,0,89869607531,3,0,1,7,89874240403,3,0,0,90014945953,6,3,1,11,90025830061,1,0,1,1,90030103789,7,177273,0,90048972931,3,0,0,90059915263,7,0,1,11,90059923613,3,0,0,90059923651,1,0,0])) (.node ⟨94477656053,7,[23],3⟩ (.leaf 17 [93733784467,3,0,1,2,93733900291,7,4057987,0,93741805277,2,0,0,93750342587,1,3,0,93750367733,3,0,1,7,93750898477,1,0,0,93751082881,14,80121,1,27,93757845431,1,0,0,94111006553,2,0,0,94240929793,5,0,0,94241892079,3,0,0,94390301569,4,0,0,94446157613,10,26065,2,31,39,94466540449,8,41337,0,94471127173,10,0,0,94477205503,8,5,0,94477475873,5,0,0]) (.leaf 17 [94488534271,10,0,1,11,94496093787,6,76015,0,96962903377,2,0,0,96971917813,8,0,0,97026732031,5,0,0,97254017239,5,0,0,97428667603,2,0,0,97456866427,3,7,0,97461721891,3,58025603,0,97683047809,8,17439163180875,0,97718575393,5,0,0,97726144387,6,0,0,97726889983,9,421487,0,97735659011,7,471399,1,7,98027944051,4,440123994581,0,98045831641,6,195,0,98195836049,2,0,0]))) (.node ⟨102742950529,8,[11],374089⟩ (.node ⟨102256482431,4,[6],0⟩ (.leaf 18 [98213046809,4,0,0,99950020699,5,25583,1,11,100754259377,1,0,0,100765652311,5,279886110908521,0,101702512241,2,81249,0,101713400459,6,0,1,15,101722291513,4,0,0,101728666811,12,157273,0,101740062691,2,0,0,101740431647,1,0,0,101906913013,6,0,0,101927958577,4,0,0,101938900897,3,0,1,3,101940791419,4,0,0,102127076671,14,0,1,19,102177540097,6,0,1,19,102189303457,2,0,0,102189821653,8,0,0]) (.leaf 17 [102273100381,4,0,0,102273713537,2,0,0,102503320831,10,57896117751,0,102529240063,7,0,0,102541560137,2,0,0,102671269369,3,0,0,102680748031,7,65149,0,102680803327,7,3,0,102683608171,16,75167207,0,102683773891,7,0,0,102692424577,2,0,0,102693137143,5,0,1,11,102709305187,8,7497575,0,102724600411,1,92743,0,102730016707,4,0,0,102731128831,9,827975,0,102741573631,13,0,0])) (.node ⟨105283108699,8,[2,8],0⟩ (.leaf 17 [102743670751,14,588625,1,43,102743670781,11,12600609963973,1,27,103057326241,8,37,1,3,103058112511,10,0,1,10,103060029497,2,0,0,103062235169,4,0,0,103078297601,4,192893,0,103078920187,6,3,1,3,104246675047,3,0,0,104246736409,5,0,1,19,104791229203,5,0,0,104979304741,3,0,1,10,105054350911,1,0,0,105168002101,4,3,1,3,105209799151,3,62683,0,105228963529,2,0,0,105270319279,2,0,0]) (.leaf 17 [105357244513,5,0,1,10,105410537473,6,0,0,105616356991,6,0,0,105704415127,9,45921,0,105745017891,4,0,0,105745219581,6,1015763,0,105779903461,4,473079,0,105796804591,6,0,0,106910332661,3,0,0,106916000833,4,3,0,106921367531,2,0,1,7,106923384821,16,0,1,39,106934523113,2,5437525,0,107490172789,2,0,0,107756951551,10,310985,0,107763524983,8,0,1,10,107764992929,5,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab45 : GoodF := GoodF.join ⟨65490247681,5,[],64243⟩ tab46 tab47 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab41 : GoodF := GoodF.join ⟨39460894783,8,[],24683⟩ tab42 tab45 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab33 : GoodF := GoodF.join ⟨14640380281,5,[],0⟩ tab34 tab41 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab51 : GoodF := ⟨(.node ⟨140372308099,10,[27],0⟩ (.node ⟨125161759201,6,[],4058073⟩ (.node ⟨116047368163,3,[],0⟩ (.node ⟨113017414361,2,[],0⟩ (.leaf 18 [107776629943,5,0,0,107968842181,7,324717,0,107968943077,4,0,0,108529233791,9,0,0,108529430647,1,25539,0,109584728887,5,3,0,109597898533,7,0,0,110573414407,10,0,0,110594534329,4,0,0,110594672641,5,0,0,111130930011,3,522861,0,111397740193,1,0,0,111479736713,4,125291,0,111799057411,3,0,1,11,112432508053,3,0,1,11,112832627329,2,0,1,3,112976517379,4,175701,0,112977379201,6,0,1,0]) (.leaf 17 [113023087771,4,0,0,113067665461,2,0,0,113317802569,11,0,2,11,35,113318052193,7,0,0,113429957503,6,0,0,113480746693,1,0,0,113485741489,2,110795,0,113541506053,5,0,0,113542254421,10,6828094159205,0,113606229473,2,0,0,113852900477,7,146675,0,113866741021,1,0,0,113866953727,6,0,0,113889919249,1,0,0,113912171057,3,0,0,113913023477,3,19,0,116047028033,4,0,0])) (.node ⟨117165153403,8,[],0⟩ (.leaf 18 [116048071561,6,0,0,116267743777,2,0,0,116481751943,3,0,0,116548010881,5,797795,1,3,116635516421,6,0,0,116636409983,4,0,0,116649533417,5,0,1,7,116858632019,1,0,0,116962026521,10,3,0,117107693953,7,0,0,117122044801,3,0,0,117123789763,3,0,0,117124128103,6,43,0,117124553839,7,0,0,117124553911,11,92241865,1,0,117125021623,3,0,0,117153503011,2,11,0,117153723403,4,0,0]) (.leaf 17 [117561118817,1,0,0,117573793793,4,0,0,117779108477,10,0,1,15,119089545793,4,0,0,119672830353,5,273709824243,0,119978786209,3,0,0,120026267233,7,0,0,122605816727,4,0,0,123555744373,6,0,1,10,123571182331,4,749047,0,123791367419,5,0,0,124994160349,2,0,1,3,125003717833,2,0,0,125008701001,5,0,1,2,125009623681,5,0,1,16,125010460087,12,0,2,3,34,125010460291,5,190079,2,3,8]))) (.node ⟨134316416131,10,[24],0⟩ (.node ⟨129917185169,4,[15],0⟩ (.leaf 18 [125162356663,3,0,0,125958243109,7,3,1,8,125971723849,5,0,1,19,125978246179,3,5336507,0,125979234547,2,3,0,125993385961,6,193363,0,126111274411,3,0,0,126137356489,6,610084970689,0,128863905467,2,0,1,6,128864816069,3,0,0,128910509981,1,0,0,128947721381,3,0,0,128958030707,1,0,0,129224642047,5,0,0,129690735157,7,0,0,129812884619,5,0,0,129879506797,7,74851,1,3,129882719233,2,0,0]) (.leaf 17 [129972836701,5,0,0,129972844321,2,0,0,129973075207,6,0,1,19,130928392801,7,0,0,130928619649,10,0,0,130929393631,6,0,1,3,130980487171,2,0,0,130996127683,1,0,0,130996485247,8,0,2,3,18,130996502467,10,0,0,133324284151,2,63323,0,133325997793,6,0,0,133336386997,4,0,1,3,133641802613,6,4154719,0,133731479551,4,13,0,133760089731,3,3812425,0,134297674801,7,25422668523117,0])) (.node ⟨137421905953,9,[],0⟩ (.leaf 17 [134329591807,7,0,0,134354562967,4,0,0,134354567107,5,0,0,134380247101,6,31733,0,134450239663,2,0,0,134509493483,1,0,0,134767258901,1,0,0,134768030143,6,0,0,134784226247,2,729675,0,134784483317,6,76901,0,135043616597,1,0,0,136347525247,8,0,1,3,136348565503,8,0,0,136364134561,15,585305,1,35,137412739231,15,35267698263616625832571,3,3,19,58,137420996737,5,25435,0,137421389857,10,0,1,2]) (.leaf 17 [137422045183,11,256887,1,10,137437511683,10,0,1,11,137437872127,16,0,1,51,139847080171,3,0,0,139847259791,2,0,0,139859830633,6,0,1,11,139866498397,3,0,0,139891706881,5,0,2,10,19,139891722121,8,0,0,139893126857,7,0,0,139893413887,5,309225,0,139894192757,2,0,0,139894193287,2,0,0,139943560219,1,0,0,139959987511,5,193233,0,140168809451,4,31353,0,140260408961,3,0,0])))) (.node ⟨159563978179,4,[],0⟩ (.node ⟨152039909509,8,[],412244081859⟩ (.node ⟨147929278753,3,[],0⟩ (.leaf 18 [140484637093,2,0,0,140493927893,4,0,0,140597989381,2,28015,0,140626624479,3,0,0,140659067933,6,0,1,14,140936353687,13,0,1,3,140948769161,6,0,0,140961055567,10,0,1,19,140992157203,3,0,0,140994930049,1,0,0,140995723073,8,0,0,141036986371,4,0,0,141165413411,2,0,0,141189287987,7,0,1,6,141195970241,13,0,2,6,23,141245762821,4,0,1,11,141338933131,5,0,1,19,141359833801,1,0,0]) (.leaf 17 [148149260089,1,0,0,148250530651,1,0,1,3,149083857763,1,0,0,149095743001,4,0,0,149095743487,19,546057776663669963,0,149110563799,1,0,0,149399076163,3,0,0,149401866883,3,0,1,11,149416710103,6,0,0,149417584279,9,0,1,27,149417885623,3,146641,0,150679145809,1,0,1,3,150696501121,1,0,0,151865505803,1,0,0,151865595893,6,0,0,151882653331,2,0,0,152038444811,1,0,0])) (.node ⟨155541263593,5,[],0⟩ (.leaf 18 [152040104071,4,0,2,3,8,152360226043,3,811853,0,152697370531,1,0,0,152698726447,13,0,0,152861537291,1,0,0,153247871503,6,0,0,153262644793,3,0,1,10,153284610547,4,30681,0,153808111841,4,0,0,154046364663,3,0,0,154087270913,2,0,0,155504685571,2,0,0,155521542271,7,0,0,155521692439,6,359025,0,155523736831,1,0,0,155524923391,12,0,0,155533180927,7,0,0,155539472383,8,0,0]) (.leaf 17 [155541272737,1,0,0,155810186347,1,0,0,156665640529,2,0,0,156745971841,5,0,1,16,156749220769,6,0,0,156764809219,11,0,0,156765068191,8,0,0,156765857719,16,32333,1,59,156766306231,19,1546104963378015,1,0,157088333329,1,0,0,157177390081,2,3958779,0,157548421603,5,0,0,157572618961,3,0,0,157767026201,2,0,0,157842123223,4,0,0,157860999287,5,22932867,1,15,159549317869,3,0,0]))) (.node ⟨165690944897,3,[],0⟩ (.node ⟨164363489281,7,[],0⟩ (.leaf 18 [159634152421,2,1044559,0,159641694397,4,0,0,160398905729,1,0,0,160440057511,5,1915494801521,0,160660497467,1,0,0,160764426733,6,0,0,160784969623,9,0,1,27,160784973751,5,992473,0,160822786729,8,424031,1,8,161027927209,3,0,0,161067929089,2,0,0,161067938431,8,0,1,0,161627612161,2,0,0,164229598789,1,0,0,164229603721,14,0,1,24,164234054947,1,0,0,164310438587,4,0,1,4,164310665473,7,0,0]) (.leaf 17 [164370456247,10,0,0,164397004581,5,0,0,164397106633,5,3817201,0,164449580161,12,26995415,0,164828335589,1,0,0,164960843267,3,0,0,164973185003,3,0,0,165057376489,4,0,0,165078333361,2,0,0,165152369617,6,45399,0,165226645261,3,0,0,165493699771,2,0,0,165623153923,2,0,0,165627357283,1,0,0,165636536707,2,701003,0,165690475823,2,442213,0,165690518619,4,0,0])) (.node ⟨179726795923,2,[],0⟩ (.leaf 17 [165691415689,2,0,0,167161247839,3,602105,1,0,169909565507,3,0,1,7,169910861633,6,28661,0,169943798851,1,4057585,0,170006674633,12,25287,0,173209439581,5,3,1,0,173421404321,3,143219,0,174066146963,1,0,0,174066946633,1,0,0,178346786329,2,0,0,178690930781,1,0,0,178712968411,8,193995,0,178712970691,10,0,1,27,179706373219,4,0,0,179717445611,2,0,0,179718173459,4,0,0]) (.leaf 17 [179727597187,1,0,0,179739467731,6,0,0,179739557887,10,0,0,179749672619,3,0,0,179750225089,1,0,0,179750577941,2,3,0,180027193973,6,6127323,0,180051705733,1,0,0,180052557823,7,11681777,0,180097945973,4,0,0,180120157183,5,3,0,180120168437,16,3,3,7,15,63,187479008981,4,337511,0,187479009217,2,0,0,187501808257,8,42075,0,187514127257,2,0,0,187575311317,2,3,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab52 : GoodF := ⟨(.node ⟨232095415031,3,[],0⟩ (.node ⟨205487273983,19,[],0⟩ (.node ⟨196393054337,3,[],0⟩ (.node ⟨194559698129,1,[],0⟩ (.leaf 18 [188481859513,7,140403,0,188895096961,1,0,0,188914160111,3,0,0,188914412983,5,0,0,188933520019,3,42865,1,8,188943417443,1,0,0,188955219967,8,8289997,0,188961311083,8,0,2,11,27,188991651801,2,24819,1,3,188992192439,4,0,0,192697178083,2,0,0,193803196411,8,3,0,193878099229,4,42465,0,193925806267,2,0,0,193937420563,4,0,0,193944199487,1,0,0,194388060961,6,92137,1,11,194494770649,10,0,0]) (.leaf 17 [194604039431,3,0,0,194819869567,1,0,0,194855717249,2,0,0,194858731649,7,0,0,194927899069,4,0,0,195306289273,1,0,0,195327446521,6,0,0,195446363681,1,0,0,195470959133,10,96761,0,195470970593,3,44101,0,195471317831,4,0,0,195471318403,6,0,0,195580884533,4,0,0,195622367497,14,0,1,34,196050157543,10,9862895,0,196091507929,2,0,0,196391674631,2,0,0])) (.node ⟨205015433143,4,[],0⟩ (.leaf 18 [196394089663,8,0,1,27,196438781761,3,0,0,201252797677,4,0,0,201508135589,1,0,0,203426741863,1,0,0,203481551857,3,0,0,203481841663,10,42705,0,203814998389,1,65533,0,203856889339,1,0,0,203881388401,1,0,0,204342605827,2,0,0,204342616117,7,0,1,3,204378412003,2,0,0,204378431197,8,0,0,204505941889,3,0,0,204512958719,6,0,0,204542013857,2,0,0,204547555327,10,0,1,35]) (.leaf 17 [205083068513,9,0,1,14,205323893251,14,833115,1,43,205349054467,3,0,0,205349064727,4,0,0,205360561057,2,0,0,205367803903,18,0,0,205368203137,1,0,1,3,205368334111,7,0,1,19,205369497103,3,0,0,205385056207,4,0,0,205418662411,1,0,0,205421018689,5,5373409,0,205424144941,3,48879,0,205443005239,2,0,1,3,205461013249,2,0,0,205481530561,8,90825,0,205485705091,1,553701,0]))) (.node ⟨215503049989,2,[],0⟩ (.node ⟨210361025527,7,[2],0⟩ (.leaf 18 [206090278081,1,0,0,206099705857,8,0,0,206114652481,10,0,0,206116487167,8,520653,0,206119764041,4,0,0,206123172097,3,0,0,206123247881,10,3482733,0,206156853887,5,63861,0,206158430111,8,60113,0,209477656183,1,0,0,209581227649,2,0,1,2,209752405361,2,0,0,209757202903,1,0,0,209757206977,1,0,0,209795478427,2,0,0,209864545939,1,0,0,210121564489,4,0,0,210134753887,2,0,0]) (.leaf 17 [210388746721,3,0,1,3,210457165783,4,0,0,210458770633,4,3516291,0,210564987013,1,0,0,210566217397,10,26079,0,210566616553,3,0,0,211383031913,9,3244009,0,211408832513,6,0,1,7,211492529537,5,0,1,15,211525468571,4,0,1,7,211551174661,6,189413,1,19,211865694253,3,0,0,213843550849,2,0,0,213846769537,5,0,0,213846769663,4,0,0,213869620663,8,0,0,215087316049,1,0,0])) (.node ⟨221867742289,1,[],0⟩ (.leaf 17 [215514200693,2,0,1,7,215528827057,7,45437,0,215924436829,1,0,0,216526164289,6,0,0,217034586721,2,0,1,3,217058467637,5,0,0,217058879873,4,7616997,0,217071187601,1,0,0,219169353253,2,0,0,219194745271,8,59723,0,220920563713,17,0,2,27,43,221146828807,14,0,0,221173603489,13,0,2,16,27,221189134339,15,17415813523435,0,221190182809,5,0,0,221190815641,5,3318509,1,10,221318544281,4,0,0]) (.leaf 17 [222866656267,3,0,0,222931434053,8,0,0,222959459483,3,0,0,222959501251,3,0,0,224089901129,5,0,0,224976016357,2,0,0,225308927581,7,0,0,225954758039,9,15737969,1,31,226099293037,10,0,0,226100114431,6,0,0,226122850609,3,0,0,227008600549,6,32203,1,19,227008850443,3,0,0,227227166771,13,188649,0,227236573489,5,0,1,3,227732192501,6,0,0,227733906943,8,0,1,10])))) (.node ⟨261841495081,13,[],360072701465181403⟩ (.node ⟨245211632837,6,[7,15],0⟩ (.node ⟨234354122113,6,[],0⟩ (.leaf 18 [232096288111,5,0,0,232526799487,3,0,0,232535438563,2,0,0,232540330501,1,0,0,232981232903,1,0,0,233120544541,8,0,0,233120983093,2,0,0,233120989111,4,0,1,11,233274371017,2,0,0,233274378751,7,0,1,27,233895275071,16,1291331888839,2,0,56,233924053351,12,0,1,35,233924262569,9,3,1,31,234248256133,2,0,0,234248327041,5,0,1,3,234268733071,3,0,0,234269173783,6,0,0,234269179831,10,0,1,26]) (.leaf 17 [235081141019,4,0,0,235086015361,6,0,0,235109392603,1,0,0,235109464321,5,0,0,235147602117,2,0,1,2,235531860673,1,0,0,235558216763,6,0,0,235595234663,4,0,1,4,239053578661,4,0,1,3,239389083499,1,0,0,239667915811,1,0,1,3,239958430321,2,0,0,239960108137,6,0,1,3,240052930519,4,0,1,8,240054476113,9,96235,0,240935890231,2,0,1,0,241230607437,2,0,0])) (.node ⟨258447128983,7,[],0⟩ (.leaf 18 [245212242239,1,0,0,247111488131,8,0,0,247112549371,3,0,1,11,247582314661,1,0,0,250007434843,12,0,0,250020920173,8,0,0,250020920521,6,26977,0,250324713253,3,0,1,11,251962621129,9,128069,2,0,34,251987492863,6,0,0,251987607409,2,0,0,251987755009,4,0,0,251989589503,9,0,0,252247890229,2,0,0,257729568233,4,0,0,257729601551,2,0,0,257729632127,3,0,0,257863516693,2,0,0]) (.leaf 17 [259573197151,10,212933,1,8,259758987389,1,0,0,259759007101,2,0,0,259759013593,10,5826931,0,259794387319,9,0,2,11,27,259811975041,8,862075,1,3,259927293313,4,0,1,11,259944131749,4,0,0,259945660321,10,52629688705623,0,259946184577,7,0,0,259946184643,5,0,0,261437231233,7,42309,0,261438842689,15,42558584563287,0,261454135009,5,0,0,261455386111,12,77949,1,35,261456134143,12,0,1,27,261825523969,4,0,1,2]))) (.node ⟨279686057467,5,[2],0⟩ (.node ⟨269568966623,3,[7],0⟩ (.leaf 18 [261856989571,4,0,0,261858787327,7,0,0,261944983561,2,0,1,0,261959000131,8,3,1,19,261961015297,8,0,0,261991981057,4,74097,0,261992970493,9,0,0,261992970751,8,0,0,266545154983,1,0,0,266609310697,1,0,1,2,266660802847,3,0,1,3,266673260983,7,0,0,267430309817,1,0,0,267484658143,2,0,0,268632252353,4,0,0,268634328523,2,0,0,268708592407,4,0,0,268763266021,2,29403,0]) (.leaf 17 [269575293073,2,0,0,269575412641,3,0,0,272678404477,8,0,0,272695050367,7,5319415,0,272695050493,12,0,2,11,43,272729642881,11,8153967,1,27,272729643007,12,0,0,272730423169,13,97239,0,274825478461,7,0,0,274827034723,13,96330847,0,274841862403,11,0,0,274842181897,10,0,1,19,274842255427,8,0,0,274842255487,12,208865,0,274842517603,9,97513,0,274842779647,16,29177677,0,274842779713,7,0,0])) (.node ⟨281872707373,6,[],0⟩ (.leaf 17 [279695241281,1,0,0,279721270249,3,0,1,2,279721803649,10,930799,1,24,279736420423,2,0,0,279783446401,9,0,0,279787587871,1,0,0,279804426709,1,0,0,279886071991,4,0,0,279919708069,5,0,0,280337618891,3,0,0,280520818561,3,3301491,0,280833079297,1,0,0,280866820603,2,0,0,281020709719,3,1027041,0,281021752201,2,0,0,281319552893,5,0,1,7,281320357757,5,7745511,0]) (.leaf 17 [281872715743,12,4569161923,0,281888309887,10,600651,1,3,281889914881,9,0,0,281922182551,10,19,0,281955706369,2,128103,0,281956620161,4,0,0,281956620341,4,0,1,7,281985033601,6,11,1,3,281986190089,6,0,1,0,281989335811,2,0,0,281989591171,2,0,1,3,282123511807,7,0,0,282329008531,2,0,0,282418335221,4,145233,0,282545001727,7,0,1,2,283382380289,1,0,0,283397185843,2,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab50 : GoodF := GoodF.join ⟨187588650607,4,[],0⟩ tab51 tab52 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab54 : GoodF := ⟨(.node ⟨406960643977,5,[19],0⟩ (.node ⟨331045495483,1,[],0⟩ (.node ⟨312884641057,2,[],192077⟩ (.node ⟨298835201347,2,[],0⟩ (.leaf 18 [290498179201,1,0,1,3,290759049887,2,0,0,293049143427,1,0,0,293082179191,1,0,0,295861865857,2,0,0,295877387161,2,0,0,295877574169,2,0,0,296347236697,2,0,0,296347238647,4,0,1,2,296349146623,7,0,2,11,27,296501061229,1,172147,0,298166727049,2,0,0,298202122369,6,0,0,298204116919,11,0,2,11,34,298596029533,1,0,0,298682677543,6,6271857,0,298798864867,1,0,0,298834677121,1,0,0]) (.leaf 17 [301358291861,2,0,0,301394904437,4,0,1,7,303765873851,3,0,0,304076744609,4,0,0,304081666051,1,0,0,304119996241,5,0,0,304133609483,7,0,1,20,304136321023,12,0,0,305042288441,1,0,0,305218833769,3,48069,0,305395715617,3,0,1,2,311024097661,1,0,0,311043978241,3,0,0,311047464319,6,0,1,11,311080682257,9,0,1,35,311083138999,9,0,0,312884014693,1,0,0])) (.node ⟨321605375789,1,[],0⟩ (.leaf 18 [313441645441,8,0,1,27,313491794179,8,0,0,313493741641,4,0,0,313494331393,6,0,0,313496582281,10,63871,0,313498161247,9,25553,0,313532612461,13,25705,1,3,314447697841,2,0,0,315096842383,1,0,0,315721997957,6,28151,0,315721999807,5,0,0,315774860833,2,0,0,319057673161,3,0,0,319131493747,1,0,0,319132805783,1,0,0,319133574619,2,0,0,321535523713,2,0,0,321569027629,4,0,1,0]) (.leaf 17 [321606003151,5,469363,0,321644039537,1,0,0,321765145573,2,0,0,322090422649,2,0,0,322135876861,6,0,1,3,327722666443,2,0,0,327724146811,2,0,0,327724236727,2,0,0,328336854247,1,0,0,328620876557,8,7725271,1,31,328658881289,1,0,0,328793695599,5,0,0,328794636161,5,0,1,7,328897486081,11,0,0,328924135321,2,0,0,330302966401,3,0,0,330674343553,2,0,0]))) (.node ⟨377830211327,5,[],0⟩ (.node ⟨359500107331,2,[],0⟩ (.leaf 18 [331205294377,9,0,1,18,331246819919,3,3,0,331375181791,10,25695857142885,0,331382568841,3,0,1,0,337166847523,2,0,0,337294775371,3,0,0,339819130397,1,0,0,339875138761,1,0,0,339950639641,1,0,0,339953407707,2,0,0,339971358983,1,0,0,346877907121,2,0,0,348141084099,1,0,0,357381860891,4,0,1,7,357425959253,4,0,0,359413293173,2,3485517,0,359434719809,2,0,0,359478934133,9,0,0]) (.leaf 17 [359502183961,5,0,0,360051643787,5,0,0,360060814081,2,0,0,360104085379,14,0,2,11,43,360119730343,7,0,0,360120406031,7,619341,0,360240334421,4,0,0,374958554623,19,0,2,27,74,374967220981,1,28407,0,374970339283,5,0,0,374990723347,10,3,0,375004266367,9,700383,0,375020450659,5,0,1,2,375031381943,12,3,0,375150616543,7,0,1,26,376705957399,7,680795,0,377828410231,4,471377,0])) (.node ⟨389208080383,5,[],0⟩ (.leaf 17 [377886670981,3,0,0,377887391743,10,0,0,377906659691,1,0,0,377908011371,9,0,0,377910444031,6,0,1,3,377919712769,2,0,0,377954238463,17,80705,0,377983243523,2,0,0,377984384951,7,0,1,23,387609035689,4,0,1,3,387851615329,10,66557341685,1,3,388773963553,3,0,0,388774142881,11,6526116645841507,1,11,388798135507,1,0,0,388989540409,3,0,0,389034063307,3,0,0,389208078101,3,0,0]) (.leaf 17 [389719021921,3,0,0,389719425791,5,0,0,390732184993,4,0,0,390874481953,1,0,0,390880285441,5,1041375,0,390939599717,3,0,0,390942687041,2,0,0,391484091331,7,0,1,11,392041099903,11,112609,0,392109812977,2,0,0,392183452697,7,0,0,392785858947,5,26863,0,399913880257,6,0,0,402949248393,2,0,0,402991764491,2,0,1,7,403017037921,14,22278827,0,406913813617,6,0,0])))) (.node ⟨441843891487,7,[3],0⟩ (.node ⟨419028875231,2,[],0⟩ (.node ⟨410722217023,1,[],0⟩ (.leaf 18 [406962579427,3,6058069,0,406962715603,1,0,0,406963764049,10,0,0,407534264281,3,0,0,407763943297,6,0,1,19,408555640127,5,0,0,408683131267,3,0,0,408756965941,2,0,1,3,408979111873,3,867303,0,409025798653,2,0,0,409028270207,1,0,0,409092403683,1,0,0,409094464511,5,0,1,7,409094854529,4,0,0,410030866421,1,0,0,410168203073,14,0,4,4,14,31,47,410169376577,14,27509,0,410642837809,1,0,0]) (.leaf 17 [410732376217,3,0,0,410736558247,8,0,1,19,410737445827,1,0,0,410738229247,9,0,1,18,410772048769,2,0,0,410898363319,3,0,0,410921830531,6,0,2,3,10,410924515327,8,0,0,410971416577,3,0,0,412174249987,5,270963,0,412179769891,3,0,0,412231663777,3,0,0,412249747423,16,75603,1,59,412313616381,4,0,1,1,412315549697,5,0,0,416986947457,1,0,0,417629020087,8,24673,0])) (.node ⟨423679226891,1,[],0⟩ (.leaf 18 [419675166363,5,0,1,9,419678455699,5,327535,0,419680241537,3,0,0,419921048731,1,0,1,3,419921257297,1,0,0,420317918303,2,0,0,420722051053,8,0,0,420751759489,13,0,2,16,50,420753754009,1,0,0,420777362371,3,0,1,3,420915607681,9,0,0,420917540443,7,39810151,0,421133232283,6,3,0,422462930497,2,0,0,422514177109,3,0,1,0,422817673111,3,0,1,3,422979554057,5,26079,0,423187217317,1,0,0]) (.leaf 17 [427686489263,7,64839,0,429960691297,4,0,0,430725396739,3,0,0,431006678737,1,0,0,431008164781,7,241755,0,431028391303,2,0,0,431054708737,1,0,0,431059962373,3,0,0,431103922177,5,0,0,431107334143,8,0,0,434116928509,1,0,0,438336825127,7,982781,0,438338705683,6,0,0,438389399191,5,0,0,438907884463,1,0,0,441788876833,4,0,0,441841382161,6,0,0]))) (.node ⟨468717828613,5,[],0⟩ (.node ⟨464194371457,4,[2],0⟩ (.leaf 18 [442251017833,2,0,0,442267067521,6,25401998535540388059,0,442344583561,8,6011725,0,443473290451,4,80085,1,0,443476250677,1,0,0,443735391091,2,0,1,3,445704701089,2,0,0,445733309239,2,0,0,445918990973,5,0,1,12,451330777087,7,146143,1,18,451909471211,2,0,0,452143817197,6,0,0,452198154823,1,0,0,453167890033,5,195839,0,453277265281,4,470769,0,454424904709,7,0,1,11,455467859351,8,0,0,459693815599,1,0,0]) (.leaf 17 [466239566959,5,0,0,466241978149,12,0,1,43,466542494731,3,0,0,466618417149,4,0,0,466623373511,2,0,1,7,467790549953,2,0,0,467790550141,14,27483,0,467791665511,7,307669,1,11,467845750481,1,0,0,467845875967,7,713327,0,467848028737,8,0,1,3,467849437183,9,109049,0,468496512193,4,0,0,468499193191,7,0,0,468500074543,2,0,0,468500086711,1,0,0,468537019309,2,0,0])) (.node ⟨481871780389,2,[],0⟩ (.leaf 17 [468717830143,8,0,1,27,470218785133,2,0,0,470221027547,4,616553,0,470244344197,10,43485,1,2,470247931903,10,0,0,470295204573,6,42865,0,470297573157,4,0,0,470297573303,2,0,0,470298918693,4,0,0,476598407101,3,0,0,477955260383,2,0,0,478750567619,3,0,0,479519115511,5,0,0,479886073921,3,0,0,479920200691,1,25935,0,479949630403,4,0,0,480351150403,1,0,0]) (.leaf 17 [490423268759,4,0,0,490423269367,6,376175,0,491401084747,6,0,1,2,494486079041,7,0,1,7,494486127937,2,0,0,494652470743,6,688117,0,495356773271,2,3711967,0,500035099849,6,0,0,503863728769,3,30793,0,503913457153,7,0,0,503925242257,8,7906905,0,503971020547,3,0,0,503977737313,1,0,0,504460872547,2,0,0,504552313033,10,13939671,1,27,504553262209,11,101118470143,0,512975453111,1,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab55 : GoodF := ⟨(.node ⟨720163428339,3,[],0⟩ (.node ⟨597670402159,3,[],0⟩ (.node ⟨559506334249,4,[2],0⟩ (.node ⟨533328132973,2,[],0⟩ (.leaf 18 [517012417897,1,0,1,3,517267633489,1,0,0,519567565451,1,0,0,519588759031,2,0,0,519623950081,10,2044587077319,0,519626030977,1,0,0,519828905857,1,617853,0,519854709331,3,0,2,3,10,522844447207,5,0,0,522874584361,7,3714007295,0,522908138041,5,0,1,10,523588115209,2,0,0,523619037313,1,0,0,523713447937,2,0,0,523920990337,2,0,0,523983462403,12,0,0,523985940991,10,0,0,533154598027,1,205645,0]) (.leaf 17 [533345547797,8,0,0,533345547977,3,0,0,536633967139,2,0,0,536698458601,5,0,1,10,537262756993,2,0,0,537417180613,11,77763,0,537463233131,1,0,0,538035822329,3,0,0,539154830113,1,0,0,545356792573,7,0,0,545393221759,1,0,0,549650809627,5,5454831,0,549683986633,6,0,0,549684503041,1,0,0,549686607871,10,21739742459865,0,549687132289,10,13680515,1,3,559374782569,2,0,0])) (.node ⟨564767222261,9,[7],41411⟩ (.leaf 18 [559507668511,3,0,0,559576678721,8,0,0,561040032223,3,0,0,561766704769,2,0,0,561768299783,1,3,0,561975705481,6,0,0,562043498311,2,0,0,562045124597,4,26363,0,563745415171,4,0,0,563776619773,8,6273479,0,563792599631,3,0,0,563879624513,2,0,0,563971855891,1,0,0,563978133769,4,0,0,563978590207,7,0,0,563982761983,12,0,0,564661637263,1,0,0,564757151947,5,0,0]) (.leaf 17 [564786583289,11,0,0,564788199161,11,3587707,0,564836670431,2,3,0,564917766233,1,0,0,565090003453,10,0,1,10,566935683061,2,0,0,578840496769,3,0,0,586212110431,2,0,0,592666470691,12,980840185417,0,596337588961,2,0,0,596373989377,1,0,0,596378423911,5,0,0,596407395433,2,0,0,596408231647,9,0,1,19,596408517409,14,53980427395563788494585,2,19,27,596445668311,3,0,0,597261954049,5,0,0]))) (.node ⟨644173250113,4,[],0⟩ (.node ⟨622165091329,5,[],0⟩ (.leaf 18 [607536544969,2,0,0,608129798449,4,553305,0,608223820523,9,30823,0,608226852613,6,16345325,0,610794948661,3,0,0,610794954751,8,44757,0,612813172003,4,112869,0,613135874153,1,0,0,615236077793,2,795457,0,616259323723,3,0,0,622020193981,1,0,0,622089439969,4,385133,0,622098507007,9,0,0,622161364387,6,0,1,2,622161364441,8,0,0,622161522121,2,0,0,622161531319,5,27727,0,622161531391,10,31353,1,19]) (.leaf 17 [626509667857,11,5565415,0,626950389763,2,0,0,626986885339,2,0,0,626988081079,5,0,1,0,626993323393,4,0,0,627056097313,7,12222061,0,627065224921,16,22379213,1,35,630275742361,5,370631,0,630696599551,6,0,0,631068123233,1,0,0,631442814943,10,865751,0,631442836571,2,5584095,0,631442873591,1,0,0,631443995297,6,0,0,638265615581,1,0,0,638267260801,2,5338057,0,643291236121,3,0,1,8])) (.node ⟨662627736577,4,[],0⟩ (.leaf 17 [644271753721,6,0,0,647707614451,2,59129,0,647783864387,1,0,0,655234234741,1,0,0,655234620427,2,0,1,3,656673708367,2,0,0,657046513129,2,0,0,657317919169,6,0,0,657587286677,1,0,0,657589272449,7,0,0,657718075723,1,0,0,657844868449,1,161117,0,657847010011,1,0,0,660475252933,4,474979,0,660596184553,1,0,0,662493472631,7,30711,0,662548990531,3,0,1,0]) (.leaf 17 [662643705929,2,0,0,662654212919,3,0,0,662685835313,3,0,0,662761902469,1,0,0,662767140583,7,287951,0,674333615017,1,0,0,674376544223,1,0,0,674594081467,1,0,0,675824523253,2,0,0,679901279179,2,0,0,692812628189,2,0,0,692897210357,3,0,0,713385106247,2,0,0,714495451897,2,0,1,3,714850577281,2,0,0,719002997017,1,0,0,720121284739,2,0,0])))) (.node ⟨824497406209,14,[],229497660225⟩ (.node ⟨813827239123,7,[],16082021⟩ (.node ⟨755908274167,8,[],0⟩ (.leaf 18 [720239460613,8,0,0,720473825291,2,0,1,6,720475073153,3,0,0,720480673747,8,0,0,749753251697,2,7,0,750051807433,5,0,0,750052131839,1,0,0,750062309753,2,0,0,750062763209,2,0,0,751887473903,1,0,0,755657203711,9,1339931304563,0,755661099503,1,0,0,755661143927,1,0,0,755772621199,10,64727,0,755773653391,1,0,0,755816071873,3,0,0,755819782411,3,0,0,755820887551,7,25589,0]) (.leaf 17 [755908476917,4,0,0,755968769683,5,0,0,775453839361,2,0,0,775608696781,3,7569093,0,775677756617,2,0,0,775703230531,1,0,0,777979082977,2,0,1,2,779435925123,3,26061,0,779693775001,8,76901,0,781310162209,2,0,0,781812883081,2,64993,0,784194436957,6,24703,0,784207824409,7,0,0,785570968713,1,0,0,785849497859,8,0,1,31,799700975713,2,0,0,805978011143,1,0,0])) (.node ⟨821320783363,2,[],0⟩ (.leaf 18 [813829335889,10,0,0,813921156883,4,0,1,11,813923428919,3,0,0,813929856833,8,0,0,815423668489,2,0,1,3,815523725311,5,0,0,817520180863,16,0,0,817921831387,4,0,1,3,818051859067,2,0,0,818071234657,4,0,0,818188798849,1,291573,0,818188928863,8,0,1,11,818188928897,2,0,0,818188929021,5,0,1,3,818191269507,2,0,2,1,7,819910437517,4,0,0,820182287291,4,0,0,820332299263,6,0,0]) (.leaf 17 [821379317761,3,0,0,821444594689,1,0,0,821470060057,1,0,0,821474108233,9,0,1,26,821543314051,2,0,0,821845633057,4,0,0,821848760353,5,321479,0,821938705057,2,0,0,821943081517,1,0,1,2,822483883649,3,0,0,822486236801,3,0,0,824314959877,4,0,0,824393614147,6,18347487,1,2,824398848001,1,0,0,824459437357,4,0,0,824462541283,1,0,0,824464900087,7,0,0]))) (.node ⟨891662396413,2,[],0⟩ (.node ⟨862015927813,10,[],0⟩ (.leaf 18 [824624939027,1,0,0,824633720831,5,305479,0,838324878211,2,0,0,839028294889,2,0,0,839071549573,1,0,0,839164331671,1,0,0,839460585209,2,0,0,839843056693,3,324447,0,841444102111,6,0,0,841491679591,4,58733,0,842266463743,4,10283897,0,845955100803,1,0,0,846232779803,1,0,0,847460968033,2,0,0,855282659891,2,0,0,855476183507,3,0,0,859338231917,2,0,0,860183579041,1,0,0]) (.leaf 17 [862105882657,2,0,0,862120241329,4,0,0,862207874429,1,0,0,863750742703,2,0,0,866104674677,3,0,0,876785176543,21,15482981736817,0,876785696767,7,0,1,3,883576068163,5,0,0,883682541289,10,0,3,3,8,35,883687311361,8,388075,0,883687782973,9,0,1,11,884689391233,1,5,0,884866546621,1,0,1,3,889193461489,1,0,0,891262688233,1,0,0,891263378959,1,0,0,891657884647,2,3,0])) (.node ⟨928388733751,1,[],0⟩ (.leaf 17 [892244839553,1,0,0,894392434717,1,0,0,899261359081,1,0,0,899261888407,10,291271,0,906542320969,2,0,0,906542419729,5,258419,1,0,906542732041,4,0,0,908338032899,4,0,0,908852722861,11,0,1,35,908901989953,3,0,0,908908569157,1,0,0,910823218007,1,0,0,910935629813,4,0,0,928271872751,2,0,0,928376224073,4,0,0,928381660051,1,0,0,928386351031,9,80475,1,27]) (.leaf 17 [932368794199,1,0,1,3,933091273721,1,0,0,933148239871,5,0,0,935579313247,13,29777,1,34,935581100287,6,0,0,935582728897,3,0,0,935583330977,1,0,0,935691500771,2,0,0,935695165123,4,62949,0,935697105857,2,0,0,936983456641,4,0,0,936990168601,5,0,1,16,937435351969,6,45139,0,937876192081,1,0,0,940344089473,4,74357,0,940444736311,16,601703,1,51,940488688393,6,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab53 : GoodF := GoodF.join ⟨516895110769,5,[11],0⟩ tab54 tab55 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab49 : GoodF := GoodF.join ⟨289246410101,4,[],0⟩ tab50 tab53 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab58 : GoodF := ⟨(.node ⟨1440409129633,2,[],0⟩ (.node ⟨1172338196717,1,[],0⟩ (.node ⟨1047841972483,8,[],948093⟩ (.node ⟨1009103663707,4,[],63323⟩ (.leaf 18 [959827349863,3,0,0,960710131699,1,0,0,964552208821,3,0,0,964922430551,6,0,0,965235172379,1,0,0,982923570373,2,0,0,988447840543,8,16692047,0,988564744577,7,0,0,988972157891,5,0,0,1000075345921,5,0,0,1000075346047,12,6333435,0,1001244833683,3,0,0,1001295989149,1,3499763,0,1007773789969,1,0,0,1007828577079,5,3173319,0,1007949954943,7,0,0,1007956377457,2,752607,0,1008982406473,9,0,0]) (.leaf 17 [1029488146231,1,0,0,1030181126197,4,0,0,1034024834971,1,3912573,0,1034024835721,6,0,1,19,1036655993881,1,0,0,1038292788607,4,0,0,1045688893927,4,9892425,0,1045749433633,2,0,0,1045754908801,4,0,1,3,1045821543961,5,0,0,1045824536089,7,7,0,1047174148483,9,0,1,26,1047422714017,7,7481425,0,1047427140457,9,29157,1,18,1047746551297,2,0,0,1047778017667,3,0,0,1047840497923,8,0,1,26])) (.node ⟨1099503239167,16,[],0⟩ (.leaf 18 [1066309195927,4,0,0,1066691095943,4,0,0,1067294052341,2,0,0,1071853060801,15,31,1,16,1074311763661,13,57575,2,3,19,1075090238273,2,0,0,1075697942041,1,0,0,1075943057909,3,0,0,1076075953913,1,0,0,1090785403261,7,41159,0,1090787483521,4,0,0,1099301897731,1,0,0,1099364566081,7,0,0,1099373216131,3,0,1,0,1099373740291,5,0,0,1099374264577,9,3,0,1099376361463,7,0,1,11,1099500093463,13,0,0]) (.leaf 17 [1118682340609,7,6025045,1,2,1119015334921,5,15624711579253,0,1121344926337,1,680517,0,1123534457351,1,0,0,1123947069793,1,0,0,1125142994813,3,0,1,4,1127553239551,10,7446859,0,1128493743493,1,0,0,1129394945131,6,173665,0,1129519689881,9,0,0,1129802357057,5,0,0,1130172455819,1,0,0,1130176096579,1,0,0,1130180009983,12,0,1,43,1130180377093,4,0,0,1157147593369,1,0,0,1161867404773,1,0,0]))) (.node ⟨1262887999231,9,[11,27],387⟩ (.node ⟨1232517670987,2,[],0⟩ (.leaf 18 [1192667209141,2,0,0,1192670320873,2,0,0,1192813653307,3,0,0,1194727297081,1,3357159,0,1195334940673,1,0,0,1195340665399,16,11727319,1,3,1195342935991,6,0,0,1205424837241,15,0,1,11,1216306965253,6,0,0,1216534306861,1,0,1,3,1221577337209,12,106957,0,1223036513911,3,0,0,1226022616957,1,0,0,1226276884193,6,5336973,0,1226277103843,1,0,0,1226860690663,1,0,0,1230313761961,2,0,0,1230498611201,3,0,0]) (.leaf 17 [1232518521089,1,0,0,1232698167457,1,0,0,1244172338041,1,0,0,1244178877783,2,0,0,1244195827453,2,0,0,1244199383071,11,768073,1,43,1244313331561,6,81787,0,1251278326699,4,0,0,1252887060261,3,0,0,1253019335587,4,0,0,1254122061823,10,0,0,1254128058367,9,0,0,1260387372001,11,827637,0,1261162231111,4,27231,0,1262752621329,2,0,0,1262878183379,2,0,0,1262885609591,6,0,0])) (.node ⟨1324455702019,2,[],0⟩ (.leaf 17 [1262958606493,1,0,0,1276511965513,9,0,0,1276530844657,4,878189,0,1286142128023,2,0,0,1286558083201,1,0,0,1286563240759,7,0,0,1286582291731,3,0,0,1286582293831,5,3334473,0,1286824902283,6,3,1,10,1288973612461,1,0,1,3,1295652478721,3,0,0,1314485315593,2,0,0,1315168197573,2,0,1,7,1315176079361,4,0,1,7,1320569688961,4,0,0,1321968446593,8,24362189,0,1323949490203,4,141011,0]) (.leaf 17 [1324984182811,13,0,1,3,1324987170817,3,0,0,1324993619351,2,0,0,1324997410199,6,0,0,1325251409953,1,0,0,1325262129313,3,0,0,1325523251207,2,0,0,1325524146483,2,0,0,1325531809793,5,0,0,1325534281471,7,17868761,1,3,1349193979979,1,0,0,1349577421111,2,58473,0,1351519927831,3,778945,0,1374958399993,10,260161,0,1385794419913,3,0,0,1437650457349,1,8184647,0,1437738863653,4,5,0])))) (.node ⟨1724208476227,1,[],0⟩ (.node ⟨1627847294273,7,[],0⟩ (.node ⟨1550443312697,2,[7],0⟩ (.leaf 18 [1440478921591,5,409083,0,1440563515549,1,0,0,1440911236741,1,0,0,1498748758783,1,0,0,1499740833317,3,229,0,1499828236321,3,1271249562465,0,1507761595849,3,0,1,0,1507962106753,3,190061,0,1511313235847,1,0,0,1511313641143,4,0,0,1511540131541,11,0,0,1511635288427,3,0,0,1511690488663,6,0,0,1511691456439,3,3635709,0,1511812628513,5,0,0,1511816593397,3,0,1,7,1511923776721,2,0,0,1511937540023,1,0,0]) (.leaf 17 [1555103826613,1,0,0,1555204406809,3,0,0,1555949261857,1,0,0,1556145157579,1,0,0,1556148125569,10,0,1,3,1556547240643,3,0,0,1559423189377,4,0,0,1562636296993,3,0,0,1562763178903,1,0,0,1563630239257,1,0,0,1567061180033,2,0,0,1568314220833,1,0,0,1597238185121,1,0,0,1599389207651,1,0,0,1611955488967,2,684363,0,1627842712081,2,0,0,1627846857647,5,0,0])) (.node ⟨1643564128417,5,[],110565⟩ (.leaf 18 [1631009988703,1,0,0,1631822227967,2,0,0,1632121126529,3,0,0,1634230379783,3,0,0,1634235055367,3,45635,0,1635027757057,5,31845,0,1635040231423,11,0,0,1635750047137,1,5452521,0,1635915439999,5,0,0,1636115160961,6,0,0,1636116185089,6,92669,0,1640053178357,1,0,0,1640672812291,8,255357,0,1642750010953,5,0,0,1642879434241,5,12951750142429,0,1642891968511,11,58169571035,0,1642939199641,1,32755,0,1642959192031,8,0,1,3]) (.leaf 17 [1643685520891,2,0,0,1643852195497,3,0,0,1643885748133,1,0,0,1643895072769,3,0,1,2,1648726156003,1,0,0,1648795091329,2,0,0,1648948283753,1,0,0,1648993239811,5,419579,0,1649062437313,3,0,0,1676115369853,1,0,0,1683663428809,4,3274051,0,1683669750271,9,9741897,1,16,1684529751529,9,0,1,34,1690069630189,1,0,0,1691648067937,3,0,0,1710774157301,2,0,1,6,1724031648049,1,0,0]))) (.node ⟨1866484093323,2,[],0⟩ (.node ⟨1782818863627,4,[],0⟩ (.leaf 18 [1724238838291,1,0,0,1724424434909,5,615235,0,1724425555969,1,0,0,1724429324287,12,0,0,1724429368541,5,0,0,1727712304753,2,0,0,1733032637633,1,0,0,1753347299689,7,0,0,1753356294271,4,0,0,1753357334401,2,0,0,1753567944343,3,0,0,1753571393533,14,0,1,43,1767160563841,3,0,0,1767365082577,16,1465613591643,1,35,1767372937219,6,0,0,1767373984969,6,0,0,1767379041481,11,44025,0,1782525376393,3,391761,0]) (.leaf 17 [1783668015043,2,0,0,1788547877323,1,0,0,1807637752727,6,0,0,1808576985601,3,0,0,1812453742483,3,0,0,1812681932401,8,0,0,1812685389001,4,0,0,1816673899969,1,0,0,1816676065787,1,0,0,1817706619009,2,0,0,1822226221573,3,24903,0,1856738285687,4,0,1,12,1856769147007,6,0,2,3,19,1856777467429,3,0,1,0,1861638111743,1,0,0,1866182559601,4,0,1,3,1866484093161,2,0,0])) (.node ⟨1977944316163,5,[],0⟩ (.leaf 17 [1866493493971,1,523357,0,1871166662263,4,161367,0,1874857016443,1,0,0,1880988139909,9,7,1,11,1881190293139,8,605925,0,1884228696037,1,0,0,1884462150371,8,91733,0,1884465735631,6,0,1,8,1911820892029,1,0,0,1914034502221,3,0,0,1917278075593,2,0,0,1917359107177,3,0,0,1919544357943,4,0,0,1962425987383,3,0,0,1976770105409,1,0,0,1977138916679,1,0,0,1977875406889,7,0,1,19]) (.leaf 17 [1977944316737,3,0,0,1981411166881,2,0,0,1999952125183,7,255681,0,1999953302401,3,0,1,11,2000059477921,1,46577,0,2000152050607,1,0,0,2000152110559,1,0,0,2000153991937,6,0,0,2000166183991,6,0,2,11,19,2015895977731,1,0,0,2015900799193,1,0,0,2017964812873,12,24819,0,2018341226569,3,26215,0,2059007041921,2,0,0,2071022173049,9,0,0,2073300454643,2,4095857,0,2074928002663,1,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab59 : GoodF := ⟨(.node ⟨3448431158051,1,[],0⟩ (.node ⟨2629271677057,5,[],0⟩ (.node ⟨2255377456207,7,[18],0⟩ (.node ⟨2149045040353,1,[],0⟩ (.leaf 18 [2076585577207,8,0,1,2,2079312648961,2,0,0,2079565267201,10,28133,1,35,2079569217409,2,0,0,2091258486913,2,0,0,2091507822979,9,0,0,2094853752193,8,0,0,2094865778689,3,0,0,2095556018953,4,0,0,2095679930401,4,46429,0,2095927656451,2,0,1,3,2132253283999,1,0,0,2138268670571,3,0,0,2138406053941,4,0,1,10,2140161435569,1,0,0,2148601911731,3,0,0,2148624914209,1,0,0,2148757326361,1,0,1,3]) (.leaf 17 [2149046752009,3,0,0,2149672793221,2,0,0,2149850545729,1,76903,0,2149852916941,2,0,1,3,2151389729863,1,0,0,2181437637751,3,0,0,2198724937891,3,0,0,2198745383689,4,0,0,2199001759777,12,0,1,35,2199002152993,5,0,0,2199006445567,10,25285,0,2237364681217,6,0,0,2237756823817,2,0,0,2238267555841,3,0,0,2239368055291,3,0,0,2250555375619,3,0,0,2255180529047,2,0,0])) (.node ⟨2465343283717,4,[],0⟩ (.leaf 18 [2255394701311,13,25146137450957256815,0,2255484883297,2,3678969,0,2256998855653,3,0,0,2257005312997,3,0,0,2259045842933,5,41467,0,2259068889043,9,0,0,2260360013813,12,1026769,0,2313971280797,2,391761,0,2344444817537,2,0,0,2344942910293,3,176979,0,2366868693793,3,0,0,2385527345767,3,0,0,2385632926519,7,44001,0,2389456734409,1,0,0,2389460836351,17,0,1,24,2390685855703,3,0,1,10,2430126200843,2,0,0,2433080477729,8,0,0]) (.leaf 17 [2488665047551,11,0,2,19,35,2506038671809,5,196577,0,2507686305793,10,0,0,2508239190049,5,0,1,0,2508253724671,8,631105,0,2512592610841,2,0,0,2525505246773,2,0,0,2526383405879,1,0,0,2552461385161,3,0,1,10,2554146454501,2,16263629,0,2572552216831,9,0,1,3,2572848025781,12,0,2,6,23,2572852063819,1,23,0,2573133609313,3,0,0,2573152317751,1,0,0,2591567901193,4,0,0,2629270971953,1,0,0]))) (.node ⟨3112296251011,1,[],92279⟩ (.node ⟨2880957798287,1,[],0⟩ (.leaf 18 [2629291736471,1,0,0,2629815830401,7,32976097,1,19,2630336395019,5,0,0,2630357090177,5,0,0,2631380398081,11,11,0,2636538716887,4,0,0,2643926359969,2,0,0,2644097940607,10,0,1,19,2649660964897,4,0,0,2649671065633,1,0,0,2649968365621,6,0,0,2650298343269,1,0,0,2650526112769,1,881355,0,2651068562941,17,26585,0,2697782220401,1,0,0,2719627259187,3,0,0,2858451063557,1,0,0,2875809543563,4,57929,0]) (.leaf 17 [2881922694991,7,0,0,2999668440961,3,0,1,10,3000028409857,2,0,0,3000034654859,1,0,0,3000034655551,7,0,0,3022626471077,1,0,0,3022644577559,2,0,0,3023260486433,1,0,0,3023267693633,5,0,0,3023270576117,2,0,1,4,3023270576843,2,0,0,3023281586881,4,0,0,3023357631139,1,12448711,0,3023875078951,3,515845251,0,3100860818651,5,0,0,3103099196401,2,0,0,3110408813131,2,0,0])) (.node ⟨3272687558851,11,[],25811⟩ (.leaf 17 [3113280102923,2,0,0,3125260143169,5,336509,0,3125926731713,2,0,0,3127236618853,4,0,0,3127541106497,6,0,0,3142268142051,2,0,0,3142300665857,2,0,0,3198778415171,2,3584375,0,3219803290997,2,0,0,3220190239769,1,0,0,3255317343937,3,179189,0,3255700676251,5,0,0,3259281742663,3,0,0,3260648052097,1,0,0,3262111546249,1,0,0,3270055721437,3,0,0,3272089872241,1,0,1,3]) (.leaf 17 [3272755715461,8,0,0,3279892238641,2,0,0,3285283101049,2,0,0,3285918384061,14,0,1,10,3287371040251,1,0,0,3287705141761,5,0,0,3287774220961,1,0,1,3,3287787010051,1,0,0,3287788057093,3,0,0,3287797463557,3,0,0,3341032159873,1,0,0,3342526055809,2,0,0,3365774707969,5,0,0,3366924473989,7,0,1,27,3389850222817,1,0,1,3,3420919730029,3,0,0,3421914528989,4,0,0])))) (.node ⟨4511863142347,4,[],9527631⟩ (.node ⟨4031801597563,1,[],0⟩ (.node ⟨3729925149421,1,[],0⟩ (.leaf 18 [3448433397889,3,0,0,3448847822851,5,94569,0,3448858737071,5,0,1,7,3507115089007,5,0,1,18,3507142786249,5,97477,0,3534730168447,6,0,1,2,3567323953733,5,3730515,0,3597047465911,6,0,1,11,3610700152009,3,8619203836513,0,3613077806977,2,0,1,3,3614829642127,1,0,0,3625360407379,2,0,0,3643258238147,5,650305,0,3644473903787,1,0,0,3644481072311,1,0,0,3644760816841,3,0,0,3720428763763,1,0,0,3729891592321,1,0,0]) (.leaf 17 [3742761921121,5,28411,0,3747962323321,8,0,0,3748000656823,9,193607,0,3762391351223,5,0,0,3768924301697,1,0,0,3768931459613,2,0,0,3845539473379,1,0,0,3854974244791,1,0,0,3923355485251,7,5403537,0,3923385766897,1,0,1,2,3954257918449,5,0,0,3961323756791,4,0,0,4000280797969,1,0,0,4000334636983,6,0,0,4000334741503,5,29127367,0,4031335504681,4,158329,1,10,4031768044219,6,59977,0])) (.node ⟨4397207525377,3,[],0⟩ (.leaf 18 [4036394445289,6,192213,0,4036713248767,9,30025,0,4134649351387,5,5,1,2,4135188532933,6,0,0,4153171154413,9,0,1,27,4156132324597,2,0,0,4159138406497,4,0,0,4183027597183,9,0,0,4189727561731,8,8105281,0,4189728608353,9,0,1,27,4189740595297,11,617301,1,19,4191359598691,1,407895,0,4191375827011,5,3172569,1,0,4191879624703,8,81919,0,4278884948881,7,0,1,19,4298054034923,1,0,0,4363119767647,2,0,0,4363147845631,6,0,1,16]) (.leaf 17 [4397207655391,11,9940579,0,4397470847137,5,0,0,4397484213313,5,404433,0,4397999325283,2,0,0,4475112332983,2,0,0,4476539090719,2,0,0,4476547628929,4,0,0,4476580059649,2,0,0,4478744919013,1,0,0,4483870880539,2,0,0,4484829653167,1,0,0,4496360990773,3,0,0,4500567736579,2,0,0,4510753773943,4,0,0,4510754856961,1,0,0,4511837492641,1,0,0,4511850233803,4,0,0]))) (.node ⟨5302121956553,3,[],0⟩ (.node ⟨5016483528631,11,[],0⟩ (.leaf 18 [4520120539141,1,0,0,4628269354379,4,29228777,0,4630071684491,1,0,0,4733789855257,2,0,1,2,4741587506011,1,0,0,4770476836327,1,0,0,4770700603087,1,0,0,4770757624609,1,0,0,4771050141493,3,0,0,4778105258761,9,202809337921,0,4778411397763,3,0,0,4781340211201,4,0,0,4921821830473,1,0,0,5015066460163,5,0,0,5015569551361,3,0,0,5015895074521,8,5301095,0,5016448629001,3,0,0,5016483397633,1,0,0]) (.leaf 17 [5029657613941,1,0,0,5041549490473,7,0,0,5051552128963,5,0,0,5106131472961,2,0,1,3,5145084598273,5,0,1,11,5146304635637,4,12317303,0,5152870971559,7,0,1,8,5258541943289,4,0,0,5260714180481,3,0,0,5262734006401,1,0,0,5284872744961,1,16409189,0,5287873839103,11,0,1,26,5299947785983,5,0,0,5299979010049,1,0,0,5301035972641,2,0,1,3,5301047170051,1,0,0,5301258981797,1,0,0])) (.node ⟨6047750157829,2,[],0⟩ (.leaf 17 [5302137124351,6,0,1,10,5405411932217,2,0,0,5437167611761,2,0,0,5439210235801,1,0,0,5549407566217,7,0,1,19,5760814700161,4,0,1,0,5992577466503,2,0,0,5999852245943,1,0,0,6015444042557,1,0,0,6045300088759,4,0,1,2,6045977378141,5,0,1,7,6046523852963,1,0,0,6046552686581,5,0,1,7,6046557407299,2,0,0,6046575747073,5,0,0,6047250382981,2,0,1,3,6047729712337,2,60627,0]) (.leaf 17 [6153294251761,4,0,0,6255082170401,4,0,0,6508960989799,1,0,0,6511409271313,2,0,0,6524223093253,1,0,0,6524223094657,3,76791,0,6544414872409,2,0,0,6545530158977,1,0,0,6595939934497,1,0,0,6596238248213,2,0,0,6597005279331,1,0,0,6685477454647,1,0,0,6706599028609,1,0,0,6714793330841,4,0,0,6734675005441,1,0,1,3,6766592473441,1,0,0,6767665787033,1,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab57 : GoodF := GoodF.join ⟨2075308064281,4,[],0⟩ tab58 tab59 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab61 : GoodF := ⟨(.node ⟨14470268072917,4,[],0⟩ (.node ⟨10031809298359,5,[],18473347⟩ (.node ⟨8366055225343,10,[],0⟩ (.node ⟨7426192677203,4,[14],0⟩ (.leaf 18 [6896868891869,1,0,0,6896979270529,3,0,0,6897717474131,3,60633,0,7014230177191,4,0,0,7014232058569,7,0,1,3,7068208220581,6,0,1,11,7068632967589,1,0,0,7068646448329,3,28153,0,7069456353313,7,0,0,7069460330311,11,0,2,0,26,7069502263783,9,0,0,7076698522111,11,64270317,0,7076776304641,8,0,0,7077515116681,8,260959,0,7077555311647,11,204883,0,7155064906933,2,0,0,7249413908041,4,20559303,0,7288240793923,2,0,0]) (.leaf 17 [7426295948161,3,0,0,7459857419221,2,0,0,7495903396483,1,0,0,7497959037853,1,0,0,7523963036033,1,0,0,7678723444801,3,0,0,7846732660979,1,0,0,7852607973061,1,0,0,7922634066743,2,5419099,0,7999813246153,6,0,0,8063538120193,4,7693635,0,8071859251711,1,0,0,8072829296473,7,0,0,8073426290689,7,0,0,8272199587537,4,5,0,8312229240821,4,0,0,8365995453481,9,57998969,0])) (.node ⟨8991611379061,1,[],0⟩ (.leaf 18 [8377946816521,1,0,0,8379381462409,4,0,1,3,8382703206601,1,0,0,8383710199747,4,0,0,8598674952823,7,0,0,8598692294551,3,0,0,8641238525951,6,0,1,7,8725706862877,1,0,0,8727290314879,6,0,0,8727304620031,14,41575125,2,35,43,8727306960769,2,0,0,8794916266537,4,8027857,0,8794937500003,4,0,0,8794949812513,4,0,0,8794951649443,10,0,0,8796067856383,15,111169,0,8951080114441,2,0,1,3,8953228425163,4,0,0]) (.leaf 17 [9021552990103,5,0,0,9021578801047,7,0,0,9023658208099,4,0,0,9036542095423,8,0,0,9483009159241,2,0,0,9488016754561,2,0,0,9557807214721,5,37565151,0,9562661435521,4,0,0,9562744680091,4,0,0,9719336749793,1,0,0,9720507954179,4,0,0,9730468061311,7,0,1,19,9731657682049,6,141009,0,9953595097087,6,127317,1,19,9954581822953,6,0,0,9954660190207,10,0,0,10030668727423,2,0,0]))) (.node ⟨12509041913569,1,[],0⟩ (.node ⟨10878509045801,2,[],0⟩ (.leaf 18 [10031890623649,4,0,0,10032938352859,2,0,0,10032964356991,7,0,1,24,10032964665271,7,0,1,26,10091068603501,1,0,0,10103103993847,10,0,0,10212243468169,4,0,0,10291392103157,2,0,0,10296406004953,2,0,0,10510754154853,1,0,0,10517165907841,3,293108497747,0,10521398259041,2,0,0,10591516293583,1,0,0,10593536830651,1,0,0,10602061834339,2,0,0,10602541554889,3,0,0,10602548191561,1,0,0,10604242226779,1,0,0]) (.leaf 17 [11085002041681,2,0,0,11147007030631,7,0,0,11501925494911,6,0,0,11503331689249,1,77411,0,11997833150971,2,0,1,3,12000043852417,3,0,0,12000136527871,6,0,1,0,12000138608767,10,0,0,12004819351753,6,0,0,12030888084923,9,0,0,12091717168129,1,0,0,12092413296643,1,0,0,12094501028093,2,0,0,12094535630837,3,0,0,12404220699061,5,39004999,1,3,12440772556609,3,79408983,0,12501034367641,1,0,0])) (.node ⟨13194096803873,2,[],0⟩ (.leaf 17 [12570401015281,1,0,0,13022801765443,5,0,0,13046046860443,1,0,0,13048354717183,1,0,0,13048446185377,7,0,0,13080284428291,12,26666231,3,0,19,26,13080285470773,2,0,0,13080322893877,2,0,0,13091017791521,6,0,0,13120987725751,1,0,1,0,13125319917377,1,0,0,13148772295901,2,0,0,13149546869233,1,0,0,13150895817217,2,0,0,13189828110337,12,0,0,13191412454593,1,0,0,13191966363649,2,45181,0]) (.leaf 17 [13424460721129,2,0,0,13437350709299,3,0,0,13464056303647,12,373201,0,13469361373183,6,6106341,0,13476237912649,5,0,0,13530062442811,7,59257,1,19,13685932689193,3,0,0,13793698054177,1,0,0,13793731057591,2,0,0,13793748549631,7,0,0,14028464117137,7,0,0,14028571148287,6,0,0,14138920660621,7,0,2,3,24,14267611779331,2,0,0,14269380016709,3,0,0,14391360926263,4,0,0,14419866311467,2,0,0])))) (.node ⟨21208487825389,4,[],0⟩ (.node ⟨17902195437463,4,[],0⟩ (.node ⟨16636395102463,1,[],0⟩ (.leaf 18 [14504678728009,3,0,0,14574826010921,8,0,0,14853977114981,1,0,0,14919625477381,2,13968221,0,14931971538871,2,28795,0,14969297342497,3,41665,0,14991849684919,1,0,0,14998927652209,1,0,0,15044874134401,6,0,2,10,19,15047905119271,7,0,0,15363362203873,7,0,0,15371205944041,4,173027,0,15817155026753,4,0,0,16145674003873,1,0,0,16146806806747,1,0,0,16505248391701,3,0,1,8,16540753700689,1,0,0,16627934695423,3,0,0]) (.leaf 17 [16731022302433,3,0,1,11,16731986683969,4,0,0,16758767288833,1,0,0,16758962388991,6,0,1,8,16765409558467,1,0,0,16765505495041,2,0,0,16767519817729,6,0,0,17252413842613,2,0,0,17452582056031,1,667351,0,17454563983741,3,12558407,1,3,17454609760129,2,10120057,0,17588825891683,5,0,0,17589798978907,9,67312940269,0,17589987184801,6,483407,0,17589988227073,11,0,0,17590038552577,11,60155,0,17592013553929,5,0,0])) (.node ⟨19909263939511,1,[3],0⟩ (.leaf 18 [17985305327627,1,0,0,17985442545653,7,437161934691,0,18039138633563,2,0,0,18040851308611,9,19814250736599,0,18043122671617,9,11992917,0,18047209383451,3,0,0,18047306389537,1,303353,0,18047400935201,3,144739,0,18079180147333,8,0,1,10,19084109555809,3,0,1,11,19085072557087,6,0,0,19125489360121,3,0,0,19289004864121,3,143591,0,19438587650593,1,0,0,19441015908347,9,0,0,19441169456291,3,0,0,19687403494729,3,0,0,19909263930313,3,77021,0]) (.leaf 17 [19909320891337,5,0,1,19,20046117708233,2,523217,0,20061337445503,1,0,0,20063455955419,5,20953577,0,20063503785019,1,0,0,20063522390083,1,0,0,20063882310529,6,44159,1,16,20063939713921,6,80121,1,11,20066048409601,8,0,1,3,20066086682623,8,0,1,10,20206207848887,3,0,0,20494694709889,3,0,1,2,20578274106241,3,0,0,20610941601457,7,0,0,20729083654081,1,0,1,0,21151410866569,5,191920893141,0,21197338263811,4,74745,0]))) (.node ⟨27590659407799,3,[11],0⟩ (.node ⟨26174662643839,1,[],0⟩ (.leaf 18 [22875260248387,2,60133,0,23006586052769,2,0,0,23046551225473,10,0,1,27,24000084226081,3,0,1,3,24000273055741,7,0,1,3,24177986489521,1,0,0,24184602069421,2,423931,0,24844040672119,2,0,0,24881659328641,6,124895,0,25001913056761,8,0,0,25002081129769,5,0,1,3,25018083835417,2,0,0,25020331971197,2,79095037,0,25056101122531,1,0,0,25131686890249,6,0,1,11,26076134442877,2,0,1,2,26157452353537,5,0,0,26160568856581,7,605206754541,0]) (.leaf 17 [26176793870209,1,10415825,0,26177292218369,5,0,0,26177859217409,3,0,0,26247485462687,2,0,0,26250633576257,2,0,0,26287272114223,5,0,0,26287347322927,5,0,0,26299168972801,4,0,0,26301766551043,5,0,1,11,26383915426081,2,0,0,26859421164473,5,0,0,26938669759159,4,0,1,11,26938722743899,3,0,1,3,27375259305481,2,0,0,27375311444791,2,13790569,0,27531122308279,2,0,1,0,27587846078161,6,0,1,16])) (.node ⟨29983768752031,1,[],0⟩ (.leaf 17 [27590790971381,1,0,0,28277841321241,7,0,0,28277992278049,3,0,0,28310195922049,5,0,1,8,28310221246591,6,0,0,28310276918401,6,0,1,0,28533052299361,4,0,0,28535223558601,1,0,0,28945184378891,2,0,0,29009438571721,2,0,1,3,29085077346677,6,0,1,15,29149652021831,2,0,1,7,29708354775577,4,0,0,29839484223487,4,0,0,29942278824329,2,0,0,29942306869249,2,0,0,29942364490121,2,0,0]) (.leaf 17 [30486918466351,2,0,0,30712709726869,2,0,0,31999252883383,2,0,0,32002677866881,2,0,0,32254337041921,1,0,0,32289732057619,1,0,0,32965796038177,2,0,0,33249153732623,1,0,0,33253869875287,6,0,0,33463965466753,2,0,0,33464141929249,3,0,0,33464237671201,8,0,0,33464237686783,6,0,0,33509384713957,2,0,0,33515681389321,6,30035,0,33515777278729,6,0,0,33528896548963,5,0,1,8]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab62 : GoodF := ⟨(.node ⟨137565736977083,1,[],0⟩ (.node ⟨59416878522241,1,[],0⟩ (.node ⟨40132058546179,4,[],0⟩ (.node ⟨35797834899361,4,[],8288739⟩ (.leaf 18 [33534781186561,4,0,0,33534836604961,2,0,1,3,34134177401981,2,0,0,34377976437151,5,3520101,0,34402952171467,2,0,0,34903033409821,6,0,1,19,34904916525181,4,0,2,0,11,34904957100919,1,0,0,34904966446849,5,0,0,34905033015169,6,0,0,34905232760833,3,0,0,35177827944451,10,11886803,0,35177929621507,6,460646495,0,35179606869571,2,0,0,35179957592419,7,375879,2,3,27,35183993553691,4,0,1,3,35184036020737,1,0,0,35184094183423,8,0,0]) (.leaf 17 [35800019189887,2,189041,0,35804117713303,4,0,0,35804389842943,7,0,1,27,36079638802747,4,0,0,36079707602947,3,0,0,36086210928643,2,0,0,37932188605147,1,0,0,38250978720181,2,5635923,0,38921872245247,4,0,1,3,39814065949687,3,0,1,3,39816493924351,8,0,0,39817800474769,1,0,1,3,39818641782547,1,0,0,40127122374583,2,0,0,40127160657097,4,0,0,40127236145281,8,62405737,0,40127573164033,10,0,0])) (.node ⟨51582592696771,2,[0],0⟩ (.leaf 18 [41227585556531,5,0,0,42099095882881,5,18410491,0,42417097014473,1,0,0,44341615812229,2,0,0,44588031696823,1,0,0,44911976388649,2,0,0,46013303570431,6,0,0,46095325490839,4,0,0,47991698751361,1,0,0,48000546111481,7,0,1,24,48251661658633,3,0,1,11,48362023502063,1,0,0,48367897946041,3,0,1,10,48369284209301,5,0,0,48372444048517,4,0,0,49613971596263,2,0,0,49763347579681,8,12320127,0,50004336920623,3,0,0]) (.leaf 17 [52164252725881,3,0,0,52355717922721,1,421363,0,52363773876737,4,0,0,52494920862173,1,0,0,52572129361441,1,0,0,52574593867777,2,0,0,52595089183531,2,814419,0,53852395525249,3,0,1,3,53856225003649,7,0,0,54120626708737,7,353987,0,54120662154007,2,0,0,55174845819731,2,0,0,55457044395203,2,0,0,56555589993271,3,0,0,57359676691609,2,0,0,57586614229537,5,97217,0,59409388455979,1,0,0]))) (.node ⟨79637283564967,4,[],0⟩ (.node ⟨67069945577731,1,[],6189399⟩ (.leaf 18 [59416879548809,1,0,0,59678973202999,8,5369445,0,59721031713019,3,0,0,59721487351681,1,0,1,0,59884728980051,2,0,1,7,60188423880961,6,0,0,63260211226007,1,0,0,64005317887639,10,94321003,0,64508825514097,1,0,0,64509295085569,2,0,0,64582631331529,2,439749,0,64582696055041,4,0,1,3,66507870552841,2,0,0,66916184860801,5,25983,1,19,67018769412307,2,0,0,67061238530941,1,0,0,67061502460873,4,26479,0,67061923971331,3,0,0]) (.leaf 17 [67070075076607,8,48383,0,68779880307389,7,0,0,68789399114263,4,7991383,0,69806204108803,2,0,0,69818436895231,12,7823020762855,0,70359497903131,2,0,0,70359751589887,11,0,2,19,35,70359915184837,7,5416305,0,70368004933123,7,0,1,27,70368052118593,2,0,0,70368206127103,8,108993,0,70368542818303,13,3368801,0,71625814876097,1,0,0,71932975753921,7,0,0,72189259546433,2,0,0,72281264562349,7,0,0,76340146599841,4,0,0])) (.node ⟨105258659141491,2,[],0⟩ (.leaf 17 [80193237497761,3,976613,0,80264195735551,10,31477,1,0,80824823955457,1,0,0,84198191752579,3,0,0,84799113847873,3,0,0,87997945707683,1,0,0,88801122261203,1,0,0,88807689197579,4,0,0,96000903393313,2,0,0,96756284915713,2,0,0,96756746420213,5,46067,0,96757023199231,10,16849767502672225261,0,99526180437289,2,0,0,102360817236859,1,0,0,104711170588543,4,0,0,104990142103361,1,0,0,105003059986687,8,0,0]) (.leaf 17 [109476022832251,2,0,0,109489546056703,9,0,0,109724610948649,4,915039,0,110103444480493,1,0,0,112214226708547,4,40953043,0,112227682743703,1,0,0,112228288542847,1,0,0,119356530804769,2,0,0,119769115297243,1,0,0,119936021018263,2,0,0,122907891769783,2,0,0,129017651028121,2,0,1,3,133856627802241,7,0,1,0,134070606711049,4,0,0,134071699049503,7,254677,0,134140137963553,1,0,0,137538731266177,1,0,0])))) (.node ⟨562944038416411,2,[],0⟩ (.node ⟨275021043624371,3,[],0⟩ (.node ⟨213826058284417,2,[],0⟩ (.leaf 18 [139611343075843,2,0,0,139636511869801,3,684239,0,139636911374209,4,0,0,143865219167041,2,0,0,143883128711201,2,0,0,144376656370819,3,0,0,154312774735723,3,0,1,11,160527128463721,6,0,0,160527430451233,1,0,0,164662273649983,11,0,0,169222268198911,6,0,0,184019257819909,4,0,0,193467474830209,2,0,0,199249926585121,3,3767751,0,204723934612991,5,0,1,7,208647280000897,4,0,0,209451001897537,7,0,0,210289758338593,4,0,1,11]) (.leaf 17 [215383189589983,2,0,0,220726953508853,3,0,1,4,224455365487279,3,0,0,226195607649481,1,0,0,226454352699391,6,29677,1,0,231981245056489,1,0,0,238885493768443,1,0,0,238911167228653,1,0,0,239872042036453,6,0,0,246893729369767,2,0,0,263726368305289,1,0,0,264623743700887,2,0,0,267681086316673,2,0,0,267713000292739,5,9954655,0,267713255604481,6,107749,0,268278248992777,3,0,1,3,268278249164833,1,0,0])) (.node ⟨420009035572177,1,[],0⟩ (.leaf 17 [275473337940191,1,0,0,281472829095937,7,0,0,281474439839743,6,0,0,287766257422391,1,0,0,303461526216577,4,7595721,0,305361014594359,3,31077,0,305850112006363,1,0,0,305850987052927,7,0,1,3,318548223033217,1,634851,0,321015447669451,2,0,0,321057395159551,7,0,1,27,331683022208983,1,0,0,336685707493507,4,0,0,386014790254519,5,0,1,3,387027354255361,5,0,0,418493644259329,7,0,0,418569101705311,6,0,0]) (.leaf 17 [420396017531989,3,0,0,420786703687681,7,14656491,0,420834864660481,7,57681,1,26,430819162606849,1,0,0,433154077753603,3,0,0,452445314484223,9,0,0,452905573991263,1,0,0,465069072841819,1,0,0,477431735101441,1,0,0,479967058058113,1,0,0,491882693877763,2,0,0,516019141920769,6,0,0,516598992114103,2,0,0,527452736610451,2,0,1,3,550155453075841,2,0,0,562845750335521,1,0,0,562876393198729,3,39221887,0]))) (.node ⟨1317150432878593,2,[],0⟩ (.node ⟨1023976092267433,2,[],0⟩ (.leaf 18 [562944400171561,7,0,0,577379891077153,12,23834042671620715485,1,43,578209792236337,2,0,0,592418475040139,2,0,0,610722031450039,4,45921,0,611701974105853,8,259155,0,625083323740541,4,0,0,636985224872713,2,0,0,642031470409339,4,96637,0,642112953515959,2,48255,0,642113510834209,4,3583571,0,710324168475703,1,0,0,737493166512769,3,0,0,737495276503681,3,0,0,774053970313219,1,10075901,0,774053971001333,4,0,1,7,837133940961379,1,0,0,930138148216009,2,0,0]) (.leaf 17 [1032146404556809,1,62577,0,1070846639624353,6,3339509,0,1073118130501633,1,0,0,1073121200726017,1,225139,0,1116958925531041,2,0,0,1117100617760641,2,0,0,1125752804100163,1,0,0,1125756024913987,3,0,0,1125762467889151,6,58367,0,1125897758834689,3,0,0,1154752933650697,6,0,0,1155016555495423,8,0,1,11,1156640252710861,3,0,0,1221243234902017,5,0,0,1284055325460211,3,0,0,1284219438891007,8,0,2,3,19,1316982145528603,3,0,0])) (.node ⟨5172764739793843,1,[],0⟩ (.leaf 17 [1606030637531137,5,0,1,19,2251512050876383,10,0,0,2251522787246209,2,0,0,2251793370185731,2,28867283,0,2568438877782013,9,76141,0,2638590697540141,2,0,0,2713567605133321,1,0,0,2713575368734729,1,0,0,3096200379105313,4,0,0,3184852381591681,1,0,0,3348150707814529,2,0,0,3377147815657729,2,0,0,3619590129469441,3,0,0,4401891284065343,1,0,0,4468402469994499,1,0,0,4629180761116309,3,0,0,5136261866061751,4,0,0]) (.leaf 17 [5251107230036233,1,0,0,5384751123576841,6,446381159,0,5411711415109633,3,0,0,6719365891505011,1,0,0,9006031032016897,2,0,0,9007128383586337,3,0,0,10272655974629641,2,0,1,0,20652695544023041,1,0,1,0,20691009607106569,4,0,1,11,36028726135226401,6,681160793,1,3,41094941212523953,1,0,0,42148732048632169,1,0,0,73904771390693377,5,9465815,0,216137170444882081,3,0,1,0,274718480695079329,3,0,0,443356451482820737,2,0,0,563522741169512833,2,0,0]))))), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab60 : GoodF := GoodF.join ⟨33530883080131,2,[],0⟩ tab61 tab62 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab56 : GoodF := GoodF.join ⟨6843829050313,6,[],0⟩ tab57 tab60 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab48 : GoodF := GoodF.join ⟨942231075281,2,[],129651⟩ tab49 tab56 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab32 : GoodF := GoodF.join ⟨107765301247,6,[],0⟩ tab33 tab48 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def tab0 : GoodF := GoodF.join ⟨3037298113,4,[],0⟩ tab1 tab32 (by decide +kernel)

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
private theorem done0 : Dead 384 36 [383,103,61,73,131] := replay [] (by decide +kernel)
private def seal0 := pack done0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done1 : Dead 16382 72 [16381,12241,103,11,73,6091,15583] := replay [] (by decide +kernel)
private def seal1 := pack done1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done2 : Dead 15584 78 [15583,12241,11,73,6091,8191,13183] := replay [] (by decide +kernel)
private def seal2 := pack done2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done3 : Dead 12242 66 [12241,103,11,73,487,6091,8191] := replay [seal1,seal2] (by decide +kernel)
private def seal3 := pack done3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done4 : Dead 131072 99 [131071,9343,823,11,127,487,1531,8191,24571] := replay [] (by decide +kernel)
private def seal4 := pack done4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done5 : Dead 8192 73 [8191,1531,487,127,73,11,823,6143] := replay [seal4] (by decide +kernel)
private def seal5 := pack done5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done6 : Dead 8192 63 [8191,1531,487,127,73,11,4937] := replay [] (by decide +kernel)
private def seal6 := pack done6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done7 : Dead 3062 50 [3061,823,3,11,73,127,487] := replay [] (by decide +kernel)
private def seal7 := pack done7

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done8 : Dead 1532 49 [1531,487,127,73,11,3,823] := replay [seal5,seal6,seal7] (by decide +kernel)
private def seal8 := pack done8

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done9 : Dead 488 44 [487,127,73,11,3,103,383] := replay [seal3,seal8] (by decide +kernel)
private def seal9 := pack done9

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done10 : Dead 1052 42 [1051,103,3,73,127,487] := replay [] (by decide +kernel)
private def seal10 := pack done10

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done11 : Dead 264 37 [263,103,3,61,73,127] := replay [seal10] (by decide +kernel)
private def seal11 := pack done11

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done12 : Dead 9344 64 [9343,4201,3,61,127,823,8191] := replay [] (by decide +kernel)
private def seal12 := pack done12

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done13 : Dead 131072 85 [131071,6143,823,127,73,61,4201,8191] := replay [] (by decide +kernel)
private def seal13 := pack done13

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done14 : Dead 8192 58 [8191,823,127,73,3,191,2683] := replay [] (by decide +kernel)
private def seal14 := pack done14

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done15 : Dead 131072 70 [131071,1951,3,73,127,823,67231] := replay [] (by decide +kernel)
private def seal15 := pack done15

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done16 : Dead 1952 48 [1951,191,3,11,73,127,823] := replay [seal15] (by decide +kernel)
private def seal16 := pack done16

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done17 : Dead 824 43 [823,127,73,61,11,3,191] := replay [seal12,seal13,seal14,seal16] (by decide +kernel)
private def seal17 := pack done17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done18 : Dead 157952 62 [157951,127,73,61,11,191,8191] := replay [] (by decide +kernel)
private def seal18 := pack done18

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done19 : Dead 1048448 101 [1048447,388111,11,61,73,617,131071,524287] := replay [] (by decide +kernel)
private def seal19 := pack done19

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done20 : Dead 262112 76 [262111,191,11,61,73,127,617,131071] := replay [] (by decide +kernel)
private def seal20 := pack done20

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done21 : Dead 131072 71 [131071,617,127,73,61,11,191,8191] := replay [seal19,seal20] (by decide +kernel)
private def seal21 := pack done21

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done22 : Dead 192 40 [191,103,3,11,61,73,127] := replay [seal17,seal18,seal21] (by decide +kernel)
private def seal22 := pack done22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done23 : Dead 128 34 [127,73,61,11,3,3,103] := replay [seal9,seal11,seal22] (by decide +kernel)
private def seal23 := pack done23

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done24 : Dead 74 27 [73,11,13,61,71] := replay [] (by decide +kernel)
private def seal24 := pack done24

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done25 : Dead 62 23 [3,3,11,13,37,61] := replay [seal0,seal23,seal24] (by decide +kernel)
private def seal25 := pack done25

private theorem no_solution : Dead 62 23 [3,3,11,13,37,61] := seal25.dead

theorem root_implies_leaf (dead : Dead 62 23 [3,3,11,13,37,61]) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2.H3 := by
  intro Q primes ha below near
  apply dead Q
  refine ⟨fun q hq => ⟨(primes q hq).1, by have := (primes q hq).2.1; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro q h hq
    have := (primes q hq).2.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  · intro q h hq
    have := (primes q hq).2.2
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at h
    omega
  · intro q hq
    have := (primes q hq).2.1
    omega
  · obtain ⟨a,ha⟩ := ha
    have e : ([3,3,11,13,37,61] : List ℕ).prod = 2904759 := by decide
    exact ⟨a, by rw [e]; exact ha⟩
  · have e : 3*([3,3,11,13,37,61] : List ℕ).prod = 8714277 := by decide
    rw [e]
    change 8388608*(∏ q ∈ Q,(q+1)) < 8714277*∏ q ∈ Q,q
    change 2^23*(∏ q ∈ Q,(q+1)) < 3*2904759*(∏ q ∈ Q,q) at below
    omega
  · have e : 3*([3,3,11,13,37,61] : List ℕ).prod = 8714277 := by decide
    rw [e]
    change 2^64*8714277*(∏ q ∈ Q,q) ≤ (2^64+1)*8388608*∏ q ∈ Q,(q+1)
    change 2^256*(3*2904759)*(∏ q ∈ Q,q) ≤ (2^256+1)*(2^23)*(∏ q ∈ Q,(q+1)) at near
    change 2^23*(∏ q ∈ Q,(q+1)) < 3*2904759*(∏ q ∈ Q,q) at below
    omega

end Supply61

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2.H3 :=
  Supply61.root_implies_leaf Supply61.no_solution
