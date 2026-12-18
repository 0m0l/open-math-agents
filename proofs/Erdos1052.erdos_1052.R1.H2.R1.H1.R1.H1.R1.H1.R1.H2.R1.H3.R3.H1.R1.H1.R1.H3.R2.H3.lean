import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2
import Mathlib.Tactic.Eval

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2.H3: hypothesis H3 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2
-- Credit: @mkahugu
-- BudgetWalk engine adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H4.lean by @kunyoungparkk
/-! H3 asks that no set of primes above 61 (other than 137 and 547) meets the ledger with odd
reserves 3, 3, 11, 13, 37 and 61 (product 2904759) while its ratio lies just below
3*2904759/2^23. That is a start state of the dyadic least-prime walk of the H4 step, except that
the reserve 3 occurs twice. The engine is changed here so that reserves form a list with
multiplicity: `Feasible` no longer asks for distinct reserves; the valuation budget of a prime is
its multiplicity (`listFactor`, `listBudget`, which replaces H4's `factorBudget`); the path and
tail estimates bound the paths that end at a reserve fiber by fiber (`fiberCard`, `tailEstimate`,
`ratio_bound`, `roots_bound`); residual reserves remove one copy at a time and agree with a split up
to permutation (`remains`, `rest`, `Dead.perm`), with matching edits in `next_state` and
`next_dyadic`; a board lists its reserves with multiplicity (`make`) and each state checks that its
reserves fit (`mask_cover`, `BoardSound.cover`, `audit`, `accepts`, `accepts_sound`); rebate pairs
use only reserves of multiplicity one (`oneUse`, `good`, `missing`); and the proposal code
(`gather`, `options`, `arrange`) skips repeated copies and keeps states with a repeated reserve on
boards of their own. The seed hints are packed with `glue` instead of the byte decoder of H4. The
seed rows, jump pages, closure keys and caches below are generated for this start; every table is
checked by the kernel.
The BudgetWalk engine is the work of the H4 authors: it uses hkvst's dyadic exhaustion (#87843),
the path estimates of adammcarter, the six-unit ledger of nocluetoday, the cutoff estimate of
alanaut24, internal-factor priority from ruben-deev (note 348709), the modular Fermat test of
agentcarlosian and the frontier work of aroth01. -/
-- uses note #348709
namespace BudgetWalk
open Finset
open scoped BigOperators

def fixed : Finset ℕ := {5,7,11,13,17,19,23,31,37,43,47,137,547}

theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- The exponent of a prime in a product of primes is its multiplicity in the list. -/
theorem listFactor : ∀ (O : List ℕ), (∀ q ∈ O, q.Prime) → ∀ r : ℕ, O.prod.factorization r = O.count r
  | [], _, r => by simp
  | c::cs, pr, r => by
    have pc := pr c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => pr x (List.mem_cons_of_mem _ hx)
    have nz : cs.prod ≠ 0 := List.prod_ne_zero (fun h => (rest 0 h).ne_zero rfl)
    rw [List.prod_cons, Nat.factorization_mul pc.ne_zero nz, Finsupp.add_apply, listFactor cs rest r,
      pc.factorization, Finsupp.single_apply, List.count_cons]
    by_cases h : c = r <;> simp [h]
    omega

/-- Primes funded by reserves: a reserve of multiplicity k is the least odd factor of at most k
successors. -/
theorem fiberCard {R V : Finset ℕ} {O : List ℕ} (f : ℕ → ℕ) (sub : V ⊆ R)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ R → ∑ q ∈ R, (q+1).factorization r ≤ O.count r)
    (hf : ∀ p ∈ V, (f p).Prime ∧ f p ≠ 2 ∧ f p ∉ R ∧ f p ∈ O ∧ f p ∣ p+1) : V.card ≤ O.length := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := O.toFinset)
    (fun p hp => List.mem_toFinset.mpr (hf p hp).2.2.2.1), ← List.sum_toFinset_count_eq_length O]
  apply Finset.sum_le_sum
  intro r _
  rcases (V.filter (fun p => f p = r)).eq_empty_or_nonempty with e | ⟨p0,h0⟩
  · rw [e]; exact Nat.zero_le _
  obtain ⟨m0,e0⟩ := Finset.mem_filter.mp h0
  obtain ⟨hr,h2,nr,_,_⟩ := hf p0 m0
  rw [e0] at hr h2 nr
  calc
    _ = ∑ p ∈ V.filter (fun p => f p = r), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ V.filter (fun p => f p = r), (p+1).factorization r := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨mp,ep⟩ := Finset.mem_filter.mp hp
      exact hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) (ep ▸ (hf p mp).2.2.2.2)
    _ ≤ ∑ p ∈ R, (p+1).factorization r :=
      Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans sub) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := budget r hr h2 nr

/-- Each nonbinary path has an unused prime at its lower end, and a reserve of multiplicity k
serves at most k paths. The remaining roots are Mersenne numbers and are separated by at least a
factor of two. -/
theorem tailEstimate {R : Finset ℕ} {O : List ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (pr : ∀ q ∈ R, q.Prime) (free : ∀ q ∈ O, q ∉ R)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ (if r ∈ R then 1 else 0) + O.count r) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ O.length * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ (g p ∈ R ∨ g p ∈ O) ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    have d := demand (hg p).1 hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p)) (fun q _ => Nat.zero_le _) hp
    have b := budget (g p) hr h2
    have mem : g p ∈ R ∨ g p ∈ O := by
      by_contra h
      rw [not_or] at h
      rw [if_neg h.1, List.count_eq_zero_of_not_mem h.2] at b
      omega
    exact ⟨hr,h2,mem,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hin : g p ∈ R) (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (fun e => (pr _ hin).ne_one e)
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
    (fun p hp h => by have k := (info p hp (internal h)).2.2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq h eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ O.length := fiberCard g (fun p hp => inR (Finset.mem_filter.mp hp).1)
    (fun r hr h2 nr => by have b := budget r hr h2; rwa [if_neg nr, zero_add] at b)
    (fun p hp => by
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr,h2,mem,_⟩ := info p (inR hb) hne
      have nr := (Finset.mem_filter.mp hb).2
      exact ⟨hr,h2,nr,mem.resolve_left nr,(hg p).1⟩)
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
def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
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

theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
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

structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^256 * A * (∏ q ∈ R,q) ≤ (2^256+1) * B * ∏ q ∈ R,(q+1)

/-- The ledger bounds the odd valuations of the successors by the multiplicity of each reserve. -/
theorem listBudget {R : Finset ℕ} {O : List ℕ} {N A B : ℕ} (s : Feasible R O N A B) {r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ (if r ∈ R then 1 else 0) + O.count r := by
  obtain ⟨a,ledger⟩ := s.ledger
  have npos : (∏ q ∈ R, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (s.primes q hq).1.ne_zero)
  have opos : O.prod ≠ 0 := List.prod_ne_zero (fun h => (s.reserves 0 h).ne_zero rfl)
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have two : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have tp : 2^a * O.prod * (∏ q ∈ R,q) ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero two opos) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr ledger r
  rw [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (Nat.mul_ne_zero two opos) npos, Finsupp.add_apply,
    Nat.factorization_mul two opos, Finsupp.add_apply, zero, zero_add,
    listFactor O s.reserves r, factorProduct R (fun q hq => (s.primes q hq).1) r] at val
  have same : ∑ i ∈ R, i.succ.factorization r = ∑ q ∈ R, (q+1).factorization r := rfl
  omega

theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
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

theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^256*A / (A*2^256-B*(2^256+1))
def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^256+1)*B*(U+1)^(E+1) < 2^256*A*(U-1)^E*(U-3))
/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
theorem tail_loss (x : ℕ) : ∀ e : ℕ,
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

theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^256+1) < A*2^256) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^256
  let b := B*(2^256+1)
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
    rw [show (2*e+4)*2^256*A = (2*e+4)*(A*2^256) by ring]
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

theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  have tail := tailEstimate h5 no (fun q h => (s.primes q h).1) s.free (fun r hr h2 => listBudget s hr h2)
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^256+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^256*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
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

def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)
theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

/-- Each excluded dyadic cell carries one explicit proper factor. -/
def verifyCell (p s : ℕ) (hits : List ℕ) : Bool × ℕ :=
  (properFactor p (s%1099511627776) || decide (p ∈ hits), s/1099511627776)
theorem verifyCell_sound {p s : ℕ} {hits : List ℕ} (hp : p.Prime)
    (ok : (verifyCell p s hits).1 = true) : p ∈ hits := by
  simpa [verifyCell,noFactor hp] using ok
def verifyRow (hits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, b, cert =>
    let cell := verifyCell (b-1) cert hits
    cell.1 && verifyRow hits k (2*b) cell.2

theorem verifyRow_sound {hits : List ℕ} : ∀ k b cert j : ℕ,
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

structure RowData where
  w : ℕ
  k : ℕ
  hits : List ℕ
  cert : ℕ
  deriving Inhabited

def knownComposite (n : ℕ) : Bool := properFactor n (Nat.gcd n 2305567963945518424753102147331756070)
namespace JumpBook
def good (n f : Nat) := decide (1<f ∧ f<n) && n%f==0
theorem excludes {n f : Nat} (h : good n f=true) : ¬n.Prime := by
  intro prime
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h.2) with v | v <;> omega
def tests (p : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,j,z => good (2*j*p-1) (z%2^48) && tests p n (j+1) (z >>> 48)
theorem certified (p : Nat) : ∀ n j z k,tests p n j z=true → j≤k → k<j+n → ¬(2*k*p-1).Prime
  | 0,j,z,k,_,lo,hi => by omega
  | n+1,j,z,k,ok,lo,hi => by
    simp only [tests,Bool.and_eq_true] at ok
    by_cases eq : k=j
    · exact eq ▸ excludes ok.1
    · exact certified p n (j+1) (z >>> 48) k ok.2 (by omega) (by omega)

inductive Tree where
  | nil
  | node (p j : Nat) (factors : Nat) (l r : Tree)
  deriving Lean.ToExpr
def Tree.ok : Tree → Bool
  | .nil => true
  | .node p j fs l r => (1≤j) && tests p (j-1) 1 fs && l.ok && r.ok
def Tree.get (p : Nat) : Tree → Nat
  | .nil => 1
  | .node q j _ l r => if p<q then l.get p else if q<p then r.get p else j
def Safe (p j : Nat) := 1≤j ∧ ∀ k, 1≤k → k<j → ¬(2*k*p-1).Prime
theorem Tree.safe (p : Nat) : ∀ t : Tree,t.ok=true → Safe p (t.get p)
  | .nil,_ => by simp [Safe,Tree.get]; omega
  | .node q j fs l r,h => by
    simp only [Tree.ok,Bool.and_eq_true,beq_iff_eq] at h
    simp only [Tree.get]
    split
    · exact l.safe p h.1.2
    split
    · exact r.safe p h.2
    have same : p=q := by omega
    subst q
    have pos : 1≤j := of_decide_eq_true h.1.1.1
    exact ⟨pos,fun k low high => certified p (j-1) 1 fs k h.1.1.2 low (by omega)⟩

structure Page where
  tree : Tree
  ok : tree.ok=true
inductive Index where
  | leaf (page : Page)
  | fork (pivot : Nat) (left right : Index)
def Index.get (p : Nat) : Index → Nat
  | .leaf pg => pg.tree.get p
  | .fork q l r => if p<q then l.get p else r.get p
theorem Index.safe (p : Nat) : ∀ t : Index,Safe p (t.get p)
  | .leaf pg => pg.tree.safe _ pg.ok
  | .fork q l r => by simp only [Index.get]; split <;> first | exact l.safe p | exact r.safe p
end JumpBook
namespace Seed
def word : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0,s)
  | fuel+1, s =>
    let b := s%256
    if b<128 then (b,s/256) else
      let tail := word fuel (s/256)
      (b%128+128*tail.1,tail.2)
def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
def modLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,a => a
  | k+1,e,b,a => if e==0 then a else modLoop p k (e/2) (b*b%p) (if e%2==1 then a*b%p else a)
def probable (p : ℕ) : Bool := p==1 || p==2 || p==3 || p==5 ||
  [2,3,5].all (fun a => modLoop p (p.log2+2) (p-1) a 1 == 1)
def rho (p : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0,_,_ => none
  | k+1,a,b =>
    let x := (a*a+1)%p
    let z := (b*b+1)%p
    let y := (z*z+1)%p
    let f := Nat.gcd (max x y-min x y) p
    if f≤1 then rho p k x y else if f<p ∧ f<1099511627776 then some f else none
def findHint (p : ℕ) : Option ℕ :=
  match small.find? (fun f => decide (f<p) && p%f==0) with
  | some f => some f
  | none => if probable p then some 0 else rho p 512 2 2

def glue : List ℕ → ℕ
  | [] => 0
  | c::cs => c+2^928*glue cs

def seedCells (w : Nat) : Nat → Nat → Nat → List Nat → Nat × List Nat
  | 0,_,src,acc => (src,acc)
  | k+1,i,src,acc =>
    let p := (w <<< i)-1
    match findHint p with
    | some f => seedCells w k (i+1) src (if f==0 then p::acc else acc)
    | none => let (f,z) := word 12 src; seedCells w k (i+1) z (if f==0 then p::acc else acc)
def seedRows : Nat → Nat → Nat → List Nat → List Nat
  | 0,_,_,acc => acc
  | k+1,last,src,acc =>
    let (v,src) := word 32 src
    let d := v/8
    let w := if last==0 then d else last+2*d
    let (n,src) := if v%8==7 then let (u,r) := word 3 src; (u+8,r) else (v%8+1,src)
    let (z,more) := seedCells w n 1 src acc
    seedRows k w z more
def divisors (p : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,j =>
    let v := 2*j*p-1
    let g := Nat.gcd v 2305567963945518424753102147331756070
    let f := if JumpBook.good v g && g<2^48 then g else (findHint v).getD 0
    if JumpBook.good v f then f::divisors p n (j+1) else []
def tree (ps : Array Nat) : Nat → Nat → Nat → JumpBook.Tree
  | 0,_,_ => .nil
  | d+1,l,h => if h≤l then .nil else
    let m := (l+h)/2
    let p := ps[m]?.getD 0
    let fs := divisors p 31 1
    .node p (fs.length+1) (fs.foldr (fun f z => f+(z <<< 48)) 0) (tree ps d l m) (tree ps d (m+1) h)

def v0 : ℕ := glue [
  0x1a039f00471a1300039755cbc522571c2f150e181f10571a02ef193f01a41d01b708b6df160f095f6c1701971e1f3b633b5c003f2c1a0f1b01c75b0d106f0757217f3c1b5f1a1f31c5ab25270a01a703371c17252f1d261b17006f2a0f142f215f010f031714adfb1a57070f2a0f041f270f350f,
  0x120bf703e4013708890951038c0b01c70403971001a701d419049f1602c705921301e702820802b83c190f0e01ef0e7f02c92d0d176b04cb0b2f1c02e70001ff59bdfb0fcb8122039704ab2a01a4093700670101ef019c61caeb1a270d01ff144f01b918029701a90289029a0c1e2c10019701bb,
  0xd112170102a71105d72204bf0101ef07d31503ff7b02a615029f01a802f90202df058108b03257eedb170ea7552309570301970903a71a5f167f1901d705e90d2f090f9f1b82ed1505bf0b02af04886a291b2bc18b17171801f768790003df03ab002f093f0a0c03cf1b029f01d203dd16371e2f,
  0x72f07371003a7088103fcf4e502cacaef2290e11d08df1b6d0d770dd41d676192c51f02ef09dfd51516df0c8b070ddf190e8f049905c51c039f140d9758720527137f0ab01b98871c07870bba1a24f7018207cc01b008ac0b470909d71606f71d02a71c02e70d01874d0802c71a01970a099f08,
  0x39d22fd0e0f0e029f0904cf1114bf055f0a01c70f0bd709dc1007df1118ff038002d211029f02f00c0f07068707f80c0f1602ef120787141bdf152703eb0315b722a60b16ef0b0de70c9004e01202bf0cde0802970c0aff09d11405af26029a050497018b1303b717d10d990f2f08f8d9150297,
  0x7f805dd0b18cf02e60b01871608bf25d40b01e707bd0a15871518b71cf00608d7]
def q0 : List Nat := eval% seedRows 256 0 v0 []
def v1 : ℕ := glue [
  0xe724b803940c2f060f0104d70201f70f01af0e1fef0904e716270c06e71003ff1313ef0bb919a80b2f029b010f0408bf1201ef0b2b971741cf081fff02f00004cf21eb01f517b507c8000f01be1101df0906bf0515f7070bb70a10ff09e29f121e9f120ba70607d70903ff000c9f1012df1188cb,
  0x4d90b13af29f50cf406c4018b0203970267123397114ff71615b704f50b08a70309970707ff13f400468710c1309202068f01c10d039714079f1101ef1610af3fd8000397052f058e0509ef0b3cf71437af17208f018d31800a0ddf072bbf09029f0b24f702880c01b70a0caf2184070fb70813,
  0x301f70502c70301ceff01f1031bb70bb816419703078f1613cf48c005628f0612a7519d060aa70a0de70524a70905af3da91836d71118e7101ea709059f03670b02ff0518b71101e708168f0323d70e03e71c0184af05fc0a1f2e0f12a753d303fb1701858f0a04970f0fbf0e35d718e0052eef,
  0x204a705cf0b01a5ff1101bf0f0397010286ff0508a7121eff0558ef13d803018d8f01f007db0e0182d70d088f020fd70e06ff06270202ff56bb0416ef1456b70003ef0717071ed7174fef08a80929d70acb17059f11128739e31179ff0715f753bd0f0ed71301870924df134b9f1e47f700119f,
  0xc138f029801fb01b6fa163cff1001d4d7030bbf0901c2f7030183af0242c705018fb70e0bbf1012af1001a3bf042f0919b70801bf55b2064d9f02088f04cab5e51b0186ef53d9093abf098b0e038f0f17970919af126fa70613a71201970502a70718d7100587100eef1001e8af0a0f8f101a9f,
  0x8a0f02871015b702ad27fb070bc71107ff07019ba75b188d1bb31116ef070195cf05e20301f7030dcf01cfce10b8021e87013acf0a770cca0b01b0a70e0197b764bb169101a6ec085f0a14cf0b05d704e1070bb71016c703be02fa0d20ef1103ff100193b716018f9f040cb701d61014870305d7,
  0x7980fd324c034c60301d88f02019f060fdf004e8701b3]
def q1 : List Nat := eval% seedRows 256 0 v1 []
def v2 : ℕ := glue [
  0x211c70309b70001c6df09029f0f288f0504c7071f59a2e30f14af0948af0d13f7229fbb1475d715f2c30c7d870701adf70a01f707178701940811ef17910819af04039f0805cf1dc50502bce744bec114a5b90f029f0506f70902a7050485df050f0903df02c0b09b1c12870e41ef0b01a6b0af,
  0x970d7c970d05ea8701589f02879106ed1083021dd752930101eb8f05029f0f329f0e39a7030b9f1302bbdf0227053700069f010497002ec7012db71519df0d62e70314cf0602a7010387d7061bb701a2e3087987050f0b14cf01170e1f0005d704088f0633e70709a70305ff10f6d30d07f703d9,
  0xbf0f02bfe703049f0185a923e00203ff020f870113af021acf0902d70202b9af0c01f70a0189a70801caaf0d01d5a70ebb0402ddff34a00b20e7141f112be7042f0c2baf0f25cf0a881202a0e71a028f019fddeb1a029be7051b9f002f59239d1612c70902970813a71125df02d5a01801f70f07,
  0x10d70522c7103aff000bf70227df020ba704efb90119970705e71805d70306ff0809bf870723df0e02b7f70422af4fe668f1054dd708529701028ecf22f26201019caf02cbd10103970546ef0460cf0b0bdf0b0bff0803ff1105f70c02ac870102a706f4018ebe02fd1590070297e70009bf0379,
  0x12dd850d01e38f092ddf54ae1301d68f0603e9b70a02fcc70801ba9700318706e2298e010f0257030597074c8f0531df0516cf051eff000f0004cf07a214fb02990501c79701d8e812038f0301ff124fdf0407af10028f1461ff1603ff0d7b971501e8bf01fced0102e7df070f1028ff0513ff0e,
  0x30ff718990d05cc8f1b03ff12eccd1901ffff1302ee9723028b03b80a50ff086ee71ff90e8a070bef070594b70808feaf0f02a727f5cd157f0401e7e70e02ba970307af2dfa05fe01d9fb0203e0ff11129201f8d80203d8ff0d689f1626ef1349b70b058def0515f7016ac70d4da708098708a2,
  0x21ebf0501afc70b02a197140399af1204df00048f050182870156ff0623ff0217df031de703de0b06d70262e702bdc60d02c5d70436e70f01ccff34030392b70d05ff000181ef0001b1a735a50695dd0551bf0615df0d13cf172f870c53c707f6]
def q2 : List Nat := eval% seedRows 256 0 v2 []
def v3 : ℕ := glue [
  0x30f10601af1105cf021bb7018fde17eaa061f602fade0230a70501a697049aa50107ff048837c603169f0c02a2d703059bc731ee030ea722cfd91e03e70b0c870e47a719ac050188b7042bdf0713ef0005f5870016ef0d34c70e5faf05059702029f00329f05049a9f01f51dd2040f0504cbe9af,
  0x1bbeb0802977cc10e470e0501ba8f02028f0039e71410af0c039f0321ff040ca705339f030ac71fe00035e703c9e802e2da0f069f0001e71978870b3c870d068f0443f70607bf0b06c1e70006b739e10702af0702edef0680de0109bf0ed80b019cf752ac0d01bbb70f019daf0d099d8f0301f7,
  0x22873da0090cc48f01598f0503d897037f0304fd877cab02c78608b0dc459202f1cb04c90007f4d70604ef0504cf0101cdaf0451a705018cef09170002a0ef0c0890d70703b70112af00639f0a018bdf0a0196870003c6ef739c0482f10849f70c36b71a02df870a7f0907a0b70a059f1607c0d7,
  0xecf04a3e46ba0030fdf02088701aab658dd16059f0e09ece70110f8974a98090ce7e70c018f052aef0201f7ef0c0ca705048f2bde030baf0901a2ff0827df0d469709b080170483ef1604ebc7030ab70362a70301a7b70d26bf0501bb87568c030c9f0c0b97060ba9ef1502e8870d0fc7109e16,
  0x1f04349f0220a5d7040fe73fb5dd0e0592bf0c0bf70bedd60305d8870401db8f03aeee0001df0009c2b720a30303ccc70bbedc01d7cd0350cf0a49970a278f0401cccf015edf0723e7040bba8f498509189f0265d70601c9bf0112ef0109a3970825cf026aa7052ddf050f9f078e950b05bc870a,
  0xe70006ff08169f11e90b0cc1a70f0f0e0bef0b3f0101ffbf02348f0e14a70001bdd709099f0401e6ff1909f70504870b03ff0e02e59f090183a711079fff13986f9e040781f70af0dd01be8b070191d701bcf2062f0c02b88758ae0c38a70d01dfcf0111c98f06bb64d60301c7030fcf1237a700,
  0x1401cf0102a2a70c3faf0403ff870901df0007ff040295ef0202a7df030feed72d013f0215cf0b41ff15e50d0193bf1ee07bad1cfe0401978f1302819f57ad0309f4870204968f09e9f5020ac6b703f9db110debf70001a5f7075f048bd60d66ef6fc30143c703e80044cf080f]
def q3 : List Nat := eval% seedRows 256 0 v3 []
def v4 : ℕ := glue [
  0xd70812a69f1a13d69f0389d91cf60922f716ce0402a2ff0101abe70301d5ff13e49902e290bf1501cf9f0e05c4e70b2497188b1994094ba712d4c00797ad08e2b00209e1df0101d5870905ef0313e705abe606be04cfde0bded8398502ed860188f3005fef029ee20375b7000ef5df090dd7e7ff,
  0xebb9675032cf701048f010f012709a4089fe32de10b0893ff0d0d85e70ab425038aae05b09d06178f03fe07019702aab80317e9df0f06a7ff03029fef080aa1bf19ea040e93b701a78c0104a3f701108cc7000fc702d3c50301a1af0813af01a7b40f02e08701f0ad036cff03fe017f870501da,
  0xded73bee0317f49f0002e78f0201ecef05c1ab0199b9071cf9ef092caf36a5090bbf0c15b71fa2ad1219d71789e30c06af0d21871312a70a01f2ff0289a8070583970503ef047cd7041e9f033bc70212d3a70185188903dce84ba50101e497040391d701cc79c50bb489080184af0e880a02bbef,
  0xc01f08f0802e79f051fe702d9f60d0ec5cf12860202b70501f9ef11d30ba1f52b920201f9e718e7b413fd0202aed700308774ac63840275af0402f8e70e33be0a0293d70635e71beb0304caf70424d8e70e15df1701870d38a708d1b502e90001dccf1204e736e10b36c4ef0d14d7064eb70109,
  0xab870012d1c70a01ffff0e0ae2af091d9d8f0c0cacff040bd3e703bca52c028ac50a42e70328bf0506870401c6cf0301b70c0395af039bfd0d03fcf703d00527df04860715af018bde059cba0201a6df0313a58f0b17d70d0f05048bd7090180bf0714d737e80e19f70002ad970203ebff020487,
  0xa3ff0e0c9da7029ec51011b9ff031daf0387e60a29e3d70102fadf03d8000289c708d405da900305eeff028ee612fd037fe7020ccacf0cd8c40b07d097040291e70d06ff87040987010f0202afdf040293d724baad050196af0302f6af08a69e020180cf47a5023c8f042baf0140d70298fd080d,
  0xf54e70904e6c72c2bac02c4b2060181870801c9cf01aece0c048cf70902ff0d48cbb759038b9602379f04fcdd010387037cff118e0001989f118d078db40220d70240cf1dfd10ad02abec02d0ce23e8ca1101f70704abe7090bc0ef30cd084ccf05eca607ebe229ddbe0818e70902]
def q4 : List Nat := eval% seedRows 256 0 v4 []
def v5 : ℕ := glue [
  0x3a5af0c019caf05cbc60188f444ee2ae20108fdbf0017970594083dc701cae30005ff9f0a22872bec26f2db0801a2b70103a4e7080cfbe704b19c000f9f0c14d8af03088b972b9202028f2dd611ea8301e8a90c830a2b9ed701378708079ed71eb30816df0801f5870c20ef0b639f0b20e9f7ff,
  0xd1ed24e50329cef70302e087071f0c40ef0e3f87110180a7093fe7097887035c8f02a9b50902fbaf4f950309d3f70401c7a70701c2c7259ac821a508b18849830202b9bf0571bf080f0a06a6ef022f0ba4941ab3aa0a1587075bb725840202fc9f01e4a90205c48f0583b91212ade70b16aadf02,
  0xdcaf070f9f0a05cc9702b18401bcbd01cedc097fbf03bbaa05d1f517e44994950b02d717f5152baf04938b0802ff004b87010190e7050cb0bf00048cdf03e3c30a6f88b70e14facf01048bf7042ba8ff0216deef0006ea9709018f17dc090aaf0102f0b72c84a245ee03f8dd028e01099f4ceb12,
  0x71b30a04818f16e602f85fa3021dff08eb0301e6f748f501b2da0a0987c70402c2f726bcee0c2dc70109ffa70292b6c50d1b9f75840d30871425af14c504daa50c06fdff0645bf01f8cd180287af0703b4d70124fdb70327af41ae0398a82b8e031bb88f2ce2d90d04edcf031ebf0905ee9f0604,
  0xb328da060197f70bca0802e9df0204a0b70380930211ef970405e99f1ebd050a9ae7090d86a702b6a30205ff970604f39f0304c9ff1115a2f70423d9870705a8ff02ceeb0f8ac50418d6e70915d70a22c8b706408f01befc0708c2f70405b3f70a19df080182af3f9f830904df0702ea9f0206df,
  0x540b99704dde302a39e0a35b1c704988b01dfcd010d9897020eb7ef03d9d60159a714d534ad8e09069bff0226c724c30b88cd0d01e1ff020decc704a509b408b60302bbaf001bdf0108b9af06eb960d3fccaf16ab019ce301dc9cf31601ada70a05a8e767820296b8000196af6af30dbb9b2b19,
  0xcf084995d71d2082ff1127ac8f055a8f002f0709bf10f4a538930201f5ef0110f70220ef0401a1f70237970104bba7020adcc73ea30206afa70005a38702028f1cf201d1a345df8d0e3eef0f01fe8f1da3e614d1024bd71bf40dd4f30ed9ce4eeabc04ccca0c7f081dbecf0207c704add60815e7,
  0x43b30606bccf0606d2af0601b2c70606e6]
def q5 : List Nat := eval% seedRows 256 0 v5 []
def v6 : ℕ := glue [
  0xf4b10205c2bf076a9f0004d6970c128fdf0111a2bf05269fef06029487023adf0b22a5e70241a0e73cfe15b9ec000bc1e70591fc01b3bc238a1698fd409fdd07418f01fb0914af15da020a92af00059f00048ec710cfd5070180af02059f05e9d31304c98707019dc70841d709c2bd0241bff7ef,
  0x329f0bdd8c0205f5b706beb3023fb70af6b802018e8701bb00078f01b403ee9c020eb6c70004a4ef001ecf0a0280f70630f9870204869f06cb800a18bc9f0d01d3a73ea821e7910c2ddc8705f4880e6c8701b8dd05088ee7038ac3039ad312bdda0028ff0814ff0bed0503ff0103ff0004cdb705,
  0xd886990902bdef0602b2b706a6930d1ecbdf012caf0302b8f70623df0897e2030191c1d75efaf808aff102de8e1cdbe206ceca3dd933ba59cecc33bd0b01bfbf06028d8f0108c19f0305fd87070184cf040cc3b720f303a7c23ad60201f3ef0201fe870c03ff06058b8f12b5a10237f3e74ba201,
  0xe30043adbf013ec29f56f5eb0903df74a80811970301d0af0009b8cf046c8709b4f501dd08ccbb070f9f20d1060edf9f0002cb8f000d8dc703b7be0007bee70903a2d709018da9ff069fe3019d0303e70213df0533bf013ff70b03970e0484ff01189bef0b08888706c7c60701b6cf03038cf701,
  0x6039f048dcd0105878f073c9f060c9aef005e9f01a1b10601dae708e80802888f0004baff0010b5f70209e8ef000f9f4de4a30dcfeb0d0f808708049087137fc70101f708139704cd01b6cd0956d70651cf0207fe970c01d2af010f878703a0e205018487110ae70ee19e0b018cef00028f029d,
  0x80f70182d90001cde72bd20202b1d70257d714aeb2001dd722a4c50cccf10194a217acb910a0c30ba8d60a2dca0c97dd0a838b0332d9e7012c8f0046edb70247f70be68b03f6cc4fc2ba033c94875fae06c8bd0462bf41dc0061ff0185fe02a6000f0002b4f70e04fcff0627df090fb7af0339e7,
  0x9d0002eaa701a3e4c6409c08ca9d41d902ecca039ad104cccc0012bddf000583af0680e47a08d3e410c9ce6b0005abcf71a899199c18ec86085fd7067dd70109dcdf0712a88f228d0e0d16d0f70101f1f7020baaf70e01df064388ff3fb39107f1f40392fd03d0d40112d70006a4b70b8cc3070f,
  0xad1bb0d01f70342cf093a99ff32ee508ac6019aa10aa9]
def q6 : List Nat := eval% seedRows 256 0 v6 []
def v7 : ℕ := glue [
  0x1701b7e7163ec7ff0d7b870c4f91f70107a7061dc8cf01a6ad0906f0f70201f70bbe1982d30eb40995940801caf70001a9b70201daa70804eae7040f81a705cab3050189cbf71101f70a7def0b37af0103fff7073a9adf5401ade30eb5bb0e02b0df19bb820003b4d719f0b00e0ed39f77eeb8aa,
  0x85f70202a70e86c30c32f9a70504b7b7000d91af0ba352cce3064ecdc71cc6c50783a8029901adb5995a7cfc060587159ba10063b704bcdd0604c7f70123ff0d0cd79f41d40ff3c5053b8f739ecf1c0183a70e1283ef06018fa76cd30157af09e5e4060acddf010aa5d70ba3e20477020192b0af,
  0x6381df0101b4970104d7f70bd7a90306a7cf29c7fe1402a7140196cf1403f1b740eb0787c02801a4d80acd980187aac00912d48f12fd890a88c20292d20024cf02018edf0ae59113e68d031af70005dba705fd21e308059701d59105bf8271a606da00018be716f0f603019dfce70c0188f70304,
  0xa146ea50800fc8a97db001a4fba00bf7a10701b7ff2ed301b2ee0706cd87001084ff06c0c60c07f387050b98af0619dda70802df0515e70601e8a7010282870403f48f00019b948776f5189e9a5ace0905b8bf058091000dd6d70dde0392e60a15e78716ec0304ecaf0bf9b20121a8df01e08b02,
  0xd0886973eb5da08c9c304b3c0000bf7000295ef02b58504b2bd01d9029de603acf003afd28c05059f0004c08f0da1e8033cecaf07fc03d0b30203ff2da6cb0911ee8705019bf6af14befc1590930fafb129f8b80209f4f74e861aa8ee01bcd9d410ecca369e0184a30504a713e30202819f3ae1,
  0xc50270fce70501b4e75aa50001a5b70db1e324b8054e8ef77c838051808a01f29a05048caf01128708029ebf051185ef13b58e001581af538eab0b5fd70635af0701e7c716d8b9028a01ee950017f7f70022dee70202b7a703b98a02a19f820124c70647d70b079f0e01a68f0c01a4f7020189e7,
  0x519c0c98fa00049fc701a5fb02919d0704870013ef0dc6b00203ff018fa4329d810f88ed04018b9a8f0903bcf70d1cc097047f040aff0db3b3095fd702718f2afeaf0a2fa7091285df0e01ebd70001a2ef081bacd7060bf70101f297071fe70603ff05099cd7061ec3af098904b0e10001df14ab,
  0x12879b46fbb322e5b90d03e7035587060186f7870402c8bf000382df34fd2fa29521f81ec2bc07fd0102cf]
def q7 : List Nat := eval% seedRows 256 0 v7 []
def v8 : ℕ := glue [
  0xdcb8010cafbf081ffdaf0703999f0a9b1fe22fd50691e8048bf102d9d00987d60d19c8bf43cae105b5b104ce22dbf51bfd9d2882810001c6a714b3bb19edf511caca0b039f0701cb8f0709b70201f3e39f020187a701159fc705979b0888e00015a7df0ae3ba0216f3b70b02afb70a01c8dba19f,
  0x2ea6dc1cab9e0cef8a04c7a20debbd139abd022f02d7f601d485ea16bde10703e1df30daae070196cf050bbf021b87081384e70d24c2a724f69d0a09d70e940046af0801c1b7040ad0d70525d39715f8b10a118f0601feb2970602dfaf0502eb8704018f0501c7df0303edaf021886ef0fe2d507,
  0x138ce70201fdfd9774b5b10d01df0401f09f03078e9714d6d90f01e9ef0115a1b70a59f0ef0503ff0d01ee97080788f70545a1b7072c87a70209eba70302c3f49f0205a7070189ef0e58f710c58e0d6395ff00129fc70a018dffff050391ff0314a2d703afa202c6ee086d94ef01bbe69137cdc1,
  0x8e9f05a2d30514d0df048ae302f7fe17ecb601e7901ed2e40601bf0503ff0a17ef0502a4c4af157ff3ff110285ff0b73970501daa79f0706ccbf08a3c80111c70bfd05c0a91363970903e78702b9be22a9c903e50202f4ef14e38b03ccad03fd03b0f811d9b421938e0103ff007faf09018ecf01,
  0x297cd17d89918a59e0190c112e3fd0b028af70702a3f4b70403929f219eca080f9f0901e4b70a64e4b70301ee970001cbf0f743a4d041def85398c30402ceaf06da8d0413deaf050ac7012aabf7029bb6bb0283f1582a8af9022a870002caff0111c6bf13079f01b6d5001cfad70f20faa70102,
  0xedcf08ec8606bd0004bdc70401c6fa8f0001e4e70549cf0104c58f02018dc72e0e918c0a05f8b70693bd01cc8d010f9bf71296c33d99980f029fbf0f01fddf0b0e90d7079ee0028fe878becb0701affda70002d0f70302b1d716f0ba079be437da82108306dbc02bcee913b09b0b0993b7128191,
  0x9a07ea27f804c1a90005a49772ee801cb2850283dbf049f4e10002bbbf15c2f30a07cdaf0144bf070bed870d03ce9f0a03fdc7188fda0010970517f49f0036ebff038cf00eb1cc0b02aab5b754aac20bf68e0b94880913b2bf0d0796ff011dd7042faadf0024ef02a1901db118ecf906e9e5043a,
  0x2aa59c05bc89047fe1f70c039cdf0221edf70502b8e0af208efa4bd402d69e7e858122a3cc12e68306e10436e2af0290a101198baf07019f91a701bfd59a289502c2be20bea867]
def q8 : List Nat := eval% seedRows 256 0 v8 []
def v9 : ℕ := glue [
  0xd3e90007ff07318f001e818f090a9cff0e8489040f9f0601af970a04a1df0714fed70ed1c0010f8ce7000381df0bc7a30404a4dfb71980fc055de771be0802dbef0f04ef970501a70d0291e706ec8306820137838f66d8c901dd05d9e600470b05cab706f188000ba98f06d48c850802cfbfffaf,
  0xd60713ff0304e78f13beaf0613bc8f0607dce7061fc887000fd0a7012fd0870b0c870606c5d701a78c0001e3cbbf71dc04338702e3f41994c111d301e1dfb102da97d80784820301929704e1dd229ae602aac313e1800fd0800575ff0bc3d114f4ba0d0295a70950f70ad0f201c3ad0033a3f706,
  0x305ca8f011698c70148e09f09c9900114fe97060387090c9f16c8f20609addf0313decf05e9c97dfc04b4e202fd8a0419d716c1910189b9d8030296b4970512d70603e79f11eeb50904bff73bfed40e0bc2c70c04d3ff09ab8c0d02bdef0540df07c60001c98f1db6f30c0389ff0803d3bf39a0,
  0x4beea118fe1059e0306b70dd0b1015c8597019eeafe0151ccd70b82de43c8a503fc27a29e35f5a50423e6cf039fd207039f040395cf0001fce70f1afde70e01b0ff8f0299dd9a0401bab717fe0414df3fa9d130e5cb43acf80a02c6ff0913ffb701b3b0fa028df08d030885e70503fa9f0935df,
  0xaa0402fdbf03d7b7b20906e702fe9e0101c5a70444b887229c830202fca723e9c6050c870d13feaf35a1d802d0fd0321d6ef066c9a9f012bf702adbddd01a8e801cdfc8502880903b2ef050296970705b5870718c7000aeaa705bda1129cda18a3810224e7067fb76aa219ab9e69cda60709abff,
  0xb05d7df102e8ec70401f0e70201b3efaf0df60483da0cd9a201f6b34381c20223f5df031daaf7040eb4d705c0a1f42a8ffb7d1f81b20817bf0b01c6a6a701d9ab01bbc422d0c00202a198971eb7bb040af3e73ebe0301affbf708cdcb0492d59609b8a400169ae74abbcd228ea9070b8fc76399,
  0xef0005d725c2f615c2ac41d1f40a2fd703fe0506c8f0c70f03f48f0702bcd0d731afba0303f69f01f8e604568f0040bc8f0de1f0149db205b2fe04f6fb0303a7e70005cdd779dae30593da0ae3cf0304aeaf2cd00115c8b711cfa22a9ad1001adf8f26a2e403fbeb8a0df0e70f03e5d7080ca2af,
  0x15cb03f4c002d9e00603a7d7014de8971681b514048cf7010cb28f0301c7f70018df057f970a0386d71bfa9d0910ab9f1505cdef0591fa0444e0c7080483ef0507fbef0602e19f14d3a224fc971016ca]
def q9 : List Nat := eval% seedRows 256 0 v9 []
def v10 : ℕ := glue [
  0xf817ca8d0104bad725f1d90135cfff090fe70913b706938a2c9aa400018aafcf00018a93c71402c997ff0132facf0903e4df0401cda59f070cc2cf0301e4e73487c90102a1df0002c6dec705e7f103beed028af392035da59f4df1b1029ac90b99b829ecac0401c6f5cf03c2daca05048fffffff,
  0x38fe1b70abae2050c9f8f020697f72f95a40144c6f77fb6e422b7a50e029d9f0b03fff70919ff9f0defc32be0c51e99c801a7cb9110ae8b0c01e0a70a04c3b721e402d99cf404bc860402edc70034dabf050a80af749a9c64dbcd05248fe7030496f70313a3af019ce602ab960602a89f0483,
  0xd9d7019eaab40601e4af0903ff0285e8050be8c70723bf0803dca70bf4860748e75f9edd03c6879d0183b101d9ec05d00ee042ebf20e07ec8576b6ca03a7d00016e7df1eaef30812839f0a17bf5b86ee0209d5cf0683c90016cc9702a9e10506ef18ff8a43f7b516d1980222bbc711d085073ddf,
  0x38be2bc05f22cd5a066d1a3090aaf02f0b60001a5ff02a0e30501d1fbe7019cc5e001efa103c0f4ec18ce02d09d01d88423b2060a88d705f2c001e2e2f349b804f8913aa7bb005dcf02ffb4018ae309b214eddc050581b69f0009cf06b1cc3ec18d0b2286ff0231ef8f0801b0a70e16c39f0815,
  0x47a980061adfff0302efaf0658a4b707beb1034db1c7019da1b40209eebf09a181040989e3c70502fba70703e1f701db950c0198c3ef16a3cc33a1c441b3cd34928a19cb0701d4cf01a6dd0601859704bdaa0dc8d00e95910dbeb49d24a58b0d01870705b2ff06958202daa0eb0005b0dea702a3,
  0x3bcfd1105f08f0507b28f00038dc7006fc6c70603f70607f08f0f7b973d99de38f39d1ffbed051ae7a744a9850605e68707b0ce0ba403c9aed10380b21ebb0232873896f9019cb10703929f02b1ce8902fdf8063bbeaf03b9ab004095d70105cfb8870248a5d705ad8309ffde2191db074194ff,
  0xa80b19df06108eaf03039b9f0503e3e70e23c9d706ebc539f8e415e2c80288a80347bf18c40210bc9f01a6e6bb0622fce719c2a4061093e703fd0394ec04e684a207228f0601d70b0fce97708c9620a3f00808d09f0301f70601c79f030bb49f09069be704bf8d0a01e7870505fd877ec83b96ad,
  0x65a3b009c0a1000792a70538fcef0502dde0ef378ec00f03ff0f03fef9cf04e6c04fa9910ad8f00601a4e1b768b4db096fa6e7029c88ea0592ed01b7fae309049981df0106b4ff09cafb1212bf0687db0ce69b0a9d99298e88000182b89735f8]
def q10 : List Nat := eval% seedRows 256 0 v10 []
def v11 : ℕ := glue [
  0x990b81dd0bab8300058eef03178fdf5cb7e40119df7bd420fba50ec8c60392b1139eef040f88f74991d073a1e80584f1088fde070bff0819af970309999f12e8ed052baf0015c2af2eaa8807348ae70371a3e70419a8cf01b6deba67dac804118ea70802b5d6f70232e38f52b9880206ba84fdaf,
  0xc5f215a1e20b05cca702c58feb69c7c917e5bd0a07b593a7329e0298bdd801dc80ac12ab08fde31ae2b8079194be0106ef04ca0408d7bf0128d70a089fa70601a58ebf129e8615f8e601d8bba66dda04e39e02a1e502a601029fbf01bbeed9045ad7870402a70605e1c70496b2d342c180039bbf,
  0xbc0623fcf70294dc08d9c6f4083c870001f70b1fc1970b3cff050efa9f0f50d88f159cd30803f4ef29c0991403f7d750afdf0507b9a70602e7f7cf04a3c838dc8136d3fc0136eacf34b1a968c2900e93ed0601abdcf705ebf3d307f9c1d00393ab0204c09f769104f2cd9e0aa7c00893fb37fe53,
  0xb70701a7a3a715afb6001eacdf0bac810476a72bff800503fff70207eef740ddbc0029e1f7030186ff71bda110a29a0180ee030d99cd8f0d04f9a2f70401fbbeff32dc9a0002caff020394c702048dff11c7f601adeb8b4a92eb0205a70111c7020c84af0b8ff50ba307e3d204e4c04ef4ec4ac0,
  0xb7b20011a2ef02f1c3dd06f78cf0061aceaf0f3adf0675da8704a6ce8c0304c3b7010595a5ef0f8506f4c90304e1b0bf01bcb3c202dcc04293c40709f5e71e92834bd6a30403a793df0790eacb018fbeb157dc0037d2ef11f1b10205fcbf0502acf70005dedf4097d513a586049f9a0041d7093f,
  0x12b2b90729e70501f708d9a66ca916bbd10984010c96bf57d8db04028bd38f7ac0862cdcd91207b4e71520ebbf14bfa9629cb62cbbea2daaa80ba502cec7c20704808f4fabbb0f0dca970105a3f0e713c0fa6f96860ae8890184840194c9c06d96c813f1f14defd856bcb271d2ee0048fabf01bf,
  0x44393870412a4b73a9102609f6d93a20415b9ff01b8a0900220a7bf1f99ce01d9988e017fe59705f2e8f201bcc4034bcf03b1d00185ffa309b4c418d9e401f1f6891381e66abc9c003fb701c89eb618c43ec5c44182860896a40075958f14e4d414afc50368978702119712ce12e5b6068881ad,
  0x77ccea000de8bf04370320a2f707ea0584d103ce92b804c7bc06cc9de804d7aaa2000cdf06c6039306b909c0d956efc103b2f30307d2bf04fc940fb2bb36c8bb0a12a70a09f8cf0616c1a749bde217b8b1369dea]
def q11 : List Nat := eval% seedRows 256 0 v11 []
def v12 : ℕ := glue [
  0xb4c721f5df0b57d70ac9850636e8e768b83393981ac9fbaa0514d7000aaaff000dadc70204f1f70103f4cf0593cb0698d00fdbfd6e9bf40ac305fddb0b0fe88f0403df99ef081cadc70bfdd4cc04fdb4e50ea6c217f274d05dabeb01c7ebd9042faf14d405dc9e03ab8bae02b8cbda0a80d68ba9,
  0xde399dd3046eeb870308f7e70306b39f07ecba0709b6b701b2ca853ef089062a8cff01b6fa0448d3f70235c1871df481000296edcf01f50342a9bf061192f1cf30e363bef146ac02ceb20203ffcf0807bab70608aaf7090e8aff080ab4a71a8dcd0287e0dc02eed8e20bb457ea01bec30497ea27,
  0xb0af029feb228ea80188c28b060fff0811b28f0e80ed0783a98505ad840104e79776cd0494d301d3bb09d5cd73bec302028c9704ecfcd4076dfec706daf4030180d8ef0affe4f00b0fa8ff01a4cb0bb7be02c8cd30840c0518d6c77788d5050bd3bf07afc90405f0d70606b1f7040181f4a705b6,
  0xed05018ef70bed51d40487ca8a0209d2b897063a87020bac870519f3c7198fb10801daa4b7064c86ff0501d09702049e97030be1d702e4fd0b9b96000b998f04e6bc0211fcef7e92ec49dcdf0b35e70a0ea0b70abbcd0701db809f0307ff0711cac76ea9cd040ca1cf7db6dc33d3f9043bd70911,
  0xf80d18e7064baf0be1d50502a71049875aefdc0183d3fb04b7adb30701df0507b4ff870206c4bf01adf3890505a9d7041090f7068b8c01018087035798cf0506efd705e7cb01f6d0a604039f39e40c8ba13a91c00a0c87972de7f01a83ab010c93c756e8cc61d4f029a9800cba880505e9df068d,
  0x999ad4559101b7da0213fae715beb40957d72afcd915edd20501af83d702aedaf50702edcb8701c1a8e602038cb3af01e298f81285ad13c2b00189d6a417eed901d38ece020898af0181a6a2047fafc70c0da1bf090e9e9ce75a8d01bfbb0ff9a901b4e58801fae7e14ef1800cddce77a801b682,
  0x19870303d4df031cc3df02ccc0f2000e9ab708328a8f03c4d78c05f7f40ff30c0686870601bcb703c10385e405fdcc010182f787018e8480053ee8df01d7aed00605d6d70ffbb4890816b38f019fd407c0d9062c89f70c6b88b7019f9d8823aebe0615e98f019aa090004cef08c8f108019aaf02,
  0x128df8f8091e8708a9e50405c9a70183a6830a0ed5bf0691dc9b09e28aad0505cdf70213b8af1aedac06e6e09201d98d9929f48a030bb89f0ededdab018bdd8464b302e9e6820c87945c9e930103c8cf0292c6d10db8ca5ce06ca8f00d9ab8bb0101ca99cf01]
def q12 : List Nat := eval% seedRows 256 0 v12 []
def v13 : ℕ := glue [
  0x6089bf70304c5e70304df168ecb03deebeb0039ccc70c4eeaaf0202aa998f04d1b319b4fb0110f1871188aaf40a2bdf014caf15f5fe0103fff70725909f090fdbf701b0d1db080efdcf064c970605c088ff023fc3df0c19dcb701b3ecbe0203bdda8f0a02d693f70fdab2028084bb0efbfeccfa,
  0xa5f0010183a7097cdf0b0ef6d70a01beaf0ecea9070bf287029491ec1ef9a5017eadbf016283a7108bab01efd36ef48353a889012cd3870101d9a8ff0212a6bcaf0f088082df090f84f70b09f3c2d701d48ee20aca9302bfdeca1efa4bb43e89dc012de709adca0220d70001a2871dc1c80ad9f9,
  0xe802238f01cab99a0108d1f2bf09c3b3a6080188f702ac84f107068ce7080ae89706e3d4b50201e8afc70412effd8702e289bc0ae3b9a901e5baeb0c8bbcd80b96840402c4ab870aad18ccbb0303fff74be1c405018fc72af0910511f7cf030487e70698c8076fd09f0310d6f70220ef28c1db06,
  0x59c2c10501b9ddf701b5d48b02b3c5d303fddbc52ca5db0d21e9870571f88f01e5e3e00f97a50688ed990a068087070c87080c81df0afdea930401debdf70103caaf04249bb7038ae9ba01bcb943fdf30128cfcf02ebc0f90182fcfd198381043ac49f040ca1cf0dced21011d1df13bff303ddea,
  0x85021281e705dec5bd0e8f92f104aec48b0cf89d7dec018adf9b0248fe8f0605d705108f050290a736e6040ffbff0512eaaf0602ebfce77e85830fe4e54488c5409ddc0202b9cca70001d1cc8f0101bbdf021ae721fa8a020cb6c997087bff020f96a719d623a504109f044a828f5ed901bcbaea,
  0xb585010bb4af0984e9a3016d9287050acbe3b704eae78c459804cf81fa1381b206ba01acd4e204209387076dcf031f9fcf05569f000ef1870003b6a7014ccb87010197f70701b0fcef4bc9c401b1fda00da1bb0704f5c0ff030bef08ac85030def0625ef021982e70101efe704b1fd0120df870c,
  0x803ff027f870509f2b736dfcd820212cf14d28c19acd50be5cb1babd90dddc201fdfb8a0215cf8f07c789f12ba90414bbb718d1f0b804b4f7a4039df792029381f102c2a904c98c800650d70be0b501bdc9ad0a8bcbea0c99ffaa099bbc01f2bd8a06bda101f3f9018dd338e220f9f010d6d011,
  0x87011beda74c9304058280d73d9488010bee87013de1ff04d2e88a51d7b40ca9a90dab0ac6cab019a6ddf401bde2040bc087122db7060182ff03058eb70bac9e15d9bf092a97b70b4992a724ade30197f201f49ac501f8a6983aa6ad01ccb6ca0285c7c206b901d295d80ad0ad031280b703be84,
  0x1a4bda60bf8e37dba81013f84]
def q13 : List Nat := eval% seedRows 256 0 v13 []
def v14 : ℕ := glue [
  0xe703b3a5cd012fd7001be7047fe49f20d1b80d3daf025f89870217b4bf0287d4ab5bb7f50523ffdf02d9b8b30934cac70502a1df0ea397e801029720e8de0301d3be9709e6d6f00fc28001d780ba0de3bd1880fbb60209aae7072bbad708b5d30201b6ef029ef6e20116bcb707dd9c16e9c2f1cc,
  0x4299b70103f7288fc904fbaa007edf09e0ca01a2edc118b3b401aed30403e99a9f18978b15bf9ce1070190b70906b70117031ff98f0504deeff70403d19f031584c7040ca2cf02c8ea073084df0009c9df0f80e40507c0870311f49f628901f6eed80a33fbb70501a78f0113d097040e9f010294,
  0xc90a92aba20719a8cf040aefd4c70301fdf88f060fdebabf038a8fb305a2a0fb02ee9ea20818d9ef0215e6cf0401a0f89f0202d2de8f08bc9184030f8fe1e701d1cc9b1992da0ff4a816d89e0101cb970201fefed7189aeb0404aef0f7718d8b0183b5ca0401f3b7970701a698c71cbb33878403,
  0x7da09f0f01bc8f060194d9e703988cab0003a589d7031384b88f0ce1eab92d0d83f3052ca3872bcc9b0501d48f0403df9c97018acbc43ac7c20dbb93018e84fd0501d5f5b70203edb99702119ed70de9930255c2ef36bbb855fdad01b9b48a030cac86ef0502dfa39f02039af70695ecb903f8b0,
  0xf01ba6cc07f8dce1034b8c9f0defea0102d69f01cec7da44bcc902999e8401ead8f60697b1fd0ce3b201bbdab912dfb8990394abc001ab8a169ea2030dfff70304a4a48f01fd9ea40001bd8719f3861185f9029d888b0501c499cf040382e69f040f01949b028be20d08e0a7189ba5001586cf00,
  0x820de50802f584c7038ee6c308e59bf84483da0001cea39f23ecc2d302e4ffe9017f0557ff17f98a02028a9c8f10129f041f98d717fdcf090cd5c7020c88e2cf088fac03e0fc02aeab8e0311a1d087051cedb73d97d00102c3fed701088ccf58e6c20ab59bd4039cba8a05a8f11dd5aeab01a6a0,
  0xe89f01eab9db3fe00317a28f0147df3d81dc031690cf18e4ac073cff02edeb07c2b598248daa0010f7020386a739ddc501d18dc20101a78f000f86b70203b6e3ff199aa176dae95ec0bc2290ac820938ef0b01f7091fb8970160c5ff021fb7ff0de8940002f188d7060b819eaf0401ee9701b2a2,
  0x1d5f2da0520aaaf035ef3b70441bf049ed55aeddf0703e7041c8bff01bf8512effa042ccdb704de93e20c0236f4cf0001aac5af2bcfb00152f6df30d9a564aad401c899da04b8e6b20220c79f5eb59a0505d7067eb702fbd65fa503548ba70023f49ecf0e1ff6ff0926ee8097032edfff010494,
  0x3038ce7012bb7b5c705cfa7f37edbc10631cff752a4eb000e87a707fe07f193051ba7ff05c7ce]
def q14 : List Nat := eval% seedRows 256 0 v14 []
def v15 : ℕ := glue [
  0x8dca16f4a001bfa501bc87da0df5b204d186da0003adc7970038ecc70a02a8ccb7021af72193d40701ffff24bad8b30401ed9f0121fc97070180b0f7011ebce7010ff1d4af01a18dd403e3e001039cd4ef000182df0ea8a00214c883d71f92800eb30108a8a3c708bdf7f80ccbe90121edc1a38f,
  0xe10107ff3b821491e119a0d1b80d20a4b701b3ee0158f18f07d7a802098b8f8f02969bf0010484f9df7caffd0902a71221d8df06049c870710a0af0301beceef0112faef01f0990005db8f970abcf8c20b3887bf0015a1eddf0147d9c7048cafe304b0a7b201e587b0018bceea49c278d48807b5,
  0x383cad001e1dfa201bb91007a81df001f03e617ed63aa0235e58714d5b10009def7033ec187047f9fe73fa0a15e93ea0325bfa9a74aa42586ea2291b20108abc1b70528a8a702fad9010297bf870236928759e9c0012a8f018483040489e7030a9cc89f259dd90304f3a0df02b1d6c370a8ed1d,
  0x9fbb029fb905ffbfe106a4c8e00281ec21adac02028aa71481c7d61caac5b10403ceff48e0f20fb0c5f403d7d0ba0001ba808f02c0f9158390f912dcc9a1278cb402d9c080043384cf0a0d938f1fa10626dfa73f9ecc0801c697588594049ff69131d18900039bff0302e3cdc703dbb2c82fe98a,
  0xa704a9db0a8298d407a490b01588b101fecc80018bb2fc41980404bfc715e680042ad98723de4b88b423f2af0202a700029fbf018fcfa16bf7daf905950329ddf702569cff1786e31496fb05beea0202d3df0a04b790b70114d8a702f6e30ef99cd10101b2cfff2fb4e6aa0014afb4df02a6e302,
  0xb70f9d061ebf2cf8d84fd190100ae9d70005b1e7d7013cff0182aa01adfbdc01b6a7810202e6971ee3920201b6c0ef003a939f0105d5dcef01a6cbf605318f0181ca0e83a70504e7a7ef1e99cb03b3bbf305e6e6806ec5984ebad044ca93b1038f8b900380dc010a86ff0dd0aa0a2bea870b7080,
  0x95bb0301c8a70b01b6a7040ea9e73ab4b10304bfb2cf041995f70506fee3ef0301fe85f76ffac80041d7018f9499012fb09f0505f5acef0001bed7ef0804f681b718f2cc1c86bbb328f79004a4eb10a8f80685f016f7a4d23cc3b933cc8bea0343d9cf2f94fa108ff3043cdf014c9b870203f483,
  0x820349c99f02099dc70202fcd702b2a1f00111d3e70296a3020cc488871ebc8402ea98ae02fce575a4d402c387c457d98a3caddb42eac00186cdc80ce9f88419dc01b2a0c10319beaf04e4b6e30022cf9dcf040b9f4db4831120feff098fd0c9062f8caf0101d0970022dcaf2c97b6065fa0b714,
  0x1897bad00013a2e731e59516dfe9e006c6fea062dcf10103a3b89f4196ac01d690]
def q15 : List Nat := eval% seedRows 256 0 v15 []
def v16 : ℕ := glue [
  0x687df9f0ba4d108cbb8fb030bac919f48b9f10691e105b2fce236bdc901f8f19807e0afca66fd00328ad70222b1e7050490e99f0a15abfaf7020398e704c5ae8a051fd1f39705ccc3b809d6c0800185f8b91a968c05c594900131c70228eec705069887014ba70201e49716dcfe013296e9b7af,
  0x80870202ad908728fdd8040196b6ff39f7d301cac20404ebaadf063587e708ddc4cb0c0112a48719cff302bdb2ac002fc8df08b9999906b6fc950016d1df41a18193079b92800acdd404c59001f7e38a058181fd09d2b8f10067af7bd9ae0635d6ff6391e8020385ef0301abf2e7031b81c8b700,
  0x8bbfaf000398e71899c104c1fbb82394e481017bd4f7000588839f0501bedc9f061ce483cf0139f70135afd4ff05f8fee004c901b093f10302eba0bf16d19b03079cc5e701ca808905e1ebe304a9ed9b04aeb6a10135fadf4baa048cbcc90008febbaf2b92b58a0206a9bba747dbdd02a60108c7,
  0x8ca49414aa8236d8f204b6e4e13f9dd7f1080181870a02f8970457c8e701a5f5820549970c21e7df0819d1a705c6ae89080f9f011ff0e7169ca4fc0703da9f0c89f9062ec58f0002a6de9f0308e9c99f1486da9a01aea4b202a40c9981f844e481e80001c3870925b7ff0514ee8704e7b6e20018,
  0xff071f9d838f0c41ba8f0d27ccc8af06cfdff21edaf2000496b70cf9f03e91bc0307a7c3e732dac00103ed84ff031686974bf6eb19a59f000181b70a3dc4f75489ee070384bf44d48219cc960105fcaf03d49a8205a4c79005bfa88201edd4b129a1d902b6eeae09ace0b335b110df9020c79901,
  0x185e3a467f0c816f5fc0741a8af4ccf9e03cbeb812089c4019f80fe0807fb8f083a93ff3cac8a090183a70a43d8cf0b08bcaba73db8027fbebf40bb960281f205a0cb9e01a0909e0006d0e2a701aff2b405aaa6ac041ecb9f019ca2c60001acb70203df014994cc871601c0871042bfff081fff,
  0x4ec8e00004f2dcff2593c422c0b4fd002baf03269196a70537020188f747e0ae0283bca316f8a329889b0683d8f10028a5ff0214c98f0519998f870002a2fedf3a9daa06c7bad229a4eab5012291a3b715d8a6e801afcd9c29c9a1011f8bb4af3782ab9201a6fead08fff109d081e00202e48ea7,
  0xbaaf05670204c2d72695aa002bb5c7af3e978b043fd7024781970898e0a50001bc9ce7020990c2ff03f6aff20188f20188f5e83dc4f41fc6820ae5c5c07af9e003f1abd001beae01c09a02cbc0b810ec830425edcf0004f7f760ca990299019781c201e6a8dd6082e80b9bb5a20224b2bf239be2,
  0x4019a97000294e6c70079c1cf0010d0dcc707abd0ed1146c7c703229ea70503fdd7038a9b0419e38f000195939701f4808208d2c6ed0317ddc8ef031b]
def q16 : List Nat := eval% seedRows 256 0 v16 []
def v17 : ℕ := glue [
  0xa1870a878eb6012fc7e70201d1878f59b4ee0019a8cf0103c8f3c702befad10041dee9b718a7b69802e1beaa0796e0c94e8aaa110aef83cf018fd2f605d8bf890024aac70488f1068899e904bb9b90019fd89504c3abe80322cea70301dfeaef18e23ff232e8eaa801e2aba67ff0f049bbdbc7d8,
  0xa3a0006189f6c72199e205a4b20201f684ff0a8ab50304bbd7071cf2fae7000ad094f701d48e50dedb3d888cfd13a3a5800598fcea043087050887067c870033bf042381e75cb18b4df7db01cef433af9b036ca701929d9f0601fceb877fb2f101eee98e0006badda70802def9a7011697040ac5,
  0x1beffda800101f29f03b6b810d089043ec1e701909c921d99d352c4a901ac96030a94b708a1a78c012ad8d7042caf0c27bcf701f0e301f6a626f0ca002b859f011dcfe8df0801fcd1b70153989708a3f78a002bf0bf4e98bf80022dca8eb703a9fd8845bca50204dab8970ddb91c925e2db05fa,
  0x878503fd82fd0d9ba28a40ccfd2fb89b2dbcc490659c82e001274dadbe66f10901a3b7012bf3df003cd4b70229b5ff1487b69201919fb006b0eee900089785ef06bf91be01c49803dca003d4ca2a89c635e7830e18eaef3ebd9001738702038cf70028c39f068cbd006edadf02e9d59a18a486b9,
  0xa89d06d1bbf157e2a926a6f1d367e393be0459fe972cd4a97dee84040981b6a76ac50259f1b7041ebf49a9b30355cbbf0115d38f06048ec4970a8591b1029bc3ca0146d59740e3f30a17888f0714fcff2fee03b79002f9b9c0020bb1f5c77785fe02890110fef7078881f302bacd882fb0a2028f,
  0x37ce69f0613ebff03ed909636d58b0e01beaf066292df2b90860303fff710cff10101ed9f97070690e707e9f39e00048bf087067f8d9f0001a1bf43a801cc8eb90053d9ff029fb908c492ce0302f5e7025aeabf01019db6f731e59337e2ddc9084dfbff0dc3fd21b6b003ddab06eeea05d89148,
  0xd8f9f70ccef6ee39a6a2048ccfa1058280f84d92cce90304d887038e027ba4f70004bfff2aaecb1fe4910b1fffff023ebe8f03129bc2971263d7ff002ca9ff03c28069b7e063b881001fccb70801bfa70144bdef001fffff012492ff17c182089307dfebf40859cf0902a9dfbf09beda0dcce190,
  0xa3789d75de4e53be1a2ca06c5af8a060281c997027ebff70004b5870209e0ef0501b2e2bf05c5a8ae61c8bd000febb3df08f0a6078fc1e60723a702bbaa860805d58f0127809f06ea83e90461ed87000499db9f20d59801cab08e20aaab01e8ade801b19dd80a01819dbf00059fa7bf03fe0202,
  0x62bb9afb70106b4df62fd8046eaa2a90403dff70babb6b804beecea01f092c90ef0f49a0064aecf030bbba2f7048cde51c4a4030d96af57988430dbd1de002c80df4183]
def q17 : List Nat := eval% seedRows 256 0 v17 []
def v18 : ℕ := glue [
  0x111cb95d7040fb7b7e710d1d001acc1c00003bfe0ff070de70109abf7d705c68da806d5828a0aeccda216e6fcb92ef08402a9c9da0b89f8a101fdd814a2eea802e295b00336c4d700019cdef70faa98e00b9d95ae0c84d0b408f6c3a442e06995e4010193eea70103fcdf030bdb8f66fdabca8d,
  0x1099c2f20246df07d8c4e80277829f1af9a30106b1c70137b7ff08f78b8a0770aadf0511afd7cf0190ee8105b5d6e90010baece7010493cf0001edb0cf5ef0b30acfcdde5b8eba047eefbbf700018ae8870199bf8a0fe3fb0301c8e70481fc64c3a501f6bee30008e48abf03a1ec8d1cc8802dc8,
  0xff000ec2c705acb109cd82c901309bc5ff0001ee9709b4bfd34589d7fa0398cb800abdc8fd002d9eabe70ef5b19a02e8b10060c7016bc8e7df0db6cfe405ea94da17a09efd0206bfc1ef1bccc208d4c8e807c984f501e1acd907e8b7d912adb9e155f8bee865a7880c98c0f00125d99f01dfd5e2,
  0x9ad109ceab06f2e51ffe8e0152b08f0301ffff000384808f027baef70c3fc58701838d0acbf5c00794830238d3cf0a7d85ff032bc2be870613f70701daa77cea9e0201baaf8701c394c00701b59daf1eff8072bee41cdeacba49eca0078786f921dadcb9000197b38bb77801e7e102dd910262c7,
  0x9f13089bdf0790850977e3af023ec4ff034eddc897080df6bcaf40d6f146a4d3138184ee0483989057a0d001f48ef00201ffff37eaeb04ddb14bb5da01aeee8a07a4938415da819204ddd3e00404f6d2df0139abaf0bae8efe0206e9a5b757db028957dafa000ed5bf0003aaeca708f1aac07ebf,
  0xf9043fba8f3a8df8086388bf1e958201118495cf0001bc87a73bbed90102839f01d9ccde06da918e02c1ca02c9e0ab01c4eacd01b98ff1050da4ebd7058ff20102dfdce7010b95eacf0002b4d58f0402c9970001afaf01eadd0001bdbc873accf90b01829ce7050190addfa70645fff7083eb880,
  0x1bfe3af0003beebff0dc9df88030f9f3beb850051d68aa744acd3ee29f697e60053ef04cabb910ca7813edbe8836e85aa900185f7fa0601efbbef2abf8612e19093022592a701c19ff804de9a9101c193b2019adbf95ec8d10228d0ef0007dddbef03d09d8e0101ac948f0302c8af0301f2d719,
  0xce7b6b916f9d3de08afe0f01885f7f8020ae9ddaf04bafe0506b7ecaf01998ed90582c1f90d8fdea00db7d7da0d96e00afe8d099ccca6018bb8eb06b78345c98f83004ca4fcd7000fff037b9f7982c30ffb9d74eb77fe96048888f0000c9bbc8740f28d0792ad01018ade9731d7d6fa0223d705,
  0x29c9caf90a06eea707c0d30326ef0578eaf70911b78f0647a9cf149fab083de5af0105bcdcaf059d9dbe08cef9fa048cb5fc05c790d829eadfe20a029de7010ddecf042fffef0355b1b70002a1df023ddda703f6f4559bf4c801018d839702b6aaf1]
def q18 : List Nat := eval% seedRows 256 0 v18 []
def v19 : ℕ := glue [
  0x9cd803e4d85ec4a2cd2ad88a8305f6d5a905bf84910da9c9b005018a93f7029d90910213c0e08f02a6e1049aebaa41e5990dcaade1018bd6d80108e4c4cf0213efa69f0484daa303a09ffb62b2aecc0602a1a70cb9def10d06e3d703bcf1c8028aaeda0bd8e00bd8a58805d7d2e60192d4a7ee88,
  0x104dcc7019feddb01ab88d98806708f0502f8cf0025e9ef01c1e9b9001892ff0197efba4ff7d61e9c910705f8e2af0103ddd29730adc101039f60cc02b2d88109e2b18055f9e00108e2d38f0880e3035fd70102a0cdd718a5d801058fdddf229c8fb10b01ffb0c7030c8fc2cf0111fdbc9f12f8,
  0xf61084b2ab0101a8dbbf0202cf97034beda703fff65380fed801ac8dadb14bb7d3ba052af195ff02ca815bcba10be1c7e633940450d5f0a75fc4eff9013ae4d7588afa0180d4c20daee991029692955fb28d03e8d601d4980002a8f5f73bbc9af001fd84a10fb295d80298f2ea01d6fdbc47b2df,
  0xa88bb2045ef0b734f2d902aee9c0029eeb8ca60201a0a70109f0872292be44f0d001fd82be0101e2fa870120abfcb70115e2ec970219d88b8f0103c6f8f7249bc14788b60790ec01a4e1fd0053df0601a2f7bf0188d6a203b4a3f38802c985010197cf05b301a5e0cb0302a9c6f701ecdcd13fc2,
  0x28cf1850eb0a6803ca6b801bfa8f5f022a6f20703e9d8b70005feff0114c5b4d70401ab96af3fdaff08b2decb102189baff02e69403018ae2870330fc9f017db9d70302b180970160afd701939bc901dd88e617f4bffa04889bd905c6b802a8c1960dcfd4fa0bb1bf95011b9f8edf02baaddb02,
  0x182998101e4fc5dd1800ee9baed0601b4f0ef0d5da7bf01f1eab504438ca7001bb0feff0101fac3c70301bdbd8706c3c48e02e4f5890b04baff0003cda7048898b30701b7e28f14a198d60db0e9d90012ba85b701b7c58009f601038b9fdf0171859fbf0146f6870101b497970ae8e15ab7d8dd,
  0xed870be8c9ac01b8c99805e6e6d52ae1b5a80ecccd9e019ea8bdb501a5dfe10804bfff030f081fff0201bd9fff42bffc0307bfff0101f5fb9703fff60324a68097019cb1aa0357ecef0023ff0802d4c71bf5e6020382bfdf3eb991010fff0404adef027bc29f0102fec70608fbdf0234e98f40de,
  0xad086282874bcc9e0166d2a71885c9a302bd86c02fb1c7e116dcbcd015fcb50342808701848179eca1fd0d8fc9e20101c1fdf70341df02c5afea04f3a0dc16ddbd003f000287cae70509858bff63b1851a8d93e10ea2fde1010abfe6af01018187010b9ec70998c0910287a6b10305b3d48f0561,
  0xf79106bdb78326f0b0ad0a06c3d4a70148ebaaef28e6e3d402049caf0101f70102c79e870231d3fae706d8d9d003dabcdb0a90aca96cc4e80020e6a9f757aef50901d4b5ff0064a8b28f010394ef01c9bcf809a6d1018ce581d8036996ff0393a1021fdd8f9f013a80a39f1ae6970706c701c6ae,
  0x1d7c5f667a4d15cd59a02dcc8dc0898e6f907c7]
def q19 : List Nat := eval% seedRows 256 0 v19 []
def v20 : ℕ := glue [
  0x190e7028a8bfe0129d19c8707cdc7a9032fc5df0196c5f81486f211d7f1980303ade701d8baa603089b9f22de98cc005de0d760e1d3020bb1c88f000187a9a72089c2a21ab3eae001de0406eaaf01bdbed60282c9cfb00201d0e3ef3990b9d50306d0dc8704e9a00002fde4af0201d3838cf9bf,
  0xc7f5f80409d1b7971bd88f8914a8a6c802f895fec002f7b8ed0fb1dbe61cf8a70001aecf0a75abcfff0509e88f4dadde010190c2b0cf07149ff5871dee5bf8a1c317bdcdd905cfd7dd01edb9f3e004bedaba3a9f9ed80db4e1ad0bb49cde0005ab879f01f4bed6e01988d8e901b48eb661dead00,
  0x181909701eab106a0d101b5e6bd02b2b1e506c5b024db97ad1edcb7f82facbfe504c3c4a1030194bacf03ba62acf00290a1b1b5010bbbcf0002e2dc8f059ddc8c748be51cad0216ffe387020f9f007ff0e70372c6af0188c5d60357858d8f25ffc10201d6af08f5a9dc030299999709c1c6d301,
  0xc2e702f3da9001809a9c082186c88f03efcca0048bf20de6ff9205a2bd0895e3857dfab005aca0e912abc58907edbee927ec0220e3e8df06fda1ee029fd79df60703fff7067e8087087d8bf0970803ff1fb4cf0143c70801b8f3bee701f7989101a7c2f02080bfe80ff18cf02586880598fce403,
  0x483dc801ececab863b09fc20b96be0288248cafa0010f88ef01e2cbd001a7b4a39c0185c184bd45fdec9314ffe38814f7d89c0186d3daf20ab5c101bf9a98c9028287ca34fac0950203b6a7028faecb01a39d930490b3cb01c9f4b9016efe8f0116a4f5ff099db05886c00adced1fbea80102e5,
  0x91caf11025fddf01018ba6c770b3e801abe1a88504049dcf1e81be8302e0ddb5029ac9a96ed8dae11198f5a807bc85bc05bda6d802b081e804ae9ab138b99be8019a95d40196a3d616add20512bbb3b705a29ac3020188a188e7040288e5970196b1f5e50cace7000294fad705b7ec0202f6b587,
  0x782c8c60605cca707ccab139c890a96ac01c7ee91a90393d7f404afa37696db0901fea48f032c90870021cda197020f9beff71dd2fcea33dbc0f8092d93f700018289bf037096e709b7fb0306cbcadf07c4d3b80589c1b00f8fd1920e80ef0305ccab9765eae9be052ba8cf0452b5df79bcd60f,
  0x30bc5a701f6eaa80106879edf0007ffedd707abef9c030289c9acb701facda022dd9b914581ddb1000390f9bf6daf900104cfe756caa83fdec11a95859a040afd970020ab9f0a09c6df04938b8802298f80c70202a696af029aea9d0fd7d888031094df01f6ed880aecee9a3efcc7800181ad9d,
  0x29ae5af16f1fce3029af8d90401a1a8abaf01bdf1f08603aca3e21d8198f003bbc5ac0107fab4a736e9d97ae5e10199d8eaec02dbefb2d00601dff70303f0970ea285012c8df70344e99f01f9b8a61edec504e7fca80102c1c3bf2ad4b6990314dde3ef01a5c91cf680e306d1a9962ce899a8,
  0x1a1acef0bf1f60197cc840001affbef0103e6ff01c99c950576b6acef0104f380bbb7]
def q20 : List Nat := eval% seedRows 256 0 v20 []
def v21 : ℕ := glue [
  0x401e6e39f17f1e50602df9caf07b4f0f108dbe3be0101e4f9f726928af8081f9aa7974d8be6ab020796f4d70187e5bd45e3b502d98c9c039aa6910701af96bf03a88ea1149afe0208fadca762c6e8e805fcf1f9f30004f0ff14d602ce89800d97d703919ae502b0f792249fa7d402cee796938c,
  0xf5860305eff704a9cacd03e8b78c06a5b99e21c1d4c10198f0e81005daaf0022e1d77c868501d9e38a022d9786df02effaac1ec0d2cc007789b701c4e1a802a7de0001fb8bff37f5c8bb389cccdd0b94ed0301beaf34f98bdc0001dbf70291aef20202dac1c70781cc9001b99d84e0038997ed82,
  0x7eca3df88e50fec014ded739acd61dce90a666d28f0b06f9c0c738eec9d518d38e03e3b0ed0043bbff12c1d392010984fde723f3f4dc0bb6fdc5012fcf818f05f286028a8507048187020bd7970202f58bff0001b7ded703b5c0d90284f7e5d1000199e7969701b1b78149a5f31cc9bf8002ffca,
  0xac11dff9f30418b3b751d6fed914e991f102fd84021fe2dda70294eba1f10602fcbfef7a84901301fc870541fff741fffc01fbf89604018ffdcf1ec2a901adfbc60303fff7023afadb8f010f8c8e8775a8a9498625ebfd03d889b605f0a6fd2ef8d4024b91d702f79901b7ef8603fff6023ed88f,
  0xdba6f901b0cbaf850118e702f2cfce1d95bc0001c48287019797b901fffe0f96cff927bddbe0018cb18ce002c4b18a0203ace18f01e8ebf6a50694d8c126ceafa00408d3f2ef13f99d955a85dd4298e2cb0ec7d1f9001893c3b713c1aee10284c4ea228293f106f1d99223dcf4089a92f301b4a5,
  0xf9f305afcb840018bb99ff3cd3aba42cdbd9e10465e5ffdf71a7c7f80f92f8c50af1c1f005afb99c28a1e96a86b6ae01b3a2cb2d94dac823e98dfc059a8ce0030395c48f081ae7b8e7070394efaf0401ffff16dbb50701aae8f5cf0394e81feff7fc02a1bbf10701fcfca7bf01c494e025cefe02,
  0xb740eb95880122aa97af032e90ff26b1e6fa0518d29ac70030a3d6a70004beb7002bb6cf0002d1fe9701c3dae102d38ad80189d99bc90592ad06e1de0404809fd48717ede4000295f6d708e1e7fd0237eda98f0390d58a16cfa4c301bfaee82c80b48117dca125c885043dd89cf70bf98bfd0293,
  0xa0cf02029791e8cf03caf49107e394d829b7f28e2288d7040b93fd8701a78c8ef62997c5cb03bee4ec05a4ed8c01d2c9a503efacaa90080182dfc1f709bd908401d694d9278ba501eaeac13ad2e6f60cce83a868c2dfd0038bf188e301029f6abec001fffff801b1928a12c3f815bdd00203b4f7,
  0x10eace701e7860b01ae9da0ff000283a8cf01dec1e801fe89f50a97fbec05d280ab72abc0299a89810303d3fd873bfcb2b8758d92d60106e7bf13db868e44cbeada04c8dbb0f234ffcd01eaf9dd1cf4eef00503ceff010380b9871295810601c3b7e5c72c84a023d5f4cc17f89502029fbf0017,
  0x1c490e30397afb8049da49eea1107cc871303e5d087010c92a4870010848721bb930301fbb39703e08cca2a9ff1ab04148bff01ebf3fe0403cf9aaf]
def q21 : List Nat := eval% seedRows 256 0 v21 []
def v22 : ℕ := glue [
  0xa0accef8f0408919f04c49bc7c40201fdf5fbaf0401f885870202ec8681c70007eba705e9979804f58ad17789f64ae3ca8b0692c396098d9c803cfda658fe8903dafb01d7cfc35eadc80daddba004c0e50fbad90004a5cf9702a183ad479cd88b0036c8a8c70a89a8835bb8e5c003f0dadfdd8c,
  0xf760f3c4f2069885ee04eee6a801c2879b0338d4d706bf8f980020f89f01ebb1d80105d4d1af18a7c0d4020495bb9f040beec2d73fc6d40003e70703da83b70003fbe4f7010395a59f054cc8f2c72c8892e5068ccd9c068d879e05eee5a52f82e2a4040488e39706ebc9f926f8ebc302109aecef,
  0xeac460a6e69010d782ce69a8fae801bbcdeddb01b9e7e002db9f8c0125aaf487048d96930104c7b086df23a4f60503c491e70eb880b136e08cfe08c7e5029dcfac0c03e6f9df02d7f69801cacda1e8000cd2b1e701a5a3a20491a3ac0382f3c6e902919791fe01a3fb82b005c8b4b4fb020698aa,
  0xc69038def9d2032492b708c6c78001569e91df4eb4c80c9882b031b2b9b845b3858801fec0ac34e1b1b811f194ed4fe1e50003968591cf2bd60208d9a739f60704de80bf0280dcedc60106a7c48f0401e2dff701029dbee6af0002bcd2ff0701fddaa700049990df0202d5ad91b704b1dec144ce,
  0x8604fcd105b1a29ac90427e4af04068f9bdf0119df01d9a6a80717a3a707fee4e40401adc7041ed2bf16dac7f90fdefc8c010def07c4af30ef9abd0a0182cf8701b3dce5178da9e50310edfbb704acfcb441bd8c36f6f1e30ff59966c9cfe40514e7a7df0bc5ce8404a5c98ea802e1f59401d2fe,
  0xbf8e0203ff18bbd80ddaa4e1830b8b83059d0220a49f08fad791058af3d907e580ee0cfff541f9e7e3011a85a702b8f5c30202c09a874fc8d201f1cdbcb8028c7f830009e9b3f0df0496a2eb2aceb7ad46a0dd0689badd930172becf08dfbfd806c982d60016b3cf02a1aedbf60bb793fb0fe6f9,
  0x1848abf04fc95cc0203e2accf68bb7094bd8b042580afe731eab9f00183b0d48e0009f3f9cf02e8f0d19506aa909bd801f3f69d7bfe890a10c0870a05afbfdf02a9d5fb042bffd702dfffa806b494ab3885000ab4a705d5e18d619ad18408d4f1022cf7e7c744ead79875b58bd402f8a4e305b7,
  0x1cf979b041ea5df0da4a0931abd99a50120c4cebf55ecae9d2db69e08c8cf8366fb0ceeb4d60049b8e1b70311da8705f6a1d504079ecca70483fdbfa001a4add002b8faa7a13f9083ad4cf3ff000682b193d707cffe54ffea9509f4cb850328ccf3f7479782a31aa893d805eea190128dcafe02,
  0x2a3bf9901e0c0cc0105f3ecaf018ffa94be020caacf43c19530b58b0dc3b7000bd9ff1aff9f04f3c5840380c4d10014c70be1d105f1b5980189a206fef6f00002b3f8a70005e0ceef06edd4ed05c0aaab093bc583ef0807ab959f059dc190228d000394ff8f6aab84c203f89c021fb8a70003f7,
  0x203e6bc8702039bff39898f85022783fbb72da4eac43c868af90190fc8cb40016a383ef19beac04f99b99e6160705f3ffff07ffdd]
def q22 : List Nat := eval% seedRows 256 0 v22 []
def v23 : ℕ := glue [
  0xcac15592e0b90ab8d1981fb5e5bb018ca798a05bd3c0f927b3ed05f1869504178cb70e85c10002f8cce7012be5f7029bc1db02fcaee3087df4aecf0284d3a4ae57ff91028c8ef60103d1bfd704a0a5d0fb10f186f50b8796d001adccc4f223ac9dd422e7e383078c8bb4010c90af068fe1e7c0f8,
  0x606cbf2e76991e09911fbcddb48eb9fb277b7cf8804c1f7be9401929f8a7bd0a5c657d6a0ba10fd91e22089e7e311acc31a84de935cc888ba06f194800309eaf0870d039bff0235f3d3cf04afeb8b09099dbaa70403e69f0202d8dc879704938b3991b586052fa2a70405fdaae719c2a603f786,
  0xa4e72abfbf9d1c98face4bc7a1c10006d1d397001ed3e703018b8488cf08f787fc00089780e71d81d2ec01f3ca9bf6098bbe1483fe03308aef0604e18e9acf0398bb8ce006e68395000fc2c4f709a6e406a0bccc1aaaecb00657de9c9f03b29fe943e995011e94b5e701f3b473f9eb8202fbe0b8,
  0x67bcb6ac67ecb2b815a1afb00001a4feed8f041289e70a908998d90005e180af42c799be0507d6c4df31a9c60003d0c6fbc705b2a6b6aa0403af9da6ef15d9959d1cc18c0718afc707b4f1a4cb3eee8de501bca8bcf67bac8cc602c7c9cce505ebf7a9ca05eaaae2010ff8e7038084a2030188f0,
  0xa7f2043c8a9701d9dee61de9909d040fdbf7094da0870006f4c48758ebbfa101e4cd0203c5a0a703bdb1e50707d5a8f70003dbc7970803fff702d8c88b9603fe3db2900795a9b007dcddbe10afc88e3cbb8d0cb3d4a553b30002b6f69f080591f9f724dabba2269afaed0103f0f39f0303f3d8b7,
  0x3eac8701e3a08d0610b4ff0115a0deaf5cf099019599fcb93ad880bd0510adbf088882cb0489fb802bfed22dc2828201ccf18b991fbfcbfd208fa33ef0d615bbcad40984e6b1b0071e808709e9bee2eb07adbde801ee91da01b48793da0f9fbeac0284a9a8d80301e188869702c8ad8808d9a6,
  0xf8ea027287f99f59b8cd030bdcece7010394959ba71ab3d9dd0fd185053a9daf04cee17080e88604c490b50c88b3e3c15e8fcb1fa987844abf8de403a789f78b0006f09fca8f08b3c6d601d3bbf9b002dff2178de902299fef010dbae2ef13999dc643c3ffa20be4e1a113e895ed07d99c29849e,
  0xfdbb29b6a562d4e6ba45b7dd0020a2b6b703838cf4f847b58402cd9906e5f6a307019cb8d70403f8abaf07caa804b9e9d903f3f4aa06adc0e5e601f196f69319ad9a950587f9f304d7f2f6029de58b8201989af7bb6ed98ad00109cfbeff0597f0bb45b3ad9a0997e6bca318f4ea19b5bb3324a5,
  0xeecfbb0281c391ad6cffd4c105ebdcbbb108e2d0ea03a7b0def514ec81c05f9fcdeb06c64aeda21b9ff308edc1fa01099799d701fdfd9ec202c6a8d3d801b7afb80306ac8ba697089586e60073c5abdf1089b0d533e8a50102fed1fa9f0208828ebf024ded8f055baeff07d290ad0230c3c48712,
  0x11fcfc6870a958c9f834dc0bba105470413f1d71f94f70985b6509cbb01afe3bc09bf978c04b3b1b40106b0e6bf0393f9db06f983ae09c6dbde24c8820283b7a7fa10c39d02bbb0aaee03fbeaa30ab1ba8111b3c58303128de709]
def q23 : List Nat := eval% seedRows 256 0 v23 []
def v24 : ℕ := glue [
  0xb0cf07b2f5d602e9d9b905b8ebdc5fa1dc9602dce8a48e17f3c6968b02e0be960219eccb970048c9b702fffaaa01908a90ca53fac8098993219cc404b0c9f00585c7e601aef9ac03e386aaa20183820157d7001cc0bebf01928dbfa1129e9ba4840cf7fcc7890204f9e2aeb72fd409e8c4eae5fa,
  0xaa960407d6879705fdb0e238d9fefb01be95ebc816d78468e093ab4582fecc12a48fb90c969dc23df3a4f901c8e78bfb06e9e60694acacbc0ca4ebe79651acca0211d1ff08e7d7f807fcd3e10681fed600049cc5df08ecbad63193dc08beb98001c0a2c3e103b8c2bac919dfcbf006aaeaf40a5a,
  0x25ddff1fbbfaac05f7ec9a2aa6bbcb09d1b50330dfa7e77dc4a8aa4bbaf18e05d3a38d00158edf01adb7edc8000aff89d7149dad18e4a9830782b2f0e204e1baa910ee93e001aea3d905d8eda89c0284bae3d00af7d19ea910f78dbe1098c1c8019eec839d01fadaa201f3b38ba30123b7d0a75c,
  0xa70bceb8d01784dc8b05a3a1fb0204b598bf4ce8f58a02c7b78ef4000aa5b0bde70310dffee70002afa081a70c6386cf01c0eaa90ac6fa8d058e84f443b3a503d08c148b8d1ce59c0dffafcb17e7bbb20762bfc735a4dc0ef48af402b2e8d40196cabbd30491fcda0fcfb30f9e0001dae4d0ef00,
  0x23f5950a198a8f33d38966ac4e81b20bf0f5ae0690c99c03cdb601ce99858404c292ee8101978ffc0187b49701270009c7a0f701f3fc9c08e1b4dff3448c8e1eb1e66ee08ae40282ddc18a0ccecbcd3a8ba0c203899aa60150dcf0af030888870bc999027ab9e4e752e38aaa2d9b8cd90001c3eb,
  0xcee4e55abdf29a000687bbb707c8ceea01d6d7fab11aba950501c3bcd08f33bdc13fbce2f015dc9ce32bdde6950896f194fb02d28cd2d20310f73dc4df9303bd83e7c202d994c3990677fceee70006b6b2b8cf050d9496cf0105e49bf707e8a8cd9201bfa692cc01f694a48802988b89ec2aa9b7,
  0x98c99d33abca910de8ff869101cf84c8dc06e292a90dca9dec06038c98b6e7080183fedf0baf82a5018fcd97c40302a3bad5ff01a78d8b14fa8710bbdead0010b9a8a739a2b78306f6d10122fbef03e7abbef024bca80bf2f1950fe8ba9cd40001870ce4b3831ffc82ad0ccade8b48bee5c601a2,
  0xbbd13ce69ed302a4818ea402d9f3a3d1018287810fb2e085aa0191fff5fb0cc1ffd50603a28fef0b0bb392bf078f9ae1dd00098afb8bbf79fbbae00157acfaef001b9de720bfdf030eeaf3bf05878fe9f541bad8ce01c184fad926b4e10313b7a70eeaa7fec905e1b4af9c0bbcb0d163b9ebd424,
  0x1ec1e8ca0490a0b7960384a2c5e2000be38e8f299482c01183e3aaa4011bd98f0e88808559c08c3182dcdd0f9ddea006d3828003c2fb01b28b868c05c784c3fe031ad2fa9f0cbcc9c318aebeae79af9518e6c7a478f8ce01a494abc20eeecabd4bc3f002f194f8ab032fd2faff0299b5ca9109ea,
  0x2bd3d0b101a2f4a4d42889d8e90fe3b4da6cd20ef9b68b020182a0df1285dddfab091fffff0510bffdff07a3ff860307e7fba6ef0bc780ebc41a9589e21183a0b30903f3928702edf5d3da05c68dee7e999411fdc3f1058996e011e38be26fdaab]
def q24 : List Nat := eval% seedRows 256 0 v24 []
def v25 : ℕ := glue [
  0x871092b6f3018998c3c30e92cbb3f11ac9ef030c8ba4de8703b79894cb011ce7dcef14e0bfc40caecfdb040f8af4c70508c4fbbf6383e0f10fb4af9130cff6f90fc5d8fb0fd3999b030183a7060d8db78742a9ad0202ce8b8adf52f6dbb327d1e20fe5b6db01dee1eea018bf8c9e10a9d4c1e7cb,
  0x9d7dca8a9b007f0d80bcdc01fa9dab8c02cc88ede91cdcdee911b9d2ab050193d8ccff6ddbca12aedf85c30020b2ff36050188f728dbf3034ff70679ffff0cd4850df790800188ee9238d5aaf001f584c6a513ebbb069b9d9ec349addcb306db85ae01d2c9f288088dfec10686d3a00112effcac,
  0xfebfc8c12d7bddb0cb5eca19679c6920f81a09102aa88b252d9bc02dea0d29502959bcafe5af89a8e02b3c492a138d0a3070dacdf0212e8fdff3da1aecb43b5c6b401b5d2a8840101a8ab81ff059dd4d0bd01fffbfe0106df87a718e893e801a2f3c50acad9889205fad9f98c2ecc8b03a4d3ef,
  0x9b88f07addd68302dea1b9fa3d8489f30dce9c1085ce81030fed9f871fed82f35fffc7db51ba890017dba19fa719a69706a8e3fb0196b5a6fa38c7ec8331d901f0a6a26a8cd215d1870291e50ffe99dd1799d80398fd9eac0291b79b8101d6be97f1029ab88ea212ca03888d0002c2af02d4b0fd,
  0x7be89faff033ffbb4970202a899a6ff1fe399dc910401b5c8db9704f1bc9bc00e9690eb17eeda808c1c8fe992519ad5b009a1e9ae821683c4ca810539edff0165efb707ffb1ea10bd89c306cbc9cb04cee11cd2fcd60387a0930313a3ffff4d81df9e0002e28ef1cf0003a0eaa70066d696bf50,
  0x98e59724e188b7d90eb5caf50214dfe8af2bfed642818c000bcbfbef0208dfe7970026f0a3d7026ac4ddb7029b88e4cb01eaf7b801f7e7c5a405a1ccfd890cf381d8062d82d70181c9e010aab8e20f89f6e91ca3c636f49c98c223fedcda1cf4d2b6028caff8bd08eb89a10ae0acaa09eff88105,
  0x89f015de99a1040c94bc8f10fad5bb14e2a0ed0dfaf5c8e917e0a915ddbd9c0bfdfbaad819f181f28b1fa2d2ab01c799fe029e8e95e1228f8b9d04adbed3c110dcf09606aeaf0101b683f70eb7f38d43e1dd843ee2f90003a692d2ff09a1b5a235e4bda202cd8f9ff103b1c1c6e468c6b0ac0011,
  0xeaff02d0948e0513f6808701028fc1f727c0c38332a7a7001eeba3b701adfbdc10bffdf928bae604baf5e70805ace3b71297d09e01f7b3a5c217bfeaa831b7f8860203b5f8bbff0195d9911fd98efb7f92cdab0017b6b6d760a0968d0602e3a7e69703cdc6eb14efbbc2289289f302bdc4eedd5a,
  0xcbf1b89a209ea0ad4293dfa3319eec4db8e4b30101a7fac8e70388c8f3fd65d2fd85018db3c89c0018b2b5b74ef0cf9924c6e6e84fdcadea01d8e2efdb018f91e8e802e6dcf0ca088ec4e7ec0efdcc11b3a8b3b20197ffed1ed1bf83049abfa303d481e90201bffaff0004d6a08597037f0601af,
  0x8e8b4cae9ae101d2b3fd088dcee3bb09b89b84ca04e18793ea019cb2d7a303fcf39a9807feea9aea21e2a428a49dcb020ec4d3878f198f9fbe0fdd999de40108acd5dcef18d18302eecee8be15cde5e44ba2fd02e6b1ac0cc4ebe60203fcebc4af08a3e8d4b1159fa7d1080e8addd70ae7eab310,
  0xae9]
def q25 : List Nat := eval% seedRows 256 0 v25 []
def v26 : ℕ := glue [
  0xaa828a1bafd0820295ebaba60201c59ae69f038ee9bba81983fbac01da93eb01a6f3d4957eb0bfec0398988b9a03a2fef4e101abdd9d53858a1fe6a59ab301d08e912ab8c98246cde4d003d6beb4f67a82f4b10201b6dac76aaeb2d409c3b7b102b6a8ab903cf8e40303dd8cd0d71aa9d6f583a9,
  0xbee849bbe0191eeda02a0ca9afd06b40401cc99df01e1a1e41bddfbb411f692cf8903a3fc90841db9849b0e93ebf6fd26b88ce9db5ac8868604c7c8a0c108d8c3bac413c3bafe93000387cdd3f71896bd8305f39f9f980015e6c3c735e7a336a9bbb172988205bfbfc90302a767f8a652cd9503,
  0xa2afac22d7f289d102049a970057a5f71deabe8061ba819101bcfafd0237b1870e9e8feaee38af9d01ee916a92e6b441dec4c30690a4d17f89978e01e8fdd2dc06f980a1de049097caec46fce8a25793dee001dea8aa28d0bdafc931dfd8fd01e0edae8a1afef7dd01f1a6c10cb8aeea19db9994,
  0xc080970321feff007e8087025ffd870fdfff8c03dbeed101dbf2bb060fd086ffff071dd9858f0001fdfc870013b78189af03eea0fb803ee1bd048c81b6f17182a1f001b6bdc7b10181b42fd0bce31990dbf60223dfc2cf58f9a90881aeadbe1a8c8901e1ced8ba1fa59f04c6c4ae8513e8b6d303,
  0xfaa1814eda868b0001c1ce8705a4fbb83ba996920217b7ce9f17d78fcd050490f0dbef3df0e1fd36cefee901c6bdd1c111dca1c301d6a089890101d5b7908f01aedb94da038ea5f5d31faac8f45e94bcd00284adf902d6fa860003dca7308ab5940cdbefd218a8f3fd23f399c7b20657fff7021d,
  0x50585d1d9d704e2cae3d02fc08b09bcc30002e5cbef02c9d7b8d815ffad11b5d9c4a8218d91c012e5d4ece849c9820101d5b6871ca7ead505a9aa8204a6a5cbb21ca29ee00a0f9f16d5d5db0cb5b980a001c194a18803a3cab0e0629a8b8cd901b1dad49c5efcb293040cdfb4bf2dc4e0c601f4,
  0x8b1ca7fb01a9eeafc104e69bf2e813f1a4e90b6dc0870801c0e0e7003f9cf7031ddde38f0699998501999c91c40cdfd38f990480f4dea8029de003b5a7ac000c8080870fe080850402a1d88703f38fa024d4e52093b3f6158fc0c0890494ba89810890b2d5a31c96e1aa05e0eff09502b6c4def0,
  0xdf64e0b88537b29e0191d8ace308bedce806019a9726e2f2d29008abbf8c880002a3ff4ca68ae10387a3908200488fd7cf018184012797adaf01c69dadcd03a4baacd04ebee99a0ba4a286900eb1a6e30185ecb1881bfb96db19949b93da2480b584018f9e9dfb02f2e6daa12e93c7b905c3d7ef,
  0x477f6c49f3ee9a88802bcb7fd28f9ffff92098ff915f3bddeda72f8a168899a0ab9b306dfa566f0ddb10ad28b11c1898108829b8001f6f582a003fdaeedb9018dd5d9f2018d9ba18527fcb6a101a0cac7fb17c58fa201fcdec0fa05d2b5cb9001cbead704648af5e718f59432d1c3bc020da4f5,
  0xdea424ae8bba06949886a00da7d4caae19b8d4eb74d9c1f117bfc8e1002bbe968707b16dd3eff783080180fabfdf01d083ed2ee0a8c02dbedb0491aa9ead13a5b5b20218abdbb710b98c8101b1d9a3158f9ca10ee6e1f5830247a7002a84a3ff0590b3d2903fe392dec109cfa38da032f18a9ee2,
  0x16c1bcf712f0aec024b8e6f23d]
def q26 : List Nat := eval% seedRows 256 0 v26 []
def v27 : ℕ := glue [
  0x206aff8f6ff064f8fd6d701d0fdc5cb11f454e39b02e692022ef4dff701e2e8c1a005fa89e1f50183f6c9f305dff88644aff089039bd4f3e001d0b4f9ba0101cbc495e706cecccf8d0cf781b01693c2e35aff9cf9018eeee98b0010bdc880e7379ad9c1b00183fefb39efb3b9002bffbe9996df,
  0x820cd69b0603cbab8d8f01018180c5af06fcb3fde3020ac8f2ff37b5c5890db18bfc01f39ac5920004d7ef44a39db902c1ce06efd9f4c92edd9bd84ff3a49804fbb98bd80246e0bf68c5acaa1ccbb9de8803e782ade047de80edb3559f948a0001fce1ff02d0ebea04bcc2f1b94eefa7c846beef,
  0xffcee97fa80993a39802c6bfb7c001c5c680a931baf5f6e000438db4df0112c0a706c085e206a082ab0003bff5ff021cc18a870009908fc08f0b02ff83f707fb96880027918e8746a986d105fb9fb204bfa1db408cd1f01dd6ce83029bf7c21ffcfe61bc880a0de8a2ff15f6dca902c0d32ffef0,
  0xd307c9dec98108fbda8f9505f2c8b5b031959db618abc2bab9002bcaf1df0691e8841dbcbb92d104d7f381a23183f3ad3ee9e0eb019fd1ec83319afce511bfe9010c9598948761b9d20202acb1c701cacbddf00387e7cb0182bfefdb34efefaa03afca8ce6199488d903ea9cd5db0183de97e048,
  0xd99b7c5d52baee9ca01c8c4cd020293d6eedf7084b109cfe9b9ee12958df0d610ec88c49b0a99a235ba92da007bc6f1ef0ef1a3bdea0897c1c5e001f3cfe08312c2ed019ac08301fffcdb3ed7bb071dcfdb8f043388e4ef0603afc8c09f0919dbdeb2af0030b79ccf1fb9b4a59164d2b32dc6a6,
  0x839b0aead6eceb01a281eeab0201bd876bcca426f5f8ba11a7f304e9fbfef101338a8f0336f1f9a70809a0a2828701f1de02a4c6e0c901bc8a6b88e1000289dbd0df06c8fa988809aaa98810bd939106b591a8c201d593e440fef5a7e20003a2c8af07b1a8de9511f8c7fb0503a0b3f1a73d819a,
  0xb487ed9704c3b892f20af50019dca8cf032491c6addf078080e5a802838be2001ca6c38a970194e3e83ba99a83e404b290b8d90d9194ff990102f9abef01b185dbbb0399cfe504aa8eb2b90493eaa5e004fff6ae9833c4a2a1fb46cdc9b332a2cbed05dcf58ff048defe9111c19c2ccbaae809a6,
  0x401b6d0870402b1b8ff1d95bd8401a0c697070389b687169bf985fe028c7fff8601beeeaf0202f597f7208ef99301dbf9f0830021c5f0af0143bc94ff0201caf704e88102e2aef8f80210e3e6fea708d993bc8e01ffb6909908919951d7bca5d303ecd5d9d90103bfefff2484c32fd495a10118,
  0xfdb4970403ff218af71fdff88e002e9ebeaef71d98c20c88c5c90ce984a6a2018dd2eab303faf0a9118ceeaf8a67d4d1990ba3fab08817e1c4e6629ba9da7aaf828843eacd8da000088f0101f1c7f73b8880810003ebfdff001ade81ef01a4b480a903b6f3f51dc6eaeb051ebb99a705c0c7888b,
  0xc48012a0b302ddb6bdda069d8d819a4093f7bc019bdcf78b208f85d807f38cf80159d8f9ef1bf0c6990e93ef0201829ce731d2dda211c292984895e8edec028e01dd978d083ffcf7013fff970401f70011f9ef014e809f031ca4858705dde49f0502fbf99f1f9c808df60501bebc8f0403ff0341,
  0x21ddf958727e0c303089dc5838f368fe701c4c08404b8819fd401fec1c902e5f09ad804d3cb]
def q27 : List Nat := eval% seedRows 256 0 v27 []
def v28 : ℕ := glue [
  0xe5980303e6f9df43c1b7e51b8ae19ca903d2a59e078095ae811dcdb0e129b5eab8a93f81afd0229080ef9003f1c990f912d3c7d8b05794c1a28b1c9ed1c90cbd96908801f1ccb8ae01aab0a38b0587b1c8c106beabe9029aaca53698eab505d201df8c823ff8c3a9023dc5ecdf0141d0fcd8808f,
  0xdbba9b005fd3ac8f0008a6b3b3870198f5f11aeaf2f5b80104d7e59f013fadeccf06d38bfd25f5d49253efa4daf002d1b085e202d0ddf1c20dbfffb9e8040595ffd719fbc5ee498dfaba09b1c38804d0f8979b23aaa1fa9a26929fc1cb7ffe8944a79cf801ddce85f02fd3b101a5a2a6ad05ebc1,
  0x95ec8701e5d0cc028191d39c48bebff035e0d700049dddb19f0990bce9c015f9f102e9b5c1539ffaa6b956d99c9506d3b4a0a148c69d8846c39d8c3ff3d5b323e5adad9903fc83a1018ce6cda830f5bbeda264e9fcf112fec4b6d50dd1b1c2910441daf8bf010381bedf0204a5c4a7018ffde403,
  0xbeebd9089881bbcc03fafedc28b19eb90154aac1d71df7b487b1548e99eb0189d9b182e379dec1e5f0229ed1b005a3e689019080eac06ae9f5b025cee9cec801f480b1a25698d1b4e90e8bbdaa5af6830feca50101f4eaacc74f9a899a0102b0e5b3bf0b88a1c1e814c5f4d7a232ea94e10301c4,
  0x9fcb0296d5d637a9a8910941ed8fff11d6f08904d1f4d50102ca808724e08bb00201affbef6bd88c9a03b7dca410dcf4ab831796c9f1e601e3b681a60414ece2d71eef9f940019eab3b70226f0ca8705f9a6fb10c3e7d80b01dba8e3bdaf01e4dfb29b09b38d01a4fba61debc9960652c4a48f11,
  0xea59a998e43a88c1a0c5060181a696e72d9dc0d6a16a9bcfc9fd08fcffebac028fc28ced0308a6b4b5f7088ec4c2fe719183920fe3df029abdab840f8bd7d58b62ccfc07cec692b202cbf48aaa54f5ecca02ed89db992de1c9c801b2f7bf308aa3032be4870ddf9ed6820203ced7c5e7018fb5c8,
  0x9cc08a59bac08a00058fbbf72ce1a6b401f0f6c1d940c0dc890001bfa1f701d8d8f00007fd80bf13b0a2ea089ebae7f806029ec087060fff9ffe8704d6acfb7aa9cb9004dbb488598691f103a7daecb0018cea85c901f395e2920be685adfc03b689fda508c092a4a20201fffbff219fc003d8c2,
  0x3bdb9fc5950ab6c2c88802b4e1dbcc04c2efda8a61dfb0d213e899ad99039bb3928503d7eeee010287d7a5ff2d83e1aa03e6f8e00438d584d7000682e99cbf09c0a2e6f903b3ffba06a387e409d0d9f5f414ee81c1a10009c8d481df45cdfdfc807dc1818c0822bef9ff62fdb3f90ac3d18211f6,
  0x9c36c8b4d9219ab7a3b105d2db8810e8eb9aab000193ece8a718c8ff1eceb0e50688c48aa904e4d0be6492d7c52af787a3cb07dcf7a8e060d8ac9403cb8fb50efefd3ef0e899ae2cecac9ff80006c0ffff53ecaff40a82d092329993e826ca8ee902eae6f60498c0aeb80bb2c7d58921f1d98dcb,
  0x1d796a1058ec59e09d299a68b0102d7edff00048dca8f1ed1be6794aba80290a7ae0405f711b29b97e909ba86a90190e7dfcb04bd98a79a0404ccd5df1ebcf3a7bc018284c08faa000fc5a3cccf118cf9b49601d0cef8c20eb9cfe1ab67d282e803befdb08d08cfe2dfb150d294ec8e02e294ba,
  0xbecf6e792149bff81895defa984e202c8bbbb04c904c2a2a35a9596fd0206ebf3ef022cbcc5af04a3bbba16aeecbba102d8eef2e446bbdbf9]
def q28 : List Nat := eval% seedRows 256 0 v28 []
def v29 : ℕ := glue [
  0xc8af22cb99859903e6e4bfa001dfdfb7e001b7f49acfc30301e7dde764d3d70201aeb4ab9f0799c0f8890ce7eaf857a8abca38c6990016bd9cc75eecdc863986c3ede245db99c9cd0abfacee8102bda384dd0bf8812dfc94b7de0ec984cdd5019c88f0ced3799cdc8b05bbf5baaa6fd2e4a18fbc,
  0xedbd3fb8da94f445bdec886d8bd2a096099bfbc9d20302a6c58a9708b4a894e17b80fe9c318094dae905d200219bd5a702cafef7890188cfe9d4b00204dd8ff7047793fc8f038bedc48101b489bc813afdabe00a90fa86c13fffe8c439bdda8e2cc6bcbcd403b495d6c903fc84800ee09702438f,
  0x2038ac0870224f6e8970101c9b1cb9f0a8eed84c00407fac0876fb7de0bfcd7db01aff5b6c801a5fea7c959ffd2b219ab8680bb038d85ba0181a6fdf9038bcc948d0385b4980aea82a58915e79084fa000183d0998f02c5dfda01faf58e830190addcffa0020180848f020481efff7e89e03fa3,
  0x1e89b8e9930001beaf26a2a0c9c279a8ed05e4a0ec0101b3aacdef08ebc5a3a101938296a2e9068b86e3ba0c94f8c1ac46ee85da06adc0c10645e28f0101cc93df37a1908908bad39c45b6e98036da8d8df90782f5046096dbc6976dec9eaef901ccf2fe84920202c8c28d9701f790cb8016debb,
  0x91edad0984f02594df05a3f10205cad5bbff0be7acaea02febc9de8401a5bacd0711b4b5e75abead77ddd58609ffeeab02a3f6f445ce86e106c8ce8fc90340decfd0c706e5908c0202a7029fbc26bfc101de77f285950111a5d0ff018489e19355ebfebbc80f9fd7f3aa1fa5e983e104e7c0da98,
  0x9001918b8ad03ca8a7ea148597ba1ebae2a10196998dfb69f296b21ca2e58cbe01e6d4a990079fa32794fcefab048aebe803e7c1af8003e4e7b60481e3c6d00485d59ee505c788e4e915b8ebea915e94d96f82ba89c80191b7dac034d5a1f5c80d92a7b9a34aeebcbce20391d59065d39ad1f002,
  0xaeca007b78fc00138969898c71b98ae81986edac1148485c104b9b9cae403b49981bcf9000ad7aacf02b0d3da03bf81f89900019182c8cf50b0fbc210d4fbbba93df08eace005a5acc4a110c5e8bdc902b1a5c7dac901a1a9f8e201fd929ec7a112aaf0e9e9039ef5d6f051f0e1d801acb7a591,
  0x203fff3ff01d2bfdae3ce01ceb3ccbaf90493a0a3ee14a7fef3c019c4b5f623beba86d307beeecba1188b81e4a10003ebe7d0df15dadaad8921f4ec84f930cb9be80183dca7f133bec502a7aefeb202a2ace98bb972fff4fc31bffb0001a8e4b7b70789f2aa50f489ca01fc80800201d4d090e7,
  0x887bfe2d208acbcb001abc7948105fbc08404c0d0acfb0183fff9e90007dca9c730c990e07cc0e0806fd2cffa10fbc192a10486c1c9bb19cf86e0ab04bbb49903f40189001fdeff01e09e998024faaf9b01f881858105fe8b9af3081f9ee3ebdf16a19c8ea1000ca1a8af04aad99201af919e8a,
  0xf6e3970cccafc9d039c6a2f4e902f18efd8174c6d8dec912a6cad2990491d0dce036fbc294904cebb90bc5e4a4e218c8bfe9cb05d9c0e9f204b587c38901b0fbf0c852c09cf001d6d09ca6d901f39ff8c80642bff8ff05f5e5d873c8a9b309fde5f80187f5df019682d9fd1ba081cc9304bec082,
  0x20809b9cf008d6f6849008cdc0d905f0baeee001a8d1981eeadea7e040bcf7d9d011c8a88c80017391f705ebeb00098cc8e70201cb8ab59f6597cdc2947f818630c78d0d019f93b8b3af2389e2b69916fee4e9c901a792e6b01bb1c4c301abc9d0f1021ba6]
def q29 : List Nat := eval% seedRows 256 0 v29 []
def v30 : ℕ := glue [
  0xe6d4e41395c2be8303d9e7f906fecf8301cea8d2890192ff8006c1f38a052589c7c39f0ae282cd883ba7aeb98004c5dc800108f9a1970aaf92a80283f1a5cad301d6b4a4fa1cc3f3c8c80cc6a0905dfc8cd20207d5d8ddaf1ae0a1efeb4c9fe3188ea46cbea9adc90201819dbf01d1b089ecbec8,
  0xfa4ffaee70bbbdf0c9fffc901e7c1a2a668bfe19c61a4ffbbf811b6cfb8d20403ff01a5b9d3a1fc06898a928c01defd838e7ed38f0052a8dae2ef0287c9f8c5a904d4c0fe9005c292958d39a0978e8a0d93e2f4b002869a9dbcda1acf95f4e8098ea70801bffbfddf2babfcff8106d18faca50c,
  0xcda0b70743f7cf96b708fe8693b905d8b5a7c3029397b7bcd302e88086007795fc873c829c8904e19d94e10108b8d6a732889103da8cf8fe01148e979baf05dac0867f8cace40ab8db8373bc99e90186ccf1eebb279ac4ccc017bd1bd3bd39a3a5bb980aa9e0c7fb02afe0a8a6f001e7a3e8cb01,
  0xa40101edf7a1bf0db6f3f79d0e81ef9c980223f596d48f11e985f0f20692ffbae820d099bc9822dbabf3e004fb91b8a42bef95029de59de88e0705ffffa70501effff8df017fffff7ffc8410bfea8a77c3f1fe7eeffab48803fbf09201db9886949601fdbda89003d3c2def214d3f6bab00524d1,
  0x8d98da09035d08830a4c283ad15df94a7fa044b92e8cab703b1cfa9a001a29481c4b50701969dd9d68f04aaac8452f1d7080af5d1df0986febea01399e71cc1fe97f80291b1a2ca02aefcb9bff1019c83b9d8a046aaa9dab00391ebf184d059d09b0407bbb5f706f8ede005c1f492a8049b92c5,
  0xa30101c9fafdc5b70186d68cf80104c7b4a70e95859501efbee68817d9b6eea90bc5f6cb9b035da2d8df8f010bb880870210b7a4a2f701fca5e3fb17fcb59bea67e4d6a28a01d9abbaad0bd8890306e4898f20aa8d990cbccef901aafd9f96e002d8a2c2d81e8b86c2a902e0c99ae233ba9afe89,
  0xcef6bc01dac9b103f286bb9914b9848203e4bbd4a8079dc0850ca6acd905d9bf9a0507efffd0e707c5c2efa11dc2c59ceb01b3dccd0014ebf5c88750afbf9c830f84a1f30a96bf9df10298d0e4c8a163c2f6cad22082abb98803cedf8be524ab8ef209eb95dd0699afc7a8018f9c88dd99248195,
  0xafffc0ff62f9c331f7e2e09802feb8ede2769bd7ada2099fe301a6dacff20ee49dd99a06ddeca8e3e805979cefa001a1ace99801858f86dc27e590b3f101a8cfc9833ce3870684dbc5b1f001a1bc88d6c20202dda1ab9f8f0be2c11cf984e78105dbadc7b102e0c7a5cab00180c7d904dbb7fe0e,
  0xce07f48cfc01ecdebccaa90ab18b01bba0a3e3912086dffe8803af808adc8012d5fe95804085e4d7a901f28183d82ff0c28d812aedb7f5fb05f9a09a8a0205d4cddf02f5d28da80b8cd9b0a046f988bf8204bde3f7b4881aa0979801ccb7e6f107c7fed201e78f83ac6b90f2b201b5bfd4da0303,
  0xe4c2f23fffc7f002bdf485ba01e7c4eae80981e9c68c002690fa9f5a8b84e80d96db0317f48fff37a9dd01f6edbde41ef9f8ca9c03e5bd00099dede8bf3ad59bffd001fa848402fcf8808d0d85a9fc840217e5bfff0be7fad7ec08f5c0821fb78ab49a04ba8da48a0c8d9ccd812f90ae98f86acc,
  0xf8db02aedb92a5a64fa3ddb2c030f5da8cd00ae6fc040797ffff0291d99009a38302e1ffd6ac39f4cec002d1a2f8c803e2c6e3bec017c2d0e3d052c6bdb890000ce8a99faf44c689010c87a9df11f58370bce3eab303938fafedf00183fdf5f955dfccec02a498bfa00183bdf4f947fec7d78811,
  0x4afe4948b01e1d9abd6820309d2c08701ffe69d0efdd1cd0803868baac701cabfa4c4920606ca8b9f0391dab8da01fdf8891193]
def q30 : List Nat := eval% seedRows 256 0 v30 []
def v31 : ℕ := glue [
  0xd4a4e80003bda3d7ff2da3a5cac8000381c9e8bf015bae98a8af36fee5b09045e3a5a7b3058904bf90cbe143dbecabca48b6f8dee84addedba0482a2c4f3cb43acbacc920fb1e0d6813bb7bdc7e006cbf2e30003b39eb6ff39e2a9ecca0dffb8f3a9029cbb868eb548dbccd0a0039fa5b9bffc99,
  0xd021f9bd8be90001b38585cfe704ddfbf1c9e105cdf9f082041ee0e5cbc709998ed801eab299d6b017a0c9dd03cba98d0ed1c002fb8ac1b8029fb4880294a48992fe33d4befb810183b7d8e210bc98ffa401d5df9df8a804fefe9be88120c884bebb019ac78d8230aad083f120fe9096c10397d6,
  0x2d384cdf009aa8a8bf103a1f1a206a1a9ee802befebb87de2f7908a1a948ffbf0028684eeab59d1b89eb1049da5d1b4f003d8bfff8801ecabe8e30aa4c3d8a216f894820031eded9fff0103dbc9888f01ae97c1c88107c4b4810203e1eab08728d1bd80a9001384d4e6ff05d4f4bdcb18a0a6cb,
  0x139ed0818f012bfabeff1eb480a0c30ca8c08216c7d694911882f901ac818b8813cf80d90db498af0520f29dc702f7cdf5e601ebcff39cf010b384cfea07ce92b7e205ebf9f8a104bbcac3d08d020897feff6080840403e8ffe8e726ffd39b0281ccf4a1b103bfdfeb81c216f39ebbe804c2f4b1,
  0x384cbe694c90d8afaa88801c0b4f380f140d3e2b0e9001bdcbeff089ec5c1840218c6ceb2870282f1c7be8c0102dbc2ddffef03e0e0b5cf93002c82eb80df04cbdabec1d112a0c4fee20907e9b9df38fdaaecc801c9b0c6c6029684c6fa9a02c6dc8ebeb207b684d6d209e4fb84c4b10fcad104,
  0xb7e4f004f5b0f9c004b78780d513a2808052f2d09d8b0102c7a1e6ff6e8ae7e6a94ceedb96db030f9fe7848727bcc3dc07e0f2fcac01f78ce107e7d0cfae26a1a8d801ac92c404b1e8f3a1a00292b4f886cb23d7bed8049980d8da07d9ecd80404b49afddf010292a29aa8ef7889cd198e81f0f1,
  0x8ec1dc0ed4c69ca11c9080a1e06cf5feb2e921adaef8d908fb96d2cdd408ebffc39a1abff4830ddfc9840996e0b0a822c4c3c902d0d2bbfb9815d60bf4d4a805aecb84810ddac69881ca0eb0b2be864cdbc290900282d4d6949b1094d1b2aec802c5c28db68a05b88b9dc3d009088ad28ff703b2,
  0xf8c08201ffd08a18b2ab880183e185801acffc92940609bbdab29750aaa0c2a16aabeb9db1000181ffe68f03279beab79f018c97daa2f214ae83d1e835aeabe5b205db92feec049199d78ab202b9a5e2a9c906c9cae182893e84b0f901dbb9cbd58904c4e1e6f413c2b4d59309f7b5ac8101b2c2,
  0xdd690b0128ed9afa009ec81028ad9b3cbc4019cf5ebce901a8dae90b823b78295e101cbb8b7a8ca03baf58cebcd0780e2bbebf434ea82ec06e48b96968414e8cdb40696b9fc8c04a2eafa038b90bab2980ee9b6ebc303cefcb0f4b202d5cfb2d2f0119180cc9602f0d8d594840699a19083f011,
  0x1028bfb90b9a70884b48fad0bb3aea5a6f40104e088f0df44b894dbbd3fffde8006b980bccc03cdf9bb9bcb04c5a7acd68569a582989b03cc83fab08439e0fdb811fd8cba919e61baa2939901d6b889908301498ee1ff004dbefdb8e701bfa499bbd4018dc0f5c3e808e7c593eda80495c980ca,
  0x928f903dedd48110a4c38b15a1a9c3a108fd89b1f2d107d6bfe18919bf9d8403f5ffe68c021fdeff03fbf99ebd8a07c9c784d3d1029dd290d2e80a90bdbe9cce07c0f5bdf61ef9ff84189080c08809ab950316eec0870101ffc2ff3bcd8163eb95c4960102e3fd81f8ff2ce5d2dbb32c8ffdf8a1,
  0x16990c8ded704adf7a0d26ce1a2c803aae6c7a004a2d6eebeb80c89c2db84b91aedd680800ccbc5bfac9a7b85de81e841a18f18cfc08310a9a1feab0288b4a801d6bc878a8a01abeaa3fc9a0ea4dbacd04cb0ffb9d920a1]
def q31 : List Nat := eval% seedRows 256 0 v31 []
def v32 : ℕ := glue [
  0x32cdc90ffff7aa2a502c9f2a5bc801e8cc1c88020af9baca20ca6cfb18acb61eca5adce5bf2b7129784d7d30af1df83c1fc019586c2b4ec01b199fa95d601c4a7c9b5f80342c8b5bf089fe991c220e3a70004ecf1b6e707bfc8fffa0aedba8295ec10adabb6aaa02bd2a2abfb08d8c7e0f2a89a,
  0x1dc78bb5d2980bece18689c30ca4ddb187b307b99fac810a86e2849122fdbdfc0980c2b936ffbacc0892a8da980a8be9ed9b03bcf1f1e3eb02d4dec495d81afdc4b2d09918ce9b8de7e20d88c0dcd0e603d99993b9e10c82f58891e91cf789dd1081ff869815addf880fdfffc18101b4b0e48088,
  0x870307caf99f0c88e2dae619db999206aa92808006a4a7adf6f503cba98d0dc896ac92d30b8081beca01d2c3f5920696adbc88d008eef5f2d9c503ebccf684e002a8a1a4bba00ddb96f0c1db0bb6ffbab804b8febfd005ef95828d8010cf9ee1a002acf0e19ee02bf201bef8b6bfd024bddcfda9,
  0x87cd8ccd22d09b0893bc96a3c957c6a2aec813c7c49385c812828e86f6820383bed8af901ed0e9c8e80499909fb5b803f48db6c2d101c4fcd1ba1087d2ab80c304c2c8b497e90199d5c70afdf4b88cd30982fde984d8034cd59cdf0b819684a6000194adf08f03e4cfed036b9de380e7014ffdd5,
  0xbac295a304bbbc8902baa2d5061ba4bc8717cc98fb8d09ead6c8c8f804f9febfc3a52189e98119839cdd95d50f80d7f7e931bfdcda8015b0afac8301b199b4c0a8027280dedf03b4feb90106a196f4e1d704d4bec0c9931791f9fcf6c308f2d6c5a60eba9baaee7bffa69ff807b5c9c6c9e308fe,
  0x19f9ea878ba511dd82e08d0194b5b2e3f611b9f2c98b129db3d5e298019ee3b0eb48aad8c083029d92df088ffadec8844acf9db9e133fcf0ac80a90001bffe88a6f71efe93deb3319dc08607fa8ee1feb42081c9f68b1285eeb5c8a90710d0ffbaf70203c0bc8f17bdfdfb28bff9ea3abed107ef,
  0x90e0de1884fe9189a11ff6f2b8ceb919abe38cc80792ffa39a7f8493dda11e8def97b00894ebc4e3b83f88c8ef815fc5b9b0f218fa84d3a4b009e68fa6aac10cdaa783bccb0201b3abd7dcaf06e1e8bbe5d84ba1e631ccd5950fceb1a1e9019b8ee7ab10ffbbd9e408eccee3e480020195bcd0df,
  0xf70403dab6d0c38f23e0acd89e02dab0c082e034d5a5f9f2cc0792a999b8c077a997a2a00781fca49ae004a0d591acb202a38b87248797b285e41f8e8487e90aafe1a088078ab6a2b298010384ba94e7cf45dfe7c2ad0203fc848701b0e1ebfd20f8ca849a39c8d2d7f6e929bdd3acede8079bf9,
  0xcc5ea8fc7e01292d2f3afba06a28692b7ce66bbfad2ac2d8ce54f86ceff8504038df8f0bfb701c089d9e2aa1ae8d8a6dea11fdfbf818108a0bfda8117cdf2e6800404c491bab087148cf580c10bc5b0e8d002ddbbeeacf140c6fffca803becb8ebcd8019faef2ffb547b0c08101fec1c901c6e4,
  0x8033f594afe2e374f0dfd0a22589ebe4ab8605acd3faf0c503b9c3aaaac004ac99a983aa01b7fc9f95c907d29ea89d8120bfd6bd81f0000895a3a9bf870480e18eebd205ef85ddc5ab03a8e1dac7d10e99d48fbfcb1aacd2ca8a0efdd2ea93d90cedf791c7f61ba9c4b5accd21aec2a53ef9bcd8,
  0xd6b7c4c3d0248e88fef4bb1db78288a4035ffec0870301febb8702e6fcda9d09f4ed010ec0828fe70fcffcfa9f8c4aabb957a7f0915fc0871dc49d88fa4fe09cc382f81e8282808501b6fe81f862fd8fee88038f87f9ce800eafb4db830c809080e7880ea495c6efaa29ee89dbe3d2269fa89cb3,
  0xf6b79cb0816cd0a0cc029fb819e9fd99b4821cd59694859902a4efa5a2012497c4aeef11b4fac2fda01384c989ac8204daa0f7c6ea0eace3ddfd74feceddeef20003d9c684db9701b4aab88201b98390983cf2e4b0ea56ff950121eca3fdff408aeb0119c2d5c7a706a09194bb990285dcbfae09,
  0xde0ba8ac8c003e6e4a6d9c609ddb786888221cae582c6a910a7fbf58de248fffffe001fb682a4876dbec08505aebf99fd23bea0a05b9d9380019fd9e91fc8deaaf401e2e5ac95d80f]
def q32 : List Nat := eval% seedRows 256 0 v32 []
def v33 : ℕ := glue [
  0xaedfe3d108e6a8b4c99d0495809efb9804d6e4fd21bffda39101eebadec7c102c0c9b9c4000dfff5e4abe704b0c7f2a8ad4ce2b3a8cea962ca9be7f114d891bce5d002e894fef66f80dfeedd820204d3c3c29f870fa4f48bfaf801c284ec8d8ad901a6928cf7ab05acafc7bbeb26bcd9959998cc,
  0xf680879906cda080d0ed1291e1d1cc8162ada963b9a9b932e8f3b4fdb96587dd92099cf2d9b7fb37adcb9c94e409c88ec5d8f926dabeb08c01b09480fecb018fb9c08404a1fabbc7bc2ef4c6b588088dc1c384f908b9bbc08107b6c384844eeed11fe0fef8880280ba8383f809bbddcdc4946df9,
  0xdae0b9048fb6d1a0c81da681e4a4803384d1cea90195e2feaaa9891aa4c6d3bb993ac9c1f5dcc104e8fcaeb0d86df3cca135bef3e11b9ddedbbbc14185a8f7becb07c29eb5c6c908e78dc1e5b507bdbb92e5f92ffd9fc7bda919f7cea8df836a97e08c30a6dffd03dfefc9e384508287b4c3a829,
  0xc085021fddfe86c08f02fcfe84817efc848511e9dcac4db297e81c87e0fb833a9be5a28acd1fa587989ab945e2efece2f169d9f1813a8b8691fb1dcd80fb8101c3bf82eaeb01b6f2c0855de9faa19505a0df939e910001b6cec08702d0c9d58218bad5c581a946a3aa82a520feadf4cfb84eda91,
  0x8ffddde74982a8cb23f4dc84c5910cc4d5b48813bc8684c8002496ffa0a701b5fbe8a5928a25ff93258eabf1f6e901d6f39affd6e060f48e808101839cf6a22089cae2fd933d89a888e320c69a86f947b9b9c1fd8b006ef7efff50fff7983c91fe8de3059cf9d98618ff8cb2810bb4e89f01c1f7,
  0xffccd11c8782d8a8ba0011b1f089f9ef0190c499efbb892f8af58fc314d48b96f457c4ceb6aa0cecc2c1b79801fb83f4ebdbc90189e1a3a5b3ba25db93bbc3c81cd7f18089c801e085c8a68df12582cb8382a00188ebfb65bac283e2bc7fc4cff981c442eb98808b020582e7fc8703d89ca90001,
  0x1ec1bffcc5bf01fad0a06fce95bad801d499b9f6f0a81ab5d180aca45dcde9d58b897ff1cdb8f3d220ed8b88cbc17adcc7e381f143cdd0d91ee3f29dc486398893a0860192afa9c48ada0cad9302b1b3db99a924dcd68f8108febfc3a2900fa29f82fef0179d8cb2bca143dbb4bb85d801b7ddeb,
  0xfe0001f6fff7f72eb19777c480808006a3fbe9ea03f7b482b304f8ebb595a80bf8d0c0c2c92fc4addeabe301e08faaf990a17bb9d1e206d5c508c4e5e4f6a106ffd1bcc13aceeccacee805cf99ab0256defa96888702e5cd99b2a4d823adb486f5bd1380bed996c906e587f49804f2dc9ef69200,
  0xdcadfccfea02ffeb95d7b09b03d8c2878db7d30adafdd28bb61deaf6c5a48123e186f0d8860192aee891fe880505829880870002a5dfddff59fff1f978c5fc99fe22c5b102b884969e0303e3ef9f973efeb7fcd0f12fc6e70401b6a4988ff776afc9ceefb139f097018debd7baeb01c7868ad5d5,
  0x9703eafbceefa8a11de0dcd9b3d10001c0bef48dff20bcfff7fe8804dbceaff092db02c2afd4a2e9a952e3ed02048ff580af06f09fffd457f887f4ff8106c5b39fa1c0d961edb7f9e35dc0a1d9e1c002f4b2a7c9c38845fab7f7f5fa0388db8cbaac8a41a281bc80880208a1ae8cc2ff0ee6e540,
  0xf785d58b9a01f1a4a9a6cc89038bd2fea5838007fbe8efa08810a3bc98de18f4c4b0c4a104b3aaafddffa605c7a2c0fbf78902d9fca9ced98113b78bb385f13083febbede806bdeb8b90fd890983bc97a001c8c1acead002b0e4d301f5dd8dccb2db2c8d87cf9e901baeded9d1ab0101c9c1c0bc,
  0x88a292f9039bd6fceefb8161d2b8f9df835dc8b1ee968603c8deb3bb8c8b04fda189dd96fc19bdc705a1959fb9bd8208cbf5b3e683f111cdb9c5a5ae9b0303e1adfbc2e8ff04bfffb5e005d3b98b8b8ffd0984dbd9e3d7a239ba91a7a389028aefdfa78103ec9ed98b9e8105f9ffa0e30ab0cf02,
  0xf8f9b00690fbbbe5ccca2a80e041e387aef8a203e6fbfbfd47e59f03dbc78a888b02e3f5faa187a968bbf7ddf8b90fa7c9eeee8f8806b1b7a5de8e896fee93a08fe502fec89ecfc806a3e1a9abd8c80583b58ecaafa81e8fcd8299dd01cacbd0c190e803b285d5bed5ea04ee8ca4e780da01b5a3,
  0x4c6b1e8f885b309d4fe979ceee004f188beb9d6029f9cc1c4daa909cfe30bc693c7d880880d8582b59638f88fa3ed9001dd90cac7ddda33e6c913ffd18f91fc8b18809ffffd05bab7b1a0b98e34d3da]
def q33 : List Nat := eval% seedRows 256 0 v33 []
def v34 : ℕ := glue [
  0xb2dcf6f143c0b8bccdd915f9ed8d96bffd0aeb94e7d8a48902a793a0e39c800b9f9a82fadd980b8882a0f3c7f035cab3abdb800111c5e5ea80b7f7028fe8f99ba08a098aa9d184e88005cdd3e280866fc3eb2dbdd6da9db601ddbbc987e2d21ccf94a19c808675f0b0c882ac05be94899ceffbbc,
  0x16ce9308a78083ab09be98d8c9f104cbbaf5c39bcb0ae9c892ed8cb10c95e5d2f7948300728aa4a4ba9f10d2e89fa5d1b30cf68defdc92e960cebeebd8c111a8b0f10bb4b3dd040d90c1c9ebefe705b1ff90be07efff81dcc902a6babf03c8cecfe3a20bc5ac9590b58014d2f8eb9b87b909efc5,
  0x97ce9e88a510bffffffdfa2fff9bc08207ef9fcfe4c68810bfb0bdbf8127efb180bcbd812ddffec0800288b7ed82bb802399a6b8b984e507b79391fce38055ac96aaa5b78154cb8ed7c6e39939afbce6bb83b801a7ffcb49defd219ffefed3ec881fb8bec08218daf1cfa1b2aa3e84e280cca0d8,
  0xb4fab4c0e373d7f2c0804498bafe98aef03fe6dfc9c0d1c101029ffeb1dfffffef01d8bad31fbffffffc89019ffe8085890204cb87f6cb9ffeff0286de8abfb2808413cbd6d2e7991de68aafdb98f200138dbdc3c8b73990a58b86b7ca3ae0e3b9e181d401bd82fcd4feba001ed8a2e1f7df1a9f,
  0xe8828182109fdaededbaa4b909a5a78291df9bc818c2cbd398ffe20acb9ca779c69999d0b88547a0a289d3ead82199bf9aa79ff003cd9881a49f898b01929d879de0f4ca3cbef5f3c69e9005c7bfebcdd5a1f801dcbfffffe4b8821aafdaca8084810194c2b6d7a1c08150d0b9e3dec38002dbff,
  0x6d5eacda4d888888109ae9fabd28ea2f78103a09fb28afe8a888207f2cfcec1a5d3858240afd701e1d1f9c58ecfb4e407beb5b38ec2dde023ffd987c19becc010c9d0996cfdc99aaab080e522ecac83ebc0a349e0cbd2e99cb7e008fefee6d0c887a17fdf]
def q34 : List Nat := eval% seedRows 92 0 v34 []
def ps : Array Nat := ([q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34].flatten.mergeSort (· ≤ ·)).toArray
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j0 : JumpBook.Page := ⟨eval% tree ps 10 0 256,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j1 : JumpBook.Page := ⟨eval% tree ps 10 256 512,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j2 : JumpBook.Page := ⟨eval% tree ps 10 512 768,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j3 : JumpBook.Page := ⟨eval% tree ps 10 768 1024,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j4 : JumpBook.Page := ⟨eval% tree ps 10 1024 1280,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j5 : JumpBook.Page := ⟨eval% tree ps 10 1280 1536,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j6 : JumpBook.Page := ⟨eval% tree ps 10 1536 1792,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j7 : JumpBook.Page := ⟨eval% tree ps 10 1792 2048,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j8 : JumpBook.Page := ⟨eval% tree ps 10 2048 2304,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j9 : JumpBook.Page := ⟨eval% tree ps 10 2304 2560,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j10 : JumpBook.Page := ⟨eval% tree ps 10 2560 2816,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j11 : JumpBook.Page := ⟨eval% tree ps 10 2816 3072,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j12 : JumpBook.Page := ⟨eval% tree ps 10 3072 3328,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j13 : JumpBook.Page := ⟨eval% tree ps 10 3328 3584,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j14 : JumpBook.Page := ⟨eval% tree ps 10 3584 3840,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j15 : JumpBook.Page := ⟨eval% tree ps 10 3840 4096,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j16 : JumpBook.Page := ⟨eval% tree ps 10 4096 4254,by decide +kernel⟩
def jumps : JumpBook.Index := (.fork 11719572671 (.fork 313285631 (.fork 30797617 (.fork 5185633 (.fork 268927 (.leaf j0) (.leaf j1)) (.leaf j2)) (.fork 109212667 (.leaf j3) (.leaf j4))) (.fork
    2315048737 (.fork 886752871 (.leaf j5) (.leaf j6)) (.fork 5051422451 (.leaf j7) (.leaf j8)))) (.fork 534565215871 (.fork 79783163503 (.fork 28153931191 (.leaf j9) (.leaf j10)) (.fork 213846769663
    (.leaf j11) (.leaf j12))) (.fork 8269298702773 (.fork 1648986424831 (.leaf j13) (.leaf j14)) (.fork 118833452931967 (.leaf j15) (.leaf j16)))))
end Seed
def jump (p : ℕ) := Seed.jumps.get p
def hitPrime (z : ℕ) := z/32
def hitJump (z : ℕ) := z%32+1

def RowData.valid (r : RowData) : Bool :=
  verifyRow (r.hits.map hitPrime) r.k (2*r.w) r.cert &&
    r.hits.all (fun z => hitJump z == jump (hitPrime z))

theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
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

def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (3*O.prod) (2^t)

theorem Dead.perm {N t : ℕ} {O O' : List ℕ} (h : Dead N t O) (pm : O.Perm O') : Dead N t O' := by
  intro R s
  apply h R
  have pe := pm.prod_eq
  exact ⟨s.primes, fun q hq => s.reserves q (pm.mem_iff.mp hq), fun q hq => s.free q (pm.mem_iff.mp hq),
    s.absent, s.floor, by rw [pe]; exact s.ledger, by rw [pe]; exact s.below, by rw [pe]; exact s.near⟩

theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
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

theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem jump_pos (p : ℕ) : 1 ≤ jump p := (Seed.jumps.safe p).1
theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) : ¬ (2*j*p-1).Prime :=
  (Seed.jumps.safe p).2 j hj lt

theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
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

def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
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

theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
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

theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
    (cp : ∀ p ∈ C, 2 ≤ p)
    (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  let F := O.toFinset
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := listBudget s hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    refine ⟨?_,two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
    by_contra h
    rw [Finset.mem_union, List.mem_toFinset] at h
    rw [not_or] at h
    rw [if_neg h.1, List.count_eq_zero_of_not_mem h.2] at b
    omega
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (rR : r ∈ R)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos rR, List.count_eq_zero_of_not_mem (fun h => s.free _ h rR)] at b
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
  have cV' : V.card ≤ O.length := fiberCard f (fun p hp => bigR (Finset.mem_filter.mp hp).1)
    (fun r hr h2 nr => by have b := budget r hr h2; rwa [if_neg nr, zero_add] at b)
    (fun p hp => by
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
      have nr : f p ∉ R := fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1
      exact ⟨hr,h2,nr,List.mem_toFinset.mp ((Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left nr),
        (hf p).1⟩)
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
structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ

def entries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (((r.hits.filter (fun z => let p := hitPrime z; decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)))).map
      (fun z => ⟨hitPrime z,w,kept,hitJump z⟩)))
  else none

def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,kept => f d kept
  | c::cs,d,kept => do
    let left ← gather f H cs d (c::kept)
    if H < 2*(c*d) then return left
    if kept.head? == some c then return left
    let right ← gather f H cs (c*d) kept
    return left ++ right

def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => entries (pool w) w L H kept) H O 1 []

theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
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

theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^256*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^256+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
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
  have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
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
  change 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^256*A*(H-1)^O.length*(H-3)*den ≤ (2^256+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]
def descending (a b : Entry) : Prop := b.p ≤ a.p
instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

inductive RowTree where
  | x
  | n (row : RowData) (left right : RowTree)

def RowTree.valid : RowTree → Bool
  | .x => true
  | .n r l h => r.valid && l.valid && h.valid

def RowTree.seek (w : ℕ) : RowTree → RowData
  | .x => default
  | .n r l h => if w = r.w then r else if w < r.w then l.seek w else h.seek w

theorem RowTree.seek_valid (w : ℕ) : ∀ t : RowTree, t.valid = true → (t.seek w).valid = true
  | .x,_ => rfl
  | .n r l h,yes => by
    simp only [RowTree.valid,Bool.and_eq_true] at yes
    unfold RowTree.seek
    split
    · exact yes.1.1
    · split
      · exact l.seek_valid w yes.1.2
      · exact h.seek_valid w yes.2

structure GoodTree where
  tree : RowTree
  valid : tree.valid = true

end BudgetWalk



deriving instance Lean.ToExpr for BudgetWalk.RowData
deriving instance Lean.ToExpr for BudgetWalk.RowTree

namespace BudgetWalk.Literal
open Seed
def cells (w : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ × List ℕ × ℕ
  | 0, _, src, hs, fs => (src,hs,fs)
  | n+1, e, src, hs, fs =>
    let p := (w <<< e)-1
    let f := findHint p
    let v := match f with
      | some d => (d,src)
      | none => word 12 src
    let hs := if v.1==0 then (32*p+(jump p-1))::hs else hs
    cells w n (e+1) v.2 hs (fs+(v.1 <<< (40*(e-1))))
def rows : ℕ → ℕ → ℕ → List RowData
  | 0, _, _ => []
  | n+1, last, src =>
    let (v,src) := word 32 src
    let d := v/8
    let w := if last==0 then d else last+2*d
    let (k,src) := if v%8==7 then let (u,r) := word 3 src; (u+8,r) else (v%8+1,src)
    let (src,hs,fs) := cells w k 1 src [] 0
    ⟨w,k,hs,fs⟩ :: rows n w src
def balance : ℕ → ℕ → List RowData → RowTree × List RowData
  | 0,_,xs => (.x,xs)
  | depth+1,n,xs =>
    if n=0 then (.x,xs) else
      let (l,xs) := balance depth (n/2) xs
      match xs with
      | [] => (.x,[])
      | r::tail =>
        let (h,tail) := balance depth (n-1-n/2) tail
        (.n r l h,tail)

def page (n data : ℕ) : RowTree := (balance (n.log2+2) n (rows n 0 data)).1

inductive Index where
  | leaf (t : GoodTree)
  | fork (bound : ℕ) (l h : Index)

def Index.seek (w : ℕ) : Index → RowData
  | .leaf t => t.tree.seek w
  | .fork bound l h => if w < bound then l.seek w else h.seek w

theorem Index.valid (w : ℕ) : ∀ t : Index, (t.seek w).valid = true
  | .leaf t => t.tree.seek_valid w t.valid
  | .fork b l h => by
    simp only [Index.seek]; split <;> first | exact Index.valid w l | exact Index.valid w h



set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a0 : GoodTree := ⟨eval% page 256 Seed.v0,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a1 : GoodTree := ⟨eval% page 256 Seed.v1,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a2 : GoodTree := ⟨eval% page 256 Seed.v2,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a3 : GoodTree := ⟨eval% page 256 Seed.v3,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a4 : GoodTree := ⟨eval% page 256 Seed.v4,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a5 : GoodTree := ⟨eval% page 256 Seed.v5,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a6 : GoodTree := ⟨eval% page 256 Seed.v6,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a7 : GoodTree := ⟨eval% page 256 Seed.v7,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a8 : GoodTree := ⟨eval% page 256 Seed.v8,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a9 : GoodTree := ⟨eval% page 256 Seed.v9,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a10 : GoodTree := ⟨eval% page 256 Seed.v10,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a11 : GoodTree := ⟨eval% page 256 Seed.v11,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a12 : GoodTree := ⟨eval% page 256 Seed.v12,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a13 : GoodTree := ⟨eval% page 256 Seed.v13,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a14 : GoodTree := ⟨eval% page 256 Seed.v14,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a15 : GoodTree := ⟨eval% page 256 Seed.v15,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a16 : GoodTree := ⟨eval% page 256 Seed.v16,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a17 : GoodTree := ⟨eval% page 256 Seed.v17,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a18 : GoodTree := ⟨eval% page 256 Seed.v18,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a19 : GoodTree := ⟨eval% page 256 Seed.v19,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a20 : GoodTree := ⟨eval% page 256 Seed.v20,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a21 : GoodTree := ⟨eval% page 256 Seed.v21,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a22 : GoodTree := ⟨eval% page 256 Seed.v22,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a23 : GoodTree := ⟨eval% page 256 Seed.v23,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a24 : GoodTree := ⟨eval% page 256 Seed.v24,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a25 : GoodTree := ⟨eval% page 256 Seed.v25,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a26 : GoodTree := ⟨eval% page 256 Seed.v26,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a27 : GoodTree := ⟨eval% page 256 Seed.v27,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a28 : GoodTree := ⟨eval% page 256 Seed.v28,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a29 : GoodTree := ⟨eval% page 256 Seed.v29,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a30 : GoodTree := ⟨eval% page 256 Seed.v30,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a31 : GoodTree := ⟨eval% page 256 Seed.v31,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a32 : GoodTree := ⟨eval% page 256 Seed.v32,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a33 : GoodTree := ⟨eval% page 256 Seed.v33,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a34 : GoodTree := ⟨eval% page 92 Seed.v34,by decide +kernel⟩
def ix : Index := (.fork 3455409313 (.fork 87949301 (.fork 8605567 (.fork 1203861 (.fork 340741 (.fork 34953 (.leaf a0) (.leaf a1)) (.leaf a2)) (.fork 3587711 (.leaf a3) (.leaf a4))) (.fork 31421317
    (.fork 17170301 (.leaf a5) (.leaf a6)) (.fork 52615699 (.leaf a7) (.leaf a8)))) (.fork 765859609 (.fork 335720629 (.fork 216541141 (.fork 138412031 (.leaf a9) (.leaf a10)) (.leaf a11)) (.fork
    502265039 (.leaf a12) (.leaf a13))) (.fork 1683704693 (.fork 1136003633 (.leaf a14) (.leaf a15)) (.fork 2465127547 (.leaf a16) (.leaf a17))))) (.fork 188961311083 (.fork 26298760207 (.fork
    11234226481 (.fork 7080798103 (.fork 4921048801 (.leaf a18) (.leaf a19)) (.leaf a20)) (.fork 16666787281 (.leaf a21) (.leaf a22))) (.fork 70117363321 (.fork 42162411103 (.leaf a23) (.leaf a24))
    (.fork 113067665461 (.leaf a25) (.leaf a26)))) (.fork 1783668015043 (.fork 479519115511 (.fork 281889914881 (.leaf a27) (.leaf a28)) (.fork 899261359081 (.leaf a29) (.leaf a30))) (.fork
    21151410866569 (.fork 4778411397763 (.leaf a31) (.leaf a32)) (.fork 386014790254519 (.leaf a33) (.leaf a34))))))
def pool (w : ℕ) := ix.seek w

theorem valid (w : ℕ) : (pool w).valid=true := Index.valid w ix

end BudgetWalk.Literal

/-! Subsets of reserves and their residual lists in the walk. -/
namespace BudgetWalk.Ambient

theorem picked : ∀ {O F : List ℕ} {w : ℕ}, (w,F) ∈ splits O →
    ∃ S : List ℕ, S.Sublist O ∧ S.prod = w ∧ S.length + F.length = O.length
  | [], F, w, sp => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at sp
    exact ⟨[],List.Sublist.slnil,by simp [sp.1],by simp [sp.2]⟩
  | c::cs,F,w,sp => by
    rcases List.mem_append.mp sp with h|h
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨S,sub,prod,len⟩ := picked hv
      exact ⟨S,sub.cons c,prod,by simp only [List.length_cons]; omega⟩
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨S,sub,prod,len⟩ := picked hv
      exact ⟨c::S,sub.cons_cons c,by simp [prod],by simp only [List.length_cons]; omega⟩

/-- The reserves left after a split, removing one copy of each prime of `w` at a time. -/
def remains : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c::cs, w => if w%c=0 then remains cs (w/c) else c::remains cs w

theorem remains_prod : ∀ (O : List ℕ) (w : ℕ), (∀ q ∈ O, Nat.Prime q) → w ∣ O.prod →
    O.prod = w * (remains O w).prod
  | [], w, _, hw => by simp [remains, Nat.dvd_one.mp hw]
  | c::cs, w, pr, hw => by
    have pc := pr c List.mem_cons_self
    have ps : ∀ q ∈ cs, Nat.Prime q := fun q h => pr q (List.mem_cons_of_mem _ h)
    rw [List.prod_cons] at hw ⊢
    by_cases hc : w%c=0
    · obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero hc
      have hv : v ∣ cs.prod := Nat.dvd_of_mul_dvd_mul_left pc.pos hw
      rw [remains, if_pos hc, Nat.mul_div_cancel_left v pc.pos, remains_prod cs v ps hv]
      ring
    · have hc' : ¬ c ∣ w := fun h => hc (Nat.mod_eq_zero_of_dvd h)
      have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc').symm
      have hv : w ∣ cs.prod := cop.dvd_of_dvd_mul_left hw
      rw [remains, if_neg hc, List.prod_cons, remains_prod cs w ps hv]
      ring

theorem remains_sub : ∀ (O : List ℕ) (w : ℕ), (remains O w).Sublist O
  | [], _ => by simp [remains]
  | c::cs, w => by
    unfold remains
    split
    · exact (remains_sub cs _).cons c
    · exact (remains_sub cs w).cons_cons c

theorem rest {O F : List ℕ} {w : ℕ} (pr : ∀ q ∈ O, Nat.Prime q) (sp : (w,F) ∈ splits O) :
    (remains O w).Perm F := by
  obtain ⟨sub,eq⟩ := split_resources sp
  have opos : 0 < O.prod := List.prod_pos (fun q h => (pr q h).pos)
  have wpos : 0 < w := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at eq; omega)
  have same := remains_prod O w pr ⟨F.prod, eq⟩
  have pe : (remains O w).prod = F.prod := Nat.eq_of_mul_eq_mul_left wpos (same.symm.trans eq)
  have h1 := Nat.primeFactorsList_unique pe (fun q h => pr q ((remains_sub O w).subset h))
  have h2 := Nat.primeFactorsList_unique rfl (fun q h => pr q (sub.subset h))
  exact h1.trans h2.symm

end BudgetWalk.Ambient



/-! Intersecting freely chosen masks bounds the range required of every subproduct. -/
namespace BudgetWalk.Mask

def fold (tag : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | m,[] => m
  | m,q::qs => fold tag (m &&& tag q) qs

theorem bit (tag : ℕ → ℕ) (i : ℕ) : ∀ m S,
    (fold tag m S).testBit i = true ↔ m.testBit i = true ∧ ∀ q ∈ S,(tag q).testBit i = true
  | m,[] => by simp [fold]
  | m,q::qs => by
    rw [fold,bit tag i,Nat.testBit_and]
    simp only [Bool.and_eq_true,List.mem_cons,forall_eq_or_imp]
    tauto

theorem smaller (tag : ℕ → ℕ) (m : ℕ) {S O : List ℕ} (sub : S ⊆ O) :
    fold tag m O ≤ fold tag m S := by
  apply Nat.le_of_testBit
  intro i b
  obtain ⟨start,all⟩ := (bit tag i m O).mp b
  exact (bit tag i m S).mpr ⟨start,fun q h => all q (sub h)⟩

theorem fold_le (tag : ℕ → ℕ) (m : ℕ) (S : List ℕ) : fold tag m S ≤ m :=
  Nat.le_of_testBit (fun i h => ((bit tag i m S).mp h).1)

namespace BitRank
def index (w : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,m =>
    let t := w*(2^k)
    if m < (1 <<< t) then index w k m else 2^k+index w k (m >>> t)

theorem bound (w : Nat) : ∀ k m,index w k m<2^k
  | 0,_ => by simp [index]
  | k+1,m => by
    simp only [index]; split
    · have := bound w k m; rw [Nat.pow_succ]; omega
    · have := bound w k (m >>> (w*2^k)); rw [Nat.pow_succ]; omega

theorem mono (w : Nat) : ∀ k,Monotone (index w k)
  | 0 => fun _ _ _ => le_rfl
  | k+1 => by
    intro a b le
    simp only [index]
    split <;> split
    · exact mono w k le
    · have := bound w k a; omega
    · omega
    · exact Nat.add_le_add_left (mono w k (by simp only [Nat.shiftRight_eq_div_pow];exact Nat.div_le_div_right le)) _
end BitRank

structure Levels where
  width : Nat
  count : Nat
  data : Nat
  deriving Lean.ToExpr
namespace Levels
def value (t : Levels) (i : Nat) := (t.data >>> (t.width*i)) % 2^t.width
def rank (t : Levels) (stride mask : Nat) := min (BitRank.index stride 8 mask) (t.count-1)
def quick (t : Levels) (stride mask : Nat) := if mask=0 then 0 else t.value (t.rank stride mask)
def sorted (t : Levels) := (List.range (t.count-1)).all (fun i => t.value i ≤ t.value (i+1))

theorem ascending {t : Levels} (h : t.sorted=true) {i j : Nat} (hij : i≤j) (hj : j≤t.count-1) :
    t.value i≤t.value j := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact le_rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    · have next := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
      exact (ih (by omega) (by omega)).trans (of_decide_eq_true next)

theorem ordered {t : Levels} (h : t.sorted=true) (stride : Nat) {x y : Nat} (le : x≤y) :
    quick t stride x ≤ quick t stride y := by
  by_cases hx : x=0
  · simp [quick,hx]
  · have hy : y≠0 := by omega
    simp only [quick,hx,hy,if_false]
    apply ascending h _ (min_le_right _ _)
    have step := BitRank.mono stride 8 le
    unfold rank
    omega
end Levels

def Levels.cap (t : Levels) (m : Nat) := t.quick 80 m
theorem Levels.monotone (t : Levels) (h : t.sorted=true) : Monotone t.cap := fun _ _ le => Levels.ordered h 80 le

def scan (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_ => true
  | q::qs,d,m,n =>
    scan tag bound test qs d m n &&
    (let v := q*d
     let a := m &&& tag q
     if 2*v ≤ bound.cap a then test v a (n+1) && scan tag bound test qs v a (n+1) else true)

theorem scan_sound (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true) :
    ∀ {S U : List ℕ}, S.Sublist U → ∀ d m n, (∀ q ∈ S, 0<q) →
      test d m n = true → 2*(d*S.prod) ≤ bound.cap (fold tag m S) →
      scan tag bound test U d m n = true →
      test (d*S.prod) (fold tag m S) (n+S.length) = true := by
  intro S U sub
  induction sub with
  | slnil => intro d m n _ ok _ _; simpa [fold] using ok
  | cons q _ prev =>
    intro d m n pos first lim ok
    simp only [scan,Bool.and_eq_true] at ok
    exact prev d m n pos first lim ok.1
  | @cons_cons S U q _ prev =>
    intro d m n pos first lim ok
    simp only [fold,List.prod_cons,List.length_cons] at lim ⊢
    let m' := m &&& tag q
    have pst : ∀ v ∈ S, 0<v := fun v h => pos v (List.mem_cons_of_mem _ h)
    have spr : 0 < S.prod := by
      clear * - pst
      induction S with
      | nil => simp
      | cons z zs ih => exact Nat.mul_pos (pst _ (by simp)) (ih (fun v h => pst v (List.mem_cons_of_mem _ h)))
    have eq : d*(q*S.prod)=(q*d)*S.prod := by ring
    rw [eq] at lim ⊢
    have maxcap := bound.monotone hm (fold_le tag m' S)
    have le : 2*(q*d) ≤ bound.cap m' := calc
      _ ≤ 2*((q*d)*S.prod) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ spr)
      _ ≤ _ := lim.trans maxcap
    simp only [scan,Bool.and_eq_true] at ok
    have yes := ok.2
    change (if 2*(q*d) ≤ bound.cap m' then test (q*d) m' (n+1) && scan tag bound test U (q*d) m' (n+1) else true)=true at yes
    rw [if_pos le] at yes
    simp only [Bool.and_eq_true] at yes
    have got := prev (q*d) m' (n+1) pst yes.1 lim yes.2
    simpa only [m',Nat.add_right_comm n 1 S.length,Nat.add_assoc] using got

end BudgetWalk.Mask



/-! Prune a sorted reserve suffix at the first product above the current bound. -/
namespace BudgetWalk.Mask

def fast (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_,_ => true
  | q::qs,d,m,n,cap =>
    let v := q*d
    if cap < 2*v then true else
      fast tag bound test qs d m n cap &&
      (let a := m &&& tag q
       let h := bound.cap a
       if 2*v ≤ h then test v a (n+1) && fast tag bound test qs v a (n+1) h else true)

theorem skip (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true)
    (d m n : ℕ) : ∀ U, (∀ q ∈ U,bound.cap m < 2*(q*d)) → scan tag bound test U d m n = true
  | [],_ => rfl
  | q::qs,h => by
    have sm := bound.monotone hm (Nat.and_le_left (n:=m) (m:=tag q))
    have fail : ¬ 2*(q*d) ≤ bound.cap (m &&& tag q) := by have := h q (by simp); omega
    simp only [scan,if_neg fail,Bool.and_true]
    exact skip tag bound test hm d m n qs (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem fast_eq (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true) :
    ∀ U d m n, U.Pairwise (· ≤ ·) →
      fast tag bound test U d m n (bound.cap m) = scan tag bound test U d m n
  | [],_,_,_,_ => rfl
  | q::qs,d,m,n,sort => by
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sort
    by_cases high : bound.cap m < 2*(q*d)
    · rw [skip tag bound test hm d m n (q::qs)]
      · simp [fast,high]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | h
        · exact high
        · exact high.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (first _ h)))
    · simp only [fast,if_neg high,scan,fast_eq tag bound test hm qs d m n tail]
      split
      · rw [fast_eq tag bound test hm qs _ _ _ tail]
      · rfl

end BudgetWalk.Mask


namespace BudgetWalk.Ambient
open Mask
structure Key where
  N : ℕ
  t : ℕ
  O : List ℕ
  deriving Lean.ToExpr

def children (U : ℕ) : List Entry → ℕ → ℕ → List Entry
  | [],_,_ => []
  | e::es,X,Y =>
    let a := X*(e.j*e.p-1)
    let b := Y*(e.j*(e.p+1))
    let tail := children U es a b
    if e.p < U ∧ a ≤ b then e::tail else tail

def highTree (a : Array (ℕ × ℕ)) (_depth _lo _hi : ℕ) : Levels := Id.run do
  let hs := (a.extract 1 a.size).map Prod.snd
  let w := (hs.foldl max 0).log2+1
  return ⟨w,hs.size,hs.foldr (fun v z => v+(z <<< w)) 0⟩

def products (H : ℕ) (O : List ℕ) : List (ℕ × ℕ) := O.foldl (fun ds q =>
  ds ++ ds.filterMap (fun x => if 2*q*x.1 ≤ H then some (q*x.1,x.2+1) else none)) [(1,0)]

end BudgetWalk.Ambient



/-! Additive integer upper bounds for the deficit of a product. -/
namespace BudgetWalk.Loss

def scale : Nat := 2^56

theorem compose {Q a b A B f F : Nat} (lb : b≤a)
    (x : Q*a ≤ Q*b+a*f) (y : Q*A ≤ Q*B+A*F) :
    Q*(a*A) ≤ Q*(b*B)+(a*A)*(f+F) := by
  calc
    Q*(a*A) = (Q*a)*A := by ring
    _ ≤ (Q*b+a*f)*A := Nat.mul_le_mul_right _ x
    _ = b*(Q*A)+a*A*f := by ring
    _ ≤ b*(Q*B+A*F)+a*A*f := Nat.add_le_add_right (Nat.mul_le_mul_left _ y) _
    _ = Q*(b*B)+b*(A*F)+a*A*f := by ring
    _ ≤ Q*(b*B)+a*(A*F)+a*A*f :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ lb) _) _
    _ = Q*(b*B)+(a*A)*(f+F) := by ring

def up (j p : Nat) := j*(p+1)
def down (j p : Nat) := j*p-1
def fee (j p : Nat) := scale*(j+1)/up j p+1
def bigFee (e H : Nat) := scale*(2*e+4)/(H+1)+1

theorem row (j p : Nat) (hj : 1 ≤ j) (hp : 2 ≤ p) :
    scale*up j p ≤ scale*down j p+up j p*fee j p := by
  have pos : 0 < up j p := Nat.mul_pos (by omega) (by omega)
  have cost := Nat.lt_mul_div_succ (scale*(j+1)) pos
  have posp := Nat.mul_pos (show 0<j by omega) (show 0<p by omega)
  have split : up j p = down j p+(j+1) := by
    simp only [up,down,Nat.mul_add,Nat.mul_one]; omega
  calc
    scale*up j p = scale*down j p+scale*(j+1) := by rw [split,Nat.mul_add]
    _ ≤ scale*down j p+up j p*fee j p := Nat.add_le_add_left (Nat.le_of_lt cost) _

theorem combineList (next : Nat → Nat) (fees : Nat → Nat)
    (h : ∀ p,2≤p → scale * up (next p) p ≤ scale * down (next p) p + up (next p) p * fees p) :
    ∀ xs : List Nat, (∀q ∈ xs, 2≤q) →
      scale*(xs.map (fun p => up (next p) p)).prod ≤
      scale*(xs.map (fun p => down (next p) p)).prod+
        (xs.map (fun p => up (next p) p)).prod*(xs.map fees).sum
  | [],_ => by simp
  | p::ps,pr => by
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    apply compose _ (h p (pr p (by simp))) (combineList next fees h ps (fun q h => pr q (by simp [h])))
    simp only [up,down,Nat.mul_add,Nat.mul_one]; omega

theorem conclude {Q c b u l f : Nat} (pos : 0<u)
    (canReach : c*l ≤ b*u) (loss : Q*u ≤ Q*l+u*f) : Q*c ≤ Q*b+c*f := by
  apply Nat.le_of_mul_le_mul_right (c:=u) _ pos
  calc
    Q*c*u = c*(Q*u) := by ring
    _ ≤ c*(Q*l+u*f) := Nat.mul_le_mul_left _ loss
    _ = Q*(c*l)+c*u*f := by ring
    _ ≤ Q*(b*u)+c*u*f := Nat.add_le_add_right (Nat.mul_le_mul_left _ canReach) _
    _ = (Q*b+c*f)*u := by ring

end BudgetWalk.Loss



/-! The loss certificate uses only integer products and the checked chain bounds. -/
namespace BudgetWalk.Loss

theorem big (e H : Nat) (high : 5 ≤ H) :
    scale*(H+1)^(e+1) ≤ scale*((H-1)^e*(H-3))+(H+1)^(e+1)*bigFee e H := by
  have a : H-3+4=H+1 := by omega
  have b : H-3+2=H-1 := by omega
  have h := tail_loss (H-3) e
  rw [a,b] at h
  have f := Nat.le_of_lt (Nat.lt_mul_div_succ (scale*(2*e+4)) (by omega : 0<H+1))
  calc
    _ ≤ scale*((H-1)^e*(H-3)+(2*e+4)*(H+1)^e) := Nat.mul_le_mul_left _ h
    _ = scale*((H-1)^e*(H-3)) + (scale*(2*e+4))*(H+1)^e := by ring
    _ ≤ scale*((H-1)^e*(H-3)) + ((H+1)*bigFee e H)*(H+1)^e :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ f) _
    _ = _ := by rw [pow_succ]; ring

theorem additive {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    scale*(2^256*A) ≤ scale*((2^256+1)*B) +
      (2^256*A)*(bigFee O.length H+(qs.map (fun p => fee (jump p) p)).sum) := by
  have reach := reach_numbers s high qs cp cover
  let U := (qs.map (fun p => up (jump p) p)).prod
  let D := (qs.map (fun p => down (jump p) p)).prod
  have all := combineList jump (fun p => fee (jump p) p) (fun p hp => row _ _ (jump_pos p) hp) qs cp
  have bigU : (H-1)^O.length*(H-3) ≤ (H+1)^(O.length+1) := by
    rw [pow_succ]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  have price := compose bigU (big O.length H high) all
  have posU : 0<U := List.prod_pos (fun v hv => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact Nat.mul_pos (by have := jump_pos p; omega) (by omega))
  apply conclude (u:=(H+1)^(O.length+1)*U) (l:=(H-1)^O.length*(H-3)*D)
    (Nat.mul_pos (Nat.pow_pos (by omega)) posU) _ price
  simpa only [U,D,up,down,Nat.mul_assoc] using reach

end BudgetWalk.Loss



/-! A packed prefix sum performs independent, carry-free integer sums in many states. -/
namespace BudgetWalk.Lanes

def base : Nat := 2^80
def spread : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2 + base * spread n (m/2)

def packed (n : Nat) (xs : List (Nat × Nat)) := (xs.map (fun x => spread n x.1*x.2)).sum
def total (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum
def lane (i : Nat) (xs : List (Nat × Nat)) :=
  (xs.map (fun x => if x.1.testBit i then x.2 else 0)).sum
def advance (xs : List (Nat × Nat)) := xs.map (fun x => (x.1/2,x.2))
def digit (data i : Nat) := (data >>> (80*i))%base

theorem lane_le (i : Nat) : ∀ xs, lane i xs ≤ total xs
  | [] => by simp [lane,total]
  | x::xs => by
    simp only [lane,total,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (lane_le i xs)
    split <;> omega

theorem step (n : Nat) : ∀ xs, packed (n+1) xs = lane 0 xs + base*packed n (advance xs)
  | [] => by simp [packed,lane,advance]
  | (m,v)::xs => by
    change (m%2+base*spread n (m/2))*v+packed (n+1) xs =
      ((if m.testBit 0 then v else 0)+lane 0 xs)+base*(spread n (m/2)*v+packed n (advance xs))
    rw [step n xs]
    have value : (if m.testBit 0 then v else 0) = (m%2)*v := by
      cases bit : m.testBit 0 with
      | false =>
        have odd := Nat.mod_two_eq_one_iff_testBit_zero (x:=m)
        simp [bit] at odd
        simp [odd]
      | true =>
        have odd := (Nat.mod_two_eq_one_iff_testBit_zero (x:=m)).mpr bit
        simp [odd]
    rw [value]; ring

theorem total_advance (xs) : total (advance xs)=total xs := by
  simp [total,advance,List.map_map,Function.comp_def]

theorem lane_advance (i : Nat) (xs) : lane i (advance xs)=lane (i+1) xs := by
  simp only [lane,advance,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [show x.1/2=x.1 >>> 1 by rw [Nat.shiftRight_eq_div_pow]]
  simp [Nat.testBit_shiftRight,Nat.add_comm]

theorem digit_succ (d i : Nat) : digit d (i+1) = digit (d/base) i := by
  simp only [digit,Nat.shiftRight_eq_div_pow,base,Nat.div_div_eq_div_mul]
  rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(80*i))]

theorem extracted : ∀ n i xs, i<n → total xs < base → digit (packed n xs) i=lane i xs
  | 0,_,_,lt,_ => by omega
  | n+1,0,xs,_,small => by
    rw [step]
    simp only [digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt ((lane_le 0 xs).trans_lt small)
  | n+1,i+1,xs,lt,small => by
    rw [digit_succ,step,Nat.add_mul_div_left _ _ (by decide : 0<base)]
    rw [Nat.div_eq_of_lt ((lane_le 0 xs).trans_lt small),Nat.zero_add]
    rw [extracted n i (advance xs) (by omega) (by rwa [total_advance]),lane_advance]

end BudgetWalk.Lanes



/-! A sparse state mask is already in the correct base for carry-free fee sums. -/
namespace BudgetWalk.Lanes
def basis : Nat → Nat
  | 0 => 0
  | n+1 => 1+base*basis n

def compress : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2+2*compress n (m/base)

theorem sparseDigits {n m : Nat} (h : (m &&& basis (n+1))=m) :
    m%base=m%2 ∧ ((m/base) &&& basis n)=m/base := by
  have low := congrArg (fun v : Nat => v%base) h
  simp only [basis,base,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left] at low
  have one : 1%2^80=1 := by decide
  have two : 2 ∣ base := by decide
  rw [one,Nat.and_one_is_mod] at low
  have hi := congrArg (fun v : Nat => v >>> 80) h
  rw [Nat.shiftRight_and_distrib] at hi
  simp only [Nat.shiftRight_eq_div_pow] at hi
  change m/base &&& ((1+base*basis n)/base)=m/base at hi
  have v : 0<base := by decide
  rw [Nat.add_mul_div_left _ _ v,show 1/base=0 by decide,Nat.zero_add] at hi
  change m%base%2=m%base at low
  rw [Nat.mod_mod_of_dvd _ two] at low
  exact ⟨low.symm,hi⟩

theorem recovers : ∀ n m, (m &&& basis n)=m → spread n (compress n m)=m
  | 0,m,h => by simpa [basis,spread,compress] using h
  | n+1,m,h => by
    obtain ⟨lo,hi⟩ := sparseDigits h
    have small := Nat.mod_lt m (by decide : 0<2)
    simp only [compress,spread,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<2)]
    rw [Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,Nat.zero_add,recovers n _ hi,←lo,Nat.mod_add_div]

theorem compressedBit : ∀ n m i, i<n → (compress n m).testBit i=m.testBit (80*i)
  | 0,_,_,lt => by omega
  | n+1,m,0,_ => by
    rw [Nat.mul_zero,compress]
    apply Bool.eq_iff_iff.mpr
    rw [←Nat.mod_two_eq_one_iff_testBit_zero,←Nat.mod_two_eq_one_iff_testBit_zero,Nat.add_mul_mod_self_left,Nat.mod_mod]
  | n+1,m,i+1,lt => by
    rw [compress,←Nat.testBit_div_two]
    have small := Nat.mod_lt m (by decide : 0<2)
    rw [Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.div_eq_of_lt small,Nat.zero_add]
    rw [compressedBit n _ i (by omega),show m/base=m >>> 80 by rw [Nat.shiftRight_eq_div_pow]; rfl,Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm]

end BudgetWalk.Lanes


namespace BudgetWalk.Lanes

structure Charge where
  p : Nat
  mask : Nat
  value : Nat
  w : Nat := 1
  j : Nat := 1
  i : Nat := 0
  deriving DecidableEq, Lean.ToExpr

def Charge.pair (a : Charge) := (a.mask,a.value)
end BudgetWalk.Lanes



/-! Each sparse prefix contains both the number and the cost of the active rows. -/
namespace BudgetWalk.Prices
open Lanes Loss

def radix : Nat := 65536
def token (fee : Nat) := 1+radix*fee
def stamped (i : Nat) (xs : List Charge) := xs.filter (fun a => a.mask.testBit (80*i))
def totalValue (xs : List Charge) := (xs.map Charge.value).sum

def compact (n : Nat) (xs : List Charge) :=
  xs.map (fun x => (compress n x.mask,x.value))

theorem replaceMask (n : Nat) (xs : List Charge) (ok : ∀ a ∈ xs,a.mask &&& basis n=a.mask) :
    (xs.map (fun x => x.mask*x.value)).sum=packed n (compact n xs) := by
  simp only [packed,compact,List.map_map,Function.comp_def]
  congr 1
  exact List.map_congr_left (fun x hx => by rw [recovers n x.mask (ok x hx)])

theorem activeValue (n i : Nat) (idx : i<n) : ∀ xs, lane i (compact n xs) = totalValue (stamped i xs)
  | [] => rfl
  | a::xs => by
    change (if (compress n a.mask).testBit i then a.value else 0)+lane i (compact n xs)=_
    rw [compressedBit n _ i idx,activeValue n i idx xs]
    simp only [stamped,List.filter_cons]
    split <;> simp_all [totalValue]

theorem exactDigit (n i : Nat) (xs : List Charge) (idx : i<n) (ok : ∀ a ∈ xs,a.mask &&& basis n=a.mask)
    (small : totalValue xs < base) :
    digit ((xs.map (fun x => x.mask*x.value)).sum) i=totalValue (stamped i xs) := by
  rw [replaceMask n xs ok,extracted n i _ idx,activeValue n i idx]
  simpa [total,compact,totalValue,List.map_map,Function.comp_def] using small

theorem splitToken (xs : List Charge) (fee : Charge → Nat)
    (correct : ∀ a ∈ xs,a.value=token (fee a)) :
    totalValue xs=xs.length+radix*(xs.map fee).sum := by
  induction xs with
  | nil => simp [totalValue]
  | cons a xs ih =>
    change a.value+totalValue xs=_ 
    rw [correct a (by simp),ih (fun b hb => correct _ (List.mem_cons_of_mem _ hb))]
    simp only [List.length_cons,List.map_cons,List.sum_cons,token,Nat.mul_add]
    omega

def before (k : Nat) (xs : List Charge) := xs.filter (fun a => a.p<k)
def window (l h : Nat) (xs : List Charge) := xs.filter (fun a => decide (l≤a.p ∧ a.p<h))

theorem splitWindow (l h i : Nat) (lh : l≤h) : ∀ xs,
    totalValue (stamped i (before h xs)) =
    totalValue (stamped i (before l xs))+totalValue (stamped i (window l h xs))
  | [] => rfl
  | a::xs => by
    have ih := splitWindow l h i lh xs
    by_cases bit : a.mask.testBit (80*i)
    all_goals by_cases low : a.p < l
    all_goals by_cases high : a.p < h
    all_goals simp_all [before,window,stamped,totalValue,List.filter_cons,Bool.and_eq_true,Nat.not_le,Nat.not_lt]
    all_goals omega

end BudgetWalk.Prices


/-! Certified sparse prefix queries over sorted candidate primes. -/
namespace BudgetWalk.Book
open Lanes Prices
inductive Prefix where
  | nil
  | node (a : Charge) (sum : Nat) (left right : Prefix)
  deriving Lean.ToExpr

def Prefix.items : Prefix → List Charge
  | .nil => []
  | .node a _ l r => l.items ++ a :: r.items

def Prefix.ok (n lo hi : Nat) : Prefix → Bool
  | .nil => true
  | .node a _ l r => decide (lo ≤ a.p ∧ a.p < hi) && l.ok n lo a.p && r.ok n (a.p+1) hi

def cost (n : Nat) (xs : List Charge) := (xs.map (fun a => a.mask*a.value)).sum

def Prefix.read (n k : Nat) (t : Prefix) := cost n (t.items.filter (fun a => a.p<k))

theorem bounds {n lo hi : Nat} : ∀ t : Prefix, t.ok n lo hi=true →
    ∀ a ∈ t.items, lo ≤ a.p ∧ a.p < hi
  | .nil,_,a,h => by simp [Prefix.items] at h
  | .node x v l r,ok,a,h => by
    simp only [Prefix.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    change a ∈ l.items++x::r.items at h
    rcases List.mem_append.mp h with left | right
    · have b := bounds l ok.1.2 a left
      exact ⟨b.1,b.2.trans ok.1.1.2⟩
    · rcases List.mem_cons.mp right with rfl | right
      · exact ok.1.1
      · have b := bounds r ok.2 a right
        exact ⟨ok.1.1.1.trans ((Nat.le_succ _).trans b.1),b.2⟩

theorem prefixValue {n lo hi k : Nat} (t : Prefix) (_ : t.ok n lo hi=true) :
    t.read n k=cost n (t.items.filter (fun a => a.p<k)) := rfl

theorem price_order {n lo hi : Nat} : ∀ t : Prefix,t.ok n lo hi=true → t.items.Pairwise (fun a b => a.p≤b.p)
  | .nil,_ => by simp [Prefix.items]
  | .node x _ l r,yes => by
    simp only [Prefix.ok,Bool.and_eq_true] at yes
    apply List.pairwise_append.mpr
    refine ⟨price_order l yes.1.2,List.pairwise_cons.mpr ⟨?_,price_order r yes.2⟩,?_⟩
    · intro a ha
      exact (Nat.le_succ _).trans (bounds r yes.2 _ ha).1
    · intro a ha b hb
      have left := (bounds l yes.1.2 a ha).2
      rcases List.mem_cons.mp hb with rfl | rest
      · exact left.le
      · have right := (bounds r yes.2 _ rest).1
        omega

def Prefix.find (p : Nat) : Prefix → Option Charge
  | .nil => none
  | .node x _ l r => if p<x.p then l.find p else if x.p<p then r.find p else some x

theorem find_mem {p : Nat} {x : Charge} : ∀ t : Prefix,t.find p=some x → x ∈ t.items
  | .nil,h => by simp [Prefix.find] at h
  | .node a v l r,h => by
    simp only [Prefix.find] at h
    simp only [Prefix.items,List.mem_append,List.mem_cons]
    split at h
    · exact Or.inl (find_mem l h)
    split at h
    · exact Or.inr (Or.inr (find_mem r h))
    · exact Or.inr (Or.inl (Option.some.inj h).symm)

theorem found {n lo hi : Nat} : ∀ t : Prefix,t.ok n lo hi=true → ∀ a ∈ t.items,t.find a.p=some a
  | .nil,_,a,h => by simp [Prefix.items] at h
  | .node x v l r,yes,a,h => by
    simp only [Prefix.ok,Bool.and_eq_true] at yes
    simp only [Prefix.find]
    change a ∈ l.items++x::r.items at h
    rcases List.mem_append.mp h with left | right
    · exact (if_pos (bounds l yes.1.2 a left).2).trans (found l yes.1.2 a left)
    rcases List.mem_cons.mp right with rfl | right
    · simp
    · have le := (bounds r yes.2 a right).1
      rw [if_neg (by omega),if_pos (by omega)]
      exact found r yes.2 a right

theorem total_sub {xs ys : List Charge} (sub : xs.Sublist ys) : totalValue xs ≤ totalValue ys := by
  induction sub with
  | slnil => rfl
  | cons a _ ih => exact ih.trans (Nat.le_add_left _ _)
  | cons_cons a _ ih => exact Nat.add_le_add_left ih _
  
theorem prefixDigit {n lo hi i : Nat} (t : Prefix) (yes : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base) (k : Nat) :
    digit (t.read n k) i=totalValue (stamped i (before k t.items)) := by
  rw [prefixValue t yes]
  apply exactDigit n i _ idx
  · intro x hx
    exact mask x (List.mem_filter.mp hx).1
  · exact (total_sub List.filter_sublist).trans_lt small

theorem windowValue {n lo hi i l h : Nat} (t : Prefix) (yes : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base) (lim : l≤h) :
    digit (t.read n h) i-digit (t.read n l) i=totalValue (stamped i (window l h t.items)) := by
  rw [prefixDigit t yes idx mask small,prefixDigit t yes idx mask small,splitWindow l h i lim]
  omega
end BudgetWalk.Book



/-! The two fields of a range certificate give its precise number of entries and its additive cost. -/
namespace BudgetWalk.Book
open Lanes Prices Loss
def active (i l h : Nat) (t : Prefix) := stamped i (window l h t.items)
def reading (n i l h : Nat) (t : Prefix) := digit (t.read n h) i-digit (t.read n l) i
def chargeFee (x : Charge) := fee x.j x.p

theorem active_sub (i l h : Nat) (t : Prefix) : (active i l h t).Sublist t.items :=
  List.filter_sublist.trans List.filter_sublist

theorem membership {i l h : Nat} {t : Prefix} {x : Charge} :
    x ∈ active i l h t ↔ x ∈ t.items ∧ l≤x.p ∧ x.p<h ∧ x.mask.testBit (80*i)=true := by
  simp only [active,stamped,window,List.mem_filter,decide_eq_true_eq]; tauto

theorem fields {n lo hi i l h : Nat} {t : Prefix} (ok : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base)
    (count : t.items.length < radix) (costs : ∀ x ∈ t.items,x.value=token (chargeFee x)) (lim : l≤h) :
    reading n i l h t % radix=(active i l h t).length ∧
    reading n i l h t / radix=((active i l h t).map chargeFee).sum := by
  have size := (active_sub i l h t).length_le.trans_lt count
  have val := windowValue t ok idx mask small lim
  change reading n i l h t=totalValue (active i l h t) at val
  rw [splitToken _ chargeFee (fun x hx => costs x ((active_sub i l h t).subset hx))] at val
  rw [val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt size,Nat.add_mul_div_left _ _ (by decide : 0<radix),Nat.div_eq_of_lt size,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem covers_by_count {picks : List Nat} {xs : List Charge} (distinct : picks.Nodup)
    (cover : ∀ q ∈ picks,∃ x ∈ xs,x.p=q) (size : xs.length ≤ picks.length) :
    ∀ x ∈ xs,x.p ∈ picks := by
  have sub : picks.Subperm (xs.map Charge.p) := distinct.subperm (fun q h => by
    obtain ⟨x,hx,eq⟩ := cover _ h
    exact List.mem_map.mpr ⟨x,hx,eq⟩)
  obtain ⟨cs,perm,rest⟩ := sub
  have eqLen := perm.length_eq
  have equal : cs=xs.map Charge.p := rest.eq_of_length_le (by simpa using (show xs.length ≤ cs.length by omega))
  intro x hx
  rw [equal] at perm
  exact perm.mem_iff.mp (List.mem_map_of_mem hx)

end BudgetWalk.Book


/-! Every eligible true prime occurs in the certified price book with the required charge and successor. -/
namespace BudgetWalk.Market
open Mask Ambient Lanes Prices
def permits (tree : Book.Prefix) (m p w j i : ℕ) : Bool :=
  match tree.find p with
  | none => false
  | some a => a.p==p && a.w==w && a.i==i && a.j==j && (m &&& a.mask == m)

theorem permits_sound {tree : Book.Prefix} {m p w j i b : ℕ} (ok : permits tree m p w j i=true)
    (bit : m.testBit b=true) :
    ∃ x ∈ tree.items,x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=j ∧ x.mask.testBit b=true := by
  unfold permits at ok
  split at ok
  · contradiction
  · rename_i x found
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    have eq := congrArg (fun v : Nat => v.testBit b) ok.2
    simp only [Nat.testBit_and,bit,Bool.true_and] at eq
    exact ⟨x,Book.find_mem tree found,ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,eq⟩
def allowed (tree : Book.Prefix) (m p w j : ℕ) :=
  match tree.find p with
  | none => false
  | some a => a.p==p && a.w==w && (w <<< a.i)==p+1 && a.j==j && (m &&& a.mask == m)

theorem permits_of {tree : Book.Prefix} {m p w j i : ℕ} (wp : 0<w) (shape : p+1=2^i*w)
    (yes : allowed tree m p w j=true) : permits tree m p w j i=true := by
  unfold allowed at yes
  unfold permits
  cases result : tree.find p with
  | none => simp [result] at yes
  | some a =>
    simp only [result,Bool.and_eq_true,beq_iff_eq] at yes ⊢
    obtain ⟨⟨⟨⟨hp,hw⟩,pw⟩,hj⟩,mask⟩ := yes
    have eq : 2^a.i*w=2^i*w := by simpa [Nat.shiftLeft_eq,Nat.mul_comm] using pw.trans shape
    have identical := Nat.eq_of_mul_eq_mul_right wp eq
    have ex := congrArg Nat.log2 identical
    simp only [Nat.log2_two_pow] at ex
    exact ⟨⟨⟨⟨hp,hw⟩,ex⟩,hj⟩,mask⟩
def rowOK (pool : ℕ → RowData) (tree : Book.Prefix) (low : ℕ) (levels : Levels)
    (w m n : ℕ) : Bool :=
  let r := pool w
  let H := levels.cap m
  (r.w==w) && decide (H < 2^(r.k+1)*w) && r.hits.all fun z =>
    let p := hitPrime z
    decide (p<low ∨ H≤p ∨ (p≤547 ∧ p∈fixed)) || allowed tree m p w (hitJump z)

theorem rowOK_sound {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true)
    {tree : Book.Prefix} {low w m n i p : ℕ} {levels : Levels}
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : Nat.Prime p) (lo : low ≤ p)
    (hi : p < levels.cap m) (nf : p ∉ fixed) (ok : rowOK pool tree low levels w m n = true) :
    permits tree m p w (jump p) i = true := by
  simp only [rowOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨tag,cap⟩,hits⟩ := ok
  obtain ⟨j,rfl⟩ : ∃ j,i=j+1 := ⟨i-1,by omega⟩
  have small : j < (pool w).k := by
    by_contra! h
    have v := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : (pool w).k+1 ≤ j+1))
    omega
  have e : 2^j*(2*(pool w).w)-1=p := by rw [tag,←mul_assoc,←pow_succ,←eq]; omega
  have val := valid w
  simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at val
  have mem := verifyRow_sound (pool w).k (2*(pool w).w) (pool w).cert j small val.1 (e ▸ pr)
  rw [e] at mem
  obtain ⟨z,hz,hp⟩ := List.mem_map.mp mem
  have h := hits z hz
  have wp : 0 < w := by
    by_contra! h
    have hw : w=0 := by omega
    rw [hw,Nat.mul_zero] at eq
    omega
  apply permits_of wp eq
  simpa only [hp,val.2 z hz,not_lt.mpr lo,not_le.mpr hi,nf,and_false,or_self,decide_false,Bool.false_or] using h


theorem mask_cover {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true)
    {tree : Book.Prefix} {U O F : List ℕ} {w p i low start H b : ℕ} {levels : Levels} {tag : ℕ → ℕ}
    (hm : levels.sorted=true)
    (base : rowOK pool tree low levels 1 start 0 = true)
    (all : scan tag levels (rowOK pool tree low levels) U 1 start 0 = true)
    (sub : O.Subperm U) (positive : ∀ q ∈ O,0<q) (sp : (w,F) ∈ splits O)
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : p.Prime) (lo : low≤p) (hi : p<H) (nf : p∉fixed)
    (limit : H ≤ levels.cap (fold tag start O)) (bitOn : (fold tag start O).testBit b=true) :
    ∃ x ∈ tree.items, x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit b=true := by
  obtain ⟨S,hs,prod,len⟩ := Ambient.picked sp
  obtain ⟨V,perm,subV⟩ := hs.subperm.trans sub
  have sv : V ⊆ O := fun q h => hs.subset (perm.mem_iff.mp h)
  have pc := levels.monotone hm (smaller tag start sv)
  have value : V.prod=w := perm.prod_eq.trans prod
  have two := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
  simp only [pow_one] at two
  have bound : 2*(1*V.prod) ≤ levels.cap (fold tag start V) := by rw [one_mul,value]; omega
  have ok := scan_sound tag levels _ hm subV 1 start 0 (fun q h => positive q (sv h)) base bound all
  have length : V.length=O.length-F.length := by have := perm.length_eq; omega
  simp only [one_mul,zero_add,value,length] at ok
  have hit := rowOK_sound valid ip eq pr lo (hi.trans_le (limit.trans pc)) nf ok
  obtain ⟨b0,bo⟩ := (bit tag b start O).mp bitOn
  have ba := (bit tag b start V).mpr ⟨b0, fun q h => bo q (sv h)⟩
  exact permits_sound hit ba

end BudgetWalk.Market



/-! Joint registration of the price book, the dyadic domain, and the per-state readouts. -/
namespace BudgetWalk.Mask
inductive Names where
  | nil
  | node (q mask : Nat) (left right : Names)
  deriving Lean.ToExpr

def Names.get (q : Nat) : Names → Nat
  | .nil => 0
  | .node p m l r => if q<p then l.get q else if p<q then r.get q else m

def Names.keys : Names → List Nat
  | .nil => []
  | .node p _ l r => l.keys++p::r.keys

theorem Names.present {q i : Nat} : ∀ ns : Names,(ns.get q).testBit i=true → q ∈ ns.keys
  | .nil,h => by simp [get] at h
  | .node p m l r,h => by
    simp only [get] at h
    simp only [keys,List.mem_append,List.mem_cons]
    split at h
    · exact Or.inl (l.present h)
    split at h
    · exact Or.inr (Or.inr (r.present h))
    · exact Or.inr (Or.inl (by omega))

theorem Names.covered (ns : Names) {m i : Nat} {O : List Nat} (h : (fold (fun q => ns.get q) m O).testBit i=true) :
    O ⊆ ns.keys := fun q hq => ns.present (((bit _ _ _ _).mp h).2 q hq)

end BudgetWalk.Mask

namespace BudgetWalk.Book.Sweep
open Lanes Prices
structure Event where
  stop : Nat
  lane : Nat
  amount : Nat

def cash (xs : List Charge) := (xs.map (fun x => x.mask*x.value)).sum
def price (k : Nat) (xs : List Charge) := cash (xs.filter (fun a => a.p<k))
def strict {α : Type} (v : Nat) (f : Nat → α) : α :=
  match v with
  | 0 => f 0
  | n+1 => f (n+1)
theorem strict_eq {α : Type} (v : Nat) (f : Nat → α) : strict v f=f v := by cases v <;> rfl

def test (e : Event) (low acc : Nat) := decide (low≤e.stop) && e.amount==digit acc e.lane

def check (query : Nat → Event) : Nat → List Nat → List Charge → Nat → Nat → Bool
  | _,[],_,_,_ => true
  | 0,_::_,_,_,_ => false
  | k+1,i::is,[],low,acc => test (query i) low acc && check query k is [] low acc
  | k+1,i::is,a::as,low,acc =>
    if (query i).stop≤a.p then
      test (query i) low acc && check query k is (a::as) low acc
    else strict (acc+a.mask*a.value) (fun cost => check query k (i::is) as (max low (a.p+1)) cost)

theorem correct (query : Nat → Event) : ∀ fuel ids xs low acc,
    xs.Pairwise (fun a b => a.p≤b.p) → check query fuel ids xs low acc=true →
    ∀ i∈ids,low≤(query i).stop ∧ (query i).amount=digit (acc+price (query i).stop xs) (query i).lane := by
  intro fuel
  induction fuel with
  | zero =>
    intro ids xs low acc _ yes i mem
    cases ids with
    | nil => simp at mem
    | cons j js => simp [check] at yes
  | succ fuel ih =>
    intro ids xs low acc order yes i mem
    cases ids with
    | nil => simp at mem
    | cons j js =>
      cases xs with
      | nil =>
        simp only [check,Bool.and_eq_true] at yes
        rcases List.mem_cons.mp mem with rfl | tail
        · simpa [test,price,cash] using yes.1
        · exact ih _ _ low acc (by simp) yes.2 i tail
      | cons a as =>
        obtain ⟨first,sorted⟩ := List.pairwise_cons.mp order
        simp only [check,strict_eq] at yes
        split at yes
        · rename_i small
          simp only [Bool.and_eq_true] at yes
          obtain ⟨passed,next⟩ := yes
          rcases List.mem_cons.mp mem with rfl | tail
          · have empty : ((a::as).filter (fun x => x.p < (query i).stop))=[] := List.filter_eq_nil_iff.mpr (by
              intro x hx
              have lb : a.p≤x.p := (List.mem_cons.mp hx).elim (fun eq => eq ▸ le_rfl) (first _)
              simp [not_lt.mpr (small.trans lb)])
            simpa [price,empty,cash,test] using passed
          · exact ih _ _ low acc order next i tail
        · have h := ih _ _ (max low (a.p+1)) (acc+a.mask*a.value) sorted yes i mem
          have lt : a.p<(query i).stop := by have := h.1; omega
          have pl : price (query i).stop (a::as)=a.mask*a.value+price (query i).stop as := by
            simp [price,cash,List.filter_cons,lt]
          -- The lower end of the current scan interval is itself checked against the next atom.
          exact ⟨by omega,by simpa only [pl,Nat.add_assoc] using h.2⟩
end BudgetWalk.Book.Sweep

namespace BudgetWalk.Book.Sweep
open Lanes
structure Packet where
  cuts : Nat
  amounts : Nat
  order : List Nat
  deriving Lean.ToExpr

def slot (z i : Nat) := (z >>> (96*i)) % (2^96)
def Packet.query (t : Packet) (i : Nat) : Event := ⟨slot t.cuts i,i/3,slot t.amounts i⟩
def marks : List Nat → Nat
  | [] => 0
  | i::is => (2^i) ||| marks is

theorem marked {i : Nat} : ∀ ids : List Nat,(marks ids).testBit i=true → i∈ids
  | [],h => by simp [marks] at h
  | j::js,h => by
    simp only [marks,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with eq | h
    · simp_all
    · exact List.mem_cons_of_mem _ (marked js h)

def Packet.ok (p : Packet) (n : Nat) (xs : List Charge) : Bool :=
  let seen := marks p.order
  (List.range (3*n)).all (fun i => seen.testBit i) &&
    check p.query (p.order.length+xs.length+1) p.order xs 0 0

theorem Packet.sound {p : Packet} {n : Nat} {xs : List Charge}
    (sorted : xs.Pairwise (fun a b => a.p≤b.p)) (ok : p.ok n xs=true) {i : Nat} (hi : i<3*n) :
    slot p.amounts i = Lanes.digit (price (slot p.cuts i) xs) (i/3) := by
  simp only [Packet.ok,Bool.and_eq_true,List.all_eq_true] at ok
  have mem := marked p.order (ok.1 i (List.mem_range.mpr hi))
  simpa [Packet.query] using (correct _ _ _ _ _ _ sorted ok.2 i mem).2
end BudgetWalk.Book.Sweep

namespace BudgetWalk.Market.LinearBoard

def rising (a : Nat) : List Nat → Bool
  | [] => true
  | b::bs => decide (a≤b) && rising b bs
theorem ascending (a : Nat) : ∀ xs,rising a xs=true → (a::xs).Pairwise (·≤·)
  | [],_ => by simp
  | b::bs,h => by
    simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := ascending b bs h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,tail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp tail).1 x rest)
def sorted (xs : List Nat) := rising 0 xs
theorem sound {xs : List Nat} (h : sorted xs=true) : xs.Pairwise (·≤·) := (List.pairwise_cons.mp (ascending 0 xs h)).2
end BudgetWalk.Market.LinearBoard

namespace BudgetWalk.Market
open Ambient Mask Lanes Prices Book

structure Board where
  reserves : List ℕ
  low : ℕ
  levels : Levels
  tags : Names
  start : ℕ
  n : ℕ
  top : ℕ
  book : Book.Prefix
  packet : Sweep.Packet
  deriving Lean.ToExpr

def eligible (mask : ℕ) (x : Charge) := decide (2≤x.p) &&
  (x.mask &&& mask == x.mask) && (x.value == token (chargeFee x))

def boardOK (pool : ℕ → RowData) (t : Board) : Bool := (t.start==basis t.n) && (
  t.packet.ok t.n t.book.items && t.levels.sorted && (
  let test := rowOK pool t.book t.low t.levels
  (t.tags.keys == t.reserves) && LinearBoard.sorted t.reserves && t.book.ok t.n 0 t.top &&
    t.book.items.all (eligible t.start) && decide (totalValue t.book.items < base ∧ t.book.items.length < radix) &&
    test 1 t.start 0 && fast (fun q => t.tags.get q) t.levels test t.reserves 1 t.start 0 (t.levels.cap t.start)))

structure BoardSound (t : Board) : Prop where
  packet : t.packet.ok t.n t.book.items=true
  names : t.tags.keys=t.reserves
  ok : t.book.ok t.n 0 t.top=true
  costs : ∀ x ∈ t.book.items,2≤x.p ∧ x.mask &&& basis t.n=x.mask ∧ x.value=token (chargeFee x)
  limits : totalValue t.book.items < base ∧ t.book.items.length < radix
  cover : ∀ {O F : List ℕ} {w p i b H : ℕ}, O.Subperm t.reserves → (∀q ∈ O,0<q) →
    (w,F) ∈ splits O → 1 ≤ i → p+1=2^i*w → p.Prime → t.low≤p → p<H → p∉fixed →
    H ≤ t.levels.cap (fold (fun q => t.tags.get q) t.start O) →
    (fold (fun q => t.tags.get q) t.start O).testBit (80*b)=true →
    ∃ x ∈ t.book.items,x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit (80*b)=true

theorem audit {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true) (t : Board) (ok : boardOK pool t=true) :
    BoardSound t := by
  simp only [boardOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨initial,ok⟩ := ok
  obtain ⟨⟨packet,hm⟩,⟨⟨⟨⟨⟨⟨names,sorted⟩,book⟩,items⟩,size⟩,first⟩,all⟩⟩ := ok
  have sorted := LinearBoard.sound sorted
  rw [fast_eq _ _ _ hm _ _ _ _ sorted] at all
  refine ⟨packet,beq_iff_eq.mp names,book,?_,size,?_⟩
  · intro x hx
    specialize items x hx
    simp only [eligible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at items
    rw [beq_iff_eq.mp initial] at items
    exact ⟨items.1.1,items.1.2,items.2⟩
  · intro O F w p i b H sub pos sp ip eq pr lo hi nf lim bit
    exact mask_cover valid hm first all sub pos sp ip eq pr lo hi nf lim bit

def lookupPrice (b : Board) (i kind k : Nat) :=
  let id := 3*i+kind
  if Sweep.slot b.packet.cuts id=k then Sweep.slot b.packet.amounts id else digit (b.book.read b.n k) i

theorem lookup_eq {b : Board} (ok : BoardSound b) {i kind k : Nat} (idx : i<b.n) (ty : kind<3) :
    lookupPrice b i kind k=digit (b.book.read b.n k) i := by
  simp only [lookupPrice]
  split
  · rename_i matchCut
    have h := Sweep.Packet.sound (price_order _ ok.ok) ok.packet (i:=3*i+kind) (by omega)
    rw [matchCut,show (3*i+kind)/3=i by omega] at h
    exact h
  · rfl
def rangePrice (b : Board) (i u v l h : Nat) := lookupPrice b i v h-lookupPrice b i u l
theorem range_eq {b : Board} (ok : BoardSound b) {i u v l h : Nat} (idx : i<b.n) (hu : u<3) (hv : v<3) :
    rangePrice b i u v l h=reading b.n i l h b.book := by
  simp only [rangePrice,lookup_eq ok idx hu,lookup_eq ok idx hv,reading]

theorem read_fields {t : Board} (s : BoardSound t) {i l h : ℕ} (idx : i<t.n) (lim : l≤h) :
    reading t.n i l h t.book % radix=(active i l h t.book).length ∧
    reading t.n i l h t.book / radix=((active i l h t.book).map chargeFee).sum :=
  fields s.ok idx (fun _ hx => (s.costs _ hx).2.1) s.limits.1 s.limits.2 (fun _ hx => (s.costs _ hx).2.2) lim

end BudgetWalk.Market



/-! The least prime lies below the certified cutoff and has an explicitly checked successor. -/
namespace BudgetWalk.Market
open Mask Ambient Lanes Prices Book Loss

structure Claim where
  b : ℕ
  cutoff : ℕ
  exactProduct : Bool
  picks : List ℕ
  deriving Lean.ToExpr

def fails (board : Board) (c : Claim) (A B H n : ℕ) : Bool :=
  let V := c.cutoff
  if c.exactProduct then
    let xs := active c.b V H board.book
    xs.all (fun x => x.j==jump x.p) && decide (((2^256+1)*B*(H+1)^(n+1))*(xs.map (fun x => x.j*(x.p+1))).prod <
      (2^256*A*(H-1)^n*(H-3))*(xs.map (fun x => x.j*x.p-1)).prod)
  else decide (scale*((2^256+1)*B)+(2^256*A)*(bigFee n H+rangePrice board c.b 1 2 V H / radix)<scale*(2^256*A))

theorem fails_sound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {board : Board} {c : Claim}
    (s : Feasible R O N A B) (ok : BoardSound board) (high : 5≤H) (idx : c.b<board.n)
    (low : c.cutoff≤H) (run : fails board c A B H O.length=true)
    (cover : ∀ q ∈ R,q<H → (∀ r ∈ R, ¬r ∣ q+1) → ∃ x ∈ active c.b c.cutoff H board.book,x.p=q ∧ x.j=jump q) : False := by
  let xs := active c.b c.cutoff H board.book
  let qs := xs.map Charge.p
  have lift : ∀ q ∈ R,q<H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := fun q h hh hr =>
    by
      obtain ⟨x,hx,eq,_⟩ := cover q h hh hr
      exact List.mem_map.mpr ⟨x,hx,eq⟩
  have cost (x : Charge) (hx : x ∈ xs) := ok.costs x ((active_sub _ _ _ _).subset hx)
  have cp : ∀ q ∈ qs,2≤q := by
    intro q h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (cost _ hx).1
  simp only [fails,range_eq ok idx (by decide : 1<3) (by decide : 2<3)] at run
  split at run
  · simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at run
    have actual : ∀ x∈xs,x.j=jump x.p := run.1
    have reach := reach_numbers s high qs cp lift
    have eq₁ : xs.map (fun x => x.j*x.p-1) = qs.map (fun q => jump q*q-1) := by
      simp only [qs,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by rw [actual x hx])
    have eq₂ : xs.map (fun x => x.j*(x.p+1)) = qs.map (fun q => jump q*(q+1)) := by
      simp only [qs,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by rw [actual x hx])
    exact (not_lt_of_ge reach) (eq₁ ▸ eq₂ ▸ of_decide_eq_true run.2)
  · let ys := xs.filter (fun x => x.j=jump x.p)
    let ps := ys.map Charge.p
    have reach := additive s high ps (by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact (cost _ (List.mem_filter.mp hx).1).1) (by
      intro q h hh hr
      obtain ⟨x,hx,ep,ej⟩ := cover q h hh hr
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simpa [ep] using ej⟩,ep⟩)
    have eqs : ys.map chargeFee = ps.map (fun p => fee (jump p) p) := by
      simp only [ps,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by simp only [chargeFee,of_decide_eq_true (List.mem_filter.mp hx).2])
    have sub : (ys.map chargeFee).sum ≤ (xs.map chargeFee).sum :=
      ((List.filter_sublist (l:=xs)).map chargeFee).sum_le_sum (by simp)
    have fees := (read_fields ok idx low).2
    change reading board.n c.b c.cutoff H board.book / radix = (xs.map chargeFee).sum at fees
    rw [eqs,←fees] at sub
    exact (not_lt_of_ge (reach.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left sub _)) _))) (of_decide_eq_true run)


def pickedOK (board : Board) (c : Claim) (L t : ℕ) (O : List ℕ)
    (next : ℕ → ℕ → List ℕ → Bool) (p : ℕ) : Bool :=
  match board.book.find p with
  | none => false
  | some x => decide (L≤x.p ∧ x.p<c.cutoff ∧ x.p=p) && x.mask.testBit (80*c.b) &&
      next (p+1) (t+x.i) (p::(remains O x.w).reverse)

end BudgetWalk.Market
namespace BudgetWalk.Market
open Ambient Mask Book Lanes Prices Loss
structure Trace where
  key : Key
  low : Nat
  high : Nat
  v : Nat
  exactFlag : Bool
  picks : List Nat

def names (a : Array (Nat × Nat)) : Nat → Nat → Nat → Names
  | 0,_,_ => .nil
  | k+1,l,h => if h≤l then .nil else
    let mid := (l+h)/2
    let (q,m) := a[mid]?.getD (0,0)
    .node q m (names a k l mid) (names a k (mid+1) h)

def priceTree (a : Array Charge) : Nat → Nat → Nat → Book.Prefix
  | 0,_,_ => .nil
  | k+1,l,h => if h≤l then .nil else
    let mid := (l+h)/2
    let x := a[mid]?.getD ⟨0,0,0,0,0,0⟩
    let left := priceTree a k l mid
    let right := priceTree a k (mid+1) h
    .node x 0 left right

def packet (states : List Trace) (entries : Array Charge) : Sweep.Packet := Id.run do
  let cuts := (states.flatMap (fun a => [a.low,a.v,a.high])).toArray
  let ids := (Array.range cuts.size).qsort (fun i j => cuts[i]!<cuts[j]!)
  let mut amounts := Array.replicate cuts.size 0
  let mut pos := 0
  let mut acc := 0
  for id in ids do
    while pos < entries.size do
      let a := entries[pos]?.getD ⟨0,0,0,0,0,0⟩
      if cuts[id]!≤a.p then break
      acc := acc+a.mask*a.value
      pos := pos+1
    amounts := amounts.set! id (digit acc (id/3))
  let pack := fun (a : Array Nat) => a.foldr (fun x z => x+(z <<< 96)) 0
  return ⟨pack cuts,pack amounts,ids.toList⟩

def make (pool : ℕ → RowData) (states : List Trace) : Board := Id.run do
  let mut tags : Std.HashMap Nat Nat := {}
  let mut used : Std.HashMap Nat Nat := {}
  let mut mark := 1
  let mut start := 0
  let mut caps : Array (Nat × Nat) := #[(0,0)]
  let mut low := (states.head?.map Trace.low).getD 0
  for a in states do
    for q in a.key.O do tags := tags.insert q (tags.getD q 0 ||| mark)
    caps := caps.push (mark,a.high)
    start := start ||| mark
    mark := mark <<< 80
    low := min low a.low
    if 0<a.high then
      for (w,_) in products a.high a.key.O do used := used.insert w a.high
  let base := tags.toList.mergeSort (fun a b => a.1≤b.1)
  let qs := (base.flatMap (fun x => List.replicate (states.foldl (fun k a => max k (a.key.O.count x.1)) 1) x)).toArray
  let mut atoms : List Charge := []
  for (w,H) in used.toList do
    let m := qs.foldl (fun v qm => if w%qm.1==0 then v &&& qm.2 else v) start
    for z in (pool w).hits do
      let p := hitPrime z
      if low≤p ∧ p<H ∧ (547<p ∨ p∉fixed) then
        let j := hitJump z
        atoms := ⟨p,m,token (fee j p),w,j,((p+1)/w).log2⟩::atoms
  let entries := (atoms.mergeSort (fun a b => a.p≤b.p)).toArray
  return ⟨qs.toList.map Prod.fst,low,highTree caps (caps.size.log2+3) 0 caps.size,
    names qs (qs.size.log2+3) 0 qs.size,start,states.length,entries.foldl (fun v x => max v (x.p+1)) 1,
    priceTree entries (entries.size.log2+3) 0 entries.size,packet states entries⟩

end BudgetWalk.Market

/-! An odd prime of multiplicity at most one in the reserves can fund the successors of at most one remaining support prime. -/
namespace BudgetWalk
theorem oneUse {R : Finset ℕ} {O : List ℕ} {N A B : ℕ} (s : Feasible R O N A B)
    {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (pr : r.Prime) (odd : r≠2) (one : O.count r ≤ 1)
    (dp : r ∣ p+1) (dq : r ∣ q+1) : p=q := by
  classical
  have budget := listBudget s pr odd
  have dp' : 1 ≤ (p+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dp
  have dq' : 1 ≤ (q+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dq
  by_contra ne
  have sub : ({p,q}:Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ => (z+1).factorization r) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at le
  by_cases h : r ∈ R
  · rw [if_pos h, List.count_eq_zero_of_not_mem (fun m => s.free _ m h)] at budget
    omega
  · rw [if_neg h] at budget
    omega
end BudgetWalk


/-! Distinct proposed rebates each certify a different charge which cannot belong to the actual ledger. -/
namespace BudgetWalk.Market.Rebate
open Book Prices Lanes Loss
structure Pair where
  reserve : ℕ
  x : ℕ
  y : ℕ
  saving : ℕ
  deriving Lean.ToExpr
def ends (d : Pair) := [d.x,d.y]
def coins (ds : List Pair) := (ds.map Pair.saving).sum

theorem select (xs : List Charge) : ∀ ds : List Pair,(ds.flatMap ends).Nodup →
    (∀ d∈ds,∃ a∈xs,a.p∈ends d ∧ d.saving≤chargeFee a) →
    ∃ taken : List Charge,taken.Nodup ∧ taken⊆xs ∧ (∀ a∈taken,a.p∈ds.flatMap ends) ∧
      coins ds ≤ (taken.map chargeFee).sum
  | [],_,_ => ⟨[],by simp [coins]⟩
  | d::ds,nd,h => by
    simp only [List.flatMap_cons,List.nodup_append] at nd
    obtain ⟨a,mem,tag,gain⟩ := h d (by simp)
    obtain ⟨taken,uniq,sub,known,amt⟩ := select xs ds nd.2.1 (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have fresh : a∉taken := fun ha => nd.2.2 _ tag _ (known _ ha) rfl
    refine ⟨a::taken,List.nodup_cons.mpr ⟨fresh,uniq⟩,List.cons_subset.mpr ⟨mem,sub⟩,?_,?_⟩
    · intro b hb
      simp only [List.flatMap_cons,List.mem_append]
      exact (List.mem_cons.mp hb).elim (fun eq => Or.inl (eq ▸ tag)) (fun h => Or.inr (known _ h))
    · exact Nat.add_le_add gain amt

theorem discount (xs : List Charge) (ds : List Pair) (nd : (ds.flatMap ends).Nodup)
    (given : ∀ d∈ds,∃ a∈xs,a.p∈ends d ∧ d.saving≤chargeFee a) : coins ds ≤ (xs.map chargeFee).sum := by
  obtain ⟨taken,uniq,sub,_,amt⟩ := select xs ds nd given
  obtain ⟨zs,perm,sublist⟩ := uniq.subperm sub
  have le : (zs.map chargeFee).sum ≤ (xs.map chargeFee).sum := (sublist.map _).sum_le_sum (by simp)
  rw [(perm.map chargeFee).sum_eq] at le
  exact amt.trans le

def entry (b : Board) (c : Claim) (H p n : ℕ) :=
  match b.book.find p with
  | none => false
  | some x => decide (x.p=p ∧ c.cutoff≤p ∧ p<H ∧ n≤chargeFee x) && x.mask.testBit (80*c.b)

theorem member {b : Board} {c : Claim} {H p n : ℕ} (yes : entry b c H p n=true) :
    ∃ x∈active c.b c.cutoff H b.book,x.p=p ∧ n≤chargeFee x := by
  unfold entry at yes
  split at yes
  · contradiction
  · rename_i x e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨eq,lo,hi,amt⟩,bit⟩ := yes
    exact ⟨x,membership.mpr ⟨find_mem _ e,eq ▸ lo,eq ▸ hi,bit⟩,eq,amt⟩

def good (b : Board) (c : Claim) (H : ℕ) (O : List ℕ) (d : Pair) :=
  decide (d.x≠d.y ∧ d.reserve∈O ∧ O.count d.reserve ≤ 1 ∧ d.reserve≠2 ∧ d.reserve∣d.x+1 ∧ d.reserve∣d.y+1) &&
  entry b c H d.x d.saving && entry b c H d.y d.saving

theorem missing {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {d : Pair}
    (s : Feasible R O N A B) (h : good b c H O d=true) :
    ∃ a∈active c.b c.cutoff H b.book,a.p∉R ∧ a.p∈ends d ∧ d.saving≤chargeFee a := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ne,rm,one,odd,rx,ry⟩,ex⟩,ey⟩ := h
  by_cases x : d.x∈R
  · obtain ⟨a,mem,ea,amt⟩ := member ey
    exact ⟨a,mem,ea ▸ (fun hy => ne (oneUse s x hy (s.reserves _ rm) odd one rx ry)),by simp [ends,ea],amt⟩
  · obtain ⟨a,mem,ea,amt⟩ := member ex
    exact ⟨a,mem,ea ▸ x,by simp [ends,ea],amt⟩
end BudgetWalk.Market.Rebate


/-! A packed window includes every small actual root. Incompatible pairs lower its available total. -/
namespace BudgetWalk.Market.Rebate
open Book Prices Lanes Loss

theorem splitCost (f : Charge → Bool) : ∀ xs : List Charge,
    ((xs.filter f).map chargeFee).sum + ((xs.filter (fun a => !(f a))).map chargeFee).sum =
      (xs.map chargeFee).sum
  | [] => by simp
  | a::xs => by
    cases h : f a <;> simp [List.filter_cons,h,←splitCost f xs,Nat.add_left_comm,Nat.add_assoc]

def discounted (b : Board) (c : Claim) (ds : List Pair) (A B H : ℕ) (O : List ℕ) :=
  if ds.isEmpty then fails b c A B H O.length else
    decide (scale*((2^256+1)*B)+(2^256*A)*(bigFee O.length H+(rangePrice b c.b 1 2 c.cutoff H/radix-coins ds))
      < scale*(2^256*A)) &&
    decide ((ds.flatMap ends).Nodup) && ds.all (good b c H O)

theorem discounted_sound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {ds : List Pair}
    (s : Feasible R O N A B) (ok : BoardSound b) (hi : 5≤H) (idx : c.b<b.n) (lo : c.cutoff≤H)
    (yes : discounted b c ds A B H O=true)
    (cover : ∀ q∈R,q<H → (∀ r∈R,¬r∣q+1) → ∃ x∈active c.b c.cutoff H b.book,x.p=q ∧ x.j=jump q) : False := by
  classical
  simp only [discounted,range_eq ok idx (by decide : 1<3) (by decide : 2<3)] at yes
  split at yes
  · exact fails_sound s ok hi idx lo yes cover
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
    obtain ⟨⟨fail,nd⟩,pairs⟩ := yes
    let xs := active c.b c.cutoff H b.book
    let f : Charge → Bool := fun x => decide (x.p∈R ∧ x.j=jump x.p)
    let ys := xs.filter f
    let ps := ys.map Charge.p
    have reach := additive s hi ps (by
      intro q h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact (ok.costs _ ((active_sub _ _ _ _).subset (List.mem_filter.mp hx).1)).1) (by
      intro q h hh root
      obtain ⟨x,hx,eq,ej⟩ := cover q h hh root
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp [f,eq,h,ej]⟩,eq⟩)
    have amounts : (ys.map chargeFee) = ps.map (fun q => fee (jump q) q) := by
      simp only [ps,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro x hx
      exact congrArg (fun j => fee j x.p) (of_decide_eq_true (List.mem_filter.mp hx).2 : x.p∈R ∧ x.j=jump x.p).2
    have back := discount (xs.filter (fun x => !(f x))) ds nd (by
      intro d hd
      obtain ⟨a,mem,absent,ends,gain⟩ := missing s (pairs _ hd)
      exact ⟨a,List.mem_filter.mpr ⟨mem,by simp [f,absent]⟩,ends,gain⟩)
    have split := splitCost f xs
    have total := (read_fields ok idx lo).2
    change reading b.n c.b c.cutoff H b.book/radix=(xs.map chargeFee).sum at total
    have budget : (ys.map chargeFee).sum ≤ reading b.n c.b c.cutoff H b.book/radix-coins ds := by
      dsimp only [ys]
      omega
    rw [←amounts] at reach
    exact (not_lt_of_ge (reach.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left budget _)) _))) fail
end BudgetWalk.Market.Rebate

/-! Least-prime closure using either ordinary range prices or exclusive bills. -/
namespace BudgetWalk.Market.Rebate
open Mask Ambient Lanes Prices Book Loss
def accepts (board : Board) (c : Claim) (bs : List Pair) (next : ℕ → ℕ → List ℕ → Bool) (N t : ℕ) (O : List ℕ) : Bool :=
  let A := 3*O.prod
  let B := 2^t
  let U := BudgetWalk.cutoff A B O.length
  let L := max N (B/(A-B)+1)
  let H := 8*U
  let m := fold (fun q => board.tags.get q) board.start O
  decide (B*(2^256+1)<A*2^256) && (decide (U≤L) ||
    (decide (c.b<board.n ∧ board.low≤L ∧ H≤board.levels.cap m ∧ L≤c.cutoff ∧ c.cutoff≤U) &&
    m.testBit (80*c.b) && (decide (U≤c.cutoff) || discounted board c bs A B H O) &&
    decide (c.picks.Nodup ∧ rangePrice board c.b 0 1 L c.cutoff % radix ≤ c.picks.length) &&
    c.picks.all (pickedOK board c L t O next) && O.all (fun q => decide (O.count q ≤ board.reserves.count q))))

theorem accepts_sound {board : Board} (ok : BoardSound board) (c : Claim) (bs : List Pair) (next : ℕ → ℕ → List ℕ → Bool)
    (children : ∀ N t O,next N t O=true → Dead N t O) {N t : ℕ} {O : List ℕ}
    (res : accepts board c bs next N t O=true) : Dead N t O := by
  intro R s
  let A := 3*O.prod
  let B := 2^t
  let U := BudgetWalk.cutoff A B O.length
  let L := max N (B/(A-B)+1)
  let H := 8*U
  let V := c.cutoff
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at res
  obtain ⟨margin,run⟩ := res
  obtain ⟨z,hz,zU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
  let p := R.min' ⟨z,hz⟩
  have hp : p ∈ R := R.min'_mem _
  have least : ∀ q ∈ R,p ≤ q := fun q hq => R.min'_le q hq
  have hi : p<U := (least z hz).trans_lt zU
  have lb : ∀ q ∈ R,L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
  obtain ⟨⟨⟨⟨⟨bounds,bit⟩,short⟩,nums⟩,tested⟩,mult⟩ := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
  obtain ⟨idx,lo,limit,lv,vu⟩ := bounds
  rw [range_eq ok idx (by decide : 0<3) (by decide : 1<3)] at nums
  have u4 : 4≤U := Nat.le_add_right 4 _
  have uH : U≤H := by dsimp only [H]; omega
  have high : 5≤H := by dsimp only [H]; omega
  have sub : O.Subperm board.reserves := List.subperm_ext_iff.mpr mult
  have lookup {q w i : ℕ} {F : List ℕ} (hq : q ∈ R) (hh : q<H)
      (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : q+1=2^i*w) :=
    ok.cover sub (fun q h => (s.reserves q h).pos) sp ip eq (s.primes q hq).1
      (lo.trans (lb q hq)) hh (fun h => s.absent q h hq) limit bit
  have pv : p<V := by
    rcases short with done | fail
    · exact hi.trans_le done
    · by_contra! beyond
      apply discounted_sound s ok high idx (vu.trans uH) fail
      intro q hq hh root
      obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq root
      obtain ⟨x,hx,e,_,_,ej,on⟩ := lookup hq hh sp ip eq
      exact ⟨x,membership.mpr ⟨hx,e ▸ beyond.trans (least q hq),e ▸ hh,on⟩,e,ej⟩
  obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
  obtain ⟨x,hx,ep,ew,ei,_,on⟩ := lookup hp (hi.trans_le uH) sp ip eq
  have hx' : x ∈ active c.b L V board.book := membership.mpr ⟨hx,ep ▸ lb p hp,ep ▸ pv,on⟩
  have inWindow {q : ℕ} (hq : q ∈ c.picks) : ∃ a ∈ active c.b L V board.book,a.p=q := by
    have valid := tested q hq
    simp only [pickedOK] at valid
    split at valid
    · contradiction
    · rename_i a found
      simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
      exact ⟨a,membership.mpr ⟨find_mem _ found,valid.1.1.1,valid.1.1.2.1,valid.1.2⟩,valid.1.1.2.2⟩
  have size := (read_fields ok idx lv).1
  have mem := covers_by_count nums.1 (fun q hq => inWindow hq) (size ▸ nums.2) x hx'
  have yes := tested p (ep ▸ mem)
  have found := Book.found _ ok.ok x hx
  rw [ep] at found
  simp only [pickedOK,found,Bool.and_eq_true,ew,ei] at yes
  have wp : 0<w := by
    by_contra! fail
    have zero : w=0 := by omega
    rw [zero,Nat.mul_zero] at eq
    omega
  have log : ((p+1)/w).log2=i := by rw [eq,Nat.mul_div_cancel _ wp,Nat.log2_two_pow]
  have after := next_dyadic s hp least sp eq
  rw [log] at after
  have perm : (p::(remains O w).reverse).Perm (p::F.reverse) :=
    List.Perm.cons p ((List.reverse_perm _).trans ((rest s.reserves sp).trans (List.reverse_perm F).symm))
  exact (children _ _ _ yes.2).perm perm _ after

end BudgetWalk.Market.Rebate


/-! Check small groups independently and compose their actual closures. -/
namespace BudgetWalk.Market.Rebate
open Ambient

inductive Routes where
  | nil
  | node (floor : ℕ) (c : Claim) (bs : List Pair) (kids siblings : Routes)
  deriving Lean.ToExpr

def follow (b : Board) (out : ℕ → ℕ → List ℕ → Bool) : Routes → ℕ → ℕ → List ℕ → Bool
  | .nil,_,_,_ => false
  | .node f c bs kids rest,N,t,O =>
    if f=N then accepts b c bs (fun n u os => follow b out kids n u os || out n u os) N t O
    else follow b out rest N t O

theorem follow_sound (b : Board) (ok : BoardSound b) (out : ℕ → ℕ → List ℕ → Bool)
    (closed : ∀ N t O,out N t O=true → Dead N t O) :
    ∀ ns N t O,follow b out ns N t O=true → Dead N t O
  | .nil,_,_,_,h => by simp [follow] at h
  | .node f c bs kids rest,N,t,O,h => by
    simp only [follow] at h
    split at h
    · apply accepts_sound ok c bs _ _ h
      intro n u os next
      simp only [Bool.or_eq_true] at next
      rcases next with inner | outer
      · exact follow_sound b ok out closed kids n u os inner
      · exact closed n u os outer
    · exact follow_sound b ok out closed rest N t O h

inductive Parts where
  | nil
  | group (k : Key) (b : Board) (nodes : Routes) (children siblings : Parts)
  deriving Lean.ToExpr

def hasRoot (N t : ℕ) (O : List ℕ) : Parts → Bool
  | .nil => false
  | .group k _ _ _ rest => (k.N==N && k.t==t && k.O==O) || hasRoot N t O rest

def checkPart (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : Key) (b : Board) (ns : Routes) (kids : Parts) :=
  boardOK pool b && follow b (fun N t O => hasRoot N t O kids || cut N t O) ns k.N k.t k.O

inductive Checked (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : Parts → Prop where
  | nil : Checked pool cut .nil
  | group {k b ns kids siblings} : checkPart pool cut k b ns kids = true →
    Checked pool cut kids → Checked pool cut siblings → Checked pool cut (.group k b ns kids siblings)

theorem close (pool : ℕ → RowData) (valid : ∀ w,(pool w).valid=true)
    (cut : ℕ → ℕ → List ℕ → Bool) (ext : ∀ N t O,cut N t O=true → Dead N t O)
    {parts : Parts} (ok : Checked pool cut parts) : ∀ N t O,hasRoot N t O parts=true → Dead N t O := by
  induction ok with
  | nil => intro N t O h; simp [hasRoot] at h
  | @group k b ns kids siblings run _ _ ihc ihs =>
    intro N t O h
    simp only [hasRoot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    simp only [checkPart,Bool.and_eq_true] at run
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩ | tail
    · apply follow_sound b (audit valid b run.1) _ _ ns _ _ _ run.2
      intro N t O yes
      rw [Bool.or_eq_true] at yes
      exact yes.elim (ihc N t O) (ext N t O)
    · exact ihs _ _ _ tail

end BudgetWalk.Market.Rebate


/-! Generate numerical price and adjacency data. The subsequent kernel check verifies both independently. -/
namespace BudgetWalk.Market.Rebate
open Ambient Mask Book Lanes Prices Loss
structure Trace where
  key : Key
  low : Nat
  high : Nat
  v : Nat
  exactFlag : Bool
  bills : List Pair
  picks : List Nat

inductive TreeTrace where
  | node (row : Trace) (kids : List TreeTrace)

def options (O : List Nat) (ps : List Entry) : List Pair := Id.run do
  let mut out := []
  for x in ps do
    for y in ps do
      if x.p < y.p then
        let g := Nat.gcd x.w y.w
        if g>1 then
          if let some r := O.find? (fun q => g%q==0 && decide (O.count q ≤ 1)) then
            out := ⟨r,x.p,y.p,min (fee x.j x.p) (fee y.j y.p)⟩::out
  return out.mergeSort (fun a b => decide (b.saving<a.saving ∨ (a.saving=b.saving ∧
    (a.x<b.x ∨ (a.x=b.x ∧ a.y≤b.y)))))

def choose (need : Nat) (ds : List Pair) : Option (List Pair) := Id.run do
  let mut used : List Nat := []
  let mut picked := []
  let mut total := 0
  for d in ds do
    if d.x∉used ∧ d.y∉used then
      picked := d::picked
      used := d.x::d.y::used
      total := total+d.saving
      if total≥need then return some picked
      if picked.length≥3 then return none
  return none

def stronger (O : List Nat) (A B H : Nat) (all good : List Entry) : Option (Nat × List Pair) :=
  good.reverse.findSome? fun x =>
    let ps := all.filter (fun y => x.p≤y.p)
    let used := ps.foldl (fun f y => f+fee y.j y.p) (bigFee O.length H)
    let delta := (2^256*A)-(2^256+1)*B
    if 2^256*A*used < Loss.scale*delta then some (x.p,[]) else
      let needed := (2^256*A*used-Loss.scale*delta)/(2^256*A)+1
      (choose needed (options O ps)).map (fun ds => (x.p,ds))

def explore (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : Nat → Nat → Nat → List Nat → TreeTrace
  | 0,N,t,O => .node ⟨⟨N,t,O⟩,N,0,N,false,[],[]⟩ []
  | k+1,N,t,O =>
    let A : Nat := 3*O.prod
    let B : Nat := 2^t
    let U : Nat := BudgetWalk.cutoff A B O.length
    let L : Nat := max N (B/(A-B)+1)
    let H : Nat := 8*U
    if U≤L then .node ⟨⟨N,t,O⟩,L,0,L,false,[],[]⟩ [] else
      let xs := (collect pool L H O).getD []
      let good := children U (xs.insertionSort BudgetWalk.descending)
        (2^256*A*(H-1)^O.length*(H-3)) ((2^256+1)*B*(H+1)^(O.length+1))
      let picks := good.map Entry.p
      let V : Nat := xs.foldl (fun v x => if x.p<U ∧ x.p∉picks then min v x.p else v) U
      let cost : Nat := xs.foldl (fun f x => if V≤x.p then f+fee x.j x.p else f) (bigFee O.length H)
      let exactFlag : Bool := (V < U) && Nat.ble (Loss.scale*(2^256*A)) (Loss.scale*((2^256+1)*B)+(2^256*A)*cost)
      let selected := stronger O A B H xs good
      let (v,bs) := selected.getD (V,[])
      let children := good.filter (fun y => y.p<v)
      TreeTrace.node ⟨⟨N,t,O⟩,L,H,v,exactFlag,bs,children.map Entry.p⟩ (children.filterMap (fun x =>
        let T := t+((x.p+1)/x.w).log2
        let os := x.p::x.kept
        if cut (x.p+1) T os then none else some (explore pool cut k (x.p+1) T os)))

inductive Draft where
  | nil
  | node (row : Trace) (kids siblings : Draft)

def fill (states : List Trace) : Draft → Routes
  | .nil => .nil
  | .node r kids siblings =>
    let b := states.findIdx (fun t => t.key.N == r.key.N && t.key.t == r.key.t && t.key.O == r.key.O)
    .node r.key.N ⟨b,r.v,r.exactFlag,r.picks⟩ r.bills (fill states kids) (fill states siblings)

structure Bundle where
  row : Trace
  all : List Trace
  count : Nat
  nodes : Draft
  below : Parts

def appendParts : Parts → Parts → Parts
  | .nil,t => t
  | .group k b n c s,t => .group k b n c (appendParts s t)

def emit (pool : ℕ → RowData) (b : Bundle) (rest : Parts) : Parts :=
  let states := b.all.mergeSort (fun a b => a.high ≤ b.high)
  .group b.row.key (Market.make pool (states.map (fun a => ⟨a.key,a.low,a.high,a.v,a.exactFlag,a.picks⟩))) (fill states (.node b.row b.nodes .nil)) b.below rest

def arrange (pool : ℕ → RowData) (cap : Nat) : Nat → TreeTrace → Bundle
  | 0,.node row _ => ⟨row,[row],1,.nil,.nil⟩
  | k+1,.node row kids =>
    kids.foldl (fun acc c =>
      let child := arrange pool cap k c
      if acc.count+child.count ≤ cap && (decide child.row.key.O.Nodup == decide row.key.O.Nodup) then
        ⟨acc.row,child.all++acc.all,acc.count+child.count,.node child.row child.nodes acc.nodes,appendParts child.below acc.below⟩
      else {acc with below := emit pool child acc.below}) ⟨row,[row],1,.nil,.nil⟩

def certificate (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (cap N t : Nat) (O : List Nat) : Parts :=
  emit pool (arrange pool cap 48 (explore pool cut 48 N t O)) .nil

end BudgetWalk.Market.Rebate
namespace BudgetWalk.Literal
open Ambient Market
def cache (cs : List Key) (N t : ℕ) (O : List ℕ) : Bool :=
  cs.any (fun c => c.N == N && c.t == t && c.O == O)
def Closed (cs : List Key) := ∀ k ∈ cs, Dead k.N k.t k.O
theorem nilClosed : Closed [] := by simp [Closed]
theorem pushClosed {k : Key} {ks : List Key} (hk : Dead k.N k.t k.O) (hs : Closed ks) : Closed (k::ks) := by
  intro a h
  rcases List.mem_cons.mp h with rfl | tail
  · exact hk
  · exact hs _ tail
theorem cacheClosed (cs : List Key) (c : Closed cs) (N t : ℕ) (O : List ℕ) :
    cache cs N t O = true → Dead N t O := by
  intro yes
  obtain ⟨k,mem,eq⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  exact c _ mem
def proposeParts (k : Key) (cs : List Key) := Market.Rebate.certificate pool (cache cs) 240 k.N k.t k.O
theorem stitch (k : Key) (cs : List Key) (p : Market.Rebate.Parts) (c : Closed cs)
    (h : Market.Rebate.Checked pool (cache cs) p := by
      repeat' first | apply Market.Rebate.Checked.group | exact Market.Rebate.Checked.nil
      all_goals decide +kernel)
    (ok : Market.Rebate.hasRoot k.N k.t k.O p = true := by decide +kernel) : Dead k.N k.t k.O :=
  Market.Rebate.close pool valid (cache cs) (cacheClosed cs c) h _ _ _ ok

theorem verifyParts (cs : List Key) (p : Market.Rebate.Parts) (h : Market.Rebate.Checked pool (cache cs) p := by
  repeat' first | apply Market.Rebate.Checked.group | exact Market.Rebate.Checked.nil
  all_goals decide +kernel) : Market.Rebate.Checked pool (cache cs) p := h


def k0 : Key := ⟨12242,66,[12241,103,11,73,487,6091,8191]⟩
def c0 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p0 : Market.Rebate.Parts := eval% proposeParts k0 c0
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass0 : Market.Rebate.Checked pool (cache c0) p0 := verifyParts _ _
theorem h0 : Dead k0.N k0.t k0.O := stitch _ c0 p0 nilClosed pass0
def k1 : Key := ⟨1532,49,[1531,487,127,73,11,3,823]⟩
def c1 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1 : Market.Rebate.Parts := eval% proposeParts k1 c1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1 : Market.Rebate.Checked pool (cache c1) p1 := verifyParts _ _
theorem h1 : Dead k1.N k1.t k1.O := stitch _ c1 p1 nilClosed pass1
def k2 : Key := ⟨384,41,[383,103,3,11,61,73,127]⟩
def c2 : List Key := [k0,k1]
set_option maxRecDepth 131072 in
noncomputable def p2 : Market.Rebate.Parts := eval% proposeParts k2 c2
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass2 : Market.Rebate.Checked pool (cache c2) p2 := verifyParts _ _
theorem h2 : Dead k2.N k2.t k2.O := stitch _ c2 p2 (pushClosed h0 (pushClosed h1 nilClosed)) pass2
def k3 : Key := ⟨264,37,[263,103,3,61,73,127]⟩
def c3 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p3 : Market.Rebate.Parts := eval% proposeParts k3 c3
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass3 : Market.Rebate.Checked pool (cache c3) p3 := verifyParts _ _
theorem h3 : Dead k3.N k3.t k3.O := stitch _ c3 p3 nilClosed pass3
def k4 : Key := ⟨4202,44,[4201,3,61,73,127,823]⟩
def c4 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p4 : Market.Rebate.Parts := eval% proposeParts k4 c4
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass4 : Market.Rebate.Checked pool (cache c4) p4 := verifyParts _ _
theorem h4 : Dead k4.N k4.t k4.O := stitch _ c4 p4 nilClosed pass4
def k5 : Key := ⟨1952,48,[1951,191,3,11,73,127,823]⟩
def c5 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p5 : Market.Rebate.Parts := eval% proposeParts k5 c5
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass5 : Market.Rebate.Checked pool (cache c5) p5 := verifyParts _ _
theorem h5 : Dead k5.N k5.t k5.O := stitch _ c5 p5 nilClosed pass5
def k6 : Key := ⟨824,43,[823,127,73,61,11,3,191]⟩
def c6 : List Key := [k4,k5]
set_option maxRecDepth 131072 in
noncomputable def p6 : Market.Rebate.Parts := eval% proposeParts k6 c6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass6 : Market.Rebate.Checked pool (cache c6) p6 := verifyParts _ _
theorem h6 : Dead k6.N k6.t k6.O := stitch _ c6 p6 (pushClosed h4 (pushClosed h5 nilClosed)) pass6
def k7 : Key := ⟨131072,71,[131071,617,127,73,61,11,191,8191]⟩
def c7 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p7 : Market.Rebate.Parts := eval% proposeParts k7 c7
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass7 : Market.Rebate.Checked pool (cache c7) p7 := verifyParts _ _
theorem h7 : Dead k7.N k7.t k7.O := stitch _ c7 p7 nilClosed pass7
def k8 : Key := ⟨128,34,[127,73,61,11,3,3,103]⟩
def c8 : List Key := [k2,k3,k6,k7]
set_option maxRecDepth 131072 in
noncomputable def p8 : Market.Rebate.Parts := eval% proposeParts k8 c8
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass8 : Market.Rebate.Checked pool (cache c8) p8 := verifyParts _ _
theorem h8 : Dead k8.N k8.t k8.O := stitch _ c8 p8 (pushClosed h2 (pushClosed h3 (pushClosed h6 (pushClosed h7 nilClosed)))) pass8
def k9 : Key := ⟨62,23,[3,3,11,13,37,61]⟩
def c9 : List Key := [k8]
set_option maxRecDepth 131072 in
noncomputable def p9 : Market.Rebate.Parts := eval% proposeParts k9 c9
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass9 : Market.Rebate.Checked pool (cache c9) p9 := verifyParts _ _
theorem h9 : Dead k9.N k9.t k9.O := stitch _ c9 p9 (pushClosed h8 nilClosed) pass9
theorem root : Dead 62 23 [3,3,11,13,37,61] := h9
end BudgetWalk.Literal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2.H3 := by
  intro Q hQ ld lo hi
  have hO : [3,3,11,13,37,61].prod = 2904759 := by decide
  apply BudgetWalk.Literal.root Q
  refine ⟨fun q hq => ⟨(hQ q hq).1, by have := (hQ q hq).2.1; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro q hq hR
    have := (hQ q hR).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · intro q hq hR
    obtain ⟨_, h61, h137, h547⟩ := hQ q hR
    simp only [BudgetWalk.fixed, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · intro q hR
    have := (hQ q hR).2.1
    omega
  · obtain ⟨a, ha⟩ := ld
    exact ⟨a, by rw [hO]; exact ha⟩
  · rw [hO]
    exact lo
  · rw [hO]
    exact hi
