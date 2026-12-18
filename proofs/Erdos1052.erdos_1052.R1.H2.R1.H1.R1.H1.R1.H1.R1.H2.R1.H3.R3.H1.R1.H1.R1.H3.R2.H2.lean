import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2
import Mathlib.Tactic.Eval

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2.H2: hypothesis H2 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2
-- Credit: @mkahugu
-- BudgetWalk engine adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H4.lean by @kunyoungparkk
/-! H2 asks that no set of primes above 47 (other than 137 and 547) meets the ledger with odd
reserves 3, 11, 13, 31, 37 and 47 (product 23126961) while its ratio lies just below
3*23126961/2^26. That is a start state of the same form as the dyadic least-prime walk of the H4
sibling, so the walk is reused from a new start. The seed rows, jump pages and closure keys and
caches below are regenerated for this start (the seed hints are now packed with `glue` instead of
the byte decoder of H4); every table is checked by the kernel.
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

theorem factorBudget {R F : Finset ℕ} (prime : ∀ q ∈ R ∪ F, q.Prime)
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

def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- Each nonbinary path has a different unused prime at its lower end. The
remaining roots are Mersenne numbers and are separated by at least a factor of two. -/
theorem tailEstimate {R F : Finset ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (prime : ∀ q ∈ R ∪ F, q.Prime)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ F.card * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have pr (p : ℕ) (hp : p ∈ R) := prime p (Finset.mem_union_left _ hp)
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ∈ R ∪ F ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    have d := demand (hg p).1 hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p)) (fun q _ => Nat.zero_le _) hp
    have b := budget (g p) hr h2
    have mem : g p ∈ R ∪ F := by by_contra h; rw [if_neg h] at b; omega
    exact ⟨hr,h2,mem,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hne : g p ≠ 1) (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,hm,_⟩ := info p hp hne
    have dp := demand (hg p).1 hr
    have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget (g p) hr h2
    rw [if_pos hm] at b
    omega
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have k := (info p hp (internal h)).2.2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq (internal h) eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ F.card := Finset.card_le_card_of_injOn g (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    exact (Finset.mem_union.mp (info p (inR hb) hne).2.2.1).resolve_left (Finset.mem_filter.mp hb).2)
    (by
      intro p hp q hq eq
      exact unique (inR (Finset.mem_filter.mp hp).1) (inR (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mp hp).2 eq)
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
  distinct : O.Nodup
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^256 * A * (∏ q ∈ R,q) ≤ (2^256+1) * B * ∏ q ∈ R,(q+1)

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
  have pnot : p ∉ F := fun h => s.free p (sub.subset h) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_,
    List.nodup_cons.mpr ⟨pnot,s.distinct.sublist sub⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  obtain ⟨a,hled⟩ := s.ledger
  have ids : (∏ q ∈ O.toFinset,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  rw [←ids] at hled
  have primes : ∀ q ∈ R ∪ O.toFinset, q.Prime := by
    intro q hq
    exact (Finset.mem_union.mp hq).elim (fun h => (s.primes q h).1) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R O.toFinset := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have tail := tailEstimate h5 no primes (fun r hr h2 => factorBudget primes sep hled hr h2)
  rw [List.toFinset_card_of_nodup s.distinct] at tail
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
  0x87022f1f270002a71201df1b1f1601a71b270fdba31c01a71e1f1c7f221f16019f033f055f1917005707a891c5230f1701a7227f130f1577014f2101b719771f270b01a7190f032f201724470027219795212f125726371dd0af293f0bd2a724270a0f1d1714adfb1a0f2b4f1f0f2a27210f370f,
  0x5970806a7063f080f1501ef047f02f30e67101f0117140f0a04b7242f1502e701fc1903df02fc156f052f1801a720370f6701d08fe31c02b7005761caeb1d27210197186f0b17103f01bb1d05c73401fa3b1d2f0d02a7184f1e2f00018711e29f1901af1501ff7d0c018f55cbc520571a2f0801,
  0x9f1701c702922b0a4701c71b02970289000ac70e028f02ae07912c126f29121f01e6226e131f0e671203df1104971701df0c01f70f5701f904fc1337132f0d03977e02fb1a7f1502ef0301971404ff06d228162f0e0f5308038f1501c71c01f71002ff14277d1302e7150f0001b70801f70a5703,
  0xe71c4f1e02c71501af1317117f1107b74b0503ef04e90df69102c4a28920171e02a703b6150f15029f244f5303a001ea1901ef1b1f1101df0c03ff1903ff127f0e02a71405f73207f20e06b70a530001af2d0c0f144701c80c0bef12371301c70202c71d0b171201970b3f225f167f1a02d72001,
  0x1113c7064f02b00b820602af04e806f102b71a3712da99142f09019f02da02d301d508370b029f0505c71f039f18069f10a92603c21b98871e0acf0c02ee0b05871203e76001a114018f10d0000ebf0c01af03a30bac02019f1813471a03b70c1f691204e74409059f1201df64dd8d2502a71703,
  0x1a02ff0dab7209e609b00f2f08f8d91602970e2f01b48ea71e03d714088703fcf4e502cacaef2290e1224f001f1304c70904bf027741080d9718671602ef09dfd514039f0e04df]
def q0 : List Nat := eval% seedRows 256 0 v0 []
def v1 : ℕ := glue [
  0x61f0e5f05d60c27120f1b02ef140787150ea70e134f033f04d47306f10b270001d7127f140ca70e01f701e002029f06038701c90022a71109af34610509a72814c808910c01af0005f71008ff0c03e71104af020f049b5e017f04d01007f71a07c71427120497018c1903af140f101f1708e5ef,
  0x8bf15c00b2f590f9401e00303df0f01f70b0daf0706f702dd170e8f050aaf0a02d745bed7221dd702b901d56e08a11001e71cc0170f13029f0d04a7172f106f0d0ae7019106270c01870001df0203ef01865b1201c71106c71301b70c03e70109df1307bf201f14a70904df060edf0c028f0199,
  0x8f090ddf0e1e9f100aaf060bb71113cf750bc00d07bf0d04970bf9029a0b19b724020f9f028805c50a0f19bc8312039706bd0d04b70f05d706019706bd1904af030a8f01ab0f0ddf0c04df180a870214e71509a708cd0ac38b1e08bf06e30f0db70606af01a901c20c0fa711a01302e71201870b,
  0x7f0df60a05ef1705a7101f0c14a7152c8f15a40903970026ef208404029f158a01e11201df0b01af03ce0b07a706270a028f02930bc80f13af070ddf100fb71413e703dd49060bd710d8090c870301f70101af03109f07d907f90c04e71f270506e70815bf1b91130ebf100f0605b70917ff0c18,
  0x797130fdf10811b22c710118f1405bf1303e701930c03cf1501af0a02af0e0be70c02c70732b70701bf02980a03c707570710c70df822981c07cf0d03970d079f0e01ef1b10af0c09ff0e6f180d8f0906ef0b218f03902c05883b14138f19671e0c9f0a01ff0f77120aff02a40116a711098711,
  0x812cf0317e707049711229718d60a0aaf0318e70b439701170815ef0a17d704470b0cb71206c7018b0396610a069f05029f090b8f0605ef09069f1519bf032f01d0260ffe0602b7050eef08cec114]
def q1 : List Nat := eval% seedRows 256 0 v1 []
def v2 : ℕ := glue [
  0x1077138b109507bc0b911c0def08880802f70f0eff0a01f70304df10129f23d50a09b7650f7f1302df052f0101b70b0aaf0bbd1201ef1108d71703e7113a8f0815d71405bf1aae14f00105ff081f012f060387059bc70c97f5150bdf1123ef05ba0b02b71010a7051baf0003ff1c58df102acdff,
  0x9707d10b19a73c8d0f1f1b1e87046705ec100fb70f1f1001df121bb70bb8100180cf02f90905b70403b74bb503018f2dd00a12a70f2abf0008f716028f0e4f0006d705d410029f08079f0d170f05c7117f0f178f0b0a970299096f0601bf090ef708170706df04e54c0802d70e019f0a1f871ac0,
  0xc089171b9f02a00306c70401ff001ddf1ef50a138f0f08c711e02005c7088053a2122bcf19059f0180dda91915a71402871201af0e05af1204d70c09bf141fef09578f048940e90247af100ed70401871124df43c312b8dd0e03ff0d03e71c04af581efb03900e27af040f8f0823cf17199f0d01,
  0x38ef0608ef06a30802a70806af087f0824ef30c411289f050f4b023ce70201bf1c0397061ebf16bc0401d28f0e08a70942870a890428c7050187029d0711bf0e02a7014dcf0104cf016ec70230f70e27e717cabb11088f0fd20106ff0d270702ff0b1ef7020ce70801970a16af1513b707ebe318,
  0x36e710088f04cab5e51b118f22c80209d701f307cb3d9c0156d70d21970b9bd10f09b70e370924cf080ea7104ee70203f7080297062f095f02028f0904970d0fcf07028f0d04c70708e70401bf0ca80913a71301970302a718d20f0587190eef4cda26bb150a8701a8040f0c03df0c2cbf097706,
  0x396bf89177f0c3b8f0307f73ffc031f1032870af92f8c0067061f123cb7090ddf0e1e871303cf0d39870f0bbf0f01b8f70df10907af071cf7209e5001ade80802bf05b00d74bf0207cf0e2bff25da0eab07e60727050ebf0fab0b04870d910e0cd70f04cf0dc801bb0503ef10f340d80116bf0e,
  0x3b20801ff0e0fff32f8]
def q2 : List Nat := eval% seedRows 256 0 v2 []
def v3 : ℕ := glue [
  0x3acf75010ccf100cff0e01af111b9f0ac80c139708ec951602d701d80507a70817ef0ba91504cf35f10575d7052ccf090787020cdf0767110f9f1036872eb801018ec7065f1214cf0d0ab70c0bb71316c70803bf1202ff0a24e70193b21709b75b0901e70809a732f053d00104b711f40e7d9aaf,
  0x519f02058f00039f038a011cf710149f0d26ef0002b5973a01028714b240f96a03078f0106c7092ab71126ef0720ef01e80202af0727ff0bc40107ff0d14ef103aff151d9f0e2eaf055f08188f0729cf00059f0b01a7029806d302aa0837cf0701e717d60d23d70876ff064cdf67d109a9809519,
  0x83a707649f0807ff4f9807370601c70117870001970011ef10ca03e7fb1006cf0d02a7060fdf0a3fd750e40ee90805ef080ba70115cf58acf71423f705e8006f49031bf745f1020a970d029714cd036ab70369e7070183cf12049703f30e01ac97100f0f03df0212870b0185871113d90d019701,
  0xaf0e47af20e10b01c77e01a901ebce0eee0201ef37d8063f8f0bc962ba27fd077f0802a70f159f0c3c870d06ff1508bf090b8f064997052fef050f9f074ecf052def0c069f04038700170103d70858cf0804a7078009029f110bcf0e1cc70204df59a2e31014af48aa0413f7229fbb0f61ff1401,
  0x150496e7178a025ae7011c9f1bde33081bb70a01969f0189d1010197000ec70602a70009970352971de40e029f0e65e70805df0b9e0f03ff05a11259af4aa103058f1612cf4418049f0907bf088e041bd705d10221e7061597590816b70b0497062ec701209f010d9f0422ff0801970f0bcf081c,
  0x1c5e50234a70420e7141f0e2be7062f5afd070193870f018de724f8a51f028f019fddeb1b1497020184af0f01f713019cd72d38c303ab0ff9077b871602ef1b6687070f9f0507f712178f023ecf292a921001f70d0797137f65a915f1025bf70b671839ff063cff028c0301c718fb087f0e4397,
  0xb6ebf0e04c70701c72299130101a6ff41d30040ef15e4]
def q3 : List Nat := eval% seedRows 256 0 v3 []
def v4 : ℕ := glue [
  0xa30906f70d02a714188f5bb90518df02f9077ccf296b158b011e9f0c46970814bf0b04cf0a59e745f8114b870187d301ab910c0195c70c1acf1502d7021c970c0ddf0325f70017d70601871203970910f7100fd70b06b70f10bf027f0b01af041e9f0710af0e6701028f63820701f7040296a49f,
  0x1901a5870a0385ef638101880428c70301a0df040bef0cee1039e70b01a7106f0528a70701b6c7075fef06f20402a70303999f0401addf11e30cf0061ddf0b01bf0603a77bbb0603971445ff710354bf090c970717d7061def0e1da7073df7072cc7031db70b18bf18ae0f039f1014a7082aef02,
  0x8f1061ff0f03ff0f57af0123ef0a01c0ff03aeb98d1604b71123a70301b88f0f29af0d0f870b01a28701c6e50534a713fe0b10d717b90c0b8f050bbf021eff030183d70901a1d702c227820e11cf0911df0972d72e0019df0001be87029a0119970005e71e05d706fc1201efbf0003c09f0d08a7,
  0xb3e8f0402dac702598f0c13af0414970e07d7057e870b11ef0002a70311a704670b0ebf060184e70502a72bd80c03ff052de70801bbdf0c4ebf0216af0e10f70a0397050b8f240719bf090edf021fbf0a17bf3bd8060bd703980cdb0202c712038f0601ff5cc0b301d3aea3234fdf0407af1102,
  0x201d2b70193861fa506108f23b50583077f066baf051b9f0b289f2402f40502d70606c70d03e70f27870656f70313d733f019b20009af0506f701880238af070be70dc50ace0186fc2dde27920503af22dfaf0d189f0106bf0416d700668f64d5144bef0181c203370829cf02a6281e980134ef,
  0xbf0fe615840e17ef00018ad70c05df25e30516ef1d960801c48702f0801bb0035cd70503e70a05bf0152970a02f7870d02a727f5cd147f0e01e7e70a03f4bf01c0053bbf2f940601b3b7318005980b07df0133b70b2d9f0cc9049c9822dd000197071bef0101e79f02129f12ed970f01a5af3389,
  0x607ff0811ff2303ff12eccd1625ff02c30701d7c71738f702b5a6260ef60317d70336df0639e707109701f2d21711df0a01c1]
def q4 : List Nat := eval% seedRows 256 0 v4 []
def v5 : ℕ := glue [
  0xc1e9727c80c169f0ff50903d714beb51073bf0818870836e70403abdf0628df0101b6af0c06b70105b7010ccf02db288e090af7500306af07f60203bf8f0605df26901ac903f6e41551bf0a15df0e13cf0a2f870c53c70a05ff0c01ff0b0bff0e03ff1101a3970002a58f0e01fea70b0480bbbf,
  0x601aee705039f16e90822970c01c68f02902a048c278602e2b10e548f1dba02678f1236e70b31af030d9f001ef705018d870f5e971cd86002a6c23ab80211cf1018b71dd308029db734aa0c1bb700388f3f800705f70405870d41d70f0ef70302b70212b701058f0701cf02048f0504c70642a7,
  0x19dc5cf50a028f0b2f0412a70602fadf0930a70801c1cf12a2061bb7050698ef468006d901e4820025ef0348870619f70621a75ea6080198af07408f0903e70a0c871347a70d19af0e0188b7012bdf13ec0b05f70c018d970c3bbf0122e702a03ff10d5ca7021d8f429a140adf1101c98f0132bf,
  0x105870b069f0501e71a7887173c871049ff0f02b0d70e03ff0496a503c2900805ed9f0405d703ed0101abcf2af80611d70a15e70945cf0584c50b53870802abdf0551f70202a70202dc8f1020ff0802a9ef037bb70501ef03a9d609039f0496a40e059f0d02afdf1aa817f50a8d803ff80532cf,
  0xf70f36b71216f747c6000280d70f7f1401f70643ff05d109ce05ae3153000f0d960104979702a0e317059f1105bcc705268f11039f050399df39e30610af0e039f0602f4b70601b6ef0419bf090b9f08cd0b0ef7070797070ebf0a0eb705a8031ef70264b732a50d0bff00018fc70302b709058f,
  0x4eff0b218701038f0270f72a014f086acf0910d7041cf71503ff0c4fbf588b0603b7116f11c00817cf4bd301cef50108ef2d02e516059e041b8701249712d60666bf061ef7279d010ce70009e7057f0001ed8f000f0301ef03e973990312a731a00b36cf0a0787104ca70601b4bf0a0181970a49,
  0x2e5da5a9e010cff050dbf0604ef0a04cf0c03abb700173cb40f02e0ff0502c1df0d2a9f01]
def q5 : List Nat := eval% seedRows 256 0 v5 []
def v6 : ℕ := glue [
  0x30197061ef721fe6d0702f3ef03c56db412a106498763801802bcaf2bdb0e1fdf22823da3010291cf01f9980401efa707069f070bef01a3900601a6af0504c7df0b03d8970c7f0307eacf0181e002d9810101c4bf0806bf650c12cf075ca71507af09068ea70303c3df5ff80002af0506f3c79f,
  0x3f70d01cff70a018f0f2aef0401f7ef130ca70d048f002bdf110baf0b04c3df09028b870004b6bf05109f022bbf1851875c000d870403a5971147bf17e80409d70137a7037f0fb10c03eaaf013f8f23fb010181e70518e736ca0ef4040aaf4e910902c6ef018799192fc70047100295df0648d7,
  0x1c70402f8970f03acaf039e827789050196970503a4b70173970205af0e059f0c03a7870186e9f5127fff010be702a10b2da72f850bbe01028cdf0c30af0b07ff0813f70503ff0c01f3b70c08bd8f0102eea70cad0326af05679704910184c300019fff028ac102e9fe0516d708d78e0b06cf04,
  0xfb5abd04370a05af09ad018ae106328f0902a08f0419e706b8067f120287d702d00186de1201cccf050bb705778f0001beaf0c02b5a70409df69f80801f2bf178a14a26e8c1101feaf018fcb05399f0c0299ff72aa048112e922ad1e890639df0602f5f7012f040694df0d01f5a702b59b54f903,
  0xc7bf699605b5e50347cf0b02ef0575df0f37bf03048a974ae00d08ff0001e9bf0102a704029705029f0306d70307b7e70607b1b70c0aaf0bb5050b96af0606b39f04a1b103f1f60185ba1195045bef094be7130199b70a098f0c279f0105f0ef06048cb70cd5a502a90476e7003ddf01fff903a5,
  0x8cf708348f1014a70401bdd70a01f09709f60a04870b03ff0b02e1a703fe050183a7050695b70e0281c70108df0305e49f03248f043c8f0305abcf0a47bf46a206b5ea0b63df002dff0560d71323a739842d0a1e870617bf0e59c70703efc70a09a7036def03fe8502b7b80b18ff0401838f0802,
  0x529a705d9fd07c3b9010ebf0802a2ff005897080bf7000f18df9f0a01d70016d71cae061ff70d01c5d70180ad168c000183a70401b8c7070ec7040f000bef3aee20e6a30d08e7080a87130f0d0bef083f0872cf0301]
def q6 : List Nat := eval% seedRows 256 0 v6 []
def v7 : ℕ := glue [
  0x621a7030187ff19bb04019dcf01978d010182df01d1900504df0901958f4ff008348f0c01e7cf0105d70b04938f04c80188e81ae50a32d71147d7056acf01e5920101a7bf0504b2a700058eff1303e70c0181ff012fff0202979710b30af3ad0a02b0f70103c4ef03048dcf093197000cb1979f,
  0xcfc03b3e3000791cf03a79803829e6df0041cf70601b3970205d3b7019af00436e70d170a01cf0b06ef029bb9133faf0302b3cf08a101c39e01da07fc0a06b1cf0c3f01018ebf0304bdd7000a8f51ee12a6003dcf0008af0c0292bf0511c7030cc70602a0ef0506c70b01a6f70304af0501cfb7,
  0x923bfe07019705b80405df79dd0187c3071ebf0103b6df13f401f1fc019dd40b01cf9f0b05c4e70255af0032c705a4a20601f7af0801e6ef030fe703e08301dbb50b06e70c018487031f030394ef050797af08e2b1060fd6d702f1862dfe0495d603888604048f0bf80b0c8701dda101dcc101f6,
  0xff0901a1af0213af0301a7b70b02d0b7100fd70403ff01ecb21203f5a70490c41103e9ff1710970d30bf08c8b90b0fff02688f1901b0cf02ae0308a2bf0003ff03098701a5e60c08bfb74bdd02c4b601ab9705489f0a16cf04029f020af70901cfef05f8d50574a70a79f705c29d012d9f12e001,
  0x802d6870302a0b7080ba70008d7050fff0725f70305f7b7030da197020aaf18e10301888f0405d0e7041ccf04d202a6036f0311cf31c60709a70a33df0303b725e446bc2ab50203e70001c703d605fb0291f80303dda705e4a0040491df084dd70004a5af050babe7020fc70308a7032f0602ca,
  0xeee4091bff04bf8b0a0196b7053baf0a02f69f0f028f0c09ff0f02dba70274ef0918e70c4ecf03f1ac0401ccc700274afe03370ce9039de30301fce70c01eaa70304ffc709b89001900217d73f910a0aaf970901af0d34c70d02a70c04debf0b3a970767f70a5ccf051cdf3786010196af0a1be7,
  0x1c0a803c7dc05f20002ef0a02b39f040280870005b6af0cb536c00c0493e70404e3bf02bdcd080fcf0508c704429f0d01c4cf0ca90401c9e701019ef70503b4df2ef13ec901c809b30c70970211cf0019e701598711b0e90c0e8f0405dcef1bb20007a70ed302]
def q7 : List Nat := eval% seedRows 256 0 v7 []
def v8 : ℕ := glue [
  0xb30406bf040aaf01b5d60204ace70001d0bf279e0404debf0b01d6f70bc3a439db49c85fa6020890a70011b59f0a06af019b038251fe03b301921ab804bfe10103b8cf1cb801949057f108d2028af409ae13e304900401ffc704b3ee020190b7011aff01a3950a40ff0c12a713c7850c13a3d9bf,
  0x107dddf0992048edc0908a8c70601970102edff050acedf01e68c1115df1501870e38a708859a044f87018a880a2b9727b4113bc70002ebcf04be04b4054faf0cc8ad0201d7f70a138f030ec0ff0cd40a01870c1eff140adfdf030b80df0314d74eb40a0cdd9f05fcb30502b0970407f8f7029c,
  0xd70b0f07048bd7150180bf14d437e80c06b2ff0104870b07d0f70a0c88f71e96850d01fecf02da94832017bf0b0299c70325df0109d6e702d2d50a408f091ef709f18b019bfc040fd703489765d30bad08b8ce050193af04038bcf13fb0649f70069ef0b02dce70225c775ac73960a0ae9d716c3,
  0x1db870b19df0840f70359bf06e0fa0318b75ca004370901a48f01d99519dd0dc0050b95c702039bff0c988b04b79e01a5ca0004d70416b705a5033e8f01910209f70122b7041a9f0717bf1003e7090184a70305cf01ecbc0901bf97029d92050daf04308f03d4ba0301878f1202bf0c11df0c17,
  0xe90604d4a70103b8970dda01f1e838d40703e717890a01c3e70519870a17b70c2708238f0c0191d74d9509edd614029ae71301ffff10188f2a980696020a99ff0c649f0401adb70101a3c70201a7ef019d0dd50b02bebf0704c5e70cc4890a04e9970d07adff01e4b414d2047f0b02a7054da711,
  0xce025fe7050bd7049d03a9e6023732bc031ad70810f70202e6970301b5f70202a1df032aef01840fca0412ef115db7070287ef0729bf0806874d0c02de8f0217df02c1f60304909f0a2f871fe6037fff05bc0001badf090d97033c8f0102afe706189f04179f18a5bb150d9f0b01c8ff54be0399,
  0xe02feef01f021fe0366ff02d69b01c5b905ddb10de9ba024caf0111cdff18e5000a99af40b501da8a3cb60d47ff0e8e04e5ae0702a70a0990e709840d0d8bd502829416ac0407b9af0b01d9af60d81abc8f0b6f970258e71c]
def q8 : List Nat := eval% seedRows 256 0 v8 []
def v9 : ℕ := glue [
  0x3ddea070af59f080296c704f99026010289bf0102d70205d6e7050c870c0395b70911bf020295f70405b59f01bfd60110c3e71918e70e02a3ff0f0c9da70b029ec7021d8fdf0109cf01f60e05aeef0199ee000682e70301d0f702199703f6930502cbef051dcf0302b707039f2484081ca899ff,
  0x971e0617095ad7020fbb8f005b8f0215cecf03b8d8040282df0f9d09118f042acf01c0b30301af030be4c70301cabf01e7cc41d9db167f121e870a40af18eed1140195bf29a5080beabf6e8d09fb020387080ca70a33af085fa71369ff0c89d601a002e8840c01f7087bb7298c0387a90b09acbf,
  0x444872b9101028f0002ff8f0d05af9f2996028b0a07fdd703a8f4000c87011383f701c5860116d5e70e21df0a850b0baf0f07bd870816df0001f5870b20ef639e04670405bba7002f022baf0b03c5b7030ffeff1207d0b71230970d0192f75cf80d03e7073c870d0db4870802a1df679c0a03c6,
  0xb2a870f24870d34e70c02f8df0748b70494030288af0520ef0037c70725c70837c70317bf0195a5bd1101a9df0403eaf70402a8bf0430bf0e01ebef0212cf040f9f6eae0789cd0201a2b7071e84df0969a70001d4bf000bf7cf0709970324e70874ef0701870401c3ff18e469db02548f0008a7,
  0x6efe7071f08268f0705a6bf02e69352a0000df7040291cf040291e71106f587037ccf0201e3ff03370304decf0203f9af0b03dcf718fa09bdbe23d3080cd4e703c8bd0511cf3502be9d018ce90e34c70b2ae70906a7a70af9f00b22870c2bef02fc8d0522af0d01d5b704d29e0a02eaf7033287,
  0x52bcf0302e5c701d28a03ddb40a38f7039ae40001bbdf02039ed70a8a06a4e60a019707029ca70303d5c709028caf0265971290bf0b03b2870e05f3ef0202ba8f0b05bf02049d870689c20d06a6df02b4cd030189a70502c3ef0cbbeb3ab901edf335b50803978f0a09929f050283df0d20a704,
  0xaaf0502f0b70d0c8fa7018fe20002a7055fef010383ef0232f7b70901a2b707b004b00cc612ee0888b37fc107b08d0281f601b08d0454cf01fbb308028997782fdb020ec5ef005d9f0719ff02c68c0180840d39ef0346bf0883adab1b04a49708198f03cabe0406a09702840501ff0e9b0005e7,
  0xa01919703effe0013d2a702018f0b17df09]
def q9 : List Nat := eval% seedRows 256 0 v9 []
def v10 : ℕ := glue [
  0xf7072dcf0fb6b50102accf0d03cc87122baf04938b1001dedf0010accf10c801d6b90201aa9f62f3095edf06059ddf0a30bf0b01a7bf02198fb701019f03adda0317bf0fb4021bc4c701dc880d7eef0c13ab8f01aa910551bf0217898f0429dd970710bb8704ad85031da702f8fc028228f1ddae,
  0xa70e0495ff0c04b3a70113e19f4bad010588af0b51e70601ef0116d5ff0402febf5bad10ace80502d19705e8b30015d701aead0101e9ff0204bbcf112c8f5fe20d0289af050f9f031ad1870a0cea9705d3e408b2033f0203e6af0317bf25c20b048de70a09e59706c3d301f6028e0913c70202f5,
  0xa6bf0340af002f002cef0a980836df094ddf140289c701f5cd0301f28f1a9203ecc5096ccf0602d5df0259cf41d40904f5d7080188ff0601970338c7022fef010281ff0236a707018f0027f70804cf0109ffa70701909f0d30870439ef09a4ca0b02b3d70645bf01e8950010bf0d09989f021cd8,
  0xe71404c9a7018db804c56aa01d8202d1c60483148b06e78a0eab9b0807a5a701d10119ba9f07b642a908eddd0908f8df01918c09959a0801ac9f0001a4cf0b02e78f0615d70912fbaf028ded0019c70237c711d69a0207bec703cfaa0819df0182a80403e6ff0613bc8f06019297050aa4b70202,
  0x1aad70440d7080f36b6013ff704b2990103fe970901ae87081ff733fd0a1ba70915e9e70404b3b732d509028f0e31970101ffcf0c70af0819df0032970445f7072fdf0421cf0102e0d76c9e44bb0205c68f059a9c0a04a3f70402f3bf0201f0ff0382a40c04c9ff0904e9a710b5f60803e7120f,
  0x102bbaf0d1bdf0c1c88c70211d8a70bee44c40288f1027cff01a6ab032bbf0201dc9712b506078cd70503e70a5b971da105e28b0107abc702159f0d40c734a9070197af0703f58f0329a7070184870922970065ef0404a0ef6781000497d724bb0809a6d70ff627fb01c7de0147f70001d8b703,
  0xdcc008daa80304ddaf0431bf04f50f0197df0a0395b702f98e0001d9af03019f87011ff70003e09f0cf8020ebf0ec7a661c1011ac0b7000dffcf021098ef05e7ba019edb0102ad9710ccf10563871e8205c1b50110e70701f0f70826c70402a722a3120adb87072dcf09c8cc0685f404a30111e7,
  0x3a98e81005d70b19dba702]
def q10 : List Nat := eval% seedRows 256 0 v10 []
def v11 : ℕ := glue [
  0xd03ff0705feaf0414b2873ebc0235bf01d8a247dc02b9800d3eef0001b7bf18e52df50716f0b70903bfd70001c2e719d0ab043c870c04cfa70109fbf7020fa4cf0617ef0613c70602a7033702888408efae0ab2ae0955df01ff85021d9de70504cccf0f7f0b1db2e70e0bef0207c7033aa3edbf,
  0xa09f1f05c5b709cd0301edff0818c68f1106b08f27fb9c00029ae70103af01f6089bab0235f70301970156cf026a9f0101970602a5a704bba60a01d8d7081ce4c70a01970f01f7093cff091c970923a71603e70f03d8f7001597a700098f0602ff050292df01d5cb24bc0618cf0f019ad70a3f87,
  0xff0127e487020fd3df01ea16b09d038b070385bf022daabf07418f01fc0c018f13a20915df1001d3ff0c08beb713059f01058eef03059f05e9d30449970103fff70a019dc70841d70209c2bf037c8703570442e703029cef15049fe750faaf1018e0871307ffff081081870502a79f01d8d80523,
  0xdd00401cf080aaf1014d70301ae9f03c6ec099c019eec085fd70644d702daf507b6d50508b69f064ae70301afaf0a03ff0a0ecee70148af07029487043adf0202ddcf3992f20001c70104d2cf18acbd0c46970401eb970617ef0202fbb70101f9df0001f7000fff0101979f010e9f01e0a6063c,
  0x1942a9a0304b88f04c9fc0b0698cf45e205e9da0fee0702c68f080f97328a061499d70e06e3e7005be70705ff030f9f33ebf103438f0301ffff0118cf010389b704f9ca018dbb0218d2ef1ca707bcec136a9f0404d6970b41ff070ecbf70105b1ff46ac2ef90a01eedf0a01e2af0491d80d6e97,
  0x7aad70d0bafcf0020ef02d6830201d0ff0267970701e8c71109f4cf07fcce46dc0214a715a7a50908f8ff06b905258f02d6e60396f40303afd7026ff70d66cf0101a9ff0303cd9f16cd8663f20301e5d706e2da0403c6df084b9f0c0197279d8d0912a3c70504c7d71882de0587fa02a202d8c3,
  0xebfee06afcb4f8b09418f018b910036e70062f702b39a063709069f06039dbf080185ff50be0107a4d74fa4018b9510cede02d203bb850109baaf0d028d8f0ebe9e060184cf060cc3b720f32e03a79e0e3ad70c02d2cf019fa10203ff24969602d9b20806ff02f3d50308ca870305a4df4fd902,
  0x30aaf1ac5f3014dcbdf168a0037508c010eff11f4f1]
def q11 : List Nat := eval% seedRows 256 0 v11 []
def v12 : ℕ := glue [
  0xcc03ebd62e81cb0102a706dc8c083ad2a701b2a2012fc70b57df0d29ab8f022ce2ff080b96af0a2bbb971fbaf50029b1a70b1ff74c01218707379708bc02b7bc32ee0e02e09f0ea5bb01438f04370302a3cf012a9f05fcd51bb8a40dcec001a6024f0306a4e70917aedf159e0004f6f7509d8bac,
  0x4a6df0d04a0af02208b87023bc70006a1df778927ea9e01589702cef20304bf87031f8bdf01a7a579f60694d80701c9b7069bc900239ac704f0d20014af07abdc0c03970d0484ff081ea1a701eec904daaa0b3adf0075ff0893ff0650cf01b6ca0803e697089bdd0018870502e2b70602972f,
  0xff100af5d7017f05eaf941d405a130f625bbb21501c08f0195ab05b3d2017f029ff2020d9f020dff02cfbe0001d1c73dfb0127a69702a0e007fc0402c6af07018e872cb1020690cf20ba800117bf0204b5df0003df0c8ea8021c875084000986e70005fa9f03bd0802fed7020f9f20d30802be9f,
  0xd701038aef070ba735ae0001968f0172b708689f0a0483ef0693aa049fcb026c9f0780aa0accab050482c706bfa6010493bf0102b1ff2bab4c8d0dcfeb140f808711049087097fc70715870504cf0301b6cf0401a89f07fe910d0b9aff0305beb70803ff039ce80d0184870b0ae70e4af2df1160,
  0xc70003970102a702159f1b0393973add07effa0007bbcf0ab0bb0003fee70901cd970a0bf4e70333dfc70181a9069da41cb2820ed30101f7038fc63cca08f6b90782c323a5090cc1970a218fdf0603e7df05c5a90533b7018e950002d8bf0920e1bf0a0ea2ef0404cac733f8cc0002ad970114c6,
  0x4ab8757d4029ca40401f3a7000897af053ecf0680850002cfbf01b592020cdbf712a1ea03b90185b90d8f820a8f890832ef0803fff70401e08f0c63cf0701ec970b01ae87011abfd702b1a2051eef0108c7af0304ca970101ccb703bb8b0706c8870d08ccbf01b9a22d8d0007e9cf20bdb90d11,
  0x2c8ec901a1f60735a0c7030996df119f097bb7021bc4bf3502d0e9080bb5d702018ac702e1f8049f8c0492000def002cd750d1000db9df0101eea70d9cfa00019fa7070e91b70aab0302a2d70505a28f02bbc50104cfbf0a868309a6a1053ebf11ca9904f178a501e9ed0701cdaf066c9f77e303,
  0x2ccf70191e4030199af0201bdaf01199f0207d2cf]
def q12 : List Nat := eval% seedRows 256 0 v12 []
def v13 : ℕ := glue [
  0x43cb17faf101a844b91d8b01879d0204dff70eb5b0000cb38f0269df02088f040ea7083aff0101e6e706b9fd0ac104f8a6060494df0af5a44bb30205ae971080ea08d6b40035bfa7023ba5d7064caf21cc0304a58f0002d48707209f4fc404ab810101d69726a3c101f5eb05339f64f16ddad3bb,
  0x6e304da89018901c8c304efcc0f01f7037def0337af0902c4ff01baf80531b7af4296820814ea9718e40007a70d1097013ae70706cc8f1092ed0106d7ff0027b73bea17ee0b04eca708ffea010cff0425e0d701378ae70009959f0401f70f42cf093a99ff0732ef067d87a70201f72de119f1f0,
  0x4890b704add40199b00ca09b0402f3d70804c1c70341d756892eaa01c98e01059f0004df01099e8732b92acac20565e706c7ea079ba2097f0601971278ff0601ff870a31bc8f05079c8f30d80131cf0ca9080ca70001b1970503ff09778f0001838f1004b6f708968300038bdf19fccc0b92f2,
  0xf60710dab70363b704bcde0904918f0236ef23fc020cd79f0241d73b8d060183a7051283ef798b030182ef2c82012baf0802a2e70b0b85e7031edec7409f830d01970c01c0ef020197034a879f0004bde71801b7e71e09c3ff07098f0fc403d7ab07319497117b870a09fdff00649f7a8a0bf9b9,
  0xa6df05029fef002681d74c951faa94016cf7050188f7020485f70902a7050e86c7026a89bf03a8f63689b322b40a8c229b049cb601b2ba09b0fc0102ccc70103df0d1294bf0014ad97099bf80223af4d8d0822bc870accb10621b6870eb1d5011db2e7069282005ad897075f027cff0f058704c0,
  0xa3c708a9a8001cf09f010188f701d9b225b39912d9e92d8081060193bf0104acd72601168f0683e80006a5ef12018edf23e3f320bdb80203ff0851cf070c81af0b01cdaf004ff70a7bff0716af0d1999e7040eabdf0e0184af0b05d3870998f80621ef31f10529a70201a70003d2f7089a850101,
  0x28c82068cfc3dfc0708bfcf0236c7000482bf019dea20a59b090adbcf052ea8a700019ac70701a0af010a8fff0cedd80f818b070191df0763ff082d9dbf1bfcad14fb8105a3fa01e7e267a57e0006bdc70c9947c518939708029ef70ecea61702a7130196cf120db2e70bd6a807f005aa840613,
  0x13daef005acf0605b8bf0bb3ba030fdec7]
def q13 : List Nat := eval% seedRows 256 0 v13 []
def v14 : ℕ := glue [
  0xc69b04e3c80ace0236df0287a617b5b50423bfb702cda301e1a901afc220f999057e87065acf01d5ea0004eadf0799a2050a8f064fdf061980af5fad0603f70005d4ef0209bfff0103f48f02108e9f024baf2bd5bb010dcb8721dafc02b6b42992ed60e0000183a702f6a20601b7020196c5f4cf,
  0x8af742ace64fbbf102018d8f074aa7071cef0504eaff0306a6af1cc1d43601f3013fe70605e1af000887000fa7b7359cf119c586057f0701af0148b2bf0608accf4889033ef6bf077ccd970fced802058df7002adf01b601b1a8020dff21f3ea09fbea1cd3a90040cf0204c49701b08103f4be07,
  0x5cf8129d0e0ac8bf3ed9a60250bf0301d3c7020b85df0d079f1201a68f0f48b0ff0982930577088d00038aaf0c019703028f0001b8c7050ab6a7010fb8d7006b9b9f000195ef0dc2e50201e8df06738bff0602d5b70201b08f0a01af0b02d70d518fff0601c28f0402c9ef035c90c706059f0168,
  0x1eff04a6ea0406cfaf0206cf4c9b4ba68a309100018adf76981983dd0b89a40405cde7030fa8c77fb00d05b7cf055fd70035af0601e7c70102ee870804b3a70901e0bf0949ccbf0007c38705919201decb09f4eb33a4d310fe9b060a97060280e74ea889010fd6970ee4d60147ef0586a80c86,
  0x970002f6a7005fd700718f2afeaf082fa71285db0714f4df09c6b5010bf70101f2970a1fe703fe0a099cd70a029fef20f6ee0471afbf0c01b98f1b85b3090ec2ef1101bbc70844a71401bbdf0b01bae70e9bfd3ca89120c5c502f504bf940101f5f70a05ca97070294df53c0c803a0e30103fc87,
  0xdecf30f90b98990047c7019fd90002ffff0301c1cf0c03bdef75b50501bbdf06c5ce07fa9d010197010797bf0cf5b90402b1a70001faaf0110b0cf15c7920801b98f0002ede70101e1d70037001ff701a29c08b3f10101a0e7090ecf0223ff02fcde0ddd0c0ac3c70911fcd7097f090aff040abd,
  0x8702e307eef20210ae9f0ec2aa56a005d428f40b09b70217bf005aff0301afaf0181be6b9c0604d0f706d8950118e70f08d6cf22e5b90703e70155870241b7b70367df045bf707e08b03fe005a87031d8f029de40808c98f01de9903d7fa60a6a170a8b8060ebf010192b70203af970118e70623,
  0x12b8960526f8c711fed90651fbf70803f88f0999050290a7091eeee70f02afb70721ea]
def q14 : List Nat := eval% seedRows 256 0 v14 []
def v15 : ℕ := glue [
  0x201bbf70515e70cfe830508f18716b5de0285fb053ef0a700039ddf0ac49305bede0607f2d71205faff01b98d0a0cb71744a775b20003d08f4ee65bfe050db1b70cd2891fdea30011e2af0413abff02bff008dbbc16039f0c01cb8f0809b70725bcd70047d8df000a828f0105eaef01cc82ccab,
  0xb8f71e86b10102ecdf1082990602f88f0201d6f70cd1d60910eadf07028aa70634d702bec905c7d10709f9e7048bac01018f01c7dd0770df1002fcd71202d7000496a713edfe32a6148d11e290057daf0eb9cd0403df0813af0723f6b704db1ef815c28e0457cf59bb03b2b90dca04df9e0fcf98,
  0x3ecafc02ea018ef02cb8010c9f0aac0257e70201e3a7070bb3cf0ba4d601b6c10601dfcf018db81274df0a20dcaf040bdf0f43b6b705bffe09d60295e9070ad0d70002b6df0dd8a3106ae2f70301e3a701b7e605399bb70802bfb713be8e0f02c2870108ddef006bdf050690ef04159f56d30401,
  0x8e05c8f809b3aa002fbf0502b8870dc02da7c805be800207cea732c9be038cc5039656e20161e706c4ef0713bf040e8f13810454f701058fb70c938e09d8c50001e7870511c78709eba101c3cb5ba90006b5ef05f9d2072dadcf026d9cff0177de8f0ebaf302a60003e3b7038f9904c1b914fae2,
  0x2b8af09e1dd1f9f9a60fa010edf0d899d00038ed72ab9e601819a11ee26eae70707e8c7129ecd0001e4ff00778f0fdbf00601f70267012babe70001fddf010be8870284a00201d1df0cf3d15fc4810112a0a70b05a7090189ef0b58f710c58b0d6395ff0411ef0a128ddf0786e501e1cdf026a8,
  0x21e9b6650185fa0462a7050382cf0013f70502d1af0184fa1cfffc0437979713d59803eacb08b1990c868574b5b10a01df1201f09f0684ae42c801f045b314d6d91201e9ef0615a1b70c4de3e702c7cc0102d2cf2a810001e7e70204e19f0403ff0101ee97000788f75d948a0181810810e4ef03,
  0xff0a73970b11faef018dfe04bf9900208f619601ddc611e7b30410af057abad718b78408c5a146db00019f872dfe051afa9f0401b59701f3ea0009b78f0606a78705c7b804069baf1efd09d8ac030183a73fed0101f5d76c8eca1501f1df067f0504f987070184870d0889970e03f6df0141bfaf,
  0x120281ef067bafcf0cdea81c1688870c0f27ea0101d0870702f0bf0604ef9f6094be100285]
def q15 : List Nat := eval% seedRows 256 0 v15 []
def v16 : ℕ := glue [
  0xd1ca0004d6b7598de8019ed7a2020283f7025f0101fcf70107fff708208e9f022a870baf8d0502caff11c6bd00079f1ab1b303fff50120faa7070281ff020ca70504f6d72c820118dbbf0502f7ff1dcd951eea8869e442d6cb103d80a70602ef0b0daf0205b3970cbf830801ffff05028297fbcf,
  0xbecf000cfcaf070b91ff7b940203f704038cf701e9d3023fafef0803929f01219ecf080f9f0701e4b701d48ce6069503049f05cc990618e7058f8d01c2dc0d6a8fbf0402bff72fc809d3ad049334be328c0be2cc0107f39f00059cbf39e522efe93c95b17d7a8e07019ebf5add9c0ac02ad5a81e,
  0xd0dd7ef20ebb602829d0219cea7080ac7040197cf0601fbcf0701fcbf01eebe0a0299bf010ae8870202cf0b0ed7f7019de8970978bf080180870405b197168b01dcc5028d0115b7000fa5c70079970002a3ff29bc067bff01a5e10172cf050388ef07ada4031eff0282e00c8cc90610a9970508,
  0xe6df02eda60516819f05e90026bad70220a5ef090684af34e5900131ac9700039f0789a85aeaf41dd1b80404b7000299ff020d870101f2cf011397ff0008dbff01079aaf71a153d20112b4c7002fe7bf478ed60fded70e018daf04039f0712e3ff0b028af70604ad9f0902a4df0401c70801f5d7,
  0x1df02029de70a019ddf0513b1e710ad0d5ef49f1ce9d10404dbf7129ffe0104b8bf030a95d70f9bfc0f01970330ebdf16b9830401f3ef0412c2af0701ffff04c7fa053093d70302d6e7016d970344dce71284901e850281bb04c3be0a9dbb10029fbf0b01fddf0c16e7cf005acf010380a70015,
  0x159f2af3f42cfd0d19c0b70602b0df3fff811189a636c7e90703c5a7050ea0af0699aa039d0617bea70906f6a70d1ed1df0c8cd0011089bf0406d8df0933ef110397d70005f8a707178397020dd9b70cc7fb168dfd010188f70c028bff051ba9c706999201d1a60a94a91be013a2e106e7be06,
  0xb2178f9421d5e20ac7e202b99a010c871a960184c60401e0bf01bea80503bdff0218dbef019cb803d1b502f5a900138f1d89f20ef8db084886bf000484e7010483870655e70813a5cf050891e70529f3ff0401bc8f050ebf09fe1bc4ba29f3b70533a39708db018498000288df050eb1cf08ffdd,
  0x4e48704abf5021dcb9f0043a7066ac0e70013bcef04a6b30201f4b3ef60e2129ca10ae1e8040387138a060bf8ff6ed121aa069dbc3c80ea12ac18a4]
def q16 : List Nat := eval% seedRows 256 0 v16 []
def v17 : ℕ := glue [
  0x602cd8f0d019b85ef07c2e0058ef6050388f70b01acfcff0514d7012b8f0a01d88acf02d5ca0281c1b90302ff06a5db1afdfb01c4cb01bfea1238ba05d0b102059de70447f0ef00229f0a828a011889cf3aebe610f29806ae98011f879f0133869f130290a70b198baf035bb4c70002c19d899f,
  0xaa9f01eaae0a15a08f68b2860417bf02018cef12f38e00098f00548f02a0e218afb11002dbef0d09b4af0004b9ef0182f4c901f7f2108bd902e08803c8b1089d85070cbbbf032287ef0035ff04018a870129b29f01abb79b1af7940603870206899f0001e680af050baf050aaf02ca850502f6b7,
  0xd9f701ade0050aedaf06a29858aff818fbfd10c9b10215f1cf012f92cf02aac013e18403f7e30028f1e70102b0ef01e3dc0295a450f5050ad0f704c101beed020c869f0501928cc70501c0f2ff030a970504d6af0406c8d7139188051181bf7c8506229da70444d4cf0cadc21b8c8912f4b40217,
  0x3fff70391d5003fdbaf23d88d010c870401c3ec870504b7071d849f1116f70b089bdf0f1dddaf0205bbff70b7cc0404abd71facbd0d03d0af03db8b0703aaef15d3d87505a8d203d4db0101e7e7098a9b0a05949f060885870706def7019b9c9b08faf52bdb0606c8ff0603d09f0004ac9f0107,
  0x838c04c08d0484da10960003c2ef0702fbaf0a83d501bbde0205b1b702bea20612d70402f39f03748711eeb510408f0002abdf01d4913acb8d0c01b3cf040bc2c70802fde70001d69f09ab8e1202bdef0040df061f87bf0c0389ff093cf48f20e3a90b13ff0602f18701f68c13beaf090fbc9f0e,
  0x87029bc106029cef050bd1df0803edc701018deea701bca65fd39e0f1ff6cf04019bbb9f25ae040695ef02f9b801a345b1fd0aecfa0eadb2040181c70b088abf0197b0018c0503ccff05038c870504c4a70420afcf0131ff0927daff0575af03ed980281ee46bc031c97ff1fbde202d404bd930d,
  0x188ea00801afa1c70301ddcf0502c1cf47d3e819a813b804cb900022fddf0ce0aa043dc9e701c1f39d0aa1c5048eda13caeb2edd950402c6ff11468bf705dd03aec1000ada9f019be920bf962684d801d68d0601a7a70a01f4df1be7ad0d1a84ef0cbfd50106cbdf00018ef3ff0501ef8f00039b,
  0x3a9ca0b03a3a70ffcc60a089fbf0401ff870201c1af06019bd701c79617a00701fcd70303f08f01ae860402d4df021682df42b2000183e9f70012e8bf043fe7070ecaff06d7f911a3c911039f0d0395cf0701fce70c02efc7]
def q17 : List Nat := eval% seedRows 256 0 v17 []
def v18 : ℕ := glue [
  0xecc70804fbff05a3e2638e022f8db7036fcf0724e726bd932ba346ab9b01d0f00435e70191ed02cdb306b9c00146df0301c2df01d2f10407d2ff15c9c50703b3b703d3ba02aa9b0bc9089be51ed79e0284d40653cf0702a0870701fe8f18adc806bce504b2f40117bf04a4bc0196ca03a3acb4ca,
  0x382be01c9bb8d2897a40102f8970101bbdf0270fb8f0a05a8a70312edff01e5a00603acbf07ab840b08f2af0536af11e48400049abf0db5c6000df70035cb9703bb8e0535c1e707f69c020ff5bf0222f0af0105ecf70401c0b74dad04029daf26a81223b72f9006e9c30403ac8f0a0287ef0719,
  0x811c84ed4f89f807d0aa02f5b101e0cf8401e3d0b20114d0b70002a70ad5b4010fbec706e0aa0201acb703efb118e0089dfb1ceb8d70bed90ef9ba57e0082d87040cff000380d718cbc80aac8904cac20304e7b702f1ce02e6a10506e7119d0302ed870b45c77fe01144b88702018c8b8708f3db,
  0xfd01d8d9b00131df1029dea7117f001f81b70817bf0c0cc98701b9d9aa0403ff01d9ac0444bf05778f072fc5ff03cce8048cd0e1001186df0b87910101b7b711d10364e9d706bcad0f99de3526d8eb44d5ab03ffe800039f0491b459cd04caa93fd9a508aea50a97a902858513d5ca03efb201de,
  0xc3cf13abe50bed028901cbd2dc09e6da0fb38305c1ea01d5d91885a604c609ce39bd826af302b9a270db01b2f002ea0cfc910b8db803a3a559af9d03d9bc0103e70111d70ebbe203269fd70501d8870901ff870403cabf11eb1ba4e3013f870b52ddd701a2b50710f0870a0cfcdf0003ff8703aa,
  0xa2c87d1d88810702fae70ecd86080eb7a70307d0c7030180d38f279bc4000fc69710eca202aba50305dc9f020bdc9f1295810703ff100aafff0523c7970102829f0607cdff0196a4f101b9be0301bff711f1900719b9d7072acf03bb8a0a0bc4cf5de1080181ef04d5f12e8ec10501f0e70401a0,
  0x9acf0503fb870603ff034694a748ea040384ff05fe8e0603ff970105dfff0001c0acef0d03f48f0e288fcf01ec8505e6d80306e5bf1bc8dd01fd9cca31aee917fe02979d0011f69740ed002da19f01039e870f990105afff0006d2870a12bff700038e8f05c9a60a32d8d70005eba701a087ab19,
  0x67ac5c70b03ffc70310970601f8a70504fbbf05dac20c0fbcff0509e6b70207ffef0301f0]
def q18 : List Nat := eval% seedRows 256 0 v18 []
def v19 : ℕ := glue [
  0x18df5cc0029ecaf0190f29e09819503efdceb010cbf15cc03f29a02840002da8f0603a7d7010fffd7013de8c7061681b706048cf70cb28b0301c7f70197e90701b0af01d6ae01e7a81a92f610ab9d05cded0149f2bf0c0483ef09fbe506ad578103fd14d3a30820db870801c5eccf0487ebf09d,
  0x5a3af149db536f3d910fd963cfd13cbd00105f08f0617bf0c1886bf04f78b03fd030589df020dbfef046dbee704c18c071799bf0b19becf19bc8203e4d90003af85bf0496ac01f4de0301cda68f060ba6d70013b19f03dcbd0915b7af04b2c528c3e3023cff29df81080dc39f0174c6d7048585,
  0xf0ef060287df0106c1cf051bade70202a7051cdf4de29e0433adff0b118704b38e01bbe60801bbdf0e0188c701ccfe0804c4cf0505eeaf0519c717e69403138eff01078ef70903df0b01a9cf0501ab970adfad0c169b8f05a0b007a7bd01f1ab07089cef0401c5a70001f3ff1fd5cf0601d3e705,
  0x28cf8b1284f103a5884ca8981b96920299d53b83d810ae8b0a01e0a70704c3b70621e70431d39706c2e9278bce0ceebb26ebf901fdc502c0aef10516df00049cb701bfc90604bbf71e810fe1e6052a919f0507b79f053c870606989f00028da88f080fe70513b7000493970501ffff0521e70329,
  0xa28af095583f7759f991f93d8028cf50508c7df129fd91cb2930404a9f71075f6e718bada1ef60b02bfdf042280a705709fe70901c3870a0988a725dd4dc9d104ddc40410ec8704dcf80ebbe51cc9aa1ce89201fffe079de001e9890116f9f722b7a509029d9f0b03fff7082fe1ef01a806fc92,
  0xf4e90444caaf0430dedf03d1ce2f8fc40317bf0c06a4cf0873b2c70af2c101928d06b9860204a70006e9e73aa3f60034d797004dcf00279a8f080acdaf0301b7e70e39a6df08b2f1011fa7cf11bfb506fea5069bb2719d01b2e6011bcf0c84ad0689a835a60a0489a70202a9e70006ef0020c8d7,
  0xf207a58013feb1000d970507f5e70009cf05ebec45e506cc850604e3df0039ddb706a19549a9930002dcff0003e706e4f212d9d50184b68e07d5e12ddbc909f39e0223bf03dca20bf48348e20b3b83af0804f68f12cbb30422fecf0553a710a8e53bb995012bacf70101de87030790a730b0f517,
  0x1fd0b80214b28704d2b008038f0006a1870185db05b8de01259f03948d31a6e90011df22a10304df9f0001e2ef03c59a04a8e83ba4c01295fc2b9fce55a3]
def q19 : List Nat := eval% seedRows 256 0 v19 []
def v20 : ℕ := glue [
  0x94f50baeb8000188adaf02049b9f074dd0e761f7ce0affcb28bce001aa8eb20006ef040aaf0802f0b701a5fb0602a0e70481ab0b01f1e4df07129fe7001bafd70d1dc397090181ff04a54ea6069001d4afb604968cfe4099f901f28a0614c3d70001ae87728b0bf4d8789aa05efba004f0bdbb9c,
  0xb969801b5c20008c9df011a92974ac2a61ae8bd138d063ba6b702dbaebc36969200079ba703cc88f9050cb70214d7059ead02b5b20383e50c298706270205999f1487830602b6b9ff0e81c10af4b42bab0592ec0402dacccf0301870605b2ff13ac8a0402bed701afaef801e69fc804d5c6ac0a,
  0x47ebd732cad902efae030899bf03dda7d31316c70405c08f02ba8aec6199b60299b9aa0197db000df4e702168f2eb49e0ec7e10ef7eb01cb99a312ef95029dcc0bb0f26c9ca90216dcb7028bc21bb10406efb701f7a9de018ce8011981d70ccd950036d58f1005bd870a02a1c29706a7f91de3f1,
  0xdeef0602f7ff07379987180685bf0717b9d7052dedcf74a401f4b506a3f10289e901e1c4804eff9e41a1a909d7ce0703d7df0105ffef04d6fb05b98c030a9bcf0502d6de87000c9eff0c07ffe70708d0a712a38d1582d60290b1c80524e4ef04fe0105ebb7005ab1a73287a902ce810303beff04,
  0x202eeb72bac0a959e029fa303708c970523ff0205ce970023f7061a8dff0408d28f01c798000bb49f03069be704bf8d0601e7870a05fd877eca043b96af03bcfd0805f08f077a868f0003f70407f08f087b9717b8c30b16e9e7027fb2df0403fbff0943c88f0005e6870402fcbabf0a05bfd733,
  0x803988703039f0002f3f9f711cb39e5020be3f706b3800201b784e70686ed0465af05059ac705fab0089f810201bbdf072f8f0114c1cf20d3dd01bdbe1eeaf204018f001cb1e706e2880036e99f13ce04fdd537cab668d0dc0003ff2ceaed0bec900102afe70302f742b503cbc604228f0101d7,
  0xde58f7b0018aa9fc75e9269806b9bc15b9c00fe00502a7c70103a5cf003e909f04f0f834a9ac118b0383b50b86da03dbf00257b70395b00303af8f0d1fb49f1be30abae3050cd5af0616fcd70704ece7268e060287c3bf23c38b7993040aed870106b1c7031d86c709a2de03c496a219de108ea8,
  0xc38fcef0904e6bf51ada23fb0fd0201c2ebdf0805b0c7020198ef0319d1a71ca4b903fc0a1fa1f701f106ca36d3e54ecadc06bb8d19eb8a0676a3df09a8e444a29802c891c3080fd48f31bd]
def q20 : List Nat := eval% seedRows 256 0 v20 []
def v21 : ℕ := glue [
  0xc70398b15bf2000fefc7003bb9d70be68b0206d7872df88503aafe20acc906af954180ec37e7c106029ccfc745f6bc0520a6cf0710acaf7db8b10706fee70105f18700069dc711fb2be5000791a7050198f7050af9b732cfcc0daefe01f4f1dd0501acc712c89944f2e401219baf0806b7f2fcdf,
  0x10fba21fb2eb04b60102ede70203ff0342c8ff0014dda703fbeb011693ef0927ea9f10afa2058eee04ebb5040ac2e70611fadf02a51994529cfd42dad303d8a60188b8da020bf087049ae80191dc61d00501d9f718c29e0a0488af020d94cf12e3fa0ff0ac2bab03acd00206f6ef03a5850004e1,
  0x8a8750abf31dd8cc2dcc0501a583f744c2d508af930613ffdf02a1e306c9a70402a7029fbd19c785050f91cf0406e39f02bfdd0302e0f9bf05ace10560ff50b2a801b7e20304b3a70501e4edc71209ffdf03fdd65cccc40c14ada60204970507c73bfb5222a88a019be07edac1035dce9f0604ff,
  0x43b5e20197818e010790ef0edeac41cd0296a57fa80004e79f4af503a7edbd000ec0a769bac803a4c1e506e2f504c9040fd3af20beb302a44abeeb0286f188012995f708a2c204ca06dea90dfc8808e48c0435df1581bb06ee04cd051bc70406be870304ef1ff9020281ef0e03d7af04c7fd0737,
  0xed0506d79703a88eae5dc4d50403cb828f000393af01a6c5080399df07769707098edddf03c0e4000dc5ff15d7ee02eed90213f9e701ad8de91205ffa72e9c9d03e3e402dee81ab3c062f1cb043cff0452ba8f0030df0503fcbf060389af06d9e6031dbf0795d160b0853401f60134f3cf3fef99,
  0x3d0e9003cffcf0436d3ff02a0a38d0203fff70038b3ff01e4cb0007f997079de51ffcb479a5910203c8ef1eba961ce9856fcb0301ffff0185a2e50356fca740d1e80a06f9f74899032dff040ee4ef0333eba70701acd2cf01e2ab000b8f081b808709d2b30802a70431df0912d5af010ef5df18,
  0xd6929c24ad851ac3a522f3cc1785ed0807fc870527d4870743cdc701cff4eb06ecbc02e5a95bedc9090bcabf4ea09935bc25c4b260c0020dff0032ccef09ab0b3c870201f709918d0316b08f0c3cff070efa9f0450d88f159cd30e03f4ef29c0990b03f7d70307b9a70602b5d19f07dfaa26f6a3,
  0x18aabcd04099f25ea50ed004ab3df09ec8016c50301b6a716e3d202b3cc4be3f60a02c3f8cf25e8c546b6980921870d109f870d2581ff05f68d04908e0708b5f702]
def q21 : List Nat := eval% seedRows 256 0 v21 []
def v22 : ℕ := glue [
  0x870576a70937ede70308b6df0401f5c5c7018df7b8040c93e70602e7f8bf0507fbaf042f870203d4cf063c9aa70203bcd89f15ecc629d2880822ddaf0471cbff01918b5dc93be005ac83030fc1af0305fdaf01ff9d039086b90e5186af0cf3800bc6f00003cbcf4898ad0403e9b08707edb2d08b,
  0xa4d101f4dbb861b5bb1dd1f40605a1972df9028487dc010e9ce7005afa8f04faccd90893bd02d3f620e5910e15c1d705018fbeb70257df0109c59f029ad020f8c3061cebf70e8880030885df3891f917c49d0341d701a7e2d30424f70607b8f70cadc615b4b30301a4970102cff71bdceb030bac,
  0xf98e4060b8ee70665e8e74290dc539d9b0b3085870143b70778a716bcca0207e7e70901d4bdef15f28910d08c1aceab3add02048c8f0307c19ab7089c0311aebf039c43dcc002fa96a94eb607cfcc1eaeb007b7f4004abdd714f9c303f60201af0fe0b56a8dca0901bad48f50ecad01ae98cc74,
  0x93e73d909a0422ba9f080f9f0a098ac7042ccd8702e0fed801a989b406098fef089386070cfd8f42a6a51ae9ad0202a596b70bb9d40441871ec085160cd8bf05ccd80199fb0711c7010187df0881c603a5a3050cd8df22f3a6000d8bd7032dc89f0bf60203e4df08018f01ad8d5c90a50301c2a7,
  0xff098bbc129eb302298e9f2cdcd90b07b4e70f6df3a75e80e52988bd11d1028bf038a79001a3ffb46cbfcc0a04808f4fabbb0c0dca970512d8f74d8ab807e9d104b1f852f504a4b85dd2f153aeea0492bc0298c39b598dea01ce95aa40c5b80347a70008bdf70428a7003701c9fe010ebbe70307,
  0xcbc715d8fa05118ae7011f98ef0405e4bf049a943db1fb6f932995dd0b15a3bf0238a0870896a5020192ef01a3b7b201d7cbd3050ad4af49a4f200348ddf39e8e80409a9a7050587ef019c9aba7b9b8049bead0808cfbf01d9f085090996df050ecb9701e499dd04bfc40508daa7055d8f0260a0,
  0xcccf0801a19bc70041888709ec9c01c6dd23de8d0074d38701c0d9de0073c4bf1be201c9e8d434f1f31beea600069bb70054f0f70609b2f701f4a7cd1284dd03178087059c0205bacf05fd01029dff22e9b30605bc8f0c1581ff0207ddcf04019ea6e701958de80203ff0702ebcf0701bbdf0070,
  0x1dfc80a828c01878c9812d6b801f3ca8844c6a80ef4fa0cde06c60be7db3cfb039bf4032c9707018487060587ef0565b3c70004c1df0612a70809f8cf16c1a4019793fe04b59a6e9e94025191d774b4e90106ebcf0395cd778b0b308f0322]
def q22 : List Nat := eval% seedRows 256 0 v22 []
def v23 : ℕ := glue [
  0x9ee869fba907cf9c21f4a027e0f801e78ee903089e8709cc900daa98019c8c01b3893fd69801a7c79d053befdf020696ff05af990484b91ef88005b0f807e0019ce6040297c702bdc233ae06b4b3028f910ae2ee0004afdf0402bdc732dcc30409e8af0582e121b1d905b3a20495a909dbecb4cc,
  0xd60ae7f801c18801a3c28c09b4a696059a8df60af8aa0cd1a90802bd9eaf0190fad102b2f2b30187f9e20311ff0201cbebb704039f00298f06a614d605dc9c02d0960602b9e2af0198b0d10311b0870157838f69e104429dbf628403028d8f0201bff7049fae0303f289b711faf80307d49f8f0f,
  0x794a7110fe5a70f32cce703c9cbd44780bb02e59c31c4a50eabbe1182a805c08d138fd527b4c721f5df0a57d7040ac98737d19e1acacb78adcb01a0f1a80b06a1d9c7087bc7031cdf0305a6e08f01cab0ba0235b89f0aae030cb70ab2ad15f5810589d8830215bfb702fe0c9fdd0205b3f2df14,
  0x1f9d9f022bbb8f0508f7e70006b39f07ecbc0309b6b7020d90b710b5ae070af750d38706238eb738b8e10c3ced870203ecf8cf62d3f42e9a930758e6c7049cb2b9589679a8a80015cf020b809736f7d30503bad3971cc7c840f5842785d00293f2c003e3d5b50202eaef0cf306dbec035d86ff04,
  0xb7019aae8a0dd4da5ac09c06cfd91aeb8e020fbf9f09f2df1216cff7072eb70514dfbf05aaff9d0bed01b2d419958e020f91b70301bdb70410b5c7509bb3030288e0870297b29d0348b6ef0e01bff6fb0da5e0030bcdf70c8c9c44df80050a90e7002daa9f3ed4a920b398168e06168703b3c303,
  0x4a9ca710abfd7fdc9d040be48f0223ff053ffeff0201d097049e910ec6c8010b9b97001ed9af03a383002596bf58fcb149dcdf0935e70601f3dc970607ff030bd0ef060bb740a2dc05229097040fda9f02fe93990b0fff0011b28f06f2b5b30a0c8cff0917bc9777c8e10cb09c03c8b6c10211b2,
  0xaff40505e8939f11d2bc11c1fb01f5bc02959ba459f0c011d3db0421dce7032ee71090f5070bafbf051197df0181faee02438cc75a9e8103c6e823c0de0181a9cb11aaa867f0a364da960310e70be49507f839b0bd0db6dd0206df87053a8701048b8f01d8b50405c8cf19f3c665d9f9198fb10d,
  0xd0be1d702a549860294baae01edc80dbfa12ba1990b86dd0401f5a1af5ec303c3db12d9d21392d055fd950a46b5970001df0490ffae0451f5ff24b7f4042c8eff020c869f0230a08f05f0d9e304039f0239e7020c8ba70194]
def q23 : List Nat := eval% seedRows 256 0 v23 []
def v24 : ℕ := glue [
  0xb2095790f707d9d920c4f90a0da1bf0720dbaf000188bedf0489a3f21a03e387050787870631df0203fff70d27d4d7004eed8f159a22cdf30da3c376d2b601a8b306cad10cf5f97f8e86004ce7df13d7ec0501d7c89f06b589de01e1ad08e0910fd30aa910f69101f6f7a90b18e7040cc5ffcdef,
  0xf5030bcde700028f0413f68755a883044791e71ed40201c4f0c70004eabec724c7ca0644a70337040694bf0cc0a90539f2cf061bd68f02ef9ff11a12978f040cb3ff0742b70fb3b017d590018dace002b9aef908eaf6069782010188faf70f9b9923d58c1fffcb041edcef044d8af70cee8527ad,
  0xa4c70bf9cd04daed17f1d47bffb80514838714fdf224bded06e402568f0185899b0ab2900aea80030196c8e72fc80788dc3ebc016edf02a2b38e0ab7d30102ef8f00309d8f0190be0211d9b768c2b808a5d4000be1bf04e9f423b50299d00401b4cf09d3ec13d8fd76e7b5000bf9d7030ed709d0,
  0x1c6bf0349df03f5f101bff61fd9f5050385e751aef30314aadf05c1c8bc08eb01a58eb20203d185ef0958e7046d979723fff80a0daeff021787d709e9c91583eb006acfe763749b0185920102909701cff201e5aeb50a8db70f0b828704b3d50511ef0999da029bf1fe0190ebcd090ddabf060d,
  0xb0ec018fd0b30290e3d803ee91fa030df0876f91965ec80111d3df4c9ad0010daeff020197ba8703e1f4f412d3b80bebb00207bae706ac8c6fd88a2088ac21a58b0d87e4330509f29f04198703d4db0709ecc73988020483d70004d18f0809c9bf0297f9bc42e1ee02bda6b901bfb2c8060ff702,
  0x37bfcaf050ed5bf24b7aa05eda4f32cd30ce0e40502d4d4bf0b949aa30104baacc74be2990427b88f02da92a32bc3e501e7e5047cf3870ed39a02c48dc10318ee970e8dbd0511ef05fed604c8a40ac4c419eec801f5f6e201adb8833a9e8c02efc48a2cd8dc06c2e004988c13e2ae06d096bb1f,
  0xcb71084982fc5a406c1d00998e301dda4840c8be10190f917c3bf0807c2df050182c0c704abde930fc8fd00208f0183affd1696e502b5d9d2011da70005f6bf148ae964f5e90e82f91e8d040daab70212a713ffcc06abb5a52392920101df0192ddac0130e70b1e870408a9e70405c9a707a9de,
  0x7eadb0301b0d1df060efdcf044c970304e4d88f09a01296c314c9d3289d0e988c7a042686af0870b38f019cd9ba0304b8d0f70468bf06bddd31add641828d13b5d063e50dd8891aa3b503]
def q24 : List Nat := eval% seedRows 256 0 v24 []
def v25 : ℕ := glue [
  0xb3e613a4ee1eca850174cfef05c7e8f1018d82c81111a087060ec08f1d9990ab147bff0720c3a70f3edfe705bbf6836fb609fbda03378dbf3bf6d126f6fe20b59901c69b82031fe4cf04039edd9f01d6ebda3c92e366c09436cb052bdf074caf0415f5ff1303fff722b78502d99a100f9effffef,
  0xb02b187020ddfcf0606e6d5a74c9df40477fca71201b0bfe716ae0cebd304c5a30403dfe70208e0f70524b387068d8893070f84f70b01c4a0f726f401d8e50181d8d422cf830c02948f0cb0a80101e7cf09cad2eb118ff25fd90001c2c5df03d28b152af6970648c4ef0204df168eca1d9dfe30,
  0x80b70318d3d77ffd8609dbdc050aa0af6fd09c3fdfa00210f6cf0101beaf0eceaa02a083eb032facb705b6f00302e0f727db65baf66283a5070ffb870710af0301efd70e0695f7d70901fdf88f03da94ea080ff3df50ed0539dbb735cffc0810d2cf03119ef70df1b3158cbb0d108ec70105eee7,
  0x830290a00005c5ab870303d3cf29c6d00144a4b708f4cc078add2dbfe328f49907acd00131b71b86f823b3bb032ef712c28006c0c102b1e1ed02c883ab019acb9c037a8f0abe9fe41090cd03f7d4fc030bc7b18710b78005089f870702de870c0ae9d7082ac1af09028f808f040aaf0378af0103,
  0xfddf09cded0501ddaf01c4a3b90811c7d70105bacf03119fd72feed25291d02c97f801a6d912a2a8080fb09f010cc7a70105f1e701f3fd0129ef0403fdbf0618e9cf03dccfc0025ce7045fc6af149ac2060996df070af5a70ff18c15a3dd0707ed870203a9daaf38bef80fd480eb072e84cf7cc3,
  0xfb0ff0659a70010ef8f030f90f722dcc101a895e004c3efd102d08fe606238f0507b6e70209fff7038c1601678701ae878c0344bf09ccf30787b10813d8870311b6af0502a70b11cedf0d5b91c702a6f5cc031185cf01a4b09d0217bf0411fbff05ecd20305c2bf072289ef33e20234e70305,
  0x7f8b201d086a80338f8d72ca5db0921e9870703dbbdff018a9c039cdbca049be90117bf0101f289af0b0680870a0c87050c81df0601cfb0a711aa90001692e777d101b4c4bc0306e6bf01a8a39a02bcdf9a0201f4a79f05cfef91015dbf11a48c08b0c537cebd05c9f00263b0b726feac0ed5cb,
  0x7e3bd0119f0b70fc9b61acea0010baf0157ffbf0a11cd9f0309abaf02bddd9103d6eda9018ff8a05aaa9a0171be87031388f7040bfedf050df9ff03bd82d861eee10191e6fd0412b4c707028fc70102a701108fbf128cce299ad50302fab0c7010396f70003fff70102b0bc9724e28101dadd9a,
  0x60283f7]
def q25 : List Nat := eval% seedRows 256 0 v25 []
def v26 : ℕ := glue [
  0xb1e119fce55deddd03038fc2cf1591d320c7b101a0f7c404b3969101bb82b90611e9c7060aa79708c6fd01da8be971b91b89830301f487c72e8fa306b3810806ef0301cebf08b591010282c8bf0066afcf0fc2e8000284ebaf0202a5bba7050f050fbf9701e6938d0202fc9708b7c412d5e59a9c,
  0x90059a900187a013ed8106c10202b3c4f72dcea004d2d9b20d88b410d8ab0501f0b9ef569c050ef1870503b6a740b8eb01e3afcb199a940301e0a709b1fc0294c001efbad10386e4fa010bf487011487870405fcd70c0198d4a708ac850137a8bf098ed10001ab9f9f0182979360fc1fb7dd01af,
  0xb195001a8abf01c3fc010798ff06c7cab40a95ab0301af95870fa990f21bf8e301ebf6e357c9c203fb991092cb03fec3f211b901c3ccad6cd8fc08b2b003ad84f302c4b305eef10203d1b709709707a5d411f7940303929f12ee8d02ff8b03039f0dafc30cc3f1599d980c9e018e9d1ed6a464ac,
  0xd9d2010196f0a707a8b6e402eaa7e20512cf22fb853ff2bd0e0293ca9703d0eaed0792a2a412a1fdd11995ed4e82ec0204ace6d702a4caf2051df8c70398e3e50120d19f01b6c3f901fbecd80398afa60402c7030bebff0607d1d701b5f7d80703bce09f0402f791e7031e8ae73ee1fc3dd7905a,
  0x1a4deb206f1ca020184bcaf082c95970001bacf031ff4ff0815beb70703ff0d7f870509f2b70066c2df03028cfbd77cce020bfe8f010da792ff01eaa8a30d99e30ec0bdbb0330bf0114ecf716c4b80d01a3f70801970a14e4d7062a870809baff010bac870324f9c75f84b808bea2a93abce202,
  0xde0208e7a707eeef0a5efc8f3eac850407faf7df01b98a018acfd0035a8eef10e38916a8cd09d38eeb19f45a9bf119f7b00197fdd3030997d707eff29201c6afb9002ae4b70a89a303018afa87020aa7e58702fb9d5ed6c601adf4cd182db70c0182ff12b6d90e3ad1ff20fcac2895f806fdc6a1,
  0x8f0ad7aff634b18c018dee0301f59f031cf98702cda2041ff5ef0bf402138f0ce8820142b7062f8b9f08b6be826bcdc80204abc9f705dda20301c3e8d7030284dfb7199ea834f42adc072dbf16b08b09cbc4070dd7970501b0a7024084c73f8482021beda74c9403128fa719f1ba0330b3e71697,
  0xd0e50302e5d58f010198e687144bb7179ddc0122d70fd09b58d3d80418c59f01088ca7093daf0506d781df000c87f0bf0b028095ff07178d8f0b09e8a70a0296bba701ae000afaa7079ec8830201fcc9bf0d17a0cf01028adbcf21b29301e7c92da598032fefc70116efcf0628ee870312ff0001,
  0xa07c0870a11f49f01f7]
def q26 : List Nat := eval% seedRows 256 0 v26 []
def v27 : ℕ := glue [
  0x1d7d703c183e908bcda7cae2eec9005b09bbe1cf7e4209b18a3ed024ffecf21fee9011a88df03fc13c50e8eb8020190b70006b7069f9b07170207e7e703dca60214b58f0a03f6dbff0301dc8f66b7f50303d19f071584c7050ca2cf02c8eb01a092012ee4cf025f8f0008ead70317f4bd81bf,
  0x79eaff0d9984778a0ad5f920dba00420a6cf030398e70801d9a5870219beaf07fffe9b0207f0c29f0209ebc4cf0548a9af03158df7000196c5ff0393a1fa17ead202018682ef17f7e40010b5a73fd5cc73c601a4fa0405eff70117bf0ff8fa0401bbdf09f1c315d8ec14beeb1897eb76f8851c9c,
  0xb693350182f5020cd8abe7064095bf0490b9e8037dcf0417dca70215e6cf050498fdff19dff217d3015693a70108df9f0e87c802abd0fc01c69e9d0460cf01d1a1010fbfff0780e81adf9d07978411ea810212bea7032bae8701ba84c059c59907a1c1c02191e953baec0433b7030bd7188eef0b,
  0xfaab041da1c7758bb94bfdeb01a2d9d403ed9e091783af02028f9fdf418c930719a8cf0727ebaf1afab10295fcb379b0fb0184ccd800068b85ef0def83040bfbf7020ce3873ebe9d1ffa15c6aa0190f4e249ccd203e2f801fcd1fe14e89c1c84d302fdefda12cd091a9bdf053fcc9702e4fca317,
  0xcf0401edcedf0517ecaf24cd0201ad8f03eea814e1d502cc93802de5d102c7d9bb17be04f8809102a4c0a17591b535f0a13feca00184da922becc201910cb2c804019cb7037ee3cf091ae5ff40e38b0382a217d0fb01b5f40216e59f388024d2f1050eeeef041be4d706029ae5a704f383b102a7,
  0x90c713e2f62393e8058fcc0003fdd707afa30126ede736bdb20401cee1a70001d48f14ebfb013cf9f7001986af2ecfe502b3bfbb02b4b5010de0af00019eef02afde933e9d4da404b2f6fb0eae900401d8ff10f812d59b025cd2d701ecb7d40019a8cf0fad820019e1cf0006c1bf038bbd043ee6,
  0x9f02cd8d0aa4d00b04a292af061a89df08f5e495249bba010192a6e70501bc8f010e85b5ef118d24c2e207869d81021bada70f94cb029f94fe0a0297ff17d69d03019ab4cf17f7c903779aff03c4bee20034e4b70311ef070d9a9702bcd09c026fe58f1bb8ba60aa58acc80eb5c345a6cf0802a9,
  0x54fbb402a1a408c9a301a4d300109894e77a8934e5f30bc7c9dc0101a2b69f64fa8f067dc9972edb9961e5b8012ca79f249abd0904fadf029ec0f307d3dbb230d5d91797ea01b6eb01c495941ba2a83d85e901e8ce9b080389ff5ce8d8158da401169ea700018e]
def q27 : List Nat := eval% seedRows 256 0 v27 []
def v28 : ℕ := glue [
  0x96d9ff018dd00682f0f93acccd6f821bce980403ccaf017696cf0101efef0bacc90c83cd11b5e20503ca88b71baa8302abddab20bdd402039f0218fdef029984d506a38c0c85bb01b0ba8c6aeafb034af9ef0193a7a511ba8159f49838d219e5f105aac1031b84c706afaeb501a3ec1c8cfcbfea,
  0x92020b95df4eacd3041dd1df052dd5c7061d8f1294a41696ed012b94b709fd218427cbf30db89ccd02a691ee047f0857ff0317f98f08028a9c8f08129f031f98d720e69327febc0bdaa9070bc0f99f088fac0403e0ff059aca0502a70d0399df0504a0c70702a1d48f0119bed99708f3dec20001,
  0x4afdc369c3d901ee9301e49b8a02c3999a08e3e5dd1e7e0efab401b8ff82783d958d30d2e00195ca018b849857b38a02f6d5fa04d1a8011490a701f0de8a268cc605a1998305f8f2001ceef703a1e193030c9a8f0188f502028b9f02b6dfaa0504e7b3b70058970196c90abbf215c1e915e6b26a,
  0xc32cdaae01c79aa2000f8710a582001ddfa7011eefdf02748f1de58100029a87309ad2020db38f0a6de0bf0202f8c1e70993959b0073f70198c3d202fd82010bc1b752b13caa01be84c80838ef0701f77c95091ebc870560c5ff0307a6df07ffa10fd58c033cff000de89702f188d60309ccdd97,
  0xd4b92ef98c0680b00191a8c23cfd0602edef011db6b707bcf800208aa7041ec287025cdba70017bf0463bc870301b6c9970a8ecccb01b7f3f4029bbc9d1117f48714cca20403feff050fb88f091e8387020184870778ff0a2cc5f70d03fff7005ba4a712fb81041ebe8f0002dce70ad6c9a007ca,
  0xd1b305fca50501fbd7045ab0cf060cd7f8ff21dc820e83f101cdfcca071ffbd7003fa0a7012bd0b7006594df101ff6ff088793e90d02c1ad8f04bba4010fba8706a3d60006b0c72c89fa012cfadf090287ef0f81c5ea139fb838e3ba0df2c419ffca029d82e30103dfd70c13d9dcff0381aed82b,
  0xdf010183f4df010e8f9f0507f197051ba7ff05c7cb01d5f2d920aaab5ef3b50841bf0204a2b71dcafe059dd19004fa26d6072bacaf000b9cdf05798ce73189ad022fa70101ffcf8f04108ef3870607d0b0a7091ffc87030f05cb1abe10940192f436dddc01a897ea021fe3bf0101bdff32b2fe0b,
  0x24880b702d5d2d14ff9e96ef68429c9c402709eb7038093935efcb60204fad4af02a5e2c34ecce508c7d4da02c8ad9400059bc6ef02f8f7f9089e93d101c4f7c216d699ca01aea41ff6d801eda4db0f09f8b70605efdf1b97f9072bceff2383800321c5f7093c8f0704bfb4e701018e92]
def q28 : List Nat := eval% seedRows 256 0 v28 []
def v29 : ℕ := glue [
  0xda000be7bf0ba5d40217bf0208b9df0ac3b30002f4c58707a8b80422fccf048afef830bc8303f9a601bc99ad0139870182d80246a729a2a633e60511eabf0011f1cf6d8fec030786f38f01a49a9c0c1ebce7051de6cddf038ea457d5fb020eafe713d2ad01b1a2010ce6c0df02bba3228adf829e,
  0xfffd071fd3df108593148da304028fc70002a7021efcdf0594fa0606c7e7ef11cfed02b7d6f00021d39f020cf5f70325c5c707af8b0624c2b700109ebf11b4d532fde253fedb46ebca02f6cc0501b9b7ef0105c1d729c1940d82b40001d6bf13859c0102def797001fbacf0201f3e72283a018bd,
  0x1d0c98a01bb90d94ad7f9056c9721b1c501f88d0131c99f022ae8a753969112a2a30001dedecf3ba1d509248dc70259a7033db6d70102c8af34dbfb020dbefedf000394c2d70012fd8f0147970d238f20a4a50102c8ff0315dca70002a8ccb7101af7031de68f0245e75293070188f7018ced01,
  0xeec7002702c682da19dd6fa98b05c5f20aa1d502a0850101ffb4af0101aec5a761bbed7caffd0902a70a21d8df0d049c870e10a0af0703b6808f35c6ea02a7a9a201aa9d8a04d88db901eba3c032b0aa11ccd503a786b2043887bf05f68d8b039dd6802fd305ddae9a02b4d3e55fdada07c9b69a,
  0x78cbf25d5ca72ec820413e38f0020c7e7030295c68705ad9a9b06c3ac8a054ab2bf11ffd202b481e10399b68a03358ee703079ccf0795dec401c3f6a8001ff9c7020283d48f0226c2970cc4f348fffe011ea0b70017bf0682968b0408a70203e7071689d7010eb59f0512adb7000580cfe70125,
  0xdc0493bd92010599fef704029cacb70186efab03e4cd2fcc8302c996e9003198d70503d89702bf83d36485fa02c2a49c028886e31f8fec031f9f000590d71eac010bcaef0caf9b09839c6feca278920d038bb8ef03b3a90201dbd8870004bbfcc705c08a03cf89ba6688ea01bcfe8602a7eadc04,
  0x12cb8413ae8d0132e9c7168cfb03a4be8a04cdb301c69658859527e09c03f895fc01bc8b03159abf1e96c20003b2c3ef25dda504069299ef013484a70c01b5d3f759c8950601bb970501a6c48f52c1c839ae9c45f1cb0801d9accf0283efe1012691a70195e2da01e3d3e2046d91af0784f7aa33,
  0x32d4a0bd019ebe8611a3813387fa07f0f0b91d8947cbdb02bfebc5028cffbb61c5b502ae88f908f98b0131c5af01ccdca90201b7e4ff059fad238b10abc81d93ca08e7e92ad6ba00028eceef0197bdb60210c1bf28e2aa001bebbf27ff9002ec84ea018eb39908ec9799029d8a8a01acc520d4fe,
  0xcc5db06a4b50688c5000a9ddf]
def q29 : List Nat := eval% seedRows 256 0 v29 []
def v30 : ℕ := glue [
  0x1a80f90186f9ba19d7d1c401df91a622f9efe30cb08635d8c5010799df0102e99baf07079c80870113a08f0002fdcf12a68c07018fdea703eefb9209bbe7a50a98bdd23cbdb40002d599bf0281ec0423b7cf0bbee3833780d319a791026ee98f2394fa045fe6df7182fa0901bb95bf2889dfcbbc,
  0xb0b712daa2092ad9870523df045ebfd70601aacd973b90881e98959808a6a303ae9093022384ef028aa301c7ab003a9af70201b9bf0014e0bb9707ff87c1072bc701deed0355b6b70bc2a7072bea870931c70a3fc3b70013998c9701a2ab922bd09d2bac499c810401b0a3f70014a58dc70fdcfb,
  0xee01d7a4f20413c783a7010199d6d716a0f2002cb6e70299c9e216af960d92bf0101b38aa7048cbbe50a0987d6e7026481af48bac104d5dee301b6a6dc02e0d7c11583ab1290bde20016aeaf0120ecd70394b9890f2bea870a0fe1f1c75dc8b101ccd38a21e423acd101c2dea301019efce70130,
  0x18facc34eef99011392faef0190e6f8020482a701a2d49c0945ddbf02c1a19308cca54eaa9e18d483ba038ee1bb1bd3e62caba104a9bdd234f00f82cc005eb98f07318cf702e69001d5a3fc013a939f3de4cd007f07ab0005df870227ce9f10c3e02086c30282de854b9ac90110a3a6b702c597,
  0xc9aa0145af01d0f7a3062eecef418de20241d7084691c708acb7c01c9ee4890b0d9f062bfaef0717c1bf0703b9becf0c2fa6ff0717bf0740f4af034c91ff038c8bc212b4ca12a1b10ed5d0bb012d958703fabdcc01fffd15a4ce046fb8c734eef102dacaf803c3b901df98e1041dcfaf032ddf8f,
  0x84d70147efe70357d2bf18cbc848f6b112e79222fe92030b9f11d99610e99206cd9c0703e4cf06029087011eb0870b1e8b9702f3ed020791cc870d48dcff0201b5a7d7092f8caf0301d0970122dcaf6e2c96cc31a9ae2df78d1495bb0901c8a70001b6a70ea9e6013ab4b7002884a70bafa8842c,
  0x6a2af000f5ea5e409f88faa2fe9c90301c48e8f0310ef012fcfdf0010b7e7018fdde101bb8630b1d91091a0001090cf001dabef0031f29f42d5fa01d5c3c00be1a401f6e2f901e2889b0303a1b9c74ca1c30110f9e75b9114a09a006fd98f0103f2aea70504f4c4e72ec4a11987d242d2c50469,
  0x87024ba701e4941980ef0116dcff022bfed711e0a5f628b89262ea73f40201c1970599b8022beb9732fcbc00039f000382a7051efbe70bb48309139cff03029ec497002be5af70a8b00501b7d3f713a2e30231e5970002f3a70035818712a0e9c40383fded198ec6e40008b9edff0513b78ba704,
  0x481f7b10004dd8dbf01950289fb02fdc1fc06fc90d619a9b58908dcb4da0431c70228eec7050698]
def q30 : List Nat := eval% seedRows 256 0 v30 []
def v31 : ℕ := glue [
  0x4d9ee870a86c5e800019da3c77fccb21798f1031dffbf027bc8cf036fb7df0190c6ad2fa8aa0fe5a30011c19f7ed5b90922b1e70e12a4870603fec59f010fa7d701bfbbcb0103f4a7df03edd3a302049fcc9707dbd0d1040398e7041cd7a70911b6af01c9fa940369e702ccbcd2003383aef2af,
  0x329d6b7019246b90005d6888f1af1fc000582a9ef000f83a287028dfa91048782d80234e0e702b8e603319c870201ccdbf72ce2cd0c0283f70231909f06018592a733be8a038bed042eb5cf020280c7031ea0b70117bf26dab402018fb70042e49713afb101cbe98b01f8dffc44b7883dcc9800,
  0x17cca70142d6df000197a710ac9934c8c949fcb1063bf0bf0302878f031ef5e704029dc4df01abfde02dc9d601ec93ab04dcaaf11dfeaa04bc8ef3019fce1cced30289b30208ebbdbf35dba4019690d94f87800520bfaf07699dbf4ee1e101dd87e02ccd812af8d246c5f84d961af2ec04c4dba5,
  0x87000690e729b7fc00019bbf0249f6e70336a0bf1aa2f2f537d3f007dfbee40006f5dab70369e722c1d614e2ea0302eb9cef04d4d3fc4ca3c107f99a0101bae3ff30f9dd06ebb9902bc10d91c70001c28f32ded3138fa322bcba0104deb4af0402cf9bf701cbd4900104a3c8a717d39e1999c904,
  0x1a9fde10210aca726eba90036e3cf70f6da2a979816e7d803f5e992001081e9f70635fef70295f7c102a9efb8738901f7bb9938e5fd01a8e0d001dc992f9c8e16e3bc0202a7042080ff08a6ff890902a6a1e7010aa9c09704a1bef10101e0d0ff0e88b50204b7cf01db249bc201c9b9c8004ba4,
  0xc09915e101b0949c01f1e1c81caaba040881f7b70231fddf0482ba8365f2c60213b487030cc2ef0101bbdf14ef881bc5fe4eee8b0212c1bf1ae5e20395bc805ba902c8979102adcade0105aca6d703bdc7c909e5bb8235f1dc769e94031d8cd70395cb0328c4f70236ae8738a0cae10102a0b797,
  0xdca70004cdbedf0409cee58f0001df003bffa70041a6870001a9f8ef020194898f2488a2011da8d738e4880071a7044f98bf1ba3dccc0497bd820401c3870925b7ff000be48f0302a3ff0406e687158205f6e3e016fbfda902a1dc778a0003a3a70214f6a70208fbc70828cddaaf0f82e2db209b,
  0x258de001adc09b0003da9f3acf8302a6de9816aeebb2002ff1b71ff0fc4aaea10bffe80408a703fff5010291f7f75a83901b88da39c4b108ce99b301ea87e3019269e017b4a303c2a2ea7deef80007f7decf02c0f0d63bc7cc0102bbdde70480dbba0275ff2498fe18a49e039c73f503d4e60121,
  0x1e9fb705a6cbd8020f9f1ff0e3001189c58f0203b687af0a8ad1]
def q31 : List Nat := eval% seedRows 256 0 v31 []
def v32 : ℕ := glue [
  0xb7e2003db4bf5bc2fb018afe0003ff0201ee973cbb89023ef0d70013af03c8f8003c87c70a05c2bcef0ee6abea05b7fcb10211f8b70188ba02b1f8ad05829a04f7b617c5ea69d102f79ff601d1c9020181870c02f897101de7ef39e0fc01a5f5864996070fd29f1295c10119d1a7003cfb858e8f,
  0x5c6d2a60001f7a99f2d930810cf017bb702a7ec81003cff0185d9f208b7ab30a3890b088dff0105d19701b494a20554ecff01bbdb32b9de062faccf02fbffba3eba8305149fc5df06e3fd890801e7ff3c8f840240fc870603888f0b3cedf700208b871ef8810502bee08715b280f468f692038e,
  0x1a90d6a763bfa90003f7f49f02fbf4f51701c0871042bfff061fffff0904e280bf01bfe60fc9d702e3b9169f9510e5db2e96fa1bac862bf7ac11f48129ffd91a83a40604bff70718c2cd870741ba8f060587ef871784b25af39114dcee043b9ed71cded1000db8c7012bd79ef710a49c0105ffef,
  0xaa003cac8f010183a743d8ce0008bcaba73dbe067f93ef23b3c31fb4931493d915c2ab01d2a4890524d1c7020197abcf0388e4a1031097d4af08c898a107f3fc8a0007f497050fa1cba70002d1ef063cbbf7418b001fe6a7004ff2ff0390bdc80101a1bf3ffefe023dc2970e42bbef0015baa705,
  0x8e8a0ba0e2f007a3b907bfccf607e0e18508b198ca24e7a3368fee002dc1d6ef019aa402f6db7ff5fb0122f7bf0208fff751c7d10d40f88f0841c4f70207fbfd9f010183d7038baa40e684029f99aa0284c9e2000adaa730dbdb0505f2b74ccf9a0103ebf4c702019ebfaf0041d70040d0df01be,
  0xbd01f79b1595f539d4cb042dd48746ea811af6e823dffd0d9ff2e1018ed5e65699b8340188f302e294eb06d5878036a5ccba46c7ea01f4da0306f5bf0003cef5cf16a3feca02a08b0199fec115bc860202afecb71bb9cc02dac8d203929fa8018cec01afdfc601078f83df0121fec2bf238e05a1,
  0x90d39804ee9fe81602018cdf46b547efe216bd8b0541870643f28f08dea526d4b402c49a32b5910b04c3ef065fbfbf2ef5062495cf44fd9e0292bee2022c8f0204828f658aa202eac79e2187b31eeefd29b7c50189bfdc03aee68217ccba0192ec95083ee4ef23bbc807c2d79d0996eac802bbb7,
  0xc0df0132b8e746ad891cb89801038b9fe74ebde00101c6b3df0344e3970137dee749cbba3ef0a216a9f3830bccc6d10624b2bf04239be70195e101ac964c86f30604eaf4e744ba4ff002a60006d1d70318970301ccff14a8d70423aebf1298c80344b78f0dce8e0346b0d702bfae010ba5f48702,
  0x1c8fbe25a18e0545]
def q32 : List Nat := eval% seedRows 256 0 v32 []
def v33 : ℕ := glue [
  0xa89d0546c7c700229ea70903fdd7038a9b0a19e38f0805debdff14bc9a5fa28a20b9af011cebdf45dde40014adbef7018aaafa06ccd3a8051bbaaf08670304c2d72695ab06c0d0c260c9a906c3aad210c6b26382d104fcea910ab8c0e0068cfd880faab9f907b0bb82030190bf438b47bffcd2fd,
  0xc40101cccfb703e8fa048ecdc8018fd203ab87f603c8a2d9026ab19f0111c0ff97138e005297039eb60047d69f23d8f205b3e3b101a4dc9b030becd7d709c6f6011dc8c746b4830008c6c7e77097c224a48125fcf803b2e9f90a5db7a7010fc89f01ca92e80180edab30921fe2ca06c1a9a801e5,
  0x1be0a70919a2c7010391c70c8cba17b7901ae09a020bd1d0d702c6ce9803f59905eddaa2020384c70034b48706039f03670308b2a0a72590b803d0848815e00298acdd01f4efe901bfd30395f301ba85ea0040eee7012ed38f0203e2bf013dad8f052fc70301cee4a703a6bedb15cab7c901cc8e,
  0x8c780e1012ed6c703929b990503db8d8f2b85a00db7908502a5879e016a9c8708d3a604a8d1c201bf83c605bcacae01fd8ca004f68e06bb97ae0002f7ca8f1483e4ca020282b09f01c482fb0007feb5f70024b8ef05dba3d065ca0006b799870129c38f03e69b0607cb8fff08d3d79044f1f900,
  0x71dc5df29b0ab018be1b103978198010198af509d9d02adfb9e0020fdcf018980ca049109d18cc00283beaa698b95044dc5871ae59d001193d6ff20b3c1018196d43f98fd1ed7ee08a89906039f03189c8701fba104ff95cc01018c9b9754c6920222fee7026ca701929d9f0472dbd7018a8fb1,
  0xa804949ed616a2fa0acbae0ea7c0239acc0a93b5021a8da48f0142c5a74abe8be90ac17dd9fd0c01b5d726859e2895de028e87c361ccfa69f0ec0f8095ba0b41f7e71d94987d8899021e8ee70ac68007df85ac0689d1e904e8f6c802a69fde2bd8ec1de4ca000481f706ac88012197ef0404d1df,
  0xda0fd8960999dc18c8e813e1c10293eb003ce1b70070ecff02cddae1029bf2b806aff1030e9781a767c4b079d80209bbcf09e7c5029fc4be06c312a047d5b20680a5c248aea91393c3aa14e2badb000393c701a2e20024bfff2095c20305da8de718e4d8ee24d4fe4bbaeb71f0d003b1daab04a5,
  0x854ebd35deb61789900691dbc1002bfee8af0df6b8b201018d8e9f0202eb870894de064c9fff015ea0b7059e0201a9d6af268380b50deac1038ef4fc015780af0253df0289bbeb0629a1f28f03a1e810e4db0353ebd701f690d901a9deb206f7c8dd2b84f9032ea4adef3eb890c3000fb707bb8b,
  0x27c5cf7dd5068cbd050190dd870139ef0489cd02c38fc30e85b607e5cfe035cec0]
def q33 : List Nat := eval% seedRows 256 0 v33 []
def v34 : ℕ := glue [
  0x28ef2bf55ed9e0103d1e6c759adc407fe8d0102969ae7019df3eb0c9fbc07bca4c10359968f11e4c9da01889c92019d9ebe12b884b92decfa1ee4869006ee8608bc06848be1079ddce8081f9cc88704fd888a039fca9e018085e0017dfa9f0001c4f5ef35e7830757a7ff0273870157a6cfaa8f,
  0x1dbad3c107eec914a6acb859f1b305c3aaba09e3c8a10101af8f067d81ef3bc5f322acaa0195dbab3de8bc062fef03b79102b9ddc63fdc810482cb0348ccf730a1b83794e80102ef05c594007adbd70c81c204ad8ab901fbac811995e9c9010fa6efd726afb79641d3013f040188f4bf0f999001,
  0x22c88870306f986bf067bb5a70660e5bf01019d979f5ac1d105c1bfc144c1b15cb68b011cc589d70160978f012aa2f707fbe6d602c4d0f505b594e957f2c20282c3d9015bc28701a6cabb01a3d5b03dfd0128bdeda702abd28102c4e58a1ca38f0109eeef010bfee728b78001e4f1c904c5e1c0,
  0x3a0a0870260e7c70832dcb76edb8e7de18c0401bfa744bdee011e92e701ed9e033bd3ff017ecf5397fe069cdb806f82c20159cf030fffffa7015d86df1fdfc60b13ebff0103ed909736d58b0801beaf076292df179fcf07018bffb70818f6a5d7309bcbf00504ae9f0201b709588fcf0902f787,
  0xae00018bcfcf01818efa01fee4e90787e90e848ce81bf2f944ffd85aeff02efea661dbed08ddc6a8010ac492ef01b7f88901cfe5916295fa01debbf805e592010183fdf70201a180870104db8f015af4ff0104eff71bc08b0304bfff1fe491071fffff023ebe8f040591d2bf5fe1ec0989edf000,
  0xef108fa30309d690af2c80dc000195afb71da895ec03b7c2ba03b8fac90395cb0201c9a2f725a6f36fa6a1010ce3870302a1da8f0196eb8c2ffef118f1a002ba8efa2f80e9ea0207cfbfff23a030fa8cfa51ba8a01d6b2d90201bfd75599ca169d92935feaf201c4b9d57df9f001dc80db0189bf,
  0xd2c7083695870398e5020aa8ada75c8680079bb58e09b997c205ffffb3056488df050c8dccb70185ecc006919e54e5f030e2f08008cab0057a85a7033fa0e718bee810f0a6d202048cdf0151c4a70c0d96af025798870014a4a2e70210a0f9b760cb73f2003dfce760c78b32dbb83df7c6041faa,
  0x12be83a80acc8af1039ecbb1139f850167cdc72483e202f09ef201abc7d0006389cf01c299a35a9ac02bab021f9f9f011090cf12f2f80282a9fe020193eea70203fcdf020bdb8f0506dcb5e70501aff89f01b49ea207d88118c0c201749ca70b84eded0d9bf9d10f9ffce00506b4df1ffce60409,
  0x58aa60604e2b9d7010292e897015e84e70018ff0227a705b0c30061ff97018d92c961e4c9043c90c7036fabcf5a98b105d4bff907d9db02b483c2018d99da]
def q34 : List Nat := eval% seedRows 256 0 v34 []
def v35 : ℕ := glue [
  0xc932959114b7b80108e0da8f0302d387398af802f88d00018fa700128dbecf55fe982ca6d00490d901ca84850842ddd70fbb8860adc33dad8b072fc70106ade2ff0009fdbf63ce9901abb3e51f93990110d3af01eda5b102cbe3e005ca8ab066c3d209de98a30a91b1c8022a87f5f76884c3f0c9,
  0x9026ba870201cdf7df01f68520bdc30c3fcf020aa4b2cf0004acf6b730a1890be4d6a9329bdb3af1de032399a70252ae9f2b8cd9011df0bf0bac8337d5fb0001989ebf0277efaf0041eb9f09059de4ff019dab9801c8e2013aadf714c6f9062e97af4b9e8101b198e10286c4a20009cdaccf16c0,
  0x2b99cef0190ee810496a7e5020198fdff0106b197021da701fbdee934a1d03483ced906c3a90646b48734e5d91dabc5f20501aed769c5cb42c0d30dcddd081ad2df07c6fa83086af7c726f6a612848f056b859f25b1c9020ed5df0104aef5e708f3f956e7d40003cec9e74db59040cee90da1b3,
  0xd26faf9c0101d6f7018ac2fa01aae9e9016b8eff042b9fff01b9b9012991fcdf000996df03d48004a0e2fb02d1ac800003dec5970002d1c4ef01258a973ffffa0bc0f1004493a70505ffef0586d4b90a4a81f70405f9bbc70aa087b20202a7208c8f44be25b59102069ebf17cce6b80ab395a903,
  0xf7a063ddc811fa9a03e7908002a49fe00e8ee20cbdc09b61c2d03787b13493ca0b99bff10d97911ebcea036abc9f001ec8e70180a6fa06aec9b5059097e104ddc0d50105ee80b759b0f21ecfaee970eea202d0dba8369995d302abb3ac08cd96db3581869804fbb865dd9002e1deea01df81b569,
  0xb802cbecd0057cc4c739a3b802e6ec8a1e97fb040787b760e6fe0acec43fa8ef9a14a3a9067f0501e7e702dd930362b887040fff070ec2c705acb10135809705049df70af4be9e2ebaecaa01ee9124bc81000d91f710b7c8026f9bb2ef02a60de1e1f50feaf6e505fdd2fa1cf4a5a860c7880184,
  0xb5970207acc38f2a9df1900171fef70206808700429eff2fffa505ea89a80203f58701a2d29001b6a590058a97c203d08b0f9aa291138908d7c107b7caa33f9cf1188688e902a3e98008ff8eb375f8759de804d3c6040597cf3e92f10176cdf70496b21bccedb11fe2ab0340cbbf0119ecef7aa8,
  0x80bcd8c9f01e4a4821aeeee892ce3f00796a30208ed8f0cbb8da50203b9e3e73db291010cd1ef0705ec9ad708d49006f2e50686b519f7dd14e3813dcd8801fffd0384808d0539bccf41f2aa3fc58601838901e7e1060b82e1af077d85ff0125b2878f49f1f902a1fef903a4c68b0213f70501b5,
  0x50fdfe2bd9afc50316948701bdd5d6069aea8802b1f8f2778a018ef30bf089006c8f8705f7807c96807299fb0907f3ff0573808f048185037e87]
def q35 : List Nat := eval% seedRows 256 0 v35 []
def v36 : ℕ := glue [
  0xa022a5920cd7a8b127a8c202d7c18a05f6e0ab4e80d54dfc803cc99105ef820591c101b0b0cd03829e9207059daf8703a5a9028dc9950201bba5870226e29ae70ee4bbf80705ffa7035ef6ff1b89f9043c8087034280b70b02f3d703058c970b74f7ff0004ffff047fe9ef33da99037bf7fcbccf,
  0x5ef8301ebf6930932deac87048dbce804e891d00201fe96bf05bce8c10745fff70c09c480a75285820458b2df10bfd60a2ba0970175e6e710b3d90a47b48f0003fe970131bc9bf70c089bdf0790850577e3af073ec4ff0509c2b18f02e9ff8961d6c810a396088ab208e0c7f60183f38d4d8387,
  0x819dbe118495c80001bc87a7003dedc757ac7bf7900203ff2fcc8d082d82d702a1b1b50501c3aa8f0186ceb90107b983c7050183e2e7001ecea19f0fd8915684d811889fa20893f60110e9cdaf1dcec2eb0202dfe70304b7017fdb9f0785c5fe0479d8ff02018592bf7985c10501e887017f9faf,
  0x14b8a79f0bb2a6db23cec5bb2ed7e5fc01baa3e820edcfb25bf1c5f8012bff076eaf24fdd559e88105f88d08018295f70197e4fb01e08d860903b68f0504d1e7097ffdf7000ff8fdbf2592a25fc5e10005bff4af01e0c4fa039fb0e106c0eef104fcb19304baf819fc0be5f10033d49f3a8dfa01,
  0x801ee09ac504b4806cf0ed29e9da0604e4f48f010c87030296a70379f4df027796d6873a8f8904b6be0301d8ece7018dd6ba01879957a78006d2f1f506b786032cb79a87004cc89f0540e4cf0005fd8cd701bb8bec08a58c07b1dab10301eee2c7058685f10ce9cfa9050f9f47a0e50180bee502,
  0xcbc90401c2bf51f4f10a29c187004dcd8704a2cb2bfed501db9efd0308bbcca71cb2a904c3b661ecd0057dafff7afc8e1691de0631ed8741bdeb1ce79b73ebf20bf39ec50bb7bff006aeb6890001beaf01149e87092e970101bbcc8704b6a5a029898a05e8b07cb6885ba90ce1e0000183a3df63,
  0x6b7876ee19e51a98b7bfc9201a7fc884ba48668d00a04ccb1c713c485f50babaefc10d7ab01018299c73de6bc0101828f0039d7022ad88f06279f8755b3b40341ecf70201bbdf015481af0516d1ef6bb7d0019190f83de5c00104f0f09706018cd0ff0002b2cf0541f7bf049d8dae02289f01bb,
  0xd7e10059a6873ec885030ee2872f818b0016c3bf3f93b9043de1870f86d78125f4930503a897037ef1a73c8add0501b6a4f70022fe96f705ca8fd90de198c80da1aadd0105e4af3fdcca0644f98f017aef0404ef8f3eb5cd0106b2bf000d96e70afe8d099ccca5020182c1d729d6a50a08f79f05,
  0x5029de7040ddecf0a2fffef0757d38f013ddda703f6f10cc6b1c97388a94cedd1018183a90ba293bc1ee2c5f03c9cd4d00001adaf05eee304921f]
def q36 : List Nat := eval% seedRows 256 0 v36 []
def v37 : ℕ := glue [
  0x8ec7b6019384ab17eff9a907598eff0197b5ae13f5a8aa4ba2b908aff1e8020d99e703e3e0e20280ee900bf8f1a840adf00196e2ed0103b6a1f70d06eea707c0d30b26ef0a78eaf70f11b78f0247a9cf149fab043de5af050bc89fa76bd9b266b6cd0b8ba8e9019f84aa1fe7dae6019188f5be8b,
  0x86040edbf6c703b9bfb1539cb00da5f2ea00179a9701aed449da41f8a810bed302ecf7da0401dee18704a090da05c1e8ee32e89a85088ed3aa000184899f07a09105cb81ce01078cfae7000197bca7074387e7031cf087051499c8c700098ae6c705c0e3a001cda97fd1f409a2858a0194ab9e01,
  0xae0224efcebf0299b8950c94f3a10118e5a0e70aa7ad800188e2d1000c92ef0ac8a2e10108dae70186e49e030198eda734f5e802039f03019783ef0308f992df0303cccdaf0e93f0a203d9c8ed24bff601cfe1902c84d503a3b2a9000e88870106beef00018ffde70012c085df11cb99980185ed,
  0xb202018ec1871acb92881aa9efc801d4bdc006a1c18201fdfec26795a416bc910dfcbe75c2fa1e8dc346dff2033399df0aa5dead02c89da60178e2bf019f86f80015a1cbcf25dcf9905fd0846ce59633a3890214d8a7030edad7bf02fe87860af8daf603fa97d001cecb0327f5ff719a8106be9e,
  0xc1bf07a299c001a6d944c6a111dd1baac070fde533fae4fa0101968a94df05b0e8f20f81e07b89c131a2e5031fe5848f0183f3b145f7a201ef92a939e1c82b93d6d20591900201c3ff13adb82ec3bc329ae0028dab8001f0b319efea02afb5f91d97a004cc9ada019ce8824db3f508af810494e1,
  0x2eace7c132b5969005f9a8a301b4f7d105d1c9e6018c97adce6b8a2689c10a93d116a587d112f0e19e2db1920063ec871287db058088ab35b8ac890128d4a39f05d2ea074daf015e95a73083aa0da2bb0ba4a281339208deee29b4bdc407c5ba9e4896e068a5000aa5e2a701bb880b8da1050181,
  0xcdc80001a0eddf02cffd812bffc953958afa01e6efaa1cf182b40a019ff70201d6c70201bae9d70043a0a75ca0be0ad3ac01a5acb50501c0b7b70c439c974988b7a308e1999b01aed7f801a6de02cdb60490a8f101acd89b3ac3b5d0528fb91681c1c30105b706c28b0295909607ffe80398b288,
  0xaf9fe14489fce201f0a2de05e6cf8801d3c103bddcb00cbeafd97293a90b01fd82bf0743ffeebf05afdd8a01d1ecc005f183fa050195e2f701e89df1002aff028ba2d9050790ef0301a4e1ff0053df55a4ce01fba50202a1cd9f05abb4e10fefcaa109c3da18bbc554c2c005c4cdc271f0d9e508,
  0x7e0aed743c5a4fa0987d40276e2af04f38b950102879df707a388910ce119c7cbd0268da7ad01b0bab90afbddcb04e9d2e80f]
def q37 : List Nat := eval% seedRows 256 0 v37 []
def v38 : ℕ := glue [
  0xf60d900bfaebe90502f5e701f8c3e101b39fe97eb5e9024cf49f01bbde9b2edbdb03e08ddd01939bc901b6d08026b8e2030282c88705e6c605948105c08b04a995a2119dc90317bf0401f6a0ef0301bbdf0305b1cfa702b280c841e7adfe01b98a08a1e6ce02f4f7bd04aeece30201b4b282ddbf,
  0xf701c0e6e80af2feb2659f9004328dff3ac68ee601b7cefa0eb4a5980401ba84c70043d7ef0e03ff0a01ba9caf0f98c5ee01cabc8202b6d5ed0101b9ff8f3dbd81023eb4ff019494cd03f4e2c90157b0dc8f01ba87a9048abecd03e7d4e806c7e9c102a7f4e32da5b2a14381cfe65384f805c6b3,
  0xc748fbce79a7ee02fbda3d80ba1dd4f30ee9baeb0301b4f0ef0a5da7bf011de4c2ff01b2d60001bc84bf3ebf8a0101bdbd870004cfe6cf0b01f3ddc702e4f5890d04baff0303cda7048898b30b01b7e28f23a189d412ffadb85fdddeca020ec6b3af0701fec49f0601bbdf0c01b8e4cf0702b5f6,
  0xe1b1d101c2a6ed05dcbcf65af6cd029eacf379faf80204bfff010f021fff010cf4af040184e8e701b7e0288bac0301ffef0304828f3ebdf50407bfff0801b5bc970440bf870103fff7001bfd90970808899ff7011fd097019cb1ae037c96870abbd803b18296020fff0104adef027bc29f0602fe,
  0x6b9ed01bd8fca10f18b02e8b9e61ef2d218e501c1e1ce0827d0a4bf0693d09a042a9f02fdfe940282ab9205d4f53cdae97f81910046b3d741fdfe78b6e30aa3bcf0088a89f50324c70788b1d6020ccdef8f37dbea0402b3a1ef40e3a214fba903cbfa48f7b60b12fec6af0117f099ef07fca001,
  0x80031bfcf747ccee1bb5a00002a1d59f37f0e90dd3a22b8ef10404c79fa70491cefa0102dbea8f00038fe7df05d3c8810015fcb70342808703018487018492ce0131cee7001e9eff01de983ba5eff505a3b5d00001cc89870b83d2e16af8a10505a1f5a70590e9c05be7e0f801c18e907581d89e,
  0xa4ec040ce3875ff2de09a6d03ce69c011febdf53e0f00699d7d80ebbc3a90e88c6000ea6e6a701ace4f511c686850889ea950001c0a2970480a9800182ee96ca0def80c811d9eac60106c702a890b10701c6aeaf0001adce9f0366d2a70820e2ae9708a3c0ae0afec10112e4c7bf0bf397e63ed9,
  0xa939f0a05d2b88701d6affd01cc859969b1d80185e19802e2c3911491e2b825e9fbf011e9a7890283ada00cbbd7a80403ff5781c7080bcc86970204c8e9970476a8e757aef5064d998f0301879cf704109cd7d73dfcf402e697f110fdb9e821b2f4e11eb797900a0394ef032df7a7032ccb9f02,
  0x11f90301a1d70124b0c3ff029b8ca01fc4c7040493d9ef499fdd0001f1d3af0ce1a2b401db8bed6f96e001a5bca92491956df08208fd82f90ba1aa8e01b0fdc9065be3c701279885870002b483c701fae9a1029d9cc42599a3bb19d6c5ea139f8ada07f69c9601]
def q38 : List Nat := eval% seedRows 256 0 v38 []
def v39 : ℕ := glue [
  0xb4b91bfe99ac03f3cfe515abb8f905dfd6a60799f9c252abe120feed013fe70301b3a08f10b987b501c3d6e901ba9e8612c7e32aa48e04e6c195080ff5eef76acfd900398baf67b5a035aead2c8b02c2e7ae2ffde101da80f502c0eeb0011184ecff028e918001078eb71381cabe01d3ac92f3fa,
  0xd4bc8d0303adbcdf0ed3d90001b392ef60f98e034ad7df73e3ae07f5c6b101aac7e505ee0101dfc3b77eecc86aadafc8018ce90484e39b38ae8ab90101be9e8f011896af02bfb00168dbef1ee789019d938a0985dcf101dcf6fc03c087fa040d85f704bdbed5011aa6cf0408daf7870da29109a3,
  0xfcedc97199109d7a2de0da3e9fc07e29cb13898b29176eead06f2f1ed6ae5f167eb83044ab74b9ac510f7e9e007c8f4e90acfd101b48eb10561deaf010190e70077e9ff0192a284012091f7d70001e08a9766b4881af68d06c8f6c42fefde2592d8ba5788a201b79a01b2fa9e108cd61cfee314,
  0xea91018ce2cb8639a4c933b6cfdc02eaa601e9f3880cc18bf81ab1ed8801dac48101ecf18114b7889e60b8f015bf9275fd0181c3f010a096e51393efcd0994ac8502c5b48046d6c05cd0c945e6e10897b49234cfb3f059a1fb1d8ce104b9dbf802b7b88903f8ad59aed4e5289a9f9461bfaf9900,
  0xcf059ec5bc1ae5f80113ea93c773f00388a9c80df5c8aa00299193976ee7d201c5ea8b02018aece705d0c0ad0401ed8f8705ebadf96e9fe801c2c5911584f27ed1dce80203d3d70401e8df01e7a68d0996f2040186fbf73bff8e0ef78ba009639697df7287ae16d6f2021a85c39f13e19b9a74c5,
  0xaf096fec8700018bb5970572bfe714928294050f9f7ff0e672c6ae000188c5d70150abeaef01f490cc01d4a5d60390ec8801d6a802f7e09a6a809fbc02ccb3ce02f9cbb901e5f8a00485a09a0403e5e8b708e4afc905d6f1881799aa8a24f9f301a183f901039c8f1184eefa2af7cae101039dd6,
  0x2d0bfe702faec9c010afbef0229d7c70401caacdf01088f0505b6cf8701bdbd930104870397e38a66adccfc0103d4e7d70201efe6af039983a4016b98c70301f3deaf088186f30247bdf0bf13d388b001f086c102d5afb408c8f1860be9a1e802c28ac10136b0ff059ddc8936ef9e3d9cc8011c,
  0xeb91cf0ec2da017ec291d714cde5a920dff8c201f2a1c802e3c3843bddb30301ecddbf01ad93c005b7ef0980fc8b013cff04de07deed02d696a00003bf89d721829a06c8abb201f3b9ad03c78fc01d84a006ffe1f803dccab140c5f40450c4dac702addcad0cd39d8403810ebcdd8c0f279eff02,
  0x46d5c855f1e55af3d5005793df0487fa0001bbf3ff01fbcb997a8dca04629698970403ff1fb4cf0743c70515f1b4c704c29eda21a3e902db81fc0119a8870301f7f701d4dac41bdce7050f]
def q39 : List Nat := eval% seedRows 256 0 v39 []
def v40 : ℕ := glue [
  0xb0058be2a072d18224cff0930ac2ef0c93e275e9b01ceaa0cc3d90a4b10303d5970201f8a70101ffbae7001080bec72a8b8e01d48aa401fc95ca0305d4ff01fe8fde6bfae502f5fcad0165b9f6e702e59911edb8cc01fc8203f88df8070af7d4b704c3b9ed1103fff70a7e80870701fff9f8809f,
  0x80e58f0e01f596cf080283dcaf2280bf9409acf43be4b008b193e9002bb3af01dbb6c50bfb85069cfba360c9f06efe8a08048dff23f2b60302b5bcaf14a8dd98010adcef0385818e02f3da912286e2a506fbbd8206f3f7830184a3ba0002e6ffef05a2bd0e93edca022c90d70a36ece3a70398cb,
  0x4c4af0401f6edd28f01cbace00dabfcee0458ffd9d768deba000fc0df2396a457d7a50046af9701c9f4ba03e2b2b6079abc88007ff70fb4e68b4aa6ac02bc92950202c7a19701c38f8050a2e6e101b9e6cb8643cc88d001b7dcc783119ef70cb49601f5d3ba0c6aa7e70199c4ab010697ff0104,
  0x48e9ed603a2b2b00aacfefe02e1d1907bff9403c7c3ee023180ef019092e560bee9029fba01b6f1e030a2910cc6c40aaedef60daec6e311cf950602fdd0a703029888af13d68ad808d9e00cf391a8030bdc870412faa3ff0201e8abd76fb0f10502f7a7f738c6f7b60cace7010a9db9a7031f03,
  0x19dfffb7040fffc70a01f4b38f6d99980107a7bf011ca1bf011599e7042deecf044ec1ef34e5da06e69e2299b80287fa01f9b7c60606c8b71bd9d2628cf60402a29fef0009d9beff0004a0f7000d998f0287d7f40d9692010183b9af0bae859c03fbfd0a7cb79f01918598000183d2d70bdcf5,
  0x6828bb31a8bfa0201fecfef1db851b39a5b88de010484b8a767f3bdaa1ac2d8cd7ddb8d060196e9cf03ac8d000189f5af020caeaf01a7989202ec8b900ebebde109afcd0501f9c6c70108d6ff0af19816f18a0101c4818704f6a38a0aa5a90a31db9f0b01c698e70222caaf09a8f2b826eeacbc,
  0xd9ab8c012ba8cf0752b5df79bcd50725fddf018ba6c60270b3ef0004dbc0df018588ed8002a13fb880f002f3e2d07bd1dd189b84f404b9beb104cdf60da69a01f4e5be01609d8f021dc4ff019bde8804018b93e70181c9a804d7c4d60299e2ae01cc840d9ba98a0105c4eda703b9e6c31404cccf,
  0xf1a3a7011fffff0194c3c867fce20015ddcf01a3aeb437d3bf9204d3a9d80ed3870107d5cfd70280dea40010dfdaff02a193860006c3c7cf0a9da6880a2d93f70d018289bf037096e709b7fb0516f59d8f12b2c016aae103a1e8830ffade0293c5bc0189b8ea15a891a007e7bba600018af2b751,
  0x9d01b3a2e95de0812fd6880394b8b003d2f3d80119cfff01019ed8a7678bf4019db2940a018bf6ef0df6d9e002a9f4ed34c4a85da997bc0001a6ef8f06bdf6cd10bdc3ec5783eb030b9701f496ad1dad8db11484b90045cdb3df12acffa20302a1c702c69d9807b4ff98031887af01dbb280002c,
  0x11c9f3]
def q40 : List Nat := eval% seedRows 256 0 v40 []
def v41 : ℕ := glue [
  0x82efb70195878a18fdd1c114adac0fc4d68014f097920199fed1075484f7018ed5c816a0b56592d10adf910101bb879f03dcdbed02198899a70df7f8f90cc6e4b013ef93f00202faacff002f8fc7012da4e70001deabc7018e9dc42bffcd0119f4f8af0693b3c30195bab33e9ec202ab99cdae8e,
  0x168e8cb203bea8c40282a19602afd38906279b92e71be197f60134cec0f7028dcfe932ea80558aa60be4ad8a07adf5b2108897a20201a4d70020c886d722e3af800233b2e5ef03a1a2aa0592e9cc0347858ba714f4eb8a18a1a1980212b4970104e0c708c6f837c78b0202fbe7b7012d9ecf0102,
  0xe6cb16a80101abbf0287dd880016b2b3bf16f386a013b998ba1bc2caa95deaa1029c8fb504b5bbbd058c950da6c086050fc5baf70dc894e806e0db0eb590d90a81e4f41a8fe4e02bebc7bb0bb698da06c6a491023ce48f00079ef715a9d61beac563d0980401f3bf0195b0e80192efc00672b0bf,
  0x18fd3b9e832ffb7ce08fde103b4e20b8da70aad028ed1f2299601a2de0416ef92870201c88f5ea1fa9103b8858202cad7fd6b85990b88e5d6158cfdd803f6e0bc028d9b60c1ad0998ab0218e75280880466a6ff018099c7980288ccb201a2b9ad01f395e8a1001cd9b3a70dfbe7d047aeea3fe3,
  0x1a9e8da5cb60002d4f0d70ab2ab02c1c8c10001a8b897002bfed70196f6d5e10cceb28501b789a101938e8323dd0601b8aab5e705a5c3fd1c8a93f17cbafe0103f8cdbf019994a1ab1ba381a40298f6a5a968cfa301cbaab2068ca1a8059bbab2039d10dbb4f90138a7ae9701b7a4d1019ffca3,
  0xa115a7e1d5039bf51983cab017f1e50802df9caf0793848e76ea9cc102a385e907d786f1001793d5df0303f3fdbf0504b70a939fa60902d98c9f020e89e0d72f899ae001e6adb1c305e5c80daefa05c08d05f3b8e101a9f7f2a468e5e02bc99bbe0da8e2c804ea8610ddf60903e9c2e7002bf4af,
  0x80a20603d9d8a7021196af8f67b3f7f01ad0f7f513d1e391089ba9ea0006a48aaf01019bfbd1a701bbfbc301a4e3e806f6ef940001bfe6a70dc0fe02cc8280050ec794a70407c735e8e50dcff30486bcc607a1d1aa069f80c00102a9c701b6ccf020e5e3f062abe5ce33f3eed91aea84a36682ab,
  0xdd0394e6b804e9bded0103b3aabf3cbbc80001f7f70301b689a88706d19ad90b93ed18cdc803ff878605bbe3b555ede7d9469693d815b996932eff8fb019b895f522e0dcb1030c8f8705c0ce0405f5f0bf68f8e804e5d48d0dabd4fb02a7dd01fb8bfa0486c0d10106ccf70495c68801cee8e116,
  0xe4bed37ef29e1fe6db090c9be28f1badbb0406e9ad8704e9f5c3639aedc0020386ee8f01c2a79bf90203fff71bc8c0921886b70a05c6bf149edd0711b5cf0102e2fbe70401bbc7020189fbdf1002f5fc9f012080f6ef03b0b9e00191b3afd90816d9970103e4ebc70d04aed0ef02fe89a019f8f3,
  0x1af9eeb3023fe88a97010695df12bdb502]
def q41 : List Nat := eval% seedRows 256 0 v41 []
def v42 : ℕ := glue [
  0xa001b6fec2248cdb7a84950d01fc870341fff741fffd0801eed9e70d9eb302bffd01018dbdd701adfbc30403fff70512948f970917bf24c0cca102e89ca601bdcc860bda89e4060585a6a70202fad8df05f0a6f9042ef8d74b91d00102f79f01bbeef03ed8887ecd0701c8a39f0202febaecb4cf,
  0xe8b70392f1fb02d3d3d02c8c004594accf32ee0017ead707bfff890ca0dfae08ed8ad404a1adca0ac0c10247f5df038582d664e7bd010385ae9f03c7bfb80004b2f1970bf7f9991097a2ce2cff8eb00189adab04c689a91bd8d4c33dc8d99c08cce924abb5020a91beef06fcd3dc23aa9e0398ea,
  0x872882b810cbc2b013e2893ed7a7d10009d3ffa70b01b890e705efa88b1492bddb0bbb8aa80002b1a3ff050195d1bf8f06e0e98001a2e39c0395c801b8d6943a8d9d0109f0b5af0297cc9601c1a9dd01e9e4ae8b058bfee004d5e99e01b6e8a1b905ffa60787b00b97a81fff8002f0d1f00102fb,
  0x9742d3c5a103d5b3d139b4e1b0010394ef007ce79f0139dec70d01dbece700018ff9ef2eeab00ae38b319c847680be01fdd9088b93b011dfd0e10cd4dbcc0222ac9dd7239fef8514cbe5bb03b48ae40301fde6a1af4a85e7b60018e70202f2cfcf1d95be119ece0a02c9faf70301ffff0042f0f7,
  0x89fad70a18dae1df01c1e6a20001be8dff07bb8b8501f3b9a9001ceda787018ae4d2e10986b5a5000a868b870301fc8706f9ddec020cfd80970401e5e9d7019d9ac40881b1d018bae30b0195c8970101fffbff021ae7b8e7080394efaf01fffe16dbb50302c6b7cf2783bb80000188b3d70038f5,
  0x11f0912ba6a1c8019df0b003049f086df8cf02bd91d26eedd6c83def8a01a3f0e4010690d3a70298f88c018fe3f50003e5a8bf06e188e612dffdd929c5950107e796af05019986d74fa0d208d4f921cde02886f3b9038288b10001b1f3f701a1c2b2b42997b5b02be5d7ae09a28cb6016e8f0103,
  0xcfd7000790e2ef050bbf080cfeb7c703eab8d30ad1989e02c4a183029dfe060dc8eed703a4f8e136ecc9a01ae5b6003dc9d0970ff480aa04bf8523edb101b4c4d527a787de0001b7a8f70404b4c1f704ecbcae04ece1b803a6ca001f90d5c70181ef985cc4b04cb9a405aecef902c1b5e061fc99,
  0x193a68f0415d9bf0902ea9cbf0041b5f087003cac8702c4ec830afcdf010fba80d74aeb869801b5adbc069f8b91238c829109f9a6be0381f38c0101c3dae701bf9aa00193f0bc020ba2adff0d82a7e502c6d2d0020293ceb28737b290a80017839f01eeb4ab6dfafc0134f5b70283a2800517ff,
  0x8cfe0fa081a412b6b1d906fef9c10f95af8c028ca6c51bf8b6e65afdcfe803b7a8b8028f8d8ecd01b2fba3c80014a6e4ff0bfca8c902b683c50003bdbf9704ae978006f3b5a0019f9cf084079cb4010fc7c1ff01039d82870e90a1f60accf8b00aa6f7c10f8fa4c90203b8a77eebd802b0948902,
  0x4bcd90129bfbf0195c5c534e7d48503c2]
def q42 : List Nat := eval% seedRows 256 0 v42 []
def v43 : ℕ := glue [
  0xfdf109cfb1e41ea19a88032d999701e5beac02a3f5fe0077fd9f1bfcf1de0623cef702e0b98c0446a0c701c2f1c1ec039c2c84a3030195fdcf039ab9d80244b78f001ee3a5df04fbc1bf9b21a6b7880baaf1a80fbcfc49dbc89806e9f2e475fd10d8e02ceda0d106d9e37b828a0303c58bfbe7bf,
  0x8abecd07dad402e0aea51fc9a9158085d402a1fba611fceaa028d39dd811aac3c802688cc0ff04f5a0e62f8cf9cb1f88f3039ed0a024d0ed26ccd4f54db9dcc17fffce0102b69ed701abd4b10207b4ff0cf6c303abcdab0a8edfa905d1de09a9a2e80107c8bf07a495a820a68808a9dde401d3e0,
  0xe8e33a8acae919d4de9c0bab880307cc870a7fc3ff03f79df8040b8192970310848701fbb3960103e08ccf2a9ff1ac00148bff01ebf3f80203cf9aaf0eace501e78601a4a695a409f78bdc0283a8cd01dec1eb01fca5d915f9bcab0301b0bfbf870598a8811a97e30a86dfb10efa80ce0ef2e007,
  0xe7818d0bccca951ba5e4fe04ff9ae80386958b03f180f401d8979cf9070ec6d70af8890073af0004908387030fbfff03e0bc84001f84870303b2f1870203e7f70903fff7f749d6c60001acb5df031285e48f01ae8da5ee1cc19ad30029bedcd71bf6a5f807cc939863d4baa30796afd2039d05e9,
  0xfeb1af028095a501f5acbc010488acaf01d2f7db850c9e80e403f4c0a40fadbb8c23cbfc82082685f8a70b03bf89870003f5948f2be685029a82be03f795de01cea4d801c8b0c39b0401f88587022fd083ff04f8a9e804dcff931fb4d2900602ece1c1af088ef3dc07a7dd021dc6eec71ea1e303,
  0xb301a080ad20efc1019dcba00582c09218a7c0d11083fde90487809a048eb2b94bec93d8030adbb3e70f9ee3b401048bc709d5968a18c0b2b903f9c0fa003ffeff7bf7bcf445b9aff03fd4affd0103f6c98776c997d801918b72b9eb0203e3c6ff0282cfea031a80d9970317fae703ebe9ae0003,
  0xd00786f7fd13d8833bf1f0c049c4ffc8060bb791b70301c9cf7491dfca5b97bd8d0032d7a59f02e9d9db2bc1d8be01829bd7b910e1cd910003f6f1d5ef6796dc0005eda0b70801a0cfcf0104f5dbb701fffd0b8884ad3ff6c8ae7be5b0038acdb602af8cb00fcab3f304dbf7e00aa6cb8802f192,
  0x3d1b59c01cf84c302b1d106e6c8b30321a2f7df08ce968004c5dc8001f5a6980002cbc70694d0be2b95c1ce22919463c6fdcc05e9858501b7e404a0bceb07b79dec02dca9d403aa92b43f89a36d83f4e608e8fca00ce1b4cc36e08cfe08c7e603b58880ba02d4d1a001d0dc93bb20f6ac0499cd,
  0x957b4af000380e701b888cd0604b49e870b029bbfef1485bd90014ed3e6f72ee9ccd11e82860035ffe703ca808c7bccf103c4d9cb7ffce13798e91fe1880101ac98cf04bcc9e935fec509bab10301ecf2ef01fde2c013d5f0db21e8b90004958fcf17bfce8d019ca2da23b60fd0a602cedcb3]
def q43 : List Nat := eval% seedRows 256 0 v43 []
def v44 : ℕ := glue [
  0x8f019a8d01948bc336cdec0036abc701fef2de0337e2a6df0106b3d9a70205e7b29f030481bc9f01a0c0e07a9af801d8abe4b83581908b0501edb4d716deb47690a501b9e7e4000fa4a701eeb2ee0125e8bc8f001fffff0003bcd3ef12e98429cdbc148bf408e3fdde021efcdf0304b5ccd9828f,
  0x8526bac7a218cab1e303ffc7f401acb321bcf1fb2081b813c79ab30ed4e1f40506a7c48f0801e2dff7023bb2dcef012af4d8a70077faedc73f9cc3e3020387fac701afefa60002c3bf1da0ce03fbf0962de8ebe306b3c8a02cfea9d1048effb302eae8c802e98ab39b0188f7950103b8c8b70a97,
  0xfd1dbec32699ebfe128dcff004bedc90000cf4a4e70015e283d702aae6d604dfeedd014f859bef679cbd820032bcf7ef33bbd49404aaf9d50704cc8702eeeba627ffd8027595a8973adfc0f90071a8f2df1bc4a5031da58f049bdbbe060996df26efd863afbb16f0c10303dede8746f5f3e90ec1,
  0x900185ebcf982ef6e7cc02f983da47b49307018fc2868f5ee2b2aa3caaae0003fb87970037f29702b1edfe03fff50108f5f70408a2dc876ed5aba30ff4dadc7ef79004faf6bd000bc9f0c7004dc88bff048ec48d41ad94c40282c2f95c9cec0103bfc3df0102f1fcaf0035a8fcdf259ecf8807d5,
  0xc6bb02eadea220dd86a417cffdb10393eb02abffee6abb90c8018be390bb000a87a3bf3ceff1018ae59402b9d9b002ed81c90234a4c3c702c89e890799c9d24cccf9f0388cfe0003a8eea7369f809607d6a9db65ccea8502feb8840314a6c73fe7f39b06d0dc81458fa53ac5fb88021fc3ef6282,
  0xd90302c8adc08f18e180049db4840393de9278812af098880324bfff0001c5dfa5cf01bbdd0005eef71fb8f44ac7d9962483e401e694e462cec401a5aad9029ebfa601eff2f3ad128dc0a403e8ff86c038e5c08004b29491019aca8ad84dc105f8dae807eec29801aebaef930eae8d06a1cb06a9,
  0xe2b9cb0002d5bf8eaf0171e2fad70afed405af80980205fff705ecacd80599a3de140ac0870505aef5ff02caa1d9f81fe30593fee853dc02dad5b99d7fb2d405b3f9f814f69be401da9a85805be6bcfb05b0e39ae430afd59a07d5a3950123aaa6bf014af4b1af02f89eeb41cbf2d40a84e608d4,
  0x2a8bcca9f05e0e1dd2bffa4b80b10c0870705afbfdf02a9d5fb032bffd70302dfffaf06b4ccab01f5c3919901e8f0813dd885f00b93ec07828ba90b9ae28007a2b8a00002bc94ff05b7c385000be590f70410ddf7b742faa79d1fde81d303c2dfece02efecc021ba38f0304e1d6ef0391c4c808,
  0x68bf08a0849217be0c8cf90bc7a8c2001fed80e702cbe8ebda4d81d302bbc1e5fb0891bb8b0deaf9b425c0938c00068bcdcf02a68bbe0016db8ba70283e69505dc87a937849fe80193f3c18508bc8ff90cd49eb5558ca902eb998b02d3a8c133cad6e802c2a8850154ac8fbf09cb9c019890bc00,
  0x1f2db974bf7e8b00dd5cbb017fbec88079e89a302c4c3ac09]
def q44 : List Nat := eval% seedRows 256 0 v44 []
def v45 : ℕ := glue [
  0xa36a4e70540fbc0df02addeeae8022dddcf1fe8c41cd482f43daeeba309b9cfee0104c0af04b0b8e0000bfdbf000ff482cf038095014bb9ef02d59fca8203d480ac788109c8c7900db1b516a7d607d4bbf30008cfb0d703cea18b2adec5a001b9add6f101dca4a0fc002da980df05d9d68ab0cc,
  0x4f3c5870001a1eeff118ff9b005e0ceeb0003f48cc701fcfdb9007ccaf705c0aaae3bc583e8007a88fbff41da8305aab08d07f7f09401fffe128c8ff9039edf0e0ca2cf0908a4e6e71ec1d2010193f2b98741cfde9405ea97fc0002fcb386e7040cbf0005c0f2ef08a6003ac0c2ff0607ffe7c7,
  0xbbdc8a1ee490980350b982ff08b8e4940194bbd002e594e803dbd84df8bb926d80fded108dcd0422bcbd9f0494bbe302170005fbffd702a3bf9d0a9b950501e0c0cf0705f3ecaf077dfc8f26adab9848fee8f55ea4990606a5fb8778e1e50502ab88ff16ff80b40caace43c1963c8f801aff9f00,
  0x40287feff02dfde0002bee894ff13b7c7028dd1ad7a81ee19ddc2ad19c3d4e50302f8aca48f4da3fcf300039b9f9705fcb3dc02f3a7b8e20786b8b00bcde2fe00018aa9f1cf159e958018a6d2c00bfa80ad0c8cfa11a69ab202fdf7dd01cfe9a00131e9ff0df68cf8001af88cc724c00890de01,
  0x34aeff02068d87ff0480878a0680f1d40883dfe17bc7b5dc0127b3ef05f1869004b5a906038ba3ef08f6fb22eefe01029bc1df02fcaee5000182d0b58764aa9c8308e0fccd31ac86a519f6ce50bd010d88f9871efbe103a0cd840181ace30926cfd08706e799e50de59d23a68ccc57fde80401af,
  0x5eaf8970003fff7f706039bff0235f3d3cf0402ddddf597076cebbf208e0963ff020bdf870103a5e48704938b030285aec701f7cac40101effca701a6e3ed0017bde2e7218688ba60fff211abbfd80185f1993f98a4dd4bcba0bc0d8ef51ffffdec7383aaae12969ac902f9f4c7990ce3e79007,
  0x598c0b602d0b3918c19d0b50006bed7f70013c0871ff9f2cc0206b48d870a9ee48a010cf1c3bf079df4068f97b803f2a9ab02a994ba020dd18abf50a795e00196e0ebbc2ed9f50150da8bdf22addffa0e809cb2109bfbd80a93fa8b0ce3808903cac1d80197abeb14ab94da12cec1061fffff04,
  0x7c0dc8f0837faf4b722d2de06a0bccd03de9ff103e793b901b3a4bd0bc0a2bc5990eac508b49a9c46cba39b0197c9ea850390f18122e39331de10c6efec0905f687029fcbdd07caec8b003a86d0af2ebbb40ba0a6c00192f7aa010692fdd71e8fa8cb2e87c8ab0e99acb40195d2fca006c4b6c1,
  0xa48703b0e8cb3985d99e010d99e706f3b0bb02be95b60506bbc4870102998da7040fbfc5c71aaaf2ab47befe1ab3fcd60481bfac03b781806d8ad8db6bd6f1aa2dbabbc4029a808001469287cf0ae783020299d087020986e8a70104b2f70496a59803ad80820ca9a101238f000feaecff23d602,
  0xf80858e0101d6e6bf3ac6fc0884e8e402de82b0b24bada19e04b3948101e4ec92b50684a1050af0d706c5d1a90486d1dd0201e9]
def q45 : List Nat := eval% seedRows 256 0 v45 []
def v46 : ℕ := glue [
  0x66a6cdb00997ca81028efd0225d1bdd70299a6c6f005e2f8b20027c6f706aad4806ab3f1d604c7fe02fbbcac0103e5f3ef08dfe9fc7caac7846b98eb030682a39f001f91e48701a4e8ae834697d6b90006d7f18f138dded5006bbadf02a5fcd302fff0c603c002a69dbb02f0efae06e4f1bb8fdd,
  0xdee002a3c3ad09bf99ca9401b5d3d2cc0c03d1ff349b949c0ad5d3eb08a2f4fb78bd83a43eee9bcb0cb1b9c207c0eea104abd4de02049fc3c70a87b9cc32daaff50791902999e5e00222a8a4ff03ae96b30192aee4dd019787808130a7a803f8bbcb1b9ef5a40583e8b5b2028898e9db0596caf8,
  0xcb8703b199b20201dffce7013ba6ff618a801b83d38c07139cf997021d8f050498f98f1e830aaef5ca40d9aa06c8f690039febf49211c0d9cd029de531a6a848f191e30733a6a70224bfff0405e083a77d8d0842c799bf00108488bf02fcf3e18804c3fdea02a60501d8e7039cf3fe02f7eda81c,
  0xe50607d5a8f70003dfc78702e09aeacc0307dcddbf6fded0f403f0f39d07a9daa20294e5a9cb7cc500088ff8a72e84e8d4010afcff9f04adee9206bbd1f828dbcfeb1c90e7e656fab2fa06d7d7b30196c801fac8d8a064beaef80384c69e66ecfa42c2ccf30a0eef9701a5aec3e401d8ec800e78,
  0xaacd02d8ecc00308b5e3e703e0fb0002d3f3fe8f4d8a9ee203afa7a00010afc08707c0b4a803288de0e7003bb6dfc701dec8c1c166fae1e00dade902209ec3bf0192c82fa5dfb201d9dee407c0dc8a268ff3001682a4a7030fdbf74da08406f4c48403e5f08d23bf9554e2908c03c784ee03bdb1,
  0xf7fb2abff5f307a09378b995fe0693ce0fb68623f4fbc10ae1f8986098c80df1f5960190959416d3b8920fb3b603fecebcce09019087031f87ff1de8841aadd90431c0870007fefdff02c282967fbd8603f087860507cfbba7002f9edf010196ff4fcaab0802c490df0105babbe7061eb9d8c778,
  0x1999caba1b9a9fe007c595c5023ac99f4dc8c508a991ba06df8e9a07f8bee502ffa0e907f9e4ea2ef78303a2a98ff803a184c215a4c4d110adf9dd09beb30eaae8a407c2cfa31adbc4e521a3c3a5041e80870356c2c4ff02a18a950e8083de03faccd9f004bfd7b00207b1c9af04c1e987e451b4,
  0xd99c49849307baec840ab9dd01a48186a20ecdabe20194ac15aafa881496aaa315b8bd0310dddf02b7beb010adbc01969e920307a1afbf30f9c5824eebd2060791f58f5783db0601a4e0f701f889b7e50192cbc68d24cb9402ebbfb6d50710d3c70193062ffaff0f9407cb9fec1ea8b503e4d882,
  0xb28c02edbac59a04c8bafb0297958dc602e9b8e09402a2f2a4b20005e3d7feaf07efbfda0b18dfd7092ba7af1581e30302ccb8df31bfae02dfffa904ffabda2fff860cbfd88605019087fadf0890dc9823d988980120fda0af10b7e20687ddf902b598a514b1893ae2a0a10be4e1a113e895e907,
  0x20f6bd0005ae9f9f3fc6e48646a6a6b503f3dca224e3]
def q46 : List Nat := eval% seedRows 256 0 v46 []
def v47 : ℕ := glue [
  0xffd2438bf30003f1ba8762ad821cbcb38a3bb1e2e00616e1969706cbc89b2b98a362d7a5a002a8ae840194f69d8a042fa0bf16c1dc002fee91ef40bf810e87bbca12888d11d7c5bd01f3adbbed020aa4f2c70917ba94cf61b59075e9cc9106e6bfc9ca0489fedd2ebdac2ed8e8e908c8b6c8938d,
  0x91fe8f0824ded0f7019c91b0f008f9c7803be91192f651e39ba0000bdeae9f04019187023caedf08a8b9f62ca1c458f69e50f2a47799e802cbee93000591bfe702019191f70146b5cf14acbf9455fdc426b781ee0108f29fcf15fcd827b4949e0bcac107d1898202a6fc8a039e489a03a5d5ba26,
  0x6aef5880502b797870a84a7e056aac20ce58d6ac4b9ee050184870226bdef1fee950f98f0ab0408c9aa9748a0e80ab297d80497cdd7a00105d58def0399988c0308fa9bb755a3cc0180e9db49cab3fa2e9ba90899c8891295b55aa8910008aec0a70008a2c4cf0746d7bf198fc510a8f6ae0701,
  0xe982fb0108828ebf034ded8f035baeff0407d290af065cc481ff19f8b0a202758fc087060895e4f70196c0a2d208d1c5e301a490ca8547b58402cd990102edfeaf0103f7f7ff07018eec8f028fb2830201b6a7970702cdd0ef01fffe07caaa63ffb6d511ced866d29698029383b0a403cf9fe9fb,
  0x9b0899cdc812e090de01afc0b1ba08dcd1fe07998b0140dee7029ca2d2c30007ffd2d740f3fcad021294a71b9de2fc01cab601c7cea29c0b1bc097042df1ef0236ca8f12adb60884aed20101ffff0796e50001adefc70498a4db32c9890191f2e3dc4da0afb808a5d99e0529cfb3c772bfa1ee1b,
  0xde0e99ad0207e6a709b1f3fe0547c7f3c70501b3b49dcf0007b1bbaf09c0fd0cc7fb06e3cad301afd1d01f8ec09d0199f7c7a079bac29009d39afb0b96ef0310b5d6df018e91cfeb044cd8acd72892a3e002d3848810fa9e1cb1e6aa0dfca3f40594eee340b884980a9f8eba02dcddeece14f9c6,
  0x3389d3cb13fdf7d26ccad00509d3f70006b7ff10a8aac50164fa8a9f0d90938d0417c4acd7018dd2e0d433b1afab020298aca08f2be3f3000182fc8730a08b8339b0e1db019dd8e5a00194dbc5ca01d1d69bd62783c0d00280b2dca801be81a4850716b6af08e3ed9212d9ea02018bd4ef0bd1d3,
  0xbaf48602c894b006a1c58355a0a4b301dea7e2ea60a5c10197958f9e5dc2e2108080a005acd0ad0188af86e215f8fda30391b6c603a1deb3923fb2f7d01ff5a59408d1bab9d20588f29fb4249bd9cc0dd991038fb2e10014fbdff716c3b99b24c3e5c939cc80a308c4adc2378aa9c202f4fdf6f4,
  0x9a883dfd8606a9a59b010fd7d79f0204a8b38ae70ecf90b14abaad50fff3980308fdbf01aeab05b594dea5029fb8832fb6dc94010ad0fbf774ede4c804b0c9f5010ec8bac0ef06b0def002c780e6d505c6bdeb0289ce8403e8930187ea9dc302d583c4cd02bb90e4cd0aac0031f5d700398eff05,
  0x5b1a78dcb1cd0c20fb1aee001e5f18cad41f7e20abe89d20aea84941ff7f43885b0000abda6d75ff4f409e0]
def q47 : List Nat := eval% seedRows 256 0 v47 []
def v48 : ℕ := glue [
  0xb7a2038d8b8ab106cae9f259d688c60ceff601a0f6bb6da589b40205aaacd70157d287048a8bd3dc41ffe29105a1eaeb25c4b5b40f8bb5d8029eb688040ed0f98707efa8cd09d9c3c806b2db9a085ab0cf0a9ccf8e018ba4a10308f5b718d5e505aff6ab020fc5970301be83b9970af1e2faac99,
  0xe0805694c686025af78f178184820cc3fffa0ff0b1e313abc59d040ba1f7000ba1a7ef049df7f12c93990524b0fabf06dae2ea0da4c48c05eba79d0003efc9f28701aad8f38804d99fefbe0bc1cec428dfa3ab45b28b9e7edbdd0bc4a8ac01afdecde90202e2f7fe9f66f9ecb801a3f2cc8b6af9,
  0x8e87bf02038f87080afee9c721d4fd030186bea78f05eef00c92eca404d0e0a2b3010c80eb8f28dabe0104fae0bf01a593f4e50205e5f0d704a7cfc403efe0b10405b1e2c712d2bde414b5808b0bcebff318acf7a30589a8c8890fa09dcb04e1e109cd99d60fd9d2fd3cc1d507a589958501e694,
  0xcf020ba3f4bf0009deb4d70ab3a58517e7bbb20762bfc73defe1001d81bf18a3a00ef48af501f398e1030b9290ef02ebcdfbac1f82b4a920fdbfe50103acaf030f9dbbdf09d1b50a019f95ff074dd9d7080af5bab703abd0eab405f8aaecd90603a7bf030afed7d7077f005dfdc7059281c4006f,
  0xeffca20683ffc32ffac8890caae0b33495b4a202d3c60dbab238b5a79a6bfdb7ae13eec7e4066ea491d701f0acd6fd1eef97d831ea93d202e088f30ab48cb401c7efb91187d706b7d8a50503ba918f05f9f9f602f1f4bd04b9ffb601029ffeff0d91d9ec4ed0df860192b5c1be3ee88888056386,
  0x4018ea6bc970001afd7bf0009c7a0f703048dcbe4df0bdfc6da6390b4ca0cf0fb25e4fc93011896f1c72b84b5bb05fcdbaea5079584b4ba0ccbbed36d93cc04ddb4f006c58af102b1aa80fd0cbedb8d24b988bd08fbee23e7859a20d2aeda0482e1d31090cd079c8ebb010ed6d7c70c89faed01,
  0x56489829f0d9496c901afe7c5ba01ccd483ad129fd1a40d91a7ec0402e8b2c0f7059bfbf4c11fa7b2ea219aed01fc8fffbb23f59507198a8f33d38966ae4ad6bd0ab4c2cb0307d0a6f703cdb604db8e8948ff8404ced9c5da12f5b0ca63ddca13ebefa525b0b70704de9ad701cc84f3029fc3ad,
  0x8e1f8b9ba002b6dd87e80001db97aadf03e5b3f40102a6d79f0adf8cb90fa1e0b10c8cbcf9071bebfa870057f9f58f0b4dacff12d7f7020882fe870804f9a48705c4c18a0502958fa7016ba9fabf01b6d88ef9000480c187970469928705bcf7a906cffeee03fff4dc01eee7b60ae38c08a0d98c,
  0x9cb701a481cbda0bd08fda14c7df0601c28bbf0bffd4d2069a9b9d02aba4d7e10cf385001299dfdf22f686e103bcb3c0c24890d58001cbf0ae8a0544cedf000ca0b3af3682c50106b2f4ff03cbfd0dbde0b50dcc94d30db1ccca0bd2bab301abcc9910adf8ac238d0041dbff0cbbce860188f3b1,
  0x10683fd8f548bdac5030c98ff02bbbeb0ab01a0b5a7f645d3c6eb138cdea327b398c305019bbb93af030be2eadf08b5a4d213fbeca30eb3d99e048395a0639bb9cd31f2afd212bebaa602deb4e5c0029ba1a4841286d48404e389f62fc9d2a36d9dd29220f4c18a108d820104e4]
def q48 : List Nat := eval% seedRows 256 0 v48 []
def v49 : ℕ := glue [
  0xa14bf28cac016dabbf02bb808104a3ee84659d86b805d2d5f6a227ebcfba0ad8a8f10aa1cfd226bbbfa41ae2e212ceb8fb06f6d10022fbef2cb28dc206c3efd58924e2edeb03c389d1810169e708d2f5d53dd0bf0303dcd2df01c6a4830183f0e5c20436e70325b8f70bb890ad040db184bfb88f,
  0xec8c01e3d4f30de788e1bb05adc4f1cd02f7e0d0fa1c9aeae154ddf5982893afea01c9be90bc0195cac2a308afc9ab03afcf980bfff0b904e2cac6029b8287f859f9fdb112b5ff8b01e98ee104a2be97f906fcf7b4d5019087afa301fbfccdb905f7cbdbd324e7a7058be4d3f506989c019bf98b,
  0x1c6acd8bc0205b687feff0e9ddbf10fadb30186e1e1a20302c9f188ef5997b205b5d08a0cd3d99b031dbcc709a58db42cbda7ab052bf71d9de325cce9c90982c7ca15c5ade4089e9795d124840476e2969f71aac00bd0d5930801f691bf01c9a9a6068b90c8c307b9d08333b20306c0b5af0488,
  0x1b5a0a8844cdbd1fa07f4f3cb5ecf90c208149cef12a4a49b2dc7b4eb07ffc2821c98a50782848306d3828403c2f901b28b868a0590acdab40ba998d62baceb8a042d929f01fdfff0920eeecabb1ecaad04b1fcadbc0307ade29f4cdea2c60fabdf9408a8e2a415caebf10175e6dcd71ebedeeb,
  0xd7d3870c2ec08713c7a9030199f7d70452c0870dd3bf8e3bff8c09ccdf057f0191bd8506ccc1960883fdf1027f8487118fbede000da2e28f0001edfcaf080fbf9f0335a1c9d70a8bea9305c6a2d6ec0f96f2c82ea88fb17b829ca4027afc8f0f86ef840e119bede74deda11f9399de04d8adb2bb,
  0x7a3ff870901a88deaef05d78c9b0ec7e207b0d7dd0506b2d790b70601b984a1c713f4defb0fa8a3e2050eaed2ff018d89e19212b3a48207e4c98c8b0503b98bd4cf00159effbf041ad1a6ff4981a98415d1d4a407ee98e413addac130c5dbfa15a4f9c30cedbcb46b96c48c0586f9c0d20301e8,
  0x171a7a4ff0302a0d7ff0610abff75839d17e58107108ba48f050695fbdbcf0301ffe1ccc70103d886d9bf1092cc0ff9c3d570d7b0d50efecfe60020b0b48f468b000ff8d79f05f6d0e91090ca0ff0d29c06e6cc99ab7be5ead815e6f7bb062baf011080b7bf22c59cfa0e1fffff0510bffdff05,
  0xd3f701b2a89515ffac0d8de710bfd6109095820ebfd905f1b3d214c782bc0217d6b8a7000287c2f6df19fddb9a7fe0ad990affffaa0101bce3a7cf4df7820f85b4880799aedc07d1ead202a0e1b8ca2fc5869205a1d58b05d0aa86010adeeaaf2a96e6dc0881befa55c2c90814f984c70058da8f,
  0xeb099feede01f5dc9a09b9e88d1de1c98d0103acaf0bdff1e10eb3eca003c2d7b5d302b4a9bcfa0db0899a9112f1c9e910dcfcb27786ae9b0005c6ddd6c710ecb5ca01fccddfd075b0c5f604ada1b599030191cffbff02ed8bf5f3079db6d6f9329b9382000fdac2b39710d5fed20384b20103ff,
  0x59838ac51490a2d017f381a50febe89b02f1ec81001aa7bbf707d28fcb01f5d2a303cef5e402e7890285e9b309eff0f51fa2fe62c2cc830387a3b8a807129ac3c74ecdc0bb0ff08ba303e6f4]
def q49 : List Nat := eval% seedRows 256 0 v49 []
def v50 : ℕ := glue [
  0xe9010cc9f9cf0115c292e714b2c48e070cb3e9ff00028fb8af0449f1e29704858799ac01e781e501049fa2ef030bcaa89710bfdb8a07049a9ba71baab5bc1287ab1291fcbd17ee82a234dcea9a01a8c1f5001fffff025e94d9ff16cbd1d922e4fb07fcefe202d89bd2030cd69ff711c7f6e388ac,
  0x1fd7e114dbdff90398ffab1293ada323df9e01d4e79cbc0711ebf6f745b0841fc292d90fc7de8b0ae3cac90120a3c4a77f8ea29902eeb6eebc0c98c9049bebcfaa09caf4e10301edccdf0205fe9ea701a697a90291ae9c0790caf92ce8b209fc9f8566ff850193dfa9c210c691ba08bcde01cfac,
  0xdacde05128dbde75bc09d0207a38bf70501bad1fce704c5d2a0098ff01bdf85eb19d1e6ed0001eee692df03a18ecbc11492dbe201dcacde8301fffbfd0705d5daf7000189acb70b8ab9ae05efe6a407edf4a201a2f3c101ccddb1b1149bbac017cbc50101abd5fa9705f0eac7cc0205d0b5c2ff,
  0xf27185bfe40c8fab37c084139cbdda099ffdda0199e4d90cb4019ff0d804acebc2a46880fe0f92e081198a9b019489b8ab25bcd9bb0efe9a8824c7bf8502dac791d00502b780971091f3fa0301f2b7d704add20990acac03c0f9cb815280d4f61de1ffa40293c10185f3c3d55f9cf39229d89c99,
  0xc7019f87869a11d7d6c119c486a105efacde0605e392a708c7cbbb01b4e7eb0601ceb4b1af07e3ccfa50e2b70107ccf39703effd930188d7c7b97ad885ea10fdde9b11b2f911facc854587ebd9448884bd44bb95cc0312cfa6c712eba39905b2b2c3d907fb0999ecca01f2e6c09159d597fa049d,
  0xb5fffa55d6aa88018ca998e13497aad5046890d0e70183819f911ec2c002acbaf3e219fae0a204f9d8eef505dbdec0a21cbbb8f1060dfee48f07fdfb0510908731d3b501a1f3d8d642b9b39a0892a97da1d4a401a79a9bc808b38db90cb8a213dfeceb038f96c618f8eda913b5fad2030399bfff,
  0x3978f9e478dd8c806dfc1e4048f93a6c9021182dae719f48303fe869bd301eaef828a0b858fc905a4fe8817cdad9329b5e2aa6ccfd9923fed95821dcba1a317be8b7586ecca06c5b499810232d98bef13ceef9901e1f2c2ac0413a3ffff0ad3fcfe23a5d0f80792e0b5b201a6a694249596f106,
  0xfd81a215cea3e801e9c6cad802b7ceb2ab05dbdecdca1a9bc7dcdb10c9d0880002d3b8a705f2d3b016b08baa01f38cdbaa0aa2dadde401a0aff60110c5c2df01b7b1afda1eaa8b13f793f30599b0a8b36bd989b1028fe6abc31a8ad5fa02bdc13cdad90ba3b1b005c6cebb19a9aa8fc90a92ada1,
  0xa111ecb3d208e7ffea0d97d1fd8b168adaa901d6899fbb1d8afced01dbe1c60ae1ecf5e310d28203cbfefb8e2994da0201de80870315a7fabf07f286c303fefc22bff58103cac2c211b2c4a60c9a99099c84b396018dc1c4fe018ef50e8af514cfebb129d68557d0d7f10aabcd96894091c1e009,
  0x1be85c19b01c9f8c3a60173d8870197b9ed0314dfe8af002bfed70542818f010aa7feff01a3fcf275e7c7f2079df6e980018edc93b00bf4850668b7c78701e690bc011efcdff701e3fc912ff790bd062d82d70181f58a05e6c31fae9de624b393b541abaaba028efbe2]
def q50 : List Nat := eval% seedRows 256 0 v50 []
def v51 : ℕ := glue [
  0xf916adaebc71cbf40985f898ca01819ac0a107bca1c1019dc484a208aeb9a7a27db5c5178cc9fa46cd82900c8cd8e30188ecf7902fbcc00293cf8c79ebafc20984adc40da8b4eb01e4e8d6f90bddf0e306d4d5b49b01cbb6c9820cb580d83fe9858b0c9d96e967abf4a211a2e6c21695af90c989,
  0xa001a78ff00497bf0022eeaa9f0bceecf341b48b01beae01abf4d4860e9ab0ddc01497c80165b8cf029db7bcc008f4e6c316d8ea9203108ec4b72cf5b5a2004983f712d280b23ef29afd23b1fda9058b8f832086d1eb1fdeb1952ea1f8a801affea429ea87198bad8a45f3a7930db1e0c21adfc3,
  0xcf1bb4dd0926c1bf0195bec50415e482970101bbfcbf0bdffd8b01dba894b80817bbefff0008f0b2e70602edcd9f093cd7e8d701dcf896d6129ebceb0791a3cfc91884a8fe01e6fa94ca1881d48b0007ea839f38ebeed40296f9ed8809bdde8111d09da017aca7a3409fc9c415d197e80b94b8d1,
  0xb3e4a0b40302a583cccf7db898990101afebf7000ff3f702c0a09a001685c1f70294a78143e698900131a7a701adfbda32f389dd01eced888d17bfeaab0003e8b0afff15cda31fd99eee609ff4a3052faf1ef2a9e17ec1d50216b5f58f0401ffff00028cdeff0004b0dba58f0e95b0bdc3051ffe,
  0xefec0390b1b402d1aa8a14aa8dcb20f9f0a612adeef96be3d0cb0181c280a9019585989e01c6a2d9fa1fac9e80389a88a801d7a4b4d920e5f2e00485d6a78b15ea9fe433ccf7da010197ffef04fbc2a004abaec001fcc2990982d8d30203bff1b706ebc2890507eec18f0a01a5faef051a809701,
  0xe6c907c1a7a6aa6ec3d5e90ebad3010199e6feb72f9e9c9e2ef8b13a80ba60be948301efa2a30ccc8ece8a30caec18f4fd810dfaeddfa30015b596bf0290d0e530e3c190050393bf049fd7d207118490a70387ee8b04a6c7a993019dfef99301afc08116b6a890529880a31eb1c6e350b1e802b6,
  0x9503cbcf90078cdc80fe5bb7e1d84086d88903bbd2b1ba0cbab5c38102a6aedc14c9cd893db1dcfa03f4b692a50215cde5e7014ba2ff0103f0dad7050ceabea707fea3ed020594cf9fb7048cb69bf81687a2930ed687dc27f4d6f906019eaee4a7018b9fd8e50ab5ace90231dfff0ab89af103a1,
  0xa07ff8f8de7888830240fdd2ff1de2d6e917eee0e117ded98501fa8a8920ddaa9a018ba9aa0002e4ec9f07b5bfa2e12a9593a903b3bad8fc35dee7ec6ad4a8b92b93c1d82b86dcf94191b0f00521e2a71aa59bdc040dff81f70001d5d392c733c9f0b00ac8e9bdb2040181870715c78eff04a4a1,
  0xba04dcefee0be5dce2098d8cdc012ab18e971a94f8fa6aa49801ecbbd8931abef08d07ace58a018fc2bb039fb3eec80002aceafaf7011ab5c2ef05909ad0b24fc0b88901ceb3d5fa0393fa87e80ab7b5980dc9b2ad0cab87f317c6930702c6b4d0b702909be38807e387ab8a02d2d5ff9356b5b4,
  0x101f0ee96e75cacf1011b8ac9b70d899fe902b5f5f6c046b4fe0eb6a18903f6b097c90d85ab37ac940c85feab02a2cef1981a9af3d801eeb59daa23a002bbd1bbcd15e9e4c40007eef7059cccd84fd3d30ce4cf]
def q51 : List Nat := eval% seedRows 256 0 v51 []
def v52 : ℕ := glue [
  0xa3a8b87bbdc8a101cdc8d5920182e8e1d901bff8de01d0cb83c202dff8cdc3098feff4bc07f7d6018ca9fd0299d0800ac48a8a01d3c9dd1286c1eb01998aa2cd25b6d324cacb18ade6e30aa4da931bc8c3a834e5f509ddb10ae9bad7f509eee5fcfd02c38415dfc08d0103a782a71ae6cab1fbbe,
  0x9a886589d4b90192e2b5d00106b1bfc8ff1cd9aca307c9cfe12c9bfb831ff18afe0ac7e0a906f486bd0001b9ddfed70980f6f203dcf3d0e527f9d29907c9dc8d9101ccb2e07a95b7980196d988020db9f887ff02de9380c00191ee900bb2b10199aeeb000da0c896df55f3ab8101a5e1b9fa0aef,
  0x29b9e98b0201cfb1f7010db780deaf2988aae302a5ccdea37ffce5509d831cb6c1e23bff8e0d8a809c010183dfff0b18dfb5e70ea485b1b10a06eea707b3adde06e5ea8b02a8a9f908fdd0a502dbb7f0f619bdd8efe106e7abbfb002d9b6a7e004b5a3f301c6aaf7eb02d5e2a8f101e599a7b060,
  0xfeff0bc584fcd801c1f3acaa0012b7b4ff0bdcc8dc1694ef6dbfd6cb0cdc96c3ba0425e9bf011d89c3ff1c87ce0001b9e5d1872afc93fc02a8cca58a02f9fddfbb0b9cafaa813cd4997e91e907a8b1da8a0007b4ff10e4a6ea04cd81fa0295aaa2059dd3a50fa4a36ce2a99b1cb48aa83fecb2a0,
  0xc40bf1a9dead0692c20189cca4f901b6a28c8a01fedaab3ce3e4db1fd1c502d3c48c78851e8ce082096de0c89709a891b89403fccddff902f1bca936dbc801c39af801c99192f10a049a9757a5f524fabf0a09a08d8f14cab0fc01b18494000decfbf7529c819401bcfafe37b1842dc3aa8d003f,
  0x9c693e6ee6ae59e8a209392ee31c2f3a301be8ac1dc59abe0000de0a6bbd702cce9850739efff04189fde8706a89ff819eeaf77fe933c81f30401ff870101f2bb870c95c58373fea210a581f236d6f501a3d6de5ca9991cb482ec01aef59a0341878f1cff8679f9860ca7c88514edb9de0bb4e9,
  0x970921feff0c7e8087005ffd87000fdfff8f01dbf2bb0202af8080ff1c88cde20a06efe29f09d78c8b000ad3f5ff04e2b6a441ff8fdb0ca3828791011dd9858f0301fdfc87000386e2b3cf048ffc880c949c9901f9b7940c818be411e6edf95890aa029a97c7b401facbd51cd9dbf80fcda0e491,
  0x3bcbfc10e4b2a14c9bc9b401e2b8d4a010afdba08807aff8a0820c308ec0af0ef6b1019401998fac9901e6c5f33590d6e4031ffffeff01dfd2e323c2a8e21c9dcfd11ec0d1a5000bbdf2bf0504b787f71c9abae90192d3f40d96a797c301ced48588018a95a598076592cfdf0c57fff7081dc080,
  0xbca5b50715d4870b95ffdc0001fbf98f09d9c2f40aafab860195fcf019f7f7c42bfed2199dd884051ebbd0f704c0c6fcea0aafabc201a5e9d08979bed4aa20ae8cac028695a48a4eda868a01c1ce860045bddf21a693a101d5864defc9b20490f0dbe80169c58ccf05e9e8ad4e83a68a21a4aa92,
  0xca4816a9afba101d4c3a191030b8ddad6b711aaa2d918f8c1db09899bc149b0c1830381a8bcf801dde1bbfe0399b6cafa39e4aa1180a7d26bc8945acbf8e007c087d8e214cabdb5c326bd92f307dbe3aac917e3a8fcc90b]
def q52 : List Nat := eval% seedRows 256 0 v52 []
def v53 : ℕ := glue [
  0x1be2f90812f2aca703a685a19311a2828603dfdff905dec5a805e1fca301cd9af20df282c903adeb87f004b9dabafa45f0d80201a5d8ef2bfddb1ffffd229397f20201a9bf8dcf1af4a19a04a9f0e102f1c9860f8b98bb4ec2a6f5029096d313cee9ee08b4cbf9c81ea5c0839a0022a68edbf58f,
  0xba020291dca703a2e088010294b3ff0121aa858f0211c7fe9f098cafc8dc0103ebcbe707f2b49a168dd9d309cfebc104bef6e20ceb8d0003da85bf1db1bff17382eb0210e4eaf723ff948420d2b3aa019dbdcd8c209ca19e01cccec101979f91c52393a6c20aecdc8046c8f00cf2b6c00388ad85,
  0x9d84ea61fdcb2ee9bf0202d0a7b087017fffff1fadcb0024e6ddff001099ef8702fea2f7d205fce4fea908bab0919115c6e48515a3b384040cc9e58f23b4ac02aa98cb0106e98713ced1e10bb6c8b1029bbba7f622e5c8bc15ffab1c829bb2528ef228e8928c00448f054599df01dfcccd1ced9d,
  0xdde38f040698dae73ea404129fbd9f0003e780b3df03d49997c60aacaaf6d0029de603b5a7a8010c8080870202aae0ef020fd6f79f03f38fa224d4e302b8a5956f80cf0dd7e2ce03adefd5b121d8e3b913e583990a839cebc90ac9b48fd10583fefc8b19eed9b10cd595060ed5cdaf2397ddcc5a,
  0x5595a4b22fc7a69414c8830203a3efdaa707b0cbc401ccdaa7e401f096afc032ee5defccf4030bd8d99da700288c95df02c58f869103d39caea204f3c4d20ba48b9d9546dfe09106a0e8b1d5169cecfd108f91b137849e08d397aad81b84cac80fc5f2c004918caaaa076dc0870301fffdd7041d,
  0x2278fa8af04b68cc08502c1b38fd92eb18ce202d1ebddf20039d7c7218ed9fa368e8ae91a8197ca03accd9dab04d9d4e0930001eed7ef0ceabea301ad99da1da7e3980218dba0cf19c5a9c00070ef97032584bccf77cdc5058ba192bc01a9fdc6a80393df8ea91093ebbb0390f5e8e6338597a0,
  0xce952c80b1a90285e5a4e206faeab1e00182a293c8028b94ed851eb7dd05adfdbdf0029c86b3a80ee3e988001d99b5ff01bff7e203deac88c20284f8c104ffdea880000acadaec870106e1dc8f0c0481a2d5d70495a983aa1db5da800195dbcb9201e2ba96a901bbe19b8411f9d7010bbfe493e7,
  0xbff1ab04f4caf3b833c682b830aface002bdecbbcb26bdaff301e6b4838203e4d1e90985ecbb14e8c39012a6b0980d80fbd1fa038e95c492029fb48c228c83f7cc2389a99001b78cd6b21897eca90885b786ea6f9ac8d80dcff2b804f8fdcd89049dd8c08c01bca9f1a420bbcff008dee89c07d6,
  0xe0f30ee8cecc12a2e1ecf40298bb8e922befa4c115d4d8adf634f4a9d201f9cf80798cc7b316fddeb21ba0aeec9123bcdee1c201e49f94ea089acfe9a108d79ca1289998a9019bd8d918d994ebca01dafcd1041597e89f0024efefe717d7b8f802bbeadfea00029ae3ef45e3de0227eeaadf06bb,
  0x5c9efd63ad2d3a613a194990ab499d875f842e0b0f803fc2bbe96835e96f7f10489ca48f2fea404d4dcc0d230f7a4d801a7b7fcbb1da1faaad115b5a29c8a05b587f507b6b9ab01e8da36e10590a3ca07988bb1db2ebad5b60fe9b6941dbbc998519b83a93df4fe01c1d6d204e8]
def q53 : List Nat := eval% seedRows 256 0 v53 []
def v54 : ℕ := glue [
  0xe09cf42efb9d8102e5d7c2c20186a0e3c83d929ab001dfb7f18a118ca2adf801fd83a91bd8fc9001e0f9b2b901e6b0a2d80001bbda91870063f7aa8703d081e3ec0116faae9f0e92a183ca03db80ccf91bafd0148eceafd101e7e002fbbac7a846a78de00316c1bcf71498daeca52bd6c8c2adda,
  0xa0a904f5dacdd82ce280fc0ff3a6dc01a2fab2b315b0aaf38169e4ecba3cc3b9fc1fb880b9ca0634bfde8760e5d12db0c3f00004bdccd09f10a284ba0002f8feef5de28a912ef7c68537a3fe9c5889cae0015ae5974ef997a10841ac839f01c1cf865cb6f5a607c3f33df6a0a602bfd79cd10ff3,
  0x8a12eeb4890db18bf820ddf98c0192bcd4b0023ffff7df04d7e8052cbc9f9f0281fbf62591ab888b022ce5fac7019e80b803cf84858c01b0c9db063191cc87020fcc9f870002a6e2bf2ca1a5cc178e84de0003c594a1870ef4b7e4e2038295a903f8fded9d038bd795013faaa19f2bd48cda01b8,
  0x87e8001dcc858f083effef8f4cd6e5fe2ff0e31d8ee18112c0a40ce0888b082080ffff0517ff808706f8a080890402dfebdf1f94a33198dff901cbd8e09502ff83f651b8e2b06ec3dba01dd6ce840626fcafe702c0d20b869f801fd28003f0848c880005cbbfe7cf47a7f0a001ed9bdb932cc194,
  0x8abbaa0383b0d9e807a88a940199ce89816dacd789019af1caa817c49bb0f803e69296c10349c484ff17f78ea1a90188e59bd80aa9d3ea27d6ecc306a0d1b209f7a2f2c6019295beb901d6f1f7902995a6a94af1a9d802f083c6910be5bcb3fa019fb9a3e805a0eff29969ad9e837ff0d001b0ac,
  0x94c22b8393b8a91488c3ad69d3f9c008a89c86f129bffaea1bf2c7ee022a8f0213be9ed701e48cf212a18ecab506ce8bbb18b4a4a201c18e9644e89bfb62e4eb02bbbebb021efef8e70113cd9c870003bda0a5e701b3d7f1f079d8b01a93b928f6e0811ca7b7d802ddcc841094bbc5b24ebbd033,
  0x89c8e5f302aef38bd0019f91abca12c2ed02019ac0870201fffcdf3ed7bb1dcfdb8e031589a1871ac8bab103b789ba0302e591a3874ab79d990101b59edec746fcb7a013e192dc891abc92a2139cfa1a86ada20dd191e007fdf08511c89ffd000fdfd0e701018eeabcef6ac9e103c5dea7f83afc,
  0xfff8f2059f9cfb1dd0eea004bc8585ba09d18d94b305ccffd001b3d18ba2028580f916dab3d80023fac3f704e3b8b9ca04afd8acda2ab3ffc32ee9bdc80221c1c73692a38a09c6c6c2f311aedaa8e208d7e3b2ea2bc2a6c002bff6a30188c9ba880587b28bba09c3e4abf004b3d1968224ccb304,
  0x80004bc48f7ffee837fad0ae1a99a784810f93dd868303add82efccfb037a3d78a048fe9a5f21a89a4a23883b8de02b2c6fcc90283ffecd144ec94ca06e4c9fdd905c2fe96900492bffebd05a2f9a8c90639c48c97030d8da2cf1ea580993fa0d098015ceda0870503becac8a7029696e69904e5,
  0xb80ab2b101e8d8eed016a3ee8f88038af7828001edabc99a01add5f8e44594808803a2f8830011c19f129ffbb90aa4a7b0108788840509a6839f2b8ac7820892c0b5ea000bbbe5bfdf3faf83648cf6e50698d2a9c81d890ed9f3000280df02a4c6e0c901bc8a6b88e007caecc130b1e7d944b7e5,
  0x1e6b2c2]
def q54 : List Nat := eval% seedRows 256 0 v54 []
def v55 : ℕ := glue [
  0x929e9015f298f805c086c117da9dd902a1d48919909bf80c05dcfaeccf32dbb5acc9138191e2e10c88bfb0b80131dd98c742bf809b41acf9ab0ac7dae9d805dadcf4c021abeb0206afa6e4c7158fe190ca25f1d707af8cdb058798c201c0e2f4991698a7a503abd5c920af8dff8237d5a698caca,
  0x93fed68801a3f990da0571b5ff03c9b3d0c901c3c991e201d8d180f917a2ddf39606bf8aabf820dbc4b203faefeef00abffed2e427c8ce812cce9df603c2aaa6a106b0c9811bc09df29803b4d9c503a091f88d01a6f0d791028fe2f00555eab6cf03f680d403ec9fc982012484c73bc9e4a418a8,
  0x8c8aa9ed02399bb5ef2399bdd149f4bca033ffc8eb0384fffc3c87b890023eedc78713d1f2ddf01389ca9105cffc80903effcfb80298a4bbe803b5dcd5d1017ff5ef01bf92829401028f0520fddcd7007c98a71dbf818021b0aafb059f96dd910303e888ff1d95bd810389b68202169bf985ff19,
  0xbadb01b8d48abe17a9c7a39b06b6f9a8b0040184870076fc870639fff7428081000883bf8f0132bec28705b5f8e125cdcd43f29f1a8883b6018ffcd324e4f2a21f8486063eac868709f99d1efefe01a6aaa407fe878e11a1d8fe2393f3eb33b4e31cc8c4fc0201e792888f15b89de1019dec9b1a,
  0x858705dde49f0802fbf99f0404f289c9d72df5b89b0217e0b6df44a0d1e20183e3eb199efc9fe90501bebc8f0403ff0341fdb4970103ff218af701fc8506eefe9df204bbb0912487ded69907a7f0d8d906bbcaab890688a08201baadd3eb038dccc8882580e49b098ea720a50202cc988f8f07c6,
  0xfc9f35f79d0603a4c7bf5e8d9b9b03c9e2cbee2ff7e9ddd30188ed3cdbeeaa47fef11fd085b301abbee8f302bdc8a0f142c989b8018cf8efbb02d1a7ab04d594a6389c8d9b1fdfe8db1a8fb2d5d605b1d1a4f8028996cbb5028e01dd978d073ffcf7033fff970201f70611f9ef0b4e809f011ca4,
  0xbfdaaa0193e1fca85ed8a9a30507dd85c497020187e2d70203a3a3e2b701c59b8fbb1ad9e6ea0fdfba990bffffd5020187cbff05e2bdaefd3eac8405ffffed3a92a8a203c8a1e13cb0a1c908fbf1f0e8368fe70101c4c087010297a08dd766dfdcb340b7d4f001d1cd99329af81e8095a3070186,
  0x9cf3b115fde1c0000eb98ebdf740c299a9821a82d2c22892b88119eeff9692019ea8d220a5aae213bdd7b111a4afb807c6dbbfea44ffe7b813dea3ba309ebb529e92f317dbdd08d4b0848a1096cfddc175c38511e1a2bedb10cad49bf016a8a8eecb30a4a2afa815febf822afc93e108beb9b20d,
  0x1adf8ffa02ffeef0911183c6027bcdbf03bc978ec815e993d816b3cce80ac2a08605018704038fa4c7229a87e918cde186018e86939004cce3d6ce74ebdafb0cce86ca0d97b4b00321d3929711d0e5d6068ca7a0ab46cb8d8c22fcc808f391f4ee02f8bbd40102c59f0380a4fee25d91c9e001a5,
  0x8eb1be05048ccde8c71dcbacba91080496bfd729bffaec16d8aec801fffafb2aa2df8104d0f8979b46fda9a33ecaf5e33b8fe5f10cdeb5c00001d3f8d702c0a2e844edc7fd168892021382e3ffef0401bff70393d8be7bcceb06c6aec63bd0f0e319cbbbe03b9ba4850b94a0a9159a8c41fde1d0,
  0x4d7e7d7ad0301d68fd746a19c8c0f9ab701e1]
def q55 : List Nat := eval% seedRows 256 0 v55 []
def v56 : ℕ := glue [
  0x1a284a4a3148ab10f41daf8bf0102ff9ae70302a3ff0004a5c4a708018ffde76691a103dbba9c001fd388970904c7b4cf3bb8efb50105ab908ff70cc5e49c01bd9ac0a107c7b9bed914d695aba8010cd5c2bf0514bfebdf0203ce83cf249c85a841989fe03afab8acd81cc3b39d47bebdd98e99,
  0x10cfaa2a68705b28f9db803fe2ecf8ac0669596c30708a8d0b8ef08b7fe8bf964acbcc90591a5e7ce4ab2f4b871af899c1ccedeffc001bcc18007b8ffb59d31fc8f9a11b3ceb5fd40cffdb8048bfb81ee01d6a2bcd40cbcfdfdf10801a09a88df118dde87bb04a3909094029ce99ea0608aa1e9,
  0xe2990cd9c2b8c0168be7f01bbccf9817cfb1a606a9fc91d0028b82a3fa1bc8d4a90cf8c707b29dd58209b5b4d3810dfbe99add06d7ae8dcc17afb2af8002d8908b03c8a7865ec9fabe05bae0ae4694bfb903b7fbd106c2ec98d009988d98a31bafb88326cfe4820163ade3d77ed380a00194b4e1,
  0xa88db01ab8a4a38104b08a8904f2adc0ba3edcdedeb00ae091bb983ec9ea0ff8badfb205d3870517ccda9d8f01fbcbdcac0ae1a0ffa00fcd91049cbde68216a880b199018b82ece44deaa1f803b1f8812ccee4821ceed9853afce106d0bebbeb4d99a2b361d5a4cb09958f91c007a491f8926fdf,
  0xa9cdfaf21ef9e6f27dc5ced608c0e785a905b4adc5e91bf384e1f049c3efc5e24d8b92d10685fa808204e3adcee309cbc784f32fcbd09101c1f9f21f95fcdd09bbdbfce127f48e849801f1f7a402c2adc245f6ba960788a39111c6bfa7e90c8ffa83c132e8db90159e6cd1f48a05a5c2e9ba03f6,
  0xbf01b0828170e1c1e90384cf9b02c58acc2b83face9c09b69be20eb0b7bab005a9ffad04a0c08101f9f3c89902bbf8980250b88f5793ba03b0be9406f8ade0001bedb7cf2d8881840101ffff53fedc02baeff207fabae103efe78024b284d0992b9881b231a4afa0c101f3c681b40182b7d6f807,
  0xf0e2d205e1c3eaf804ffffaed008e79bc4f21ea4ffa3d804ca85c8c0428ee907e08d80ba0153c48087000185fbef03cbf8ed02ca808423e08fb5017ffc870501affbef0b24969fd1ff48ee9ab9059a93e4c00180beb7a80857988c870b2bd3f3ff039a8dcab344e0c7ef900345d4e2cf0009f69e,
  0x3b7ecc89605fecfd08b011c8be7cf029ec49ec135dec9d002fafb0001c5cc9cff0185d09ec15afcf88901c494c2f805c8848179ad8cc1063cede1ff05c4f99458aa8ad20bdc88884f88c5bc2185f3a05af09cfd4dd8b11cda98c5920fa6f0c6821df4e4dfb00be293be9078b9c25ba8dbb123e8,
  0x9f04d5fcbb022fdbf0bf06f2e0e4f4015891acc70127ecf0af0701bbdf57ffd4a401a1e7a3d60691cac09430c4defe2aabfa9a1d95adf5a004a9dfb101b98a18e4c108d099d3d4229c9dd26084d2cb2a9da88909d8d4e3da52e093952deb89f3a80196e5aac80388d38529e5c88fc916b6a2d5c9,
  0x603fff7f749c3c1db0295f3f5ab01f987f30407fd80bf54fac7e22cacfbca07b0c3c7b90001befa8f5fc5fe0b9f84838a0004e4f2a7f75ec6cd801be2fe9304bbb88b1ffc81598691f104b9b49003a3a1b8a308ed91ca55bcd9850311e7899dc738b693fdd3007a8bff03b48893051f0758edf9,
  0x3a2fec1845aca848a]
def q56 : List Nat := eval% seedRows 256 0 v56 []
def v57 : ℕ := glue [
  0xb55df1c5d3010183e5c1a7039bdcb7f20fecb192b809c4b4bab812bcd5f3b0059fffee13f2c7a945f3b5e91ebb8491050680aeff0e9ec99a0da681da7a80963e9e838a6f91c50002dff8ff21ffb7fd050ac3d18704e89ed6cb09ced5c109849193cb0219c3bf07fcf482528c88815fdebfbc8288,
  0xe80cedeea80304bdfb84c704b6d3c4d10a9a92a95796b8ea20daa2c0a90202a989ff61a9b1e01990f905a3fee1910747c6debf0bfcf7e022cdc7a80bffc7fb02a1cad8830499eab4e021f4c5daec46a8f9afd902a9c3a1bd5fe6dc0bdf98bb041a92feacff0bb8babb2ddbc08844fc8f9117d0ef,
  0xbffb9c73cee99d00effe18902cdd09bb00cdfc501d593c1068587b88008db9dd79009ee8fbcd81da0d6a0b2289fadc2f05df7bda5019f9bc5ed04a5888bca0c9cd6b2ba0264e1ef548ace80048cd0e905f5ffac08cfb4db29c9df9326ca8ee902eae6f3268e8093c201c8a0cb66ff80e962a98e,
  0xf211e6c39ff0138ec3f8c80383acafcd0381a0e2f220ad8ca50401cbfcef03ccbb930234ddb88739c9ec8c18c8ff0006a792bb8f0368f7a7ff45c2a18a5cfcaae80101f292e59707f1a9d7bd10aec1e18b35ec8eac0eeb8bccba21d2dfab0704dee1c719aebc85020694dc871ce4830af1ecea01,
  0xab4aa839011eeafb8980104bbb0f70283f9c8f14690f282018b8897c206bbefcce30ec5f6e80da392cf8013f6e1c0f803a5f293b920a4c4e2cd0ce3eec080619ac08520d0ed0502f7f68da722cbccfd44a4af910183f292a867fae08c0134fdabc76df8bfb106b6a6de8401d9ec96ba01e7aaed,
  0xf0fffccc0051b4ff8700029dff13ccc3f4f2128eb4afd42ab3fd08a9e2ae8214ddcb0bdbdea5238889e001e9cfebe123dedce217ebbc804ef888b905ea93028b87e3b80201d2a08f06fbabebb101dadcb039e590b0021f80c2af04aaa3e801d3fff5f92eeff4f8079ce5028adc91a10a8bb295d1,
  0x32e6d0a211eb9eb2e044b78903edf6dd812188eab09029e593a92f9ce2c914acf4a903a2dd95ac32e7d7a16692baa92990890198b388aa68bfcdc12bfff836928b8ee41dad85a9f80becae9208a3e6c6a90302acdbc701159f5bc38f8033feb3e502be9efe0234b9b1ef26f5dbe1010e829fc704,
  0x178c8bf00fe88b1b91b4a1108de02d84cf820aebf890ac01b0d8f888018c8f9ebeb10fcab6f6c80a8dc081e111e2edd82be7e9e3068ae9c6ed0daeb3c0dd0c83dae5a837a6cec0d013eebcf950ccb79278bee0d7b809cacf03ccd985f104bcb89e812f98849091098988beba2af48cf936edd594,
  0xd790d10d88cebe8068accb9904d3d7e81da59def827dddecbb03aa9acfd104f6eff876d9aae901b4a086c038f1db82dd01ede6099fc5ddf4003e839cb701e7dde264d3d71c97aaa50001e8d4ef0e83a6c27b0182b184d80799c0f8880ce7eaf96de5c88930d1d4d1e2778d0ced849d01429ce38f,
  0x3b69b96800a8681e4b01b8fee9ed80b9ad9bcc002edd1a90b9ca5dcf90384b7b002b5efd5051a8997df019588b0fe02d0ebc08a3cfea4f80383f8c8039db2cd37bd8ebe3bad91d83c9aaa930ad0f9ef807695e4a438ccac852bd19886ba01ade0f6e031ff9db6c2020af79df709b8d0faed32ce,
  0x12fa9c0a6c704a4f5ded604c88af86fb28f03aed090e30203ff0207f7e0a778fdf891]
def q57 : List Nat := eval% seedRows 256 0 v57 []
def v58 : ℕ := glue [
  0x940af3f8d0b801b0898db90aeeb8e1dc59e7a595e101afe8bee90305deceb89706fa89fda83fbbb88aa90304e3bfdf0207a0edd76ffd8ab101a8809c06adfbca349486d60287f9ea51faea890170ad91870202cc858712ecc104e9d3fb0ebeb17b80928403b4a2ae8301b9e9db827bee9ea4ba9a,
  0xafabe9d7118899a79308b4ab8810f99ad1881dc6daffe304bd9b01b9c1c39b0484db06c6979dc6018cf886d501eafceea8028a9cd402b0bff2c13b9dd6d0b40390d708b2df8581030180848f050481efff7e89e6033fa3edbf0909d5c6d0a73fe0d6f516d5d2d902cbda9ed832c182fcb045b9f0,
  0x9ab1e4e82aeebfd92bf7c1b966f986ec1bc1c2f805d1eeb90201a18d96d7027fe698970219d7ef16bae5da9004bcf8f6a02881a89008bbbac37c89838806dbd7b9d918ffaed7b205f5b9e59d43c29bf50201c5f98f0006898fa717e2d524e7ba01bbf1dbe501dcfbc30507848da7ef2bf3850020,
  0x90fba10d90e4e202f8b5baf922ebecc8e902a2becc0179f6f9df0185aabe997a8bcde5e0018796d8028eadb142b1c2f133a38ebeca06fef5958579f6fbc907b1d98e8503e4f0bc9e0ff5dfab8813f0db4bde9ce20416e2dae59f09bac29f890297ea8a884d8682f8e1059090c4fa21caf79b9a5c,
  0xf0c119dba2d97799e918c2bb880001bbdf02cdaff6ba43d2cded05b5a0809404078ccedf07e797c0a144b48efb02cda8e3890003a4aff708a5bb81ea02f3dbffd031b0cbda0fbf9db91cfed7a902dce4d808fe9ce10cd48fce800c91d8fae006c1a98bd10188cedfb007c4d7e904f395849801ad,
  0x84f80cf2dea8f846edccf7a8018bb1b4990506d2eeaf39b18b53edc3005283989705e4a0e80333cd9ba7005281f6df03e5cef10995bb90a00202a3dfd70182b6f1f808f8f0e107e893fe6ba0cbe002d0aecba42783898152f3a8f63faca4a834fbbefe01d1848904cd9286f613d4f7f5840ce793,
  0xdff108dea6969208b5cad2a001a5bacd0a11b4b5e75abead0277ddd5870b09ffeeaf02a3f6f345ce86e2000bf8c08c8f1490f2bc0398c2b1920fd4c3b6e928adc6f9d106e592a8029fb936f8aea80309ae86d737f291b1019886abb30ed5eb8ba10a8fe7a4a82f86d3f7ac012d9cd8ccdf02f499,
  0x9af014b2e399810284fae6e07a9efba30317dba2e714ac80a7a111f1edf7a000670394ea0ff2f09312e2bfeb9e04becda5f00985d3f5f80001e7dcc3f702cab6b89902bce79eb00894b5dfb20181dea5fa0039e6d0d9873f82a497902fb496fba908f5bfcc8a048598ad913da8fee059db8de92c,
  0x9f9f9905a688ff9801c8abfd992c87869a9422feb8ce9a04438ecdff4df3a19eba02f6d8998a0ffbc7b8f10498e0e9ba001cf4938bef0183dba51db58b84a303f681e032f6bf0fd7a30311cfd4b1870ffcceac8552c7ae87b015ff9dcddb01ebd5a9f80001cde4a0a73bf3ab0141a090970cbcea,
  0xf90401aab78f3fa5e0b601f3f48c035c848f54d78fb8da0189d185aac827dc9b01cafddf9ada0d9c9f92aa2eca95c0b25089df09a9f50502c5d0af529d939ab901e5e9e8ce0ad9cdacd801a3b994b41abae3a18909d7da820dcceec2c9088ddea89d03fd8f95a506a8a48ecc3e84edafe1019681,
  0x5df1f3af0ad88b80a802dfffab01adbfeaab50f489ca01fc8082059beabb4eede99cd40789e38ea801fb85b5cb018ffc8ba4ca0185aef7c61386f9fb03e6aaafeb548dfef0d41cf19895e532c7c903048cbd818704f6f4b902a0efb616aab6e00192ba85ab06fd80f20d8187]
def q58 : List Nat := eval% seedRows 256 0 v58 []
def v59 : ℕ := glue [
  0xe001bcfc8801ad85b8fa0902fcafbf028cf8cfca7eadf6b79a72a7c802fb98a11795dafd8006c4cc928007bbdff5830bdd848401b087e7a009dcdadfe0538d89aa8001ba9ca94cacb98a8915fdc495b110b1b1f38301b2aad4c240f4f3e124bae4d799678c89c9b10ab6dde3b801b099aa84aa88,
  0x93bb5efea2e6f10304b3ffd70205aef8970101b3d983ff5ef7f6ea0de1ec8da40d0bddffff14fec40001aff380ff015dedffe71495bf0301ffda80e70fa4d38cb14ac5dfdde001ecf3dac001b7addfb901b8a0aa0f9789abfa01c6e3c3f003f5e9bef23ac584f841b2f78b0192a9b3a35ba5eba9,
  0xfcda900105ffef098c81d0c41293fffbd10403fef4873fcc80029aedb3e005ecd2aef208acbcb201abc7948205fbc08005be91858006bfa1e401bfa8eb01b3a6f1b8069ceaf82fbefad98a01fffbf901b884d3fa01fde89b01fdbcc48304cdfbeca801f489dfd90614a29dff35abdddc8301c3dd,
  0xd80186da9cad01dff18017a9ebbb2cc7bdb1ae01019ff8eeaf04b6edc3b905eefffdd027dfecddf13ff9b6b102fc9e9408abb6ab0df3ecaa8a02fba5dc8925deb8fc990c8093c606a2ad0002d3ade6a732829840bffc82063e8088af0104bff0d7458093950f05f5e5df73c8a9b409fde5f80195,
  0xf2efc4098fff864ffd88ba0002cec7014bcba08f02adaff10884fdca3cdedfd2c90ca4e1aaa502a4fdb4fa02e4cbf0b4029d9ac4c906bfa3e6f601ddf4a4fb039dcbd4d005d2ffabb80fbc84e001c488c69801fcf2b1a153c6bec5c864edf3fea101bc9c93a06fd7e9abe00389cb8ff801e0abec,
  0xc8b501cff6ad09f1ecdb59f499dc000dcea4ae9f027391f705ebeb098cc8e401cb8ab59b029ba8b10192c79dd914a7a4a3853ff8ad81e840b69d810634fc9aa714eeb501f0b791c006048f90f9df16eccb10f1b5a6d10fd982a5934ab7dbd8a151fbeca4e0258d9ea0930192ebc801a5fffaeb1f,
  0xc9eaf0ab40b9b2e7f02ef18fe1ba049b87ee01c2f0f9a9269bc488a005d201d3eb9ac104fea5e5e053d1f0e8a006bd80d3e001c9eceba305f5eec98a02aecfabd0020199f2ccdf0d999601cfcdf7e05b9388eae80d8e84fd048792b68007b6ba89f801ad86eb04d197f7a677cfcd8142daf7a342,
  0xd3a8a0e80298a893f401d4d5df8301a797d68fd80bb4d7a18c0592efa5e90387fc9c08d681c302b59cb3a302a3f8fcc50bf6f5a7ad3bb1f8eaf81efc84fedd02a1ba91d301ba99b5d81b91cf00019fceefff03f5cfcb8d01eeadd4d802d4f194c20ba1fa949976e9ffe35da1ffcd0180e0cf9a13,
  0xabd6c118ba8302ab8298c9003cfec3c6ff0196a284a00491a99cd844a2efc2a226b68ab0f801f2ac8191ca0997b3aae109e3cee39b66bfcbb0d505e6aae0a303ca9ed2e4018fdc8047f3fdc976f8a49401d1b997a902a3f6f321dbf2e9fa7febe9014d8fb4ff45dfa2b5ee2989d701c0e1d1980b,
  0x97e1e6b90d95be80000ce7f38705cdeadcac07b3a58993058e889fd315f9c69d010181c0edff36c3dae90305bca2b724aaff9070f1fdde1686eec873ddf48258b1f6aa0de58fc4860601dbe5b9df61fb9cf3ea0018efc8d18f01ddf4f5b311fad1e0ad76acaceaf93c8a99f8e15db6d79d8a29a6,
  0x4dd3c6e0d50285c6dbba041aebe18fb70e9a8dd5c94cb9ab4891ee97e802838f9b950e8fd9b2f902e8a7f48128cf8ad1d2013dada88be755e29880c0030180d5cfa747a2e28106fea2d7a407d4e198c25f83d2c80401cff6c5bf02e1f8ffd001c3f38f9a68]
def q59 : List Nat := eval% seedRows 256 0 v59 []
def v60 : ℕ := glue [
  0xc08002d8a4a89a0183dcd8f20204efafff01ffd7ddfb03a08e830109f7c3ef12a086c60209e0f099e702efe4bcfc56cd89d38a01a7c4fbe110ab8f87d904e7e6acd20401ffe680870071bf82d7f70cd4bfa88940a4c7e201a8a1b09802e880807795fc821d8dfc9ba805dac08201f3bff4cae1ca,
  0xfff7df067fffff7ffc850184f9d70110bfea8f77c3f1fd2df5ab0116b69ccacf01b9e0948101ffcbd1c16580b2848003fbf0941bd7e4a88411cfb3efd401b8b8f2a8a903a692b3b301f99986c10da4fae2bc03ca8ce922ebf9ca05e1fdf7a17fd7c1b2890f9fff8654fd8f011fffff1e80820c81,
  0x58b94b60ba2cf941faeeb04d5c4acc90b99b5a80c8ef49bb00690c0861e8adad60182ebe0a5893cf084c09412c3890687c0820cecafc201f2adfae80e8bb8f6e929c7a901f7abe2d403f8a6dcb902e3e6fdcc1fb5d18b0401e1cc89ff7ca59b89ca0985ceedc90405ffffa70401ec8081870703,
  0xc2e3e2028bfeeaf8000ad8abd4cf02e9ccf8820258d7f79da71a93e8a1018ab3af9c22c7b29adc52c69783f803b5c6b3c6f80293969cf90256bfcbdf030287a788d72ea0caf002a09bfdf101f5d3f2ae0225c4eb999f07e68bc5b009dfaddbb31788bad58127ec95ad830bfb85b8ab02ffeef7a9,
  0xe7f9018390c0b801bbd291a30ef3bceef2010d93c2cf000290b8d1bf0db283f7b01bd8cbdeb402a488b38a27c0e3a20038e48f20b793e87a82b8893fe89888c009e9d68b8006f983bcc401eec1dce201b4e6acc83a83a2e58052f1d70444b8e1df0bcce6b08901efafa6e29d37a9971dc1e504ed,
  0x1809ddc8931dbf9dda1019ab1ecc0c41fe2d7a5a0021dedc8f2ef06d8c08301a7af9806128bfdff27b08103e5d4d18c010bc1cdd7c77f9eaacc9901afb69bf90182a7e6ea24fd859e0297edfc9915e9e8a88b038fdab0b30102b5fbdfbf028aabe0ae0249efbcbfa75df5ffad02c1d8f101f9f3,
  0x8f851380efbdb01f93f38af9018bc8cf01dacb82ff9c31af819d0feddce5f50df4febb08dbbfd3c33084ebed8103a5cbd2a23dc2e0f5bc29a4cb06e987b7e123e9b0e8029dc2b7010e83c723c7d4c7ec0403acebebbf2dc9f169b8c0c4fd25afa994aa60edefa178bdcb8b0bd8890a01a3db80ff,
  0xfdb9cdbd2b91bf6cb6a19fc05ba0d3cfe00e9aa1e102999fdea401b08bd3b90012b3f9976ba19c83629490c007d5e38602b7c6ba8a1a88b0fada6886d10fd3aebdba45cdeec0910c8b89cee8168c9c8ef80d9a90c9019b89e49a01ddeecbe15de7bea8061ac39b998f09b0b9e6b00a91a0e68109,
  0xbab001addde1b88003d7cef89a2dda973a9c8085e814b6f9ede04a93d89da81fb0fdcb04ec8dce9005baf59861c7ebb922e3ef923695ad860288b5eef9199bcb88b308899cfcd30ca5efee32c6c083d90cc8f6fad8019eecdff902bcfcbe8e32d883fcda019086caa40197e3828224efd89ea226,
  0xd3e9a805ba80e5b8019ad0ddb801b4a5a39001a9bec7e101a6b8b5ddd2020393dffbe3f702989da9b3e05895f2cf9a1fed9fe3ea01a4a3a3ffd102b69fde80019b97a1b1056ff8c8af14d2c1b9f860f7dbcde101ebe6eef9019dfdbde00113d4f1c7d710dfff8bb9039791bbf6d80691d3d8148e,
  0xf6c901bbe9b9f101a8c8bbdc804dcdbb03aafc84e32ae3c7a01982d4e9b00007c7fed702c4c081b302f5f4ab0aea808401a7ebf2a822bcbd00019de9febdef0b93e803f2cac8f20a8afffec90202dddfff8732e68082be01f39fa5c38a03cae6e3b801ad8cb49aa13291a8908904c4e1adb002df,
  0x1a883d2c1a001b4d78793cb05c4d2dd0fbfecb5a220a7e50190cc81f801a78fffe80188ffcb818c17fcf5]
def q60 : List Nat := eval% seedRows 256 0 v60 []
def v61 : ℕ := glue [
  0xec9084860305d9898702f3869bee1edffbdcc001a0b5fce8089bfae8e80283c481802b96d3a00201bcb7f887bf03f3f3e3a81dccd9b805d7e7faf9019a92e9b2b05eccb28a9c24828fc3d00492b9ccc201c0b0a4fa038bd582e21080e3f0ca0bf2f2c9a111fca6fa02e0aca1b802ebd0b280969a,
  0x30981e9c68f04bde5fef620c394868a05fbe89440f58a91f201a0e799020c9ccdbad703ffb485b502f6bed08901688999f68701c0eca1fa820102f484908708afe7f61cffcc88910517bf08e6c08602ef9ba7c6000bdc8087018290fd8b062dfd829f0022ccc599e70194e08eac800fc0bc8b03,
  0x208ecd8e70986f7dfe00193e0e0dcbc02a4c7d6ee90159de9b647d98fa699038fe69e8304b0b1add90f9d90f2e265a8fde99373ded1dec20cffe89048dfe4de02a498bfa00102baf98c970103ff36cb8bfbf504edb1c1011b98f78f02dde9858206fd848c000cfc81bfff11e4c2f404e5b8b894,
  0xc08701ffe69e0cd2d7ec9101a3a99ff48d6ff7bf1eedb3000194b2c7f701ca879b8133f4e18901baf2ceebd00291f3b8c9b80ae6fa051fa9beff02cbfff0b8038ae794a430b2e90195a5f1efe406cad0f9c306bb9abcc818b5aa97d80ad58abdfc0183a3a5f5e821c1b5f81bdb9dd7a432dbdaa8,
  0xf0b1b4e860f0dcfce811bbc5dec011cba6baf10120eda9b69f000386929be70641d7b2eab7019bc8edd8fa0690d3d3d40187bca509dfdaf5d223ca95fef802b9d2b293b913b3eb830bb4edf4e006b4e3c0a101cb9c9ca08309e4bd948802f8fbbd08f7e98aad0604f3d3c9a71b8cacb6da0109d2,
  0x94d9d804f6a8e9fc01b699fa8b01c9d3a395c60ea89ceac402a2a5f815c3dec818a9c9a0018fefb5da0ca3acb79803918d81ea01c89883cb15a7e0e107decbc7b801d8a3de9ce978fbf6a6c821c88987bb02dcb0b08001f2ef9b0901ebc1d3c71efafae201aecaa4a8018ea7a69819ffb8c8b10f,
  0xba6a380d00591a7e1c501e68bfaeae85af8c5f82fa2938b03999fbff922c1d9f5890397d9b1b3a10290b08dc9db001f9ca9a0875fe896cee80104f189a5ef2e90ae87b30390aca90101ac9bf4cadf0af8a3fb9103f4e1d6bd9901b089f282a02fc08125a2c48a800bf3f7a2b802afb8f3aa0191,
  0x1b8b7e7f6b023f4bfbfb003c89aac822ea5d2f3f903dbc9888d03e4fc8001eddec6d78601a583e1abb002dce3d7d52e82c9e1a62f908aa0fa0393ddd8c16e98b9c8018ba5f3baf845f8b7efa105aaf7afc10aefa24e93f4f5ed1189d9c68003d2e8d58205ecd786a90ae9e990fa01f2b8cee5f1,
  0xb2e303a0b6a7a00fbdff8002988ea28001dff0df8905d0f0f40411b88bef08f782a417a09e8603b6c0f082011a91d4875098b182038fde8f8809e7d3f504a68b8f020a97c2ef2fefd0ac01f493989d0dda9e80ec0e03f3a7bbff01bda6b2faa122ca9bd5ec12bdd582050ddc86ef97229eddce89,
  0xc5ffe7a0863fffa8ac8c79e982b3f91ff6f6a0a804a4e3bfbe0289eff3c8aa02128bb0d887020897feff6080850103e6ffe8f70aa7ef0201fffff726ffd39d2f8883a7fc088eaddd990101c8ccaf80e70201ea949bc72f8a83dea018e0d9f9298dfffbf01eeed601fdbeb4868311e9f103a4eae0,
  0xb947a1ed9fe829d3a28d8e02dcc2dcb10188dbcdb48b05bda2d587be05f898e3ca05d2ab838808cad8a6e1fa0105d8c3d4f7018dec9bb802e08affae0106aff580b7032292f8ff03ea9c8f9273a8d197ee18cb8080f85fffffdf98030ea3fff70483e7fc8e1a8fe3c3c3018ce0a621fdfbe0a301,
  0x188397f1e117b790b88009f5acf0d10285e5ffe801bcf1f6c90790e58b8206a6cacdf81bb4d4938a23a79de8a920e8999f]
def q61 : List Nat := eval% seedRows 256 0 v61 []
def v62 : ℕ := glue [
  0x2c08091c923d3dccd18edccf903d5b7cda2038b9cd1c2258bf991e90104a080c2c708dbfde103b0ffc5a105b1d7a3ac1fa195da048e87cda30e879f3fa4b6810193c1d103a6dab8db01a99adb810193bba1b18802f3b6bb7cb8c2d50003f7cfb99706e9bdd69301eab4f3fb0004b2f891d7ffcf,
  0x998dde702a7b5b6a9f801b784e8ced20fd3a08289005daaaed7d707ddd591fb78da959ae80f8db79fae47be9fd881031bdcbeff0004c49cf5e701feb2cfa90501dbf5fbff029c9dc4b3c303ddfbccc001fffffff921de808e408ccde53c989acdc801ed80c59ff101ace5e4ace802dc9c97a9f2,
  0xb1d9b78a1fffe5a2078ecbd4f303bfd5e68d0269f8f8cf03fcffa6b82e928c0181f8d3d5f32ac6abd801b0cdd8800007faffe6f73fe8930204c4a5f29f0194fccf96c906b0dbe7e106a5a0d7d077f6c0baa61683e4eae806dedcc5b92082d6daf35fd3f301ad91f70124bfff2893ec8325f0a302,
  0x9cf78df8e806e0c5cea0ec0583b3edea018fc68ecb9a02d6d0dc8aab29b2be96d101c18e999be10283cc92b4029eecfe9cfe1ffde5fa8207bef381b805cbaebb93a2029004b485d5fec30aa4a5a5b204c8d9a5e04fadd693a001a99996808a75b3c6fe01d3effe8d1280a49fb503d4ffc5b40491,
  0x8a9a7a780038aa981b4c00006bfe9ff1abff48105c08b8102bfabf5820119b9fffaaf02a9cb97c98b01d4f393b912fac9e1a015d610af94db05aa90c3d304c7afa2fab807b6eee5e84ee1fb36f8c4a603cbd489d6c205a0a7bef80bdc919a991bebccaa0295f3e705839ec8bb0684c5b5e6ea01,
  0x84f0b8018a9e83e917c2c385f92fdacc8001e4a9c3d8a1024fdbfae39f08caee8b800196cb91eac81eb2829aa54d8cc7a7a32feee4898810d9dcbacb0409e7d9bbf76bfbdf0191e682e20395c1ab002db8accf069fb3d6f905d780abeb02d7d39ae0ba038f8797f1c0029ebe93bed02ff983a8f8,
  0xfd0003b6879705e1fd8df001cffeb0c1880003829efa81bf0007fffdcf0201bbffff02a3ffc90687bf9f8902b9b0adb937918eb4f90686bbfdfc01ece68290070c8cd7870122f7c2bf38bfe3bc2df38de202eedae3c69007f6cdb8980305c2f884bf55968cf1890405c093b0872798d2a802edfe,
  0xd288d03c88d8d8b90291d586e6f307aff9c0c804ecffe8d805d689fcad308cbb04e0f5c79e029bffcca12db7d9020d8fdf12c0a202899fda8303d3b185fb2a8293abe848a18cf4a00005daecf7ff19f583b7f911f8c08301ffd08b1bec8fc29a0101e3fff8adc7022febd0b707d094808b2ca2a9,
  0xaa9aa3eef90180bbccebc3098884c4e230a3fca003d0c0a08202fbdce3a0069ee49ccd002a95f9d78f1dd494819a65e89701efb8869bfd1bdff8b08b28b793fffe10b1e5cc88339ae5e1de0485dafcac8202c3e584b5f806d9dfafc9019ea2fa8ae07c888338bf88d0e527c99707ff9394b029b3,
  0x929ae7b9f814a28cdb8540d4d51c99e79791001083bdcbf70698cca7a201f6f8873fafafca38edf7ab9006d0d7a5b1019688c6dddc01bfe6d8808101e088888901a097c3fe5de8b09402a6e593ee03f688b3883591fe92e201c4c080999102ace2a10496c0c2d794018f92a5d5b103e1f0c19b01,
  0xe501ebdea9bea027c5d0f5883ec0c1d19808d6a591c12fa7aee306d1e0acec13e2c8c3b801499482a99709b087a7da029c8e8ad102c7daf6d4b80c9ba2c88906d2bdd0890102d0a5a0dfc702f6f1e8e0c313bec08201ffcbfa06b2c0fc8c14bbd9bb810709c189d79759e8cb8bfa0fa5dced8102,
  0x2c996d3e501f6cda7a807ede7e5a0c1038ceccfcc9a09e092c8b0040287ab8281b774ef93f3bc01979980b202d5f6a3c1eb128fdaa7ed0ac588ec9fd674aaaec1b80c95c0a3f503c59a8cdc9208e08fc2a85ae3c1b905b2aefcc39542ddd5e1b55aeaa18e]
def q62 : List Nat := eval% seedRows 256 0 v62 []
def v63 : ℕ := glue [
  0xf6cdebcc03efa3a2b7d11fefe0bd8009ab95648483c788040bb4f3eff702b2b19ba88804d0b4c08db50063ac9ed8ff08c990d1fddd4ea985b0e301c38e95c10188d9f0e203afc6c98901ae96e900039bff4c8dd5dcf016ace59eb902e8bddbf8e107ba9c00578eb1ef0fea91db07a4c2c1dbe4c8,
  0x97aa0390e593f89c0262b1949fdf5ae7f990a805cfef9f8d961f838ef6da2797cedbb028e2ba8d910003fc97c5e3df020efdfeff42808007feffbbfe1dffc19a03a3c4a0e8058ef2d2f01efefe06dfcd91a1010fcdc7ff298fd7e925cf97bc09e6bbed7697bca20129e4cda89f03c5d3d685b307,
  0x98a50409c6ddb7df01d4d99d0018dec0870008a9aec4d701049ebdf3f7e708f4a8dcc431cd96819206dcd5f4b41981eed10483d883d18a019f99df01f48b82aff60362e5e3bbef0888cec3fd03f1a0ded0ba0024b0d1acef0207d6bfe18f0fd1a1e40009edfba703f69fc58651acfcb0cc19b1c7,
  0x8afeea98763dbc10191c4e0a87be3eaa2dc02b884fcba02f28e98b86ebbd3e5f50cf6d7d6990283bd9db4d90abcdde182ca099fd6df8503b4e3e5e2fd60859eb6c110ad93acd88d07e4e080b20141feffff0cd4e102bde2c08409cbb35d8eb90210f887a731d1ff02dffeb4db08c8a1c38101fc,
  0x8407bdcb8c8105629e85c704ecf1b6e00107bfc8ffff039dc8f69ee10195e7b999b040adc5db08bea782a102fffa808179f494bac807b1b7b4f4b90138d0870999d7bbfa06fb8ac58907fff388db0104a7b8bef7b70689a5f8f502e3f086e257b8c0dcf0128c80d6bb35a2a98102bbfbe49f800c,
  0x9085faccac0fbacfdf9dc83a90da92c207a09793b3b0040793c2cbff6ef1e28683058de7d8d9c107dce6aca8910297ae9ab8a902b5adaab2ed0387e8f3e38107b4a592aee801e2d3dfcfb005ffffdc800384aee88a029cbd8fac8023c1a50188e9fdfeab1ffdda0109c8fe870308b6ffe730a8ba,
  0x68feff2d7886af6c8bb9a1ebffabe0a86e284910020fdbe8f0115d741ffe7a41f93d810bb9705b7eba0900304daf49b8dd738c5bed1b809aaf0c295a805c6add7fbf309edbaece20002819fc9ac9f15fc97f00ac8c1da9801f5f48005b8d69cd11ea98ccad4a10108ee93cb9c9718d686d9ab01,
  0xfff70c3af5ffef0b89ce80ac0317bf01ffe4c405e3f4d7a9c93ffff3e301b3fcca86bb10e2ac9fc002ccdbb3c305d5dde8ea8c18edf3d68a18a6cd9312b3bf84f220e3f0f1ed47c680f680089fb8a791f00bdec39f8d179bbbd59512f7c3c9a123d0b56aa0e1f59a0bb9a9f5a0e304ebf2a99da2,
  0xa0b3f7000de1a8d1ceaf30a4b8dcf902b1aad398f403d296829fb103cbb4b0a1e303fffefde007cec0810bc5a1888653edf7c4b90190ccc8bbce0bc1d1808403ffc7d2818206448bfe809718e5bff524d381279ac0890662c29adf0009af90dde4cf012dd8829f0b97a5ce897489eab0c3022391,
  0xbfafd08c0340ccabdf04b1b3b6fc06cfe2cda96cb290f0eb0101b7a5c298af0481a6b0d5fb07fafb82820c90e3e788069bafcce800048cf2bcd0e707f7fe82ee8c0aabdca10cc0a2d48102a6b7b0a0800719f082d708b3bfac9d27e4c103eac0c7f9a662a79b88f978c58705daaaebab920171c1,
  0xfbb99b10de9ce0e804bc8685bbe001f7e0a7f3c101d0afaaaba00bc5f18de116afacfcb207ff948fdaed02bed8edb8bc0d9cbdcfe10a9da5ed9005eecc96f1a0010caea6b7ff05bcf6a3f3a103e1a0a975b39e88ed28d5cef90cd69db2894bd1e2eeb922ed9c01aeefd1b027a797a1a31ffce407,
  0xc19e9ae804e2d301e0cee6b7bc12839fd906d9dfebe5ca03939abf03eff2bd87e41291bad0e30296ebe9a48159f392b48506a99a97a1048eabe4fad816cba0e99a944fded8bea10892fc99e403dac1e3e808d68191a9079cabd0b9e90ae18289c8d5039098d7fc018686dba6e512fbe5addc018d,
  0xcfc86f4850de6]
def q63 : List Nat := eval% seedRows 256 0 v63 []
def v64 : ℕ := glue [
  0xcd9f3f8ec8af91006edab2c0e747918c80e40201b296f9fba705c7f7e2d2906e8199908a05d0a0c5e6e8019db3cba86ac993c2a802f3c3ee888301a5e0a309db9edfe6b116abdfeb07b3b8bfe49464ebef828d2ec3b8b7e27582a000178f80f08f0189c6859bf9068c9fe7be8b0ec984c7dbebfa,
  0xa6f9b189ba07e59ba29bf604c7cef9a8a801d9dcfdc4c406efbede97aa0002808187031e8080870101fffcf71dfbff810f91c2fe8b2d8080800781bca5900308c085dbf72ebec0810cb8ad59acb3810ecef3c1880069deaf970006dee6a0e708c1bafbea41a3b183a305bb91c7c2f90408a5deed,
  0x1ef9ca9c697109bcc8951aa90910fa9eed3e803d89cd0aafd1887feefd50197b4a591e007d9b589012fd3dfcf0cdeb917eac896e808b8938489ae060fe08082a70070ffb8d703c0bc8d0017bdfdff28bff9e83abed107bbe390b907e7fedf84ec1fdff88d01d381a08ed50fa0d7cbfe3ddee101,
  0xada8d7d1199bb4e1a405cf9fbca401c7efb5d6ee0adab5f6a9001491fbc2e702fcc5f3e9e40299deb6d2e05782a2b913bdcccdeae80b9d89858ae01eb0ed8b81d031bed6f2418fdeca17d7a185e007ccef9cc0d85eb0f4c38118e9dbdde60265a0a3a71591e0c3b102a4fce1e10798bcb3f5e900,
  0x96a801bce7f4f09807bfe7a3d99c08fccaa3d00eef86a3d2d901d991ec9d8016d1d48afb10f4be838838f5b5ad8808b59fc8d385020183c1ccf708ffeef909f2c1e09206fdc69cf301a09093e5d0559ef1fdd603958d8090d301bb82b293a00edcb8841df78f83e2048ad2afc301dcd7d1fce21d,
  0x496f1a0beac0196888bd814c1bb03b0d9ca8d0017f29dbfcf31aef9bcc604c590808ff8048fd9e193fc0fdaac84a3e00181f8dc96e903c5da8bddc00212ccf3fff70bffe7dc8004999bbce9b102a5aea7b1830f89f9de00238dfd9f49c4b6ec109ffbd2aa12a1b4dc018ffde123eecaa009d8bd,
  0xdd950bb8adf3de0afadef1b9368dc9b881a101f38cccf0fa0f8895e0d68810dc8fe4cb0798c901a4fdacc3a108c7cde7f0f1019fe3878b07d0a28be59d1891dc83f6c004cb8ffdd8cc02fbb69ee0ea0787d69498ed0197c1b8eb09e4e79b94d501f28aa716cf9ff5ea11a3c0ed8ccd0ea7ce9ab1,
  0xc803a087a2d301d5c0eb8bd81f80a0cad3118de929ceaaf79d2bcd959be8f6018cbfafd1e901e5a9a59f90051694cfa7d7026efffc9f209df88109aee6e4894daaf6fb09a3bd9197bc01b0b2ec838003a4a3d7eed81de88fbb97e32c8093d4f814bafb8ba84bf19ef10294b98dc806fbb7b6b61a,
  0xf8b0fed301b6fbaaacb004808e8294fe10fca199900206b6b1e1aaff70fe83f9fc078a9dc0b912f8fbfddfa201e8c4c0e1ec15fbc280ca08c3ffbbe146b2c08636f0e917d3ba83a40cbb89cdf00b99af94a79302f8dada8bf113a0cdf9fa0a0be2e2ed88ef65e7fcb1b011d1e9cadbc81bcc99a6,
  0xb8019795cf18e5e2a49a09b5b3169ccab2d5db21b1d8a2dc01a0ec8d0cd6f1ee9edc038eeccad1e80ca18e97dd99199baba4c002f59b8df106d5ceadbdfb2c819e89c80a8ac5cf810017e7c2bfbf65e1fa9ca23184cd9468cea501f1fa8ef49c09a8d480fdf00bf7970030fdc087011781808708,
  0xe7abef92d8028dafd5c0e109b1c0f5c84aaabca1e00102cecdadb7a71ec2c1a9f005c0d3fbcd20a3dbaabdbd19cbfce2c965f2b2e6a118b9cef5800198bcc8b7a20d85d5e5b5d1498993db9b019af3b3fe0f86ece38408bfed82eb7ca7cf0ce29efefa9b03048ac5f0df1992f49bcd1ce8aacb9b,
  0xedadcfff118d9bd5e9c807cbdeb9002b919d8db750b5f991002de5c9a38fcf0cde9e848bcb0ae08994a8800192c9d3e79205a28ae7001cb78794fe970eaeaf919cea18d3dfa5edab04c4fd8482d840da91dea015968bc78aa2028ae2f3c8cc01a18b870001c193999715faece4cd2880cecda90a,
  0x1fbda0fce86dc8e3a4b808eca884d5980687959786b01ea1a1adc88005c0f4e0f7a107bfe9b1c5810adeefa4bc8106afdbc08903018c]
def q64 : List Nat := eval% seedRows 256 0 v64 []
def v65 : ℕ := glue [
  0x48bfe69909f4ed0cf882eae901c7ffa4fa02c5abf3dd8e1aaaa5f5b90cf0a6e0cccc4aabb957a7f0931da2c08ff01db0b69fdac502b6908ea9820299b9f3f2a05dd2c0810ddfe2a3c6a80544988187042fbcc5fcef01dcece9022fbfabfa8f5ff2fb8a408685810eb296aa97e81ee1d993b5e0ba,
  0xe016f3f485db830162fec08702bda8930116c982988f68d3ffa7ee62f8c08604a095e4b7940bb5fbf585844a9aaee2c802bfd58599b12096cffc880c8fe8e5e3f80bf18fb28da402be92d092f10220a2d5f4d7109cccc1b7ab5980b50065d3cfcbb71db78288a25ffec08601febb86029ebcf485,
  0xd50ad5aad6decb1dd68ba5cdfe6b9ec08404bf94e1bfbc119ffffffe9873b2a7029bb49c8d02e2808485ab059ac4b3011dbfc5c5af018ae3c08de00204c887af9f0be193a0eae101feb9c8b78c22b8a0f583038cacecedf826b499848d0ac2f9a2a7c927dedd85acb20ce6f7e0b3a22eddd19cdd,
  0x3f987b0ce8208b5b3bef480168483b4b4c813d28ef3b912ebb6b98abe05e89799d20899eb9fb0b80fb5b5cd95a81395edbbfaf2000680bdadcbef08fad9f58fe804bb80e1a3e148fffffe1fb682a481066dbec0870dc9efc105adbf9eae118e82a2d240ada5029ff9a201d8d88ed807bbc68bc4,
  0x5e5e49087c62a98cecece0288ff9cfb15dea9cfb015e6efd0c5953a85c3fe4283f9f9bc800fe889808855a9fffe71819fc1f802e9f1abb914fdd38a8a14e1cdd3d0c0609bbfc7b3a961ab94bc908014b684c3a8e114b186caa88603c79d8fd8c308eec326f08587c20fa69dca8080409dfef680,
  0x1d3fde1f88525edad9f8dbe03d0aaeffea341f5950298efffa30bbe80823dd3d081851cdf9505d595fff90281f1c342f5ecd5c016b2d693aaca3fbffdbbe5018dd6df9c019baced0105d1e19ed98f17ccc2968c8020d7a09eb5fa0004bdcce295ef04dc8fffcde02a8ba48397b22d85f68fc7d8,
  0x2e291b4db47dceaf7db14bc98f2d518d7fcccf5801efbf5ebd913bdf5c0c8b11ceff9d4c05f8fc4bbdaba0eff88fc07afc1c08b27efc0bc80288d93c3fa11dcc101bbfb8c0a06e8d281c4ff2fa2fb49e1a2df9a24cff501c08cd7f3d60201d580f5be8f000cdfbfc1af9f2fd0fdbc8e06ad87a9,
  0x82ce80865cb5dd9be217b7f7bacce001ec9791b8ec78a7f6d2cb029ad7c4ce04b2d6faeba801d2ff83b8e51592e8aa8c880566ffffff001f98839c8700019abec08700158dfbe5b703cae1cdfdd005f29fc1fce91085f1d6f49331f2edcc88338a90822180e8a3fc30c6abfbf4a208edf7afdbed,
  0xe296cb14e0bf8ab5b10381c9ebc1fa049ff488a7b101499087a0971e85fdc3b6ee1ad280d4bcc40fb2f1ebd9b201a0e8c0821dbac9118ce9bdda0498d39f94bb49aba9b3aa0f88bff115d3d2b3f3fc07efb9aededc038786a498c30181d3e488f847ca8fbbc81597ed9f98f50ab2e0d29cea09fa,
  0x1ee4da8196ba0402a08083e7df01b6f2c08003b1dfbfa005defeaaa8a079dfe1cd1cbce68a980019db828ddf8f3bc1cedb95f866eb830ed5fceddc8423fe9b9de524bbd7da95a80528949b818f0105d0b3da9abf1788f1b8c9da69ae9bafa9ed0bfa8183fdf811daf593fde23edbaa91818a76cc,
  0xa318ff8cb2860bb4e89f0101bffbc08701fc80850a02bdfac0970405bfbeb8ef97001a9c81d390ef5f9e808d029de083fd1de5f8f3910b82e1cef8f065d38d07bba8bc8233bdaf85b48d20de89a9fefc7ba7cc908006d0a3d184368e82bfe203ffe880a202c9ad96e507a9cba2a11fcfb58cb0d4,
  0x890113f6e5b19daf3da4e3b494a801a4fea6c1f1a20f93fefda5b01294c69ba7e301c79bb0dbca0186f8b8c6021ffffeff24ffd3e0bda00fe2b0a1c9a405bdb0dfa0c017a4a296b41fcad6d2ffd202a1bbb58089046ef7efff0250fff79f3c91fe8de20002edf9deef50fbd702aefffa9a04f8fb,
  0x259acc91dac342eb98808d01849de80009c7e097df3bffffa6cb23f5af86c7f80ddfc89893459de692f7f80121f4faa782bf4b84abc5b119c597982afd8a88f806ba87c0a48901efd8930013a5f4f092df399c854c89dd82d80892e1d3aed10007a7b29093ff1080f380d8fb03d988a2cf]
def q65 : List Nat := eval% seedRows 256 0 v65 []
def v66 : ℕ := glue [
  0x6febbfba87cc2c501afe191d42589efe092e001b0b5acb8b39506d5b485d8b904dfc8b2c2f97ef1e0acfeea4afcabcdcf910075e99c82cf13a8f19bfebd18d4bd98bdcc0adfeaf0aa8a31bfe983b18918fe80829ae24d8eb2f1814eeee19ecac102f1ae98f4b141d2e3b3dbd34a99f0fdbf8089,
  0xa7a9a97fedfa80f20201fffff75cb2a3fc8a01b5c0d7b08dfb06db9a8989e809e68c827be0d8d4a45680add42cdaf6f5d7b00029d7c0d7838737b588d0d9c32ba798dcaad10102859fddf752a9fdc0db0203b9bddea72c9793f8fc2f93b180f4c545aff8a5f4d1013abdfe99e187028181c483fa,
  0x86aea90002b2c9c0871d8db3aabb26dafae08973e0f484edd452badab6ab04daf9c8f90bcb9e97950101998bbb83b0e74eacab9c8ac330fea9f1c4cd029ff8c08304e1adab930ee6feaacce504d2e7edcca9031c9e99bbfeff4f87f0bbed8407f99ec4908b06a7a5e90401bedfffb75cefffe307,
  0xe0dbd09b0701dafbb5df23ae84deed02c8b79dd14ba38a8e8b0110fc83dc90ef60d8db91edb227b5f5f0c3f101f1b1eea2a52b8bfbf588a859f19883c811a8fce1ba09cb9dd4d6900cc9a7d1efa055f8c2e4cb28bbe5e4909c5be3bc82b3f934e0d89dfc9504e2a28cabda03a4e7eddbc232f5e4,
  0xf232919cd9ebf836fbf5f1f698000385ffa7977a87f7eccd3af1e6acfa4be0a1ffa80881f5f6e478ffd1eda10fa183faa121f7d8a0fe42fbd7f8e00180c7f9e8fc800c83c0b1dfea0db1af019db7b0f28ed32aa09efed2d102e3eec0840184b892d3defc01b197e792c2882ea38ac899f201e4fc,
  0xaed9ea0b93b2808002c3ff9df1eea03e83faebefe607b9d0f686890209d8a7ebd6a74097f5fad2f4018fe594f5a81dc1e382dbf30afbe2f888a50382c5fed344ffe6ea818a0005829880870402a5dfddff59fff1fd78c5fc99fb22c5b10202b884969f000381efebff3ff8fb8c948855f4f0b8dd,
  0x81ffb8d4ec13abb54cffe3b350d9efdced2ed790cfa30403b6b7db874782c0d6818201cfc2a1ddf0b10aadeac8d1b305d49cf9bf8868ad912682cfdae5b51cbce591ee10ab8396bec201ead4e9afc00c848ddf998320dde5fbb9c1018aa2b9b9802ee6ab28d2b3a2cecb02fef288fff60183ab80,
  0x6f09fffd302e1f7bfabe1880292f5c392d31098a38c01e0a6a781b3b002daec91b6b3f80303fff73ce9f7a782a802b4929eaacde001afb0b4d3e9c37ba3d58bf18b23a1a4b6d3c806fe9304cffa8ac6d4019eaceda5eda03190faf4d2da4ddb808ffdb606ec8082a603b5ffc9a104ccc7f49801,
  0xf3ef940ce294f3a0e947bac2808d01e0b79e97ff80000ade808701b9f8c298c425ff9bf80280b7eac4c22793a159ee99935fa9ced5c05d8aab9f89b8158fcdd3fbfd1885a5e39015f28d035e92f6cdb0ff0180beea88fc8002c5cac79c81c445f1b0e4dbf00fa2ac94a6da52e3ed01048ff580af,
  0xc0a5bcce916392d681f19c68d6e5b5c9cd07e896e38cf07e8397eee00dbdd5b6fde501c28ca8808016ac9b8091c042b6c5d2d4ea01e5dc8fd2d3d04cf4b4bca7ac03e281f39d8322a782c8c804c4969fc00002ecf0cee580ff6eebd292f78001ff8bbf8cc904d991fcf7b91ccd80fcf4840295ab,
  0xca80a8c2e45a8fdfbebec81090cfa6999822a3f9b3ae93029bc29fb693801295d4eee3935aead102d9ba9482967592baeed3f4000789ec84d48c8747d3df02a0a1d5c9d6e803a488b101dd91db9fce1293d9a292fc6d8fa6c8eada0198f0d49bd338a58de4c001dfed92d495019788e8e7afa02e,
  0xb00186fcbbce92a153a9c8a6f38001fc87d903b7e6a08f89c8049ae4c0840184d38aabac8001dbcd82e894a8019f8edbd787fd7dc3eef7880015fdb1ecfcd752c7fc91fa66afaec8b6b90280bf9ab8a0ba7fbd86c7bac807cebfe08903fce3f0a0f9028384feddfa0cb7e181a905e7dac0850381,
  0xcbbfff9cd04d95dbcdbe8202c299cdfab159b99555bbfbd1a901d388f998f084029bbe9dd084900680ebbf001b91a9a3e3ff01bdbaecbcdb75ccd481ed8006e592c08203bfefd294c69a48eedfc8ebf30fbd91bf980303c79eb4c1a73b9fd1aca3c003819edcaca13edb9dafb1c002d4fbdc8caf,
  0x701bbadfdb0c8870aa38ad2e2878201baa6f8c782019596dc83a98104a6c880bd81b205c195ffd5048ac6f3e8a908f6e19bf490ca0788bbc2bce79b02be929a9e85d001bf]
def q66 : List Nat := eval% seedRows 256 0 v66 []
def v67 : ℕ := glue [
  0xe58302e6a1a1ab8003fee29c8a9ff8268bb6cc82a801dfc88a9fc5e101dda9eba5afc004d2b0dedcbfbb2597b791b58c01a9c4dfd7a2fb0191e1a7c18902c0a4d48ff00ae796cfcad6fa0202899bbbafd59701919dd4f6968002cbe0d7c9dafa0fbd8dfaea0103ffbbe087a702f7b7cfbda48289,
  0x7f4f2a4aa05a1b4cbfad0802083fdeedc05b7bc8291ae02a29edef6de01fca9a1b0c8c503b695f4e0f101fdf9fae4eff203bdfcafb4f7cd0ba2e9c08317c0cbcaf6b805a983858190e60005a2bffaf1af07aabedf010293bce4d7ff01b4cebc94881ee0a0ffc7f80790cde197dc88098ceccb81,
  0x99e8bf88fbcf104acd0ecf591018fb9dd9d89e90281affffec8d808dfbcc7e8dfa006eedffdf69ba807c0e5ecc0800394d6ad838111dde501fd98be97fddb17ecb302b8c4ffffecab01a6a2bbb9c8da0293e684b68bb20618809fffff0888deffe403f79fc0a401fff3e7d9c4845eb4979b87e1,
  0x8ac801fd9fa902fd8e91d4b39d08dcb8cdaec0e505d5fffffdfd02beffac818a10bfcec08423cbb09bd00af7b6f3a5a6b30011b7db9af1df22aebef99defa809ce86f70605b8d6a4f9c2870e8eabf0b2069e9efabd869a02e8fb8f94e5c00defc8e9071ff0a4bfff010dd7fec08703e081c4fff8,
  0x8ff5a00182a0b085f80607cde3d2adaf069ce7d5efa5a07bfff2fbeba805ada2b8f4e80f97faa1f5b8b40297c9caaabfdb1ddbcfb7c1e003958e9fa1c9c811ec8ec08144b3c5f4f90597bbab97efce0043fcff03dff5cda2b7c802f2d8e781cc8a0002f6d091d9d3ef01d6c7aea2bdd046ace1fd,
  0x978ef3befa822ef1bcf4810fb891e490f92db3d6b5c90b8fd9fb8aa40592feebffc402fae7cd15ece7e7b1d5b924e7c503b2b0f698d2d204ffccd0d0e0a11cd8b5eefeb8ba07fea382f6a3820484a2aa95f98013f4e0d0b20ce5c493cfd3d213a7fec0830691cfb69082408be49889e202d8bcda,
  0xce9308a78083ac08fde081a4a1128fb8c89cd9b8098efdbbfdfc18a3d68df28a0be6d78a96a00dbfa102a5f4c8dabac401ecc0d5e9b6891c89abd2a9fc219ef7e7e68a8104f68d8acd929006ced2f0b784a104a8d1affdeeb30005b1ff90bf0bb8cdd1bfe803f4aee0d1c18407e8e1eaa0818104,
  0xfe938eda36e5ad0bebbbf9baace404c2c786d3f7e505e4a2f9b3afc411b8fbdcefd0dc49defd3796e080b8199f9d89aa0ae6c8d4eca105d38acad8fb05b9c9f6e1ad980ed4ebb6cf9bd801e0f7e782e9a20ffdfdf7a19124bfb6f89ca8b020ab96d1a7c5c00afb98bdc5b2b81289d6e4afbcc816,
  0x8e9b8093138beee8849be80bbdad8deaa9b90ff8fbdfc0bdeb06d4a3c3c590033b82f8e2c6e59f0ca7ff99b99cd824a982fafa8bec19cde4c4e292800bc3cec4a492f2078cc8fb82e9b21ffdc78ef39e800eb9d58683ced11acbdcf483e7b104b8b1b08f8148ac8bbce3018afac88290e90699a3,
  0x89fddbc0a943d4e6999cdbe010b18c999cb310e9a2c98ff02dc180bc93ffb805a180c0ea8c983d8d82c0b9b8c1158aacfbebca02bacf8addfc811cfdacc6ad808021e4c5dfb0a94ea2d8f10063ff82808f0be3cde90530c1f7e4f70fabbf8699812ffd9e82891ffefc809207d4ffd8b7d001b4ff,
  0xd7a8aacdfc9017dea2cceff10cd3d4a3e8e4800133db91bbf7c08723a4cce2c6b3f0128ae092998ad81bf8a8ffbcedf0218dd4fe8ba821d7d58ec8a20bbc80e2d7b08222f8e8cfbc91802fa99c91affaf3019692afb8ee2bdefaabc0cea01ffbfbeec2a31c9ca780b3baf035bfd3fec5dbd22eaf,
  0x95ecc3c3f1914a9ee1bd82b3f9033ee09287aaf88f025395b5c4ffe797018dc785b8fbebc92dc0f1dfd4d39b119ecfa4a6db8001d8bad321a8f9ee80910bf78aa10460dff2dbd1fcf73798fcc5b0c2d9018fc2ee8aee8bbc4899f985f0f804a3f7c7acba8822c0b9b8b4db800db0c1d282defe33,
  0xe8a8e6b902bccb9d8f8398e85bffab9ed281800180bee084f1f08201b9f9fec0800186868eacdbc5805ce2b58d01bef98ce4d68c8c03c2a0e78de8ce99789ec3e5f7a8e20be7bedca0c8820399fbf50bd8a1a8dfc0880402c0df90fffff73189abfff9e97f80a8e6b5fc9802cdbdf2cce1ec8270,
  0xe7a120a5c1cf02f7bfffa4a490cd0dda81feedf5a6da02a5ade491caf7e0000af98cbbecdfe187078bff8df9a089a901a3adbee1b8d804f99fc384f3958303ea9dd136b0f0e50206bd9be288fba9af079481de8296b2a14df5b08ac1c8991de0e3b38895a501e4c39cdbaff0e60ebfc4cb3ff5e8,
  0xff37bc98c082e1e6e20e8fe9f914889292fcaf9899001df6a9a4e2dd808f0cdaf2e2e6ea9b8503f8b1f5e483d58605ad84e7aa9cf78201838ad4e6c0e8800ab896aeeca7d8e045d2b1d30392fffaabbcef8001dd9395cdd2a0a20106f5d1aa9ff1b88701affd96f7de81830be1ebddef820182ec,
  0x188286d49398c0840197f581f5bdeddaa302d088b9b5eef9edc0679ebdfff38c98a00ab9889187f0a0832ea8a3dac583c0810b9099c48480908d02dceea9e0d7d0ee2e92cc86c088af990ab7b1aed8de80860023cccee4d3e090]
def q67 : List Nat := eval% seedRows 256 0 v67 []
def v68 : ℕ := glue [
  0x2db388c690a1b8f0801390f7c1e7d6878f82059c80e59faebff3a004c8ad86ffb6baaa9a05cf828eac9b85e2ca10919ffaa49180828a]
def q68 : List Nat := eval% seedRows 6 0 v68 []
def ps : Array Nat :=
    ([q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,q60,q61,q62,q63,q64,q65,q66,q67,q68].flatten.mergeSort
    (· ≤ ·)).toArray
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
def j16 : JumpBook.Page := ⟨eval% tree ps 10 4096 4352,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j17 : JumpBook.Page := ⟨eval% tree ps 10 4352 4608,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j18 : JumpBook.Page := ⟨eval% tree ps 10 4608 4864,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j19 : JumpBook.Page := ⟨eval% tree ps 10 4864 5120,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j20 : JumpBook.Page := ⟨eval% tree ps 10 5120 5376,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j21 : JumpBook.Page := ⟨eval% tree ps 10 5376 5632,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j22 : JumpBook.Page := ⟨eval% tree ps 10 5632 5888,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j23 : JumpBook.Page := ⟨eval% tree ps 10 5888 6144,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j24 : JumpBook.Page := ⟨eval% tree ps 10 6144 6400,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j25 : JumpBook.Page := ⟨eval% tree ps 10 6400 6656,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j26 : JumpBook.Page := ⟨eval% tree ps 10 6656 6912,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j27 : JumpBook.Page := ⟨eval% tree ps 10 6912 7168,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j28 : JumpBook.Page := ⟨eval% tree ps 10 7168 7424,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j29 : JumpBook.Page := ⟨eval% tree ps 10 7424 7680,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j30 : JumpBook.Page := ⟨eval% tree ps 10 7680 7936,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j31 : JumpBook.Page := ⟨eval% tree ps 10 7936 8066,by decide +kernel⟩
def jumps : JumpBook.Index := (.fork 8823180481 (.fork 200555743 (.fork 12177343 (.fork 1002143 (.fork 109303 (.leaf j0) (.leaf j1)) (.fork 4041361 (.leaf j2) (.leaf j3))) (.fork 62439127 (.fork
    28985503 (.leaf j4) (.leaf j5)) (.fork 112096177 (.leaf j6) (.leaf j7)))) (.fork 1622105077 (.fork 553580543 (.fork 323944447 (.leaf j8) (.leaf j9)) (.fork 950348863 (.leaf j10) (.leaf j11)))
    (.fork 3817485703 (.fork 2482573237 (.leaf j12) (.leaf j13)) (.fork 6099651967 (.leaf j14) (.leaf j15))))) (.fork 374859267967 (.fork 46866893287 (.fork 19910073971 (.fork 13050944383 (.leaf j16)
    (.leaf j17)) (.fork 29431419673 (.leaf j18) (.leaf j19))) (.fork 136348565503 (.fork 78834040573 (.leaf j20) (.leaf j21)) (.fork 218800425247 (.leaf j22) (.leaf j23)))) (.fork 4465414479871 (.fork
    1056563953663 (.fork 607462278271 (.leaf j24) (.leaf j25)) (.fork 2129913577471 (.leaf j26) (.leaf j27))) (.fork 56620553836801 (.fork 12917593868383 (.leaf j28) (.leaf j29)) (.fork
    934125879133417 (.leaf j30) (.leaf j31))))))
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
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h), perm.nodup_iff.mp x.distinct,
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
  have ids : (∏ q ∈ F,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  obtain ⟨a,hled⟩ := s.ledger
  rw [←ids] at hled
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have ps : ∀ q ∈ R ∪ F, q.Prime := fun q hq =>
    (Finset.mem_union.mp hq).elim (pr q) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R F := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := factorBudget ps sep hled hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    exact ⟨by by_contra h; rw [if_neg h] at b; omega,
      two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos (info hp hr h2 hd).1] at b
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
      exact unique hp hq hr h2 (hg p).1 (eq ▸ (hg q).1))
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
  have cV : V.card ≤ F.card := Finset.card_le_card_of_injOn f (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
    exact (Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left
      (fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1)) (by
    intro p hp q hq eq
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 (Finset.mem_filter.mp hp).2
    exact unique (bigR (Finset.mem_filter.mp hp).1) (bigR (Finset.mem_filter.mp hq).1)
      hr h2 (hf p).1 (eq ▸ (hf q).1))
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
  have cV' : V.card ≤ O.length := cV.trans_eq (List.toFinset_card_of_nodup s.distinct)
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
def a34 : GoodTree := ⟨eval% page 256 Seed.v34,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a35 : GoodTree := ⟨eval% page 256 Seed.v35,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a36 : GoodTree := ⟨eval% page 256 Seed.v36,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a37 : GoodTree := ⟨eval% page 256 Seed.v37,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a38 : GoodTree := ⟨eval% page 256 Seed.v38,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a39 : GoodTree := ⟨eval% page 256 Seed.v39,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a40 : GoodTree := ⟨eval% page 256 Seed.v40,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a41 : GoodTree := ⟨eval% page 256 Seed.v41,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a42 : GoodTree := ⟨eval% page 256 Seed.v42,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a43 : GoodTree := ⟨eval% page 256 Seed.v43,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a44 : GoodTree := ⟨eval% page 256 Seed.v44,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a45 : GoodTree := ⟨eval% page 256 Seed.v45,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a46 : GoodTree := ⟨eval% page 256 Seed.v46,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a47 : GoodTree := ⟨eval% page 256 Seed.v47,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a48 : GoodTree := ⟨eval% page 256 Seed.v48,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a49 : GoodTree := ⟨eval% page 256 Seed.v49,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a50 : GoodTree := ⟨eval% page 256 Seed.v50,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a51 : GoodTree := ⟨eval% page 256 Seed.v51,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a52 : GoodTree := ⟨eval% page 256 Seed.v52,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a53 : GoodTree := ⟨eval% page 256 Seed.v53,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a54 : GoodTree := ⟨eval% page 256 Seed.v54,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a55 : GoodTree := ⟨eval% page 256 Seed.v55,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a56 : GoodTree := ⟨eval% page 256 Seed.v56,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a57 : GoodTree := ⟨eval% page 256 Seed.v57,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a58 : GoodTree := ⟨eval% page 256 Seed.v58,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a59 : GoodTree := ⟨eval% page 256 Seed.v59,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a60 : GoodTree := ⟨eval% page 256 Seed.v60,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a61 : GoodTree := ⟨eval% page 256 Seed.v61,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a62 : GoodTree := ⟨eval% page 256 Seed.v62,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a63 : GoodTree := ⟨eval% page 256 Seed.v63,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a64 : GoodTree := ⟨eval% page 256 Seed.v64,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a65 : GoodTree := ⟨eval% page 256 Seed.v65,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a66 : GoodTree := ⟨eval% page 256 Seed.v66,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a67 : GoodTree := ⟨eval% page 256 Seed.v67,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a68 : GoodTree := ⟨eval% page 6 Seed.v68,by decide +kernel⟩
def ix : Index := (.fork 3490848521 (.fork 109929289 (.fork 7422367 (.fork 1049527 (.fork 256421 (.fork 87263 (.fork 18013 (.leaf a0) (.leaf a1)) (.leaf a2)) (.fork 569923 (.leaf a3) (.leaf a4)))
    (.fork 3246451 (.fork 1809523 (.leaf a5) (.leaf a6)) (.fork 5053847 (.leaf a7) (.leaf a8)))) (.fork 39464777 (.fork 21031093 (.fork 15277783 (.fork 10718677 (.leaf a9) (.leaf a10)) (.leaf a11))
    (.fork 28759351 (.leaf a12) (.leaf a13))) (.fork 67682233 (.fork 53482693 (.leaf a14) (.leaf a15)) (.fork 84207763 (.leaf a16) (.leaf a17))))) (.fork 802285591 (.fork 326067017 (.fork 215979979
    (.fork 163703731 (.fork 136273667 (.leaf a18) (.leaf a19)) (.leaf a20)) (.fork 263558401 (.leaf a21) (.leaf a22))) (.fork 511442941 (.fork 421002461 (.leaf a23) (.leaf a24)) (.fork 626469283
    (.leaf a25) (.leaf a26)))) (.fork 1712158501 (.fork 1143666723 (.fork 942924797 (.leaf a27) (.leaf a28)) (.fork 1344732343 (.leaf a29) (.leaf a30))) (.fork 2399135023 (.fork 2045520097 (.leaf a31)
    (.leaf a32)) (.fork 2929359521 (.leaf a33) (.leaf a34)))))) (.fork 115111202743 (.fork 18978359329 (.fork 8588345347 (.fork 6052910551 (.fork 4867730401 (.fork 4158645193 (.leaf a35) (.leaf a36))
    (.leaf a37)) (.fork 7091558207 (.leaf a38) (.leaf a39))) (.fork 12833219401 (.fork 10039487201 (.leaf a40) (.leaf a41)) (.fork 15203294839 (.leaf a42) (.leaf a43)))) (.fork 46767264451 (.fork
    29154990331 (.fork 24483746569 (.leaf a44) (.leaf a45)) (.fork 36789961009 (.leaf a46) (.leaf a47))) (.fork 75427944581 (.fork 57479920513 (.leaf a48) (.leaf a49)) (.fork 95206278289 (.leaf a50)
    (.leaf a51))))) (.fork 1561770590563 (.fork 411192647713 (.fork 239085339817 (.fork 187588285147 (.fork 147307814737 (.leaf a52) (.leaf a53)) (.leaf a54)) (.fork 307039226083 (.leaf a55) (.leaf
    a56))) (.fork 756764123809 (.fork 531979903907 (.leaf a57) (.leaf a58)) (.fork 1045821543961 (.leaf a59) (.leaf a60)))) (.fork 16912277679623 (.fork 4005141339721 (.fork 2417802788857 (.leaf a61)
    (.leaf a62)) (.fork 8010267025087 (.leaf a63) (.leaf a64))) (.fork 206397320273953 (.fork 40793095403521 (.leaf a65) (.leaf a66)) (.fork 145329024355532833 (.leaf a67) (.leaf a68)))))))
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

def remains (O : List ℕ) (w : ℕ) := O.filter (fun c => w%c != 0)

theorem rest : ∀ {O F : List ℕ} {w : ℕ},
    (∀ q ∈ O, Nat.Prime q) → O.Nodup → (w,F) ∈ splits O → remains O w = F
  | [],F,w,pr,nd,sp => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at sp
    simpa [remains] using sp.2.symm
  | c::cs,F,w,pr,nd,sp => by
    obtain ⟨nc,nd'⟩ := List.nodup_cons.mp nd
    have pc := pr c List.mem_cons_self
    have ps : ∀ q ∈ cs, Nat.Prime q := fun q h => pr q (List.mem_cons_of_mem _ h)
    have ncprod : ¬ c ∣ cs.prod := by
      intro hd
      obtain ⟨q,hq,dq⟩ := (_root_.Prime.dvd_prod_iff (Nat.prime_iff.mp pc)).mp hd
      exact nc ((Nat.prime_dvd_prime_iff_eq pc (ps q hq)).mp dq ▸ hq)
    rcases List.mem_append.mp sp with h|h
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      have nv : ¬ c ∣ v := fun d => ncprod (d.trans ⟨G.prod,(split_resources hv).2⟩)
      have m : v%c != 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using nv
      simpa [remains,List.filter_cons,m] using congrArg (List.cons c) (rest ps nd' hv)
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      have hfilter : remains cs (c*v) = remains cs v := by
        apply List.filter_congr
        intro q hq
        have npc : ¬ q ∣ c := fun h => nc (((Nat.prime_dvd_prime_iff_eq (ps q hq) pc).mp h) ▸ hq)
        have iff : q ∣ c*v ↔ q ∣ v := by rw [(ps q hq).dvd_mul]; simp [npc]
        apply Bool.eq_iff_iff.mpr
        simp only [bne_iff_ne]
        simpa only [Nat.dvd_iff_mod_eq_zero] using not_congr iff
      simpa [remains,List.filter_cons,Nat.mul_mod_right] using (hfilter.trans (rest ps nd' hv))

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
    (sub : O ⊆ U) (nd : O.Nodup) (positive : ∀ q ∈ O,0<q) (sp : (w,F) ∈ splits O)
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : p.Prime) (lo : low≤p) (hi : p<H) (nf : p∉fixed)
    (limit : H ≤ levels.cap (fold tag start O)) (bitOn : (fold tag start O).testBit b=true) :
    ∃ x ∈ tree.items, x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit b=true := by
  obtain ⟨S,hs,prod,len⟩ := Ambient.picked sp
  have su : S ⊆ U := fun q h => sub (hs.subset h)
  obtain ⟨V,perm,subV⟩ := (hs.nodup nd).subperm su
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
  cover : ∀ {O F : List ℕ} {w p i b H : ℕ}, O.Nodup → O ⊆ t.reserves → (∀q ∈ O,0<q) →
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
  · intro O F w p i b H nd sub pos sp ip eq pr lo hi nf lim bit
    exact mask_cover valid hm first all sub nd pos sp ip eq pr lo hi nf lim bit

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
  let qs := (tags.toList.mergeSort (fun a b => a.1≤b.1)).toArray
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

/-! An odd prime can fund the successors of at most one remaining support prime. -/
namespace BudgetWalk
theorem oneUse {R : Finset ℕ} {O : List ℕ} {N A B : ℕ} (s : Feasible R O N A B)
    {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (pr : r.Prime) (odd : r≠2)
    (dp : r ∣ p+1) (dq : r ∣ q+1) : p=q := by
  classical
  let F := O.toFinset
  have ids : (∏ z ∈ F,z)=O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  obtain ⟨a,ledger⟩ := s.ledger
  rw [←ids] at ledger
  have ps : ∀ z ∈ R ∪ F,z.Prime := fun z h =>
    (Finset.mem_union.mp h).elim (fun h => (s.primes z h).1) (fun h => s.reserves z (List.mem_toFinset.mp h))
  have separate : Disjoint R F := Finset.disjoint_left.mpr (fun z hR hF => s.free z (List.mem_toFinset.mp hF) hR)
  have budget := factorBudget ps separate ledger pr odd
  have dp' : 1 ≤ (p+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dp
  have dq' : 1 ≤ (q+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dq
  by_contra ne
  have sub : ({p,q}:Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ => (z+1).factorization r) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at le
  split at budget <;> omega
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
  decide (d.x≠d.y ∧ d.reserve∈O ∧ d.reserve≠2 ∧ d.reserve∣d.x+1 ∧ d.reserve∣d.y+1) &&
  entry b c H d.x d.saving && entry b c H d.y d.saving

theorem missing {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {d : Pair}
    (s : Feasible R O N A B) (h : good b c H O d=true) :
    ∃ a∈active c.b c.cutoff H b.book,a.p∉R ∧ a.p∈ends d ∧ d.saving≤chargeFee a := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ne,rm,odd,rx,ry⟩,ex⟩,ey⟩ := h
  by_cases x : d.x∈R
  · obtain ⟨a,mem,ea,amt⟩ := member ey
    exact ⟨a,mem,ea ▸ (fun hy => ne (oneUse s x hy (s.reserves _ rm) odd rx ry)),by simp [ends,ea],amt⟩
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
    c.picks.all (pickedOK board c L t O next)))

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
  obtain ⟨⟨⟨⟨bounds,bit⟩,short⟩,nums⟩,tested⟩ := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
  obtain ⟨idx,lo,limit,lv,vu⟩ := bounds
  rw [range_eq ok idx (by decide : 0<3) (by decide : 1<3)] at nums
  have u4 : 4≤U := Nat.le_add_right 4 _
  have uH : U≤H := by dsimp only [H]; omega
  have high : 5≤H := by dsimp only [H]; omega
  have sub : O ⊆ board.reserves := ok.names ▸ board.tags.covered bit
  have lookup {q w i : ℕ} {F : List ℕ} (hq : q ∈ R) (hh : q<H)
      (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : q+1=2^i*w) :=
    ok.cover s.distinct sub (fun q h => (s.reserves q h).pos) sp ip eq (s.primes q hq).1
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
  rw [rest s.reserves s.distinct sp] at yes
  exact children _ _ _ yes.2 _ after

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
          if let some r := O.find? (fun q => g%q==0) then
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
      if acc.count+child.count ≤ cap then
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


def k0 : Key := ⟨8192,69,[8191,1663,523,127,73,751,3967]⟩
def c0 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p0 : Market.Rebate.Parts := eval% proposeParts k0 c0
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass0 : Market.Rebate.Checked pool (cache c0) p0 := verifyParts _ _
theorem h0 : Dead k0.N k0.t k0.O := stitch _ c0 p0 nilClosed pass0
def k1 : Key := ⟨1034,43,[1033,127,73,3,103,991]⟩
def c1 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1 : Market.Rebate.Parts := eval% proposeParts k1 c1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1 : Market.Rebate.Checked pool (cache c1) p1 := verifyParts _ _
theorem h1 : Dead k1.N k1.t k1.O := stitch _ c1 p1 nilClosed pass1
def k2 : Key := ⟨131072,74,[131071,6091,823,11,31,47,73,8191]⟩
def c2 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p2 : Market.Rebate.Parts := eval% proposeParts k2 c2
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass2 : Market.Rebate.Checked pool (cache c2) p2 := verifyParts _ _
theorem h2 : Dead k2.N k2.t k2.O := stitch _ c2 p2 nilClosed pass2
def k3 : Key := ⟨1524,42,[1523,73,47,31,11,823]⟩
def c3 : List Key := [k2]
set_option maxRecDepth 131072 in
noncomputable def p3 : Market.Rebate.Parts := eval% proposeParts k3 c3
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass3 : Market.Rebate.Checked pool (cache c3) p3 := verifyParts _ _
theorem h3 : Dead k3.N k3.t k3.O := stitch _ c3 p3 (pushClosed h2 nilClosed) pass3
def k4 : Key := ⟨16382,81,[16381,6143,751,11,73,127,7933,13183]⟩
def c4 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p4 : Market.Rebate.Parts := eval% proposeParts k4 c4
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass4 : Market.Rebate.Checked pool (cache c4) p4 := verifyParts _ _
theorem h4 : Dead k4.N k4.t k4.O := stitch _ c4 p4 nilClosed pass4
def k5 : Key := ⟨9344,80,[9343,7933,127,11,103,751,6143,8191]⟩
def c5 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p5 : Market.Rebate.Parts := eval% proposeParts k5 c5
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass5 : Market.Rebate.Checked pool (cache c5) p5 := verifyParts _ _
theorem h5 : Dead k5.N k5.t k5.O := stitch _ c5 p5 nilClosed pass5
def k6 : Key := ⟨9344,72,[9343,7933,127,11,3,103,6007,8191]⟩
def c6 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p6 : Market.Rebate.Parts := eval% proposeParts k6 c6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass6 : Market.Rebate.Checked pool (cache c6) p6 := verifyParts _ _
theorem h6 : Dead k6.N k6.t k6.O := stitch _ c6 p6 nilClosed pass6
def k7 : Key := ⟨8192,76,[8191,6143,127,73,11,103,6007,7933]⟩
def c7 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p7 : Market.Rebate.Parts := eval% proposeParts k7 c7
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass7 : Market.Rebate.Checked pool (cache c7) p7 := verifyParts _ _
theorem h7 : Dead k7.N k7.t k7.O := stitch _ c7 p7 nilClosed pass7
def k8 : Key := ⟨6008,51,[6007,103,3,11,73,127,3967]⟩
def c8 : List Key := [k6,k7]
set_option maxRecDepth 131072 in
noncomputable def p8 : Market.Rebate.Parts := eval% proposeParts k8 c8
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass8 : Market.Rebate.Checked pool (cache c8) p8 := verifyParts _ _
theorem h8 : Dead k8.N k8.t k8.O := stitch _ c8 p8 (pushClosed h6 (pushClosed h7 nilClosed)) pass8
def k9 : Key := ⟨2112,47,[2111,127,73,31,103,751]⟩
def c9 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p9 : Market.Rebate.Parts := eval% proposeParts k9 c9
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass9 : Market.Rebate.Checked pool (cache c9) p9 := verifyParts _ _
theorem h9 : Dead k9.N k9.t k9.O := stitch _ c9 p9 nilClosed pass9
def k10 : Key := ⟨131072,74,[131071,751,103,11,31,73,1523,16381]⟩
def c10 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p10 : Market.Rebate.Parts := eval% proposeParts k10 c10
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass10 : Market.Rebate.Checked pool (cache c10) p10 := verifyParts _ _
theorem h10 : Dead k10.N k10.t k10.O := stitch _ c10 p10 nilClosed pass10
def k11 : Key := ⟨752,41,[751,103,3,11,31,73,127]⟩
def c11 : List Key := [k4,k5,k8,k9,k10]
set_option maxRecDepth 131072 in
noncomputable def p11 : Market.Rebate.Parts := eval% proposeParts k11 c11
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass11 : Market.Rebate.Checked pool (cache c11) p11 := verifyParts _ _
theorem h11 : Dead k11.N k11.t k11.O := stitch _ c11 p11 (pushClosed h4 (pushClosed h5 (pushClosed h8 (pushClosed h9 (pushClosed h10 nilClosed))))) pass11
def k12 : Key := ⟨3968,45,[3967,127,73,47,11,617]⟩
def c12 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p12 : Market.Rebate.Parts := eval% proposeParts k12 c12
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass12 : Market.Rebate.Checked pool (cache c12) p12 := verifyParts _ _
theorem h12 : Dead k12.N k12.t k12.O := stitch _ c12 p12 nilClosed pass12
def k13 : Key := ⟨9008,56,[9007,103,11,31,73,127,8191]⟩
def c13 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p13 : Market.Rebate.Parts := eval% proposeParts k13 c13
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass13 : Market.Rebate.Checked pool (cache c13) p13 := verifyParts _ _
theorem h13 : Dead k13.N k13.t k13.O := stitch _ c13 p13 nilClosed pass13
def k14 : Key := ⟨128,37,[127,73,47,31,11,3,103]⟩
def c14 : List Key := [k1,k3,k11,k12,k13]
set_option maxRecDepth 131072 in
noncomputable def p14 : Market.Rebate.Parts := eval% proposeParts k14 c14
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass14 : Market.Rebate.Checked pool (cache c14) p14 := verifyParts _ _
theorem h14 : Dead k14.N k14.t k14.O := stitch _ c14 p14 (pushClosed h1 (pushClosed h3 (pushClosed h11 (pushClosed h12 (pushClosed h13 nilClosed))))) pass14
def k15 : Key := ⟨1532,52,[1531,571,37,127,487,751]⟩
def c15 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p15 : Market.Rebate.Parts := eval% proposeParts k15 c15
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass15 : Market.Rebate.Checked pool (cache c15) p15 := verifyParts _ _
theorem h15 : Dead k15.N k15.t k15.O := stitch _ c15 p15 nilClosed pass15
def k16 : Key := ⟨488,43,[487,127,11,13,37,47,191]⟩
def c16 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p16 : Market.Rebate.Parts := eval% proposeParts k16 c16
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass16 : Market.Rebate.Checked pool (cache c16) p16 := verifyParts _ _
theorem h16 : Dead k16.N k16.t k16.O := stitch _ c16 p16 nilClosed pass16
def k17 : Key := ⟨128,34,[127,3,11,13,37,47,61]⟩
def c17 : List Key := [k15,k16]
set_option maxRecDepth 131072 in
noncomputable def p17 : Market.Rebate.Parts := eval% proposeParts k17 c17
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass17 : Market.Rebate.Checked pool (cache c17) p17 := verifyParts _ _
theorem h17 : Dead k17.N k17.t k17.O := stitch _ c17 p17 (pushClosed h15 (pushClosed h16 nilClosed)) pass17
def k18 : Key := ⟨752,44,[751,383,37,11,103,487]⟩
def c18 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p18 : Market.Rebate.Parts := eval% proposeParts k18 c18
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass18 : Market.Rebate.Checked pool (cache c18) p18 := verifyParts _ _
theorem h18 : Dead k18.N k18.t k18.O := stitch _ c18 p18 nilClosed pass18
def k19 : Key := ⟨752,40,[751,103,11,37,61,191]⟩
def c19 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p19 : Market.Rebate.Parts := eval% proposeParts k19 c19
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass19 : Market.Rebate.Checked pool (cache c19) p19 := verifyParts _ _
theorem h19 : Dead k19.N k19.t k19.O := stitch _ c19 p19 nilClosed pass19
def k20 : Key := ⟨104,30,[103,3,11,37,47,61]⟩
def c20 : List Key := [k18,k19]
set_option maxRecDepth 131072 in
noncomputable def p20 : Market.Rebate.Parts := eval% proposeParts k20 c20
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass20 : Market.Rebate.Checked pool (cache c20) p20 := verifyParts _ _
theorem h20 : Dead k20.N k20.t k20.O := stitch _ c20 p20 (pushClosed h18 (pushClosed h19 nilClosed)) pass20
def k21 : Key := ⟨488,31,[487,47,13,11,3,73]⟩
def c21 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p21 : Market.Rebate.Parts := eval% proposeParts k21 c21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass21 : Market.Rebate.Checked pool (cache c21) p21 := verifyParts _ _
theorem h21 : Dead k21.N k21.t k21.O := stitch _ c21 p21 nilClosed pass21
def k22 : Key := ⟨8192,53,[8191,383,47,13,11,73,1951]⟩
def c22 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p22 : Market.Rebate.Parts := eval% proposeParts k22 c22
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass22 : Market.Rebate.Checked pool (cache c22) p22 := verifyParts _ _
theorem h22 : Dead k22.N k22.t k22.O := stitch _ c22 p22 nilClosed pass22
def k23 : Key := ⟨8192,50,[8191,61,47,13,11,73,1531]⟩
def c23 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p23 : Market.Rebate.Parts := eval% proposeParts k23 c23
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass23 : Market.Rebate.Checked pool (cache c23) p23 := verifyParts _ _
theorem h23 : Dead k23.N k23.t k23.O := stitch _ c23 p23 nilClosed pass23
def k24 : Key := ⟨384,35,[383,61,47,13,11,73]⟩
def c24 : List Key := [k22,k23]
set_option maxRecDepth 131072 in
noncomputable def p24 : Market.Rebate.Parts := eval% proposeParts k24 c24
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass24 : Market.Rebate.Checked pool (cache c24) p24 := verifyParts _ _
theorem h24 : Dead k24.N k24.t k24.O := stitch _ c24 p24 (pushClosed h22 (pushClosed h23 nilClosed)) pass24
def k25 : Key := ⟨74,28,[73,3,11,13,47,61]⟩
def c25 : List Key := [k21,k24]
set_option maxRecDepth 131072 in
noncomputable def p25 : Market.Rebate.Parts := eval% proposeParts k25 c25
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass25 : Market.Rebate.Checked pool (cache c25) p25 := verifyParts _ _
theorem h25 : Dead k25.N k25.t k25.O := stitch _ c25 p25 (pushClosed h21 (pushClosed h24 nilClosed)) pass25
def k26 : Key := ⟨48,26,[3,11,13,31,37,47]⟩
def c26 : List Key := [k0,k14,k17,k20,k25]
set_option maxRecDepth 131072 in
noncomputable def p26 : Market.Rebate.Parts := eval% proposeParts k26 c26
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass26 : Market.Rebate.Checked pool (cache c26) p26 := verifyParts _ _
theorem h26 : Dead k26.N k26.t k26.O := stitch _ c26 p26 (pushClosed h0 (pushClosed h14 (pushClosed h17 (pushClosed h20 (pushClosed h25 nilClosed))))) pass26
theorem root : Dead 48 26 [3,11,13,31,37,47] := h26
end BudgetWalk.Literal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2.H2 := by
  intro Q hQ ld lo hi
  have hO : [3,11,13,31,37,47].prod = 23126961 := by decide
  apply BudgetWalk.Literal.root Q
  refine ⟨fun q hq => ⟨(hQ q hq).1, by have := (hQ q hq).2.1; omega⟩, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro q hq hR
    have := (hQ q hR).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · intro q hq hR
    obtain ⟨_, h47, h137, h547⟩ := hQ q hR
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
