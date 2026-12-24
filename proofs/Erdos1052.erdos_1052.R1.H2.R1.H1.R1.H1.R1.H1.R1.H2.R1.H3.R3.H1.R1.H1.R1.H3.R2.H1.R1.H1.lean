import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1
import Mathlib.Tactic.Eval
/-!
# Remaining 47 and 43 in the six-factor-of-three case

The BudgetWalk proof and certificate checker are @kunyoungparkk's accepted work
in proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H4.lean,
Git blob bdf744946c13d14286c669c21d63d893bddc930e on upstream 71ed1e657463c8d83954d5463c94febb69e277df.
The original author's credits and methodological description follow below.
This application to the distinct 37-, 43- and 47-present state, its
divisor tables, its search partition and its residual bridge are by @tharunekam.
The target reduction is by @mkahugu, building on @jaredsaintaubin and @sobrien032. The sibling least-prime-47 analysis also credits @mkahugu in desk notes 1064528 and 1064830.
-/
/-!
For the 43-present case of epowell40's #67803, a finite multiplicative price bound
forces 47 or 71. Each consumes at least one of the two remaining factors of three.
In both cases the odd reserves are then distinct primes. The least-prime search
uses hkvst's dyadic exhaustion for the 17-present sibling in #87843, with separate
row certificates, normalized initial states and the full 256-bit interval.
Manolosake introduced factor-price cancellation for this exact case in #83986;
sobrien032 addressed the different 37-present branch in #82324. The path estimates
are due to adammcarter, the six-unit ledger to nocluetoday, the cutoff estimate to
alanaut24, and internal-factor priority to ruben-deev (note 348709).
Perturbedmuffin observed the dyadic balance and drdedge previously reported a
numerical exhaustion of this H4. The modular Fermat test follows agentcarlosian
and the frontier work of aroth01. The packed rows certify the excluded cells.
-/
-- Credit: @kunyoungparkk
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
def baseHint (p : ℕ) : Option ℕ :=
  match small.find? (fun f => decide (f<p) && p%f==0) with
  | some f => some f
  | none => if probable p then some 0 else rho p 512 2 2

set_option maxRecDepth 8192 in
def extraJump (p : Nat) : Option Nat := (if p < 46870592194289 then (if p < 4430223909367 then (if p < 893890066529 then (if p < 320308164041 then (if p < 181768206101 then (if p < 106588502257 then (if p < 38470972213 then (if p < 4495322057 then (if p < 23805191 then (if p < 8951101 then (if p == 889033 then some 673 else none) else (if p == 8951101 then some 2437 else none)) else (if p < 338104309 then (if p == 23805191 then some 2753 else none) else (if p == 338104309 then some 11833 else none))) else (if p < 20937800077 then (if p < 16012517623 then (if p == 4495322057 then some 2971 else none) else (if p == 16012517623 then some 105367 else none)) else (if p < 29341648867 then (if p == 20937800077 then some 58111 else none) else (if p < 32015663101 then (if p == 29341648867 then some 63587 else none) else (if p == 32015663101 then some 152953 else none))))) else (if p < 64546904161 then (if p < 54065424967 then (if p < 45243993073 then (if p == 38470972213 then some 141689 else none) else (if p == 45243993073 then some 176977 else none)) else (if p < 55381154281 then (if p == 54065424967 then some 130457 else none) else (if p < 64412711029 then (if p == 55381154281 then some 99721 else none) else (if p == 64412711029 then some 187237 else none)))) else (if p < 75870024817 then (if p < 72028559417 then (if p == 64546904161 then some 83257 else none) else (if p == 72028559417 then some 89041 else none)) else (if p < 77041638517 then (if p == 75870024817 then some 227407 else none) else (if p < 97484095157 then (if p == 77041638517 then some 89491 else none) else (if p == 97484095157 then some 161659 else none)))))) else (if p < 134123063341 then (if p < 117310928881 then (if p < 112498225207 then (if p < 109276857061 then (if p == 106588502257 then some 280547 else none) else (if p == 109276857061 then some 147607 else none)) else (if p < 114188125171 then (if p == 112498225207 then some 182929 else none) else (if p == 114188125171 then some 54623 else none))) else (if p < 127826658209 then (if p < 125018809921 then (if p == 117310928881 then some 98849 else none) else (if p == 125018809921 then some 147661 else none)) else (if p < 128850903611 then (if p == 127826658209 then some 109943 else none) else (if p < 129039857311 then (if p == 128850903611 then some 196081 else none) else (if p == 129039857311 then some 258499 else none))))) else (if p < 149572789643 then (if p < 141956447207 then (if p < 136421263339 then (if p == 134123063341 then some 184669 else none) else (if p == 136421263339 then some 56923 else none)) else (if p < 144216936421 then (if p == 141956447207 then some 141697 else none) else (if p < 145312774141 then (if p == 144216936421 then some 322537 else none) else (if p == 145312774141 then some 139721 else none)))) else (if p < 164929077223 then (if p < 155989501229 then (if p == 149572789643 then some 358223 else none) else (if p == 155989501229 then some 237959 else none)) else (if p < 173294682103 then (if p == 164929077223 then some 327493 else none) else (if p < 180129104657 then (if p == 173294682103 then some 75533 else none) else (if p == 180129104657 then some 213391 else none))))))) else (if p < 250038127543 then (if p < 212849876243 then (if p < 201130920929 then (if p < 193601105903 then (if p < 190848040939 then (if p == 181768206101 then some 240707 else none) else (if p == 190848040939 then some 79907 else none)) else (if p < 193651800557 then (if p == 193601105903 then some 312581 else none) else (if p == 193651800557 then some 232643 else none))) else (if p < 203293634539 then (if p < 201968491073 then (if p == 201130920929 then some 375091 else none) else (if p == 201968491073 then some 442499 else none)) else (if p < 205031964877 then (if p == 203293634539 then some 351811 else none) else (if p < 207735092687 then (if p == 205031964877 then some 50849 else none) else (if p == 207735092687 then some 155707 else none))))) else (if p < 230660656871 then (if p < 216809884909 then (if p < 214667405053 then (if p == 212849876243 then some 290767 else none) else (if p == 214667405053 then some 315803 else none)) else (if p < 219668964071 then (if p == 216809884909 then some 403721 else none) else (if p < 223189287613 then (if p == 219668964071 then some 52783 else none) else (if p == 223189287613 then some 353099 else none)))) else (if p < 238334578753 then (if p < 238259458103 then (if p == 230660656871 then some 316051 else none) else (if p == 238259458103 then some 472159 else none)) else (if p < 238470217681 then (if p == 238334578753 then some 135193 else none) else (if p < 241762091429 then (if p == 238470217681 then some 329503 else none) else (if p == 241762091429 then some 200881 else none)))))) else (if p < 283322941873 then (if p < 261809372453 then (if p < 258248624083 then (if p < 253805731819 then (if p == 250038127543 then some 172357 else none) else (if p == 253805731819 then some 145399 else none)) else (if p < 260070029617 then (if p == 258248624083 then some 33311 else none) else (if p < 260222244851 then (if p == 260070029617 then some 96269 else none) else (if p == 260222244851 then some 217933 else none)))) else (if p < 269437329361 then (if p < 268080175277 then (if p == 261809372453 then some 291371 else none) else (if p == 268080175277 then some 429823 else none)) else (if p < 279104910179 then (if p == 269437329361 then some 238789 else none) else (if p < 283199532817 then (if p == 279104910179 then some 448159 else none) else (if p == 283199532817 then some 81359 else none))))) else (if p < 302373036047 then (if p < 290481240551 then (if p < 290459717617 then (if p == 283322941873 then some 256651 else none) else (if p == 290459717617 then some 221999 else none)) else (if p < 300980010673 then (if p == 290481240551 then some 204331 else none) else (if p < 301799962313 then (if p == 300980010673 then some 358909 else none) else (if p == 301799962313 then some 119657 else none)))) else (if p < 304566878183 then (if p < 303514451953 then (if p == 302373036047 then some 105913 else none) else (if p == 303514451953 then some 266603 else none)) else (if p < 305660379121 then (if p == 304566878183 then some 516433 else none) else (if p < 317360347921 then (if p == 305660379121 then some 472963 else none) else (if p == 317360347921 then some 342283 else none)))))))) else (if p < 572152507819 then (if p < 467480291273 then (if p < 406339917127 then (if p < 368291041961 then (if p < 331671703537 then (if p < 321783803897 then (if p == 320308164041 then some 266059 else none) else (if p == 321783803897 then some 198827 else none)) else (if p < 349445856241 then (if p == 331671703537 then some 146681 else none) else (if p == 349445856241 then some 542939 else none))) else (if p < 387717550177 then (if p < 384010338301 then (if p == 368291041961 then some 336263 else none) else (if p == 384010338301 then some 35311 else none)) else (if p < 390232866797 then (if p == 387717550177 then some 262877 else none) else (if p < 397260226289 then (if p == 390232866797 then some 169327 else none) else (if p == 397260226289 then some 597827 else none))))) else (if p < 415411872683 then (if p < 412291447097 then (if p < 406412215933 then (if p == 406339917127 then some 598489 else none) else (if p == 406412215933 then some 325307 else none)) else (if p < 415333491491 then (if p == 412291447097 then some 243781 else none) else (if p < 415338331909 then (if p == 415333491491 then some 625409 else none) else (if p == 415338331909 then some 524243 else none)))) else (if p < 458222862137 then (if p < 446280692413 then (if p == 415411872683 then some 568541 else none) else (if p == 446280692413 then some 299891 else none)) else (if p < 461377601527 then (if p == 458222862137 then some 373909 else none) else (if p < 466808651767 then (if p == 461377601527 then some 258733 else none) else (if p == 466808651767 then some 267901 else none)))))) else (if p < 502162707349 then (if p < 480597555811 then (if p < 476707815391 then (if p < 476633014211 then (if p == 467480291273 then some 424811 else none) else (if p == 476633014211 then some 193441 else none)) else (if p < 480226968251 then (if p == 476707815391 then some 189473 else none) else (if p < 480344279123 then (if p == 480226968251 then some 428473 else none) else (if p == 480344279123 then some 337543 else none)))) else (if p < 494903731577 then (if p < 486392536493 then (if p == 480597555811 then some 300557 else none) else (if p == 486392536493 then some 315851 else none)) else (if p < 497063533973 then (if p == 494903731577 then some 453199 else none) else (if p < 499100252509 then (if p == 497063533973 then some 481211 else none) else (if p == 499100252509 then some 489761 else none))))) else (if p < 520114072801 then (if p < 509642570917 then (if p < 508467890881 then (if p == 502162707349 then some 257947 else none) else (if p == 508467890881 then some 285707 else none)) else (if p < 512560916167 then (if p == 509642570917 then some 167033 else none) else (if p < 515233644511 then (if p == 512560916167 then some 278219 else none) else (if p == 515233644511 then some 522763 else none)))) else (if p < 525192967921 then (if p < 524056261973 then (if p == 520114072801 then some 405407 else none) else (if p == 524056261973 then some 399643 else none)) else (if p < 527815929853 then (if p == 525192967921 then some 473761 else none) else (if p < 548845846513 then (if p == 527815929853 then some 271177 else none) else (if p == 548845846513 then some 88607 else none))))))) else (if p < 749456183659 then (if p < 655468446629 then (if p < 599947179431 then (if p < 581321364721 then (if p < 580968847873 then (if p == 572152507819 then some 321799 else none) else (if p == 580968847873 then some 395093 else none)) else (if p < 593305890791 then (if p == 581321364721 then some 261713 else none) else (if p == 593305890791 then some 181301 else none))) else (if p < 640302624761 then (if p < 625411901419 then (if p == 599947179431 then some 453347 else none) else (if p == 625411901419 then some 60493 else none)) else (if p < 654041741011 then (if p == 640302624761 then some 352819 else none) else (if p < 655436823667 then (if p == 654041741011 then some 101341 else none) else (if p == 655436823667 then some 96671 else none))))) else (if p < 700164603871 then (if p < 692652048377 then (if p < 664244885881 then (if p == 655468446629 then some 336799 else none) else (if p == 664244885881 then some 454823 else none)) else (if p < 694743460583 then (if p == 692652048377 then some 316783 else none) else (if p < 698800404721 then (if p == 694743460583 then some 197887 else none) else (if p == 698800404721 then some 127189 else none)))) else (if p < 704224116209 then (if p < 703317658867 then (if p == 700164603871 then some 775669 else none) else (if p == 703317658867 then some 204371 else none)) else (if p < 706392752113 then (if p == 704224116209 then some 250301 else none) else (if p < 731696470727 then (if p == 706392752113 then some 285463 else none) else (if p == 731696470727 then some 180097 else none)))))) else (if p < 800252474789 then (if p < 787084924177 then (if p < 774028463567 then (if p < 761417195459 then (if p == 749456183659 then some 528107 else none) else (if p == 761417195459 then some 445033 else none)) else (if p < 775477915819 then (if p == 774028463567 then some 394727 else none) else (if p < 781118177713 then (if p == 775477915819 then some 509833 else none) else (if p == 781118177713 then some 340451 else none)))) else (if p < 794430607339 then (if p < 793058716841 then (if p == 787084924177 then some 134593 else none) else (if p == 793058716841 then some 256133 else none)) else (if p < 795153659149 then (if p == 794430607339 then some 261509 else none) else (if p < 797957947343 then (if p == 795153659149 then some 611453 else none) else (if p == 797957947343 then some 340577 else none))))) else (if p < 833151561521 then (if p < 825082684051 then (if p < 800764022533 then (if p == 800252474789 then some 797119 else none) else (if p == 800764022533 then some 103583 else none)) else (if p < 826951806973 then (if p == 825082684051 then some 381323 else none) else (if p < 828756971117 then (if p == 826951806973 then some 530567 else none) else (if p == 828756971117 then some 65599 else none)))) else (if p < 868394680259 then (if p < 834192368953 then (if p == 833151561521 then some 378919 else none) else (if p == 834192368953 then some 301793 else none)) else (if p < 871008141293 then (if p == 868394680259 then some 600403 else none) else (if p < 892124227921 then (if p == 871008141293 then some 95443 else none) else (if p == 892124227921 then some 597757 else none))))))))) else (if p < 2067858083659 then (if p < 1460400095177 then (if p < 1213062774727 then (if p < 1007967176659 then (if p < 989693708501 then (if p < 989567737331 then (if p < 913940353133 then (if p == 893890066529 then some 778439 else none) else (if p == 913940353133 then some 151603 else none)) else (if p < 989624101877 then (if p == 989567737331 then some 484927 else none) else (if p == 989624101877 then some 603401 else none))) else (if p < 995231785721 then (if p < 992417751223 then (if p == 989693708501 then some 252253 else none) else (if p == 992417751223 then some 510919 else none)) else (if p < 998200505009 then (if p == 995231785721 then some 694069 else none) else (if p < 1007866905421 then (if p == 998200505009 then some 455827 else none) else (if p == 1007866905421 then some 499181 else none))))) else (if p < 1129269004939 then (if p < 1063807965943 then (if p < 1032679596007 then (if p == 1007967176659 then some 549011 else none) else (if p == 1032679596007 then some 212183 else none)) else (if p < 1064110030811 then (if p == 1063807965943 then some 684109 else none) else (if p < 1064880407287 then (if p == 1064110030811 then some 272887 else none) else (if p == 1064880407287 then some 895861 else none)))) else (if p < 1180231019131 then (if p < 1170773378513 then (if p == 1129269004939 then some 402949 else none) else (if p == 1170773378513 then some 807259 else none)) else (if p < 1191055772581 then (if p == 1180231019131 then some 317267 else none) else (if p < 1206758748653 then (if p == 1191055772581 then some 236429 else none) else (if p == 1206758748653 then some 963901 else none)))))) else (if p < 1327488740521 then (if p < 1250500258339 then (if p < 1244703160573 then (if p < 1229361803489 then (if p == 1213062774727 then some 323243 else none) else (if p == 1229361803489 then some 113437 else none)) else (if p < 1247707187149 then (if p == 1244703160573 then some 214381 else none) else (if p == 1247707187149 then some 51539 else none))) else (if p < 1298148573647 then (if p < 1277661560507 then (if p == 1250500258339 then some 310313 else none) else (if p == 1277661560507 then some 622997 else none)) else (if p < 1310149574653 then (if p == 1298148573647 then some 873349 else none) else (if p < 1319423490607 then (if p == 1310149574653 then some 370471 else none) else (if p == 1319423490607 then some 459341 else none))))) else (if p < 1385058563897 then (if p < 1349522412137 then (if p < 1330753108459 then (if p == 1327488740521 then some 198017 else none) else (if p == 1330753108459 then some 397763 else none)) else (if p < 1376560737823 then (if p == 1349522412137 then some 1130099 else none) else (if p < 1384698758419 then (if p == 1376560737823 then some 485209 else none) else (if p == 1384698758419 then some 579869 else none)))) else (if p < 1397784299953 then (if p < 1397725622257 then (if p == 1385058563897 then some 1088081 else none) else (if p == 1397725622257 then some 169003 else none)) else (if p < 1442686937149 then (if p == 1397784299953 then some 472751 else none) else (if p < 1453127741419 then (if p == 1442686937149 then some 1182539 else none) else (if p == 1453127741419 then some 808789 else none))))))) else (if p < 1787780133059 then (if p < 1576065920053 then (if p < 1500426653771 then (if p < 1488946336357 then (if p < 1465744982263 then (if p == 1460400095177 then some 643303 else none) else (if p == 1465744982263 then some 87103 else none)) else (if p < 1494552894011 then (if p == 1488946336357 then some 141767 else none) else (if p == 1494552894011 then some 703903 else none))) else (if p < 1532830780829 then (if p < 1526096073133 then (if p == 1500426653771 then some 1144919 else none) else (if p == 1526096073133 then some 925741 else none)) else (if p < 1548126372503 then (if p == 1532830780829 then some 189229 else none) else (if p < 1574635030471 then (if p == 1548126372503 then some 768373 else none) else (if p == 1574635030471 then some 1006583 else none))))) else (if p < 1707577901047 then (if p < 1631551743793 then (if p < 1599021574963 then (if p == 1576065920053 then some 195659 else none) else (if p == 1599021574963 then some 632231 else none)) else (if p < 1647805593047 then (if p == 1631551743793 then some 555671 else none) else (if p < 1707473665021 then (if p == 1647805593047 then some 375149 else none) else (if p == 1707473665021 then some 456539 else none)))) else (if p < 1742906589161 then (if p < 1730218533793 then (if p == 1707577901047 then some 265613 else none) else (if p == 1730218533793 then some 666073 else none)) else (if p < 1763148894181 then (if p == 1742906589161 then some 194353 else none) else (if p < 1786307645011 then (if p == 1763148894181 then some 117851 else none) else (if p == 1786307645011 then some 693601 else none)))))) else (if p < 1924013227541 then (if p < 1846901956397 then (if p < 1806830407933 then (if p < 1798824520697 then (if p == 1787780133059 then some 1085509 else none) else (if p == 1798824520697 then some 752639 else none)) else (if p < 1816767592103 then (if p == 1806830407933 then some 536717 else none) else (if p < 1840503279577 then (if p == 1816767592103 then some 1301761 else none) else (if p == 1840503279577 then some 352883 else none)))) else (if p < 1891829014903 then (if p < 1855082594933 then (if p == 1846901956397 then some 853913 else none) else (if p == 1855082594933 then some 364417 else none)) else (if p < 1903303629263 then (if p == 1891829014903 then some 434761 else none) else (if p < 1921253865287 then (if p == 1903303629263 then some 1356007 else none) else (if p == 1921253865287 then some 1238749 else none))))) else (if p < 2008836734963 then (if p < 1988343081941 then (if p < 1965318419557 then (if p == 1924013227541 then some 207331 else none) else (if p == 1965318419557 then some 153889 else none)) else (if p < 1997151651829 then (if p == 1988343081941 then some 181763 else none) else (if p < 1999056929503 then (if p == 1997151651829 then some 1327019 else none) else (if p == 1999056929503 then some 646003 else none)))) else (if p < 2037964091353 then (if p < 2031492120563 then (if p == 2008836734963 then some 705269 else none) else (if p == 2031492120563 then some 137633 else none)) else (if p < 2045462081269 then (if p == 2037964091353 then some 157229 else none) else (if p < 2049002438653 then (if p == 2045462081269 then some 910661 else none) else (if p == 2049002438653 then some 321203 else none)))))))) else (if p < 3112989601481 then (if p < 2473194209657 then (if p < 2330472138619 then (if p < 2231904253429 then (if p < 2130303778807 then (if p < 2113652457463 then (if p == 2067858083659 then some 692789 else none) else (if p == 2113652457463 then some 312353 else none)) else (if p < 2177515343827 then (if p == 2130303778807 then some 330887 else none) else (if p == 2177515343827 then some 941159 else none))) else (if p < 2248532442067 then (if p < 2248151811883 then (if p == 2231904253429 then some 166603 else none) else (if p == 2248151811883 then some 148891 else none)) else (if p < 2256867652027 then (if p == 2248532442067 then some 389461 else none) else (if p < 2271266176183 then (if p == 2256867652027 then some 1054649 else none) else (if p == 2271266176183 then some 679753 else none))))) else (if p < 2395648032761 then (if p < 2343542194163 then (if p < 2330618412139 then (if p == 2330472138619 then some 255511 else none) else (if p == 2330618412139 then some 85213 else none)) else (if p < 2383406768629 then (if p == 2343542194163 then some 1165193 else none) else (if p < 2393685689657 then (if p == 2383406768629 then some 139619 else none) else (if p == 2393685689657 then some 178351 else none)))) else (if p < 2433967113433 then (if p < 2423722011521 then (if p == 2395648032761 then some 1219849 else none) else (if p == 2423722011521 then some 183203 else none)) else (if p < 2437449252851 then (if p == 2433967113433 then some 378163 else none) else (if p < 2455094678761 then (if p == 2437449252851 then some 273061 else none) else (if p == 2455094678761 then some 796889 else none)))))) else (if p < 2782678801417 then (if p < 2679146414059 then (if p < 2542000779257 then (if p < 2480904225259 then (if p == 2473194209657 then some 304867 else none) else (if p == 2480904225259 then some 1244591 else none)) else (if p < 2561210499047 then (if p == 2542000779257 then some 111751 else none) else (if p < 2594428233161 then (if p == 2561210499047 then some 1384171 else none) else (if p == 2594428233161 then some 136501 else none)))) else (if p < 2700976226813 then (if p < 2687769640939 then (if p == 2679146414059 then some 257611 else none) else (if p == 2687769640939 then some 1350001 else none)) else (if p < 2754326037181 then (if p == 2700976226813 then some 221717 else none) else (if p < 2775675665143 then (if p == 2754326037181 then some 1510361 else none) else (if p == 2775675665143 then some 1622207 else none))))) else (if p < 3001809013339 then (if p < 2877353640929 then (if p < 2860971352021 then (if p == 2782678801417 then some 702787 else none) else (if p == 2860971352021 then some 130729 else none)) else (if p < 2885630820337 then (if p == 2877353640929 then some 211217 else none) else (if p < 2998636380139 then (if p == 2885630820337 then some 927727 else none) else (if p == 2998636380139 then some 839651 else none)))) else (if p < 3091805765623 then (if p < 3019163324377 then (if p == 3001809013339 then some 245789 else none) else (if p == 3019163324377 then some 549589 else none)) else (if p < 3096224993831 then (if p == 3091805765623 then some 157841 else none) else (if p < 3098428809017 then (if p == 3096224993831 then some 480749 else none) else (if p == 3098428809017 then some 82361 else none))))))) else (if p < 3726323922481 then (if p < 3458791370743 then (if p < 3310351874017 then (if p < 3149268712561 then (if p < 3147956172241 then (if p == 3112989601481 then some 813269 else none) else (if p == 3147956172241 then some 1569703 else none)) else (if p < 3250310600827 then (if p == 3149268712561 then some 624983 else none) else (if p == 3250310600827 then some 765181 else none))) else (if p < 3352933788649 then (if p < 3317254618529 then (if p == 3310351874017 then some 909809 else none) else (if p == 3317254618529 then some 340937 else none)) else (if p < 3388688306173 then (if p == 3352933788649 then some 65963 else none) else (if p < 3414409511101 then (if p == 3388688306173 then some 200881 else none) else (if p == 3414409511101 then some 495371 else none))))) else (if p < 3569614897207 then (if p < 3508988280793 then (if p < 3468697785211 then (if p == 3458791370743 then some 284057 else none) else (if p == 3468697785211 then some 213287 else none)) else (if p < 3515298799931 then (if p == 3508988280793 then some 967721 else none) else (if p < 3547616059409 then (if p == 3515298799931 then some 630997 else none) else (if p == 3547616059409 then some 581227 else none)))) else (if p < 3664146595819 then (if p < 3592884889457 then (if p == 3569614897207 then some 353443 else none) else (if p == 3592884889457 then some 127679 else none)) else (if p < 3710398756013 then (if p == 3664146595819 then some 1707941 else none) else (if p < 3726108703687 then (if p == 3710398756013 then some 359581 else none) else (if p == 3726108703687 then some 669971 else none)))))) else (if p < 4131746708191 then (if p < 4122665287669 then (if p < 3834563791339 then (if p < 3792043417441 then (if p == 3726323922481 then some 530129 else none) else (if p == 3792043417441 then some 1384979 else none)) else (if p < 3972583321549 then (if p == 3834563791339 then some 322727 else none) else (if p < 3988671019811 then (if p == 3972583321549 then some 522083 else none) else (if p == 3988671019811 then some 1937323 else none)))) else (if p < 4130952220663 then (if p < 4127643630311 then (if p == 4122665287669 then some 482743 else none) else (if p == 4127643630311 then some 746773 else none)) else (if p < 4131288776701 then (if p == 4130952220663 then some 366277 else none) else (if p < 4131473834503 then (if p == 4131288776701 then some 509689 else none) else (if p == 4131473834503 then some 289643 else none))))) else (if p < 4284166983619 then (if p < 4161534252923 then (if p < 4161132494833 then (if p == 4131746708191 then some 1636231 else none) else (if p == 4161132494833 then some 103231 else none)) else (if p < 4198082150623 then (if p == 4161534252923 then some 705163 else none) else (if p < 4261226688883 then (if p == 4198082150623 then some 658783 else none) else (if p == 4261226688883 then some 429677 else none)))) else (if p < 4397492864521 then (if p < 4295408857651 then (if p == 4284166983619 then some 219943 else none) else (if p == 4295408857651 then some 847277 else none)) else (if p < 4418923153661 then (if p == 4397492864521 then some 168943 else none) else (if p < 4429205994859 then (if p == 4418923153661 then some 576439 else none) else (if p == 4429205994859 then some 253573 else none)))))))))) else (if p < 14840689065947 then (if p < 8828691090631 then (if p < 5998946535731 then (if p < 4947171603431 then (if p < 4800851810893 then (if p < 4646605655897 then (if p < 4497080246059 then (if p < 4469738886601 then (if p == 4430223909367 then some 481769 else none) else (if p == 4469738886601 then some 1361609 else none)) else (if p < 4645433583437 then (if p == 4497080246059 then some 773083 else none) else (if p == 4645433583437 then some 576119 else none))) else (if p < 4721520428371 then (if p < 4685307942137 then (if p == 4646605655897 then some 1278881 else none) else (if p == 4685307942137 then some 329873 else none)) else (if p < 4756422000619 then (if p == 4721520428371 then some 755617 else none) else (if p < 4790591526971 then (if p == 4756422000619 then some 328121 else none) else (if p == 4790591526971 then some 442699 else none))))) else (if p < 4873016440829 then (if p < 4836132649951 then (if p < 4835542302781 then (if p == 4800851810893 then some 683819 else none) else (if p == 4835542302781 then some 898553 else none)) else (if p < 4856001011161 then (if p == 4836132649951 then some 1884523 else none) else (if p < 4872740536309 then (if p == 4856001011161 then some 842923 else none) else (if p == 4872740536309 then some 238703 else none)))) else (if p < 4875484393853 then (if p < 4874897713331 then (if p == 4873016440829 then some 315521 else none) else (if p == 4874897713331 then some 160969 else none)) else (if p < 4905228081037 then (if p == 4875484393853 then some 476989 else none) else (if p < 4911131524939 then (if p == 4905228081037 then some 553351 else none) else (if p == 4911131524939 then some 603257 else none)))))) else (if p < 5396165592743 then (if p < 5159554537889 then (if p < 4978771306153 then (if p < 4966662483173 then (if p == 4947171603431 then some 585737 else none) else (if p == 4966662483173 then some 1458707 else none)) else (if p < 5130095147911 then (if p == 4978771306153 then some 1388693 else none) else (if p == 5130095147911 then some 1142039 else none))) else (if p < 5243081470747 then (if p < 5161542696929 then (if p == 5159554537889 then some 172357 else none) else (if p == 5161542696929 then some 539633 else none)) else (if p < 5281824391141 then (if p == 5243081470747 then some 1763149 else none) else (if p < 5296762605649 then (if p == 5281824391141 then some 905687 else none) else (if p == 5296762605649 then some 768589 else none))))) else (if p < 5664186256741 then (if p < 5543779827697 then (if p < 5540957692421 then (if p == 5396165592743 then some 170483 else none) else (if p == 5540957692421 then some 1130807 else none)) else (if p < 5600804623097 then (if p == 5543779827697 then some 526223 else none) else (if p < 5633787059479 then (if p == 5600804623097 then some 251087 else none) else (if p == 5633787059479 then some 994271 else none)))) else (if p < 5724587425783 then (if p < 5719789141817 then (if p == 5664186256741 then some 1389851 else none) else (if p == 5719789141817 then some 272807 else none)) else (if p < 5855655632947 then (if p == 5724587425783 then some 2390431 else none) else (if p < 5863659360253 then (if p == 5855655632947 then some 27691 else none) else (if p == 5863659360253 then some 190207 else none))))))) else (if p < 7381615072597 then (if p < 6597000036307 then (if p < 6204599364151 then (if p < 6196872394301 then (if p < 6000502559081 then (if p == 5998946535731 then some 85081 else none) else (if p == 6000502559081 then some 312619 else none)) else (if p < 6196872394697 then (if p == 6196872394301 then some 1685473 else none) else (if p == 6196872394697 then some 1696099 else none))) else (if p < 6398795570143 then (if p < 6347216295019 then (if p == 6204599364151 then some 274943 else none) else (if p == 6347216295019 then some 363329 else none)) else (if p < 6472522334917 then (if p == 6398795570143 then some 969497 else none) else (if p < 6508904640071 then (if p == 6472522334917 then some 246133 else none) else (if p == 6508904640071 then some 831967 else none))))) else (if p < 6939189162859 then (if p < 6647791435751 then (if p < 6647526979571 then (if p == 6597000036307 then some 1202219 else none) else (if p == 6647526979571 then some 214673 else none)) else (if p < 6750021710821 then (if p == 6647791435751 then some 725861 else none) else (if p < 6814194763763 then (if p == 6750021710821 then some 1166947 else none) else (if p == 6814194763763 then some 435889 else none)))) else (if p < 7269253533793 then (if p < 7030626582491 then (if p == 6939189162859 then some 866737 else none) else (if p == 7030626582491 then some 1385873 else none)) else (if p < 7307032264667 then (if p == 7269253533793 then some 638633 else none) else (if p < 7365801384209 then (if p == 7307032264667 then some 344083 else none) else (if p == 7365801384209 then some 249923 else none)))))) else (if p < 8245810300289 then (if p < 7584979211077 then (if p < 7524628227443 then (if p < 7382076093157 then (if p == 7381615072597 then some 213491 else none) else (if p == 7382076093157 then some 363397 else none)) else (if p < 7565675716063 then (if p == 7524628227443 then some 1175813 else none) else (if p < 7582361796337 then (if p == 7565675716063 then some 639361 else none) else (if p == 7582361796337 then some 1461989 else none)))) else (if p < 7755301649521 then (if p < 7659321364633 then (if p == 7584979211077 then some 496631 else none) else (if p == 7659321364633 then some 287849 else none)) else (if p < 7833021705433 then (if p == 7755301649521 then some 1265519 else none) else (if p < 7988591656819 then (if p == 7833021705433 then some 1210883 else none) else (if p == 7988591656819 then some 751787 else none))))) else (if p < 8506020020221 then (if p < 8311082155757 then (if p < 8262537136813 then (if p == 8245810300289 then some 2518933 else none) else (if p == 8262537136813 then some 94903 else none)) else (if p < 8326542261497 then (if p == 8311082155757 then some 318323 else none) else (if p < 8470159290259 then (if p == 8326542261497 then some 1755133 else none) else (if p == 8470159290259 then some 1098187 else none)))) else (if p < 8537587056619 then (if p < 8520107823361 then (if p == 8506020020221 then some 2105843 else none) else (if p == 8520107823361 then some 2279261 else none)) else (if p < 8579301598781 then (if p == 8537587056619 then some 312581 else none) else (if p < 8795543172071 then (if p == 8579301598781 then some 651517 else none) else (if p == 8795543172071 then some 951437 else none)))))))) else (if p < 11183556739063 then (if p < 9771507497533 then (if p < 9373998413261 then (if p < 9095442372337 then (if p < 8968685616001 then (if p < 8868687895891 then (if p == 8828691090631 then some 497969 else none) else (if p == 8868687895891 then some 304127 else none)) else (if p < 8997914487019 then (if p == 8968685616001 then some 838447 else none) else (if p == 8997914487019 then some 918737 else none))) else (if p < 9227253269077 then (if p < 9206366994413 then (if p == 9095442372337 then some 114451 else none) else (if p == 9206366994413 then some 617237 else none)) else (if p < 9321401175329 then (if p == 9227253269077 then some 181277 else none) else (if p < 9371732472617 then (if p == 9321401175329 then some 2792843 else none) else (if p == 9371732472617 then some 946669 else none))))) else (if p < 9599727130283 then (if p < 9523431260129 then (if p < 9385036300091 then (if p == 9373998413261 then some 300367 else none) else (if p == 9385036300091 then some 1068757 else none)) else (if p < 9576118763117 then (if p == 9523431260129 then some 245033 else none) else (if p < 9583863401561 then (if p == 9576118763117 then some 386303 else none) else (if p == 9583863401561 then some 337691 else none)))) else (if p < 9672266285047 then (if p < 9666735886333 then (if p == 9599727130283 then some 2578259 else none) else (if p == 9666735886333 then some 655583 else none)) else (if p < 9717831822553 then (if p == 9672266285047 then some 1070063 else none) else (if p < 9748137302003 then (if p == 9717831822553 then some 496187 else none) else (if p == 9748137302003 then some 2049419 else none)))))) else (if p < 10257731877553 then (if p < 10090996758781 then (if p < 9850019204173 then (if p < 9810241388537 then (if p == 9771507497533 then some 608087 else none) else (if p == 9810241388537 then some 1480001 else none)) else (if p < 9893792710631 then (if p == 9850019204173 then some 1632469 else none) else (if p < 9937041977281 then (if p == 9893792710631 then some 504563 else none) else (if p == 9937041977281 then some 1674997 else none)))) else (if p < 10245104467943 then (if p < 10169842402451 then (if p == 10090996758781 then some 1168621 else none) else (if p == 10169842402451 then some 1585411 else none)) else (if p < 10246639897463 then (if p == 10245104467943 then some 660593 else none) else (if p < 10248688172531 then (if p == 10246639897463 then some 554711 else none) else (if p == 10248688172531 then some 667949 else none))))) else (if p < 10558488629243 then (if p < 10328125450219 then (if p < 10319114437409 then (if p == 10257731877553 then some 987079 else none) else (if p == 10319114437409 then some 429851 else none)) else (if p < 10402804109587 then (if p == 10328125450219 then some 543289 else none) else (if p < 10496352205513 then (if p == 10402804109587 then some 822607 else none) else (if p == 10496352205513 then some 2146499 else none)))) else (if p < 10803901284307 then (if p < 10651475599339 then (if p == 10558488629243 then some 897817 else none) else (if p == 10651475599339 then some 445699 else none)) else (if p < 10834368549259 then (if p == 10803901284307 then some 784327 else none) else (if p < 10882548006893 then (if p == 10834368549259 then some 1009433 else none) else (if p == 10882548006893 then some 820343 else none))))))) else (if p < 12581502580637 then (if p < 11890853884967 then (if p < 11580187472881 then (if p < 11288872161767 then (if p < 11287941382381 then (if p == 11183556739063 then some 186793 else none) else (if p == 11287941382381 then some 200903 else none)) else (if p < 11302284034033 then (if p == 11288872161767 then some 1918921 else none) else (if p == 11302284034033 then some 257869 else none))) else (if p < 11695383063527 then (if p < 11694577287143 then (if p == 11580187472881 then some 457117 else none) else (if p == 11694577287143 then some 2197309 else none)) else (if p < 11782676545511 then (if p == 11695383063527 then some 726097 else none) else (if p < 11864816136193 then (if p == 11782676545511 then some 3396697 else none) else (if p == 11864816136193 then some 714691 else none))))) else (if p < 12367995863009 then (if p < 12004722446567 then (if p < 11980992675809 then (if p == 11890853884967 then some 159707 else none) else (if p == 11980992675809 then some 963871 else none)) else (if p < 12063012929497 then (if p == 12004722446567 then some 464141 else none) else (if p < 12367929008579 then (if p == 12063012929497 then some 568171 else none) else (if p == 12367929008579 then some 2752601 else none)))) else (if p < 12401776559857 then (if p < 12391495514231 then (if p == 12367995863009 then some 307187 else none) else (if p == 12391495514231 then some 774199 else none)) else (if p < 12447031605739 then (if p == 12401776559857 then some 1076129 else none) else (if p < 12495643296823 then (if p == 12447031605739 then some 2542919 else none) else (if p == 12495643296823 then some 1168493 else none)))))) else (if p < 13730646251767 then (if p < 13401949077017 then (if p < 13091060315131 then (if p < 12600560302457 then (if p == 12581502580637 then some 1957303 else none) else (if p == 12600560302457 then some 462589 else none)) else (if p < 13239452286967 then (if p == 13091060315131 then some 2686777 else none) else (if p < 13346174664241 then (if p == 13239452286967 then some 1329437 else none) else (if p == 13346174664241 then some 1542361 else none)))) else (if p < 13543879647187 then (if p < 13439832970219 then (if p == 13401949077017 then some 573647 else none) else (if p == 13439832970219 then some 2415221 else none)) else (if p < 13560218000149 then (if p == 13543879647187 then some 3574429 else none) else (if p < 13728446132221 then (if p == 13560218000149 then some 113341 else none) else (if p == 13728446132221 then some 1684733 else none))))) else (if p < 14377191210971 then (if p < 14190127349729 then (if p < 13744890088327 then (if p == 13730646251767 then some 945767 else none) else (if p == 13744890088327 then some 1545239 else none)) else (if p < 14195774253259 then (if p == 14190127349729 then some 330199 else none) else (if p < 14311217452339 then (if p == 14195774253259 then some 417631 else none) else (if p == 14311217452339 then some 218719 else none)))) else (if p < 14451564263233 then (if p < 14405279096783 then (if p == 14377191210971 then some 684017 else none) else (if p == 14405279096783 then some 2715113 else none)) else (if p < 14514813426803 then (if p == 14451564263233 then some 1784723 else none) else (if p < 14772771232459 then (if p == 14514813426803 then some 1212103 else none) else (if p == 14772771232459 then some 503389 else none))))))))) else (if p < 26690398271473 then (if p < 20492351079923 then (if p < 16943647783939 then (if p < 15977153495189 then (if p < 15253067661287 then (if p < 14917043306471 then (if p < 14912065659847 then (if p == 14840689065947 then some 591581 else none) else (if p == 14912065659847 then some 3645767 else none)) else (if p < 14936437926887 then (if p == 14917043306471 then some 1552919 else none) else (if p == 14936437926887 then some 528623 else none))) else (if p < 15484778607019 then (if p < 15332004193481 then (if p == 15253067661287 then some 1132561 else none) else (if p == 15332004193481 then some 1672441 else none)) else (if p < 15510578987413 then (if p == 15484778607019 then some 3251873 else none) else (if p < 15899856200647 then (if p == 15510578987413 then some 318403 else none) else (if p == 15899856200647 then some 2329567 else none))))) else (if p < 16246895503339 then (if p < 16008018294263 then (if p < 15977213206979 then (if p == 15977153495189 then some 1251671 else none) else (if p == 15977213206979 then some 282409 else none)) else (if p < 16070461901177 then (if p == 16008018294263 then some 1655897 else none) else (if p < 16226082337753 then (if p == 16070461901177 then some 257687 else none) else (if p == 16226082337753 then some 2113651 else none)))) else (if p < 16363741511659 then (if p < 16275117516689 then (if p == 16246895503339 then some 837601 else none) else (if p == 16275117516689 then some 2523107 else none)) else (if p < 16419652560139 then (if p == 16363741511659 then some 3451961 else none) else (if p < 16654053990863 then (if p == 16419652560139 then some 3111313 else none) else (if p == 16654053990863 then some 2396921 else none)))))) else (if p < 19172656076207 then (if p < 17999777218529 then (if p < 17580418012567 then (if p < 16985511924961 then (if p == 16943647783939 then some 1179331 else none) else (if p == 16985511924961 then some 1259539 else none)) else (if p < 17657381128897 then (if p == 17580418012567 then some 97171 else none) else (if p == 17657381128897 then some 565787 else none))) else (if p < 18592767138797 then (if p < 18591558634673 then (if p == 17999777218529 then some 251429 else none) else (if p == 18591558634673 then some 1209629 else none)) else (if p < 18735810739721 then (if p == 18592767138797 then some 173359 else none) else (if p < 19015358780903 then (if p == 18735810739721 then some 2673217 else none) else (if p == 19015358780903 then some 2212069 else none))))) else (if p < 19555360665649 then (if p < 19376526649331 then (if p < 19375343959847 then (if p == 19172656076207 then some 1885259 else none) else (if p == 19375343959847 then some 351059 else none)) else (if p < 19422926250643 then (if p == 19376526649331 then some 717413 else none) else (if p < 19498679255009 then (if p == 19422926250643 then some 2421247 else none) else (if p == 19498679255009 then some 471193 else none)))) else (if p < 19940890215577 then (if p < 19620334657487 then (if p == 19555360665649 then some 1801213 else none) else (if p == 19620334657487 then some 647663 else none)) else (if p < 20298173345503 then (if p == 19940890215577 then some 478391 else none) else (if p < 20465684331413 then (if p == 20298173345503 then some 3850403 else none) else (if p == 20465684331413 then some 1497541 else none))))))) else (if p < 22677530944573 then (if p < 21467202846689 then (if p < 20795669610451 then (if p < 20638228874819 then (if p < 20569185583097 then (if p == 20492351079923 then some 175327 else none) else (if p == 20569185583097 then some 3472831 else none)) else (if p < 20757938764763 then (if p == 20638228874819 then some 2396903 else none) else (if p == 20757938764763 then some 286513 else none))) else (if p < 20888091099097 then (if p < 20808086207281 then (if p == 20795669610451 then some 263729 else none) else (if p == 20808086207281 then some 528763 else none)) else (if p < 20969170967729 then (if p == 20888091099097 then some 1864039 else none) else (if p < 21255524564983 then (if p == 20969170967729 then some 3344909 else none) else (if p == 21255524564983 then some 2607637 else none))))) else (if p < 21672290145641 then (if p < 21590573928563 then (if p < 21501305947861 then (if p == 21467202846689 then some 363359 else none) else (if p == 21501305947861 then some 3498799 else none)) else (if p < 21592276414811 then (if p == 21590573928563 then some 1384043 else none) else (if p < 21604206063571 then (if p == 21592276414811 then some 188483 else none) else (if p == 21604206063571 then some 122069 else none)))) else (if p < 22072876489673 then (if p < 21970853109739 then (if p == 21672290145641 then some 621451 else none) else (if p == 21970853109739 then some 569729 else none)) else (if p < 22175119310833 then (if p == 22072876489673 then some 529979 else none) else (if p < 22201329702421 then (if p == 22175119310833 then some 165559 else none) else (if p == 22201329702421 then some 455599 else none)))))) else (if p < 25420403650519 then (if p < 24028441780657 then (if p < 22700970692657 then (if p < 22699730407943 then (if p == 22677530944573 then some 684869 else none) else (if p == 22699730407943 then some 341057 else none)) else (if p < 23255886210773 then (if p == 22700970692657 then some 454313 else none) else (if p < 23636614316023 then (if p == 23255886210773 then some 389483 else none) else (if p == 23636614316023 then some 3052421 else none)))) else (if p < 24366231501523 then (if p < 24106040744237 then (if p == 24028441780657 then some 202021 else none) else (if p == 24106040744237 then some 399617 else none)) else (if p < 25169025337667 then (if p == 24366231501523 then some 297457 else none) else (if p < 25363529859047 then (if p == 25169025337667 then some 3813517 else none) else (if p == 25363529859047 then some 4744409 else none))))) else (if p < 26098924879537 then (if p < 25551898019303 then (if p < 25420499989459 then (if p == 25420403650519 then some 2780527 else none) else (if p == 25420499989459 then some 204923 else none)) else (if p < 25802588553017 then (if p == 25551898019303 then some 2318489 else none) else (if p < 25853545030613 then (if p == 25802588553017 then some 914357 else none) else (if p == 25853545030613 then some 1375853 else none)))) else (if p < 26386079682643 then (if p < 26157452361463 then (if p == 26098924879537 then some 2209693 else none) else (if p == 26157452361463 then some 2264719 else none)) else (if p < 26463145781983 then (if p == 26386079682643 then some 209917 else none) else (if p < 26589529585103 then (if p == 26463145781983 then some 2078159 else none) else (if p == 26589529585103 then some 3337979 else none)))))))) else (if p < 33054068310007 then (if p < 29586964872877 then (if p < 28784650777711 then (if p < 27883210046821 then (if p < 27298150957013 then (if p < 27109836454303 then (if p == 26690398271473 then some 1062781 else none) else (if p == 27109836454303 then some 528929 else none)) else (if p < 27657746135387 then (if p == 27298150957013 then some 444863 else none) else (if p == 27657746135387 then some 3934339 else none))) else (if p < 28147303195211 then (if p < 28066765290457 then (if p == 27883210046821 then some 5079143 else none) else (if p == 28066765290457 then some 377459 else none)) else (if p < 28337054516873 then (if p == 28147303195211 then some 639547 else none) else (if p < 28594967147489 then (if p == 28337054516873 then some 819263 else none) else (if p == 28594967147489 then some 3505969 else none))))) else (if p < 29016795899891 then (if p < 28904873439553 then (if p < 28793106859001 then (if p == 28784650777711 then some 2084443 else none) else (if p == 28793106859001 then some 259451 else none)) else (if p < 28913726205937 then (if p == 28904873439553 then some 245899 else none) else (if p < 29000207657417 then (if p == 28913726205937 then some 311749 else none) else (if p == 29000207657417 then some 3129439 else none)))) else (if p < 29246078621933 then (if p < 29029680807887 then (if p == 29016795899891 then some 432227 else none) else (if p == 29029680807887 then some 1212649 else none)) else (if p < 29270645568049 then (if p == 29246078621933 then some 1950757 else none) else (if p < 29416174903277 then (if p == 29270645568049 then some 664043 else none) else (if p == 29416174903277 then some 909061 else none)))))) else (if p < 31424684176883 then (if p < 30284042076139 then (if p < 29777154822137 then (if p < 29683161759707 then (if p == 29586964872877 then some 316051 else none) else (if p == 29683161759707 then some 837817 else none)) else (if p < 30248246705581 then (if p == 29777154822137 then some 181499 else none) else (if p < 30269208303731 then (if p == 30248246705581 then some 994073 else none) else (if p == 30269208303731 then some 80749 else none)))) else (if p < 30507509751013 then (if p < 30498793979897 then (if p == 30284042076139 then some 580913 else none) else (if p == 30498793979897 then some 3532769 else none)) else (if p < 30969565762529 then (if p == 30507509751013 then some 981731 else none) else (if p < 31218962602957 then (if p == 30969565762529 then some 338909 else none) else (if p == 31218962602957 then some 1264933 else none))))) else (if p < 32489162229739 then (if p < 31994388037607 then (if p < 31678741872619 then (if p == 31424684176883 then some 3210227 else none) else (if p == 31678741872619 then some 4808369 else none)) else (if p < 32160469745177 then (if p == 31994388037607 then some 1176397 else none) else (if p < 32297907619819 then (if p == 32160469745177 then some 384437 else none) else (if p == 32297907619819 then some 197003 else none)))) else (if p < 33026105249651 then (if p < 32770665426493 then (if p == 32489162229739 then some 4221449 else none) else (if p == 32770665426493 then some 1441259 else none)) else (if p < 33049994592253 then (if p == 33026105249651 then some 751463 else none) else (if p < 33053808246751 then (if p == 33049994592253 then some 2795557 else none) else (if p == 33053808246751 then some 943757 else none))))))) else (if p < 38326293430253 then (if p < 34714162307053 then (if p < 33560847163343 then (if p < 33299871301607 then (if p < 33237614837729 then (if p == 33054068310007 then some 2361803 else none) else (if p == 33237614837729 then some 518893 else none)) else (if p < 33306191855591 then (if p == 33299871301607 then some 417383 else none) else (if p == 33306191855591 then some 1542581 else none))) else (if p < 34055776872107 then (if p < 33606285131761 then (if p == 33560847163343 then some 1424347 else none) else (if p == 33606285131761 then some 940279 else none)) else (if p < 34084466197471 then (if p == 34055776872107 then some 137437 else none) else (if p < 34146059693419 then (if p == 34084466197471 then some 1392271 else none) else (if p == 34146059693419 then some 1444477 else none))))) else (if p < 36663768691633 then (if p < 35182219886543 then (if p < 34861491098323 then (if p == 34714162307053 then some 1819123 else none) else (if p == 34861491098323 then some 1401263 else none)) else (if p < 35590491209671 then (if p == 35182219886543 then some 2175559 else none) else (if p < 35834153549767 then (if p == 35590491209671 then some 1812409 else none) else (if p == 35834153549767 then some 485263 else none)))) else (if p < 37183099502573 then (if p < 37054319951833 then (if p == 36663768691633 then some 1108123 else none) else (if p == 37054319951833 then some 217121 else none)) else (if p < 37502599438333 then (if p == 37183099502573 then some 630353 else none) else (if p < 38091171555901 then (if p == 37502599438333 then some 1312133 else none) else (if p == 38091171555901 then some 736091 else none)))))) else (if p < 43260549363049 then (if p < 41515959029851 then (if p < 38752966416407 then (if p < 38684694343927 then (if p == 38326293430253 then some 3219311 else none) else (if p == 38684694343927 then some 2864149 else none)) else (if p < 38757734547017 then (if p == 38752966416407 then some 3472423 else none) else (if p < 41217425408149 then (if p == 38757734547017 then some 59113 else none) else (if p == 41217425408149 then some 60761 else none)))) else (if p < 42532912898173 then (if p < 41530127388527 then (if p == 41515959029851 then some 323641 else none) else (if p == 41530127388527 then some 4253023 else none)) else (if p < 42557421089419 then (if p == 42532912898173 then some 2857199 else none) else (if p < 42600874639339 then (if p == 42557421089419 then some 204601 else none) else (if p == 42600874639339 then some 2437429 else none))))) else (if p < 44336947226057 then (if p < 43977774858179 then (if p < 43537278099437 then (if p == 43260549363049 then some 492979 else none) else (if p == 43537278099437 then some 541363 else none)) else (if p < 44040538442743 then (if p == 43977774858179 then some 363947 else none) else (if p < 44063849865703 then (if p == 44040538442743 then some 3871159 else none) else (if p == 44063849865703 then some 3968521 else none)))) else (if p < 45808186905931 then (if p < 45801349464061 then (if p == 44336947226057 then some 599117 else none) else (if p == 45801349464061 then some 5832049 else none)) else (if p < 46166926129549 then (if p == 45808186905931 then some 930827 else none) else (if p < 46611001725649 then (if p == 46166926129549 then some 2431439 else none) else (if p == 46611001725649 then some 255443 else none))))))))))) else (if p < 788710027759933 then (if p < 130053617491001 then (if p < 80352837191009 then (if p < 62672038884877 then (if p < 53141345062873 then (if p < 50840015262689 then (if p < 49164186543161 then (if p < 48854221030841 then (if p < 47139131174957 then (if p == 46870592194289 then some 398287 else none) else (if p == 47139131174957 then some 95063 else none)) else (if p < 49111524217549 then (if p == 48854221030841 then some 2466263 else none) else (if p == 49111524217549 then some 1644691 else none))) else (if p < 49610939908081 then (if p < 49546963703771 then (if p == 49164186543161 then some 4612549 else none) else (if p == 49546963703771 then some 1784647 else none)) else (if p < 49951051111097 then (if p == 49610939908081 then some 202393 else none) else (if p < 49959287783387 then (if p == 49951051111097 then some 953551 else none) else (if p == 49959287783387 then some 2795047 else none))))) else (if p < 51605167666763 then (if p < 51104035577831 then (if p < 51100870626023 then (if p == 50840015262689 then some 6971857 else none) else (if p == 51100870626023 then some 1016423 else none)) else (if p < 51127290691571 then (if p == 51104035577831 then some 3824267 else none) else (if p < 51504878469089 then (if p == 51127290691571 then some 447211 else none) else (if p == 51504878469089 then some 28723 else none)))) else (if p < 51676979396023 then (if p < 51607932519421 then (if p == 51605167666763 then some 2046493 else none) else (if p == 51607932519421 then some 2023639 else none)) else (if p < 51979525212619 then (if p == 51676979396023 then some 1591237 else none) else (if p < 52968931616201 then (if p == 51979525212619 then some 1104683 else none) else (if p == 52968931616201 then some 1337159 else none)))))) else (if p < 57136757333801 then (if p < 54239182913533 then (if p < 53247528198349 then (if p < 53156591370209 then (if p == 53141345062873 then some 535879 else none) else (if p == 53156591370209 then some 2307127 else none)) else (if p < 53976434821409 then (if p == 53247528198349 then some 2980217 else none) else (if p == 53976434821409 then some 1688189 else none))) else (if p < 54647016128503 then (if p < 54639157279711 then (if p == 54239182913533 then some 4733129 else none) else (if p == 54639157279711 then some 178561 else none)) else (if p < 55031622533059 then (if p == 54647016128503 then some 1866307 else none) else (if p < 55385993472349 then (if p == 55031622533059 then some 375787 else none) else (if p == 55385993472349 then some 2243503 else none))))) else (if p < 59632534477921 then (if p < 57349062787057 then (if p < 57167394655927 then (if p == 57136757333801 then some 3397253 else none) else (if p == 57167394655927 then some 735467 else none)) else (if p < 57682409614811 then (if p == 57349062787057 then some 4919471 else none) else (if p < 59167133720113 then (if p == 57682409614811 then some 244669 else none) else (if p == 59167133720113 then some 5534873 else none)))) else (if p < 61509562064851 then (if p < 61366024477657 then (if p == 59632534477921 then some 435923 else none) else (if p == 61366024477657 then some 5439461 else none)) else (if p < 61763356466137 then (if p == 61509562064851 then some 4892479 else none) else (if p < 62664452448217 then (if p == 61763356466137 then some 604883 else none) else (if p == 62664452448217 then some 832487 else none))))))) else (if p < 69705918404401 then (if p < 64883999269657 then (if p < 63780566237903 then (if p < 63312667217419 then (if p < 62969981257171 then (if p == 62672038884877 then some 179483 else none) else (if p == 62969981257171 then some 280207 else none)) else (if p < 63596488359893 then (if p == 63312667217419 then some 2575043 else none) else (if p == 63596488359893 then some 1260829 else none))) else (if p < 63893007098839 then (if p < 63844656414689 then (if p == 63780566237903 then some 103577 else none) else (if p == 63844656414689 then some 3077579 else none)) else (if p < 64271003075687 then (if p == 63893007098839 then some 192613 else none) else (if p < 64488980081107 then (if p == 64271003075687 then some 1492859 else none) else (if p == 64488980081107 then some 7132259 else none))))) else (if p < 68114228327513 then (if p < 65962392967829 then (if p < 65468110950349 then (if p == 64883999269657 then some 2412731 else none) else (if p == 65468110950349 then some 1379681 else none)) else (if p < 66600950550521 then (if p == 65962392967829 then some 1553707 else none) else (if p < 67125909553103 then (if p == 66600950550521 then some 590609 else none) else (if p == 67125909553103 then some 398149 else none)))) else (if p < 68637467261933 then (if p < 68300717424619 then (if p == 68114228327513 then some 648371 else none) else (if p == 68300717424619 then some 2114857 else none)) else (if p < 68702161731023 then (if p == 68637467261933 then some 514021 else none) else (if p < 69346152755149 then (if p == 68702161731023 then some 6772837 else none) else (if p == 69346152755149 then some 2981897 else none)))))) else (if p < 78185123936263 then (if p < 75286697172721 then (if p < 72037628255213 then (if p < 71753137017641 then (if p == 69705918404401 then some 662797 else none) else (if p == 71753137017641 then some 391031 else none)) else (if p < 74917203119071 then (if p == 72037628255213 then some 1436429 else none) else (if p < 75059475187231 then (if p == 74917203119071 then some 1180099 else none) else (if p == 75059475187231 then some 3245687 else none)))) else (if p < 76681574350811 then (if p < 75669893058659 then (if p == 75286697172721 then some 483929 else none) else (if p == 75669893058659 then some 5146517 else none)) else (if p < 76814282125303 then (if p == 76681574350811 then some 2664241 else none) else (if p < 77073054650311 then (if p == 76814282125303 then some 2755447 else none) else (if p == 77073054650311 then some 2139283 else none))))) else (if p < 78786277660861 then (if p < 78546361890791 then (if p < 78497654505433 then (if p == 78185123936263 then some 101107 else none) else (if p == 78497654505433 then some 820969 else none)) else (if p < 78561733140419 then (if p == 78546361890791 then some 1374547 else none) else (if p < 78567611959891 then (if p == 78561733140419 then some 643243 else none) else (if p == 78567611959891 then some 4737497 else none)))) else (if p < 79154833812797 then (if p < 79150039316027 then (if p == 78786277660861 then some 248291 else none) else (if p == 79150039316027 then some 287501 else none)) else (if p < 79158382165853 then (if p == 79154833812797 then some 225767 else none) else (if p < 79783211040713 then (if p == 79158382165853 then some 201907 else none) else (if p == 79783211040713 then some 4838159 else none)))))))) else (if p < 99150004687847 then (if p < 90808855584893 then (if p < 85011720174757 then (if p < 82431393606349 then (if p < 81392451813331 then (if p < 80920509982057 then (if p == 80352837191009 then some 2808347 else none) else (if p == 80920509982057 then some 656407 else none)) else (if p < 81770689032173 then (if p == 81392451813331 then some 3188123 else none) else (if p == 81770689032173 then some 8047771 else none))) else (if p < 82878335692561 then (if p < 82700752608349 then (if p == 82431393606349 then some 148403 else none) else (if p == 82700752608349 then some 2641193 else none)) else (if p < 83655689816441 then (if p == 82878335692561 then some 5383387 else none) else (if p < 83900552445907 then (if p == 83655689816441 then some 2044099 else none) else (if p == 83900552445907 then some 1196087 else none))))) else (if p < 85877702163779 then (if p < 85378895027149 then (if p < 85373683249549 then (if p == 85011720174757 then some 2157229 else none) else (if p == 85373683249549 then some 140557 else none)) else (if p < 85751001776101 then (if p == 85378895027149 then some 2221699 else none) else (if p < 85841464115149 then (if p == 85751001776101 then some 2540663 else none) else (if p == 85841464115149 then some 1038529 else none)))) else (if p < 89461473455381 then (if p < 88791765614543 then (if p == 85877702163779 then some 1539799 else none) else (if p == 88791765614543 then some 2133799 else none)) else (if p < 89627376746471 then (if p == 89461473455381 then some 2417203 else none) else (if p < 90298826763697 then (if p == 89627376746471 then some 1948021 else none) else (if p == 90298826763697 then some 2345261 else none)))))) else (if p < 95624362430407 then (if p < 92224579903451 then (if p < 90851612168887 then (if p < 90845015437339 then (if p == 90808855584893 then some 1783813 else none) else (if p == 90845015437339 then some 3115769 else none)) else (if p < 91498932462583 then (if p == 90851612168887 then some 1660739 else none) else (if p < 91584976912381 then (if p == 91498932462583 then some 3753829 else none) else (if p == 91584976912381 then some 4286699 else none)))) else (if p < 92358976690147 then (if p < 92338229733331 then (if p == 92224579903451 then some 4581331 else none) else (if p == 92338229733331 then some 295517 else none)) else (if p < 92658922998193 then (if p == 92358976690147 then some 706547 else none) else (if p < 94969000826129 then (if p == 92658922998193 then some 3758351 else none) else (if p == 94969000826129 then some 1101509 else none))))) else (if p < 97715074975339 then (if p < 95974120586419 then (if p < 95953626374017 then (if p == 95624362430407 then some 476981 else none) else (if p == 95953626374017 then some 4435103 else none)) else (if p < 96893597123489 then (if p == 95974120586419 then some 3847603 else none) else (if p < 97467486689219 then (if p == 96893597123489 then some 3979523 else none) else (if p == 97467486689219 then some 821081 else none)))) else (if p < 98324387568023 then (if p < 98180939120609 then (if p == 97715074975339 then some 304331 else none) else (if p == 98180939120609 then some 1462589 else none)) else (if p < 98328373086323 then (if p == 98324387568023 then some 9146447 else none) else (if p < 99149722680551 then (if p == 98328373086323 then some 352813 else none) else (if p == 99149722680551 then some 5068849 else none))))))) else (if p < 112150185980893 then (if p < 105552310959583 then (if p < 102253773720551 then (if p < 100887181396459 then (if p < 99890736316361 then (if p == 99150004687847 then some 4342993 else none) else (if p == 99890736316361 then some 7321627 else none)) else (if p < 102235565510951 then (if p == 100887181396459 then some 599153 else none) else (if p == 102235565510951 then some 7863347 else none))) else (if p < 104385082845553 then (if p < 103191490438643 then (if p == 102253773720551 then some 1644451 else none) else (if p == 103191490438643 then some 1215769 else none)) else (if p < 104395699518193 then (if p == 104385082845553 then some 1162663 else none) else (if p < 104560082812813 then (if p == 104395699518193 then some 5494789 else none) else (if p == 104560082812813 then some 483251 else none))))) else (if p < 109871174090893 then (if p < 106782521294791 then (if p < 106754543988721 then (if p == 105552310959583 then some 2984263 else none) else (if p == 106754543988721 then some 4073053 else none)) else (if p < 107943075317729 then (if p == 106782521294791 then some 7312177 else none) else (if p < 109280288075773 then (if p == 107943075317729 then some 612383 else none) else (if p == 109280288075773 then some 119549 else none)))) else (if p < 111531074285321 then (if p < 110988219204419 then (if p == 109871174090893 then some 8599061 else none) else (if p == 110988219204419 then some 190537 else none)) else (if p < 111811196611321 then (if p == 111531074285321 then some 1000081 else none) else (if p < 112029874863329 then (if p == 111811196611321 then some 2280413 else none) else (if p == 112029874863329 then some 1444823 else none)))))) else (if p < 118202062880893 then (if p < 115242415947697 then (if p < 114920381546441 then (if p < 114349209235453 then (if p == 112150185980893 then some 328591 else none) else (if p == 114349209235453 then some 8652781 else none)) else (if p < 115021894442633 then (if p == 114920381546441 then some 4252777 else none) else (if p < 115173272283127 then (if p == 115021894442633 then some 1556773 else none) else (if p == 115173272283127 then some 7441339 else none)))) else (if p < 116099408461787 then (if p < 115654904823793 then (if p == 115242415947697 then some 683071 else none) else (if p == 115654904823793 then some 6298531 else none)) else (if p < 118178083200347 then (if p == 116099408461787 then some 317731 else none) else (if p < 118185296658427 then (if p == 118178083200347 then some 3977719 else none) else (if p == 118185296658427 then some 268271 else none))))) else (if p < 121407474621193 then (if p < 119108619288557 then (if p < 118746198836333 then (if p == 118202062880893 then some 1091411 else none) else (if p == 118746198836333 then some 192557 else none)) else (if p < 120219914502767 then (if p == 119108619288557 then some 6124231 else none) else (if p < 121072166895607 then (if p == 120219914502767 then some 3286687 else none) else (if p == 121072166895607 then some 712571 else none)))) else (if p < 122045790552031 then (if p < 122022823621583 then (if p == 121407474621193 then some 2917361 else none) else (if p == 122022823621583 then some 752449 else none)) else (if p < 123773726961637 then (if p == 122045790552031 then some 154247 else none) else (if p < 128792879403809 then (if p == 123773726961637 then some 6484207 else none) else (if p == 128792879403809 then some 1531337 else none))))))))) else (if p < 279273747840991 then (if p < 187431870103411 then (if p < 158309239789031 then (if p < 146648566525831 then (if p < 141268663287793 then (if p < 131940357242839 then (if p < 131916566077409 then (if p == 130053617491001 then some 8981939 else none) else (if p == 131916566077409 then some 9393779 else none)) else (if p < 137902407279601 then (if p == 131940357242839 then some 940249 else none) else (if p == 137902407279601 then some 5044783 else none))) else (if p < 142918926991339 then (if p < 141810914615263 then (if p == 141268663287793 then some 293123 else none) else (if p == 141810914615263 then some 4492087 else none)) else (if p < 143431506591701 then (if p == 142918926991339 then some 1408829 else none) else (if p < 143916976110659 then (if p == 143431506591701 then some 3888463 else none) else (if p == 143916976110659 then some 10932409 else none))))) else (if p < 152409019189621 then (if p < 147468037713371 then (if p < 147467871809597 then (if p == 146648566525831 then some 2624513 else none) else (if p == 147467871809597 then some 6891727 else none)) else (if p < 148628623155697 then (if p == 147468037713371 then some 410317 else none) else (if p < 151216925441993 then (if p == 148628623155697 then some 2798143 else none) else (if p == 151216925441993 then some 9736901 else none)))) else (if p < 154797988737767 then (if p < 153313927079057 then (if p == 152409019189621 then some 509449 else none) else (if p == 153313927079057 then some 312413 else none)) else (if p < 156613173701333 then (if p == 154797988737767 then some 96329 else none) else (if p < 158268477001703 then (if p == 156613173701333 then some 376199 else none) else (if p == 158268477001703 then some 8086769 else none)))))) else (if p < 171502183967783 then (if p < 165426081329137 then (if p < 162727400833021 then (if p < 158797918610087 then (if p == 158309239789031 then some 125063 else none) else (if p == 158797918610087 then some 165961 else none)) else (if p < 165414498549049 then (if p == 162727400833021 then some 342197 else none) else (if p == 165414498549049 then some 9779087 else none))) else (if p < 167635570520057 then (if p < 166100879327783 then (if p == 165426081329137 then some 1282903 else none) else (if p == 166100879327783 then some 2097461 else none)) else (if p < 167697821132581 then (if p == 167635570520057 then some 3461147 else none) else (if p < 168265925459953 then (if p == 167697821132581 then some 2328941 else none) else (if p == 168265925459953 then some 3761171 else none))))) else (if p < 179195076636001 then (if p < 171755742166979 then (if p < 171522464415691 then (if p == 171502183967783 then some 8806183 else none) else (if p == 171522464415691 then some 1296929 else none)) else (if p < 171985817397739 then (if p == 171755742166979 then some 748463 else none) else (if p < 173185391131633 then (if p == 171985817397739 then some 999269 else none) else (if p == 173185391131633 then some 505523 else none)))) else (if p < 183045058506083 then (if p < 180238712760787 then (if p == 179195076636001 then some 3782377 else none) else (if p == 180238712760787 then some 1222777 else none)) else (if p < 183054354186611 then (if p == 183045058506083 then some 10548943 else none) else (if p < 183126676467703 then (if p == 183054354186611 then some 402089 else none) else (if p == 183126676467703 then some 5249939 else none))))))) else (if p < 222060378622219 then (if p < 206397318317023 then (if p < 198298613422163 then (if p < 192100342013903 then (if p < 187580331310303 then (if p == 187431870103411 then some 399131 else none) else (if p == 187580331310303 then some 301057 else none)) else (if p < 193497534939089 then (if p == 192100342013903 then some 8624393 else none) else (if p == 193497534939089 then some 6413489 else none))) else (if p < 200666047857841 then (if p < 200652496590619 then (if p == 198298613422163 then some 1642141 else none) else (if p == 200652496590619 then some 7281011 else none)) else (if p < 201661597679561 then (if p == 200666047857841 then some 3345137 else none) else (if p < 204427017630743 then (if p == 201661597679561 then some 6434401 else none) else (if p == 204427017630743 then some 586213 else none))))) else (if p < 212650685104937 then (if p < 206815153407701 then (if p < 206431698551041 then (if p == 206397318317023 then some 11605207 else none) else (if p == 206431698551041 then some 10443113 else none)) else (if p < 211088637455827 then (if p == 206815153407701 then some 3604157 else none) else (if p < 211748599447543 then (if p == 211088637455827 then some 13774529 else none) else (if p == 211748599447543 then some 2322283 else none)))) else (if p < 212753876250611 then (if p < 212720734150643 then (if p == 212650685104937 then some 3607979 else none) else (if p == 212720734150643 then some 1874153 else none)) else (if p < 215949885534659 then (if p == 212753876250611 then some 4299739 else none) else (if p < 221620030668649 then (if p == 215949885534659 then some 818581 else none) else (if p == 221620030668649 then some 7114169 else none)))))) else (if p < 255635950571489 then (if p < 244273646387149 then (if p < 224258659830493 then (if p < 222610015125467 then (if p == 222060378622219 then some 5594467 else none) else (if p == 222610015125467 then some 2724283 else none)) else (if p < 228669578623711 then (if p == 224258659830493 then some 3704947 else none) else (if p < 234502700531663 then (if p == 228669578623711 then some 963491 else none) else (if p == 234502700531663 then some 8342483 else none)))) else (if p < 248094490771441 then (if p < 245096877589513 then (if p == 244273646387149 then some 946943 else none) else (if p == 245096877589513 then some 803629 else none)) else (if p < 248214434348887 then (if p == 248094490771441 then some 6375769 else none) else (if p < 249549444453641 then (if p == 248214434348887 then some 2066501 else none) else (if p == 249549444453641 then some 658549 else none))))) else (if p < 270446038614007 then (if p < 264272498474407 then (if p < 260277702492139 then (if p == 255635950571489 then some 1370027 else none) else (if p == 260277702492139 then some 146389 else none)) else (if p < 266236843636523 then (if p == 264272498474407 then some 6948763 else none) else (if p < 270439981278967 then (if p == 266236843636523 then some 3215651 else none) else (if p == 270439981278967 then some 357661 else none)))) else (if p < 272412375515117 then (if p < 271254815440853 then (if p == 270446038614007 then some 1701767 else none) else (if p == 271254815440853 then some 3122143 else none)) else (if p < 274581531279917 then (if p == 272412375515117 then some 11110487 else none) else (if p < 279241462644733 then (if p == 274581531279917 then some 12984487 else none) else (if p == 279241462644733 then some 15040651 else none)))))))) else (if p < 445560544666777 then (if p < 352282294091743 then (if p < 312001148749267 then (if p < 287933180707819 then (if p < 284736576683761 then (if p < 283536561012703 then (if p == 279273747840991 then some 5149013 else none) else (if p == 283536561012703 then some 2060473 else none)) else (if p < 286945091552881 then (if p == 284736576683761 then some 1644229 else none) else (if p == 286945091552881 then some 4383109 else none))) else (if p < 290167987568609 then (if p < 290002076574179 then (if p == 287933180707819 then some 1612427 else none) else (if p == 290002076574179 then some 91583 else none)) else (if p < 290676538823621 then (if p == 290167987568609 then some 11985917 else none) else (if p < 300129746681813 then (if p == 290676538823621 then some 67453 else none) else (if p == 300129746681813 then some 1041169 else none))))) else (if p < 322899801800671 then (if p < 315061471077937 then (if p < 314183219039303 then (if p == 312001148749267 then some 4120981 else none) else (if p == 314183219039303 then some 10219031 else none)) else (if p < 317622984769487 then (if p == 315061471077937 then some 10455811 else none) else (if p < 322897237870303 then (if p == 317622984769487 then some 8617943 else none) else (if p == 322897237870303 then some 2163767 else none)))) else (if p < 330499945922539 then (if p < 327761243619619 then (if p == 322899801800671 then some 5406917 else none) else (if p == 327761243619619 then some 691147 else none)) else (if p < 334210413884713 then (if p == 330499945922539 then some 263533 else none) else (if p < 336801661714393 then (if p == 334210413884713 then some 1887409 else none) else (if p == 336801661714393 then some 5772997 else none)))))) else (if p < 396603721675751 then (if p < 371731616573539 then (if p < 357324703875053 then (if p < 356195789525321 then (if p == 352282294091743 then some 6149371 else none) else (if p == 356195789525321 then some 471997 else none)) else (if p < 366546794041301 then (if p == 357324703875053 then some 6382381 else none) else (if p < 369292643356657 then (if p == 366546794041301 then some 278437 else none) else (if p == 369292643356657 then some 753979 else none)))) else (if p < 386623583813587 then (if p < 383448774605593 then (if p == 371731616573539 then some 179041 else none) else (if p == 383448774605593 then some 2465621 else none)) else (if p < 392730685854179 then (if p == 386623583813587 then some 11027381 else none) else (if p < 394118029025713 then (if p == 392730685854179 then some 344207 else none) else (if p == 394118029025713 then some 13709291 else none))))) else (if p < 425301370209977 then (if p < 405669057921011 then (if p < 398303176128139 then (if p == 396603721675751 then some 971767 else none) else (if p == 398303176128139 then some 285283 else none)) else (if p < 417540331382257 then (if p == 405669057921011 then some 4077319 else none) else (if p < 421840379314163 then (if p == 417540331382257 then some 15695023 else none) else (if p == 421840379314163 then some 7717247 else none)))) else (if p < 428551710801859 then (if p < 425456111930819 then (if p == 425301370209977 then some 14627467 else none) else (if p == 425456111930819 then some 11455669 else none)) else (if p < 429646995748021 then (if p == 428551710801859 then some 10789453 else none) else (if p < 437124591517693 then (if p == 429646995748021 then some 227177 else none) else (if p == 437124591517693 then some 6760991 else none))))))) else (if p < 548432963960813 then (if p < 488731520042737 then (if p < 462380173766647 then (if p < 454258081152619 then (if p < 450691444434247 then (if p == 445560544666777 then some 796571 else none) else (if p == 450691444434247 then some 6037301 else none)) else (if p < 462370510995413 then (if p == 454258081152619 then some 959473 else none) else (if p == 462370510995413 then some 10687727 else none))) else (if p < 483613312614349 then (if p < 480725423030257 then (if p == 462380173766647 then some 486491 else none) else (if p == 480725423030257 then some 16921841 else none)) else (if p < 484288667582431 then (if p == 483613312614349 then some 167197 else none) else (if p < 488183162504441 then (if p == 484288667582431 then some 1322003 else none) else (if p == 488183162504441 then some 6461047 else none))))) else (if p < 519826595676139 then (if p < 492461654631701 then (if p < 491006239702039 then (if p == 488731520042737 then some 3422987 else none) else (if p == 491006239702039 then some 12403009 else none)) else (if p < 501934138898651 then (if p == 492461654631701 then some 2936821 else none) else (if p < 511139024985629 then (if p == 501934138898651 then some 2794019 else none) else (if p == 511139024985629 then some 516319 else none)))) else (if p < 527698892085319 then (if p < 522302377623497 then (if p == 519826595676139 then some 372917 else none) else (if p == 522302377623497 then some 1241249 else none)) else (if p < 528797373842167 then (if p == 527698892085319 then some 13266437 else none) else (if p < 545143018758241 then (if p == 528797373842167 then some 1294753 else none) else (if p == 545143018758241 then some 1969241 else none)))))) else (if p < 685641060016091 then (if p < 619223440244711 then (if p < 558785235066859 then (if p < 555007921254349 then (if p == 548432963960813 then some 8811227 else none) else (if p == 555007921254349 then some 5267611 else none)) else (if p < 566204424931819 then (if p == 558785235066859 then some 1537819 else none) else (if p < 581706073669583 then (if p == 566204424931819 then some 1862023 else none) else (if p == 581706073669583 then some 240763 else none)))) else (if p < 637877266220717 then (if p < 621608871804871 then (if p == 619223440244711 then some 754399 else none) else (if p == 621608871804871 then some 1964617 else none)) else (if p < 671397877645303 then (if p == 637877266220717 then some 16193153 else none) else (if p < 680729931538123 then (if p == 671397877645303 then some 18819461 else none) else (if p == 680729931538123 then some 4238579 else none))))) else (if p < 736509359553059 then (if p < 702675545702771 then (if p < 694045146977573 then (if p == 685641060016091 then some 24572411 else none) else (if p == 694045146977573 then some 9137047 else none)) else (if p < 709970326196191 then (if p == 702675545702771 then some 12976907 else none) else (if p < 729734248523173 then (if p == 709970326196191 then some 513041 else none) else (if p == 729734248523173 then some 8687603 else none)))) else (if p < 738630374637511 then (if p < 737339359047989 then (if p == 736509359553059 then some 11012747 else none) else (if p == 737339359047989 then some 2084449 else none)) else (if p < 738865978540003 then (if p == 738630374637511 then some 19689401 else none) else (if p < 750553017613303 then (if p == 738865978540003 then some 378533 else none) else (if p == 750553017613303 then some 290369 else none)))))))))) else (if p < 6293862223902887 then (if p < 2133031705378771 then (if p < 1209923610664939 then (if p < 954120551646961 then (if p < 831583420456939 then (if p < 813483416442859 then (if p < 792817495423223 then (if p < 791389687111619 then (if p == 788710027759933 then some 1460617 else none) else (if p == 791389687111619 then some 904643 else none)) else (if p < 799961139970033 then (if p == 792817495423223 then some 4312489 else none) else (if p == 799961139970033 then some 340477 else none))) else (if p < 824100725194727 then (if p < 817108938125903 then (if p == 813483416442859 then some 12522043 else none) else (if p == 817108938125903 then some 23779477 else none)) else (if p < 824102872940531 then (if p == 824100725194727 then some 6900937 else none) else (if p < 826249864806349 then (if p == 824102872940531 then some 5450477 else none) else (if p == 826249864806349 then some 15813709 else none))))) else (if p < 844538633626529 then (if p < 838495710576619 then (if p < 836556898164419 then (if p == 831583420456939 then some 1277299 else none) else (if p == 836556898164419 then some 4690121 else none)) else (if p < 844263869841383 then (if p == 838495710576619 then some 13312391 else none) else (if p < 844321043513341 then (if p == 844263869841383 then some 899179 else none) else (if p == 844321043513341 then some 336653 else none)))) else (if p < 905817410830327 then (if p < 886206371986597 then (if p == 844538633626529 then some 2270689 else none) else (if p == 886206371986597 then some 8339819 else none)) else (if p < 925271629692913 then (if p == 905817410830327 then some 479489 else none) else (if p < 938189846118739 then (if p == 925271629692913 then some 3887963 else none) else (if p == 938189846118739 then some 491357 else none)))))) else (if p < 1065989239209977 then (if p < 977068382373389 then (if p < 960176642793649 then (if p < 959777269043149 then (if p == 954120551646961 then some 4115297 else none) else (if p == 959777269043149 then some 422203 else none)) else (if p < 961750568533991 then (if p == 960176642793649 then some 671743 else none) else (if p == 961750568533991 then some 6431963 else none))) else (if p < 996948938703517 then (if p < 985009374822349 then (if p == 977068382373389 then some 1942273 else none) else (if p == 985009374822349 then some 26459857 else none)) else (if p < 1009700145463253 then (if p == 996948938703517 then some 20368373 else none) else (if p < 1055592993921371 then (if p == 1009700145463253 then some 1786451 else none) else (if p == 1055592993921371 then some 25547029 else none))))) else (if p < 1164216623659207 then (if p < 1090711101374431 then (if p < 1083285190673293 then (if p == 1065989239209977 then some 1634681 else none) else (if p == 1083285190673293 then some 2155133 else none)) else (if p < 1151523786428129 then (if p == 1090711101374431 then some 29647679 else none) else (if p < 1163471839297511 then (if p == 1151523786428129 then some 16337369 else none) else (if p == 1163471839297511 then some 28615049 else none)))) else (if p < 1182011249786819 then (if p < 1181636374133729 then (if p == 1164216623659207 then some 7985297 else none) else (if p == 1181636374133729 then some 23496713 else none)) else (if p < 1189029292356821 then (if p == 1182011249786819 then some 5119871 else none) else (if p < 1189655473310461 then (if p == 1189029292356821 then some 382061 else none) else (if p == 1189655473310461 then some 16659499 else none))))))) else (if p < 1551472279621861 then (if p < 1332246761963489 then (if p < 1260566220779321 then (if p < 1253114448789461 then (if p < 1229251581263863 then (if p == 1209923610664939 then some 278087 else none) else (if p == 1229251581263863 then some 4719241 else none)) else (if p < 1256987710602209 then (if p == 1253114448789461 then some 1734023 else none) else (if p == 1256987710602209 then some 4712453 else none))) else (if p < 1318142040170447 then (if p < 1266378086535161 then (if p == 1260566220779321 then some 15009493 else none) else (if p == 1266378086535161 then some 1437097 else none)) else (if p < 1325643803338697 then (if p == 1318142040170447 then some 35871839 else none) else (if p < 1330930370419423 then (if p == 1325643803338697 then some 3249263 else none) else (if p == 1330930370419423 then some 306919 else none))))) else (if p < 1396207310602219 then (if p < 1363037399961739 then (if p < 1346266860617671 then (if p == 1332246761963489 then some 3209161 else none) else (if p == 1346266860617671 then some 27019607 else none)) else (if p < 1365657800100697 then (if p == 1363037399961739 then some 16199459 else none) else (if p < 1373275611709409 then (if p == 1365657800100697 then some 1723669 else none) else (if p == 1373275611709409 then some 4037881 else none)))) else (if p < 1431000424905841 then (if p < 1417671234033259 then (if p == 1396207310602219 then some 1689049 else none) else (if p == 1417671234033259 then some 783269 else none)) else (if p < 1442745404401267 then (if p == 1431000424905841 then some 19469993 else none) else (if p < 1472937559265219 then (if p == 1442745404401267 then some 3914747 else none) else (if p == 1472937559265219 then some 325681 else none)))))) else (if p < 1891217999511527 then (if p < 1651466196484063 then (if p < 1576014999592939 then (if p < 1573465555975721 then (if p == 1551472279621861 then some 3584051 else none) else (if p == 1573465555975721 then some 7751089 else none)) else (if p < 1585997512612837 then (if p == 1576014999592939 then some 3431587 else none) else (if p < 1636066631090173 then (if p == 1585997512612837 then some 5247469 else none) else (if p == 1636066631090173 then some 1464689 else none)))) else (if p < 1790163498270659 then (if p < 1749000877244407 then (if p == 1651466196484063 then some 13226729 else none) else (if p == 1749000877244407 then some 22341769 else none)) else (if p < 1842772898212601 then (if p == 1790163498270659 then some 6964003 else none) else (if p < 1876382544033259 then (if p == 1842772898212601 then some 1466911 else none) else (if p == 1876382544033259 then some 4162321 else none))))) else (if p < 1966773058516459 then (if p < 1912048237674493 then (if p < 1908744669568981 then (if p == 1891217999511527 then some 476989 else none) else (if p == 1908744669568981 then some 211811 else none)) else (if p < 1922585856393173 then (if p == 1912048237674493 then some 905209 else none) else (if p < 1953961917546451 then (if p == 1922585856393173 then some 17121443 else none) else (if p == 1953961917546451 then some 24057083 else none)))) else (if p < 1970069286900721 then (if p < 1967973360202691 then (if p == 1966773058516459 then some 308713 else none) else (if p == 1967973360202691 then some 830477 else none)) else (if p < 1973903161686317 then (if p == 1970069286900721 then some 941557 else none) else (if p < 2064316985510419 then (if p == 1973903161686317 then some 24934471 else none) else (if p == 2064316985510419 then some 31184119 else none)))))))) else (if p < 3543904203833317 then (if p < 2726757211914859 then (if p < 2399885565579221 then (if p < 2233930636324861 then (if p < 2180859839938783 then (if p < 2163519850231741 then (if p == 2133031705378771 then some 948091 else none) else (if p == 2163519850231741 then some 13891961 else none)) else (if p < 2218788649959421 then (if p == 2180859839938783 then some 1235659 else none) else (if p == 2218788649959421 then some 3082231 else none))) else (if p < 2278181573742577 then (if p < 2251517285914783 then (if p == 2233930636324861 then some 22192889 else none) else (if p == 2251517285914783 then some 565937 else none)) else (if p < 2300655492024913 then (if p == 2278181573742577 then some 1258531 else none) else (if p < 2363703053390059 then (if p == 2300655492024913 then some 25814989 else none) else (if p == 2363703053390059 then some 40885661 else none))))) else (if p < 2582883084599287 then (if p < 2476780244041847 then (if p < 2453143585554407 then (if p == 2399885565579221 then some 432121 else none) else (if p == 2453143585554407 then some 409657 else none)) else (if p < 2532790915035431 then (if p == 2476780244041847 then some 19117009 else none) else (if p < 2551808221259867 then (if p == 2532790915035431 then some 339071 else none) else (if p == 2551808221259867 then some 6328141 else none)))) else (if p < 2623487703448487 then (if p < 2622747549106163 then (if p == 2582883084599287 then some 4241779 else none) else (if p == 2622747549106163 then some 30257077 else none)) else (if p < 2663916885502531 then (if p == 2623487703448487 then some 9324563 else none) else (if p < 2721991839450791 then (if p == 2663916885502531 then some 2481307 else none) else (if p == 2721991839450791 then some 1658009 else none)))))) else (if p < 3351284970971087 then (if p < 2998682279915827 then (if p < 2799740360955313 then (if p < 2742723907936567 then (if p == 2726757211914859 then some 3984791 else none) else (if p == 2742723907936567 then some 1231319 else none)) else (if p < 2932374349599701 then (if p == 2799740360955313 then some 1037249 else none) else (if p < 2965559521330547 then (if p == 2932374349599701 then some 978217 else none) else (if p == 2965559521330547 then some 3324817 else none)))) else (if p < 3223899158169367 then (if p < 3195471008895173 then (if p == 2998682279915827 then some 40914449 else none) else (if p == 3195471008895173 then some 2583461 else none)) else (if p < 3296411491762127 then (if p == 3223899158169367 then some 1639849 else none) else (if p < 3309657760665031 then (if p == 3296411491762127 then some 2304563 else none) else (if p == 3309657760665031 then some 2254267 else none))))) else (if p < 3417275417493461 then (if p < 3400614978955993 then (if p < 3351285073944761 then (if p == 3351284970971087 then some 300191 else none) else (if p == 3351285073944761 then some 33871457 else none)) else (if p < 3402489799313489 then (if p == 3400614978955993 then some 13362407 else none) else (if p < 3406768640819149 then (if p == 3402489799313489 then some 41471107 else none) else (if p == 3406768640819149 then some 47012597 else none)))) else (if p < 3475779586179037 then (if p < 3428404885585859 then (if p == 3417275417493461 then some 643031 else none) else (if p == 3428404885585859 then some 2041469 else none)) else (if p < 3497330323554271 then (if p == 3475779586179037 then some 4497403 else none) else (if p < 3513377728513859 then (if p == 3497330323554271 then some 123551 else none) else (if p == 3513377728513859 then some 374557 else none))))))) else (if p < 4453515594351613 then (if p < 3904966213224563 then (if p < 3674818329849773 then (if p < 3596748642582503 then (if p < 3580002818326483 then (if p == 3543904203833317 then some 886429 else none) else (if p == 3580002818326483 then some 11446361 else none)) else (if p < 3656975606874103 then (if p == 3596748642582503 then some 12518669 else none) else (if p == 3656975606874103 then some 193013 else none))) else (if p < 3694400267321287 then (if p < 3680553929905133 then (if p == 3674818329849773 then some 979379 else none) else (if p == 3680553929905133 then some 24181499 else none)) else (if p < 3799015606714633 then (if p == 3694400267321287 then some 1373591 else none) else (if p < 3799904933117933 then (if p == 3799015606714633 then some 748481 else none) else (if p == 3799904933117933 then some 11905679 else none))))) else (if p < 4145485706616131 then (if p < 3909333871635121 then (if p < 3904973649739751 then (if p == 3904966213224563 then some 6667019 else none) else (if p == 3904973649739751 then some 32883923 else none)) else (if p < 3935969242226477 then (if p == 3909333871635121 then some 19045573 else none) else (if p < 4116539136540653 then (if p == 3935969242226477 then some 1650647 else none) else (if p == 4116539136540653 then some 3194777 else none)))) else (if p < 4201887402597739 then (if p < 4195231368038407 then (if p == 4145485706616131 then some 2176397 else none) else (if p == 4195231368038407 then some 20917289 else none)) else (if p < 4362809827797151 then (if p == 4201887402597739 then some 20981231 else none) else (if p < 4393639822491593 then (if p == 4362809827797151 then some 49773781 else none) else (if p == 4393639822491593 then some 6561011 else none)))))) else (if p < 5105204286455771 then (if p < 4881217062174689 then (if p < 4608047303360467 then (if p < 4536016115347447 then (if p == 4453515594351613 then some 4508243 else none) else (if p == 4536016115347447 then some 22331891 else none)) else (if p < 4701858538979281 then (if p == 4608047303360467 then some 47231179 else none) else (if p < 4842882984837089 then (if p == 4701858538979281 then some 12929233 else none) else (if p == 4842882984837089 then some 9233657 else none)))) else (if p < 4907405239873511 then (if p < 4907403881677523 then (if p == 4881217062174689 then some 67040593 else none) else (if p == 4907403881677523 then some 45990859 else none)) else (if p < 5065512346140647 then (if p == 4907405239873511 then some 722509 else none) else (if p < 5066539615125497 then (if p == 5065512346140647 then some 38601601 else none) else (if p == 5066539615125497 then some 757993 else none))))) else (if p < 5488751570059237 then (if p < 5442597945563123 then (if p < 5253878404612081 then (if p == 5105204286455771 then some 5693549 else none) else (if p == 5253878404612081 then some 7081337 else none)) else (if p < 5450512356864139 then (if p == 5442597945563123 then some 29524661 else none) else (if p < 5451505366589419 then (if p == 5450512356864139 then some 493583 else none) else (if p == 5451505366589419 then some 59584061 else none)))) else (if p < 5626122530978471 then (if p < 5547321743343143 then (if p == 5488751570059237 then some 22079579 else none) else (if p == 5547321743343143 then some 2269843 else none)) else (if p < 6283700868218819 then (if p == 5626122530978471 then some 3071239 else none) else (if p < 6291602780913661 then (if p == 6283700868218819 then some 66946921 else none) else (if p == 6291602780913661 then some 3180223 else none))))))))) else (if p < 41325642748582111 then (if p < 13986797225533501 then (if p < 7749677767266767 then (if p < 6856827375451909 then (if p < 6723019844156383 then (if p < 6305699161039339 then (if p < 6302831103896609 then (if p == 6293862223902887 then some 1908631 else none) else (if p == 6302831103896609 then some 108037 else none)) else (if p < 6390942017790347 then (if p == 6305699161039339 then some 42303551 else none) else (if p == 6390942017790347 then some 6991657 else none))) else (if p < 6754987121049773 then (if p < 6754568364827897 then (if p == 6723019844156383 then some 3991619 else none) else (if p == 6754568364827897 then some 30868183 else none)) else (if p < 6804024173021171 then (if p == 6754987121049773 then some 16446301 else none) else (if p < 6815200391987149 then (if p == 6804024173021171 then some 553769 else none) else (if p == 6815200391987149 then some 26211901 else none))))) else (if p < 7313937263493373 then (if p < 7082586807317767 then (if p < 6993993464283103 then (if p == 6856827375451909 then some 554633 else none) else (if p == 6993993464283103 then some 73714237 else none)) else (if p < 7082586807317773 then (if p == 7082586807317767 then some 2078159 else none) else (if p < 7207928237572063 then (if p == 7082586807317773 then some 998983 else none) else (if p == 7207928237572063 then some 461971 else none)))) else (if p < 7563397324675931 then (if p < 7563254646691819 then (if p == 7313937263493373 then some 80153 else none) else (if p == 7563254646691819 then some 5551831 else none)) else (if p < 7599295265450137 then (if p == 7563397324675931 then some 11979599 else none) else (if p < 7633579505263501 then (if p == 7599295265450137 then some 3403891 else none) else (if p == 7633579505263501 then some 2859391 else none)))))) else (if p < 9009910296954859 then (if p < 8722417149150721 then (if p < 8108919267259373 then (if p < 8022021525471193 then (if p == 7749677767266767 then some 1797373 else none) else (if p == 8022021525471193 then some 5880437 else none)) else (if p < 8177145285181429 then (if p == 8108919267259373 then some 33638233 else none) else (if p < 8180269693264309 then (if p == 8177145285181429 then some 15394901 else none) else (if p == 8180269693264309 then some 67365437 else none)))) else (if p < 8852891919031241 then (if p < 8783259426959977 then (if p == 8722417149150721 then some 710189 else none) else (if p == 8783259426959977 then some 74997841 else none)) else (if p < 8991871606456259 then (if p == 8852891919031241 then some 3238811 else none) else (if p < 9007128387715063 then (if p == 8991871606456259 then some 576727 else none) else (if p == 9007128387715063 then some 24700649 else none))))) else (if p < 11010304866598897 then (if p < 10623880210976651 then (if p < 10275392042893303 then (if p == 9009910296954859 then some 2375059 else none) else (if p == 10275392042893303 then some 15602891 else none)) else (if p < 10933247895073549 then (if p == 10623880210976651 then some 604259 else none) else (if p < 10992322691350619 then (if p == 10933247895073549 then some 14498269 else none) else (if p == 10992322691350619 then some 102602807 else none)))) else (if p < 12338748252243593 then (if p < 11344881970037729 then (if p == 11010304866598897 then some 8055587 else none) else (if p == 11344881970037729 then some 1819603 else none)) else (if p < 13012980705333019 then (if p == 12338748252243593 then some 1776499 else none) else (if p < 13509046538747897 then (if p == 13012980705333019 then some 2290889 else none) else (if p == 13509046538747897 then some 9259571 else none))))))) else (if p < 21108026087833549 then (if p < 16509190713376723 then (if p < 15269196323491247 then (if p < 14739504466280441 then (if p < 14339968543188721 then (if p == 13986797225533501 then some 14630579 else none) else (if p == 14339968543188721 then some 100853 else none)) else (if p < 14751029241305317 then (if p == 14739504466280441 then some 1599877 else none) else (if p == 14751029241305317 then some 28111753 else none))) else (if p < 15951620328653627 then (if p < 15762444614081521 then (if p == 15269196323491247 then some 11107249 else none) else (if p == 15762444614081521 then some 10256089 else none)) else (if p < 16113518327018471 then (if p == 15951620328653627 then some 55785889 else none) else (if p < 16456390230933467 then (if p == 16113518327018471 then some 2129177 else none) else (if p == 16456390230933467 then some 17379827 else none))))) else (if p < 18151811152060367 then (if p < 17195380458274801 then (if p < 16906837094252537 then (if p == 16509190713376723 then some 3333433 else none) else (if p == 16906837094252537 then some 47347217 else none)) else (if p < 17996701130428393 then (if p == 17195380458274801 then some 1209379 else none) else (if p < 18080061991677937 then (if p == 17996701130428393 then some 22649323 else none) else (if p == 18080061991677937 then some 14376487 else none)))) else (if p < 19656244239265783 then (if p < 19624998627441197 then (if p == 18151811152060367 then some 457661 else none) else (if p == 19624998627441197 then some 3066293 else none)) else (if p < 19814261248229351 then (if p == 19656244239265783 then some 48053293 else none) else (if p < 20105375726923757 then (if p == 19814261248229351 then some 486407 else none) else (if p == 20105375726923757 then some 543287 else none)))))) else (if p < 26177172834091001 then (if p < 22018205207763619 then (if p < 21247760421953321 then (if p < 21174538409977357 then (if p == 21108026087833549 then some 6329507 else none) else (if p == 21174538409977357 then some 21921121 else none)) else (if p < 21629228618809291 then (if p == 21247760421953321 then some 450011 else none) else (if p < 21941812189986791 then (if p == 21629228618809291 then some 1188787 else none) else (if p == 21941812189986791 then some 508919 else none)))) else (if p < 23643898032685027 then (if p < 23087505651540647 then (if p == 22018205207763619 then some 4251769 else none) else (if p == 23087505651540647 then some 18676687 else none)) else (if p < 26006068995293813 then (if p == 23643898032685027 then some 25995859 else none) else (if p < 26177069754875891 then (if p == 26006068995293813 then some 178361 else none) else (if p == 26177069754875891 then some 1910323 else none))))) else (if p < 36024261533433847 then (if p < 27227756194430927 then (if p < 26418620729679613 then (if p == 26177172834091001 then some 4921043 else none) else (if p == 26418620729679613 then some 1280863 else none)) else (if p < 29496735877300171 then (if p == 27227756194430927 then some 130164101 else none) else (if p < 30959605946778349 then (if p == 29496735877300171 then some 4498873 else none) else (if p == 30959605946778349 then some 14378449 else none)))) else (if p < 37157989417941089 then (if p < 36293397922455019 then (if p == 36024261533433847 then some 164888509 else none) else (if p == 36293397922455019 then some 17304433 else none)) else (if p < 39250993774393133 then (if p == 37157989417941089 then some 151523 else none) else (if p < 39627929309429963 then (if p == 39250993774393133 then some 5070529 else none) else (if p == 39627929309429963 then some 11654287 else none)))))))) else (if p < 176666588635447241 then (if p < 84534185471262689 then (if p < 54042665637669881 then (if p < 49074200763941257 then (if p < 47058960145186777 then (if p < 41965274391303611 then (if p == 41325642748582111 then some 176260961 else none) else (if p == 41965274391303611 then some 17816779 else none)) else (if p < 48268314895712237 then (if p == 47058960145186777 then some 1462957 else none) else (if p == 48268314895712237 then some 161411 else none))) else (if p < 52354034920995887 then (if p < 50807430666158059 then (if p == 49074200763941257 then some 25310279 else none) else (if p == 50807430666158059 then some 548153 else none)) else (if p < 53537350654885831 then (if p == 52354034920995887 then some 283637 else none) else (if p < 54042664027079417 then (if p == 53537350654885831 then some 16881643 else none) else (if p == 54042664027079417 then some 511633 else none))))) else (if p < 72048587508944887 then (if p < 60968916799389671 then (if p < 54458482367465447 then (if p == 54042665637669881 then some 80059303 else none) else (if p == 54458482367465447 then some 5551873 else none)) else (if p < 69737022138232313 then (if p == 60968916799389671 then some 1086523 else none) else (if p < 69737381967900617 then (if p == 69737022138232313 then some 2027177 else none) else (if p == 69737381967900617 then some 21225833 else none)))) else (if p < 81775267092889549 then (if p < 75622990820147149 then (if p == 72048587508944887 then some 4496411 else none) else (if p == 75622990820147149 then some 468491 else none)) else (if p < 82662323557236727 then (if p == 81775267092889549 then some 24505423 else none) else (if p < 84018342318524371 then (if p == 82662323557236727 then some 336247 else none) else (if p == 84018342318524371 then some 12075911 else none)))))) else (if p < 108917101871235023 then (if p < 103176531263963093 then (if p < 85961980371332419 then (if p < 85810337592377311 then (if p == 84534185471262689 then some 469169 else none) else (if p == 85810337592377311 then some 38769277 else none)) else (if p < 87766697252690671 then (if p == 85961980371332419 then some 51374621 else none) else (if p < 94338542608580581 then (if p == 87766697252690671 then some 439687 else none) else (if p == 94338542608580581 then some 266099741 else none)))) else (if p < 104708691336364007 then (if p < 104708279019503603 then (if p == 103176531263963093 then some 4452797 else none) else (if p == 104708279019503603 then some 29939639 else none)) else (if p < 107076634930266073 then (if p == 104708691336364007 then some 2051111 else none) else (if p < 108085331275339763 then (if p == 107076634930266073 then some 15704551 else none) else (if p == 108085331275339763 then some 349871 else none))))) else (if p < 139611588448485343 then (if p < 132095326960967659 then (if p < 131650045879036007 then (if p == 108917101871235023 then some 37886701 else none) else (if p == 131650045879036007 then some 115654507 else none)) else (if p < 137180062798626761 then (if p == 132095326960967659 then some 14554049 else none) else (if p < 137651073316814833 then (if p == 137180062798626761 then some 151871 else none) else (if p == 137651073316814833 then some 42214567 else none)))) else (if p < 158514392353161191 then (if p < 157214907047084023 then (if p == 139611588448485343 then some 212461867 else none) else (if p == 157214907047084023 then some 275399 else none)) else (if p < 165330890895917023 then (if p == 158514392353161191 then some 11114087 else none) else (if p < 167904084215463887 then (if p == 165330890895917023 then some 70804423 else none) else (if p == 167904084215463887 then some 15775259 else none))))))) else (if p < 707467081711878107 then (if p < 274809382225175627 then (if p < 217761026660106179 then (if p < 184964244070875121 then (if p < 181528503118725089 then (if p == 176666588635447241 then some 23208503 else none) else (if p == 181528503118725089 then some 110520409 else none)) else (if p < 198473442718182397 then (if p == 184964244070875121 then some 2349163 else none) else (if p == 198473442718182397 then some 51203939 else none))) else (if p < 237678776215891943 then (if p < 227329974981885907 then (if p == 217761026660106179 then some 448561 else none) else (if p == 227329974981885907 then some 26069107 else none)) else (if p < 237760615028151077 then (if p == 237678776215891943 then some 31917883 else none) else (if p < 247955608708197211 then (if p == 237760615028151077 then some 4764311 else none) else (if p == 247955608708197211 then some 37699229 else none))))) else (if p < 412617505782395707 then (if p < 335805515944504421 then (if p < 285241766071244683 then (if p == 274809382225175627 then some 158408807 else none) else (if p == 285241766071244683 then some 387187183 else none)) else (if p < 371865299109037037 then (if p == 335805515944504421 then some 424273 else none) else (if p < 391663513739853361 then (if p == 371865299109037037 then some 491552441 else none) else (if p == 391663513739853361 then some 2304541 else none)))) else (if p < 504398212618252231 then (if p < 469878518853087217 then (if p == 412617505782395707 then some 278907919 else none) else (if p == 469878518853087217 then some 42361771 else none)) else (if p < 576350801945952247 then (if p == 504398212618252231 then some 5126183 else none) else (if p < 671611031889008843 then (if p == 576350801945952247 then some 1831013 else none) else (if p == 671611031889008843 then some 650200477 else none)))))) else (if p < 1111712123135721433 then (if p < 951042460112604311 then (if p < 760645136882335717 then (if p < 713281845084453233 then (if p == 707467081711878107 then some 4171087 else none) else (if p == 713281845084453233 then some 752287 else none)) else (if p < 872568884455014349 then (if p == 760645136882335717 then some 264133 else none) else (if p < 909004064488757203 then (if p == 872568884455014349 then some 778991977 else none) else (if p == 909004064488757203 then some 97802147 else none)))) else (if p < 991822434832788847 then (if p < 982593169044275149 then (if p == 951042460112604311 then some 426765343 else none) else (if p == 982593169044275149 then some 321396193 else none)) else (if p < 1061200622567817161 then (if p == 991822434832788847 then some 557436419 else none) else (if p < 1074008043092770783 then (if p == 1061200622567817161 then some 113184359 else none) else (if p == 1074008043092770783 then some 25753153 else none))))) else (if p < 3674937295934324701 then (if p < 2106417368758026503 then (if p < 1396099360983777259 then (if p == 1111712123135721433 then some 11390699 else none) else (if p == 1396099360983777259 then some 8688353 else none)) else (if p < 2485962619332814801 then (if p == 2106417368758026503 then some 1074023 else none) else (if p < 3026008388122116053 then (if p == 2485962619332814801 then some 294067 else none) else (if p == 3026008388122116053 then some 1662653 else none)))) else (if p < 4483837717625593333 then (if p < 4323455642275676119 then (if p == 3674937295934324701 then some 416553847 else none) else (if p == 4323455642275676119 then some 25842107 else none)) else (if p < 5289719654904758263 then (if p == 4483837717625593333 then some 23120623 else none) else (if p < 5764934208375762857 then (if p == 5289719654904758263 then some 198571 else none) else (if p == 5764934208375762857 then some 4454213 else none))))))))))))

def findHint (p : Nat) := baseHint p

def frequencies : ℕ → ℕ
  | 0 => 0x10007af3d31e68f1277b3b99d84e9e71d38bdc2ee0e70037c1bbcdc66bbb58dab0d4a69b3469a04ce864a31d98c4c5b622b0f184cc0a5d62e7970cb705af2d11668b12565ab1156cab154aa9dd49aa3b4e9a72137a9a74c4a5e52ca94f48123dd1d28e046722f114c890416207900c7f03ec1ef0f387843a59d08e6471e37b1b80da46c032818f8c5461d2ff97bcbaa5bb2bd15a8ab45512a5151ca665152511284916480233112885c4141ce8e346f63781b00d5468232f1560a484dc26112188543ea1cb0a204882240f80730338158088043821810a084041820810208003f81f80fa07c03d81e80f207803b81d80ea07403981c80e207003781b80da06c03581a80d206803381980ca06403181880c206002f81780ba05c02d81680b205802b81580aa05402981480a2050027813809a04c0258128092048023811808a044021810808204001f80f807a03c01d80e807203801b80d806a03401980c806203001680b005602a01480a004e026011808804202000f807803a01c00d806803201800b805802a014007803801a00c0058028012008003801800a0040018008002000
  | 1 => 0x10007cdbe35efaf707afbd39e72f2076f3b49d8aeb9754ba69d10e7871db8c9c4ae1a704b7edbcedd36c63611aead696ab3515a60d196683311970cad64eb23d8f8c65610b061816c005f8af8979ebbb5be2dcd6cab5a5a4ace964ab13568ab19572aac550aa454f6a66514288942aa0d4fe27b93b49c64c425f92e09644aa251d26a92146b23211728ad44e22410f0865413a07101a8013f89f8cfa27bc3bd9dc8ec875a3a59ce8e5271536b1b30d7c6ad34f1a3ccf466630397e0bcc5d52de96a0b1c57328593f09d24d826092a891846a234119c8cc465232118c8c4461230117c8bc45d22e116c8b445922c115c8ac45522a114c8a4451228113c89c44d226112c894449224111c88c445222110c88444122010fc87c43d21e10ec87443921b90d886a43421990c886243021790b885a42c21590a8852428213909884a424211908884242020f107483841b20d106483041720b1054828413209104482040f207103481840b2051024810407202100c8023ff1fe8fec7f23f71f88fb47d23e41ee0f5879a3c11d70e7c71a37a1af0cf86282e615909e44701eb0c4844c124000
  | 2 => 0x10007d2be69f14f7e7b4bd5de84f2c772bb71d9eec475a3aa5d30e86725b90dc74e31710b83dbf4de86d7b695b32d8e6bd35a5aa0d3967cb3b99c2cd8665b2ed950c9562db14988cc3b616b079810bf45df2ed9750b9e5c82e0d6deb5b5942c81628b0b57eabb95b4ac7547aa154f8a7052fa94947ca284f8a7a13b69d34e2a6dd34498b4a6a51126e92a48d24311f08e54532279122884439a1850988343fc9fc4fd07dd3e71f08f5e79e3b31d74ea474639c1ca4e286fe35b9aacd3a69133e199cc9c6362ee1734b745a92c915e0ab253a29b94d8a6a53429994c8a6253029794b8a5a52c29594a8a525282939498a4a5242919488a4252028f9478a3a51c28d9468a3251828b9458a2a5142899448a225102879438a1a50c2859428a125082831414a085032811404a004ff27f13f49f84fb27d13e49f04f727b13d49e84f327913c49e04ef27613ac9d44e9274139c9cc4e527113849c04df26f13749b84db26c135c9ac4d526a134c9a44d126713349984ca26493189844be25b92c89584a524f125891247b235115487e4272040f947783881a60c105662530ed0540166000
  | _ => 0x10007ed3f05f54f917bd3d99ea2f3c7933c4de00eec76bbb11d64e9e74539d5cc4e4e71d389dc28e006f63761b86db06cf3629aeed626a6b4e9a4cd1167eb3ad9b0cc4657b271910c7462fb131870c24607afed7cebd35dfaeb1732b875ba2d8169cb395932c495faae35662ae1544a8c53b298949ca3b513a84d3fe9ea4eba71136499e4c5a5dd2c695149e24992228fc473a34517c8ab44c22110de858421a0bd0388083f89f78f947b43cf9e28eee7643a79cf0e5071437f9bacdac6c13561a5cd0666f32d191cc6461b30217c0bb05ba2db16ccb605ae2d616a8b4e5a42d0967cb3859a2cc1654b2458f2c69628b0e5852c19600afc57c2bc95d8ae65712b715acad05642b01574ab45572aa1544a9a54a2a3150ca7e53c29c14d4a6452d2951498a4451e28c9454a2250e2851418a044fe27d13d49e24ec27213809b24d226693209844bb25b12c495a4a724f126092448c24291f88f0471235118c8ba456227912087e438217109883c4152040ff47e63e81ef0f5078e3ba1d58e7471e3811b80d8069833b1930c485f82e51658ac452427212588843dc1ae0a98378002000

def freq (tab i : ℕ) := (tab >>> (13*i))%8192
def locate (tab k : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | n+1,b => let v := b+2^n; locate tab k n (if freq tab v ≤ k then v else b)
def bytes : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,out => out
  | n+1,x,a,i,out =>
    let k := x%4096
    let t := frequencies a
    let b := locate t k 8 0
    let c := freq t b
    let f := freq t (b+1)-c
    bytes n (x/4096*f+k-c) (if b==0 then 0 else if b<8 then 1 else if b<128 then 2 else 3) (i+8) (out+(b <<< i))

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
    let f := if JumpBook.good v g && g<2^48 then g else (extraJump v).getD ((findHint v).getD 0)
    if JumpBook.good v f then f::divisors p n (j+1) else []
def tree (ps : Array Nat) : Nat → Nat → Nat → JumpBook.Tree
  | 0,_,_ => .nil
  | d+1,l,h => if h≤l then .nil else
    let m := (l+h)/2
    let p := ps[m]?.getD 0
    let fs := divisors p 30 1
    .node p (fs.length+1) (fs.foldr (fun f z => f+(z <<< 48)) 0) (tree ps d l m) (tree ps d (m+1) h)

def v0 : Nat := 0x1d09b710058f1719cf110f123f1902b70a08bf082f18038f02188f18079f0010cf122f0c1f0e03f71603a702c30001970d04cf1b0c8f19171d7f07b00510c7592307870188201f1b01df1807f716098f320e06e71d019705f21205cf090ad72006ef1d01d719771001e723019f1301c702f901c70c02971308872201af1e07d70a0797182f690b2f0f039f1202970f02af1d08bf1e01ef0707d71504870501871f7f1402ef38dbd71d01970c04ff03a91903af01950102ef182f01a102d4eab52003b715372106c7130f120fa7028b0603f71a01a7160f1805f71d01af1705f702fc1f01ff0c3f25371d01f71f0297160197167f183f1103bf1c03f70001ff157f1e02df1f01a711e29f1a03a71c03ff1b2f25270f04971601c717171802bf1e019f1701a71a570c1e029f0c0f7764028d0001cf1a371b0f27471a27219795242f1801bf0bd2a724172a1718b1160f291f2a4f01cb85812d2f2f0f360f
def q0 : List Nat := eval% seedRows 128 0 v0 []
def v1 : Nat := 0x1701df10028f0e0a8f069ef310770b02ef0c25ef02018722dd088d0401a7110ec7030abf01f0b4851a09ef0c10870d800e4f1b0bd70909871e9e811931970405cf140be71909df061cf70d09a702670a13f7100cd701fc0c940a1eff42a1131cf70401c708098710670b35af0e959b1302a70c0f19bc83100dff0f0dc7045f0c6f0de509570647051f03119f1a1cf70f1c97101997050f0801a704099f0e32970f09b7100dbf1409bf0d76173724c20d1eb70810a7066f111ad71ad8e70f01f70a058711018f0b0abf150197170897097f071f15850907df0b059f1e049f0c19ef181baf120f190a870c01af0c0ce7100f104f26091f1b04d7760f08e7197f14068f1c06ed1208870837c70b2f1104af131bd7090ed70c05bf02ad0d018f0503b70104d71c17af136f16271203af0da6110f05770703f714b3d91319d71c03ff130f03fcf4e502cacaef2290e1241eff34bc9319c7fb1e04df140aaf060c970909f70e03bf110abf1e0c67080aaf1603d70106bebf
def q1 : List Nat := eval% seedRows 128 0 v1 []
def v2 : Nat := 0x25811022df0a289f0806e71602871401af13429f0902d70f3e97042f07048f02fa061fef0429a701a3b0151fa721270a03ff5de50502ff0b170d02df0a19af1d21ff11389f02a21af4111f121dd70a3710670a05ef16549f0b670522971f9c0801d7186bd7161baf0f470a03b70450ef0f01ff0b01b77c43b30e28a717068749e401c80417970e370e02bf1015ff094f1573af0f7f09370b31e709170e01af1502cf1002df112ca71304cf0c7710049718169f023f8f1503db02bc1415a7043fcf090180f11739a7060f0403b70902af0312cf0701970957bf1301971612ef09019f0d02c709470c1cff19029f110fbf0a08cf0815d708a40b67100f092f0c12970311ef180cd70b55ef120e8f067f0c37117f1827100ff70b2197040f0902e70601ff0f74df0f02870a0fbf0c2fa76506370f0e9f1967250f871b0ab70112ef070fa7197f190df70c2dff10579f111bdfdf
def q2 : List Nat := eval% seedRows 128 0 v2 []
def v3 : Nat := 0xa07ff1001c08f050c9f0f03f7060286ff06048f0d01cbf70d5f0f3ec70f471f03bf0f02e70d66a7100ad714338f0a8b0c17df0b04c40538d70396bf89207f116987054dcf03b2018c09b1012adf1067111f113cb7080ddf0901a8e70e45b70302a703358706ca02f61c3705028f0836a701be07019d9f0e0ccf042a8f0f470a05871420b740e6152bff0c14d70ecc018186051dcf05019702eb100287072eb7056f0f0bbf00019f0501f70328a71be4df16088f04cab5e51756f7060dc72da90953bf1830cf170197970d7f0592df1b13871a2fa71305871c1dbf0806d70e5df71509970d770d01af0d0f1903df0902871127af039606770c1b972f800a06af05e38b197f1624ef040af7220902ef0804e724f4050abf019604418f0334f70608d709e101f88515371428af0850df1204bf1122c71101af0701c70e01f7102d8706438f038566e10f1dbf49b9070ce76801db0922f709d80810df104f0c0f0603d70c01af1199cb10448f1a08c70411d70849809f
def q3 : List Nat := eval% seedRows 128 0 v3 []
def v4 : Nat := 0xf18ff157f0c02cbf70e8a090183a778a30072970408ef0702d9cf094f870c02af1111c70d088731e9038968ae1614ef05a11259af0426b7013f021f02ab0a109f0d57f701b9910737e76cb807f105ca04088f0001f7050193af0c11bf050185ff0f7f0e5bbf0d1f0778cf087f1202a7082b971e61970e01af0e02d70c02a7c70205d70723cf12029f1201b19f0e05b70e48d70c0181d70e01d7170caf1103870a54f70b07ff018bcc0808ef134faf14ad4a055718b201418702a50bca0405f70e0f000187018fb4065f970716df0001a4871202dadf1506e71201af0e47a71101af020192ef030dcf0604d7184c9710370261970a01f70501848f03a00c78e7096f0c4c8706c6030ca7102d9703079f0340ef155897139ff1120cc72b6c550201cf060aef3dee07018f0ebe208e0a01af0e028f0447e71667070c9f086eef0a04b70861ff01930747971206ff043daf017f0f1f02ed0a4cb70d47157f060acf1541ef11018be4af
def q4 : List Nat := eval% seedRows 128 0 v4 []
def v5 : Nat := 0x110f870a10a70d0191e703c50533a70972e7018dc00f16c7131eff0d0183d70027ff29029401cd0514b70a1aef028983070182ef0bb1021ad7038b06170301af0505bf0001fac701dca80721e701d1d80181ea1301a8871c03ff150488970f01a1a70202a3ef062f071de70509a7030ae7020187970906871b370d01c39f0905d70702868f06ea0319cf09db020185df48ae0198e605170b05c715670d05970f04b70d09e7060a8f070397065797020185df0d1da71207bf0198e21017df019eca0359d7080297090191df0802af1412d70501a38f03039f0147df0801c2c702ea065f0620a765e30e0191df4c07019df71019f71101870d0188a70e01d7090b97157be70a20a70901af0c01f70701e4ff006f00470302ff0512ff0701d70c019f0707e779921111bf0602f7b713c4037cbf0298a40c08871a788724f8a523028f019fddeb2002f70380b301c901950c12ef65a01702ef127d8f0c52e701a40d01949f03d004c005d67402bc67ee1467181b975be10d028f0601eecacf
def q5 : List Nat := eval% seedRows 128 0 v5 []
def v6 : Nat := 0x1209e701f3da02058f1aa60c1eff05d6de010f8f0c0f8701fe9601980404b08f0802df0b01f9b71d028f1001f712eccd1e01ffff1a03a8df055caf04f003cc0602df0614a716e50608970001bee706881901f7f71117ef0601889700049706249f00028eaf04892fd007a50101e5cf02f00505d701aea10403e70605bf0a019aff04af8d061b9f100491af0e01b6ef13930c0db70701b704f7fc21e1e90d01bf0501cf0d67141aa70c23bf0b019ec71023e70511bf01e05de800018f040c8f24c1040dbf02f3d60804b7064f8f02960701970102af0211b7030cdf06fa120baf04a4019b82044f20b102c3c8011f0322df0856df043717e50902a70201b8f722dfaf110fef1fb90109ef0401c6f7055bf70b22f70817bf0e01eecf0528df018fb606370b09e70f01c38702058f032fbf0552b701c6f31403ff0e8dc50e03ff0604d1bf0d04f70946ff22038f1101ff01d3aea31f01bb870d03ff0c0181b705038f0c1ff70d09bf0801af0706e70d01ff100184af03aeb98d1704b71001dbaf0d20b71d02ef0401871d7f0802bf0f02f3f1bf
def q6 : List Nat := eval% seedRows 128 0 v6 []
def v7 : Nat := 0x12219f03028f8702d9c00d16c70203ff10099da70b02d7061faf0477b71c069f0e01e7180581bf56c20c02e2970203be9f0908bf060a9f103ddf0602a4b70503870607ff37c8120b9704049dbf1b11d70c5baf0702d38f0505af16be0233ff02a0e004980127df08cd1718a7028e07270802ef05088def0705af010392a70504d8af140ad1a70801c70204c5b70b02f70804b702379f20fb0296ca0806b70337021aa70602ffa702048a8f0209cf050f02f50221e724e0067f02028aef0c9e04f212b4026c870702b2cf0233870d14970403cf0f01bf970022ff0c02a58f481301e68f020d9f0426b70546df3fbb02a9e301f9002f0406bf7bc20a05cf032f060587054baf0501d38f0203ff540307a725eb0101faa71f4abf007aef0601af0b0bf70524c70c02f0b70fc305e901feb444ea83131be70901fadf1202c0af0c2f07048f0702ff0728ef1105f7120281b7050f9f1a038f0e03ff050ff71403d7060282c70b13df13e6f51003f2e70208a702f8061abf0788052f04b6037f0604a1c7af
def q7 : List Nat := eval% seedRows 128 0 v7 []
def v8 : Nat := 0x151297040bf7170fff0a03ff060488af0c01af050887c7038d0708ff010287066bf70513df070dbf027f0c07bf0503c9cf010bd70c1d8f0907e70003ec9708cfed02ed0904809f08d5dd060a8f0d13ff0e03e487090f0ae6870a270a01871202e71807ef004a970503b1f70d02d4970d03f9af0401b7d70f9a08950425e7037f0020c7108a040390c7151dc70412c70d03f7bf0e02ccdf0104b19f68269207098706049abf0510f70002d4b710069f050bef0b02c7ef0323a70508a7ef047f0408a70ba30b670208ef0703ae9704d8990009df2b001a870b118f050393c7061ee70201e7019e0a0ad70509e7b70336d7060f870b33871202ba970c02ef004bc70b29cf01b8a601bb10980d9c0017c708ee35f2090ad70386b51102e0ff0201a0d705e91055af1efe0302b7af52138b088903579f0104db97062d8f0111b70617bf0b01a08725f00c0f0a02f0af0f36bf2ec102da0501b70004a702d2920cfd931849f70f01b5df0544d7062ef70903ecff044f00018f0202ec871526d70a1eff0a06a4da8f
def q8 : List Nat := eval% seedRows 128 0 v8 []
def v9 : Nat := 0x42d870301970f05a387158c002bff0537e724b010370efa01f80408b0af1450ff0908bf0a05d5ef04039f090ebf0601a597076fd7490eefc60d10808f0a01af0e20a71534df0c0ac70504ba870107df0702ef0001af0b0999cf0e4faf033def061cf70506a7050cc70403f5cf0022df0308a70c05d70606cf0304df0717bf0e09a70427df0604a3df0101b2970708b7af1e05e500018ef70604aeb70adc0101c722f401d3e1060f032f04e6a00917e70e03870026a70a229f0204d70a31bf06ba037f0902f4f7032f46850703e38f0d658f03e69a0404b7094baf0437178e1014a71367e76e108c7d051eff04a8a519b80bb1638d0001f2d70905cf09088f0303e71508c7092f87020197010c9f58de0109ef03a6f525d304039f37d5000c9f02c52fbe03a3e50e08f7018be90601ffb70d02d707199f0e0da70351e70805b8ef01f90409df56ec03c481091be71704a2cf0ee7e30b7f0707c70915b70104e2ef0b8c830e0d97035faf0186e9f51303cbbf2b89040bef0308dea2af
def q9 : List Nat := eval% seedRows 128 0 v9 []
def v10 : Nat := 0xb02bf14e80fe008fcc4042f000f0046870621d70305efff063baf33d60506cf2d8413b1cc1578870e5bc70cce1bf8080583f71402ff1b018701db8506bc0cdc0302e0d72b0403d701e50521f70ed936b50128bf0166c70bd3a80a3f06018ebf0601abff0c9e0204f70006c70505df064dcf0128d705cc0422df0449f704d5a8018807d80306e768d20ace850203fba70f01af0332d70c05d8ff111db70faa05f81d1def05308f3bb80001f704f40b0ee701099ed70601a70210b7032c8f074cd70211bf0b0597ef0502efa70122d70005bdc70b0c9f041abf0c07859703b5bc0ebd1205efc7121fdf0b12afef0b09b7598e0601eee7150f0f0bef0f3f0f05f5c71309f707048702a4ac911103ff0f03fdd703fb060ca7064def21ce0b17bf0a2597091ae70c06cf0b04a2e70a33b76bc30306cfc708370b07d70c1c8f0a3c8f0828970a03e70304f7e707f9679908f10efe07038aaf01a2e0090489df0a23a70857af0a17bf0b04c58f03fd09a6066def090ba3d8ff
def q10 : List Nat := eval% seedRows 128 0 v10 []
def v11 : Nat := 0x1c4e5030786df0a08df000ca757a80005a1e73381851201af0504ff000197199603470311c7077fdf07d9b96f9fcd1308970301970302ef010f0215c739ec3fc31817d00ffb0607e09f16028f1609ff1606a3bf110287ef050adf8701fb09ad0101af0403ff054c9703a201088c871413df01a0e4811408d6870403b7047ad70205afa711d60503b1bf0b0f0f1aa701bd860a3a970607eebf1511bf0108d70d4bff060fff0925f70d07c2bf06309f0b02d70301d9df080f87020ea6af03774604cb05861385011fcf0ab10501858f740016b70417026f041aa70123e71cca0a0c97040e870007b8b70d9106a40139e70217e709118f01dd079ccd0d7ad7000fbbaf2d96020f871033bf0601ef0307e4ff198511bfc50c07e8ef1d0aff0013ff01abf5000db7df1207d9df0d01c49f16f6020ee70501b1b70a0688d7110d96a70008cf0309aaaf028ce00404df05a4c21009870c06870407b6a70508d70501dbb701eec5bf1706e71203a7e70338f734f10410d1870010df000df70207c70452df0ffa068d96480eb9a69c
def q11 : List Nat := eval% seedRows 128 0 v11 []
def v12 : Nat := 0x902b7af0998ad0647bf0901f987017f02a44da20705afcf100c871b0c8ccf0c25f71603ff0824fdbf090df7010195a7085cef030380ef1117d7090f0d06c98705c2b804820e01f08f0c0688af0701a70223b70901fef755faa1103caf0718b70501af0a34df0903e70e08afbf1e96850b01fecf1517bf110e80e717f4034fff09408f011ef702228f08169f09b8e87c019b800b0fd7000193e70306970f03ff0ff874dc0006ece709a5db11028dff0b0aad97023bcf057f0116c70341d70015a7019502dcab0d2dcf08c4c454b90801b89f16c60a0bb70ff4d301370015d701f8c807370b0bbdc71002dea714ced3120afed71320acb75fedb70e16f70f0187e7020a94df0c1181c701f4ad0f05bf4a85092fbf0501970108ddaf01ac02088f060aaf1b698f000ff70831f70008c3ef027f0510970b20a70301f7035fa7030198ef1efd041cf70110970610dcdf0102a5a703810508aac70e8e3af50ea0023a9703949c1cb90009f8df0029870701c2df080d970b0def05b5e90338f70011bf45f435ca0606facf09b6f30303f3b70312f185af
def q12 : List Nat := eval% seedRows 128 0 v12 []
def v13 : Nat := 0x25d115a801239702de0857df011e870228f70296d5070ba78f41d9db197f0e1e870f40af18eed11759f725d33f9d040da5870a5fa7140a9bef07670401e70a11d703028fbf01169706129f0d0caeff03deb10178ff0223cf0dccae160e87000f8f080f870503d39745b10ada98120c87006b8f0d02aaaf1111bf0806ddd701849d119b9110c0f4014f0017a705ec0321cf040eae8f45b30143df029fa50f92e40319df070d8701abf1040ccfc70d03f701944598063ce70927bb9f100f970f03a59736f80914d7030cef0209c7d70807ff0c0ae70517ef09018ec71447ef0301c59f23f418fa0103ff0505c5a72e9d021abf02fa0027e70182d32db50910af0434ff040189f7040eaf0517b1ef000282970d16af0702dbdf0613df0c1be701950002af0b0187af025ccf0401b6f709cfe30fc2779e0223ef0415b6d70101e9cf0922df050591bf003768800318df0833f7090bcbbf120cd7000e9f0c01c49705459f6ede0cfb0adef510029ae70c09d4b709b38d7bb1040494b73e81000ecf030b83df0e24cf1997b4bb
def q13 : List Nat := eval% seedRows 128 0 v13 []
def v14 : Nat := 0x37ea05890e538f0e98f0034af7020295ef06659705039d9f16e15ed00164b711a888025b8f007f07f502f2fd7c1ace67b50207b3cf0104870306cf1112f70321ff0023870911c3cf0502ef020fdf140dff09aa0238af07fa0169bf2483020f8747eb0206a70001decf01adb2020cd7ff151f12268f1630ff03efe3000889af05368f020389970872cf040deee707cea601a9b602a3d3000da9970f22df044ff71001b4cf0a1292b7020a969f2aed2c8e06fd820aac0105ff0102cb8f0a3287154e871234e7020ed7a70530bf0377ff031a97050191bf0f42ff0215bf0816d7090eed8f02370803cf052fd7042d9f0449f71102dadf081cfef701670103bf0c8d1d8e3cbb01a5000288f7760604c703128704048f062af701a3ec022fbf091eff040e83bf00699f01d7bb01f1c6002d92d7020189ef0dd00a0df74cad3fbc0f97ee2801c1012731e001b522cd9d0c21cf1001fed70d0defff0a019f0702d7072bdf002701a8be0f03a70626b702568f042ad3d70b1fa588df
def q14 : List Nat := eval% seedRows 128 0 v14 []
def v15 : Nat := 0xa18ef02029ebf040186970401af0b458f0201b5ef0301a29710ce901103e0af0406df042eff0f02a6b70b1994e70f670957070397073fe77c0401e7e70451e701ee0401c3d712deae6f9601c4f00a02c7870821e2c7062c8f5fe3051af2ef032a8f02fd1e8b0214f7027e970204c7062faf0a018e8f02370003a3d70c11f3d70381954385020f01ae94cb14c2a307dea512018f02139f0301bf059e6ce0030fb7df0fd5da0357022c8f01ad8207029dff0812cadf04d4830c2faf0005aadf03929e1693b044b80fc1981311dd9703b6cb1313ceaf69e42c89a41328af0114c1b70222df0107af24abe502370312c7101bb70107af0386ec0816af0413bdf70b1eff0c01af0b088f0a2fb70201c7d7024297031bff11cf8b02339f0a339f2fea2ab2bf145f8f021eff1102b8b70222a5c702c4930180bd020187cf06c011e0950123d703079a9f4183087edf1933f70d0eaff726d502f5fd01a30131ff018ef30341cf0a019c870522af019ddd000bf7af01af867a109557b20437057f0318a70c0bbf010dacd70838f704039ae70f2690d7ff
def q15 : List Nat := eval% seedRows 128 0 v15 []
def v16 : Nat := 0x6f90073f70001ed9f0219baff3ffe2ec25fa205f98d1dee9b650802cbcf0e17c7b74ba80201eda701339f01b2c2011bf70d05d70a29c74e95a60450ff0203fee70283dc54f814b4a1030c87070f07069f0a1de7070f0113b70607cf0c04b0870e02a3b70a910be2f81a000ee72ee460fb03b4c90031df01c6f26cd01492c31adfde040591e70205cadf00348f07860c018f0631bf0227d70601b4b70a01ba970664df02869113d8db028bc00264b70010c2d70019b6970258e702c68c019d8b0201bae70408e79f0334af02ebd60516e19f11028f0b31970184ad991001cde70731ef07fdc39d18048cb70101a7012ef713c393085cbf1504f39f0b0deae7107a8f0216dcc70005f5c70101af0405a7ff010197ef03039f56000dcf04a0f80912bbd70933b70801f7c70d02b7ef0a14b7bf022fd70148b70512ff0333ff0101a6af0381f4060ac7c70720a73e8b0d03ce875fa2d2054cc70943f70106b70814a705019ba70c30cf01a78e0705e4cf0c2dc7090d95ff0625df0993d10951b72fd30994ec0d02adcf0410bf100287af080bfa870015c70828af2fae81dc
def q16 : List Nat := eval% seedRows 128 0 v16 []
def v17 : Nat := 0x1fa8f0403ff086dc70e399f031dd6ff0766e7015a87110adf0246f70d06dbf7043999b704bd0101889f0004b7058f8e05cc007f1f8646aa04219f030de70208af23be81071f9dc70206e75dfd022fbf0e920b01ddff0e6fe7030190b746ae1ca5cc0032d708becc0138ab973c9401e99509d80301d3b71cfdba0294960702ff4683d8080ca70b30a70421cf01019e9f10409f0102a09f1a9f860181b51b1f8704670062bf03a0e30b01ac97085f8f0219d4ef1316bb9f031f8af70605adaf0c0689d77d8000078f11c2052b8704088f0f0f06b1f50501a7062d97037f04850801bcbf003ad702c89e102197031eff011884df0e01971201f70d3cff0a1c970e23a71503e713039aff063dff071ae3970f3f870b03ff0c14d9ff000188cf0202bda7033ddf1a94e50507bfaf0389e218d953b40104bd9f1598cb0c028f0a39ff0a1f0304e89f02d9bb0016a70040b730b605168f0230e714e08b0617ef0913c70102a70a37030288870b11fca76201998d03ec911ffab502589706f7bd18f4990135a704f5073ccf3a9dced8
def q17 : List Nat := eval% seedRows 128 0 v17 []
def v18 : Nat := 0x73ddf09fe910a3ba7032fd70148879707bdb607049eaf0422eaf70220a7072bdf0901970238df0da6fd0403bf0308e70314870b13b70711b70701bf2be60902acff0401a8b7061fdf062acf0621f0970102ef020dc758d940c50001bec70601939f0d5aff095cef0103f6af0230cf0028af061d8f4392ba0021c705d9dc1f920304c0af57d220b4b301cc83229233800002e48f0c8ff567980120c38f07b8cb02439755fd09018e9f0904fce734c50413ff001c8d970121fdd703d389238abe026c87044fdf0808b3cf0267ff24c5980187d60405c78f0001b2df0eaadc0401beff022487023faf0005e70905a1df0a0396c71a9fe812259f2685100197279d8d0f3caf0871d70c03f70507ff0183f802c5f602ca017f013af7036af70671bf2aeb0c03d28f22bcf52c8e0b69e7020efdc7004f0a6cef0301abf70904e6a70957870617bf044bff0e1c88b73dd97bb32fcea00f019712688f047be71360b70421b49701838d0495bb02148ecf0199b41bce000dacd7001bd70a4b9f0594f50c46af012eff0c01eedf0c01e2af071ea2df0f70c745ecccfe
def q18 : List Nat := eval% seedRows 128 0 v18 []
def v19 : Nat := 0x60ce16b1b20201cea70804d2d702878005d6c922c9cd0b7ff70211ef0a019482c707019087016adf092fbf0048cf083e8f070ce70063b71402dce701f7de030d99b70dcfeb121b828f7a890384005fbf011380df0303ff13039cef0d018487100ae7021bf2df0105a719ab0202d9bf0405a687043ff7062b87020ac70101aff70024bce70b60ff0d07d0c7070f032fc48f0f088987067f0a02970a01bf0a01b7025a872bd410bb0d248f0860ef070d9f100dff0202cfbf01d1c6003dff0102ee9f0e53ef23e4957088060a870001a6df07f84ccae90e02c6af09018e8701e28b001bff0919bdc707a7a1049ec0003c8f0309af1ffcb40a03bf0001849f0a04e8bf0704a6df0a24e6ef0106a1df00778f0802c3873c8a0201a1f7000184970333d70002ddbf0006da87051fe4d753ae01f1ee0273b701588f0648df0201970501bd9f01abcb02f4ae34a0020f0128a702178f20d0d81f99b2014f010886df0232a708670201bacf2ccfee061ccf012c8f34ab9d28a7e11058df1021d7bf01e1f006ece30f7f72bef91227b7df59c7c90403e70e78ff0101868f1624ff0c27ad870152d4d68f
def q19 : List Nat := eval% seedRows 128 0 v19 []
def v20 : Nat := 0x16ae02f9a149b632a80107f70603cf062fd725c324e20069a70852bf019ac9ba136df703be03019f023cb7100a97109cdb0d06d5f70602deef0680ce0c9d0960df25e4f3178d010bf70b4f086e9f0104870b019f020cb6a751cc18a5f50dbe63f1089ddc2ebe0802b7976fee368801b991012ed70701e6c72592e11101a1f7358a850316c70a0996df37d79f119f0c7bb7030abaff0bbc17a25a9840e203c00208af0a7f0b2705049ddf02689704c3cd0003a9af0626f19f03f604f5f40301f79f01e0850006bcff0018858f45c131bed9016df70205d1c70195011def08daf1030ef0df0c85030394b701ffc40765970163df45ec002d85cf2c34ed1132ef0c01bbcf01dcb10867ff14549f0503a2af7b0103ed9f0549f70043d701039f0475a725e0e40233cf0801ccb7080a838f0316f69f7e070198f704d7a40103f9d70704e1ff08ffc50924dcbf002705e8dc0906838f0001a7053cbf035897020baee70102ef0439cf2cefaa006aaf07370804f087012befd70001daa70202d39f1326d70102cd870601af9763e9ffca
def q20 : List Nat := eval% seedRows 128 0 v20 []
def v21 : Nat := 0x4dbe601c7ea02c6000296cf015eaf0151a70201a2c738bae901950103eef701c0ea05f33dda01ffce0188b9d10f019f0ac3e5125f05018387093b870a18af0f0193d70815870302c0bf0438beaf0288cb1d37ef56f99b0b3f086f067edf1a2ad714860106dbdf0737add70e7b87122afeb70e01bc97050c8aa70ddaf50f31cde70101b98f050ac5b7020af0970701cca727e43fe50201af4ba0096dd70188fe77850297be05bae30703a3ef012d9a8f0d7f2ed5d51101971578ff0e01ff870c02f0d70d85802b8ebc0a03ff08778f01838c0628fea77fde50d60165bf1aad0704f7bf010ab2af072c9bf70cdf9104a0ad03afcc019ebc08d7aa02038f0326cf7fcb2a98c1037f0c01feef0902a3df0202fa870607a5970104870105b738bc01acae0fc919dd14a22aa9b10703ff0716af130d97033bef0917ef0604eca70f098ce7051ab89f02a102e7ad03049dd70385bc023ef8c701baa6010288b73ebd9c0102ef020b8f02e8e60338a70638bf789e0403bea702329a9f0c98029cec2bd932bd0dfbbe083b87a70902e9970b01c3970b2ff1ef2571c9bdc9
def q21 : List Nat := eval% seedRows 128 0 v21 []
def v22 : Nat := 0x36e1b3084baf0bd2a408dcb23993f50002f68f080ac2ef0802b6b711bcc567fd0ccb8b0033ff1038c79f0221a744c801c2c9010ccaff01c9ba1f98db013def00439f0605df0803970ab8ad0517bf022fbf0761ff269106018fff0401c6e70604dacf0bf3ed0533aeaf0f818b154ac70201ef0345b7143dff0621cf0701fc8709fd03d1f30a02b4c70701a4870004970601beaf018ec40016c702b0de0007e705039edf0937afaf075fa778a10b93c9088ff81ce399012ae7070fc9970e02bc970736d3a71b02d601b9c31cceeb0101c6ef048cb206cbf40002acd738f2890b0299ef0443c3e701defe16f2003185e702cfb5199be80306cf080189b75b8e090be6e70701a8c7060184af0a05d3870132a7c70992c90701aaf70613c70902e4cf0c04b1b70062bf0059a7013ca2c70806a9bf0309a1b772f6c30e0009df01acfd002c8f0192be31e25308abbd077f0301b6970201daa7350510f75b960383f60122b73ac89e00377c10930201baff01d9840fac03dcec23a84d8a5fe002938e39cbb40135d702979b04a4e90b95c3018683f1ce
def q22 : List Nat := eval% seedRows 128 0 v22 []
def v23 : Nat := 0x207df0101cba70201decf0295ed02019f01b2e507c7ee010484cf0db48000418aaf000bf7079e980106b6df0006ecbf34c00301ede70283ba32f9f90ac2ca45ebb201098eef014ecf0d04f1c70872af45b5fe0b8bf205bee3020296ef0611fbb702d6e9558ba4004ef4cf4297891401a8876ec9e31301af0c01fed70b41b8bf08bb900a8b960754b70d4cf3cf01b4f901bc8b01b4a0bd17978b0c01af1401f6cf060690970201f7df46a3f304a2f10777bf0101ab870a5dff0006d9a70501a6df0186d9a2010bcf52e30643cf49b80023a709d1e60202939f060197056fcf0121870847df0724970197cd0306998f0763e70645d2df0559d70801970b598f18a60167c72a9b40b500048b870801acf70d47aadf01a1a501cb8a061ee70110f702828211a18f05038dc7388e0516df050b8f070ac4f70145b70601a8e70a65a7000184d8970101a1cf56da0cf4ad0d48a7af6fcc010aaf07f4da01919565011f0b189fd70199c80205fedf0067ff074696cf0180b53484339b0401808f062e87050f0402cadf060788a7050586d76fd41902a19f2a8ed603b4a904c09d01d39102dbe20054ff0537060199cbbcbf
def q23 : List Nat := eval% seedRows 128 0 v23 []
def v24 : Nat := 0xd11cacf08039f0801cb8f0d09b7012dfff7029eb60f9dce0299d405c08e044da4df02d30bd1e40005d4ef1cc38502f2fd01fc019b020187cf0fc98648c7fb080af39f0602818f025afff70417ef049fe2017f0106e9870202fd9f05eaa472b505039bff112a92b70101af03fec907019ccf010bb4a707a0c9048cc84791fe060c87039782bb01a4d9d51618e72790c50d02ef0e01a8870702a6d98f000daf0302ff8f6983055ef700598f0704c1c7084aef01fc830007acdf16be881003bcf70732f3ff05699f05cab2002398cf0c0bf70501f2970923df099cd30c36c387020dbf0001aedf007eaf0dd4e101069f0501af020fbf0501ebf70601c2a70702a9df03869e0203808741fefe0d01b98f1b85b3080ec2ef155dd701ae0606ef55e50c44a71708c701b39e0b02ccef01aad506019bf70146ebc720c5c30202f703b30a02f702a4c71002e70501b6ef36a5131e9703ea061d8f0848f7000b9f060f0501b5ff0d01f5f70705ca9703b5dc01ccab043c870002d087074ca6870001a1a70603a0e703fc8502029f8702dffb04069697092da7af010fe58702fdf647a2e87fb60407acd70103f5b70e04b3a70f01e0bf0a52abd701b4bfd2bb
def q24 : List Nat := eval% seedRows 128 0 v24 []
def v25 : Nat := 0x1b4fca90d11ef26eae70707b5df0432ef08129ecf0702dc870188f40740d4af0de09a78d6a40306a6af168dc327aa65aeac0801b8df0602b5870c01ffff0409959f01d7d612ecbe57cf8e0504e5970103b6cf12ccac03729f0dd4e30704f7007bedb70159a704078f0103fb870065948704b4208e04afa80246b701c0a12eed012d8f05e96dc600109f0123ff0aa80403adff0001acc702b4ed800201e1cf0703b70240e70e01b4ef0a12eecf0608a1af259a7aea0058af02d3d24bc6a10501c0970102a5c705198eff0cd8028502e0db012cc88f7bd001bc900edc01eb8461f9028ec90bc483049bf617b6052eff039a810481dc0663b74d8f9101a293f51a91870c14e6df0dd8a30957f2ff0302a3a710ccde0e01e3a70601b7e70a14d7970c79ff007df70b05df0b01d6b7458c018fae058ba405e2c50809f8ff0291864ce1883f821286ae05039bd739928302de7bd017ffeb4de4900101d98f08bf9e04b2ee030296bf0ba9860501971df89d0885c41ebe03ce960475ff0601ba97020197a758bc830e5ad70798841503e09f0405c70406c2af13e60003b707c2a200219f0001b5bf01cfc8cffd
def q25 : List Nat := eval% seedRows 128 0 v25 []
def v26 : Nat := 0x107bdfa703039caf0e01970007b5f704059db70710b6ef010394bf0201a8e70f01e3baff0396f103b79810d6f60101f7030de702deca000ebf02a496000183af7ba404fdbe02e2ae3a9363b50676cfcf04039b8f053aef5c8602f0940103ee8f01bef00259d7007fc701ad1dd202f3d607a18d6bc5a80411a6cf14b6940101e6b0a726930287f66ff60504a3f744ee0ed601a5fc73a9c9028109b2c32098000be77783000d9f0284f803b0c40290c3b3073d870501cd8f4ba50504a9cf0574fcff04909e1470a70002ef7507f8850505c6ef0907fea70369c2ff140285ff0f7397147092bf10668f8f021589af0215e4a705fd830722cf0701af0b4aff0508e8af002fef1efe050adacf0004e3bf5c9ba91001f1df0f7f0d04f9870b01848708088997087af702fbed0207b7ef60dcb60713f70902d1af0184fe0b54828f04039f97010efdcf0601c8bf0602b5e7030bdadf0271f3df01e4bd0586f10296e325f501ad32d405c1ac0202b99f11b5f10555a1bf0869d717b40760e70004f7f70684d20108a5df0608ebbf000183df74fc58ddb66fc6bf0c1aef0233e70001eecdba8f
def q26 : List Nat := eval% seedRows 128 0 v26 []
def v27 : Nat := 0x65fdaa05acf8040dbf0101bf10bd6cfa95022cff0119c0b70970c70101c09f0909b5af338803c8f56f81d5000bd1e711b1840b02ceaf0303cb8706039f0f03c2d7001dbacf0006c0ef19e898016fcf970305d1cf01ceaa0002e39f03c0fb0ed5fb03fff460cc1a05a3ec02efc138d1d00f15e70454cf0101a5d701019a8f5e9c042f0502ad970013c7074ff703dcc6080da3ef1191860301b8bf67dab10102af0108970701970125870764d70f01971001bfef04f7860288fd0303cec7029f8a0203c9b701ebab01eb03f3f601ea83042bdf0204f8ef29f601efe071b6c50c02d6e7036d970711d0a70bddbd03c2cb0164af4cf3039b853bff8b061bfbff0508e5870801bbdf6bebfe0a96a02efba203029ae703dcec02bf900004e70018e6bf0583f202b0986780800a0df087060197077cf1df3b89001e877e0606e1af0401a9df090de1ff004f8d9f03acee02259f0191b90aaea60bc1ab0299d1001e8eaf0601b702a2ee52a017fe8e0f0ac7090197cf0203f8870001eebf120299bf0b77becf0004a8870b11bf0504e2cf0001f5ff067b970003f702f793160297aabfef
def q27 : List Nat := eval% seedRows 128 0 v27 []
def v28 : Nat := 0xcc7a003b2de7c949c10c2ab73be001baf0601a2f70507a5cf02cbb501ab9309f5860398f9039e0201baef0d07d7c433996181bc04c2aa15909c0001ba8f010189b0d75dcc051190ef0517bf02018cef0502bcdf0bce8e0189a8f03bf315e2c90df108b906ccf304aaa20001c387072bfbf701aab1fc21bad0057ee98f0a06e70c05a1970c0188d6f709e4aa17be15a8c2039799097f060196eaaf02ede2f903649705108edf0a01af06019491df046b8f027f0494f602029dafcf0217ed8703efcd0001d1bf055ba762a601e8e60fb6e1030180c1df0ae2ae0101afdf0c01aaef0d92023c8f0423870715c70531e7055ad70441b70802ab970702b0d70404cddf0191dd01faf00e04a9df04b0da018688f000028a8f03cbb0218203cb040c8723d30305e3f703e6070483ef709666b60314f1cf0104fdc703bac20284fa8b0812af24efe806a78b02b28c0181efe201d7ba28ad01aeb20598910520a70ee8832f99da02ec0d98f60473aeef0018fdc702b5d301cedc01038bef0902f3d702a49e0d0ddc8f09e7ef0709ff9f1ced13a8b70601d287014cd701c7c92ee5278302b4f6c88e
def q28 : List Nat := eval% seedRows 128 0 v28 []
def v29 : Nat := 0x450e5d70481f2018cd00c05cdcf0701c6e764e8cb0b399f0701b6e4ef0103ccc70102d4c70601abff0b04cc81f730cb0109a9a70f01f6870703a6a7268e0307d3af0a01febf0001df07de050384c70dc4f2072b84bf1088a79b1112d71602f39f0c748711eeb50b408f0c03ffef0864a9a70601d29f02cc8e03e0b50604eb970389cd43a7c60ee9859720e3a91013ff02f1860601f68f13beaf0b0fbc9f0203fff70107dce70963eca70511c70404a2f701a7c8030681c70c8dec0208c0ef0803f9af11be00049caf050adfe7018bc1950904b7081d849f1116f70d70874be606dffb0d06b4c702d50101a6df0006d9a7018599e50804abd7001facbf0a20aae701fd0303af060f0801f4ff09fce91475f70dcb01efc600018c9f0601a3f70801cff7109e0401e7e70405949f00088587088b8501079f04dca2038cc9040192808f3ef50403858f08298f03afd30289fa0e06c8ff03d0980404ac9f79f109809002068fcf05069f060696c7095ad3871c81aa0483bb05c0e5018de804c1eb28ac01cbbd16c35df1000183c0f701ce96007ae701b68e0f9f9a0dc5861301928cc70516a5cf0003ff0502f2cf04d1fb060de8ff0102af05fcbc01f0b901bcb80403deaf0402b7ef02e8bba8db
def q29 : List Nat := eval% seedRows 128 0 v29 []
def v30 : Nat := 0x1359de703d19a04e8dc0603929f0193fcad094b970702edb70192f401950032bf055fa703ad8e16d8da16d69563ddf903c5a429bd01b0a414e5b604bce9059d800406e39f03d5b20788a02c950152ef08ebcb03cac80195948009058da701d5b19c2897a602f8920801bbdf0021f6c70693e503d7e5120bcf076ce7488a0582820dd38c08b0ac00019713e7cb01b7b6a60f93db04a8d870d686088901f7a02fffd1019594e907ab910002ed970191be0d188d9711be0004acf70002a4f74ff08e03a49a02d90ce8e4010f0633f707d08c0104e0af092ec7095eafef54adb10f01d28701fa01cfac060deeff028dcc0b04acdf022aa703f2f307a0fa01bdf309820511d8a700018ab728ac019bc4b30405dfcf0d3fe70e26c6bf00039f080395cf01fce50a59f08f0204d8bf000b8287000ad70101bdbbef22cac502d00ed3fd08ccd4209ec90398f80495fc001af71f8edd05d9de05018d98e70009b7030c9f031abf0f02ebcf0806c3df06370805ddaf0333870a09dfa70d03bfb70fcb9d02019ce69f2fd20109d6a706058bb7011bcf0403d3bf0423ebe70c01a7a710038efcd1cf
def q30 : List Nat := eval% seedRows 128 0 v30 []
def v31 : Nat := 0x137af0a81d30c03a8d70101ac870501a9af01f0fdd006b9820f03f48f0d01b1f7a70301fcc7af55d2fa010bfad703fc49fe0602c1ef64de0401f3a70a988406049b8715ecb20178ff0101c193ff0f11c7e70508a6d7040690d70701f7e705d8e30501f7df040ee5e701bfcafb060bdc9f1295810703ff0a17e48f030187a3970306c5af05a6bd13aca903edc60690d005d69e010299d701c4c38549bf900cb0051f30b202a209dfa567fc01d6e2b50c01f0ff040ce09f0d08cf8f04eab804cfb602aaab03c6d90013b18f0283a504b08d01c6ed01b8b001aabde902b903d9bd0415b705a6b60f0995b70b269fd70401d8870601ff870d03cabf11e964c68c11eab8169394058598020bd1af0b80950001e083af01f10187990404ecef04daad32e1c1490101cad4f70003e70aad0403c2ff06e3f86ea3073c9f01bace10f0e50003ccf70001c88b9f028bb314d3b60706a5c703fa021be58f0603cb8709c0f101e5a3c9058a8607f6830104ccd704619701c3e3f80cc6ea01d9b10af0bc03e0c10298ab0403d4c704b603e88a02a69104ea84b00401970f02af24affb0611b70803a3df050ad70405cf0182dd0969d703bbf5888d
def q31 : List Nat := eval% seedRows 128 0 v31 []
def v32 : Nat := 0x9a199061bbf8707b5e90701fad8ff080197053df7057f02b48d06a1e60709b79711919803fc0682a50404acaf01a2fca90102f9a702df9b0211f2e71798d405c08b3afcc90102ff0312ef040c87048cb514cc0301e78729ccf60b04b2bf0e0317b738bbb50c01a4b70811870804b38f19d60001a2970b01bbdf0902d5bf0704c4cf0505eeaf19c20901ece3df0317bf08b8cd1104c0b706058fcf040ff70203ff0203d70605e6c70105f3b703fbdef73dc483150abedf128fcf0d22f70c06efcf0001f0adff0306c5870f0bffef0b0da2e7012796c703c9c8ae0302f2df02e4fc01ba8e05f68410cb0001b701f3c11fbfcb0032ff02feee0292ae31bc07a8a52efc01f1be34ee03d40ef68146ad02fab40570e701e48fc310c4050697bf06e5bd45b00401bbff05dcaa03028bef01c5fd1da50a949115fc0102da970201e98bcf04da03c2fa1f88d928e8aa0403bea9ef03ebd80ba8e60103a6a769cc0187d251be060cf5ff01e6d5860ef69102eb01deb003028d8f01bee302defc04a9f1f81199ed0402df0603f7ff020f0603ff0312ef0197f40604d19f0302d7ff0613c4b7081fef0801d7be9f01f00a95b90603fffbd4ff
def q32 : List Nat := eval% seedRows 128 0 v32 []
def v33 : Nat := 0x3b5bf28f9fb031f02a2a30714a09f04898b932fc3ce1d98dd07c39c0b03b30299ce802e940481e152f401e6a50c978d03dd9a0f820ffd0796f9778d70c8aa050f0b019bfee7061faad737b3a12dbdd90607eeaf0205bfaf0405d8b758ee0203eeef66050781ff01d5a906370513cbd70613f48f09cb03dab80401a2f701b4a00404e3df01ae83950709d2b7794589178d8b0001fbb709a9fb044f20dd1d0317a70cf306c4ae01d389b104f68e12cbb4071eefd7048ef80853a710a8e40d78b701e593cd0017a0cf002ff6bf0d03d1cf043ba3bf010a8f0602e28708c38d0003fcff0131ceff01e3b8cd0109a1af02eb08cbf929dea302ba9404c08201f7f87a91be0d92dd0c09a7bf0301d38f0687b50902f997038dca3dcbbc03cb9101cdaddb130394df01959a0e0383ff047eaf0503edbf0509d79f1791ce01ba962a9a8801cf83b50b01c3871c85c7110988a70025df3fb2a30e97b674b1bc0906e5bf03cece0005f1bf26b0ed053e8f0a0ae8df0801e7ff0601deffc701a6dc0312ef002fecef45b49e0385940001a8f70680cd0defc223e98101d5ce810412e71104bdbfdabf
def q33 : List Nat := eval% seedRows 128 0 v33 []
def v34 : Nat := 0x40c9eff0007ffe70408d0a70713ec87020cbfb706cece01b8b6d202c5880012f734d6f308e8e615cdba03959074a303fc965df401fee4c807aafc0736a8c70816c70705c08f0702a8ccbf53ddc925b19f07059ec70306e1f70cad91001b8709d5c10433ff0646ff870201ff8dff03cd0596ed07d1bb0587cb0204eaff04e982410197f906bfc332a10281b416d4c60105c9bf2ff90ed7f00102d98703038a8702e8840402de870102c8bf0503dcaf0001d287e76005ea2abccb01fa8fee20befd0a07ef023c9e9f049bea0817bf018ce9069dd512e5cb0102c99abf128f880402bda70755baff0589fd02d885cc37e3e2019802d6cd020ed701f8c6ae0f02a89bdf12fbe424bc9a0402b3c9870ad905ccd6800496b60b06cb87015cd70504a8b70d08a7071aeabf0902a8a3b70301d8ff0122f68704a090e501a600018f02f1b305ac85002f9acf0004d9bf03028af70413df07aacd09a8b602a2f69a101f0503838702828402bbf805039f040480bf019de901ecde68b90022b702c6ce0d0486f7030796c704cddb000af9b70802969a9f0015b70b03e09f0006d9a703a891619507e6e803058abf020ba7000483ef050580e68ebf
def q34 : List Nat := eval% seedRows 128 0 v34 []
def v35 : Nat := 0x1efa4c91f802e6a20403e0e733b501cfda5cea3fba820501f9b7029cc8ad050ed70818b706989e0306b7f70430b736020bd7040686cf0618ecb70b0adfd702e2adea0406b387339e000299bf0567970eb9f6007f44be0504acc70a0190e70eeca917eb8406ee8817ca9b03ece30c019fd1e70ee5f30a11ceaf0f069b9f000d8db703169ae706a1f837dab008979d028db6c00758df03abae030381df0b6adf0401970e01a3f70809abc68702d8a20462bf050291cf00018297031f0803eadf0303ee8f03dab605048ae70ee6f317d0fb5fe18811228f09a0b95dfceb0c01d70d0fce970601d0bacf09969675eacd0f2082e776b4e30b03f70691eb01dea10618b3d70125e19f0101c1f5ff0002df0102b70207ea8f0fca9e0129ddf7000793a721de0053df5d9d02b1e504f8fe020ac697029cbbf90a05bfd733deef0602f7ff0a37998713038dff02f7c609129cf701f8dd0303b4d7040cdcd70107b3c70286a79d06018889c7017f070697072f6a929f090b9f020ac70031c702058ee701f818a102d38d0fc50503c4d70d2be701e4930503c0870701e7e773fd047c870302908703efe90904d6ff0fd4d20005e49f09efab189094029d97a20405e296848f
def q35 : List Nat := eval% seedRows 128 0 v35 []
def v36 : Nat := 0xe9709e4b08b0f15ff0506e98f018c0002af07b1c402c3fe65f4eb0694a0038cf90307cff70198a102b4cacc60a50b04cf08ec950603fadf01518f02befb0810a701fdae01b3b104cbab1d88e20511fdff0eed8c0603ff01bbfc20fee201e6d0039988034f9702fcd01b9307abe10301b7938702a5e034f14092f007d9dc021ba4b746db020f021bc38702a9ad8b0308af9701419bdf0802ccc7010496df02bfde0502dfbc87029eb503d38c0c4cdfa701b7e50504b3a70646e4b70bf3b504e8b40305e7ef001efcb706ee17899e0412cf0c14b0c722f4b002bdf89114d2fe0002c8af59f60faa8017c9b009a1fe10aa0101e1a8a701b43dda08c263baa502bade02b0a4f90104ddaf079dac0189e00228e0ef1697c406e4ae060198fb8f06c6ea13bce6069cd60425ef09ed930005d8f70703f3ff0202e8d706fff301b9bdfb22dd05b3d801a390ca0a039387001d93cf1302efef01d62eab13fff6108dcb01b08a1bc69579f502b4b80901868f08cc9c0002aedbdf041885d74e88bd050792a70c01b0adcf09c8fd25b5d50345e8a70702a784b74487bd19af930003f7c705c18506acfec8ca
def q36 : List Nat := eval% seedRows 128 0 v36 []
def v37 : Nat := 0x21efab090ac8ff0408b4e70527e6e70d03bbddef031b87090cffff12c08a0703ff369d8e0107fdcf0385dce20bcdda14daf00d02d8bba70155c29f1d94f30c07efef02039bb2ef0bd69a0004b71df39f0601bb95c702ee88043c9f0206d1d70ec8a90502a9970004ce97000ed0e70560df01bf96000f0005a6df0003aa99a70c218713109f871127e2d764e504bb930abbb9042795ef0287b1062689b707e6ee02e0e8d11785ed0d07fc870d27d4870302a5e09f0208b39731eca520b7fc27cda403c7b8b805c922c5c002dca226cc0513f7f70288b460fe078440938902e4c4e60b03d39703fea8050ed70403b3ff029ef601e18626fef10781f003a48c018abd0007eccf0c98328ebb041f8703e3dc0fec9d02cacb02d1a8c4020db4e70414ec97070a928f0840d1ef0707c28f0b2dff040ee4ef0201c4d4d71e87a8023cdae70010970612f6f703a2cfb937d8dc0be3c90acd9360c29a03999bf915850001af021f020d970e9c830906f7ef1099b0360cadb60391bd0c15b1c700039bb39f778c148be308df9a5f9d9d03d59ff306cbee0646a704e298189ef80998eb0b0de5a702f0ebc801bead1ca9c409f68001889006bb9408d2e5099cea078bc9e2d9
def q37 : List Nat := eval% seedRows 128 0 v37 []
def v38 : Nat := 0x2d2f507fae90301f7ff1de5da4ae6a003a8b4ca0022df08d68312cbcd08018cd70f01c0af0290a80032b29f04b48e0703e69297020192ef0101e2970105ef099bfd098ad90407b5df0d658f02f9a0860db7cd0dcb8c21e7a80001af95ef08cc9e0a9c02fd0108a6df004ee5ef060f4ee0b50844d7040bb9d711418705709f0be8a50406e6d70a11c70409899f0303a5a70708d8ef0103fff707add503c2bdde070c8b8f1182b5050980ff0503fad703861012848f43b60478a71ea4aa0301d1ef0708ba8f0adf960203dba29f040c9f0371d70bf7fe08c98e010fcabf0501abff03049fff0502d70414e78f0341d087061b87070585870c03a4cf07a8ffea4cdc8c0addcd1d95f5077f010fc8ef0803a99f33ec001fc7a70007b88703c980b6052dbcd70308ae870104efd7020394a708029bff018bd801a3f408cff90014af0cedfb07c2f503bebbc905c1e003370682a4018ac3a97dbe0783a4f34f8d1aacc203a2b90403ef0307eb8f1fe0070f8be701ccb903d1b1880822b7df01b301c00504c69703d8ce0301af02088eef0cdfcc04a9ad0208beff870009b70407f7f702dc0114a70501dfd75dc10693a10301a6cf070287060887e7e3ff
def q38 : List Nat := eval% seedRows 128 0 v38 []
def v39 : Nat := 0xcba880502f0cf0201bfa7000cf2af0206d1cf03019bff0a02e0c70db4830b2fcacf1f9e8509ede201c9a503fffc2c9600018487030587ef02f8cbd526ebbe16fc850125ef013705a99d0503ae84ef0309ec9f01c6dd23de8c023c9bcf0bd90201a2ef2aaee301cac302c80397f807f59e0d03eddbbf22a54596ac351beea661e6b10c069bb70426df04dbdd039e0160bbef001185c704a491007fc702068bc711eed20049f2af03f393db11eff90552cbd70de8e204ebfc0301eef1a77ef40604bae70501a1a70102feff0901cea703bc9203ffde043af70b01abff010887ef0a0ca2e70986d107c6d512ac99091cfcb7070ed9ff49c28d06d9ec1d882fdc05c088798d01e9c00391f6c81304ba87089423ed619403e2991005b8d72aab000f95f7047b9723dbe10978a70b8bf609a4c90206c6970702f2c70301f7df049bbb1bf78c028cf00aa7a3010e9bf70c978d050793b701a9a8039edc890c0996df070ecb970e0183d2d714d1cb0201f2dcc70102c0bf07079ec70504b48755a2dd011ac5c70363b70503bbe3f702cdb009d1d60fad980d92e53a819a001aa70507bfbf0fb3b475dbb163b862e60983bf98d9
def q39 : List Nat := eval% seedRows 128 0 v39 []
def v40 : Nat := 0x585c4018e0005fd87030583e70dc9ca039e90994f8998030cb59703edf39203c81df6037df68704b3a00904cbbf000aa0f7012bffcf04baec8e43e3980c8cfd36f808afcb0314ee8f06b3cc0397cd070197d8a71589a40ae6d665eab20304aac9b70fa4e80fd5e00be90009ddffcf0322849f25b4cc0c1080b0af0428af050a8a87068dac0b0fc0970410df97052598ef070a8fd704ba8da8038201a6db0418e5d70501abff05ee9e0e349fb703fd08c5e2a9000aa5bf5eebde022497030dcae707aacb0108e6af0406ff970194288cdd040f929703f79d9a0021ef9f1106c09f0e93a301b8dd219801de910c0999cf02108adf070f82ef03b7f60ff4ec06999a0cdef50cb3c00492f68c0df207f0fb01aad50203e2ef219c01c6b00b94e301f39e15adb40701a8e70411c6ef0904f2bf4cb9bb05ede804c0e60818b6ff03bc85089edee507b17396099de034f004a18247cb4fd7840103a708e1bf49b7b508f8dd0487a7d909e1d81cd721fff50201a5e71cae9a17e4a312c396019ec9cc09e9da0d0396c922ffd50c1f0a7fef0e08dfaf33f60c02c8bac774d101f694a903cc07f809d68cbbdb
def q40 : List Nat := eval% seedRows 128 0 v40 []
def v41 : Nat := 0xc049ba740adee67c5f01fbad9049dc1900304849f088d020ce4df0b05bfaf0a19a2cf12a39de00a4ecf0421efe7037f03fefc0a0996f708c9d604a4d2060d969f19b8f604318dcf0601bdd4b7083a870d0bac8702b0fbc92e9def0e19f3c765d9f9198fb10b038bd5bf040ae18730aac826e58301ecd6a507fb040bd0ef0bb50101f48f073eaed733f598080ca1cf030383c8970180fff301169710cff10264b719b5d203048e97030dce972c99b3050586a0c70a04828701d9c33df105f3ce0a24b19f04a2f90d85f20112f8b707ccf3040493ccaf0811b2b701feeff9022dd70b82c503edd00501afff0402bfef08c0a60709c087080fbf9f16fea514dfbe1fbaa920c5d023ba14b3f504b2cfe807f880041d9ecf0839b70a18dbdf0b93ed03fdcb0401bdb710b5c61d93c10ad4b10687fe0395dfd63f9501a1c291068ef00ff7ea03fda5a02c8d03b3c60107cec722c49b0309aaf70ea3ec023ae2ef041e9eff0617bf090ae8df0205ccd7080af7238eb3072497a70485cea80179cdbf17a0cc05a5be0122e68f0005f0ef5efc1dffdb050effb7238dcc0590c29667960dd2ed018ef002c0f5030cf79f03c1e30411bf040aa1ef22d8e534da8b0d3cef04038f0b958289ec
def q41 : List Nat := eval% seedRows 128 0 v41 []
def v42 : Nat := 0x595b9a10aaf8c37e7ee43ea900c06e2870dc8da015999df04e3f9b212bb96019791bd0a01a291af06f6de04bab808e8d306a4cc043f9f04e4ce0509ed9f0062b2f70224ff1a84ed0293ef07438bf70304ed9ba701fa37ea0bb3ba42d8dd13faa00bea2de9e82dfee03fd0d5049eb3b123e6a904f8af8142a6bb0111e722d0c402dabacd24f9ca031bc5870303bf04028703078ca70aa8b003afed0305c7c7058e8e050f0368d702138bbf03979e0388c5f302c0d5eb0b44a70c370a05d5cf05de0cf9c4052acfa708b3e80230870476df05c8eb0b10bab70201bd8711ec93218af54182d009b08002e7a003f4d40518d0d70304c4e7970cbf850013c0cf07128ba70139b70603fff7070898af0b0181a6a70202fba7a7528d894afeeb0101bab728c40211a4972bffce020dc3cf0304cb9e8711d001a7bb019ee6109fd22bdbfb1ecd9c012db69f33a2f901b7c9d618989a75e5ea0ea0bd08e8da04b4c9d8030c9f0ed00a31af0bf2f60da7ba688e0457ff030b8bcf17e8b3090c978f1db5840606b18f05b7cfa8339b19b3a201098a9703ec810512ef9f0511f38f03dba9c177a3a90d07e7e70bafcb01e0c3870b63b7040cb6beb99f
def q42 : List Nat := eval% seedRows 128 0 v42 []
def v43 : Nat := 0x5c4ac030de7bf0d0204d4a716ce841189d55de4e506b98b3dec57f10dbaa318919a03868c12f9b1058defb00504f5ef0204819f0488ae0107b1e7010bab8f0309f18f091fe79f030195bee70fc8f9010eb1a70f83ab030398e3871af045b8b103bda80202a723a28a21e115a7ea33c4b40516ef8f06d5f8ad0bae8c62e7990481ca0bf0f101e59a9a11b0019ddea9058d82fb2d867e040e848f0405ef1e80e24fc601e2ab030bd68703abf206c7e805a3c92af5f80111a4df0197bcf105a5b2db0de29014f5f005bcdc0cc9f501a286e404f00fe6fa05c1e007cbc0dc0db88c040eb6ff03fce00233f714c6a5030485e6bf01f6e8e8053395e702068ea716ab0101f09f02ad902180b2109ec80407a8f70af4da19be9e17bc0313b198ef0c6f870303bf079dcb0705e08f15f409e9f10bffed78810603fff757a8c30bde0fd2a01180f05986ce06b49404adce0f94ec04e494980549ff0201970802b4f7018e01c88501be0324adf733c8e40322c2ef0214fc8f0ae1850144ec9f1a9ba802eba4d90de98c1efc000187a705eff152e69c26e2d030cb0139ed9f0dd5ac9a9c
def q43 : List Nat := eval% seedRows 128 0 v43 []
def v44 : Nat := 0xbd6de05aac103b99a108fd4022f9dff0309958701daa1080dd6af0001e8ff030c83f701f8d409cfc8029dfc2eb08428bde106c093e531b3bb0df9ca3ecbc214d00192c7ce0e98fb8c032bb5871feeee1c9f9803aeda04b9ab0605d7bf01d9db060799faef3e8489108ca202f805daa301ddc143cc2997e053ac01e69c06999310fee2dd050383a7030ca1a701e6be0a87fc04e98a022fcec70b2fd0e70c10cebf019fad06d5cfc919a2e11007cfe70307af073ef0d7032bf9b70754ff05078cecdf110f84f70905aff89f0a10a49701b19bf5100293bf06aeee850717a78f050193abc70217bf05178d8f01ac89ab0a20a70117e9f70eb08e09ccee0201df8f020693af05dff50325b70401dfc70125ae9f1792c60304beaf38b106dec8d00c0fb7af0401e8df060ec08f0d7bff0620c3a7052f87bf0cdcbc02fbf00207c09708bbeb044e98e7010bdf03f7810505fec4df0320b59f05898efa01bdc3042dbebf019998b10dbafb07ddf58d4948d7dc01f5802da10194a10ff2ba2fecee018cfbf115bbde0182bb020592d5cf062c8f094caf04088ad70904fc8704019387022dff0785960106bddf0903f4bf0001cdc7288a8d03dbc50f82e3a9b9
def q44 : List Nat := eval% seedRows 128 0 v44 []
def v45 : Nat := 0x403fff70901eca1c71ab2fa0396db0126d18703e3afe3042fc1bf11cfcb0d9de3040180af87045fa0e70906eaa2b71905b5990a01c0d79f2dfbfa014bff16c19301b581eb20a4f533cc0202af4c2ddd2cc595012dfbbf01a160f68c02078598bf0129d70421cf0523ef11abea22f60890d3030a98a721f3c50d018ae70711aaf70605b1cf0115cb8f28e18a07d0bc011a8bdf11f3d94eccf80783b5ad1ffe8c0413c4af73b8e50702c8970575ff09d7cd0602a5d706de979a46cc9301928b3dcc9b01d985f9055cc70410bef71bd401ae949503038f0514b70411fbff0317c70605d5970a05c2bf0a22bdcf0834e70fcbc50901ddaf40b3e301b9d50306f2bd970117b9b722f2fd0258df0510afaf118c0201eec706de940609fddf0702a8a7150117af004acf050499cf12a8f829d694010ec1b715a3dd0a01beb708e5f60602d70adf910711ffef0307cbe1a70111a6cf08c3b903fe01c50216bdff2583bb0501add5d7010ec1918f209ef11393a20184f8e80101d0ef0fc2b301059c8701e69011e98e17bd07fda800028dc717bd0ce5b20304dc872cb5e206bdd30393940601b1e77bfe05c8dc08c2e601059f0fc0aa0782a3f40218cf9710f5dd908d
def q45 : List Nat := eval% seedRows 128 0 v45 []
def v46 : Nat := 0x10cde3f401b3d0f32dc2b001960162abef0199a208a0acf813c3b002099bcf1ee2fb39a8c80b84eb2198cc21aea907aaba0102daeaef006080870b019bf70714a2cf0407dfaf0233ff0598efb10bbc921896d80401de80b701c7ec941db5fb03cca839bdf50517fed7021d9cef0201d8f5ff6c86050495bf0014e6a70cabe3059dba8538f5b810ca11c7c10147e6c709aaeb0d98a3001bd7c70188e40d0374c70aefa002aac603cde806d6a4b160fe031284f701bce4ca0807aadf01029a8713f809acf2178c06e09b1bdeb30a1387ff34c7ea3ae215e39a0c07b383b701b3c4ab32e1c601e0bff30111ffd70245dcd73ffa0533ff0101c6f8df07849ebe0281db08dcf405d1d90acf9b14e88801cdac0bb7990115b3af1c86da019191e8001da9df1b898d03c3ec9a1b98ad0ceaa10306e8af02cbbd03b4d3148aad2b95dd060afddf019dd2fb0379e3ff0e979306a5d08c0c08fb871e64bb039fce02dd068781090b9bc70103ff0301a6df02c3fb04d5b70601a7011bedaf0185ed07e5e018c6a83ed9aa0df4e104d7b02dcbb6071eff02ee9e0299d03af5d90503bdd711ccd40109afbf18ae950124c3cf06a780da09179acf0412ad8fa59f
def q46 : List Nat := eval% seedRows 128 0 v46 []
def v47 : Nat := 0x459eeb0d08e7a70361a78f08b8b1e101e4deba0fe7947bfd0316a8cf0138f2c7024997ff109ee30302a2959f0881ccba31a990003ceaff30c01e85db016e9f09e8cc0415ade701a1f0f0020cb687040a90a70189ee09e98d0eaac31094fd09149af707de8fbb07f4b3c560fd6ca9cb0101a1c9bf020d8c8f08e6a93caf951ac8a30603f1a717d1d119eec909e0c28001bac911ccd50c94eb0387f5aa01cca4d90986fe82028bf8eb07e0ccfa0d15e9ff100b95df0a0a93f28708b82c84a208209eff870330b70750d70114bcaf0309b9b707c9b504a1880301af0b01a1a7071efdd70816ebc7044aa9cf081edaff08ea85842ab6b201a9ad0216d99703689a9f1ebe8b10e1ff8203738707fe900402d6b71c83ee01b68892040cfccf0a14f5df0012e1c715ab94041cf2ef2fb6f30cbc8602198fbf07ebb0920142d8bf0501af0558df0113bbaf030a98ef060be5cf0302aeaf05d9c301e7e60705b39f0204acef06018db704f5f00601d5e7090ce8cf11d08b1dfce5043387b71ea5d008b9d8c80be0d906d5a8018cbe1e9c069bb62b9403b2d324ca33bdb9088df30a78b7108fd50108d5bf159eff0a038bbf14beb30ae0a30308e3c7000ef1ff0023abd776c00001b39ab70714b4a709d48113ffc7d1ca
def q47 : List Nat := eval% seedRows 128 0 v47 []
def v48 : Nat := 0x203fff70413ffcf0702dfd19f17ab8a08bae4bc09c6cd0822df0839f4d70305a99f0305b6af0c01abff000591e70b24d9d2bf5ab30730b70722d6f71af7b4002cd7000be0970502e8ff0d07ede70407c0ff040385ef000dfbd701c4ac04b4e2c10a0190b70906b7069f9b0a170a17b9970c08bfff0806c1ea8703a0d60d91a81190a204fb93f40a4bb703179ddf1ade43c107f987080f94d70258d3df0118c59f01088ca70a3daf025f89870317b4bf000689c1df09a3f2010cf7d70cf3810197d4a145e3ec0417cfbf0fe2a80011a3e7010ae0970101abcf090fe70726cb8f060c8daf022395f711c0eb0c17ace70fc99201088b96cf0c028095ff1107ee8702049eff0b80940509e8a70b47b8b718958301a9ab0201dc8732c7ab03dca008a788cd01fcc9bc0517a0cf06028adbcf0749cf0019bf052f1056d717e5fc05e1830407fed7040ac0c71efef40460972f8fb516efcc022980ff26db8529c68e0231c0cf15f7a401a39215cda609dd98e6018ded1df3987b860002cda71ff5ea1efd1ebe8c21e5f940c0ec06909aa20101dfb0a7080181ef0b938b04cfa402e5b903f9b26d8f8207fccdac0534f720d3dd5eb10cf8e001b0a505018be1c70c9b970121efd719f1bb0830b3e70116ddaf98bf
def q48 : List Nat := eval% seedRows 128 0 v48 []
def v49 : Nat := 0xd868901d6afa020f5f9000cb5ef4bfa14af981ab2f81caf93020a8ee5df011bcdef34f30601edcbff28b1da0304a4f70202af02f8a50d9d9301bda99c0e99dc0cc50109b8bdd70020ef0affa902ca9396118e08d494031beed70502bdb99f1f9af507098f05428f0775ef031a870002f3f706ac922991011296af0114d8c75591931aedc50be39ad10b848a27b98d0102af9f37ab9424cfa50183e2cc01c2e3b2138dc1bb23b1d101dcf2b60323d3b70305dcc6b7022898ff0db9fb0316d6870101aed704e8d10627a6c733fe02c7fb05cec5ab23eef304c4d8059dc7a106019cb70c0bb3a72873b0800c0ccf8f0307f70e8f8127aacf0c21caa77c000380a701d2f4840db6e007fc000393ff017ef72096930209bbbf8f0433cf0a019bd71897ed000199e70bd8d60133f2e708188b8f070983d0ef033dfaf70181f58322b19905fdf9040a89e6cf25dda102d180c929dd8102cae6e12197c233a416b4bb1ec80afaf9f10602ef0318c5ff1adbba0601c3870547cbf70c24c59f0e9af9012091b70cbdb30ce8f819e0d101e88cf00008e1f9cf003dccb76fe4f201d88ff921e0811981850512bea704e084ec0731df0819a18f0830b7040bbcf71226c487080dccb70807f6b70218ecbcf2bf
def q49 : List Nat := eval% seedRows 128 0 v49 []
def v50 : Nat := 0xa01bd99af0193810009959ebf0dc88e028fb1db28a78b11ccd40fb285a00194f9c80219b70eda1bcd930380eaeb030ac3e71feeb40ab6f8c40dd808ed800306a6bf030ed7080ccedf0288a11d027f0002facf030bffef010d83ef0615f3f70da8a50ffaa326e19403faa1020b88d7040f82ef18aafd00018cd70191ba76fa9a019c95d01ba5eb75fb0afa85f00308f49f07fee90016f4970c03f4ef0b8ad52fffa102e6d7a1040c87010c8e8f03948808ac85d5027bd5df10f0e320a5018a830183feda0cd1a5f221e401decfc8089ea20110d4fdff21e1da1b9aea11bc912494e807f19658f9f80ea100370cddc18c0396f325e8db032c87bf179ef40041ad9702d79dac0eefa58367ccb61ccade0208cef70ccb940533f7030bfbdfbf0190e99a2d81cc3389ea0207d88f0afa8b32d4a326e1ecd90453af091b8cdf6f820d02058ef70703a39f0806fff70503dedf0defed17ffbb09d8d3050286faf701a3ec8409f4ac06cb8b0af89d0f8e8909cb84d30101ff0111fe870704d78f0704ed8f03fc8622b9ef050eb1bf16a8d501038baf0246dbd7012694870b038de701809d920401a195af25aecb022196cf05a986da05ccaa44ecb91bafeecc9a
def q50 : List Nat := eval% seedRows 128 0 v50 []
def v51 : Nat := 0x46ad319ffd32b5a902a49407aa82022b8d8f28bdf92186f00c168acf1ab2e101f7f602bb840ec5dda0109a920013c7e7020a8ae7218211cd830480830803ff16adeb1ef3a9000bbbb7026992ff07dcc001aeb102bcf20fb0fa0103ef876c8203c69b11acbf901de5bacb1eadf378f7e9041fe8f701bfba4ff6d101fff4058dd2000eb089d7018a92c9000dc2ef03a799010186d724b002fc0ee3e222e0df8b0247012ac0af0105b6df0403f7f71befb001abfe035487080f80e71fa0c204219eff025f81a720bca3000cfbd4b76597e1130df7870593f30303ff2c8b0011cfff088793e90d0e819701a9aa09018ad6ff012b81b70b01a9af0701af0803cea72bfbb30018e8b48f03149701bdc6031dcdb701bdbc000eb2af060fb5c6a70104b7082c8f0102ffcdf7048a9d01bc85870a0194c705fedf0002d6e887013def32efea0319c5bf0f0a9aff08cf810022a704b5e60401af598eed0704d7af04ebf3000db7df018b9d01f8cc02118fe74aa0e02795d80201af849f0c90fcb40b2cc0a753a6a51103feff050fb88f061e8387060184870a78ff0611c7af1afece0603fff704caa1d50b4ed187030792f718bbb1040d93e711aaaa0602dce7020d9f8ba704748f0003871de284029a81309ad20d1edfdbdedf
def q51 : List Nat := eval% seedRows 128 0 v51 []
def v52 : Nat := 0x4ecbe145c9ac0013dbe76feea5030ccabf2e988b01ae9efc010edf0ccdf4d90209e99f019584d10708a71103e7061689d70303c89f0b0aed87020c9be70691d208029bd6df02bfef8907bde3e203c3d1890127cda7030a8dcf010eabb2e70392978a29b9925bf7da15dde103889a9402ea0bc9e228aa040ae7001a83bf019da90023f72bbdf209e2d16597bb01c1cac80301b29dc70cd894c422dc0029d70a48ffdf060293bf0421c2cf0101ba9f11a2d60224f9af0360c8d72296dc020dfde70fbfe390000191df31f8b90137cfb7088dd3082eb1e70184e1db308e8c24da9c010a8af1c71c82b905e09016daa4018fbbfe7f8ad249dfa11dfcba02cbf1012bffcf6b93ea02bceca1010f8087051f81bf02d1c4f921d39e0002d3d70aa2a60a25c5c70344a70fccdd011be0c70421d38f0201b3af31caba2baf930224a2df0504acf70fcb840dd3cedb308df366eefb0357e70110b19f03fecc14d08b011c8f031b92e714d6a40182d846a14dae8c0703ff0b14ac87090bc08f0214bf9f39c20222ae9f0215fcf72fcafc070ef5f7df119d80000c9f44d49332b4a10633948f2085840122b08f028786a91194ca021cdf888725aec9030d9eff23c69a13cbce229184d9c9
def q52 : List Nat := eval% seedRows 128 0 v52 []
def v53 : Nat := 0x26a0b10104baff011fc4970fc8fa092ca58f06ef81001bdef70702b8b1af47c2da039d2893c821a3f78911829b0402e6a702be8fe000028fd4d70b95fd0110d7a08735a88c000495bf40a88016819b2594a8109ea226818b3cf2e108c0890211abd706bb9d81013abeb751cda40727ff0827e4ff0616a2c702f3cd09f58705099ad4c703f3ab006a92d722f9e132d027fca903cad2ba42c0da039eadb40021c2f736a1e301ac92678c17d1d4010c8ff708288f33948904fdaa0cfafb0339ff9764b5e101c5f5e90baeee0a9e9529f1c80cfcede31be2fe08b1cb289be5002eff00689734bb9b0d99e6a9012691a712d49d01838ec20238ebd701aae89202a9b6040bdc8f5f8bf10050d7f705a88b108ab10023f0977fc20054fda710ef9c9903cb010186ebe70033b0cf0202f6addf2ea1fe14e4c267ffd30c04038dabd70e9b90ca0163f3df1486c102f1b6b10227f0af13de8d0107bacacf2bfb02e494930c2688bf338c10d3f80203d09f03b3b113eae1060dd0d70002aa9706f0d3000689872cd1ad149af00106d9c7049eccf818d5900bd10cd49b980b10918f02109f07fde41cefe20905dbef0102d1af05a8800402a5870e98fa0124a39f03e2d624fe84cbfe
def q53 : List Nat := eval% seedRows 128 0 v53 []
def v54 : Nat := 0x101f0870503ef870127ce9f0001ff870ec4e20801bae7091ecbe7010db3ef028c9c9b0ffbe38a03ead5c200018dd38f0324a0870029fd8703b984349694018184e815ddfe12d6c806f3e20a0db2df09dfa404deb09b0fbecdc47ce7cb63fdf52ef8dc0aa8c50313fbef34c30023a3e708f68c42b6fa44dcc801d3fbf214a08401b48b71fff4010eb3c8a7018886c2018ffb13eead8c042399a708e6a800018c8b9f1895990892d80309fbcf32eff211ae90e802e6f9b41387fc0c85d2002ee5c7002d872fa9bc0004aca5df010496eebf3dab810815e6bedf01ee940fc3bad91de9b30c3ddbff0901af19a9b3112be9d70811c4f5e701aac1f901f7ac0101e4fbb70401af0129a9870c13c0b7051492f3ef012bee9fc70301af0028af30b106219ff70401b38f0405d4df28da0615aeaf0816d48f080cbd970595f317ffd413eaaed901a9a8031ec5b7011df1ff17cc8d000280f987033cda8721c3b5a9409b9103dbf302f7d9d9002ef187073ee9cf269fcb258ef612bcbc846e99ed090798bf0201cea71389a51cdaf40103c4b701028d9705fada029d8013c0b5050dead70313faff29cb9c0617bee7016997ef21ccaa36a0b910f9fcf001a9a8011fffe70407ffff12d6d602aaf1209fd511a3cc17d32888cd92db
def q54 : List Nat := eval% seedRows 128 0 v54 []
def v55 : Nat := 0xdb3d00121a1e717b39032cce802bfdbca0105e4bcef0c0b9f072cf4870201c0c718b8ad094fc7021eb0871120feff020d98bd9f579b28d8850266c7d706a9d10101ae90c701d5f8b605dee3bb032cc9af0001fde70301cfbeef002eecef418de40541d7018f949c072fb09f050c8ff0e707a410db1de609b620ac14e3a20130fee701aac6039abb12a58a015f95870102c9c0cf0109f4bf25b1ba010f9997010f02079ff729d392030e94ef20a1e8030c97d70ff69261b7ca11a1c986030d9f0b2bfaef0517c1bf0803b9becf1410f7e706c4ad17b52efb64a40057c715e8ec0417bf0540f4af080197fbdf014abbf7729c2187c101ac1dfde210b093c1012d958703fabdca0201ffff0215a4cf03fe92be015ff733b8018cde0220d3ff1ccc84030a9fff09dff80cc0a30102f3ef118cb20345dd8706d8b60488801efeba091dcfaf2ddf8c51e5cc020cf73dba890fdd830054ffc7025de9b72fefda11efb4bc02f0923ad1f00245ae9711f98a0601a2d49f0297e9bd0194f2f80188bd8b000a9ff4b714f5f803be9ba8021aa387109005d5d6458901e9e2b90ff6cef02c890334f70501b4df0dcdf4021db1c7035dd18702e4c5a4007f032dbc9feecf
def q55 : List Nat := eval% seedRows 128 0 v55 []
def v56 : Nat := 0x1bc38a0113c9d7025486e70105c2a702daf0b307a38b01949602bda8ec42f88313a98ef17dd1d10186fc58aefb01b2f8e902ec30dbde0187fa9b0f8df0e104ab89b815aabbf9034bd4e7039ef90387dcda4193d261d4d10109f5a8d770f4e00191868419ca8a0209aba70027bbcf07f61f97cb0a670103a1ef0304dd9f010c92b4f7029cbc01ff89e008c5909c54e893018d89a50c02b8e70916e7f71ab4930601ccdbf72ce2cd0b0283f70716fecf01a501e2a10318ae97080295d2b70001fedce7468c9012f2afce010285ff0430def709028287004ae5cf071798f70b1dffbf017bc8cf0103cfa29f0c22b1e70912a4870db791c2014dd4d72dda99010283ba9f01b08283169e8c8602c3a4ea07d9dc36e58b034bd1ff0205a7e89f2e9cf00001b5f701a21cc6ed04a1a2d011b9a911d387f20102baef6ae0b832aea417979b002ffef710bcd00a019ca787030eead77caabb03b7c9cc0211c3afb765e18803fe169ac20013c3e70008eb9f339c2be1fa072f92c736cabc006489d7028287925599e3679c800382a1051efbe709f7fa9c0630c8870530cf0414e7af34e5eb020588cf0133a0ef16c2ec0218c6c7011092a70316fae0a70249dc97022ad8f70bbee5021abeff4a87abd5328ad413b18203b9fa0130cf16bbac0308d7053092b7ecdf
def q56 : List Nat := eval% seedRows 128 0 v56 []
def v57 : Nat := 0x218a7b71ff1c50606b3b719d6f511e90df8dbba019ce6e10387fcfa1ab29b0427b706a6ea0191f39958aa0338f6ef19c6b4b314caf803bdcca83e8b881fc9f237ee861fec9ee900348de745ffc31c99ca04179fa70606eddf01d893eb52e3c119bb99b30406bf9f1fa4e93fa6880180c5942a9ad00cc9f20301b4c6af0499c4a0021f979719fb8a03dca61ae1d11dab99e060c190011387ff22d6de033afbaf10d8900621c2b701fffb28b3f0240333df71dc9601b9d01784ddc001e69da20194def6007bced707d18906edab1897d349ca894dc9ee8101258703bb02c9dc1fffee14bbcb01aa84016bcf003f8ff7021e81bf0213ffcf03d5d0f40002b7a6bf48d6c133f30187e301a1b915dffb2deb1de9ea3087b20712f8b8a700019709f4ed7ef60002b8c745fed2031595af0abba201befad30049fddf033782df0703c9c78f4dfcf113d59833ec822d88cf030b98edd70038c2df039e981a83960203e9bee730b30030cf04bb9b002bdcbf0357919714fac8029ecbcd1385bb850135bfaf03dda9893bff86061b889730c80880f312dffa0613dda70f36a0bf15c5e2b8013c87033f870104dc95bf0337d3f7059d93c42ac1ab0381b302ab35e09b8188
def q57 : List Nat := eval% seedRows 128 0 v57 []
def v58 : Nat := 0x3ebee4020f0b9aa90c1dbf9f010481f7001cfd8f021fbdcf21cb9e34a30182fb019ce43ba2b10d01c1b7013fbb8f0002809c9f081bbee7b71401c0870f1ec1af0026ff0203d7df208086091c83c701fc83020280bf1311abbf01a8f8b4015baf0003b18187010c87011ab0f6ff0a41ba8f0915bf80bf033dd887033ddf5dbfb60492f9c9073efec70016f6e70b3f86cf0319e29a970430bf0004ccfdcf075dd8c705afe5cb027bd7015fa69f06b6e4001995af1c94d52486e0050987df050de89f08f9d80197f38e03e7bdb018a0d7de1201e7ff053c8f870836f8a70a83e60603888f083cedf706208b87060681cf03fc0807ff019ee217cbec0701c2a1af5ce7941fd7c94199eb0904bacdaf15c6bf83018afb0203ff0001ee973cbb8c1bf0f103830122fce70a13af03c8fe063c87c70215a6b6873dde5ac4be038297f007d9da01bd9be3011dc8ab870d9680019af69137edf30281b8fb3985b075a0ea05d0d6c614d3c8c1041ff0ff0c9f93000e8ff70117f8ff288ea00202e18f09159eb728e08b01698ac70726dca742bc9821cec2019aa6845e95ea02b2adc91cdbba005da08715b0b3c003ce010285ff0011ddc7031be8d704bd840707baff0315dc8f000c99df018ffcd30189ebb30480dbbe3bc5fffdda
def q58 : List Nat := eval% seedRows 128 0 v58 []
def v59 : Nat := 0x425a9af0302a5d72ab2eb1ab6f160adb20818c89eb72196b10002cc86df04ab88e00301d6a8870004f8e8c70242970c978f00170122e0af248c841fffc205a0bb0592a0910117060ca70701f7047ecf17be2efe023eacef0a94b90506fab70101b9cf018f8616bd8a034187089f830703f29705059af7001efecf42baf60202c49f0832b5970404c3ef015fbfbf022ef72495ca0220feaf0123fef7348db603459faf02dfe4031dbaeeb7024298b7024a86af0109ace70101f2970009f7bf0939f89717bc8001d2ec15baa449c9b10a01af0b7fbedf0523dfff004bb0e728fff106019594ff1e8499f81bb601cb98a9060189b8e70404cb94870101af0001898f3aa397fb006985af0490e233be1ec7950223ecc70198be0494f99805fc022cd8bf118a940ea7f20cb88102c5c124dabe42c3ba0594d301f0c20880bc01629ecf01b08efc1d91f18a049ccb60e1c1018cbef608b2d153b2b0018bd3da16b4eb0401d1cf018af5f906a4df598c03a296f919cec08802f6aac106edab05f6fca40cf4f30543819f1ddcca3885d4ea01b2a882013bfebf030299bf0216fec706ccf10285ab22abb00301acbdb701db821ce2899402b0cff8048cce02dab31dd59b6bfde15db8b90102a5d743f5d69211c9b1033cc70240bffcfcff
def q59 : List Nat := eval% seedRows 128 0 v59 []
def v60 : Nat := 0x4ba6c9088ed904028fd7bf050eead71e8ea58907ab9aaa0165cf0330a74ac7fc01f2e401c5f022bcfa0006f69d970fe1e801f1fdb20206aeff069b8bb31c84948a568c82031db38f025ef8c70ec4a905e8f8d127a18324ef830198fce837e0800e89ffa801958c4bb4eb2eb216f1b43cdefc01209ae71392a61096b91fdfbc0985db1390ea0716870004bcaf04bfd813f0b60052e3ff0393f6bb01a78da5016eef03dfe0c303cd9045d4d0198ff4880c20b09f4a8181030a83d701a489000fff79b4f60706e0ef1982e40201b981cf014cd2ff10f2d76cb4f40389ba28ed9301c9c0c50af9e20402a4c747c0ea18afa22ea2fe1ac3d64c8b90078bf13fe21bfcb4b20503baf7004791ff09018ef70317dce70109c6f71dc8c60046b48713fd8f0907d2d597012ce1df0197a1892087b40eaff6f46d9f9a064edfbf6cdcf404d5e4890008e1a70863b6e701aaec0fe048b0ca1cefb6fd05b59bf13992d9045fc7ff01a9c1118b5697f817a0c94bac8b06b9c5b809de068ae211d08c03149f0201afef0130cf0515d4df49c7943b99d820e8a1e25bae0746919701968fe30114f3970bfa960296bb0223fdcf22c79602888ac51f9f92b305dfb10306a8970608979f478ff8d1cd
def q60 : List Nat := eval% seedRows 128 0 v60 []
def v61 : Nat := 0x27f98cf329f6e901e59157ddf1c90b088f0201af0402c19f024ed7b70928af01d1a12a8ddd0478f59f002ffef7062cac8702db88b50254f0f723d0e2e80001ffff06d6d201718bb72fee8325b2a82ffedd0004a5a08f4386cf936c9e991491d806a5efbc05dfb00137d7ef41c6a92ef69b4aff9b0249feef0229cef70427deaf0001a9dcaf78f58221c281c330b0994ce6ea0327b2ef0510fa9f0fa58a0137e6d712e0e62b9abc5397bd34bc0018970856dfdf6c85bc0181c09b02b4e40041d0bf29cce30021f3b2972b86a51a81e805fdf92bacaa56d50ed10610d2b747eeb110e7ce13d3d8002ceaef02698c9f0a94960206f4ef0212f097003295df6bb09119a78a01018de0cf048fd9ca034bfcdf02e692054382fcd701c5948c04b2f5f801c18382050dd8af0284d8e122b6c8e80135f8c776e9ae4c9dab0258fdef7ad0fd42f581228db01eeba13fefe00ec5eac80217f76ea0850c0183f70250b1ef0116dea7010ccb8f0114a79fdf02b2af8806cec6a926ae8b01d1d406faf4a2016797021b97004ee29f31fbdd023babf7040cf3a7130181a48711670205b1b3e7052aabbf02189c87001aa9d8af01b4c9eb049ed9788c841aa6948104f68e02f38bb3004ea8d70102f9e3af004ca2ffe59f
def q61 : List Nat := eval% seedRows 128 0 v61 []
def v62 : Nat := 0x7588fcf0802f787062c88870406f986bf0a1bea870d87c952c3db0b0490ff5cd4c30902aecda722f0cc9360978a002aa2f707fbe6d20208f4a4ff017f04befe16ffec29bca40524ebef21d5a818b3ec05f6e9368fa20583f32a80ba22b5f601b0d2a00101ffcdc702b1d786020fc78f73c20562b48f23d09a249a9da105e193098002a5e7f10302c4a68f3f8609eeec34b5e101c6b3c30186e8fe0301edf3cf158bb607189a9edf28e9f80a96d0c862f0892087c18122d3a514b2f7030197a3c70601b887d702fbacf10188a8f167b6a00002ef0104a0f70c01a4a77adbd00507aad70704d6f70077fd9f03bfaafa20abf8f805dfb9aa03fe04a2b1aa2ebc955b80ea72dd8002d699e805e4fafc01c2bd890033ff01b5d0810021a5ddcf01d7fab122aec823b5980ed79a0192ed9b0102cdb72fcac921b5d029b58d030294969f03a9a8ac012e8ab727b6880008e5cf18e4e001b7c1e11ed892ab0026e3f09708ba0121da8f138cf944f1cb012ee2df002399a7029fbfb63fb5b224a4fcab03cfe19b778ff0399aa1019a98ee03b388339ce90227c6c70157a1ef08848d8101fbf9de3357ba50ecd332a9dac9001dd79aa701b1b888087acedf0e01abff0958d5ff0d25ea98b703bce9e60b26d70957ffaf0955a8cdac8f
def q62 : List Nat := eval% seedRows 128 0 v62 []
def v63 : Nat := 0x402f0af01d2bbeb0009b4daff01bcb4a90001a79f3cb5f004e88e14c0b848eceb2ba4c8a14d03acb901d393850e61bfd7023b8aef01e1ceb0016bcae704efbb81158229cebc8e03fd002fd70057ddb7040cf1bf02fd9a01b5b0d142c2fa023ac9870a08bbd2af026db1cf0113be908704649ce70030b70001f9e7073ebe9f54b0c90206cad70f0fe704029a9f0103f18f001fffff0302f5af003aa3c70663b71dafb30166bfcf003eb89f2dd6ace60101af3593be000ed4c72ee3e80223ef0222df24d4b1659ce9060fe087023380cf0c8deda50186a8cffa0104f2a7010187b08701abfd0186a4ad020fc0df0cb5be0045ddff1eb7d70139b7df020381c72ef4da0220b4bf041de5b763b50201f8c1e730c930b60ef59dfe4bcf890804d8874fd7adaf01cedbe910038f055af4ff0204eff71bc08904bffe021fffff083ebe8f031a8888cf27b38122db52bbc118c0a91191e51df6ea65880184e4a80cd3a6788002dba58b00539d9f020e92a6b70803dca7057989ff0113ebff03cdb6f61fd9a636d58b0b01beaf036292df002f8ff701ed9f93030690e70059deb70118a191ff01a40192d9c629a5900005c19ad7018de6c5027a91e703c3c364b661d6a32aff82019ef0b65ec9db084bf2b70812d3bf2e96fb0022bee3ef0a04ae9f229889055dfff49fef
def q63 : List Nat := eval% seedRows 128 0 v63 []
def v64 : Nat := 0x4cf5bd25a2c20a17e7ff0a85f110beea0004abf4970292e79c1feea2ca07cbdcfa79d6c20407d9df0193ccb81ea8da01d3b8803093e2050c9cdf4eacfb0911a3bf34e482018fb8c92698a5f50505d1c7021fffff0246e0df34f15cf90408b1be870806ceb7032fd5f704b3f80acd0be185468234b1900001b9c71e86cd67b2a234a1d4048487ae26d2a6e509ada0d6010c8cff013aa78f0234e5df0a85e2da34c8ee77a919d08c0433c5e73ef49e3df6990102f2f704228fef0d98020185a7b7000ac8a71efba5058ff18806888c9a35c3e326f3f5dd3bbfc0015ca1af319fd674a102ee041fe7078a848305dbe1ab22eae1e028fee6b925ae900004e796e76de4c20002b7dc874f83d173c1a90515aaec8f01dae7eb2bc6021a81ff0182ddfa60b1d5021f0032d745e901a9c3de012cd5d29f0504f087011aa70504add5df67f902ebea33fe0cff8623dda60502a1cbef0686bd0012b7020287a5df0195c903feacd13a9a813efeda26ddc09132b59b67cdc6072483e70d41c1ff02aedcfe06effcf30193eea30b03fcdf0bdb8e0016b7918f03f7f8b62fcc01f7e9c402ecda81018bd3aa0da1d6018cc2aa0fe228a5dbe203f5a8b901f3d1b001b6c6058687c165d48c9bf9
def q64 : List Nat := eval% seedRows 128 0 v64 []
def v65 : Nat := 0x8beb10401ffe706068087030199b7228fdb011ad70102cdb73c9dd20010f70101ef8f0001e187022e9ea70118cabf0215c58717ffba0248e7970901d6ee970fe3c30f4bf1e7678a2bbce00318c3e70188b1de01a7f7d404ef921281c70401bdb9ef78969004b3d7a90189893cc9e00297996995f001c992850384fa01b080932985ce92044dffd70529a7af01bbe38a0312b6e715e2d10101fdbd9f0981ef8b7d9e953e92f3010189ef3bc9d635bb3ddbb61bb1ede939a48201ddd8a022c0a932d106d3f7e102d987c10a8bf556e4d032e7c5e02995f0169386c80a80ed98002bd0d8870df2000e83c720d630c9c32ebde20d8bf159c5aa0edf841589b30002c4b88f0f82ed050d97f701adb5eb0308f7faf72b9ba49911b8b037e7e3018cb8f919bfd20103c488cf07d7d9e2017789df36dbc20303b1df1e9ec9c11ee495c075f7ba2ae4a1018cd3d606f3be03718b87328fbec034ecc001b0b3d10002aaca970ce7e62ef58104d88e00229ce7148eda3fff830293f3820102d70199f0d68605b1906ba5fa0fa0eb0a12a39f0212c2af34b40bc39041dcfb053aa4ff0a0bffdf07c890840503d9c08f05a1c802c5c7eb09ca884b8cb626c4b5d2030190ef0905e1df118bf0000cafdf0018e76e90b6eeae
def q65 : List Nat := eval% seedRows 128 0 v65 []
def v66 : Nat := 0x885c8007bf1d701ccd9f257d3e03ea7dd930284b801c5f7c44cb5c106a2f10189aad2a504069cf70004870207d3e7031887ff5af8850285b40126fc8755db0114d4ff0514970203ff023ebc87040382f741fe8628bb8c2aeb820729938f0340c7f7060180b7c7013ecf0485dc000381a9cf0338b7ecd7010196ef0b57af05fe8939fffa0e41ff87010480f70624949701bcfc8b0193b7b90002f3a8a701abfad302cc94a2338f9cf901c8e4c50d089bdf0790850977e3af063ec4ff022bbfe5b701bc95208df50202bda73b89a00a01bc8bd70007e6e0d70101af0807d7d701a491ce0901bd9587033386e6ef0ac3f6ea01bab20fb8e9389301a9abe609b5f3e201b9fbf10143fc9f0182aed30001af47f511c698063bdf9f1fbbc101abfd0301bcfcd742af910182afb97386f60317e79f04fae1e03dd1d030c9febd0605ffa77a80f5053c8087044280b70d02f3d705058c971074f7ff0404ffff094c86af0133e3c70101d78df701abc7810183c7b379f9e30234d6c74b86f834819bfd018ef1010bf08f037286877c96800607f3ff0573808f048185017e870829b4bbff1ad4990abc8780018683db0017bf03019889f740d3e2da49b3ae02aa57a1e93ffaa501e3b2cc01959eae01bf919e07dacea82a91e1a30a02e88704f6f9023a9fff07789efbffff
def q66 : List Nat := eval% seedRows 128 0 v66 []
def v67 : Nat := 0x34a7ef75cab1020497faf73995813df5f29306f1a528abe60111cfbf084283cf3bdaa901868be5010996df6ad7b90298dff52ea0fa931fa4a1018c9df8059890b902e9a904b4abd00396c7ab000ea5f4870062a706ebb10183f0bb30bff21684b903fbc63ffec609e8c1dd10d7ab0303a6b717bc7edbde010ad1bf0301a1a7038f822ee4e50201828f0139d70615e09f14f7f61322d29f04ccea063de5b759baf401b1eccf0301bbdf045481af05018289bf13fec309018ef7c7010299bf043de5c702bd9b920038df93af01d0989542a9c80201af0608e7bf00189f020183ec97001eff02019bd1df34ab86548667feb057a9d80205e8b7000189f39703cae00181e2c30c7fd8ff0bd2d2014499bf0701898ff7030184d08f003eb1fcbf01b3bfdd02a7c7f50001cfb88f09988a9301898901889f9b54f4a072d18dba2cf0b301bbd6f0018eb98d06f6f88a0701b4faef0411be9f01a082ba048f8204b0a0022af9ff0187fbe32bffc8579c992fe5aa02f394ba5881d9013a80c2f704bdc901c6abc202998589018add920fc3da1cd7ea0aa81186d802b2ddd30001a8df08b99366c0a8080fa4cf4ac7c814d6806ac6b203d3baea35eeace806a18af20cbca9ed01879d0a6dc751ac8b6ff2d3e802d5a1fe168ef078abb9042db29701849ac3bbde
def q67 : List Nat := eval% seedRows 128 0 v67 []
def v68 : Nat := 0x141d7038d9bf64991b9000387013c8703019ea9bf04e0cbc001819aba47aaaa50dce02ecfa1aa010797ebe75ba3ba01d383d10134cef6f701ceca0327f5ff70b4a165e006bad2b103cbfc0205a79f87000293ef01cdd2993c90fd0501fce7060790ef0190edd044a13feccac20cc3b2e90101e7f0870195e80188e2d1060c92ef4ebad00eacd30cd0c4f501a29bc205a0d86388b301038eade70144e4c6df3acba2019f80f8018dc3d00d9dfbce01d3a5961de6dae00193ea05eb9100018beacf04dcf12de2ce1c0310d7a70108e887035495ff4d80a40dd5e90126a6ff209fa10045c6bf25ba91020684d70987f50101e9b0c708dbd4a80408a2e9f71cf0a032ae89ee0d46c48f01a100099fef0ffecb37d8cc0838959f0af2c90416f3ff0001be870119a8f704fea9000bfac72f84ae01e685a905cbbef9016288c70001bdb38701f08af1018f81d101a59fc90301b1b3ff01bbd8f131b4b5338202b0c0c833ef80800105dea71ffffe05598eff0111d99f023dba8f48a28a000e92f3ff03a391c80281ee8d1d9eb2eb0203bec0977785ae0af990d846b4840e39b9bce70004b5ff0efd9bd820e8990197fcb1010da191bf0003f187001f2cd4864dbca91acebb0185aff202efebcb09c7d3aa35b2d0a2018f919e0196d08a00018fabafffff
def q68 : List Nat := eval% seedRows 128 0 v68 []
def v69 : Nat := 0x801a7f8970701abff0852d6d8870401a6d8870401a6df55ae0152ec8f0101a99087004b918dc7010490b9c701afc0c7d077eec802b1f8c50575b2ef0236b5d701d6f6b30001a79bf750d88d054bff04e2eb920048cfaaa701f3fcde0283ffb302d20501a6df004da7004ab09701a9d48e06d6e8fc01868e9f8601d79e960c96818967e18a0141ccaf2fc1f504f58324a8840501b4dc8f13879d2399a262d99c01a7e8eb049eda880a44b9bfbf0021cf3b8cf70157b5c74ef6e80150f8af6cc7c304cbb202ea0295812ec98806c3850a8bf608fef72bf3e60723a5d701018ce287109f810064abd7219fbb03848fbe01ebc2ea1ce7b401919eea44ac84f0359fa362d4c03cb1a807979616bce902018ac9f701c895f26999ab019bd3b402cfb2b519c1a807aee111dcf90222f70019b68f003da697010282e709da96d855d5820852e8af010185b5ccb74ec5f60eeca9f004a99ee001f0d4f94283ecf001e4bfb423ee04a69bb840cafe5ba38802e282a102c4fa6486d3349e8903e3c6da14baf6f102d0ddc1029289d50502e8a70567ff04068bd70198d49a0233ff0025d1c1cf06dcf79903c8b617c1c9028ff5e90d8cc2c40ba0f3e202d8dfa00acc0e2dcdc70117f2cf59fead2d90e60301ab88f719e68533fe0801b4a2970633948f019ad488afdc
def q69 : List Nat := eval% seedRows 128 0 v69 []
def v70 : Nat := 0x3cf7941ea7ee01fcca9520b1cd01b1d8c5010386bc9f0299a60002e6cae70040e687007bfe8f034292fbdf060ec6b3af0659bcef01a1429031f104b6d001a9aa019bf00aec019d8bc20901bbdf0906aabf01b2ba900503f895e70295898844b9f9880febf4950e01ba84c743d7ee0203ff0101ba9caf0ed7dff40690f6010a8f0605b7ef77a1883d8bfd38828843fdf6508ca501b5ebee36fc8a2a82e1005980a70403e7e739d5a20039bdf704f789019494c90005afc3af03c7b2da01bfc4fb0001cdcbd7025bc9b7608aab33e68648f7c5ac0dd4d79e01a7a5e10388f481428d03319991cf0ec1b5a006a5c4c145d38840c28e8402aaaeab0801f7c58f02ba90b807b5b7d201b2c89800028ef8d713afd30605e6c705948105c08b01b0828602f993a20117bf0001f6a0ef0101bbdf0405b1cfa74fb1c5c904aeece10181af965da8bd0389a2aa02018ae58f010286d0ff02aa109edcd24381abee049491b201cde7e9018f848901b08ef01ec48e26958c4cd08005d4fc860001c1cf8705e0e281568cc80060d49f11ceb00261a9f70491dd3bc2a9a948f3f49a089ea89505e88157e9c8010192d1976a930704f381f70649d78cff0ae6b9e902cdc5f951ced402ebc508328fdf1aace901bdda005c93af14d0ffd8559bb4ca0ed6aee90282f6d101acfc90c9d9
def q70 : List Nat := eval% seedRows 128 0 v70 []
def v71 : Nat := 0x2ece29608d09e169b9406abc8ca55e5a1a00701c3bfb7039c8cbb0463eb8f014482e701e39fe90c03ff0eadfd955781c70e1094efa70280eae10976a8e757aef5074d998f15f4a70501879cf7012ce8aec707f2fee203ed82ac07aafccd48c2b27c02b5b7ae0303a49cdf0502b0f39f01bc9ab00551a0ebff03ecc7d90a8b989a03b1b89117ddde9b69fbf909e7cc01aec2e60fcdbac946ddd00046cacfcf039cedb602b295e2029ab4f10606e692e701c8bcd858f99ee603b593e90cf2b602fea4e80db0efd8449fb90001ddb5e70270d2ff0901afa6af26c594d80431df0501ba87af01ad0606a4ff084ebea702baccba031695bf055cdbef3bc2950c25c7df0158f1c701078ca7013e918709cbcd010187dfef0215d796974590e0d00241c18701cb9edb061b9def019fa6a10aaefa006289df0001f0948f17b98bb4028cd19ebe030c87020381df0004a4d7df03069aa70120b5ff015991cf0143c687027bfff701118aef68d0810102d6efb701fabac91de7d2e601a5dfe11004bfff0a0f051fff0301bba0970301ffef61b3d50b04828f073ebdf70907bfff0514869f070bf9df000195bca740bf860303fff70132949997019785d85db4a819eba907c9b9992092c9890427b8bf030198c68f011a85c70620bfc709068da3cf01f3ddc50704baff0503cda7048898b30c01b7e28f36c3cfe57eaa06a8f901b2df89005debcf0002bab0df0bbaa3b117bc0ce907dffb0301bd9bcff7cf
def q71 : List Nat := eval% seedRows 128 0 v71 []
def v72 : Nat := 0x6f3c1005fe199bf11d00798e2b108a596f813aaf20c94c901e38e8000019092e702b6efd3b80487960009ecaf3c9306758cb71cc489010defef57aa8a0322efb70024fde712f6fc0aa80b08a9d705bde071eaaa1280cacd0aa3a4ab0cb0f95df29109c3cd0189adac619fb24bcda101e0fae049fb81b800308ea70689e70218cfe7019abefe43cbf501b3b39d0378f3df01239aa70311bfcbc708a3c38501e6e4c8002ce6c89701cba4e01abfa512cebeb9028fabb80488d7e004f68bb04eb6fcad29f3be0ff69ea40905ef0872fdf702c5806a80c2030391da9701088492df5fbe4da1c5f402a5b102ea0545a4ef76d79911b5e5e803018cef01df82d902a5e0c20312eafcb7018cfdfc4ecbb53eb9f00defee77abf00527def713fcad7be0890de1a90301bfd0bf0af7cca80058b5b4970e89a00481f7b056a5c00bf50105d2af0daf86a45b9eb802ec0490bebd00389be68714e5acb1528aabd80a8c918001dbe28002ce84b606c0c101cbc2a94db6a9038784b00217bf022aefff2aa8fce10393fa0003b486df0301a70002df3cc502ba93a60101c2c3bf7ae9e803a1ee0050cfaf748eae139e8831d888810ca6ecae1bb2f0e80301c4ccb70106b1cfe70c0a939f064294a718b0ea01ae1ef901ad01cfeeafcce8
def q72 : List Nat := eval% seedRows 128 0 v72 []
def v73 : Nat := 0x2f7dfbe238ac3498601bfb1850cb1910196c082209ede05bae6004f8d970681ef29d48550b58d0bad8a0507cfcfe701f1d282056ac6e1a70e279eff0601cabc8f027a9487040befdf0202faec9f0afbea0329d7c70a71e99701a6de08e9fd4eb2f8088d060981fdb71edbde69a2bc45d2ef0101f7df0201f3eccf0011e9e3a756a4e4e001f0ddb60ce9800429ce9701c8c9ec049685020fe08701018595a7026b98c70101f3deaf088186f1489cc985018cd0810eeac101efeee010c4a6eb78cce0be03feecc803b7d8eb0897a4c60191c48a0297a1b832d405d9e10bacf805f6fbd8010dcab7875990b89e74bf8502b80bafc0006ba2ef1fb1df0608fca7020183e0f70470fc87005ffde701a6c6860003bbe29f0439bf9f53978404eae18203a3dd5de7e20ff091f10384fa73d8a302f4a9f257a399a10006e598af1ae5fc0001818e8f0412fec6c77e91ed016ca5f701819bcd3bdc9ae903f3c8d6088bcbfc09b4d9da74f3cde004bad30105dee7b716fbfef966d5b2a05cffe802019cb3cf02a681d80ab79901feb4a206948e020792c5f70721bbef01e2e1fe0312e0c3bf43d0519cc2fe1f83a0486d9ba205dbdc9e0301dce18701b4f5b00185dda10ff1ca9904bebbf206018c8bb701ccbff873cbfe8904ea998201d5bf9a01d083a50356bdf70044f7018febea0401e4d5929bcf
def q73 : List Nat := eval% seedRows 128 0 v73 []
def v74 : Nat := 0x49c3fd030189dce73aa09903df9fe005a1cb810710e4cf05038ea5bf065ea3f70402979ecf0402adcdc70003fff70716e7cf78a2acc50685fc880004cfabf70b039de0af01bfeb0001ffb3ff03029388e711bc939801a7fc8801e4b98ab13ad1d501df898a0198f6f502978dcd01f6be10d986880101d5f5c701958dc60a0d98c702a7cb011eff21be8301bba002e6bcaa01dc85a05de2ee02bfd9d400018dc7970288a5b90401b4c0f753afb1060299bf01a6d1c67296fec80004f4f7000292a89f7bb6b401f79fa501a0f5a501a4a991028be5d0021d8ff704e8acf410bedc0453f0a70401d5a8f72497d432efb50193a4b60002938aef7ec4fdb003d6a49017b48ae901ddee919b19a801f3dbe005b7cdc816d6d90101b9d702f5e4860001828bf7018bc6d103fd91f17b8d90897ed7820186ceed0182eff612cdc80295ede4a904ba8601ad01aadb080a8e873cc60009b7021fb68f0299f7850fa88c0326d187090f3eeb910dc4ef020483ef02fc85028785ed014b9ea70602b7abc701f9a88e017cf0b70304fd9bd7052c8abf70cff28802d9ad007fa6df0e03fff70a7e80870c05fdff034cd4ef02fd8db1768fb3e80ba3a404b503a1b4c80b03ff1fb4cf0943c70d57f2a0ef000dcbf70101ecaff701f0007ea3bf0012c5b387080283e9ef0203ce99af15668dcf8f12b2d8fd0805c9d58f01b7e212eabacc09c301f9f7efafac
def q74 : List Nat := eval% seedRows 128 0 v74 []
def v75 : Nat := 0x7584fde11cdce6b4059c95c038f3eaf007afad02aca48b5bd5d302f0d6c106fded2bd3880180bac8020184a9d70049aaa731f19e02dcbdba38fecb0c02a4f3e70ff8d9b90f96c29467da838b02cc8aea05bd90f5073de48f0101af031a96870102ff968f0efdd1011e958f3bd6ad0483ea8d0702a6e6870291a1f602c1c3990ec1850602e8b78f47adb103abe69c01e6eb9804f196bd09ffc29a0290bfdc67e883eb1ffffd0194c3ce42f183022190df018ef5023cc6c7000996df0015ddcf0601a3aeb7002388b1af03f3eb90013ace8adf0a94ece1000ec7a49f06ccd5e303d599ca01018b94eb970003b7c8bf1c8bcce40337aa8f79b0c441819102b0b3f9478f91000183cec18f04fbc519cdef0606dc8f02e8f90a029e95ef018ab3fd019df09a0212c18f0453dfd701c4aca2010189f0a70dffb427a0c50291b106f7eea8038ea5ba01029eb8df0af3ceb80188e3b56f9194992cc3f3000995e702bacb9526b8b005c387ba01adedee0896d2a253a8abd518a1b3f904abc868d0990101c5b2b720a8d6a80d8edb4cb17293990197cc8213ffde779aa00014d997e70311e1e701f4b9b416c19106c1f8005cb0df028bd7851004b2d740959b010bccf707018be5cf00018afdf703cebe4ec1e85fa9e60501aca79701fbbfbe0906c8b7071bd9d701628cf70197a2c807018afda702ebbed61fb9d077ceb7e00c04bde72cfbc401e89ea20206c7bf019199fd0297b99d88ed
def q75 : List Nat := eval% seedRows 128 0 v75 []
def v76 : Nat := 0x2b0b6e30003cebddf06b6c9c60181cb8ac508afeba518beb1000585ff02c8adee0004f4f70193a8940601eef70c3701e0e3c946c7c024d5e014beee004ed1bf45e2fc0010f7f700019fe9876fc7f50bdcf10193edee0102e5c1ef0580e798002fbf019bc4c90205cfc5cf2da8eb3b85e50187bf99de0293d083010191a89f02cbf3fe06edad023eaa97019ae48501b5f09e01d1bbca06b88c2ba1d2019d9ddc619303b3a7c8011393e70003a4a7e70701d1bf32fd990a0289ede70fd4d5f002d488f6030fb7af04fbeefc02a1abb19a05fbe0c102ece11bf1b103b19c0b8ae5a9010185aac1b704bcbc0003baecbf01069e9cff0380a3f93995e908c7accb31c6fa31ecf5f808cda0c80306c7af33fe2be38e06d3f90203d7b9af0349d5a59708b6900bc7b9f80382e89c041ad5ea8f02a5f4c9669dd11bf2af8202bbf5a005f1cd00019184a7075ffde701bfe8b6328506039dce9f03019b8d9f06069d8f158ff1c20301d8e7a7033fbcc74bbcc072fcef02019f9ae754e98bf209a6cdc00ca9cdcd0858dac706029de7d70103d4b7060db9970501bcbbc70702a49b8f0becdb6991a5a802f68ef0539afc08a4ead210c0b2cb6cc9c0041381e703babfe80104f0ebef0a0cb4872fa1f001f4eada0601d0af8f04eace880183fcc1f806ccd3f10a02bec8cf0301edcbff0803c2cbd70234b6b716e094d2579d8101cf94e801939cc90105ef1efa9807afb4c90002adf9c394ff
def q76 : List Nat := eval% seedRows 128 0 v76 []
def v77 : Nat := 0x1c3a2cb0665e6df0291c8e30601ffff6bb2e008018ebaadef0ae4850201b58f870d02f0858f04c787980301aaf0ff04eba2bb04a2e8b60c80e98103b998e90063efb5cf01d58bd01aaa8db002eabdd502abcbf82ef807aae106d5f107ce8b029e8ef50c87a1ea01e1aad9007dc8a8bf79c884010581e987048bd8f501c2f4820ee1929904d583f5020495c68f0101cee8e7091680a703d9d8a40268d0d70df4f9f308bee12ba4c901b7d9c0019c85d68105ab9fbb1e918f178d8c039baca10401f39ed761d102eae7f603b3d0f80207d0e6af06f80224f98f0402c3c6cf0effb10401c4c0f71c81b8a56ed603068890d70189d1c7f404998bc22d89dc0202e291df006dd6c701868eaa0502ccfde708c787860ca1c90d99c78b0102e282df16c2b303d99d53b201ed86cb77839c880187d9a001a2cbebf802e084800ccd93a338bc01fbcd830585bd9101b8cdf801a2c1019ca5c4ab03ce84c0069edfd425d8a02add9e855cc101aab68fc01daff8d4048697880a958e018086f9d00a02d7f1970706dbf7040182e9dcb7258cf3e806d9a601019dfeef0c01c0870b3c870003fff702cfa4940101a8d08f0194f8de8b02e78bb398030b8b870402a9ddb7030390d7d703dbdad60402debbe709c1d4ae1a99e10a0195d7a2e763abf102d6d4810196f5b50c90fffb1b8201018bdf0291c3d1ac018ccbf901d9affc7fcfe016bbb88002ad03bbc69001fd9add02c5c5cdbac8
def q77 : List Nat := eval% seedRows 128 0 v77 []
def v78 : Nat := 0x6ccaeb0526a6e70003a7f6af0505cb9701afa59e000188f3e70401c28fdf3ca5c60001b6b5afef02038acfcf6e9ca4057eebef00038696af0562d0e703fd03959fc60001a69ccf038ab6be04c3e080cd069bce0425b7ff0892a908b6c79137e4e102ebf90031d9df0182ae06019c8af702a5da917abbe10ae0968b07abff0bc5d1d43087f9b30303bfff0b02faffff0007c48f0273ffff0401fc870a41fff70441ffff0101fbf8970002bfff018dbdd31ec2a90501adfbc70503fff7036381f9b70584d1a801dca0f002bf84cc0721f9df0ce6c0d8030284cec73b8d96980318c79f000bf702e7a9fe08faf43ffb860033918713858f8e0984fde612b2b50064edb2df01f9bac80687cd01b8d3c20207a7fc970214c0c9f702d90fbfbe024fb79f03a4be9106e40e0204b7bf8707c3ed12b8ae050390c1870192e00399eced0001af69dab101028c8fa703fff5018ce8d5910101b8808f0203fff7041bc8c0971886b70b05c6bf149edd0711b5cf0701b49ff72edd947ffee40101bbc7040189fbdf0e02f5fc9f060995929f04b1cc08f9d5d60182f4f7c4001fdccbbf0603ff0716d99703e4ebc60604aed0ef1bf59fc102099ad702039bcf020aeabf039c9ea10186c0c30043ffef05018281af0806e2ff0001f7ff0fa4b5019f9f856ad59e4896cb2c85ff0b54f3d7099a940405e5df6bc8a413f9b602a8c3e00105bfb70a3eb3bf0ffdbff50598e0a5015ab7068f9dbe02f3afd090ab
def q78 : List Nat := eval% seedRows 128 0 v78 []
def v79 : Nat := 0x11deed0301fbe6e704a0e99809108ac7d7019ac2a9b204b8c7ae25fc85b80029ee9f9701a590a303f1cdf201f3990001c3eeef0bbfc121b7cbcd0210e2fc870001a390cd8f02d1cb0102ef010bbcbf058bd40c84afde04ceeee10bc5b3e002cba8b59017ffa28016ad06ccf5030390a1bf01cf939405d99ad10004bd8bd757d9f9c305088f2acd12b6f74d940003a282df11b6d10501bb95df0380affb0686961492b600679f01ffb7a0018ab9830397a001e0a0ab27d0a23ffecb62f892b84fb1fecc016e8f010389fad704158fcf010e95f4b707f901f7fc0dd8c801dea334b1ab018a888c07049bbfaf1194cf11998e118c05a3e604d59c930401b3d8f6d703039ffce704facbb91f82c5026bed8f0503a9c0bf0539c5e70806a384ef01fc86001efb93df020395c48f0759e6988f03a8b18e0cc3aca01c99b9b306cfe4860204aed3d704d9cb0601bab7088ffb8c018e86ccd304f5d80781f004d3dfca09aea5c8099ac4b2149cb3bc03dec5bb040395ce8701d8ef9801f88ecb0aabb7072bc2a8af0002bfc0ef029ca1d201b0d6bb9903d0b5860002efbdcf0db4830583aef94fe6a6040dab9f0c978e0385e28503a18ffc016e82cf02b4b59e0276c0870102fcaaf723b5e31fffa4b2018cbb97a408bbdbd937c6e030acd40002a1df02de8cc602f9ede932cd8009d5c0e10615a0948729a39807ecf895014fd9b19f0101af030390ede700038dd9cbcfaf
def q79 : List Nat := eval% seedRows 128 0 v79 []
def v80 : Nat := 0xdf08301f0adc003b2cc8e04edbfcb028a8c9801c9de1ba2b3880503d6a0ef0419f0ef01eee69d04d7e9ed02b7bda801a891d8c95fe6c06ba3029fadf61ed6a50007a1c0a709aaf90003edd3f70193fbb602af83cb02019b95970b02b7ef0403eec1ff0320c381a705cdb1f001d1949b0005c9bf0193c3cba325a90141a58f04ffb8d001e5daedd10cc8ab90029da5d84aee8c01e0f902849bc4f50503b0bc9f11cfe80304a8a29703b7b7b501eddcb80a01c3e7c70a91a49e64a004e0f3b00432c8f71ded01ecc0fd01d39a89a9018886d30001bbec8f1198ecbc03c9a3901ca0d6c00301e2f0e725e3a10502a08701f9ccc0c80398f4890601adacd70589ce850003b090c703d7c2fd0180b0d5cd49bfa4c80a8db0f065e29902b8cdeb22ebcd01879b8142b83cc6d741c19601f9ad8908f1e7e004e7aeb2dd050ab28f094b8f10e2860201eed2e701b589a1060ab4b71ae671d39e4b98b53998e30128bfbf01219aef01948f8902fff7835ffde5061589a48f0403f6aca7049f8af018808ae20195d9c50756ecb702ffceb80fe4f90198f1dbe1119ed402e4b7ed30be9f46c1f53c80fc4b96ea0d95c601c9f3c101a8eb8602878af54dffe60cedcce011b5ccce75c1a9cc01d1c0b803ba80a101cc818b19a2e6980783b4bc01d78ef001abae93a87ccbe403c0a8fa1eab97cc01028eadaf0b9edd0306918f0293c29e01a5cfd103b28f8093de
def q80 : List Nat := eval% seedRows 128 0 v80 []
def v81 : Nat := 0x9e8d202e5d4980bd68bec1ab0c70283f5f8dd03cb28dfc68103cdacca8a05a8f8b804d69ce8010284adbb9f04eb8004ac8b98f613be850306e700798f0103e6e49f0001f88aff0109a3c703ddbff70802d7ff3493c501e180e401e2d4950483ec0211bbd70501abff2889d701ac860002bfe0cf0205ffef03a0949b0a068bcfef0209fad7b70201d7d2a3af0ab1b5b403f5fc8c0280830883e30709fbff3fff8057aed305f8c2ee0393fa01a690900eb6aff0011491e1e701d2ead9a40601f885870b01b5ed8aaf1f98f5dd0260e7030790b70488acac019fe3cb0601f6f5adff17bd0105c08f06dce7080b91fdef25d3eded05ca8cc91ebcf803bac5e40398c08409aac10112bba5bf040987f7020f8d9701d8f0c6a8060ec6d70af8890573af0103e083e7022fffa7090fbfff0403e0bc871f84860203b0f18f0601ffff0002c684f70adbf50302d1af0290dd03e5a10501aab7e749d6c60f01acb5df020ad0dcf701ab97c001d5fcbe054ab1a703f8828e0303f59f970fdae3d604f69113f2948001acd8cf95089bdb9817a4c8e9001edd8703dfa38000018c9a808706b5d7f602c0c513df98fa07ec950f97a3c40501bae73cf4a457fd06969cc801d8dc8901bdffd4ab09ccb9bb28ec8ab016d4f9d00247fe970591a2cb0c8f8ee00001cdb9a2bf13dda30df40501d1ddef1ab5e90314dd970467c1f768c290000e83c701e6d5bd0002baa2a70707a59dd70399e8f103e0dac3f4ce
def q81 : List Nat := eval% seedRows 128 0 v81 []
def v82 : Nat := 0x201e18fff0104c2dc9f063ffac6ef04aef7897a81ce9301abfff21990d90204ca95a702a28b990589f9e10324bac9cf03069adcb705c3a2a50c8ae8ab01dac7aad601b1839002ca8c992daedfc006e398069999b00b9bb9a101e690882bbbe5fd0890b5c47e8b12b4db06f101e381a301c2e99135a5eb8001d7c5c9b104bafec804dbe2d40201970023e9df01ba9d0006badf9702f79efe2ec2b7d601dda6a9a40197c09c34e9a5000987a0c702b5a7e102b9abcd159cdee601afb8f8b815c08880128294aa01e994010591edd7000bc29ce70201fbea8f3382899a01ffa0bb02ace4812bd399fe05e1fdd20519cef70e0001bbd702f7be0235ffe71dd6ad01d8f5a00292a6bb010988a701fbcabe03d3d8b8069ee0f001f6ad9e080c93ccb70337999f01eb88e4b316f6e5109504dca5e501c7c5890302c0dddf488db901a087ee080fbbd70291fdd536dafc35f1c401baa4a0708ce80589dbb401b7e601b8e4ca02d2e2cb30d1840fbada01b39291050280dcaf0901bb94af0a4487970287f8d5057ff70203f8e7df339e9c0188f5890302ddcddf01f0adb8bc22dad40696d9f00c9294e802df9ee308edad0676df020ab499af22cd9403f38baeb0069eecb302b7b6962983df8007b6d8d84dafea03c9e301e28ab403d0d4e80dd6a908e880e102b7f4e1037fcce701e7f8f0c209928308d093e605def5a204f3aec10001c7b5df049d9a898adb
def q82 : List Nat := eval% seedRows 128 0 v82 []
def v83 : Nat := 0x28f85f3030781ca8711a1f50020a78f04dde0eb0498f2f20102fcbda702b3f9cc0304f0e2ef0296e9a3f107c686b004a280b506a690ec08b7ff06c5cb0492a4d90102adcaaf02aa945286a20402b5bc870a9083c809afface20efe08804eac5e017dbd00a02a299a701d487a604c3e0e19d02a3fbac07b1aefc0102a2dbdf038d83f202a581a8d0139b8fc004f29d8007e1f3c12f9e9ed23b83eafb03acf29e02a8b9ed0a9495d0080c870909d1a706c4db010f1eb9ce4a84e30104daf5d70809dfa701b4929c04029ac8d6a7000b85d1e701b791a60886e6bd029ae0bd000bef08d8b495040286b7eacf0186d1a310c5b302018ffbb704fff1c00101d9ffc1e717edfc0199ed11d206ed8fa015a188b80017caa4f701e1de9b09d3b4e20eb7e19c049087980d51e1f76feb8901f5abb1f022dbc9bc05a4bc886796020bc5e0ef043adcc5a712f3e11dd0e020b2a80010a9ff02b0cc91cb0dd4d843d299ec6be5d3ab25a58202b88b81049ae199010596ce9f05f2dfd40503a6ddf701c6c18e01adf0d801cdd40702fff7ff10a78a8c0a9ae0b903259ea701f284a6e001b5a0dd0c1bc5b7030282f9d763b4840501c4cc870204cc870202ecbfd70e9ebf881cd78c1b8ede28b0dcd820f79d09828695000592cea711c6f69401c9e19b8463a8f4021bc4a71da58d01db919b0822daef02a987963dd28604cfb1029ef503018bb9a7010996df26baea0034f7050ff8cf0326ffef04cba2f6cbcc
def q83 : List Nat := eval% seedRows 128 0 v83 []
def v84 : Nat := 0x8a0e3a03d86ca3ffffb08cf869b0204aeb9d720c2bac009aabfe30898bcb87a99a303b2acc9029dd4a7d512d9d0ad0602d78ab70205f8f09f020bc3b3c716a3e8f368d1b601d6b285883bc0e5d0188b8bf3059eaebd0287a0e0db0d0397a1cf2dc18d0e88e0c0028881239d8e8a5bcdc206ccf005bff0cd01fffe02b3f7ac0003d1c0df0209b2fe9f02d6d09dab0c9fd2c909fe979301c2fa0105d5cdef1ca3f5b82696d6073ab9e2af01ddbd01028c84e4e716de80db0307c1b1d703dcafd833c48936ef97c00610dfb702cdf9ca043af702eba8980501a6af09fd879801f3b1f8ba05b4f1c80001f7d0dcff3684e3ec0dccfae00401acdf03a6af810006b5c1cf11b3bd99029fadacab051ffbf3bf4d80f006f4fdb01383b4ed0454ee8a9f020de6ff05fef2a90387bbb1d1020283a3bae701c1fbdb06059ab3ff0b02e6eaff0a02acd1fcc723add89b000586d1d7020ac98eef02a9eb968e0405cea3e8c70404b5a5b7036faedf02d0ecce09b3e601e5cdda0370dfaf01ac02d7dd0126f9d707bded9203b8ded502c5b0d30a02bfdaa9ff04fffb810897e007d5bcb412fa919904a386989b2c88808508bb818105f1f5059fcf9c16ac02e29dd03bb3f4040ecbef8f000fbf95cf0283918bc010e080f37fde0de78606ad830013a4bf04b19cf031b1860fb7ab02a8c2a80cc48d0302f6b2ff4aa18401e8018ce2a32b83e758e1b51482f401a3c49c05868fa4df89
def q84 : List Nat := eval% seedRows 128 0 v84 []
def v85 : Nat := 0x402edb0e8f73bf3d415c0bcbb02afb5d61ad8e706b0fefb488231ac86a20da3c0801efbe303a0cd8602cc938e12a2c101019cddc9df0106a7c8870007df060cadff0390f4c406afa5bd0601ffbfe7031291d779e4e5059580ee11e8c80675d0a70017cd9f04dcd2e203038bc89778cb8607038dc702ebecf9d80107e5f69f02ace7c458d5f80603ab9e8f03a6848803fe13959fbc0984b6dfe20ba39808e59ad30063b4df08c787a81dc4b203c9c702df99dc0131daef038495ea01d3fc8401f4f7db01aaed0e93a50105d8e1a72ad2eef25ca0eac50505c88702170605f3ffff07ffdd0a80a50437ff9f01ceb7b717a4dd0801e1bfe7015ac0e7010185ffef0405f3ecaf027dfc8f0301cded8aaf0cdbfac00a8fe1010e94cf0187d8930a91f09801899da4ca031de1ff0bec01cac303f3011ea5df3ca4830205f08a870608f3ee9f109093f2000ca2cf08a4e6e31ec1d20317e1d38f0008c4b9e701c580a9fd099ea302cea2b00ef2bde0068d96fe018bbabb0322f2eaaf74810fdd06ec9305a88ef3015cc2bf07f2c501f3ccb103d6ffd529d7fb04f8bbcd1fd1f10e01bbd709f7c28c09aaa6a80dafe5a00286a4e994040cbf0108b8f38f0837c8caff0802c6f69720f6800597fbb60436a4e70b14e9fdf70ffcb18305bd81e80285a683b408af90b836e1e783082dddcf1fe8c50105b1ecc70142d88ec71f8e08fe75d3f606d5b090042acf8701dbb8f905e7ecac908d
def q85 : List Nat := eval% seedRows 128 0 v85 []
def v86 : Nat := 0x29fffb02d6ae8b0791d1ea02d9f2e202af86d0d802ea028b010694ccf72991e1039bad94068085028599f501caafe80401e5aeb72d97f3038383aa1caa92f4043fe5b28f08dcdc8d0e9cb800028983b0d70a96b5900ed09ee402cb8eac90030286af8f0104f9f28f01ddff8341a88bc80307c8f9970bae8a01bbbbe8003291cf01c597a647e7a207d7868b27a1b1b002f7bbbbab029cf0be0206fcdcdf01b997e00a60e5bf0603d2aecf4dde98940be2ec980078f8870602e0adff22a9fb49d2a5d9148889b106ca918302d4fe83f1099eec8020f6a49012b5bc010ff8c88705b6bbcfe00dcec5f106e5a1ae0209e1e38f1ad0c58301878495c30dddda940001af0280fe32adde26ecf5019f93e5000895bcf70b848ae304e7c4b001f8a8ab02e49388b1070d80d70106bfb70306e0bf9f1999b3b60a0edb8f038485fb4d8803a0defd0409b89ad73ecad5a902b1c8f6d806d2f2e909b392b60921eccf068b891401de93af79c6e60706d2feef0206b3d6ef4ed58b0309a5f8d736f9ffb412cec1011fffff0109ee8bff0101b3c9949f0035cfffdf18f3b1d801aaa516e599e40212870de3e908dd96cd0110a6e9bf029dbdb2c2088b96c801ffc9258fd3f33489b88360bec3e20cc5dc04f29ab132d41186de058ab5fa3ab1e0e401a3c4a400029ed0818700370017c79f068dc38506f481bb0733b70ccabbb6058ddba30ecef00218ae9709858ef80203c9fce730dca3068d87fd06a59aff909d
def q86 : List Nat := eval% seedRows 128 0 v86 []
def v87 : Nat := 0x1dcd4b804e9abb321f8fd12d6d3b505bfebf405f9c5830408a5c1f703a9da81f80a019087081f87ff041de8870031c0870207fefdff0502c28297087fbd870103f087870c07cfbba7002f9edf0196f9024fcaaf0c02c490df0205babbe722e1b8ad07f8518004cfd1e803a7c095a220df86108ee1840507c0b4af0302cdb4daf70bb090b223d6ddfb03249df19704a195f9805d8b85cc02d9a4d4832d99f4031ff0ff05a3f18d02018f82e7067cc70633ffdf05cbab52c3e603adaafd023abd8718fc898817c8c7080f82ef0203fbb29703d5badd000ecef701068fcbdf0aa6b2c1098db500019debf70102c69fb7042fe2df39f99a39e7eaa00cfbdf13c2cfb102d1e3a3dd01d1cef10009c69c870380aec21d84cb9403d1b6b20e44e3e48703ebb39503cda3c803adf9ac0301ffff0201f0f0b2df1cbedfab04fe96ed14e6dfde07adb69303d181f0088696f811c2f4ad0392d98cda10e3ff41b8979538fce60484bdeaf90fa1e9fd0787e6e60206c2e732b5b306c488fd066cbac707dca6c50bdba8a809bfeabd054fbbf2bf02cdbda0f278dfe7361ce9c1cc0285a2ad01c1daa5589ea6fe079486ed02bec195c61ba2f70193bb9fc320dedee00102bb9bf70104d4929f01ecabc4039dcafd053797a70201de8af70caee4c80394db8be417ad9d8302f7fff80ac793a009dcfb9af3000def9706f9f022e48501ebf604d004d4b0ac028f91ab019c9bed02c6e38d000defd70404c5deef31ba9fc006f6fde4a48a
def q87 : List Nat := eval% seedRows 128 0 v87 []
def v88 : Nat := 0x50d80b5e70bc8cce30988d3fc03c58bd3a410ebc9f30001af34c4924bbac507d9d1880001a7a4f702edcec011bb9d068edbf201bef864c0a50303f707fc02c283de2eb2f203fec09305c3ea8e0bbcf7dc0307eed1a7035da8f70334a59f03fea4fa0807a3c58f5ebbf20236a2af0cc3c0e4056bdbbf03e188c3840db38800389a870cbda5c81898b6b205baf1c8040c978f56add18e07b695aabd528fb18e7cb9dc0798c94ad5b50dc3c6f3168dc6c009fbbfe403c8c8fa01cc91a30798a28a03c88ac88b239bad7c1197e426b6e5de07a3f2c317999001efe7f001d2a28009a6a690038ad8fa09e8d077f98e13deb104f5a8adde07a29ed1b2028ab9049af6fd005eb08f17dacbb803e6cb9a0003ecb7eab7049dbbc30486aaa20adbf1099788e00008cee3f49f05018087030f91af30c0920290ec0101af05b44da785018887fb069ae9b90185acc957d68b01effc9a040ca09f000da38f0004c6facf03b0ddeb24a39c0bdb90c60bfed0bc14b3ba8a07d0b0c803bbecf6ee0119a99746d58309c7b14c80cd0395fefe0b1e80870703bffa970aca02bad2f50bf8e9c002d0e0911ce78c9a0014ccbf1ff883810685f8a8b330ecc2030bada8b70001a6f72fb2d249f8c0f80007d9d8870007d9df03a682e440a48a0207efd0cf03e4fcae9307e7f89d03ef85d10ad99beb4ba5e0e60dbb2f8a07e7dfbcbcfd
def q88 : List Nat := eval% seedRows 128 0 v88 []
def v89 : Nat := 0x2149edfaf01c8ced903fc30830187e268ebefa00fe9fc8a0ee9d5fa0204ade3d7d709e1ff981795efd00cfd8dfb44fec1d00282b0e3e909b2c9a001dbffd10de8898c03c2aea40207c8c0f7039f92b501c4cbdd05dfab920187acd1a0039abfb2f4070491a38720bef00104aaf08f07998b0b04cfff053c8eef0303bea19779818b0102fba5df258feb8604a6b5da0387a8fe0205baccef0230cf1beeb6ae1ee1d58533bec2da028e8c9b09daeaf803938ef5b40901e4bbef081bc0970164bbf70612adb709bdf105b9ada66fe4ad01db9d8c0601ffff0796e5067ae7a7053388a7030498a4df32c98e06048bd9f779ffcdeb1a98c58901edc3c4e40de2c0800e9df4fa548489d40016cf86e758b4fa0104b3948703bcbb93ac0363858187000bf99edf0196f8f8030b919b870df1bb940301b8e4cf62ccd26586b88d15e89430c902e0b5fb01aaea01a183bb0016efa70153a0af0385d28b04a6fd8de00193d8db03f3c5ea0249fddf034a8f0a08d3fbe726948407e1f322fada029192bd01d9d5d90205de89c704bba3940428d6fccf2bdab99203c1dad28001ffe23197c20987d28510a7b2e363fefd079eea05e0bd9c3787dfeb40bce10502c9caf3c704c9f89c5999bb800180f6a89036c3c524dd04049dc0e7048bc0b404b5fff252d8818d0101bfaf0710d3af34a0dc1ffff607e298d20396f3b5328cfb0aa1e609add1cd0493fa9a06a2d1d40a46b5cf08e5fef2fce8
def q89 : List Nat := eval% seedRows 128 0 v89 []
def v90 : Nat := 0x20a4a2f80193b6de9801019afab770dc86b305a98cbc8c05a8d2a40481afec9b070adcfaaf05b4c881b30704d594bb9f0bab83829040e1ce0307becaf700418abf0796b6e30628a78f66e9fb02f7ef9c06ab88f405fff3d31298b0071a93d704b4ecb3010782fce703e8eef80bc6ff03b4f401abfad02584bfe25482a609caeab905b3b5c304b5c197c047bfaa13f1a8820ae0a3fe019ed49315b8bd070fbf9f0e8394f6019d88d809849deee5004091eebf1b95f080030a94cccf0018abeaaf0183b5f9002fd1e4d70204978e86ff088880fe02ad98bd3feffb0bd0f58002cbe79b18d3d355ca9301cce34f92a41fffca01e9dfa40598e0ce06ad87ce68a78a0afba2bc07e482ec19fdcada09b68cfa0987e38e049eb4cf8c08b280e40fc1abea0506b1e49f12d997c90efef204a88cca0508d9baf70eb0af9201c5e489014d82c3f70983d5c105edd6c909a999d6eb001ffdb1970718dc95af048794a4c50dc18dca041ea1dbdf1dd4abcd01f8f0b88a04048f0450ade700438cd7020a869aff02d3ab970301e5dacf0002cea2acef2d8dafc101c6c69ec30dd7c3d2020a87f59701a489dc04e3829b02f490cd0017ef7ee89d50f0880708b994e70402eab89f03a1809600019bbfaf34bfd3032297f3ff0db2fc82259793eb01a9d3d30401b1d48701e8a2040893c7f72d87c8000188d88702fdc495f033c3bdd818ffa4de03a4f8ede039a3e00011f72ec6c7bb599fce099297c2013c94c6e721e58f953ef895031088faef09c3b1fddbbb
def q90 : List Nat := eval% seedRows 128 0 v90 []
def v91 : Nat := 0x30baecf87050689feef07ffeb0dedd8b600039dd2da9704daf79c0ec8b8a80693a2fb04cf9fad37e180e301ecb4dbf20125ddff39c2ca03bd01c4b7fa0009dc9c8f63d784019ca1830323dbff0205ceae8711a9a50defd6b503f7f49b2aa6bbcc09d1b505019f95ff4dd9d50af5bab20523fcfdef03a0d3b4a21de4fa820c9aae8b45cdfc8101ead521c7b924c3d9108e98b40001b8d712a192ae0401abff091a99b28719caa4ed07dad19b04888fe234f2d307a99e95048685bec90503a7bf0afed8cd0f860074fdf7bf05038f870598caf609f3ad05e69ed30028efaccf1893ba8201ddaabb0618b582b7010198c2e70588e6f8f00c80eb8b28dabb04fae0ba7ff5bdd137fe0406a700019df9df0aeebfa403b3bfe101fabfee01d3c29b0501bffa870897e492078dc79101aad98407aedebf126dbc8f0180c4c10604f8b4cf04abbfac01dd83c2028eed8d05b1e2c1044fe1a0a71d8cc6179b88f37fa39104ec83a98345a486098db528cde384003191f58f03a3c9c7de07c1c105b6baf6e016cfc6cd468788890c98ec9b11c5869b2fd8e102968e2eb49e0fbfe7c5062bffcf12ffc5d50205a68ddf308effbc05a191da03efe30482d5edc078b2c7e10df684aa01baa0a422f686e003aa9ce41aaad92cf4b8a501950bc5db000184fd9f0beb808516879304018bc18def0196b1d10103e080ff04878e83b22cc7b4e10fa4acd366d4ce8d0afee2ba05e281e203eed680d11ec3cd06058493a8a75e879e08e5efcb0101bbdf012e86b7e7058eb897e91fe5ef0af7efd9fbbb
def q91 : List Nat := eval% seedRows 128 0 v91 []
def v92 : Nat := 0x70e2d0dc0020f1cdef40a2e7b309b7d8f7820173fdc3cf47bec812f3ad0cc8d7fd0599c8c102f1d49da21791c5860280e50167000db5af08f7ac0da5fd8105fec58503cff813bac60299aab80bbaeb0009ddb4f70102e79f004de2bf0004cffdf707e6b1aa0385d2e99c3c85b0940291f0d5b1020cb1ffcf0406a6c0bf032ce6bd8706179ef72dafec0905d5909f0001bcf6cf00058eaccf3682c50106b2f4ff0303cbff050af1d9af12e3cee671bc968404ddac82bc26dccc0043dbe7002fd71fafe3e8068c8b8b0adf8cbd01f9c2e10da89dd50cbe8585007481d3ff12d7f70882fe830004f9a48702eeb282b2019d86e282032dcdc38f011ee8d3e7041599af05c390eb078bf3b105fcb4a9b00001cff587df65afbe22accc018bd59f8204c1dcfb890191bdfb0bfaa68a429dd0033196e71edbf3e204b0d69d0ecef10130a9a70bf2f5ec05f6ccf4fb09c3bd8214e4fa9a0388f0eb05bda402678ae726d7c6fe55ffe1f502e0cd9adc000c81e4cf0605ea95df70c3fa0be5809e719acd050598b7b758e6cf02739bbf28faf50506939ce70490c9d91db5f901d1f4b5070ab6bf020ef6d70a9698850205edb6f70402aba4f70305d7a280ff30cc03a98deb01a1a208cebdfd05048a95870301c7b8f711989504859eee000887ef0609a59c9f62ccd302dcc9923ee6aa040ea5fdcf12a0ee909211f5cd9564988d0ca891ac05fdb49006b4b2a9038db5950980def203e9edac27e580952ba9cbd201c393c8ad0a0bffffffffff
def q92 : List Nat := eval% seedRows 128 0 v92 []
def v93 : Nat := 0x69b5ef01dd8c05e9ab27f7ba3a90810d92d8ed0501cb90ef21f7bd49f4f2559aa82a8e89ab4b8fb20e99d6f903f2b7b01bfae0c20990e8910184e7b9ac0605bb89daef03a29d940505d7dff704a2e9ca549abc0edc9ad218c1d20f91a0fa0631818a970182a4d7db0fad83fe08affeb203e7b8e1896d9ff1c80ee3ed9d39f593d818e6c6aa0306f7f1ec9f0586e7fd11f6e1d4088af7db940bcfffa009e78b02f3ffec0fc293a807fedbd505e7e7a4658fda08dfe09c04b6dadb0002ad8a9f0ac8e9f422e9a6fa01b2b8f7b2058be3c3b929e8a98d0adbfad10101ada1c6e739c3952ca78ca6049eebecb203a9ad93ca15df8be0050f82908f09d898801382bd9606e6b8cf9a0ab2ef0401c68cb706b7fc0106c3fce713c8bdbfc06f9f9d03bef309bab0ac03d4a0ca039defb4058defc578f29b015b9adf77fe8e9210a0dff0004fd8b8a71fc4beae0786b68404e1c08dc80caa0004c5efef0cadae07d6f8c40dcda5830dbc94f2040bffdf18dac543809fe1000183b7a1ff038faeccd80188b6d79901c289eb16921ac2c0cc1d97e391058981dcf309eb8f10acfd005a999703e7fb061c96f710d2d0ba000182a0d8e7060dd6b78706ccf201ddb7ee049286a80cf291bd05b5c7d8ee04018ea7fca70004b6e5b707a796d6020b81ea8f0208e6af0dfaa1bb070193fe86ff0ad0e58d0fce8cd00105ecdfb70883fea308c1c1e3042da0d0cf0fe5ad48c9daee05b6b9d38507b2d4ea11ebd59239e4012db69f0daab0def0c9
def q93 : List Nat := eval% seedRows 128 0 v93 []
def v94 : Nat := 0x2b4bbca0397a5ec0228df0208d6e4ff20c993cd000b908def1186db1986af810defc6d407f1a9d9f301d5b6fad20ed093cade17dbd6ee07b6b9c7a04d81e3f307b8c9078dfec521ce98f910fed282d56184a403e18a011bfad7018faff90ddfd1ba40bee0579def0216e701049f07c7e5c56cc0b60280bf9501ae21da9936beed06059bded709cf8bdc079fd1a90ff0fb8a04c49d1bbbe43fe098a606e4f6cfdc021b88a0970c1fffff0806ea808f79fefd08dbfefc0806f5f0e72e8ea10921cac3a750d8abec0106daf2b3e71ae684830305bf969caf0068e9af04b78b16d4e1883dd9108be4b101849c9dea050ff9fa9727cda20115bfbc9f0009adf0df020697b18eb717a8bdc202c900019481bc870efcc7850bf7a907e3e1bb01c397c28601c1bbc006fcda9103fa06dc888b09b5ebe907a4c7b908cabdd20c949b8a1388defa1d84e38406e3bda7810b2ec0870713c7af080199f7d70252c087030dd3bf8f043bff8f7d010191bd87000ed0bf87077f8487010ffdbbff01019282e70307b1978f4db5b405a495d501edfcaa010fbf9f053fadb3e706d0ed8c56fdf2fa0693e3a1d8050db1f3af047caf0479ffe70480a204209edcc704ffdccfa40e8d94fb018dc98ca10989dcba3edea10698f7cfbd01c3a885aa1be8a8b12ef0c2b916c4f8a316cea0b40531d9f71e91c79c01b4e4e6eb0592f299ba030e8ad735024ca8e70882cae8081c9f8705e8e504fffff5030f83e3c3f0ef
def q94 : List Nat := eval% seedRows 128 0 v94 []
def v95 : Nat := 0x1099ffddf0301d8a1bf03b2c305be9cee0032d8bbff61a7d1021594c6bf0edec9b939a1d7e4189f80e911d3c5e119fda91ba2df922897f0e111d0ead90af8b0923995ece206a8a6ccca03da9aa6050281f7ff040c80870981fd0a29889f030ce4c9ff02ed03ada79901f6e5a157d2f404909b0ca4f9030995e706a3b9da0287f9eb12d3b90287c8eca605cbdac5c118eaf2a1021ef0a5e70ed5b8cb040be0fdc706fcd7c6bc01dc86d9b301fffcceeb33b1cd19b7ee08c0d39a9a0062e1ef19c298da07bf97b902f38ae171aaab0013d8eaf70307a6acf70101cfac9708ffb3a208f8c6990101a8b4d6970781dfd8b94de7e30006e70c9bd2f615e3a49e13c0989c020184949cbf059698fd8101babced8d01f7f48a93048de8019bcab201b898d118a6ffc601a5d0bef811ef8d9b05a8cc834498ce010190e89714a6c912818d09cbe10187a1ba038eb5d1020d8c91ff67cbdc2697e6ab0307d597a7011291fcbf0107d4eef1bf0611adbca708e2f1bd77a9fb08f79bd301029d8bd70384f8149bd102e68ac10215c9fadf17ad86a60357a6d70ef4adb301bb84821186d90ea4958b0b9bcf9e022cad9705f1f4a40214ec9baf17bccc920005a4b5af07a694cdf321becf18f3f3853096aa8914bce30324b8d734e5af9311f0b5cc71939e93060bc6dba70ed0e6efb2019df592c40116ff2efb02a095bb14c8d091388ea20301e19be709d3e9fb0fb6a78a0295dcfd02e594991fb7b9cc1e88e8e90da8d6e30bb3ebdc0790b6fcdd22e598a116fb8dd110f59bfbd989
def q95 : List Nat := eval% seedRows 128 0 v95 []
def v96 : Nat := 0x2be8df0413fb8f018c83d91dd4a90013f8ee9f0ac88ff260b3f2f8119b90ad8301c38580ce7a8e9a0c85d9fd05bce6b00291c2ed06a88da82ee18ce527bcdcbd08f9e9d88413c8ddac0999fda80eb8ebc303a18a45fed10591b8ea7f99f301a3f6bb04f583dd0202ccbfdf018d9ecd0609ca93c70889df890dd2f9dc088fd1a20030cf000f878724de88ba0015cdfef701069b9f0008eedfcfbf13ffec831cdcf346ff871b87d0f401a897eb0381c4c3259ec8db002881f8ff18d1c3ac23b4b6f0018cac99932ad3daaa02a187af0110b7d9908f0328f08fbf01cf81effb098399a3aa2795fa0ee0dbca0dbee7f83bf4b3c801d4e3da38ddd0c103ac9afaf11a92fe9e2bdadbf8139ca7830cfefff805a2a8f0a63ab4bc810701cdd4b5b70282aab29805d286e30caea9c93084019aa49221c5a99168eabe33a6be01a9a181a812c2e6c13eb1f176daba06e480f3f51397a99b000ccbffcf1185abaa0290e9c606ca89a8ae11eae1c14bf594a670e7c1e10796d6dc12e9a1f00426818f1387fa58b48108b1b81ec4a40042bb918721a1a9041383e887021cc706f6b3ec0327ff018c87b30407b5f9cdc701b0aeb2911b829fd202f684a316eed4a00428a8f29f01eafcb59406b2c1830ded93e10f84cad90201cdeab4a707baa7dac23080b7ba018cffe8cd069ef2c003fba0daac0d7cacdf12888c9902ac78d41287828312f89aec10d0a4e2040680cccf5eb6efd507f2dae1c80c8fab0a2692f70611ad976aaba90a0bf69ef71ad69312bfe7a4bffc
def q96 : List Nat := eval% seedRows 128 0 v96 []
def v97 : Nat := 0x1dba894ba1108b0a5bf03adcac203fcbb9907e1c4ea0359f08f050896c2df0402edcd9f075394c1bf02d20295c30bff859e21ecc90008f5dee9a701e691b99068dbbe14e2ab02168d9fc701f4b4c807ea83980281c5dfeb03b0862dcffc01ce88fd030188fff70194c0801d8bbd9901d5baf0030fcfc78705cc8094039ade9907ab85db0216ccf7870785fca40acaa1830c80f289e463d08a1fa28d01a78ff20497bf0315f9c79744fbd8f906cea6c89802d7ba97d108b4b2a09b0eaabcc6021dc1c721f2efd56b8889f12da3dbab010d8a9ca70101a9cc9f17b986ba0606fbdec70457ff970ecaf9c00117c6a2a70607b8ddbf01affea429ea876cb0b4da08ada8b29301c5fb85b90287d79143fd95bb03d99de103ccb6bd3edd8e913bf7a6ad02a19092042e99e4e7028381d0b408f2aea78125afb482091be70ca194ea0301d7e7a69723acf407bcc8da9b1694d6db0989f3d7d1018983bbc212a6a09a01bacc60e5b84de2839918ea9aa2398fd0c20a9d9a88f30b95ad0439cb870bd2fb0bf78ec514d191931099d2a102b8bef1a80049f2af14c1bbc7cb1101af0640c0870cf8810616abbdaf09c0acaa087fd18f041fffff14c9c2ab0aaa96c1b6019ed4ac13e1ec8653c9ee0003ff032ab1af0001af0ae08fde021ef0b08f09a7a0d9b21ec8a4cb169af585810001af024df5af1197c3c3000cc1c3ef29d28d0030aef707a4c3ec05aee7d511f2a1d402c6d38609a4e9e10412f3af018ea8fc0076ce9ca7000994cb9bef099197fa067bff14d4c0d09899
def q97 : List Nat := eval% seedRows 128 0 v97 []
def v98 : Nat := 0x26c189b234e1a6b909dfd53dc5e6aa0304ffe70bb0e5aa0eea9b0cacc1c18a01f202ee9af0c30e90cff80990dc9b0effe18c0ae8def3eb4e9993b13acfb12de5b88118c486ac3ad0ccf9138ecd9308bcaeb260b298c00ab3dbc48101c1bd8309b0c5c8013dd3decf0187eaa80189bdea4d9cc6890fbf9e01eba3bbac022fa70619fcabdf04e4cb868123b8dfba0431d9df19d0ebdc0ea49502bcfc8607f980b409069b9f0201978dcf15cf90853bd09d04a39ba302cd9911b6f261ad039cc30bffdc8302f6f4f1a308cee3f6e826919c0b95920194e3d617f383a9010be1b2e71bebc0d605c4f1d304ed89e402f7cb9ac221e2e182910423ecc58f30aef20ca5921181bd19d6e1e408bcb4b116c7bacb04ebacc40bb6b0e803b9c18a368efb04d69ffc04aeaebbc2030197ffef061780809f0320d70b4fdebf026ffddf000691c28f0003febfff1bffac03d481e80e01a5faef1a80950606bcdec6b70fcfbfd63105bdaf9a2af6e0bd058792f402e68f8a04d38fc0de06a9d20ff51992f21788c48308b7b8882a98ccea3687d6e21ef2a9e37ec1d616b5f58c01fffd028cdefb0789acc0c93adfa2800401a3fffff704949250d14294ac14f986fb0ae0808615eb840dbbf1981796d7d903cd8bd50232c4f89706c193920cd9811cc9aec60193cedb11e2aab60f9df1ec01b8a09301bad39d0686f2c90899a1b7bb021ffecf1bb4dd0826c1bf020195bec70015e48297000be08dff0017bfb9bfdfff
def q98 : List Nat := eval% seedRows 128 0 v98 []
def v99 : Nat := 0x101cab2c6871ffabe920701e5bdcf0027e3f1a701a0e1e19367e19e09e4ed92ea52d4da08ada7bb18bc9dfd23ba9103f8a7f20cda9e04ccba0883eee30304c4ffaf01c5b795038bf5d817e1fe820104effddf65aac3f93781cc01848afda801019f9a9baf0693e7b4ab02b8fa85e80ca2f5a24bc09ce025d2924cb0d3fc09cbe986fb12e2c2c1028d9d98b006d8b3010ff6b4bf09bba3de0aa4da9108ceb18d12fa92a634e5f309ddb105e6ee9a0285d6b80e98979a088db10229cca4876896e3e601cadbe209d4a4d69308e48fa00280d7bda22dc48885091c868fc705b1c30502bda1d18f011feaef1198d2920dd290e10001d08ca707cdbfbb4b9cc911de9bb911b18db001d2d0dccb01a98381d2020a8faaeb8708fefd41c5f974aafa018be8b108ac9d1ad29dba0387d2de980681beeac90299d1fde90ad48a86d901e890acd40591c9019dc0b123b795c30234e5f70007deb753bbb7aa0586f6dcc336d7afe008828b4c042ca6d7069398811cbf9ad9049d9bd90bfeb01886a5d0000fc9fdf7348ddb0116eeb2970148df05f7aff0ae05a1e0e8800219e5ffb733feb30ce6808259ceb8f14decaa788883010bb2e1b72fe1e7e30120a75bf0a1bb0199f8dbd045e6adc90987ff988019ea82040181a9d7068df3064080d6ff0207ff97ef18928fe604a4cfa3024ce7ff18dba0f6001acb928f0bd7dcf301dbdd898321e2a41aa59bd8030ad6a9970103a8d8e70306ccaec1df3dd81aa7d2f019d1dedfdbfa
def q99 : List Nat := eval% seedRows 128 0 v99 []
def v100 : Nat := 0x3de6cc10e6eb9a20a7edb801dff7fc0c8e83fd30835ccba6c355ef84c10d9fc9f98802cce9850339efff0d1ec7fdff19eeaf0101b4808701ff8501f2bb860c95c583021199809736d6f50101a3d6df065ca99f051de2f8870441878f041cff8779f983000ca7c88705ae9ddd26f0a901a6d90f9785820bb4e9c552acf69d2e8cced922efe81181daf00d9fc092a42e92ba8c03faf9890fa8cffb78810001d7ccd71c8cb8b324ef815e8d84318d99ae6db180e21e9fc9fc08f6c1f1d1001bf6e8e7028c9f9c890fa0fceb01bcc3bc0cae98e9e104f9bfbee0021be7029acaa30afef0b84ffedcb033e0adf90cbbb9f09a01b4b08310e9d68009a5f1f3020289f6ff2b8c8a258acd25e9bc010dfdf70f81ff8201b0818b0265e5e7089697fa0383e9cc49dee31c87ca05d3a6ba60f0efaa4091d1050efa9ee70ecef103c997c223b7c5ab2ca9fbe101da91da9b001e8083cf10c7ecf02df5fdce0adfbb82d90488edf809b0a0b87493c4b203addbc402a1f6f6da021de48aa71ee2d58b79bed805e4830887f6dc8069edcea228f0e09a09c9a12bc6f0920db0b0aee101f8b083d014dff2b1108ebac9d83bd090922bf8c8dd1dc3d9fb01fcfaba05f6ebca0dd1d7b8ab59dab4c912eff3abe2030a92b69f11ffbfd201028ef5b712eebfc9001aa5ff0cf0c3d2dc76cbbb9a1799a2f611ccde9a109ca6a238fdcfa80f99cd26baf1d1cc0511fdf5ff09fde2aa04bdbcdc029a81bb0daadbeb030badaf1bdf9fedb0fb
def q100 : List Nat := eval% seedRows 128 0 v100 []
def v101 : Nat := 0x28f99a0280afd30019e18aff56b1a20209bc86c70ceb8d0107f1ae9f199a97917382eb0020c4c7bf12a0fd9d01febaa320b19c8a2197a62cdfc3940eb8e68b9545c5eff001d1d08408e8e034d78fa916b7d68e0a8a87c149de993ffecc0ff19ca113ac9cc80da9c1c02380f38503239ef6ff57a5aa0133ff011bdeceef090297a2c712d0dce10513e2e0ef1094eef013edece330b2dc8106e483a40f80b5a5bc2efbdc8515dfa6e065eef1eb20a4bead02b98cd7920501aaf1cf03f7cbd91fbbf8efa901bfa4fc1cf4fdc01088cbd304b39505a9bba90232d4929708e2da01f6cf9b34f88fa04584aee40ed8b5abc601909fc072acdca007d5e9dd24c193ec4ce7d1e40d8e84830e8189c1020ca3b2e70582cde913c099c635d1d3fe5c89b39b0f84e0e2c80648cef5b71eb9adabb001a6b491fa208a878a03349af3cf0ee7cbb59178c3b7990cd4b78015cdacb022cecde79101c9c88202bed6830b0183df2ea8f2f402acdde105819bd2089e87e001859fe50101c0bcff10fefda308c0f0e10215ae958f0111d3efbf011fdcc6c70e9dbf9cf342e9ec980c57fff7090e8080df025ffef73ffff3019ffec50d80829c0c21feff037e8087095ffd87070fbab7a725c7ee01dbf2bb0243a385970797c73b9ad4bc36c2ace121bc9b820fbc8bd15087d9b20d9a86f9d2011dd9858f0301fdfc870adee395fa01bbc28e3b931dcd9d980fb5d592022efff710919902a8c79ec20401fde59729baf1e10ce1f1b5cb20b5f78d02b4c1cbc0599eb4fd1fa3d8f3968e
def q101 : List Nat := eval% seedRows 128 0 v101 []
def v102 : Nat := 0x11b1a6812486fd02c49c4ecad7c311f9d70002a99997013df3d0ef2cec8bc311bde6cfc90bdd98eb002fbb86e7011e93cbd703f488a7b21298b492f314d590802fe3b79c72bb90a8038de2e1940793ba82da06faa5dd2080a1e806aacbc205fcc6d81a92a9931af2819a098d9cda28939e8511ffc48511c4c2fb1dc2fd03fecafacc50cc87880cafd8b7d30912a7aaa70412d8d4cf0301ddfef70111dd86bf0062f68f0296dde10ccaf8018ef78507fc8bbb0110c1facf1897b9219d899b12e88ff373f9990337aaa3cf0282ffe5a84782bec50eb4dde9b10202b080bf07feec930101ed92b70514afdacf04b481c56e8ff10cc99cfe033785df0601d7c38f02c481930c82c9890717ffbf26878dea0804deece8af07a0ebf9da29d9cfd90527a896d702afe18ed330c931d5b3fe022c9a9a8f0bdd9cc80025f6c89f24b8a9f80ddf85feeb0407c2d6edaf0128f70bcbe8c40ae487b001b1858c01b3bcd90ba5c780199fa8fb098dfce90510bac484a72496b8da39b1aa24c4dbb9026bb69701bcbfc001954781f30216d5cf2af6a302099af8af18b587e801b8fdd912d7c39303a79fb00efae8cb02faf993019ee9d28e01c3faeab30e80aadc830394deb817e6ffe650a6830002a5d72483a98b07c0fae91efefaea03b4acc104cd87fa0309d2dad70ca5acc3e403fac6ed01ccd990d501aa8198aa10aaed07f0801ac7c3c403d5a0f9e0018ff802b686a90031999cdf0202cbd397cf53e2bc09c4b31ea4f1e90ffde5fb1097b501f397bd3081dd020281b4a7239996aa8099
def q102 : List Nat := eval% seedRows 128 0 v102 []
def v103 : Nat := 0x3bcd4a1c10fd19ab6b071febcc9178e858c0333f5cf3da7f2d90214bfc0948f0201af0dd2b70502e1a6cf1fb2b90027f9d88724d6bb17a8d168d58b3ffefe13a0ad8c0610c087050f83ff03fbf802938c961ed4822989b18513e6f59cb82beea289925c8fc3041fa3ee971ea784f10130aef7043cd487169690937cebf201db89b10fa4d5d919d6ccfb1585ac8613f4cb0914bbad870da4d712bbdb8b018f90cf13adb0a8860004aad1af2585d8c81393828917ead9b202d3f9ad27fe9fdda218c4c975afd2be7da8d1aa0eedc1ec118e98bfd830cc0002ccf297192382e88b55f5a202b5c39108f8da1c1593ced01b92f18203e4b298088493bb01abd0b815a1a18364bcfe0ba89b8015dda3981ab2f90ffd8d02999de940f7a71ae0bbf30cb2a982000bd3b72095901486fb27efafe15386f0832ea7d7020c82bf0111f8a7c1cf01cdc9b03a85bfb806f397d861b9cab017a7a1a134a2dea824b2f2ac02dfe997d021c28d95924eb2c08203a082fecb0208a2adff13ef8184fa0abec14df8bfd30787c98ae6448dc4a10574f78f01cdec8c25d690f00433ff0be38c8606c0a7fc0ae3eb0acba2db9502acde9265b9b3a103b4ca90fa038e9995aa42c0b3984bd7f2a827d08a0697ebfe0021a5a79733c88b0818c9a9f704d2b5bb02bdf3bdc60318cb90ff0696aba90db3e8b7852bbaabca0131bf9bd716f59d8a0db8a09a8001eee1e025b5cbe00195dbcb9101e2ba96ac4893da33fdcec502a4e2f3032690d29df58f
def q103 : List Nat := eval% seedRows 128 0 v103 []
def v104 : Nat := 0x10b8cef07fffb83038eb9a703268690c73fbbc6318d8017bcadf906b3ca8d01f39ac59304d7ec002dfacb970343cfff2dcb8115b9f8fc0e81e4e48916e39a8135f9e9c857d1eaab02c296bad914e1b4e807a9a20ee3be930ecea08228faf38170b0f308b5f6d53f86cb1c9cb8bd0189c3ded10041ff97a710c7efd8e4012dc3ff870003cf84858f01b0c9db0817d9bebf019eb5803590c20dfb8017d6cd89010fcc9f870801fbddcf2b84f202a3cedb0505acfbd726f4a9f906178e84df0166b7d0df11d394b58a038295aa03f8fded9903038bd7972bebf9fb17a0ca01e8d7b911beafa12bd48cdb0203d5f5f9ff018bbe8801f807de8832f7f2479d02379fff248092053cbcbdff62fdf807e2bfb85ffde278808006c281ee11a1f5fd02fd8c802ae3c38a08caf98251c2ab0409bffbdf039b98e12187c2a408bfa5fb0ff3a6d902a59989ae1dd4bacc017d8cc701919ed9f90197d1f90312aac7f78f1da2826eb780ac05018ba8888f01e790de9a0cedfccba203a59e83f953fdfec201d7f0d0ca23ee9d01b59dc11083fd9bd80a5debe1c702c6e2f9ac48a59cdb0001c1cf87023e9dcf3cdcaea62bffc834e5f4001ebbc48702eefbe10b8187ec30869cde01dbd982801080a293c05aafed8803e99fb68102b2c7ce9159c2b3028eb3991de2b7d101a291c3c10002c4fbfbc701a1e9c58a11a2b084f82bf7eef062f6cb0301d284febf029694f93ed78301b9d3edeb24c9b7d0c20021e7c0cf0416ff8db68f41e9ae3cafd4ac04f5b8c9fb3bf5f314d5b980a42ba8d3b6a4cd
def q104 : List Nat := eval% seedRows 128 0 v104 []
def v105 : Nat := 0x61a9b18016f2fdfa02b7d9ed1dc8a59517aeaffec50287f9ea01c8def9c1000399df08d5a28011b9a9018ae3c1012da194f729adcad801d0c6e9941494821cbfab15b6d3f7b333a18ba019a6bcb835ebb6e332eeed060dd9df14d5af9e0203a8ffb7428990c620cdb19406019ad78f0281e89a0baea50203ff1ffc8103fec3c38412c2ed019ac08501fffcdc3ed7bb031dcfdb8f050c85f1f4bf01c683d78802f891a6d054f4a606bb86910101f59084a735b7f49d0390e4e6159fbebf89039781f7b118f7b18805f4c79aaa0882b50cd2d51dffff8b75e6b20982949d29d0c6c615d3e5f89130e5cedb06bff2cd2fabaa9004ce95f02fa9d1cd16ed80e046d5e79103afd3f80361a9fc873aca83a30239bd819f32f494d5169ea0cb9a099afab05fd8a6b002b5e39b048fa5fef012d988fe37b0d38531e0a11bdfe1eb045f8f019084d3061c9bd714d7c4ad09e6a1d5ad0030c795df01c6c58617f2a0c6004ea597042ff7b7c731d9d90102f8c4970489a8be070cf5ccf7060b9683972881c1d30017af8af7069beed229e0c8a30716e4ccf88f2aced4b10691cfd22cdda4e86aaaf5a85fb818ad9a89499db2f19112fad9c903a69fec02608fb7af021082deb704059a99af1aa5bad201baabf207f5b4eb0006c2c2ff528acbc9088bb389a004018ffdaf05088fdf0101e7f087010f6bfc2cff99860101fff9ff05018ffedf028ffc8b0dedbe8012c0a405c085eb02abf8fe04f489ab092080ffff10bddf8a01bffafd0681a685040cfacba5976adaa5a02fe2a5b4eba8
def q105 : List Nat := eval% seedRows 128 0 v105 []
def v106 : Nat := 0x7d2f18d17e18e8533b4e31cc8c4fa01e792888a3bf0c089060480edbf58f3caa401ecdfef8213a18902b0e7f58815c7cadf980180f9858258a482fd22d0fc9914859382b305fd9ad8fb20fae8eae86d88e8e21b9ba081fa1dc7d08b7c9f8011bc8ede06c3f0cc0501f7decf005c94b702e89bfb20c3edec17ffcde00071b5ff0af8c9d412b8e3da0192ddcc8003bafa91063b93cc8f0166a488af1ff49cb105e2d8acad14c890cba872eaa3c43dc0b9cb68a0a3e90432ef5ef613cfdacd011583cf04e4b999f20fed90bd9103a1edfd9501d2d1b6b551eb96a001aab1e9aa1b999db18122b5caebc11efdbea1e104d6ecb3f134f6cf016df71fe2d8bcbd018ceb09d6f052868f05e49cad041eace1ef0229deaaef77ec5fa195c214fea8e017bdaff8a201e6e9c7a201a88290894ee9a097b936e3bdda020bc1c6f707daf6ee04b895e2a8038fa2aad205c1b6c9024385f2ef45fabf9112c084e8db1184e5ba56bde324dae925c389e910f2b9d901e5c3e212adc2199ddbe2099cd9e30baaa2e21ba1eccb12beb2b101cae8bef41985bb0201a584df000185aaa70102d997bcc713ad8bef8901b7d2b3d131dad1ea13bda8a2880edcfac80126f5feef0001fc96b70498b0d49816a936d982e512f0c1f136a0bd49deb301b3908c32b9c33385e0f0038fa5f015f1a4ccce01049caec9cf0bd3edf308ffa535e38f8c0abbcc899815c2dce1807beab59117cf81d9dc14d991b2f045dfdfc83dcfeeb802ccfab3b24b8ef6ba5ec4e7820bc2e2e7b67982e022f5a834aff9c5e09b
def q106 : List Nat := eval% seedRows 128 0 v106 []
def v107 : Nat := 0xe81f151bd9eea6dc0a2880503b4b98f0ec5ac3bb28ea027f8c8e3061c95998f0193aeec882893fff22089f5a2a3032be1ae970102d701a6dc25e3b3f205919dfbf632aef3013b8d8dde8758c4c0058f87f28a268df4c50186f6911e8581c425f1bcb02b8afa8801b5b1808a3dfeeab01faaabd68001f1cd8ab20bc8c3c92cc0848827cd86988839caaacba542ddfaeb1ddfabf6051feae98cbf1cd5eec12183e9d248f6a9d821d9a48144f69f9ff338cdab03fc01c1bdab0002df0addaa40f6b6811e9fac860222fdcf0422bcb98743b789219aa4d807b5928116aa92ab3f82be820002a2e887409b85fc1cbf99a01dc0c280d802d201fffbf9019ffdc11ea082880a028f01dd978d073ffcf7033fff970101f70a11f9ef014e809f011ca4858705dde49f077bc2bf61f207f9003f92af01c0bad20170c9b7f701fc8ed28a0402e48f041cafa59ff70801bebc8f0603ff033ec0fc8f04dbace31abc8f0b03bcbc87218af71fdff88b15a0fdabf13bd0ded91fd3b8fb3e949efb0493ebc6cb55c0f489033f86cf06bef48330bc8137caf09b001ea8b08f023f858caf1dd1e7c7d15dccdbca05afe2b1cc5d82f8d96389a6a9011feaf3ff1ecedbd95bb297c30194f9daa803afb9cebc17dfc9c4911499870502888087080180a70403e70576fc870d39fff70236fc97000b83f7040883bf8f0132bec2870101c3fb873c808203b5fde225cdcd43f29f01198c86af0481860177fc8f018ffcd40424e4f2a71f848601aa89f5013da0fb8f0401a6aaa707fe878c0311a1d8ff3dfcc5be81da
def q107 : List Nat := eval% seedRows 128 0 v107 []
def v108 : Nat := 0x2a89eb7e90202cca8cf0104aeb3c4bf02dcd0d1028ad89fd2080283f7014ebecedf19abb69801e3d4a70615f38e9723d882de902397caba4e96fda80585869b2cb4acd51688c28407afcfad8853d1ca0893c3f7e91db4dd97f316b49c9207b3e9cd8458c192820ea3a790c86cb9b7902fa6fcad329d80f4010be2a5970efce6d901969d9ab201969f890122c6e6a897040193fbb70024b680870e83bb0054948eef4fb69cd1029cb88bcc50a7ecdc01dbfecd49f5deed018fcadd81018ea2bbf9049bcfb39118fda2a0fb0003b8c5970191dd13c1c50b9ffbdb070cdddab7000dd2cf27f4cdfb1cb7b9b40409dea0d7970fd9aee4e40cd5f1c001bad4810298cad4a103948adeea0101f9ff4b8bd19270c5e3d90ec9a114b8e2a201ec949c0cf2dfa03ad7c6d00e8f9e8b015596abdf21beafddce01c5d198e86eccd19206bbc090d616dacf8a76a8dca30701b8ac91af1fbeb0ead069978b81018094d1fb011fb0f5d701c2bc824691f5b901fef4c18903caaa80a31be8e590c107fefdf93ece99f90194c2db0404a09df704b0b6b301afc9a30c33e3dfbf1ccdab988202d49290d007efe978c0e29006e2c2d8da5ffbda0473c1b702f801fffbc01ffffec0468edd8b208184ba04f6a9909b01d2e1b302d4a6824093c6f304b3b1d115838fe10393d8bb7bcce906c6aec10042c8f09f12d3bcab46c4deb63bcbe1d80701d38d870302f3d09f1ccab2de48b7c9c901cfa49922b1d6a33efad68b1198cc9de90bd0efbcd001d1d2890188af80cc0204afc69f4285d49201d1cf8a0122849caf02c396a1019ffff133efdb0045eea4a29aaf
def q108 : List Nat := eval% seedRows 128 0 v108 []
def v109 : Nat := 0xd978b018fe2a7cb010f928730aad9000bddff87739791c33cede1fe5def83e002c583030bdc888f002c80bff18703c2e1c9e301f3bcebeb0ed5a1cb5988d6d406d9c1c30008dafe84c723dc9acfa0018798fce9002fcaecff02b5b6b3ee03aab0fa8829818ed01fceb4d98928a791e0fb1da2b0a82680f09a43cff89a2791d8ceb105b2f6d9eb01a0e1f6c65282e2c43bfafdc0f020b18e81ee0255a4d1af01abfad627fe88890902abf7ff0385a0840216ebc70421aeeb998f02d5abd29805f6a18db003c9f3d506018483ff0301a6cfff0902fffdb70101a9af16d6c154e7a8e30924d68a8f018afbe61fd0a90258acf753e7848c03bdf19026d5bcf326a6bd82c158dd9dcec9010b8caf42cee2d507fdb1e106cdb4d10ba9df2ae7aeb3029bf09e3bfd99a814f694803aecdee904059a9eb70243abd5c7088c02ded3dbd824a582a4a50181c9c4907a98c0cb22f5b5b10387a8c9dc4483b0d8a80207c9b1b3b70aa1c2b02ac3ea9001e9bdddae01f2f5f6508bcfae23e4818aa351b6a5c672a78cd406bbb6b947fef0059f97b17bb6c5e047aed190018eb198cc50dbeae823ebcda5a02297afa97b87e6a402b798c11aaaa4a001ebedb5b942dcded052a4d3e2060eefb5df4ed9b89dd603cde89bc822f1e495e202b5ebe9f202aa8ad0b80cc6dbd3d501fac0b6b103cfd4a807fd939d5af6b2c467f4bc9911ead2c5c105acffa9049bbfe2c3040de6edbac70203f099f71fea85f229f0a5ba6d9af0dd17d89267abe48b25d783d805a9cd89f83399e2ab1ae3c5bae00192fad8ab049ec4b90ee6914ce6bcbfd189
def q109 : List Nat := eval% seedRows 128 0 v109 []
def v110 : Nat := 0x462cff6ef01f7e6a02dd5d48a37c086019581a17cbef5011eecbea70201abff42a8dd0043e4b49706c485b0080fd0a702b5ad9a03cfe7ca1fdff8883cdbcf996287aac00193d5ee85c152878af620ceba9930a3c1992df5e8ba0187eae4ce01bef78ef50ef5b09df80278ffff0803c0a08f0117e08f01c7ffde033fffff58c080b50365fcef02fa80810180818004dff5ca15e18dcb070680aeff0e9ec99d0da681dd7a809540fdfc8321ffb7f90ac3d18618fd87848b0cf2a5d914ec9ac7a210858d882eaaff014e94e9ff20eb88985dbfc6802b958cf00484f6b0f801f395e2911a8785abb801edbcf6c15f95fa8204aec0a1920180ed83e101bdeee70001bd80f703f2e9d12efb8f986aa6e2d157fedcab14a2e1890324a8a4ff0282a1b0e13dfffe8904d78ce82185a7eef00003b488af0158edf99f04d5fcba2b87fddb0197c0e704d3f2e406f2e0e4f0005891acc70827ecf0af0001bbdf0318f7a70257e6dd8701fbdbaad9018c98bfe92a92ae84c90205eec6c7589dcd9003ffe0bd01a8bbf3d106fda6d9aa02a692f665ed9d018ffc01acbff6090a80af0277ffdf5ef1f9eb189087a101fbfb920a53bbd730c0a21ed3fdc802a9fbb42184ecf637baeaa1099a8729beaef90becba9d01f0c0dc4de4cc9c003bc1b7f703a4949d8901e6c5b9f901eabaa959cae3e10181f3d2e10324b3eeccaf02c2f7faea0296e484a104978ec38310aa8dba18a3f69ebd5de1c79816f1f006cdc5bba804f891f5e21fe4fbaeb202abefb81d868f885df3dbfb0196dc998804b8aff38c5afae19491fb
def q110 : List Nat := eval% seedRows 128 0 v110 []
def v111 : Nat := 0x1d591a19ee03fe1d684030d87c79f48ec8510d6850198ccfbc30ddae6a9ae019adcf681269da5e7c2248bfcc94880a50288deba71edcda101a3b7cfc303a7fe84cc032e91be92a70489e6c20baf88e928bfcf86a936b5ed021d9a8ccf4c8beab403d6dd879904dbc9bb9629908901cdae9e6c88ba8e27f0dfa901dab9d101950402ecbfd768ebcdbb34e5f05cc2c8d23adc9f8d02ae9681b10127c5f88a970995e2f68801b6c385fc02a885b50abcd4fdad019bc98d09a5ae27bbd7f87de79491159697109281d65bacc2e801cba8f1439d8ea608cfa7b4982bdceadac42bc6fd02ea96de01a69cebd12cd8b2c7d8338d8f8f883be4a3e117ffd89fd60299fab804abdea9659cf8b3019be9318c94a905c3b7a1000d82bfb74e81dfa304ee858d3797a101a296fd8b1a9cd5a3b004a5fecc01d793c1b410e1cc9ce4036897fcdf0489f5f0038680800391f3edba01038bdfff0130bcd48701be91832f9fdb8520d0ed08018b99c0c714c2c02e8ea6ad890103ff058595e3029b8196c10602c2d5fff707e2aa93d30425c5c49f1ce6ad988903f79acbc90e9ff3ba0202ded9abdf1ea08301018bc898c76c99e08c29e7cac2a007c0e8deca0be487c5f250a3e3f828b3952bf892d2c9679da5e565b585ed06bfb88c045f8284df01ff80812ffdd6880188c1a5990003acdf8761dffd0601d382e18706dbc71ecb82619bb8f80209899597ef24d3eae3f40129cec5a72bb186ca01bbc69cad0abae4c36d83a5ba01d1d3f2c906f5f6ab83019ba5e4e83bdfa314a6a2a8850202aa90ff015ff098df0130aef70201cea197012aa6a72789d2a85ed2fded0905fcd6e71eb99a3ffbf1ea2e95c9829a62d4c7fff888
def q111 : List Nat := eval% seedRows 128 0 v111 []
def v112 : Nat := 0x53fa3edbf0103f59393bf38f9e4cde902c9e2b3d10745bdec8f2bbca5b6f13c86dd807bbeb88503f7e9e108a1f7a3d00207dbd4877a9bb0b80017bf7583f32befc6bb090dfd9fe7016f94b4bf0102fbeb9733c1dedec603d0acfd030999cfbfdf02d101a6d902e4dca5c3018cf4e10af09baf9842c2b0b0018180b38812ecd8da2693abee45bb9b8813e481a04aaaef0002e0c0f3ef06ccff95b17e8cf7ec002fc2878ed703019cb8a70303e7bfef067bfff701779df88701a8809e01c1fc8204ebffce02358c83ef018ffcd551faea8c0170ad918701cc858d017fffff12ecc104e9d3fc0ebeb1063298b8970148e7d9f70584ff8ded00058bcdccbf30f4abd1f530eff9f545b6a3e807f7e0a02cfdf996eb06df969c980bdbb2e60002d09ea3ef018680dcc23bd9a382c951fc8ae204abb595a80301a78ee4b70dc5c8f436b7b9be953c8cc5f911d6eb789efd02fb83ec07fc9e822490bde201789e9f04ebd5e563068bc7b33bb7a2ba0397d1dda375aefcfe03dff9ea019d9ac3b305dab4f101a8ba86c007e49a97ad43b292f82d8bd0e48808f4e724fc93c90021a5dbe775b59cb901d597a1f219fc8aaa4dfbf1db29a1efd111bc84f901509cef0001abb5e3970007a091e5f73d9abe951e91e925e292baa201cfb69c3fcafea18b40fdba8ce05e8cd6e02682bbb81efecb068fa79901ab9cece972fd85e5538da7a80202c5d6fcff000cd9c1870aa4c7b9c1019df2a82b9deed2b501f6ced3d202d0e7b59008c0dbd6cc72a5a0c13ceeabfbad0eecfeb801b283b8b601248490bf03d3dd0bdaaca5019082f1da78b3b10403ef02f4cde766cc970572a9a1d7988f
def q112 : List Nat := eval% seedRows 128 0 v112 []
def v113 : Nat := 0x7c8b3c60c0695cfc701cae6ea880011dee1b6df1ea9eceacc0001a4c0ffbf20cd9d01cf95bb8c098eb99a9501c6f0a5801592b1a902d7bae9b6519ebaf143f28ace9101d2a5c013f7f0a5947d06f4948541e6c5e48d02a6bbc9a10efc83910194d5a6ba0108cac5ff051fffff0be7e90341c6e4bf02bccca20197cec945b0c0d8044984de9f42cbd59be020b6b5a10504e6f29704a6d39106f0bbd8049fd9bb2bd2c80189d4c58b01b1fda0018fa783ba02bfdca4a54b9da8e982001e80870bfce68c900299dbb302e698c8000299cfef01f5b2e57fd9c78009d2caa91c83ca29a5a7f806a7acd50075ddff028ce4f803e7c5c007fbcbe801bdc1ef003ee9a1e76bead9e117beb7b901f5cc96a80348a0f4e7028b81da03c0909993002396ce9cff17df9382c001c6fbf3c102fed489010297b9b70361fffcff27d182b002d197c7a807fac99906018bd6cdaf0004d2cf04a8d593033ffeff40fbfc8903fff42fd3b2d30157c897d70102e3f28f3fb4a2d4990381cd8bae599cf7832ad6a60cc5bb978001cdf7c88a73f8d3a7bc02f597c209f6cd8dab02838ea6a8728edae002e29bb9f43cc9b2912dd786c85cbb90a839fcc1fba903f4c0ed982ae8ddf067f7fed472f092e801f199cff2018686cf9a42b2a0bac00ad69d010bb8e2eabf7394d3eafd630186e189f903e4c691b901c8ebcf98fd0181ecec8601aad0813ba3ffc503dbb2b50137aea70006a0ddb701bbdcd101a295c49815c293fc04fdf2807ec5b6810180b8f78b0382cdc38134ebbe87c403ccb8dace02eacffa0495a9f10ec0829c022dbffbff0b0180848f0c0481efff017ffdeffca08f
def q113 : List Nat := eval% seedRows 128 0 v113 []
def v114 : Nat := 0x296a2dffe070fbf9f0142a081ef03019fccdb8704ddfda5a856abd20197ade9e38820e9b60bd8e68911b884f62988a2950eece9a3054b93f797038bcdafa10201a099b88f4f94f00347c7b0e69f0b0ab8c7f7019c979ca050fc87d205019b83e8f738d781fe16dcb5070ebcab9f0501a4dcacbf01a78afec37ef6fca01dc1d1904a9ad7c900368cefcf01c6edf5d10101a1b6edcf0146daf8c98701f093c1f1428d8bc10001dbd8b48767b18af048c7a4a80188ee949009f5eed01782dec230aeea9b0b8ed49a019ed8d2cdb202b3d282ae48d7bafc07a9e4faf940f3cba680018c999db003a6e48da10195fcdaf10cc49ab204a190a1f21188bfce1ea6fda0a8019983eba502caf0b5a137a0a18ec833ade0e11088abc2e001b4df92dd0786c617f3c0a663dbc0c203ccc7e9019dc184a0010be0a3efdf07bef4d301de8da3a90b33f5e2f4ef0002e68691af48fff6019eb3bea843f49ae3a00182a0b901e8ae0501fce08701049fb0f0c70d8ce74a83eff90183ea92c86be4db0126e5bdf7013db5db879701e5c5e9dc06f08dfb8101a9a7abb801aaddcb00019bea9d9f61a7b0907997bf74bca2cc0806d6cd8767c0c48e11d28b85940002d0a1e72e89db48bcd1e9c605c0e8f202fbf089b828f3fb96e8000291ebbf05d0f6800190c8beb11bd6fab12b92f1bc2af0b50360b7ac8f0164bce9df02fecc8219d58ee80314a2b0df01a0a6fe8c64e8f48044a4a9fa8907afeb06099ff6e704018bf482af004ed0de8f2ca8aee901ccfc91a914dcff8201c4baacfa0aae8ddd02f1fce78008afd2a8f904ddddc69a34c3bd97dc001ef6a5e7020787eea710bffdfa4fa29be51ddaa90b91f89e2eeff2f4010192e8f98f89ff
def q114 : List Nat := eval% seedRows 128 0 v114 []
def v115 : Nat := 0x4bffff946d5d2d30802bffaef09efefc42fd091e31f8bfee21ef489ca0504bff0d705f5e5de01b785a0b6011cc588ff003ffebfff35d3f3c19325cc8e8af804bbb88a018c06f61fd88a1eadcf830101a1b38f870184fdd69c01b4bfa8f1048dfdaba801f489dfd80514a29dff0005ebddd68f0ca7d8e443c7a8f59c41a9e2e80296d3d39001fc978999019d99d58413ca84a804ddabeb987bc3e2c140d0c7cc980404b3ffd705aef8920501b3d983ff0ec0e4848e0b0bddffff14fec60101aff380ff0bb7e9900044a2eeff0694fb83050e93a7df1495bf0401ffda80e70602adb3848f6c93889102f995dcd953c88587f901fdfff09111d5ef92d039ddf4b91ba885a002eff7b028b485021aac9abf0751c4f3af4aa8f7f139c8aafa2a8deae309b3f4901cbbf993048a85c8019be2e1a018ace5fc1fe8be8841b2f7880a92a7f4c303b7ae9886010982d987024ab0be9bd702ded79d950dd4deeeb435dbdb01cbfe84b02fec808a0145c0cfb3b7419f84e6b040affaba01c5b3f4c240848fe40001e697dbc70307aeedf5bf01b5de988802b7dcc1e101fd92d4ab02addfaa8965fdc28cd15588ae9dcc6bb1f9a10a95e6fe03d0cbf59825a98b078dbbb6910443bdb28ac701ca99e4b85194c6a1ab05b48d8cc30059dac7b2975ee0f199138dfef9f80e9dd1fd9c0283da55e98dabeb428bcfd2890a5da7e70b03a19c9753f9fc8cae0217ffef0201f080870103f7fbf701a6d4aeb901aaa5d451ffb1b10601d79edf2ad08b08b58ffb019fc5d48207d58e894b888dead601b3cbe8cdae02c1e685010182afbd9f05c8c2ea0191f39f01dd94d3d601b6ffe99001a18daed20339f684cf068ce891b001a6b7e7fffdaa
def q115 : List Nat := eval% seedRows 128 0 v115 []
def v116 : Nat := 0x64bcb2c38305e29c46e6b7bb74f9c4805dedda8a039ee78cd011e4cef5e83290d98003ae84b22d9ca163d2f6d40303da86ddff0fe396d4fb56f5dcc6a91d8bdf0869b1f89702a5a7c8f501b5a4eca9ec000cddb1c69f01899de88817bd029ed9b2a908c7cbbcb02598cbc3800dbfd7d401cac5c1f0033ffdd703c2ea87f402fc88c69832ebc3aed924f8a49d880209dff89700039fff9f0ce5ef01bfe280b206edf69875d0e706b692ddcc005af5b0af6ef7baf860fcc0fe0201aee1cb8f0402ac9ba1875dfabd9f8902bbb8c9074086afff15fd84ba0001caff80cf4798b9a30182c382ed3bc4860602dd849f037ffc8708f5c0e113c88b01c3b0ab931be8d1089fdac40fbbfdbdaa4286d1a79d05d9d0f8f00021c9af03029787fed73ed3fc56e3b3c0e80a9afed2d303a0f8bba8019292deb5159498d8fd02d0efd0a957e4bceead03ad80dbc00301c3818fef01d09a808c01a383b48903de93f90701dcb0cc8f04d5caccd110c6929ff049f0f5eed004d6e68b030899a5bf0337cee2cf13b4dae0089baad003d096d10001cabcc4cf7ba6f1b150fddec101c8a8a9c90013ccd4a0ef26a3dcc8ab09a0a79601bab6ecc801c5c5ae04d4cfe85ef4bef60301e0d6bfff4097ed801fe88780040193a9cc8f036aa0db9f2298c2a84185f1b807a293b088069dd3a7e04eb784e69801bba6f2bc03f7ceab3b86e1c90005adc09f5b9bb9c402badcfd0501c0b9978f0eb1adde05dcd2ab0c909ce619e4e10502aa9497b5df1f9f8683019b98d2e005dbc9a00197db92fe5b92c6ec060ae2fa84e717d5e3c8a802038e818717b5c30503b1fef70105c380972d809d00069fef0004a9dfb701b0e080d301cdf9e501bffcf9e48cb8
def q116 : List Nat := eval% seedRows 128 0 v116 []
def v117 : Nat := 0x2c7a99dc70304b0f08097050687e3ffaf02819780c96dfe92a0a10d05ffffa702708081bf0ac999b371b6e6980703fff7df037fffff7ffc830184f9d70610bfea8f77c3f1fe2df5ab03c3c7889655c3ace902cfa09b000a96db92d767b3aeb7c1098a9794ea0603fbf09702568bebadc701f9d6bcac03e9b4e68912b5b0c0fd0fcba68b05d1f6a6d575c989ae8a000281e5fe9f16b3d7a79a06ffe186e802e2fcdf0008bbe9869f016cbc8cce870508a08087010fbffeff041e8087020c81c08701e2f4a8e408abf8a86d8487920183dcd8f60004efafff01ffd7ddf903a08e830509f7c3ef12a086c3017dafe38704f098e055ccce8407d8dab9e430a996a166bcdc89019982a1f26c81b3ce911e99ab9d4da0bce049fbc303b7f3e8e8030bc9dbebe70f83ab01d5a793fba200108795c4f76cdeeb86b005d1c08611d2affd01c09bf7a22ffff9e86fe6e4f11199818b0697c4fa890003eb8def06859fb9a50182d98beb0fbfffcee003f7818dec56aaabe0e108f3a3e601a3f796e0068bd4cebc02a8f8e293022defc4bf58d088d8128efaf1a0006a8cf7b70243aca4f1ff06b89293b002e593919066edd9919016b1dd99fe018398efe3d002ef83bfac04f9a9acb202f3d7e29066a5d9bd80079dc1f6e201a68cc8c00195f1bdb4a802b7ba8fbd7cddf8f05ee4d194d0079b91d2b802c2aab0eda004d3019eafe58b3cde90c808cab10114e7e7df6ccc96f515bdf4d81da2f3ff8d02aee1c7994cbca5b6f35184a3bb01abd2a5d023ee8b9108ee87dd019e8a8901b1e9a9b20487aacc1086b9dad10153feead6df5197ada989004be0899f11f5b7d5c231eb89000ac680b702a7f8f5c50fd8cfe201c1f4cd9504d0e2da01b1b0e3a801d98084e59188
def q117 : List Nat := eval% seedRows 128 0 v117 []
def v118 : Nat := 0x64cbfef0021097ede702099fec8f02eba7e4ec15e8a3a002e4e6a28808bbcde4e30bb38ec7d807f9e182ad02aeb2c5fc6e92ba8be811ddd5f86dd2cd0d82878001bfffee01fba0a79b20ffbbfd0284c4b20286e9d104b8b0a00bdc98c853fec98221da83f91584f4a80463e5bab5e75dd1bb1d86c2f0a10299cbaae80173cc9bff018bc3afb9aa19dca6f602abdced911dc2f7d0ad01888be1bad803099eed9729d08103a4d8f08101a8babf8801ff83f909e3fcf60299fda4b60dffc09213a39ac30203dda38f020e97e99f62a4f8d20184da8384012e87c3c730bfe6020186a8f4f1ef0004c19aaf0592c4d801b7b587001ef986a701f68f82891ddf80e4038488c00fbbb3db67aec5a6be19959e85d81d86d5b2c802f587f888159dd7bb8102eaff8ae00cba92b550d4bb0395eef90040b2eb9702c1d8f10001dfbbc0ff70cfe1c32cf985fa01bcc080935cfcd5b901aad9aac905f88df99112f4b0f177dbbbe7c102a0ddedc0020184d0f4870797b9a201c7c7a3e34bc39dbb46bca601cafceef203d4ebe7c80156889f0203e70103ea83d76ec5ac029adce8e101ddf8c2a306c1e7d11bbdf6b401f7b688c90002afba8db70222d9d78f000293e89e9f7c8df4cfd204c9f5ccd80255b0bf10d3e3ba0591f680ed0290decac801fe848bbac012adb6c79103f5d8d7a808a5fbfea851e5e2fa01ca8fd28972b1f3d4810cdce8c809d0b1a7f05ce684c808a4f5c6a201819eb7fffc010281e0a0e1870183c1dfe9040180e4d3ef78c3ab86aa07dcacb2c20595c4aa910293eae3e9d505b200028481fad712e7dd8a67ebbfcd02a8d5fb098fe0800281f9dfd8d89e
def q118 : List Nat := eval% seedRows 128 0 v118 []
def v119 : Nat := 0x1a1a086d917aedce384068685ac8200019e80fb95cf03078988aeef02a2dac3a1ca0105eae7908f12949088041984ceb3e72293d1a50704cadf0981c003e3e5bbe3000c8cd78702e28ae504eaf1e29d01c0fcf7db01a78af2dbf90e94dbe7e102f5fca4800cdd89b38952caaf02f3e5e4db17ed828222ffc2c0b810f98dc10190d08088f973b989e301a9fdf2c20c8fe8ed01bb899de009d780e9c9010d9cafceef05e1cbeb0291d887af891b9495e9b301a9cd81d4b505ebd2e3a52bd6d89afa12d4f89002cb85bfa4d0019d9fecb40701a8808affff0203e8b5c48f0302e69fbe8f03fda6c0bfa10430b087029a9eefb301cad28ba10b8adf8623e2f5b603fecda2d01addfbba7d96cdce019fe1848535f1e5e80ad2b6eebc01999dc0f9bb02a18f90c29a1acded9d9211b9fde080018af089afb014b8e3b30583d1b1ba02e4c983b01ff4a301b1afc9850186fcf3ec01e18ab303a4eeca11c3c6da01a7fbebeb0184baf4900a9aa0aa019a80b2e26381d90193dac5879401b280f3a20394d3fd0502aca5ddef31b9e29905e9be84c829eaded41bdbffc902eec6ced303b8a4bdcd01adb88d9010e4f1959503ed9fd6e801a6e882da028ed5ef82e915a49bb6f10196b8afdcee10ced591b001d18bd8c001c7e8d3f03cf1ba8aae10ecc0a14ddab2f3f50aaf9bd6e00484b0aea839d6e8f1b804a2eefaca01c7a6c1c95eec8a10ab8d92fe09a5948ae8006bdf91f29f07f9a3029cb1cb8001869ba7f002b2f591e033d4d50001a7e8d29f21a4ccbd1397e4ba778efca3f111bfffb7ee0eb398d002a5a6d498068cc3ddbc0bf4c6de039fdfcc853ed7c5ec018c93a88fab03df81d2880002d9d7f9c701a3dbeb880102abaca7ff1be5b8f7fb0a8aa4db01f3e1f5ebb20199d391c367b8890202aa9ed4d7858f
def q119 : List Nat := eval% seedRows 128 0 v119 []
def v120 : Nat := 0x75a8a5b507db8228e99be5dd01c48b93cd00058eaf93970313d3faf703beb4c133bcbca201d1f696e2c804b7f2e1c822e491f19001a8ec89b2a4029ad78f8b9001aed81affafa204d4d8d4c0058786db9d5f9abd9bea56f8e2d68c0167ffcf0808f7feb702ffc081d203b9f29e0ce680820cd3ffcdb5398acea11cb0f6cf0a029fe18f119489fe10dde301e4d4e2c601b4d6b0bc0205bf8e9701c798adcc07aad3f4e501bbeea2b28a51a6cf018098cfcc40d3fdda03909f92b0010390ddc0d70390eedfa90dae808301aec0b5f7c207d9d88bba039eb3a8f1019fa4a0d3e812b28722d1fc91dc2fbbbaf2d20402b1c1d68f1186d801afe3ba80ab0387b5e3ea03c2eaf382000383ed819f039fb7eff802cddcf78004c7e3cb9301fd9ff581010392d3cd8701b9baedd9b004f2a1c0e00195ff87e80acffab9a91fffe2f7e14cdae180de04bfcc8fc318a6babc0204a7a2a0cf40e9c6bb01c0e9eda96cd4d18453a8a38602bfbaee8900079b8cf701edebff01b8a4e7ffbc038ba5c5ab6e8f8ec003dcbfdc94649ea5ea04d4a8daa9f63e86878001b1f98d9a779485d118e7ecd048ddb2ced80002fce4fdff05bef7f610bff9ba0071fff6cf043b9c85bf50caf30312cfc89702ac8cbec10183bdf4f837c297847ff984926bb4dafdc6719583d00204bda1ff4a9f98a4e91ed1b28e1ef280830002c1fe89ff7585fc8a04fbec9105b3b7a2f52392e905fbf50ae1ceb1930be7fad7ed018cdbc8b7fb12b6ecaa0006c584c7f7018cd0fbfc920102faf7f7ff001d8188888f0617bf0008e6c0870202ef9ba7c70bdc8083020b9de9cf76f393c62dfd829e0116efbbb70bdbcb8ab001abba998080040385c4c6c723a0e3edc302b3a3e3e03ea9faf103feb399b03997908902f3ed9ffffffe
def q120 : List Nat := eval% seedRows 128 0 v120 []
def v121 : Nat := 0x5affedb001c81d1ef05e6f6b5c10cb0d903ffd198d3069ac4dfe406e0f7a60fd6e1a9a404a3dbbfca01dbfcaca0a00a0897feff036080870503e8ffe8e70126ffd39f0a01d7838eb705d3f5fd1affadcdbd01e4f0efcfd201afefbc93e0012af9d0a7bf01d1d0a1ea861cc2ca24e5c1bff85fffa230eaedfce206b5dce9d909b2e1068bafb4e50212bec3efd70301d980a9f4a702d09781010eb7fedf07dffe8c08fffef1089bff8000288fbaef038ff6c8a110bfdf80060fbdff870effe18d02898ec0f801e5c1cff90111b88bef0297a48306dfdea617a09e8503b6c0f0831a91d48005e5e7ad014ab2c9df020399c5e2ff0a97c2e802a482e8c10dd8969fe303ffffe1a80001e4aee6f5c70201a791ae9701c5b69dd0a802c1aefdf054bf9f06b0ecb1f003e88a90dc8315c681980289d7fdc90198a081a81f8df90627dff8c710e685b107fde08c0297fdc4fc0caf809cb00017cbb2af0002889bf9e703aaf3d19901cfe1b1bc0a93ebeec623cffee1f901ab83af92da03d5e0cdfb02b7e7fde00afee0f9f80136aea58730dca327fc98b88007c281affd75ce93d0c31a8cc8cba94b95db0fd7e2d53f86ca01f7cdc7e5ab3ff3a9c6e201c7a8e3ce8207c18681ba03b4f7c3b11c9787e077b90bdf9bbfc808cebac6c801ca84d799e80cabf1c49530c6a9b7fb01e1d78aa9000283859ad2bf08e6aa2eee99dd0001d1959990c702b1a68a820ac6d8aa9904f487a080e30280fffef00403bf80808702248080870004889e88ff30c4f3eeb1079b9effc8019cbdf8e18504d7c79da50712ae8f8c8703c5f7f49c12be9bc00d8ba9949475f589e7a901d59796f480001b9cd59f21d789a88202a8f296f004d8e593e90393c1c0c90897e68401cca6ab0064ed85d70da483fda806bb9b0101c5eac4898703aeddf9e8cad9
def q121 : List Nat := eval% seedRows 128 0 v121 []
def v122 : Nat := 0x6eabf4a101bfc78102abe1f2fea103eedfc8e201bcbe910126b29b87409398f02dda87049687c1c554cdaad02dd0ccadf01cdbc4aa1aebcf05ad96dab503cef2e493a91fc5a6ed0033d4bfcd9f04e6caf18b01d980b8e00201a3b192b7029fe5c795c20106b8b2ece701cba0abf504d3cff7e837d991a9ec0202bd98ddf8b701a8ecd2d29a4bd29b01bdd8a1c603a9bf91b911ec8b07dfffeed60da1d0e60296969e84b303099ffddf04afd1e5b529edcfb808fffef30aefbed28932fedfb3f11da9a5d88501c7fcc2999265b1b2b11acdaae1419bf9f802a496cfac0045e4e4877bb4cc805e8ba1a36ef4d94fccc935e6c401d39de6efce2ab9b8eab106b5c5a3c107aad0b9b201df95eec4bb18fc9dc12fe7b6dee2188a81fa06c9ebd89805cba597e80281ee9e9b41bba7bce412a9adc0fb01f4f4dc9b8b0304e1f3b1e704e38aa8a3030582b7e79f16d2afb9049adaf0a211f38ca944c2abc2fd01c88efea2d913a7bd8d76deb7043dc1fc8704cdafe8d803bff18c039ddffcd824d4c802b7eaa0a1f046dde709e7fefb3c80800102939be09f029af493f82fedf2b18801d3dadb89002f98bab704aaad958801f3a3b0a11ff3a0a9010793aae08701eec4b90432fdfff739ff9136ebf90001f5c8ff9f0abfffd4d906a397b88a01efc2eccdf8548bff010381dec1975deff9dd46c6dba50acade91a0010d8c809701fffec9001586b987018994fbf90598d8c0911186d8019ac1ac03f8d4e6f80d8bc08606b8d89d863df8e4a201fcebd6e2a0000ba9b3d9ef01abf6d09061b1d48201fedbcbd904838cf3fa27d9d4cc85028eabb08e010488d6edc7bf0992a4928100029797d9e702819ba7ebc9059be1959904f4cedba401ecb386f19b1393d0f6d303fab2fdeef80f87909deb02889cdae8ca0cf4f5c0cd048cc2e3a1a698
def q122 : List Nat := eval% seedRows 128 0 v122 []
def v123 : Nat := 0x30c4b7b18802c2ada4f1f171b8b99968bd85b60499c49a9d09c2fba89101e1e2a39809ab8598babb01fda0b0a501f79aa7d620dc8182f07183faa3f90687cfe3e60c809ca5050cafe69f07cff49d02fffdea01f98ce7c57ffeb08201cffb900187e3ef920201cf9691d2b711fc9cb28009fac3e90194bc86f1d91ab5bb9267caaafa04fdfa8a8e37c798e80138c8dd9f21aaaab08005e5b3958217f39ca9a2028398feafa01090b994c002a780d6d5c509bbfdc13fd4a281810686bbfdfc01ece68292030c8cd7870222f7c2bf0338bfe3bf0317ee9281af11d799c9d802c59390cfca309ab9a848d7dfac9108acc9b9c06b9ccac802ceeb8ad40cb5ead3dc388bd18bba06cf8ca002b5d6d9c8a414aaf480e32ac29eaac901f4e3b098f302a5e9edfdca3df99ff0810523968eff04e8d107c6c3ab01339efcc7078ce0e4c952a19bdd03a08493a306cdf9e5e26bfbdf0001bf9eafaf049785819803d6b90288aed5e217b8a7ebba05deffaca5a82e80be85d802f9a3c6ab010bf3d9af8701fefff7bfb602b6e4c294d009d1a6979d0ebc81aa8014a3e690ae02b2c594c0d018919ca5d102bd9ff9a103ed87b1f78201f8cad9bab2040adffdaf05c5bfa7ab028cf69a8922f5cbde02cfffd5f49d099ed38a058bfaf1823ffb850102bec5c18f0105cabf828f48fef907fab6c0fef51698e39633db97f304faf5d7d806e2ececa301a8d6d49403a5a1c7994ef5bd01ca92d0e254d9ab0102cd9484848f04bbaccec7f9018885bb0137ea8b96df03b9f3d5d910baf08db002a3ab92cae11fffcda40585cff9f802a987b5f00007a8c5ff9702a0b38fc802b6fbd5b0a80e86d6c002b2bec4f80df095f6f3098680c29b08e5c3aff304ce8e9293f133c0d3a7c003b0c5f1e0dc01c1b4e6f00feffc849b07fdbbfd05a7d1c08404efc5a0de8088
def q123 : List Nat := eval% seedRows 128 0 v123 []
def v124 : Nat := 0x3c78cef82e00407b7dca087018f8fbce826c9d0c29907def8a1812095d102999287edc808b78b9de6a008d2e5aca126ba9084be0abd95deb24ea5b2d5c102d8dc98e7f447d9ff04b5fbe1ee19ac83a79202a986c4a107e486e4a8064893b2e0ef0df5fdb503bd82b38b3ce38fe403aff999a102b2c2a2f7dd0b98fadaeb0cb4f8a103f1ba989ffa048fe9ee808803d4d5d2cca907ea90f0fe09f7b3d3d90be4cba7d24485b7c1f20ae4a592ec03e1d188fbd20d9bd6c0e915bac28d25c2c7e5029f97d1e209df8cdfe008d7cea130bbc6f401dc98838108fabda4c303a3a4cbdf9420e5f30512b5fbbf8f09e4dd8ee8ac03d687e98e039487fb99048ceeecf419c1b19c0003b1fd82a7f75fb4b0f005e0fc8eb00004bbd6b5b716e9a6b425f792fa06d2aa98f91ad4e3e9e906e293e7b902d59f8aeae826c3e915f8b882b20c97b3eb9002b7c9fde7dd36abfddc49c1ccd2a8021394caaf03b2b48df2d908b59ca69102c8e4f991619a9bbecc0103eeccb5c703b4ed8fd6e109faa8feb90db18af205f4e0b2b8b306e7a7f3a001bffd8cbaf302f6acc3fd0ff5baafe67fcaa49001bfadc3f4a112abd89cad0193b2c5efd0000cf8808706c6c1d8fc1ae6dd228fbbe5088e828d0396bfcd9915ebe1d0820613bec0870201ffcbff0006b2c0fc8f2bbc908902ffccbdf4b3070cf3dd8287059feaacc8078cbfa188070df1f0ff06d2e4bffc39ecccfe8c02a388c9d0fb08dc9eaae210a3808cc30384b0e4ab885ed6e79cf002e0c3a8f1a81af583a10c8afce413bc9defb4000bb7d5bb9f148bd494a302efcd9585b408e987e39b0ac0f4fae409e3f6e4e13d90feb8bb09ebac80b301998285c18e0430cf12d2c083099a95c49206e0ce8a9602fffff4840824afd2bf04ce99f9d40214d1aff71d95cd9301b8e78302069b8f99c0b7ff
def q124 : List Nat := eval% seedRows 128 0 v124 []
def v125 : Nat := 0x5feb2de9803aeebae8205fff3bd06cb80b60130d1d6a70107dba4e70d8eb591c60003f7d1f1c99f0102f98c9eef02838698f104c3d9b2c8cb059efae3d08201ff8109e0c4daf208cdccd8820196b8a6e107fac69802ef90f59e0692efe88a018987a3b7940391bfec99e917ec9ad85bf2c2f207c2a5ed8b25ed8984078184afd849bdf80003e480fe8f8f01ebd4e0af810ed1b7c016a3fbc00cd6dbe88412d4dfdb01bbc280980bd8809206b2c2c0e304849fc49e409dd9aa0eece58c81089fbf9ac50f99fec6d31ab0c08003ed85e8abb00681a59a9806fb9e848310e3a3f0920345fbcad70ec5aa07ba81a8810304fef4bc8703c0ffbfc905d0beeecd0ce5c1e4a803f6e88cbcf21584a6acd803f5e9b015a98e86b14deddbaed107fbd2f1e4eb0da2d4a2e104bb85a987e067ab9101068283b9d70c8c80dff89104aa8fdcf4cb08c3809dfc940606affff7078886e03387f7fd07dd80888c1aefd7dd03cfd7e9d2029296b72de8b3ce0ec4b20283c5a03ffecbe13fffb0b212bda0bf9244fbbf850007e7a1f7a703d8ade2869d0403b0d5a39701368a9ff703efe09e890fd1a1e409edfba403e1de82de14c1c2a80303fbf99ebd8f058885e1041de2808702d7b3c184ac0355f6d1b08701088fa7a08702cfa9aed800109f84f70185b1f0db03ecebe8f2fb07d1fea8807aecd0f2f0168efcd4ac3899e1e5880380b796c3a50121808087030efdfeff428081060fb8828715a7fc9408fffef004c6c8bb045fefb48706a9d0d18226dfdf8e11bfdbfb018b8edd000fbffeff03a0c4c58220ff9d8304cf92d68d3ffefbe006ef9ad99c298fd7ee25cf97ba09e6bbee0247caa98f032ecd939f0287b2e01bc794bd0602cfbeddff1aff8901d0bebf040487a08e9f12abdf18bbc0f9ec07df8edae2f28b
def q125 : List Nat := eval% seedRows 128 0 v125 []
def v126 : Nat := 0x6ad81cd0fe7fdfe000bbdffc9af07ffefe92db182880487cdbde00101f583e8ff03aae8eef6ec19cee8e7ab02a8e8a6c5fd58e7fa810b9b9a828106baac908101e3acf8f13caea4f7990562c29adf0b98cea3982799be913ffefe03e2fc85eb8962aacccf9a0fa38d1d9a9ad5eb33d6dcd0f9058d87d4a48e032391fff7003af5ffef0205cbc5fe9705d5c3bbe03af58ad404a1ffbbe10387eae453f8cae0ed069bcb8ba5b91c948e83659ff7f20fd9ebc992139cf3dfe202839eb39805ef95ecfb05aeced3b0709f80f7e0668cb102baf4d0ed04e991f881860028debce39725ce87890a8682bf9fc00fedd5f78c0adc888cbc09ddeec79b20c2a58ff90694ffbcfe884cac970599c2cf96e624bec6bef602fcd1fa9a58d5b9836787ddd48403ff85cb96fd058e91a896a107cf97f5f030dfcdecfd05a68189d6d102a6abe3b0d304c8b3c2cfd904e7bacbfeb90a92888086038ab9b735dfd2aa04f5d5ead142ece4de00059fffa984df0fc5d3d8b82fc980f502b5a0880fffdcb490ac20898af1d201b7e193b20abd80e49119949d04eecb89cf9a1fe5f7aa880984ef8887a865f5d8e6bc0054a1cdbf04f688f7c0e81197acede812caf09bfc04e9bbabe6f826d2d1b3d401eca3b701178af5cfff01c08dc0840ed2c18a988a2d8184e4f5040287fbf8ff8703faad97063a9bc1877db3adc90bbab289c302b3f9fcf2ec02a0f5f494e00dd7cfc4b80483fc1cfceeac0296caed30abc3e402b5809967f7ddccc80807c68c89a7079fb5bfcbce0009d8ace0bf79b0e0defa04afb7e8cca101178d9ebdb705ddc9c087c802e7f0f2dbd00c8bbad3950daaf9e09204bff0f48104adc3d9820188d8d4dd9a040397b1f09d9f0102a7feef0319b7fbb708c3c084d244fa8d55f3f10acc9f042e9fd8df0193ebd504b4a3d2ec14aecf87a80381d98c0604adde948f8747a9ed0030b9a9ef01d1c2ce8875e9a08e05ffffe80996d9cda598b8
def q126 : List Nat := eval% seedRows 128 0 v126 []
def v127 : Nat := 0x21bff8e306c0bf8cab023ffebfff089fc4bc8506a7e70027fe83e706c0bca50cb8ad71bfc080005c9bf3870ea9a1fe9e1b80f2857ca08b013febfde7079fb1a18b03028d90e68707c5e0d5d9fd0fd2b6c29308029c9796af06b3fdb7e5c80ef2d1859809f8e8cbc2e83aafe905b2ab9db4e06f8b84a4021edadcf7872ab6bccc900818eab5ebf706e888a8d095059ce5c8b11becf9ef8b01fb9de0ca080d87ffa89f0110b5ffe8ef0a019700779ea4a706f598a912eca397e4018aa59883da15ccf0828c04d090ddacba10a6bed1ded20248fab5f09708ab88acc3881bbdae07dde188c3c416b3c9d4930eacd297f406d9c5c3980303e1fac38f0acfbaa407c8d68de134c5d706afaec88eba42a2e5d1a00594c384c913d9a68e94b10194d0d908d680a7ae0ed7cdbef3027a98b3aeef29c8c08166d0d0ed907af5a305818ffd88830eaf9fa4823ed193b88d020dcd8fdd9705dfde8afcaa04fe869dfdc501a1de89ba9a04c184fb8101d49eeced06e6e697c8c2040deedb98e70196d8e393b817e2ef9ee000018c8ae6cebf05cfd4a5cda103e097960bfe8da5a59003bacffa84b227a1fa9814aef3ff9905d8d0e8e9c133c198b4b40caea6b7fe06ac81bc93014197f3df0122de94bf0aa28febe8020681b7baff9f02dcbbf30126d7c0871f99a88cea19e3edec0ef1e1960188b1f0dc90004cd59cdf0b819684a404b383b9dac506b3b790f39007d1f883d2d018bfe50ccaf893e20cb09cb8900e819db9b105d7a8809aa028dd81a22ddfd2b2c90188f881a8ba02bed98ae5b612e0e2e9ae2da49ef80befe7b6b269a4a3bc0227a2dcc703d8e4c09071f4c30319e4efff78cdaaf10194e9818c04069dd3a08f05fff3f48001d987b50705e8fb95d19f02d885b6fa000a83eded8f28bba31902d109def5e8800cf6ddd9e12cb99aa824fe80cd12d5a9c7fbbb0003fdf08f9704b99fcce811a3c4f6a0021090d1d4cf0c8482d0a7b2ba
def q127 : List Nat := eval% seedRows 128 0 v127 []
def v128 : Nat := 0x1fe96a4f2d01cde93808a8803e5ddffbee005ffe4902dbbbfe606ffb49c67fa09d5fef48f8809a0d0cdc302f29885c008c2f693add908e4f8ec98a00c9095ea56b092d9e107afd8ddb408e7a5f5c8b91cc4dfa6901487f6c3e902b9d9f6babe0afeecebc0aa03ddf4efaa8025949aa8cd08edcf89c5b809f6aa9ef34cae12bf8cb512bfdfd045b312dea39008fffef5189bc9bef95a9e90edda66f6ae7fcbd8f2824fd8fdd1e822b0bba7fb06ac80d7a8ea02b9808ff60bffffbd1288d8fcb945b18de235f583d64a86a18806abe4fcc3b10cfcfd88bab3089dd7bbcd9b22b1ec810312e1c296bf24d3e1cdfb01e8c6b39e16f58c9008c4cca0dc930995e314f7f5cda101a5aff30d87819af513bfa7c0b005eac4e207f88c9c8ea101d3d7d1f0e90999a90101d0aca6a1ff06f7db9b801693c00bc6c48102ffe0c21395bcd28207d2e1b5fa038ef0fbea1ae1aac4ab0009e9e8c79f0880b6f78fe124c2a6b980188697cff82abda5849118f098f3a019f5eab3d80207f6bd8be18748d5bb08bd9780b5018ac99fe501abcbb6b7913efcd1239baf25ca8fb4ed0fed9adfe2fb2ffcb2d9883a87e4c3c307fbdfe2e7a01bff9f81922ff5f70da7fb9bb80004bda38f0da2dd99c107e0e4c095c101f18988b3fc0ec4f0e3ddf007c7d7c59608e2f8a38819ca909687b210b5cfc4f50017eaa5d7ef0ab4cbc0c007cdab8f948c070babfecfd704b481b2d00770ffb8d70803c0bc8f3ffdf7e03abed106fbc8a6bb01a9a7e03ef1c2a00021cea594df07c6b0b9f09304bbbc8e02baa2d5001ba4bc8710afbdfa8c05beebb5ddcc56dea5079bebecb001aa8a84e6ae638388e979b9fcea0df5ddd2b507e19dfdb63dcc9807c480c6e2e109a3adfed5bd7d041e8080870410bffbf70fbc808540b1faed070ed19183a7050fbfdfdd828a8f
def q128 : List Nat := eval% seedRows 128 0 v128 []
def v129 : Nat := 0x45a5a397e06ac4e3830bb0838e83fc33ff93fb6790b0a7b218b9cef58633fab0921abf9af50cade8f6d0fa007fb2b38f01e5fce236fdd9c4a301ffe6edbc8a0111a09292ff06e5f5d6a39502968c89d9cb0bccc5ab22e5dab2f81adc87db811bb1c4879d8b51fad0acea13b1d09cc4b118d3cbc0c80bf992e3b801c79bf5da06cd89c33ffff6cb23d788eae1159b8ed1910291d2cb014ac5c0870104cbc48d970bd1e9f4efcc0131aaa1f725a5b28ddbe849d395a2a303a192dde401c0cae3f32ca1cbbef904a997c9db8419cedcf58105dfe4cc800bf79730fdc0851781808004fedfabdd0fffd2038acfaedb64bcdb070bd98ce1a28f16e9a0c799014f8ed9cf0895e6d6a806cbaa90f279889ffc9230cafbf6018e90bf800017b6c3b6ff0aa3eee4eea908a2ecb89ee517fcc482c501e8f3bffdfd15fbc280cc2797f7fa3b95fee807e1d1c5860446b2c08736f0e90399feb18d14b9bbd29809a885f2858301fde4abf080208bbc958602a5c3e9cce862abe90233b7ecfcff0bc3c8efa4c252b7cefcda01b9cde5099ffcc7a5d90ac6b7dbe7f227bbbfbdc21ce2ecc18202e9eae673bfd55b89d1ae0ecbaeb3fa17acb487f90002fbbdaeaf0017eeb5c48eff0314b5a4aca8df0ac0a9caea9117f18e84e0d858da15bef9d015c0ab8309948286840140bec0870beb8f840abfb3d5898101a6dc2dd3d5a412aac1b801a9a901fed5a009d5bf8d15e1e9fae11ce5c51dffc19b0abf91cd8914bbaf80921feaba80f9a52afacfd12e88bb9227fcf5a21ed882a1d11fffcefa2a85ff8a8829d0dc8e209fc8a7881dffa0bd88f031ffe1f191098c97e09b8914e9fcbaf1269fbce9d277f19bb6070d85bda49f09a18efdf911b8a08de8798ef98412f6bbcdd82ae4dca2fa09c0a4df99c20cd392aad302d1beeed81483cc83f1bf98
def q129 : List Nat := eval% seedRows 128 0 v129 []
def v130 : Nat := 0x23969690a9820bddcc831283a7f6f6c9698c92eac304eca8fddaa326bfe9e4a4039b82e8c2aa2cb08288dfac2d8fff0001b8fe96bf62aecc9ab211b6cdebd2801fb6cca1de6e8fc083119c80ffcb03e8b1e5d3d10c85ce98859820fed98fea35d18fc29111c9f7d2c6e060f6fcf58303c2c9d5928810deb7a697e822bbd3d88268d0f2f901b39befe84d9ac9d9910d95f501f0c0dc028c98cf03978ef6bfd60df2dcf7bfc01781dcd3e6e1011ffa81e9cf10e8c9efb104e383e2c12bc594a5d03eef9e88b046ace6d5052399d9b71094bebd8cf9001dd8d297cf04dbb695831e95a9f7ca05e9a7e5cb30ec8adff011ddea91d6e01085868da00113bec087002387dce6e0ef548dc997990ff4e18d81b801949bcdb6cd40ffb58fdeb1238285e4fca80196cae2d858fcf6ded155eefdf8811dbfaf0ed1db80bfe10189f9b70bfff50a1db78288a7045ffec08701febb8601029ebcf48748bfe69e09f4ed030cf882eaef01c7ffa4fd0fcffcfa9f8b4aabb957a7f0941da2c08ff1039ddbe6930de1e7d2f5c978dfb12cf1f2dc8a2180adff9312dcb0e29d9b0dbcd0bfd80102a1a99fe0870ca2f68e89aa013aeffaff23fffde277fffab11dbdfbf0489df79a1dfaa28ae2000f85d88bff10aea781a801d180f8ea021cfcff8c8f4384f3f0015ff2fb8f01bfa08b8fad01f5bd1b9ff3dbcc8310f4a5b386e10dccc187b6db01a5e9fded1cb8f4c98176cea4999e0fbcdb30ce9bfad20ddcbdcdbe810794ce84e912c8b3d4b11d9edf998123a8bd3ddd9bc0b30409fbf4cdcf3b9ac31dbcd8eeee029691f7b0f207f5a9d3b2f801d4d8b5bdaa2090afaae9fa3aa7e2b0800efba0cb82f912d7b6cdeee33086f3aea301c788d0a10e8edbff80fb2784cbd0c9f81fa3c1df950580a3c89d2486bec7e102c3fad9d403b4eb9a83c009f99ca6aaae1787898d89c41bccebb3e90cf9d3e5a802d7a688d1c40fede9b3e88802cda6859a8821a6f8befcb101e890a1e1f01aa4eabfe4ecab
def q130 : List Nat := eval% seedRows 128 0 v130 []
def v131 : Nat := 0x1caa682bbdb1b96fb0658f7ffff0135cbeffdff18e188aeb278eeeecc18cb8ee1eaeb28fdcdc2a40009fb8382d730f49afcd85ac6a900338b90f1e703edeac5e38014affb95e510b0c18edbd102c8ba85beb034d4ac95d1f905fff6fbaa0288bbbbe201b4818f0194ba94a9fa5bcc80c0ac52f4c0fc6ffcbe9203d0b39ff5f814cbc09ca2803686b10202988c9fc6ef0dd0d7c6f2a9038ddcf2a52efffce3be18d8e6cb902ecec08c44eeeeb48b07b3dba10621d691dbdf01d5cff10217bca5ee88b706f7f98a4b90da9d9c3294b58f927fb7814a96f5e2ddb8548eebc0c11bcfaab5ca1382e4858d08fafd9bfa8440a080c0860162fdb6ff0eff88fa07afc1c08d0b8bf78ae344f0dcf59b01bbfb88060cf3e4bca8c743deabcc801ff1b7f6d90993c9b1d1ec6080882e8fff8581219ff7808501dd8fd5fef941fefafc802591c8d4ffe338ceb543bc9ec8a103b9e5b5bfe541f595010298efffa7020bbe80873dd3d081801cdf9505d595fffc0281f1c32addc5fe8316caeeba828b40cdd49af80487f3b1cca204fee1043ba6f1fee70391aaeb598c80f9ab05c481d8c002c5fb88a3018898e88be401f6e9a1a7e2019cfdf314c4ef8f85890002d7cff0e18723e8dcf9bdb90284d0c9f3e847d5e6fcd802ccf7fb3ed5cc80c00482e1d7cd1ccaaffc8248a6adbff116feccd5e9d001ccf4b717c9b580f4a24fe294ccd427fc9f88f7a9019cfa86e2ab47b4a38e8a449aecdcdbe816f883d2b527dafeaca014d686fcffe63eba82aca11ffed88a0657fd9d874080f5b0df8302e3faf1000497c1af1ecebd8bf20bffcdaae055d3d485b112aae88eb1003df1f5d71498df91c2d33dcebaaf8314d8adb98d23c1abf4d2e804f6d89edfc012d7ff908c9d38c99a9eb2021cc2eed5af1db9ada5b915decfade53bfaeb84a02b96eacaab0dbce5d0e90681daa39911dbb5bcd6a05a8c96e1e101a0c389e6e036d4cfd2803cd5a3ebd8f910a0b911e3d1d207cbc3cff0e9017ba8fbc2f70e9391b28fd803e4b49c8de026d79a8ae8bf98
def q131 : List Nat := eval% seedRows 128 0 v131 []
def v132 : Nat := 0x309f97e1c01de385f4ab01bbf7a923c2e3f296fe45fa8089a40194fdcba048feeaf30004d099fabf129fd9f639a5c683e10185a1ffc1ca23858e8ecbc84b9ffaa5cb099ff1cc9c0605daada70069aba7cd87031fe1c3e1bfcf4dd2e2dc88c901e4fe8daf9043b0b3148d9e8de023d5eee4d2982cf3c6a9fda81afbc499e6000499ac8d87018dd3cdee0bd1d2a58854e0dcbd890195cd880bfaf5f1802ec3de848620c3bcb3fdfa0291a783f78802ffee9bf941d09fc5890281e99f8120de818bf916e084848b0001d1b9f38701969ec6a0c31ef0c2ffe8fa01eebfcaf58301c995a906c3ccb8a6cd018aac9c8d3fb889a3e89979b9fc8ae803a7fed78201e79cac97b821a3908ed9bb27f9c5b4bd8950cbf13aaae7f0cc8c0368ea8bd683f71da3b8848092056ef7efff50fff79c2691fee8c615ffffa5a002edf9deeb50fbd702aefffa9b18ff8cb2810bb4e89f0501bffbc08701fc80831fa3fac4a89e3a83c297f102fcfe84817efdf2925f9a86831aebefc885a101b4e1ae9b9d3f858ca818e4ddd4d8d02ab7f797fecb0908a190877cdee7de36fffc9803e0cd990134808d8f1fff850287ffdf810f9fff8239b4bea4891fccffe2f02296ee8a883d9c938d8301cae6e742fdbb990005c2a2d4cf07afd3ada10051ccc3fb87001daeafdafe8758b496ce8d1ecab0908607b89f898315ea9d13e5ced8a6fe01b6dbe8bad942b9b1cbe6a83d8fbc9f8617ffd0808102bfc5a6d5f01b88afefb9e501aefc81fbb142cef7d19413878a97db3baec0a6b401b89b819ec3ea35cbc74fa1e1f68aca21d4f384b401cd8e9dc10381c1f9cb07b69abc87901495f890c7bb0202a5e1f4ead71694e6d7abb01599e3a5a1f004d2f7bebcfa33b2d5e09014aed1f8a21ad1ebb1b3e206c9f9de83a22dd9e9afb20d839db40492bff7b4f002cde3dd8315c1e29fefd802029fd7b9db9f2fe3dfbf859a479ff28ec20bfab6fce7801782b4a385c27497f29c31bbc08cb233ff94df808288
def q132 : List Nat := eval% seedRows 128 0 v132 []
def v133 : Nat := 0x698afa9ce23080989902c2bfd2880183dfc8c28462cee7e275bbaa86d3050ae3cef5d728908501c6a990b7f371e8ccb1c4f879d088feaea17691b480f805de86c6f7a07bc3ce91e039c3a6a7d83591ffaef8c204dbcfb798cd08cdc7f0dc8101f0f584cbf3be029580eadbd5e837a4e3e8e4bb04a7b3e1e171e187bd8833e88adcc20cfc9890d083024df4a2cadabf09a0cbefc2a82ed7d0e3bc8b07ece7b8b4b90cf79adee8bd01b0c2c197e7b801ca858ccdc8319686f1aed20101f6afbeff43b8c0fb66a88ffc8e08f59ad18e31aea8f3ec987d93aea6b665c5abdcb860b7a9c3f901fbfc8a015eadc8a890c701bae6c5abc037b9b088c7f209d9c3cc8b67f2e595fb62b190968b0490e6b3e10296af93f8a1509b8f23ef99f802c2de87eef004e2d0eeed9828ebe8deb681029b83e98ca10009ec90c09fc713fa9da387830033ce83b0c7d70194ab91c190c1019ab991d891023af394c3bf12ace3a889d2069affe79631b6ab035eabfcf89f39f989a0c1029ff8c0816e9ffff89125bbfbc8c61aea88f2dfb919d1d9a6a112dcbea8e4ec6ee582e5804f81f7caa08007f99ec4908c06a7a5e901bedfffb65cefffe507a7a9a903c3b098ae10bfe6c20458e0afdde702989082a301be9ffaa31fe5aaa7da005cb2a3fc8f022d99c283838f025d948cdda754f5db0108ecb780a2df003cf9fc96977b838bb5fc38919eaaea4cf195c49007e8a0d6a2f828cbfdeaad8851ac8acc88e533c4caa8ace177b0c894fb9835b795d2a0c85afa84aaa69301d1a3ffaad329afd7fb988478d489bc8102c1f482fb02e8c9b98864cfcd609ec88227a1d492f48858d9a18d89a80887a9d2ac5fbd9301fcc8c29cac0051ac86d8870cd68ecb8600298196a382d7479f80d8cc982fe5dbb6e6ba02befac5a7d8278cd0f4f4e101018acda4869ad735fc84ce0b85fefc924999b6ece82cd6928e9a15ccd7ecaaed0ef2bdddcfd90295cfe7d8cd05e6f4f3c6923abea8fdff8b2b90bdaba68812dde701a39bf993ee15d9e5fbf82dbff7cee8914af5f3e5979dd8
def q133 : List Nat := eval% seedRows 128 0 v133 []
def v134 : Nat := 0x4dc91c08302a7e1b0fb60a2cfe7e7fa1891ba97fc9027f1a98191d804d3c98c84da03b9f6fcc9019abcc3b960fcffc08dc902adbb89c9bb8044b6d826afe2eadea660f2fd87cfe807d4eca9d7a14c99b9a385890adfdce1ac02b3bfaea080019acbe70195cb97bab603ecd3add4c1429dc1daf1a00ff7b5c7fdc108f4b898c50484a7a29001abeee286b05df0fddd8a050282d0b3fccf6be9becce6c00204becce9a7d71f85ee839d01b48ddac7eb59a0a58d8aa800029fcdf78f870199af848eb4c10a95a8bbccd802bbbc8fb2e101e0c3f0c18102f7898981039084d7997ab9d18ec80efee1fcf301c39cced2d2658bcbeed0e201ee9acddfcaf902a0d9ecfaa6ba5682a59cdcd501f5b880a38b01a7908efef801fedbf894e29058e294b0e6c0018d9cfdeaafab5fd0cce6c88b01b5d4e99ea62697bcedf1059beae3fcd94aa29bcee4a102eebffde9d80294a2d68ee9b00201a0b48ffef74e8f8c9fdd8845a6c6f0cfc849b896df9ea86a8795e5ed8867ebe38aca9854e490809805b19cb1fede014481daf6819727e49b42a381b2cb4ae3d1fca008bd84e6d1c20a97a9f7cabb01c29fd28fa834dc9fb4a8e116e9a992e00297b5f512d5e0dcc3f204cdd685039ae9fcce981ebaac8988b247dcd4d0e6ab1dd483cecdc84492a7e0cdd304d4dfd9f5a80bcea8a1cbeb3ac9c6e3dbf928dbc5d48208c1fbb2890189e0d4b0902fe4f6d396aa29a983bbd6f80daaf4efe803b2bfb69cf8018ac2c699c93fcd9dfcdcc257a093b80003dda4e2aea705e9f98da090043ca08886a9bf3caef9b103d78dde89b001cf8add9c8c018aaebdec90c106cb908cc3b941c197ecae9d01c3c7a9cc988901d59c9cf1e68037faf987dfea0405829880870102a5dfddff0559fff1ff21fffeb901d5838b007adc80b1df000381efebff61ffb3983ff8998ce0f17f8483f93ec2f784f92abfed88f8bd0be0f4c9d2a939d4f798a901eecfa1c801abb6a7eaa9019e839101bcd0d6d44bd0c6a4b1eb20dbd99fe03ac885dc9cf30201f7ffb087018dfff7950590ffd3e37bffe7d2818a98
def q134 : List Nat := eval% seedRows 128 0 v134 []
def v135 : Nat := 0x1dee4ebb8d8e303adf1b3c0b050a7ccb9a9d001b2b297d8a581038a8d85f98ec0029ca795e09da90fe696c0e7a80113aeb882ff16c7b1860387fba1848101c5e3f3a0bb802792f3b794a0078eb510ede9b3e20698accee9b8e02ae7d498bca24cd9f6ddb8e807c9bda2d79a06b2d4d1b88001bea7ad8cb88519849d05a3dcbefed4880699ff8fe601d489caf79299019f8ab38efe8401accdbdfae1880116fa9ffeff0793f08b01a5cff6e002e297cf84a60e93c19cc4018f94ade7c1011bbed4c0ff0bda808a01dbddfca3909103f88cc097fb24968bd7b2fa019fc4e0b4fa8802cb96fd95a6d801ceaac8acc8831d8799f2b0a001b1a1a6ffcfa415d9eb85fa0480dd96f6e906cf88ffd1d38001a997c2a6ec84048bca86858002d2f6c1c5fd048196efce928804bd8a8e99b07d96cef2d30581d8c8a1dbe8058684c4b902ab8594f0d001a8eef988c18a0016f3e9e2d70d928c868904ffeba0d189e002e2c2a0b5d3d104c29dd9299eb3a49202e6ffaadebbfb3bdc80a0e3b8019483eab2bcca011389eccdc77d88d393d606b8b0b2aa93018d90c58de29206bdc7ffb002abc2a5d3a10704fdd0c4df0c82ad94c57babb3a5c8c27bd09f6ed1f10bf4b8e5eea2018d91f9d1eef003ecaec3a580900381ee8280e95098fe97d804afb4cbe7c0018cdb9eb280880003a6c4e280f76edaf5ffe80180a2eb9de9c0029cf6fbc595f007a99ad107b3fdd6c782a503f69783fec80c8af3b3d8f2708599a7ef910580bfaeea78c3afc8a27cffa8b1c58405f9ffa0e101ee8ff8dfa80494c69f5beef5ac87da14a9a1abf080019a8be5b3bd9813cc989773f88a8c878b05e7fec08101e688e0daf870affcc2800193e094e3900203efefbfff028c8f9fffa105e7dac08302fdc4a3c39176d8d4b281d102e08481e8bd9801dffde782d103e98380c5fee1018c9fb3dfc0f87cd194fcfcf8038ae3e0fdab03ab88f2edc3bb01e6a3f6b6e801dfbc8daf9b6bdfdfe4e9db2dc09ee8d201bfdb8cf8025ff1fe85e2ef1de78101f08d898f949a02b0c1fb80dbad018e889087e79808888d80b4887abb83e01ac4e0d50402aab582c8a70162acbeb5bfff15eadf8ddc8968ccf1909249a582cda2f058d08ba9a861eebccbdfd90ad28b01cba1b7afd2d088
def q135 : List Nat := eval% seedRows 128 0 v135 []
def v136 : Nat := 0x5a2b3e9d9fcda25f895f2e5fdd303d8aac2bdf8823efff7e005b1ff90ba07c7eec2ffe803f0df8ec0800203f4c8c6aeb89702eb91b9e4b4f054f5a0a08fe007f8f1bd80a203e5f2bec1bedb6deec58904d1d3e2cfc0a001109dc0fb873ff9f6e9fb0affe7ae9b80018ffcd08004d3c5d5e5c90b8fd9fb8aa103edd2a4dcdaa90a8e9b9ea0da038fc7e9f7c3fc1fb8b1bce0cfa810ea87eabbb2921182e78b25c690b885e605bc9290c8b0c142f1dfb683f003c4c8ddd4d3c10481f7d4ffdca30aefbfdcf596890be3f50eeefff88c0006d7be80bbf708b3cfd485a003839be597aec207d595a0cfa101cbbcd6f98305fbd28fbddab903c8feabcc8aa91f8cc995cfb113ffbabfc1b00392c08f9599e301e782b301e3c9a68380e106b49ad4fdfe02ff9bb0acc7be0380d9ed09f1b197a6d1049fe9e9ffc409b182e2d2e6e01dc9e11286eac08301928ffae38dd807cacde19f8803a093b0d0cc8111ec8ec08402b185a1f5f58c001a9ddafddbff0690dd988c82800389f6f8fafaa504ddbee6e3a7e032b1c0b1f7e106dedfc4c011e6e5e6aab4c9168cc50283a598c88f9802cfffd5e1aadc07ff89d3e5b00887ccb9ccf3d80a82af90e0f7a207fccefcb0e7bc029f91a19aeda00192a2f6d198ac01af92bf9a03c0e8ad0002b8cce3e3d9cf04c488cc8ba304b683deb4b3b902faf3a7b0b4c803d6bbdfaca3a904cbb79d8dfbc905fba5a3c7b02abf8cd9a101e796bac0c201add28bf901fbcda8f3daf902e3ee8ff9bad00299fab7b6f4b004dec496d9b10291e8b9e8b4cc02f5c2e8dcdf980eb1d1e0888001fbffd4bff1830280b5ef02accf93f9bcd231cbb4cf96d103ffacc2fab98006b9d8d9ddc10aadd8c4eaeb8804b482d69be79801fa87fffed48d0518809fffff020888deffe703f79fc0a101fffcd6e0bd8c01dad881d984ad04a58af7a7ffd304f287ff8e089cf7baf603b2ffe28105dcbd8fa2890291cfd0b7e015e1c088a003e79080fef908e1a1fe8814d8b6d9c40298becbc09501f696a1a2f5ba05cdf497cfa8f80df8ade99fd501d3bcd0e0b0b00effed0ef8b9eede9061af90fa8905fef2cfec9420f1ceb4fed412cab702eadeafa1b19002caaf8c858dc80487d2eda8fbe8010c94b3c4a2e706cce4e9d8939801fcb6d8b0ea0bb88101aae797efd203bbf8f0e4a0d0e9
def q136 : List Nat := eval% seedRows 128 0 v136 []
def v137 : Nat := 0x15c191a78d92d301a9e9bef6d488e31ac9b2e7b9be2687caf3a2c922ef92e4aefba32f9de70885a7cbe035f9d1e3ddbca213dfb1cfbaf88002c5a2f6d2aca001deb2a10df891d392f1c40026d3caa2e8afa73a9a86f4a3d1db0063a6a6d0adaf0ff1c8c295b9b935ba8bfa8486aa7793a5f482c0a00efece91e1fff801d8bad31fbffffffc8d5ffebec0820ffee081bfc08a11f7aeed96da0e809fd0d2858221cf88fec2e8ab0061c1f9e4f740dcbcfe9b8d1de282fff4840298f4f089f81cd7a1f5e7d2d44fdc891ff9dfd8bf92be6baef5acabbcb34eeba28af7dd9a1adac4b2eeaa51c6c540ea80f196da48d8b9aeaab2b908baba8be419c1c99aa7c121ca8cd793890c9de893d4ecf202b7d58f26db83f8ff99a0368d9d46aff380b3cd0c96cabdba878046acd9c8f7c902c380d382edb005a4b9f8f9dfe8199ed180e3da0ca490e4ad96c125e8a6db9a83f404c2988df7fd99001897afafc18721c184de88dbc121e38eeaa8a30dddc0e3d7c0991ebffec680950422dfbfcfc78720b6e5a7b096f94fa7c69980a2811695bdfffdf82ae99897f9ae89409afbaa8edb2882ecaffe89813cc9afc08214d8efacc7a90adadbc88ca7c11dcfa4c5ab878804beb7b5caeee2148cbaf3cdd509cead8782cae8003ef6ce9ba5bfaf08939ff7a7f2fd318abfaaffc9e122a1b883dae2a109c3a1b6fc958031c4b2c9e68c834ea2d8f1010194c0f9e4ff0fabbf86998634bef4f58c1bbda58d9207a59cba80a02fe39eb7b007e7aad38dcca001fe858b0798ebb3c8b98210e7a6fcb7c38b001fa0fdf6ff219bf9f0f5806edaebfde2c3f8158eed8f98f9e21cb4c4de8dd5a819fecc8a8dfd9a01fbdfc107c2f2abd3ecf202eeaac4a6d7800318e58cd482b4df02aaefacdd8ba80417ffa0808f11e88083ffec02a880abc0884baec392850be4a7fbebf90b91d7e1a1bded04cec1f0a9fba00afed7a889807ff0889bf08104b8b1b08f8006f0aee6d0c18b4982bba5860fbef7ddc69b860101a0cfd882ff9f05c087fe8ff18209ca8b9d21eff8ffe6bbe00a91e9e8808407eac28d04dccabba0f8ba10e98ba1a0aba02ed2e50fbfac9deda80f9da0b890f1b40a80afa1e2add811a2b3ddcca4e10113bebff3af03a69fbdf51897d2d9ed8d810187e49502f683c48ce5830992d9b3a985d80388ada3b2a8049a81e9dafaea09d39bf1dabdbb20b8fad095ea049fb2c2d5a1d804959a96e8b9e805ead38cd6f7b308ddfeefc180869a
def q137 : List Nat := eval% seedRows 128 0 v137 []
def v138 : Nat := 0x1390ffc983d7f8a2a10d8dade1fcc5c3bac906efdfedbbd8b0d1c3728497c388d7d1d01ff8ccffc7fbfe8002f5f6cda2959f88e90f8b85f2ffe59136c9b7fdc19d84910ee68d95d383a42f9197aeeab18ce20480b7c0bebff7e40bbdfffffec8a2108dbddcb090ffa26290a5a4e5fbf6bc65ec8b95f382bda827ea99e8d6f28c800890b785fc8fc0a309b7c2feb6a5ecdb15bd83f6b1e2fcb9098e99c595e5a3d90387d0d8deb8c4c005fa81a4e8f8a79b078fa29ee1c9a8000b8782dfffa7edff1a9ebaf7f3d2ddd905cac288a0b3f3a006849dc2f4c6dd9102f2b6a6f0fad95ba685cb95b9a108adb3dbc583a2a210e8a9b6b1b188e4129192ad048fd1fcd0f6e803e18c80e29ebff106f08aeae3a2880cbbb5dbda96b2cb02da85b903dcafc5bbd7acd9648bd38acab3d90103dffca687b58f8f04eaa3f591c8faf05b8b828cb98eb25e90ff9b84884e96df0102f6e2878ec6c89f0cfd8ebe95d5dbe150968c96d2cbe10580e1c6c7a6ef8a01f6c19dcfcd9bd406b2c4f9b78080cb02ffffcec0807cdfe8b3c180028389e1c6bed9ea01f3fe9ab1b4cd980580c6e49efbce9a65e4a1cbb4e4db02a5c59eaddaa6980106bfbfff058481f9c9c0d7c366feffd380e5c829abf7a2edf4c82dd8adb7b9bdd30124c489c0dbaf03e7e2ddf9a6b4d90101cbc7c0e9cadacf0189fcf8f6a69a9824f1eeaef88bf976e59090fdbf8901a78c8897daded12bc9c78df1a3d175abc2b0fdefd42497cdd8aa8dea67d6a5d4f3f88b018682a388e6b8b90187a79fd7bbc8e15ffafe8888408184808a4ecfffbd013ca3c9fbebd0c702439dbaa58a8ebf3ff7fbdefbf90188f3cab8e4aa34858cf2b8db38f3c0e59da99852eda6b75dce9acbd086d602a3eacde9e398b202d89087b9d401dfcff0f2ae86a37dfffc884ead9ac788f18141f2a5e1dcefa053e2b7cb92a3d23fbffffff88c018ffcfec0802e88f5acde9c8015e5998ba3a3f816fde7e7a99029f6bc9a9ade16ccb3ad8ea0c804c7e0aed6d3a93ad6c69fd0b911e4fdb53dc18384e69ffe479293eb809304cdceecdd99bb019dabfffbcbc6b12afefdfe82808099
def q138 : List Nat := eval% seedRows 102 0 v138 []
def ps : Array Nat := ([q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,q60,q61,q62,q63,q64,q65,q66,q67,q68,q69,q70,q71,q72,q73,q74,q75,q76,q77,q78,q79,q80,q81,q82,q83,q84,q85,q86,q87,q88,q89,q90,q91,q92,q93,q94,q95,q96,q97,q98,q99,q100,q101,q102,q103,q104,q105,q106,q107,q108,q109,q110,q111,q112,q113,q114,q115,q116,q117,q118,q119,q120,q121,q122,q123,q124,q125,q126,q127,q128,q129,q130,q131,q132,q133,q134,q135,q136,q137,q138].flatten.mergeSort (· ≤ ·)).toArray
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j0 : JumpBook.Page := ⟨eval% tree ps 10 0 128, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j1 : JumpBook.Page := ⟨eval% tree ps 10 128 256, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j2 : JumpBook.Page := ⟨eval% tree ps 10 256 384, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j3 : JumpBook.Page := ⟨eval% tree ps 10 384 512, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j4 : JumpBook.Page := ⟨eval% tree ps 10 512 640, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j5 : JumpBook.Page := ⟨eval% tree ps 10 640 768, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j6 : JumpBook.Page := ⟨eval% tree ps 10 768 896, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j7 : JumpBook.Page := ⟨eval% tree ps 10 896 1024, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j8 : JumpBook.Page := ⟨eval% tree ps 10 1024 1152, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j9 : JumpBook.Page := ⟨eval% tree ps 10 1152 1280, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j10 : JumpBook.Page := ⟨eval% tree ps 10 1280 1408, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j11 : JumpBook.Page := ⟨eval% tree ps 10 1408 1536, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j12 : JumpBook.Page := ⟨eval% tree ps 10 1536 1664, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j13 : JumpBook.Page := ⟨eval% tree ps 10 1664 1792, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j14 : JumpBook.Page := ⟨eval% tree ps 10 1792 1920, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j15 : JumpBook.Page := ⟨eval% tree ps 10 1920 2048, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j16 : JumpBook.Page := ⟨eval% tree ps 10 2048 2176, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j17 : JumpBook.Page := ⟨eval% tree ps 10 2176 2304, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j18 : JumpBook.Page := ⟨eval% tree ps 10 2304 2432, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j19 : JumpBook.Page := ⟨eval% tree ps 10 2432 2560, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j20 : JumpBook.Page := ⟨eval% tree ps 10 2560 2688, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j21 : JumpBook.Page := ⟨eval% tree ps 10 2688 2816, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j22 : JumpBook.Page := ⟨eval% tree ps 10 2816 2944, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j23 : JumpBook.Page := ⟨eval% tree ps 10 2944 3072, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j24 : JumpBook.Page := ⟨eval% tree ps 10 3072 3200, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j25 : JumpBook.Page := ⟨eval% tree ps 10 3200 3328, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j26 : JumpBook.Page := ⟨eval% tree ps 10 3328 3456, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j27 : JumpBook.Page := ⟨eval% tree ps 10 3456 3584, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j28 : JumpBook.Page := ⟨eval% tree ps 10 3584 3712, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j29 : JumpBook.Page := ⟨eval% tree ps 10 3712 3840, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j30 : JumpBook.Page := ⟨eval% tree ps 10 3840 3968, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j31 : JumpBook.Page := ⟨eval% tree ps 10 3968 4096, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j32 : JumpBook.Page := ⟨eval% tree ps 10 4096 4224, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j33 : JumpBook.Page := ⟨eval% tree ps 10 4224 4352, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j34 : JumpBook.Page := ⟨eval% tree ps 10 4352 4480, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j35 : JumpBook.Page := ⟨eval% tree ps 10 4480 4608, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j36 : JumpBook.Page := ⟨eval% tree ps 10 4608 4736, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j37 : JumpBook.Page := ⟨eval% tree ps 10 4736 4864, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j38 : JumpBook.Page := ⟨eval% tree ps 10 4864 4992, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j39 : JumpBook.Page := ⟨eval% tree ps 10 4992 5120, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j40 : JumpBook.Page := ⟨eval% tree ps 10 5120 5248, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j41 : JumpBook.Page := ⟨eval% tree ps 10 5248 5376, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j42 : JumpBook.Page := ⟨eval% tree ps 10 5376 5504, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j43 : JumpBook.Page := ⟨eval% tree ps 10 5504 5632, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j44 : JumpBook.Page := ⟨eval% tree ps 10 5632 5760, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j45 : JumpBook.Page := ⟨eval% tree ps 10 5760 5888, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j46 : JumpBook.Page := ⟨eval% tree ps 10 5888 6016, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j47 : JumpBook.Page := ⟨eval% tree ps 10 6016 6144, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j48 : JumpBook.Page := ⟨eval% tree ps 10 6144 6272, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j49 : JumpBook.Page := ⟨eval% tree ps 10 6272 6400, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j50 : JumpBook.Page := ⟨eval% tree ps 10 6400 6528, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j51 : JumpBook.Page := ⟨eval% tree ps 10 6528 6656, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j52 : JumpBook.Page := ⟨eval% tree ps 10 6656 6784, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j53 : JumpBook.Page := ⟨eval% tree ps 10 6784 6912, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j54 : JumpBook.Page := ⟨eval% tree ps 10 6912 7040, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j55 : JumpBook.Page := ⟨eval% tree ps 10 7040 7168, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j56 : JumpBook.Page := ⟨eval% tree ps 10 7168 7296, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j57 : JumpBook.Page := ⟨eval% tree ps 10 7296 7424, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j58 : JumpBook.Page := ⟨eval% tree ps 10 7424 7552, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j59 : JumpBook.Page := ⟨eval% tree ps 10 7552 7680, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j60 : JumpBook.Page := ⟨eval% tree ps 10 7680 7808, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j61 : JumpBook.Page := ⟨eval% tree ps 10 7808 7936, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j62 : JumpBook.Page := ⟨eval% tree ps 10 7936 8064, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j63 : JumpBook.Page := ⟨eval% tree ps 10 8064 8192, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j64 : JumpBook.Page := ⟨eval% tree ps 10 8192 8320, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j65 : JumpBook.Page := ⟨eval% tree ps 10 8320 8379, by decide +kernel⟩
def jumps : JumpBook.Index := (.fork 16640704543 ((.fork 418701463 ((.fork 30295927 ((.fork 2931707 ((.fork 412567 ((.fork 63463 (.leaf j0) (.leaf j1))) ((.fork 1265657 (.leaf j2) (.leaf j3))))) ((.fork 10834591 ((.fork 5852927 (.leaf j4) (.leaf j5))) ((.fork 18301207 (.leaf j6) (.leaf j7))))))) ((.fork 143013601 ((.fork 71614463 ((.fork 48749851 (.leaf j8) (.leaf j9))) ((.fork 100650623 (.leaf j10) (.leaf j11))))) ((.fork 237975377 ((.fork 187281151 (.leaf j12) (.leaf j13))) ((.fork 310359107 (.leaf j14) (.leaf j15))))))))) ((.fork 2734681087 ((.fork 1143384607 ((.fork 677487511 ((.fork 550525663 (.leaf j16) (.leaf j17))) ((.fork 872361967 (.leaf j18) (.leaf j19))))) ((.fork 1779514727 ((.fork 1397399551 (.leaf j20) (.leaf j21))) ((.fork 2291661311 (.leaf j22) (.leaf j23))))))) ((.fork 6241087487 ((.fork 4126679071 ((.fork 3404730367 (.leaf j24) (.leaf j25))) ((.fork 5002425751 (.leaf j26) (.leaf j27))))) ((.fork 9368359423 ((.fork 7390587641 (.leaf j28) (.leaf j29))) ((.fork 10926255103 (.leaf j30) ((.fork 13753777951 (.leaf j31) (.leaf j32))))))))))))) ((.fork 630663675871 ((.fork 96846061111 ((.fork 38185652863 ((.fork 25396248571 ((.fork 20265291391 (.leaf j33) (.leaf j34))) ((.fork 30959792977 (.leaf j35) (.leaf j36))))) ((.fork 59127102967 ((.fork 48419042207 (.leaf j37) (.leaf j38))) ((.fork 75932168497 (.leaf j39) (.leaf j40))))))) ((.fork 236478626863 ((.fork 151170816431 ((.fork 118087737343 (.leaf j41) (.leaf j42))) ((.fork 199604716081 (.leaf j43) (.leaf j44))))) ((.fork 399365374207 ((.fork 302339830763 (.leaf j45) (.leaf j46))) ((.fork 500140444543 (.leaf j47) (.leaf j48))))))))) ((.fork 6459603943447 ((.fork 1653935984671 ((.fork 1022748442591 ((.fork 812081495167 (.leaf j49) (.leaf j50))) ((.fork 1299573073321 (.leaf j51) (.leaf j52))))) ((.fork 3128872626181 ((.fork 2130031542271 (.leaf j53) (.leaf j54))) ((.fork 4260573905023 (.leaf j55) (.leaf j56))))))) ((.fork 51607924637761 ((.fork 15134020861951 ((.fork 9522792888991 (.leaf j57) (.leaf j58))) ((.fork 26384755876607 (.leaf j59) (.leaf j60))))) ((.fork 272525617843207 ((.fork 109661286760351 (.leaf j61) (.leaf j62))) ((.fork 874248914597887 (.leaf j63) ((.fork 9006073438618111 (.leaf j64) (.leaf j65))))))))))))))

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
def a0 : GoodTree := ⟨eval% page 128 Seed.v0, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a1 : GoodTree := ⟨eval% page 128 Seed.v1, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a2 : GoodTree := ⟨eval% page 128 Seed.v2, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a3 : GoodTree := ⟨eval% page 128 Seed.v3, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a4 : GoodTree := ⟨eval% page 128 Seed.v4, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a5 : GoodTree := ⟨eval% page 128 Seed.v5, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a6 : GoodTree := ⟨eval% page 128 Seed.v6, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a7 : GoodTree := ⟨eval% page 128 Seed.v7, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a8 : GoodTree := ⟨eval% page 128 Seed.v8, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a9 : GoodTree := ⟨eval% page 128 Seed.v9, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a10 : GoodTree := ⟨eval% page 128 Seed.v10, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a11 : GoodTree := ⟨eval% page 128 Seed.v11, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a12 : GoodTree := ⟨eval% page 128 Seed.v12, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a13 : GoodTree := ⟨eval% page 128 Seed.v13, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a14 : GoodTree := ⟨eval% page 128 Seed.v14, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a15 : GoodTree := ⟨eval% page 128 Seed.v15, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a16 : GoodTree := ⟨eval% page 128 Seed.v16, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a17 : GoodTree := ⟨eval% page 128 Seed.v17, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a18 : GoodTree := ⟨eval% page 128 Seed.v18, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a19 : GoodTree := ⟨eval% page 128 Seed.v19, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a20 : GoodTree := ⟨eval% page 128 Seed.v20, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a21 : GoodTree := ⟨eval% page 128 Seed.v21, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a22 : GoodTree := ⟨eval% page 128 Seed.v22, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a23 : GoodTree := ⟨eval% page 128 Seed.v23, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a24 : GoodTree := ⟨eval% page 128 Seed.v24, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a25 : GoodTree := ⟨eval% page 128 Seed.v25, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a26 : GoodTree := ⟨eval% page 128 Seed.v26, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a27 : GoodTree := ⟨eval% page 128 Seed.v27, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a28 : GoodTree := ⟨eval% page 128 Seed.v28, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a29 : GoodTree := ⟨eval% page 128 Seed.v29, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a30 : GoodTree := ⟨eval% page 128 Seed.v30, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a31 : GoodTree := ⟨eval% page 128 Seed.v31, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a32 : GoodTree := ⟨eval% page 128 Seed.v32, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a33 : GoodTree := ⟨eval% page 128 Seed.v33, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a34 : GoodTree := ⟨eval% page 128 Seed.v34, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a35 : GoodTree := ⟨eval% page 128 Seed.v35, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a36 : GoodTree := ⟨eval% page 128 Seed.v36, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a37 : GoodTree := ⟨eval% page 128 Seed.v37, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a38 : GoodTree := ⟨eval% page 128 Seed.v38, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a39 : GoodTree := ⟨eval% page 128 Seed.v39, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a40 : GoodTree := ⟨eval% page 128 Seed.v40, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a41 : GoodTree := ⟨eval% page 128 Seed.v41, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a42 : GoodTree := ⟨eval% page 128 Seed.v42, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a43 : GoodTree := ⟨eval% page 128 Seed.v43, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a44 : GoodTree := ⟨eval% page 128 Seed.v44, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a45 : GoodTree := ⟨eval% page 128 Seed.v45, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a46 : GoodTree := ⟨eval% page 128 Seed.v46, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a47 : GoodTree := ⟨eval% page 128 Seed.v47, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a48 : GoodTree := ⟨eval% page 128 Seed.v48, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a49 : GoodTree := ⟨eval% page 128 Seed.v49, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a50 : GoodTree := ⟨eval% page 128 Seed.v50, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a51 : GoodTree := ⟨eval% page 128 Seed.v51, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a52 : GoodTree := ⟨eval% page 128 Seed.v52, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a53 : GoodTree := ⟨eval% page 128 Seed.v53, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a54 : GoodTree := ⟨eval% page 128 Seed.v54, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a55 : GoodTree := ⟨eval% page 128 Seed.v55, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a56 : GoodTree := ⟨eval% page 128 Seed.v56, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a57 : GoodTree := ⟨eval% page 128 Seed.v57, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a58 : GoodTree := ⟨eval% page 128 Seed.v58, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a59 : GoodTree := ⟨eval% page 128 Seed.v59, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a60 : GoodTree := ⟨eval% page 128 Seed.v60, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a61 : GoodTree := ⟨eval% page 128 Seed.v61, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a62 : GoodTree := ⟨eval% page 128 Seed.v62, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a63 : GoodTree := ⟨eval% page 128 Seed.v63, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a64 : GoodTree := ⟨eval% page 128 Seed.v64, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a65 : GoodTree := ⟨eval% page 128 Seed.v65, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a66 : GoodTree := ⟨eval% page 128 Seed.v66, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a67 : GoodTree := ⟨eval% page 128 Seed.v67, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a68 : GoodTree := ⟨eval% page 128 Seed.v68, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a69 : GoodTree := ⟨eval% page 128 Seed.v69, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a70 : GoodTree := ⟨eval% page 128 Seed.v70, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a71 : GoodTree := ⟨eval% page 128 Seed.v71, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a72 : GoodTree := ⟨eval% page 128 Seed.v72, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a73 : GoodTree := ⟨eval% page 128 Seed.v73, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a74 : GoodTree := ⟨eval% page 128 Seed.v74, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a75 : GoodTree := ⟨eval% page 128 Seed.v75, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a76 : GoodTree := ⟨eval% page 128 Seed.v76, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a77 : GoodTree := ⟨eval% page 128 Seed.v77, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a78 : GoodTree := ⟨eval% page 128 Seed.v78, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a79 : GoodTree := ⟨eval% page 128 Seed.v79, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a80 : GoodTree := ⟨eval% page 128 Seed.v80, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a81 : GoodTree := ⟨eval% page 128 Seed.v81, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a82 : GoodTree := ⟨eval% page 128 Seed.v82, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a83 : GoodTree := ⟨eval% page 128 Seed.v83, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a84 : GoodTree := ⟨eval% page 128 Seed.v84, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a85 : GoodTree := ⟨eval% page 128 Seed.v85, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a86 : GoodTree := ⟨eval% page 128 Seed.v86, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a87 : GoodTree := ⟨eval% page 128 Seed.v87, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a88 : GoodTree := ⟨eval% page 128 Seed.v88, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a89 : GoodTree := ⟨eval% page 128 Seed.v89, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a90 : GoodTree := ⟨eval% page 128 Seed.v90, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a91 : GoodTree := ⟨eval% page 128 Seed.v91, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a92 : GoodTree := ⟨eval% page 128 Seed.v92, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a93 : GoodTree := ⟨eval% page 128 Seed.v93, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a94 : GoodTree := ⟨eval% page 128 Seed.v94, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a95 : GoodTree := ⟨eval% page 128 Seed.v95, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a96 : GoodTree := ⟨eval% page 128 Seed.v96, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a97 : GoodTree := ⟨eval% page 128 Seed.v97, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a98 : GoodTree := ⟨eval% page 128 Seed.v98, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a99 : GoodTree := ⟨eval% page 128 Seed.v99, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a100 : GoodTree := ⟨eval% page 128 Seed.v100, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a101 : GoodTree := ⟨eval% page 128 Seed.v101, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a102 : GoodTree := ⟨eval% page 128 Seed.v102, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a103 : GoodTree := ⟨eval% page 128 Seed.v103, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a104 : GoodTree := ⟨eval% page 128 Seed.v104, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a105 : GoodTree := ⟨eval% page 128 Seed.v105, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a106 : GoodTree := ⟨eval% page 128 Seed.v106, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a107 : GoodTree := ⟨eval% page 128 Seed.v107, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a108 : GoodTree := ⟨eval% page 128 Seed.v108, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a109 : GoodTree := ⟨eval% page 128 Seed.v109, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a110 : GoodTree := ⟨eval% page 128 Seed.v110, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a111 : GoodTree := ⟨eval% page 128 Seed.v111, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a112 : GoodTree := ⟨eval% page 128 Seed.v112, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a113 : GoodTree := ⟨eval% page 128 Seed.v113, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a114 : GoodTree := ⟨eval% page 128 Seed.v114, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a115 : GoodTree := ⟨eval% page 128 Seed.v115, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a116 : GoodTree := ⟨eval% page 128 Seed.v116, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a117 : GoodTree := ⟨eval% page 128 Seed.v117, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a118 : GoodTree := ⟨eval% page 128 Seed.v118, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a119 : GoodTree := ⟨eval% page 128 Seed.v119, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a120 : GoodTree := ⟨eval% page 128 Seed.v120, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a121 : GoodTree := ⟨eval% page 128 Seed.v121, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a122 : GoodTree := ⟨eval% page 128 Seed.v122, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a123 : GoodTree := ⟨eval% page 128 Seed.v123, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a124 : GoodTree := ⟨eval% page 128 Seed.v124, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a125 : GoodTree := ⟨eval% page 128 Seed.v125, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a126 : GoodTree := ⟨eval% page 128 Seed.v126, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a127 : GoodTree := ⟨eval% page 128 Seed.v127, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a128 : GoodTree := ⟨eval% page 128 Seed.v128, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a129 : GoodTree := ⟨eval% page 128 Seed.v129, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a130 : GoodTree := ⟨eval% page 128 Seed.v130, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a131 : GoodTree := ⟨eval% page 128 Seed.v131, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a132 : GoodTree := ⟨eval% page 128 Seed.v132, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a133 : GoodTree := ⟨eval% page 128 Seed.v133, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a134 : GoodTree := ⟨eval% page 128 Seed.v134, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a135 : GoodTree := ⟨eval% page 128 Seed.v135, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a136 : GoodTree := ⟨eval% page 128 Seed.v136, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a137 : GoodTree := ⟨eval% page 128 Seed.v137, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a138 : GoodTree := ⟨eval% page 102 Seed.v138, by decide +kernel⟩
def ix : Index := (.fork 5189419771 ((.fork 167981287 ((.fork 15265003 ((.fork 1648033 ((.fork 286277 ((.fork 56827 ((.fork 13287 (.leaf a0) (.leaf a1))) ((.fork 149507 (.leaf a2) (.leaf a3))))) ((.fork 761623 ((.fork 488617 (.leaf a4) (.leaf a5))) ((.fork 1117301 (.leaf a6) (.leaf a7))))))) ((.fork 4950101 ((.fork 2956687 ((.fork 2290213 (.leaf a8) (.leaf a9))) ((.fork 3787363 (.leaf a10) (.leaf a11))))) ((.fork 8202379 ((.fork 6601543 (.leaf a12) (.leaf a13))) ((.fork 9995647 (.leaf a14) ((.fork 12415003 (.leaf a15) (.leaf a16))))))))))) ((.fork 54412543 ((.fork 29772761 ((.fork 21669217 ((.fork 18310351 (.leaf a17) (.leaf a18))) ((.fork 26169337 (.leaf a19) (.leaf a20))))) ((.fork 40262599 ((.fork 35135257 (.leaf a21) (.leaf a22))) ((.fork 47316263 (.leaf a23) (.leaf a24))))))) ((.fork 94493323 ((.fork 73225213 ((.fork 62548897 (.leaf a25) (.leaf a26))) ((.fork 80983169 (.leaf a27) (.leaf a28))))) ((.fork 116369537 ((.fork 104588569 (.leaf a29) (.leaf a30))) ((.fork 134208847 (.leaf a31) ((.fork 150338983 (.leaf a32) (.leaf a33))))))))))))) ((.fork 1031724523 ((.fork 416936851 ((.fork 270483007 ((.fork 213120137 ((.fork 193507393 (.leaf a34) (.leaf a35))) ((.fork 237915691 (.leaf a36) (.leaf a37))))) ((.fork 324559803 ((.fork 302905739 (.leaf a38) (.leaf a39))) ((.fork 374608029 (.leaf a40) (.leaf a41))))))) ((.fork 615807571 ((.fork 504044183 ((.fork 458580387 (.leaf a42) (.leaf a43))) ((.fork 567732481 (.leaf a44) (.leaf a45))))) ((.fork 762673543 ((.fork 670973209 (.leaf a46) (.leaf a47))) ((.fork 833742631 (.leaf a48) ((.fork 918516931 (.leaf a49) (.leaf a50))))))))))) ((.fork 2386543897 ((.fork 1525743337 ((.fork 1240999103 ((.fork 1145316761 (.leaf a51) (.leaf a52))) ((.fork 1344432427 (.leaf a53) (.leaf a54))))) ((.fork 1803606033 ((.fork 1615445707 (.leaf a55) (.leaf a56))) ((.fork 1998061531 (.leaf a57) ((.fork 2164254671 (.leaf a58) (.leaf a59))))))))) ((.fork 3411042751 ((.fork 2862770881 ((.fork 2559311443 (.leaf a60) (.leaf a61))) ((.fork 3154092541 (.leaf a62) (.leaf a63))))) ((.fork 4034650111 ((.fork 3695294181 (.leaf a64) (.leaf a65))) ((.fork 4436138939 (.leaf a66) ((.fork 4809654271 (.leaf a67) (.leaf a68))))))))))))))) ((.fork 186047640137 ((.fork 27018393859 ((.fork 10923436969 ((.fork 7672730041 ((.fork 6349029241 ((.fork 5803902107 (.leaf a69) (.leaf a70))) ((.fork 6974700749 (.leaf a71) (.leaf a72))))) ((.fork 9376688269 ((.fork 8386476789 (.leaf a73) (.leaf a74))) ((.fork 10131741007 (.leaf a75) (.leaf a76))))))) ((.fork 16129859401 ((.fork 13344595189 ((.fork 12461179141 (.leaf a77) (.leaf a78))) ((.fork 14566555963 (.leaf a79) (.leaf a80))))) ((.fork 19705607353 ((.fork 18159782059 (.leaf a81) (.leaf a82))) ((.fork 21680170481 (.leaf a83) ((.fork 24959344897 (.leaf a84) (.leaf a85))))))))))) ((.fork 72652676497 ((.fork 40915955127 ((.fork 33545905103 ((.fork 29762200129 (.leaf a86) (.leaf a87))) ((.fork 37782001613 (.leaf a88) (.leaf a89))))) ((.fork 51539607551 ((.fork 46971932599 (.leaf a90) (.leaf a91))) ((.fork 57256638217 (.leaf a92) ((.fork 64551264013 (.leaf a93) (.leaf a94))))))))) ((.fork 110116928959 ((.fork 88734859651 ((.fork 79450416127 (.leaf a95) (.leaf a96))) ((.fork 100913249791 (.leaf a97) (.leaf a98))))) ((.fork 134341695841 ((.fork 119160138511 (.leaf a99) (.leaf a100))) ((.fork 151168569347 (.leaf a101) ((.fork 163767185233 (.leaf a102) (.leaf a103))))))))))))) ((.fork 1849988433067 ((.fork 491010832769 ((.fork 300053238181 ((.fork 224947219971 ((.fork 205161604789 (.leaf a104) (.leaf a105))) ((.fork 266171969563 (.leaf a106) (.leaf a107))))) ((.fork 390666166559 ((.fork 329855925521 (.leaf a108) (.leaf a109))) ((.fork 423744241537 (.leaf a110) (.leaf a111))))))) ((.fork 824531427527 ((.fork 630586636447 ((.fork 549684503041 (.leaf a112) (.leaf a113))) ((.fork 714837327829 (.leaf a114) (.leaf a115))))) ((.fork 1107891766659 ((.fork 932009158929 (.leaf a116) (.leaf a117))) ((.fork 1280929085521 (.leaf a118) ((.fork 1597098688511 (.leaf a119) (.leaf a120))))))))))) ((.fork 14451843475141 ((.fork 4256806147873 ((.fork 2678088462337 ((.fork 2252803476067 (.leaf a121) (.leaf a122))) ((.fork 3415009002367 (.leaf a123) (.leaf a124))))) ((.fork 6614337796903 ((.fork 5045298211207 (.leaf a125) (.leaf a126))) ((.fork 8520132202657 (.leaf a127) ((.fork 11010552335347 (.leaf a128) (.leaf a129))))))))) ((.fork 68168903559331 ((.fork 28583703347233 ((.fork 21265258333171 (.leaf a130) (.leaf a131))) ((.fork 41188326685147 (.leaf a132) (.leaf a133))))) ((.fork 244061006005517 ((.fork 111744022123777 (.leaf a134) (.leaf a135))) ((.fork 614622151573603 (.leaf a136) ((.fork 3025297587306499 (.leaf a137) (.leaf a138))))))))))))))))
def pool (w : ℕ) := ix.seek w

theorem valid (w : ℕ) : (pool w).valid=true := Index.valid w ix

end BudgetWalk.Literal






/-! Subsets of reserves and their residual lists in the H4 walk. -/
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


/-! Check small groups independently and compose their actual H4 closures. -/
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


def ck0 : Key := ⟨1664,49,[1663, 991, 37, 43, 47, 1523]⟩
def cl0 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part0 : Market.Rebate.Parts := eval% proposeParts ck0 cl0
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed0 : Market.Rebate.Checked pool (cache cl0) part0 := verifyParts _ _
theorem done0 : Dead ck0.N ck0.t ck0.O := stitch ck0 cl0 part0 nilClosed passed0
def ck1 : Key := ⟨1524,42,[1523, 47, 43, 37, 13, 991]⟩
def cl1 : List Key := [ck0]
set_option maxRecDepth 131072 in
noncomputable def part1 : Market.Rebate.Parts := eval% proposeParts ck1 cl1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed1 : Market.Rebate.Checked pool (cache cl1) part1 := verifyParts _ _
theorem done1 : Dead ck1.N ck1.t ck1.O := stitch ck1 cl1 part1 (pushClosed done0 nilClosed) passed1
def ck2 : Key := ⟨1118,41,[1117, 127, 47, 37, 3, 991]⟩
def cl2 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part2 : Market.Rebate.Parts := eval% proposeParts ck2 cl2
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed2 : Market.Rebate.Checked pool (cache cl2) part2 := verifyParts _ _
theorem done2 : Dead ck2.N ck2.t ck2.O := stitch ck2 cl2 part2 nilClosed passed2
def ck3 : Key := ⟨992,40,[991, 3, 13, 37, 43, 47, 127]⟩
def cl3 : List Key := [ck1,ck2]
set_option maxRecDepth 131072 in
noncomputable def part3 : Market.Rebate.Parts := eval% proposeParts ck3 cl3
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed3 : Market.Rebate.Checked pool (cache cl3) part3 := verifyParts _ _
theorem done3 : Dead ck3.N ck3.t ck3.O := stitch ck3 cl3 part3 (pushClosed done1 (pushClosed done2 nilClosed)) passed3
def ck4 : Key := ⟨3968,54,[3967, 1663, 127, 47, 43, 3547]⟩
def cl4 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part4 : Market.Rebate.Parts := eval% proposeParts ck4 cl4
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed4 : Market.Rebate.Checked pool (cache cl4) part4 := verifyParts _ _
theorem done4 : Dead ck4.N ck4.t ck4.O := stitch ck4 cl4 part4 nilClosed passed4
def ck5 : Key := ⟨992,43,[991, 127, 47, 43, 13, 887]⟩
def cl5 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part5 : Market.Rebate.Parts := eval% proposeParts ck5 cl5
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed5 : Market.Rebate.Checked pool (cache cl5) part5 := verifyParts _ _
theorem done5 : Dead ck5.N ck5.t ck5.O := stitch ck5 cl5 part5 nilClosed passed5
def ck6 : Key := ⟨262112,76,[262111, 761, 13, 37, 43, 47, 991, 131071]⟩
def cl6 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part6 : Market.Rebate.Parts := eval% proposeParts ck6 cl6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed6 : Market.Rebate.Checked pool (cache cl6) part6 := verifyParts _ _
theorem done6 : Dead ck6.N ck6.t ck6.O := stitch ck6 cl6 part6 nilClosed passed6
def ck7 : Key := ⟨992,41,[991, 47, 43, 37, 13, 761]⟩
def cl7 : List Key := [ck6]
set_option maxRecDepth 131072 in
noncomputable def part7 : Market.Rebate.Parts := eval% proposeParts ck7 cl7
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed7 : Market.Rebate.Checked pool (cache cl7) part7 := verifyParts _ _
theorem done7 : Dead ck7.N ck7.t ck7.O := stitch ck7 cl7 part7 (pushClosed done6 nilClosed) passed7
def ck8 : Key := ⟨762,36,[761, 13, 31, 37, 43, 47]⟩
def cl8 : List Key := [ck7]
set_option maxRecDepth 131072 in
noncomputable def part8 : Market.Rebate.Parts := eval% proposeParts ck8 cl8
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed8 : Market.Rebate.Checked pool (cache cl8) part8 := verifyParts _ _
theorem done8 : Dead ck8.N ck8.t ck8.O := stitch ck8 cl8 part8 (pushClosed done7 nilClosed) passed8
def ck9 : Key := ⟨15392,86,[15391, 7933, 6007, 127, 5503, 6143, 8191]⟩
def cl9 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part9 : Market.Rebate.Parts := eval% proposeParts ck9 cl9
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed9 : Market.Rebate.Checked pool (cache cl9) part9 := verifyParts _ _
theorem done9 : Dead ck9.N ck9.t ck9.O := stitch ck9 cl9 part9 nilClosed passed9
def ck10 : Key := ⟨9398,82,[9397, 7933, 6007, 13, 5503, 6143, 8191]⟩
def cl10 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part10 : Market.Rebate.Parts := eval% proposeParts ck10 cl10
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed10 : Market.Rebate.Checked pool (cache cl10) part10 := verifyParts _ _
theorem done10 : Dead ck10.N ck10.t ck10.O := stitch ck10 cl10 part10 nilClosed passed10
def ck11 : Key := ⟨7934,68,[7933, 6007, 127, 37, 13, 5503, 6143]⟩
def cl11 : List Key := [ck9,ck10]
set_option maxRecDepth 131072 in
noncomputable def part11 : Market.Rebate.Parts := eval% proposeParts ck11 cl11
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed11 : Market.Rebate.Checked pool (cache cl11) part11 := verifyParts _ _
theorem done11 : Dead ck11.N ck11.t ck11.O := stitch ck11 cl11 part11 (pushClosed done9 (pushClosed done10 nilClosed)) passed11
def ck12 : Key := ⟨3968,46,[3967, 127, 43, 37, 13, 3, 751]⟩
def cl12 : List Key := [ck11]
set_option maxRecDepth 131072 in
noncomputable def part12 : Market.Rebate.Parts := eval% proposeParts ck12 cl12
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed12 : Market.Rebate.Checked pool (cache cl12) part12 := verifyParts _ _
theorem done12 : Dead ck12.N ck12.t ck12.O := stitch ck12 cl12 part12 (pushClosed done11 nilClosed) passed12
def ck13 : Key := ⟨6144,65,[6143, 3967, 751, 37, 3301, 5503]⟩
def cl13 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part13 : Market.Rebate.Parts := eval% proposeParts ck13 cl13
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed13 : Market.Rebate.Checked pool (cache cl13) part13 := verifyParts _ _
theorem done13 : Dead ck13.N ck13.t ck13.O := stitch ck13 cl13 part13 nilClosed passed13
def ck14 : Key := ⟨5504,54,[5503, 3301, 37, 3, 751, 3967]⟩
def cl14 : List Key := [ck13]
set_option maxRecDepth 131072 in
noncomputable def part14 : Market.Rebate.Parts := eval% proposeParts ck14 cl14
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed14 : Market.Rebate.Checked pool (cache cl14) part14 := verifyParts _ _
theorem done14 : Dead ck14.N ck14.t ck14.O := stitch ck14 cl14 part14 (pushClosed done13 nilClosed) passed14
def ck15 : Key := ⟨3302,40,[3301, 43, 37, 31, 3, 751]⟩
def cl15 : List Key := [ck14]
set_option maxRecDepth 131072 in
noncomputable def part15 : Market.Rebate.Parts := eval% proposeParts ck15 cl15
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed15 : Market.Rebate.Checked pool (cache cl15) part15 := verifyParts _ _
theorem done15 : Dead ck15.N ck15.t ck15.O := stitch ck15 cl15 part15 (pushClosed done14 nilClosed) passed15
def ck16 : Key := ⟨16382,75,[16381, 6143, 3967, 13, 127, 3181, 6007]⟩
def cl16 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part16 : Market.Rebate.Parts := eval% proposeParts ck16 cl16
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed16 : Market.Rebate.Checked pool (cache cl16) part16 := verifyParts _ _
theorem done16 : Dead ck16.N ck16.t ck16.O := stitch ck16 cl16 part16 nilClosed passed16
def ck17 : Key := ⟨6144,61,[6143, 3967, 13, 127, 3181, 6007]⟩
def cl17 : List Key := [ck16]
set_option maxRecDepth 131072 in
noncomputable def part17 : Market.Rebate.Parts := eval% proposeParts ck17 cl17
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed17 : Market.Rebate.Checked pool (cache cl17) part17 := verifyParts _ _
theorem done17 : Dead ck17.N ck17.t ck17.O := stitch ck17 cl17 part17 (pushClosed done16 nilClosed) passed17
def ck18 : Key := ⟨6008,50,[6007, 3181, 127, 13, 3, 3967]⟩
def cl18 : List Key := [ck17]
set_option maxRecDepth 131072 in
noncomputable def part18 : Market.Rebate.Parts := eval% proposeParts ck18 cl18
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed18 : Market.Rebate.Checked pool (cache cl18) part18 := verifyParts _ _
theorem done18 : Dead ck18.N ck18.t ck18.O := stitch ck18 cl18 part18 (pushClosed done17 nilClosed) passed18
def ck19 : Key := ⟨16382,67,[16381, 6361, 3301, 751, 31, 6143]⟩
def cl19 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part19 : Market.Rebate.Parts := eval% proposeParts ck19 cl19
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed19 : Market.Rebate.Checked pool (cache cl19) part19 := verifyParts _ _
theorem done19 : Dead ck19.N ck19.t ck19.O := stitch ck19 cl19 part19 nilClosed passed19
def ck20 : Key := ⟨6362,53,[6361, 3301, 751, 31, 6143]⟩
def cl20 : List Key := [ck19]
set_option maxRecDepth 131072 in
noncomputable def part20 : Market.Rebate.Parts := eval% proposeParts ck20 cl20
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed20 : Market.Rebate.Checked pool (cache cl20) part20 := verifyParts _ _
theorem done20 : Dead ck20.N ck20.t ck20.O := stitch ck20 cl20 part20 (pushClosed done19 nilClosed) passed20
def ck21 : Key := ⟨16382,59,[16381, 6361, 3301, 3, 31, 6007]⟩
def cl21 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part21 : Market.Rebate.Parts := eval% proposeParts ck21 cl21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed21 : Market.Rebate.Checked pool (cache cl21) part21 := verifyParts _ _
theorem done21 : Dead ck21.N ck21.t ck21.O := stitch ck21 cl21 part21 nilClosed passed21
def ck22 : Key := ⟨6144,55,[6143, 3301, 31, 3181, 6007]⟩
def cl22 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part22 : Market.Rebate.Parts := eval% proposeParts ck22 cl22
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed22 : Market.Rebate.Checked pool (cache cl22) part22 := verifyParts _ _
theorem done22 : Dead ck22.N ck22.t ck22.O := stitch ck22 cl22 part22 nilClosed passed22
def ck23 : Key := ⟨6008,44,[6007, 3181, 31, 3, 3301]⟩
def cl23 : List Key := [ck21,ck22]
set_option maxRecDepth 131072 in
noncomputable def part23 : Market.Rebate.Parts := eval% proposeParts ck23 cl23
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed23 : Market.Rebate.Checked pool (cache cl23) part23 := verifyParts _ _
theorem done23 : Dead ck23.N ck23.t ck23.O := stitch ck23 cl23 part23 (pushClosed done21 (pushClosed done22 nilClosed)) passed23
def ck24 : Key := ⟨7934,49,[7933, 3301, 751, 3, 3181]⟩
def cl24 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part24 : Market.Rebate.Parts := eval% proposeParts ck24 cl24
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed24 : Market.Rebate.Checked pool (cache cl24) part24 := verifyParts _ _
theorem done24 : Dead ck24.N ck24.t ck24.O := stitch ck24 cl24 part24 nilClosed passed24
def ck25 : Key := ⟨6008,51,[6007, 3301, 3, 3181, 3967]⟩
def cl25 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part25 : Market.Rebate.Parts := eval% proposeParts ck25 cl25
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed25 : Market.Rebate.Checked pool (cache cl25) part25 := verifyParts _ _
theorem done25 : Dead ck25.N ck25.t ck25.O := stitch ck25 cl25 part25 nilClosed passed25
def ck26 : Key := ⟨3968,48,[3967, 3181, 3, 751, 3301]⟩
def cl26 : List Key := [ck24,ck25]
set_option maxRecDepth 131072 in
noncomputable def part26 : Market.Rebate.Parts := eval% proposeParts ck26 cl26
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed26 : Market.Rebate.Checked pool (cache cl26) part26 := verifyParts _ _
theorem done26 : Dead ck26.N ck26.t ck26.O := stitch ck26 cl26 part26 (pushClosed done24 (pushClosed done25 nilClosed)) passed26
def ck27 : Key := ⟨3302,41,[3301, 751, 3, 31, 3181]⟩
def cl27 : List Key := [ck20,ck23,ck26]
set_option maxRecDepth 131072 in
noncomputable def part27 : Market.Rebate.Parts := eval% proposeParts ck27 cl27
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed27 : Market.Rebate.Checked pool (cache cl27) part27 := verifyParts _ _
theorem done27 : Dead ck27.N ck27.t ck27.O := stitch ck27 cl27 part27 (pushClosed done20 (pushClosed done23 (pushClosed done26 nilClosed))) passed27
def ck28 : Key := ⟨3182,40,[3181, 127, 31, 13, 3, 751]⟩
def cl28 : List Key := [ck18,ck27]
set_option maxRecDepth 131072 in
noncomputable def part28 : Market.Rebate.Parts := eval% proposeParts ck28 cl28
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed28 : Market.Rebate.Checked pool (cache cl28) part28 := verifyParts _ _
theorem done28 : Dead ck28.N ck28.t ck28.O := stitch ck28 cl28 part28 (pushClosed done18 (pushClosed done27 nilClosed)) passed28
def ck29 : Key := ⟨2294,40,[2293, 127, 43, 13, 3, 751]⟩
def cl29 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part29 : Market.Rebate.Parts := eval% proposeParts ck29 cl29
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed29 : Market.Rebate.Checked pool (cache cl29) part29 := verifyParts _ _
theorem done29 : Dead ck29.N ck29.t ck29.O := stitch ck29 cl29 part29 nilClosed passed29
def ck30 : Key := ⟨3848,46,[3847, 751, 31, 127, 2063]⟩
def cl30 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part30 : Market.Rebate.Parts := eval% proposeParts ck30 cl30
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed30 : Market.Rebate.Checked pool (cache cl30) part30 := verifyParts _ _
theorem done30 : Dead ck30.N ck30.t ck30.O := stitch ck30 cl30 part30 nilClosed passed30
def ck31 : Key := ⟨3302,44,[3301, 751, 31, 37, 2063]⟩
def cl31 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part31 : Market.Rebate.Parts := eval% proposeParts ck31 cl31
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed31 : Market.Rebate.Checked pool (cache cl31) part31 := verifyParts _ _
theorem done31 : Dead ck31.N ck31.t ck31.O := stitch ck31 cl31 part31 nilClosed passed31
def ck32 : Key := ⟨2294,44,[2293, 751, 13, 127, 2063]⟩
def cl32 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part32 : Market.Rebate.Parts := eval% proposeParts ck32 cl32
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed32 : Market.Rebate.Checked pool (cache cl32) part32 := verifyParts _ _
theorem done32 : Dead ck32.N ck32.t ck32.O := stitch ck32 cl32 part32 nilClosed passed32
def ck33 : Key := ⟨2064,43,[2063, 127, 37, 31, 13, 751]⟩
def cl33 : List Key := [ck30,ck31,ck32]
set_option maxRecDepth 131072 in
noncomputable def part33 : Market.Rebate.Parts := eval% proposeParts ck33 cl33
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed33 : Market.Rebate.Checked pool (cache cl33) part33 := verifyParts _ _
theorem done33 : Dead ck33.N ck33.t ck33.O := stitch ck33 cl33 part33 (pushClosed done30 (pushClosed done31 (pushClosed done32 nilClosed))) passed33
def ck34 : Key := ⟨9621944,133,[9621943, 4194271, 524287, 6007, 3, 43, 1663, 16381, 8126431]⟩
def cl34 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part34 : Market.Rebate.Parts := eval% proposeParts ck34 cl34
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed34 : Market.Rebate.Checked pool (cache cl34) part34 := verifyParts _ _
theorem done34 : Dead ck34.N ck34.t ck34.O := stitch ck34 cl34 part34 nilClosed passed34
def ck35 : Key := ⟨3405824,131,[3405823, 524287, 6007, 3, 43, 16381, 131071, 253951, 1202743]⟩
def cl35 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part35 : Market.Rebate.Parts := eval% proposeParts ck35 cl35
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed35 : Market.Rebate.Checked pool (cache cl35) part35 := verifyParts _ _
theorem done35 : Dead ck35.N ck35.t ck35.O := stitch ck35 cl35 part35 nilClosed passed35
def ck36 : Key := ⟨3405824,129,[3405823, 150343, 6007, 3, 43, 16381, 131071, 253951, 1048573]⟩
def cl36 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part36 : Market.Rebate.Parts := eval% proposeParts ck36 cl36
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed36 : Market.Rebate.Checked pool (cache cl36) part36 := verifyParts _ _
theorem done36 : Dead ck36.N ck36.t ck36.O := stitch ck36 cl36 part36 nilClosed passed36
def ck37 : Key := ⟨2288288,123,[2288287, 150343, 6007, 3, 16381, 131071, 253951, 1048573]⟩
def cl37 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part37 : Market.Rebate.Parts := eval% proposeParts ck37 cl37
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed37 : Market.Rebate.Checked pool (cache cl37) part37 := verifyParts _ _
theorem done37 : Dead ck37.N ck37.t ck37.O := stitch ck37 cl37 part37 nilClosed passed37
def ck38 : Key := ⟨1048574,118,[1048573, 253951, 131071, 16381, 1663, 43, 3, 6007, 150343]⟩
def cl38 : List Key := [ck36,ck37]
set_option maxRecDepth 131072 in
noncomputable def part38 : Market.Rebate.Parts := eval% proposeParts ck38 cl38
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed38 : Market.Rebate.Checked pool (cache cl38) part38 := verifyParts _ _
theorem done38 : Dead ck38.N ck38.t ck38.O := stitch ck38 cl38 part38 (pushClosed done36 (pushClosed done37 nilClosed)) passed38
def ck39 : Key := ⟨786432,135,[786431, 253951, 131071, 16381, 1663, 43, 6007, 150343, 524287]⟩
def cl39 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part39 : Market.Rebate.Parts := eval% proposeParts ck39 cl39
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed39 : Market.Rebate.Checked pool (cache cl39) part39 := verifyParts _ _
theorem done39 : Dead ck39.N ck39.t ck39.O := stitch ck39 cl39 part39 nilClosed passed39
def ck40 : Key := ⟨524288,117,[524287, 150343, 6007, 3, 43, 1663, 16381, 131071, 253951]⟩
def cl40 : List Key := [ck34,ck35,ck38,ck39]
set_option maxRecDepth 131072 in
noncomputable def part40 : Market.Rebate.Parts := eval% proposeParts ck40 cl40
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed40 : Market.Rebate.Checked pool (cache cl40) part40 := verifyParts _ _
theorem done40 : Dead ck40.N ck40.t ck40.O := stitch ck40 cl40 part40 (pushClosed done34 (pushClosed done35 (pushClosed done38 (pushClosed done39 nilClosed)))) passed40
def ck41 : Key := ⟨9398,63,[9397, 6007, 3, 31, 43, 1663, 8191]⟩
def cl41 : List Key := [ck40]
set_option maxRecDepth 131072 in
noncomputable def part41 : Market.Rebate.Parts := eval% proposeParts ck41 cl41
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed41 : Market.Rebate.Checked pool (cache cl41) part41 := verifyParts _ _
theorem done41 : Dead ck41.N ck41.t ck41.O := stitch ck41 cl41 part41 (pushClosed done40 nilClosed) passed41
def ck42 : Key := ⟨63488,85,[63487, 6007, 37, 43, 127, 1663, 6143, 16381]⟩
def cl42 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part42 : Market.Rebate.Parts := eval% proposeParts ck42 cl42
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed42 : Market.Rebate.Checked pool (cache cl42) part42 := verifyParts _ _
theorem done42 : Dead ck42.N ck42.t ck42.O := stitch ck42 cl42 part42 nilClosed passed42
def ck43 : Key := ⟨16382,74,[16381, 6143, 1663, 127, 43, 37, 31, 6007]⟩
def cl43 : List Key := [ck42]
set_option maxRecDepth 131072 in
noncomputable def part43 : Market.Rebate.Parts := eval% proposeParts ck43 cl43
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed43 : Market.Rebate.Checked pool (cache cl43) part43 := verifyParts _ _
theorem done43 : Dead ck43.N ck43.t ck43.O := stitch ck43 cl43 part43 (pushClosed done42 nilClosed) passed43
def ck44 : Key := ⟨6144,60,[6143, 1663, 127, 43, 37, 31, 6007]⟩
def cl44 : List Key := [ck43]
set_option maxRecDepth 131072 in
noncomputable def part44 : Market.Rebate.Parts := eval% proposeParts ck44 cl44
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed44 : Market.Rebate.Checked pool (cache cl44) part44 := verifyParts _ _
theorem done44 : Dead ck44.N ck44.t ck44.O := stitch ck44 cl44 part44 (pushClosed done43 nilClosed) passed44
def ck45 : Key := ⟨7104,59,[7103, 1663, 127, 31, 751, 5503]⟩
def cl45 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part45 : Market.Rebate.Parts := eval% proposeParts ck45 cl45
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed45 : Market.Rebate.Checked pool (cache cl45) part45 := verifyParts _ _
theorem done45 : Dead ck45.N ck45.t ck45.O := stitch ck45 cl45 part45 nilClosed passed45
def ck46 : Key := ⟨186248,99,[186247, 24571, 1663, 127, 37, 5503, 8191, 131071]⟩
def cl46 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part46 : Market.Rebate.Parts := eval% proposeParts ck46 cl46
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed46 : Market.Rebate.Checked pool (cache cl46) part46 := verifyParts _ _
theorem done46 : Dead ck46.N ck46.t ck46.O := stitch ck46 cl46 part46 nilClosed passed46
def ck47 : Key := ⟨63488,90,[63487, 8191, 5503, 751, 37, 127, 1663, 24571]⟩
def cl47 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part47 : Market.Rebate.Parts := eval% proposeParts ck47 cl47
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed47 : Market.Rebate.Checked pool (cache cl47) part47 := verifyParts _ _
theorem done47 : Dead ck47.N ck47.t ck47.O := stitch ck47 cl47 part47 nilClosed passed47
def ck48 : Key := ⟨24572,79,[24571, 1663, 127, 37, 31, 751, 5503, 8191]⟩
def cl48 : List Key := [ck46,ck47]
set_option maxRecDepth 131072 in
noncomputable def part48 : Market.Rebate.Parts := eval% proposeParts ck48 cl48
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed48 : Market.Rebate.Checked pool (cache cl48) part48 := verifyParts _ _
theorem done48 : Dead ck48.N ck48.t ck48.O := stitch ck48 cl48 part48 (pushClosed done46 (pushClosed done47 nilClosed)) passed48
def ck49 : Key := ⟨8192,77,[8191, 5503, 751, 31, 37, 127, 1663, 6143]⟩
def cl49 : List Key := [ck48]
set_option maxRecDepth 131072 in
noncomputable def part49 : Market.Rebate.Parts := eval% proposeParts ck49 cl49
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed49 : Market.Rebate.Checked pool (cache cl49) part49 := verifyParts _ _
theorem done49 : Dead ck49.N ck49.t ck49.O := stitch ck49 cl49 part49 (pushClosed done48 nilClosed) passed49
def ck50 : Key := ⟨1048574,129,[1048573, 524221, 253951, 75181, 5503, 3, 1663, 6007, 131071]⟩
def cl50 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part50 : Market.Rebate.Parts := eval% proposeParts ck50 cl50
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed50 : Market.Rebate.Checked pool (cache cl50) part50 := verifyParts _ _
theorem done50 : Dead ck50.N ck50.t ck50.O := stitch ck50 cl50 part50 nilClosed passed50
def ck51 : Key := ⟨524222,109,[524221, 253951, 75181, 5503, 3, 1663, 6007, 131071]⟩
def cl51 : List Key := [ck50]
set_option maxRecDepth 131072 in
noncomputable def part51 : Market.Rebate.Parts := eval% proposeParts ck51 cl51
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed51 : Market.Rebate.Checked pool (cache cl51) part51 := verifyParts _ _
theorem done51 : Dead ck51.N ck51.t ck51.O := stitch ck51 cl51 part51 (pushClosed done50 nilClosed) passed51
def ck52 : Key := ⟨196584,93,[196583, 75181, 5503, 31, 1663, 6007, 131071]⟩
def cl52 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part52 : Market.Rebate.Parts := eval% proposeParts ck52 cl52
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed52 : Market.Rebate.Checked pool (cache cl52) part52 := verifyParts _ _
theorem done52 : Dead ck52.N ck52.t ck52.O := stitch ck52 cl52 part52 nilClosed passed52
def ck53 : Key := ⟨144168,93,[144167, 75181, 8191, 5503, 31, 1663, 131071]⟩
def cl53 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part53 : Market.Rebate.Parts := eval% proposeParts ck53 cl53
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed53 : Market.Rebate.Checked pool (cache cl53) part53 := verifyParts _ _
theorem done53 : Dead ck53.N ck53.t ck53.O := stitch ck53 cl53 part53 nilClosed passed53
def ck54 : Key := ⟨131072,90,[131071, 6007, 1663, 31, 3, 5503, 8191, 75181]⟩
def cl54 : List Key := [ck51,ck52,ck53]
set_option maxRecDepth 131072 in
noncomputable def part54 : Market.Rebate.Parts := eval% proposeParts ck54 cl54
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed54 : Market.Rebate.Checked pool (cache cl54) part54 := verifyParts _ _
theorem done54 : Dead ck54.N ck54.t ck54.O := stitch ck54 cl54 part54 (pushClosed done51 (pushClosed done52 (pushClosed done53 nilClosed))) passed54
def ck55 : Key := ⟨8192,69,[8191, 5503, 3, 31, 37, 127, 1663, 6007]⟩
def cl55 : List Key := [ck54]
set_option maxRecDepth 131072 in
noncomputable def part55 : Market.Rebate.Parts := eval% proposeParts ck55 cl55
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed55 : Market.Rebate.Checked pool (cache cl55) part55 := verifyParts _ _
theorem done55 : Dead ck55.N ck55.t ck55.O := stitch ck55 cl55 part55 (pushClosed done54 nilClosed) passed55
def ck56 : Key := ⟨6008,56,[6007, 1663, 127, 37, 31, 3, 5503]⟩
def cl56 : List Key := [ck55]
set_option maxRecDepth 131072 in
noncomputable def part56 : Market.Rebate.Parts := eval% proposeParts ck56 cl56
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed56 : Market.Rebate.Checked pool (cache cl56) part56 := verifyParts _ _
theorem done56 : Dead ck56.N ck56.t ck56.O := stitch ck56 cl56 part56 (pushClosed done55 nilClosed) passed56
def ck57 : Key := ⟨5504,53,[5503, 751, 3, 31, 37, 127, 1663]⟩
def cl57 : List Key := [ck45,ck49,ck56]
set_option maxRecDepth 131072 in
noncomputable def part57 : Market.Rebate.Parts := eval% proposeParts ck57 cl57
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed57 : Market.Rebate.Checked pool (cache cl57) part57 := verifyParts _ _
theorem done57 : Dead ck57.N ck57.t ck57.O := stitch ck57 cl57 part57 (pushClosed done45 (pushClosed done49 (pushClosed done56 nilClosed))) passed57
def ck58 : Key := ⟨4128,51,[4127, 751, 31, 37, 127, 1663]⟩
def cl58 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part58 : Market.Rebate.Parts := eval% proposeParts ck58 cl58
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed58 : Market.Rebate.Checked pool (cache cl58) part58 := verifyParts _ _
theorem done58 : Dead ck58.N ck58.t ck58.O := stitch ck58 cl58 part58 nilClosed passed58
def ck59 : Key := ⟨9012,68,[9011, 3967, 37, 43, 127, 1663, 8191]⟩
def cl59 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part59 : Market.Rebate.Parts := eval% proposeParts ck59 cl59
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed59 : Market.Rebate.Checked pool (cache cl59) part59 := verifyParts _ _
theorem done59 : Dead ck59.N ck59.t ck59.O := stitch ck59 cl59 part59 nilClosed passed59
def ck60 : Key := ⟨699008,114,[699007, 380777, 1663, 37, 751, 8191, 131071, 524287]⟩
def cl60 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part60 : Market.Rebate.Parts := eval% proposeParts ck60 cl60
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed60 : Market.Rebate.Checked pool (cache cl60) part60 := verifyParts _ _
theorem done60 : Dead ck60.N ck60.t ck60.O := stitch ck60 cl60 part60 nilClosed passed60
def ck61 : Key := ⟨380778,88,[380777, 1663, 127, 43, 37, 751, 8191, 131071]⟩
def cl61 : List Key := [ck60]
set_option maxRecDepth 131072 in
noncomputable def part61 : Market.Rebate.Parts := eval% proposeParts ck61 cl61
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed61 : Market.Rebate.Checked pool (cache cl61) part61 := verifyParts _ _
theorem done61 : Dead ck61.N ck61.t ck61.O := stitch ck61 cl61 part61 (pushClosed done60 nilClosed) passed61
def ck62 : Key := ⟨262128,91,[262127, 63463, 1663, 37, 751, 8191, 131071]⟩
def cl62 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part62 : Market.Rebate.Parts := eval% proposeParts ck62 cl62
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed62 : Market.Rebate.Checked pool (cache cl62) part62 := verifyParts _ _
theorem done62 : Dead ck62.N ck62.t ck62.O := stitch ck62 cl62 part62 nilClosed passed62
def ck63 : Key := ⟨33554168,133,[33554167, 3, 37, 43, 127, 1663, 63463, 262111, 1048573, 6152191]⟩
def cl63 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part63 : Market.Rebate.Parts := eval% proposeParts ck63 cl63
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed63 : Market.Rebate.Checked pool (cache cl63) part63 := verifyParts _ _
theorem done63 : Dead ck63.N ck63.t ck63.O := stitch ck63 cl63 part63 nilClosed passed63
def ck64 : Key := ⟨18785048,133,[18785047, 4194271, 3, 43, 127, 1663, 262111, 1048573, 6152191]⟩
def cl64 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part64 : Market.Rebate.Parts := eval% proposeParts ck64 cl64
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed64 : Market.Rebate.Checked pool (cache cl64) part64 := verifyParts _ _
theorem done64 : Dead ck64.N ck64.t ck64.O := stitch ck64 cl64 part64 nilClosed passed64
def ck65 : Key := ⟨4696262,118,[4696261, 1048573, 262111, 1663, 127, 43, 3, 751, 4194271]⟩
def cl65 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part65 : Market.Rebate.Parts := eval% proposeParts ck65 cl65
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed65 : Market.Rebate.Checked pool (cache cl65) part65 := verifyParts _ _
theorem done65 : Dead ck65.N ck65.t ck65.O := stitch ck65 cl65 part65 nilClosed passed65
def ck66 : Key := ⟨4194272,117,[4194271, 751, 3, 37, 43, 127, 1663, 63463, 262111, 1048573]⟩
def cl66 : List Key := [ck63,ck64,ck65]
set_option maxRecDepth 131072 in
noncomputable def part66 : Market.Rebate.Parts := eval% proposeParts ck66 cl66
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed66 : Market.Rebate.Checked pool (cache cl66) part66 := verifyParts _ _
theorem done66 : Dead ck66.N ck66.t ck66.O := stitch ck66 cl66 part66 (pushClosed done63 (pushClosed done64 (pushClosed done65 nilClosed))) passed66
def ck67 : Key := ⟨3405824,123,[3405823, 131071, 751, 3, 37, 43, 127, 63463, 262111, 1048573]⟩
def cl67 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part67 : Market.Rebate.Parts := eval% proposeParts ck67 cl67
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed67 : Market.Rebate.Checked pool (cache cl67) part67 := verifyParts _ _
theorem done67 : Dead ck67.N ck67.t ck67.O := stitch ck67 cl67 part67 nilClosed passed67
def ck68 : Key := ⟨2953488,116,[2953487, 131071, 751, 43, 127, 63463, 262111, 1048573]⟩
def cl68 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part68 : Market.Rebate.Parts := eval% proposeParts ck68 cl68
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed68 : Market.Rebate.Checked pool (cache cl68) part68 := verifyParts _ _
theorem done68 : Dead ck68.N ck68.t ck68.O := stitch ck68 cl68 part68 nilClosed passed68
def ck69 : Key := ⟨2288288,117,[2288287, 131071, 751, 3, 37, 127, 63463, 262111, 1048573]⟩
def cl69 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part69 : Market.Rebate.Parts := eval% proposeParts ck69 cl69
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed69 : Market.Rebate.Checked pool (cache cl69) part69 := verifyParts _ _
theorem done69 : Dead ck69.N ck69.t ck69.O := stitch ck69 cl69 part69 nilClosed passed69
def ck70 : Key := ⟨2097024,119,[2097023, 131071, 751, 37, 1663, 63463, 262111, 1048573]⟩
def cl70 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part70 : Market.Rebate.Parts := eval% proposeParts ck70 cl70
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed70 : Market.Rebate.Checked pool (cache cl70) part70 := verifyParts _ _
theorem done70 : Dead ck70.N ck70.t ck70.O := stitch ck70 cl70 part70 nilClosed passed70
def ck71 : Key := ⟨1048574,112,[1048573, 262111, 63463, 1663, 127, 43, 37, 3, 751, 131071]⟩
def cl71 : List Key := [ck66,ck67,ck68,ck69,ck70]
set_option maxRecDepth 131072 in
noncomputable def part71 : Market.Rebate.Parts := eval% proposeParts ck71 cl71
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed71 : Market.Rebate.Checked pool (cache cl71) part71 := verifyParts _ _
theorem done71 : Dead ck71.N ck71.t ck71.O := stitch ck71 cl71 part71 (pushClosed done66 (pushClosed done67 (pushClosed done68 (pushClosed done69 (pushClosed done70 nilClosed))))) passed71
def ck72 : Key := ⟨524288,111,[524287, 131071, 751, 3, 37, 43, 127, 1663, 63463, 262111]⟩
def cl72 : List Key := [ck71]
set_option maxRecDepth 131072 in
noncomputable def part72 : Market.Rebate.Parts := eval% proposeParts ck72 cl72
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed72 : Market.Rebate.Checked pool (cache cl72) part72 := verifyParts _ _
theorem done72 : Dead ck72.N ck72.t ck72.O := stitch ck72 cl72 part72 (pushClosed done71 nilClosed) passed72
def ck73 : Key := ⟨262112,92,[262111, 63463, 1663, 127, 43, 37, 3, 751, 131071]⟩
def cl73 : List Key := [ck72]
set_option maxRecDepth 131072 in
noncomputable def part73 : Market.Rebate.Parts := eval% proposeParts ck73 cl73
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed73 : Market.Rebate.Checked pool (cache cl73) part73 := verifyParts _ _
theorem done73 : Dead ck73.N ck73.t ck73.O := stitch ck73 cl73 part73 (pushClosed done72 nilClosed) passed73
def ck74 : Key := ⟨196584,90,[196583, 63463, 1663, 127, 43, 37, 751, 131071]⟩
def cl74 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part74 : Market.Rebate.Parts := eval% proposeParts ck74 cl74
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed74 : Market.Rebate.Checked pool (cache cl74) part74 := verifyParts _ _
theorem done74 : Dead ck74.N ck74.t ck74.O := stitch ck74 cl74 part74 nilClosed passed74
def ck75 : Key := ⟨195072,96,[195071, 63463, 1663, 43, 37, 751, 8191, 131071]⟩
def cl75 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part75 : Market.Rebate.Parts := eval% proposeParts ck75 cl75
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed75 : Market.Rebate.Checked pool (cache cl75) part75 := verifyParts _ _
theorem done75 : Dead ck75.N ck75.t ck75.O := stitch ck75 cl75 part75 nilClosed passed75
def ck76 : Key := ⟨193758,88,[193757, 63463, 1663, 127, 37, 8191, 131071]⟩
def cl76 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part76 : Market.Rebate.Parts := eval% proposeParts ck76 cl76
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed76 : Market.Rebate.Checked pool (cache cl76) part76 := verifyParts _ _
theorem done76 : Dead ck76.N ck76.t ck76.O := stitch ck76 cl76 part76 nilClosed passed76
def ck77 : Key := ⟨190754,88,[190753, 63463, 1663, 43, 37, 3, 8191, 131071]⟩
def cl77 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part77 : Market.Rebate.Parts := eval% proposeParts ck77 cl77
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed77 : Market.Rebate.Checked pool (cache cl77) part77 := verifyParts _ _
theorem done77 : Dead ck77.N ck77.t ck77.O := stitch ck77 cl77 part77 nilClosed passed77
def ck78 : Key := ⟨131072,87,[131071, 8191, 751, 3, 37, 43, 127, 1663, 63463]⟩
def cl78 : List Key := [ck61,ck62,ck73,ck74,ck75,ck76,ck77]
set_option maxRecDepth 131072 in
noncomputable def part78 : Market.Rebate.Parts := eval% proposeParts ck78 cl78
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed78 : Market.Rebate.Checked pool (cache cl78) part78 := verifyParts _ _
theorem done78 : Dead ck78.N ck78.t ck78.O := stitch ck78 cl78 part78 (pushClosed done61 (pushClosed done62 (pushClosed done73 (pushClosed done74 (pushClosed done75 (pushClosed done76 (pushClosed done77 nilClosed))))))) passed78
def ck79 : Key := ⟨48768,74,[48767, 7933, 1663, 43, 37, 751, 8191]⟩
def cl79 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part79 : Market.Rebate.Parts := eval% proposeParts ck79 cl79
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed79 : Market.Rebate.Checked pool (cache cl79) part79 := verifyParts _ _
theorem done79 : Dead ck79.N ck79.t ck79.O := stitch ck79 cl79 part79 nilClosed passed79
def ck80 : Key := ⟨37592,70,[37591, 7933, 1663, 43, 3, 751, 8191]⟩
def cl80 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part80 : Market.Rebate.Parts := eval% proposeParts ck80 cl80
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed80 : Market.Rebate.Checked pool (cache cl80) part80 := verifyParts _ _
theorem done80 : Dead ck80.N ck80.t ck80.O := stitch ck80 cl80 part80 nilClosed passed80
def ck81 : Key := ⟨8192,67,[8191, 751, 3, 37, 43, 127, 1663, 7933]⟩
def cl81 : List Key := [ck78,ck79,ck80]
set_option maxRecDepth 131072 in
noncomputable def part81 : Market.Rebate.Parts := eval% proposeParts ck81 cl81
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed81 : Market.Rebate.Checked pool (cache cl81) part81 := verifyParts _ _
theorem done81 : Dead ck81.N ck81.t ck81.O := stitch ck81 cl81 part81 (pushClosed done78 (pushClosed done79 (pushClosed done80 nilClosed))) passed81
def ck82 : Key := ⟨126944,77,[126943, 7103, 1663, 127, 43, 751, 8191]⟩
def cl82 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part82 : Market.Rebate.Parts := eval% proposeParts ck82 cl82
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed82 : Market.Rebate.Checked pool (cache cl82) part82 := verifyParts _ _
theorem done82 : Dead ck82.N ck82.t ck82.O := stitch ck82 cl82 part82 nilClosed passed82
def ck83 : Key := ⟨7934,60,[7933, 751, 43, 127, 1663, 7103]⟩
def cl83 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part83 : Market.Rebate.Parts := eval% proposeParts ck83 cl83
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed83 : Market.Rebate.Checked pool (cache cl83) part83 := verifyParts _ _
theorem done83 : Dead ck83.N ck83.t ck83.O := stitch ck83 cl83 part83 nilClosed passed83
def ck84 : Key := ⟨7104,59,[7103, 1663, 127, 43, 751, 3967]⟩
def cl84 : List Key := [ck82,ck83]
set_option maxRecDepth 131072 in
noncomputable def part84 : Market.Rebate.Parts := eval% proposeParts ck84 cl84
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed84 : Market.Rebate.Checked pool (cache cl84) part84 := verifyParts _ _
theorem done84 : Dead ck84.N ck84.t ck84.O := stitch ck84 cl84 part84 (pushClosed done82 (pushClosed done83 nilClosed)) passed84
def ck85 : Key := ⟨5504,60,[5503, 1663, 127, 37, 3, 751, 3967]⟩
def cl85 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part85 : Market.Rebate.Parts := eval% proposeParts ck85 cl85
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed85 : Market.Rebate.Checked pool (cache cl85) part85 := verifyParts _ _
theorem done85 : Dead ck85.N ck85.t ck85.O := stitch ck85 cl85 part85 nilClosed passed85
def ck86 : Key := ⟨4128,58,[4127, 1663, 127, 37, 751, 3967]⟩
def cl86 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part86 : Market.Rebate.Parts := eval% proposeParts ck86 cl86
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed86 : Market.Rebate.Checked pool (cache cl86) part86 := verifyParts _ _
theorem done86 : Dead ck86.N ck86.t ck86.O := stitch ck86 cl86 part86 nilClosed passed86
def ck87 : Key := ⟨3968,53,[3967, 751, 3, 37, 43, 127, 1663]⟩
def cl87 : List Key := [ck59,ck81,ck84,ck85,ck86]
set_option maxRecDepth 131072 in
noncomputable def part87 : Market.Rebate.Parts := eval% proposeParts ck87 cl87
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed87 : Market.Rebate.Checked pool (cache cl87) part87 := verifyParts _ _
theorem done87 : Dead ck87.N ck87.t ck87.O := stitch ck87 cl87 part87 (pushClosed done59 (pushClosed done81 (pushClosed done84 (pushClosed done85 (pushClosed done86 nilClosed))))) passed87
def ck88 : Key := ⟨48768,70,[48767, 8191, 1663, 31, 751, 25447]⟩
def cl88 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part88 : Market.Rebate.Parts := eval% proposeParts ck88 cl88
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed88 : Market.Rebate.Checked pool (cache cl88) part88 := verifyParts _ _
theorem done88 : Dead ck88.N ck88.t ck88.O := stitch ck88 cl88 part88 nilClosed passed88
def ck89 : Key := ⟨24572,60,[24571, 3181, 751, 31, 127, 1663]⟩
def cl89 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part89 : Market.Rebate.Parts := eval% proposeParts ck89 cl89
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed89 : Market.Rebate.Checked pool (cache cl89) part89 := verifyParts _ _
theorem done89 : Dead ck89.N ck89.t ck89.O := stitch ck89 cl89 part89 nilClosed passed89
def ck90 : Key := ⟨6144,58,[6143, 1663, 127, 31, 751, 3181]⟩
def cl90 : List Key := [ck89]
set_option maxRecDepth 131072 in
noncomputable def part90 : Market.Rebate.Parts := eval% proposeParts ck90 cl90
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed90 : Market.Rebate.Checked pool (cache cl90) part90 := verifyParts _ _
theorem done90 : Dead ck90.N ck90.t ck90.O := stitch ck90 cl90 part90 (pushClosed done89 nilClosed) passed90
def ck91 : Key := ⟨6008,50,[6007, 1663, 127, 31, 3, 3181]⟩
def cl91 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part91 : Market.Rebate.Parts := eval% proposeParts ck91 cl91
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed91 : Market.Rebate.Checked pool (cache cl91) part91 := verifyParts _ _
theorem done91 : Dead ck91.N ck91.t ck91.O := stitch ck91 cl91 part91 nilClosed passed91
def ck92 : Key := ⟨3182,47,[3181, 751, 3, 31, 127, 1663]⟩
def cl92 : List Key := [ck88,ck90,ck91]
set_option maxRecDepth 131072 in
noncomputable def part92 : Market.Rebate.Parts := eval% proposeParts ck92 cl92
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed92 : Market.Rebate.Checked pool (cache cl92) part92 := verifyParts _ _
theorem done92 : Dead ck92.N ck92.t ck92.O := stitch ck92 cl92 part92 (pushClosed done88 (pushClosed done90 (pushClosed done91 nilClosed))) passed92
def ck93 : Key := ⟨2064,50,[2063, 751, 31, 37, 127, 1663]⟩
def cl93 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part93 : Market.Rebate.Parts := eval% proposeParts ck93 cl93
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed93 : Market.Rebate.Checked pool (cache cl93) part93 := verifyParts _ _
theorem done93 : Dead ck93.N ck93.t ck93.O := stitch ck93 cl93 part93 nilClosed passed93
def ck94 : Key := ⟨1664,46,[1663, 127, 43, 37, 31, 3, 751]⟩
def cl94 : List Key := [ck41,ck44,ck57,ck58,ck87,ck92,ck93]
set_option maxRecDepth 131072 in
noncomputable def part94 : Market.Rebate.Parts := eval% proposeParts ck94 cl94
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed94 : Market.Rebate.Checked pool (cache cl94) part94 := verifyParts _ _
theorem done94 : Dead ck94.N ck94.t ck94.O := stitch ck94 cl94 part94 (pushClosed done41 (pushClosed done44 (pushClosed done57 (pushClosed done58 (pushClosed done87 (pushClosed done92 (pushClosed done93 nilClosed))))))) passed94
def ck95 : Key := ⟨524222,100,[524221, 253951, 131071, 43, 37, 13, 6007, 194911]⟩
def cl95 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part95 : Market.Rebate.Parts := eval% proposeParts ck95 cl95
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed95 : Market.Rebate.Checked pool (cache cl95) part95 := verifyParts _ _
theorem done95 : Dead ck95.N ck95.t ck95.O := stitch ck95 cl95 part95 nilClosed passed95
def ck96 : Key := ⟨507902,100,[507901, 131071, 43, 37, 13, 6007, 194911, 262111]⟩
def cl96 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part96 : Market.Rebate.Parts := eval% proposeParts ck96 cl96
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed96 : Market.Rebate.Checked pool (cache cl96) part96 := verifyParts _ _
theorem done96 : Dead ck96.N ck96.t ck96.O := stitch ck96 cl96 part96 nilClosed passed96
def ck97 : Key := ⟨444518,100,[444517, 253951, 131071, 43, 13, 194911, 262111]⟩
def cl97 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part97 : Market.Rebate.Parts := eval% proposeParts ck97 cl97
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed97 : Market.Rebate.Checked pool (cache cl97) part97 := verifyParts _ _
theorem done97 : Dead ck97.N ck97.t ck97.O := stitch ck97 cl97 part97 nilClosed passed97
def ck98 : Key := ⟨262112,99,[262111, 194911, 6007, 13, 37, 43, 131071, 253951]⟩
def cl98 : List Key := [ck95,ck96,ck97]
set_option maxRecDepth 131072 in
noncomputable def part98 : Market.Rebate.Parts := eval% proposeParts ck98 cl98
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed98 : Market.Rebate.Checked pool (cache cl98) part98 := verifyParts _ _
theorem done98 : Dead ck98.N ck98.t ck98.O := stitch ck98 cl98 part98 (pushClosed done95 (pushClosed done96 (pushClosed done97 nilClosed))) passed98
def ck99 : Key := ⟨246272,90,[246271, 131071, 43, 31, 6007, 8191, 194911]⟩
def cl99 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part99 : Market.Rebate.Parts := eval% proposeParts ck99 cl99
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed99 : Market.Rebate.Checked pool (cache cl99) part99 := verifyParts _ _
theorem done99 : Dead ck99.N ck99.t ck99.O := stitch ck99 cl99 part99 nilClosed passed99
def ck100 : Key := ⟨194912,81,[194911, 8191, 6007, 13, 31, 37, 43, 131071]⟩
def cl100 : List Key := [ck98,ck99]
set_option maxRecDepth 131072 in
noncomputable def part100 : Market.Rebate.Parts := eval% proposeParts ck100 cl100
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed100 : Market.Rebate.Checked pool (cache cl100) part100 := verifyParts _ _
theorem done100 : Dead ck100.N ck100.t ck100.O := stitch ck100 cl100 part100 (pushClosed done98 (pushClosed done99 nilClosed)) passed100
def ck101 : Key := ⟨6092,46,[6091, 43, 37, 31, 13, 6007]⟩
def cl101 : List Key := [ck100]
set_option maxRecDepth 131072 in
noncomputable def part101 : Market.Rebate.Parts := eval% proposeParts ck101 cl101
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed101 : Market.Rebate.Checked pool (cache cl101) part101 := verifyParts _ _
theorem done101 : Dead ck101.N ck101.t ck101.O := stitch ck101 cl101 part101 (pushClosed done100 nilClosed) passed101
def ck102 : Key := ⟨8192,63,[8191, 5503, 751, 13, 31, 37, 6091]⟩
def cl102 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part102 : Market.Rebate.Parts := eval% proposeParts ck102 cl102
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed102 : Market.Rebate.Checked pool (cache cl102) part102 := verifyParts _ _
theorem done102 : Dead ck102.N ck102.t ck102.O := stitch ck102 cl102 part102 nilClosed passed102
def ck103 : Key := ⟨5504,48,[5503, 751, 13, 31, 37, 1523]⟩
def cl103 : List Key := [ck102]
set_option maxRecDepth 131072 in
noncomputable def part103 : Market.Rebate.Parts := eval% proposeParts ck103 cl103
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed103 : Market.Rebate.Checked pool (cache cl103) part103 := verifyParts _ _
theorem done103 : Dead ck103.N ck103.t ck103.O := stitch ck103 cl103 part103 (pushClosed done102 nilClosed) passed103
def ck104 : Key := ⟨1524,41,[1523, 43, 37, 31, 13, 751]⟩
def cl104 : List Key := [ck101,ck103]
set_option maxRecDepth 131072 in
noncomputable def part104 : Market.Rebate.Parts := eval% proposeParts ck104 cl104
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed104 : Market.Rebate.Checked pool (cache cl104) part104 := verifyParts _ _
theorem done104 : Dead ck104.N ck104.t ck104.O := stitch ck104 cl104 part104 (pushClosed done101 (pushClosed done103 nilClosed)) passed104
def ck105 : Key := ⟨1488,43,[1487, 127, 43, 37, 13, 751]⟩
def cl105 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part105 : Market.Rebate.Parts := eval% proposeParts ck105 cl105
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed105 : Market.Rebate.Checked pool (cache cl105) part105 := verifyParts _ _
theorem done105 : Dead ck105.N ck105.t ck105.O := stitch ck105 cl105 part105 nilClosed passed105
def ck106 : Key := ⟨524288,107,[524287, 131071, 751, 3, 1117, 16381, 75181, 253951]⟩
def cl106 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part106 : Market.Rebate.Parts := eval% proposeParts ck106 cl106
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed106 : Market.Rebate.Checked pool (cache cl106) part106 := verifyParts _ _
theorem done106 : Dead ck106.N ck106.t ck106.O := stitch ck106 cl106 part106 nilClosed passed106
def ck107 : Key := ⟨253952,88,[253951, 75181, 16381, 1117, 3, 751, 131071]⟩
def cl107 : List Key := [ck106]
set_option maxRecDepth 131072 in
noncomputable def part107 : Market.Rebate.Parts := eval% proposeParts ck107 cl107
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed107 : Market.Rebate.Checked pool (cache cl107) part107 := verifyParts _ _
theorem done107 : Dead ck107.N ck107.t ck107.O := stitch ck107 cl107 part107 (pushClosed done106 nilClosed) passed107
def ck108 : Key := ⟨63488,68,[63487, 16381, 1117, 3, 751, 37591]⟩
def cl108 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part108 : Market.Rebate.Parts := eval% proposeParts ck108 cl108
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed108 : Market.Rebate.Checked pool (cache cl108) part108 := verifyParts _ _
theorem done108 : Dead ck108.N ck108.t ck108.O := stitch ck108 cl108 part108 nilClosed passed108
def ck109 : Key := ⟨14208,60,[14207, 1117, 127, 31, 751, 8191]⟩
def cl109 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part109 : Market.Rebate.Parts := eval% proposeParts ck109 cl109
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed109 : Market.Rebate.Checked pool (cache cl109) part109 := verifyParts _ _
theorem done109 : Dead ck109.N ck109.t ck109.O := stitch ck109 cl109 part109 nilClosed passed109
def ck110 : Key := ⟨11904,60,[11903, 1117, 127, 37, 751, 8191]⟩
def cl110 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part110 : Market.Rebate.Parts := eval% proposeParts ck110 cl110
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed110 : Market.Rebate.Checked pool (cache cl110) part110 := verifyParts _ _
theorem done110 : Dead ck110.N ck110.t ck110.O := stitch ck110 cl110 part110 nilClosed passed110
def ck111 : Key := ⟨9398,54,[9397, 1117, 31, 3, 751, 8191]⟩
def cl111 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part111 : Market.Rebate.Parts := eval% proposeParts ck111 cl111
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed111 : Market.Rebate.Checked pool (cache cl111) part111 := verifyParts _ _
theorem done111 : Dead ck111.N ck111.t ck111.O := stitch ck111 cl111 part111 nilClosed passed111
def ck112 : Key := ⟨9012,55,[9011, 1117, 127, 37, 31, 8191]⟩
def cl112 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part112 : Market.Rebate.Parts := eval% proposeParts ck112 cl112
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed112 : Market.Rebate.Checked pool (cache cl112) part112 := verifyParts _ _
theorem done112 : Dead ck112.N ck112.t ck112.O := stitch ck112 cl112 part112 nilClosed passed112
def ck113 : Key := ⟨8192,53,[8191, 751, 3, 31, 37, 127, 1117]⟩
def cl113 : List Key := [ck107,ck108,ck109,ck110,ck111,ck112]
set_option maxRecDepth 131072 in
noncomputable def part113 : Market.Rebate.Parts := eval% proposeParts ck113 cl113
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed113 : Market.Rebate.Checked pool (cache cl113) part113 := verifyParts _ _
theorem done113 : Dead ck113.N ck113.t ck113.O := stitch ck113 cl113 part113 (pushClosed done107 (pushClosed done108 (pushClosed done109 (pushClosed done110 (pushClosed done111 (pushClosed done112 nilClosed)))))) passed113
def ck114 : Key := ⟨1118,40,[1117, 127, 37, 31, 3, 751]⟩
def cl114 : List Key := [ck113]
set_option maxRecDepth 131072 in
noncomputable def part114 : Market.Rebate.Parts := eval% proposeParts ck114 cl114
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed114 : Market.Rebate.Checked pool (cache cl114) part114 := verifyParts _ _
theorem done114 : Dead ck114.N ck114.t ck114.O := stitch ck114 cl114 part114 (pushClosed done113 nilClosed) passed114
def ck115 : Key := ⟨37592,58,[37591, 1031, 31, 13, 751, 8191]⟩
def cl115 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part115 : Market.Rebate.Parts := eval% proposeParts ck115 cl115
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed115 : Market.Rebate.Checked pool (cache cl115) part115 := verifyParts _ _
theorem done115 : Dead ck115.N ck115.t ck115.O := stitch ck115 cl115 part115 nilClosed passed115
def ck116 : Key := ⟨1032,42,[1031, 127, 37, 31, 13, 751]⟩
def cl116 : List Key := [ck115]
set_option maxRecDepth 131072 in
noncomputable def part116 : Market.Rebate.Parts := eval% proposeParts ck116 cl116
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed116 : Market.Rebate.Checked pool (cache cl116) part116 := verifyParts _ _
theorem done116 : Dead ck116.N ck116.t ck116.O := stitch ck116 cl116 part116 (pushClosed done115 nilClosed) passed116
def ck117 : Key := ⟨9012,46,[9011, 13, 37, 43, 127, 991]⟩
def cl117 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part117 : Market.Rebate.Parts := eval% proposeParts ck117 cl117
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed117 : Market.Rebate.Checked pool (cache cl117) part117 := verifyParts _ _
theorem done117 : Dead ck117.N ck117.t ck117.O := stitch ck117 cl117 part117 nilClosed passed117
def ck118 : Key := ⟨839618,58,[839617, 991, 127, 37, 3, 8191]⟩
def cl118 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part118 : Market.Rebate.Parts := eval% proposeParts ck118 cl118
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed118 : Market.Rebate.Checked pool (cache cl118) part118 := verifyParts _ _
theorem done118 : Dead ck118.N ck118.t ck118.O := stitch ck118 cl118 part118 nilClosed passed118
def ck119 : Key := ⟨8192,57,[8191, 751, 3, 13, 37, 43, 127, 991]⟩
def cl119 : List Key := [ck118]
set_option maxRecDepth 131072 in
noncomputable def part119 : Market.Rebate.Parts := eval% proposeParts ck119 cl119
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed119 : Market.Rebate.Checked pool (cache cl119) part119 := verifyParts _ _
theorem done119 : Dead ck119.N ck119.t ck119.O := stitch ck119 cl119 part119 (pushClosed done118 nilClosed) passed119
def ck120 : Key := ⟨992,44,[991, 127, 43, 37, 13, 3, 751]⟩
def cl120 : List Key := [ck117,ck119]
set_option maxRecDepth 131072 in
noncomputable def part120 : Market.Rebate.Parts := eval% proposeParts ck120 cl120
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed120 : Market.Rebate.Checked pool (cache cl120) part120 := verifyParts _ _
theorem done120 : Dead ck120.N ck120.t ck120.O := stitch ck120 cl120 part120 (pushClosed done117 (pushClosed done119 nilClosed)) passed120
def ck121 : Key := ⟨752,39,[751, 3, 13, 31, 37, 43, 127]⟩
def cl121 : List Key := [ck12,ck15,ck28,ck29,ck33,ck94,ck104,ck105,ck114,ck116,ck120]
set_option maxRecDepth 131072 in
noncomputable def part121 : Market.Rebate.Parts := eval% proposeParts ck121 cl121
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed121 : Market.Rebate.Checked pool (cache cl121) part121 := verifyParts _ _
theorem done121 : Dead ck121.N ck121.t ck121.O := stitch ck121 cl121 part121 (pushClosed done12 (pushClosed done15 (pushClosed done28 (pushClosed done29 (pushClosed done33 (pushClosed done94 (pushClosed done104 (pushClosed done105 (pushClosed done114 (pushClosed done116 (pushClosed done120 nilClosed))))))))))) passed121
def ck122 : Key := ⟨27824,64,[27823, 2971, 43, 127, 1663, 8191]⟩
def cl122 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part122 : Market.Rebate.Parts := eval% proposeParts ck122 cl122
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed122 : Market.Rebate.Checked pool (cache cl122) part122 := verifyParts _ _
theorem done122 : Dead ck122.N ck122.t ck122.O := stitch ck122 cl122 part122 nilClosed passed122
def ck123 : Key := ⟨23768,63,[23767, 37, 43, 47, 127, 1663, 8191]⟩
def cl123 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part123 : Market.Rebate.Parts := eval% proposeParts ck123 cl123
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed123 : Market.Rebate.Checked pool (cache cl123) part123 := verifyParts _ _
theorem done123 : Dead ck123.N ck123.t ck123.O := stitch ck123 cl123 part123 nilClosed passed123
def ck124 : Key := ⟨2972,47,[2971, 37, 43, 47, 127, 1663]⟩
def cl124 : List Key := [ck122,ck123]
set_option maxRecDepth 131072 in
noncomputable def part124 : Market.Rebate.Parts := eval% proposeParts ck124 cl124
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed124 : Market.Rebate.Checked pool (cache cl124) part124 := verifyParts _ _
theorem done124 : Dead ck124.N ck124.t ck124.O := stitch ck124 cl124 part124 (pushClosed done122 (pushClosed done123 nilClosed)) passed124
def ck125 : Key := ⟨1118,39,[1117, 127, 47, 37, 743]⟩
def cl125 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part125 : Market.Rebate.Parts := eval% proposeParts ck125 cl125
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed125 : Market.Rebate.Checked pool (cache cl125) part125 := verifyParts _ _
theorem done125 : Dead ck125.N ck125.t ck125.O := stitch ck125 cl125 part125 nilClosed passed125
def ck126 : Key := ⟨744,38,[743, 13, 37, 43, 47, 127]⟩
def cl126 : List Key := [ck124,ck125]
set_option maxRecDepth 131072 in
noncomputable def part126 : Market.Rebate.Parts := eval% proposeParts ck126 cl126
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed126 : Market.Rebate.Checked pool (cache cl126) part126 := verifyParts _ _
theorem done126 : Dead ck126.N ck126.t ck126.O := stitch ck126 cl126 part126 (pushClosed done124 (pushClosed done125 nilClosed)) passed126
def ck127 : Key := ⟨16382,63,[16381, 127, 43, 37, 13, 7933, 9007]⟩
def cl127 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part127 : Market.Rebate.Parts := eval% proposeParts ck127 cl127
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed127 : Market.Rebate.Checked pool (cache cl127) part127 := verifyParts _ _
theorem done127 : Dead ck127.N ck127.t ck127.O := stitch ck127 cl127 part127 nilClosed passed127
def ck128 : Key := ⟨15392,67,[15391, 8191, 127, 43, 7933, 9007]⟩
def cl128 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part128 : Market.Rebate.Parts := eval% proposeParts ck128 cl128
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed128 : Market.Rebate.Checked pool (cache cl128) part128 := verifyParts _ _
theorem done128 : Dead ck128.N ck128.t ck128.O := stitch ck128 cl128 part128 nilClosed passed128
def ck129 : Key := ⟨9008,62,[9007, 7933, 13, 37, 43, 127, 8191]⟩
def cl129 : List Key := [ck127,ck128]
set_option maxRecDepth 131072 in
noncomputable def part129 : Market.Rebate.Parts := eval% proposeParts ck129 cl129
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed129 : Market.Rebate.Checked pool (cache cl129) part129 := verifyParts _ _
theorem done129 : Dead ck129.N ck129.t ck129.O := stitch ck129 cl129 part129 (pushClosed done127 (pushClosed done128 nilClosed)) passed129
def ck130 : Key := ⟨7934,45,[7933, 563, 13, 37, 43, 127]⟩
def cl130 : List Key := [ck129]
set_option maxRecDepth 131072 in
noncomputable def part130 : Market.Rebate.Parts := eval% proposeParts ck130 cl130
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed130 : Market.Rebate.Checked pool (cache cl130) part130 := verifyParts _ _
theorem done130 : Dead ck130.N ck130.t ck130.O := stitch ck130 cl130 part130 (pushClosed done129 nilClosed) passed130
def ck131 : Key := ⟨234182,91,[234181, 126943, 8191, 127, 37, 5503, 131071]⟩
def cl131 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part131 : Market.Rebate.Parts := eval% proposeParts ck131 cl131
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed131 : Market.Rebate.Checked pool (cache cl131) part131 := verifyParts _ _
theorem done131 : Dead ck131.N ck131.t ck131.O := stitch ck131 cl131 part131 nilClosed passed131
def ck132 : Key := ⟨131072,90,[131071, 9007, 5503, 13, 37, 127, 8191, 126943]⟩
def cl132 : List Key := [ck131]
set_option maxRecDepth 131072 in
noncomputable def part132 : Market.Rebate.Parts := eval% proposeParts ck132 cl132
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed132 : Market.Rebate.Checked pool (cache cl132) part132 := verifyParts _ _
theorem done132 : Dead ck132.N ck132.t ck132.O := stitch ck132 cl132 part132 (pushClosed done131 nilClosed) passed132
def ck133 : Key := ⟨9008,68,[9007, 5503, 13, 37, 127, 3967, 8191]⟩
def cl133 : List Key := [ck132]
set_option maxRecDepth 131072 in
noncomputable def part133 : Market.Rebate.Parts := eval% proposeParts ck133 cl133
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed133 : Market.Rebate.Checked pool (cache cl133) part133 := verifyParts _ _
theorem done133 : Dead ck133.N ck133.t ck133.O := stitch ck133 cl133 part133 (pushClosed done132 nilClosed) passed133
def ck134 : Key := ⟨7934,52,[7933, 127, 37, 13, 563, 5503]⟩
def cl134 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part134 : Market.Rebate.Parts := eval% proposeParts ck134 cl134
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed134 : Market.Rebate.Checked pool (cache cl134) part134 := verifyParts _ _
theorem done134 : Dead ck134.N ck134.t ck134.O := stitch ck134 cl134 part134 nilClosed passed134
def ck135 : Key := ⟨5504,51,[5503, 563, 13, 37, 127, 3967]⟩
def cl135 : List Key := [ck133,ck134]
set_option maxRecDepth 131072 in
noncomputable def part135 : Market.Rebate.Parts := eval% proposeParts ck135 cl135
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed135 : Market.Rebate.Checked pool (cache cl135) part135 := verifyParts _ _
theorem done135 : Dead ck135.N ck135.t ck135.O := stitch ck135 cl135 part135 (pushClosed done133 (pushClosed done134 nilClosed)) passed135
def ck136 : Key := ⟨3968,44,[3967, 127, 43, 37, 13, 563]⟩
def cl136 : List Key := [ck130,ck135]
set_option maxRecDepth 131072 in
noncomputable def part136 : Market.Rebate.Parts := eval% proposeParts ck136 cl136
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed136 : Market.Rebate.Checked pool (cache cl136) part136 := verifyParts _ _
theorem done136 : Dead ck136.N ck136.t ck136.O := stitch ck136 cl136 part136 (pushClosed done130 (pushClosed done135 nilClosed)) passed136
def ck137 : Key := ⟨3968,45,[3967, 563, 13, 127, 3181]⟩
def cl137 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part137 : Market.Rebate.Parts := eval% proposeParts ck137 cl137
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed137 : Market.Rebate.Checked pool (cache cl137) part137 := verifyParts _ _
theorem done137 : Dead ck137.N ck137.t ck137.O := stitch ck137 cl137 part137 nilClosed passed137
def ck138 : Key := ⟨3302,39,[3301, 563, 31, 3181]⟩
def cl138 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part138 : Market.Rebate.Parts := eval% proposeParts ck138 cl138
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed138 : Market.Rebate.Checked pool (cache cl138) part138 := verifyParts _ _
theorem done138 : Dead ck138.N ck138.t ck138.O := stitch ck138 cl138 part138 nilClosed passed138
def ck139 : Key := ⟨3182,38,[3181, 127, 31, 13, 563]⟩
def cl139 : List Key := [ck137,ck138]
set_option maxRecDepth 131072 in
noncomputable def part139 : Market.Rebate.Parts := eval% proposeParts ck139 cl139
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed139 : Market.Rebate.Checked pool (cache cl139) part139 := verifyParts _ _
theorem done139 : Dead ck139.N ck139.t ck139.O := stitch ck139 cl139 part139 (pushClosed done137 (pushClosed done138 nilClosed)) passed139
def ck140 : Key := ⟨2294,38,[2293, 127, 43, 13, 563]⟩
def cl140 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part140 : Market.Rebate.Parts := eval% proposeParts ck140 cl140
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed140 : Market.Rebate.Checked pool (cache cl140) part140 := verifyParts _ _
theorem done140 : Dead ck140.N ck140.t ck140.O := stitch ck140 cl140 part140 nilClosed passed140
def ck141 : Key := ⟨10664,55,[10663, 2251, 127, 37, 13, 8191]⟩
def cl141 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part141 : Market.Rebate.Parts := eval% proposeParts ck141 cl141
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed141 : Market.Rebate.Checked pool (cache cl141) part141 := verifyParts _ _
theorem done141 : Dead ck141.N ck141.t ck141.O := stitch ck141 cl141 part141 nilClosed passed141
def ck142 : Key := ⟨9398,53,[9397, 2251, 43, 31, 13, 8191]⟩
def cl142 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part142 : Market.Rebate.Parts := eval% proposeParts ck142 cl142
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed142 : Market.Rebate.Checked pool (cache cl142) part142 := verifyParts _ _
theorem done142 : Dead ck142.N ck142.t ck142.O := stitch ck142 cl142 part142 nilClosed passed142
def ck143 : Key := ⟨7874,40,[7873, 13, 37, 43, 2251]⟩
def cl143 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part143 : Market.Rebate.Parts := eval% proposeParts ck143 cl143
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed143 : Market.Rebate.Checked pool (cache cl143) part143 := verifyParts _ _
theorem done143 : Dead ck143.N ck143.t ck143.O := stitch ck143 cl143 part143 nilClosed passed143
def ck144 : Key := ⟨5504,46,[5503, 13, 31, 37, 127, 2251]⟩
def cl144 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part144 : Market.Rebate.Parts := eval% proposeParts ck144 cl144
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed144 : Market.Rebate.Checked pool (cache cl144) part144 := verifyParts _ _
theorem done144 : Dead ck144.N ck144.t ck144.O := stitch ck144 cl144 part144 nilClosed passed144
def ck145 : Key := ⟨2252,39,[2251, 127, 43, 37, 31, 13]⟩
def cl145 : List Key := [ck141,ck142,ck143,ck144]
set_option maxRecDepth 131072 in
noncomputable def part145 : Market.Rebate.Parts := eval% proposeParts ck145 cl145
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed145 : Market.Rebate.Checked pool (cache cl145) part145 := verifyParts _ _
theorem done145 : Dead ck145.N ck145.t ck145.O := stitch ck145 cl145 part145 (pushClosed done141 (pushClosed done142 (pushClosed done143 (pushClosed done144 nilClosed)))) passed145
def ck146 : Key := ⟨564,37,[563, 13, 31, 37, 43, 127]⟩
def cl146 : List Key := [ck136,ck139,ck140,ck145]
set_option maxRecDepth 131072 in
noncomputable def part146 : Market.Rebate.Parts := eval% proposeParts ck146 cl146
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed146 : Market.Rebate.Checked pool (cache cl146) part146 := verifyParts _ _
theorem done146 : Dead ck146.N ck146.t ck146.O := stitch ck146 cl146 part146 (pushClosed done136 (pushClosed done139 (pushClosed done140 (pushClosed done145 nilClosed)))) passed146
def ck147 : Key := ⟨16382,51,[16381, 443, 13, 31, 43, 47, 127]⟩
def cl147 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part147 : Market.Rebate.Parts := eval% proposeParts ck147 cl147
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed147 : Market.Rebate.Checked pool (cache cl147) part147 := verifyParts _ _
theorem done147 : Dead ck147.N ck147.t ck147.O := stitch ck147 cl147 part147 nilClosed passed147
def ck148 : Key := ⟨5504,44,[5503, 127, 47, 31, 13, 443]⟩
def cl148 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part148 : Market.Rebate.Parts := eval% proposeParts ck148 cl148
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed148 : Market.Rebate.Checked pool (cache cl148) part148 := verifyParts _ _
theorem done148 : Dead ck148.N ck148.t ck148.O := stitch ck148 cl148 part148 nilClosed passed148
def ck149 : Key := ⟨444,37,[443, 13, 31, 43, 47, 127]⟩
def cl149 : List Key := [ck147,ck148]
set_option maxRecDepth 131072 in
noncomputable def part149 : Market.Rebate.Parts := eval% proposeParts ck149 cl149
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed149 : Market.Rebate.Checked pool (cache cl149) part149 := verifyParts _ _
theorem done149 : Dead ck149.N ck149.t ck149.O := stitch ck149 cl149 part149 (pushClosed done147 (pushClosed done148 nilClosed)) passed149
def ck150 : Key := ⟨5504,38,[5503, 3, 31, 37, 47, 103]⟩
def cl150 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part150 : Market.Rebate.Parts := eval% proposeParts ck150 cl150
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed150 : Market.Rebate.Checked pool (cache cl150) part150 := verifyParts _ _
theorem done150 : Dead ck150.N ck150.t ck150.O := stitch ck150 cl150 part150 nilClosed passed150
def ck151 : Key := ⟨13184,59,[13183, 7933, 47, 43, 37, 3, 8191]⟩
def cl151 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part151 : Market.Rebate.Parts := eval% proposeParts ck151 cl151
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed151 : Market.Rebate.Checked pool (cache cl151) part151 := verifyParts _ _
theorem done151 : Dead ck151.N ck151.t ck151.O := stitch ck151 cl151 part151 nilClosed passed151
def ck152 : Key := ⟨524288,89,[524287, 8191, 7621, 47, 43, 3, 7933, 131071]⟩
def cl152 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part152 : Market.Rebate.Parts := eval% proposeParts ck152 cl152
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed152 : Market.Rebate.Checked pool (cache cl152) part152 := verifyParts _ _
theorem done152 : Dead ck152.N ck152.t ck152.O := stitch ck152 cl152 part152 nilClosed passed152
def ck153 : Key := ⟨7934,40,[7933, 3, 43, 47, 7621]⟩
def cl153 : List Key := [ck152]
set_option maxRecDepth 131072 in
noncomputable def part153 : Market.Rebate.Parts := eval% proposeParts ck153 cl153
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed153 : Market.Rebate.Checked pool (cache cl153) part153 := verifyParts _ _
theorem done153 : Dead ck153.N ck153.t ck153.O := stitch ck153 cl153 part153 (pushClosed done152 nilClosed) passed153
def ck154 : Key := ⟨7622,39,[7621, 47, 43, 3, 3967]⟩
def cl154 : List Key := [ck153]
set_option maxRecDepth 131072 in
noncomputable def part154 : Market.Rebate.Parts := eval% proposeParts ck154 cl154
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed154 : Market.Rebate.Checked pool (cache cl154) part154 := verifyParts _ _
theorem done154 : Dead ck154.N ck154.t ck154.O := stitch ck154 cl154 part154 (pushClosed done153 nilClosed) passed154
def ck155 : Key := ⟨7104,44,[7103, 103, 47, 43, 3967]⟩
def cl155 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part155 : Market.Rebate.Parts := eval% proposeParts ck155 cl155
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed155 : Market.Rebate.Checked pool (cache cl155) part155 := verifyParts _ _
theorem done155 : Dead ck155.N ck155.t ck155.O := stitch ck155 cl155 part155 nilClosed passed155
def ck156 : Key := ⟨6144,49,[6143, 103, 47, 43, 37, 3967]⟩
def cl156 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part156 : Market.Rebate.Parts := eval% proposeParts ck156 cl156
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed156 : Market.Rebate.Checked pool (cache cl156) part156 := verifyParts _ _
theorem done156 : Dead ck156.N ck156.t ck156.O := stitch ck156 cl156 part156 nilClosed passed156
def ck157 : Key := ⟨14208,65,[14207, 5503, 103, 47, 3967, 8191]⟩
def cl157 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part157 : Market.Rebate.Parts := eval% proposeParts ck157 cl157
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed157 : Market.Rebate.Checked pool (cache cl157) part157 := verifyParts _ _
theorem done157 : Dead ck157.N ck157.t ck157.O := stitch ck157 cl157 part157 nilClosed passed157
def ck158 : Key := ⟨770048,115,[770047, 131071, 8191, 3967, 3, 37, 5503, 13183, 524287]⟩
def cl158 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part158 : Market.Rebate.Parts := eval% proposeParts ck158 cl158
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed158 : Market.Rebate.Checked pool (cache cl158) part158 := verifyParts _ _
theorem done158 : Dead ck158.N ck158.t ck158.O := stitch ck158 cl158 part158 nilClosed passed158
def ck159 : Key := ⟨262112,87,[262111, 13183, 5503, 47, 37, 3, 3967, 131071]⟩
def cl159 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part159 : Market.Rebate.Parts := eval% proposeParts ck159 cl159
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed159 : Market.Rebate.Checked pool (cache cl159) part159 := verifyParts _ _
theorem done159 : Dead ck159.N ck159.t ck159.O := stitch ck159 cl159 part159 nilClosed passed159
def ck160 : Key := ⟨131072,82,[131071, 8191, 3967, 3, 37, 47, 5503, 13183]⟩
def cl160 : List Key := [ck158,ck159]
set_option maxRecDepth 131072 in
noncomputable def part160 : Market.Rebate.Parts := eval% proposeParts ck160 cl160
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed160 : Market.Rebate.Checked pool (cache cl160) part160 := verifyParts _ _
theorem done160 : Dead ck160.N ck160.t ck160.O := stitch ck160 cl160 part160 (pushClosed done158 (pushClosed done159 nilClosed)) passed160
def ck161 : Key := ⟨13184,65,[13183, 5503, 47, 37, 3, 3967, 8191]⟩
def cl161 : List Key := [ck160]
set_option maxRecDepth 131072 in
noncomputable def part161 : Market.Rebate.Parts := eval% proposeParts ck161 cl161
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed161 : Market.Rebate.Checked pool (cache cl161) part161 := verifyParts _ _
theorem done161 : Dead ck161.N ck161.t ck161.O := stitch ck161 cl161 part161 (pushClosed done160 nilClosed) passed161
def ck162 : Key := ⟨7934,46,[7933, 3, 37, 47, 103, 5503]⟩
def cl162 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part162 : Market.Rebate.Parts := eval% proposeParts ck162 cl162
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed162 : Market.Rebate.Checked pool (cache cl162) part162 := verifyParts _ _
theorem done162 : Dead ck162.N ck162.t ck162.O := stitch ck162 cl162 part162 nilClosed passed162
def ck163 : Key := ⟨7622,46,[7621, 3967, 3, 47, 5503]⟩
def cl163 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part163 : Market.Rebate.Parts := eval% proposeParts ck163 cl163
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed163 : Market.Rebate.Checked pool (cache cl163) part163 := verifyParts _ _
theorem done163 : Dead ck163.N ck163.t ck163.O := stitch ck163 cl163 part163 nilClosed passed163
def ck164 : Key := ⟨6144,56,[6143, 3967, 37, 47, 103, 5503]⟩
def cl164 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part164 : Market.Rebate.Parts := eval% proposeParts ck164 cl164
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed164 : Market.Rebate.Checked pool (cache cl164) part164 := verifyParts _ _
theorem done164 : Dead ck164.N ck164.t ck164.O := stitch ck164 cl164 part164 nilClosed passed164
def ck165 : Key := ⟨5504,45,[5503, 103, 47, 37, 3, 3967]⟩
def cl165 : List Key := [ck157,ck161,ck162,ck163,ck164]
set_option maxRecDepth 131072 in
noncomputable def part165 : Market.Rebate.Parts := eval% proposeParts ck165 cl165
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed165 : Market.Rebate.Checked pool (cache cl165) part165 := verifyParts _ _
theorem done165 : Dead ck165.N ck165.t ck165.O := stitch ck165 cl165 part165 (pushClosed done157 (pushClosed done161 (pushClosed done162 (pushClosed done163 (pushClosed done164 nilClosed))))) passed165
def ck166 : Key := ⟨4128,43,[4127, 103, 47, 37, 3967]⟩
def cl166 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part166 : Market.Rebate.Parts := eval% proposeParts ck166 cl166
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed166 : Market.Rebate.Checked pool (cache cl166) part166 := verifyParts _ _
theorem done166 : Dead ck166.N ck166.t ck166.O := stitch ck166 cl166 part166 nilClosed passed166
def ck167 : Key := ⟨3968,38,[3967, 3, 37, 43, 47, 103]⟩
def cl167 : List Key := [ck151,ck154,ck155,ck156,ck165,ck166]
set_option maxRecDepth 131072 in
noncomputable def part167 : Market.Rebate.Parts := eval% proposeParts ck167 cl167
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed167 : Market.Rebate.Checked pool (cache cl167) part167 := verifyParts _ _
theorem done167 : Dead ck167.N ck167.t ck167.O := stitch ck167 cl167 part167 (pushClosed done151 (pushClosed done154 (pushClosed done155 (pushClosed done156 (pushClosed done165 (pushClosed done166 nilClosed)))))) passed167
def ck168 : Key := ⟨6362,33,[6361, 103, 47, 31, 3]⟩
def cl168 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part168 : Market.Rebate.Parts := eval% proposeParts ck168 cl168
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed168 : Market.Rebate.Checked pool (cache cl168) part168 := verifyParts _ _
theorem done168 : Dead ck168.N ck168.t ck168.O := stitch ck168 cl168 part168 nilClosed passed168
def ck169 : Key := ⟨6144,43,[6143, 103, 47, 31, 3181]⟩
def cl169 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part169 : Market.Rebate.Parts := eval% proposeParts ck169 cl169
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed169 : Market.Rebate.Checked pool (cache cl169) part169 := verifyParts _ _
theorem done169 : Dead ck169.N ck169.t ck169.O := stitch ck169 cl169 part169 nilClosed passed169
def ck170 : Key := ⟨4944,36,[4943, 47, 31, 3181]⟩
def cl170 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part170 : Market.Rebate.Parts := eval% proposeParts ck170 cl170
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed170 : Market.Rebate.Checked pool (cache cl170) part170 := verifyParts _ _
theorem done170 : Dead ck170.N ck170.t ck170.O := stitch ck170 cl170 part170 nilClosed passed170
def ck171 : Key := ⟨3968,39,[3967, 103, 47, 3, 3181]⟩
def cl171 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part171 : Market.Rebate.Parts := eval% proposeParts ck171 cl171
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed171 : Market.Rebate.Checked pool (cache cl171) part171 := verifyParts _ _
theorem done171 : Dead ck171.N ck171.t ck171.O := stitch ck171 cl171 part171 nilClosed passed171
def ck172 : Key := ⟨3182,32,[3181, 3, 31, 47, 103]⟩
def cl172 : List Key := [ck168,ck169,ck170,ck171]
set_option maxRecDepth 131072 in
noncomputable def part172 : Market.Rebate.Parts := eval% proposeParts ck172 cl172
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed172 : Market.Rebate.Checked pool (cache cl172) part172 := verifyParts _ _
theorem done172 : Dead ck172.N ck172.t ck172.O := stitch ck172 cl172 part172 (pushClosed done168 (pushClosed done169 (pushClosed done170 (pushClosed done171 nilClosed)))) passed172
def ck173 : Key := ⟨2294,32,[2293, 3, 43, 47, 103]⟩
def cl173 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part173 : Market.Rebate.Parts := eval% proposeParts ck173 cl173
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed173 : Market.Rebate.Checked pool (cache cl173) part173 := verifyParts _ _
theorem done173 : Dead ck173.N ck173.t ck173.O := stitch ck173 cl173 part173 nilClosed passed173
def ck174 : Key := ⟨104,31,[103, 47, 43, 37, 31, 3]⟩
def cl174 : List Key := [ck150,ck167,ck172,ck173]
set_option maxRecDepth 131072 in
noncomputable def part174 : Market.Rebate.Parts := eval% proposeParts ck174 cl174
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed174 : Market.Rebate.Checked pool (cache cl174) part174 := verifyParts _ _
theorem done174 : Dead ck174.N ck174.t ck174.O := stitch ck174 cl174 part174 (pushClosed done150 (pushClosed done167 (pushClosed done172 (pushClosed done173 nilClosed)))) passed174
def ck175 : Key := ⟨48,28,[3, 13, 31, 37, 43, 47]⟩
def cl175 : List Key := [ck3,ck4,ck5,ck8,ck121,ck126,ck146,ck149,ck174]
set_option maxRecDepth 131072 in
noncomputable def part175 : Market.Rebate.Parts := eval% proposeParts ck175 cl175
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed175 : Market.Rebate.Checked pool (cache cl175) part175 := verifyParts _ _
theorem done175 : Dead ck175.N ck175.t ck175.O := stitch ck175 cl175 part175 (pushClosed done3 (pushClosed done4 (pushClosed done5 (pushClosed done8 (pushClosed done121 (pushClosed done126 (pushClosed done146 (pushClosed done149 (pushClosed done174 nilClosed))))))))) passed175
theorem w99dead : Dead 48 28 [3,13,31,37,43,47] := done175
end BudgetWalk.Literal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H1 := by
  intro Q qual ledger below near
  apply BudgetWalk.Literal.w99dead Q
  have supply : ([3,13,31,37,43,47] : List ℕ).prod = 90405393 := by decide
  refine ⟨fun q h => ⟨(qual q h).1, by have := (qual q h).2.1; omega⟩,
    ?_, by decide, ?_, ?_, fun q h => (qual q h).2.1, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp hQ
    have hlarge := (qual p hQ).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  · intro p hp hQ
    have hlarge := (qual p hQ).2.1
    have hnot137 := (qual p hQ).2.2.1
    have hnot547 := (qual p hQ).2.2.2
    simp only [BudgetWalk.fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · simpa only [supply] using ledger
  · simpa only [supply] using below
  · simpa only [supply] using near
