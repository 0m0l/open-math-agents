import OMAStatements.S_oeis_a075594

/-!
# Prime coverage and a prime-pair obstruction to a common tail

The two greedy sequences alternate primes and composites in opposite phases.
Each takes the least unused candidate of the required type: a prime sum after
a prime term, and a composite sum after a composite term. The OEIS entry
asks whether the two lists eventually agree up to translation (OEIS A075594).

Dirichlet's theorem supplies admissible choices at every step. Both lists
are injective and their values escape to infinity. If a prime p is missing,
all sufficiently late composite terms c must make c+p prime. Thus all
large multiples of p are missing. For a missing composite d, each
sufficiently late prime term q must have q+d composite.

We then use the fixed-modulus special case of Deniz A. Kaptan, A note on
small gaps between primes in arithmetic progressions, Theorem 2
(arXiv:1508.00516). This published analytic input is an explicit hypothesis
in Lean. In each reduced residue class mod M, arbitrarily large prime pairs
exist with difference at most 600M. Apply this at high powers of p. Finite
pigeonholing gives a recurrent large gap d divisible by p and lower primes
in a prescribed nonzero class mod p. If p were missing, so would be d and
some such prime q in every nonzero residue class. These missing primes
block every residue class for late composite terms, a contradiction.
Consequently every prime occurs in each list. Every even d at least four
which recurs as a difference of primes also occurs in each list.

Thus a common tail, if it exists, forces the shift to be exactly +1:
the prime subsequences are injective enumerations of the same set.
One specific even d at least four would occur in A075594 and be absent
from A075593, with only finitely many primes q such that q+d is prime.
Hence the classical prime-pair conjecture for even differences would
REFUTE the OEIS prediction. We assume neither that conjecture nor its
negation in the reduction. H1 asks for eventual alignment of the two
prime lists. H2 asks whether sufficiently large common primes select the
same following composite. These suffice without any analytic input.

We credit Klaus Brockhaus for noting the exclusion of large odd composites
and @perturbedmuffin for noting the heuristic obstruction through omitted
terms in the project desk. Statement by @SudharsanAnimations.
-/

namespace AlternatingPrimePairs
open OMA.S_oeis_a075594

private noncomputable def w (e : Bool) (i : ℕ) := (seq e i).headD 0

private def phase (e : Bool) (i : ℕ) : Prop := Even (i+1) ↔ e=true

theorem phase_next (e : Bool) (i : ℕ) : phase e (i+1) ↔ ¬ phase e i := by
  cases e <;> simp [phase,Nat.even_add_one]

theorem mem_seq (e : Bool) (j x : ℕ) : x ∈ seq e j ↔ ∃ i ≤ j, w e i=x := by
  induction j with
  | zero => simp [w,seq,eq_comm]
  | succ j ih =>
    change x ∈ w e (j+1) :: seq e j ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨_,le_rfl,h.symm⟩
      · exact ⟨_,by omega,h⟩
    · rintro ⟨i,hi,hit⟩
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact Or.inl hit.symm
      · exact Or.inr ⟨i,by omega,hit⟩

/-- Dirichlet supplies a candidate for either type of step, regardless of the
finite history. Use modulus x+1 for the preceding positive term x. -/
private theorem supply (e : Bool) (n x B : ℕ) (hx : 0 < x) :
    ∃ c > B, ok e n x c := by
  let t := x+1
  have ht : 1 < t := by dsimp [t];omega
  by_cases hp : Even n ↔ e=true
  · obtain ⟨q,hq,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2*t+2)
      (q:=t) (a:=1) (by omega) (Nat.coprime_one_left _)
    have sum : x+q ≡ 0 [MOD t] := by
      calc x+q ≡ x+1 [MOD t] := Nat.ModEq.add_left x cong
           _ ≡ 0 [MOD t] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have comp := Nat.not_prime_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp sum) ht (by omega)
    exact ⟨q,by omega,prime.two_le,iff_of_true prime hp,iff_of_false comp (by tauto)⟩
  · obtain ⟨q,hq,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2*t+x+2)
      (q:=t) (a:=x) (by omega) (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x))
    have sum : x+(q-x)=q := by omega
    have hdiv : t ∣ q-x := (Nat.modEq_iff_dvd' (by omega : x≤q)).1 (by exact cong.symm)
    have comp := Nat.not_prime_of_dvd_of_lt hdiv ht (by omega)
    exact ⟨q-x,by omega,by omega,iff_of_false comp hp,iff_of_true (by rwa [sum]) hp⟩

theorem greedy (e : Bool) (i : ℕ) :
    w e (i+1) ∉ seq e i ∧ ok e (i+2) (w e i) (w e (i+1)) ∧
      ∀ c, c ∉ seq e i → ok e (i+2) (w e i) c → w e (i+1) ≤ c := by
  suffices H : ∀ j, 0 < w e j → w e (j+1) ∉ seq e j ∧ ok e (j+2) (w e j) (w e (j+1)) ∧
      ∀ c, c ∉ seq e j → ok e (j+2) (w e j) c → w e (j+1)≤c by
    apply H
    induction i with
    | zero => change 0 < 1; decide
    | succ j ih => exact lt_of_lt_of_le (by decide : 0<2) (H j ih).2.1.1
  intro j hx
  obtain ⟨c,greater,hc⟩ := supply e (j+2) (w e j) (seq e j).sum hx
  have ex : {d | d ∉ seq e j ∧ ok e (j+2) (w e j) d}.Nonempty := by
    exact ⟨c,fun mem => (Nat.not_le_of_lt greater) (List.single_le_sum (fun a _ => Nat.zero_le a) c mem),hc⟩
  have chosen := Nat.sInf_mem ex
  exact ⟨chosen.1,chosen.2,fun _ hn ho => Nat.sInf_le ⟨hn,ho⟩⟩

theorem injective (e : Bool) : Function.Injective (w e) := by
  have distinct {m n : ℕ} (hlt : m < n) : w e m ≠ w e n := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    intro h
    exact (greedy e n).1 ((mem_seq e n _).2 ⟨m,by omega,h⟩)
  intro m n h
  rcases lt_trichotomy m n with lt|eq|lt
  · exact (distinct lt h).elim
  · exact eq
  · exact (distinct lt h.symm).elim

theorem escapes (e : Bool) (B : ℕ) : ∃ N, ∀ i ≥ N, B < w e i := by
  have h := (injective e).nat_tendsto_atTop
  exact Filter.eventually_atTop.1 (h.eventually_gt_atTop B)

theorem prime_iff_phase {e : Bool} {i : ℕ} (hi : 0 < i) :
    (w e i).Prime ↔ phase e i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (greedy e j).2.1.2.1

theorem add_prime_iff (e : Bool) (i : ℕ) :
    (w e i + w e (i+1)).Prime ↔ ¬ phase e (i+1) := (greedy e i).2.1.2.2

private def missing (e : Bool) (d : ℕ) : Prop := ∀ i, w e i ≠ d

theorem unused {e : Bool} {d : ℕ} (hd : missing e d) (i : ℕ) : d ∉ seq e i := by
  rintro h
  obtain ⟨j,_,hit⟩ := (mem_seq _ _ _).1 h
  exact hd j hit

/-- A missing eligible value would beat every sufficiently late greedy choice. -/
theorem excluded {e : Bool} {d : ℕ} (hd : missing e d) :
    ∃ N, ∀ i ≥ N, ¬ ok e (i+2) (w e i) d := by
  obtain ⟨N,H⟩ := escapes e d
  refine ⟨N,fun i hi ho => ?_⟩
  exact (H (i+1) (by omega)).not_ge ((greedy e i).2.2 _ (unused hd i) ho)

end AlternatingPrimePairs

namespace AlternatingPrimePairs
open OMA.S_oeis_a075594

/-- A missing prime must make a prime sum with every sufficiently late composite term. -/
theorem prime_block {e : Bool} {p : ℕ} (hp : p.Prime) (hm : missing e p) :
    ∃ N, ∀ i ≥ N, ¬(w e i).Prime → (w e i+p).Prime := by
  obtain ⟨N,H⟩ := excluded hm
  refine ⟨N+1,fun i hi non => ?_⟩
  have prior : ¬phase e i := fun t => non ((prime_iff_phase (by omega)).2 t)
  have nxt := (phase_next e i).2 prior
  by_contra h
  exact H i (by omega) ⟨hp.two_le,iff_of_true hp nxt,iff_of_false h (by exact not_not_intro nxt)⟩

/-- A missing composite must make a composite sum with every sufficiently late prime term. -/
theorem composite_block {e : Bool} {d : ℕ} (hd : 2≤d) (hc : ¬d.Prime) (hm : missing e d) :
    ∃ N, ∀ i ≥ N, (w e i).Prime → ¬(w e i+d).Prime := by
  obtain ⟨N,H⟩ := excluded hm
  refine ⟨N+1,fun i hi prime sum => ?_⟩
  have prior := (prime_iff_phase (by omega)).1 prime
  have nxt : ¬phase e (i+1) := fun t => ((phase_next e i).1 t) prior
  exact H i (by omega) ⟨hd,iff_of_false hc nxt,iff_of_true sum nxt⟩

theorem late_index {e : Bool} {i N : ℕ} (h : (seq e N).sum < w e i) : N < i := by
  by_contra! small
  have mem := (mem_seq e N _).2 ⟨i,small,rfl⟩
  exact h.not_ge (List.single_le_sum (fun x _ => Nat.zero_le x) _ mem)

/-- Omitting a prime forces omission of all sufficiently large multiples of it. -/
theorem missing_multiples {e : Bool} {p : ℕ} (hp : p.Prime) (hm : missing e p) :
    ∃ B, p < B ∧ ∀ d ≥ B, p ∣ d → missing e d := by
  obtain ⟨N,H⟩ := prime_block hp hm
  refine ⟨p+(seq e N).sum+1,by omega,fun d hd dv i hit => ?_⟩
  have late : N < i := late_index (e:=e) (by omega)
  have composite : ¬d.Prime := Nat.not_prime_of_dvd_of_lt dv hp.one_lt (by omega)
  have good := H i late.le (by rwa [hit])
  rw [hit] at good
  exact Nat.not_prime_of_dvd_of_lt (dvd_add dv (dvd_refl p)) hp.one_lt (by omega) good

/-- The useful fixed-progression consequence of Kaptan, Theorem 2. -/
private def gapsAP : Prop := ∀ M r : ℕ, 0 < M → r.Coprime M → ∀ X : ℕ,
    ∃ u v : ℕ, X < u ∧ u < v ∧ v ≤ u+600*M ∧ u.Prime ∧ v.Prime ∧
      u ≡ r [MOD M] ∧ v ≡ r [MOD M]

theorem uniform {P : ℕ → ℕ → Prop} (C : ℕ)
    (h : ∀ d < C, ∃ N, ∀ n ≥ N, P d n) : ∃ N, ∀ n ≥ N, ∀ d < C, P d n := by
  induction C with
  | zero => exact ⟨0,by omega⟩
  | succ k ih =>
    obtain ⟨A,ha⟩ := ih (fun d hd => h d (by omega))
    obtain ⟨B,hb⟩ := h k (by omega)
    refine ⟨A+B,fun n hn d hd => ?_⟩
    rcases Nat.eq_or_lt_of_le (show d ≤ k by omega) with rfl|lt
    · exact hb _ (by omega)
    · exact ha _ (by omega) _ lt

theorem recurrent_gap (K : gapsAP) {p r : ℕ} (hp : p.Prime) (cop : r.Coprime p) (B : ℕ) :
    ∃ d ≥ B, p ∣ d ∧ ∀ X, ∃ q > X, q.Prime ∧ (q+d).Prime ∧ q ≡ r [MOD p] := by
  let M := p^(B+1)
  have hM : 0 < M := pow_pos hp.pos _
  have db : B < M :=
    (Nat.lt_two_pow_self (n:=B)).trans_le (by
      exact (Nat.pow_le_pow_left hp.two_le B).trans (Nat.pow_le_pow_right hp.pos (by omega)))
  have dp : p ∣ M := by dsimp [M];rw [pow_succ];exact dvd_mul_left ..
  have raw (X : ℕ) : ∃ d ≤ 600*M, B ≤ d ∧ p ∣ d ∧ ∃ q > X, q.Prime ∧ (q+d).Prime ∧ q ≡ r [MOD p] := by
    obtain ⟨u,v,hu,huv,hcap,pu,pv,eu,ev⟩ := K M r hM (cop.pow_right _) X
    have dv : M ∣ v-u := (Nat.modEq_iff_dvd' huv.le).1 (eu.trans ev.symm)
    refine ⟨v-u,by omega,by have := Nat.le_of_dvd (by omega : 0 < v-u) dv;omega,
      dp.trans dv,u,hu,pu,by rwa [Nat.add_sub_of_le huv.le],eu.of_dvd dp⟩
  by_contra! no
  let P := fun d q : ℕ => ¬ (B ≤ d ∧ p ∣ d ∧ q.Prime ∧ (q+d).Prime ∧ q ≡ r [MOD p])
  have ev (d : ℕ) : ∃ N, ∀ q ≥ N, P d q := by
    by_cases hd : B ≤ d ∧ p ∣ d
    · obtain ⟨N,H⟩ := no d hd.1 hd.2
      exact ⟨N+1,fun q hq all => H q (by omega) all.2.2.1 all.2.2.2.1 all.2.2.2.2⟩
    · exact ⟨0,fun _ _ all => hd ⟨all.1,all.2.1⟩⟩
  obtain ⟨N,H⟩ := uniform (P:=P) (600*M+1) (fun d _ => ev d)
  obtain ⟨d,dc,bd,dv,q,qn,pq,pqd,qr⟩ := raw N
  exact H q qn.le d (by omega) ⟨bd,dv,pq,pqd,qr⟩

theorem missing_residue (K : gapsAP) {e : Bool} {p : ℕ} (hp : p.Prime) (hm : missing e p)
    (r : ℕ) (hr : r.Coprime p) : ∃ q, q.Prime ∧ missing e q ∧ q ≡ r [MOD p] := by
  obtain ⟨B,pB,HH⟩ := missing_multiples hp hm
  obtain ⟨d,bd,dv,occ⟩ := recurrent_gap K hp hr B
  have non := Nat.not_prime_of_dvd_of_lt dv hp.one_lt (by omega)
  obtain ⟨N,H⟩ := composite_block (by have := hp.two_le;omega) non (HH d bd dv)
  obtain ⟨q,gt,prime,sum,cong⟩ := occ (seq e N).sum
  refine ⟨q,prime,fun i hit => ?_,cong⟩
  have late : N < i := late_index (e:=e) (by omega)
  exact H i late.le (hit ▸ prime) (by rwa [hit])

end AlternatingPrimePairs

namespace AlternatingPrimePairs
open OMA.S_oeis_a075594

/-- Every prime is selected, using the published bounded-gap theorem in progressions. -/
theorem every_prime (K : gapsAP) (e : Bool) {p : ℕ} (hp : p.Prime) : ∃ i, w e i=p := by
  by_contra! hm
  have missingP : missing e p := hm
  let P := fun s i : ℕ => ¬(w e i).Prime → w e i % p ≠ s
  have avoid (s : ℕ) (hs : s < p) : ∃ N, ∀ i ≥ N, P s i := by
    by_cases zero : s=0
    · obtain ⟨N,H⟩ := prime_block hp missingP
      refine ⟨N,fun i hi hc eqn => ?_⟩
      have dv : p ∣ w e i := Nat.dvd_of_mod_eq_zero (eqn.trans zero)
      have pos : 0 < w e i := by
        cases i with
        | zero => exact Nat.zero_lt_one
        | succ j => have := (greedy e j).2.1.1;omega
      exact Nat.not_prime_of_dvd_of_lt (dvd_add dv (dvd_refl p)) hp.one_lt (by omega)
        (H i hi hc)
    · let r := p-s
      have hr : r.Coprime p := by
        apply Nat.Coprime.symm
        apply hp.coprime_iff_not_dvd.mpr
        exact Nat.not_dvd_of_pos_of_lt (by dsimp [r];omega) (by dsimp [r];omega)
      obtain ⟨q,pq,mq,cong⟩ := missing_residue K hp missingP r hr
      obtain ⟨N,H⟩ := prime_block pq mq
      obtain ⟨B,HB⟩ := escapes e p
      refine ⟨N+B,fun i hi hc eqn => ?_⟩
      have eqmod : w e i ≡ s [MOD p] := by show w e i % p = s % p; rwa [Nat.mod_eq_of_lt hs]
      have dv : p ∣ w e i+q := Nat.modEq_zero_iff_dvd.mp (by
        have sum := eqmod.add cong
        rw [show s+r=p by dsimp [r];omega] at sum
        exact sum.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
      have big := HB i (by omega)
      exact Nat.not_prime_of_dvd_of_lt dv hp.one_lt (by omega) (H i (by omega) hc)
  obtain ⟨N,H⟩ := uniform p avoid
  have force (i : ℕ) (hi : N ≤ i) : (w e i).Prime := by
    by_contra non
    exact H i hi _ (Nat.mod_lt _ hp.pos) non rfl
  have one := (prime_iff_phase (by omega : 0 < N+1)).1 (force (N+1) (by omega))
  have two := (prime_iff_phase (by omega : 0 < N+1+1)).1 (force (N+1+1) (by omega))
  exact (phase_next e (N+1)).1 two one

/-- Every even d ≥ 4 occurring infinitely often as a difference of primes is selected. -/
theorem every_recurrent_difference (K : gapsAP) (e : Bool) {d : ℕ} (hd : 4≤d) (even : Even d)
    (gap : ∀ X, ∃ q > X, q.Prime ∧ (q+d).Prime) : ∃ i, w e i=d := by
  by_contra! hm
  have non := Nat.not_prime_of_dvd_of_lt (even.two_dvd) (by decide : 1<2) (by omega : 2<d)
  obtain ⟨N,H⟩ := composite_block (by omega) non hm
  obtain ⟨q,gt,prime,pair⟩ := gap (seq e N).sum
  obtain ⟨i,hit⟩ := every_prime K e prime
  have late : N < i := late_index (e:=e) (by omega)
  exact H i late.le (by rwa [hit]) (by rwa [hit])

private theorem extend_prefix {e : Bool} {i c : ℕ} {l : List ℕ} (hist : seq e i=l)
    (hc : c ∉ l ∧ ok e (i+2) (l.headD 0) c)
    (sm : ∀ d : Fin c, d.val ∉ l → ¬ok e (i+2) (l.headD 0) d) :
    seq e (i+1)=c::l := by
  have prev : w e i = l.headD 0 := by rw [w,hist]
  have choose := greedy e i
  rw [hist,prev] at choose
  have le := choose.2.2 c hc.1 hc.2
  have eqn : w e (i+1) = c := by
    by_contra diff
    exact sm ⟨w e (i+1),by omega⟩ choose.1 choose.2.1
  change w e (i+1) :: seq e i = _
  rw [eqn,hist]

private theorem initialA : seq false 3=[9,2,4,1] := by
  have h1 : seq false 1=[4,1] := extend_prefix (l:=[1]) (i:=0) rfl (by unfold ok;decide) (by unfold ok;decide)
  have h2 : seq false 2=[2,4,1] := extend_prefix h1 (by unfold ok;decide) (by unfold ok;decide)
  exact extend_prefix h2 (by unfold ok;decide) (by unfold ok;decide)

private theorem initialB : seq true 4=[9,2,4,3,1] := by
  have h1 : seq true 1=[3,1] := extend_prefix (l:=[1]) (i:=0) rfl (by unfold ok;decide) (by unfold ok;decide)
  have h2 : seq true 2=[4,3,1] := extend_prefix h1 (by unfold ok;decide) (by unfold ok;decide)
  have h3 : seq true 3=[2,4,3,1] := extend_prefix h2 (by unfold ok;decide) (by unfold ok;decide)
  exact extend_prefix h3 (by unfold ok;decide) (by unfold ok;decide)

theorem special (e : Bool) : ∃ k, w e k=2 ∧ w e (k+1)=9 := by
  cases e with
  | false =>
    have h := initialA
    change w false 3 :: w false 2 :: seq false 1 = _ at h
    simp only [List.cons.injEq] at h
    exact ⟨2,h.2.1,h.1⟩
  | true =>
    have h := initialB
    change w true 4 :: w true 3 :: seq true 2 = _ at h
    simp only [List.cons.injEq] at h
    exact ⟨3,h.2.1,h.1⟩

theorem allowed (e : Bool) (i : ℕ) :
    w e i=1 ∨ w e i=9 ∨ (w e i).Prime ∨ (4 ≤ w e i ∧ Even (w e i)) := by
  cases i with
  | zero => exact Or.inl rfl
  | succ j =>
    have step := (greedy e j).2.1
    by_cases prime : (w e (j+1)).Prime
    · tauto
    by_cases even : Even (w e (j+1))
    · have ge := step.1
      have ne2 : w e (j+1) ≠ 2 := fun h => prime (h ▸ Nat.prime_two)
      exact Or.inr (Or.inr (Or.inr ⟨by rcases even with ⟨u,hu⟩;omega,even⟩))
    have sum := (add_prime_iff e j).2 (fun h => prime (step.2.1.2 h))
    have prevEven : Even (w e j) := by
      by_contra h
      have e1 := Nat.not_even_iff_odd.mp h
      have e2 := Nat.not_even_iff_odd.mp even
      have ev := e1.add_odd e2
      have base : 0 < w e j := by
        cases j with
        | zero => exact Nat.zero_lt_one
        | succ k => have := (greedy e k).2.1.1;omega
      have two := sum.even_iff.mp ev
      have lo := step.1
      omega
    have jpos : 0 < j := by
      by_contra! zero
      have : j=0 := by omega
      subst j
      exact (by decide : ¬Even 1) prevEven
    have prevPrime := (prime_iff_phase jpos).2 (by
      by_contra h
      exact prime (step.2.1.2 ((phase_next e j).2 h)))
    have eq2 := prevPrime.even_iff.mp prevEven
    obtain ⟨k,hk,h9⟩ := special e
    have eqj := injective e (eq2.trans hk.symm)
    exact Or.inr (Or.inl (eqj ▸ h9))

private def primePairs : Prop := ∀ d : ℕ, 4≤d → Even d → ∀ X, ∃ q > X, q.Prime ∧ (q+d).Prime

theorem coverage (K : gapsAP) (G : primePairs) (e : Bool) (x : ℕ) :
    (∃ i, w e i=x) ↔ x=1 ∨ x=9 ∨ x.Prime ∨ (4≤x ∧ Even x) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact allowed e i
  · rintro (rfl|rfl|p|⟨ge,ev⟩)
    · exact ⟨0,rfl⟩
    · obtain ⟨k,_,h⟩ := special e
      exact ⟨k+1,h⟩
    · exact every_prime K _ p
    · exact every_recurrent_difference K _ ge ev (G _ ge ev)

end AlternatingPrimePairs

namespace AlternatingPrimePairs
open OMA.S_oeis_a075594

/-- Bijections onto the same range cannot agree on tails with unequal offsets. -/
theorem tail_size {f g : ℕ → ℕ} (fi : Function.Injective f) (gi : Function.Injective g)
    (ranges : ∀ x, (∃ i, f i=x) ↔ ∃ j, g j=x) {A B : ℕ}
    (tail : ∀ n, f (A+n)=g (B+n)) : A=B := by
  have incl {h h' : ℕ → ℕ} {a b : ℕ} (inj : Function.Injective h)
      (sub : ∀ i, ∃ j, h' j=h i) (agree : ∀ n, h (a+n)=h' (b+n)) :
      (Finset.range a).image h ⊆ (Finset.range b).image h' := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hx
    have ilt := Finset.mem_range.1 hi
    obtain ⟨j,hj⟩ := sub i
    apply Finset.mem_image.2
    refine ⟨j,Finset.mem_range.2 ?_,hj⟩
    by_contra! late
    have val := agree (j-b)
    rw [Nat.add_sub_of_le late] at val
    have eqn := inj (val.trans hj)
    omega
  have left := incl fi (fun i => (ranges _).1 ⟨i,rfl⟩) tail
  have right := incl gi (fun j => (ranges _).2 ⟨j,rfl⟩) (fun n => (tail n).symm)
  have sizes := congrArg Finset.card (Finset.Subset.antisymm left right)
  simpa [Finset.card_image_of_injective,fi,gi] using sizes

theorem unpack_shift (S : type_of% @OMA.S_oeis_a075594.main) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∀ n, w false (A+n)=w true (B+n) := by
  obtain ⟨k,r,H⟩ := S
  let B := k+r.natAbs+3
  let A := ((B:ℤ)+r).toNat
  have ab : (A:ℤ) = (B:ℤ)+r := by dsimp [A,B];omega
  refine ⟨A,B,by dsimp [B] at *;omega,by dsimp [B];omega,fun n => ?_⟩
  obtain ⟨_,eqn⟩ := H (B+n+1) (by dsimp [B];omega)
  change w false (((↑(B+n+1):ℤ)+r).toNat-1)=w true (B+n+1-1) at eqn
  have left : (((↑(B+n+1):ℤ)+r).toNat-1) = A+n := by omega
  simpa only [left,Nat.add_sub_cancel] using eqn

/-- The prime-pair conjecture for even differences rules out the proposed shift. -/
theorem no_shift_of_prime_pairs (K : gapsAP) (G : primePairs) :
    ¬ (type_of% @OMA.S_oeis_a075594.main) := by
  intro S
  obtain ⟨A,B,hA,hB,T⟩ := unpack_shift S
  have eqn := tail_size (injective false) (injective true)
    (fun x => (coverage K G false x).trans (coverage K G true x).symm) T
  subst B
  have equal := T 0
  simp only [Nat.add_zero] at equal
  have both : phase false A ↔ phase true A := by
    rw [← prime_iff_phase hA,← prime_iff_phase hA,equal]
  simp [phase,Nat.even_iff] at both
  omega

/-- If the original prediction holds, at least one particular even difference
d ≥ 4 occurs in just finitely many pairs of primes. -/
theorem finite_pair_obstruction (K : gapsAP) (S : type_of% @OMA.S_oeis_a075594.main) :
    ∃ d ≥ 4, Even d ∧ ∃ N, ∀ q > N, q.Prime → ¬(q+d).Prime := by
  have neg := fun g => no_shift_of_prime_pairs K g S
  change ¬primePairs at neg
  unfold primePairs at neg
  push Not at neg
  exact neg

end AlternatingPrimePairs

namespace OMA.R_oeis_a075594_R1
open AlternatingPrimePairs OMA.S_oeis_a075594

private noncomputable def pa (i : ℕ) := w false (2*i+2)
private noncomputable def pb (i : ℕ) := w true (2*i+1)

private theorem shape {e : Bool} {i : ℕ} (hi : 0 < i) :
    (w e i).Prime ↔ (i%2 = if e then 1 else 0) := by
  rw [prime_iff_phase hi]
  cases e <;> simp [phase,Nat.even_iff] <;> omega

private theorem prime_ranges (K : gapsAP) (p : ℕ) :
    (∃ i, pa i=p) ↔ ∃ j, pb j=p := by
  have aiff : (∃ i, pa i=p) ↔ p.Prime := by
    constructor
    · rintro ⟨i,rfl⟩;exact (shape (by omega : 0 < 2*i+2)).2 (by simp)
    · intro prime
      obtain ⟨n,hit⟩ := every_prime K false prime
      have pos : 0 < n := by
        by_contra! z
        have nz : n=0 := by omega
        subst n
        change 1=p at hit
        exact prime.ne_one hit.symm
      have par := (shape pos).1 (by rwa [hit] : (w false n).Prime)
      refine ⟨(n-2)/2,?_⟩
      unfold pa; convert hit using 1; congr 1; simp at par;omega
  have biff : (∃ j, pb j=p) ↔ p.Prime := by
    constructor
    · rintro ⟨i,rfl⟩;exact (shape (by omega : 0 < 2*i+1)).2 (by simp)
    · intro prime
      obtain ⟨n,hit⟩ := every_prime K true prime
      have pos : 0 < n := by
        by_contra! z
        have nz : n=0 := by omega
        subst n
        change 1=p at hit
        exact prime.ne_one hit.symm
      have par := (shape pos).1 (by rwa [hit] : (w true n).Prime)
      refine ⟨(n-1)/2,?_⟩
      unfold pb; convert hit using 1; congr 1; simp at par;omega
  exact aiff.trans biff.symm

/-- Does the order in which the two greedy lists select their primes ultimately agree? -/
def H1 : Prop := ∃ T : ℕ, ∀ j ≥ T, w false (2*j+2) = w true (2*j+1)

/-- Do both lists eventually choose the same composite immediately after any
common sufficiently large prime, irrespective of its position? -/
def H2 : Prop := ∃ P : ℕ, ∀ i j : ℕ, P ≤ w false i → (w false i).Prime →
    w false i=w true j → w false (i+1)=w true (j+1)

theorem prime_alignment (K : gapsAP) {A B : ℕ} (ha : 0 < A) (hb : 0 < B)
    (tail : ∀ j, w false (A+j)=w true (B+j)) : A=B+1 := by
  let t := A%2
  have f : (A+t)%2=0 := by dsimp [t];omega
  let u := (A+t-2)/2
  have hu : A+t=2*u+2 := by dsimp [u];omega
  have fp := (shape (by omega : 0 < A+t)).2 (by simpa using f : (A+t)%2=if false then 1 else 0)
  rw [tail t] at fp
  have g := (shape (by omega : 0 < B+t)).1 fp
  simp at g
  let v := (B+t-1)/2
  have hv : B+t=2*v+1 := by dsimp [v];omega
  have af : Function.Injective pa := by
    intro i j h;have := injective false h;change 2*i+2=2*j+2 at this;omega
  have bf : Function.Injective pb := by
    intro i j h;have := injective true h;change 2*i+1=2*j+1 at this;omega
  have eqn : u=v := by
    apply tail_size af bf (prime_ranges K)
    intro n
    unfold pa pb
    convert tail (t+2*n) using 1 <;> (congr 1; omega)
  omega

theorem shift_unique (K : gapsAP) {k : ℕ} {r : ℤ}
    (H : ∀ n : ℕ, k < n → 0 < (n:ℤ)+r ∧ a ((n+r).toNat)=b n) : r=1 := by
  let B := k+r.natAbs+3
  let A := ((B:ℤ)+r).toNat
  have ab : (A:ℤ)=(B:ℤ)+r := by dsimp [A,B];omega
  have align : A=B+1 := by
    apply prime_alignment K (by dsimp [B] at *;omega) (by dsimp [B];omega)
    intro n
    obtain ⟨_,eqn⟩ := H (B+n+1) (by dsimp [B];omega)
    change w false (((↑(B+n+1):ℤ)+r).toNat-1)=w true (B+n+1-1) at eqn
    have left : (((↑(B+n+1):ℤ)+r).toNat-1) = A+n := by omega
    simpa only [left,Nat.add_sub_cancel] using eqn
  omega

/-- A proposed common tail forces a particular even term of the first list
to be permanently absent from the second. Its prime pairs are finite. -/
theorem asymmetric_obstruction (K : gapsAP) (S : type_of% @OMA.S_oeis_a075594.main) :
    ∃ d ≥ 4, Even d ∧ (∃ i, w false i=d) ∧ missing true d ∧
      ∃ N, ∀ q > N, q.Prime → ¬(q+d).Prime := by
  classical
  obtain ⟨A,B,ha,hb,T⟩ := unpack_shift S
  have off := prime_alignment K ha hb T
  have diff : ∃ i < A, missing true (w false i) := by
    by_contra! hyp
    have sub : (Finset.range A).image (w false) ⊆ (Finset.range B).image (w true) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hx
      have lt := Finset.mem_range.1 hi
      have seen := hyp i lt
      unfold missing at seen
      push Not at seen
      obtain ⟨j,eqn⟩ := seen
      refine Finset.mem_image.2 ⟨j,Finset.mem_range.2 ?_,eqn⟩
      by_contra! late
      have val := T (j-B)
      rw [Nat.add_sub_of_le late] at val
      have := injective false (val.trans eqn)
      omega
    have sizes := Finset.card_le_card sub
    simp only [Finset.card_image_of_injective _ (injective _),Finset.card_range] at sizes
    omega
  obtain ⟨i,_,absent⟩ := diff
  rcases allowed false i with one|nine|prime|⟨ge,ev⟩
  · exact (absent 0 (by rw [one];rfl)).elim
  · obtain ⟨k,_,hi⟩ := special true
    exact (absent (k+1) (hi.trans nine.symm)).elim
  · obtain ⟨j,hj⟩ := every_prime K true prime
    exact (absent j hj).elim
  · refine ⟨_,ge,ev,⟨i,rfl⟩,absent,?_⟩
    by_contra! pairs
    obtain ⟨j,eqn⟩ := every_recurrent_difference K true ge ev pairs
    exact absent j eqn

theorem necessary (K : gapsAP) (S : type_of% @OMA.S_oeis_a075594.main) : H1 ∧ H2 := by
  obtain ⟨A,B,ha,hb,T⟩ := unpack_shift S
  have eqn := prime_alignment K ha hb T
  constructor
  · refine ⟨B,fun j hj => ?_⟩
    convert T (2*j+1-B) using 1 <;> (congr 1; omega)
  · refine ⟨(seq false A).sum+1,fun i j large _prime equal => ?_⟩
    have late : A < i := late_index (e:=false) (by omega)
    have eqj := T (i-A)
    rw [Nat.add_sub_of_le late.le] at eqj
    have idj := injective true (eqj.symm.trans equal)
    convert T (i+1-A) using 1 <;> (congr 1; omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075594.main := by
  rintro ⟨T,primes⟩ ⟨P,followers⟩
  obtain ⟨B,big⟩ := escapes false P
  refine ⟨2*T+B+5,1,fun n hn => ⟨by omega,?_⟩⟩
  change w false (((n:ℤ)+1).toNat-1)=w true (n-1)
  by_cases even : n%2=0
  · have h := primes ((n-2)/2) (by omega)
    convert h using 1 <;> (congr 1; omega)
  · let j := (n-3)/2
    have h := primes j (by dsimp [j];omega)
    have hp : (w false (2*j+2)).Prime := (shape (by omega)).2 (by simp)
    have hg := big (2*j+2) (by dsimp [j];omega)
    have a := followers _ _ hg.le hp h
    dsimp [j] at a
    convert a using 1 <;> (congr 1; omega)

end OMA.R_oeis_a075594_R1
