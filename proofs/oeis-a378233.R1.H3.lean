import OMAReductions.R_oeis_a378233_R1
import Mathlib

/-!
Prime order in OEIS A378233, by David James Sycamore and Michael De Vlieger.
The Lean statement is due to Sudharsan Rajendiran. This proves R1.H3.

Credit to @loredan1994 for the reduction, the adjacent-prime obstruction,
the initial certified evaluator and the eventual-order argument. The
preliminary lemmas below are adapted from that contributor's public work
at commit 7a4979d2993f5677a3a39652cc4d8f46805eaa60 in
github.com/loredan1994/open-math-agents/tree/7a4979d2993f5677a3a39652cc4d8f46805eaa60/research/a378233.
I extended the table and kept only the prerequisites for the obstruction.

Thanks also to @wzwzwz9394's project note suggesting an injection involving
the preceding prime. The argument here forces a particular selector in a
three-term window. It charges *all* its earlier uses injectively to carriers
of a missing prime, and compares these with an explicit set of forced
multipliers. This eliminates the large finite cutoff.
-/

namespace PrimeGap378233
open OMA.S_oeis_a378233

noncomputable abbrev pick (k : ℕ) := thePrime (a (k+1)*a (k+2))

theorem picked_spec (k : ℕ) : (pick k).Prime ∧
    IsLeast {m : ℕ | 0 < m ∧ m ∉ terms k ∧ pick k ∣ m} (a (k+3)) := output_spec k
end PrimeGap378233

namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem before_birth {p i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (fresh : ∀ j, 0 < j → j < i → ¬ p ∣ a j) :
    a i ≤ p*p ∧ ∀ q, q.Prime → q ∣ a i → q ≤ p := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have p2 := hp.two_le
    by_cases small : i ≤ 2
    · have sm : a i ≤ 2 := by interval_cases i <;> simp_all
      exact ⟨by nlinarith, fun q _ d => (Nat.le_of_dvd (all_pos i hi) d).trans (by omega)⟩
    obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
    let x := a (k+1)*a (k+2)
    have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
    have px : ¬p ∣ x := by
      intro d
      rcases hp.dvd_mul.mp d with d|d
      · exact fresh _ (by omega) (by omega) d
      · exact fresh _ (by omega) (by omega) d
    have dcap : pick k ≤ p := by
      change thePrime x ≤ p
      by_cases kernel : PrimorialKernel x
      · exact (kernel_isLeast xp kernel).2 ⟨hp,px⟩
      have mx : gpf x ≤ p := by
        apply Finset.sup_le
        intro q hq
        have prop := Nat.prime_of_mem_primeFactors hq
        rcases prop.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with e|e
        · exact (ih (k+1) (by omega) (by omega) (fun j pos b => fresh j pos (by omega))).2 q prop e
        · exact (ih (k+2) (by omega) (by omega) (fun j pos b => fresh j pos (by omega))).2 q prop e
      exact (gap_isGreatest xp kernel).1.2.1.le.trans mx
    obtain ⟨prime,spec⟩ := picked_spec k
    have free : pick k*p ∉ terms k := by
      intro mem
      obtain ⟨j,pos,lt,ej⟩ := history_index mem
      exact fresh j pos (by omega) (ej ▸ dvd_mul_left p _)
    have cap := spec.2 (show pick k*p ∈ _ from ⟨Nat.mul_pos prime.pos hp.pos,free,dvd_mul_right ..⟩)
    refine ⟨cap.trans (Nat.mul_le_mul_right _ dcap),?_⟩
    obtain ⟨m,em⟩ := spec.1.2.2
    have mt : m ≤ p := Nat.le_of_mul_le_mul_left (em ▸ cap) prime.pos
    have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (all_pos _ (by omega)) em)
    intro q hq factor
    rw [em] at factor
    rcases hq.dvd_mul.mp factor with l|r
    · exact (Nat.le_of_dvd prime.pos l).trans dcap
    · exact (Nat.le_of_dvd mp r).trans mt

end PrimeGap378233

namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem before_value {p k : ℕ} (hp : p.Prime)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬p ∣ a j) : a (k+3) ≤ pick k*p := by
  apply (picked_spec k).2.2
  refine ⟨Nat.mul_pos (picked_spec k).1.pos hp.pos,?_,dvd_mul_right ..⟩
  intro mem
  obtain ⟨j,hj,b,eq⟩ := history_index mem
  exact fresh j hj b (eq ▸ dvd_mul_left p _)

theorem birth_form {q k : ℕ} (hq : q.Prime)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3)) :
    (pick k=q ∧ a (k+3)=q) ∨ (pick k ≠ q ∧ a (k+3)=pick k*q) := by
  obtain ⟨prime,spec⟩ := picked_spec k
  by_cases eq : pick k=q
  · left
    refine ⟨eq,le_antisymm (spec.2 ⟨hq.pos,?_,eq ▸ dvd_refl q⟩) (Nat.le_of_dvd (all_pos _ (by omega)) hit)⟩
    intro mem
    obtain ⟨j,h,b,ej⟩ := history_index mem
    exact fresh j h b (ej ▸ dvd_refl q)
  · right
    refine ⟨eq,le_antisymm (before_value hq fresh) ?_⟩
    obtain ⟨m,em⟩ := spec.1.2.2
    rw [em] at hit ⊢
    have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (all_pos _ (by omega)) em)
    have qm := (hq.dvd_mul.mp hit).resolve_left (fun d => eq ((Nat.prime_dvd_prime_iff_eq hq prime).mp d).symm)
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd mp qm)

theorem direct_birth_forces_primorial {q k : ℕ} (hq : q.Prime)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (direct : pick k=q) :
    ∀ p, p.Prime → p < q → p ∣ a (k+1)*a (k+2) := by
  let x := a (k+1)*a (k+2)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have mx : gpf x ≤ q := by
    apply Finset.sup_le
    intro d hd
    have prime := Nat.prime_of_mem_primeFactors hd
    rcases prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hd) with e|e
    · exact (before_birth hq (by omega : 0 < k+1) (fun j pos b => fresh j pos (by omega))).2 d prime e
    · exact (before_birth hq (by omega : 0 < k+2) (fun j pos b => fresh j pos (by omega))).2 d prime e
  change thePrime x=q at direct
  by_cases kernel : PrimorialKernel x
  · intro p prime lt
    by_contra no
    have le := (kernel_isLeast xp kernel).2 (show p ∈ _ from ⟨prime,no⟩)
    omega
  · have lt := (gap_isGreatest xp kernel).1.2.1
    omega

theorem missing_predecessor_released {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3))
    (missing : ∀ j, 0 < j → j ≤ k+3 → a j ≠ p) (previous : ¬p ∣ a (k+2)) : a (k+4)=p := by
  have no : ¬p ∣ a (k+3) := by
    rcases birth_form hq fresh hit with ⟨_,eq⟩|⟨_,eq⟩
    · rw [eq]; exact fun d => (ne_of_lt lt) ((Nat.prime_dvd_prime_iff_eq hp hq).mp d)
    · rw [eq]; intro factor
      have pp : p ∣ pick k := (hp.dvd_mul.mp factor).resolve_right
        (fun d => lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
      have ds := picked_spec k
      have pm : p ∉ terms k := by
        intro mem
        obtain ⟨j,pos,b,ej⟩ := history_index mem
        exact missing j pos (by omega) ej
      have pe : p=pick k := (Nat.prime_dvd_prime_iff_eq hp ds.1).mp pp
      have small : a (k+3) ≤ p := ds.2.2 ⟨hp.pos,pm,pe ▸ dvd_refl _⟩
      exact (not_lt_of_ge small) (lt.trans_le (Nat.le_of_dvd (all_pos _ (by omega)) hit))
  let x := a (k+2)*a (k+3)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have top : gpf x ≤ q := by
    apply Finset.sup_le
    intro s hs
    have sp := Nat.prime_of_mem_primeFactors hs
    rcases sp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hs) with d|d
    · exact (before_birth hq (by omega : 0 < k+2) (fun j pos b => fresh j pos (by omega))).2 s sp d
    · exact (before_birth hq (by omega : 0 < k+3) (fun j pos b => fresh j pos (by omega))).2 s sp d
  have pickp : pick (k+1)=p := selects_predecessor xp hp hq lt (dvd_mul_of_dvd_right hit _) (fun d =>
    (hp.dvd_mul.mp d).elim previous no) top neighbors
  have spec := (picked_spec (k+1)).2
  rw [pickp] at spec
  apply le_antisymm (spec.2 ⟨hp.pos,?_,dvd_refl _⟩) (Nat.le_of_dvd (all_pos _ (by omega)) spec.1.2.2)
  intro mem
  obtain ⟨j,pos,b,ej⟩ := history_index mem
  exact missing j pos b ej

end PrimeGap378233

namespace PrimeGap378233

private theorem at_prime {p : ℕ} (hp : p.Prime) :
    primorial p = p * primorial (p-1) := by
  have pp : p-1+1=p := Nat.sub_add_cancel hp.pos
  unfold primorial
  rw [Finset.range_add_one,Finset.filter_insert,if_pos hp,Finset.prod_insert,pp]
  simp

/-- The product of all primes strictly smaller than a prime q exceeds q⁴
from 19 onward. Passing to the next prime at most doubles q by Bertrand,
whereas the primorial gains the preceding prime as a factor. -/
theorem fourth_lt_previous_primorial {q : ℕ} (hq : q.Prime) (large : 19 ≤ q) :
    q^4 < primorial (q-1) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases base : q=19
    · subst q; decide
    have mem : 19 ∈ Nat.primesLE (q-1) :=
      Nat.mem_primesLE.mpr ⟨by omega,by decide⟩
    let S := Nat.primesLE (q-1)
    let p := S.max' ⟨19,mem⟩
    have pin : p ∈ S := S.max'_mem _
    obtain ⟨bound,hp⟩ := Nat.mem_primesLE.mp (show p ∈ Nat.primesLE (q-1) from pin)
    have p19 : 19 ≤ p := S.le_max' _ mem
    have pq : p<q := by omega
    obtain ⟨t,ht,pt,t2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have qt : q ≤ t := by
      by_contra! small
      have tm : t ∈ S := Nat.mem_primesLE.mpr ⟨by omega,ht⟩
      exact (Nat.not_le_of_lt pt) (S.le_max' _ tm)
    have prev := ih p pq hp p19
    calc
      q^4 ≤ (2*p)^4 := Nat.pow_le_pow_left (qt.trans t2) _
      _ = 16*p^4 := by ring
      _ ≤ p*p^4 := Nat.mul_le_mul_right _ (by omega)
      _ < p * primorial (p-1) := Nat.mul_lt_mul_of_pos_left prev hp.pos
      _ = primorial p := (at_prime hp).symm
      _ ≤ primorial (q-1) := primorial_mono bound

theorem missing_prime_below_fourth_from_nineteen {q x : ℕ} (hq : q.Prime)
    (large : 19 ≤ q) (pos : 0 < x) (size : x ≤ q^4) :
    ∃ p < q, p.Prime ∧ ¬ p ∣ x := by
  by_contra! all
  have divides : primorial (q-1) ∣ x := by
    rw [primorial_eq_prod_primesLE]
    apply Finset.prod_primes_dvd
    · intro p pm
      exact (Nat.prime_of_mem_primesLE pm).prime
    · intro p pm
      obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp pm
      exact all p (by omega) hp
  exact (Nat.not_le_of_lt (fourth_lt_previous_primorial hq large))
    ((Nat.le_of_dvd pos divides).trans size)

end PrimeGap378233

namespace PrimeGap378233
open OMA.S_oeis_a378233

/-- From prime 19 onwards a first factor always appears as a semiprime. -/
theorem semiprime_birth_from_nineteen {q k : ℕ} (hq : q.Prime) (large : 19 ≤ q)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3)) :
    a (k+3) = pick k*q := by
  rcases birth_form hq fresh hit with ⟨direct,_⟩|⟨_,eq⟩
  · have b {i : ℕ} (h : 0 < i) (hi : i ≤ k+2) := (before_birth hq h (fun j jp lt => fresh j jp (by omega))).1
    have lim := Nat.mul_le_mul (b (i:=k+1) (by omega) (by omega)) (b (i:=k+2) (by omega) (by omega))
    have cap : a (k+1)*a (k+2) ≤ q^4 := by convert lim using 1; ring
    obtain ⟨p,lt,hp,miss⟩ := missing_prime_below_fourth_from_nineteen hq large
      (Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))) cap
    exact False.elim (miss (direct_birth_forces_primorial hq fresh direct p hp lt))
  · exact eq

theorem following_bound {q k : ℕ} (hq : q.Prime) (large : 19 ≤ q)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3)) :
    pick (k+1) < q ∧ a (k+4) ≤ pick (k+1)*q := by
  let x := a (k+2)*a (k+3)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have b {i : ℕ} (pos : 0 < i) (hi : i ≤ k+3) := before_birth hq pos (fun j jp lt => fresh j jp (by omega))
  have lim := Nat.mul_le_mul (b (i:=k+2) (by omega) (by omega)).1 (b (i:=k+3) (by omega) (by omega)).1
  have xcap : x ≤ q^4 := by dsimp [x]; convert lim using 1; ring
  obtain ⟨p,lt,hp,absent⟩ := missing_prime_below_fourth_from_nineteen hq large xp xcap
  have qx : q ∣ x := dvd_mul_of_dvd_right hit _
  have gap : ¬PrimorialKernel x := fun h => absent (h p q hp hq lt.le qx)
  have g : gpf x ≤ q := by
    apply Finset.sup_le
    intro s hs
    have sp := Nat.prime_of_mem_primeFactors hs
    rcases sp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hs) with d|d
    · exact (b (by omega : 0 < k+2) (by omega)).2 _ sp d
    · exact (b (by omega : 0 < k+3) (by omega)).2 _ sp d
  refine ⟨(gap_isGreatest xp gap).1.2.1.trans_le g,?_⟩
  obtain ⟨pp,spec⟩ := picked_spec (k+1)
  apply spec.2
  refine ⟨Nat.mul_pos pp.pos hq.pos,?_,dvd_mul_right ..⟩
  intro mem
  obtain ⟨j,jp,up,ej⟩ := history_index mem
  by_cases early : j ≤ k+2
  · exact fresh j jp early (ej ▸ dvd_mul_left q _)
  have index : j=k+3 := by omega
  have d : pick (k+1) ∣ a (k+3) := index ▸ ej ▸ dvd_mul_right _ _
  exact (thePrime_spec xp).2 (dvd_mul_of_dvd_right d _)

/-- The step after a prime first divides a term cannot introduce any larger
prime factor, and an absent predecessor gets another chance at the following step. -/
theorem second_chance {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (large : 19 ≤ q) (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) (hit : q ∣ a (k+3))
    (missing : ∀ j, 0 < j → j ≤ k+4 → a j ≠ p)
    (free : ¬p ∣ a (k+4)) : a (k+5) = p := by
  obtain ⟨lt,cap⟩ := following_bound hq large fresh hit
  have S := picked_spec (k+1)
  obtain ⟨m,em⟩ := S.2.1.2.2
  have bound : m ≤ q := Nat.le_of_mul_le_mul_left (em ▸ cap) S.1.pos
  have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (all_pos _ (by omega)) em)
  have first := semiprime_birth_from_nineteen hq large fresh hit
  have nz : ¬p ∣ a (k+3) := by
    rw [first]
    intro d
    have dsel := (hp.dvd_mul.mp d).resolve_right (fun v => pq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp v))
    have S0 := picked_spec k
    have sel := ((Nat.prime_dvd_prime_iff_eq hp S0.1).mp dsel).symm
    have absent : p ∉ terms k := by
      intro mem
      obtain ⟨j,jp,jb,ej⟩ := history_index mem
      exact missing j jp (by omega) ej
    have small := S0.2.2 (show p ∈ _ from ⟨hp.pos,absent,sel ▸ dvd_refl _⟩)
    exact (not_lt_of_ge small) (pq.trans_le (Nat.le_of_dvd (all_pos _ (by omega)) hit))
  let x := a (k+3)*a (k+4)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have top : gpf x ≤ q := by
    apply Finset.sup_le
    intro s hs
    have sp := Nat.prime_of_mem_primeFactors hs
    rcases sp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hs) with d|d
    · exact (before_birth hq (by omega : 0 < k+3) (fun j jp b => fresh j jp (by omega))).2 s sp d
    · rw [em] at d
      rcases sp.dvd_mul.mp d with d|d
      · exact (Nat.le_of_dvd S.1.pos d).trans lt.le
      · exact (Nat.le_of_dvd mp d).trans bound
  have pickp : pick (k+2)=p := selects_predecessor xp hp hq pq (dvd_mul_of_dvd_left hit _) (fun d =>
    (hp.dvd_mul.mp d).elim nz free) top neighbors
  have spec := (picked_spec (k+2)).2
  rw [pickp] at spec
  apply le_antisymm (spec.2 ⟨hp.pos,?_,dvd_refl _⟩) (Nat.le_of_dvd (all_pos _ (by omega)) spec.1.2.2)
  intro mem
  obtain ⟨j,jp,up,ej⟩ := history_index mem
  exact missing j jp up ej

end PrimeGap378233

namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem inversion_requires_sandwich {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 19 ≤ q)
    (pq : p < q) (neighbors : ∀ s, s.Prime → s < q → s ≤ p)
    (tp : 0 < t) (qt : a t=q) (missing : ∀ j, 0 < j → j ≤ t → a j ≠ p) :
    ∃ k, k+5 ≤ t ∧ (∀ j, 0 < j → j ≤ k+2 → ¬q ∣ a j) ∧
      a (k+3)=pick k*q ∧ p ∣ a (k+2) ∧ p ∣ a (k+4) := by
  have qtdiv : q ∣ a t := qt ▸ dvd_refl q
  have ex : ∃ i, 0 < i ∧ q ∣ a i := ⟨t,tp,qtdiv⟩
  let i := Nat.find ex
  obtain ⟨ip,hit⟩ := Nat.find_spec ex
  change 0 < i at ip
  change q ∣ a i at hit
  have it : i ≤ t := Nat.find_min' ex ⟨tp,qtdiv⟩
  have i3 : 3 ≤ i := by
    by_contra! sm
    have low := Nat.le_of_dvd (all_pos _ ip) hit
    interval_cases i <;> simp_all
    omega
  obtain ⟨k,ek⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  have fresh (j) (pos : 0 < j) (b : j ≤ k+2) (d : q ∣ a j) : False :=
    Nat.find_min ex (show j < i by omega) ⟨pos,d⟩
  have born : q ∣ a (k+3) := ek ▸ hit
  have form := semiprime_birth_from_nineteen hq large fresh born
  have diff : a (k+3) ≠ q := by
    have more := Nat.mul_lt_mul_of_pos_right (picked_spec k).1.one_lt hq.pos
    rw [one_mul,← form] at more
    exact more.ne'
  have later : a (k+4) ≠ q := by
    intro eq
    have S := picked_spec (k+1)
    have eqsel := (Nat.prime_dvd_prime_iff_eq S.1 hq).mp (eq ▸ S.2.1.2.2)
    have nex := (thePrime_spec (Nat.mul_pos (all_pos (k+2) (by omega)) (all_pos (k+3) (by omega)))).2
    change ¬pick (k+1) ∣ a (k+2)*a (k+3) at nex
    exact nex (eqsel ▸ dvd_mul_of_dvd_right born _)
  have time : k+5 ≤ t := by
    by_contra! sm
    rcases (show t=k+3 ∨ t=k+4 by omega) with e|e
    · exact diff (e ▸ qt)
    · exact later (e ▸ qt)
  refine ⟨k,time,fresh,form,?_,?_⟩
  · by_contra miss
    have eq := missing_predecessor_released hp hq pq neighbors fresh born
      (fun j pos b => missing j pos (by omega)) miss
    exact missing _ (by omega) (by omega) eq
  · by_contra miss
    have eq := second_chance hp hq pq large neighbors fresh born
      (fun j pos b => missing j pos (by omega)) miss
    exact missing _ (by omega) time eq

end PrimeGap378233

namespace PrimeGap378233
open OMA.S_oeis_a378233

/-- If a smaller prime is still missing at the appearance of some larger
prime as a term, there is already a consecutive pair with this defect.
No assumption of surjectivity is needed. -/
theorem neighboring_defect {t p q : ℕ} (tp : 0 < t) (hp : p.Prime)
    (hq : q.Prime) (pq : p < q) (eq : a t=q)
    (missing : ∀ i, 0 < i → i ≤ t → a i ≠ p) :
    ∃ u v i, u.Prime ∧ v.Prime ∧ u < v ∧ (∀ s, s.Prime → s < v → s ≤ u) ∧
      0 < i ∧ i ≤ t ∧ a i=v ∧ (∀ j, 0 < j → j ≤ i → a j ≠ u) := by
  classical
  let P := fun v => p < v ∧ v.Prime ∧ ∃ i, 0 < i ∧ i ≤ t ∧ a i=v
  have ex : ∃ v, P v := ⟨q,pq,hq,t,tp,le_rfl,eq⟩
  let v := Nat.find ex
  obtain ⟨pv,vp,i,ip,it,ei⟩ := Nat.find_spec ex
  change p < v at pv
  change v.Prime at vp
  change a i=v at ei
  let S := Nat.primesLE (v-1)
  have pin : p ∈ S := Nat.mem_primesLE.mpr ⟨by omega,hp⟩
  let u := S.max' ⟨p,pin⟩
  have uin : u ∈ S := S.max'_mem _
  obtain ⟨ub,up⟩ := Nat.mem_primesLE.mp (show u ∈ Nat.primesLE (v-1) from uin)
  have uv : u < v := by omega
  have pu : p ≤ u := S.le_max' p pin
  refine ⟨u,v,i,up,vp,uv,fun s sp low => S.le_max' s (Nat.mem_primesLE.mpr ⟨by omega,sp⟩),ip,it,ei,?_⟩
  intro j jp ji ej
  by_cases eu : p=u
  · exact missing j jp (by omega) (ej.trans eu.symm)
  · exact Nat.find_min ex uv ⟨lt_of_le_of_ne pu eu,up,j,jp,by omega,ej⟩

end PrimeGap378233

namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem missing_cofactor {p q k : ℕ} (hp : p.Prime) (short : q < 2*p)
    (cap : a (k+3) ≤ pick k*q) (miss : ∀ j, 0 < j → j ≤ k+3 → a j ≠ p)
    (hit : p ∣ a (k+3)) : pick k ≠ p ∧ a (k+3)=pick k*p := by
  obtain ⟨prime,spec⟩ := picked_spec k
  by_cases same : pick k=p
  · have unused : p ∉ terms k := by
      intro mem
      obtain ⟨j,jp,b,eq⟩ := history_index mem
      exact miss j jp (by omega) eq
    have top := spec.2 (show p ∈ _ from ⟨hp.pos,unused,same ▸ dvd_refl _⟩)
    exact False.elim (miss (k+3) (by omega) le_rfl (le_antisymm top (Nat.le_of_dvd (all_pos _ (by omega)) hit)))
  · refine ⟨same,?_⟩
    obtain ⟨m,em⟩ := spec.1.2.2
    have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (all_pos _ (by omega)) em)
    have bound := Nat.le_of_mul_le_mul_left (em ▸ cap) prime.pos
    have div := (hp.dvd_mul.mp (em ▸ hit)).resolve_left (fun d => same ((Nat.prime_dvd_prime_iff_eq hp prime).mp d).symm)
    obtain ⟨s,es⟩ := div
    have one : s=1 := by
      by_contra no
      have two : 2 ≤ s := by
        rcases Nat.eq_zero_or_pos s with rfl|pos <;> simp_all
        omega
      have low := Nat.mul_le_mul_left p two
      rw [mul_comm p 2] at low
      omega
    simp_all

theorem skipped_interval_divides {p r k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (lt : r < p) (upper : pick k < r) (hit : p ∣ a (k+1)*a (k+2)) :
    r ∣ a (k+1)*a (k+2) := by
  by_contra no
  exact upper.not_ge (missing_le_thePrime (Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega)))
    hr hp lt hit no)

end PrimeGap378233

namespace PrimeGap378233
open OMA.S_oeis_a378233

/-- Find the first acceptable integer starting at i; `fuel` is a bound
on how many integers can be skipped. -/
def prefixScan (test : ℕ → Bool) (i : ℕ) : ℕ → ℕ
  | 0 => i
  | fuel+1 => if test i then i else prefixScan test (i+1) fuel

private theorem scan_spec {f : ℕ → Bool} {v : ℕ} (accept : f v = true)
    (least : ∀ t, f t = true → v ≤ t) (i m : ℕ) (lo : i ≤ v) (hi : v ≤ i+m) :
    prefixScan f i m = v := by
  induction m generalizing i with
  | zero => simp only [prefixScan]; omega
  | succ m ih =>
    by_cases hit : f i = true
    · have := least i hit
      simp [prefixScan,hit]; omega
    · have neq : i ≠ v := fun eq => hit (eq ▸ accept)
      simpa [prefixScan,hit] using ih (i+1) (by omega) (by omega)

def prefixSelector (x : ℕ) : ℕ :=
  let g := gpf x
  let misses := (Finset.range g).filter fun p => p.Prime ∧ ¬p ∣ x
  let lastGap := misses.sup id
  if lastGap=0 then prefixScan (fun p => decide (p.Prime ∧ ¬p ∣ x)) 0 (2*(g+1))
  else lastGap

theorem prefixSelector_eq {x : ℕ} (hx : 0<x) : prefixSelector x = thePrime x := by
  let G := (Finset.range (gpf x)).filter fun p => p.Prime ∧ ¬p ∣ x
  have mem {p} : p ∈ G ↔ p.Prime ∧ p < gpf x ∧ ¬p ∣ x := by
    simp [G,and_left_comm]
  change (if G.sup id=0 then _ else _) = thePrime x
  by_cases kernel : PrimorialKernel x
  · have empty : G.sup id=0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro p pm
      obtain ⟨prime,lt,absent⟩ := mem.mp pm
      have bound : gpf x ≤ p := by
        apply Finset.sup_le
        intro q qm
        by_contra! large
        exact absent (kernel p q prime (Nat.prime_of_mem_primeFactors qm) (by simpa using large.le)
          (Nat.dvd_of_mem_primeFactors qm))
      omega
    rw [if_pos empty]
    have least := kernel_isLeast hx kernel
    obtain ⟨q,hq,gt,le⟩ := Nat.exists_prime_lt_and_le_two_mul (gpf x+1) (by omega)
    have qmiss : ¬q ∣ x := fun d => by have := prime_factor_le_gpf hx hq d; omega
    apply scan_spec (by simpa using least.1)
      (fun t ht => least.2 (by simpa using ht)) _ _ (Nat.zero_le _)
    have := least.2 (show q ∈ _ from ⟨hq,qmiss⟩)
    omega
  · have greatest := gap_isGreatest hx kernel
    have eq : G.sup id = thePrime x := by
      exact le_antisymm (Finset.sup_le fun q m => greatest.2 (mem.mp m))
        (Finset.le_sup (f:=id) (mem.mpr greatest.1))
    have nz := (thePrime_spec hx).1.ne_zero
    rw [eq,if_neg nz]

def prefixNext (l : List ℕ) : ℕ :=
  let d := prefixSelector (l.getD 1 0 * l.getD 0 0)
  d * prefixScan (fun t => decide (0 < t ∧ d*t ∉ l)) 1 (l.foldr max 0+1)

private theorem prefix_mem_le {x : ℕ} {l : List ℕ} (mem : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at mem
  | cons b l ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact le_max_left _ _
    · exact (ih m).trans (le_max_right _ _)

theorem prefixNext_eq {l : List ℕ} (hx : 0 < l.getD 1 0 * l.getD 0 0) :
    prefixNext l = OMA.S_oeis_a378233.next l := by
  unfold prefixNext
  rw [prefixSelector_eq hx]
  let d := thePrime (l.getD 1 0 * l.getD 0 0)
  have dp : 0 < d := (thePrime_spec hx).1.pos
  have spec := next_min l dp
  obtain ⟨v,ev⟩ := spec.1.2.2
  have vp : 0 < v := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq spec.1.1 ev)
  have fresh : d*v ∉ l := ev ▸ spec.1.2.1
  have test : decide (0 < v ∧ d*v ∉ l) = true := by simp [vp,fresh]
  let M := l.foldr max 0
  have small : v ≤ 1+(M+1) := by
    have gt : M < d*(M+1) := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ dp)
    have b := spec.2 (show d*(M+1) ∈ _ from
      ⟨by omega,fun m => (Nat.not_le_of_lt gt) (prefix_mem_le m),dvd_mul_right ..⟩)
    have := Nat.le_of_mul_le_mul_left (ev ▸ b) dp
    omega
  have found := scan_spec (f:=fun t => decide (0<t ∧ d*t ∉ l)) test (fun t ht => by
    obtain ⟨tp,tm⟩ := of_decide_eq_true ht
    have lb := spec.2 (show d*t ∈ _ from ⟨Nat.mul_pos dp tp,tm,dvd_mul_right ..⟩)
    exact Nat.le_of_mul_le_mul_left (ev ▸ lb) dp) 1 (M+1) vp small
  exact (congrArg (d*·) found).trans ev.symm

def prefixTerms : ℕ → List ℕ
  | 0 => [2,1]
  | k+1 => let l := prefixTerms k; prefixNext l :: l

theorem prefixTerms_eq (k : ℕ) : prefixTerms k = terms k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixTerms,terms,ih]
    rw [prefixNext_eq]
    rw [(first_pair k).1,(first_pair k).2]
    exact Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))

theorem prefix_value {i k : ℕ} (hi : 0 < i) (bound : i ≤ k+2) :
    (prefixTerms k).reverse.getD (i-1) 0 = a i := by
  rw [prefixTerms_eq,history_eq,List.reverse_reverse,List.getD_eq_getElem?_getD]
  simp [show i-1 < k+2 by omega,show i-1+1=i by omega]

end PrimeGap378233

namespace PrimeGap378233
open OMA.S_oeis_a378233

def certified136 : List ℕ := [1,2,3,5,4,6,10,7,9,15,8,14,20,12,21,25,16,18,30,28,11,35,24,22,42,40,33,49,45,26,44,56,50,27,63,55,32,70,36,66,77,60,13,88,84,65,99,91,75,110,98,39,121,105,34,52,132,112,80,48,119,78,143,126,85,104,154,90,117,165,133,17,130,176,140,51,156,187,147,169,198,161,19,68,182,209,102,195,220,168,208,231,95,136,221,242,175,54,253,38,153,234,264,189,100,275,196,57,170,247,286,204,203,23,76,238,260,297,210,273,308,115,114,255,299,152,272,312,319,46,171,289,325,330,217,29]

private def snapshot136 (k : ℕ) : List ℕ := (certified136.take (k+2)).reverse

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem traceStep : ∀ j : Fin 134,
    prefixNext (snapshot136 j.val) :: snapshot136 j.val = snapshot136 (j.val+1) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem trace_agrees (k : ℕ) (hk : k ≤ 134) : prefixTerms k = snapshot136 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change prefixNext (prefixTerms k) :: prefixTerms k = _
    rw [ih (by omega)]
    exact traceStep ⟨k,by omega⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem certified136_value {i : ℕ} (hi : 0 < i) (b : i ≤ 136) :
    a i = certified136.getD (i-1) 0 := by
  rw [← prefix_value (k:=134) hi b,trace_agrees 134 (by decide)]
  rfl

def smallPrimeTable : List (ℕ × ℕ) := [(2, 2), (3, 3), (4, 5), (8, 7), (21, 11), (43, 13), (72, 17), (83, 19), (114, 23), (136, 29)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem prime_positions_to_136 {i : ℕ} (hi : 0 < i) (b : i ≤ 136) :
    (a i).Prime ↔ (i,a i) ∈ smallPrimeTable := by
  have cert : ∀ j : Fin 137, (certified136.getD (j.val-1) 0).Prime ↔
      (j.val,certified136.getD (j.val-1) 0) ∈ smallPrimeTable := by decide +kernel
  rw [certified136_value hi b]
  exact cert ⟨i,by omega⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
/-- All prime terms of value at most 29 occur by the 136th term. -/
theorem small_prime_index {i : ℕ} (_hi : 0 < i) (prime : (a i).Prime) (small : a i ≤ 29) :
    i ≤ 136 := by
  have cert : ∀ v : Fin 30, v.val.Prime →
      ∃ j : Fin 137, 0 < j.val ∧ certified136.getD (j.val-1) 0 = v.val := by decide +kernel
  obtain ⟨j,pos,eq⟩ := cert ⟨a i,by omega⟩ prime
  by_contra! large
  exact earlier_ne pos (show j.val < i by omega)
    ((certified136_value pos (by omega)).trans eq)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
/-- The increasing-order conjunct is fully settled whenever the smaller
prime is at most 29, including comparisons to arbitrarily late primes. -/
theorem small_prime_order {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (pi : (a i).Prime)
    (pj : (a j).Prime) (small : a i ≤ 29) (lt : a i < a j) : i < j := by
  have i136 := small_prime_index hi pi small
  by_cases j136 : j ≤ 136
  · have cmp : ∀ x ∈ smallPrimeTable, ∀ y ∈ smallPrimeTable, x.2 < y.2 → x.1 < y.1 := by
      decide +kernel
    exact cmp (i,a i) ((prime_positions_to_136 hi i136).mp pi)
      (j,a j) ((prime_positions_to_136 hj j136).mp pj) lt
  · omega

end PrimeGap378233


/- From this point on the proof is a finite injection, with no density estimates. -/
namespace PrimeGap378233
open OMA.S_oeis_a378233

/-- A multiplier whose quotient by any prime divisor is at least four. -/
def Deep (m : ℕ) : Prop :=
  m = 1 ∨ m = 27 ∨ (8 ≤ m ∧ 4 ∣ m) ∨ (12 ≤ m ∧ 6 ∣ m)

instance (m : ℕ) : Decidable (Deep m) := by unfold Deep; infer_instance

theorem deep_pos {m : ℕ} (hm : Deep m) : 0 < m := by
  unfold Deep at hm
  omega

theorem deep_quot {m s : ℕ} (hm : Deep m) (hs : s.Prime) (d : s ∣ m) :
    4*s ≤ m := by
  rcases hm with rfl | rfl | ⟨le,k,hk⟩ | ⟨le,k,hk⟩
  · exact False.elim (hs.not_dvd_one d)
  · have e := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
      (hs.dvd_of_dvd_pow (n:=3) (m:=3) (by exact d))
    omega
  · rw [hk] at d
    rcases hs.dvd_mul.mp d with h|h
    · have e := Nat.le_of_dvd (by decide : 0 < 4) h
      interval_cases s <;> first | omega | norm_num at hs
    · have e := Nat.le_of_dvd (show 0 < k by omega) h
      omega
  · rw [hk] at d
    rcases hs.dvd_mul.mp d with h|h
    · have e := Nat.le_of_dvd (by decide : 0 < 6) h
      interval_cases s <;> first | omega | norm_num at hs
    · have e := Nat.le_of_dvd (show 0 < k by omega) h
      omega

/-- Index distinct deep multipliers by the primes below p. -/
def mult (s : ℕ) : ℕ :=
  if s < 37 then
    ([0,0,1,8,0,12,0,16,0,0,0,18,0,20,0,0,0,24,0,27,0,0,0,28,0,0,0,0,0,30,0,32,0,0,0,0,0] : List ℕ).getD s 0
  else if s % 12 = 11 then s - 3 else s - 1

private theorem residue {s : ℕ} (hs : s.Prime) (lo : 37 ≤ s) :
    s % 12 = 1 ∨ s % 12 = 5 ∨ s % 12 = 7 ∨ s % 12 = 11 := by
  have two : ¬2 ∣ s := fun h =>
    (by omega : 2 ≠ s) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp h)
  have three : ¬3 ∣ s := fun h =>
    (by omega : 3 ≠ s) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp h)
  omega

theorem mult_spec {s p : ℕ} (hs : s.Prime) (hp : p.Prime) (sp : s < p) (big : 29 < p) :
    Deep (mult s) ∧ mult s < p := by
  by_cases small : s < 37
  · have test : ∀ i : Fin 37, i.val.Prime →
        Deep (mult i.val) ∧ (mult i.val ≤ 30 ∨ (i.val = 31 ∧ mult i.val = 32)) := by
      decide +kernel
    obtain ⟨good, sz⟩ := test ⟨s,small⟩ hs
    refine ⟨good,?_⟩
    have ne30 : p ≠ 30 := by rintro rfl; norm_num at hp
    have ne32 : p ≠ 32 := by rintro rfl; norm_num at hp
    change mult s ≤ 30 ∨ (s = 31 ∧ mult s = 32) at sz
    omega
  · have r := residue hs (by omega)
    rw [mult, if_neg small]
    unfold Deep
    split <;> omega

theorem mult_strict {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (st : s < t) :
    mult s < mult t := by
  by_cases early : t < 37
  · have check : ∀ i j : Fin 37, i.val.Prime → j.val.Prime →
        i.val < j.val → mult i.val < mult j.val := by decide +kernel
    exact check ⟨s,by omega⟩ ⟨t,early⟩ hs ht st
  conv_rhs => rw [mult, if_neg early]
  by_cases left : s < 37
  · have check : ∀ i : Fin 37, mult i.val ≤ 32 := by decide +kernel
    have small : mult s ≤ 32 := check ⟨s,left⟩
    split <;> omega
  have a1 := residue hs (by omega)
  have a2 := residue ht (by omega)
  rw [mult, if_neg left]
  split <;> split <;> omega


/-- Bertrand's bound in strict form for the next prime. -/
theorem short_step {u p : ℕ} (hu : u.Prime) (_up : u < p)
    (adj : ∀ s, s.Prime → s < p → s ≤ u) : p < 2 * u := by
  obtain ⟨s,hs,us,cap⟩ := Nat.exists_prime_lt_and_le_two_mul u hu.ne_zero
  have ps : p ≤ s := le_of_not_gt (fun sp => us.not_ge (adj s hs sp))
  have ne : s ≠ 2*u := by
    intro e
    have d : 2 ∣ s := e ▸ dvd_mul_right _ _
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp d
    have := hu.two_le
    omega
  omega

/-- Strengthen the existing primorial estimate by fixing a new base case. -/
theorem primorial_room {u : ℕ} (hu : u.Prime) (large : 29 ≤ u) :
    (4*u)^4 < primorial (u-1) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases base : u=29
    · subst u; decide +kernel
    have mem : 29 ∈ Nat.primesLE (u-1) :=
      Nat.mem_primesLE.mpr ⟨by omega,by decide⟩
    let S := Nat.primesLE (u-1)
    let v := S.max' ⟨29,mem⟩
    have vin : v ∈ S := S.max'_mem _
    obtain ⟨bound,hv⟩ := Nat.mem_primesLE.mp (show v ∈ Nat.primesLE (u-1) from vin)
    have v29 : 29 ≤ v := S.le_max' _ mem
    have vu : v < u := by omega
    have cap := short_step hv vu (fun s hs su => S.le_max' s (Nat.mem_primesLE.mpr ⟨by omega,hs⟩))
    calc
      (4*u)^4 ≤ (4*(2*v))^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16*(4*v)^4 := by ring
      _ ≤ v*(4*v)^4 := Nat.mul_le_mul_right _ (by omega)
      _ < v * primorial (v-1) := Nat.mul_lt_mul_of_pos_left (ih v vu hv v29) hv.pos
      _ = primorial v := (at_prime hv).symm
      _ ≤ primorial (u-1) := primorial_mono bound

/-- Before the next new prime factor q, every selection of u requires a
p-carrier among the two inputs, where u,p,q are consecutive primes. -/
theorem preceding_carrier {u p q i : ℕ} (hu : u.Prime) (hp : p.Prime) (hq : q.Prime)
    (up : u < p) (adj : ∀ s, s.Prime → s < p → s ≤ u)
    (big : 29 ≤ u) (bound : q < 4*u)
    (fresh : ∀ j, 0 < j → j ≤ i+2 → ¬ q ∣ a j) (sel : pick i = u) :
    ∃ j, i+1 ≤ j ∧ j ≤ i+2 ∧ p ∣ a j := by
  let x := a (i+1)*a (i+2)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have gap : ¬PrimorialKernel x := by
    intro kernel
    have dvd : primorial (u-1) ∣ x := by
      rw [primorial_eq_prod_primesLE]
      apply Finset.prod_primes_dvd
      · intro s hs
        exact (Nat.prime_of_mem_primesLE hs).prime
      · intro s hs
        obtain ⟨b,sp⟩ := Nat.mem_primesLE.mp hs
        by_contra miss
        have le := (kernel_isLeast xp kernel).2 (show s ∈ _ from ⟨sp,miss⟩)
        change pick i ≤ s at le
        have := sp.two_le
        omega
    have pre (j : ℕ) (l : 0 < j) (h : j ≤ i+2) :=
      (before_birth hq l (fun t tl th => fresh t tl (by omega))).1
    have size : x ≤ q^4 := by
      have lim := Nat.mul_le_mul (pre (i+1) (by omega) (by omega)) (pre (i+2) (by omega) (by omega))
      dsimp [x]
      convert lim using 1
      ring
    exact (primorial_room hu big).not_ge
      ((Nat.le_of_dvd xp dvd).trans (size.trans (Nat.pow_le_pow_left bound.le _)))
  have carrier : p ∣ x := by
    by_contra miss
    have high := (gap_isGreatest xp gap).1.2.1
    change pick i < x.primeFactors.sup id at high
    apply high.not_ge
    refine Finset.sup_le ?_
    intro r hr
    change r ≤ pick i
    have rp := Nat.prime_of_mem_primeFactors hr
    have dv : r ∣ x := Nat.dvd_of_mem_primeFactors hr
    rcases lt_trichotomy r p with rp'|rfl|pr
    · exact (adj r rp rp').trans_eq sel.symm
    · exact False.elim (miss dv)
    · have h := missing_le_thePrime xp hp rp pr dv miss
      change p ≤ pick i at h
      omega
  rcases hp.dvd_mul.mp carrier with h|h
  · exact ⟨i+1,le_rfl,by omega,h⟩
  · exact ⟨i+2,by omega,le_rfl,h⟩

/-- The nondivisibility rule forbids consecutive selections of u. -/
theorem pick_spacing (i : ℕ) : pick i ≠ pick (i+1) := by
  intro eq
  have d : pick (i+1) ∣ a (i+3) := eq ▸ (picked_spec i).2.1.2.2
  exact (thePrime_spec (Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))) (x:=a (i+2)*a (i+3))).2
    (dvd_mul_of_dvd_right d _)

/-- A deep multiple of u occurring before q arrives must have been requested
by u itself. Another selector s would need a multiplier of at least 4u. -/
theorem deep_pick {u m q j : ℕ} (hu : u.Prime) (hq : q.Prime) (big : 29 ≤ u)
    (bound : q < 4*u) (hm : Deep m) (jp : 0 < j)
    (fresh : ∀ t, 0 < t → t ≤ j → ¬q ∣ a t) (eq : a j = u*m) :
    ∃ i, j = i+3 ∧ pick i = u := by
  have low : 2 < a j := by
    rw [eq]
    exact lt_of_lt_of_le (by omega : 2 < u) (Nat.le_mul_of_pos_right _ (deep_pos hm))
  have later : 2 < j := by
    by_contra! h
    have : a j ≤ 2 := by interval_cases j <;> simp
    omega
  obtain ⟨i,rfl⟩ : ∃ i, j=i+3 := ⟨j-3,by omega⟩
  refine ⟨i,rfl,?_⟩
  by_contra ne
  obtain ⟨sel,spec⟩ := picked_spec i
  have d : pick i ∣ u*m := eq ▸ spec.1.2.2
  have sm := (sel.dvd_mul.mp d).resolve_left (fun x => ne ((Nat.prime_dvd_prime_iff_eq sel hu).mp x))
  have ceiling := before_value (k:=i) hq (fun t tl th => fresh t tl (by omega))
  exact ceiling.not_gt (calc
    pick i*q < pick i*(4*u) := Nat.mul_lt_mul_of_pos_left bound sel.pos
    _ = u*(4*pick i) := by ring
    _ ≤ u*m := Nat.mul_le_mul_left u (deep_quot hm sel sm)
    _ = a (i+3) := eq.symm)


/-- Until q appears as a factor, any p-carrier is p times a prime below p
provided p itself has not yet appeared as a term. -/
theorem carrier_form {p q j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (nextp : ∀ s, s.Prime → s < q → s ≤ p) (large : 29 < p)
    (jp : 0 < j) (fresh : ∀ t, 0 < t → t ≤ j → ¬ q ∣ a t)
    (missing : ∀ t, 0 < t → t ≤ j → a t ≠ p) (d : p ∣ a j) :
    ∃ r : ℕ, r.Prime ∧ r < p ∧ a j = r*p := by
  have later : 2 < j := by
    have low := Nat.le_of_dvd (all_pos j jp) d
    by_contra! h
    have : a j ≤ 2 := by interval_cases j <;> simp
    omega
  obtain ⟨i,rfl⟩ : ∃ i, j=i+3 := ⟨j-3,by omega⟩
  have cap := before_value (k:=i) hq (fun t tl th => fresh t tl (by omega))
  obtain ⟨ne,eq⟩ := missing_cofactor hp (short_step hp pq nextp) cap missing d
  have r := (picked_spec i).1
  have dvd := (picked_spec i).2.1.2.2
  have le := (before_birth hq jp (fun t tl th => fresh t tl th.le)).2 _ r dvd
  have nn : pick i ≠ q := by
    intro e
    exact fresh _ jp le_rfl (e ▸ dvd)
  exact ⟨pick i,r,lt_of_le_of_ne (nextp _ r (lt_of_le_of_ne le nn)) ne,eq⟩

/-- Each of the forced u-selections has a p-carrier one or two steps
earlier. The corresponding two-step windows are disjoint. The p-carrier
at N is unavailable for any of the charges. -/
theorem crowding {u p q N : ℕ} (hu : u.Prime) (hp : p.Prime) (hq : q.Prime)
    (up : u < p) (pq : p < q) (adj : ∀ s, s.Prime → s < p → s ≤ u)
    (nextp : ∀ s, s.Prime → s < q → s ≤ p) (big : 29 ≤ u)
    (Np : 0 < N) (last : p ∣ a N) (fresh : ∀ j, 0 < j → j ≤ N → ¬ q ∣ a j)
    (missing : ∀ j, 0 < j → j ≤ N → a j ≠ p)
    (covered : ∀ m : ℕ, 0 < m → m < p → ∃ j, 0 < j ∧ j ≤ N ∧ a j = u*m) :
    False := by
  classical
  have large : 29 < p := by omega
  have bound : q < 4*u := by
    have := short_step hu up adj
    have := short_step hp pq nextp
    omega
  let S := (Finset.range p).filter Nat.Prime
  let T := (Finset.Icc 1 N).filter (fun j => p ∣ a j)
  have ps {s : ℕ} (hs : s ∈ S) : s.Prime ∧ s < p :=
    ⟨(Finset.mem_filter.mp hs).2,Finset.mem_range.mp (Finset.mem_filter.mp hs).1⟩
  have lastT : N ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Np,le_rfl⟩,last⟩
  have upper : T.card ≤ S.card := by
    have sub : T.image a ⊆ S.image (fun r => r*p) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,d⟩ := Finset.mem_filter.mp hj
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp b
      obtain ⟨r,rp,rlt,eq⟩ := carrier_form hp hq pq nextp large lo
        (fun t tl th => fresh t tl (th.trans hi))
        (fun t tl th => missing t tl (th.trans hi)) d
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr rlt,rp⟩,eq.symm⟩
    have inj : Set.InjOn a T := inject_on.mono (by
      intro j hj
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1)
    rw [← Finset.card_image_of_injOn inj]
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  have charge (s : ℕ) (hs : s ∈ S) :
      ∃ i j, pick i = u ∧ a (i+3) = u * mult s ∧ i+1 ≤ j ∧
        j ≤ i+2 ∧ j ∈ T.erase N := by
    obtain ⟨deep,lt⟩ := mult_spec (ps hs).1 hp (ps hs).2 large
    obtain ⟨k,kl,kh,eq⟩ := covered _ (deep_pos deep) lt
    obtain ⟨i,rfl,sel⟩ := deep_pick hu hq big bound deep kl
      (fun t tl th => fresh t tl (th.trans kh)) eq
    obtain ⟨j,lb,ub,d⟩ := preceding_carrier hu hp hq up adj big bound
      (fun t tl th => fresh t tl (by omega)) sel
    exact ⟨i,j,sel,eq,lb,ub,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,d⟩⟩⟩
  choose! i f hit using charge
  have lower : S.card ≤ (T.erase N).card := by
    refine Finset.card_le_card_of_injOn f (fun s hs => (hit s hs).2.2.2.2) ?_
    intro s hs t ht same
    obtain ⟨a1,b1,c1,d1,_⟩ := hit s hs
    obtain ⟨a2,b2,c2,d2,_⟩ := hit t ht
    have shift : i s = i t := by
      rcases lt_trichotomy (i s) (i t) with e|e|e
      · have z : i t = i s + 1 := by omega
        rw [z] at a2
        exact False.elim (pick_spacing _ (a1.trans a2.symm))
      · exact e
      · have z : i s = i t + 1 := by omega
        rw [z] at a1
        exact False.elim (pick_spacing _ (a2.trans a1.symm))
    rw [shift] at b1
    have eq := Nat.eq_of_mul_eq_mul_left hu.pos (b1.symm.trans b2)
    rcases lt_trichotomy s t with e|e|e
    · exact False.elim ((mult_strict (ps hs).1 (ps ht).1 e).ne eq)
    · exact e
    · exact False.elim ((mult_strict (ps ht).1 (ps hs).1 e).ne eq.symm)
  exact (Finset.card_erase_lt_of_mem lastT).not_ge (upper.trans lower)


/-- If the term just before the first q-carrier and the one just after
are both divisible by p, then one of these three terms must result from a
selection of u with multiplier at least p. -/
theorem large_request {u p q k : ℕ} (hu : u.Prime) (hp : p.Prime) (hq : q.Prime)
    (up : u < p) (pq : p < q) (adj : ∀ s, s.Prime → s < p → s ≤ u)
    (nextp : ∀ s, s.Prime → s < q → s ≤ p) (big : 29 ≤ u)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬ q ∣ a j)
    (missing : ∀ j, 0 < j → j ≤ k+4 → a j ≠ p)
    (form : a (k+3) = pick k*q) (left : p ∣ a (k+2)) (right : p ∣ a (k+4)) :
    ∃ i, i ≤ k+1 ∧ pick i = u ∧ u*p ≤ a (i+3) := by
  have b : q ∣ a (k+3) := form ▸ dvd_mul_left _ _
  obtain ⟨sel,cap⟩ := following_bound hq (by omega) fresh b
  obtain ⟨ne,post⟩ := missing_cofactor hp (short_step hp pq nextp) cap missing right
  have step := lt_of_le_of_ne (nextp _ (picked_spec (k+1)).1 sel) ne
  rcases (adj _ (picked_spec (k+1)).1 step).eq_or_lt with same|below
  · rw [same] at post
    exact ⟨k+1,le_rfl,same,post.ge⟩
  have hit := skipped_interval_divides (k:=k+1) hq hu (by omega) below
    (dvd_mul_of_dvd_right b _)
  rcases hu.dvd_mul.mp hit with first|mid
  · have klow : 0 < k := by
      by_contra! h
      have kz : k = 0 := by omega
      have small : a (k+2) = 2 := by simp [kz]
      have := Nat.le_of_dvd (all_pos _ (by omega)) left
      omega
    obtain ⟨t,rfl⟩ : ∃ t, k=t+1 := ⟨k-1,by omega⟩
    have ub := before_value (k:=t) hq (fun j jp hj => fresh j jp (by omega))
    have pre := (missing_cofactor hp (short_step hp pq nextp) ub
      (fun j jp hj => missing j jp (by omega)) left).2
    have d : u ∣ pick t*p := pre ▸ first
    have su := ((Nat.prime_dvd_prime_iff_eq hu (picked_spec t).1).mp
      ((hu.dvd_mul.mp d).resolve_right (fun v => up.ne ((Nat.prime_dvd_prime_iff_eq hu hp).mp v)))).symm
    rw [su] at pre
    exact ⟨t,by omega,su,pre.ge⟩
  · rw [form] at mid
    have su := ((Nat.prime_dvd_prime_iff_eq hu (picked_spec k).1).mp
      ((hu.dvd_mul.mp mid).resolve_right (fun v => (up.trans pq).ne
        ((Nat.prime_dvd_prime_iff_eq hu hq).mp v)))).symm
    rw [su] at form
    exact ⟨k,by omega,su,form ▸ Nat.mul_le_mul_left u pq.le⟩

/-- The window forces a full initial segment of multiples of u before
the q-carrier. This contradicts the preceding count. -/
theorem no_sandwich {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 29 < p)
    (pq : p < q) (nextp : ∀ s, s.Prime → s < q → s ≤ p)
    (fresh : ∀ j, 0 < j → j ≤ k+2 → ¬ q ∣ a j)
    (missing : ∀ j, 0 < j → j ≤ k+4 → a j ≠ p)
    (form : a (k+3) = pick k*q) (left : p ∣ a (k+2)) (right : p ∣ a (k+4)) :
    False := by
  let S := Nat.primesLE (p-1)
  have mem : 29 ∈ S := Nat.mem_primesLE.mpr ⟨by omega,by decide⟩
  let u := S.max' ⟨29,mem⟩
  have pin : u ∈ S := S.max'_mem _
  obtain ⟨bound,hu⟩ := Nat.mem_primesLE.mp (show u ∈ Nat.primesLE (p-1) from pin)
  have big : 29 ≤ u := S.le_max' _ mem
  have up : u < p := by omega
  have adj (s : ℕ) (hs : s.Prime) (sp : s < p) : s ≤ u :=
    S.le_max' s (Nat.mem_primesLE.mpr ⟨by omega,hs⟩)
  obtain ⟨i,ik,sel,price⟩ := large_request hu hp hq up pq adj nextp big fresh
    missing form left right
  apply crowding hu hp hq up pq adj nextp big (by omega : 0 < k+2) left fresh
    (fun j jp hj => missing j jp (by omega))
  intro m mp small
  have seen : u*m ∈ terms i := by
    by_contra miss
    have lo := (picked_spec i).2.2 (show u*m ∈ _ from
      ⟨Nat.mul_pos hu.pos mp,miss,sel ▸ dvd_mul_right _ _⟩)
    exact (Nat.mul_lt_mul_of_pos_left small hu.pos).not_ge (price.trans lo)
  obtain ⟨j,jp,hj,ej⟩ := history_index seen
  refine ⟨j,jp,?_,ej⟩
  by_contra! high
  have last : j = k+3 := by omega
  have d : q ∣ u*m := by rw [← ej,last,form]; exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp d with s|s
  · have := Nat.le_of_dvd hu.pos s
    omega
  · have := Nat.le_of_dvd mp s
    omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
/-- Each prime term is preceded by every smaller prime. -/
theorem prime_order {p q t : ℕ} (tp : 0 < t) (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (eq : a t = q) : ∃ j, 0 < j ∧ j < t ∧ a j = p := by
  by_contra! no
  have missing (j : ℕ) (jp : 0 < j) (jt : j ≤ t) : a j ≠ p := by
    rcases jt.eq_or_lt with rfl|e
    · exact eq ▸ pq.ne'
    · exact no _ jp e
  obtain ⟨u,v,i,up,vp,uv,neighbors,ip,_,vi,miss⟩ := neighboring_defect tp hp hq pq eq missing
  have big : 29 < u := by
    by_contra! small
    have cert : ∀ r : Fin 30, r.val.Prime →
        ∃ j : Fin 137, 0 < j.val ∧ certified136.getD (j.val-1) 0 = r.val := by decide +kernel
    obtain ⟨j,jp,ej⟩ := cert ⟨u,by omega⟩ up
    have e : a j.val = u := (certified136_value jp (by omega)).trans ej
    have lt := small_prime_order jp ip (e ▸ up) (vi ▸ vp) (e ▸ small)
      (show a j.val < a i by rw [e,vi]; exact uv)
    exact miss j.val jp lt.le e
  obtain ⟨k,kt,fresh,form,left,right⟩ :=
    inversion_requires_sandwich up vp (by omega) uv neighbors ip vi miss
  exact no_sandwich up vp big uv neighbors fresh
    (fun j jp hj => miss j jp (by omega)) form left right

end PrimeGap378233

open OMA.S_oeis_a378233 PrimeGap378233

theorem OMA.solution : OMA.R_oeis_a378233_R1.H3 := by
  intro k unused p hp lt
  obtain ⟨hq,spec⟩ := picked_spec k
  have eq : a (k+3) = pick k :=
    le_antisymm (spec.2 ⟨hq.pos,unused,dvd_refl _⟩)
      (Nat.le_of_dvd (all_pos _ (by omega)) spec.1.2.2)
  obtain ⟨j,jp,jk,e⟩ := prime_order (by omega : 0 < k+3) hp hq lt eq
  rw [← e]
  exact in_history jp (by omega)
