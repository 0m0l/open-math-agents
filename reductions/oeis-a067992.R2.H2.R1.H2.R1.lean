import OMAReductions.R_oeis_a067992_R2_H2_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! In a first nonprimitive upward step with gcd four, its reduced denominator
cannot be an even number with at most two distinct prime divisors. This includes
all powers of two and all numbers of the form 2^a p^b with p an odd prime.
The counting inequality holds for every odd reduced numerator. -/

namespace OMA.FourDilation
open Finset
open scoped Classical

private theorem ceiling (p v : Nat) (hp : 0<p) :
    ∃ L, v ≤ p*L ∧ p*L<v+p ∧ ∀ j, p*j<v ↔ j<L := by
  let L := (v+p-1)/p
  have lo : v ≤ p*L := by
    have a := Nat.mod_add_div (v+p-1) p
    have b := Nat.mod_lt (v+p-1) hp
    dsimp [L];omega
  have hi : p*L<v+p := by
    have a := Nat.mod_add_div (v+p-1) p
    dsimp [L];omega
  refine ⟨L,lo,hi,?_⟩
  intro j
  constructor
  · intro h
    by_contra! h'
    have := Nat.mul_le_mul_left p h'
    omega
  · intro h
    have b := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at b
    omega

private theorem sieve_insert (s : Finset Nat) {p v L : Nat}
    (pp : p.Prime) (fresh : p∉s) (ps : ∀ q∈s,q.Prime)
    (cut : ∀ j,p*j<v ↔ j<L) :
    ((@Finset.filter Nat (fun x => ∀ r∈(insert p s), ¬r∣x) (fun _ => Classical.propDecidable _) (range v))).card + ((@Finset.filter Nat (fun x => ∀ r∈s, ¬r∣x) (fun _ => Classical.propDecidable _) (range L))).card = ((@Finset.filter Nat (fun x => ∀ r∈s, ¬r∣x) (fun _ => Classical.propDecidable _) (range v))).card := by
  classical
  have free {q : Nat} (hq : q∈s) (j : Nat) : q∣p*j ↔ q∣j := by
    have ne : q≠p := fun h => fresh (h ▸ hq)
    rw [(ps q hq).dvd_mul]
    have nd : ¬q∣p := fun h => ne ((Nat.prime_dvd_prime_iff_eq (ps q hq) pp).mp h)
    simp [nd]
  have image : ((@Finset.filter Nat (fun x => ∀ r∈s, ¬r∣x) (fun _ => Classical.propDecidable _) (range L))).image (p*·) = ((@Finset.filter Nat (fun x => ∀ r∈s, ¬r∣x) (fun _ => Classical.propDecidable _) (range v))).filter (p∣·) := by
    ext k
    simp only [mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨j,⟨hj,away⟩,rfl⟩
      exact ⟨⟨(cut j).mpr hj,fun q hq d => away q hq ((free hq j).mp d)⟩,Nat.dvd_mul_right _ _⟩
    · rintro ⟨⟨hk,away⟩,j,rfl⟩
      exact ⟨j,⟨(cut j).mp hk,fun q hq d => away q hq ((free hq j).mpr d)⟩,rfl⟩
  have eq : (@Finset.filter Nat (fun x => ∀ r∈(insert p s), ¬r∣x) (fun _ => Classical.propDecidable _) (range v)) = ((@Finset.filter Nat (fun x => ∀ r∈s, ¬r∣x) (fun _ => Classical.propDecidable _) (range v))).filter (fun j => ¬p∣j) := by
    ext j
    simp [and_left_comm,and_comm]
  have card := congrArg Finset.card image
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pp.pos h)] at card
  rw [eq,card,add_comm,Finset.card_filter_add_card_filter_not]

private theorem survivors_primeFactors (u v : Nat) (hu : 0<u) :
    (@Finset.filter Nat (fun x => ∀ r∈u.primeFactors, ¬r∣x) (fun _ => Classical.propDecidable _) (range v)) = (range v).filter (Nat.Coprime u) := by
  ext n
  simp only [mem_filter,mem_range]
  apply and_congr_right
  intro _
  constructor
  · intro ok
    by_contra h
    obtain ⟨p,hp,d1,d2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact ok p (Nat.mem_primeFactors.mpr ⟨hp,d1,hu.ne'⟩) d2
  · intro cop p h d
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors h,
      Nat.dvd_of_mem_primeFactors h,d⟩) cop

private theorem twos (v : Nat) :
    (@Finset.filter Nat (fun x => ∀ r∈({2} : Finset Nat), ¬r∣x) (fun _ => Classical.propDecidable _) (range v)).card=v/2 := by
  obtain ⟨L,hlo,hhi,cut⟩ := ceiling 2 v (by decide)
  have part := sieve_insert ∅ Nat.prime_two (by simp) (by simp) cut
  have same : (@Finset.filter Nat (fun x => ∀ r∈({2} : Finset Nat), ¬r∣x) (fun _ => Classical.propDecidable _) (range v)).card+L=v := by
    simp only [Finset.insert_empty,Finset.notMem_empty,false_implies,implies_true,Finset.filter_true_of_mem,Finset.card_range] at part
    convert part using 2
    apply congrArg Finset.card
    ext x
    simp
  omega

private theorem small_four (p v : Nat) (hp : p.Prime) (hne : p ≠ 2) (oddv : v%2=1) :
    4*(@Finset.filter Nat (fun x => ∀ r∈({p,2} : Finset Nat), ¬r∣x) (fun _ => Classical.propDecidable _) (range v)).card ≤
      (@Finset.filter Nat (fun x => ∀ r∈({p,2} : Finset Nat), ¬r∣x) (fun _ => Classical.propDecidable _) (range (4*v))).card := by
  obtain ⟨L,hlo,_,cut⟩ := ceiling p v hp.pos
  obtain ⟨M,_,_,cut'⟩ := ceiling p (4*v) hp.pos
  have m : M ≤ 4*L := by
    by_contra! e
    have bound := (cut' (4*L)).mpr e
    have scale := Nat.mul_le_mul_left 4 hlo
    rw [show p*(4*L)=4*(p*L) by ring] at bound
    omega
  have fresh : p∉({2}:Finset Nat) := by simpa using hne
  have prime : ∀ q∈({2}:Finset Nat),q.Prime := by simp [Nat.prime_two]
  have lin := sieve_insert ({2}:Finset Nat) hp fresh prime cut
  have big := sieve_insert ({2}:Finset Nat) hp fresh prime cut'
  rw [twos,twos] at lin big
  omega

/-- For a reduced denominator with at most one odd prime factor, the dilation
by four contradicts the strict inequality at a first nonprimitive move. -/
theorem four_count {u v : Nat} (hu : 0<u) (evenu : 2∣u) (oddv : v%2=1)
    (size : u.primeFactors.card ≤ 2) :
    2*((range v).filter (Nat.Coprime u)).card +
      2*((range v).filter (Nat.Coprime (4*u))).card ≤
      ((range (4*v)).filter (Nat.Coprime (4*u))).card := by
  have two : 2∈u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,evenu,hu.ne'⟩
  have same : (4*u).primeFactors=u.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hu.ne',show Nat.primeFactors 4={2} by exact Nat.primeFactors_prime_pow (k:=2) (by decide) Nat.prime_two]
    exact Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr two)
  have hpos : 0<4*u := by omega
  rw [←survivors_primeFactors u v hu,←survivors_primeFactors (4*u) v hpos,
    ←survivors_primeFactors (4*u) (4*v) hpos,same]
  by_cases e : u.primeFactors={2}
  · rw [e,twos,twos];omega
  · obtain ⟨p,hp⟩ : ∃ p,p∈u.primeFactors.erase 2 := by
      by_contra! he
      apply e
      ext p
      by_cases t : p=2
      · simp [t,two]
      · simpa [t] using (he p)
    have fresh : p≠2 := (Finset.mem_erase.mp hp).1
    have prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have one : (u.primeFactors.erase 2).card ≤ 1 := by rw [Finset.card_erase_of_mem two];omega
    have ss : u.primeFactors={p,2} := by
      ext q
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hq
        by_cases t : q=2
        · exact Or.inr t
        · exact Or.inl ((Finset.card_le_one.mp one) q (Finset.mem_erase.mpr ⟨t,hq⟩) p hp)
      · rintro (rfl|rfl)
        · exact (Finset.mem_erase.mp hp).2
        · exact two
    rw [ss]
    have h := small_four p v prime fresh oddv
    omega

end OMA.FourDilation


namespace OMA.FourReflection
open Finset OMA.R_oeis_a067992_R2

/-- Reflection in a multiple of the modulus pairs the two open tails. A
coprime residue at the cut itself contributes one more term. -/
theorem reflected_prefix {b M r : Nat} (hb : 1<b) (hm : b∣M) (hr : r<M) :
    ((range r).filter (Nat.Coprime b)).card +
      ((range (M-r)).filter (Nat.Coprime b)).card +
      (if Nat.Coprime b r then 1 else 0) = ((range M).filter (Nat.Coprime b)).card := by
  let S := (range (M-r)).filter (Nat.Coprime b)
  let T := (range M).filter (Nat.Coprime b)
  have zero {j : Nat} (h : Nat.Coprime b j) : 0<j := by
    by_contra! h'
    obtain rfl : j=0 := by omega
    simp at h
    omega
  have image : S.image (M-·) = T.filter (fun j => r<j) := by
    ext j
    simp only [S,T,mem_image,mem_range,mem_filter]
    constructor
    · rintro ⟨i,⟨hi,hc⟩,rfl⟩
      have hp := zero hc
      exact ⟨⟨by omega,reflect_coprime hm (by omega) hc⟩,by omega⟩
    · rintro ⟨⟨hj,hc⟩,hrj⟩
      exact ⟨M-j,⟨by omega,reflect_coprime hm (by omega) hc⟩,by omega⟩
  have inj : Set.InjOn (M-·) (S : Set Nat) := by
    intro i hi j hj e
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    change M-i=M-j at e
    omega
  have card := congrArg Finset.card image
  rw [card_image_of_injOn inj] at card
  have left : T.filter (fun j => ¬r<j)=(range (r+1)).filter (Nat.Coprime b) := by
    ext j; simp only [T,mem_filter,mem_range];omega
  have parts := card_filter_add_card_filter_not (fun j => r<j) (s:=T)
  rw [←card,left] at parts
  change ((range (M-r)).filter (Nat.Coprime b)).card+_= _ at parts
  have succ := Nat.count_succ (Nat.Coprime b) (n:=r)
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range] at succ
  rw [succ] at parts
  simpa only [T,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using parts

private theorem shift (b r k : Nat) :
    ((range (r+k*b)).filter (Nat.Coprime b)).card =
      ((range r).filter (Nat.Coprime b)).card + k*b.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,←Nat.count_eq_card_filter_range,
      Nat.count_add' (Nat.Coprime b) (r+k*b) b]
    simp only [Nat.coprime_add_self_right,Nat.count_eq_card_filter_range,
      ←Nat.totient_eq_card_coprime,ih]
    omega

/-- At least one of two complementary reduced residue classes satisfies a
strict two-unit surplus, for every representative of that class. -/
theorem four_residue_pair {u r : Nat} (hu : 1<u) (hr : r<u)
    (evenu : 2∣u) (cop : Nat.Coprime u r) :
    (∀ k : Nat, 4*((range (r+k*u)).filter (Nat.Coprime u)).card + 2 ≤
      ((range (4*(r+k*u))).filter (Nat.Coprime u)).card) ∨
    (∀ k : Nat, 4*((range (u-r+k*u)).filter (Nat.Coprime u)).card + 2 ≤
      ((range (4*(u-r+k*u))).filter (Nat.Coprime u)).card) := by
  have base := reflected_prefix hu (dvd_refl u) hr
  have high := reflected_prefix hu (Nat.dvd_mul_left u 4)
    (Nat.mul_lt_mul_of_pos_left hr (by decide : 0<4))
  have no : ¬ Nat.Coprime u (4*r) := fun h =>
    (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨2,Nat.prime_two,evenu,dvd_trans (by decide : 2∣4) (Nat.dvd_mul_right _ _)⟩) h
  rw [if_pos cop] at base
  rw [if_neg no,show 4*u-4*r=4*(u-r) by omega] at high
  have sum4 : ((range (4*u)).filter (Nat.Coprime u)).card =
      4*((range u).filter (Nat.Coprime u)).card := by
    simpa [Nat.mul_comm,Nat.totient_eq_card_coprime] using below_blocks u 4
  have propagate (z : Nat) (h : 4*((range z).filter (Nat.Coprime u)).card + 2 ≤
      ((range (4*z)).filter (Nat.Coprime u)).card) (k : Nat) :
      4*((range (z+k*u)).filter (Nat.Coprime u)).card + 2 ≤
      ((range (4*(z+k*u))).filter (Nat.Coprime u)).card := by
    rw [show 4*(z+k*u)=4*z+(4*k)*u by ring,shift,shift]
    rw [Nat.mul_assoc]
    omega
  by_cases h : 4*((range r).filter (Nat.Coprime u)).card+2 ≤
      ((range (4*r)).filter (Nat.Coprime u)).card
  · exact Or.inl (propagate r h)
  · exact Or.inr (propagate (u-r) (by omega))

/-- In a zero-drift case the sum of the two surpluses is exactly the
contribution of the two reflected cut points. -/
theorem neutral_pair_sum {d u r : Nat} (hd : 1<d) (hu : 1<u) (hr : r<d*u)
    (cop : Nat.Coprime u r)
    (neutral : d*(d*u).totient = 2*(d*u.totient) + 2*(d*u).totient) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    let s := d*u-r
    C (d*u) (d*r)+C (d*u) (d*s) =
      2*(C u r+C u s)+2*(C (d*u) r+C (d*u) s)+2+
        2*(if Nat.Coprime (d*u) r then 1 else 0) := by
  dsimp only
  have hb : 1<d*u := hu.trans_le (Nat.le_mul_of_pos_left u (by omega))
  have A := reflected_prefix hu (Nat.dvd_mul_left u d) hr
  have B := reflected_prefix hb (dvd_refl (d*u)) hr
  have E := reflected_prefix hb (Nat.dvd_mul_left (d*u) d)
    (Nat.mul_lt_mul_of_pos_left hr (by omega : 0<d))
  have hbad : ¬Nat.Coprime (d*u) (d*r) := fun h => by
    have bad := Nat.dvd_gcd (Nat.dvd_mul_right d u) (Nat.dvd_mul_right d r)
    rw [h] at bad
    have := Nat.eq_one_of_dvd_one bad
    omega
  have j : d*(d*u)-d*r=d*(d*u-r) := (Nat.mul_sub _ _ _).symm
  rw [if_pos cop] at A
  rw [if_neg hbad,j] at E
  have Au := below_blocks u d
  have Bd := below_blocks (d*u) 1
  have Ed := below_blocks (d*u) d
  simp only [Nat.mul_one] at Bd
  dsimp only at Au Ed
  rw [Nat.mul_comm u d,Nat.mul_comm u.totient d] at Au
  rw [Nat.mul_comm (d*u) d,Nat.mul_comm (d*u).totient d] at Ed
  omega

/-- At zero drift, one whole residue class in every reflected pair has
positive surplus in the inequality used by the greedy recurrence. -/
theorem neutral_pair_classes {d u r : Nat} (hd : 1<d) (hu : 1<u) (hr : r<d*u)
    (cop : Nat.Coprime u r)
    (neutral : d*(d*u).totient = 2*(d*u.totient) + 2*(d*u).totient) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    let ok := fun v => 2*C u v + 2*C (d*u) v + 1 ≤ C (d*u) (d*v)
    (∀ k : Nat, ok (r+k*(d*u))) ∨ (∀ k : Nat, ok (d*u-r+k*(d*u))) := by
  let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
  let ok := fun v => 2*C u v + 2*C (d*u) v + 1 ≤ C (d*u) (d*v)
  have lift (v k : Nat) (h : ok v) : ok (v+k*(d*u)) := by
    dsimp only [ok,C] at h ⊢
    have p := shift u v (k*d)
    have q := shift (d*u) v k
    have e := shift (d*u) (d*v) (d*k)
    rw [show v+(k*d)*u=v+k*(d*u) by ring] at p
    rw [show d*(v+k*(d*u))=d*v+(d*k)*(d*u) by ring,p,q,e]
    have rate : (d*k)*(d*u).totient =
        2*((k*d)*u.totient)+2*(k*(d*u).totient) := by
      calc (d*k)*(d*u).totient = k*(d*(d*u).totient) := by ring
           _ = _ := by rw [neutral];ring
    omega
  have sum := neutral_pair_sum hd hu hr cop neutral
  change C (d*u) (d*r) + C (d*u) (d*(d*u-r)) = _ at sum
  change (∀ k,ok (r+k*(d*u))) ∨ (∀ k,ok (d*u-r+k*(d*u)))
  by_cases h : ok r
  · exact Or.inl (fun k => lift r k h)
  · apply Or.inr
    intro k
    apply lift
    dsimp only [ok] at h ⊢
    change _ = 2*(C u r + C u (d*u-r))+
      2*(C (d*u) r+C (d*u) (d*u-r))+2+
      2*(if Nat.Coprime (d*u) r then 1 else 0) at sum
    omega

/-- When the reduced denominator is odd and divisible by three, the
six-dilation inequality consequently holds on at least one entire class
of every complementary pair of reduced residues modulo six times u. -/
theorem six_residue_pair {u r : Nat} (hu : 1<u) (hr : r<6*u) (cop : Nat.Coprime u r)
    (odd : ¬ 2∣u) (three : 3∣u) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    let ok := fun v => 2*C u v+2*C (6*u) v+1 ≤ C (6*u) (6*v)
    (∀ k : Nat, ok (r+k*(6*u))) ∨ (∀ k : Nat, ok (6*u-r+k*(6*u))) := by
  apply neutral_pair_classes (d:=6) (by decide) hu hr cop
  have h3 : (3*u).totient=3*u.totient := Nat.totient_mul_of_prime_of_dvd (by decide) three
  have h2 : Nat.Coprime 2 (3*u) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rw [Nat.prime_two.dvd_mul]
    simpa using odd)
  have six : (6*u).totient=3*u.totient := by
    rw [show 6*u=2*(3*u) by omega,Nat.totient_mul h2,h3,show (2:Nat).totient=1 by decide,one_mul]
  omega

theorem four_filter_eq {u : Nat} (evenu : 2∣u) (v : Nat) :
    (range v).filter (Nat.Coprime (4*u))=(range v).filter (Nat.Coprime u) := by
  ext j
  simp only [mem_filter,mem_range,Nat.coprime_mul_iff_left]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · intro ⟨lt,c⟩
    have h2 : Nat.Coprime 2 j := Nat.Coprime.of_dvd_left evenu c
    have h4 : Nat.Coprime 4 j := h2.pow_left 2
    exact ⟨lt,h4,c⟩

theorem four_residue_pair_official {u r : Nat} (hu : 1<u) (hr : r<u)
    (evenu : 2∣u) (cop : Nat.Coprime u r) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    let ok := fun v => 2*C u v+2*C (4*u) v+2 ≤ C (4*u) (4*v)
    (∀ k : Nat, ok (r+k*u)) ∨ (∀ k : Nat, ok (u-r+k*u)) := by
  dsimp only
  simp only [four_filter_eq evenu]
  have scale (x : Nat) : 2*x+2*x=4*x := by omega
  simpa only [scale] using four_residue_pair hu hr evenu cop

end OMA.FourReflection


namespace OMA.FourReflection
open Finset

/-- A failure at a particular numerator forces success at each representative
of its reflected residue. This extracts the necessary condition for the
remaining cases in the greedy recurrence. -/
theorem mirror_after_failure {u M v : Nat} (hp : 0<M) (divides : u∣M)
    (cop : Nat.Coprime u v) {ok : Nat → Prop} (failure : ¬ok v)
    (paired : ∀ r, r<M → Nat.Coprime u r →
      (∀ k, ok (r+k*M)) ∨ (∀ k, ok (M-r+k*M))) :
    ∀ k, ok (M-(v%M)+k*M) := by
  obtain ⟨s,hs⟩ := divides
  have restore : v%M+(v/M)*M=v := by simpa [Nat.mul_comm] using Nat.mod_add_div v M
  have contact : v%M+((v/M)*s)*u=v := by
    calc v%M+((v/M)*s)*u=v%M+(v/M)*M := by rw [Nat.mul_assoc,show s*u=M by simpa [Nat.mul_comm] using hs.symm]
         _ = v := restore
  have rc : Nat.Coprime u (v%M) := by
    have hc : Nat.Coprime u (v%M+((v/M)*s)*u) := by rwa [contact]
    simpa only [Nat.coprime_add_mul_right_right] using hc
  rcases paired (v%M) (Nat.mod_lt _ hp) rc with pos|neg
  · exact (failure (restore ▸ pos (v/M))).elim
  · exact neg

theorem four_mirror_after_failure {u v : Nat} (hu : 1<u) (evenu : 2∣u)
    (cop : Nat.Coprime u v) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    C (4*u) (4*v) < 2*C u v+2*C (4*u) v →
      ∀ k, let w := u-v%u+k*u
           2*C u w+2*C (4*u) w+2 ≤ C (4*u) (4*w) := by
  dsimp only
  intro failure
  apply mirror_after_failure (M:=u) (v:=v) (u:=u) (by omega) (dvd_refl _) cop
    (ok:=fun z => 2*((range z).filter (Nat.Coprime u)).card+
      2*((range z).filter (Nat.Coprime (4*u))).card+2 ≤
      ((range (4*z)).filter (Nat.Coprime (4*u))).card)
  · omega
  · exact fun r hr cp => four_residue_pair_official hu hr evenu cp

theorem six_mirror_after_failure {u v : Nat} (hu : 1<u) (odd : ¬2∣u) (three : 3∣u)
    (cop : Nat.Coprime u v) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    C (6*u) (6*v) < 2*C u v+2*C (6*u) v →
      ∀ k, let w := 6*u-v%(6*u)+k*(6*u)
           2*C u w+2*C (6*u) w+1 ≤ C (6*u) (6*w) := by
  dsimp only
  intro failure
  apply mirror_after_failure (M:=6*u) (v:=v) (u:=u) (by omega) (Nat.dvd_mul_left _ _) cop
    (ok:=fun z => 2*((range z).filter (Nat.Coprime u)).card+
      2*((range z).filter (Nat.Coprime (6*u))).card+1 ≤
      ((range (6*z)).filter (Nat.Coprime (6*u))).card)
  · omega
  · exact fun r hr cp => six_residue_pair hu hr cp odd three

end OMA.FourReflection

namespace OMA.R_oeis_a067992_R2_H2_R1_H2_R1
open OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2 OMA.R_oeis_a067992_R2_H2_R1
open Finset

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n < a (n+1) → ¬ a n ∣ a (n+1) →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    Nat.gcd (a n) (a (n+1)) ∉ ({2, 3} : Finset ℕ)

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n < a (n+1) → ¬ a n ∣ a (n+1) →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    (¬ 2 ∣ (a n / 4) ∨ 2 < (a n / 4).primeFactors.card) →
    (let u := a n / 4
     let v := a (n+1) / 4
     let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
     2 ∣ u → ∀ k : Nat, let w := (u) - v % (u) + k * (u)
       2*C u w + 2*C (4*u) w + 2 ≤ C (4*u) (4*w)) → Nat.gcd (a n) (a (n+1)) ≠ 4

def H3 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n < a (n+1) → ¬ a n ∣ a (n+1) →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    (let u := a n / 6
     let v := a (n+1) / 6
     let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
     ¬ 2 ∣ u → 3 ∣ u → ∀ k : Nat, let w := (6*u) - v % (6*u) + k * (6*u)
       2*C u w + 2*C (6*u) w + 1 ≤ C (6*u) (6*w)) → Nat.gcd (a n) (a (n+1)) ≠ 6

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067992_R2_H2_R1.H2 := by
  intro small four six a n ha hg prim inc nd hp hq
  have noSmall := small a n ha hg prim inc nd hp hq
  have noSix := six a n ha hg prim inc nd hp hq
  have fourOther := four a n ha hg prim inc nd hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at noSmall ⊢
  intro which
  rcases which with e | e | e | e
  · exact noSmall (Or.inl e)
  · exact noSmall (Or.inr e)
  · let u := a n / 4
    let v := a (n+1) / 4
    have leftDiv := Nat.gcd_dvd_left (a n) (a (n+1))
    have rightDiv := Nat.gcd_dvd_right (a n) (a (n+1))
    rw [e] at leftDiv rightDiv
    have leftEq : a n = 4*u := (Nat.mul_div_cancel' leftDiv).symm
    have rightEq : a (n+1) = 4*v := (Nat.mul_div_cancel' rightDiv).symm
    have gr := And.intro ha hg
    have hup := positive gr n
    have hvp := positive gr (n+1)
    rw [leftEq] at hup
    rw [rightEq] at hvp
    have cop : Nat.Coprime u v := by
      have h := Nat.coprime_div_gcd_div_gcd (m := a n) (n := a (n+1)) (by omega)
      rwa [e] at h
    have hu2 : 1 < u := by
      by_contra! h
      have he : u = 1 := by omega
      apply nd
      rw [leftEq, rightEq, he, Nat.mul_one]
      exact dvd_mul_right _ _
    have strict := refined_count gr prim (by decide : 1 < 4)
      (by omega : 0 < u) (by omega : 0 < v) leftEq rightEq
    apply fourOther _ (fun ev => OMA.FourReflection.four_mirror_after_failure hu2 ev cop strict) e
    by_contra! notOther
    obtain ⟨ev,sz⟩ := notOther
    have oddv : v % 2 = 1 := by
      by_contra hn
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) ev (by omega : 2 ∣ v) cop
    have lower := OMA.FourDilation.four_count (by omega : 0 < u) ev oddv (by simpa [u] using sz)
    omega
  · let u := a n / 6
    let v := a (n+1) / 6
    have leftDiv := Nat.gcd_dvd_left (a n) (a (n+1))
    have rightDiv := Nat.gcd_dvd_right (a n) (a (n+1))
    rw [e] at leftDiv rightDiv
    have leftEq : a n = 6*u := (Nat.mul_div_cancel' leftDiv).symm
    have rightEq : a (n+1) = 6*v := (Nat.mul_div_cancel' rightDiv).symm
    have gr := And.intro ha hg
    have hup := positive gr n
    have hvp := positive gr (n+1)
    rw [leftEq] at hup
    rw [rightEq] at hvp
    have hu2 : 1 < u := by
      by_contra! h
      have he : u = 1 := by omega
      apply nd
      rw [leftEq, rightEq, he, Nat.mul_one]
      exact dvd_mul_right _ _
    have cop : Nat.Coprime u v := by
      have h := Nat.coprime_div_gcd_div_gcd (m := a n) (n := a (n+1)) (by omega)
      rwa [e] at h
    have strict := refined_count gr prim (by decide : 1 < 6)
      (by omega : 0 < u) (by omega : 0 < v) leftEq rightEq
    exact noSix (fun odd three => OMA.FourReflection.six_mirror_after_failure hu2 odd three cop strict) e


end OMA.R_oeis_a067992_R2_H2_R1_H2_R1
