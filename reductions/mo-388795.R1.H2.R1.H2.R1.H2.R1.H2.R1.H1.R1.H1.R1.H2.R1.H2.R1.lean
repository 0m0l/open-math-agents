import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace H2PockFuel
private def powModAux (m a e acc : Nat) : Nat :=
  if _h : e = 0 then acc else
    powModAux m ((a*a)%m) (e/2) (if e%2=0 then acc else (acc*a)%m)
termination_by e
decreasing_by omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem cast_powModAux (m a e acc : Nat) :
    (powModAux m a e acc : ZMod m) = (acc : ZMod m) * (a : ZMod m) ^ e := by
  induction e using Nat.strong_induction_on generalizing a acc with
  | h e ih =>
    rw [powModAux]
    split
    · next he => subst e; simp
    · next he =>
      rw [ih (e/2) (by omega)]
      split
      · next H =>
        push_cast [ZMod.natCast_mod]
        rw [← pow_two, ← pow_mul, show 2*(e/2)=e by omega]
      · next H =>
        push_cast [ZMod.natCast_mod]
        rw [← pow_two, ← pow_mul, mul_assoc, ← pow_succ']
        rw [show 2*(e/2)+1=e by omega]

private def powModFuel (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k+1, a, e, acc =>
      if e=0 then acc else
        powModFuel m k ((a*a)%m) (e/2) (if e%2=0 then acc else (acc*a)%m)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem cast_powModFuel (m k a e acc : Nat) (he : e < 2^k) :
    (powModFuel m k a e acc : ZMod m) = (acc : ZMod m) * (a : ZMod m)^e := by
  induction k generalizing a e acc with
  | zero =>
    have h0 : e=0 := by simpa using he
    subst e
    simp [powModFuel]
  | succ k ih =>
    rw [powModFuel]
    split
    · next h => subst e; simp
    · next h =>
      have he' : e/2 < 2^k := by
        rw [pow_succ] at he
        omega
      rw [ih _ _ _ he']
      split
      · next H =>
        push_cast [ZMod.natCast_mod]
        rw [← pow_two, ← pow_mul, show 2*(e/2)=e by omega]
      · next H =>
        push_cast [ZMod.natCast_mod]
        rw [← pow_two, ← pow_mul, mul_assoc, ← pow_succ', show 2*(e/2)+1=e by omega]

private def powMod (m a e : Nat) : Nat :=
  if e < 2^64 then powModFuel m 64 a e 1 else powModAux m a e 1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem cast_powMod (m a e : Nat) :
    (powMod m a e : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod
  split
  · next h => rw [cast_powModFuel _ _ _ _ _ h]; simp
  · rw [cast_powModAux]; simp


set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem pocklington (n F a : Nat)
    (hn : 2 ≤ n) (hF : F ∣ n - 1) (hbig : n < F ^ 2)
    (hpow : powMod n a (n-1) = 1)
    (hcheck : ∀ q : Nat, q.Prime → q ∣ F →
      (powMod n a ((n-1)/q) - 1).Coprime n) : n.Prime := by
  by_contra hnot
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdiv : p ∣ n := n.minFac_dvd
  have hpsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  letI : Fact p.Prime := ⟨hp⟩
  let hmap := ZMod.castHom hpdiv (ZMod p)
  have hcast (e : Nat) : (powMod n a e : ZMod p) = (a : ZMod p) ^ e := by
    have h := congrArg hmap (cast_powMod n a e)
    change hmap (powMod n a e : ZMod n) = hmap ((a : ZMod n) ^ e) at h
    rw [map_natCast, map_pow, map_natCast] at h
    exact h
  have hw : (a : ZMod p) ^ (n-1) = 1 := by
    rw [← hcast, hpow]
    norm_cast
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : n-1 ≠ 0)] at hw
    exact zero_ne_one hw
  let o := orderOf (a : ZMod p)
  have ho : o ∣ n - 1 := orderOf_dvd_of_pow_eq_one hw
  have hop : o ∣ p-1 := ZMod.orderOf_dvd_card_sub_one ha0
  obtain ⟨t, ht⟩ := ho
  have hcop : F.Coprime t := by
    apply Nat.coprime_of_dvd
    intro q hq hqF hqt
    obtain ⟨j,hj⟩ := hqt
    have hmul : n-1 = (o*j)*q := by rw [ht,hj]; ring
    have hdiv : (n-1)/q = o*j := by
      rw [hmul, Nat.mul_div_cancel _ hq.pos]
    have hqpow : (a : ZMod p) ^ ((n-1)/q) = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [hdiv]
      exact dvd_mul_right _ _
    have hres : (powMod n a ((n-1)/q) : ZMod p) = 1 := (hcast _).trans hqpow
    have hmod : 1 ≡ powMod n a ((n-1)/q) [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using hres.symm
    have hd : p ∣ powMod n a ((n-1)/q) - 1 := hmod.dvd'
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (hcheck q hq hqF) hd hpdiv)
  have hFo : F ∣ o := hcop.dvd_of_dvd_mul_right (ht ▸ hF)
  have hFp : F ∣ p-1 := hFo.trans hop
  have hle : F ≤ p-1 := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
  have hs : F ≤ p := by omega
  have hss : F ^ 2 ≤ p ^ 2 := by gcongr
  omega
private def factorProduct : List (Nat × Nat) → Nat
  | [] => 1
  | pe :: ps => pe.1 ^ pe.2 * factorProduct ps

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem primeDvdFactorProduct {q : Nat} (hq : q.Prime) (fs : List (Nat × Nat))
    (hd : q ∣ factorProduct fs) : ∃ pe ∈ fs, q ∣ pe.1 := by
  induction fs with
  | nil =>
    exact (hq.not_dvd_one hd).elim
  | cons pe ps ih =>
    rw [factorProduct, Nat.Prime.dvd_mul hq] at hd
    rcases hd with h | h
    · exact ⟨pe, List.mem_cons_self, hq.dvd_of_dvd_pow h⟩
    · obtain ⟨r, hr, hrd⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hrd⟩

private def checkPock (n a : Nat) (fs : List (Nat × Nat)) : Bool :=
  decide (2 ≤ n ∧ factorProduct fs ∣ n-1 ∧ n < (factorProduct fs)^2 ∧ powMod n a (n-1) = 1) &&
    fs.all (fun pe => decide ((powMod n a ((n-1)/pe.1)-1).Coprime n))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem pockCert (n a : Nat) (fs : List (Nat × Nat))
    (hpr : fs.Forall (fun pe => pe.1.Prime))
    (hc : checkPock n a fs = true) : n.Prime := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hn,hF,hbig,hw⟩ := of_decide_eq_true h0
  apply pocklington n (factorProduct fs) a hn hF hbig hw
  intro q hq hd
  obtain ⟨r, hr, hrd⟩ := primeDvdFactorProduct hq fs hd
  have hp := List.forall_iff_forall_mem.mp hpr r hr
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hrd
  subst q
  exact of_decide_eq_true (List.all_eq_true.mp h1 r hr)

end H2PockFuel

namespace H2Base
private def C (l r : Nat) : Nat :=
  ((Finset.Icc l r).filter fun n => ((n^2-n+4)/2).Prime).card
private def Strict (u v : Nat) : Prop :=
  ∀ d : Nat, 1 ≤ d → d ≤ u-49 →
      max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧
      C (u-d+1) u < C (v+1) (v+d)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem anchorLower {u d : Nat} {dist : List Nat}
    (nd : dist.Nodup)
    (hidx : ∀ j ∈ dist, j ≤ u)
    (hprime : ∀ j ∈ dist, (((u-j)^2-(u-j)+4)/2).Prime)
    (hd : 1 ≤ d) (hdu : d ≤ u) :
    (dist.filter fun j => decide (j<d)).length ≤ C (u-d+1) u := by
  let L := dist.filter fun j => decide (j<d)
  have hc : L.toFinset.card = L.length := List.toFinset_card_of_nodup (nd.filter _)
  change L.length ≤ C (u-d+1) u
  rw [← hc]
  unfold C
  apply Finset.card_le_card_of_injOn (fun j => u-j)
  · intro j hj
    have hm : j ∈ L := List.mem_toFinset.mp hj
    obtain ⟨hj0,hjd⟩ := List.mem_filter.mp hm
    have hju := hidx j hj0
    have hlt : j < d := of_decide_eq_true hjd
    apply Finset.mem_filter.mpr
    have hmem : u-j ∈ Finset.Icc (u-d+1) u := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    exact ⟨hmem,hprime j hj0⟩
  · intro j hj k hk h
    have hj0 := (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
    have hk0 := (List.mem_filter.mp (List.mem_toFinset.mp hk)).1
    have hjle := hidx j hj0
    have hkle := hidx k hk0
    dsimp only at h
    omega
end H2Base
namespace H2Tail60
open H2Base

private def f (n : Nat) : Nat := (n * (n - 1)) / 2 + 2
private def period : Nat := 60
private def slot (n : Nat) : Bool := (Nat.gcd (f (n % period)) 30 == 1)

private def cap (a d : Nat) : Nat :=
  ((List.range d).filter fun i => slot (a+i)).length

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem cap_congr {a b d : Nat} (eq : a % 60 = b % 60) :
    cap a d = cap b d := by
  unfold cap
  congr 1
  apply List.filter_congr
  intro i _
  have same : (a+i)%60 = (b+i)%60 := by
    rw [← Nat.mod_add_mod a 60 i, ← Nat.mod_add_mod b 60 i, eq]
  simp [slot, period, same]

section
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem step_pos (a : Nat) (positive : 1 ≤ a) :
    f (a + 60) = f a + (2*a + 59)*30 := by
  have h₁ : a + 60 - 1 = (a-1)+60 := by omega
  have h₂ : (a+60)*((a-1)+60) =
      a * (a-1) + (2*a + 59)*30*2 := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  unfold f
  rw [h₁,h₂,Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem step (a : Nat) :
    f (a + 60) % 30 = f a % 30 := by
  by_cases h : 1 ≤ a
  · rw [step_pos _ h, Nat.add_mul_mod_self_right]
  · have : a = 0 := by omega
    subst a
    decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem normalize (a : Nat) :
    f a % 30 = f (a % 60) % 30 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a < 60
    · rw [Nat.mod_eq_of_lt ha]
    · have hr : a = (a - 60) + 60 := by omega
      calc
        f a % 30 = f (a - 60) % 30 := by
          exact (congrArg (fun n => f n % 30) hr).trans (step _)
        _ = f ((a - 60) % 60) % 30 := ih _ (by omega)
        _ = f (a % 60) % 30 := by
          rw [← Nat.mod_eq_sub_mod (by omega : a ≥ 60)]


set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem slot_exact (a : Nat) : slot a = (Nat.gcd (f a) 30 == 1) := by
  have eq : Nat.gcd (f (a % 60)) 30 = Nat.gcd (f a) 30 := by
    rw [Nat.gcd_comm _ 30, Nat.gcd_rec 30, ← normalize a]
    rw [← Nat.gcd_rec 30, Nat.gcd_comm 30]
  unfold slot period
  rw [eq]
end



set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem f_eq (n : Nat) : f n = (n ^ 2 - n + 4) / 2 := by
  unfold f
  rw [Nat.mul_sub, Nat.mul_one, pow_two]
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem primeSlot {n : Nat} (hn : 9 ≤ n) (hp : (f n).Prime) :
    slot n = true := by
  have hm : 9 * 8 ≤ n * (n-1) := Nat.mul_le_mul hn (by omega)
  have large : 30 < f n := by
    unfold f
    omega
  have cop : (f n).Coprime 30 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt large) (Nat.le_of_dvd (by decide) h))
  rw [slot_exact]
  exact beq_iff_eq.mpr cop

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem bound (a d : Nat) (ha : 9 ≤ a) (hd : 1 ≤ d) :
    C a (a + d - 1) ≤ cap a d := by
  let L := (List.range d).filter (fun i => slot (a+i))
  have cardL : L.toFinset.card = cap a d := by
    unfold cap
    exact List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  rw [← cardL]
  unfold C
  apply Finset.card_le_card_of_injOn (fun n => n-a)
  · intro n hn
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hr⟩ := Finset.mem_Icc.mp hi
    have same : a + (n-a) = n := by omega
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by change n-a < d; omega), ?_⟩
    rw [same]
    apply primeSlot (ha.trans lo)
    rwa [f_eq]
  · intro n hn m hm eq
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    dsimp only at eq
    omega

end H2Tail60

namespace H2Tail60
open H2Base
private def rowPass (lens : List Nat) (width : Nat) (dist : List Nat) : Bool :=
  (List.range 60).all fun a =>
    lens.any fun d =>
      decide (min (cap a d) (cap (a+width+60-d) d) ≤
        (dist.filter fun j => decide (j<d)).length)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem excludeAnchors {u v : Nat} {dist lens : List Nat}
    (hu : 85 ≤ u) (hv : u ≤ v)
    (hLens : ∀ d ∈ lens, 1 ≤ d ∧ d ≤ 36)
    (row : rowPass lens (u % 60) dist = true)
    (nd : dist.Nodup) (hi : ∀ j ∈ dist, j ≤ u)
    (hp : ∀ j ∈ dist, (((u-j)^2-(u-j)+4)/2).Prime)
    (strict : Strict u v) : False := by
  let a := (v+1)%60
  have ha : a ∈ List.range 60 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨d, hd, htest⟩ := List.any_eq_true.mp (List.all_eq_true.mp row a ha)
  have hd' := hLens d hd
  have hmin := of_decide_eq_true htest
  have hb := anchorLower nd hi hp hd'.1 (by omega : d ≤ u)
  obtain ⟨hr,hl⟩ := strict d hd'.1 (by omega)
  have eql : (v+1)%60 = a%60 := by simp [a]
  have eqr : (u+v-d+1)%60 = (a+u%60+60-d)%60 := by
    dsimp [a]
    omega
  have bl := bound (v+1) d (by omega) hd'.1
  have br := bound (u+v-d+1) d (by omega) hd'.1
  rw [show v+1+d-1 = v+d by omega, cap_congr (d:=d) eql] at bl
  rw [show u+v-d+1+d-1 = u+v by omega, cap_congr (d:=d) eqr] at br
  omega
end H2Tail60
namespace H2Tail1020
open H2Base

private def f (n : Nat) : Nat := (n * (n - 1)) / 2 + 2
private def period : Nat := 1020
private def slot (n : Nat) : Bool := (Nat.gcd (f (n % period)) 510 == 1)

private def cap (a d : Nat) : Nat :=
  ((List.range d).filter fun i => slot (a+i)).length

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem cap_congr {a b d : Nat} (eq : a % 1020 = b % 1020) :
    cap a d = cap b d := by
  unfold cap
  congr 1
  apply List.filter_congr
  intro i _
  have same : (a+i)%1020 = (b+i)%1020 := by
    rw [← Nat.mod_add_mod a 1020 i, ← Nat.mod_add_mod b 1020 i, eq]
  simp [slot, period, same]

section
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem step_pos (a : Nat) (positive : 1 ≤ a) :
    f (a + 1020) = f a + (2*a + 1019)*510 := by
  have h₁ : a + 1020 - 1 = (a-1)+1020 := by omega
  have h₂ : (a+1020)*((a-1)+1020) =
      a * (a-1) + (2*a + 1019)*510*2 := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  unfold f
  rw [h₁,h₂,Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem step (a : Nat) :
    f (a + 1020) % 510 = f a % 510 := by
  by_cases h : 1 ≤ a
  · rw [step_pos _ h, Nat.add_mul_mod_self_right]
  · have : a = 0 := by omega
    subst a
    decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem normalize (a : Nat) :
    f a % 510 = f (a % 1020) % 510 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a < 1020
    · rw [Nat.mod_eq_of_lt ha]
    · have hr : a = (a - 1020) + 1020 := by omega
      calc
        f a % 510 = f (a - 1020) % 510 := by
          exact (congrArg (fun n => f n % 510) hr).trans (step _)
        _ = f ((a - 1020) % 1020) % 510 := ih _ (by omega)
        _ = f (a % 1020) % 510 := by
          rw [← Nat.mod_eq_sub_mod (by omega : a ≥ 1020)]


set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem slot_exact (a : Nat) : slot a = (Nat.gcd (f a) 510 == 1) := by
  have eq : Nat.gcd (f (a % 1020)) 510 = Nat.gcd (f a) 510 := by
    rw [Nat.gcd_comm _ 510, Nat.gcd_rec 510, ← normalize a]
    rw [← Nat.gcd_rec 510, Nat.gcd_comm 510]
  unfold slot period
  rw [eq]
end



set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem f_eq (n : Nat) : f n = (n ^ 2 - n + 4) / 2 := by
  unfold f
  rw [Nat.mul_sub, Nat.mul_one, pow_two]
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem primeSlot {n : Nat} (hn : 33 ≤ n) (hp : (f n).Prime) :
    slot n = true := by
  have hm : 33 * 32 ≤ n * (n-1) := Nat.mul_le_mul hn (by omega)
  have large : 510 < f n := by
    unfold f
    omega
  have cop : (f n).Coprime 510 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt large) (Nat.le_of_dvd (by decide) h))
  rw [slot_exact]
  exact beq_iff_eq.mpr cop

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem bound (a d : Nat) (ha : 33 ≤ a) (hd : 1 ≤ d) :
    C a (a + d - 1) ≤ cap a d := by
  let L := (List.range d).filter (fun i => slot (a+i))
  have cardL : L.toFinset.card = cap a d := by
    unfold cap
    exact List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  rw [← cardL]
  unfold C
  apply Finset.card_le_card_of_injOn (fun n => n-a)
  · intro n hn
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hr⟩ := Finset.mem_Icc.mp hi
    have same : a + (n-a) = n := by omega
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by change n-a < d; omega), ?_⟩
    rw [same]
    apply primeSlot (ha.trans lo)
    rwa [f_eq]
  · intro n hn m hm eq
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    dsimp only at eq
    omega

end H2Tail1020

namespace H2Tail1020
open H2Base
private def rowPass (lens : List Nat) (width : Nat) (dist : List Nat) : Bool :=
  (List.range 1020).all fun a =>
    lens.any fun d =>
      decide (min (cap a d) (cap (a+width+1020-d) d) ≤
        (dist.filter fun j => decide (j<d)).length)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem excludeAnchors {u v : Nat} {dist lens : List Nat}
    (hu : 85 ≤ u) (hv : u ≤ v)
    (hLens : ∀ d ∈ lens, 1 ≤ d ∧ d ≤ 36)
    (row : rowPass lens (u % 1020) dist = true)
    (nd : dist.Nodup) (hi : ∀ j ∈ dist, j ≤ u)
    (hp : ∀ j ∈ dist, (((u-j)^2-(u-j)+4)/2).Prime)
    (strict : Strict u v) : False := by
  let a := (v+1)%1020
  have ha : a ∈ List.range 1020 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨d, hd, htest⟩ := List.any_eq_true.mp (List.all_eq_true.mp row a ha)
  have hd' := hLens d hd
  have hmin := of_decide_eq_true htest
  have hb := anchorLower nd hi hp hd'.1 (by omega : d ≤ u)
  obtain ⟨hr,hl⟩ := strict d hd'.1 (by omega)
  have eql : (v+1)%1020 = a%1020 := by simp [a]
  have eqr : (u+v-d+1)%1020 = (a+u%1020+1020-d)%1020 := by
    dsimp [a]
    omega
  have bl := bound (v+1) d (by omega) hd'.1
  have br := bound (u+v-d+1) d (by omega) hd'.1
  rw [show v+1+d-1 = v+d by omega, cap_congr (d:=d) eql] at bl
  rw [show u+v-d+1+d-1 = u+v by omega, cap_congr (d:=d) eqr] at br
  omega
end H2Tail1020

namespace H2Record
open H2Base
private def oldLens : List Nat := [1,3,5,8,9]
private def canonicalRows : List (Nat × List Nat) :=
  ([3,7,11,15,19,23,27,31,35,39,43,47,51,55,59] : List Nat).flatMap (fun w => [(w,[])]) ++
  ([0,1,4,12,13,16,24,25,28,36,37,40,48,49,52] : List Nat).flatMap (fun w => [(w,[2]),(w,[6,7])]) ++
  ([2,26,50] : List Nat).flatMap (fun w => [(w,[0]),(w,[1,2])]) ++
  ([5,8,20,29,41,44] : List Nat).flatMap (fun w => [(w,[2])]) ++
  ([6,9,10,18,21,22,30,33,34,42,45,46,54,57,58] : List Nat).flatMap (fun w => [(w,[4]),(w,[6,7])]) ++
  ([14,38] : List Nat).flatMap (fun w => [(w,[0]),(w,[7,8])]) ++
  ([17,32,53,56] : List Nat).flatMap (fun w => [(w,[2]),(w,[3,4])])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem canonicalPass : canonicalRows.all (fun r => H2Tail60.rowPass oldLens r.1 r.2) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem rowPassMono {lens old new : List Nat} {w : Nat}
    (hrow : H2Tail60.rowPass lens w old = true)
    (hdom : ∀ d ∈ lens, (old.filter fun j => decide (j<d)).length ≤
      (new.filter fun j => decide (j<d)).length) :
    H2Tail60.rowPass lens w new = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨d,hd,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hrow a ha)
  apply List.any_eq_true.mpr
  refine ⟨d,hd,?_⟩
  apply decide_eq_true
  exact (of_decide_eq_true h).trans (hdom d hd)

private structure WidthRecord where
  u : Nat
  dist : List Nat
  floor : List Nat

private def checkRecord (anchors : List Nat) (r : WidthRecord) : Bool :=
  decide (85 ≤ r.u ∧ r.dist.Nodup ∧ (r.u % 60,r.floor) ∈ canonicalRows) &&
  r.dist.all (fun j => decide (j ≤ r.u ∧ r.u-j ∈ anchors)) &&
  oldLens.all (fun d => decide ((r.floor.filter fun j => decide (j<d)).length ≤
    (r.dist.filter fun j => decide (j<d)).length))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem excludeCheckedRecord {anchors : List Nat} (r : WidthRecord)
    (hA : ∀ p ∈ anchors, ((p^2-p+4)/2).Prime)
    (hc : checkRecord anchors r = true) {v : Nat}
    (hv : r.u ≤ v) (hs : Strict r.u v) : False := by
  simp only [checkRecord, Bool.and_eq_true_iff] at hc
  obtain ⟨⟨hbasic,hanchors⟩,hdom⟩ := hc
  obtain ⟨hu,hnd,hfloor⟩ := of_decide_eq_true hbasic
  have hrow := List.all_eq_true.mp canonicalPass (r.u%60,r.floor) hfloor
  have hrow' := rowPassMono hrow (fun d hd => of_decide_eq_true (List.all_eq_true.mp hdom d hd))
  apply H2Tail60.excludeAnchors hu hv _ hrow' hnd _ _ hs
  · intro d hd
    simp only [oldLens, List.mem_cons,List.not_mem_nil,or_false] at hd
    omega
  · intro j hj; exact (of_decide_eq_true (List.all_eq_true.mp hanchors j hj)).1
  · intro j hj; exact hA _ (of_decide_eq_true (List.all_eq_true.mp hanchors j hj)).2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem excludeCheckedRecords {anchors : List Nat} {records : List WidthRecord}
    (hA : ∀ p ∈ anchors, ((p^2-p+4)/2).Prime)
    (hc : records.all (checkRecord anchors) = true) :
    ∀ r ∈ records, ∀ v, r.u ≤ v → Strict r.u v → False := by
  intro r hr v hv hs
  exact excludeCheckedRecord r hA (List.all_eq_true.mp hc r hr) hv hs
end H2Record

namespace H2PilotPrimes
open H2PockFuel
private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem p103 : Nat.Prime 103 := by norm_num
private theorem p107 : Nat.Prime 107 := by norm_num
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem p113 : Nat.Prime 113 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p131 : Nat.Prime 131 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p139 : Nat.Prime 139 := by norm_num
private theorem p149 : Nat.Prime 149 := by norm_num
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p157 : Nat.Prime 157 := by norm_num
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem p167 : Nat.Prime 167 := by norm_num
private theorem p173 : Nat.Prime 173 := by norm_num
private theorem p179 : Nat.Prime 179 := by norm_num
private theorem p181 : Nat.Prime 181 := by norm_num
private theorem p191 : Nat.Prime 191 := by norm_num
private theorem p193 : Nat.Prime 193 := by norm_num
private theorem p197 : Nat.Prime 197 := by norm_num
private theorem p199 : Nat.Prime 199 := by norm_num
private theorem p211 : Nat.Prime 211 := by norm_num
private theorem p223 : Nat.Prime 223 := by norm_num
private theorem p227 : Nat.Prime 227 := by norm_num
private theorem p229 : Nat.Prime 229 := by norm_num
private theorem p233 : Nat.Prime 233 := by norm_num
private theorem p239 : Nat.Prime 239 := by norm_num
private theorem p241 : Nat.Prime 241 := by norm_num
private theorem p251 : Nat.Prime 251 := by norm_num
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p263 : Nat.Prime 263 := by norm_num
private theorem p269 : Nat.Prime 269 := by norm_num
private theorem p271 : Nat.Prime 271 := by norm_num
private theorem p277 : Nat.Prime 277 := by norm_num
private theorem p281 : Nat.Prime 281 := by norm_num
private theorem p283 : Nat.Prime 283 := by norm_num
private theorem p293 : Nat.Prime 293 := by norm_num
private theorem p307 : Nat.Prime 307 := by norm_num
private theorem p311 : Nat.Prime 311 := by norm_num
private theorem p313 : Nat.Prime 313 := by norm_num
private theorem p317 : Nat.Prime 317 := by norm_num
private theorem p331 : Nat.Prime 331 := by norm_num
private theorem p337 : Nat.Prime 337 := by norm_num
private theorem p347 : Nat.Prime 347 := by norm_num
private theorem p349 : Nat.Prime 349 := by norm_num
private theorem p353 : Nat.Prime 353 := by norm_num
private theorem p359 : Nat.Prime 359 := by norm_num
private theorem p367 : Nat.Prime 367 := by norm_num
private theorem p373 : Nat.Prime 373 := by norm_num
private theorem p379 : Nat.Prime 379 := by norm_num
private theorem p389 : Nat.Prime 389 := by norm_num
private theorem p397 : Nat.Prime 397 := by norm_num
private theorem p401 : Nat.Prime 401 := by norm_num
private theorem p409 : Nat.Prime 409 := by norm_num
private theorem p419 : Nat.Prime 419 := by norm_num
private theorem p421 : Nat.Prime 421 := by norm_num
private theorem p431 : Nat.Prime 431 := by norm_num
private theorem p433 : Nat.Prime 433 := by norm_num
private theorem p439 : Nat.Prime 439 := by norm_num
private theorem p443 : Nat.Prime 443 := by norm_num
private theorem p449 : Nat.Prime 449 := by norm_num
private theorem p457 : Nat.Prime 457 := by norm_num
private theorem p461 : Nat.Prime 461 := by norm_num
private theorem p463 : Nat.Prime 463 := by norm_num
private theorem p467 : Nat.Prime 467 := by norm_num
private theorem p479 : Nat.Prime 479 := by norm_num
private theorem p487 : Nat.Prime 487 := by norm_num
private theorem p491 : Nat.Prime 491 := by norm_num
private theorem p499 : Nat.Prime 499 := by norm_num
private theorem p503 : Nat.Prime 503 := by norm_num
private theorem p509 : Nat.Prime 509 := by norm_num
private theorem p521 : Nat.Prime 521 := by norm_num
private theorem p523 : Nat.Prime 523 := by norm_num
private theorem p541 : Nat.Prime 541 := by norm_num
private theorem p547 : Nat.Prime 547 := by norm_num
private theorem p557 : Nat.Prime 557 := by norm_num
private theorem p563 : Nat.Prime 563 := by norm_num
private theorem p569 : Nat.Prime 569 := by norm_num
private theorem p571 : Nat.Prime 571 := by norm_num
private theorem p587 : Nat.Prime 587 := by norm_num
private theorem p593 : Nat.Prime 593 := by norm_num
private theorem p599 : Nat.Prime 599 := by norm_num
private theorem p601 : Nat.Prime 601 := by norm_num
private theorem p613 : Nat.Prime 613 := by norm_num
private theorem p617 : Nat.Prime 617 := by norm_num
private theorem p619 : Nat.Prime 619 := by norm_num
private theorem p631 : Nat.Prime 631 := by norm_num
private theorem p641 : Nat.Prime 641 := by norm_num
private theorem p643 : Nat.Prime 643 := by norm_num
private theorem p647 : Nat.Prime 647 := by norm_num
private theorem p653 : Nat.Prime 653 := by norm_num
private theorem p659 : Nat.Prime 659 := by norm_num
private theorem p661 : Nat.Prime 661 := by norm_num
private theorem p673 : Nat.Prime 673 := by norm_num
private theorem p677 : Nat.Prime 677 := by norm_num
private theorem p683 : Nat.Prime 683 := by norm_num
private theorem p691 : Nat.Prime 691 := by norm_num
private theorem p701 : Nat.Prime 701 := by norm_num
private theorem p709 : Nat.Prime 709 := by norm_num
private theorem p719 : Nat.Prime 719 := by norm_num
private theorem p727 : Nat.Prime 727 := by norm_num
private theorem p733 : Nat.Prime 733 := by norm_num
private theorem p739 : Nat.Prime 739 := by norm_num
private theorem p743 : Nat.Prime 743 := by norm_num
private theorem p751 : Nat.Prime 751 := by norm_num
private theorem p757 : Nat.Prime 757 := by norm_num
private theorem p761 : Nat.Prime 761 := by norm_num
private theorem p769 : Nat.Prime 769 := by norm_num
private theorem p773 : Nat.Prime 773 := by norm_num
private theorem p787 : Nat.Prime 787 := by norm_num
private theorem p809 : Nat.Prime 809 := by norm_num
private theorem p811 : Nat.Prime 811 := by norm_num
private theorem p823 : Nat.Prime 823 := by norm_num
private theorem p827 : Nat.Prime 827 := by norm_num
private theorem p829 : Nat.Prime 829 := by norm_num
private theorem p839 : Nat.Prime 839 := by norm_num
private theorem p863 : Nat.Prime 863 := by norm_num
private theorem p877 : Nat.Prime 877 := by norm_num
private theorem p881 : Nat.Prime 881 := by norm_num
private theorem p883 : Nat.Prime 883 := by norm_num
private theorem p887 : Nat.Prime 887 := by norm_num
private theorem p907 : Nat.Prime 907 := by norm_num
private theorem p911 : Nat.Prime 911 := by norm_num
private theorem p919 : Nat.Prime 919 := by norm_num
private theorem p947 : Nat.Prime 947 := by norm_num
private theorem p953 : Nat.Prime 953 := by norm_num
private theorem p967 : Nat.Prime 967 := by norm_num
private theorem p971 : Nat.Prime 971 := by norm_num
private theorem p977 : Nat.Prime 977 := by norm_num
private theorem p983 : Nat.Prime 983 := by norm_num
private theorem p991 : Nat.Prime 991 := by norm_num
private theorem p997 : Nat.Prime 997 := by norm_num
private theorem p1009 : Nat.Prime 1009 := by norm_num
private theorem p1013 : Nat.Prime 1013 := by norm_num
private theorem p1021 : Nat.Prime 1021 := by norm_num
private theorem p1031 : Nat.Prime 1031 := by norm_num
private theorem p1033 : Nat.Prime 1033 := by norm_num
private theorem p1039 : Nat.Prime 1039 := by norm_num
private theorem p1049 : Nat.Prime 1049 := by norm_num
private theorem p1051 : Nat.Prime 1051 := by norm_num
private theorem p1061 : Nat.Prime 1061 := by norm_num
private theorem p1063 : Nat.Prime 1063 := by norm_num
private theorem p1069 : Nat.Prime 1069 := by norm_num
private theorem p1087 : Nat.Prime 1087 := by norm_num
private theorem p1093 : Nat.Prime 1093 := by norm_num
private theorem p1097 : Nat.Prime 1097 := by norm_num
private theorem p1109 : Nat.Prime 1109 := by norm_num
private theorem p1117 : Nat.Prime 1117 := by norm_num
private theorem p1123 : Nat.Prime 1123 := by norm_num
private theorem p1129 : Nat.Prime 1129 := by norm_num
private theorem p1163 : Nat.Prime 1163 := by norm_num
private theorem p1171 : Nat.Prime 1171 := by norm_num
private theorem p1187 : Nat.Prime 1187 := by norm_num
private theorem p1193 : Nat.Prime 1193 := by norm_num
private theorem p1201 : Nat.Prime 1201 := by norm_num
private theorem p1213 : Nat.Prime 1213 := by norm_num
private theorem p1223 : Nat.Prime 1223 := by norm_num
private theorem p1229 : Nat.Prime 1229 := by norm_num
private theorem p1231 : Nat.Prime 1231 := by norm_num
private theorem p1249 : Nat.Prime 1249 := by norm_num
private theorem p1279 : Nat.Prime 1279 := by norm_num
private theorem p1283 : Nat.Prime 1283 := by norm_num
private theorem p1289 : Nat.Prime 1289 := by norm_num
private theorem p1291 : Nat.Prime 1291 := by norm_num
private theorem p1297 : Nat.Prime 1297 := by norm_num
private theorem p1301 : Nat.Prime 1301 := by norm_num
private theorem p1303 : Nat.Prime 1303 := by norm_num
private theorem p1319 : Nat.Prime 1319 := by norm_num
private theorem p1327 : Nat.Prime 1327 := by norm_num
private theorem p1367 : Nat.Prime 1367 := by norm_num
private theorem p1373 : Nat.Prime 1373 := by norm_num
private theorem p1381 : Nat.Prime 1381 := by norm_num
private theorem p1399 : Nat.Prime 1399 := by norm_num
private theorem p1423 : Nat.Prime 1423 := by norm_num
private theorem p1427 : Nat.Prime 1427 := by norm_num
private theorem p1429 : Nat.Prime 1429 := by norm_num
private theorem p1439 : Nat.Prime 1439 := by norm_num
private theorem p1447 : Nat.Prime 1447 := by norm_num
private theorem p1451 : Nat.Prime 1451 := by norm_num
private theorem p1459 : Nat.Prime 1459 := by norm_num
private theorem p1471 : Nat.Prime 1471 := by norm_num
private theorem p1481 : Nat.Prime 1481 := by norm_num
private theorem p1487 : Nat.Prime 1487 := by norm_num
private theorem p1489 : Nat.Prime 1489 := by norm_num
private theorem p1493 : Nat.Prime 1493 := by norm_num
private theorem p1499 : Nat.Prime 1499 := by norm_num
private theorem p1523 : Nat.Prime 1523 := by norm_num
private theorem p1531 : Nat.Prime 1531 := by norm_num
private theorem p1543 : Nat.Prime 1543 := by norm_num
private theorem p1549 : Nat.Prime 1549 := by norm_num
private theorem p1553 : Nat.Prime 1553 := by norm_num
private theorem p1559 : Nat.Prime 1559 := by norm_num
private theorem p1567 : Nat.Prime 1567 := by norm_num
private theorem p1571 : Nat.Prime 1571 := by norm_num
private theorem p1579 : Nat.Prime 1579 := by norm_num
private theorem p1583 : Nat.Prime 1583 := by norm_num
private theorem p1597 : Nat.Prime 1597 := by norm_num
private theorem p1609 : Nat.Prime 1609 := by norm_num
private theorem p1613 : Nat.Prime 1613 := by norm_num
private theorem p1619 : Nat.Prime 1619 := by norm_num
private theorem p1621 : Nat.Prime 1621 := by norm_num
private theorem p1667 : Nat.Prime 1667 := by norm_num
private theorem p1697 : Nat.Prime 1697 := by norm_num
private theorem p1709 : Nat.Prime 1709 := by norm_num
private theorem p1733 : Nat.Prime 1733 := by norm_num
private theorem p1747 : Nat.Prime 1747 := by norm_num
private theorem p1753 : Nat.Prime 1753 := by norm_num
private theorem p1759 : Nat.Prime 1759 := by norm_num
private theorem p1787 : Nat.Prime 1787 := by norm_num
private theorem p1789 : Nat.Prime 1789 := by norm_num
private theorem p1801 : Nat.Prime 1801 := by norm_num
private theorem p1811 : Nat.Prime 1811 := by norm_num
private theorem p1823 : Nat.Prime 1823 := by norm_num
private theorem p1867 : Nat.Prime 1867 := by norm_num
private theorem p1871 : Nat.Prime 1871 := by norm_num
private theorem p1873 : Nat.Prime 1873 := by norm_num
private theorem p1877 : Nat.Prime 1877 := by norm_num
private theorem p1879 : Nat.Prime 1879 := by norm_num
private theorem p1889 : Nat.Prime 1889 := by norm_num
private theorem p1901 : Nat.Prime 1901 := by norm_num
private theorem p1931 : Nat.Prime 1931 := by norm_num
private theorem p1949 : Nat.Prime 1949 := by norm_num
private theorem p1951 : Nat.Prime 1951 := by norm_num
private theorem p1973 : Nat.Prime 1973 := by norm_num
private theorem p1979 : Nat.Prime 1979 := by norm_num
private theorem p1987 : Nat.Prime 1987 := by norm_num
private theorem p1993 : Nat.Prime 1993 := by norm_num
private theorem p1997 : Nat.Prime 1997 := by norm_num
private theorem p2003 : Nat.Prime 2003 := by norm_num
private theorem p2011 : Nat.Prime 2011 := by norm_num
private theorem p2029 : Nat.Prime 2029 := by norm_num
private theorem p2039 : Nat.Prime 2039 := by norm_num
private theorem p2069 : Nat.Prime 2069 := by norm_num
private theorem p2081 : Nat.Prime 2081 := by norm_num
private theorem p2087 : Nat.Prime 2087 := by norm_num
private theorem p2111 : Nat.Prime 2111 := by norm_num
private theorem p2129 : Nat.Prime 2129 := by norm_num
private theorem p2131 : Nat.Prime 2131 := by norm_num
private theorem p2137 : Nat.Prime 2137 := by norm_num
private theorem p2141 : Nat.Prime 2141 := by norm_num
private theorem p2153 : Nat.Prime 2153 := by norm_num
private theorem p2203 : Nat.Prime 2203 := by norm_num
private theorem p2213 : Nat.Prime 2213 := by norm_num
private theorem p2221 : Nat.Prime 2221 := by norm_num
private theorem p2237 : Nat.Prime 2237 := by norm_num
private theorem p2239 : Nat.Prime 2239 := by norm_num
private theorem p2243 : Nat.Prime 2243 := by norm_num
private theorem p2267 : Nat.Prime 2267 := by norm_num
private theorem p2269 : Nat.Prime 2269 := by norm_num
private theorem p2281 : Nat.Prime 2281 := by norm_num
private theorem p2293 : Nat.Prime 2293 := by norm_num
private theorem p2297 : Nat.Prime 2297 := by norm_num
private theorem p2309 : Nat.Prime 2309 := by norm_num
private theorem p2311 : Nat.Prime 2311 := by norm_num
private theorem p2333 : Nat.Prime 2333 := by norm_num
private theorem p2339 : Nat.Prime 2339 := by norm_num
private theorem p2341 : Nat.Prime 2341 := by norm_num
private theorem p2357 : Nat.Prime 2357 := by norm_num
private theorem p2371 : Nat.Prime 2371 := by norm_num
private theorem p2377 : Nat.Prime 2377 := by norm_num
private theorem p2381 : Nat.Prime 2381 := by norm_num
private theorem p2383 : Nat.Prime 2383 := by norm_num
private theorem p2389 : Nat.Prime 2389 := by norm_num
private theorem p2399 : Nat.Prime 2399 := by norm_num
private theorem p2411 : Nat.Prime 2411 := by norm_num
private theorem p2417 : Nat.Prime 2417 := by norm_num
private theorem p2437 : Nat.Prime 2437 := by norm_num
private theorem p2447 : Nat.Prime 2447 := by norm_num
private theorem p2473 : Nat.Prime 2473 := by norm_num
private theorem p2477 : Nat.Prime 2477 := by norm_num
private theorem p2521 : Nat.Prime 2521 := by norm_num
private theorem p2531 : Nat.Prime 2531 := by norm_num
private theorem p2539 : Nat.Prime 2539 := by norm_num
private theorem p2549 : Nat.Prime 2549 := by norm_num
private theorem p2551 : Nat.Prime 2551 := by norm_num
private theorem p2557 : Nat.Prime 2557 := by norm_num
private theorem p2591 : Nat.Prime 2591 := by norm_num
private theorem p2609 : Nat.Prime 2609 := by norm_num
private theorem p2617 : Nat.Prime 2617 := by norm_num
private theorem p2621 : Nat.Prime 2621 := by norm_num
private theorem p2647 : Nat.Prime 2647 := by norm_num
private theorem p2659 : Nat.Prime 2659 := by norm_num
private theorem p2671 : Nat.Prime 2671 := by norm_num
private theorem p2693 : Nat.Prime 2693 := by norm_num
private theorem p2707 : Nat.Prime 2707 := by norm_num
private theorem p2729 : Nat.Prime 2729 := by norm_num
private theorem p2731 : Nat.Prime 2731 := by norm_num
private theorem p2753 : Nat.Prime 2753 := by norm_num
private theorem p2767 : Nat.Prime 2767 := by norm_num
private theorem p2791 : Nat.Prime 2791 := by norm_num
private theorem p2797 : Nat.Prime 2797 := by norm_num
private theorem p2803 : Nat.Prime 2803 := by norm_num
private theorem p2819 : Nat.Prime 2819 := by norm_num
private theorem p2833 : Nat.Prime 2833 := by norm_num
private theorem p2837 : Nat.Prime 2837 := by norm_num
private theorem p2851 : Nat.Prime 2851 := by norm_num
private theorem p2857 : Nat.Prime 2857 := by norm_num
private theorem p2887 : Nat.Prime 2887 := by norm_num
private theorem p2897 : Nat.Prime 2897 := by norm_num
private theorem p2927 : Nat.Prime 2927 := by norm_num
private theorem p2957 : Nat.Prime 2957 := by norm_num
private theorem p2963 : Nat.Prime 2963 := by norm_num
private theorem p2969 : Nat.Prime 2969 := by norm_num
private theorem p3011 : Nat.Prime 3011 := by norm_num
private theorem p3019 : Nat.Prime 3019 := by norm_num
private theorem p3037 : Nat.Prime 3037 := by norm_num
private theorem p3041 : Nat.Prime 3041 := by norm_num
private theorem p3067 : Nat.Prime 3067 := by norm_num
private theorem p3089 : Nat.Prime 3089 := by norm_num
private theorem p3119 : Nat.Prime 3119 := by norm_num
private theorem p3137 : Nat.Prime 3137 := by norm_num
private theorem p3163 : Nat.Prime 3163 := by norm_num
private theorem p3169 : Nat.Prime 3169 := by norm_num
private theorem p3187 : Nat.Prime 3187 := by norm_num
private theorem p3203 : Nat.Prime 3203 := by norm_num
private theorem p3217 : Nat.Prime 3217 := by norm_num
private theorem p3221 : Nat.Prime 3221 := by norm_num
private theorem p3229 : Nat.Prime 3229 := by norm_num
private theorem p3251 : Nat.Prime 3251 := by norm_num
private theorem p3253 : Nat.Prime 3253 := by norm_num
private theorem p3271 : Nat.Prime 3271 := by norm_num
private theorem p3301 : Nat.Prime 3301 := by norm_num
private theorem p3307 : Nat.Prime 3307 := by norm_num
private theorem p3313 : Nat.Prime 3313 := by norm_num
private theorem p3329 : Nat.Prime 3329 := by norm_num
private theorem p3361 : Nat.Prime 3361 := by norm_num
private theorem p3371 : Nat.Prime 3371 := by norm_num
private theorem p3389 : Nat.Prime 3389 := by norm_num
private theorem p3407 : Nat.Prime 3407 := by norm_num
private theorem p3413 : Nat.Prime 3413 := by norm_num
private theorem p3449 : Nat.Prime 3449 := by norm_num
private theorem p3463 : Nat.Prime 3463 := by norm_num
private theorem p3517 : Nat.Prime 3517 := by norm_num
private theorem p3527 : Nat.Prime 3527 := by norm_num
private theorem p3533 : Nat.Prime 3533 := by norm_num
private theorem p3539 : Nat.Prime 3539 := by norm_num
private theorem p3547 : Nat.Prime 3547 := by norm_num
private theorem p3557 : Nat.Prime 3557 := by norm_num
private theorem p3571 : Nat.Prime 3571 := by norm_num
private theorem p3581 : Nat.Prime 3581 := by norm_num
private theorem p3583 : Nat.Prime 3583 := by norm_num
private theorem p3607 : Nat.Prime 3607 := by norm_num
private theorem p3623 : Nat.Prime 3623 := by norm_num
private theorem p3643 : Nat.Prime 3643 := by norm_num
private theorem p3659 : Nat.Prime 3659 := by norm_num
private theorem p3691 : Nat.Prime 3691 := by norm_num
private theorem p3709 : Nat.Prime 3709 := by norm_num
private theorem p3733 : Nat.Prime 3733 := by norm_num
private theorem p3779 : Nat.Prime 3779 := by norm_num
private theorem p3793 : Nat.Prime 3793 := by norm_num
private theorem p3797 : Nat.Prime 3797 := by norm_num
private theorem p3803 : Nat.Prime 3803 := by norm_num
private theorem p3851 : Nat.Prime 3851 := by norm_num
private theorem p3863 : Nat.Prime 3863 := by norm_num
private theorem p3877 : Nat.Prime 3877 := by norm_num
private theorem p3907 : Nat.Prime 3907 := by norm_num
private theorem p3911 : Nat.Prime 3911 := by norm_num
private theorem p3917 : Nat.Prime 3917 := by norm_num
private theorem p3929 : Nat.Prime 3929 := by norm_num
private theorem p4001 : Nat.Prime 4001 := by norm_num
private theorem p4007 : Nat.Prime 4007 := by norm_num
private theorem p4013 : Nat.Prime 4013 := by norm_num
private theorem p4019 : Nat.Prime 4019 := by norm_num
private theorem p4021 : Nat.Prime 4021 := by norm_num
private theorem p4027 : Nat.Prime 4027 := by norm_num
private theorem p4079 : Nat.Prime 4079 := by norm_num
private theorem p4091 : Nat.Prime 4091 := by norm_num
private theorem p4111 : Nat.Prime 4111 := by norm_num
private theorem p4127 : Nat.Prime 4127 := by norm_num
private theorem p4139 : Nat.Prime 4139 := by norm_num
private theorem p4159 : Nat.Prime 4159 := by norm_num
private theorem p4217 : Nat.Prime 4217 := by norm_num
private theorem p4253 : Nat.Prime 4253 := by norm_num
private theorem p4297 : Nat.Prime 4297 := by norm_num
private theorem p4421 : Nat.Prime 4421 := by norm_num
private theorem p4423 : Nat.Prime 4423 := by norm_num
private theorem p4441 : Nat.Prime 4441 := by norm_num
private theorem p4447 : Nat.Prime 4447 := by norm_num
private theorem p4451 : Nat.Prime 4451 := by norm_num
private theorem p4481 : Nat.Prime 4481 := by norm_num
private theorem p4519 : Nat.Prime 4519 := by norm_num
private theorem p4523 : Nat.Prime 4523 := by norm_num
private theorem p4547 : Nat.Prime 4547 := by norm_num
private theorem p4583 : Nat.Prime 4583 := by norm_num
private theorem p4603 : Nat.Prime 4603 := by norm_num
private theorem p4621 : Nat.Prime 4621 := by norm_num
private theorem p4643 : Nat.Prime 4643 := by norm_num
private theorem p4649 : Nat.Prime 4649 := by norm_num
private theorem p4651 : Nat.Prime 4651 := by norm_num
private theorem p4663 : Nat.Prime 4663 := by norm_num
private theorem p4691 : Nat.Prime 4691 := by norm_num
private theorem p4801 : Nat.Prime 4801 := by norm_num
private theorem p4877 : Nat.Prime 4877 := by norm_num
private theorem p4889 : Nat.Prime 4889 := by norm_num
private theorem p4909 : Nat.Prime 4909 := by norm_num
private theorem p4933 : Nat.Prime 4933 := by norm_num
private theorem p4967 : Nat.Prime 4967 := by norm_num
private theorem p4969 : Nat.Prime 4969 := by norm_num
private theorem p4993 : Nat.Prime 4993 := by norm_num
private theorem p5279 : Nat.Prime 5279 := pockCert 5279 2 [(13,1), (29,1)] ⟨p13, p29⟩ (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 := pockCert 5351 2 [(107,1)] p107 (by decide +kernel)
private theorem p5387 : Nat.Prime 5387 := pockCert 5387 2 [(2693,1)] p2693 (by decide +kernel)
private theorem p5479 : Nat.Prime 5479 := pockCert 5479 2 [(83,1)] p83 (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 := pockCert 5507 2 [(2753,1)] p2753 (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 := pockCert 5569 13 [(2,6), (29,1)] ⟨p2, p29⟩ (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 := pockCert 5639 2 [(2819,1)] p2819 (by decide +kernel)
private theorem p5651 : Nat.Prime 5651 := pockCert 5651 2 [(113,1)] p113 (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 := pockCert 5657 2 [(101,1)] p101 (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 := pockCert 5693 2 [(1423,1)] p1423 (by decide +kernel)
private theorem p5861 : Nat.Prime 5861 := pockCert 5861 2 [(293,1)] p293 (by decide +kernel)
private theorem p5903 : Nat.Prime 5903 := pockCert 5903 2 [(227,1)] p227 (by decide +kernel)
private theorem p5923 : Nat.Prime 5923 := pockCert 5923 2 [(3,2), (47,1)] ⟨p3, p47⟩ (by decide +kernel)
private theorem p5981 : Nat.Prime 5981 := pockCert 5981 3 [(13,1), (23,1)] ⟨p13, p23⟩ (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 := pockCert 6101 2 [(5,2), (61,1)] ⟨p5, p61⟩ (by decide +kernel)
private theorem p6151 : Nat.Prime 6151 := pockCert 6151 2 [(5,2), (41,1)] ⟨p5, p41⟩ (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 := pockCert 6173 2 [(1543,1)] p1543 (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 := pockCert 6197 2 [(1549,1)] p1549 (by decide +kernel)
private theorem p6199 : Nat.Prime 6199 := pockCert 6199 2 [(1033,1)] p1033 (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 := pockCert 6269 2 [(1567,1)] p1567 (by decide +kernel)
private theorem p6277 : Nat.Prime 6277 := pockCert 6277 2 [(523,1)] p523 (by decide +kernel)
private theorem p6379 : Nat.Prime 6379 := pockCert 6379 2 [(1063,1)] p1063 (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 := pockCert 6553 2 [(3,2), (13,1)] ⟨p3, p13⟩ (by decide +kernel)
private theorem p6703 : Nat.Prime 6703 := pockCert 6703 2 [(1117,1)] p1117 (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 := pockCert 6761 2 [(13,2)] p13 (by decide +kernel)
private theorem p6791 : Nat.Prime 6791 := pockCert 6791 2 [(97,1)] p97 (by decide +kernel)
private theorem p6829 : Nat.Prime 6829 := pockCert 6829 2 [(569,1)] p569 (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 := pockCert 6899 2 [(3449,1)] p3449 (by decide +kernel)
private theorem p6949 : Nat.Prime 6949 := pockCert 6949 2 [(193,1)] p193 (by decide +kernel)
private theorem p7013 : Nat.Prime 7013 := pockCert 7013 2 [(1753,1)] p1753 (by decide +kernel)
private theorem p7019 : Nat.Prime 7019 := pockCert 7019 2 [(11,2)] p11 (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 := pockCert 7121 2 [(89,1)] p89 (by decide +kernel)
private theorem p7333 : Nat.Prime 7333 := pockCert 7333 2 [(13,1), (47,1)] ⟨p13, p47⟩ (by decide +kernel)
private theorem p7417 : Nat.Prime 7417 := pockCert 7417 2 [(103,1)] p103 (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 := pockCert 7561 13 [(2,3), (3,3)] ⟨p2, p3⟩ (by decide +kernel)
private theorem p7699 : Nat.Prime 7699 := pockCert 7699 2 [(1283,1)] p1283 (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 := pockCert 7703 2 [(3851,1)] p3851 (by decide +kernel)
private theorem p7853 : Nat.Prime 7853 := pockCert 7853 2 [(151,1)] p151 (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 := pockCert 8039 2 [(4019,1)] p4019 (by decide +kernel)
private theorem p8111 : Nat.Prime 8111 := pockCert 8111 2 [(811,1)] p811 (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 := pockCert 8353 5 [(2,5), (29,1)] ⟨p2, p29⟩ (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 := pockCert 8513 5 [(2,6), (19,1)] ⟨p2, p19⟩ (by decide +kernel)
private theorem p8689 : Nat.Prime 8689 := pockCert 8689 2 [(181,1)] p181 (by decide +kernel)
private theorem p8831 : Nat.Prime 8831 := pockCert 8831 2 [(883,1)] p883 (by decide +kernel)
private theorem p8893 : Nat.Prime 8893 := pockCert 8893 2 [(13,1), (19,1)] ⟨p13, p19⟩ (by decide +kernel)
private theorem p9013 : Nat.Prime 9013 := pockCert 9013 2 [(751,1)] p751 (by decide +kernel)
private theorem p9181 : Nat.Prime 9181 := pockCert 9181 2 [(3,3), (17,1)] ⟨p3, p17⟩ (by decide +kernel)
private theorem p9227 : Nat.Prime 9227 := pockCert 9227 2 [(659,1)] p659 (by decide +kernel)
private theorem p9241 : Nat.Prime 9241 := pockCert 9241 13 [(2,3), (7,1), (11,1)] ⟨p2, p7, p11⟩ (by decide +kernel)
private theorem p9421 : Nat.Prime 9421 := pockCert 9421 2 [(157,1)] p157 (by decide +kernel)
private theorem p9433 : Nat.Prime 9433 := pockCert 9433 2 [(131,1)] p131 (by decide +kernel)
private theorem p9679 : Nat.Prime 9679 := pockCert 9679 2 [(1613,1)] p1613 (by decide +kernel)
private theorem p9791 : Nat.Prime 9791 := pockCert 9791 2 [(11,1), (89,1)] ⟨p11, p89⟩ (by decide +kernel)
private theorem p9923 : Nat.Prime 9923 := pockCert 9923 2 [(11,2)] p11 (by decide +kernel)
private theorem p10091 : Nat.Prime 10091 := pockCert 10091 2 [(1009,1)] p1009 (by decide +kernel)
private theorem p10139 : Nat.Prime 10139 := pockCert 10139 2 [(137,1)] p137 (by decide +kernel)
private theorem p10259 : Nat.Prime 10259 := pockCert 10259 2 [(223,1)] p223 (by decide +kernel)
private theorem p10273 : Nat.Prime 10273 := pockCert 10273 2 [(107,1)] p107 (by decide +kernel)
private theorem p10399 : Nat.Prime 10399 := pockCert 10399 2 [(1733,1)] p1733 (by decide +kernel)
private theorem p10459 : Nat.Prime 10459 := pockCert 10459 2 [(3,2), (83,1)] ⟨p3, p83⟩ (by decide +kernel)
private theorem p10487 : Nat.Prime 10487 := pockCert 10487 2 [(107,1)] p107 (by decide +kernel)
private theorem p10723 : Nat.Prime 10723 := pockCert 10723 2 [(1787,1)] p1787 (by decide +kernel)
private theorem p11047 : Nat.Prime 11047 := pockCert 11047 2 [(263,1)] p263 (by decide +kernel)
private theorem p11117 : Nat.Prime 11117 := pockCert 11117 2 [(397,1)] p397 (by decide +kernel)
private theorem p11279 : Nat.Prime 11279 := pockCert 11279 2 [(5639,1)] p5639 (by decide +kernel)
private theorem p11587 : Nat.Prime 11587 := pockCert 11587 2 [(1931,1)] p1931 (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 := pockCert 11897 2 [(1487,1)] p1487 (by decide +kernel)
private theorem p11959 : Nat.Prime 11959 := pockCert 11959 2 [(1993,1)] p1993 (by decide +kernel)
private theorem p11981 : Nat.Prime 11981 := pockCert 11981 2 [(599,1)] p599 (by decide +kernel)
private theorem p12149 : Nat.Prime 12149 := pockCert 12149 2 [(3037,1)] p3037 (by decide +kernel)
private theorem p12203 : Nat.Prime 12203 := pockCert 12203 2 [(6101,1)] p6101 (by decide +kernel)
private theorem p12269 : Nat.Prime 12269 := pockCert 12269 2 [(3067,1)] p3067 (by decide +kernel)
private theorem p12281 : Nat.Prime 12281 := pockCert 12281 2 [(307,1)] p307 (by decide +kernel)
private theorem p12457 : Nat.Prime 12457 := pockCert 12457 2 [(173,1)] p173 (by decide +kernel)
private theorem p12487 : Nat.Prime 12487 := pockCert 12487 2 [(2081,1)] p2081 (by decide +kernel)
private theorem p12539 : Nat.Prime 12539 := pockCert 12539 2 [(6269,1)] p6269 (by decide +kernel)
private theorem p12569 : Nat.Prime 12569 := pockCert 12569 2 [(1571,1)] p1571 (by decide +kernel)
private theorem p12823 : Nat.Prime 12823 := pockCert 12823 2 [(2137,1)] p2137 (by decide +kernel)
private theorem p13121 : Nat.Prime 13121 := pockCert 13121 3 [(2,6), (41,1)] ⟨p2, p41⟩ (by decide +kernel)
private theorem p13577 : Nat.Prime 13577 := pockCert 13577 2 [(1697,1)] p1697 (by decide +kernel)
private theorem p13687 : Nat.Prime 13687 := pockCert 13687 2 [(2281,1)] p2281 (by decide +kernel)
private theorem p13799 : Nat.Prime 13799 := pockCert 13799 2 [(6899,1)] p6899 (by decide +kernel)
private theorem p14057 : Nat.Prime 14057 := pockCert 14057 2 [(251,1)] p251 (by decide +kernel)
private theorem p14221 : Nat.Prime 14221 := pockCert 14221 2 [(3,2), (79,1)] ⟨p3, p79⟩ (by decide +kernel)
private theorem p14411 : Nat.Prime 14411 := pockCert 14411 2 [(131,1)] p131 (by decide +kernel)
private theorem p14537 : Nat.Prime 14537 := pockCert 14537 2 [(23,1), (79,1)] ⟨p23, p79⟩ (by decide +kernel)
private theorem p14551 : Nat.Prime 14551 := pockCert 14551 2 [(5,2), (97,1)] ⟨p5, p97⟩ (by decide +kernel)
private theorem p14639 : Nat.Prime 14639 := pockCert 14639 2 [(563,1)] p563 (by decide +kernel)
private theorem p15173 : Nat.Prime 15173 := pockCert 15173 2 [(3793,1)] p3793 (by decide +kernel)
private theorem p15227 : Nat.Prime 15227 := pockCert 15227 2 [(331,1)] p331 (by decide +kernel)
private theorem p15313 : Nat.Prime 15313 := pockCert 15313 5 [(2,4), (29,1)] ⟨p2, p29⟩ (by decide +kernel)
private theorem p15373 : Nat.Prime 15373 := pockCert 15373 2 [(3,2), (61,1)] ⟨p3, p61⟩ (by decide +kernel)
private theorem p15569 : Nat.Prime 15569 := pockCert 15569 2 [(139,1)] p139 (by decide +kernel)
private theorem p15583 : Nat.Prime 15583 := pockCert 15583 5 [(7,2), (53,1)] ⟨p7, p53⟩ (by decide +kernel)
private theorem p15629 : Nat.Prime 15629 := pockCert 15629 2 [(3907,1)] p3907 (by decide +kernel)
private theorem p15877 : Nat.Prime 15877 := pockCert 15877 3 [(3,4), (7,2)] ⟨p3, p7⟩ (by decide +kernel)
private theorem p16493 : Nat.Prime 16493 := pockCert 16493 2 [(19,1), (31,1)] ⟨p19, p31⟩ (by decide +kernel)
private theorem p16603 : Nat.Prime 16603 := pockCert 16603 2 [(2767,1)] p2767 (by decide +kernel)
private theorem p16661 : Nat.Prime 16661 := pockCert 16661 2 [(7,2), (17,1)] ⟨p7, p17⟩ (by decide +kernel)
private theorem p16823 : Nat.Prime 16823 := pockCert 16823 2 [(647,1)] p647 (by decide +kernel)
private theorem p16829 : Nat.Prime 16829 := pockCert 16829 2 [(601,1)] p601 (by decide +kernel)
private theorem p16927 : Nat.Prime 16927 := pockCert 16927 2 [(13,1), (31,1)] ⟨p13, p31⟩ (by decide +kernel)
private theorem p17117 : Nat.Prime 17117 := pockCert 17117 2 [(389,1)] p389 (by decide +kernel)
private theorem p17123 : Nat.Prime 17123 := pockCert 17123 2 [(1223,1)] p1223 (by decide +kernel)
private theorem p17137 : Nat.Prime 17137 := pockCert 17137 5 [(2,4), (17,1)] ⟨p2, p17⟩ (by decide +kernel)
private theorem p17189 : Nat.Prime 17189 := pockCert 17189 2 [(4297,1)] p4297 (by decide +kernel)
private theorem p17393 : Nat.Prime 17393 := pockCert 17393 2 [(1087,1)] p1087 (by decide +kernel)
private theorem p17729 : Nat.Prime 17729 := pockCert 17729 2 [(277,1)] p277 (by decide +kernel)
private theorem p17891 : Nat.Prime 17891 := pockCert 17891 2 [(1789,1)] p1789 (by decide +kernel)
private theorem p18047 : Nat.Prime 18047 := pockCert 18047 2 [(1289,1)] p1289 (by decide +kernel)
private theorem p18413 : Nat.Prime 18413 := pockCert 18413 2 [(4603,1)] p4603 (by decide +kernel)
private theorem p18457 : Nat.Prime 18457 := pockCert 18457 2 [(769,1)] p769 (by decide +kernel)
private theorem p18523 : Nat.Prime 18523 := pockCert 18523 2 [(7,3)] p7 (by decide +kernel)
private theorem p18749 : Nat.Prime 18749 := pockCert 18749 2 [(43,1), (109,1)] ⟨p43, p109⟩ (by decide +kernel)
private theorem p18757 : Nat.Prime 18757 := pockCert 18757 2 [(521,1)] p521 (by decide +kernel)
private theorem p18911 : Nat.Prime 18911 := pockCert 18911 2 [(31,1), (61,1)] ⟨p31, p61⟩ (by decide +kernel)
private theorem p18979 : Nat.Prime 18979 := pockCert 18979 2 [(3163,1)] p3163 (by decide +kernel)
private theorem p19009 : Nat.Prime 19009 := pockCert 19009 23 [(2,6), (3,3)] ⟨p2, p3⟩ (by decide +kernel)
private theorem p19139 : Nat.Prime 19139 := pockCert 19139 2 [(1367,1)] p1367 (by decide +kernel)
private theorem p19583 : Nat.Prime 19583 := pockCert 19583 2 [(9791,1)] p9791 (by decide +kernel)
private theorem p19603 : Nat.Prime 19603 := pockCert 19603 2 [(3,4), (11,2)] ⟨p3, p11⟩ (by decide +kernel)
private theorem p20143 : Nat.Prime 20143 := pockCert 20143 2 [(373,1)] p373 (by decide +kernel)
private theorem p20857 : Nat.Prime 20857 := pockCert 20857 3 [(11,1), (79,1)] ⟨p11, p79⟩ (by decide +kernel)
private theorem p20903 : Nat.Prime 20903 := pockCert 20903 2 [(1493,1)] p1493 (by decide +kernel)
private theorem p21407 : Nat.Prime 21407 := pockCert 21407 2 [(11,1), (139,1)] ⟨p11, p139⟩ (by decide +kernel)
private theorem p21491 : Nat.Prime 21491 := pockCert 21491 2 [(307,1)] p307 (by decide +kernel)
private theorem p21617 : Nat.Prime 21617 := pockCert 21617 2 [(193,1)] p193 (by decide +kernel)
private theorem p21863 : Nat.Prime 21863 := pockCert 21863 2 [(643,1)] p643 (by decide +kernel)
private theorem p22259 : Nat.Prime 22259 := pockCert 22259 2 [(359,1)] p359 (by decide +kernel)
private theorem p22469 : Nat.Prime 22469 := pockCert 22469 2 [(41,1), (137,1)] ⟨p41, p137⟩ (by decide +kernel)
private theorem p22817 : Nat.Prime 22817 := pockCert 22817 3 [(2,5), (31,1)] ⟨p2, p31⟩ (by decide +kernel)
private theorem p22963 : Nat.Prime 22963 := pockCert 22963 2 [(43,1), (89,1)] ⟨p43, p89⟩ (by decide +kernel)
private theorem p23581 : Nat.Prime 23581 := pockCert 23581 3 [(3,2), (131,1)] ⟨p3, p131⟩ (by decide +kernel)
private theorem p23633 : Nat.Prime 23633 := pockCert 23633 2 [(211,1)] p211 (by decide +kernel)
private theorem p24371 : Nat.Prime 24371 := pockCert 24371 2 [(2437,1)] p2437 (by decide +kernel)
private theorem p24407 : Nat.Prime 24407 := pockCert 24407 2 [(12203,1)] p12203 (by decide +kernel)
private theorem p24781 : Nat.Prime 24781 := pockCert 24781 2 [(7,1), (59,1)] ⟨p7, p59⟩ (by decide +kernel)
private theorem p24907 : Nat.Prime 24907 := pockCert 24907 2 [(593,1)] p593 (by decide +kernel)
private theorem p24967 : Nat.Prime 24967 := pockCert 24967 2 [(19,1), (73,1)] ⟨p19, p73⟩ (by decide +kernel)
private theorem p25849 : Nat.Prime 25849 := pockCert 25849 2 [(359,1)] p359 (by decide +kernel)
private theorem p25873 : Nat.Prime 25873 := pockCert 25873 10 [(2,4), (7,2)] ⟨p2, p7⟩ (by decide +kernel)
private theorem p26017 : Nat.Prime 26017 := pockCert 26017 2 [(271,1)] p271 (by decide +kernel)
private theorem p26263 : Nat.Prime 26263 := pockCert 26263 2 [(1459,1)] p1459 (by decide +kernel)
private theorem p26431 : Nat.Prime 26431 := pockCert 26431 2 [(881,1)] p881 (by decide +kernel)
private theorem p26669 : Nat.Prime 26669 := pockCert 26669 2 [(59,1), (113,1)] ⟨p59, p113⟩ (by decide +kernel)
private theorem p26711 : Nat.Prime 26711 := pockCert 26711 2 [(2671,1)] p2671 (by decide +kernel)
private theorem p27059 : Nat.Prime 27059 := pockCert 27059 2 [(83,1), (163,1)] ⟨p83, p163⟩ (by decide +kernel)
private theorem p27427 : Nat.Prime 27427 := pockCert 27427 2 [(653,1)] p653 (by decide +kernel)
private theorem p27551 : Nat.Prime 27551 := pockCert 27551 5 [(5,2), (29,1)] ⟨p5, p29⟩ (by decide +kernel)
private theorem p27997 : Nat.Prime 27997 := pockCert 27997 2 [(2333,1)] p2333 (by decide +kernel)
private theorem p28027 : Nat.Prime 28027 := pockCert 28027 2 [(173,1)] p173 (by decide +kernel)
private theorem p28031 : Nat.Prime 28031 := pockCert 28031 2 [(2803,1)] p2803 (by decide +kernel)
private theorem p28097 : Nat.Prime 28097 := pockCert 28097 2 [(439,1)] p439 (by decide +kernel)
private theorem p28211 : Nat.Prime 28211 := pockCert 28211 2 [(13,1), (31,1)] ⟨p13, p31⟩ (by decide +kernel)
private theorem p28309 : Nat.Prime 28309 := pockCert 28309 2 [(337,1)] p337 (by decide +kernel)
private theorem p28771 : Nat.Prime 28771 := pockCert 28771 2 [(7,1), (137,1)] ⟨p7, p137⟩ (by decide +kernel)
private theorem p29201 : Nat.Prime 29201 := pockCert 29201 2 [(5,2), (73,1)] ⟨p5, p73⟩ (by decide +kernel)
private theorem p30773 : Nat.Prime 30773 := pockCert 30773 3 [(7,2), (157,1)] ⟨p7, p157⟩ (by decide +kernel)
private theorem p30839 : Nat.Prime 30839 := pockCert 30839 2 [(907,1)] p907 (by decide +kernel)
private theorem p31321 : Nat.Prime 31321 := pockCert 31321 2 [(3,3), (29,1)] ⟨p3, p29⟩ (by decide +kernel)
private theorem p31723 : Nat.Prime 31723 := pockCert 31723 2 [(311,1)] p311 (by decide +kernel)
private theorem p31817 : Nat.Prime 31817 := pockCert 31817 3 [(41,1), (97,1)] ⟨p41, p97⟩ (by decide +kernel)
private theorem p31963 : Nat.Prime 31963 := pockCert 31963 2 [(761,1)] p761 (by decide +kernel)
private theorem p32051 : Nat.Prime 32051 := pockCert 32051 2 [(641,1)] p641 (by decide +kernel)
private theorem p32323 : Nat.Prime 32323 := pockCert 32323 2 [(5387,1)] p5387 (by decide +kernel)
private theorem p32987 : Nat.Prime 32987 := pockCert 32987 2 [(16493,1)] p16493 (by decide +kernel)
private theorem p32999 : Nat.Prime 32999 := pockCert 32999 2 [(2357,1)] p2357 (by decide +kernel)
private theorem p33223 : Nat.Prime 33223 := pockCert 33223 2 [(7,2), (113,1)] ⟨p7, p113⟩ (by decide +kernel)
private theorem p33461 : Nat.Prime 33461 := pockCert 33461 2 [(239,1)] p239 (by decide +kernel)
private theorem p33617 : Nat.Prime 33617 := pockCert 33617 2 [(191,1)] p191 (by decide +kernel)
private theorem p33889 : Nat.Prime 33889 := pockCert 33889 2 [(353,1)] p353 (by decide +kernel)
private theorem p33893 : Nat.Prime 33893 := pockCert 33893 2 [(229,1)] p229 (by decide +kernel)
private theorem p34127 : Nat.Prime 34127 := pockCert 34127 2 [(113,1), (151,1)] ⟨p113, p151⟩ (by decide +kernel)
private theorem p34217 : Nat.Prime 34217 := pockCert 34217 2 [(13,1), (47,1)] ⟨p13, p47⟩ (by decide +kernel)
private theorem p34501 : Nat.Prime 34501 := pockCert 34501 2 [(5,3), (23,1)] ⟨p5, p23⟩ (by decide +kernel)
private theorem p34519 : Nat.Prime 34519 := pockCert 34519 2 [(523,1)] p523 (by decide +kernel)
private theorem p34847 : Nat.Prime 34847 := pockCert 34847 2 [(19,1), (131,1)] ⟨p19, p131⟩ (by decide +kernel)
private theorem p35023 : Nat.Prime 35023 := pockCert 35023 2 [(449,1)] p449 (by decide +kernel)
private theorem p35401 : Nat.Prime 35401 := pockCert 35401 2 [(5,2), (59,1)] ⟨p5, p59⟩ (by decide +kernel)
private theorem p35753 : Nat.Prime 35753 := pockCert 35753 2 [(41,1), (109,1)] ⟨p41, p109⟩ (by decide +kernel)
private theorem p35897 : Nat.Prime 35897 := pockCert 35897 2 [(641,1)] p641 (by decide +kernel)
private theorem p36709 : Nat.Prime 36709 := pockCert 36709 2 [(19,1), (23,1)] ⟨p19, p23⟩ (by decide +kernel)
private theorem p37087 : Nat.Prime 37087 := pockCert 37087 2 [(883,1)] p883 (by decide +kernel)
private theorem p37993 : Nat.Prime 37993 := pockCert 37993 2 [(1583,1)] p1583 (by decide +kernel)
private theorem p38149 : Nat.Prime 38149 := pockCert 38149 2 [(17,2)] p17 (by decide +kernel)
private theorem p38669 : Nat.Prime 38669 := pockCert 38669 2 [(1381,1)] p1381 (by decide +kernel)
private theorem p38677 : Nat.Prime 38677 := pockCert 38677 2 [(293,1)] p293 (by decide +kernel)
private theorem p39623 : Nat.Prime 39623 := pockCert 39623 2 [(1801,1)] p1801 (by decide +kernel)
private theorem p39953 : Nat.Prime 39953 := pockCert 39953 2 [(227,1)] p227 (by decide +kernel)
private theorem p40231 : Nat.Prime 40231 := pockCert 40231 2 [(3,3), (149,1)] ⟨p3, p149⟩ (by decide +kernel)
private theorem p41243 : Nat.Prime 41243 := pockCert 41243 2 [(1213,1)] p1213 (by decide +kernel)
private theorem p41389 : Nat.Prime 41389 := pockCert 41389 2 [(3449,1)] p3449 (by decide +kernel)
private theorem p41641 : Nat.Prime 41641 := pockCert 41641 2 [(347,1)] p347 (by decide +kernel)
private theorem p42853 : Nat.Prime 42853 := pockCert 42853 2 [(3571,1)] p3571 (by decide +kernel)
private theorem p43313 : Nat.Prime 43313 := pockCert 43313 2 [(2707,1)] p2707 (by decide +kernel)
private theorem p43399 : Nat.Prime 43399 := pockCert 43399 2 [(2411,1)] p2411 (by decide +kernel)
private theorem p43753 : Nat.Prime 43753 := pockCert 43753 2 [(1823,1)] p1823 (by decide +kernel)
private theorem p44123 : Nat.Prime 44123 := pockCert 44123 2 [(1697,1)] p1697 (by decide +kernel)
private theorem p44519 : Nat.Prime 44519 := pockCert 44519 2 [(22259,1)] p22259 (by decide +kernel)
private theorem p44657 : Nat.Prime 44657 := pockCert 44657 2 [(2791,1)] p2791 (by decide +kernel)
private theorem p45343 : Nat.Prime 45343 := pockCert 45343 2 [(229,1)] p229 (by decide +kernel)
private theorem p46633 : Nat.Prime 46633 := pockCert 46633 2 [(29,1), (67,1)] ⟨p29, p67⟩ (by decide +kernel)
private theorem p46933 : Nat.Prime 46933 := pockCert 46933 2 [(3911,1)] p3911 (by decide +kernel)
private theorem p47933 : Nat.Prime 47933 := pockCert 47933 2 [(521,1)] p521 (by decide +kernel)
private theorem p48073 : Nat.Prime 48073 := pockCert 48073 2 [(2003,1)] p2003 (by decide +kernel)
private theorem p48157 : Nat.Prime 48157 := pockCert 48157 2 [(4013,1)] p4013 (by decide +kernel)
private theorem p49331 : Nat.Prime 49331 := pockCert 49331 2 [(4933,1)] p4933 (by decide +kernel)
private theorem p49787 : Nat.Prime 49787 := pockCert 49787 2 [(31,1), (73,1)] ⟨p31, p73⟩ (by decide +kernel)
private theorem p49939 : Nat.Prime 49939 := pockCert 49939 2 [(29,1), (41,1)] ⟨p29, p41⟩ (by decide +kernel)
private theorem p50311 : Nat.Prime 50311 := pockCert 50311 2 [(13,1), (43,1)] ⟨p13, p43⟩ (by decide +kernel)
private theorem p50857 : Nat.Prime 50857 := pockCert 50857 2 [(13,1), (163,1)] ⟨p13, p163⟩ (by decide +kernel)
private theorem p51679 : Nat.Prime 51679 := pockCert 51679 2 [(3,4), (29,1)] ⟨p3, p29⟩ (by decide +kernel)
private theorem p52121 : Nat.Prime 52121 := pockCert 52121 2 [(1303,1)] p1303 (by decide +kernel)
private theorem p52433 : Nat.Prime 52433 := pockCert 52433 2 [(29,1), (113,1)] ⟨p29, p113⟩ (by decide +kernel)
private theorem p53047 : Nat.Prime 53047 := pockCert 53047 2 [(421,1)] p421 (by decide +kernel)
private theorem p53551 : Nat.Prime 53551 := pockCert 53551 2 [(5,2), (17,1)] ⟨p5, p17⟩ (by decide +kernel)
private theorem p53923 : Nat.Prime 53923 := pockCert 53923 2 [(19,1), (43,1)] ⟨p19, p43⟩ (by decide +kernel)
private theorem p54101 : Nat.Prime 54101 := pockCert 54101 2 [(541,1)] p541 (by decide +kernel)
private theorem p54539 : Nat.Prime 54539 := pockCert 54539 2 [(37,1), (67,1)] ⟨p37, p67⟩ (by decide +kernel)
private theorem p55721 : Nat.Prime 55721 := pockCert 55721 3 [(2,3), (199,1)] ⟨p2, p199⟩ (by decide +kernel)
private theorem p55897 : Nat.Prime 55897 := pockCert 55897 2 [(17,1), (137,1)] ⟨p17, p137⟩ (by decide +kernel)
private theorem p56473 : Nat.Prime 56473 := pockCert 56473 2 [(13,1), (181,1)] ⟨p13, p181⟩ (by decide +kernel)
private theorem p58369 : Nat.Prime 58369 := pockCert 58369 7 [(2,10)] p2 (by decide +kernel)
private theorem p59473 : Nat.Prime 59473 := pockCert 59473 5 [(2,4), (59,1)] ⟨p2, p59⟩ (by decide +kernel)
private theorem p60217 : Nat.Prime 60217 := pockCert 60217 3 [(13,1), (193,1)] ⟨p13, p193⟩ (by decide +kernel)
private theorem p60737 : Nat.Prime 60737 := pockCert 60737 3 [(2,6), (73,1)] ⟨p2, p73⟩ (by decide +kernel)
private theorem p61253 : Nat.Prime 61253 := pockCert 61253 2 [(15313,1)] p15313 (by decide +kernel)
private theorem p62099 : Nat.Prime 62099 := pockCert 62099 2 [(509,1)] p509 (by decide +kernel)
private theorem p62119 : Nat.Prime 62119 := pockCert 62119 2 [(17,1), (29,1)] ⟨p17, p29⟩ (by decide +kernel)
private theorem p62189 : Nat.Prime 62189 := pockCert 62189 2 [(2221,1)] p2221 (by decide +kernel)
private theorem p62201 : Nat.Prime 62201 := pockCert 62201 2 [(311,1)] p311 (by decide +kernel)
private theorem p62927 : Nat.Prime 62927 := pockCert 62927 2 [(431,1)] p431 (by decide +kernel)
private theorem p63127 : Nat.Prime 63127 := pockCert 63127 3 [(3,3), (167,1)] ⟨p3, p167⟩ (by decide +kernel)
private theorem p64109 : Nat.Prime 64109 := pockCert 64109 2 [(31,1), (47,1)] ⟨p31, p47⟩ (by decide +kernel)
private theorem p64301 : Nat.Prime 64301 := pockCert 64301 2 [(643,1)] p643 (by decide +kernel)
private theorem p64403 : Nat.Prime 64403 := pockCert 64403 2 [(2477,1)] p2477 (by decide +kernel)
private theorem p65497 : Nat.Prime 65497 := pockCert 65497 2 [(2729,1)] p2729 (by decide +kernel)
private theorem p65599 : Nat.Prime 65599 := pockCert 65599 2 [(29,2)] p29 (by decide +kernel)
private theorem p66883 : Nat.Prime 66883 := pockCert 66883 2 [(71,1), (157,1)] ⟨p71, p157⟩ (by decide +kernel)
private theorem p68227 : Nat.Prime 68227 := pockCert 68227 2 [(83,1), (137,1)] ⟨p83, p137⟩ (by decide +kernel)
private theorem p70921 : Nat.Prime 70921 := pockCert 70921 3 [(3,2), (197,1)] ⟨p3, p197⟩ (by decide +kernel)
private theorem p71257 : Nat.Prime 71257 := pockCert 71257 2 [(2969,1)] p2969 (by decide +kernel)
private theorem p71963 : Nat.Prime 71963 := pockCert 71963 2 [(3271,1)] p3271 (by decide +kernel)
private theorem p72101 : Nat.Prime 72101 := pockCert 72101 2 [(5,2), (103,1)] ⟨p5, p103⟩ (by decide +kernel)
private theorem p72269 : Nat.Prime 72269 := pockCert 72269 3 [(29,1), (89,1)] ⟨p29, p89⟩ (by decide +kernel)
private theorem p72577 : Nat.Prime 72577 := pockCert 72577 5 [(2,7), (3,4)] ⟨p2, p3⟩ (by decide +kernel)
private theorem p79399 : Nat.Prime 79399 := pockCert 79399 2 [(401,1)] p401 (by decide +kernel)
private theorem p79907 : Nat.Prime 79907 := pockCert 79907 2 [(39953,1)] p39953 (by decide +kernel)
private theorem p82837 : Nat.Prime 82837 := pockCert 82837 2 [(3,3), (59,1)] ⟨p3, p59⟩ (by decide +kernel)
private theorem p83231 : Nat.Prime 83231 := pockCert 83231 2 [(29,1), (41,1)] ⟨p29, p41⟩ (by decide +kernel)
private theorem p83401 : Nat.Prime 83401 := pockCert 83401 3 [(5,2), (139,1)] ⟨p5, p139⟩ (by decide +kernel)
private theorem p84211 : Nat.Prime 84211 := pockCert 84211 2 [(401,1)] p401 (by decide +kernel)
private theorem p85199 : Nat.Prime 85199 := pockCert 85199 2 [(1039,1)] p1039 (by decide +kernel)
private theorem p85369 : Nat.Prime 85369 := pockCert 85369 2 [(3557,1)] p3557 (by decide +kernel)
private theorem p86461 : Nat.Prime 86461 := pockCert 86461 2 [(11,1), (131,1)] ⟨p11, p131⟩ (by decide +kernel)
private theorem p86861 : Nat.Prime 86861 := pockCert 86861 2 [(43,1), (101,1)] ⟨p43, p101⟩ (by decide +kernel)
private theorem p90697 : Nat.Prime 90697 := pockCert 90697 2 [(3779,1)] p3779 (by decide +kernel)
private theorem p94063 : Nat.Prime 94063 := pockCert 94063 2 [(61,1), (257,1)] ⟨p61, p257⟩ (by decide +kernel)
private theorem p94847 : Nat.Prime 94847 := pockCert 94847 2 [(1009,1)] p1009 (by decide +kernel)
private theorem p95177 : Nat.Prime 95177 := pockCert 95177 2 [(11897,1)] p11897 (by decide +kernel)
private theorem p96469 : Nat.Prime 96469 := pockCert 96469 2 [(8039,1)] p8039 (by decide +kernel)
private theorem p96703 : Nat.Prime 96703 := pockCert 96703 2 [(71,1), (227,1)] ⟨p71, p227⟩ (by decide +kernel)
private theorem p98419 : Nat.Prime 98419 := pockCert 98419 2 [(349,1)] p349 (by decide +kernel)
private theorem p98807 : Nat.Prime 98807 := pockCert 98807 2 [(389,1)] p389 (by decide +kernel)
private theorem p100213 : Nat.Prime 100213 := pockCert 100213 2 [(1193,1)] p1193 (by decide +kernel)
private theorem p102023 : Nat.Prime 102023 := pockCert 102023 2 [(1759,1)] p1759 (by decide +kernel)
private theorem p104677 : Nat.Prime 104677 := pockCert 104677 2 [(13,1), (61,1)] ⟨p13, p61⟩ (by decide +kernel)
private theorem p105517 : Nat.Prime 105517 := pockCert 105517 2 [(977,1)] p977 (by decide +kernel)
private theorem p106033 : Nat.Prime 106033 := pockCert 106033 2 [(47,2)] p47 (by decide +kernel)
private theorem p106531 : Nat.Prime 106531 := pockCert 106531 2 [(53,1), (67,1)] ⟨p53, p67⟩ (by decide +kernel)
private theorem p107347 : Nat.Prime 107347 := pockCert 107347 2 [(17891,1)] p17891 (by decide +kernel)
private theorem p107581 : Nat.Prime 107581 := pockCert 107581 2 [(11,1), (163,1)] ⟨p11, p163⟩ (by decide +kernel)
private theorem p107843 : Nat.Prime 107843 := pockCert 107843 2 [(7703,1)] p7703 (by decide +kernel)
private theorem p108379 : Nat.Prime 108379 := pockCert 108379 2 [(3,5), (223,1)] ⟨p3, p223⟩ (by decide +kernel)
private theorem p112951 : Nat.Prime 112951 := pockCert 112951 2 [(5,2), (251,1)] ⟨p5, p251⟩ (by decide +kernel)
private theorem p116741 : Nat.Prime 116741 := pockCert 116741 2 [(449,1)] p449 (by decide +kernel)
private theorem p118171 : Nat.Prime 118171 := pockCert 118171 2 [(13,1), (101,1)] ⟨p13, p101⟩ (by decide +kernel)
private theorem p119299 : Nat.Prime 119299 := pockCert 119299 2 [(59,1), (337,1)] ⟨p59, p337⟩ (by decide +kernel)
private theorem p120871 : Nat.Prime 120871 := pockCert 120871 2 [(17,1), (79,1)] ⟨p17, p79⟩ (by decide +kernel)
private theorem p120997 : Nat.Prime 120997 := pockCert 120997 2 [(3361,1)] p3361 (by decide +kernel)
private theorem p124301 : Nat.Prime 124301 := pockCert 124301 2 [(5,2), (113,1)] ⟨p5, p113⟩ (by decide +kernel)
private theorem p125929 : Nat.Prime 125929 := pockCert 125929 2 [(3,3), (53,1)] ⟨p3, p53⟩ (by decide +kernel)
private theorem p127051 : Nat.Prime 127051 := pockCert 127051 2 [(5,2), (11,2)] ⟨p5, p11⟩ (by decide +kernel)
private theorem p132469 : Nat.Prime 132469 := pockCert 132469 2 [(19,1), (83,1)] ⟨p19, p83⟩ (by decide +kernel)
private theorem p132893 : Nat.Prime 132893 := pockCert 132893 2 [(33223,1)] p33223 (by decide +kernel)
private theorem p137957 : Nat.Prime 137957 := pockCert 137957 2 [(379,1)] p379 (by decide +kernel)
private theorem p138113 : Nat.Prime 138113 := pockCert 138113 5 [(2,7), (83,1)] ⟨p2, p83⟩ (by decide +kernel)
private theorem p140897 : Nat.Prime 140897 := pockCert 140897 3 [(2,5), (37,1)] ⟨p2, p37⟩ (by decide +kernel)
private theorem p141307 : Nat.Prime 141307 := pockCert 141307 2 [(2141,1)] p2141 (by decide +kernel)
private theorem p141811 : Nat.Prime 141811 := pockCert 141811 2 [(29,1), (163,1)] ⟨p29, p163⟩ (by decide +kernel)
private theorem p141833 : Nat.Prime 141833 := pockCert 141833 2 [(17729,1)] p17729 (by decide +kernel)
private theorem p147029 : Nat.Prime 147029 := pockCert 147029 2 [(59,1), (89,1)] ⟨p59, p89⟩ (by decide +kernel)
private theorem p147859 : Nat.Prime 147859 := pockCert 147859 2 [(1297,1)] p1297 (by decide +kernel)
private theorem p148387 : Nat.Prime 148387 := pockCert 148387 2 [(3533,1)] p3533 (by decide +kernel)
private theorem p150001 : Nat.Prime 150001 := pockCert 150001 5 [(5,5)] p5 (by decide +kernel)
private theorem p152833 : Nat.Prime 152833 := pockCert 152833 5 [(2,8), (199,1)] ⟨p2, p199⟩ (by decide +kernel)
private theorem p153113 : Nat.Prime 153113 := pockCert 153113 2 [(19139,1)] p19139 (by decide +kernel)
private theorem p153353 : Nat.Prime 153353 := pockCert 153353 2 [(661,1)] p661 (by decide +kernel)
private theorem p154543 : Nat.Prime 154543 := pockCert 154543 2 [(599,1)] p599 (by decide +kernel)
private theorem p155453 : Nat.Prime 155453 := pockCert 155453 2 [(3533,1)] p3533 (by decide +kernel)
private theorem p156619 : Nat.Prime 156619 := pockCert 156619 3 [(11,1), (113,1)] ⟨p11, p113⟩ (by decide +kernel)
private theorem p157141 : Nat.Prime 157141 := pockCert 157141 2 [(3,4), (97,1)] ⟨p3, p97⟩ (by decide +kernel)
private theorem p160141 : Nat.Prime 160141 := pockCert 160141 2 [(17,1), (157,1)] ⟨p17, p157⟩ (by decide +kernel)
private theorem p161503 : Nat.Prime 161503 := pockCert 161503 2 [(2447,1)] p2447 (by decide +kernel)
private theorem p161783 : Nat.Prime 161783 := pockCert 161783 2 [(3517,1)] p3517 (by decide +kernel)
private theorem p161869 : Nat.Prime 161869 := pockCert 161869 2 [(41,1), (47,1)] ⟨p41, p47⟩ (by decide +kernel)
private theorem p162947 : Nat.Prime 162947 := pockCert 162947 2 [(103,1), (113,1)] ⟨p103, p113⟩ (by decide +kernel)
private theorem p163109 : Nat.Prime 163109 := pockCert 163109 2 [(11,2), (337,1)] ⟨p11, p337⟩ (by decide +kernel)
private theorem p170603 : Nat.Prime 170603 := pockCert 170603 2 [(433,1)] p433 (by decide +kernel)
private theorem p175601 : Nat.Prime 175601 := pockCert 175601 2 [(439,1)] p439 (by decide +kernel)
private theorem p180289 : Nat.Prime 180289 := pockCert 180289 11 [(2,6), (313,1)] ⟨p2, p313⟩ (by decide +kernel)
private theorem p180371 : Nat.Prime 180371 := pockCert 180371 2 [(1061,1)] p1061 (by decide +kernel)
private theorem p180379 : Nat.Prime 180379 := pockCert 180379 2 [(911,1)] p911 (by decide +kernel)
private theorem p181303 : Nat.Prime 181303 := pockCert 181303 2 [(41,1), (67,1)] ⟨p41, p67⟩ (by decide +kernel)
private theorem p181361 : Nat.Prime 181361 := pockCert 181361 2 [(2267,1)] p2267 (by decide +kernel)
private theorem p181721 : Nat.Prime 181721 := pockCert 181721 2 [(11,1), (59,1)] ⟨p11, p59⟩ (by decide +kernel)
private theorem p182339 : Nat.Prime 182339 := pockCert 182339 2 [(7013,1)] p7013 (by decide +kernel)
private theorem p182537 : Nat.Prime 182537 := pockCert 182537 2 [(22817,1)] p22817 (by decide +kernel)
private theorem p187987 : Nat.Prime 187987 := pockCert 187987 2 [(19,1), (97,1)] ⟨p19, p97⟩ (by decide +kernel)
private theorem p191173 : Nat.Prime 191173 := pockCert 191173 2 [(89,1), (179,1)] ⟨p89, p179⟩ (by decide +kernel)
private theorem p192373 : Nat.Prime 192373 := pockCert 192373 2 [(23,1), (41,1)] ⟨p23, p41⟩ (by decide +kernel)
private theorem p193771 : Nat.Prime 193771 := pockCert 193771 2 [(2153,1)] p2153 (by decide +kernel)
private theorem p193943 : Nat.Prime 193943 := pockCert 193943 2 [(1979,1)] p1979 (by decide +kernel)
private theorem p195709 : Nat.Prime 195709 := pockCert 195709 2 [(47,1), (347,1)] ⟨p47, p347⟩ (by decide +kernel)
private theorem p196799 : Nat.Prime 196799 := pockCert 196799 2 [(14057,1)] p14057 (by decide +kernel)
private theorem p197507 : Nat.Prime 197507 := pockCert 197507 2 [(37,1), (157,1)] ⟨p37, p157⟩ (by decide +kernel)
private theorem p201769 : Nat.Prime 201769 := pockCert 201769 2 [(1201,1)] p1201 (by decide +kernel)
private theorem p210731 : Nat.Prime 210731 := pockCert 210731 2 [(1621,1)] p1621 (by decide +kernel)
private theorem p211493 : Nat.Prime 211493 := pockCert 211493 2 [(1429,1)] p1429 (by decide +kernel)
private theorem p212801 : Nat.Prime 212801 := pockCert 212801 3 [(2,6), (5,2)] ⟨p2, p5⟩ (by decide +kernel)
private theorem p215939 : Nat.Prime 215939 := pockCert 215939 2 [(1069,1)] p1069 (by decide +kernel)
private theorem p218437 : Nat.Prime 218437 := pockCert 218437 2 [(109,1), (167,1)] ⟨p109, p167⟩ (by decide +kernel)
private theorem p220579 : Nat.Prime 220579 := pockCert 220579 2 [(97,1), (379,1)] ⟨p97, p379⟩ (by decide +kernel)
private theorem p220807 : Nat.Prime 220807 := pockCert 220807 2 [(3,4), (47,1)] ⟨p3, p47⟩ (by decide +kernel)
private theorem p220861 : Nat.Prime 220861 := pockCert 220861 5 [(3,3), (409,1)] ⟨p3, p409⟩ (by decide +kernel)
private theorem p222023 : Nat.Prime 222023 := pockCert 222023 2 [(3581,1)] p3581 (by decide +kernel)
private theorem p224743 : Nat.Prime 224743 := pockCert 224743 2 [(5351,1)] p5351 (by decide +kernel)
private theorem p225457 : Nat.Prime 225457 := pockCert 225457 5 [(2,4), (61,1)] ⟨p2, p61⟩ (by decide +kernel)
private theorem p229027 : Nat.Prime 229027 := pockCert 229027 2 [(7,2), (41,1)] ⟨p7, p41⟩ (by decide +kernel)
private theorem p232741 : Nat.Prime 232741 := pockCert 232741 2 [(3,3), (431,1)] ⟨p3, p431⟩ (by decide +kernel)
private theorem p233477 : Nat.Prime 233477 := pockCert 233477 2 [(58369,1)] p58369 (by decide +kernel)
private theorem p237073 : Nat.Prime 237073 := pockCert 237073 5 [(2,4), (449,1)] ⟨p2, p449⟩ (by decide +kernel)
private theorem p251393 : Nat.Prime 251393 := pockCert 251393 3 [(2,9)] p2 (by decide +kernel)
private theorem p262387 : Nat.Prime 262387 := pockCert 262387 2 [(43,1), (113,1)] ⟨p43, p113⟩ (by decide +kernel)
private theorem p264007 : Nat.Prime 264007 := pockCert 264007 2 [(4889,1)] p4889 (by decide +kernel)
private theorem p265511 : Nat.Prime 265511 := pockCert 265511 2 [(3793,1)] p3793 (by decide +kernel)
private theorem p266863 : Nat.Prime 266863 := pockCert 266863 2 [(563,1)] p563 (by decide +kernel)
private theorem p275393 : Nat.Prime 275393 := pockCert 275393 3 [(2,6), (331,1)] ⟨p2, p331⟩ (by decide +kernel)
private theorem p277309 : Nat.Prime 277309 := pockCert 277309 2 [(7703,1)] p7703 (by decide +kernel)
private theorem p277373 : Nat.Prime 277373 := pockCert 277373 2 [(4079,1)] p4079 (by decide +kernel)
private theorem p280979 : Nat.Prime 280979 := pockCert 280979 2 [(3797,1)] p3797 (by decide +kernel)
private theorem p282973 : Nat.Prime 282973 := pockCert 282973 2 [(23581,1)] p23581 (by decide +kernel)
private theorem p282991 : Nat.Prime 282991 := pockCert 282991 2 [(9433,1)] p9433 (by decide +kernel)
private theorem p284003 : Nat.Prime 284003 := pockCert 284003 2 [(8353,1)] p8353 (by decide +kernel)
private theorem p284117 : Nat.Prime 284117 := pockCert 284117 2 [(73,1), (139,1)] ⟨p73, p139⟩ (by decide +kernel)
private theorem p284483 : Nat.Prime 284483 := pockCert 284483 2 [(67,1), (193,1)] ⟨p67, p193⟩ (by decide +kernel)
private theorem p294799 : Nat.Prime 294799 := pockCert 294799 2 [(7019,1)] p7019 (by decide +kernel)
private theorem p299681 : Nat.Prime 299681 := pockCert 299681 2 [(1873,1)] p1873 (by decide +kernel)
private theorem p300043 : Nat.Prime 300043 := pockCert 300043 2 [(79,1), (211,1)] ⟨p79, p211⟩ (by decide +kernel)
private theorem p306139 : Nat.Prime 306139 := pockCert 306139 2 [(37,1), (197,1)] ⟨p37, p197⟩ (by decide +kernel)
private theorem p309121 : Nat.Prime 309121 := pockCert 309121 11 [(2,7), (23,1)] ⟨p2, p23⟩ (by decide +kernel)
private theorem p309857 : Nat.Prime 309857 := pockCert 309857 3 [(2,5), (421,1)] ⟨p2, p421⟩ (by decide +kernel)
private theorem p314117 : Nat.Prime 314117 := pockCert 314117 2 [(11,3)] p11 (by decide +kernel)
private theorem p314599 : Nat.Prime 314599 := pockCert 314599 2 [(52433,1)] p52433 (by decide +kernel)
private theorem p317353 : Nat.Prime 317353 := pockCert 317353 2 [(1889,1)] p1889 (by decide +kernel)
private theorem p323471 : Nat.Prime 323471 := pockCert 323471 2 [(4621,1)] p4621 (by decide +kernel)
private theorem p325697 : Nat.Prime 325697 := pockCert 325697 2 [(727,1)] p727 (by decide +kernel)
private theorem p326737 : Nat.Prime 326737 := pockCert 326737 2 [(2269,1)] p2269 (by decide +kernel)
private theorem p329281 : Nat.Prime 329281 := pockCert 329281 22 [(2,6), (7,3)] ⟨p2, p7⟩ (by decide +kernel)
private theorem p331349 : Nat.Prime 331349 := pockCert 331349 2 [(82837,1)] p82837 (by decide +kernel)
private theorem p331391 : Nat.Prime 331391 := pockCert 331391 2 [(1069,1)] p1069 (by decide +kernel)
private theorem p333023 : Nat.Prime 333023 := pockCert 333023 2 [(619,1)] p619 (by decide +kernel)
private theorem p335681 : Nat.Prime 335681 := pockCert 335681 2 [(1049,1)] p1049 (by decide +kernel)
private theorem p336529 : Nat.Prime 336529 := pockCert 336529 2 [(3,3), (41,1)] ⟨p3, p41⟩ (by decide +kernel)
private theorem p347209 : Nat.Prime 347209 := pockCert 347209 3 [(23,1), (37,1)] ⟨p23, p37⟩ (by decide +kernel)
private theorem p364583 : Nat.Prime 364583 := pockCert 364583 2 [(10723,1)] p10723 (by decide +kernel)
private theorem p367879 : Nat.Prime 367879 := pockCert 367879 2 [(19,1), (461,1)] ⟨p19, p461⟩ (by decide +kernel)
private theorem p369253 : Nat.Prime 369253 := pockCert 369253 5 [(3,3), (263,1)] ⟨p3, p263⟩ (by decide +kernel)
private theorem p373327 : Nat.Prime 373327 := pockCert 373327 2 [(1447,1)] p1447 (by decide +kernel)
private theorem p385877 : Nat.Prime 385877 := pockCert 385877 2 [(96469,1)] p96469 (by decide +kernel)
private theorem p389629 : Nat.Prime 389629 := pockCert 389629 2 [(79,1), (137,1)] ⟨p79, p137⟩ (by decide +kernel)
private theorem p393677 : Nat.Prime 393677 := pockCert 393677 2 [(98419,1)] p98419 (by decide +kernel)
private theorem p397687 : Nat.Prime 397687 := pockCert 397687 2 [(839,1)] p839 (by decide +kernel)
private theorem p398441 : Nat.Prime 398441 := pockCert 398441 2 [(1423,1)] p1423 (by decide +kernel)
private theorem p399473 : Nat.Prime 399473 := pockCert 399473 2 [(24967,1)] p24967 (by decide +kernel)
private theorem p406717 : Nat.Prime 406717 := pockCert 406717 2 [(33893,1)] p33893 (by decide +kernel)
private theorem p411241 : Nat.Prime 411241 := pockCert 411241 2 [(23,1), (149,1)] ⟨p23, p149⟩ (by decide +kernel)
private theorem p418709 : Nat.Prime 418709 := pockCert 418709 2 [(104677,1)] p104677 (by decide +kernel)
private theorem p425603 : Nat.Prime 425603 := pockCert 425603 2 [(212801,1)] p212801 (by decide +kernel)
private theorem p425857 : Nat.Prime 425857 := pockCert 425857 2 [(1109,1)] p1109 (by decide +kernel)
private theorem p427039 : Nat.Prime 427039 := pockCert 427039 2 [(691,1)] p691 (by decide +kernel)
private theorem p428683 : Nat.Prime 428683 := pockCert 428683 2 [(1931,1)] p1931 (by decide +kernel)
private theorem p429389 : Nat.Prime 429389 := pockCert 429389 2 [(107347,1)] p107347 (by decide +kernel)
private theorem p430999 : Nat.Prime 430999 := pockCert 430999 2 [(2477,1)] p2477 (by decide +kernel)
private theorem p444347 : Nat.Prime 444347 := pockCert 444347 2 [(1867,1)] p1867 (by decide +kernel)
private theorem p465319 : Nat.Prime 465319 := pockCert 465319 2 [(1231,1)] p1231 (by decide +kernel)
private theorem p465797 : Nat.Prime 465797 := pockCert 465797 2 [(61,1), (83,1)] ⟨p61, p83⟩ (by decide +kernel)
private theorem p466331 : Nat.Prime 466331 := pockCert 466331 2 [(46633,1)] p46633 (by decide +kernel)
private theorem p498259 : Nat.Prime 498259 := pockCert 498259 2 [(9227,1)] p9227 (by decide +kernel)
private theorem p506797 : Nat.Prime 506797 := pockCert 506797 2 [(157,1), (269,1)] ⟨p157, p269⟩ (by decide +kernel)
private theorem p529939 : Nat.Prime 529939 := pockCert 529939 2 [(59,1), (499,1)] ⟨p59, p499⟩ (by decide +kernel)
private theorem p534311 : Nat.Prime 534311 := pockCert 534311 2 [(17,1), (449,1)] ⟨p17, p449⟩ (by decide +kernel)
private theorem p544183 : Nat.Prime 544183 := pockCert 544183 2 [(90697,1)] p90697 (by decide +kernel)
private theorem p561173 : Nat.Prime 561173 := pockCert 561173 2 [(239,1), (587,1)] ⟨p239, p587⟩ (by decide +kernel)
private theorem p565189 : Nat.Prime 565189 := pockCert 565189 2 [(3623,1)] p3623 (by decide +kernel)
private theorem p582247 : Nat.Prime 582247 := pockCert 582247 2 [(4621,1)] p4621 (by decide +kernel)
private theorem p592027 : Nat.Prime 592027 := pockCert 592027 2 [(1249,1)] p1249 (by decide +kernel)
private theorem p593767 : Nat.Prime 593767 := pockCert 593767 2 [(32987,1)] p32987 (by decide +kernel)
private theorem p598303 : Nat.Prime 598303 := pockCert 598303 2 [(43,1), (773,1)] ⟨p43, p773⟩ (by decide +kernel)
private theorem p627667 : Nat.Prime 627667 := pockCert 627667 2 [(13,2), (619,1)] ⟨p13, p619⟩ (by decide +kernel)
private theorem p637841 : Nat.Prime 637841 := pockCert 637841 2 [(17,1), (67,1)] ⟨p17, p67⟩ (by decide +kernel)
private theorem p644731 : Nat.Prime 644731 := pockCert 644731 2 [(21491,1)] p21491 (by decide +kernel)
private theorem p646307 : Nat.Prime 646307 := pockCert 646307 2 [(19009,1)] p19009 (by decide +kernel)
private theorem p660199 : Nat.Prime 660199 := pockCert 660199 2 [(1429,1)] p1429 (by decide +kernel)
private theorem p665351 : Nat.Prime 665351 := pockCert 665351 2 [(1901,1)] p1901 (by decide +kernel)
private theorem p673397 : Nat.Prime 673397 := pockCert 673397 2 [(2131,1)] p2131 (by decide +kernel)
private theorem p678941 : Nat.Prime 678941 := pockCert 678941 2 [(83,1), (409,1)] ⟨p83, p409⟩ (by decide +kernel)
private theorem p679417 : Nat.Prime 679417 := pockCert 679417 2 [(28309,1)] p28309 (by decide +kernel)
private theorem p705643 : Nat.Prime 705643 := pockCert 705643 2 [(53,1), (317,1)] ⟨p53, p317⟩ (by decide +kernel)
private theorem p707159 : Nat.Prime 707159 := pockCert 707159 2 [(15373,1)] p15373 (by decide +kernel)
private theorem p709211 : Nat.Prime 709211 := pockCert 709211 2 [(70921,1)] p70921 (by decide +kernel)
private theorem p713107 : Nat.Prime 713107 := pockCert 713107 2 [(173,1), (229,1)] ⟨p173, p229⟩ (by decide +kernel)
private theorem p747583 : Nat.Prime 747583 := pockCert 747583 2 [(47,1), (241,1)] ⟨p47, p241⟩ (by decide +kernel)
private theorem p750929 : Nat.Prime 750929 := pockCert 750929 2 [(46933,1)] p46933 (by decide +kernel)
private theorem p753803 : Nat.Prime 753803 := pockCert 753803 2 [(2341,1)] p2341 (by decide +kernel)
private theorem p764143 : Nat.Prime 764143 := pockCert 764143 2 [(6703,1)] p6703 (by decide +kernel)
private theorem p769169 : Nat.Prime 769169 := pockCert 769169 2 [(48073,1)] p48073 (by decide +kernel)
private theorem p778213 : Nat.Prime 778213 := pockCert 778213 2 [(21617,1)] p21617 (by decide +kernel)
private theorem p779111 : Nat.Prime 779111 := pockCert 779111 2 [(4583,1)] p4583 (by decide +kernel)
private theorem p787261 : Nat.Prime 787261 := pockCert 787261 2 [(13121,1)] p13121 (by decide +kernel)
private theorem p789713 : Nat.Prime 789713 := pockCert 789713 3 [(2,4), (641,1)] ⟨p2, p641⟩ (by decide +kernel)
private theorem p800977 : Nat.Prime 800977 := pockCert 800977 2 [(37,1), (41,1)] ⟨p37, p41⟩ (by decide +kernel)
private theorem p820997 : Nat.Prime 820997 := pockCert 820997 2 [(47,1), (397,1)] ⟨p47, p397⟩ (by decide +kernel)
private theorem p826561 : Nat.Prime 826561 := pockCert 826561 11 [(2,6), (41,1)] ⟨p2, p41⟩ (by decide +kernel)
private theorem p856993 : Nat.Prime 856993 := pockCert 856993 2 [(79,1), (113,1)] ⟨p79, p113⟩ (by decide +kernel)
private theorem p858427 : Nat.Prime 858427 := pockCert 858427 2 [(173,1), (827,1)] ⟨p173, p827⟩ (by decide +kernel)
private theorem p876257 : Nat.Prime 876257 := pockCert 876257 2 [(139,1), (197,1)] ⟨p139, p197⟩ (by decide +kernel)
private theorem p883229 : Nat.Prime 883229 := pockCert 883229 2 [(220807,1)] p220807 (by decide +kernel)
private theorem p901133 : Nat.Prime 901133 := pockCert 901133 2 [(71,1), (167,1)] ⟨p71, p167⟩ (by decide +kernel)
private theorem p910981 : Nat.Prime 910981 := pockCert 910981 2 [(3,3), (241,1)] ⟨p3, p241⟩ (by decide +kernel)
private theorem p914897 : Nat.Prime 914897 := pockCert 914897 2 [(211,1), (271,1)] ⟨p211, p271⟩ (by decide +kernel)
private theorem p921629 : Nat.Prime 921629 := pockCert 921629 2 [(2039,1)] p2039 (by decide +kernel)
private theorem p932663 : Nat.Prime 932663 := pockCert 932663 2 [(466331,1)] p466331 (by decide +kernel)
private theorem p948293 : Nat.Prime 948293 := pockCert 948293 2 [(237073,1)] p237073 (by decide +kernel)
private theorem p968111 : Nat.Prime 968111 := pockCert 968111 2 [(13,1), (677,1)] ⟨p13, p677⟩ (by decide +kernel)
private theorem p973169 : Nat.Prime 973169 := pockCert 973169 2 [(8689,1)] p8689 (by decide +kernel)
private theorem p991261 : Nat.Prime 991261 := pockCert 991261 2 [(5507,1)] p5507 (by decide +kernel)
private theorem p1002821 : Nat.Prime 1002821 := pockCert 1002821 2 [(13,1), (19,1), (29,1)] ⟨p13, p19, p29⟩ (by decide +kernel)
private theorem p1022389 : Nat.Prime 1022389 := pockCert 1022389 2 [(85199,1)] p85199 (by decide +kernel)
private theorem p1047173 : Nat.Prime 1047173 := pockCert 1047173 2 [(149,1), (251,1)] ⟨p149, p251⟩ (by decide +kernel)
private theorem p1049549 : Nat.Prime 1049549 := pockCert 1049549 2 [(262387,1)] p262387 (by decide +kernel)
private theorem p1050949 : Nat.Prime 1050949 := pockCert 1050949 2 [(37,1), (263,1)] ⟨p37, p263⟩ (by decide +kernel)
private theorem p1095091 : Nat.Prime 1095091 := pockCert 1095091 2 [(173,1), (211,1)] ⟨p173, p211⟩ (by decide +kernel)
private theorem p1107479 : Nat.Prime 1107479 := pockCert 1107479 2 [(3527,1)] p3527 (by decide +kernel)
private theorem p1109629 : Nat.Prime 1109629 := pockCert 1109629 2 [(2371,1)] p2371 (by decide +kernel)
private theorem p1113617 : Nat.Prime 1113617 := pockCert 1113617 2 [(61,1), (163,1)] ⟨p61, p163⟩ (by decide +kernel)
private theorem p1129511 : Nat.Prime 1129511 := pockCert 1129511 2 [(112951,1)] p112951 (by decide +kernel)
private theorem p1137313 : Nat.Prime 1137313 := pockCert 1137313 5 [(2,5), (359,1)] ⟨p2, p359⟩ (by decide +kernel)
private theorem p1146793 : Nat.Prime 1146793 := pockCert 1146793 2 [(71,1), (673,1)] ⟨p71, p673⟩ (by decide +kernel)
private theorem p1147039 : Nat.Prime 1147039 := pockCert 1147039 2 [(191173,1)] p191173 (by decide +kernel)
private theorem p1167251 : Nat.Prime 1167251 := pockCert 1167251 2 [(5,3), (29,1)] ⟨p5, p29⟩ (by decide +kernel)
private theorem p1220599 : Nat.Prime 1220599 := pockCert 1220599 2 [(43,1), (83,1)] ⟨p43, p83⟩ (by decide +kernel)
private theorem p1258973 : Nat.Prime 1258973 := pockCert 1258973 2 [(31,1), (71,1)] ⟨p31, p71⟩ (by decide +kernel)
private theorem p1265977 : Nat.Prime 1265977 := pockCert 1265977 2 [(5861,1)] p5861 (by decide +kernel)
private theorem p1267103 : Nat.Prime 1267103 := pockCert 1267103 2 [(17123,1)] p17123 (by decide +kernel)
private theorem p1278337 : Nat.Prime 1278337 := pockCert 1278337 2 [(3329,1)] p3329 (by decide +kernel)
private theorem p1278373 : Nat.Prime 1278373 := pockCert 1278373 2 [(106531,1)] p106531 (by decide +kernel)
private theorem p1279693 : Nat.Prime 1279693 := pockCert 1279693 2 [(17,2), (41,1)] ⟨p17, p41⟩ (by decide +kernel)
private theorem p1315651 : Nat.Prime 1315651 := pockCert 1315651 2 [(7,2), (179,1)] ⟨p7, p179⟩ (by decide +kernel)
private theorem p1373087 : Nat.Prime 1373087 := pockCert 1373087 2 [(4801,1)] p4801 (by decide +kernel)
private theorem p1389533 : Nat.Prime 1389533 := pockCert 1389533 2 [(3187,1)] p3187 (by decide +kernel)
private theorem p1408709 : Nat.Prime 1408709 := pockCert 1408709 2 [(50311,1)] p50311 (by decide +kernel)
private theorem p1414319 : Nat.Prime 1414319 := pockCert 1414319 2 [(707159,1)] p707159 (by decide +kernel)
private theorem p1426429 : Nat.Prime 1426429 := pockCert 1426429 2 [(39623,1)] p39623 (by decide +kernel)
private theorem p1433363 : Nat.Prime 1433363 := pockCert 1433363 2 [(2381,1)] p2381 (by decide +kernel)
private theorem p1434911 : Nat.Prime 1434911 := pockCert 1434911 2 [(47,1), (71,1)] ⟨p47, p71⟩ (by decide +kernel)
private theorem p1437869 : Nat.Prime 1437869 := pockCert 1437869 2 [(15629,1)] p15629 (by decide +kernel)
private theorem p1438501 : Nat.Prime 1438501 := pockCert 1438501 2 [(5,3), (137,1)] ⟨p5, p137⟩ (by decide +kernel)
private theorem p1458713 : Nat.Prime 1458713 := pockCert 1458713 2 [(182339,1)] p182339 (by decide +kernel)
private theorem p1460281 : Nat.Prime 1460281 := pockCert 1460281 2 [(43,1), (283,1)] ⟨p43, p283⟩ (by decide +kernel)
private theorem p1468499 : Nat.Prime 1468499 := pockCert 1468499 2 [(2857,1)] p2857 (by decide +kernel)
private theorem p1468933 : Nat.Prime 1468933 := pockCert 1468933 2 [(167,1), (733,1)] ⟨p167, p733⟩ (by decide +kernel)
private theorem p1480001 : Nat.Prime 1480001 := pockCert 1480001 3 [(2,6), (5,4)] ⟨p2, p5⟩ (by decide +kernel)
private theorem p1482583 : Nat.Prime 1482583 := pockCert 1482583 2 [(2399,1)] p2399 (by decide +kernel)
private theorem p1495817 : Nat.Prime 1495817 := pockCert 1495817 2 [(26711,1)] p26711 (by decide +kernel)
private theorem p1499429 : Nat.Prime 1499429 := pockCert 1499429 2 [(53551,1)] p53551 (by decide +kernel)
private theorem p1499921 : Nat.Prime 1499921 := pockCert 1499921 2 [(18749,1)] p18749 (by decide +kernel)
private theorem p1501859 : Nat.Prime 1501859 := pockCert 1501859 2 [(750929,1)] p750929 (by decide +kernel)
private theorem p1524079 : Nat.Prime 1524079 := pockCert 1524079 2 [(227,1), (373,1)] ⟨p227, p373⟩ (by decide +kernel)
private theorem p1527893 : Nat.Prime 1527893 := pockCert 1527893 2 [(22469,1)] p22469 (by decide +kernel)
private theorem p1529599 : Nat.Prime 1529599 := pockCert 1529599 2 [(79,1), (461,1)] ⟨p79, p461⟩ (by decide +kernel)
private theorem p1546057 : Nat.Prime 1546057 := pockCert 1546057 2 [(109,1), (197,1)] ⟨p109, p197⟩ (by decide +kernel)
private theorem p1555061 : Nat.Prime 1555061 := pockCert 1555061 2 [(5981,1)] p5981 (by decide +kernel)
private theorem p1580057 : Nat.Prime 1580057 := pockCert 1580057 2 [(197507,1)] p197507 (by decide +kernel)
private theorem p1583929 : Nat.Prime 1583929 := pockCert 1583929 2 [(7333,1)] p7333 (by decide +kernel)
private theorem p1588231 : Nat.Prime 1588231 := pockCert 1588231 2 [(2521,1)] p2521 (by decide +kernel)
private theorem p1611139 : Nat.Prime 1611139 := pockCert 1611139 2 [(263,1), (1021,1)] ⟨p263, p1021⟩ (by decide +kernel)
private theorem p1674971 : Nat.Prime 1674971 := pockCert 1674971 2 [(15227,1)] p15227 (by decide +kernel)
private theorem p1766459 : Nat.Prime 1766459 := pockCert 1766459 2 [(883229,1)] p883229 (by decide +kernel)
private theorem p1798189 : Nat.Prime 1798189 := pockCert 1798189 2 [(21407,1)] p21407 (by decide +kernel)
private theorem p1798427 : Nat.Prime 1798427 := pockCert 1798427 2 [(6761,1)] p6761 (by decide +kernel)
private theorem p1831853 : Nat.Prime 1831853 := pockCert 1831853 2 [(31,1), (79,1)] ⟨p31, p79⟩ (by decide +kernel)
private theorem p1865327 : Nat.Prime 1865327 := pockCert 1865327 2 [(932663,1)] p932663 (by decide +kernel)
private theorem p1900037 : Nat.Prime 1900037 := pockCert 1900037 2 [(83,1), (97,1)] ⟨p83, p97⟩ (by decide +kernel)
private theorem p1906109 : Nat.Prime 1906109 := pockCert 1906109 2 [(28031,1)] p28031 (by decide +kernel)
private theorem p1908209 : Nat.Prime 1908209 := pockCert 1908209 2 [(6277,1)] p6277 (by decide +kernel)
private theorem p1912373 : Nat.Prime 1912373 := pockCert 1912373 3 [(7,2), (887,1)] ⟨p7, p887⟩ (by decide +kernel)
private theorem p1915489 : Nat.Prime 1915489 := pockCert 1915489 2 [(3,4), (739,1)] ⟨p3, p739⟩ (by decide +kernel)
private theorem p1936223 : Nat.Prime 1936223 := pockCert 1936223 2 [(968111,1)] p968111 (by decide +kernel)
private theorem p1973021 : Nat.Prime 1973021 := pockCert 1973021 3 [(17,1), (829,1)] ⟨p17, p829⟩ (by decide +kernel)
private theorem p1980227 : Nat.Prime 1980227 := pockCert 1980227 2 [(2837,1)] p2837 (by decide +kernel)
private theorem p1981589 : Nat.Prime 1981589 := pockCert 1981589 3 [(23,1), (181,1)] ⟨p23, p181⟩ (by decide +kernel)
private theorem p1982803 : Nat.Prime 1982803 := pockCert 1982803 2 [(17393,1)] p17393 (by decide +kernel)
private theorem p1983731 : Nat.Prime 1983731 := pockCert 1983731 2 [(1667,1)] p1667 (by decide +kernel)
private theorem p1983749 : Nat.Prime 1983749 := pockCert 1983749 2 [(38149,1)] p38149 (by decide +kernel)
private theorem p1983851 : Nat.Prime 1983851 := pockCert 1983851 2 [(3607,1)] p3607 (by decide +kernel)
private theorem p1984331 : Nat.Prime 1984331 := pockCert 1984331 2 [(3253,1)] p3253 (by decide +kernel)
private theorem p1986037 : Nat.Prime 1986037 := pockCert 1986037 2 [(29,1), (439,1)] ⟨p29, p439⟩ (by decide +kernel)
private theorem p1986109 : Nat.Prime 1986109 := pockCert 1986109 2 [(31,1), (281,1)] ⟨p31, p281⟩ (by decide +kernel)
private theorem p1988347 : Nat.Prime 1988347 := pockCert 1988347 2 [(331391,1)] p331391 (by decide +kernel)
private theorem p1988563 : Nat.Prime 1988563 := pockCert 1988563 2 [(2111,1)] p2111 (by decide +kernel)
private theorem p1988837 : Nat.Prime 1988837 := pockCert 1988837 2 [(43,1), (373,1)] ⟨p43, p373⟩ (by decide +kernel)
private theorem p1990123 : Nat.Prime 1990123 := pockCert 1990123 2 [(109,1), (179,1)] ⟨p109, p179⟩ (by decide +kernel)
private theorem p1992437 : Nat.Prime 1992437 := pockCert 1992437 2 [(12149,1)] p12149 (by decide +kernel)
private theorem p1993037 : Nat.Prime 1993037 := pockCert 1993037 2 [(498259,1)] p498259 (by decide +kernel)
private theorem p1994299 : Nat.Prime 1994299 := pockCert 1994299 2 [(379,1), (877,1)] ⟨p379, p877⟩ (by decide +kernel)
private theorem p1994357 : Nat.Prime 1994357 := pockCert 1994357 2 [(5479,1)] p5479 (by decide +kernel)
private theorem p1995611 : Nat.Prime 1995611 := pockCert 1995611 2 [(197,1), (1013,1)] ⟨p197, p1013⟩ (by decide +kernel)
private theorem p1997467 : Nat.Prime 1997467 := pockCert 1997467 2 [(19583,1)] p19583 (by decide +kernel)
private theorem p1998379 : Nat.Prime 1998379 := pockCert 1998379 2 [(1609,1)] p1609 (by decide +kernel)
private theorem p2006491 : Nat.Prime 2006491 := pockCert 2006491 2 [(66883,1)] p66883 (by decide +kernel)
private theorem p2007661 : Nat.Prime 2007661 := pockCert 2007661 2 [(33461,1)] p33461 (by decide +kernel)
private theorem p2024213 : Nat.Prime 2024213 := pockCert 2024213 2 [(3863,1)] p3863 (by decide +kernel)
private theorem p2027503 : Nat.Prime 2027503 := pockCert 2027503 2 [(1543,1)] p1543 (by decide +kernel)
private theorem p2065879 : Nat.Prime 2065879 := pockCert 2065879 2 [(67,1), (571,1)] ⟨p67, p571⟩ (by decide +kernel)
private theorem p2100181 : Nat.Prime 2100181 := pockCert 2100181 2 [(29,1), (71,1)] ⟨p29, p71⟩ (by decide +kernel)
private theorem p2109053 : Nat.Prime 2109053 := pockCert 2109053 2 [(47933,1)] p47933 (by decide +kernel)
private theorem p2118871 : Nat.Prime 2118871 := pockCert 2118871 2 [(1811,1)] p1811 (by decide +kernel)
private theorem p2128991 : Nat.Prime 2128991 := pockCert 2128991 2 [(211,1), (1009,1)] ⟨p211, p1009⟩ (by decide +kernel)
private theorem p2145277 : Nat.Prime 2145277 := pockCert 2145277 2 [(8513,1)] p8513 (by decide +kernel)
private theorem p2177569 : Nat.Prime 2177569 := pockCert 2177569 2 [(7561,1)] p7561 (by decide +kernel)
private theorem p2197589 : Nat.Prime 2197589 := pockCert 2197589 2 [(6173,1)] p6173 (by decide +kernel)
private theorem p2300057 : Nat.Prime 2300057 := pockCert 2300057 2 [(59,1), (443,1)] ⟨p59, p443⟩ (by decide +kernel)
private theorem p2313613 : Nat.Prime 2313613 := pockCert 2313613 2 [(9181,1)] p9181 (by decide +kernel)
private theorem p2320873 : Nat.Prime 2320873 := pockCert 2320873 2 [(96703,1)] p96703 (by decide +kernel)
private theorem p2344267 : Nat.Prime 2344267 := pockCert 2344267 2 [(47,1), (163,1)] ⟨p47, p163⟩ (by decide +kernel)
private theorem p2433953 : Nat.Prime 2433953 := pockCert 2433953 2 [(3307,1)] p3307 (by decide +kernel)
private theorem p2448553 : Nat.Prime 2448553 := pockCert 2448553 2 [(102023,1)] p102023 (by decide +kernel)
private theorem p2499421 : Nat.Prime 2499421 := pockCert 2499421 2 [(11,1), (541,1)] ⟨p11, p541⟩ (by decide +kernel)
private theorem p2544833 : Nat.Prime 2544833 := pockCert 2544833 2 [(2339,1)] p2339 (by decide +kernel)
private theorem p2645521 : Nat.Prime 2645521 := pockCert 2645521 2 [(73,1), (151,1)] ⟨p73, p151⟩ (by decide +kernel)
private theorem p2704927 : Nat.Prime 2704927 := pockCert 2704927 2 [(64403,1)] p64403 (by decide +kernel)
private theorem p2726411 : Nat.Prime 2726411 := pockCert 2726411 2 [(2647,1)] p2647 (by decide +kernel)
private theorem p2764057 : Nat.Prime 2764057 := pockCert 2764057 2 [(53,2)] p53 (by decide +kernel)
private theorem p2772967 : Nat.Prime 2772967 := pockCert 2772967 2 [(103,1), (641,1)] ⟨p103, p641⟩ (by decide +kernel)
private theorem p2789299 : Nat.Prime 2789299 := pockCert 2789299 2 [(1867,1)] p1867 (by decide +kernel)
private theorem p2793107 : Nat.Prime 2793107 := pockCert 2793107 2 [(48157,1)] p48157 (by decide +kernel)
private theorem p2830559 : Nat.Prime 2830559 := pockCert 2830559 2 [(34519,1)] p34519 (by decide +kernel)
private theorem p2858893 : Nat.Prime 2858893 := pockCert 2858893 2 [(12539,1)] p12539 (by decide +kernel)
private theorem p2875739 : Nat.Prime 2875739 := pockCert 2875739 2 [(1437869,1)] p1437869 (by decide +kernel)
private theorem p2890871 : Nat.Prime 2890871 := pockCert 2890871 2 [(12569,1)] p12569 (by decide +kernel)
private theorem p2918777 : Nat.Prime 2918777 := pockCert 2918777 2 [(52121,1)] p52121 (by decide +kernel)
private theorem p2924897 : Nat.Prime 2924897 := pockCert 2924897 2 [(79,1), (89,1)] ⟨p79, p89⟩ (by decide +kernel)
private theorem p2927219 : Nat.Prime 2927219 := pockCert 2927219 2 [(5651,1)] p5651 (by decide +kernel)
private theorem p2927891 : Nat.Prime 2927891 := pockCert 2927891 2 [(151,1), (277,1)] ⟨p151, p277⟩ (by decide +kernel)
private theorem p2943649 : Nat.Prime 2943649 := pockCert 2943649 2 [(3407,1)] p3407 (by decide +kernel)
private theorem p2979407 : Nat.Prime 2979407 := pockCert 2979407 2 [(109,1), (173,1)] ⟨p109, p173⟩ (by decide +kernel)
private theorem p3014929 : Nat.Prime 3014929 := pockCert 3014929 2 [(3,3), (997,1)] ⟨p3, p997⟩ (by decide +kernel)
private theorem p3040223 : Nat.Prime 3040223 := pockCert 3040223 2 [(1879,1)] p1879 (by decide +kernel)
private theorem p3104951 : Nat.Prime 3104951 := pockCert 3104951 2 [(62099,1)] p62099 (by decide +kernel)
private theorem p3105317 : Nat.Prime 3105317 := pockCert 3105317 2 [(11587,1)] p11587 (by decide +kernel)
private theorem p3136253 : Nat.Prime 3136253 := pockCert 3136253 2 [(101,1), (1109,1)] ⟨p101, p1109⟩ (by decide +kernel)
private theorem p3183331 : Nat.Prime 3183331 := pockCert 3183331 2 [(3659,1)] p3659 (by decide +kernel)
private theorem p3186133 : Nat.Prime 3186133 := pockCert 3186133 2 [(265511,1)] p265511 (by decide +kernel)
private theorem p3217771 : Nat.Prime 3217771 := pockCert 3217771 2 [(35753,1)] p35753 (by decide +kernel)
private theorem p3267371 : Nat.Prime 3267371 := pockCert 3267371 2 [(326737,1)] p326737 (by decide +kernel)
private theorem p3281573 : Nat.Prime 3281573 := pockCert 3281573 2 [(233,1), (503,1)] ⟨p233, p503⟩ (by decide +kernel)
private theorem p3291947 : Nat.Prime 3291947 := pockCert 3291947 2 [(2833,1)] p2833 (by decide +kernel)
private theorem p3309367 : Nat.Prime 3309367 := pockCert 3309367 2 [(101,1), (127,1)] ⟨p101, p127⟩ (by decide +kernel)
private theorem p3320699 : Nat.Prime 3320699 := pockCert 3320699 2 [(17117,1)] p17117 (by decide +kernel)
private theorem p3340969 : Nat.Prime 3340969 := pockCert 3340969 2 [(107,1), (1301,1)] ⟨p107, p1301⟩ (by decide +kernel)
private theorem p3377051 : Nat.Prime 3377051 := pockCert 3377051 2 [(29,1), (137,1)] ⟨p29, p137⟩ (by decide +kernel)
private theorem p3388019 : Nat.Prime 3388019 := pockCert 3388019 2 [(4423,1)] p4423 (by decide +kernel)
private theorem p3391543 : Nat.Prime 3391543 := pockCert 3391543 2 [(2447,1)] p2447 (by decide +kernel)
private theorem p3455887 : Nat.Prime 3455887 := pockCert 3455887 2 [(107,1), (769,1)] ⟨p107, p769⟩ (by decide +kernel)
private theorem p3605051 : Nat.Prime 3605051 := pockCert 3605051 2 [(72101,1)] p72101 (by decide +kernel)
private theorem p3628169 : Nat.Prime 3628169 := pockCert 3628169 2 [(53,1), (199,1)] ⟨p53, p199⟩ (by decide +kernel)
private theorem p3678791 : Nat.Prime 3678791 := pockCert 3678791 2 [(367879,1)] p367879 (by decide +kernel)
private theorem p3742369 : Nat.Prime 3742369 := pockCert 3742369 2 [(5569,1)] p5569 (by decide +kernel)
private theorem p3812363 : Nat.Prime 3812363 := pockCert 3812363 2 [(14551,1)] p14551 (by decide +kernel)
private theorem p3855779 : Nat.Prime 3855779 := pockCert 3855779 2 [(6199,1)] p6199 (by decide +kernel)
private theorem p3925783 : Nat.Prime 3925783 := pockCert 3925783 2 [(4451,1)] p4451 (by decide +kernel)
private theorem p3953923 : Nat.Prime 3953923 := pockCert 3953923 2 [(2003,1)] p2003 (by decide +kernel)
private theorem p3965371 : Nat.Prime 3965371 := pockCert 3965371 2 [(131,1), (1009,1)] ⟨p131, p1009⟩ (by decide +kernel)
private theorem p4017311 : Nat.Prime 4017311 := pockCert 4017311 2 [(59,1), (619,1)] ⟨p59, p619⟩ (by decide +kernel)
private theorem p4028413 : Nat.Prime 4028413 := pockCert 4028413 2 [(43,1), (211,1)] ⟨p43, p211⟩ (by decide +kernel)
private theorem p4077361 : Nat.Prime 4077361 := pockCert 4077361 11 [(2,4), (809,1)] ⟨p2, p809⟩ (by decide +kernel)
private theorem p4166509 : Nat.Prime 4166509 := pockCert 4166509 2 [(347209,1)] p347209 (by decide +kernel)
private theorem p4171283 : Nat.Prime 4171283 := pockCert 4171283 2 [(18457,1)] p18457 (by decide +kernel)
private theorem p4258571 : Nat.Prime 4258571 := pockCert 4258571 2 [(425857,1)] p425857 (by decide +kernel)
private theorem p4266593 : Nat.Prime 4266593 := pockCert 4266593 3 [(2,5), (23,1), (31,1)] ⟨p2, p23, p31⟩ (by decide +kernel)
private theorem p4281323 : Nat.Prime 4281323 := pockCert 4281323 2 [(11959,1)] p11959 (by decide +kernel)
private theorem p4379449 : Nat.Prime 4379449 := pockCert 4379449 2 [(251,1), (727,1)] ⟨p251, p727⟩ (by decide +kernel)
private theorem p4438919 : Nat.Prime 4438919 := pockCert 4438919 2 [(201769,1)] p201769 (by decide +kernel)
private theorem p4476959 : Nat.Prime 4476959 := pockCert 4476959 2 [(163,1), (443,1)] ⟨p163, p443⟩ (by decide +kernel)
private theorem p4502983 : Nat.Prime 4502983 := pockCert 4502983 2 [(68227,1)] p68227 (by decide +kernel)
private theorem p4545269 : Nat.Prime 4545269 := pockCert 4545269 2 [(12487,1)] p12487 (by decide +kernel)
private theorem p4779553 : Nat.Prime 4779553 := pockCert 4779553 2 [(49787,1)] p49787 (by decide +kernel)
private theorem p4824109 : Nat.Prime 4824109 := pockCert 4824109 2 [(103,1), (1301,1)] ⟨p103, p1301⟩ (by decide +kernel)
private theorem p4972069 : Nat.Prime 4972069 := pockCert 4972069 2 [(138113,1)] p138113 (by decide +kernel)
private theorem p4986419 : Nat.Prime 4986419 := pockCert 4986419 2 [(53047,1)] p53047 (by decide +kernel)
private theorem p5011759 : Nat.Prime 5011759 := pockCert 5011759 2 [(6791,1)] p6791 (by decide +kernel)
private theorem p5039071 : Nat.Prime 5039071 := pockCert 5039071 2 [(67,1), (109,1)] ⟨p67, p109⟩ (by decide +kernel)
private theorem p5140543 : Nat.Prime 5140543 := pockCert 5140543 2 [(71,1), (1097,1)] ⟨p71, p1097⟩ (by decide +kernel)
private theorem p5145809 : Nat.Prime 5145809 := pockCert 5145809 2 [(16927,1)] p16927 (by decide +kernel)
private theorem p5152669 : Nat.Prime 5152669 := pockCert 5152669 2 [(429389,1)] p429389 (by decide +kernel)
private theorem p5166653 : Nat.Prime 5166653 := pockCert 5166653 2 [(24371,1)] p24371 (by decide +kernel)
private theorem p5369249 : Nat.Prime 5369249 := pockCert 5369249 2 [(8831,1)] p8831 (by decide +kernel)
private theorem p5408569 : Nat.Prime 5408569 := pockCert 5408569 2 [(6829,1)] p6829 (by decide +kernel)
private theorem p5409181 : Nat.Prime 5409181 := pockCert 5409181 5 [(3,6), (53,1)] ⟨p3, p53⟩ (by decide +kernel)
private theorem p5430097 : Nat.Prime 5430097 := pockCert 5430097 2 [(5387,1)] p5387 (by decide +kernel)
private theorem p5437639 : Nat.Prime 5437639 := pockCert 5437639 2 [(101,1), (997,1)] ⟨p101, p997⟩ (by decide +kernel)
private theorem p5489383 : Nat.Prime 5489383 := pockCert 5489383 2 [(914897,1)] p914897 (by decide +kernel)
private theorem p5534629 : Nat.Prime 5534629 := pockCert 5534629 2 [(23,1), (1823,1)] ⟨p23, p1823⟩ (by decide +kernel)
private theorem p5560073 : Nat.Prime 5560073 := pockCert 5560073 2 [(43,1), (2309,1)] ⟨p43, p2309⟩ (by decide +kernel)
private theorem p5784223 : Nat.Prime 5784223 := pockCert 5784223 2 [(12203,1)] p12203 (by decide +kernel)
private theorem p5951401 : Nat.Prime 5951401 := pockCert 5951401 2 [(5,2), (109,1)] ⟨p5, p109⟩ (by decide +kernel)
private theorem p6021479 : Nat.Prime 6021479 := pockCert 6021479 2 [(41243,1)] p41243 (by decide +kernel)
private theorem p6481543 : Nat.Prime 6481543 := pockCert 6481543 2 [(34847,1)] p34847 (by decide +kernel)
private theorem p6533803 : Nat.Prime 6533803 := pockCert 6533803 2 [(32999,1)] p32999 (by decide +kernel)
private theorem p6590813 : Nat.Prime 6590813 := pockCert 6590813 2 [(20857,1)] p20857 (by decide +kernel)
private theorem p6641399 : Nat.Prime 6641399 := pockCert 6641399 2 [(3320699,1)] p3320699 (by decide +kernel)
private theorem p6648749 : Nat.Prime 6648749 := pockCert 6648749 2 [(72269,1)] p72269 (by decide +kernel)
private theorem p6740819 : Nat.Prime 6740819 := pockCert 6740819 2 [(16603,1)] p16603 (by decide +kernel)
private theorem p6819199 : Nat.Prime 6819199 := pockCert 6819199 2 [(26431,1)] p26431 (by decide +kernel)
private theorem p7145737 : Nat.Prime 7145737 := pockCert 7145737 2 [(37,1), (619,1)] ⟨p37, p619⟩ (by decide +kernel)
private theorem p7375243 : Nat.Prime 7375243 := pockCert 7375243 2 [(175601,1)] p175601 (by decide +kernel)
private theorem p7548647 : Nat.Prime 7548647 := pockCert 7548647 2 [(7,2), (197,1)] ⟨p7, p197⟩ (by decide +kernel)
private theorem p7619917 : Nat.Prime 7619917 := pockCert 7619917 2 [(11981,1)] p11981 (by decide +kernel)
private theorem p8022569 : Nat.Prime 8022569 := pockCert 8022569 2 [(1002821,1)] p1002821 (by decide +kernel)
private theorem p8079667 : Nat.Prime 8079667 := pockCert 8079667 2 [(192373,1)] p192373 (by decide +kernel)
private theorem p8129783 : Nat.Prime 8129783 := pockCert 8129783 2 [(12823,1)] p12823 (by decide +kernel)
private theorem p8254373 : Nat.Prime 8254373 := pockCert 8254373 2 [(294799,1)] p294799 (by decide +kernel)
private theorem p8282317 : Nat.Prime 8282317 := pockCert 8282317 2 [(43,1), (2293,1)] ⟨p43, p2293⟩ (by decide +kernel)
private theorem p8351533 : Nat.Prime 8351533 := pockCert 8351533 2 [(11047,1)] p11047 (by decide +kernel)
private theorem p8795861 : Nat.Prime 8795861 := pockCert 8795861 2 [(79,1), (293,1)] ⟨p79, p293⟩ (by decide +kernel)
private theorem p8847043 : Nat.Prime 8847043 := pockCert 8847043 2 [(64109,1)] p64109 (by decide +kernel)
private theorem p8997011 : Nat.Prime 8997011 := pockCert 8997011 2 [(89,1), (919,1)] ⟨p89, p919⟩ (by decide +kernel)
private theorem p9054049 : Nat.Prime 9054049 := pockCert 9054049 2 [(37,1), (2549,1)] ⟨p37, p2549⟩ (by decide +kernel)
private theorem p9109811 : Nat.Prime 9109811 := pockCert 9109811 2 [(910981,1)] p910981 (by decide +kernel)
private theorem p9157541 : Nat.Prime 9157541 := pockCert 9157541 2 [(149,1), (439,1)] ⟨p149, p439⟩ (by decide +kernel)
private theorem p9347963 : Nat.Prime 9347963 := pockCert 9347963 2 [(127,1), (149,1)] ⟨p127, p149⟩ (by decide +kernel)
private theorem p9456371 : Nat.Prime 9456371 := pockCert 9456371 2 [(12281,1)] p12281 (by decide +kernel)
private theorem p9553769 : Nat.Prime 9553769 := pockCert 9553769 2 [(170603,1)] p170603 (by decide +kernel)
private theorem p9566071 : Nat.Prime 9566071 := pockCert 9566071 2 [(18757,1)] p18757 (by decide +kernel)
private theorem p9937831 : Nat.Prime 9937831 := pockCert 9937831 2 [(37,1), (1279,1)] ⟨p37, p1279⟩ (by decide +kernel)
private theorem p10031869 : Nat.Prime 10031869 := pockCert 10031869 2 [(7,2), (11,2)] ⟨p7, p11⟩ (by decide +kernel)
private theorem p10120067 : Nat.Prime 10120067 := pockCert 10120067 2 [(27059,1)] p27059 (by decide +kernel)
private theorem p10203181 : Nat.Prime 10203181 := pockCert 10203181 2 [(103,1), (127,1)] ⟨p103, p127⟩ (by decide +kernel)
private theorem p10220351 : Nat.Prime 10220351 := pockCert 10220351 2 [(29201,1)] p29201 (by decide +kernel)
private theorem p10222073 : Nat.Prime 10222073 := pockCert 10222073 2 [(182537,1)] p182537 (by decide +kernel)
private theorem p10259783 : Nat.Prime 10259783 := pockCert 10259783 2 [(3907,1)] p3907 (by decide +kernel)
private theorem p10329769 : Nat.Prime 10329769 := pockCert 10329769 3 [(3,4), (839,1)] ⟨p3, p839⟩ (by decide +kernel)
private theorem p10379839 : Nat.Prime 10379839 := pockCert 10379839 2 [(4663,1)] p4663 (by decide +kernel)
private theorem p10513709 : Nat.Prime 10513709 := pockCert 10513709 2 [(12457,1)] p12457 (by decide +kernel)
private theorem p10655017 : Nat.Prime 10655017 := pockCert 10655017 2 [(3389,1)] p3389 (by decide +kernel)
private theorem p10770323 : Nat.Prime 10770323 := pockCert 10770323 2 [(2111,1), (2551,1)] ⟨p2111, p2551⟩ (by decide +kernel)
private theorem p10858171 : Nat.Prime 10858171 := pockCert 10858171 2 [(113,1), (3203,1)] ⟨p113, p3203⟩ (by decide +kernel)
private theorem p11214107 : Nat.Prime 11214107 := pockCert 11214107 2 [(119299,1)] p119299 (by decide +kernel)
private theorem p11238347 : Nat.Prime 11238347 := pockCert 11238347 2 [(7,2), (2797,1)] ⟨p7, p2797⟩ (by decide +kernel)
private theorem p11328181 : Nat.Prime 11328181 := pockCert 11328181 2 [(19,2), (523,1)] ⟨p19, p523⟩ (by decide +kernel)
private theorem p11418817 : Nat.Prime 11418817 := pockCert 11418817 2 [(59473,1)] p59473 (by decide +kernel)
private theorem p11638573 : Nat.Prime 11638573 := pockCert 11638573 2 [(37,1), (2383,1)] ⟨p37, p2383⟩ (by decide +kernel)
private theorem p11659481 : Nat.Prime 11659481 := pockCert 11659481 2 [(41641,1)] p41641 (by decide +kernel)
private theorem p11893477 : Nat.Prime 11893477 := pockCert 11893477 2 [(113,1), (179,1)] ⟨p113, p179⟩ (by decide +kernel)
private theorem p12551779 : Nat.Prime 12551779 := pockCert 12551779 2 [(59,1), (223,1)] ⟨p59, p223⟩ (by decide +kernel)
private theorem p12607781 : Nat.Prime 12607781 := pockCert 12607781 2 [(443,1), (1423,1)] ⟨p443, p1423⟩ (by decide +kernel)
private theorem p12659771 : Nat.Prime 12659771 := pockCert 12659771 2 [(1265977,1)] p1265977 (by decide +kernel)
private theorem p12756031 : Nat.Prime 12756031 := pockCert 12756031 2 [(19,1), (23,1), (139,1)] ⟨p19, p23, p139⟩ (by decide +kernel)
private theorem p12840613 : Nat.Prime 12840613 := pockCert 12840613 2 [(3863,1)] p3863 (by decide +kernel)
private theorem p12937541 : Nat.Prime 12937541 := pockCert 12937541 2 [(31,1), (271,1)] ⟨p31, p271⟩ (by decide +kernel)
private theorem p13328827 : Nat.Prime 13328827 := pockCert 13328827 2 [(317353,1)] p317353 (by decide +kernel)
private theorem p13367839 : Nat.Prime 13367839 := pockCert 13367839 2 [(18413,1)] p18413 (by decide +kernel)
private theorem p13472401 : Nat.Prime 13472401 := pockCert 13472401 2 [(103,1), (109,1)] ⟨p103, p109⟩ (by decide +kernel)
private theorem p13554133 : Nat.Prime 13554133 := pockCert 13554133 2 [(1129511,1)] p1129511 (by decide +kernel)
private theorem p13610417 : Nat.Prime 13610417 := pockCert 13610417 2 [(11981,1)] p11981 (by decide +kernel)
private theorem p13948379 : Nat.Prime 13948379 := pockCert 13948379 2 [(148387,1)] p148387 (by decide +kernel)
private theorem p13957337 : Nat.Prime 13957337 := pockCert 13957337 2 [(19603,1)] p19603 (by decide +kernel)
private theorem p14170699 : Nat.Prime 14170699 := pockCert 14170699 2 [(787261,1)] p787261 (by decide +kernel)
private theorem p14528537 : Nat.Prime 14528537 := pockCert 14528537 2 [(5693,1)] p5693 (by decide +kernel)
private theorem p14782541 : Nat.Prime 14782541 := pockCert 14782541 2 [(17189,1)] p17189 (by decide +kernel)
private theorem p14859623 : Nat.Prime 14859623 := pockCert 14859623 2 [(125929,1)] p125929 (by decide +kernel)
private theorem p15043627 : Nat.Prime 15043627 := pockCert 15043627 3 [(53,1), (1213,1)] ⟨p53, p1213⟩ (by decide +kernel)
private theorem p15232541 : Nat.Prime 15232541 := pockCert 15232541 2 [(26263,1)] p26263 (by decide +kernel)
private theorem p15476609 : Nat.Prime 15476609 := pockCert 15476609 3 [(2,7), (751,1)] ⟨p2, p751⟩ (by decide +kernel)
private theorem p15505759 : Nat.Prime 15505759 := pockCert 15505759 2 [(9679,1)] p9679 (by decide +kernel)
private theorem p15896281 : Nat.Prime 15896281 := pockCert 15896281 2 [(132469,1)] p132469 (by decide +kernel)
private theorem p16067209 : Nat.Prime 16067209 := pockCert 16067209 2 [(15569,1)] p15569 (by decide +kernel)
private theorem p16403843 : Nat.Prime 16403843 := pockCert 16403843 2 [(193,1), (467,1)] ⟨p193, p467⟩ (by decide +kernel)
private theorem p16560209 : Nat.Prime 16560209 := pockCert 16560209 2 [(147859,1)] p147859 (by decide +kernel)
private theorem p16682737 : Nat.Prime 16682737 := pockCert 16682737 2 [(7,2), (173,1)] ⟨p7, p173⟩ (by decide +kernel)
private theorem p17133887 : Nat.Prime 17133887 := pockCert 17133887 2 [(31,1), (37,1), (97,1)] ⟨p31, p37, p97⟩ (by decide +kernel)
private theorem p17489873 : Nat.Prime 17489873 := pockCert 17489873 2 [(64301,1)] p64301 (by decide +kernel)
private theorem p18002993 : Nat.Prime 18002993 := pockCert 18002993 2 [(22963,1)] p22963 (by decide +kernel)
private theorem p18052469 : Nat.Prime 18052469 := pockCert 18052469 2 [(644731,1)] p644731 (by decide +kernel)
private theorem p18219623 : Nat.Prime 18219623 := pockCert 18219623 2 [(9109811,1)] p9109811 (by decide +kernel)
private theorem p18576073 : Nat.Prime 18576073 := pockCert 18576073 2 [(37,1), (367,1)] ⟨p37, p367⟩ (by decide +kernel)
private theorem p18631903 : Nat.Prime 18631903 := pockCert 18631903 2 [(3105317,1)] p3105317 (by decide +kernel)
private theorem p18871291 : Nat.Prime 18871291 := pockCert 18871291 2 [(307,1), (683,1)] ⟨p307, p683⟩ (by decide +kernel)
private theorem p19703147 : Nat.Prime 19703147 := pockCert 19703147 2 [(43399,1)] p43399 (by decide +kernel)
private theorem p19944229 : Nat.Prime 19944229 := pockCert 19944229 2 [(223,1), (257,1)] ⟨p223, p257⟩ (by decide +kernel)
private theorem p19973323 : Nat.Prime 19973323 := pockCert 19973323 2 [(1109629,1)] p1109629 (by decide +kernel)
private theorem p20156629 : Nat.Prime 20156629 := pockCert 20156629 2 [(98807,1)] p98807 (by decide +kernel)
private theorem p20342303 : Nat.Prime 20342303 := pockCert 20342303 2 [(598303,1)] p598303 (by decide +kernel)
private theorem p20440703 : Nat.Prime 20440703 := pockCert 20440703 2 [(10220351,1)] p10220351 (by decide +kernel)
private theorem p20466889 : Nat.Prime 20466889 := pockCert 20466889 2 [(65599,1)] p65599 (by decide +kernel)
private theorem p20562173 : Nat.Prime 20562173 := pockCert 20562173 2 [(5140543,1)] p5140543 (by decide +kernel)
private theorem p20611819 : Nat.Prime 20611819 := pockCert 20611819 2 [(49787,1)] p49787 (by decide +kernel)
private theorem p21345923 : Nat.Prime 21345923 := pockCert 21345923 2 [(820997,1)] p820997 (by decide +kernel)
private theorem p21463181 : Nat.Prime 21463181 := pockCert 21463181 2 [(63127,1)] p63127 (by decide +kernel)
private theorem p21731363 : Nat.Prime 21731363 := pockCert 21731363 2 [(107581,1)] p107581 (by decide +kernel)
private theorem p21811813 : Nat.Prime 21811813 := pockCert 21811813 2 [(149,1), (1109,1)] ⟨p149, p1109⟩ (by decide +kernel)
private theorem p21883621 : Nat.Prime 21883621 := pockCert 21883621 2 [(71,1), (467,1)] ⟨p71, p467⟩ (by decide +kernel)
private theorem p22411409 : Nat.Prime 22411409 := pockCert 22411409 2 [(677,1), (2069,1)] ⟨p677, p2069⟩ (by decide +kernel)
private theorem p22694753 : Nat.Prime 22694753 := pockCert 22694753 2 [(709211,1)] p709211 (by decide +kernel)
private theorem p23301769 : Nat.Prime 23301769 := pockCert 23301769 2 [(53,1), (2617,1)] ⟨p53, p2617⟩ (by decide +kernel)
private theorem p23792227 : Nat.Prime 23792227 := pockCert 23792227 2 [(3965371,1)] p3965371 (by decide +kernel)
private theorem p24105251 : Nat.Prime 24105251 := pockCert 24105251 2 [(7417,1)] p7417 (by decide +kernel)
private theorem p24170479 : Nat.Prime 24170479 := pockCert 24170479 2 [(4028413,1)] p4028413 (by decide +kernel)
private theorem p24364013 : Nat.Prime 24364013 := pockCert 24364013 2 [(14537,1)] p14537 (by decide +kernel)
private theorem p25215563 : Nat.Prime 25215563 := pockCert 25215563 2 [(12607781,1)] p12607781 (by decide +kernel)
private theorem p25319543 : Nat.Prime 25319543 := pockCert 25319543 2 [(12659771,1)] p12659771 (by decide +kernel)
private theorem p25545283 : Nat.Prime 25545283 := pockCert 25545283 2 [(7699,1)] p7699 (by decide +kernel)
private theorem p25946887 : Nat.Prime 25946887 := pockCert 25946887 2 [(173,1), (3571,1)] ⟨p173, p3571⟩ (by decide +kernel)
private theorem p26114579 : Nat.Prime 26114579 := pockCert 26114579 2 [(1865327,1)] p1865327 (by decide +kernel)
private theorem p26371067 : Nat.Prime 26371067 := pockCert 26371067 2 [(196799,1)] p196799 (by decide +kernel)
private theorem p26932439 : Nat.Prime 26932439 := pockCert 26932439 2 [(97,1), (181,1)] ⟨p97, p181⟩ (by decide +kernel)
private theorem p27088909 : Nat.Prime 27088909 := pockCert 27088909 2 [(19,1), (1543,1)] ⟨p19, p1543⟩ (by decide +kernel)
private theorem p27128897 : Nat.Prime 27128897 := pockCert 27128897 2 [(6949,1)] p6949 (by decide +kernel)
private theorem p27276797 : Nat.Prime 27276797 := pockCert 27276797 2 [(6819199,1)] p6819199 (by decide +kernel)
private theorem p27531799 : Nat.Prime 27531799 := pockCert 27531799 2 [(34501,1)] p34501 (by decide +kernel)
private theorem p28090087 : Nat.Prime 28090087 := pockCert 28090087 2 [(275393,1)] p275393 (by decide +kernel)
private theorem p28182031 : Nat.Prime 28182031 := pockCert 28182031 2 [(101,1), (131,1)] ⟨p101, p131⟩ (by decide +kernel)
private theorem p28641733 : Nat.Prime 28641733 := pockCert 28641733 2 [(349,1), (977,1)] ⟨p349, p977⟩ (by decide +kernel)
private theorem p28921771 : Nat.Prime 28921771 := pockCert 28921771 2 [(211,1), (1523,1)] ⟨p211, p1523⟩ (by decide +kernel)
private theorem p29127859 : Nat.Prime 29127859 := pockCert 29127859 2 [(18047,1)] p18047 (by decide +kernel)
private theorem p31094449 : Nat.Prime 31094449 := pockCert 31094449 2 [(47,1), (179,1)] ⟨p47, p179⟩ (by decide +kernel)
private theorem p31362809 : Nat.Prime 31362809 := pockCert 31362809 2 [(1973,1), (1987,1)] ⟨p1973, p1987⟩ (by decide +kernel)
private theorem p31979473 : Nat.Prime 31979473 := pockCert 31979473 2 [(95177,1)] p95177 (by decide +kernel)
private theorem p32281411 : Nat.Prime 32281411 := pockCert 32281411 2 [(347,1), (443,1)] ⟨p347, p443⟩ (by decide +kernel)
private theorem p33836807 : Nat.Prime 33836807 := pockCert 33836807 2 [(331,1), (647,1)] ⟨p331, p647⟩ (by decide +kernel)
private theorem p33853871 : Nat.Prime 33853871 := pockCert 33853871 2 [(42853,1)] p42853 (by decide +kernel)
private theorem p33972901 : Nat.Prime 33972901 := pockCert 33972901 2 [(31,1), (281,1)] ⟨p31, p281⟩ (by decide +kernel)
private theorem p34587121 : Nat.Prime 34587121 := pockCert 34587121 2 [(211,1), (683,1)] ⟨p211, p683⟩ (by decide +kernel)
private theorem p35317283 : Nat.Prime 35317283 := pockCert 35317283 2 [(13,2), (59,1)] ⟨p13, p59⟩ (by decide +kernel)
private theorem p35366041 : Nat.Prime 35366041 := pockCert 35366041 2 [(31,1), (3169,1)] ⟨p31, p3169⟩ (by decide +kernel)
private theorem p35439329 : Nat.Prime 35439329 := pockCert 35439329 2 [(1107479,1)] p1107479 (by decide +kernel)
private theorem p35706661 : Nat.Prime 35706661 := pockCert 35706661 2 [(54101,1)] p54101 (by decide +kernel)
private theorem p36036029 : Nat.Prime 36036029 := pockCert 36036029 2 [(139,1), (197,1)] ⟨p139, p197⟩ (by decide +kernel)
private theorem p36059563 : Nat.Prime 36059563 := pockCert 36059563 2 [(26017,1)] p26017 (by decide +kernel)
private theorem p36740083 : Nat.Prime 36740083 := pockCert 36740083 2 [(1709,1), (3583,1)] ⟨p1709, p3583⟩ (by decide +kernel)
private theorem p36924911 : Nat.Prime 36924911 := pockCert 36924911 2 [(335681,1)] p335681 (by decide +kernel)
private theorem p37577899 : Nat.Prime 37577899 := pockCert 37577899 2 [(569,1), (1223,1)] ⟨p569, p1223⟩ (by decide +kernel)
private theorem p38114701 : Nat.Prime 38114701 := pockCert 38114701 2 [(29,1), (337,1)] ⟨p29, p337⟩ (by decide +kernel)
private theorem p39102221 : Nat.Prime 39102221 := pockCert 39102221 2 [(32051,1)] p32051 (by decide +kernel)
private theorem p40155991 : Nat.Prime 40155991 := pockCert 40155991 2 [(59,1), (463,1)] ⟨p59, p463⟩ (by decide +kernel)
private theorem p40203403 : Nat.Prime 40203403 := pockCert 40203403 2 [(17137,1)] p17137 (by decide +kernel)
private theorem p40342849 : Nat.Prime 40342849 := pockCert 40342849 11 [(2,6), (2309,1)] ⟨p2, p2309⟩ (by decide +kernel)
private theorem p41319077 : Nat.Prime 41319077 := pockCert 41319077 2 [(10329769,1)] p10329769 (by decide +kernel)
private theorem p42926363 : Nat.Prime 42926363 := pockCert 42926363 2 [(21463181,1)] p21463181 (by decide +kernel)
private theorem p43302163 : Nat.Prime 43302163 := pockCert 43302163 2 [(14639,1)] p14639 (by decide +kernel)
private theorem p45191749 : Nat.Prime 45191749 := pockCert 45191749 2 [(233,1), (2309,1)] ⟨p233, p2309⟩ (by decide +kernel)
private theorem p45920851 : Nat.Prime 45920851 := pockCert 45920851 2 [(306139,1)] p306139 (by decide +kernel)
private theorem p46176803 : Nat.Prime 46176803 := pockCert 46176803 2 [(67,1), (2591,1)] ⟨p67, p2591⟩ (by decide +kernel)
private theorem p47054219 : Nat.Prime 47054219 := pockCert 47054219 2 [(389,1), (1951,1)] ⟨p389, p1951⟩ (by decide +kernel)
private theorem p47234477 : Nat.Prime 47234477 := pockCert 47234477 2 [(2659,1), (4441,1)] ⟨p2659, p4441⟩ (by decide +kernel)
private theorem p47700319 : Nat.Prime 47700319 := pockCert 47700319 2 [(150001,1)] p150001 (by decide +kernel)
private theorem p47863433 : Nat.Prime 47863433 := pockCert 47863433 2 [(18523,1)] p18523 (by decide +kernel)
private theorem p48171833 : Nat.Prime 48171833 := pockCert 48171833 2 [(6021479,1)] p6021479 (by decide +kernel)
private theorem p48255643 : Nat.Prime 48255643 := pockCert 48255643 2 [(317,1), (2819,1)] ⟨p317, p2819⟩ (by decide +kernel)
private theorem p49074673 : Nat.Prime 49074673 := pockCert 49074673 2 [(1022389,1)] p1022389 (by decide +kernel)
private theorem p49261907 : Nat.Prime 49261907 := pockCert 49261907 2 [(613,1), (1747,1)] ⟨p613, p1747⟩ (by decide +kernel)
private theorem p49753027 : Nat.Prime 49753027 := pockCert 49753027 2 [(2764057,1)] p2764057 (by decide +kernel)
private theorem p49761953 : Nat.Prime 49761953 := pockCert 49761953 2 [(1555061,1)] p1555061 (by decide +kernel)
private theorem p49762847 : Nat.Prime 49762847 := pockCert 49762847 2 [(154543,1)] p154543 (by decide +kernel)
private theorem p50639087 : Nat.Prime 50639087 := pockCert 50639087 2 [(25319543,1)] p25319543 (by decide +kernel)
private theorem p50903533 : Nat.Prime 50903533 := pockCert 50903533 2 [(8893,1)] p8893 (by decide +kernel)
private theorem p51368927 : Nat.Prime 51368927 := pockCert 51368927 2 [(51679,1)] p51679 (by decide +kernel)
private theorem p52437001 : Nat.Prime 52437001 := pockCert 52437001 2 [(5,3), (227,1)] ⟨p5, p227⟩ (by decide +kernel)
private theorem p53412617 : Nat.Prime 53412617 := pockCert 53412617 2 [(61253,1)] p61253 (by decide +kernel)
private theorem p53429723 : Nat.Prime 53429723 := pockCert 53429723 2 [(293,1), (1249,1)] ⟨p293, p1249⟩ (by decide +kernel)
private theorem p55645739 : Nat.Prime 55645739 := pockCert 55645739 2 [(33889,1)] p33889 (by decide +kernel)
private theorem p56717207 : Nat.Prime 56717207 := pockCert 56717207 2 [(44519,1)] p44519 (by decide +kernel)
private theorem p58380701 : Nat.Prime 58380701 := pockCert 58380701 2 [(83401,1)] p83401 (by decide +kernel)
private theorem p58865879 : Nat.Prime 58865879 := pockCert 58865879 2 [(1279693,1)] p1279693 (by decide +kernel)
private theorem p60193597 : Nat.Prime 60193597 := pockCert 60193597 2 [(264007,1)] p264007 (by decide +kernel)
private theorem p60207023 : Nat.Prime 60207023 := pockCert 60207023 2 [(109,1), (151,1)] ⟨p109, p151⟩ (by decide +kernel)
private theorem p61291883 : Nat.Prime 61291883 := pockCert 61291883 2 [(467,1), (479,1)] ⟨p467, p479⟩ (by decide +kernel)
private theorem p62823401 : Nat.Prime 62823401 := pockCert 62823401 2 [(314117,1)] p314117 (by decide +kernel)
private theorem p64218953 : Nat.Prime 64218953 := pockCert 64218953 2 [(26669,1)] p26669 (by decide +kernel)
private theorem p64220479 : Nat.Prime 64220479 := pockCert 64220479 2 [(218437,1)] p218437 (by decide +kernel)
private theorem p65884051 : Nat.Prime 65884051 := pockCert 65884051 2 [(37,1), (1319,1)] ⟨p37, p1319⟩ (by decide +kernel)
private theorem p65955803 : Nat.Prime 65955803 := pockCert 65955803 2 [(2,1), (11,1), (19,1), (29,1)] ⟨p2, p11, p19, p29⟩ (by decide +kernel)
private theorem p66399209 : Nat.Prime 66399209 := pockCert 66399209 2 [(9421,1)] p9421 (by decide +kernel)
private theorem p68201039 : Nat.Prime 68201039 := pockCert 68201039 2 [(103,1), (4663,1)] ⟨p103, p4663⟩ (by decide +kernel)
private theorem p70064507 : Nat.Prime 70064507 := pockCert 70064507 2 [(593767,1)] p593767 (by decide +kernel)
private theorem p70520459 : Nat.Prime 70520459 := pockCert 70520459 2 [(251,1), (2381,1)] ⟨p251, p2381⟩ (by decide +kernel)
private theorem p70950287 : Nat.Prime 70950287 := pockCert 70950287 2 [(11,4)] p11 (by decide +kernel)
private theorem p71567519 : Nat.Prime 71567519 := pockCert 71567519 2 [(61,1), (3137,1)] ⟨p61, p3137⟩ (by decide +kernel)
private theorem p71689403 : Nat.Prime 71689403 := pockCert 71689403 2 [(9013,1)] p9013 (by decide +kernel)
private theorem p72370009 : Nat.Prime 72370009 := pockCert 72370009 2 [(271,1), (3709,1)] ⟨p271, p3709⟩ (by decide +kernel)
private theorem p72540973 : Nat.Prime 72540973 := pockCert 72540973 2 [(7,2), (41,1), (59,1)] ⟨p7, p41, p59⟩ (by decide +kernel)
private theorem p73030609 : Nat.Prime 73030609 := pockCert 73030609 2 [(53,1), (1367,1)] ⟨p53, p1367⟩ (by decide +kernel)
private theorem p74318813 : Nat.Prime 74318813 := pockCert 74318813 2 [(277309,1)] p277309 (by decide +kernel)
private theorem p76516513 : Nat.Prime 76516513 := pockCert 76516513 2 [(269,1), (2963,1)] ⟨p269, p2963⟩ (by decide +kernel)
private theorem p79086043 : Nat.Prime 79086043 := pockCert 79086043 2 [(627667,1)] p627667 (by decide +kernel)
private theorem p80314313 : Nat.Prime 80314313 := pockCert 80314313 3 [(2,3), (13,1), (89,1)] ⟨p2, p13, p89⟩ (by decide +kernel)
private theorem p84545849 : Nat.Prime 84545849 := pockCert 84545849 2 [(24407,1)] p24407 (by decide +kernel)
private theorem p86312521 : Nat.Prime 86312521 := pockCert 86312521 2 [(7,3), (233,1)] ⟨p7, p233⟩ (by decide +kernel)
private theorem p86339569 : Nat.Prime 86339569 := pockCert 86339569 2 [(36709,1)] p36709 (by decide +kernel)
private theorem p89569691 : Nat.Prime 89569691 := pockCert 89569691 2 [(44123,1)] p44123 (by decide +kernel)
private theorem p91045579 : Nat.Prime 91045579 := pockCert 91045579 2 [(1167251,1)] p1167251 (by decide +kernel)
private theorem p92350771 : Nat.Prime 92350771 := pockCert 92350771 2 [(65497,1)] p65497 (by decide +kernel)
private theorem p103680719 : Nat.Prime 103680719 := pockCert 103680719 2 [(30839,1)] p30839 (by decide +kernel)
private theorem p107037113 : Nat.Prime 107037113 := pockCert 107037113 2 [(147029,1)] p147029 (by decide +kernel)
private theorem p108216593 : Nat.Prime 108216593 := pockCert 108216593 2 [(55897,1)] p55897 (by decide +kernel)
private theorem p111791419 : Nat.Prime 111791419 := pockCert 111791419 2 [(18631903,1)] p18631903 (by decide +kernel)
private theorem p112164557 : Nat.Prime 112164557 := pockCert 112164557 2 [(2,2), (7,1), (479,1)] ⟨p2, p7, p479⟩ (by decide +kernel)
private theorem p112359193 : Nat.Prime 112359193 := pockCert 112359193 2 [(425603,1)] p425603 (by decide +kernel)
private theorem p118718693 : Nat.Prime 118718693 := pockCert 118718693 2 [(547,1), (1871,1)] ⟨p547, p1871⟩ (by decide +kernel)
private theorem p119896267 : Nat.Prime 119896267 := pockCert 119896267 2 [(173,1), (569,1)] ⟨p173, p569⟩ (by decide +kernel)
private theorem p129133909 : Nat.Prime 129133909 := pockCert 129133909 2 [(811,1), (4423,1)] ⟨p811, p4423⟩ (by decide +kernel)
private theorem p129888809 : Nat.Prime 129888809 := pockCert 129888809 2 [(331349,1)] p331349 (by decide +kernel)
private theorem p130632217 : Nat.Prime 130632217 := pockCert 130632217 2 [(17,1), (2239,1)] ⟨p17, p2239⟩ (by decide +kernel)
private theorem p134724011 : Nat.Prime 134724011 := pockCert 134724011 2 [(13472401,1)] p13472401 (by decide +kernel)
private theorem p135956543 : Nat.Prime 135956543 := pockCert 135956543 2 [(499,1), (5923,1)] ⟨p499, p5923⟩ (by decide +kernel)
private theorem p137210599 : Nat.Prime 137210599 := pockCert 137210599 2 [(120997,1)] p120997 (by decide +kernel)
private theorem p140404021 : Nat.Prime 140404021 := pockCert 140404021 2 [(179,1), (769,1)] ⟨p179, p769⟩ (by decide +kernel)
private theorem p141011509 : Nat.Prime 141011509 := pockCert 141011509 2 [(313,1), (3413,1)] ⟨p313, p3413⟩ (by decide +kernel)
private theorem p144508583 : Nat.Prime 144508583 := pockCert 144508583 2 [(271,1), (4519,1)] ⟨p271, p4519⟩ (by decide +kernel)
private theorem p146100511 : Nat.Prime 146100511 := pockCert 146100511 2 [(180371,1)] p180371 (by decide +kernel)
private theorem p148224773 : Nat.Prime 148224773 := pockCert 148224773 2 [(193,1), (1901,1)] ⟨p193, p1901⟩ (by decide +kernel)
private theorem p150952649 : Nat.Prime 150952649 := pockCert 150952649 2 [(191,1), (1283,1)] ⟨p191, p1283⟩ (by decide +kernel)
private theorem p151412143 : Nat.Prime 151412143 := pockCert 151412143 2 [(3605051,1)] p3605051 (by decide +kernel)
private theorem p153068857 : Nat.Prime 153068857 := pockCert 153068857 2 [(1559,1), (4091,1)] ⟨p1559, p4091⟩ (by decide +kernel)
private theorem p160016299 : Nat.Prime 160016299 := pockCert 160016299 2 [(13,3), (199,1)] ⟨p13, p199⟩ (by decide +kernel)
private theorem p166827371 : Nat.Prime 166827371 := pockCert 166827371 2 [(16682737,1)] p16682737 (by decide +kernel)
private theorem p168385447 : Nat.Prime 168385447 := pockCert 168385447 2 [(71,1), (1187,1)] ⟨p71, p1187⟩ (by decide +kernel)
private theorem p179797643 : Nat.Prime 179797643 := pockCert 179797643 2 [(465797,1)] p465797 (by decide +kernel)
private theorem p185926751 : Nat.Prime 185926751 := pockCert 185926751 19 [(2,1), (5,3), (109,1)] ⟨p2, p5, p109⟩ (by decide +kernel)
private theorem p189016291 : Nat.Prime 189016291 := pockCert 189016291 2 [(2100181,1)] p2100181 (by decide +kernel)
private theorem p189719567 : Nat.Prime 189719567 := pockCert 189719567 2 [(105517,1)] p105517 (by decide +kernel)
private theorem p190640899 : Nat.Prime 190640899 := pockCert 190640899 3 [(2,1), (3,3), (7,1), (41,1)] ⟨p2, p3, p7, p41⟩ (by decide +kernel)
private theorem p195065963 : Nat.Prime 195065963 := pockCert 195065963 2 [(153113,1)] p153113 (by decide +kernel)
private theorem p195379879 : Nat.Prime 195379879 := pockCert 195379879 2 [(1915489,1)] p1915489 (by decide +kernel)
private theorem p199778119 : Nat.Prime 199778119 := pockCert 199778119 12 [(2,1), (3,1), (17,1), (223,1)] ⟨p2, p3, p17, p223⟩ (by decide +kernel)
private theorem p202401341 : Nat.Prime 202401341 := pockCert 202401341 2 [(10120067,1)] p10120067 (by decide +kernel)
private theorem p207263141 : Nat.Prime 207263141 := pockCert 207263141 2 [(211493,1)] p211493 (by decide +kernel)
private theorem p211738447 : Nat.Prime 211738447 := pockCert 211738447 2 [(3229,1), (3643,1)] ⟨p3229, p3643⟩ (by decide +kernel)
private theorem p212547259 : Nat.Prime 212547259 := pockCert 212547259 2 [(153353,1)] p153353 (by decide +kernel)
private theorem p218210743 : Nat.Prime 218210743 := pockCert 218210743 2 [(713107,1)] p713107 (by decide +kernel)
private theorem p218298089 : Nat.Prime 218298089 := pockCert 218298089 2 [(271,1), (5923,1)] ⟨p271, p5923⟩ (by decide +kernel)
private theorem p219644081 : Nat.Prime 219644081 := pockCert 219644081 2 [(161503,1)] p161503 (by decide +kernel)
private theorem p231346741 : Nat.Prime 231346741 := pockCert 231346741 2 [(3855779,1)] p3855779 (by decide +kernel)
private theorem p231526201 : Nat.Prime 231526201 := pockCert 231526201 2 [(385877,1)] p385877 (by decide +kernel)
private theorem p235216909 : Nat.Prime 235216909 := pockCert 235216909 2 [(6533803,1)] p6533803 (by decide +kernel)
private theorem p237908371 : Nat.Prime 237908371 := pockCert 237908371 2 [(103,1), (647,1)] ⟨p103, p647⟩ (by decide +kernel)
private theorem p239754089 : Nat.Prime 239754089 := pockCert 239754089 2 [(4281323,1)] p4281323 (by decide +kernel)
private theorem p244316753 : Nat.Prime 244316753 := pockCert 244316753 2 [(43753,1)] p43753 (by decide +kernel)
private theorem p250268929 : Nat.Prime 250268929 := pockCert 250268929 17 [(2,8), (3581,1)] ⟨p2, p3581⟩ (by decide +kernel)
private theorem p253640479 : Nat.Prime 253640479 := pockCert 253640479 2 [(113,1), (4111,1)] ⟨p113, p4111⟩ (by decide +kernel)
private theorem p259194167 : Nat.Prime 259194167 := pockCert 259194167 2 [(18911,1)] p18911 (by decide +kernel)
private theorem p261467053 : Nat.Prime 261467053 := pockCert 261467053 2 [(282973,1)] p282973 (by decide +kernel)
private theorem p273605329 : Nat.Prime 273605329 := pockCert 273605329 2 [(1900037,1)] p1900037 (by decide +kernel)
private theorem p273911863 : Nat.Prime 273911863 := pockCert 273911863 2 [(421,1), (2213,1)] ⟨p421, p2213⟩ (by decide +kernel)
private theorem p279979123 : Nat.Prime 279979123 := pockCert 279979123 2 [(2,1), (3,1), (3643,1)] ⟨p2, p3, p3643⟩ (by decide +kernel)
private theorem p280363553 : Nat.Prime 280363553 := pockCert 280363553 2 [(191,1), (6553,1)] ⟨p191, p6553⟩ (by decide +kernel)
private theorem p284792111 : Nat.Prime 284792111 := pockCert 284792111 2 [(118171,1)] p118171 (by decide +kernel)
private theorem p287984833 : Nat.Prime 287984833 := pockCert 287984833 2 [(1499921,1)] p1499921 (by decide +kernel)
private theorem p299496503 : Nat.Prime 299496503 := pockCert 299496503 2 [(3186133,1)] p3186133 (by decide +kernel)
private theorem p302904841 : Nat.Prime 302904841 := pockCert 302904841 2 [(18979,1)] p18979 (by decide +kernel)
private theorem p304239083 : Nat.Prime 304239083 := pockCert 304239083 2 [(21731363,1)] p21731363 (by decide +kernel)
private theorem p305525117 : Nat.Prime 305525117 := pockCert 305525117 2 [(2,2), (13,1), (709,1)] ⟨p2, p13, p709⟩ (by decide +kernel)
private theorem p308068121 : Nat.Prime 308068121 := pockCert 308068121 2 [(79399,1)] p79399 (by decide +kernel)
private theorem p313617943 : Nat.Prime 313617943 := pockCert 313617943 2 [(1583929,1)] p1583929 (by decide +kernel)
private theorem p316147217 : Nat.Prime 316147217 := pockCert 316147217 3 [(2,4), (7,3), (11,1)] ⟨p2, p7, p11⟩ (by decide +kernel)
private theorem p320475703 : Nat.Prime 320475703 := pockCert 320475703 2 [(53412617,1)] p53412617 (by decide +kernel)
private theorem p321928639 : Nat.Prime 321928639 := pockCert 321928639 2 [(113,1), (313,1)] ⟨p113, p313⟩ (by decide +kernel)
private theorem p323665981 : Nat.Prime 323665981 := pockCert 323665981 2 [(653,1), (751,1)] ⟨p653, p751⟩ (by decide +kernel)
private theorem p323846023 : Nat.Prime 323846023 := pockCert 323846023 2 [(28097,1)] p28097 (by decide +kernel)
private theorem p324216337 : Nat.Prime 324216337 := pockCert 324216337 2 [(28027,1)] p28027 (by decide +kernel)
private theorem p324463063 : Nat.Prime 324463063 := pockCert 324463063 2 [(151,1), (4651,1)] ⟨p151, p4651⟩ (by decide +kernel)
private theorem p335333189 : Nat.Prime 335333189 := pockCert 335333189 2 [(2,2), (11117,1)] ⟨p2, p11117⟩ (by decide +kernel)
private theorem p339685067 : Nat.Prime 339685067 := pockCert 339685067 2 [(411241,1)] p411241 (by decide +kernel)
private theorem p358333957 : Nat.Prime 358333957 := pockCert 358333957 3 [(3,4), (971,1)] ⟨p3, p971⟩ (by decide +kernel)
private theorem p373900157 : Nat.Prime 373900157 := pockCert 373900157 2 [(325697,1)] p325697 (by decide +kernel)
private theorem p383915809 : Nat.Prime 383915809 := pockCert 383915809 2 [(444347,1)] p444347 (by decide +kernel)
private theorem p384090137 : Nat.Prime 384090137 := pockCert 384090137 2 [(347,1), (1667,1)] ⟨p347, p1667⟩ (by decide +kernel)
private theorem p400514473 : Nat.Prime 400514473 := pockCert 400514473 2 [(34127,1)] p34127 (by decide +kernel)
private theorem p406623991 : Nat.Prime 406623991 := pockCert 406623991 2 [(13554133,1)] p13554133 (by decide +kernel)
private theorem p413045179 : Nat.Prime 413045179 := pockCert 413045179 2 [(31,1), (1061,1)] ⟨p31, p1061⟩ (by decide +kernel)
private theorem p418141109 : Nat.Prime 418141109 := pockCert 418141109 2 [(193943,1)] p193943 (by decide +kernel)
private theorem p443301377 : Nat.Prime 443301377 := pockCert 443301377 3 [(2,9), (691,1)] ⟨p2, p691⟩ (by decide +kernel)
private theorem p486634177 : Nat.Prime 486634177 := pockCert 486634177 2 [(40231,1)] p40231 (by decide +kernel)
private theorem p487763077 : Nat.Prime 487763077 := pockCert 487763077 2 [(2,2), (3,1), (61,1), (89,1)] ⟨p2, p3, p61, p89⟩ (by decide +kernel)
private theorem p496437223 : Nat.Prime 496437223 := pockCert 496437223 2 [(314599,1)] p314599 (by decide +kernel)
private theorem p505212131 : Nat.Prime 505212131 := pockCert 505212131 2 [(71257,1)] p71257 (by decide +kernel)
private theorem p506718577 : Nat.Prime 506718577 := pockCert 506718577 2 [(38669,1)] p38669 (by decide +kernel)
private theorem p513591107 : Nat.Prime 513591107 := pockCert 513591107 2 [(643,1), (967,1)] ⟨p643, p967⟩ (by decide +kernel)
private theorem p515803577 : Nat.Prime 515803577 := pockCert 515803577 2 [(1499429,1)] p1499429 (by decide +kernel)
private theorem p524070493 : Nat.Prime 524070493 := pockCert 524070493 2 [(47,1), (4969,1)] ⟨p47, p4969⟩ (by decide +kernel)
private theorem p541337339 : Nat.Prime 541337339 := pockCert 541337339 2 [(23,2), (89,1)] ⟨p23, p89⟩ (by decide +kernel)
private theorem p547788931 : Nat.Prime 547788931 := pockCert 547788931 2 [(173,1), (353,1)] ⟨p173, p353⟩ (by decide +kernel)
private theorem p553628293 : Nat.Prime 553628293 := pockCert 553628293 2 [(6590813,1)] p6590813 (by decide +kernel)
private theorem p590062351 : Nat.Prime 590062351 := pockCert 590062351 2 [(149,1), (1553,1)] ⟨p149, p1553⟩ (by decide +kernel)
private theorem p597911101 : Nat.Prime 597911101 := pockCert 597911101 2 [(1993037,1)] p1993037 (by decide +kernel)
private theorem p598993007 : Nat.Prime 598993007 := pockCert 598993007 2 [(299496503,1)] p299496503 (by decide +kernel)
private theorem p600150671 : Nat.Prime 600150671 := pockCert 600150671 3 [(5,1), (7,1), (769,1)] ⟨p5, p7, p769⟩ (by decide +kernel)
private theorem p609262067 : Nat.Prime 609262067 := pockCert 609262067 2 [(406717,1)] p406717 (by decide +kernel)
private theorem p612655717 : Nat.Prime 612655717 := pockCert 612655717 5 [(2,2), (3,1), (47,1), (113,1)] ⟨p2, p3, p47, p113⟩ (by decide +kernel)
private theorem p616136243 : Nat.Prime 616136243 := pockCert 616136243 2 [(308068121,1)] p308068121 (by decide +kernel)
private theorem p624791309 : Nat.Prime 624791309 := pockCert 624791309 2 [(31321,1)] p31321 (by decide +kernel)
private theorem p668656099 : Nat.Prime 668656099 := pockCert 668656099 2 [(3377051,1)] p3377051 (by decide +kernel)
private theorem p673541789 : Nat.Prime 673541789 := pockCert 673541789 2 [(168385447,1)] p168385447 (by decide +kernel)
private theorem p676366793 : Nat.Prime 676366793 := pockCert 676366793 2 [(84545849,1)] p84545849 (by decide +kernel)
private theorem p679092983 : Nat.Prime 679092983 := pockCert 679092983 2 [(19973323,1)] p19973323 (by decide +kernel)
private theorem p694033663 : Nat.Prime 694033663 := pockCert 694033663 2 [(232741,1)] p232741 (by decide +kernel)
private theorem p695506067 : Nat.Prime 695506067 := pockCert 695506067 2 [(157141,1)] p157141 (by decide +kernel)
private theorem p695600471 : Nat.Prime 695600471 := pockCert 695600471 2 [(1480001,1)] p1480001 (by decide +kernel)
private theorem p696719209 : Nat.Prime 696719209 := pockCert 696719209 2 [(1527893,1)] p1527893 (by decide +kernel)
private theorem p723700091 : Nat.Prime 723700091 := pockCert 723700091 2 [(72370009,1)] p72370009 (by decide +kernel)
private theorem p728832409 : Nat.Prime 728832409 := pockCert 728832409 2 [(1047173,1)] p1047173 (by decide +kernel)
private theorem p731885393 : Nat.Prime 731885393 := pockCert 731885393 2 [(284117,1)] p284117 (by decide +kernel)
private theorem p741940663 : Nat.Prime 741940663 := pockCert 741940663 2 [(2875739,1)] p2875739 (by decide +kernel)
private theorem p760071971 : Nat.Prime 760071971 := pockCert 760071971 2 [(10858171,1)] p10858171 (by decide +kernel)
private theorem p763443277 : Nat.Prime 763443277 := pockCert 763443277 2 [(3742369,1)] p3742369 (by decide +kernel)
private theorem p775611491 : Nat.Prime 775611491 := pockCert 775611491 2 [(60737,1)] p60737 (by decide +kernel)
private theorem p780195067 : Nat.Prime 780195067 := pockCert 780195067 2 [(18576073,1)] p18576073 (by decide +kernel)
private theorem p796891243 : Nat.Prime 796891243 := pockCert 796891243 2 [(32323,1)] p32323 (by decide +kernel)
private theorem p823123039 : Nat.Prime 823123039 := pockCert 823123039 2 [(229027,1)] p229027 (by decide +kernel)
private theorem p823422077 : Nat.Prime 823422077 := pockCert 823422077 2 [(2,2), (19,1), (479,1)] ⟨p2, p19, p479⟩ (by decide +kernel)
private theorem p842726221 : Nat.Prime 842726221 := pockCert 842726221 2 [(2006491,1)] p2006491 (by decide +kernel)
private theorem p869094311 : Nat.Prime 869094311 := pockCert 869094311 2 [(5,1), (7,1), (2389,1)] ⟨p5, p7, p2389⟩ (by decide +kernel)
private theorem p885514109 : Nat.Prime 885514109 := pockCert 885514109 2 [(1147039,1)] p1147039 (by decide +kernel)
private theorem p887762597 : Nat.Prime 887762597 := pockCert 887762597 2 [(67,2), (1009,1)] ⟨p67, p1009⟩ (by decide +kernel)
private theorem p891030977 : Nat.Prime 891030977 := pockCert 891030977 2 [(89,1), (14221,1)] ⟨p89, p14221⟩ (by decide +kernel)
private theorem p913772269 : Nat.Prime 913772269 := pockCert 913772269 2 [(132893,1)] p132893 (by decide +kernel)
private theorem p915733471 : Nat.Prime 915733471 := pockCert 915733471 2 [(337,1), (1709,1)] ⟨p337, p1709⟩ (by decide +kernel)
private theorem p921314249 : Nat.Prime 921314249 := pockCert 921314249 2 [(313,1), (1399,1)] ⟨p313, p1399⟩ (by decide +kernel)
private theorem p963593803 : Nat.Prime 963593803 := pockCert 963593803 2 [(277373,1)] p277373 (by decide +kernel)
private theorem p968744713 : Nat.Prime 968744713 := pockCert 968744713 2 [(3104951,1)] p3104951 (by decide +kernel)
private theorem p1008450613 : Nat.Prime 1008450613 := pockCert 1008450613 2 [(19,2), (127,1)] ⟨p19, p127⟩ (by decide +kernel)
private theorem p1010424263 : Nat.Prime 1010424263 := pockCert 1010424263 2 [(505212131,1)] p505212131 (by decide +kernel)
private theorem p1060045009 : Nat.Prime 1060045009 := pockCert 1060045009 2 [(2007661,1)] p2007661 (by decide +kernel)
private theorem p1115376781 : Nat.Prime 1115376781 := pockCert 1115376781 2 [(733,1), (3623,1)] ⟨p733, p3623⟩ (by decide +kernel)
private theorem p1147995319 : Nat.Prime 1147995319 := pockCert 1147995319 2 [(1267103,1)] p1267103 (by decide +kernel)
private theorem p1151901461 : Nat.Prime 1151901461 := pockCert 1151901461 2 [(1986037,1)] p1986037 (by decide +kernel)
private theorem p1152251293 : Nat.Prime 1152251293 := pockCert 1152251293 2 [(141833,1)] p141833 (by decide +kernel)
private theorem p1167230443 : Nat.Prime 1167230443 := pockCert 1167230443 2 [(646307,1)] p646307 (by decide +kernel)
private theorem p1178524559 : Nat.Prime 1178524559 := pockCert 1178524559 2 [(336529,1)] p336529 (by decide +kernel)
private theorem p1183645303 : Nat.Prime 1183645303 := pockCert 1183645303 2 [(28182031,1)] p28182031 (by decide +kernel)
private theorem p1215794087 : Nat.Prime 1215794087 := pockCert 1215794087 2 [(1249,1), (1291,1)] ⟨p1249, p1291⟩ (by decide +kernel)
private theorem p1223370079 : Nat.Prime 1223370079 := pockCert 1223370079 2 [(29127859,1)] p29127859 (by decide +kernel)
private theorem p1235515331 : Nat.Prime 1235515331 := pockCert 1235515331 2 [(333023,1)] p333023 (by decide +kernel)
private theorem p1283696467 : Nat.Prime 1283696467 := pockCert 1283696467 2 [(162947,1)] p162947 (by decide +kernel)
private theorem p1284034397 : Nat.Prime 1284034397 := pockCert 1284034397 2 [(3309367,1)] p3309367 (by decide +kernel)
private theorem p1322359553 : Nat.Prime 1322359553 := pockCert 1322359553 3 [(2,8), (17,1), (41,1)] ⟨p2, p17, p41⟩ (by decide +kernel)
private theorem p1435605491 : Nat.Prime 1435605491 := pockCert 1435605491 2 [(2,1), (5,1), (11,1), (23,2)] ⟨p2, p5, p11, p23⟩ (by decide +kernel)
private theorem p1475896013 : Nat.Prime 1475896013 := pockCert 1475896013 2 [(1123,1), (4159,1)] ⟨p1123, p4159⟩ (by decide +kernel)
private theorem p1478463113 : Nat.Prime 1478463113 := pockCert 1478463113 2 [(1389533,1)] p1389533 (by decide +kernel)
private theorem p1487414009 : Nat.Prime 1487414009 := pockCert 1487414009 2 [(185926751,1)] p185926751 (by decide +kernel)
private theorem p1550581531 : Nat.Prime 1550581531 := pockCert 1550581531 7 [(2,1), (3,1), (5,1), (1523,1)] ⟨p2, p3, p5, p1523⟩ (by decide +kernel)
private theorem p1555570321 : Nat.Prime 1555570321 := pockCert 1555570321 2 [(6481543,1)] p6481543 (by decide +kernel)
private theorem p1636006843 : Nat.Prime 1636006843 := pockCert 1636006843 2 [(71963,1)] p71963 (by decide +kernel)
private theorem p1666768189 : Nat.Prime 1666768189 := pockCert 1666768189 2 [(2,2), (12269,1)] ⟨p2, p12269⟩ (by decide +kernel)
private theorem p1683363287 : Nat.Prime 1683363287 := pockCert 1683363287 2 [(76516513,1)] p76516513 (by decide +kernel)
private theorem p1730262671 : Nat.Prime 1730262671 := pockCert 1730262671 2 [(1489,1), (4007,1)] ⟨p1489, p4007⟩ (by decide +kernel)
private theorem p1776700907 : Nat.Prime 1776700907 := pockCert 1776700907 2 [(161783,1)] p161783 (by decide +kernel)
private theorem p1791430309 : Nat.Prime 1791430309 := pockCert 1791430309 2 [(49761953,1)] p49761953 (by decide +kernel)
private theorem p1830699833 : Nat.Prime 1830699833 := pockCert 1830699833 2 [(62201,1)] p62201 (by decide +kernel)
private theorem p1858490363 : Nat.Prime 1858490363 := pockCert 1858490363 2 [(31,1), (3019,1)] ⟨p31, p3019⟩ (by decide +kernel)
private theorem p1883708129 : Nat.Prime 1883708129 := pockCert 1883708129 2 [(58865879,1)] p58865879 (by decide +kernel)
private theorem p1913945881 : Nat.Prime 1913945881 := pockCert 1913945881 2 [(7,2), (127,1), (233,1)] ⟨p7, p127, p233⟩ (by decide +kernel)
private theorem p1918215557 : Nat.Prime 1918215557 := pockCert 1918215557 2 [(181,1), (887,1)] ⟨p181, p887⟩ (by decide +kernel)
private theorem p1947056479 : Nat.Prime 1947056479 := pockCert 1947056479 2 [(60217,1)] p60217 (by decide +kernel)
private theorem p1979126923 : Nat.Prime 1979126923 := pockCert 1979126923 2 [(84211,1)] p84211 (by decide +kernel)
private theorem p2087104391 : Nat.Prime 2087104391 := pockCert 2087104391 2 [(141307,1)] p141307 (by decide +kernel)
private theorem p2090034367 : Nat.Prime 2090034367 := pockCert 2090034367 2 [(2927219,1)] p2927219 (by decide +kernel)
private theorem p2282873479 : Nat.Prime 2282873479 := pockCert 2282873479 2 [(141811,1)] p141811 (by decide +kernel)
private theorem p2329011329 : Nat.Prime 2329011329 := pockCert 2329011329 2 [(331,1), (7853,1)] ⟨p331, p7853⟩ (by decide +kernel)
private theorem p2331487733 : Nat.Prime 2331487733 := pockCert 2331487733 2 [(858427,1)] p858427 (by decide +kernel)
private theorem p2339420351 : Nat.Prime 2339420351 := pockCert 2339420351 2 [(309857,1)] p309857 (by decide +kernel)
private theorem p2425032199 : Nat.Prime 2425032199 := pockCert 2425032199 2 [(134724011,1)] p134724011 (by decide +kernel)
private theorem p2444103853 : Nat.Prime 2444103853 := pockCert 2444103853 5 [(2,2), (3,1), (8111,1)] ⟨p2, p3, p8111⟩ (by decide +kernel)
private theorem p2491015829 : Nat.Prime 2491015829 := pockCert 2491015829 2 [(2,2), (7,1), (23,1), (131,1)] ⟨p2, p7, p23, p131⟩ (by decide +kernel)
private theorem p2529488231 : Nat.Prime 2529488231 := pockCert 2529488231 2 [(1611139,1)] p1611139 (by decide +kernel)
private theorem p2531300207 : Nat.Prime 2531300207 := pockCert 2531300207 2 [(195709,1)] p195709 (by decide +kernel)
private theorem p2589723599 : Nat.Prime 2589723599 := pockCert 2589723599 2 [(227,1), (557,1)] ⟨p227, p557⟩ (by decide +kernel)
private theorem p2614750889 : Nat.Prime 2614750889 := pockCert 2614750889 2 [(876257,1)] p876257 (by decide +kernel)
private theorem p2674624397 : Nat.Prime 2674624397 := pockCert 2674624397 2 [(668656099,1)] p668656099 (by decide +kernel)
private theorem p2682994057 : Nat.Prime 2682994057 := pockCert 2682994057 2 [(111791419,1)] p111791419 (by decide +kernel)
private theorem p2739118631 : Nat.Prime 2739118631 := pockCert 2739118631 2 [(273911863,1)] p273911863 (by decide +kernel)
private theorem p2770600757 : Nat.Prime 2770600757 := pockCert 2770600757 2 [(108379,1)] p108379 (by decide +kernel)
private theorem p2871210983 : Nat.Prime 2871210983 := pockCert 2871210983 2 [(1435605491,1)] p1435605491 (by decide +kernel)
private theorem p3018788371 : Nat.Prime 3018788371 := pockCert 3018788371 2 [(83231,1)] p83231 (by decide +kernel)
private theorem p3086686019 : Nat.Prime 3086686019 := pockCert 3086686019 2 [(118718693,1)] p118718693 (by decide +kernel)
private theorem p3094821463 : Nat.Prime 3094821463 := pockCert 3094821463 2 [(515803577,1)] p515803577 (by decide +kernel)
private theorem p3104120867 : Nat.Prime 3104120867 := pockCert 3104120867 2 [(20156629,1)] p20156629 (by decide +kernel)
private theorem p3259217683 : Nat.Prime 3259217683 := pockCert 3259217683 2 [(85369,1)] p85369 (by decide +kernel)
private theorem p3296488361 : Nat.Prime 3296488361 := pockCert 3296488361 2 [(37,1), (43,1), (277,1)] ⟨p37, p43, p277⟩ (by decide +kernel)
private theorem p3311667923 : Nat.Prime 3311667923 := pockCert 3311667923 2 [(2,1), (73,1), (467,1)] ⟨p2, p73, p467⟩ (by decide +kernel)
private theorem p3455817997 : Nat.Prime 3455817997 := pockCert 3455817997 2 [(287984833,1)] p287984833 (by decide +kernel)
private theorem p3497664493 : Nat.Prime 3497664493 := pockCert 3497664493 2 [(1982803,1)] p1982803 (by decide +kernel)
private theorem p3691058947 : Nat.Prime 3691058947 := pockCert 3691058947 2 [(3,1), (107,1), (409,1)] ⟨p3, p107, p409⟩ (by decide +kernel)
private theorem p3703416257 : Nat.Prime 3703416257 := pockCert 3703416257 2 [(1061,1), (54539,1)] ⟨p1061, p54539⟩ (by decide +kernel)
private theorem p3720207947 : Nat.Prime 3720207947 := pockCert 3720207947 2 [(20440703,1)] p20440703 (by decide +kernel)
private theorem p3763349221 : Nat.Prime 3763349221 := pockCert 3763349221 6 [(2,2), (3,1), (5,1), (47,1), (59,1)] ⟨p2, p3, p5, p47, p59⟩ (by decide +kernel)
private theorem p3792255667 : Nat.Prime 3792255667 := pockCert 3792255667 2 [(373327,1)] p373327 (by decide +kernel)
private theorem p3882140831 : Nat.Prime 3882140831 := pockCert 3882140831 2 [(3628169,1)] p3628169 (by decide +kernel)
private theorem p4089443983 : Nat.Prime 4089443983 := pockCert 4089443983 2 [(13,1), (10139,1)] ⟨p13, p10139⟩ (by decide +kernel)
private theorem p4173602827 : Nat.Prime 4173602827 := pockCert 4173602827 2 [(695600471,1)] p695600471 (by decide +kernel)
private theorem p4223559211 : Nat.Prime 4223559211 := pockCert 4223559211 2 [(19,2), (229,1)] ⟨p19, p229⟩ (by decide +kernel)
private theorem p4233225151 : Nat.Prime 4233225151 := pockCert 4233225151 2 [(7,2), (31,1), (563,1)] ⟨p7, p31, p563⟩ (by decide +kernel)
private theorem p4255363267 : Nat.Prime 4255363267 := pockCert 4255363267 2 [(113,1), (2203,1)] ⟨p113, p2203⟩ (by decide +kernel)
private theorem p4642379429 : Nat.Prime 4642379429 := pockCert 4642379429 2 [(2145277,1)] p2145277 (by decide +kernel)
private theorem p5176035041 : Nat.Prime 5176035041 := pockCert 5176035041 3 [(2,5), (5,1), (11,1), (109,1)] ⟨p2, p5, p11, p109⟩ (by decide +kernel)
private theorem p5194377283 : Nat.Prime 5194377283 := pockCert 5194377283 2 [(661,1), (2377,1)] ⟨p661, p2377⟩ (by decide +kernel)
private theorem p5388244079 : Nat.Prime 5388244079 := pockCert 5388244079 2 [(1571,1), (14411,1)] ⟨p1571, p14411⟩ (by decide +kernel)
private theorem p5408697137 : Nat.Prime 5408697137 := pockCert 5408697137 2 [(2024213,1)] p2024213 (by decide +kernel)
private theorem p5498060257 : Nat.Prime 5498060257 := pockCert 5498060257 2 [(1468499,1)] p1468499 (by decide +kernel)
private theorem p5521895107 : Nat.Prime 5521895107 := pockCert 5521895107 2 [(7,1), (13,1), (1949,1)] ⟨p7, p13, p1949⟩ (by decide +kernel)
private theorem p5736200663 : Nat.Prime 5736200663 := pockCert 5736200663 2 [(150952649,1)] p150952649 (by decide +kernel)
private theorem p5780203193 : Nat.Prime 5780203193 := pockCert 5780203193 3 [(2,3), (50857,1)] ⟨p2, p50857⟩ (by decide +kernel)
private theorem p6112894127 : Nat.Prime 6112894127 := pockCert 6112894127 2 [(1427,1), (1531,1)] ⟨p1427, p1531⟩ (by decide +kernel)
private theorem p6182483533 : Nat.Prime 6182483533 := pockCert 6182483533 2 [(3281573,1)] p3281573 (by decide +kernel)
private theorem p6189979171 : Nat.Prime 6189979171 := pockCert 6189979171 2 [(349,1), (1901,1)] ⟨p349, p1901⟩ (by decide +kernel)
private theorem p6586073453 : Nat.Prime 6586073453 := pockCert 6586073453 2 [(235216909,1)] p235216909 (by decide +kernel)
private theorem p6592976723 : Nat.Prime 6592976723 := pockCert 6592976723 2 [(3296488361,1)] p3296488361 (by decide +kernel)
private theorem p6952754489 : Nat.Prime 6952754489 := pockCert 6952754489 2 [(869094311,1)] p869094311 (by decide +kernel)
private theorem p7211118133 : Nat.Prime 7211118133 := pockCert 7211118133 2 [(271,1), (3067,1)] ⟨p271, p3067⟩ (by decide +kernel)
private theorem p7392067117 : Nat.Prime 7392067117 := pockCert 7392067117 2 [(7,1), (19,1), (811,1)] ⟨p7, p19, p811⟩ (by decide +kernel)
private theorem p7798798981 : Nat.Prime 7798798981 := pockCert 7798798981 6 [(2,2), (3,2), (5,1), (7,1), (137,1)] ⟨p2, p3, p5, p7, p137⟩ (by decide +kernel)
private theorem p7853820053 : Nat.Prime 7853820053 := pockCert 7853820053 2 [(223,1), (983,1)] ⟨p223, p983⟩ (by decide +kernel)
private theorem p8489994833 : Nat.Prime 8489994833 := pockCert 8489994833 2 [(679417,1)] p679417 (by decide +kernel)
private theorem p8906098979 : Nat.Prime 8906098979 := pockCert 8906098979 2 [(544183,1)] p544183 (by decide +kernel)
private theorem p9163648579 : Nat.Prime 9163648579 := pockCert 9163648579 2 [(1823,1), (4127,1)] ⟨p1823, p4127⟩ (by decide +kernel)
private theorem p9225051403 : Nat.Prime 9225051403 := pockCert 9225051403 2 [(219644081,1)] p219644081 (by decide +kernel)
private theorem p9416182913 : Nat.Prime 9416182913 := pockCert 9416182913 2 [(826561,1)] p826561 (by decide +kernel)
private theorem p10696234609 : Nat.Prime 10696234609 := pockCert 10696234609 2 [(1258973,1)] p1258973 (by decide +kernel)
private theorem p10823586769 : Nat.Prime 10823586769 := pockCert 10823586769 2 [(8351533,1)] p8351533 (by decide +kernel)
private theorem p11153767811 : Nat.Prime 11153767811 := pockCert 11153767811 2 [(1115376781,1)] p1115376781 (by decide +kernel)
private theorem p11168780057 : Nat.Prime 11168780057 := pockCert 11168780057 3 [(2,3), (31723,1)] ⟨p2, p31723⟩ (by decide +kernel)
private theorem p11320705397 : Nat.Prime 11320705397 := pockCert 11320705397 2 [(7,4), (11,1), (13,1)] ⟨p7, p11, p13⟩ (by decide +kernel)
private theorem p11548444363 : Nat.Prime 11548444363 := pockCert 11548444363 3 [(7,3), (2897,1)] ⟨p7, p2897⟩ (by decide +kernel)
private theorem p12575748719 : Nat.Prime 12575748719 := pockCert 12575748719 2 [(4986419,1)] p4986419 (by decide +kernel)
private theorem p12735444499 : Nat.Prime 12735444499 := pockCert 12735444499 2 [(7,1), (17,2), (89,1)] ⟨p7, p17, p89⟩ (by decide +kernel)
private theorem p12900902953 : Nat.Prime 12900902953 := pockCert 12900902953 2 [(809,1), (4127,1)] ⟨p809, p4127⟩ (by decide +kernel)
private theorem p13320565319 : Nat.Prime 13320565319 := pockCert 13320565319 2 [(991261,1)] p991261 (by decide +kernel)
private theorem p13391378569 : Nat.Prime 13391378569 := pockCert 13391378569 11 [(2,3), (3,3), (1031,1)] ⟨p2, p3, p1031⟩ (by decide +kernel)
private theorem p13827123361 : Nat.Prime 13827123361 := pockCert 13827123361 2 [(53,1), (131,1), (461,1)] ⟨p53, p131, p461⟩ (by decide +kernel)
private theorem p13946389573 : Nat.Prime 13946389573 := pockCert 13946389573 2 [(2,2), (23,1), (2011,1)] ⟨p2, p23, p2011⟩ (by decide +kernel)
private theorem p14010035323 : Nat.Prime 14010035323 := pockCert 14010035323 2 [(1220599,1)] p1220599 (by decide +kernel)
private theorem p14042081293 : Nat.Prime 14042081293 := pockCert 14042081293 2 [(215939,1)] p215939 (by decide +kernel)
private theorem p14066055343 : Nat.Prime 14066055343 := pockCert 14066055343 2 [(233477,1)] p233477 (by decide +kernel)
private theorem p14764235789 : Nat.Prime 14764235789 := pockCert 14764235789 2 [(3691058947,1)] p3691058947 (by decide +kernel)
private theorem p15321155743 : Nat.Prime 15321155743 := pockCert 15321155743 2 [(3,2), (19,1), (1997,1)] ⟨p3, p19, p1997⟩ (by decide +kernel)
private theorem p15540528539 : Nat.Prime 15540528539 := pockCert 15540528539 2 [(1061,1), (8039,1)] ⟨p1061, p8039⟩ (by decide +kernel)
private theorem p16979989667 : Nat.Prime 16979989667 := pockCert 16979989667 2 [(8489994833,1)] p8489994833 (by decide +kernel)
private theorem p17154360077 : Nat.Prime 17154360077 := pockCert 17154360077 2 [(612655717,1)] p612655717 (by decide +kernel)
private theorem p17525721839 : Nat.Prime 17525721839 := pockCert 17525721839 2 [(22411409,1)] p22411409 (by decide +kernel)
private theorem p17812197959 : Nat.Prime 17812197959 := pockCert 17812197959 2 [(8906098979,1)] p8906098979 (by decide +kernel)
private theorem p18588841597 : Nat.Prime 18588841597 := pockCert 18588841597 2 [(19,2), (2341,1)] ⟨p19, p2341⟩ (by decide +kernel)
private theorem p18787886947 : Nat.Prime 18787886947 := pockCert 18787886947 2 [(3,2), (71,1), (523,1)] ⟨p3, p71, p523⟩ (by decide +kernel)
private theorem p21374703263 : Nat.Prime 21374703263 := pockCert 21374703263 2 [(180289,1)] p180289 (by decide +kernel)
private theorem p21405863243 : Nat.Prime 21405863243 := pockCert 21405863243 2 [(17,1), (116741,1)] ⟨p17, p116741⟩ (by decide +kernel)
private theorem p21491783693 : Nat.Prime 21491783693 := pockCert 21491783693 2 [(2,2), (86461,1)] ⟨p2, p86461⟩ (by decide +kernel)
private theorem p21572895101 : Nat.Prime 21572895101 := pockCert 21572895101 2 [(2,2), (5,2), (2707,1)] ⟨p2, p5, p2707⟩ (by decide +kernel)
private theorem p22286285179 : Nat.Prime 22286285179 := pockCert 22286285179 2 [(2118871,1)] p2118871 (by decide +kernel)
private theorem p22301884357 : Nat.Prime 22301884357 := pockCert 22301884357 2 [(1858490363,1)] p1858490363 (by decide +kernel)
private theorem p22389142099 : Nat.Prime 22389142099 := pockCert 22389142099 2 [(47234477,1)] p47234477 (by decide +kernel)
private theorem p22701336949 : Nat.Prime 22701336949 := pockCert 22701336949 2 [(428683,1)] p428683 (by decide +kernel)
private theorem p22828734791 : Nat.Prime 22828734791 := pockCert 22828734791 2 [(2282873479,1)] p2282873479 (by decide +kernel)
private theorem p23084931347 : Nat.Prime 23084931347 := pockCert 23084931347 2 [(16560209,1)] p16560209 (by decide +kernel)
private theorem p23123943287 : Nat.Prime 23123943287 := pockCert 23123943287 2 [(1468933,1)] p1468933 (by decide +kernel)
private theorem p26601432029 : Nat.Prime 26601432029 := pockCert 26601432029 2 [(7548647,1)] p7548647 (by decide +kernel)
private theorem p26641130639 : Nat.Prime 26641130639 := pockCert 26641130639 2 [(13320565319,1)] p13320565319 (by decide +kernel)
private theorem p26842518683 : Nat.Prime 26842518683 := pockCert 26842518683 2 [(7,1), (62927,1)] ⟨p7, p62927⟩ (by decide +kernel)
private theorem p26851488659 : Nat.Prime 26851488659 := pockCert 26851488659 2 [(1580057,1)] p1580057 (by decide +kernel)
private theorem p26855017799 : Nat.Prime 26855017799 := pockCert 26855017799 2 [(1918215557,1)] p1918215557 (by decide +kernel)
private theorem p30917716153 : Nat.Prime 30917716153 := pockCert 30917716153 5 [(2,3), (251,1), (491,1)] ⟨p2, p251, p491⟩ (by decide +kernel)
private theorem p31037191663 : Nat.Prime 31037191663 := pockCert 31037191663 2 [(369253,1)] p369253 (by decide +kernel)
private theorem p34051340647 : Nat.Prime 34051340647 := pockCert 34051340647 7 [(2,1), (3,2), (17,1), (1117,1)] ⟨p2, p3, p17, p1117⟩ (by decide +kernel)
private theorem p34096587277 : Nat.Prime 34096587277 := pockCert 34096587277 2 [(4502983,1)] p4502983 (by decide +kernel)
private theorem p34240925497 : Nat.Prime 34240925497 := pockCert 34240925497 2 [(719,1), (773,1)] ⟨p719, p773⟩ (by decide +kernel)
private theorem p34383571429 : Nat.Prime 34383571429 := pockCert 34383571429 2 [(2,2), (163,1), (307,1)] ⟨p2, p163, p307⟩ (by decide +kernel)
private theorem p34399550257 : Nat.Prime 34399550257 := pockCert 34399550257 5 [(2,4), (3,1), (4649,1)] ⟨p2, p3, p4649⟩ (by decide +kernel)
private theorem p35261781757 : Nat.Prime 35261781757 := pockCert 35261781757 2 [(48171833,1)] p48171833 (by decide +kernel)
private theorem p35287372751 : Nat.Prime 35287372751 := pockCert 35287372751 2 [(284003,1)] p284003 (by decide +kernel)
private theorem p35406754181 : Nat.Prime 35406754181 := pockCert 35406754181 2 [(284483,1)] p284483 (by decide +kernel)
private theorem p42606565681 : Nat.Prime 42606565681 := pockCert 42606565681 2 [(269,1), (3251,1)] ⟨p269, p3251⟩ (by decide +kernel)
private theorem p42637431097 : Nat.Prime 42637431097 := pockCert 42637431097 5 [(2,3), (3,2), (13,1), (23,1), (53,1)] ⟨p2, p3, p13, p23, p53⟩ (by decide +kernel)
private theorem p42918962521 : Nat.Prime 42918962521 := pockCert 42918962521 2 [(467,1), (2957,1)] ⟨p467, p2957⟩ (by decide +kernel)
private theorem p42994678267 : Nat.Prime 42994678267 := pockCert 42994678267 2 [(1988837,1)] p1988837 (by decide +kernel)
private theorem p43050384001 : Nat.Prime 43050384001 := pockCert 43050384001 31 [(2,7), (5,3), (13,2)] ⟨p2, p5, p13⟩ (by decide +kernel)
private theorem p43067128717 : Nat.Prime 43067128717 := pockCert 43067128717 6 [(2,2), (3,2), (29,1), (601,1)] ⟨p2, p3, p29, p601⟩ (by decide +kernel)
private theorem p43405182907 : Nat.Prime 43405182907 := pockCert 43405182907 2 [(439,1), (569,1)] ⟨p439, p569⟩ (by decide +kernel)
private theorem p44650248833 : Nat.Prime 44650248833 := pockCert 44650248833 2 [(2341,1), (3041,1)] ⟨p2341, p3041⟩ (by decide +kernel)
private theorem p44681970089 : Nat.Prime 44681970089 := pockCert 44681970089 2 [(225457,1)] p225457 (by decide +kernel)
private theorem p44901939839 : Nat.Prime 44901939839 := pockCert 44901939839 2 [(5408569,1)] p5408569 (by decide +kernel)
private theorem p45148267679 : Nat.Prime 45148267679 := pockCert 45148267679 2 [(280979,1)] p280979 (by decide +kernel)
private theorem p45199019219 : Nat.Prime 45199019219 := pockCert 45199019219 2 [(19703147,1)] p19703147 (by decide +kernel)
private theorem p45228531653 : Nat.Prime 45228531653 := pockCert 45228531653 2 [(439,1), (2621,1)] ⟨p439, p2621⟩ (by decide +kernel)
private theorem p45342727943 : Nat.Prime 45342727943 := pockCert 45342727943 2 [(23,1), (45343,1)] ⟨p23, p45343⟩ (by decide +kernel)
private theorem p61251949763 : Nat.Prime 61251949763 := pockCert 61251949763 2 [(16403843,1)] p16403843 (by decide +kernel)
private theorem p61296196823 : Nat.Prime 61296196823 := pockCert 61296196823 2 [(9456371,1)] p9456371 (by decide +kernel)
private theorem p61386659021 : Nat.Prime 61386659021 := pockCert 61386659021 11 [(2,2), (5,1), (33617,1)] ⟨p2, p5, p33617⟩ (by decide +kernel)
private theorem p61775766551 : Nat.Prime 61775766551 := pockCert 61775766551 2 [(1235515331,1)] p1235515331 (by decide +kernel)
private theorem p61899791711 : Nat.Prime 61899791711 := pockCert 61899791711 2 [(6189979171,1)] p6189979171 (by decide +kernel)
private theorem p62091015023 : Nat.Prime 62091015023 := pockCert 62091015023 5 [(2,1), (47,1), (2887,1)] ⟨p2, p47, p2887⟩ (by decide +kernel)
private theorem p62186737271 : Nat.Prime 62186737271 := pockCert 62186737271 2 [(8795861,1)] p8795861 (by decide +kernel)
private theorem p62293826561 : Nat.Prime 62293826561 := pockCert 62293826561 3 [(2,10), (7,1), (101,1)] ⟨p2, p7, p101⟩ (by decide +kernel)
private theorem p70387996219 : Nat.Prime 70387996219 := pockCert 70387996219 2 [(948293,1)] p948293 (by decide +kernel)
private theorem p70710492431 : Nat.Prime 70710492431 := pockCert 70710492431 2 [(856993,1)] p856993 (by decide +kernel)
private theorem p70792102747 : Nat.Prime 70792102747 := pockCert 70792102747 2 [(231346741,1)] p231346741 (by decide +kernel)
private theorem p70849357567 : Nat.Prime 70849357567 := pockCert 70849357567 2 [(13,1), (67,1), (1163,1)] ⟨p13, p67, p1163⟩ (by decide +kernel)
private theorem p71174904187 : Nat.Prime 71174904187 := pockCert 71174904187 2 [(4824109,1)] p4824109 (by decide +kernel)
private theorem p71272264177 : Nat.Prime 71272264177 := pockCert 71272264177 2 [(3,4), (241,1), (433,1)] ⟨p3, p241, p433⟩ (by decide +kernel)
private theorem p71294741317 : Nat.Prime 71294741317 := pockCert 71294741317 2 [(27128897,1)] p27128897 (by decide +kernel)
private theorem p89431372531 : Nat.Prime 89431372531 := pockCert 89431372531 5 [(3,2), (5,1), (27551,1)] ⟨p3, p5, p27551⟩ (by decide +kernel)
private theorem p89695576951 : Nat.Prime 89695576951 := pockCert 89695576951 5 [(5,2), (7,1), (43,1), (79,1)] ⟨p5, p7, p43, p79⟩ (by decide +kernel)
private theorem p89861354521 : Nat.Prime 89861354521 := pockCert 89861354521 2 [(397687,1)] p397687 (by decide +kernel)
private theorem p90141128743 : Nat.Prime 90141128743 := pockCert 90141128743 2 [(701,1), (947,1)] ⟨p701, p947⟩ (by decide +kernel)
private theorem p90227600173 : Nat.Prime 90227600173 := pockCert 90227600173 2 [(3,2), (269,1), (823,1)] ⟨p3, p269, p823⟩ (by decide +kernel)
private theorem p90234574021 : Nat.Prime 90234574021 := pockCert 90234574021 2 [(3,3), (24907,1)] ⟨p3, p24907⟩ (by decide +kernel)
private theorem p90458876971 : Nat.Prime 90458876971 := pockCert 90458876971 3 [(7,2), (229,1), (479,1)] ⟨p7, p229, p479⟩ (by decide +kernel)
private theorem p90804530083 : Nat.Prime 90804530083 := pockCert 90804530083 2 [(2,1), (3,1), (7,1), (17,1), (509,1)] ⟨p2, p3, p7, p17, p509⟩ (by decide +kernel)
private theorem p122872443367 : Nat.Prime 122872443367 := pockCert 122872443367 2 [(367,1), (1801,1)] ⟨p367, p1801⟩ (by decide +kernel)
private theorem p123048365311 : Nat.Prime 123048365311 := pockCert 123048365311 2 [(1984331,1)] p1984331 (by decide +kernel)
private theorem p123223047907 : Nat.Prime 123223047907 := pockCert 123223047907 5 [(3,1), (7,1), (19,1), (23,1), (71,1)] ⟨p3, p7, p19, p23, p71⟩ (by decide +kernel)
private theorem p123604603651 : Nat.Prime 123604603651 := pockCert 123604603651 2 [(3,2), (5,2), (11,2), (113,1)] ⟨p3, p5, p11, p113⟩ (by decide +kernel)
private theorem p123700084747 : Nat.Prime 123700084747 := pockCert 123700084747 2 [(971,1), (4441,1)] ⟨p971, p4441⟩ (by decide +kernel)
private theorem p123716001847 : Nat.Prime 123716001847 := pockCert 123716001847 2 [(3,1), (23,1), (43,1), (241,1)] ⟨p3, p23, p43, p241⟩ (by decide +kernel)
private theorem p123835412737 : Nat.Prime 123835412737 := pockCert 123835412737 5 [(2,8), (2609,1)] ⟨p2, p2609⟩ (by decide +kernel)
private theorem p124271751293 : Nat.Prime 124271751293 := pockCert 124271751293 2 [(13,1), (180379,1)] ⟨p13, p180379⟩ (by decide +kernel)
private theorem p124304283247 : Nat.Prime 124304283247 := pockCert 124304283247 2 [(2833,1), (4649,1)] ⟨p2833, p4649⟩ (by decide +kernel)
private theorem p124656923227 : Nat.Prime 124656923227 := pockCert 124656923227 2 [(2087,1), (2837,1)] ⟨p2087, p2837⟩ (by decide +kernel)
private theorem p124671528571 : Nat.Prime 124671528571 := pockCert 124671528571 2 [(399473,1)] p399473 (by decide +kernel)
private theorem p124743444277 : Nat.Prime 124743444277 := pockCert 124743444277 3 [(11,3), (53,1), (149,1)] ⟨p11, p53, p149⟩ (by decide +kernel)
private theorem p124816754707 : Nat.Prime 124816754707 := pockCert 124816754707 2 [(1487,1), (2803,1)] ⟨p1487, p2803⟩ (by decide +kernel)
private theorem p140169122069 : Nat.Prime 140169122069 := pockCert 140169122069 2 [(3388019,1)] p3388019 (by decide +kernel)
private theorem p140205774713 : Nat.Prime 140205774713 := pockCert 140205774713 2 [(17525721839,1)] p17525721839 (by decide +kernel)
private theorem p140644987949 : Nat.Prime 140644987949 := pockCert 140644987949 2 [(23,1), (283,1), (751,1)] ⟨p23, p283, p751⟩ (by decide +kernel)
private theorem p140692618889 : Nat.Prime 140692618889 := pockCert 140692618889 2 [(1278373,1)] p1278373 (by decide +kernel)
private theorem p140737280219 : Nat.Prime 140737280219 := pockCert 140737280219 2 [(696719209,1)] p696719209 (by decide +kernel)
private theorem p141047127029 : Nat.Prime 141047127029 := pockCert 141047127029 2 [(35261781757,1)] p35261781757 (by decide +kernel)
private theorem p141193230623 : Nat.Prime 141193230623 := pockCert 141193230623 2 [(23,2), (2609,1)] ⟨p23, p2609⟩ (by decide +kernel)
private theorem p141420984863 : Nat.Prime 141420984863 := pockCert 141420984863 2 [(70710492431,1)] p70710492431 (by decide +kernel)
private theorem p141524479709 : Nat.Prime 141524479709 := pockCert 141524479709 2 [(22694753,1)] p22694753 (by decide +kernel)
private theorem p142242020729 : Nat.Prime 142242020729 := pockCert 142242020729 2 [(199778119,1)] p199778119 (by decide +kernel)
private theorem p142361787299 : Nat.Prime 142361787299 := pockCert 142361787299 2 [(3094821463,1)] p3094821463 (by decide +kernel)
private theorem p142497583673 : Nat.Prime 142497583673 := pockCert 142497583673 2 [(17812197959,1)] p17812197959 (by decide +kernel)
private theorem p245030321279 : Nat.Prime 245030321279 := pockCert 245030321279 2 [(2924897,1)] p2924897 (by decide +kernel)
private theorem p245138491889 : Nat.Prime 245138491889 := pockCert 245138491889 2 [(15321155743,1)] p15321155743 (by decide +kernel)
private theorem p245458192547 : Nat.Prime 245458192547 := pockCert 245458192547 2 [(561173,1)] p561173 (by decide +kernel)
private theorem p245487176489 : Nat.Prime 245487176489 := pockCert 245487176489 2 [(15505759,1)] p15505759 (by decide +kernel)
private theorem p245518887377 : Nat.Prime 245518887377 := pockCert 245518887377 2 [(911,1), (1423,1)] ⟨p911, p1423⟩ (by decide +kernel)
private theorem p246272622887 : Nat.Prime 246272622887 := pockCert 246272622887 2 [(271,1), (4217,1)] ⟨p271, p4217⟩ (by decide +kernel)
private theorem p246434181557 : Nat.Prime 246434181557 := pockCert 246434181557 2 [(2,2), (293,1), (643,1)] ⟨p2, p293, p643⟩ (by decide +kernel)
private theorem p246828746147 : Nat.Prime 246828746147 := pockCert 246828746147 2 [(973169,1)] p973169 (by decide +kernel)
private theorem p246924144539 : Nat.Prime 246924144539 := pockCert 246924144539 2 [(2871210983,1)] p2871210983 (by decide +kernel)
private theorem p247091136077 : Nat.Prime 247091136077 := pockCert 247091136077 2 [(13367839,1)] p13367839 (by decide +kernel)
private theorem p247114996619 : Nat.Prime 247114996619 := pockCert 247114996619 2 [(53,1), (21863,1)] ⟨p53, p21863⟩ (by decide +kernel)
private theorem p247889846639 : Nat.Prime 247889846639 := pockCert 247889846639 2 [(2529488231,1)] p2529488231 (by decide +kernel)
private theorem p247998646529 : Nat.Prime 247998646529 := pockCert 247998646529 2 [(968744713,1)] p968744713 (by decide +kernel)
private theorem p248017321679 : Nat.Prime 248017321679 := pockCert 248017321679 3 [(7,1), (210731,1)] ⟨p7, p210731⟩ (by decide +kernel)
private theorem p248535525989 : Nat.Prime 248535525989 := pockCert 248535525989 2 [(293,1), (1889,1)] ⟨p293, p1889⟩ (by decide +kernel)
private theorem p248543502587 : Nat.Prime 248543502587 := pockCert 248543502587 2 [(124271751293,1)] p124271751293 (by decide +kernel)
private theorem p248854689749 : Nat.Prime 248854689749 := pockCert 248854689749 3 [(2,2), (7,1), (107,1), (271,1)] ⟨p2, p7, p107, p271⟩ (by decide +kernel)
private theorem p249402981857 : Nat.Prime 249402981857 := pockCert 249402981857 2 [(18871291,1)] p18871291 (by decide +kernel)
private theorem p249637506497 : Nat.Prime 249637506497 := pockCert 249637506497 2 [(10513709,1)] p10513709 (by decide +kernel)
private theorem p490344321679 : Nat.Prime 490344321679 := pockCert 490344321679 2 [(3,1), (660199,1)] ⟨p3, p660199⟩ (by decide +kernel)
private theorem p490835632123 : Nat.Prime 490835632123 := pockCert 490835632123 2 [(1981589,1)] p1981589 (by decide +kernel)
private theorem p491063045509 : Nat.Prime 491063045509 := pockCert 491063045509 3 [(3,3), (23,1), (2693,1)] ⟨p3, p23, p2693⟩ (by decide +kernel)
private theorem p491975209639 : Nat.Prime 491975209639 := pockCert 491975209639 2 [(103,2), (599,1)] ⟨p103, p599⟩ (by decide +kernel)
private theorem p492014888149 : Nat.Prime 492014888149 := pockCert 492014888149 2 [(2,2), (3,1), (7,1), (17,1), (521,1)] ⟨p2, p3, p7, p17, p521⟩ (by decide +kernel)
private theorem p492176098549 : Nat.Prime 492176098549 := pockCert 492176098549 2 [(1051,1), (4691,1)] ⟨p1051, p4691⟩ (by decide +kernel)
private theorem p492252992809 : Nat.Prime 492252992809 := pockCert 492252992809 11 [(2,3), (3,1), (101,1), (307,1)] ⟨p2, p3, p101, p307⟩ (by decide +kernel)
private theorem p492634080073 : Nat.Prime 492634080073 := pockCert 492634080073 3 [(3,2), (220579,1)] ⟨p3, p220579⟩ (by decide +kernel)
private theorem p493015314793 : Nat.Prime 493015314793 := pockCert 493015314793 5 [(2,3), (3,1), (7,1), (11,1), (13,1), (31,1)] ⟨p2, p3, p7, p11, p13, p31⟩ (by decide +kernel)
private theorem p493359446119 : Nat.Prime 493359446119 := pockCert 493359446119 2 [(7,1), (11,1), (41389,1)] ⟨p7, p11, p41389⟩ (by decide +kernel)
private theorem p493407127459 : Nat.Prime 493407127459 := pockCert 493407127459 3 [(3,5), (6151,1)] ⟨p3, p6151⟩ (by decide +kernel)
private theorem p493849779823 : Nat.Prime 493849779823 := pockCert 493849779823 2 [(3,4), (53,1), (463,1)] ⟨p3, p53, p463⟩ (by decide +kernel)
private theorem p493892018533 : Nat.Prime 493892018533 := pockCert 493892018533 3 [(11,1), (220861,1)] ⟨p11, p220861⟩ (by decide +kernel)
private theorem p494130576913 : Nat.Prime 494130576913 := pockCert 494130576913 10 [(2,4), (3,1), (7,2), (317,1)] ⟨p2, p3, p7, p317⟩ (by decide +kernel)
private theorem p494194202209 : Nat.Prime 494194202209 := pockCert 494194202209 23 [(2,5), (3,2), (7,1), (863,1)] ⟨p2, p3, p7, p863⟩ (by decide +kernel)
private theorem p494361238099 : Nat.Prime 494361238099 := pockCert 494361238099 2 [(2237,1), (3187,1)] ⟨p2237, p3187⟩ (by decide +kernel)
private theorem p494398526749 : Nat.Prime 494398526749 := pockCert 494398526749 2 [(83,1), (163,1), (3271,1)] ⟨p83, p163, p3271⟩ (by decide +kernel)
private theorem p494422392223 : Nat.Prime 494422392223 := pockCert 494422392223 2 [(11,1), (124301,1)] ⟨p11, p124301⟩ (by decide +kernel)
private theorem p494780443453 : Nat.Prime 494780443453 := pockCert 494780443453 2 [(2,2), (3,2), (79,1), (787,1)] ⟨p2, p3, p79, p787⟩ (by decide +kernel)
private theorem p494947578379 : Nat.Prime 494947578379 := pockCert 494947578379 3 [(3,1), (11,1), (17,1), (3547,1)] ⟨p3, p11, p17, p3547⟩ (by decide +kernel)
private theorem p495196840909 : Nat.Prime 495196840909 := pockCert 495196840909 2 [(3,2), (11,1), (25849,1)] ⟨p3, p11, p25849⟩ (by decide +kernel)
private theorem p495300345583 : Nat.Prime 495300345583 := pockCert 495300345583 2 [(1697,1), (2539,1)] ⟨p1697, p2539⟩ (by decide +kernel)
private theorem p495696052063 : Nat.Prime 495696052063 := pockCert 495696052063 2 [(19,1), (163,1), (643,1)] ⟨p19, p163, p643⟩ (by decide +kernel)
private theorem p495903176539 : Nat.Prime 495903176539 := pockCert 495903176539 2 [(11,1), (94847,1)] ⟨p11, p94847⟩ (by decide +kernel)
private theorem p496033149319 : Nat.Prime 496033149319 := pockCert 496033149319 2 [(23,1), (47,1), (883,1)] ⟨p23, p47, p883⟩ (by decide +kernel)
private theorem p496080959683 : Nat.Prime 496080959683 := pockCert 496080959683 2 [(7,3), (11,2), (41,1)] ⟨p7, p11, p41⟩ (by decide +kernel)
private theorem p497154809113 : Nat.Prime 497154809113 := pockCert 497154809113 2 [(1994299,1)] p1994299 (by decide +kernel)
private theorem p497181233959 : Nat.Prime 497181233959 := pockCert 497181233959 2 [(1994357,1)] p1994357 (by decide +kernel)
private theorem p497348773849 : Nat.Prime 497348773849 := pockCert 497348773849 2 [(3463,1), (4877,1)] ⟨p3463, p4877⟩ (by decide +kernel)
private theorem p497537788729 : Nat.Prime 497537788729 := pockCert 497537788729 2 [(31,1), (139,1), (463,1)] ⟨p31, p139, p463⟩ (by decide +kernel)
private theorem p498027199819 : Nat.Prime 498027199819 := pockCert 498027199819 3 [(3,1), (665351,1)] ⟨p3, p665351⟩ (by decide +kernel)
private theorem p498099060229 : Nat.Prime 498099060229 := pockCert 498099060229 2 [(11,1), (19,1), (53,1), (107,1)] ⟨p11, p19, p53, p107⟩ (by decide +kernel)
private theorem p498698098579 : Nat.Prime 498698098579 := pockCert 498698098579 2 [(31,1), (41,1), (4027,1)] ⟨p31, p41, p4027⟩ (by decide +kernel)
private theorem p498903351979 : Nat.Prime 498903351979 := pockCert 498903351979 2 [(23,1), (86861,1)] ⟨p23, p86861⟩ (by decide +kernel)
private theorem p499145615299 : Nat.Prime 499145615299 := pockCert 499145615299 2 [(11,1), (389,1), (467,1)] ⟨p11, p389, p467⟩ (by decide +kernel)
private theorem p499191077443 : Nat.Prime 499191077443 := pockCert 499191077443 2 [(1998379,1)] p1998379 (by decide +kernel)
private theorem p499217556349 : Nat.Prime 499217556349 := pockCert 499217556349 2 [(257,1), (4021,1)] ⟨p257, p4021⟩ (by decide +kernel)
private theorem p980323257713 : Nat.Prime 980323257713 := pockCert 980323257713 2 [(1980227,1)] p1980227 (by decide +kernel)
private theorem p980423261651 : Nat.Prime 980423261651 := pockCert 980423261651 2 [(5,2), (113,1), (701,1)] ⟨p5, p113, p701⟩ (by decide +kernel)
private theorem p981234373043 : Nat.Prime 981234373043 := pockCert 981234373043 2 [(479,1), (3877,1)] ⟨p479, p3877⟩ (by decide +kernel)
private theorem p981485003951 : Nat.Prime 981485003951 := pockCert 981485003951 3 [(5,2), (43,1), (59,1), (71,1)] ⟨p5, p43, p59, p71⟩ (by decide +kernel)
private theorem p982364942021 : Nat.Prime 982364942021 := pockCert 982364942021 2 [(7,1), (11,1), (17,1), (1609,1)] ⟨p7, p11, p17, p1609⟩ (by decide +kernel)
private theorem p983586409961 : Nat.Prime 983586409961 := pockCert 983586409961 2 [(1367,1), (1451,1)] ⟨p1367, p1451⟩ (by decide +kernel)
private theorem p983795682293 : Nat.Prime 983795682293 := pockCert 983795682293 2 [(1983731,1)] p1983731 (by decide +kernel)
private theorem p983816511563 : Nat.Prime 983816511563 := pockCert 983816511563 2 [(1983749,1)] p1983749 (by decide +kernel)
private theorem p983914709663 : Nat.Prime 983914709663 := pockCert 983914709663 2 [(1983851,1)] p1983851 (by decide +kernel)
private theorem p984295645631 : Nat.Prime 984295645631 := pockCert 984295645631 2 [(839,1), (2557,1)] ⟨p839, p2557⟩ (by decide +kernel)
private theorem p984300606221 : Nat.Prime 984300606221 := pockCert 984300606221 2 [(17,1), (71,1), (1459,1)] ⟨p17, p71, p1459⟩ (by decide +kernel)
private theorem p984581395991 : Nat.Prime 984581395991 := pockCert 984581395991 2 [(41,1), (97,1), (499,1)] ⟨p41, p97, p499⟩ (by decide +kernel)
private theorem p984589334093 : Nat.Prime 984589334093 := pockCert 984589334093 2 [(47,1), (149,1), (701,1)] ⟨p47, p149, p701⟩ (by decide +kernel)
private theorem p984649863173 : Nat.Prime 984649863173 := pockCert 984649863173 2 [(31,1), (71,1), (1747,1)] ⟨p31, p71, p1747⟩ (by decide +kernel)
private theorem p984867187823 : Nat.Prime 984867187823 := pockCert 984867187823 2 [(23,2), (67,1), (257,1)] ⟨p23, p67, p257⟩ (by decide +kernel)
private theorem p984898945031 : Nat.Prime 984898945031 := pockCert 984898945031 5 [(7,2), (11,1), (13,1), (347,1)] ⟨p7, p11, p13, p347⟩ (by decide +kernel)
private theorem p985086521483 : Nat.Prime 985086521483 := pockCert 985086521483 2 [(449,1), (4421,1)] ⟨p449, p4421⟩ (by decide +kernel)
private theorem p985565964671 : Nat.Prime 985565964671 := pockCert 985565964671 3 [(5,1), (7,1), (17,1), (47,1), (71,1)] ⟨p5, p7, p17, p47, p71⟩ (by decide +kernel)
private theorem p985796297693 : Nat.Prime 985796297693 := pockCert 985796297693 2 [(19,1), (79,1), (1571,1)] ⟨p19, p79, p1571⟩ (by decide +kernel)
private theorem p985915446023 : Nat.Prime 985915446023 := pockCert 985915446023 2 [(37,1), (173,1), (883,1)] ⟨p37, p173, p883⟩ (by decide +kernel)
private theorem p986158729553 : Nat.Prime 986158729553 := pockCert 986158729553 2 [(1986109,1)] p1986109 (by decide +kernel)
private theorem p986852997323 : Nat.Prime 986852997323 := pockCert 986852997323 2 [(19,1), (53,1), (1973,1)] ⟨p19, p53, p1973⟩ (by decide +kernel)
private theorem p986873858933 : Nat.Prime 986873858933 := pockCert 986873858933 2 [(23,1), (152833,1)] ⟨p23, p152833⟩ (by decide +kernel)
private theorem p987226552853 : Nat.Prime 987226552853 := pockCert 987226552853 2 [(1171,1), (1697,1)] ⟨p1171, p1697⟩ (by decide +kernel)
private theorem p987398451881 : Nat.Prime 987398451881 := pockCert 987398451881 2 [(617,1), (3221,1)] ⟨p617, p3221⟩ (by decide +kernel)
private theorem p987772110623 : Nat.Prime 987772110623 := pockCert 987772110623 2 [(419,1), (593,1), (1319,1)] ⟨p419, p593, p1319⟩ (by decide +kernel)
private theorem p987843670361 : Nat.Prime 987843670361 := pockCert 987843670361 2 [(29,1), (62119,1)] ⟨p29, p62119⟩ (by decide +kernel)
private theorem p988379456843 : Nat.Prime 988379456843 := pockCert 988379456843 2 [(1988347,1)] p1988347 (by decide +kernel)
private theorem p988594209821 : Nat.Prime 988594209821 := pockCert 988594209821 2 [(1988563,1)] p1988563 (by decide +kernel)
private theorem p989402725313 : Nat.Prime 989402725313 := pockCert 989402725313 3 [(2,6), (97,1), (409,1)] ⟨p2, p97, p409⟩ (by decide +kernel)
private theorem p989657381633 : Nat.Prime 989657381633 := pockCert 989657381633 5 [(2,8), (17,1), (29,1), (67,1)] ⟨p2, p17, p29, p67⟩ (by decide +kernel)
private theorem p989692200473 : Nat.Prime 989692200473 := pockCert 989692200473 2 [(97,1), (307,1), (641,1)] ⟨p97, p307, p641⟩ (by decide +kernel)
private theorem p990145896191 : Nat.Prime 990145896191 := pockCert 990145896191 2 [(1990123,1)] p1990123 (by decide +kernel)
private theorem p990787814381 : Nat.Prime 990787814381 := pockCert 990787814381 2 [(563,1), (2473,1)] ⟨p563, p2473⟩ (by decide +kernel)
private theorem p991233796253 : Nat.Prime 991233796253 := pockCert 991233796253 2 [(7,2), (97,1), (1283,1)] ⟨p7, p97, p1283⟩ (by decide +kernel)
private theorem p991380155921 : Nat.Prime 991380155921 := pockCert 991380155921 2 [(7,2), (127,1), (463,1)] ⟨p7, p127, p463⟩ (by decide +kernel)
private theorem p992221684661 : Nat.Prime 992221684661 := pockCert 992221684661 3 [(5,1), (398441,1)] ⟨p5, p398441⟩ (by decide +kernel)
private theorem p992452794071 : Nat.Prime 992452794071 := pockCert 992452794071 2 [(1992437,1)] p1992437 (by decide +kernel)
private theorem p993002783273 : Nat.Prime 993002783273 := pockCert 993002783273 2 [(1231,1), (1619,1)] ⟨p1231, p1619⟩ (by decide +kernel)
private theorem p994034423663 : Nat.Prime 994034423663 := pockCert 994034423663 2 [(7,1), (127,1), (2243,1)] ⟨p7, p127, p2243⟩ (by decide +kernel)
private theorem p994342524473 : Nat.Prime 994342524473 := pockCert 994342524473 2 [(11,1), (181303,1)] ⟨p11, p181303⟩ (by decide +kernel)
private theorem p994401358211 : Nat.Prime 994401358211 := pockCert 994401358211 2 [(503,1), (13121,1)] ⟨p503, p13121⟩ (by decide +kernel)
private theorem p994513047383 : Nat.Prime 994513047383 := pockCert 994513047383 2 [(983,1), (2029,1)] ⟨p983, p2029⟩ (by decide +kernel)
private theorem p994975826483 : Nat.Prime 994975826483 := pockCert 994975826483 2 [(29,1), (181361,1)] ⟨p29, p181361⟩ (by decide +kernel)
private theorem p995614319123 : Nat.Prime 995614319123 := pockCert 995614319123 2 [(1995611,1)] p1995611 (by decide +kernel)
private theorem p997072645493 : Nat.Prime 997072645493 := pockCert 997072645493 2 [(727,1), (1621,1)] ⟨p727, p1621⟩ (by decide +kernel)
private theorem p997227424463 : Nat.Prime 997227424463 := pockCert 997227424463 2 [(881,1), (2267,1)] ⟨p881, p2267⟩ (by decide +kernel)
private theorem p997251391313 : Nat.Prime 997251391313 := pockCert 997251391313 3 [(2,4), (23,1), (2837,1)] ⟨p2, p23, p2837⟩ (by decide +kernel)
private theorem p997416171203 : Nat.Prime 997416171203 := pockCert 997416171203 2 [(11,1), (19,2), (503,1)] ⟨p11, p19, p503⟩ (by decide +kernel)
private theorem p997467105923 : Nat.Prime 997467105923 := pockCert 997467105923 2 [(1997467,1)] p1997467 (by decide +kernel)
private theorem p997562986571 : Nat.Prime 997562986571 := pockCert 997562986571 2 [(59,1), (49939,1)] ⟨p59, p49939⟩ (by decide +kernel)
private theorem p998570011583 : Nat.Prime 998570011583 := pockCert 998570011583 2 [(11,1), (13,1), (17,1), (1747,1)] ⟨p11, p13, p17, p1747⟩ (by decide +kernel)
private theorem p998929786493 : Nat.Prime 998929786493 := pockCert 998929786493 2 [(17,1), (181721,1)] ⟨p17, p181721⟩ (by decide +kernel)
private theorem p1959880243043 : Nat.Prime 1959880243043 := pockCert 1959880243043 2 [(218298089,1)] p218298089 (by decide +kernel)
private theorem p1959886182563 : Nat.Prime 1959886182563 := pockCert 1959886182563 2 [(7,1), (11,1), (37,1), (2531,1)] ⟨p7, p11, p37, p2531⟩ (by decide +kernel)
private theorem p1959902021327 : Nat.Prime 1959902021327 := pockCert 1959902021327 2 [(42606565681,1)] p42606565681 (by decide +kernel)
private theorem p1960062392417 : Nat.Prime 1960062392417 := pockCert 1960062392417 2 [(61251949763,1)] p61251949763 (by decide +kernel)
private theorem p1960092091487 : Nat.Prime 1960092091487 := pockCert 1960092091487 2 [(600150671,1)] p600150671 (by decide +kernel)
private theorem p1960117830863 : Nat.Prime 1960117830863 := pockCert 1960117830863 2 [(400514473,1)] p400514473 (by decide +kernel)
private theorem p1960147530353 : Nat.Prime 1960147530353 := pockCert 1960147530353 2 [(11238347,1)] p11238347 (by decide +kernel)
private theorem p1960171290107 : Nat.Prime 1960171290107 := pockCert 1960171290107 2 [(2444103853,1)] p2444103853 (by decide +kernel)
private theorem p1960181190047 : Nat.Prime 1960181190047 := pockCert 1960181190047 2 [(842726221,1)] p842726221 (by decide +kernel)
private theorem p1960187130023 : Nat.Prime 1960187130023 := pockCert 1960187130023 2 [(590062351,1)] p590062351 (by decide +kernel)
private theorem p1960210890017 : Nat.Prime 1960210890017 := pockCert 1960210890017 2 [(4545269,1)] p4545269 (by decide +kernel)
private theorem p1960242570233 : Nat.Prime 1960242570233 := pockCert 1960242570233 2 [(245030321279,1)] p245030321279 (by decide +kernel)
private theorem p1960377214007 : Nat.Prime 1960377214007 := pockCert 1960377214007 2 [(24364013,1)] p24364013 (by decide +kernel)
private theorem p1960379194097 : Nat.Prime 1960379194097 := pockCert 1960379194097 2 [(3014929,1)] p3014929 (by decide +kernel)
private theorem p1960395034853 : Nat.Prime 1960395034853 := pockCert 1960395034853 2 [(103680719,1)] p103680719 (by decide +kernel)
private theorem p1960450478003 : Nat.Prime 1960450478003 := pockCert 1960450478003 2 [(2,1), (1049549,1)] ⟨p2, p1049549⟩ (by decide +kernel)
private theorem p1960513842563 : Nat.Prime 1960513842563 := pockCert 1960513842563 2 [(11,1), (71,1), (9923,1)] ⟨p11, p71, p9923⟩ (by decide +kernel)
private theorem p1960545525227 : Nat.Prime 1960545525227 := pockCert 1960545525227 2 [(616136243,1)] p616136243 (by decide +kernel)
private theorem p1960646515427 : Nat.Prime 1960646515427 := pockCert 1960646515427 2 [(980323257713,1)] p980323257713 (by decide +kernel)
private theorem p1960656416567 : Nat.Prime 1960656416567 := pockCert 1960656416567 2 [(40155991,1)] p40155991 (by decide +kernel)
private theorem p1960703942387 : Nat.Prime 1960703942387 := pockCert 1960703942387 2 [(43,1), (113,1), (347,1)] ⟨p43, p113, p347⟩ (by decide +kernel)
private theorem p1960804936667 : Nat.Prime 1960804936667 := pockCert 1960804936667 2 [(37,1), (79,1), (10459,1)] ⟨p37, p79, p10459⟩ (by decide +kernel)
private theorem p1960846523303 : Nat.Prime 1960846523303 := pockCert 1960846523303 2 [(980423261651,1)] p980423261651 (by decide +kernel)
private theorem p1961020795907 : Nat.Prime 1961020795907 := pockCert 1961020795907 2 [(9163648579,1)] p9163648579 (by decide +kernel)
private theorem p1961090111027 : Nat.Prime 1961090111027 := pockCert 1961090111027 2 [(2,1), (907,1), (953,1)] ⟨p2, p907, p953⟩ (by decide +kernel)
private theorem p1961092091477 : Nat.Prime 1961092091477 := pockCert 1961092091477 2 [(7,1), (109,1), (3313,1)] ⟨p7, p109, p3313⟩ (by decide +kernel)
private theorem p1961107935113 : Nat.Prime 1961107935113 := pockCert 1961107935113 2 [(245138491889,1)] p245138491889 (by decide +kernel)
private theorem p1961131700687 : Nat.Prime 1961131700687 := pockCert 1961131700687 2 [(1152251293,1)] p1152251293 (by decide +kernel)
private theorem p1961193095753 : Nat.Prime 1961193095753 := pockCert 1961193095753 2 [(22286285179,1)] p22286285179 (by decide +kernel)
private theorem p1961202998273 : Nat.Prime 1961202998273 := pockCert 1961202998273 2 [(273605329,1)] p273605329 (by decide +kernel)
private theorem p1961208939797 : Nat.Prime 1961208939797 := pockCert 1961208939797 2 [(2739118631,1)] p2739118631 (by decide +kernel)
private theorem p1961258452847 : Nat.Prime 1961258452847 := pockCert 1961258452847 2 [(12735444499,1)] p12735444499 (by decide +kernel)
private theorem p1961321830463 : Nat.Prime 1961321830463 := pockCert 1961321830463 2 [(42637431097,1)] p42637431097 (by decide +kernel)
private theorem p1961351539073 : Nat.Prime 1961351539073 := pockCert 1961351539073 2 [(2313613,1)] p2313613 (by decide +kernel)
private theorem p1961359461407 : Nat.Prime 1961359461407 := pockCert 1961359461407 2 [(1433363,1)] p1433363 (by decide +kernel)
private theorem p1961377286717 : Nat.Prime 1961377286717 := pockCert 1961377286717 2 [(490344321679,1)] p490344321679 (by decide +kernel)
private theorem p1961424821273 : Nat.Prime 1961424821273 := pockCert 1961424821273 2 [(8847043,1)] p8847043 (by decide +kernel)
private theorem p1961454530663 : Nat.Prime 1961454530663 := pockCert 1961454530663 2 [(11,2), (463,1), (877,1)] ⟨p11, p463, p877⟩ (by decide +kernel)
private theorem p1961478298337 : Nat.Prime 1961478298337 := pockCert 1961478298337 2 [(61296196823,1)] p61296196823 (by decide +kernel)
private theorem p1961488201577 : Nat.Prime 1961488201577 := pockCert 1961488201577 2 [(1283696467,1)] p1283696467 (by decide +kernel)
private theorem p1961559505643 : Nat.Prime 1961559505643 := pockCert 1961559505643 2 [(144508583,1)] p144508583 (by decide +kernel)
private theorem p1961573370473 : Nat.Prime 1961573370473 := pockCert 1961573370473 2 [(130632217,1)] p130632217 (by decide +kernel)
private theorem p1961803137647 : Nat.Prime 1961803137647 := pockCert 1961803137647 2 [(2109053,1)] p2109053 (by decide +kernel)
private theorem p1961850677363 : Nat.Prime 1961850677363 := pockCert 1961850677363 2 [(34587121,1)] p34587121 (by decide +kernel)
private theorem p1961906141093 : Nat.Prime 1961906141093 := pockCert 1961906141093 2 [(2,2), (23,1), (38677,1)] ⟨p2, p23, p38677⟩ (by decide +kernel)
private theorem p1961923968887 : Nat.Prime 1961923968887 := pockCert 1961923968887 2 [(50903533,1)] p50903533 (by decide +kernel)
private theorem p1961939815883 : Nat.Prime 1961939815883 := pockCert 1961939815883 2 [(193,1), (331,1), (499,1)] ⟨p193, p331, p499⟩ (by decide +kernel)
private theorem p1961963586497 : Nat.Prime 1961963586497 := pockCert 1961963586497 3 [(2,6), (465319,1)] ⟨p2, p465319⟩ (by decide +kernel)
private theorem p1962048765713 : Nat.Prime 1962048765713 := pockCert 1962048765713 2 [(261467053,1)] p261467053 (by decide +kernel)
private theorem p1962058670393 : Nat.Prime 1962058670393 := pockCert 1962058670393 2 [(553628293,1)] p553628293 (by decide +kernel)
private theorem p1962090365537 : Nat.Prime 1962090365537 := pockCert 1962090365537 3 [(2,5), (107843,1)] ⟨p2, p107843⟩ (by decide +kernel)
private theorem p1962129984827 : Nat.Prime 1962129984827 := pockCert 1962129984827 2 [(11,1), (678941,1)] ⟨p11, p678941⟩ (by decide +kernel)
private theorem p1962209224607 : Nat.Prime 1962209224607 := pockCert 1962209224607 2 [(12756031,1)] p12756031 (by decide +kernel)
private theorem p1962326106203 : Nat.Prime 1962326106203 := pockCert 1962326106203 2 [(1588231,1)] p1588231 (by decide +kernel)
private theorem p1962367708967 : Nat.Prime 1962367708967 := pockCert 1962367708967 2 [(140169122069,1)] p140169122069 (by decide +kernel)
private theorem p1962381576653 : Nat.Prime 1962381576653 := pockCert 1962381576653 2 [(1322359553,1)] p1322359553 (by decide +kernel)
private theorem p1962468746087 : Nat.Prime 1962468746087 := pockCert 1962468746087 2 [(981234373043,1)] p981234373043 (by decide +kernel)
private theorem p1962510350363 : Nat.Prime 1962510350363 := pockCert 1962510350363 2 [(1619,1), (3119,1)] ⟨p1619, p3119⟩ (by decide +kernel)
private theorem p1962565823417 : Nat.Prime 1962565823417 := pockCert 1962565823417 2 [(22301884357,1)] p22301884357 (by decide +kernel)
private theorem p1962748097543 : Nat.Prime 1962748097543 := pockCert 1962748097543 2 [(43,1), (71,1), (4649,1)] ⟨p43, p71, p4649⟩ (by decide +kernel)
private theorem p1962801592643 : Nat.Prime 1962801592643 := pockCert 1962801592643 2 [(1683363287,1)] p1683363287 (by decide +kernel)
private theorem p1962880845983 : Nat.Prime 1962880845983 := pockCert 1962880845983 2 [(140205774713,1)] p140205774713 (by decide +kernel)
private theorem p1962904622297 : Nat.Prime 1962904622297 := pockCert 1962904622297 2 [(3455817997,1)] p3455817997 (by decide +kernel)
private theorem p1962920473253 : Nat.Prime 1962920473253 := pockCert 1962920473253 2 [(2491015829,1)] p2491015829 (by decide +kernel)
private theorem p1962962082317 : Nat.Prime 1962962082317 := pockCert 1962962082317 2 [(2793107,1)] p2793107 (by decide +kernel)
private theorem p1962970007903 : Nat.Prime 1962970007903 := pockCert 1962970007903 2 [(981485003951,1)] p981485003951 (by decide +kernel)
private theorem p1963063134737 : Nat.Prime 1963063134737 := pockCert 1963063134737 2 [(11153767811,1)] p11153767811 (by decide +kernel)
private theorem p1963088893613 : Nat.Prime 1963088893613 := pockCert 1963088893613 2 [(148224773,1)] p148224773 (by decide +kernel)
private theorem p1963112671187 : Nat.Prime 1963112671187 := pockCert 1963112671187 2 [(2331487733,1)] p2331487733 (by decide +kernel)
private theorem p1963118615603 : Nat.Prime 1963118615603 := pockCert 1963118615603 2 [(389,1), (156619,1)] ⟨p389, p156619⟩ (by decide +kernel)
private theorem p1963160226767 : Nat.Prime 1963160226767 := pockCert 1963160226767 2 [(2499421,1)] p2499421 (by decide +kernel)
private theorem p1963189949297 : Nat.Prime 1963189949297 := pockCert 1963189949297 2 [(23,1), (592027,1)] ⟨p23, p592027⟩ (by decide +kernel)
private theorem p1963223635103 : Nat.Prime 1963223635103 := pockCert 1963223635103 2 [(35706661,1)] p35706661 (by decide +kernel)
private theorem p1963271192027 : Nat.Prime 1963271192027 := pockCert 1963271192027 2 [(22828734791,1)] p22828734791 (by decide +kernel)
private theorem p1963326675833 : Nat.Prime 1963326675833 := pockCert 1963326675833 2 [(23,1), (53,1), (71,1), (281,1)] ⟨p23, p53, p71, p281⟩ (by decide +kernel)
private theorem p1963342528493 : Nat.Prime 1963342528493 := pockCert 1963342528493 2 [(490835632123,1)] p490835632123 (by decide +kernel)
private theorem p1963348473257 : Nat.Prime 1963348473257 := pockCert 1963348473257 2 [(401,1), (24781,1)] ⟨p401, p24781⟩ (by decide +kernel)
private theorem p1963380178817 : Nat.Prime 1963380178817 := pockCert 1963380178817 3 [(2,7), (191,1), (673,1)] ⟨p2, p191, p673⟩ (by decide +kernel)
private theorem p1963445572343 : Nat.Prime 1963445572343 := pockCert 1963445572343 5 [(2,1), (113,1), (7121,1)] ⟨p2, p113, p7121⟩ (by decide +kernel)
private theorem p1963451517263 : Nat.Prime 1963451517263 := pockCert 1963451517263 2 [(13827123361,1)] p13827123361 (by decide +kernel)
private theorem p1963461425483 : Nat.Prime 1963461425483 := pockCert 1963461425483 2 [(14859623,1)] p14859623 (by decide +kernel)
private theorem p1963499076947 : Nat.Prime 1963499076947 := pockCert 1963499076947 2 [(598993007,1)] p598993007 (by decide +kernel)
private theorem p1963556545667 : Nat.Prime 1963556545667 := pockCert 1963556545667 2 [(1426429,1)] p1426429 (by decide +kernel)
private theorem p1963580326073 : Nat.Prime 1963580326073 := pockCert 1963580326073 3 [(2,3), (487,1), (2311,1)] ⟨p2, p487, p2311⟩ (by decide +kernel)
private theorem p1963665540377 : Nat.Prime 1963665540377 := pockCert 1963665540377 2 [(245458192547,1)] p245458192547 (by decide +kernel)
private theorem p1963707157337 : Nat.Prime 1963707157337 := pockCert 1963707157337 2 [(86339569,1)] p86339569 (by decide +kernel)
private theorem p1963754720117 : Nat.Prime 1963754720117 := pockCert 1963754720117 2 [(29,1), (163109,1)] ⟨p29, p163109⟩ (by decide +kernel)
private theorem p1963802283473 : Nat.Prime 1963802283473 := pockCert 1963802283473 2 [(323846023,1)] p323846023 (by decide +kernel)
private theorem p1963897411913 : Nat.Prime 1963897411913 := pockCert 1963897411913 2 [(245487176489,1)] p245487176489 (by decide +kernel)
private theorem p1963984615007 : Nat.Prime 1963984615007 := pockCert 1963984615007 2 [(29,1), (359,1), (491,1)] ⟨p29, p359, p491⟩ (by decide +kernel)
private theorem p1963990560743 : Nat.Prime 1963990560743 := pockCert 1963990560743 2 [(37,2), (3917,1)] ⟨p37, p3917⟩ (by decide +kernel)
private theorem p1964022271487 : Nat.Prime 1964022271487 := pockCert 1964022271487 2 [(11,1), (393677,1)] ⟨p11, p393677⟩ (by decide +kernel)
private theorem p1964046054713 : Nat.Prime 1964046054713 := pockCert 1964046054713 3 [(2,3), (179,1), (3803,1)] ⟨p2, p179, p3803⟩ (by decide +kernel)
private theorem p1964151099017 : Nat.Prime 1964151099017 := pockCert 1964151099017 2 [(245518887377,1)] p245518887377 (by decide +kernel)
private theorem p1964174883023 : Nat.Prime 1964174883023 := pockCert 1964174883023 2 [(631,1), (23633,1)] ⟨p631, p23633⟩ (by decide +kernel)
private theorem p1964252182037 : Nat.Prime 1964252182037 := pockCert 1964252182037 2 [(491063045509,1)] p491063045509 (by decide +kernel)
private theorem p1964260110227 : Nat.Prime 1964260110227 := pockCert 1964260110227 2 [(5039071,1)] p5039071 (by decide +kernel)
private theorem p1964317590083 : Nat.Prime 1964317590083 := pockCert 1964317590083 2 [(4077361,1)] p4077361 (by decide +kernel)
private theorem p1964349303467 : Nat.Prime 1964349303467 := pockCert 1964349303467 2 [(195379879,1)] p195379879 (by decide +kernel)
private theorem p1964371106567 : Nat.Prime 1964371106567 := pockCert 1964371106567 2 [(547788931,1)] p547788931 (by decide +kernel)
private theorem p1964373088673 : Nat.Prime 1964373088673 := pockCert 1964373088673 2 [(61386659021,1)] p61386659021 (by decide +kernel)
private theorem p1964418677387 : Nat.Prime 1964418677387 := pockCert 1964418677387 2 [(40203403,1)] p40203403 (by decide +kernel)
private theorem p1964442463013 : Nat.Prime 1964442463013 := pockCert 1964442463013 2 [(89569691,1)] p89569691 (by decide +kernel)
private theorem p1964515802933 : Nat.Prime 1964515802933 := pockCert 1964515802933 2 [(2,2), (191,1), (6379,1)] ⟨p2, p191, p6379⟩ (by decide +kernel)
private theorem p1964610948653 : Nat.Prime 1964610948653 := pockCert 1964610948653 2 [(44650248833,1)] p44650248833 (by decide +kernel)
private theorem p1964616895337 : Nat.Prime 1964616895337 := pockCert 1964616895337 2 [(193,1), (557,1), (2129,1)] ⟨p193, p557, p2129⟩ (by decide +kernel)
private theorem p1964674380413 : Nat.Prime 1964674380413 := pockCert 1964674380413 2 [(112164557,1)] p112164557 (by decide +kernel)
private theorem p1964698167587 : Nat.Prime 1964698167587 := pockCert 1964698167587 2 [(11,1), (541,1), (977,1)] ⟨p11, p541, p977⟩ (by decide +kernel)
private theorem p1964706096677 : Nat.Prime 1964706096677 := pockCert 1964706096677 2 [(7145737,1)] p7145737 (by decide +kernel)
private theorem p1964729884043 : Nat.Prime 1964729884043 := pockCert 1964729884043 2 [(982364942021,1)] p982364942021 (by decide +kernel)
private theorem p1964769529973 : Nat.Prime 1964769529973 := pockCert 1964769529973 2 [(218210743,1)] p218210743 (by decide +kernel)
private theorem p1964777459207 : Nat.Prime 1964777459207 := pockCert 1964777459207 2 [(23,1), (529939,1)] ⟨p23, p529939⟩ (by decide +kernel)
private theorem p1965013361237 : Nat.Prime 1965013361237 := pockCert 1965013361237 2 [(189016291,1)] p189016291 (by decide +kernel)
private theorem p1965031203143 : Nat.Prime 1965031203143 := pockCert 1965031203143 2 [(1776700907,1)] p1776700907 (by decide +kernel)
private theorem p1965084729347 : Nat.Prime 1965084729347 := pockCert 1965084729347 2 [(2,1), (277,1), (3581,1)] ⟨p2, p277, p3581⟩ (by decide +kernel)
private theorem p1965134291297 : Nat.Prime 1965134291297 := pockCert 1965134291297 2 [(4476959,1)] p4476959 (by decide +kernel)
private theorem p1965164028767 : Nat.Prime 1965164028767 := pockCert 1965164028767 2 [(915733471,1)] p915733471 (by decide +kernel)
private theorem p1965269102963 : Nat.Prime 1965269102963 := pockCert 1965269102963 2 [(207263141,1)] p207263141 (by decide +kernel)
private theorem p1965370214747 : Nat.Prime 1965370214747 := pockCert 1965370214747 2 [(739,1), (919,1), (1187,1)] ⟨p739, p919, p1187⟩ (by decide +kernel)
private theorem p1965417797663 : Nat.Prime 1965417797663 := pockCert 1965417797663 2 [(339685067,1)] p339685067 (by decide +kernel)
private theorem p1965419780297 : Nat.Prime 1965419780297 := pockCert 1965419780297 2 [(15043627,1)] p15043627 (by decide +kernel)
private theorem p1965489173117 : Nat.Prime 1965489173117 := pockCert 1965489173117 2 [(9054049,1)] p9054049 (by decide +kernel)
private theorem p1965497103803 : Nat.Prime 1965497103803 := pockCert 1965497103803 2 [(12937541,1)] p12937541 (by decide +kernel)
private theorem p1965578394257 : Nat.Prime 1965578394257 := pockCert 1965578394257 2 [(1730262671,1)] p1730262671 (by decide +kernel)
private theorem p1965616066013 : Nat.Prime 1965616066013 := pockCert 1965616066013 2 [(1167230443,1)] p1167230443 (by decide +kernel)
private theorem p1965631927913 : Nat.Prime 1965631927913 := pockCert 1965631927913 2 [(28090087,1)] p28090087 (by decide +kernel)
private theorem p1965687445067 : Nat.Prime 1965687445067 := pockCert 1965687445067 2 [(3497664493,1)] p3497664493 (by decide +kernel)
private theorem p1965705290033 : Nat.Prime 1965705290033 := pockCert 1965705290033 2 [(11168780057,1)] p11168780057 (by decide +kernel)
private theorem p1965721152293 : Nat.Prime 1965721152293 := pockCert 1965721152293 2 [(67,1), (557,1), (569,1)] ⟨p67, p557, p569⟩ (by decide +kernel)
private theorem p1965798481727 : Nat.Prime 1965798481727 := pockCert 1965798481727 2 [(389,1), (187987,1)] ⟨p389, p187987⟩ (by decide +kernel)
private theorem p1965869864093 : Nat.Prime 1965869864093 := pockCert 1965869864093 2 [(62823401,1)] p62823401 (by decide +kernel)
private theorem p1965935299067 : Nat.Prime 1965935299067 := pockCert 1965935299067 2 [(4779553,1)] p4779553 (by decide +kernel)
private theorem p1965959093873 : Nat.Prime 1965959093873 := pockCert 1965959093873 2 [(122872443367,1)] p122872443367 (by decide +kernel)
private theorem p1965967025507 : Nat.Prime 1965967025507 := pockCert 1965967025507 2 [(373900157,1)] p373900157 (by decide +kernel)
private theorem p1966006683917 : Nat.Prime 1966006683917 := pockCert 1966006683917 2 [(44681970089,1)] p44681970089 (by decide +kernel)
private theorem p1966062206363 : Nat.Prime 1966062206363 := pockCert 1966062206363 2 [(19944229,1)] p19944229 (by decide +kernel)
private theorem p1966181185673 : Nat.Prime 1966181185673 := pockCert 1966181185673 2 [(11,1), (1146793,1)] ⟨p11, p1146793⟩ (by decide +kernel)
private theorem p1966197049853 : Nat.Prime 1966197049853 := pockCert 1966197049853 2 [(51368927,1)] p51368927 (by decide +kernel)
private theorem p1966292236277 : Nat.Prime 1966292236277 := pockCert 1966292236277 2 [(41319077,1)] p41319077 (by decide +kernel)
private theorem p1966306117823 : Nat.Prime 1966306117823 := pockCert 1966306117823 5 [(2,1), (778213,1)] ⟨p2, p778213⟩ (by decide +kernel)
private theorem p1966472700197 : Nat.Prime 1966472700197 := pockCert 1966472700197 2 [(21374703263,1)] p21374703263 (by decide +kernel)
private theorem p1966520296457 : Nat.Prime 1966520296457 := pockCert 1966520296457 2 [(49074673,1)] p49074673 (by decide +kernel)
private theorem p1966530212417 : Nat.Prime 1966530212417 := pockCert 1966530212417 3 [(2,6), (179,1), (193,1)] ⟨p2, p179, p193⟩ (by decide +kernel)
private theorem p1966538145203 : Nat.Prime 1966538145203 := pockCert 1966538145203 2 [(49753027,1)] p49753027 (by decide +kernel)
private theorem p1966544094803 : Nat.Prime 1966544094803 := pockCert 1966544094803 2 [(2027503,1)] p2027503 (by decide +kernel)
private theorem p1966609540997 : Nat.Prime 1966609540997 := pockCert 1966609540997 2 [(23,1), (506797,1)] ⟨p23, p506797⟩ (by decide +kernel)
private theorem p1966633339883 : Nat.Prime 1966633339883 := pockCert 1966633339883 2 [(163,1), (789713,1)] ⟨p163, p789713⟩ (by decide +kernel)
private theorem p1966792002803 : Nat.Prime 1966792002803 := pockCert 1966792002803 2 [(11,3), (23,1), (233,1)] ⟨p11, p23, p233⟩ (by decide +kernel)
private theorem p1966845552983 : Nat.Prime 1966845552983 := pockCert 1966845552983 2 [(11418817,1)] p11418817 (by decide +kernel)
private theorem p1966887203627 : Nat.Prime 1966887203627 := pockCert 1966887203627 2 [(31362809,1)] p31362809 (by decide +kernel)
private theorem p1966948688717 : Nat.Prime 1966948688717 := pockCert 1966948688717 2 [(91045579,1)] p91045579 (by decide +kernel)
private theorem p1966958605757 : Nat.Prime 1966958605757 := pockCert 1966958605757 2 [(107,1), (13687,1)] ⟨p107, p13687⟩ (by decide +kernel)
private theorem p1966964555993 : Nat.Prime 1966964555993 := pockCert 1966964555993 2 [(37,1), (1050949,1)] ⟨p37, p1050949⟩ (by decide +kernel)
private theorem p1967043893333 : Nat.Prime 1967043893333 := pockCert 1967043893333 2 [(149,1), (37087,1)] ⟨p149, p37087⟩ (by decide +kernel)
private theorem p1967067694847 : Nat.Prime 1967067694847 := pockCert 1967067694847 2 [(79,1), (457,1), (2333,1)] ⟨p79, p457, p2333⟩ (by decide +kernel)
private theorem p1967115298307 : Nat.Prime 1967115298307 := pockCert 1967115298307 2 [(2128991,1)] p2128991 (by decide +kernel)
private theorem p1967154968297 : Nat.Prime 1967154968297 := pockCert 1967154968297 2 [(64218953,1)] p64218953 (by decide +kernel)
private theorem p1967172819923 : Nat.Prime 1967172819923 := pockCert 1967172819923 2 [(983586409961,1)] p983586409961 (by decide +kernel)
private theorem p1967196622217 : Nat.Prime 1967196622217 := pockCert 1967196622217 2 [(1597,1), (1877,1)] ⟨p1597, p1877⟩ (by decide +kernel)
private theorem p1967228358833 : Nat.Prime 1967228358833 := pockCert 1967228358833 2 [(166827371,1)] p166827371 (by decide +kernel)
private theorem p1967252161463 : Nat.Prime 1967252161463 := pockCert 1967252161463 2 [(1979126923,1)] p1979126923 (by decide +kernel)
private theorem p1967281914953 : Nat.Prime 1967281914953 := pockCert 1967281914953 2 [(887762597,1)] p887762597 (by decide +kernel)
private theorem p1967321586623 : Nat.Prime 1967321586623 := pockCert 1967321586623 2 [(1061,1), (3229,1)] ⟨p1061, p3229⟩ (by decide +kernel)
private theorem p1967347373423 : Nat.Prime 1967347373423 := pockCert 1967347373423 5 [(2,1), (137,1), (9241,1)] ⟨p2, p137, p9241⟩ (by decide +kernel)
private theorem p1967353324247 : Nat.Prime 1967353324247 := pockCert 1967353324247 2 [(37577899,1)] p37577899 (by decide +kernel)
private theorem p1967490195683 : Nat.Prime 1967490195683 := pockCert 1967490195683 2 [(89431372531,1)] p89431372531 (by decide +kernel)
private theorem p1967496146723 : Nat.Prime 1967496146723 := pockCert 1967496146723 2 [(2,1), (1278337,1)] ⟨p2, p1278337⟩ (by decide +kernel)
private theorem p1967519950973 : Nat.Prime 1967519950973 := pockCert 1967519950973 2 [(2726411,1)] p2726411 (by decide +kernel)
private theorem p1967559625043 : Nat.Prime 1967559625043 := pockCert 1967559625043 2 [(10259783,1)] p10259783 (by decide +kernel)
private theorem p1967591364587 : Nat.Prime 1967591364587 := pockCert 1967591364587 2 [(983795682293,1)] p983795682293 (by decide +kernel)
private theorem p1967633023127 : Nat.Prime 1967633023127 := pockCert 1967633023127 2 [(983816511563,1)] p983816511563 (by decide +kernel)
private theorem p1967638974383 : Nat.Prime 1967638974383 := pockCert 1967638974383 2 [(313617943,1)] p313617943 (by decide +kernel)
private theorem p1967829419327 : Nat.Prime 1967829419327 := pockCert 1967829419327 2 [(983914709663,1)] p983914709663 (by decide +kernel)
private theorem p1967853225593 : Nat.Prime 1967853225593 := pockCert 1967853225593 2 [(153068857,1)] p153068857 (by decide +kernel)
private theorem p1967900838557 : Nat.Prime 1967900838557 := pockCert 1967900838557 2 [(491975209639,1)] p491975209639 (by decide +kernel)
private theorem p1968005985893 : Nat.Prime 1968005985893 := pockCert 1968005985893 2 [(109,1), (901133,1)] ⟨p109, p901133⟩ (by decide +kernel)
private theorem p1968059552597 : Nat.Prime 1968059552597 := pockCert 1968059552597 2 [(492014888149,1)] p492014888149 (by decide +kernel)
private theorem p1968107168057 : Nat.Prime 1968107168057 := pockCert 1968107168057 2 [(10696234609,1)] p10696234609 (by decide +kernel)
private theorem p1968148832057 : Nat.Prime 1968148832057 := pockCert 1968148832057 2 [(137210599,1)] p137210599 (by decide +kernel)
private theorem p1968156768107 : Nat.Prime 1968156768107 := pockCert 1968156768107 2 [(763443277,1)] p763443277 (by decide +kernel)
private theorem p1968178592327 : Nat.Prime 1968178592327 := pockCert 1968178592327 2 [(4223559211,1)] p4223559211 (by decide +kernel)
private theorem p1968250017893 : Nat.Prime 1968250017893 := pockCert 1968250017893 2 [(3018788371,1)] p3018788371 (by decide +kernel)
private theorem p1968305572007 : Nat.Prime 1968305572007 := pockCert 1968305572007 2 [(5498060257,1)] p5498060257 (by decide +kernel)
private theorem p1968315492467 : Nat.Prime 1968315492467 := pockCert 1968315492467 2 [(3907,1), (28211,1)] ⟨p3907, p28211⟩ (by decide +kernel)
private theorem p1968442476563 : Nat.Prime 1968442476563 := pockCert 1968442476563 2 [(29,1), (329281,1)] ⟨p29, p329281⟩ (by decide +kernel)
private theorem p1968505970147 : Nat.Prime 1968505970147 := pockCert 1968505970147 2 [(26601432029,1)] p26601432029 (by decide +kernel)
private theorem p1968535733117 : Nat.Prime 1968535733117 := pockCert 1968535733117 2 [(1787,1), (10399,1)] ⟨p1787, p10399⟩ (by decide +kernel)
private theorem p1968567480533 : Nat.Prime 1968567480533 := pockCert 1968567480533 2 [(3259217683,1)] p3259217683 (by decide +kernel)
private theorem p1968591291263 : Nat.Prime 1968591291263 := pockCert 1968591291263 2 [(984295645631,1)] p984295645631 (by decide +kernel)
private theorem p1968601212443 : Nat.Prime 1968601212443 := pockCert 1968601212443 2 [(984300606221,1)] p984300606221 (by decide +kernel)
private theorem p1968625023377 : Nat.Prime 1968625023377 := pockCert 1968625023377 3 [(2,4), (239,1), (1381,1)] ⟨p2, p239, p1381⟩ (by decide +kernel)
private theorem p1968672645677 : Nat.Prime 1968672645677 := pockCert 1968672645677 2 [(29,1), (62189,1)] ⟨p29, p62189⟩ (by decide +kernel)
private theorem p1968704394197 : Nat.Prime 1968704394197 := pockCert 1968704394197 2 [(492176098549,1)] p492176098549 (by decide +kernel)
private theorem p1968720268553 : Nat.Prime 1968720268553 := pockCert 1968720268553 2 [(383915809,1)] p383915809 (by decide +kernel)
private theorem p1968744080207 : Nat.Prime 1968744080207 := pockCert 1968744080207 2 [(211738447,1)] p211738447 (by decide +kernel)
private theorem p1968773844977 : Nat.Prime 1968773844977 := pockCert 1968773844977 2 [(123048365311,1)] p123048365311 (by decide +kernel)
private theorem p1968791703947 : Nat.Prime 1968791703947 := pockCert 1968791703947 2 [(10222073,1)] p10222073 (by decide +kernel)
private theorem p1968845281343 : Nat.Prime 1968845281343 := pockCert 1968845281343 2 [(1475896013,1)] p1475896013 (by decide +kernel)
private theorem p1968948469493 : Nat.Prime 1968948469493 := pockCert 1968948469493 2 [(2,2), (79,1), (4547,1)] ⟨p2, p79, p4547⟩ (by decide +kernel)
private theorem p1968982204667 : Nat.Prime 1968982204667 := pockCert 1968982204667 2 [(233,1), (15583,1)] ⟨p233, p15583⟩ (by decide +kernel)
private theorem p1968990142397 : Nat.Prime 1968990142397 := pockCert 1968990142397 2 [(1579,1), (2731,1)] ⟨p1579, p2731⟩ (by decide +kernel)
private theorem p1969011971237 : Nat.Prime 1969011971237 := pockCert 1969011971237 2 [(492252992809,1)] p492252992809 (by decide +kernel)
private theorem p1969029831287 : Nat.Prime 1969029831287 := pockCert 1969029831287 2 [(140644987949,1)] p140644987949 (by decide +kernel)
private theorem p1969043722493 : Nat.Prime 1969043722493 := pockCert 1969043722493 2 [(2,2), (7,1), (11,1), (67,1), (137,1)] ⟨p2, p7, p11, p67, p137⟩ (by decide +kernel)
private theorem p1969061582687 : Nat.Prime 1969061582687 := pockCert 1969061582687 2 [(4379449,1)] p4379449 (by decide +kernel)
private theorem p1969067536103 : Nat.Prime 1969067536103 := pockCert 1969067536103 2 [(18219623,1)] p18219623 (by decide +kernel)
private theorem p1969162791983 : Nat.Prime 1969162791983 := pockCert 1969162791983 2 [(984581395991,1)] p984581395991 (by decide +kernel)
private theorem p1969178668187 : Nat.Prime 1969178668187 := pockCert 1969178668187 2 [(984589334093,1)] p984589334093 (by decide +kernel)
private theorem p1969252096463 : Nat.Prime 1969252096463 := pockCert 1969252096463 2 [(1213,1), (1499,1)] ⟨p1213, p1499⟩ (by decide +kernel)
private theorem p1969299726347 : Nat.Prime 1969299726347 := pockCert 1969299726347 2 [(984649863173,1)] p984649863173 (by decide +kernel)
private theorem p1969305680123 : Nat.Prime 1969305680123 := pockCert 1969305680123 2 [(3086686019,1)] p3086686019 (by decide +kernel)
private theorem p1969321556903 : Nat.Prime 1969321556903 := pockCert 1969321556903 2 [(20562173,1)] p20562173 (by decide +kernel)
private theorem p1969339418357 : Nat.Prime 1969339418357 := pockCert 1969339418357 2 [(21405863243,1)] p21405863243 (by decide +kernel)
private theorem p1969394987843 : Nat.Prime 1969394987843 := pockCert 1969394987843 2 [(71567519,1)] p71567519 (by decide +kernel)
private theorem p1969488266957 : Nat.Prime 1969488266957 := pockCert 1969488266957 2 [(7,1), (67,1), (4909,1)] ⟨p7, p67, p4909⟩ (by decide +kernel)
private theorem p1969514067953 : Nat.Prime 1969514067953 := pockCert 1969514067953 3 [(2,4), (179,1), (5279,1)] ⟨p2, p179, p5279⟩ (by decide +kernel)
private theorem p1969585517747 : Nat.Prime 1969585517747 := pockCert 1969585517747 2 [(11328181,1)] p11328181 (by decide +kernel)
private theorem p1969615288877 : Nat.Prime 1969615288877 := pockCert 1969615288877 2 [(38114701,1)] p38114701 (by decide +kernel)
private theorem p1969662923153 : Nat.Prime 1969662923153 := pockCert 1969662923153 2 [(2704927,1)] p2704927 (by decide +kernel)
private theorem p1969678801373 : Nat.Prime 1969678801373 := pockCert 1969678801373 2 [(16979989667,1)] p16979989667 (by decide +kernel)
private theorem p1969696664447 : Nat.Prime 1969696664447 := pockCert 1969696664447 2 [(140692618889,1)] p140692618889 (by decide +kernel)
private theorem p1969704603617 : Nat.Prime 1969704603617 := pockCert 1969704603617 3 [(2,5), (149,1), (1093,1)] ⟨p2, p149, p1093⟩ (by decide +kernel)
private theorem p1969734375647 : Nat.Prime 1969734375647 := pockCert 1969734375647 2 [(984867187823,1)] p984867187823 (by decide +kernel)
private theorem p1969752238973 : Nat.Prime 1969752238973 := pockCert 1969752238973 2 [(1636006843,1)] p1636006843 (by decide +kernel)
private theorem p1969791935543 : Nat.Prime 1969791935543 := pockCert 1969791935543 2 [(2339420351,1)] p2339420351 (by decide +kernel)
private theorem p1969797890063 : Nat.Prime 1969797890063 := pockCert 1969797890063 2 [(984898945031,1)] p984898945031 (by decide +kernel)
private theorem p1969887208943 : Nat.Prime 1969887208943 := pockCert 1969887208943 2 [(23,1), (67,1), (2417,1)] ⟨p23, p67, p2417⟩ (by decide +kernel)
private theorem p1969895148497 : Nat.Prime 1969895148497 := pockCert 1969895148497 2 [(486634177,1)] p486634177 (by decide +kernel)
private theorem p1969911027653 : Nat.Prime 1969911027653 := pockCert 1969911027653 2 [(107037113,1)] p107037113 (by decide +kernel)
private theorem p1970006303933 : Nat.Prime 1970006303933 := pockCert 1970006303933 2 [(2,2), (389629,1)] ⟨p2, p389629⟩ (by decide +kernel)
private theorem p1970036078243 : Nat.Prime 1970036078243 := pockCert 1970036078243 2 [(463,1), (323471,1)] ⟨p463, p323471⟩ (by decide +kernel)
private theorem p1970149222673 : Nat.Prime 1970149222673 := pockCert 1970149222673 2 [(140404021,1)] p140404021 (by decide +kernel)
private theorem p1970173042967 : Nat.Prime 1970173042967 := pockCert 1970173042967 2 [(985086521483,1)] p985086521483 (by decide +kernel)
private theorem p1970180983097 : Nat.Prime 1970180983097 := pockCert 1970180983097 2 [(246272622887,1)] p246272622887 (by decide +kernel)
private theorem p1970244504713 : Nat.Prime 1970244504713 := pockCert 1970244504713 2 [(22389142099,1)] p22389142099 (by decide +kernel)
private theorem p1970282221157 : Nat.Prime 1970282221157 := pockCert 1970282221157 2 [(135956543,1)] p135956543 (by decide +kernel)
private theorem p1970321923067 : Nat.Prime 1970321923067 := pockCert 1970321923067 2 [(140737280219,1)] p140737280219 (by decide +kernel)
private theorem p1970417209283 : Nat.Prime 1970417209283 := pockCert 1970417209283 2 [(18588841597,1)] p18588841597 (by decide +kernel)
private theorem p1970466838433 : Nat.Prime 1970466838433 := pockCert 1970466838433 3 [(2,5), (79,1), (4447,1)] ⟨p2, p79, p4447⟩ (by decide +kernel)
private theorem p1970512497803 : Nat.Prime 1970512497803 := pockCert 1970512497803 2 [(1008450613,1)] p1008450613 (by decide +kernel)
private theorem p1970530364657 : Nat.Prime 1970530364657 := pockCert 1970530364657 2 [(3313,1), (3557,1)] ⟨p3313, p3557⟩ (by decide +kernel)
private theorem p1970536320293 : Nat.Prime 1970536320293 := pockCert 1970536320293 2 [(492634080073,1)] p492634080073 (by decide +kernel)
private theorem p1970806318577 : Nat.Prime 1970806318577 := pockCert 1970806318577 3 [(2,4), (418709,1)] ⟨p2, p418709⟩ (by decide +kernel)
private theorem p1970830142843 : Nat.Prime 1970830142843 := pockCert 1970830142843 2 [(39102221,1)] p39102221 (by decide +kernel)
private theorem p1970863894133 : Nat.Prime 1970863894133 := pockCert 1970863894133 2 [(70387996219,1)] p70387996219 (by decide +kernel)
private theorem p1970917499717 : Nat.Prime 1970917499717 := pockCert 1970917499717 2 [(14170699,1)] p14170699 (by decide +kernel)
private theorem p1970949266333 : Nat.Prime 1970949266333 := pockCert 1970949266333 2 [(25215563,1)] p25215563 (by decide +kernel)
private theorem p1971006843977 : Nat.Prime 1971006843977 := pockCert 1971006843977 2 [(49762847,1)] p49762847 (by decide +kernel)
private theorem p1971131929343 : Nat.Prime 1971131929343 := pockCert 1971131929343 2 [(985565964671,1)] p985565964671 (by decide +kernel)
private theorem p1971253047527 : Nat.Prime 1971253047527 := pockCert 1971253047527 2 [(2177569,1)] p2177569 (by decide +kernel)
private theorem p1971282831257 : Nat.Prime 1971282831257 := pockCert 1971282831257 2 [(68201039,1)] p68201039 (by decide +kernel)
private theorem p1971324528857 : Nat.Prime 1971324528857 := pockCert 1971324528857 3 [(2,3), (1373087,1)] ⟨p2, p1373087⟩ (by decide +kernel)
private theorem p1971441681617 : Nat.Prime 1971441681617 := pockCert 1971441681617 2 [(13610417,1)] p13610417 (by decide +kernel)
private theorem p1971443667287 : Nat.Prime 1971443667287 := pockCert 1971443667287 2 [(26641130639,1)] p26641130639 (by decide +kernel)
private theorem p1971473452457 : Nat.Prime 1971473452457 := pockCert 1971473452457 2 [(246434181557,1)] p246434181557 (by decide +kernel)
private theorem p1971515152073 : Nat.Prime 1971515152073 := pockCert 1971515152073 2 [(1482583,1)] p1482583 (by decide +kernel)
private theorem p1971568766513 : Nat.Prime 1971568766513 := pockCert 1971568766513 2 [(123223047907,1)] p123223047907 (by decide +kernel)
private theorem p1971592595387 : Nat.Prime 1971592595387 := pockCert 1971592595387 2 [(985796297693,1)] p985796297693 (by decide +kernel)
private theorem p1971610467137 : Nat.Prime 1971610467137 := pockCert 1971610467137 2 [(107,1), (55721,1)] ⟨p107, p55721⟩ (by decide +kernel)
private theorem p1971679969157 : Nat.Prime 1971679969157 := pockCert 1971679969157 2 [(53,1), (263,1), (277,1)] ⟨p53, p263, p277⟩ (by decide +kernel)
private theorem p1971830892047 : Nat.Prime 1971830892047 := pockCert 1971830892047 2 [(985915446023,1)] p985915446023 (by decide +kernel)
private theorem p1971896426153 : Nat.Prime 1971896426153 := pockCert 1971896426153 2 [(16067209,1)] p16067209 (by decide +kernel)
private theorem p1971912313373 : Nat.Prime 1971912313373 := pockCert 1971912313373 2 [(1766459,1)] p1766459 (by decide +kernel)
private theorem p1971942102083 : Nat.Prime 1971942102083 := pockCert 1971942102083 2 [(2,1), (23,1), (127,1), (317,1)] ⟨p2, p23, p127, p317⟩ (by decide +kernel)
private theorem p1971965933213 : Nat.Prime 1971965933213 := pockCert 1971965933213 2 [(11,1), (294799,1)] ⟨p11, p294799⟩ (by decide +kernel)
private theorem p1971991750433 : Nat.Prime 1971991750433 := pockCert 1971991750433 2 [(151412143,1)] p151412143 (by decide +kernel)
private theorem p1971997708277 : Nat.Prime 1971997708277 := pockCert 1971997708277 2 [(2,2), (1315651,1)] ⟨p2, p1315651⟩ (by decide +kernel)
private theorem p1972015581863 : Nat.Prime 1972015581863 := pockCert 1972015581863 2 [(1129,1), (15877,1)] ⟨p1129, p15877⟩ (by decide +kernel)
private theorem p1972055301233 : Nat.Prime 1972055301233 := pockCert 1972055301233 2 [(1151901461,1)] p1151901461 (by decide +kernel)
private theorem p1972061259173 : Nat.Prime 1972061259173 := pockCert 1972061259173 2 [(493015314793,1)] p493015314793 (by decide +kernel)
private theorem p1972116867047 : Nat.Prime 1972116867047 := pockCert 1972116867047 2 [(45920851,1)] p45920851 (by decide +kernel)
private theorem p1972126797107 : Nat.Prime 1972126797107 := pockCert 1972126797107 2 [(3217771,1)] p3217771 (by decide +kernel)
private theorem p1972150629353 : Nat.Prime 1972150629353 := pockCert 1972150629353 2 [(3812363,1)] p3812363 (by decide +kernel)
private theorem p1972188364037 : Nat.Prime 1972188364037 := pockCert 1972188364037 2 [(113,1), (25873,1)] ⟨p113, p25873⟩ (by decide +kernel)
private theorem p1972228085147 : Nat.Prime 1972228085147 := pockCert 1972228085147 2 [(1499,1), (4127,1)] ⟨p1499, p4127⟩ (by decide +kernel)
private theorem p1972269792743 : Nat.Prime 1972269792743 := pockCert 1972269792743 2 [(1478463113,1)] p1478463113 (by decide +kernel)
private theorem p1972283695373 : Nat.Prime 1972283695373 := pockCert 1972283695373 2 [(2,2), (743,1), (1373,1)] ⟨p2, p743, p1373⟩ (by decide +kernel)
private theorem p1972317459107 : Nat.Prime 1972317459107 := pockCert 1972317459107 2 [(986158729553,1)] p986158729553 (by decide +kernel)
private theorem p1972365126047 : Nat.Prime 1972365126047 := pockCert 1972365126047 2 [(14528537,1)] p14528537 (by decide +kernel)
private theorem p1972418752043 : Nat.Prime 1972418752043 := pockCert 1972418752043 2 [(47054219,1)] p47054219 (by decide +kernel)
private theorem p1972492240703 : Nat.Prime 1972492240703 := pockCert 1972492240703 2 [(1523,1), (49331,1)] ⟨p1523, p49331⟩ (by decide +kernel)
private theorem p1972498199303 : Nat.Prime 1972498199303 := pockCert 1972498199303 2 [(1481,1), (3119,1)] ⟨p1481, p3119⟩ (by decide +kernel)
private theorem p1972561758263 : Nat.Prime 1972561758263 := pockCert 1972561758263 2 [(1438501,1)] p1438501 (by decide +kernel)
private theorem p1972603469387 : Nat.Prime 1972603469387 := pockCert 1972603469387 2 [(202401341,1)] p202401341 (by decide +kernel)
private theorem p1972633263317 : Nat.Prime 1972633263317 := pockCert 1972633263317 2 [(541337339,1)] p541337339 (by decide +kernel)
private theorem p1972680934073 : Nat.Prime 1972680934073 := pockCert 1972680934073 2 [(160016299,1)] p160016299 (by decide +kernel)
private theorem p1972682920367 : Nat.Prime 1972682920367 := pockCert 1972682920367 2 [(4233225151,1)] p4233225151 (by decide +kernel)
private theorem p1972754427617 : Nat.Prime 1972754427617 := pockCert 1972754427617 2 [(2645521,1)] p2645521 (by decide +kernel)
private theorem p1972776277313 : Nat.Prime 1972776277313 := pockCert 1972776277313 3 [(2,6), (27427,1)] ⟨p2, p27427⟩ (by decide +kernel)
private theorem p1972903405217 : Nat.Prime 1972903405217 := pockCert 1972903405217 3 [(2,5), (317,1), (1303,1)] ⟨p2, p317, p1303⟩ (by decide +kernel)
private theorem p1972919296493 : Nat.Prime 1972919296493 := pockCert 1972919296493 2 [(823422077,1)] p823422077 (by decide +kernel)
private theorem p1972984848683 : Nat.Prime 1972984848683 := pockCert 1972984848683 2 [(2857,1), (3539,1)] ⟨p2857, p3539⟩ (by decide +kernel)
private theorem p1973064307343 : Nat.Prime 1973064307343 := pockCert 1973064307343 5 [(2,1), (151,1), (4993,1)] ⟨p2, p151, p4993⟩ (by decide +kernel)
private theorem p1973109996797 : Nat.Prime 1973109996797 := pockCert 1973109996797 2 [(64220479,1)] p64220479 (by decide +kernel)
private theorem p1973133834983 : Nat.Prime 1973133834983 := pockCert 1973133834983 2 [(11638573,1)] p11638573 (by decide +kernel)
private theorem p1973151713717 : Nat.Prime 1973151713717 := pockCert 1973151713717 2 [(389,1), (37993,1)] ⟨p389, p37993⟩ (by decide +kernel)
private theorem p1973253028073 : Nat.Prime 1973253028073 := pockCert 1973253028073 2 [(5736200663,1)] p5736200663 (by decide +kernel)
private theorem p1973302692923 : Nat.Prime 1973302692923 := pockCert 1973302692923 2 [(89695576951,1)] p89695576951 (by decide +kernel)
private theorem p1973366264843 : Nat.Prime 1973366264843 := pockCert 1973366264843 2 [(48255643,1)] p48255643 (by decide +kernel)
private theorem p1973437784477 : Nat.Prime 1973437784477 := pockCert 1973437784477 2 [(493359446119,1)] p493359446119 (by decide +kernel)
private theorem p1973445731183 : Nat.Prime 1973445731183 := pockCert 1973445731183 2 [(4438919,1)] p4438919 (by decide +kernel)
private theorem p1973491425053 : Nat.Prime 1973491425053 := pockCert 1973491425053 2 [(2,2), (7,1), (53923,1)] ⟨p2, p7, p53923⟩ (by decide +kernel)
private theorem p1973556986747 : Nat.Prime 1973556986747 := pockCert 1973556986747 2 [(3183331,1)] p3183331 (by decide +kernel)
private theorem p1973564933693 : Nat.Prime 1973564933693 := pockCert 1973564933693 2 [(5489383,1)] p5489383 (by decide +kernel)
private theorem p1973586787877 : Nat.Prime 1973586787877 := pockCert 1973586787877 3 [(2,2), (11,1), (23,1), (1901,1)] ⟨p2, p11, p23, p1901⟩ (by decide +kernel)
private theorem p1973594734883 : Nat.Prime 1973594734883 := pockCert 1973594734883 2 [(71,1), (599,1), (809,1)] ⟨p71, p599, p809⟩ (by decide +kernel)
private theorem p1973628509837 : Nat.Prime 1973628509837 := pockCert 1973628509837 2 [(493407127459,1)] p493407127459 (by decide +kernel)
private theorem p1973705994647 : Nat.Prime 1973705994647 := pockCert 1973705994647 2 [(986852997323,1)] p986852997323 (by decide +kernel)
private theorem p1973747717867 : Nat.Prime 1973747717867 := pockCert 1973747717867 2 [(986873858933,1)] p986873858933 (by decide +kernel)
private theorem p1973849047523 : Nat.Prime 1973849047523 := pockCert 1973849047523 2 [(823123039,1)] p823123039 (by decide +kernel)
private theorem p1973904680597 : Nat.Prime 1973904680597 := pockCert 1973904680597 2 [(653,1), (100213,1)] ⟨p653, p100213⟩ (by decide +kernel)
private theorem p1973968262213 : Nat.Prime 1973968262213 := pockCert 1973968262213 2 [(58380701,1)] p58380701 (by decide +kernel)
private theorem p1973976209987 : Nat.Prime 1973976209987 := pockCert 1973976209987 2 [(2425032199,1)] p2425032199 (by decide +kernel)
private theorem p1973986144727 : Nat.Prime 1973986144727 := pockCert 1973986144727 2 [(457,1), (266863,1)] ⟨p457, p266863⟩ (by decide +kernel)
private theorem p1974017936063 : Nat.Prime 1974017936063 := pockCert 1974017936063 2 [(65884051,1)] p65884051 (by decide +kernel)
private theorem p1974113311607 : Nat.Prime 1974113311607 := pockCert 1974113311607 2 [(20466889,1)] p20466889 (by decide +kernel)
private theorem p1974135168827 : Nat.Prime 1974135168827 := pockCert 1974135168827 2 [(239754089,1)] p239754089 (by decide +kernel)
private theorem p1974161000243 : Nat.Prime 1974161000243 := pockCert 1974161000243 2 [(9225051403,1)] p9225051403 (by decide +kernel)
private theorem p1974166961363 : Nat.Prime 1974166961363 := pockCert 1974166961363 2 [(4166509,1)] p4166509 (by decide +kernel)
private theorem p1974232534277 : Nat.Prime 1974232534277 := pockCert 1974232534277 2 [(67,1), (79,1), (2377,1)] ⟨p67, p79, p2377⟩ (by decide +kernel)
private theorem p1974272275967 : Nat.Prime 1974272275967 := pockCert 1974272275967 2 [(42918962521,1)] p42918962521 (by decide +kernel)
private theorem p1974280224353 : Nat.Prime 1974280224353 := pockCert 1974280224353 2 [(18002993,1)] p18002993 (by decide +kernel)
private theorem p1974325927883 : Nat.Prime 1974325927883 := pockCert 1974325927883 2 [(2,1), (7,1), (11,1), (23,1), (457,1)] ⟨p2, p7, p11, p23, p457⟩ (by decide +kernel)
private theorem p1974373619087 : Nat.Prime 1974373619087 := pockCert 1974373619087 2 [(28921771,1)] p28921771 (by decide +kernel)
private theorem p1974439195433 : Nat.Prime 1974439195433 := pockCert 1974439195433 2 [(1906109,1)] p1906109 (by decide +kernel)
private theorem p1974453105707 : Nat.Prime 1974453105707 := pockCert 1974453105707 2 [(987226552853,1)] p987226552853 (by decide +kernel)
private theorem p1974463041647 : Nat.Prime 1974463041647 := pockCert 1974463041647 2 [(1033,1), (6703,1)] ⟨p1033, p6703⟩ (by decide +kernel)
private theorem p1974470990417 : Nat.Prime 1974470990417 := pockCert 1974470990417 2 [(347,1), (4603,1)] ⟨p347, p4603⟩ (by decide +kernel)
private theorem p1974524645033 : Nat.Prime 1974524645033 := pockCert 1974524645033 2 [(891030977,1)] p891030977 (by decide +kernel)
private theorem p1974542530067 : Nat.Prime 1974542530067 := pockCert 1974542530067 2 [(3089,1), (4253,1)] ⟨p3089, p4253⟩ (by decide +kernel)
private theorem p1974582274877 : Nat.Prime 1974582274877 := pockCert 1974582274877 2 [(6952754489,1)] p6952754489 (by decide +kernel)
private theorem p1974629969177 : Nat.Prime 1974629969177 := pockCert 1974629969177 2 [(246828746147,1)] p246828746147 (by decide +kernel)
private theorem p1974659778407 : Nat.Prime 1974659778407 := pockCert 1974659778407 2 [(141047127029,1)] p141047127029 (by decide +kernel)
private theorem p1974667727573 : Nat.Prime 1974667727573 := pockCert 1974667727573 2 [(5437639,1)] p5437639 (by decide +kernel)
private theorem p1974683625953 : Nat.Prime 1974683625953 := pockCert 1974683625953 2 [(2682994057,1)] p2682994057 (by decide +kernel)
private theorem p1974763118813 : Nat.Prime 1974763118813 := pockCert 1974763118813 2 [(3953923,1)] p3953923 (by decide +kernel)
private theorem p1974781004927 : Nat.Prime 1974781004927 := pockCert 1974781004927 2 [(5152669,1)] p5152669 (by decide +kernel)
private theorem p1974796903763 : Nat.Prime 1974796903763 := pockCert 1974796903763 2 [(987398451881,1)] p987398451881 (by decide +kernel)
private theorem p1974898260347 : Nat.Prime 1974898260347 := pockCert 1974898260347 2 [(3291947,1)] p3291947 (by decide +kernel)
private theorem p1974922109333 : Nat.Prime 1974922109333 := pockCert 1974922109333 2 [(5166653,1)] p5166653 (by decide +kernel)
private theorem p1974947945897 : Nat.Prime 1974947945897 := pockCert 1974947945897 2 [(2531,1), (4481,1)] ⟨p2531, p4481⟩ (by decide +kernel)
private theorem p1974977757527 : Nat.Prime 1974977757527 := pockCert 1974977757527 2 [(34051340647,1)] p34051340647 (by decide +kernel)
private theorem p1975001606993 : Nat.Prime 1975001606993 := pockCert 1975001606993 2 [(2329011329,1)] p2329011329 (by decide +kernel)
private theorem p1975035393983 : Nat.Prime 1975035393983 := pockCert 1975035393983 2 [(29,1), (43,1), (1229,1)] ⟨p29, p43, p1229⟩ (by decide +kernel)
private theorem p1975065206273 : Nat.Prime 1975065206273 := pockCert 1975065206273 3 [(2,9), (29,1), (389,1)] ⟨p2, p29, p389⟩ (by decide +kernel)
private theorem p1975091043773 : Nat.Prime 1975091043773 := pockCert 1975091043773 2 [(11,1), (317,1), (3733,1)] ⟨p11, p317, p3733⟩ (by decide +kernel)
private theorem p1975106943857 : Nat.Prime 1975106943857 := pockCert 1975106943857 2 [(20611819,1)] p20611819 (by decide +kernel)
private theorem p1975144706813 : Nat.Prime 1975144706813 := pockCert 1975144706813 2 [(15896281,1)] p15896281 (by decide +kernel)
private theorem p1975287811817 : Nat.Prime 1975287811817 := pockCert 1975287811817 2 [(316147217,1)] p316147217 (by decide +kernel)
private theorem p1975297749857 : Nat.Prime 1975297749857 := pockCert 1975297749857 2 [(921314249,1)] p921314249 (by decide +kernel)
private theorem p1975305700307 : Nat.Prime 1975305700307 := pockCert 1975305700307 2 [(5951401,1)] p5951401 (by decide +kernel)
private theorem p1975327564127 : Nat.Prime 1975327564127 := pockCert 1975327564127 2 [(7,1), (149,1), (2297,1)] ⟨p7, p149, p2297⟩ (by decide +kernel)
private theorem p1975393156313 : Nat.Prime 1975393156313 := pockCert 1975393156313 2 [(246924144539,1)] p246924144539 (by decide +kernel)
private theorem p1975399119293 : Nat.Prime 1975399119293 := pockCert 1975399119293 2 [(493849779823,1)] p493849779823 (by decide +kernel)
private theorem p1975544221247 : Nat.Prime 1975544221247 := pockCert 1975544221247 2 [(987772110623,1)] p987772110623 (by decide +kernel)
private theorem p1975568074133 : Nat.Prime 1975568074133 := pockCert 1975568074133 2 [(493892018533,1)] p493892018533 (by decide +kernel)
private theorem p1975663487117 : Nat.Prime 1975663487117 := pockCert 1975663487117 2 [(33836807,1)] p33836807 (by decide +kernel)
private theorem p1975685352917 : Nat.Prime 1975685352917 := pockCert 1975685352917 2 [(44901939839,1)] p44901939839 (by decide +kernel)
private theorem p1975687340723 : Nat.Prime 1975687340723 := pockCert 1975687340723 2 [(987843670361,1)] p987843670361 (by decide +kernel)
private theorem p1975780768733 : Nat.Prime 1975780768733 := pockCert 1975780768733 3 [(23,1), (37,1), (113,1), (137,1)] ⟨p23, p37, p113, p137⟩ (by decide +kernel)
private theorem p1975812574517 : Nat.Prime 1975812574517 := pockCert 1975812574517 2 [(11,1), (565189,1)] ⟨p11, p565189⟩ (by decide +kernel)
private theorem p1975846368443 : Nat.Prime 1975846368443 := pockCert 1975846368443 2 [(7211118133,1)] p7211118133 (by decide +kernel)
private theorem p1975923896777 : Nat.Prime 1975923896777 := pockCert 1975923896777 2 [(1060045009,1)] p1060045009 (by decide +kernel)
private theorem p1975989498863 : Nat.Prime 1975989498863 := pockCert 1975989498863 2 [(2153,1), (3557,1)] ⟨p2153, p3557⟩ (by decide +kernel)
private theorem p1976019318353 : Nat.Prime 1976019318353 := pockCert 1976019318353 2 [(3925783,1)] p3925783 (by decide +kernel)
private theorem p1976092874057 : Nat.Prime 1976092874057 := pockCert 1976092874057 2 [(35287372751,1)] p35287372751 (by decide +kernel)
private theorem p1976361264587 : Nat.Prime 1976361264587 := pockCert 1976361264587 2 [(15232541,1)] p15232541 (by decide +kernel)
private theorem p1976403015863 : Nat.Prime 1976403015863 := pockCert 1976403015863 2 [(11,2), (37,1), (43,1), (193,1)] ⟨p11, p37, p43, p193⟩ (by decide +kernel)
private theorem p1976456696723 : Nat.Prime 1976456696723 := pockCert 1976456696723 2 [(33853871,1)] p33853871 (by decide +kernel)
private theorem p1976472602303 : Nat.Prime 1976472602303 := pockCert 1976472602303 2 [(47863433,1)] p47863433 (by decide +kernel)
private theorem p1976498449007 : Nat.Prime 1976498449007 := pockCert 1976498449007 2 [(189719567,1)] p189719567 (by decide +kernel)
private theorem p1976522307653 : Nat.Prime 1976522307653 := pockCert 1976522307653 2 [(494130576913,1)] p494130576913 (by decide +kernel)
private theorem p1976575990133 : Nat.Prime 1976575990133 := pockCert 1976575990133 2 [(7619917,1)] p7619917 (by decide +kernel)
private theorem p1976591896193 : Nat.Prime 1976591896193 := pockCert 1976591896193 3 [(2,7), (29,1), (379,1)] ⟨p2, p29, p379⟩ (by decide +kernel)
private theorem p1976615755403 : Nat.Prime 1976615755403 := pockCert 1976615755403 2 [(211,1), (16661,1)] ⟨p211, p16661⟩ (by decide +kernel)
private theorem p1976647567907 : Nat.Prime 1976647567907 := pockCert 1976647567907 2 [(11,1), (127,1), (3011,1)] ⟨p11, p127, p3011⟩ (by decide +kernel)
private theorem p1976695287143 : Nat.Prime 1976695287143 := pockCert 1976695287143 2 [(179797643,1)] p179797643 (by decide +kernel)
private theorem p1976705228723 : Nat.Prime 1976705228723 := pockCert 1976705228723 2 [(141193230623,1)] p141193230623 (by decide +kernel)
private theorem p1976729088617 : Nat.Prime 1976729088617 := pockCert 1976729088617 2 [(247091136077,1)] p247091136077 (by decide +kernel)
private theorem p1976758913687 : Nat.Prime 1976758913687 := pockCert 1976758913687 2 [(988379456843,1)] p988379456843 (by decide +kernel)
private theorem p1976776808837 : Nat.Prime 1976776808837 := pockCert 1976776808837 2 [(494194202209,1)] p494194202209 (by decide +kernel)
private theorem p1976808622637 : Nat.Prime 1976808622637 := pockCert 1976808622637 2 [(67,1), (149,1), (4001,1)] ⟨p67, p149, p4001⟩ (by decide +kernel)
private theorem p1976824529633 : Nat.Prime 1976824529633 := pockCert 1976824529633 2 [(61775766551,1)] p61775766551 (by decide +kernel)
private theorem p1976838448307 : Nat.Prime 1976838448307 := pockCert 1976838448307 2 [(5521895107,1)] p5521895107 (by decide +kernel)
private theorem p1976848390247 : Nat.Prime 1976848390247 := pockCert 1976848390247 2 [(2300057,1)] p2300057 (by decide +kernel)
private theorem p1976896111907 : Nat.Prime 1976896111907 := pockCert 1976896111907 2 [(67,1), (155453,1)] ⟨p67, p155453⟩ (by decide +kernel)
private theorem p1976919972953 : Nat.Prime 1976919972953 := pockCert 1976919972953 2 [(247114996619,1)] p247114996619 (by decide +kernel)
private theorem p1976927926667 : Nat.Prime 1976927926667 := pockCert 1976927926667 2 [(11,1), (43,1), (20143,1)] ⟨p11, p43, p20143⟩ (by decide +kernel)
private theorem p1976949799463 : Nat.Prime 1976949799463 := pockCert 1976949799463 2 [(89861354521,1)] p89861354521 (by decide +kernel)
private theorem p1977005476217 : Nat.Prime 1977005476217 := pockCert 1977005476217 3 [(2,3), (443,1), (863,1)] ⟨p2, p443, p863⟩ (by decide +kernel)
private theorem p1977116832077 : Nat.Prime 1977116832077 := pockCert 1977116832077 2 [(5784223,1)] p5784223 (by decide +kernel)
private theorem p1977148648613 : Nat.Prime 1977148648613 := pockCert 1977148648613 2 [(723700091,1)] p723700091 (by decide +kernel)
private theorem p1977172511183 : Nat.Prime 1977172511183 := pockCert 1977172511183 2 [(2090034367,1)] p2090034367 (by decide +kernel)
private theorem p1977182453963 : Nat.Prime 1977182453963 := pockCert 1977182453963 2 [(8689,1), (20903,1)] ⟨p8689, p20903⟩ (by decide +kernel)
private theorem p1977188419643 : Nat.Prime 1977188419643 := pockCert 1977188419643 2 [(988594209821,1)] p988594209821 (by decide +kernel)
private theorem p1977244099757 : Nat.Prime 1977244099757 := pockCert 1977244099757 2 [(21491783693,1)] p21491783693 (by decide +kernel)
private theorem p1977261997103 : Nat.Prime 1977261997103 := pockCert 1977261997103 2 [(2339,1), (5903,1)] ⟨p2339, p5903⟩ (by decide +kernel)
private theorem p1977277905923 : Nat.Prime 1977277905923 := pockCert 1977277905923 2 [(324463063,1)] p324463063 (by decide +kernel)
private theorem p1977315689627 : Nat.Prime 1977315689627 := pockCert 1977315689627 2 [(55645739,1)] p55645739 (by decide +kernel)
private theorem p1977333587297 : Nat.Prime 1977333587297 := pockCert 1977333587297 2 [(108216593,1)] p108216593 (by decide +kernel)
private theorem p1977387280793 : Nat.Prime 1977387280793 := pockCert 1977387280793 3 [(2,3), (7,1), (11,1), (2417,1)] ⟨p2, p7, p11, p2417⟩ (by decide +kernel)
private theorem p1977403190117 : Nat.Prime 1977403190117 := pockCert 1977403190117 2 [(913772269,1)] p913772269 (by decide +kernel)
private theorem p1977405178787 : Nat.Prime 1977405178787 := pockCert 1977405178787 2 [(71,1), (127,1), (281,1)] ⟨p71, p127, p281⟩ (by decide +kernel)
private theorem p1977444952397 : Nat.Prime 1977444952397 := pockCert 1977444952397 2 [(494361238099,1)] p494361238099 (by decide +kernel)
private theorem p1977554331887 : Nat.Prime 1977554331887 := pockCert 1977554331887 2 [(731885393,1)] p731885393 (by decide +kernel)
private theorem p1977594106997 : Nat.Prime 1977594106997 := pockCert 1977594106997 2 [(494398526749,1)] p494398526749 (by decide +kernel)
private theorem p1977602062067 : Nat.Prime 1977602062067 := pockCert 1977602062067 2 [(34096587277,1)] p34096587277 (by decide +kernel)
private theorem p1977612005927 : Nat.Prime 1977612005927 := pockCert 1977612005927 2 [(72540973,1)] p72540973 (by decide +kernel)
private theorem p1977673658417 : Nat.Prime 1977673658417 := pockCert 1977673658417 2 [(123604603651,1)] p123604603651 (by decide +kernel)
private theorem p1977689568893 : Nat.Prime 1977689568893 := pockCert 1977689568893 2 [(494422392223,1)] p494422392223 (by decide +kernel)
private theorem p1977731334197 : Nat.Prime 1977731334197 := pockCert 1977731334197 2 [(31094449,1)] p31094449 (by decide +kernel)
private theorem p1977739289543 : Nat.Prime 1977739289543 := pockCert 1977739289543 2 [(1709,1), (30773,1)] ⟨p1709, p30773⟩ (by decide +kernel)
private theorem p1977755200283 : Nat.Prime 1977755200283 := pockCert 1977755200283 2 [(42994678267,1)] p42994678267 (by decide +kernel)
private theorem p1977850666067 : Nat.Prime 1977850666067 := pockCert 1977850666067 2 [(6740819,1)] p6740819 (by decide +kernel)
private theorem p1977888455243 : Nat.Prime 1977888455243 := pockCert 1977888455243 2 [(253640479,1)] p253640479 (by decide +kernel)
private theorem p1977930222647 : Nat.Prime 1977930222647 := pockCert 1977930222647 2 [(1458713,1)] p1458713 (by decide +kernel)
private theorem p1977952100987 : Nat.Prime 1977952100987 := pockCert 1977952100987 2 [(70950287,1)] p70950287 (by decide +kernel)
private theorem p1977977957363 : Nat.Prime 1977977957363 := pockCert 1977977957363 2 [(27088909,1)] p27088909 (by decide +kernel)
private theorem p1977999835967 : Nat.Prime 1977999835967 := pockCert 1977999835967 2 [(1908209,1)] p1908209 (by decide +kernel)
private theorem p1978119175937 : Nat.Prime 1978119175937 := pockCert 1978119175937 2 [(5430097,1)] p5430097 (by decide +kernel)
private theorem p1978166912933 : Nat.Prime 1978166912933 := pockCert 1978166912933 2 [(20342303,1)] p20342303 (by decide +kernel)
private theorem p1978168901987 : Nat.Prime 1978168901987 := pockCert 1978168901987 2 [(37,1), (191,1), (373,1)] ⟨p37, p191, p373⟩ (by decide +kernel)
private theorem p1978208683277 : Nat.Prime 1978208683277 := pockCert 1978208683277 2 [(24170479,1)] p24170479 (by decide +kernel)
private theorem p1978238519507 : Nat.Prime 1978238519507 := pockCert 1978238519507 2 [(885514109,1)] p885514109 (by decide +kernel)
private theorem p1978246475873 : Nat.Prime 1978246475873 := pockCert 1978246475873 2 [(323665981,1)] p323665981 (by decide +kernel)
private theorem p1978389693197 : Nat.Prime 1978389693197 := pockCert 1978389693197 2 [(37,1), (281,1), (499,1)] ⟨p37, p281, p499⟩ (by decide +kernel)
private theorem p1978407595727 : Nat.Prime 1978407595727 := pockCert 1978407595727 2 [(14764235789,1)] p14764235789 (by decide +kernel)
private theorem p1978429476707 : Nat.Prime 1978429476707 := pockCert 1978429476707 2 [(3391543,1)] p3391543 (by decide +kernel)
private theorem p1978471249823 : Nat.Prime 1978471249823 := pockCert 1978471249823 2 [(190640899,1)] p190640899 (by decide +kernel)
private theorem p1978548829637 : Nat.Prime 1978548829637 := pockCert 1978548829637 2 [(2589723599,1)] p2589723599 (by decide +kernel)
private theorem p1978574689913 : Nat.Prime 1978574689913 := pockCert 1978574689913 2 [(780195067,1)] p780195067 (by decide +kernel)
private theorem p1978580657693 : Nat.Prime 1978580657693 := pockCert 1978580657693 2 [(305525117,1)] p305525117 (by decide +kernel)
private theorem p1978644314573 : Nat.Prime 1978644314573 := pockCert 1978644314573 2 [(1549,1), (44657,1)] ⟨p1549, p44657⟩ (by decide +kernel)
private theorem p1978733833793 : Nat.Prime 1978733833793 := pockCert 1978733833793 2 [(30917716153,1)] p30917716153 (by decide +kernel)
private theorem p1978763673983 : Nat.Prime 1978763673983 := pockCert 1978763673983 2 [(1093,1), (43313,1)] ⟨p1093, p43313⟩ (by decide +kernel)
private theorem p1978795503767 : Nat.Prime 1978795503767 := pockCert 1978795503767 2 [(9347963,1)] p9347963 (by decide +kernel)
private theorem p1978805450627 : Nat.Prime 1978805450627 := pockCert 1978805450627 2 [(989402725313,1)] p989402725313 (by decide +kernel)
private theorem p1978877068757 : Nat.Prime 1978877068757 := pockCert 1978877068757 2 [(27276797,1)] p27276797 (by decide +kernel)
private theorem p1979044182767 : Nat.Prime 1979044182767 := pockCert 1979044182767 2 [(32281411,1)] p32281411 (by decide +kernel)
private theorem p1979058109253 : Nat.Prime 1979058109253 := pockCert 1979058109253 2 [(2,2), (7,1), (56473,1)] ⟨p2, p7, p56473⟩ (by decide +kernel)
private theorem p1979121773813 : Nat.Prime 1979121773813 := pockCert 1979121773813 2 [(494780443453,1)] p494780443453 (by decide +kernel)
private theorem p1979201355953 : Nat.Prime 1979201355953 := pockCert 1979201355953 2 [(123700084747,1)] p123700084747 (by decide +kernel)
private theorem p1979211303833 : Nat.Prime 1979211303833 := pockCert 1979211303833 2 [(757,1), (3217,1)] ⟨p757, p3217⟩ (by decide +kernel)
private theorem p1979217272573 : Nat.Prime 1979217272573 := pockCert 1979217272573 2 [(321928639,1)] p321928639 (by decide +kernel)
private theorem p1979290887773 : Nat.Prime 1979290887773 := pockCert 1979290887773 2 [(4089443983,1)] p4089443983 (by decide +kernel)
private theorem p1979306804753 : Nat.Prime 1979306804753 := pockCert 1979306804753 2 [(26371067,1)] p26371067 (by decide +kernel)
private theorem p1979312773637 : Nat.Prime 1979312773637 := pockCert 1979312773637 2 [(1215794087,1)] p1215794087 (by decide +kernel)
private theorem p1979314763267 : Nat.Prime 1979314763267 := pockCert 1979314763267 2 [(989657381633,1)] p989657381633 (by decide +kernel)
private theorem p1979360525033 : Nat.Prime 1979360525033 := pockCert 1979360525033 2 [(775611491,1)] p775611491 (by decide +kernel)
private theorem p1979384400947 : Nat.Prime 1979384400947 := pockCert 1979384400947 2 [(989692200473,1)] p989692200473 (by decide +kernel)
private theorem p1979410266683 : Nat.Prime 1979410266683 := pockCert 1979410266683 2 [(695506067,1)] p695506067 (by decide +kernel)
private theorem p1979456029553 : Nat.Prime 1979456029553 := pockCert 1979456029553 2 [(123716001847,1)] p123716001847 (by decide +kernel)
private theorem p1979521690247 : Nat.Prime 1979521690247 := pockCert 1979521690247 2 [(3763349221,1)] p3763349221 (by decide +kernel)
private theorem p1979631127157 : Nat.Prime 1979631127157 := pockCert 1979631127157 2 [(92350771,1)] p92350771 (by decide +kernel)
private theorem p1979664953723 : Nat.Prime 1979664953723 := pockCert 1979664953723 2 [(324216337,1)] p324216337 (by decide +kernel)
private theorem p1979790313517 : Nat.Prime 1979790313517 := pockCert 1979790313517 2 [(494947578379,1)] p494947578379 (by decide +kernel)
private theorem p1979893788083 : Nat.Prime 1979893788083 := pockCert 1979893788083 2 [(141420984863,1)] p141420984863 (by decide +kernel)
private theorem p1979917667213 : Nat.Prime 1979917667213 := pockCert 1979917667213 2 [(6648749,1)] p6648749 (by decide +kernel)
private theorem p1979933586713 : Nat.Prime 1979933586713 := pockCert 1979933586713 2 [(2927891,1)] p2927891 (by decide +kernel)
private theorem p1979941546487 : Nat.Prime 1979941546487 := pockCert 1979941546487 2 [(23792227,1)] p23792227 (by decide +kernel)
private theorem p1980007215233 : Nat.Prime 1980007215233 := pockCert 1980007215233 2 [(5369249,1)] p5369249 (by decide +kernel)
private theorem p1980060945017 : Nat.Prime 1980060945017 := pockCert 1980060945017 2 [(11,1), (53,1), (4139,1)] ⟨p11, p53, p4139⟩ (by decide +kernel)
private theorem p1980150496277 : Nat.Prime 1980150496277 := pockCert 1980150496277 2 [(1524079,1)] p1524079 (by decide +kernel)
private theorem p1980246019853 : Nat.Prime 1980246019853 := pockCert 1980246019853 2 [(46176803,1)] p46176803 (by decide +kernel)
private theorem p1980251990153 : Nat.Prime 1980251990153 := pockCert 1980251990153 3 [(2,3), (43,1), (79,1), (379,1)] ⟨p2, p43, p79, p379⟩ (by decide +kernel)
private theorem p1980291792383 : Nat.Prime 1980291792383 := pockCert 1980291792383 2 [(990145896191,1)] p990145896191 (by decide +kernel)
private theorem p1980317664047 : Nat.Prime 1980317664047 := pockCert 1980317664047 2 [(43050384001,1)] p43050384001 (by decide +kernel)
private theorem p1980339555587 : Nat.Prime 1980339555587 := pockCert 1980339555587 3 [(7,1), (427039,1)] ⟨p7, p427039⟩ (by decide +kernel)
private theorem p1980357466937 : Nat.Prime 1980357466937 := pockCert 1980357466937 3 [(2,3), (534311,1)] ⟨p2, p534311⟩ (by decide +kernel)
private theorem p1980387319367 : Nat.Prime 1980387319367 := pockCert 1980387319367 2 [(13946389573,1)] p13946389573 (by decide +kernel)
private theorem p1980429113147 : Nat.Prime 1980429113147 := pockCert 1980429113147 2 [(3104120867,1)] p3104120867 (by decide +kernel)
private theorem p1980556487387 : Nat.Prime 1980556487387 := pockCert 1980556487387 2 [(739,1), (4523,1)] ⟨p739, p4523⟩ (by decide +kernel)
private theorem p1980699788303 : Nat.Prime 1980699788303 := pockCert 1980699788303 2 [(195065963,1)] p195065963 (by decide +kernel)
private theorem p1980745566077 : Nat.Prime 1980745566077 := pockCert 1980745566077 2 [(37,1), (39953,1)] ⟨p37, p39953⟩ (by decide +kernel)
private theorem p1980747556427 : Nat.Prime 1980747556427 := pockCert 1980747556427 2 [(760071971,1)] p760071971 (by decide +kernel)
private theorem p1980787363637 : Nat.Prime 1980787363637 := pockCert 1980787363637 2 [(495196840909,1)] p495196840909 (by decide +kernel)
private theorem p1980793334753 : Nat.Prime 1980793334753 := pockCert 1980793334753 2 [(61899791711,1)] p61899791711 (by decide +kernel)
private theorem p1980817219307 : Nat.Prime 1980817219307 := pockCert 1980817219307 2 [(1830699833,1)] p1830699833 (by decide +kernel)
private theorem p1980859017623 : Nat.Prime 1980859017623 := pockCert 1980859017623 5 [(2,1), (23,1), (37,1), (1471,1)] ⟨p2, p23, p37, p1471⟩ (by decide +kernel)
private theorem p1980938634683 : Nat.Prime 1980938634683 := pockCert 1980938634683 3 [(7,1), (337,1), (1093,1)] ⟨p7, p337, p1093⟩ (by decide +kernel)
private theorem p1980978443813 : Nat.Prime 1980978443813 := pockCert 1980978443813 2 [(15173,1), (94063,1)] ⟨p15173, p94063⟩ (by decide +kernel)
private theorem p1981008300923 : Nat.Prime 1981008300923 := pockCert 1981008300923 2 [(1408709,1)] p1408709 (by decide +kernel)
private theorem p1981073987357 : Nat.Prime 1981073987357 := pockCert 1981073987357 2 [(7392067117,1)] p7392067117 (by decide +kernel)
private theorem p1981087920983 : Nat.Prime 1981087920983 := pockCert 1981087920983 2 [(43067128717,1)] p43067128717 (by decide +kernel)
private theorem p1981177495463 : Nat.Prime 1981177495463 := pockCert 1981177495463 2 [(2890871,1)] p2890871 (by decide +kernel)
private theorem p1981201382333 : Nat.Prime 1981201382333 := pockCert 1981201382333 2 [(495300345583,1)] p495300345583 (by decide +kernel)
private theorem p1981247165903 : Nat.Prime 1981247165903 := pockCert 1981247165903 2 [(43302163,1)] p43302163 (by decide +kernel)
private theorem p1981342715927 : Nat.Prime 1981342715927 := pockCert 1981342715927 2 [(141524479709,1)] p141524479709 (by decide +kernel)
private theorem p1981366603793 : Nat.Prime 1981366603793 := pockCert 1981366603793 2 [(123835412737,1)] p123835412737 (by decide +kernel)
private theorem p1981374566447 : Nat.Prime 1981374566447 := pockCert 1981374566447 2 [(37,1), (53,1), (3301,1)] ⟨p37, p53, p3301⟩ (by decide +kernel)
private theorem p1981384519787 : Nat.Prime 1981384519787 := pockCert 1981384519787 2 [(52437001,1)] p52437001 (by decide +kernel)
private theorem p1981446231053 : Nat.Prime 1981446231053 := pockCert 1981446231053 2 [(953,1), (14221,1)] ⟨p953, p14221⟩ (by decide +kernel)
private theorem p1981575628763 : Nat.Prime 1981575628763 := pockCert 1981575628763 2 [(990787814381,1)] p990787814381 (by decide +kernel)
private theorem p1981599518033 : Nat.Prime 1981599518033 := pockCert 1981599518033 2 [(2344267,1)] p2344267 (by decide +kernel)
private theorem p1981613453507 : Nat.Prime 1981613453507 := pockCert 1981613453507 2 [(967,1), (2153,1)] ⟨p967, p2153⟩ (by decide +kernel)
private theorem p1981629379823 : Nat.Prime 1981629379823 := pockCert 1981629379823 2 [(250268929,1)] p250268929 (by decide +kernel)
private theorem p1981653269417 : Nat.Prime 1981653269417 := pockCert 1981653269417 2 [(10770323,1)] p10770323 (by decide +kernel)
private theorem p1981748829233 : Nat.Prime 1981748829233 := pockCert 1981748829233 2 [(15476609,1)] p15476609 (by decide +kernel)
private theorem p1981790637377 : Nat.Prime 1981790637377 := pockCert 1981790637377 3 [(2,6), (127,1), (991,1)] ⟨p2, p127, p991⟩ (by decide +kernel)
private theorem p1981798600883 : Nat.Prime 1981798600883 := pockCert 1981798600883 2 [(259194167,1)] p259194167 (by decide +kernel)
private theorem p1981852354967 : Nat.Prime 1981852354967 := pockCert 1981852354967 2 [(11,1), (637841,1)] ⟨p11, p637841⟩ (by decide +kernel)
private theorem p1981918055393 : Nat.Prime 1981918055393 := pockCert 1981918055393 3 [(2,5), (251393,1)] ⟨p2, p251393⟩ (by decide +kernel)
private theorem p1981924028213 : Nat.Prime 1981924028213 := pockCert 1981924028213 2 [(13391378569,1)] p13391378569 (by decide +kernel)
private theorem p1982067378593 : Nat.Prime 1982067378593 := pockCert 1982067378593 3 [(2,5), (71,1), (2221,1)] ⟨p2, p71, p2221⟩ (by decide +kernel)
private theorem p1982107199063 : Nat.Prime 1982107199063 := pockCert 1982107199063 2 [(263,1), (193771,1)] ⟨p263, p193771⟩ (by decide +kernel)
private theorem p1982139055727 : Nat.Prime 1982139055727 := pockCert 1982139055727 2 [(47700319,1)] p47700319 (by decide +kernel)
private theorem p1982172903713 : Nat.Prime 1982172903713 := pockCert 1982172903713 2 [(823,1), (11279,1)] ⟨p823, p11279⟩ (by decide +kernel)
private theorem p1982178876917 : Nat.Prime 1982178876917 := pockCert 1982178876917 2 [(70792102747,1)] p70792102747 (by decide +kernel)
private theorem p1982186841203 : Nat.Prime 1982186841203 := pockCert 1982186841203 2 [(23,1), (109,1), (613,1)] ⟨p23, p109, p613⟩ (by decide +kernel)
private theorem p1982252547173 : Nat.Prime 1982252547173 := pockCert 1982252547173 2 [(237908371,1)] p237908371 (by decide +kernel)
private theorem p1982465601293 : Nat.Prime 1982465601293 := pockCert 1982465601293 2 [(112359193,1)] p112359193 (by decide +kernel)
private theorem p1982467592507 : Nat.Prime 1982467592507 := pockCert 1982467592507 2 [(991233796253,1)] p991233796253 (by decide +kernel)
private theorem p1982507416997 : Nat.Prime 1982507416997 := pockCert 1982507416997 2 [(23,1), (29,1), (71,1), (457,1)] ⟨p23, p29, p71, p457⟩ (by decide +kernel)
private theorem p1982585075903 : Nat.Prime 1982585075903 := pockCert 1982585075903 2 [(683,1), (140897,1)] ⟨p683, p140897⟩ (by decide +kernel)
private theorem p1982608971257 : Nat.Prime 1982608971257 := pockCert 1982608971257 2 [(40342849,1)] p40342849 (by decide +kernel)
private theorem p1982626892867 : Nat.Prime 1982626892867 := pockCert 1982626892867 2 [(36059563,1)] p36059563 (by decide +kernel)
private theorem p1982640831953 : Nat.Prime 1982640831953 := pockCert 1982640831953 2 [(212547259,1)] p212547259 (by decide +kernel)
private theorem p1982680658183 : Nat.Prime 1982680658183 := pockCert 1982680658183 2 [(29,1), (179,1), (569,1)] ⟨p29, p179, p569⟩ (by decide +kernel)
private theorem p1982698580117 : Nat.Prime 1982698580117 := pockCert 1982698580117 2 [(406623991,1)] p406623991 (by decide +kernel)
private theorem p1982728450187 : Nat.Prime 1982728450187 := pockCert 1982728450187 2 [(163,1), (35023,1)] ⟨p163, p35023⟩ (by decide +kernel)
private theorem p1982746372337 : Nat.Prime 1982746372337 := pockCert 1982746372337 2 [(43,1), (53,1), (2521,1)] ⟨p43, p53, p2521⟩ (by decide +kernel)
private theorem p1982760311843 : Nat.Prime 1982760311843 := pockCert 1982760311843 2 [(991380155921,1)] p991380155921 (by decide +kernel)
private theorem p1982770268663 : Nat.Prime 1982770268663 := pockCert 1982770268663 2 [(496437223,1)] p496437223 (by decide +kernel)
private theorem p1982778234137 : Nat.Prime 1982778234137 := pockCert 1982778234137 2 [(35406754181,1)] p35406754181 (by decide +kernel)
private theorem p1982784208253 : Nat.Prime 1982784208253 := pockCert 1982784208253 2 [(495696052063,1)] p495696052063 (by decide +kernel)
private theorem p1982847932717 : Nat.Prime 1982847932717 := pockCert 1982847932717 2 [(1913945881,1)] p1913945881 (by decide +kernel)
private theorem p1982873821073 : Nat.Prime 1982873821073 := pockCert 1982873821073 2 [(5388244079,1)] p5388244079 (by decide +kernel)
private theorem p1982919623963 : Nat.Prime 1982919623963 := pockCert 1982919623963 2 [(113,1), (35897,1)] ⟨p113, p35897⟩ (by decide +kernel)
private theorem p1982967418847 : Nat.Prime 1982967418847 := pockCert 1982967418847 2 [(10273,1), (16823,1)] ⟨p10273, p16823⟩ (by decide +kernel)
private theorem p1982969410313 : Nat.Prime 1982969410313 := pockCert 1982969410313 3 [(2,3), (11,1), (29,1), (1187,1)] ⟨p2, p11, p29, p1187⟩ (by decide +kernel)
private theorem p1982999282423 : Nat.Prime 1982999282423 := pockCert 1982999282423 2 [(4255363267,1)] p4255363267 (by decide +kernel)
private theorem p1983009239843 : Nat.Prime 1983009239843 := pockCert 1983009239843 2 [(36740083,1)] p36740083 (by decide +kernel)
private theorem p1983017205797 : Nat.Prime 1983017205797 := pockCert 1983017205797 2 [(11,1), (800977,1)] ⟨p11, p800977⟩ (by decide +kernel)
private theorem p1983047078267 : Nat.Prime 1983047078267 := pockCert 1983047078267 2 [(8254373,1)] p8254373 (by decide +kernel)
private theorem p1983086908577 : Nat.Prime 1983086908577 := pockCert 1983086908577 3 [(2,5), (197,1), (1873,1)] ⟨p2, p197, p1873⟩ (by decide +kernel)
private theorem p1983088900103 : Nat.Prime 1983088900103 := pockCert 1983088900103 2 [(26114579,1)] p26114579 (by decide +kernel)
private theorem p1983104832347 : Nat.Prime 1983104832347 := pockCert 1983104832347 2 [(90141128743,1)] p90141128743 (by decide +kernel)
private theorem p1983118773113 : Nat.Prime 1983118773113 := pockCert 1983118773113 2 [(247889846639,1)] p247889846639 (by decide +kernel)
private theorem p1983152629463 : Nat.Prime 1983152629463 := pockCert 1983152629463 2 [(13948379,1)] p13948379 (by decide +kernel)
private theorem p1983166570397 : Nat.Prime 1983166570397 := pockCert 1983166570397 2 [(14782541,1)] p14782541 (by decide +kernel)
private theorem p1983184494527 : Nat.Prime 1983184494527 := pockCert 1983184494527 2 [(3136253,1)] p3136253 (by decide +kernel)
private theorem p1983333865427 : Nat.Prime 1983333865427 := pockCert 1983333865427 2 [(2,1), (43,1), (107,1), (211,1)] ⟨p2, p43, p107, p211⟩ (by decide +kernel)
private theorem p1983373698617 : Nat.Prime 1983373698617 := pockCert 1983373698617 3 [(2,3), (29,1), (10091,1)] ⟨p2, p29, p10091⟩ (by decide +kernel)
private theorem p1983471291623 : Nat.Prime 1983471291623 := pockCert 1983471291623 2 [(127,1), (16829,1)] ⟨p127, p16829⟩ (by decide +kernel)
private theorem p1983501167513 : Nat.Prime 1983501167513 := pockCert 1983501167513 3 [(2,3), (1137313,1)] ⟨p2, p1137313⟩ (by decide +kernel)
private theorem p1983535027127 : Nat.Prime 1983535027127 := pockCert 1983535027127 2 [(8997011,1)] p8997011 (by decide +kernel)
private theorem p1983612706157 : Nat.Prime 1983612706157 := pockCert 1983612706157 2 [(495903176539,1)] p495903176539 (by decide +kernel)
private theorem p1983662501207 : Nat.Prime 1983662501207 := pockCert 1983662501207 2 [(2197589,1)] p2197589 (by decide +kernel)
private theorem p1983740182733 : Nat.Prime 1983740182733 := pockCert 1983740182733 2 [(60193597,1)] p60193597 (by decide +kernel)
private theorem p1983750142013 : Nat.Prime 1983750142013 := pockCert 1983750142013 2 [(2770600757,1)] p2770600757 (by decide +kernel)
private theorem p1983782011877 : Nat.Prime 1983782011877 := pockCert 1983782011877 2 [(70849357567,1)] p70849357567 (by decide +kernel)
private theorem p1983923437487 : Nat.Prime 1983923437487 := pockCert 1983923437487 2 [(4258571,1)] p4258571 (by decide +kernel)
private theorem p1983949332863 : Nat.Prime 1983949332863 := pockCert 1983949332863 2 [(741940663,1)] p741940663 (by decide +kernel)
private theorem p1983965268563 : Nat.Prime 1983965268563 := pockCert 1983965268563 2 [(8022569,1)] p8022569 (by decide +kernel)
private theorem p1983979212353 : Nat.Prime 1983979212353 := pockCert 1983979212353 3 [(2,6), (29,1), (1061,1)] ⟨p2, p29, p1061⟩ (by decide +kernel)
private theorem p1983989172233 : Nat.Prime 1983989172233 := pockCert 1983989172233 2 [(247998646529,1)] p247998646529 (by decide +kernel)
private theorem p1984021044017 : Nat.Prime 1984021044017 := pockCert 1984021044017 2 [(1798189,1)] p1798189 (by decide +kernel)
private theorem p1984084788353 : Nat.Prime 1984084788353 := pockCert 1984084788353 2 [(80314313,1)] p80314313 (by decide +kernel)
private theorem p1984132597277 : Nat.Prime 1984132597277 := pockCert 1984132597277 2 [(496033149319,1)] p496033149319 (by decide +kernel)
private theorem p1984138573433 : Nat.Prime 1984138573433 := pockCert 1984138573433 2 [(248017321679,1)] p248017321679 (by decide +kernel)
private theorem p1984180406777 : Nat.Prime 1984180406777 := pockCert 1984180406777 2 [(1973021,1)] p1973021 (by decide +kernel)
private theorem p1984204311743 : Nat.Prime 1984204311743 := pockCert 1984204311743 2 [(25545283,1)] p25545283 (by decide +kernel)
private theorem p1984210288007 : Nat.Prime 1984210288007 := pockCert 1984210288007 2 [(1487414009,1)] p1487414009 (by decide +kernel)
private theorem p1984218256373 : Nat.Prime 1984218256373 := pockCert 1984218256373 2 [(3455887,1)] p3455887 (by decide +kernel)
private theorem p1984228216853 : Nat.Prime 1984228216853 := pockCert 1984228216853 2 [(3340969,1)] p3340969 (by decide +kernel)
private theorem p1984252122107 : Nat.Prime 1984252122107 := pockCert 1984252122107 2 [(5194377283,1)] p5194377283 (by decide +kernel)
private theorem p1984289972387 : Nat.Prime 1984289972387 := pockCert 1984289972387 2 [(5560073,1)] p5560073 (by decide +kernel)
private theorem p1984323838733 : Nat.Prime 1984323838733 := pockCert 1984323838733 2 [(496080959683,1)] p496080959683 (by decide +kernel)
private theorem p1984419462917 : Nat.Prime 1984419462917 := pockCert 1984419462917 2 [(1936223,1)] p1936223 (by decide +kernel)
private theorem p1984443369323 : Nat.Prime 1984443369323 := pockCert 1984443369323 2 [(992221684661,1)] p992221684661 (by decide +kernel)
private theorem p1984473252533 : Nat.Prime 1984473252533 := pockCert 1984473252533 2 [(1010424263,1)] p1010424263 (by decide +kernel)
private theorem p1984552942193 : Nat.Prime 1984552942193 := pockCert 1984552942193 3 [(2,4), (317,1), (547,1)] ⟨p2, p317, p547⟩ (by decide +kernel)
private theorem p1984600756757 : Nat.Prime 1984600756757 := pockCert 1984600756757 2 [(35366041,1)] p35366041 (by decide +kernel)
private theorem p1984642594973 : Nat.Prime 1984642594973 := pockCert 1984642594973 2 [(231526201,1)] p231526201 (by decide +kernel)
private theorem p1984696387613 : Nat.Prime 1984696387613 := pockCert 1984696387613 2 [(2,2), (764143,1)] ⟨p2, p764143⟩ (by decide +kernel)
private theorem p1984706349293 : Nat.Prime 1984706349293 := pockCert 1984706349293 2 [(21572895101,1)] p21572895101 (by decide +kernel)
private theorem p1984712326313 : Nat.Prime 1984712326313 := pockCert 1984712326313 2 [(27531799,1)] p27531799 (by decide +kernel)
private theorem p1984760142797 : Nat.Prime 1984760142797 := pockCert 1984760142797 2 [(1912373,1)] p1912373 (by decide +kernel)
private theorem p1984825891403 : Nat.Prime 1984825891403 := pockCert 1984825891403 2 [(73030609,1)] p73030609 (by decide +kernel)
private theorem p1984855777493 : Nat.Prime 1984855777493 := pockCert 1984855777493 2 [(304239083,1)] p304239083 (by decide +kernel)
private theorem p1984897618397 : Nat.Prime 1984897618397 := pockCert 1984897618397 2 [(11,1), (23,1), (67,1), (457,1)] ⟨p11, p23, p67, p457⟩ (by decide +kernel)
private theorem p1984905588143 : Nat.Prime 1984905588143 := pockCert 1984905588143 2 [(992452794071,1)] p992452794071 (by decide +kernel)
private theorem p1984977316577 : Nat.Prime 1984977316577 := pockCert 1984977316577 2 [(5011759,1)] p5011759 (by decide +kernel)
private theorem p1985007203807 : Nat.Prime 1985007203807 := pockCert 1985007203807 2 [(90227600173,1)] p90227600173 (by decide +kernel)
private theorem p1985031113753 : Nat.Prime 1985031113753 := pockCert 1985031113753 2 [(3703416257,1)] p3703416257 (by decide +kernel)
private theorem p1985047053797 : Nat.Prime 1985047053797 := pockCert 1985047053797 2 [(43,1), (779111,1)] ⟨p43, p779111⟩ (by decide +kernel)
private theorem p1985160628463 : Nat.Prime 1985160628463 := pockCert 1985160628463 2 [(90234574021,1)] p90234574021 (by decide +kernel)
private theorem p1985208450347 : Nat.Prime 1985208450347 := pockCert 1985208450347 2 [(9566071,1)] p9566071 (by decide +kernel)
private theorem p1985240331923 : Nat.Prime 1985240331923 := pockCert 1985240331923 2 [(35439329,1)] p35439329 (by decide +kernel)
private theorem p1985288154767 : Nat.Prime 1985288154767 := pockCert 1985288154767 5 [(2,1), (7,1), (160141,1)] ⟨p2, p7, p160141⟩ (by decide +kernel)
private theorem p1985304095843 : Nat.Prime 1985304095843 := pockCert 1985304095843 2 [(23084931347,1)] p23084931347 (by decide +kernel)
private theorem p1985328007577 : Nat.Prime 1985328007577 := pockCert 1985328007577 2 [(10655017,1)] p10655017 (by decide +kernel)
private theorem p1985333985533 : Nat.Prime 1985333985533 := pockCert 1985333985533 2 [(418141109,1)] p418141109 (by decide +kernel)
private theorem p1985399743643 : Nat.Prime 1985399743643 := pockCert 1985399743643 2 [(11659481,1)] p11659481 (by decide +kernel)
private theorem p1985543219663 : Nat.Prime 1985543219663 := pockCert 1985543219663 2 [(513591107,1)] p513591107 (by decide +kernel)
private theorem p1985567132837 : Nat.Prime 1985567132837 := pockCert 1985567132837 2 [(26932439,1)] p26932439 (by decide +kernel)
private theorem p1985718586283 : Nat.Prime 1985718586283 := pockCert 1985718586283 2 [(3267371,1)] p3267371 (by decide +kernel)
private theorem p1985764422017 : Nat.Prime 1985764422017 := pockCert 1985764422017 3 [(2,7), (224743,1)] ⟨p2, p224743⟩ (by decide +kernel)
private theorem p1985844137597 : Nat.Prime 1985844137597 := pockCert 1985844137597 2 [(302904841,1)] p302904841 (by decide +kernel)
private theorem p1985933819537 : Nat.Prime 1985933819537 := pockCert 1985933819537 2 [(1831853,1)] p1831853 (by decide +kernel)
private theorem p1985963713967 : Nat.Prime 1985963713967 := pockCert 1985963713967 2 [(50639087,1)] p50639087 (by decide +kernel)
private theorem p1985973678827 : Nat.Prime 1985973678827 := pockCert 1985973678827 2 [(34240925497,1)] p34240925497 (by decide +kernel)
private theorem p1986005566547 : Nat.Prime 1986005566547 := pockCert 1986005566547 2 [(993002783273,1)] p993002783273 (by decide +kernel)
private theorem p1986021510503 : Nat.Prime 1986021510503 := pockCert 1986021510503 2 [(757,1), (2647,1)] ⟨p757, p2647⟩ (by decide +kernel)
private theorem p1986077314853 : Nat.Prime 1986077314853 := pockCert 1986077314853 2 [(53,1), (163,1), (617,1)] ⟨p53, p163, p617⟩ (by decide +kernel)
private theorem p1986083293937 : Nat.Prime 1986083293937 := pockCert 1986083293937 2 [(12840613,1)] p12840613 (by decide +kernel)
private theorem p1986123154727 : Nat.Prime 1986123154727 := pockCert 1986123154727 2 [(56717207,1)] p56717207 (by decide +kernel)
private theorem p1986250711943 : Nat.Prime 1986250711943 := pockCert 1986250711943 2 [(2943649,1)] p2943649 (by decide +kernel)
private theorem p1986260677523 : Nat.Prime 1986260677523 := pockCert 1986260677523 2 [(597911101,1)] p597911101 (by decide +kernel)
private theorem p1986332430437 : Nat.Prime 1986332430437 := pockCert 1986332430437 2 [(11548444363,1)] p11548444363 (by decide +kernel)
private theorem p1986346382543 : Nat.Prime 1986346382543 := pockCert 1986346382543 2 [(26842518683,1)] p26842518683 (by decide +kernel)
private theorem p1986362327867 : Nat.Prime 1986362327867 := pockCert 1986362327867 2 [(9553769,1)] p9553769 (by decide +kernel)
private theorem p1986380266433 : Nat.Prime 1986380266433 := pockCert 1986380266433 2 [(31037191663,1)] p31037191663 (by decide +kernel)
private theorem p1986513811637 : Nat.Prime 1986513811637 := pockCert 1986513811637 2 [(335333189,1)] p335333189 (by decide +kernel)
private theorem p1986523777877 : Nat.Prime 1986523777877 := pockCert 1986523777877 2 [(45148267679,1)] p45148267679 (by decide +kernel)
private theorem p1986705167813 : Nat.Prime 1986705167813 := pockCert 1986705167813 2 [(28641733,1)] p28641733 (by decide +kernel)
private theorem p1986739054763 : Nat.Prime 1986739054763 := pockCert 1986739054763 2 [(12900902953,1)] p12900902953 (by decide +kernel)
private theorem p1986753008297 : Nat.Prime 1986753008297 := pockCert 1986753008297 2 [(1223370079,1)] p1223370079 (by decide +kernel)
private theorem p1986858658073 : Nat.Prime 1986858658073 := pockCert 1986858658073 2 [(43,1), (299681,1)] ⟨p43, p299681⟩ (by decide +kernel)
private theorem p1986912480737 : Nat.Prime 1986912480737 := pockCert 1986912480737 2 [(62091015023,1)] p62091015023 (by decide +kernel)
private theorem p1986930421787 : Nat.Prime 1986930421787 := pockCert 1986930421787 2 [(963593803,1)] p963593803 (by decide +kernel)
private theorem p1986938395613 : Nat.Prime 1986938395613 := pockCert 1986938395613 2 [(4642379429,1)] p4642379429 (by decide +kernel)
private theorem p1986968297603 : Nat.Prime 1986968297603 := pockCert 1986968297603 2 [(12575748719,1)] p12575748719 (by decide +kernel)
private theorem p1987010160767 : Nat.Prime 1987010160767 := pockCert 1987010160767 2 [(26851488659,1)] p26851488659 (by decide +kernel)
private theorem p1987201540847 : Nat.Prime 1987201540847 := pockCert 1987201540847 2 [(2448553,1)] p2448553 (by decide +kernel)
private theorem p1987271317127 : Nat.Prime 1987271317127 := pockCert 1987271317127 2 [(26855017799,1)] p26855017799 (by decide +kernel)
private theorem p1987303215263 : Nat.Prime 1987303215263 := pockCert 1987303215263 2 [(10379839,1)] p10379839 (by decide +kernel)
private theorem p1987446760043 : Nat.Prime 1987446760043 := pockCert 1987446760043 2 [(796891243,1)] p796891243 (by decide +kernel)
private theorem p1987582334873 : Nat.Prime 1987582334873 := pockCert 1987582334873 2 [(74318813,1)] p74318813 (by decide +kernel)
private theorem p1987590310007 : Nat.Prime 1987590310007 := pockCert 1987590310007 2 [(320475703,1)] p320475703 (by decide +kernel)
private theorem p1987600278947 : Nat.Prime 1987600278947 := pockCert 1987600278947 2 [(2320873,1)] p2320873 (by decide +kernel)
private theorem p1987648130207 : Nat.Prime 1987648130207 := pockCert 1987648130207 2 [(79,1), (113,1), (709,1)] ⟨p79, p113, p709⟩ (by decide +kernel)
private theorem p1987656105473 : Nat.Prime 1987656105473 := pockCert 1987656105473 2 [(3882140831,1)] p3882140831 (by decide +kernel)
private theorem p1987678037537 : Nat.Prime 1987678037537 := pockCert 1987678037537 2 [(11214107,1)] p11214107 (by decide +kernel)
private theorem p1987751809913 : Nat.Prime 1987751809913 := pockCert 1987751809913 2 [(1414319,1)] p1414319 (by decide +kernel)
private theorem p1987829571467 : Nat.Prime 1987829571467 := pockCert 1987829571467 2 [(18052469,1)] p18052469 (by decide +kernel)
private theorem p1987845522743 : Nat.Prime 1987845522743 := pockCert 1987845522743 2 [(1550581531,1)] p1550581531 (by decide +kernel)
private theorem p1987887395147 : Nat.Prime 1987887395147 := pockCert 1987887395147 2 [(129133909,1)] p129133909 (by decide +kernel)
private theorem p1987941231743 : Nat.Prime 1987941231743 := pockCert 1987941231743 2 [(13328827,1)] p13328827 (by decide +kernel)
private theorem p1987967153327 : Nat.Prime 1987967153327 := pockCert 1987967153327 2 [(3678791,1)] p3678791 (by decide +kernel)
private theorem p1987997063057 : Nat.Prime 1987997063057 := pockCert 1987997063057 3 [(2,4), (29,1), (10259,1)] ⟨p2, p29, p10259⟩ (by decide +kernel)
private theorem p1988068847327 : Nat.Prime 1988068847327 := pockCert 1988068847327 2 [(994034423663,1)] p994034423663 (by decide +kernel)
private theorem p1988084799563 : Nat.Prime 1988084799563 := pockCert 1988084799563 2 [(53,1), (31817,1)] ⟨p53, p31817⟩ (by decide +kernel)
private theorem p1988116704227 : Nat.Prime 1988116704227 := pockCert 1988116704227 5 [(2,1), (37,1), (127,1), (239,1)] ⟨p2, p37, p127, p239⟩ (by decide +kernel)
private theorem p1988156585417 : Nat.Prime 1988156585417 := pockCert 1988156585417 3 [(2,3), (37,1), (10487,1)] ⟨p2, p37, p10487⟩ (by decide +kernel)
private theorem p1988198461097 : Nat.Prime 1988198461097 := pockCert 1988198461097 3 [(2,3), (23,1), (29,1), (571,1)] ⟨p2, p23, p29, p571⟩ (by decide +kernel)
private theorem p1988246319557 : Nat.Prime 1988246319557 := pockCert 1988246319557 2 [(1201,1), (10459,1)] ⟨p1201, p10459⟩ (by decide +kernel)
private theorem p1988284207913 : Nat.Prime 1988284207913 := pockCert 1988284207913 2 [(248535525989,1)] p248535525989 (by decide +kernel)
private theorem p1988348020697 : Nat.Prime 1988348020697 := pockCert 1988348020697 2 [(248543502587,1)] p248543502587 (by decide +kernel)
private theorem p1988389898393 : Nat.Prime 1988389898393 := pockCert 1988389898393 2 [(5780203193,1)] p5780203193 (by decide +kernel)
private theorem p1988523511133 : Nat.Prime 1988523511133 := pockCert 1988523511133 2 [(66399209,1)] p66399209 (by decide +kernel)
private theorem p1988539465193 : Nat.Prime 1988539465193 := pockCert 1988539465193 2 [(79086043,1)] p79086043 (by decide +kernel)
private theorem p1988619236453 : Nat.Prime 1988619236453 := pockCert 1988619236453 2 [(497154809113,1)] p497154809113 (by decide +kernel)
private theorem p1988629207973 : Nat.Prime 1988629207973 := pockCert 1988629207973 2 [(11,2), (79907,1)] ⟨p11, p79907⟩ (by decide +kernel)
private theorem p1988659122683 : Nat.Prime 1988659122683 := pockCert 1988659122683 2 [(23123943287,1)] p23123943287 (by decide +kernel)
private theorem p1988677071617 : Nat.Prime 1988677071617 := pockCert 1988677071617 3 [(2,8), (317,1), (1009,1)] ⟨p2, p317, p1009⟩ (by decide +kernel)
private theorem p1988685048947 : Nat.Prime 1988685048947 := pockCert 1988685048947 2 [(994342524473,1)] p994342524473 (by decide +kernel)
private theorem p1988724935837 : Nat.Prime 1988724935837 := pockCert 1988724935837 2 [(497181233959,1)] p497181233959 (by decide +kernel)
private theorem p1988756845637 : Nat.Prime 1988756845637 := pockCert 1988756845637 2 [(45199019219,1)] p45199019219 (by decide +kernel)
private theorem p1988762828753 : Nat.Prime 1988762828753 := pockCert 1988762828753 3 [(2,4), (359,1), (1171,1)] ⟨p2, p359, p1171⟩ (by decide +kernel)
private theorem p1988802716423 : Nat.Prime 1988802716423 := pockCert 1988802716423 2 [(994401358211,1)] p994401358211 (by decide +kernel)
private theorem p1988868531953 : Nat.Prime 1988868531953 := pockCert 1988868531953 2 [(124304283247,1)] p124304283247 (by decide +kernel)
private theorem p1988876509667 : Nat.Prime 1988876509667 := pockCert 1988876509667 2 [(127,1), (13577,1)] ⟨p127, p13577⟩ (by decide +kernel)
private theorem p1988994182807 : Nat.Prime 1988994182807 := pockCert 1988994182807 2 [(6586073453,1)] p6586073453 (by decide +kernel)
private theorem p1988996177297 : Nat.Prime 1988996177297 := pockCert 1988996177297 3 [(2,4), (337,1), (3089,1)] ⟨p2, p337, p3089⟩ (by decide +kernel)
private theorem p1989026094767 : Nat.Prime 1989026094767 := pockCert 1989026094767 2 [(994513047383,1)] p994513047383 (by decide +kernel)
private theorem p1989115848527 : Nat.Prime 1989115848527 := pockCert 1989115848527 2 [(23,1), (37,1), (35401,1)] ⟨p23, p37, p35401⟩ (by decide +kernel)
private theorem p1989187652993 : Nat.Prime 1989187652993 := pockCert 1989187652993 2 [(15540528539,1)] p15540528539 (by decide +kernel)
private theorem p1989241507193 : Nat.Prime 1989241507193 := pockCert 1989241507193 2 [(1460281,1)] p1460281 (by decide +kernel)
private theorem p1989251480273 : Nat.Prime 1989251480273 := pockCert 1989251480273 3 [(2,4), (222023,1)] ⟨p2, p222023⟩ (by decide +kernel)
private theorem p1989265442627 : Nat.Prime 1989265442627 := pockCert 1989265442627 2 [(11,1), (161869,1)] ⟨p11, p161869⟩ (by decide +kernel)
private theorem p1989395095397 : Nat.Prime 1989395095397 := pockCert 1989395095397 2 [(497348773849,1)] p497348773849 (by decide +kernel)
private theorem p1989425015867 : Nat.Prime 1989425015867 := pockCert 1989425015867 2 [(14010035323,1)] p14010035323 (by decide +kernel)
private theorem p1989432994697 : Nat.Prime 1989432994697 := pockCert 1989432994697 3 [(2,3), (431,1), (1597,1)] ⟨p2, p431, p1597⟩ (by decide +kernel)
private theorem p1989466904903 : Nat.Prime 1989466904903 := pockCert 1989466904903 2 [(1674971,1)] p1674971 (by decide +kernel)
private theorem p1989480868013 : Nat.Prime 1989480868013 := pockCert 1989480868013 2 [(60207023,1)] p60207023 (by decide +kernel)
private theorem p1989490841693 : Nat.Prime 1989490841693 := pockCert 1989490841693 2 [(65955803,1)] p65955803 (by decide +kernel)
private theorem p1989546694763 : Nat.Prime 1989546694763 := pockCert 1989546694763 2 [(2979407,1)] p2979407 (by decide +kernel)
private theorem p1989642444707 : Nat.Prime 1989642444707 := pockCert 1989642444707 2 [(673541789,1)] p673541789 (by decide +kernel)
private theorem p1989762135377 : Nat.Prime 1989762135377 := pockCert 1989762135377 2 [(43,1), (197,1), (421,1)] ⟨p43, p197, p421⟩ (by decide +kernel)
private theorem p1989831956597 : Nat.Prime 1989831956597 := pockCert 1989831956597 2 [(5534629,1)] p5534629 (by decide +kernel)
private theorem p1989849910823 : Nat.Prime 1989849910823 := pockCert 1989849910823 2 [(609262067,1)] p609262067 (by decide +kernel)
private theorem p1989873849917 : Nat.Prime 1989873849917 := pockCert 1989873849917 2 [(11893477,1)] p11893477 (by decide +kernel)
private theorem p1989905768933 : Nat.Prime 1989905768933 := pockCert 1989905768933 2 [(17154360077,1)] p17154360077 (by decide +kernel)
private theorem p1989951652967 : Nat.Prime 1989951652967 := pockCert 1989951652967 2 [(994975826483,1)] p994975826483 (by decide +kernel)
private theorem p1989975592673 : Nat.Prime 1989975592673 := pockCert 1989975592673 2 [(62186737271,1)] p62186737271 (by decide +kernel)
private theorem p1990041427607 : Nat.Prime 1990041427607 := pockCert 1990041427607 2 [(191,1), (753803,1)] ⟨p191, p753803⟩ (by decide +kernel)
private theorem p1990055392733 : Nat.Prime 1990055392733 := pockCert 1990055392733 2 [(45228531653,1)] p45228531653 (by decide +kernel)
private theorem p1990095293363 : Nat.Prime 1990095293363 := pockCert 1990095293363 2 [(90458876971,1)] p90458876971 (by decide +kernel)
private theorem p1990151154917 : Nat.Prime 1990151154917 := pockCert 1990151154917 2 [(497537788729,1)] p497537788729 (by decide +kernel)
private theorem p1990264875503 : Nat.Prime 1990264875503 := pockCert 1990264875503 2 [(5409181,1)] p5409181 (by decide +kernel)
private theorem p1990384584893 : Nat.Prime 1990384584893 := pockCert 1990384584893 2 [(71689403,1)] p71689403 (by decide +kernel)
private theorem p1990390570457 : Nat.Prime 1990390570457 := pockCert 1990390570457 2 [(506718577,1)] p506718577 (by decide +kernel)
private theorem p1990400546417 : Nat.Prime 1990400546417 := pockCert 1990400546417 2 [(5408697137,1)] p5408697137 (by decide +kernel)
private theorem p1990438455293 : Nat.Prime 1990438455293 := pockCert 1990438455293 2 [(23,1), (300043,1)] ⟨p23, p300043⟩ (by decide +kernel)
private theorem p1990454417033 : Nat.Prime 1990454417033 := pockCert 1990454417033 2 [(29,1), (72577,1)] ⟨p29, p72577⟩ (by decide +kernel)
private theorem p1990520259887 : Nat.Prime 1990520259887 := pockCert 1990520259887 2 [(6641399,1)] p6641399 (by decide +kernel)
private theorem p1990558169903 : Nat.Prime 1990558169903 := pockCert 1990558169903 2 [(36036029,1)] p36036029 (by decide +kernel)
private theorem p1990592089697 : Nat.Prime 1990592089697 := pockCert 1990592089697 2 [(3040223,1)] p3040223 (by decide +kernel)
private theorem p1990630000397 : Nat.Prime 1990630000397 := pockCert 1990630000397 2 [(1501859,1)] p1501859 (by decide +kernel)
private theorem p1990701832187 : Nat.Prime 1990701832187 := pockCert 1990701832187 2 [(10203181,1)] p10203181 (by decide +kernel)
private theorem p1990717794983 : Nat.Prime 1990717794983 := pockCert 1990717794983 2 [(17133887,1)] p17133887 (by decide +kernel)
private theorem p1990759697627 : Nat.Prime 1990759697627 := pockCert 1990759697627 2 [(6182483533,1)] p6182483533 (by decide +kernel)
private theorem p1990767679133 : Nat.Prime 1990767679133 := pockCert 1990767679133 2 [(23,1), (309121,1)] ⟨p23, p309121⟩ (by decide +kernel)
private theorem p1990807586903 : Nat.Prime 1990807586903 := pockCert 1990807586903 2 [(2544833,1)] p2544833 (by decide +kernel)
private theorem p1990821554717 : Nat.Prime 1990821554717 := pockCert 1990821554717 2 [(2,2), (67,1), (5657,1)] ⟨p2, p67, p5657⟩ (by decide +kernel)
private theorem p1990837517993 : Nat.Prime 1990837517993 := pockCert 1990837517993 2 [(248854689749,1)] p248854689749 (by decide +kernel)
private theorem p1990999149767 : Nat.Prime 1990999149767 := pockCert 1990999149767 2 [(2065879,1)] p2065879 (by decide +kernel)
private theorem p1991078970347 : Nat.Prime 1991078970347 := pockCert 1991078970347 2 [(6592976723,1)] p6592976723 (by decide +kernel)
private theorem p1991126863463 : Nat.Prime 1991126863463 := pockCert 1991126863463 3 [(23,1), (137,1), (3119,1)] ⟨p23, p137, p3119⟩ (by decide +kernel)
private theorem p1991228638247 : Nat.Prime 1991228638247 := pockCert 1991228638247 2 [(995614319123,1)] p995614319123 (by decide +kernel)
private theorem p1991310459077 : Nat.Prime 1991310459077 := pockCert 1991310459077 2 [(2858893,1)] p2858893 (by decide +kernel)
private theorem p1991388290207 : Nat.Prime 1991388290207 := pockCert 1991388290207 2 [(142242020729,1)] p142242020729 (by decide +kernel)
private theorem p1991406251453 : Nat.Prime 1991406251453 := pockCert 1991406251453 2 [(10031869,1)] p10031869 (by decide +kernel)
private theorem p1991516016383 : Nat.Prime 1991516016383 := pockCert 1991516016383 2 [(18787886947,1)] p18787886947 (by decide +kernel)
private theorem p1991539965497 : Nat.Prime 1991539965497 := pockCert 1991539965497 2 [(10823586769,1)] p10823586769 (by decide +kernel)
private theorem p1991765493383 : Nat.Prime 1991765493383 := pockCert 1991765493383 2 [(7,1), (613,1), (617,1)] ⟨p7, p613, p617⟩ (by decide +kernel)
private theorem p1991771481023 : Nat.Prime 1991771481023 := pockCert 1991771481023 2 [(279979123,1)] p279979123 (by decide +kernel)
private theorem p1991827366097 : Nat.Prime 1991827366097 := pockCert 1991827366097 3 [(127,1), (163,1), (281,1)] ⟨p127, p163, p281⟩ (by decide +kernel)
private theorem p1991845329323 : Nat.Prime 1991845329323 := pockCert 1991845329323 2 [(1087,1), (13799,1)] ⟨p1087, p13799⟩ (by decide +kernel)
private theorem p1991989038047 : Nat.Prime 1991989038047 := pockCert 1991989038047 2 [(2789299,1)] p2789299 (by decide +kernel)
private theorem p1992066882437 : Nat.Prime 1992066882437 := pockCert 1992066882437 2 [(2,2), (705643,1)] ⟨p2, p705643⟩ (by decide +kernel)
private theorem p1992100815083 : Nat.Prime 1992100815083 := pockCert 1992100815083 2 [(263,1), (31963,1)] ⟨p263, p31963⟩ (by decide +kernel)
private theorem p1992108799277 : Nat.Prime 1992108799277 := pockCert 1992108799277 2 [(498027199819,1)] p498027199819 (by decide +kernel)
private theorem p1992210599153 : Nat.Prime 1992210599153 := pockCert 1992210599153 2 [(141011509,1)] p141011509 (by decide +kernel)
private theorem p1992226567997 : Nat.Prime 1992226567997 := pockCert 1992226567997 2 [(146100511,1)] p146100511 (by decide +kernel)
private theorem p1992234552443 : Nat.Prime 1992234552443 := pockCert 1992234552443 2 [(129888809,1)] p129888809 (by decide +kernel)
private theorem p1992250521383 : Nat.Prime 1992250521383 := pockCert 1992250521383 2 [(11,2), (37,1), (43,1), (191,1)] ⟨p11, p37, p43, p191⟩ (by decide +kernel)
private theorem p1992274474913 : Nat.Prime 1992274474913 := pockCert 1992274474913 3 [(2,5), (23,1), (71,1), (107,1)] ⟨p2, p23, p71, p107⟩ (by decide +kernel)
private theorem p1992306413177 : Nat.Prime 1992306413177 := pockCert 1992306413177 2 [(17489873,1)] p17489873 (by decide +kernel)
private theorem p1992316393937 : Nat.Prime 1992316393937 := pockCert 1992316393937 3 [(2,4), (179,1), (557,1)] ⟨p2, p179, p557⟩ (by decide +kernel)
private theorem p1992340347863 : Nat.Prime 1992340347863 := pockCert 1992340347863 2 [(739,1), (106033,1)] ⟨p739, p106033⟩ (by decide +kernel)
private theorem p1992354321053 : Nat.Prime 1992354321053 := pockCert 1992354321053 2 [(70064507,1)] p70064507 (by decide +kernel)
private theorem p1992396240917 : Nat.Prime 1992396240917 := pockCert 1992396240917 2 [(498099060229,1)] p498099060229 (by decide +kernel)
private theorem p1992436165007 : Nat.Prime 1992436165007 := pockCert 1992436165007 2 [(119896267,1)] p119896267 (by decide +kernel)
private theorem p1992444149873 : Nat.Prime 1992444149873 := pockCert 1992444149873 2 [(11320705397,1)] p11320705397 (by decide +kernel)
private theorem p1992508029377 : Nat.Prime 1992508029377 := pockCert 1992508029377 3 [(2,6), (107,1), (211,1)] ⟨p2, p107, p211⟩ (by decide +kernel)
private theorem p1992516014387 : Nat.Prime 1992516014387 := pockCert 1992516014387 2 [(524070493,1)] p524070493 (by decide +kernel)
private theorem p1992587880197 : Nat.Prime 1992587880197 := pockCert 1992587880197 2 [(1471,1), (2927,1)] ⟨p1471, p2927⟩ (by decide +kernel)
private theorem p1992627806207 : Nat.Prime 1992627806207 := pockCert 1992627806207 2 [(728832409,1)] p728832409 (by decide +kernel)
private theorem p1992707659427 : Nat.Prime 1992707659427 := pockCert 1992707659427 2 [(11,1), (431,2)] ⟨p11, p431⟩ (by decide +kernel)
private theorem p1992723630263 : Nat.Prime 1992723630263 := pockCert 1992723630263 2 [(8129783,1)] p8129783 (by decide +kernel)
private theorem p1992803485403 : Nat.Prime 1992803485403 := pockCert 1992803485403 2 [(6112894127,1)] p6112894127 (by decide +kernel)
private theorem p1992827442257 : Nat.Prime 1992827442257 := pockCert 1992827442257 2 [(9157541,1)] p9157541 (by decide +kernel)
private theorem p1992849402833 : Nat.Prime 1992849402833 := pockCert 1992849402833 2 [(2830559,1)] p2830559 (by decide +kernel)
private theorem p1992897317237 : Nat.Prime 1992897317237 := pockCert 1992897317237 2 [(71174904187,1)] p71174904187 (by decide +kernel)
private theorem p1992929260493 : Nat.Prime 1992929260493 := pockCert 1992929260493 2 [(2918777,1)] p2918777 (by decide +kernel)
private theorem p1992963200483 : Nat.Prime 1992963200483 := pockCert 1992963200483 2 [(1883708129,1)] p1883708129 (by decide +kernel)
private theorem p1993065022187 : Nat.Prime 1993065022187 := pockCert 1993065022187 2 [(142361787299,1)] p142361787299 (by decide +kernel)
private theorem p1993082990993 : Nat.Prime 1993082990993 := pockCert 1993082990993 2 [(443301377,1)] p443301377 (by decide +kernel)
private theorem p1993136897897 : Nat.Prime 1993136897897 := pockCert 1993136897897 2 [(45191749,1)] p45191749 (by decide +kernel)
private theorem p1993258690253 : Nat.Prime 1993258690253 := pockCert 1993258690253 2 [(1183645303,1)] p1183645303 (by decide +kernel)
private theorem p1993264680137 : Nat.Prime 1993264680137 := pockCert 1993264680137 2 [(694033663,1)] p694033663 (by decide +kernel)
private theorem p1993352532803 : Nat.Prime 1993352532803 := pockCert 1993352532803 2 [(1434911,1)] p1434911 (by decide +kernel)
private theorem p1993402449953 : Nat.Prime 1993402449953 := pockCert 1993402449953 2 [(62293826561,1)] p62293826561 (by decide +kernel)
private theorem p1993424413697 : Nat.Prime 1993424413697 := pockCert 1993424413697 3 [(2,10), (3691,1)] ⟨p2, p3691⟩ (by decide +kernel)
private theorem p1993472335013 : Nat.Prime 1993472335013 := pockCert 1993472335013 2 [(70520459,1)] p70520459 (by decide +kernel)
private theorem p1993562189033 : Nat.Prime 1993562189033 := pockCert 1993562189033 3 [(2,3), (673397,1)] ⟨p2, p673397⟩ (by decide +kernel)
private theorem p1993586150447 : Nat.Prime 1993586150447 := pockCert 1993586150447 2 [(42926363,1)] p42926363 (by decide +kernel)
private theorem p1993624089647 : Nat.Prime 1993624089647 := pockCert 1993624089647 2 [(3311667923,1)] p3311667923 (by decide +kernel)
private theorem p1993664026037 : Nat.Prime 1993664026037 := pockCert 1993664026037 2 [(2,2), (389,1), (1303,1)] ⟨p2, p389, p1303⟩ (by decide +kernel)
private theorem p1993785834497 : Nat.Prime 1993785834497 := pockCert 1993785834497 2 [(1947056479,1)] p1947056479 (by decide +kernel)
private theorem p1993833760157 : Nat.Prime 1993833760157 := pockCert 1993833760157 2 [(71,1), (34217,1)] ⟨p71, p34217⟩ (by decide +kernel)
private theorem p1993855726277 : Nat.Prime 1993855726277 := pockCert 1993855726277 2 [(4017311,1)] p4017311 (by decide +kernel)
private theorem p1993881686393 : Nat.Prime 1993881686393 := pockCert 1993881686393 2 [(1546057,1)] p1546057 (by decide +kernel)
private theorem p1993945588937 : Nat.Prime 1993945588937 := pockCert 1993945588937 2 [(280363553,1)] p280363553 (by decide +kernel)
private theorem p1993975543607 : Nat.Prime 1993975543607 := pockCert 1993975543607 2 [(14042081293,1)] p14042081293 (by decide +kernel)
private theorem p1994001504503 : Nat.Prime 1994001504503 := pockCert 1994001504503 2 [(7,1), (582247,1)] ⟨p7, p582247⟩ (by decide +kernel)
private theorem p1994023471547 : Nat.Prime 1994023471547 := pockCert 1994023471547 2 [(49261907,1)] p49261907 (by decide +kernel)
private theorem p1994025468557 : Nat.Prime 1994025468557 := pockCert 1994025468557 2 [(11,1), (364583,1)] ⟨p11, p364583⟩ (by decide +kernel)
private theorem p1994031459593 : Nat.Prime 1994031459593 := pockCert 1994031459593 2 [(3720207947,1)] p3720207947 (by decide +kernel)
private theorem p1994073397097 : Nat.Prime 1994073397097 := pockCert 1994073397097 2 [(33972901,1)] p33972901 (by decide +kernel)
private theorem p1994113337987 : Nat.Prime 1994113337987 := pockCert 1994113337987 2 [(244316753,1)] p244316753 (by decide +kernel)
private theorem p1994137302713 : Nat.Prime 1994137302713 := pockCert 1994137302713 2 [(4266593,1)] p4266593 (by decide +kernel)
private theorem p1994145290987 : Nat.Prime 1994145290987 := pockCert 1994145290987 2 [(997072645493,1)] p997072645493 (by decide +kernel)
private theorem p1994241151523 : Nat.Prime 1994241151523 := pockCert 1994241151523 2 [(1555570321,1)] p1555570321 (by decide +kernel)
private theorem p1994247142883 : Nat.Prime 1994247142883 := pockCert 1994247142883 2 [(34383571429,1)] p34383571429 (by decide +kernel)
private theorem p1994311051283 : Nat.Prime 1994311051283 := pockCert 1994311051283 2 [(1129,1), (3803,1)] ⟨p1129, p3803⟩ (by decide +kernel)
private theorem p1994384946647 : Nat.Prime 1994384946647 := pockCert 1994384946647 2 [(71,1), (430999,1)] ⟨p71, p430999⟩ (by decide +kernel)
private theorem p1994406915803 : Nat.Prime 1994406915803 := pockCert 1994406915803 2 [(7,1), (443,1), (911,1)] ⟨p7, p443, p911⟩ (by decide +kernel)
private theorem p1994454848927 : Nat.Prime 1994454848927 := pockCert 1994454848927 2 [(997227424463,1)] p997227424463 (by decide +kernel)
private theorem p1994462837837 : Nat.Prime 1994462837837 := pockCert 1994462837837 2 [(7,1), (282991,1)] ⟨p7, p282991⟩ (by decide +kernel)
private theorem p1994486804663 : Nat.Prime 1994486804663 := pockCert 1994486804663 2 [(358333957,1)] p358333957 (by decide +kernel)
private theorem p1994502782627 : Nat.Prime 1994502782627 := pockCert 1994502782627 2 [(997251391313,1)] p997251391313 (by decide +kernel)
private theorem p1994510771633 : Nat.Prime 1994510771633 := pockCert 1994510771633 2 [(124656923227,1)] p124656923227 (by decide +kernel)
private theorem p1994616627473 : Nat.Prime 1994616627473 := pockCert 1994616627473 3 [(137,1), (191,1), (233,1)] ⟨p137, p191, p233⟩ (by decide +kernel)
private theorem p1994664563117 : Nat.Prime 1994664563117 := pockCert 1994664563117 2 [(2531300207,1)] p2531300207 (by decide +kernel)
private theorem p1994672552447 : Nat.Prime 1994672552447 := pockCert 1994672552447 2 [(7,1), (747583,1)] ⟨p7, p747583⟩ (by decide +kernel)
private theorem p1994696520533 : Nat.Prime 1994696520533 := pockCert 1994696520533 2 [(3371,1), (4643,1)] ⟨p3371, p4643⟩ (by decide +kernel)
private theorem p1994726480843 : Nat.Prime 1994726480843 := pockCert 1994726480843 2 [(3792255667,1)] p3792255667 (by decide +kernel)
private theorem p1994744457137 : Nat.Prime 1994744457137 := pockCert 1994744457137 2 [(124671528571,1)] p124671528571 (by decide +kernel)
private theorem p1994750449253 : Nat.Prime 1994750449253 := pockCert 1994750449253 2 [(2772967,1)] p2772967 (by decide +kernel)
private theorem p1994790396923 : Nat.Prime 1994790396923 := pockCert 1994790396923 2 [(2,1), (921629,1)] ⟨p2, p921629⟩ (by decide +kernel)
private theorem p1994792394317 : Nat.Prime 1994792394317 := pockCert 1994792394317 2 [(498698098579,1)] p498698098579 (by decide +kernel)
private theorem p1994832342407 : Nat.Prime 1994832342407 := pockCert 1994832342407 2 [(997416171203,1)] p997416171203 (by decide +kernel)
private theorem p1994870293463 : Nat.Prime 1994870293463 := pockCert 1994870293463 2 [(7853820053,1)] p7853820053 (by decide +kernel)
private theorem p1994894262737 : Nat.Prime 1994894262737 := pockCert 1994894262737 2 [(13957337,1)] p13957337 (by decide +kernel)
private theorem p1994934211847 : Nat.Prime 1994934211847 := pockCert 1994934211847 2 [(997467105923,1)] p997467105923 (by decide +kernel)
private theorem p1994936209313 : Nat.Prime 1994936209313 := pockCert 1994936209313 3 [(2,5), (120871,1)] ⟨p2, p120871⟩ (by decide +kernel)
private theorem p1994966171423 : Nat.Prime 1994966171423 := pockCert 1994966171423 2 [(142497583673,1)] p142497583673 (by decide +kernel)
private theorem p1994982151307 : Nat.Prime 1994982151307 := pockCert 1994982151307 2 [(4173602827,1)] p4173602827 (by decide +kernel)
private theorem p1995006121253 : Nat.Prime 1995006121253 := pockCert 1995006121253 2 [(2,2), (1095091,1)] ⟨p2, p1095091⟩ (by decide +kernel)
private theorem p1995080029493 : Nat.Prime 1995080029493 := pockCert 1995080029493 2 [(45342727943,1)] p45342727943 (by decide +kernel)
private theorem p1995125973143 : Nat.Prime 1995125973143 := pockCert 1995125973143 2 [(997562986571,1)] p997562986571 (by decide +kernel)
private theorem p1995143951237 : Nat.Prime 1995143951237 := pockCert 1995143951237 2 [(35317283,1)] p35317283 (by decide +kernel)
private theorem p1995173914907 : Nat.Prime 1995173914907 := pockCert 1995173914907 2 [(34399550257,1)] p34399550257 (by decide +kernel)
private theorem p1995175912493 : Nat.Prime 1995175912493 := pockCert 1995175912493 2 [(23,1), (179,1), (1877,1)] ⟨p23, p179, p1877⟩ (by decide +kernel)
private theorem p1995205876403 : Nat.Prime 1995205876403 := pockCert 1995205876403 2 [(1529599,1)] p1529599 (by decide +kernel)
private theorem p1995215864423 : Nat.Prime 1995215864423 := pockCert 1995215864423 2 [(1147995319,1)] p1147995319 (by decide +kernel)
private theorem p1995223854857 : Nat.Prime 1995223854857 := pockCert 1995223854857 2 [(249402981857,1)] p249402981857 (by decide +kernel)
private theorem p1995239835773 : Nat.Prime 1995239835773 := pockCert 1995239835773 2 [(24105251,1)] p24105251 (by decide +kernel)
private theorem p1995269800163 : Nat.Prime 1995269800163 := pockCert 1995269800163 2 [(2674624397,1)] p2674624397 (by decide +kernel)
private theorem p1995271797797 : Nat.Prime 1995271797797 := pockCert 1995271797797 2 [(2087104391,1)] p2087104391 (by decide +kernel)
private theorem p1995463575317 : Nat.Prime 1995463575317 := pockCert 1995463575317 3 [(29,1), (137957,1)] ⟨p29, p137957⟩ (by decide +kernel)
private theorem p1995479557193 : Nat.Prime 1995479557193 := pockCert 1995479557193 2 [(11,1), (107,1), (3389,1)] ⟨p11, p107, p3389⟩ (by decide +kernel)
private theorem p1995541487567 : Nat.Prime 1995541487567 := pockCert 1995541487567 2 [(11,1), (37,2), (113,1)] ⟨p11, p37, p113⟩ (by decide +kernel)
private theorem p1995583440947 : Nat.Prime 1995583440947 := pockCert 1995583440947 2 [(624791309,1)] p624791309 (by decide +kernel)
private theorem p1995589434323 : Nat.Prime 1995589434323 := pockCert 1995589434323 2 [(2,1), (11,1), (23,1), (4967,1)] ⟨p2, p11, p23, p4967⟩ (by decide +kernel)
private theorem p1995613407917 : Nat.Prime 1995613407917 := pockCert 1995613407917 2 [(498903351979,1)] p498903351979 (by decide +kernel)
private theorem p1995623396957 : Nat.Prime 1995623396957 := pockCert 1995623396957 2 [(71272264177,1)] p71272264177 (by decide +kernel)
private theorem p1995629390393 : Nat.Prime 1995629390393 := pockCert 1995629390393 2 [(4972069,1)] p4972069 (by decide +kernel)
private theorem p1995653364227 : Nat.Prime 1995653364227 := pockCert 1995653364227 2 [(1791430309,1)] p1791430309 (by decide +kernel)
private theorem p1995661355537 : Nat.Prime 1995661355537 := pockCert 1995661355537 2 [(1439,1), (6197,1)] ⟨p1439, p6197⟩ (by decide +kernel)
private theorem p1995815191373 : Nat.Prime 1995815191373 := pockCert 1995815191373 2 [(149,1), (127051,1)] ⟨p149, p127051⟩ (by decide +kernel)
private theorem p1995823183007 : Nat.Prime 1995823183007 := pockCert 1995823183007 2 [(8079667,1)] p8079667 (by decide +kernel)
private theorem p1995895108433 : Nat.Prime 1995895108433 := pockCert 1995895108433 2 [(124743444277,1)] p124743444277 (by decide +kernel)
private theorem p1995911092037 : Nat.Prime 1995911092037 := pockCert 1995911092037 2 [(23,1), (37,1), (2339,1)] ⟨p23, p37, p2339⟩ (by decide +kernel)
private theorem p1996012989017 : Nat.Prime 1996012989017 := pockCert 1996012989017 2 [(36924911,1)] p36924911 (by decide +kernel)
private theorem p1996068933563 : Nat.Prime 1996068933563 := pockCert 1996068933563 2 [(11,1), (769169,1)] ⟨p11, p769169⟩ (by decide +kernel)
private theorem p1996084917863 : Nat.Prime 1996084917863 := pockCert 1996084917863 2 [(1798427,1)] p1798427 (by decide +kernel)
private theorem p1996132871147 : Nat.Prime 1996132871147 := pockCert 1996132871147 2 [(23,2), (37,1), (359,1)] ⟨p23, p37, p359⟩ (by decide +kernel)
private theorem p1996150853777 : Nat.Prime 1996150853777 := pockCert 1996150853777 2 [(431,1), (28771,1)] ⟨p431, p28771⟩ (by decide +kernel)
private theorem p1996230777557 : Nat.Prime 1996230777557 := pockCert 1996230777557 2 [(9416182913,1)] p9416182913 (by decide +kernel)
private theorem p1996252756877 : Nat.Prime 1996252756877 := pockCert 1996252756877 2 [(71294741317,1)] p71294741317 (by decide +kernel)
private theorem p1996260749387 : Nat.Prime 1996260749387 := pockCert 1996260749387 2 [(21811813,1)] p21811813 (by decide +kernel)
private theorem p1996342673537 : Nat.Prime 1996342673537 := pockCert 1996342673537 2 [(4171283,1)] p4171283 (by decide +kernel)
private theorem p1996420602947 : Nat.Prime 1996420602947 := pockCert 1996420602947 2 [(1178524559,1)] p1178524559 (by decide +kernel)
private theorem p1996492539137 : Nat.Prime 1996492539137 := pockCert 1996492539137 2 [(7798798981,1)] p7798798981 (by decide +kernel)
private theorem p1996500532127 : Nat.Prime 1996500532127 := pockCert 1996500532127 2 [(384090137,1)] p384090137 (by decide +kernel)
private theorem p1996582461197 : Nat.Prime 1996582461197 := pockCert 1996582461197 2 [(499145615299,1)] p499145615299 (by decide +kernel)
private theorem p1996638413723 : Nat.Prime 1996638413723 := pockCert 1996638413723 2 [(43405182907,1)] p43405182907 (by decide +kernel)
private theorem p1996654400303 : Nat.Prime 1996654400303 := pockCert 1996654400303 2 [(2433953,1)] p2433953 (by decide +kernel)
private theorem p1996660395287 : Nat.Prime 1996660395287 := pockCert 1996660395287 2 [(413045179,1)] p413045179 (by decide +kernel)
private theorem p1996740329267 : Nat.Prime 1996740329267 := pockCert 1996740329267 2 [(21345923,1)] p21345923 (by decide +kernel)
private theorem p1996764309773 : Nat.Prime 1996764309773 := pockCert 1996764309773 2 [(499191077443,1)] p499191077443 (by decide +kernel)
private theorem p1996788290423 : Nat.Prime 1996788290423 := pockCert 1996788290423 2 [(1666768189,1)] p1666768189 (by decide +kernel)
private theorem p1996798282403 : Nat.Prime 1996798282403 := pockCert 1996798282403 2 [(11,1), (37,1), (27997,1)] ⟨p11, p37, p27997⟩ (by decide +kernel)
private theorem p1996822263257 : Nat.Prime 1996822263257 := pockCert 1996822263257 2 [(23,1), (233,1), (1327,1)] ⟨p23, p233, p1327⟩ (by decide +kernel)
private theorem p1996828258493 : Nat.Prime 1996828258493 := pockCert 1996828258493 2 [(9937831,1)] p9937831 (by decide +kernel)
private theorem p1996870225397 : Nat.Prime 1996870225397 := pockCert 1996870225397 2 [(499217556349,1)] p499217556349 (by decide +kernel)
private theorem p1996924183493 : Nat.Prime 1996924183493 := pockCert 1996924183493 2 [(21883621,1)] p21883621 (by decide +kernel)
private theorem p1997028104843 : Nat.Prime 1997028104843 := pockCert 1997028104843 2 [(25946887,1)] p25946887 (by decide +kernel)
private theorem p1997068075313 : Nat.Prime 1997068075313 := pockCert 1997068075313 2 [(124816754707,1)] p124816754707 (by decide +kernel)
private theorem p1997100051977 : Nat.Prime 1997100051977 := pockCert 1997100051977 2 [(249637506497,1)] p249637506497 (by decide +kernel)
private theorem p1997140023167 : Nat.Prime 1997140023167 := pockCert 1997140023167 2 [(998570011583,1)] p998570011583 (by decide +kernel)
private theorem p1997148017453 : Nat.Prime 1997148017453 := pockCert 1997148017453 2 [(23301769,1)] p23301769 (by decide +kernel)
private theorem p1997211972317 : Nat.Prime 1997211972317 := pockCert 1997211972317 2 [(5145809,1)] p5145809 (by decide +kernel)
private theorem p1997213970923 : Nat.Prime 1997213970923 := pockCert 1997213970923 2 [(12551779,1)] p12551779 (by decide +kernel)
private theorem p1997253943253 : Nat.Prime 1997253943253 := pockCert 1997253943253 2 [(2,2), (491,1), (2851,1)] ⟨p2, p491, p2851⟩ (by decide +kernel)
private theorem p1997259939137 : Nat.Prime 1997259939137 := pockCert 1997259939137 2 [(3557,1), (3929,1)] ⟨p3557, p3929⟩ (by decide +kernel)
private theorem p1997309905187 : Nat.Prime 1997309905187 := pockCert 1997309905187 2 [(53429723,1)] p53429723 (by decide +kernel)
private theorem p1997363869223 : Nat.Prime 1997363869223 := pockCert 1997363869223 2 [(71,1), (359,1), (2671,1)] ⟨p71, p359, p2671⟩ (by decide +kernel)
private theorem p1997379858707 : Nat.Prime 1997379858707 := pockCert 1997379858707 2 [(14066055343,1)] p14066055343 (by decide +kernel)
private theorem p1997429826257 : Nat.Prime 1997429826257 := pockCert 1997429826257 2 [(8282317,1)] p8282317 (by decide +kernel)
private theorem p1997451812177 : Nat.Prime 1997451812177 := pockCert 1997451812177 2 [(7375243,1)] p7375243 (by decide +kernel)
private theorem p1997501780627 : Nat.Prime 1997501780627 := pockCert 1997501780627 2 [(43,1), (53,1), (883,1)] ⟨p43, p53, p883⟩ (by decide +kernel)
private theorem p1997523766943 : Nat.Prime 1997523766943 := pockCert 1997523766943 3 [(11,1), (1113617,1)] ⟨p11, p1113617⟩ (by decide +kernel)
private theorem p1997627703893 : Nat.Prime 1997627703893 := pockCert 1997627703893 2 [(1495817,1)] p1495817 (by decide +kernel)
private theorem p1997661683867 : Nat.Prime 1997661683867 := pockCert 1997661683867 2 [(43,1), (127,1), (1733,1)] ⟨p43, p127, p1733⟩ (by decide +kernel)
private theorem p1997669679197 : Nat.Prime 1997669679197 := pockCert 1997669679197 2 [(2614750889,1)] p2614750889 (by decide +kernel)
private theorem p1997699661827 : Nat.Prime 1997699661827 := pockCert 1997699661827 2 [(90804530083,1)] p90804530083 (by decide +kernel)
private theorem p1997717651513 : Nat.Prime 1997717651513 := pockCert 1997717651513 2 [(22701336949,1)] p22701336949 (by decide +kernel)
private theorem p1997747634503 : Nat.Prime 1997747634503 := pockCert 1997747634503 2 [(61291883,1)] p61291883 (by decide +kernel)
private theorem p1997789611067 : Nat.Prime 1997789611067 := pockCert 1997789611067 2 [(86312521,1)] p86312521 (by decide +kernel)
private theorem p1997859572987 : Nat.Prime 1997859572987 := pockCert 1997859572987 2 [(998929786493,1)] p998929786493 (by decide +kernel)
private theorem p1997877563393 : Nat.Prime 1997877563393 := pockCert 1997877563393 2 [(487763077,1)] p487763077 (by decide +kernel)
private theorem p1997891555987 : Nat.Prime 1997891555987 := pockCert 1997891555987 2 [(679092983,1)] p679092983 (by decide +kernel)
private theorem p1997949525827 : Nat.Prime 1997949525827 := pockCert 1997949525827 2 [(5176035041,1)] p5176035041 (by decide +kernel)
private theorem p1997957521733 : Nat.Prime 1997957521733 := pockCert 1997957521733 2 [(1284034397,1)] p1284034397 (by decide +kernel)
private theorem p1997987506523 : Nat.Prime 1997987506523 := pockCert 1997987506523 2 [(676366793,1)] p676366793 (by decide +kernel)
private theorem p1998101450777 : Nat.Prime 1998101450777 := pockCert 1998101450777 2 [(284792111,1)] p284792111 (by decide +kernel)
private theorem p1998141431987 : Nat.Prime 1998141431987 := pockCert 1998141431987 2 [(31979473,1)] p31979473 (by decide +kernel)
end H2PilotPrimes
namespace H2PilotBlock000
open H2Base H2Record
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private def packed : List (List Nat × List WidthRecord) := [
 ([1979839, 1979842, 1979850, 1979931, 1979946, 1979959, 1979974, 1979986, 1979991, 1979994, 1980006, 1980022, 1980090, 1980091, 1980099, 1980127, 1980159, 1980175, 1980226, 1980231, 1980255, 1980306, 1980327, 1980415, 1980450, 1980451, 1980459],[⟨1979841,[2],[4]⟩,
   ⟨1979842,[0],[4]⟩,
   ⟨1979844,[2],[2]⟩,
   ⟨1979845,[3, 6],[6, 7]⟩,
   ⟨1979850,[0],[4]⟩,
   ⟨1979852,[2],[2]⟩,
   ⟨1979853,[3],[4]⟩,
   ⟨1979854,[4],[4]⟩,
   ⟨1979932,[1],[2]⟩,
   ⟨1979933,[2],[2]⟩,
   ⟨1979934,[3],[4]⟩,
   ⟨1979946,[0],[4]⟩,
   ⟨1979948,[2],[2]⟩,
   ⟨1979949,[3],[4]⟩,
   ⟨1979950,[4],[4]⟩,
   ⟨1979960,[1],[2]⟩,
   ⟨1979961,[2],[4]⟩,
   ⟨1979962,[3],[4]⟩,
   ⟨1979974,[0],[4]⟩,
   ⟨1979976,[2],[2]⟩,
   ⟨1979986,[0],[4]⟩,
   ⟨1979988,[2],[2]⟩,
   ⟨1979992,[1],[2]⟩,
   ⟨1979993,[2],[2]⟩,
   ⟨1979994,[0],[4]⟩,
   ⟨1979996,[2],[2]⟩,
   ⟨1979997,[3],[4]⟩,
   ⟨1979998,[4],[4]⟩,
   ⟨1980006,[0],[4]⟩,
   ⟨1980008,[2],[2]⟩,
   ⟨1980009,[3],[4]⟩,
   ⟨1980010,[4],[4]⟩,
   ⟨1980022,[0],[4]⟩,
   ⟨1980024,[2],[2]⟩,
   ⟨1980090,[0],[4]⟩,
   ⟨1980092,[1],[2]⟩,
   ⟨1980093,[2],[4]⟩,
   ⟨1980094,[3],[4]⟩,
   ⟨1980096,[5, 6],[6, 7]⟩,
   ⟨1980097,[6, 7],[6, 7]⟩,
   ⟨1980098,[7, 8],[7, 8]⟩,
   ⟨1980100,[1],[2]⟩,
   ⟨1980101,[2],[2]⟩,
   ⟨1980102,[3],[4]⟩,
   ⟨1980128,[1],[2]⟩,
   ⟨1980129,[2],[4]⟩,
   ⟨1980130,[3],[4]⟩,
   ⟨1980160,[1],[2]⟩,
   ⟨1980161,[2],[2]⟩,
   ⟨1980162,[3],[4]⟩,
   ⟨1980176,[1],[2]⟩,
   ⟨1980177,[2],[4]⟩,
   ⟨1980178,[3],[4]⟩,
   ⟨1980226,[0],[4]⟩,
   ⟨1980228,[2],[2]⟩,
   ⟨1980232,[1],[2]⟩,
   ⟨1980233,[2],[2]⟩,
   ⟨1980234,[3],[4]⟩,
   ⟨1980256,[1],[2]⟩,
   ⟨1980257,[2],[2]⟩,
   ⟨1980258,[3],[4]⟩,
   ⟨1980306,[0],[4]⟩,
   ⟨1980308,[2],[2]⟩,
   ⟨1980309,[3],[4]⟩,
   ⟨1980310,[4],[4]⟩,
   ⟨1980328,[1],[2]⟩,
   ⟨1980329,[2],[2]⟩,
   ⟨1980330,[3],[4]⟩,
   ⟨1980416,[1],[2]⟩,
   ⟨1980417,[2],[4]⟩,
   ⟨1980418,[3],[4]⟩,
   ⟨1980450,[0],[4]⟩,
   ⟨1980452,[1],[2]⟩,
   ⟨1980453,[2],[4]⟩,
   ⟨1980454,[3],[4]⟩,
   ⟨1980456,[5, 6],[6, 7]⟩,
   ⟨1980457,[6, 7],[6, 7]⟩,
   ⟨1980458,[7, 8],[7, 8]⟩,
   ⟨1980460,[1],[2]⟩,
   ⟨1980461,[2],[2]⟩]),
 ([1980459, 1980471, 1980502, 1980507, 1980510, 1980535, 1980567, 1980582, 1980586, 1980595, 1980619, 1980634, 1980646, 1980651, 1980687, 1980694, 1980810, 1980834, 1980862, 1980871, 1980879, 1980891, 1980934, 1980939, 1980955, 1980975, 1981015, 1981074, 1981095],[⟨1980462,[3],[4]⟩,
   ⟨1980472,[1],[2]⟩,
   ⟨1980473,[2],[2]⟩,
   ⟨1980474,[3],[4]⟩,
   ⟨1980502,[0],[4]⟩,
   ⟨1980504,[2],[2]⟩,
   ⟨1980508,[1],[2]⟩,
   ⟨1980509,[2],[2]⟩,
   ⟨1980510,[0],[4]⟩,
   ⟨1980512,[2],[2]⟩,
   ⟨1980513,[3],[4]⟩,
   ⟨1980514,[4],[4]⟩,
   ⟨1980536,[1],[2]⟩,
   ⟨1980537,[2],[4]⟩,
   ⟨1980538,[3],[4]⟩,
   ⟨1980568,[1],[2]⟩,
   ⟨1980569,[2],[2]⟩,
   ⟨1980570,[3],[4]⟩,
   ⟨1980582,[0],[4]⟩,
   ⟨1980584,[2],[2]⟩,
   ⟨1980585,[3],[4]⟩,
   ⟨1980586,[0],[4]⟩,
   ⟨1980588,[2],[2]⟩,
   ⟨1980589,[3, 7],[6, 7]⟩,
   ⟨1980596,[1],[2]⟩,
   ⟨1980597,[2],[4]⟩,
   ⟨1980598,[3],[4]⟩,
   ⟨1980620,[1],[2]⟩,
   ⟨1980621,[2],[4]⟩,
   ⟨1980622,[3],[4]⟩,
   ⟨1980634,[0],[4]⟩,
   ⟨1980636,[2],[2]⟩,
   ⟨1980646,[0],[4]⟩,
   ⟨1980648,[2],[2]⟩,
   ⟨1980652,[1],[2]⟩,
   ⟨1980653,[2],[2]⟩,
   ⟨1980654,[3],[4]⟩,
   ⟨1980688,[1],[2]⟩,
   ⟨1980689,[2],[2]⟩,
   ⟨1980690,[3],[4]⟩,
   ⟨1980694,[0],[4]⟩,
   ⟨1980696,[2],[2]⟩,
   ⟨1980810,[0],[4]⟩,
   ⟨1980812,[2],[2]⟩,
   ⟨1980813,[3],[4]⟩,
   ⟨1980814,[4],[4]⟩,
   ⟨1980834,[0],[4]⟩,
   ⟨1980836,[2],[2]⟩,
   ⟨1980837,[3],[4]⟩,
   ⟨1980838,[4],[4]⟩,
   ⟨1980862,[0],[4]⟩,
   ⟨1980864,[2],[2]⟩,
   ⟨1980872,[1],[2]⟩,
   ⟨1980873,[2],[4]⟩,
   ⟨1980874,[3],[4]⟩,
   ⟨1980880,[1],[2]⟩,
   ⟨1980881,[2],[2]⟩,
   ⟨1980882,[3],[4]⟩,
   ⟨1980892,[1],[2]⟩,
   ⟨1980893,[2],[2]⟩,
   ⟨1980894,[3],[4]⟩,
   ⟨1980934,[0],[4]⟩,
   ⟨1980936,[2],[2]⟩,
   ⟨1980940,[1],[2]⟩,
   ⟨1980941,[2],[2]⟩,
   ⟨1980942,[3],[4]⟩,
   ⟨1980956,[1],[2]⟩,
   ⟨1980957,[2],[4]⟩,
   ⟨1980958,[3],[4]⟩,
   ⟨1980976,[1],[2]⟩,
   ⟨1980977,[2],[2]⟩,
   ⟨1980978,[3],[4]⟩,
   ⟨1981016,[1],[2]⟩,
   ⟨1981017,[2],[4]⟩,
   ⟨1981018,[3],[4]⟩,
   ⟨1981074,[0],[4]⟩,
   ⟨1981076,[2],[2]⟩,
   ⟨1981077,[3],[4]⟩,
   ⟨1981078,[4],[4]⟩,
   ⟨1981096,[1],[2]⟩]),
 ([1981095, 1981102, 1981146, 1981167, 1981195, 1981287, 1981314, 1981354, 1981366, 1981374, 1981395, 1981399, 1981446, 1981459, 1981471, 1981474, 1981495, 1981510, 1981527, 1981551, 1981579, 1981587, 1981590, 1981606, 1981639, 1981642, 1981647, 1981666],[⟨1981097,[2],[2]⟩,
   ⟨1981098,[3],[4]⟩,
   ⟨1981102,[0],[4]⟩,
   ⟨1981104,[2],[2]⟩,
   ⟨1981146,[0],[4]⟩,
   ⟨1981148,[2],[2]⟩,
   ⟨1981149,[3],[4]⟩,
   ⟨1981150,[4],[4]⟩,
   ⟨1981168,[1],[2]⟩,
   ⟨1981169,[2],[2]⟩,
   ⟨1981170,[3],[4]⟩,
   ⟨1981196,[1],[2]⟩,
   ⟨1981197,[2],[4]⟩,
   ⟨1981198,[3],[4]⟩,
   ⟨1981288,[1],[2]⟩,
   ⟨1981289,[2],[2]⟩,
   ⟨1981290,[3],[4]⟩,
   ⟨1981314,[0],[4]⟩,
   ⟨1981316,[2],[2]⟩,
   ⟨1981317,[3],[4]⟩,
   ⟨1981318,[4],[4]⟩,
   ⟨1981354,[0],[4]⟩,
   ⟨1981356,[2],[2]⟩,
   ⟨1981366,[0],[4]⟩,
   ⟨1981368,[2],[2]⟩,
   ⟨1981374,[0],[4]⟩,
   ⟨1981376,[2],[2]⟩,
   ⟨1981377,[3],[4]⟩,
   ⟨1981378,[4],[4]⟩,
   ⟨1981396,[1],[2]⟩,
   ⟨1981397,[2],[2]⟩,
   ⟨1981398,[3],[4]⟩,
   ⟨1981400,[1],[2]⟩,
   ⟨1981401,[2],[4]⟩,
   ⟨1981402,[3],[4]⟩,
   ⟨1981446,[0],[4]⟩,
   ⟨1981448,[2],[2]⟩,
   ⟨1981449,[3],[4]⟩,
   ⟨1981450,[4],[4]⟩,
   ⟨1981460,[1],[2]⟩,
   ⟨1981461,[2],[4]⟩,
   ⟨1981462,[3],[4]⟩,
   ⟨1981472,[1],[2]⟩,
   ⟨1981473,[2],[4]⟩,
   ⟨1981474,[0],[4]⟩,
   ⟨1981476,[2],[2]⟩,
   ⟨1981477,[3, 6],[6, 7]⟩,
   ⟨1981478,[4, 7],[7, 8]⟩,
   ⟨1981496,[1],[2]⟩,
   ⟨1981497,[2],[4]⟩,
   ⟨1981498,[3],[4]⟩,
   ⟨1981510,[0],[4]⟩,
   ⟨1981512,[2],[2]⟩,
   ⟨1981528,[1],[2]⟩,
   ⟨1981529,[2],[2]⟩,
   ⟨1981530,[3],[4]⟩,
   ⟨1981552,[1],[2]⟩,
   ⟨1981553,[2],[2]⟩,
   ⟨1981554,[3],[4]⟩,
   ⟨1981580,[1],[2]⟩,
   ⟨1981581,[2],[4]⟩,
   ⟨1981582,[3],[4]⟩,
   ⟨1981588,[1],[2]⟩,
   ⟨1981589,[2],[2]⟩,
   ⟨1981590,[0],[4]⟩,
   ⟨1981592,[2],[2]⟩,
   ⟨1981593,[3],[4]⟩,
   ⟨1981594,[4],[4]⟩,
   ⟨1981606,[0],[4]⟩,
   ⟨1981608,[2],[2]⟩,
   ⟨1981640,[1],[2]⟩,
   ⟨1981641,[2],[4]⟩,
   ⟨1981642,[0],[4]⟩,
   ⟨1981644,[2],[2]⟩,
   ⟨1981645,[3, 6],[6, 7]⟩,
   ⟨1981648,[1],[2]⟩,
   ⟨1981649,[2],[2]⟩,
   ⟨1981650,[3],[4]⟩,
   ⟨1981666,[0],[4]⟩,
   ⟨1981668,[2],[2]⟩]),
 ([1981695, 1981707, 1981750, 1981771, 1981795, 1981819, 1981867, 1981911, 1981914, 1981930, 1981942, 1981995, 1982007, 1982046, 1982050, 1982079, 1982095, 1982106, 1982107, 1982130, 1982142, 1982179, 1982227, 1982230, 1982259, 1982271, 1982275],[⟨1981696,[1],[2]⟩,
   ⟨1981697,[2],[2]⟩,
   ⟨1981698,[3],[4]⟩,
   ⟨1981708,[1],[2]⟩,
   ⟨1981709,[2],[2]⟩,
   ⟨1981710,[3],[4]⟩,
   ⟨1981750,[0],[4]⟩,
   ⟨1981752,[2],[2]⟩,
   ⟨1981772,[1],[2]⟩,
   ⟨1981773,[2],[4]⟩,
   ⟨1981774,[3],[4]⟩,
   ⟨1981796,[1],[2]⟩,
   ⟨1981797,[2],[4]⟩,
   ⟨1981798,[3],[4]⟩,
   ⟨1981820,[1],[2]⟩,
   ⟨1981821,[2],[4]⟩,
   ⟨1981822,[3],[4]⟩,
   ⟨1981868,[1],[2]⟩,
   ⟨1981869,[2],[4]⟩,
   ⟨1981870,[3],[4]⟩,
   ⟨1981912,[1],[2]⟩,
   ⟨1981913,[2],[2]⟩,
   ⟨1981914,[0],[4]⟩,
   ⟨1981916,[2],[2]⟩,
   ⟨1981917,[3],[4]⟩,
   ⟨1981918,[4],[4]⟩,
   ⟨1981930,[0],[4]⟩,
   ⟨1981932,[2],[2]⟩,
   ⟨1981942,[0],[4]⟩,
   ⟨1981944,[2],[2]⟩,
   ⟨1981996,[1],[2]⟩,
   ⟨1981997,[2],[2]⟩,
   ⟨1981998,[3],[4]⟩,
   ⟨1982008,[1],[2]⟩,
   ⟨1982009,[2],[2]⟩,
   ⟨1982010,[3],[4]⟩,
   ⟨1982046,[0],[4]⟩,
   ⟨1982048,[2],[2]⟩,
   ⟨1982049,[3],[4]⟩,
   ⟨1982050,[0],[4]⟩,
   ⟨1982052,[2],[2]⟩,
   ⟨1982053,[3, 7],[6, 7]⟩,
   ⟨1982054,[4, 8],[7, 8]⟩,
   ⟨1982080,[1],[2]⟩,
   ⟨1982081,[2],[2]⟩,
   ⟨1982082,[3],[4]⟩,
   ⟨1982096,[1],[2]⟩,
   ⟨1982097,[2],[4]⟩,
   ⟨1982098,[3],[4]⟩,
   ⟨1982106,[0],[4]⟩,
   ⟨1982108,[1],[2]⟩,
   ⟨1982109,[2],[4]⟩,
   ⟨1982110,[3],[4]⟩,
   ⟨1982112,[5, 6],[6, 7]⟩,
   ⟨1982113,[6, 7],[6, 7]⟩,
   ⟨1982114,[7, 8],[7, 8]⟩,
   ⟨1982130,[0],[4]⟩,
   ⟨1982132,[2],[2]⟩,
   ⟨1982133,[3],[4]⟩,
   ⟨1982134,[4],[4]⟩,
   ⟨1982142,[0],[4]⟩,
   ⟨1982144,[2],[2]⟩,
   ⟨1982145,[3],[4]⟩,
   ⟨1982146,[4],[4]⟩,
   ⟨1982180,[1],[2]⟩,
   ⟨1982181,[2],[4]⟩,
   ⟨1982182,[3],[4]⟩,
   ⟨1982228,[1],[2]⟩,
   ⟨1982229,[2],[4]⟩,
   ⟨1982230,[0],[4]⟩,
   ⟨1982232,[2],[2]⟩,
   ⟨1982233,[3, 6],[6, 7]⟩,
   ⟨1982234,[4, 7],[7, 8]⟩,
   ⟨1982260,[1],[2]⟩,
   ⟨1982261,[2],[2]⟩,
   ⟨1982262,[3],[4]⟩,
   ⟨1982272,[1],[2]⟩,
   ⟨1982273,[2],[2]⟩,
   ⟨1982274,[3],[4]⟩,
   ⟨1982276,[1],[2]⟩]),
 ([1982275, 1982287, 1982307, 1982311, 1982430, 1982439, 1982466, 1982491, 1982506, 1982559, 1982610, 1982634, 1982635, 1982670, 1982674, 1982715, 1982734, 1982742, 1982770, 1982779, 1982787, 1982826, 1982862, 1982895, 1982907, 1982911],[⟨1982277,[2],[4]⟩,
   ⟨1982278,[3],[4]⟩,
   ⟨1982288,[1],[2]⟩,
   ⟨1982289,[2],[4]⟩,
   ⟨1982290,[3],[4]⟩,
   ⟨1982308,[1],[2]⟩,
   ⟨1982309,[2],[2]⟩,
   ⟨1982310,[3],[4]⟩,
   ⟨1982312,[1],[2]⟩,
   ⟨1982313,[2],[4]⟩,
   ⟨1982314,[3],[4]⟩,
   ⟨1982430,[0],[4]⟩,
   ⟨1982432,[2],[2]⟩,
   ⟨1982433,[3],[4]⟩,
   ⟨1982434,[4],[4]⟩,
   ⟨1982440,[1],[2]⟩,
   ⟨1982441,[2],[2]⟩,
   ⟨1982442,[3],[4]⟩,
   ⟨1982466,[0],[4]⟩,
   ⟨1982468,[2],[2]⟩,
   ⟨1982469,[3],[4]⟩,
   ⟨1982470,[4],[4]⟩,
   ⟨1982492,[1],[2]⟩,
   ⟨1982493,[2],[4]⟩,
   ⟨1982494,[3],[4]⟩,
   ⟨1982506,[0],[4]⟩,
   ⟨1982508,[2],[2]⟩,
   ⟨1982560,[1],[2]⟩,
   ⟨1982561,[2],[2]⟩,
   ⟨1982562,[3],[4]⟩,
   ⟨1982610,[0],[4]⟩,
   ⟨1982612,[2],[2]⟩,
   ⟨1982613,[3],[4]⟩,
   ⟨1982614,[4],[4]⟩,
   ⟨1982634,[0],[4]⟩,
   ⟨1982636,[1],[2]⟩,
   ⟨1982637,[2],[4]⟩,
   ⟨1982638,[3],[4]⟩,
   ⟨1982640,[5, 6],[6, 7]⟩,
   ⟨1982641,[6, 7],[6, 7]⟩,
   ⟨1982670,[0],[4]⟩,
   ⟨1982672,[2],[2]⟩,
   ⟨1982673,[3],[4]⟩,
   ⟨1982674,[0],[4]⟩,
   ⟨1982676,[2],[2]⟩,
   ⟨1982677,[3, 7],[6, 7]⟩,
   ⟨1982678,[4, 8],[7, 8]⟩,
   ⟨1982716,[1],[2]⟩,
   ⟨1982717,[2],[2]⟩,
   ⟨1982718,[3],[4]⟩,
   ⟨1982734,[0],[4]⟩,
   ⟨1982736,[2],[2]⟩,
   ⟨1982742,[0],[4]⟩,
   ⟨1982744,[2],[2]⟩,
   ⟨1982745,[3],[4]⟩,
   ⟨1982746,[4],[4]⟩,
   ⟨1982770,[0],[4]⟩,
   ⟨1982772,[2],[2]⟩,
   ⟨1982780,[1],[2]⟩,
   ⟨1982781,[2],[4]⟩,
   ⟨1982782,[3],[4]⟩,
   ⟨1982788,[1],[2]⟩,
   ⟨1982789,[2],[2]⟩,
   ⟨1982790,[3],[4]⟩,
   ⟨1982826,[0],[4]⟩,
   ⟨1982828,[2],[2]⟩,
   ⟨1982829,[3],[4]⟩,
   ⟨1982830,[4],[4]⟩,
   ⟨1982862,[0],[4]⟩,
   ⟨1982864,[2],[2]⟩,
   ⟨1982865,[3],[4]⟩,
   ⟨1982866,[4],[4]⟩,
   ⟨1982896,[1],[2]⟩,
   ⟨1982897,[2],[2]⟩,
   ⟨1982898,[3],[4]⟩,
   ⟨1982908,[1],[2]⟩,
   ⟨1982909,[2],[2]⟩,
   ⟨1982910,[3],[4]⟩,
   ⟨1982912,[1],[2]⟩,
   ⟨1982913,[2],[4]⟩]),
 ([1982911, 1982931, 1982959, 1983019, 1983027, 1983075, 1983082, 1983166, 1983190, 1983195, 1983199, 1983202, 1983235, 1983247, 1983327, 1983354, 1983375, 1983406, 1983411, 1983414, 1983454, 1983466, 1983490, 1983510, 1983519, 1983531, 1983547, 1983559, 1983574, 1983594],[⟨1982914,[3],[4]⟩,
   ⟨1982932,[1],[2]⟩,
   ⟨1982933,[2],[2]⟩,
   ⟨1982934,[3],[4]⟩,
   ⟨1982960,[1],[2]⟩,
   ⟨1982961,[2],[4]⟩,
   ⟨1982962,[3],[4]⟩,
   ⟨1983020,[1],[2]⟩,
   ⟨1983021,[2],[4]⟩,
   ⟨1983022,[3],[4]⟩,
   ⟨1983028,[1],[2]⟩,
   ⟨1983029,[2],[2]⟩,
   ⟨1983030,[3],[4]⟩,
   ⟨1983076,[1],[2]⟩,
   ⟨1983077,[2],[2]⟩,
   ⟨1983078,[3],[4]⟩,
   ⟨1983082,[0],[4]⟩,
   ⟨1983084,[2],[2]⟩,
   ⟨1983166,[0],[4]⟩,
   ⟨1983168,[2],[2]⟩,
   ⟨1983190,[0],[4]⟩,
   ⟨1983192,[2],[2]⟩,
   ⟨1983196,[1],[2]⟩,
   ⟨1983197,[2],[2]⟩,
   ⟨1983198,[3],[4]⟩,
   ⟨1983200,[1],[2]⟩,
   ⟨1983201,[2],[4]⟩,
   ⟨1983202,[0],[4]⟩,
   ⟨1983204,[2],[2]⟩,
   ⟨1983205,[3, 6],[6, 7]⟩,
   ⟨1983236,[1],[2]⟩,
   ⟨1983237,[2],[4]⟩,
   ⟨1983238,[3],[4]⟩,
   ⟨1983248,[1],[2]⟩,
   ⟨1983249,[2],[4]⟩,
   ⟨1983250,[3],[4]⟩,
   ⟨1983328,[1],[2]⟩,
   ⟨1983329,[2],[2]⟩,
   ⟨1983330,[3],[4]⟩,
   ⟨1983354,[0],[4]⟩,
   ⟨1983356,[2],[2]⟩,
   ⟨1983357,[3],[4]⟩,
   ⟨1983358,[4],[4]⟩,
   ⟨1983376,[1],[2]⟩,
   ⟨1983377,[2],[2]⟩,
   ⟨1983378,[3],[4]⟩,
   ⟨1983406,[0],[4]⟩,
   ⟨1983408,[2],[2]⟩,
   ⟨1983412,[1],[2]⟩,
   ⟨1983413,[2],[2]⟩,
   ⟨1983414,[0],[4]⟩,
   ⟨1983416,[2],[2]⟩,
   ⟨1983417,[3],[4]⟩,
   ⟨1983418,[4],[4]⟩,
   ⟨1983454,[0],[4]⟩,
   ⟨1983456,[2],[2]⟩,
   ⟨1983466,[0],[4]⟩,
   ⟨1983468,[2],[2]⟩,
   ⟨1983490,[0],[4]⟩,
   ⟨1983492,[2],[2]⟩,
   ⟨1983510,[0],[4]⟩,
   ⟨1983512,[2],[2]⟩,
   ⟨1983513,[3],[4]⟩,
   ⟨1983514,[4],[4]⟩,
   ⟨1983520,[1],[2]⟩,
   ⟨1983521,[2],[2]⟩,
   ⟨1983522,[3],[4]⟩,
   ⟨1983532,[1],[2]⟩,
   ⟨1983533,[2],[2]⟩,
   ⟨1983534,[3],[4]⟩,
   ⟨1983548,[1],[2]⟩,
   ⟨1983549,[2],[4]⟩,
   ⟨1983550,[3],[4]⟩,
   ⟨1983560,[1],[2]⟩,
   ⟨1983561,[2],[4]⟩,
   ⟨1983562,[3],[4]⟩,
   ⟨1983574,[0],[4]⟩,
   ⟨1983576,[2],[2]⟩,
   ⟨1983594,[0],[4]⟩,
   ⟨1983596,[2],[2]⟩]),
 ([1983594, 1983607, 1983610, 1983679, 1983682, 1983694, 1983714, 1983730, 1983751, 1983754, 1983850, 1983862, 1983886, 1983939, 1983966, 1983990, 1984011, 1984015, 1984026, 1984062, 1984090, 1984095, 1984159, 1984191, 1984206, 1984222, 1984234, 1984239],[⟨1983597,[3],[4]⟩,
   ⟨1983598,[4],[4]⟩,
   ⟨1983608,[1],[2]⟩,
   ⟨1983609,[2],[4]⟩,
   ⟨1983610,[0],[4]⟩,
   ⟨1983612,[2],[2]⟩,
   ⟨1983613,[3, 6],[6, 7]⟩,
   ⟨1983614,[4, 7],[7, 8]⟩,
   ⟨1983680,[1],[2]⟩,
   ⟨1983681,[2],[4]⟩,
   ⟨1983682,[0],[4]⟩,
   ⟨1983684,[2],[2]⟩,
   ⟨1983685,[3, 6],[6, 7]⟩,
   ⟨1983694,[0],[4]⟩,
   ⟨1983696,[2],[2]⟩,
   ⟨1983714,[0],[4]⟩,
   ⟨1983716,[2],[2]⟩,
   ⟨1983717,[3],[4]⟩,
   ⟨1983718,[4],[4]⟩,
   ⟨1983730,[0],[4]⟩,
   ⟨1983732,[2],[2]⟩,
   ⟨1983752,[1],[2]⟩,
   ⟨1983753,[2],[4]⟩,
   ⟨1983754,[0],[4]⟩,
   ⟨1983756,[2],[2]⟩,
   ⟨1983757,[3, 6],[6, 7]⟩,
   ⟨1983758,[4, 7],[7, 8]⟩,
   ⟨1983850,[0],[4]⟩,
   ⟨1983852,[2],[2]⟩,
   ⟨1983862,[0],[4]⟩,
   ⟨1983864,[2],[2]⟩,
   ⟨1983886,[0],[4]⟩,
   ⟨1983888,[2],[2]⟩,
   ⟨1983940,[1],[2]⟩,
   ⟨1983941,[2],[2]⟩,
   ⟨1983942,[3],[4]⟩,
   ⟨1983966,[0],[4]⟩,
   ⟨1983968,[2],[2]⟩,
   ⟨1983969,[3],[4]⟩,
   ⟨1983970,[4],[4]⟩,
   ⟨1983990,[0],[4]⟩,
   ⟨1983992,[2],[2]⟩,
   ⟨1983993,[3],[4]⟩,
   ⟨1983994,[4],[4]⟩,
   ⟨1984012,[1],[2]⟩,
   ⟨1984013,[2],[2]⟩,
   ⟨1984014,[3],[4]⟩,
   ⟨1984016,[1],[2]⟩,
   ⟨1984017,[2],[4]⟩,
   ⟨1984018,[3],[4]⟩,
   ⟨1984026,[0],[4]⟩,
   ⟨1984028,[2],[2]⟩,
   ⟨1984029,[3],[4]⟩,
   ⟨1984030,[4],[4]⟩,
   ⟨1984062,[0],[4]⟩,
   ⟨1984064,[2],[2]⟩,
   ⟨1984065,[3],[4]⟩,
   ⟨1984066,[4],[4]⟩,
   ⟨1984090,[0],[4]⟩,
   ⟨1984092,[2],[2]⟩,
   ⟨1984096,[1],[2]⟩,
   ⟨1984097,[2],[2]⟩,
   ⟨1984098,[3],[4]⟩,
   ⟨1984160,[1],[2]⟩,
   ⟨1984161,[2],[4]⟩,
   ⟨1984162,[3],[4]⟩,
   ⟨1984192,[1],[2]⟩,
   ⟨1984193,[2],[2]⟩,
   ⟨1984194,[3],[4]⟩,
   ⟨1984206,[0],[4]⟩,
   ⟨1984208,[2],[2]⟩,
   ⟨1984209,[3],[4]⟩,
   ⟨1984210,[4],[4]⟩,
   ⟨1984222,[0],[4]⟩,
   ⟨1984224,[2],[2]⟩,
   ⟨1984234,[0],[4]⟩,
   ⟨1984236,[2],[2]⟩,
   ⟨1984240,[1],[2]⟩,
   ⟨1984241,[2],[2]⟩,
   ⟨1984242,[3],[4]⟩]),
 ([1984251, 1984275, 1984291, 1984299, 1984311, 1984326, 1984335, 1984362, 1984414, 1984431, 1984435, 1984446, 1984455, 1984462, 1984471, 1984474, 1984522, 1984530, 1984567, 1984591, 1984594, 1984602, 1984611, 1984639, 1984686, 1984699],[⟨1984252,[1],[2]⟩,
   ⟨1984253,[2],[2]⟩,
   ⟨1984254,[3],[4]⟩,
   ⟨1984276,[1],[2]⟩,
   ⟨1984277,[2],[2]⟩,
   ⟨1984278,[3],[4]⟩,
   ⟨1984292,[1],[2]⟩,
   ⟨1984293,[2],[4]⟩,
   ⟨1984294,[3],[4]⟩,
   ⟨1984300,[1],[2]⟩,
   ⟨1984301,[2],[2]⟩,
   ⟨1984302,[3],[4]⟩,
   ⟨1984312,[1],[2]⟩,
   ⟨1984313,[2],[2]⟩,
   ⟨1984314,[3],[4]⟩,
   ⟨1984326,[0],[4]⟩,
   ⟨1984328,[2],[2]⟩,
   ⟨1984329,[3],[4]⟩,
   ⟨1984330,[4],[4]⟩,
   ⟨1984336,[1],[2]⟩,
   ⟨1984337,[2],[2]⟩,
   ⟨1984338,[3],[4]⟩,
   ⟨1984362,[0],[4]⟩,
   ⟨1984364,[2],[2]⟩,
   ⟨1984365,[3],[4]⟩,
   ⟨1984366,[4],[4]⟩,
   ⟨1984414,[0],[4]⟩,
   ⟨1984416,[2],[2]⟩,
   ⟨1984432,[1],[2]⟩,
   ⟨1984433,[2],[2]⟩,
   ⟨1984434,[3],[4]⟩,
   ⟨1984436,[1],[2]⟩,
   ⟨1984437,[2],[4]⟩,
   ⟨1984438,[3],[4]⟩,
   ⟨1984446,[0],[4]⟩,
   ⟨1984448,[2],[2]⟩,
   ⟨1984449,[3],[4]⟩,
   ⟨1984450,[4],[4]⟩,
   ⟨1984456,[1],[2]⟩,
   ⟨1984457,[2],[2]⟩,
   ⟨1984458,[3],[4]⟩,
   ⟨1984462,[0],[4]⟩,
   ⟨1984464,[2],[2]⟩,
   ⟨1984472,[1],[2]⟩,
   ⟨1984473,[2],[4]⟩,
   ⟨1984474,[0],[4]⟩,
   ⟨1984476,[2],[2]⟩,
   ⟨1984477,[3, 6],[6, 7]⟩,
   ⟨1984478,[4, 7],[7, 8]⟩,
   ⟨1984522,[0],[4]⟩,
   ⟨1984524,[2],[2]⟩,
   ⟨1984530,[0],[4]⟩,
   ⟨1984532,[2],[2]⟩,
   ⟨1984533,[3],[4]⟩,
   ⟨1984534,[4],[4]⟩,
   ⟨1984568,[1],[2]⟩,
   ⟨1984569,[2],[4]⟩,
   ⟨1984570,[3],[4]⟩,
   ⟨1984592,[1],[2]⟩,
   ⟨1984593,[2],[4]⟩,
   ⟨1984594,[0],[4]⟩,
   ⟨1984596,[2],[2]⟩,
   ⟨1984597,[3, 6],[6, 7]⟩,
   ⟨1984598,[4, 7],[7, 8]⟩,
   ⟨1984602,[0],[4]⟩,
   ⟨1984604,[2],[2]⟩,
   ⟨1984605,[3],[4]⟩,
   ⟨1984606,[4],[4]⟩,
   ⟨1984612,[1],[2]⟩,
   ⟨1984613,[2],[2]⟩,
   ⟨1984614,[3],[4]⟩,
   ⟨1984640,[1],[2]⟩,
   ⟨1984641,[2],[4]⟩,
   ⟨1984642,[3],[4]⟩,
   ⟨1984686,[0],[4]⟩,
   ⟨1984688,[2],[2]⟩,
   ⟨1984689,[3],[4]⟩,
   ⟨1984690,[4],[4]⟩,
   ⟨1984700,[1],[2]⟩,
   ⟨1984701,[2],[4]⟩]),
 ([1984699, 1984735, 1984750, 1984774, 1984782, 1984791, 1984795, 1984810, 1984819, 1984839, 1984842, 1984887, 1984891, 1984899, 1984947, 1984962, 1985019, 1985031, 1985035, 1985067, 1985086, 1985106, 1985154, 1985179, 1985202, 1985211, 1985214],[⟨1984702,[3],[4]⟩,
   ⟨1984736,[1],[2]⟩,
   ⟨1984737,[2],[4]⟩,
   ⟨1984738,[3],[4]⟩,
   ⟨1984750,[0],[4]⟩,
   ⟨1984752,[2],[2]⟩,
   ⟨1984774,[0],[4]⟩,
   ⟨1984776,[2],[2]⟩,
   ⟨1984782,[0],[4]⟩,
   ⟨1984784,[2],[2]⟩,
   ⟨1984785,[3],[4]⟩,
   ⟨1984786,[4],[4]⟩,
   ⟨1984792,[1],[2]⟩,
   ⟨1984793,[2],[2]⟩,
   ⟨1984794,[3],[4]⟩,
   ⟨1984796,[1],[2]⟩,
   ⟨1984797,[2],[4]⟩,
   ⟨1984798,[3],[4]⟩,
   ⟨1984810,[0],[4]⟩,
   ⟨1984812,[2],[2]⟩,
   ⟨1984820,[1],[2]⟩,
   ⟨1984821,[2],[4]⟩,
   ⟨1984822,[3],[4]⟩,
   ⟨1984840,[1],[2]⟩,
   ⟨1984841,[2],[2]⟩,
   ⟨1984842,[0],[4]⟩,
   ⟨1984844,[2],[2]⟩,
   ⟨1984845,[3],[4]⟩,
   ⟨1984846,[4],[4]⟩,
   ⟨1984888,[1],[2]⟩,
   ⟨1984889,[2],[2]⟩,
   ⟨1984890,[3],[4]⟩,
   ⟨1984892,[1],[2]⟩,
   ⟨1984893,[2],[4]⟩,
   ⟨1984894,[3],[4]⟩,
   ⟨1984900,[1],[2]⟩,
   ⟨1984901,[2],[2]⟩,
   ⟨1984902,[3],[4]⟩,
   ⟨1984948,[1],[2]⟩,
   ⟨1984949,[2],[2]⟩,
   ⟨1984950,[3],[4]⟩,
   ⟨1984962,[0],[4]⟩,
   ⟨1984964,[2],[2]⟩,
   ⟨1984965,[3],[4]⟩,
   ⟨1984966,[4],[4]⟩,
   ⟨1985020,[1],[2]⟩,
   ⟨1985021,[2],[2]⟩,
   ⟨1985022,[3],[4]⟩,
   ⟨1985032,[1],[2]⟩,
   ⟨1985033,[2],[2]⟩,
   ⟨1985034,[3],[4]⟩,
   ⟨1985036,[1],[2]⟩,
   ⟨1985037,[2],[4]⟩,
   ⟨1985038,[3],[4]⟩,
   ⟨1985068,[1],[2]⟩,
   ⟨1985069,[2],[2]⟩,
   ⟨1985070,[3],[4]⟩,
   ⟨1985086,[0],[4]⟩,
   ⟨1985088,[2],[2]⟩,
   ⟨1985106,[0],[4]⟩,
   ⟨1985108,[2],[2]⟩,
   ⟨1985109,[3],[4]⟩,
   ⟨1985110,[4],[4]⟩,
   ⟨1985154,[0],[4]⟩,
   ⟨1985156,[2],[2]⟩,
   ⟨1985157,[3],[4]⟩,
   ⟨1985158,[4],[4]⟩,
   ⟨1985180,[1],[2]⟩,
   ⟨1985181,[2],[4]⟩,
   ⟨1985182,[3],[4]⟩,
   ⟨1985202,[0],[4]⟩,
   ⟨1985204,[2],[2]⟩,
   ⟨1985205,[3],[4]⟩,
   ⟨1985206,[4],[4]⟩,
   ⟨1985212,[1],[2]⟩,
   ⟨1985213,[2],[2]⟩,
   ⟨1985214,[0],[4]⟩,
   ⟨1985216,[2],[2]⟩,
   ⟨1985217,[3],[4]⟩,
   ⟨1985218,[4],[4]⟩]),
 ([1985350, 1985362, 1985379, 1985406, 1985422, 1985451, 1985514, 1985575, 1985590, 1985611, 1985670, 1985671, 1985686, 1985707, 1985734, 1985746, 1985755, 1985790, 1985866, 1985899, 1985907, 1985922, 1985934, 1985947, 1985950, 1985959, 1985979, 1985982],[⟨1985350,[0],[4]⟩,
   ⟨1985352,[2],[2]⟩,
   ⟨1985362,[0],[4]⟩,
   ⟨1985364,[2],[2]⟩,
   ⟨1985380,[1],[2]⟩,
   ⟨1985381,[2],[2]⟩,
   ⟨1985382,[3],[4]⟩,
   ⟨1985406,[0],[4]⟩,
   ⟨1985408,[2],[2]⟩,
   ⟨1985409,[3],[4]⟩,
   ⟨1985410,[4],[4]⟩,
   ⟨1985422,[0],[4]⟩,
   ⟨1985424,[2],[2]⟩,
   ⟨1985452,[1],[2]⟩,
   ⟨1985453,[2],[2]⟩,
   ⟨1985454,[3],[4]⟩,
   ⟨1985514,[0],[4]⟩,
   ⟨1985516,[2],[2]⟩,
   ⟨1985517,[3],[4]⟩,
   ⟨1985518,[4],[4]⟩,
   ⟨1985576,[1],[2]⟩,
   ⟨1985577,[2],[4]⟩,
   ⟨1985578,[3],[4]⟩,
   ⟨1985590,[0],[4]⟩,
   ⟨1985592,[2],[2]⟩,
   ⟨1985612,[1],[2]⟩,
   ⟨1985613,[2],[4]⟩,
   ⟨1985614,[3],[4]⟩,
   ⟨1985670,[0],[4]⟩,
   ⟨1985672,[1],[2]⟩,
   ⟨1985673,[2],[4]⟩,
   ⟨1985674,[3],[4]⟩,
   ⟨1985676,[5, 6],[6, 7]⟩,
   ⟨1985677,[6, 7],[6, 7]⟩,
   ⟨1985678,[7, 8],[7, 8]⟩,
   ⟨1985686,[0],[4]⟩,
   ⟨1985688,[2],[2]⟩,
   ⟨1985708,[1],[2]⟩,
   ⟨1985709,[2],[4]⟩,
   ⟨1985710,[3],[4]⟩,
   ⟨1985734,[0],[4]⟩,
   ⟨1985736,[2],[2]⟩,
   ⟨1985746,[0],[4]⟩,
   ⟨1985748,[2],[2]⟩,
   ⟨1985756,[1],[2]⟩,
   ⟨1985757,[2],[4]⟩,
   ⟨1985758,[3],[4]⟩,
   ⟨1985790,[0],[4]⟩,
   ⟨1985792,[2],[2]⟩,
   ⟨1985793,[3],[4]⟩,
   ⟨1985794,[4],[4]⟩,
   ⟨1985866,[0],[4]⟩,
   ⟨1985868,[2],[2]⟩,
   ⟨1985900,[1],[2]⟩,
   ⟨1985901,[2],[4]⟩,
   ⟨1985902,[3],[4]⟩,
   ⟨1985908,[1],[2]⟩,
   ⟨1985909,[2],[2]⟩,
   ⟨1985910,[3],[4]⟩,
   ⟨1985922,[0],[4]⟩,
   ⟨1985924,[2],[2]⟩,
   ⟨1985925,[3],[4]⟩,
   ⟨1985926,[4],[4]⟩,
   ⟨1985934,[0],[4]⟩,
   ⟨1985936,[2],[2]⟩,
   ⟨1985937,[3],[4]⟩,
   ⟨1985938,[4],[4]⟩,
   ⟨1985948,[1],[2]⟩,
   ⟨1985949,[2],[4]⟩,
   ⟨1985950,[0],[4]⟩,
   ⟨1985952,[2],[2]⟩,
   ⟨1985953,[3, 6],[6, 7]⟩,
   ⟨1985954,[4, 7],[7, 8]⟩,
   ⟨1985960,[1],[2]⟩,
   ⟨1985961,[2],[4]⟩,
   ⟨1985962,[3],[4]⟩,
   ⟨1985980,[1],[2]⟩,
   ⟨1985981,[2],[2]⟩,
   ⟨1985982,[0],[4]⟩,
   ⟨1985984,[2],[2]⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap0 : ∀ n ∈ (packed[0]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1979839, 1979842, 1979850, 1979931, 1979946, 1979959, 1979974, 1979986, 1979991, 1979994, 1980006, 1980022, 1980090, 1980091, 1980099, 1980127, 1980159, 1980175, 1980226, 1980231, 1980255, 1980306, 1980327, 1980415, 1980450, 1980451, 1980459] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1959880243043
  · exact H2PilotPrimes.p1959886182563
  · exact H2PilotPrimes.p1959902021327
  · exact H2PilotPrimes.p1960062392417
  · exact H2PilotPrimes.p1960092091487
  · exact H2PilotPrimes.p1960117830863
  · exact H2PilotPrimes.p1960147530353
  · exact H2PilotPrimes.p1960171290107
  · exact H2PilotPrimes.p1960181190047
  · exact H2PilotPrimes.p1960187130023
  · exact H2PilotPrimes.p1960210890017
  · exact H2PilotPrimes.p1960242570233
  · exact H2PilotPrimes.p1960377214007
  · exact H2PilotPrimes.p1960379194097
  · exact H2PilotPrimes.p1960395034853
  · exact H2PilotPrimes.p1960450478003
  · exact H2PilotPrimes.p1960513842563
  · exact H2PilotPrimes.p1960545525227
  · exact H2PilotPrimes.p1960646515427
  · exact H2PilotPrimes.p1960656416567
  · exact H2PilotPrimes.p1960703942387
  · exact H2PilotPrimes.p1960804936667
  · exact H2PilotPrimes.p1960846523303
  · exact H2PilotPrimes.p1961020795907
  · exact H2PilotPrimes.p1961090111027
  · exact H2PilotPrimes.p1961092091477
  · exact H2PilotPrimes.p1961107935113
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C0 : (packed[0]?.getD ([], [])).2.all (checkRecord (packed[0]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex0 : ∀ u ∈ (packed[0]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap0 C0 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap1 : ∀ n ∈ (packed[1]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1980459, 1980471, 1980502, 1980507, 1980510, 1980535, 1980567, 1980582, 1980586, 1980595, 1980619, 1980634, 1980646, 1980651, 1980687, 1980694, 1980810, 1980834, 1980862, 1980871, 1980879, 1980891, 1980934, 1980939, 1980955, 1980975, 1981015, 1981074, 1981095] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1961107935113
  · exact H2PilotPrimes.p1961131700687
  · exact H2PilotPrimes.p1961193095753
  · exact H2PilotPrimes.p1961202998273
  · exact H2PilotPrimes.p1961208939797
  · exact H2PilotPrimes.p1961258452847
  · exact H2PilotPrimes.p1961321830463
  · exact H2PilotPrimes.p1961351539073
  · exact H2PilotPrimes.p1961359461407
  · exact H2PilotPrimes.p1961377286717
  · exact H2PilotPrimes.p1961424821273
  · exact H2PilotPrimes.p1961454530663
  · exact H2PilotPrimes.p1961478298337
  · exact H2PilotPrimes.p1961488201577
  · exact H2PilotPrimes.p1961559505643
  · exact H2PilotPrimes.p1961573370473
  · exact H2PilotPrimes.p1961803137647
  · exact H2PilotPrimes.p1961850677363
  · exact H2PilotPrimes.p1961906141093
  · exact H2PilotPrimes.p1961923968887
  · exact H2PilotPrimes.p1961939815883
  · exact H2PilotPrimes.p1961963586497
  · exact H2PilotPrimes.p1962048765713
  · exact H2PilotPrimes.p1962058670393
  · exact H2PilotPrimes.p1962090365537
  · exact H2PilotPrimes.p1962129984827
  · exact H2PilotPrimes.p1962209224607
  · exact H2PilotPrimes.p1962326106203
  · exact H2PilotPrimes.p1962367708967
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C1 : (packed[1]?.getD ([], [])).2.all (checkRecord (packed[1]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex1 : ∀ u ∈ (packed[1]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap1 C1 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap2 : ∀ n ∈ (packed[2]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1981095, 1981102, 1981146, 1981167, 1981195, 1981287, 1981314, 1981354, 1981366, 1981374, 1981395, 1981399, 1981446, 1981459, 1981471, 1981474, 1981495, 1981510, 1981527, 1981551, 1981579, 1981587, 1981590, 1981606, 1981639, 1981642, 1981647, 1981666] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1962367708967
  · exact H2PilotPrimes.p1962381576653
  · exact H2PilotPrimes.p1962468746087
  · exact H2PilotPrimes.p1962510350363
  · exact H2PilotPrimes.p1962565823417
  · exact H2PilotPrimes.p1962748097543
  · exact H2PilotPrimes.p1962801592643
  · exact H2PilotPrimes.p1962880845983
  · exact H2PilotPrimes.p1962904622297
  · exact H2PilotPrimes.p1962920473253
  · exact H2PilotPrimes.p1962962082317
  · exact H2PilotPrimes.p1962970007903
  · exact H2PilotPrimes.p1963063134737
  · exact H2PilotPrimes.p1963088893613
  · exact H2PilotPrimes.p1963112671187
  · exact H2PilotPrimes.p1963118615603
  · exact H2PilotPrimes.p1963160226767
  · exact H2PilotPrimes.p1963189949297
  · exact H2PilotPrimes.p1963223635103
  · exact H2PilotPrimes.p1963271192027
  · exact H2PilotPrimes.p1963326675833
  · exact H2PilotPrimes.p1963342528493
  · exact H2PilotPrimes.p1963348473257
  · exact H2PilotPrimes.p1963380178817
  · exact H2PilotPrimes.p1963445572343
  · exact H2PilotPrimes.p1963451517263
  · exact H2PilotPrimes.p1963461425483
  · exact H2PilotPrimes.p1963499076947
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C2 : (packed[2]?.getD ([], [])).2.all (checkRecord (packed[2]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex2 : ∀ u ∈ (packed[2]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap2 C2 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap3 : ∀ n ∈ (packed[3]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1981695, 1981707, 1981750, 1981771, 1981795, 1981819, 1981867, 1981911, 1981914, 1981930, 1981942, 1981995, 1982007, 1982046, 1982050, 1982079, 1982095, 1982106, 1982107, 1982130, 1982142, 1982179, 1982227, 1982230, 1982259, 1982271, 1982275] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1963556545667
  · exact H2PilotPrimes.p1963580326073
  · exact H2PilotPrimes.p1963665540377
  · exact H2PilotPrimes.p1963707157337
  · exact H2PilotPrimes.p1963754720117
  · exact H2PilotPrimes.p1963802283473
  · exact H2PilotPrimes.p1963897411913
  · exact H2PilotPrimes.p1963984615007
  · exact H2PilotPrimes.p1963990560743
  · exact H2PilotPrimes.p1964022271487
  · exact H2PilotPrimes.p1964046054713
  · exact H2PilotPrimes.p1964151099017
  · exact H2PilotPrimes.p1964174883023
  · exact H2PilotPrimes.p1964252182037
  · exact H2PilotPrimes.p1964260110227
  · exact H2PilotPrimes.p1964317590083
  · exact H2PilotPrimes.p1964349303467
  · exact H2PilotPrimes.p1964371106567
  · exact H2PilotPrimes.p1964373088673
  · exact H2PilotPrimes.p1964418677387
  · exact H2PilotPrimes.p1964442463013
  · exact H2PilotPrimes.p1964515802933
  · exact H2PilotPrimes.p1964610948653
  · exact H2PilotPrimes.p1964616895337
  · exact H2PilotPrimes.p1964674380413
  · exact H2PilotPrimes.p1964698167587
  · exact H2PilotPrimes.p1964706096677
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C3 : (packed[3]?.getD ([], [])).2.all (checkRecord (packed[3]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex3 : ∀ u ∈ (packed[3]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap3 C3 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap4 : ∀ n ∈ (packed[4]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1982275, 1982287, 1982307, 1982311, 1982430, 1982439, 1982466, 1982491, 1982506, 1982559, 1982610, 1982634, 1982635, 1982670, 1982674, 1982715, 1982734, 1982742, 1982770, 1982779, 1982787, 1982826, 1982862, 1982895, 1982907, 1982911] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1964706096677
  · exact H2PilotPrimes.p1964729884043
  · exact H2PilotPrimes.p1964769529973
  · exact H2PilotPrimes.p1964777459207
  · exact H2PilotPrimes.p1965013361237
  · exact H2PilotPrimes.p1965031203143
  · exact H2PilotPrimes.p1965084729347
  · exact H2PilotPrimes.p1965134291297
  · exact H2PilotPrimes.p1965164028767
  · exact H2PilotPrimes.p1965269102963
  · exact H2PilotPrimes.p1965370214747
  · exact H2PilotPrimes.p1965417797663
  · exact H2PilotPrimes.p1965419780297
  · exact H2PilotPrimes.p1965489173117
  · exact H2PilotPrimes.p1965497103803
  · exact H2PilotPrimes.p1965578394257
  · exact H2PilotPrimes.p1965616066013
  · exact H2PilotPrimes.p1965631927913
  · exact H2PilotPrimes.p1965687445067
  · exact H2PilotPrimes.p1965705290033
  · exact H2PilotPrimes.p1965721152293
  · exact H2PilotPrimes.p1965798481727
  · exact H2PilotPrimes.p1965869864093
  · exact H2PilotPrimes.p1965935299067
  · exact H2PilotPrimes.p1965959093873
  · exact H2PilotPrimes.p1965967025507
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C4 : (packed[4]?.getD ([], [])).2.all (checkRecord (packed[4]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex4 : ∀ u ∈ (packed[4]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap4 C4 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap5 : ∀ n ∈ (packed[5]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1982911, 1982931, 1982959, 1983019, 1983027, 1983075, 1983082, 1983166, 1983190, 1983195, 1983199, 1983202, 1983235, 1983247, 1983327, 1983354, 1983375, 1983406, 1983411, 1983414, 1983454, 1983466, 1983490, 1983510, 1983519, 1983531, 1983547, 1983559, 1983574, 1983594] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1965967025507
  · exact H2PilotPrimes.p1966006683917
  · exact H2PilotPrimes.p1966062206363
  · exact H2PilotPrimes.p1966181185673
  · exact H2PilotPrimes.p1966197049853
  · exact H2PilotPrimes.p1966292236277
  · exact H2PilotPrimes.p1966306117823
  · exact H2PilotPrimes.p1966472700197
  · exact H2PilotPrimes.p1966520296457
  · exact H2PilotPrimes.p1966530212417
  · exact H2PilotPrimes.p1966538145203
  · exact H2PilotPrimes.p1966544094803
  · exact H2PilotPrimes.p1966609540997
  · exact H2PilotPrimes.p1966633339883
  · exact H2PilotPrimes.p1966792002803
  · exact H2PilotPrimes.p1966845552983
  · exact H2PilotPrimes.p1966887203627
  · exact H2PilotPrimes.p1966948688717
  · exact H2PilotPrimes.p1966958605757
  · exact H2PilotPrimes.p1966964555993
  · exact H2PilotPrimes.p1967043893333
  · exact H2PilotPrimes.p1967067694847
  · exact H2PilotPrimes.p1967115298307
  · exact H2PilotPrimes.p1967154968297
  · exact H2PilotPrimes.p1967172819923
  · exact H2PilotPrimes.p1967196622217
  · exact H2PilotPrimes.p1967228358833
  · exact H2PilotPrimes.p1967252161463
  · exact H2PilotPrimes.p1967281914953
  · exact H2PilotPrimes.p1967321586623
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C5 : (packed[5]?.getD ([], [])).2.all (checkRecord (packed[5]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex5 : ∀ u ∈ (packed[5]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap5 C5 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap6 : ∀ n ∈ (packed[6]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1983594, 1983607, 1983610, 1983679, 1983682, 1983694, 1983714, 1983730, 1983751, 1983754, 1983850, 1983862, 1983886, 1983939, 1983966, 1983990, 1984011, 1984015, 1984026, 1984062, 1984090, 1984095, 1984159, 1984191, 1984206, 1984222, 1984234, 1984239] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1967321586623
  · exact H2PilotPrimes.p1967347373423
  · exact H2PilotPrimes.p1967353324247
  · exact H2PilotPrimes.p1967490195683
  · exact H2PilotPrimes.p1967496146723
  · exact H2PilotPrimes.p1967519950973
  · exact H2PilotPrimes.p1967559625043
  · exact H2PilotPrimes.p1967591364587
  · exact H2PilotPrimes.p1967633023127
  · exact H2PilotPrimes.p1967638974383
  · exact H2PilotPrimes.p1967829419327
  · exact H2PilotPrimes.p1967853225593
  · exact H2PilotPrimes.p1967900838557
  · exact H2PilotPrimes.p1968005985893
  · exact H2PilotPrimes.p1968059552597
  · exact H2PilotPrimes.p1968107168057
  · exact H2PilotPrimes.p1968148832057
  · exact H2PilotPrimes.p1968156768107
  · exact H2PilotPrimes.p1968178592327
  · exact H2PilotPrimes.p1968250017893
  · exact H2PilotPrimes.p1968305572007
  · exact H2PilotPrimes.p1968315492467
  · exact H2PilotPrimes.p1968442476563
  · exact H2PilotPrimes.p1968505970147
  · exact H2PilotPrimes.p1968535733117
  · exact H2PilotPrimes.p1968567480533
  · exact H2PilotPrimes.p1968591291263
  · exact H2PilotPrimes.p1968601212443
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C6 : (packed[6]?.getD ([], [])).2.all (checkRecord (packed[6]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex6 : ∀ u ∈ (packed[6]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap6 C6 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap7 : ∀ n ∈ (packed[7]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1984251, 1984275, 1984291, 1984299, 1984311, 1984326, 1984335, 1984362, 1984414, 1984431, 1984435, 1984446, 1984455, 1984462, 1984471, 1984474, 1984522, 1984530, 1984567, 1984591, 1984594, 1984602, 1984611, 1984639, 1984686, 1984699] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1968625023377
  · exact H2PilotPrimes.p1968672645677
  · exact H2PilotPrimes.p1968704394197
  · exact H2PilotPrimes.p1968720268553
  · exact H2PilotPrimes.p1968744080207
  · exact H2PilotPrimes.p1968773844977
  · exact H2PilotPrimes.p1968791703947
  · exact H2PilotPrimes.p1968845281343
  · exact H2PilotPrimes.p1968948469493
  · exact H2PilotPrimes.p1968982204667
  · exact H2PilotPrimes.p1968990142397
  · exact H2PilotPrimes.p1969011971237
  · exact H2PilotPrimes.p1969029831287
  · exact H2PilotPrimes.p1969043722493
  · exact H2PilotPrimes.p1969061582687
  · exact H2PilotPrimes.p1969067536103
  · exact H2PilotPrimes.p1969162791983
  · exact H2PilotPrimes.p1969178668187
  · exact H2PilotPrimes.p1969252096463
  · exact H2PilotPrimes.p1969299726347
  · exact H2PilotPrimes.p1969305680123
  · exact H2PilotPrimes.p1969321556903
  · exact H2PilotPrimes.p1969339418357
  · exact H2PilotPrimes.p1969394987843
  · exact H2PilotPrimes.p1969488266957
  · exact H2PilotPrimes.p1969514067953
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C7 : (packed[7]?.getD ([], [])).2.all (checkRecord (packed[7]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex7 : ∀ u ∈ (packed[7]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap7 C7 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap8 : ∀ n ∈ (packed[8]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1984699, 1984735, 1984750, 1984774, 1984782, 1984791, 1984795, 1984810, 1984819, 1984839, 1984842, 1984887, 1984891, 1984899, 1984947, 1984962, 1985019, 1985031, 1985035, 1985067, 1985086, 1985106, 1985154, 1985179, 1985202, 1985211, 1985214] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1969514067953
  · exact H2PilotPrimes.p1969585517747
  · exact H2PilotPrimes.p1969615288877
  · exact H2PilotPrimes.p1969662923153
  · exact H2PilotPrimes.p1969678801373
  · exact H2PilotPrimes.p1969696664447
  · exact H2PilotPrimes.p1969704603617
  · exact H2PilotPrimes.p1969734375647
  · exact H2PilotPrimes.p1969752238973
  · exact H2PilotPrimes.p1969791935543
  · exact H2PilotPrimes.p1969797890063
  · exact H2PilotPrimes.p1969887208943
  · exact H2PilotPrimes.p1969895148497
  · exact H2PilotPrimes.p1969911027653
  · exact H2PilotPrimes.p1970006303933
  · exact H2PilotPrimes.p1970036078243
  · exact H2PilotPrimes.p1970149222673
  · exact H2PilotPrimes.p1970173042967
  · exact H2PilotPrimes.p1970180983097
  · exact H2PilotPrimes.p1970244504713
  · exact H2PilotPrimes.p1970282221157
  · exact H2PilotPrimes.p1970321923067
  · exact H2PilotPrimes.p1970417209283
  · exact H2PilotPrimes.p1970466838433
  · exact H2PilotPrimes.p1970512497803
  · exact H2PilotPrimes.p1970530364657
  · exact H2PilotPrimes.p1970536320293
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C8 : (packed[8]?.getD ([], [])).2.all (checkRecord (packed[8]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex8 : ∀ u ∈ (packed[8]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap8 C8 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap9 : ∀ n ∈ (packed[9]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1985350, 1985362, 1985379, 1985406, 1985422, 1985451, 1985514, 1985575, 1985590, 1985611, 1985670, 1985671, 1985686, 1985707, 1985734, 1985746, 1985755, 1985790, 1985866, 1985899, 1985907, 1985922, 1985934, 1985947, 1985950, 1985959, 1985979, 1985982] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1970806318577
  · exact H2PilotPrimes.p1970830142843
  · exact H2PilotPrimes.p1970863894133
  · exact H2PilotPrimes.p1970917499717
  · exact H2PilotPrimes.p1970949266333
  · exact H2PilotPrimes.p1971006843977
  · exact H2PilotPrimes.p1971131929343
  · exact H2PilotPrimes.p1971253047527
  · exact H2PilotPrimes.p1971282831257
  · exact H2PilotPrimes.p1971324528857
  · exact H2PilotPrimes.p1971441681617
  · exact H2PilotPrimes.p1971443667287
  · exact H2PilotPrimes.p1971473452457
  · exact H2PilotPrimes.p1971515152073
  · exact H2PilotPrimes.p1971568766513
  · exact H2PilotPrimes.p1971592595387
  · exact H2PilotPrimes.p1971610467137
  · exact H2PilotPrimes.p1971679969157
  · exact H2PilotPrimes.p1971830892047
  · exact H2PilotPrimes.p1971896426153
  · exact H2PilotPrimes.p1971912313373
  · exact H2PilotPrimes.p1971942102083
  · exact H2PilotPrimes.p1971965933213
  · exact H2PilotPrimes.p1971991750433
  · exact H2PilotPrimes.p1971997708277
  · exact H2PilotPrimes.p1972015581863
  · exact H2PilotPrimes.p1972055301233
  · exact H2PilotPrimes.p1972061259173
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C9 : (packed[9]?.getD ([], [])).2.all (checkRecord (packed[9]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex9 : ∀ u ∈ (packed[9]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap9 C9 r hr v hv hs
private def blocks : List (List Nat) := packed.map (fun b => b.2.map WidthRecord.u)
private theorem allBlocks : blocks.Forall (fun ws => ∀ u ∈ ws, ∀ v, u ≤ v → Strict u v → False) := ⟨ex0, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8, ex9⟩
private theorem excludes : ∀ u ∈ blocks.flatten, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp hu
  exact List.forall_iff_forall_mem.mp allBlocks b hb u hm v hv hs
end H2PilotBlock000
namespace H2PilotBlock001
open H2Base H2Record
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private def packed : List (List Nat × List WidthRecord) := [
 ([1985982, 1986010, 1986015, 1986027, 1986046, 1986066, 1986087, 1986094, 1986111, 1986135, 1986162, 1986199, 1986202, 1986234, 1986255, 1986270, 1986294, 1986295, 1986331, 1986342, 1986406, 1986414, 1986447, 1986487, 1986510, 1986522],[⟨1985985,[3],[4]⟩,
   ⟨1985986,[4],[4]⟩,
   ⟨1986010,[0],[4]⟩,
   ⟨1986012,[2],[2]⟩,
   ⟨1986016,[1],[2]⟩,
   ⟨1986017,[2],[2]⟩,
   ⟨1986018,[3],[4]⟩,
   ⟨1986028,[1],[2]⟩,
   ⟨1986029,[2],[2]⟩,
   ⟨1986030,[3],[4]⟩,
   ⟨1986046,[0],[4]⟩,
   ⟨1986048,[2],[2]⟩,
   ⟨1986066,[0],[4]⟩,
   ⟨1986068,[2],[2]⟩,
   ⟨1986069,[3],[4]⟩,
   ⟨1986070,[4],[4]⟩,
   ⟨1986088,[1],[2]⟩,
   ⟨1986089,[2],[2]⟩,
   ⟨1986090,[3],[4]⟩,
   ⟨1986094,[0],[4]⟩,
   ⟨1986096,[2],[2]⟩,
   ⟨1986112,[1],[2]⟩,
   ⟨1986113,[2],[2]⟩,
   ⟨1986114,[3],[4]⟩,
   ⟨1986136,[1],[2]⟩,
   ⟨1986137,[2],[2]⟩,
   ⟨1986138,[3],[4]⟩,
   ⟨1986162,[0],[4]⟩,
   ⟨1986164,[2],[2]⟩,
   ⟨1986165,[3],[4]⟩,
   ⟨1986166,[4],[4]⟩,
   ⟨1986200,[1],[2]⟩,
   ⟨1986201,[2],[4]⟩,
   ⟨1986202,[0],[4]⟩,
   ⟨1986204,[2],[2]⟩,
   ⟨1986205,[3, 6],[6, 7]⟩,
   ⟨1986234,[0],[4]⟩,
   ⟨1986236,[2],[2]⟩,
   ⟨1986237,[3],[4]⟩,
   ⟨1986238,[4],[4]⟩,
   ⟨1986256,[1],[2]⟩,
   ⟨1986257,[2],[2]⟩,
   ⟨1986258,[3],[4]⟩,
   ⟨1986270,[0],[4]⟩,
   ⟨1986272,[2],[2]⟩,
   ⟨1986273,[3],[4]⟩,
   ⟨1986274,[4],[4]⟩,
   ⟨1986294,[0],[4]⟩,
   ⟨1986296,[1],[2]⟩,
   ⟨1986297,[2],[4]⟩,
   ⟨1986298,[3],[4]⟩,
   ⟨1986300,[5, 6],[6, 7]⟩,
   ⟨1986301,[6, 7],[6, 7]⟩,
   ⟨1986332,[1],[2]⟩,
   ⟨1986333,[2],[4]⟩,
   ⟨1986334,[3],[4]⟩,
   ⟨1986342,[0],[4]⟩,
   ⟨1986344,[2],[2]⟩,
   ⟨1986345,[3],[4]⟩,
   ⟨1986346,[4],[4]⟩,
   ⟨1986406,[0],[4]⟩,
   ⟨1986408,[2],[2]⟩,
   ⟨1986414,[0],[4]⟩,
   ⟨1986416,[2],[2]⟩,
   ⟨1986417,[3],[4]⟩,
   ⟨1986418,[4],[4]⟩,
   ⟨1986448,[1],[2]⟩,
   ⟨1986449,[2],[2]⟩,
   ⟨1986450,[3],[4]⟩,
   ⟨1986488,[1],[2]⟩,
   ⟨1986489,[2],[4]⟩,
   ⟨1986490,[3],[4]⟩,
   ⟨1986510,[0],[4]⟩,
   ⟨1986512,[2],[2]⟩,
   ⟨1986513,[3],[4]⟩,
   ⟨1986514,[4],[4]⟩,
   ⟨1986522,[0],[4]⟩,
   ⟨1986524,[2],[2]⟩,
   ⟨1986525,[3],[4]⟩,
   ⟨1986526,[4],[4]⟩]),
 ([1986531, 1986582, 1986607, 1986639, 1986675, 1986679, 1986702, 1986735, 1986739, 1986750, 1986754, 1986771, 1986810, 1986831, 1986882, 1986910, 1986942, 1986946, 1986951, 1986967, 1987015, 1987026, 1987039, 1987042, 1987075, 1987095],[⟨1986532,[1],[2]⟩,
   ⟨1986533,[2],[2]⟩,
   ⟨1986534,[3],[4]⟩,
   ⟨1986582,[0],[4]⟩,
   ⟨1986584,[2],[2]⟩,
   ⟨1986585,[3],[4]⟩,
   ⟨1986586,[4],[4]⟩,
   ⟨1986608,[1],[2]⟩,
   ⟨1986609,[2],[4]⟩,
   ⟨1986610,[3],[4]⟩,
   ⟨1986640,[1],[2]⟩,
   ⟨1986641,[2],[2]⟩,
   ⟨1986642,[3],[4]⟩,
   ⟨1986676,[1],[2]⟩,
   ⟨1986677,[2],[2]⟩,
   ⟨1986678,[3],[4]⟩,
   ⟨1986680,[1],[2]⟩,
   ⟨1986681,[2],[4]⟩,
   ⟨1986682,[3],[4]⟩,
   ⟨1986702,[0],[4]⟩,
   ⟨1986704,[2],[2]⟩,
   ⟨1986705,[3],[4]⟩,
   ⟨1986706,[4],[4]⟩,
   ⟨1986736,[1],[2]⟩,
   ⟨1986737,[2],[2]⟩,
   ⟨1986738,[3],[4]⟩,
   ⟨1986740,[1],[2]⟩,
   ⟨1986741,[2],[4]⟩,
   ⟨1986742,[3],[4]⟩,
   ⟨1986750,[0],[4]⟩,
   ⟨1986752,[2],[2]⟩,
   ⟨1986753,[3],[4]⟩,
   ⟨1986754,[0],[4]⟩,
   ⟨1986756,[2],[2]⟩,
   ⟨1986757,[3, 7],[6, 7]⟩,
   ⟨1986758,[4, 8],[7, 8]⟩,
   ⟨1986772,[1],[2]⟩,
   ⟨1986773,[2],[2]⟩,
   ⟨1986774,[3],[4]⟩,
   ⟨1986810,[0],[4]⟩,
   ⟨1986812,[2],[2]⟩,
   ⟨1986813,[3],[4]⟩,
   ⟨1986814,[4],[4]⟩,
   ⟨1986832,[1],[2]⟩,
   ⟨1986833,[2],[2]⟩,
   ⟨1986834,[3],[4]⟩,
   ⟨1986882,[0],[4]⟩,
   ⟨1986884,[2],[2]⟩,
   ⟨1986885,[3],[4]⟩,
   ⟨1986886,[4],[4]⟩,
   ⟨1986910,[0],[4]⟩,
   ⟨1986912,[2],[2]⟩,
   ⟨1986942,[0],[4]⟩,
   ⟨1986944,[2],[2]⟩,
   ⟨1986945,[3],[4]⟩,
   ⟨1986946,[0],[4]⟩,
   ⟨1986948,[2],[2]⟩,
   ⟨1986949,[3, 7],[6, 7]⟩,
   ⟨1986952,[1],[2]⟩,
   ⟨1986953,[2],[2]⟩,
   ⟨1986954,[3],[4]⟩,
   ⟨1986968,[1],[2]⟩,
   ⟨1986969,[2],[4]⟩,
   ⟨1986970,[3],[4]⟩,
   ⟨1987016,[1],[2]⟩,
   ⟨1987017,[2],[4]⟩,
   ⟨1987018,[3],[4]⟩,
   ⟨1987026,[0],[4]⟩,
   ⟨1987028,[2],[2]⟩,
   ⟨1987029,[3],[4]⟩,
   ⟨1987030,[4],[4]⟩,
   ⟨1987040,[1],[2]⟩,
   ⟨1987041,[2],[4]⟩,
   ⟨1987042,[0],[4]⟩,
   ⟨1987044,[2],[2]⟩,
   ⟨1987045,[3, 6],[6, 7]⟩,
   ⟨1987076,[1],[2]⟩,
   ⟨1987077,[2],[4]⟩,
   ⟨1987078,[3],[4]⟩,
   ⟨1987096,[1],[2]⟩]),
 ([1987095, 1987099, 1987122, 1987146, 1987179, 1987186, 1987191, 1987195, 1987222, 1987231, 1987251, 1987275, 1987290, 1987294, 1987302, 1987342, 1987351, 1987359, 1987410, 1987422, 1987435, 1987450, 1987462, 1987479, 1987494, 1987507, 1987515],[⟨1987097,[2],[2]⟩,
   ⟨1987098,[3],[4]⟩,
   ⟨1987100,[1],[2]⟩,
   ⟨1987101,[2],[4]⟩,
   ⟨1987102,[3],[4]⟩,
   ⟨1987122,[0],[4]⟩,
   ⟨1987124,[2],[2]⟩,
   ⟨1987125,[3],[4]⟩,
   ⟨1987126,[4],[4]⟩,
   ⟨1987146,[0],[4]⟩,
   ⟨1987148,[2],[2]⟩,
   ⟨1987149,[3],[4]⟩,
   ⟨1987150,[4],[4]⟩,
   ⟨1987180,[1],[2]⟩,
   ⟨1987181,[2],[2]⟩,
   ⟨1987182,[3],[4]⟩,
   ⟨1987186,[0],[4]⟩,
   ⟨1987188,[2],[2]⟩,
   ⟨1987192,[1],[2]⟩,
   ⟨1987193,[2],[2]⟩,
   ⟨1987194,[3],[4]⟩,
   ⟨1987196,[1],[2]⟩,
   ⟨1987197,[2],[4]⟩,
   ⟨1987198,[3],[4]⟩,
   ⟨1987222,[0],[4]⟩,
   ⟨1987224,[2],[2]⟩,
   ⟨1987232,[1],[2]⟩,
   ⟨1987233,[2],[4]⟩,
   ⟨1987234,[3],[4]⟩,
   ⟨1987252,[1],[2]⟩,
   ⟨1987253,[2],[2]⟩,
   ⟨1987254,[3],[4]⟩,
   ⟨1987276,[1],[2]⟩,
   ⟨1987277,[2],[2]⟩,
   ⟨1987278,[3],[4]⟩,
   ⟨1987290,[0],[4]⟩,
   ⟨1987292,[2],[2]⟩,
   ⟨1987293,[3],[4]⟩,
   ⟨1987294,[0],[4]⟩,
   ⟨1987296,[2],[2]⟩,
   ⟨1987297,[3, 7],[6, 7]⟩,
   ⟨1987298,[4, 8],[7, 8]⟩,
   ⟨1987302,[0],[4]⟩,
   ⟨1987304,[2],[2]⟩,
   ⟨1987305,[3],[4]⟩,
   ⟨1987306,[4],[4]⟩,
   ⟨1987342,[0],[4]⟩,
   ⟨1987344,[2],[2]⟩,
   ⟨1987352,[1],[2]⟩,
   ⟨1987353,[2],[4]⟩,
   ⟨1987354,[3],[4]⟩,
   ⟨1987360,[1],[2]⟩,
   ⟨1987361,[2],[2]⟩,
   ⟨1987362,[3],[4]⟩,
   ⟨1987410,[0],[4]⟩,
   ⟨1987412,[2],[2]⟩,
   ⟨1987413,[3],[4]⟩,
   ⟨1987414,[4],[4]⟩,
   ⟨1987422,[0],[4]⟩,
   ⟨1987424,[2],[2]⟩,
   ⟨1987425,[3],[4]⟩,
   ⟨1987426,[4],[4]⟩,
   ⟨1987436,[1],[2]⟩,
   ⟨1987437,[2],[4]⟩,
   ⟨1987438,[3],[4]⟩,
   ⟨1987450,[0],[4]⟩,
   ⟨1987452,[2],[2]⟩,
   ⟨1987462,[0],[4]⟩,
   ⟨1987464,[2],[2]⟩,
   ⟨1987480,[1],[2]⟩,
   ⟨1987481,[2],[2]⟩,
   ⟨1987482,[3],[4]⟩,
   ⟨1987494,[0],[4]⟩,
   ⟨1987496,[2],[2]⟩,
   ⟨1987497,[3],[4]⟩,
   ⟨1987498,[4],[4]⟩,
   ⟨1987508,[1],[2]⟩,
   ⟨1987509,[2],[4]⟩,
   ⟨1987510,[3],[4]⟩,
   ⟨1987516,[1],[2]⟩]),
 ([1987515, 1987534, 1987606, 1987611, 1987615, 1987626, 1987659, 1987662, 1987735, 1987747, 1987795, 1987806, 1987807, 1987854, 1987870, 1987887, 1987926, 1987959, 1987974, 1988011, 1988146, 1988167, 1988194, 1988202, 1988215, 1988227, 1988254],[⟨1987517,[2],[2]⟩,
   ⟨1987518,[3],[4]⟩,
   ⟨1987534,[0],[4]⟩,
   ⟨1987536,[2],[2]⟩,
   ⟨1987606,[0],[4]⟩,
   ⟨1987608,[2],[2]⟩,
   ⟨1987612,[1],[2]⟩,
   ⟨1987613,[2],[2]⟩,
   ⟨1987614,[3],[4]⟩,
   ⟨1987616,[1],[2]⟩,
   ⟨1987617,[2],[4]⟩,
   ⟨1987618,[3],[4]⟩,
   ⟨1987626,[0],[4]⟩,
   ⟨1987628,[2],[2]⟩,
   ⟨1987629,[3],[4]⟩,
   ⟨1987630,[4],[4]⟩,
   ⟨1987660,[1],[2]⟩,
   ⟨1987661,[2],[2]⟩,
   ⟨1987662,[0],[4]⟩,
   ⟨1987664,[2],[2]⟩,
   ⟨1987665,[3],[4]⟩,
   ⟨1987666,[4],[4]⟩,
   ⟨1987736,[1],[2]⟩,
   ⟨1987737,[2],[4]⟩,
   ⟨1987738,[3],[4]⟩,
   ⟨1987748,[1],[2]⟩,
   ⟨1987749,[2],[4]⟩,
   ⟨1987750,[3],[4]⟩,
   ⟨1987796,[1],[2]⟩,
   ⟨1987797,[2],[4]⟩,
   ⟨1987798,[3],[4]⟩,
   ⟨1987806,[0],[4]⟩,
   ⟨1987808,[1],[2]⟩,
   ⟨1987809,[2],[4]⟩,
   ⟨1987810,[3],[4]⟩,
   ⟨1987812,[5, 6],[6, 7]⟩,
   ⟨1987813,[6, 7],[6, 7]⟩,
   ⟨1987814,[7, 8],[7, 8]⟩,
   ⟨1987854,[0],[4]⟩,
   ⟨1987856,[2],[2]⟩,
   ⟨1987857,[3],[4]⟩,
   ⟨1987858,[4],[4]⟩,
   ⟨1987870,[0],[4]⟩,
   ⟨1987872,[2],[2]⟩,
   ⟨1987888,[1],[2]⟩,
   ⟨1987889,[2],[2]⟩,
   ⟨1987890,[3],[4]⟩,
   ⟨1987926,[0],[4]⟩,
   ⟨1987928,[2],[2]⟩,
   ⟨1987929,[3],[4]⟩,
   ⟨1987930,[4],[4]⟩,
   ⟨1987960,[1],[2]⟩,
   ⟨1987961,[2],[2]⟩,
   ⟨1987962,[3],[4]⟩,
   ⟨1987974,[0],[4]⟩,
   ⟨1987976,[2],[2]⟩,
   ⟨1987977,[3],[4]⟩,
   ⟨1987978,[4],[4]⟩,
   ⟨1988012,[1],[2]⟩,
   ⟨1988013,[2],[4]⟩,
   ⟨1988014,[3],[4]⟩,
   ⟨1988146,[0],[4]⟩,
   ⟨1988148,[2],[2]⟩,
   ⟨1988168,[1],[2]⟩,
   ⟨1988169,[2],[4]⟩,
   ⟨1988170,[3],[4]⟩,
   ⟨1988194,[0],[4]⟩,
   ⟨1988196,[2],[2]⟩,
   ⟨1988202,[0],[4]⟩,
   ⟨1988204,[2],[2]⟩,
   ⟨1988205,[3],[4]⟩,
   ⟨1988206,[4],[4]⟩,
   ⟨1988216,[1],[2]⟩,
   ⟨1988217,[2],[4]⟩,
   ⟨1988218,[3],[4]⟩,
   ⟨1988228,[1],[2]⟩,
   ⟨1988229,[2],[4]⟩,
   ⟨1988230,[3],[4]⟩,
   ⟨1988254,[0],[4]⟩,
   ⟨1988256,[2],[2]⟩]),
 ([1988262, 1988274, 1988290, 1988314, 1988319, 1988331, 1988346, 1988355, 1988371, 1988379, 1988386, 1988391, 1988415, 1988427, 1988431, 1988442, 1988470, 1988526, 1988542, 1988554, 1988559, 1988562, 1988590, 1988599, 1988607, 1988626, 1988635, 1988662],[⟨1988262,[0],[4]⟩,
   ⟨1988264,[2],[2]⟩,
   ⟨1988265,[3],[4]⟩,
   ⟨1988266,[4],[4]⟩,
   ⟨1988274,[0],[4]⟩,
   ⟨1988276,[2],[2]⟩,
   ⟨1988277,[3],[4]⟩,
   ⟨1988278,[4],[4]⟩,
   ⟨1988290,[0],[4]⟩,
   ⟨1988292,[2],[2]⟩,
   ⟨1988314,[0],[4]⟩,
   ⟨1988316,[2],[2]⟩,
   ⟨1988320,[1],[2]⟩,
   ⟨1988321,[2],[2]⟩,
   ⟨1988322,[3],[4]⟩,
   ⟨1988332,[1],[2]⟩,
   ⟨1988333,[2],[2]⟩,
   ⟨1988334,[3],[4]⟩,
   ⟨1988346,[0],[4]⟩,
   ⟨1988348,[2],[2]⟩,
   ⟨1988349,[3],[4]⟩,
   ⟨1988350,[4],[4]⟩,
   ⟨1988356,[1],[2]⟩,
   ⟨1988357,[2],[2]⟩,
   ⟨1988358,[3],[4]⟩,
   ⟨1988372,[1],[2]⟩,
   ⟨1988373,[2],[4]⟩,
   ⟨1988374,[3],[4]⟩,
   ⟨1988380,[1],[2]⟩,
   ⟨1988381,[2],[2]⟩,
   ⟨1988382,[3],[4]⟩,
   ⟨1988386,[0],[4]⟩,
   ⟨1988388,[2],[2]⟩,
   ⟨1988392,[1],[2]⟩,
   ⟨1988393,[2],[2]⟩,
   ⟨1988394,[3],[4]⟩,
   ⟨1988416,[1],[2]⟩,
   ⟨1988417,[2],[2]⟩,
   ⟨1988418,[3],[4]⟩,
   ⟨1988428,[1],[2]⟩,
   ⟨1988429,[2],[2]⟩,
   ⟨1988430,[3],[4]⟩,
   ⟨1988432,[1],[2]⟩,
   ⟨1988433,[2],[4]⟩,
   ⟨1988434,[3],[4]⟩,
   ⟨1988442,[0],[4]⟩,
   ⟨1988444,[2],[2]⟩,
   ⟨1988445,[3],[4]⟩,
   ⟨1988446,[4],[4]⟩,
   ⟨1988470,[0],[4]⟩,
   ⟨1988472,[2],[2]⟩,
   ⟨1988526,[0],[4]⟩,
   ⟨1988528,[2],[2]⟩,
   ⟨1988529,[3],[4]⟩,
   ⟨1988530,[4],[4]⟩,
   ⟨1988542,[0],[4]⟩,
   ⟨1988544,[2],[2]⟩,
   ⟨1988554,[0],[4]⟩,
   ⟨1988556,[2],[2]⟩,
   ⟨1988560,[1],[2]⟩,
   ⟨1988561,[2],[2]⟩,
   ⟨1988562,[0],[4]⟩,
   ⟨1988564,[2],[2]⟩,
   ⟨1988565,[3],[4]⟩,
   ⟨1988566,[4],[4]⟩,
   ⟨1988590,[0],[4]⟩,
   ⟨1988592,[2],[2]⟩,
   ⟨1988600,[1],[2]⟩,
   ⟨1988601,[2],[4]⟩,
   ⟨1988602,[3],[4]⟩,
   ⟨1988608,[1],[2]⟩,
   ⟨1988609,[2],[2]⟩,
   ⟨1988610,[3],[4]⟩,
   ⟨1988626,[0],[4]⟩,
   ⟨1988628,[2],[2]⟩,
   ⟨1988636,[1],[2]⟩,
   ⟨1988637,[2],[4]⟩,
   ⟨1988638,[3],[4]⟩,
   ⟨1988662,[0],[4]⟩,
   ⟨1988664,[2],[2]⟩]),
 ([1988670, 1988671, 1988691, 1988746, 1988766, 1988770, 1988775, 1988806, 1988814, 1988835, 1988839, 1988847, 1988895, 1988914, 1988935, 1988946, 1988959, 1988970, 1989030, 1989054, 1989055, 1989075, 1989090, 1989094, 1989166, 1989175],[⟨1988670,[0],[4]⟩,
   ⟨1988672,[1],[2]⟩,
   ⟨1988673,[2],[4]⟩,
   ⟨1988674,[3],[4]⟩,
   ⟨1988676,[5, 6],[6, 7]⟩,
   ⟨1988677,[6, 7],[6, 7]⟩,
   ⟨1988678,[7, 8],[7, 8]⟩,
   ⟨1988692,[1],[2]⟩,
   ⟨1988693,[2],[2]⟩,
   ⟨1988694,[3],[4]⟩,
   ⟨1988746,[0],[4]⟩,
   ⟨1988748,[2],[2]⟩,
   ⟨1988766,[0],[4]⟩,
   ⟨1988768,[2],[2]⟩,
   ⟨1988769,[3],[4]⟩,
   ⟨1988770,[0],[4]⟩,
   ⟨1988772,[2],[2]⟩,
   ⟨1988773,[3, 7],[6, 7]⟩,
   ⟨1988774,[4, 8],[7, 8]⟩,
   ⟨1988776,[1],[2]⟩,
   ⟨1988777,[2],[2]⟩,
   ⟨1988778,[3],[4]⟩,
   ⟨1988806,[0],[4]⟩,
   ⟨1988808,[2],[2]⟩,
   ⟨1988814,[0],[4]⟩,
   ⟨1988816,[2],[2]⟩,
   ⟨1988817,[3],[4]⟩,
   ⟨1988818,[4],[4]⟩,
   ⟨1988836,[1],[2]⟩,
   ⟨1988837,[2],[2]⟩,
   ⟨1988838,[3],[4]⟩,
   ⟨1988840,[1],[2]⟩,
   ⟨1988841,[2],[4]⟩,
   ⟨1988842,[3],[4]⟩,
   ⟨1988848,[1],[2]⟩,
   ⟨1988849,[2],[2]⟩,
   ⟨1988850,[3],[4]⟩,
   ⟨1988896,[1],[2]⟩,
   ⟨1988897,[2],[2]⟩,
   ⟨1988898,[3],[4]⟩,
   ⟨1988914,[0],[4]⟩,
   ⟨1988916,[2],[2]⟩,
   ⟨1988936,[1],[2]⟩,
   ⟨1988937,[2],[4]⟩,
   ⟨1988938,[3],[4]⟩,
   ⟨1988946,[0],[4]⟩,
   ⟨1988948,[2],[2]⟩,
   ⟨1988949,[3],[4]⟩,
   ⟨1988950,[4],[4]⟩,
   ⟨1988960,[1],[2]⟩,
   ⟨1988961,[2],[4]⟩,
   ⟨1988962,[3],[4]⟩,
   ⟨1988970,[0],[4]⟩,
   ⟨1988972,[2],[2]⟩,
   ⟨1988973,[3],[4]⟩,
   ⟨1988974,[4],[4]⟩,
   ⟨1989030,[0],[4]⟩,
   ⟨1989032,[2],[2]⟩,
   ⟨1989033,[3],[4]⟩,
   ⟨1989034,[4],[4]⟩,
   ⟨1989054,[0],[4]⟩,
   ⟨1989056,[1],[2]⟩,
   ⟨1989057,[2],[4]⟩,
   ⟨1989058,[3],[4]⟩,
   ⟨1989060,[5, 6],[6, 7]⟩,
   ⟨1989061,[6, 7],[6, 7]⟩,
   ⟨1989076,[1],[2]⟩,
   ⟨1989077,[2],[2]⟩,
   ⟨1989078,[3],[4]⟩,
   ⟨1989090,[0],[4]⟩,
   ⟨1989092,[2],[2]⟩,
   ⟨1989093,[3],[4]⟩,
   ⟨1989094,[0],[4]⟩,
   ⟨1989096,[2],[2]⟩,
   ⟨1989097,[3, 7],[6, 7]⟩,
   ⟨1989098,[4, 8],[7, 8]⟩,
   ⟨1989166,[0],[4]⟩,
   ⟨1989168,[2],[2]⟩,
   ⟨1989176,[1],[2]⟩,
   ⟨1989177,[2],[4]⟩]),
 ([1989175, 1989186, 1989207, 1989246, 1989259, 1989262, 1989294, 1989339, 1989354, 1989370, 1989375, 1989411, 1989495, 1989502, 1989534, 1989574, 1989579, 1989582, 1989619, 1989627, 1989630, 1989631, 1989654, 1989666, 1989679, 1989702],[⟨1989178,[3],[4]⟩,
   ⟨1989186,[0],[4]⟩,
   ⟨1989188,[2],[2]⟩,
   ⟨1989189,[3],[4]⟩,
   ⟨1989190,[4],[4]⟩,
   ⟨1989208,[1],[2]⟩,
   ⟨1989209,[2],[2]⟩,
   ⟨1989210,[3],[4]⟩,
   ⟨1989246,[0],[4]⟩,
   ⟨1989248,[2],[2]⟩,
   ⟨1989249,[3],[4]⟩,
   ⟨1989250,[4],[4]⟩,
   ⟨1989260,[1],[2]⟩,
   ⟨1989261,[2],[4]⟩,
   ⟨1989262,[0],[4]⟩,
   ⟨1989264,[2],[2]⟩,
   ⟨1989265,[3, 6],[6, 7]⟩,
   ⟨1989294,[0],[4]⟩,
   ⟨1989296,[2],[2]⟩,
   ⟨1989297,[3],[4]⟩,
   ⟨1989298,[4],[4]⟩,
   ⟨1989340,[1],[2]⟩,
   ⟨1989341,[2],[2]⟩,
   ⟨1989342,[3],[4]⟩,
   ⟨1989354,[0],[4]⟩,
   ⟨1989356,[2],[2]⟩,
   ⟨1989357,[3],[4]⟩,
   ⟨1989358,[4],[4]⟩,
   ⟨1989370,[0],[4]⟩,
   ⟨1989372,[2],[2]⟩,
   ⟨1989376,[1],[2]⟩,
   ⟨1989377,[2],[2]⟩,
   ⟨1989378,[3],[4]⟩,
   ⟨1989412,[1],[2]⟩,
   ⟨1989413,[2],[2]⟩,
   ⟨1989414,[3],[4]⟩,
   ⟨1989496,[1],[2]⟩,
   ⟨1989497,[2],[2]⟩,
   ⟨1989498,[3],[4]⟩,
   ⟨1989502,[0],[4]⟩,
   ⟨1989504,[2],[2]⟩,
   ⟨1989534,[0],[4]⟩,
   ⟨1989536,[2],[2]⟩,
   ⟨1989537,[3],[4]⟩,
   ⟨1989538,[4],[4]⟩,
   ⟨1989574,[0],[4]⟩,
   ⟨1989576,[2],[2]⟩,
   ⟨1989580,[1],[2]⟩,
   ⟨1989581,[2],[2]⟩,
   ⟨1989582,[0],[4]⟩,
   ⟨1989584,[2],[2]⟩,
   ⟨1989585,[3],[4]⟩,
   ⟨1989586,[4],[4]⟩,
   ⟨1989620,[1],[2]⟩,
   ⟨1989621,[2],[4]⟩,
   ⟨1989622,[3],[4]⟩,
   ⟨1989628,[1],[2]⟩,
   ⟨1989629,[2],[2]⟩,
   ⟨1989630,[0],[4]⟩,
   ⟨1989632,[1],[2]⟩,
   ⟨1989633,[2],[4]⟩,
   ⟨1989634,[3],[4]⟩,
   ⟨1989636,[5, 6],[6, 7]⟩,
   ⟨1989637,[6, 7],[6, 7]⟩,
   ⟨1989638,[7, 8],[7, 8]⟩,
   ⟨1989654,[0],[4]⟩,
   ⟨1989656,[2],[2]⟩,
   ⟨1989657,[3],[4]⟩,
   ⟨1989658,[4],[4]⟩,
   ⟨1989666,[0],[4]⟩,
   ⟨1989668,[2],[2]⟩,
   ⟨1989669,[3],[4]⟩,
   ⟨1989670,[4],[4]⟩,
   ⟨1989680,[1],[2]⟩,
   ⟨1989681,[2],[4]⟩,
   ⟨1989682,[3],[4]⟩,
   ⟨1989702,[0],[4]⟩,
   ⟨1989704,[2],[2]⟩,
   ⟨1989705,[3],[4]⟩,
   ⟨1989706,[4],[4]⟩]),
 ([1989735, 1989790, 1989807, 1989870, 1989922, 1989934, 1989942, 1989946, 1989979, 1990006, 1990051, 1990099, 1990102, 1990122, 1990135, 1990146, 1990155, 1990170, 1990191, 1990255, 1990327, 1990350, 1990351, 1990371, 1990374, 1990386, 1990407],[⟨1989736,[1],[2]⟩,
   ⟨1989737,[2],[2]⟩,
   ⟨1989738,[3],[4]⟩,
   ⟨1989790,[0],[4]⟩,
   ⟨1989792,[2],[2]⟩,
   ⟨1989808,[1],[2]⟩,
   ⟨1989809,[2],[2]⟩,
   ⟨1989810,[3],[4]⟩,
   ⟨1989870,[0],[4]⟩,
   ⟨1989872,[2],[2]⟩,
   ⟨1989873,[3],[4]⟩,
   ⟨1989874,[4],[4]⟩,
   ⟨1989922,[0],[4]⟩,
   ⟨1989924,[2],[2]⟩,
   ⟨1989934,[0],[4]⟩,
   ⟨1989936,[2],[2]⟩,
   ⟨1989942,[0],[4]⟩,
   ⟨1989944,[2],[2]⟩,
   ⟨1989945,[3],[4]⟩,
   ⟨1989946,[0],[4]⟩,
   ⟨1989948,[2],[2]⟩,
   ⟨1989949,[3, 7],[6, 7]⟩,
   ⟨1989980,[1],[2]⟩,
   ⟨1989981,[2],[4]⟩,
   ⟨1989982,[3],[4]⟩,
   ⟨1990006,[0],[4]⟩,
   ⟨1990008,[2],[2]⟩,
   ⟨1990052,[1],[2]⟩,
   ⟨1990053,[2],[4]⟩,
   ⟨1990054,[3],[4]⟩,
   ⟨1990100,[1],[2]⟩,
   ⟨1990101,[2],[4]⟩,
   ⟨1990102,[0],[4]⟩,
   ⟨1990104,[2],[2]⟩,
   ⟨1990105,[3, 6],[6, 7]⟩,
   ⟨1990122,[0],[4]⟩,
   ⟨1990124,[2],[2]⟩,
   ⟨1990125,[3],[4]⟩,
   ⟨1990126,[4],[4]⟩,
   ⟨1990136,[1],[2]⟩,
   ⟨1990137,[2],[4]⟩,
   ⟨1990138,[3],[4]⟩,
   ⟨1990146,[0],[4]⟩,
   ⟨1990148,[2],[2]⟩,
   ⟨1990149,[3],[4]⟩,
   ⟨1990150,[4],[4]⟩,
   ⟨1990156,[1],[2]⟩,
   ⟨1990157,[2],[2]⟩,
   ⟨1990158,[3],[4]⟩,
   ⟨1990170,[0],[4]⟩,
   ⟨1990172,[2],[2]⟩,
   ⟨1990173,[3],[4]⟩,
   ⟨1990174,[4],[4]⟩,
   ⟨1990192,[1],[2]⟩,
   ⟨1990193,[2],[2]⟩,
   ⟨1990194,[3],[4]⟩,
   ⟨1990256,[1],[2]⟩,
   ⟨1990257,[2],[4]⟩,
   ⟨1990258,[3],[4]⟩,
   ⟨1990328,[1],[2]⟩,
   ⟨1990329,[2],[4]⟩,
   ⟨1990330,[3],[4]⟩,
   ⟨1990350,[0],[4]⟩,
   ⟨1990352,[1],[2]⟩,
   ⟨1990353,[2],[4]⟩,
   ⟨1990354,[3],[4]⟩,
   ⟨1990356,[5, 6],[6, 7]⟩,
   ⟨1990357,[6, 7],[6, 7]⟩,
   ⟨1990358,[7, 8],[7, 8]⟩,
   ⟨1990372,[1],[2]⟩,
   ⟨1990373,[2],[2]⟩,
   ⟨1990374,[0],[4]⟩,
   ⟨1990376,[2],[2]⟩,
   ⟨1990377,[3],[4]⟩,
   ⟨1990378,[4],[4]⟩,
   ⟨1990386,[0],[4]⟩,
   ⟨1990388,[2],[2]⟩,
   ⟨1990389,[3],[4]⟩,
   ⟨1990390,[4],[4]⟩,
   ⟨1990408,[1],[2]⟩]),
 ([1990407, 1990447, 1990467, 1990482, 1990515, 1990522, 1990567, 1990579, 1990602, 1990650, 1990662, 1990666, 1990671, 1990702, 1990767, 1990779, 1990786, 1990794, 1990806, 1990854, 1990875, 1990879, 1990906, 1990939, 1990942, 1991014, 1991034],[⟨1990409,[2],[2]⟩,
   ⟨1990410,[3],[4]⟩,
   ⟨1990448,[1],[2]⟩,
   ⟨1990449,[2],[4]⟩,
   ⟨1990450,[3],[4]⟩,
   ⟨1990468,[1],[2]⟩,
   ⟨1990469,[2],[2]⟩,
   ⟨1990470,[3],[4]⟩,
   ⟨1990482,[0],[4]⟩,
   ⟨1990484,[2],[2]⟩,
   ⟨1990485,[3],[4]⟩,
   ⟨1990486,[4],[4]⟩,
   ⟨1990516,[1],[2]⟩,
   ⟨1990517,[2],[2]⟩,
   ⟨1990518,[3],[4]⟩,
   ⟨1990522,[0],[4]⟩,
   ⟨1990524,[2],[2]⟩,
   ⟨1990568,[1],[2]⟩,
   ⟨1990569,[2],[4]⟩,
   ⟨1990570,[3],[4]⟩,
   ⟨1990580,[1],[2]⟩,
   ⟨1990581,[2],[4]⟩,
   ⟨1990582,[3],[4]⟩,
   ⟨1990602,[0],[4]⟩,
   ⟨1990604,[2],[2]⟩,
   ⟨1990605,[3],[4]⟩,
   ⟨1990606,[4],[4]⟩,
   ⟨1990650,[0],[4]⟩,
   ⟨1990652,[2],[2]⟩,
   ⟨1990653,[3],[4]⟩,
   ⟨1990654,[4],[4]⟩,
   ⟨1990662,[0],[4]⟩,
   ⟨1990664,[2],[2]⟩,
   ⟨1990665,[3],[4]⟩,
   ⟨1990666,[0],[4]⟩,
   ⟨1990668,[2],[2]⟩,
   ⟨1990669,[3, 7],[6, 7]⟩,
   ⟨1990672,[1],[2]⟩,
   ⟨1990673,[2],[2]⟩,
   ⟨1990674,[3],[4]⟩,
   ⟨1990702,[0],[4]⟩,
   ⟨1990704,[2],[2]⟩,
   ⟨1990768,[1],[2]⟩,
   ⟨1990769,[2],[2]⟩,
   ⟨1990770,[3],[4]⟩,
   ⟨1990780,[1],[2]⟩,
   ⟨1990781,[2],[2]⟩,
   ⟨1990782,[3],[4]⟩,
   ⟨1990786,[0],[4]⟩,
   ⟨1990788,[2],[2]⟩,
   ⟨1990794,[0],[4]⟩,
   ⟨1990796,[2],[2]⟩,
   ⟨1990797,[3],[4]⟩,
   ⟨1990798,[4],[4]⟩,
   ⟨1990806,[0],[4]⟩,
   ⟨1990808,[2],[2]⟩,
   ⟨1990809,[3],[4]⟩,
   ⟨1990810,[4],[4]⟩,
   ⟨1990854,[0],[4]⟩,
   ⟨1990856,[2],[2]⟩,
   ⟨1990857,[3],[4]⟩,
   ⟨1990858,[4],[4]⟩,
   ⟨1990876,[1],[2]⟩,
   ⟨1990877,[2],[2]⟩,
   ⟨1990878,[3],[4]⟩,
   ⟨1990880,[1],[2]⟩,
   ⟨1990881,[2],[4]⟩,
   ⟨1990882,[3],[4]⟩,
   ⟨1990906,[0],[4]⟩,
   ⟨1990908,[2],[2]⟩,
   ⟨1990940,[1],[2]⟩,
   ⟨1990941,[2],[4]⟩,
   ⟨1990942,[0],[4]⟩,
   ⟨1990944,[2],[2]⟩,
   ⟨1990945,[3, 6],[6, 7]⟩,
   ⟨1991014,[0],[4]⟩,
   ⟨1991016,[2],[2]⟩,
   ⟨1991034,[0],[4]⟩,
   ⟨1991036,[2],[2]⟩,
   ⟨1991037,[3],[4]⟩]),
 ([1991034, 1991050, 1991067, 1991070, 1991074, 1991107, 1991214, 1991215, 1991235, 1991274, 1991286, 1991295, 1991302, 1991322, 1991331, 1991346, 1991355, 1991362, 1991367, 1991371, 1991374, 1991406, 1991419, 1991442, 1991466, 1991467],[⟨1991038,[4],[4]⟩,
   ⟨1991050,[0],[4]⟩,
   ⟨1991052,[2],[2]⟩,
   ⟨1991068,[1],[2]⟩,
   ⟨1991069,[2],[2]⟩,
   ⟨1991070,[0],[4]⟩,
   ⟨1991072,[2],[2]⟩,
   ⟨1991073,[3],[4]⟩,
   ⟨1991074,[0],[4]⟩,
   ⟨1991076,[2],[2]⟩,
   ⟨1991077,[3, 7],[6, 7]⟩,
   ⟨1991078,[4, 8],[7, 8]⟩,
   ⟨1991108,[1],[2]⟩,
   ⟨1991109,[2],[4]⟩,
   ⟨1991110,[3],[4]⟩,
   ⟨1991214,[0],[4]⟩,
   ⟨1991216,[1],[2]⟩,
   ⟨1991217,[2],[4]⟩,
   ⟨1991218,[3],[4]⟩,
   ⟨1991220,[5, 6],[6, 7]⟩,
   ⟨1991221,[6, 7],[6, 7]⟩,
   ⟨1991236,[1],[2]⟩,
   ⟨1991237,[2],[2]⟩,
   ⟨1991238,[3],[4]⟩,
   ⟨1991274,[0],[4]⟩,
   ⟨1991276,[2],[2]⟩,
   ⟨1991277,[3],[4]⟩,
   ⟨1991278,[4],[4]⟩,
   ⟨1991286,[0],[4]⟩,
   ⟨1991288,[2],[2]⟩,
   ⟨1991289,[3],[4]⟩,
   ⟨1991290,[4],[4]⟩,
   ⟨1991296,[1],[2]⟩,
   ⟨1991297,[2],[2]⟩,
   ⟨1991298,[3],[4]⟩,
   ⟨1991302,[0],[4]⟩,
   ⟨1991304,[2],[2]⟩,
   ⟨1991322,[0],[4]⟩,
   ⟨1991324,[2],[2]⟩,
   ⟨1991325,[3],[4]⟩,
   ⟨1991326,[4],[4]⟩,
   ⟨1991332,[1],[2]⟩,
   ⟨1991333,[2],[2]⟩,
   ⟨1991334,[3],[4]⟩,
   ⟨1991346,[0],[4]⟩,
   ⟨1991348,[2],[2]⟩,
   ⟨1991349,[3],[4]⟩,
   ⟨1991350,[4],[4]⟩,
   ⟨1991356,[1],[2]⟩,
   ⟨1991357,[2],[2]⟩,
   ⟨1991358,[3],[4]⟩,
   ⟨1991362,[0],[4]⟩,
   ⟨1991364,[2],[2]⟩,
   ⟨1991368,[1],[2]⟩,
   ⟨1991369,[2],[2]⟩,
   ⟨1991370,[3],[4]⟩,
   ⟨1991372,[1],[2]⟩,
   ⟨1991373,[2],[4]⟩,
   ⟨1991374,[0],[4]⟩,
   ⟨1991376,[2],[2]⟩,
   ⟨1991377,[3, 6],[6, 7]⟩,
   ⟨1991378,[4, 7],[7, 8]⟩,
   ⟨1991406,[0],[4]⟩,
   ⟨1991408,[2],[2]⟩,
   ⟨1991409,[3],[4]⟩,
   ⟨1991410,[4],[4]⟩,
   ⟨1991420,[1],[2]⟩,
   ⟨1991421,[2],[4]⟩,
   ⟨1991422,[3],[4]⟩,
   ⟨1991442,[0],[4]⟩,
   ⟨1991444,[2],[2]⟩,
   ⟨1991445,[3],[4]⟩,
   ⟨1991446,[4],[4]⟩,
   ⟨1991466,[0],[4]⟩,
   ⟨1991468,[1],[2]⟩,
   ⟨1991469,[2],[4]⟩,
   ⟨1991470,[3],[4]⟩,
   ⟨1991472,[5, 6],[6, 7]⟩,
   ⟨1991473,[6, 7],[6, 7]⟩,
   ⟨1991474,[7, 8],[7, 8]⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap0 : ∀ n ∈ (packed[0]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1985982, 1986010, 1986015, 1986027, 1986046, 1986066, 1986087, 1986094, 1986111, 1986135, 1986162, 1986199, 1986202, 1986234, 1986255, 1986270, 1986294, 1986295, 1986331, 1986342, 1986406, 1986414, 1986447, 1986487, 1986510, 1986522] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1972061259173
  · exact H2PilotPrimes.p1972116867047
  · exact H2PilotPrimes.p1972126797107
  · exact H2PilotPrimes.p1972150629353
  · exact H2PilotPrimes.p1972188364037
  · exact H2PilotPrimes.p1972228085147
  · exact H2PilotPrimes.p1972269792743
  · exact H2PilotPrimes.p1972283695373
  · exact H2PilotPrimes.p1972317459107
  · exact H2PilotPrimes.p1972365126047
  · exact H2PilotPrimes.p1972418752043
  · exact H2PilotPrimes.p1972492240703
  · exact H2PilotPrimes.p1972498199303
  · exact H2PilotPrimes.p1972561758263
  · exact H2PilotPrimes.p1972603469387
  · exact H2PilotPrimes.p1972633263317
  · exact H2PilotPrimes.p1972680934073
  · exact H2PilotPrimes.p1972682920367
  · exact H2PilotPrimes.p1972754427617
  · exact H2PilotPrimes.p1972776277313
  · exact H2PilotPrimes.p1972903405217
  · exact H2PilotPrimes.p1972919296493
  · exact H2PilotPrimes.p1972984848683
  · exact H2PilotPrimes.p1973064307343
  · exact H2PilotPrimes.p1973109996797
  · exact H2PilotPrimes.p1973133834983
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C0 : (packed[0]?.getD ([], [])).2.all (checkRecord (packed[0]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex0 : ∀ u ∈ (packed[0]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap0 C0 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap1 : ∀ n ∈ (packed[1]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1986531, 1986582, 1986607, 1986639, 1986675, 1986679, 1986702, 1986735, 1986739, 1986750, 1986754, 1986771, 1986810, 1986831, 1986882, 1986910, 1986942, 1986946, 1986951, 1986967, 1987015, 1987026, 1987039, 1987042, 1987075, 1987095] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1973151713717
  · exact H2PilotPrimes.p1973253028073
  · exact H2PilotPrimes.p1973302692923
  · exact H2PilotPrimes.p1973366264843
  · exact H2PilotPrimes.p1973437784477
  · exact H2PilotPrimes.p1973445731183
  · exact H2PilotPrimes.p1973491425053
  · exact H2PilotPrimes.p1973556986747
  · exact H2PilotPrimes.p1973564933693
  · exact H2PilotPrimes.p1973586787877
  · exact H2PilotPrimes.p1973594734883
  · exact H2PilotPrimes.p1973628509837
  · exact H2PilotPrimes.p1973705994647
  · exact H2PilotPrimes.p1973747717867
  · exact H2PilotPrimes.p1973849047523
  · exact H2PilotPrimes.p1973904680597
  · exact H2PilotPrimes.p1973968262213
  · exact H2PilotPrimes.p1973976209987
  · exact H2PilotPrimes.p1973986144727
  · exact H2PilotPrimes.p1974017936063
  · exact H2PilotPrimes.p1974113311607
  · exact H2PilotPrimes.p1974135168827
  · exact H2PilotPrimes.p1974161000243
  · exact H2PilotPrimes.p1974166961363
  · exact H2PilotPrimes.p1974232534277
  · exact H2PilotPrimes.p1974272275967
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C1 : (packed[1]?.getD ([], [])).2.all (checkRecord (packed[1]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex1 : ∀ u ∈ (packed[1]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap1 C1 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap2 : ∀ n ∈ (packed[2]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1987095, 1987099, 1987122, 1987146, 1987179, 1987186, 1987191, 1987195, 1987222, 1987231, 1987251, 1987275, 1987290, 1987294, 1987302, 1987342, 1987351, 1987359, 1987410, 1987422, 1987435, 1987450, 1987462, 1987479, 1987494, 1987507, 1987515] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1974272275967
  · exact H2PilotPrimes.p1974280224353
  · exact H2PilotPrimes.p1974325927883
  · exact H2PilotPrimes.p1974373619087
  · exact H2PilotPrimes.p1974439195433
  · exact H2PilotPrimes.p1974453105707
  · exact H2PilotPrimes.p1974463041647
  · exact H2PilotPrimes.p1974470990417
  · exact H2PilotPrimes.p1974524645033
  · exact H2PilotPrimes.p1974542530067
  · exact H2PilotPrimes.p1974582274877
  · exact H2PilotPrimes.p1974629969177
  · exact H2PilotPrimes.p1974659778407
  · exact H2PilotPrimes.p1974667727573
  · exact H2PilotPrimes.p1974683625953
  · exact H2PilotPrimes.p1974763118813
  · exact H2PilotPrimes.p1974781004927
  · exact H2PilotPrimes.p1974796903763
  · exact H2PilotPrimes.p1974898260347
  · exact H2PilotPrimes.p1974922109333
  · exact H2PilotPrimes.p1974947945897
  · exact H2PilotPrimes.p1974977757527
  · exact H2PilotPrimes.p1975001606993
  · exact H2PilotPrimes.p1975035393983
  · exact H2PilotPrimes.p1975065206273
  · exact H2PilotPrimes.p1975091043773
  · exact H2PilotPrimes.p1975106943857
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C2 : (packed[2]?.getD ([], [])).2.all (checkRecord (packed[2]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex2 : ∀ u ∈ (packed[2]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap2 C2 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap3 : ∀ n ∈ (packed[3]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1987515, 1987534, 1987606, 1987611, 1987615, 1987626, 1987659, 1987662, 1987735, 1987747, 1987795, 1987806, 1987807, 1987854, 1987870, 1987887, 1987926, 1987959, 1987974, 1988011, 1988146, 1988167, 1988194, 1988202, 1988215, 1988227, 1988254] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1975106943857
  · exact H2PilotPrimes.p1975144706813
  · exact H2PilotPrimes.p1975287811817
  · exact H2PilotPrimes.p1975297749857
  · exact H2PilotPrimes.p1975305700307
  · exact H2PilotPrimes.p1975327564127
  · exact H2PilotPrimes.p1975393156313
  · exact H2PilotPrimes.p1975399119293
  · exact H2PilotPrimes.p1975544221247
  · exact H2PilotPrimes.p1975568074133
  · exact H2PilotPrimes.p1975663487117
  · exact H2PilotPrimes.p1975685352917
  · exact H2PilotPrimes.p1975687340723
  · exact H2PilotPrimes.p1975780768733
  · exact H2PilotPrimes.p1975812574517
  · exact H2PilotPrimes.p1975846368443
  · exact H2PilotPrimes.p1975923896777
  · exact H2PilotPrimes.p1975989498863
  · exact H2PilotPrimes.p1976019318353
  · exact H2PilotPrimes.p1976092874057
  · exact H2PilotPrimes.p1976361264587
  · exact H2PilotPrimes.p1976403015863
  · exact H2PilotPrimes.p1976456696723
  · exact H2PilotPrimes.p1976472602303
  · exact H2PilotPrimes.p1976498449007
  · exact H2PilotPrimes.p1976522307653
  · exact H2PilotPrimes.p1976575990133
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C3 : (packed[3]?.getD ([], [])).2.all (checkRecord (packed[3]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex3 : ∀ u ∈ (packed[3]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap3 C3 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap4 : ∀ n ∈ (packed[4]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1988262, 1988274, 1988290, 1988314, 1988319, 1988331, 1988346, 1988355, 1988371, 1988379, 1988386, 1988391, 1988415, 1988427, 1988431, 1988442, 1988470, 1988526, 1988542, 1988554, 1988559, 1988562, 1988590, 1988599, 1988607, 1988626, 1988635, 1988662] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1976591896193
  · exact H2PilotPrimes.p1976615755403
  · exact H2PilotPrimes.p1976647567907
  · exact H2PilotPrimes.p1976695287143
  · exact H2PilotPrimes.p1976705228723
  · exact H2PilotPrimes.p1976729088617
  · exact H2PilotPrimes.p1976758913687
  · exact H2PilotPrimes.p1976776808837
  · exact H2PilotPrimes.p1976808622637
  · exact H2PilotPrimes.p1976824529633
  · exact H2PilotPrimes.p1976838448307
  · exact H2PilotPrimes.p1976848390247
  · exact H2PilotPrimes.p1976896111907
  · exact H2PilotPrimes.p1976919972953
  · exact H2PilotPrimes.p1976927926667
  · exact H2PilotPrimes.p1976949799463
  · exact H2PilotPrimes.p1977005476217
  · exact H2PilotPrimes.p1977116832077
  · exact H2PilotPrimes.p1977148648613
  · exact H2PilotPrimes.p1977172511183
  · exact H2PilotPrimes.p1977182453963
  · exact H2PilotPrimes.p1977188419643
  · exact H2PilotPrimes.p1977244099757
  · exact H2PilotPrimes.p1977261997103
  · exact H2PilotPrimes.p1977277905923
  · exact H2PilotPrimes.p1977315689627
  · exact H2PilotPrimes.p1977333587297
  · exact H2PilotPrimes.p1977387280793
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C4 : (packed[4]?.getD ([], [])).2.all (checkRecord (packed[4]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex4 : ∀ u ∈ (packed[4]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap4 C4 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap5 : ∀ n ∈ (packed[5]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1988670, 1988671, 1988691, 1988746, 1988766, 1988770, 1988775, 1988806, 1988814, 1988835, 1988839, 1988847, 1988895, 1988914, 1988935, 1988946, 1988959, 1988970, 1989030, 1989054, 1989055, 1989075, 1989090, 1989094, 1989166, 1989175] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1977403190117
  · exact H2PilotPrimes.p1977405178787
  · exact H2PilotPrimes.p1977444952397
  · exact H2PilotPrimes.p1977554331887
  · exact H2PilotPrimes.p1977594106997
  · exact H2PilotPrimes.p1977602062067
  · exact H2PilotPrimes.p1977612005927
  · exact H2PilotPrimes.p1977673658417
  · exact H2PilotPrimes.p1977689568893
  · exact H2PilotPrimes.p1977731334197
  · exact H2PilotPrimes.p1977739289543
  · exact H2PilotPrimes.p1977755200283
  · exact H2PilotPrimes.p1977850666067
  · exact H2PilotPrimes.p1977888455243
  · exact H2PilotPrimes.p1977930222647
  · exact H2PilotPrimes.p1977952100987
  · exact H2PilotPrimes.p1977977957363
  · exact H2PilotPrimes.p1977999835967
  · exact H2PilotPrimes.p1978119175937
  · exact H2PilotPrimes.p1978166912933
  · exact H2PilotPrimes.p1978168901987
  · exact H2PilotPrimes.p1978208683277
  · exact H2PilotPrimes.p1978238519507
  · exact H2PilotPrimes.p1978246475873
  · exact H2PilotPrimes.p1978389693197
  · exact H2PilotPrimes.p1978407595727
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C5 : (packed[5]?.getD ([], [])).2.all (checkRecord (packed[5]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex5 : ∀ u ∈ (packed[5]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap5 C5 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap6 : ∀ n ∈ (packed[6]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1989175, 1989186, 1989207, 1989246, 1989259, 1989262, 1989294, 1989339, 1989354, 1989370, 1989375, 1989411, 1989495, 1989502, 1989534, 1989574, 1989579, 1989582, 1989619, 1989627, 1989630, 1989631, 1989654, 1989666, 1989679, 1989702] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1978407595727
  · exact H2PilotPrimes.p1978429476707
  · exact H2PilotPrimes.p1978471249823
  · exact H2PilotPrimes.p1978548829637
  · exact H2PilotPrimes.p1978574689913
  · exact H2PilotPrimes.p1978580657693
  · exact H2PilotPrimes.p1978644314573
  · exact H2PilotPrimes.p1978733833793
  · exact H2PilotPrimes.p1978763673983
  · exact H2PilotPrimes.p1978795503767
  · exact H2PilotPrimes.p1978805450627
  · exact H2PilotPrimes.p1978877068757
  · exact H2PilotPrimes.p1979044182767
  · exact H2PilotPrimes.p1979058109253
  · exact H2PilotPrimes.p1979121773813
  · exact H2PilotPrimes.p1979201355953
  · exact H2PilotPrimes.p1979211303833
  · exact H2PilotPrimes.p1979217272573
  · exact H2PilotPrimes.p1979290887773
  · exact H2PilotPrimes.p1979306804753
  · exact H2PilotPrimes.p1979312773637
  · exact H2PilotPrimes.p1979314763267
  · exact H2PilotPrimes.p1979360525033
  · exact H2PilotPrimes.p1979384400947
  · exact H2PilotPrimes.p1979410266683
  · exact H2PilotPrimes.p1979456029553
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C6 : (packed[6]?.getD ([], [])).2.all (checkRecord (packed[6]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex6 : ∀ u ∈ (packed[6]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap6 C6 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap7 : ∀ n ∈ (packed[7]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1989735, 1989790, 1989807, 1989870, 1989922, 1989934, 1989942, 1989946, 1989979, 1990006, 1990051, 1990099, 1990102, 1990122, 1990135, 1990146, 1990155, 1990170, 1990191, 1990255, 1990327, 1990350, 1990351, 1990371, 1990374, 1990386, 1990407] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1979521690247
  · exact H2PilotPrimes.p1979631127157
  · exact H2PilotPrimes.p1979664953723
  · exact H2PilotPrimes.p1979790313517
  · exact H2PilotPrimes.p1979893788083
  · exact H2PilotPrimes.p1979917667213
  · exact H2PilotPrimes.p1979933586713
  · exact H2PilotPrimes.p1979941546487
  · exact H2PilotPrimes.p1980007215233
  · exact H2PilotPrimes.p1980060945017
  · exact H2PilotPrimes.p1980150496277
  · exact H2PilotPrimes.p1980246019853
  · exact H2PilotPrimes.p1980251990153
  · exact H2PilotPrimes.p1980291792383
  · exact H2PilotPrimes.p1980317664047
  · exact H2PilotPrimes.p1980339555587
  · exact H2PilotPrimes.p1980357466937
  · exact H2PilotPrimes.p1980387319367
  · exact H2PilotPrimes.p1980429113147
  · exact H2PilotPrimes.p1980556487387
  · exact H2PilotPrimes.p1980699788303
  · exact H2PilotPrimes.p1980745566077
  · exact H2PilotPrimes.p1980747556427
  · exact H2PilotPrimes.p1980787363637
  · exact H2PilotPrimes.p1980793334753
  · exact H2PilotPrimes.p1980817219307
  · exact H2PilotPrimes.p1980859017623
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C7 : (packed[7]?.getD ([], [])).2.all (checkRecord (packed[7]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex7 : ∀ u ∈ (packed[7]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap7 C7 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap8 : ∀ n ∈ (packed[8]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1990407, 1990447, 1990467, 1990482, 1990515, 1990522, 1990567, 1990579, 1990602, 1990650, 1990662, 1990666, 1990671, 1990702, 1990767, 1990779, 1990786, 1990794, 1990806, 1990854, 1990875, 1990879, 1990906, 1990939, 1990942, 1991014, 1991034] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1980859017623
  · exact H2PilotPrimes.p1980938634683
  · exact H2PilotPrimes.p1980978443813
  · exact H2PilotPrimes.p1981008300923
  · exact H2PilotPrimes.p1981073987357
  · exact H2PilotPrimes.p1981087920983
  · exact H2PilotPrimes.p1981177495463
  · exact H2PilotPrimes.p1981201382333
  · exact H2PilotPrimes.p1981247165903
  · exact H2PilotPrimes.p1981342715927
  · exact H2PilotPrimes.p1981366603793
  · exact H2PilotPrimes.p1981374566447
  · exact H2PilotPrimes.p1981384519787
  · exact H2PilotPrimes.p1981446231053
  · exact H2PilotPrimes.p1981575628763
  · exact H2PilotPrimes.p1981599518033
  · exact H2PilotPrimes.p1981613453507
  · exact H2PilotPrimes.p1981629379823
  · exact H2PilotPrimes.p1981653269417
  · exact H2PilotPrimes.p1981748829233
  · exact H2PilotPrimes.p1981790637377
  · exact H2PilotPrimes.p1981798600883
  · exact H2PilotPrimes.p1981852354967
  · exact H2PilotPrimes.p1981918055393
  · exact H2PilotPrimes.p1981924028213
  · exact H2PilotPrimes.p1982067378593
  · exact H2PilotPrimes.p1982107199063
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C8 : (packed[8]?.getD ([], [])).2.all (checkRecord (packed[8]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex8 : ∀ u ∈ (packed[8]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap8 C8 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap9 : ∀ n ∈ (packed[9]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1991034, 1991050, 1991067, 1991070, 1991074, 1991107, 1991214, 1991215, 1991235, 1991274, 1991286, 1991295, 1991302, 1991322, 1991331, 1991346, 1991355, 1991362, 1991367, 1991371, 1991374, 1991406, 1991419, 1991442, 1991466, 1991467] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1982107199063
  · exact H2PilotPrimes.p1982139055727
  · exact H2PilotPrimes.p1982172903713
  · exact H2PilotPrimes.p1982178876917
  · exact H2PilotPrimes.p1982186841203
  · exact H2PilotPrimes.p1982252547173
  · exact H2PilotPrimes.p1982465601293
  · exact H2PilotPrimes.p1982467592507
  · exact H2PilotPrimes.p1982507416997
  · exact H2PilotPrimes.p1982585075903
  · exact H2PilotPrimes.p1982608971257
  · exact H2PilotPrimes.p1982626892867
  · exact H2PilotPrimes.p1982640831953
  · exact H2PilotPrimes.p1982680658183
  · exact H2PilotPrimes.p1982698580117
  · exact H2PilotPrimes.p1982728450187
  · exact H2PilotPrimes.p1982746372337
  · exact H2PilotPrimes.p1982760311843
  · exact H2PilotPrimes.p1982770268663
  · exact H2PilotPrimes.p1982778234137
  · exact H2PilotPrimes.p1982784208253
  · exact H2PilotPrimes.p1982847932717
  · exact H2PilotPrimes.p1982873821073
  · exact H2PilotPrimes.p1982919623963
  · exact H2PilotPrimes.p1982967418847
  · exact H2PilotPrimes.p1982969410313
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C9 : (packed[9]?.getD ([], [])).2.all (checkRecord (packed[9]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex9 : ∀ u ∈ (packed[9]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap9 C9 r hr v hv hs
private def blocks : List (List Nat) := packed.map (fun b => b.2.map WidthRecord.u)
private theorem allBlocks : blocks.Forall (fun ws => ∀ u ∈ ws, ∀ v, u ≤ v → Strict u v → False) := ⟨ex0, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8, ex9⟩
private theorem excludes : ∀ u ∈ blocks.flatten, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp hu
  exact List.forall_iff_forall_mem.mp allBlocks b hb u hm v hv hs
end H2PilotBlock001
namespace H2PilotBlock002
open H2Base H2Record
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private def packed : List (List Nat × List WidthRecord) := [
 ([1991482, 1991487, 1991491, 1991506, 1991526, 1991527, 1991535, 1991542, 1991559, 1991566, 1991575, 1991650, 1991670, 1991719, 1991734, 1991751, 1991790, 1991815, 1991854, 1991859, 1991875, 1991946, 1991959, 1991967, 1991974, 1991979, 1991995, 1992027],[⟨1991482,[0],[4]⟩,
   ⟨1991484,[2],[2]⟩,
   ⟨1991488,[1],[2]⟩,
   ⟨1991489,[2],[2]⟩,
   ⟨1991490,[3],[4]⟩,
   ⟨1991492,[1],[2]⟩,
   ⟨1991493,[2],[4]⟩,
   ⟨1991494,[3],[4]⟩,
   ⟨1991506,[0],[4]⟩,
   ⟨1991508,[2],[2]⟩,
   ⟨1991526,[0],[4]⟩,
   ⟨1991528,[1],[2]⟩,
   ⟨1991529,[2],[4]⟩,
   ⟨1991530,[3],[4]⟩,
   ⟨1991532,[5, 6],[6, 7]⟩,
   ⟨1991533,[6, 7],[6, 7]⟩,
   ⟨1991534,[7, 8],[7, 8]⟩,
   ⟨1991536,[1],[2]⟩,
   ⟨1991537,[2],[2]⟩,
   ⟨1991538,[3],[4]⟩,
   ⟨1991542,[0],[4]⟩,
   ⟨1991544,[2],[2]⟩,
   ⟨1991560,[1],[2]⟩,
   ⟨1991561,[2],[2]⟩,
   ⟨1991562,[3],[4]⟩,
   ⟨1991566,[0],[4]⟩,
   ⟨1991568,[2],[2]⟩,
   ⟨1991576,[1],[2]⟩,
   ⟨1991577,[2],[4]⟩,
   ⟨1991578,[3],[4]⟩,
   ⟨1991650,[0],[4]⟩,
   ⟨1991652,[2],[2]⟩,
   ⟨1991670,[0],[4]⟩,
   ⟨1991672,[2],[2]⟩,
   ⟨1991673,[3],[4]⟩,
   ⟨1991674,[4],[4]⟩,
   ⟨1991720,[1],[2]⟩,
   ⟨1991721,[2],[4]⟩,
   ⟨1991722,[3],[4]⟩,
   ⟨1991734,[0],[4]⟩,
   ⟨1991736,[2],[2]⟩,
   ⟨1991752,[1],[2]⟩,
   ⟨1991753,[2],[2]⟩,
   ⟨1991754,[3],[4]⟩,
   ⟨1991790,[0],[4]⟩,
   ⟨1991792,[2],[2]⟩,
   ⟨1991793,[3],[4]⟩,
   ⟨1991794,[4],[4]⟩,
   ⟨1991816,[1],[2]⟩,
   ⟨1991817,[2],[4]⟩,
   ⟨1991818,[3],[4]⟩,
   ⟨1991854,[0],[4]⟩,
   ⟨1991856,[2],[2]⟩,
   ⟨1991860,[1],[2]⟩,
   ⟨1991861,[2],[2]⟩,
   ⟨1991862,[3],[4]⟩,
   ⟨1991876,[1],[2]⟩,
   ⟨1991877,[2],[4]⟩,
   ⟨1991878,[3],[4]⟩,
   ⟨1991946,[0],[4]⟩,
   ⟨1991948,[2],[2]⟩,
   ⟨1991949,[3],[4]⟩,
   ⟨1991950,[4],[4]⟩,
   ⟨1991960,[1],[2]⟩,
   ⟨1991961,[2],[4]⟩,
   ⟨1991962,[3],[4]⟩,
   ⟨1991968,[1],[2]⟩,
   ⟨1991969,[2],[2]⟩,
   ⟨1991970,[3],[4]⟩,
   ⟨1991974,[0],[4]⟩,
   ⟨1991976,[2],[2]⟩,
   ⟨1991980,[1],[2]⟩,
   ⟨1991981,[2],[2]⟩,
   ⟨1991982,[3],[4]⟩,
   ⟨1991996,[1],[2]⟩,
   ⟨1991997,[2],[4]⟩,
   ⟨1991998,[3],[4]⟩,
   ⟨1992028,[1],[2]⟩,
   ⟨1992029,[2],[2]⟩,
   ⟨1992030,[3],[4]⟩]),
 ([1992051, 1992054, 1992075, 1992087, 1992090, 1992094, 1992099, 1992111, 1992130, 1992147, 1992195, 1992207, 1992222, 1992262, 1992286, 1992307, 1992334, 1992339, 1992342, 1992366, 1992399, 1992414, 1992435, 1992439, 1992475, 1992490, 1992502, 1992510],[⟨1992052,[1],[2]⟩,
   ⟨1992053,[2],[2]⟩,
   ⟨1992054,[0],[4]⟩,
   ⟨1992056,[2],[2]⟩,
   ⟨1992057,[3],[4]⟩,
   ⟨1992058,[4],[4]⟩,
   ⟨1992076,[1],[2]⟩,
   ⟨1992077,[2],[2]⟩,
   ⟨1992078,[3],[4]⟩,
   ⟨1992088,[1],[2]⟩,
   ⟨1992089,[2],[2]⟩,
   ⟨1992090,[0],[4]⟩,
   ⟨1992092,[2],[2]⟩,
   ⟨1992093,[3],[4]⟩,
   ⟨1992094,[0],[4]⟩,
   ⟨1992096,[2],[2]⟩,
   ⟨1992097,[3, 7],[6, 7]⟩,
   ⟨1992098,[4, 8],[7, 8]⟩,
   ⟨1992100,[1],[2]⟩,
   ⟨1992101,[2],[2]⟩,
   ⟨1992102,[3],[4]⟩,
   ⟨1992112,[1],[2]⟩,
   ⟨1992113,[2],[2]⟩,
   ⟨1992114,[3],[4]⟩,
   ⟨1992130,[0],[4]⟩,
   ⟨1992132,[2],[2]⟩,
   ⟨1992148,[1],[2]⟩,
   ⟨1992149,[2],[2]⟩,
   ⟨1992150,[3],[4]⟩,
   ⟨1992196,[1],[2]⟩,
   ⟨1992197,[2],[2]⟩,
   ⟨1992198,[3],[4]⟩,
   ⟨1992208,[1],[2]⟩,
   ⟨1992209,[2],[2]⟩,
   ⟨1992210,[3],[4]⟩,
   ⟨1992222,[0],[4]⟩,
   ⟨1992224,[2],[2]⟩,
   ⟨1992225,[3],[4]⟩,
   ⟨1992226,[4],[4]⟩,
   ⟨1992262,[0],[4]⟩,
   ⟨1992264,[2],[2]⟩,
   ⟨1992286,[0],[4]⟩,
   ⟨1992288,[2],[2]⟩,
   ⟨1992308,[1],[2]⟩,
   ⟨1992309,[2],[4]⟩,
   ⟨1992310,[3],[4]⟩,
   ⟨1992334,[0],[4]⟩,
   ⟨1992336,[2],[2]⟩,
   ⟨1992340,[1],[2]⟩,
   ⟨1992341,[2],[2]⟩,
   ⟨1992342,[0],[4]⟩,
   ⟨1992344,[2],[2]⟩,
   ⟨1992345,[3],[4]⟩,
   ⟨1992346,[4],[4]⟩,
   ⟨1992366,[0],[4]⟩,
   ⟨1992368,[2],[2]⟩,
   ⟨1992369,[3],[4]⟩,
   ⟨1992370,[4],[4]⟩,
   ⟨1992400,[1],[2]⟩,
   ⟨1992401,[2],[2]⟩,
   ⟨1992402,[3],[4]⟩,
   ⟨1992414,[0],[4]⟩,
   ⟨1992416,[2],[2]⟩,
   ⟨1992417,[3],[4]⟩,
   ⟨1992418,[4],[4]⟩,
   ⟨1992436,[1],[2]⟩,
   ⟨1992437,[2],[2]⟩,
   ⟨1992438,[3],[4]⟩,
   ⟨1992440,[1],[2]⟩,
   ⟨1992441,[2],[4]⟩,
   ⟨1992442,[3],[4]⟩,
   ⟨1992476,[1],[2]⟩,
   ⟨1992477,[2],[4]⟩,
   ⟨1992478,[3],[4]⟩,
   ⟨1992490,[0],[4]⟩,
   ⟨1992492,[2],[2]⟩,
   ⟨1992502,[0],[4]⟩,
   ⟨1992504,[2],[2]⟩,
   ⟨1992510,[0],[4]⟩,
   ⟨1992512,[2],[2]⟩]),
 ([1992510, 1992567, 1992591, 1992607, 1992631, 1992639, 1992651, 1992654, 1992687, 1992759, 1992771, 1992847, 1992870, 1992910, 1992955, 1992970, 1992975, 1992991, 1992999, 1993027, 1993030, 1993050, 1993114, 1993119, 1993155, 1993162, 1993170, 1993179],[⟨1992513,[3],[4]⟩,
   ⟨1992514,[4],[4]⟩,
   ⟨1992568,[1],[2]⟩,
   ⟨1992569,[2],[2]⟩,
   ⟨1992570,[3],[4]⟩,
   ⟨1992592,[1],[2]⟩,
   ⟨1992593,[2],[2]⟩,
   ⟨1992594,[3],[4]⟩,
   ⟨1992608,[1],[2]⟩,
   ⟨1992609,[2],[4]⟩,
   ⟨1992610,[3],[4]⟩,
   ⟨1992632,[1],[2]⟩,
   ⟨1992633,[2],[4]⟩,
   ⟨1992634,[3],[4]⟩,
   ⟨1992640,[1],[2]⟩,
   ⟨1992641,[2],[2]⟩,
   ⟨1992642,[3],[4]⟩,
   ⟨1992652,[1],[2]⟩,
   ⟨1992653,[2],[2]⟩,
   ⟨1992654,[0],[4]⟩,
   ⟨1992656,[2],[2]⟩,
   ⟨1992657,[3],[4]⟩,
   ⟨1992658,[4],[4]⟩,
   ⟨1992688,[1],[2]⟩,
   ⟨1992689,[2],[2]⟩,
   ⟨1992690,[3],[4]⟩,
   ⟨1992760,[1],[2]⟩,
   ⟨1992761,[2],[2]⟩,
   ⟨1992762,[3],[4]⟩,
   ⟨1992772,[1],[2]⟩,
   ⟨1992773,[2],[2]⟩,
   ⟨1992774,[3],[4]⟩,
   ⟨1992848,[1],[2]⟩,
   ⟨1992849,[2],[4]⟩,
   ⟨1992850,[3],[4]⟩,
   ⟨1992870,[0],[4]⟩,
   ⟨1992872,[2],[2]⟩,
   ⟨1992873,[3],[4]⟩,
   ⟨1992874,[4],[4]⟩,
   ⟨1992910,[0],[4]⟩,
   ⟨1992912,[2],[2]⟩,
   ⟨1992956,[1],[2]⟩,
   ⟨1992957,[2],[4]⟩,
   ⟨1992958,[3],[4]⟩,
   ⟨1992970,[0],[4]⟩,
   ⟨1992972,[2],[2]⟩,
   ⟨1992976,[1],[2]⟩,
   ⟨1992977,[2],[2]⟩,
   ⟨1992978,[3],[4]⟩,
   ⟨1992992,[1],[2]⟩,
   ⟨1992993,[2],[4]⟩,
   ⟨1992994,[3],[4]⟩,
   ⟨1993000,[1],[2]⟩,
   ⟨1993001,[2],[2]⟩,
   ⟨1993002,[3],[4]⟩,
   ⟨1993028,[1],[2]⟩,
   ⟨1993029,[2],[4]⟩,
   ⟨1993030,[0],[4]⟩,
   ⟨1993032,[2],[2]⟩,
   ⟨1993033,[3, 6],[6, 7]⟩,
   ⟨1993034,[4, 7],[7, 8]⟩,
   ⟨1993050,[0],[4]⟩,
   ⟨1993052,[2],[2]⟩,
   ⟨1993053,[3],[4]⟩,
   ⟨1993054,[4],[4]⟩,
   ⟨1993114,[0],[4]⟩,
   ⟨1993116,[2],[2]⟩,
   ⟨1993120,[1],[2]⟩,
   ⟨1993121,[2],[2]⟩,
   ⟨1993122,[3],[4]⟩,
   ⟨1993156,[1],[2]⟩,
   ⟨1993157,[2],[2]⟩,
   ⟨1993158,[3],[4]⟩,
   ⟨1993162,[0],[4]⟩,
   ⟨1993164,[2],[2]⟩,
   ⟨1993170,[0],[4]⟩,
   ⟨1993172,[2],[2]⟩,
   ⟨1993173,[3],[4]⟩,
   ⟨1993174,[4],[4]⟩,
   ⟨1993180,[1],[2]⟩]),
 ([1993179, 1993246, 1993251, 1993342, 1993359, 1993366, 1993419, 1993446, 1993455, 1993459, 1993474, 1993495, 1993591, 1993626, 1993642, 1993714, 1993782, 1993786, 1993791, 1993815, 1993819, 1993830, 1993867, 1993906, 1993914, 1993935, 1993962, 1993975],[⟨1993181,[2],[2]⟩,
   ⟨1993182,[3],[4]⟩,
   ⟨1993246,[0],[4]⟩,
   ⟨1993248,[2],[2]⟩,
   ⟨1993252,[1],[2]⟩,
   ⟨1993253,[2],[2]⟩,
   ⟨1993254,[3],[4]⟩,
   ⟨1993342,[0],[4]⟩,
   ⟨1993344,[2],[2]⟩,
   ⟨1993360,[1],[2]⟩,
   ⟨1993361,[2],[2]⟩,
   ⟨1993362,[3],[4]⟩,
   ⟨1993366,[0],[4]⟩,
   ⟨1993368,[2],[2]⟩,
   ⟨1993420,[1],[2]⟩,
   ⟨1993421,[2],[2]⟩,
   ⟨1993422,[3],[4]⟩,
   ⟨1993446,[0],[4]⟩,
   ⟨1993448,[2],[2]⟩,
   ⟨1993449,[3],[4]⟩,
   ⟨1993450,[4],[4]⟩,
   ⟨1993456,[1],[2]⟩,
   ⟨1993457,[2],[2]⟩,
   ⟨1993458,[3],[4]⟩,
   ⟨1993460,[1],[2]⟩,
   ⟨1993461,[2],[4]⟩,
   ⟨1993462,[3],[4]⟩,
   ⟨1993474,[0],[4]⟩,
   ⟨1993476,[2],[2]⟩,
   ⟨1993496,[1],[2]⟩,
   ⟨1993497,[2],[4]⟩,
   ⟨1993498,[3],[4]⟩,
   ⟨1993592,[1],[2]⟩,
   ⟨1993593,[2],[4]⟩,
   ⟨1993594,[3],[4]⟩,
   ⟨1993626,[0],[4]⟩,
   ⟨1993628,[2],[2]⟩,
   ⟨1993629,[3],[4]⟩,
   ⟨1993630,[4],[4]⟩,
   ⟨1993642,[0],[4]⟩,
   ⟨1993644,[2],[2]⟩,
   ⟨1993714,[0],[4]⟩,
   ⟨1993716,[2],[2]⟩,
   ⟨1993782,[0],[4]⟩,
   ⟨1993784,[2],[2]⟩,
   ⟨1993785,[3],[4]⟩,
   ⟨1993786,[0],[4]⟩,
   ⟨1993788,[2],[2]⟩,
   ⟨1993789,[3, 7],[6, 7]⟩,
   ⟨1993792,[1],[2]⟩,
   ⟨1993793,[2],[2]⟩,
   ⟨1993794,[3],[4]⟩,
   ⟨1993816,[1],[2]⟩,
   ⟨1993817,[2],[2]⟩,
   ⟨1993818,[3],[4]⟩,
   ⟨1993820,[1],[2]⟩,
   ⟨1993821,[2],[4]⟩,
   ⟨1993822,[3],[4]⟩,
   ⟨1993830,[0],[4]⟩,
   ⟨1993832,[2],[2]⟩,
   ⟨1993833,[3],[4]⟩,
   ⟨1993834,[4],[4]⟩,
   ⟨1993868,[1],[2]⟩,
   ⟨1993869,[2],[4]⟩,
   ⟨1993870,[3],[4]⟩,
   ⟨1993906,[0],[4]⟩,
   ⟨1993908,[2],[2]⟩,
   ⟨1993914,[0],[4]⟩,
   ⟨1993916,[2],[2]⟩,
   ⟨1993917,[3],[4]⟩,
   ⟨1993918,[4],[4]⟩,
   ⟨1993936,[1],[2]⟩,
   ⟨1993937,[2],[2]⟩,
   ⟨1993938,[3],[4]⟩,
   ⟨1993962,[0],[4]⟩,
   ⟨1993964,[2],[2]⟩,
   ⟨1993965,[3],[4]⟩,
   ⟨1993966,[4],[4]⟩,
   ⟨1993976,[1],[2]⟩,
   ⟨1993977,[2],[4]⟩]),
 ([1993975, 1993990, 1994026, 1994034, 1994050, 1994070, 1994091, 1994115, 1994134, 1994166, 1994187, 1994254, 1994262, 1994302, 1994307, 1994322, 1994331, 1994335, 1994355, 1994371, 1994374, 1994394, 1994427, 1994431, 1994490, 1994491, 1994506, 1994551],[⟨1993978,[3],[4]⟩,
   ⟨1993990,[0],[4]⟩,
   ⟨1993992,[2],[2]⟩,
   ⟨1994026,[0],[4]⟩,
   ⟨1994028,[2],[2]⟩,
   ⟨1994034,[0],[4]⟩,
   ⟨1994036,[2],[2]⟩,
   ⟨1994037,[3],[4]⟩,
   ⟨1994038,[4],[4]⟩,
   ⟨1994050,[0],[4]⟩,
   ⟨1994052,[2],[2]⟩,
   ⟨1994070,[0],[4]⟩,
   ⟨1994072,[2],[2]⟩,
   ⟨1994073,[3],[4]⟩,
   ⟨1994074,[4],[4]⟩,
   ⟨1994092,[1],[2]⟩,
   ⟨1994093,[2],[2]⟩,
   ⟨1994094,[3],[4]⟩,
   ⟨1994116,[1],[2]⟩,
   ⟨1994117,[2],[2]⟩,
   ⟨1994118,[3],[4]⟩,
   ⟨1994134,[0],[4]⟩,
   ⟨1994136,[2],[2]⟩,
   ⟨1994166,[0],[4]⟩,
   ⟨1994168,[2],[2]⟩,
   ⟨1994169,[3],[4]⟩,
   ⟨1994170,[4],[4]⟩,
   ⟨1994188,[1],[2]⟩,
   ⟨1994189,[2],[2]⟩,
   ⟨1994190,[3],[4]⟩,
   ⟨1994254,[0],[4]⟩,
   ⟨1994256,[2],[2]⟩,
   ⟨1994262,[0],[4]⟩,
   ⟨1994264,[2],[2]⟩,
   ⟨1994265,[3],[4]⟩,
   ⟨1994266,[4],[4]⟩,
   ⟨1994302,[0],[4]⟩,
   ⟨1994304,[2],[2]⟩,
   ⟨1994308,[1],[2]⟩,
   ⟨1994309,[2],[2]⟩,
   ⟨1994310,[3],[4]⟩,
   ⟨1994322,[0],[4]⟩,
   ⟨1994324,[2],[2]⟩,
   ⟨1994325,[3],[4]⟩,
   ⟨1994326,[4],[4]⟩,
   ⟨1994332,[1],[2]⟩,
   ⟨1994333,[2],[2]⟩,
   ⟨1994334,[3],[4]⟩,
   ⟨1994336,[1],[2]⟩,
   ⟨1994337,[2],[4]⟩,
   ⟨1994338,[3],[4]⟩,
   ⟨1994356,[1],[2]⟩,
   ⟨1994357,[2],[2]⟩,
   ⟨1994358,[3],[4]⟩,
   ⟨1994372,[1],[2]⟩,
   ⟨1994373,[2],[4]⟩,
   ⟨1994374,[0],[4]⟩,
   ⟨1994376,[2],[2]⟩,
   ⟨1994377,[3, 6],[6, 7]⟩,
   ⟨1994378,[4, 7],[7, 8]⟩,
   ⟨1994394,[0],[4]⟩,
   ⟨1994396,[2],[2]⟩,
   ⟨1994397,[3],[4]⟩,
   ⟨1994398,[4],[4]⟩,
   ⟨1994428,[1],[2]⟩,
   ⟨1994429,[2],[2]⟩,
   ⟨1994430,[3],[4]⟩,
   ⟨1994432,[1],[2]⟩,
   ⟨1994433,[2],[4]⟩,
   ⟨1994434,[3],[4]⟩,
   ⟨1994490,[0],[4]⟩,
   ⟨1994492,[1],[2]⟩,
   ⟨1994493,[2],[4]⟩,
   ⟨1994494,[3],[4]⟩,
   ⟨1994496,[5, 6],[6, 7]⟩,
   ⟨1994497,[6, 7],[6, 7]⟩,
   ⟨1994498,[7, 8],[7, 8]⟩,
   ⟨1994506,[0],[4]⟩,
   ⟨1994508,[2],[2]⟩,
   ⟨1994552,[1],[2]⟩]),
 ([1994551, 1994587, 1994614, 1994619, 1994626, 1994691, 1994706, 1994710, 1994727, 1994734, 1994739, 1994767, 1994815, 1994875, 1994910, 1994919, 1994931, 1994947, 1994970, 1994982, 1995015, 1995022, 1995042, 1995070, 1995127, 1995187, 1995190],[⟨1994553,[2],[4]⟩,
   ⟨1994554,[3],[4]⟩,
   ⟨1994588,[1],[2]⟩,
   ⟨1994589,[2],[4]⟩,
   ⟨1994590,[3],[4]⟩,
   ⟨1994614,[0],[4]⟩,
   ⟨1994616,[2],[2]⟩,
   ⟨1994620,[1],[2]⟩,
   ⟨1994621,[2],[2]⟩,
   ⟨1994622,[3],[4]⟩,
   ⟨1994626,[0],[4]⟩,
   ⟨1994628,[2],[2]⟩,
   ⟨1994692,[1],[2]⟩,
   ⟨1994693,[2],[2]⟩,
   ⟨1994694,[3],[4]⟩,
   ⟨1994706,[0],[4]⟩,
   ⟨1994708,[2],[2]⟩,
   ⟨1994709,[3],[4]⟩,
   ⟨1994710,[0],[4]⟩,
   ⟨1994712,[2],[2]⟩,
   ⟨1994713,[3, 7],[6, 7]⟩,
   ⟨1994714,[4, 8],[7, 8]⟩,
   ⟨1994728,[1],[2]⟩,
   ⟨1994729,[2],[2]⟩,
   ⟨1994730,[3],[4]⟩,
   ⟨1994734,[0],[4]⟩,
   ⟨1994736,[2],[2]⟩,
   ⟨1994740,[1],[2]⟩,
   ⟨1994741,[2],[2]⟩,
   ⟨1994742,[3],[4]⟩,
   ⟨1994768,[1],[2]⟩,
   ⟨1994769,[2],[4]⟩,
   ⟨1994770,[3],[4]⟩,
   ⟨1994816,[1],[2]⟩,
   ⟨1994817,[2],[4]⟩,
   ⟨1994818,[3],[4]⟩,
   ⟨1994876,[1],[2]⟩,
   ⟨1994877,[2],[4]⟩,
   ⟨1994878,[3],[4]⟩,
   ⟨1994910,[0],[4]⟩,
   ⟨1994912,[2],[2]⟩,
   ⟨1994913,[3],[4]⟩,
   ⟨1994914,[4],[4]⟩,
   ⟨1994920,[1],[2]⟩,
   ⟨1994921,[2],[2]⟩,
   ⟨1994922,[3],[4]⟩,
   ⟨1994932,[1],[2]⟩,
   ⟨1994933,[2],[2]⟩,
   ⟨1994934,[3],[4]⟩,
   ⟨1994948,[1],[2]⟩,
   ⟨1994949,[2],[4]⟩,
   ⟨1994950,[3],[4]⟩,
   ⟨1994970,[0],[4]⟩,
   ⟨1994972,[2],[2]⟩,
   ⟨1994973,[3],[4]⟩,
   ⟨1994974,[4],[4]⟩,
   ⟨1994982,[0],[4]⟩,
   ⟨1994984,[2],[2]⟩,
   ⟨1994985,[3],[4]⟩,
   ⟨1994986,[4],[4]⟩,
   ⟨1995016,[1],[2]⟩,
   ⟨1995017,[2],[2]⟩,
   ⟨1995018,[3],[4]⟩,
   ⟨1995022,[0],[4]⟩,
   ⟨1995024,[2],[2]⟩,
   ⟨1995042,[0],[4]⟩,
   ⟨1995044,[2],[2]⟩,
   ⟨1995045,[3],[4]⟩,
   ⟨1995046,[4],[4]⟩,
   ⟨1995070,[0],[4]⟩,
   ⟨1995072,[2],[2]⟩,
   ⟨1995128,[1],[2]⟩,
   ⟨1995129,[2],[4]⟩,
   ⟨1995130,[3],[4]⟩,
   ⟨1995188,[1],[2]⟩,
   ⟨1995189,[2],[4]⟩,
   ⟨1995190,[0],[4]⟩,
   ⟨1995192,[2],[2]⟩,
   ⟨1995193,[3, 6],[6, 7]⟩,
   ⟨1995194,[4, 7],[7, 8]⟩]),
 ([1995195, 1995214, 1995222, 1995255, 1995274, 1995291, 1995310, 1995346, 1995354, 1995375, 1995379, 1995399, 1995406, 1995414, 1995495, 1995535, 1995559, 1995610, 1995651, 1995690, 1995699, 1995754, 1995766, 1995879, 1995882, 1995910, 1995919, 1995991, 1996030],[⟨1995196,[1],[2]⟩,
   ⟨1995197,[2],[2]⟩,
   ⟨1995198,[3],[4]⟩,
   ⟨1995214,[0],[4]⟩,
   ⟨1995216,[2],[2]⟩,
   ⟨1995222,[0],[4]⟩,
   ⟨1995224,[2],[2]⟩,
   ⟨1995225,[3],[4]⟩,
   ⟨1995226,[4],[4]⟩,
   ⟨1995256,[1],[2]⟩,
   ⟨1995257,[2],[2]⟩,
   ⟨1995258,[3],[4]⟩,
   ⟨1995274,[0],[4]⟩,
   ⟨1995276,[2],[2]⟩,
   ⟨1995292,[1],[2]⟩,
   ⟨1995293,[2],[2]⟩,
   ⟨1995294,[3],[4]⟩,
   ⟨1995310,[0],[4]⟩,
   ⟨1995312,[2],[2]⟩,
   ⟨1995346,[0],[4]⟩,
   ⟨1995348,[2],[2]⟩,
   ⟨1995354,[0],[4]⟩,
   ⟨1995356,[2],[2]⟩,
   ⟨1995357,[3],[4]⟩,
   ⟨1995358,[4],[4]⟩,
   ⟨1995376,[1],[2]⟩,
   ⟨1995377,[2],[2]⟩,
   ⟨1995378,[3],[4]⟩,
   ⟨1995380,[1],[2]⟩,
   ⟨1995381,[2],[4]⟩,
   ⟨1995382,[3],[4]⟩,
   ⟨1995400,[1],[2]⟩,
   ⟨1995401,[2],[2]⟩,
   ⟨1995402,[3],[4]⟩,
   ⟨1995406,[0],[4]⟩,
   ⟨1995408,[2],[2]⟩,
   ⟨1995414,[0],[4]⟩,
   ⟨1995416,[2],[2]⟩,
   ⟨1995417,[3],[4]⟩,
   ⟨1995418,[4],[4]⟩,
   ⟨1995496,[1],[2]⟩,
   ⟨1995497,[2],[2]⟩,
   ⟨1995498,[3],[4]⟩,
   ⟨1995536,[1],[2]⟩,
   ⟨1995537,[2],[4]⟩,
   ⟨1995538,[3],[4]⟩,
   ⟨1995560,[1],[2]⟩,
   ⟨1995561,[2],[4]⟩,
   ⟨1995562,[3],[4]⟩,
   ⟨1995610,[0],[4]⟩,
   ⟨1995612,[2],[2]⟩,
   ⟨1995652,[1],[2]⟩,
   ⟨1995653,[2],[2]⟩,
   ⟨1995654,[3],[4]⟩,
   ⟨1995690,[0],[4]⟩,
   ⟨1995692,[2],[2]⟩,
   ⟨1995693,[3],[4]⟩,
   ⟨1995694,[4],[4]⟩,
   ⟨1995700,[1],[2]⟩,
   ⟨1995701,[2],[2]⟩,
   ⟨1995702,[3],[4]⟩,
   ⟨1995754,[0],[4]⟩,
   ⟨1995756,[2],[2]⟩,
   ⟨1995766,[0],[4]⟩,
   ⟨1995768,[2],[2]⟩,
   ⟨1995880,[1],[2]⟩,
   ⟨1995881,[2],[2]⟩,
   ⟨1995882,[0],[4]⟩,
   ⟨1995884,[2],[2]⟩,
   ⟨1995885,[3],[4]⟩,
   ⟨1995886,[4],[4]⟩,
   ⟨1995910,[0],[4]⟩,
   ⟨1995912,[2],[2]⟩,
   ⟨1995920,[1],[2]⟩,
   ⟨1995921,[2],[4]⟩,
   ⟨1995922,[3],[4]⟩,
   ⟨1995992,[1],[2]⟩,
   ⟨1995993,[2],[4]⟩,
   ⟨1995994,[3],[4]⟩,
   ⟨1996030,[0],[4]⟩]),
 ([1996030, 1996047, 1996051, 1996102, 1996110, 1996114, 1996122, 1996134, 1996150, 1996155, 1996167, 1996174, 1996195, 1996215, 1996219, 1996251, 1996255, 1996291, 1996311, 1996351, 1996359, 1996399, 1996411, 1996422, 1996446, 1996462, 1996479],[⟨1996032,[2],[2]⟩,
   ⟨1996048,[1],[2]⟩,
   ⟨1996049,[2],[2]⟩,
   ⟨1996050,[3],[4]⟩,
   ⟨1996052,[1],[2]⟩,
   ⟨1996053,[2],[4]⟩,
   ⟨1996054,[3],[4]⟩,
   ⟨1996102,[0],[4]⟩,
   ⟨1996104,[2],[2]⟩,
   ⟨1996110,[0],[4]⟩,
   ⟨1996112,[2],[2]⟩,
   ⟨1996113,[3],[4]⟩,
   ⟨1996114,[0],[4]⟩,
   ⟨1996116,[2],[2]⟩,
   ⟨1996117,[3, 7],[6, 7]⟩,
   ⟨1996118,[4, 8],[7, 8]⟩,
   ⟨1996122,[0],[4]⟩,
   ⟨1996124,[2],[2]⟩,
   ⟨1996125,[3],[4]⟩,
   ⟨1996126,[4],[4]⟩,
   ⟨1996134,[0],[4]⟩,
   ⟨1996136,[2],[2]⟩,
   ⟨1996137,[3],[4]⟩,
   ⟨1996138,[4],[4]⟩,
   ⟨1996150,[0],[4]⟩,
   ⟨1996152,[2],[2]⟩,
   ⟨1996156,[1],[2]⟩,
   ⟨1996157,[2],[2]⟩,
   ⟨1996158,[3],[4]⟩,
   ⟨1996168,[1],[2]⟩,
   ⟨1996169,[2],[2]⟩,
   ⟨1996170,[3],[4]⟩,
   ⟨1996174,[0],[4]⟩,
   ⟨1996176,[2],[2]⟩,
   ⟨1996196,[1],[2]⟩,
   ⟨1996197,[2],[4]⟩,
   ⟨1996198,[3],[4]⟩,
   ⟨1996216,[1],[2]⟩,
   ⟨1996217,[2],[2]⟩,
   ⟨1996218,[3],[4]⟩,
   ⟨1996220,[1],[2]⟩,
   ⟨1996221,[2],[4]⟩,
   ⟨1996222,[3],[4]⟩,
   ⟨1996252,[1],[2]⟩,
   ⟨1996253,[2],[2]⟩,
   ⟨1996254,[3],[4]⟩,
   ⟨1996256,[1],[2]⟩,
   ⟨1996257,[2],[4]⟩,
   ⟨1996258,[3],[4]⟩,
   ⟨1996292,[1],[2]⟩,
   ⟨1996293,[2],[4]⟩,
   ⟨1996294,[3],[4]⟩,
   ⟨1996312,[1],[2]⟩,
   ⟨1996313,[2],[2]⟩,
   ⟨1996314,[3],[4]⟩,
   ⟨1996352,[1],[2]⟩,
   ⟨1996353,[2],[4]⟩,
   ⟨1996354,[3],[4]⟩,
   ⟨1996360,[1],[2]⟩,
   ⟨1996361,[2],[2]⟩,
   ⟨1996362,[3],[4]⟩,
   ⟨1996400,[1],[2]⟩,
   ⟨1996401,[2],[4]⟩,
   ⟨1996402,[3],[4]⟩,
   ⟨1996412,[1],[2]⟩,
   ⟨1996413,[2],[4]⟩,
   ⟨1996414,[3],[4]⟩,
   ⟨1996422,[0],[4]⟩,
   ⟨1996424,[2],[2]⟩,
   ⟨1996425,[3],[4]⟩,
   ⟨1996426,[4],[4]⟩,
   ⟨1996446,[0],[4]⟩,
   ⟨1996448,[2],[2]⟩,
   ⟨1996449,[3],[4]⟩,
   ⟨1996450,[4],[4]⟩,
   ⟨1996462,[0],[4]⟩,
   ⟨1996464,[2],[2]⟩,
   ⟨1996480,[1],[2]⟩,
   ⟨1996481,[2],[2]⟩,
   ⟨1996482,[3],[4]⟩]),
 ([1996530, 1996539, 1996566, 1996627, 1996630, 1996674, 1996699, 1996710, 1996734, 1996779, 1996791, 1996810, 1996830, 1996891, 1996915, 1996926, 1996939, 1996971, 1996986, 1996999, 1997010, 1997011, 1997014, 1997035, 1997055],[⟨1996530,[0],[4]⟩,
   ⟨1996532,[2],[2]⟩,
   ⟨1996533,[3],[4]⟩,
   ⟨1996534,[4],[4]⟩,
   ⟨1996540,[1],[2]⟩,
   ⟨1996541,[2],[2]⟩,
   ⟨1996542,[3],[4]⟩,
   ⟨1996566,[0],[4]⟩,
   ⟨1996568,[2],[2]⟩,
   ⟨1996569,[3],[4]⟩,
   ⟨1996570,[4],[4]⟩,
   ⟨1996628,[1],[2]⟩,
   ⟨1996629,[2],[4]⟩,
   ⟨1996630,[0],[4]⟩,
   ⟨1996632,[2],[2]⟩,
   ⟨1996633,[3, 6],[6, 7]⟩,
   ⟨1996634,[4, 7],[7, 8]⟩,
   ⟨1996674,[0],[4]⟩,
   ⟨1996676,[2],[2]⟩,
   ⟨1996677,[3],[4]⟩,
   ⟨1996678,[4],[4]⟩,
   ⟨1996700,[1],[2]⟩,
   ⟨1996701,[2],[4]⟩,
   ⟨1996702,[3],[4]⟩,
   ⟨1996710,[0],[4]⟩,
   ⟨1996712,[2],[2]⟩,
   ⟨1996713,[3],[4]⟩,
   ⟨1996714,[4],[4]⟩,
   ⟨1996734,[0],[4]⟩,
   ⟨1996736,[2],[2]⟩,
   ⟨1996737,[3],[4]⟩,
   ⟨1996738,[4],[4]⟩,
   ⟨1996780,[1],[2]⟩,
   ⟨1996781,[2],[2]⟩,
   ⟨1996782,[3],[4]⟩,
   ⟨1996792,[1],[2]⟩,
   ⟨1996793,[2],[2]⟩,
   ⟨1996794,[3],[4]⟩,
   ⟨1996810,[0],[4]⟩,
   ⟨1996812,[2],[2]⟩,
   ⟨1996830,[0],[4]⟩,
   ⟨1996832,[2],[2]⟩,
   ⟨1996833,[3],[4]⟩,
   ⟨1996834,[4],[4]⟩,
   ⟨1996892,[1],[2]⟩,
   ⟨1996893,[2],[4]⟩,
   ⟨1996894,[3],[4]⟩,
   ⟨1996916,[1],[2]⟩,
   ⟨1996917,[2],[4]⟩,
   ⟨1996918,[3],[4]⟩,
   ⟨1996926,[0],[4]⟩,
   ⟨1996928,[2],[2]⟩,
   ⟨1996929,[3],[4]⟩,
   ⟨1996930,[4],[4]⟩,
   ⟨1996940,[1],[2]⟩,
   ⟨1996941,[2],[4]⟩,
   ⟨1996942,[3],[4]⟩,
   ⟨1996972,[1],[2]⟩,
   ⟨1996973,[2],[2]⟩,
   ⟨1996974,[3],[4]⟩,
   ⟨1996986,[0],[4]⟩,
   ⟨1996988,[2],[2]⟩,
   ⟨1996989,[3],[4]⟩,
   ⟨1996990,[4],[4]⟩,
   ⟨1997000,[1],[2]⟩,
   ⟨1997001,[2],[4]⟩,
   ⟨1997002,[3],[4]⟩,
   ⟨1997010,[0],[4]⟩,
   ⟨1997012,[1],[2]⟩,
   ⟨1997013,[2],[4]⟩,
   ⟨1997014,[0],[4]⟩,
   ⟨1997016,[2],[2]⟩,
   ⟨1997017,[3, 6],[6, 7]⟩,
   ⟨1997018,[4, 7],[7, 8]⟩,
   ⟨1997036,[1],[2]⟩,
   ⟨1997037,[2],[4]⟩,
   ⟨1997038,[3],[4]⟩,
   ⟨1997056,[1],[2]⟩,
   ⟨1997057,[2],[2]⟩,
   ⟨1997058,[3],[4]⟩]),
 ([1997067, 1997071, 1997119, 1997122, 1997154, 1997191, 1997202, 1997226, 1997230, 1997242, 1997250, 1997254, 1997307, 1997331, 1997335, 1997347, 1997362, 1997371, 1997374, 1997394, 1997395, 1997415, 1997434, 1997446, 1997466, 1997467, 1997482],[⟨1997068,[1],[2]⟩,
   ⟨1997069,[2],[2]⟩,
   ⟨1997070,[3],[4]⟩,
   ⟨1997072,[1],[2]⟩,
   ⟨1997073,[2],[4]⟩,
   ⟨1997074,[3],[4]⟩,
   ⟨1997120,[1],[2]⟩,
   ⟨1997121,[2],[4]⟩,
   ⟨1997122,[0],[4]⟩,
   ⟨1997124,[2],[2]⟩,
   ⟨1997125,[3, 6],[6, 7]⟩,
   ⟨1997154,[0],[4]⟩,
   ⟨1997156,[2],[2]⟩,
   ⟨1997157,[3],[4]⟩,
   ⟨1997158,[4],[4]⟩,
   ⟨1997192,[1],[2]⟩,
   ⟨1997193,[2],[4]⟩,
   ⟨1997194,[3],[4]⟩,
   ⟨1997202,[0],[4]⟩,
   ⟨1997204,[2],[2]⟩,
   ⟨1997205,[3],[4]⟩,
   ⟨1997206,[4],[4]⟩,
   ⟨1997226,[0],[4]⟩,
   ⟨1997228,[2],[2]⟩,
   ⟨1997229,[3],[4]⟩,
   ⟨1997230,[0],[4]⟩,
   ⟨1997232,[2],[2]⟩,
   ⟨1997233,[3, 7],[6, 7]⟩,
   ⟨1997234,[4, 8],[7, 8]⟩,
   ⟨1997242,[0],[4]⟩,
   ⟨1997244,[2],[2]⟩,
   ⟨1997250,[0],[4]⟩,
   ⟨1997252,[2],[2]⟩,
   ⟨1997253,[3],[4]⟩,
   ⟨1997254,[0],[4]⟩,
   ⟨1997256,[2],[2]⟩,
   ⟨1997257,[3, 7],[6, 7]⟩,
   ⟨1997258,[4, 8],[7, 8]⟩,
   ⟨1997308,[1],[2]⟩,
   ⟨1997309,[2],[2]⟩,
   ⟨1997310,[3],[4]⟩,
   ⟨1997332,[1],[2]⟩,
   ⟨1997333,[2],[2]⟩,
   ⟨1997334,[3],[4]⟩,
   ⟨1997336,[1],[2]⟩,
   ⟨1997337,[2],[4]⟩,
   ⟨1997338,[3],[4]⟩,
   ⟨1997348,[1],[2]⟩,
   ⟨1997349,[2],[4]⟩,
   ⟨1997350,[3],[4]⟩,
   ⟨1997362,[0],[4]⟩,
   ⟨1997364,[2],[2]⟩,
   ⟨1997372,[1],[2]⟩,
   ⟨1997373,[2],[4]⟩,
   ⟨1997374,[0],[4]⟩,
   ⟨1997376,[2],[2]⟩,
   ⟨1997377,[3, 6],[6, 7]⟩,
   ⟨1997378,[4, 7],[7, 8]⟩,
   ⟨1997394,[0],[4]⟩,
   ⟨1997396,[1],[2]⟩,
   ⟨1997397,[2],[4]⟩,
   ⟨1997398,[3],[4]⟩,
   ⟨1997400,[5, 6],[6, 7]⟩,
   ⟨1997401,[6, 7],[6, 7]⟩,
   ⟨1997416,[1],[2]⟩,
   ⟨1997417,[2],[2]⟩,
   ⟨1997418,[3],[4]⟩,
   ⟨1997434,[0],[4]⟩,
   ⟨1997436,[2],[2]⟩,
   ⟨1997446,[0],[4]⟩,
   ⟨1997448,[2],[2]⟩,
   ⟨1997466,[0],[4]⟩,
   ⟨1997468,[1],[2]⟩,
   ⟨1997469,[2],[4]⟩,
   ⟨1997470,[3],[4]⟩,
   ⟨1997472,[5, 6],[6, 7]⟩,
   ⟨1997473,[6, 7],[6, 7]⟩,
   ⟨1997474,[7, 8],[7, 8]⟩,
   ⟨1997482,[0],[4]⟩,
   ⟨1997484,[2],[2]⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap0 : ∀ n ∈ (packed[0]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1991482, 1991487, 1991491, 1991506, 1991526, 1991527, 1991535, 1991542, 1991559, 1991566, 1991575, 1991650, 1991670, 1991719, 1991734, 1991751, 1991790, 1991815, 1991854, 1991859, 1991875, 1991946, 1991959, 1991967, 1991974, 1991979, 1991995, 1992027] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1982999282423
  · exact H2PilotPrimes.p1983009239843
  · exact H2PilotPrimes.p1983017205797
  · exact H2PilotPrimes.p1983047078267
  · exact H2PilotPrimes.p1983086908577
  · exact H2PilotPrimes.p1983088900103
  · exact H2PilotPrimes.p1983104832347
  · exact H2PilotPrimes.p1983118773113
  · exact H2PilotPrimes.p1983152629463
  · exact H2PilotPrimes.p1983166570397
  · exact H2PilotPrimes.p1983184494527
  · exact H2PilotPrimes.p1983333865427
  · exact H2PilotPrimes.p1983373698617
  · exact H2PilotPrimes.p1983471291623
  · exact H2PilotPrimes.p1983501167513
  · exact H2PilotPrimes.p1983535027127
  · exact H2PilotPrimes.p1983612706157
  · exact H2PilotPrimes.p1983662501207
  · exact H2PilotPrimes.p1983740182733
  · exact H2PilotPrimes.p1983750142013
  · exact H2PilotPrimes.p1983782011877
  · exact H2PilotPrimes.p1983923437487
  · exact H2PilotPrimes.p1983949332863
  · exact H2PilotPrimes.p1983965268563
  · exact H2PilotPrimes.p1983979212353
  · exact H2PilotPrimes.p1983989172233
  · exact H2PilotPrimes.p1984021044017
  · exact H2PilotPrimes.p1984084788353
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C0 : (packed[0]?.getD ([], [])).2.all (checkRecord (packed[0]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex0 : ∀ u ∈ (packed[0]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap0 C0 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap1 : ∀ n ∈ (packed[1]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1992051, 1992054, 1992075, 1992087, 1992090, 1992094, 1992099, 1992111, 1992130, 1992147, 1992195, 1992207, 1992222, 1992262, 1992286, 1992307, 1992334, 1992339, 1992342, 1992366, 1992399, 1992414, 1992435, 1992439, 1992475, 1992490, 1992502, 1992510] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1984132597277
  · exact H2PilotPrimes.p1984138573433
  · exact H2PilotPrimes.p1984180406777
  · exact H2PilotPrimes.p1984204311743
  · exact H2PilotPrimes.p1984210288007
  · exact H2PilotPrimes.p1984218256373
  · exact H2PilotPrimes.p1984228216853
  · exact H2PilotPrimes.p1984252122107
  · exact H2PilotPrimes.p1984289972387
  · exact H2PilotPrimes.p1984323838733
  · exact H2PilotPrimes.p1984419462917
  · exact H2PilotPrimes.p1984443369323
  · exact H2PilotPrimes.p1984473252533
  · exact H2PilotPrimes.p1984552942193
  · exact H2PilotPrimes.p1984600756757
  · exact H2PilotPrimes.p1984642594973
  · exact H2PilotPrimes.p1984696387613
  · exact H2PilotPrimes.p1984706349293
  · exact H2PilotPrimes.p1984712326313
  · exact H2PilotPrimes.p1984760142797
  · exact H2PilotPrimes.p1984825891403
  · exact H2PilotPrimes.p1984855777493
  · exact H2PilotPrimes.p1984897618397
  · exact H2PilotPrimes.p1984905588143
  · exact H2PilotPrimes.p1984977316577
  · exact H2PilotPrimes.p1985007203807
  · exact H2PilotPrimes.p1985031113753
  · exact H2PilotPrimes.p1985047053797
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C1 : (packed[1]?.getD ([], [])).2.all (checkRecord (packed[1]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex1 : ∀ u ∈ (packed[1]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap1 C1 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap2 : ∀ n ∈ (packed[2]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1992510, 1992567, 1992591, 1992607, 1992631, 1992639, 1992651, 1992654, 1992687, 1992759, 1992771, 1992847, 1992870, 1992910, 1992955, 1992970, 1992975, 1992991, 1992999, 1993027, 1993030, 1993050, 1993114, 1993119, 1993155, 1993162, 1993170, 1993179] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1985047053797
  · exact H2PilotPrimes.p1985160628463
  · exact H2PilotPrimes.p1985208450347
  · exact H2PilotPrimes.p1985240331923
  · exact H2PilotPrimes.p1985288154767
  · exact H2PilotPrimes.p1985304095843
  · exact H2PilotPrimes.p1985328007577
  · exact H2PilotPrimes.p1985333985533
  · exact H2PilotPrimes.p1985399743643
  · exact H2PilotPrimes.p1985543219663
  · exact H2PilotPrimes.p1985567132837
  · exact H2PilotPrimes.p1985718586283
  · exact H2PilotPrimes.p1985764422017
  · exact H2PilotPrimes.p1985844137597
  · exact H2PilotPrimes.p1985933819537
  · exact H2PilotPrimes.p1985963713967
  · exact H2PilotPrimes.p1985973678827
  · exact H2PilotPrimes.p1986005566547
  · exact H2PilotPrimes.p1986021510503
  · exact H2PilotPrimes.p1986077314853
  · exact H2PilotPrimes.p1986083293937
  · exact H2PilotPrimes.p1986123154727
  · exact H2PilotPrimes.p1986250711943
  · exact H2PilotPrimes.p1986260677523
  · exact H2PilotPrimes.p1986332430437
  · exact H2PilotPrimes.p1986346382543
  · exact H2PilotPrimes.p1986362327867
  · exact H2PilotPrimes.p1986380266433
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C2 : (packed[2]?.getD ([], [])).2.all (checkRecord (packed[2]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex2 : ∀ u ∈ (packed[2]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap2 C2 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap3 : ∀ n ∈ (packed[3]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1993179, 1993246, 1993251, 1993342, 1993359, 1993366, 1993419, 1993446, 1993455, 1993459, 1993474, 1993495, 1993591, 1993626, 1993642, 1993714, 1993782, 1993786, 1993791, 1993815, 1993819, 1993830, 1993867, 1993906, 1993914, 1993935, 1993962, 1993975] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1986380266433
  · exact H2PilotPrimes.p1986513811637
  · exact H2PilotPrimes.p1986523777877
  · exact H2PilotPrimes.p1986705167813
  · exact H2PilotPrimes.p1986739054763
  · exact H2PilotPrimes.p1986753008297
  · exact H2PilotPrimes.p1986858658073
  · exact H2PilotPrimes.p1986912480737
  · exact H2PilotPrimes.p1986930421787
  · exact H2PilotPrimes.p1986938395613
  · exact H2PilotPrimes.p1986968297603
  · exact H2PilotPrimes.p1987010160767
  · exact H2PilotPrimes.p1987201540847
  · exact H2PilotPrimes.p1987271317127
  · exact H2PilotPrimes.p1987303215263
  · exact H2PilotPrimes.p1987446760043
  · exact H2PilotPrimes.p1987582334873
  · exact H2PilotPrimes.p1987590310007
  · exact H2PilotPrimes.p1987600278947
  · exact H2PilotPrimes.p1987648130207
  · exact H2PilotPrimes.p1987656105473
  · exact H2PilotPrimes.p1987678037537
  · exact H2PilotPrimes.p1987751809913
  · exact H2PilotPrimes.p1987829571467
  · exact H2PilotPrimes.p1987845522743
  · exact H2PilotPrimes.p1987887395147
  · exact H2PilotPrimes.p1987941231743
  · exact H2PilotPrimes.p1987967153327
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C3 : (packed[3]?.getD ([], [])).2.all (checkRecord (packed[3]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex3 : ∀ u ∈ (packed[3]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap3 C3 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap4 : ∀ n ∈ (packed[4]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1993975, 1993990, 1994026, 1994034, 1994050, 1994070, 1994091, 1994115, 1994134, 1994166, 1994187, 1994254, 1994262, 1994302, 1994307, 1994322, 1994331, 1994335, 1994355, 1994371, 1994374, 1994394, 1994427, 1994431, 1994490, 1994491, 1994506, 1994551] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1987967153327
  · exact H2PilotPrimes.p1987997063057
  · exact H2PilotPrimes.p1988068847327
  · exact H2PilotPrimes.p1988084799563
  · exact H2PilotPrimes.p1988116704227
  · exact H2PilotPrimes.p1988156585417
  · exact H2PilotPrimes.p1988198461097
  · exact H2PilotPrimes.p1988246319557
  · exact H2PilotPrimes.p1988284207913
  · exact H2PilotPrimes.p1988348020697
  · exact H2PilotPrimes.p1988389898393
  · exact H2PilotPrimes.p1988523511133
  · exact H2PilotPrimes.p1988539465193
  · exact H2PilotPrimes.p1988619236453
  · exact H2PilotPrimes.p1988629207973
  · exact H2PilotPrimes.p1988659122683
  · exact H2PilotPrimes.p1988677071617
  · exact H2PilotPrimes.p1988685048947
  · exact H2PilotPrimes.p1988724935837
  · exact H2PilotPrimes.p1988756845637
  · exact H2PilotPrimes.p1988762828753
  · exact H2PilotPrimes.p1988802716423
  · exact H2PilotPrimes.p1988868531953
  · exact H2PilotPrimes.p1988876509667
  · exact H2PilotPrimes.p1988994182807
  · exact H2PilotPrimes.p1988996177297
  · exact H2PilotPrimes.p1989026094767
  · exact H2PilotPrimes.p1989115848527
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C4 : (packed[4]?.getD ([], [])).2.all (checkRecord (packed[4]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex4 : ∀ u ∈ (packed[4]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap4 C4 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap5 : ∀ n ∈ (packed[5]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1994551, 1994587, 1994614, 1994619, 1994626, 1994691, 1994706, 1994710, 1994727, 1994734, 1994739, 1994767, 1994815, 1994875, 1994910, 1994919, 1994931, 1994947, 1994970, 1994982, 1995015, 1995022, 1995042, 1995070, 1995127, 1995187, 1995190] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1989115848527
  · exact H2PilotPrimes.p1989187652993
  · exact H2PilotPrimes.p1989241507193
  · exact H2PilotPrimes.p1989251480273
  · exact H2PilotPrimes.p1989265442627
  · exact H2PilotPrimes.p1989395095397
  · exact H2PilotPrimes.p1989425015867
  · exact H2PilotPrimes.p1989432994697
  · exact H2PilotPrimes.p1989466904903
  · exact H2PilotPrimes.p1989480868013
  · exact H2PilotPrimes.p1989490841693
  · exact H2PilotPrimes.p1989546694763
  · exact H2PilotPrimes.p1989642444707
  · exact H2PilotPrimes.p1989762135377
  · exact H2PilotPrimes.p1989831956597
  · exact H2PilotPrimes.p1989849910823
  · exact H2PilotPrimes.p1989873849917
  · exact H2PilotPrimes.p1989905768933
  · exact H2PilotPrimes.p1989951652967
  · exact H2PilotPrimes.p1989975592673
  · exact H2PilotPrimes.p1990041427607
  · exact H2PilotPrimes.p1990055392733
  · exact H2PilotPrimes.p1990095293363
  · exact H2PilotPrimes.p1990151154917
  · exact H2PilotPrimes.p1990264875503
  · exact H2PilotPrimes.p1990384584893
  · exact H2PilotPrimes.p1990390570457
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C5 : (packed[5]?.getD ([], [])).2.all (checkRecord (packed[5]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex5 : ∀ u ∈ (packed[5]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap5 C5 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap6 : ∀ n ∈ (packed[6]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1995195, 1995214, 1995222, 1995255, 1995274, 1995291, 1995310, 1995346, 1995354, 1995375, 1995379, 1995399, 1995406, 1995414, 1995495, 1995535, 1995559, 1995610, 1995651, 1995690, 1995699, 1995754, 1995766, 1995879, 1995882, 1995910, 1995919, 1995991, 1996030] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1990400546417
  · exact H2PilotPrimes.p1990438455293
  · exact H2PilotPrimes.p1990454417033
  · exact H2PilotPrimes.p1990520259887
  · exact H2PilotPrimes.p1990558169903
  · exact H2PilotPrimes.p1990592089697
  · exact H2PilotPrimes.p1990630000397
  · exact H2PilotPrimes.p1990701832187
  · exact H2PilotPrimes.p1990717794983
  · exact H2PilotPrimes.p1990759697627
  · exact H2PilotPrimes.p1990767679133
  · exact H2PilotPrimes.p1990807586903
  · exact H2PilotPrimes.p1990821554717
  · exact H2PilotPrimes.p1990837517993
  · exact H2PilotPrimes.p1990999149767
  · exact H2PilotPrimes.p1991078970347
  · exact H2PilotPrimes.p1991126863463
  · exact H2PilotPrimes.p1991228638247
  · exact H2PilotPrimes.p1991310459077
  · exact H2PilotPrimes.p1991388290207
  · exact H2PilotPrimes.p1991406251453
  · exact H2PilotPrimes.p1991516016383
  · exact H2PilotPrimes.p1991539965497
  · exact H2PilotPrimes.p1991765493383
  · exact H2PilotPrimes.p1991771481023
  · exact H2PilotPrimes.p1991827366097
  · exact H2PilotPrimes.p1991845329323
  · exact H2PilotPrimes.p1991989038047
  · exact H2PilotPrimes.p1992066882437
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C6 : (packed[6]?.getD ([], [])).2.all (checkRecord (packed[6]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex6 : ∀ u ∈ (packed[6]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap6 C6 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap7 : ∀ n ∈ (packed[7]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1996030, 1996047, 1996051, 1996102, 1996110, 1996114, 1996122, 1996134, 1996150, 1996155, 1996167, 1996174, 1996195, 1996215, 1996219, 1996251, 1996255, 1996291, 1996311, 1996351, 1996359, 1996399, 1996411, 1996422, 1996446, 1996462, 1996479] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1992066882437
  · exact H2PilotPrimes.p1992100815083
  · exact H2PilotPrimes.p1992108799277
  · exact H2PilotPrimes.p1992210599153
  · exact H2PilotPrimes.p1992226567997
  · exact H2PilotPrimes.p1992234552443
  · exact H2PilotPrimes.p1992250521383
  · exact H2PilotPrimes.p1992274474913
  · exact H2PilotPrimes.p1992306413177
  · exact H2PilotPrimes.p1992316393937
  · exact H2PilotPrimes.p1992340347863
  · exact H2PilotPrimes.p1992354321053
  · exact H2PilotPrimes.p1992396240917
  · exact H2PilotPrimes.p1992436165007
  · exact H2PilotPrimes.p1992444149873
  · exact H2PilotPrimes.p1992508029377
  · exact H2PilotPrimes.p1992516014387
  · exact H2PilotPrimes.p1992587880197
  · exact H2PilotPrimes.p1992627806207
  · exact H2PilotPrimes.p1992707659427
  · exact H2PilotPrimes.p1992723630263
  · exact H2PilotPrimes.p1992803485403
  · exact H2PilotPrimes.p1992827442257
  · exact H2PilotPrimes.p1992849402833
  · exact H2PilotPrimes.p1992897317237
  · exact H2PilotPrimes.p1992929260493
  · exact H2PilotPrimes.p1992963200483
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C7 : (packed[7]?.getD ([], [])).2.all (checkRecord (packed[7]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex7 : ∀ u ∈ (packed[7]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap7 C7 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap8 : ∀ n ∈ (packed[8]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1996530, 1996539, 1996566, 1996627, 1996630, 1996674, 1996699, 1996710, 1996734, 1996779, 1996791, 1996810, 1996830, 1996891, 1996915, 1996926, 1996939, 1996971, 1996986, 1996999, 1997010, 1997011, 1997014, 1997035, 1997055] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1993065022187
  · exact H2PilotPrimes.p1993082990993
  · exact H2PilotPrimes.p1993136897897
  · exact H2PilotPrimes.p1993258690253
  · exact H2PilotPrimes.p1993264680137
  · exact H2PilotPrimes.p1993352532803
  · exact H2PilotPrimes.p1993402449953
  · exact H2PilotPrimes.p1993424413697
  · exact H2PilotPrimes.p1993472335013
  · exact H2PilotPrimes.p1993562189033
  · exact H2PilotPrimes.p1993586150447
  · exact H2PilotPrimes.p1993624089647
  · exact H2PilotPrimes.p1993664026037
  · exact H2PilotPrimes.p1993785834497
  · exact H2PilotPrimes.p1993833760157
  · exact H2PilotPrimes.p1993855726277
  · exact H2PilotPrimes.p1993881686393
  · exact H2PilotPrimes.p1993945588937
  · exact H2PilotPrimes.p1993975543607
  · exact H2PilotPrimes.p1994001504503
  · exact H2PilotPrimes.p1994023471547
  · exact H2PilotPrimes.p1994025468557
  · exact H2PilotPrimes.p1994031459593
  · exact H2PilotPrimes.p1994073397097
  · exact H2PilotPrimes.p1994113337987
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C8 : (packed[8]?.getD ([], [])).2.all (checkRecord (packed[8]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex8 : ∀ u ∈ (packed[8]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap8 C8 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap9 : ∀ n ∈ (packed[9]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1997067, 1997071, 1997119, 1997122, 1997154, 1997191, 1997202, 1997226, 1997230, 1997242, 1997250, 1997254, 1997307, 1997331, 1997335, 1997347, 1997362, 1997371, 1997374, 1997394, 1997395, 1997415, 1997434, 1997446, 1997466, 1997467, 1997482] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1994137302713
  · exact H2PilotPrimes.p1994145290987
  · exact H2PilotPrimes.p1994241151523
  · exact H2PilotPrimes.p1994247142883
  · exact H2PilotPrimes.p1994311051283
  · exact H2PilotPrimes.p1994384946647
  · exact H2PilotPrimes.p1994406915803
  · exact H2PilotPrimes.p1994454848927
  · exact H2PilotPrimes.p1994462837837
  · exact H2PilotPrimes.p1994486804663
  · exact H2PilotPrimes.p1994502782627
  · exact H2PilotPrimes.p1994510771633
  · exact H2PilotPrimes.p1994616627473
  · exact H2PilotPrimes.p1994664563117
  · exact H2PilotPrimes.p1994672552447
  · exact H2PilotPrimes.p1994696520533
  · exact H2PilotPrimes.p1994726480843
  · exact H2PilotPrimes.p1994744457137
  · exact H2PilotPrimes.p1994750449253
  · exact H2PilotPrimes.p1994790396923
  · exact H2PilotPrimes.p1994792394317
  · exact H2PilotPrimes.p1994832342407
  · exact H2PilotPrimes.p1994870293463
  · exact H2PilotPrimes.p1994894262737
  · exact H2PilotPrimes.p1994934211847
  · exact H2PilotPrimes.p1994936209313
  · exact H2PilotPrimes.p1994966171423
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C9 : (packed[9]?.getD ([], [])).2.all (checkRecord (packed[9]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex9 : ∀ u ∈ (packed[9]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap9 C9 r hr v hv hs
private def blocks : List (List Nat) := packed.map (fun b => b.2.map WidthRecord.u)
private theorem allBlocks : blocks.Forall (fun ws => ∀ u ∈ ws, ∀ v, u ≤ v → Strict u v → False) := ⟨ex0, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8, ex9⟩
private theorem excludes : ∀ u ∈ blocks.flatten, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp hu
  exact List.forall_iff_forall_mem.mp allBlocks b hb u hm v hv hs
end H2PilotBlock002
namespace H2PilotBlock003
open H2Base H2Record
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private def packed : List (List Nat × List WidthRecord) := [
 ([1997490, 1997502, 1997539, 1997562, 1997571, 1997586, 1997587, 1997602, 1997607, 1997611, 1997619, 1997634, 1997635, 1997731, 1997739, 1997770, 1997791, 1997794, 1997806, 1997811, 1997814, 1997826, 1997830, 1997907, 1997911, 1997947],[⟨1997490,[0],[4]⟩,
   ⟨1997492,[2],[2]⟩,
   ⟨1997493,[3],[4]⟩,
   ⟨1997494,[4],[4]⟩,
   ⟨1997502,[0],[4]⟩,
   ⟨1997504,[2],[2]⟩,
   ⟨1997505,[3],[4]⟩,
   ⟨1997506,[4],[4]⟩,
   ⟨1997540,[1],[2]⟩,
   ⟨1997541,[2],[4]⟩,
   ⟨1997542,[3],[4]⟩,
   ⟨1997562,[0],[4]⟩,
   ⟨1997564,[2],[2]⟩,
   ⟨1997565,[3],[4]⟩,
   ⟨1997566,[4],[4]⟩,
   ⟨1997572,[1],[2]⟩,
   ⟨1997573,[2],[2]⟩,
   ⟨1997574,[3],[4]⟩,
   ⟨1997586,[0],[4]⟩,
   ⟨1997588,[1],[2]⟩,
   ⟨1997589,[2],[4]⟩,
   ⟨1997590,[3],[4]⟩,
   ⟨1997592,[5, 6],[6, 7]⟩,
   ⟨1997593,[6, 7],[6, 7]⟩,
   ⟨1997594,[7, 8],[7, 8]⟩,
   ⟨1997602,[0],[4]⟩,
   ⟨1997604,[2],[2]⟩,
   ⟨1997608,[1],[2]⟩,
   ⟨1997609,[2],[2]⟩,
   ⟨1997610,[3],[4]⟩,
   ⟨1997612,[1],[2]⟩,
   ⟨1997613,[2],[4]⟩,
   ⟨1997614,[3],[4]⟩,
   ⟨1997620,[1],[2]⟩,
   ⟨1997621,[2],[2]⟩,
   ⟨1997622,[3],[4]⟩,
   ⟨1997634,[0],[4]⟩,
   ⟨1997636,[1],[2]⟩,
   ⟨1997637,[2],[4]⟩,
   ⟨1997638,[3],[4]⟩,
   ⟨1997640,[5, 6],[6, 7]⟩,
   ⟨1997641,[6, 7],[6, 7]⟩,
   ⟨1997732,[1],[2]⟩,
   ⟨1997733,[2],[4]⟩,
   ⟨1997734,[3],[4]⟩,
   ⟨1997740,[1],[2]⟩,
   ⟨1997741,[2],[2]⟩,
   ⟨1997742,[3],[4]⟩,
   ⟨1997770,[0],[4]⟩,
   ⟨1997772,[2],[2]⟩,
   ⟨1997792,[1],[2]⟩,
   ⟨1997793,[2],[4]⟩,
   ⟨1997794,[0],[4]⟩,
   ⟨1997796,[2],[2]⟩,
   ⟨1997797,[3, 6],[6, 7]⟩,
   ⟨1997798,[4, 7],[7, 8]⟩,
   ⟨1997806,[0],[4]⟩,
   ⟨1997808,[2],[2]⟩,
   ⟨1997812,[1],[2]⟩,
   ⟨1997813,[2],[2]⟩,
   ⟨1997814,[0],[4]⟩,
   ⟨1997816,[2],[2]⟩,
   ⟨1997817,[3],[4]⟩,
   ⟨1997818,[4],[4]⟩,
   ⟨1997826,[0],[4]⟩,
   ⟨1997828,[2],[2]⟩,
   ⟨1997829,[3],[4]⟩,
   ⟨1997830,[0],[4]⟩,
   ⟨1997832,[2],[2]⟩,
   ⟨1997833,[3, 7],[6, 7]⟩,
   ⟨1997834,[4, 8],[7, 8]⟩,
   ⟨1997908,[1],[2]⟩,
   ⟨1997909,[2],[2]⟩,
   ⟨1997910,[3],[4]⟩,
   ⟨1997912,[1],[2]⟩,
   ⟨1997913,[2],[4]⟩,
   ⟨1997914,[3],[4]⟩,
   ⟨1997948,[1],[2]⟩,
   ⟨1997949,[2],[4]⟩,
   ⟨1997950,[3],[4]⟩]),
 ([1997955, 1998006, 1998034, 1998042, 1998066, 1998075, 1998115, 1998126, 1998130, 1998171, 1998210, 1998246, 1998250, 1998291, 1998319, 1998327, 1998330, 1998370, 1998382, 1998394, 1998399, 1998411, 1998414, 1998435, 1998462, 1998514],[⟨1997956,[1],[2]⟩,
   ⟨1997957,[2],[2]⟩,
   ⟨1997958,[3],[4]⟩,
   ⟨1998006,[0],[4]⟩,
   ⟨1998008,[2],[2]⟩,
   ⟨1998009,[3],[4]⟩,
   ⟨1998010,[4],[4]⟩,
   ⟨1998034,[0],[4]⟩,
   ⟨1998036,[2],[2]⟩,
   ⟨1998042,[0],[4]⟩,
   ⟨1998044,[2],[2]⟩,
   ⟨1998045,[3],[4]⟩,
   ⟨1998046,[4],[4]⟩,
   ⟨1998066,[0],[4]⟩,
   ⟨1998068,[2],[2]⟩,
   ⟨1998069,[3],[4]⟩,
   ⟨1998070,[4],[4]⟩,
   ⟨1998076,[1],[2]⟩,
   ⟨1998077,[2],[2]⟩,
   ⟨1998078,[3],[4]⟩,
   ⟨1998116,[1],[2]⟩,
   ⟨1998117,[2],[4]⟩,
   ⟨1998118,[3],[4]⟩,
   ⟨1998126,[0],[4]⟩,
   ⟨1998128,[2],[2]⟩,
   ⟨1998129,[3],[4]⟩,
   ⟨1998130,[0],[4]⟩,
   ⟨1998132,[2],[2]⟩,
   ⟨1998133,[3, 7],[6, 7]⟩,
   ⟨1998134,[4, 8],[7, 8]⟩,
   ⟨1998172,[1],[2]⟩,
   ⟨1998173,[2],[2]⟩,
   ⟨1998174,[3],[4]⟩,
   ⟨1998210,[0],[4]⟩,
   ⟨1998212,[2],[2]⟩,
   ⟨1998213,[3],[4]⟩,
   ⟨1998214,[4],[4]⟩,
   ⟨1998246,[0],[4]⟩,
   ⟨1998248,[2],[2]⟩,
   ⟨1998249,[3],[4]⟩,
   ⟨1998250,[0],[4]⟩,
   ⟨1998252,[2],[2]⟩,
   ⟨1998253,[3, 7],[6, 7]⟩,
   ⟨1998254,[4, 8],[7, 8]⟩,
   ⟨1998292,[1],[2]⟩,
   ⟨1998293,[2],[2]⟩,
   ⟨1998294,[3],[4]⟩,
   ⟨1998320,[1],[2]⟩,
   ⟨1998321,[2],[4]⟩,
   ⟨1998322,[3],[4]⟩,
   ⟨1998328,[1],[2]⟩,
   ⟨1998329,[2],[2]⟩,
   ⟨1998330,[0],[4]⟩,
   ⟨1998332,[2],[2]⟩,
   ⟨1998333,[3],[4]⟩,
   ⟨1998334,[4],[4]⟩,
   ⟨1998370,[0],[4]⟩,
   ⟨1998372,[2],[2]⟩,
   ⟨1998382,[0],[4]⟩,
   ⟨1998384,[2],[2]⟩,
   ⟨1998394,[0],[4]⟩,
   ⟨1998396,[2],[2]⟩,
   ⟨1998400,[1],[2]⟩,
   ⟨1998401,[2],[2]⟩,
   ⟨1998402,[3],[4]⟩,
   ⟨1998412,[1],[2]⟩,
   ⟨1998413,[2],[2]⟩,
   ⟨1998414,[0],[4]⟩,
   ⟨1998416,[2],[2]⟩,
   ⟨1998417,[3],[4]⟩,
   ⟨1998418,[4],[4]⟩,
   ⟨1998436,[1],[2]⟩,
   ⟨1998437,[2],[2]⟩,
   ⟨1998438,[3],[4]⟩,
   ⟨1998462,[0],[4]⟩,
   ⟨1998464,[2],[2]⟩,
   ⟨1998465,[3],[4]⟩,
   ⟨1998466,[4],[4]⟩,
   ⟨1998514,[0],[4]⟩,
   ⟨1998516,[2],[2]⟩]),
 ([1998534, 1998550, 1998570, 1998574, 1998606, 1998607, 1998627, 1998630, 1998655, 1998682, 1998690, 1998715, 1998726, 1998751, 1998762, 1998814, 1998831, 1998835, 1998850, 1998859, 1998874, 1998895, 1998930, 1998939, 1998946, 1998975, 1998979],[⟨1998534,[0],[4]⟩,
   ⟨1998536,[2],[2]⟩,
   ⟨1998537,[3],[4]⟩,
   ⟨1998538,[4],[4]⟩,
   ⟨1998550,[0],[4]⟩,
   ⟨1998552,[2],[2]⟩,
   ⟨1998570,[0],[4]⟩,
   ⟨1998572,[2],[2]⟩,
   ⟨1998573,[3],[4]⟩,
   ⟨1998574,[0],[4]⟩,
   ⟨1998576,[2],[2]⟩,
   ⟨1998577,[3, 7],[6, 7]⟩,
   ⟨1998578,[4, 8],[7, 8]⟩,
   ⟨1998606,[0],[4]⟩,
   ⟨1998608,[1],[2]⟩,
   ⟨1998609,[2],[4]⟩,
   ⟨1998610,[3],[4]⟩,
   ⟨1998612,[5, 6],[6, 7]⟩,
   ⟨1998613,[6, 7],[6, 7]⟩,
   ⟨1998614,[7, 8],[7, 8]⟩,
   ⟨1998628,[1],[2]⟩,
   ⟨1998629,[2],[2]⟩,
   ⟨1998630,[0],[4]⟩,
   ⟨1998632,[2],[2]⟩,
   ⟨1998633,[3],[4]⟩,
   ⟨1998634,[4],[4]⟩,
   ⟨1998656,[1],[2]⟩,
   ⟨1998657,[2],[4]⟩,
   ⟨1998658,[3],[4]⟩,
   ⟨1998682,[0],[4]⟩,
   ⟨1998684,[2],[2]⟩,
   ⟨1998690,[0],[4]⟩,
   ⟨1998692,[2],[2]⟩,
   ⟨1998693,[3],[4]⟩,
   ⟨1998694,[4],[4]⟩,
   ⟨1998716,[1],[2]⟩,
   ⟨1998717,[2],[4]⟩,
   ⟨1998718,[3],[4]⟩,
   ⟨1998726,[0],[4]⟩,
   ⟨1998728,[2],[2]⟩,
   ⟨1998729,[3],[4]⟩,
   ⟨1998730,[4],[4]⟩,
   ⟨1998752,[1],[2]⟩,
   ⟨1998753,[2],[4]⟩,
   ⟨1998754,[3],[4]⟩,
   ⟨1998762,[0],[4]⟩,
   ⟨1998764,[2],[2]⟩,
   ⟨1998765,[3],[4]⟩,
   ⟨1998766,[4],[4]⟩,
   ⟨1998814,[0],[4]⟩,
   ⟨1998816,[2],[2]⟩,
   ⟨1998832,[1],[2]⟩,
   ⟨1998833,[2],[2]⟩,
   ⟨1998834,[3],[4]⟩,
   ⟨1998836,[1],[2]⟩,
   ⟨1998837,[2],[4]⟩,
   ⟨1998838,[3],[4]⟩,
   ⟨1998850,[0],[4]⟩,
   ⟨1998852,[2],[2]⟩,
   ⟨1998860,[1],[2]⟩,
   ⟨1998861,[2],[4]⟩,
   ⟨1998862,[3],[4]⟩,
   ⟨1998874,[0],[4]⟩,
   ⟨1998876,[2],[2]⟩,
   ⟨1998896,[1],[2]⟩,
   ⟨1998897,[2],[4]⟩,
   ⟨1998898,[3],[4]⟩,
   ⟨1998930,[0],[4]⟩,
   ⟨1998932,[2],[2]⟩,
   ⟨1998933,[3],[4]⟩,
   ⟨1998934,[4],[4]⟩,
   ⟨1998940,[1],[2]⟩,
   ⟨1998941,[2],[2]⟩,
   ⟨1998942,[3],[4]⟩,
   ⟨1998946,[0],[4]⟩,
   ⟨1998948,[2],[2]⟩,
   ⟨1998976,[1],[2]⟩,
   ⟨1998977,[2],[2]⟩,
   ⟨1998978,[3],[4]⟩,
   ⟨1998980,[1],[2]⟩]),
 ([1998979, 1998994, 1999051, 1999071],[⟨1998981,[2],[4]⟩,
   ⟨1998982,[3],[4]⟩,
   ⟨1998994,[0],[4]⟩,
   ⟨1998996,[2],[2]⟩,
   ⟨1999052,[1],[2]⟩,
   ⟨1999053,[2],[4]⟩,
   ⟨1999054,[3],[4]⟩,
   ⟨1999072,[1],[2]⟩,
   ⟨1999073,[2],[2]⟩,
   ⟨1999074,[3],[4]⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap0 : ∀ n ∈ (packed[0]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1997490, 1997502, 1997539, 1997562, 1997571, 1997586, 1997587, 1997602, 1997607, 1997611, 1997619, 1997634, 1997635, 1997731, 1997739, 1997770, 1997791, 1997794, 1997806, 1997811, 1997814, 1997826, 1997830, 1997907, 1997911, 1997947] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1994982151307
  · exact H2PilotPrimes.p1995006121253
  · exact H2PilotPrimes.p1995080029493
  · exact H2PilotPrimes.p1995125973143
  · exact H2PilotPrimes.p1995143951237
  · exact H2PilotPrimes.p1995173914907
  · exact H2PilotPrimes.p1995175912493
  · exact H2PilotPrimes.p1995205876403
  · exact H2PilotPrimes.p1995215864423
  · exact H2PilotPrimes.p1995223854857
  · exact H2PilotPrimes.p1995239835773
  · exact H2PilotPrimes.p1995269800163
  · exact H2PilotPrimes.p1995271797797
  · exact H2PilotPrimes.p1995463575317
  · exact H2PilotPrimes.p1995479557193
  · exact H2PilotPrimes.p1995541487567
  · exact H2PilotPrimes.p1995583440947
  · exact H2PilotPrimes.p1995589434323
  · exact H2PilotPrimes.p1995613407917
  · exact H2PilotPrimes.p1995623396957
  · exact H2PilotPrimes.p1995629390393
  · exact H2PilotPrimes.p1995653364227
  · exact H2PilotPrimes.p1995661355537
  · exact H2PilotPrimes.p1995815191373
  · exact H2PilotPrimes.p1995823183007
  · exact H2PilotPrimes.p1995895108433
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C0 : (packed[0]?.getD ([], [])).2.all (checkRecord (packed[0]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex0 : ∀ u ∈ (packed[0]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap0 C0 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap1 : ∀ n ∈ (packed[1]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1997955, 1998006, 1998034, 1998042, 1998066, 1998075, 1998115, 1998126, 1998130, 1998171, 1998210, 1998246, 1998250, 1998291, 1998319, 1998327, 1998330, 1998370, 1998382, 1998394, 1998399, 1998411, 1998414, 1998435, 1998462, 1998514] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1995911092037
  · exact H2PilotPrimes.p1996012989017
  · exact H2PilotPrimes.p1996068933563
  · exact H2PilotPrimes.p1996084917863
  · exact H2PilotPrimes.p1996132871147
  · exact H2PilotPrimes.p1996150853777
  · exact H2PilotPrimes.p1996230777557
  · exact H2PilotPrimes.p1996252756877
  · exact H2PilotPrimes.p1996260749387
  · exact H2PilotPrimes.p1996342673537
  · exact H2PilotPrimes.p1996420602947
  · exact H2PilotPrimes.p1996492539137
  · exact H2PilotPrimes.p1996500532127
  · exact H2PilotPrimes.p1996582461197
  · exact H2PilotPrimes.p1996638413723
  · exact H2PilotPrimes.p1996654400303
  · exact H2PilotPrimes.p1996660395287
  · exact H2PilotPrimes.p1996740329267
  · exact H2PilotPrimes.p1996764309773
  · exact H2PilotPrimes.p1996788290423
  · exact H2PilotPrimes.p1996798282403
  · exact H2PilotPrimes.p1996822263257
  · exact H2PilotPrimes.p1996828258493
  · exact H2PilotPrimes.p1996870225397
  · exact H2PilotPrimes.p1996924183493
  · exact H2PilotPrimes.p1997028104843
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C1 : (packed[1]?.getD ([], [])).2.all (checkRecord (packed[1]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex1 : ∀ u ∈ (packed[1]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap1 C1 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap2 : ∀ n ∈ (packed[2]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1998534, 1998550, 1998570, 1998574, 1998606, 1998607, 1998627, 1998630, 1998655, 1998682, 1998690, 1998715, 1998726, 1998751, 1998762, 1998814, 1998831, 1998835, 1998850, 1998859, 1998874, 1998895, 1998930, 1998939, 1998946, 1998975, 1998979] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1997068075313
  · exact H2PilotPrimes.p1997100051977
  · exact H2PilotPrimes.p1997140023167
  · exact H2PilotPrimes.p1997148017453
  · exact H2PilotPrimes.p1997211972317
  · exact H2PilotPrimes.p1997213970923
  · exact H2PilotPrimes.p1997253943253
  · exact H2PilotPrimes.p1997259939137
  · exact H2PilotPrimes.p1997309905187
  · exact H2PilotPrimes.p1997363869223
  · exact H2PilotPrimes.p1997379858707
  · exact H2PilotPrimes.p1997429826257
  · exact H2PilotPrimes.p1997451812177
  · exact H2PilotPrimes.p1997501780627
  · exact H2PilotPrimes.p1997523766943
  · exact H2PilotPrimes.p1997627703893
  · exact H2PilotPrimes.p1997661683867
  · exact H2PilotPrimes.p1997669679197
  · exact H2PilotPrimes.p1997699661827
  · exact H2PilotPrimes.p1997717651513
  · exact H2PilotPrimes.p1997747634503
  · exact H2PilotPrimes.p1997789611067
  · exact H2PilotPrimes.p1997859572987
  · exact H2PilotPrimes.p1997877563393
  · exact H2PilotPrimes.p1997891555987
  · exact H2PilotPrimes.p1997949525827
  · exact H2PilotPrimes.p1997957521733
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C2 : (packed[2]?.getD ([], [])).2.all (checkRecord (packed[2]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex2 : ∀ u ∈ (packed[2]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap2 C2 r hr v hv hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap3 : ∀ n ∈ (packed[3]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1998979, 1998994, 1999051, 1999071] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1997957521733
  · exact H2PilotPrimes.p1997987506523
  · exact H2PilotPrimes.p1998101450777
  · exact H2PilotPrimes.p1998141431987
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C3 : (packed[3]?.getD ([], [])).2.all (checkRecord (packed[3]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex3 : ∀ u ∈ (packed[3]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap3 C3 r hr v hv hs
private def blocks : List (List Nat) := packed.map (fun b => b.2.map WidthRecord.u)
private theorem allBlocks : blocks.Forall (fun ws => ∀ u ∈ ws, ∀ v, u ≤ v → Strict u v → False) := ⟨ex0, ex1, ex2, ex3⟩
private theorem excludes : ∀ u ∈ blocks.flatten, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp hu
  exact List.forall_iff_forall_mem.mp allBlocks b hb u hm v hv hs
end H2PilotBlock003
namespace H2PilotExtra
open H2Base
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem ex1997020 {v : Nat} (hv : 1997020 ≤ v) (hs : Strict 1997020 v) : False := by
  apply H2Tail60.excludeAnchors (dist := [6, 9, 10, 21, 34]) (lens := [1, 3, 5, 8, 9, 11, 12, 15, 26]) (by decide) hv
  · intro d hd; simp only [List.mem_cons,List.not_mem_nil,or_false] at hd; omega
  · decide +kernel
  · decide +kernel
  · intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
  · intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact H2PilotPrimes.p1994031459593
    · exact H2PilotPrimes.p1994025468557
    · exact H2PilotPrimes.p1994023471547
    · exact H2PilotPrimes.p1994001504503
    · exact H2PilotPrimes.p1993975543607
  · exact hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem ex1997021 {v : Nat} (hv : 1997021 ≤ v) (hs : Strict 1997021 v) : False := by
  apply H2Tail60.excludeAnchors (dist := [7, 10, 11, 22, 35]) (lens := [1, 3, 5, 8, 9, 11, 12, 15, 26]) (by decide) hv
  · intro d hd; simp only [List.mem_cons,List.not_mem_nil,or_false] at hd; omega
  · decide +kernel
  · decide +kernel
  · intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
  · intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact H2PilotPrimes.p1994031459593
    · exact H2PilotPrimes.p1994025468557
    · exact H2PilotPrimes.p1994023471547
    · exact H2PilotPrimes.p1994001504503
    · exact H2PilotPrimes.p1993975543607
  · exact hs
private def widths : List Nat := [1997020, 1997021]
private theorem excludes : ∀ u ∈ widths, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  simp only [widths,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl
  · exact ex1997020 hv hs
  · exact ex1997021 hv hs
end H2PilotExtra
namespace H2Pilot
open H2Base H2Record
private def blocks : List (List Nat) := [H2PilotBlock000.blocks.flatten, H2PilotBlock001.blocks.flatten, H2PilotBlock002.blocks.flatten, H2PilotBlock003.blocks.flatten]
private theorem allBlocks : blocks.Forall (fun ws => ∀ u ∈ ws, ∀ v, u ≤ v → Strict u v → False) := ⟨H2PilotBlock000.excludes, H2PilotBlock001.excludes, H2PilotBlock002.excludes, H2PilotBlock003.excludes⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem parityRow : ([3,7,11,15,19,23,27,31,35,39,43,47,51,55,59] : List Nat).all (fun w => H2Tail60.rowPass oldLens w []) = true := by decide +kernel
private theorem excludeParity {u v : Nat} (hu : 85 ≤ u) (hv : u ≤ v) (hr : u % 4 = 3) (hs : Strict u v) : False := by
  have hm : u%60 ∈ ([3,7,11,15,19,23,27,31,35,39,43,47,51,55,59] : List Nat) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have hrow := List.all_eq_true.mp parityRow _ hm
  apply H2Tail60.excludeAnchors hu hv _ hrow (by simp) _ _ hs
  · intro d hd
    simp only [oldLens,List.mem_cons,List.not_mem_nil,or_false] at hd
    omega
  · simp
  · simp

private theorem excludes {u v : Nat} (hu : 1962009 ≤ u) (hv : u ≤ v) (hs : Strict u v)
  (h : u % 4 = 3 ∨ u ∈ blocks.flatten ∨ u ∈ H2PilotExtra.widths) : False := by
  rcases h with h | h | h
  · exact excludeParity (by omega) hv h hs
  · obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp h
    exact List.forall_iff_forall_mem.mp allBlocks b hb u hm v hv hs
  · exact H2PilotExtra.excludes u h v hv hs

end H2Pilot
private def Covered (u : Nat) : Prop := 1979841 ≤ u ∧ u ≤ 1999095 ∧ (u%4=3 ∨ u ∈ H2Pilot.blocks.flatten ∨ u ∈ H2PilotExtra.widths)
def H1 : Prop :=
  ∀ u v : Nat, 1979840 < u → u ≤ 1999095 → u ≤ v → ¬ Covered u →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (OMA.S_mo_388795.C (u - d + 1) u) (OMA.S_mo_388795.C (v - d + 1) v) < OMA.S_mo_388795.C (u + v - d + 1) (u + v) ∧
      OMA.S_mo_388795.C (u - d + 1) u < OMA.S_mo_388795.C (v + 1) (v + d)) →
    OMA.S_mo_388795.C 1 (u + v) ≤ OMA.S_mo_388795.C 1 u + OMA.S_mo_388795.C 1 v
def H2 : Prop :=
  ∀ u v : Nat, 1999095 < u → u < 2131124 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (OMA.S_mo_388795.C (u - d + 1) u) (OMA.S_mo_388795.C (v - d + 1) v) < OMA.S_mo_388795.C (u + v - d + 1) (u + v) ∧
      OMA.S_mo_388795.C (u - d + 1) u < OMA.S_mo_388795.C (v + 1) (v + d)) →
    OMA.S_mo_388795.C 1 (u + v) ≤ OMA.S_mo_388795.C 1 u + OMA.S_mo_388795.C 1 v
theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro left right u v low high huv wheelU wheelV strict
  classical
  by_cases h : Covered u
  · exact (H2Pilot.excludes (Nat.le_trans (by decide : 1962009 ≤ 1979841) h.1) huv strict h.2.2).elim
  · by_cases hlow : u ≤ 1999095
    · exact left u v low hlow huv (fun h => ‹¬ Covered u› h) wheelU wheelV strict
    · exact right u v (by omega) high huv wheelU wheelV strict
end OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
