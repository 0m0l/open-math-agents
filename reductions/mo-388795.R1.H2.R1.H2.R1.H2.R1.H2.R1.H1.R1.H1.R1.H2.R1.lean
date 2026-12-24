import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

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
private theorem p359 : Nat.Prime 359 := by norm_num
private theorem p367 : Nat.Prime 367 := by norm_num
private theorem p373 : Nat.Prime 373 := by norm_num
private theorem p379 : Nat.Prime 379 := by norm_num
private theorem p383 : Nat.Prime 383 := by norm_num
private theorem p389 : Nat.Prime 389 := by norm_num
private theorem p397 : Nat.Prime 397 := by norm_num
private theorem p401 : Nat.Prime 401 := by norm_num
private theorem p409 : Nat.Prime 409 := by norm_num
private theorem p419 : Nat.Prime 419 := by norm_num
private theorem p421 : Nat.Prime 421 := by norm_num
private theorem p431 : Nat.Prime 431 := by norm_num
private theorem p433 : Nat.Prime 433 := by norm_num
private theorem p443 : Nat.Prime 443 := by norm_num
private theorem p449 : Nat.Prime 449 := by norm_num
private theorem p457 : Nat.Prime 457 := by norm_num
private theorem p463 : Nat.Prime 463 := by norm_num
private theorem p467 : Nat.Prime 467 := by norm_num
private theorem p479 : Nat.Prime 479 := by norm_num
private theorem p487 : Nat.Prime 487 := by norm_num
private theorem p499 : Nat.Prime 499 := by norm_num
private theorem p503 : Nat.Prime 503 := by norm_num
private theorem p523 : Nat.Prime 523 := by norm_num
private theorem p541 : Nat.Prime 541 := by norm_num
private theorem p547 : Nat.Prime 547 := by norm_num
private theorem p557 : Nat.Prime 557 := by norm_num
private theorem p563 : Nat.Prime 563 := by norm_num
private theorem p569 : Nat.Prime 569 := by norm_num
private theorem p571 : Nat.Prime 571 := by norm_num
private theorem p577 : Nat.Prime 577 := by norm_num
private theorem p587 : Nat.Prime 587 := by norm_num
private theorem p593 : Nat.Prime 593 := by norm_num
private theorem p599 : Nat.Prime 599 := by norm_num
private theorem p601 : Nat.Prime 601 := by norm_num
private theorem p607 : Nat.Prime 607 := by norm_num
private theorem p613 : Nat.Prime 613 := by norm_num
private theorem p617 : Nat.Prime 617 := by norm_num
private theorem p619 : Nat.Prime 619 := by norm_num
private theorem p631 : Nat.Prime 631 := by norm_num
private theorem p641 : Nat.Prime 641 := by norm_num
private theorem p643 : Nat.Prime 643 := by norm_num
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
private theorem p787 : Nat.Prime 787 := by norm_num
private theorem p797 : Nat.Prime 797 := by norm_num
private theorem p809 : Nat.Prime 809 := by norm_num
private theorem p811 : Nat.Prime 811 := by norm_num
private theorem p821 : Nat.Prime 821 := by norm_num
private theorem p823 : Nat.Prime 823 := by norm_num
private theorem p829 : Nat.Prime 829 := by norm_num
private theorem p853 : Nat.Prime 853 := by norm_num
private theorem p857 : Nat.Prime 857 := by norm_num
private theorem p863 : Nat.Prime 863 := by norm_num
private theorem p877 : Nat.Prime 877 := by norm_num
private theorem p881 : Nat.Prime 881 := by norm_num
private theorem p883 : Nat.Prime 883 := by norm_num
private theorem p887 : Nat.Prime 887 := by norm_num
private theorem p907 : Nat.Prime 907 := by norm_num
private theorem p911 : Nat.Prime 911 := by norm_num
private theorem p919 : Nat.Prime 919 := by norm_num
private theorem p929 : Nat.Prime 929 := by norm_num
private theorem p937 : Nat.Prime 937 := by norm_num
private theorem p941 : Nat.Prime 941 := by norm_num
private theorem p947 : Nat.Prime 947 := by norm_num
private theorem p967 : Nat.Prime 967 := by norm_num
private theorem p971 : Nat.Prime 971 := by norm_num
private theorem p977 : Nat.Prime 977 := by norm_num
private theorem p983 : Nat.Prime 983 := by norm_num
private theorem p991 : Nat.Prime 991 := by norm_num
private theorem p1013 : Nat.Prime 1013 := by norm_num
private theorem p1019 : Nat.Prime 1019 := by norm_num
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
private theorem p1103 : Nat.Prime 1103 := by norm_num
private theorem p1109 : Nat.Prime 1109 := by norm_num
private theorem p1117 : Nat.Prime 1117 := by norm_num
private theorem p1123 : Nat.Prime 1123 := by norm_num
private theorem p1129 : Nat.Prime 1129 := by norm_num
private theorem p1151 : Nat.Prime 1151 := by norm_num
private theorem p1163 : Nat.Prime 1163 := by norm_num
private theorem p1171 : Nat.Prime 1171 := by norm_num
private theorem p1213 : Nat.Prime 1213 := by norm_num
private theorem p1223 : Nat.Prime 1223 := by norm_num
private theorem p1231 : Nat.Prime 1231 := by norm_num
private theorem p1249 : Nat.Prime 1249 := by norm_num
private theorem p1277 : Nat.Prime 1277 := by norm_num
private theorem p1283 : Nat.Prime 1283 := by norm_num
private theorem p1289 : Nat.Prime 1289 := by norm_num
private theorem p1297 : Nat.Prime 1297 := by norm_num
private theorem p1301 : Nat.Prime 1301 := by norm_num
private theorem p1303 : Nat.Prime 1303 := by norm_num
private theorem p1327 : Nat.Prime 1327 := by norm_num
private theorem p1361 : Nat.Prime 1361 := by norm_num
private theorem p1367 : Nat.Prime 1367 := by norm_num
private theorem p1373 : Nat.Prime 1373 := by norm_num
private theorem p1381 : Nat.Prime 1381 := by norm_num
private theorem p1409 : Nat.Prime 1409 := by norm_num
private theorem p1423 : Nat.Prime 1423 := by norm_num
private theorem p1427 : Nat.Prime 1427 := by norm_num
private theorem p1429 : Nat.Prime 1429 := by norm_num
private theorem p1433 : Nat.Prime 1433 := by norm_num
private theorem p1439 : Nat.Prime 1439 := by norm_num
private theorem p1453 : Nat.Prime 1453 := by norm_num
private theorem p1471 : Nat.Prime 1471 := by norm_num
private theorem p1481 : Nat.Prime 1481 := by norm_num
private theorem p1493 : Nat.Prime 1493 := by norm_num
private theorem p1499 : Nat.Prime 1499 := by norm_num
private theorem p1511 : Nat.Prime 1511 := by norm_num
private theorem p1523 : Nat.Prime 1523 := by norm_num
private theorem p1531 : Nat.Prime 1531 := by norm_num
private theorem p1543 : Nat.Prime 1543 := by norm_num
private theorem p1549 : Nat.Prime 1549 := by norm_num
private theorem p1567 : Nat.Prime 1567 := by norm_num
private theorem p1571 : Nat.Prime 1571 := by norm_num
private theorem p1579 : Nat.Prime 1579 := by norm_num
private theorem p1583 : Nat.Prime 1583 := by norm_num
private theorem p1597 : Nat.Prime 1597 := by norm_num
private theorem p1607 : Nat.Prime 1607 := by norm_num
private theorem p1621 : Nat.Prime 1621 := by norm_num
private theorem p1663 : Nat.Prime 1663 := by norm_num
private theorem p1667 : Nat.Prime 1667 := by norm_num
private theorem p1699 : Nat.Prime 1699 := by norm_num
private theorem p1709 : Nat.Prime 1709 := by norm_num
private theorem p1721 : Nat.Prime 1721 := by norm_num
private theorem p1733 : Nat.Prime 1733 := by norm_num
private theorem p1741 : Nat.Prime 1741 := by norm_num
private theorem p1747 : Nat.Prime 1747 := by norm_num
private theorem p1759 : Nat.Prime 1759 := by norm_num
private theorem p1783 : Nat.Prime 1783 := by norm_num
private theorem p1789 : Nat.Prime 1789 := by norm_num
private theorem p1801 : Nat.Prime 1801 := by norm_num
private theorem p1811 : Nat.Prime 1811 := by norm_num
private theorem p1823 : Nat.Prime 1823 := by norm_num
private theorem p1847 : Nat.Prime 1847 := by norm_num
private theorem p1867 : Nat.Prime 1867 := by norm_num
private theorem p1873 : Nat.Prime 1873 := by norm_num
private theorem p1901 : Nat.Prime 1901 := by norm_num
private theorem p1913 : Nat.Prime 1913 := by norm_num
private theorem p1949 : Nat.Prime 1949 := by norm_num
private theorem p1951 : Nat.Prime 1951 := by norm_num
private theorem p1973 : Nat.Prime 1973 := by norm_num
private theorem p1979 : Nat.Prime 1979 := by norm_num
private theorem p1987 : Nat.Prime 1987 := by norm_num
private theorem p1997 : Nat.Prime 1997 := by norm_num
private theorem p2003 : Nat.Prime 2003 := by norm_num
private theorem p2027 : Nat.Prime 2027 := by norm_num
private theorem p2029 : Nat.Prime 2029 := by norm_num
private theorem p2039 : Nat.Prime 2039 := by norm_num
private theorem p2053 : Nat.Prime 2053 := by norm_num
private theorem p2063 : Nat.Prime 2063 := by norm_num
private theorem p2069 : Nat.Prime 2069 := by norm_num
private theorem p2081 : Nat.Prime 2081 := by norm_num
private theorem p2099 : Nat.Prime 2099 := by norm_num
private theorem p2113 : Nat.Prime 2113 := by norm_num
private theorem p2129 : Nat.Prime 2129 := by norm_num
private theorem p2137 : Nat.Prime 2137 := by norm_num
private theorem p2141 : Nat.Prime 2141 := by norm_num
private theorem p2161 : Nat.Prime 2161 := by norm_num
private theorem p2207 : Nat.Prime 2207 := by norm_num
private theorem p2213 : Nat.Prime 2213 := by norm_num
private theorem p2281 : Nat.Prime 2281 := by norm_num
private theorem p2293 : Nat.Prime 2293 := by norm_num
private theorem p2309 : Nat.Prime 2309 := by norm_num
private theorem p2311 : Nat.Prime 2311 := by norm_num
private theorem p2333 : Nat.Prime 2333 := by norm_num
private theorem p2341 : Nat.Prime 2341 := by norm_num
private theorem p2357 : Nat.Prime 2357 := by norm_num
private theorem p2381 : Nat.Prime 2381 := by norm_num
private theorem p2389 : Nat.Prime 2389 := by norm_num
private theorem p2393 : Nat.Prime 2393 := by norm_num
private theorem p2411 : Nat.Prime 2411 := by norm_num
private theorem p2417 : Nat.Prime 2417 := by norm_num
private theorem p2423 : Nat.Prime 2423 := by norm_num
private theorem p2459 : Nat.Prime 2459 := by norm_num
private theorem p2473 : Nat.Prime 2473 := by norm_num
private theorem p2521 : Nat.Prime 2521 := by norm_num
private theorem p2531 : Nat.Prime 2531 := by norm_num
private theorem p2543 : Nat.Prime 2543 := by norm_num
private theorem p2579 : Nat.Prime 2579 := by norm_num
private theorem p2591 : Nat.Prime 2591 := by norm_num
private theorem p2633 : Nat.Prime 2633 := by norm_num
private theorem p2663 : Nat.Prime 2663 := by norm_num
private theorem p2671 : Nat.Prime 2671 := by norm_num
private theorem p2689 : Nat.Prime 2689 := by norm_num
private theorem p2707 : Nat.Prime 2707 := by norm_num
private theorem p2719 : Nat.Prime 2719 := by norm_num
private theorem p2731 : Nat.Prime 2731 := by norm_num
private theorem p2741 : Nat.Prime 2741 := by norm_num
private theorem p2749 : Nat.Prime 2749 := by norm_num
private theorem p2753 : Nat.Prime 2753 := by norm_num
private theorem p2767 : Nat.Prime 2767 := by norm_num
private theorem p2797 : Nat.Prime 2797 := by norm_num
private theorem p2801 : Nat.Prime 2801 := by norm_num
private theorem p2819 : Nat.Prime 2819 := by norm_num
private theorem p2833 : Nat.Prime 2833 := by norm_num
private theorem p2879 : Nat.Prime 2879 := by norm_num
private theorem p2903 : Nat.Prime 2903 := by norm_num
private theorem p2917 : Nat.Prime 2917 := by norm_num
private theorem p2939 : Nat.Prime 2939 := by norm_num
private theorem p2957 : Nat.Prime 2957 := by norm_num
private theorem p3019 : Nat.Prime 3019 := by norm_num
private theorem p3023 : Nat.Prime 3023 := by norm_num
private theorem p3041 : Nat.Prime 3041 := by norm_num
private theorem p3067 : Nat.Prime 3067 := by norm_num
private theorem p3089 : Nat.Prime 3089 := by norm_num
private theorem p3109 : Nat.Prime 3109 := by norm_num
private theorem p3137 : Nat.Prime 3137 := by norm_num
private theorem p3163 : Nat.Prime 3163 := by norm_num
private theorem p3167 : Nat.Prime 3167 := by norm_num
private theorem p3169 : Nat.Prime 3169 := by norm_num
private theorem p3187 : Nat.Prime 3187 := by norm_num
private theorem p3203 : Nat.Prime 3203 := by norm_num
private theorem p3217 : Nat.Prime 3217 := by norm_num
private theorem p3251 : Nat.Prime 3251 := by norm_num
private theorem p3259 : Nat.Prime 3259 := by norm_num
private theorem p3271 : Nat.Prime 3271 := by norm_num
private theorem p3301 : Nat.Prime 3301 := by norm_num
private theorem p3307 : Nat.Prime 3307 := by norm_num
private theorem p3313 : Nat.Prime 3313 := by norm_num
private theorem p3343 : Nat.Prime 3343 := by norm_num
private theorem p3347 : Nat.Prime 3347 := by norm_num
private theorem p3359 : Nat.Prime 3359 := by norm_num
private theorem p3373 : Nat.Prime 3373 := by norm_num
private theorem p3391 : Nat.Prime 3391 := by norm_num
private theorem p3413 : Nat.Prime 3413 := by norm_num
private theorem p3449 : Nat.Prime 3449 := by norm_num
private theorem p3457 : Nat.Prime 3457 := by norm_num
private theorem p3469 : Nat.Prime 3469 := by norm_num
private theorem p3511 : Nat.Prime 3511 := by norm_num
private theorem p3583 : Nat.Prime 3583 := by norm_num
private theorem p3593 : Nat.Prime 3593 := by norm_num
private theorem p3613 : Nat.Prime 3613 := by norm_num
private theorem p3617 : Nat.Prime 3617 := by norm_num
private theorem p3623 : Nat.Prime 3623 := by norm_num
private theorem p3637 : Nat.Prime 3637 := by norm_num
private theorem p3673 : Nat.Prime 3673 := by norm_num
private theorem p3677 : Nat.Prime 3677 := by norm_num
private theorem p3697 : Nat.Prime 3697 := by norm_num
private theorem p3739 : Nat.Prime 3739 := by norm_num
private theorem p3767 : Nat.Prime 3767 := by norm_num
private theorem p3793 : Nat.Prime 3793 := by norm_num
private theorem p3803 : Nat.Prime 3803 := by norm_num
private theorem p3823 : Nat.Prime 3823 := by norm_num
private theorem p3847 : Nat.Prime 3847 := by norm_num
private theorem p3851 : Nat.Prime 3851 := by norm_num
private theorem p3853 : Nat.Prime 3853 := by norm_num
private theorem p3917 : Nat.Prime 3917 := by norm_num
private theorem p3923 : Nat.Prime 3923 := by norm_num
private theorem p3929 : Nat.Prime 3929 := by norm_num
private theorem p3947 : Nat.Prime 3947 := by norm_num
private theorem p4013 : Nat.Prime 4013 := by norm_num
private theorem p4019 : Nat.Prime 4019 := by norm_num
private theorem p4051 : Nat.Prime 4051 := by norm_num
private theorem p4057 : Nat.Prime 4057 := by norm_num
private theorem p4073 : Nat.Prime 4073 := by norm_num
private theorem p4211 : Nat.Prime 4211 := by norm_num
private theorem p4217 : Nat.Prime 4217 := by norm_num
private theorem p4229 : Nat.Prime 4229 := by norm_num
private theorem p4241 : Nat.Prime 4241 := by norm_num
private theorem p4253 : Nat.Prime 4253 := by norm_num
private theorem p4271 : Nat.Prime 4271 := by norm_num
private theorem p4273 : Nat.Prime 4273 := by norm_num
private theorem p4327 : Nat.Prime 4327 := by norm_num
private theorem p4391 : Nat.Prime 4391 := by norm_num
private theorem p4397 : Nat.Prime 4397 := by norm_num
private theorem p4463 : Nat.Prime 4463 := by norm_num
private theorem p4513 : Nat.Prime 4513 := by norm_num
private theorem p4519 : Nat.Prime 4519 := by norm_num
private theorem p4523 : Nat.Prime 4523 := by norm_num
private theorem p4643 : Nat.Prime 4643 := by norm_num
private theorem p4657 : Nat.Prime 4657 := by norm_num
private theorem p4663 : Nat.Prime 4663 := by norm_num
private theorem p4679 : Nat.Prime 4679 := by norm_num
private theorem p4751 : Nat.Prime 4751 := by norm_num
private theorem p4759 : Nat.Prime 4759 := by norm_num
private theorem p4783 : Nat.Prime 4783 := by norm_num
private theorem p4787 : Nat.Prime 4787 := by norm_num
private theorem p4793 : Nat.Prime 4793 := by norm_num
private theorem p4799 : Nat.Prime 4799 := by norm_num
private theorem p4801 : Nat.Prime 4801 := by norm_num
private theorem p4817 : Nat.Prime 4817 := by norm_num
private theorem p4831 : Nat.Prime 4831 := by norm_num
private theorem p4933 : Nat.Prime 4933 := by norm_num
private theorem p4937 : Nat.Prime 4937 := by norm_num
private theorem p4951 : Nat.Prime 4951 := by norm_num
private theorem p4987 : Nat.Prime 4987 := by norm_num
private theorem p4993 : Nat.Prime 4993 := by norm_num
private theorem p5039 : Nat.Prime 5039 := pockCert 5039 2 [(229,1)] p229 (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 := pockCert 5081 2 [(127,1)] p127 (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 := pockCert 5209 11 [(2,3), (31,1)] ⟨p2, p31⟩ (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 := pockCert 5231 2 [(523,1)] p523 (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 := pockCert 5407 2 [(17,1), (53,1)] ⟨p17, p53⟩ (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 := pockCert 5573 2 [(199,1)] p199 (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 := pockCert 5639 2 [(2819,1)] p2819 (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 := pockCert 5693 2 [(1423,1)] p1423 (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 := pockCert 5807 2 [(2903,1)] p2903 (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 := pockCert 5849 2 [(17,1), (43,1)] ⟨p17, p43⟩ (by decide +kernel)
private theorem p5869 : Nat.Prime 5869 := pockCert 5869 2 [(163,1)] p163 (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 := pockCert 5879 2 [(2939,1)] p2939 (by decide +kernel)
private theorem p5903 : Nat.Prime 5903 := pockCert 5903 2 [(227,1)] p227 (by decide +kernel)
private theorem p5923 : Nat.Prime 5923 := pockCert 5923 2 [(3,2), (47,1)] ⟨p3, p47⟩ (by decide +kernel)
private theorem p6029 : Nat.Prime 6029 := pockCert 6029 2 [(137,1)] p137 (by decide +kernel)
private theorem p6047 : Nat.Prime 6047 := pockCert 6047 2 [(3023,1)] p3023 (by decide +kernel)
private theorem p6151 : Nat.Prime 6151 := pockCert 6151 2 [(5,2), (41,1)] ⟨p5, p41⟩ (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 := pockCert 6197 2 [(1549,1)] p1549 (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 := pockCert 6553 2 [(3,2), (13,1)] ⟨p3, p13⟩ (by decide +kernel)
private theorem p6637 : Nat.Prime 6637 := pockCert 6637 2 [(7,1), (79,1)] ⟨p7, p79⟩ (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 := pockCert 6719 2 [(3359,1)] p3359 (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 := pockCert 6761 2 [(13,2)] p13 (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 := pockCert 6899 2 [(3449,1)] p3449 (by decide +kernel)
private theorem p6907 : Nat.Prime 6907 := pockCert 6907 2 [(1151,1)] p1151 (by decide +kernel)
private theorem p6917 : Nat.Prime 6917 := pockCert 6917 2 [(13,1), (19,1)] ⟨p13, p19⟩ (by decide +kernel)
private theorem p6947 : Nat.Prime 6947 := pockCert 6947 2 [(151,1)] p151 (by decide +kernel)
private theorem p6961 : Nat.Prime 6961 := pockCert 6961 7 [(2,4), (29,1)] ⟨p2, p29⟩ (by decide +kernel)
private theorem p7177 : Nat.Prime 7177 := pockCert 7177 2 [(13,1), (23,1)] ⟨p13, p23⟩ (by decide +kernel)
private theorem p7457 : Nat.Prime 7457 := pockCert 7457 2 [(233,1)] p233 (by decide +kernel)
private theorem p7477 : Nat.Prime 7477 := pockCert 7477 2 [(89,1)] p89 (by decide +kernel)
private theorem p7547 : Nat.Prime 7547 := pockCert 7547 2 [(7,3)] p7 (by decide +kernel)
private theorem p7717 : Nat.Prime 7717 := pockCert 7717 2 [(643,1)] p643 (by decide +kernel)
private theorem p7853 : Nat.Prime 7853 := pockCert 7853 2 [(151,1)] p151 (by decide +kernel)
private theorem p7919 : Nat.Prime 7919 := pockCert 7919 2 [(107,1)] p107 (by decide +kernel)
private theorem p7949 : Nat.Prime 7949 := pockCert 7949 2 [(1987,1)] p1987 (by decide +kernel)
private theorem p8111 : Nat.Prime 8111 := pockCert 8111 2 [(811,1)] p811 (by decide +kernel)
private theorem p8117 : Nat.Prime 8117 := pockCert 8117 2 [(2029,1)] p2029 (by decide +kernel)
private theorem p8167 : Nat.Prime 8167 := pockCert 8167 2 [(1361,1)] p1361 (by decide +kernel)
private theorem p8291 : Nat.Prime 8291 := pockCert 8291 2 [(829,1)] p829 (by decide +kernel)
private theorem p8329 : Nat.Prime 8329 := pockCert 8329 2 [(347,1)] p347 (by decide +kernel)
private theorem p8423 : Nat.Prime 8423 := pockCert 8423 2 [(4211,1)] p4211 (by decide +kernel)
private theorem p8501 : Nat.Prime 8501 := pockCert 8501 3 [(5,3)] p5 (by decide +kernel)
private theorem p8669 : Nat.Prime 8669 := pockCert 8669 2 [(197,1)] p197 (by decide +kernel)
private theorem p8719 : Nat.Prime 8719 := pockCert 8719 2 [(1453,1)] p1453 (by decide +kernel)
private theorem p9433 : Nat.Prime 9433 := pockCert 9433 2 [(131,1)] p131 (by decide +kernel)
private theorem p9473 : Nat.Prime 9473 := pockCert 9473 3 [(2,8)] p2 (by decide +kernel)
private theorem p9521 : Nat.Prime 9521 := pockCert 9521 3 [(2,4), (17,1)] ⟨p2, p17⟩ (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 := pockCert 9587 2 [(4793,1)] p4793 (by decide +kernel)
private theorem p9967 : Nat.Prime 9967 := pockCert 9967 2 [(151,1)] p151 (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 := pockCert 10099 2 [(3,3), (17,1)] ⟨p3, p17⟩ (by decide +kernel)
private theorem p10151 : Nat.Prime 10151 := pockCert 10151 2 [(5,2), (29,1)] ⟨p5, p29⟩ (by decide +kernel)
private theorem p10333 : Nat.Prime 10333 := pockCert 10333 3 [(3,2), (41,1)] ⟨p3, p41⟩ (by decide +kernel)
private theorem p10357 : Nat.Prime 10357 := pockCert 10357 2 [(863,1)] p863 (by decide +kernel)
private theorem p10399 : Nat.Prime 10399 := pockCert 10399 2 [(1733,1)] p1733 (by decide +kernel)
private theorem p10867 : Nat.Prime 10867 := pockCert 10867 2 [(1811,1)] p1811 (by decide +kernel)
private theorem p11489 : Nat.Prime 11489 := pockCert 11489 2 [(359,1)] p359 (by decide +kernel)
private theorem p11491 : Nat.Prime 11491 := pockCert 11491 2 [(383,1)] p383 (by decide +kernel)
private theorem p11497 : Nat.Prime 11497 := pockCert 11497 2 [(479,1)] p479 (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 := pockCert 11699 2 [(5849,1)] p5849 (by decide +kernel)
private theorem p11831 : Nat.Prime 11831 := pockCert 11831 2 [(13,2)] p13 (by decide +kernel)
private theorem p11887 : Nat.Prime 11887 := pockCert 11887 2 [(283,1)] p283 (by decide +kernel)
private theorem p12049 : Nat.Prime 12049 := pockCert 12049 2 [(251,1)] p251 (by decide +kernel)
private theorem p12071 : Nat.Prime 12071 := pockCert 12071 2 [(17,1), (71,1)] ⟨p17, p71⟩ (by decide +kernel)
private theorem p12241 : Nat.Prime 12241 := pockCert 12241 7 [(2,4), (17,1)] ⟨p2, p17⟩ (by decide +kernel)
private theorem p12281 : Nat.Prime 12281 := pockCert 12281 2 [(307,1)] p307 (by decide +kernel)
private theorem p12379 : Nat.Prime 12379 := pockCert 12379 2 [(2063,1)] p2063 (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 := pockCert 12491 2 [(1249,1)] p1249 (by decide +kernel)
private theorem p12653 : Nat.Prime 12653 := pockCert 12653 2 [(3163,1)] p3163 (by decide +kernel)
private theorem p13229 : Nat.Prime 13229 := pockCert 13229 2 [(3307,1)] p3307 (by decide +kernel)
private theorem p13241 : Nat.Prime 13241 := pockCert 13241 2 [(331,1)] p331 (by decide +kernel)
private theorem p13799 : Nat.Prime 13799 := pockCert 13799 2 [(6899,1)] p6899 (by decide +kernel)
private theorem p13999 : Nat.Prime 13999 := pockCert 13999 2 [(2333,1)] p2333 (by decide +kernel)
private theorem p14081 : Nat.Prime 14081 := pockCert 14081 3 [(2,8)] p2 (by decide +kernel)
private theorem p14221 : Nat.Prime 14221 := pockCert 14221 2 [(3,2), (79,1)] ⟨p3, p79⟩ (by decide +kernel)
private theorem p14293 : Nat.Prime 14293 := pockCert 14293 2 [(397,1)] p397 (by decide +kernel)
private theorem p14411 : Nat.Prime 14411 := pockCert 14411 2 [(131,1)] p131 (by decide +kernel)
private theorem p14431 : Nat.Prime 14431 := pockCert 14431 2 [(13,1), (37,1)] ⟨p13, p37⟩ (by decide +kernel)
private theorem p14879 : Nat.Prime 14879 := pockCert 14879 2 [(173,1)] p173 (by decide +kernel)
private theorem p15173 : Nat.Prime 15173 := pockCert 15173 2 [(3793,1)] p3793 (by decide +kernel)
private theorem p15187 : Nat.Prime 15187 := pockCert 15187 2 [(2531,1)] p2531 (by decide +kernel)
private theorem p15643 : Nat.Prime 15643 := pockCert 15643 2 [(11,1), (79,1)] ⟨p11, p79⟩ (by decide +kernel)
private theorem p15737 : Nat.Prime 15737 := pockCert 15737 2 [(281,1)] p281 (by decide +kernel)
private theorem p15877 : Nat.Prime 15877 := pockCert 15877 3 [(3,4), (7,2)] ⟨p3, p7⟩ (by decide +kernel)
private theorem p15901 : Nat.Prime 15901 := pockCert 15901 2 [(5,2), (53,1)] ⟨p5, p53⟩ (by decide +kernel)
private theorem p15919 : Nat.Prime 15919 := pockCert 15919 2 [(379,1)] p379 (by decide +kernel)
private theorem p16223 : Nat.Prime 16223 := pockCert 16223 2 [(8111,1)] p8111 (by decide +kernel)
private theorem p16319 : Nat.Prime 16319 := pockCert 16319 2 [(199,1)] p199 (by decide +kernel)
private theorem p16417 : Nat.Prime 16417 := pockCert 16417 5 [(2,5), (3,3)] ⟨p2, p3⟩ (by decide +kernel)
private theorem p17837 : Nat.Prime 17837 := pockCert 17837 2 [(7,3)] p7 (by decide +kernel)
private theorem p18121 : Nat.Prime 18121 := pockCert 18121 2 [(151,1)] p151 (by decide +kernel)
private theorem p18131 : Nat.Prime 18131 := pockCert 18131 2 [(7,2), (37,1)] ⟨p7, p37⟩ (by decide +kernel)
private theorem p18199 : Nat.Prime 18199 := pockCert 18199 2 [(337,1)] p337 (by decide +kernel)
private theorem p18229 : Nat.Prime 18229 := pockCert 18229 2 [(7,2), (31,1)] ⟨p7, p31⟩ (by decide +kernel)
private theorem p18401 : Nat.Prime 18401 := pockCert 18401 3 [(2,5), (5,2)] ⟨p2, p5⟩ (by decide +kernel)
private theorem p18911 : Nat.Prime 18911 := pockCert 18911 2 [(31,1), (61,1)] ⟨p31, p61⟩ (by decide +kernel)
private theorem p18947 : Nat.Prime 18947 := pockCert 18947 2 [(9473,1)] p9473 (by decide +kernel)
private theorem p19069 : Nat.Prime 19069 := pockCert 19069 2 [(227,1)] p227 (by decide +kernel)
private theorem p19237 : Nat.Prime 19237 := pockCert 19237 2 [(229,1)] p229 (by decide +kernel)
private theorem p19391 : Nat.Prime 19391 := pockCert 19391 2 [(277,1)] p277 (by decide +kernel)
private theorem p19751 : Nat.Prime 19751 := pockCert 19751 2 [(5,3), (79,1)] ⟨p5, p79⟩ (by decide +kernel)
private theorem p19891 : Nat.Prime 19891 := pockCert 19891 2 [(13,1), (17,1)] ⟨p13, p17⟩ (by decide +kernel)
private theorem p19949 : Nat.Prime 19949 := pockCert 19949 2 [(4987,1)] p4987 (by decide +kernel)
private theorem p20051 : Nat.Prime 20051 := pockCert 20051 2 [(401,1)] p401 (by decide +kernel)
private theorem p20129 : Nat.Prime 20129 := pockCert 20129 3 [(2,5), (37,1)] ⟨p2, p37⟩ (by decide +kernel)
private theorem p20173 : Nat.Prime 20173 := pockCert 20173 2 [(41,2)] p41 (by decide +kernel)
private theorem p20231 : Nat.Prime 20231 := pockCert 20231 3 [(17,2)] p17 (by decide +kernel)
private theorem p20441 : Nat.Prime 20441 := pockCert 20441 3 [(2,3), (73,1)] ⟨p2, p73⟩ (by decide +kernel)
private theorem p20959 : Nat.Prime 20959 := pockCert 20959 2 [(499,1)] p499 (by decide +kernel)
private theorem p21193 : Nat.Prime 21193 := pockCert 21193 2 [(883,1)] p883 (by decide +kernel)
private theorem p21841 : Nat.Prime 21841 := pockCert 21841 11 [(2,4), (13,1)] ⟨p2, p13⟩ (by decide +kernel)
private theorem p21961 : Nat.Prime 21961 := pockCert 21961 2 [(3,2), (61,1)] ⟨p3, p61⟩ (by decide +kernel)
private theorem p22283 : Nat.Prime 22283 := pockCert 22283 2 [(857,1)] p857 (by decide +kernel)
private theorem p22303 : Nat.Prime 22303 := pockCert 22303 2 [(3,3), (59,1)] ⟨p3, p59⟩ (by decide +kernel)
private theorem p22541 : Nat.Prime 22541 := pockCert 22541 2 [(7,2), (23,1)] ⟨p7, p23⟩ (by decide +kernel)
private theorem p23339 : Nat.Prime 23339 := pockCert 23339 2 [(1667,1)] p1667 (by decide +kernel)
private theorem p23399 : Nat.Prime 23399 := pockCert 23399 2 [(11699,1)] p11699 (by decide +kernel)
private theorem p23971 : Nat.Prime 23971 := pockCert 23971 2 [(17,1), (47,1)] ⟨p17, p47⟩ (by decide +kernel)
private theorem p24281 : Nat.Prime 24281 := pockCert 24281 2 [(607,1)] p607 (by decide +kernel)
private theorem p25261 : Nat.Prime 25261 := pockCert 25261 2 [(421,1)] p421 (by decide +kernel)
private theorem p25339 : Nat.Prime 25339 := pockCert 25339 2 [(41,1), (103,1)] ⟨p41, p103⟩ (by decide +kernel)
private theorem p25439 : Nat.Prime 25439 := pockCert 25439 2 [(23,1), (79,1)] ⟨p23, p79⟩ (by decide +kernel)
private theorem p25447 : Nat.Prime 25447 := pockCert 25447 2 [(4241,1)] p4241 (by decide +kernel)
private theorem p25523 : Nat.Prime 25523 := pockCert 25523 2 [(1823,1)] p1823 (by decide +kernel)
private theorem p25609 : Nat.Prime 25609 := pockCert 25609 3 [(11,1), (97,1)] ⟨p11, p97⟩ (by decide +kernel)
private theorem p26833 : Nat.Prime 26833 := pockCert 26833 5 [(2,4), (43,1)] ⟨p2, p43⟩ (by decide +kernel)
private theorem p27481 : Nat.Prime 27481 := pockCert 27481 2 [(229,1)] p229 (by decide +kernel)
private theorem p27749 : Nat.Prime 27749 := pockCert 27749 2 [(991,1)] p991 (by decide +kernel)
private theorem p27779 : Nat.Prime 27779 := pockCert 27779 2 [(19,1), (43,1)] ⟨p19, p43⟩ (by decide +kernel)
private theorem p27847 : Nat.Prime 27847 := pockCert 27847 2 [(13,1), (17,1)] ⟨p13, p17⟩ (by decide +kernel)
private theorem p28351 : Nat.Prime 28351 := pockCert 28351 5 [(3,4), (5,2)] ⟨p3, p5⟩ (by decide +kernel)
private theorem p28723 : Nat.Prime 28723 := pockCert 28723 2 [(4787,1)] p4787 (by decide +kernel)
private theorem p29303 : Nat.Prime 29303 := pockCert 29303 2 [(7,2), (23,1)] ⟨p7, p23⟩ (by decide +kernel)
private theorem p29501 : Nat.Prime 29501 := pockCert 29501 2 [(5,3), (59,1)] ⟨p5, p59⟩ (by decide +kernel)
private theorem p30103 : Nat.Prime 30103 := pockCert 30103 2 [(29,1), (173,1)] ⟨p29, p173⟩ (by decide +kernel)
private theorem p30137 : Nat.Prime 30137 := pockCert 30137 2 [(3767,1)] p3767 (by decide +kernel)
private theorem p30517 : Nat.Prime 30517 := pockCert 30517 2 [(2543,1)] p2543 (by decide +kernel)
private theorem p30757 : Nat.Prime 30757 := pockCert 30757 2 [(233,1)] p233 (by decide +kernel)
private theorem p30869 : Nat.Prime 30869 := pockCert 30869 2 [(7717,1)] p7717 (by decide +kernel)
private theorem p30949 : Nat.Prime 30949 := pockCert 30949 2 [(2579,1)] p2579 (by decide +kernel)
private theorem p31123 : Nat.Prime 31123 := pockCert 31123 2 [(13,1), (19,1)] ⟨p13, p19⟩ (by decide +kernel)
private theorem p31231 : Nat.Prime 31231 := pockCert 31231 2 [(347,1)] p347 (by decide +kernel)
private theorem p31627 : Nat.Prime 31627 := pockCert 31627 2 [(251,1)] p251 (by decide +kernel)
private theorem p31699 : Nat.Prime 31699 := pockCert 31699 2 [(587,1)] p587 (by decide +kernel)
private theorem p31727 : Nat.Prime 31727 := pockCert 31727 2 [(547,1)] p547 (by decide +kernel)
private theorem p32783 : Nat.Prime 32783 := pockCert 32783 2 [(443,1)] p443 (by decide +kernel)
private theorem p32971 : Nat.Prime 32971 := pockCert 32971 2 [(7,1), (157,1)] ⟨p7, p157⟩ (by decide +kernel)
private theorem p33289 : Nat.Prime 33289 := pockCert 33289 2 [(19,1), (73,1)] ⟨p19, p73⟩ (by decide +kernel)
private theorem p33317 : Nat.Prime 33317 := pockCert 33317 2 [(8329,1)] p8329 (by decide +kernel)
private theorem p33713 : Nat.Prime 33713 := pockCert 33713 2 [(7,2), (43,1)] ⟨p7, p43⟩ (by decide +kernel)
private theorem p33797 : Nat.Prime 33797 := pockCert 33797 3 [(17,1), (71,1)] ⟨p17, p71⟩ (by decide +kernel)
private theorem p34337 : Nat.Prime 34337 := pockCert 34337 3 [(2,5), (37,1)] ⟨p2, p37⟩ (by decide +kernel)
private theorem p34483 : Nat.Prime 34483 := pockCert 34483 2 [(821,1)] p821 (by decide +kernel)
private theorem p35569 : Nat.Prime 35569 := pockCert 35569 11 [(2,4), (19,1)] ⟨p2, p19⟩ (by decide +kernel)
private theorem p35831 : Nat.Prime 35831 := pockCert 35831 2 [(3583,1)] p3583 (by decide +kernel)
private theorem p35933 : Nat.Prime 35933 := pockCert 35933 2 [(691,1)] p691 (by decide +kernel)
private theorem p36709 : Nat.Prime 36709 := pockCert 36709 2 [(19,1), (23,1)] ⟨p19, p23⟩ (by decide +kernel)
private theorem p36791 : Nat.Prime 36791 := pockCert 36791 2 [(283,1)] p283 (by decide +kernel)
private theorem p37253 : Nat.Prime 37253 := pockCert 37253 2 [(67,1), (139,1)] ⟨p67, p139⟩ (by decide +kernel)
private theorem p37409 : Nat.Prime 37409 := pockCert 37409 3 [(2,5), (167,1)] ⟨p2, p167⟩ (by decide +kernel)
private theorem p38557 : Nat.Prime 38557 := pockCert 38557 2 [(3,4), (17,1)] ⟨p3, p17⟩ (by decide +kernel)
private theorem p39623 : Nat.Prime 39623 := pockCert 39623 2 [(1801,1)] p1801 (by decide +kernel)
private theorem p40357 : Nat.Prime 40357 := pockCert 40357 2 [(19,1), (59,1)] ⟨p19, p59⟩ (by decide +kernel)
private theorem p40927 : Nat.Prime 40927 := pockCert 40927 2 [(359,1)] p359 (by decide +kernel)
private theorem p41161 : Nat.Prime 41161 := pockCert 41161 3 [(7,3)] p7 (by decide +kernel)
private theorem p41617 : Nat.Prime 41617 := pockCert 41617 2 [(17,2)] p17 (by decide +kernel)
private theorem p42701 : Nat.Prime 42701 := pockCert 42701 3 [(5,2), (61,1)] ⟨p5, p61⟩ (by decide +kernel)
private theorem p42751 : Nat.Prime 42751 := pockCert 42751 2 [(5,3), (19,1)] ⟨p5, p19⟩ (by decide +kernel)
private theorem p42821 : Nat.Prime 42821 := pockCert 42821 2 [(2141,1)] p2141 (by decide +kernel)
private theorem p43649 : Nat.Prime 43649 := pockCert 43649 3 [(2,7), (31,1)] ⟨p2, p31⟩ (by decide +kernel)
private theorem p44089 : Nat.Prime 44089 := pockCert 44089 2 [(11,1), (167,1)] ⟨p11, p167⟩ (by decide +kernel)
private theorem p44651 : Nat.Prime 44651 := pockCert 44651 2 [(5,2), (47,1)] ⟨p5, p47⟩ (by decide +kernel)
private theorem p46867 : Nat.Prime 46867 := pockCert 46867 2 [(73,1), (107,1)] ⟨p73, p107⟩ (by decide +kernel)
private theorem p47951 : Nat.Prime 47951 := pockCert 47951 2 [(5,2), (137,1)] ⟨p5, p137⟩ (by decide +kernel)
private theorem p48281 : Nat.Prime 48281 := pockCert 48281 2 [(17,1), (71,1)] ⟨p17, p71⟩ (by decide +kernel)
private theorem p48563 : Nat.Prime 48563 := pockCert 48563 2 [(24281,1)] p24281 (by decide +kernel)
private theorem p48661 : Nat.Prime 48661 := pockCert 48661 2 [(811,1)] p811 (by decide +kernel)
private theorem p49003 : Nat.Prime 49003 := pockCert 49003 2 [(8167,1)] p8167 (by decide +kernel)
private theorem p49277 : Nat.Prime 49277 := pockCert 49277 2 [(97,1), (127,1)] ⟨p97, p127⟩ (by decide +kernel)
private theorem p50777 : Nat.Prime 50777 := pockCert 50777 2 [(577,1)] p577 (by decide +kernel)
private theorem p51047 : Nat.Prime 51047 := pockCert 51047 2 [(25523,1)] p25523 (by decide +kernel)
private theorem p53617 : Nat.Prime 53617 := pockCert 53617 2 [(1117,1)] p1117 (by decide +kernel)
private theorem p54181 : Nat.Prime 54181 := pockCert 54181 2 [(3,2), (43,1)] ⟨p3, p43⟩ (by decide +kernel)
private theorem p54499 : Nat.Prime 54499 := pockCert 54499 2 [(293,1)] p293 (by decide +kernel)
private theorem p54539 : Nat.Prime 54539 := pockCert 54539 2 [(37,1), (67,1)] ⟨p37, p67⟩ (by decide +kernel)
private theorem p55997 : Nat.Prime 55997 := pockCert 55997 2 [(13999,1)] p13999 (by decide +kernel)
private theorem p56299 : Nat.Prime 56299 := pockCert 56299 2 [(853,1)] p853 (by decide +kernel)
private theorem p56599 : Nat.Prime 56599 := pockCert 56599 2 [(9433,1)] p9433 (by decide +kernel)
private theorem p57793 : Nat.Prime 57793 := pockCert 57793 5 [(2,6), (43,1)] ⟨p2, p43⟩ (by decide +kernel)
private theorem p58631 : Nat.Prime 58631 := pockCert 58631 2 [(13,1), (41,1)] ⟨p13, p41⟩ (by decide +kernel)
private theorem p60901 : Nat.Prime 60901 := pockCert 60901 2 [(5,2), (29,1)] ⟨p5, p29⟩ (by decide +kernel)
private theorem p61469 : Nat.Prime 61469 := pockCert 61469 2 [(11,2), (127,1)] ⟨p11, p127⟩ (by decide +kernel)
private theorem p61861 : Nat.Prime 61861 := pockCert 61861 2 [(1031,1)] p1031 (by decide +kernel)
private theorem p62801 : Nat.Prime 62801 := pockCert 62801 2 [(5,2), (157,1)] ⟨p5, p157⟩ (by decide +kernel)
private theorem p63499 : Nat.Prime 63499 := pockCert 63499 2 [(557,1)] p557 (by decide +kernel)
private theorem p63853 : Nat.Prime 63853 := pockCert 63853 2 [(313,1)] p313 (by decide +kernel)
private theorem p64937 : Nat.Prime 64937 := pockCert 64937 2 [(8117,1)] p8117 (by decide +kernel)
private theorem p65027 : Nat.Prime 65027 := pockCert 65027 2 [(41,1), (61,1)] ⟨p41, p61⟩ (by decide +kernel)
private theorem p65407 : Nat.Prime 65407 := pockCert 65407 2 [(991,1)] p991 (by decide +kernel)
private theorem p67993 : Nat.Prime 67993 := pockCert 67993 2 [(2833,1)] p2833 (by decide +kernel)
private theorem p68699 : Nat.Prime 68699 := pockCert 68699 2 [(701,1)] p701 (by decide +kernel)
private theorem p71843 : Nat.Prime 71843 := pockCert 71843 2 [(2113,1)] p2113 (by decide +kernel)
private theorem p72559 : Nat.Prime 72559 := pockCert 72559 2 [(29,1), (139,1)] ⟨p29, p139⟩ (by decide +kernel)
private theorem p72797 : Nat.Prime 72797 := pockCert 72797 2 [(18199,1)] p18199 (by decide +kernel)
private theorem p73243 : Nat.Prime 73243 := pockCert 73243 2 [(313,1)] p313 (by decide +kernel)
private theorem p73361 : Nat.Prime 73361 := pockCert 73361 6 [(2,4), (131,1)] ⟨p2, p131⟩ (by decide +kernel)
private theorem p73583 : Nat.Prime 73583 := pockCert 73583 2 [(36791,1)] p36791 (by decide +kernel)
private theorem p74797 : Nat.Prime 74797 := pockCert 74797 2 [(23,1), (271,1)] ⟨p23, p271⟩ (by decide +kernel)
private theorem p75209 : Nat.Prime 75209 := pockCert 75209 2 [(17,1), (79,1)] ⟨p17, p79⟩ (by decide +kernel)
private theorem p75709 : Nat.Prime 75709 := pockCert 75709 2 [(701,1)] p701 (by decide +kernel)
private theorem p75913 : Nat.Prime 75913 := pockCert 75913 2 [(3163,1)] p3163 (by decide +kernel)
private theorem p76231 : Nat.Prime 76231 := pockCert 76231 2 [(3,2), (11,2)] ⟨p3, p11⟩ (by decide +kernel)
private theorem p77617 : Nat.Prime 77617 := pockCert 77617 10 [(2,4), (7,2)] ⟨p2, p7⟩ (by decide +kernel)
private theorem p78101 : Nat.Prime 78101 := pockCert 78101 2 [(5,2), (71,1)] ⟨p5, p71⟩ (by decide +kernel)
private theorem p78941 : Nat.Prime 78941 := pockCert 78941 2 [(3947,1)] p3947 (by decide +kernel)
private theorem p78977 : Nat.Prime 78977 := pockCert 78977 2 [(617,1)] p617 (by decide +kernel)
private theorem p81967 : Nat.Prime 81967 := pockCert 81967 2 [(719,1)] p719 (by decide +kernel)
private theorem p84137 : Nat.Prime 84137 := pockCert 84137 2 [(809,1)] p809 (by decide +kernel)
private theorem p85021 : Nat.Prime 85021 := pockCert 85021 2 [(13,1), (109,1)] ⟨p13, p109⟩ (by decide +kernel)
private theorem p85843 : Nat.Prime 85843 := pockCert 85843 2 [(19,1), (251,1)] ⟨p19, p251⟩ (by decide +kernel)
private theorem p85999 : Nat.Prime 85999 := pockCert 85999 2 [(1303,1)] p1303 (by decide +kernel)
private theorem p87299 : Nat.Prime 87299 := pockCert 87299 2 [(43649,1)] p43649 (by decide +kernel)
private theorem p89153 : Nat.Prime 89153 := pockCert 89153 3 [(2,6), (199,1)] ⟨p2, p199⟩ (by decide +kernel)
private theorem p89303 : Nat.Prime 89303 := pockCert 89303 2 [(44651,1)] p44651 (by decide +kernel)
private theorem p94063 : Nat.Prime 94063 := pockCert 94063 2 [(61,1), (257,1)] ⟨p61, p257⟩ (by decide +kernel)
private theorem p94811 : Nat.Prime 94811 := pockCert 94811 2 [(499,1)] p499 (by decide +kernel)
private theorem p95063 : Nat.Prime 95063 := pockCert 95063 2 [(29,1), (149,1)] ⟨p29, p149⟩ (by decide +kernel)
private theorem p95617 : Nat.Prime 95617 := pockCert 95617 5 [(2,7), (83,1)] ⟨p2, p83⟩ (by decide +kernel)
private theorem p95873 : Nat.Prime 95873 := pockCert 95873 3 [(2,7), (107,1)] ⟨p2, p107⟩ (by decide +kernel)
private theorem p96097 : Nat.Prime 96097 := pockCert 96097 5 [(2,5), (13,1)] ⟨p2, p13⟩ (by decide +kernel)
private theorem p97127 : Nat.Prime 97127 := pockCert 97127 2 [(48563,1)] p48563 (by decide +kernel)
private theorem p97841 : Nat.Prime 97841 := pockCert 97841 2 [(1223,1)] p1223 (by decide +kernel)
private theorem p97967 : Nat.Prime 97967 := pockCert 97967 2 [(61,1), (73,1)] ⟨p61, p73⟩ (by decide +kernel)
private theorem p98299 : Nat.Prime 98299 := pockCert 98299 2 [(43,1), (127,1)] ⟨p43, p127⟩ (by decide +kernel)
private theorem p98323 : Nat.Prime 98323 := pockCert 98323 2 [(2341,1)] p2341 (by decide +kernel)
private theorem p98459 : Nat.Prime 98459 := pockCert 98459 2 [(2591,1)] p2591 (by decide +kernel)
private theorem p98939 : Nat.Prime 98939 := pockCert 98939 2 [(37,1), (191,1)] ⟨p37, p191⟩ (by decide +kernel)
private theorem p101789 : Nat.Prime 101789 := pockCert 101789 2 [(25447,1)] p25447 (by decide +kernel)
private theorem p104869 : Nat.Prime 104869 := pockCert 104869 2 [(971,1)] p971 (by decide +kernel)
private theorem p105619 : Nat.Prime 105619 := pockCert 105619 2 [(607,1)] p607 (by decide +kernel)
private theorem p106543 : Nat.Prime 106543 := pockCert 106543 2 [(1973,1)] p1973 (by decide +kernel)
private theorem p106859 : Nat.Prime 106859 := pockCert 106859 2 [(23,2)] p23 (by decide +kernel)
private theorem p107123 : Nat.Prime 107123 := pockCert 107123 2 [(2819,1)] p2819 (by decide +kernel)
private theorem p109961 : Nat.Prime 109961 := pockCert 109961 2 [(2749,1)] p2749 (by decide +kernel)
private theorem p112603 : Nat.Prime 112603 := pockCert 112603 2 [(383,1)] p383 (by decide +kernel)
private theorem p113093 : Nat.Prime 113093 := pockCert 113093 2 [(577,1)] p577 (by decide +kernel)
private theorem p114199 : Nat.Prime 114199 := pockCert 114199 2 [(2719,1)] p2719 (by decide +kernel)
private theorem p114973 : Nat.Prime 114973 := pockCert 114973 2 [(13,1), (67,1)] ⟨p13, p67⟩ (by decide +kernel)
private theorem p115343 : Nat.Prime 115343 := pockCert 115343 2 [(571,1)] p571 (by decide +kernel)
private theorem p116483 : Nat.Prime 116483 := pockCert 116483 2 [(419,1)] p419 (by decide +kernel)
private theorem p116747 : Nat.Prime 116747 := pockCert 116747 2 [(31,1), (269,1)] ⟨p31, p269⟩ (by decide +kernel)
private theorem p117437 : Nat.Prime 117437 := pockCert 117437 2 [(17,1), (157,1)] ⟨p17, p157⟩ (by decide +kernel)
private theorem p118661 : Nat.Prime 118661 := pockCert 118661 2 [(349,1)] p349 (by decide +kernel)
private theorem p118709 : Nat.Prime 118709 := pockCert 118709 2 [(503,1)] p503 (by decide +kernel)
private theorem p119033 : Nat.Prime 119033 := pockCert 119033 2 [(14879,1)] p14879 (by decide +kernel)
private theorem p119039 : Nat.Prime 119039 := pockCert 119039 2 [(1123,1)] p1123 (by decide +kernel)
private theorem p120413 : Nat.Prime 120413 := pockCert 120413 2 [(30103,1)] p30103 (by decide +kernel)
private theorem p120823 : Nat.Prime 120823 := pockCert 120823 2 [(1549,1)] p1549 (by decide +kernel)
private theorem p123031 : Nat.Prime 123031 := pockCert 123031 2 [(1367,1)] p1367 (by decide +kernel)
private theorem p125897 : Nat.Prime 125897 := pockCert 125897 2 [(15737,1)] p15737 (by decide +kernel)
private theorem p127541 : Nat.Prime 127541 := pockCert 127541 2 [(911,1)] p911 (by decide +kernel)
private theorem p128203 : Nat.Prime 128203 := pockCert 128203 2 [(929,1)] p929 (by decide +kernel)
private theorem p129193 : Nat.Prime 129193 := pockCert 129193 2 [(769,1)] p769 (by decide +kernel)
private theorem p136999 : Nat.Prime 136999 := pockCert 136999 2 [(43,1), (59,1)] ⟨p43, p59⟩ (by decide +kernel)
private theorem p137933 : Nat.Prime 137933 := pockCert 137933 2 [(34483,1)] p34483 (by decide +kernel)
private theorem p145441 : Nat.Prime 145441 := pockCert 145441 11 [(2,5), (101,1)] ⟨p2, p101⟩ (by decide +kernel)
private theorem p145637 : Nat.Prime 145637 := pockCert 145637 2 [(1583,1)] p1583 (by decide +kernel)
private theorem p148517 : Nat.Prime 148517 := pockCert 148517 2 [(107,1), (347,1)] ⟨p107, p347⟩ (by decide +kernel)
private theorem p149767 : Nat.Prime 149767 := pockCert 149767 2 [(109,1), (229,1)] ⟨p109, p229⟩ (by decide +kernel)
private theorem p150067 : Nat.Prime 150067 := pockCert 150067 2 [(397,1)] p397 (by decide +kernel)
private theorem p151279 : Nat.Prime 151279 := pockCert 151279 2 [(1327,1)] p1327 (by decide +kernel)
private theorem p151289 : Nat.Prime 151289 := pockCert 151289 2 [(18911,1)] p18911 (by decide +kernel)
private theorem p151561 : Nat.Prime 151561 := pockCert 151561 2 [(421,1)] p421 (by decide +kernel)
private theorem p157739 : Nat.Prime 157739 := pockCert 157739 2 [(593,1)] p593 (by decide +kernel)
private theorem p157999 : Nat.Prime 157999 := pockCert 157999 2 [(1549,1)] p1549 (by decide +kernel)
private theorem p162007 : Nat.Prime 162007 := pockCert 162007 2 [(31,1), (67,1)] ⟨p31, p67⟩ (by decide +kernel)
private theorem p162079 : Nat.Prime 162079 := pockCert 162079 2 [(17,1), (227,1)] ⟨p17, p227⟩ (by decide +kernel)
private theorem p165379 : Nat.Prime 165379 := pockCert 165379 2 [(641,1)] p641 (by decide +kernel)
private theorem p171131 : Nat.Prime 171131 := pockCert 171131 2 [(109,1), (157,1)] ⟨p109, p157⟩ (by decide +kernel)
private theorem p172259 : Nat.Prime 172259 := pockCert 172259 2 [(2003,1)] p2003 (by decide +kernel)
private theorem p172681 : Nat.Prime 172681 := pockCert 172681 2 [(1439,1)] p1439 (by decide +kernel)
private theorem p173273 : Nat.Prime 173273 := pockCert 173273 2 [(11,2), (179,1)] ⟨p11, p179⟩ (by decide +kernel)
private theorem p173501 : Nat.Prime 173501 := pockCert 173501 2 [(5,3), (347,1)] ⟨p5, p347⟩ (by decide +kernel)
private theorem p174599 : Nat.Prime 174599 := pockCert 174599 2 [(87299,1)] p87299 (by decide +kernel)
private theorem p178307 : Nat.Prime 178307 := pockCert 178307 2 [(89153,1)] p89153 (by decide +kernel)
private theorem p178933 : Nat.Prime 178933 := pockCert 178933 2 [(31,1), (37,1)] ⟨p31, p37⟩ (by decide +kernel)
private theorem p179057 : Nat.Prime 179057 := pockCert 179057 2 [(19,2), (31,1)] ⟨p19, p31⟩ (by decide +kernel)
private theorem p179593 : Nat.Prime 179593 := pockCert 179593 2 [(1069,1)] p1069 (by decide +kernel)
private theorem p181003 : Nat.Prime 181003 := pockCert 181003 2 [(97,1), (311,1)] ⟨p97, p311⟩ (by decide +kernel)
private theorem p183593 : Nat.Prime 183593 := pockCert 183593 2 [(433,1)] p433 (by decide +kernel)
private theorem p184711 : Nat.Prime 184711 := pockCert 184711 2 [(47,1), (131,1)] ⟨p47, p131⟩ (by decide +kernel)
private theorem p187193 : Nat.Prime 187193 := pockCert 187193 2 [(23399,1)] p23399 (by decide +kernel)
private theorem p188369 : Nat.Prime 188369 := pockCert 188369 2 [(61,1), (193,1)] ⟨p61, p193⟩ (by decide +kernel)
private theorem p188911 : Nat.Prime 188911 := pockCert 188911 2 [(2099,1)] p2099 (by decide +kernel)
private theorem p189169 : Nat.Prime 189169 := pockCert 189169 2 [(563,1)] p563 (by decide +kernel)
private theorem p191977 : Nat.Prime 191977 := pockCert 191977 2 [(19,1), (421,1)] ⟨p19, p421⟩ (by decide +kernel)
private theorem p193841 : Nat.Prime 193841 := pockCert 193841 2 [(2423,1)] p2423 (by decide +kernel)
private theorem p199181 : Nat.Prime 199181 := pockCert 199181 2 [(23,1), (433,1)] ⟨p23, p433⟩ (by decide +kernel)
private theorem p207433 : Nat.Prime 207433 := pockCert 207433 2 [(43,1), (67,1)] ⟨p43, p67⟩ (by decide +kernel)
private theorem p210659 : Nat.Prime 210659 := pockCert 210659 2 [(41,1), (367,1)] ⟨p41, p367⟩ (by decide +kernel)
private theorem p211949 : Nat.Prime 211949 := pockCert 211949 2 [(4817,1)] p4817 (by decide +kernel)
private theorem p213229 : Nat.Prime 213229 := pockCert 213229 2 [(5923,1)] p5923 (by decide +kernel)
private theorem p218819 : Nat.Prime 218819 := pockCert 218819 2 [(2957,1)] p2957 (by decide +kernel)
private theorem p219959 : Nat.Prime 219959 := pockCert 219959 2 [(1549,1)] p1549 (by decide +kernel)
private theorem p229583 : Nat.Prime 229583 := pockCert 229583 2 [(601,1)] p601 (by decide +kernel)
private theorem p233881 : Nat.Prime 233881 := pockCert 233881 2 [(1949,1)] p1949 (by decide +kernel)
private theorem p246209 : Nat.Prime 246209 := pockCert 246209 2 [(3847,1)] p3847 (by decide +kernel)
private theorem p246319 : Nat.Prime 246319 := pockCert 246319 2 [(673,1)] p673 (by decide +kernel)
private theorem p246889 : Nat.Prime 246889 := pockCert 246889 2 [(3,5), (127,1)] ⟨p3, p127⟩ (by decide +kernel)
private theorem p247339 : Nat.Prime 247339 := pockCert 247339 2 [(13,1), (151,1)] ⟨p13, p151⟩ (by decide +kernel)
private theorem p251879 : Nat.Prime 251879 := pockCert 251879 2 [(107,2)] p107 (by decide +kernel)
private theorem p252611 : Nat.Prime 252611 := pockCert 252611 2 [(25261,1)] p25261 (by decide +kernel)
private theorem p254827 : Nat.Prime 254827 := pockCert 254827 3 [(3,4), (11,2)] ⟨p3, p11⟩ (by decide +kernel)
private theorem p257519 : Nat.Prime 257519 := pockCert 257519 2 [(331,1), (389,1)] ⟨p331, p389⟩ (by decide +kernel)
private theorem p261167 : Nat.Prime 261167 := pockCert 261167 2 [(1949,1)] p1949 (by decide +kernel)
private theorem p279329 : Nat.Prime 279329 := pockCert 279329 3 [(2,5), (43,1)] ⟨p2, p43⟩ (by decide +kernel)
private theorem p280069 : Nat.Prime 280069 := pockCert 280069 2 [(23339,1)] p23339 (by decide +kernel)
private theorem p281191 : Nat.Prime 281191 := pockCert 281191 2 [(13,1), (103,1)] ⟨p13, p103⟩ (by decide +kernel)
private theorem p281621 : Nat.Prime 281621 := pockCert 281621 2 [(14081,1)] p14081 (by decide +kernel)
private theorem p282229 : Nat.Prime 282229 := pockCert 282229 2 [(811,1)] p811 (by decide +kernel)
private theorem p282691 : Nat.Prime 282691 := pockCert 282691 3 [(3,4), (349,1)] ⟨p3, p349⟩ (by decide +kernel)
private theorem p291209 : Nat.Prime 291209 := pockCert 291209 2 [(89,1), (409,1)] ⟨p89, p409⟩ (by decide +kernel)
private theorem p292363 : Nat.Prime 292363 := pockCert 292363 2 [(6961,1)] p6961 (by decide +kernel)
private theorem p296731 : Nat.Prime 296731 := pockCert 296731 2 [(3,3), (157,1)] ⟨p3, p157⟩ (by decide +kernel)
private theorem p297097 : Nat.Prime 297097 := pockCert 297097 2 [(12379,1)] p12379 (by decide +kernel)
private theorem p304663 : Nat.Prime 304663 := pockCert 304663 2 [(50777,1)] p50777 (by decide +kernel)
private theorem p310397 : Nat.Prime 310397 := pockCert 310397 2 [(1063,1)] p1063 (by decide +kernel)
private theorem p310591 : Nat.Prime 310591 := pockCert 310591 2 [(3,2), (17,1), (29,1)] ⟨p3, p17, p29⟩ (by decide +kernel)
private theorem p318809 : Nat.Prime 318809 := pockCert 318809 2 [(5693,1)] p5693 (by decide +kernel)
private theorem p322459 : Nat.Prime 322459 := pockCert 322459 2 [(223,1), (241,1)] ⟨p223, p241⟩ (by decide +kernel)
private theorem p329711 : Nat.Prime 329711 := pockCert 329711 2 [(32971,1)] p32971 (by decide +kernel)
private theorem p331739 : Nat.Prime 331739 := pockCert 331739 2 [(887,1)] p887 (by decide +kernel)
private theorem p339161 : Nat.Prime 339161 := pockCert 339161 2 [(61,1), (139,1)] ⟨p61, p139⟩ (by decide +kernel)
private theorem p340649 : Nat.Prime 340649 := pockCert 340649 2 [(7,2), (79,1)] ⟨p7, p79⟩ (by decide +kernel)
private theorem p345701 : Nat.Prime 345701 := pockCert 345701 2 [(3457,1)] p3457 (by decide +kernel)
private theorem p347131 : Nat.Prime 347131 := pockCert 347131 7 [(3,2), (19,1), (29,1)] ⟨p3, p19, p29⟩ (by decide +kernel)
private theorem p353767 : Nat.Prime 353767 := pockCert 353767 2 [(8423,1)] p8423 (by decide +kernel)
private theorem p371057 : Nat.Prime 371057 := pockCert 371057 2 [(3313,1)] p3313 (by decide +kernel)
private theorem p372037 : Nat.Prime 372037 := pockCert 372037 2 [(43,1), (103,1)] ⟨p43, p103⟩ (by decide +kernel)
private theorem p376819 : Nat.Prime 376819 := pockCert 376819 2 [(4831,1)] p4831 (by decide +kernel)
private theorem p383153 : Nat.Prime 383153 := pockCert 383153 3 [(2,4), (311,1)] ⟨p2, p311⟩ (by decide +kernel)
private theorem p394369 : Nat.Prime 394369 := pockCert 394369 7 [(2,7), (79,1)] ⟨p2, p79⟩ (by decide +kernel)
private theorem p395953 : Nat.Prime 395953 := pockCert 395953 2 [(73,1), (113,1)] ⟨p73, p113⟩ (by decide +kernel)
private theorem p409271 : Nat.Prime 409271 := pockCert 409271 2 [(40927,1)] p40927 (by decide +kernel)
private theorem p426421 : Nat.Prime 426421 := pockCert 426421 2 [(23,1), (103,1)] ⟨p23, p103⟩ (by decide +kernel)
private theorem p440281 : Nat.Prime 440281 := pockCert 440281 2 [(1223,1)] p1223 (by decide +kernel)
private theorem p441499 : Nat.Prime 441499 := pockCert 441499 2 [(73583,1)] p73583 (by decide +kernel)
private theorem p450413 : Nat.Prime 450413 := pockCert 450413 2 [(112603,1)] p112603 (by decide +kernel)
private theorem p451439 : Nat.Prime 451439 := pockCert 451439 2 [(97,1), (179,1)] ⟨p97, p179⟩ (by decide +kernel)
private theorem p452531 : Nat.Prime 452531 := pockCert 452531 2 [(59,2)] p59 (by decide +kernel)
private theorem p455681 : Nat.Prime 455681 := pockCert 455681 3 [(2,10)] p2 (by decide +kernel)
private theorem p492967 : Nat.Prime 492967 := pockCert 492967 2 [(3,4), (179,1)] ⟨p3, p179⟩ (by decide +kernel)
private theorem p494617 : Nat.Prime 494617 := pockCert 494617 2 [(37,1), (557,1)] ⟨p37, p557⟩ (by decide +kernel)
private theorem p502703 : Nat.Prime 502703 := pockCert 502703 2 [(13229,1)] p13229 (by decide +kernel)
private theorem p510361 : Nat.Prime 510361 := pockCert 510361 2 [(4253,1)] p4253 (by decide +kernel)
private theorem p517831 : Nat.Prime 517831 := pockCert 517831 2 [(41,1), (421,1)] ⟨p41, p421⟩ (by decide +kernel)
private theorem p526397 : Nat.Prime 526397 := pockCert 526397 2 [(53,1), (191,1)] ⟨p53, p191⟩ (by decide +kernel)
private theorem p563971 : Nat.Prime 563971 := pockCert 563971 2 [(1709,1)] p1709 (by decide +kernel)
private theorem p565189 : Nat.Prime 565189 := pockCert 565189 2 [(3623,1)] p3623 (by decide +kernel)
private theorem p570217 : Nat.Prime 570217 := pockCert 570217 2 [(1033,1)] p1033 (by decide +kernel)
private theorem p582427 : Nat.Prime 582427 := pockCert 582427 2 [(19,1), (131,1)] ⟨p19, p131⟩ (by decide +kernel)
private theorem p599869 : Nat.Prime 599869 := pockCert 599869 2 [(877,1)] p877 (by decide +kernel)
private theorem p608483 : Nat.Prime 608483 := pockCert 608483 2 [(887,1)] p887 (by decide +kernel)
private theorem p620911 : Nat.Prime 620911 := pockCert 620911 2 [(6899,1)] p6899 (by decide +kernel)
private theorem p627661 : Nat.Prime 627661 := pockCert 627661 3 [(11,1), (317,1)] ⟨p11, p317⟩ (by decide +kernel)
private theorem p643129 : Nat.Prime 643129 := pockCert 643129 2 [(127,1), (211,1)] ⟨p127, p211⟩ (by decide +kernel)
private theorem p648029 : Nat.Prime 648029 := pockCert 648029 2 [(162007,1)] p162007 (by decide +kernel)
private theorem p656263 : Nat.Prime 656263 := pockCert 656263 2 [(4051,1)] p4051 (by decide +kernel)
private theorem p658831 : Nat.Prime 658831 := pockCert 658831 2 [(21961,1)] p21961 (by decide +kernel)
private theorem p663961 : Nat.Prime 663961 := pockCert 663961 2 [(11,1), (503,1)] ⟨p11, p503⟩ (by decide +kernel)
private theorem p664357 : Nat.Prime 664357 := pockCert 664357 2 [(11,1), (719,1)] ⟨p11, p719⟩ (by decide +kernel)
private theorem p671131 : Nat.Prime 671131 := pockCert 671131 2 [(7457,1)] p7457 (by decide +kernel)
private theorem p685513 : Nat.Prime 685513 := pockCert 685513 2 [(9521,1)] p9521 (by decide +kernel)
private theorem p687737 : Nat.Prime 687737 := pockCert 687737 2 [(12281,1)] p12281 (by decide +kernel)
private theorem p702199 : Nat.Prime 702199 := pockCert 702199 2 [(5573,1)] p5573 (by decide +kernel)
private theorem p707543 : Nat.Prime 707543 := pockCert 707543 2 [(1109,1)] p1109 (by decide +kernel)
private theorem p711967 : Nat.Prime 711967 := pockCert 711967 2 [(118661,1)] p118661 (by decide +kernel)
private theorem p712573 : Nat.Prime 712573 := pockCert 712573 2 [(17,1), (499,1)] ⟨p17, p499⟩ (by decide +kernel)
private theorem p724939 : Nat.Prime 724939 := pockCert 724939 2 [(120823,1)] p120823 (by decide +kernel)
private theorem p726163 : Nat.Prime 726163 := pockCert 726163 2 [(3271,1)] p3271 (by decide +kernel)
private theorem p729601 : Nat.Prime 729601 := pockCert 729601 13 [(2,9), (5,2)] ⟨p2, p5⟩ (by decide +kernel)
private theorem p743779 : Nat.Prime 743779 := pockCert 743779 2 [(5903,1)] p5903 (by decide +kernel)
private theorem p756319 : Nat.Prime 756319 := pockCert 756319 2 [(233,1), (541,1)] ⟨p233, p541⟩ (by decide +kernel)
private theorem p758699 : Nat.Prime 758699 := pockCert 758699 2 [(103,1), (127,1)] ⟨p103, p127⟩ (by decide +kernel)
private theorem p778567 : Nat.Prime 778567 := pockCert 778567 2 [(17,2), (449,1)] ⟨p17, p449⟩ (by decide +kernel)
private theorem p780823 : Nat.Prime 780823 := pockCert 780823 2 [(6197,1)] p6197 (by decide +kernel)
private theorem p788993 : Nat.Prime 788993 := pockCert 788993 3 [(2,9), (67,1)] ⟨p2, p67⟩ (by decide +kernel)
private theorem p812081 : Nat.Prime 812081 := pockCert 812081 2 [(10151,1)] p10151 (by decide +kernel)
private theorem p843607 : Nat.Prime 843607 := pockCert 843607 2 [(46867,1)] p46867 (by decide +kernel)
private theorem p859801 : Nat.Prime 859801 := pockCert 859801 2 [(1433,1)] p1433 (by decide +kernel)
private theorem p887399 : Nat.Prime 887399 := pockCert 887399 2 [(1579,1)] p1579 (by decide +kernel)
private theorem p895681 : Nat.Prime 895681 := pockCert 895681 7 [(2,6), (311,1)] ⟨p2, p311⟩ (by decide +kernel)
private theorem p949673 : Nat.Prime 949673 := pockCert 949673 2 [(118709,1)] p118709 (by decide +kernel)
private theorem p952349 : Nat.Prime 952349 := pockCert 952349 2 [(5807,1)] p5807 (by decide +kernel)
private theorem p954097 : Nat.Prime 954097 := pockCert 954097 5 [(2,4), (139,1)] ⟨p2, p139⟩ (by decide +kernel)
private theorem p984341 : Nat.Prime 984341 := pockCert 984341 2 [(79,1), (89,1)] ⟨p79, p89⟩ (by decide +kernel)
private theorem p1012967 : Nat.Prime 1012967 := pockCert 1012967 2 [(19,2), (61,1)] ⟨p19, p61⟩ (by decide +kernel)
private theorem p1054717 : Nat.Prime 1054717 := pockCert 1054717 2 [(6761,1)] p6761 (by decide +kernel)
private theorem p1077413 : Nat.Prime 1077413 := pockCert 1077413 2 [(7,2), (239,1)] ⟨p7, p239⟩ (by decide +kernel)
private theorem p1108321 : Nat.Prime 1108321 := pockCert 1108321 2 [(2309,1)] p2309 (by decide +kernel)
private theorem p1120277 : Nat.Prime 1120277 := pockCert 1120277 2 [(280069,1)] p280069 (by decide +kernel)
private theorem p1134037 : Nat.Prime 1134037 := pockCert 1134037 2 [(17,2), (109,1)] ⟨p17, p109⟩ (by decide +kernel)
private theorem p1166401 : Nat.Prime 1166401 := pockCert 1166401 7 [(2,6), (3,6)] ⟨p2, p3⟩ (by decide +kernel)
private theorem p1223179 : Nat.Prime 1223179 := pockCert 1223179 2 [(43,1), (431,1)] ⟨p43, p431⟩ (by decide +kernel)
private theorem p1245953 : Nat.Prime 1245953 := pockCert 1245953 3 [(2,8), (157,1)] ⟨p2, p157⟩ (by decide +kernel)
private theorem p1262941 : Nat.Prime 1262941 := pockCert 1262941 2 [(31,1), (97,1)] ⟨p31, p97⟩ (by decide +kernel)
private theorem p1267961 : Nat.Prime 1267961 := pockCert 1267961 2 [(31699,1)] p31699 (by decide +kernel)
private theorem p1295561 : Nat.Prime 1295561 := pockCert 1295561 2 [(7,2), (661,1)] ⟨p7, p661⟩ (by decide +kernel)
private theorem p1295809 : Nat.Prime 1295809 := pockCert 1295809 13 [(2,6), (397,1)] ⟨p2, p397⟩ (by decide +kernel)
private theorem p1304713 : Nat.Prime 1304713 := pockCert 1304713 2 [(18121,1)] p18121 (by decide +kernel)
private theorem p1345787 : Nat.Prime 1345787 := pockCert 1345787 2 [(191,1), (271,1)] ⟨p191, p271⟩ (by decide +kernel)
private theorem p1354741 : Nat.Prime 1354741 := pockCert 1354741 2 [(67,1), (337,1)] ⟨p67, p337⟩ (by decide +kernel)
private theorem p1387601 : Nat.Prime 1387601 := pockCert 1387601 2 [(3469,1)] p3469 (by decide +kernel)
private theorem p1390771 : Nat.Prime 1390771 := pockCert 1390771 2 [(3,4), (101,1)] ⟨p3, p101⟩ (by decide +kernel)
private theorem p1404397 : Nat.Prime 1404397 := pockCert 1404397 2 [(5573,1)] p5573 (by decide +kernel)
private theorem p1415317 : Nat.Prime 1415317 := pockCert 1415317 2 [(7,2), (83,1)] ⟨p7, p83⟩ (by decide +kernel)
private theorem p1421779 : Nat.Prime 1421779 := pockCert 1421779 2 [(53,1), (263,1)] ⟨p53, p263⟩ (by decide +kernel)
private theorem p1426457 : Nat.Prime 1426457 := pockCert 1426457 2 [(178307,1)] p178307 (by decide +kernel)
private theorem p1443383 : Nat.Prime 1443383 := pockCert 1443383 2 [(11831,1)] p11831 (by decide +kernel)
private theorem p1455941 : Nat.Prime 1455941 := pockCert 1455941 2 [(72797,1)] p72797 (by decide +kernel)
private theorem p1456691 : Nat.Prime 1456691 := pockCert 1456691 2 [(37,1), (127,1)] ⟨p37, p127⟩ (by decide +kernel)
private theorem p1464817 : Nat.Prime 1464817 := pockCert 1464817 2 [(30517,1)] p30517 (by decide +kernel)
private theorem p1478353 : Nat.Prime 1478353 := pockCert 1478353 2 [(1621,1)] p1621 (by decide +kernel)
private theorem p1508489 : Nat.Prime 1508489 := pockCert 1508489 2 [(193,1), (977,1)] ⟨p193, p977⟩ (by decide +kernel)
private theorem p1530157 : Nat.Prime 1530157 := pockCert 1530157 2 [(4397,1)] p4397 (by decide +kernel)
private theorem p1541681 : Nat.Prime 1541681 := pockCert 1541681 2 [(2753,1)] p2753 (by decide +kernel)
private theorem p1553309 : Nat.Prime 1553309 := pockCert 1553309 2 [(1511,1)] p1511 (by decide +kernel)
private theorem p1561597 : Nat.Prime 1561597 := pockCert 1561597 2 [(179,1), (727,1)] ⟨p179, p727⟩ (by decide +kernel)
private theorem p1582813 : Nat.Prime 1582813 := pockCert 1582813 2 [(11,1), (571,1)] ⟨p11, p571⟩ (by decide +kernel)
private theorem p1594279 : Nat.Prime 1594279 := pockCert 1594279 2 [(12653,1)] p12653 (by decide +kernel)
private theorem p1608037 : Nat.Prime 1608037 := pockCert 1608037 2 [(1301,1)] p1301 (by decide +kernel)
private theorem p1639493 : Nat.Prime 1639493 := pockCert 1639493 2 [(6947,1)] p6947 (by decide +kernel)
private theorem p1648943 : Nat.Prime 1648943 := pockCert 1648943 2 [(22283,1)] p22283 (by decide +kernel)
private theorem p1668053 : Nat.Prime 1668053 := pockCert 1668053 2 [(18131,1)] p18131 (by decide +kernel)
private theorem p1689601 : Nat.Prime 1689601 := pockCert 1689601 17 [(2,11)] p2 (by decide +kernel)
private theorem p1692857 : Nat.Prime 1692857 := pockCert 1692857 2 [(19237,1)] p19237 (by decide +kernel)
private theorem p1726811 : Nat.Prime 1726811 := pockCert 1726811 2 [(172681,1)] p172681 (by decide +kernel)
private theorem p1732321 : Nat.Prime 1732321 := pockCert 1732321 7 [(2,5), (401,1)] ⟨p2, p401⟩ (by decide +kernel)
private theorem p1763407 : Nat.Prime 1763407 := pockCert 1763407 2 [(97967,1)] p97967 (by decide +kernel)
private theorem p1768477 : Nat.Prime 1768477 := pockCert 1768477 2 [(8669,1)] p8669 (by decide +kernel)
private theorem p1804951 : Nat.Prime 1804951 := pockCert 1804951 2 [(3,3), (191,1)] ⟨p3, p191⟩ (by decide +kernel)
private theorem p1845229 : Nat.Prime 1845229 := pockCert 1845229 2 [(1997,1)] p1997 (by decide +kernel)
private theorem p1856941 : Nat.Prime 1856941 := pockCert 1856941 2 [(30949,1)] p30949 (by decide +kernel)
private theorem p1862383 : Nat.Prime 1862383 := pockCert 1862383 2 [(310397,1)] p310397 (by decide +kernel)
private theorem p1897589 : Nat.Prime 1897589 := pockCert 1897589 2 [(61,1), (101,1)] ⟨p61, p101⟩ (by decide +kernel)
private theorem p1916371 : Nat.Prime 1916371 := pockCert 1916371 2 [(107,1), (199,1)] ⟨p107, p199⟩ (by decide +kernel)
private theorem p1923469 : Nat.Prime 1923469 := pockCert 1923469 2 [(1801,1)] p1801 (by decide +kernel)
private theorem p1931497 : Nat.Prime 1931497 := pockCert 1931497 2 [(11497,1)] p11497 (by decide +kernel)
private theorem p1960121 : Nat.Prime 1960121 := pockCert 1960121 2 [(49003,1)] p49003 (by decide +kernel)
private theorem p1962211 : Nat.Prime 1962211 := pockCert 1962211 2 [(65407,1)] p65407 (by decide +kernel)
private theorem p1962299 : Nat.Prime 1962299 := pockCert 1962299 2 [(71,1), (1063,1)] ⟨p71, p1063⟩ (by decide +kernel)
private theorem p1964477 : Nat.Prime 1964477 := pockCert 1964477 2 [(131,1), (163,1)] ⟨p131, p163⟩ (by decide +kernel)
private theorem p1965517 : Nat.Prime 1965517 := pockCert 1965517 2 [(23399,1)] p23399 (by decide +kernel)
private theorem p1967137 : Nat.Prime 1967137 := pockCert 1967137 5 [(2,5), (661,1)] ⟨p2, p661⟩ (by decide +kernel)
private theorem p1968149 : Nat.Prime 1968149 := pockCert 1968149 2 [(5407,1)] p5407 (by decide +kernel)
private theorem p1968683 : Nat.Prime 1968683 := pockCert 1968683 2 [(984341,1)] p984341 (by decide +kernel)
private theorem p1968691 : Nat.Prime 1968691 := pockCert 1968691 2 [(137,1), (479,1)] ⟨p137, p479⟩ (by decide +kernel)
private theorem p1969181 : Nat.Prime 1969181 := pockCert 1969181 2 [(98459,1)] p98459 (by decide +kernel)
private theorem p1969453 : Nat.Prime 1969453 := pockCert 1969453 2 [(227,1), (241,1)] ⟨p227, p241⟩ (by decide +kernel)
private theorem p1970123 : Nat.Prime 1970123 := pockCert 1970123 2 [(11,2), (1163,1)] ⟨p11, p1163⟩ (by decide +kernel)
private theorem p1971869 : Nat.Prime 1971869 := pockCert 1971869 2 [(492967,1)] p492967 (by decide +kernel)
private theorem p1973467 : Nat.Prime 1973467 := pockCert 1973467 2 [(9967,1)] p9967 (by decide +kernel)
private theorem p1974277 : Nat.Prime 1974277 := pockCert 1974277 2 [(173,1), (317,1)] ⟨p173, p317⟩ (by decide +kernel)
private theorem p1975949 : Nat.Prime 1975949 := pockCert 1975949 2 [(13,2), (79,1)] ⟨p13, p79⟩ (by decide +kernel)
private theorem p1976453 : Nat.Prime 1976453 := pockCert 1976453 2 [(11491,1)] p11491 (by decide +kernel)
private theorem p1976629 : Nat.Prime 1976629 := pockCert 1976629 2 [(127,1), (1297,1)] ⟨p127, p1297⟩ (by decide +kernel)
private theorem p1977259 : Nat.Prime 1977259 := pockCert 1977259 2 [(2099,1)] p2099 (by decide +kernel)
private theorem p1977301 : Nat.Prime 1977301 := pockCert 1977301 2 [(13,3)] p13 (by decide +kernel)
private theorem p1978037 : Nat.Prime 1978037 := pockCert 1978037 2 [(499,1), (991,1)] ⟨p499, p991⟩ (by decide +kernel)
private theorem p1978267 : Nat.Prime 1978267 := pockCert 1978267 2 [(329711,1)] p329711 (by decide +kernel)
private theorem p1978469 : Nat.Prime 1978469 := pockCert 1978469 2 [(494617,1)] p494617 (by decide +kernel)
private theorem p1984061 : Nat.Prime 1984061 := pockCert 1984061 2 [(13,2), (587,1)] ⟨p13, p587⟩ (by decide +kernel)
private theorem p2030053 : Nat.Prime 2030053 := pockCert 2030053 2 [(167,1), (1013,1)] ⟨p167, p1013⟩ (by decide +kernel)
private theorem p2038919 : Nat.Prime 2038919 := pockCert 2038919 2 [(145637,1)] p145637 (by decide +kernel)
private theorem p2079533 : Nat.Prime 2079533 := pockCert 2079533 2 [(29,1), (197,1)] ⟨p29, p197⟩ (by decide +kernel)
private theorem p2092561 : Nat.Prime 2092561 := pockCert 2092561 2 [(8719,1)] p8719 (by decide +kernel)
private theorem p2129549 : Nat.Prime 2129549 := pockCert 2129549 2 [(3391,1)] p3391 (by decide +kernel)
private theorem p2134141 : Nat.Prime 2134141 := pockCert 2134141 2 [(35569,1)] p35569 (by decide +kernel)
private theorem p2197021 : Nat.Prime 2197021 := pockCert 2197021 2 [(5231,1)] p5231 (by decide +kernel)
private theorem p2229833 : Nat.Prime 2229833 := pockCert 2229833 2 [(25339,1)] p25339 (by decide +kernel)
private theorem p2245889 : Nat.Prime 2245889 := pockCert 2245889 3 [(2,8), (283,1)] ⟨p2, p283⟩ (by decide +kernel)
private theorem p2271221 : Nat.Prime 2271221 := pockCert 2271221 2 [(16223,1)] p16223 (by decide +kernel)
private theorem p2333237 : Nat.Prime 2333237 := pockCert 2333237 2 [(383,1), (1523,1)] ⟨p383, p1523⟩ (by decide +kernel)
private theorem p2340823 : Nat.Prime 2340823 := pockCert 2340823 2 [(29,1), (1223,1)] ⟨p29, p1223⟩ (by decide +kernel)
private theorem p2348741 : Nat.Prime 2348741 := pockCert 2348741 2 [(117437,1)] p117437 (by decide +kernel)
private theorem p2376331 : Nat.Prime 2376331 := pockCert 2376331 3 [(19,1), (379,1)] ⟨p19, p379⟩ (by decide +kernel)
private theorem p2380589 : Nat.Prime 2380589 := pockCert 2380589 2 [(85021,1)] p85021 (by decide +kernel)
private theorem p2407651 : Nat.Prime 2407651 := pockCert 2407651 2 [(2293,1)] p2293 (by decide +kernel)
private theorem p2412439 : Nat.Prime 2412439 := pockCert 2412439 2 [(71,1), (809,1)] ⟨p71, p809⟩ (by decide +kernel)
private theorem p2458639 : Nat.Prime 2458639 := pockCert 2458639 3 [(13,1), (19,1), (79,1)] ⟨p13, p19, p79⟩ (by decide +kernel)
private theorem p2471639 : Nat.Prime 2471639 := pockCert 2471639 2 [(95063,1)] p95063 (by decide +kernel)
private theorem p2491523 : Nat.Prime 2491523 := pockCert 2491523 2 [(109,1), (1039,1)] ⟨p109, p1039⟩ (by decide +kernel)
private theorem p2538401 : Nat.Prime 2538401 := pockCert 2538401 3 [(2,5), (167,1)] ⟨p2, p167⟩ (by decide +kernel)
private theorem p2543389 : Nat.Prime 2543389 := pockCert 2543389 2 [(211949,1)] p211949 (by decide +kernel)
private theorem p2624561 : Nat.Prime 2624561 := pockCert 2624561 2 [(53,1), (619,1)] ⟨p53, p619⟩ (by decide +kernel)
private theorem p2650163 : Nat.Prime 2650163 := pockCert 2650163 2 [(59,1), (607,1)] ⟨p59, p607⟩ (by decide +kernel)
private theorem p2661569 : Nat.Prime 2661569 := pockCert 2661569 3 [(2,6), (457,1)] ⟨p2, p457⟩ (by decide +kernel)
private theorem p2681827 : Nat.Prime 2681827 := pockCert 2681827 2 [(63853,1)] p63853 (by decide +kernel)
private theorem p2698697 : Nat.Prime 2698697 := pockCert 2698697 2 [(13,1), (337,1)] ⟨p13, p337⟩ (by decide +kernel)
private theorem p2733901 : Nat.Prime 2733901 := pockCert 2733901 2 [(5,2), (701,1)] ⟨p5, p701⟩ (by decide +kernel)
private theorem p2862017 : Nat.Prime 2862017 := pockCert 2862017 2 [(197,1), (227,1)] ⟨p197, p227⟩ (by decide +kernel)
private theorem p2933641 : Nat.Prime 2933641 := pockCert 2933641 2 [(29,1), (281,1)] ⟨p29, p281⟩ (by decide +kernel)
private theorem p2968457 : Nat.Prime 2968457 := pockCert 2968457 2 [(371057,1)] p371057 (by decide +kernel)
private theorem p2998531 : Nat.Prime 2998531 := pockCert 2998531 2 [(33317,1)] p33317 (by decide +kernel)
private theorem p3053021 : Nat.Prime 3053021 := pockCert 3053021 2 [(6637,1)] p6637 (by decide +kernel)
private theorem p3093947 : Nat.Prime 3093947 := pockCert 3093947 2 [(5039,1)] p5039 (by decide +kernel)
private theorem p3143851 : Nat.Prime 3143851 := pockCert 3143851 2 [(20959,1)] p20959 (by decide +kernel)
private theorem p3196477 : Nat.Prime 3196477 := pockCert 3196477 2 [(3,3), (1741,1)] ⟨p3, p1741⟩ (by decide +kernel)
private theorem p3230341 : Nat.Prime 3230341 := pockCert 3230341 2 [(3167,1)] p3167 (by decide +kernel)
private theorem p3265201 : Nat.Prime 3265201 := pockCert 3265201 2 [(5,2), (907,1)] ⟨p5, p907⟩ (by decide +kernel)
private theorem p3266831 : Nat.Prime 3266831 := pockCert 3266831 2 [(59,1), (113,1)] ⟨p59, p113⟩ (by decide +kernel)
private theorem p3329881 : Nat.Prime 3329881 := pockCert 3329881 2 [(27749,1)] p27749 (by decide +kernel)
private theorem p3330913 : Nat.Prime 3330913 := pockCert 3330913 5 [(2,5), (157,1)] ⟨p2, p157⟩ (by decide +kernel)
private theorem p3450911 : Nat.Prime 3450911 := pockCert 3450911 2 [(5849,1)] p5849 (by decide +kernel)
private theorem p3453623 : Nat.Prime 3453623 := pockCert 3453623 2 [(1726811,1)] p1726811 (by decide +kernel)
private theorem p3502549 : Nat.Prime 3502549 := pockCert 3502549 2 [(41,1), (113,1)] ⟨p41, p113⟩ (by decide +kernel)
private theorem p3528403 : Nat.Prime 3528403 := pockCert 3528403 2 [(541,1), (1087,1)] ⟨p541, p1087⟩ (by decide +kernel)
private theorem p3597409 : Nat.Prime 3597409 := pockCert 3597409 2 [(12491,1)] p12491 (by decide +kernel)
private theorem p3601837 : Nat.Prime 3601837 := pockCert 3601837 2 [(14293,1)] p14293 (by decide +kernel)
private theorem p3645449 : Nat.Prime 3645449 := pockCert 3645449 2 [(455681,1)] p455681 (by decide +kernel)
private theorem p3699203 : Nat.Prime 3699203 := pockCert 3699203 2 [(1949,1)] p1949 (by decide +kernel)
private theorem p3706777 : Nat.Prime 3706777 := pockCert 3706777 2 [(131,2)] p131 (by decide +kernel)
private theorem p3735547 : Nat.Prime 3735547 := pockCert 3735547 2 [(53,1), (691,1)] ⟨p53, p691⟩ (by decide +kernel)
private theorem p3792671 : Nat.Prime 3792671 := pockCert 3792671 2 [(54181,1)] p54181 (by decide +kernel)
private theorem p3842077 : Nat.Prime 3842077 := pockCert 3842077 2 [(53,1), (863,1)] ⟨p53, p863⟩ (by decide +kernel)
private theorem p3920243 : Nat.Prime 3920243 := pockCert 3920243 2 [(1960121,1)] p1960121 (by decide +kernel)
private theorem p3953923 : Nat.Prime 3953923 := pockCert 3953923 2 [(2003,1)] p2003 (by decide +kernel)
private theorem p3957013 : Nat.Prime 3957013 := pockCert 3957013 2 [(3,6), (59,1)] ⟨p3, p59⟩ (by decide +kernel)
private theorem p3958957 : Nat.Prime 3958957 := pockCert 3958957 2 [(4073,1)] p4073 (by decide +kernel)
private theorem p4022449 : Nat.Prime 4022449 := pockCert 4022449 2 [(47,1), (1783,1)] ⟨p47, p1783⟩ (by decide +kernel)
private theorem p4024129 : Nat.Prime 4024129 := pockCert 4024129 2 [(20959,1)] p20959 (by decide +kernel)
private theorem p4075129 : Nat.Prime 4075129 := pockCert 4075129 2 [(56599,1)] p56599 (by decide +kernel)
private theorem p4102697 : Nat.Prime 4102697 := pockCert 4102697 2 [(103,1), (383,1)] ⟨p103, p383⟩ (by decide +kernel)
private theorem p4143779 : Nat.Prime 4143779 := pockCert 4143779 2 [(55997,1)] p55997 (by decide +kernel)
private theorem p4165573 : Nat.Prime 4165573 := pockCert 4165573 2 [(347131,1)] p347131 (by decide +kernel)
private theorem p4200709 : Nat.Prime 4200709 := pockCert 4200709 2 [(12071,1)] p12071 (by decide +kernel)
private theorem p4218869 : Nat.Prime 4218869 := pockCert 4218869 2 [(1054717,1)] p1054717 (by decide +kernel)
private theorem p4268533 : Nat.Prime 4268533 := pockCert 4268533 2 [(6029,1)] p6029 (by decide +kernel)
private theorem p4271803 : Nat.Prime 4271803 := pockCert 4271803 2 [(711967,1)] p711967 (by decide +kernel)
private theorem p4285663 : Nat.Prime 4285663 := pockCert 4285663 2 [(6553,1)] p6553 (by decide +kernel)
private theorem p4287949 : Nat.Prime 4287949 := pockCert 4287949 2 [(51047,1)] p51047 (by decide +kernel)
private theorem p4353889 : Nat.Prime 4353889 := pockCert 4353889 13 [(2,5), (19,1), (31,1)] ⟨p2, p19, p31⟩ (by decide +kernel)
private theorem p4358531 : Nat.Prime 4358531 := pockCert 4358531 2 [(39623,1)] p39623 (by decide +kernel)
private theorem p4404811 : Nat.Prime 4404811 := pockCert 4404811 2 [(61,1), (83,1)] ⟨p61, p83⟩ (by decide +kernel)
private theorem p4475851 : Nat.Prime 4475851 := pockCert 4475851 2 [(53,1), (563,1)] ⟨p53, p563⟩ (by decide +kernel)
private theorem p4536149 : Nat.Prime 4536149 := pockCert 4536149 2 [(1134037,1)] p1134037 (by decide +kernel)
private theorem p4550219 : Nat.Prime 4550219 := pockCert 4550219 2 [(7177,1)] p7177 (by decide +kernel)
private theorem p4801519 : Nat.Prime 4801519 := pockCert 4801519 2 [(107,1), (277,1)] ⟨p107, p277⟩ (by decide +kernel)
private theorem p4846111 : Nat.Prime 4846111 := pockCert 4846111 2 [(2411,1)] p2411 (by decide +kernel)
private theorem p5076803 : Nat.Prime 5076803 := pockCert 5076803 2 [(2538401,1)] p2538401 (by decide +kernel)
private theorem p5091193 : Nat.Prime 5091193 := pockCert 5091193 2 [(2281,1)] p2281 (by decide +kernel)
private theorem p5178311 : Nat.Prime 5178311 := pockCert 5178311 2 [(517831,1)] p517831 (by decide +kernel)
private theorem p5196731 : Nat.Prime 5196731 := pockCert 5196731 2 [(17,1), (397,1)] ⟨p17, p397⟩ (by decide +kernel)
private theorem p5198057 : Nat.Prime 5198057 := pockCert 5198057 2 [(37,1), (1033,1)] ⟨p37, p1033⟩ (by decide +kernel)
private theorem p5215421 : Nat.Prime 5215421 := pockCert 5215421 2 [(37253,1)] p37253 (by decide +kernel)
private theorem p5302747 : Nat.Prime 5302747 := pockCert 5302747 2 [(3637,1)] p3637 (by decide +kernel)
private theorem p5376521 : Nat.Prime 5376521 := pockCert 5376521 2 [(139,1), (967,1)] ⟨p139, p967⟩ (by decide +kernel)
private theorem p5584583 : Nat.Prime 5584583 := pockCert 5584583 2 [(64937,1)] p64937 (by decide +kernel)
private theorem p5698039 : Nat.Prime 5698039 := pockCert 5698039 2 [(949673,1)] p949673 (by decide +kernel)
private theorem p5915233 : Nat.Prime 5915233 := pockCert 5915233 5 [(2,5), (23,1), (47,1)] ⟨p2, p23, p47⟩ (by decide +kernel)
private theorem p6086599 : Nat.Prime 6086599 := pockCert 6086599 2 [(313,1), (463,1)] ⟨p313, p463⟩ (by decide +kernel)
private theorem p6119569 : Nat.Prime 6119569 := pockCert 6119569 17 [(2,4), (467,1)] ⟨p2, p467⟩ (by decide +kernel)
private theorem p6140219 : Nat.Prime 6140219 := pockCert 6140219 2 [(19069,1)] p19069 (by decide +kernel)
private theorem p6160361 : Nat.Prime 6160361 := pockCert 6160361 2 [(337,1), (457,1)] ⟨p337, p457⟩ (by decide +kernel)
private theorem p6208379 : Nat.Prime 6208379 := pockCert 6208379 2 [(37,1), (263,1)] ⟨p37, p263⟩ (by decide +kernel)
private theorem p6324911 : Nat.Prime 6324911 := pockCert 6324911 2 [(33289,1)] p33289 (by decide +kernel)
private theorem p6418981 : Nat.Prime 6418981 := pockCert 6418981 2 [(11887,1)] p11887 (by decide +kernel)
private theorem p6707681 : Nat.Prime 6707681 := pockCert 6707681 2 [(53,1), (113,1)] ⟨p53, p113⟩ (by decide +kernel)
private theorem p6767653 : Nat.Prime 6767653 := pockCert 6767653 2 [(563971,1)] p563971 (by decide +kernel)
private theorem p6850057 : Nat.Prime 6850057 := pockCert 6850057 2 [(4679,1)] p4679 (by decide +kernel)
private theorem p6901777 : Nat.Prime 6901777 := pockCert 6901777 2 [(41,1), (167,1)] ⟨p41, p167⟩ (by decide +kernel)
private theorem p6907247 : Nat.Prime 6907247 := pockCert 6907247 2 [(3453623,1)] p3453623 (by decide +kernel)
private theorem p6911207 : Nat.Prime 6911207 := pockCert 6911207 2 [(89,1), (947,1)] ⟨p89, p947⟩ (by decide +kernel)
private theorem p6962209 : Nat.Prime 6962209 := pockCert 6962209 13 [(2,5), (347,1)] ⟨p2, p347⟩ (by decide +kernel)
private theorem p7031357 : Nat.Prime 7031357 := pockCert 7031357 2 [(19751,1)] p19751 (by decide +kernel)
private theorem p7084333 : Nat.Prime 7084333 := pockCert 7084333 2 [(307,1), (641,1)] ⟨p307, p641⟩ (by decide +kernel)
private theorem p7253381 : Nat.Prime 7253381 := pockCert 7253381 2 [(11699,1)] p11699 (by decide +kernel)
private theorem p7373851 : Nat.Prime 7373851 := pockCert 7373851 2 [(41,1), (109,1)] ⟨p41, p109⟩ (by decide +kernel)
private theorem p7478137 : Nat.Prime 7478137 := pockCert 7478137 2 [(89,1), (389,1)] ⟨p89, p389⟩ (by decide +kernel)
private theorem p7531933 : Nat.Prime 7531933 := pockCert 7531933 2 [(627661,1)] p627661 (by decide +kernel)
private theorem p7814171 : Nat.Prime 7814171 := pockCert 7814171 2 [(31,1), (277,1)] ⟨p31, p277⟩ (by decide +kernel)
private theorem p7942387 : Nat.Prime 7942387 := pockCert 7942387 2 [(42701,1)] p42701 (by decide +kernel)
private theorem p8017819 : Nat.Prime 8017819 := pockCert 8017819 2 [(5081,1)] p5081 (by decide +kernel)
private theorem p8040503 : Nat.Prime 8040503 := pockCert 8040503 2 [(15643,1)] p15643 (by decide +kernel)
private theorem p8074723 : Nat.Prime 8074723 := pockCert 8074723 2 [(1345787,1)] p1345787 (by decide +kernel)
private theorem p8323457 : Nat.Prime 8323457 := pockCert 8323457 2 [(65027,1)] p65027 (by decide +kernel)
private theorem p8344627 : Nat.Prime 8344627 := pockCert 8344627 2 [(1390771,1)] p1390771 (by decide +kernel)
private theorem p8421799 : Nat.Prime 8421799 := pockCert 8421799 2 [(18229,1)] p18229 (by decide +kernel)
private theorem p8526151 : Nat.Prime 8526151 := pockCert 8526151 2 [(18947,1)] p18947 (by decide +kernel)
private theorem p8558743 : Nat.Prime 8558743 := pockCert 8558743 2 [(1426457,1)] p1426457 (by decide +kernel)
private theorem p8578711 : Nat.Prime 8578711 := pockCert 8578711 2 [(3,4), (89,1)] ⟨p3, p89⟩ (by decide +kernel)
private theorem p8586883 : Nat.Prime 8586883 := pockCert 8586883 2 [(6719,1)] p6719 (by decide +kernel)
private theorem p8770891 : Nat.Prime 8770891 := pockCert 8770891 2 [(292363,1)] p292363 (by decide +kernel)
private theorem p8814397 : Nat.Prime 8814397 := pockCert 8814397 2 [(691,1), (1063,1)] ⟨p691, p1063⟩ (by decide +kernel)
private theorem p8823553 : Nat.Prime 8823553 := pockCert 8823553 2 [(11489,1)] p11489 (by decide +kernel)
private theorem p8882803 : Nat.Prime 8882803 := pockCert 8882803 2 [(15919,1)] p15919 (by decide +kernel)
private theorem p8934017 : Nat.Prime 8934017 := pockCert 8934017 3 [(2,7), (13,2)] ⟨p2, p13⟩ (by decide +kernel)
private theorem p8971181 : Nat.Prime 8971181 := pockCert 8971181 2 [(617,1), (727,1)] ⟨p617, p727⟩ (by decide +kernel)
private theorem p9318833 : Nat.Prime 9318833 := pockCert 9318833 2 [(582427,1)] p582427 (by decide +kernel)
private theorem p9570271 : Nat.Prime 9570271 := pockCert 9570271 2 [(149,1), (2141,1)] ⟨p149, p2141⟩ (by decide +kernel)
private theorem p9673049 : Nat.Prime 9673049 := pockCert 9673049 2 [(41,1), (383,1)] ⟨p41, p383⟩ (by decide +kernel)
private theorem p10378477 : Nat.Prime 10378477 := pockCert 10378477 2 [(96097,1)] p96097 (by decide +kernel)
private theorem p10746763 : Nat.Prime 10746763 := pockCert 10746763 2 [(4751,1)] p4751 (by decide +kernel)
private theorem p10815799 : Nat.Prime 10815799 := pockCert 10815799 2 [(257519,1)] p257519 (by decide +kernel)
private theorem p11132903 : Nat.Prime 11132903 := pockCert 11132903 2 [(643,1), (787,1)] ⟨p643, p787⟩ (by decide +kernel)
private theorem p11653529 : Nat.Prime 11653529 := pockCert 11653529 2 [(1456691,1)] p1456691 (by decide +kernel)
private theorem p11820481 : Nat.Prime 11820481 := pockCert 11820481 11 [(2,6), (1759,1)] ⟨p2, p1759⟩ (by decide +kernel)
private theorem p11883491 : Nat.Prime 11883491 := pockCert 11883491 2 [(4229,1)] p4229 (by decide +kernel)
private theorem p12246623 : Nat.Prime 12246623 := pockCert 12246623 2 [(31727,1)] p31727 (by decide +kernel)
private theorem p12649823 : Nat.Prime 12649823 := pockCert 12649823 2 [(6324911,1)] p6324911 (by decide +kernel)
private theorem p12828113 : Nat.Prime 12828113 := pockCert 12828113 2 [(23,1), (3169,1)] ⟨p23, p3169⟩ (by decide +kernel)
private theorem p12912853 : Nat.Prime 12912853 := pockCert 12912853 2 [(127,1), (229,1)] ⟨p127, p229⟩ (by decide +kernel)
private theorem p12960581 : Nat.Prime 12960581 := pockCert 12960581 2 [(648029,1)] p648029 (by decide +kernel)
private theorem p13198439 : Nat.Prime 13198439 := pockCert 13198439 2 [(54539,1)] p54539 (by decide +kernel)
private theorem p13224611 : Nat.Prime 13224611 := pockCert 13224611 2 [(137,1), (197,1)] ⟨p137, p197⟩ (by decide +kernel)
private theorem p13332887 : Nat.Prime 13332887 := pockCert 13332887 2 [(952349,1)] p952349 (by decide +kernel)
private theorem p13445503 : Nat.Prime 13445503 := pockCert 13445503 2 [(7,2), (83,1)] ⟨p7, p83⟩ (by decide +kernel)
private theorem p13660043 : Nat.Prime 13660043 := pockCert 13660043 2 [(620911,1)] p620911 (by decide +kernel)
private theorem p13999423 : Nat.Prime 13999423 := pockCert 13999423 2 [(2333237,1)] p2333237 (by decide +kernel)
private theorem p14106299 : Nat.Prime 14106299 := pockCert 14106299 2 [(150067,1)] p150067 (by decide +kernel)
private theorem p14218549 : Nat.Prime 14218549 := pockCert 14218549 2 [(7547,1)] p7547 (by decide +kernel)
private theorem p14250461 : Nat.Prime 14250461 := pockCert 14250461 2 [(101789,1)] p101789 (by decide +kernel)
private theorem p14905951 : Nat.Prime 14905951 := pockCert 14905951 2 [(43,1), (2311,1)] ⟨p43, p2311⟩ (by decide +kernel)
private theorem p14997221 : Nat.Prime 14997221 := pockCert 14997221 2 [(107123,1)] p107123 (by decide +kernel)
private theorem p15088133 : Nat.Prime 15088133 := pockCert 15088133 2 [(56299,1)] p56299 (by decide +kernel)
private theorem p15153679 : Nat.Prime 15153679 := pockCert 15153679 2 [(59,1), (751,1)] ⟨p59, p751⟩ (by decide +kernel)
private theorem p15250271 : Nat.Prime 15250271 := pockCert 15250271 2 [(31123,1)] p31123 (by decide +kernel)
private theorem p15683879 : Nat.Prime 15683879 := pockCert 15683879 2 [(1120277,1)] p1120277 (by decide +kernel)
private theorem p15828053 : Nat.Prime 15828053 := pockCert 15828053 2 [(3957013,1)] p3957013 (by decide +kernel)
private theorem p16662293 : Nat.Prime 16662293 := pockCert 16662293 2 [(4165573,1)] p4165573 (by decide +kernel)
private theorem p16685813 : Nat.Prime 16685813 := pockCert 16685813 2 [(31,1), (941,1)] ⟨p31, p941⟩ (by decide +kernel)
private theorem p16747831 : Nat.Prime 16747831 := pockCert 16747831 2 [(5639,1)] p5639 (by decide +kernel)
private theorem p17134951 : Nat.Prime 17134951 := pockCert 17134951 2 [(16319,1)] p16319 (by decide +kernel)
private theorem p17258069 : Nat.Prime 17258069 := pockCert 17258069 2 [(27481,1)] p27481 (by decide +kernel)
private theorem p17472541 : Nat.Prime 17472541 := pockCert 17472541 2 [(291209,1)] p291209 (by decide +kernel)
private theorem p17854951 : Nat.Prime 17854951 := pockCert 17854951 2 [(119033,1)] p119033 (by decide +kernel)
private theorem p18318127 : Nat.Prime 18318127 := pockCert 18318127 2 [(3053021,1)] p3053021 (by decide +kernel)
private theorem p18328157 : Nat.Prime 18328157 := pockCert 18328157 2 [(8501,1)] p8501 (by decide +kernel)
private theorem p18623831 : Nat.Prime 18623831 := pockCert 18623831 2 [(1862383,1)] p1862383 (by decide +kernel)
private theorem p18856693 : Nat.Prime 18856693 := pockCert 18856693 2 [(174599,1)] p174599 (by decide +kernel)
private theorem p19239851 : Nat.Prime 19239851 := pockCert 19239851 2 [(7853,1)] p7853 (by decide +kernel)
private theorem p19969259 : Nat.Prime 19969259 := pockCert 19969259 2 [(229,1), (739,1)] ⟨p229, p739⟩ (by decide +kernel)
private theorem p20473429 : Nat.Prime 20473429 := pockCert 20473429 2 [(10867,1)] p10867 (by decide +kernel)
private theorem p20668799 : Nat.Prime 20668799 := pockCert 20668799 2 [(94811,1)] p94811 (by decide +kernel)
private theorem p20678401 : Nat.Prime 20678401 := pockCert 20678401 11 [(2,8), (359,1)] ⟨p2, p359⟩ (by decide +kernel)
private theorem p21435163 : Nat.Prime 21435163 := pockCert 21435163 2 [(510361,1)] p510361 (by decide +kernel)
private theorem p21574877 : Nat.Prime 21574877 := pockCert 21574877 2 [(20051,1)] p20051 (by decide +kernel)
private theorem p22111447 : Nat.Prime 22111447 := pockCert 22111447 2 [(75209,1)] p75209 (by decide +kernel)
private theorem p22284553 : Nat.Prime 22284553 := pockCert 22284553 2 [(193,1), (283,1)] ⟨p193, p283⟩ (by decide +kernel)
private theorem p22338293 : Nat.Prime 22338293 := pockCert 22338293 2 [(113,1), (677,1)] ⟨p113, p677⟩ (by decide +kernel)
private theorem p22902133 : Nat.Prime 22902133 := pockCert 22902133 2 [(173501,1)] p173501 (by decide +kernel)
private theorem p23563829 : Nat.Prime 23563829 := pockCert 23563829 2 [(136999,1)] p136999 (by decide +kernel)
private theorem p23766983 : Nat.Prime 23766983 := pockCert 23766983 2 [(11883491,1)] p11883491 (by decide +kernel)
private theorem p24076511 : Nat.Prime 24076511 := pockCert 24076511 2 [(2407651,1)] p2407651 (by decide +kernel)
private theorem p25026871 : Nat.Prime 25026871 := pockCert 25026871 3 [(181,1), (419,1)] ⟨p181, p419⟩ (by decide +kernel)
private theorem p25088513 : Nat.Prime 25088513 := pockCert 25088513 3 [(2,9), (2579,1)] ⟨p2, p2579⟩ (by decide +kernel)
private theorem p25299647 : Nat.Prime 25299647 := pockCert 25299647 2 [(12649823,1)] p12649823 (by decide +kernel)
private theorem p25482701 : Nat.Prime 25482701 := pockCert 25482701 2 [(254827,1)] p254827 (by decide +kernel)
private theorem p25666811 : Nat.Prime 25666811 := pockCert 25666811 2 [(179,1), (1103,1)] ⟨p179, p1103⟩ (by decide +kernel)
private theorem p25996939 : Nat.Prime 25996939 := pockCert 25996939 2 [(5879,1)] p5879 (by decide +kernel)
private theorem p26197021 : Nat.Prime 26197021 := pockCert 26197021 2 [(103,1), (157,1)] ⟨p103, p157⟩ (by decide +kernel)
private theorem p26263477 : Nat.Prime 26263477 := pockCert 26263477 2 [(173,1), (4217,1)] ⟨p173, p4217⟩ (by decide +kernel)
private theorem p26328493 : Nat.Prime 26328493 := pockCert 26328493 2 [(13799,1)] p13799 (by decide +kernel)
private theorem p26714161 : Nat.Prime 26714161 := pockCert 26714161 7 [(2,4), (3373,1)] ⟨p2, p3373⟩ (by decide +kernel)
private theorem p26739721 : Nat.Prime 26739721 := pockCert 26739721 3 [(3,6), (131,1)] ⟨p3, p131⟩ (by decide +kernel)
private theorem p26819927 : Nat.Prime 26819927 := pockCert 26819927 2 [(7949,1)] p7949 (by decide +kernel)
private theorem p27414209 : Nat.Prime 27414209 := pockCert 27414209 2 [(179,1), (2393,1)] ⟨p179, p2393⟩ (by decide +kernel)
private theorem p29804303 : Nat.Prime 29804303 := pockCert 29804303 2 [(1354741,1)] p1354741 (by decide +kernel)
private theorem p29913713 : Nat.Prime 29913713 := pockCert 29913713 2 [(379,1), (4933,1)] ⟨p379, p4933⟩ (by decide +kernel)
private theorem p30188099 : Nat.Prime 30188099 := pockCert 30188099 2 [(656263,1)] p656263 (by decide +kernel)
private theorem p31519769 : Nat.Prime 31519769 := pockCert 31519769 2 [(113,1), (293,1)] ⟨p113, p293⟩ (by decide +kernel)
private theorem p32229619 : Nat.Prime 32229619 := pockCert 32229619 2 [(53,1), (2357,1)] ⟨p53, p2357⟩ (by decide +kernel)
private theorem p32944057 : Nat.Prime 32944057 := pockCert 32944057 2 [(6047,1)] p6047 (by decide +kernel)
private theorem p33005633 : Nat.Prime 33005633 := pockCert 33005633 2 [(173,1), (271,1)] ⟨p173, p271⟩ (by decide +kernel)
private theorem p33189281 : Nat.Prime 33189281 := pockCert 33189281 2 [(207433,1)] p207433 (by decide +kernel)
private theorem p33309131 : Nat.Prime 33309131 := pockCert 33309131 2 [(3330913,1)] p3330913 (by decide +kernel)
private theorem p33371627 : Nat.Prime 33371627 := pockCert 33371627 2 [(16685813,1)] p16685813 (by decide +kernel)
private theorem p33751169 : Nat.Prime 33751169 := pockCert 33751169 2 [(23971,1)] p23971 (by decide +kernel)
private theorem p33954299 : Nat.Prime 33954299 := pockCert 33954299 2 [(761,1), (3187,1)] ⟨p761, p3187⟩ (by decide +kernel)
private theorem p34392041 : Nat.Prime 34392041 := pockCert 34392041 2 [(859801,1)] p859801 (by decide +kernel)
private theorem p34957597 : Nat.Prime 34957597 := pockCert 34957597 2 [(937,1), (3109,1)] ⟨p937, p3109⟩ (by decide +kernel)
private theorem p35430067 : Nat.Prime 35430067 := pockCert 35430067 2 [(281191,1)] p281191 (by decide +kernel)
private theorem p35742737 : Nat.Prime 35742737 := pockCert 35742737 2 [(97127,1)] p97127 (by decide +kernel)
private theorem p37517461 : Nat.Prime 37517461 := pockCert 37517461 2 [(101,1), (151,1)] ⟨p101, p151⟩ (by decide +kernel)
private theorem p38111063 : Nat.Prime 38111063 := pockCert 38111063 2 [(1732321,1)] p1732321 (by decide +kernel)
private theorem p39215831 : Nat.Prime 39215831 := pockCert 39215831 2 [(29,2), (4663,1)] ⟨p29, p4663⟩ (by decide +kernel)
private theorem p39554621 : Nat.Prime 39554621 := pockCert 39554621 2 [(359,1), (787,1)] ⟨p359, p787⟩ (by decide +kernel)
private theorem p40845331 : Nat.Prime 40845331 := pockCert 40845331 2 [(151279,1)] p151279 (by decide +kernel)
private theorem p41337599 : Nat.Prime 41337599 := pockCert 41337599 2 [(20668799,1)] p20668799 (by decide +kernel)
private theorem p42054671 : Nat.Prime 42054671 := pockCert 42054671 2 [(199,1), (3019,1)] ⟨p199, p3019⟩ (by decide +kernel)
private theorem p44360243 : Nat.Prime 44360243 := pockCert 44360243 2 [(1304713,1)] p1304713 (by decide +kernel)
private theorem p44577779 : Nat.Prime 44577779 := pockCert 44577779 2 [(6907,1)] p6907 (by decide +kernel)
private theorem p44676587 : Nat.Prime 44676587 := pockCert 44676587 2 [(22338293,1)] p22338293 (by decide +kernel)
private theorem p45182927 : Nat.Prime 45182927 := pockCert 45182927 2 [(10099,1)] p10099 (by decide +kernel)
private theorem p45362531 : Nat.Prime 45362531 := pockCert 45362531 2 [(41617,1)] p41617 (by decide +kernel)
private theorem p46238593 : Nat.Prime 46238593 := pockCert 46238593 2 [(120413,1)] p120413 (by decide +kernel)
private theorem p46628719 : Nat.Prime 46628719 := pockCert 46628719 2 [(197,1), (383,1)] ⟨p197, p383⟩ (by decide +kernel)
private theorem p47127659 : Nat.Prime 47127659 := pockCert 47127659 2 [(23563829,1)] p23563829 (by decide +kernel)
private theorem p47409377 : Nat.Prime 47409377 := pockCert 47409377 2 [(113,1), (1873,1)] ⟨p113, p1873⟩ (by decide +kernel)
private theorem p48153023 : Nat.Prime 48153023 := pockCert 48153023 2 [(24076511,1)] p24076511 (by decide +kernel)
private theorem p48448339 : Nat.Prime 48448339 := pockCert 48448339 2 [(8074723,1)] p8074723 (by decide +kernel)
private theorem p49890079 : Nat.Prime 49890079 := pockCert 49890079 2 [(395953,1)] p395953 (by decide +kernel)
private theorem p50431411 : Nat.Prime 50431411 := pockCert 50431411 3 [(3,4), (2707,1)] ⟨p3, p2707⟩ (by decide +kernel)
private theorem p50452711 : Nat.Prime 50452711 := pockCert 50452711 2 [(21841,1)] p21841 (by decide +kernel)
private theorem p51461749 : Nat.Prime 51461749 := pockCert 51461749 2 [(109961,1)] p109961 (by decide +kernel)
private theorem p51574223 : Nat.Prime 51574223 := pockCert 51574223 2 [(33797,1)] p33797 (by decide +kernel)
private theorem p53421653 : Nat.Prime 53421653 := pockCert 53421653 2 [(310591,1)] p310591 (by decide +kernel)
private theorem p53844809 : Nat.Prime 53844809 := pockCert 53844809 2 [(167,1), (983,1)] ⟨p167, p983⟩ (by decide +kernel)
private theorem p54588203 : Nat.Prime 54588203 := pockCert 54588203 2 [(31627,1)] p31627 (by decide +kernel)
private theorem p55280597 : Nat.Prime 55280597 := pockCert 55280597 2 [(14411,1)] p14411 (by decide +kernel)
private theorem p55329647 : Nat.Prime 55329647 := pockCert 55329647 2 [(26833,1)] p26833 (by decide +kernel)
private theorem p55912999 : Nat.Prime 55912999 := pockCert 55912999 2 [(9318833,1)] p9318833 (by decide +kernel)
private theorem p57424907 : Nat.Prime 57424907 := pockCert 57424907 2 [(11,2), (311,1)] ⟨p11, p311⟩ (by decide +kernel)
private theorem p57810167 : Nat.Prime 57810167 := pockCert 57810167 2 [(58631,1)] p58631 (by decide +kernel)
private theorem p58712593 : Nat.Prime 58712593 := pockCert 58712593 2 [(1223179,1)] p1223179 (by decide +kernel)
private theorem p59171093 : Nat.Prime 59171093 := pockCert 59171093 2 [(778567,1)] p778567 (by decide +kernel)
private theorem p59608607 : Nat.Prime 59608607 := pockCert 59608607 2 [(29804303,1)] p29804303 (by decide +kernel)
private theorem p60983449 : Nat.Prime 60983449 := pockCert 60983449 2 [(81967,1)] p81967 (by decide +kernel)
private theorem p61011103 : Nat.Prime 61011103 := pockCert 61011103 2 [(89,1), (1873,1)] ⟨p89, p1873⟩ (by decide +kernel)
private theorem p61204883 : Nat.Prime 61204883 := pockCert 61204883 2 [(20173,1)] p20173 (by decide +kernel)
private theorem p61836233 : Nat.Prime 61836233 := pockCert 61836233 2 [(2137,1), (3617,1)] ⟨p2137, p3617⟩ (by decide +kernel)
private theorem p62232167 : Nat.Prime 62232167 := pockCert 62232167 2 [(61861,1)] p61861 (by decide +kernel)
private theorem p62306659 : Nat.Prime 62306659 := pockCert 62306659 2 [(128203,1)] p128203 (by decide +kernel)
private theorem p62895527 : Nat.Prime 62895527 := pockCert 62895527 2 [(8291,1)] p8291 (by decide +kernel)
private theorem p63575857 : Nat.Prime 63575857 := pockCert 63575857 2 [(441499,1)] p441499 (by decide +kernel)
private theorem p64779599 : Nat.Prime 64779599 := pockCert 64779599 2 [(2491523,1)] p2491523 (by decide +kernel)
private theorem p64877551 : Nat.Prime 64877551 := pockCert 64877551 2 [(617,1), (701,1)] ⟨p617, p701⟩ (by decide +kernel)
private theorem p67139557 : Nat.Prime 67139557 := pockCert 67139557 2 [(191,1), (2663,1)] ⟨p191, p2663⟩ (by decide +kernel)
private theorem p67390709 : Nat.Prime 67390709 := pockCert 67390709 2 [(19891,1)] p19891 (by decide +kernel)
private theorem p68757889 : Nat.Prime 68757889 := pockCert 68757889 2 [(179057,1)] p179057 (by decide +kernel)
private theorem p68784083 : Nat.Prime 68784083 := pockCert 68784083 2 [(34392041,1)] p34392041 (by decide +kernel)
private theorem p69078431 : Nat.Prime 69078431 := pockCert 69078431 2 [(157,1), (1913,1)] ⟨p157, p1913⟩ (by decide +kernel)
private theorem p70334821 : Nat.Prime 70334821 := pockCert 70334821 2 [(379,1), (1031,1)] ⟨p379, p1031⟩ (by decide +kernel)
private theorem p71707549 : Nat.Prime 71707549 := pockCert 71707549 2 [(2,2), (3,1), (11,1), (107,1)] ⟨p2, p3, p11, p107⟩ (by decide +kernel)
private theorem p72493901 : Nat.Prime 72493901 := pockCert 72493901 2 [(724939,1)] p724939 (by decide +kernel)
private theorem p76222127 : Nat.Prime 76222127 := pockCert 76222127 2 [(38111063,1)] p38111063 (by decide +kernel)
private theorem p76276237 : Nat.Prime 76276237 := pockCert 76276237 2 [(229,1), (677,1)] ⟨p229, p677⟩ (by decide +kernel)
private theorem p79423871 : Nat.Prime 79423871 := pockCert 79423871 2 [(7942387,1)] p7942387 (by decide +kernel)
private theorem p80178191 : Nat.Prime 80178191 := pockCert 80178191 2 [(8017819,1)] p8017819 (by decide +kernel)
private theorem p82695001 : Nat.Prime 82695001 := pockCert 82695001 2 [(5,4), (149,1)] ⟨p5, p149⟩ (by decide +kernel)
private theorem p85312061 : Nat.Prime 85312061 := pockCert 85312061 2 [(191,1), (971,1)] ⟨p191, p971⟩ (by decide +kernel)
private theorem p85587431 : Nat.Prime 85587431 := pockCert 85587431 2 [(8558743,1)] p8558743 (by decide +kernel)
private theorem p87026683 : Nat.Prime 87026683 := pockCert 87026683 2 [(353767,1)] p353767 (by decide +kernel)
private theorem p87970313 : Nat.Prime 87970313 := pockCert 87970313 2 [(9587,1)] p9587 (by decide +kernel)
private theorem p88152563 : Nat.Prime 88152563 := pockCert 88152563 2 [(42751,1)] p42751 (by decide +kernel)
private theorem p88207991 : Nat.Prime 88207991 := pockCert 88207991 2 [(29501,1)] p29501 (by decide +kernel)
private theorem p89743273 : Nat.Prime 89743273 := pockCert 89743273 2 [(219959,1)] p219959 (by decide +kernel)
private theorem p94085833 : Nat.Prime 94085833 := pockCert 94085833 2 [(3920243,1)] p3920243 (by decide +kernel)
private theorem p102277501 : Nat.Prime 102277501 := pockCert 102277501 2 [(5,4), (1049,1)] ⟨p5, p1049⟩ (by decide +kernel)
private theorem p102794411 : Nat.Prime 102794411 := pockCert 102794411 2 [(35569,1)] p35569 (by decide +kernel)
private theorem p106814551 : Nat.Prime 106814551 := pockCert 106814551 2 [(109,1), (139,1)] ⟨p109, p139⟩ (by decide +kernel)
private theorem p106843307 : Nat.Prime 106843307 := pockCert 106843307 2 [(53421653,1)] p53421653 (by decide +kernel)
private theorem p107689619 : Nat.Prime 107689619 := pockCert 107689619 2 [(53844809,1)] p53844809 (by decide +kernel)
private theorem p109176407 : Nat.Prime 109176407 := pockCert 109176407 2 [(54588203,1)] p54588203 (by decide +kernel)
private theorem p111612671 : Nat.Prime 111612671 := pockCert 111612671 2 [(211,1), (313,1)] ⟨p211, p313⟩ (by decide +kernel)
private theorem p112800431 : Nat.Prime 112800431 := pockCert 112800431 2 [(41,1), (53,1), (179,1)] ⟨p41, p53, p179⟩ (by decide +kernel)
private theorem p115621691 : Nat.Prime 115621691 := pockCert 115621691 2 [(502703,1)] p502703 (by decide +kernel)
private theorem p120518903 : Nat.Prime 120518903 := pockCert 120518903 2 [(78977,1)] p78977 (by decide +kernel)
private theorem p121908893 : Nat.Prime 121908893 := pockCert 121908893 2 [(4353889,1)] p4353889 (by decide +kernel)
private theorem p122409767 : Nat.Prime 122409767 := pockCert 122409767 2 [(61204883,1)] p61204883 (by decide +kernel)
private theorem p126197899 : Nat.Prime 126197899 := pockCert 126197899 3 [(2,1), (3,1), (37,1), (61,1)] ⟨p2, p3, p37, p61⟩ (by decide +kernel)
private theorem p128296463 : Nat.Prime 128296463 := pockCert 128296463 2 [(101,1), (2213,1)] ⟨p101, p2213⟩ (by decide +kernel)
private theorem p133871747 : Nat.Prime 133871747 := pockCert 133871747 2 [(1262941,1)] p1262941 (by decide +kernel)
private theorem p137025277 : Nat.Prime 137025277 := pockCert 137025277 2 [(187193,1)] p187193 (by decide +kernel)
private theorem p143254541 : Nat.Prime 143254541 := pockCert 143254541 2 [(13,2), (3853,1)] ⟨p13, p3853⟩ (by decide +kernel)
private theorem p143383237 : Nat.Prime 143383237 := pockCert 143383237 2 [(2,2), (3,1), (17,1), (101,1)] ⟨p2, p3, p17, p101⟩ (by decide +kernel)
private theorem p144121499 : Nat.Prime 144121499 := pockCert 144121499 2 [(3792671,1)] p3792671 (by decide +kernel)
private theorem p145528651 : Nat.Prime 145528651 := pockCert 145528651 2 [(35933,1)] p35933 (by decide +kernel)
private theorem p150118691 : Nat.Prime 150118691 := pockCert 150118691 2 [(95617,1)] p95617 (by decide +kernel)
private theorem p154099201 : Nat.Prime 154099201 := pockCert 154099201 31 [(2,9), (4013,1)] ⟨p2, p4013⟩ (by decide +kernel)
private theorem p154283263 : Nat.Prime 154283263 := pockCert 154283263 2 [(30869,1)] p30869 (by decide +kernel)
private theorem p158153953 : Nat.Prime 158153953 := pockCert 158153953 2 [(149767,1)] p149767 (by decide +kernel)
private theorem p165702527 : Nat.Prime 165702527 := pockCert 165702527 2 [(7531933,1)] p7531933 (by decide +kernel)
private theorem p166343171 : Nat.Prime 166343171 := pockCert 166343171 2 [(2376331,1)] p2376331 (by decide +kernel)
private theorem p167190091 : Nat.Prime 167190091 := pockCert 167190091 2 [(71,1), (1481,1)] ⟨p71, p1481⟩ (by decide +kernel)
private theorem p168050461 : Nat.Prime 168050461 := pockCert 168050461 2 [(2,2), (3,1), (5,1), (239,1)] ⟨p2, p3, p5, p239⟩ (by decide +kernel)
private theorem p169013419 : Nat.Prime 169013419 := pockCert 169013419 2 [(4024129,1)] p4024129 (by decide +kernel)
private theorem p176415983 : Nat.Prime 176415983 := pockCert 176415983 2 [(88207991,1)] p88207991 (by decide +kernel)
private theorem p176522579 : Nat.Prime 176522579 := pockCert 176522579 2 [(1951,1), (2381,1)] ⟨p1951, p2381⟩ (by decide +kernel)
private theorem p183692471 : Nat.Prime 183692471 := pockCert 183692471 2 [(283,1), (4993,1)] ⟨p283, p4993⟩ (by decide +kernel)
private theorem p192452411 : Nat.Prime 192452411 := pockCert 192452411 2 [(103,1), (379,1)] ⟨p103, p379⟩ (by decide +kernel)
private theorem p193500539 : Nat.Prime 193500539 := pockCert 193500539 2 [(11,2), (1109,1)] ⟨p11, p1109⟩ (by decide +kernel)
private theorem p194446333 : Nat.Prime 194446333 := pockCert 194446333 3 [(3,4), (113,2)] ⟨p3, p113⟩ (by decide +kernel)
private theorem p197664343 : Nat.Prime 197664343 := pockCert 197664343 2 [(32944057,1)] p32944057 (by decide +kernel)
private theorem p198920411 : Nat.Prime 198920411 := pockCert 198920411 2 [(1530157,1)] p1530157 (by decide +kernel)
private theorem p199135687 : Nat.Prime 199135687 := pockCert 199135687 2 [(33189281,1)] p33189281 (by decide +kernel)
private theorem p199315741 : Nat.Prime 199315741 := pockCert 199315741 2 [(2,2), (3,1), (5,1), (13,1), (31,1)] ⟨p2, p3, p5, p13, p31⟩ (by decide +kernel)
private theorem p207188951 : Nat.Prime 207188951 := pockCert 207188951 2 [(4143779,1)] p4143779 (by decide +kernel)
private theorem p208501087 : Nat.Prime 208501087 := pockCert 208501087 2 [(318809,1)] p318809 (by decide +kernel)
private theorem p209745583 : Nat.Prime 209745583 := pockCert 209745583 2 [(34957597,1)] p34957597 (by decide +kernel)
private theorem p214908877 : Nat.Prime 214908877 := pockCert 214908877 2 [(3,4), (197,1)] ⟨p3, p197⟩ (by decide +kernel)
private theorem p218298089 : Nat.Prime 218298089 := pockCert 218298089 2 [(271,1), (5923,1)] ⟨p271, p5923⟩ (by decide +kernel)
private theorem p218417161 : Nat.Prime 218417161 := pockCert 218417161 11 [(2,3), (3,1), (5,1), (13,1), (19,1)] ⟨p2, p3, p5, p13, p19⟩ (by decide +kernel)
private theorem p222241069 : Nat.Prime 222241069 := pockCert 222241069 10 [(2,2), (3,2), (7,2), (17,1)] ⟨p2, p3, p7, p17⟩ (by decide +kernel)
private theorem p233668219 : Nat.Prime 233668219 := pockCert 233668219 2 [(2113,1), (2633,1)] ⟨p2113, p2633⟩ (by decide +kernel)
private theorem p241612967 : Nat.Prime 241612967 := pockCert 241612967 2 [(17258069,1)] p17258069 (by decide +kernel)
private theorem p244044413 : Nat.Prime 244044413 := pockCert 244044413 2 [(61011103,1)] p61011103 (by decide +kernel)
private theorem p245805281 : Nat.Prime 245805281 := pockCert 245805281 6 [(2,5), (5,1), (7,1), (19,1)] ⟨p2, p5, p7, p19⟩ (by decide +kernel)
private theorem p248967287 : Nat.Prime 248967287 := pockCert 248967287 2 [(297097,1)] p297097 (by decide +kernel)
private theorem p253370003 : Nat.Prime 253370003 := pockCert 253370003 2 [(148517,1)] p148517 (by decide +kernel)
private theorem p262508633 : Nat.Prime 262508633 := pockCert 262508633 3 [(2,3), (5869,1)] ⟨p2, p5869⟩ (by decide +kernel)
private theorem p265207951 : Nat.Prime 265207951 := pockCert 265207951 2 [(59,1), (1427,1)] ⟨p59, p1427⟩ (by decide +kernel)
private theorem p265479821 : Nat.Prime 265479821 := pockCert 265479821 2 [(780823,1)] p780823 (by decide +kernel)
private theorem p268558229 : Nat.Prime 268558229 := pockCert 268558229 2 [(67139557,1)] p67139557 (by decide +kernel)
private theorem p272387263 : Nat.Prime 272387263 := pockCert 272387263 2 [(35831,1)] p35831 (by decide +kernel)
private theorem p284329327 : Nat.Prime 284329327 := pockCert 284329327 2 [(73243,1)] p73243 (by decide +kernel)
private theorem p285175409 : Nat.Prime 285175409 := pockCert 285175409 3 [(2,4), (7,1), (17,1), (19,1)] ⟨p2, p7, p17, p19⟩ (by decide +kernel)
private theorem p287466631 : Nat.Prime 287466631 := pockCert 287466631 2 [(311,1), (2801,1)] ⟨p311, p2801⟩ (by decide +kernel)
private theorem p293531317 : Nat.Prime 293531317 := pockCert 293531317 2 [(151,1), (733,1)] ⟨p151, p733⟩ (by decide +kernel)
private theorem p293933053 : Nat.Prime 293933053 := pockCert 293933053 2 [(1166401,1)] p1166401 (by decide +kernel)
private theorem p307611571 : Nat.Prime 307611571 := pockCert 307611571 2 [(1464817,1)] p1464817 (by decide +kernel)
private theorem p311492273 : Nat.Prime 311492273 := pockCert 311492273 2 [(349,1), (613,1)] ⟨p349, p613⟩ (by decide +kernel)
private theorem p314385101 : Nat.Prime 314385101 := pockCert 314385101 2 [(3143851,1)] p3143851 (by decide +kernel)
private theorem p315138671 : Nat.Prime 315138671 := pockCert 315138671 2 [(409271,1)] p409271 (by decide +kernel)
private theorem p317772841 : Nat.Prime 317772841 := pockCert 317772841 2 [(7,2), (17,3)] ⟨p7, p17⟩ (by decide +kernel)
private theorem p334293761 : Nat.Prime 334293761 := pockCert 334293761 2 [(261167,1)] p261167 (by decide +kernel)
private theorem p338383403 : Nat.Prime 338383403 := pockCert 338383403 2 [(1421779,1)] p1421779 (by decide +kernel)
private theorem p338514521 : Nat.Prime 338514521 := pockCert 338514521 2 [(541,1), (15643,1)] ⟨p541, p15643⟩ (by decide +kernel)
private theorem p346244147 : Nat.Prime 346244147 := pockCert 346244147 2 [(5584583,1)] p5584583 (by decide +kernel)
private theorem p349326959 : Nat.Prime 349326959 := pockCert 349326959 2 [(131,1), (211,1)] ⟨p131, p211⟩ (by decide +kernel)
private theorem p351711271 : Nat.Prime 351711271 := pockCert 351711271 2 [(105619,1)] p105619 (by decide +kernel)
private theorem p365389943 : Nat.Prime 365389943 := pockCert 365389943 2 [(10746763,1)] p10746763 (by decide +kernel)
private theorem p375481801 : Nat.Prime 375481801 := pockCert 375481801 11 [(2,3), (3,2), (5,2), (19,1)] ⟨p2, p3, p5, p19⟩ (by decide +kernel)
private theorem p381954917 : Nat.Prime 381954917 := pockCert 381954917 2 [(113,1), (1979,1)] ⟨p113, p1979⟩ (by decide +kernel)
private theorem p382759499 : Nat.Prime 382759499 := pockCert 382759499 2 [(172259,1)] p172259 (by decide +kernel)
private theorem p390882977 : Nat.Prime 390882977 := pockCert 390882977 2 [(48281,1)] p48281 (by decide +kernel)
private theorem p400344751 : Nat.Prime 400344751 := pockCert 400344751 7 [(2,1), (3,2), (5,3), (13,1)] ⟨p2, p3, p5, p13⟩ (by decide +kernel)
private theorem p403431671 : Nat.Prime 403431671 := pockCert 403431671 2 [(421,1), (1213,1)] ⟨p421, p1213⟩ (by decide +kernel)
private theorem p404011057 : Nat.Prime 404011057 := pockCert 404011057 2 [(106543,1)] p106543 (by decide +kernel)
private theorem p412704499 : Nat.Prime 412704499 := pockCert 412704499 2 [(68784083,1)] p68784083 (by decide +kernel)
private theorem p413425429 : Nat.Prime 413425429 := pockCert 413425429 2 [(2650163,1)] p2650163 (by decide +kernel)
private theorem p430231601 : Nat.Prime 430231601 := pockCert 430231601 3 [(2,4), (5,2), (71,1)] ⟨p2, p5, p71⟩ (by decide +kernel)
private theorem p431725337 : Nat.Prime 431725337 := pockCert 431725337 2 [(569,1), (797,1)] ⟨p569, p797⟩ (by decide +kernel)
private theorem p442706947 : Nat.Prime 442706947 := pockCert 442706947 2 [(6707681,1)] p6707681 (by decide +kernel)
private theorem p442768309 : Nat.Prime 442768309 := pockCert 442768309 2 [(2,2), (3,1), (23,1), (211,1)] ⟨p2, p3, p23, p211⟩ (by decide +kernel)
private theorem p477025397 : Nat.Prime 477025397 := pockCert 477025397 2 [(2,2), (31,1), (563,1)] ⟨p2, p31, p563⟩ (by decide +kernel)
private theorem p494280257 : Nat.Prime 494280257 := pockCert 494280257 2 [(188369,1)] p188369 (by decide +kernel)
private theorem p508946617 : Nat.Prime 508946617 := pockCert 508946617 2 [(372037,1)] p372037 (by decide +kernel)
private theorem p521559193 : Nat.Prime 521559193 := pockCert 521559193 2 [(282229,1)] p282229 (by decide +kernel)
private theorem p527971151 : Nat.Prime 527971151 := pockCert 527971151 2 [(1508489,1)] p1508489 (by decide +kernel)
private theorem p530959643 : Nat.Prime 530959643 := pockCert 530959643 2 [(265479821,1)] p265479821 (by decide +kernel)
private theorem p545661859 : Nat.Prime 545661859 := pockCert 545661859 2 [(114973,1)] p114973 (by decide +kernel)
private theorem p552133003 : Nat.Prime 552133003 := pockCert 552133003 2 [(2968457,1)] p2968457 (by decide +kernel)
private theorem p558720367 : Nat.Prime 558720367 := pockCert 558720367 2 [(2271221,1)] p2271221 (by decide +kernel)
private theorem p574705279 : Nat.Prime 574705279 := pockCert 574705279 2 [(61,1), (3251,1)] ⟨p61, p3251⟩ (by decide +kernel)
private theorem p583152721 : Nat.Prime 583152721 := pockCert 583152721 2 [(30757,1)] p30757 (by decide +kernel)
private theorem p586085329 : Nat.Prime 586085329 := pockCert 586085329 2 [(37,2), (991,1)] ⟨p37, p991⟩ (by decide +kernel)
private theorem p625325383 : Nat.Prime 625325383 := pockCert 625325383 3 [(3,2), (11,1), (17,1), (37,1)] ⟨p3, p11, p17, p37⟩ (by decide +kernel)
private theorem p632615813 : Nat.Prime 632615813 := pockCert 632615813 2 [(158153953,1)] p158153953 (by decide +kernel)
private theorem p641640497 : Nat.Prime 641640497 := pockCert 641640497 2 [(7,3), (2719,1)] ⟨p7, p2719⟩ (by decide +kernel)
private theorem p644378039 : Nat.Prime 644378039 := pockCert 644378039 2 [(213229,1)] p213229 (by decide +kernel)
private theorem p645464059 : Nat.Prime 645464059 := pockCert 645464059 2 [(227,1), (457,1)] ⟨p227, p457⟩ (by decide +kernel)
private theorem p650725937 : Nat.Prime 650725937 := pockCert 650725937 2 [(252611,1)] p252611 (by decide +kernel)
private theorem p676732547 : Nat.Prime 676732547 := pockCert 676732547 2 [(127541,1)] p127541 (by decide +kernel)
private theorem p758374381 : Nat.Prime 758374381 := pockCert 758374381 2 [(1404397,1)] p1404397 (by decide +kernel)
private theorem p762766673 : Nat.Prime 762766673 := pockCert 762766673 2 [(487,1), (1847,1)] ⟨p487, p1847⟩ (by decide +kernel)
private theorem p788782829 : Nat.Prime 788782829 := pockCert 788782829 2 [(85999,1)] p85999 (by decide +kernel)
private theorem p824317027 : Nat.Prime 824317027 := pockCert 824317027 2 [(2,1), (3,1), (13,1), (641,1)] ⟨p2, p3, p13, p641⟩ (by decide +kernel)
private theorem p828941173 : Nat.Prime 828941173 := pockCert 828941173 2 [(69078431,1)] p69078431 (by decide +kernel)
private theorem p918208901 : Nat.Prime 918208901 := pockCert 918208901 2 [(607,1), (2161,1)] ⟨p607, p2161⟩ (by decide +kernel)
private theorem p931246163 : Nat.Prime 931246163 := pockCert 931246163 2 [(227,1), (1567,1)] ⟨p227, p1567⟩ (by decide +kernel)
private theorem p938868589 : Nat.Prime 938868589 := pockCert 938868589 2 [(67,1), (3271,1)] ⟨p67, p3271⟩ (by decide +kernel)
private theorem p945372101 : Nat.Prime 945372101 := pockCert 945372101 2 [(71,1), (2833,1)] ⟨p71, p2833⟩ (by decide +kernel)
private theorem p967450927 : Nat.Prime 967450927 := pockCert 967450927 2 [(729601,1)] p729601 (by decide +kernel)
private theorem p978896437 : Nat.Prime 978896437 := pockCert 978896437 2 [(11653529,1)] p11653529 (by decide +kernel)
private theorem p995420989 : Nat.Prime 995420989 := pockCert 995420989 2 [(719,1), (4273,1)] ⟨p719, p4273⟩ (by decide +kernel)
private theorem p1019771827 : Nat.Prime 1019771827 := pockCert 1019771827 2 [(2719,1), (3677,1)] ⟨p2719, p3677⟩ (by decide +kernel)
private theorem p1025305579 : Nat.Prime 1025305579 := pockCert 1025305579 2 [(5178311,1)] p5178311 (by decide +kernel)
private theorem p1064317769 : Nat.Prime 1064317769 := pockCert 1064317769 2 [(3093947,1)] p3093947 (by decide +kernel)
private theorem p1093655551 : Nat.Prime 1093655551 := pockCert 1093655551 2 [(3,1), (5,2), (13,1), (43,1)] ⟨p3, p5, p13, p43⟩ (by decide +kernel)
private theorem p1108987177 : Nat.Prime 1108987177 := pockCert 1108987177 2 [(4200709,1)] p4200709 (by decide +kernel)
private theorem p1110614023 : Nat.Prime 1110614023 := pockCert 1110614023 2 [(8814397,1)] p8814397 (by decide +kernel)
private theorem p1132250333 : Nat.Prime 1132250333 := pockCert 1132250333 2 [(2,2), (18401,1)] ⟨p2, p18401⟩ (by decide +kernel)
private theorem p1144493981 : Nat.Prime 1144493981 := pockCert 1144493981 3 [(5,1), (7,2), (223,1)] ⟨p5, p7, p223⟩ (by decide +kernel)
private theorem p1146949367 : Nat.Prime 1146949367 := pockCert 1146949367 2 [(241,1), (257,1)] ⟨p241, p257⟩ (by decide +kernel)
private theorem p1183454477 : Nat.Prime 1183454477 := pockCert 1183454477 2 [(2,2), (19949,1)] ⟨p2, p19949⟩ (by decide +kernel)
private theorem p1191501679 : Nat.Prime 1191501679 := pockCert 1191501679 2 [(376819,1)] p376819 (by decide +kernel)
private theorem p1243874111 : Nat.Prime 1243874111 := pockCert 1243874111 2 [(74797,1)] p74797 (by decide +kernel)
private theorem p1246235603 : Nat.Prime 1246235603 := pockCert 1246235603 2 [(3601837,1)] p3601837 (by decide +kernel)
private theorem p1267900159 : Nat.Prime 1267900159 := pockCert 1267900159 2 [(30188099,1)] p30188099 (by decide +kernel)
private theorem p1302131219 : Nat.Prime 1302131219 := pockCert 1302131219 2 [(211,1), (233,1)] ⟨p211, p233⟩ (by decide +kernel)
private theorem p1317094327 : Nat.Prime 1317094327 := pockCert 1317094327 2 [(113,1), (173,1), (197,1)] ⟨p113, p173, p197⟩ (by decide +kernel)
private theorem p1413829771 : Nat.Prime 1413829771 := pockCert 1413829771 2 [(47127659,1)] p47127659 (by decide +kernel)
private theorem p1429508887 : Nat.Prime 1429508887 := pockCert 1429508887 2 [(349,1), (3089,1)] ⟨p349, p3089⟩ (by decide +kernel)
private theorem p1429596247 : Nat.Prime 1429596247 := pockCert 1429596247 2 [(18328157,1)] p18328157 (by decide +kernel)
private theorem p1461930089 : Nat.Prime 1461930089 := pockCert 1461930089 2 [(47951,1)] p47951 (by decide +kernel)
private theorem p1482375119 : Nat.Prime 1482375119 := pockCert 1482375119 7 [(2,1), (7,1), (59,1), (79,1)] ⟨p2, p7, p59, p79⟩ (by decide +kernel)
private theorem p1586077511 : Nat.Prime 1586077511 := pockCert 1586077511 2 [(1049,1), (3217,1)] ⟨p1049, p3217⟩ (by decide +kernel)
private theorem p1720981177 : Nat.Prime 1720981177 := pockCert 1720981177 2 [(71707549,1)] p71707549 (by decide +kernel)
private theorem p1768346161 : Nat.Prime 1768346161 := pockCert 1768346161 11 [(2,4), (3,1), (5,1), (7,1), (73,1)] ⟨p2, p3, p5, p7, p73⟩ (by decide +kernel)
private theorem p1851899897 : Nat.Prime 1851899897 := pockCert 1851899897 2 [(89,1), (1987,1)] ⟨p89, p1987⟩ (by decide +kernel)
private theorem p1859821091 : Nat.Prime 1859821091 := pockCert 1859821091 2 [(4536149,1)] p4536149 (by decide +kernel)
private theorem p1890123607 : Nat.Prime 1890123607 := pockCert 1890123607 3 [(3,3), (7,1), (283,1)] ⟨p3, p7, p283⟩ (by decide +kernel)
private theorem p1950469819 : Nat.Prime 1950469819 := pockCert 1950469819 2 [(3,1), (11,1), (2137,1)] ⟨p3, p11, p2137⟩ (by decide +kernel)
private theorem p2034009707 : Nat.Prime 2034009707 := pockCert 2034009707 2 [(2348741,1)] p2348741 (by decide +kernel)
private theorem p2047342901 : Nat.Prime 2047342901 := pockCert 2047342901 2 [(20473429,1)] p20473429 (by decide +kernel)
private theorem p2078476019 : Nat.Prime 2078476019 := pockCert 2078476019 2 [(22111447,1)] p22111447 (by decide +kernel)
private theorem p2087303849 : Nat.Prime 2087303849 := pockCert 2087303849 2 [(75913,1)] p75913 (by decide +kernel)
private theorem p2097455831 : Nat.Prime 2097455831 := pockCert 2097455831 2 [(209745583,1)] p209745583 (by decide +kernel)
private theorem p2196000953 : Nat.Prime 2196000953 := pockCert 2196000953 3 [(2,3), (89,1), (139,1)] ⟨p2, p89, p139⟩ (by decide +kernel)
private theorem p2217137423 : Nat.Prime 2217137423 := pockCert 2217137423 2 [(116483,1)] p116483 (by decide +kernel)
private theorem p2218725251 : Nat.Prime 2218725251 := pockCert 2218725251 2 [(5,3), (17,2), (107,1)] ⟨p5, p17, p107⟩ (by decide +kernel)
private theorem p2292418633 : Nat.Prime 2292418633 := pockCert 2292418633 2 [(76231,1)] p76231 (by decide +kernel)
private theorem p2375214319 : Nat.Prime 2375214319 := pockCert 2375214319 2 [(4550219,1)] p4550219 (by decide +kernel)
private theorem p2380531969 : Nat.Prime 2380531969 := pockCert 2380531969 17 [(2,8), (3,2), (157,1)] ⟨p2, p3, p157⟩ (by decide +kernel)
private theorem p2409341593 : Nat.Prime 2409341593 := pockCert 2409341593 2 [(843607,1)] p843607 (by decide +kernel)
private theorem p2465587217 : Nat.Prime 2465587217 := pockCert 2465587217 2 [(154099201,1)] p154099201 (by decide +kernel)
private theorem p2476938907 : Nat.Prime 2476938907 := pockCert 2476938907 2 [(3528403,1)] p3528403 (by decide +kernel)
private theorem p2491684717 : Nat.Prime 2491684717 := pockCert 2491684717 2 [(450413,1)] p450413 (by decide +kernel)
private theorem p2508449539 : Nat.Prime 2508449539 := pockCert 2508449539 2 [(137933,1)] p137933 (by decide +kernel)
private theorem p2557993463 : Nat.Prime 2557993463 := pockCert 2557993463 2 [(570217,1)] p570217 (by decide +kernel)
private theorem p2628805981 : Nat.Prime 2628805981 := pockCert 2628805981 2 [(263,1), (2731,1)] ⟨p263, p2731⟩ (by decide +kernel)
private theorem p2691792611 : Nat.Prime 2691792611 := pockCert 2691792611 3 [(5,1), (13,1), (1801,1)] ⟨p5, p13, p1801⟩ (by decide +kernel)
private theorem p2719547777 : Nat.Prime 2719547777 := pockCert 2719547777 2 [(1931497,1)] p1931497 (by decide +kernel)
private theorem p2761725779 : Nat.Prime 2761725779 := pockCert 2761725779 2 [(7,1), (25609,1)] ⟨p7, p25609⟩ (by decide +kernel)
private theorem p2795034103 : Nat.Prime 2795034103 := pockCert 2795034103 2 [(3502549,1)] p3502549 (by decide +kernel)
private theorem p2836509337 : Nat.Prime 2836509337 := pockCert 2836509337 5 [(2,3), (3,2), (1123,1)] ⟨p2, p3, p1123⟩ (by decide +kernel)
private theorem p2848499119 : Nat.Prime 2848499119 := pockCert 2848499119 2 [(3,2), (19391,1)] ⟨p3, p19391⟩ (by decide +kernel)
private theorem p3062075993 : Nat.Prime 3062075993 := pockCert 3062075993 2 [(382759499,1)] p382759499 (by decide +kernel)
private theorem p3065297057 : Nat.Prime 3065297057 := pockCert 3065297057 3 [(2,5), (19,1), (463,1)] ⟨p2, p19, p463⟩ (by decide +kernel)
private theorem p3141942593 : Nat.Prime 3141942593 := pockCert 3141942593 2 [(1692857,1)] p1692857 (by decide +kernel)
private theorem p3229483069 : Nat.Prime 3229483069 := pockCert 3229483069 2 [(4271803,1)] p4271803 (by decide +kernel)
private theorem p3248078243 : Nat.Prime 3248078243 := pockCert 3248078243 2 [(29,3), (3917,1)] ⟨p29, p3917⟩ (by decide +kernel)
private theorem p3408428809 : Nat.Prime 3408428809 := pockCert 3408428809 2 [(3,5), (331,1)] ⟨p3, p331⟩ (by decide +kernel)
private theorem p3424928497 : Nat.Prime 3424928497 := pockCert 3424928497 5 [(2,4), (3,1), (11,1), (331,1)] ⟨p2, p3, p11, p331⟩ (by decide +kernel)
private theorem p3450005113 : Nat.Prime 3450005113 := pockCert 3450005113 2 [(1969181,1)] p1969181 (by decide +kernel)
private theorem p3720474347 : Nat.Prime 3720474347 := pockCert 3720474347 2 [(25482701,1)] p25482701 (by decide +kernel)
private theorem p3744709607 : Nat.Prime 3744709607 := pockCert 3744709607 2 [(1561597,1)] p1561597 (by decide +kernel)
private theorem p3763433321 : Nat.Prime 3763433321 := pockCert 3763433321 2 [(94085833,1)] p94085833 (by decide +kernel)
private theorem p3784074079 : Nat.Prime 3784074079 := pockCert 3784074079 2 [(8882803,1)] p8882803 (by decide +kernel)
private theorem p3795694879 : Nat.Prime 3795694879 := pockCert 3795694879 2 [(632615813,1)] p632615813 (by decide +kernel)
private theorem p3807030977 : Nat.Prime 3807030977 := pockCert 3807030977 2 [(84137,1)] p84137 (by decide +kernel)
private theorem p3807372347 : Nat.Prime 3807372347 := pockCert 3807372347 2 [(5302747,1)] p5302747 (by decide +kernel)
private theorem p3816210617 : Nat.Prime 3816210617 := pockCert 3816210617 2 [(2471639,1)] p2471639 (by decide +kernel)
private theorem p4040457397 : Nat.Prime 4040457397 := pockCert 4040457397 2 [(2229833,1)] p2229833 (by decide +kernel)
private theorem p4136713177 : Nat.Prime 4136713177 := pockCert 4136713177 2 [(53,2), (1427,1)] ⟨p53, p1427⟩ (by decide +kernel)
private theorem p4156952039 : Nat.Prime 4156952039 := pockCert 4156952039 2 [(2078476019,1)] p2078476019 (by decide +kernel)
private theorem p4197190043 : Nat.Prime 4197190043 := pockCert 4197190043 2 [(73,1), (4391,1)] ⟨p73, p4391⟩ (by decide +kernel)
private theorem p4268439113 : Nat.Prime 4268439113 := pockCert 4268439113 2 [(76222127,1)] p76222127 (by decide +kernel)
private theorem p4318471669 : Nat.Prime 4318471669 := pockCert 4318471669 2 [(98299,1)] p98299 (by decide +kernel)
private theorem p4551563503 : Nat.Prime 4551563503 := pockCert 4551563503 2 [(433,1), (503,1)] ⟨p433, p503⟩ (by decide +kernel)
private theorem p4598589613 : Nat.Prime 4598589613 := pockCert 4598589613 2 [(671131,1)] p671131 (by decide +kernel)
private theorem p4934131729 : Nat.Prime 4934131729 := pockCert 4934131729 2 [(102794411,1)] p102794411 (by decide +kernel)
private theorem p4943008933 : Nat.Prime 4943008933 := pockCert 4943008933 2 [(11132903,1)] p11132903 (by decide +kernel)
private theorem p4973647039 : Nat.Prime 4973647039 := pockCert 4973647039 2 [(828941173,1)] p828941173 (by decide +kernel)
private theorem p5053965767 : Nat.Prime 5053965767 := pockCert 5053965767 2 [(181003,1)] p181003 (by decide +kernel)
private theorem p5075538253 : Nat.Prime 5075538253 := pockCert 5075538253 2 [(685513,1)] p685513 (by decide +kernel)
private theorem p5258125139 : Nat.Prime 5258125139 := pockCert 5258125139 2 [(178933,1)] p178933 (by decide +kernel)
private theorem p5306420723 : Nat.Prime 5306420723 := pockCert 5306420723 2 [(85587431,1)] p85587431 (by decide +kernel)
private theorem p5777198143 : Nat.Prime 5777198143 := pockCert 5777198143 2 [(3,1), (107,1), (347,1)] ⟨p3, p107, p347⟩ (by decide +kernel)
private theorem p5954225447 : Nat.Prime 5954225447 := pockCert 5954225447 2 [(151561,1)] p151561 (by decide +kernel)
private theorem p6065059093 : Nat.Prime 6065059093 := pockCert 6065059093 2 [(13660043,1)] p13660043 (by decide +kernel)
private theorem p6080880073 : Nat.Prime 6080880073 := pockCert 6080880073 2 [(253370003,1)] p253370003 (by decide +kernel)
private theorem p6172940671 : Nat.Prime 6172940671 := pockCert 6172940671 2 [(15828053,1)] p15828053 (by decide +kernel)
private theorem p6175409881 : Nat.Prime 6175409881 := pockCert 6175409881 2 [(51461749,1)] p51461749 (by decide +kernel)
private theorem p6321040499 : Nat.Prime 6321040499 := pockCert 6321040499 2 [(166343171,1)] p166343171 (by decide +kernel)
private theorem p6470822471 : Nat.Prime 6470822471 := pockCert 6470822471 3 [(5,1), (7,1), (53,1), (97,1)] ⟨p5, p7, p53, p97⟩ (by decide +kernel)
private theorem p6562354607 : Nat.Prime 6562354607 := pockCert 6562354607 2 [(6850057,1)] p6850057 (by decide +kernel)
private theorem p6830146289 : Nat.Prime 6830146289 := pockCert 6830146289 2 [(60983449,1)] p60983449 (by decide +kernel)
private theorem p6883924709 : Nat.Prime 6883924709 := pockCert 6883924709 2 [(1720981177,1)] p1720981177 (by decide +kernel)
private theorem p7261770079 : Nat.Prime 7261770079 := pockCert 7261770079 2 [(403431671,1)] p403431671 (by decide +kernel)
private theorem p7568724871 : Nat.Prime 7568724871 := pockCert 7568724871 5 [(3,2), (7,1), (17,1), (101,1)] ⟨p3, p7, p17, p101⟩ (by decide +kernel)
private theorem p7639758541 : Nat.Prime 7639758541 := pockCert 7639758541 10 [(2,2), (3,3), (5,1), (311,1)] ⟨p2, p3, p5, p311⟩ (by decide +kernel)
private theorem p7666196729 : Nat.Prime 7666196729 := pockCert 7666196729 2 [(379,1), (743,1)] ⟨p379, p743⟩ (by decide +kernel)
private theorem p7961494031 : Nat.Prime 7961494031 := pockCert 7961494031 2 [(345701,1)] p345701 (by decide +kernel)
private theorem p8548668391 : Nat.Prime 8548668391 := pockCert 8548668391 2 [(5376521,1)] p5376521 (by decide +kernel)
private theorem p8561450251 : Nat.Prime 8561450251 := pockCert 8561450251 2 [(401,1), (3163,1)] ⟨p401, p3163⟩ (by decide +kernel)
private theorem p8638207927 : Nat.Prime 8638207927 := pockCert 8638207927 2 [(61,1), (109,1), (271,1)] ⟨p61, p109, p271⟩ (by decide +kernel)
private theorem p8640318031 : Nat.Prime 8640318031 := pockCert 8640318031 2 [(449,1), (2753,1)] ⟨p449, p2753⟩ (by decide +kernel)
private theorem p8693650747 : Nat.Prime 8693650747 := pockCert 8693650747 2 [(313,1), (929,1)] ⟨p313, p929⟩ (by decide +kernel)
private theorem p8935532939 : Nat.Prime 8935532939 := pockCert 8935532939 2 [(144121499,1)] p144121499 (by decide +kernel)
private theorem p8982966959 : Nat.Prime 8982966959 := pockCert 8982966959 2 [(641640497,1)] p641640497 (by decide +kernel)
private theorem p11042959607 : Nat.Prime 11042959607 := pockCert 11042959607 2 [(788782829,1)] p788782829 (by decide +kernel)
private theorem p11058737867 : Nat.Prime 11058737867 := pockCert 11058737867 2 [(2,1), (11,1), (7177,1)] ⟨p2, p11, p7177⟩ (by decide +kernel)
private theorem p11089733201 : Nat.Prime 11089733201 := pockCert 11089733201 2 [(304663,1)] p304663 (by decide +kernel)
private theorem p11106140231 : Nat.Prime 11106140231 := pockCert 11106140231 2 [(1110614023,1)] p1110614023 (by decide +kernel)
private theorem p12585368629 : Nat.Prime 12585368629 := pockCert 12585368629 2 [(3,3), (7,1), (947,1)] ⟨p3, p7, p947⟩ (by decide +kernel)
private theorem p12606587239 : Nat.Prime 12606587239 := pockCert 12606587239 2 [(157,1), (163,1), (317,1)] ⟨p157, p163, p317⟩ (by decide +kernel)
private theorem p12677624653 : Nat.Prime 12677624653 := pockCert 12677624653 2 [(7,1), (11,1), (2333,1)] ⟨p7, p11, p2333⟩ (by decide +kernel)
private theorem p13176005719 : Nat.Prime 13176005719 := pockCert 13176005719 2 [(2196000953,1)] p2196000953 (by decide +kernel)
private theorem p13215038197 : Nat.Prime 13215038197 := pockCert 13215038197 2 [(64779599,1)] p64779599 (by decide +kernel)
private theorem p13240989367 : Nat.Prime 13240989367 := pockCert 13240989367 2 [(4268533,1)] p4268533 (by decide +kernel)
private theorem p14408355179 : Nat.Prime 14408355179 := pockCert 14408355179 2 [(199181,1)] p199181 (by decide +kernel)
private theorem p15136296317 : Nat.Prime 15136296317 := pockCert 15136296317 2 [(3784074079,1)] p3784074079 (by decide +kernel)
private theorem p15161820343 : Nat.Prime 15161820343 := pockCert 15161820343 2 [(3,1), (67,1), (751,1)] ⟨p3, p67, p751⟩ (by decide +kernel)
private theorem p16627317137 : Nat.Prime 16627317137 := pockCert 16627317137 2 [(45182927,1)] p45182927 (by decide +kernel)
private theorem p16719009101 : Nat.Prime 16719009101 := pockCert 16719009101 2 [(167190091,1)] p167190091 (by decide +kernel)
private theorem p16805046101 : Nat.Prime 16805046101 := pockCert 16805046101 2 [(168050461,1)] p168050461 (by decide +kernel)
private theorem p17317189243 : Nat.Prime 17317189243 := pockCert 17317189243 2 [(3,2), (44089,1)] ⟨p3, p44089⟩ (by decide +kernel)
private theorem p18186075931 : Nat.Prime 18186075931 := pockCert 18186075931 2 [(421,1), (587,1)] ⟨p421, p587⟩ (by decide +kernel)
private theorem p18273557947 : Nat.Prime 18273557947 := pockCert 18273557947 2 [(7,2), (12379,1)] ⟨p7, p12379⟩ (by decide +kernel)
private theorem p18288322777 : Nat.Prime 18288322777 := pockCert 18288322777 2 [(43,1), (3343,1)] ⟨p43, p3343⟩ (by decide +kernel)
private theorem p18446185297 : Nat.Prime 18446185297 := pockCert 18446185297 5 [(2,4), (3,3), (11,1), (53,1)] ⟨p2, p3, p11, p53⟩ (by decide +kernel)
private theorem p18454096231 : Nat.Prime 18454096231 := pockCert 18454096231 2 [(23,2), (3739,1)] ⟨p23, p3739⟩ (by decide +kernel)
private theorem p18469475161 : Nat.Prime 18469475161 := pockCert 18469475161 13 [(2,3), (3,1), (5,1), (19,1), (131,1)] ⟨p2, p3, p5, p19, p131⟩ (by decide +kernel)
private theorem p20997105383 : Nat.Prime 20997105383 := pockCert 20997105383 5 [(2,1), (11,1), (17,1), (457,1)] ⟨p2, p11, p17, p457⟩ (by decide +kernel)
private theorem p21073746983 : Nat.Prime 21073746983 := pockCert 21073746983 3 [(19,1), (61,1), (1699,1)] ⟨p19, p61, p1699⟩ (by decide +kernel)
private theorem p21899261759 : Nat.Prime 21899261759 := pockCert 21899261759 2 [(995420989,1)] p995420989 (by decide +kernel)
private theorem p22041379537 : Nat.Prime 22041379537 := pockCert 22041379537 2 [(707543,1)] p707543 (by decide +kernel)
private theorem p22443830441 : Nat.Prime 22443830441 := pockCert 22443830441 2 [(33005633,1)] p33005633 (by decide +kernel)
private theorem p26035467959 : Nat.Prime 26035467959 := pockCert 26035467959 2 [(2661569,1)] p2661569 (by decide +kernel)
private theorem p26072326463 : Nat.Prime 26072326463 := pockCert 26072326463 2 [(143254541,1)] p143254541 (by decide +kernel)
private theorem p26288320493 : Nat.Prime 26288320493 := pockCert 26288320493 2 [(938868589,1)] p938868589 (by decide +kernel)
private theorem p30134956219 : Nat.Prime 30134956219 := pockCert 30134956219 2 [(63575857,1)] p63575857 (by decide +kernel)
private theorem p30137257819 : Nat.Prime 30137257819 := pockCert 30137257819 2 [(3,3), (53,1), (877,1)] ⟨p3, p53, p877⟩ (by decide +kernel)
private theorem p30323794603 : Nat.Prime 30323794603 := pockCert 30323794603 2 [(5053965767,1)] p5053965767 (by decide +kernel)
private theorem p33408991807 : Nat.Prime 33408991807 := pockCert 33408991807 2 [(76276237,1)] p76276237 (by decide +kernel)
private theorem p33669354217 : Nat.Prime 33669354217 := pockCert 33669354217 10 [(2,3), (17,1), (3413,1)] ⟨p2, p17, p3413⟩ (by decide +kernel)
private theorem p33764282017 : Nat.Prime 33764282017 := pockCert 33764282017 2 [(351711271,1)] p351711271 (by decide +kernel)
private theorem p34621823867 : Nat.Prime 34621823867 := pockCert 34621823867 2 [(7,3), (59,1), (149,1)] ⟨p7, p59, p149⟩ (by decide +kernel)
private theorem p34724296601 : Nat.Prime 34724296601 := pockCert 34724296601 2 [(59,1), (71,1), (191,1)] ⟨p59, p71, p191⟩ (by decide +kernel)
private theorem p34740814781 : Nat.Prime 34740814781 := pockCert 34740814781 2 [(2,2), (5,1), (7,2), (17,1), (37,1)] ⟨p2, p5, p7, p17, p37⟩ (by decide +kernel)
private theorem p34962092117 : Nat.Prime 34962092117 := pockCert 34962092117 2 [(282691,1)] p282691 (by decide +kernel)
private theorem p42006005017 : Nat.Prime 42006005017 := pockCert 42006005017 2 [(2671,1), (2719,1)] ⟨p2671, p2719⟩ (by decide +kernel)
private theorem p42207745927 : Nat.Prime 42207745927 := pockCert 42207745927 2 [(246319,1)] p246319 (by decide +kernel)
private theorem p42336916381 : Nat.Prime 42336916381 := pockCert 42336916381 3 [(3,4), (173,1), (443,1)] ⟨p3, p173, p443⟩ (by decide +kernel)
private theorem p42349745587 : Nat.Prime 42349745587 := pockCert 42349745587 2 [(251,1), (983,1)] ⟨p251, p983⟩ (by decide +kernel)
private theorem p42372276487 : Nat.Prime 42372276487 := pockCert 42372276487 2 [(3,1), (85843,1)] ⟨p3, p85843⟩ (by decide +kernel)
private theorem p42495766237 : Nat.Prime 42495766237 := pockCert 42495766237 2 [(3,3), (7,1), (11,1), (199,1)] ⟨p3, p7, p11, p199⟩ (by decide +kernel)
private theorem p42502858927 : Nat.Prime 42502858927 := pockCert 42502858927 2 [(977,1), (1721,1)] ⟨p977, p1721⟩ (by decide +kernel)
private theorem p42539449411 : Nat.Prime 42539449411 := pockCert 42539449411 2 [(19,3), (503,1)] ⟨p19, p503⟩ (by decide +kernel)
private theorem p43798523519 : Nat.Prime 43798523519 := pockCert 43798523519 2 [(21899261759,1)] p21899261759 (by decide +kernel)
private theorem p43987196303 : Nat.Prime 43987196303 := pockCert 43987196303 2 [(3141942593,1)] p3141942593 (by decide +kernel)
private theorem p44133983273 : Nat.Prime 44133983273 := pockCert 44133983273 2 [(128296463,1)] p128296463 (by decide +kernel)
private theorem p44246790179 : Nat.Prime 44246790179 := pockCert 44246790179 2 [(25996939,1)] p25996939 (by decide +kernel)
private theorem p44270965799 : Nat.Prime 44270965799 := pockCert 44270965799 2 [(431,1), (1663,1)] ⟨p431, p1663⟩ (by decide +kernel)
private theorem p60490756883 : Nat.Prime 60490756883 := pockCert 60490756883 2 [(251879,1)] p251879 (by decide +kernel)
private theorem p60524518049 : Nat.Prime 60524518049 := pockCert 60524518049 2 [(1968149,1)] p1968149 (by decide +kernel)
private theorem p60632506271 : Nat.Prime 60632506271 := pockCert 60632506271 2 [(3450911,1)] p3450911 (by decide +kernel)
private theorem p60948098831 : Nat.Prime 60948098831 := pockCert 60948098831 2 [(440281,1)] p440281 (by decide +kernel)
private theorem p60959270513 : Nat.Prime 60959270513 := pockCert 60959270513 2 [(4285663,1)] p4285663 (by decide +kernel)
private theorem p68849882141 : Nat.Prime 68849882141 := pockCert 68849882141 2 [(53,2), (3041,1)] ⟨p53, p3041⟩ (by decide +kernel)
private theorem p68926482529 : Nat.Prime 68926482529 := pockCert 68926482529 2 [(4404811,1)] p4404811 (by decide +kernel)
private theorem p68978064461 : Nat.Prime 68978064461 := pockCert 68978064461 2 [(743779,1)] p743779 (by decide +kernel)
private theorem p69304213057 : Nat.Prime 69304213057 := pockCert 69304213057 2 [(895681,1)] p895681 (by decide +kernel)
private theorem p69326377717 : Nat.Prime 69326377717 := pockCert 69326377717 2 [(5777198143,1)] p5777198143 (by decide +kernel)
private theorem p69839614987 : Nat.Prime 69839614987 := pockCert 69839614987 2 [(375481801,1)] p375481801 (by decide +kernel)
private theorem p69845548001 : Nat.Prime 69845548001 := pockCert 69845548001 3 [(2,5), (5,3), (347,1)] ⟨p2, p5, p347⟩ (by decide +kernel)
private theorem p69890548229 : Nat.Prime 69890548229 := pockCert 69890548229 2 [(3645449,1)] p3645449 (by decide +kernel)
private theorem p87513629653 : Nat.Prime 87513629653 := pockCert 87513629653 3 [(3,2), (19,1), (41,1), (229,1)] ⟨p3, p19, p41, p229⟩ (by decide +kernel)
private theorem p87514610803 : Nat.Prime 87514610803 := pockCert 87514610803 2 [(1962299,1)] p1962299 (by decide +kernel)
private theorem p88067066173 : Nat.Prime 88067066173 := pockCert 88067066173 2 [(2,2), (123031,1)] ⟨p2, p123031⟩ (by decide +kernel)
private theorem p88151552521 : Nat.Prime 88151552521 := pockCert 88151552521 11 [(2,3), (5,1), (53,1), (373,1)] ⟨p2, p5, p53, p373⟩ (by decide +kernel)
private theorem p88476001363 : Nat.Prime 88476001363 := pockCert 88476001363 2 [(1039,1), (3203,1)] ⟨p1039, p3203⟩ (by decide +kernel)
private theorem p88568579761 : Nat.Prime 88568579761 := pockCert 88568579761 2 [(163,1), (199,1), (367,1)] ⟨p163, p199, p367⟩ (by decide +kernel)
private theorem p88680150763 : Nat.Prime 88680150763 := pockCert 88680150763 2 [(7,1), (94063,1)] ⟨p7, p94063⟩ (by decide +kernel)
private theorem p88784065561 : Nat.Prime 88784065561 := pockCert 88784065561 2 [(658831,1)] p658831 (by decide +kernel)
private theorem p89006559511 : Nat.Prime 89006559511 := pockCert 89006559511 3 [(3,1), (5,1), (11,1), (3271,1)] ⟨p3, p5, p11, p3271⟩ (by decide +kernel)
private theorem p120700926217 : Nat.Prime 120700926217 := pockCert 120700926217 2 [(13,2), (401,1), (853,1)] ⟨p13, p401, p853⟩ (by decide +kernel)
private theorem p120795279361 : Nat.Prime 120795279361 := pockCert 120795279361 17 [(2,12), (7,1), (37,1)] ⟨p2, p7, p37⟩ (by decide +kernel)
private theorem p120881802127 : Nat.Prime 120881802127 := pockCert 120881802127 2 [(79,1), (101,1), (389,1)] ⟨p79, p101, p389⟩ (by decide +kernel)
private theorem p121049036099 : Nat.Prime 121049036099 := pockCert 121049036099 2 [(60524518049,1)] p60524518049 (by decide +kernel)
private theorem p121671150091 : Nat.Prime 121671150091 := pockCert 121671150091 2 [(5,1), (7,1), (43,1), (239,1)] ⟨p5, p7, p43, p239⟩ (by decide +kernel)
private theorem p121969284113 : Nat.Prime 121969284113 := pockCert 121969284113 3 [(2,4), (313,1), (347,1)] ⟨p2, p313, p347⟩ (by decide +kernel)
private theorem p122327749079 : Nat.Prime 122327749079 := pockCert 122327749079 2 [(115621691,1)] p115621691 (by decide +kernel)
private theorem p137566274129 : Nat.Prime 137566274129 := pockCert 137566274129 2 [(367,1), (1373,1)] ⟨p367, p1373⟩ (by decide +kernel)
private theorem p137699764283 : Nat.Prime 137699764283 := pockCert 137699764283 2 [(68849882141,1)] p68849882141 (by decide +kernel)
private theorem p137861806163 : Nat.Prime 137861806163 := pockCert 137861806163 2 [(53,1), (89,1), (1109,1)] ⟨p53, p89, p1109⟩ (by decide +kernel)
private theorem p137956128923 : Nat.Prime 137956128923 := pockCert 137956128923 2 [(68978064461,1)] p68978064461 (by decide +kernel)
private theorem p137966938799 : Nat.Prime 137966938799 := pockCert 137966938799 2 [(5306420723,1)] p5306420723 (by decide +kernel)
private theorem p138129137759 : Nat.Prime 138129137759 := pockCert 138129137759 2 [(244044413,1)] p244044413 (by decide +kernel)
private theorem p138462681893 : Nat.Prime 138462681893 := pockCert 138462681893 2 [(23,1), (107,1), (443,1)] ⟨p23, p107, p443⟩ (by decide +kernel)
private theorem p138924796973 : Nat.Prime 138924796973 := pockCert 138924796973 2 [(13,1), (23,1), (2917,1)] ⟨p13, p23, p2917⟩ (by decide +kernel)
private theorem p138998767373 : Nat.Prime 138998767373 := pockCert 138998767373 2 [(1387601,1)] p1387601 (by decide +kernel)
private theorem p139098411953 : Nat.Prime 139098411953 := pockCert 139098411953 2 [(8693650747,1)] p8693650747 (by decide +kernel)
private theorem p139527982283 : Nat.Prime 139527982283 := pockCert 139527982283 2 [(13,1), (89,1), (733,1)] ⟨p13, p89, p733⟩ (by decide +kernel)
private theorem p139611998663 : Nat.Prime 139611998663 := pockCert 139611998663 2 [(1317094327,1)] p1317094327 (by decide +kernel)
private theorem p139691096003 : Nat.Prime 139691096003 := pockCert 139691096003 2 [(69845548001,1)] p69845548001 (by decide +kernel)
private theorem p139781096459 : Nat.Prime 139781096459 := pockCert 139781096459 2 [(69890548229,1)] p69890548229 (by decide +kernel)
private theorem p139857273329 : Nat.Prime 139857273329 := pockCert 139857273329 2 [(2698697,1)] p2698697 (by decide +kernel)
private theorem p240643840109 : Nat.Prime 240643840109 := pockCert 240643840109 2 [(3329881,1)] p3329881 (by decide +kernel)
private theorem p241078422257 : Nat.Prime 241078422257 := pockCert 241078422257 3 [(2,4), (71,1), (983,1)] ⟨p2, p71, p983⟩ (by decide +kernel)
private theorem p241437229247 : Nat.Prime 241437229247 := pockCert 241437229247 5 [(2,1), (317,1), (1511,1)] ⟨p2, p317, p1511⟩ (by decide +kernel)
private theorem p241869821957 : Nat.Prime 241869821957 := pockCert 241869821957 2 [(8638207927,1)] p8638207927 (by decide +kernel)
private theorem p242098072199 : Nat.Prime 242098072199 := pockCert 242098072199 2 [(121049036099,1)] p121049036099 (by decide +kernel)
private theorem p242589125489 : Nat.Prime 242589125489 := pockCert 242589125489 2 [(15161820343,1)] p15161820343 (by decide +kernel)
private theorem p242778295169 : Nat.Prime 242778295169 := pockCert 242778295169 2 [(26714161,1)] p26714161 (by decide +kernel)
private theorem p242925395969 : Nat.Prime 242925395969 := pockCert 242925395969 3 [(2,13), (1283,1)] ⟨p2, p1283⟩ (by decide +kernel)
private theorem p242996375099 : Nat.Prime 242996375099 := pockCert 242996375099 2 [(2292418633,1)] p2292418633 (by decide +kernel)
private theorem p243109519517 : Nat.Prime 243109519517 := pockCert 243109519517 2 [(1482375119,1)] p1482375119 (by decide +kernel)
private theorem p243212087099 : Nat.Prime 243212087099 := pockCert 243212087099 2 [(599869,1)] p599869 (by decide +kernel)
private theorem p243398786009 : Nat.Prime 243398786009 := pockCert 243398786009 3 [(2,3), (7,1), (14221,1)] ⟨p2, p7, p14221⟩ (by decide +kernel)
private theorem p243938568227 : Nat.Prime 243938568227 := pockCert 243938568227 2 [(121969284113,1)] p121969284113 (by decide +kernel)
private theorem p244136168777 : Nat.Prime 244136168777 := pockCert 244136168777 2 [(401,1), (12241,1)] ⟨p401, p12241⟩ (by decide +kernel)
private theorem p244655498159 : Nat.Prime 244655498159 := pockCert 244655498159 2 [(122327749079,1)] p122327749079 (by decide +kernel)
private theorem p244829637707 : Nat.Prime 244829637707 := pockCert 244829637707 2 [(2,1), (113,1), (3307,1)] ⟨p2, p113, p3307⟩ (by decide +kernel)
private theorem p244848193157 : Nat.Prime 244848193157 := pockCert 244848193157 2 [(8770891,1)] p8770891 (by decide +kernel)
private theorem p481205270569 : Nat.Prime 481205270569 := pockCert 481205270569 2 [(929,1), (2333,1)] ⟨p929, p2333⟩ (by decide +kernel)
private theorem p481344095653 : Nat.Prime 481344095653 := pockCert 481344095653 2 [(7,1), (31,1), (20441,1)] ⟨p7, p31, p20441⟩ (by decide +kernel)
private theorem p481713085039 : Nat.Prime 481713085039 := pockCert 481713085039 3 [(3,1), (367,1), (1783,1)] ⟨p3, p367, p1783⟩ (by decide +kernel)
private theorem p481943284309 : Nat.Prime 481943284309 := pockCert 481943284309 2 [(1427,1), (2039,1)] ⟨p1427, p2039⟩ (by decide +kernel)
private theorem p482679407233 : Nat.Prime 482679407233 := pockCert 482679407233 5 [(2,7), (101,1), (863,1)] ⟨p2, p101, p863⟩ (by decide +kernel)
private theorem p483326617909 : Nat.Prime 483326617909 := pockCert 483326617909 2 [(17,1), (103,1), (1123,1)] ⟨p17, p103, p1123⟩ (by decide +kernel)
private theorem p483505082503 : Nat.Prime 483505082503 := pockCert 483505082503 2 [(3,1), (13,1), (211,1), (239,1)] ⟨p3, p13, p211, p239⟩ (by decide +kernel)
private theorem p483515407909 : Nat.Prime 483515407909 := pockCert 483515407909 2 [(13,1), (151289,1)] ⟨p13, p151289⟩ (by decide +kernel)
private theorem p483869488519 : Nat.Prime 483869488519 := pockCert 483869488519 2 [(3,2), (13,1), (31,1), (1051,1)] ⟨p3, p13, p31, p1051⟩ (by decide +kernel)
private theorem p484042641763 : Nat.Prime 484042641763 := pockCert 484042641763 2 [(2,1), (3,1), (29,1), (4241,1)] ⟨p2, p3, p29, p4241⟩ (by decide +kernel)
private theorem p484268476189 : Nat.Prime 484268476189 := pockCert 484268476189 2 [(2,2), (7,1), (29,1), (31,1), (101,1)] ⟨p2, p7, p29, p31, p101⟩ (by decide +kernel)
private theorem p484803997813 : Nat.Prime 484803997813 := pockCert 484803997813 2 [(3,2), (218819,1)] ⟨p3, p218819⟩ (by decide +kernel)
private theorem p484859141839 : Nat.Prime 484859141839 := pockCert 484859141839 2 [(3,3), (19,1), (47,1), (97,1)] ⟨p3, p19, p47, p97⟩ (by decide +kernel)
private theorem p485578763233 : Nat.Prime 485578763233 := pockCert 485578763233 5 [(2,5), (31,1), (21193,1)] ⟨p2, p31, p21193⟩ (by decide +kernel)
private theorem p485878393309 : Nat.Prime 485878393309 := pockCert 485878393309 2 [(2,2), (3,1), (7,1), (11,1), (1867,1)] ⟨p2, p3, p7, p11, p1867⟩ (by decide +kernel)
private theorem p485996693779 : Nat.Prime 485996693779 := pockCert 485996693779 2 [(29,1), (67993,1)] ⟨p29, p67993⟩ (by decide +kernel)
private theorem p486186004483 : Nat.Prime 486186004483 := pockCert 486186004483 2 [(227,1), (4513,1)] ⟨p227, p4513⟩ (by decide +kernel)
private theorem p486696439573 : Nat.Prime 486696439573 := pockCert 486696439573 2 [(383,1), (4801,1)] ⟨p383, p4801⟩ (by decide +kernel)
private theorem p487170126013 : Nat.Prime 487170126013 := pockCert 487170126013 2 [(2,2), (3,1), (17,1), (19,1), (191,1)] ⟨p2, p3, p17, p19, p191⟩ (by decide +kernel)
private theorem p487535910289 : Nat.Prime 487535910289 := pockCert 487535910289 2 [(37,1), (139,1), (479,1)] ⟨p37, p139, p479⟩ (by decide +kernel)
private theorem p487630710793 : Nat.Prime 487630710793 := pockCert 487630710793 2 [(3,5), (127,1), (167,1)] ⟨p3, p127, p167⟩ (by decide +kernel)
private theorem p487938876079 : Nat.Prime 487938876079 := pockCert 487938876079 2 [(59,1), (41161,1)] ⟨p59, p41161⟩ (by decide +kernel)
private theorem p487970488279 : Nat.Prime 487970488279 := pockCert 487970488279 2 [(3,2), (7,1), (13,1), (23,1), (59,1)] ⟨p3, p7, p13, p23, p59⟩ (by decide +kernel)
private theorem p488128564639 : Nat.Prime 488128564639 := pockCert 488128564639 2 [(11,1), (13,2), (1063,1)] ⟨p11, p13, p1063⟩ (by decide +kernel)
private theorem p488634581023 : Nat.Prime 488634581023 := pockCert 488634581023 3 [(2,1), (3,1), (7,1), (127,1), (139,1)] ⟨p2, p3, p7, p127, p139⟩ (by decide +kernel)
private theorem p488695379923 : Nat.Prime 488695379923 := pockCert 488695379923 2 [(1977259,1)] p1977259 (by decide +kernel)
private theorem p488995969879 : Nat.Prime 488995969879 := pockCert 488995969879 2 [(3,2), (13,1), (37,1), (257,1)] ⟨p3, p13, p37, p257⟩ (by decide +kernel)
private theorem p489233343019 : Nat.Prime 489233343019 := pockCert 489233343019 2 [(7,1), (61,1), (2027,1)] ⟨p7, p61, p2027⟩ (by decide +kernel)
private theorem p962566530473 : Nat.Prime 962566530473 := pockCert 962566530473 2 [(1962211,1)] p1962211 (by decide +kernel)
private theorem p962825559551 : Nat.Prime 962825559551 := pockCert 962825559551 2 [(5,2), (23,1), (3413,1)] ⟨p5, p23, p3413⟩ (by decide +kernel)
private theorem p963665681393 : Nat.Prime 963665681393 := pockCert 963665681393 2 [(37,1), (47,1), (1129,1)] ⟨p37, p47, p1129⟩ (by decide +kernel)
private theorem p964050532391 : Nat.Prime 964050532391 := pockCert 964050532391 2 [(11,1), (173,1), (4463,1)] ⟨p11, p173, p4463⟩ (by decide +kernel)
private theorem p964309761053 : Nat.Prime 964309761053 := pockCert 964309761053 2 [(163,1), (12049,1)] ⟨p163, p12049⟩ (by decide +kernel)
private theorem p964353951233 : Nat.Prime 964353951233 := pockCert 964353951233 3 [(2,9), (83,1), (137,1)] ⟨p2, p83, p137⟩ (by decide +kernel)
private theorem p964663310843 : Nat.Prime 964663310843 := pockCert 964663310843 3 [(11,1), (29,1), (97,1), (263,1)] ⟨p11, p29, p97, p263⟩ (by decide +kernel)
private theorem p964793944241 : Nat.Prime 964793944241 := pockCert 964793944241 2 [(1964477,1)] p1964477 (by decide +kernel)
private theorem p965370604823 : Nat.Prime 965370604823 := pockCert 965370604823 2 [(17,1), (71,1), (2129,1)] ⟨p17, p71, p2129⟩ (by decide +kernel)
private theorem p965454121913 : Nat.Prime 965454121913 := pockCert 965454121913 3 [(2,3), (17,1), (31,1), (283,1)] ⟨p2, p17, p31, p283⟩ (by decide +kernel)
private theorem p965815743461 : Nat.Prime 965815743461 := pockCert 965815743461 2 [(1965517,1)] p1965517 (by decide +kernel)
private theorem p966125337431 : Nat.Prime 966125337431 := pockCert 966125337431 2 [(11,1), (19,1), (89,1), (251,1)] ⟨p11, p19, p89, p251⟩ (by decide +kernel)
private theorem p966235427243 : Nat.Prime 966235427243 := pockCert 966235427243 2 [(641,1), (3067,1)] ⟨p641, p3067⟩ (by decide +kernel)
private theorem p966609976151 : Nat.Prime 966609976151 := pockCert 966609976151 2 [(5,2), (7,1), (13,1), (37,1), (73,1)] ⟨p5, p7, p13, p37, p73⟩ (by decide +kernel)
private theorem p966927563963 : Nat.Prime 966927563963 := pockCert 966927563963 2 [(67,1), (149,1), (197,1)] ⟨p67, p149, p197⟩ (by decide +kernel)
private theorem p967021965443 : Nat.Prime 967021965443 := pockCert 967021965443 2 [(17,1), (19,1), (18911,1)] ⟨p17, p19, p18911⟩ (by decide +kernel)
private theorem p967506828971 : Nat.Prime 967506828971 := pockCert 967506828971 2 [(11,1), (17,1), (59,1), (263,1)] ⟨p11, p17, p59, p263⟩ (by decide +kernel)
private theorem p967624866881 : Nat.Prime 967624866881 := pockCert 967624866881 3 [(2,6), (127,1), (2213,1)] ⟨p2, p127, p2213⟩ (by decide +kernel)
private theorem p968572381841 : Nat.Prime 968572381841 := pockCert 968572381841 17 [(2,4), (5,1), (7,1), (6151,1)] ⟨p2, p5, p7, p6151⟩ (by decide +kernel)
private theorem p968719027343 : Nat.Prime 968719027343 := pockCert 968719027343 2 [(31,1), (63499,1)] ⟨p31, p63499⟩ (by decide +kernel)
private theorem p968792846393 : Nat.Prime 968792846393 := pockCert 968792846393 2 [(23,1), (227,1), (271,1)] ⟨p23, p227, p271⟩ (by decide +kernel)
private theorem p968926712111 : Nat.Prime 968926712111 := pockCert 968926712111 2 [(1968683,1)] p1968683 (by decide +kernel)
private theorem p968934586853 : Nat.Prime 968934586853 := pockCert 968934586853 2 [(1968691,1)] p1968691 (by decide +kernel)
private theorem p969325411121 : Nat.Prime 969325411121 := pockCert 969325411121 2 [(2797,1), (3613,1)] ⟨p2797, p3613⟩ (by decide +kernel)
private theorem p969564669893 : Nat.Prime 969564669893 := pockCert 969564669893 2 [(7,1), (13,1), (17,1), (19,1), (67,1)] ⟨p7, p13, p17, p19, p67⟩ (by decide +kernel)
private theorem p969687756893 : Nat.Prime 969687756893 := pockCert 969687756893 2 [(1969453,1)] p1969453 (by decide +kernel)
private theorem p969832517201 : Nat.Prime 969832517201 := pockCert 969832517201 3 [(2,4), (5,2), (17,1), (1231,1)] ⟨p2, p5, p17, p1231⟩ (by decide +kernel)
private theorem p969903424151 : Nat.Prime 969903424151 := pockCert 969903424151 2 [(5,2), (246209,1)] ⟨p5, p246209⟩ (by decide +kernel)
private theorem p970467817691 : Nat.Prime 970467817691 := pockCert 970467817691 3 [(5,1), (7,1), (151,1), (233,1)] ⟨p5, p7, p151, p233⟩ (by decide +kernel)
private theorem p970628399423 : Nat.Prime 970628399423 := pockCert 970628399423 2 [(1277,1), (1543,1)] ⟨p1277, p1543⟩ (by decide +kernel)
private theorem p971290569911 : Nat.Prime 971290569911 := pockCert 971290569911 2 [(89,1), (49277,1)] ⟨p89, p49277⟩ (by decide +kernel)
private theorem p971484731141 : Nat.Prime 971484731141 := pockCert 971484731141 2 [(7,1), (11,1), (41,1), (601,1)] ⟨p7, p11, p41, p601⟩ (by decide +kernel)
private theorem p971550770093 : Nat.Prime 971550770093 := pockCert 971550770093 2 [(7,1), (281621,1)] ⟨p7, p281621⟩ (by decide +kernel)
private theorem p971929305293 : Nat.Prime 971929305293 := pockCert 971929305293 2 [(11,1), (17,1), (41,1), (659,1)] ⟨p11, p17, p41, p659⟩ (by decide +kernel)
private theorem p972044654891 : Nat.Prime 972044654891 := pockCert 972044654891 2 [(31,1), (394369,1)] ⟨p31, p394369⟩ (by decide +kernel)
private theorem p972126488243 : Nat.Prime 972126488243 := pockCert 972126488243 2 [(7,1), (13,1), (23,1), (1531,1)] ⟨p7, p13, p23, p1531⟩ (by decide +kernel)
private theorem p972502177103 : Nat.Prime 972502177103 := pockCert 972502177103 2 [(71,1), (27779,1)] ⟨p71, p27779⟩ (by decide +kernel)
private theorem p973354401863 : Nat.Prime 973354401863 := pockCert 973354401863 2 [(1571,1), (3137,1)] ⟨p1571, p3137⟩ (by decide +kernel)
private theorem p973449116543 : Nat.Prime 973449116543 := pockCert 973449116543 2 [(503,1), (3923,1)] ⟨p503, p3923⟩ (by decide +kernel)
private theorem p973617838481 : Nat.Prime 973617838481 := pockCert 973617838481 3 [(2,4), (181,1), (881,1)] ⟨p2, p181, p881⟩ (by decide +kernel)
private theorem p973641519923 : Nat.Prime 973641519923 := pockCert 973641519923 2 [(1973467,1)] p1973467 (by decide +kernel)
private theorem p973701711551 : Nat.Prime 973701711551 := pockCert 973701711551 2 [(43,1), (78941,1)] ⟨p43, p78941⟩ (by decide +kernel)
private theorem p974249442161 : Nat.Prime 974249442161 := pockCert 974249442161 2 [(31,1), (199,1), (347,1)] ⟨p31, p199, p347⟩ (by decide +kernel)
private theorem p974443898891 : Nat.Prime 974443898891 := pockCert 974443898891 2 [(1974277,1)] p1974277 (by decide +kernel)
private theorem p975131068913 : Nat.Prime 975131068913 := pockCert 975131068913 3 [(2,4), (11,1), (13,1), (1973,1)] ⟨p2, p11, p13, p1973⟩ (by decide +kernel)
private theorem p975268334471 : Nat.Prime 975268334471 := pockCert 975268334471 2 [(5,1), (246889,1)] ⟨p5, p246889⟩ (by decide +kernel)
private theorem p975671299241 : Nat.Prime 975671299241 := pockCert 975671299241 2 [(11,1), (179593,1)] ⟨p11, p179593⟩ (by decide +kernel)
private theorem p975715748981 : Nat.Prime 975715748981 := pockCert 975715748981 2 [(2,2), (5,1), (7,1), (31,1), (569,1)] ⟨p2, p5, p7, p31, p569⟩ (by decide +kernel)
private theorem p976095094613 : Nat.Prime 976095094613 := pockCert 976095094613 2 [(1975949,1)] p1975949 (by decide +kernel)
private theorem p976506135581 : Nat.Prime 976506135581 := pockCert 976506135581 2 [(2,2), (5,1), (101,1), (1223,1)] ⟨p2, p5, p101, p1223⟩ (by decide +kernel)
private theorem p976593097643 : Nat.Prime 976593097643 := pockCert 976593097643 2 [(1976453,1)] p1976453 (by decide +kernel)
private theorem p976643497883 : Nat.Prime 976643497883 := pockCert 976643497883 5 [(13,1), (107,1), (2309,1)] ⟨p13, p107, p2309⟩ (by decide +kernel)
private theorem p976767033383 : Nat.Prime 976767033383 := pockCert 976767033383 2 [(1976629,1)] p1976629 (by decide +kernel)
private theorem p977597394593 : Nat.Prime 977597394593 := pockCert 977597394593 5 [(2,5), (13,2), (2207,1)] ⟨p2, p13, p2207⟩ (by decide +kernel)
private theorem p977810973071 : Nat.Prime 977810973071 := pockCert 977810973071 5 [(5,1), (269,1), (919,1)] ⟨p5, p269, p919⟩ (by decide +kernel)
private theorem p977995895501 : Nat.Prime 977995895501 := pockCert 977995895501 2 [(5,3), (37,1), (257,1)] ⟨p5, p37, p257⟩ (by decide +kernel)
private theorem p978159076871 : Nat.Prime 978159076871 := pockCert 978159076871 2 [(1978037,1)] p1978037 (by decide +kernel)
private theorem p978383597123 : Nat.Prime 978383597123 := pockCert 978383597123 2 [(1978267,1)] p1978267 (by decide +kernel)
private theorem p978586379843 : Nat.Prime 978586379843 := pockCert 978586379843 2 [(1978469,1)] p1978469 (by decide +kernel)
private theorem p978826778771 : Nat.Prime 978826778771 := pockCert 978826778771 2 [(17,1), (247339,1)] ⟨p17, p247339⟩ (by decide +kernel)
private theorem p978831725561 : Nat.Prime 978831725561 := pockCert 978831725561 2 [(13,1), (19,1), (83,1), (149,1)] ⟨p13, p19, p83, p149⟩ (by decide +kernel)
private theorem p978871300331 : Nat.Prime 978871300331 := pockCert 978871300331 2 [(11,1), (29,1), (37,1), (191,1)] ⟨p11, p29, p37, p191⟩ (by decide +kernel)
private theorem p979016744483 : Nat.Prime 979016744483 := pockCert 979016744483 3 [(7,1), (19,1), (14879,1)] ⟨p7, p19, p14879⟩ (by decide +kernel)
private theorem p979467986921 : Nat.Prime 979467986921 := pockCert 979467986921 2 [(19,2), (89,1), (139,1)] ⟨p19, p89, p139⟩ (by decide +kernel)
private theorem p979848061193 : Nat.Prime 979848061193 := pockCert 979848061193 2 [(3673,1), (4759,1)] ⟨p3673, p4759⟩ (by decide +kernel)
private theorem p1924781841467 : Nat.Prime 1924781841467 := pockCert 1924781841467 2 [(11,3), (2801,1)] ⟨p11, p2801⟩ (by decide +kernel)
private theorem p1924821082277 : Nat.Prime 1924821082277 := pockCert 1924821082277 2 [(481205270569,1)] p481205270569 (by decide +kernel)
private theorem p1924826968433 : Nat.Prime 1924826968433 := pockCert 1924826968433 2 [(71,2), (3851,1)] ⟨p71, p3851⟩ (by decide +kernel)
private theorem p1924868171777 : Nat.Prime 1924868171777 := pockCert 1924868171777 3 [(2,11), (2417,1)] ⟨p2, p2417⟩ (by decide +kernel)
private theorem p1924891716743 : Nat.Prime 1924891716743 := pockCert 1924891716743 2 [(1768477,1)] p1768477 (by decide +kernel)
private theorem p1924905451373 : Nat.Prime 1924905451373 := pockCert 1924905451373 2 [(23,2), (106859,1)] ⟨p23, p106859⟩ (by decide +kernel)
private theorem p1925015330177 : Nat.Prime 1925015330177 := pockCert 1925015330177 2 [(18318127,1)] p18318127 (by decide +kernel)
private theorem p1925038876043 : Nat.Prime 1925038876043 := pockCert 1925038876043 2 [(1144493981,1)] p1144493981 (by decide +kernel)
private theorem p1925133060947 : Nat.Prime 1925133060947 := pockCert 1925133060947 2 [(962566530473,1)] p962566530473 (by decide +kernel)
private theorem p1925150720873 : Nat.Prime 1925150720873 := pockCert 1925150720873 2 [(240643840109,1)] p240643840109 (by decide +kernel)
private theorem p1925156607533 : Nat.Prime 1925156607533 := pockCert 1925156607533 2 [(442768309,1)] p442768309 (by decide +kernel)
private theorem p1925211550127 : Nat.Prime 1925211550127 := pockCert 1925211550127 2 [(1129,1), (1583,1)] ⟨p1129, p1583⟩ (by decide +kernel)
private theorem p1925244908513 : Nat.Prime 1925244908513 := pockCert 1925244908513 2 [(22902133,1)] p22902133 (by decide +kernel)
private theorem p1925282191757 : Nat.Prime 1925282191757 := pockCert 1925282191757 2 [(8323457,1)] p8323457 (by decide +kernel)
private theorem p1925299852367 : Nat.Prime 1925299852367 := pockCert 1925299852367 2 [(87513629653,1)] p87513629653 (by decide +kernel)
private theorem p1925321437667 : Nat.Prime 1925321437667 := pockCert 1925321437667 2 [(87514610803,1)] p87514610803 (by decide +kernel)
private theorem p1925339098457 : Nat.Prime 1925339098457 := pockCert 1925339098457 2 [(8344627,1)] p8344627 (by decide +kernel)
private theorem p1925346947723 : Nat.Prime 1925346947723 := pockCert 1925346947723 2 [(42054671,1)] p42054671 (by decide +kernel)
private theorem p1925376382613 : Nat.Prime 1925376382613 := pockCert 1925376382613 2 [(481344095653,1)] p481344095653 (by decide +kernel)
private theorem p1925392081313 : Nat.Prime 1925392081313 := pockCert 1925392081313 2 [(21435163,1)] p21435163 (by decide +kernel)
private theorem p1925480387693 : Nat.Prime 1925480387693 := pockCert 1925480387693 2 [(33954299,1)] p33954299 (by decide +kernel)
private theorem p1925605982477 : Nat.Prime 1925605982477 := pockCert 1925605982477 2 [(2,2), (11,1), (36709,1)] ⟨p2, p11, p36709⟩ (by decide +kernel)
private theorem p1925635419347 : Nat.Prime 1925635419347 := pockCert 1925635419347 2 [(2543389,1)] p2543389 (by decide +kernel)
private theorem p1925645231687 : Nat.Prime 1925645231687 := pockCert 1925645231687 2 [(311492273,1)] p311492273 (by decide +kernel)
private theorem p1925651119103 : Nat.Prime 1925651119103 := pockCert 1925651119103 2 [(962825559551,1)] p962825559551 (by decide +kernel)
private theorem p1925676631343 : Nat.Prime 1925676631343 := pockCert 1925676631343 2 [(13999423,1)] p13999423 (by decide +kernel)
private theorem p1925715881273 : Nat.Prime 1925715881273 := pockCert 1925715881273 2 [(494280257,1)] p494280257 (by decide +kernel)
private theorem p1925794382333 : Nat.Prime 1925794382333 := pockCert 1925794382333 2 [(2,2), (1267961,1)] ⟨p2, p1267961⟩ (by decide +kernel)
private theorem p1925863072073 : Nat.Prime 1925863072073 := pockCert 1925863072073 2 [(4218869,1)] p4218869 (by decide +kernel)
private theorem p1925927837807 : Nat.Prime 1925927837807 := pockCert 1925927837807 2 [(137566274129,1)] p137566274129 (by decide +kernel)
private theorem p1925980828763 : Nat.Prime 1925980828763 := pockCert 1925980828763 2 [(676732547,1)] p676732547 (by decide +kernel)
private theorem p1925998492577 : Nat.Prime 1925998492577 := pockCert 1925998492577 3 [(2,5), (125897,1)] ⟨p2, p125897⟩ (by decide +kernel)
private theorem p1926045596477 : Nat.Prime 1926045596477 := pockCert 1926045596477 2 [(3230341,1)] p3230341 (by decide +kernel)
private theorem p1926106439867 : Nat.Prime 1926106439867 := pockCert 1926106439867 2 [(7,1), (296731,1)] ⟨p7, p296731⟩ (by decide +kernel)
private theorem p1926171209693 : Nat.Prime 1926171209693 := pockCert 1926171209693 2 [(5198057,1)] p5198057 (by decide +kernel)
private theorem p1926200650883 : Nat.Prime 1926200650883 := pockCert 1926200650883 2 [(334293761,1)] p334293761 (by decide +kernel)
private theorem p1926271310657 : Nat.Prime 1926271310657 := pockCert 1926271310657 2 [(390882977,1)] p390882977 (by decide +kernel)
private theorem p1926312529457 : Nat.Prime 1926312529457 := pockCert 1926312529457 3 [(2,4), (7,1), (23,1), (1019,1)] ⟨p2, p7, p23, p1019⟩ (by decide +kernel)
private theorem p1926328231973 : Nat.Prime 1926328231973 := pockCert 1926328231973 2 [(281,1), (157999,1)] ⟨p281, p157999⟩ (by decide +kernel)
private theorem p1926357674363 : Nat.Prime 1926357674363 := pockCert 1926357674363 2 [(3807030977,1)] p3807030977 (by decide +kernel)
private theorem p1926446002883 : Nat.Prime 1926446002883 := pockCert 1926446002883 2 [(61836233,1)] p61836233 (by decide +kernel)
private theorem p1926459743057 : Nat.Prime 1926459743057 := pockCert 1926459743057 2 [(2733901,1)] p2733901 (by decide +kernel)
private theorem p1926530407583 : Nat.Prime 1926530407583 := pockCert 1926530407583 2 [(3807372347,1)] p3807372347 (by decide +kernel)
private theorem p1926540222203 : Nat.Prime 1926540222203 := pockCert 1926540222203 2 [(2,1), (191,1), (3803,1)] ⟨p2, p191, p3803⟩ (by decide +kernel)
private theorem p1926548073917 : Nat.Prime 1926548073917 := pockCert 1926548073917 2 [(29,1), (151,1), (1607,1)] ⟨p29, p151, p1607⟩ (by decide +kernel)
private theorem p1926593221583 : Nat.Prime 1926593221583 := pockCert 1926593221583 3 [(211,1), (726163,1)] ⟨p211, p726163⟩ (by decide +kernel)
private theorem p1926616777097 : Nat.Prime 1926616777097 := pockCert 1926616777097 3 [(2,3), (11,1), (113,1), (659,1)] ⟨p2, p11, p113, p659⟩ (by decide +kernel)
private theorem p1926624628967 : Nat.Prime 1926624628967 := pockCert 1926624628967 2 [(26035467959,1)] p26035467959 (by decide +kernel)
private theorem p1926663888557 : Nat.Prime 1926663888557 := pockCert 1926663888557 2 [(1183454477,1)] p1183454477 (by decide +kernel)
private theorem p1926665851547 : Nat.Prime 1926665851547 := pockCert 1926665851547 2 [(3266831,1)] p3266831 (by decide +kernel)
private theorem p1926681555503 : Nat.Prime 1926681555503 := pockCert 1926681555503 2 [(7961494031,1)] p7961494031 (by decide +kernel)
private theorem p1926765965363 : Nat.Prime 1926765965363 := pockCert 1926765965363 2 [(21574877,1)] p21574877 (by decide +kernel)
private theorem p1926789521933 : Nat.Prime 1926789521933 := pockCert 1926789521933 2 [(126197899,1)] p126197899 (by decide +kernel)
private theorem p1926830746277 : Nat.Prime 1926830746277 := pockCert 1926830746277 2 [(2,2), (887399,1)] ⟨p2, p887399⟩ (by decide +kernel)
private theorem p1926852340157 : Nat.Prime 1926852340157 := pockCert 1926852340157 2 [(481713085039,1)] p481713085039 (by decide +kernel)
private theorem p1926877860353 : Nat.Prime 1926877860353 := pockCert 1926877860353 2 [(3763433321,1)] p3763433321 (by decide +kernel)
private theorem p1926977979677 : Nat.Prime 1926977979677 := pockCert 1926977979677 2 [(1429508887,1)] p1429508887 (by decide +kernel)
private theorem p1927001537543 : Nat.Prime 1927001537543 := pockCert 1927001537543 2 [(47409377,1)] p47409377 (by decide +kernel)
private theorem p1927058469647 : Nat.Prime 1927058469647 := pockCert 1927058469647 2 [(2476938907,1)] p2476938907 (by decide +kernel)
private theorem p1927135034837 : Nat.Prime 1927135034837 := pockCert 1927135034837 2 [(43798523519,1)] p43798523519 (by decide +kernel)
private theorem p1927158593663 : Nat.Prime 1927158593663 := pockCert 1927158593663 2 [(79,1), (173273,1)] ⟨p79, p173273⟩ (by decide +kernel)
private theorem p1927166446637 : Nat.Prime 1927166446637 := pockCert 1927166446637 2 [(67,1), (193841,1)] ⟨p67, p193841⟩ (by decide +kernel)
private theorem p1927182152633 : Nat.Prime 1927182152633 := pockCert 1927182152633 2 [(58712593,1)] p58712593 (by decide +kernel)
private theorem p1927205711747 : Nat.Prime 1927205711747 := pockCert 1927205711747 2 [(3720474347,1)] p3720474347 (by decide +kernel)
private theorem p1927252830407 : Nat.Prime 1927252830407 := pockCert 1927252830407 2 [(625325383,1)] p625325383 (by decide +kernel)
private theorem p1927323509477 : Nat.Prime 1927323509477 := pockCert 1927323509477 2 [(2691792611,1)] p2691792611 (by decide +kernel)
private theorem p1927331362787 : Nat.Prime 1927331362787 := pockCert 1927331362787 2 [(963665681393,1)] p963665681393 (by decide +kernel)
private theorem p1927341179447 : Nat.Prime 1927341179447 := pockCert 1927341179447 5 [(2,1), (211,1), (3697,1)] ⟨p2, p211, p3697⟩ (by decide +kernel)
private theorem p1927349032793 : Nat.Prime 1927349032793 := pockCert 1927349032793 2 [(149,1), (183593,1)] ⟨p149, p183593⟩ (by decide +kernel)
private theorem p1927419713627 : Nat.Prime 1927419713627 := pockCert 1927419713627 2 [(1108987177,1)] p1108987177 (by decide +kernel)
private theorem p1927482542123 : Nat.Prime 1927482542123 := pockCert 1927482542123 2 [(2030053,1)] p2030053 (by decide +kernel)
private theorem p1927702449923 : Nat.Prime 1927702449923 := pockCert 1927702449923 2 [(1759,1), (98323,1)] ⟨p1759, p98323⟩ (by decide +kernel)
private theorem p1927708340483 : Nat.Prime 1927708340483 := pockCert 1927708340483 2 [(4136713177,1)] p4136713177 (by decide +kernel)
private theorem p1927724048687 : Nat.Prime 1927724048687 := pockCert 1927724048687 2 [(18186075931,1)] p18186075931 (by decide +kernel)
private theorem p1927731902813 : Nat.Prime 1927731902813 := pockCert 1927731902813 2 [(25299647,1)] p25299647 (by decide +kernel)
private theorem p1927773137237 : Nat.Prime 1927773137237 := pockCert 1927773137237 2 [(481943284309,1)] p481943284309 (by decide +kernel)
private theorem p1927796699963 : Nat.Prime 1927796699963 := pockCert 1927796699963 2 [(137699764283,1)] p137699764283 (by decide +kernel)
private theorem p1927820262833 : Nat.Prime 1927820262833 := pockCert 1927820262833 2 [(35742737,1)] p35742737 (by decide +kernel)
private theorem p1927826153573 : Nat.Prime 1927826153573 := pockCert 1927826153573 2 [(3735547,1)] p3735547 (by decide +kernel)
private theorem p1927835971493 : Nat.Prime 1927835971493 := pockCert 1927835971493 2 [(211,1), (40357,1)] ⟨p211, p40357⟩ (by decide +kernel)
private theorem p1927849716623 : Nat.Prime 1927849716623 := pockCert 1927849716623 2 [(1191501679,1)] p1191501679 (by decide +kernel)
private theorem p1927912552127 : Nat.Prime 1927912552127 := pockCert 1927912552127 2 [(59171093,1)] p59171093 (by decide +kernel)
private theorem p1927967534033 : Nat.Prime 1927967534033 := pockCert 1927967534033 2 [(1582813,1)] p1582813 (by decide +kernel)
private theorem p1928006807303 : Nat.Prime 1928006807303 := pockCert 1928006807303 2 [(14218549,1)] p14218549 (by decide +kernel)
private theorem p1928030371457 : Nat.Prime 1928030371457 := pockCert 1928030371457 2 [(14250461,1)] p14250461 (by decide +kernel)
private theorem p1928032335143 : Nat.Prime 1928032335143 := pockCert 1928032335143 2 [(71,1), (163,1), (4519,1)] ⟨p71, p163, p4519⟩ (by decide +kernel)
private theorem p1928061790553 : Nat.Prime 1928061790553 := pockCert 1928061790553 2 [(193,1), (97841,1)] ⟨p193, p97841⟩ (by decide +kernel)
private theorem p1928085355043 : Nat.Prime 1928085355043 := pockCert 1928085355043 2 [(431725337,1)] p431725337 (by decide +kernel)
private theorem p1928101064783 : Nat.Prime 1928101064783 := pockCert 1928101064783 2 [(964050532391,1)] p964050532391 (by decide +kernel)
private theorem p1928212998533 : Nat.Prime 1928212998533 := pockCert 1928212998533 2 [(3795694879,1)] p3795694879 (by decide +kernel)
private theorem p1928283695207 : Nat.Prime 1928283695207 := pockCert 1928283695207 2 [(11,2), (29,1), (457,1)] ⟨p11, p29, p457⟩ (by decide +kernel)
private theorem p1928533107713 : Nat.Prime 1928533107713 := pockCert 1928533107713 3 [(2,10), (29303,1)] ⟨p2, p29303⟩ (by decide +kernel)
private theorem p1928550783227 : Nat.Prime 1928550783227 := pockCert 1928550783227 2 [(127,1), (379,2)] ⟨p127, p379⟩ (by decide +kernel)
private theorem p1928566494863 : Nat.Prime 1928566494863 := pockCert 1928566494863 2 [(51574223,1)] p51574223 (by decide +kernel)
private theorem p1928595954353 : Nat.Prime 1928595954353 := pockCert 1928595954353 2 [(1117,1), (1621,1)] ⟨p1117, p1621⟩ (by decide +kernel)
private theorem p1928619522107 : Nat.Prime 1928619522107 := pockCert 1928619522107 2 [(964309761053,1)] p964309761053 (by decide +kernel)
private theorem p1928627378057 : Nat.Prime 1928627378057 := pockCert 1928627378057 2 [(241078422257,1)] p241078422257 (by decide +kernel)
private theorem p1928637198017 : Nat.Prime 1928637198017 := pockCert 1928637198017 2 [(30134956219,1)] p30134956219 (by decide +kernel)
private theorem p1928668622057 : Nat.Prime 1928668622057 := pockCert 1928668622057 2 [(11,1), (113,1), (4057,1)] ⟨p11, p113, p4057⟩ (by decide +kernel)
private theorem p1928707902467 : Nat.Prime 1928707902467 := pockCert 1928707902467 2 [(964353951233,1)] p964353951233 (by decide +kernel)
private theorem p1928768787893 : Nat.Prime 1928768787893 := pockCert 1928768787893 2 [(16627317137,1)] p16627317137 (by decide +kernel)
private theorem p1928784500417 : Nat.Prime 1928784500417 := pockCert 1928784500417 2 [(30137257819,1)] p30137257819 (by decide +kernel)
private theorem p1928825746097 : Nat.Prime 1928825746097 := pockCert 1928825746097 2 [(4156952039,1)] p4156952039 (by decide +kernel)
private theorem p1928943593327 : Nat.Prime 1928943593327 := pockCert 1928943593327 2 [(82695001,1)] p82695001 (by decide +kernel)
private theorem p1928973055697 : Nat.Prime 1928973055697 := pockCert 1928973055697 2 [(1916371,1)] p1916371 (by decide +kernel)
private theorem p1929020195957 : Nat.Prime 1929020195957 := pockCert 1929020195957 2 [(1594279,1)] p1594279 (by decide +kernel)
private theorem p1929116442443 : Nat.Prime 1929116442443 := pockCert 1929116442443 2 [(7,1), (233881,1)] ⟨p7, p233881⟩ (by decide +kernel)
private theorem p1929216619907 : Nat.Prime 1929216619907 := pockCert 1929216619907 2 [(46628719,1)] p46628719 (by decide +kernel)
private theorem p1929326621687 : Nat.Prime 1929326621687 := pockCert 1929326621687 2 [(964663310843,1)] p964663310843 (by decide +kernel)
private theorem p1929334479077 : Nat.Prime 1929334479077 := pockCert 1929334479077 2 [(4268439113,1)] p4268439113 (by decide +kernel)
private theorem p1929352158263 : Nat.Prime 1929352158263 := pockCert 1929352158263 2 [(26072326463,1)] p26072326463 (by decide +kernel)
private theorem p1929462163907 : Nat.Prime 1929462163907 := pockCert 1929462163907 2 [(338383403,1)] p338383403 (by decide +kernel)
private theorem p1929485736953 : Nat.Prime 1929485736953 := pockCert 1929485736953 2 [(22284553,1)] p22284553 (by decide +kernel)
private theorem p1929493594667 : Nat.Prime 1929493594667 := pockCert 1929493594667 3 [(11,1), (43,1), (53,1), (211,1)] ⟨p11, p43, p53, p211⟩ (by decide +kernel)
private theorem p1929509310143 : Nat.Prime 1929509310143 := pockCert 1929509310143 2 [(1971869,1)] p1971869 (by decide +kernel)
private theorem p1929523061237 : Nat.Prime 1929523061237 := pockCert 1929523061237 2 [(4391,1), (10357,1)] ⟨p4391, p10357⟩ (by decide +kernel)
private theorem p1929587888483 : Nat.Prime 1929587888483 := pockCert 1929587888483 2 [(964793944241,1)] p964793944241 (by decide +kernel)
private theorem p1929633071753 : Nat.Prime 1929633071753 := pockCert 1929633071753 2 [(163,1), (62801,1)] ⟨p163, p62801⟩ (by decide +kernel)
private theorem p1929682184603 : Nat.Prime 1929682184603 := pockCert 1929682184603 2 [(25666811,1)] p25666811 (by decide +kernel)
private theorem p1929688078187 : Nat.Prime 1929688078187 := pockCert 1929688078187 2 [(3265201,1)] p3265201 (by decide +kernel)
private theorem p1929862925273 : Nat.Prime 1929862925273 := pockCert 1929862925273 2 [(4551563503,1)] p4551563503 (by decide +kernel)
private theorem p1929941510813 : Nat.Prime 1929941510813 := pockCert 1929941510813 2 [(68926482529,1)] p68926482529 (by decide +kernel)
private theorem p1930004380397 : Nat.Prime 1930004380397 := pockCert 1930004380397 2 [(241612967,1)] p241612967 (by decide +kernel)
private theorem p1930051533257 : Nat.Prime 1930051533257 := pockCert 1930051533257 2 [(11,1), (499,1), (613,1)] ⟨p11, p499, p613⟩ (by decide +kernel)
private theorem p1930065286283 : Nat.Prime 1930065286283 := pockCert 1930065286283 2 [(137861806163,1)] p137861806163 (by decide +kernel)
private theorem p1930075109903 : Nat.Prime 1930075109903 := pockCert 1930075109903 2 [(918208901,1)] p918208901 (by decide +kernel)
private theorem p1930098686693 : Nat.Prime 1930098686693 := pockCert 1930098686693 2 [(23,2), (16417,1)] ⟨p23, p16417⟩ (by decide +kernel)
private theorem p1930128157883 : Nat.Prime 1930128157883 := pockCert 1930128157883 2 [(70334821,1)] p70334821 (by decide +kernel)
private theorem p1930169417927 : Nat.Prime 1930169417927 := pockCert 1930169417927 2 [(22443830441,1)] p22443830441 (by decide +kernel)
private theorem p1930198889657 : Nat.Prime 1930198889657 := pockCert 1930198889657 2 [(9673049,1)] p9673049 (by decide +kernel)
private theorem p1930334462513 : Nat.Prime 1930334462513 := pockCert 1930334462513 2 [(17854951,1)] p17854951 (by decide +kernel)
private theorem p1930466110277 : Nat.Prime 1930466110277 := pockCert 1930466110277 2 [(7478137,1)] p7478137 (by decide +kernel)
private theorem p1930483794647 : Nat.Prime 1930483794647 := pockCert 1930483794647 2 [(11,2), (116747,1)] ⟨p11, p116747⟩ (by decide +kernel)
private theorem p1930507373933 : Nat.Prime 1930507373933 := pockCert 1930507373933 2 [(43,2), (1789,1)] ⟨p43, p1789⟩ (by decide +kernel)
private theorem p1930576147673 : Nat.Prime 1930576147673 := pockCert 1930576147673 2 [(947,1), (27847,1)] ⟨p947, p27847⟩ (by decide +kernel)
private theorem p1930623307517 : Nat.Prime 1930623307517 := pockCert 1930623307517 2 [(15250271,1)] p15250271 (by decide +kernel)
private theorem p1930670467937 : Nat.Prime 1930670467937 := pockCert 1930670467937 2 [(1923469,1)] p1923469 (by decide +kernel)
private theorem p1930672432967 : Nat.Prime 1930672432967 := pockCert 1930672432967 2 [(1064317769,1)] p1064317769 (by decide +kernel)
private theorem p1930711733777 : Nat.Prime 1930711733777 := pockCert 1930711733777 3 [(2,4), (7,1), (13241,1)] ⟨p2, p7, p13241⟩ (by decide +kernel)
private theorem p1930717628933 : Nat.Prime 1930717628933 := pockCert 1930717628933 2 [(482679407233,1)] p482679407233 (by decide +kernel)
private theorem p1930719593987 : Nat.Prime 1930719593987 := pockCert 1930719593987 2 [(14408355179,1)] p14408355179 (by decide +kernel)
private theorem p1930741209647 : Nat.Prime 1930741209647 := pockCert 1930741209647 2 [(965370604823,1)] p965370604823 (by decide +kernel)
private theorem p1930796231873 : Nat.Prime 1930796231873 := pockCert 1930796231873 3 [(2,6), (127,1), (4271,1)] ⟨p2, p127, p4271⟩ (by decide +kernel)
private theorem p1930908243827 : Nat.Prime 1930908243827 := pockCert 1930908243827 2 [(965454121913,1)] p965454121913 (by decide +kernel)
private theorem p1930914139283 : Nat.Prime 1930914139283 := pockCert 1930914139283 2 [(1967137,1)] p1967137 (by decide +kernel)
private theorem p1930947547037 : Nat.Prime 1930947547037 := pockCert 1930947547037 2 [(72493901,1)] p72493901 (by decide +kernel)
private theorem p1930984885457 : Nat.Prime 1930984885457 := pockCert 1930984885457 3 [(2,4), (11,1), (37,1), (599,1)] ⟨p2, p11, p37, p599⟩ (by decide +kernel)
private theorem p1931002572203 : Nat.Prime 1931002572203 := pockCert 1931002572203 2 [(3816210617,1)] p3816210617 (by decide +kernel)
private theorem p1931024189447 : Nat.Prime 1931024189447 := pockCert 1931024189447 2 [(37,1), (331739,1)] ⟨p37, p331739⟩ (by decide +kernel)
private theorem p1931032050293 : Nat.Prime 1931032050293 := pockCert 1931032050293 2 [(967450927,1)] p967450927 (by decide +kernel)
private theorem p1931136208013 : Nat.Prime 1931136208013 := pockCert 1931136208013 2 [(11,2), (104869,1)] ⟨p11, p104869⟩ (by decide +kernel)
private theorem p1931165687123 : Nat.Prime 1931165687123 := pockCert 1931165687123 2 [(137,1), (32783,1)] ⟨p137, p32783⟩ (by decide +kernel)
private theorem p1931214819473 : Nat.Prime 1931214819473 := pockCert 1931214819473 2 [(120700926217,1)] p120700926217 (by decide +kernel)
private theorem p1931244299183 : Nat.Prime 1931244299183 := pockCert 1931244299183 2 [(265207951,1)] p265207951 (by decide +kernel)
private theorem p1931291467187 : Nat.Prime 1931291467187 := pockCert 1931291467187 2 [(1413829771,1)] p1413829771 (by decide +kernel)
private theorem p1931301293927 : Nat.Prime 1931301293927 := pockCert 1931301293927 2 [(4657,1), (22541,1)] ⟨p4657, p22541⟩ (by decide +kernel)
private theorem p1931338635767 : Nat.Prime 1931338635767 := pockCert 1931338635767 2 [(4040457397,1)] p4040457397 (by decide +kernel)
private theorem p1931385804923 : Nat.Prime 1931385804923 := pockCert 1931385804923 2 [(137956128923,1)] p137956128923 (by decide +kernel)
private theorem p1931427078407 : Nat.Prime 1931427078407 := pockCert 1931427078407 2 [(150118691,1)] p150118691 (by decide +kernel)
private theorem p1931456559737 : Nat.Prime 1931456559737 := pockCert 1931456559737 2 [(11,1), (127,1), (1901,1)] ⟨p11, p127, p1901⟩ (by decide +kernel)
private theorem p1931497833977 : Nat.Prime 1931497833977 := pockCert 1931497833977 2 [(241437229247,1)] p241437229247 (by decide +kernel)
private theorem p1931503730333 : Nat.Prime 1931503730333 := pockCert 1931503730333 2 [(79,1), (401,1), (673,1)] ⟨p79, p401, p673⟩ (by decide +kernel)
private theorem p1931537143187 : Nat.Prime 1931537143187 := pockCert 1931537143187 2 [(137966938799,1)] p137966938799 (by decide +kernel)
private theorem p1931631486923 : Nat.Prime 1931631486923 := pockCert 1931631486923 2 [(965815743461,1)] p965815743461 (by decide +kernel)
private theorem p1931660969813 : Nat.Prime 1931660969813 := pockCert 1931660969813 2 [(7,1), (954097,1)] ⟨p7, p954097⟩ (by decide +kernel)
private theorem p1931686521833 : Nat.Prime 1931686521833 := pockCert 1931686521833 2 [(2079533,1)] p2079533 (by decide +kernel)
private theorem p1931733695237 : Nat.Prime 1931733695237 := pockCert 1931733695237 2 [(20997105383,1)] p20997105383 (by decide +kernel)
private theorem p1931778903623 : Nat.Prime 1931778903623 := pockCert 1931778903623 2 [(32229619,1)] p32229619 (by decide +kernel)
private theorem p1931802490817 : Nat.Prime 1931802490817 := pockCert 1931802490817 3 [(2,6), (61469,1)] ⟨p2, p61469⟩ (by decide +kernel)
private theorem p1931820181307 : Nat.Prime 1931820181307 := pockCert 1931820181307 2 [(112800431,1)] p112800431 (by decide +kernel)
private theorem p1931999056367 : Nat.Prime 1931999056367 := pockCert 1931999056367 2 [(8548668391,1)] p8548668391 (by decide +kernel)
private theorem p1932038370677 : Nat.Prime 1932038370677 := pockCert 1932038370677 2 [(145528651,1)] p145528651 (by decide +kernel)
private theorem p1932093411383 : Nat.Prime 1932093411383 := pockCert 1932093411383 2 [(12828113,1)] p12828113 (by decide +kernel)
private theorem p1932250674863 : Nat.Prime 1932250674863 := pockCert 1932250674863 2 [(966125337431,1)] p966125337431 (by decide +kernel)
private theorem p1932276230783 : Nat.Prime 1932276230783 := pockCert 1932276230783 2 [(42006005017,1)] p42006005017 (by decide +kernel)
private theorem p1932291957587 : Nat.Prime 1932291957587 := pockCert 1932291957587 2 [(2409341593,1)] p2409341593 (by decide +kernel)
private theorem p1932305718593 : Nat.Prime 1932305718593 := pockCert 1932305718593 3 [(2,6), (57793,1)] ⟨p2, p57793⟩ (by decide +kernel)
private theorem p1932329309003 : Nat.Prime 1932329309003 := pockCert 1932329309003 2 [(1668053,1)] p1668053 (by decide +kernel)
private theorem p1932362728997 : Nat.Prime 1932362728997 := pockCert 1932362728997 2 [(1302131219,1)] p1302131219 (by decide +kernel)
private theorem p1932470854487 : Nat.Prime 1932470854487 := pockCert 1932470854487 2 [(966235427243,1)] p966235427243 (by decide +kernel)
private theorem p1932510173597 : Nat.Prime 1932510173597 := pockCert 1932510173597 2 [(331,1), (4253,1)] ⟨p331, p4253⟩ (by decide +kernel)
private theorem p1932512139563 : Nat.Prime 1932512139563 := pockCert 1932512139563 2 [(37,1), (137,1), (3851,1)] ⟨p37, p137, p3851⟩ (by decide +kernel)
private theorem p1932541629173 : Nat.Prime 1932541629173 := pockCert 1932541629173 2 [(79423871,1)] p79423871 (by decide +kernel)
private theorem p1932724469777 : Nat.Prime 1932724469777 := pockCert 1932724469777 2 [(120795279361,1)] p120795279361 (by decide +kernel)
private theorem p1932810978023 : Nat.Prime 1932810978023 := pockCert 1932810978023 2 [(199135687,1)] p199135687 (by decide +kernel)
private theorem p1932816876383 : Nat.Prime 1932816876383 := pockCert 1932816876383 2 [(14106299,1)] p14106299 (by decide +kernel)
private theorem p1932911251367 : Nat.Prime 1932911251367 := pockCert 1932911251367 2 [(149,1), (277,1), (1409,1)] ⟨p149, p277, p1409⟩ (by decide +kernel)
private theorem p1933052818163 : Nat.Prime 1933052818163 := pockCert 1933052818163 2 [(222241069,1)] p222241069 (by decide +kernel)
private theorem p1933107873317 : Nat.Prime 1933107873317 := pockCert 1933107873317 2 [(412704499,1)] p412704499 (by decide +kernel)
private theorem p1933125569783 : Nat.Prime 1933125569783 := pockCert 1933125569783 2 [(25026871,1)] p25026871 (by decide +kernel)
private theorem p1933178659667 : Nat.Prime 1933178659667 := pockCert 1933178659667 2 [(1415317,1)] p1415317 (by decide +kernel)
private theorem p1933217985977 : Nat.Prime 1933217985977 := pockCert 1933217985977 2 [(23,2), (191,1), (239,1)] ⟨p23, p191, p239⟩ (by decide +kernel)
private theorem p1933219952303 : Nat.Prime 1933219952303 := pockCert 1933219952303 2 [(966609976151,1)] p966609976151 (by decide +kernel)
private theorem p1933243548293 : Nat.Prime 1933243548293 := pockCert 1933243548293 2 [(53,1), (75709,1)] ⟨p53, p75709⟩ (by decide +kernel)
private theorem p1933306471637 : Nat.Prime 1933306471637 := pockCert 1933306471637 2 [(483326617909,1)] p483326617909 (by decide +kernel)
private theorem p1933343832857 : Nat.Prime 1933343832857 := pockCert 1933343832857 2 [(2217137423,1)] p2217137423 (by decide +kernel)
private theorem p1933385127257 : Nat.Prime 1933385127257 := pockCert 1933385127257 2 [(29,1), (37,1), (1801,1)] ⟨p29, p37, p1801⟩ (by decide +kernel)
private theorem p1933424455667 : Nat.Prime 1933424455667 := pockCert 1933424455667 2 [(2375214319,1)] p2375214319 (by decide +kernel)
private theorem p1933430354963 : Nat.Prime 1933430354963 := pockCert 1933430354963 2 [(527971151,1)] p527971151 (by decide +kernel)
private theorem p1933461818027 : Nat.Prime 1933461818027 := pockCert 1933461818027 2 [(33309131,1)] p33309131 (by decide +kernel)
private theorem p1933518845483 : Nat.Prime 1933518845483 := pockCert 1933518845483 2 [(57810167,1)] p57810167 (by decide +kernel)
private theorem p1933524744923 : Nat.Prime 1933524744923 := pockCert 1933524744923 2 [(137,1), (78101,1)] ⟨p137, p78101⟩ (by decide +kernel)
private theorem p1933542443297 : Nat.Prime 1933542443297 := pockCert 1933542443297 3 [(2,5), (127,1), (4019,1)] ⟨p2, p127, p4019⟩ (by decide +kernel)
private theorem p1933650601787 : Nat.Prime 1933650601787 := pockCert 1933650601787 2 [(50452711,1)] p50452711 (by decide +kernel)
private theorem p1933666334183 : Nat.Prime 1933666334183 := pockCert 1933666334183 2 [(143383237,1)] p143383237 (by decide +kernel)
private theorem p1933715498333 : Nat.Prime 1933715498333 := pockCert 1933715498333 2 [(2,2), (23,1), (37,1), (1499,1)] ⟨p2, p23, p37, p1499⟩ (by decide +kernel)
private theorem p1933721398073 : Nat.Prime 1933721398073 := pockCert 1933721398073 2 [(3953923,1)] p3953923 (by decide +kernel)
private theorem p1933807928627 : Nat.Prime 1933807928627 := pockCert 1933807928627 2 [(138129137759,1)] p138129137759 (by decide +kernel)
private theorem p1933825628297 : Nat.Prime 1933825628297 := pockCert 1933825628297 2 [(545661859,1)] p545661859 (by decide +kernel)
private theorem p1933855127927 : Nat.Prime 1933855127927 := pockCert 1933855127927 2 [(966927563963,1)] p966927563963 (by decide +kernel)
private theorem p1933927894643 : Nat.Prime 1933927894643 := pockCert 1933927894643 2 [(14905951,1)] p14905951 (by decide +kernel)
private theorem p1933943628167 : Nat.Prime 1933943628167 := pockCert 1933943628167 2 [(1804951,1)] p1804951 (by decide +kernel)
private theorem p1933973128697 : Nat.Prime 1933973128697 := pockCert 1933973128697 2 [(15153679,1)] p15153679 (by decide +kernel)
private theorem p1934014429817 : Nat.Prime 1934014429817 := pockCert 1934014429817 2 [(359,1), (4783,1)] ⟨p359, p4783⟩ (by decide +kernel)
private theorem p1934020330013 : Nat.Prime 1934020330013 := pockCert 1934020330013 2 [(483505082503,1)] p483505082503 (by decide +kernel)
private theorem p1934043930887 : Nat.Prime 1934043930887 := pockCert 1934043930887 2 [(967021965443,1)] p967021965443 (by decide +kernel)
private theorem p1934061631637 : Nat.Prime 1934061631637 := pockCert 1934061631637 2 [(483515407909,1)] p483515407909 (by decide +kernel)
private theorem p1934099000153 : Nat.Prime 1934099000153 := pockCert 1934099000153 3 [(2,3), (11,1), (67,1), (1373,1)] ⟨p2, p11, p67, p1373⟩ (by decide +kernel)
private theorem p1934108834033 : Nat.Prime 1934108834033 := pockCert 1934108834033 2 [(120881802127,1)] p120881802127 (by decide +kernel)
private theorem p1934281914413 : Nat.Prime 1934281914413 := pockCert 1934281914413 2 [(13332887,1)] p13332887 (by decide +kernel)
private theorem p1934305516883 : Nat.Prime 1934305516883 := pockCert 1934305516883 2 [(233668219,1)] p233668219 (by decide +kernel)
private theorem p1934374358243 : Nat.Prime 1934374358243 := pockCert 1934374358243 2 [(365389943,1)] p365389943 (by decide +kernel)
private theorem p1934376325157 : Nat.Prime 1934376325157 := pockCert 1934376325157 2 [(149,1), (53617,1)] ⟨p149, p53617⟩ (by decide +kernel)
private theorem p1934439266933 : Nat.Prime 1934439266933 := pockCert 1934439266933 2 [(29,1), (163,1), (751,1)] ⟨p29, p163, p751⟩ (by decide +kernel)
private theorem p1934486473937 : Nat.Prime 1934486473937 := pockCert 1934486473937 2 [(33371627,1)] p33371627 (by decide +kernel)
private theorem p1934494341827 : Nat.Prime 1934494341827 := pockCert 1934494341827 2 [(272387263,1)] p272387263 (by decide +kernel)
private theorem p1934580889673 : Nat.Prime 1934580889673 := pockCert 1934580889673 2 [(2380589,1)] p2380589 (by decide +kernel)
private theorem p1934675307713 : Nat.Prime 1934675307713 := pockCert 1934675307713 2 [(4318471669,1)] p4318471669 (by decide +kernel)
private theorem p1934681208917 : Nat.Prime 1934681208917 := pockCert 1934681208917 2 [(102277501,1)] p102277501 (by decide +kernel)
private theorem p1934712682157 : Nat.Prime 1934712682157 := pockCert 1934712682157 2 [(2,2), (383153,1)] ⟨p2, p383153⟩ (by decide +kernel)
private theorem p1934728418873 : Nat.Prime 1934728418873 := pockCert 1934728418873 2 [(2218725251,1)] p2218725251 (by decide +kernel)
private theorem p1934730385967 : Nat.Prime 1934730385967 := pockCert 1934730385967 2 [(27414209,1)] p27414209 (by decide +kernel)
private theorem p1934801202017 : Nat.Prime 1934801202017 := pockCert 1934801202017 2 [(2628805981,1)] p2628805981 (by decide +kernel)
private theorem p1934816939093 : Nat.Prime 1934816939093 := pockCert 1934816939093 2 [(530959643,1)] p530959643 (by decide +kernel)
private theorem p1934822840513 : Nat.Prime 1934822840513 := pockCert 1934822840513 3 [(2,6), (28351,1)] ⟨p2, p28351⟩ (by decide +kernel)
private theorem p1934870052197 : Nat.Prime 1934870052197 := pockCert 1934870052197 2 [(71,1), (210659,1)] ⟨p71, p210659⟩ (by decide +kernel)
private theorem p1934887756727 : Nat.Prime 1934887756727 := pockCert 1934887756727 2 [(8561450251,1)] p8561450251 (by decide +kernel)
private theorem p1934917264457 : Nat.Prime 1934917264457 := pockCert 1934917264457 2 [(111612671,1)] p111612671 (by decide +kernel)
private theorem p1934934969203 : Nat.Prime 1934934969203 := pockCert 1934934969203 2 [(4358531,1)] p4358531 (by decide +kernel)
private theorem p1934958575657 : Nat.Prime 1934958575657 := pockCert 1934958575657 2 [(241869821957,1)] p241869821957 (by decide +kernel)
private theorem p1934990051153 : Nat.Prime 1934990051153 := pockCert 1934990051153 2 [(5258125139,1)] p5258125139 (by decide +kernel)
private theorem p1935013657943 : Nat.Prime 1935013657943 := pockCert 1935013657943 2 [(967506828971,1)] p967506828971 (by decide +kernel)
private theorem p1935043166633 : Nat.Prime 1935043166633 := pockCert 1935043166633 2 [(3958957,1)] p3958957 (by decide +kernel)
private theorem p1935058904693 : Nat.Prime 1935058904693 := pockCert 1935058904693 2 [(37,1), (109,1), (2633,1)] ⟨p37, p109, p2633⟩ (by decide +kernel)
private theorem p1935123824867 : Nat.Prime 1935123824867 := pockCert 1935123824867 2 [(29,1), (197,1), (1493,1)] ⟨p29, p197, p1493⟩ (by decide +kernel)
private theorem p1935153334397 : Nat.Prime 1935153334397 := pockCert 1935153334397 2 [(1648943,1)] p1648943 (by decide +kernel)
private theorem p1935155301707 : Nat.Prime 1935155301707 := pockCert 1935155301707 2 [(11,1), (659,1), (2069,1)] ⟨p11, p659, p2069⟩ (by decide +kernel)
private theorem p1935224158187 : Nat.Prime 1935224158187 := pockCert 1935224158187 2 [(2245889,1)] p2245889 (by decide +kernel)
private theorem p1935232027577 : Nat.Prime 1935232027577 := pockCert 1935232027577 2 [(3062075993,1)] p3062075993 (by decide +kernel)
private theorem p1935249733763 : Nat.Prime 1935249733763 := pockCert 1935249733763 2 [(967624866881,1)] p967624866881 (by decide +kernel)
private theorem p1935255635843 : Nat.Prime 1935255635843 := pockCert 1935255635843 2 [(17134951,1)] p17134951 (by decide +kernel)
private theorem p1935289081133 : Nat.Prime 1935289081133 := pockCert 1935289081133 2 [(11,1), (71,1), (5209,1)] ⟨p11, p71, p5209⟩ (by decide +kernel)
private theorem p1935359907407 : Nat.Prime 1935359907407 := pockCert 1935359907407 2 [(10399,1), (15877,1)] ⟨p10399, p15877⟩ (by decide +kernel)
private theorem p1935436637333 : Nat.Prime 1935436637333 := pockCert 1935436637333 2 [(43987196303,1)] p43987196303 (by decide +kernel)
private theorem p1935468116717 : Nat.Prime 1935468116717 := pockCert 1935468116717 2 [(1243874111,1)] p1243874111 (by decide +kernel)
private theorem p1935477954077 : Nat.Prime 1935477954077 := pockCert 1935477954077 2 [(483869488519,1)] p483869488519 (by decide +kernel)
private theorem p1935515336273 : Nat.Prime 1935515336273 := pockCert 1935515336273 3 [(2,4), (631,1), (1093,1)] ⟨p2, p631, p1093⟩ (by decide +kernel)
private theorem p1935627485027 : Nat.Prime 1935627485027 := pockCert 1935627485027 2 [(359,1), (162079,1)] ⟨p359, p162079⟩ (by decide +kernel)
private theorem p1935672738953 : Nat.Prime 1935672738953 := pockCert 1935672738953 2 [(62895527,1)] p62895527 (by decide +kernel)
private theorem p1935698317493 : Nat.Prime 1935698317493 := pockCert 1935698317493 2 [(53,1), (79,1), (14431,1)] ⟨p53, p79, p14431⟩ (by decide +kernel)
private theorem p1935704220257 : Nat.Prime 1935704220257 := pockCert 1935704220257 2 [(60490756883,1)] p60490756883 (by decide +kernel)
private theorem p1935714058217 : Nat.Prime 1935714058217 := pockCert 1935714058217 2 [(284329327,1)] p284329327 (by decide +kernel)
private theorem p1935737669423 : Nat.Prime 1935737669423 := pockCert 1935737669423 2 [(2998531,1)] p2998531 (by decide +kernel)
private theorem p1935879339683 : Nat.Prime 1935879339683 := pockCert 1935879339683 2 [(1061,1), (1381,1)] ⟨p1061, p1381⟩ (by decide +kernel)
private theorem p1935893113457 : Nat.Prime 1935893113457 := pockCert 1935893113457 2 [(137025277,1)] p137025277 (by decide +kernel)
private theorem p1935940338197 : Nat.Prime 1935940338197 := pockCert 1935940338197 2 [(2,2), (23,1), (38557,1)] ⟨p2, p23, p38557⟩ (by decide +kernel)
private theorem p1935987563513 : Nat.Prime 1935987563513 := pockCert 1935987563513 2 [(3408428809,1)] p3408428809 (by decide +kernel)
private theorem p1936050531497 : Nat.Prime 1936050531497 := pockCert 1936050531497 2 [(1146949367,1)] p1146949367 (by decide +kernel)
private theorem p1936099725947 : Nat.Prime 1936099725947 := pockCert 1936099725947 2 [(3196477,1)] p3196477 (by decide +kernel)
private theorem p1936121371703 : Nat.Prime 1936121371703 := pockCert 1936121371703 2 [(89743273,1)] p89743273 (by decide +kernel)
private theorem p1936168599227 : Nat.Prime 1936168599227 := pockCert 1936168599227 2 [(3842077,1)] p3842077 (by decide +kernel)
private theorem p1936170567053 : Nat.Prime 1936170567053 := pockCert 1936170567053 2 [(484042641763,1)] p484042641763 (by decide +kernel)
private theorem p1936223698733 : Nat.Prime 1936223698733 := pockCert 1936223698733 2 [(37,1), (191,1), (239,1)] ⟨p37, p191, p239⟩ (by decide +kernel)
private theorem p1936257152387 : Nat.Prime 1936257152387 := pockCert 1936257152387 2 [(978896437,1)] p978896437 (by decide +kernel)
private theorem p1936351611323 : Nat.Prime 1936351611323 := pockCert 1936351611323 2 [(4475851,1)] p4475851 (by decide +kernel)
private theorem p1936375226417 : Nat.Prime 1936375226417 := pockCert 1936375226417 2 [(287466631,1)] p287466631 (by decide +kernel)
private theorem p1936522824017 : Nat.Prime 1936522824017 := pockCert 1936522824017 2 [(8823553,1)] p8823553 (by decide +kernel)
private theorem p1936524792023 : Nat.Prime 1936524792023 := pockCert 1936524792023 2 [(558720367,1)] p558720367 (by decide +kernel)
private theorem p1936690108097 : Nat.Prime 1936690108097 := pockCert 1936690108097 2 [(107689619,1)] p107689619 (by decide +kernel)
private theorem p1936719629567 : Nat.Prime 1936719629567 := pockCert 1936719629567 2 [(293531317,1)] p293531317 (by decide +kernel)
private theorem p1936735374443 : Nat.Prime 1936735374443 := pockCert 1936735374443 2 [(2129549,1)] p2129549 (by decide +kernel)
private theorem p1936784577593 : Nat.Prime 1936784577593 := pockCert 1936784577593 2 [(242098072199,1)] p242098072199 (by decide +kernel)
private theorem p1936837717697 : Nat.Prime 1936837717697 := pockCert 1936837717697 3 [(2,6), (23,1), (15187,1)] ⟨p2, p23, p15187⟩ (by decide +kernel)
private theorem p1936902667703 : Nat.Prime 1936902667703 := pockCert 1936902667703 2 [(430231601,1)] p430231601 (by decide +kernel)
private theorem p1936997142383 : Nat.Prime 1936997142383 := pockCert 1936997142383 2 [(18273557947,1)] p18273557947 (by decide +kernel)
private theorem p1937026666193 : Nat.Prime 1937026666193 := pockCert 1937026666193 2 [(7084333,1)] p7084333 (by decide +kernel)
private theorem p1937044380587 : Nat.Prime 1937044380587 := pockCert 1937044380587 2 [(67,1), (279329,1)] ⟨p67, p279329⟩ (by decide +kernel)
private theorem p1937060126783 : Nat.Prime 1937060126783 := pockCert 1937060126783 2 [(26197021,1)] p26197021 (by decide +kernel)
private theorem p1937073904757 : Nat.Prime 1937073904757 := pockCert 1937073904757 2 [(484268476189,1)] p484268476189 (by decide +kernel)
private theorem p1937083746197 : Nat.Prime 1937083746197 := pockCert 1937083746197 2 [(2,2), (709,1), (1171,1)] ⟨p2, p709, p1171⟩ (by decide +kernel)
private theorem p1937130985457 : Nat.Prime 1937130985457 := pockCert 1937130985457 3 [(2,4), (67,1), (1747,1)] ⟨p2, p67, p1747⟩ (by decide +kernel)
private theorem p1937144763683 : Nat.Prime 1937144763683 := pockCert 1937144763683 2 [(968572381841,1)] p968572381841 (by decide +kernel)
private theorem p1937160510287 : Nat.Prime 1937160510287 := pockCert 1937160510287 2 [(59608607,1)] p59608607 (by decide +kernel)
private theorem p1937162478617 : Nat.Prime 1937162478617 := pockCert 1937162478617 2 [(6160361,1)] p6160361 (by decide +kernel)
private theorem p1937233339163 : Nat.Prime 1937233339163 := pockCert 1937233339163 2 [(583152721,1)] p583152721 (by decide +kernel)
private theorem p1937262864773 : Nat.Prime 1937262864773 := pockCert 1937262864773 2 [(53,1), (67,1), (911,1)] ⟨p53, p67, p911⟩ (by decide +kernel)
private theorem p1937327821907 : Nat.Prime 1937327821907 := pockCert 1937327821907 2 [(2038919,1)] p2038919 (by decide +kernel)
private theorem p1937351442953 : Nat.Prime 1937351442953 := pockCert 1937351442953 2 [(1267900159,1)] p1267900159 (by decide +kernel)
private theorem p1937404590833 : Nat.Prime 1937404590833 := pockCert 1937404590833 3 [(2,4), (565189,1)] ⟨p2, p565189⟩ (by decide +kernel)
private theorem p1937438054687 : Nat.Prime 1937438054687 := pockCert 1937438054687 2 [(968719027343,1)] p968719027343 (by decide +kernel)
private theorem p1937445928577 : Nat.Prime 1937445928577 := pockCert 1937445928577 2 [(15136296317,1)] p15136296317 (by decide +kernel)
private theorem p1937475455807 : Nat.Prime 1937475455807 := pockCert 1937475455807 2 [(88067066173,1)] p88067066173 (by decide +kernel)
private theorem p1937499077753 : Nat.Prime 1937499077753 := pockCert 1937499077753 2 [(5915233,1)] p5915233 (by decide +kernel)
private theorem p1937508920273 : Nat.Prime 1937508920273 := pockCert 1937508920273 2 [(71,1), (165379,1)] ⟨p71, p165379⟩ (by decide +kernel)
private theorem p1937538447983 : Nat.Prime 1937538447983 := pockCert 1937538447983 2 [(6767653,1)] p6767653 (by decide +kernel)
private theorem p1937562070313 : Nat.Prime 1937562070313 := pockCert 1937562070313 2 [(87026683,1)] p87026683 (by decide +kernel)
private theorem p1937585692787 : Nat.Prime 1937585692787 := pockCert 1937585692787 2 [(968792846393,1)] p968792846393 (by decide +kernel)
private theorem p1937593566977 : Nat.Prime 1937593566977 := pockCert 1937593566977 2 [(7568724871,1)] p7568724871 (by decide +kernel)
private theorem p1937632938167 : Nat.Prime 1937632938167 := pockCert 1937632938167 2 [(64877551,1)] p64877551 (by decide +kernel)
private theorem p1937634906737 : Nat.Prime 1937634906737 := pockCert 1937634906737 2 [(17472541,1)] p17472541 (by decide +kernel)
private theorem p1937721524807 : Nat.Prime 1937721524807 := pockCert 1937721524807 2 [(33408991807,1)] p33408991807 (by decide +kernel)
private theorem p1937753022767 : Nat.Prime 1937753022767 := pockCert 1937753022767 2 [(2380531969,1)] p2380531969 (by decide +kernel)
private theorem p1937792395577 : Nat.Prime 1937792395577 := pockCert 1937792395577 3 [(2,3), (37,1), (43,1), (211,1)] ⟨p2, p37, p43, p211⟩ (by decide +kernel)
private theorem p1937853424223 : Nat.Prime 1937853424223 := pockCert 1937853424223 2 [(968926712111,1)] p968926712111 (by decide +kernel)
private theorem p1937869173707 : Nat.Prime 1937869173707 := pockCert 1937869173707 2 [(968934586853,1)] p968934586853 (by decide +kernel)
private theorem p1937981390633 : Nat.Prime 1937981390633 := pockCert 1937981390633 2 [(79,1), (60901,1)] ⟨p79, p60901⟩ (by decide +kernel)
private theorem p1937995171883 : Nat.Prime 1937995171883 := pockCert 1937995171883 2 [(6208379,1)] p6208379 (by decide +kernel)
private theorem p1938107392457 : Nat.Prime 1938107392457 := pockCert 1938107392457 2 [(1768346161,1)] p1768346161 (by decide +kernel)
private theorem p1938146768867 : Nat.Prime 1938146768867 := pockCert 1938146768867 2 [(12585368629,1)] p12585368629 (by decide +kernel)
private theorem p1938152675363 : Nat.Prime 1938152675363 := pockCert 1938152675363 2 [(44577779,1)] p44577779 (by decide +kernel)
private theorem p1938207803093 : Nat.Prime 1938207803093 := pockCert 1938207803093 2 [(71,1), (211,1), (557,1)] ⟨p71, p211, p557⟩ (by decide +kernel)
private theorem p1938365315213 : Nat.Prime 1938365315213 := pockCert 1938365315213 2 [(2,2), (263,1), (4937,1)] ⟨p2, p263, p4937⟩ (by decide +kernel)
private theorem p1938412570097 : Nat.Prime 1938412570097 := pockCert 1938412570097 2 [(1132250333,1)] p1132250333 (by decide +kernel)
private theorem p1938420445967 : Nat.Prime 1938420445967 := pockCert 1938420445967 2 [(245805281,1)] p245805281 (by decide +kernel)
private theorem p1938459825557 : Nat.Prime 1938459825557 := pockCert 1938459825557 2 [(207188951,1)] p207188951 (by decide +kernel)
private theorem p1938477546503 : Nat.Prime 1938477546503 := pockCert 1938477546503 2 [(138462681893,1)] p138462681893 (by decide +kernel)
private theorem p1938491329517 : Nat.Prime 1938491329517 := pockCert 1938491329517 2 [(29,1), (109,1), (613,1)] ⟨p29, p109, p613⟩ (by decide +kernel)
private theorem p1938530709827 : Nat.Prime 1938530709827 := pockCert 1938530709827 2 [(2491684717,1)] p2491684717 (by decide +kernel)
private theorem p1938562214363 : Nat.Prime 1938562214363 := pockCert 1938562214363 2 [(18288322777,1)] p18288322777 (by decide +kernel)
private theorem p1938648853157 : Nat.Prime 1938648853157 := pockCert 1938648853157 2 [(6911207,1)] p6911207 (by decide +kernel)
private theorem p1938650822243 : Nat.Prime 1938650822243 := pockCert 1938650822243 2 [(969325411121,1)] p969325411121 (by decide +kernel)
private theorem p1938656729507 : Nat.Prime 1938656729507 := pockCert 1938656729507 2 [(23,1), (77617,1)] ⟨p23, p77617⟩ (by decide +kernel)
private theorem p1938767000087 : Nat.Prime 1938767000087 := pockCert 1938767000087 2 [(1950469819,1)] p1950469819 (by decide +kernel)
private theorem p1938784722437 : Nat.Prime 1938784722437 := pockCert 1938784722437 2 [(21073746983,1)] p21073746983 (by decide +kernel)
private theorem p1938814259867 : Nat.Prime 1938814259867 := pockCert 1938814259867 2 [(11,2), (107,1), (277,1)] ⟨p11, p107, p277⟩ (by decide +kernel)
private theorem p1938822136553 : Nat.Prime 1938822136553 := pockCert 1938822136553 2 [(34621823867,1)] p34621823867 (by decide +kernel)
private theorem p1938837889973 : Nat.Prime 1938837889973 := pockCert 1938837889973 2 [(23,1), (687737,1)] ⟨p23, p687737⟩ (by decide +kernel)
private theorem p1938855612647 : Nat.Prime 1938855612647 := pockCert 1938855612647 2 [(5075538253,1)] p5075538253 (by decide +kernel)
private theorem p1938885150617 : Nat.Prime 1938885150617 := pockCert 1938885150617 2 [(37,1), (499,1), (1709,1)] ⟨p37, p499, p1709⟩ (by decide +kernel)
private theorem p1938902873507 : Nat.Prime 1938902873507 := pockCert 1938902873507 2 [(3450005113,1)] p3450005113 (by decide +kernel)
private theorem p1938963919637 : Nat.Prime 1938963919637 := pockCert 1938963919637 2 [(2,2), (79,1), (8423,1)] ⟨p2, p79, p8423⟩ (by decide +kernel)
private theorem p1938981642887 : Nat.Prime 1938981642887 := pockCert 1938981642887 2 [(3699203,1)] p3699203 (by decide +kernel)
private theorem p1939034813123 : Nat.Prime 1939034813123 := pockCert 1939034813123 2 [(10815799,1)] p10815799 (by decide +kernel)
private theorem p1939058444573 : Nat.Prime 1939058444573 := pockCert 1939058444573 2 [(12960581,1)] p12960581 (by decide +kernel)
private theorem p1939097830643 : Nat.Prime 1939097830643 := pockCert 1939097830643 2 [(2,1), (7,1), (157739,1)] ⟨p2, p7, p157739⟩ (by decide +kernel)
private theorem p1939123431803 : Nat.Prime 1939123431803 := pockCert 1939123431803 2 [(15683879,1)] p15683879 (by decide +kernel)
private theorem p1939129339787 : Nat.Prime 1939129339787 := pockCert 1939129339787 2 [(969564669893,1)] p969564669893 (by decide +kernel)
private theorem p1939215991253 : Nat.Prime 1939215991253 := pockCert 1939215991253 2 [(484803997813,1)] p484803997813 (by decide +kernel)
private theorem p1939247501357 : Nat.Prime 1939247501357 := pockCert 1939247501357 2 [(68757889,1)] p68757889 (by decide +kernel)
private theorem p1939271134103 : Nat.Prime 1939271134103 := pockCert 1939271134103 2 [(499,1), (98323,1)] ⟨p499, p98323⟩ (by decide +kernel)
private theorem p1939334155463 : Nat.Prime 1939334155463 := pockCert 1939334155463 2 [(88151552521,1)] p88151552521 (by decide +kernel)
private theorem p1939375513787 : Nat.Prime 1939375513787 := pockCert 1939375513787 2 [(969687756893,1)] p969687756893 (by decide +kernel)
private theorem p1939405055717 : Nat.Prime 1939405055717 := pockCert 1939405055717 2 [(16719009101,1)] p16719009101 (by decide +kernel)
private theorem p1939436567357 : Nat.Prime 1939436567357 := pockCert 1939436567357 2 [(484859141839,1)] p484859141839 (by decide +kernel)
private theorem p1939454292767 : Nat.Prime 1939454292767 := pockCert 1939454292767 2 [(53,1), (211,1), (701,1)] ⟨p53, p211, p701⟩ (by decide +kernel)
private theorem p1939517317103 : Nat.Prime 1939517317103 := pockCert 1939517317103 2 [(176415983,1)] p176415983 (by decide +kernel)
private theorem p1939525195217 : Nat.Prime 1939525195217 := pockCert 1939525195217 2 [(17317189243,1)] p17317189243 (by decide +kernel)
private theorem p1939641399257 : Nat.Prime 1939641399257 := pockCert 1939641399257 2 [(22041379537,1)] p22041379537 (by decide +kernel)
private theorem p1939665034403 : Nat.Prime 1939665034403 := pockCert 1939665034403 2 [(969832517201,1)] p969832517201 (by decide +kernel)
private theorem p1939753667483 : Nat.Prime 1939753667483 := pockCert 1939753667483 2 [(2795034103,1)] p2795034103 (by decide +kernel)
private theorem p1939759576427 : Nat.Prime 1939759576427 := pockCert 1939759576427 2 [(3744709607,1)] p3744709607 (by decide +kernel)
private theorem p1939761546077 : Nat.Prime 1939761546077 := pockCert 1939761546077 2 [(6830146289,1)] p6830146289 (by decide +kernel)
private theorem p1939806848303 : Nat.Prime 1939806848303 := pockCert 1939806848303 2 [(969903424151,1)] p969903424151 (by decide +kernel)
private theorem p1939832454143 : Nat.Prime 1939832454143 := pockCert 1939832454143 2 [(11,1), (37,1), (15173,1)] ⟨p11, p37, p15173⟩ (by decide +kernel)
private theorem p1939871848073 : Nat.Prime 1939871848073 := pockCert 1939871848073 2 [(198920411,1)] p198920411 (by decide +kernel)
private theorem p1939895484623 : Nat.Prime 1939895484623 := pockCert 1939895484623 2 [(18623831,1)] p18623831 (by decide +kernel)
private theorem p1939950637133 : Nat.Prime 1939950637133 := pockCert 1939950637133 2 [(2,2), (263,1), (1493,1)] ⟨p2, p263, p1493⟩ (by decide +kernel)
private theorem p1939995941567 : Nat.Prime 1939995941567 := pockCert 1939995941567 2 [(39554621,1)] p39554621 (by decide +kernel)
private theorem p1940045186117 : Nat.Prime 1940045186117 := pockCert 1940045186117 2 [(165702527,1)] p165702527 (by decide +kernel)
private theorem p1940068823723 : Nat.Prime 1940068823723 := pockCert 1940068823723 2 [(8586883,1)] p8586883 (by decide +kernel)
private theorem p1940210652383 : Nat.Prime 1940210652383 := pockCert 1940210652383 2 [(2681827,1)] p2681827 (by decide +kernel)
private theorem p1940240200673 : Nat.Prime 1940240200673 := pockCert 1940240200673 2 [(60632506271,1)] p60632506271 (by decide +kernel)
private theorem p1940263839467 : Nat.Prime 1940263839467 := pockCert 1940263839467 2 [(46238593,1)] p46238593 (by decide +kernel)
private theorem p1940305207703 : Nat.Prime 1940305207703 := pockCert 1940305207703 2 [(192452411,1)] p192452411 (by decide +kernel)
private theorem p1940311117487 : Nat.Prime 1940311117487 := pockCert 1940311117487 2 [(12912853,1)] p12912853 (by decide +kernel)
private theorem p1940320967147 : Nat.Prime 1940320967147 := pockCert 1940320967147 2 [(317772841,1)] p317772841 (by decide +kernel)
private theorem p1940328846893 : Nat.Prime 1940328846893 := pockCert 1940328846893 2 [(2,2), (1295809,1)] ⟨p2, p1295809⟩ (by decide +kernel)
private theorem p1940344606433 : Nat.Prime 1940344606433 := pockCert 1940344606433 3 [(2,5), (631,1), (659,1)] ⟨p2, p631, p659⟩ (by decide +kernel)
private theorem p1940423405093 : Nat.Prime 1940423405093 := pockCert 1940423405093 2 [(193500539,1)] p193500539 (by decide +kernel)
private theorem p1940447045003 : Nat.Prime 1940447045003 := pockCert 1940447045003 2 [(2,1), (758699,1)] ⟨p2, p758699⟩ (by decide +kernel)
private theorem p1940486445173 : Nat.Prime 1940486445173 := pockCert 1940486445173 2 [(487,1), (17837,1)] ⟨p487, p17837⟩ (by decide +kernel)
private theorem p1940492355233 : Nat.Prime 1940492355233 := pockCert 1940492355233 3 [(2,5), (72559,1)] ⟨p2, p72559⟩ (by decide +kernel)
private theorem p1940517965597 : Nat.Prime 1940517965597 := pockCert 1940517965597 2 [(69304213057,1)] p69304213057 (by decide +kernel)
private theorem p1940675571557 : Nat.Prime 1940675571557 := pockCert 1940675571557 2 [(6086599,1)] p6086599 (by decide +kernel)
private theorem p1940713003913 : Nat.Prime 1940713003913 := pockCert 1940713003913 2 [(242589125489,1)] p242589125489 (by decide +kernel)
private theorem p1940722854593 : Nat.Prime 1940722854593 := pockCert 1940722854593 2 [(30323794603,1)] p30323794603 (by decide +kernel)
private theorem p1940754376937 : Nat.Prime 1940754376937 := pockCert 1940754376937 2 [(1541681,1)] p1541681 (by decide +kernel)
private theorem p1940801660933 : Nat.Prime 1940801660933 := pockCert 1940801660933 2 [(7253381,1)] p7253381 (by decide +kernel)
private theorem p1940864707157 : Nat.Prime 1940864707157 := pockCert 1940864707157 2 [(71,1), (1077413,1)] ⟨p71, p1077413⟩ (by decide +kernel)
private theorem p1940872588007 : Nat.Prime 1940872588007 := pockCert 1940872588007 2 [(133871747,1)] p133871747 (by decide +kernel)
private theorem p1940935635383 : Nat.Prime 1940935635383 := pockCert 1940935635383 2 [(970467817691,1)] p970467817691 (by decide +kernel)
private theorem p1940988832403 : Nat.Prime 1940988832403 := pockCert 1940988832403 2 [(262508633,1)] p262508633 (by decide +kernel)
private theorem p1941038089553 : Nat.Prime 1941038089553 := pockCert 1941038089553 2 [(487,1), (37409,1)] ⟨p487, p37409⟩ (by decide +kernel)
private theorem p1941053851973 : Nat.Prime 1941053851973 := pockCert 1941053851973 2 [(6119569,1)] p6119569 (by decide +kernel)
private theorem p1941077495723 : Nat.Prime 1941077495723 := pockCert 1941077495723 2 [(5954225447,1)] p5954225447 (by decide +kernel)
private theorem p1941138576077 : Nat.Prime 1941138576077 := pockCert 1941138576077 2 [(69326377717,1)] p69326377717 (by decide +kernel)
private theorem p1941148427837 : Nat.Prime 1941148427837 := pockCert 1941148427837 2 [(25088513,1)] p25088513 (by decide +kernel)
private theorem p1941177983267 : Nat.Prime 1941177983267 := pockCert 1941177983267 2 [(163,1), (31231,1)] ⟨p163, p31231⟩ (by decide +kernel)
private theorem p1941256798847 : Nat.Prime 1941256798847 := pockCert 1941256798847 2 [(970628399423,1)] p970628399423 (by decide +kernel)
private theorem p1941304088963 : Nat.Prime 1941304088963 := pockCert 1941304088963 2 [(2801,1), (6637,1)] ⟨p2801, p6637⟩ (by decide +kernel)
private theorem p1941392759483 : Nat.Prime 1941392759483 := pockCert 1941392759483 2 [(967,1), (2689,1)] ⟨p967, p2689⟩ (by decide +kernel)
private theorem p1941414434807 : Nat.Prime 1941414434807 := pockCert 1941414434807 2 [(12606587239,1)] p12606587239 (by decide +kernel)
private theorem p1941463697357 : Nat.Prime 1941463697357 := pockCert 1941463697357 2 [(2473,1), (15901,1)] ⟨p2473, p15901⟩ (by decide +kernel)
private theorem p1941534636527 : Nat.Prime 1941534636527 := pockCert 1941534636527 2 [(1984061,1)] p1984061 (by decide +kernel)
private theorem p1941556312643 : Nat.Prime 1941556312643 := pockCert 1941556312643 2 [(42207745927,1)] p42207745927 (by decide +kernel)
private theorem p1941579959453 : Nat.Prime 1941579959453 := pockCert 1941579959453 2 [(809,1), (2801,1)] ⟨p809, p2801⟩ (by decide +kernel)
private theorem p1941777021803 : Nat.Prime 1941777021803 := pockCert 1941777021803 2 [(16747831,1)] p16747831 (by decide +kernel)
private theorem p1941816435473 : Nat.Prime 1941816435473 := pockCert 1941816435473 2 [(26263477,1)] p26263477 (by decide +kernel)
private theorem p1941840083867 : Nat.Prime 1941840083867 := pockCert 1941840083867 2 [(1977301,1)] p1977301 (by decide +kernel)
private theorem p1941895264013 : Nat.Prime 1941895264013 := pockCert 1941895264013 2 [(44133983273,1)] p44133983273 (by decide +kernel)
private theorem p1941928766627 : Nat.Prime 1941928766627 := pockCert 1941928766627 2 [(1025305579,1)] p1025305579 (by decide +kernel)
private theorem p1941983948033 : Nat.Prime 1941983948033 := pockCert 1941983948033 2 [(106843307,1)] p106843307 (by decide +kernel)
private theorem p1942037159417 : Nat.Prime 1942037159417 := pockCert 1942037159417 2 [(1303,1), (7477,1)] ⟨p1303, p7477⟩ (by decide +kernel)
private theorem p1942047013457 : Nat.Prime 1942047013457 := pockCert 1942047013457 3 [(2,4), (23,1), (54499,1)] ⟨p2, p23, p54499⟩ (by decide +kernel)
private theorem p1942155409547 : Nat.Prime 1942155409547 := pockCert 1942155409547 2 [(644378039,1)] p644378039 (by decide +kernel)
private theorem p1942226361353 : Nat.Prime 1942226361353 := pockCert 1942226361353 2 [(242778295169,1)] p242778295169 (by decide +kernel)
private theorem p1942244099507 : Nat.Prime 1942244099507 := pockCert 1942244099507 2 [(2097455831,1)] p2097455831 (by decide +kernel)
private theorem p1942315052933 : Nat.Prime 1942315052933 := pockCert 1942315052933 2 [(485578763233,1)] p485578763233 (by decide +kernel)
private theorem p1942384036673 : Nat.Prime 1942384036673 := pockCert 1942384036673 3 [(2,6), (113093,1)] ⟨p2, p113093⟩ (by decide +kernel)
private theorem p1942439224547 : Nat.Prime 1942439224547 := pockCert 1942439224547 2 [(43,1), (788993,1)] ⟨p43, p788993⟩ (by decide +kernel)
private theorem p1942456963673 : Nat.Prime 1942456963673 := pockCert 1942456963673 2 [(6562354607,1)] p6562354607 (by decide +kernel)
private theorem p1942472731853 : Nat.Prime 1942472731853 := pockCert 1942472731853 2 [(400344751,1)] p400344751 (by decide +kernel)
private theorem p1942581139823 : Nat.Prime 1942581139823 := pockCert 1942581139823 2 [(971290569911,1)] p971290569911 (by decide +kernel)
private theorem p1942699406513 : Nat.Prime 1942699406513 := pockCert 1942699406513 3 [(2,4), (71,1), (79,1), (211,1)] ⟨p2, p71, p79, p211⟩ (by decide +kernel)
private theorem p1942788108893 : Nat.Prime 1942788108893 := pockCert 1942788108893 2 [(1129,1), (2521,1)] ⟨p1129, p2521⟩ (by decide +kernel)
private theorem p1942864985927 : Nat.Prime 1942864985927 := pockCert 1942864985927 2 [(4102697,1)] p4102697 (by decide +kernel)
private theorem p1942882726997 : Nat.Prime 1942882726997 := pockCert 1942882726997 2 [(2465587217,1)] p2465587217 (by decide +kernel)
private theorem p1942959605903 : Nat.Prime 1942959605903 := pockCert 1942959605903 2 [(43,1), (179,1), (2591,1)] ⟨p43, p179, p2591⟩ (by decide +kernel)
private theorem p1942969462283 : Nat.Prime 1942969462283 := pockCert 1942969462283 2 [(971484731141,1)] p971484731141 (by decide +kernel)
private theorem p1942983261257 : Nat.Prime 1942983261257 := pockCert 1942983261257 2 [(67,1), (30137,1)] ⟨p67, p30137⟩ (by decide +kernel)
private theorem p1943101540187 : Nat.Prime 1943101540187 := pockCert 1943101540187 2 [(971550770093,1)] p971550770093 (by decide +kernel)
private theorem p1943314451333 : Nat.Prime 1943314451333 := pockCert 1943314451333 2 [(29913713,1)] p29913713 (by decide +kernel)
private theorem p1943403167753 : Nat.Prime 1943403167753 := pockCert 1943403167753 2 [(242925395969,1)] p242925395969 (by decide +kernel)
private theorem p1943418939773 : Nat.Prime 1943418939773 := pockCert 1943418939773 2 [(317,1), (114199,1)] ⟨p317, p114199⟩ (by decide +kernel)
private theorem p1943424854297 : Nat.Prime 1943424854297 := pockCert 1943424854297 2 [(50431411,1)] p50431411 (by decide +kernel)
private theorem p1943513573237 : Nat.Prime 1943513573237 := pockCert 1943513573237 2 [(485878393309,1)] p485878393309 (by decide +kernel)
private theorem p1943527374143 : Nat.Prime 1943527374143 := pockCert 1943527374143 5 [(2,1), (53,1), (20129,1)] ⟨p2, p53, p20129⟩ (by decide +kernel)
private theorem p1943560890833 : Nat.Prime 1943560890833 := pockCert 1943560890833 2 [(11042959607,1)] p11042959607 (by decide +kernel)
private theorem p1943616095423 : Nat.Prime 1943616095423 := pockCert 1943616095423 2 [(87970313,1)] p87970313 (by decide +kernel)
private theorem p1943622010247 : Nat.Prime 1943622010247 := pockCert 1943622010247 2 [(26328493,1)] p26328493 (by decide +kernel)
private theorem p1943639754773 : Nat.Prime 1943639754773 := pockCert 1943639754773 2 [(5196731,1)] p5196731 (by decide +kernel)
private theorem p1943663414267 : Nat.Prime 1943663414267 := pockCert 1943663414267 2 [(7,1), (29,1), (71,1), (107,1)] ⟨p7, p29, p71, p107⟩ (by decide +kernel)
private theorem p1943685102263 : Nat.Prime 1943685102263 := pockCert 1943685102263 2 [(1019771827,1)] p1019771827 (by decide +kernel)
private theorem p1943781713897 : Nat.Prime 1943781713897 := pockCert 1943781713897 3 [(2,3), (11,1), (98939,1)] ⟨p2, p11, p98939⟩ (by decide +kernel)
private theorem p1943827063043 : Nat.Prime 1943827063043 := pockCert 1943827063043 2 [(1103,1), (4327,1)] ⟨p1103, p4327⟩ (by decide +kernel)
private theorem p1943858610587 : Nat.Prime 1943858610587 := pockCert 1943858610587 2 [(971929305293,1)] p971929305293 (by decide +kernel)
private theorem p1943971000793 : Nat.Prime 1943971000793 := pockCert 1943971000793 2 [(242996375099,1)] p242996375099 (by decide +kernel)
private theorem p1943976916157 : Nat.Prime 1943976916157 := pockCert 1943976916157 2 [(35430067,1)] p35430067 (by decide +kernel)
private theorem p1943986775117 : Nat.Prime 1943986775117 := pockCert 1943986775117 2 [(485996693779,1)] p485996693779 (by decide +kernel)
private theorem p1944040013933 : Nat.Prime 1944040013933 := pockCert 1944040013933 2 [(67,1), (571,1), (1381,1)] ⟨p67, p571, p1381⟩ (by decide +kernel)
private theorem p1944047901227 : Nat.Prime 1944047901227 := pockCert 1944047901227 2 [(4934131729,1)] p4934131729 (by decide +kernel)
private theorem p1944089309783 : Nat.Prime 1944089309783 := pockCert 1944089309783 2 [(972044654891,1)] p972044654891 (by decide +kernel)
private theorem p1944105084587 : Nat.Prime 1944105084587 := pockCert 1944105084587 2 [(7,1), (107,1), (2741,1)] ⟨p7, p107, p2741⟩ (by decide +kernel)
private theorem p1944252976487 : Nat.Prime 1944252976487 := pockCert 1944252976487 2 [(972126488243,1)] p972126488243 (by decide +kernel)
private theorem p1944254948417 : Nat.Prime 1944254948417 := pockCert 1944254948417 2 [(2761725779,1)] p2761725779 (by decide +kernel)
private theorem p1944300303083 : Nat.Prime 1944300303083 := pockCert 1944300303083 2 [(2,1), (641,1), (1423,1)] ⟨p2, p641, p1423⟩ (by decide +kernel)
private theorem p1944325938563 : Nat.Prime 1944325938563 := pockCert 1944325938563 2 [(285175409,1)] p285175409 (by decide +kernel)
private theorem p1944355518173 : Nat.Prime 1944355518173 := pockCert 1944355518173 2 [(477025397,1)] p477025397 (by decide +kernel)
private theorem p1944379182023 : Nat.Prime 1944379182023 := pockCert 1944379182023 2 [(71,1), (184711,1)] ⟨p71, p184711⟩ (by decide +kernel)
private theorem p1944389042003 : Nat.Prime 1944389042003 := pockCert 1944389042003 2 [(18856693,1)] p18856693 (by decide +kernel)
private theorem p1944467922743 : Nat.Prime 1944467922743 := pockCert 1944467922743 2 [(53,1), (145441,1)] ⟨p53, p145441⟩ (by decide +kernel)
private theorem p1944513279893 : Nat.Prime 1944513279893 := pockCert 1944513279893 2 [(2034009707,1)] p2034009707 (by decide +kernel)
private theorem p1944531028487 : Nat.Prime 1944531028487 := pockCert 1944531028487 2 [(1586077511,1)] p1586077511 (by decide +kernel)
private theorem p1944560609657 : Nat.Prime 1944560609657 := pockCert 1944560609657 2 [(34724296601,1)] p34724296601 (by decide +kernel)
private theorem p1944568498007 : Nat.Prime 1944568498007 := pockCert 1944568498007 2 [(183692471,1)] p183692471 (by decide +kernel)
private theorem p1944586246853 : Nat.Prime 1944586246853 := pockCert 1944586246853 2 [(154283263,1)] p154283263 (by decide +kernel)
private theorem p1944631605383 : Nat.Prime 1944631605383 := pockCert 1944631605383 2 [(13198439,1)] p13198439 (by decide +kernel)
private theorem p1944720351863 : Nat.Prime 1944720351863 := pockCert 1944720351863 2 [(307611571,1)] p307611571 (by decide +kernel)
private theorem p1944744017933 : Nat.Prime 1944744017933 := pockCert 1944744017933 2 [(486186004483,1)] p486186004483 (by decide +kernel)
private theorem p1944767684147 : Nat.Prime 1944767684147 := pockCert 1944767684147 2 [(23,1), (89303,1)] ⟨p23, p89303⟩ (by decide +kernel)
private theorem p1944876156137 : Nat.Prime 1944876156137 := pockCert 1944876156137 2 [(243109519517,1)] p243109519517 (by decide +kernel)
private theorem p1944886017377 : Nat.Prime 1944886017377 := pockCert 1944886017377 2 [(53,1), (171131,1)] ⟨p53, p171131⟩ (by decide +kernel)
private theorem p1944923490317 : Nat.Prime 1944923490317 := pockCert 1944923490317 2 [(71,1), (373,1), (673,1)] ⟨p71, p373, p673⟩ (by decide +kernel)
private theorem p1944933351677 : Nat.Prime 1944933351677 := pockCert 1944933351677 2 [(8040503,1)] p8040503 (by decide +kernel)
private theorem p1944947157623 : Nat.Prime 1944947157623 := pockCert 1944947157623 2 [(138924796973,1)] p138924796973 (by decide +kernel)
private theorem p1945004354207 : Nat.Prime 1945004354207 := pockCert 1945004354207 2 [(972502177103,1)] p972502177103 (by decide +kernel)
private theorem p1945089164483 : Nat.Prime 1945089164483 := pockCert 1945089164483 2 [(7373851,1)] p7373851 (by decide +kernel)
private theorem p1945128611753 : Nat.Prime 1945128611753 := pockCert 1945128611753 2 [(62232167,1)] p62232167 (by decide +kernel)
private theorem p1945199617847 : Nat.Prime 1945199617847 := pockCert 1945199617847 2 [(346244147,1)] p346244147 (by decide +kernel)
private theorem p1945217369573 : Nat.Prime 1945217369573 := pockCert 1945217369573 2 [(2767,1), (4643,1)] ⟨p2767, p4643⟩ (by decide +kernel)
private theorem p1945223286833 : Nat.Prime 1945223286833 := pockCert 1945223286833 3 [(2,4), (95873,1)] ⟨p2, p95873⟩ (by decide +kernel)
private theorem p1945335716483 : Nat.Prime 1945335716483 := pockCert 1945335716483 2 [(26288320493,1)] p26288320493 (by decide +kernel)
private theorem p1945359386297 : Nat.Prime 1945359386297 := pockCert 1945359386297 2 [(3424928497,1)] p3424928497 (by decide +kernel)
private theorem p1945390946273 : Nat.Prime 1945390946273 := pockCert 1945390946273 3 [(2,5), (452531,1)] ⟨p2, p452531⟩ (by decide +kernel)
private theorem p1945436314187 : Nat.Prime 1945436314187 := pockCert 1945436314187 2 [(29,1), (339161,1)] ⟨p29, p339161⟩ (by decide +kernel)
private theorem p1945485627737 : Nat.Prime 1945485627737 := pockCert 1945485627737 2 [(34740814781,1)] p34740814781 (by decide +kernel)
private theorem p1945603982807 : Nat.Prime 1945603982807 := pockCert 1945603982807 2 [(80178191,1)] p80178191 (by decide +kernel)
private theorem p1945696696793 : Nat.Prime 1945696696793 := pockCert 1945696696793 2 [(243212087099,1)] p243212087099 (by decide +kernel)
private theorem p1945746013643 : Nat.Prime 1945746013643 := pockCert 1945746013643 2 [(1897589,1)] p1897589 (by decide +kernel)
private theorem p1945880158637 : Nat.Prime 1945880158637 := pockCert 1945880158637 2 [(1471,1), (3347,1)] ⟨p1471, p3347⟩ (by decide +kernel)
private theorem p1945888049663 : Nat.Prime 1945888049663 := pockCert 1945888049663 2 [(1478353,1)] p1478353 (by decide +kernel)
private theorem p1945903831763 : Nat.Prime 1945903831763 := pockCert 1945903831763 5 [(2,1), (11,1), (71,1), (919,1)] ⟨p2, p11, p71, p919⟩ (by decide +kernel)
private theorem p1945909750067 : Nat.Prime 1945909750067 := pockCert 1945909750067 2 [(121908893,1)] p121908893 (by decide +kernel)
private theorem p1945933423373 : Nat.Prime 1945933423373 := pockCert 1945933423373 2 [(44676587,1)] p44676587 (by decide +kernel)
private theorem p1945982743223 : Nat.Prime 1945982743223 := pockCert 1945982743223 2 [(138998767373,1)] p138998767373 (by decide +kernel)
private theorem p1945988661647 : Nat.Prime 1945988661647 := pockCert 1945988661647 2 [(758374381,1)] p758374381 (by decide +kernel)
private theorem p1946036009363 : Nat.Prime 1946036009363 := pockCert 1946036009363 2 [(1763407,1)] p1763407 (by decide +kernel)
private theorem p1946107032017 : Nat.Prime 1946107032017 := pockCert 1946107032017 2 [(2933641,1)] p2933641 (by decide +kernel)
private theorem p1946154381173 : Nat.Prime 1946154381173 := pockCert 1946154381173 2 [(7261770079,1)] p7261770079 (by decide +kernel)
private theorem p1946178055967 : Nat.Prime 1946178055967 := pockCert 1946178055967 2 [(37,1), (115343,1)] ⟨p37, p115343⟩ (by decide +kernel)
private theorem p1946296432097 : Nat.Prime 1946296432097 := pockCert 1946296432097 2 [(315138671,1)] p315138671 (by decide +kernel)
private theorem p1946337864593 : Nat.Prime 1946337864593 := pockCert 1946337864593 2 [(11058737867,1)] p11058737867 (by decide +kernel)
private theorem p1946391135593 : Nat.Prime 1946391135593 := pockCert 1946391135593 3 [(2,3), (233,1), (3593,1)] ⟨p2, p233, p3593⟩ (by decide +kernel)
private theorem p1946401000673 : Nat.Prime 1946401000673 := pockCert 1946401000673 3 [(2,5), (229583,1)] ⟨p2, p229583⟩ (by decide +kernel)
private theorem p1946406919733 : Nat.Prime 1946406919733 := pockCert 1946406919733 2 [(413425429,1)] p413425429 (by decide +kernel)
private theorem p1946424676967 : Nat.Prime 1946424676967 := pockCert 1946424676967 2 [(293933053,1)] p293933053 (by decide +kernel)
private theorem p1946462164727 : Nat.Prime 1946462164727 := pockCert 1946462164727 2 [(617,1), (65027,1)] ⟨p617, p65027⟩ (by decide +kernel)
private theorem p1946472029987 : Nat.Prime 1946472029987 := pockCert 1946472029987 2 [(88476001363,1)] p88476001363 (by decide +kernel)
private theorem p1946495706713 : Nat.Prime 1946495706713 := pockCert 1946495706713 2 [(5698039,1)] p5698039 (by decide +kernel)
private theorem p1946580549497 : Nat.Prime 1946580549497 := pockCert 1946580549497 2 [(762766673,1)] p762766673 (by decide +kernel)
private theorem p1946620011887 : Nat.Prime 1946620011887 := pockCert 1946620011887 2 [(1246235603,1)] p1246235603 (by decide +kernel)
private theorem p1946637770093 : Nat.Prime 1946637770093 := pockCert 1946637770093 2 [(2340823,1)] p2340823 (by decide +kernel)
private theorem p1946708803727 : Nat.Prime 1946708803727 := pockCert 1946708803727 2 [(973354401863,1)] p973354401863 (by decide +kernel)
private theorem p1946738401457 : Nat.Prime 1946738401457 := pockCert 1946738401457 2 [(121671150091,1)] p121671150091 (by decide +kernel)
private theorem p1946785758293 : Nat.Prime 1946785758293 := pockCert 1946785758293 2 [(486696439573,1)] p486696439573 (by decide +kernel)
private theorem p1946787731507 : Nat.Prime 1946787731507 := pockCert 1946787731507 2 [(1409,1), (48661,1)] ⟨p1409, p48661⟩ (by decide +kernel)
private theorem p1946858767877 : Nat.Prime 1946858767877 := pockCert 1946858767877 2 [(44246790179,1)] p44246790179 (by decide +kernel)
private theorem p1946880473693 : Nat.Prime 1946880473693 := pockCert 1946880473693 2 [(6321040499,1)] p6321040499 (by decide +kernel)
private theorem p1946898233087 : Nat.Prime 1946898233087 := pockCert 1946898233087 2 [(973449116543,1)] p973449116543 (by decide +kernel)
private theorem p1946935725407 : Nat.Prime 1946935725407 := pockCert 1946935725407 2 [(13445503,1)] p13445503 (by decide +kernel)
private theorem p1947101485253 : Nat.Prime 1947101485253 := pockCert 1947101485253 2 [(574705279,1)] p574705279 (by decide +kernel)
private theorem p1947190288073 : Nat.Prime 1947190288073 := pockCert 1947190288073 2 [(243398786009,1)] p243398786009 (by decide +kernel)
private theorem p1947196208333 : Nat.Prime 1947196208333 := pockCert 1947196208333 2 [(2719547777,1)] p2719547777 (by decide +kernel)
private theorem p1947213969167 : Nat.Prime 1947213969167 := pockCert 1947213969167 2 [(7666196729,1)] p7666196729 (by decide +kernel)
private theorem p1947229756643 : Nat.Prime 1947229756643 := pockCert 1947229756643 2 [(508946617,1)] p508946617 (by decide +kernel)
private theorem p1947235676963 : Nat.Prime 1947235676963 := pockCert 1947235676963 2 [(973617838481,1)] p973617838481 (by decide +kernel)
private theorem p1947283039847 : Nat.Prime 1947283039847 := pockCert 1947283039847 2 [(973641519923,1)] p973641519923 (by decide +kernel)
private theorem p1947371846807 : Nat.Prime 1947371846807 := pockCert 1947371846807 2 [(2731,1), (20231,1)] ⟨p2731, p20231⟩ (by decide +kernel)
private theorem p1947377767343 : Nat.Prime 1947377767343 := pockCert 1947377767343 2 [(139098411953,1)] p139098411953 (by decide +kernel)
private theorem p1947403423103 : Nat.Prime 1947403423103 := pockCert 1947403423103 2 [(973701711551,1)] p973701711551 (by decide +kernel)
private theorem p1947409343687 : Nat.Prime 1947409343687 := pockCert 1947409343687 2 [(49890079,1)] p49890079 (by decide +kernel)
private theorem p1947442893833 : Nat.Prime 1947442893833 := pockCert 1947442893833 2 [(106814551,1)] p106814551 (by decide +kernel)
private theorem p1947456708683 : Nat.Prime 1947456708683 := pockCert 1947456708683 2 [(67390709,1)] p67390709 (by decide +kernel)
private theorem p1947496179953 : Nat.Prime 1947496179953 := pockCert 1947496179953 2 [(4197190043,1)] p4197190043 (by decide +kernel)
private theorem p1947498153527 : Nat.Prime 1947498153527 := pockCert 1947498153527 2 [(42336916381,1)] p42336916381 (by decide +kernel)
private theorem p1947545519603 : Nat.Prime 1947545519603 := pockCert 1947545519603 2 [(4943008933,1)] p4943008933 (by decide +kernel)
private theorem p1947584991773 : Nat.Prime 1947584991773 := pockCert 1947584991773 2 [(71,1), (129193,1)] ⟨p71, p129193⟩ (by decide +kernel)
private theorem p1947638279837 : Nat.Prime 1947638279837 := pockCert 1947638279837 2 [(29,1), (37,1), (2389,1)] ⟨p29, p37, p2389⟩ (by decide +kernel)
private theorem p1947709331723 : Nat.Prime 1947709331723 := pockCert 1947709331723 2 [(43,1), (53,1), (757,1)] ⟨p43, p53, p757⟩ (by decide +kernel)
private theorem p1947827754413 : Nat.Prime 1947827754413 := pockCert 1947827754413 2 [(67,1), (163,1), (739,1)] ⟨p67, p163, p739⟩ (by decide +kernel)
private theorem p1947922495157 : Nat.Prime 1947922495157 := pockCert 1947922495157 2 [(44270965799,1)] p44270965799 (by decide +kernel)
private theorem p1947946180703 : Nat.Prime 1947946180703 := pockCert 1947946180703 2 [(8935532939,1)] p8935532939 (by decide +kernel)
private theorem p1947995526053 : Nat.Prime 1947995526053 := pockCert 1947995526053 2 [(40845331,1)] p40845331 (by decide +kernel)
private theorem p1948088297003 : Nat.Prime 1948088297003 := pockCert 1948088297003 2 [(42349745587,1)] p42349745587 (by decide +kernel)
private theorem p1948161331007 : Nat.Prime 1948161331007 := pockCert 1948161331007 2 [(71,1), (109,1), (359,1)] ⟨p71, p109, p359⟩ (by decide +kernel)
private theorem p1948206731213 : Nat.Prime 1948206731213 := pockCert 1948206731213 2 [(4801519,1)] p4801519 (by decide +kernel)
private theorem p1948279767437 : Nat.Prime 1948279767437 := pockCert 1948279767437 2 [(401,1), (3697,1)] ⟨p401, p3697⟩ (by decide +kernel)
private theorem p1948380441233 : Nat.Prime 1948380441233 := pockCert 1948380441233 3 [(2,4), (337,1), (431,1)] ⟨p2, p337, p431⟩ (by decide +kernel)
private theorem p1948413999743 : Nat.Prime 1948413999743 := pockCert 1948413999743 2 [(8578711,1)] p8578711 (by decide +kernel)
private theorem p1948419921863 : Nat.Prime 1948419921863 := pockCert 1948419921863 2 [(55280597,1)] p55280597 (by decide +kernel)
private theorem p1948498884323 : Nat.Prime 1948498884323 := pockCert 1948498884323 2 [(974249442161,1)] p974249442161 (by decide +kernel)
private theorem p1948508754743 : Nat.Prime 1948508754743 := pockCert 1948508754743 2 [(88568579761,1)] p88568579761 (by decide +kernel)
private theorem p1948546262567 : Nat.Prime 1948546262567 := pockCert 1948546262567 5 [(2,1), (43,1), (53,1), (571,1)] ⟨p2, p43, p53, p571⟩ (by decide +kernel)
private theorem p1948680504053 : Nat.Prime 1948680504053 := pockCert 1948680504053 2 [(487170126013,1)] p487170126013 (by decide +kernel)
private theorem p1948848312413 : Nat.Prime 1948848312413 := pockCert 1948848312413 2 [(2,2), (331,1), (3613,1)] ⟨p2, p331, p3613⟩ (by decide +kernel)
private theorem p1948887797783 : Nat.Prime 1948887797783 := pockCert 1948887797783 2 [(974443898891,1)] p974443898891 (by decide +kernel)
private theorem p1949037845837 : Nat.Prime 1949037845837 := pockCert 1949037845837 2 [(1856941,1)] p1856941 (by decide +kernel)
private theorem p1949124718403 : Nat.Prime 1949124718403 := pockCert 1949124718403 2 [(42372276487,1)] p42372276487 (by decide +kernel)
private theorem p1949148411257 : Nat.Prime 1949148411257 := pockCert 1949148411257 2 [(7031357,1)] p7031357 (by decide +kernel)
private theorem p1949351780843 : Nat.Prime 1949351780843 := pockCert 1949351780843 2 [(23,1), (37,1), (79,1), (149,1)] ⟨p23, p37, p79, p149⟩ (by decide +kernel)
private theorem p1949385347717 : Nat.Prime 1949385347717 := pockCert 1949385347717 2 [(16805046101,1)] p16805046101 (by decide +kernel)
private theorem p1949393245847 : Nat.Prime 1949393245847 := pockCert 1949393245847 2 [(1639493,1)] p1639493 (by decide +kernel)
private theorem p1949416940333 : Nat.Prime 1949416940333 := pockCert 1949416940333 2 [(2,2), (1108321,1)] ⟨p2, p1108321⟩ (by decide +kernel)
private theorem p1949486050073 : Nat.Prime 1949486050073 := pockCert 1949486050073 3 [(2,3), (11,1), (33713,1)] ⟨p2, p11, p33713⟩ (by decide +kernel)
private theorem p1949511719717 : Nat.Prime 1949511719717 := pockCert 1949511719717 2 [(8421799,1)] p8421799 (by decide +kernel)
private theorem p1949551211807 : Nat.Prime 1949551211807 := pockCert 1949551211807 3 [(11,2), (109,1), (463,1)] ⟨p11, p109, p463⟩ (by decide +kernel)
private theorem p1949574907253 : Nat.Prime 1949574907253 := pockCert 1949574907253 2 [(650725937,1)] p650725937 (by decide +kernel)
private theorem p1949598602843 : Nat.Prime 1949598602843 := pockCert 1949598602843 2 [(13224611,1)] p13224611 (by decide +kernel)
private theorem p1949630197187 : Nat.Prime 1949630197187 := pockCert 1949630197187 2 [(3597409,1)] p3597409 (by decide +kernel)
private theorem p1949699310707 : Nat.Prime 1949699310707 := pockCert 1949699310707 2 [(7,1), (29,1), (22303,1)] ⟨p7, p29, p22303⟩ (by decide +kernel)
private theorem p1949788172747 : Nat.Prime 1949788172747 := pockCert 1949788172747 2 [(137,2), (421,1)] ⟨p137, p421⟩ (by decide +kernel)
private theorem p1949801995913 : Nat.Prime 1949801995913 := pockCert 1949801995913 2 [(4598589613,1)] p4598589613 (by decide +kernel)
private theorem p1949811869633 : Nat.Prime 1949811869633 := pockCert 1949811869633 2 [(41337599,1)] p41337599 (by decide +kernel)
private theorem p1949859263837 : Nat.Prime 1949859263837 := pockCert 1949859263837 2 [(11820481,1)] p11820481 (by decide +kernel)
private theorem p1949920482203 : Nat.Prime 1949920482203 := pockCert 1949920482203 3 [(7,1), (11,1), (119039,1)] ⟨p7, p11, p119039⟩ (by decide +kernel)
private theorem p1950007374437 : Nat.Prime 1950007374437 := pockCert 1950007374437 2 [(2092561,1)] p2092561 (by decide +kernel)
private theorem p1950009349283 : Nat.Prime 1950009349283 := pockCert 1950009349283 2 [(3706777,1)] p3706777 (by decide +kernel)
private theorem p1950033047513 : Nat.Prime 1950033047513 := pockCert 1950033047513 2 [(8526151,1)] p8526151 (by decide +kernel)
private theorem p1950048846413 : Nat.Prime 1950048846413 := pockCert 1950048846413 2 [(13176005719,1)] p13176005719 (by decide +kernel)
private theorem p1950054771017 : Nat.Prime 1950054771017 := pockCert 1950054771017 2 [(2458639,1)] p2458639 (by decide +kernel)
private theorem p1950078469523 : Nat.Prime 1950078469523 := pockCert 1950078469523 2 [(23,1), (683,1), (967,1)] ⟨p23, p683, p967⟩ (by decide +kernel)
private theorem p1950104143067 : Nat.Prime 1950104143067 := pockCert 1950104143067 2 [(4846111,1)] p4846111 (by decide +kernel)
private theorem p1950133766597 : Nat.Prime 1950133766597 := pockCert 1950133766597 2 [(552133003,1)] p552133003 (by decide +kernel)
private theorem p1950143641157 : Nat.Prime 1950143641157 := pockCert 1950143641157 2 [(487535910289,1)] p487535910289 (by decide +kernel)
private theorem p1950191039393 : Nat.Prime 1950191039393 := pockCert 1950191039393 3 [(2,5), (233,1), (1733,1)] ⟨p2, p233, p1733⟩ (by decide +kernel)
private theorem p1950214738727 : Nat.Prime 1950214738727 := pockCert 1950214738727 2 [(1461930089,1)] p1461930089 (by decide +kernel)
private theorem p1950262137827 : Nat.Prime 1950262137827 := pockCert 1950262137827 2 [(975131068913,1)] p975131068913 (by decide +kernel)
private theorem p1950293737547 : Nat.Prime 1950293737547 := pockCert 1950293737547 2 [(48153023,1)] p48153023 (by decide +kernel)
private theorem p1950339162593 : Nat.Prime 1950339162593 := pockCert 1950339162593 2 [(60948098831,1)] p60948098831 (by decide +kernel)
private theorem p1950362862827 : Nat.Prime 1950362862827 := pockCert 1950362862827 2 [(7,1), (663961,1)] ⟨p7, p663961⟩ (by decide +kernel)
private theorem p1950380638097 : Nat.Prime 1950380638097 := pockCert 1950380638097 3 [(2,4), (188911,1)] ⟨p2, p188911⟩ (by decide +kernel)
private theorem p1950404338583 : Nat.Prime 1950404338583 := pockCert 1950404338583 2 [(85312061,1)] p85312061 (by decide +kernel)
private theorem p1950451739987 : Nat.Prime 1950451739987 := pockCert 1950451739987 2 [(1689601,1)] p1689601 (by decide +kernel)
private theorem p1950512967653 : Nat.Prime 1950512967653 := pockCert 1950512967653 2 [(214908877,1)] p214908877 (by decide +kernel)
private theorem p1950522843173 : Nat.Prime 1950522843173 := pockCert 1950522843173 2 [(487630710793,1)] p487630710793 (by decide +kernel)
private theorem p1950536668943 : Nat.Prime 1950536668943 := pockCert 1950536668943 2 [(975268334471,1)] p975268334471 (by decide +kernel)
private theorem p1950607773677 : Nat.Prime 1950607773677 := pockCert 1950607773677 2 [(3229483069,1)] p3229483069 (by decide +kernel)
private theorem p1950631475543 : Nat.Prime 1950631475543 := pockCert 1950631475543 2 [(2624561,1)] p2624561 (by decide +kernel)
private theorem p1950649252037 : Nat.Prime 1950649252037 := pockCert 1950649252037 2 [(6172940671,1)] p6172940671 (by decide +kernel)
private theorem p1950696656417 : Nat.Prime 1950696656417 := pockCert 1950696656417 2 [(60959270513,1)] p60959270513 (by decide +kernel)
private theorem p1950767764067 : Nat.Prime 1950767764067 := pockCert 1950767764067 2 [(23,1), (426421,1)] ⟨p23, p426421⟩ (by decide +kernel)
private theorem p1950854675177 : Nat.Prime 1950854675177 := pockCert 1950854675177 2 [(7814171,1)] p7814171 (by decide +kernel)
private theorem p1950868502123 : Nat.Prime 1950868502123 := pockCert 1950868502123 2 [(14997221,1)] p14997221 (by decide +kernel)
private theorem p1950902082053 : Nat.Prime 1950902082053 := pockCert 1950902082053 2 [(218417161,1)] p218417161 (by decide +kernel)
private theorem p1950963316787 : Nat.Prime 1950963316787 := pockCert 1950963316787 2 [(88680150763,1)] p88680150763 (by decide +kernel)
private theorem p1950973193447 : Nat.Prime 1950973193447 := pockCert 1950973193447 2 [(2412439,1)] p2412439 (by decide +kernel)
private theorem p1951002823577 : Nat.Prime 1951002823577 := pockCert 1951002823577 2 [(67,2), (4951,1)] ⟨p67, p4951⟩ (by decide +kernel)
private theorem p1951052207627 : Nat.Prime 1951052207627 := pockCert 1951052207627 2 [(44360243,1)] p44360243 (by decide +kernel)
private theorem p1951073936807 : Nat.Prime 1951073936807 := pockCert 1951073936807 2 [(314385101,1)] p314385101 (by decide +kernel)
private theorem p1951123321757 : Nat.Prime 1951123321757 := pockCert 1951123321757 2 [(23,1), (68699,1)] ⟨p23, p68699⟩ (by decide +kernel)
private theorem p1951342598483 : Nat.Prime 1951342598483 := pockCert 1951342598483 2 [(975671299241,1)] p975671299241 (by decide +kernel)
private theorem p1951358402687 : Nat.Prime 1951358402687 := pockCert 1951358402687 2 [(7,1), (11,1), (23,1), (2423,1)] ⟨p7, p11, p23, p2423⟩ (by decide +kernel)
private theorem p1951429522397 : Nat.Prime 1951429522397 := pockCert 1951429522397 2 [(6175409881,1)] p6175409881 (by decide +kernel)
private theorem p1951431497963 : Nat.Prime 1951431497963 := pockCert 1951431497963 2 [(975715748981,1)] p975715748981 (by decide +kernel)
private theorem p1951471009493 : Nat.Prime 1951471009493 := pockCert 1951471009493 2 [(2069,1), (3823,1)] ⟨p2069, p3823⟩ (by decide +kernel)
private theorem p1951508545817 : Nat.Prime 1951508545817 := pockCert 1951508545817 2 [(243938568227,1)] p243938568227 (by decide +kernel)
private theorem p1951518423857 : Nat.Prime 1951518423857 := pockCert 1951518423857 2 [(2836509337,1)] p2836509337 (by decide +kernel)
private theorem p1951548058127 : Nat.Prime 1951548058127 := pockCert 1951548058127 2 [(10378477,1)] p10378477 (by decide +kernel)
private theorem p1951573741343 : Nat.Prime 1951573741343 := pockCert 1951573741343 2 [(2508449539,1)] p2508449539 (by decide +kernel)
private theorem p1951613254313 : Nat.Prime 1951613254313 := pockCert 1951613254313 3 [(2,3), (702199,1)] ⟨p2, p702199⟩ (by decide +kernel)
private theorem p1951627083947 : Nat.Prime 1951627083947 := pockCert 1951627083947 2 [(9570271,1)] p9570271 (by decide +kernel)
private theorem p1951642889303 : Nat.Prime 1951642889303 := pockCert 1951642889303 2 [(57424907,1)] p57424907 (by decide +kernel)
private theorem p1951674500207 : Nat.Prime 1951674500207 := pockCert 1951674500207 2 [(521559193,1)] p521559193 (by decide +kernel)
private theorem p1951737722783 : Nat.Prime 1951737722783 := pockCert 1951737722783 2 [(197664343,1)] p197664343 (by decide +kernel)
private theorem p1951755504317 : Nat.Prime 1951755504317 := pockCert 1951755504317 2 [(487938876079,1)] p487938876079 (by decide +kernel)
private theorem p1951793043377 : Nat.Prime 1951793043377 := pockCert 1951793043377 2 [(11089733201,1)] p11089733201 (by decide +kernel)
private theorem p1951850340533 : Nat.Prime 1951850340533 := pockCert 1951850340533 2 [(39215831,1)] p39215831 (by decide +kernel)
private theorem p1951856267873 : Nat.Prime 1951856267873 := pockCert 1951856267873 3 [(2,5), (191977,1)] ⟨p2, p191977⟩ (by decide +kernel)
private theorem p1951874049947 : Nat.Prime 1951874049947 := pockCert 1951874049947 2 [(88152563,1)] p88152563 (by decide +kernel)
private theorem p1951879977323 : Nat.Prime 1951879977323 := pockCert 1951879977323 2 [(11,2), (823,1), (1289,1)] ⟨p11, p823, p1289⟩ (by decide +kernel)
private theorem p1951881953117 : Nat.Prime 1951881953117 := pockCert 1951881953117 2 [(487970488279,1)] p487970488279 (by decide +kernel)
private theorem p1951974816563 : Nat.Prime 1951974816563 := pockCert 1951974816563 2 [(67,1), (42821,1)] ⟨p67, p42821⟩ (by decide +kernel)
private theorem p1951982719937 : Nat.Prime 1951982719937 := pockCert 1951982719937 2 [(824317027,1)] p824317027 (by decide +kernel)
private theorem p1952030140517 : Nat.Prime 1952030140517 := pockCert 1952030140517 2 [(4022449,1)] p4022449 (by decide +kernel)
private theorem p1952047923383 : Nat.Prime 1952047923383 := pockCert 1952047923383 2 [(29,1), (53,1), (1213,1)] ⟨p29, p53, p1213⟩ (by decide +kernel)
private theorem p1952190189227 : Nat.Prime 1952190189227 := pockCert 1952190189227 2 [(976095094613,1)] p976095094613 (by decide +kernel)
private theorem p1952354196563 : Nat.Prime 1952354196563 := pockCert 1952354196563 2 [(12677624653,1)] p12677624653 (by decide +kernel)
private theorem p1952514258557 : Nat.Prime 1952514258557 := pockCert 1952514258557 2 [(488128564639,1)] p488128564639 (by decide +kernel)
private theorem p1952528091383 : Nat.Prime 1952528091383 := pockCert 1952528091383 2 [(12246623,1)] p12246623 (by decide +kernel)
private theorem p1952575518587 : Nat.Prime 1952575518587 := pockCert 1952575518587 2 [(19239851,1)] p19239851 (by decide +kernel)
private theorem p1952593303937 : Nat.Prime 1952593303937 := pockCert 1952593303937 3 [(2,7), (29,1), (2459,1)] ⟨p2, p29, p2459⟩ (by decide +kernel)
private theorem p1952709898793 : Nat.Prime 1952709898793 := pockCert 1952709898793 2 [(1845229,1)] p1845229 (by decide +kernel)
private theorem p1952711875007 : Nat.Prime 1952711875007 := pockCert 1952711875007 2 [(8640318031,1)] p8640318031 (by decide +kernel)
private theorem p1952781043127 : Nat.Prime 1952781043127 := pockCert 1952781043127 2 [(169013419,1)] p169013419 (by decide +kernel)
private theorem p1952822544587 : Nat.Prime 1952822544587 := pockCert 1952822544587 2 [(33669354217,1)] p33669354217 (by decide +kernel)
private theorem p1952828473403 : Nat.Prime 1952828473403 := pockCert 1952828473403 2 [(1429596247,1)] p1429596247 (by decide +kernel)
private theorem p1952883809453 : Nat.Prime 1952883809453 := pockCert 1952883809453 2 [(1733,1), (4211,1)] ⟨p1733, p4211⟩ (by decide +kernel)
private theorem p1952899619897 : Nat.Prime 1952899619897 := pockCert 1952899619897 2 [(4075129,1)] p4075129 (by decide +kernel)
private theorem p1952917406723 : Nat.Prime 1952917406723 := pockCert 1952917406723 2 [(15088133,1)] p15088133 (by decide +kernel)
private theorem p1952949027947 : Nat.Prime 1952949027947 := pockCert 1952949027947 2 [(6065059093,1)] p6065059093 (by decide +kernel)
private theorem p1952996460263 : Nat.Prime 1952996460263 := pockCert 1952996460263 2 [(6907247,1)] p6907247 (by decide +kernel)
private theorem p1953012271163 : Nat.Prime 1953012271163 := pockCert 1953012271163 2 [(976506135581,1)] p976506135581 (by decide +kernel)
private theorem p1953089350217 : Nat.Prime 1953089350217 := pockCert 1953089350217 2 [(244136168777,1)] p244136168777 (by decide +kernel)
private theorem p1953138760667 : Nat.Prime 1953138760667 := pockCert 1953138760667 2 [(945372101,1)] p945372101 (by decide +kernel)
private theorem p1953186195287 : Nat.Prime 1953186195287 := pockCert 1953186195287 2 [(976593097643,1)] p976593097643 (by decide +kernel)
private theorem p1953249442343 : Nat.Prime 1953249442343 := pockCert 1953249442343 2 [(88784065561,1)] p88784065561 (by decide +kernel)
private theorem p1953257348297 : Nat.Prime 1953257348297 := pockCert 1953257348297 2 [(53,1), (756319,1)] ⟨p53, p756319⟩ (by decide +kernel)
private theorem p1953286995767 : Nat.Prime 1953286995767 := pockCert 1953286995767 2 [(976643497883,1)] p976643497883 (by decide +kernel)
private theorem p1953304784357 : Nat.Prime 1953304784357 := pockCert 1953304784357 2 [(23,1), (53,1), (2053,1)] ⟨p23, p53, p2053⟩ (by decide +kernel)
private theorem p1953334432187 : Nat.Prime 1953334432187 := pockCert 1953334432187 2 [(6418981,1)] p6418981 (by decide +kernel)
private theorem p1953352220993 : Nat.Prime 1953352220993 := pockCert 1953352220993 3 [(2,6), (340649,1)] ⟨p2, p340649⟩ (by decide +kernel)
private theorem p1953381869183 : Nat.Prime 1953381869183 := pockCert 1953381869183 2 [(113,1), (197,1), (6917,1)] ⟨p113, p197, p6917⟩ (by decide +kernel)
private theorem p1953391751963 : Nat.Prime 1953391751963 := pockCert 1953391751963 2 [(139527982283,1)] p139527982283 (by decide +kernel)
private theorem p1953415470737 : Nat.Prime 1953415470737 := pockCert 1953415470737 5 [(2,4), (599,1), (2039,1)] ⟨p2, p599, p2039⟩ (by decide +kernel)
private theorem p1953423377027 : Nat.Prime 1953423377027 := pockCert 1953423377027 5 [(2,1), (11,1), (29,1), (3511,1)] ⟨p2, p11, p29, p3511⟩ (by decide +kernel)
private theorem p1953447095993 : Nat.Prime 1953447095993 := pockCert 1953447095993 3 [(2,3), (7,1), (193,1), (347,1)] ⟨p2, p7, p193, p347⟩ (by decide +kernel)
private theorem p1953492557747 : Nat.Prime 1953492557747 := pockCert 1953492557747 2 [(268558229,1)] p268558229 (by decide +kernel)
private theorem p1953516277133 : Nat.Prime 1953516277133 := pockCert 1953516277133 2 [(2,2), (7,1), (73361,1)] ⟨p2, p7, p73361⟩ (by decide +kernel)
private theorem p1953534066767 : Nat.Prime 1953534066767 := pockCert 1953534066767 2 [(976767033383,1)] p976767033383 (by decide +kernel)
private theorem p1953541973297 : Nat.Prime 1953541973297 := pockCert 1953541973297 3 [(2,4), (608483,1)] ⟨p2, p608483⟩ (by decide +kernel)
private theorem p1953642782957 : Nat.Prime 1953642782957 := pockCert 1953642782957 2 [(43,1), (109,1), (4523,1)] ⟨p43, p109, p4523⟩ (by decide +kernel)
private theorem p1953652666397 : Nat.Prime 1953652666397 := pockCert 1953652666397 2 [(33751169,1)] p33751169 (by decide +kernel)
private theorem p1953658596473 : Nat.Prime 1953658596473 := pockCert 1953658596473 2 [(2862017,1)] p2862017 (by decide +kernel)
private theorem p1953713944283 : Nat.Prime 1953713944283 := pockCert 1953713944283 2 [(23,1), (322459,1)] ⟨p23, p322459⟩ (by decide +kernel)
private theorem p1953826619033 : Nat.Prime 1953826619033 := pockCert 1953826619033 2 [(1553309,1)] p1553309 (by decide +kernel)
private theorem p1953984764513 : Nat.Prime 1953984764513 := pockCert 1953984764513 3 [(2,5), (71843,1)] ⟨p2, p71843⟩ (by decide +kernel)
private theorem p1954008486887 : Nat.Prime 1954008486887 := pockCert 1954008486887 2 [(586085329,1)] p586085329 (by decide +kernel)
private theorem p1954093493243 : Nat.Prime 1954093493243 := pockCert 1954093493243 2 [(120518903,1)] p120518903 (by decide +kernel)
private theorem p1954135008647 : Nat.Prime 1954135008647 := pockCert 1954135008647 2 [(349326959,1)] p349326959 (by decide +kernel)
private theorem p1954188386243 : Nat.Prime 1954188386243 := pockCert 1954188386243 2 [(6470822471,1)] p6470822471 (by decide +kernel)
private theorem p1954198271063 : Nat.Prime 1954198271063 := pockCert 1954198271063 2 [(29,1), (149,1), (337,1)] ⟨p29, p149, p337⟩ (by decide +kernel)
private theorem p1954245718547 : Nat.Prime 1954245718547 := pockCert 1954245718547 2 [(2134141,1)] p2134141 (by decide +kernel)
private theorem p1954293166607 : Nat.Prime 1954293166607 := pockCert 1954293166607 2 [(2081,1), (2879,1)] ⟨p2081, p2879⟩ (by decide +kernel)
private theorem p1954307005733 : Nat.Prime 1954307005733 := pockCert 1954307005733 2 [(2557993463,1)] p2557993463 (by decide +kernel)
private theorem p1954322821937 : Nat.Prime 1954322821937 := pockCert 1954322821937 2 [(37,1), (43,1), (1597,1)] ⟨p37, p43, p1597⟩ (by decide +kernel)
private theorem p1954425628823 : Nat.Prime 1954425628823 := pockCert 1954425628823 2 [(641,1), (189169,1)] ⟨p641, p189169⟩ (by decide +kernel)
private theorem p1954465170653 : Nat.Prime 1954465170653 := pockCert 1954465170653 2 [(645464059,1)] p645464059 (by decide +kernel)
private theorem p1954538324093 : Nat.Prime 1954538324093 := pockCert 1954538324093 2 [(488634581023,1)] p488634581023 (by decide +kernel)
private theorem p1954567981283 : Nat.Prime 1954567981283 := pockCert 1954567981283 2 [(139611998663,1)] p139611998663 (by decide +kernel)
private theorem p1954639159457 : Nat.Prime 1954639159457 := pockCert 1954639159457 2 [(122409767,1)] p122409767 (by decide +kernel)
private theorem p1954678703447 : Nat.Prime 1954678703447 := pockCert 1954678703447 2 [(4287949,1)] p4287949 (by decide +kernel)
private theorem p1954680680657 : Nat.Prime 1954680680657 := pockCert 1954680680657 2 [(11106140231,1)] p11106140231 (by decide +kernel)
private theorem p1954781519693 : Nat.Prime 1954781519693 := pockCert 1954781519693 2 [(488695379923,1)] p488695379923 (by decide +kernel)
private theorem p1954805246903 : Nat.Prime 1954805246903 := pockCert 1954805246903 2 [(42495766237,1)] p42495766237 (by decide +kernel)
private theorem p1954894225223 : Nat.Prime 1954894225223 := pockCert 1954894225223 2 [(71,1), (526397,1)] ⟨p71, p526397⟩ (by decide +kernel)
private theorem p1954957499927 : Nat.Prime 1954957499927 := pockCert 1954957499927 5 [(2,1), (1295561,1)] ⟨p2, p1295561⟩ (by decide +kernel)
private theorem p1954963431983 : Nat.Prime 1954963431983 := pockCert 1954963431983 2 [(194446333,1)] p194446333 (by decide +kernel)
private theorem p1954987160297 : Nat.Prime 1954987160297 := pockCert 1954987160297 3 [(2,3), (23,1), (7919,1)] ⟨p2, p23, p7919⟩ (by decide +kernel)
private theorem p1955034617357 : Nat.Prime 1955034617357 := pockCert 1955034617357 2 [(6883924709,1)] p6883924709 (by decide +kernel)
private theorem p1955058346103 : Nat.Prime 1955058346103 := pockCert 1955058346103 2 [(62306659,1)] p62306659 (by decide +kernel)
private theorem p1955107781453 : Nat.Prime 1955107781453 := pockCert 1955107781453 2 [(6901777,1)] p6901777 (by decide +kernel)
private theorem p1955131510643 : Nat.Prime 1955131510643 := pockCert 1955131510643 2 [(42502858927,1)] p42502858927 (by decide +kernel)
private theorem p1955176991993 : Nat.Prime 1955176991993 := pockCert 1955176991993 2 [(23,1), (79,1), (3301,1)] ⟨p23, p79, p3301⟩ (by decide +kernel)
private theorem p1955194789187 : Nat.Prime 1955194789187 := pockCert 1955194789187 2 [(977597394593,1)] p977597394593 (by decide +kernel)
private theorem p1955289708923 : Nat.Prime 1955289708923 := pockCert 1955289708923 2 [(3259,1), (3929,1)] ⟨p3259, p3929⟩ (by decide +kernel)
private theorem p1955295641483 : Nat.Prime 1955295641483 := pockCert 1955295641483 2 [(18446185297,1)] p18446185297 (by decide +kernel)
private theorem p1955343102287 : Nat.Prime 1955343102287 := pockCert 1955343102287 2 [(3248078243,1)] p3248078243 (by decide +kernel)
private theorem p1955408361833 : Nat.Prime 1955408361833 := pockCert 1955408361833 2 [(137,1), (11887,1)] ⟨p137, p11887⟩ (by decide +kernel)
private theorem p1955503286753 : Nat.Prime 1955503286753 := pockCert 1955503286753 2 [(5076803,1)] p5076803 (by decide +kernel)
private theorem p1955509219637 : Nat.Prime 1955509219637 := pockCert 1955509219637 2 [(69839614987,1)] p69839614987 (by decide +kernel)
private theorem p1955517130163 : Nat.Prime 1955517130163 := pockCert 1955517130163 2 [(176522579,1)] p176522579 (by decide +kernel)
private theorem p1955588325617 : Nat.Prime 1955588325617 := pockCert 1955588325617 2 [(5091193,1)] p5091193 (by decide +kernel)
private theorem p1955621946143 : Nat.Prime 1955621946143 := pockCert 1955621946143 2 [(977810973071,1)] p977810973071 (by decide +kernel)
private theorem p1955659522367 : Nat.Prime 1955659522367 := pockCert 1955659522367 2 [(3065297057,1)] p3065297057 (by decide +kernel)
private theorem p1955669410907 : Nat.Prime 1955669410907 := pockCert 1955669410907 2 [(19969259,1)] p19969259 (by decide +kernel)
private theorem p1955675344043 : Nat.Prime 1955675344043 := pockCert 1955675344043 2 [(139691096003,1)] p139691096003 (by decide +kernel)
private theorem p1955746542377 : Nat.Prime 1955746542377 := pockCert 1955746542377 2 [(11,1), (29,1), (28723,1)] ⟨p11, p29, p28723⟩ (by decide +kernel)
private theorem p1955770275443 : Nat.Prime 1955770275443 := pockCert 1955770275443 2 [(6140219,1)] p6140219 (by decide +kernel)
private theorem p1955778186497 : Nat.Prime 1955778186497 := pockCert 1955778186497 2 [(7639758541,1)] p7639758541 (by decide +kernel)
private theorem p1955825653157 : Nat.Prime 1955825653157 := pockCert 1955825653157 2 [(13215038197,1)] p13215038197 (by decide +kernel)
private theorem p1955867186957 : Nat.Prime 1955867186957 := pockCert 1955867186957 2 [(2197021,1)] p2197021 (by decide +kernel)
private theorem p1955977945913 : Nat.Prime 1955977945913 := pockCert 1955977945913 2 [(8934017,1)] p8934017 (by decide +kernel)
private theorem p1955983879517 : Nat.Prime 1955983879517 := pockCert 1955983879517 2 [(488995969879,1)] p488995969879 (by decide +kernel)
private theorem p1955991791003 : Nat.Prime 1955991791003 := pockCert 1955991791003 2 [(977995895501,1)] p977995895501 (by decide +kernel)
private theorem p1956007614023 : Nat.Prime 1956007614023 := pockCert 1956007614023 2 [(11,2), (113,1), (331,1)] ⟨p11, p113, p331⟩ (by decide +kernel)
private theorem p1956134200487 : Nat.Prime 1956134200487 := pockCert 1956134200487 2 [(18454096231,1)] p18454096231 (by decide +kernel)
private theorem p1956150024083 : Nat.Prime 1956150024083 := pockCert 1956150024083 2 [(107,1), (664357,1)] ⟨p107, p664357⟩ (by decide +kernel)
private theorem p1956318153743 : Nat.Prime 1956318153743 := pockCert 1956318153743 2 [(978159076871,1)] p978159076871 (by decide +kernel)
private theorem p1956419035007 : Nat.Prime 1956419035007 := pockCert 1956419035007 2 [(149,1), (10333,1)] ⟨p149, p10333⟩ (by decide +kernel)
private theorem p1956531787733 : Nat.Prime 1956531787733 := pockCert 1956531787733 2 [(1859821091,1)] p1859821091 (by decide +kernel)
private theorem p1956537722177 : Nat.Prime 1956537722177 := pockCert 1956537722177 2 [(48448339,1)] p48448339 (by decide +kernel)
private theorem p1956648500117 : Nat.Prime 1956648500117 := pockCert 1956648500117 2 [(2,2), (712573,1)] ⟨p2, p712573⟩ (by decide +kernel)
private theorem p1956719716163 : Nat.Prime 1956719716163 := pockCert 1956719716163 2 [(16662293,1)] p16662293 (by decide +kernel)
private theorem p1956767194247 : Nat.Prime 1956767194247 := pockCert 1956767194247 2 [(978383597123,1)] p978383597123 (by decide +kernel)
private theorem p1956814672907 : Nat.Prime 1956814672907 := pockCert 1956814672907 2 [(42539449411,1)] p42539449411 (by decide +kernel)
private theorem p1956933372077 : Nat.Prime 1956933372077 := pockCert 1956933372077 2 [(489233343019,1)] p489233343019 (by decide +kernel)
private theorem p1956935350427 : Nat.Prime 1956935350427 := pockCert 1956935350427 2 [(139781096459,1)] p139781096459 (by decide +kernel)
private theorem p1957030312403 : Nat.Prime 1957030312403 := pockCert 1957030312403 2 [(45362531,1)] p45362531 (by decide +kernel)
private theorem p1957059988493 : Nat.Prime 1957059988493 := pockCert 1957059988493 2 [(7,1), (812081,1)] ⟨p7, p812081⟩ (by decide +kernel)
private theorem p1957172759687 : Nat.Prime 1957172759687 := pockCert 1957172759687 2 [(978586379843,1)] p978586379843 (by decide +kernel)
private theorem p1957243985273 : Nat.Prime 1957243985273 := pockCert 1957243985273 2 [(244655498159,1)] p244655498159 (by decide +kernel)
private theorem p1957249920797 : Nat.Prime 1957249920797 := pockCert 1957249920797 2 [(37,1), (643129,1)] ⟨p37, p643129⟩ (by decide +kernel)
private theorem p1957259813357 : Nat.Prime 1957259813357 := pockCert 1957259813357 2 [(2047342901,1)] p2047342901 (by decide +kernel)
private theorem p1957402268993 : Nat.Prime 1957402268993 := pockCert 1957402268993 2 [(55912999,1)] p55912999 (by decide +kernel)
private theorem p1957408204757 : Nat.Prime 1957408204757 := pockCert 1957408204757 2 [(208501087,1)] p208501087 (by decide +kernel)
private theorem p1957479434627 : Nat.Prime 1957479434627 := pockCert 1957479434627 2 [(931246163,1)] p931246163 (by decide +kernel)
private theorem p1957497242297 : Nat.Prime 1957497242297 := pockCert 1957497242297 2 [(151,1), (277,1), (4799,1)] ⟨p151, p277, p4799⟩ (by decide +kernel)
private theorem p1957520985983 : Nat.Prime 1957520985983 := pockCert 1957520985983 2 [(79,1), (34337,1)] ⟨p79, p34337⟩ (by decide +kernel)
private theorem p1957550665793 : Nat.Prime 1957550665793 := pockCert 1957550665793 2 [(1443383,1)] p1443383 (by decide +kernel)
private theorem p1957629813053 : Nat.Prime 1957629813053 := pockCert 1957629813053 2 [(31519769,1)] p31519769 (by decide +kernel)
private theorem p1957653557543 : Nat.Prime 1957653557543 := pockCert 1957653557543 2 [(978826778771,1)] p978826778771 (by decide +kernel)
private theorem p1957663451123 : Nat.Prime 1957663451123 := pockCert 1957663451123 2 [(978831725561,1)] p978831725561 (by decide +kernel)
private theorem p1957669387283 : Nat.Prime 1957669387283 := pockCert 1957669387283 2 [(823,1), (25439,1)] ⟨p823, p25439⟩ (by decide +kernel)
private theorem p1957742600663 : Nat.Prime 1957742600663 := pockCert 1957742600663 2 [(978871300331,1)] p978871300331 (by decide +kernel)
private theorem p1957748536943 : Nat.Prime 1957748536943 := pockCert 1957748536943 2 [(1455941,1)] p1455941 (by decide +kernel)
private theorem p1957764367067 : Nat.Prime 1957764367067 := pockCert 1957764367067 2 [(18469475161,1)] p18469475161 (by decide +kernel)
private theorem p1957766345837 : Nat.Prime 1957766345837 := pockCert 1957766345837 2 [(7,1), (451439,1)] ⟨p7, p451439⟩ (by decide +kernel)
private theorem p1957796027507 : Nat.Prime 1957796027507 := pockCert 1957796027507 2 [(5215421,1)] p5215421 (by decide +kernel)
private theorem p1957837582223 : Nat.Prime 1957837582223 := pockCert 1957837582223 2 [(404011057,1)] p404011057 (by decide +kernel)
private theorem p1957877158553 : Nat.Prime 1957877158553 := pockCert 1957877158553 2 [(34962092117,1)] p34962092117 (by decide +kernel)
private theorem p1957891010363 : Nat.Prime 1957891010363 := pockCert 1957891010363 2 [(2087303849,1)] p2087303849 (by decide +kernel)
private theorem p1957900904543 : Nat.Prime 1957900904543 := pockCert 1957900904543 2 [(381954917,1)] p381954917 (by decide +kernel)
private theorem p1957972143377 : Nat.Prime 1957972143377 := pockCert 1957972143377 3 [(2,4), (331,1), (2003,1)] ⟨p2, p331, p2003⟩ (by decide +kernel)
private theorem p1958001826607 : Nat.Prime 1958001826607 := pockCert 1958001826607 2 [(139857273329,1)] p139857273329 (by decide +kernel)
private theorem p1958033488967 : Nat.Prime 1958033488967 := pockCert 1958033488967 2 [(979016744483,1)] p979016744483 (by decide +kernel)
private theorem p1958043383507 : Nat.Prime 1958043383507 := pockCert 1958043383507 2 [(6080880073,1)] p6080880073 (by decide +kernel)
private theorem p1958144309243 : Nat.Prime 1958144309243 := pockCert 1958144309243 2 [(89006559511,1)] p89006559511 (by decide +kernel)
private theorem p1958162119937 : Nat.Prime 1958162119937 := pockCert 1958162119937 3 [(2,8), (43,2), (191,1)] ⟨p2, p43, p191⟩ (by decide +kernel)
private theorem p1958168056853 : Nat.Prime 1958168056853 := pockCert 1958168056853 2 [(1890123607,1)] p1890123607 (by decide +kernel)
private theorem p1958233363523 : Nat.Prime 1958233363523 := pockCert 1958233363523 2 [(2,1), (1012967,1)] ⟨p2, p1012967⟩ (by decide +kernel)
private theorem p1958263048733 : Nat.Prime 1958263048733 := pockCert 1958263048733 2 [(2,2), (23,2), (877,1)] ⟨p2, p23, p877⟩ (by decide +kernel)
private theorem p1958286797063 : Nat.Prime 1958286797063 := pockCert 1958286797063 2 [(8982966959,1)] p8982966959 (by decide +kernel)
private theorem p1958328356987 : Nat.Prime 1958328356987 := pockCert 1958328356987 2 [(33764282017,1)] p33764282017 (by decide +kernel)
private theorem p1958500538513 : Nat.Prime 1958500538513 := pockCert 1958500538513 2 [(29,1), (193,1), (277,1)] ⟨p29, p193, p277⟩ (by decide +kernel)
private theorem p1958565850727 : Nat.Prime 1958565850727 := pockCert 1958565850727 2 [(79,1), (1245953,1)] ⟨p79, p1245953⟩ (by decide +kernel)
private theorem p1958637101657 : Nat.Prime 1958637101657 := pockCert 1958637101657 2 [(244829637707,1)] p244829637707 (by decide +kernel)
private theorem p1958645018507 : Nat.Prime 1958645018507 := pockCert 1958645018507 2 [(338514521,1)] p338514521 (by decide +kernel)
private theorem p1958684602997 : Nat.Prime 1958684602997 := pockCert 1958684602997 2 [(23766983,1)] p23766983 (by decide +kernel)
private theorem p1958738042693 : Nat.Prime 1958738042693 := pockCert 1958738042693 2 [(26739721,1)] p26739721 (by decide +kernel)
private theorem p1958785545257 : Nat.Prime 1958785545257 := pockCert 1958785545257 2 [(244848193157,1)] p244848193157 (by decide +kernel)
private theorem p1958787524543 : Nat.Prime 1958787524543 := pockCert 1958787524543 2 [(29,1), (37,1), (3593,1)] ⟨p29, p37, p3593⟩ (by decide +kernel)
private theorem p1958874614117 : Nat.Prime 1958874614117 := pockCert 1958874614117 2 [(248967287,1)] p248967287 (by decide +kernel)
private theorem p1958906283533 : Nat.Prime 1958906283533 := pockCert 1958906283533 2 [(20678401,1)] p20678401 (by decide +kernel)
private theorem p1958935973843 : Nat.Prime 1958935973843 := pockCert 1958935973843 2 [(979467986921,1)] p979467986921 (by decide +kernel)
private theorem p1959054737333 : Nat.Prime 1959054737333 := pockCert 1959054737333 2 [(8971181,1)] p8971181 (by decide +kernel)
private theorem p1959078490463 : Nat.Prime 1959078490463 := pockCert 1959078490463 2 [(1970123,1)] p1970123 (by decide +kernel)
private theorem p1959088387643 : Nat.Prime 1959088387643 := pockCert 1959088387643 2 [(26819927,1)] p26819927 (by decide +kernel)
private theorem p1959112140977 : Nat.Prime 1959112140977 := pockCert 1959112140977 2 [(55329647,1)] p55329647 (by decide +kernel)
private theorem p1959236848343 : Nat.Prime 1959236848343 := pockCert 1959236848343 2 [(37517461,1)] p37517461 (by decide +kernel)
private theorem p1959310091027 : Nat.Prime 1959310091027 := pockCert 1959310091027 2 [(1851899897,1)] p1851899897 (by decide +kernel)
private theorem p1959420947423 : Nat.Prime 1959420947423 := pockCert 1959420947423 2 [(442706947,1)] p442706947 (by decide +kernel)
private theorem p1959498152837 : Nat.Prime 1959498152837 := pockCert 1959498152837 2 [(109176407,1)] p109176407 (by decide +kernel)
private theorem p1959539725613 : Nat.Prime 1959539725613 := pockCert 1959539725613 2 [(2,2), (7,1), (137,1), (1429,1)] ⟨p2, p7, p137, p1429⟩ (by decide +kernel)
private theorem p1959569420723 : Nat.Prime 1959569420723 := pockCert 1959569420723 2 [(6962209,1)] p6962209 (by decide +kernel)
private theorem p1959616933367 : Nat.Prime 1959616933367 := pockCert 1959616933367 2 [(4973647039,1)] p4973647039 (by decide +kernel)
private theorem p1959666426317 : Nat.Prime 1959666426317 := pockCert 1959666426317 2 [(13240989367,1)] p13240989367 (by decide +kernel)
private theorem p1959672365513 : Nat.Prime 1959672365513 := pockCert 1959672365513 2 [(199315741,1)] p199315741 (by decide +kernel)
private theorem p1959696122387 : Nat.Prime 1959696122387 := pockCert 1959696122387 2 [(979848061193,1)] p979848061193 (by decide +kernel)
private theorem p1959743636567 : Nat.Prime 1959743636567 := pockCert 1959743636567 2 [(1608037,1)] p1608037 (by decide +kernel)
private theorem p1959767393873 : Nat.Prime 1959767393873 := pockCert 1959767393873 2 [(2848499119,1)] p2848499119 (by decide +kernel)
private theorem p1959830747393 : Nat.Prime 1959830747393 := pockCert 1959830747393 2 [(1093655551,1)] p1093655551 (by decide +kernel)
private theorem p1959880243043 : Nat.Prime 1959880243043 := pockCert 1959880243043 2 [(218298089,1)] p218298089 (by decide +kernel)
end H2PilotPrimes
namespace H2PilotBlock000
open H2Base H2Record
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private def packed : List (List Nat × List WidthRecord) := [
 ([1962031, 1962051, 1962054, 1962075, 1962087, 1962094, 1962150, 1962162, 1962210, 1962219, 1962222, 1962250, 1962267, 1962286, 1962295, 1962306, 1962315, 1962319, 1962334, 1962342, 1962387, 1962451, 1962466, 1962471, 1962474, 1962487, 1962507],[⟨1962032,[1],[2]⟩,
   ⟨1962033,[2],[4]⟩,
   ⟨1962034,[3],[4]⟩,
   ⟨1962052,[1],[2]⟩,
   ⟨1962053,[2],[2]⟩,
   ⟨1962054,[0],[4]⟩,
   ⟨1962056,[2],[2]⟩,
   ⟨1962057,[3],[4]⟩,
   ⟨1962058,[4],[4]⟩,
   ⟨1962076,[1],[2]⟩,
   ⟨1962077,[2],[2]⟩,
   ⟨1962078,[3],[4]⟩,
   ⟨1962088,[1],[2]⟩,
   ⟨1962089,[2],[2]⟩,
   ⟨1962090,[3],[4]⟩,
   ⟨1962094,[0],[4]⟩,
   ⟨1962096,[2],[2]⟩,
   ⟨1962150,[0],[4]⟩,
   ⟨1962152,[2],[2]⟩,
   ⟨1962153,[3],[4]⟩,
   ⟨1962154,[4],[4]⟩,
   ⟨1962162,[0],[4]⟩,
   ⟨1962164,[2],[2]⟩,
   ⟨1962165,[3],[4]⟩,
   ⟨1962166,[4],[4]⟩,
   ⟨1962210,[0],[4]⟩,
   ⟨1962212,[2],[2]⟩,
   ⟨1962213,[3],[4]⟩,
   ⟨1962214,[4],[4]⟩,
   ⟨1962220,[1],[2]⟩,
   ⟨1962221,[2],[2]⟩,
   ⟨1962222,[0],[4]⟩,
   ⟨1962224,[2],[2]⟩,
   ⟨1962225,[3],[4]⟩,
   ⟨1962226,[4],[4]⟩,
   ⟨1962250,[0],[4]⟩,
   ⟨1962252,[2],[2]⟩,
   ⟨1962268,[1],[2]⟩,
   ⟨1962269,[2],[2]⟩,
   ⟨1962270,[3],[4]⟩,
   ⟨1962286,[0],[4]⟩,
   ⟨1962288,[2],[2]⟩,
   ⟨1962296,[1],[2]⟩,
   ⟨1962297,[2],[4]⟩,
   ⟨1962298,[3],[4]⟩,
   ⟨1962306,[0],[4]⟩,
   ⟨1962308,[2],[2]⟩,
   ⟨1962309,[3],[4]⟩,
   ⟨1962310,[4],[4]⟩,
   ⟨1962316,[1],[2]⟩,
   ⟨1962317,[2],[2]⟩,
   ⟨1962318,[3],[4]⟩,
   ⟨1962320,[1],[2]⟩,
   ⟨1962321,[2],[4]⟩,
   ⟨1962322,[3],[4]⟩,
   ⟨1962334,[0],[4]⟩,
   ⟨1962336,[2],[2]⟩,
   ⟨1962342,[0],[4]⟩,
   ⟨1962344,[2],[2]⟩,
   ⟨1962345,[3],[4]⟩,
   ⟨1962346,[4],[4]⟩,
   ⟨1962388,[1],[2]⟩,
   ⟨1962389,[2],[2]⟩,
   ⟨1962390,[3],[4]⟩,
   ⟨1962452,[1],[2]⟩,
   ⟨1962453,[2],[4]⟩,
   ⟨1962454,[3],[4]⟩,
   ⟨1962466,[0],[4]⟩,
   ⟨1962468,[2],[2]⟩,
   ⟨1962472,[1],[2]⟩,
   ⟨1962473,[2],[2]⟩,
   ⟨1962474,[0],[4]⟩,
   ⟨1962476,[2],[2]⟩,
   ⟨1962477,[3],[4]⟩,
   ⟨1962478,[4],[4]⟩,
   ⟨1962488,[1],[2]⟩,
   ⟨1962489,[2],[4]⟩,
   ⟨1962490,[3],[4]⟩,
   ⟨1962508,[1],[2]⟩,
   ⟨1962509,[2],[2]⟩]),
 ([1962507, 1962547, 1962582, 1962615, 1962642, 1962651, 1962675, 1962706, 1962739, 1962754, 1962790, 1962811, 1962819, 1962834, 1962879, 1962886, 1962922, 1962927, 1962931, 1962954, 1962966, 1962970, 1962990, 1962991, 1962999, 1963042, 1963054, 1963075],[⟨1962510,[3],[4]⟩,
   ⟨1962548,[1],[2]⟩,
   ⟨1962549,[2],[4]⟩,
   ⟨1962550,[3],[4]⟩,
   ⟨1962582,[0],[4]⟩,
   ⟨1962584,[2],[2]⟩,
   ⟨1962585,[3],[4]⟩,
   ⟨1962586,[4],[4]⟩,
   ⟨1962616,[1],[2]⟩,
   ⟨1962617,[2],[2]⟩,
   ⟨1962618,[3],[4]⟩,
   ⟨1962642,[0],[4]⟩,
   ⟨1962644,[2],[2]⟩,
   ⟨1962645,[3],[4]⟩,
   ⟨1962646,[4],[4]⟩,
   ⟨1962652,[1],[2]⟩,
   ⟨1962653,[2],[2]⟩,
   ⟨1962654,[3],[4]⟩,
   ⟨1962676,[1],[2]⟩,
   ⟨1962677,[2],[2]⟩,
   ⟨1962678,[3],[4]⟩,
   ⟨1962706,[0],[4]⟩,
   ⟨1962708,[2],[2]⟩,
   ⟨1962740,[1],[2]⟩,
   ⟨1962741,[2],[4]⟩,
   ⟨1962742,[3],[4]⟩,
   ⟨1962754,[0],[4]⟩,
   ⟨1962756,[2],[2]⟩,
   ⟨1962790,[0],[4]⟩,
   ⟨1962792,[2],[2]⟩,
   ⟨1962812,[1],[2]⟩,
   ⟨1962813,[2],[4]⟩,
   ⟨1962814,[3],[4]⟩,
   ⟨1962820,[1],[2]⟩,
   ⟨1962821,[2],[2]⟩,
   ⟨1962822,[3],[4]⟩,
   ⟨1962834,[0],[4]⟩,
   ⟨1962836,[2],[2]⟩,
   ⟨1962837,[3],[4]⟩,
   ⟨1962838,[4],[4]⟩,
   ⟨1962880,[1],[2]⟩,
   ⟨1962881,[2],[2]⟩,
   ⟨1962882,[3],[4]⟩,
   ⟨1962886,[0],[4]⟩,
   ⟨1962888,[2],[2]⟩,
   ⟨1962922,[0],[4]⟩,
   ⟨1962924,[2],[2]⟩,
   ⟨1962928,[1],[2]⟩,
   ⟨1962929,[2],[2]⟩,
   ⟨1962930,[3],[4]⟩,
   ⟨1962932,[1],[2]⟩,
   ⟨1962933,[2],[4]⟩,
   ⟨1962934,[3],[4]⟩,
   ⟨1962954,[0],[4]⟩,
   ⟨1962956,[2],[2]⟩,
   ⟨1962957,[3],[4]⟩,
   ⟨1962958,[4],[4]⟩,
   ⟨1962966,[0],[4]⟩,
   ⟨1962968,[2],[2]⟩,
   ⟨1962969,[3],[4]⟩,
   ⟨1962970,[0],[4]⟩,
   ⟨1962972,[2],[2]⟩,
   ⟨1962973,[3, 7],[6, 7]⟩,
   ⟨1962974,[4, 8],[7, 8]⟩,
   ⟨1962990,[0],[4]⟩,
   ⟨1962992,[1],[2]⟩,
   ⟨1962993,[2],[4]⟩,
   ⟨1962994,[3],[4]⟩,
   ⟨1962996,[5, 6],[6, 7]⟩,
   ⟨1962997,[6, 7],[6, 7]⟩,
   ⟨1962998,[7, 8],[7, 8]⟩,
   ⟨1963000,[1],[2]⟩,
   ⟨1963001,[2],[2]⟩,
   ⟨1963002,[3],[4]⟩,
   ⟨1963042,[0],[4]⟩,
   ⟨1963044,[2],[2]⟩,
   ⟨1963054,[0],[4]⟩,
   ⟨1963056,[2],[2]⟩,
   ⟨1963076,[1],[2]⟩,
   ⟨1963077,[2],[4]⟩]),
 ([1963075, 1963086, 1963099, 1963150, 1963162, 1963191, 1963230, 1963242, 1963246, 1963254, 1963266, 1963290, 1963326, 1963330, 1963335, 1963339, 1963375, 1963407, 1963519, 1963522, 1963530, 1963534, 1963555, 1963567, 1963579, 1963582, 1963587],[⟨1963078,[3],[4]⟩,
   ⟨1963086,[0],[4]⟩,
   ⟨1963088,[2],[2]⟩,
   ⟨1963089,[3],[4]⟩,
   ⟨1963090,[4],[4]⟩,
   ⟨1963100,[1],[2]⟩,
   ⟨1963101,[2],[4]⟩,
   ⟨1963102,[3],[4]⟩,
   ⟨1963150,[0],[4]⟩,
   ⟨1963152,[2],[2]⟩,
   ⟨1963162,[0],[4]⟩,
   ⟨1963164,[2],[2]⟩,
   ⟨1963192,[1],[2]⟩,
   ⟨1963193,[2],[2]⟩,
   ⟨1963194,[3],[4]⟩,
   ⟨1963230,[0],[4]⟩,
   ⟨1963232,[2],[2]⟩,
   ⟨1963233,[3],[4]⟩,
   ⟨1963234,[4],[4]⟩,
   ⟨1963242,[0],[4]⟩,
   ⟨1963244,[2],[2]⟩,
   ⟨1963245,[3],[4]⟩,
   ⟨1963246,[0],[4]⟩,
   ⟨1963248,[2],[2]⟩,
   ⟨1963249,[3, 7],[6, 7]⟩,
   ⟨1963254,[0],[4]⟩,
   ⟨1963256,[2],[2]⟩,
   ⟨1963257,[3],[4]⟩,
   ⟨1963258,[4],[4]⟩,
   ⟨1963266,[0],[4]⟩,
   ⟨1963268,[2],[2]⟩,
   ⟨1963269,[3],[4]⟩,
   ⟨1963270,[4],[4]⟩,
   ⟨1963290,[0],[4]⟩,
   ⟨1963292,[2],[2]⟩,
   ⟨1963293,[3],[4]⟩,
   ⟨1963294,[4],[4]⟩,
   ⟨1963326,[0],[4]⟩,
   ⟨1963328,[2],[2]⟩,
   ⟨1963329,[3],[4]⟩,
   ⟨1963330,[0],[4]⟩,
   ⟨1963332,[2],[2]⟩,
   ⟨1963333,[3, 7],[6, 7]⟩,
   ⟨1963334,[4, 8],[7, 8]⟩,
   ⟨1963336,[1],[2]⟩,
   ⟨1963337,[2],[2]⟩,
   ⟨1963338,[3],[4]⟩,
   ⟨1963340,[1],[2]⟩,
   ⟨1963341,[2],[4]⟩,
   ⟨1963342,[3],[4]⟩,
   ⟨1963376,[1],[2]⟩,
   ⟨1963377,[2],[4]⟩,
   ⟨1963378,[3],[4]⟩,
   ⟨1963408,[1],[2]⟩,
   ⟨1963409,[2],[2]⟩,
   ⟨1963410,[3],[4]⟩,
   ⟨1963520,[1],[2]⟩,
   ⟨1963521,[2],[4]⟩,
   ⟨1963522,[0],[4]⟩,
   ⟨1963524,[2],[2]⟩,
   ⟨1963525,[3, 6],[6, 7]⟩,
   ⟨1963530,[0],[4]⟩,
   ⟨1963532,[2],[2]⟩,
   ⟨1963533,[3],[4]⟩,
   ⟨1963534,[0],[4]⟩,
   ⟨1963536,[2],[2]⟩,
   ⟨1963537,[3, 7],[6, 7]⟩,
   ⟨1963538,[4, 8],[7, 8]⟩,
   ⟨1963556,[1],[2]⟩,
   ⟨1963557,[2],[4]⟩,
   ⟨1963558,[3],[4]⟩,
   ⟨1963568,[1],[2]⟩,
   ⟨1963569,[2],[4]⟩,
   ⟨1963570,[3],[4]⟩,
   ⟨1963580,[1],[2]⟩,
   ⟨1963581,[2],[4]⟩,
   ⟨1963582,[0],[4]⟩,
   ⟨1963584,[2],[2]⟩,
   ⟨1963585,[3, 6],[6, 7]⟩,
   ⟨1963588,[1],[2]⟩]),
 ([1963587, 1963594, 1963626, 1963654, 1963674, 1963686, 1963687, 1963702, 1963714, 1963722, 1963779, 1963815, 1963942, 1963951, 1963959, 1963974, 1963986, 1963990, 1963995, 1964011, 1964031, 1964062, 1964070, 1964091, 1964151, 1964166, 1964190],[⟨1963589,[2],[2]⟩,
   ⟨1963590,[3],[4]⟩,
   ⟨1963594,[0],[4]⟩,
   ⟨1963596,[2],[2]⟩,
   ⟨1963626,[0],[4]⟩,
   ⟨1963628,[2],[2]⟩,
   ⟨1963629,[3],[4]⟩,
   ⟨1963630,[4],[4]⟩,
   ⟨1963654,[0],[4]⟩,
   ⟨1963656,[2],[2]⟩,
   ⟨1963674,[0],[4]⟩,
   ⟨1963676,[2],[2]⟩,
   ⟨1963677,[3],[4]⟩,
   ⟨1963678,[4],[4]⟩,
   ⟨1963686,[0],[4]⟩,
   ⟨1963688,[1],[2]⟩,
   ⟨1963689,[2],[4]⟩,
   ⟨1963690,[3],[4]⟩,
   ⟨1963692,[5, 6],[6, 7]⟩,
   ⟨1963693,[6, 7],[6, 7]⟩,
   ⟨1963694,[7, 8],[7, 8]⟩,
   ⟨1963702,[0],[4]⟩,
   ⟨1963704,[2],[2]⟩,
   ⟨1963714,[0],[4]⟩,
   ⟨1963716,[2],[2]⟩,
   ⟨1963722,[0],[4]⟩,
   ⟨1963724,[2],[2]⟩,
   ⟨1963725,[3],[4]⟩,
   ⟨1963726,[4],[4]⟩,
   ⟨1963780,[1],[2]⟩,
   ⟨1963781,[2],[2]⟩,
   ⟨1963782,[3],[4]⟩,
   ⟨1963816,[1],[2]⟩,
   ⟨1963817,[2],[2]⟩,
   ⟨1963818,[3],[4]⟩,
   ⟨1963942,[0],[4]⟩,
   ⟨1963944,[2],[2]⟩,
   ⟨1963952,[1],[2]⟩,
   ⟨1963953,[2],[4]⟩,
   ⟨1963954,[3],[4]⟩,
   ⟨1963960,[1],[2]⟩,
   ⟨1963961,[2],[2]⟩,
   ⟨1963962,[3],[4]⟩,
   ⟨1963974,[0],[4]⟩,
   ⟨1963976,[2],[2]⟩,
   ⟨1963977,[3],[4]⟩,
   ⟨1963978,[4],[4]⟩,
   ⟨1963986,[0],[4]⟩,
   ⟨1963988,[2],[2]⟩,
   ⟨1963989,[3],[4]⟩,
   ⟨1963990,[0],[4]⟩,
   ⟨1963992,[2],[2]⟩,
   ⟨1963993,[3, 7],[6, 7]⟩,
   ⟨1963994,[4, 8],[7, 8]⟩,
   ⟨1963996,[1],[2]⟩,
   ⟨1963997,[2],[2]⟩,
   ⟨1963998,[3],[4]⟩,
   ⟨1964012,[1],[2]⟩,
   ⟨1964013,[2],[4]⟩,
   ⟨1964014,[3],[4]⟩,
   ⟨1964032,[1],[2]⟩,
   ⟨1964033,[2],[2]⟩,
   ⟨1964034,[3],[4]⟩,
   ⟨1964062,[0],[4]⟩,
   ⟨1964064,[2],[2]⟩,
   ⟨1964070,[0],[4]⟩,
   ⟨1964072,[2],[2]⟩,
   ⟨1964073,[3],[4]⟩,
   ⟨1964074,[4],[4]⟩,
   ⟨1964092,[1],[2]⟩,
   ⟨1964093,[2],[2]⟩,
   ⟨1964094,[3],[4]⟩,
   ⟨1964152,[1],[2]⟩,
   ⟨1964153,[2],[2]⟩,
   ⟨1964154,[3],[4]⟩,
   ⟨1964166,[0],[4]⟩,
   ⟨1964168,[2],[2]⟩,
   ⟨1964169,[3],[4]⟩,
   ⟨1964170,[4],[4]⟩,
   ⟨1964190,[0],[4]⟩]),
 ([1964190, 1964239, 1964290, 1964346, 1964350, 1964359, 1964415, 1964427, 1964431, 1964439, 1964446, 1964479, 1964502, 1964527, 1964530, 1964619, 1964659, 1964691, 1964715, 1964722, 1964727, 1964739, 1964754, 1964775, 1964790, 1964859, 1964926],[⟨1964192,[2],[2]⟩,
   ⟨1964193,[3],[4]⟩,
   ⟨1964194,[4],[4]⟩,
   ⟨1964240,[1],[2]⟩,
   ⟨1964241,[2],[4]⟩,
   ⟨1964242,[3],[4]⟩,
   ⟨1964290,[0],[4]⟩,
   ⟨1964292,[2],[2]⟩,
   ⟨1964346,[0],[4]⟩,
   ⟨1964348,[2],[2]⟩,
   ⟨1964349,[3],[4]⟩,
   ⟨1964350,[0],[4]⟩,
   ⟨1964352,[2],[2]⟩,
   ⟨1964353,[3, 7],[6, 7]⟩,
   ⟨1964354,[4, 8],[7, 8]⟩,
   ⟨1964360,[1],[2]⟩,
   ⟨1964361,[2],[4]⟩,
   ⟨1964362,[3],[4]⟩,
   ⟨1964416,[1],[2]⟩,
   ⟨1964417,[2],[2]⟩,
   ⟨1964418,[3],[4]⟩,
   ⟨1964428,[1],[2]⟩,
   ⟨1964429,[2],[2]⟩,
   ⟨1964430,[3],[4]⟩,
   ⟨1964432,[1],[2]⟩,
   ⟨1964433,[2],[4]⟩,
   ⟨1964434,[3],[4]⟩,
   ⟨1964440,[1],[2]⟩,
   ⟨1964441,[2],[2]⟩,
   ⟨1964442,[3],[4]⟩,
   ⟨1964446,[0],[4]⟩,
   ⟨1964448,[2],[2]⟩,
   ⟨1964480,[1],[2]⟩,
   ⟨1964481,[2],[4]⟩,
   ⟨1964482,[3],[4]⟩,
   ⟨1964502,[0],[4]⟩,
   ⟨1964504,[2],[2]⟩,
   ⟨1964505,[3],[4]⟩,
   ⟨1964506,[4],[4]⟩,
   ⟨1964528,[1],[2]⟩,
   ⟨1964529,[2],[4]⟩,
   ⟨1964530,[0],[4]⟩,
   ⟨1964532,[2],[2]⟩,
   ⟨1964533,[3, 6],[6, 7]⟩,
   ⟨1964534,[4, 7],[7, 8]⟩,
   ⟨1964620,[1],[2]⟩,
   ⟨1964621,[2],[2]⟩,
   ⟨1964622,[3],[4]⟩,
   ⟨1964660,[1],[2]⟩,
   ⟨1964661,[2],[4]⟩,
   ⟨1964662,[3],[4]⟩,
   ⟨1964692,[1],[2]⟩,
   ⟨1964693,[2],[2]⟩,
   ⟨1964694,[3],[4]⟩,
   ⟨1964716,[1],[2]⟩,
   ⟨1964717,[2],[2]⟩,
   ⟨1964718,[3],[4]⟩,
   ⟨1964722,[0],[4]⟩,
   ⟨1964724,[2],[2]⟩,
   ⟨1964728,[1],[2]⟩,
   ⟨1964729,[2],[2]⟩,
   ⟨1964730,[3],[4]⟩,
   ⟨1964740,[1],[2]⟩,
   ⟨1964741,[2],[2]⟩,
   ⟨1964742,[3],[4]⟩,
   ⟨1964754,[0],[4]⟩,
   ⟨1964756,[2],[2]⟩,
   ⟨1964757,[3],[4]⟩,
   ⟨1964758,[4],[4]⟩,
   ⟨1964776,[1],[2]⟩,
   ⟨1964777,[2],[2]⟩,
   ⟨1964778,[3],[4]⟩,
   ⟨1964790,[0],[4]⟩,
   ⟨1964792,[2],[2]⟩,
   ⟨1964793,[3],[4]⟩,
   ⟨1964794,[4],[4]⟩,
   ⟨1964860,[1],[2]⟩,
   ⟨1964861,[2],[2]⟩,
   ⟨1964862,[3],[4]⟩,
   ⟨1964926,[0],[4]⟩]),
 ([1964926, 1964935, 1964947, 1964982, 1965006, 1965030, 1965031, 1965051, 1965054, 1965055, 1965066, 1965094, 1965151, 1965154, 1965171, 1965190, 1965199, 1965210, 1965214, 1965267, 1965282, 1965307, 1965322, 1965346, 1965351, 1965370, 1965394, 1965415],[⟨1964928,[2],[2]⟩,
   ⟨1964936,[1],[2]⟩,
   ⟨1964937,[2],[4]⟩,
   ⟨1964938,[3],[4]⟩,
   ⟨1964948,[1],[2]⟩,
   ⟨1964949,[2],[4]⟩,
   ⟨1964950,[3],[4]⟩,
   ⟨1964982,[0],[4]⟩,
   ⟨1964984,[2],[2]⟩,
   ⟨1964985,[3],[4]⟩,
   ⟨1964986,[4],[4]⟩,
   ⟨1965006,[0],[4]⟩,
   ⟨1965008,[2],[2]⟩,
   ⟨1965009,[3],[4]⟩,
   ⟨1965010,[4],[4]⟩,
   ⟨1965030,[0],[4]⟩,
   ⟨1965032,[1],[2]⟩,
   ⟨1965033,[2],[4]⟩,
   ⟨1965034,[3],[4]⟩,
   ⟨1965036,[5, 6],[6, 7]⟩,
   ⟨1965037,[6, 7],[6, 7]⟩,
   ⟨1965038,[7, 8],[7, 8]⟩,
   ⟨1965052,[1],[2]⟩,
   ⟨1965053,[2],[2]⟩,
   ⟨1965054,[0],[4]⟩,
   ⟨1965056,[1],[2]⟩,
   ⟨1965057,[2],[4]⟩,
   ⟨1965058,[3],[4]⟩,
   ⟨1965060,[5, 6],[6, 7]⟩,
   ⟨1965061,[6, 7],[6, 7]⟩,
   ⟨1965066,[0],[4]⟩,
   ⟨1965068,[2],[2]⟩,
   ⟨1965069,[3],[4]⟩,
   ⟨1965070,[4],[4]⟩,
   ⟨1965094,[0],[4]⟩,
   ⟨1965096,[2],[2]⟩,
   ⟨1965152,[1],[2]⟩,
   ⟨1965153,[2],[4]⟩,
   ⟨1965154,[0],[4]⟩,
   ⟨1965156,[2],[2]⟩,
   ⟨1965157,[3, 6],[6, 7]⟩,
   ⟨1965158,[4, 7],[7, 8]⟩,
   ⟨1965172,[1],[2]⟩,
   ⟨1965173,[2],[2]⟩,
   ⟨1965174,[3],[4]⟩,
   ⟨1965190,[0],[4]⟩,
   ⟨1965192,[2],[2]⟩,
   ⟨1965200,[1],[2]⟩,
   ⟨1965201,[2],[4]⟩,
   ⟨1965202,[3],[4]⟩,
   ⟨1965210,[0],[4]⟩,
   ⟨1965212,[2],[2]⟩,
   ⟨1965213,[3],[4]⟩,
   ⟨1965214,[0],[4]⟩,
   ⟨1965216,[2],[2]⟩,
   ⟨1965217,[3, 7],[6, 7]⟩,
   ⟨1965218,[4, 8],[7, 8]⟩,
   ⟨1965268,[1],[2]⟩,
   ⟨1965269,[2],[2]⟩,
   ⟨1965270,[3],[4]⟩,
   ⟨1965282,[0],[4]⟩,
   ⟨1965284,[2],[2]⟩,
   ⟨1965285,[3],[4]⟩,
   ⟨1965286,[4],[4]⟩,
   ⟨1965308,[1],[2]⟩,
   ⟨1965309,[2],[4]⟩,
   ⟨1965310,[3],[4]⟩,
   ⟨1965322,[0],[4]⟩,
   ⟨1965324,[2],[2]⟩,
   ⟨1965346,[0],[4]⟩,
   ⟨1965348,[2],[2]⟩,
   ⟨1965352,[1],[2]⟩,
   ⟨1965353,[2],[2]⟩,
   ⟨1965354,[3],[4]⟩,
   ⟨1965370,[0],[4]⟩,
   ⟨1965372,[2],[2]⟩,
   ⟨1965394,[0],[4]⟩,
   ⟨1965396,[2],[2]⟩,
   ⟨1965416,[1],[2]⟩,
   ⟨1965417,[2],[4]⟩]),
 ([1965415, 1965430, 1965451, 1965454, 1965471, 1965519, 1965534, 1965547, 1965571, 1965594, 1965606, 1965615, 1965706, 1965726, 1965754, 1965834, 1965847, 1965855, 1965862, 1965874, 1965891, 1965946, 1965966, 1965967, 1965982, 1966075, 1966119, 1966122],[⟨1965418,[3],[4]⟩,
   ⟨1965430,[0],[4]⟩,
   ⟨1965432,[2],[2]⟩,
   ⟨1965452,[1],[2]⟩,
   ⟨1965453,[2],[4]⟩,
   ⟨1965454,[0],[4]⟩,
   ⟨1965456,[2],[2]⟩,
   ⟨1965457,[3, 6],[6, 7]⟩,
   ⟨1965458,[4, 7],[7, 8]⟩,
   ⟨1965472,[1],[2]⟩,
   ⟨1965473,[2],[2]⟩,
   ⟨1965474,[3],[4]⟩,
   ⟨1965520,[1],[2]⟩,
   ⟨1965521,[2],[2]⟩,
   ⟨1965522,[3],[4]⟩,
   ⟨1965534,[0],[4]⟩,
   ⟨1965536,[2],[2]⟩,
   ⟨1965537,[3],[4]⟩,
   ⟨1965538,[4],[4]⟩,
   ⟨1965548,[1],[2]⟩,
   ⟨1965549,[2],[4]⟩,
   ⟨1965550,[3],[4]⟩,
   ⟨1965572,[1],[2]⟩,
   ⟨1965573,[2],[4]⟩,
   ⟨1965574,[3],[4]⟩,
   ⟨1965594,[0],[4]⟩,
   ⟨1965596,[2],[2]⟩,
   ⟨1965597,[3],[4]⟩,
   ⟨1965598,[4],[4]⟩,
   ⟨1965606,[0],[4]⟩,
   ⟨1965608,[2],[2]⟩,
   ⟨1965609,[3],[4]⟩,
   ⟨1965610,[4],[4]⟩,
   ⟨1965616,[1],[2]⟩,
   ⟨1965617,[2],[2]⟩,
   ⟨1965618,[3],[4]⟩,
   ⟨1965706,[0],[4]⟩,
   ⟨1965708,[2],[2]⟩,
   ⟨1965726,[0],[4]⟩,
   ⟨1965728,[2],[2]⟩,
   ⟨1965729,[3],[4]⟩,
   ⟨1965730,[4],[4]⟩,
   ⟨1965754,[0],[4]⟩,
   ⟨1965756,[2],[2]⟩,
   ⟨1965834,[0],[4]⟩,
   ⟨1965836,[2],[2]⟩,
   ⟨1965837,[3],[4]⟩,
   ⟨1965838,[4],[4]⟩,
   ⟨1965848,[1],[2]⟩,
   ⟨1965849,[2],[4]⟩,
   ⟨1965850,[3],[4]⟩,
   ⟨1965856,[1],[2]⟩,
   ⟨1965857,[2],[2]⟩,
   ⟨1965858,[3],[4]⟩,
   ⟨1965862,[0],[4]⟩,
   ⟨1965864,[2],[2]⟩,
   ⟨1965874,[0],[4]⟩,
   ⟨1965876,[2],[2]⟩,
   ⟨1965892,[1],[2]⟩,
   ⟨1965893,[2],[2]⟩,
   ⟨1965894,[3],[4]⟩,
   ⟨1965946,[0],[4]⟩,
   ⟨1965948,[2],[2]⟩,
   ⟨1965966,[0],[4]⟩,
   ⟨1965968,[1],[2]⟩,
   ⟨1965969,[2],[4]⟩,
   ⟨1965970,[3],[4]⟩,
   ⟨1965972,[5, 6],[6, 7]⟩,
   ⟨1965973,[6, 7],[6, 7]⟩,
   ⟨1965974,[7, 8],[7, 8]⟩,
   ⟨1965982,[0],[4]⟩,
   ⟨1965984,[2],[2]⟩,
   ⟨1966076,[1],[2]⟩,
   ⟨1966077,[2],[4]⟩,
   ⟨1966078,[3],[4]⟩,
   ⟨1966120,[1],[2]⟩,
   ⟨1966121,[2],[2]⟩,
   ⟨1966122,[0],[4]⟩,
   ⟨1966124,[2],[2]⟩,
   ⟨1966125,[3],[4]⟩]),
 ([1966122, 1966170, 1966242, 1966270, 1966279, 1966306, 1966326, 1966327, 1966339, 1966371, 1966390, 1966411, 1966431, 1966434, 1966450, 1966479, 1966482, 1966491, 1966546, 1966554, 1966579, 1966582, 1966626, 1966635, 1966650, 1966687, 1966695, 1966710],[⟨1966126,[4],[4]⟩,
   ⟨1966170,[0],[4]⟩,
   ⟨1966172,[2],[2]⟩,
   ⟨1966173,[3],[4]⟩,
   ⟨1966174,[4],[4]⟩,
   ⟨1966242,[0],[4]⟩,
   ⟨1966244,[2],[2]⟩,
   ⟨1966245,[3],[4]⟩,
   ⟨1966246,[4],[4]⟩,
   ⟨1966270,[0],[4]⟩,
   ⟨1966272,[2],[2]⟩,
   ⟨1966280,[1],[2]⟩,
   ⟨1966281,[2],[4]⟩,
   ⟨1966282,[3],[4]⟩,
   ⟨1966306,[0],[4]⟩,
   ⟨1966308,[2],[2]⟩,
   ⟨1966326,[0],[4]⟩,
   ⟨1966328,[1],[2]⟩,
   ⟨1966329,[2],[4]⟩,
   ⟨1966330,[3],[4]⟩,
   ⟨1966332,[5, 6],[6, 7]⟩,
   ⟨1966333,[6, 7],[6, 7]⟩,
   ⟨1966334,[7, 8],[7, 8]⟩,
   ⟨1966340,[1],[2]⟩,
   ⟨1966341,[2],[4]⟩,
   ⟨1966342,[3],[4]⟩,
   ⟨1966372,[1],[2]⟩,
   ⟨1966373,[2],[2]⟩,
   ⟨1966374,[3],[4]⟩,
   ⟨1966390,[0],[4]⟩,
   ⟨1966392,[2],[2]⟩,
   ⟨1966412,[1],[2]⟩,
   ⟨1966413,[2],[4]⟩,
   ⟨1966414,[3],[4]⟩,
   ⟨1966432,[1],[2]⟩,
   ⟨1966433,[2],[2]⟩,
   ⟨1966434,[0],[4]⟩,
   ⟨1966436,[2],[2]⟩,
   ⟨1966437,[3],[4]⟩,
   ⟨1966438,[4],[4]⟩,
   ⟨1966450,[0],[4]⟩,
   ⟨1966452,[2],[2]⟩,
   ⟨1966480,[1],[2]⟩,
   ⟨1966481,[2],[2]⟩,
   ⟨1966482,[0],[4]⟩,
   ⟨1966484,[2],[2]⟩,
   ⟨1966485,[3],[4]⟩,
   ⟨1966486,[4],[4]⟩,
   ⟨1966492,[1],[2]⟩,
   ⟨1966493,[2],[2]⟩,
   ⟨1966494,[3],[4]⟩,
   ⟨1966546,[0],[4]⟩,
   ⟨1966548,[2],[2]⟩,
   ⟨1966554,[0],[4]⟩,
   ⟨1966556,[2],[2]⟩,
   ⟨1966557,[3],[4]⟩,
   ⟨1966558,[4],[4]⟩,
   ⟨1966580,[1],[2]⟩,
   ⟨1966581,[2],[4]⟩,
   ⟨1966582,[0],[4]⟩,
   ⟨1966584,[2],[2]⟩,
   ⟨1966585,[3, 6],[6, 7]⟩,
   ⟨1966626,[0],[4]⟩,
   ⟨1966628,[2],[2]⟩,
   ⟨1966629,[3],[4]⟩,
   ⟨1966630,[4],[4]⟩,
   ⟨1966636,[1],[2]⟩,
   ⟨1966637,[2],[2]⟩,
   ⟨1966638,[3],[4]⟩,
   ⟨1966650,[0],[4]⟩,
   ⟨1966652,[2],[2]⟩,
   ⟨1966653,[3],[4]⟩,
   ⟨1966654,[4],[4]⟩,
   ⟨1966688,[1],[2]⟩,
   ⟨1966689,[2],[4]⟩,
   ⟨1966690,[3],[4]⟩,
   ⟨1966696,[1],[2]⟩,
   ⟨1966697,[2],[2]⟩,
   ⟨1966698,[3],[4]⟩,
   ⟨1966710,[0],[4]⟩]),
 ([1966710, 1966731, 1966734, 1966746, 1966755, 1966774, 1966779, 1966867, 1966879, 1966914, 1966915, 1966947, 1966971, 1966975, 1967019, 1967067, 1967070, 1967086, 1967094, 1967095, 1967131, 1967139, 1967142, 1967166, 1967175, 1967190, 1967199],[⟨1966712,[2],[2]⟩,
   ⟨1966713,[3],[4]⟩,
   ⟨1966714,[4],[4]⟩,
   ⟨1966732,[1],[2]⟩,
   ⟨1966733,[2],[2]⟩,
   ⟨1966734,[0],[4]⟩,
   ⟨1966736,[2],[2]⟩,
   ⟨1966737,[3],[4]⟩,
   ⟨1966738,[4],[4]⟩,
   ⟨1966746,[0],[4]⟩,
   ⟨1966748,[2],[2]⟩,
   ⟨1966749,[3],[4]⟩,
   ⟨1966750,[4],[4]⟩,
   ⟨1966756,[1],[2]⟩,
   ⟨1966757,[2],[2]⟩,
   ⟨1966758,[3],[4]⟩,
   ⟨1966774,[0],[4]⟩,
   ⟨1966776,[2],[2]⟩,
   ⟨1966780,[1],[2]⟩,
   ⟨1966781,[2],[2]⟩,
   ⟨1966782,[3],[4]⟩,
   ⟨1966868,[1],[2]⟩,
   ⟨1966869,[2],[4]⟩,
   ⟨1966870,[3],[4]⟩,
   ⟨1966880,[1],[2]⟩,
   ⟨1966881,[2],[4]⟩,
   ⟨1966882,[3],[4]⟩,
   ⟨1966914,[0],[4]⟩,
   ⟨1966916,[1],[2]⟩,
   ⟨1966917,[2],[4]⟩,
   ⟨1966918,[3],[4]⟩,
   ⟨1966920,[5, 6],[6, 7]⟩,
   ⟨1966921,[6, 7],[6, 7]⟩,
   ⟨1966948,[1],[2]⟩,
   ⟨1966949,[2],[2]⟩,
   ⟨1966950,[3],[4]⟩,
   ⟨1966972,[1],[2]⟩,
   ⟨1966973,[2],[2]⟩,
   ⟨1966974,[3],[4]⟩,
   ⟨1966976,[1],[2]⟩,
   ⟨1966977,[2],[4]⟩,
   ⟨1966978,[3],[4]⟩,
   ⟨1967020,[1],[2]⟩,
   ⟨1967021,[2],[2]⟩,
   ⟨1967022,[3],[4]⟩,
   ⟨1967068,[1],[2]⟩,
   ⟨1967069,[2],[2]⟩,
   ⟨1967070,[0],[4]⟩,
   ⟨1967072,[2],[2]⟩,
   ⟨1967073,[3],[4]⟩,
   ⟨1967074,[4],[4]⟩,
   ⟨1967086,[0],[4]⟩,
   ⟨1967088,[2],[2]⟩,
   ⟨1967094,[0],[4]⟩,
   ⟨1967096,[1],[2]⟩,
   ⟨1967097,[2],[4]⟩,
   ⟨1967098,[3],[4]⟩,
   ⟨1967100,[5, 6],[6, 7]⟩,
   ⟨1967101,[6, 7],[6, 7]⟩,
   ⟨1967132,[1],[2]⟩,
   ⟨1967133,[2],[4]⟩,
   ⟨1967134,[3],[4]⟩,
   ⟨1967140,[1],[2]⟩,
   ⟨1967141,[2],[2]⟩,
   ⟨1967142,[0],[4]⟩,
   ⟨1967144,[2],[2]⟩,
   ⟨1967145,[3],[4]⟩,
   ⟨1967146,[4],[4]⟩,
   ⟨1967166,[0],[4]⟩,
   ⟨1967168,[2],[2]⟩,
   ⟨1967169,[3],[4]⟩,
   ⟨1967170,[4],[4]⟩,
   ⟨1967176,[1],[2]⟩,
   ⟨1967177,[2],[2]⟩,
   ⟨1967178,[3],[4]⟩,
   ⟨1967190,[0],[4]⟩,
   ⟨1967192,[2],[2]⟩,
   ⟨1967193,[3],[4]⟩,
   ⟨1967194,[4],[4]⟩,
   ⟨1967200,[1],[2]⟩]),
 ([1967199, 1967211, 1967227, 1967239, 1967254, 1967262, 1967295, 1967310, 1967311, 1967346, 1967350, 1967359, 1967362, 1967379, 1967415, 1967454, 1967470, 1967475, 1967494, 1967551, 1967574, 1967587, 1967590, 1967595, 1967607, 1967679, 1967686],[⟨1967201,[2],[2]⟩,
   ⟨1967202,[3],[4]⟩,
   ⟨1967212,[1],[2]⟩,
   ⟨1967213,[2],[2]⟩,
   ⟨1967214,[3],[4]⟩,
   ⟨1967228,[1],[2]⟩,
   ⟨1967229,[2],[4]⟩,
   ⟨1967230,[3],[4]⟩,
   ⟨1967240,[1],[2]⟩,
   ⟨1967241,[2],[4]⟩,
   ⟨1967242,[3],[4]⟩,
   ⟨1967254,[0],[4]⟩,
   ⟨1967256,[2],[2]⟩,
   ⟨1967262,[0],[4]⟩,
   ⟨1967264,[2],[2]⟩,
   ⟨1967265,[3],[4]⟩,
   ⟨1967266,[4],[4]⟩,
   ⟨1967296,[1],[2]⟩,
   ⟨1967297,[2],[2]⟩,
   ⟨1967298,[3],[4]⟩,
   ⟨1967310,[0],[4]⟩,
   ⟨1967312,[1],[2]⟩,
   ⟨1967313,[2],[4]⟩,
   ⟨1967314,[3],[4]⟩,
   ⟨1967316,[5, 6],[6, 7]⟩,
   ⟨1967317,[6, 7],[6, 7]⟩,
   ⟨1967318,[7, 8],[7, 8]⟩,
   ⟨1967346,[0],[4]⟩,
   ⟨1967348,[2],[2]⟩,
   ⟨1967349,[3],[4]⟩,
   ⟨1967350,[0],[4]⟩,
   ⟨1967352,[2],[2]⟩,
   ⟨1967353,[3, 7],[6, 7]⟩,
   ⟨1967354,[4, 8],[7, 8]⟩,
   ⟨1967360,[1],[2]⟩,
   ⟨1967361,[2],[4]⟩,
   ⟨1967362,[0],[4]⟩,
   ⟨1967364,[2],[2]⟩,
   ⟨1967365,[3, 6],[6, 7]⟩,
   ⟨1967380,[1],[2]⟩,
   ⟨1967381,[2],[2]⟩,
   ⟨1967382,[3],[4]⟩,
   ⟨1967416,[1],[2]⟩,
   ⟨1967417,[2],[2]⟩,
   ⟨1967418,[3],[4]⟩,
   ⟨1967454,[0],[4]⟩,
   ⟨1967456,[2],[2]⟩,
   ⟨1967457,[3],[4]⟩,
   ⟨1967458,[4],[4]⟩,
   ⟨1967470,[0],[4]⟩,
   ⟨1967472,[2],[2]⟩,
   ⟨1967476,[1],[2]⟩,
   ⟨1967477,[2],[2]⟩,
   ⟨1967478,[3],[4]⟩,
   ⟨1967494,[0],[4]⟩,
   ⟨1967496,[2],[2]⟩,
   ⟨1967552,[1],[2]⟩,
   ⟨1967553,[2],[4]⟩,
   ⟨1967554,[3],[4]⟩,
   ⟨1967574,[0],[4]⟩,
   ⟨1967576,[2],[2]⟩,
   ⟨1967577,[3],[4]⟩,
   ⟨1967578,[4],[4]⟩,
   ⟨1967588,[1],[2]⟩,
   ⟨1967589,[2],[4]⟩,
   ⟨1967590,[0],[4]⟩,
   ⟨1967592,[2],[2]⟩,
   ⟨1967593,[3, 6],[6, 7]⟩,
   ⟨1967594,[4, 7],[7, 8]⟩,
   ⟨1967596,[1],[2]⟩,
   ⟨1967597,[2],[2]⟩,
   ⟨1967598,[3],[4]⟩,
   ⟨1967608,[1],[2]⟩,
   ⟨1967609,[2],[2]⟩,
   ⟨1967610,[3],[4]⟩,
   ⟨1967680,[1],[2]⟩,
   ⟨1967681,[2],[2]⟩,
   ⟨1967682,[3],[4]⟩,
   ⟨1967686,[0],[4]⟩,
   ⟨1967688,[2],[2]⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap0 : ∀ n ∈ (packed[0]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1962031, 1962051, 1962054, 1962075, 1962087, 1962094, 1962150, 1962162, 1962210, 1962219, 1962222, 1962250, 1962267, 1962286, 1962295, 1962306, 1962315, 1962319, 1962334, 1962342, 1962387, 1962451, 1962466, 1962471, 1962474, 1962487, 1962507] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1924781841467
  · exact H2PilotPrimes.p1924821082277
  · exact H2PilotPrimes.p1924826968433
  · exact H2PilotPrimes.p1924868171777
  · exact H2PilotPrimes.p1924891716743
  · exact H2PilotPrimes.p1924905451373
  · exact H2PilotPrimes.p1925015330177
  · exact H2PilotPrimes.p1925038876043
  · exact H2PilotPrimes.p1925133060947
  · exact H2PilotPrimes.p1925150720873
  · exact H2PilotPrimes.p1925156607533
  · exact H2PilotPrimes.p1925211550127
  · exact H2PilotPrimes.p1925244908513
  · exact H2PilotPrimes.p1925282191757
  · exact H2PilotPrimes.p1925299852367
  · exact H2PilotPrimes.p1925321437667
  · exact H2PilotPrimes.p1925339098457
  · exact H2PilotPrimes.p1925346947723
  · exact H2PilotPrimes.p1925376382613
  · exact H2PilotPrimes.p1925392081313
  · exact H2PilotPrimes.p1925480387693
  · exact H2PilotPrimes.p1925605982477
  · exact H2PilotPrimes.p1925635419347
  · exact H2PilotPrimes.p1925645231687
  · exact H2PilotPrimes.p1925651119103
  · exact H2PilotPrimes.p1925676631343
  · exact H2PilotPrimes.p1925715881273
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
  change n ∈ [1962507, 1962547, 1962582, 1962615, 1962642, 1962651, 1962675, 1962706, 1962739, 1962754, 1962790, 1962811, 1962819, 1962834, 1962879, 1962886, 1962922, 1962927, 1962931, 1962954, 1962966, 1962970, 1962990, 1962991, 1962999, 1963042, 1963054, 1963075] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1925715881273
  · exact H2PilotPrimes.p1925794382333
  · exact H2PilotPrimes.p1925863072073
  · exact H2PilotPrimes.p1925927837807
  · exact H2PilotPrimes.p1925980828763
  · exact H2PilotPrimes.p1925998492577
  · exact H2PilotPrimes.p1926045596477
  · exact H2PilotPrimes.p1926106439867
  · exact H2PilotPrimes.p1926171209693
  · exact H2PilotPrimes.p1926200650883
  · exact H2PilotPrimes.p1926271310657
  · exact H2PilotPrimes.p1926312529457
  · exact H2PilotPrimes.p1926328231973
  · exact H2PilotPrimes.p1926357674363
  · exact H2PilotPrimes.p1926446002883
  · exact H2PilotPrimes.p1926459743057
  · exact H2PilotPrimes.p1926530407583
  · exact H2PilotPrimes.p1926540222203
  · exact H2PilotPrimes.p1926548073917
  · exact H2PilotPrimes.p1926593221583
  · exact H2PilotPrimes.p1926616777097
  · exact H2PilotPrimes.p1926624628967
  · exact H2PilotPrimes.p1926663888557
  · exact H2PilotPrimes.p1926665851547
  · exact H2PilotPrimes.p1926681555503
  · exact H2PilotPrimes.p1926765965363
  · exact H2PilotPrimes.p1926789521933
  · exact H2PilotPrimes.p1926830746277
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
  change n ∈ [1963075, 1963086, 1963099, 1963150, 1963162, 1963191, 1963230, 1963242, 1963246, 1963254, 1963266, 1963290, 1963326, 1963330, 1963335, 1963339, 1963375, 1963407, 1963519, 1963522, 1963530, 1963534, 1963555, 1963567, 1963579, 1963582, 1963587] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1926830746277
  · exact H2PilotPrimes.p1926852340157
  · exact H2PilotPrimes.p1926877860353
  · exact H2PilotPrimes.p1926977979677
  · exact H2PilotPrimes.p1927001537543
  · exact H2PilotPrimes.p1927058469647
  · exact H2PilotPrimes.p1927135034837
  · exact H2PilotPrimes.p1927158593663
  · exact H2PilotPrimes.p1927166446637
  · exact H2PilotPrimes.p1927182152633
  · exact H2PilotPrimes.p1927205711747
  · exact H2PilotPrimes.p1927252830407
  · exact H2PilotPrimes.p1927323509477
  · exact H2PilotPrimes.p1927331362787
  · exact H2PilotPrimes.p1927341179447
  · exact H2PilotPrimes.p1927349032793
  · exact H2PilotPrimes.p1927419713627
  · exact H2PilotPrimes.p1927482542123
  · exact H2PilotPrimes.p1927702449923
  · exact H2PilotPrimes.p1927708340483
  · exact H2PilotPrimes.p1927724048687
  · exact H2PilotPrimes.p1927731902813
  · exact H2PilotPrimes.p1927773137237
  · exact H2PilotPrimes.p1927796699963
  · exact H2PilotPrimes.p1927820262833
  · exact H2PilotPrimes.p1927826153573
  · exact H2PilotPrimes.p1927835971493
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
  change n ∈ [1963587, 1963594, 1963626, 1963654, 1963674, 1963686, 1963687, 1963702, 1963714, 1963722, 1963779, 1963815, 1963942, 1963951, 1963959, 1963974, 1963986, 1963990, 1963995, 1964011, 1964031, 1964062, 1964070, 1964091, 1964151, 1964166, 1964190] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1927835971493
  · exact H2PilotPrimes.p1927849716623
  · exact H2PilotPrimes.p1927912552127
  · exact H2PilotPrimes.p1927967534033
  · exact H2PilotPrimes.p1928006807303
  · exact H2PilotPrimes.p1928030371457
  · exact H2PilotPrimes.p1928032335143
  · exact H2PilotPrimes.p1928061790553
  · exact H2PilotPrimes.p1928085355043
  · exact H2PilotPrimes.p1928101064783
  · exact H2PilotPrimes.p1928212998533
  · exact H2PilotPrimes.p1928283695207
  · exact H2PilotPrimes.p1928533107713
  · exact H2PilotPrimes.p1928550783227
  · exact H2PilotPrimes.p1928566494863
  · exact H2PilotPrimes.p1928595954353
  · exact H2PilotPrimes.p1928619522107
  · exact H2PilotPrimes.p1928627378057
  · exact H2PilotPrimes.p1928637198017
  · exact H2PilotPrimes.p1928668622057
  · exact H2PilotPrimes.p1928707902467
  · exact H2PilotPrimes.p1928768787893
  · exact H2PilotPrimes.p1928784500417
  · exact H2PilotPrimes.p1928825746097
  · exact H2PilotPrimes.p1928943593327
  · exact H2PilotPrimes.p1928973055697
  · exact H2PilotPrimes.p1929020195957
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
  change n ∈ [1964190, 1964239, 1964290, 1964346, 1964350, 1964359, 1964415, 1964427, 1964431, 1964439, 1964446, 1964479, 1964502, 1964527, 1964530, 1964619, 1964659, 1964691, 1964715, 1964722, 1964727, 1964739, 1964754, 1964775, 1964790, 1964859, 1964926] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1929020195957
  · exact H2PilotPrimes.p1929116442443
  · exact H2PilotPrimes.p1929216619907
  · exact H2PilotPrimes.p1929326621687
  · exact H2PilotPrimes.p1929334479077
  · exact H2PilotPrimes.p1929352158263
  · exact H2PilotPrimes.p1929462163907
  · exact H2PilotPrimes.p1929485736953
  · exact H2PilotPrimes.p1929493594667
  · exact H2PilotPrimes.p1929509310143
  · exact H2PilotPrimes.p1929523061237
  · exact H2PilotPrimes.p1929587888483
  · exact H2PilotPrimes.p1929633071753
  · exact H2PilotPrimes.p1929682184603
  · exact H2PilotPrimes.p1929688078187
  · exact H2PilotPrimes.p1929862925273
  · exact H2PilotPrimes.p1929941510813
  · exact H2PilotPrimes.p1930004380397
  · exact H2PilotPrimes.p1930051533257
  · exact H2PilotPrimes.p1930065286283
  · exact H2PilotPrimes.p1930075109903
  · exact H2PilotPrimes.p1930098686693
  · exact H2PilotPrimes.p1930128157883
  · exact H2PilotPrimes.p1930169417927
  · exact H2PilotPrimes.p1930198889657
  · exact H2PilotPrimes.p1930334462513
  · exact H2PilotPrimes.p1930466110277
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
  change n ∈ [1964926, 1964935, 1964947, 1964982, 1965006, 1965030, 1965031, 1965051, 1965054, 1965055, 1965066, 1965094, 1965151, 1965154, 1965171, 1965190, 1965199, 1965210, 1965214, 1965267, 1965282, 1965307, 1965322, 1965346, 1965351, 1965370, 1965394, 1965415] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1930466110277
  · exact H2PilotPrimes.p1930483794647
  · exact H2PilotPrimes.p1930507373933
  · exact H2PilotPrimes.p1930576147673
  · exact H2PilotPrimes.p1930623307517
  · exact H2PilotPrimes.p1930670467937
  · exact H2PilotPrimes.p1930672432967
  · exact H2PilotPrimes.p1930711733777
  · exact H2PilotPrimes.p1930717628933
  · exact H2PilotPrimes.p1930719593987
  · exact H2PilotPrimes.p1930741209647
  · exact H2PilotPrimes.p1930796231873
  · exact H2PilotPrimes.p1930908243827
  · exact H2PilotPrimes.p1930914139283
  · exact H2PilotPrimes.p1930947547037
  · exact H2PilotPrimes.p1930984885457
  · exact H2PilotPrimes.p1931002572203
  · exact H2PilotPrimes.p1931024189447
  · exact H2PilotPrimes.p1931032050293
  · exact H2PilotPrimes.p1931136208013
  · exact H2PilotPrimes.p1931165687123
  · exact H2PilotPrimes.p1931214819473
  · exact H2PilotPrimes.p1931244299183
  · exact H2PilotPrimes.p1931291467187
  · exact H2PilotPrimes.p1931301293927
  · exact H2PilotPrimes.p1931338635767
  · exact H2PilotPrimes.p1931385804923
  · exact H2PilotPrimes.p1931427078407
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
  change n ∈ [1965415, 1965430, 1965451, 1965454, 1965471, 1965519, 1965534, 1965547, 1965571, 1965594, 1965606, 1965615, 1965706, 1965726, 1965754, 1965834, 1965847, 1965855, 1965862, 1965874, 1965891, 1965946, 1965966, 1965967, 1965982, 1966075, 1966119, 1966122] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1931427078407
  · exact H2PilotPrimes.p1931456559737
  · exact H2PilotPrimes.p1931497833977
  · exact H2PilotPrimes.p1931503730333
  · exact H2PilotPrimes.p1931537143187
  · exact H2PilotPrimes.p1931631486923
  · exact H2PilotPrimes.p1931660969813
  · exact H2PilotPrimes.p1931686521833
  · exact H2PilotPrimes.p1931733695237
  · exact H2PilotPrimes.p1931778903623
  · exact H2PilotPrimes.p1931802490817
  · exact H2PilotPrimes.p1931820181307
  · exact H2PilotPrimes.p1931999056367
  · exact H2PilotPrimes.p1932038370677
  · exact H2PilotPrimes.p1932093411383
  · exact H2PilotPrimes.p1932250674863
  · exact H2PilotPrimes.p1932276230783
  · exact H2PilotPrimes.p1932291957587
  · exact H2PilotPrimes.p1932305718593
  · exact H2PilotPrimes.p1932329309003
  · exact H2PilotPrimes.p1932362728997
  · exact H2PilotPrimes.p1932470854487
  · exact H2PilotPrimes.p1932510173597
  · exact H2PilotPrimes.p1932512139563
  · exact H2PilotPrimes.p1932541629173
  · exact H2PilotPrimes.p1932724469777
  · exact H2PilotPrimes.p1932810978023
  · exact H2PilotPrimes.p1932816876383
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
  change n ∈ [1966122, 1966170, 1966242, 1966270, 1966279, 1966306, 1966326, 1966327, 1966339, 1966371, 1966390, 1966411, 1966431, 1966434, 1966450, 1966479, 1966482, 1966491, 1966546, 1966554, 1966579, 1966582, 1966626, 1966635, 1966650, 1966687, 1966695, 1966710] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1932816876383
  · exact H2PilotPrimes.p1932911251367
  · exact H2PilotPrimes.p1933052818163
  · exact H2PilotPrimes.p1933107873317
  · exact H2PilotPrimes.p1933125569783
  · exact H2PilotPrimes.p1933178659667
  · exact H2PilotPrimes.p1933217985977
  · exact H2PilotPrimes.p1933219952303
  · exact H2PilotPrimes.p1933243548293
  · exact H2PilotPrimes.p1933306471637
  · exact H2PilotPrimes.p1933343832857
  · exact H2PilotPrimes.p1933385127257
  · exact H2PilotPrimes.p1933424455667
  · exact H2PilotPrimes.p1933430354963
  · exact H2PilotPrimes.p1933461818027
  · exact H2PilotPrimes.p1933518845483
  · exact H2PilotPrimes.p1933524744923
  · exact H2PilotPrimes.p1933542443297
  · exact H2PilotPrimes.p1933650601787
  · exact H2PilotPrimes.p1933666334183
  · exact H2PilotPrimes.p1933715498333
  · exact H2PilotPrimes.p1933721398073
  · exact H2PilotPrimes.p1933807928627
  · exact H2PilotPrimes.p1933825628297
  · exact H2PilotPrimes.p1933855127927
  · exact H2PilotPrimes.p1933927894643
  · exact H2PilotPrimes.p1933943628167
  · exact H2PilotPrimes.p1933973128697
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
  change n ∈ [1966710, 1966731, 1966734, 1966746, 1966755, 1966774, 1966779, 1966867, 1966879, 1966914, 1966915, 1966947, 1966971, 1966975, 1967019, 1967067, 1967070, 1967086, 1967094, 1967095, 1967131, 1967139, 1967142, 1967166, 1967175, 1967190, 1967199] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1933973128697
  · exact H2PilotPrimes.p1934014429817
  · exact H2PilotPrimes.p1934020330013
  · exact H2PilotPrimes.p1934043930887
  · exact H2PilotPrimes.p1934061631637
  · exact H2PilotPrimes.p1934099000153
  · exact H2PilotPrimes.p1934108834033
  · exact H2PilotPrimes.p1934281914413
  · exact H2PilotPrimes.p1934305516883
  · exact H2PilotPrimes.p1934374358243
  · exact H2PilotPrimes.p1934376325157
  · exact H2PilotPrimes.p1934439266933
  · exact H2PilotPrimes.p1934486473937
  · exact H2PilotPrimes.p1934494341827
  · exact H2PilotPrimes.p1934580889673
  · exact H2PilotPrimes.p1934675307713
  · exact H2PilotPrimes.p1934681208917
  · exact H2PilotPrimes.p1934712682157
  · exact H2PilotPrimes.p1934728418873
  · exact H2PilotPrimes.p1934730385967
  · exact H2PilotPrimes.p1934801202017
  · exact H2PilotPrimes.p1934816939093
  · exact H2PilotPrimes.p1934822840513
  · exact H2PilotPrimes.p1934870052197
  · exact H2PilotPrimes.p1934887756727
  · exact H2PilotPrimes.p1934917264457
  · exact H2PilotPrimes.p1934934969203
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
  change n ∈ [1967199, 1967211, 1967227, 1967239, 1967254, 1967262, 1967295, 1967310, 1967311, 1967346, 1967350, 1967359, 1967362, 1967379, 1967415, 1967454, 1967470, 1967475, 1967494, 1967551, 1967574, 1967587, 1967590, 1967595, 1967607, 1967679, 1967686] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1934934969203
  · exact H2PilotPrimes.p1934958575657
  · exact H2PilotPrimes.p1934990051153
  · exact H2PilotPrimes.p1935013657943
  · exact H2PilotPrimes.p1935043166633
  · exact H2PilotPrimes.p1935058904693
  · exact H2PilotPrimes.p1935123824867
  · exact H2PilotPrimes.p1935153334397
  · exact H2PilotPrimes.p1935155301707
  · exact H2PilotPrimes.p1935224158187
  · exact H2PilotPrimes.p1935232027577
  · exact H2PilotPrimes.p1935249733763
  · exact H2PilotPrimes.p1935255635843
  · exact H2PilotPrimes.p1935289081133
  · exact H2PilotPrimes.p1935359907407
  · exact H2PilotPrimes.p1935436637333
  · exact H2PilotPrimes.p1935468116717
  · exact H2PilotPrimes.p1935477954077
  · exact H2PilotPrimes.p1935515336273
  · exact H2PilotPrimes.p1935627485027
  · exact H2PilotPrimes.p1935672738953
  · exact H2PilotPrimes.p1935698317493
  · exact H2PilotPrimes.p1935704220257
  · exact H2PilotPrimes.p1935714058217
  · exact H2PilotPrimes.p1935737669423
  · exact H2PilotPrimes.p1935879339683
  · exact H2PilotPrimes.p1935893113457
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
 ([1967710, 1967734, 1967766, 1967791, 1967802, 1967826, 1967827, 1967854, 1967871, 1967919, 1967931, 1968006, 1968007, 1968091, 1968106, 1968114, 1968139, 1968166, 1968199, 1968247, 1968262, 1968271, 1968279, 1968286, 1968291, 1968315, 1968322, 1968330, 1968331],[⟨1967710,[0],[4]⟩,
   ⟨1967712,[2],[2]⟩,
   ⟨1967734,[0],[4]⟩,
   ⟨1967736,[2],[2]⟩,
   ⟨1967766,[0],[4]⟩,
   ⟨1967768,[2],[2]⟩,
   ⟨1967769,[3],[4]⟩,
   ⟨1967770,[4],[4]⟩,
   ⟨1967792,[1],[2]⟩,
   ⟨1967793,[2],[4]⟩,
   ⟨1967794,[3],[4]⟩,
   ⟨1967802,[0],[4]⟩,
   ⟨1967804,[2],[2]⟩,
   ⟨1967805,[3],[4]⟩,
   ⟨1967806,[4],[4]⟩,
   ⟨1967826,[0],[4]⟩,
   ⟨1967828,[1],[2]⟩,
   ⟨1967829,[2],[4]⟩,
   ⟨1967830,[3],[4]⟩,
   ⟨1967832,[5, 6],[6, 7]⟩,
   ⟨1967833,[6, 7],[6, 7]⟩,
   ⟨1967834,[7, 8],[7, 8]⟩,
   ⟨1967854,[0],[4]⟩,
   ⟨1967856,[2],[2]⟩,
   ⟨1967872,[1],[2]⟩,
   ⟨1967873,[2],[2]⟩,
   ⟨1967874,[3],[4]⟩,
   ⟨1967920,[1],[2]⟩,
   ⟨1967921,[2],[2]⟩,
   ⟨1967922,[3],[4]⟩,
   ⟨1967932,[1],[2]⟩,
   ⟨1967933,[2],[2]⟩,
   ⟨1967934,[3],[4]⟩,
   ⟨1968006,[0],[4]⟩,
   ⟨1968008,[1],[2]⟩,
   ⟨1968009,[2],[4]⟩,
   ⟨1968010,[3],[4]⟩,
   ⟨1968012,[5, 6],[6, 7]⟩,
   ⟨1968013,[6, 7],[6, 7]⟩,
   ⟨1968014,[7, 8],[7, 8]⟩,
   ⟨1968092,[1],[2]⟩,
   ⟨1968093,[2],[4]⟩,
   ⟨1968094,[3],[4]⟩,
   ⟨1968106,[0],[4]⟩,
   ⟨1968108,[2],[2]⟩,
   ⟨1968114,[0],[4]⟩,
   ⟨1968116,[2],[2]⟩,
   ⟨1968117,[3],[4]⟩,
   ⟨1968118,[4],[4]⟩,
   ⟨1968140,[1],[2]⟩,
   ⟨1968141,[2],[4]⟩,
   ⟨1968142,[3],[4]⟩,
   ⟨1968166,[0],[4]⟩,
   ⟨1968168,[2],[2]⟩,
   ⟨1968200,[1],[2]⟩,
   ⟨1968201,[2],[4]⟩,
   ⟨1968202,[3],[4]⟩,
   ⟨1968248,[1],[2]⟩,
   ⟨1968249,[2],[4]⟩,
   ⟨1968250,[3],[4]⟩,
   ⟨1968262,[0],[4]⟩,
   ⟨1968264,[2],[2]⟩,
   ⟨1968272,[1],[2]⟩,
   ⟨1968273,[2],[4]⟩,
   ⟨1968274,[3],[4]⟩,
   ⟨1968280,[1],[2]⟩,
   ⟨1968281,[2],[2]⟩,
   ⟨1968282,[3],[4]⟩,
   ⟨1968286,[0],[4]⟩,
   ⟨1968288,[2],[2]⟩,
   ⟨1968292,[1],[2]⟩,
   ⟨1968293,[2],[2]⟩,
   ⟨1968294,[3],[4]⟩,
   ⟨1968316,[1],[2]⟩,
   ⟨1968317,[2],[2]⟩,
   ⟨1968318,[3],[4]⟩,
   ⟨1968322,[0],[4]⟩,
   ⟨1968324,[2],[2]⟩,
   ⟨1968330,[0],[4]⟩,
   ⟨1968332,[1],[2]⟩]),
 ([1968330, 1968331, 1968367, 1968382, 1968415, 1968427, 1968454, 1968471, 1968475, 1968490, 1968502, 1968507, 1968522, 1968534, 1968546, 1968550, 1968570, 1968571, 1968615, 1968631, 1968651, 1968682, 1968690, 1968747, 1968754, 1968811, 1968831, 1968834],[⟨1968333,[2],[4]⟩,
   ⟨1968334,[3],[4]⟩,
   ⟨1968336,[5, 6],[6, 7]⟩,
   ⟨1968337,[6, 7],[6, 7]⟩,
   ⟨1968338,[7, 8],[7, 8]⟩,
   ⟨1968368,[1],[2]⟩,
   ⟨1968369,[2],[4]⟩,
   ⟨1968370,[3],[4]⟩,
   ⟨1968382,[0],[4]⟩,
   ⟨1968384,[2],[2]⟩,
   ⟨1968416,[1],[2]⟩,
   ⟨1968417,[2],[4]⟩,
   ⟨1968418,[3],[4]⟩,
   ⟨1968428,[1],[2]⟩,
   ⟨1968429,[2],[4]⟩,
   ⟨1968430,[3],[4]⟩,
   ⟨1968454,[0],[4]⟩,
   ⟨1968456,[2],[2]⟩,
   ⟨1968472,[1],[2]⟩,
   ⟨1968473,[2],[2]⟩,
   ⟨1968474,[3],[4]⟩,
   ⟨1968476,[1],[2]⟩,
   ⟨1968477,[2],[4]⟩,
   ⟨1968478,[3],[4]⟩,
   ⟨1968490,[0],[4]⟩,
   ⟨1968492,[2],[2]⟩,
   ⟨1968502,[0],[4]⟩,
   ⟨1968504,[2],[2]⟩,
   ⟨1968508,[1],[2]⟩,
   ⟨1968509,[2],[2]⟩,
   ⟨1968510,[3],[4]⟩,
   ⟨1968522,[0],[4]⟩,
   ⟨1968524,[2],[2]⟩,
   ⟨1968525,[3],[4]⟩,
   ⟨1968526,[4],[4]⟩,
   ⟨1968534,[0],[4]⟩,
   ⟨1968536,[2],[2]⟩,
   ⟨1968537,[3],[4]⟩,
   ⟨1968538,[4],[4]⟩,
   ⟨1968546,[0],[4]⟩,
   ⟨1968548,[2],[2]⟩,
   ⟨1968549,[3],[4]⟩,
   ⟨1968550,[0],[4]⟩,
   ⟨1968552,[2],[2]⟩,
   ⟨1968553,[3, 7],[6, 7]⟩,
   ⟨1968554,[4, 8],[7, 8]⟩,
   ⟨1968570,[0],[4]⟩,
   ⟨1968572,[1],[2]⟩,
   ⟨1968573,[2],[4]⟩,
   ⟨1968574,[3],[4]⟩,
   ⟨1968576,[5, 6],[6, 7]⟩,
   ⟨1968577,[6, 7],[6, 7]⟩,
   ⟨1968578,[7, 8],[7, 8]⟩,
   ⟨1968616,[1],[2]⟩,
   ⟨1968617,[2],[2]⟩,
   ⟨1968618,[3],[4]⟩,
   ⟨1968632,[1],[2]⟩,
   ⟨1968633,[2],[4]⟩,
   ⟨1968634,[3],[4]⟩,
   ⟨1968652,[1],[2]⟩,
   ⟨1968653,[2],[2]⟩,
   ⟨1968654,[3],[4]⟩,
   ⟨1968682,[0],[4]⟩,
   ⟨1968684,[2],[2]⟩,
   ⟨1968690,[0],[4]⟩,
   ⟨1968692,[2],[2]⟩,
   ⟨1968693,[3],[4]⟩,
   ⟨1968694,[4],[4]⟩,
   ⟨1968748,[1],[2]⟩,
   ⟨1968749,[2],[2]⟩,
   ⟨1968750,[3],[4]⟩,
   ⟨1968754,[0],[4]⟩,
   ⟨1968756,[2],[2]⟩,
   ⟨1968812,[1],[2]⟩,
   ⟨1968813,[2],[4]⟩,
   ⟨1968814,[3],[4]⟩,
   ⟨1968832,[1],[2]⟩,
   ⟨1968833,[2],[2]⟩,
   ⟨1968834,[0],[4]⟩,
   ⟨1968836,[2],[2]⟩]),
 ([1968834, 1968862, 1968942, 1968966, 1968970, 1968990, 1968999, 1969006, 1969026, 1969042, 1969086, 1969087, 1969090, 1969146, 1969155, 1969170, 1969174, 1969182, 1969191, 1969206, 1969215, 1969246, 1969255, 1969282, 1969294, 1969314, 1969327],[⟨1968837,[3],[4]⟩,
   ⟨1968838,[4],[4]⟩,
   ⟨1968862,[0],[4]⟩,
   ⟨1968864,[2],[2]⟩,
   ⟨1968942,[0],[4]⟩,
   ⟨1968944,[2],[2]⟩,
   ⟨1968945,[3],[4]⟩,
   ⟨1968946,[4],[4]⟩,
   ⟨1968966,[0],[4]⟩,
   ⟨1968968,[2],[2]⟩,
   ⟨1968969,[3],[4]⟩,
   ⟨1968970,[0],[4]⟩,
   ⟨1968972,[2],[2]⟩,
   ⟨1968973,[3, 7],[6, 7]⟩,
   ⟨1968974,[4, 8],[7, 8]⟩,
   ⟨1968990,[0],[4]⟩,
   ⟨1968992,[2],[2]⟩,
   ⟨1968993,[3],[4]⟩,
   ⟨1968994,[4],[4]⟩,
   ⟨1969000,[1],[2]⟩,
   ⟨1969001,[2],[2]⟩,
   ⟨1969002,[3],[4]⟩,
   ⟨1969006,[0],[4]⟩,
   ⟨1969008,[2],[2]⟩,
   ⟨1969026,[0],[4]⟩,
   ⟨1969028,[2],[2]⟩,
   ⟨1969029,[3],[4]⟩,
   ⟨1969030,[4],[4]⟩,
   ⟨1969042,[0],[4]⟩,
   ⟨1969044,[2],[2]⟩,
   ⟨1969086,[0],[4]⟩,
   ⟨1969088,[1],[2]⟩,
   ⟨1969089,[2],[4]⟩,
   ⟨1969090,[0],[4]⟩,
   ⟨1969092,[2],[2]⟩,
   ⟨1969093,[3, 6],[6, 7]⟩,
   ⟨1969094,[4, 7],[7, 8]⟩,
   ⟨1969146,[0],[4]⟩,
   ⟨1969148,[2],[2]⟩,
   ⟨1969149,[3],[4]⟩,
   ⟨1969150,[4],[4]⟩,
   ⟨1969156,[1],[2]⟩,
   ⟨1969157,[2],[2]⟩,
   ⟨1969158,[3],[4]⟩,
   ⟨1969170,[0],[4]⟩,
   ⟨1969172,[2],[2]⟩,
   ⟨1969173,[3],[4]⟩,
   ⟨1969174,[0],[4]⟩,
   ⟨1969176,[2],[2]⟩,
   ⟨1969177,[3, 7],[6, 7]⟩,
   ⟨1969178,[4, 8],[7, 8]⟩,
   ⟨1969182,[0],[4]⟩,
   ⟨1969184,[2],[2]⟩,
   ⟨1969185,[3],[4]⟩,
   ⟨1969186,[4],[4]⟩,
   ⟨1969192,[1],[2]⟩,
   ⟨1969193,[2],[2]⟩,
   ⟨1969194,[3],[4]⟩,
   ⟨1969206,[0],[4]⟩,
   ⟨1969208,[2],[2]⟩,
   ⟨1969209,[3],[4]⟩,
   ⟨1969210,[4],[4]⟩,
   ⟨1969216,[1],[2]⟩,
   ⟨1969217,[2],[2]⟩,
   ⟨1969218,[3],[4]⟩,
   ⟨1969246,[0],[4]⟩,
   ⟨1969248,[2],[2]⟩,
   ⟨1969256,[1],[2]⟩,
   ⟨1969257,[2],[4]⟩,
   ⟨1969258,[3],[4]⟩,
   ⟨1969282,[0],[4]⟩,
   ⟨1969284,[2],[2]⟩,
   ⟨1969294,[0],[4]⟩,
   ⟨1969296,[2],[2]⟩,
   ⟨1969314,[0],[4]⟩,
   ⟨1969316,[2],[2]⟩,
   ⟨1969317,[3],[4]⟩,
   ⟨1969318,[4],[4]⟩,
   ⟨1969328,[1],[2]⟩,
   ⟨1969329,[2],[4]⟩]),
 ([1969327, 1969330, 1969374, 1969390, 1969402, 1969434, 1969455, 1969470, 1969486, 1969495, 1969527, 1969531, 1969590, 1969602, 1969647, 1969650, 1969651, 1969674, 1969687, 1969707, 1969719, 1969747, 1969770, 1969795, 1969807, 1969879],[⟨1969330,[0],[4]⟩,
   ⟨1969332,[2],[2]⟩,
   ⟨1969333,[3, 6],[6, 7]⟩,
   ⟨1969334,[4, 7],[7, 8]⟩,
   ⟨1969374,[0],[4]⟩,
   ⟨1969376,[2],[2]⟩,
   ⟨1969377,[3],[4]⟩,
   ⟨1969378,[4],[4]⟩,
   ⟨1969390,[0],[4]⟩,
   ⟨1969392,[2],[2]⟩,
   ⟨1969402,[0],[4]⟩,
   ⟨1969404,[2],[2]⟩,
   ⟨1969434,[0],[4]⟩,
   ⟨1969436,[2],[2]⟩,
   ⟨1969437,[3],[4]⟩,
   ⟨1969438,[4],[4]⟩,
   ⟨1969456,[1],[2]⟩,
   ⟨1969457,[2],[2]⟩,
   ⟨1969458,[3],[4]⟩,
   ⟨1969470,[0],[4]⟩,
   ⟨1969472,[2],[2]⟩,
   ⟨1969473,[3],[4]⟩,
   ⟨1969474,[4],[4]⟩,
   ⟨1969486,[0],[4]⟩,
   ⟨1969488,[2],[2]⟩,
   ⟨1969496,[1],[2]⟩,
   ⟨1969497,[2],[4]⟩,
   ⟨1969498,[3],[4]⟩,
   ⟨1969528,[1],[2]⟩,
   ⟨1969529,[2],[2]⟩,
   ⟨1969530,[3],[4]⟩,
   ⟨1969532,[1],[2]⟩,
   ⟨1969533,[2],[4]⟩,
   ⟨1969534,[3],[4]⟩,
   ⟨1969590,[0],[4]⟩,
   ⟨1969592,[2],[2]⟩,
   ⟨1969593,[3],[4]⟩,
   ⟨1969594,[4],[4]⟩,
   ⟨1969602,[0],[4]⟩,
   ⟨1969604,[2],[2]⟩,
   ⟨1969605,[3],[4]⟩,
   ⟨1969606,[4],[4]⟩,
   ⟨1969648,[1],[2]⟩,
   ⟨1969649,[2],[2]⟩,
   ⟨1969650,[0],[4]⟩,
   ⟨1969652,[1],[2]⟩,
   ⟨1969653,[2],[4]⟩,
   ⟨1969654,[3],[4]⟩,
   ⟨1969656,[5, 6],[6, 7]⟩,
   ⟨1969657,[6, 7],[6, 7]⟩,
   ⟨1969658,[7, 8],[7, 8]⟩,
   ⟨1969674,[0],[4]⟩,
   ⟨1969676,[2],[2]⟩,
   ⟨1969677,[3],[4]⟩,
   ⟨1969678,[4],[4]⟩,
   ⟨1969688,[1],[2]⟩,
   ⟨1969689,[2],[4]⟩,
   ⟨1969690,[3],[4]⟩,
   ⟨1969708,[1],[2]⟩,
   ⟨1969709,[2],[2]⟩,
   ⟨1969710,[3],[4]⟩,
   ⟨1969720,[1],[2]⟩,
   ⟨1969721,[2],[2]⟩,
   ⟨1969722,[3],[4]⟩,
   ⟨1969748,[1],[2]⟩,
   ⟨1969749,[2],[4]⟩,
   ⟨1969750,[3],[4]⟩,
   ⟨1969770,[0],[4]⟩,
   ⟨1969772,[2],[2]⟩,
   ⟨1969773,[3],[4]⟩,
   ⟨1969774,[4],[4]⟩,
   ⟨1969796,[1],[2]⟩,
   ⟨1969797,[2],[4]⟩,
   ⟨1969798,[3],[4]⟩,
   ⟨1969808,[1],[2]⟩,
   ⟨1969809,[2],[4]⟩,
   ⟨1969810,[3],[4]⟩,
   ⟨1969880,[1],[2]⟩,
   ⟨1969881,[2],[4]⟩,
   ⟨1969882,[3],[4]⟩]),
 ([1969894, 1969906, 1969927, 1969930, 1969935, 1969939, 1969947, 1969987, 1969999, 1970019, 1970022, 1970035, 1970115, 1970134, 1970139, 1970155, 1970179, 1970211, 1970215, 1970247, 1970274, 1970299, 1970307, 1970319, 1970350, 1970355, 1970370, 1970410],[⟨1969894,[0],[4]⟩,
   ⟨1969896,[2],[2]⟩,
   ⟨1969906,[0],[4]⟩,
   ⟨1969908,[2],[2]⟩,
   ⟨1969928,[1],[2]⟩,
   ⟨1969929,[2],[4]⟩,
   ⟨1969930,[0],[4]⟩,
   ⟨1969932,[2],[2]⟩,
   ⟨1969933,[3, 6],[6, 7]⟩,
   ⟨1969934,[4, 7],[7, 8]⟩,
   ⟨1969936,[1],[2]⟩,
   ⟨1969937,[2],[2]⟩,
   ⟨1969938,[3],[4]⟩,
   ⟨1969940,[1],[2]⟩,
   ⟨1969941,[2],[4]⟩,
   ⟨1969942,[3],[4]⟩,
   ⟨1969948,[1],[2]⟩,
   ⟨1969949,[2],[2]⟩,
   ⟨1969950,[3],[4]⟩,
   ⟨1969988,[1],[2]⟩,
   ⟨1969989,[2],[4]⟩,
   ⟨1969990,[3],[4]⟩,
   ⟨1970000,[1],[2]⟩,
   ⟨1970001,[2],[4]⟩,
   ⟨1970002,[3],[4]⟩,
   ⟨1970020,[1],[2]⟩,
   ⟨1970021,[2],[2]⟩,
   ⟨1970022,[0],[4]⟩,
   ⟨1970024,[2],[2]⟩,
   ⟨1970025,[3],[4]⟩,
   ⟨1970026,[4],[4]⟩,
   ⟨1970036,[1],[2]⟩,
   ⟨1970037,[2],[4]⟩,
   ⟨1970038,[3],[4]⟩,
   ⟨1970116,[1],[2]⟩,
   ⟨1970117,[2],[2]⟩,
   ⟨1970118,[3],[4]⟩,
   ⟨1970134,[0],[4]⟩,
   ⟨1970136,[2],[2]⟩,
   ⟨1970140,[1],[2]⟩,
   ⟨1970141,[2],[2]⟩,
   ⟨1970142,[3],[4]⟩,
   ⟨1970156,[1],[2]⟩,
   ⟨1970157,[2],[4]⟩,
   ⟨1970158,[3],[4]⟩,
   ⟨1970180,[1],[2]⟩,
   ⟨1970181,[2],[4]⟩,
   ⟨1970182,[3],[4]⟩,
   ⟨1970212,[1],[2]⟩,
   ⟨1970213,[2],[2]⟩,
   ⟨1970214,[3],[4]⟩,
   ⟨1970216,[1],[2]⟩,
   ⟨1970217,[2],[4]⟩,
   ⟨1970218,[3],[4]⟩,
   ⟨1970248,[1],[2]⟩,
   ⟨1970249,[2],[2]⟩,
   ⟨1970250,[3],[4]⟩,
   ⟨1970274,[0],[4]⟩,
   ⟨1970276,[2],[2]⟩,
   ⟨1970277,[3],[4]⟩,
   ⟨1970278,[4],[4]⟩,
   ⟨1970300,[1],[2]⟩,
   ⟨1970301,[2],[4]⟩,
   ⟨1970302,[3],[4]⟩,
   ⟨1970308,[1],[2]⟩,
   ⟨1970309,[2],[2]⟩,
   ⟨1970310,[3],[4]⟩,
   ⟨1970320,[1],[2]⟩,
   ⟨1970321,[2],[2]⟩,
   ⟨1970322,[3],[4]⟩,
   ⟨1970350,[0],[4]⟩,
   ⟨1970352,[2],[2]⟩,
   ⟨1970356,[1],[2]⟩,
   ⟨1970357,[2],[2]⟩,
   ⟨1970358,[3],[4]⟩,
   ⟨1970370,[0],[4]⟩,
   ⟨1970372,[2],[2]⟩,
   ⟨1970373,[3],[4]⟩,
   ⟨1970374,[4],[4]⟩,
   ⟨1970410,[0],[4]⟩]),
 ([1970410, 1970434, 1970479, 1970490, 1970515, 1970551, 1970562, 1970574, 1970674, 1970694, 1970706, 1970734, 1970751, 1970779, 1970806, 1970811, 1970866, 1970902, 1970911, 1970947, 1970982, 1971010, 1971019, 1971027, 1971082, 1971142, 1971187, 1971226, 1971235],[⟨1970412,[2],[2]⟩,
   ⟨1970434,[0],[4]⟩,
   ⟨1970436,[2],[2]⟩,
   ⟨1970480,[1],[2]⟩,
   ⟨1970481,[2],[4]⟩,
   ⟨1970482,[3],[4]⟩,
   ⟨1970490,[0],[4]⟩,
   ⟨1970492,[2],[2]⟩,
   ⟨1970493,[3],[4]⟩,
   ⟨1970494,[4],[4]⟩,
   ⟨1970516,[1],[2]⟩,
   ⟨1970517,[2],[4]⟩,
   ⟨1970518,[3],[4]⟩,
   ⟨1970552,[1],[2]⟩,
   ⟨1970553,[2],[4]⟩,
   ⟨1970554,[3],[4]⟩,
   ⟨1970562,[0],[4]⟩,
   ⟨1970564,[2],[2]⟩,
   ⟨1970565,[3],[4]⟩,
   ⟨1970566,[4],[4]⟩,
   ⟨1970574,[0],[4]⟩,
   ⟨1970576,[2],[2]⟩,
   ⟨1970577,[3],[4]⟩,
   ⟨1970578,[4],[4]⟩,
   ⟨1970674,[0],[4]⟩,
   ⟨1970676,[2],[2]⟩,
   ⟨1970694,[0],[4]⟩,
   ⟨1970696,[2],[2]⟩,
   ⟨1970697,[3],[4]⟩,
   ⟨1970698,[4],[4]⟩,
   ⟨1970706,[0],[4]⟩,
   ⟨1970708,[2],[2]⟩,
   ⟨1970709,[3],[4]⟩,
   ⟨1970710,[4],[4]⟩,
   ⟨1970734,[0],[4]⟩,
   ⟨1970736,[2],[2]⟩,
   ⟨1970752,[1],[2]⟩,
   ⟨1970753,[2],[2]⟩,
   ⟨1970754,[3],[4]⟩,
   ⟨1970780,[1],[2]⟩,
   ⟨1970781,[2],[4]⟩,
   ⟨1970782,[3],[4]⟩,
   ⟨1970806,[0],[4]⟩,
   ⟨1970808,[2],[2]⟩,
   ⟨1970812,[1],[2]⟩,
   ⟨1970813,[2],[2]⟩,
   ⟨1970814,[3],[4]⟩,
   ⟨1970866,[0],[4]⟩,
   ⟨1970868,[2],[2]⟩,
   ⟨1970902,[0],[4]⟩,
   ⟨1970904,[2],[2]⟩,
   ⟨1970912,[1],[2]⟩,
   ⟨1970913,[2],[4]⟩,
   ⟨1970914,[3],[4]⟩,
   ⟨1970948,[1],[2]⟩,
   ⟨1970949,[2],[4]⟩,
   ⟨1970950,[3],[4]⟩,
   ⟨1970982,[0],[4]⟩,
   ⟨1970984,[2],[2]⟩,
   ⟨1970985,[3],[4]⟩,
   ⟨1970986,[4],[4]⟩,
   ⟨1971010,[0],[4]⟩,
   ⟨1971012,[2],[2]⟩,
   ⟨1971020,[1],[2]⟩,
   ⟨1971021,[2],[4]⟩,
   ⟨1971022,[3],[4]⟩,
   ⟨1971028,[1],[2]⟩,
   ⟨1971029,[2],[2]⟩,
   ⟨1971030,[3],[4]⟩,
   ⟨1971082,[0],[4]⟩,
   ⟨1971084,[2],[2]⟩,
   ⟨1971142,[0],[4]⟩,
   ⟨1971144,[2],[2]⟩,
   ⟨1971188,[1],[2]⟩,
   ⟨1971189,[2],[4]⟩,
   ⟨1971190,[3],[4]⟩,
   ⟨1971226,[0],[4]⟩,
   ⟨1971228,[2],[2]⟩,
   ⟨1971236,[1],[2]⟩,
   ⟨1971237,[2],[4]⟩]),
 ([1971235, 1971274, 1971279, 1971286, 1971346, 1971454, 1971499, 1971507, 1971510, 1971555, 1971562, 1971579, 1971607, 1971610, 1971619, 1971631, 1971642, 1971691, 1971714, 1971730, 1971787, 1971790, 1971795, 1971822, 1971826, 1971847, 1971855, 1971930, 1971931],[⟨1971238,[3],[4]⟩,
   ⟨1971274,[0],[4]⟩,
   ⟨1971276,[2],[2]⟩,
   ⟨1971280,[1],[2]⟩,
   ⟨1971281,[2],[2]⟩,
   ⟨1971282,[3],[4]⟩,
   ⟨1971286,[0],[4]⟩,
   ⟨1971288,[2],[2]⟩,
   ⟨1971346,[0],[4]⟩,
   ⟨1971348,[2],[2]⟩,
   ⟨1971454,[0],[4]⟩,
   ⟨1971456,[2],[2]⟩,
   ⟨1971500,[1],[2]⟩,
   ⟨1971501,[2],[4]⟩,
   ⟨1971502,[3],[4]⟩,
   ⟨1971508,[1],[2]⟩,
   ⟨1971509,[2],[2]⟩,
   ⟨1971510,[0],[4]⟩,
   ⟨1971512,[2],[2]⟩,
   ⟨1971513,[3],[4]⟩,
   ⟨1971514,[4],[4]⟩,
   ⟨1971556,[1],[2]⟩,
   ⟨1971557,[2],[2]⟩,
   ⟨1971558,[3],[4]⟩,
   ⟨1971562,[0],[4]⟩,
   ⟨1971564,[2],[2]⟩,
   ⟨1971580,[1],[2]⟩,
   ⟨1971581,[2],[2]⟩,
   ⟨1971582,[3],[4]⟩,
   ⟨1971608,[1],[2]⟩,
   ⟨1971609,[2],[4]⟩,
   ⟨1971610,[0],[4]⟩,
   ⟨1971612,[2],[2]⟩,
   ⟨1971613,[3, 6],[6, 7]⟩,
   ⟨1971614,[4, 7],[7, 8]⟩,
   ⟨1971620,[1],[2]⟩,
   ⟨1971621,[2],[4]⟩,
   ⟨1971622,[3],[4]⟩,
   ⟨1971632,[1],[2]⟩,
   ⟨1971633,[2],[4]⟩,
   ⟨1971634,[3],[4]⟩,
   ⟨1971642,[0],[4]⟩,
   ⟨1971644,[2],[2]⟩,
   ⟨1971645,[3],[4]⟩,
   ⟨1971646,[4],[4]⟩,
   ⟨1971692,[1],[2]⟩,
   ⟨1971693,[2],[4]⟩,
   ⟨1971694,[3],[4]⟩,
   ⟨1971714,[0],[4]⟩,
   ⟨1971716,[2],[2]⟩,
   ⟨1971717,[3],[4]⟩,
   ⟨1971718,[4],[4]⟩,
   ⟨1971730,[0],[4]⟩,
   ⟨1971732,[2],[2]⟩,
   ⟨1971788,[1],[2]⟩,
   ⟨1971789,[2],[4]⟩,
   ⟨1971790,[0],[4]⟩,
   ⟨1971792,[2],[2]⟩,
   ⟨1971793,[3, 6],[6, 7]⟩,
   ⟨1971794,[4, 7],[7, 8]⟩,
   ⟨1971796,[1],[2]⟩,
   ⟨1971797,[2],[2]⟩,
   ⟨1971798,[3],[4]⟩,
   ⟨1971822,[0],[4]⟩,
   ⟨1971824,[2],[2]⟩,
   ⟨1971825,[3],[4]⟩,
   ⟨1971826,[0],[4]⟩,
   ⟨1971828,[2],[2]⟩,
   ⟨1971829,[3, 7],[6, 7]⟩,
   ⟨1971848,[1],[2]⟩,
   ⟨1971849,[2],[4]⟩,
   ⟨1971850,[3],[4]⟩,
   ⟨1971856,[1],[2]⟩,
   ⟨1971857,[2],[2]⟩,
   ⟨1971858,[3],[4]⟩,
   ⟨1971930,[0],[4]⟩,
   ⟨1971932,[1],[2]⟩,
   ⟨1971933,[2],[4]⟩,
   ⟨1971934,[3],[4]⟩,
   ⟨1971936,[5, 6],[6, 7]⟩]),
 ([1971930, 1971931, 1971954, 1971967, 1971982, 1971994, 1971999, 1972039, 1972062, 1972071, 1972086, 1972090, 1972099, 1972122, 1972167, 1972179, 1972191, 1972246, 1972251, 1972270, 1972275, 1972282, 1972311, 1972354, 1972374, 1972410, 1972419, 1972422],[⟨1971937,[6, 7],[6, 7]⟩,
   ⟨1971938,[7, 8],[7, 8]⟩,
   ⟨1971954,[0],[4]⟩,
   ⟨1971956,[2],[2]⟩,
   ⟨1971957,[3],[4]⟩,
   ⟨1971958,[4],[4]⟩,
   ⟨1971968,[1],[2]⟩,
   ⟨1971969,[2],[4]⟩,
   ⟨1971970,[3],[4]⟩,
   ⟨1971982,[0],[4]⟩,
   ⟨1971984,[2],[2]⟩,
   ⟨1971994,[0],[4]⟩,
   ⟨1971996,[2],[2]⟩,
   ⟨1972000,[1],[2]⟩,
   ⟨1972001,[2],[2]⟩,
   ⟨1972002,[3],[4]⟩,
   ⟨1972040,[1],[2]⟩,
   ⟨1972041,[2],[4]⟩,
   ⟨1972042,[3],[4]⟩,
   ⟨1972062,[0],[4]⟩,
   ⟨1972064,[2],[2]⟩,
   ⟨1972065,[3],[4]⟩,
   ⟨1972066,[4],[4]⟩,
   ⟨1972072,[1],[2]⟩,
   ⟨1972073,[2],[2]⟩,
   ⟨1972074,[3],[4]⟩,
   ⟨1972086,[0],[4]⟩,
   ⟨1972088,[2],[2]⟩,
   ⟨1972089,[3],[4]⟩,
   ⟨1972090,[0],[4]⟩,
   ⟨1972092,[2],[2]⟩,
   ⟨1972093,[3, 7],[6, 7]⟩,
   ⟨1972094,[4, 8],[7, 8]⟩,
   ⟨1972100,[1],[2]⟩,
   ⟨1972101,[2],[4]⟩,
   ⟨1972102,[3],[4]⟩,
   ⟨1972122,[0],[4]⟩,
   ⟨1972124,[2],[2]⟩,
   ⟨1972125,[3],[4]⟩,
   ⟨1972126,[4],[4]⟩,
   ⟨1972168,[1],[2]⟩,
   ⟨1972169,[2],[2]⟩,
   ⟨1972170,[3],[4]⟩,
   ⟨1972180,[1],[2]⟩,
   ⟨1972181,[2],[2]⟩,
   ⟨1972182,[3],[4]⟩,
   ⟨1972192,[1],[2]⟩,
   ⟨1972193,[2],[2]⟩,
   ⟨1972194,[3],[4]⟩,
   ⟨1972246,[0],[4]⟩,
   ⟨1972248,[2],[2]⟩,
   ⟨1972252,[1],[2]⟩,
   ⟨1972253,[2],[2]⟩,
   ⟨1972254,[3],[4]⟩,
   ⟨1972270,[0],[4]⟩,
   ⟨1972272,[2],[2]⟩,
   ⟨1972276,[1],[2]⟩,
   ⟨1972277,[2],[2]⟩,
   ⟨1972278,[3],[4]⟩,
   ⟨1972282,[0],[4]⟩,
   ⟨1972284,[2],[2]⟩,
   ⟨1972312,[1],[2]⟩,
   ⟨1972313,[2],[2]⟩,
   ⟨1972314,[3],[4]⟩,
   ⟨1972354,[0],[4]⟩,
   ⟨1972356,[2],[2]⟩,
   ⟨1972374,[0],[4]⟩,
   ⟨1972376,[2],[2]⟩,
   ⟨1972377,[3],[4]⟩,
   ⟨1972378,[4],[4]⟩,
   ⟨1972410,[0],[4]⟩,
   ⟨1972412,[2],[2]⟩,
   ⟨1972413,[3],[4]⟩,
   ⟨1972414,[4],[4]⟩,
   ⟨1972420,[1],[2]⟩,
   ⟨1972421,[2],[2]⟩,
   ⟨1972422,[0],[4]⟩,
   ⟨1972424,[2],[2]⟩,
   ⟨1972425,[3],[4]⟩,
   ⟨1972426,[4],[4]⟩]),
 ([1972479, 1972491, 1972507, 1972530, 1972555, 1972615, 1972662, 1972687, 1972755, 1972759, 1972767, 1972770, 1972782, 1972807, 1972810, 1972834, 1972870, 1972894, 1972906, 1972966, 1972987, 1973014, 1973019, 1973022, 1973031, 1973050, 1973055, 1973067],[⟨1972480,[1],[2]⟩,
   ⟨1972481,[2],[2]⟩,
   ⟨1972482,[3],[4]⟩,
   ⟨1972492,[1],[2]⟩,
   ⟨1972493,[2],[2]⟩,
   ⟨1972494,[3],[4]⟩,
   ⟨1972508,[1],[2]⟩,
   ⟨1972509,[2],[4]⟩,
   ⟨1972510,[3],[4]⟩,
   ⟨1972530,[0],[4]⟩,
   ⟨1972532,[2],[2]⟩,
   ⟨1972533,[3],[4]⟩,
   ⟨1972534,[4],[4]⟩,
   ⟨1972556,[1],[2]⟩,
   ⟨1972557,[2],[4]⟩,
   ⟨1972558,[3],[4]⟩,
   ⟨1972616,[1],[2]⟩,
   ⟨1972617,[2],[4]⟩,
   ⟨1972618,[3],[4]⟩,
   ⟨1972662,[0],[4]⟩,
   ⟨1972664,[2],[2]⟩,
   ⟨1972665,[3],[4]⟩,
   ⟨1972666,[4],[4]⟩,
   ⟨1972688,[1],[2]⟩,
   ⟨1972689,[2],[4]⟩,
   ⟨1972690,[3],[4]⟩,
   ⟨1972756,[1],[2]⟩,
   ⟨1972757,[2],[2]⟩,
   ⟨1972758,[3],[4]⟩,
   ⟨1972760,[1],[2]⟩,
   ⟨1972761,[2],[4]⟩,
   ⟨1972762,[3],[4]⟩,
   ⟨1972768,[1],[2]⟩,
   ⟨1972769,[2],[2]⟩,
   ⟨1972770,[0],[4]⟩,
   ⟨1972772,[2],[2]⟩,
   ⟨1972773,[3],[4]⟩,
   ⟨1972774,[4],[4]⟩,
   ⟨1972782,[0],[4]⟩,
   ⟨1972784,[2],[2]⟩,
   ⟨1972785,[3],[4]⟩,
   ⟨1972786,[4],[4]⟩,
   ⟨1972808,[1],[2]⟩,
   ⟨1972809,[2],[4]⟩,
   ⟨1972810,[0],[4]⟩,
   ⟨1972812,[2],[2]⟩,
   ⟨1972813,[3, 6],[6, 7]⟩,
   ⟨1972814,[4, 7],[7, 8]⟩,
   ⟨1972834,[0],[4]⟩,
   ⟨1972836,[2],[2]⟩,
   ⟨1972870,[0],[4]⟩,
   ⟨1972872,[2],[2]⟩,
   ⟨1972894,[0],[4]⟩,
   ⟨1972896,[2],[2]⟩,
   ⟨1972906,[0],[4]⟩,
   ⟨1972908,[2],[2]⟩,
   ⟨1972966,[0],[4]⟩,
   ⟨1972968,[2],[2]⟩,
   ⟨1972988,[1],[2]⟩,
   ⟨1972989,[2],[4]⟩,
   ⟨1972990,[3],[4]⟩,
   ⟨1973014,[0],[4]⟩,
   ⟨1973016,[2],[2]⟩,
   ⟨1973020,[1],[2]⟩,
   ⟨1973021,[2],[2]⟩,
   ⟨1973022,[0],[4]⟩,
   ⟨1973024,[2],[2]⟩,
   ⟨1973025,[3],[4]⟩,
   ⟨1973026,[4],[4]⟩,
   ⟨1973032,[1],[2]⟩,
   ⟨1973033,[2],[2]⟩,
   ⟨1973034,[3],[4]⟩,
   ⟨1973050,[0],[4]⟩,
   ⟨1973052,[2],[2]⟩,
   ⟨1973056,[1],[2]⟩,
   ⟨1973057,[2],[2]⟩,
   ⟨1973058,[3],[4]⟩,
   ⟨1973068,[1],[2]⟩,
   ⟨1973069,[2],[2]⟩,
   ⟨1973070,[3],[4]⟩]),
 ([1973110, 1973130, 1973139, 1973175, 1973190, 1973214, 1973215, 1973251, 1973262, 1973271, 1973290, 1973374, 1973419, 1973422, 1973431, 1973439, 1973442, 1973466, 1973511, 1973514, 1973527, 1973530, 1973547, 1973554, 1973574, 1973575, 1973599],[⟨1973110,[0],[4]⟩,
   ⟨1973112,[2],[2]⟩,
   ⟨1973130,[0],[4]⟩,
   ⟨1973132,[2],[2]⟩,
   ⟨1973133,[3],[4]⟩,
   ⟨1973134,[4],[4]⟩,
   ⟨1973140,[1],[2]⟩,
   ⟨1973141,[2],[2]⟩,
   ⟨1973142,[3],[4]⟩,
   ⟨1973176,[1],[2]⟩,
   ⟨1973177,[2],[2]⟩,
   ⟨1973178,[3],[4]⟩,
   ⟨1973190,[0],[4]⟩,
   ⟨1973192,[2],[2]⟩,
   ⟨1973193,[3],[4]⟩,
   ⟨1973194,[4],[4]⟩,
   ⟨1973214,[0],[4]⟩,
   ⟨1973216,[1],[2]⟩,
   ⟨1973217,[2],[4]⟩,
   ⟨1973218,[3],[4]⟩,
   ⟨1973220,[5, 6],[6, 7]⟩,
   ⟨1973221,[6, 7],[6, 7]⟩,
   ⟨1973252,[1],[2]⟩,
   ⟨1973253,[2],[4]⟩,
   ⟨1973254,[3],[4]⟩,
   ⟨1973262,[0],[4]⟩,
   ⟨1973264,[2],[2]⟩,
   ⟨1973265,[3],[4]⟩,
   ⟨1973266,[4],[4]⟩,
   ⟨1973272,[1],[2]⟩,
   ⟨1973273,[2],[2]⟩,
   ⟨1973274,[3],[4]⟩,
   ⟨1973290,[0],[4]⟩,
   ⟨1973292,[2],[2]⟩,
   ⟨1973374,[0],[4]⟩,
   ⟨1973376,[2],[2]⟩,
   ⟨1973420,[1],[2]⟩,
   ⟨1973421,[2],[4]⟩,
   ⟨1973422,[0],[4]⟩,
   ⟨1973424,[2],[2]⟩,
   ⟨1973425,[3, 6],[6, 7]⟩,
   ⟨1973432,[1],[2]⟩,
   ⟨1973433,[2],[4]⟩,
   ⟨1973434,[3],[4]⟩,
   ⟨1973440,[1],[2]⟩,
   ⟨1973441,[2],[2]⟩,
   ⟨1973442,[0],[4]⟩,
   ⟨1973444,[2],[2]⟩,
   ⟨1973445,[3],[4]⟩,
   ⟨1973446,[4],[4]⟩,
   ⟨1973466,[0],[4]⟩,
   ⟨1973468,[2],[2]⟩,
   ⟨1973469,[3],[4]⟩,
   ⟨1973470,[4],[4]⟩,
   ⟨1973512,[1],[2]⟩,
   ⟨1973513,[2],[2]⟩,
   ⟨1973514,[0],[4]⟩,
   ⟨1973516,[2],[2]⟩,
   ⟨1973517,[3],[4]⟩,
   ⟨1973518,[4],[4]⟩,
   ⟨1973528,[1],[2]⟩,
   ⟨1973529,[2],[4]⟩,
   ⟨1973530,[0],[4]⟩,
   ⟨1973532,[2],[2]⟩,
   ⟨1973533,[3, 6],[6, 7]⟩,
   ⟨1973534,[4, 7],[7, 8]⟩,
   ⟨1973548,[1],[2]⟩,
   ⟨1973549,[2],[2]⟩,
   ⟨1973550,[3],[4]⟩,
   ⟨1973554,[0],[4]⟩,
   ⟨1973556,[2],[2]⟩,
   ⟨1973574,[0],[4]⟩,
   ⟨1973576,[1],[2]⟩,
   ⟨1973577,[2],[4]⟩,
   ⟨1973578,[3],[4]⟩,
   ⟨1973580,[5, 6],[6, 7]⟩,
   ⟨1973581,[6, 7],[6, 7]⟩,
   ⟨1973600,[1],[2]⟩,
   ⟨1973601,[2],[4]⟩,
   ⟨1973602,[3],[4]⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap0 : ∀ n ∈ (packed[0]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1967710, 1967734, 1967766, 1967791, 1967802, 1967826, 1967827, 1967854, 1967871, 1967919, 1967931, 1968006, 1968007, 1968091, 1968106, 1968114, 1968139, 1968166, 1968199, 1968247, 1968262, 1968271, 1968279, 1968286, 1968291, 1968315, 1968322, 1968330, 1968331] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1935940338197
  · exact H2PilotPrimes.p1935987563513
  · exact H2PilotPrimes.p1936050531497
  · exact H2PilotPrimes.p1936099725947
  · exact H2PilotPrimes.p1936121371703
  · exact H2PilotPrimes.p1936168599227
  · exact H2PilotPrimes.p1936170567053
  · exact H2PilotPrimes.p1936223698733
  · exact H2PilotPrimes.p1936257152387
  · exact H2PilotPrimes.p1936351611323
  · exact H2PilotPrimes.p1936375226417
  · exact H2PilotPrimes.p1936522824017
  · exact H2PilotPrimes.p1936524792023
  · exact H2PilotPrimes.p1936690108097
  · exact H2PilotPrimes.p1936719629567
  · exact H2PilotPrimes.p1936735374443
  · exact H2PilotPrimes.p1936784577593
  · exact H2PilotPrimes.p1936837717697
  · exact H2PilotPrimes.p1936902667703
  · exact H2PilotPrimes.p1936997142383
  · exact H2PilotPrimes.p1937026666193
  · exact H2PilotPrimes.p1937044380587
  · exact H2PilotPrimes.p1937060126783
  · exact H2PilotPrimes.p1937073904757
  · exact H2PilotPrimes.p1937083746197
  · exact H2PilotPrimes.p1937130985457
  · exact H2PilotPrimes.p1937144763683
  · exact H2PilotPrimes.p1937160510287
  · exact H2PilotPrimes.p1937162478617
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
  change n ∈ [1968330, 1968331, 1968367, 1968382, 1968415, 1968427, 1968454, 1968471, 1968475, 1968490, 1968502, 1968507, 1968522, 1968534, 1968546, 1968550, 1968570, 1968571, 1968615, 1968631, 1968651, 1968682, 1968690, 1968747, 1968754, 1968811, 1968831, 1968834] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1937160510287
  · exact H2PilotPrimes.p1937162478617
  · exact H2PilotPrimes.p1937233339163
  · exact H2PilotPrimes.p1937262864773
  · exact H2PilotPrimes.p1937327821907
  · exact H2PilotPrimes.p1937351442953
  · exact H2PilotPrimes.p1937404590833
  · exact H2PilotPrimes.p1937438054687
  · exact H2PilotPrimes.p1937445928577
  · exact H2PilotPrimes.p1937475455807
  · exact H2PilotPrimes.p1937499077753
  · exact H2PilotPrimes.p1937508920273
  · exact H2PilotPrimes.p1937538447983
  · exact H2PilotPrimes.p1937562070313
  · exact H2PilotPrimes.p1937585692787
  · exact H2PilotPrimes.p1937593566977
  · exact H2PilotPrimes.p1937632938167
  · exact H2PilotPrimes.p1937634906737
  · exact H2PilotPrimes.p1937721524807
  · exact H2PilotPrimes.p1937753022767
  · exact H2PilotPrimes.p1937792395577
  · exact H2PilotPrimes.p1937853424223
  · exact H2PilotPrimes.p1937869173707
  · exact H2PilotPrimes.p1937981390633
  · exact H2PilotPrimes.p1937995171883
  · exact H2PilotPrimes.p1938107392457
  · exact H2PilotPrimes.p1938146768867
  · exact H2PilotPrimes.p1938152675363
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
  change n ∈ [1968834, 1968862, 1968942, 1968966, 1968970, 1968990, 1968999, 1969006, 1969026, 1969042, 1969086, 1969087, 1969090, 1969146, 1969155, 1969170, 1969174, 1969182, 1969191, 1969206, 1969215, 1969246, 1969255, 1969282, 1969294, 1969314, 1969327] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1938152675363
  · exact H2PilotPrimes.p1938207803093
  · exact H2PilotPrimes.p1938365315213
  · exact H2PilotPrimes.p1938412570097
  · exact H2PilotPrimes.p1938420445967
  · exact H2PilotPrimes.p1938459825557
  · exact H2PilotPrimes.p1938477546503
  · exact H2PilotPrimes.p1938491329517
  · exact H2PilotPrimes.p1938530709827
  · exact H2PilotPrimes.p1938562214363
  · exact H2PilotPrimes.p1938648853157
  · exact H2PilotPrimes.p1938650822243
  · exact H2PilotPrimes.p1938656729507
  · exact H2PilotPrimes.p1938767000087
  · exact H2PilotPrimes.p1938784722437
  · exact H2PilotPrimes.p1938814259867
  · exact H2PilotPrimes.p1938822136553
  · exact H2PilotPrimes.p1938837889973
  · exact H2PilotPrimes.p1938855612647
  · exact H2PilotPrimes.p1938885150617
  · exact H2PilotPrimes.p1938902873507
  · exact H2PilotPrimes.p1938963919637
  · exact H2PilotPrimes.p1938981642887
  · exact H2PilotPrimes.p1939034813123
  · exact H2PilotPrimes.p1939058444573
  · exact H2PilotPrimes.p1939097830643
  · exact H2PilotPrimes.p1939123431803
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
  change n ∈ [1969327, 1969330, 1969374, 1969390, 1969402, 1969434, 1969455, 1969470, 1969486, 1969495, 1969527, 1969531, 1969590, 1969602, 1969647, 1969650, 1969651, 1969674, 1969687, 1969707, 1969719, 1969747, 1969770, 1969795, 1969807, 1969879] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1939123431803
  · exact H2PilotPrimes.p1939129339787
  · exact H2PilotPrimes.p1939215991253
  · exact H2PilotPrimes.p1939247501357
  · exact H2PilotPrimes.p1939271134103
  · exact H2PilotPrimes.p1939334155463
  · exact H2PilotPrimes.p1939375513787
  · exact H2PilotPrimes.p1939405055717
  · exact H2PilotPrimes.p1939436567357
  · exact H2PilotPrimes.p1939454292767
  · exact H2PilotPrimes.p1939517317103
  · exact H2PilotPrimes.p1939525195217
  · exact H2PilotPrimes.p1939641399257
  · exact H2PilotPrimes.p1939665034403
  · exact H2PilotPrimes.p1939753667483
  · exact H2PilotPrimes.p1939759576427
  · exact H2PilotPrimes.p1939761546077
  · exact H2PilotPrimes.p1939806848303
  · exact H2PilotPrimes.p1939832454143
  · exact H2PilotPrimes.p1939871848073
  · exact H2PilotPrimes.p1939895484623
  · exact H2PilotPrimes.p1939950637133
  · exact H2PilotPrimes.p1939995941567
  · exact H2PilotPrimes.p1940045186117
  · exact H2PilotPrimes.p1940068823723
  · exact H2PilotPrimes.p1940210652383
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
  change n ∈ [1969894, 1969906, 1969927, 1969930, 1969935, 1969939, 1969947, 1969987, 1969999, 1970019, 1970022, 1970035, 1970115, 1970134, 1970139, 1970155, 1970179, 1970211, 1970215, 1970247, 1970274, 1970299, 1970307, 1970319, 1970350, 1970355, 1970370, 1970410] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1940240200673
  · exact H2PilotPrimes.p1940263839467
  · exact H2PilotPrimes.p1940305207703
  · exact H2PilotPrimes.p1940311117487
  · exact H2PilotPrimes.p1940320967147
  · exact H2PilotPrimes.p1940328846893
  · exact H2PilotPrimes.p1940344606433
  · exact H2PilotPrimes.p1940423405093
  · exact H2PilotPrimes.p1940447045003
  · exact H2PilotPrimes.p1940486445173
  · exact H2PilotPrimes.p1940492355233
  · exact H2PilotPrimes.p1940517965597
  · exact H2PilotPrimes.p1940675571557
  · exact H2PilotPrimes.p1940713003913
  · exact H2PilotPrimes.p1940722854593
  · exact H2PilotPrimes.p1940754376937
  · exact H2PilotPrimes.p1940801660933
  · exact H2PilotPrimes.p1940864707157
  · exact H2PilotPrimes.p1940872588007
  · exact H2PilotPrimes.p1940935635383
  · exact H2PilotPrimes.p1940988832403
  · exact H2PilotPrimes.p1941038089553
  · exact H2PilotPrimes.p1941053851973
  · exact H2PilotPrimes.p1941077495723
  · exact H2PilotPrimes.p1941138576077
  · exact H2PilotPrimes.p1941148427837
  · exact H2PilotPrimes.p1941177983267
  · exact H2PilotPrimes.p1941256798847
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
  change n ∈ [1970410, 1970434, 1970479, 1970490, 1970515, 1970551, 1970562, 1970574, 1970674, 1970694, 1970706, 1970734, 1970751, 1970779, 1970806, 1970811, 1970866, 1970902, 1970911, 1970947, 1970982, 1971010, 1971019, 1971027, 1971082, 1971142, 1971187, 1971226, 1971235] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1941256798847
  · exact H2PilotPrimes.p1941304088963
  · exact H2PilotPrimes.p1941392759483
  · exact H2PilotPrimes.p1941414434807
  · exact H2PilotPrimes.p1941463697357
  · exact H2PilotPrimes.p1941534636527
  · exact H2PilotPrimes.p1941556312643
  · exact H2PilotPrimes.p1941579959453
  · exact H2PilotPrimes.p1941777021803
  · exact H2PilotPrimes.p1941816435473
  · exact H2PilotPrimes.p1941840083867
  · exact H2PilotPrimes.p1941895264013
  · exact H2PilotPrimes.p1941928766627
  · exact H2PilotPrimes.p1941983948033
  · exact H2PilotPrimes.p1942037159417
  · exact H2PilotPrimes.p1942047013457
  · exact H2PilotPrimes.p1942155409547
  · exact H2PilotPrimes.p1942226361353
  · exact H2PilotPrimes.p1942244099507
  · exact H2PilotPrimes.p1942315052933
  · exact H2PilotPrimes.p1942384036673
  · exact H2PilotPrimes.p1942439224547
  · exact H2PilotPrimes.p1942456963673
  · exact H2PilotPrimes.p1942472731853
  · exact H2PilotPrimes.p1942581139823
  · exact H2PilotPrimes.p1942699406513
  · exact H2PilotPrimes.p1942788108893
  · exact H2PilotPrimes.p1942864985927
  · exact H2PilotPrimes.p1942882726997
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
  change n ∈ [1971235, 1971274, 1971279, 1971286, 1971346, 1971454, 1971499, 1971507, 1971510, 1971555, 1971562, 1971579, 1971607, 1971610, 1971619, 1971631, 1971642, 1971691, 1971714, 1971730, 1971787, 1971790, 1971795, 1971822, 1971826, 1971847, 1971855, 1971930, 1971931] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1942882726997
  · exact H2PilotPrimes.p1942959605903
  · exact H2PilotPrimes.p1942969462283
  · exact H2PilotPrimes.p1942983261257
  · exact H2PilotPrimes.p1943101540187
  · exact H2PilotPrimes.p1943314451333
  · exact H2PilotPrimes.p1943403167753
  · exact H2PilotPrimes.p1943418939773
  · exact H2PilotPrimes.p1943424854297
  · exact H2PilotPrimes.p1943513573237
  · exact H2PilotPrimes.p1943527374143
  · exact H2PilotPrimes.p1943560890833
  · exact H2PilotPrimes.p1943616095423
  · exact H2PilotPrimes.p1943622010247
  · exact H2PilotPrimes.p1943639754773
  · exact H2PilotPrimes.p1943663414267
  · exact H2PilotPrimes.p1943685102263
  · exact H2PilotPrimes.p1943781713897
  · exact H2PilotPrimes.p1943827063043
  · exact H2PilotPrimes.p1943858610587
  · exact H2PilotPrimes.p1943971000793
  · exact H2PilotPrimes.p1943976916157
  · exact H2PilotPrimes.p1943986775117
  · exact H2PilotPrimes.p1944040013933
  · exact H2PilotPrimes.p1944047901227
  · exact H2PilotPrimes.p1944089309783
  · exact H2PilotPrimes.p1944105084587
  · exact H2PilotPrimes.p1944252976487
  · exact H2PilotPrimes.p1944254948417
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
  change n ∈ [1971930, 1971931, 1971954, 1971967, 1971982, 1971994, 1971999, 1972039, 1972062, 1972071, 1972086, 1972090, 1972099, 1972122, 1972167, 1972179, 1972191, 1972246, 1972251, 1972270, 1972275, 1972282, 1972311, 1972354, 1972374, 1972410, 1972419, 1972422] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1944252976487
  · exact H2PilotPrimes.p1944254948417
  · exact H2PilotPrimes.p1944300303083
  · exact H2PilotPrimes.p1944325938563
  · exact H2PilotPrimes.p1944355518173
  · exact H2PilotPrimes.p1944379182023
  · exact H2PilotPrimes.p1944389042003
  · exact H2PilotPrimes.p1944467922743
  · exact H2PilotPrimes.p1944513279893
  · exact H2PilotPrimes.p1944531028487
  · exact H2PilotPrimes.p1944560609657
  · exact H2PilotPrimes.p1944568498007
  · exact H2PilotPrimes.p1944586246853
  · exact H2PilotPrimes.p1944631605383
  · exact H2PilotPrimes.p1944720351863
  · exact H2PilotPrimes.p1944744017933
  · exact H2PilotPrimes.p1944767684147
  · exact H2PilotPrimes.p1944876156137
  · exact H2PilotPrimes.p1944886017377
  · exact H2PilotPrimes.p1944923490317
  · exact H2PilotPrimes.p1944933351677
  · exact H2PilotPrimes.p1944947157623
  · exact H2PilotPrimes.p1945004354207
  · exact H2PilotPrimes.p1945089164483
  · exact H2PilotPrimes.p1945128611753
  · exact H2PilotPrimes.p1945199617847
  · exact H2PilotPrimes.p1945217369573
  · exact H2PilotPrimes.p1945223286833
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
  change n ∈ [1972479, 1972491, 1972507, 1972530, 1972555, 1972615, 1972662, 1972687, 1972755, 1972759, 1972767, 1972770, 1972782, 1972807, 1972810, 1972834, 1972870, 1972894, 1972906, 1972966, 1972987, 1973014, 1973019, 1973022, 1973031, 1973050, 1973055, 1973067] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1945335716483
  · exact H2PilotPrimes.p1945359386297
  · exact H2PilotPrimes.p1945390946273
  · exact H2PilotPrimes.p1945436314187
  · exact H2PilotPrimes.p1945485627737
  · exact H2PilotPrimes.p1945603982807
  · exact H2PilotPrimes.p1945696696793
  · exact H2PilotPrimes.p1945746013643
  · exact H2PilotPrimes.p1945880158637
  · exact H2PilotPrimes.p1945888049663
  · exact H2PilotPrimes.p1945903831763
  · exact H2PilotPrimes.p1945909750067
  · exact H2PilotPrimes.p1945933423373
  · exact H2PilotPrimes.p1945982743223
  · exact H2PilotPrimes.p1945988661647
  · exact H2PilotPrimes.p1946036009363
  · exact H2PilotPrimes.p1946107032017
  · exact H2PilotPrimes.p1946154381173
  · exact H2PilotPrimes.p1946178055967
  · exact H2PilotPrimes.p1946296432097
  · exact H2PilotPrimes.p1946337864593
  · exact H2PilotPrimes.p1946391135593
  · exact H2PilotPrimes.p1946401000673
  · exact H2PilotPrimes.p1946406919733
  · exact H2PilotPrimes.p1946424676967
  · exact H2PilotPrimes.p1946462164727
  · exact H2PilotPrimes.p1946472029987
  · exact H2PilotPrimes.p1946495706713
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
  change n ∈ [1973110, 1973130, 1973139, 1973175, 1973190, 1973214, 1973215, 1973251, 1973262, 1973271, 1973290, 1973374, 1973419, 1973422, 1973431, 1973439, 1973442, 1973466, 1973511, 1973514, 1973527, 1973530, 1973547, 1973554, 1973574, 1973575, 1973599] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1946580549497
  · exact H2PilotPrimes.p1946620011887
  · exact H2PilotPrimes.p1946637770093
  · exact H2PilotPrimes.p1946708803727
  · exact H2PilotPrimes.p1946738401457
  · exact H2PilotPrimes.p1946785758293
  · exact H2PilotPrimes.p1946787731507
  · exact H2PilotPrimes.p1946858767877
  · exact H2PilotPrimes.p1946880473693
  · exact H2PilotPrimes.p1946898233087
  · exact H2PilotPrimes.p1946935725407
  · exact H2PilotPrimes.p1947101485253
  · exact H2PilotPrimes.p1947190288073
  · exact H2PilotPrimes.p1947196208333
  · exact H2PilotPrimes.p1947213969167
  · exact H2PilotPrimes.p1947229756643
  · exact H2PilotPrimes.p1947235676963
  · exact H2PilotPrimes.p1947283039847
  · exact H2PilotPrimes.p1947371846807
  · exact H2PilotPrimes.p1947377767343
  · exact H2PilotPrimes.p1947403423103
  · exact H2PilotPrimes.p1947409343687
  · exact H2PilotPrimes.p1947442893833
  · exact H2PilotPrimes.p1947456708683
  · exact H2PilotPrimes.p1947496179953
  · exact H2PilotPrimes.p1947498153527
  · exact H2PilotPrimes.p1947545519603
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
 ([1973619, 1973646, 1973682, 1973742, 1973790, 1973802, 1973827, 1973874, 1973911, 1973934, 1973971, 1974022, 1974039, 1974042, 1974082, 1974087, 1974106, 1974174, 1974259, 1974279, 1974355, 1974399, 1974411, 1974514, 1974531, 1974535],[⟨1973620,[1],[2]⟩,
   ⟨1973621,[2],[2]⟩,
   ⟨1973622,[3],[4]⟩,
   ⟨1973646,[0],[4]⟩,
   ⟨1973648,[2],[2]⟩,
   ⟨1973649,[3],[4]⟩,
   ⟨1973650,[4],[4]⟩,
   ⟨1973682,[0],[4]⟩,
   ⟨1973684,[2],[2]⟩,
   ⟨1973685,[3],[4]⟩,
   ⟨1973686,[4],[4]⟩,
   ⟨1973742,[0],[4]⟩,
   ⟨1973744,[2],[2]⟩,
   ⟨1973745,[3],[4]⟩,
   ⟨1973746,[4],[4]⟩,
   ⟨1973790,[0],[4]⟩,
   ⟨1973792,[2],[2]⟩,
   ⟨1973793,[3],[4]⟩,
   ⟨1973794,[4],[4]⟩,
   ⟨1973802,[0],[4]⟩,
   ⟨1973804,[2],[2]⟩,
   ⟨1973805,[3],[4]⟩,
   ⟨1973806,[4],[4]⟩,
   ⟨1973828,[1],[2]⟩,
   ⟨1973829,[2],[4]⟩,
   ⟨1973830,[3],[4]⟩,
   ⟨1973874,[0],[4]⟩,
   ⟨1973876,[2],[2]⟩,
   ⟨1973877,[3],[4]⟩,
   ⟨1973878,[4],[4]⟩,
   ⟨1973912,[1],[2]⟩,
   ⟨1973913,[2],[4]⟩,
   ⟨1973914,[3],[4]⟩,
   ⟨1973934,[0],[4]⟩,
   ⟨1973936,[2],[2]⟩,
   ⟨1973937,[3],[4]⟩,
   ⟨1973938,[4],[4]⟩,
   ⟨1973972,[1],[2]⟩,
   ⟨1973973,[2],[4]⟩,
   ⟨1973974,[3],[4]⟩,
   ⟨1974022,[0],[4]⟩,
   ⟨1974024,[2],[2]⟩,
   ⟨1974040,[1],[2]⟩,
   ⟨1974041,[2],[2]⟩,
   ⟨1974042,[0],[4]⟩,
   ⟨1974044,[2],[2]⟩,
   ⟨1974045,[3],[4]⟩,
   ⟨1974046,[4],[4]⟩,
   ⟨1974082,[0],[4]⟩,
   ⟨1974084,[2],[2]⟩,
   ⟨1974088,[1],[2]⟩,
   ⟨1974089,[2],[2]⟩,
   ⟨1974090,[3],[4]⟩,
   ⟨1974106,[0],[4]⟩,
   ⟨1974108,[2],[2]⟩,
   ⟨1974174,[0],[4]⟩,
   ⟨1974176,[2],[2]⟩,
   ⟨1974177,[3],[4]⟩,
   ⟨1974178,[4],[4]⟩,
   ⟨1974260,[1],[2]⟩,
   ⟨1974261,[2],[4]⟩,
   ⟨1974262,[3],[4]⟩,
   ⟨1974280,[1],[2]⟩,
   ⟨1974281,[2],[2]⟩,
   ⟨1974282,[3],[4]⟩,
   ⟨1974356,[1],[2]⟩,
   ⟨1974357,[2],[4]⟩,
   ⟨1974358,[3],[4]⟩,
   ⟨1974400,[1],[2]⟩,
   ⟨1974401,[2],[2]⟩,
   ⟨1974402,[3],[4]⟩,
   ⟨1974412,[1],[2]⟩,
   ⟨1974413,[2],[2]⟩,
   ⟨1974414,[3],[4]⟩,
   ⟨1974514,[0],[4]⟩,
   ⟨1974516,[2],[2]⟩,
   ⟨1974532,[1],[2]⟩,
   ⟨1974533,[2],[2]⟩,
   ⟨1974534,[3],[4]⟩,
   ⟨1974536,[1],[2]⟩]),
 ([1974535, 1974547, 1974582, 1974595, 1974615, 1974627, 1974639, 1974655, 1974690, 1974735, 1974742, 1974747, 1974771, 1974802, 1974846, 1974847, 1974859, 1974867, 1974870, 1974882, 1974895, 1974910, 1974915, 1974939, 1974951, 1974975, 1974991],[⟨1974537,[2],[4]⟩,
   ⟨1974538,[3],[4]⟩,
   ⟨1974548,[1],[2]⟩,
   ⟨1974549,[2],[4]⟩,
   ⟨1974550,[3],[4]⟩,
   ⟨1974582,[0],[4]⟩,
   ⟨1974584,[2],[2]⟩,
   ⟨1974585,[3],[4]⟩,
   ⟨1974586,[4],[4]⟩,
   ⟨1974596,[1],[2]⟩,
   ⟨1974597,[2],[4]⟩,
   ⟨1974598,[3],[4]⟩,
   ⟨1974616,[1],[2]⟩,
   ⟨1974617,[2],[2]⟩,
   ⟨1974618,[3],[4]⟩,
   ⟨1974628,[1],[2]⟩,
   ⟨1974629,[2],[2]⟩,
   ⟨1974630,[3],[4]⟩,
   ⟨1974640,[1],[2]⟩,
   ⟨1974641,[2],[2]⟩,
   ⟨1974642,[3],[4]⟩,
   ⟨1974656,[1],[2]⟩,
   ⟨1974657,[2],[4]⟩,
   ⟨1974658,[3],[4]⟩,
   ⟨1974690,[0],[4]⟩,
   ⟨1974692,[2],[2]⟩,
   ⟨1974693,[3],[4]⟩,
   ⟨1974694,[4],[4]⟩,
   ⟨1974736,[1],[2]⟩,
   ⟨1974737,[2],[2]⟩,
   ⟨1974738,[3],[4]⟩,
   ⟨1974742,[0],[4]⟩,
   ⟨1974744,[2],[2]⟩,
   ⟨1974748,[1],[2]⟩,
   ⟨1974749,[2],[2]⟩,
   ⟨1974750,[3],[4]⟩,
   ⟨1974772,[1],[2]⟩,
   ⟨1974773,[2],[2]⟩,
   ⟨1974774,[3],[4]⟩,
   ⟨1974802,[0],[4]⟩,
   ⟨1974804,[2],[2]⟩,
   ⟨1974846,[0],[4]⟩,
   ⟨1974848,[1],[2]⟩,
   ⟨1974849,[2],[4]⟩,
   ⟨1974850,[3],[4]⟩,
   ⟨1974852,[5, 6],[6, 7]⟩,
   ⟨1974853,[6, 7],[6, 7]⟩,
   ⟨1974854,[7, 8],[7, 8]⟩,
   ⟨1974860,[1],[2]⟩,
   ⟨1974861,[2],[4]⟩,
   ⟨1974862,[3],[4]⟩,
   ⟨1974868,[1],[2]⟩,
   ⟨1974869,[2],[2]⟩,
   ⟨1974870,[0],[4]⟩,
   ⟨1974872,[2],[2]⟩,
   ⟨1974873,[3],[4]⟩,
   ⟨1974874,[4],[4]⟩,
   ⟨1974882,[0],[4]⟩,
   ⟨1974884,[2],[2]⟩,
   ⟨1974885,[3],[4]⟩,
   ⟨1974886,[4],[4]⟩,
   ⟨1974896,[1],[2]⟩,
   ⟨1974897,[2],[4]⟩,
   ⟨1974898,[3],[4]⟩,
   ⟨1974910,[0],[4]⟩,
   ⟨1974912,[2],[2]⟩,
   ⟨1974916,[1],[2]⟩,
   ⟨1974917,[2],[2]⟩,
   ⟨1974918,[3],[4]⟩,
   ⟨1974940,[1],[2]⟩,
   ⟨1974941,[2],[2]⟩,
   ⟨1974942,[3],[4]⟩,
   ⟨1974952,[1],[2]⟩,
   ⟨1974953,[2],[2]⟩,
   ⟨1974954,[3],[4]⟩,
   ⟨1974976,[1],[2]⟩,
   ⟨1974977,[2],[2]⟩,
   ⟨1974978,[3],[4]⟩,
   ⟨1974992,[1],[2]⟩,
   ⟨1974993,[2],[4]⟩]),
 ([1974991, 1975014, 1975026, 1975035, 1975047, 1975071, 1975102, 1975107, 1975114, 1975150, 1975162, 1975171, 1975195, 1975231, 1975275, 1975282, 1975299, 1975330, 1975335, 1975350, 1975375, 1975386, 1975411, 1975522, 1975530, 1975566, 1975567, 1975587],[⟨1974994,[3],[4]⟩,
   ⟨1975014,[0],[4]⟩,
   ⟨1975016,[2],[2]⟩,
   ⟨1975017,[3],[4]⟩,
   ⟨1975018,[4],[4]⟩,
   ⟨1975026,[0],[4]⟩,
   ⟨1975028,[2],[2]⟩,
   ⟨1975029,[3],[4]⟩,
   ⟨1975030,[4],[4]⟩,
   ⟨1975036,[1],[2]⟩,
   ⟨1975037,[2],[2]⟩,
   ⟨1975038,[3],[4]⟩,
   ⟨1975048,[1],[2]⟩,
   ⟨1975049,[2],[2]⟩,
   ⟨1975050,[3],[4]⟩,
   ⟨1975072,[1],[2]⟩,
   ⟨1975073,[2],[2]⟩,
   ⟨1975074,[3],[4]⟩,
   ⟨1975102,[0],[4]⟩,
   ⟨1975104,[2],[2]⟩,
   ⟨1975108,[1],[2]⟩,
   ⟨1975109,[2],[2]⟩,
   ⟨1975110,[3],[4]⟩,
   ⟨1975114,[0],[4]⟩,
   ⟨1975116,[2],[2]⟩,
   ⟨1975150,[0],[4]⟩,
   ⟨1975152,[2],[2]⟩,
   ⟨1975162,[0],[4]⟩,
   ⟨1975164,[2],[2]⟩,
   ⟨1975172,[1],[2]⟩,
   ⟨1975173,[2],[4]⟩,
   ⟨1975174,[3],[4]⟩,
   ⟨1975196,[1],[2]⟩,
   ⟨1975197,[2],[4]⟩,
   ⟨1975198,[3],[4]⟩,
   ⟨1975232,[1],[2]⟩,
   ⟨1975233,[2],[4]⟩,
   ⟨1975234,[3],[4]⟩,
   ⟨1975276,[1],[2]⟩,
   ⟨1975277,[2],[2]⟩,
   ⟨1975278,[3],[4]⟩,
   ⟨1975282,[0],[4]⟩,
   ⟨1975284,[2],[2]⟩,
   ⟨1975300,[1],[2]⟩,
   ⟨1975301,[2],[2]⟩,
   ⟨1975302,[3],[4]⟩,
   ⟨1975330,[0],[4]⟩,
   ⟨1975332,[2],[2]⟩,
   ⟨1975336,[1],[2]⟩,
   ⟨1975337,[2],[2]⟩,
   ⟨1975338,[3],[4]⟩,
   ⟨1975350,[0],[4]⟩,
   ⟨1975352,[2],[2]⟩,
   ⟨1975353,[3],[4]⟩,
   ⟨1975354,[4],[4]⟩,
   ⟨1975376,[1],[2]⟩,
   ⟨1975377,[2],[4]⟩,
   ⟨1975378,[3],[4]⟩,
   ⟨1975386,[0],[4]⟩,
   ⟨1975388,[2],[2]⟩,
   ⟨1975389,[3],[4]⟩,
   ⟨1975390,[4],[4]⟩,
   ⟨1975412,[1],[2]⟩,
   ⟨1975413,[2],[4]⟩,
   ⟨1975414,[3],[4]⟩,
   ⟨1975522,[0],[4]⟩,
   ⟨1975524,[2],[2]⟩,
   ⟨1975530,[0],[4]⟩,
   ⟨1975532,[2],[2]⟩,
   ⟨1975533,[3],[4]⟩,
   ⟨1975534,[4],[4]⟩,
   ⟨1975566,[0],[4]⟩,
   ⟨1975568,[1],[2]⟩,
   ⟨1975569,[2],[4]⟩,
   ⟨1975570,[3],[4]⟩,
   ⟨1975572,[5, 6],[6, 7]⟩,
   ⟨1975573,[6, 7],[6, 7]⟩,
   ⟨1975574,[7, 8],[7, 8]⟩,
   ⟨1975588,[1],[2]⟩,
   ⟨1975589,[2],[2]⟩]),
 ([1975587, 1975606, 1975611, 1975626, 1975639, 1975659, 1975666, 1975674, 1975690, 1975722, 1975731, 1975750, 1975779, 1975782, 1975791, 1975794, 1975795, 1975842, 1975846, 1975870, 1975879, 1975951, 1976034, 1976115, 1976122, 1976146, 1976155, 1976214, 1976215],[⟨1975590,[3],[4]⟩,
   ⟨1975606,[0],[4]⟩,
   ⟨1975608,[2],[2]⟩,
   ⟨1975612,[1],[2]⟩,
   ⟨1975613,[2],[2]⟩,
   ⟨1975614,[3],[4]⟩,
   ⟨1975626,[0],[4]⟩,
   ⟨1975628,[2],[2]⟩,
   ⟨1975629,[3],[4]⟩,
   ⟨1975630,[4],[4]⟩,
   ⟨1975640,[1],[2]⟩,
   ⟨1975641,[2],[4]⟩,
   ⟨1975642,[3],[4]⟩,
   ⟨1975660,[1],[2]⟩,
   ⟨1975661,[2],[2]⟩,
   ⟨1975662,[3],[4]⟩,
   ⟨1975666,[0],[4]⟩,
   ⟨1975668,[2],[2]⟩,
   ⟨1975674,[0],[4]⟩,
   ⟨1975676,[2],[2]⟩,
   ⟨1975677,[3],[4]⟩,
   ⟨1975678,[4],[4]⟩,
   ⟨1975690,[0],[4]⟩,
   ⟨1975692,[2],[2]⟩,
   ⟨1975722,[0],[4]⟩,
   ⟨1975724,[2],[2]⟩,
   ⟨1975725,[3],[4]⟩,
   ⟨1975726,[4],[4]⟩,
   ⟨1975732,[1],[2]⟩,
   ⟨1975733,[2],[2]⟩,
   ⟨1975734,[3],[4]⟩,
   ⟨1975750,[0],[4]⟩,
   ⟨1975752,[2],[2]⟩,
   ⟨1975780,[1],[2]⟩,
   ⟨1975781,[2],[2]⟩,
   ⟨1975782,[0],[4]⟩,
   ⟨1975784,[2],[2]⟩,
   ⟨1975785,[3],[4]⟩,
   ⟨1975786,[4],[4]⟩,
   ⟨1975792,[1],[2]⟩,
   ⟨1975793,[2],[2]⟩,
   ⟨1975794,[0],[4]⟩,
   ⟨1975796,[1],[2]⟩,
   ⟨1975797,[2],[4]⟩,
   ⟨1975798,[3],[4]⟩,
   ⟨1975800,[5, 6],[6, 7]⟩,
   ⟨1975801,[6, 7],[6, 7]⟩,
   ⟨1975842,[0],[4]⟩,
   ⟨1975844,[2],[2]⟩,
   ⟨1975845,[3],[4]⟩,
   ⟨1975846,[0],[4]⟩,
   ⟨1975848,[2],[2]⟩,
   ⟨1975849,[3, 7],[6, 7]⟩,
   ⟨1975870,[0],[4]⟩,
   ⟨1975872,[2],[2]⟩,
   ⟨1975880,[1],[2]⟩,
   ⟨1975881,[2],[4]⟩,
   ⟨1975882,[3],[4]⟩,
   ⟨1975952,[1],[2]⟩,
   ⟨1975953,[2],[4]⟩,
   ⟨1975954,[3],[4]⟩,
   ⟨1976034,[0],[4]⟩,
   ⟨1976036,[2],[2]⟩,
   ⟨1976037,[3],[4]⟩,
   ⟨1976038,[4],[4]⟩,
   ⟨1976116,[1],[2]⟩,
   ⟨1976117,[2],[2]⟩,
   ⟨1976118,[3],[4]⟩,
   ⟨1976122,[0],[4]⟩,
   ⟨1976124,[2],[2]⟩,
   ⟨1976146,[0],[4]⟩,
   ⟨1976148,[2],[2]⟩,
   ⟨1976156,[1],[2]⟩,
   ⟨1976157,[2],[4]⟩,
   ⟨1976158,[3],[4]⟩,
   ⟨1976214,[0],[4]⟩,
   ⟨1976216,[1],[2]⟩,
   ⟨1976217,[2],[4]⟩,
   ⟨1976218,[3],[4]⟩,
   ⟨1976220,[5, 6],[6, 7]⟩]),
 ([1976214, 1976215, 1976250, 1976271, 1976274, 1976302, 1976310, 1976319, 1976335, 1976359, 1976367, 1976406, 1976431, 1976455, 1976487, 1976491, 1976506, 1976515, 1976530, 1976539, 1976554, 1976559, 1976571, 1976575, 1976587, 1976610, 1976622, 1976631],[⟨1976221,[6, 7],[6, 7]⟩,
   ⟨1976250,[0],[4]⟩,
   ⟨1976252,[2],[2]⟩,
   ⟨1976253,[3],[4]⟩,
   ⟨1976254,[4],[4]⟩,
   ⟨1976272,[1],[2]⟩,
   ⟨1976273,[2],[2]⟩,
   ⟨1976274,[0],[4]⟩,
   ⟨1976276,[2],[2]⟩,
   ⟨1976277,[3],[4]⟩,
   ⟨1976278,[4],[4]⟩,
   ⟨1976302,[0],[4]⟩,
   ⟨1976304,[2],[2]⟩,
   ⟨1976310,[0],[4]⟩,
   ⟨1976312,[2],[2]⟩,
   ⟨1976313,[3],[4]⟩,
   ⟨1976314,[4],[4]⟩,
   ⟨1976320,[1],[2]⟩,
   ⟨1976321,[2],[2]⟩,
   ⟨1976322,[3],[4]⟩,
   ⟨1976336,[1],[2]⟩,
   ⟨1976337,[2],[4]⟩,
   ⟨1976338,[3],[4]⟩,
   ⟨1976360,[1],[2]⟩,
   ⟨1976361,[2],[4]⟩,
   ⟨1976362,[3],[4]⟩,
   ⟨1976368,[1],[2]⟩,
   ⟨1976369,[2],[2]⟩,
   ⟨1976370,[3],[4]⟩,
   ⟨1976406,[0],[4]⟩,
   ⟨1976408,[2],[2]⟩,
   ⟨1976409,[3],[4]⟩,
   ⟨1976410,[4],[4]⟩,
   ⟨1976432,[1],[2]⟩,
   ⟨1976433,[2],[4]⟩,
   ⟨1976434,[3],[4]⟩,
   ⟨1976456,[1],[2]⟩,
   ⟨1976457,[2],[4]⟩,
   ⟨1976458,[3],[4]⟩,
   ⟨1976488,[1],[2]⟩,
   ⟨1976489,[2],[2]⟩,
   ⟨1976490,[3],[4]⟩,
   ⟨1976492,[1],[2]⟩,
   ⟨1976493,[2],[4]⟩,
   ⟨1976494,[3],[4]⟩,
   ⟨1976506,[0],[4]⟩,
   ⟨1976508,[2],[2]⟩,
   ⟨1976516,[1],[2]⟩,
   ⟨1976517,[2],[4]⟩,
   ⟨1976518,[3],[4]⟩,
   ⟨1976530,[0],[4]⟩,
   ⟨1976532,[2],[2]⟩,
   ⟨1976540,[1],[2]⟩,
   ⟨1976541,[2],[4]⟩,
   ⟨1976542,[3],[4]⟩,
   ⟨1976554,[0],[4]⟩,
   ⟨1976556,[2],[2]⟩,
   ⟨1976560,[1],[2]⟩,
   ⟨1976561,[2],[2]⟩,
   ⟨1976562,[3],[4]⟩,
   ⟨1976572,[1],[2]⟩,
   ⟨1976573,[2],[2]⟩,
   ⟨1976574,[3],[4]⟩,
   ⟨1976576,[1],[2]⟩,
   ⟨1976577,[2],[4]⟩,
   ⟨1976578,[3],[4]⟩,
   ⟨1976588,[1],[2]⟩,
   ⟨1976589,[2],[4]⟩,
   ⟨1976590,[3],[4]⟩,
   ⟨1976610,[0],[4]⟩,
   ⟨1976612,[2],[2]⟩,
   ⟨1976613,[3],[4]⟩,
   ⟨1976614,[4],[4]⟩,
   ⟨1976622,[0],[4]⟩,
   ⟨1976624,[2],[2]⟩,
   ⟨1976625,[3],[4]⟩,
   ⟨1976626,[4],[4]⟩,
   ⟨1976632,[1],[2]⟩,
   ⟨1976633,[2],[2]⟩,
   ⟨1976634,[3],[4]⟩]),
 ([1976635, 1976686, 1976691, 1976694, 1976722, 1976779, 1976859, 1976871, 1976914, 1976935, 1976962, 1976967, 1976991, 1977015, 1977022, 1977030, 1977082, 1977102, 1977139, 1977154, 1977190, 1977210, 1977211, 1977262, 1977274, 1977319, 1977351, 1977354, 1977366],[⟨1976636,[1],[2]⟩,
   ⟨1976637,[2],[4]⟩,
   ⟨1976638,[3],[4]⟩,
   ⟨1976686,[0],[4]⟩,
   ⟨1976688,[2],[2]⟩,
   ⟨1976692,[1],[2]⟩,
   ⟨1976693,[2],[2]⟩,
   ⟨1976694,[0],[4]⟩,
   ⟨1976696,[2],[2]⟩,
   ⟨1976697,[3],[4]⟩,
   ⟨1976698,[4],[4]⟩,
   ⟨1976722,[0],[4]⟩,
   ⟨1976724,[2],[2]⟩,
   ⟨1976780,[1],[2]⟩,
   ⟨1976781,[2],[4]⟩,
   ⟨1976782,[3],[4]⟩,
   ⟨1976860,[1],[2]⟩,
   ⟨1976861,[2],[2]⟩,
   ⟨1976862,[3],[4]⟩,
   ⟨1976872,[1],[2]⟩,
   ⟨1976873,[2],[2]⟩,
   ⟨1976874,[3],[4]⟩,
   ⟨1976914,[0],[4]⟩,
   ⟨1976916,[2],[2]⟩,
   ⟨1976936,[1],[2]⟩,
   ⟨1976937,[2],[4]⟩,
   ⟨1976938,[3],[4]⟩,
   ⟨1976962,[0],[4]⟩,
   ⟨1976964,[2],[2]⟩,
   ⟨1976968,[1],[2]⟩,
   ⟨1976969,[2],[2]⟩,
   ⟨1976970,[3],[4]⟩,
   ⟨1976992,[1],[2]⟩,
   ⟨1976993,[2],[2]⟩,
   ⟨1976994,[3],[4]⟩,
   ⟨1977016,[1],[2]⟩,
   ⟨1977017,[2],[2]⟩,
   ⟨1977018,[3],[4]⟩,
   ⟨1977022,[0],[4]⟩,
   ⟨1977024,[2],[2]⟩,
   ⟨1977030,[0],[4]⟩,
   ⟨1977032,[2],[2]⟩,
   ⟨1977033,[3],[4]⟩,
   ⟨1977034,[4],[4]⟩,
   ⟨1977082,[0],[4]⟩,
   ⟨1977084,[2],[2]⟩,
   ⟨1977102,[0],[4]⟩,
   ⟨1977104,[2],[2]⟩,
   ⟨1977105,[3],[4]⟩,
   ⟨1977106,[4],[4]⟩,
   ⟨1977140,[1],[2]⟩,
   ⟨1977141,[2],[4]⟩,
   ⟨1977142,[3],[4]⟩,
   ⟨1977154,[0],[4]⟩,
   ⟨1977156,[2],[2]⟩,
   ⟨1977190,[0],[4]⟩,
   ⟨1977192,[2],[2]⟩,
   ⟨1977210,[0],[4]⟩,
   ⟨1977212,[1],[2]⟩,
   ⟨1977213,[2],[4]⟩,
   ⟨1977214,[3],[4]⟩,
   ⟨1977216,[5, 6],[6, 7]⟩,
   ⟨1977217,[6, 7],[6, 7]⟩,
   ⟨1977218,[7, 8],[7, 8]⟩,
   ⟨1977262,[0],[4]⟩,
   ⟨1977264,[2],[2]⟩,
   ⟨1977274,[0],[4]⟩,
   ⟨1977276,[2],[2]⟩,
   ⟨1977320,[1],[2]⟩,
   ⟨1977321,[2],[4]⟩,
   ⟨1977322,[3],[4]⟩,
   ⟨1977352,[1],[2]⟩,
   ⟨1977353,[2],[2]⟩,
   ⟨1977354,[0],[4]⟩,
   ⟨1977356,[2],[2]⟩,
   ⟨1977357,[3],[4]⟩,
   ⟨1977358,[4],[4]⟩,
   ⟨1977366,[0],[4]⟩,
   ⟨1977368,[2],[2]⟩,
   ⟨1977369,[3],[4]⟩]),
 ([1977366, 1977390, 1977402, 1977427, 1977439, 1977462, 1977471, 1977519, 1977522, 1977546, 1977579, 1977627, 1977630, 1977634, 1977670, 1977687, 1977706, 1977711, 1977714, 1977750, 1977762, 1977766, 1977790, 1977811, 1977867, 1977870, 1977874],[⟨1977370,[4],[4]⟩,
   ⟨1977390,[0],[4]⟩,
   ⟨1977392,[2],[2]⟩,
   ⟨1977393,[3],[4]⟩,
   ⟨1977394,[4],[4]⟩,
   ⟨1977402,[0],[4]⟩,
   ⟨1977404,[2],[2]⟩,
   ⟨1977405,[3],[4]⟩,
   ⟨1977406,[4],[4]⟩,
   ⟨1977428,[1],[2]⟩,
   ⟨1977429,[2],[4]⟩,
   ⟨1977430,[3],[4]⟩,
   ⟨1977440,[1],[2]⟩,
   ⟨1977441,[2],[4]⟩,
   ⟨1977442,[3],[4]⟩,
   ⟨1977462,[0],[4]⟩,
   ⟨1977464,[2],[2]⟩,
   ⟨1977465,[3],[4]⟩,
   ⟨1977466,[4],[4]⟩,
   ⟨1977472,[1],[2]⟩,
   ⟨1977473,[2],[2]⟩,
   ⟨1977474,[3],[4]⟩,
   ⟨1977520,[1],[2]⟩,
   ⟨1977521,[2],[2]⟩,
   ⟨1977522,[0],[4]⟩,
   ⟨1977524,[2],[2]⟩,
   ⟨1977525,[3],[4]⟩,
   ⟨1977526,[4],[4]⟩,
   ⟨1977546,[0],[4]⟩,
   ⟨1977548,[2],[2]⟩,
   ⟨1977549,[3],[4]⟩,
   ⟨1977550,[4],[4]⟩,
   ⟨1977580,[1],[2]⟩,
   ⟨1977581,[2],[2]⟩,
   ⟨1977582,[3],[4]⟩,
   ⟨1977628,[1],[2]⟩,
   ⟨1977629,[2],[2]⟩,
   ⟨1977630,[0],[4]⟩,
   ⟨1977632,[2],[2]⟩,
   ⟨1977633,[3],[4]⟩,
   ⟨1977634,[0],[4]⟩,
   ⟨1977636,[2],[2]⟩,
   ⟨1977637,[3, 7],[6, 7]⟩,
   ⟨1977638,[4, 8],[7, 8]⟩,
   ⟨1977670,[0],[4]⟩,
   ⟨1977672,[2],[2]⟩,
   ⟨1977688,[1],[2]⟩,
   ⟨1977689,[2],[2]⟩,
   ⟨1977690,[3],[4]⟩,
   ⟨1977706,[0],[4]⟩,
   ⟨1977708,[2],[2]⟩,
   ⟨1977712,[1],[2]⟩,
   ⟨1977713,[2],[2]⟩,
   ⟨1977714,[0],[4]⟩,
   ⟨1977716,[2],[2]⟩,
   ⟨1977717,[3],[4]⟩,
   ⟨1977718,[4],[4]⟩,
   ⟨1977750,[0],[4]⟩,
   ⟨1977752,[2],[2]⟩,
   ⟨1977753,[3],[4]⟩,
   ⟨1977754,[4],[4]⟩,
   ⟨1977762,[0],[4]⟩,
   ⟨1977764,[2],[2]⟩,
   ⟨1977765,[3],[4]⟩,
   ⟨1977766,[0],[4]⟩,
   ⟨1977768,[2],[2]⟩,
   ⟨1977769,[3, 7],[6, 7]⟩,
   ⟨1977790,[0],[4]⟩,
   ⟨1977792,[2],[2]⟩,
   ⟨1977812,[1],[2]⟩,
   ⟨1977813,[2],[4]⟩,
   ⟨1977814,[3],[4]⟩,
   ⟨1977868,[1],[2]⟩,
   ⟨1977869,[2],[2]⟩,
   ⟨1977870,[0],[4]⟩,
   ⟨1977872,[2],[2]⟩,
   ⟨1977873,[3],[4]⟩,
   ⟨1977874,[0],[4]⟩,
   ⟨1977876,[2],[2]⟩,
   ⟨1977877,[3, 7],[6, 7]⟩]),
 ([1977870, 1977874, 1977882, 1977946, 1977954, 1978039, 1978090, 1978147, 1978150, 1978206, 1978242, 1978266, 1978290, 1978350, 1978351, 1978399, 1978414, 1978471, 1978507, 1978510, 1978515, 1978587, 1978590, 1978626, 1978635, 1978647, 1978662],[⟨1977878,[4, 8],[7, 8]⟩,
   ⟨1977882,[0],[4]⟩,
   ⟨1977884,[2],[2]⟩,
   ⟨1977885,[3],[4]⟩,
   ⟨1977886,[4],[4]⟩,
   ⟨1977946,[0],[4]⟩,
   ⟨1977948,[2],[2]⟩,
   ⟨1977954,[0],[4]⟩,
   ⟨1977956,[2],[2]⟩,
   ⟨1977957,[3],[4]⟩,
   ⟨1977958,[4],[4]⟩,
   ⟨1978040,[1],[2]⟩,
   ⟨1978041,[2],[4]⟩,
   ⟨1978042,[3],[4]⟩,
   ⟨1978090,[0],[4]⟩,
   ⟨1978092,[2],[2]⟩,
   ⟨1978148,[1],[2]⟩,
   ⟨1978149,[2],[4]⟩,
   ⟨1978150,[0],[4]⟩,
   ⟨1978152,[2],[2]⟩,
   ⟨1978153,[3, 6],[6, 7]⟩,
   ⟨1978154,[4, 7],[7, 8]⟩,
   ⟨1978206,[0],[4]⟩,
   ⟨1978208,[2],[2]⟩,
   ⟨1978209,[3],[4]⟩,
   ⟨1978210,[4],[4]⟩,
   ⟨1978242,[0],[4]⟩,
   ⟨1978244,[2],[2]⟩,
   ⟨1978245,[3],[4]⟩,
   ⟨1978246,[4],[4]⟩,
   ⟨1978266,[0],[4]⟩,
   ⟨1978268,[2],[2]⟩,
   ⟨1978269,[3],[4]⟩,
   ⟨1978270,[4],[4]⟩,
   ⟨1978290,[0],[4]⟩,
   ⟨1978292,[2],[2]⟩,
   ⟨1978293,[3],[4]⟩,
   ⟨1978294,[4],[4]⟩,
   ⟨1978350,[0],[4]⟩,
   ⟨1978352,[1],[2]⟩,
   ⟨1978353,[2],[4]⟩,
   ⟨1978354,[3],[4]⟩,
   ⟨1978356,[5, 6],[6, 7]⟩,
   ⟨1978357,[6, 7],[6, 7]⟩,
   ⟨1978358,[7, 8],[7, 8]⟩,
   ⟨1978400,[1],[2]⟩,
   ⟨1978401,[2],[4]⟩,
   ⟨1978402,[3],[4]⟩,
   ⟨1978414,[0],[4]⟩,
   ⟨1978416,[2],[2]⟩,
   ⟨1978472,[1],[2]⟩,
   ⟨1978473,[2],[4]⟩,
   ⟨1978474,[3],[4]⟩,
   ⟨1978508,[1],[2]⟩,
   ⟨1978509,[2],[4]⟩,
   ⟨1978510,[0],[4]⟩,
   ⟨1978512,[2],[2]⟩,
   ⟨1978513,[3, 6],[6, 7]⟩,
   ⟨1978514,[4, 7],[7, 8]⟩,
   ⟨1978516,[1],[2]⟩,
   ⟨1978517,[2],[2]⟩,
   ⟨1978518,[3],[4]⟩,
   ⟨1978588,[1],[2]⟩,
   ⟨1978589,[2],[2]⟩,
   ⟨1978590,[0],[4]⟩,
   ⟨1978592,[2],[2]⟩,
   ⟨1978593,[3],[4]⟩,
   ⟨1978594,[4],[4]⟩,
   ⟨1978626,[0],[4]⟩,
   ⟨1978628,[2],[2]⟩,
   ⟨1978629,[3],[4]⟩,
   ⟨1978630,[4],[4]⟩,
   ⟨1978636,[1],[2]⟩,
   ⟨1978637,[2],[2]⟩,
   ⟨1978638,[3],[4]⟩,
   ⟨1978648,[1],[2]⟩,
   ⟨1978649,[2],[2]⟩,
   ⟨1978650,[3],[4]⟩,
   ⟨1978662,[0],[4]⟩,
   ⟨1978664,[2],[2]⟩]),
 ([1978662, 1978702, 1978714, 1978719, 1978722, 1978759, 1978762, 1978770, 1978771, 1978786, 1978807, 1978827, 1978834, 1978839, 1978875, 1978890, 1978906, 1978911, 1978962, 1978971, 1978974, 1979007, 1979022, 1979034, 1979055, 1979142, 1979175],[⟨1978665,[3],[4]⟩,
   ⟨1978666,[4],[4]⟩,
   ⟨1978702,[0],[4]⟩,
   ⟨1978704,[2],[2]⟩,
   ⟨1978714,[0],[4]⟩,
   ⟨1978716,[2],[2]⟩,
   ⟨1978720,[1],[2]⟩,
   ⟨1978721,[2],[2]⟩,
   ⟨1978722,[0],[4]⟩,
   ⟨1978724,[2],[2]⟩,
   ⟨1978725,[3],[4]⟩,
   ⟨1978726,[4],[4]⟩,
   ⟨1978760,[1],[2]⟩,
   ⟨1978761,[2],[4]⟩,
   ⟨1978762,[0],[4]⟩,
   ⟨1978764,[2],[2]⟩,
   ⟨1978765,[3, 6],[6, 7]⟩,
   ⟨1978770,[0],[4]⟩,
   ⟨1978772,[1],[2]⟩,
   ⟨1978773,[2],[4]⟩,
   ⟨1978774,[3],[4]⟩,
   ⟨1978776,[5, 6],[6, 7]⟩,
   ⟨1978777,[6, 7],[6, 7]⟩,
   ⟨1978778,[7, 8],[7, 8]⟩,
   ⟨1978786,[0],[4]⟩,
   ⟨1978788,[2],[2]⟩,
   ⟨1978808,[1],[2]⟩,
   ⟨1978809,[2],[4]⟩,
   ⟨1978810,[3],[4]⟩,
   ⟨1978828,[1],[2]⟩,
   ⟨1978829,[2],[2]⟩,
   ⟨1978830,[3],[4]⟩,
   ⟨1978834,[0],[4]⟩,
   ⟨1978836,[2],[2]⟩,
   ⟨1978840,[1],[2]⟩,
   ⟨1978841,[2],[2]⟩,
   ⟨1978842,[3],[4]⟩,
   ⟨1978876,[1],[2]⟩,
   ⟨1978877,[2],[2]⟩,
   ⟨1978878,[3],[4]⟩,
   ⟨1978890,[0],[4]⟩,
   ⟨1978892,[2],[2]⟩,
   ⟨1978893,[3],[4]⟩,
   ⟨1978894,[4],[4]⟩,
   ⟨1978906,[0],[4]⟩,
   ⟨1978908,[2],[2]⟩,
   ⟨1978912,[1],[2]⟩,
   ⟨1978913,[2],[2]⟩,
   ⟨1978914,[3],[4]⟩,
   ⟨1978962,[0],[4]⟩,
   ⟨1978964,[2],[2]⟩,
   ⟨1978965,[3],[4]⟩,
   ⟨1978966,[4],[4]⟩,
   ⟨1978972,[1],[2]⟩,
   ⟨1978973,[2],[2]⟩,
   ⟨1978974,[0],[4]⟩,
   ⟨1978976,[2],[2]⟩,
   ⟨1978977,[3],[4]⟩,
   ⟨1978978,[4],[4]⟩,
   ⟨1979008,[1],[2]⟩,
   ⟨1979009,[2],[2]⟩,
   ⟨1979010,[3],[4]⟩,
   ⟨1979022,[0],[4]⟩,
   ⟨1979024,[2],[2]⟩,
   ⟨1979025,[3],[4]⟩,
   ⟨1979026,[4],[4]⟩,
   ⟨1979034,[0],[4]⟩,
   ⟨1979036,[2],[2]⟩,
   ⟨1979037,[3],[4]⟩,
   ⟨1979038,[4],[4]⟩,
   ⟨1979056,[1],[2]⟩,
   ⟨1979057,[2],[2]⟩,
   ⟨1979058,[3],[4]⟩,
   ⟨1979142,[0],[4]⟩,
   ⟨1979144,[2],[2]⟩,
   ⟨1979145,[3],[4]⟩,
   ⟨1979146,[4],[4]⟩,
   ⟨1979176,[1],[2]⟩,
   ⟨1979177,[2],[2]⟩,
   ⟨1979178,[3],[4]⟩]),
 ([1979211, 1979215, 1979235, 1979262, 1979286, 1979287, 1979331, 1979347, 1979362, 1979422, 1979434, 1979439, 1979451, 1979514, 1979551, 1979607, 1979646, 1979667, 1979682, 1979706, 1979731, 1979734, 1979746, 1979770, 1979782, 1979814, 1979839],[⟨1979212,[1],[2]⟩,
   ⟨1979213,[2],[2]⟩,
   ⟨1979214,[3],[4]⟩,
   ⟨1979216,[1],[2]⟩,
   ⟨1979217,[2],[4]⟩,
   ⟨1979218,[3],[4]⟩,
   ⟨1979236,[1],[2]⟩,
   ⟨1979237,[2],[2]⟩,
   ⟨1979238,[3],[4]⟩,
   ⟨1979262,[0],[4]⟩,
   ⟨1979264,[2],[2]⟩,
   ⟨1979265,[3],[4]⟩,
   ⟨1979266,[4],[4]⟩,
   ⟨1979286,[0],[4]⟩,
   ⟨1979288,[1],[2]⟩,
   ⟨1979289,[2],[4]⟩,
   ⟨1979290,[3],[4]⟩,
   ⟨1979292,[5, 6],[6, 7]⟩,
   ⟨1979293,[6, 7],[6, 7]⟩,
   ⟨1979294,[7, 8],[7, 8]⟩,
   ⟨1979332,[1],[2]⟩,
   ⟨1979333,[2],[2]⟩,
   ⟨1979334,[3],[4]⟩,
   ⟨1979348,[1],[2]⟩,
   ⟨1979349,[2],[4]⟩,
   ⟨1979350,[3],[4]⟩,
   ⟨1979362,[0],[4]⟩,
   ⟨1979364,[2],[2]⟩,
   ⟨1979422,[0],[4]⟩,
   ⟨1979424,[2],[2]⟩,
   ⟨1979434,[0],[4]⟩,
   ⟨1979436,[2],[2]⟩,
   ⟨1979440,[1],[2]⟩,
   ⟨1979441,[2],[2]⟩,
   ⟨1979442,[3],[4]⟩,
   ⟨1979452,[1],[2]⟩,
   ⟨1979453,[2],[2]⟩,
   ⟨1979454,[3],[4]⟩,
   ⟨1979514,[0],[4]⟩,
   ⟨1979516,[2],[2]⟩,
   ⟨1979517,[3],[4]⟩,
   ⟨1979518,[4],[4]⟩,
   ⟨1979552,[1],[2]⟩,
   ⟨1979553,[2],[4]⟩,
   ⟨1979554,[3],[4]⟩,
   ⟨1979608,[1],[2]⟩,
   ⟨1979609,[2],[2]⟩,
   ⟨1979610,[3],[4]⟩,
   ⟨1979646,[0],[4]⟩,
   ⟨1979648,[2],[2]⟩,
   ⟨1979649,[3],[4]⟩,
   ⟨1979650,[4],[4]⟩,
   ⟨1979668,[1],[2]⟩,
   ⟨1979669,[2],[2]⟩,
   ⟨1979670,[3],[4]⟩,
   ⟨1979682,[0],[4]⟩,
   ⟨1979684,[2],[2]⟩,
   ⟨1979685,[3],[4]⟩,
   ⟨1979686,[4],[4]⟩,
   ⟨1979706,[0],[4]⟩,
   ⟨1979708,[2],[2]⟩,
   ⟨1979709,[3],[4]⟩,
   ⟨1979710,[4],[4]⟩,
   ⟨1979732,[1],[2]⟩,
   ⟨1979733,[2],[4]⟩,
   ⟨1979734,[0],[4]⟩,
   ⟨1979736,[2],[2]⟩,
   ⟨1979737,[3, 6],[6, 7]⟩,
   ⟨1979738,[4, 7],[7, 8]⟩,
   ⟨1979746,[0],[4]⟩,
   ⟨1979748,[2],[2]⟩,
   ⟨1979770,[0],[4]⟩,
   ⟨1979772,[2],[2]⟩,
   ⟨1979782,[0],[4]⟩,
   ⟨1979784,[2],[2]⟩,
   ⟨1979814,[0],[4]⟩,
   ⟨1979816,[2],[2]⟩,
   ⟨1979817,[3],[4]⟩,
   ⟨1979818,[4],[4]⟩,
   ⟨1979840,[1],[2]⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap0 : ∀ n ∈ (packed[0]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1973619, 1973646, 1973682, 1973742, 1973790, 1973802, 1973827, 1973874, 1973911, 1973934, 1973971, 1974022, 1974039, 1974042, 1974082, 1974087, 1974106, 1974174, 1974259, 1974279, 1974355, 1974399, 1974411, 1974514, 1974531, 1974535] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1947584991773
  · exact H2PilotPrimes.p1947638279837
  · exact H2PilotPrimes.p1947709331723
  · exact H2PilotPrimes.p1947827754413
  · exact H2PilotPrimes.p1947922495157
  · exact H2PilotPrimes.p1947946180703
  · exact H2PilotPrimes.p1947995526053
  · exact H2PilotPrimes.p1948088297003
  · exact H2PilotPrimes.p1948161331007
  · exact H2PilotPrimes.p1948206731213
  · exact H2PilotPrimes.p1948279767437
  · exact H2PilotPrimes.p1948380441233
  · exact H2PilotPrimes.p1948413999743
  · exact H2PilotPrimes.p1948419921863
  · exact H2PilotPrimes.p1948498884323
  · exact H2PilotPrimes.p1948508754743
  · exact H2PilotPrimes.p1948546262567
  · exact H2PilotPrimes.p1948680504053
  · exact H2PilotPrimes.p1948848312413
  · exact H2PilotPrimes.p1948887797783
  · exact H2PilotPrimes.p1949037845837
  · exact H2PilotPrimes.p1949124718403
  · exact H2PilotPrimes.p1949148411257
  · exact H2PilotPrimes.p1949351780843
  · exact H2PilotPrimes.p1949385347717
  · exact H2PilotPrimes.p1949393245847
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
  change n ∈ [1974535, 1974547, 1974582, 1974595, 1974615, 1974627, 1974639, 1974655, 1974690, 1974735, 1974742, 1974747, 1974771, 1974802, 1974846, 1974847, 1974859, 1974867, 1974870, 1974882, 1974895, 1974910, 1974915, 1974939, 1974951, 1974975, 1974991] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1949393245847
  · exact H2PilotPrimes.p1949416940333
  · exact H2PilotPrimes.p1949486050073
  · exact H2PilotPrimes.p1949511719717
  · exact H2PilotPrimes.p1949551211807
  · exact H2PilotPrimes.p1949574907253
  · exact H2PilotPrimes.p1949598602843
  · exact H2PilotPrimes.p1949630197187
  · exact H2PilotPrimes.p1949699310707
  · exact H2PilotPrimes.p1949788172747
  · exact H2PilotPrimes.p1949801995913
  · exact H2PilotPrimes.p1949811869633
  · exact H2PilotPrimes.p1949859263837
  · exact H2PilotPrimes.p1949920482203
  · exact H2PilotPrimes.p1950007374437
  · exact H2PilotPrimes.p1950009349283
  · exact H2PilotPrimes.p1950033047513
  · exact H2PilotPrimes.p1950048846413
  · exact H2PilotPrimes.p1950054771017
  · exact H2PilotPrimes.p1950078469523
  · exact H2PilotPrimes.p1950104143067
  · exact H2PilotPrimes.p1950133766597
  · exact H2PilotPrimes.p1950143641157
  · exact H2PilotPrimes.p1950191039393
  · exact H2PilotPrimes.p1950214738727
  · exact H2PilotPrimes.p1950262137827
  · exact H2PilotPrimes.p1950293737547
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
  change n ∈ [1974991, 1975014, 1975026, 1975035, 1975047, 1975071, 1975102, 1975107, 1975114, 1975150, 1975162, 1975171, 1975195, 1975231, 1975275, 1975282, 1975299, 1975330, 1975335, 1975350, 1975375, 1975386, 1975411, 1975522, 1975530, 1975566, 1975567, 1975587] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1950293737547
  · exact H2PilotPrimes.p1950339162593
  · exact H2PilotPrimes.p1950362862827
  · exact H2PilotPrimes.p1950380638097
  · exact H2PilotPrimes.p1950404338583
  · exact H2PilotPrimes.p1950451739987
  · exact H2PilotPrimes.p1950512967653
  · exact H2PilotPrimes.p1950522843173
  · exact H2PilotPrimes.p1950536668943
  · exact H2PilotPrimes.p1950607773677
  · exact H2PilotPrimes.p1950631475543
  · exact H2PilotPrimes.p1950649252037
  · exact H2PilotPrimes.p1950696656417
  · exact H2PilotPrimes.p1950767764067
  · exact H2PilotPrimes.p1950854675177
  · exact H2PilotPrimes.p1950868502123
  · exact H2PilotPrimes.p1950902082053
  · exact H2PilotPrimes.p1950963316787
  · exact H2PilotPrimes.p1950973193447
  · exact H2PilotPrimes.p1951002823577
  · exact H2PilotPrimes.p1951052207627
  · exact H2PilotPrimes.p1951073936807
  · exact H2PilotPrimes.p1951123321757
  · exact H2PilotPrimes.p1951342598483
  · exact H2PilotPrimes.p1951358402687
  · exact H2PilotPrimes.p1951429522397
  · exact H2PilotPrimes.p1951431497963
  · exact H2PilotPrimes.p1951471009493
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
  change n ∈ [1975587, 1975606, 1975611, 1975626, 1975639, 1975659, 1975666, 1975674, 1975690, 1975722, 1975731, 1975750, 1975779, 1975782, 1975791, 1975794, 1975795, 1975842, 1975846, 1975870, 1975879, 1975951, 1976034, 1976115, 1976122, 1976146, 1976155, 1976214, 1976215] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1951471009493
  · exact H2PilotPrimes.p1951508545817
  · exact H2PilotPrimes.p1951518423857
  · exact H2PilotPrimes.p1951548058127
  · exact H2PilotPrimes.p1951573741343
  · exact H2PilotPrimes.p1951613254313
  · exact H2PilotPrimes.p1951627083947
  · exact H2PilotPrimes.p1951642889303
  · exact H2PilotPrimes.p1951674500207
  · exact H2PilotPrimes.p1951737722783
  · exact H2PilotPrimes.p1951755504317
  · exact H2PilotPrimes.p1951793043377
  · exact H2PilotPrimes.p1951850340533
  · exact H2PilotPrimes.p1951856267873
  · exact H2PilotPrimes.p1951874049947
  · exact H2PilotPrimes.p1951879977323
  · exact H2PilotPrimes.p1951881953117
  · exact H2PilotPrimes.p1951974816563
  · exact H2PilotPrimes.p1951982719937
  · exact H2PilotPrimes.p1952030140517
  · exact H2PilotPrimes.p1952047923383
  · exact H2PilotPrimes.p1952190189227
  · exact H2PilotPrimes.p1952354196563
  · exact H2PilotPrimes.p1952514258557
  · exact H2PilotPrimes.p1952528091383
  · exact H2PilotPrimes.p1952575518587
  · exact H2PilotPrimes.p1952593303937
  · exact H2PilotPrimes.p1952709898793
  · exact H2PilotPrimes.p1952711875007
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
  change n ∈ [1976214, 1976215, 1976250, 1976271, 1976274, 1976302, 1976310, 1976319, 1976335, 1976359, 1976367, 1976406, 1976431, 1976455, 1976487, 1976491, 1976506, 1976515, 1976530, 1976539, 1976554, 1976559, 1976571, 1976575, 1976587, 1976610, 1976622, 1976631] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1952709898793
  · exact H2PilotPrimes.p1952711875007
  · exact H2PilotPrimes.p1952781043127
  · exact H2PilotPrimes.p1952822544587
  · exact H2PilotPrimes.p1952828473403
  · exact H2PilotPrimes.p1952883809453
  · exact H2PilotPrimes.p1952899619897
  · exact H2PilotPrimes.p1952917406723
  · exact H2PilotPrimes.p1952949027947
  · exact H2PilotPrimes.p1952996460263
  · exact H2PilotPrimes.p1953012271163
  · exact H2PilotPrimes.p1953089350217
  · exact H2PilotPrimes.p1953138760667
  · exact H2PilotPrimes.p1953186195287
  · exact H2PilotPrimes.p1953249442343
  · exact H2PilotPrimes.p1953257348297
  · exact H2PilotPrimes.p1953286995767
  · exact H2PilotPrimes.p1953304784357
  · exact H2PilotPrimes.p1953334432187
  · exact H2PilotPrimes.p1953352220993
  · exact H2PilotPrimes.p1953381869183
  · exact H2PilotPrimes.p1953391751963
  · exact H2PilotPrimes.p1953415470737
  · exact H2PilotPrimes.p1953423377027
  · exact H2PilotPrimes.p1953447095993
  · exact H2PilotPrimes.p1953492557747
  · exact H2PilotPrimes.p1953516277133
  · exact H2PilotPrimes.p1953534066767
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
  change n ∈ [1976635, 1976686, 1976691, 1976694, 1976722, 1976779, 1976859, 1976871, 1976914, 1976935, 1976962, 1976967, 1976991, 1977015, 1977022, 1977030, 1977082, 1977102, 1977139, 1977154, 1977190, 1977210, 1977211, 1977262, 1977274, 1977319, 1977351, 1977354, 1977366] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1953541973297
  · exact H2PilotPrimes.p1953642782957
  · exact H2PilotPrimes.p1953652666397
  · exact H2PilotPrimes.p1953658596473
  · exact H2PilotPrimes.p1953713944283
  · exact H2PilotPrimes.p1953826619033
  · exact H2PilotPrimes.p1953984764513
  · exact H2PilotPrimes.p1954008486887
  · exact H2PilotPrimes.p1954093493243
  · exact H2PilotPrimes.p1954135008647
  · exact H2PilotPrimes.p1954188386243
  · exact H2PilotPrimes.p1954198271063
  · exact H2PilotPrimes.p1954245718547
  · exact H2PilotPrimes.p1954293166607
  · exact H2PilotPrimes.p1954307005733
  · exact H2PilotPrimes.p1954322821937
  · exact H2PilotPrimes.p1954425628823
  · exact H2PilotPrimes.p1954465170653
  · exact H2PilotPrimes.p1954538324093
  · exact H2PilotPrimes.p1954567981283
  · exact H2PilotPrimes.p1954639159457
  · exact H2PilotPrimes.p1954678703447
  · exact H2PilotPrimes.p1954680680657
  · exact H2PilotPrimes.p1954781519693
  · exact H2PilotPrimes.p1954805246903
  · exact H2PilotPrimes.p1954894225223
  · exact H2PilotPrimes.p1954957499927
  · exact H2PilotPrimes.p1954963431983
  · exact H2PilotPrimes.p1954987160297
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
  change n ∈ [1977366, 1977390, 1977402, 1977427, 1977439, 1977462, 1977471, 1977519, 1977522, 1977546, 1977579, 1977627, 1977630, 1977634, 1977670, 1977687, 1977706, 1977711, 1977714, 1977750, 1977762, 1977766, 1977790, 1977811, 1977867, 1977870, 1977874] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1954987160297
  · exact H2PilotPrimes.p1955034617357
  · exact H2PilotPrimes.p1955058346103
  · exact H2PilotPrimes.p1955107781453
  · exact H2PilotPrimes.p1955131510643
  · exact H2PilotPrimes.p1955176991993
  · exact H2PilotPrimes.p1955194789187
  · exact H2PilotPrimes.p1955289708923
  · exact H2PilotPrimes.p1955295641483
  · exact H2PilotPrimes.p1955343102287
  · exact H2PilotPrimes.p1955408361833
  · exact H2PilotPrimes.p1955503286753
  · exact H2PilotPrimes.p1955509219637
  · exact H2PilotPrimes.p1955517130163
  · exact H2PilotPrimes.p1955588325617
  · exact H2PilotPrimes.p1955621946143
  · exact H2PilotPrimes.p1955659522367
  · exact H2PilotPrimes.p1955669410907
  · exact H2PilotPrimes.p1955675344043
  · exact H2PilotPrimes.p1955746542377
  · exact H2PilotPrimes.p1955770275443
  · exact H2PilotPrimes.p1955778186497
  · exact H2PilotPrimes.p1955825653157
  · exact H2PilotPrimes.p1955867186957
  · exact H2PilotPrimes.p1955977945913
  · exact H2PilotPrimes.p1955983879517
  · exact H2PilotPrimes.p1955991791003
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
  change n ∈ [1977870, 1977874, 1977882, 1977946, 1977954, 1978039, 1978090, 1978147, 1978150, 1978206, 1978242, 1978266, 1978290, 1978350, 1978351, 1978399, 1978414, 1978471, 1978507, 1978510, 1978515, 1978587, 1978590, 1978626, 1978635, 1978647, 1978662] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1955983879517
  · exact H2PilotPrimes.p1955991791003
  · exact H2PilotPrimes.p1956007614023
  · exact H2PilotPrimes.p1956134200487
  · exact H2PilotPrimes.p1956150024083
  · exact H2PilotPrimes.p1956318153743
  · exact H2PilotPrimes.p1956419035007
  · exact H2PilotPrimes.p1956531787733
  · exact H2PilotPrimes.p1956537722177
  · exact H2PilotPrimes.p1956648500117
  · exact H2PilotPrimes.p1956719716163
  · exact H2PilotPrimes.p1956767194247
  · exact H2PilotPrimes.p1956814672907
  · exact H2PilotPrimes.p1956933372077
  · exact H2PilotPrimes.p1956935350427
  · exact H2PilotPrimes.p1957030312403
  · exact H2PilotPrimes.p1957059988493
  · exact H2PilotPrimes.p1957172759687
  · exact H2PilotPrimes.p1957243985273
  · exact H2PilotPrimes.p1957249920797
  · exact H2PilotPrimes.p1957259813357
  · exact H2PilotPrimes.p1957402268993
  · exact H2PilotPrimes.p1957408204757
  · exact H2PilotPrimes.p1957479434627
  · exact H2PilotPrimes.p1957497242297
  · exact H2PilotPrimes.p1957520985983
  · exact H2PilotPrimes.p1957550665793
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
  change n ∈ [1978662, 1978702, 1978714, 1978719, 1978722, 1978759, 1978762, 1978770, 1978771, 1978786, 1978807, 1978827, 1978834, 1978839, 1978875, 1978890, 1978906, 1978911, 1978962, 1978971, 1978974, 1979007, 1979022, 1979034, 1979055, 1979142, 1979175] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1957550665793
  · exact H2PilotPrimes.p1957629813053
  · exact H2PilotPrimes.p1957653557543
  · exact H2PilotPrimes.p1957663451123
  · exact H2PilotPrimes.p1957669387283
  · exact H2PilotPrimes.p1957742600663
  · exact H2PilotPrimes.p1957748536943
  · exact H2PilotPrimes.p1957764367067
  · exact H2PilotPrimes.p1957766345837
  · exact H2PilotPrimes.p1957796027507
  · exact H2PilotPrimes.p1957837582223
  · exact H2PilotPrimes.p1957877158553
  · exact H2PilotPrimes.p1957891010363
  · exact H2PilotPrimes.p1957900904543
  · exact H2PilotPrimes.p1957972143377
  · exact H2PilotPrimes.p1958001826607
  · exact H2PilotPrimes.p1958033488967
  · exact H2PilotPrimes.p1958043383507
  · exact H2PilotPrimes.p1958144309243
  · exact H2PilotPrimes.p1958162119937
  · exact H2PilotPrimes.p1958168056853
  · exact H2PilotPrimes.p1958233363523
  · exact H2PilotPrimes.p1958263048733
  · exact H2PilotPrimes.p1958286797063
  · exact H2PilotPrimes.p1958328356987
  · exact H2PilotPrimes.p1958500538513
  · exact H2PilotPrimes.p1958565850727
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
  change n ∈ [1979211, 1979215, 1979235, 1979262, 1979286, 1979287, 1979331, 1979347, 1979362, 1979422, 1979434, 1979439, 1979451, 1979514, 1979551, 1979607, 1979646, 1979667, 1979682, 1979706, 1979731, 1979734, 1979746, 1979770, 1979782, 1979814, 1979839] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1958637101657
  · exact H2PilotPrimes.p1958645018507
  · exact H2PilotPrimes.p1958684602997
  · exact H2PilotPrimes.p1958738042693
  · exact H2PilotPrimes.p1958785545257
  · exact H2PilotPrimes.p1958787524543
  · exact H2PilotPrimes.p1958874614117
  · exact H2PilotPrimes.p1958906283533
  · exact H2PilotPrimes.p1958935973843
  · exact H2PilotPrimes.p1959054737333
  · exact H2PilotPrimes.p1959078490463
  · exact H2PilotPrimes.p1959088387643
  · exact H2PilotPrimes.p1959112140977
  · exact H2PilotPrimes.p1959236848343
  · exact H2PilotPrimes.p1959310091027
  · exact H2PilotPrimes.p1959420947423
  · exact H2PilotPrimes.p1959498152837
  · exact H2PilotPrimes.p1959539725613
  · exact H2PilotPrimes.p1959569420723
  · exact H2PilotPrimes.p1959616933367
  · exact H2PilotPrimes.p1959666426317
  · exact H2PilotPrimes.p1959672365513
  · exact H2PilotPrimes.p1959696122387
  · exact H2PilotPrimes.p1959743636567
  · exact H2PilotPrimes.p1959767393873
  · exact H2PilotPrimes.p1959830747393
  · exact H2PilotPrimes.p1959880243043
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
namespace H2PilotExtra
open H2Base
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem ex1969096 {v : Nat} (hv : 1969096 ≤ v) (hs : Strict 1969096 v) : False := by
  apply H2Tail60.excludeAnchors (dist := [6, 9, 10]) (lens := [1, 3, 5, 8, 9, 11, 12, 15, 26]) (by decide) hv
  · intro d hd; simp only [List.mem_cons,List.not_mem_nil,or_false] at hd; omega
  · decide +kernel
  · decide +kernel
  · intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
  · intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact H2PilotPrimes.p1938656729507
    · exact H2PilotPrimes.p1938650822243
    · exact H2PilotPrimes.p1938648853157
  · exact hs
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem ex1969097 {v : Nat} (hv : 1969097 ≤ v) (hs : Strict 1969097 v) : False := by
  apply H2Tail60.excludeAnchors (dist := [7, 10, 11]) (lens := [1, 3, 5, 8, 9, 11, 12, 15, 26]) (by decide) hv
  · intro d hd; simp only [List.mem_cons,List.not_mem_nil,or_false] at hd; omega
  · decide +kernel
  · decide +kernel
  · intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
  · intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact H2PilotPrimes.p1938656729507
    · exact H2PilotPrimes.p1938650822243
    · exact H2PilotPrimes.p1938648853157
  · exact hs
private def widths : List Nat := [1969096, 1969097]
private theorem excludes : ∀ u ∈ widths, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  simp only [widths,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl
  · exact ex1969096 hv hs
  · exact ex1969097 hv hs
end H2PilotExtra
namespace H2Pilot
open H2Base H2Record
private def blocks : List (List Nat) := [H2PilotBlock000.blocks.flatten, H2PilotBlock001.blocks.flatten, H2PilotBlock002.blocks.flatten]
private theorem allBlocks : blocks.Forall (fun ws => ∀ u ∈ ws, ∀ v, u ≤ v → Strict u v → False) := ⟨H2PilotBlock000.excludes, H2PilotBlock001.excludes, H2PilotBlock002.excludes⟩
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
private def Covered (u : Nat) : Prop := 1962009 ≤ u ∧ u ≤ 1979840 ∧ (u%4=3 ∨ u ∈ H2Pilot.blocks.flatten ∨ u ∈ H2PilotExtra.widths)
def H1 : Prop :=
  ∀ u v : Nat, 1962008 < u → u ≤ 1979840 → u ≤ v → ¬ Covered u →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (OMA.S_mo_388795.C (u - d + 1) u) (OMA.S_mo_388795.C (v - d + 1) v) < OMA.S_mo_388795.C (u + v - d + 1) (u + v) ∧
      OMA.S_mo_388795.C (u - d + 1) u < OMA.S_mo_388795.C (v + 1) (v + d)) →
    OMA.S_mo_388795.C 1 (u + v) ≤ OMA.S_mo_388795.C 1 u + OMA.S_mo_388795.C 1 v
def H2 : Prop :=
  ∀ u v : Nat, 1979840 < u → u < 2131124 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (OMA.S_mo_388795.C (u - d + 1) u) (OMA.S_mo_388795.C (v - d + 1) v) < OMA.S_mo_388795.C (u + v - d + 1) (u + v) ∧
      OMA.S_mo_388795.C (u - d + 1) u < OMA.S_mo_388795.C (v + 1) (v + d)) →
    OMA.S_mo_388795.C 1 (u + v) ≤ OMA.S_mo_388795.C 1 u + OMA.S_mo_388795.C 1 v
theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro left right u v low high huv wheelU wheelV strict
  classical
  by_cases h : Covered u
  · exact (H2Pilot.excludes h.1 huv strict h.2.2).elim
  · by_cases hlow : u ≤ 1979840
    · exact left u v low hlow huv (fun h => ‹¬ Covered u› h) wheelU wheelV strict
    · exact right u v (by omega) high huv wheelU wheelV strict
end OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
