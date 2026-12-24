import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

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
private theorem p211 : Nat.Prime 211 := by norm_num
private theorem p223 : Nat.Prime 223 := by norm_num
private theorem p227 : Nat.Prime 227 := by norm_num
private theorem p233 : Nat.Prime 233 := by norm_num
private theorem p239 : Nat.Prime 239 := by norm_num
private theorem p251 : Nat.Prime 251 := by norm_num
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p263 : Nat.Prime 263 := by norm_num
private theorem p277 : Nat.Prime 277 := by norm_num
private theorem p281 : Nat.Prime 281 := by norm_num
private theorem p293 : Nat.Prime 293 := by norm_num
private theorem p307 : Nat.Prime 307 := by norm_num
private theorem p311 : Nat.Prime 311 := by norm_num
private theorem p313 : Nat.Prime 313 := by norm_num
private theorem p317 : Nat.Prime 317 := by norm_num
private theorem p337 : Nat.Prime 337 := by norm_num
private theorem p347 : Nat.Prime 347 := by norm_num
private theorem p349 : Nat.Prime 349 := by norm_num
private theorem p359 : Nat.Prime 359 := by norm_num
private theorem p367 : Nat.Prime 367 := by norm_num
private theorem p373 : Nat.Prime 373 := by norm_num
private theorem p379 : Nat.Prime 379 := by norm_num
private theorem p397 : Nat.Prime 397 := by norm_num
private theorem p401 : Nat.Prime 401 := by norm_num
private theorem p409 : Nat.Prime 409 := by norm_num
private theorem p421 : Nat.Prime 421 := by norm_num
private theorem p431 : Nat.Prime 431 := by norm_num
private theorem p433 : Nat.Prime 433 := by norm_num
private theorem p439 : Nat.Prime 439 := by norm_num
private theorem p443 : Nat.Prime 443 := by norm_num
private theorem p449 : Nat.Prime 449 := by norm_num
private theorem p457 : Nat.Prime 457 := by norm_num
private theorem p463 : Nat.Prime 463 := by norm_num
private theorem p467 : Nat.Prime 467 := by norm_num
private theorem p503 : Nat.Prime 503 := by norm_num
private theorem p521 : Nat.Prime 521 := by norm_num
private theorem p541 : Nat.Prime 541 := by norm_num
private theorem p547 : Nat.Prime 547 := by norm_num
private theorem p557 : Nat.Prime 557 := by norm_num
private theorem p569 : Nat.Prime 569 := by norm_num
private theorem p571 : Nat.Prime 571 := by norm_num
private theorem p587 : Nat.Prime 587 := by norm_num
private theorem p593 : Nat.Prime 593 := by norm_num
private theorem p599 : Nat.Prime 599 := by norm_num
private theorem p601 : Nat.Prime 601 := by norm_num
private theorem p641 : Nat.Prime 641 := by norm_num
private theorem p643 : Nat.Prime 643 := by norm_num
private theorem p647 : Nat.Prime 647 := by norm_num
private theorem p653 : Nat.Prime 653 := by norm_num
private theorem p683 : Nat.Prime 683 := by norm_num
private theorem p691 : Nat.Prime 691 := by norm_num
private theorem p701 : Nat.Prime 701 := by norm_num
private theorem p709 : Nat.Prime 709 := by norm_num
private theorem p733 : Nat.Prime 733 := by norm_num
private theorem p761 : Nat.Prime 761 := by norm_num
private theorem p773 : Nat.Prime 773 := by norm_num
private theorem p827 : Nat.Prime 827 := by norm_num
private theorem p839 : Nat.Prime 839 := by norm_num
private theorem p853 : Nat.Prime 853 := by norm_num
private theorem p863 : Nat.Prime 863 := by norm_num
private theorem p877 : Nat.Prime 877 := by norm_num
private theorem p907 : Nat.Prime 907 := by norm_num
private theorem p911 : Nat.Prime 911 := by norm_num
private theorem p919 : Nat.Prime 919 := by norm_num
private theorem p941 : Nat.Prime 941 := by norm_num
private theorem p947 : Nat.Prime 947 := by norm_num
private theorem p967 : Nat.Prime 967 := by norm_num
private theorem p971 : Nat.Prime 971 := by norm_num
private theorem p977 : Nat.Prime 977 := by norm_num
private theorem p1013 : Nat.Prime 1013 := by norm_num
private theorem p1021 : Nat.Prime 1021 := by norm_num
private theorem p1031 : Nat.Prime 1031 := by norm_num
private theorem p1091 : Nat.Prime 1091 := by norm_num
private theorem p1093 : Nat.Prime 1093 := by norm_num
private theorem p1103 : Nat.Prime 1103 := by norm_num
private theorem p1129 : Nat.Prime 1129 := by norm_num
private theorem p1223 : Nat.Prime 1223 := by norm_num
private theorem p1237 : Nat.Prime 1237 := by norm_num
private theorem p1249 : Nat.Prime 1249 := by norm_num
private theorem p1259 : Nat.Prime 1259 := by norm_num
private theorem p1277 : Nat.Prime 1277 := by norm_num
private theorem p1279 : Nat.Prime 1279 := by norm_num
private theorem p1283 : Nat.Prime 1283 := by norm_num
private theorem p1291 : Nat.Prime 1291 := by norm_num
private theorem p1297 : Nat.Prime 1297 := by norm_num
private theorem p1303 : Nat.Prime 1303 := by norm_num
private theorem p1319 : Nat.Prime 1319 := by norm_num
private theorem p1321 : Nat.Prime 1321 := by norm_num
private theorem p1381 : Nat.Prime 1381 := by norm_num
private theorem p1409 : Nat.Prime 1409 := by norm_num
private theorem p1427 : Nat.Prime 1427 := by norm_num
private theorem p1433 : Nat.Prime 1433 := by norm_num
private theorem p1451 : Nat.Prime 1451 := by norm_num
private theorem p1453 : Nat.Prime 1453 := by norm_num
private theorem p1459 : Nat.Prime 1459 := by norm_num
private theorem p1471 : Nat.Prime 1471 := by norm_num
private theorem p1481 : Nat.Prime 1481 := by norm_num
private theorem p1489 : Nat.Prime 1489 := by norm_num
private theorem p1511 : Nat.Prime 1511 := by norm_num
private theorem p1523 : Nat.Prime 1523 := by norm_num
private theorem p1549 : Nat.Prime 1549 := by norm_num
private theorem p1609 : Nat.Prime 1609 := by norm_num
private theorem p1657 : Nat.Prime 1657 := by norm_num
private theorem p1669 : Nat.Prime 1669 := by norm_num
private theorem p1709 : Nat.Prime 1709 := by norm_num
private theorem p1723 : Nat.Prime 1723 := by norm_num
private theorem p1787 : Nat.Prime 1787 := by norm_num
private theorem p1831 : Nat.Prime 1831 := by norm_num
private theorem p1871 : Nat.Prime 1871 := by norm_num
private theorem p1873 : Nat.Prime 1873 := by norm_num
private theorem p1877 : Nat.Prime 1877 := by norm_num
private theorem p1907 : Nat.Prime 1907 := by norm_num
private theorem p1987 : Nat.Prime 1987 := by norm_num
private theorem p2017 : Nat.Prime 2017 := by norm_num
private theorem p2027 : Nat.Prime 2027 := by norm_num
private theorem p2053 : Nat.Prime 2053 := by norm_num
private theorem p2081 : Nat.Prime 2081 := by norm_num
private theorem p2099 : Nat.Prime 2099 := by norm_num
private theorem p2111 : Nat.Prime 2111 := by norm_num
private theorem p2179 : Nat.Prime 2179 := by norm_num
private theorem p2251 : Nat.Prime 2251 := by norm_num
private theorem p2269 : Nat.Prime 2269 := by norm_num
private theorem p2293 : Nat.Prime 2293 := by norm_num
private theorem p2437 : Nat.Prime 2437 := by norm_num
private theorem p2531 : Nat.Prime 2531 := by norm_num
private theorem p2557 : Nat.Prime 2557 := by norm_num
private theorem p2579 : Nat.Prime 2579 := by norm_num
private theorem p2617 : Nat.Prime 2617 := by norm_num
private theorem p2683 : Nat.Prime 2683 := by norm_num
private theorem p2789 : Nat.Prime 2789 := by norm_num
private theorem p2797 : Nat.Prime 2797 := by norm_num
private theorem p2803 : Nat.Prime 2803 := by norm_num
private theorem p2887 : Nat.Prime 2887 := by norm_num
private theorem p3061 : Nat.Prime 3061 := by norm_num
private theorem p3181 : Nat.Prime 3181 := by norm_num
private theorem p3253 : Nat.Prime 3253 := by norm_num
private theorem p3307 : Nat.Prime 3307 := by norm_num
private theorem p3413 : Nat.Prime 3413 := by norm_num
private theorem p3491 : Nat.Prime 3491 := by norm_num
private theorem p3533 : Nat.Prime 3533 := by norm_num
private theorem p3559 : Nat.Prime 3559 := by norm_num
private theorem p3767 : Nat.Prime 3767 := by norm_num
private theorem p4051 : Nat.Prime 4051 := by norm_num
private theorem p4111 : Nat.Prime 4111 := by norm_num
private theorem p4219 : Nat.Prime 4219 := by norm_num
private theorem p4493 : Nat.Prime 4493 := by norm_num
private theorem p4513 : Nat.Prime 4513 := by norm_num
private theorem p4603 : Nat.Prime 4603 := by norm_num
private theorem p4721 : Nat.Prime 4721 := by norm_num
private theorem p4783 : Nat.Prime 4783 := by norm_num
private theorem p4787 : Nat.Prime 4787 := by norm_num
private theorem p4799 : Nat.Prime 4799 := by norm_num
private theorem p4831 : Nat.Prime 4831 := by norm_num
private theorem p4903 : Nat.Prime 4903 := by norm_num
private theorem p4919 : Nat.Prime 4919 := by norm_num
private theorem p4933 : Nat.Prime 4933 := by norm_num
private theorem p5023 : Nat.Prime 5023 := pockCert 5023 2 [(3,4)] p3 (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 := pockCert 5119 2 [(853,1)] p853 (by decide +kernel)
private theorem p5171 : Nat.Prime 5171 := pockCert 5171 2 [(11,1), (47,1)] ⟨p11, p47⟩ (by decide +kernel)
private theorem p5261 : Nat.Prime 5261 := pockCert 5261 2 [(263,1)] p263 (by decide +kernel)
private theorem p5449 : Nat.Prime 5449 := pockCert 5449 2 [(227,1)] p227 (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 := pockCert 5669 2 [(109,1)] p109 (by decide +kernel)
private theorem p5813 : Nat.Prime 5813 := pockCert 5813 2 [(1453,1)] p1453 (by decide +kernel)
private theorem p5821 : Nat.Prime 5821 := pockCert 5821 2 [(97,1)] p97 (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 := pockCert 5987 2 [(41,1), (73,1)] ⟨p41, p73⟩ (by decide +kernel)
private theorem p6029 : Nat.Prime 6029 := pockCert 6029 2 [(137,1)] p137 (by decide +kernel)
private theorem p6037 : Nat.Prime 6037 := pockCert 6037 2 [(503,1)] p503 (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 := pockCert 6101 2 [(5,2), (61,1)] ⟨p5, p61⟩ (by decide +kernel)
private theorem p6133 : Nat.Prime 6133 := pockCert 6133 2 [(7,1), (73,1)] ⟨p7, p73⟩ (by decide +kernel)
private theorem p6451 : Nat.Prime 6451 := pockCert 6451 2 [(5,2), (43,1)] ⟨p5, p43⟩ (by decide +kernel)
private theorem p6469 : Nat.Prime 6469 := pockCert 6469 2 [(7,2), (11,1)] ⟨p7, p11⟩ (by decide +kernel)
private theorem p6481 : Nat.Prime 6481 := pockCert 6481 2 [(3,4)] p3 (by decide +kernel)
private theorem p6827 : Nat.Prime 6827 := pockCert 6827 2 [(3413,1)] p3413 (by decide +kernel)
private theorem p6971 : Nat.Prime 6971 := pockCert 6971 2 [(17,1), (41,1)] ⟨p17, p41⟩ (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 := pockCert 7121 2 [(89,1)] p89 (by decide +kernel)
private theorem p7177 : Nat.Prime 7177 := pockCert 7177 2 [(13,1), (23,1)] ⟨p13, p23⟩ (by decide +kernel)
private theorem p7213 : Nat.Prime 7213 := pockCert 7213 2 [(601,1)] p601 (by decide +kernel)
private theorem p7237 : Nat.Prime 7237 := pockCert 7237 2 [(3,3), (67,1)] ⟨p3, p67⟩ (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 := pockCert 7561 13 [(2,3), (3,3)] ⟨p2, p3⟩ (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 := pockCert 7649 2 [(239,1)] p239 (by decide +kernel)
private theorem p7669 : Nat.Prime 7669 := pockCert 7669 2 [(3,3), (71,1)] ⟨p3, p71⟩ (by decide +kernel)
private theorem p7717 : Nat.Prime 7717 := pockCert 7717 2 [(643,1)] p643 (by decide +kernel)
private theorem p7789 : Nat.Prime 7789 := pockCert 7789 2 [(11,1), (59,1)] ⟨p11, p59⟩ (by decide +kernel)
private theorem p7841 : Nat.Prime 7841 := pockCert 7841 6 [(2,5), (7,2)] ⟨p2, p7⟩ (by decide +kernel)
private theorem p8209 : Nat.Prime 8209 := pockCert 8209 2 [(3,3), (19,1)] ⟨p3, p19⟩ (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 := pockCert 8353 5 [(2,5), (29,1)] ⟨p2, p29⟩ (by decide +kernel)
private theorem p8447 : Nat.Prime 8447 := pockCert 8447 2 [(103,1)] p103 (by decide +kernel)
private theorem p8599 : Nat.Prime 8599 := pockCert 8599 2 [(1433,1)] p1433 (by decide +kernel)
private theorem p8641 : Nat.Prime 8641 := pockCert 8641 14 [(2,6), (3,3)] ⟨p2, p3⟩ (by decide +kernel)
private theorem p8999 : Nat.Prime 8999 := pockCert 8999 2 [(409,1)] p409 (by decide +kernel)
private theorem p9067 : Nat.Prime 9067 := pockCert 9067 2 [(1511,1)] p1511 (by decide +kernel)
private theorem p9091 : Nat.Prime 9091 := pockCert 9091 2 [(101,1)] p101 (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 := pockCert 9173 2 [(2293,1)] p2293 (by decide +kernel)
private theorem p9293 : Nat.Prime 9293 := pockCert 9293 2 [(101,1)] p101 (by decide +kernel)
private theorem p9377 : Nat.Prime 9377 := pockCert 9377 2 [(293,1)] p293 (by decide +kernel)
private theorem p9461 : Nat.Prime 9461 := pockCert 9461 2 [(11,1), (43,1)] ⟨p11, p43⟩ (by decide +kernel)
private theorem p9973 : Nat.Prime 9973 := pockCert 9973 2 [(277,1)] p277 (by decide +kernel)
private theorem p10301 : Nat.Prime 10301 := pockCert 10301 2 [(103,1)] p103 (by decide +kernel)
private theorem p10343 : Nat.Prime 10343 := pockCert 10343 2 [(5171,1)] p5171 (by decide +kernel)
private theorem p10733 : Nat.Prime 10733 := pockCert 10733 2 [(2683,1)] p2683 (by decide +kernel)
private theorem p11197 : Nat.Prime 11197 := pockCert 11197 2 [(311,1)] p311 (by decide +kernel)
private theorem p11353 : Nat.Prime 11353 := pockCert 11353 2 [(11,1), (43,1)] ⟨p11, p43⟩ (by decide +kernel)
private theorem p11597 : Nat.Prime 11597 := pockCert 11597 2 [(223,1)] p223 (by decide +kernel)
private theorem p11701 : Nat.Prime 11701 := pockCert 11701 3 [(5,2), (13,1)] ⟨p5, p13⟩ (by decide +kernel)
private theorem p11731 : Nat.Prime 11731 := pockCert 11731 2 [(17,1), (23,1)] ⟨p17, p23⟩ (by decide +kernel)
private theorem p11801 : Nat.Prime 11801 := pockCert 11801 2 [(5,2), (59,1)] ⟨p5, p59⟩ (by decide +kernel)
private theorem p11981 : Nat.Prime 11981 := pockCert 11981 2 [(599,1)] p599 (by decide +kernel)
private theorem p12203 : Nat.Prime 12203 := pockCert 12203 2 [(6101,1)] p6101 (by decide +kernel)
private theorem p12239 : Nat.Prime 12239 := pockCert 12239 2 [(211,1)] p211 (by decide +kernel)
private theorem p12391 : Nat.Prime 12391 := pockCert 12391 2 [(7,1), (59,1)] ⟨p7, p59⟩ (by decide +kernel)
private theorem p12821 : Nat.Prime 12821 := pockCert 12821 2 [(641,1)] p641 (by decide +kernel)
private theorem p13033 : Nat.Prime 13033 := pockCert 13033 2 [(181,1)] p181 (by decide +kernel)
private theorem p13259 : Nat.Prime 13259 := pockCert 13259 2 [(947,1)] p947 (by decide +kernel)
private theorem p13313 : Nat.Prime 13313 := pockCert 13313 3 [(2,10)] p2 (by decide +kernel)
private theorem p13709 : Nat.Prime 13709 := pockCert 13709 2 [(149,1)] p149 (by decide +kernel)
private theorem p14011 : Nat.Prime 14011 := pockCert 14011 2 [(467,1)] p467 (by decide +kernel)
private theorem p14407 : Nat.Prime 14407 := pockCert 14407 2 [(7,4)] p7 (by decide +kernel)
private theorem p14593 : Nat.Prime 14593 := pockCert 14593 5 [(2,8)] p2 (by decide +kernel)
private theorem p14767 : Nat.Prime 14767 := pockCert 14767 2 [(23,1), (107,1)] ⟨p23, p107⟩ (by decide +kernel)
private theorem p15017 : Nat.Prime 15017 := pockCert 15017 2 [(1877,1)] p1877 (by decide +kernel)
private theorem p15121 : Nat.Prime 15121 := pockCert 15121 11 [(2,4), (3,3)] ⟨p2, p3⟩ (by decide +kernel)
private theorem p15277 : Nat.Prime 15277 := pockCert 15277 2 [(19,1), (67,1)] ⟨p19, p67⟩ (by decide +kernel)
private theorem p15299 : Nat.Prime 15299 := pockCert 15299 2 [(7649,1)] p7649 (by decide +kernel)
private theorem p15313 : Nat.Prime 15313 := pockCert 15313 5 [(2,4), (29,1)] ⟨p2, p29⟩ (by decide +kernel)
private theorem p15569 : Nat.Prime 15569 := pockCert 15569 2 [(139,1)] p139 (by decide +kernel)
private theorem p15733 : Nat.Prime 15733 := pockCert 15733 2 [(19,1), (23,1)] ⟨p19, p23⟩ (by decide +kernel)
private theorem p15913 : Nat.Prime 15913 := pockCert 15913 2 [(13,1), (17,1)] ⟨p13, p17⟩ (by decide +kernel)
private theorem p16763 : Nat.Prime 16763 := pockCert 16763 2 [(17,2)] p17 (by decide +kernel)
private theorem p17041 : Nat.Prime 17041 := pockCert 17041 7 [(2,4), (71,1)] ⟨p2, p71⟩ (by decide +kernel)
private theorem p17047 : Nat.Prime 17047 := pockCert 17047 2 [(947,1)] p947 (by decide +kernel)
private theorem p17183 : Nat.Prime 17183 := pockCert 17183 2 [(11,2), (71,1)] ⟨p11, p71⟩ (by decide +kernel)
private theorem p17509 : Nat.Prime 17509 := pockCert 17509 2 [(1459,1)] p1459 (by decide +kernel)
private theorem p17713 : Nat.Prime 17713 := pockCert 17713 2 [(3,3), (41,1)] ⟨p3, p41⟩ (by decide +kernel)
private theorem p18121 : Nat.Prime 18121 := pockCert 18121 2 [(151,1)] p151 (by decide +kernel)
private theorem p18311 : Nat.Prime 18311 := pockCert 18311 2 [(1831,1)] p1831 (by decide +kernel)
private theorem p19483 : Nat.Prime 19483 := pockCert 19483 2 [(191,1)] p191 (by decide +kernel)
private theorem p19843 : Nat.Prime 19843 := pockCert 19843 2 [(3307,1)] p3307 (by decide +kernel)
private theorem p20201 : Nat.Prime 20201 := pockCert 20201 2 [(5,2), (101,1)] ⟨p5, p101⟩ (by decide +kernel)
private theorem p20249 : Nat.Prime 20249 := pockCert 20249 2 [(2531,1)] p2531 (by decide +kernel)
private theorem p20431 : Nat.Prime 20431 := pockCert 20431 2 [(227,1)] p227 (by decide +kernel)
private theorem p20477 : Nat.Prime 20477 := pockCert 20477 2 [(5119,1)] p5119 (by decide +kernel)
private theorem p20593 : Nat.Prime 20593 := pockCert 20593 5 [(2,4), (13,1)] ⟨p2, p13⟩ (by decide +kernel)
private theorem p20849 : Nat.Prime 20849 := pockCert 20849 2 [(1303,1)] p1303 (by decide +kernel)
private theorem p21467 : Nat.Prime 21467 := pockCert 21467 2 [(10733,1)] p10733 (by decide +kernel)
private theorem p21557 : Nat.Prime 21557 := pockCert 21557 2 [(317,1)] p317 (by decide +kernel)
private theorem p21821 : Nat.Prime 21821 := pockCert 21821 2 [(1091,1)] p1091 (by decide +kernel)
private theorem p22079 : Nat.Prime 22079 := pockCert 22079 2 [(19,1), (83,1)] ⟨p19, p83⟩ (by decide +kernel)
private theorem p22541 : Nat.Prime 22541 := pockCert 22541 2 [(7,2), (23,1)] ⟨p7, p23⟩ (by decide +kernel)
private theorem p23531 : Nat.Prime 23531 := pockCert 23531 2 [(181,1)] p181 (by decide +kernel)
private theorem p23549 : Nat.Prime 23549 := pockCert 23549 2 [(29,2)] p29 (by decide +kernel)
private theorem p23719 : Nat.Prime 23719 := pockCert 23719 2 [(59,1), (67,1)] ⟨p59, p67⟩ (by decide +kernel)
private theorem p23893 : Nat.Prime 23893 := pockCert 23893 2 [(181,1)] p181 (by decide +kernel)
private theorem p24509 : Nat.Prime 24509 := pockCert 24509 2 [(557,1)] p557 (by decide +kernel)
private theorem p24859 : Nat.Prime 24859 := pockCert 24859 2 [(1381,1)] p1381 (by decide +kernel)
private theorem p25643 : Nat.Prime 25643 := pockCert 25643 2 [(12821,1)] p12821 (by decide +kernel)
private theorem p26053 : Nat.Prime 26053 := pockCert 26053 2 [(167,1)] p167 (by decide +kernel)
private theorem p26119 : Nat.Prime 26119 := pockCert 26119 2 [(1451,1)] p1451 (by decide +kernel)
private theorem p26713 : Nat.Prime 26713 := pockCert 26713 2 [(3,2), (53,1)] ⟨p3, p53⟩ (by decide +kernel)
private theorem p27077 : Nat.Prime 27077 := pockCert 27077 2 [(967,1)] p967 (by decide +kernel)
private theorem p28031 : Nat.Prime 28031 := pockCert 28031 2 [(2803,1)] p2803 (by decide +kernel)
private theorem p28403 : Nat.Prime 28403 := pockCert 28403 2 [(1291,1)] p1291 (by decide +kernel)
private theorem p28723 : Nat.Prime 28723 := pockCert 28723 2 [(4787,1)] p4787 (by decide +kernel)
private theorem p29401 : Nat.Prime 29401 := pockCert 29401 2 [(5,2), (7,2)] ⟨p5, p7⟩ (by decide +kernel)
private theorem p30631 : Nat.Prime 30631 := pockCert 30631 2 [(1021,1)] p1021 (by decide +kernel)
private theorem p31139 : Nat.Prime 31139 := pockCert 31139 2 [(15569,1)] p15569 (by decide +kernel)
private theorem p34499 : Nat.Prime 34499 := pockCert 34499 2 [(367,1)] p367 (by decide +kernel)
private theorem p35401 : Nat.Prime 35401 := pockCert 35401 2 [(5,2), (59,1)] ⟨p5, p59⟩ (by decide +kernel)
private theorem p38371 : Nat.Prime 38371 := pockCert 38371 2 [(1279,1)] p1279 (by decide +kernel)
private theorem p38431 : Nat.Prime 38431 := pockCert 38431 2 [(3,2), (61,1)] ⟨p3, p61⟩ (by decide +kernel)
private theorem p38669 : Nat.Prime 38669 := pockCert 38669 2 [(1381,1)] p1381 (by decide +kernel)
private theorem p40499 : Nat.Prime 40499 := pockCert 40499 2 [(20249,1)] p20249 (by decide +kernel)
private theorem p40853 : Nat.Prime 40853 := pockCert 40853 2 [(1459,1)] p1459 (by decide +kernel)
private theorem p41413 : Nat.Prime 41413 := pockCert 41413 2 [(17,1), (29,1)] ⟨p17, p29⟩ (by decide +kernel)
private theorem p42089 : Nat.Prime 42089 := pockCert 42089 2 [(5261,1)] p5261 (by decide +kernel)
private theorem p44953 : Nat.Prime 44953 := pockCert 44953 2 [(1873,1)] p1873 (by decide +kernel)
private theorem p47017 : Nat.Prime 47017 := pockCert 47017 2 [(653,1)] p653 (by decide +kernel)
private theorem p47161 : Nat.Prime 47161 := pockCert 47161 2 [(3,2), (131,1)] ⟨p3, p131⟩ (by decide +kernel)
private theorem p47419 : Nat.Prime 47419 := pockCert 47419 2 [(1129,1)] p1129 (by decide +kernel)
private theorem p47843 : Nat.Prime 47843 := pockCert 47843 2 [(1259,1)] p1259 (by decide +kernel)
private theorem p49043 : Nat.Prime 49043 := pockCert 49043 2 [(31,1), (113,1)] ⟨p31, p113⟩ (by decide +kernel)
private theorem p49279 : Nat.Prime 49279 := pockCert 49279 2 [(43,1), (191,1)] ⟨p43, p191⟩ (by decide +kernel)
private theorem p53173 : Nat.Prime 53173 := pockCert 53173 2 [(3,2), (211,1)] ⟨p3, p211⟩ (by decide +kernel)
private theorem p54217 : Nat.Prime 54217 := pockCert 54217 2 [(251,1)] p251 (by decide +kernel)
private theorem p54713 : Nat.Prime 54713 := pockCert 54713 2 [(977,1)] p977 (by decide +kernel)
private theorem p57973 : Nat.Prime 57973 := pockCert 57973 2 [(4831,1)] p4831 (by decide +kernel)
private theorem p58741 : Nat.Prime 58741 := pockCert 58741 2 [(11,1), (89,1)] ⟨p11, p89⟩ (by decide +kernel)
private theorem p61253 : Nat.Prime 61253 := pockCert 61253 2 [(15313,1)] p15313 (by decide +kernel)
private theorem p61331 : Nat.Prime 61331 := pockCert 61331 2 [(6133,1)] p6133 (by decide +kernel)
private theorem p62753 : Nat.Prime 62753 := pockCert 62753 2 [(37,1), (53,1)] ⟨p37, p53⟩ (by decide +kernel)
private theorem p64301 : Nat.Prime 64301 := pockCert 64301 2 [(643,1)] p643 (by decide +kernel)
private theorem p66721 : Nat.Prime 66721 := pockCert 66721 11 [(2,5), (139,1)] ⟨p2, p139⟩ (by decide +kernel)
private theorem p67559 : Nat.Prime 67559 := pockCert 67559 2 [(1987,1)] p1987 (by decide +kernel)
private theorem p70039 : Nat.Prime 70039 := pockCert 70039 2 [(1297,1)] p1297 (by decide +kernel)
private theorem p71059 : Nat.Prime 71059 := pockCert 71059 2 [(911,1)] p911 (by decide +kernel)
private theorem p71327 : Nat.Prime 71327 := pockCert 71327 2 [(1877,1)] p1877 (by decide +kernel)
private theorem p71411 : Nat.Prime 71411 := pockCert 71411 2 [(37,1), (193,1)] ⟨p37, p193⟩ (by decide +kernel)
private theorem p71899 : Nat.Prime 71899 := pockCert 71899 2 [(521,1)] p521 (by decide +kernel)
private theorem p74293 : Nat.Prime 74293 := pockCert 74293 2 [(41,1), (151,1)] ⟨p41, p151⟩ (by decide +kernel)
private theorem p77569 : Nat.Prime 77569 := pockCert 77569 11 [(2,8), (101,1)] ⟨p2, p101⟩ (by decide +kernel)
private theorem p81973 : Nat.Prime 81973 := pockCert 81973 2 [(3,4), (23,1)] ⟨p3, p23⟩ (by decide +kernel)
private theorem p84067 : Nat.Prime 84067 := pockCert 84067 2 [(14011,1)] p14011 (by decide +kernel)
private theorem p84179 : Nat.Prime 84179 := pockCert 84179 2 [(42089,1)] p42089 (by decide +kernel)
private theorem p84407 : Nat.Prime 84407 := pockCert 84407 2 [(6029,1)] p6029 (by decide +kernel)
private theorem p84793 : Nat.Prime 84793 := pockCert 84793 2 [(3533,1)] p3533 (by decide +kernel)
private theorem p85621 : Nat.Prime 85621 := pockCert 85621 2 [(1427,1)] p1427 (by decide +kernel)
private theorem p89123 : Nat.Prime 89123 := pockCert 89123 2 [(4051,1)] p4051 (by decide +kernel)
private theorem p89599 : Nat.Prime 89599 := pockCert 89599 2 [(109,1), (137,1)] ⟨p109, p137⟩ (by decide +kernel)
private theorem p92357 : Nat.Prime 92357 := pockCert 92357 2 [(2099,1)] p2099 (by decide +kernel)
private theorem p93329 : Nat.Prime 93329 := pockCert 93329 2 [(307,1)] p307 (by decide +kernel)
private theorem p98389 : Nat.Prime 98389 := pockCert 98389 2 [(911,1)] p911 (by decide +kernel)
private theorem p99131 : Nat.Prime 99131 := pockCert 99131 2 [(431,1)] p431 (by decide +kernel)
private theorem p102677 : Nat.Prime 102677 := pockCert 102677 3 [(19,1), (193,1)] ⟨p19, p193⟩ (by decide +kernel)
private theorem p103087 : Nat.Prime 103087 := pockCert 103087 3 [(3,3), (83,1)] ⟨p3, p83⟩ (by decide +kernel)
private theorem p103099 : Nat.Prime 103099 := pockCert 103099 2 [(17183,1)] p17183 (by decide +kernel)
private theorem p103183 : Nat.Prime 103183 := pockCert 103183 2 [(593,1)] p593 (by decide +kernel)
private theorem p103217 : Nat.Prime 103217 := pockCert 103217 2 [(6451,1)] p6451 (by decide +kernel)
private theorem p105251 : Nat.Prime 105251 := pockCert 105251 2 [(421,1)] p421 (by decide +kernel)
private theorem p106279 : Nat.Prime 106279 := pockCert 106279 2 [(17713,1)] p17713 (by decide +kernel)
private theorem p108877 : Nat.Prime 108877 := pockCert 108877 2 [(43,1), (211,1)] ⟨p43, p211⟩ (by decide +kernel)
private theorem p110237 : Nat.Prime 110237 := pockCert 110237 2 [(31,1), (127,1)] ⟨p31, p127⟩ (by decide +kernel)
private theorem p112859 : Nat.Prime 112859 := pockCert 112859 2 [(773,1)] p773 (by decide +kernel)
private theorem p115793 : Nat.Prime 115793 := pockCert 115793 2 [(7237,1)] p7237 (by decide +kernel)
private theorem p116741 : Nat.Prime 116741 := pockCert 116741 2 [(449,1)] p449 (by decide +kernel)
private theorem p118057 : Nat.Prime 118057 := pockCert 118057 2 [(4919,1)] p4919 (by decide +kernel)
private theorem p120383 : Nat.Prime 120383 := pockCert 120383 2 [(2617,1)] p2617 (by decide +kernel)
private theorem p121349 : Nat.Prime 121349 := pockCert 121349 2 [(1319,1)] p1319 (by decide +kernel)
private theorem p121921 : Nat.Prime 121921 := pockCert 121921 11 [(2,6), (127,1)] ⟨p2, p127⟩ (by decide +kernel)
private theorem p122347 : Nat.Prime 122347 := pockCert 122347 2 [(971,1)] p971 (by decide +kernel)
private theorem p122527 : Nat.Prime 122527 := pockCert 122527 2 [(2269,1)] p2269 (by decide +kernel)
private theorem p125507 : Nat.Prime 125507 := pockCert 125507 2 [(62753,1)] p62753 (by decide +kernel)
private theorem p129901 : Nat.Prime 129901 := pockCert 129901 2 [(433,1)] p433 (by decide +kernel)
private theorem p140197 : Nat.Prime 140197 := pockCert 140197 2 [(1669,1)] p1669 (by decide +kernel)
private theorem p150743 : Nat.Prime 150743 := pockCert 150743 2 [(29,1), (113,1)] ⟨p29, p113⟩ (by decide +kernel)
private theorem p152819 : Nat.Prime 152819 := pockCert 152819 2 [(701,1)] p701 (by decide +kernel)
private theorem p154181 : Nat.Prime 154181 := pockCert 154181 2 [(593,1)] p593 (by decide +kernel)
private theorem p155663 : Nat.Prime 155663 := pockCert 155663 2 [(5987,1)] p5987 (by decide +kernel)
private theorem p178001 : Nat.Prime 178001 := pockCert 178001 2 [(5,3), (89,1)] ⟨p5, p89⟩ (by decide +kernel)
private theorem p178039 : Nat.Prime 178039 := pockCert 178039 3 [(3,4), (157,1)] ⟨p3, p157⟩ (by decide +kernel)
private theorem p178247 : Nat.Prime 178247 := pockCert 178247 2 [(89123,1)] p89123 (by decide +kernel)
private theorem p179813 : Nat.Prime 179813 := pockCert 179813 2 [(44953,1)] p44953 (by decide +kernel)
private theorem p180511 : Nat.Prime 180511 := pockCert 180511 2 [(547,1)] p547 (by decide +kernel)
private theorem p182233 : Nat.Prime 182233 := pockCert 182233 2 [(2531,1)] p2531 (by decide +kernel)
private theorem p188707 : Nat.Prime 188707 := pockCert 188707 2 [(4493,1)] p4493 (by decide +kernel)
private theorem p191173 : Nat.Prime 191173 := pockCert 191173 2 [(89,1), (179,1)] ⟨p89, p179⟩ (by decide +kernel)
private theorem p197089 : Nat.Prime 197089 := pockCert 197089 2 [(2053,1)] p2053 (by decide +kernel)
private theorem p197117 : Nat.Prime 197117 := pockCert 197117 2 [(49279,1)] p49279 (by decide +kernel)
private theorem p208961 : Nat.Prime 208961 := pockCert 208961 2 [(653,1)] p653 (by decide +kernel)
private theorem p209639 : Nat.Prime 209639 := pockCert 209639 2 [(733,1)] p733 (by decide +kernel)
private theorem p210193 : Nat.Prime 210193 := pockCert 210193 2 [(29,1), (151,1)] ⟨p29, p151⟩ (by decide +kernel)
private theorem p218381 : Nat.Prime 218381 := pockCert 218381 2 [(61,1), (179,1)] ⟨p61, p179⟩ (by decide +kernel)
private theorem p222461 : Nat.Prime 222461 := pockCert 222461 2 [(7,2), (227,1)] ⟨p7, p227⟩ (by decide +kernel)
private theorem p224201 : Nat.Prime 224201 := pockCert 224201 2 [(5,2), (59,1)] ⟨p5, p59⟩ (by decide +kernel)
private theorem p230227 : Nat.Prime 230227 := pockCert 230227 2 [(38371,1)] p38371 (by decide +kernel)
private theorem p231893 : Nat.Prime 231893 := pockCert 231893 2 [(57973,1)] p57973 (by decide +kernel)
private theorem p232597 : Nat.Prime 232597 := pockCert 232597 2 [(13,1), (71,1)] ⟨p13, p71⟩ (by decide +kernel)
private theorem p234217 : Nat.Prime 234217 := pockCert 234217 2 [(3253,1)] p3253 (by decide +kernel)
private theorem p235537 : Nat.Prime 235537 := pockCert 235537 2 [(701,1)] p701 (by decide +kernel)
private theorem p239069 : Nat.Prime 239069 := pockCert 239069 2 [(1013,1)] p1013 (by decide +kernel)
private theorem p244703 : Nat.Prime 244703 := pockCert 244703 2 [(4219,1)] p4219 (by decide +kernel)
private theorem p244901 : Nat.Prime 244901 := pockCert 244901 2 [(31,1), (79,1)] ⟨p31, p79⟩ (by decide +kernel)
private theorem p256517 : Nat.Prime 256517 := pockCert 256517 2 [(4933,1)] p4933 (by decide +kernel)
private theorem p259681 : Nat.Prime 259681 := pockCert 259681 2 [(541,1)] p541 (by decide +kernel)
private theorem p266261 : Nat.Prime 266261 := pockCert 266261 2 [(13313,1)] p13313 (by decide +kernel)
private theorem p266839 : Nat.Prime 266839 := pockCert 266839 2 [(13,1), (311,1)] ⟨p13, p311⟩ (by decide +kernel)
private theorem p276049 : Nat.Prime 276049 := pockCert 276049 2 [(3,5), (71,1)] ⟨p3, p71⟩ (by decide +kernel)
private theorem p280099 : Nat.Prime 280099 := pockCert 280099 2 [(3,4), (19,1)] ⟨p3, p19⟩ (by decide +kernel)
private theorem p280561 : Nat.Prime 280561 := pockCert 280561 11 [(2,4), (167,1)] ⟨p2, p167⟩ (by decide +kernel)
private theorem p286981 : Nat.Prime 286981 := pockCert 286981 2 [(4783,1)] p4783 (by decide +kernel)
private theorem p287597 : Nat.Prime 287597 := pockCert 287597 2 [(71899,1)] p71899 (by decide +kernel)
private theorem p292027 : Nat.Prime 292027 := pockCert 292027 2 [(17,1), (409,1)] ⟨p17, p409⟩ (by decide +kernel)
private theorem p302279 : Nat.Prime 302279 := pockCert 302279 2 [(359,1), (421,1)] ⟨p359, p421⟩ (by decide +kernel)
private theorem p305639 : Nat.Prime 305639 := pockCert 305639 2 [(152819,1)] p152819 (by decide +kernel)
private theorem p332903 : Nat.Prime 332903 := pockCert 332903 2 [(7237,1)] p7237 (by decide +kernel)
private theorem p336373 : Nat.Prime 336373 := pockCert 336373 2 [(28031,1)] p28031 (by decide +kernel)
private theorem p373003 : Nat.Prime 373003 := pockCert 373003 2 [(83,1), (107,1)] ⟨p83, p107⟩ (by decide +kernel)
private theorem p373669 : Nat.Prime 373669 := pockCert 373669 2 [(31139,1)] p31139 (by decide +kernel)
private theorem p375283 : Nat.Prime 375283 := pockCert 375283 2 [(20849,1)] p20849 (by decide +kernel)
private theorem p398819 : Nat.Prime 398819 := pockCert 398819 2 [(61,1), (467,1)] ⟨p61, p467⟩ (by decide +kernel)
private theorem p428429 : Nat.Prime 428429 := pockCert 428429 2 [(13,1), (107,1)] ⟨p13, p107⟩ (by decide +kernel)
private theorem p457397 : Nat.Prime 457397 := pockCert 457397 2 [(2789,1)] p2789 (by decide +kernel)
private theorem p463787 : Nat.Prime 463787 := pockCert 463787 2 [(231893,1)] p231893 (by decide +kernel)
private theorem p465061 : Nat.Prime 465061 := pockCert 465061 5 [(23,1), (337,1)] ⟨p23, p337⟩ (by decide +kernel)
private theorem p471451 : Nat.Prime 471451 := pockCert 471451 5 [(5,2), (449,1)] ⟨p5, p449⟩ (by decide +kernel)
private theorem p478139 : Nat.Prime 478139 := pockCert 478139 2 [(239069,1)] p239069 (by decide +kernel)
private theorem p490417 : Nat.Prime 490417 := pockCert 490417 2 [(17,1), (601,1)] ⟨p17, p601⟩ (by decide +kernel)
private theorem p496511 : Nat.Prime 496511 := pockCert 496511 2 [(41,1), (173,1)] ⟨p41, p173⟩ (by decide +kernel)
private theorem p498779 : Nat.Prime 498779 := pockCert 498779 2 [(1549,1)] p1549 (by decide +kernel)
private theorem p511153 : Nat.Prime 511153 := pockCert 511153 2 [(23,1), (463,1)] ⟨p23, p463⟩ (by decide +kernel)
private theorem p511327 : Nat.Prime 511327 := pockCert 511327 2 [(3,3), (557,1)] ⟨p3, p557⟩ (by decide +kernel)
private theorem p513031 : Nat.Prime 513031 := pockCert 513031 2 [(7,2), (349,1)] ⟨p7, p349⟩ (by decide +kernel)
private theorem p514859 : Nat.Prime 514859 := pockCert 514859 2 [(2027,1)] p2027 (by decide +kernel)
private theorem p561409 : Nat.Prime 561409 := pockCert 561409 11 [(2,8), (43,1)] ⟨p2, p43⟩ (by decide +kernel)
private theorem p585953 : Nat.Prime 585953 := pockCert 585953 2 [(18311,1)] p18311 (by decide +kernel)
private theorem p601283 : Nat.Prime 601283 := pockCert 601283 2 [(151,1), (181,1)] ⟨p151, p181⟩ (by decide +kernel)
private theorem p604559 : Nat.Prime 604559 := pockCert 604559 2 [(302279,1)] p302279 (by decide +kernel)
private theorem p611279 : Nat.Prime 611279 := pockCert 611279 2 [(305639,1)] p305639 (by decide +kernel)
private theorem p616723 : Nat.Prime 616723 := pockCert 616723 2 [(41,1), (109,1)] ⟨p41, p109⟩ (by decide +kernel)
private theorem p653881 : Nat.Prime 653881 := pockCert 653881 2 [(5449,1)] p5449 (by decide +kernel)
private theorem p660067 : Nat.Prime 660067 := pockCert 660067 2 [(73,1), (137,1)] ⟨p73, p137⟩ (by decide +kernel)
private theorem p664133 : Nat.Prime 664133 := pockCert 664133 2 [(23719,1)] p23719 (by decide +kernel)
private theorem p680399 : Nat.Prime 680399 := pockCert 680399 2 [(11731,1)] p11731 (by decide +kernel)
private theorem p722299 : Nat.Prime 722299 := pockCert 722299 2 [(120383,1)] p120383 (by decide +kernel)
private theorem p778717 : Nat.Prime 778717 := pockCert 778717 2 [(97,1), (223,1)] ⟨p97, p223⟩ (by decide +kernel)
private theorem p788023 : Nat.Prime 788023 := pockCert 788023 2 [(14593,1)] p14593 (by decide +kernel)
private theorem p793721 : Nat.Prime 793721 := pockCert 793721 2 [(19843,1)] p19843 (by decide +kernel)
private theorem p794711 : Nat.Prime 794711 := pockCert 794711 2 [(11353,1)] p11353 (by decide +kernel)
private theorem p853057 : Nat.Prime 853057 := pockCert 853057 2 [(1481,1)] p1481 (by decide +kernel)
private theorem p902873 : Nat.Prime 902873 := pockCert 902873 2 [(112859,1)] p112859 (by decide +kernel)
private theorem p935827 : Nat.Prime 935827 := pockCert 935827 2 [(8209,1)] p8209 (by decide +kernel)
private theorem p970793 : Nat.Prime 970793 := pockCert 970793 2 [(121349,1)] p121349 (by decide +kernel)
private theorem p977593 : Nat.Prime 977593 := pockCert 977593 2 [(11,1), (23,2)] ⟨p11, p23⟩ (by decide +kernel)
private theorem p997147 : Nat.Prime 997147 := pockCert 997147 2 [(1787,1)] p1787 (by decide +kernel)
private theorem p1011719 : Nat.Prime 1011719 := pockCert 1011719 2 [(2099,1)] p2099 (by decide +kernel)
private theorem p1028231 : Nat.Prime 1028231 := pockCert 1028231 2 [(37,1), (397,1)] ⟨p37, p397⟩ (by decide +kernel)
private theorem p1078879 : Nat.Prime 1078879 := pockCert 1078879 2 [(179813,1)] p179813 (by decide +kernel)
private theorem p1121257 : Nat.Prime 1121257 := pockCert 1121257 2 [(29,1), (179,1)] ⟨p29, p179⟩ (by decide +kernel)
private theorem p1214971 : Nat.Prime 1214971 := pockCert 1214971 2 [(40499,1)] p40499 (by decide +kernel)
private theorem p1311991 : Nat.Prime 1311991 := pockCert 1311991 2 [(101,1), (433,1)] ⟨p101, p433⟩ (by decide +kernel)
private theorem p1345207 : Nat.Prime 1345207 := pockCert 1345207 2 [(224201,1)] p224201 (by decide +kernel)
private theorem p1391641 : Nat.Prime 1391641 := pockCert 1391641 2 [(11597,1)] p11597 (by decide +kernel)
private theorem p1408859 : Nat.Prime 1408859 := pockCert 1408859 2 [(3767,1)] p3767 (by decide +kernel)
private theorem p1462337 : Nat.Prime 1462337 := pockCert 1462337 2 [(73,1), (313,1)] ⟨p73, p313⟩ (by decide +kernel)
private theorem p1695929 : Nat.Prime 1695929 := pockCert 1695929 2 [(23,1), (709,1)] ⟨p23, p709⟩ (by decide +kernel)
private theorem p1717361 : Nat.Prime 1717361 := pockCert 1717361 2 [(21467,1)] p21467 (by decide +kernel)
private theorem p1784257 : Nat.Prime 1784257 := pockCert 1784257 2 [(9293,1)] p9293 (by decide +kernel)
private theorem p1959227 : Nat.Prime 1959227 := pockCert 1959227 2 [(23893,1)] p23893 (by decide +kernel)
private theorem p1959787 : Nat.Prime 1959787 := pockCert 1959787 2 [(108877,1)] p108877 (by decide +kernel)
private theorem p1960891 : Nat.Prime 1960891 := pockCert 1960891 2 [(163,1), (401,1)] ⟨p163, p401⟩ (by decide +kernel)
private theorem p1961093 : Nat.Prime 1961093 := pockCert 1961093 2 [(70039,1)] p70039 (by decide +kernel)
private theorem p1961669 : Nat.Prime 1961669 := pockCert 1961669 2 [(490417,1)] p490417 (by decide +kernel)
private theorem p1961933 : Nat.Prime 1961933 := pockCert 1961933 2 [(1709,1)] p1709 (by decide +kernel)
private theorem p1976929 : Nat.Prime 1976929 := pockCert 1976929 2 [(20593,1)] p20593 (by decide +kernel)
private theorem p1998413 : Nat.Prime 1998413 := pockCert 1998413 2 [(38431,1)] p38431 (by decide +kernel)
private theorem p2139211 : Nat.Prime 2139211 := pockCert 2139211 3 [(3,4), (139,1)] ⟨p3, p139⟩ (by decide +kernel)
private theorem p2216569 : Nat.Prime 2216569 := pockCert 2216569 2 [(92357,1)] p92357 (by decide +kernel)
private theorem p2744513 : Nat.Prime 2744513 := pockCert 2744513 3 [(2,6), (61,1)] ⟨p2, p61⟩ (by decide +kernel)
private theorem p2776351 : Nat.Prime 2776351 := pockCert 2776351 2 [(83,1), (223,1)] ⟨p83, p223⟩ (by decide +kernel)
private theorem p2777833 : Nat.Prime 2777833 := pockCert 2777833 2 [(41,1), (941,1)] ⟨p41, p941⟩ (by decide +kernel)
private theorem p2930071 : Nat.Prime 2930071 := pockCert 2930071 2 [(13,1), (683,1)] ⟨p13, p683⟩ (by decide +kernel)
private theorem p2932883 : Nat.Prime 2932883 := pockCert 2932883 2 [(3181,1)] p3181 (by decide +kernel)
private theorem p2959219 : Nat.Prime 2959219 := pockCert 2959219 2 [(5669,1)] p5669 (by decide +kernel)
private theorem p3038653 : Nat.Prime 3038653 := pockCert 3038653 2 [(84407,1)] p84407 (by decide +kernel)
private theorem p3070337 : Nat.Prime 3070337 := pockCert 3070337 3 [(2,7), (17,2)] ⟨p2, p17⟩ (by decide +kernel)
private theorem p3114869 : Nat.Prime 3114869 := pockCert 3114869 2 [(778717,1)] p778717 (by decide +kernel)
private theorem p3165289 : Nat.Prime 3165289 := pockCert 3165289 2 [(83,1), (227,1)] ⟨p83, p227⟩ (by decide +kernel)
private theorem p3425843 : Nat.Prime 3425843 := pockCert 3425843 2 [(244703,1)] p244703 (by decide +kernel)
private theorem p3433231 : Nat.Prime 3433231 := pockCert 3433231 2 [(37,1), (1031,1)] ⟨p37, p1031⟩ (by decide +kernel)
private theorem p3442867 : Nat.Prime 3442867 := pockCert 3442867 2 [(81973,1)] p81973 (by decide +kernel)
private theorem p3525911 : Nat.Prime 3525911 := pockCert 3525911 2 [(3491,1)] p3491 (by decide +kernel)
private theorem p3563291 : Nat.Prime 3563291 := pockCert 3563291 2 [(349,1), (1021,1)] ⟨p349, p1021⟩ (by decide +kernel)
private theorem p3996827 : Nat.Prime 3996827 := pockCert 3996827 2 [(1998413,1)] p1998413 (by decide +kernel)
private theorem p4019311 : Nat.Prime 4019311 := pockCert 4019311 2 [(37,1), (71,1)] ⟨p37, p71⟩ (by decide +kernel)
private theorem p4211593 : Nat.Prime 4211593 := pockCert 4211593 3 [(43,1), (53,1)] ⟨p43, p53⟩ (by decide +kernel)
private theorem p4827533 : Nat.Prime 4827533 := pockCert 4827533 2 [(15277,1)] p15277 (by decide +kernel)
private theorem p4933793 : Nat.Prime 4933793 := pockCert 4933793 2 [(154181,1)] p154181 (by decide +kernel)
private theorem p5032427 : Nat.Prime 5032427 := pockCert 5032427 2 [(3559,1)] p3559 (by decide +kernel)
private theorem p5474477 : Nat.Prime 5474477 := pockCert 5474477 3 [(7,2), (53,1)] ⟨p7, p53⟩ (by decide +kernel)
private theorem p5918299 : Nat.Prime 5918299 := pockCert 5918299 2 [(53,1), (503,1)] ⟨p53, p503⟩ (by decide +kernel)
private theorem p6178309 : Nat.Prime 6178309 := pockCert 6178309 2 [(514859,1)] p514859 (by decide +kernel)
private theorem p6385213 : Nat.Prime 6385213 := pockCert 6385213 2 [(193,1), (919,1)] ⟨p193, p919⟩ (by decide +kernel)
private theorem p6596783 : Nat.Prime 6596783 := pockCert 6596783 2 [(251,1), (773,1)] ⟨p251, p773⟩ (by decide +kernel)
private theorem p7137029 : Nat.Prime 7137029 := pockCert 7137029 2 [(1784257,1)] p1784257 (by decide +kernel)
private theorem p7334653 : Nat.Prime 7334653 := pockCert 7334653 2 [(47017,1)] p47017 (by decide +kernel)
private theorem p7616281 : Nat.Prime 7616281 := pockCert 7616281 2 [(9067,1)] p9067 (by decide +kernel)
private theorem p7663297 : Nat.Prime 7663297 := pockCert 7663297 2 [(167,1), (239,1)] ⟨p167, p239⟩ (by decide +kernel)
private theorem p8436917 : Nat.Prime 8436917 := pockCert 8436917 2 [(7841,1)] p7841 (by decide +kernel)
private theorem p8450327 : Nat.Prime 8450327 := pockCert 8450327 2 [(103,1), (127,1)] ⟨p103, p127⟩ (by decide +kernel)
private theorem p8658773 : Nat.Prime 8658773 := pockCert 8658773 2 [(1297,1), (1669,1)] ⟨p1297, p1669⟩ (by decide +kernel)
private theorem p9360919 : Nat.Prime 9360919 := pockCert 9360919 2 [(74293,1)] p74293 (by decide +kernel)
private theorem p10215613 : Nat.Prime 10215613 := pockCert 10215613 2 [(8599,1)] p8599 (by decide +kernel)
private theorem p10602211 : Nat.Prime 10602211 := pockCert 10602211 2 [(157,1), (2251,1)] ⟨p157, p2251⟩ (by decide +kernel)
private theorem p10834477 : Nat.Prime 10834477 := pockCert 10834477 2 [(902873,1)] p902873 (by decide +kernel)
private theorem p10879819 : Nat.Prime 10879819 := pockCert 10879819 2 [(5023,1)] p5023 (by decide +kernel)
private theorem p11949389 : Nat.Prime 11949389 := pockCert 11949389 2 [(4603,1)] p4603 (by decide +kernel)
private theorem p12189059 : Nat.Prime 12189059 := pockCert 12189059 2 [(23531,1)] p23531 (by decide +kernel)
private theorem p13228441 : Nat.Prime 13228441 := pockCert 13228441 2 [(110237,1)] p110237 (by decide +kernel)
private theorem p13607981 : Nat.Prime 13607981 := pockCert 13607981 2 [(680399,1)] p680399 (by decide +kernel)
private theorem p14317157 : Nat.Prime 14317157 := pockCert 14317157 2 [(511327,1)] p511327 (by decide +kernel)
private theorem p16058533 : Nat.Prime 16058533 := pockCert 16058533 2 [(191173,1)] p191173 (by decide +kernel)
private theorem p16413367 : Nat.Prime 16413367 := pockCert 16413367 2 [(66721,1)] p66721 (by decide +kernel)
private theorem p16811881 : Nat.Prime 16811881 := pockCert 16811881 2 [(4831,1)] p4831 (by decide +kernel)
private theorem p17043889 : Nat.Prime 17043889 := pockCert 17043889 2 [(5821,1)] p5821 (by decide +kernel)
private theorem p18028091 : Nat.Prime 18028091 := pockCert 18028091 2 [(103,1), (761,1)] ⟨p103, p761⟩ (by decide +kernel)
private theorem p19214323 : Nat.Prime 19214323 := pockCert 19214323 2 [(41,1), (2111,1)] ⟨p41, p2111⟩ (by decide +kernel)
private theorem p19488289 : Nat.Prime 19488289 := pockCert 19488289 2 [(4721,1)] p4721 (by decide +kernel)
private theorem p20573291 : Nat.Prime 20573291 := pockCert 20573291 2 [(15017,1)] p15017 (by decide +kernel)
private theorem p20673533 : Nat.Prime 20673533 := pockCert 20673533 2 [(641,1), (733,1)] ⟨p641, p733⟩ (by decide +kernel)
private theorem p21832813 : Nat.Prime 21832813 := pockCert 21832813 2 [(37,2), (443,1)] ⟨p37, p443⟩ (by decide +kernel)
private theorem p22016399 : Nat.Prime 22016399 := pockCert 22016399 2 [(234217,1)] p234217 (by decide +kernel)
private theorem p23299033 : Nat.Prime 23299033 := pockCert 23299033 2 [(970793,1)] p970793 (by decide +kernel)
private theorem p23640691 : Nat.Prime 23640691 := pockCert 23640691 2 [(788023,1)] p788023 (by decide +kernel)
private theorem p23723149 : Nat.Prime 23723149 := pockCert 23723149 2 [(1976929,1)] p1976929 (by decide +kernel)
private theorem p24496013 : Nat.Prime 24496013 := pockCert 24496013 2 [(266261,1)] p266261 (by decide +kernel)
private theorem p24506021 : Nat.Prime 24506021 := pockCert 24506021 2 [(15913,1)] p15913 (by decide +kernel)
private theorem p24699439 : Nat.Prime 24699439 := pockCert 24699439 2 [(457397,1)] p457397 (by decide +kernel)
private theorem p25620577 : Nat.Prime 25620577 := pockCert 25620577 2 [(7213,1)] p7213 (by decide +kernel)
private theorem p26185153 : Nat.Prime 26185153 := pockCert 26185153 2 [(19483,1)] p19483 (by decide +kernel)
private theorem p26187617 : Nat.Prime 26187617 := pockCert 26187617 3 [(2,5), (23,2)] ⟨p2, p23⟩ (by decide +kernel)
private theorem p33090163 : Nat.Prime 33090163 := pockCert 33090163 2 [(16763,1)] p16763 (by decide +kernel)
private theorem p33909913 : Nat.Prime 33909913 := pockCert 33909913 2 [(20477,1)] p20477 (by decide +kernel)
private theorem p35261819 : Nat.Prime 35261819 := pockCert 35261819 2 [(197,1), (2887,1)] ⟨p197, p2887⟩ (by decide +kernel)
private theorem p36246149 : Nat.Prime 36246149 := pockCert 36246149 2 [(6037,1)] p6037 (by decide +kernel)
private theorem p36463837 : Nat.Prime 36463837 := pockCert 36463837 2 [(3038653,1)] p3038653 (by decide +kernel)
private theorem p37528301 : Nat.Prime 37528301 := pockCert 37528301 2 [(375283,1)] p375283 (by decide +kernel)
private theorem p38424817 : Nat.Prime 38424817 := pockCert 38424817 2 [(266839,1)] p266839 (by decide +kernel)
private theorem p39022001 : Nat.Prime 39022001 := pockCert 39022001 2 [(5,3), (179,1)] ⟨p5, p179⟩ (by decide +kernel)
private theorem p41190913 : Nat.Prime 41190913 := pockCert 41190913 5 [(2,9), (1277,1)] ⟨p2, p1277⟩ (by decide +kernel)
private theorem p42766357 : Nat.Prime 42766357 := pockCert 42766357 2 [(209639,1)] p209639 (by decide +kernel)
private theorem p49815173 : Nat.Prime 49815173 := pockCert 49815173 2 [(37,2), (827,1)] ⟨p37, p827⟩ (by decide +kernel)
private theorem p52338437 : Nat.Prime 52338437 := pockCert 52338437 2 [(115793,1)] p115793 (by decide +kernel)
private theorem p53156269 : Nat.Prime 53156269 := pockCert 53156269 2 [(12203,1)] p12203 (by decide +kernel)
private theorem p53714327 : Nat.Prime 53714327 := pockCert 53714327 2 [(139,1), (4111,1)] ⟨p139, p4111⟩ (by decide +kernel)
private theorem p61900063 : Nat.Prime 61900063 := pockCert 61900063 2 [(77569,1)] p77569 (by decide +kernel)
private theorem p63613267 : Nat.Prime 63613267 := pockCert 63613267 2 [(10602211,1)] p10602211 (by decide +kernel)
private theorem p69047807 : Nat.Prime 69047807 := pockCert 69047807 2 [(54713,1)] p54713 (by decide +kernel)
private theorem p76632971 : Nat.Prime 76632971 := pockCert 76632971 2 [(7663297,1)] p7663297 (by decide +kernel)
private theorem p82746217 : Nat.Prime 82746217 := pockCert 82746217 2 [(19,1), (8641,1)] ⟨p19, p8641⟩ (by decide +kernel)
private theorem p89260159 : Nat.Prime 89260159 := pockCert 89260159 2 [(137,1), (8353,1)] ⟨p137, p8353⟩ (by decide +kernel)
private theorem p92532589 : Nat.Prime 92532589 := pockCert 92532589 2 [(89,1), (3767,1)] ⟨p89, p3767⟩ (by decide +kernel)
private theorem p101963663 : Nat.Prime 101963663 := pockCert 101963663 2 [(89599,1)] p89599 (by decide +kernel)
private theorem p117354449 : Nat.Prime 117354449 := pockCert 117354449 2 [(7334653,1)] p7334653 (by decide +kernel)
private theorem p122353009 : Nat.Prime 122353009 := pockCert 122353009 2 [(19,2), (307,1)] ⟨p19, p307⟩ (by decide +kernel)
private theorem p125339873 : Nat.Prime 125339873 := pockCert 125339873 2 [(61,1), (9173,1)] ⟨p61, p9173⟩ (by decide +kernel)
private theorem p125686619 : Nat.Prime 125686619 := pockCert 125686619 2 [(359,1), (907,1)] ⟨p359, p907⟩ (by decide +kernel)
private theorem p126772577 : Nat.Prime 126772577 := pockCert 126772577 2 [(67,1), (8447,1)] ⟨p67, p8447⟩ (by decide +kernel)
private theorem p129308983 : Nat.Prime 129308983 := pockCert 129308983 2 [(1959227,1)] p1959227 (by decide +kernel)
private theorem p153322801 : Nat.Prime 153322801 := pockCert 153322801 2 [(67,1), (1907,1)] ⟨p67, p1907⟩ (by decide +kernel)
private theorem p168738341 : Nat.Prime 168738341 := pockCert 168738341 2 [(8436917,1)] p8436917 (by decide +kernel)
private theorem p181641517 : Nat.Prime 181641517 := pockCert 181641517 2 [(26053,1)] p26053 (by decide +kernel)
private theorem p183964789 : Nat.Prime 183964789 := pockCert 183964789 2 [(23549,1)] p23549 (by decide +kernel)
private theorem p203927327 : Nat.Prime 203927327 := pockCert 203927327 2 [(101963663,1)] p101963663 (by decide +kernel)
private theorem p218855191 : Nat.Prime 218855191 := pockCert 218855191 2 [(61,1), (2027,1)] ⟨p61, p2027⟩ (by decide +kernel)
private theorem p261159853 : Nat.Prime 261159853 := pockCert 261159853 2 [(18121,1)] p18121 (by decide +kernel)
private theorem p289429463 : Nat.Prime 289429463 := pockCert 289429463 2 [(20673533,1)] p20673533 (by decide +kernel)
private theorem p304634933 : Nat.Prime 304634933 := pockCert 304634933 2 [(10879819,1)] p10879819 (by decide +kernel)
private theorem p360561821 : Nat.Prime 360561821 := pockCert 360561821 2 [(18028091,1)] p18028091 (by decide +kernel)
private theorem p388535491 : Nat.Prime 388535491 := pockCert 388535491 2 [(616723,1)] p616723 (by decide +kernel)
private theorem p540444959 : Nat.Prime 540444959 := pockCert 540444959 2 [(103099,1)] p103099 (by decide +kernel)
private theorem p561591971 : Nat.Prime 561591971 := pockCert 561591971 2 [(139,1), (13033,1)] ⟨p139, p13033⟩ (by decide +kernel)
private theorem p606414209 : Nat.Prime 606414209 := pockCert 606414209 3 [(2,7), (6481,1)] ⟨p2, p6481⟩ (by decide +kernel)
private theorem p609394283 : Nat.Prime 609394283 := pockCert 609394283 2 [(691,1), (8999,1)] ⟨p691, p8999⟩ (by decide +kernel)
private theorem p636896339 : Nat.Prime 636896339 := pockCert 636896339 2 [(24496013,1)] p24496013 (by decide +kernel)
private theorem p748116833 : Nat.Prime 748116833 := pockCert 748116833 2 [(223,1), (2557,1)] ⟨p223, p2557⟩ (by decide +kernel)
private theorem p813179177 : Nat.Prime 813179177 := pockCert 813179177 2 [(827,1), (6469,1)] ⟨p827, p6469⟩ (by decide +kernel)
private theorem p821495683 : Nat.Prime 821495683 := pockCert 821495683 2 [(3,4), (2797,1)] ⟨p3, p2797⟩ (by decide +kernel)
private theorem p1025918401 : Nat.Prime 1025918401 := pockCert 1025918401 11 [(2,6), (41,1), (401,1)] ⟨p2, p41, p401⟩ (by decide +kernel)
private theorem p1080889919 : Nat.Prime 1080889919 := pockCert 1080889919 2 [(540444959,1)] p540444959 (by decide +kernel)
private theorem p1103015869 : Nat.Prime 1103015869 := pockCert 1103015869 2 [(7789,1), (11801,1)] ⟨p7789, p11801⟩ (by decide +kernel)
private theorem p1163131309 : Nat.Prime 1163131309 := pockCert 1163131309 2 [(1237,1), (26119,1)] ⟨p1237, p26119⟩ (by decide +kernel)
private theorem p1258522301 : Nat.Prime 1258522301 := pockCert 1258522301 2 [(89,1), (20201,1)] ⟨p89, p20201⟩ (by decide +kernel)
private theorem p1277890811 : Nat.Prime 1277890811 := pockCert 1277890811 2 [(793721,1)] p793721 (by decide +kernel)
private theorem p1291442849 : Nat.Prime 1291442849 := pockCert 1291442849 2 [(1391641,1)] p1391641 (by decide +kernel)
private theorem p1426075439 : Nat.Prime 1426075439 := pockCert 1426075439 2 [(37528301,1)] p37528301 (by decide +kernel)
private theorem p1517503601 : Nat.Prime 1517503601 := pockCert 1517503601 2 [(64301,1)] p64301 (by decide +kernel)
private theorem p1754758223 : Nat.Prime 1754758223 := pockCert 1754758223 2 [(125339873,1)] p125339873 (by decide +kernel)
private theorem p1761311921 : Nat.Prime 1761311921 := pockCert 1761311921 2 [(22016399,1)] p22016399 (by decide +kernel)
private theorem p1853582057 : Nat.Prime 1853582057 := pockCert 1853582057 2 [(2932883,1)] p2932883 (by decide +kernel)
private theorem p1893713971 : Nat.Prime 1893713971 := pockCert 1893713971 2 [(2744513,1)] p2744513 (by decide +kernel)
private theorem p2058550631 : Nat.Prime 2058550631 := pockCert 2058550631 2 [(10834477,1)] p10834477 (by decide +kernel)
private theorem p2254610777 : Nat.Prime 2254610777 := pockCert 2254610777 2 [(25620577,1)] p25620577 (by decide +kernel)
private theorem p2485721053 : Nat.Prime 2485721053 := pockCert 2485721053 2 [(69047807,1)] p69047807 (by decide +kernel)
private theorem p2579597381 : Nat.Prime 2579597381 := pockCert 2579597381 2 [(611279,1)] p611279 (by decide +kernel)
private theorem p2683945037 : Nat.Prime 2683945037 := pockCert 2683945037 2 [(2930071,1)] p2930071 (by decide +kernel)
private theorem p2852150879 : Nat.Prime 2852150879 := pockCert 2852150879 2 [(1426075439,1)] p1426075439 (by decide +kernel)
private theorem p2974720657 : Nat.Prime 2974720657 := pockCert 2974720657 2 [(401,1), (9091,1)] ⟨p401, p9091⟩ (by decide +kernel)
private theorem p2976955073 : Nat.Prime 2976955073 := pockCert 2976955073 2 [(511153,1)] p511153 (by decide +kernel)
private theorem p3035007203 : Nat.Prime 3035007203 := pockCert 3035007203 2 [(1517503601,1)] p1517503601 (by decide +kernel)
private theorem p4018272679 : Nat.Prime 4018272679 := pockCert 4018272679 2 [(105251,1)] p105251 (by decide +kernel)
private theorem p4019847367 : Nat.Prime 4019847367 := pockCert 4019847367 2 [(35261819,1)] p35261819 (by decide +kernel)
private theorem p4530089293 : Nat.Prime 4530089293 := pockCert 4530089293 2 [(16413367,1)] p16413367 (by decide +kernel)
private theorem p4552446053 : Nat.Prime 4552446053 := pockCert 4552446053 2 [(167,1), (1321,1)] ⟨p167, p1321⟩ (by decide +kernel)
private theorem p4879075063 : Nat.Prime 4879075063 := pockCert 4879075063 2 [(813179177,1)] p813179177 (by decide +kernel)
private theorem p6430817857 : Nat.Prime 6430817857 := pockCert 6430817857 5 [(2,6), (22079,1)] ⟨p2, p22079⟩ (by decide +kernel)
private theorem p7913222501 : Nat.Prime 7913222501 := pockCert 7913222501 2 [(3165289,1)] p3165289 (by decide +kernel)
private theorem p8578032143 : Nat.Prime 8578032143 := pockCert 8578032143 2 [(3533,1), (71411,1)] ⟨p3533, p71411⟩ (by decide +kernel)
private theorem p8794963367 : Nat.Prime 8794963367 := pockCert 8794963367 2 [(1345207,1)] p1345207 (by decide +kernel)
private theorem p9051628811 : Nat.Prime 9051628811 := pockCert 9051628811 2 [(129308983,1)] p129308983 (by decide +kernel)
private theorem p10901462147 : Nat.Prime 10901462147 := pockCert 10901462147 2 [(106279,1)] p106279 (by decide +kernel)
private theorem p13527664663 : Nat.Prime 13527664663 := pockCert 13527664663 2 [(2254610777,1)] p2254610777 (by decide +kernel)
private theorem p14358933983 : Nat.Prime 14358933983 := pockCert 14358933983 2 [(2216569,1)] p2216569 (by decide +kernel)
private theorem p18091948627 : Nat.Prime 18091948627 := pockCert 18091948627 2 [(149,1), (9461,1)] ⟨p149, p9461⟩ (by decide +kernel)
private theorem p20887177691 : Nat.Prime 20887177691 := pockCert 20887177691 2 [(17047,1), (122527,1)] ⟨p17047, p122527⟩ (by decide +kernel)
private theorem p22294755947 : Nat.Prime 22294755947 := pockCert 22294755947 2 [(2959219,1)] p2959219 (by decide +kernel)
private theorem p25950148799 : Nat.Prime 25950148799 := pockCert 25950148799 2 [(1853582057,1)] p1853582057 (by decide +kernel)
private theorem p34316049377 : Nat.Prime 34316049377 := pockCert 34316049377 2 [(547,1), (1223,1)] ⟨p547, p1223⟩ (by decide +kernel)
private theorem p41743974421 : Nat.Prime 41743974421 := pockCert 41743974421 2 [(439,1), (17041,1)] ⟨p439, p17041⟩ (by decide +kernel)
private theorem p41809650367 : Nat.Prime 41809650367 := pockCert 41809650367 2 [(19,2), (947,1)] ⟨p19, p947⟩ (by decide +kernel)
private theorem p41826152047 : Nat.Prime 41826152047 := pockCert 41826152047 2 [(653881,1)] p653881 (by decide +kernel)
private theorem p41830245991 : Nat.Prime 41830245991 := pockCert 41830245991 2 [(3,8), (49043,1)] ⟨p3, p49043⟩ (by decide +kernel)
private theorem p43559915429 : Nat.Prime 43559915429 := pockCert 43559915429 2 [(292027,1)] p292027 (by decide +kernel)
private theorem p43602420569 : Nat.Prime 43602420569 := pockCert 43602420569 2 [(257,1), (839,1)] ⟨p257, p839⟩ (by decide +kernel)
private theorem p43609766489 : Nat.Prime 43609766489 := pockCert 43609766489 2 [(126772577,1)] p126772577 (by decide +kernel)
private theorem p59842216237 : Nat.Prime 59842216237 := pockCert 59842216237 2 [(6385213,1)] p6385213 (by decide +kernel)
private theorem p60097878983 : Nat.Prime 60097878983 := pockCert 60097878983 2 [(4513,1), (34499,1)] ⟨p4513, p34499⟩ (by decide +kernel)
private theorem p68465560931 : Nat.Prime 68465560931 := pockCert 68465560931 2 [(79,1), (277,1), (587,1)] ⟨p79, p277, p587⟩ (by decide +kernel)
private theorem p87279292543 : Nat.Prime 87279292543 := pockCert 87279292543 2 [(571,1), (150743,1)] ⟨p571, p150743⟩ (by decide +kernel)
private theorem p87351013213 : Nat.Prime 87351013213 := pockCert 87351013213 2 [(79,1), (103183,1)] ⟨p79, p103183⟩ (by decide +kernel)
private theorem p119769210629 : Nat.Prime 119769210629 := pockCert 119769210629 2 [(1761311921,1)] p1761311921 (by decide +kernel)
private theorem p120135581497 : Nat.Prime 120135581497 := pockCert 120135581497 2 [(37,1), (280099,1)] ⟨p37, p280099⟩ (by decide +kernel)
private theorem p120150654839 : Nat.Prime 120150654839 := pockCert 120150654839 2 [(122353009,1)] p122353009 (by decide +kernel)
private theorem p136837150223 : Nat.Prime 136837150223 := pockCert 136837150223 2 [(2974720657,1)] p2974720657 (by decide +kernel)
private theorem p136931121863 : Nat.Prime 136931121863 := pockCert 136931121863 2 [(68465560931,1)] p68465560931 (by decide +kernel)
private theorem p137205390053 : Nat.Prime 137205390053 := pockCert 137205390053 2 [(13228441,1)] p13228441 (by decide +kernel)
private theorem p137249494463 : Nat.Prime 137249494463 := pockCert 137249494463 2 [(1163131309,1)] p1163131309 (by decide +kernel)
private theorem p137327919803 : Nat.Prime 137327919803 := pockCert 137327919803 2 [(7717,1), (12239,1)] ⟨p7717, p12239⟩ (by decide +kernel)
private theorem p137370082679 : Nat.Prime 137370082679 := pockCert 137370082679 2 [(261159853,1)] p261159853 (by decide +kernel)
private theorem p239368864949 : Nat.Prime 239368864949 := pockCert 239368864949 2 [(59842216237,1)] p59842216237 (by decide +kernel)
private theorem p239415835577 : Nat.Prime 239415835577 := pockCert 239415835577 2 [(53156269,1)] p53156269 (by decide +kernel)
private theorem p239420973269 : Nat.Prime 239420973269 := pockCert 239420973269 2 [(9973,1), (98389,1)] ⟨p9973, p98389⟩ (by decide +kernel)
private theorem p239538421259 : Nat.Prime 239538421259 := pockCert 239538421259 2 [(119769210629,1)] p119769210629 (by decide +kernel)
private theorem p240301309679 : Nat.Prime 240301309679 := pockCert 240301309679 2 [(120150654839,1)] p120150654839 (by decide +kernel)
private theorem p240361363589 : Nat.Prime 240361363589 := pockCert 240361363589 2 [(561591971,1)] p561591971 (by decide +kernel)
private theorem p478955472403 : Nat.Prime 478955472403 := pockCert 478955472403 2 [(47,1), (137,1), (2579,1)] ⟨p47, p137, p2579⟩ (by decide +kernel)
private theorem p479002452559 : Nat.Prime 479002452559 := pockCert 479002452559 2 [(31,2), (122347,1)] ⟨p31, p122347⟩ (by decide +kernel)
private theorem p479699595433 : Nat.Prime 479699595433 := pockCert 479699595433 2 [(337,1), (5813,1)] ⟨p337, p5813⟩ (by decide +kernel)
private theorem p480096860539 : Nat.Prime 480096860539 := pockCert 480096860539 2 [(1959787,1)] p1959787 (by decide +kernel)
private theorem p480154186093 : Nat.Prime 480154186093 := pockCert 480154186093 2 [(839,1), (93329,1)] ⟨p839, p93329⟩ (by decide +kernel)
private theorem p480248266213 : Nat.Prime 480248266213 := pockCert 480248266213 2 [(1523,1), (61253,1)] ⟨p1523, p61253⟩ (by decide +kernel)
private theorem p480614384359 : Nat.Prime 480614384359 := pockCert 480614384359 2 [(3,4), (89,1), (1471,1)] ⟨p3, p89, p1471⟩ (by decide +kernel)
private theorem p480663896983 : Nat.Prime 480663896983 := pockCert 480663896983 2 [(71,2), (40853,1)] ⟨p71, p40853⟩ (by decide +kernel)
private theorem p480695272639 : Nat.Prime 480695272639 := pockCert 480695272639 2 [(1489,1), (17509,1)] ⟨p1489, p17509⟩ (by decide +kernel)
private theorem p480724197979 : Nat.Prime 480724197979 := pockCert 480724197979 2 [(73,2), (22541,1)] ⟨p73, p22541⟩ (by decide +kernel)
private theorem p480873250813 : Nat.Prime 480873250813 := pockCert 480873250813 2 [(1609,1), (20431,1)] ⟨p1609, p20431⟩ (by decide +kernel)
private theorem p480967401349 : Nat.Prime 480967401349 := pockCert 480967401349 2 [(139,1), (47843,1)] ⟨p139, p47843⟩ (by decide +kernel)
private theorem p481124339389 : Nat.Prime 481124339389 := pockCert 481124339389 2 [(37,1), (149,1), (1657,1)] ⟨p37, p149, p1657⟩ (by decide +kernel)
private theorem p958450300523 : Nat.Prime 958450300523 := pockCert 958450300523 2 [(281,1), (178001,1)] ⟨p281, p178001⟩ (by decide +kernel)
private theorem p958708775201 : Nat.Prime 958708775201 := pockCert 958708775201 2 [(7121,1), (15299,1)] ⟨p7121, p15299⟩ (by decide +kernel)
private theorem p958862505833 : Nat.Prime 958862505833 := pockCert 958862505833 2 [(1249,1), (178039,1)] ⟨p1249, p178039⟩ (by decide +kernel)
private theorem p959081862593 : Nat.Prime 959081862593 := pockCert 959081862593 2 [(1093,1), (103087,1)] ⟨p1093, p103087⟩ (by decide +kernel)
private theorem p959272840913 : Nat.Prime 959272840913 := pockCert 959272840913 2 [(281,1), (6971,1)] ⟨p281, p6971⟩ (by decide +kernel)
private theorem p959625466223 : Nat.Prime 959625466223 := pockCert 959625466223 2 [(67559,1), (244901,1)] ⟨p67559, p244901⟩ (by decide +kernel)
private theorem p959763595463 : Nat.Prime 959763595463 := pockCert 959763595463 2 [(6827,1), (14407,1)] ⟨p6827, p14407⟩ (by decide +kernel)
private theorem p960508293053 : Nat.Prime 960508293053 := pockCert 960508293053 2 [(967,1), (2027,1)] ⟨p967, p2027⟩ (by decide +kernel)
private theorem p960777827153 : Nat.Prime 960777827153 := pockCert 960777827153 2 [(13709,1), (30631,1)] ⟨p13709, p30631⟩ (by decide +kernel)
private theorem p961104259061 : Nat.Prime 961104259061 := pockCert 961104259061 2 [(24509,1), (178247,1)] ⟨p24509, p178247⟩ (by decide +kernel)
private theorem p961271907803 : Nat.Prime 961271907803 := pockCert 961271907803 2 [(1960891,1)] p1960891 (by decide +kernel)
private theorem p961472909483 : Nat.Prime 961472909483 := pockCert 961472909483 2 [(1961093,1)] p1961093 (by decide +kernel)
private theorem p961499384441 : Nat.Prime 961499384441 := pockCert 961499384441 2 [(103,1), (103217,1)] ⟨p103, p103217⟩ (by decide +kernel)
private theorem p961574889101 : Nat.Prime 961574889101 := pockCert 961574889101 2 [(557,1), (4903,1)] ⟨p557, p4903⟩ (by decide +kernel)
private theorem p962037787643 : Nat.Prime 962037787643 := pockCert 962037787643 2 [(1961669,1)] p1961669 (by decide +kernel)
private theorem p962072117183 : Nat.Prime 962072117183 := pockCert 962072117183 2 [(379,1), (647,1), (1283,1)] ⟨p379, p647, p1283⟩ (by decide +kernel)
private theorem p962296745573 : Nat.Prime 962296745573 := pockCert 962296745573 2 [(1961933,1)] p1961933 (by decide +kernel)
private theorem p1914950919593 : Nat.Prime 1914950919593 := pockCert 1914950919593 2 [(239368864949,1)] p239368864949 (by decide +kernel)
private theorem p1914999845243 : Nat.Prime 1914999845243 := pockCert 1914999845243 2 [(7913222501,1)] p7913222501 (by decide +kernel)
private theorem p1915005716363 : Nat.Prime 1915005716363 := pockCert 1915005716363 2 [(1695929,1)] p1695929 (by decide +kernel)
private theorem p1915023329777 : Nat.Prime 1915023329777 := pockCert 1915023329777 2 [(10343,1), (58741,1)] ⟨p10343, p58741⟩ (by decide +kernel)
private theorem p1915123140653 : Nat.Prime 1915123140653 := pockCert 1915123140653 2 [(24859,1), (664133,1)] ⟨p24859, p664133⟩ (by decide +kernel)
private theorem p1915132926173 : Nat.Prime 1915132926173 := pockCert 1915132926173 2 [(2139211,1)] p2139211 (by decide +kernel)
private theorem p1915211211233 : Nat.Prime 1915211211233 := pockCert 1915211211233 2 [(76632971,1)] p76632971 (by decide +kernel)
private theorem p1915226868437 : Nat.Prime 1915226868437 := pockCert 1915226868437 2 [(2776351,1)] p2776351 (by decide +kernel)
private theorem p1915234697063 : Nat.Prime 1915234697063 := pockCert 1915234697063 2 [(102677,1), (118057,1)] ⟨p102677, p118057⟩ (by decide +kernel)
private theorem p1915326684617 : Nat.Prime 1915326684617 := pockCert 1915326684617 2 [(239415835577,1)] p239415835577 (by decide +kernel)
private theorem p1915367786153 : Nat.Prime 1915367786153 := pockCert 1915367786153 2 [(239420973269,1)] p239420973269 (by decide +kernel)
private theorem p1915404973637 : Nat.Prime 1915404973637 := pockCert 1915404973637 2 [(13607981,1)] p13607981 (by decide +kernel)
private theorem p1915420631633 : Nat.Prime 1915420631633 := pockCert 1915420631633 2 [(218855191,1)] p218855191 (by decide +kernel)
private theorem p1915444118747 : Nat.Prime 1915444118747 := pockCert 1915444118747 2 [(11197,1), (13259,1)] ⟨p11197, p13259⟩ (by decide +kernel)
private theorem p1915514580953 : Nat.Prime 1915514580953 := pockCert 1915514580953 2 [(9377,1), (28723,1)] ⟨p9377, p28723⟩ (by decide +kernel)
private theorem p1915632020843 : Nat.Prime 1915632020843 := pockCert 1915632020843 2 [(12391,1), (38669,1)] ⟨p12391, p38669⟩ (by decide +kernel)
private theorem p1915655509253 : Nat.Prime 1915655509253 := pockCert 1915655509253 2 [(561409,1), (853057,1)] ⟨p561409, p853057⟩ (by decide +kernel)
private theorem p1915680955193 : Nat.Prime 1915680955193 := pockCert 1915680955193 2 [(4827533,1)] p4827533 (by decide +kernel)
private theorem p1915710316103 : Nat.Prime 1915710316103 := pockCert 1915710316103 2 [(863,1), (398819,1)] ⟨p863, p398819⟩ (by decide +kernel)
private theorem p1915720103123 : Nat.Prime 1915720103123 := pockCert 1915720103123 2 [(136837150223,1)] p136837150223 (by decide +kernel)
private theorem p1915727932757 : Nat.Prime 1915727932757 := pockCert 1915727932757 2 [(821495683,1)] p821495683 (by decide +kernel)
private theorem p1915774910897 : Nat.Prime 1915774910897 := pockCert 1915774910897 2 [(53,1), (1011719,1)] ⟨p53, p1011719⟩ (by decide +kernel)
private theorem p1915821889613 : Nat.Prime 1915821889613 := pockCert 1915821889613 2 [(478955472403,1)] p478955472403 (by decide +kernel)
private theorem p1915921721297 : Nat.Prime 1915921721297 := pockCert 1915921721297 2 [(153322801,1)] p153322801 (by decide +kernel)
private theorem p1915931508857 : Nat.Prime 1915931508857 := pockCert 1915931508857 2 [(197117,1), (1214971,1)] ⟨p197117, p1214971⟩ (by decide +kernel)
private theorem p1915968701813 : Nat.Prime 1915968701813 := pockCert 1915968701813 2 [(116741,1), (373003,1)] ⟨p116741, p373003⟩ (by decide +kernel)
private theorem p1916007852683 : Nat.Prime 1916007852683 := pockCert 1916007852683 2 [(14317157,1)] p14317157 (by decide +kernel)
private theorem p1916009810237 : Nat.Prime 1916009810237 := pockCert 1916009810237 2 [(479002452559,1)] p479002452559 (by decide +kernel)
private theorem p1916125307693 : Nat.Prime 1916125307693 := pockCert 1916125307693 2 [(11981,1), (373669,1)] ⟨p11981, p373669⟩ (by decide +kernel)
private theorem p1916180121263 : Nat.Prime 1916180121263 := pockCert 1916180121263 2 [(11949389,1)] p11949389 (by decide +kernel)
private theorem p1916213401313 : Nat.Prime 1916213401313 := pockCert 1916213401313 2 [(373,1), (997147,1)] ⟨p373, p997147⟩ (by decide +kernel)
private theorem p1916236893287 : Nat.Prime 1916236893287 := pockCert 1916236893287 2 [(82746217,1)] p82746217 (by decide +kernel)
private theorem p1916307370073 : Nat.Prime 1916307370073 := pockCert 1916307370073 2 [(239538421259,1)] p239538421259 (by decide +kernel)
private theorem p1916336735783 : Nat.Prime 1916336735783 := pockCert 1916336735783 2 [(557,1), (1028231,1)] ⟨p557, p1028231⟩ (by decide +kernel)
private theorem p1916383721387 : Nat.Prime 1916383721387 := pockCert 1916383721387 2 [(6430817857,1)] p6430817857 (by decide +kernel)
private theorem p1916438538653 : Nat.Prime 1916438538653 := pockCert 1916438538653 2 [(1893713971,1)] p1893713971 (by decide +kernel)
private theorem p1916501187917 : Nat.Prime 1916501187917 := pockCert 1916501187917 2 [(1291442849,1)] p1291442849 (by decide +kernel)
private theorem p1916509019147 : Nat.Prime 1916509019147 := pockCert 1916509019147 2 [(203927327,1)] p203927327 (by decide +kernel)
private theorem p1916518808207 : Nat.Prime 1916518808207 := pockCert 1916518808207 2 [(3433231,1)] p3433231 (by decide +kernel)
private theorem p1916550133367 : Nat.Prime 1916550133367 := pockCert 1916550133367 2 [(8658773,1)] p8658773 (by decide +kernel)
private theorem p1916636278877 : Nat.Prime 1916636278877 := pockCert 1916636278877 2 [(43559915429,1)] p43559915429 (by decide +kernel)
private theorem p1916712636743 : Nat.Prime 1916712636743 := pockCert 1916712636743 2 [(71059,1), (465061,1)] ⟨p71059, p465061⟩ (by decide +kernel)
private theorem p1916900601047 : Nat.Prime 1916900601047 := pockCert 1916900601047 2 [(958450300523,1)] p958450300523 (by decide +kernel)
private theorem p1916947593563 : Nat.Prime 1916947593563 := pockCert 1916947593563 2 [(52338437,1)] p52338437 (by decide +kernel)
private theorem p1916971090037 : Nat.Prime 1916971090037 := pockCert 1916971090037 2 [(99131,1), (210193,1)] ⟨p99131, p210193⟩ (by decide +kernel)
private theorem p1916973048083 : Nat.Prime 1916973048083 := pockCert 1916973048083 2 [(347,1), (478139,1)] ⟨p347, p478139⟩ (by decide +kernel)
private theorem p1917035706083 : Nat.Prime 1917035706083 := pockCert 1917035706083 2 [(136931121863,1)] p136931121863 (by decide +kernel)
private theorem p1917041580323 : Nat.Prime 1917041580323 := pockCert 1917041580323 2 [(1103015869,1)] p1103015869 (by decide +kernel)
private theorem p1917129695003 : Nat.Prime 1917129695003 := pockCert 1917129695003 2 [(89260159,1)] p89260159 (by decide +kernel)
private theorem p1917159067013 : Nat.Prime 1917159067013 := pockCert 1917159067013 2 [(2976955073,1)] p2976955073 (by decide +kernel)
private theorem p1917184522937 : Nat.Prime 1917184522937 := pockCert 1917184522937 2 [(10215613,1)] p10215613 (by decide +kernel)
private theorem p1917223686227 : Nat.Prime 1917223686227 := pockCert 1917223686227 2 [(125686619,1)] p125686619 (by decide +kernel)
private theorem p1917253058957 : Nat.Prime 1917253058957 := pockCert 1917253058957 2 [(24506021,1)] p24506021 (by decide +kernel)
private theorem p1917260891723 : Nat.Prime 1917260891723 := pockCert 1917260891723 2 [(8450327,1)] p8450327 (by decide +kernel)
private theorem p1917302014007 : Nat.Prime 1917302014007 := pockCert 1917302014007 2 [(8794963367,1)] p8794963367 (by decide +kernel)
private theorem p1917349011443 : Nat.Prime 1917349011443 := pockCert 1917349011443 2 [(22294755947,1)] p22294755947 (by decide +kernel)
private theorem p1917401884247 : Nat.Prime 1917401884247 := pockCert 1917401884247 2 [(23640691,1)] p23640691 (by decide +kernel)
private theorem p1917417550403 : Nat.Prime 1917417550403 := pockCert 1917417550403 2 [(958708775201,1)] p958708775201 (by decide +kernel)
private theorem p1917441049757 : Nat.Prime 1917441049757 := pockCert 1917441049757 2 [(2081,1), (513031,1)] ⟨p2081, p513031⟩ (by decide +kernel)
private theorem p1917472382453 : Nat.Prime 1917472382453 := pockCert 1917472382453 2 [(42766357,1)] p42766357 (by decide +kernel)
private theorem p1917519381977 : Nat.Prime 1917519381977 := pockCert 1917519381977 2 [(41190913,1)] p41190913 (by decide +kernel)
private theorem p1917725011667 : Nat.Prime 1917725011667 := pockCert 1917725011667 2 [(958862505833,1)] p958862505833 (by decide +kernel)
private theorem p1917746554463 : Nat.Prime 1917746554463 := pockCert 1917746554463 2 [(18091948627,1)] p18091948627 (by decide +kernel)
private theorem p1917793557347 : Nat.Prime 1917793557347 := pockCert 1917793557347 2 [(1462337,1)] p1462337 (by decide +kernel)
private theorem p1917811183577 : Nat.Prime 1917811183577 := pockCert 1917811183577 2 [(388535491,1)] p388535491 (by decide +kernel)
private theorem p1917928693847 : Nat.Prime 1917928693847 := pockCert 1917928693847 2 [(26187617,1)] p26187617 (by decide +kernel)
private theorem p1917960030527 : Nat.Prime 1917960030527 := pockCert 1917960030527 2 [(15733,1), (25643,1)] ⟨p15733, p25643⟩ (by decide +kernel)
private theorem p1917965906183 : Nat.Prime 1917965906183 := pockCert 1917965906183 2 [(2777833,1)] p2777833 (by decide +kernel)
private theorem p1917989408897 : Nat.Prime 1917989408897 := pockCert 1917989408897 2 [(2179,1), (21557,1)] ⟨p2179, p21557⟩ (by decide +kernel)
private theorem p1917999201737 : Nat.Prime 1917999201737 := pockCert 1917999201737 2 [(1723,1), (2017,1)] ⟨p1723, p2017⟩ (by decide +kernel)
private theorem p1918083421193 : Nat.Prime 1918083421193 := pockCert 1918083421193 2 [(49815173,1)] p49815173 (by decide +kernel)
private theorem p1918124552297 : Nat.Prime 1918124552297 := pockCert 1918124552297 2 [(3035007203,1)] p3035007203 (by decide +kernel)
private theorem p1918163725187 : Nat.Prime 1918163725187 := pockCert 1918163725187 2 [(959081862593,1)] p959081862593 (by decide +kernel)
private theorem p1918171559813 : Nat.Prime 1918171559813 := pockCert 1918171559813 2 [(748116833,1)] p748116833 (by decide +kernel)
private theorem p1918216609223 : Nat.Prime 1918216609223 := pockCert 1918216609223 2 [(36463837,1)] p36463837 (by decide +kernel)
private theorem p1918506505037 : Nat.Prime 1918506505037 := pockCert 1918506505037 2 [(43602420569,1)] p43602420569 (by decide +kernel)
private theorem p1918545681827 : Nat.Prime 1918545681827 := pockCert 1918545681827 2 [(959272840913,1)] p959272840913 (by decide +kernel)
private theorem p1918547640677 : Nat.Prime 1918547640677 := pockCert 1918547640677 2 [(877,1), (1871,1)] ⟨p877, p1871⟩ (by decide +kernel)
private theorem p1918563311513 : Nat.Prime 1918563311513 := pockCert 1918563311513 2 [(5474477,1)] p5474477 (by decide +kernel)
private theorem p1918569188093 : Nat.Prime 1918569188093 := pockCert 1918569188093 2 [(2058550631,1)] p2058550631 (by decide +kernel)
private theorem p1918616201057 : Nat.Prime 1918616201057 := pockCert 1918616201057 2 [(61331,1), (977593,1)] ⟨p61331, p977593⟩ (by decide +kernel)
private theorem p1918633831067 : Nat.Prime 1918633831067 := pockCert 1918633831067 2 [(33090163,1)] p33090163 (by decide +kernel)
private theorem p1918657337873 : Nat.Prime 1918657337873 := pockCert 1918657337873 2 [(10901462147,1)] p10901462147 (by decide +kernel)
private theorem p1918671050243 : Nat.Prime 1918671050243 := pockCert 1918671050243 2 [(71327,1), (463787,1)] ⟨p71327, p463787⟩ (by decide +kernel)
private theorem p1918680844823 : Nat.Prime 1918680844823 := pockCert 1918680844823 2 [(23723149,1)] p23723149 (by decide +kernel)
private theorem p1918694557277 : Nat.Prime 1918694557277 := pockCert 1918694557277 2 [(606414209,1)] p606414209 (by decide +kernel)
private theorem p1918710228713 : Nat.Prime 1918710228713 := pockCert 1918710228713 2 [(11701,1), (27077,1)] ⟨p11701, p27077⟩ (by decide +kernel)
private theorem p1918798381733 : Nat.Prime 1918798381733 := pockCert 1918798381733 2 [(479699595433,1)] p479699595433 (by decide +kernel)
private theorem p1918829725517 : Nat.Prime 1918829725517 := pockCert 1918829725517 2 [(43609766489,1)] p43609766489 (by decide +kernel)
private theorem p1918859110547 : Nat.Prime 1918859110547 := pockCert 1918859110547 2 [(276049,1), (496511,1)] ⟨p276049, p496511⟩ (by decide +kernel)
private theorem p1918892413853 : Nat.Prime 1918892413853 := pockCert 1918892413853 2 [(168738341,1)] p168738341 (by decide +kernel)
private theorem p1918898290937 : Nat.Prime 1918898290937 := pockCert 1918898290937 2 [(179,1), (53173,1)] ⟨p179, p53173⟩ (by decide +kernel)
private theorem p1918945307933 : Nat.Prime 1918945307933 := pockCert 1918945307933 2 [(9051628811,1)] p9051628811 (by decide +kernel)
private theorem p1918970775713 : Nat.Prime 1918970775713 := pockCert 1918970775713 2 [(208961,1), (286981,1)] ⟨p208961, p286981⟩ (by decide +kernel)
private theorem p1918976652917 : Nat.Prime 1918976652917 := pockCert 1918976652917 2 [(2485721053,1)] p2485721053 (by decide +kernel)
private theorem p1919009957243 : Nat.Prime 1919009957243 := pockCert 1919009957243 2 [(2053,1), (4111,1)] ⟨p2053, p4111⟩ (by decide +kernel)
private theorem p1919047180067 : Nat.Prime 1919047180067 := pockCert 1919047180067 2 [(3442867,1)] p3442867 (by decide +kernel)
private theorem p1919103994547 : Nat.Prime 1919103994547 := pockCert 1919103994547 2 [(3525911,1)] p3525911 (by decide +kernel)
private theorem p1919133381677 : Nat.Prime 1919133381677 := pockCert 1919133381677 2 [(35401,1), (84179,1)] ⟨p35401, p84179⟩ (by decide +kernel)
private theorem p1919156891543 : Nat.Prime 1919156891543 := pockCert 1919156891543 2 [(9360919,1)] p9360919 (by decide +kernel)
private theorem p1919180401553 : Nat.Prime 1919180401553 := pockCert 1919180401553 2 [(3996827,1)] p3996827 (by decide +kernel)
private theorem p1919250932447 : Nat.Prime 1919250932447 := pockCert 1919250932447 2 [(959625466223,1)] p959625466223 (by decide +kernel)
private theorem p1919321464637 : Nat.Prime 1919321464637 := pockCert 1919321464637 2 [(569,1), (336373,1)] ⟨p569, p336373⟩ (by decide +kernel)
private theorem p1919346934913 : Nat.Prime 1919346934913 := pockCert 1919346934913 2 [(7137029,1)] p7137029 (by decide +kernel)
private theorem p1919391998123 : Nat.Prime 1919391998123 := pockCert 1919391998123 2 [(1277890811,1)] p1277890811 (by decide +kernel)
private theorem p1919470370183 : Nat.Prime 1919470370183 := pockCert 1919470370183 2 [(7616281,1)] p7616281 (by decide +kernel)
private theorem p1919527190927 : Nat.Prime 1919527190927 := pockCert 1919527190927 2 [(959763595463,1)] p959763595463 (by decide +kernel)
private theorem p1919582053133 : Nat.Prime 1919582053133 := pockCert 1919582053133 2 [(3425843,1)] p3425843 (by decide +kernel)
private theorem p1919605565747 : Nat.Prime 1919605565747 := pockCert 1919605565747 2 [(636896339,1)] p636896339 (by decide +kernel)
private theorem p1919644753757 : Nat.Prime 1919644753757 := pockCert 1919644753757 2 [(61900063,1)] p61900063 (by decide +kernel)
private theorem p1919699617643 : Nat.Prime 1919699617643 := pockCert 1919699617643 2 [(4799,1), (498779,1)] ⟨p4799, p498779⟩ (by decide +kernel)
private theorem p1919705495963 : Nat.Prime 1919705495963 := pockCert 1919705495963 2 [(1754758223,1)] p1754758223 (by decide +kernel)
private theorem p1919721171527 : Nat.Prime 1919721171527 := pockCert 1919721171527 2 [(63613267,1)] p63613267 (by decide +kernel)
private theorem p1919809347767 : Nat.Prime 1919809347767 := pockCert 1919809347767 2 [(304634933,1)] p304634933 (by decide +kernel)
private theorem p1919846578343 : Nat.Prime 1919846578343 := pockCert 1919846578343 2 [(21832813,1)] p21832813 (by decide +kernel)
private theorem p1919879890217 : Nat.Prime 1919879890217 := pockCert 1919879890217 2 [(457,1), (29401,1)] ⟨p457, p29401⟩ (by decide +kernel)
private theorem p1919950433963 : Nat.Prime 1919950433963 := pockCert 1919950433963 2 [(16811881,1)] p16811881 (by decide +kernel)
private theorem p1920026857817 : Nat.Prime 1920026857817 := pockCert 1920026857817 2 [(1408859,1)] p1408859 (by decide +kernel)
private theorem p1920068009753 : Nat.Prime 1920068009753 := pockCert 1920068009753 2 [(222461,1), (1078879,1)] ⟨p222461, p1078879⟩ (by decide +kernel)
private theorem p1920081727163 : Nat.Prime 1920081727163 := pockCert 1920081727163 2 [(1717361,1)] p1717361 (by decide +kernel)
private theorem p1920144435947 : Nat.Prime 1920144435947 := pockCert 1920144435947 2 [(87279292543,1)] p87279292543 (by decide +kernel)
private theorem p1920146395613 : Nat.Prime 1920146395613 := pockCert 1920146395613 2 [(20573291,1)] p20573291 (by decide +kernel)
private theorem p1920222823367 : Nat.Prime 1920222823367 := pockCert 1920222823367 2 [(41743974421,1)] p41743974421 (by decide +kernel)
private theorem p1920311011127 : Nat.Prime 1920311011127 := pockCert 1920311011127 2 [(25950148799,1)] p25950148799 (by decide +kernel)
private theorem p1920387442157 : Nat.Prime 1920387442157 := pockCert 1920387442157 2 [(480096860539,1)] p480096860539 (by decide +kernel)
private theorem p1920405080303 : Nat.Prime 1920405080303 := pockCert 1920405080303 2 [(431,1), (463,1), (599,1)] ⟨p431, p463, p599⟩ (by decide +kernel)
private theorem p1920444276473 : Nat.Prime 1920444276473 := pockCert 1920444276473 2 [(256517,1), (935827,1)] ⟨p256517, p935827⟩ (by decide +kernel)
private theorem p1920450155933 : Nat.Prime 1920450155933 := pockCert 1920450155933 2 [(2437,1), (232597,1)] ⟨p2437, p232597⟩ (by decide +kernel)
private theorem p1920505031327 : Nat.Prime 1920505031327 := pockCert 1920505031327 2 [(1258522301,1)] p1258522301 (by decide +kernel)
private theorem p1920528549593 : Nat.Prime 1920528549593 := pockCert 1920528549593 2 [(3114869,1)] p3114869 (by decide +kernel)
private theorem p1920616744373 : Nat.Prime 1920616744373 := pockCert 1920616744373 2 [(480154186093,1)] p480154186093 (by decide +kernel)
private theorem p1920734340563 : Nat.Prime 1920734340563 := pockCert 1920734340563 2 [(4018272679,1)] p4018272679 (by decide +kernel)
private theorem p1920757860233 : Nat.Prime 1920757860233 := pockCert 1920757860233 2 [(4530089293,1)] p4530089293 (by decide +kernel)
private theorem p1920797060003 : Nat.Prime 1920797060003 := pockCert 1920797060003 2 [(7561,1), (21821,1)] ⟨p7561, p21821⟩ (by decide +kernel)
private theorem p1920810780017 : Nat.Prime 1920810780017 := pockCert 1920810780017 2 [(609394283,1)] p609394283 (by decide +kernel)
private theorem p1920828420107 : Nat.Prime 1920828420107 := pockCert 1920828420107 2 [(36246149,1)] p36246149 (by decide +kernel)
private theorem p1920875460743 : Nat.Prime 1920875460743 := pockCert 1920875460743 2 [(137205390053,1)] p137205390053 (by decide +kernel)
private theorem p1920891141083 : Nat.Prime 1920891141083 := pockCert 1920891141083 2 [(1877,1), (601283,1)] ⟨p1877, p601283⟩ (by decide +kernel)
private theorem p1920897021227 : Nat.Prime 1920897021227 := pockCert 1920897021227 2 [(39022001,1)] p39022001 (by decide +kernel)
private theorem p1920928382147 : Nat.Prime 1920928382147 := pockCert 1920928382147 2 [(13527664663,1)] p13527664663 (by decide +kernel)
private theorem p1920944062703 : Nat.Prime 1920944062703 := pockCert 1920944062703 2 [(3070337,1)] p3070337 (by decide +kernel)
private theorem p1920993064853 : Nat.Prime 1920993064853 := pockCert 1920993064853 2 [(480248266213,1)] p480248266213 (by decide +kernel)
private theorem p1921016586107 : Nat.Prime 1921016586107 := pockCert 1921016586107 2 [(960508293053,1)] p960508293053 (by decide +kernel)
private theorem p1921055788517 : Nat.Prime 1921055788517 := pockCert 1921055788517 2 [(47419,1), (235537,1)] ⟨p47419, p235537⟩ (by decide +kernel)
private theorem p1921087150733 : Nat.Prime 1921087150733 := pockCert 1921087150733 2 [(38424817,1)] p38424817 (by decide +kernel)
private theorem p1921093031177 : Nat.Prime 1921093031177 := pockCert 1921093031177 2 [(84067,1), (259681,1)] ⟨p84067, p259681⟩ (by decide +kernel)
private theorem p1921116553043 : Nat.Prime 1921116553043 := pockCert 1921116553043 2 [(19488289,1)] p19488289 (by decide +kernel)
private theorem p1921132234367 : Nat.Prime 1921132234367 := pockCert 1921132234367 2 [(4552446053,1)] p4552446053 (by decide +kernel)
private theorem p1921134194537 : Nat.Prime 1921134194537 := pockCert 1921134194537 2 [(4019311,1)] p4019311 (by decide +kernel)
private theorem p1921228283873 : Nat.Prime 1921228283873 := pockCert 1921228283873 2 [(14767,1), (140197,1)] ⟨p14767, p140197⟩ (by decide +kernel)
private theorem p1921328256317 : Nat.Prime 1921328256317 := pockCert 1921328256317 2 [(183964789,1)] p183964789 (by decide +kernel)
private theorem p1921398826667 : Nat.Prime 1921398826667 := pockCert 1921398826667 2 [(277,1), (26713,1)] ⟨p277, p26713⟩ (by decide +kernel)
private theorem p1921479200033 : Nat.Prime 1921479200033 := pockCert 1921479200033 2 [(8578032143,1)] p8578032143 (by decide +kernel)
private theorem p1921487041427 : Nat.Prime 1921487041427 := pockCert 1921487041427 2 [(4019847367,1)] p4019847367 (by decide +kernel)
private theorem p1921492922483 : Nat.Prime 1921492922483 := pockCert 1921492922483 2 [(137249494463,1)] p137249494463 (by decide +kernel)
private theorem p1921526248637 : Nat.Prime 1921526248637 := pockCert 1921526248637 2 [(10301,1), (129901,1)] ⟨p10301, p129901⟩ (by decide +kernel)
private theorem p1921555654307 : Nat.Prime 1921555654307 := pockCert 1921555654307 2 [(960777827153,1)] p960777827153 (by decide +kernel)
private theorem p1921610545493 : Nat.Prime 1921610545493 := pockCert 1921610545493 2 [(155663,1), (280561,1)] ⟨p155663, p280561⟩ (by decide +kernel)
private theorem p1921620347573 : Nat.Prime 1921620347573 := pockCert 1921620347573 2 [(20887177691,1)] p20887177691 (by decide +kernel)
private theorem p1921698765113 : Nat.Prime 1921698765113 := pockCert 1921698765113 2 [(34316049377,1)] p34316049377 (by decide +kernel)
private theorem p1921704646493 : Nat.Prime 1921704646493 := pockCert 1921704646493 2 [(2683945037,1)] p2683945037 (by decide +kernel)
private theorem p1921722290687 : Nat.Prime 1921722290687 := pockCert 1921722290687 2 [(87351013213,1)] p87351013213 (by decide +kernel)
private theorem p1921743855923 : Nat.Prime 1921743855923 := pockCert 1921743855923 2 [(1103,1), (125507,1)] ⟨p1103, p125507⟩ (by decide +kernel)
private theorem p1921798749797 : Nat.Prime 1921798749797 := pockCert 1921798749797 2 [(604559,1), (794711,1)] ⟨p604559, p794711⟩ (by decide +kernel)
private theorem p1921822275983 : Nat.Prime 1921822275983 := pockCert 1921822275983 2 [(1080889919,1)] p1080889919 (by decide +kernel)
private theorem p1921845802313 : Nat.Prime 1921845802313 := pockCert 1921845802313 2 [(1409,1), (41413,1)] ⟨p1409, p41413⟩ (by decide +kernel)
private theorem p1921886973737 : Nat.Prime 1921886973737 := pockCert 1921886973737 2 [(7177,1), (471451,1)] ⟨p7177, p471451⟩ (by decide +kernel)
private theorem p1921955593757 : Nat.Prime 1921955593757 := pockCert 1921955593757 2 [(239,1), (1121257,1)] ⟨p239, p1121257⟩ (by decide +kernel)
private theorem p1922028136253 : Nat.Prime 1922028136253 := pockCert 1922028136253 2 [(4933793,1)] p4933793 (by decide +kernel)
private theorem p1922145775643 : Nat.Prime 1922145775643 := pockCert 1922145775643 2 [(4211593,1)] p4211593 (by decide +kernel)
private theorem p1922169303953 : Nat.Prime 1922169303953 := pockCert 1922169303953 2 [(120135581497,1)] p120135581497 (by decide +kernel)
private theorem p1922208518123 : Nat.Prime 1922208518123 := pockCert 1922208518123 2 [(961104259061,1)] p961104259061 (by decide +kernel)
private theorem p1922214400283 : Nat.Prime 1922214400283 := pockCert 1922214400283 2 [(1871,1), (428429,1)] ⟨p1871, p428429⟩ (by decide +kernel)
private theorem p1922261457887 : Nat.Prime 1922261457887 := pockCert 1922261457887 2 [(54217,1), (230227,1)] ⟨p54217, p230227⟩ (by decide +kernel)
private theorem p1922263418633 : Nat.Prime 1922263418633 := pockCert 1922263418633 2 [(23299033,1)] p23299033 (by decide +kernel)
private theorem p1922349692447 : Nat.Prime 1922349692447 := pockCert 1922349692447 2 [(2852150879,1)] p2852150879 (by decide +kernel)
private theorem p1922355574823 : Nat.Prime 1922355574823 := pockCert 1922355574823 2 [(4879075063,1)] p4879075063 (by decide +kernel)
private theorem p1922410477433 : Nat.Prime 1922410477433 := pockCert 1922410477433 2 [(240301309679,1)] p240301309679 (by decide +kernel)
private theorem p1922434007363 : Nat.Prime 1922434007363 := pockCert 1922434007363 2 [(12189059,1)] p12189059 (by decide +kernel)
private theorem p1922457537437 : Nat.Prime 1922457537437 := pockCert 1922457537437 2 [(480614384359,1)] p480614384359 (by decide +kernel)
private theorem p1922467341677 : Nat.Prime 1922467341677 := pockCert 1922467341677 2 [(6178309,1)] p6178309 (by decide +kernel)
private theorem p1922514402377 : Nat.Prime 1922514402377 := pockCert 1922514402377 2 [(827,1), (84793,1)] ⟨p827, p84793⟩ (by decide +kernel)
private theorem p1922543815607 : Nat.Prime 1922543815607 := pockCert 1922543815607 2 [(961271907803,1)] p961271907803 (by decide +kernel)
private theorem p1922590877243 : Nat.Prime 1922590877243 := pockCert 1922590877243 2 [(137327919803,1)] p137327919803 (by decide +kernel)
private theorem p1922655587933 : Nat.Prime 1922655587933 := pockCert 1922655587933 2 [(480663896983,1)] p480663896983 (by decide +kernel)
private theorem p1922781090557 : Nat.Prime 1922781090557 := pockCert 1922781090557 2 [(480695272639,1)] p480695272639 (by decide +kernel)
private theorem p1922828155097 : Nat.Prime 1922828155097 := pockCert 1922828155097 2 [(26185153,1)] p26185153 (by decide +kernel)
private theorem p1922890908713 : Nat.Prime 1922890908713 := pockCert 1922890908713 2 [(240361363589,1)] p240361363589 (by decide +kernel)
private theorem p1922896791917 : Nat.Prime 1922896791917 := pockCert 1922896791917 2 [(480724197979,1)] p480724197979 (by decide +kernel)
private theorem p1922937974597 : Nat.Prime 1922937974597 := pockCert 1922937974597 2 [(7669,1), (28403,1)] ⟨p7669, p28403⟩ (by decide +kernel)
private theorem p1922945818967 : Nat.Prime 1922945818967 := pockCert 1922945818967 2 [(961472909483,1)] p961472909483 (by decide +kernel)
private theorem p1922969352173 : Nat.Prime 1922969352173 := pockCert 1922969352173 2 [(289429463,1)] p289429463 (by decide +kernel)
private theorem p1922998768883 : Nat.Prime 1922998768883 := pockCert 1922998768883 2 [(961499384441,1)] p961499384441 (by decide +kernel)
private theorem p1923016419017 : Nat.Prime 1923016419017 := pockCert 1923016419017 2 [(233,1), (188707,1)] ⟨p233, p188707⟩ (by decide +kernel)
private theorem p1923132127457 : Nat.Prime 1923132127457 := pockCert 1923132127457 2 [(60097878983,1)] p60097878983 (by decide +kernel)
private theorem p1923149778203 : Nat.Prime 1923149778203 := pockCert 1923149778203 2 [(961574889101,1)] p961574889101 (by decide +kernel)
private theorem p1923181157507 : Nat.Prime 1923181157507 := pockCert 1923181157507 2 [(137370082679,1)] p137370082679 (by decide +kernel)
private theorem p1923220381997 : Nat.Prime 1923220381997 := pockCert 1923220381997 2 [(181641517,1)] p181641517 (by decide +kernel)
private theorem p1923243916883 : Nat.Prime 1923243916883 := pockCert 1923243916883 2 [(41809650367,1)] p41809650367 (by decide +kernel)
private theorem p1923361593473 : Nat.Prime 1923361593473 := pockCert 1923361593473 2 [(239,1), (197089,1)] ⟨p239, p197089⟩ (by decide +kernel)
private theorem p1923438085187 : Nat.Prime 1923438085187 := pockCert 1923438085187 2 [(33909913,1)] p33909913 (by decide +kernel)
private theorem p1923493003253 : Nat.Prime 1923493003253 := pockCert 1923493003253 2 [(480873250813,1)] p480873250813 (by decide +kernel)
private theorem p1923644031977 : Nat.Prime 1923644031977 := pockCert 1923644031977 2 [(332903,1), (722299,1)] ⟨p332903, p722299⟩ (by decide +kernel)
private theorem p1923675415313 : Nat.Prime 1923675415313 := pockCert 1923675415313 2 [(5032427,1)] p5032427 (by decide +kernel)
private theorem p1923691107077 : Nat.Prime 1923691107077 := pockCert 1923691107077 2 [(24699439,1)] p24699439 (by decide +kernel)
private theorem p1923832335833 : Nat.Prime 1923832335833 := pockCert 1923832335833 2 [(53714327,1)] p53714327 (by decide +kernel)
private theorem p1923869605397 : Nat.Prime 1923869605397 := pockCert 1923869605397 2 [(480967401349,1)] p480967401349 (by decide +kernel)
private theorem p1923887259527 : Nat.Prime 1923887259527 := pockCert 1923887259527 2 [(15121,1), (85621,1)] ⟨p15121, p85621⟩ (by decide +kernel)
private theorem p1923908836907 : Nat.Prime 1923908836907 := pockCert 1923908836907 2 [(117354449,1)] p117354449 (by decide +kernel)
private theorem p1923955915247 : Nat.Prime 1923955915247 := pockCert 1923955915247 2 [(47161,1), (180511,1)] ⟨p47161, p180511⟩ (by decide +kernel)
private theorem p1923957876857 : Nat.Prime 1923957876857 := pockCert 1923957876857 2 [(360561821,1)] p360561821 (by decide +kernel)
private theorem p1924002994163 : Nat.Prime 1924002994163 := pockCert 1924002994163 2 [(41826152047,1)] p41826152047 (by decide +kernel)
private theorem p1924004955797 : Nat.Prime 1924004955797 := pockCert 1924004955797 2 [(16058533,1)] p16058533 (by decide +kernel)
private theorem p1924075575287 : Nat.Prime 1924075575287 := pockCert 1924075575287 2 [(962037787643,1)] p962037787643 (by decide +kernel)
private theorem p1924097153723 : Nat.Prime 1924097153723 := pockCert 1924097153723 2 [(14358933983,1)] p14358933983 (by decide +kernel)
private theorem p1924114808897 : Nat.Prime 1924114808897 := pockCert 1924114808897 2 [(277,1), (218381,1)] ⟨p277, p218381⟩ (by decide +kernel)
private theorem p1924122655667 : Nat.Prime 1924122655667 := pockCert 1924122655667 2 [(92532589,1)] p92532589 (by decide +kernel)
private theorem p1924144234367 : Nat.Prime 1924144234367 := pockCert 1924144234367 2 [(962072117183,1)] p962072117183 (by decide +kernel)
private theorem p1924191315587 : Nat.Prime 1924191315587 := pockCert 1924191315587 2 [(41830245991,1)] p41830245991 (by decide +kernel)
private theorem p1924199162513 : Nat.Prime 1924199162513 := pockCert 1924199162513 2 [(19214323,1)] p19214323 (by decide +kernel)
private theorem p1924263900263 : Nat.Prime 1924263900263 := pockCert 1924263900263 2 [(5918299,1)] p5918299 (by decide +kernel)
private theorem p1924269785567 : Nat.Prime 1924269785567 := pockCert 1924269785567 2 [(3563291,1)] p3563291 (by decide +kernel)
private theorem p1924379646227 : Nat.Prime 1924379646227 := pockCert 1924379646227 2 [(2579597381,1)] p2579597381 (by decide +kernel)
private theorem p1924411035563 : Nat.Prime 1924411035563 := pockCert 1924411035563 2 [(3061,1), (287597,1)] ⟨p3061, p287597⟩ (by decide +kernel)
private theorem p1924426730327 : Nat.Prime 1924426730327 := pockCert 1924426730327 2 [(6596783,1)] p6596783 (by decide +kernel)
private theorem p1924497357557 : Nat.Prime 1924497357557 := pockCert 1924497357557 2 [(481124339389,1)] p481124339389 (by decide +kernel)
private theorem p1924505205107 : Nat.Prime 1924505205107 := pockCert 1924505205107 2 [(443,1), (585953,1)] ⟨p443, p585953⟩ (by decide +kernel)
private theorem p1924522862153 : Nat.Prime 1924522862153 := pockCert 1924522862153 2 [(211,1), (1311991,1)] ⟨p211, p1311991⟩ (by decide +kernel)
private theorem p1924544443097 : Nat.Prime 1924544443097 := pockCert 1924544443097 2 [(709,1), (121921,1)] ⟨p709, p121921⟩ (by decide +kernel)
private theorem p1924575833777 : Nat.Prime 1924575833777 := pockCert 1924575833777 2 [(182233,1), (660067,1)] ⟨p182233, p660067⟩ (by decide +kernel)
private theorem p1924593491147 : Nat.Prime 1924593491147 := pockCert 1924593491147 2 [(962296745573,1)] p962296745573 (by decide +kernel)
private theorem p1924622920277 : Nat.Prime 1924622920277 := pockCert 1924622920277 2 [(1025918401,1)] p1025918401 (by decide +kernel)
private theorem p1924664121437 : Nat.Prime 1924664121437 := pockCert 1924664121437 2 [(17043889,1)] p17043889 (by decide +kernel)
end H2PilotPrimes
namespace H2PilotBlock000
open H2Base H2Record
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private def packed : List (List Nat × List WidthRecord) := [
 ([1957014, 1957039, 1957042, 1957051, 1957102, 1957107, 1957147, 1957155, 1957159, 1957206, 1957227, 1957246, 1957254, 1957266, 1957302, 1957362, 1957374, 1957387, 1957402, 1957407, 1957411, 1957435, 1957459, 1957510, 1957515, 1957534, 1957554],[⟨1957014,[0],[4]⟩,
   ⟨1957016,[2],[2]⟩,
   ⟨1957017,[3],[4]⟩,
   ⟨1957018,[4],[4]⟩,
   ⟨1957040,[1],[2]⟩,
   ⟨1957041,[2],[4]⟩,
   ⟨1957042,[0],[4]⟩,
   ⟨1957044,[2],[2]⟩,
   ⟨1957045,[3, 6],[6, 7]⟩,
   ⟨1957052,[1],[2]⟩,
   ⟨1957053,[2],[4]⟩,
   ⟨1957054,[3],[4]⟩,
   ⟨1957102,[0],[4]⟩,
   ⟨1957104,[2],[2]⟩,
   ⟨1957108,[1],[2]⟩,
   ⟨1957109,[2],[2]⟩,
   ⟨1957110,[3],[4]⟩,
   ⟨1957148,[1],[2]⟩,
   ⟨1957149,[2],[4]⟩,
   ⟨1957150,[3],[4]⟩,
   ⟨1957156,[1],[2]⟩,
   ⟨1957157,[2],[2]⟩,
   ⟨1957158,[3],[4]⟩,
   ⟨1957160,[1],[2]⟩,
   ⟨1957161,[2],[4]⟩,
   ⟨1957162,[3],[4]⟩,
   ⟨1957206,[0],[4]⟩,
   ⟨1957208,[2],[2]⟩,
   ⟨1957209,[3],[4]⟩,
   ⟨1957210,[4],[4]⟩,
   ⟨1957228,[1],[2]⟩,
   ⟨1957229,[2],[2]⟩,
   ⟨1957230,[3],[4]⟩,
   ⟨1957246,[0],[4]⟩,
   ⟨1957248,[2],[2]⟩,
   ⟨1957254,[0],[4]⟩,
   ⟨1957256,[2],[2]⟩,
   ⟨1957257,[3],[4]⟩,
   ⟨1957258,[4],[4]⟩,
   ⟨1957266,[0],[4]⟩,
   ⟨1957268,[2],[2]⟩,
   ⟨1957269,[3],[4]⟩,
   ⟨1957270,[4],[4]⟩,
   ⟨1957302,[0],[4]⟩,
   ⟨1957304,[2],[2]⟩,
   ⟨1957305,[3],[4]⟩,
   ⟨1957306,[4],[4]⟩,
   ⟨1957362,[0],[4]⟩,
   ⟨1957364,[2],[2]⟩,
   ⟨1957365,[3],[4]⟩,
   ⟨1957366,[4],[4]⟩,
   ⟨1957374,[0],[4]⟩,
   ⟨1957376,[2],[2]⟩,
   ⟨1957377,[3],[4]⟩,
   ⟨1957378,[4],[4]⟩,
   ⟨1957388,[1],[2]⟩,
   ⟨1957389,[2],[4]⟩,
   ⟨1957390,[3],[4]⟩,
   ⟨1957402,[0],[4]⟩,
   ⟨1957404,[2],[2]⟩,
   ⟨1957408,[1],[2]⟩,
   ⟨1957409,[2],[2]⟩,
   ⟨1957410,[3],[4]⟩,
   ⟨1957412,[1],[2]⟩,
   ⟨1957413,[2],[4]⟩,
   ⟨1957414,[3],[4]⟩,
   ⟨1957436,[1],[2]⟩,
   ⟨1957437,[2],[4]⟩,
   ⟨1957438,[3],[4]⟩,
   ⟨1957460,[1],[2]⟩,
   ⟨1957461,[2],[4]⟩,
   ⟨1957462,[3],[4]⟩,
   ⟨1957510,[0],[4]⟩,
   ⟨1957512,[2],[2]⟩,
   ⟨1957516,[1],[2]⟩,
   ⟨1957517,[2],[2]⟩,
   ⟨1957518,[3],[4]⟩,
   ⟨1957534,[0],[4]⟩,
   ⟨1957536,[2],[2]⟩,
   ⟨1957554,[0],[4]⟩]),
 ([1957554, 1957555, 1957614, 1957642, 1957659, 1957671, 1957707, 1957722, 1957746, 1957774, 1957806, 1957810, 1957815, 1957831, 1957875, 1957914, 1958010, 1958034, 1958046, 1958047, 1958079, 1958082, 1958127, 1958142, 1958155],[⟨1957556,[1],[2]⟩,
   ⟨1957557,[2],[4]⟩,
   ⟨1957558,[3],[4]⟩,
   ⟨1957560,[5, 6],[6, 7]⟩,
   ⟨1957561,[6, 7],[6, 7]⟩,
   ⟨1957614,[0],[4]⟩,
   ⟨1957616,[2],[2]⟩,
   ⟨1957617,[3],[4]⟩,
   ⟨1957618,[4],[4]⟩,
   ⟨1957642,[0],[4]⟩,
   ⟨1957644,[2],[2]⟩,
   ⟨1957660,[1],[2]⟩,
   ⟨1957661,[2],[2]⟩,
   ⟨1957662,[3],[4]⟩,
   ⟨1957672,[1],[2]⟩,
   ⟨1957673,[2],[2]⟩,
   ⟨1957674,[3],[4]⟩,
   ⟨1957708,[1],[2]⟩,
   ⟨1957709,[2],[2]⟩,
   ⟨1957710,[3],[4]⟩,
   ⟨1957722,[0],[4]⟩,
   ⟨1957724,[2],[2]⟩,
   ⟨1957725,[3],[4]⟩,
   ⟨1957726,[4],[4]⟩,
   ⟨1957746,[0],[4]⟩,
   ⟨1957748,[2],[2]⟩,
   ⟨1957749,[3],[4]⟩,
   ⟨1957750,[4],[4]⟩,
   ⟨1957774,[0],[4]⟩,
   ⟨1957776,[2],[2]⟩,
   ⟨1957806,[0],[4]⟩,
   ⟨1957808,[2],[2]⟩,
   ⟨1957809,[3],[4]⟩,
   ⟨1957810,[0],[4]⟩,
   ⟨1957812,[2],[2]⟩,
   ⟨1957813,[3, 7],[6, 7]⟩,
   ⟨1957814,[4, 8],[7, 8]⟩,
   ⟨1957816,[1],[2]⟩,
   ⟨1957817,[2],[2]⟩,
   ⟨1957818,[3],[4]⟩,
   ⟨1957832,[1],[2]⟩,
   ⟨1957833,[2],[4]⟩,
   ⟨1957834,[3],[4]⟩,
   ⟨1957876,[1],[2]⟩,
   ⟨1957877,[2],[2]⟩,
   ⟨1957878,[3],[4]⟩,
   ⟨1957914,[0],[4]⟩,
   ⟨1957916,[2],[2]⟩,
   ⟨1957917,[3],[4]⟩,
   ⟨1957918,[4],[4]⟩,
   ⟨1958010,[0],[4]⟩,
   ⟨1958012,[2],[2]⟩,
   ⟨1958013,[3],[4]⟩,
   ⟨1958014,[4],[4]⟩,
   ⟨1958034,[0],[4]⟩,
   ⟨1958036,[2],[2]⟩,
   ⟨1958037,[3],[4]⟩,
   ⟨1958038,[4],[4]⟩,
   ⟨1958046,[0],[4]⟩,
   ⟨1958048,[1],[2]⟩,
   ⟨1958049,[2],[4]⟩,
   ⟨1958050,[3],[4]⟩,
   ⟨1958052,[5, 6],[6, 7]⟩,
   ⟨1958053,[6, 7],[6, 7]⟩,
   ⟨1958054,[7, 8],[7, 8]⟩,
   ⟨1958080,[1],[2]⟩,
   ⟨1958081,[2],[2]⟩,
   ⟨1958082,[0],[4]⟩,
   ⟨1958084,[2],[2]⟩,
   ⟨1958085,[3],[4]⟩,
   ⟨1958086,[4],[4]⟩,
   ⟨1958128,[1],[2]⟩,
   ⟨1958129,[2],[2]⟩,
   ⟨1958130,[3],[4]⟩,
   ⟨1958142,[0],[4]⟩,
   ⟨1958144,[2],[2]⟩,
   ⟨1958145,[3],[4]⟩,
   ⟨1958146,[4],[4]⟩,
   ⟨1958156,[1],[2]⟩,
   ⟨1958157,[2],[4]⟩]),
 ([1958155, 1958175, 1958190, 1958194, 1958215, 1958239, 1958266, 1958274, 1958286, 1958302, 1958326, 1958431, 1958442, 1958466, 1958475, 1958535, 1958551, 1958554, 1958566, 1958571, 1958614, 1958635, 1958655, 1958659, 1958682, 1958830, 1958850, 1958851],[⟨1958158,[3],[4]⟩,
   ⟨1958176,[1],[2]⟩,
   ⟨1958177,[2],[2]⟩,
   ⟨1958178,[3],[4]⟩,
   ⟨1958190,[0],[4]⟩,
   ⟨1958192,[2],[2]⟩,
   ⟨1958193,[3],[4]⟩,
   ⟨1958194,[0],[4]⟩,
   ⟨1958196,[2],[2]⟩,
   ⟨1958197,[3, 7],[6, 7]⟩,
   ⟨1958198,[4, 8],[7, 8]⟩,
   ⟨1958216,[1],[2]⟩,
   ⟨1958217,[2],[4]⟩,
   ⟨1958218,[3],[4]⟩,
   ⟨1958240,[1],[2]⟩,
   ⟨1958241,[2],[4]⟩,
   ⟨1958242,[3],[4]⟩,
   ⟨1958266,[0],[4]⟩,
   ⟨1958268,[2],[2]⟩,
   ⟨1958274,[0],[4]⟩,
   ⟨1958276,[2],[2]⟩,
   ⟨1958277,[3],[4]⟩,
   ⟨1958278,[4],[4]⟩,
   ⟨1958286,[0],[4]⟩,
   ⟨1958288,[2],[2]⟩,
   ⟨1958289,[3],[4]⟩,
   ⟨1958290,[4],[4]⟩,
   ⟨1958302,[0],[4]⟩,
   ⟨1958304,[2],[2]⟩,
   ⟨1958326,[0],[4]⟩,
   ⟨1958328,[2],[2]⟩,
   ⟨1958432,[1],[2]⟩,
   ⟨1958433,[2],[4]⟩,
   ⟨1958434,[3],[4]⟩,
   ⟨1958442,[0],[4]⟩,
   ⟨1958444,[2],[2]⟩,
   ⟨1958445,[3],[4]⟩,
   ⟨1958446,[4],[4]⟩,
   ⟨1958466,[0],[4]⟩,
   ⟨1958468,[2],[2]⟩,
   ⟨1958469,[3],[4]⟩,
   ⟨1958470,[4],[4]⟩,
   ⟨1958476,[1],[2]⟩,
   ⟨1958477,[2],[2]⟩,
   ⟨1958478,[3],[4]⟩,
   ⟨1958536,[1],[2]⟩,
   ⟨1958537,[2],[2]⟩,
   ⟨1958538,[3],[4]⟩,
   ⟨1958552,[1],[2]⟩,
   ⟨1958553,[2],[4]⟩,
   ⟨1958554,[0],[4]⟩,
   ⟨1958556,[2],[2]⟩,
   ⟨1958557,[3, 6],[6, 7]⟩,
   ⟨1958558,[4, 7],[7, 8]⟩,
   ⟨1958566,[0],[4]⟩,
   ⟨1958568,[2],[2]⟩,
   ⟨1958572,[1],[2]⟩,
   ⟨1958573,[2],[2]⟩,
   ⟨1958574,[3],[4]⟩,
   ⟨1958614,[0],[4]⟩,
   ⟨1958616,[2],[2]⟩,
   ⟨1958636,[1],[2]⟩,
   ⟨1958637,[2],[4]⟩,
   ⟨1958638,[3],[4]⟩,
   ⟨1958656,[1],[2]⟩,
   ⟨1958657,[2],[2]⟩,
   ⟨1958658,[3],[4]⟩,
   ⟨1958660,[1],[2]⟩,
   ⟨1958661,[2],[4]⟩,
   ⟨1958662,[3],[4]⟩,
   ⟨1958682,[0],[4]⟩,
   ⟨1958684,[2],[2]⟩,
   ⟨1958685,[3],[4]⟩,
   ⟨1958686,[4],[4]⟩,
   ⟨1958830,[0],[4]⟩,
   ⟨1958832,[2],[2]⟩,
   ⟨1958850,[0],[4]⟩,
   ⟨1958852,[1],[2]⟩,
   ⟨1958853,[2],[4]⟩,
   ⟨1958854,[3],[4]⟩]),
 ([1958850, 1958851, 1958859, 1958862, 1958886, 1958895, 1958907, 1958914, 1958919, 1958926, 1958934, 1958979, 1958995, 1959010, 1959027, 1959030, 1959054, 1959067, 1959070, 1959087, 1959106, 1959135, 1959150, 1959162, 1959174, 1959210, 1959246],[⟨1958856,[5, 6],[6, 7]⟩,
   ⟨1958857,[6, 7],[6, 7]⟩,
   ⟨1958858,[7, 8],[7, 8]⟩,
   ⟨1958860,[1],[2]⟩,
   ⟨1958861,[2],[2]⟩,
   ⟨1958862,[0],[4]⟩,
   ⟨1958864,[2],[2]⟩,
   ⟨1958865,[3],[4]⟩,
   ⟨1958866,[4],[4]⟩,
   ⟨1958886,[0],[4]⟩,
   ⟨1958888,[2],[2]⟩,
   ⟨1958889,[3],[4]⟩,
   ⟨1958890,[4],[4]⟩,
   ⟨1958896,[1],[2]⟩,
   ⟨1958897,[2],[2]⟩,
   ⟨1958898,[3],[4]⟩,
   ⟨1958908,[1],[2]⟩,
   ⟨1958909,[2],[2]⟩,
   ⟨1958910,[3],[4]⟩,
   ⟨1958914,[0],[4]⟩,
   ⟨1958916,[2],[2]⟩,
   ⟨1958920,[1],[2]⟩,
   ⟨1958921,[2],[2]⟩,
   ⟨1958922,[3],[4]⟩,
   ⟨1958926,[0],[4]⟩,
   ⟨1958928,[2],[2]⟩,
   ⟨1958934,[0],[4]⟩,
   ⟨1958936,[2],[2]⟩,
   ⟨1958937,[3],[4]⟩,
   ⟨1958938,[4],[4]⟩,
   ⟨1958980,[1],[2]⟩,
   ⟨1958981,[2],[2]⟩,
   ⟨1958982,[3],[4]⟩,
   ⟨1958996,[1],[2]⟩,
   ⟨1958997,[2],[4]⟩,
   ⟨1958998,[3],[4]⟩,
   ⟨1959010,[0],[4]⟩,
   ⟨1959012,[2],[2]⟩,
   ⟨1959028,[1],[2]⟩,
   ⟨1959029,[2],[2]⟩,
   ⟨1959030,[0],[4]⟩,
   ⟨1959032,[2],[2]⟩,
   ⟨1959033,[3],[4]⟩,
   ⟨1959034,[4],[4]⟩,
   ⟨1959054,[0],[4]⟩,
   ⟨1959056,[2],[2]⟩,
   ⟨1959057,[3],[4]⟩,
   ⟨1959058,[4],[4]⟩,
   ⟨1959068,[1],[2]⟩,
   ⟨1959069,[2],[4]⟩,
   ⟨1959070,[0],[4]⟩,
   ⟨1959072,[2],[2]⟩,
   ⟨1959073,[3, 6],[6, 7]⟩,
   ⟨1959074,[4, 7],[7, 8]⟩,
   ⟨1959088,[1],[2]⟩,
   ⟨1959089,[2],[2]⟩,
   ⟨1959090,[3],[4]⟩,
   ⟨1959106,[0],[4]⟩,
   ⟨1959108,[2],[2]⟩,
   ⟨1959136,[1],[2]⟩,
   ⟨1959137,[2],[2]⟩,
   ⟨1959138,[3],[4]⟩,
   ⟨1959150,[0],[4]⟩,
   ⟨1959152,[2],[2]⟩,
   ⟨1959153,[3],[4]⟩,
   ⟨1959154,[4],[4]⟩,
   ⟨1959162,[0],[4]⟩,
   ⟨1959164,[2],[2]⟩,
   ⟨1959165,[3],[4]⟩,
   ⟨1959166,[4],[4]⟩,
   ⟨1959174,[0],[4]⟩,
   ⟨1959176,[2],[2]⟩,
   ⟨1959177,[3],[4]⟩,
   ⟨1959178,[4],[4]⟩,
   ⟨1959210,[0],[4]⟩,
   ⟨1959212,[2],[2]⟩,
   ⟨1959213,[3],[4]⟩,
   ⟨1959214,[4],[4]⟩,
   ⟨1959246,[0],[4]⟩,
   ⟨1959248,[2],[2]⟩]),
 ([1959246, 1959259, 1959282, 1959322, 1959351, 1959379, 1959391, 1959411, 1959439, 1959442, 1959450, 1959495, 1959514, 1959531, 1959567, 1959606, 1959627, 1959634, 1959666, 1959667, 1959706, 1959751, 1959790, 1959799, 1959819, 1959822, 1959850, 1959862, 1959907],[⟨1959249,[3],[4]⟩,
   ⟨1959250,[4],[4]⟩,
   ⟨1959260,[1],[2]⟩,
   ⟨1959261,[2],[4]⟩,
   ⟨1959262,[3],[4]⟩,
   ⟨1959282,[0],[4]⟩,
   ⟨1959284,[2],[2]⟩,
   ⟨1959285,[3],[4]⟩,
   ⟨1959286,[4],[4]⟩,
   ⟨1959322,[0],[4]⟩,
   ⟨1959324,[2],[2]⟩,
   ⟨1959352,[1],[2]⟩,
   ⟨1959353,[2],[2]⟩,
   ⟨1959354,[3],[4]⟩,
   ⟨1959380,[1],[2]⟩,
   ⟨1959381,[2],[4]⟩,
   ⟨1959382,[3],[4]⟩,
   ⟨1959392,[1],[2]⟩,
   ⟨1959393,[2],[4]⟩,
   ⟨1959394,[3],[4]⟩,
   ⟨1959412,[1],[2]⟩,
   ⟨1959413,[2],[2]⟩,
   ⟨1959414,[3],[4]⟩,
   ⟨1959440,[1],[2]⟩,
   ⟨1959441,[2],[4]⟩,
   ⟨1959442,[0],[4]⟩,
   ⟨1959444,[2],[2]⟩,
   ⟨1959445,[3, 6],[6, 7]⟩,
   ⟨1959450,[0],[4]⟩,
   ⟨1959452,[2],[2]⟩,
   ⟨1959453,[3],[4]⟩,
   ⟨1959454,[4],[4]⟩,
   ⟨1959496,[1],[2]⟩,
   ⟨1959497,[2],[2]⟩,
   ⟨1959498,[3],[4]⟩,
   ⟨1959514,[0],[4]⟩,
   ⟨1959516,[2],[2]⟩,
   ⟨1959532,[1],[2]⟩,
   ⟨1959533,[2],[2]⟩,
   ⟨1959534,[3],[4]⟩,
   ⟨1959568,[1],[2]⟩,
   ⟨1959569,[2],[2]⟩,
   ⟨1959570,[3],[4]⟩,
   ⟨1959606,[0],[4]⟩,
   ⟨1959608,[2],[2]⟩,
   ⟨1959609,[3],[4]⟩,
   ⟨1959610,[4],[4]⟩,
   ⟨1959628,[1],[2]⟩,
   ⟨1959629,[2],[2]⟩,
   ⟨1959630,[3],[4]⟩,
   ⟨1959634,[0],[4]⟩,
   ⟨1959636,[2],[2]⟩,
   ⟨1959666,[0],[4]⟩,
   ⟨1959668,[1],[2]⟩,
   ⟨1959669,[2],[4]⟩,
   ⟨1959670,[3],[4]⟩,
   ⟨1959672,[5, 6],[6, 7]⟩,
   ⟨1959673,[6, 7],[6, 7]⟩,
   ⟨1959674,[7, 8],[7, 8]⟩,
   ⟨1959706,[0],[4]⟩,
   ⟨1959708,[2],[2]⟩,
   ⟨1959752,[1],[2]⟩,
   ⟨1959753,[2],[4]⟩,
   ⟨1959754,[3],[4]⟩,
   ⟨1959790,[0],[4]⟩,
   ⟨1959792,[2],[2]⟩,
   ⟨1959800,[1],[2]⟩,
   ⟨1959801,[2],[4]⟩,
   ⟨1959802,[3],[4]⟩,
   ⟨1959820,[1],[2]⟩,
   ⟨1959821,[2],[2]⟩,
   ⟨1959822,[0],[4]⟩,
   ⟨1959824,[2],[2]⟩,
   ⟨1959825,[3],[4]⟩,
   ⟨1959826,[4],[4]⟩,
   ⟨1959850,[0],[4]⟩,
   ⟨1959852,[2],[2]⟩,
   ⟨1959862,[0],[4]⟩,
   ⟨1959864,[2],[2]⟩,
   ⟨1959908,[1],[2]⟩]),
 ([1959907, 1959967, 1959979, 1959999, 1960006, 1960015, 1960039, 1960047, 1960050, 1960066, 1960074, 1960099, 1960111, 1960131, 1960147, 1960150, 1960162, 1960170, 1960171, 1960219, 1960270, 1960306, 1960347, 1960351, 1960354, 1960371, 1960386, 1960414],[⟨1959909,[2],[4]⟩,
   ⟨1959910,[3],[4]⟩,
   ⟨1959968,[1],[2]⟩,
   ⟨1959969,[2],[4]⟩,
   ⟨1959970,[3],[4]⟩,
   ⟨1959980,[1],[2]⟩,
   ⟨1959981,[2],[4]⟩,
   ⟨1959982,[3],[4]⟩,
   ⟨1960000,[1],[2]⟩,
   ⟨1960001,[2],[2]⟩,
   ⟨1960002,[3],[4]⟩,
   ⟨1960006,[0],[4]⟩,
   ⟨1960008,[2],[2]⟩,
   ⟨1960016,[1],[2]⟩,
   ⟨1960017,[2],[4]⟩,
   ⟨1960018,[3],[4]⟩,
   ⟨1960040,[1],[2]⟩,
   ⟨1960041,[2],[4]⟩,
   ⟨1960042,[3],[4]⟩,
   ⟨1960048,[1],[2]⟩,
   ⟨1960049,[2],[2]⟩,
   ⟨1960050,[0],[4]⟩,
   ⟨1960052,[2],[2]⟩,
   ⟨1960053,[3],[4]⟩,
   ⟨1960054,[4],[4]⟩,
   ⟨1960066,[0],[4]⟩,
   ⟨1960068,[2],[2]⟩,
   ⟨1960074,[0],[4]⟩,
   ⟨1960076,[2],[2]⟩,
   ⟨1960077,[3],[4]⟩,
   ⟨1960078,[4],[4]⟩,
   ⟨1960100,[1],[2]⟩,
   ⟨1960101,[2],[4]⟩,
   ⟨1960102,[3],[4]⟩,
   ⟨1960112,[1],[2]⟩,
   ⟨1960113,[2],[4]⟩,
   ⟨1960114,[3],[4]⟩,
   ⟨1960132,[1],[2]⟩,
   ⟨1960133,[2],[2]⟩,
   ⟨1960134,[3],[4]⟩,
   ⟨1960148,[1],[2]⟩,
   ⟨1960149,[2],[4]⟩,
   ⟨1960150,[0],[4]⟩,
   ⟨1960152,[2],[2]⟩,
   ⟨1960153,[3, 6],[6, 7]⟩,
   ⟨1960154,[4, 7],[7, 8]⟩,
   ⟨1960162,[0],[4]⟩,
   ⟨1960164,[2],[2]⟩,
   ⟨1960170,[0],[4]⟩,
   ⟨1960172,[1],[2]⟩,
   ⟨1960173,[2],[4]⟩,
   ⟨1960174,[3],[4]⟩,
   ⟨1960176,[5, 6],[6, 7]⟩,
   ⟨1960177,[6, 7],[6, 7]⟩,
   ⟨1960178,[7, 8],[7, 8]⟩,
   ⟨1960220,[1],[2]⟩,
   ⟨1960221,[2],[4]⟩,
   ⟨1960222,[3],[4]⟩,
   ⟨1960270,[0],[4]⟩,
   ⟨1960272,[2],[2]⟩,
   ⟨1960306,[0],[4]⟩,
   ⟨1960308,[2],[2]⟩,
   ⟨1960348,[1],[2]⟩,
   ⟨1960349,[2],[2]⟩,
   ⟨1960350,[3],[4]⟩,
   ⟨1960352,[1],[2]⟩,
   ⟨1960353,[2],[4]⟩,
   ⟨1960354,[0],[4]⟩,
   ⟨1960356,[2],[2]⟩,
   ⟨1960357,[3, 6],[6, 7]⟩,
   ⟨1960358,[4, 7],[7, 8]⟩,
   ⟨1960372,[1],[2]⟩,
   ⟨1960373,[2],[2]⟩,
   ⟨1960374,[3],[4]⟩,
   ⟨1960386,[0],[4]⟩,
   ⟨1960388,[2],[2]⟩,
   ⟨1960389,[3],[4]⟩,
   ⟨1960390,[4],[4]⟩,
   ⟨1960414,[0],[4]⟩,
   ⟨1960416,[2],[2]⟩]),
 ([1960419, 1960459, 1960462, 1960471, 1960482, 1960510, 1960522, 1960534, 1960555, 1960590, 1960627, 1960687, 1960699, 1960719, 1960722, 1960746, 1960747, 1960791, 1960794, 1960822, 1960834, 1960846, 1960851, 1960875, 1960890, 1960914, 1960947, 1961011],[⟨1960420,[1],[2]⟩,
   ⟨1960421,[2],[2]⟩,
   ⟨1960422,[3],[4]⟩,
   ⟨1960460,[1],[2]⟩,
   ⟨1960461,[2],[4]⟩,
   ⟨1960462,[0],[4]⟩,
   ⟨1960464,[2],[2]⟩,
   ⟨1960465,[3, 6],[6, 7]⟩,
   ⟨1960472,[1],[2]⟩,
   ⟨1960473,[2],[4]⟩,
   ⟨1960474,[3],[4]⟩,
   ⟨1960482,[0],[4]⟩,
   ⟨1960484,[2],[2]⟩,
   ⟨1960485,[3],[4]⟩,
   ⟨1960486,[4],[4]⟩,
   ⟨1960510,[0],[4]⟩,
   ⟨1960512,[2],[2]⟩,
   ⟨1960522,[0],[4]⟩,
   ⟨1960524,[2],[2]⟩,
   ⟨1960534,[0],[4]⟩,
   ⟨1960536,[2],[2]⟩,
   ⟨1960556,[1],[2]⟩,
   ⟨1960557,[2],[4]⟩,
   ⟨1960558,[3],[4]⟩,
   ⟨1960590,[0],[4]⟩,
   ⟨1960592,[2],[2]⟩,
   ⟨1960593,[3],[4]⟩,
   ⟨1960594,[4],[4]⟩,
   ⟨1960628,[1],[2]⟩,
   ⟨1960629,[2],[4]⟩,
   ⟨1960630,[3],[4]⟩,
   ⟨1960688,[1],[2]⟩,
   ⟨1960689,[2],[4]⟩,
   ⟨1960690,[3],[4]⟩,
   ⟨1960700,[1],[2]⟩,
   ⟨1960701,[2],[4]⟩,
   ⟨1960702,[3],[4]⟩,
   ⟨1960720,[1],[2]⟩,
   ⟨1960721,[2],[2]⟩,
   ⟨1960722,[0],[4]⟩,
   ⟨1960724,[2],[2]⟩,
   ⟨1960725,[3],[4]⟩,
   ⟨1960726,[4],[4]⟩,
   ⟨1960746,[0],[4]⟩,
   ⟨1960748,[1],[2]⟩,
   ⟨1960749,[2],[4]⟩,
   ⟨1960750,[3],[4]⟩,
   ⟨1960752,[5, 6],[6, 7]⟩,
   ⟨1960753,[6, 7],[6, 7]⟩,
   ⟨1960754,[7, 8],[7, 8]⟩,
   ⟨1960792,[1],[2]⟩,
   ⟨1960793,[2],[2]⟩,
   ⟨1960794,[0],[4]⟩,
   ⟨1960796,[2],[2]⟩,
   ⟨1960797,[3],[4]⟩,
   ⟨1960798,[4],[4]⟩,
   ⟨1960822,[0],[4]⟩,
   ⟨1960824,[2],[2]⟩,
   ⟨1960834,[0],[4]⟩,
   ⟨1960836,[2],[2]⟩,
   ⟨1960846,[0],[4]⟩,
   ⟨1960848,[2],[2]⟩,
   ⟨1960852,[1],[2]⟩,
   ⟨1960853,[2],[2]⟩,
   ⟨1960854,[3],[4]⟩,
   ⟨1960876,[1],[2]⟩,
   ⟨1960877,[2],[2]⟩,
   ⟨1960878,[3],[4]⟩,
   ⟨1960890,[0],[4]⟩,
   ⟨1960892,[2],[2]⟩,
   ⟨1960893,[3],[4]⟩,
   ⟨1960894,[4],[4]⟩,
   ⟨1960914,[0],[4]⟩,
   ⟨1960916,[2],[2]⟩,
   ⟨1960917,[3],[4]⟩,
   ⟨1960918,[4],[4]⟩,
   ⟨1960948,[1],[2]⟩,
   ⟨1960949,[2],[2]⟩,
   ⟨1960950,[3],[4]⟩,
   ⟨1961012,[1],[2]⟩]),
 ([1961011, 1961035, 1961067, 1961070, 1961091, 1961095, 1961107, 1961122, 1961131, 1961190, 1961199, 1961215, 1961235, 1961247, 1961307, 1961346, 1961374, 1961451, 1961467, 1961475, 1961547, 1961566, 1961575, 1961586, 1961610, 1961611, 1961634, 1961635],[⟨1961013,[2],[4]⟩,
   ⟨1961014,[3],[4]⟩,
   ⟨1961036,[1],[2]⟩,
   ⟨1961037,[2],[4]⟩,
   ⟨1961038,[3],[4]⟩,
   ⟨1961068,[1],[2]⟩,
   ⟨1961069,[2],[2]⟩,
   ⟨1961070,[0],[4]⟩,
   ⟨1961072,[2],[2]⟩,
   ⟨1961073,[3],[4]⟩,
   ⟨1961074,[4],[4]⟩,
   ⟨1961092,[1],[2]⟩,
   ⟨1961093,[2],[2]⟩,
   ⟨1961094,[3],[4]⟩,
   ⟨1961096,[1],[2]⟩,
   ⟨1961097,[2],[4]⟩,
   ⟨1961098,[3],[4]⟩,
   ⟨1961108,[1],[2]⟩,
   ⟨1961109,[2],[4]⟩,
   ⟨1961110,[3],[4]⟩,
   ⟨1961122,[0],[4]⟩,
   ⟨1961124,[2],[2]⟩,
   ⟨1961132,[1],[2]⟩,
   ⟨1961133,[2],[4]⟩,
   ⟨1961134,[3],[4]⟩,
   ⟨1961190,[0],[4]⟩,
   ⟨1961192,[2],[2]⟩,
   ⟨1961193,[3],[4]⟩,
   ⟨1961194,[4],[4]⟩,
   ⟨1961200,[1],[2]⟩,
   ⟨1961201,[2],[2]⟩,
   ⟨1961202,[3],[4]⟩,
   ⟨1961216,[1],[2]⟩,
   ⟨1961217,[2],[4]⟩,
   ⟨1961218,[3],[4]⟩,
   ⟨1961236,[1],[2]⟩,
   ⟨1961237,[2],[2]⟩,
   ⟨1961238,[3],[4]⟩,
   ⟨1961248,[1],[2]⟩,
   ⟨1961249,[2],[2]⟩,
   ⟨1961250,[3],[4]⟩,
   ⟨1961308,[1],[2]⟩,
   ⟨1961309,[2],[2]⟩,
   ⟨1961310,[3],[4]⟩,
   ⟨1961346,[0],[4]⟩,
   ⟨1961348,[2],[2]⟩,
   ⟨1961349,[3],[4]⟩,
   ⟨1961350,[4],[4]⟩,
   ⟨1961374,[0],[4]⟩,
   ⟨1961376,[2],[2]⟩,
   ⟨1961452,[1],[2]⟩,
   ⟨1961453,[2],[2]⟩,
   ⟨1961454,[3],[4]⟩,
   ⟨1961468,[1],[2]⟩,
   ⟨1961469,[2],[4]⟩,
   ⟨1961470,[3],[4]⟩,
   ⟨1961476,[1],[2]⟩,
   ⟨1961477,[2],[2]⟩,
   ⟨1961478,[3],[4]⟩,
   ⟨1961548,[1],[2]⟩,
   ⟨1961549,[2],[2]⟩,
   ⟨1961550,[3],[4]⟩,
   ⟨1961566,[0],[4]⟩,
   ⟨1961568,[2],[2]⟩,
   ⟨1961576,[1],[2]⟩,
   ⟨1961577,[2],[4]⟩,
   ⟨1961578,[3],[4]⟩,
   ⟨1961586,[0],[4]⟩,
   ⟨1961588,[2],[2]⟩,
   ⟨1961589,[3],[4]⟩,
   ⟨1961590,[4],[4]⟩,
   ⟨1961610,[0],[4]⟩,
   ⟨1961612,[1],[2]⟩,
   ⟨1961613,[2],[4]⟩,
   ⟨1961614,[3],[4]⟩,
   ⟨1961616,[5, 6],[6, 7]⟩,
   ⟨1961617,[6, 7],[6, 7]⟩,
   ⟨1961618,[7, 8],[7, 8]⟩,
   ⟨1961634,[0],[4]⟩,
   ⟨1961636,[1],[2]⟩]),
 ([1961634, 1961635, 1961671, 1961682, 1961691, 1961695, 1961706, 1961730, 1961734, 1961767, 1961770, 1961826, 1961842, 1961850, 1961886, 1961890, 1961899, 1961910, 1961926, 1961935, 1961950, 1961971],[⟨1961637,[2],[4]⟩,
   ⟨1961638,[3],[4]⟩,
   ⟨1961640,[5, 6],[6, 7]⟩,
   ⟨1961641,[6, 7],[6, 7]⟩,
   ⟨1961672,[1],[2]⟩,
   ⟨1961673,[2],[4]⟩,
   ⟨1961674,[3],[4]⟩,
   ⟨1961682,[0],[4]⟩,
   ⟨1961684,[2],[2]⟩,
   ⟨1961685,[3],[4]⟩,
   ⟨1961686,[4],[4]⟩,
   ⟨1961692,[1],[2]⟩,
   ⟨1961693,[2],[2]⟩,
   ⟨1961694,[3],[4]⟩,
   ⟨1961696,[1],[2]⟩,
   ⟨1961697,[2],[4]⟩,
   ⟨1961698,[3],[4]⟩,
   ⟨1961706,[0],[4]⟩,
   ⟨1961708,[2],[2]⟩,
   ⟨1961709,[3],[4]⟩,
   ⟨1961710,[4],[4]⟩,
   ⟨1961730,[0],[4]⟩,
   ⟨1961732,[2],[2]⟩,
   ⟨1961733,[3],[4]⟩,
   ⟨1961734,[0],[4]⟩,
   ⟨1961736,[2],[2]⟩,
   ⟨1961737,[3, 7],[6, 7]⟩,
   ⟨1961738,[4, 8],[7, 8]⟩,
   ⟨1961768,[1],[2]⟩,
   ⟨1961769,[2],[4]⟩,
   ⟨1961770,[0],[4]⟩,
   ⟨1961772,[2],[2]⟩,
   ⟨1961773,[3, 6],[6, 7]⟩,
   ⟨1961774,[4, 7],[7, 8]⟩,
   ⟨1961826,[0],[4]⟩,
   ⟨1961828,[2],[2]⟩,
   ⟨1961829,[3],[4]⟩,
   ⟨1961830,[4],[4]⟩,
   ⟨1961842,[0],[4]⟩,
   ⟨1961844,[2],[2]⟩,
   ⟨1961850,[0],[4]⟩,
   ⟨1961852,[2],[2]⟩,
   ⟨1961853,[3],[4]⟩,
   ⟨1961854,[4],[4]⟩,
   ⟨1961886,[0],[4]⟩,
   ⟨1961888,[2],[2]⟩,
   ⟨1961889,[3],[4]⟩,
   ⟨1961890,[0],[4]⟩,
   ⟨1961892,[2],[2]⟩,
   ⟨1961893,[3, 7],[6, 7]⟩,
   ⟨1961894,[4, 8],[7, 8]⟩,
   ⟨1961900,[1],[2]⟩,
   ⟨1961901,[2],[4]⟩,
   ⟨1961902,[3],[4]⟩,
   ⟨1961910,[0],[4]⟩,
   ⟨1961912,[2],[2]⟩,
   ⟨1961913,[3],[4]⟩,
   ⟨1961914,[4],[4]⟩,
   ⟨1961926,[0],[4]⟩,
   ⟨1961928,[2],[2]⟩,
   ⟨1961936,[1],[2]⟩,
   ⟨1961937,[2],[4]⟩,
   ⟨1961938,[3],[4]⟩,
   ⟨1961950,[0],[4]⟩,
   ⟨1961952,[2],[2]⟩,
   ⟨1961972,[1],[2]⟩,
   ⟨1961973,[2],[4]⟩,
   ⟨1961974,[3],[4]⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem Ap0 : ∀ n ∈ (packed[0]?.getD ([], [])).1, ((n^2-n+4)/2).Prime := by
  intro n hn
  change n ∈ [1957014, 1957039, 1957042, 1957051, 1957102, 1957107, 1957147, 1957155, 1957159, 1957206, 1957227, 1957246, 1957254, 1957266, 1957302, 1957362, 1957374, 1957387, 1957402, 1957407, 1957411, 1957435, 1957459, 1957510, 1957515, 1957534, 1957554] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1914950919593
  · exact H2PilotPrimes.p1914999845243
  · exact H2PilotPrimes.p1915005716363
  · exact H2PilotPrimes.p1915023329777
  · exact H2PilotPrimes.p1915123140653
  · exact H2PilotPrimes.p1915132926173
  · exact H2PilotPrimes.p1915211211233
  · exact H2PilotPrimes.p1915226868437
  · exact H2PilotPrimes.p1915234697063
  · exact H2PilotPrimes.p1915326684617
  · exact H2PilotPrimes.p1915367786153
  · exact H2PilotPrimes.p1915404973637
  · exact H2PilotPrimes.p1915420631633
  · exact H2PilotPrimes.p1915444118747
  · exact H2PilotPrimes.p1915514580953
  · exact H2PilotPrimes.p1915632020843
  · exact H2PilotPrimes.p1915655509253
  · exact H2PilotPrimes.p1915680955193
  · exact H2PilotPrimes.p1915710316103
  · exact H2PilotPrimes.p1915720103123
  · exact H2PilotPrimes.p1915727932757
  · exact H2PilotPrimes.p1915774910897
  · exact H2PilotPrimes.p1915821889613
  · exact H2PilotPrimes.p1915921721297
  · exact H2PilotPrimes.p1915931508857
  · exact H2PilotPrimes.p1915968701813
  · exact H2PilotPrimes.p1916007852683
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
  change n ∈ [1957554, 1957555, 1957614, 1957642, 1957659, 1957671, 1957707, 1957722, 1957746, 1957774, 1957806, 1957810, 1957815, 1957831, 1957875, 1957914, 1958010, 1958034, 1958046, 1958047, 1958079, 1958082, 1958127, 1958142, 1958155] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1916007852683
  · exact H2PilotPrimes.p1916009810237
  · exact H2PilotPrimes.p1916125307693
  · exact H2PilotPrimes.p1916180121263
  · exact H2PilotPrimes.p1916213401313
  · exact H2PilotPrimes.p1916236893287
  · exact H2PilotPrimes.p1916307370073
  · exact H2PilotPrimes.p1916336735783
  · exact H2PilotPrimes.p1916383721387
  · exact H2PilotPrimes.p1916438538653
  · exact H2PilotPrimes.p1916501187917
  · exact H2PilotPrimes.p1916509019147
  · exact H2PilotPrimes.p1916518808207
  · exact H2PilotPrimes.p1916550133367
  · exact H2PilotPrimes.p1916636278877
  · exact H2PilotPrimes.p1916712636743
  · exact H2PilotPrimes.p1916900601047
  · exact H2PilotPrimes.p1916947593563
  · exact H2PilotPrimes.p1916971090037
  · exact H2PilotPrimes.p1916973048083
  · exact H2PilotPrimes.p1917035706083
  · exact H2PilotPrimes.p1917041580323
  · exact H2PilotPrimes.p1917129695003
  · exact H2PilotPrimes.p1917159067013
  · exact H2PilotPrimes.p1917184522937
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
  change n ∈ [1958155, 1958175, 1958190, 1958194, 1958215, 1958239, 1958266, 1958274, 1958286, 1958302, 1958326, 1958431, 1958442, 1958466, 1958475, 1958535, 1958551, 1958554, 1958566, 1958571, 1958614, 1958635, 1958655, 1958659, 1958682, 1958830, 1958850, 1958851] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1917184522937
  · exact H2PilotPrimes.p1917223686227
  · exact H2PilotPrimes.p1917253058957
  · exact H2PilotPrimes.p1917260891723
  · exact H2PilotPrimes.p1917302014007
  · exact H2PilotPrimes.p1917349011443
  · exact H2PilotPrimes.p1917401884247
  · exact H2PilotPrimes.p1917417550403
  · exact H2PilotPrimes.p1917441049757
  · exact H2PilotPrimes.p1917472382453
  · exact H2PilotPrimes.p1917519381977
  · exact H2PilotPrimes.p1917725011667
  · exact H2PilotPrimes.p1917746554463
  · exact H2PilotPrimes.p1917793557347
  · exact H2PilotPrimes.p1917811183577
  · exact H2PilotPrimes.p1917928693847
  · exact H2PilotPrimes.p1917960030527
  · exact H2PilotPrimes.p1917965906183
  · exact H2PilotPrimes.p1917989408897
  · exact H2PilotPrimes.p1917999201737
  · exact H2PilotPrimes.p1918083421193
  · exact H2PilotPrimes.p1918124552297
  · exact H2PilotPrimes.p1918163725187
  · exact H2PilotPrimes.p1918171559813
  · exact H2PilotPrimes.p1918216609223
  · exact H2PilotPrimes.p1918506505037
  · exact H2PilotPrimes.p1918545681827
  · exact H2PilotPrimes.p1918547640677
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
  change n ∈ [1958850, 1958851, 1958859, 1958862, 1958886, 1958895, 1958907, 1958914, 1958919, 1958926, 1958934, 1958979, 1958995, 1959010, 1959027, 1959030, 1959054, 1959067, 1959070, 1959087, 1959106, 1959135, 1959150, 1959162, 1959174, 1959210, 1959246] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1918545681827
  · exact H2PilotPrimes.p1918547640677
  · exact H2PilotPrimes.p1918563311513
  · exact H2PilotPrimes.p1918569188093
  · exact H2PilotPrimes.p1918616201057
  · exact H2PilotPrimes.p1918633831067
  · exact H2PilotPrimes.p1918657337873
  · exact H2PilotPrimes.p1918671050243
  · exact H2PilotPrimes.p1918680844823
  · exact H2PilotPrimes.p1918694557277
  · exact H2PilotPrimes.p1918710228713
  · exact H2PilotPrimes.p1918798381733
  · exact H2PilotPrimes.p1918829725517
  · exact H2PilotPrimes.p1918859110547
  · exact H2PilotPrimes.p1918892413853
  · exact H2PilotPrimes.p1918898290937
  · exact H2PilotPrimes.p1918945307933
  · exact H2PilotPrimes.p1918970775713
  · exact H2PilotPrimes.p1918976652917
  · exact H2PilotPrimes.p1919009957243
  · exact H2PilotPrimes.p1919047180067
  · exact H2PilotPrimes.p1919103994547
  · exact H2PilotPrimes.p1919133381677
  · exact H2PilotPrimes.p1919156891543
  · exact H2PilotPrimes.p1919180401553
  · exact H2PilotPrimes.p1919250932447
  · exact H2PilotPrimes.p1919321464637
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
  change n ∈ [1959246, 1959259, 1959282, 1959322, 1959351, 1959379, 1959391, 1959411, 1959439, 1959442, 1959450, 1959495, 1959514, 1959531, 1959567, 1959606, 1959627, 1959634, 1959666, 1959667, 1959706, 1959751, 1959790, 1959799, 1959819, 1959822, 1959850, 1959862, 1959907] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1919321464637
  · exact H2PilotPrimes.p1919346934913
  · exact H2PilotPrimes.p1919391998123
  · exact H2PilotPrimes.p1919470370183
  · exact H2PilotPrimes.p1919527190927
  · exact H2PilotPrimes.p1919582053133
  · exact H2PilotPrimes.p1919605565747
  · exact H2PilotPrimes.p1919644753757
  · exact H2PilotPrimes.p1919699617643
  · exact H2PilotPrimes.p1919705495963
  · exact H2PilotPrimes.p1919721171527
  · exact H2PilotPrimes.p1919809347767
  · exact H2PilotPrimes.p1919846578343
  · exact H2PilotPrimes.p1919879890217
  · exact H2PilotPrimes.p1919950433963
  · exact H2PilotPrimes.p1920026857817
  · exact H2PilotPrimes.p1920068009753
  · exact H2PilotPrimes.p1920081727163
  · exact H2PilotPrimes.p1920144435947
  · exact H2PilotPrimes.p1920146395613
  · exact H2PilotPrimes.p1920222823367
  · exact H2PilotPrimes.p1920311011127
  · exact H2PilotPrimes.p1920387442157
  · exact H2PilotPrimes.p1920405080303
  · exact H2PilotPrimes.p1920444276473
  · exact H2PilotPrimes.p1920450155933
  · exact H2PilotPrimes.p1920505031327
  · exact H2PilotPrimes.p1920528549593
  · exact H2PilotPrimes.p1920616744373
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
  change n ∈ [1959907, 1959967, 1959979, 1959999, 1960006, 1960015, 1960039, 1960047, 1960050, 1960066, 1960074, 1960099, 1960111, 1960131, 1960147, 1960150, 1960162, 1960170, 1960171, 1960219, 1960270, 1960306, 1960347, 1960351, 1960354, 1960371, 1960386, 1960414] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1920616744373
  · exact H2PilotPrimes.p1920734340563
  · exact H2PilotPrimes.p1920757860233
  · exact H2PilotPrimes.p1920797060003
  · exact H2PilotPrimes.p1920810780017
  · exact H2PilotPrimes.p1920828420107
  · exact H2PilotPrimes.p1920875460743
  · exact H2PilotPrimes.p1920891141083
  · exact H2PilotPrimes.p1920897021227
  · exact H2PilotPrimes.p1920928382147
  · exact H2PilotPrimes.p1920944062703
  · exact H2PilotPrimes.p1920993064853
  · exact H2PilotPrimes.p1921016586107
  · exact H2PilotPrimes.p1921055788517
  · exact H2PilotPrimes.p1921087150733
  · exact H2PilotPrimes.p1921093031177
  · exact H2PilotPrimes.p1921116553043
  · exact H2PilotPrimes.p1921132234367
  · exact H2PilotPrimes.p1921134194537
  · exact H2PilotPrimes.p1921228283873
  · exact H2PilotPrimes.p1921328256317
  · exact H2PilotPrimes.p1921398826667
  · exact H2PilotPrimes.p1921479200033
  · exact H2PilotPrimes.p1921487041427
  · exact H2PilotPrimes.p1921492922483
  · exact H2PilotPrimes.p1921526248637
  · exact H2PilotPrimes.p1921555654307
  · exact H2PilotPrimes.p1921610545493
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
  change n ∈ [1960419, 1960459, 1960462, 1960471, 1960482, 1960510, 1960522, 1960534, 1960555, 1960590, 1960627, 1960687, 1960699, 1960719, 1960722, 1960746, 1960747, 1960791, 1960794, 1960822, 1960834, 1960846, 1960851, 1960875, 1960890, 1960914, 1960947, 1961011] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1921620347573
  · exact H2PilotPrimes.p1921698765113
  · exact H2PilotPrimes.p1921704646493
  · exact H2PilotPrimes.p1921722290687
  · exact H2PilotPrimes.p1921743855923
  · exact H2PilotPrimes.p1921798749797
  · exact H2PilotPrimes.p1921822275983
  · exact H2PilotPrimes.p1921845802313
  · exact H2PilotPrimes.p1921886973737
  · exact H2PilotPrimes.p1921955593757
  · exact H2PilotPrimes.p1922028136253
  · exact H2PilotPrimes.p1922145775643
  · exact H2PilotPrimes.p1922169303953
  · exact H2PilotPrimes.p1922208518123
  · exact H2PilotPrimes.p1922214400283
  · exact H2PilotPrimes.p1922261457887
  · exact H2PilotPrimes.p1922263418633
  · exact H2PilotPrimes.p1922349692447
  · exact H2PilotPrimes.p1922355574823
  · exact H2PilotPrimes.p1922410477433
  · exact H2PilotPrimes.p1922434007363
  · exact H2PilotPrimes.p1922457537437
  · exact H2PilotPrimes.p1922467341677
  · exact H2PilotPrimes.p1922514402377
  · exact H2PilotPrimes.p1922543815607
  · exact H2PilotPrimes.p1922590877243
  · exact H2PilotPrimes.p1922655587933
  · exact H2PilotPrimes.p1922781090557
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
  change n ∈ [1961011, 1961035, 1961067, 1961070, 1961091, 1961095, 1961107, 1961122, 1961131, 1961190, 1961199, 1961215, 1961235, 1961247, 1961307, 1961346, 1961374, 1961451, 1961467, 1961475, 1961547, 1961566, 1961575, 1961586, 1961610, 1961611, 1961634, 1961635] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1922781090557
  · exact H2PilotPrimes.p1922828155097
  · exact H2PilotPrimes.p1922890908713
  · exact H2PilotPrimes.p1922896791917
  · exact H2PilotPrimes.p1922937974597
  · exact H2PilotPrimes.p1922945818967
  · exact H2PilotPrimes.p1922969352173
  · exact H2PilotPrimes.p1922998768883
  · exact H2PilotPrimes.p1923016419017
  · exact H2PilotPrimes.p1923132127457
  · exact H2PilotPrimes.p1923149778203
  · exact H2PilotPrimes.p1923181157507
  · exact H2PilotPrimes.p1923220381997
  · exact H2PilotPrimes.p1923243916883
  · exact H2PilotPrimes.p1923361593473
  · exact H2PilotPrimes.p1923438085187
  · exact H2PilotPrimes.p1923493003253
  · exact H2PilotPrimes.p1923644031977
  · exact H2PilotPrimes.p1923675415313
  · exact H2PilotPrimes.p1923691107077
  · exact H2PilotPrimes.p1923832335833
  · exact H2PilotPrimes.p1923869605397
  · exact H2PilotPrimes.p1923887259527
  · exact H2PilotPrimes.p1923908836907
  · exact H2PilotPrimes.p1923955915247
  · exact H2PilotPrimes.p1923957876857
  · exact H2PilotPrimes.p1924002994163
  · exact H2PilotPrimes.p1924004955797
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
  change n ∈ [1961634, 1961635, 1961671, 1961682, 1961691, 1961695, 1961706, 1961730, 1961734, 1961767, 1961770, 1961826, 1961842, 1961850, 1961886, 1961890, 1961899, 1961910, 1961926, 1961935, 1961950, 1961971] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H2PilotPrimes.p1924002994163
  · exact H2PilotPrimes.p1924004955797
  · exact H2PilotPrimes.p1924075575287
  · exact H2PilotPrimes.p1924097153723
  · exact H2PilotPrimes.p1924114808897
  · exact H2PilotPrimes.p1924122655667
  · exact H2PilotPrimes.p1924144234367
  · exact H2PilotPrimes.p1924191315587
  · exact H2PilotPrimes.p1924199162513
  · exact H2PilotPrimes.p1924263900263
  · exact H2PilotPrimes.p1924269785567
  · exact H2PilotPrimes.p1924379646227
  · exact H2PilotPrimes.p1924411035563
  · exact H2PilotPrimes.p1924426730327
  · exact H2PilotPrimes.p1924497357557
  · exact H2PilotPrimes.p1924505205107
  · exact H2PilotPrimes.p1924522862153
  · exact H2PilotPrimes.p1924544443097
  · exact H2PilotPrimes.p1924575833777
  · exact H2PilotPrimes.p1924593491147
  · exact H2PilotPrimes.p1924622920277
  · exact H2PilotPrimes.p1924664121437
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem C8 : (packed[8]?.getD ([], [])).2.all (checkRecord (packed[8]?.getD ([], [])).1) = true := by decide +kernel
private theorem ex8 : ∀ u ∈ (packed[8]?.getD ([], [])).2.map WidthRecord.u, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact excludeCheckedRecords Ap8 C8 r hr v hv hs
private def blocks : List (List Nat) := packed.map (fun b => b.2.map WidthRecord.u)
private theorem allBlocks : blocks.Forall (fun ws => ∀ u ∈ ws, ∀ v, u ≤ v → Strict u v → False) := ⟨ex0, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8⟩
private theorem excludes : ∀ u ∈ blocks.flatten, ∀ v, u ≤ v → Strict u v → False := by
  intro u hu v hv hs
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp hu
  exact List.forall_iff_forall_mem.mp allBlocks b hb u hm v hv hs
end H2PilotBlock000
namespace H2Pilot
open H2Base H2Record
private def blocks : List (List Nat) := [H2PilotBlock000.blocks.flatten]
private theorem allBlocks : blocks.Forall (fun ws => ∀ u ∈ ws, ∀ v, u ≤ v → Strict u v → False) := H2PilotBlock000.excludes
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

private theorem excludes {u v : Nat} (hu : 1957009 ≤ u) (hv : u ≤ v) (hs : Strict u v)
  (h : u % 4 = 3 ∨ u ∈ blocks.flatten) : False := by
  rcases h with h | h
  · exact excludeParity (by omega) hv h hs
  · obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp h
    exact List.forall_iff_forall_mem.mp allBlocks b hb u hm v hv hs

end H2Pilot
private def Covered (u : Nat) : Prop := 1957009 ≤ u ∧ u ≤ 1962008 ∧ (u%4=3 ∨ u ∈ H2Pilot.blocks.flatten)
def H1 : Prop :=
  ∀ u v : Nat, 1957008 < u → u ≤ 1962008 → u ≤ v → ¬ Covered u →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (OMA.S_mo_388795.C (u - d + 1) u) (OMA.S_mo_388795.C (v - d + 1) v) < OMA.S_mo_388795.C (u + v - d + 1) (u + v) ∧
      OMA.S_mo_388795.C (u - d + 1) u < OMA.S_mo_388795.C (v + 1) (v + d)) →
    OMA.S_mo_388795.C 1 (u + v) ≤ OMA.S_mo_388795.C 1 u + OMA.S_mo_388795.C 1 v
def H2 : Prop :=
  ∀ u v : Nat, 1962008 < u → u < 2131124 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (OMA.S_mo_388795.C (u - d + 1) u) (OMA.S_mo_388795.C (v - d + 1) v) < OMA.S_mo_388795.C (u + v - d + 1) (u + v) ∧
      OMA.S_mo_388795.C (u - d + 1) u < OMA.S_mo_388795.C (v + 1) (v + d)) →
    OMA.S_mo_388795.C 1 (u + v) ≤ OMA.S_mo_388795.C 1 u + OMA.S_mo_388795.C 1 v
theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro left right u v low high huv wheelU wheelV strict
  classical
  by_cases h : Covered u
  · exact (H2Pilot.excludes h.1 huv strict h.2.2).elim
  · by_cases hlow : u ≤ 1962008
    · exact left u v low hlow huv (fun h => ‹¬ Covered u› h) wheelU wheelV strict
    · exact right u v (by omega) high huv wheelU wheelV strict
end OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

