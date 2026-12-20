import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H1_R1

/-! For widths through 90, only 50, 65, 86 and 89 remain after the strict-tail residue bounds. -/

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace H2PeriodBridge
open OMA.S_mo_388795
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem shift (k n : Nat) : (fun (n : Nat) => n * (n-1) / 2 + 2) (n+2*k) = (fun (n : Nat) => n * (n-1) / 2 + 2) n + k * (2*n+2*k-1) := by
  have eq : (n+2*k)*(n+2*k-1) = n*(n-1) + (k*(2*n+2*k-1))*2 := by
    cases n with
    | zero =>
      simp only [Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
      ac_rfl
    | succ b =>
      have h1 : b.succ + 2*k - 1 = b + 2*k := by omega
      have h2 : b.succ - 1 = b := by omega
      have h3 : 2*b.succ + 2*k - 1 = 2*b+2*k+1 := by omega
      rw [h1,h2,h3]
      ring
  dsimp only
  rw [eq, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  omega
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem reduce (k n : Nat) (hk : 0 < k) : (fun (n : Nat) => n * (n-1) / 2 + 2) n % k = (fun (n : Nat) => n * (n-1) / 2 + 2) (n % (2*k)) % k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 2*k
    · rw [Nat.mod_eq_of_lt h]
    · have hn : 2*k ≤ n := by omega
      have rep : n - 2*k + 2*k = n := by omega
      have step : (fun (n : Nat) => n * (n-1) / 2 + 2) n % k = (fun (n : Nat) => n * (n-1) / 2 + 2) (n-2*k) % k := by
        conv_lhs => rw [← rep, shift k _, Nat.mul_comm k, Nat.add_mul_mod_self_right]
      exact step.trans ((ih _ (by omega)).trans
        (by rw [← Nat.mod_eq_sub_mod hn]))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem primeSlot {k n : Nat} (h : k < (fun (n : Nat) => n * (n-1) / 2 + 2) n) (hk : 0 < k) (p : ((fun (n : Nat) => n * (n-1) / 2 + 2) n).Prime) :
    Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) (n%(2*k))) k = 1 := by
  have cop : ((fun (n : Nat) => n * (n-1) / 2 + 2) n).Coprime k := p.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt h) (Nat.le_of_dvd hk hd))
  have eq : Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) (n%(2*k))) k = Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k := by
    rw [Nat.gcd_comm _ k, Nat.gcd_rec k, ← reduce k n hk]
    rw [← Nat.gcd_rec k, Nat.gcd_comm]
  exact eq.trans cop
end H2PeriodBridge

namespace H2PeriodBridge
open OMA.S_mo_388795

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem f_eq (n : Nat) : (fun (n : Nat) => n * (n-1) / 2 + 2) n = (n ^ 2 - n + 4)/2 := by
  dsimp only
  rw [Nat.mul_sub, Nat.mul_one, pow_two]
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem slot_reduced (k n : Nat) (hk : 0 < k) :
    (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k n = (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (n % (2*k)) := by
  dsimp only
  have eq : Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) (n%(2*k))) k = Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k := by
    rw [Nat.gcd_comm _ k, Nat.gcd_rec k, ← reduce k n hk]
    rw [← Nat.gcd_rec k, Nat.gcd_comm]
  rw [eq]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem capacity_congr {k a b d : Nat} (hk : 0 < k)
    (he : a % (2*k) = b % (2*k)) : (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d = (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k b d := by
  dsimp only
  congr 1
  apply List.filter_congr
  intro j _
  have ea := slot_reduced k (a+j) hk
  have eb := slot_reduced k (b+j) hk
  rw [← Nat.mod_add_mod a (2*k) j, he] at ea
  rw [← Nat.mod_add_mod b (2*k) j] at eb
  exact ea.trans eb.symm

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem capBound {k a d : Nat} (hk : 0 < k) (hd : 0 < d)
    (large : ∀ n ∈ Finset.Icc a (a+d-1), k < (fun (n : Nat) => n * (n-1) / 2 + 2) n) :
    C a (a+d-1) ≤ (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d := by
  let L := (List.range d).filter (fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j))
  have cardL : L.toFinset.card = (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d :=
    List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  rw [← cardL]
  apply Finset.card_le_card_of_injOn (fun n => n-a)
  · intro n hn
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
    have same : a + (n-a) = n := by omega
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by change n-a < d; omega), ?_⟩
    change (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+(n-a)) = true
    rw [same, slot_reduced k n hk]
    dsimp only
    have hp' : ((fun (n : Nat) => n * (n-1) / 2 + 2) n).Prime := by rwa [f_eq]
    exact beq_iff_eq.mpr (primeSlot (large n hi) hk hp')
  · intro n hn m hm eq
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    dsimp only at eq
    omega
end H2PeriodBridge

namespace H2PeriodBridge
open OMA.S_mo_388795
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem excludeByTail {k a u d b : Nat}
    (hk : 0 < k) (hd : 0 < d) (hu : d ≤ u)
    (large : ∀ n ∈ Finset.Icc a (a+u-1), k < (fun (n : Nat) => n * (n-1) / 2 + 2) n)
    (leftEnd : ((fun (n : Nat) => n * (n-1) / 2 + 2) a).Prime) (rightEnd : ((fun (n : Nat) => n * (n-1) / 2 + 2) (a+u-1)).Prime)
    (table : ∀ r < 2*k, (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r = true → (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) = true →
      (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r d ≤ b ∨ (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (r+u-d) d ≤ b)
    (left : b < C a (a+d-1)) (right : b < C (a+u-d) (a+u-1)) :
    False := by
  let r := a % (2*k)
  have hper : 0 < 2*k := by omega
  have hr : r < 2*k := Nat.mod_lt _ hper
  have eq : a % (2*k) = r % (2*k) := by simp [r]
  have shift_eq (j : Nat) : (a+j)%(2*k) = (r+j)%(2*k) := by
    calc
      (a+j)%(2*k) = (a%(2*k)+j)%(2*k) := (Nat.mod_add_mod a (2*k) j).symm
      _ = (r%(2*k)+j)%(2*k) := congrArg (fun x => (x+j)%(2*k)) eq
      _ = (r+j)%(2*k) := Nat.mod_add_mod r (2*k) j
  have ls : (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r = true := beq_iff_eq.mpr
    (primeSlot (large a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) hk leftEnd)
  have rt : (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) = true := by
    have ha : a+u-1 = a+(u-1) := by omega
    have hb : r+u-1 = r+(u-1) := by omega
    rw [slot_reduced k (r+u-1) hk, hb, ← shift_eq (u-1), ← ha]
    exact beq_iff_eq.mpr (primeSlot
      (large (a+u-1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hk rightEnd)
  have cl := capBound hk hd (a:=a) (fun n hn => by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    exact large n (Finset.mem_Icc.mpr ⟨lo,by omega⟩))
  have cr := capBound hk hd (a:=a+u-d) (fun n hn => by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    exact large n (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
  have er : (a+u-d)+d-1 = a+u-1 := by omega
  have ec : (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d = (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (r+u-d) d := by
    apply capacity_congr hk
    rw [show a+u-d = a+(u-d) by omega, show r+u-d = r+(u-d) by omega]
    exact shift_eq (u-d)
  rw [capacity_congr hk eq] at cl
  rw [er,ec] at cr
  rcases table r hr ls rt with h | h <;> omega
end H2PeriodBridge

namespace H2PeriodBridge
open OMA.S_mo_388795

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem endPrime {n : Nat} (h : 0 < C n n) : ((fun (n : Nat) => n * (n-1) / 2 + 2) n).Prime := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp h
  obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hi
  have e : i = n := by
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hI
    omega
  subst i
  rwa [f_eq]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem strictExcluded {u v k d b : Nat} (hu : 50 ≤ u) (hv : u ≤ v)
    (hk : 0 < k) (hk' : k ≤ 30) (hd : 1 ≤ d) (hd' : d ≤ u-49)
    (base : b ≤ C (u-d+1) u)
    (table : ∀ r : Fin (2*k), (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r = true → (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) = true →
      (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r d ≤ b ∨ (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (r+u-d) d ≤ b)
    (s : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) u v) : False := by
  have r1 := (s 1 (by omega) (by omega)).1
  have l1 := (s 1 (by omega) (by omega)).2
  rw [show u+v-1+1 = u+v by omega] at r1
  have lP := endPrime (show 0 < C (v+1) (v+1) by omega)
  have rP := endPrime (show 0 < C (u+v) (u+v) by omega)
  have sd := s d hd hd'
  apply excludeByTail (k:=k) (a:=v+1) (u:=u) (d:=d) (b:=b) hk (by omega) (by omega)
  · intro n hn
    have hlo := (Finset.mem_Icc.mp hn).1
    have hmul : 51*50 ≤ n*(n-1) := Nat.mul_le_mul (by omega) (by omega)
    dsimp only
    omega
  · exact lP
  · rw [show v+1+u-1 = u+v by omega]
    exact rP
  · intro r hr
    exact table ⟨r,hr⟩
  · rw [show v+1+d-1 = v+d by omega]
    omega
  · rw [show v+1+u-1 = u+v by omega, show v+1+u-d = u+v-d+1 by omega]
    have h := le_max_left (C (u-d+1) u) (C (v-d+1) v)
    omega



set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem tableOfBool {k u d b : Nat} (h : ((List.range (2*k)).any ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k u d b)) = false) :
    ∀ r : Fin (2*k), (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r = true → (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) = true →
      (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r d ≤ b ∨ (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (r+u-d) d ≤ b := by
  intro r l t
  by_contra hn
  push_neg at hn
  have e : (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k u d b r = true := by simp [l,t,hn.1,hn.2]
  have y : ((List.range (2*k)).any ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k u d b)) = true :=
    List.any_eq_true.mpr ⟨r.val, List.mem_range.mpr r.isLt, e⟩
  rw [h] at y
  contradiction

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem baseFrom {u d b : Nat} (P : Finset Nat)
    (hs : b ≤ P.card) (mem : ∀ x ∈ P, x ∈ Finset.Icc (u-d+1) u)
    (prime : ∀ x ∈ P, ((x^2-x+4)/2).Prime) : b ≤ C (u-d+1) u :=
  hs.trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨mem x hx,prime x hx⟩)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem p67 : Nat.Prime 2213 := by norm_num
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem p75 : Nat.Prime 2777 := by norm_num
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem p79 : Nat.Prime 3083 := by norm_num
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem p82 : Nat.Prime 3323 := by norm_num
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem p70 : Nat.Prime 2417 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude68 {v : Nat} (hv : 68 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 68 v → False := by
  apply strictExcluded (k:=2) (d:=3) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({67} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl
      · exact p67
  · exact tableOfBool (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude69 {v : Nat} (hv : 69 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 69 v → False := by
  apply strictExcluded (k:=2) (d:=3) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({67} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl
      · exact p67
  · exact tableOfBool (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude76 {v : Nat} (hv : 76 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 76 v → False := by
  apply strictExcluded (k:=2) (d:=3) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({75} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl
      · exact p75
  · exact tableOfBool (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude77 {v : Nat} (hv : 77 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 77 v → False := by
  apply strictExcluded (k:=2) (d:=3) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({75} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl
      · exact p75
  · exact tableOfBool (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude80 {v : Nat} (hv : 80 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 80 v → False := by
  apply strictExcluded (k:=2) (d:=3) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({79} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl
      · exact p79
  · exact tableOfBool (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude81 {v : Nat} (hv : 81 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 81 v → False := by
  apply strictExcluded (k:=2) (d:=3) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({79} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl
      · exact p79
  · exact tableOfBool (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude84 {v : Nat} (hv : 84 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 84 v → False := by
  apply strictExcluded (k:=2) (d:=3) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({82} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl
      · exact p82
  · exact tableOfBool (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude78 {v : Nat} (hv : 78 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 78 v → False := by
  apply strictExcluded (k:=6) (d:=4) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({75} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl
      · exact p75
  · exact tableOfBool (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude73 {v : Nat} (hv : 73 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 73 v → False := by
  apply strictExcluded (k:=6) (d:=8) (b:=2) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({70,67} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact p70
      · exact p67
  · exact tableOfBool (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude85 {v : Nat} (hv : 85 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 85 v → False := by
  apply strictExcluded (k:=6) (d:=8) (b:=2) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({82,79} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact p82
      · exact p79
  · exact tableOfBool (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude74 {v : Nat} (hv : 74 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 74 v → False := by
  apply strictExcluded (k:=30) (d:=8) (b:=2) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({70,67} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact p70
      · exact p67
  · exact tableOfBool (by decide +kernel)
end H2PeriodBridge

namespace H2PeriodBridge
open OMA.S_mo_388795


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem fullPassOfCount {k a u b : Nat} (hk : 0 < k) (hu : 0 < u)
    (large : ∀ n ∈ Finset.Icc a (a+u-1), k < (fun (n : Nat) => n * (n-1) / 2 + 2) n)
    (l : ((fun (n : Nat) => n * (n-1) / 2 + 2) a).Prime) (r : ((fun (n : Nat) => n * (n-1) / 2 + 2) (a+u-1)).Prime)
    (count : b < C a (a+u-1)) :
    (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k u b (a%(2*k)) = true := by
  let q := a%(2*k)
  have p : 0 < 2*k := by omega
  have e : a%(2*k) = q%(2*k) := by simp [q]
  have eqA : (q+u-1)%(2*k) = (a+u-1)%(2*k) := by
    rw [show q+u-1 = q+(u-1) by omega,show a+u-1=a+(u-1) by omega]
    calc
      (q+(u-1))%(2*k) = (q%(2*k)+(u-1))%(2*k) := (Nat.mod_add_mod q (2*k) _).symm
      _ = (a%(2*k)+(u-1))%(2*k) := congrArg (fun x => (x+(u-1))%(2*k)) e.symm
      _ = (a+(u-1))%(2*k) := Nat.mod_add_mod a (2*k) _
  have lq : (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k q = true := beq_iff_eq.mpr
    (primeSlot (large a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) hk l)
  have rq : (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (q+u-1) = true := by
    rw [slot_reduced k (q+u-1) hk, eqA]
    exact beq_iff_eq.mpr (primeSlot
      (large (a+u-1) (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)) hk r)
  have ct := count.trans_le (capBound hk hu large)
  rw [capacity_congr hk e] at ct
  change (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k u b q = true
  simp [lq,rq,ct]


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem cert66first : (fun (k : Nat) (s : List Nat) => s.filter ((fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 66 17)) 6 (List.range 12) = [10] := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem cert66next : (fun (k : Nat) (s : List Nat) => s.filter ((fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 66 17)) 30 ((fun (m p : Nat) (xs : List Nat) => xs.flatMap fun a => (List.range p).map fun j => a+j*m) 12 5 [10]) = [10,22,34,46] := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem cert66last : (fun (k : Nat) (s : List Nat) => s.filter ((fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 66 17)) 510 ((fun (m p : Nat) (xs : List Nat) => xs.flatMap fun a => (List.range p).map fun j => a+j*m) 60 17 [10,22,34,46]) = [] := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem liftMem {n m p : Nat} (hm : 0 < m) {xs : List Nat}
    (hs : n % m ∈ xs) (bound : n < m*p) : n ∈ (fun (m p : Nat) (xs : List Nat) => xs.flatMap fun a => (List.range p).map fun j => a+j*m) m p xs := by
  apply List.mem_flatMap.mpr
  refine ⟨n%m,hs,List.mem_map.mpr ⟨n/m,List.mem_range.mpr ?_,?_⟩⟩
  · exact (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using bound)
  · have eq := Nat.mod_add_div n m
    simpa [Nat.mul_comm] using eq

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem endpointOfStrict {u v : Nat} (hu : 50 ≤ u) (s : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) u v) :
    ((fun (n : Nat) => n * (n-1) / 2 + 2) (v+1)).Prime ∧ ((fun (n : Nat) => n * (n-1) / 2 + 2) (v+u)).Prime := by
  have h := s 1 (by omega) (by omega)
  have l : 0 < C (v+1) (v+1) := by omega
  have r : 0 < C (v+u) (v+u) := by
    rw [show v+u=u+v by omega]
    rw [show u+v-1+1=u+v by omega] at h
    omega
  exact ⟨endPrime l,endPrime r⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude66 {v : Nat} (hv : 66 ≤ v) (s : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 66 v)
    (count : 17 < C (v+1) (v+66)) : False := by
  obtain ⟨l,r⟩ := endpointOfStrict (by decide : 50 ≤ 66) s
  have byWidth66 (k : Nat) (hk : 0 < k) (ht : k ≤ 510) :
      (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 66 17 ((v+1)%(2*k)) = true := by
    apply fullPassOfCount hk (by decide)
    · intro n hn
      have hl := (Finset.mem_Icc.mp hn).1
      have hp : 67*66 ≤ n*(n-1) := Nat.mul_le_mul (by omega) (by omega)
      dsimp only
      omega
    · exact l
    · rwa [show v+1+66-1=v+66 by omega]
    · rwa [show v+1+66-1=v+66 by omega]
  let a := v+1
  have h12 : a%12 ∈ [10] := by
    rw [← cert66first]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),byWidth66 6 (by decide) (by decide)⟩
  have h60 : a%60 ∈ [10,22,34,46] := by
    rw [← cert66next]
    have hm : (a%60)%12 ∈ [10] := by
      rwa [Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 60)]
    exact List.mem_filter.mpr ⟨liftMem (by decide) hm (Nat.mod_lt _ (by decide : 0 < 60)),
      byWidth66 30 (by decide) (by decide)⟩
  have h1020 : a%1020 ∈ (fun (k : Nat) (s : List Nat) => s.filter ((fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 66 17)) 510 ((fun (m p : Nat) (xs : List Nat) => xs.flatMap fun a => (List.range p).map fun j => a+j*m) 60 17 [10,22,34,46]) := by
    have hm : (a%1020)%60 ∈ [10,22,34,46] := by
      rwa [Nat.mod_mod_of_dvd _ (by decide : 60 ∣ 1020)]
    exact List.mem_filter.mpr ⟨liftMem (by decide) hm (Nat.mod_lt _ (by decide : 0 < 1020)),
      byWidth66 510 (by decide) (by decide)⟩
  rw [cert66last] at h1020
  exact List.not_mem_nil h1020

end H2PeriodBridge


namespace H2PeriodBridge
open OMA.S_mo_388795
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem capBound88 {k a d : Nat} (hd : 0 < d)
    (good : ∀ n ∈ Finset.Icc a (a+d-1), ((fun (n : Nat) => n * (n-1) / 2 + 2) n).Prime → (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k n = true) :
    C a (a+d-1) ≤ (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d := by
  let L := (List.range d).filter (fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j))
  have cardL : L.toFinset.card = (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d :=
    List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  rw [← cardL]
  apply Finset.card_le_card_of_injOn (fun n => n-a)
  · intro n hn
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
    have same : a + (n-a) = n := by omega
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by change n-a < d; omega), ?_⟩
    change (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+(n-a)) = true
    rw [same]
    have hp' : ((fun (n : Nat) => n * (n-1) / 2 + 2) n).Prime := by rwa [f_eq]
    exact good n hi hp'
  · intro n hn m hm eq
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    dsimp only at eq
    omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem fullPassOfCount88 {k a u b : Nat} (hk : 0 < k) (hu : 0 < u)
    (good : ∀ n ∈ Finset.Icc a (a+u-1), ((fun (n : Nat) => n * (n-1) / 2 + 2) n).Prime → (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k n = true)
    (l : ((fun (n : Nat) => n * (n-1) / 2 + 2) a).Prime) (r : ((fun (n : Nat) => n * (n-1) / 2 + 2) (a+u-1)).Prime)
    (count : b < C a (a+u-1)) :
    (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k u b (a%(2*k)) = true := by
  let q := a%(2*k)
  have p : 0 < 2*k := by omega
  have e : a%(2*k) = q%(2*k) := by simp [q]
  have eqA : (q+u-1)%(2*k) = (a+u-1)%(2*k) := by
    rw [show q+u-1 = q+(u-1) by omega,show a+u-1=a+(u-1) by omega]
    calc
      (q+(u-1))%(2*k) = (q%(2*k)+(u-1))%(2*k) := (Nat.mod_add_mod q (2*k) _).symm
      _ = (a%(2*k)+(u-1))%(2*k) := congrArg (fun x => (x+(u-1))%(2*k)) e.symm
      _ = (a+(u-1))%(2*k) := Nat.mod_add_mod a (2*k) _
  have lq : (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k q = true := by
    rw [← slot_reduced k a hk]
    exact good a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) l
  have rq : (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (q+u-1) = true := by
    rw [slot_reduced k (q+u-1) hk, eqA]
    rw [← slot_reduced k (a+u-1) hk]
    exact good _ (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩) r
  have ct := count.trans_le (capBound88 hu good)
  rw [capacity_congr hk e] at ct
  change (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k u b q = true
  simp [lq,rq,ct]


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem goodSlot88 {n k : Nat} (hn : 89 ≤ n) (hk : k ∣ 222870) (p : ((fun (n : Nat) => n * (n-1) / 2 + 2) n).Prime) :
    (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k n = true := by
  dsimp only
  apply beq_iff_eq.mpr
  apply p.coprime_iff_not_dvd.mpr
  intro hd
  have h := dvd_trans hd hk
  have hsize : 23 < (fun (n : Nat) => n * (n-1) / 2 + 2) n := by
    have hp : 89*88 ≤ n*(n-1) := Nat.mul_le_mul (by omega) (by omega)
    dsimp only
    omega
  change (fun (n : Nat) => n * (n-1) / 2 + 2) n ∣ 2*(3*(5*(17*(19*23)))) at h
  rw [p.dvd_mul, p.dvd_mul, p.dvd_mul, p.dvd_mul, p.dvd_mul] at h
  rcases h with h|h|h|h|h|h <;>
    have hle := Nat.le_of_dvd (by decide) h <;> omega


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem passTail88 {k a d b : Nat} (hk : 0 < k) (hd : 0 < d) (hu : d ≤ 88)
    (good : ∀ n ∈ Finset.Icc a (a+88-1), ((fun (n : Nat) => n * (n-1) / 2 + 2) n).Prime → (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k n = true)
    (l : ((fun (n : Nat) => n * (n-1) / 2 + 2) a).Prime) (r : ((fun (n : Nat) => n * (n-1) / 2 + 2) (a+88-1)).Prime)
    (left : b < C a (a+d-1)) (right : b < C (a+88-d) (a+88-1)) :
    (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 d b (a%(2*k)) = true := by
  let q := a%(2*k)
  have eq : a%(2*k) = q%(2*k) := by simp [q]
  have shift_eq (j : Nat) : (a+j)%(2*k) = (q+j)%(2*k) := by
    rw [← Nat.mod_add_mod a (2*k) j, ← Nat.mod_add_mod q (2*k) j]
  have lq : (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k q = true := by
    rw [← slot_reduced k a hk]
    exact good a (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩) l
  have rq : (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (q+88-1) = true := by
    rw [show q+88-1=q+87 by omega, slot_reduced k (q+87) hk, ← shift_eq 87,
      ← slot_reduced k (a+87) hk, show a+87=a+88-1 by omega]
    exact good _ (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩) r
  have hl := left.trans_le (capBound88 hd (fun n hn => by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    exact good n (Finset.mem_Icc.mpr ⟨lo,by omega⟩)))
  have hr := capBound88 hd (a:=a+88-d) (fun n hn => by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    exact good n (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
  rw [show a+88-d+d-1 = a+88-1 by omega] at hr
  have hr' := right.trans_le hr
  have hs : (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+88-d) d = (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (q+88-d) d := by
    apply capacity_congr hk
    rw [show a+88-d = a+(88-d) by omega, show q+88-d = q+(88-d) by omega]
    exact shift_eq (88-d)
  rw [capacity_congr hk eq] at hl
  rw [hs] at hr'
  change (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 d b q = true
  have rq' : (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (q+87) = true := by simpa [show q+88-1 = q+87 by omega] using rq
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
  exact ⟨⟨⟨lq,rq⟩,hl⟩,hr'⟩


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem follow88 {a m p k : Nat} {L : List Nat} (hm : 0 < m)
    (e : m*p = 2*k) (pos : 0 < k) (prior : a%m ∈ L)
    (good : (fun (k a : Nat) => (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 88 22 a && ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 10 2 a && (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 14 3 a)) k (a%(2*k)) = true) :
    a%(2*k) ∈ (fun (k : Nat) (L : List Nat) => L.filter ((fun (k a : Nat) => (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 88 22 a && ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 10 2 a && (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 14 3 a)) k)) k ((fun (m p : Nat) (xs : List Nat) => xs.flatMap fun a => (List.range p).map fun j => a+j*m) m p L) := by
  have dv : m ∣ 2*k := ⟨p,e.symm⟩
  have hv : (a%(2*k))%m ∈ L := by rwa [Nat.mod_mod_of_dvd a dv]
  have hb : a%(2*k) < m*p := by rw [e]; exact Nat.mod_lt _ (by omega)
  exact List.mem_filter.mpr ⟨liftMem hm hv hb,good⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem cert88s0 : (fun (k : Nat) (L : List Nat) => L.filter ((fun (k a : Nat) => (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 88 22 a && ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 10 2 a && (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 14 3 a)) k)) 2 (List.range 4) = [3] := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem cert88s1 : (fun (k : Nat) (L : List Nat) => L.filter ((fun (k a : Nat) => (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 88 22 a && ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 10 2 a && (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 14 3 a)) k)) 6 ((fun (m p : Nat) (xs : List Nat) => xs.flatMap fun a => (List.range p).map fun j => a+j*m) 4 3 [3]) = [3,7] := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem cert88s2 : (fun (k : Nat) (L : List Nat) => L.filter ((fun (k a : Nat) => (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 88 22 a && ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 10 2 a && (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 14 3 a)) k)) 30 ((fun (m p : Nat) (xs : List Nat) => xs.flatMap fun a => (List.range p).map fun j => a+j*m) 12 5 [3,7]) = [15,27,7,19] := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem cert88s3 : (fun (k : Nat) (L : List Nat) => L.filter ((fun (k a : Nat) => (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 88 22 a && ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 10 2 a && (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 14 3 a)) k)) 510 ((fun (m p : Nat) (xs : List Nat) => xs.flatMap fun a => (List.range p).map fun j => a+j*m) 60 17 [15,27,7,19]) = [15,315,615,915,627,927,7,307,19,319,619,919] := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem cert88s4 : (fun (k : Nat) (L : List Nat) => L.filter ((fun (k a : Nat) => (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 88 22 a && ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 10 2 a && (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 14 3 a)) k)) 9690 ((fun (m p : Nat) (xs : List Nat) => xs.flatMap fun a => (List.range p).map fun j => a+j*m) 1020 19 [15,315,615,915,627,927,7,307,19,319,619,919]) = [4707,14587] := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem cert88s5 : (fun (k : Nat) (L : List Nat) => L.filter ((fun (k a : Nat) => (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 88 22 a && ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 10 2 a && (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 14 3 a)) k)) 222870 ((fun (m p : Nat) (xs : List Nat) => xs.flatMap fun a => (List.range p).map fun j => a+j*m) 19380 23 [4707,14587]) = [] := by decide +kernel
end H2PeriodBridge


namespace H2PeriodBridge
open OMA.S_mo_388795
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem baseline88tail10 : 2 ≤ C 79 88 := by
  apply baseFrom (u:=88) (d:=10) ({79,82} : Finset Nat) (by decide)
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl <;> decide
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl <;> norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem baseline88tail14 : 3 ≤ C 75 88 := by
  apply baseFrom (u:=88) (d:=14) ({75,79,82} : Finset Nat) (by decide)
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl <;> decide
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude88 {v : Nat} (hv : 88 ≤ v) (s : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 88 v)
    (count : 22 < C (v+1) (v+88)) : False := by
  let a := v+1
  obtain ⟨l,r⟩ := endpointOfStrict (by decide : 50 ≤ 88) s
  have r' : ((fun (n : Nat) => n * (n-1) / 2 + 2) (a+88-1)).Prime := by
    rwa [show a+88-1=v+88 by dsimp [a] <;> omega]
  have cnt : 22 < C a (a+88-1) := by
    rwa [show a+88-1=v+88 by dsimp [a] <;> omega]
  have build (k : Nat) (hk : 0 < k) (dv : k ∣ 222870) :
      (fun (k a : Nat) => (fun (k u b r : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k r && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (r+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k r u)) k 88 22 a && ((fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 10 2 a && (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 14 3 a)) k (a%(2*k)) = true := by
    have good : ∀ n ∈ Finset.Icc a (a+88-1), ((fun (n : Nat) => n * (n-1) / 2 + 2) n).Prime → (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k n = true := by
      intro n hn pp
      exact goodSlot88 (by have h := (Finset.mem_Icc.mp hn).1; dsimp [a] at h; omega) dv pp
    have total := fullPassOfCount88 hk (by decide) good l r' cnt
    have tail (d b : Nat) (hd : 0 < d) (hd' : d ≤ 39)
        (base : b ≤ C (88-d+1) 88) : (fun (k u d b a : Nat) => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k a && (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+u-1) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k a d) && decide (b < (fun (k a d : Nat) => ((List.range d).filter fun j => (fun (k n : Nat) => Nat.gcd ((fun (n : Nat) => n * (n-1) / 2 + 2) n) k == 1) k (a+j)).length) k (a+u-d) d)) k 88 d b (a%(2*k)) = true := by
      have h := s d hd hd'
      have hb := le_max_left (C (88-d+1) 88) (C (v-d+1) v)
      apply passTail88 hk hd (by omega) good l r'
      · rw [show a+d-1 = v+d by dsimp [a] <;> omega]; change b < C (v+1) (v+d)
        omega
      · rw [show a+88-d = 88+v-d+1 by dsimp [a]; omega,
            show a+88-1 = 88+v by dsimp [a] <;> omega]
        omega
    exact Bool.and_eq_true_iff.mpr ⟨total, Bool.and_eq_true_iff.mpr ⟨tail 10 2 (by decide) (by decide) baseline88tail10,tail 14 3 (by decide) (by decide) baseline88tail14⟩⟩
  have h0 : a%4 ∈ [3] := by
    rw [← cert88s0]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),build 2 (by decide) (by decide)⟩
  have h1 : a%12 ∈ [3,7] := by
    rw [← cert88s1]
    exact follow88 (by decide) (by decide) (by decide) h0 (build 6 (by decide) (by decide))
  have h2 : a%60 ∈ [15,27,7,19] := by
    rw [← cert88s2]
    exact follow88 (by decide) (by decide) (by decide) h1 (build 30 (by decide) (by decide))
  have h3 : a%1020 ∈ [15,315,615,915,627,927,7,307,19,319,619,919] := by
    rw [← cert88s3]
    exact follow88 (by decide) (by decide) (by decide) h2 (build 510 (by decide) (by decide))
  have h4 : a%19380 ∈ [4707,14587] := by
    rw [← cert88s4]
    exact follow88 (by decide) (by decide) (by decide) h3 (build 9690 (by decide) (by decide))
  have h5 : a%445740 ∈ [] := by
    rw [← cert88s5]
    exact follow88 (by decide) (by decide) (by decide) h4 (build 222870 (by decide) (by decide))
  exact List.not_mem_nil h5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem baseline66 : 17 ≤ C 1 66 := by
  apply baseFrom (u:=66) (d:=66) ({1,2,3,6,7,10,15,19,22,27,31,34,39,42,51,54,55} : Finset Nat) (by decide)
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem baseline88 : 22 ≤ C 1 88 := by
  apply baseFrom (u:=88) (d:=88) ({1,2,3,6,7,10,15,19,22,27,31,34,39,42,51,54,55,67,70,75,79,82} : Finset Nat) (by decide)
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

end H2PeriodBridge




namespace H2PeriodBridge
open OMA.S_mo_388795
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem splitCount {v u : Nat} (hv : 1 ≤ v) : C 1 (u+v) = C 1 v + C (v+1) (v+u) := by
  let p := fun n : Nat => ((n^2-n+4)/2).Prime
  have he : (Finset.Icc 1 (u+v)).filter p =
      ((Finset.Icc 1 v).filter p) ∪ ((Finset.Icc (v+1) (v+u)).filter p) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor <;> intro h
    · by_cases hn : n ≤ v
      · exact Or.inl ⟨⟨h.1.1,hn⟩,h.2⟩
      · exact Or.inr ⟨⟨by omega,by omega⟩,h.2⟩
    · rcases h with h | h
      · exact ⟨⟨h.1.1,by omega⟩,h.2⟩
      · exact ⟨⟨by omega,by omega⟩,h.2⟩
  have hd : Disjoint ((Finset.Icc 1 v).filter p) ((Finset.Icc (v+1) (v+u)).filter p) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    omega
  change ((Finset.Icc 1 (u+v)).filter p).card = _
  rw [he, Finset.card_union_of_disjoint hd]
  rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem smallExcluded {u v : Nat} (hu : 50 ≤ u) (hb : u ≤ 90) (hv : u ≤ v)
    (hpar : u % 4 ≠ 3) (hzero : C u u = 0)
    (hW : u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72))
    (hs : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) u v)
    (remaining : u = 50 ∨ u = 65 ∨ u = 86 ∨ u = 89 → C 1 (u+v) ≤ C 1 u + C 1 v) :
    C 1 (u+v) ≤ C 1 u + C 1 v := by
  by_cases h : u = 50 ∨ u = 65 ∨ u = 86 ∨ u = 89
  · exact remaining h
  · push Not at h
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hW
    have h90 : u ≠ 90 := by
      intro he
      subst u
      have hp : 1 ≤ C 90 90 := by
        apply baseFrom (u:=90) (d:=1) ({90} : Finset Nat) (by decide)
        · intro x hx; simp at hx; subst x; decide
        · intro x hx; simp at hx; subst x; norm_num
      omega
    have cases : u = 66 ∨ u = 68 ∨ u = 69 ∨ u = 73 ∨ u = 74 ∨ u = 76 ∨ u = 77 ∨ u = 78 ∨
        u = 80 ∨ u = 81 ∨ u = 84 ∨ u = 85 ∨ u = 88 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · by_contra hn
      have eq := splitCount (u:=66) (by omega : 1 ≤ v)
      exact exclude66 hv hs (by have hb₀ := baseline66; omega)
    · exact (exclude68 hv hs).elim
    · exact (exclude69 hv hs).elim
    · exact (exclude73 hv hs).elim
    · exact (exclude74 hv hs).elim
    · exact (exclude76 hv hs).elim
    · exact (exclude77 hv hs).elim
    · exact (exclude78 hv hs).elim
    · exact (exclude80 hv hs).elim
    · exact (exclude81 hv hs).elim
    · exact (exclude84 hv hs).elim
    · exact (exclude85 hv hs).elim
    · by_contra hn
      have eq := splitCount (u:=88) (by omega : 1 ≤ v)
      exact exclude88 hv hs (by have hb₀ := baseline88; omega)

end H2PeriodBridge



open OMA.S_mo_388795

def H1 : Prop :=
  ∀ u v : Nat, 50 ≤ u → u ≤ 90 → u ≠ 94248 → u ≤ v → u % 4 ≠ 3 → C u u = 0 → C v v = 0 →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (u = 50 ∨ u = 65) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

/-- Remaining widths 86 and 89. -/
def H2 : Prop :=
  ∀ u v : Nat, 50 ≤ u → u ≤ 90 → u ≠ 94248 → u ≤ v → u % 4 ≠ 3 → C u u = 0 → C v v = 0 →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (u = 86 ∨ u = 89) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro remA remB u v hu hb hx hv hpar hzero hvzero huW hvW hs
  exact H2PeriodBridge.smallExcluded hu hb hv hpar hzero huW hs
    (fun hr => by
      rcases hr with h|h|h|h
      · exact remA u v hu hb hx hv hpar hzero hvzero huW hvW (Or.inl h) hs
      · exact remA u v hu hb hx hv hpar hzero hvzero huW hvW (Or.inr h) hs
      · exact remB u v hu hb hx hv hpar hzero hvzero huW hvW (Or.inl h) hs
      · exact remB u v hu hb hx hv hpar hzero hvzero huW hvW (Or.inr h) hs)

end OMA.R_mo_388795_R1_H2_R1_H2_R1_H1_R1_H1_R1

