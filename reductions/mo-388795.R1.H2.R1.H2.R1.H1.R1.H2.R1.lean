import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H1_R1

/-! Exclude eight widths in the other bounded branch by strict-tail residue bounds. -/

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1_H1_R1_H2_R1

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
private theorem exclude92 {v : Nat} (hv : 92 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 92 v → False := by
  apply strictExcluded (k:=2) (d:=3) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({90} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> norm_num
  · exact tableOfBool (by decide +kernel)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude93 {v : Nat} (hv : 93 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 93 v → False := by
  apply strictExcluded (k:=6) (d:=4) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({90} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> norm_num
  · exact tableOfBool (by decide +kernel)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude96 {v : Nat} (hv : 96 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 96 v → False := by
  apply strictExcluded (k:=2) (d:=3) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({94} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> norm_num
  · exact tableOfBool (by decide +kernel)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude97 {v : Nat} (hv : 97 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 97 v → False := by
  apply strictExcluded (k:=6) (d:=8) (b:=2) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({94,90} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> norm_num
  · exact tableOfBool (by decide +kernel)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude98 {v : Nat} (hv : 98 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 98 v → False := by
  apply strictExcluded (k:=30) (d:=9) (b:=2) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({94,90} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> norm_num
  · exact tableOfBool (by decide +kernel)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude104 {v : Nat} (hv : 104 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 104 v → False := by
  apply strictExcluded (k:=2) (d:=3) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({102} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> norm_num
  · exact tableOfBool (by decide +kernel)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude105 {v : Nat} (hv : 105 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 105 v → False := by
  apply strictExcluded (k:=6) (d:=4) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({102} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> norm_num
  · exact tableOfBool (by decide +kernel)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem exclude106 {v : Nat} (hv : 106 ≤ v) : (fun (u v : Nat) => ∀ d : Nat, 1 ≤ d → d ≤ u - 49 → max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧ C (u-d+1) u < C (v+1) (v+d)) 106 v → False := by
  apply strictExcluded (k:=6) (d:=5) (b:=1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide)
  · apply baseFrom ({102} : Finset Nat) (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> norm_num
  · exact tableOfBool (by decide +kernel)

end H2PeriodBridge

open OMA.S_mo_388795

/-- Remaining small widths. -/
def H1 : Prop :=
  ∀ u v : Nat, 90 < u → u ≤ 114 → u ≠ 94248 → u ≤ v → u % 4 ≠ 3 → C u u = 0 → C v v = 0 →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    u ∉ ({92,93,96,97,98,104,105,106} : Finset Nat) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v


/-- Remaining larger widths. -/
def H2 : Prop :=
  ∀ u v : Nat, 114 < u → u < 254988 → u ≠ 94248 → u ≤ v → u % 4 ≠ 3 → C u u = 0 → C v v = 0 →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v


theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro remSmall remLarge u v hu hb hx hv hpar hzero hvzero huW hvW hs
  by_cases hsmall : u ≤ 114
  · by_cases h : u ∈ ({92,93,96,97,98,104,105,106} : Finset Nat)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (H2PeriodBridge.exclude92 hv hs).elim
      · exact (H2PeriodBridge.exclude93 hv hs).elim
      · exact (H2PeriodBridge.exclude96 hv hs).elim
      · exact (H2PeriodBridge.exclude97 hv hs).elim
      · exact (H2PeriodBridge.exclude98 hv hs).elim
      · exact (H2PeriodBridge.exclude104 hv hs).elim
      · exact (H2PeriodBridge.exclude105 hv hs).elim
      · exact (H2PeriodBridge.exclude106 hv hs).elim
    · exact remSmall u v hu hsmall hx hv hpar hzero hvzero huW hvW h hs
  · exact remLarge u v (by omega) hb hx hv hpar hzero hvzero huW hvW hs

end OMA.R_mo_388795_R1_H2_R1_H2_R1_H1_R1_H2_R1

