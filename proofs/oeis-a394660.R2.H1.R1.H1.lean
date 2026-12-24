import OMAReductions.R_oeis_a394660_R2_H1_R1
import Mathlib

-- Credit: @jeonbik

open scoped Classical


private def sieveFactor : ℕ := 0x172a4e6221a5c31e415379cbac84ed8f0677a635263251c1d8f8743d9931e4c4ddd90dd9a17f6f5ea56daf156cd2e68c34fe77a4e3f62ba2100
private def primeFlag (n : ℕ) := decide (316 < n) && (Nat.gcd n sieveFactor == 1)
private def shifts : List ℕ := [1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,64,72,81,96,108,128,144,162,192,216,243,256,288,324,384,432,486,512,576,648,729,768,864,972,1024,1152]
private def passes (p : ℕ) : Bool := !primeFlag p || shifts.any (fun g => primeFlag (p-g))
private def chunk (k : ℕ) := (List.range 4500).all (fun i => passes (1001+4500*k+i))

private theorem factor_dvd : sieveFactor ∣ (316:ℕ).factorial := by decide +kernel
set_option maxRecDepth 5000 in
private theorem factor_covers : ∀ j : Fin 315, j.val+2 ∣ sieveFactor := by decide +kernel

private theorem factor_contains {q : ℕ} (low : 2≤q) (high : q≤316) : q ∣ sieveFactor := by
  have h := factor_covers ⟨q-2,by omega⟩
  simpa [Nat.sub_add_cancel low] using h

private theorem prime_flag_sound {n : ℕ} (bound : n≤100000) (flag : primeFlag n=true) : n.Prime := by
  simp only [primeFlag,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at flag
  obtain ⟨large,cop⟩ := flag
  by_contra composite
  have hp := Nat.minFac_prime (by omega : n≠1)
  have sq := Nat.minFac_sq_le_self (by omega : 0<n) composite
  have hi : n.minFac≤316 :=
    (Nat.le_sqrt'.mpr (sq.trans bound)).trans (by decide +kernel : Nat.sqrt 100000 ≤ 316)
  have h := Nat.dvd_gcd (Nat.minFac_dvd n) (factor_contains hp.two_le hi)
  rw [cop] at h
  exact hp.one_lt.not_ge (Nat.le_of_dvd (by decide : 0<1) h)

private theorem prime_flag_complete {n : ℕ} (large : 316<n) (hp : n.Prime) : primeFlag n=true := by
  simp only [primeFlag,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨large,hp.coprime_iff_not_dvd.mpr (fun d => large.not_ge (hp.dvd_factorial.mp (d.trans factor_dvd)))⟩

private theorem shift_form {g : ℕ} (hg : g∈shifts) : ∃ a b : ℕ, g=2^a*3^b ∧ g≤1152 := by
  have tab : shifts.all (fun u => decide (∃ a : Fin 12, ∃ b : Fin 8, u=2^a.val*3^b.val ∧ u≤1152)) = true := by
    decide +kernel
  obtain ⟨a,b,eq,small⟩ := of_decide_eq_true (List.all_eq_true.mp tab g hg)
  exact ⟨a.val,b.val,eq,small⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk0 : chunk 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk1 : chunk 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk2 : chunk 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk3 : chunk 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk4 : chunk 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk5 : chunk 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk6 : chunk 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk7 : chunk 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk8 : chunk 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk9 : chunk 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk10 : chunk 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk11 : chunk 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk12 : chunk 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk13 : chunk 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk14 : chunk 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk15 : chunk 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk16 : chunk 16 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk17 : chunk 17 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk18 : chunk 18 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk19 : chunk 19 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk20 : chunk 20 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk21 : chunk 21 = true := by decide +kernel

private theorem all_chunks (k : ℕ) (hk : k<22) : chunk k=true := by
  have all : [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21].all chunk = true := by
    simp only [List.all_cons,List.all_nil,chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13,chunk14,chunk15,chunk16,chunk17,chunk18,chunk19,chunk20,chunk21,Bool.and_self]
  have eq : List.range 22 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] := by decide +kernel
  rw [← eq] at all
  exact List.all_eq_true.mp all k (List.mem_range.mpr hk)

/-- A prime (rather than only a prime power) is found in the finite range. -/

theorem OMA.solution : OMA.R_oeis_a394660_R2_H1_R1.H1 := by
  intro p lo hi hp
  let k := (p-1001)/4500
  let i := (p-1001)%4500
  have hk : k<22 := by dsimp [k]; omega
  have hi' : i<4500 := Nat.mod_lt _ (by decide)
  have key : 1001+4500*k+i=p := by dsimp [k,i]; omega
  have hc := all_chunks k hk
  unfold chunk at hc
  have yes := List.all_eq_true.mp hc i (List.mem_range.mpr hi')
  rw [key] at yes
  simp only [passes,prime_flag_complete (by omega : 316<p) hp,Bool.not_true,Bool.false_or,List.any_eq_true] at yes
  obtain ⟨g,hg,flag⟩ := yes
  obtain ⟨a,b,rfl,bound⟩ := shift_form hg
  exact ⟨a,b,bound,prime_flag_sound (by omega) flag⟩

