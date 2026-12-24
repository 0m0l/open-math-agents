import OMAReductions.R_oeis_a394660_R2
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

/-!
For every prime between 1001 and 100000 a prime predecessor lies at a
3-smooth distance at most 1152. Under the parent's pure-shift exclusion
that predecessor yields a mixed shift. For larger primes only the case
without any short mixed prime-power witness needs further work.
Source: https://oeis.org/A394660.
-/
namespace OMA.R_oeis_a394660_R2_H1_R1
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
def H1 : Prop := ∀ p : ℕ, 1000<p → p≤100000 → p.Prime →
  ∃ a b : ℕ, 2^a*3^b≤1152 ∧ (p-2^a*3^b).Prime

theorem H1_holds : H1 := by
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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- At 70979 the smallest 3-smooth distance to a smaller prime is exactly 1152. -/
theorem sharp_gap :
    (70979:ℕ).Prime ∧ (69827:ℕ).Prime ∧ 70979-69827 = (2:ℕ)^7*3^2 ∧
    ∀ a b : ℕ, 2^a*3^b<1152 → ¬ (70979-2^a*3^b).Prime := by
  have tab : ∀ a : Fin 12, ∀ b : Fin 8, 2^a.val*3^b.val<1152 →
      primeFlag (70979-2^a.val*3^b.val) = false := by decide +kernel
  refine ⟨prime_flag_sound (by decide) (by decide +kernel),
    prime_flag_sound (by decide) (by decide +kernel),by decide,?_⟩
  intro a b small
  have pa : (2:ℕ)^a ≤ 2^a*3^b := Nat.le_mul_of_pos_right _ (by positivity)
  have pb : (3:ℕ)^b ≤ 2^a*3^b := Nat.le_mul_of_pos_left _ (by positivity)
  have ha : a<12 := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
    have fixed : (2:ℕ)^12=4096 := by decide
    rw [fixed] at h
    omega
  have hb : b<8 := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) bad
    have fixed : (3:ℕ)^8=6561 := by decide
    rw [fixed] at h
    omega
  have failure : primeFlag (70979-2^a*3^b)=false := tab ⟨a,ha⟩ ⟨b,hb⟩ small
  intro prime
  have found := prime_flag_complete (by omega : 316<70979-2^a*3^b) prime
  rw [found] at failure
  contradiction

private theorem mixed_count {p q a b : ℕ} (hq : IsPrimePow q) (lo : 2≤q) (hi : q<p)
    (ha : 0<a) (hb : 0<b) (shift : p-q = 2^a*3^b) :
    0 < ((Finset.Ico 2 p).filter (fun q => IsPrimePow q ∧
        ∃ a b : ℕ, 0<a ∧ 0<b ∧ p-q=2^a*3^b)).card := by
  apply Finset.card_pos.mpr
  exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,hq,a,b,ha,hb,shift⟩⟩

/-- At any scale d=2^a*3^b with a,b positive, every prime power at distance
d, 2d, 3d, or 4d already settles the candidate count. -/
theorem short_progression {p q a b j : ℕ} (hq : IsPrimePow q) (lo : 2≤q) (hi : q<p)
    (ha : 0<a) (hb : 0<b) (lower : 1≤j) (upper : j≤4) (gap : p-q=2^a*3^b*j) :
    0 < ((Finset.Ico 2 p).filter (fun q => IsPrimePow q ∧
        ∃ a b : ℕ, 0<a ∧ 0<b ∧ p-q=2^a*3^b)).card := by
  rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl
  · exact mixed_count hq lo hi ha hb (by simpa using gap)
  · apply mixed_count (a:=a+1) (b:=b) hq lo hi (by omega) hb
    rw [gap,pow_succ]; ring
  · apply mixed_count (a:=a) (b:=b+1) hq lo hi ha (by omega)
    rw [gap,pow_succ]; ring
  · apply mixed_count (a:=a+2) (b:=b) hq lo hi (by omega) hb
    rw [gap,pow_add]; ring

/-- Larger primes without any pure prime shift or short mixed prime-power
shift must admit a longer mixed prime-power shift. -/
def H2 : Prop := ∀ p : ℕ, 100000<p → p.Prime →
  ¬ (∃ q k : ℕ, q.Prime ∧ q<p ∧ (p-q=2^k ∨ p-q=3^k)) →
  ¬ (∃ a b : ℕ, 0<a ∧ 0<b ∧ 2^a*3^b≤1152 ∧ IsPrimePow (p-2^a*3^b)) →
  ∃ q a b : ℕ, 2≤q ∧ q<p ∧ IsPrimePow q ∧ 0<a ∧ 0<b ∧ 1152<2^a*3^b ∧ p-q=2^a*3^b

theorem main : H1 → H2 → OMA.R_oeis_a394660_R2.H1 := by
  intro finite tail p hp lo none
  by_cases upto : p≤100000
  · obtain ⟨a,b,_,prime⟩ := finite p lo upto hp
    let q := p-2^a*3^b
    have hq : q.Prime := prime
    have two := hq.two_le
    have positive : 0 < (2:ℕ)^a*3^b := by positivity
    have below : q<p := by dsimp [q] at *; omega
    have gap : p-q=2^a*3^b := by dsimp [q] at *; omega
    by_cases az : a=0
    · subst a
      exact (none ⟨q,b,hq,below,Or.inr (by simpa using gap)⟩).elim
    by_cases bz : b=0
    · subst b
      exact (none ⟨q,a,hq,below,Or.inl (by simpa using gap)⟩).elim
    exact mixed_count hq.isPrimePow two below (by omega) (by omega) gap
  · by_cases near : ∃ a b : ℕ, 0<a ∧ 0<b ∧ 2^a*3^b≤1152 ∧ IsPrimePow (p-2^a*3^b)
    · obtain ⟨a,b,ha,hb,small,prime⟩ := near
      have positive : 0<(2:ℕ)^a*3^b := by positivity
      exact mixed_count prime (by omega) (by omega) ha hb (by omega)
    · obtain ⟨q,a,b,qlo,qhi,prime,ha,hb,_,gap⟩ := tail p (by omega) hp none near
      exact mixed_count prime qlo qhi ha hb gap

end OMA.R_oeis_a394660_R2_H1_R1
