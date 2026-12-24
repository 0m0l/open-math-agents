import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3
/- References:
Mathlib contributors, Nat.pow_pow_add_primeFactors_one_lt, https://leanprover-community.github.io/mathlib4_docs/find/?pattern=Nat.pow_pow_add_primeFactors_one_lt
i-kacba, medium_bounds in the Erdos1052 reduction, 2026, https://github.com/lefttosolve2/open-math-agents/pull/98734
-/
/-! A bounded scan for Fermat divisors in a prime successor product. -/
open Finset

namespace FermatSeedFloor

private def residue (q : ℕ) : ℕ → ℕ
  | 0 => 2 % q
  | n+1 => let r := residue q n; (r*r) % q

private theorem residue_eq (q n : ℕ) : residue q n = 2^(2^n) % q := by
  induction n with
  | zero => simp [residue]
  | succ n ih => rw [residue, ih, ← Nat.mul_mod, pow_succ (2:ℕ) n, pow_mul, pow_two]

private def misses (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, r => (r+1 != q) && misses q n (r*r%q)

private theorem misses_sound {q n s : ℕ} (h : misses q n (residue q s) = true)
    {t : ℕ} (lo : s ≤ t) (hi : t < s+n) : residue q t + 1 ≠ q := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [misses, Bool.and_eq_true, bne_iff_ne] at h
    by_cases e : t = s
    · simpa [e] using h.1
    · exact ih (s := s+1) h.2 (by omega) (by omega)

private def trial (j : ℕ) : Bool :=
  let q := 6291456*j+4194305
  (q == 167772161) || misses q 17 (residue q 20)

private def scan (s : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => trial (s+n) && scan s n

private theorem scan_sound {s n j : ℕ} (h : scan s n = true)
    (lo : s ≤ j) (hi : j < s+n) : trial j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    by_cases e : j = s+n
    · simpa [e] using h.1
    · exact ih h.2 (by omega)

private def tiles (s : ℕ) : ℕ → Prop
  | 0 => scan (128*s) 128 = true
  | h+1 => tiles (2*s) h ∧ tiles (2*s+1) h

private theorem tiles_sound {h s j : ℕ} (ok : tiles s h)
    (lo : 128 * s * 2^h ≤ j) (hi : j < 128 * (s+1) * 2^h) :
    trial j = true := by
  induction h generalizing s with
  | zero => exact scan_sound ok (by simpa using lo) (by simpa [Nat.mul_add] using hi)
  | succ h ih =>
    by_cases mid : j < 128*(2*s+1)*2^h
    · apply ih ok.1 _ mid
      convert lo using 1 <;> ring
    · apply ih ok.2 (by omega)
      convert hi using 1 <;> ring

private theorem block0 : tiles 0 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem block1 : tiles 1 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem block2 : tiles 2 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem block3 : tiles 3 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem block4 : tiles 4 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem block5 : tiles 5 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem block6 : tiles 6 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem block7 : tiles 7 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem block8 : tiles 8 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem block9 : tiles 9 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem block10 : tiles 10 5 := by
  simp only [tiles, Nat.reduceMul, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem all_trials (j : ℕ) (h : j < 43691) : trial j = true := by
  have cert : ∀ i < 11, tiles i 5 := by
    intro i hi
    interval_cases i
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
  apply tiles_sound (cert (j/4096) (by omega))
  · simp only [Nat.reducePow]
    omega
  · simp only [Nat.reducePow]
    omega

private theorem exclude_seed {P : Finset ℕ} {a : ℕ} (pr : ∀ p ∈ P, p.Prime)
    (ledger : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p)
    (seed : 167772161 ∈ P) : False := by
  have force {r p : ℕ} (rr : r.Prime) (big : 3 < r) (hp : p ∈ P) (hd : r ∣ p+1) : r ∈ P := by
    have paid := hd.trans ((Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hp).trans ledger)
    have cop : r.Coprime (2^a * 3^7) :=
      ((rr.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)).pow_right a).mul_right
        ((rr.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by decide : 0<3) h; omega)).pow_right 7)
    obtain ⟨x,hx,div⟩ := (rr.prime.dvd_finsetProd_iff _).mp (cop.dvd_of_dvd_mul_left paid)
    rw [(Nat.prime_dvd_prime_iff_eq rr (pr x (mem_of_mem_erase hx))).mp div]
    exact mem_of_mem_erase hx
  have h27 := force (r := 27962027) (by norm_num) (by decide) seed (by decide)
  have h103 := force (r := 103) (by norm_num) (by decide) h27 (by decide)
  have h13 := force (r := 13) (by norm_num) (by decide) h103 (by decide)
  have h7541 := force (r := 7541) (by norm_num) (by decide) h27 (by decide)
  have h419 := force (r := 419) (by norm_num) (by decide) h7541 (by decide)
  have h7 := force (r := 7) (by norm_num) (by decide) h13 (by decide)
  have both : 49 ∣ ∏ p ∈ P, (p+1) := by
    have hd : (7*7:ℕ) ∣ (13+1)*(419+1) := by decide
    refine hd.trans ?_
    rw [← mul_prod_erase P (fun x : ℕ => x+1) h13,
        ← mul_prod_erase (P.erase 13) (fun x : ℕ => x+1) (mem_erase.mpr ⟨by decide, h419⟩),
        ← mul_assoc]
    exact dvd_mul_right _ _
  have cop : Nat.Coprime 49 (2^a*3^7) :=
    ((by decide : Nat.Coprime 49 2).pow_right a).mul_right (by decide)
  have paid := cop.dvd_of_dvd_mul_left (both.trans ledger)
  have h7' : 7 ∈ P.erase 547 := mem_erase.mpr ⟨by decide,h7⟩
  rw [← mul_prod_erase (P.erase 547) (fun x : ℕ => x) h7'] at paid
  have d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) (show 7*7 ∣ 7 * _ from paid)
  have prime7 : Nat.Prime 7 := by decide
  obtain ⟨x,hx,div⟩ := (prime7.prime.dvd_finsetProd_iff _).mp d
  exact (mem_erase.mp hx).1 ((Nat.prime_dvd_prime_iff_eq prime7 (pr x (mem_of_mem_erase (mem_of_mem_erase hx)))).mp div).symm

end FermatSeedFloor

open FermatSeedFloor

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3.H1 := by
  intro P a q t pr _ ledger hq three phase level fermat
  by_contra! small
  have small' : q ≤ 274877906944 := small
  have pq := pr q hq
  have ne : q ≠ 2 := by rintro rfl; exact (by decide : ¬ (2:ℕ)%2097152=1) phase
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt pq ne fermat
  have kp : 1 ≤ k := by
    by_contra! h
    have e : k = 0 := Nat.lt_one_iff.mp h
    simp [e] at hk
    exact pq.ne_one hk
  have scale : 2^(t+1) ≤ k*2^(t+1) := by
    simpa using Nat.mul_le_mul_right (2^(t+1)) kp
  have upper : t < 37 := by
    by_contra! h
    have b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 38 ≤ t+1 by exact Nat.succ_le_succ h)
    change 274877906944 ≤ _ at b
    clear * - b scale small' hk
    omega
  let j := q / 2097152 / 3
  have form : q = 6291456*j + 4194305 := by dsimp [j]; clear * - phase three; omega
  have good := all_trials j (by clear * - form small'; omega)
  simp only [trial, ← form, Bool.or_eq_true, beq_iff_eq] at good
  rcases good with eq | miss
  · exact exclude_seed pr ledger (eq ▸ hq)
  · have different := misses_sound miss level (by exact upper : t < 20+17)
    have ltq : residue q t < q := by rw [residue_eq]; exact Nat.mod_lt _ pq.pos
    have hlt : residue q t + 1 < q := by clear * - different ltq; omega
    have z := Nat.mod_eq_zero_of_dvd fermat
    rw [Nat.add_mod, ← residue_eq, Nat.mod_eq_of_lt (pq.one_lt : 1 < q),
      Nat.mod_eq_of_lt hlt] at z
    exact Nat.noConfusion z

