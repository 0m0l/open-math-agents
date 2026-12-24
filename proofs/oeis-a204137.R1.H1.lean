import OMAReductions.R_oeis_a204137_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! A new antidiagonal is `p` minus strictly increasing offsets once `p` is large.
Use Dirichlet's theorem to make each entry below the first row composite. -/
namespace A204137Certificate
open OMA.S_oeis_a204137

private theorem coprimeResidues (C : ℕ → ℕ) (n : ℕ) (hC : ∀ i, 0 < i → i ≤ n → 0 < C i) :
    ∃ m a : ℕ, 0 < m ∧ a.Coprime m ∧
      ∀ i, 0 < i → i ≤ n → ∃ q, q.Prime ∧ q ∣ m ∧ a ≡ C i [MOD q] := by
  induction n with
  | zero =>
    refine ⟨1, 0, by decide, by decide, ?_⟩
    intro i hi hj
    omega
  | succ n ih =>
    obtain ⟨m,a,hm,ha,hs⟩ := ih (fun i hi hj => hC i hi (by omega))
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (m + C (n+1) + 1)
    have hmq := (Nat.coprime_of_lt_prime (by omega : m ≠ 0) (by omega : m < q) hprime).symm
    have hcq := (Nat.coprime_of_lt_prime (by have := hC (n+1) (by omega) (by omega); omega : C (n+1) ≠ 0)
      (by omega : C (n+1) < q) hprime).symm
    obtain ⟨b,hbm,hbq⟩ := Nat.chineseRemainder hmq a (C (n+1))
    have hb1 : b.Coprime m := hbm.gcd_eq.trans ha
    have hb2 : b.Coprime q := hbq.gcd_eq.trans hcq
    refine ⟨m*q,b,Nat.mul_pos hm hprime.pos,hb1.mul_right hb2,?_⟩
    intro i hi hil
    by_cases h : i ≤ n
    · obtain ⟨s,hp,hd,hmod⟩ := hs i hi h
      exact ⟨s, hp, dvd_trans hd (dvd_mul_right m q), (hbm.of_dvd hd).trans hmod⟩
    · have eq : i = n+1 := by omega
      subst i
      exact ⟨q,hprime,dvd_mul_left q m,hbq⟩

private def R (L : List ℕ) (c : ℕ) : ℕ := L.getD c 0

private theorem getD_le_sum (L : List ℕ) (c : ℕ) : R L c ≤ L.sum := by
  induction L generalizing c with
  | nil => simp [R]
  | cons p L ih =>
    cases c with
    | zero => simp [R]
    | succ i =>
      have h : L.getD i 0 ≤ L.sum := ih i
      change L.getD i 0 ≤ p + L.sum
      omega

private theorem tab_le_sum (L : List ℕ) (r c : ℕ) : tab (R L) r c ≤ L.sum := by
  induction r generalizing c with
  | zero => exact getD_le_sum L c
  | succ r ih =>
    have h₁ := ih c
    have h₂ := ih (c+1)
    change Int.natAbs ((tab (R L) r c : ℤ) - tab (R L) r (c+1)) ≤ L.sum
    omega

private theorem tab_preserved (L : List ℕ) (p r c : ℕ) (h : r+c < L.length) :
    tab (R (L++[p])) r c = tab (R L) r c := by
  induction r generalizing c with
  | zero => exact List.getD_append L [p] 0 c (by omega)
  | succ r ih =>
    simp only [tab]
    rw [ih c (by omega), ih (c+1) (by omega)]

private def shift (L : List ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => shift L r + tab (R L) r (L.length-(r+1))

private theorem shift_step (L : List ℕ) (hV : Valid L) {i : ℕ} (hi : i < L.length) :
    shift L i < shift L (i+1) := by
  have hpos := (hV.1 i (L.length-(i+1)) (by omega)).1
  rw [shift]
  change 0 < tab (R L) i (L.length - (i+1)) at hpos
  omega

private theorem shift_mono (L : List ℕ) (hV : Valid L) {i j : ℕ}
    (hij : i < j) (hj : j ≤ L.length) : shift L i < shift L j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := shift_step L hV (i := j) (by omega)
    by_cases hs : i = j
    · simpa only [hs] using h
    · exact lt_trans (ih (by omega) (by omega)) h

private theorem tab_new (L : List ℕ) (p r c : ℕ) (h : r+c = L.length) (hp : shift L r ≤ p) :
    tab (R (L++[p])) r c = p-shift L r := by
  induction r generalizing c with
  | zero =>
    have hc : c = L.length := by omega
    subst c
    simp [tab, R, shift]
  | succ r ih =>
    rw [tab, tab_preserved L p r c (by omega)]
    have hh : shift L (r+1) = shift L r + tab (R L) r c := by
      rw [shift, show L.length-(r+1) = c by omega]
    rw [ih (c+1) (by omega) (by omega)]
    have hneg : (tab (R L) r c : ℤ) - (p-shift L r : ℕ) = -((p-shift L (r+1) : ℕ) : ℤ) := by
      omega
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]

private theorem admissible (L : List ℕ) (hV : Valid L) :
    ∃ p, p.Prime ∧ Valid (L++[p]) := by
  let n := L.length
  obtain ⟨m,a,hm,ha,hr⟩ := coprimeResidues (shift L) n (fun i h0 hi =>
    shift_mono L hV h0 hi)
  obtain ⟨p,hpb,hprime,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (shift L n + L.sum + m) (Nat.ne_of_gt hm) ha
  have hb (i : ℕ) (hi : i ≤ n) : shift L i ≤ shift L n := by
    rcases eq_or_lt_of_le hi with he | he
    · rw [he]
    · exact (shift_mono L hV he (le_refl n)).le
  have hbnd (r c : ℕ) (he : r+c = n) :
      tab (R (L++[p])) r c = p-shift L r := tab_new L p r c he (by have := hb r (by omega); omega)
  have hext : (L++[p]).length = n+1 := by simp [n]
  refine ⟨p,hprime,?_,?_⟩
  · intro r c hrc
    change r+c < (L++[p]).length at hrc
    rw [hext] at hrc
    change 0 < tab (R (L++[p])) r c ∧ (Nat.Prime (tab (R (L++[p])) r c) ↔ r = 0)
    by_cases h : r+c < n
    · rw [tab_preserved L p r c h]
      exact hV.1 r c h
    · rw [hbnd r c (by omega)]
      have hrs := hb r (by omega)
      refine ⟨by omega, ?_⟩
      by_cases rz : r = 0
      · subst r
        simpa [shift] using hprime
      · obtain ⟨q,hqp,hqd,hqc⟩ := hr r (by omega) (by omega)
        have hqle := Nat.le_of_dvd hm hqd
        have hrp : shift L r ≤ p := by omega
        have hd := (Nat.modEq_iff_dvd' hrp).mp ((hmod.of_dvd hqd).trans hqc).symm
        have hnprime : ¬ (p-shift L r).Prime := by
          intro h'
          rcases h'.eq_one_or_self_of_dvd q hd with h1 | h2
          · have := hqp.two_le
            omega
          · omega
        simp [rz, hnprime]
  · intro r c r' c' hrc hrc' he
    change r+c < (L++[p]).length at hrc
    change r'+c' < (L++[p]).length at hrc'
    rw [hext] at hrc hrc'
    change tab (R (L++[p])) r c = tab (R (L++[p])) r' c' at he
    by_cases h1 : r+c < n <;> by_cases h2 : r'+c' < n
    · rw [tab_preserved L p r c h1, tab_preserved L p r' c' h2] at he
      exact hV.2 r c r' c' h1 h2 he
    · rw [tab_preserved L p r c h1, hbnd r' c' (by omega)] at he
      have := tab_le_sum L r c
      have := hb r' (by omega)
      omega
    · rw [hbnd r c (by omega), tab_preserved L p r' c' h2] at he
      have := tab_le_sum L r' c'
      have := hb r (by omega)
      omega
    · rw [hbnd r c (by omega), hbnd r' c' (by omega)] at he
      have hbr := hb r (by omega)
      have hbr' := hb r' (by omega)
      have hh : r = r' := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hl | hl
        · have := shift_mono L hV hl (by omega : r' ≤ L.length)
          omega
        · have := shift_mono L hV hl (by omega : r ≤ L.length)
          omega
      exact ⟨hh,by omega⟩

end A204137Certificate

open A204137Certificate OMA.S_oeis_a204137 in
theorem OMA.solution : OMA.R_oeis_a204137_R1.H1 := by
  intro n
  induction n with
  | zero => apply admissible; simp [rowList, Valid]
  | succ n ih =>
    obtain ⟨p,hp,hV⟩ := ih
    have hs : ({q : ℕ | q.Prime ∧ Valid (rowList n ++ [q])} : Set ℕ).Nonempty := ⟨p,hp,hV⟩
    apply admissible
    rw [rowList]
    exact (Nat.sInf_mem hs).2
