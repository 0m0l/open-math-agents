import OMAReductions.R_Erdos375_erdos_375_R1
import Mathlib

/-! The long-block Grimm hypothesis follows from a bound on consecutive prime gaps.
The finite part can be checked against published prime-gap data. -/

namespace OMA.R_Erdos375_erdos_375_R1_H1_R2

private theorem prime_in_window {n : ℕ} (hn : 127 ≤ n)
    (h : ∀ p q : ℕ, 127 ≤ p → p.Prime → q.Prime → p < q →
      (∀ r, p < r → r < q → ¬ r.Prime) → q ≤ p + p.sqrt + 1) :
    ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + n.sqrt + 1 := by
  let p := Nat.findGreatest Nat.Prime n
  have h127 : Nat.Prime 127 := by decide
  have hp₁ : 127 ≤ p := Nat.le_findGreatest hn h127
  have hp₂ : p ≤ n := Nat.findGreatest_le _
  have hp₃ : p.Prime := Nat.findGreatest_spec hn h127
  have hex : ∃ q, n < q ∧ q.Prime := by
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (n+1)
    exact ⟨q, hq, hqp⟩
  let q := Nat.find hex
  have hq := Nat.find_spec hex
  have hgap : ∀ r, p < r → r < q → ¬ r.Prime := by
    intro r hpr hrq hr
    rcases le_or_gt r n with hnr | hnr
    · have : r ≤ p := Nat.le_findGreatest hnr hr
      omega
    · exact (Nat.find_min hex hrq) ⟨hnr, hr⟩
  have hb := h p q hp₁ hp₃ hq.2 (by omega) hgap
  have hs := Nat.sqrt_le_sqrt hp₂
  exact ⟨q, hq.2, hq.1, by omega⟩

private theorem contradict_gap {n k : ℕ} (hk : n < k*k)
    (hcomp : ∀ i < k, ¬ (n+i+1).Prime)
    {p : ℕ} (hp : p.Prime) (hnp : n < p) (hpn : p ≤ n+n.sqrt+1) : False := by
  have hk' := Nat.sqrt_lt.mpr hk
  have hi : p - n - 1 < k := by omega
  have he : n + (p - n - 1) + 1 = p := by omega
  exact hcomp (p - n - 1) hi (by simpa only [he] using hp)

private theorem restrict_representation {n k n' k' : ℕ}
    (h : ∃ p : Fin k → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ n + i + 1)
    (hs : n ≤ n') (he : n' + k' ≤ n + k) :
    ∃ p : Fin k' → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ n' + i + 1 := by
  obtain ⟨p, hpinj, hp⟩ := h
  let shift (i : Fin k') : Fin k := ⟨n'-n+i.val, by have := i.isLt; omega⟩
  refine ⟨p ∘ shift, hpinj.comp ?_, fun i => ?_⟩
  · intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    change n'-n+i.val = n'-n+j.val at hval
    omega
  · have hval : n + (shift i).val + 1 = n' + i.val + 1 := by dsimp [shift]; omega
    simpa only [Function.comp_apply, hval] using hp (shift i)

private theorem repr_7 :
    ∃ p : Fin 3 → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ 7+i+1 := by
  let p : Fin 3 → ℕ := ![2, 3, 5]
  exact ⟨p, by decide, by decide⟩

private theorem repr_23 :
    ∃ p : Fin 5 → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ 23+i+1 := by
  let p : Fin 5 → ℕ := ![2, 5, 13, 3, 7]
  exact ⟨p, by decide, by decide⟩

private theorem repr_113 :
    ∃ p : Fin 13 → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ 113+i+1 := by
  let p : Fin 13 → ℕ := ![19, 23, 29, 13, 59, 7, 3, 11, 61, 41, 31, 5, 2]
  exact ⟨p, by decide, by decide⟩

private theorem small_cover : ∀ n : Fin 127,
    n.val ≤ 1 ∨ n.val = 7 ∨ n.val = 23 ∨ n.val = 113 ∨ n.val = 114 ∨ n.val = 115 ∨
      ∃ p : Fin 128, p.val.Prime ∧ n.val < p.val ∧ p.val ≤ n.val + n.val.sqrt + 1 := by
  decide +kernel

private theorem small_blocks {n k : ℕ} (hn : n < 127) (hkn : k < n) (hk : n < k*k)
    (hcomp : ∀ i < k, ¬ (n+i+1).Prime) :
    ∃ p : Fin k → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ n+i+1 := by
  have hc := small_cover ⟨n, hn⟩
  change n ≤ 1 ∨ n = 7 ∨ n = 23 ∨ n = 113 ∨ n = 114 ∨ n = 115 ∨
    ∃ p : Fin 128, p.val.Prime ∧ n < p.val ∧ p.val ≤ n+n.sqrt+1 at hc
  rcases hc with hs | h7 | h23 | h113 | h114 | h115 | ⟨p, hp, hnp, hpn⟩
  · have hk1 : k ≤ 1 := by omega
    have hk2 := Nat.mul_le_mul hk1 hk1
    omega
  · subst n
    have hle : k ≤ 3 := by
      by_contra! h
      exact hcomp 3 (by omega) (by decide)
    exact restrict_representation repr_7 (by omega) (by omega)
  · subst n
    have hle : k ≤ 5 := by
      by_contra! h
      exact hcomp 5 (by omega) (by decide)
    exact restrict_representation repr_23 (by omega) (by omega)
  · subst n
    have hle : k ≤ 13 := by
      by_contra! h
      exact hcomp 13 (by omega) (by decide)
    exact restrict_representation repr_113 (by omega) (by omega)
  · subst n
    have hle : k ≤ 12 := by
      by_contra! h
      exact hcomp 12 (by omega) (by decide)
    exact restrict_representation repr_113 (by omega) (by omega)
  · subst n
    have hle : k ≤ 11 := by
      by_contra! h
      exact hcomp 11 (by omega) (by decide)
    exact restrict_representation repr_113 (by omega) (by omega)
  · exact (contradict_gap hk hcomp hp hnp hpn).elim

/-- The square-root gap bound over the finite range of the published gap census. -/
def H1 : Prop :=
  ∀ p q : ℕ, 127 ≤ p → p ≤ 4 * 10^18 → p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) → q ≤ p + p.sqrt + 1

/-- The same gap bound above the published cutoff. -/
def H2 : Prop :=
  ∀ p q : ℕ, 4 * 10^18 < p → p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) → q ≤ p + p.sqrt + 1

theorem main : H1 → H2 → OMA.R_Erdos375_erdos_375_R1.H1 := by
  intro hfinite hlarge n _ k hkn hk hcomp
  by_cases hn : n < 127
  · exact small_blocks hn hkn hk hcomp
  have hgap (p q : ℕ) (hp : 127 ≤ p) (hpp : p.Prime) (hqp : q.Prime) (hpq : p < q)
      (hbetween : ∀ r, p < r → r < q → ¬ r.Prime) :
      q ≤ p + p.sqrt + 1 := by
    by_cases hcut : p ≤ 4 * 10^18
    · exact hfinite p q hp hcut hpp hqp hpq hbetween
    · exact hlarge p q (lt_of_not_ge hcut) hpp hqp hpq hbetween
  obtain ⟨q, hq, hnq, hqn⟩ := prime_in_window (le_of_not_gt hn) hgap
  exact (contradict_gap hk hcomp hq hnq hqn).elim

end OMA.R_Erdos375_erdos_375_R1_H1_R2