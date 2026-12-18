import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1

/-! Exclude widths congruent to 3 modulo 4 and widths with a prime
terminal baseline value by the two strict singleton comparisons. -/

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1_H1_R1
open OMA.S_mo_388795

private theorem singletonPrime {n : Nat} (h : 0 < C n n) :
    ((n ^ 2 - n + 4) / 2).Prime := by
  obtain ⟨m, hm⟩ := Finset.card_pos.mp h
  obtain ⟨hmI, hmp⟩ := Finset.mem_filter.mp hm
  have eq : m = n := by
    have := Finset.mem_Icc.mp hmI
    omega
  simpa [eq] using hmp

private theorem singletonAtMostOne (n : Nat) : C n n ≤ 1 := by
  unfold C
  calc
    _ ≤ (Finset.Icc n n).card := Finset.card_filter_le _ _
    _ = 1 := by simp

private theorem parity (n : Nat) :
    (n * (n - 1) / 2 + 2) % 2 =
      ((n % 4) * (n % 4 - 1) / 2 + 2) % 2 := by
  let f (x : Nat) := x * (x - 1) / 2 + 2
  change f n % 2 = f (n % 4) % 2
  have step (a : Nat) : f (a + 4) % 2 = f a % 2 := by
    by_cases h : 1 ≤ a
    · have h₁ : a + 4 - 1 = (a-1)+4 := by omega
      have h₂ : (a+4)*((a-1)+4) = a * (a-1) + (2*a+3)*2*2 := by
        simp only [Nat.mul_add, Nat.add_mul]
        omega
      unfold f
      rw [h₁,h₂,Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      omega
    · have : a = 0 := by omega
      subst a
      decide
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 4
    · rw [Nat.mod_eq_of_lt hn]
    · have eq : n - 4 + 4 = n := by omega
      calc
        f n % 2 = f (n - 4) % 2 := (congrArg (fun x => f x % 2) eq).symm.trans (step (n - 4))
        _ = f ((n - 4) % 4) % 2 := ih _ (by omega)
        _ = f (n % 4) % 2 := by rw [← Nat.mod_eq_sub_mod (by omega : n ≥ 4)]

private theorem primePhase {n : Nat} (hn : 51 ≤ n)
    (hp : ((n ^ 2 - n + 4) / 2).Prime) : n % 4 = 2 ∨ n % 4 = 3 := by
  have eq : n ^ 2 - n + 4 = n * (n - 1) + 4 := by
    rw [pow_two, Nat.mul_sub, Nat.mul_one]
  have growth : 51 * 50 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
  have odd : ((n ^ 2 - n + 4) / 2) % 2 = 1 :=
    hp.eq_two_or_odd.resolve_left (by rw [eq]; omega)
  have same : (n ^ 2 - n + 4) / 2 = n * (n - 1) / 2 + 2 := by rw [eq]; omega
  rw [same, parity n] at odd
  have r : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : (n % 4) <;> simp_all

/-- Widths through 90 after the strict singleton exclusions. -/
def H1 : Prop :=
  ∀ u v : Nat, 50 ≤ u → u ≤ 90 → u ≠ 94248 → u ≤ v → u % 4 ≠ 3 → C u u = 0 → C v v = 0 →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

/-- Larger bounded widths after the strict singleton exclusions. -/
def H2 : Prop :=
  ∀ u v : Nat, 90 < u → u < 254988 → u ≠ 94248 → u ≤ v → u % 4 ≠ 3 → C u u = 0 → C v v = 0 →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1_H2_R1.H1 := by
  intro small large u v hu hb he hv huW hvW hs
  have h := hs 1 (by omega) (by omega)
  rw [show u - 1 + 1 = u by omega, show v - 1 + 1 = v by omega,
      show u + v - 1 + 1 = u + v by omega] at h
  have h0 : C u u = 0 := by
    have := singletonAtMostOne (v + 1)
    omega
  have hV0 : C v v = 0 := by
    have := singletonAtMostOne (u + v)
    have hmax : C v v ≤ max (C u u) (C v v) := le_max_right _ _
    omega
  have L : 0 < C (v + 1) (v + 1) := by omega
  have R : 0 < C (u + v) (u + v) := by omega
  have pL := primePhase (by omega) (singletonPrime L)
  have pR := primePhase (by omega) (singletonPrime R)
  have neq : u % 4 ≠ 3 := by omega
  by_cases hlim : u ≤ 90
  · exact small u v hu hlim he hv neq h0 hV0 huW hvW hs
  · exact large u v (by omega) hb he hv neq h0 hV0 huW hvW hs

end OMA.R_mo_388795_R1_H2_R1_H2_R1_H1_R1
