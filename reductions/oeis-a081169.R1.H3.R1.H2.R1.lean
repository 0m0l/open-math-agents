import OMAReductions.R_oeis_a081169_R1_H3_R1

/-!
# Uniform descent certified by two trajectories modulo 262144

For a fixed residue, compare the trajectories from `r` and `262144 + r`.
As long as their parities agree, the orbit of every `262144*t + r` is the
same affine function of `t`, with the two trajectories giving its constant
term and its slope. A strict drop at the first anchor and a nonincreasing
slope give a strict drop throughout the entire residue class.

The 24-, 26- and 29-step tests remove 1151 of the 3104 lifts of the parent
residues. The remaining lifts are divided by their original residue class.
-/

namespace OMA.R_oeis_a081169_R1_H3_R1_H2_R1

open OMA.S_oeis_a081169

private theorem affineStep {a b : ℕ} (ha : a % 2 = 0) (t : ℕ) :
    tmap (a*t+b) = (if b % 2 = 0 then a/2 else 3*a)*t + tmap b := by
  have hp : (a*t+b) % 2 = b % 2 := by
    rw [Nat.add_mod, Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  unfold tmap
  rw [hp]
  by_cases hb : b % 2 = 0
  · simp only [if_pos hb]
    have haa : a = 2 * (a / 2) := by omega
    have hbb : b = 2 * (b / 2) := by omega
    have hh : a * t + b = 2 * ((a / 2) * t + b / 2) := by
      calc
        a*t+b = (2 * (a/2))*t + 2*(b/2) := congrArg₂ (fun x y : ℕ => x*t+y) haa hbb
        _ = _ := by ring
    rw [hh]
    omega
  · simp only [if_neg hb]
    have hb' : 1 ≤ 3*b := by omega
    rw [show 3*(a*t+b) = (3*a)*t + 3*b by ring]
    omega

private theorem affineIterate (m r k : ℕ)
    (hp : ∀ j < k, (tmap^[j]) r % 2 = (tmap^[j]) (m+r) % 2) :
    ∀ t : ℕ, (tmap^[k]) (m*t+r) = ((tmap^[k]) (m+r) - (tmap^[k]) r)*t + (tmap^[k]) r := by
  have affine : ∃ a : ℕ, (tmap^[k]) (m+r) = a + (tmap^[k]) r ∧
      ∀ t : ℕ, (tmap^[k]) (m*t+r) = a*t + (tmap^[k]) r := by
    induction k with
    | zero => exact ⟨m, rfl, fun _ => rfl⟩
    | succ k ih =>
        obtain ⟨a, hOne, hAll⟩ := ih (fun j hj => hp j (Nat.lt_trans hj (Nat.lt_succ_self k)))
        let b := (tmap^[k]) r
        have ha : a % 2 = 0 := by
          have hh := hp k (Nat.lt_succ_self k)
          rw [hOne] at hh
          omega
        refine ⟨if b % 2 = 0 then a/2 else 3*a, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hOne]
          simpa only [Nat.mul_one, b] using affineStep (a := a) (b := b) ha 1
        · intro t
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hAll t]
          exact affineStep (a := a) (b := b) ha t
  obtain ⟨a, hOne, hAll⟩ := affine
  have hdelta : (tmap^[k]) (m+r) - (tmap^[k]) r = a := by omega
  simp only [hdelta]
  exact hAll

/-- The two anchored trajectories certify one drop for an entire congruence class. -/
theorem endpointDescent {m r k : ℕ}
    (hp : ∀ j < k, (tmap^[j]) r % 2 = (tmap^[j]) (m+r) % 2)
    (hd : (tmap^[k]) r < r)
    (hs : (tmap^[k]) (m+r) - (tmap^[k]) r ≤ m) (t : ℕ) :
    (tmap^[k]) (m*t+r) < m*t+r := by
  rw [affineIterate m r k hp t]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t hs) hd

/-- One lifted residue from the first group already descends uniformly. -/
theorem desc129 (t : ℕ) : (tmap^[26]) (262144*t+129) < 262144*t+129 := by
  apply endpointDescent (k := 26)
  · have h : ∀ j : Fin 26, (tmap^[j.val]) 129 % 2 = (tmap^[j.val]) (262144+129) % 2 := by
      decide +kernel
    exact fun j hj => h ⟨j,hj⟩
  · decide
  · decide

/-- One lifted residue from the second group already descends uniformly. -/
theorem desc165 (t : ℕ) : (tmap^[24]) (262144*t+165) < 262144*t+165 := by
  apply endpointDescent (k := 24)
  · have h : ∀ j : Fin 24, (tmap^[j.val]) 165 % 2 = (tmap^[j.val]) (262144+165) % 2 := by
      decide +kernel
    exact fun j hj => h ⟨j,hj⟩
  · decide
  · decide

/-- The unresolved lifts from residues 129, 145 modulo 256. -/
def H1 : Prop := ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y → (y % 256 = 129 ∨ y % 256 = 145) →
  y % 8192 ∉ ([145, 185, 401, 421, 441, 657, 677, 697, 933, 953, 1169, 1189, 1209, 1445, 1465, 1681, 1701,
   1977, 2213, 2233, 2449, 2469, 2489, 2705, 2725, 3001, 3217, 3237, 3481, 3513, 3713, 3729,
   3737, 3749, 3969, 3993, 4225, 4281, 4505, 4517, 4537, 4737, 4753, 4773, 5049, 5285, 5529,
   5561, 5761, 5777, 5797, 6545, 6585, 6801, 6821, 7057, 7313, 7569, 7577, 7609, 7809, 7825,
   7845] : List ℕ) →
  let r := y % 262144
  (¬ ∃ k ∈ ([24, 26, 29] : List ℕ),
    (∀ j < k, (tmap^[j]) r % 2 = (tmap^[j]) (262144+r) % 2) ∧
    (tmap^[k]) r < r ∧ (tmap^[k]) (262144+r) - (tmap^[k]) r ≤ 262144) →
  ∃ k : ℕ, (tmap^[k]) y < y

/-- The unresolved lifts from residues 153, 165, 185 modulo 256. -/
def H2 : Prop := ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y → (y % 256 = 153 ∨ y % 256 = 165 ∨ y % 256 = 185) →
  y % 8192 ∉ ([145, 185, 401, 421, 441, 657, 677, 697, 933, 953, 1169, 1189, 1209, 1445, 1465, 1681, 1701,
   1977, 2213, 2233, 2449, 2469, 2489, 2705, 2725, 3001, 3217, 3237, 3481, 3513, 3713, 3729,
   3737, 3749, 3969, 3993, 4225, 4281, 4505, 4517, 4537, 4737, 4753, 4773, 5049, 5285, 5529,
   5561, 5761, 5777, 5797, 6545, 6585, 6801, 6821, 7057, 7313, 7569, 7577, 7609, 7809, 7825,
   7845] : List ℕ) →
  let r := y % 262144
  (¬ ∃ k ∈ ([24, 26, 29] : List ℕ),
    (∀ j < k, (tmap^[j]) r % 2 = (tmap^[j]) (262144+r) % 2) ∧
    (tmap^[k]) r < r ∧ (tmap^[k]) (262144+r) - (tmap^[k]) r ≤ 262144) →
  ∃ k : ℕ, (tmap^[k]) y < y

theorem main : H1 → H2 → OMA.R_oeis_a081169_R1_H3_R1.H2 := by
  intro h1 h2 y hloop hy hcls h8192
  let r := y % 262144
  by_cases hw : ∃ k ∈ ([24, 26, 29] : List ℕ),
    (∀ j < k, (tmap^[j]) r % 2 = (tmap^[j]) (262144+r) % 2) ∧
    (tmap^[k]) r < r ∧ (tmap^[k]) (262144+r) - (tmap^[k]) r ≤ 262144
  · obtain ⟨k, _, hp, hd, hs⟩ := hw
    have ht : 262144 * (y / 262144) + r = y := by
      simpa only [r, Nat.add_comm] using Nat.mod_add_div y 262144
    exact ⟨k, ht ▸ endpointDescent hp hd hs (y / 262144)⟩
  · by_cases hc : y % 256 = 129 ∨ y % 256 = 145
    · exact h1 y hloop hy hc h8192 hw
    · exact h2 y hloop hy (by tauto) h8192 hw

end OMA.R_oeis_a081169_R1_H3_R1_H2_R1
