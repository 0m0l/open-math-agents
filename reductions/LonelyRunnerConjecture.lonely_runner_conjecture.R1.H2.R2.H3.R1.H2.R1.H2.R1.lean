import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1
import Mathlib

namespace LonelyRunnerSieve

private def Good (p t y : ℕ) : Prop :=
  p ≤ t * y % (8 * p) ∧ t * y % (8 * p) ≤ 7 * p

theorem good_reduce (p t y : ℕ) :
    Good p t (y % (8 * p)) ↔ Good p t y := by
  unfold Good
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem good_scale (p t u y : ℕ) :
    Good p t (u * y % (8 * p)) ↔ Good p (t * u) y := by
  rw [good_reduce]
  unfold Good
  rw [Nat.mul_assoc]

theorem good_reflect (p t y : ℕ) (hp : 0 < p) :
    Good p t (8 * p - y % (8 * p)) ↔ Good p t y := by
  let m := 8 * p
  let a := t * (m - y % m) % m
  let b := t * y % m
  have hm : 0 < m := by omega
  have ha : a < m := Nat.mod_lt _ hm
  have hb : b < m := Nat.mod_lt _ hm
  have hsum : (a + b) % m = 0 := by
    have hsplit := Nat.mod_add_div y m
    have hy := Nat.mod_lt y hm
    have hr : m - y % m + y = m + m * (y / m) := by omega
    dsimp [a, b]
    rw [← Nat.add_mod, ← Nat.mul_add, hr, Nat.add_comm m, ← Nat.mul_succ, ← Nat.mul_assoc]
    exact Nat.mod_eq_zero_of_dvd ⟨t * (y / m + 1), by simp only [Nat.succ_eq_add_one]; ac_rfl⟩
  change (p ≤ a ∧ a ≤ 7 * p) ↔ (p ≤ b ∧ b ≤ 7 * p)
  by_cases h : a + b < m
  · rw [Nat.mod_eq_of_lt h] at hsum
    omega
  · have hge : m ≤ a + b := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : a + b - m < m)] at hsum
    omega

theorem dvd_reduce (p d y : ℕ) (hd : d ∣ 8 * p) :
    d ∣ y % (8 * p) ↔ d ∣ y := Nat.dvd_mod_iff hd


theorem dvd_reflect (p d y : ℕ) (hp : 0 < p) (hd : d ∣ 8 * p) :
    d ∣ 8 * p - y % (8 * p) ↔ d ∣ y := by
  rw [← dvd_reduce p d y hd]
  have hr : y % (8 * p) ≤ 8 * p := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  constructor
  · intro h
    apply (Nat.dvd_add_iff_right h).mpr
    rwa [Nat.sub_add_cancel hr]
  · exact Nat.dvd_sub hd

private theorem residue_reflect (p r : ℕ) (hp : 0 < p)
    (hr : r ≤ 8 * p) (hn : r % p ≠ 0) :
    (8 * p - r) % p = p - r % p := by
  have ha := Nat.mod_lt (8 * p - r) hp
  have hb := Nat.mod_lt r hp
  have hsum : ((8 * p - r) % p + r % p) % p = 0 := by
    rw [← Nat.add_mod, Nat.sub_add_cancel hr, Nat.mul_mod_left]
  by_cases h : (8 * p - r) % p + r % p < p
  · rw [Nat.mod_eq_of_lt h] at hsum
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ (8 * p - r) % p + r % p),
      Nat.mod_eq_of_lt (by omega : (8 * p - r) % p + r % p - p < p)] at hsum
    omega

private def normalize (p y : ℕ) : ℕ :=
  let r := y % (8 * p)
  if r % p ≤ p / 2 then r else 8 * p - r

theorem good_normalize (p t y : ℕ) (hp : 0 < p) :
    Good p t (normalize p y) ↔ Good p t y := by
  dsimp only [normalize]
  split
  · exact good_reduce p t y
  · exact good_reflect p t y hp

theorem dvd_normalize (p d y : ℕ) (hp : 0 < p) (hd : d ∣ 8 * p) :
    d ∣ normalize p y ↔ d ∣ y := by
  dsimp only [normalize]
  split
  · exact dvd_reduce p d y hd
  · exact dvd_reflect p d y hp hd

theorem normalize_bounds (p y : ℕ) (hp : 0 < p) (hy : y % p ≠ 0) :
    normalize p y < 8 * p ∧ 1 ≤ normalize p y % p ∧ normalize p y % p ≤ p / 2 := by
  dsimp only [normalize]
  have hr := Nat.mod_lt y (show 0 < 8 * p by omega)
  have he : y % (8 * p) % p = y % p := Nat.mod_mod_of_dvd y (dvd_mul_left p 8)
  have hlt := Nat.mod_lt y hp
  have hpos : 0 < y % (8 * p) := by
    by_contra! h
    have hz : y % (8 * p) = 0 := by omega
    rw [hz, Nat.zero_mod] at he
    exact hy he.symm
  split
  · omega
  · rw [residue_reflect p _ hp hr.le (by rwa [he])]
    omega


theorem dvd_scale (p d u y : ℕ) (hd : d ∣ 8 * p) (hu : d.Coprime u) :
    d ∣ u * y % (8 * p) ↔ d ∣ y := by
  rw [dvd_reduce p d (u * y) hd]
  exact ⟨hu.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h u⟩

theorem same_residue_good (p t y z : ℕ) (he : y ≡ z [MOD 8 * p]) :
    Good p t y ↔ Good p t z := by
  have ht := he.mul_left t
  unfold Good
  rw [show t * y % (8 * p) = t * z % (8 * p) from ht]


theorem scale_even_anchor (p y : ℕ) (hp : p.Prime) (hc : Nat.Coprime 8 p)
    (hy : y % p ≠ 0) : ∃ u : ℕ, u % 8 = 1 ∧ (u * y) % p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (y : ZMod p) ≠ 0 := by
    intro h
    apply hy
    simpa [ZMod.val_natCast] using congrArg ZMod.val h
  let r := ((y : ZMod p)⁻¹).val
  have hr : (r * y) % p = 1 := by
    have he : (↑(r * y) : ZMod p) = 1 := by
      rw [Nat.cast_mul]
      dsimp [r]
      rw [ZMod.natCast_zmod_val]
      exact inv_mul_cancel₀ hz
    simpa only [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hp.one_lt] using
      congrArg ZMod.val he
  let u := Nat.chineseRemainder hc 1 r
  have hmod := u.property.2.mul_right y
  change (u.val * y) % p = (r * y) % p at hmod
  exact ⟨u, u.property.1, hmod.trans hr⟩

theorem scale_odd_anchor (p y : ℕ) (hc : Nat.Coprime 8 p) (hy : ¬2 ∣ y) :
    ∃ u : ℕ, u ≡ 1 [MOD p] ∧ (u * y) % 8 = 1 := by
  have hodd : ¬2 ∣ y % 8 := by
    rwa [Nat.dvd_mod_iff (by decide : 2 ∣ 8)]
  have hs : (y % 8 * (y % 8)) % 8 = 1 := by
    have hb := Nat.mod_lt y (by decide : 0 < 8)
    generalize y % 8 = r at hodd hb ⊢
    interval_cases r <;> first | contradiction | decide
  let u := Nat.chineseRemainder hc (y % 8) 1
  refine ⟨u, u.property.2, ?_⟩
  rw [Nat.mul_mod, u.property.1, Nat.mod_mod]
  exact hs

private def NormalizedCase (p : ℕ) : Prop :=
  ∀ z : Fin 7 → ℕ,
    (∀ i, z i < 8 * p ∧ 1 ≤ z i % p ∧ z i % p ≤ p / 2) →
    (Finset.univ.filter fun i => 2 ∣ z i).card ≤ 5 →
    (∃ i, 8 ∣ z i ∧ z i % p = 1) →
    (∃ j, z j % 8 = 1) →
    ∃ t, ∀ i, Good p t (z i)

private theorem coprime_two_of_mul_mod_eight (u y : ℕ)
    (h : (u * y) % 8 = 1) : Nat.Coprime 2 u := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro hu
  have hd := dvd_mul_of_dvd_left hu y
  have hr := (Nat.dvd_mod_iff (by decide : 2 ∣ 8)).mpr hd
  rw [h] at hr
  exact (by decide : ¬2 ∣ 1) hr

theorem normalized_implies (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime 8 p)
    (y : Fin 7 → ℕ) (hy : ∀ i, y i % p ≠ 0)
    (he : (Finset.univ.filter fun i => 2 ∣ y i).card ≤ 5)
    (ha : ∃ i, 8 ∣ y i) (hs : NormalizedCase p) : ∃ t, ∀ i, Good p t (y i) := by
  have hd2 : 2 ∣ 8 * p := dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _
  have hd8 : 8 ∣ 8 * p := dvd_mul_right 8 p
  have hdp : p ∣ 8 * p := dvd_mul_left p 8
  obtain ⟨i, hi⟩ := ha
  obtain ⟨u, hu8, hui⟩ := scale_even_anchor p (y i) hp hc (hy i)
  have hcu := coprime_two_of_mul_mod_eight u 1 (by simpa using hu8)
  have hpu : ¬p ∣ u := by
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd (y i))
    omega
  let w (k : Fin 7) := normalize p (u * y k)
  have hw (k : Fin 7) : w k < 8 * p ∧ 1 ≤ w k % p ∧ w k % p ≤ p / 2 := by
    apply normalize_bounds p _ hp.pos
    intro hz
    exact (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz)).elim hpu
      (fun h => hy k (Nat.mod_eq_zero_of_dvd h))
  have hwe (k : Fin 7) : 2 ∣ w k ↔ 2 ∣ y k := by
    dsimp only [w]
    rw [dvd_normalize p 2 _ hp.pos hd2, ← dvd_reduce p 2 (u * y k) hd2]
    exact dvd_scale p 2 u (y k) hd2 hcu
  have hw8 : 8 ∣ w i :=
    (dvd_normalize p 8 _ hp.pos hd8).mpr (dvd_mul_of_dvd_right hi u)
  have hwi : w i % p = 1 := by
    have hr : u * y i % (8 * p) % p = 1 :=
      (Nat.mod_mod_of_dvd _ hdp).trans hui
    have hp2 := hp.two_le
    dsimp only [w, normalize]
    rw [if_pos (hr.symm ▸ (show 1 ≤ p / 2 by omega)), hr]
  have hwcard : (Finset.univ.filter fun k => 2 ∣ w k).card ≤ 5 := by
    rw [Finset.filter_congr (fun k _ => hwe k)]
    exact he
  obtain ⟨j, hj⟩ : ∃ j, ¬2 ∣ w j := by
    by_contra! h
    rw [Finset.filter_true_of_mem (fun k _ => h k)] at hwcard
    simp at hwcard
  obtain ⟨v, hvp, hv8⟩ := scale_odd_anchor p (w j) hc hj
  let z (k : Fin 7) := v * w k % (8 * p)
  have hzp (k : Fin 7) : z k % p = w k % p := by
    dsimp [z]
    rw [Nat.mod_mod_of_dvd _ hdp]
    have hvk : (v * w k) % p = (1 * w k) % p := hvp.mul_right (w k)
    simpa only [one_mul] using hvk
  have hz (k : Fin 7) : z k < 8 * p ∧ 1 ≤ z k % p ∧ z k % p ≤ p / 2 := by
    rw [hzp]
    exact ⟨Nat.mod_lt _ (by have := hp.pos; omega : 0 < 8 * p), (hw k).2⟩
  have hzcard : (Finset.univ.filter fun k => 2 ∣ z k).card ≤ 5 := by
    rw [Finset.filter_congr (fun k _ =>
      dvd_scale p 2 v (w k) hd2 (coprime_two_of_mul_mod_eight v (w j) hv8))]
    exact hwcard
  have hzi : 8 ∣ z i ∧ z i % p = 1 :=
    ⟨(dvd_reduce p 8 _ hd8).mpr (dvd_mul_of_dvd_right hw8 v), (hzp i).trans hwi⟩
  have hzj : z j % 8 = 1 := (Nat.mod_mod_of_dvd _ hd8).trans hv8
  obtain ⟨t, ht⟩ := hs z hz hzcard ⟨i, hzi⟩ ⟨j, hzj⟩
  refine ⟨t * v * u, fun k => ?_⟩
  have hgood := (good_scale p t v (w k)).mp (ht k)
  have hgood' := (good_normalize p (t * v) (u * y k) hp.pos).mp hgood
  exact (good_scale p (t * v) u (y k)).mp ((good_reduce p (t * v) _).mpr hgood')

-- The residue tuple from the upstream problem is only needed to exclude zero residues.
theorem sorted_residues_of_normalized (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime 8 p)
    (hs : NormalizedCase p) (a : Fin 7 → ℕ) (hfirst : a 0 = 1) (hmono : Monotone a)
    (y : Fin 7 → ℕ) (hresidue : ∀ i, y i % p = a i)
    (he : (Finset.univ.filter fun i => 2 ∣ y i).card ≤ 5)
    (ha : ∃ i, 8 ∣ y i) : ∃ t, ∀ i, Good p t (y i) := by
  apply normalized_implies p hp hc y _ he ha hs
  intro i
  rw [hresidue i]
  have hi := hmono (Fin.zero_le i)
  omega

end LonelyRunnerSieve

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1_H2_R1
open LonelyRunnerSieve
def H1 : Prop := NormalizedCase 31 ∧ NormalizedCase 37 ∧ NormalizedCase 43
def H2 : Prop := NormalizedCase 47 ∧ NormalizedCase 53 ∧ NormalizedCase 59
def H3 : Prop := NormalizedCase 61 ∧ NormalizedCase 67 ∧ NormalizedCase 71
def H4 : Prop := NormalizedCase 73 ∧ NormalizedCase 79
theorem main : H1 → H2 → H3 → H4 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p hp a ha hmono _ y hresidue _ he hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h1.1
      a ha hmono y hresidue he hw
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h1.2.1
      a ha hmono y hresidue he hw
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h1.2.2
      a ha hmono y hresidue he hw
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h2.1
      a ha hmono y hresidue he hw
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h2.2.1
      a ha hmono y hresidue he hw
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h2.2.2
      a ha hmono y hresidue he hw
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h3.1
      a ha hmono y hresidue he hw
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h3.2.1
      a ha hmono y hresidue he hw
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h3.2.2
      a ha hmono y hresidue he hw
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h4.1
      a ha hmono y hresidue he hw
  · exact sorted_residues_of_normalized _ (by decide) (by decide) h4.2
      a ha hmono y hresidue he hw
end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1_H2_R1
