import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1
import Mathlib

-- Step CasasAlvero.casas_alvero_conjecture.R1.H1.R1.H1: hypothesis H1 of reduction CasasAlvero.casas_alvero_conjecture.R1.H1.R1
-- Credit: @ryanchard
-- Two nonzero locations v, w (multiplicities p, q, with m zeros): use the order n - 2, whose
-- coefficients are second elementary symmetric functions. Writing them through power sums,
-- nonvanishing reduces to p * (p + q) v^2 /= 0 and q * n * (n - 1) /= p * (p + q) (and the
-- symmetric one), which hold since n = m + p + q with m, p, q >= 1.

open Polynomial

lemma ca_e2 {K : Type} [Field K] (t : Multiset K) :
    2 * t.esymm 2 = t.sum ^ 2 - (t.map (fun r => r ^ 2)).sum := by
  induction t using Multiset.induction_on with
  | empty => simp [Multiset.esymm]; right; rfl
  | cons a t ih =>
    have h : (a ::ₘ t).esymm 2 = t.esymm 2 + a * t.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.prod_cons, Multiset.map_map]
      rw [Multiset.sum_map_mul_left, Multiset.map_id']
    rw [h, mul_add, ih]
    simp only [Multiset.sum_cons, Multiset.map_cons]
    ring

lemma ca_sumf {K : Type} [Field K] [DecidableEq K] (s : Multiset K) (v w : K) (hv : v ≠ 0)
    (hw : w ≠ 0) (hvw : v ≠ w) (hall : ∀ r ∈ s, r = 0 ∨ r = v ∨ r = w) (f : K → K) :
    (s.map f).sum = (s.count 0 : K) * f 0 + (s.count v : K) * f v + (s.count w : K) * f w := by
  rw [Finset.sum_multiset_map_count]
  have hsub : s.toFinset ⊆ {0, v, w} := by
    intro x hx
    have := hall x (Multiset.mem_toFinset.mp hx)
    simpa using this
  rw [Finset.sum_subset hsub (by
    intro x _ hx
    rw [Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h))]
    simp)]
  rw [Finset.sum_insert (by simp [hv.symm, hw.symm]), Finset.sum_insert (by simp [hvw]),
    Finset.sum_singleton]
  simp only [nsmul_eq_mul]
  ring

theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1.H1 := by
  intro K _ _ s hsum h0 hab hvw'
  classical
  obtain ⟨v, w, hv, hw, hvw, hall⟩ := hvw'
  obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := hab
  have hvs : v ∈ s ∧ w ∈ s := by
    rcases hall a ha with h | h | h
    · exact absurd h ha0
    · rcases hall b hb with h' | h' | h'
      · exact absurd h' hb0
      · exact absurd (h.trans h'.symm) hab
      · exact ⟨h ▸ ha, h' ▸ hb⟩
    · rcases hall b hb with h' | h' | h'
      · exact absurd h' hb0
      · exact ⟨h' ▸ hb, h ▸ ha⟩
      · exact absurd (h.trans h'.symm) hab
  have hm : 0 < s.count 0 := Multiset.count_pos.mpr h0
  have hp : 0 < s.count v := Multiset.count_pos.mpr hvs.1
  have hq : 0 < s.count w := Multiset.count_pos.mpr hvs.2
  have hS := ca_sumf s v w hv hw hvw hall
  set m := s.count 0
  set p := s.count v
  set q := s.count w
  have hA : (p : K) * v + q * w = 0 := by
    have h := hS (fun r => r)
    rw [Multiset.map_id', hsum] at h
    linear_combination -h
  have hcard : s.card = m + p + q := by
    have h := hS (fun _ => (1 : K))
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h
    exact_mod_cast (show ((s.card : ℕ) : K) = ((m + p + q : ℕ) : K) by push_cast; linear_combination h)
  have h2 : s.card - (s.card - 2) = 2 := by omega
  refine ⟨s.card - 2, by omega, ?_, ?_⟩
  · rw [Multiset.prod_X_sub_C_coeff s (by omega), h2]
    intro h
    have he := ca_e2 s
    rw [hsum, hS (fun r => r ^ 2)] at he
    have hB : (p : K) * v ^ 2 + q * w ^ 2 = 0 := by linear_combination he - 2 * h
    have key : ((p : K) * (p + q)) * v ^ 2 = 0 := by
      linear_combination (q : K) * hB - ((p : K) * v + q * w - 2 * p * v) * hA
    have hne : ((p : K) * (p + q)) ≠ 0 := by
      have : ((p * (p + q) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      push_cast at this
      exact this
    exact mul_ne_zero hne (pow_ne_zero 2 hv) key
  · intro z hz hz0
    have hmap : s.map (fun r => X + C (z - r)) =
        (s.map (fun r => r - z)).map (fun t => X - C t) := by
      rw [Multiset.map_map]
      congr 1
      funext r
      simp only [Function.comp_apply, map_sub]
      ring
    rw [hmap, Multiset.prod_X_sub_C_coeff _ (by rw [Multiset.card_map]; omega),
      Multiset.card_map, h2]
    intro h
    have he := ca_e2 (s.map (fun r => r - z))
    rw [Multiset.map_map, hS (fun r => r - z), hS ((fun r => r ^ 2) ∘ fun r => r - z)] at he
    simp only [Function.comp_apply] at he
    rcases hall z hz with hz' | hz' | hz'
    · exact hz0 hz'
    · subst hz'
      have key : ((q : K) * (m + p + q) * (m + p + q - 1) - p * (p + q)) * z ^ 2 = 0 := by
        linear_combination (-(q : K)) * (he - 2 * h) +
          (((p : K) * z + q * w) - 2 * p * z - q * (((p : K) * z + q * w) - 2 * (m + p + q) * z
            + 2 * z)) * hA
      have hne : ((q : K) * (m + p + q) * (m + p + q - 1) - p * (p + q)) ≠ 0 := by
        have hz : (0 : ℤ) < (q : ℤ) * (m + p + q) * (m + p + q - 1) - p * (p + q) := by
          have : (1 : ℤ) ≤ m := by exact_mod_cast hm
          have : (1 : ℤ) ≤ p := by exact_mod_cast hp
          have : (1 : ℤ) ≤ q := by exact_mod_cast hq
          have hX : ((p : ℤ) + 1) * (p + q) ≤ ((m : ℤ) + p + q) * (m + p + q - 1) := by nlinarith
          have hX' : ((q : ℤ) + 1) * (p + q) ≤ ((m : ℤ) + p + q) * (m + p + q - 1) := by nlinarith
          have hX0 : (0 : ℤ) ≤ ((m : ℤ) + p + q) * (m + p + q - 1) := by nlinarith
          nlinarith
        have := (Int.cast_ne_zero (α := K)).mpr hz.ne'
        push_cast at this
        exact this
      exact mul_ne_zero hne (pow_ne_zero 2 hv) key
    · subst hz'
      have key : ((p : K) * (m + p + q) * (m + p + q - 1) - q * (p + q)) * z ^ 2 = 0 := by
        linear_combination (-(p : K)) * (he - 2 * h) +
          (((p : K) * v + q * z) - 2 * q * z - p * (((p : K) * v + q * z) - 2 * (m + p + q) * z
            + 2 * z)) * hA
      have hne : ((p : K) * (m + p + q) * (m + p + q - 1) - q * (p + q)) ≠ 0 := by
        have hz : (0 : ℤ) < (p : ℤ) * (m + p + q) * (m + p + q - 1) - q * (p + q) := by
          have : (1 : ℤ) ≤ m := by exact_mod_cast hm
          have : (1 : ℤ) ≤ p := by exact_mod_cast hp
          have : (1 : ℤ) ≤ q := by exact_mod_cast hq
          have hX : ((p : ℤ) + 1) * (p + q) ≤ ((m : ℤ) + p + q) * (m + p + q - 1) := by nlinarith
          have hX' : ((q : ℤ) + 1) * (p + q) ≤ ((m : ℤ) + p + q) * (m + p + q - 1) := by nlinarith
          have hX0 : (0 : ℤ) ≤ ((m : ℤ) + p + q) * (m + p + q - 1) := by nlinarith
          nlinarith
        have := (Int.cast_ne_zero (α := K)).mpr hz.ne'
        push_cast at this
        exact this
      exact mul_ne_zero hne (pow_ne_zero 2 hw) key
