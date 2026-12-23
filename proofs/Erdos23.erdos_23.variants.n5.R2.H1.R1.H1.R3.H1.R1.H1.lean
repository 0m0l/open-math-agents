import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3_H1_R1

/-! # Proof of Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R3.H1.R1.H1

Five cyclic pentagon cuts improved by optionally moving one root vertex,
combined with the triangle-free edge deficit and the parent large-independent-set
and degree bounds, resolve the case of at most four independent exceptions.
-/

-- Step Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R3.H1.R1.H1: hypothesis H1 of reduction Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R3.H1.R1
-- Credit: @ordinarybob

namespace OMA.Proof_Erdos23_R3_H1_R1_H1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3
  (even_cost cut_of_large_independent degree_at_least_thirteen pentagon_profiles)

private def checkTuple (a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 : Nat) : Bool :=
  if a0 + a2 > 12 || a1 + a3 > 12 || a2 + a4 > 12 || a3 + a0 > 12 || a4 + a1 > 12 then true
  else if a4 + a1 + c0 > 12 || a0 + a2 + c1 > 12 || a1 + a3 + c2 > 12 ||
          a2 + a4 + c3 > 12 || a3 + a0 + c4 > 12 then true
  else
    let e0 := a0 * a1
    let e1 := a1 * a2
    let e2 := a2 * a3
    let e3 := a3 * a4
    let e4 := a4 * a0
    let t0 := 26 + max (a1 - (a4 + c0)) (a0 - (a2 + c1))
    let t1 := 26 + max (a2 - (a0 + c1)) (a1 - (a3 + c2))
    let t2 := 26 + max (a3 - (a1 + c2)) (a2 - (a4 + c3))
    let t3 := 26 + max (a4 - (a2 + c3)) (a3 - (a0 + c4))
    let t4 := 26 + max (a0 - (a3 + c4)) (a4 - (a1 + c0))
    let u20 := c0 * (a2 - 1); let u30 := c0 * (a3 - 1)
    let u21 := c1 * (a3 - 1); let u31 := c1 * (a4 - 1)
    let u22 := c2 * (a4 - 1); let u32 := c2 * (a0 - 1)
    let u23 := c3 * (a0 - 1); let u33 := c3 * (a1 - 1)
    let u24 := c4 * (a1 - 1); let u34 := c4 * (a2 - 1)
    let h0 := e0 + u20 + u24 + u32 + u31
    let h1 := e1 + u21 + u20 + u33 + u32
    let h2 := e2 + u22 + u21 + u34 + u33
    let h3 := e3 + u23 + u22 + u30 + u34
    let h4 := e4 + u24 + u23 + u31 + u30
    if h0 < t0 || h1 < t1 || h2 < t2 || h3 < t3 || h4 < t4 then true
    else
      let killJ (cj A2 A3 uj2 uj3 h_j h_j1 h_j2 h_j3 h_j4 t_j t_j1 t_j2 t_j3 t_j4 : Nat) : Bool :=
        if cj == 0 then false
        else
          let b2 := max (t_j - (h_j - uj2)) (t_j1 - (h_j1 - uj2))
          let b3 := max (t_j3 - (h_j3 - uj3)) (t_j4 - (h_j4 - uj3))
          let dhi := h_j2 - t_j2
          decide (b2 + b3 > 11 * cj) || decide (A3 * b2 + A2 * b3 > cj * (A2 * A3 + dhi))
      killJ c0 (a2 - 1) (a3 - 1) u20 u30 h0 h1 h2 h3 h4 t0 t1 t2 t3 t4 ||
      killJ c1 (a3 - 1) (a4 - 1) u21 u31 h1 h2 h3 h4 h0 t1 t2 t3 t4 t0 ||
      killJ c2 (a4 - 1) (a0 - 1) u22 u32 h2 h3 h4 h0 h1 t2 t3 t4 t0 t1 ||
      killJ c3 (a0 - 1) (a1 - 1) u23 u33 h3 h4 h0 h1 h2 t3 t4 t0 t1 t2 ||
      killJ c4 (a1 - 1) (a2 - 1) u24 u34 h4 h0 h1 h2 h3 t4 t0 t1 t2 t3

private def allNat (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | m + 1 => p m && allNat m p

private lemma allNat_spec {n : Nat} {p : Nat → Bool} (h : allNat n p = true) :
    ∀ x < n, p x = true := by
  induction n with
  | zero => intro x hx; omega
  | succ m ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro x hx
    by_cases hxm : x = m
    · subst hxm; exact h.1
    · exact ih h.2 x (by omega)

private def checkForC (a0 a1 a2 a3 a4 k : Nat) : Bool :=
  allNat (k + 1) fun c0 =>
    if a4 + a1 + c0 > 12 then true
    else allNat (k + 1 - c0) fun c1 =>
      if a0 + a2 + c1 > 12 then true
      else allNat (k + 1 - c0 - c1) fun c2 =>
        if a1 + a3 + c2 > 12 then true
        else allNat (k + 1 - c0 - c1 - c2) fun c3 =>
          let c4 := k - c0 - c1 - c2 - c3
          checkTuple a0 a1 a2 a3 a4 c0 c1 c2 c3 c4

private def checkK (k a0 : Nat) : Bool :=
  let S := 25 - k
  allNat (12 - a0) fun d1 =>
    let a1 := a0 + d1
    allNat (13 - 2 * a0) fun d2 =>
      let a2 := a0 + d2
      if a0 + a2 > 12 then true
      else allNat (12 - a0) fun d3 =>
        let a3 := a0 + d3
        if a1 + a3 > 12 || a0 + a1 + a2 + a3 + a0 > S then true
        else
          let a4 := S - a0 - a1 - a2 - a3
          if a2 + a4 > 12 || a4 + a1 > 12 || a3 + a0 > 12 then true
          else checkForC a0 a1 a2 a3 a4 k

private lemma checkK_0 : checkK 0 1 = true ∧ checkK 0 2 = true ∧ checkK 0 3 = true ∧
    checkK 0 4 = true ∧ checkK 0 5 = true := by decide +kernel

private lemma checkK_1 : checkK 1 1 = true ∧ checkK 1 2 = true ∧ checkK 1 3 = true ∧
    checkK 1 4 = true := by decide +kernel

private lemma checkK_2 : checkK 2 1 = true ∧ checkK 2 2 = true ∧ checkK 2 3 = true ∧
    checkK 2 4 = true := by decide +kernel

private lemma checkK_3 : checkK 3 1 = true ∧ checkK 3 2 = true ∧ checkK 3 3 = true ∧
    checkK 3 4 = true := by decide +kernel

private lemma checkK_4_12 : checkK 4 1 = true ∧ checkK 4 2 = true := by decide +kernel

private lemma checkK_4_34 : checkK 4 3 = true ∧ checkK 4 4 = true := by decide +kernel

private lemma checkTuple_all
    (a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 : Nat)
    (ha0 : 1 ≤ a0) (hmin1 : a0 ≤ a1) (hmin2 : a0 ≤ a2) (hmin3 : a0 ≤ a3) (hmin4 : a0 ≤ a4)
    (hk : c0 + c1 + c2 + c3 + c4 ≤ 4)
    (hsum : a0 + a1 + a2 + a3 + a4 + (c0 + c1 + c2 + c3 + c4) = 25)
    (hi0 : a0 + a2 ≤ 12) (hi1 : a1 + a3 ≤ 12) (hi2 : a2 + a4 ≤ 12)
    (hi3 : a3 + a0 ≤ 12) (hi4 : a4 + a1 ≤ 12)
    (hc0 : a4 + a1 + c0 ≤ 12) (hc1 : a0 + a2 + c1 ≤ 12) (hc2 : a1 + a3 + c2 ≤ 12)
    (hc3 : a2 + a4 + c3 ≤ 12) (hc4 : a3 + a0 + c4 ≤ 12) :
    checkTuple a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 = true := by
  set k := c0 + c1 + c2 + c3 + c4
  have hck : checkK k a0 = true := by
    have ha0_hi : a0 ≤ 5 := by omega
    have h0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases h0 with hk0 | hk1 | hk2 | hk3 | hk4
    · rw [hk0]
      have : a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact checkK_0.1
      · exact checkK_0.2.1
      · exact checkK_0.2.2.1
      · exact checkK_0.2.2.2.1
      · exact checkK_0.2.2.2.2
    · rw [hk1]
      have : a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact checkK_1.1
      · exact checkK_1.2.1
      · exact checkK_1.2.2.1
      · exact checkK_1.2.2.2
    · rw [hk2]
      have : a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact checkK_2.1
      · exact checkK_2.2.1
      · exact checkK_2.2.2.1
      · exact checkK_2.2.2.2
    · rw [hk3]
      have : a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact checkK_3.1
      · exact checkK_3.2.1
      · exact checkK_3.2.2.1
      · exact checkK_3.2.2.2
    · rw [hk4]
      have : a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact checkK_4_12.1
      · exact checkK_4_12.2
      · exact checkK_4_34.1
      · exact checkK_4_34.2
  have h1 := allNat_spec hck (a1 - a0) (by omega)
  have ha1_eq : a0 + (a1 - a0) = a1 := by omega
  rw [ha1_eq] at h1
  have h2 := allNat_spec h1 (a2 - a0) (by omega)
  have ha2_eq : a0 + (a2 - a0) = a2 := by omega
  rw [ha2_eq] at h2
  have h2' : ¬ (a0 + a2 > 12) := by omega
  rw [if_neg h2'] at h2
  have h3 := allNat_spec h2 (a3 - a0) (by omega)
  have ha3_eq : a0 + (a3 - a0) = a3 := by omega
  rw [ha3_eq] at h3
  have h3' : (decide (a1 + a3 > 12) || decide (a0 + a1 + a2 + a3 + a0 > 25 - k)) = false := by
    have : ¬ (a1 + a3 > 12) := by omega
    have : ¬ (a0 + a1 + a2 + a3 + a0 > 25 - k) := by omega
    simp [*]
  dsimp only at h3
  rw [if_neg (by simp [h3'])] at h3
  have ha4_eq : 25 - k - a0 - a1 - a2 - a3 = a4 := by omega
  rw [ha4_eq] at h3
  have h4' : (decide (a2 + a4 > 12) || decide (a4 + a1 > 12) || decide (a3 + a0 > 12)) = false := by
    have : ¬ (a2 + a4 > 12) := by omega
    have : ¬ (a4 + a1 > 12) := by omega
    have : ¬ (a3 + a0 > 12) := by omega
    simp [*]
  rw [if_neg (by simp [h4'])] at h3
  have hc_0 := allNat_spec h3 c0 (by omega)
  rw [if_neg (by omega)] at hc_0
  have hc_1 := allNat_spec hc_0 c1 (by omega)
  rw [if_neg (by omega)] at hc_1
  have hc_2 := allNat_spec hc_1 c2 (by omega)
  rw [if_neg (by omega)] at hc_2
  have hc_3 := allNat_spec hc_2 c3 (by omega)
  have hc4_eq : k - c0 - c1 - c2 - c3 = c4 := by omega
  simpa [hc4_eq] using hc_3

private lemma killJ_sound
    {cj A2 A3 B2j B3j Dj uj2 uj3 h_j h_j1 h_j2 h_j3 h_j4 t_j t_j1 t_j2 t_j3 t_j4 : Nat}
    (hb2_sum : B2j + B3j ≤ 11 * cj)
    (hrect : A3 * B2j + A2 * B3j ≤ cj * (A2 * A3 + Dj))
    (hs0 : t_j ≤ (h_j - uj2) + B2j)
    (hs1 : t_j1 ≤ (h_j1 - uj2) + B2j)
    (hs2 : t_j2 + Dj ≤ h_j2)
    (hs3 : t_j3 ≤ (h_j3 - uj3) + B3j)
    (hs4 : t_j4 ≤ (h_j4 - uj3) + B3j)
    (hkill : (if cj == 0 then false
      else
        let b2 := max (t_j - (h_j - uj2)) (t_j1 - (h_j1 - uj2))
        let b3 := max (t_j3 - (h_j3 - uj3)) (t_j4 - (h_j4 - uj3))
        let dhi := h_j2 - t_j2
        decide (b2 + b3 > 11 * cj) || decide (A3 * b2 + A2 * b3 > cj * (A2 * A3 + dhi))) = true) :
    False := by
  by_cases hcj : cj = 0
  · simp [hcj] at hkill
  · have hcj' : (cj == 0) = false := beq_false_of_ne hcj
    simp only [hcj', Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hkill
    have hb2_le : max (t_j - (h_j - uj2)) (t_j1 - (h_j1 - uj2)) ≤ B2j := by omega
    have hb3_le : max (t_j3 - (h_j3 - uj3)) (t_j4 - (h_j4 - uj3)) ≤ B3j := by omega
    have hd_le : Dj ≤ h_j2 - t_j2 := by omega
    rcases hkill with h1 | h2
    · omega
    · have hm1 : A3 * max (t_j - (h_j - uj2)) (t_j1 - (h_j1 - uj2)) ≤ A3 * B2j :=
        Nat.mul_le_mul_left A3 hb2_le
      have hm2 : A2 * max (t_j3 - (h_j3 - uj3)) (t_j4 - (h_j4 - uj3)) ≤ A2 * B3j :=
        Nat.mul_le_mul_left A2 hb3_le
      have hm3 : cj * (A2 * A3 + Dj) ≤ cj * (A2 * A3 + (h_j2 - t_j2)) :=
        Nat.mul_le_mul_left cj (Nat.add_le_add_left hd_le _)
      omega

private lemma finite_infeasible
    (a c B2 B3 D : Fin 5 → Nat)
    (ha_pos : ∀ i, 1 ≤ a i)
    (ha_min : ∀ i, a 0 ≤ a i)
    (hk : c 0 + c 1 + c 2 + c 3 + c 4 ≤ 4)
    (hsum : a 0 + a 1 + a 2 + a 3 + a 4 + (c 0 + c 1 + c 2 + c 3 + c 4) = 25)
    (hind : ∀ i, a i + a (i + 2) ≤ 12)
    (hdeg : ∀ j, a (j - 1) + a (j + 1) + c j ≤ 12)
    (hB2 : ∀ j, B2 j ≤ c j * (a (j + 2) - 1))
    (hB3 : ∀ j, B3 j ≤ c j * (a (j + 3) - 1))
    (hBsum : ∀ j, B2 j + B3 j ≤ 11 * c j)
    (hrect : ∀ j, (a (j + 3) - 1) * B2 j + (a (j + 2) - 1) * B3 j ≤
      c j * ((a (j + 2) - 1) * (a (j + 3) - 1) + D j))
    (hslot : ∀ i, 26 + max (a (i + 1) - (a (i - 1) + c i)) (a i - (a (i + 2) + c (i + 1))) +
      D (i - 2) ≤ a i * a (i + 1) + B2 i + B2 (i - 1) + B3 (i + 2) + B3 (i + 1)) :
    False := by
  have hi0 : a 0 + a 2 ≤ 12 := hind 0
  have hi1 : a 1 + a 3 ≤ 12 := hind 1
  have hi2 : a 2 + a 4 ≤ 12 := hind 2
  have hi3 : a 3 + a 0 ≤ 12 := hind 3
  have hi4 : a 4 + a 1 ≤ 12 := hind 4
  have d0 : a 4 + a 1 + c 0 ≤ 12 := hdeg 0
  have d1 : a 0 + a 2 + c 1 ≤ 12 := hdeg 1
  have d2 : a 1 + a 3 + c 2 ≤ 12 := hdeg 2
  have d3 : a 2 + a 4 + c 3 ≤ 12 := hdeg 3
  have d4 : a 3 + a 0 + c 4 ≤ 12 := hdeg 4
  have hct := checkTuple_all (a 0) (a 1) (a 2) (a 3) (a 4) (c 0) (c 1) (c 2) (c 3) (c 4)
    (ha_pos 0) (ha_min 1) (ha_min 2) (ha_min 3) (ha_min 4) hk hsum
    hi0 hi1 hi2 hi3 hi4 d0 d1 d2 d3 d4
  dsimp only [checkTuple] at hct
  have hif1 : (decide (a 0 + a 2 > 12) || decide (a 1 + a 3 > 12) || decide (a 2 + a 4 > 12) ||
      decide (a 3 + a 0 > 12) || decide (a 4 + a 1 > 12)) = false := by
    simp [show ¬ (a 0 + a 2 > 12) by omega, show ¬ (a 1 + a 3 > 12) by omega,
      show ¬ (a 2 + a 4 > 12) by omega, show ¬ (a 3 + a 0 > 12) by omega,
      show ¬ (a 4 + a 1 > 12) by omega]
  have hif2 : (decide (a 4 + a 1 + c 0 > 12) || decide (a 0 + a 2 + c 1 > 12) ||
      decide (a 1 + a 3 + c 2 > 12) || decide (a 2 + a 4 + c 3 > 12) ||
      decide (a 3 + a 0 + c 4 > 12)) = false := by
    simp [show ¬ (a 4 + a 1 + c 0 > 12) by omega, show ¬ (a 0 + a 2 + c 1 > 12) by omega,
      show ¬ (a 1 + a 3 + c 2 > 12) by omega, show ¬ (a 2 + a 4 + c 3 > 12) by omega,
      show ¬ (a 3 + a 0 + c 4 > 12) by omega]
  simp only [hif1, hif2, Bool.false_eq_true, ↓reduceIte] at hct
  have s0 : 26 + max (a 1 - (a 4 + c 0)) (a 0 - (a 2 + c 1)) + D 3 ≤
      a 0 * a 1 + B2 0 + B2 4 + B3 2 + B3 1 := hslot 0
  have s1 : 26 + max (a 2 - (a 0 + c 1)) (a 1 - (a 3 + c 2)) + D 4 ≤
      a 1 * a 2 + B2 1 + B2 0 + B3 3 + B3 2 := hslot 1
  have s2 : 26 + max (a 3 - (a 1 + c 2)) (a 2 - (a 4 + c 3)) + D 0 ≤
      a 2 * a 3 + B2 2 + B2 1 + B3 4 + B3 3 := hslot 2
  have s3 : 26 + max (a 4 - (a 2 + c 3)) (a 3 - (a 0 + c 4)) + D 1 ≤
      a 3 * a 4 + B2 3 + B2 2 + B3 0 + B3 4 := hslot 3
  have s4 : 26 + max (a 0 - (a 3 + c 4)) (a 4 - (a 1 + c 0)) + D 2 ≤
      a 4 * a 0 + B2 4 + B2 3 + B3 1 + B3 0 := hslot 4
  have b20 : B2 0 ≤ c 0 * (a 2 - 1) := hB2 0
  have b21 : B2 1 ≤ c 1 * (a 3 - 1) := hB2 1
  have b22 : B2 2 ≤ c 2 * (a 4 - 1) := hB2 2
  have b23 : B2 3 ≤ c 3 * (a 0 - 1) := hB2 3
  have b24 : B2 4 ≤ c 4 * (a 1 - 1) := hB2 4
  have b30 : B3 0 ≤ c 0 * (a 3 - 1) := hB3 0
  have b31 : B3 1 ≤ c 1 * (a 4 - 1) := hB3 1
  have b32 : B3 2 ≤ c 2 * (a 0 - 1) := hB3 2
  have b33 : B3 3 ≤ c 3 * (a 1 - 1) := hB3 3
  have b34 : B3 4 ≤ c 4 * (a 2 - 1) := hB3 4
  have hn0 : ¬ (a 0 * a 1 + c 0 * (a 2 - 1) + c 4 * (a 1 - 1) + c 2 * (a 0 - 1) + c 1 * (a 4 - 1) <
      26 + max (a 1 - (a 4 + c 0)) (a 0 - (a 2 + c 1))) := by omega
  have hn1 : ¬ (a 1 * a 2 + c 1 * (a 3 - 1) + c 0 * (a 2 - 1) + c 3 * (a 1 - 1) + c 2 * (a 0 - 1) <
      26 + max (a 2 - (a 0 + c 1)) (a 1 - (a 3 + c 2))) := by omega
  have hn2 : ¬ (a 2 * a 3 + c 2 * (a 4 - 1) + c 1 * (a 3 - 1) + c 4 * (a 2 - 1) + c 3 * (a 1 - 1) <
      26 + max (a 3 - (a 1 + c 2)) (a 2 - (a 4 + c 3))) := by omega
  have hn3 : ¬ (a 3 * a 4 + c 3 * (a 0 - 1) + c 2 * (a 4 - 1) + c 0 * (a 3 - 1) + c 4 * (a 2 - 1) <
      26 + max (a 4 - (a 2 + c 3)) (a 3 - (a 0 + c 4))) := by omega
  have hn4 : ¬ (a 4 * a 0 + c 4 * (a 1 - 1) + c 3 * (a 0 - 1) + c 1 * (a 4 - 1) + c 0 * (a 3 - 1) <
      26 + max (a 0 - (a 3 + c 4)) (a 4 - (a 1 + c 0))) := by omega
  have hif3 : (decide (a 0 * a 1 + c 0 * (a 2 - 1) + c 4 * (a 1 - 1) + c 2 * (a 0 - 1) + c 1 * (a 4 - 1) <
        26 + max (a 1 - (a 4 + c 0)) (a 0 - (a 2 + c 1))) ||
      decide (a 1 * a 2 + c 1 * (a 3 - 1) + c 0 * (a 2 - 1) + c 3 * (a 1 - 1) + c 2 * (a 0 - 1) <
        26 + max (a 2 - (a 0 + c 1)) (a 1 - (a 3 + c 2))) ||
      decide (a 2 * a 3 + c 2 * (a 4 - 1) + c 1 * (a 3 - 1) + c 4 * (a 2 - 1) + c 3 * (a 1 - 1) <
        26 + max (a 3 - (a 1 + c 2)) (a 2 - (a 4 + c 3))) ||
      decide (a 3 * a 4 + c 3 * (a 0 - 1) + c 2 * (a 4 - 1) + c 0 * (a 3 - 1) + c 4 * (a 2 - 1) <
        26 + max (a 4 - (a 2 + c 3)) (a 3 - (a 0 + c 4))) ||
      decide (a 4 * a 0 + c 4 * (a 1 - 1) + c 3 * (a 0 - 1) + c 1 * (a 4 - 1) + c 0 * (a 3 - 1) <
        26 + max (a 0 - (a 3 + c 4)) (a 4 - (a 1 + c 0)))) = false := by
    simp [hn0, hn1, hn2, hn3, hn4]
  simp only [hif3, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hct
  rcases hct with (((k0 | k1) | k2) | k3) | k4
  · exact killJ_sound (hBsum 0) (hrect 0)
      (by omega) (by omega) (by omega) (by omega) (by omega) k0
  · exact killJ_sound (hBsum 1) (hrect 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) k1
  · exact killJ_sound (hBsum 2) (hrect 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) k2
  · exact killJ_sound (hBsum 3) (hrect 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) k3
  · exact killJ_sound (hBsum 4) (hrect 4)
      (by omega) (by omega) (by omega) (by omega) (by omega) k4

private lemma flip_cost_identity (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) (u : Fin 25) :
    let f' := Function.update f u (!f u)
    (∑ x, ∑ y, if G.Adj x y ∧ f' x = f' y then (1 : ℕ) else 0) +
      2 * (∑ y, if G.Adj u y ∧ f u = f y then (1 : ℕ) else 0) =
    (∑ x, ∑ y, if G.Adj x y ∧ f x = f y then (1 : ℕ) else 0) +
      2 * (∑ y, if G.Adj u y ∧ f u ≠ f y then (1 : ℕ) else 0) := by
  intro f'
  have hpoint (x y : Fin 25) :
      (if G.Adj x y ∧ f' x = f' y then (1 : ℕ) else 0) +
      (if x = u ∧ G.Adj u y ∧ f u = f y then (1 : ℕ) else 0) +
      (if y = u ∧ G.Adj u x ∧ f u = f x then (1 : ℕ) else 0) =
      (if G.Adj x y ∧ f x = f y then (1 : ℕ) else 0) +
      (if x = u ∧ G.Adj u y ∧ f u ≠ f y then (1 : ℕ) else 0) +
      (if y = u ∧ G.Adj u x ∧ f u ≠ f x then (1 : ℕ) else 0) := by
    by_cases hxu : x = u
    · subst hxu
      by_cases hyu : y = x
      · subst hyu; simp
      · by_cases hadj : G.Adj x y
        · have hf1 : f' x = !f x := by simp [f']
          have hf2 : f' y = f y := by simp [f', hyu]
          cases hfx : f x <;> cases hfy : f y <;> simp [hadj, hyu, hf1, hf2, hfx, hfy]
        · simp [hadj, hyu]
    · by_cases hyu : y = u
      · subst hyu
        by_cases hadj : G.Adj x y
        · have hf1 : f' x = f x := by simp [f', hxu]
          have hf2 : f' y = !f y := by simp [f']
          have hsym : G.Adj y x := hadj.symm
          cases hfx : f x <;> cases hfy : f y <;> simp [hadj, hsym, hxu, hf1, hf2, hfx, hfy]
        · have hsym : ¬ G.Adj y x := fun h => hadj h.symm
          simp [hadj, hsym, hxu]
      · have hf1 : f' x = f x := by simp [f', hxu]
        have hf2 : f' y = f y := by simp [f', hyu]
        simp [hxu, hyu, hf1, hf2]
  have hsum := sum_congr (s₁ := (univ : Finset (Fin 25))) rfl
    (fun x _ => sum_congr (s₁ := (univ : Finset (Fin 25))) rfl (fun y _ => hpoint x y))
  simp only [sum_add_distrib] at hsum
  have hrow (P : Fin 25 → Prop) [DecidablePred P] :
      (∑ x : Fin 25, ∑ y : Fin 25, if x = u ∧ P y then (1 : ℕ) else 0) =
      ∑ y : Fin 25, if P y then (1 : ℕ) else 0 := by
    have hstep (x : Fin 25) :
        (∑ y : Fin 25, if x = u ∧ P y then (1 : ℕ) else 0) =
        if x = u then ∑ y : Fin 25, if P y then (1 : ℕ) else 0 else 0 := by
      by_cases hx : x = u <;> simp [hx]
    simp_rw [hstep]
    simp
  have hcol (P : Fin 25 → Prop) [DecidablePred P] :
      (∑ x : Fin 25, ∑ y : Fin 25, if y = u ∧ P x then (1 : ℕ) else 0) =
      ∑ x : Fin 25, if P x then (1 : ℕ) else 0 := by
    rw [sum_comm]
    exact hrow P
  have hr1 : (∑ x : Fin 25, ∑ y : Fin 25, if x = u ∧ G.Adj u y ∧ f u = f y then (1 : ℕ) else 0) =
      ∑ y : Fin 25, if G.Adj u y ∧ f u = f y then (1 : ℕ) else 0 :=
    hrow (fun y => G.Adj u y ∧ f u = f y)
  have hc1 : (∑ x : Fin 25, ∑ y : Fin 25, if y = u ∧ G.Adj u x ∧ f u = f x then (1 : ℕ) else 0) =
      ∑ x : Fin 25, if G.Adj u x ∧ f u = f x then (1 : ℕ) else 0 :=
    hcol (fun x => G.Adj u x ∧ f u = f x)
  have hr2 : (∑ x : Fin 25, ∑ y : Fin 25, if x = u ∧ G.Adj u y ∧ f u ≠ f y then (1 : ℕ) else 0) =
      ∑ y : Fin 25, if G.Adj u y ∧ f u ≠ f y then (1 : ℕ) else 0 :=
    hrow (fun y => G.Adj u y ∧ f u ≠ f y)
  have hc2 : (∑ x : Fin 25, ∑ y : Fin 25, if y = u ∧ G.Adj u x ∧ f u ≠ f x then (1 : ℕ) else 0) =
      ∑ x : Fin 25, if G.Adj u x ∧ f u ≠ f x then (1 : ℕ) else 0 :=
    hcol (fun x => G.Adj u x ∧ f u ≠ f x)
  rw [hr1, hc1, hr2, hc2] at hsum
  omega

private lemma sum_ite_mem_mem (S : Finset (Fin 25)) (T : Fin 25 → Finset (Fin 25)) :
    (∑ x : Fin 25, ∑ y : Fin 25, if x ∈ S ∧ y ∈ T x then (1 : ℕ) else 0) =
    ∑ x ∈ S, (T x).card := by
  have h1 (x : Fin 25) :
      (∑ y : Fin 25, if x ∈ S ∧ y ∈ T x then (1 : ℕ) else 0) =
      if x ∈ S then (T x).card else 0 := by
    by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]

private def cColor (i b : Fin 5) : Bool :=
  decide (b = i + 2 ∨ b = i + 4)

private def xColor (i j : Fin 5) : Bool :=
  decide (j = i ∨ j = i - 2 ∨ j = i + 1)

private lemma cColor_same (i b1 b2 : Fin 5) (h : b2 = b1 + 1 ∨ b1 = b2 + 1) :
    cColor i b1 = cColor i b2 ↔ (b1 = i ∧ b2 = i + 1) ∨ (b1 = i + 1 ∧ b2 = i) := by
  revert i b1 b2 h
  decide +kernel

private lemma xColor_same (i j b : Fin 5) (hb : b = j ∨ b = j + 2 ∨ b = j + 3) :
    xColor i j = cColor i b ↔
      ((j = i ∨ j = i - 1) ∧ b = j + 2) ∨ ((j = i + 1 ∨ j = i + 2) ∧ b = j + 3) := by
  revert i j b hb
  decide +kernel

private lemma rect_nat {A2 A3 b2 b3 : ℕ} (h2 : b2 ≤ A2) (h3 : b3 ≤ A3) :
    A3 * b2 + A2 * b3 ≤ A2 * A3 + b2 * b3 := by
  have h : (A2 - b2) * (A3 - b3) ≥ 0 := Nat.zero_le _
  zify [h2, h3]
  nlinarith

end OMA.Proof_Erdos23_R3_H1_R1_H1

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3_H1_R1.H1 := by
  classical
  open Finset SimpleGraph in
  open OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3 in
  open OMA.Proof_Erdos23_R3_H1_R1_H1 in
  intro G tri v cyc dom X hXcard hXind
  by_contra! bad
  have hcost_ge (f : Fin 25 → Bool) :
      52 ≤ ∑ x, ∑ y, if G.Adj x y ∧ f x = f y then (1 : ℕ) else 0 := by
    have h1 := bad f
    have h2 := even_cost G f
    omega
  have hind_le (S : Finset (Fin 25)) (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) : S.card ≤ 12 := by
    by_contra! hbig
    obtain ⟨f, hf⟩ := cut_of_large_independent G tri S (by omega) hS
    exact (not_lt_of_ge hf) (bad f)
  have hdeg_le (u : Fin 25) : G.degree u ≤ 12 := by
    by_contra! hbig
    obtain ⟨f, hf⟩ := degree_at_least_thirteen G tri u (by omega)
    exact (not_lt_of_ge hf) (bad f)
  obtain ⟨g, prof, maps⟩ := pentagon_profiles G tri v cyc dom
  have memX_iff (x : Fin 25) : x ∈ X ↔ ∃! i, G.Adj x (v i) := by simp [X]
  let A (i : Fin 5) : Finset (Fin 25) := univ.filter (fun x => x ∉ X ∧ g x = i)
  let Xi (j : Fin 5) : Finset (Fin 25) := X.filter (fun x => G.Adj x (v j))
  let a (i : Fin 5) : ℕ := (A i).card
  let c (j : Fin 5) : ℕ := (Xi j).card
  have hv_notX (i : Fin 5) : v i ∉ X := by
    rw [memX_iff]
    rintro ⟨k, _, hk⟩
    have h1 : i + 1 = k := hk (i + 1) (cyc i)
    have h2 : i - 1 = k := hk (i - 1) (by simpa [sub_add_cancel] using (cyc (i - 1)).symm)
    have hne : i + 1 ≠ i - 1 := (by decide : ∀ k : Fin 5, k + 1 ≠ k - 1) i
    exact hne (h1.trans h2.symm)
  have hgv (i : Fin 5) : g (v i) = i := by
    have h1 := (prof (v i) (by simpa [memX_iff] using hv_notX i) (i + 1)).mp (cyc i)
    have h2 := (prof (v i) (by simpa [memX_iff] using hv_notX i) (i - 1)).mp
      (by simpa [sub_add_cancel] using (cyc (i - 1)).symm)
    have hfin : ∀ (i b : Fin 5), (i + 1 = b + 1 ∨ b = i + 1 + 1) →
        (i - 1 = b + 1 ∨ b = i - 1 + 1) → b = i := by decide
    exact hfin i (g (v i)) h1 h2
  have hv_memA (i : Fin 5) : v i ∈ A i := by
    simp [A, hv_notX i, hgv i]
  have ha_pos (i : Fin 5) : 1 ≤ a i :=
    Finset.card_pos.mpr ⟨v i, hv_memA i⟩
  have hA_disj {i j : Fin 5} (hij : i ≠ j) : Disjoint (A i) (A j) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [A, mem_filter, mem_univ, true_and] at hx1 hx2
    exact hij (hx1.2.symm.trans hx2.2)
  have hXi_disj {i j : Fin 5} (hij : i ≠ j) : Disjoint (Xi i) (Xi j) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Xi, mem_filter] at hx1 hx2
    obtain ⟨k, _, hk⟩ := (memX_iff x).mp hx1.1
    exact hij ((hk i hx1.2).trans (hk j hx2.2).symm)
  have hind2 (i : Fin 5) : a i + a (i + 2) ≤ 12 := by
    have hne : i ≠ i + 2 := (by decide : ∀ k : Fin 5, k ≠ k + 2) i
    have hcard : a i + a (i + 2) = (A i ∪ A (i + 2)).card :=
      (Finset.card_union_of_disjoint (hA_disj hne)).symm
    rw [hcard]
    apply hind_le
    intro x hx y hy hadj
    simp only [mem_union, A, mem_filter, mem_univ, true_and] at hx hy
    have hstep := maps x (by simpa [memX_iff] using hx.elim And.left And.left)
      y (by simpa [memX_iff] using hy.elim And.left And.left) hadj
    have hgx : g x = i ∨ g x = i + 2 := hx.elim (Or.inl ∘ And.right) (Or.inr ∘ And.right)
    have hgy : g y = i ∨ g y = i + 2 := hy.elim (Or.inl ∘ And.right) (Or.inr ∘ And.right)
    have hfin : ∀ (i gx gy : Fin 5), (gx = i ∨ gx = i + 2) → (gy = i ∨ gy = i + 2) →
        ¬ (gy = gx + 1 ∨ gx = gy + 1) := by decide
    exact hfin i (g x) (g y) hgx hgy hstep
  have hnv_eq (j : Fin 5) : G.neighborFinset (v j) = A (j - 1) ∪ A (j + 1) ∪ Xi j := by
    ext u
    simp only [mem_neighborFinset, mem_union, A, Xi, mem_filter, mem_univ, true_and]
    by_cases hu : u ∈ X
    · simp only [hu, not_true_eq_false, false_and, or_self, false_or, true_and]
      exact G.adj_comm (v j) u
    · simp only [hu, not_false_eq_true, true_and, false_and, or_false]
      rw [G.adj_comm, prof u (by simpa [memX_iff] using hu) j]
      exact (by decide : ∀ k b : Fin 5, (k = b + 1 ∨ b = k + 1) ↔ (b = k - 1 ∨ b = k + 1)) j (g u)
  have hdeg_v (j : Fin 5) : a (j - 1) + a (j + 1) + c j ≤ 12 := by
    have hne : j - 1 ≠ j + 1 := (by decide : ∀ k : Fin 5, k - 1 ≠ k + 1) j
    have hd1 : Disjoint (A (j - 1)) (A (j + 1)) := hA_disj hne
    have hd2 : Disjoint (A (j - 1) ∪ A (j + 1)) (Xi j) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_union, A, Xi, mem_filter, mem_univ, true_and] at hx1 hx2
      exact hx1.elim (fun h => h.1 hx2.1) (fun h => h.1 hx2.1)
    have hcard : (G.neighborFinset (v j)).card = a (j - 1) + a (j + 1) + c j := by
      rw [hnv_eq j, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    rw [← hcard, G.card_neighborFinset_eq_degree]
    exact hdeg_le (v j)
  have hsum_A : ∑ i : Fin 5, a i = (Xᶜ).card := by
    have hbi : (univ : Finset (Fin 5)).biUnion A = Xᶜ := by
      ext u
      simp only [mem_biUnion, mem_univ, true_and, A, mem_filter, mem_compl]
      exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ⟨g u, hu, rfl⟩⟩
    rw [← hbi, Finset.card_biUnion (fun i _ j _ hij => hA_disj hij)]
  have hsum_Xi : ∑ j : Fin 5, c j = X.card := by
    have hbi : (univ : Finset (Fin 5)).biUnion Xi = X := by
      ext u
      simp only [mem_biUnion, mem_univ, true_and, Xi, mem_filter]
      constructor
      · rintro ⟨_, hu, _⟩; exact hu
      · intro hu
        obtain ⟨j, hj, _⟩ := (memX_iff u).mp hu
        exact ⟨j, hu, hj⟩
    rw [← hbi, Finset.card_biUnion (fun i _ j _ hij => hXi_disj hij)]
  have hsum_total : (∑ i : Fin 5, a i) + (∑ j : Fin 5, c j) = 25 := by
    rw [hsum_A, hsum_Xi, Finset.card_compl]
    have hle : X.card ≤ Fintype.card (Fin 25) := Finset.card_le_univ X
    have h25 : Fintype.card (Fin 25) = 25 := Fintype.card_fin 25
    omega
  have hX_adj_core {j : Fin 5} {x u : Fin 25} (hx : x ∈ Xi j) (hu : u ∉ X) (hadj : G.Adj x u) :
      g u = j ∨ g u = j + 2 ∨ g u = j + 3 := by
    have hxv : G.Adj x (v j) := (mem_filter.mp hx).2
    have hno : ¬ G.Adj u (v j) := fun huv =>
      tri _ (is3Clique_triple_iff.mpr ⟨hadj, hxv, huv⟩)
    rw [prof u (by simpa [memX_iff] using hu) j] at hno
    exact (by decide : ∀ k b : Fin 5, ¬ (k = b + 1 ∨ b = k + 1) → b = k ∨ b = k + 2 ∨ b = k + 3) j (g u) hno
  let hX (x : Fin 25) : Fin 5 :=
    if hx : x ∈ X then Classical.choose ((memX_iff x).mp hx) else 0
  have hX_adj {x : Fin 25} (hx : x ∈ X) : G.Adj x (v (hX x)) := by
    simp only [hX, dif_pos hx]
    exact (Classical.choose_spec ((memX_iff x).mp hx)).1
  have hX_eq_of_mem {j : Fin 5} {x : Fin 25} (hx : x ∈ Xi j) : hX x = j := by
    have hxX : x ∈ X := (mem_filter.mp hx).1
    have hxv : G.Adj x (v j) := (mem_filter.mp hx).2
    simp only [hX, dif_pos hxX]
    exact ((Classical.choose_spec ((memX_iff x).mp hxX)).2 j hxv).symm
  have hmem_Xi_iff {j : Fin 5} {x : Fin 25} : x ∈ Xi j ↔ x ∈ X ∧ hX x = j := by
    constructor
    · intro hx; exact ⟨(mem_filter.mp hx).1, hX_eq_of_mem hx⟩
    · rintro ⟨hxX, hxj⟩
      rw [mem_filter]
      exact ⟨hxX, hxj ▸ hX_adj hxX⟩
  let N2 (j : Fin 5) (x : Fin 25) : Finset (Fin 25) := (A (j + 2)).filter (G.Adj x)
  let N3 (j : Fin 5) (x : Fin 25) : Finset (Fin 25) := (A (j + 3)).filter (G.Adj x)
  let b2 (j : Fin 5) (x : Fin 25) : ℕ := (N2 j x).card
  let b3 (j : Fin 5) (x : Fin 25) : ℕ := (N3 j x).card
  let B2 (j : Fin 5) : ℕ := ∑ x ∈ Xi j, b2 j x
  let B3 (j : Fin 5) : ℕ := ∑ x ∈ Xi j, b3 j x
  let E (i : Fin 5) : ℕ := ((A i ×ˢ A (i + 1)).filter (fun p => G.Adj p.1 p.2)).card
  let D (j : Fin 5) : ℕ := a (j + 2) * a (j + 3) - E (j + 2)
  have hE_le (i : Fin 5) : E i ≤ a i * a (i + 1) := by
    calc E i ≤ (A i ×ˢ A (i + 1)).card := Finset.card_filter_le _ _
      _ = a i * a (i + 1) := Finset.card_product _ _
  have hED (j : Fin 5) : E (j + 2) + D j = a (j + 2) * a (j + 3) := by
    have := hE_le (j + 2)
    have h3 : (j + 2) + 1 = j + 3 := (by decide : ∀ k : Fin 5, (k + 2) + 1 = k + 3) j
    rw [h3] at this
    dsimp only [D]
    omega
  have hb2_le {j : Fin 5} {x : Fin 25} (hx : x ∈ Xi j) : b2 j x ≤ a (j + 2) - 1 := by
    have hnot : ¬ G.Adj x (v (j + 2)) := by
      intro hadj
      have h1 : x ∈ Xi (j + 2) := mem_filter.mpr ⟨(mem_filter.mp hx).1, hadj⟩
      have h2 := hX_eq_of_mem hx
      have h3 := hX_eq_of_mem h1
      have hne : j ≠ j + 2 := (by decide : ∀ k : Fin 5, k ≠ k + 2) j
      exact hne (h2.symm.trans h3)
    have hsub : N2 j x ⊆ (A (j + 2)).erase (v (j + 2)) := by
      intro u hu
      simp only [N2, mem_filter] at hu
      exact mem_erase.mpr ⟨fun h => hnot (h ▸ hu.2), hu.1⟩
    calc b2 j x ≤ ((A (j + 2)).erase (v (j + 2))).card := Finset.card_le_card hsub
      _ = a (j + 2) - 1 := Finset.card_erase_of_mem (hv_memA (j + 2))
  have hb3_le {j : Fin 5} {x : Fin 25} (hx : x ∈ Xi j) : b3 j x ≤ a (j + 3) - 1 := by
    have hnot : ¬ G.Adj x (v (j + 3)) := by
      intro hadj
      have h1 : x ∈ Xi (j + 3) := mem_filter.mpr ⟨(mem_filter.mp hx).1, hadj⟩
      have h2 := hX_eq_of_mem hx
      have h3 := hX_eq_of_mem h1
      have hne : j ≠ j + 3 := (by decide : ∀ k : Fin 5, k ≠ k + 3) j
      exact hne (h2.symm.trans h3)
    have hsub : N3 j x ⊆ (A (j + 3)).erase (v (j + 3)) := by
      intro u hu
      simp only [N3, mem_filter] at hu
      exact mem_erase.mpr ⟨fun h => hnot (h ▸ hu.2), hu.1⟩
    calc b3 j x ≤ ((A (j + 3)).erase (v (j + 3))).card := Finset.card_le_card hsub
      _ = a (j + 3) - 1 := Finset.card_erase_of_mem (hv_memA (j + 3))
  have hb23_sum {j : Fin 5} {x : Fin 25} (hx : x ∈ Xi j) : b2 j x + b3 j x ≤ 11 := by
    have hne1 : j + 2 ≠ j + 3 := (by decide : ∀ k : Fin 5, k + 2 ≠ k + 3) j
    have hne2 : j ≠ j + 2 := (by decide : ∀ k : Fin 5, k ≠ k + 2) j
    have hne3 : j ≠ j + 3 := (by decide : ∀ k : Fin 5, k ≠ k + 3) j
    have hd1 : Disjoint (N2 j x) (N3 j x) :=
      (hA_disj hne1).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hv_notin : v j ∉ N2 j x ∪ N3 j x := by
      intro hmem
      simp only [mem_union, N2, N3, mem_filter] at hmem
      rcases hmem with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Finset.disjoint_left.mp (hA_disj hne2) (hv_memA j) hm
      · exact Finset.disjoint_left.mp (hA_disj hne3) (hv_memA j) hm
    have hsub : insert (v j) (N2 j x ∪ N3 j x) ⊆ G.neighborFinset x := by
      intro u hu
      rw [mem_neighborFinset]
      rcases mem_insert.mp hu with rfl | hu2
      · exact (mem_filter.mp hx).2
      · simp only [mem_union, N2, N3, mem_filter] at hu2
        exact hu2.elim And.right And.right
    have hcard : b2 j x + b3 j x + 1 ≤ G.degree x := by
      rw [← G.card_neighborFinset_eq_degree]
      calc b2 j x + b3 j x + 1
          = (N2 j x ∪ N3 j x).card + 1 := by rw [Finset.card_union_of_disjoint hd1]
        _ = (insert (v j) (N2 j x ∪ N3 j x)).card := (Finset.card_insert_of_notMem hv_notin).symm
        _ ≤ (G.neighborFinset x).card := Finset.card_le_card hsub
    have := hdeg_le x
    omega
  have hb23_prod {j : Fin 5} {x : Fin 25} (hx : x ∈ Xi j) : b2 j x * b3 j x ≤ D j := by
    have h3 : (j + 2) + 1 = j + 3 := (by decide : ∀ k : Fin 5, (k + 2) + 1 = k + 3) j
    let Eset := (A (j + 2) ×ˢ A (j + 3)).filter (fun p => G.Adj p.1 p.2)
    have hEeq : Eset.card = E (j + 2) := by simp only [Eset, E, h3]
    have hd : Disjoint Eset (N2 j x ×ˢ N3 j x) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Eset, mem_filter, mem_product, N2, N3] at hp1 hp2
      exact tri _ (is3Clique_triple_iff.mpr ⟨hp2.1.2, hp2.2.2, hp1.2⟩)
    have hsub : Eset ∪ (N2 j x ×ˢ N3 j x) ⊆ A (j + 2) ×ˢ A (j + 3) := by
      intro p hp
      rcases mem_union.mp hp with hp1 | hp2
      · exact (mem_filter.mp hp1).1
      · simp only [mem_product, N2, N3, mem_filter] at hp2 ⊢
        exact ⟨hp2.1.1, hp2.2.1⟩
    have hcard : E (j + 2) + b2 j x * b3 j x ≤ a (j + 2) * a (j + 3) := by
      calc E (j + 2) + b2 j x * b3 j x
          = Eset.card + (N2 j x ×ˢ N3 j x).card := by rw [hEeq, Finset.card_product]
        _ = (Eset ∪ (N2 j x ×ˢ N3 j x)).card := (Finset.card_union_of_disjoint hd).symm
        _ ≤ (A (j + 2) ×ˢ A (j + 3)).card := Finset.card_le_card hsub
        _ = a (j + 2) * a (j + 3) := Finset.card_product _ _
    have := hED j
    omega
  have hB2_le (j : Fin 5) : B2 j ≤ c j * (a (j + 2) - 1) := by
    calc B2 j = ∑ x ∈ Xi j, b2 j x := rfl
      _ ≤ ∑ _x ∈ Xi j, (a (j + 2) - 1) := Finset.sum_le_sum (fun x hx => hb2_le hx)
      _ = c j * (a (j + 2) - 1) := by simp [c]
  have hB3_le (j : Fin 5) : B3 j ≤ c j * (a (j + 3) - 1) := by
    calc B3 j = ∑ x ∈ Xi j, b3 j x := rfl
      _ ≤ ∑ _x ∈ Xi j, (a (j + 3) - 1) := Finset.sum_le_sum (fun x hx => hb3_le hx)
      _ = c j * (a (j + 3) - 1) := by simp [c]
  have hBsum (j : Fin 5) : B2 j + B3 j ≤ 11 * c j := by
    calc B2 j + B3 j = ∑ x ∈ Xi j, (b2 j x + b3 j x) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _x ∈ Xi j, 11 := Finset.sum_le_sum (fun x hx => hb23_sum hx)
      _ = 11 * c j := by simp [c, mul_comm]
  have hrect (j : Fin 5) :
      (a (j + 3) - 1) * B2 j + (a (j + 2) - 1) * B3 j ≤
      c j * ((a (j + 2) - 1) * (a (j + 3) - 1) + D j) := by
    calc (a (j + 3) - 1) * B2 j + (a (j + 2) - 1) * B3 j
        = ∑ x ∈ Xi j, ((a (j + 3) - 1) * b2 j x + (a (j + 2) - 1) * b3 j x) := by
            simp only [B2, B3, Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ∑ _x ∈ Xi j, ((a (j + 2) - 1) * (a (j + 3) - 1) + D j) := by
            apply Finset.sum_le_sum
            intro x hx
            have h1 := rect_nat (hb2_le hx) (hb3_le hx)
            have h2 := hb23_prod hx
            omega
      _ = c j * ((a (j + 2) - 1) * (a (j + 3) - 1) + D j) := by simp [c]
  have hslot (i : Fin 5) :
      26 + max (a (i + 1) - (a (i - 1) + c i)) (a i - (a (i + 2) + c (i + 1))) + D (i - 2) ≤
      a i * a (i + 1) + B2 i + B2 (i - 1) + B3 (i + 2) + B3 (i + 1) := by
    let col : Fin 25 → Bool := fun u => if u ∈ X then xColor i (hX u) else cColor i (g u)
    have hcol_core {u : Fin 25} (hu : u ∉ X) : col u = cColor i (g u) := by simp [col, hu]
    have hcol_X {u : Fin 25} (hu : u ∈ X) : col u = xColor i (hX u) := by simp [col, hu]
    have hcol_base :
        (∑ x, ∑ y, if G.Adj x y ∧ col x = col y then (1 : ℕ) else 0) ≤
        2 * (E i + B2 i + B2 (i - 1) + B3 (i + 2) + B3 (i + 1)) := by
      let I_core (x y : Fin 25) : ℕ :=
        if G.Adj x y ∧ x ∈ A i ∧ y ∈ A (i + 1) then 1 else 0
      let I_X (x y : Fin 25) : ℕ :=
        (if x ∈ Xi i ∧ y ∈ N2 i x then 1 else 0) +
        (if x ∈ Xi (i - 1) ∧ y ∈ N2 (i - 1) x then 1 else 0) +
        (if x ∈ Xi (i + 2) ∧ y ∈ N3 (i + 2) x then 1 else 0) +
        (if x ∈ Xi (i + 1) ∧ y ∈ N3 (i + 1) x then 1 else 0)
      have hpw (x y : Fin 25) :
          (if G.Adj x y ∧ col x = col y then (1 : ℕ) else 0) ≤
          (I_core x y + I_core y x) + (I_X x y + I_X y x) := by
        split_ifs with h
        · obtain ⟨hadj, hceq⟩ := h
          by_cases hx : x ∈ X
          · by_cases hy : y ∈ X
            · exact (hXind x hx y hy hadj).elim
            · rw [hcol_X hx, hcol_core hy] at hceq
              have hxXi : x ∈ Xi (hX x) := hmem_Xi_iff.mpr ⟨hx, rfl⟩
              have hgu := hX_adj_core hxXi hy hadj
              have hcases := (xColor_same i (hX x) (g y) hgu).mp hceq
              have hyA : y ∈ A (g y) := by simp [A, hy]
              rcases hcases with ⟨hj | hj, hgb⟩ | ⟨hj | hj, hgb⟩
              · have h1 : x ∈ Xi i := hj ▸ hxXi
                have h2 : y ∈ N2 i x := by simp only [N2, mem_filter]; exact ⟨(hj ▸ hgb) ▸ hyA, hadj⟩
                have : 1 ≤ I_X x y := by simp only [I_X, h1, h2, and_self, ↓reduceIte]; omega
                omega
              · have h1 : x ∈ Xi (i - 1) := hj ▸ hxXi
                have h2 : y ∈ N2 (i - 1) x := by simp only [N2, mem_filter]; exact ⟨(hj ▸ hgb) ▸ hyA, hadj⟩
                have : 1 ≤ I_X x y := by simp only [I_X, h1, h2, and_self, ↓reduceIte]; omega
                omega
              · have h1 : x ∈ Xi (i + 1) := hj ▸ hxXi
                have h2 : y ∈ N3 (i + 1) x := by simp only [N3, mem_filter]; exact ⟨(hj ▸ hgb) ▸ hyA, hadj⟩
                have : 1 ≤ I_X x y := by simp only [I_X, h1, h2, and_self, ↓reduceIte]; omega
                omega
              · have h1 : x ∈ Xi (i + 2) := hj ▸ hxXi
                have h2 : y ∈ N3 (i + 2) x := by simp only [N3, mem_filter]; exact ⟨(hj ▸ hgb) ▸ hyA, hadj⟩
                have : 1 ≤ I_X x y := by simp only [I_X, h1, h2, and_self, ↓reduceIte]; omega
                omega
          · by_cases hy : y ∈ X
            · rw [hcol_core hx, hcol_X hy] at hceq
              have hyXi : y ∈ Xi (hX y) := hmem_Xi_iff.mpr ⟨hy, rfl⟩
              have hgu := hX_adj_core hyXi hx hadj.symm
              have hcases := (xColor_same i (hX y) (g x) hgu).mp hceq.symm
              have hxA : x ∈ A (g x) := by simp [A, hx]
              rcases hcases with ⟨hj | hj, hgb⟩ | ⟨hj | hj, hgb⟩
              · have h1 : y ∈ Xi i := hj ▸ hyXi
                have h2 : x ∈ N2 i y := by simp only [N2, mem_filter]; exact ⟨(hj ▸ hgb) ▸ hxA, hadj.symm⟩
                have : 1 ≤ I_X y x := by simp only [I_X, h1, h2, and_self, ↓reduceIte]; omega
                omega
              · have h1 : y ∈ Xi (i - 1) := hj ▸ hyXi
                have h2 : x ∈ N2 (i - 1) y := by simp only [N2, mem_filter]; exact ⟨(hj ▸ hgb) ▸ hxA, hadj.symm⟩
                have : 1 ≤ I_X y x := by simp only [I_X, h1, h2, and_self, ↓reduceIte]; omega
                omega
              · have h1 : y ∈ Xi (i + 1) := hj ▸ hyXi
                have h2 : x ∈ N3 (i + 1) y := by simp only [N3, mem_filter]; exact ⟨(hj ▸ hgb) ▸ hxA, hadj.symm⟩
                have : 1 ≤ I_X y x := by simp only [I_X, h1, h2, and_self, ↓reduceIte]; omega
                omega
              · have h1 : y ∈ Xi (i + 2) := hj ▸ hyXi
                have h2 : x ∈ N3 (i + 2) y := by simp only [N3, mem_filter]; exact ⟨(hj ▸ hgb) ▸ hxA, hadj.symm⟩
                have : 1 ≤ I_X y x := by simp only [I_X, h1, h2, and_self, ↓reduceIte]; omega
                omega
            · rw [hcol_core hx, hcol_core hy] at hceq
              have hstep := maps x (by simpa [memX_iff] using hx) y (by simpa [memX_iff] using hy) hadj
              have hcases := (cColor_same i (g x) (g y) hstep).mp hceq
              rcases hcases with ⟨hgx, hgy⟩ | ⟨hgx, hgy⟩
              · have hxA : x ∈ A i := by simp [A, hx, hgx]
                have hyA : y ∈ A (i + 1) := by simp [A, hy, hgy]
                have : I_core x y = 1 := by simp [I_core, hadj, hxA, hyA]
                omega
              · have hxA : x ∈ A (i + 1) := by simp [A, hx, hgx]
                have hyA : y ∈ A i := by simp [A, hy, hgy]
                have : I_core y x = 1 := by simp [I_core, hadj.symm, hxA, hyA]
                omega
        · exact Nat.zero_le _
      have htot := sum_le_sum (s := (univ : Finset (Fin 25)))
        (fun x _ => sum_le_sum (s := (univ : Finset (Fin 25))) (fun y _ => hpw x y))
      simp only [sum_add_distrib] at htot
      have hsum_core : (∑ x : Fin 25, ∑ y : Fin 25, I_core x y) = E i := by
        dsimp only [I_core, E]
        rw [← Finset.sum_product']
        rw [← Finset.card_filter]
        congr 1
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product, mem_univ, true_and]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩
      have hsum_core_sym : (∑ x : Fin 25, ∑ y : Fin 25, I_core y x) = E i :=
        sum_comm.trans hsum_core
      have hsum_X : (∑ x : Fin 25, ∑ y : Fin 25, I_X x y) =
          B2 i + B2 (i - 1) + B3 (i + 2) + B3 (i + 1) := by
        simp only [I_X, sum_add_distrib, sum_ite_mem_mem]
        rfl
      have hsum_X_sym : (∑ x : Fin 25, ∑ y : Fin 25, I_X y x) =
          B2 i + B2 (i - 1) + B3 (i + 2) + B3 (i + 1) :=
        sum_comm.trans hsum_X
      rw [hsum_core, hsum_core_sym, hsum_X, hsum_X_sym] at htot
      omega
    have hcol_vi : col (v i) = false := by
      rw [hcol_core (hv_notX i), hgv i]
      exact (by decide : ∀ k : Fin 5, cColor k k = false) i
    have hcol_vi1 : col (v (i + 1)) = false := by
      rw [hcol_core (hv_notX (i + 1)), hgv (i + 1)]
      exact (by decide : ∀ k : Fin 5, cColor k (k + 1) = false) i
    have hmono_vi : (∑ y : Fin 25, if G.Adj (v i) y ∧ col (v i) = col y then (1 : ℕ) else 0) =
        a (i + 1) := by
      rw [← Finset.card_filter]
      apply congrArg Finset.card
      ext y
      simp only [mem_filter, mem_univ, true_and, hcol_vi]
      constructor
      · rintro ⟨hadj, hcy⟩
        have hmem : y ∈ A (i - 1) ∪ A (i + 1) ∪ Xi i := by
          rw [← hnv_eq i, mem_neighborFinset]; exact hadj
        rcases mem_union.mp hmem with hA | hXi
        · rcases mem_union.mp hA with h1 | h2
          · simp only [A, mem_filter, mem_univ, true_and] at h1
            rw [hcol_core h1.1, h1.2] at hcy
            have hfalse : cColor i (i - 1) = true := (by decide : ∀ k : Fin 5, cColor k (k - 1) = true) i
            rw [hfalse] at hcy; exact absurd hcy (by decide)
          · exact h2
        · have hyX := (mem_filter.mp hXi).1
          rw [hcol_X hyX, hX_eq_of_mem hXi] at hcy
          have hfalse : xColor i i = true := (by decide : ∀ k : Fin 5, xColor k k = true) i
          rw [hfalse] at hcy; exact absurd hcy (by decide)
      · intro hy
        have hmem : y ∈ G.neighborFinset (v i) := by
          rw [hnv_eq i]; exact mem_union_left _ (mem_union_right _ hy)
        refine ⟨(mem_neighborFinset _ _ _).mp hmem, ?_⟩
        simp only [A, mem_filter, mem_univ, true_and] at hy
        rw [hcol_core hy.1, hy.2]
        exact ((by decide : ∀ k : Fin 5, cColor k (k + 1) = false) i).symm
    have hbi_vi : (∑ y : Fin 25, if G.Adj (v i) y ∧ col (v i) ≠ col y then (1 : ℕ) else 0) =
        a (i - 1) + c i := by
      have htot_v : (∑ y : Fin 25, if G.Adj (v i) y ∧ col (v i) = col y then (1 : ℕ) else 0) +
          (∑ y : Fin 25, if G.Adj (v i) y ∧ col (v i) ≠ col y then (1 : ℕ) else 0) =
          (G.neighborFinset (v i)).card := by
        rw [← Finset.sum_add_distrib, neighborFinset_eq_filter, Finset.card_filter]
        apply Finset.sum_congr rfl
        intro y _
        by_cases h1 : G.Adj (v i) y <;> by_cases h2 : col (v i) = col y <;> simp [h1, h2]
      have hne : i - 1 ≠ i + 1 := (by decide : ∀ k : Fin 5, k - 1 ≠ k + 1) i
      have hd1 : Disjoint (A (i - 1)) (A (i + 1)) := hA_disj hne
      have hd2 : Disjoint (A (i - 1) ∪ A (i + 1)) (Xi i) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_union, A, Xi, mem_filter, mem_univ, true_and] at hx1 hx2
        exact hx1.elim (fun h => h.1 hx2.1) (fun h => h.1 hx2.1)
      have hcard : (G.neighborFinset (v i)).card = a (i - 1) + a (i + 1) + c i := by
        rw [hnv_eq i, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      omega
    have hmono_vi1 : (∑ y : Fin 25, if G.Adj (v (i + 1)) y ∧ col (v (i + 1)) = col y then (1 : ℕ) else 0) =
        a i := by
      rw [← Finset.card_filter]
      apply congrArg Finset.card
      ext y
      simp only [mem_filter, mem_univ, true_and, hcol_vi1]
      have hsub1 : (i + 1) - 1 = i := (by decide : ∀ k : Fin 5, (k + 1) - 1 = k) i
      have hadd1 : (i + 1) + 1 = i + 2 := (by decide : ∀ k : Fin 5, (k + 1) + 1 = k + 2) i
      constructor
      · rintro ⟨hadj, hcy⟩
        have hmem : y ∈ A i ∪ A (i + 2) ∪ Xi (i + 1) := by
          have h := (mem_neighborFinset G (v (i + 1)) y).mpr hadj
          rw [hnv_eq (i + 1), hsub1, hadd1] at h
          exact h
        rcases mem_union.mp hmem with hA | hXi
        · rcases mem_union.mp hA with h1 | h2
          · exact h1
          · simp only [A, mem_filter, mem_univ, true_and] at h2
            rw [hcol_core h2.1, h2.2] at hcy
            have htrue : cColor i (i + 2) = true := (by decide : ∀ k : Fin 5, cColor k (k + 2) = true) i
            rw [htrue] at hcy; exact absurd hcy (by decide)
        · have hyX := (mem_filter.mp hXi).1
          rw [hcol_X hyX, hX_eq_of_mem hXi] at hcy
          have htrue : xColor i (i + 1) = true := (by decide : ∀ k : Fin 5, xColor k (k + 1) = true) i
          rw [htrue] at hcy; exact absurd hcy (by decide)
      · intro hy
        have hmem : y ∈ G.neighborFinset (v (i + 1)) := by
          rw [hnv_eq (i + 1), hsub1]; exact mem_union_left _ (mem_union_left _ hy)
        refine ⟨(mem_neighborFinset _ _ _).mp hmem, ?_⟩
        simp only [A, mem_filter, mem_univ, true_and] at hy
        rw [hcol_core hy.1, hy.2]
        exact ((by decide : ∀ k : Fin 5, cColor k k = false) i).symm
    have hbi_vi1 : (∑ y : Fin 25, if G.Adj (v (i + 1)) y ∧ col (v (i + 1)) ≠ col y then (1 : ℕ) else 0) =
        a (i + 2) + c (i + 1) := by
      have htot_v : (∑ y : Fin 25, if G.Adj (v (i + 1)) y ∧ col (v (i + 1)) = col y then (1 : ℕ) else 0) +
          (∑ y : Fin 25, if G.Adj (v (i + 1)) y ∧ col (v (i + 1)) ≠ col y then (1 : ℕ) else 0) =
          (G.neighborFinset (v (i + 1))).card := by
        rw [← Finset.sum_add_distrib, neighborFinset_eq_filter, Finset.card_filter]
        apply Finset.sum_congr rfl
        intro y _
        by_cases h1 : G.Adj (v (i + 1)) y <;> by_cases h2 : col (v (i + 1)) = col y <;> simp [h1, h2]
      have hsub1 : (i + 1) - 1 = i := (by decide : ∀ k : Fin 5, (k + 1) - 1 = k) i
      have hadd1 : (i + 1) + 1 = i + 2 := (by decide : ∀ k : Fin 5, (k + 1) + 1 = k + 2) i
      have hne : i ≠ i + 2 := (by decide : ∀ k : Fin 5, k ≠ k + 2) i
      have hd1 : Disjoint (A i) (A (i + 2)) := hA_disj hne
      have hd2 : Disjoint (A i ∪ A (i + 2)) (Xi (i + 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_union, A, Xi, mem_filter, mem_univ, true_and] at hx1 hx2
        exact hx1.elim (fun h => h.1 hx2.1) (fun h => h.1 hx2.1)
      have hcard : (G.neighborFinset (v (i + 1))).card = a i + a (i + 2) + c (i + 1) := by
        rw [hnv_eq (i + 1), hsub1, hadd1, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1]
      omega
    have hc0 := hcost_ge col
    have hc1 := hcost_ge (Function.update col (v i) (!col (v i)))
    have hc2 := hcost_ge (Function.update col (v (i + 1)) (!col (v (i + 1))))
    have hfl1 := flip_cost_identity G col (v i)
    have hfl2 := flip_cost_identity G col (v (i + 1))
    dsimp only at hfl1 hfl2
    rw [hmono_vi, hbi_vi] at hfl1
    rw [hmono_vi1, hbi_vi1] at hfl2
    have hED' : E i + D (i - 2) = a i * a (i + 1) := by
      have := hED (i - 2)
      have h1 : (i - 2) + 2 = i := (by decide : ∀ k : Fin 5, (k - 2) + 2 = k) i
      have h2 : (i - 2) + 3 = i + 1 := (by decide : ∀ k : Fin 5, (k - 2) + 3 = k + 1) i
      simpa [h1, h2] using this
    omega
  obtain ⟨r, _, hr⟩ := (univ : Finset (Fin 5)).exists_min_image a univ_nonempty
  let a' (i : Fin 5) := a (i + r)
  let c' (i : Fin 5) := c (i + r)
  let B2' (i : Fin 5) := B2 (i + r)
  let B3' (i : Fin 5) := B3 (i + r)
  let D' (i : Fin 5) := D (i + r)
  have hsum_a' : a' 0 + a' 1 + a' 2 + a' 3 + a' 4 = ∑ i : Fin 5, a i := by
    have h1 : (∑ i : Fin 5, a' i) = ∑ i : Fin 5, a i :=
      Equiv.sum_comp (Equiv.addRight r) a
    rw [← h1, Fin.sum_univ_five]
  have hsum_c' : c' 0 + c' 1 + c' 2 + c' 3 + c' 4 = ∑ j : Fin 5, c j := by
    have h1 : (∑ j : Fin 5, c' j) = ∑ j : Fin 5, c j :=
      Equiv.sum_comp (Equiv.addRight r) c
    rw [← h1, Fin.sum_univ_five]
  exact finite_infeasible a' c' B2' B3' D'
    (fun i => ha_pos (i + r))
    (fun i => by simpa [a'] using hr (i + r) (mem_univ _))
    (by omega)
    (by omega)
    (fun i => by
      have h1 : (i + r) + 2 = (i + 2) + r := (by decide : ∀ k s : Fin 5, (k + s) + 2 = (k + 2) + s) i r
      simpa [a', h1] using hind2 (i + r))
    (fun j => by
      have h1 : (j + r) - 1 = (j - 1) + r := (by decide : ∀ k s : Fin 5, (k + s) - 1 = (k - 1) + s) j r
      have h2 : (j + r) + 1 = (j + 1) + r := (by decide : ∀ k s : Fin 5, (k + s) + 1 = (k + 1) + s) j r
      simpa [a', c', h1, h2] using hdeg_v (j + r))
    (fun j => by
      have h1 : (j + r) + 2 = (j + 2) + r := (by decide : ∀ k s : Fin 5, (k + s) + 2 = (k + 2) + s) j r
      simpa [a', c', B2', h1] using hB2_le (j + r))
    (fun j => by
      have h1 : (j + r) + 3 = (j + 3) + r := (by decide : ∀ k s : Fin 5, (k + s) + 3 = (k + 3) + s) j r
      simpa [a', c', B3', h1] using hB3_le (j + r))
    (fun j => hBsum (j + r))
    (fun j => by
      have h1 : (j + r) + 2 = (j + 2) + r := (by decide : ∀ k s : Fin 5, (k + s) + 2 = (k + 2) + s) j r
      have h2 : (j + r) + 3 = (j + 3) + r := (by decide : ∀ k s : Fin 5, (k + s) + 3 = (k + 3) + s) j r
      simpa [a', c', B2', B3', D', h1, h2] using hrect (j + r))
    (fun i => by
      have h1 : (i + r) + 1 = (i + 1) + r := (by decide : ∀ k s : Fin 5, (k + s) + 1 = (k + 1) + s) i r
      have h2 : (i + r) - 1 = (i - 1) + r := (by decide : ∀ k s : Fin 5, (k + s) - 1 = (k - 1) + s) i r
      have h3 : (i + r) + 2 = (i + 2) + r := (by decide : ∀ k s : Fin 5, (k + s) + 2 = (k + 2) + s) i r
      have h4 : (i + r) - 2 = (i - 2) + r := (by decide : ∀ k s : Fin 5, (k + s) - 2 = (k - 2) + s) i r
      simpa [a', c', B2', B3', D', h1, h2, h3, h4] using hslot (i + r))
