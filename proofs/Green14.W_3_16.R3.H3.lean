import OMAReductions.R_Green14_W_3_16_R3
import Mathlib

-- Step Green14.W_3_16.R3.H3
-- Credit: @para1lel
-- Source: Lower-bound 237-position good partition for W(3, 16) > 237 from Tanbir Ahmed,
-- An Implementation of the DPLL Algorithm, Table 4.3, p. 89
-- (bitmask representation via https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green14.W_3_16.R1.lean).

/-
Proof of hypothesis H3 of Green14.W_3_16.R3:
there exists a 2-coloring `c : Set.Icc (1 : ℕ) 237 → Fin 2` containing neither a
monochromatic 3-term arithmetic progression of color 0 nor a monochromatic 16-term
arithmetic progression of color 1.

We define `c x = if witnessMask.testBit (x.val - 1) then 0 else 1` using Tanbir Ahmed's
237-bit partition, extract any monochromatic `k`-term progression `(k ≥ 2)` to an explicit
start `a` and positive step `d` with `a + (k - 1) * d < 237`, and verify the absence of
both color-0 3-APs (`1 ≤ d ≤ 118`) and color-1 16-APs (`1 ≤ d ≤ 15`) via `decide +kernel`.
-/

namespace OMA.G14W316R3H3

open Set

private def witnessMask : ℕ :=
  0x20041822001012000b04800202401100080029001608000c801400080

private def bitAt (i : ℕ) : Bool :=
  witnessMask.testBit i

private def colOf (i : ℕ) : Fin 2 :=
  if bitAt i then 0 else 1

private def hasBitInAP (a d : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => bitAt (a + t * d) || hasBitInAP a d t

private lemma hasBitInAP_sound {a d k : ℕ} (h : hasBitInAP a d k = true) :
    ∃ t < k, bitAt (a + t * d) = true := by
  induction k with
  | zero => simp [hasBitInAP] at h
  | succ k ih =>
    simp only [hasBitInAP, Bool.or_eq_true] at h
    rcases h with hbit | hrec
    · exact ⟨k, Nat.lt_succ_self k, hbit⟩
    · obtain ⟨t, ht, hbit⟩ := ih hrec
      exact ⟨t, Nat.lt_succ_of_lt ht, hbit⟩

private def checkRedA (d : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 =>
    (if a + 2 * d < 237 then !(bitAt a && bitAt (a + d) && bitAt (a + 2 * d)) else true) &&
      checkRedA d a

private def checkRedD : ℕ → Bool
  | 0 => true
  | d + 1 => checkRedA (d + 1) 237 && checkRedD d

private def checkBlueA (d : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 =>
    (if a + 15 * d < 237 then hasBitInAP a d 16 else true) &&
      checkBlueA d a

private def checkBlueD : ℕ → Bool
  | 0 => true
  | d + 1 => checkBlueA (d + 1) 237 && checkBlueD d

private lemma checkRedA_sound {d n a : ℕ} (h : checkRedA d n = true) (ha : a < n)
    (hb : a + 2 * d < 237) : ¬ (bitAt a = true ∧ bitAt (a + d) = true ∧ bitAt (a + 2 * d) = true) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkRedA, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
    · exact ih h.2 hlt
    · have h1 := h.1
      rw [if_pos hb] at h1
      intro ⟨h0, h1', h2'⟩
      rw [h0, h1', h2'] at h1
      exact Bool.false_ne_true h1

private lemma checkRedD_sound {D a d : ℕ} (h : checkRedD D = true) (hd0 : 0 < d) (hdD : d ≤ D)
    (ha : a < 237) (hb : a + 2 * d < 237) :
    ¬ (bitAt a = true ∧ bitAt (a + d) = true ∧ bitAt (a + 2 * d) = true) := by
  induction D with
  | zero => omega
  | succ D ih =>
    simp only [checkRedD, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hdD with rfl | hlt
    · exact checkRedA_sound h.1 ha hb
    · exact ih h.2 (by omega)

private lemma checkBlueA_sound {d n a : ℕ} (h : checkBlueA d n = true) (ha : a < n)
    (hb : a + 15 * d < 237) : ∃ t < 16, bitAt (a + t * d) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkBlueA, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
    · exact ih h.2 hlt
    · have h1 := h.1
      rw [if_pos hb] at h1
      exact hasBitInAP_sound h1

private lemma checkBlueD_sound {D a d : ℕ} (h : checkBlueD D = true) (hd0 : 0 < d) (hdD : d ≤ D)
    (ha : a < 237) (hb : a + 15 * d < 237) : ∃ t < 16, bitAt (a + t * d) = true := by
  induction D with
  | zero => omega
  | succ D ih =>
    simp only [checkBlueD, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hdD with rfl | hlt
    · exact checkBlueA_sound h.1 ha hb
    · exact ih h.2 (by omega)

private lemma red_ok : checkRedD 118 = true := by decide +kernel
private lemma blue_ok : checkBlueD 15 = true := by decide +kernel

private lemma extract_ap {k : ℕ} (hk : 2 ≤ k) (col : Fin 2)
    (h : ∃ s : Finset (Icc (1 : ℕ) 237), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, colOf (x.val - 1) = col) :
    ∃ a d : ℕ, 0 < d ∧ a < 237 ∧ a + (k - 1) * d < 237 ∧
      ∀ t < k, colOf (a + t * d) = col := by
  obtain ⟨s, ⟨a, d, hcard, hset⟩, hcol⟩ := h
  have hmem : ∀ t < k, ∃ x ∈ s, (x : ℕ) = a + t * d := by
    intro t ht
    have hz : a + t * d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ) := by
      rw [hset]
      exact ⟨t, by exact_mod_cast ht, by simp⟩
    exact hz
  obtain ⟨x0, -, hx0⟩ := hmem 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx0
  obtain ⟨x1, -, hx1⟩ := hmem (k - 1) (by omega)
  have ha1 : 1 ≤ a := hx0 ▸ x0.property.1
  have hend : a + (k - 1) * d ≤ 237 := hx1 ▸ x1.property.2
  have hd_pos : 0 < d := by
    by_contra! hd0
    have hdz : d = 0 := by omega
    have hsing : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hdz, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, hsing]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  refine ⟨a - 1, d, hd_pos, by omega, by omega, ?_⟩
  intro t ht
  obtain ⟨x, hx, hval⟩ := hmem t ht
  have heq : a - 1 + t * d = x.val - 1 := by omega
  rw [heq]
  exact hcol x hx

private lemma main_proof : OMA.R_Green14_W_3_16_R3.H3 := by
  refine ⟨fun x => colOf (x.val - 1), ?_⟩
  rintro (hred | hblue)
  · obtain ⟨a, d, hd_pos, ha_lt, hbound, hc⟩ := extract_ap (by decide : 2 ≤ 3) 0 hred
    have h0 : bitAt a = true := by
      have h := hc 0 (by decide)
      simp only [Nat.zero_mul, Nat.add_zero, colOf] at h
      cases hb : bitAt a
      · rw [hb] at h; exact absurd h (by decide)
      · rfl
    have h1 : bitAt (a + d) = true := by
      have h := hc 1 (by decide)
      simp only [one_mul, colOf] at h
      cases hb : bitAt (a + d)
      · rw [hb] at h; exact absurd h (by decide)
      · rfl
    have h2 : bitAt (a + 2 * d) = true := by
      have h := hc 2 (by decide)
      simp only [colOf] at h
      cases hb : bitAt (a + 2 * d)
      · rw [hb] at h; exact absurd h (by decide)
      · rfl
    exact checkRedD_sound red_ok hd_pos (by omega) ha_lt hbound ⟨h0, h1, h2⟩
  · obtain ⟨a, d, hd_pos, ha_lt, hbound, hc⟩ := extract_ap (by decide : 2 ≤ 16) 1 hblue
    obtain ⟨t, ht, hbit⟩ := checkBlueD_sound blue_ok hd_pos (by omega) ha_lt hbound
    have hcol := hc t ht
    simp only [colOf, hbit, ↓reduceIte] at hcol
    exact absurd hcol (by decide)

end OMA.G14W316R3H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3.H3 :=
  OMA.G14W316R3H3.main_proof
