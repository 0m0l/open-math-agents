import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Dyadic translates of finite Erdős–Turán Sidon sets. -/

-- The bose_sidon lemma is from the merged proofs/Erdos329.exists_sidon_pos_density.lean
-- by @Dugongue, adapted there from proofs/Erdos44.sidon_set_lower_bound.lean.
-- Source and adaptation licensed under Apache-2.0.

namespace DyadicRuler

lemma bose_sidon {p k t : ℕ} (hp : Nat.Prime p) (hk : k < p) (hp2 : p ≠ 2) :
    IsSidon
      (((Finset.range (k + 1)).image (fun a => 2 * p * a + (a * a) % p + t) : Finset ℕ) :
        Set ℕ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  rw [Finset.mem_coe, Finset.mem_image] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a, ha, rfl⟩ := hi₁
  obtain ⟨c, hc, rfl⟩ := hj₁
  obtain ⟨b, hb, rfl⟩ := hi₂
  obtain ⟨d, hd, rfl⟩ := hj₂
  have ha_lt : a < p := by rw [Finset.mem_range] at ha; omega
  have hb_lt : b < p := by rw [Finset.mem_range] at hb; omega
  have hc_lt : c < p := by rw [Finset.mem_range] at hc; omega
  have hd_lt : d < p := by rw [Finset.mem_range] at hd; omega
  have hpos : 0 < p := hp.pos
  have hsum' :
      2 * p * (a + b) + ((a * a) % p + (b * b) % p) =
        2 * p * (c + d) + ((c * c) % p + (d * d) % p) := by
    have hcancel :
        2 * p * a + (a * a) % p + (2 * p * b + (b * b) % p) =
          2 * p * c + (c * c) % p + (2 * p * d + (d * d) % p) := by
      omega
    calc
      2 * p * (a + b) + ((a * a) % p + (b * b) % p)
          = 2 * p * a + (a * a) % p + (2 * p * b + (b * b) % p) := by ring
      _ = 2 * p * c + (c * c) % p + (2 * p * d + (d * d) % p) := hcancel
      _ = 2 * p * (c + d) + ((c * c) % p + (d * d) % p) := by ring
  have hσ : (a * a) % p + (b * b) % p < 2 * p := by
    have haσ : (a * a) % p < p := Nat.mod_lt _ hpos
    have hbσ : (b * b) % p < p := Nat.mod_lt _ hpos
    omega
  have hτ : (c * c) % p + (d * d) % p < 2 * p := by
    have hcτ : (c * c) % p < p := Nat.mod_lt _ hpos
    have hdτ : (d * d) % p < p := Nat.mod_lt _ hpos
    omega
  have htwo : 0 < 2 * p := by omega
  have hquot (q r : ℕ) (hr : r < 2 * p) :
      (r + (2 * p) * q) / (2 * p) = q := by
    rw [Nat.add_mul_div_left _ _ htwo, Nat.div_eq_of_lt hr, zero_add]
  have hidx : a + b = c + d := by
    have hleft := hquot (a + b) ((a * a) % p + (b * b) % p) hσ
    have hright := hquot (c + d) ((c * c) % p + (d * d) % p) hτ
    have hcomm :
        (a * a) % p + (b * b) % p + (2 * p) * (a + b) =
          (c * c) % p + (d * d) % p + (2 * p) * (c + d) := by
      calc
        (a * a) % p + (b * b) % p + (2 * p) * (a + b)
            = (2 * p) * (a + b) + ((a * a) % p + (b * b) % p) := by ac_rfl
        _ = (2 * p) * (c + d) + ((c * c) % p + (d * d) % p) := hsum'
        _ = (c * c) % p + (d * d) % p + (2 * p) * (c + d) := by ac_rfl
    rw [← hleft, ← hright, hcomm]
  have hres :
      (a * a) % p + (b * b) % p = (c * c) % p + (d * d) % p :=
    Nat.add_left_cancel (n := 2 * p * (a + b)) (by simpa [hidx] using hsum')
  have hsq :
      (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 := by
    calc
      (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2
          = (((a * a) % p : ℕ) : ZMod p) + (((b * b) % p : ℕ) : ZMod p) := by
            simp [pow_two, ZMod.natCast_mod]
      _ = ((((a * a) % p + (b * b) % p : ℕ) : ZMod p)) := by
            push_cast
            rfl
      _ = ((((c * c) % p + (d * d) % p : ℕ) : ZMod p)) := by
            exact congr_arg (Nat.cast : ℕ → ZMod p) hres
      _ = (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 := by
            simp [pow_two, ZMod.natCast_mod]
  have hsumZ : (a : ZMod p) + b = (c : ZMod p) + d := by
    have : ((a + b : ℕ) : ZMod p) = (c + d : ℕ) := congr_arg (Nat.cast : ℕ → ZMod p) hidx
    simpa [Nat.cast_add] using this
  have htwo_mul :
      (2 : ZMod p) * (a : ZMod p) * b = (2 : ZMod p) * (c : ZMod p) * d := by
    have hleft : (2 : ZMod p) * a * b = ((a : ZMod p) + b) ^ 2 - ((a : ZMod p) ^ 2 + b ^ 2) := by
      ring
    have hright : (2 : ZMod p) * c * d = ((c : ZMod p) + d) ^ 2 - ((c : ZMod p) ^ 2 + d ^ 2) := by
      ring
    rw [hleft, hright, hsumZ, hsq]
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
    intro hdiv
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    have : 2 ≤ p := hp.two_le
    omega
  have hprod : (a : ZMod p) * b = (c : ZMod p) * d := by
    apply mul_left_cancel₀ htwo_ne
    simpa [mul_assoc, mul_left_comm, mul_comm] using htwo_mul
  have hfactor : ((c : ZMod p) - a) * ((c : ZMod p) - b) = 0 := by
    calc
      ((c : ZMod p) - a) * (c - b)
          = (c : ZMod p) ^ 2 - ((a : ZMod p) + b) * c + a * b := by ring
      _ = (c : ZMod p) ^ 2 - ((c : ZMod p) + d) * c + c * d := by rw [hsumZ, hprod]
      _ = 0 := by ring
  have hc_eq : (c : ZMod p) = a ∨ (c : ZMod p) = b := by
    rcases mul_eq_zero.mp hfactor with hca | hcb
    · left
      exact sub_eq_zero.mp hca
    · right
      exact sub_eq_zero.mp hcb
  have lift {x y : ℕ} (hx : x < p) (hy : y < p) (hxy : (x : ZMod p) = y) : x = y := by
    have hmod : x % p = y % p := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
  rcases hc_eq with hca | hcb
  · have hac : a = c := lift ha_lt hc_lt hca.symm
    have hbd : b = d := by omega
    left
    subst hac
    subst hbd
    exact ⟨rfl, rfl⟩
  · have hab : b = c := lift hb_lt hc_lt hcb.symm
    have had : a = d := by omega
    right
    subst hab
    subst had
    exact ⟨rfl, rfl⟩

def mark (p t a : ℕ) : ℕ := 2 * p * a + (a * a) % p + t

def ruler (p t : ℕ) : Finset ℕ := (Finset.range p).image (mark p t)

lemma mark_gap {p a b t : ℕ} (hp : 0 < p) (h : a < b) :
    mark p t a + p ≤ mark p t b := by
  have hmul := Nat.mul_le_mul_left (2 * p) h
  have hmod := Nat.mod_lt (a * a) hp
  unfold mark
  simp only [Nat.mul_succ] at hmul
  omega

lemma ruler_card {p t : ℕ} (hp : 0 < p) : (ruler p t).card = p := by
  unfold ruler
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a _ b _ he
  rcases lt_trichotomy a b with h | h | h
  · have := mark_gap (t := t) hp h
    omega
  · exact h
  · have := mark_gap (t := t) hp h
    omega

lemma ruler_sidon {p t : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    IsSidon (ruler p t : Set ℕ) := by
  have h := bose_sidon (t := t) (k := p - 1) hp (by omega) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ p by omega)] at h
  exact h

noncomputable def primeAt (n : ℕ) : ℕ :=
  (Nat.bertrand (2 ^ n) (by positivity)).choose

lemma primeAt_spec (n : ℕ) :
    (primeAt n).Prime ∧ 2 ^ n < primeAt n ∧ primeAt n ≤ 2 * 2 ^ n :=
  (Nat.bertrand (2 ^ n) (by positivity)).choose_spec

noncomputable def blocks (j : ℕ) : Finset ℕ :=
  if j < 6 then ∅ else ruler (primeAt (j / 2 - 2)) (2 ^ j)

lemma scale_bounds (j : ℕ) (hj : 6 ≤ j) :
    8 * (2 ^ (j / 2 - 2)) ^ 2 ≤ 2 ^ j ∧
    2 ^ j ≤ 32 * (2 ^ (j / 2 - 2)) ^ 2 := by
  constructor
  · calc
      8 * (2 ^ (j / 2 - 2)) ^ 2 = (2 : ℕ) ^ (3 + (j / 2 - 2) * 2) := by
        rw [pow_add, pow_mul]
        norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      2 ^ j ≤ (2 : ℕ) ^ (5 + (j / 2 - 2) * 2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 32 * (2 ^ (j / 2 - 2)) ^ 2 := by
        rw [pow_add, pow_mul]
        norm_num

lemma blocks_spec :
    (∀ j, blocks j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1))) ∧
    (∀ j, IsSidon (blocks j : Set ℕ)) ∧
    ∀ j, 6 ≤ j → 2 ^ j ≤ (blocks j).card ^ 2 * (j + 1) ^ 2 := by
  have prime_gt (j : ℕ) (hj : 6 ≤ j) : 2 < primeAt (j / 2 - 2) := by
    have h := (primeAt_spec (j / 2 - 2)).2.1
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ j / 2 - 2 by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro j x hx
    by_cases hj : j < 6
    · simp [blocks, hj] at hx
    simp only [blocks, if_neg hj, ruler, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    let p := primeAt (j / 2 - 2)
    have hp := (primeAt_spec (j / 2 - 2)).2.2
    have hw := (scale_bounds j (by omega)).1
    have hs := Nat.mul_le_mul hp hp
    have hm : (a * a) % p < p := Nat.mod_lt _ (by have := prime_gt j (by omega); dsimp [p]; omega)
    have hmul : 2 * p * (a + 1) ≤ 2 * p * p := Nat.mul_le_mul_left _ ha
    rw [Finset.mem_Ico]
    change 2 ^ j ≤ 2 * p * a + (a * a) % p + 2 ^ j ∧
      2 * p * a + (a * a) % p + 2 ^ j < 2 ^ (j + 1)
    rw [pow_succ]
    change p * p ≤ _ at hs
    exact ⟨Nat.le_add_left _ _, by nlinarith⟩
  · intro j
    by_cases hj : j < 6
    · simp [blocks, hj, IsSidon]
    simpa [blocks, hj] using ruler_sidon (t := 2 ^ j) (primeAt_spec _).1 (prime_gt j (by omega))
  · intro j hj
    rw [blocks, if_neg (by omega), ruler_card (primeAt_spec _).1.pos]
    have hs := Nat.pow_le_pow_left (primeAt_spec (j / 2 - 2)).2.1.le 2
    have hpoly : 32 ≤ (j + 1) ^ 2 := by nlinarith
    exact (scale_bounds j hj).2.trans (by simpa [mul_comm] using Nat.mul_le_mul hpoly hs)

end DyadicRuler

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R1_H1_R1_H1_R1.H1 := by
  exact ⟨0, 6, DyadicRuler.blocks, DyadicRuler.blocks_spec⟩
