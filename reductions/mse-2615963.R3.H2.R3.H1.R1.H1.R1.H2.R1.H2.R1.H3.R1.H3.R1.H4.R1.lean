import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.Divisors

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1

open Finset

private def prefixes (m : ℕ) : ℕ → ℕ → ℕ → Finset ℕ → Finset (Finset ℕ)
  | 0, _, _, U => {U}
  | i + 1, left, last, U =>
    let a := ∏ t ∈ U, t
    let g := a * m - ∑ t ∈ U, a / t
    ((Ioc last ((left * a - 1) / g)).filter fun p =>
      p.Prime ∧ p % 12 = 11 ∧ a < p * g ∧ ∀ t ∈ U, ¬ t ∣ p - 1).biUnion
      (fun p => prefixes m i (left - 1) p (insert p U))

private theorem prefixTransfer
    (search : ℕ → ℕ → ℕ → ℕ → Finset ℕ → Finset (Finset ℕ))
    (m i left last : ℕ) (U T : Finset ℕ) (hT : T ∈ search m i left last U)
    (hzero : ∀ left last U, search m 0 left last U = {U})
    (hsucc : ∀ i left last U,
      search m (i + 1) left last U =
        let a := ∏ t ∈ U, t
        let g := a * m - ∑ t ∈ U, a / t
        ((Ioc last ((left * a - 1) / g)).filter fun p =>
          p.Prime ∧ p % 12 = 11 ∧ a < p * g ∧ ∀ t ∈ U, ¬ t ∣ p - 1).biUnion
          (fun p => search m i (left - 1) p (insert p U))) :
    T ∈ prefixes m i left last U := by
  have hEq : ∀ i left last U, search m i left last U = prefixes m i left last U := by
    intro i
    induction i with
    | zero => exact hzero
    | succ i ih =>
      intro left last U
      rw [hsucc, prefixes]
      simp only [ih]
  rw [← hEq]
  exact hT

def H1 : Prop :=
  ∀ a g z p q : ℕ, 0 < a → a ∣ z * g + 1 → p * q = z → p < q →
    let s := (z * g + 1) / a
    let delta := s ^ 2 - 4 * z
    delta.sqrt ^ 2 = delta →
    (s - delta.sqrt) / 2 = p → (s + delta.sqrt) / 2 = q →
    p * q * g + 1 = a * (p + q)

private def quotientSum (a g w : ℕ) : ℕ :=
  let A := a - g
  let D := g * g - w
  ((a * a - g) / w * D ^ 2 - A ^ 2 * (g * g + w)) / (A ^ 2 * g)

def H2 : Prop :=
  ∀ a g p q d e u v : ℕ,
    0 < g → 1 < p → p < q → 0 < d → d < a →
    p * g = a + d → q * g = a + e →
    d = (q - 1) * u → e = (p - 1) * v → d * e = a * a - g →
    let w := u * v
    let D := g * g - w
    let s := quotientSum a g w
    let delta := s ^ 2 - 4 * w
    g < a ∧ 0 < w ∧ w ∣ a * a - g ∧ w < g * g ∧
    u < v ∧ delta.sqrt ^ 2 = delta ∧
    (s - delta.sqrt) / 2 = u ∧ (s + delta.sqrt) / 2 = v ∧
    (a - g) * (g + u) / D + 1 = p ∧ (a - g) * (g + v) / D + 1 = q

private def quotientFloor (c : ℕ) : ℕ := if c % 3 = 0 then 34 else 16

def H3 : Prop :=
  ∀ a g p q t : ℕ, 1 < t → t ∣ a → p ≤ q →
    p * q * g + 1 = a * (p + q) →
    Nat.ModEq (t * (t - 1)) (p * q * (a / t)) 1 →
    ∃ x < t - 1, Nat.ModEq (t - 1) ((a + g) ^ 2) (x ^ 2 + 4 * a ^ 3)

-- A divisor of the fixed prefix defect determines both final quotients.
def H4 : Prop :=
  ∀ r k : ℕ, 0 < k →
    k ≤ (5 * Nat.log 2 ((Nat.log 2 (r - 2) + 4) / 76) + 4) / 12 + 1 →
    2 ^ (76 * 2 ^ (12 * (k - 1) / 5) - 4) < r - 1 →
    (r - 1) % 16 = (12 * k) % 16 →
    ∀ T ∈ prefixes (4 * k) (r - 3) (r - 1) 3 {3},
    let a := ∏ t ∈ T, t
    let g := a * (4 * k) - ∑ t ∈ T, a / t
    let floor := quotientFloor (k + (r - 1))
    (∀ t ∈ T, ∃ x < t - 1, Nat.ModEq (t - 1) ((a + g) ^ 2) (x ^ 2 + 4 * a ^ 3)) →
    ∀ F ∈ ((a * a - g) / 16).divisors, F % 9 = 1 →
    let W := 4 * F
    let D := g * g - W
    let s := quotientSum a g W
    let delta := s ^ 2 - 4 * W
    let u := (s - delta.sqrt) / 2
    let v := (s + delta.sqrt) / 2
    let p := (a - g) * (g + u) / D + 1
    let q := (a - g) * (g + v) / D + 1
    let d := p * g - a
    let e := q * g - a
    2 * floor < g → g < a → W < g * g → delta.sqrt ^ 2 = delta → u * v = W →
    u < v → u % 18 = 16 → v % 18 = 16 → floor ≤ u → floor ≤ v → 2 * u < g →
    floor * (q - 1) < a → 8 * (q - 1) ∣ a * a - g →
    0 < e → d < a → d % 12 = 4 → e % 12 = 4 →
    d * e = a * a - g → 3 ∈ T → T.card + 2 = r →
    p.Prime → q.Prime → (∀ t ∈ T, t < p) → p < q → p % 12 = 11 →
    d = (q - 1) * u → e = (p - 1) * v → p * q * g + 1 = a * (p + q) →
    (q * (p * a)) % 27 = (9 * (k + (r - 1)) + 3) % 27 →
    (∀ t ∈ T, Nat.ModEq (t * (t - 1)) (p * q * (a / t)) 1) →
    (∀ t ∈ T, Nat.ModEq (t - 1) (a * a * q * q + a) ((a + g) * q)) →
    (∀ t ∈ T, ¬ t ∣ p - 1 ∧ ¬ t ∣ q - 1) → ¬ p ∣ q - 1 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro hPair hQuotients hSquareFilter hSearch
  unfold OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4
  intro r k hk hkLimit hsize hmod16 T hT a g c b floor m bound w hw hRes hwBound
    j hj z s delta p q d e u v hg haDiv hSquare hpqEq hu18 hv18 huf hvf huG huDiv
    hqBound hqDiv he heDiv hd hdm hem hdDiv hthree hcard hp hq horder hpq hp12
    hdu hpe hmod27 hquad hforbid hforbidPair
  have hDpos : 0 < d := by omega
  have ha : 0 < a := by omega
  have hgpos : 0 < g := by omega
  have hpg : p * g = a + d := by
    have h : d = p * g - a := rfl
    omega
  have hqg : q * g = a + e := by
    have h : e = q * g - a := rfl
    omega
  have hev : e = (p - 1) * v := by
    change e = (p - 1) * (e / (p - 1))
    exact (Nat.mul_div_cancel' hpe).symm
  have hid : p * q * g + 1 = a * (p + q) :=
    hPair a g z p q ha haDiv hpqEq hpq hSquare rfl rfl
  have hprod : d * e = a * a - g := by
    have hh : d * e + g = a * a := by
      linear_combination g * hid - q * g * hpg + a * hpg - d * hqg
    omega
  obtain ⟨hga, hWpos, hWDvd, hWBound, huv, hDisc, hU, hV, hP, hQ⟩ :=
    hQuotients a g p q d e u v hgpos hp.one_lt hpq hDpos hd hpg hqg hdu hev hprod
  let F := (u / 2) * (v / 2)
  have huEven : u = 2 * (u / 2) := by omega
  have hvEven : v = 2 * (v / 2) := by omega
  have hWF : 4 * F = u * v := by
    dsimp only [F]
    conv_rhs => rw [huEven, hvEven]
    ring
  have hF9 : F % 9 = 1 := by
    have hu9 : (u / 2) % 9 = 8 := by omega
    have hv9 : (v / 2) % 9 = 8 := by omega
    change ((u / 2) * (v / 2)) % 9 = 1
    rw [Nat.mul_mod, hu9, hv9]
  have hpx : p - 1 = 2 * ((p - 1) / 2) := by
    have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hqy : q - 1 = 2 * ((q - 1) / 2) := by
    have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by have := hp.two_le; omega))
    omega
  let K := ((p - 1) / 2) * ((q - 1) / 2)
  have hK : (p - 1) * (q - 1) = 4 * K := by
    dsimp only [K]
    conv_lhs => rw [hpx, hqy]
    ring
  have hFProd : a * a - g = 16 * (F * K) := by
    rw [← hprod, hdu, hev]
    calc
      (q - 1) * u * ((p - 1) * v) = (u * v) * ((p - 1) * (q - 1)) := by ring
      _ = 16 * (F * K) := by rw [← hWF, hK]; ring
  have hFDiv : (a * a - g) / 16 = F * K := by
    rw [hFProd, Nat.mul_div_cancel_left _ (by decide : 0 < 16)]
  have hFT : F ∈ ((a * a - g) / 16).divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨⟨K, hFDiv⟩, ?_⟩
    intro hz
    have hz' : F * K = 0 := hFDiv.symm.trans hz
    have hn : a * a - g ≠ 0 := by
      rw [← hprod]
      exact Nat.mul_ne_zero hDpos.ne' he.ne'
    exact hn (by rw [hFProd, hz', mul_zero])
  have hT' : T ∈ prefixes (4 * k) (r - 3) (r - 1) 3 {3} :=
    prefixTransfer _ _ _ _ _ _ _ hT (by intros; rfl) (by intros; rfl)
  have hzmod : ∀ t ∈ T, Nat.ModEq (t * (t - 1)) (p * q * (a / t)) 1 := by
    intro t ht
    change (∀ t ∈ T, Nat.ModEq (t * (t - 1)) (w * (a / t)) 1) ∧ _ at hRes
    have hm : t * (t - 1) ∣ m := by
      change t * (t - 1) ∣ Nat.lcm 9 (T.lcm fun t => t * (t - 1))
      exact (Finset.dvd_lcm ht).trans (Nat.dvd_lcm_right _ _)
    have hz : Nat.ModEq (t * (t - 1)) (m * j) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm _)
    rw [hpqEq]
    change Nat.ModEq (t * (t - 1)) ((w + m * j) * (a / t)) 1
    exact ((by simpa only [add_zero] using hz.add_left w :
      Nat.ModEq (t * (t - 1)) (w + m * j) w).mul_right _).trans (hRes.1 t ht)
  have hFilter : ∀ t ∈ T, ∃ x < t - 1,
      Nat.ModEq (t - 1) ((a + g) ^ 2) (x ^ 2 + 4 * a ^ 3) := by
    intro t ht
    have htd : t ∣ a := dvd_prod_of_mem id ht
    have htpos : 0 < t := Nat.pos_of_dvd_of_pos htd ha
    have htne : t ≠ 1 := by
      rintro rfl
      exact (hforbid 1 ht).1 (one_dvd _)
    exact hSquareFilter a g p q t (by omega) htd hpq.le hid (hzmod t ht)
  have hf := hSearch r k hk hkLimit hsize hmod16 T hT' hFilter F hFT hF9
  dsimp only at hf hDisc hU hV hP hQ
  change (2 * floor < g → _) at hf
  rw [hWF, hU, hV, hP, hQ] at hf
  exact hf hg hga hWBound hDisc rfl huv hu18 hv18 huf hvf huG hqBound hqDiv he hd hdm hem
    hprod hthree hcard hp hq horder hpq hp12 hdu hev hid hmod27 hzmod hquad hforbid hforbidPair

end OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
