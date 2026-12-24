import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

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

private def modulus(T : Finset ℕ) : ℕ := Nat.lcm 9 (T.lcm fun t => t * (t - 1))

private def residueOK (T : Finset ℕ) (a b w : ℕ) : Prop :=
  (∀ t ∈ T, Nat.ModEq (t * (t - 1)) (w * (a / t)) 1) ∧
    Nat.ModEq 9 (w * (a / 3)) b

private def productLower (a g : ℕ) : ℕ :=
  max ((a / g + 1) * (a / g + 2)) ((4 * a * a - 2 * g) ⌈/⌉ (g * g))

private def quotientFloor (c : ℕ) : ℕ := if c % 3 = 0 then 34 else 16

private def productBound (a g c : ℕ) : ℕ :=
  let pMax := (2 * a - 1) / g
  let qMax := (a - 1) / c + 1
  min (pMax * qMax) ((a * (pMax + qMax) - 1) / g)

def H1 : Prop :=
  ∀ (T : Finset ℕ) (z b : ℕ), let a := ∏ t ∈ T, t
    0 < a → 1 < z → 3 ∈ T → (∀ t ∈ T, t * (t - 1) ∣ z * (a / t) - 1) →
    Nat.ModEq 9 (z * (a / 3)) b →
    0 < modulus T ∧ ∃ w, w < modulus T ∧ residueOK T a b w ∧
      (∀ v < modulus T, residueOK T a b v → v = w) ∧
      z = w + modulus T * (z / modulus T)

def H2 : Prop :=
  ∀ a g p q d e c : ℕ, 0 < g → 0 < c → p < q → 0 < d → d < a → c * (q - 1) < a →
    p * g = a + d → q * g = a + e → p * e + 1 = a * q →
    let z := p * q
    let s := (z * g + 1) / a
    let delta := s ^ 2 - 4 * z
    productLower a g ≤ z ∧ z ≤ productBound a g c ∧ a ∣ z * g + 1 ∧
      delta.sqrt ^ 2 = delta ∧
      (s - delta.sqrt) / 2 = p ∧ (s + delta.sqrt) / 2 = q

def H3 : Prop :=
  ∀ a p q u c : ℕ, 3 ∣ a → 0 < q → u % 6 = 4 →
    q * (q - 1) * u + 1 = a * p → Nat.ModEq 27 (q * (p * a)) (9 * c + 3) →
    u % 18 = 16 ∧ quotientFloor c ≤ u

theorem otherCofactor {a g p q d e : ℕ}
    (hpg : p * g = a + d) (hqg : q * g = a + e) (hpe : p * e + 1 = a * q) :
    q * d + 1 = a * p := by
  have hlin : q * (a + d) = p * (a + e) := by
    rw [← hpg, ← hqg]
    ring
  rw [mul_add, mul_add] at hlin
  have hh : q * a = p * e + 1 := (mul_comm q a).trans hpe.symm
  have hm : p * a = a * p := mul_comm _ _
  omega

-- Enumerate one residue class for the product of the last two primes.
def H4 : Prop :=
  ∀ r k : ℕ, 0 < k →
    k ≤ (5 * Nat.log 2 ((Nat.log 2 (r - 2) + 4) / 76) + 4) / 12 + 1 →
    2 ^ (76 * 2 ^ (12 * (k - 1) / 5) - 4) < r - 1 →
    (r - 1) % 16 = (12 * k) % 16 →
    ∀ T : Finset ℕ,
    T ∈ prefixes (4 * k) (r - 3) (r - 1) 3 {3} →
    let a := ∏ t ∈ T, t
    let g := a * (4 * k) - ∑ t ∈ T, a / t
    let c := k + (r - 1)
    let b := 3 * c + 1
    let floor := quotientFloor c
    let m := modulus T
    let bound := productBound a g floor
    ∀ w : ℕ, w < m → residueOK T a b w → w ≤ bound →
    ∀ j ∈ Icc ((productLower a g - w) ⌈/⌉ m) ((bound - w) / m),
    let z := w + m * j
    let s := (z * g + 1) / a
    let delta := s ^ 2 - 4 * z
    let p := (s - delta.sqrt) / 2
    let q := (s + delta.sqrt) / 2
    let d := p * g - a
    let e := q * g - a
    let u := d / (q - 1)
    let v := e / (p - 1)
    2 * floor < g → a ∣ z * g + 1 → delta.sqrt ^ 2 = delta → p * q = z →
    u % 18 = 16 → v % 18 = 16 → floor ≤ u → floor ≤ v → 2 * u < g → u ∣ a * a - g →
    floor * (q - 1) < a → 8 * (q - 1) ∣ a * a - g →
    0 < e → e ∣ a * q - 1 → d < a → d % 12 = 4 → e % 12 = 4 →
    d ∣ a * a - g → 3 ∈ T → T.card + 2 = r →
    p.Prime → q.Prime → (∀ t ∈ T, t < p) → p < q → p % 12 = 11 →
    d = (q - 1) * u → (p - 1) ∣ e →
    (q * (p * a)) % 27 = (9 * (k + (r - 1)) + 3) % 27 →
    (∀ t ∈ T, Nat.ModEq (t - 1) (a * a * q * q + a) ((a + g) * q)) →
    (∀ t ∈ T, ¬ t ∣ p - 1 ∧ ¬ t ∣ q - 1) → ¬ p ∣ q - 1 → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro hResidue hRecover hQuotient hSearch
  unfold OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3
  intro r k hk hkLimit hSize hCard16 T hT a g i u disc q e p d hg huBound huDiv _ _ hqDiv he heDiv hd hd12 he12 hdDiv hThree hCard
    hp hq hOrder hpq hp12 hdEq heSmall hMod27 hQuad hStrong hForbid hForbidPair
  have ha : 0 < a := by omega
  have hdpos : 0 < d := by omega
  have hpG : p * g = a + d := by
    have h : d = p * g - a := rfl
    omega
  have hqG : q * g = a + e := by
    have h : e = q * g - a := rfl
    omega
  have hpe : p * e + 1 = a * q := by
    have h := Nat.div_mul_cancel heDiv
    change p * e = a * q - 1 at h
    have hpos := Nat.mul_pos ha hq.pos
    omega
  have hz : 1 < p * q := by
    have h : p * 1 ≤ p * q := Nat.mul_le_mul_left p hq.pos
    rw [mul_one] at h
    exact hp.one_lt.trans_le h
  have hA3 : 3 ∣ a := dvd_prod_of_mem id hThree
  have hU6 : u % 6 = 4 := by dsimp [u]; omega
  let c := k + (r - 1)
  let floor := quotientFloor c
  have hN27 : Nat.ModEq 27 (q * (p * a)) (9 * c + 3) := hMod27
  have hUCof : q * (q - 1) * u + 1 = a * p := by
    rw [mul_assoc, ← hdEq]
    exact otherCofactor hpG hqG hpe
  have ⟨hU18, hUFloor⟩ := hQuotient a p q u c hA3 hq.pos hU6 hUCof hN27
  have hgLower : 2 * floor < g := by omega
  have hFloorPos : 0 < floor := by
    dsimp [floor, quotientFloor]
    split <;> decide
  have hqBound : floor * (q - 1) < a := by
    have hh : (q - 1) * floor ≤ d := by
      rw [hdEq]
      exact Nat.mul_le_mul_left _ hUFloor
    rw [mul_comm]
    exact hh.trans_lt hd
  obtain ⟨v, hv⟩ := heSmall
  have hV6 : v % 6 = 4 := by
    have hvMod := Nat.mul_mod (p - 1) v 12
    have hpMinus : (p - 1) % 12 = 10 := by
      have hh := Nat.add_mod (p - 1) 1 12
      rw [Nat.sub_add_cancel hp.pos, hp12] at hh
      have hlt := Nat.mod_lt (p - 1) (by decide : 0 < 12)
      omega
    rw [← hv, he12, hpMinus] at hvMod
    omega
  have hVCof : p * (p - 1) * v + 1 = a * q := by
    rw [mul_assoc, ← hv]
    exact hpe
  have hN27' : Nat.ModEq 27 (p * (q * a)) (9 * c + 3) := by
    rw [mul_left_comm p q a]
    exact hN27
  have ⟨hV18, hVFloor⟩ := hQuotient a q p v c hA3 hp.pos hV6 hVCof hN27'
  let b := 3 * c + 1
  have hZ9 : Nat.ModEq 9 (p * q * (a / 3)) b := by
    apply Nat.ModEq.mul_right_cancel' (by decide : 3 ≠ 0)
    have hL : p * q * (a / 3) * 3 = q * (p * a) := by
      rw [mul_assoc, Nat.div_mul_cancel hA3]
      ring
    have hR : b * 3 = 9 * (k + (r - 1)) + 3 := by dsimp [b]; ring
    rw [hL, hR]
    exact hMod27
  obtain ⟨hm, w, hw, hwResidue, _, hProduct⟩ := hResidue T (p * q) b ha hz hThree hStrong hZ9
  obtain ⟨hLower, hbound, haDiv, hSquare, hpRecover, hqRecover⟩ :=
    hRecover a g p q d e floor hg hFloorPos hpq hdpos hd hqBound hpG hqG hpe
  have hwBound : w ≤ productBound a g floor := by omega
  have hIdx : p * q / modulus T ∈
      Icc ((productLower a g - w) ⌈/⌉ modulus T) ((productBound a g floor - w) / modulus T) := by
    apply mem_Icc.mpr
    constructor
    · apply (ceilDiv_le_iff_le_mul hm).mpr
      omega
    · apply (Nat.le_div_iff_mul_le hm).mpr
      rw [mul_comm]
      omega
  have huRecover : d / (q - 1) = u := by
    rw [hdEq, Nat.mul_div_cancel_left _ (by omega : 0 < q - 1)]
  have hvRecover : e / (p - 1) = v := by
    rw [hv, Nat.mul_div_cancel_left _ (by omega : 0 < p - 1)]
  have hPrefix : T ∈ prefixes (4 * k) (r - 3) (r - 1) 3 {3} :=
    prefixTransfer _ _ _ _ _ _ _ hT (by intros; rfl) (by intros; rfl)
  have hf := hSearch r k hk hkLimit hSize hCard16 T hPrefix w hw hwResidue hwBound
    (p * q / modulus T) hIdx
  dsimp only at hf
  change (2 * floor < g → _) at hf
  rw [← hProduct, hpRecover, hqRecover] at hf
  change _ → _ → _ → _ → (d / (q - 1)) % 18 = 16 →
    (e / (p - 1)) % 18 = 16 → _ at hf
  rw [huRecover, hvRecover] at hf
  exact hf hgLower haDiv hSquare rfl hU18 hV18 hUFloor hVFloor huBound huDiv hqBound hqDiv he heDiv
    hd hd12 he12 hdDiv hThree hCard hp hq hOrder hpq hp12 hdEq ⟨v, hv⟩ hMod27
    hQuad hForbid hForbidPair

end OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
