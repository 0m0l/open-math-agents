import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Finset
open OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1
  (prefixes_zero prefixes_succ multiplierLimit_eq)

private def candidatePrefixes (m : ℕ) : ℕ → ℕ → ℕ → Finset ℕ → Finset (Finset ℕ)
  | 0, _, _, U => {U}
  | i + 1, left, last, U =>
    let a := ∏ t ∈ U, t
    let g := a * m - ∑ t ∈ U, a / t
    ((Ioc last ((left * a - 1) / g)).filter fun p =>
      p.Prime ∧ p % 12 = 11 ∧ a < p * g ∧ ∀ t ∈ U, ¬ t ∣ p - 1).biUnion
      (fun p => candidatePrefixes m i (left - 1) p (insert p U))

-- The public equations characterize the prefix search in the parent reduction.
private theorem candidatePrefixes_eq
    (search : ℕ → ℕ → ℕ → ℕ → Finset ℕ → Finset (Finset ℕ))
    (hzero : ∀ m left last U, search m 0 left last U = {U})
    (hsucc : ∀ m i left last U,
      search m (i + 1) left last U =
        let a := ∏ t ∈ U, t
        let g := a * m - ∑ t ∈ U, a / t
        ((Ioc last ((left * a - 1) / g)).filter fun p =>
          p.Prime ∧ p % 12 = 11 ∧ a < p * g ∧ ∀ t ∈ U, ¬ t ∣ p - 1).biUnion
          (fun p => search m i (left - 1) p (insert p U)))
    (m i left last : ℕ) (U : Finset ℕ) :
    search m i left last U = candidatePrefixes m i left last U := by
  induction i generalizing left last U with
  | zero => exact hzero m left last U
  | succ i ih =>
    rw [hsucc, candidatePrefixes]
    simp only [ih]

def H1 : Prop :=
  ∀ a d e g p q : ℕ,
    d < a → d % 12 = 4 → e % 12 = 4 → q % 12 = 11 →
    d * e = a * a - g → p * g = a + d → q * g = a + e → (q - 1) ∣ d →
    0 < g → 1 < p → p < q →
    ∃ u : ℕ, d = (q - 1) * u ∧ u % 6 = 4 ∧ 2 * u < g ∧ u ∣ a * a - g ∧
      4 * (q - 1) < a ∧ 8 * (q - 1) ∣ a * a - g ∧ a * q - 1 = p * e ∧
      let disc := (a - g) ^ 2 + 4 * g * ((a * a - g) / u)
      disc.sqrt ^ 2 = disc ∧ (a - g + disc.sqrt) / (2 * g) + 1 = q

-- A quadratic congruence in the larger prime uses only prefix data.
def H2 : Prop :=
  ∀ a g p q e t : ℕ, 0 < a → 0 < p → 0 < q → t ∣ a →
    t * (t - 1) ∣ p * q * (a / t) - 1 →
    q * g = a + e → a * q - 1 = p * e →
    Nat.ModEq (t - 1) (a * a * q * q + a) ((a + g) * q)

-- Enumerate the small quotient d / (q - 1) and recover q from its discriminant.
def H3 : Prop :=
  ∀ r k : ℕ, 0 < k →
    k ≤ (5 * Nat.log 2 ((Nat.log 2 (r - 2) + 4) / 76) + 4) / 12 + 1 →
    2 ^ (76 * 2 ^ (12 * (k - 1) / 5) - 4) < r - 1 →
    (r - 1) % 16 = (12 * k) % 16 →
    ∀ T ∈ candidatePrefixes (4 * k) (r - 3) (r - 1) 3 {3},
    let a := ∏ t ∈ T, t
    let g := a * (4 * k) - ∑ t ∈ T, a / t
    ∀ i : Fin (g / 12 + 1),
    let u := 6 * i.val + 4
    let disc := (a - g) ^ 2 + 4 * g * ((a * a - g) / u)
    let q := (a - g + disc.sqrt) / (2 * g) + 1
    let e := q * g - a
    let p := (a * q - 1) / e
    let d := p * g - a
    0 < g → 2 * u < g → u ∣ a * a - g →
    disc.sqrt ^ 2 = disc →
    4 * (q - 1) < a → 8 * (q - 1) ∣ a * a - g →
    0 < e → e ∣ a * q - 1 → d < a → d % 12 = 4 → e % 12 = 4 →
    d ∣ a * a - g → 3 ∈ T → T.card + 2 = r →
    p.Prime → q.Prime → (∀ t ∈ T, t < p) → p < q → p % 12 = 11 →
    d = (q - 1) * u → (p - 1) ∣ e →
    (q * (p * a)) % 27 = (9 * (k + (r - 1)) + 3) % 27 →
    (∀ t ∈ T, Nat.ModEq (t - 1) (a * a * q * q + a) ((a + g) * q)) →
    (∀ t ∈ T, t * (t - 1) ∣ p * q * (a / t) - 1) →
    (∀ t ∈ T, ¬ t ∣ p - 1 ∧ ¬ t ∣ q - 1) → ¬ p ∣ q - 1 → False

theorem main : H1 → H2 → H3 →
    OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1.H3
  dsimp only
  intro hpair hmod hsearch r k hk hsize hcard16 T hT
  let a := ∏ t ∈ T, t
  intro j
  let d := 12 * j.val + 4
  let g := a * (4 * k.val) - ∑ t ∈ T, a / t
  let e := (a * a - g) / d
  let p := (a + d) / g
  let q := (a + e) / g
  intro hg hda hdvd he12 hgd hge hthree hcard hp hq hlt hpq hp12 hq12 hqd hpe
    hmod27 hstrong hforbid hforbidpq
  change 0 < g at hg
  change d < a at hda
  change d ∣ a * a - g at hdvd
  change e % 12 = 4 at he12
  change g ∣ a + d at hgd
  change g ∣ a + e at hge
  change q % 12 = 11 at hq12
  change (q - 1) ∣ d at hqd
  have hd12 : d % 12 = 4 := by dsimp [d]; omega
  have hde : d * e = a * a - g := Nat.mul_div_cancel' hdvd
  have hpg : p * g = a + d := Nat.div_mul_cancel hgd
  have hqg : q * g = a + e := Nat.div_mul_cancel hge
  obtain ⟨u, hu, hu6, hub, huDiv, hqBound, hqDiv, hrec, hsq, hqRecover⟩ :=
    hpair a d e g p q hda hd12 he12 hq12 hde hpg hqg hqd hg hp.one_lt hpq
  have ha : 0 < a := by omega
  have he : 0 < e := Nat.pos_of_ne_zero fun hz => by simp [hz] at he12
  have hpDvd : e ∣ a * q - 1 := ⟨p, by rw [hrec, mul_comm]⟩
  have huValue : 6 * (u / 6) + 4 = u := by omega
  have hi : u / 6 < g / 12 + 1 := by omega
  have hklimit : k.val ≤ (5 * Nat.log 2 ((Nat.log 2 (r - 2) + 4) / 76) + 4) / 12 + 1 := by
    rw [← multiplierLimit_eq]
    exact Nat.le_of_lt_succ k.isLt
  have hT' : T ∈ candidatePrefixes (4 * k.val) (r - 3) (r - 1) 3 {3} := by
    rw [← candidatePrefixes_eq _ prefixes_zero prefixes_succ]
    exact hT
  have hquadratic : ∀ t ∈ T, Nat.ModEq (t - 1) (a * a * q * q + a) ((a + g) * q) := by
    intro t ht
    exact hmod a g p q e t ha hp.pos hq.pos (dvd_prod_of_mem id ht)
      (hstrong t ht) hqg hrec
  have hcheck := hsearch r k.val hk hklimit hsize hcard16 T hT' ⟨u / 6, hi⟩
  dsimp only at hcheck
  change (0 < g → _) at hcheck
  rw [huValue, hqRecover, show q * g - a = e by omega,
    show (a * q - 1) / e = p by rw [hrec, Nat.mul_div_cancel _ he],
    show p * g - a = d by omega] at hcheck
  exact hcheck hg hub huDiv hsq hqBound hqDiv he hpDvd hda hd12 he12 hdvd hthree hcard
    hp hq hlt hpq hp12 hu hpe hmod27 hquadratic hstrong hforbid hforbidpq

end OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
