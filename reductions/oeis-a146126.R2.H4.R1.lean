import OMAReductions.R_oeis_a146126_R2

/-!
# Three-Pillar Reduction for `oeis-a146126.R2.H4`

Splits the `k_int ≥ 2` exact counts (`m = 4, ..., 15`) into three independent lemmas:
- `H1`: Exact DP count of the plain-border domino (`k_int = 2a`) and tromino
  (`k_int = 3`) contributions for `m = 4, ..., 15`.
- `H2`: Exact DP count of the two-row hit (`k_int = 2b`) contribution for
  `m = 4, ..., 15`.
- `H3`: Combinatorial grid-bijection reduction for `k_int ≥ 2` grids for all `m ≥ 4`.
-/

namespace OMA.R_oeis_a146126_R2_H4_R1

open OMA.S_oeis_a146126

def H1 : Prop :=
  let G (m k s : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) : ℤ :=
    Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
      BlockSums (m + 2) k (fun r c => (x r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ s ∧ P x}
  ∀ i : Fin 12, let m : ℕ := i.val + 4
    (2 * (m - 2 : ℤ) * (m - 3)) * G m 3 1 (fun x =>
      ∀ r c : Fin (m + 4), 3 ≤ r.val → r.val < m + 1 → 3 ≤ c.val → c.val < m + 1 → x r c = false) +
    (2 * (m - 2 : ℤ) * (m - 4) + 4 * (m - 3 : ℤ) ^ 2) * G m 2 0 (fun _ => True) =
    ([3328, 16604, 48016, 108316, 210656, 370588,
      606064, 937436, 1387456, 1981276, 2746448, 3712924] : List ℤ).get (i.cast rfl)

def H2 : Prop :=
  let G (m : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) : ℤ :=
    Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
      BlockSums (m + 2) 2 (fun r c => (x r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 0 ∧ P x}
  ∀ i : Fin 12, let m : ℕ := i.val + 4
    4 * (2 * (G m (fun x => x ⟨1, by omega⟩ ⟨3, by omega⟩ = false) +
              G m (fun x => x ⟨1, by omega⟩ ⟨m, by omega⟩ = false)) +
      3 * ∑ j : Fin (m - 4), G m (fun x => x ⟨1, by omega⟩ ⟨j.val + 4, by omega⟩ = false)) =
    ([1888, 4956, 9920, 17212, 27264, 40508,
      57376, 78300, 103712, 134044, 169728, 211196] : List ℤ).get (i.cast rfl)

def H3 : Prop :=
  let G (m k s : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) : ℤ :=
    Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
      BlockSums (m + 2) k (fun r c => (x r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ s ∧ P x}
  ∀ m : ℕ, 4 ≤ m →
    G m 5 3 (fun x => 2 ≤ (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
      3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x p.1 p.2 = true).card) =
      (2 * (m - 2 : ℤ) * (m - 3)) * G m 3 1 (fun x =>
        ∀ r c : Fin (m + 4), 3 ≤ r.val → r.val < m + 1 → 3 ≤ c.val → c.val < m + 1 → x r c = false) +
      4 * (2 * (G m 2 0 (fun x => x ⟨1, by omega⟩ ⟨3, by omega⟩ = false) +
                G m 2 0 (fun x => x ⟨1, by omega⟩ ⟨m, by omega⟩ = false)) +
        3 * ∑ j : Fin (m - 4), G m 2 0 (fun x => x ⟨1, by omega⟩ ⟨j.val + 4, by omega⟩ = false)) +
      (2 * (m - 2 : ℤ) * (m - 4) + 4 * (m - 3 : ℤ) ^ 2) * G m 2 0 (fun _ => True)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a146126_R2.H4 := by
  intro h1 h2 h3 i
  have ha := h1 i
  have hb := h2 i
  have hc := h3 (i.val + 4) (by omega)
  dsimp only at ha hb hc ⊢
  rw [hc]
  have hrearr : ∀ x y z : ℤ, x + y + z = (x + z) + y := fun _ _ _ => by ring
  rw [hrearr, ha, hb]
  rcases i with ⟨iv, hiv⟩
  interval_cases iv <;> norm_num

end OMA.R_oeis_a146126_R2_H4_R1
