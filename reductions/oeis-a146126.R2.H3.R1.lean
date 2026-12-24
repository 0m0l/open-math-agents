import OMAReductions.R_oeis_a146126_R2

/-!
# Four-Pillar Reduction for `oeis-a146126.R2.H3`

Splits the `k_int ≤ 1` exact counts (`m = 2, ..., 15`) into four independent lemmas:
- `H1`: Exact counts for `m = 2, 3`.
- `H2`: Exact `k_int = 1` counts for `m = 4, ..., 15`, expressed in terms of the
  canonical top-edge interior positions `(3, j + 4)` and corner position `(3, 3)`.
- `H3`: Dihedral symmetry reduction for `k_int = 1` grids for all `m ≥ 4`.
- `H4`: Exact `k_int = 0` (empty interior core) counts for `m = 4, ..., 15`.
-/

namespace OMA.R_oeis_a146126_R2_H3_R1

open OMA.S_oeis_a146126

def H1 : Prop :=
  let V (m : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) : ℤ :=
    Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
      BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧ P x}
  V 2 (fun _ => True) = 9716 ∧ V 3 (fun _ => True) = 43136

def H2 : Prop :=
  let V (m : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) : ℤ :=
    Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
      BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧ P x}
  let ic (m : ℕ) (x : Fin (m + 4) → Fin (m + 4) → Bool) :=
    Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
      3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x p.1 p.2 = true
  ∀ i : Fin 12, let m : ℕ := i.val + 4
    4 * (∑ j : Fin (m - 4), V m (fun x => ic m x = {(⟨3, by omega⟩, ⟨j.val + 4, by omega⟩)})) +
    4 * V m (fun x => ic m x = {(⟨3, by omega⟩, ⟨3, by omega⟩)}) =
    ([8464, 18648, 34432, 57016, 87600, 127384,
      177568, 239352, 313936, 402520, 506304, 626488] : List ℤ).get (i.cast rfl)

def H3 : Prop :=
  let V (m : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) : ℤ :=
    Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
      BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧ P x}
  let ic (m : ℕ) (x : Fin (m + 4) → Fin (m + 4) → Bool) :=
    Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
      3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x p.1 p.2 = true
  ∀ m : ℕ, 4 ≤ m →
    V m (fun x => (ic m x).card = 1) =
      4 * (∑ j : Fin (m - 4), V m (fun x => ic m x = {(⟨3, by omega⟩, ⟨j.val + 4, by omega⟩)})) +
      4 * V m (fun x => ic m x = {(⟨3, by omega⟩, ⟨3, by omega⟩)})

def H4 : Prop :=
  let V (m : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) : ℤ :=
    Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
      BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧ P x}
  ∀ i : Fin 12, let m : ℕ := i.val + 4
    V m (fun x => (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
      3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x p.1 p.2 = true) = ∅) =
    ([110756, 247724, 484828, 862940, 1430228, 2242156,
      3361484, 4858268, 6809860, 9300908, 12423356, 16276444] : List ℤ).get (i.cast rfl)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a146126_R2.H3 := by
  classical
  rintro ⟨hm2, hm3⟩ hk1 hsym hk0 i
  dsimp only
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, by decide⟩ := Fin.ext hi0
    subst hi; dsimp only at hm2 ⊢
    trans (9716 : ℤ)
    · rw [← hm2]; norm_cast
      refine Nat.card_congr
        ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, trivial⟩,
         fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, fun h => absurd h (by omega)⟩,
         fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
    · rfl
  · by_cases hi1 : i.val = 1
    · have hi : i = ⟨1, by decide⟩ := Fin.ext hi1
      subst hi; dsimp only at hm3 ⊢
      trans (43136 : ℤ)
      · rw [← hm3]; norm_cast
        refine Nat.card_congr
          ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, trivial⟩,
           fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, fun h => absurd h (by omega)⟩,
           fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
      · rfl
    · have hi2 : 2 ≤ i.val := by omega
      let j : Fin 12 := ⟨i.val - 2, by omega⟩
      have hm_eq : i.val + 2 = j.val + 4 := by dsimp only [j]; omega
      have h0 := hk0 j
      have h1 := hk1 j
      have hs := hsym (j.val + 4) (by omega)
      dsimp only at h0 h1 hs
      rw [← hs] at h1
      have hsplit :
          (Nat.card {x : Fin (j.val + 4 + 4) → Fin (j.val + 4 + 4) → Bool //
            BlockSums (j.val + 4 + 2) 5 (fun r c => (x r c).toNat) ∧
            (∀ p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
            (Finset.univ.filter fun p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4) =>
              2 ≤ p.1.val ∧ p.1.val < j.val + 4 + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < j.val + 4 + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧
            (4 ≤ j.val + 4 → (Finset.univ.filter fun p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4) =>
              3 ≤ p.1.val ∧ p.1.val < j.val + 4 + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < j.val + 4 + 1 ∧ x p.1 p.2 = true).card ≤ 1)} : ℤ) =
          (Nat.card {x : Fin (j.val + 4 + 4) → Fin (j.val + 4 + 4) → Bool //
            BlockSums (j.val + 4 + 2) 5 (fun r c => (x r c).toNat) ∧
            (∀ p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
            (Finset.univ.filter fun p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4) =>
              2 ≤ p.1.val ∧ p.1.val < j.val + 4 + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < j.val + 4 + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧
            (Finset.univ.filter fun p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4) =>
              3 ≤ p.1.val ∧ p.1.val < j.val + 4 + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < j.val + 4 + 1 ∧ x p.1 p.2 = true) = ∅} : ℤ) +
          (Nat.card {x : Fin (j.val + 4 + 4) → Fin (j.val + 4 + 4) → Bool //
            BlockSums (j.val + 4 + 2) 5 (fun r c => (x r c).toNat) ∧
            (∀ p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
            (Finset.univ.filter fun p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4) =>
              2 ≤ p.1.val ∧ p.1.val < j.val + 4 + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < j.val + 4 + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧
            (Finset.univ.filter fun p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4) =>
              3 ≤ p.1.val ∧ p.1.val < j.val + 4 + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < j.val + 4 + 1 ∧ x p.1 p.2 = true).card = 1} : ℤ) := by
        norm_cast
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_sum]
        refine Fintype.card_congr
          ⟨fun x =>
            if hemp : (Finset.univ.filter fun p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4) =>
                3 ≤ p.1.val ∧ p.1.val < j.val + 4 + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < j.val + 4 + 1 ∧ x.1 p.1 p.2 = true) = ∅
            then Sum.inl ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, hemp⟩
            else Sum.inr ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, by
              have hle := x.2.2.2.2 (by omega)
              have hne : (Finset.univ.filter fun p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4) =>
                  3 ≤ p.1.val ∧ p.1.val < j.val + 4 + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < j.val + 4 + 1 ∧ x.1 p.1 p.2 = true).card ≠ 0 := by
                intro hc; exact hemp (Finset.card_eq_zero.mp hc)
              omega⟩,
           fun y => match y with
            | Sum.inl x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, fun _ => by rw [x.2.2.2.2]; simp⟩
            | Sum.inr x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, fun _ => by omega⟩,
           fun x => by dsimp only; split_ifs <;> rfl,
           fun y => by
             rcases y with x | x
             · dsimp only; rw [dif_pos x.2.2.2.2]
             · dsimp only; rw [dif_neg (by intro hemp; have := x.2.2.2.2; rw [hemp] at this; simp at this)]⟩
      have hcast :
          (Nat.card {x : Fin (i.val + 2 + 4) → Fin (i.val + 2 + 4) → Bool //
            BlockSums (i.val + 2 + 2) 5 (fun r c => (x r c).toNat) ∧
            (∀ p : Fin (i.val + 2 + 4) × Fin (i.val + 2 + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
            (Finset.univ.filter fun p : Fin (i.val + 2 + 4) × Fin (i.val + 2 + 4) =>
              2 ≤ p.1.val ∧ p.1.val < i.val + 2 + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < i.val + 2 + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧
            (4 ≤ i.val + 2 → (Finset.univ.filter fun p : Fin (i.val + 2 + 4) × Fin (i.val + 2 + 4) =>
              3 ≤ p.1.val ∧ p.1.val < i.val + 2 + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < i.val + 2 + 1 ∧ x p.1 p.2 = true).card ≤ 1)} : ℤ) =
          (Nat.card {x : Fin (j.val + 4 + 4) → Fin (j.val + 4 + 4) → Bool //
            BlockSums (j.val + 4 + 2) 5 (fun r c => (x r c).toNat) ∧
            (∀ p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
            (Finset.univ.filter fun p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4) =>
              2 ≤ p.1.val ∧ p.1.val < j.val + 4 + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < j.val + 4 + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧
            (4 ≤ j.val + 4 → (Finset.univ.filter fun p : Fin (j.val + 4 + 4) × Fin (j.val + 4 + 4) =>
              3 ≤ p.1.val ∧ p.1.val < j.val + 4 + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < j.val + 4 + 1 ∧ x p.1 p.2 = true).card ≤ 1)} : ℤ) := by
        rw [hm_eq]
      rw [hcast, hsplit, h0, h1]
      have hlist : ∀ (i' : Fin 14) (hi' : 2 ≤ i'.val),
          ([110756, 247724, 484828, 862940, 1430228, 2242156,
            3361484, 4858268, 6809860, 9300908, 12423356, 16276444] : List ℤ).get ((⟨i'.val - 2, by omega⟩ : Fin 12).cast rfl) +
          ([8464, 18648, 34432, 57016, 87600, 127384,
            177568, 239352, 313936, 402520, 506304, 626488] : List ℤ).get ((⟨i'.val - 2, by omega⟩ : Fin 12).cast rfl) =
          ([9716, 43136, 119220, 266372, 519260, 919956, 1517828, 2369540,
            3539052, 5097620, 7123796, 9703428, 12929660, 16902932] : List ℤ).get (i'.cast rfl) := by
        intro i' hi'; fin_cases i' <;> dsimp only at hi' ⊢ <;> first | omega | norm_num
      exact hlist i hi2

end OMA.R_oeis_a146126_R2_H3_R1
