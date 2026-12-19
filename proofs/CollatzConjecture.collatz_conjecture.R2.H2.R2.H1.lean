import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2

namespace OMA.P_Collatz_R2_H2_R2_H1

open CollatzConjecture Function Nat Finset

private def stepAff (a b : ℕ) : ℕ × ℕ :=
  if b % 2 = 0 then (a / 2, b / 2) else (3 * a, 3 * b + 1)

private lemma collatzStep_aff {a b q : ℕ} (ha : a % 2 = 0) :
    collatzStep (a * q + b) = (stepAff a b).1 * q + (stepAff a b).2 := by
  have ha2 : a = 2 * (a / 2) := by omega
  have haq : a * q = 2 * ((a / 2) * q) := by calc a * q = (2 * (a / 2)) * q := by rw [← ha2]
    _ = 2 * ((a / 2) * q) := by ring
  unfold collatzStep stepAff
  by_cases hb : b % 2 = 0
  · rw [if_pos hb]
    have hev : Even (a * q + b) := by
      rw [even_iff, haq]; omega
    rw [if_pos hev, haq]
    dsimp only
    omega
  · rw [if_neg hb]
    have hnev : ¬ Even (a * q + b) := by
      rw [even_iff, haq]; omega
    rw [if_neg hnev]
    dsimp only
    ring

private def sim : ℕ → ℕ → ℕ → Bool × ℕ
  | _, _, 0 => (true, 0)
  | a, b, m + 1 =>
    let p := stepAff a b
    let res := sim p.1 p.2 m
    (decide (a % 2 = 0) && res.1, (if b % 2 = 0 then 1 else 0) + res.2)

private lemma sim_sound (q : ℕ) : ∀ (m a b : ℕ), (sim a b m).1 = true →
    ((range m).filter (fun i => collatzStep^[i] (a * q + b) % 2 = 0)).card = (sim a b m).2
  | 0, _, _, _ => by simp [sim]
  | m + 1, a, b, h => by
    simp only [sim, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨ha, hrest⟩ := h
    have ih := sim_sound q m (stepAff a b).1 (stepAff a b).2 hrest
    have hcard :
        ((range (m + 1)).filter (fun i => collatzStep^[i] (a * q + b) % 2 = 0)).card =
        (if (a * q + b) % 2 = 0 then 1 else 0) +
        ((range m).filter (fun i => collatzStep^[i] (collatzStep (a * q + b)) % 2 = 0)).card := by
      have hsplit : range (m + 1) = insert 0 ((range m).map ⟨succ, succ_injective⟩) := by
        ext x
        simp only [mem_range, mem_insert, mem_map, Embedding.coeFn_mk]
        cases x with
        | zero => simp
        | succ k => simp
      rw [hsplit, filter_insert]
      have h0not : (0 : ℕ) ∉ ((range m).map ⟨succ, succ_injective⟩).filter
          (fun i => collatzStep^[i] (a * q + b) % 2 = 0) := by
        simp
      have hmap : (((range m).map ⟨succ, succ_injective⟩).filter
          (fun i => collatzStep^[i] (a * q + b) % 2 = 0)).card =
          ((range m).filter (fun i => collatzStep^[i] (collatzStep (a * q + b)) % 2 = 0)).card := by
        rw [filter_map, card_map]
        congr 1
      by_cases h0 : (a * q + b) % 2 = 0
      · simp only [iterate_zero, id_eq, h0, ↓reduceIte, card_insert_of_notMem h0not, hmap]
        exact add_comm _ 1
      · simp only [iterate_zero, id_eq, h0, ↓reduceIte, hmap, zero_add]
    rw [hcard, collatzStep_aff ha, ih]
    have hmod : (a * q + b) % 2 = b % 2 := by
      have ha2 : a = 2 * (a / 2) := by omega
      have haq : a * q = 2 * ((a / 2) * q) := by
        calc a * q = (2 * (a / 2)) * q := by rw [← ha2]
          _ = 2 * ((a / 2) * q) := by ring
      rw [haq]; omega
    rw [hmod]

private def residues : List ℕ :=
  [7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219]

private def checkAll : Bool :=
  residues.all fun r =>
    (range 14).any fun m =>
      decide (1 ≤ m) && (sim 256 r m).1 && decide (27 * m ≤ 44 * (sim 256 r m).2)

private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_Collatz_R2_H2_R2_H1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2.H1 := by
  intro n hr
  have hchk := OMA.P_Collatz_R2_H2_R2_H1.checkAll_eq
  unfold OMA.P_Collatz_R2_H2_R2_H1.checkAll at hchk
  rw [all_eq_true] at hchk
  have h := hchk (n % 256) hr
  simp only [any_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_range] at h
  obtain ⟨m, hm14, ⟨hm1, hsim⟩, hlin⟩ := h
  refine ⟨m, hm1, by omega, ?_⟩
  have hdecomp : n = 256 * (n / 256) + n % 256 := (div_add_mod n 256).symm
  conv_rhs => rw [hdecomp]
  rw [OMA.P_Collatz_R2_H2_R2_H1.sim_sound (n / 256) m 256 (n % 256) hsim]
  exact hlin
