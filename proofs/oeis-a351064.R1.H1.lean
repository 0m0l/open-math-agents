import OMAReductions.R_oeis_a351064_R1
import Mathlib

open OMA.S_oeis_a351064

def mk (a2 a3 a4 a5 a6 : ℕ) (e : ℕ) : ℕ :=
  if e = 2 then a2 else if e = 3 then a3 else if e = 4 then a4 else
    if e = 5 then a5 else if e = 6 then a6 else 0

abbrev RR (n m : ℕ) : Prop :=
  ∃ a2 < 9, ∃ a3 < 5, ∃ a4 < 3, ∃ a5 < 3, ∃ a6 < 3,
    ((Finset.Icc 2 6).filter (fun e => mk a2 a3 a4 a5 a6 e ≠ 0)).card ≤ m ∧
    a2 ^ 2 + a3 ^ 3 + a4 ^ 4 + a5 ^ 5 + a6 ^ 6 +
      (m - ((Finset.Icc 2 6).filter (fun e => mk a2 a3 a4 a5 a6 e ≠ 0)).card) = n

lemma sumIcc (a2 a3 a4 a5 a6 : ℕ) :
    ∑ e ∈ Finset.Icc 2 6, mk a2 a3 a4 a5 a6 e ^ e = a2 ^ 2 + a3 ^ 3 + a4 ^ 4 + a5 ^ 5 + a6 ^ 6 := by
  rw [show Finset.Icc 2 6 = {2, 3, 4, 5, 6} from by decide]
  simp [mk, Finset.sum_insert]
  ring

lemma fwd {n m : ℕ} (hn : n ≤ 71) (h : HasRepresentation n m) : RR n m := by
  classical
  obtain ⟨E, base, hcard, hb, hsum⟩ := h
  have hle : ∀ e ∈ E, base e ^ e ≤ n := fun e he => hsum ▸
    Finset.single_le_sum (f := fun e => base e ^ e) (fun _ _ => Nat.zero_le _) he
  have hlt : ∀ k e, e ∈ E → 71 < k ^ e → base e < k := by
    intro k e he hk
    by_contra hh
    push_neg at hh
    have := Nat.pow_le_pow_left hh e
    have := hle e he
    omega
  have hbig : ∀ e ∈ E, 6 < e → base e = 1 := by
    intro e he h6
    have h2 : 128 ≤ 2 ^ e := by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h6
    have := hlt 2 e he (lt_of_lt_of_le (by norm_num) h2)
    have := (hb e he).2
    omega
  obtain ⟨AE, hAE⟩ : ∃ AE : ℕ → ℕ, ∀ e, AE e = if e ∈ E then base e else 0 := ⟨_, fun _ => rfl⟩
  have hAEb : ∀ k e, 71 < k ^ e → AE e < k := by
    intro k e hk
    rw [hAE]
    split_ifs with he
    · exact hlt k e he hk
    · have : 71 < k ^ e := hk
      have : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          have : 0 ^ e = 0 ∨ e = 0 := by
            rcases Nat.eq_zero_or_pos e with h | h
            · right; exact h
            · left; exact zero_pow (by omega)
          rcases this with h | h <;> simp_all
        · exact h0
      exact this
  have hmk : ∀ e, 2 ≤ e → e ≤ 6 → mk (AE 2) (AE 3) (AE 4) (AE 5) (AE 6) e = AE e := by
    intro e h1 h2
    interval_cases e <;> simp [mk]
  have hE6 : E.filter (· ≤ 6) = (Finset.Icc 2 6).filter (fun e => e ∈ E) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨he, h6⟩; exact ⟨⟨(hb e he).1, h6⟩, he⟩
    · rintro ⟨⟨_, h6⟩, he⟩; exact ⟨he, h6⟩
  have hF : (Finset.Icc 2 6).filter (fun e => mk (AE 2) (AE 3) (AE 4) (AE 5) (AE 6) e ≠ 0)
      = E.filter (· ≤ 6) := by
    rw [hE6]
    apply Finset.filter_congr
    intro e he
    rw [Finset.mem_Icc] at he
    rw [hmk e he.1 he.2, hAE]
    by_cases hh : e ∈ E
    · have := (hb e hh).2
      simp [hh]; omega
    · simp [hh]
  have hsplit := Finset.sum_filter_add_sum_filter_not E (· ≤ 6) (fun e => base e ^ e)
  have hE7 : ∑ e ∈ E.filter (fun e => ¬ e ≤ 6), base e ^ e = (E.filter (fun e => ¬ e ≤ 6)).card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    rw [hbig e he.1 (by omega)]; simp
  have hcc := Finset.card_filter_add_card_filter_not (s := E) (fun e => e ≤ 6)
  have hS6 : ∑ e ∈ E.filter (· ≤ 6), base e ^ e = ∑ e ∈ Finset.Icc 2 6,
      mk (AE 2) (AE 3) (AE 4) (AE 5) (AE 6) e ^ e := by
    rw [hE6, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mem_Icc] at he
    rw [hmk e he.1 he.2, hAE]
    by_cases hh : e ∈ E
    · simp [hh]
    · simp [hh, zero_pow (show e ≠ 0 by omega)]
  refine ⟨AE 2, hAEb 9 2 (by norm_num), AE 3, hAEb 5 3 (by norm_num), AE 4,
    hAEb 3 4 (by norm_num), AE 5, hAEb 3 5 (by norm_num), AE 6, hAEb 3 6 (by norm_num), ?_, ?_⟩
  · rw [hF]; omega
  · rw [hF, ← sumIcc, ← hS6]; omega

lemma bwd {n m : ℕ} (h : RR n m) : HasRepresentation n m := by
  classical
  obtain ⟨a2, _, a3, _, a4, _, a5, _, a6, _, hc, hs⟩ := h
  set F := (Finset.Icc 2 6).filter (fun e => mk a2 a3 a4 a5 a6 e ≠ 0) with hFdef
  have hdisj : Disjoint F ((Finset.range (m - F.card)).image (· + 7)) := by
    rw [Finset.disjoint_left]
    intro e he he2
    rw [hFdef, Finset.mem_filter, Finset.mem_Icc] at he
    rw [Finset.mem_image] at he2
    obtain ⟨k, _, hk⟩ := he2
    omega
  refine ⟨F ∪ (Finset.range (m - F.card)).image (· + 7),
    fun e => if e ≤ 6 then mk a2 a3 a4 a5 a6 e else 1, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (add_left_injective 7),
      Finset.card_range]
    omega
  · intro e he
    rw [Finset.mem_union] at he
    rcases he with he | he
    · rw [hFdef, Finset.mem_filter, Finset.mem_Icc] at he
      refine ⟨he.1.1, ?_⟩
      simp only [he.1.2, if_true]
      omega
    · rw [Finset.mem_image] at he
      obtain ⟨k, _, hk⟩ := he
      refine ⟨by omega, ?_⟩
      have : ¬ e ≤ 6 := by omega
      simp [this]
  · rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => by simpa using h)]
    have h1 : ∑ x ∈ Finset.range (m - F.card), (fun e => if e ≤ 6 then mk a2 a3 a4 a5 a6 e else 1) (x + 7) ^ (x + 7)
        = m - F.card := by
      have : ∀ x, ¬ x + 7 ≤ 6 := fun x => by omega
      simp [this]
    have h2 : ∑ e ∈ F, (fun e => if e ≤ 6 then mk a2 a3 a4 a5 a6 e else 1) e ^ e
        = ∑ e ∈ Finset.Icc 2 6, mk a2 a3 a4 a5 a6 e ^ e := by
      rw [hFdef, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mem_Icc] at he
      simp only [he.2, if_true]
      by_cases hh : mk a2 a3 a4 a5 a6 e = 0
      · simp [hh, zero_pow (show e ≠ 0 by omega)]
      · simp [hh]
    rw [h1, h2, sumIcc]
    omega

lemma key : ∀ n < 72, ((RR n 5 ∧ ∀ m < 5, ¬ RR n m) ↔ n ∈ ({15, 23, 55, 62, 71} : Finset ℕ)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a351064_R1.H1 := by
  intro n hn hle
  have h : ∀ m, HasRepresentation n m ↔ RR n m := fun m => ⟨fwd hle, bwd⟩
  rw [h 5]
  simp_rw [h]
  exact key n (by omega)
