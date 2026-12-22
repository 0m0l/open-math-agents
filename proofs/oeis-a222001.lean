import OMAStatements.S_oeis_a222001

-- Problem: A222001: Number of n x 3 arrays of permutations of 1..3 with downsteps nondecreasing and rows lex-nonincreasing.
-- Credit: @ceejcake
-- Proof: Lex-nonincreasing forces downsteps nonincreasing, so all rows have the same downstep count (0, 1, or 2):
-- 1 array with downsteps 2, 1 array with downsteps 0, and C(n+3, 3) weakly decreasing arrays in the 4 downstep-1 rows.

namespace ProofA222001

open OMA.S_oeis_a222001

-- Enumerate the 4 downstep-1 permutations of Fin 3 in strictly decreasing lex order
private def midRow : Fin 4 → (Fin 3 → Fin 3)
  | 0 => ![2, 0, 1]
  | 1 => ![1, 2, 0]
  | 2 => ![1, 0, 2]
  | 3 => ![0, 2, 1]

private def topRow : Fin 3 → Fin 3 := ![2, 1, 0]
private def botRow : Fin 3 → Fin 3 := ![0, 1, 2]

private lemma lexGE_imp_downsteps_ge :
    ∀ r s : Fin 3 → Fin 3, Function.Bijective r → Function.Bijective s →
      lexGE r s → downsteps s ≤ downsteps r := by
  intro r s hr hs h
  revert hr hs h
  unfold lexGE
  revert r s
  decide

private lemma downsteps_eq_two_iff :
    ∀ r : Fin 3 → Fin 3, Function.Bijective r → (downsteps r = 2 ↔ r = topRow) := by
  decide

private lemma downsteps_eq_zero_iff :
    ∀ r : Fin 3 → Fin 3, Function.Bijective r → (downsteps r = 0 ↔ r = botRow) := by
  decide

private lemma downsteps_le_two (r : Fin 3 → Fin 3) : downsteps r ≤ 2 := by
  unfold downsteps; split_ifs <;> omega

private lemma downsteps_eq_one_iff :
    ∀ r : Fin 3 → Fin 3, Function.Bijective r → (downsteps r = 1 ↔ ∃ k : Fin 4, r = midRow k) := by
  decide

private lemma midRow_inj : Function.Injective midRow := by
  decide

private lemma midRow_bij : ∀ k : Fin 4, Function.Bijective (midRow k) := by
  decide

private lemma midRow_downsteps : ∀ k : Fin 4, downsteps (midRow k) = 1 := by
  decide

private lemma midRow_lexGE_iff : ∀ j k : Fin 4, lexGE (midRow j) (midRow k) ↔ j ≤ k := by
  unfold lexGE; decide

private lemma topRow_bij : Function.Bijective topRow := by decide
private lemma botRow_bij : Function.Bijective botRow := by decide
private lemma topRow_lex : lexGE topRow topRow := by unfold lexGE; decide
private lemma botRow_lex : lexGE botRow botRow := by unfold lexGE; decide

private lemma topRow_valid (n : ℕ) : isValid n (fun _ => topRow) :=
  ⟨fun _ => topRow_bij, fun _ _ => le_rfl, fun _ _ => topRow_lex⟩

private lemma botRow_valid (n : ℕ) : isValid n (fun _ => botRow) :=
  ⟨fun _ => botRow_bij, fun _ _ => le_rfl, fun _ _ => botRow_lex⟩

section Counting
open scoped Classical

-- Weakly increasing functions Fin n → Fin m (with m = 4) have cardinality C(n + m - 1, m - 1)
private def monoFin (n m : ℕ) : Finset (Fin n → Fin m) :=
  Finset.univ.filter (fun f => ∀ (i : Fin n) (h : i.1 + 1 < n), f i ≤ f ⟨i.1 + 1, h⟩)

private lemma index_le {n k : ℕ} {f : Fin n → Fin k} (hf : StrictMono f) (i : Fin n) :
    i.val ≤ (f i).val := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hstep : (f ⟨i, by omega⟩).val < (f ⟨i + 1, hi⟩).val :=
      hf (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from Nat.lt_succ_self _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hstep)

private lemma card_monoFin (m n : ℕ) : (monoFin n (m + 1)).card = Nat.choose (n + m) m := by
  classical
  cases n with
  | zero => simp [monoFin]
  | succ n =>
    let F := ↥(monoFin (n + 1) (m + 1))
    let E := Fin (n + 1) ↪o Fin (n + 1 + m)
    let shift (f : F) (i : Fin (n + 1)) : Fin (n + 1 + m) :=
      ⟨(f.val i).val + i.val, by
        have := (f.val i).isLt
        have := i.isLt
        omega⟩
    have shift_mono (f : F) : StrictMono (shift f) := by
      apply Fin.strictMono_iff_lt_succ.2
      intro i
      have h := (Finset.mem_filter.mp f.property).2 i.castSucc i.succ.isLt
      change (f.val i.castSucc).val ≤ (f.val i.succ).val at h
      change (f.val i.castSucc).val + i.val < (f.val i.succ).val + (i.val + 1)
      omega
    let unshift (g : E) (i : Fin (n + 1)) : Fin (m + 1) :=
      ⟨(g i).val - i.val, by
        have hr := index_le ((Fin.rev_strictAnti.comp_strictMono g.strictMono).comp
          Fin.rev_strictAnti) i.rev
        simp only [Function.comp_apply, Fin.rev_rev, Fin.val_rev] at hr
        have := i.isLt
        have := (g i).isLt
        omega⟩
    let e : F ≃ E :=
      { toFun := fun f => OrderEmbedding.ofStrictMono (shift f) (shift_mono f)
        invFun := fun g => ⟨unshift g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          intro i hi
          have h : (g i).val < (g ⟨i.val + 1, hi⟩).val :=
            g.strictMono (show i < ⟨i.val + 1, hi⟩ from Nat.lt_succ_self _)
          change (g i).val - i.val ≤ (g ⟨i.val + 1, hi⟩).val - (i.val + 1)
          omega⟩⟩
        left_inv := by
          intro f
          apply Subtype.ext
          funext i
          apply Fin.ext
          change (f.val i).val + i.val - i.val = (f.val i).val
          omega
        right_inv := by
          intro g
          apply DFunLike.ext
          intro i
          apply Fin.ext
          change (g i).val - i.val + i.val = (g i).val
          exact Nat.sub_add_cancel (index_le g.strictMono i) }
    have hc := Nat.card_congr (e.trans Set.powersetCard.ofFinEmbEquiv)
    rw [Set.powersetCard.card, Nat.card_fin, Nat.choose_symm_add] at hc
    simpa [F, Nat.card_eq_fintype_card] using hc

theorem main :
    ∀ n : ℕ, 1 ≤ n → a n = 2 + (1 + n) * (2 + n) * (3 + n) / 6 := by
  intro n hn
  have ha : a n = (Finset.univ.filter (isValid n)).card := by
    unfold a
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [ha]
  have hconst : ∀ A : Fin n → Fin 3 → Fin 3, isValid n A →
      ∀ i : Fin n, downsteps (A i) = downsteps (A ⟨0, by omega⟩) := by
    intro A hA i
    rcases hA with ⟨hbij, hup, hlex⟩
    have hstep : ∀ j : Fin n, ∀ hj : j.1 + 1 < n, downsteps (A ⟨j.1 + 1, hj⟩) = downsteps (A j) := by
      intro j hj
      have h1 := hup j hj
      have h2 := lexGE_imp_downsteps_ge _ _ (hbij j) (hbij ⟨j.1 + 1, hj⟩) (hlex j hj)
      omega
    rcases i with ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hstep ⟨k, by omega⟩ hk, ih (by omega)]
  let S := Finset.univ.filter (isValid n)
  let S0 : Finset (Fin n → Fin 3 → Fin 3) := {fun _ => topRow, fun _ => botRow}
  let S1 : Finset (Fin n → Fin 3 → Fin 3) := (monoFin n 4).image (fun f i => midRow (f i))
  have hS : S = S0 ∪ S1 := by
    ext A
    simp only [S, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, monoFin]
    constructor
    · intro hA
      have hc := hconst A hA
      have hd0 : downsteps (A ⟨0, by omega⟩) ≤ 2 := downsteps_le_two _
      have hcases : downsteps (A ⟨0, by omega⟩) = 2 ∨
          downsteps (A ⟨0, by omega⟩) = 0 ∨
          downsteps (A ⟨0, by omega⟩) = 1 := by omega
      rcases hcases with h2 | h0 | h1
      · left; left; funext i
        exact (downsteps_eq_two_iff (A i) (hA.1 i)).mp ((hc i).trans h2)
      · left; right; funext i
        exact (downsteps_eq_zero_iff (A i) (hA.1 i)).mp ((hc i).trans h0)
      · right
        have hex : ∀ i : Fin n, ∃ k : Fin 4, A i = midRow k := fun i =>
          (downsteps_eq_one_iff (A i) (hA.1 i)).mp ((hc i).trans h1)
        choose f hf using hex
        refine ⟨f, fun i hi => ?_, ?_⟩
        · have hl := hA.2.2 i hi
          rw [hf i, hf ⟨i.1 + 1, hi⟩] at hl
          exact (midRow_lexGE_iff _ _).mp hl
        · funext i; exact (hf i).symm
    · rintro ((rfl | rfl) | ⟨f, hf, rfl⟩)
      · exact topRow_valid n
      · exact botRow_valid n
      · refine ⟨fun i => midRow_bij (f i),
                fun i hi => by rw [midRow_downsteps, midRow_downsteps],
                fun i hi => (midRow_lexGE_iff _ _).mpr (hf i hi)⟩
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro A hA0 hA1
    simp only [S0, S1, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hA0 hA1
    rcases hA1 with ⟨f, _, rfl⟩
    have h0 : downsteps (midRow (f ⟨0, by omega⟩)) = 1 := midRow_downsteps _
    rcases hA0 with h | h
    · have := congr_fun h ⟨0, by omega⟩
      rw [this] at h0
      exact absurd h0 (by decide)
    · have := congr_fun h ⟨0, by omega⟩
      rw [this] at h0
      exact absurd h0 (by decide)
  have hne : (fun _ : Fin n => topRow) ≠ (fun _ : Fin n => botRow) := by
    intro h
    have := congr_fun (congr_fun h ⟨0, by omega⟩) 0
    exact absurd this (by decide)
  have hcS0 : S0.card = 2 := Finset.card_pair hne
  have hcS1 : S1.card = (monoFin n 4).card := by
    refine Finset.card_image_of_injective _ ?_
    intro f1 f2 h
    funext i
    exact midRow_inj (congr_fun h i)
  change S.card = _
  rw [hS, Finset.card_union_of_disjoint hdisj, hcS0, hcS1, card_monoFin 3 n]
  have hch : Nat.choose (n + 3) 3 = (1 + n) * (2 + n) * (3 + n) / 6 := by
    have h6 : ∀ k : ℕ, 6 * Nat.choose (k + 3) 3 = (1 + k) * (2 + k) * (3 + k) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        have h2 : ∀ j : ℕ, 2 * Nat.choose (j + 2) 2 = (j + 1) * (j + 2) := by
          intro j; induction j with
          | zero => decide
          | succ j ihj =>
            rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
            nlinarith
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ]
        have := h2 (k + 1)
        nlinarith
    have := h6 n
    omega
  rw [hch]

end Counting
end ProofA222001

theorem OMA.solution : type_of% @OMA.S_oeis_a222001.main :=
  ProofA222001.main
