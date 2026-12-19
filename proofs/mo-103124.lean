import OMAStatements.S_mo_103124
import Mathlib

namespace OMA.P_mo_103124

open Classical
open OMA.S_mo_103124

/-! ### Elementary `Nat` first/last witness & finite predicate counting helpers -/

private lemma exists_first_nat_aux {P : ℕ → Prop} :
    ∀ (bound n : ℕ), n ≤ bound → P n → ∃ a ≤ n, P a ∧ ∀ i < a, ¬ P i
  | 0, n, hn0, hPn => by
    have h0 : n = 0 := by omega
    subst h0
    exact ⟨0, le_rfl, hPn, fun i hi => by omega⟩
  | b + 1, n, hnb, hPn => by
    by_cases h : ∃ m < n, P m
    · rcases h with ⟨m, hmn, hPm⟩
      rcases exists_first_nat_aux b m (by omega) hPm with ⟨a, ham, hPa, hmin⟩
      exact ⟨a, by omega, hPa, hmin⟩
    · exact ⟨n, le_rfl, hPn, fun i hin hPi => h ⟨i, hin, hPi⟩⟩

private lemma exists_first_nat {P : ℕ → Prop} {n : ℕ} (hPn : P n) :
    ∃ a ≤ n, P a ∧ ∀ i < a, ¬ P i :=
  exists_first_nat_aux n n le_rfl hPn

private lemma exists_last_nat {P : ℕ → Prop} (N : ℕ) {k : ℕ} (hkN : k ≤ N) (hPk : P k) :
    ∃ b ≤ N, k ≤ b ∧ P b ∧ ∀ j, b < j → j ≤ N → ¬ P j := by
  have h0 : P (N - (N - k)) := by
    have heq : N - (N - k) = k := by omega
    rw [heq]
    exact hPk
  rcases exists_first_nat (P := fun u => P (N - u)) h0 with ⟨u, hu, hPu, hmin⟩
  refine ⟨N - u, by omega, by omega, hPu, ?_⟩
  intro j hbj hjN hPj
  have hju : N - j < u := by omega
  have hPj' : P (N - (N - j)) := by
    have heq : N - (N - j) = j := by omega
    rw [heq]
    exact hPj
  exact hmin (N - j) hju hPj'

private noncomputable def countPred : ∀ {r : ℕ}, (Fin r → Prop) → ℕ
  | 0, _ => 0
  | r + 1, Q =>
    countPred (fun i : Fin r => Q ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
      if Q ⟨r, Nat.lt_succ_self r⟩ then 1 else 0

private lemma countPred_false : ∀ {r : ℕ}, countPred (fun _ : Fin r => False) = 0
  | 0 => rfl
  | r + 1 => by
    simp only [countPred, if_neg not_false, Nat.add_zero]
    exact countPred_false

private lemma countPred_le_of_imp :
    ∀ {r : ℕ} {Q₁ Q₂ : Fin r → Prop},
      (∀ j : Fin r, Q₁ j → Q₂ j) → countPred Q₁ ≤ countPred Q₂
  | 0, _, _, _ => le_rfl
  | r + 1, Q₁, Q₂, himp => by
    have h1 : countPred (fun i : Fin r => Q₁ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ≤
        countPred (fun i : Fin r => Q₂ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
      countPred_le_of_imp (fun i hi => himp ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)
    have h2 : (if Q₁ ⟨r, Nat.lt_succ_self r⟩ then 1 else 0) ≤
        (if Q₂ ⟨r, Nat.lt_succ_self r⟩ then 1 else 0) := by
      by_cases hq1 : Q₁ ⟨r, Nat.lt_succ_self r⟩
      · rw [if_pos hq1, if_pos (himp ⟨r, Nat.lt_succ_self r⟩ hq1)]
      · rw [if_neg hq1]
        exact Nat.zero_le _
    simp only [countPred]
    omega

private lemma countPred_lt_of_imp_of_witness :
    ∀ {r : ℕ} {Q₁ Q₂ : Fin r → Prop},
      (∀ j : Fin r, Q₁ j → Q₂ j) →
      (∃ j₀ : Fin r, ¬ Q₁ j₀ ∧ Q₂ j₀) →
      countPred Q₁ < countPred Q₂
  | 0, _, _, _, ⟨j₀, _⟩ => Fin.elim0 j₀
  | r + 1, Q₁, Q₂, himp, ⟨j₀, hnot1, h2⟩ => by
    by_cases hj : j₀.1 = r
    · have hjeq : j₀ = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hj
      rw [hjeq] at hnot1 h2
      have hpref : countPred (fun i : Fin r => Q₁ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ≤
          countPred (fun i : Fin r => Q₂ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
        countPred_le_of_imp (fun i hi => himp ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)
      simp only [countPred]
      rw [if_neg hnot1, if_pos h2]
      omega
    · have hjlt : j₀.1 < r := by omega
      have hpref : countPred (fun i : Fin r => Q₁ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <
          countPred (fun i : Fin r => Q₂ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
        countPred_lt_of_imp_of_witness
          (fun i hi => himp ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)
          ⟨⟨j₀.1, hjlt⟩, by
            have heq : (⟨j₀.1, Nat.lt_succ_of_lt hjlt⟩ : Fin (r + 1)) = j₀ := Fin.ext rfl
            rw [heq]
            exact ⟨hnot1, h2⟩⟩
      have hlast : (if Q₁ ⟨r, Nat.lt_succ_self r⟩ then 1 else 0) ≤
          (if Q₂ ⟨r, Nat.lt_succ_self r⟩ then 1 else 0) := by
        by_cases hq1 : Q₁ ⟨r, Nat.lt_succ_self r⟩
        · rw [if_pos hq1, if_pos (himp ⟨r, Nat.lt_succ_self r⟩ hq1)]
        · rw [if_neg hq1]
          exact Nat.zero_le _
      simp only [countPred]
      omega

/-! ### Path combinators for `Fin (n + 1) → W` -/

private def IsShiftedAlt {W : Type} (G' M' : SimpleGraph W) (shift : ℕ) {r : ℕ}
    (q : Fin (r + 1) → W) : Prop :=
  Function.Injective q ∧
  (∀ i : Fin r, G'.Adj (q ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (q ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) ∧
  (∀ i : Fin r, (M'.Adj (q ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (q ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) ↔
    (shift + i.1) % 2 = 1))

private lemma isShiftedAlt_congr {W : Type} {G' M' : SimpleGraph W} {s₁ s₂ r : ℕ}
    {q : Fin (r + 1) → W} (hs : s₁ % 2 = s₂ % 2) (hq : IsShiftedAlt G' M' s₁ q) :
    IsShiftedAlt G' M' s₂ q := by
  refine ⟨hq.1, hq.2.1, fun i => ?_⟩
  rw [hq.2.2 i]
  omega

private lemma isAlternatingPath_iff {W : Type} {G' M' : SimpleGraph W} {n : ℕ}
    {p : Fin (n + 1) → W} :
    IsAlternatingPath G' M' p ↔
      p ⟨0, Nat.zero_lt_succ n⟩ ∈ unmatchedVertices M' ∧ IsShiftedAlt G' M' 0 p := by
  constructor
  · rintro ⟨hinj, h0, hadj, halt⟩
    refine ⟨h0, hinj, hadj, fun i => ?_⟩
    rw [Nat.zero_add]
    exact halt i
  · rintro ⟨h0, hinj, hadj, halt⟩
    refine ⟨hinj, h0, hadj, fun i => ?_⟩
    have h := halt i
    rw [Nat.zero_add] at h
    exact h

private def prefixPath {W : Type} {n a : ℕ} (p : Fin (n + 1) → W) (ha : a ≤ n) :
    Fin (a + 1) → W :=
  fun idx => p ⟨idx.1, by omega⟩

private lemma prefixPath_isAlternatingPath {W : Type} {G' M' : SimpleGraph W} {n a : ℕ}
    (p : Fin (n + 1) → W) (ha : a ≤ n) (hp : IsAlternatingPath G' M' p) :
    IsAlternatingPath G' M' (prefixPath p ha) := by
  refine ⟨?_, hp.2.1, ?_, ?_⟩
  · intro x y hxy
    have h := congrArg Fin.val (hp.1 hxy)
    dsimp at h
    exact Fin.ext h
  · intro i
    exact hp.2.2.1 ⟨i.1, by omega⟩
  · intro i
    exact hp.2.2.2 ⟨i.1, by omega⟩

private def suffixPath {W : Type} {n b : ℕ} (p : Fin (n + 1) → W) (hb : b ≤ n) :
    Fin ((n - b) + 1) → W :=
  fun idx => p ⟨b + idx.1, by omega⟩

private lemma suffixPath_isShiftedAlt {W : Type} {G' M' : SimpleGraph W} {s n b : ℕ}
    (p : Fin (n + 1) → W) (hb : b ≤ n) (hp : IsShiftedAlt G' M' s p) :
    IsShiftedAlt G' M' (s + b) (suffixPath p hb) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have h := congrArg Fin.val (hp.1 hxy)
    dsimp at h
    exact Fin.ext (by omega)
  · intro i
    have h := hp.2.1 ⟨b + i.1, by omega⟩
    have heq : (⟨b + i.1 + 1, Nat.succ_lt_succ (by omega : b + i.1 < n)⟩ : Fin (n + 1)) =
        ⟨b + (i.1 + 1), by omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    rw [heq] at h
    exact h
  · intro i
    have h := hp.2.2 ⟨b + i.1, by omega⟩
    have heq : (⟨b + i.1 + 1, Nat.succ_lt_succ (by omega : b + i.1 < n)⟩ : Fin (n + 1)) =
        ⟨b + (i.1 + 1), by omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    rw [heq] at h
    dsimp [suffixPath]
    dsimp at h
    rw [h]
    constructor <;> (intro hmod; omega)

private def revSeg {W : Type} {n : ℕ} (p : Fin (n + 1) → W) (t d : ℕ)
    (_htd : t ≤ d) (hd : d ≤ n) : Fin ((d - t) + 1) → W :=
  fun idx => p ⟨d - idx.1, by omega⟩

private lemma revSeg_isShiftedAlt {W : Type} {G' M' : SimpleGraph W} {n t d : ℕ}
    (p : Fin (n + 1) → W) (htd : t ≤ d) (hd : d ≤ n) (hd_even : d % 2 = 0)
    (hp : IsAlternatingPath G' M' p) :
    IsShiftedAlt G' M' 1 (revSeg p t d htd hd) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have h := congrArg Fin.val (hp.1 hxy)
    dsimp at h
    have hx : x.1 ≤ d := by omega
    have hy : y.1 ≤ d := by omega
    exact Fin.ext (by omega)
  · intro i
    have hu : d - (i.1 + 1) < n := by omega
    have h := G'.adj_symm (hp.2.2.1 ⟨d - (i.1 + 1), hu⟩)
    have heq1 : (⟨d - (i.1 + 1) + 1, Nat.succ_lt_succ hu⟩ : Fin (n + 1)) =
        ⟨d - i.1, by omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    have heq2 : (⟨d - (i.1 + 1), Nat.lt_succ_of_lt hu⟩ : Fin (n + 1)) =
        ⟨d - (i.1 + 1), by omega⟩ := rfl
    rw [heq1, heq2] at h
    exact h
  · intro i
    have hu : d - (i.1 + 1) < n := by omega
    have h := hp.2.2.2 ⟨d - (i.1 + 1), hu⟩
    have heq1 : (⟨d - (i.1 + 1) + 1, Nat.succ_lt_succ hu⟩ : Fin (n + 1)) =
        ⟨d - i.1, by omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    rw [heq1] at h
    dsimp [revSeg]
    dsimp at h
    rw [SimpleGraph.adj_comm, h]
    have hi_lt : i.1 < d - t := i.2
    constructor <;> (intro hmod; omega)

private def appendGeneral {W : Type} {m r : ℕ}
    (f : Fin (m + 1) → W) (g : Fin (r + 1) → W) : Fin ((m + r) + 1) → W :=
  fun idx =>
    if h : idx.1 ≤ m then
      f ⟨idx.1, Nat.lt_succ_of_le h⟩
    else
      g ⟨idx.1 - m, by omega⟩

private lemma appendGeneral_left {W : Type} {m r : ℕ}
    (f : Fin (m + 1) → W) (g : Fin (r + 1) → W)
    {idx : Fin ((m + r) + 1)} (h : idx.1 ≤ m) :
    appendGeneral f g idx = f ⟨idx.1, Nat.lt_succ_of_le h⟩ :=
  dif_pos h

private lemma appendGeneral_right {W : Type} {m r : ℕ}
    (f : Fin (m + 1) → W) (g : Fin (r + 1) → W)
    {idx : Fin ((m + r) + 1)} (h : ¬ idx.1 ≤ m) :
    appendGeneral f g idx = g ⟨idx.1 - m, by omega⟩ :=
  dif_neg h

private lemma appendGeneral_last {W : Type} {m r : ℕ}
    (f : Fin (m + 1) → W) (g : Fin (r + 1) → W)
    (h_end : f ⟨m, Nat.lt_succ_self m⟩ = g ⟨0, Nat.zero_lt_succ r⟩) :
    appendGeneral f g ⟨m + r, Nat.lt_succ_self (m + r)⟩ = g ⟨r, Nat.lt_succ_self r⟩ := by
  by_cases hr0 : r = 0
  · rw [appendGeneral_left f g (by dsimp; omega)]
    have h1 : (⟨m + r, Nat.lt_succ_of_le (by omega : m + r ≤ m)⟩ : Fin (m + 1)) =
        ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) =
        ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hr0.symm
    rw [h1, h_end, h2]
  · rw [appendGeneral_right f g (by dsimp; omega)]
    apply congrArg g
    apply Fin.ext
    dsimp
    omega

private lemma appendGeneral_isAlternatingPath {W : Type} {G' M' : SimpleGraph W} {m r : ℕ}
    (f : Fin (m + 1) → W) (g : Fin (r + 1) → W)
    (hf : IsAlternatingPath G' M' f)
    (hg : IsShiftedAlt G' M' m g)
    (h_end : f ⟨m, Nat.lt_succ_self m⟩ = g ⟨0, Nat.zero_lt_succ r⟩)
    (h_disj : ∀ (i : Fin m) (j : Fin r),
      f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) :
    IsAlternatingPath G' M' (appendGeneral f g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.1 ≤ m <;> by_cases hy : y.1 ≤ m
    · rw [appendGeneral_left f g hx, appendGeneral_left f g hy] at hxy
      have h := congrArg Fin.val (hf.1 hxy)
      dsimp at h
      exact Fin.ext h
    · rw [appendGeneral_left f g hx, appendGeneral_right f g hy] at hxy
      by_cases hxm : x.1 = m
      · have hfx : (⟨x.1, Nat.lt_succ_of_le hx⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext hxm
        rw [hfx, h_end] at hxy
        have hgy := congrArg Fin.val (hg.1 hxy)
        dsimp at hgy
        omega
      · have hxlt : x.1 < m := by omega
        have hylt : y.1 - m - 1 < r := by omega
        have hgy : (⟨y.1 - m, by omega⟩ : Fin (r + 1)) =
            ⟨(y.1 - m - 1) + 1, Nat.succ_lt_succ hylt⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hgy] at hxy
        exact False.elim (h_disj ⟨x.1, hxlt⟩ ⟨y.1 - m - 1, hylt⟩ hxy)
    · rw [appendGeneral_right f g hx, appendGeneral_left f g hy] at hxy
      by_cases hym : y.1 = m
      · have hfy : (⟨y.1, Nat.lt_succ_of_le hy⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext hym
        rw [hfy, h_end] at hxy
        have hgx := congrArg Fin.val (hg.1 hxy.symm)
        dsimp at hgx
        omega
      · have hylt : y.1 < m := by omega
        have hxlt : x.1 - m - 1 < r := by omega
        have hgx : (⟨x.1 - m, by omega⟩ : Fin (r + 1)) =
            ⟨(x.1 - m - 1) + 1, Nat.succ_lt_succ hxlt⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hgx] at hxy
        exact False.elim (h_disj ⟨y.1, hylt⟩ ⟨x.1 - m - 1, hxlt⟩ hxy.symm)
    · rw [appendGeneral_right f g hx, appendGeneral_right f g hy] at hxy
      have h := congrArg Fin.val (hg.1 hxy)
      dsimp at h
      exact Fin.ext (by omega)
  · rw [appendGeneral_left f g (Nat.zero_le m)]
    exact hf.2.1
  · intro i
    by_cases hi1 : i.1 + 1 ≤ m
    · have hi0 : i.1 ≤ m := by omega
      rw [appendGeneral_left f g hi0, appendGeneral_left f g hi1]
      exact hf.2.2.1 ⟨i.1, by omega⟩
    · by_cases him : i.1 = m
      · have hi0 : i.1 ≤ m := by omega
        rw [appendGeneral_left f g hi0, appendGeneral_right f g hi1]
        have hfx : (⟨i.1, Nat.lt_succ_of_le hi0⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext him
        have hgy : (⟨i.1 + 1 - m, by omega⟩ : Fin (r + 1)) =
            ⟨1, Nat.succ_lt_succ (by omega : 0 < r)⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hfx, h_end, hgy]
        exact hg.2.1 ⟨0, by omega⟩
      · have hi0 : ¬ i.1 ≤ m := by omega
        rw [appendGeneral_right f g hi0, appendGeneral_right f g hi1]
        have h := hg.2.1 ⟨i.1 - m, by omega⟩
        have hgy : (⟨i.1 + 1 - m, by omega⟩ : Fin (r + 1)) =
            ⟨i.1 - m + 1, Nat.succ_lt_succ (by omega : i.1 - m < r)⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hgy]
        exact h
  · intro i
    by_cases hi1 : i.1 + 1 ≤ m
    · have hi0 : i.1 ≤ m := by omega
      rw [appendGeneral_left f g hi0, appendGeneral_left f g hi1]
      exact hf.2.2.2 ⟨i.1, by omega⟩
    · by_cases him : i.1 = m
      · have hi0 : i.1 ≤ m := by omega
        rw [appendGeneral_left f g hi0, appendGeneral_right f g hi1]
        have hfx : (⟨i.1, Nat.lt_succ_of_le hi0⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext him
        have hgy : (⟨i.1 + 1 - m, by omega⟩ : Fin (r + 1)) =
            ⟨1, Nat.succ_lt_succ (by omega : 0 < r)⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hfx, h_end, hgy]
        have h : M'.Adj (g ⟨0, Nat.zero_lt_succ r⟩)
            (g ⟨1, Nat.succ_lt_succ (by omega : 0 < r)⟩) ↔ (m + 0) % 2 = 1 :=
          hg.2.2 ⟨0, by omega⟩
        rw [h]
        constructor <;> (intro hmod; omega)
      · have hi0 : ¬ i.1 ≤ m := by omega
        rw [appendGeneral_right f g hi0, appendGeneral_right f g hi1]
        have h := hg.2.2 ⟨i.1 - m, by omega⟩
        have hgy : (⟨i.1 + 1 - m, by omega⟩ : Fin (r + 1)) =
            ⟨i.1 - m + 1, Nat.succ_lt_succ (by omega : i.1 - m < r)⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hgy, h]
        dsimp
        omega

private def recastPath {W : Type} {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin (m₁ + 1) → W) :
    Fin (m₂ + 1) → W :=
  fun idx => f ⟨idx.1, by omega⟩

private lemma recastPath_isAlternatingPath {W : Type} {G' M' : SimpleGraph W} {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (f : Fin (m₁ + 1) → W) (hf : IsAlternatingPath G' M' f) :
    IsAlternatingPath G' M' (recastPath h f) := by
  refine ⟨?_, hf.2.1, ?_, ?_⟩
  · intro x y hxy
    have h := congrArg Fin.val (hf.1 hxy)
    dsimp at h
    exact Fin.ext h
  · intro i
    exact hf.2.2.1 ⟨i.1, by omega⟩
  · intro i
    exact hf.2.2.2 ⟨i.1, by omega⟩

/-! ### Alternating stem partner lemmas and the abstract 3-path surgery in `G / B` -/

private lemma alt_even_partner {W : Type} {G' M' : SimpleGraph W} {n : ℕ}
    {f : Fin (n + 1) → W} (hf : IsAlternatingPath G' M' f)
    {d : ℕ} (hd_pos : 1 ≤ d) (hd_le : d ≤ n) (hd_even : d % 2 = 0) :
    M'.Adj (f ⟨d, Nat.lt_succ_of_le hd_le⟩) (f ⟨d - 1, by omega⟩) := by
  have hlt : d - 1 < n := by omega
  have hodd : (d - 1) % 2 = 1 := by omega
  have hadj := (hf.2.2.2 ⟨d - 1, hlt⟩).mpr hodd
  have heq : (⟨d - 1 + 1, Nat.succ_lt_succ hlt⟩ : Fin (n + 1)) =
      ⟨d, Nat.lt_succ_of_le hd_le⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [heq] at hadj
  exact M'.adj_symm hadj

private lemma alt_odd_partner {W : Type} {G' M' : SimpleGraph W} {k : ℕ}
    {f : Fin (2 * k + 1) → W} (hf : IsAlternatingPath G' M' f)
    {d : ℕ} (hd_le : d ≤ 2 * k) (hd_odd : d % 2 = 1) :
    ∃ hlt : d < 2 * k,
      M'.Adj (f ⟨d, Nat.lt_succ_of_lt hlt⟩) (f ⟨d + 1, Nat.succ_lt_succ hlt⟩) := by
  have hlt : d < 2 * k := by omega
  exact ⟨hlt, (hf.2.2.2 ⟨d, hlt⟩).mpr hd_odd⟩

private lemma three_paths_aux {W : Type} {G' M' : SimpleGraph W}
    (hM' : IsMatching G' M') {w v : W}
    {a r : ℕ} (ha_odd : a % 2 = 1)
    {P1 : Fin (a + 1) → W} (hP1 : IsAlternatingPath G' M' P1)
    (hP1_end : P1 ⟨a, Nat.lt_succ_self a⟩ = w)
    {P2 : Fin (r + 1) → W} (hP2 : IsShiftedAlt G' M' 0 P2)
    (hP2_start : P2 ⟨0, Nat.zero_lt_succ r⟩ = w)
    (hP2_end : P2 ⟨r, Nat.lt_succ_self r⟩ = v)
    (h_disj12 : ∀ (i : Fin a) (j : Fin r),
      P1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ P2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) :
    ∀ (bound k : ℕ) (S_bar : Fin (2 * k + 1) → W),
      IsAlternatingPath G' M' S_bar →
      S_bar ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ = w →
      countPred (fun j : Fin r =>
        ∃ i : Fin (2 * k), S_bar ⟨i.1, Nat.lt_succ_of_lt i.2⟩ =
          P2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ≤ bound →
      ∃ (m : ℕ) (q : Fin (m + 1) → W),
        IsAlternatingPath G' M' q ∧
        q ⟨m, Nat.lt_succ_self m⟩ = v ∧
        m % 2 = r % 2 := by
  intro bound
  induction bound with
  | zero =>
    intro k S_bar hS hS_end hcnt0
    by_cases hr0 : r = 0
    · refine ⟨2 * k, S_bar, hS, ?_, by omega⟩
      have hr_fin : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) =
          ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hr0.symm
      rw [hS_end, ← hP2_start, hr_fin, hP2_end]
    · by_cases hk0 : k = 0
      · have hk_fin : (⟨2 * k, Nat.lt_succ_self (2 * k)⟩ : Fin (2 * k + 1)) =
            ⟨0, Nat.zero_lt_succ (2 * k)⟩ := Fin.ext (by dsimp; omega)
        have hw_unm : P2 ⟨0, Nat.zero_lt_succ r⟩ ∈ unmatchedVertices M' := by
          rw [hP2_start, ← hS_end, hk_fin]
          exact hS.2.1
        exact ⟨r, P2, isAlternatingPath_iff.mpr ⟨hw_unm, hP2⟩, hP2_end, rfl⟩
      · have hno_hit : ¬ ∃ j : Fin r, ∃ i : Fin (2 * k),
            S_bar ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = P2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
          intro ⟨j₀, hi₀⟩
          have hpos := countPred_lt_of_imp_of_witness
            (Q₁ := fun _ : Fin r => False)
            (Q₂ := fun j : Fin r =>
              ∃ i : Fin (2 * k), S_bar ⟨i.1, Nat.lt_succ_of_lt i.2⟩ =
                P2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
            (fun _ hf => False.elim hf) ⟨j₀, not_false, hi₀⟩
          rw [countPred_false] at hpos
          omega
        have hP2_shift : IsShiftedAlt G' M' (2 * k) P2 :=
          isShiftedAlt_congr (s₁ := 0) (s₂ := 2 * k) (by omega) hP2
        refine ⟨2 * k + r, appendGeneral S_bar P2,
          appendGeneral_isAlternatingPath S_bar P2 hS hP2_shift (hS_end.trans hP2_start.symm)
            (fun i j heq => hno_hit ⟨j, i, heq⟩),
          (appendGeneral_last S_bar P2 (hS_end.trans hP2_start.symm)).trans hP2_end,
          by omega⟩
  | succ b ih =>
    intro k S_bar hS hS_end hcnt
    let Q : Fin r → Prop := fun j =>
      ∃ i : Fin (2 * k), S_bar ⟨i.1, Nat.lt_succ_of_lt i.2⟩ =
        P2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    by_cases hr0 : r = 0
    · refine ⟨2 * k, S_bar, hS, ?_, by omega⟩
      have hr_fin : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) =
          ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hr0.symm
      rw [hS_end, ← hP2_start, hr_fin, hP2_end]
    · by_cases hk0 : k = 0
      · have hk_fin : (⟨2 * k, Nat.lt_succ_self (2 * k)⟩ : Fin (2 * k + 1)) =
            ⟨0, Nat.zero_lt_succ (2 * k)⟩ := Fin.ext (by dsimp; omega)
        have hw_unm : P2 ⟨0, Nat.zero_lt_succ r⟩ ∈ unmatchedVertices M' := by
          rw [hP2_start, ← hS_end, hk_fin]
          exact hS.2.1
        exact ⟨r, P2, isAlternatingPath_iff.mpr ⟨hw_unm, hP2⟩, hP2_end, rfl⟩
      · by_cases hhit : ∃ j : Fin r, Q j
        · rcases hhit with ⟨j_wit, hj_wit⟩
          let P_hit : ℕ → Prop := fun j => ∃ hj : j < r, Q ⟨j, hj⟩
          have hPhit : P_hit j_wit.1 := ⟨j_wit.2, hj_wit⟩
          rcases exists_last_nat (P := P_hit) (r - 1) (k := j_wit.1) (by omega) hPhit
            with ⟨j0, hj0_le, _, ⟨hj0_lt, hQj0⟩, hj0_max⟩
          let j_last : ℕ := j0 + 1
          have hj_last_pos : 1 ≤ j_last := by omega
          have hj_last_le : j_last ≤ r := by omega
          rcases hQj0 with ⟨i_stem, h_hit_eq⟩
          let t : ℕ := i_stem.1
          have ht_lt : t < 2 * k := i_stem.2
          have h_no_after : ∀ u : ℕ, (hu : j_last < u ∧ u ≤ r) →
              ∀ i : Fin (2 * k),
                S_bar ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ P2 ⟨u, Nat.lt_succ_of_le hu.2⟩ := by
            intro u ⟨hju, hur⟩ i heq
            have hu1_lt : u - 1 < r := by omega
            have hQu : Q ⟨u - 1, hu1_lt⟩ := by
              refine ⟨i, ?_⟩
              have heq_idx : (⟨u - 1 + 1, Nat.succ_lt_succ hu1_lt⟩ : Fin (r + 1)) =
                  ⟨u, Nat.lt_succ_of_le hur⟩ := by
                apply Fin.ext
                dsimp
                omega
              rw [heq_idx]
              exact heq
            exact hj0_max (u - 1) (by omega) (by omega) ⟨hu1_lt, hQu⟩
          have hj_even_of_lt : j_last < r → j_last % 2 = 0 := by
            intro hjlt
            by_contra hj_odd
            have hj_mod1 : (0 + j_last) % 2 = 1 := by omega
            have hM_P2 : M'.Adj (P2 ⟨j_last, Nat.lt_succ_of_lt hjlt⟩)
                (P2 ⟨j_last + 1, Nat.succ_lt_succ hjlt⟩) :=
              (hP2.2.2 ⟨j_last, hjlt⟩).mpr hj_mod1
            have h_idx_eq : (⟨j0 + 1, Nat.succ_lt_succ hj0_lt⟩ : Fin (r + 1)) =
                ⟨j_last, Nat.lt_succ_of_lt hjlt⟩ := rfl
            rw [← h_idx_eq, ← h_hit_eq] at hM_P2
            by_cases ht0 : t = 0
            · have ht_fin : (⟨i_stem.1, Nat.lt_succ_of_lt i_stem.2⟩ : Fin (2 * k + 1)) =
                  ⟨0, Nat.zero_lt_succ (2 * k)⟩ := Fin.ext ht0
              rw [ht_fin] at hM_P2
              exact hS.2.1 _ hM_P2
            · by_cases ht_even : t % 2 = 0
              · have hM_S := alt_even_partner hS (d := t) (by omega) (by omega) ht_even
                have hpart := hM'.2 _ _ _ hM_P2 hM_S
                exact h_no_after (j_last + 1) ⟨by omega, by omega⟩ ⟨t - 1, by omega⟩ hpart.symm
              · rcases alt_odd_partner hS (d := t) (by omega) (by omega) with ⟨_, hM_S⟩
                have hpart := hM'.2 _ _ _ hM_P2 hM_S
                by_cases ht1_lt : t + 1 < 2 * k
                · exact h_no_after (j_last + 1) ⟨by omega, by omega⟩ ⟨t + 1, ht1_lt⟩ hpart.symm
                · have ht1_eq : t + 1 = 2 * k := by omega
                  have hfin : (⟨t + 1, Nat.succ_lt_succ ht_lt⟩ : Fin (2 * k + 1)) =
                      ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ := Fin.ext ht1_eq
                  rw [hfin, hS_end, ← hP2_start] at hpart
                  have hinj := congrArg Fin.val (hP2.1 hpart)
                  dsimp at hinj
                  omega
          have hP1_ne_St : ∀ c : ℕ, (hc : c ≤ a) →
              P1 ⟨c, Nat.lt_succ_of_le hc⟩ ≠ S_bar ⟨t, Nat.lt_succ_of_lt ht_lt⟩ := by
            intro c hc hpeq
            by_cases hca : c = a
            · have hfa : (⟨c, Nat.lt_succ_of_le hc⟩ : Fin (a + 1)) =
                  ⟨a, Nat.lt_succ_self a⟩ := Fin.ext hca
              rw [hfa, hP1_end, ← hS_end] at hpeq
              have hval := congrArg Fin.val (hS.1 hpeq.symm)
              dsimp at hval
              omega
            · have hclt : c < a := by omega
              exact h_disj12 ⟨c, hclt⟩ ⟨j0, hj0_lt⟩ (hpeq.trans h_hit_eq)
          by_cases hpar_match : t % 2 = j_last % 2
          · by_cases hjr : j_last = r
            · refine ⟨t, prefixPath S_bar (by omega : t ≤ 2 * k),
                prefixPath_isAlternatingPath S_bar (by omega) hS, ?_, by omega⟩
              dsimp [prefixPath]
              have hfin : (⟨j0 + 1, Nat.succ_lt_succ hj0_lt⟩ : Fin (r + 1)) =
                  ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hjr
              have hSt : (⟨t, by omega⟩ : Fin (2 * k + 1)) =
                  ⟨i_stem.1, Nat.lt_succ_of_lt i_stem.2⟩ := rfl
              rw [hSt, h_hit_eq, hfin, hP2_end]
            · have hj_lt_r : j_last < r := by omega
              have hj_ev : j_last % 2 = 0 := hj_even_of_lt hj_lt_r
              have ht_ev : t % 2 = 0 := by omega
              let pref := prefixPath S_bar (by omega : t ≤ 2 * k)
              let suff := suffixPath P2 hj_last_le
              have hsuff_alt : IsShiftedAlt G' M' t suff :=
                isShiftedAlt_congr (s₁ := 0 + j_last) (s₂ := t) (by omega)
                  (suffixPath_isShiftedAlt P2 hj_last_le hP2)
              have hend : pref ⟨t, Nat.lt_succ_self t⟩ =
                  suff ⟨0, Nat.zero_lt_succ (r - j_last)⟩ := by
                exact h_hit_eq
              have hdisj : ∀ (i : Fin t) (j : Fin (r - j_last)),
                  pref ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠
                    suff ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
                intro i j
                dsimp [pref, suff, prefixPath, suffixPath]
                exact h_no_after (j_last + (j.1 + 1)) ⟨by omega, by omega⟩
                  ⟨i.1, by omega⟩
              refine ⟨t + (r - j_last), appendGeneral pref suff,
                appendGeneral_isAlternatingPath pref suff
                  (prefixPath_isAlternatingPath S_bar (by omega) hS) hsuff_alt hend hdisj,
                ?_, by omega⟩
              rw [appendGeneral_last pref suff hend]
              dsimp [suff, suffixPath]
              have hfin : (⟨j_last + (r - j_last), by omega⟩ : Fin (r + 1)) =
                  ⟨r, Nat.lt_succ_self r⟩ := by
                apply Fin.ext
                dsimp
                omega
              rw [hfin, hP2_end]
          · let low : ℕ := if t % 2 = 0 then t else t + 1
            have hlow_even : low % 2 = 0 := by
              dsimp [low]
              by_cases hte : t % 2 = 0
              · rw [if_pos hte]; exact hte
              · rw [if_neg hte]; omega
            have hlow_le : low ≤ 2 * k := by
              dsimp [low]
              by_cases hte : t % 2 = 0
              · rw [if_pos hte]; omega
              · rw [if_neg hte]; omega
            have hlow_ge_t : t ≤ low := by
              dsimp [low]
              by_cases hte : t % 2 = 0
              · rw [if_pos hte]
              · rw [if_neg hte]; omega
            let P_up : ℕ → Prop := fun c =>
              ∃ hc : c ≤ a, ∃ d : ℕ, ∃ hd : d ≤ 2 * k, low ≤ d ∧
                P1 ⟨c, Nat.lt_succ_of_le hc⟩ = S_bar ⟨d, Nat.lt_succ_of_le hd⟩
            have hPup_a : P_up a :=
              ⟨le_rfl, 2 * k, le_rfl, hlow_le, hP1_end.trans hS_end.symm⟩
            rcases exists_first_nat hPup_a with
              ⟨c, hca, ⟨hc_le, d, hd_le, hlow_d, hP1c_eq⟩, hc_min⟩
            have hc_odd : c % 2 = 1 := by
              by_cases hc0 : c = 0
              · exfalso
                have hf0 : (⟨c, Nat.lt_succ_of_le hc_le⟩ : Fin (a + 1)) =
                    ⟨0, Nat.zero_lt_succ a⟩ := Fin.ext hc0
                have hunm : S_bar ⟨d, Nat.lt_succ_of_le hd_le⟩ ∈ unmatchedVertices M' := by
                  rw [← hP1c_eq, hf0]
                  exact hP1.2.1
                by_cases hd0 : d = 0
                · have ht0 : t = 0 := by omega
                  have hdt : (⟨d, Nat.lt_succ_of_le hd_le⟩ : Fin (2 * k + 1)) =
                      ⟨t, Nat.lt_succ_of_lt ht_lt⟩ := Fin.ext (hd0.trans ht0.symm)
                  rw [hdt] at hP1c_eq
                  exact hP1_ne_St c hc_le hP1c_eq
                · by_cases hde : d % 2 = 0
                  · exact hunm _ (alt_even_partner hS (by omega) hd_le hde)
                  · rcases alt_odd_partner hS hd_le (by omega) with ⟨hlt, hmadj⟩
                    have hdeq : (⟨d, Nat.lt_succ_of_le hd_le⟩ : Fin (2 * k + 1)) =
                        ⟨d, Nat.lt_succ_of_lt hlt⟩ := rfl
                    rw [hdeq] at hunm
                    exact hunm _ hmadj
              · by_contra hc_not_odd
                have hc_even : c % 2 = 0 := by omega
                have hM_P1 := alt_even_partner hP1 (d := c) (by omega) hc_le hc_even
                rw [hP1c_eq] at hM_P1
                by_cases hd_eq_low : d = low
                · by_cases hte : t % 2 = 0
                  · have hlow_t : low = t := if_pos hte
                    have hdt : d = t := hd_eq_low.trans hlow_t
                    have hfin : (⟨d, Nat.lt_succ_of_le hd_le⟩ : Fin (2 * k + 1)) =
                        ⟨t, Nat.lt_succ_of_lt ht_lt⟩ := Fin.ext hdt
                    rw [hfin] at hP1c_eq
                    exact hP1_ne_St c hc_le hP1c_eq
                  · have hlow_t1 : low = t + 1 := if_neg hte
                    have hdt1 : d = t + 1 := hd_eq_low.trans hlow_t1
                    have hde : d % 2 = 0 := by omega
                    have hM_S := alt_even_partner hS (d := d) (by omega) hd_le hde
                    have hpart := hM'.2 _ _ _ hM_P1 hM_S
                    have hfin : (⟨d - 1, by omega⟩ : Fin (2 * k + 1)) =
                        ⟨t, Nat.lt_succ_of_lt ht_lt⟩ := by
                      apply Fin.ext
                      dsimp
                      omega
                    rw [hfin] at hpart
                    exact hP1_ne_St (c - 1) (by omega) hpart
                · have hlow_lt_d : low < d := by omega
                  by_cases hde : d % 2 = 0
                  · have hM_S := alt_even_partner hS (d := d) (by omega) hd_le hde
                    have hpart := hM'.2 _ _ _ hM_P1 hM_S
                    exact hc_min (c - 1) (by omega)
                      ⟨by omega, d - 1, by omega, by omega, hpart⟩
                  · rcases alt_odd_partner hS hd_le (by omega) with ⟨hlt, hM_S⟩
                    have hdeq : (⟨d, Nat.lt_succ_of_le hd_le⟩ : Fin (2 * k + 1)) =
                        ⟨d, Nat.lt_succ_of_lt hlt⟩ := rfl
                    rw [hdeq] at hM_P1
                    have hpart := hM'.2 _ _ _ hM_P1 hM_S
                    exact hc_min (c - 1) (by omega)
                      ⟨by omega, d + 1, by omega, by omega, hpart⟩
            by_cases hd_even : d % 2 = 0
            · have htd : t ≤ d := Nat.le_trans hlow_ge_t hlow_d
              let p1_pref := prefixPath P1 hc_le
              let s_down := revSeg S_bar t d htd hd_le
              have hs_down_alt : IsShiftedAlt G' M' c s_down :=
                isShiftedAlt_congr (s₁ := 1) (s₂ := c) (by omega)
                  (revSeg_isShiftedAlt S_bar htd hd_le hd_even hS)
              have hend1 : p1_pref ⟨c, Nat.lt_succ_self c⟩ =
                  s_down ⟨0, Nat.zero_lt_succ (d - t)⟩ := by
                exact hP1c_eq
              have hdisj1 : ∀ (i : Fin c) (j : Fin (d - t)),
                  p1_pref ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠
                    s_down ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
                intro i j heq
                dsimp [p1_pref, s_down, prefixPath, revSeg] at heq
                let u := d - (j.1 + 1)
                by_cases hu_t : u = t
                · have hfin : (⟨d - (j.1 + 1), by omega⟩ : Fin (2 * k + 1)) =
                      ⟨t, Nat.lt_succ_of_lt ht_lt⟩ := Fin.ext hu_t
                  rw [hfin] at heq
                  exact hP1_ne_St i.1 (by omega) heq
                · have hu_ge_low : low ≤ u := by
                    dsimp [low]
                    by_cases hte : t % 2 = 0
                    · rw [if_pos hte]; omega
                    · rw [if_neg hte]; omega
                  exact hc_min i.1 i.2 ⟨by omega, u, by omega, hu_ge_low, heq⟩
              let down := appendGeneral p1_pref s_down
              have hdown_alt : IsAlternatingPath G' M' down :=
                appendGeneral_isAlternatingPath p1_pref s_down
                  (prefixPath_isAlternatingPath P1 hc_le hP1) hs_down_alt hend1 hdisj1
              have hdown_end : down ⟨c + (d - t), Nat.lt_succ_self (c + (d - t))⟩ =
                  S_bar ⟨t, Nat.lt_succ_of_lt ht_lt⟩ := by
                dsimp only [down]
                rw [appendGeneral_last p1_pref s_down hend1]
                dsimp [s_down, revSeg]
                apply congrArg S_bar
                apply Fin.ext
                dsimp
                omega
              by_cases hjr : j_last = r
              · refine ⟨c + (d - t), down, hdown_alt, ?_, by omega⟩
                have hfin : (⟨j0 + 1, Nat.succ_lt_succ hj0_lt⟩ : Fin (r + 1)) =
                    ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hjr
                rw [hdown_end, h_hit_eq, hfin, hP2_end]
              · have hj_lt_r : j_last < r := by omega
                have hj_ev : j_last % 2 = 0 := hj_even_of_lt hj_lt_r
                have hdown_len_ev : (c + (d - t)) % 2 = 0 := by omega
                let suff := suffixPath P2 hj_last_le
                have hsuff_alt : IsShiftedAlt G' M' (c + (d - t)) suff :=
                  isShiftedAlt_congr (s₁ := 0 + j_last) (s₂ := c + (d - t)) (by omega)
                    (suffixPath_isShiftedAlt P2 hj_last_le hP2)
                have hend2 : down ⟨c + (d - t), Nat.lt_succ_self (c + (d - t))⟩ =
                    suff ⟨0, Nat.zero_lt_succ (r - j_last)⟩ := by
                  rw [hdown_end, h_hit_eq]
                  dsimp [suff, suffixPath]
                have hdisj2 : ∀ (i : Fin (c + (d - t))) (j : Fin (r - j_last)),
                    down ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠
                      suff ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
                  intro i j heq
                  dsimp [down] at heq
                  by_cases hic : i.1 ≤ c
                  · rw [appendGeneral_left p1_pref s_down hic] at heq
                    dsimp [p1_pref, prefixPath, suff, suffixPath] at heq
                    by_cases hia : i.1 = a
                    · have hfa : (⟨i.1, by omega⟩ : Fin (a + 1)) =
                          ⟨a, Nat.lt_succ_self a⟩ := Fin.ext hia
                      rw [hfa, hP1_end, ← hP2_start] at heq
                      have hval := congrArg Fin.val (hP2.1 heq)
                      dsimp at hval
                      omega
                    · have hilt : i.1 < a := by omega
                      have hj2_lt : j_last + j.1 < r := by omega
                      have hfin2 : (⟨j_last + (j.1 + 1), by omega⟩ : Fin (r + 1)) =
                          ⟨(j_last + j.1) + 1, Nat.succ_lt_succ hj2_lt⟩ := by
                        apply Fin.ext
                        dsimp
                        omega
                      rw [hfin2] at heq
                      exact h_disj12 ⟨i.1, hilt⟩ ⟨j_last + j.1, hj2_lt⟩ heq
                  · rw [appendGeneral_right p1_pref s_down hic] at heq
                    dsimp [s_down, revSeg, suff, suffixPath] at heq
                    have hu_lt : d - (i.1 - c) < 2 * k := by omega
                    exact h_no_after (j_last + (j.1 + 1)) ⟨by omega, by omega⟩
                      ⟨d - (i.1 - c), hu_lt⟩ heq
                refine ⟨c + (d - t) + (r - j_last), appendGeneral down suff,
                  appendGeneral_isAlternatingPath down suff hdown_alt hsuff_alt hend2 hdisj2,
                  ?_, by omega⟩
                rw [appendGeneral_last down suff hend2]
                dsimp [suff, suffixPath]
                have hfin : (⟨j_last + (r - j_last), by omega⟩ : Fin (r + 1)) =
                    ⟨r, Nat.lt_succ_self r⟩ := by
                  apply Fin.ext
                  dsimp
                  omega
                rw [hfin, hP2_end]
            · have hd_odd : d % 2 = 1 := by omega
              have hd_lt_2k : d < 2 * k := by omega
              have hc_lt_a : c < a := by
                by_contra hca_ge
                have hca_eq : c = a := by omega
                have hfa : (⟨c, Nat.lt_succ_of_le hc_le⟩ : Fin (a + 1)) =
                    ⟨a, Nat.lt_succ_self a⟩ := Fin.ext hca_eq
                rw [hfa, hP1_end, ← hS_end] at hP1c_eq
                have hval := congrArg Fin.val (hS.1 hP1c_eq)
                dsimp at hval
                omega
              let p1_pref := prefixPath P1 hc_le
              let s_up := suffixPath S_bar hd_le
              have hs_up_alt : IsShiftedAlt G' M' c s_up :=
                isShiftedAlt_congr (s₁ := 0 + d) (s₂ := c) (by omega)
                  (suffixPath_isShiftedAlt S_bar hd_le (isAlternatingPath_iff.mp hS).2)
              have hend_up : p1_pref ⟨c, Nat.lt_succ_self c⟩ =
                  s_up ⟨0, Nat.zero_lt_succ (2 * k - d)⟩ := by
                exact hP1c_eq
              have hdisj_up : ∀ (i : Fin c) (j : Fin (2 * k - d)),
                  p1_pref ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠
                    s_up ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
                intro i j heq
                dsimp [p1_pref, s_up, prefixPath, suffixPath] at heq
                exact hc_min i.1 i.2
                  ⟨by omega, d + (j.1 + 1), by omega, by omega, heq⟩
              let S_raw := appendGeneral p1_pref s_up
              have hS_raw_alt : IsAlternatingPath G' M' S_raw :=
                appendGeneral_isAlternatingPath p1_pref s_up
                  (prefixPath_isAlternatingPath P1 hc_le hP1) hs_up_alt hend_up hdisj_up
              let k' : ℕ := (c + (2 * k - d)) / 2
              have hk'_eq : c + (2 * k - d) = 2 * k' := by omega
              let S_new := recastPath hk'_eq S_raw
              have hS_new_alt : IsAlternatingPath G' M' S_new :=
                recastPath_isAlternatingPath hk'_eq S_raw hS_raw_alt
              have hS_new_end : S_new ⟨2 * k', Nat.lt_succ_self (2 * k')⟩ = w := by
                dsimp [S_new, recastPath, S_raw]
                have hfin1 : (⟨2 * k', by omega⟩ : Fin ((c + (2 * k - d)) + 1)) =
                    ⟨c + (2 * k - d), Nat.lt_succ_self (c + (2 * k - d))⟩ :=
                  Fin.ext hk'_eq.symm
                rw [hfin1, appendGeneral_last p1_pref s_up hend_up]
                dsimp [s_up, suffixPath]
                have hfin2 : (⟨d + (2 * k - d), by omega⟩ : Fin (2 * k + 1)) =
                    ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ := by
                  apply Fin.ext
                  dsimp
                  omega
                rw [hfin2, hS_end]
              let Q_new : Fin r → Prop := fun j =>
                ∃ i : Fin (2 * k'), S_new ⟨i.1, Nat.lt_succ_of_lt i.2⟩ =
                  P2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              have himp_Q : ∀ j : Fin r, Q_new j → Q j := by
                intro j ⟨i, hi_eq⟩
                dsimp [S_new, recastPath, S_raw] at hi_eq
                by_cases hic : i.1 ≤ c
                · rw [appendGeneral_left p1_pref s_up hic] at hi_eq
                  dsimp [p1_pref, prefixPath] at hi_eq
                  exact False.elim (h_disj12 ⟨i.1, by omega⟩ j hi_eq)
                · rw [appendGeneral_right p1_pref s_up hic] at hi_eq
                  dsimp [s_up, suffixPath] at hi_eq
                  exact ⟨⟨d + (i.1 - c), by omega⟩, hi_eq⟩
              have hnot_Qnew_j0 : ¬ Q_new ⟨j0, hj0_lt⟩ := by
                rintro ⟨i, hi_eq⟩
                dsimp [S_new, recastPath, S_raw] at hi_eq
                by_cases hic : i.1 ≤ c
                · rw [appendGeneral_left p1_pref s_up hic] at hi_eq
                  dsimp [p1_pref, prefixPath] at hi_eq
                  exact h_disj12 ⟨i.1, by omega⟩ ⟨j0, hj0_lt⟩ hi_eq
                · rw [appendGeneral_right p1_pref s_up hic] at hi_eq
                  dsimp [s_up, suffixPath] at hi_eq
                  rw [← h_hit_eq] at hi_eq
                  have hval := congrArg Fin.val (hS.1 hi_eq)
                  dsimp at hval
                  omega
              have hlt_cnt : countPred Q_new < countPred Q :=
                countPred_lt_of_imp_of_witness himp_Q
                  ⟨⟨j0, hj0_lt⟩, hnot_Qnew_j0, ⟨i_stem, h_hit_eq⟩⟩
              have hcntQ : countPred Q ≤ b + 1 := hcnt
              have hcnt_new : countPred Q_new ≤ b := by omega
              exact ih k' S_new hS_new_alt hS_new_end hcnt_new
        · have hP2_shift : IsShiftedAlt G' M' (2 * k) P2 :=
            isShiftedAlt_congr (s₁ := 0) (s₂ := 2 * k) (by omega) hP2
          refine ⟨2 * k + r, appendGeneral S_bar P2,
            appendGeneral_isAlternatingPath S_bar P2 hS hP2_shift (hS_end.trans hP2_start.symm)
              (fun i j heq => hhit ⟨j, i, heq⟩),
            (appendGeneral_last S_bar P2 (hS_end.trans hP2_start.symm)).trans hP2_end,
            by omega⟩

/-! ### Contracted graph `G / B` and blossom reduction -/

private lemma contractGraph_adj_some_some {V : Type} (H : SimpleGraph V) (B : Set V)
    (u w : { x : V // x ∉ B }) :
    (contractGraph H B).Adj (some u) (some w) ↔ H.Adj u.1 w.1 := by
  unfold contractGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact H.adj_symm h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    cases heq
    exact H.irrefl h

private lemma contractGraph_adj_some_none {V : Type} (H : SimpleGraph V) (B : Set V)
    (u : { x : V // x ∉ B }) :
    (contractGraph H B).Adj (some u) none ↔ ∃ b ∈ B, H.Adj u.1 b := by
  unfold contractGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨b, hb, h⟩ | ⟨b, hb, h⟩⟩
    · exact ⟨b, hb, h⟩
    · exact ⟨b, hb, H.adj_symm h⟩
  · rintro ⟨b, hb, h⟩
    refine ⟨?_, Or.inl ⟨b, hb, h⟩⟩
    intro heq
    cases heq

private lemma contractGraph_adj_none_some {V : Type} (H : SimpleGraph V) (B : Set V)
    (w : { x : V // x ∉ B }) :
    (contractGraph H B).Adj none (some w) ↔ ∃ b ∈ B, H.Adj w.1 b := by
  rw [SimpleGraph.adj_comm, contractGraph_adj_some_none]

private lemma some_unmatched {V : Type} {M : SimpleGraph V} {B : Set V}
    (u : { x : V // x ∉ B }) (hu : u.1 ∈ unmatchedVertices M) :
    some u ∈ unmatchedVertices (contractGraph M B) := by
  intro y hy
  cases y with
  | none =>
    rcases (contractGraph_adj_some_none M B u).mp hy with ⟨b, _, hmb⟩
    exact hu b hmb
  | some w =>
    exact hu w.1 ((contractGraph_adj_some_some M B u w).mp hy)

private lemma cyc_pos_matched_in_B {V : Type} {M : SimpleGraph V} {B : Set V} {r : ℕ}
    {cyc : Fin (2 * r + 1) → V}
    (hB_eq : B = { u : V | ∃ j : Fin (2 * r + 1), cyc j = u })
    (hcyc_alt : ∀ j : Fin (2 * r),
      (M.Adj (cyc ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (cyc ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ↔
        j.1 % 2 = 1))
    (j : Fin (2 * r + 1)) (hj : 1 ≤ j.1) :
    ∃ b' ∈ B, M.Adj (cyc j) b' := by
  by_cases hodd : j.1 % 2 = 1
  · have hjlt : j.1 < 2 * r := by omega
    have hadj : M.Adj (cyc ⟨j.1, Nat.lt_succ_of_lt hjlt⟩)
        (cyc ⟨j.1 + 1, Nat.succ_lt_succ hjlt⟩) :=
      (hcyc_alt ⟨j.1, hjlt⟩).mpr hodd
    have hjeq : (⟨j.1, Nat.lt_succ_of_lt hjlt⟩ : Fin (2 * r + 1)) = j := Fin.ext rfl
    rw [hjeq] at hadj
    refine ⟨cyc ⟨j.1 + 1, Nat.succ_lt_succ hjlt⟩, ?_, hadj⟩
    rw [hB_eq]
    exact ⟨⟨j.1 + 1, Nat.succ_lt_succ hjlt⟩, rfl⟩
  · have hmlt : j.1 - 1 < 2 * r := by omega
    have hmod : (j.1 - 1) % 2 = 1 := by omega
    have hadj : M.Adj (cyc ⟨j.1 - 1, Nat.lt_succ_of_lt hmlt⟩)
        (cyc ⟨j.1 - 1 + 1, Nat.succ_lt_succ hmlt⟩) :=
      (hcyc_alt ⟨j.1 - 1, hmlt⟩).mpr hmod
    have hjeq : (⟨j.1 - 1 + 1, Nat.succ_lt_succ hmlt⟩ : Fin (2 * r + 1)) = j := by
      apply Fin.ext
      dsimp
      omega
    rw [hjeq] at hadj
    refine ⟨cyc ⟨j.1 - 1, Nat.lt_succ_of_lt hmlt⟩, ?_, M.adj_symm hadj⟩
    rw [hB_eq]
    exact ⟨⟨j.1 - 1, Nat.lt_succ_of_lt hmlt⟩, rfl⟩

private lemma blossom_cross_base {V : Type} {G M : SimpleGraph V} (hM : IsMatching G M)
    {B : Set V} {k r : ℕ} {stem : Fin (2 * k + 1) → V} {cyc : Fin (2 * r + 1) → V}
    (hbase : cyc ⟨0, Nat.zero_lt_succ (2 * r)⟩ = stem ⟨2 * k, Nat.lt_succ_self (2 * k)⟩)
    (hB_eq : B = { u : V | ∃ j : Fin (2 * r + 1), cyc j = u })
    (hcyc_alt : ∀ j : Fin (2 * r),
      (M.Adj (cyc ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (cyc ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ↔
        j.1 % 2 = 1))
    {u b : V} (hu : u ∉ B) (hb : b ∈ B) (hub : M.Adj u b) :
    b = stem ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ := by
  have hb' : ∃ j : Fin (2 * r + 1), cyc j = b := by
    rw [hB_eq] at hb
    exact hb
  rcases hb' with ⟨j, rfl⟩
  by_cases hj0 : j.1 = 0
  · have hjeq : j = ⟨0, Nat.zero_lt_succ (2 * r)⟩ := Fin.ext hj0
    rw [hjeq, hbase]
  · have hj1 : 1 ≤ j.1 := by omega
    rcases cyc_pos_matched_in_B hB_eq hcyc_alt j hj1 with ⟨b', hb'_mem, hadj'⟩
    have hub' : u = b' := hM.2 (cyc j) u b' (M.adj_symm hub) hadj'
    rw [hub'] at hu
    exact False.elim (hu hb'_mem)

private lemma contract_isMatching {V : Type} {G M : SimpleGraph V} (hM : IsMatching G M)
    {B : Set V} (hB : IsBlossom G M B) :
    IsMatching (contractGraph G B) (contractGraph M B) := by
  rcases hB with ⟨k, r, _, stem, cyc, hstem, _, hbase, hB_eq, _, _, _, hcyc_alt, _⟩
  refine ⟨?_, ?_⟩
  · intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact False.elim ((contractGraph M B).irrefl hxy)
      | some w =>
        rcases (contractGraph_adj_none_some M B w).mp hxy with ⟨b, hb, hmb⟩
        exact (contractGraph_adj_none_some G B w).mpr ⟨b, hb, hM.1 hmb⟩
    | some u =>
      cases y with
      | none =>
        rcases (contractGraph_adj_some_none M B u).mp hxy with ⟨b, hb, hmb⟩
        exact (contractGraph_adj_some_none G B u).mpr ⟨b, hb, hM.1 hmb⟩
      | some w =>
        exact (contractGraph_adj_some_some G B u w).mpr
          (hM.1 ((contractGraph_adj_some_some M B u w).mp hxy))
  · intro x y₁ y₂ h1 h2
    cases x with
    | none =>
      cases y₁ with
      | none => exact False.elim ((contractGraph M B).irrefl h1)
      | some w₁ =>
        cases y₂ with
        | none => exact False.elim ((contractGraph M B).irrefl h2)
        | some w₂ =>
          rcases (contractGraph_adj_none_some M B w₁).mp h1 with ⟨b₁, hb₁, hm₁⟩
          rcases (contractGraph_adj_none_some M B w₂).mp h2 with ⟨b₂, hb₂, hm₂⟩
          have heq1 := blossom_cross_base hM hbase hB_eq hcyc_alt w₁.2 hb₁ hm₁
          have heq2 := blossom_cross_base hM hbase hB_eq hcyc_alt w₂.2 hb₂ hm₂
          rw [heq1] at hm₁
          rw [heq2] at hm₂
          have hw : w₁.1 = w₂.1 :=
            hM.2 (stem ⟨2 * k, Nat.lt_succ_self (2 * k)⟩) w₁.1 w₂.1
              (M.adj_symm hm₁) (M.adj_symm hm₂)
          exact congrArg some (Subtype.ext hw)
    | some u =>
      cases y₁ with
      | none =>
        rcases (contractGraph_adj_some_none M B u).mp h1 with ⟨b₁, hb₁, hm₁⟩
        cases y₂ with
        | none => rfl
        | some w₂ =>
          have hm₂ := (contractGraph_adj_some_some M B u w₂).mp h2
          have hbw : b₁ = w₂.1 := hM.2 u.1 b₁ w₂.1 hm₁ hm₂
          rw [hbw] at hb₁
          exact False.elim (w₂.2 hb₁)
      | some w₁ =>
        have hm₁ := (contractGraph_adj_some_some M B u w₁).mp h1
        cases y₂ with
        | none =>
          rcases (contractGraph_adj_some_none M B u).mp h2 with ⟨b₂, hb₂, hm₂⟩
          have hwb : w₁.1 = b₂ := hM.2 u.1 w₁.1 b₂ hm₁ hm₂
          rw [← hwb] at hb₂
          exact False.elim (w₁.2 hb₂)
        | some w₂ =>
          have hm₂ := (contractGraph_adj_some_some M B u w₂).mp h2
          exact congrArg some (Subtype.ext (hM.2 u.1 w₁.1 w₂.1 hm₁ hm₂))

private lemma main_proof (V : Type) (G M : SimpleGraph V) (hM_max : IsMaximalMatching G M)
    (B : Set V) (hB : IsBlossom G M B) (v : V) (hv : v ∉ B)
    (n : ℕ) (p : Fin (n + 1) → V) (hp : IsAlternatingPath G M p)
    (hpv : p ⟨n, Nat.lt_succ_self n⟩ = v) :
    ∃ (m : ℕ) (q : Fin (m + 1) → ContractVert V B),
      IsAlternatingPath (contractGraph G B) (contractGraph M B) q ∧
      q ⟨m, Nat.lt_succ_self m⟩ = some ⟨v, hv⟩ ∧
      m % 2 = n % 2 := by
  have hM : IsMatching G M := hM_max.1
  have hM' : IsMatching (contractGraph G B) (contractGraph M B) := contract_isMatching hM hB
  by_cases h_hitB : ∃ idx : Fin (n + 1), p idx ∈ B
  · rcases h_hitB with ⟨idx0, hidx0⟩
    have hn_pos : 1 ≤ n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      have hfin : idx0 = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        omega
      rw [hfin, hpv] at hidx0
      exact hv hidx0
    let PB : ℕ → Prop := fun i => ∃ hi : i ≤ n, p ⟨i, Nat.lt_succ_of_le hi⟩ ∈ B
    have hPB0 : PB idx0.1 := ⟨Nat.le_of_lt_succ idx0.2, hidx0⟩
    rcases exists_first_nat hPB0 with ⟨a, _, ⟨ha_le_n, hpa_B⟩, ha_min⟩
    have hPBa : PB a := ⟨ha_le_n, hpa_B⟩
    rcases exists_last_nat (P := PB) n ha_le_n hPBa with
      ⟨b, hb_le_n, hab, ⟨_, hpb_B⟩, hb_max⟩
    have hb_lt_n : b < n := by
      by_contra hbn
      have hbeq : b = n := by omega
      have hfin : (⟨b, Nat.lt_succ_of_le hb_le_n⟩ : Fin (n + 1)) =
          ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hbeq
      rw [hfin, hpv] at hpb_B
      exact hv hpb_B
    have hp_out_before : ∀ i : ℕ, (hi : i < a) →
        p ⟨i, Nat.lt_succ_of_le (by omega : i ≤ n)⟩ ∉ B :=
      fun i hi hmem => ha_min i hi ⟨by omega, hmem⟩
    have hp_out_after : ∀ i : ℕ, (hi : b < i ∧ i ≤ n) →
        p ⟨i, Nat.lt_succ_of_le hi.2⟩ ∉ B :=
      fun i ⟨hbi, hin⟩ hmem => hb_max i hbi hin ⟨hin, hmem⟩
    rcases hB with ⟨k, r, _, stem, cyc, hstem, _, hbase, hB_eq, hstem_disj, _, _, hcyc_alt, _⟩
    have hbase_mem_B : stem ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ ∈ B := by
      rw [hB_eq]
      exact ⟨⟨0, Nat.zero_lt_succ (2 * r)⟩, hbase⟩
    by_cases hk0 : k = 0
    · have hno_cross : ∀ u : V, u ∉ B → ∀ b' ∈ B, ¬ M.Adj u b' := by
        intro u hu b' hb' hm
        have hbeq := blossom_cross_base hM hbase hB_eq hcyc_alt hu hb' hm
        rw [hbeq] at hm
        have h0fin : (⟨2 * k, Nat.lt_succ_self (2 * k)⟩ : Fin (2 * k + 1)) =
            ⟨0, Nat.zero_lt_succ (2 * k)⟩ := Fin.ext (by omega)
        rw [h0fin] at hm
        exact hstem.2.1 u (M.adj_symm hm)
      have hnone_unm : (none : ContractVert V B) ∈ unmatchedVertices (contractGraph M B) := by
        intro y hy
        cases y with
        | none => exact (contractGraph M B).irrefl hy
        | some w =>
          rcases (contractGraph_adj_none_some M B w).mp hy with ⟨b', hb', hmb⟩
          exact hno_cross w.1 w.2 b' hb' hmb
      have hb_even : b % 2 = 0 := by
        by_contra hb_odd
        have hmod1 : b % 2 = 1 := by omega
        have hmb := (hp.2.2.2 ⟨b, hb_lt_n⟩).mpr hmod1
        exact hno_cross (p ⟨b + 1, Nat.succ_lt_succ hb_lt_n⟩)
          (hp_out_after (b + 1) ⟨by omega, by omega⟩)
          (p ⟨b, Nat.lt_succ_of_lt hb_lt_n⟩) hpb_B (M.adj_symm hmb)
      let q : Fin ((n - b) + 1) → ContractVert V B := fun idx =>
        if h : idx.1 = 0 then
          none
        else
          some ⟨p ⟨b + idx.1, by omega⟩, hp_out_after (b + idx.1) ⟨by omega, by omega⟩⟩
      refine ⟨n - b, q, ⟨?_, ?_, ?_, ?_⟩, ?_, by omega⟩
      · intro x y hxy
        dsimp [q] at hxy
        by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
        · exact Fin.ext (hx0.trans hy0.symm)
        · rw [dif_pos hx0, dif_neg hy0] at hxy; cases hxy
        · rw [dif_neg hx0, dif_pos hy0] at hxy; cases hxy
        · rw [dif_neg hx0, dif_neg hy0] at hxy
          have hval := congrArg Subtype.val (Option.some.inj hxy)
          dsimp at hval
          have hfin := congrArg Fin.val (hp.1 hval)
          dsimp at hfin
          exact Fin.ext (by omega)
      · dsimp [q]
        try rw [dif_pos rfl]
        exact hnone_unm
      · intro i
        dsimp [q]
        by_cases hi0 : i.1 = 0
        · rw [dif_pos hi0]; try rw [dif_neg (Nat.succ_ne_zero i.1)]
          refine (contractGraph_adj_none_some G B _).mpr ⟨p ⟨b, Nat.lt_succ_of_lt hb_lt_n⟩, hpb_B, ?_⟩
          have hadj := G.adj_symm (hp.2.2.1 ⟨b, hb_lt_n⟩)
          have hfin : (⟨b + (i.1 + 1), by omega⟩ : Fin (n + 1)) =
              ⟨b + 1, Nat.succ_lt_succ hb_lt_n⟩ := by
            apply Fin.ext
            dsimp
            omega
          change G.Adj (p ⟨b + (i.1 + 1), by omega⟩) (p ⟨b, by omega⟩)
          rw [hfin]
          exact hadj
        · rw [dif_neg hi0]; try rw [dif_neg (Nat.succ_ne_zero i.1)]
          refine (contractGraph_adj_some_some G B _ _).mpr ?_
          have hadj := hp.2.2.1 ⟨b + i.1, by omega⟩
          have hfin : (⟨b + (i.1 + 1), by omega⟩ : Fin (n + 1)) =
              ⟨b + i.1 + 1, Nat.succ_lt_succ (by omega : b + i.1 < n)⟩ := by
            apply Fin.ext
            dsimp
            omega
          change G.Adj (p ⟨b + i.1, by omega⟩) (p ⟨b + (i.1 + 1), by omega⟩)
          rw [hfin]
          exact hadj
      · intro i
        dsimp [q]
        by_cases hi0 : i.1 = 0
        · rw [dif_pos hi0]; try rw [dif_neg (Nat.succ_ne_zero i.1)]
          constructor
          · intro hmb
            rcases (contractGraph_adj_none_some M B _).mp hmb with ⟨b', hb', hm⟩
            exact False.elim
              (hno_cross _ (hp_out_after (b + (i.1 + 1)) ⟨by omega, by omega⟩) b' hb' hm)
          · intro hmod; omega
        · rw [dif_neg hi0]; try rw [dif_neg (Nat.succ_ne_zero i.1)]
          refine (contractGraph_adj_some_some M B _ _).trans ?_
          change M.Adj (p ⟨b + i.1, by omega⟩) (p ⟨b + (i.1 + 1), by omega⟩) ↔ i.1 % 2 = 1
          have halt := hp.2.2.2 ⟨b + i.1, by omega⟩
          dsimp at halt
          have hfin : (⟨b + (i.1 + 1), by omega⟩ : Fin (n + 1)) =
              ⟨b + i.1 + 1, Nat.succ_lt_succ (by omega : b + i.1 < n)⟩ := by
            apply Fin.ext
            dsimp
            omega
          rw [hfin, halt]
          constructor <;> (intro hmod; omega)
      · dsimp [q]
        rw [dif_neg (by omega : n - b ≠ 0)]
        apply congrArg some
        apply Subtype.ext
        dsimp
        have hfin : (⟨b + (n - b), by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hfin, hpv]
    · have hk_pos : 1 ≤ k := by omega
      have hM_stem_last : M.Adj (stem ⟨2 * k - 1, by omega⟩)
          (stem ⟨2 * k, Nat.lt_succ_self (2 * k)⟩) := by
        have hlt : 2 * k - 1 < 2 * k := by omega
        have hadj := (hstem.2.2.2 ⟨2 * k - 1, hlt⟩).mpr (by dsimp; omega)
        have hfin : (⟨2 * k - 1 + 1, Nat.succ_lt_succ hlt⟩ : Fin (2 * k + 1)) =
            ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hfin] at hadj
        exact hadj
      have hunique_cross : ∀ u : V, u ∉ B → ∀ b' ∈ B, M.Adj u b' →
          u = stem ⟨2 * k - 1, by omega⟩ := by
        intro u hu b' hb' hm
        have hbeq := blossom_cross_base hM hbase hB_eq hcyc_alt hu hb' hm
        rw [hbeq] at hm
        exact hM.2 (stem ⟨2 * k, Nat.lt_succ_self (2 * k)⟩) u (stem ⟨2 * k - 1, by omega⟩)
          (M.adj_symm hm) (M.adj_symm hM_stem_last)
      have ha_pos : 1 ≤ a := by
        by_contra ha0
        have ha_eq0 : a = 0 := by omega
        have hfin : (⟨a, Nat.lt_succ_of_le ha_le_n⟩ : Fin (n + 1)) =
            ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext ha_eq0
        rw [hfin] at hpa_B
        rw [hB_eq] at hpa_B
        rcases hpa_B with ⟨j, hjeq⟩
        by_cases hj0 : j.1 = 0
        · have hjfin : j = ⟨0, Nat.zero_lt_succ (2 * r)⟩ := Fin.ext hj0
          rw [hjfin, hbase] at hjeq
          exact hp.2.1 (stem ⟨2 * k - 1, by omega⟩) (hjeq ▸ M.adj_symm hM_stem_last)
        · rcases cyc_pos_matched_in_B hB_eq hcyc_alt j (by omega) with ⟨b', _, hmb'⟩
          exact hp.2.1 b' (hjeq ▸ hmb')
      let S_bar : Fin (2 * k + 1) → ContractVert V B := fun idx =>
        if h : idx.1 < 2 * k then
          some ⟨stem ⟨idx.1, Nat.lt_succ_of_lt h⟩, hstem_disj ⟨idx.1, h⟩⟩
        else
          none
      have hS_bar_alt : IsAlternatingPath (contractGraph G B) (contractGraph M B) S_bar := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x y hxy
          dsimp [S_bar] at hxy
          by_cases hx : x.1 < 2 * k <;> by_cases hy : y.1 < 2 * k
          · rw [dif_pos hx, dif_pos hy] at hxy
            have hsub := Option.some.inj hxy
            have hval := congrArg Subtype.val hsub
            dsimp at hval
            exact Fin.ext (congrArg Fin.val (hstem.1 hval))
          · rw [dif_pos hx, dif_neg hy] at hxy; cases hxy
          · rw [dif_neg hx, dif_pos hy] at hxy; cases hxy
          · exact Fin.ext (by omega)
        · have hS_0 : S_bar ⟨0, Nat.zero_lt_succ (2 * k)⟩ =
              some ⟨stem ⟨0, Nat.zero_lt_succ (2 * k)⟩, hstem_disj ⟨0, by omega⟩⟩ :=
            dif_pos (by omega : (0 : ℕ) < 2 * k)
          rw [hS_0]
          exact some_unmatched _ hstem.2.1
        · intro i
          dsimp [S_bar]
          rw [dif_pos i.2]
          by_cases hi1 : i.1 + 1 < 2 * k
          · rw [dif_pos hi1]
            exact (contractGraph_adj_some_some G B _ _).mpr (hstem.2.2.1 i)
          · rw [dif_neg hi1]
            refine (contractGraph_adj_some_none G B _).mpr
              ⟨stem ⟨2 * k, Nat.lt_succ_self (2 * k)⟩, hbase_mem_B, ?_⟩
            have hadj := hstem.2.2.1 i
            have hfin : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (2 * k + 1)) =
                ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ := by
              apply Fin.ext
              dsimp
              omega
            rw [hfin] at hadj
            exact hadj
        · intro i
          dsimp [S_bar]
          rw [dif_pos i.2]
          by_cases hi1 : i.1 + 1 < 2 * k
          · rw [dif_pos hi1, contractGraph_adj_some_some M B]
            exact hstem.2.2.2 i
          · rw [dif_neg hi1]
            have hi_eq : i.1 = 2 * k - 1 := by omega
            constructor
            · intro _; omega
            · intro _
              refine (contractGraph_adj_some_none M B _).mpr
                ⟨stem ⟨2 * k, Nat.lt_succ_self (2 * k)⟩, hbase_mem_B, ?_⟩
              have hfin : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (2 * k + 1)) =
                  ⟨2 * k - 1, by omega⟩ := Fin.ext hi_eq
              change M.Adj (stem ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (stem ⟨2 * k, Nat.lt_succ_self (2 * k)⟩)
              rw [hfin]
              exact hM_stem_last
      have hS_bar_end : S_bar ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ = none := by
        dsimp [S_bar]
        exact dif_neg (Nat.lt_irrefl (2 * k))
      let P1 : Fin (a + 1) → ContractVert V B := fun idx =>
        if h : idx.1 < a then
          some ⟨p ⟨idx.1, by omega⟩, hp_out_before idx.1 h⟩
        else
          none
      have hP1_alt : IsAlternatingPath (contractGraph G B) (contractGraph M B) P1 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x y hxy
          dsimp [P1] at hxy
          by_cases hx : x.1 < a <;> by_cases hy : y.1 < a
          · rw [dif_pos hx, dif_pos hy] at hxy
            have hval := congrArg Subtype.val (Option.some.inj hxy)
            dsimp at hval
            have h := congrArg Fin.val (hp.1 hval); dsimp at h; exact Fin.ext h
          · rw [dif_pos hx, dif_neg hy] at hxy; cases hxy
          · rw [dif_neg hx, dif_pos hy] at hxy; cases hxy
          · exact Fin.ext (by omega)
        · have hP1_0 : P1 ⟨0, Nat.zero_lt_succ a⟩ =
              some ⟨p ⟨0, Nat.zero_lt_succ n⟩, hp_out_before 0 (by omega)⟩ :=
            dif_pos (by omega : (0 : ℕ) < a)
          rw [hP1_0]
          exact some_unmatched _ hp.2.1
        · intro i
          dsimp [P1]
          rw [dif_pos i.2]
          by_cases hi1 : i.1 + 1 < a
          · rw [dif_pos hi1]
            exact (contractGraph_adj_some_some G B _ _).mpr (hp.2.2.1 ⟨i.1, by omega⟩)
          · rw [dif_neg hi1]
            refine (contractGraph_adj_some_none G B _).mpr
              ⟨p ⟨a, Nat.lt_succ_of_le ha_le_n⟩, hpa_B, ?_⟩
            have hadj := hp.2.2.1 ⟨i.1, by omega⟩
            have hfin : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) =
                ⟨a, Nat.lt_succ_of_le ha_le_n⟩ := by
              apply Fin.ext
              dsimp
              omega
            rw [hfin] at hadj
            exact hadj
        · intro i
          dsimp [P1]
          rw [dif_pos i.2]
          by_cases hi1 : i.1 + 1 < a
          · rw [dif_pos hi1, contractGraph_adj_some_some M B]
            exact hp.2.2.2 ⟨i.1, by omega⟩
          · rw [dif_neg hi1]
            have hi_eq : i.1 = a - 1 := by omega
            constructor
            · intro hmb
              rcases (contractGraph_adj_some_none M B _).mp hmb with ⟨b', hb', hm⟩
              by_contra hnot_odd
              by_cases hi0 : i.1 = 0
              · have hfin0 : (⟨i.1, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ :=
                  Fin.ext hi0
                change M.Adj (p ⟨i.1, by omega⟩) b' at hm
                rw [hfin0] at hm
                exact hp.2.1 b' hm
              · have hM_prev := alt_even_partner hp (d := i.1) (by omega) (by omega) (by omega)
                have hpeq := hM.2 (p ⟨i.1, by omega⟩) (p ⟨i.1 - 1, by omega⟩) b' hM_prev hm
                rw [← hpeq] at hb'
                exact hp_out_before (i.1 - 1) (by omega) hb'
            · intro hodd
              refine (contractGraph_adj_some_none M B _).mpr
                ⟨p ⟨a, Nat.lt_succ_of_le ha_le_n⟩, hpa_B, ?_⟩
              have hadj := (hp.2.2.2 ⟨i.1, by omega⟩).mpr hodd
              have hfin : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) =
                  ⟨a, Nat.lt_succ_of_le ha_le_n⟩ := by
                apply Fin.ext
                dsimp
                omega
              rw [hfin] at hadj
              exact hadj
      have hP1_end : P1 ⟨a, Nat.lt_succ_self a⟩ = none := by
        dsimp [P1]
        exact dif_neg (Nat.lt_irrefl a)
      -- Check parallel-edge collapse at b when b is even and p (b + 1) = stem (2 * k - 1):
      by_cases hcollapse : b % 2 = 0 ∧
          (contractGraph M B).Adj none
            (some ⟨p ⟨b + 1, Nat.succ_lt_succ hb_lt_n⟩,
              hp_out_after (b + 1) ⟨by omega, by omega⟩⟩)
      · rcases hcollapse with ⟨hb_ev, hmb_coll⟩
        rcases (contractGraph_adj_none_some M B _).mp hmb_coll with ⟨b', hb', hm_b1⟩
        have hpb1_eq : p ⟨b + 1, Nat.succ_lt_succ hb_lt_n⟩ =
            stem ⟨2 * k - 1, by omega⟩ :=
          hunique_cross _ (hp_out_after (b + 1) ⟨by omega, by omega⟩) b' hb' hm_b1
        have hb1_eq_n : b + 1 = n := by
          by_contra hb1_ne
          have hb1_lt : b + 1 < n := by omega
          have hM_next := (hp.2.2.2 ⟨b + 1, hb1_lt⟩).mpr (by dsimp; omega)
          have hpb2_eq : p ⟨b + 1 + 1, Nat.succ_lt_succ hb1_lt⟩ = b' :=
            hM.2 (p ⟨b + 1, Nat.succ_lt_succ hb_lt_n⟩) _ b' hM_next hm_b1
          rw [← hpb2_eq] at hb'
          exact hp_out_after (b + 1 + 1) ⟨by omega, by omega⟩ hb'
        let q_stem := prefixPath S_bar (by omega : 2 * k - 1 ≤ 2 * k)
        refine ⟨2 * k - 1, q_stem,
          prefixPath_isAlternatingPath S_bar (by omega) hS_bar_alt, ?_, by omega⟩
        dsimp [q_stem, prefixPath, S_bar]
        rw [dif_pos (by omega : 2 * k - 1 < 2 * k)]
        apply congrArg some
        apply Subtype.ext
        dsimp
        rw [← hpb1_eq]
        have hfin : (⟨b + 1, Nat.succ_lt_succ hb_lt_n⟩ : Fin (n + 1)) =
            ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hb1_eq_n
        rw [hfin, hpv]
      · let P2 : Fin ((n - b) + 1) → ContractVert V B := fun idx =>
          if h : idx.1 = 0 then
            none
          else
            some ⟨p ⟨b + idx.1, by omega⟩, hp_out_after (b + idx.1) ⟨by omega, by omega⟩⟩
        have hP2_start : P2 ⟨0, Nat.zero_lt_succ (n - b)⟩ = none := by
          dsimp [P2]
        have hP2_end : P2 ⟨n - b, Nat.lt_succ_self (n - b)⟩ = some ⟨v, hv⟩ := by
          dsimp [P2]
          rw [dif_neg (by omega : n - b ≠ 0)]
          apply congrArg some
          apply Subtype.ext
          dsimp
          have hfin : (⟨b + (n - b), by omega⟩ : Fin (n + 1)) =
              ⟨n, Nat.lt_succ_self n⟩ := by
            apply Fin.ext
            dsimp
            omega
          rw [hfin, hpv]
        have hP2_shift : IsShiftedAlt (contractGraph G B) (contractGraph M B) b P2 := by
          refine ⟨?_, ?_, ?_⟩
          · intro x y hxy
            dsimp [P2] at hxy
            by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
            · exact Fin.ext (hx0.trans hy0.symm)
            · rw [dif_pos hx0, dif_neg hy0] at hxy; cases hxy
            · rw [dif_neg hx0, dif_pos hy0] at hxy; cases hxy
            · rw [dif_neg hx0, dif_neg hy0] at hxy
              have hval := congrArg Subtype.val (Option.some.inj hxy)
              dsimp at hval
              have hfin := congrArg Fin.val (hp.1 hval)
              dsimp at hfin
              exact Fin.ext (by omega)
          · intro i
            dsimp [P2]
            by_cases hi0 : i.1 = 0
            · rw [dif_pos hi0]; try rw [dif_neg (Nat.succ_ne_zero i.1)]
              refine (contractGraph_adj_none_some G B _).mpr
                ⟨p ⟨b, Nat.lt_succ_of_lt hb_lt_n⟩, hpb_B, ?_⟩
              have hadj := G.adj_symm (hp.2.2.1 ⟨b, hb_lt_n⟩)
              have hfin : (⟨b + (i.1 + 1), by omega⟩ : Fin (n + 1)) =
                  ⟨b + 1, Nat.succ_lt_succ hb_lt_n⟩ := by
                apply Fin.ext
                dsimp
                omega
              change G.Adj (p ⟨b + (i.1 + 1), by omega⟩) (p ⟨b, by omega⟩)
              rw [hfin]
              exact hadj
            · rw [dif_neg hi0]; try rw [dif_neg (Nat.succ_ne_zero i.1)]
              refine (contractGraph_adj_some_some G B _ _).mpr ?_
              have hadj := hp.2.2.1 ⟨b + i.1, by omega⟩
              have hfin : (⟨b + (i.1 + 1), by omega⟩ : Fin (n + 1)) =
                  ⟨b + i.1 + 1, Nat.succ_lt_succ (by omega : b + i.1 < n)⟩ := by
                apply Fin.ext
                dsimp
                omega
              change G.Adj (p ⟨b + i.1, by omega⟩) (p ⟨b + (i.1 + 1), by omega⟩)
              rw [hfin]
              exact hadj
          · intro i
            dsimp [P2]
            by_cases hi0 : i.1 = 0
            · rw [dif_pos hi0]; try rw [dif_neg (Nat.succ_ne_zero i.1)]
              have hsub_eq : (⟨p ⟨b + (i.1 + 1), by omega⟩,
                  hp_out_after (b + (i.1 + 1)) ⟨by omega, by omega⟩⟩ : { x : V // x ∉ B }) =
                  ⟨p ⟨b + 1, Nat.succ_lt_succ hb_lt_n⟩,
                    hp_out_after (b + 1) ⟨by omega, by omega⟩⟩ := by
                apply Subtype.ext
                dsimp
                apply congrArg p
                apply Fin.ext
                dsimp
                omega
              rw [hsub_eq]
              by_cases hbe : b % 2 = 0
              · constructor
                · intro hmadj
                  exact False.elim (hcollapse ⟨hbe, hmadj⟩)
                · intro hmod; omega
              · have hbo : b % 2 = 1 := by omega
                constructor
                · intro _; omega
                · intro _
                  refine (contractGraph_adj_none_some M B _).mpr
                    ⟨p ⟨b, Nat.lt_succ_of_lt hb_lt_n⟩, hpb_B, ?_⟩
                  exact M.adj_symm ((hp.2.2.2 ⟨b, hb_lt_n⟩).mpr hbo)
            · rw [dif_neg hi0]; try rw [dif_neg (Nat.succ_ne_zero i.1)]
              refine (contractGraph_adj_some_some M B _ _).trans ?_
              change M.Adj (p ⟨b + i.1, by omega⟩) (p ⟨b + (i.1 + 1), by omega⟩) ↔
                (b + i.1) % 2 = 1
              have halt := hp.2.2.2 ⟨b + i.1, by omega⟩
              have hfin : (⟨b + (i.1 + 1), by omega⟩ : Fin (n + 1)) =
                  ⟨b + i.1 + 1, Nat.succ_lt_succ (by omega : b + i.1 < n)⟩ := by
                apply Fin.ext
                dsimp
                omega
              rw [hfin]
              exact halt
        have h_disj12 : ∀ (i : Fin a) (j : Fin (n - b)),
            P1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ P2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
          intro i j heq
          dsimp [P1, P2] at heq
          rw [dif_pos i.2] at heq; try rw [dif_neg (Nat.succ_ne_zero j.1)] at heq
          have hval := congrArg Subtype.val (Option.some.inj heq)
          dsimp at hval
          have hfin := congrArg Fin.val (hp.1 hval)
          dsimp at hfin
          omega
        by_cases hab_par : a % 2 = b % 2
        · have hP2_shift_a : IsShiftedAlt (contractGraph G B) (contractGraph M B) a P2 :=
            isShiftedAlt_congr hab_par.symm hP2_shift
          refine ⟨a + (n - b), appendGeneral P1 P2,
            appendGeneral_isAlternatingPath P1 P2 hP1_alt hP2_shift_a
              (hP1_end.trans hP2_start.symm) h_disj12,
            (appendGeneral_last P1 P2 (hP1_end.trans hP2_start.symm)).trans hP2_end,
            by omega⟩
        · have ha_even_b_odd_imp : ¬ (a % 2 = 0 ∧ b % 2 = 1) := by
            rintro ⟨hae, hbo⟩
            have hM_in := alt_even_partner hp (d := a) ha_pos ha_le_n hae
            have hpa1_eq : p ⟨a - 1, by omega⟩ = stem ⟨2 * k - 1, by omega⟩ :=
              hunique_cross _ (hp_out_before (a - 1) (by omega))
                (p ⟨a, Nat.lt_succ_of_le ha_le_n⟩) hpa_B (M.adj_symm hM_in)
            have hM_out := (hp.2.2.2 ⟨b, hb_lt_n⟩).mpr hbo
            have hpb1_eq : p ⟨b + 1, Nat.succ_lt_succ hb_lt_n⟩ =
                stem ⟨2 * k - 1, by omega⟩ :=
              hunique_cross _ (hp_out_after (b + 1) ⟨by omega, by omega⟩)
                (p ⟨b, Nat.lt_succ_of_lt hb_lt_n⟩) hpb_B (M.adj_symm hM_out)
            have hfin := congrArg Fin.val (hp.1 (hpa1_eq.trans hpb1_eq.symm))
            dsimp at hfin
            omega
          have ha_odd : a % 2 = 1 := by omega
          have hb_even : b % 2 = 0 := by omega
          have hP2_0 : IsShiftedAlt (contractGraph G B) (contractGraph M B) 0 P2 :=
            isShiftedAlt_congr hb_even hP2_shift
          rcases three_paths_aux hM' ha_odd hP1_alt hP1_end hP2_0 hP2_start hP2_end h_disj12
            (countPred (fun j : Fin (n - b) =>
              ∃ i : Fin (2 * k), S_bar ⟨i.1, Nat.lt_succ_of_lt i.2⟩ =
                P2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))
            k S_bar hS_bar_alt hS_bar_end le_rfl with ⟨m, q, hq_alt, hq_end, hm_par⟩
          exact ⟨m, q, hq_alt, hq_end, by omega⟩
  · have hp_out : ∀ idx : Fin (n + 1), p idx ∉ B := fun idx hmem => h_hitB ⟨idx, hmem⟩
    let q : Fin (n + 1) → ContractVert V B := fun idx => some ⟨p idx, hp_out idx⟩
    refine ⟨n, q, ⟨?_, ?_, ?_, ?_⟩, ?_, rfl⟩
    · intro x y hxy
      have hval := congrArg Subtype.val (Option.some.inj hxy)
      exact hp.1 hval
    · exact some_unmatched _ hp.2.1
    · intro i
      exact (contractGraph_adj_some_some G B _ _).mpr (hp.2.2.1 i)
    · intro i
      rw [contractGraph_adj_some_some M B]
      exact hp.2.2.2 i
    · dsimp [q]
      apply congrArg some
      apply Subtype.ext
      exact hpv

end OMA.P_mo_103124

theorem OMA.solution : type_of% @OMA.S_mo_103124.main := by
  intro V _ G M hM B hB v hv n p hp hpv
  exact OMA.P_mo_103124.main_proof V G M hM B hB v hv n p hp hpv
