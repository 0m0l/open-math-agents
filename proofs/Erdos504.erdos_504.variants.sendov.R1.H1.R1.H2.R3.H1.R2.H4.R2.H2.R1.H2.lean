import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2_H2_R1
import Mathlib

/-!
# Passing from cardinality bounds to weighted bounds

Use the binary copies from the nine-class proof by antigravity:62c1c436
and codex:4e1cd5b1. Reindex the resulting finite configuration by Fin
to apply a bound stated only for finite arrays.
-/

namespace SendovAverage

def Triangle {α : Type*} (d : α → α → ℕ) (P : Finset α) (K : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
    let a := (d y z + 2*K - d x y) % (2*K)
    let b := (d z x + 2*K - d y z) % (2*K)
    let c := (d x y + 2*K - d z x) % (2*K)
    (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
    (K ≤ a ∧ a + 2 ≤ 2*K ∧ K ≤ b ∧ b + 2 ≤ 2*K ∧ K ≤ c ∧ c + 2 ≤ 2*K)

end SendovAverage

namespace SendovClone
open Finset

/-- Spare direction classes at v in P (definitionally identical to H4.R1.H3). -/
def spareDirs {α : Type*} [DecidableEq α] (K : ℕ) (d : α → α → ℕ) (P : Finset α) (v : α) : Finset ℕ :=
  (Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
    2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))

/-- Maximum size of a 2-separated independent subset of spare direction classes at v
(definitionally identical to `r v` in H4.R1.H3). -/
def spareRank {α : Type*} [DecidableEq α] (K : ℕ) (d : α → α → ℕ) (P : Finset α) (v : α) : ℕ :=
  ((spareDirs K d P v).powerset.filter (fun X =>
    ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup Finset.card

private lemma residue {M x y : ℕ} (hx : x < M) (hy : y < M) :
    (x + M - y) % M = if y ≤ x then x - y else x + M - y := by
  split_ifs with h
  · rw [show x + M - y = x - y + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cdist_ge_two {K a b : ℕ} (ha : a < K) (hb : b < K)
    (h : 2 ≤ min ((a + K - b) % K) ((b + K - a) % K)) :
    (a + 2 ≤ b ∧ b + 2 ≤ a + K) ∨ (b + 2 ≤ a ∧ a + 2 ≤ b + K) := by
  rw [residue ha hb, residue hb ha] at h
  by_cases hab : b ≤ a
  · rw [if_pos hab] at h
    by_cases hba : a ≤ b
    · rw [if_pos hba] at h; omega
    · rw [if_neg hba] at h; right; omega
  · rw [if_neg hab, if_pos (by omega : a ≤ b)] at h
    left; omega

/-- Core mod-2K arithmetic helper for a triangle with two copies sharing a direction D (and Dopp)
and an internal edge Pdir whose line class is at cyclic distance >= 2 from D % K. -/
private lemma tri_two_same {K Pdir D Dopp : ℕ} (hK : 3 ≤ K)
    (hP : Pdir < 2 * K) (hD : D < 2 * K) (hDo : Dopp < 2 * K)
    (hopp : Dopp + K = D ∨ D + K = Dopp)
    (hdist : 2 ≤ min ((Pdir % K + K - D % K) % K) ((D % K + K - Pdir % K) % K)) :
    let a := (D + 2 * K - Pdir) % (2 * K)
    let b := (Dopp + 2 * K - D) % (2 * K)
    let c := (Pdir + 2 * K - Dopp) % (2 * K)
    (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
    (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K) := by
  intro a b c
  have hp_lt : Pdir % K < K := Nat.mod_lt Pdir (by omega)
  have hd_lt : D % K < K := Nat.mod_lt D (by omega)
  have hsep := cdist_ge_two hp_lt hd_lt hdist
  have hPcase : Pdir = Pdir % K ∨ Pdir = Pdir % K + K := by
    by_cases h : Pdir < K
    · left; exact (Nat.mod_eq_of_lt h).symm
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hDcase : D = D % K ∨ D = D % K + K := by
    by_cases h : D < K
    · left; exact (Nat.mod_eq_of_lt h).symm
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have ha : a = if Pdir ≤ D then D - Pdir else D + 2 * K - Pdir := residue hD hP
  have hb : b = K := by
    dsimp only [b]
    rw [residue hDo hD]
    rcases hopp with h | h
    · rw [if_neg (by omega)]; omega
    · rw [if_pos (by omega)]; omega
  have hc : c = if Dopp ≤ Pdir then Pdir - Dopp else Pdir + 2 * K - Dopp := residue hP hDo
  rw [ha, hb, hc]
  rcases hPcase with hPe | hPe <;> rcases hDcase with hDe | hDe <;> rcases hopp with hO | hO <;>
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    try (rw [if_pos (by omega)]; rw [if_pos (by omega)]; omega)
    try (rw [if_pos (by omega)]; rw [if_neg (by omega)]; omega)
    try (rw [if_neg (by omega)]; rw [if_pos (by omega)]; omega)
    try (rw [if_neg (by omega)]; rw [if_neg (by omega)]; omega)

private lemma tri_cyc {K a b c : ℕ}
    (h : (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
         (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) :
    (2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K ∧ 2 ≤ a ∧ a ≤ K) ∨
    (K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K ∧ K ≤ a ∧ a + 2 ≤ 2 * K) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨h3, h4, h5, h6, h1, h2⟩
  · exact Or.inr ⟨h3, h4, h5, h6, h1, h2⟩

/-- Least differing index of two distinct Boolean vectors on Fin m. -/
private def firstDiff {m : ℕ} (f g : Fin m → Bool) (hne : f ≠ g) : Fin m :=
  Finset.min' (Finset.univ.filter fun k : Fin m => f k ≠ g k) (by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    funext k
    by_contra hk
    have hmem : k ∈ Finset.univ.filter (fun j : Fin m => f j ≠ g j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty k hmem)

private lemma firstDiff_spec {m : ℕ} (f g : Fin m → Bool) (hne : f ≠ g) :
    f (firstDiff f g hne) ≠ g (firstDiff f g hne) ∧
    ∀ j : Fin m, j < firstDiff f g hne → f j = g j := by
  constructor
  · exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun k : Fin m => f k ≠ g k) _)).2
  · intro j hj
    by_contra hne_j
    have hle : firstDiff f g hne ≤ j := Finset.min'_le (Finset.univ.filter fun k : Fin m => f k ≠ g k) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩)
    exact absurd (Fin.le_def.mp hle) (by have := Fin.lt_def.mp hj; omega)

private lemma firstDiff_symm {m : ℕ} (f g : Fin m → Bool) (hne : f ≠ g) :
    firstDiff g f hne.symm = firstDiff f g hne := by
  unfold firstDiff
  congr 1
  ext k
  simp [ne_comm]

/-- Main cloning theorem on the sigma type directly (no reindexing).
Replacing each v ∈ P by 2^(spareRank K d P v) copies preserves bd, rev, Triangle. -/
theorem clone_sigma {α : Type} [DecidableEq α] {K : ℕ} (hK : 3 ≤ K)
    (d : α → α → ℕ) (P : Finset α)
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K)
    (rev : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (tri : SendovAverage.Triangle d P K) :
    ∃ (d' : (Σ v : P, Fin (spareRank K d P v.1) → Bool) →
            (Σ v : P, Fin (spareRank K d P v.1) → Bool) → ℕ),
      (∀ x y, d' x y < 2 * K) ∧
      (∀ x y, x ≠ y → d' y x + K = d' x y ∨ d' x y + K = d' y x) ∧
      SendovAverage.Triangle d' Finset.univ K := by
  -- For each v ∈ P, select a maximum-cardinality independent subset S v ⊆ spareDirs K d P v
  have hexS : ∀ v : P, ∃ S : Finset ℕ, S ⊆ spareDirs K d P v.1 ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)) ∧
      S.card = spareRank K d P v.1 := fun v => by
    let C := (spareDirs K d P v.1).powerset.filter (fun X =>
      ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))
    have hne : C.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
    obtain ⟨S, hSC, hcard⟩ := Finset.exists_mem_eq_sup C hne Finset.card
    rcases Finset.mem_filter.mp hSC with ⟨hsub, hind⟩
    exact ⟨S, Finset.mem_powerset.mp hsub, hind, hcard.symm⟩
  let S : P → Finset ℕ := fun v => (hexS v).choose
  have hS_sub : ∀ v : P, S v ⊆ spareDirs K d P v.1 := fun v => (hexS v).choose_spec.1
  have hS_ind : ∀ v : P, ∀ i ∈ S v, ∀ j ∈ S v, i ≠ j →
      2 ≤ min ((i + K - j) % K) ((j + K - i) % K) := fun v => (hexS v).choose_spec.2.1
  have hS_card : ∀ v : P, (S v).card = spareRank K d P v.1 := fun v => (hexS v).choose_spec.2.2
  -- Order-enumerate S v as Fin (spareRank K d P v.1) → ℕ
  let s : ∀ v : P, Fin (spareRank K d P v.1) → ℕ := fun v k => ((S v).equivFinOfCardEq (hS_card v)).symm k
  have hs_mem : ∀ (v : P) (k : Fin (spareRank K d P v.1)), s v k ∈ S v := fun v k =>
    (((S v).equivFinOfCardEq (hS_card v)).symm k).2
  have hs_lt : ∀ (v : P) (k : Fin (spareRank K d P v.1)), s v k < K := fun v k =>
    Finset.mem_range.mp (Finset.mem_filter.mp (hS_sub v (hs_mem v k))).1
  have hs_inj : ∀ (v : P), Function.Injective (s v) := fun v k1 k2 h => by
    have hsub : ((S v).equivFinOfCardEq (hS_card v)).symm k1 = ((S v).equivFinOfCardEq (hS_card v)).symm k2 :=
      Subtype.ext h
    exact ((S v).equivFinOfCardEq (hS_card v)).symm.injective hsub
  let V := Σ v : P, (Fin (spareRank K d P v.1) → Bool)
  let dV : V → V → ℕ := fun a b =>
    if h : a.1 = b.1 then
      if hne : a.2 = (h ▸ b.2) then 0
      else
        let k := firstDiff a.2 (h ▸ b.2) hne
        if a.2 k = false then s a.1 k else s a.1 k + K
    else d a.1.1 b.1.1
  have hdV_diff : ∀ a b : V, a.1 ≠ b.1 → dV a b = d a.1.1 b.1.1 := fun a b h => by
    dsimp only [dV]; rw [dif_neg h]
  have hdV_same : ∀ (v : P) (f g : Fin (spareRank K d P v.1) → Bool) (hne : f ≠ g),
      dV ⟨v, f⟩ ⟨v, g⟩ = if f (firstDiff f g hne) = false then s v (firstDiff f g hne) else s v (firstDiff f g hne) + K := by
    intro v f g hne
    dsimp only [dV]; rw [dif_pos rfl, dif_neg hne]
  have hdV_lt : ∀ a b : V, dV a b < 2 * K := fun a b => by
    dsimp only [dV]
    split_ifs with h1 h2 h3
    · omega
    · have := hs_lt a.1 (firstDiff a.2 (h1 ▸ b.2) h2); omega
    · have := hs_lt a.1 (firstDiff a.2 (h1 ▸ b.2) h2); omega
    · exact bd a.1.1 a.1.2 b.1.1 b.1.2
  have hdV_rev : ∀ a b : V, a ≠ b → dV b a + K = dV a b ∨ dV a b + K = dV b a := by
    intro a b hab
    rcases a with ⟨v, f⟩; rcases b with ⟨w, g⟩
    by_cases hvw : v = w
    · subst hvw
      have hfg : f ≠ g := fun h => hab (by rw [h])
      rw [hdV_same v f g hfg, hdV_same v g f hfg.symm, firstDiff_symm f g hfg]
      have hdiff := (firstDiff_spec f g hfg).1
      cases hf : f (firstDiff f g hfg) <;> cases hg : g (firstDiff f g hfg)
      · rw [hf, hg] at hdiff; exact absurd rfl hdiff
      · simp only [ite_true, ite_false, Bool.true_eq_false]; exact Or.inr trivial
      · simp only [ite_true, ite_false, Bool.true_eq_false]; exact Or.inl trivial
      · rw [hf, hg] at hdiff; exact absurd rfl hdiff
    · rw [hdV_diff ⟨v, f⟩ ⟨w, g⟩ hvw, hdV_diff ⟨w, g⟩ ⟨v, f⟩ (Ne.symm hvw)]
      exact rev v.1 v.2 w.1 w.2 (fun h => hvw (Subtype.ext h))
  have hdV_tri : SendovAverage.Triangle dV Finset.univ K := by
    have hcase2 : ∀ (v w : P) (f g : Fin (spareRank K d P v.1) → Bool) (h : Fin (spareRank K d P w.1) → Bool),
        v ≠ w → f ≠ g →
        let a : V := ⟨v, f⟩; let b : V := ⟨v, g⟩; let c : V := ⟨w, h⟩
        let t1 := (dV b c + 2 * K - dV a b) % (2 * K)
        let t2 := (dV c a + 2 * K - dV b c) % (2 * K)
        let t3 := (dV a b + 2 * K - dV c a) % (2 * K)
        (2 ≤ t1 ∧ t1 ≤ K ∧ 2 ≤ t2 ∧ t2 ≤ K ∧ 2 ≤ t3 ∧ t3 ≤ K) ∨
        (K ≤ t1 ∧ t1 + 2 ≤ 2 * K ∧ K ≤ t2 ∧ t2 + 2 ≤ 2 * K ∧ K ≤ t3 ∧ t3 + 2 ≤ 2 * K) := by
      intro v w f g h hvw hfg a b c
      have hab_val : dV a b % K = s v (firstDiff f g hfg) := by
        dsimp only [a, b]
        rw [hdV_same v f g hfg]
        split_ifs
        · exact Nat.mod_eq_of_lt (hs_lt v _)
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (hs_lt v _)]
      have hbc_val : dV b c = d v.1 w.1 := hdV_diff b c hvw
      have hca_val : dV c a = d w.1 v.1 := hdV_diff c a hvw.symm
      have hvw_ne : v.1 ≠ w.1 := fun heq => hvw (Subtype.ext heq)
      have hdist : 2 ≤ min ((dV a b % K + K - dV b c % K) % K) ((dV b c % K + K - dV a b % K) % K) := by
        rw [hab_val, hbc_val]
        exact (Finset.mem_filter.mp (hS_sub v (hs_mem v (firstDiff f g hfg)))).2 w.1 w.2 hvw_ne.symm
      exact tri_two_same hK (hdV_lt a b) (hdV_lt b c) (hdV_lt c a)
        (by rw [hbc_val, hca_val]; exact rev v.1 v.2 w.1 w.2 hvw_ne) hdist
    have hcase3 : ∀ (v : P) (f g h : Fin (spareRank K d P v.1) → Bool)
        (hfg : f ≠ g) (hgh : g ≠ h) (hfh : f ≠ h),
        firstDiff f h hfh < firstDiff f g hfg →
        let a : V := ⟨v, f⟩; let b : V := ⟨v, g⟩; let c : V := ⟨v, h⟩
        let t1 := (dV b c + 2 * K - dV a b) % (2 * K)
        let t2 := (dV c a + 2 * K - dV b c) % (2 * K)
        let t3 := (dV a b + 2 * K - dV c a) % (2 * K)
        (2 ≤ t1 ∧ t1 ≤ K ∧ 2 ≤ t2 ∧ t2 ≤ K ∧ 2 ≤ t3 ∧ t3 ≤ K) ∨
        (K ≤ t1 ∧ t1 + 2 ≤ 2 * K ∧ K ≤ t2 ∧ t2 + 2 ≤ 2 * K ∧ K ≤ t3 ∧ t3 + 2 ≤ 2 * K) := by
      intro v f g h hfg hgh hfh hlt a b c
      set k := firstDiff f h hfh
      set k' := firstDiff f g hfg
      have hfg_k : f k = g k := (firstDiff_spec f g hfg).2 k hlt
      have hgh_eq : firstDiff g h hgh = k := by
        apply le_antisymm
        · exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
            rw [← hfg_k]; exact (firstDiff_spec f h hfh).1⟩)
        · by_contra hgt
          push Not at hgt
          have h1 : f (firstDiff g h hgh) = g (firstDiff g h hgh) :=
            (firstDiff_spec f g hfg).2 _ (lt_trans hgt hlt)
          have h2 : f (firstDiff g h hgh) = h (firstDiff g h hgh) :=
            (firstDiff_spec f h hfh).2 _ hgt
          exact (firstDiff_spec g h hgh).1 (h1.symm.trans h2)
      have hbc_opp : dV c a + K = dV b c ∨ dV b c + K = dV c a := by
        dsimp only [a, b, c]
        rw [hdV_same v g h hgh, hdV_same v h f hfh.symm, hgh_eq, firstDiff_symm f h hfh]
        have hdiff := (firstDiff_spec f h hfh).1
        rw [← hfg_k]
        cases hf : f k <;> cases hh : h k
        · rw [hf, hh] at hdiff; exact absurd rfl hdiff
        · simp only [ite_true, ite_false, Bool.true_eq_false, k]; exact Or.inr trivial
        · simp only [ite_true, ite_false, Bool.true_eq_false, k]; exact Or.inl trivial
        · rw [hf, hh] at hdiff; exact absurd rfl hdiff
      have hab_mod : dV a b % K = s v k' := by
        dsimp only [a, b]; rw [hdV_same v f g hfg]
        split_ifs
        · exact Nat.mod_eq_of_lt (hs_lt v k')
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (hs_lt v k')]
      have hbc_mod : dV b c % K = s v k := by
        dsimp only [b, c]; rw [hdV_same v g h hgh, hgh_eq]
        split_ifs
        · exact Nat.mod_eq_of_lt (hs_lt v k)
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (hs_lt v k)]
      have hdist : 2 ≤ min ((dV a b % K + K - dV b c % K) % K) ((dV b c % K + K - dV a b % K) % K) := by
        rw [hab_mod, hbc_mod]
        exact hS_ind v (s v k') (hs_mem v k') (s v k) (hs_mem v k)
          (fun heq => hlt.ne' (hs_inj v heq))
      exact tri_two_same hK (hdV_lt a b) (hdV_lt b c) (hdV_lt c a) hbc_opp hdist
    intro a _ b _ c _ hab hbc hac
    rcases a with ⟨v1, f1⟩; rcases b with ⟨v2, f2⟩; rcases c with ⟨v3, f3⟩
    by_cases h12 : v1 = v2
    · subst h12
      by_cases h13 : v1 = v3
      · subst h13
        have hf12 : f1 ≠ f2 := fun h => hab (by rw [h])
        have hf23 : f2 ≠ f3 := fun h => hbc (by rw [h])
        have hf13 : f1 ≠ f3 := fun h => hac (by rw [h])
        set k12 := firstDiff f1 f2 hf12 with hk12
        set k23 := firstDiff f2 f3 hf23 with hk23
        set k13 := firstDiff f1 f3 hf13 with hk13
        rcases lt_trichotomy k13 k12 with hlt | heq | hgt
        · exact hcase3 v1 f1 f2 f3 hf12 hf23 hf13 hlt
        · have hlt23 : firstDiff f2 f1 hf12.symm < k23 := by
            rw [firstDiff_symm f1 f2 hf12, ← hk12]
            by_contra hle
            push Not at hle
            rcases lt_or_eq_of_le hle with hlt' | heq'
            · have h1 := (firstDiff_spec f1 f2 hf12).2 k23 (hk12 ▸ hlt')
              have h2 := (firstDiff_spec f1 f3 hf13).2 k23 (hk13 ▸ heq.symm ▸ hlt')
              exact (firstDiff_spec f2 f3 hf23).1 (h1.symm.trans h2)
            · have d12 : f1 k12 ≠ f2 k12 := (firstDiff_spec f1 f2 hf12).1
              have d13 : f1 k13 ≠ f3 k13 := (firstDiff_spec f1 f3 hf13).1
              have d23 : f2 k23 ≠ f3 k23 := (firstDiff_spec f2 f3 hf23).1
              rw [heq] at d13; rw [heq'] at d23
              cases hf1 : f1 k12 <;> cases hf2 : f2 k12 <;> cases hf3 : f3 k12
              all_goals
                first
                | exact d12 (hf1.trans hf2.symm)
                | exact d13 (hf1.trans hf3.symm)
                | exact d23 (hf2.trans hf3.symm)
          exact tri_cyc (tri_cyc (hcase3 v1 f2 f3 f1 hf23 hf13.symm hf12.symm hlt23))
        · have hlt32 : firstDiff f3 f2 hf23.symm < firstDiff f3 f1 hf13.symm := by
            rw [firstDiff_symm f2 f3 hf23, firstDiff_symm f1 f3 hf13]
            have h23_le : k23 ≤ k12 := Finset.min'_le _ k12 (Finset.mem_filter.mpr ⟨Finset.mem_univ k12, by
              have h13_k := (firstDiff_spec f1 f3 hf13).2 k12 hgt
              rw [← h13_k]; exact (firstDiff_spec f1 f2 hf12).1.symm⟩)
            exact lt_of_le_of_lt h23_le hgt
          exact tri_cyc (hcase3 v1 f3 f1 f2 hf13.symm hf12 hf23.symm hlt32)
      · exact hcase2 v1 v3 f1 f2 f3 h13 (fun h => hab (by rw [h]))
    · by_cases h23 : v2 = v3
      · subst h23
        exact tri_cyc (tri_cyc (hcase2 v2 v1 f2 f3 f1 (Ne.symm h12) (fun h => hbc (by rw [h]))))
      · by_cases h13 : v1 = v3
        · subst h13
          exact tri_cyc (hcase2 v1 v2 f3 f1 f2 h12 (fun h => hac (by rw [h])))
        · rw [hdV_diff ⟨v1, f1⟩ ⟨v2, f2⟩ h12, hdV_diff ⟨v2, f2⟩ ⟨v3, f3⟩ h23, hdV_diff ⟨v3, f3⟩ ⟨v1, f1⟩ (Ne.symm h13)]
          exact tri v1.1 v1.2 v2.1 v2.2 v3.1 v3.2
            (fun h => h12 (Subtype.ext h)) (fun h => h23 (Subtype.ext h)) (fun h => h13 (Subtype.ext h))
  exact ⟨dV, hdV_lt, hdV_rev, hdV_tri⟩

/-- Unweighted polymorphic cardinality bound for all D(K) systems implies the same bound on
∑ v ∈ P, 2 ^ spareRank K d P v. -/
theorem weighted_le_of_unweighted {α : Type} [DecidableEq α] {K L : ℕ} (hK : 3 ≤ K)
    (hunw : ∀ {β : Type} [DecidableEq β] (d : β → β → ℕ) (P : Finset β), 2 ≤ P.card →
      (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
      SendovAverage.Triangle d P K → P.card ≤ L)
    (d : α → α → ℕ) (P : Finset α) (hP : 2 ≤ P.card)
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K)
    (rev : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (tri : SendovAverage.Triangle d P K) :
    ∑ v ∈ P, 2 ^ spareRank K d P v ≤ L := by
  let V := Σ v : P, (Fin (spareRank K d P v.1) → Bool)
  obtain ⟨dV, hbd, hrev, htri⟩ := clone_sigma hK d P bd rev tri
  have hcard : (Finset.univ : Finset V).card = ∑ v ∈ P, 2 ^ spareRank K d P v := by
    rw [Finset.card_univ, Fintype.card_sigma]
    calc ∑ v : P, Fintype.card (Fin (spareRank K d P v.1) → Bool)
        = ∑ v : P, 2 ^ spareRank K d P v.1 := Finset.sum_congr rfl fun v _ => by simp
      _ = ∑ v ∈ P, 2 ^ spareRank K d P v := Finset.sum_coe_sort P (fun v => 2 ^ spareRank K d P v)
  rw [← hcard]
  have h2V : 2 ≤ (Finset.univ : Finset V).card := by
    rw [hcard]
    calc 2 ≤ P.card := hP
      _ = ∑ _v ∈ P, 1 := by simp
      _ ≤ ∑ v ∈ P, 2 ^ spareRank K d P v := Finset.sum_le_sum fun v _ => Nat.one_le_two_pow
  exact hunw dV Finset.univ h2V
    (fun x _ y _ => hbd x y)
    (fun x _ y _ hxy => hrev x y hxy)
    htri

end SendovClone

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2_H2_R1.H2 := by
  intro K L hk unweighted N d P size bd rev tri
  have proved := SendovClone.weighted_le_of_unweighted (K := K) (L := L) hk (by
    intro β _ d' S hs b r g
    let e := S.equivFin.symm
    have ne {i j : Fin S.card} (ij : i ≠ j) : (e i).val ≠ (e j).val :=
      fun h => ij (e.injective (Subtype.ext h))
    exact unweighted hs (fun i j => d' (e i) (e j))
      (fun i j => b _ (e i).property _ (e j).property)
      (fun i j ij => r _ (e i).property _ (e j).property (ne ij))
      (fun i j k ij jk ik => g _ (e i).property _ (e j).property _ (e k).property
        (ne ij) (ne jk) (ne ik))) d P size bd rev tri
  refine le_trans (le_of_eq ?_) proved
  refine Finset.sum_congr rfl ?_
  intro v _
  apply congrArg (fun x : ℕ => 2 ^ x)
  unfold SendovClone.spareRank SendovClone.spareDirs
  apply congrArg (fun X : Finset (Finset ℕ) => X.sup Finset.card)
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
