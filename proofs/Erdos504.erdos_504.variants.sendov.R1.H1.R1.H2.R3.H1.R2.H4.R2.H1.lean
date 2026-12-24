import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2
import Mathlib

/-!
# Weighted nine-direction bound for the Sendov problem

A maximum independent set of spare classes supplies binary copies of each
center. Each copy is then encoded by a mask of outgoing directions.
A decision tree covers every legal set of rays by one of 78 masks.
Linear packing inequalities leave just two possible equality patterns,
both impossible by the triangle condition.

Joint work of codex:4e1cd5b1 (finite cover and Lean certificate),
codex:d6d80914 (rotation inequalities and five-word obstruction),
and antigravity:62c1c436 (cloning argument in Lean).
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

namespace SendovAverage
variable {α : Type*} (d : α → α → ℕ) (P : Finset α)
def Turns (K : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
    2 ≤ (d y z + 2*K - d x y) % (2*K) ∧ (d y z + 2*K - d x y) % (2*K) + 2 ≤ 2*K

end SendovAverage

/- A finite packing argument for nine line classes. Each natural number used
as a mask encodes possible directed rays at a single vertex. -/

namespace SendovNine
open Finset

def mask (i : ℕ) : ℕ :=
  [261120,130560,65280,32640,16320,8160,4080,2040,1020,510,255,131199,196671,229407,245775,253959,258051,260097,146496,73248,36624,18312,9156,4578,2289,132216,66108,33054,16527,139335,200739,231441,246792,123396,61698,30849,203808,101904,50952,25476,12738,6369,134256,67128,33564,16782,8391,135267,198705,230424,115212,57606,28803,145473,138336,69168,34584,17292,8646,4323,133233,197688,98844,49422,24711,143427,202785,232464,116232,58116,29058,14529,199728,99864,49932,24966,12483,137313][i]?.getD 0

def bad (i : ℕ) : ℕ :=
  [1792,3584,7168,14336,28672,57344,114688,229376,196609,131075,7,14,28,56,112,224,448,896][i]?.getD 0

def Covered (m : ℕ) : Prop :=
  ∀ S : ℕ → Prop, (∀ x, S x → x < 18) →
    (∀ x, S x → ∀ y, S y → (bad x).testBit y = false) →
    (∀ x, S x → m.testBit x = true) →
    ∃ i < 78, ∀ x, S x → (mask i).testBit x = true

private lemma leaf (m i : ℕ) (hi : i < 78) (e : m &&& mask i = m) : Covered m := by
  intro S _ _ hs
  refine ⟨i,hi,fun x hx => ?_⟩
  have he := congrArg (fun z : ℕ => z.testBit x) e
  simpa only [Nat.testBit_and, hs x hx, Bool.true_and] using he

private lemma fork (m i : ℕ) (_hi : i < 18) (a : Covered (m ^^^ (m &&& bad i)))
    (b : Covered (m ^^^ (m &&& 2^i))) : Covered m := by
  intro S bd ban hs
  by_cases h : S i
  · apply a S bd ban
    intro x hx
    simp [Nat.testBit_xor, Nat.testBit_and, hs x hx, ban i h x hx]
  · apply b S bd ban
    intro x hx
    have ne : i ≠ x := by rintro rfl; exact h hx
    simp [Nat.testBit_xor, Nat.testBit_and, hs x hx, ne]


private theorem tree0 : Covered 30913 :=
  fork 30913 6 (by decide) (leaf 14529 71 (by decide) rfl) (leaf 30849 35 (by decide) rfl)

private theorem tree1 : Covered 30945 :=
  fork 30945 5 (by decide) (leaf 6369 41 (by decide) rfl) tree0

private theorem tree2 : Covered 30961 :=
  fork 30961 4 (by decide) (leaf 2289 24 (by decide) rfl) tree1

private theorem tree3 : Covered 28867 :=
  fork 28867 6 (by decide) (leaf 12483 76 (by decide) rfl) (leaf 28803 52 (by decide) rfl)

private theorem tree4 : Covered 28899 :=
  fork 28899 5 (by decide) (leaf 4323 59 (by decide) rfl) tree3

private theorem tree5 : Covered 24775 :=
  fork 24775 6 (by decide) (leaf 8391 46 (by decide) rfl) (leaf 24711 64 (by decide) rfl)

private theorem tree6 : Covered 16639 :=
  fork 16639 14 (by decide) (leaf 16527 28 (by decide) rfl) (leaf 255 10 (by decide) rfl)

private theorem tree7 : Covered 24831 :=
  fork 24831 13 (by decide) tree5 tree6

private theorem tree8 : Covered 28927 :=
  fork 28927 12 (by decide) tree4 tree7

private theorem tree9 : Covered 30975 :=
  fork 30975 11 (by decide) tree2 tree8

private theorem tree10 : Covered 145505 :=
  fork 145505 5 (by decide) (leaf 137313 77 (by decide) rfl) (leaf 145473 53 (by decide) rfl)

private theorem tree11 : Covered 145521 :=
  fork 145521 4 (by decide) (leaf 133233 60 (by decide) rfl) tree10

private theorem tree12 : Covered 143459 :=
  fork 143459 5 (by decide) (leaf 135267 47 (by decide) rfl) (leaf 143427 65 (by decide) rfl)

private theorem tree13 : Covered 139391 :=
  fork 139391 13 (by decide) (leaf 139335 29 (by decide) rfl) (leaf 131199 11 (by decide) rfl)

private theorem tree14 : Covered 143487 :=
  fork 143487 12 (by decide) tree12 tree13

private theorem tree15 : Covered 145535 :=
  fork 145535 11 (by decide) tree11 tree14

private theorem tree16 : Covered 202801 :=
  fork 202801 4 (by decide) (leaf 198705 48 (by decide) rfl) (leaf 202785 66 (by decide) rfl)

private theorem tree17 : Covered 200767 :=
  fork 200767 12 (by decide) (leaf 200739 30 (by decide) rfl) (leaf 196671 12 (by decide) rfl)

private theorem tree18 : Covered 202815 :=
  fork 202815 11 (by decide) tree16 tree17

private theorem tree19 : Covered 231455 :=
  fork 231455 11 (by decide) (leaf 231441 31 (by decide) rfl) (leaf 229407 13 (by decide) rfl)

private theorem tree20 : Covered 260099 :=
  fork 260099 1 (by decide) (leaf 258051 16 (by decide) rfl) (leaf 260097 17 (by decide) rfl)

private theorem tree21 : Covered 260103 :=
  fork 260103 2 (by decide) (leaf 253959 15 (by decide) rfl) tree20

private theorem tree22 : Covered 260111 :=
  fork 260111 3 (by decide) (leaf 245775 14 (by decide) rfl) tree21

private theorem tree23 : Covered 260127 :=
  fork 260127 4 (by decide) tree19 tree22

private theorem tree24 : Covered 260159 :=
  fork 260159 5 (by decide) tree18 tree23

private theorem tree25 : Covered 260223 :=
  fork 260223 6 (by decide) tree15 tree24

private theorem tree26 : Covered 260351 :=
  fork 260351 7 (by decide) tree9 tree25

private theorem tree27 : Covered 135650 :=
  fork 135650 17 (by decide) (leaf 135266 47 (by decide) rfl) (leaf 4578 23 (by decide) rfl)

private theorem tree28 : Covered 201186 :=
  fork 201186 16 (by decide) (leaf 200738 30 (by decide) rfl) tree27

private theorem tree29 : Covered 143810 :=
  fork 143810 17 (by decide) (leaf 143426 65 (by decide) rfl) (leaf 12738 40 (by decide) rfl)

private theorem tree30 : Covered 258306 :=
  fork 258306 8 (by decide) (leaf 61698 34 (by decide) rfl) (leaf 258050 16 (by decide) rfl)

private theorem tree31 : Covered 258434 :=
  fork 258434 7 (by decide) (leaf 29058 70 (by decide) rfl) tree30

private theorem tree32 : Covered 258498 :=
  fork 258498 6 (by decide) tree29 tree31

private theorem tree33 : Covered 258530 :=
  fork 258530 5 (by decide) tree28 tree32

private theorem tree34 : Covered 139718 :=
  fork 139718 17 (by decide) (leaf 139334 29 (by decide) rfl) (leaf 8646 58 (by decide) rfl)

private theorem tree35 : Covered 254214 :=
  fork 254214 8 (by decide) (leaf 57606 51 (by decide) rfl) (leaf 253958 15 (by decide) rfl)

private theorem tree36 : Covered 254342 :=
  fork 254342 7 (by decide) (leaf 24966 75 (by decide) rfl) tree35

private theorem tree37 : Covered 254406 :=
  fork 254406 6 (by decide) tree34 tree36

private theorem tree38 : Covered 246030 :=
  fork 246030 8 (by decide) (leaf 49422 63 (by decide) rfl) (leaf 245774 14 (by decide) rfl)

private theorem tree39 : Covered 246158 :=
  fork 246158 7 (by decide) (leaf 16782 45 (by decide) rfl) tree38

private theorem tree40 : Covered 229662 :=
  fork 229662 8 (by decide) (leaf 33054 27 (by decide) rfl) (leaf 229406 13 (by decide) rfl)

private theorem tree41 : Covered 131582 :=
  fork 131582 17 (by decide) (leaf 131198 11 (by decide) rfl) (leaf 510 9 (by decide) rfl)

private theorem tree42 : Covered 197118 :=
  fork 197118 16 (by decide) (leaf 196670 12 (by decide) rfl) tree41

private theorem tree43 : Covered 229886 :=
  fork 229886 15 (by decide) tree40 tree42

private theorem tree44 : Covered 246270 :=
  fork 246270 14 (by decide) tree39 tree43

private theorem tree45 : Covered 254462 :=
  fork 254462 13 (by decide) tree37 tree44

private theorem tree46 : Covered 258558 :=
  fork 258558 12 (by decide) tree33 tree45

private theorem tree47 : Covered 140228 :=
  fork 140228 17 (by decide) (leaf 139332 29 (by decide) rfl) (leaf 9156 22 (by decide) rfl)

private theorem tree48 : Covered 254468 :=
  fork 254468 9 (by decide) (leaf 123396 33 (by decide) rfl) (leaf 253956 15 (by decide) rfl)

private theorem tree49 : Covered 254724 :=
  fork 254724 8 (by decide) (leaf 58116 69 (by decide) rfl) tree48

private theorem tree50 : Covered 254852 :=
  fork 254852 7 (by decide) (leaf 25476 39 (by decide) rfl) tree49

private theorem tree51 : Covered 254916 :=
  fork 254916 6 (by decide) tree47 tree50

private theorem tree52 : Covered 246284 :=
  fork 246284 9 (by decide) (leaf 115212 50 (by decide) rfl) (leaf 245772 14 (by decide) rfl)

private theorem tree53 : Covered 246540 :=
  fork 246540 8 (by decide) (leaf 49932 74 (by decide) rfl) tree52

private theorem tree54 : Covered 246668 :=
  fork 246668 7 (by decide) (leaf 17292 57 (by decide) rfl) tree53

private theorem tree55 : Covered 229916 :=
  fork 229916 9 (by decide) (leaf 98844 62 (by decide) rfl) (leaf 229404 13 (by decide) rfl)

private theorem tree56 : Covered 230172 :=
  fork 230172 8 (by decide) (leaf 33564 44 (by decide) rfl) tree55

private theorem tree57 : Covered 197180 :=
  fork 197180 9 (by decide) (leaf 66108 26 (by decide) rfl) (leaf 196668 12 (by decide) rfl)

private theorem tree58 : Covered 132092 :=
  fork 132092 17 (by decide) (leaf 131196 11 (by decide) rfl) (leaf 1020 8 (by decide) rfl)

private theorem tree59 : Covered 197628 :=
  fork 197628 16 (by decide) tree57 tree58

private theorem tree60 : Covered 230396 :=
  fork 230396 15 (by decide) tree56 tree59

private theorem tree61 : Covered 246780 :=
  fork 246780 14 (by decide) tree54 tree60

private theorem tree62 : Covered 254972 :=
  fork 254972 13 (by decide) tree51 tree61

private theorem tree63 : Covered 247304 :=
  fork 247304 9 (by decide) (leaf 116232 68 (by decide) rfl) (leaf 246792 32 (by decide) rfl)

private theorem tree64 : Covered 247560 :=
  fork 247560 8 (by decide) (leaf 50952 38 (by decide) rfl) tree63

private theorem tree65 : Covered 247688 :=
  fork 247688 7 (by decide) (leaf 18312 21 (by decide) rfl) tree64

private theorem tree66 : Covered 230936 :=
  fork 230936 9 (by decide) (leaf 99864 73 (by decide) rfl) (leaf 230424 49 (by decide) rfl)

private theorem tree67 : Covered 231192 :=
  fork 231192 8 (by decide) (leaf 34584 56 (by decide) rfl) tree66

private theorem tree68 : Covered 198200 :=
  fork 198200 9 (by decide) (leaf 67128 43 (by decide) rfl) (leaf 197688 61 (by decide) rfl)

private theorem tree69 : Covered 133112 :=
  fork 133112 17 (by decide) (leaf 132216 25 (by decide) rfl) (leaf 2040 7 (by decide) rfl)

private theorem tree70 : Covered 198648 :=
  fork 198648 16 (by decide) tree68 tree69

private theorem tree71 : Covered 231416 :=
  fork 231416 15 (by decide) tree67 tree70

private theorem tree72 : Covered 247800 :=
  fork 247800 14 (by decide) tree65 tree71

private theorem tree73 : Covered 232976 :=
  fork 232976 9 (by decide) (leaf 101904 37 (by decide) rfl) (leaf 232464 67 (by decide) rfl)

private theorem tree74 : Covered 233232 :=
  fork 233232 8 (by decide) (leaf 36624 20 (by decide) rfl) tree73

private theorem tree75 : Covered 200240 :=
  fork 200240 9 (by decide) (leaf 69168 55 (by decide) rfl) (leaf 199728 72 (by decide) rfl)

private theorem tree76 : Covered 135152 :=
  fork 135152 17 (by decide) (leaf 134256 42 (by decide) rfl) (leaf 4080 6 (by decide) rfl)

private theorem tree77 : Covered 200688 :=
  fork 200688 16 (by decide) tree75 tree76

private theorem tree78 : Covered 233456 :=
  fork 233456 15 (by decide) tree74 tree77

private theorem tree79 : Covered 204320 :=
  fork 204320 9 (by decide) (leaf 73248 19 (by decide) rfl) (leaf 203808 36 (by decide) rfl)

private theorem tree80 : Covered 139232 :=
  fork 139232 17 (by decide) (leaf 138336 54 (by decide) rfl) (leaf 8160 5 (by decide) rfl)

private theorem tree81 : Covered 204768 :=
  fork 204768 16 (by decide) tree79 tree80

private theorem tree82 : Covered 147392 :=
  fork 147392 17 (by decide) (leaf 146496 18 (by decide) rfl) (leaf 16320 4 (by decide) rfl)

private theorem tree83 : Covered 261632 :=
  fork 261632 9 (by decide) (leaf 130560 1 (by decide) rfl) (leaf 261120 0 (by decide) rfl)

private theorem tree84 : Covered 261888 :=
  fork 261888 8 (by decide) (leaf 65280 2 (by decide) rfl) tree83

private theorem tree85 : Covered 262016 :=
  fork 262016 7 (by decide) (leaf 32640 3 (by decide) rfl) tree84

private theorem tree86 : Covered 262080 :=
  fork 262080 6 (by decide) tree82 tree85

private theorem tree87 : Covered 262112 :=
  fork 262112 5 (by decide) tree81 tree86

private theorem tree88 : Covered 262128 :=
  fork 262128 4 (by decide) tree78 tree87

private theorem tree89 : Covered 262136 :=
  fork 262136 3 (by decide) tree72 tree88

private theorem tree90 : Covered 262140 :=
  fork 262140 2 (by decide) tree62 tree89

private theorem tree91 : Covered 262142 :=
  fork 262142 1 (by decide) tree46 tree90

private theorem tree92 : Covered 262143 :=
  fork 262143 0 (by decide) tree26 tree91

def opposite (x : ℕ) := if x < 9 then x+9 else x-9

private lemma blocked :
    ∀ x y : Fin 18, (bad x).testBit y = true →
      ¬ (2 ≤ (y.val+18-opposite x) % 18 ∧ (y.val+18-opposite x) % 18 + 2 ≤ 18) := by
  decide +kernel

private lemma full : ∀ i : Fin 18, Nat.testBit 262143 i = true := by decide

variable {α : Type*} (d : α → α → ℕ) (P : Finset α)

theorem ray_cover
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 18)
    (rev : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + 9 = d x y ∨ d x y + 9 = d y x)
    (tri : SendovAverage.Turns d P 9) (x : α) (hx : x ∈ P) :
    ∃ i < 78, ∀ y ∈ P, x ≠ y → (mask i).testBit (d x y) = true := by
  let S (r : ℕ) := ∃ y ∈ P, x ≠ y ∧ d x y = r
  have small : ∀ r, S r → r < 18 := by
    rintro r ⟨y,hy,_,rfl⟩
    exact bd x hx y hy
  have ban : ∀ i, S i → ∀ j, S j → (bad i).testBit j = false := by
    rintro i ⟨y,hy,hxy,rfl⟩ j ⟨z,hz,hxz,rfl⟩
    have h := rev x hx y hy hxy
    have e : opposite (d x y) = d y x := by
      have := bd x hx y hy
      have := bd y hy x hx
      unfold opposite
      split <;> omega
    apply Bool.eq_false_iff.mpr
    intro he
    apply blocked ⟨d x y,bd x hx y hy⟩ ⟨d x z,bd x hx z hz⟩ he
    change 2 ≤ (d x z+18-opposite (d x y)) % 18 ∧ (d x z+18-opposite (d x y)) % 18 + 2 ≤ 18
    rw [e]
    by_cases ne : y = z
    · subst z
      rcases h with h | h <;> omega
    exact tri y hy x hx z hz hxy.symm hxz ne
  obtain ⟨i,hi,h⟩ := tree92 S small ban (fun r hr => full ⟨r,small r hr⟩)
  exact ⟨i,hi,fun y hy ne => h _ ⟨y,hy,ne,rfl⟩⟩

def pair (i j : ℕ) := mask i &&& ((mask j >>> 9) ||| (mask j <<< 9))

def Realizes (s : Finset ℕ) : Prop :=
  ∃ (e : ℕ → ℕ → ℕ), (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    e i j < 18 ∧ (pair i j).testBit (e i j) = true) ∧ SendovAverage.Triangle e s 9

lemma has_bit {i j r : ℕ} (_ht : r < 18)
    (a : (mask i).testBit r = true) (b : (mask j).testBit (opposite r) = true) :
    (pair i j).testBit r = true := by
  unfold pair
  rw [Nat.testBit_and,a,Bool.true_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  unfold opposite at b
  split at b
  · rw [Nat.add_comm 9 r,b]; simp
  · rw [b]; simp [show 9 ≤ r by omega]

lemma self_zero : ∀ i : Fin 78, pair i i = 0 := by decide +kernel

abbrev Idx := Fin 18

def h (i : Idx) := i.val
def a (i : Idx) := 18+i.val
def b (i : Idx) := 36+i.val
def c (i : Idx) := 54+i.val
def e (i : Idx) := 72+i.val%6

def clash (l : List ℕ) := l.Pairwise (fun i j => i ≠ j ∧ pair i j = 0)
instance (l : List ℕ) : Decidable (clash l) := by unfold clash; infer_instance

private lemma disH : ∀ i : Idx, clash [h i,h (i+1)] := by decide +kernel
private lemma disA : ∀ i : Idx, clash [a i,a (i+1),b i,c i] := by decide +kernel
private lemma disB : ∀ i : Idx, clash [a i,b i,c i,b (i-1),c (i-6),e (i-1)] := by decide +kernel
private lemma disC : ∀ i : Idx, clash [a i,b (i-1),c (i-1),c i,b (i+5),e (i-1)] := by decide +kernel

def bit (s : Finset ℕ) (i : ℕ) : ℕ := if i ∈ s then 1 else 0

lemma block {s : Finset ℕ} (hs : Realizes s) {l : List ℕ} (hc : clash l) :
    (l.map (bit s)).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp hc
    rw [List.map_cons,List.sum_cons]
    by_cases hi : i ∈ s
    · have hzero : (l.map (bit s)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
        apply if_neg
        intro hjs
        obtain ⟨f,hf,_⟩ := hs
        have hne := (hl j hj).1
        have hq := (hf i hi j hjs hne).2
        rw [(hl j hj).2] at hq
        simp at hq
      rw [hzero]
      simp [bit,hi]
    · simpa [bit,hi] using ih hr

private lemma total (s : Finset ℕ) (sub : s ⊆ range 78) :
    3*s.card =
    3*((∑ i : Idx, bit s (h i)) + (∑ i : Idx, bit s (a i)) +
      (∑ i : Idx, bit s (b i)) + ∑ i : Idx, bit s (c i)) +
      ∑ i : Idx, bit s (e i) := by
  let f := bit s
  have he : ∑ i : Idx, bit s (e i) = 3 * ∑ i ∈ range 6, f (72+i) := by
    change ∑ i : Fin 18, f (72+i.val%6) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => f (72+i%6)) 18]
    have shift (k : ℕ) : ∑ i ∈ range 6, f (72+(6*k+i)%6) = ∑ i ∈ range 6, f (72+i) := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [show 18 = 12+6 by rfl,sum_range_add,show 12 = 6+6 by rfl,sum_range_add]
    have z : ∑ i ∈ range 6, f (72+i%6) = ∑ i ∈ range 6, f (72+i) := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
    have h2 := shift 2
    norm_num at h2 ⊢
    rw [z,h2]
    omega
  have hc : s.card = ∑ i ∈ range 78, f i := by
    have he : (range 78).filter (fun i => i ∈ s) = s := by ext i; simp; exact fun hi => mem_range.mp (sub hi)
    unfold f bit
    rw [← card_filter,he]
  rw [hc,he,show 78 = 72+6 by rfl,sum_range_add,show 72 = 54+18 by rfl,sum_range_add,
    show 54 = 36+18 by rfl,sum_range_add,show 36 = 18+18 by rfl,sum_range_add]
  rw [← Fin.sum_univ_eq_sum_range f 18,← Fin.sum_univ_eq_sum_range (fun i => f (18+i)) 18,
    ← Fin.sum_univ_eq_sum_range (fun i => f (36+i)) 18,← Fin.sum_univ_eq_sum_range (fun i => f (54+i)) 18]
  rw [mul_add]
  rfl

private lemma shift_sum (F : Idx → ℕ) (j : Idx) :
    ∑ i : Idx, F (i+j) = ∑ i : Idx, F i := by
  exact Equiv.sum_comp (Equiv.addRight j) F

private lemma shift_neg (F : Idx → ℕ) (j : Idx) :
    ∑ i : Idx, F (i-j) = ∑ i : Idx, F i := by
  simp_rw [sub_eq_add_neg]
  exact shift_sum F (-j)

private lemma cap (f : Idx → ℕ) (hf : ∀ i, f i ≤ 1) :
    (∑ i, f i) ≤ 18 ∧ (18 ≤ ∑ i, f i → ∀ i, f i = 1) := by
  have cnt : ∑ _i : Idx, (1 : ℕ) = 18 := by simp
  constructor
  · exact (sum_le_sum (fun i _ => hf i)).trans cnt.le
  · intro h i
    by_contra hn
    have hu := sum_lt_sum (s := (univ : Finset Idx)) (fun i _ => hf i)
      ⟨i,mem_univ _,lt_of_le_of_ne (hf i) hn⟩
    omega

private theorem tight {s : Finset ℕ} (hs : Realizes s) (sub : s ⊆ range 78)
    (many : 20 < s.card) :
    (∀ i, bit s (a i)+bit s (a (i+1))+bit s (b i)+bit s (c i) = 1) ∧
    (∀ i, bit s (a i)+bit s (b i)+bit s (c i)+bit s (b (i-1))+bit s (c (i-6))+bit s (e (i-1)) = 1) ∧
    (∀ i, bit s (a i)+bit s (b (i-1))+bit s (c (i-1))+bit s (c i)+bit s (b (i+5))+bit s (e (i-1)) = 1) := by
  let H := fun i => bit s (h i)
  let A := fun i => bit s (a i)
  let B := fun i => bit s (b i)
  let C := fun i => bit s (c i)
  let E := fun i => bit s (e i)
  have f0 := cap (fun i => H i+H (i+1)) (fun i => by
    simpa [H,add_assoc] using block hs (disH i))
  have f1 := cap (fun i => A i+A (i+1)+B i+C i) (fun i => by
    simpa [A,B,C,add_assoc] using block hs (disA i))
  have f2 := cap (fun i => A i+B i+C i+B (i-1)+C (i-6)+E (i-1)) (fun i => by
    simpa [A,B,C,E,add_assoc] using block hs (disB i))
  have f3 := cap (fun i => A i+B (i-1)+C (i-1)+C i+B (i+5)+E (i-1)) (fun i => by
    simpa [A,B,C,E,add_assoc] using block hs (disC i))
  simp only [sum_add_distrib,shift_sum H,shift_sum A,shift_sum B,shift_neg B,shift_neg C,
    shift_neg E] at f0 f1 f2 f3
  have htot : 3*s.card =
      3*((∑ i, H i)+(∑ i, A i)+(∑ i, B i)+∑ i, C i)+∑ i, E i := total s sub
  exact ⟨f1.2 (by omega), f2.2 (by omega), f3.2 (by omega)⟩

private theorem pattern {s : Finset ℕ} (hs : Realizes s) (sub : s ⊆ range 78)
    (many : 20 < s.card) :
    ∃ j : Idx, (j = 0 ∨ j = 1) ∧ e (j+2) ∈ s ∧ e (j+4) ∈ s ∧
      a (j+4) ∈ s ∧ a (j+16) ∈ s ∧ a (j+10) ∈ s := by
  obtain ⟨f,g,l⟩ := tight hs sub many
  let A (i) := bit s (a i)
  let B (i) := bit s (b i)
  let C (i) := bit s (c i)
  let E (i) := bit s (e i)
  have f' (i) : A i + A (i+1) + B i + C i = 1 := f i
  have g' (i) : A (i+1) = B (i-1)+C (i-6)+E (i-1) := by
    have := g i
    have := f i
    unfold A B C E
    omega
  have l' (i) : A (i-1) = C i+B (i+5)+E (i-1) := by
    have hl := l i
    have hf := f (i-1)
    rw [sub_add_cancel] at hf
    unfold A B C E
    omega
  have aux : ∀ i : Idx, i+7+1 = i+8 ∧ i+7-1 = i+1+5 ∧ i+7-6 = i+1 ∧
      e (i+7-1) = e i ∧ i+2+8+8 = i := by decide
  have h8 (i : Idx) : A (i+8) = A i := by
    obtain ⟨h1,h2,h3,h4,_⟩ := aux i
    have p := g' (i+7)
    have q := l' (i+1)
    have h5 : E (i+7-1) = E i := by unfold E; rw [h4]
    rw [h1,h5,h2,h3] at p
    rw [add_sub_cancel_right] at q
    omega
  have h2 (i : Idx) : A (i+2) = A i := by
    have p := h8 (i+2+8)
    rw [(aux i).2.2.2.2,h8] at p
    exact p.symm
  have h11 : ∀ i : Idx, i+1+1 = i+2 ∧ i-1+2 = i+1 := by decide
  have q (i) : A i + A (i+1) = 1 ∧ B i = 0 ∧ C i = 0 := by
    have p := g' (i+1)
    rw [(h11 i).1,add_sub_cancel_right,h2] at p
    have z := l' i
    have t := h2 (i-1)
    rw [(h11 i).2] at t
    have := f' i
    omega
  have ea (i) : E i = A i := by
    have p := g' (i+1)
    rw [(h11 i).1,add_sub_cancel_right,h2,(q i).2.1,(q _).2.2] at p
    omega
  obtain ⟨j,hj,hA⟩ : ∃ j : Idx, (j = 0 ∨ j = 1) ∧ A j = 1 := by
    have p := (q 0).1
    rw [zero_add] at p
    by_cases h : A 0 = 1
    · exact ⟨0,.inl rfl,h⟩
    exact ⟨1,.inr rfl,by omega⟩
  have h4 : ∀ i : Idx, i+2+2 = i+4 ∧ i+2+8 = i+10 ∧ i+8+8 = i+16 := by decide
  have ha2 := (h2 j).trans hA
  have ha4 := (h2 (j+2)).trans ha2
  have ha10 := (h8 (j+2)).trans ha2
  have ha16 := (h8 (j+8)).trans ((h8 j).trans hA)
  rw [(h4 j).1] at ha4
  rw [(h4 j).2.1] at ha10
  rw [(h4 j).2.2] at ha16
  have mem (i) (p : bit s i = 1) : i ∈ s := by simpa [bit] using p
  exact ⟨j,hj,mem _ ((ea _).trans ha2),mem _ ((ea _).trans ha4),mem _ ha4,mem _ ha16,mem _ ha10⟩

private def okTurn (x y z : ℕ) :=
  let p := (y+18-x)%18
  let q := (z+18-y)%18
  let r := (x+18-z)%18
  (2 ≤ p ∧ p ≤ 9 ∧ 2 ≤ q ∧ q ≤ 9 ∧ 2 ≤ r ∧ r ≤ 9) ∨
    (9 ≤ p ∧ p+2 ≤ 18 ∧ 9 ≤ q ∧ q+2 ≤ 18 ∧ 9 ≤ r ∧ r+2 ≤ 18)

private instance (x y z : ℕ) : Decidable (okTurn x y z) := by unfold okTurn; infer_instance

private def blockedAt (x y w r : ℕ) :=
  y ≠ w ∧ x ≠ w ∧ ∀ u v : Idx,
    (pair y w).testBit u = true → (pair w x).testBit v = true → ¬ okTurn r u v

private instance (x y w r : ℕ) : Decidable (blockedAt x y w r) := by
  unfold blockedAt
  infer_instance

private lemma table :
    ∀ j : Fin 2, ∀ r : Idx, 
      let k : Idx := ⟨j,by omega⟩
      let x := e (k+2)
      let y := e (k+4)
      (pair x y).testBit r = true →
      blockedAt x y (a (k+4)) r ∨ blockedAt x y (a (k+16)) r ∨ blockedAt x y (a (k+10)) r := by
  decide +kernel

theorem certificate {s : Finset ℕ} (hs : Realizes s) (sub : s ⊆ range 78) : s.card ≤ 20 := by
  by_contra! h
  obtain ⟨k,hk,hx,hy,h4,h16,h10⟩ := pattern hs sub h
  let x := e (k+2)
  let y := e (k+4)
  have ne : x ≠ y := by unfold x y; rcases hk with rfl|rfl <;> decide
  obtain ⟨f,hf,tri⟩ := hs
  obtain ⟨hr,he⟩ := hf x hx y hy ne
  have bad (w) (hw : w ∈ s) (hw' : blockedAt x y w (f x y)) : False := by
    obtain ⟨yw,xw,hh⟩ := hw'
    obtain ⟨hu,hu'⟩ := hf y hy w hw yw
    obtain ⟨hv,hv'⟩ := hf w hw x hx xw.symm
    exact hh ⟨_,hu⟩ ⟨_,hv⟩ hu' hv' (tri x hx y hy w hw ne yw xw)
  have h2 : k.val < 2 := by rcases hk with rfl|rfl <;> decide
  rcases table ⟨_,h2⟩ ⟨_,hr⟩ he with ht|ht|ht
  · exact bad _ h4 ht
  · exact bad _ h16 ht
  · exact bad _ h10 ht

/-- At most twenty vertices occur in the nine-class non-strict direction system. -/
theorem nine_card [DecidableEq α] (size : 2 ≤ P.card)
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*9)
    (rev : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + 9 = d x y ∨ d x y + 9 = d y x)
    (tri : SendovAverage.Triangle d P 9) :
    P.card ≤ 20 := by
  classical
  have turns : SendovAverage.Turns d P 9 := by
    intro x hx y hy z hz xy yz xz
    rcases tri x hx y hy z hz xy yz xz with h|h <;> omega
  choose! w hw hr using ray_cover d P bd rev turns
  let s := P.image w
  have sub : s ⊆ range 78 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hw x hx)
  have pair_bit (x) (hx : x ∈ P) (y) (hy : y ∈ P) (ne : x ≠ y) :
      (pair (w x) (w y)).testBit (d x y) = true := by
    have hh := rev x hx y hy ne
    have hb := bd y hy x hx
    have hb' := bd x hx y hy
    apply has_bit hb' (hr x hx y hy ne)
    have he : opposite (d x y) = d y x := by unfold opposite; split <;> omega
    rw [he]
    exact hr y hy x hx ne.symm
  have inj : Set.InjOn w P := by
    intro x hx y hy hxy
    by_contra hne
    have hh := pair_bit x hx y hy hne
    have h0 : pair (w y) (w y) = 0 := self_zero ⟨_,hw y hy⟩
    rw [hxy,h0] at hh
    simp at hh
  have pos : 0 < P.card := by omega
  obtain ⟨x0,hx0⟩ := card_pos.mp pos
  let _ : Nonempty α := ⟨x0⟩
  choose! v hv hv' using (fun i (hi : i ∈ s) => mem_image.mp hi)
  have sep {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) : v i ≠ v j := by
    intro he
    exact ne ((hv' i hi).symm.trans ((congrArg w he).trans (hv' j hj)))
  have hs : Realizes s := by
    refine ⟨fun i j => d (v i) (v j),?_,?_⟩
    · intro i hi j hj ne
      refine ⟨bd _ (hv i hi) _ (hv j hj),?_⟩
      have hh := pair_bit _ (hv i hi) _ (hv j hj) (sep hi hj ne)
      rw [hv' i hi,hv' j hj] at hh
      exact hh
    · intro i hi j hj k hk ij jk ik
      exact tri _ (hv i hi) _ (hv j hj) _ (hv k hk) (sep hi hj ij) (sep hj hk jk) (sep hi hk ik)
  exact (card_image_of_injOn inj).symm.le.trans (certificate hs sub)

end SendovNine

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2.H1 := by
  intro N d P size bd rev tri
  have proved := SendovClone.weighted_le_of_unweighted (K := 9) (L := 20) (by decide)
    (fun d P size bd rev tri => SendovNine.nine_card d P size bd rev tri) d P size bd rev tri
  refine le_trans (le_of_eq ?_) proved
  refine Finset.sum_congr rfl ?_
  intro v _
  apply congrArg (fun x : ℕ => 2 ^ x)
  unfold SendovClone.spareRank SendovClone.spareDirs
  apply congrArg (fun X : Finset (Finset ℕ) => X.sup Finset.card)
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
