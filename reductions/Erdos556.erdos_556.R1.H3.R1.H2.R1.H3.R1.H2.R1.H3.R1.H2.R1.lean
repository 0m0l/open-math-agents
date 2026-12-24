import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1`

Step B1 extraction (`outcome_B_extract`) splitting Outcome B (`H3.R1.H2`) into:
* `H1`: Subcase 2b (Bridge closure, `M \ (M1 ∪ M2)` nonempty).
* `H2`: Subcase 2a (`max(|M1|, |M2|) >= k`, Standard / Fallback / `W_out`) + Branch 4 `M0` / Split closure.
-/

/- === Bundled (private) from Thm2_Hop.lean === -/

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H2.R1.H2.R1.H2`

Self-contained proof of Woodall's Hopping Lemma (Lemma 2.4) and the Bipartite Path Hopping
/ Spanning `X`-Path Criterion (Lemma 2.5, `hop_spanning_ok`).
-/

namespace HopSpanning

open SimpleGraph Finset

/-! ### Part 1: Woodall's Hopping Lemma on `Option (Fin M)` -/

section Woodall

variable {M : ℕ} [NeZero M]

/-- A bijection `π : Fin M → Fin M` represents a Hamiltonian path of `G` on `Fin M`. -/
private def IsHamPath (G : SimpleGraph (Option (Fin M))) (π : Fin M → Fin M) : Prop :=
  Function.Bijective π ∧
  ∀ k : Fin M, (hk : k.val + 1 < M) → G.Adj (some (π k)) (some (π ⟨k.val + 1, hk⟩))

/-- `π` preserves both cycle edges `y - 1 — y` and `y — y + 1` of every vertex `y ∈ S`. -/
private def Preserves (S : Finset (Fin M)) (π : Fin M → Fin M) : Prop :=
  ∀ y ∈ S, ∀ k : Fin M, π k = y →
    (∃ h0 : 0 < k.val, π ⟨k.val - 1, by omega⟩ = y - 1 ∨ π ⟨k.val - 1, by omega⟩ = y + 1) ∧
    (∃ h1 : k.val + 1 < M, π ⟨k.val + 1, h1⟩ = y - 1 ∨ π ⟨k.val + 1, h1⟩ = y + 1)

/-- Reversing a Hamiltonian path `π`. -/
private def revPath (π : Fin M → Fin M) : Fin M → Fin M :=
  fun k => π ⟨M - 1 - k.val, by omega⟩

private lemma revPath_isHamPath {G : SimpleGraph (Option (Fin M))} {π : Fin M → Fin M}
    (hπ : IsHamPath G π) : IsHamPath G (revPath π) := by
  have hM0 : 0 < M := NeZero.pos M
  refine ⟨?_, ?_⟩
  · have hinv : Function.Bijective (fun k : Fin M => (⟨M - 1 - k.val, by omega⟩ : Fin M)) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun k => ⟨M - 1 - k.val, by omega⟩, ?_, ?_⟩ <;>
      · intro k; have := k.isLt; ext; dsimp; omega
    exact hπ.1.comp hinv
  · intro k hk
    have h := (hπ.2 ⟨M - 1 - (k.val + 1), by omega⟩ (by dsimp; omega)).symm
    have heq : (⟨M - 1 - (k.val + 1) + 1, by omega⟩ : Fin M) = ⟨M - 1 - k.val, by omega⟩ := by
      ext; dsimp; omega
    rw [heq] at h
    exact h

private lemma revPath_preserves {S : Finset (Fin M)} {π : Fin M → Fin M}
    (hP : Preserves S π) : Preserves S (revPath π) := by
  have hM0 : 0 < M := NeZero.pos M
  intro y hy k hky
  have hklt := k.isLt
  have ⟨⟨h0, ha0⟩, ⟨h1, ha1⟩⟩ := hP y hy ⟨M - 1 - k.val, by omega⟩ hky
  dsimp only at h0 h1
  constructor
  · refine ⟨by omega, ?_⟩
    have heq : (⟨M - 1 - (k.val - 1), by omega⟩ : Fin M) = ⟨M - 1 - k.val + 1, by omega⟩ := by
      ext; dsimp; omega
    simpa only [revPath, heq] using ha1
  · refine ⟨by omega, ?_⟩
    have heq : (⟨M - 1 - (k.val + 1), by omega⟩ : Fin M) = ⟨M - 1 - k.val - 1, by omega⟩ := by
      ext; dsimp; omega
    simpa only [revPath, heq] using ha0

/-- Prefix reversal of `π` on `[0, r - 1]`, deleting `π (r - 1) — π r` and adding `π 0 — π r`. -/
private def prefRev (π : Fin M → Fin M) (r : ℕ) (hr : r < M) : Fin M → Fin M :=
  fun k => if hk : k.val < r then π ⟨r - 1 - k.val, by omega⟩ else π k

omit [NeZero M] in
private lemma prefRev_isHamPath {G : SimpleGraph (Option (Fin M))} {π : Fin M → Fin M}
    (hπ : IsHamPath G π) {r : ℕ} (hr0 : 0 < r) (hr : r < M)
    (hadj : G.Adj (some (π ⟨0, by omega⟩)) (some (π ⟨r, hr⟩))) :
    IsHamPath G (prefRev π r hr) := by
  refine ⟨?_, ?_⟩
  · let f : Fin M → Fin M := fun k => if k.val < r then ⟨r - 1 - k.val, by omega⟩ else k
    have hbij : Function.Bijective f := by
      refine Function.bijective_iff_has_inverse.mpr ⟨f, ?_, ?_⟩ <;>
      · intro k; ext; dsimp only [f]; by_cases h : k.val < r
        · rw [if_pos h, if_pos (by dsimp; omega)]; dsimp; omega
        · rw [if_neg h, if_neg h]
    have hcomp : prefRev π r hr = π ∘ f := by
      funext k; dsimp only [prefRev, f, Function.comp]
      by_cases h : k.val < r
      · rw [dif_pos h, if_pos h]
      · rw [dif_neg h, if_neg h]
    rw [hcomp]; exact hπ.1.comp hbij
  · intro k hk
    dsimp only [prefRev]
    by_cases h1 : k.val + 1 < r
    · rw [dif_pos (by omega), dif_pos h1]
      have h := (hπ.2 ⟨r - 1 - (k.val + 1), by omega⟩ (by dsimp; omega)).symm
      have heq : (⟨r - 1 - (k.val + 1) + 1, by omega⟩ : Fin M) = ⟨r - 1 - k.val, by omega⟩ := by
        ext; dsimp; omega
      rwa [heq] at h
    · by_cases h2 : k.val + 1 = r
      · rw [dif_pos (by omega), dif_neg (by omega)]
        have heq1 : (⟨r - 1 - k.val, by omega⟩ : Fin M) = ⟨0, by omega⟩ := by ext; dsimp; omega
        have heq2 : (⟨k.val + 1, hk⟩ : Fin M) = ⟨r, hr⟩ := by ext; dsimp; omega
        rw [heq1, heq2]; exact hadj
      · rw [dif_neg (by omega), dif_neg (by omega)]
        exact hπ.2 k hk

/-- Every vertex other than `π (r - 1)` and `π r` retains its exact pair of path neighbours
under `prefRev π r hr`. -/
private lemma prefRev_preserves {S : Finset (Fin M)} {π : Fin M → Fin M}
    (hP : Preserves S π) {r : ℕ} (hr0 : 0 < r) (hr : r < M)
    (hw : π ⟨r - 1, by omega⟩ ∉ S) (hy : π ⟨r, hr⟩ ∉ S) :
    Preserves S (prefRev π r hr) := by
  intro u hu k hku
  dsimp only [prefRev] at hku
  by_cases hkr : k.val < r
  · rw [dif_pos hkr] at hku
    have ⟨⟨h0, ha0⟩, ⟨h1, ha1⟩⟩ := hP u hu ⟨r - 1 - k.val, by omega⟩ hku
    dsimp only at h0 h1
    have hkn0 : k.val ≠ 0 := by
      intro hk0; apply hw
      have heq : (⟨r - 1 - k.val, by omega⟩ : Fin M) = ⟨r - 1, by omega⟩ := by ext; dsimp; omega
      rw [← heq, hku]; exact hu
    have hk_lt : k.val + 1 < r := by omega
    constructor
    · refine ⟨by omega, ?_⟩
      dsimp only [prefRev]; rw [dif_pos (by omega)]
      have heq : (⟨r - 1 - (k.val - 1), by omega⟩ : Fin M) = ⟨r - 1 - k.val + 1, by omega⟩ := by
        ext; dsimp; omega
      simpa only [heq] using ha1
    · refine ⟨by omega, ?_⟩
      dsimp only [prefRev]; rw [dif_pos hk_lt]
      have heq : (⟨r - 1 - (k.val + 1), by omega⟩ : Fin M) = ⟨r - 1 - k.val - 1, by omega⟩ := by
        ext; dsimp; omega
      simpa only [heq] using ha0
  · rw [dif_neg hkr] at hku
    have hkr_gt : r < k.val := by
      have hne : k.val ≠ r := by
        intro heq; apply hy
        have : k = ⟨r, hr⟩ := Fin.ext heq
        rw [← this, hku]; exact hu
      omega
    have ⟨⟨h0, ha0⟩, ⟨h1, ha1⟩⟩ := hP u hu k hku
    constructor
    · refine ⟨by omega, ?_⟩
      dsimp only [prefRev]; rw [dif_neg (by omega)]; exact ha0
    · refine ⟨h1, ?_⟩
      dsimp only [prefRev]; rw [dif_neg (by omega)]; exact ha1

/-- Woodall's inductive sets `X_j` and `Y_j` on `Fin M` for `G` on `Option (Fin M)`. -/
private def woodallXY (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] :
    ℕ → Finset (Fin M) × Finset (Fin M)
  | 0 => (∅, ∅)
  | j + 1 =>
    let prevY := (woodallXY G j).2
    let Xj := Finset.univ.filter (fun u : Fin M =>
      G.Adj none (some u) ∨ ∃ y ∈ prevY, G.Adj (some y) (some u))
    let Yj := Finset.univ.filter (fun v : Fin M => v - 1 ∈ Xj ∧ v + 1 ∈ Xj)
    (Xj, Yj)

private def wX (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] (j : ℕ) : Finset (Fin M) :=
  (woodallXY G j).1

private def wY (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] (j : ℕ) : Finset (Fin M) :=
  (woodallXY G j).2

private lemma mem_wX_succ (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] (j : ℕ) (u : Fin M) :
    u ∈ wX G (j + 1) ↔ G.Adj none (some u) ∨ ∃ y ∈ wY G j, G.Adj (some y) (some u) := by
  simp only [wX, wY, woodallXY, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_wY_succ (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] (j : ℕ) (v : Fin M) :
    v ∈ wY G (j + 1) ↔ v - 1 ∈ wX G (j + 1) ∧ v + 1 ∈ wX G (j + 1) := by
  simp only [wX, wY, woodallXY, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma wX_mono (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] :
    ∀ j : ℕ, wX G j ⊆ wX G (j + 1) ∧ wY G j ⊆ wY G (j + 1) := by
  intro j
  induction j with
  | zero => exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | succ j ih =>
    have hX : wX G (j + 1) ⊆ wX G (j + 2) := by
      intro u hu
      rw [mem_wX_succ] at hu ⊢
      rcases hu with h0 | ⟨y, hy, hadj⟩
      · exact Or.inl h0
      · exact Or.inr ⟨y, ih.2 hy, hadj⟩
    have hY : wY G (j + 1) ⊆ wY G (j + 2) := by
      intro v hv
      rw [mem_wY_succ] at hv ⊢
      exact ⟨hX hv.1, hX hv.2⟩
    exact ⟨hX, hY⟩

private lemma wX_mono_le (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj]
    {i j : ℕ} (hij : i ≤ j) : wX G i ⊆ wX G j ∧ wY G i ⊆ wY G j := by
  induction hij with
  | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | @step m _ ih => exact ⟨ih.1.trans (wX_mono G m).1, ih.2.trans (wX_mono G m).2⟩

/-- Core cyclic path `v, v + 1, ..., v - 1` on `Fin M`, preserving all vertices outside `{v, v - 1}`. -/
private lemma cycPath_props {G : SimpleGraph (Option (Fin M))} (hM3 : 3 ≤ M)
    (hcyc : ∀ i : Fin M, G.Adj (some i) (some (i + 1))) (v : Fin M) :
    let π : Fin M → Fin M := fun k => v + k
    IsHamPath G π ∧
    v + ⟨0, by omega⟩ = v ∧
    v + ⟨M - 1, by omega⟩ = v - 1 ∧
    ∀ S : Finset (Fin M), v ∉ S → v - 1 ∉ S → Preserves S π := by
  intro π
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Function.bijective_iff_has_inverse.mpr ⟨fun x => x - v, fun x => add_sub_cancel_left v x, fun x => by dsimp only [π]; abel⟩
  · intro k hk
    have heq : (⟨k.val + 1, hk⟩ : Fin M) = k + 1 := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hk]
    show G.Adj (some (v + k)) (some (v + ⟨k.val + 1, hk⟩))
    rw [heq, ← add_assoc]; exact hcyc (v + k)
  · show v + ⟨0, by omega⟩ = v; exact add_zero v
  · show v + ⟨M - 1, by omega⟩ = v - 1
    have h1 : (⟨M - 1, by omega⟩ : Fin M) + 1 = 0 := by
      ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M)]; rw [show M - 1 + 1 = M by omega, Nat.mod_self]
    have : v + ⟨M - 1, by omega⟩ + 1 = v := by rw [add_assoc, h1, add_zero]
    exact eq_sub_of_add_eq this
  · intro S hv hv1 y hy k hky
    have hklt := k.isLt
    have hk0 : 0 < k.val := by
      by_contra h0; push Not at h0
      have : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this] at hky
      have hvy : v = y := by simpa [π] using hky
      exact hv (hvy ▸ hy)
    have hk1 : k.val + 1 < M := by
      by_contra h1; push Not at h1
      have : k = ⟨M - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this] at hky
      have hm1 : v + ⟨M - 1, by omega⟩ = v - 1 := by
        have h' : (⟨M - 1, by omega⟩ : Fin M) + 1 = 0 := by
          ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M)]; rw [show M - 1 + 1 = M by omega, Nat.mod_self]
        exact eq_sub_of_add_eq (by rw [add_assoc, h', add_zero])
      have hv1y : v - 1 = y := hm1.symm.trans hky
      exact hv1 (hv1y ▸ hy)
    constructor
    · refine ⟨hk0, Or.inl ?_⟩
      show v + ⟨k.val - 1, by omega⟩ = y - 1
      rw [← hky]; dsimp only [π]
      have : (⟨k.val - 1, by omega⟩ : Fin M) + 1 = k := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
      exact eq_sub_of_add_eq (by rw [add_assoc, this])
    · refine ⟨hk1, Or.inr ?_⟩
      show v + ⟨k.val + 1, hk1⟩ = y + 1
      rw [← hky]; dsimp only [π]
      have : (⟨k.val + 1, hk1⟩ : Fin M) = k + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hk1]
      rw [this, ← add_assoc]

set_option maxHeartbeats 800000 in
/-- Woodall's Hopping Lemma (Lemma 2.4). -/
private theorem woodall_hopping (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj]
    (hM3 : 3 ≤ M)
    (hcyc : ∀ i : Fin M, G.Adj (some i) (some (i + 1)))
    (hnoham : ¬ ∃ f : Fin (M + 1) → Option (Fin M),
      Function.Bijective f ∧ ∀ k : Fin (M + 1), G.Adj (f k) (f (k + 1))) :
    ∀ j : ℕ, 1 ≤ j →
      (∀ π : Fin M → Fin M, IsHamPath G π → Preserves (wY G (j - 1)) π →
        π ⟨0, by omega⟩ ∈ wX G j → π ⟨M - 1, by omega⟩ ∈ wX G j → False) ∧
      (∀ v : Fin M, v ∈ wX G j → v + 1 ∈ wX G j → False) ∧
      Disjoint (wX G j) (wY G (j - 1)) ∧
      Disjoint (wX G j) (wY G j) ∧
      (∀ a b : Fin M, a ≠ b → a + 1 ∈ wX G j → b + 1 ∈ wX G j → ¬ G.Adj (some a) (some b)) := by
  have hMpos : 0 < M := by omega
  have hclose_none : ∀ π : Fin M → Fin M, IsHamPath G π →
      G.Adj none (some (π ⟨0, hMpos⟩)) → G.Adj none (some (π ⟨M - 1, by omega⟩)) → False := by
    intro π hπ h0 h1
    apply hnoham
    have : NeZero (M + 1) := ⟨by omega⟩
    let f : Fin (M + 1) → Option (Fin M) := fun k =>
      if hk : k.val < M then some (π ⟨k.val, hk⟩) else none
    refine ⟨f, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro a b hab
        have haL := a.isLt; have hbL := b.isLt
        ext; dsimp only [f] at hab
        by_cases ha : a.val < M <;> by_cases hb : b.val < M
        · rw [dif_pos ha, dif_pos hb] at hab
          have heq := congrArg Fin.val (hπ.1.1 (Option.some.inj hab))
          exact heq
        · rw [dif_pos ha, dif_neg hb] at hab; exact False.elim (Option.some_ne_none _ hab)
        · rw [dif_neg ha, dif_pos hb] at hab; exact False.elim (Option.some_ne_none _ hab.symm)
        · omega
      · intro o
        cases o with
        | none => exact ⟨⟨M, by omega⟩, by simp [f]⟩
        | some v =>
          obtain ⟨k, rfl⟩ := hπ.1.2 v
          exact ⟨⟨k.val, by omega⟩, by simp [f, k.isLt]⟩
    · intro k
      have hkL := k.isLt
      by_cases hkM : k.val = M
      · have hk1 : (k + 1 : Fin (M + 1)) = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_add, hkM, Nat.mod_eq_of_lt (by omega : 1 < M + 1)]
        rw [hk1]; dsimp only [f]; rw [dif_neg (by omega), dif_pos hMpos]; exact h0
      · have hk1_val : (k + 1 : Fin (M + 1)).val = k.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M + 1), Nat.mod_eq_of_lt (by omega : k.val + 1 < M + 1)]
        by_cases hkM1 : k.val + 1 = M
        · have hf1 : f k = some (π ⟨M - 1, by omega⟩) := by
            dsimp only [f]; rw [dif_pos (by omega)]; congr 2; ext; dsimp; omega
          have hf2 : f (k + 1) = none := by dsimp only [f]; rw [hk1_val, dif_neg (by omega)]
          rw [hf1, hf2]; exact h1.symm
        · have hf1 : f k = some (π ⟨k.val, by omega⟩) := by dsimp only [f]; rw [dif_pos (by omega)]
          have hf2 : f (k + 1) = some (π ⟨k.val + 1, by omega⟩) := by
            dsimp only [f]; rw [dif_pos (by omega)]; congr 2; ext; dsimp; exact hk1_val
          rw [hf1, hf2]; exact hπ.2 ⟨k.val, by omega⟩ (by dsimp; omega)
  have hmain : ∀ j : ℕ, 1 ≤ j →
      (∀ π : Fin M → Fin M, IsHamPath G π → Preserves (wY G (j - 1)) π →
        π ⟨0, hMpos⟩ ∈ wX G j → π ⟨M - 1, by omega⟩ ∈ wX G j → False) ∧
      (∀ v : Fin M, v ∈ wX G j → v + 1 ∈ wX G j → False) ∧
      Disjoint (wX G j) (wY G (j - 1)) ∧
      Disjoint (wX G j) (wY G j) := by
    intro j
    induction j with
    | zero => intro h0; omega
    | succ j ih =>
      intro _
      have hPa : ∀ π : Fin M → Fin M, IsHamPath G π → Preserves (wY G j) π →
          π ⟨0, hMpos⟩ ∈ wX G (j + 1) → π ⟨M - 1, by omega⟩ ∈ wX G (j + 1) → False := by
        intro π hπ hP ha hb
        cases j with
        | zero =>
          rw [mem_wX_succ] at ha hb; simp only [wY, woodallXY, Finset.notMem_empty, false_and, exists_false, or_false] at ha hb
          exact hclose_none π hπ ha hb
        | succ j' =>
          have ⟨hPa_prev, _, _, hDisj_prev⟩ := ih (by omega)
          have hsubY : wY G j' ⊆ wY G (j' + 1) := (wX_mono G j').2
          have hP_prev : Preserves (wY G j') π := fun u hu => hP u (hsubY hu)
          by_cases ha_old : π ⟨0, hMpos⟩ ∈ wX G (j' + 1)
          · by_cases hb_old : π ⟨M - 1, by omega⟩ ∈ wX G (j' + 1)
            · exact hPa_prev π hπ hP_prev ha_old hb_old
            · have hb_mem := hb
              rw [mem_wX_succ] at hb_mem
              rcases hb_mem with hnone | ⟨y, hy, hadj_yb⟩
              · exact hb_old (by rw [mem_wX_succ]; exact Or.inl hnone)
              · have hy_not_old : y ∉ wY G j' := fun hy' =>
                  hb_old (by rw [mem_wX_succ]; exact Or.inr ⟨y, hy', hadj_yb⟩)
                let ρ := revPath π
                have hρ := revPath_isHamPath hπ
                have hPρ := revPath_preserves hP
                obtain ⟨ky, hky⟩ := hρ.1.2 y
                have ⟨⟨hky0, hleft⟩, _⟩ := hPρ y hy ky hky
                have hadj0 : G.Adj (some (ρ ⟨0, hMpos⟩)) (some (ρ ky)) := by
                  have h0eq : ρ ⟨0, hMpos⟩ = π ⟨M - 1, by omega⟩ := rfl
                  change G.Adj (some (ρ ⟨0, hMpos⟩)) (some (revPath π ky))
                  rw [h0eq, hky]; exact hadj_yb.symm
                have hwX : ρ ⟨ky.val - 1, by omega⟩ ∈ wX G (j' + 1) := by
                  have hy_def := hy
                  rw [mem_wY_succ] at hy_def
                  change revPath π ⟨ky.val - 1, by omega⟩ ∈ wX G (j' + 1)
                  rcases hleft with h1 | h2
                  · rw [h1]; exact hy_def.1
                  · rw [h2]; exact hy_def.2
                have hw_notY : ρ ⟨ky.val - 1, by omega⟩ ∉ wY G j' := fun hwY =>
                  Finset.disjoint_left.mp hDisj_prev hwX (hsubY hwY)
                let ρ' := prefRev ρ ky.val ky.isLt
                have hρ' := prefRev_isHamPath hρ hky0 ky.isLt hadj0
                have hPρ' := prefRev_preserves (fun u hu => hPρ u (hsubY hu)) hky0 ky.isLt hw_notY (by rwa [hky])
                have h0' : ρ' ⟨0, hMpos⟩ ∈ wX G (j' + 1) := by
                  dsimp only [ρ', prefRev]; rw [dif_pos hky0]
                  have heq : (⟨ky.val - 1 - 0, by omega⟩ : Fin M) = ⟨ky.val - 1, by omega⟩ := by ext; simp
                  rw [heq]; exact hwX
                have h1' : ρ' ⟨M - 1, by omega⟩ ∈ wX G (j' + 1) := by
                  dsimp only [ρ', prefRev]; rw [dif_neg (by omega)]
                  have heq : ρ ⟨M - 1, by omega⟩ = π ⟨0, hMpos⟩ := by
                    dsimp only [ρ, revPath]; congr 1; ext; dsimp; omega
                  rw [heq]; exact ha_old
                exact hPa_prev ρ' hρ' hPρ' h0' h1'
          · have ha_mem := ha
            rw [mem_wX_succ] at ha_mem
            rcases ha_mem with hnone | ⟨y, hy, hadj_ya⟩
            · exact ha_old (by rw [mem_wX_succ]; exact Or.inl hnone)
            · have hy_not_old : y ∉ wY G j' := fun hy' =>
                ha_old (by rw [mem_wX_succ]; exact Or.inr ⟨y, hy', hadj_ya⟩)
              obtain ⟨ky, hky⟩ := hπ.1.2 y
              have ⟨⟨hky0, hleft⟩, ⟨hky1, hright⟩⟩ := hP y hy ky hky
              have hadj0 : G.Adj (some (π ⟨0, hMpos⟩)) (some (π ky)) := by rw [hky]; exact hadj_ya.symm
              have hwX : π ⟨ky.val - 1, by omega⟩ ∈ wX G (j' + 1) := by
                have hy_def := hy
                rw [mem_wY_succ] at hy_def
                rcases hleft with h1 | h2
                · rw [h1]; exact hy_def.1
                · rw [h2]; exact hy_def.2
              have hw_notY : π ⟨ky.val - 1, by omega⟩ ∉ wY G j' := fun hwY =>
                Finset.disjoint_left.mp hDisj_prev hwX (hsubY hwY)
              let π1 := prefRev π ky.val ky.isLt
              have hπ1 := prefRev_isHamPath hπ hky0 ky.isLt hadj0
              have hP1_old := prefRev_preserves hP_prev hky0 ky.isLt hw_notY (by rwa [hky])
              have h1_start : π1 ⟨0, hMpos⟩ ∈ wX G (j' + 1) := by
                dsimp only [π1, prefRev]; rw [dif_pos hky0]
                have heq : (⟨ky.val - 1 - 0, by omega⟩ : Fin M) = ⟨ky.val - 1, by omega⟩ := by ext; simp
                rw [heq]; exact hwX
              have h1_end_eq : π1 ⟨M - 1, by omega⟩ = π ⟨M - 1, by omega⟩ := by
                dsimp only [π1, prefRev]; rw [dif_neg (by omega)]
              by_cases hb_old : π ⟨M - 1, by omega⟩ ∈ wX G (j' + 1)
              · exact hPa_prev π1 hπ1 hP1_old h1_start (by rwa [h1_end_eq])
              · have hb_mem := hb
                rw [mem_wX_succ] at hb_mem
                rcases hb_mem with hnone | ⟨y', hy', hadj_yb⟩
                · exact hb_old (by rw [mem_wX_succ]; exact Or.inl hnone)
                · have hy'_not_old : y' ∉ wY G j' := fun hy'' =>
                    hb_old (by rw [mem_wX_succ]; exact Or.inr ⟨y', hy'', hadj_yb⟩)
                  let ρ := revPath π1
                  have hρ := revPath_isHamPath hπ1
                  have hPρ_old := revPath_preserves hP1_old
                  obtain ⟨ky', hky'⟩ := hρ.1.2 y'
                  have hky'_pos_and_X : ∃ h0 : 0 < ky'.val, ρ ⟨ky'.val - 1, by omega⟩ ∈ wX G (j' + 1) := by
                    by_cases hy'eq : y' = y
                    · have hky'_val : ky'.val = M - 1 - ky.val := by
                        have h1 : revPath π1 ⟨M - 1 - ky.val, by omega⟩ = y' := by
                          rw [hy'eq]
                          dsimp only [revPath, π1, prefRev]
                          have heq : M - 1 - (M - 1 - ky.val) = ky.val := by omega
                          rw [dif_neg (by omega)]
                          have heq2 : (⟨M - 1 - (M - 1 - ky.val), by omega⟩ : Fin M) = ky := Fin.ext heq
                          rw [heq2]; exact hky
                        exact congrArg Fin.val (hρ.1.1 (Eq.trans hky' h1.symm))
                      refine ⟨by omega, ?_⟩
                      have hval : ρ ⟨ky'.val - 1, by omega⟩ = π ⟨ky.val + 1, hky1⟩ := by
                        dsimp only [ρ, revPath, π1, prefRev]
                        rw [dif_neg (by omega)]
                        congr 1; ext; dsimp; omega
                      rw [hval]
                      have hy_def := hy
                      rw [mem_wY_succ] at hy_def
                      rcases hright with h1 | h2
                      · rw [h1]; exact hy_def.1
                      · rw [h2]; exact hy_def.2
                    · have hP1_y' : Preserves {y'} π1 := by
                        apply prefRev_preserves (fun u hu => hP u (by rw [Finset.mem_singleton.mp hu]; exact hy')) hky0 ky.isLt
                        · intro hmem; rw [Finset.mem_singleton] at hmem
                          exact Finset.disjoint_left.mp hDisj_prev hwX (hmem ▸ hy')
                        · intro hmem; rw [Finset.mem_singleton] at hmem; rw [hky] at hmem; exact hy'eq hmem.symm
                      have hPρ_y' := revPath_preserves hP1_y'
                      have ⟨⟨h0, hleft'⟩, _⟩ := hPρ_y' y' (Finset.mem_singleton_self y') ky' hky'
                      refine ⟨h0, ?_⟩
                      have hy'_def := hy'
                      rw [mem_wY_succ] at hy'_def
                      change revPath π1 ⟨ky'.val - 1, by omega⟩ ∈ wX G (j' + 1)
                      rcases hleft' with h1 | h2
                      · rw [h1]; exact hy'_def.1
                      · rw [h2]; exact hy'_def.2
                  obtain ⟨hky'0, hw'X⟩ := hky'_pos_and_X
                  have hadj0' : G.Adj (some (ρ ⟨0, hMpos⟩)) (some (ρ ky')) := by
                    have h0eq : ρ ⟨0, hMpos⟩ = π ⟨M - 1, by omega⟩ := h1_end_eq
                    change G.Adj (some (ρ ⟨0, hMpos⟩)) (some (revPath π1 ky'))
                    rw [h0eq, hky']; exact hadj_yb.symm
                  have hw'_notY : ρ ⟨ky'.val - 1, by omega⟩ ∉ wY G j' := fun hwY =>
                    Finset.disjoint_left.mp hDisj_prev hw'X (hsubY hwY)
                  let ρ' := prefRev ρ ky'.val ky'.isLt
                  have hρ' := prefRev_isHamPath hρ hky'0 ky'.isLt hadj0'
                  have hPρ' := prefRev_preserves hPρ_old hky'0 ky'.isLt hw'_notY (by rwa [hky'])
                  have h0' : ρ' ⟨0, hMpos⟩ ∈ wX G (j' + 1) := by
                    dsimp only [ρ', prefRev]; rw [dif_pos hky'0]
                    have heq : (⟨ky'.val - 1 - 0, by omega⟩ : Fin M) = ⟨ky'.val - 1, by omega⟩ := by ext; simp
                    rw [heq]; exact hw'X
                  have h1' : ρ' ⟨M - 1, by omega⟩ ∈ wX G (j' + 1) := by
                    dsimp only [ρ', prefRev]; rw [dif_neg (by omega)]
                    have heq : ρ ⟨M - 1, by omega⟩ = π1 ⟨0, hMpos⟩ := by
                      dsimp only [ρ, revPath]; congr 1; ext; dsimp; omega
                    rw [heq]; exact h1_start
                  exact hPa_prev ρ' hρ' hPρ' h0' h1'
      have hDisj_prev_step : Disjoint (wX G (j + 1)) (wY G j) := by
        cases j with
        | zero => exact Finset.disjoint_empty_right _
        | succ j' =>
          have ⟨hPa_prev, _, _, hDisj_prev⟩ := ih (by omega)
          have hsubY : wY G j' ⊆ wY G (j' + 1) := (wX_mono G j').2
          refine Finset.disjoint_left.mpr (fun v hvX hvY => ?_)
          have hv_not_oldX : v ∉ wX G (j' + 1) := fun h => Finset.disjoint_left.mp hDisj_prev h hvY
          have hvX_mem := hvX
          rw [mem_wX_succ] at hvX_mem
          rcases hvX_mem with hnone | ⟨y, hy, hadj_yv⟩
          · exact hv_not_oldX (by rw [mem_wX_succ]; exact Or.inl hnone)
          · have hy_not_old : y ∉ wY G j' := fun hy' =>
              hv_not_oldX (by rw [mem_wX_succ]; exact Or.inr ⟨y, hy', hadj_yv⟩)
            have hv_not_oldY : v ∉ wY G j' := fun hv' => by
              have hyX : y ∈ wX G (j' + 1) := by
                rw [mem_wX_succ]
                exact Or.inr ⟨v, hv', hadj_yv.symm⟩
              exact Finset.disjoint_left.mp hDisj_prev hyX hy
            have hv_def := hvY
            rw [mem_wY_succ] at hv_def
            have hv1_oldX : v - 1 ∈ wX G (j' + 1) := hv_def.1
            have hv1_not_Y : v - 1 ∉ wY G (j' + 1) := fun h => Finset.disjoint_left.mp hDisj_prev hv1_oldX h
            have ⟨hπc, hc0, hc1, hPc⟩ := cycPath_props hM3 hcyc v
            let πc : Fin M → Fin M := fun k => v + k
            have hPc_old : Preserves (wY G j') πc := hPc (wY G j') hv_not_oldY (fun h => hv1_not_Y (hsubY h))
            have hy_ne_v : y ≠ v := fun h => G.ne_of_adj hadj_yv (congrArg some h)
            have hy_ne_v1 : y ≠ v - 1 := fun h => hv1_not_Y (h ▸ hy)
            have hPc_y : Preserves {y} πc :=
              hPc {y} (Finset.notMem_singleton.mpr hy_ne_v.symm) (Finset.notMem_singleton.mpr hy_ne_v1.symm)
            obtain ⟨ky, hky⟩ := hπc.1.2 y
            have ⟨⟨hky0, hleft⟩, _⟩ := hPc_y y (Finset.mem_singleton_self y) ky hky
            have hadj0 : G.Adj (some (πc ⟨0, hMpos⟩)) (some (πc ky)) := by
              change G.Adj (some (v + ⟨0, hMpos⟩)) (some ((fun k => v + k) ky))
              rw [hc0, hky]; exact hadj_yv.symm
            have hwX : πc ⟨ky.val - 1, by omega⟩ ∈ wX G (j' + 1) := by
              have hy_def := hy
              rw [mem_wY_succ] at hy_def
              rcases hleft with h1 | h2
              · rw [h1]; exact hy_def.1
              · rw [h2]; exact hy_def.2
            have hw_notY : πc ⟨ky.val - 1, by omega⟩ ∉ wY G j' := fun h =>
              Finset.disjoint_left.mp hDisj_prev hwX (hsubY h)
            let π' := prefRev πc ky.val ky.isLt
            have hπ' := prefRev_isHamPath hπc hky0 ky.isLt hadj0
            have hP' := prefRev_preserves hPc_old hky0 ky.isLt hw_notY (by change (fun k => v + k) ky ∉ _; rw [hky]; exact hy_not_old)
            have h0' : π' ⟨0, hMpos⟩ ∈ wX G (j' + 1) := by
              dsimp only [π', prefRev]; rw [dif_pos hky0]
              have heq : (⟨ky.val - 1 - 0, by omega⟩ : Fin M) = ⟨ky.val - 1, by omega⟩ := by ext; simp
              rw [heq]; exact hwX
            have h1' : π' ⟨M - 1, by omega⟩ ∈ wX G (j' + 1) := by
              dsimp only [π', prefRev]; rw [dif_neg (by omega)]
              change v + ⟨M - 1, by omega⟩ ∈ wX G (j' + 1); rw [hc1]; exact hv1_oldX
            exact hPa_prev π' hπ' hP' h0' h1'
      have hPb : ∀ v : Fin M, v ∈ wX G (j + 1) → v + 1 ∈ wX G (j + 1) → False := by
        intro v hv hv1
        have ⟨hπc, hc0, hc1, hPc⟩ := cycPath_props hM3 hcyc (v + 1)
        have h1notY : v + 1 ∉ wY G j := fun h => Finset.disjoint_left.mp hDisj_prev_step hv1 h
        have hv_eq : v + 1 - 1 = v := add_sub_cancel_right v 1
        have h0notY : v + 1 - 1 ∉ wY G j := by rw [hv_eq]; exact fun h => Finset.disjoint_left.mp hDisj_prev_step hv h
        exact hPa (fun k => (v + 1) + k) hπc (hPc (wY G j) h1notY h0notY)
          (by show (v + 1) + ⟨0, hMpos⟩ ∈ _; rw [hc0]; exact hv1)
          (by show (v + 1) + ⟨M - 1, by omega⟩ ∈ _; rw [hc1, hv_eq]; exact hv)
      have hDisj_cur : Disjoint (wX G (j + 1)) (wY G (j + 1)) := by
        refine Finset.disjoint_left.mpr (fun v hvX hvY => ?_)
        rw [mem_wY_succ] at hvY
        exact hPb v hvX hvY.2
      exact ⟨hPa, hPb, hDisj_prev_step, hDisj_cur⟩
  intro j hj
  have ⟨hPa, hPb, hDisj_prev, hDisj_cur⟩ := hmain j hj
  refine ⟨hPa, hPb, hDisj_prev, hDisj_cur, ?_⟩
  intro a b hab ha1 hb1 hadj_ab
  have ha1_nY : a + 1 ∉ wY G (j - 1) := fun h => Finset.disjoint_left.mp hDisj_prev ha1 h
  have hb1_nY : b + 1 ∉ wY G (j - 1) := fun h => Finset.disjoint_left.mp hDisj_prev hb1 h
  have ha_nY : a ∉ wY G (j - 1) := by
    intro haY
    have hbX : b ∈ wX G j := by
      cases j with
      | zero => omega
      | succ j' =>
        rw [mem_wX_succ]
        exact Or.inr ⟨a, haY, hadj_ab⟩
    exact hPb b hbX hb1
  have hb_nY : b ∉ wY G (j - 1) := by
    intro hbY
    have haX : a ∈ wX G j := by
      cases j with
      | zero => omega
      | succ j' =>
        rw [mem_wX_succ]
        exact Or.inr ⟨b, hbY, hadj_ab.symm⟩
    exact hPb a haX ha1
  set s := (b - a).val
  have hs_pos : 0 < s := by
    by_contra h0; push Not at h0
    exact hab (sub_eq_zero.mp (Fin.ext (by omega : (b - a).val = 0))).symm
  have hs_lt : s < M := (b - a).isLt
  let π : Fin M → Fin M := fun k =>
    if k.val < s then a + 1 + k
    else a - ⟨k.val - s, by omega⟩
  have hπ_bij : Function.Bijective π := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun x =>
      if hx : (x - (a + 1)).val < s then ⟨(x - (a + 1)).val, by omega⟩
      else ⟨s + (a - x).val, by
        have hax : (a - x).val < M - s := by
          have hlt1 := (x - (a + 1)).isLt
          have hlt2 := (a - x).isLt
          by_contra hge; push Not at hge
          have h1 : (x - (a + 1)).val = M - 1 - (a - x).val := by
            have hsum : (x - (a + 1)) + (a - x) + 1 = 0 := by abel
            have hval := congrArg Fin.val hsum
            simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)] at hval
            have hmod : ((x - (a + 1)).val + (a - x).val + 1) % M = 0 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hval; exact hval
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
            have hq1 : q = 1 := by nlinarith
            rw [hq1, mul_one] at hq; omega
          omega
        omega⟩, ?_, ?_⟩
    · intro k
      have hkL := k.isLt
      by_cases hks : k.val < s
      · have hπk : π k = a + 1 + k := by dsimp only [π]; rw [if_pos hks]
        rw [hπk]; dsimp only
        have hsub : (a + 1 + k - (a + 1)).val < s := by rwa [add_sub_cancel_left]
        rw [dif_pos hsub]; ext; dsimp; rw [add_sub_cancel_left]
      · have hπk : π k = a - ⟨k.val - s, by omega⟩ := by dsimp only [π]; rw [if_neg hks]
        rw [hπk]; dsimp only
        have hax : a - (a - ⟨k.val - s, by omega⟩) = ⟨k.val - s, by omega⟩ := by abel
        have hnot : ¬ ((a - ⟨k.val - s, by omega⟩) - (a + 1)).val < s := by
          have hval : ((a - ⟨k.val - s, by omega⟩) - (a + 1)).val = M - 1 - (k.val - s) := by
            have hsum : ((a - ⟨k.val - s, by omega⟩) - (a + 1)) + ⟨k.val - s, by omega⟩ + 1 = 0 := by abel
            have hv := congrArg Fin.val hsum
            simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)] at hv
            have hlt1 := ((a - ⟨k.val - s, by omega⟩) - (a + 1)).isLt
            have hlt2 : k.val - s < M := by omega
            have hmod : (((a - ⟨k.val - s, by omega⟩) - (a + 1)).val + (k.val - s) + 1) % M = 0 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv; exact hv
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
            have hq1 : q = 1 := by nlinarith
            rw [hq1, mul_one] at hq; omega
          omega
        rw [dif_neg hnot]; ext; dsimp; rw [hax]; dsimp; omega
    · intro x
      dsimp only
      by_cases hx : (x - (a + 1)).val < s
      · rw [dif_pos hx]; dsimp only [π]; rw [if_pos hx]
        have hmk : (⟨(x - (a + 1)).val, by omega⟩ : Fin M) = x - (a + 1) := Fin.ext rfl
        rw [hmk]; abel
      · rw [dif_neg hx]; dsimp only [π]
        rw [if_neg (by omega)]
        have hmk : (⟨s + (a - x).val - s, by omega⟩ : Fin M) = a - x := by ext; dsimp; omega
        rw [hmk]; abel
  have hπ_ham : IsHamPath G π := by
    refine ⟨hπ_bij, ?_⟩
    intro k hk
    by_cases h1 : k.val + 1 < s
    · dsimp only [π]; rw [if_pos (by omega), if_pos h1]
      have heq : (⟨k.val + 1, hk⟩ : Fin M) = k + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hk]
      rw [heq, ← add_assoc]; exact hcyc (a + 1 + k)
    · by_cases h2 : k.val + 1 = s
      · dsimp only [π]; rw [if_pos (by omega), if_neg (by omega)]
        have hleft : a + 1 + k = b := by
          have hk_eq : (1 : Fin M) + k = b - a := by
            ext; simp [Fin.val_add, s, Nat.mod_eq_of_lt (by omega : 1 < M), show 1 + k.val = s by omega, Nat.mod_eq_of_lt hs_lt]
          rw [add_assoc, hk_eq]; abel
        have hright : a - ⟨k.val + 1 - s, by omega⟩ = a := by
          have : (⟨k.val + 1 - s, by omega⟩ : Fin M) = 0 := by ext; dsimp; omega
          rw [this, sub_zero]
        rw [hleft, hright]; exact hadj_ab.symm
      · dsimp only [π]; rw [if_neg (by omega), if_neg (by omega)]
        have h := (hcyc (a - ⟨k.val + 1 - s, by omega⟩)).symm
        have heq : a - ⟨k.val + 1 - s, by omega⟩ + 1 = a - ⟨k.val - s, by omega⟩ := by
          have h1' : (⟨k.val - s, by omega⟩ : Fin M) + 1 = ⟨k.val + 1 - s, by omega⟩ := by
            ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)]; rw [show k.val - s + 1 = k.val + 1 - s by omega, Nat.mod_eq_of_lt (by omega : k.val + 1 - s < M)]
          rw [← h1']; abel
        rwa [heq] at h
  have hπ_pres : Preserves (wY G (j - 1)) π := by
    intro y hy k hky
    have hk_ne0 : k.val ≠ 0 := by
      intro hk0; apply ha1_nY
      have : π k = a + 1 := by dsimp only [π]; rw [if_pos (by omega)]; have : k = 0 := Fin.ext hk0; rw [this, add_zero]
      rw [← this, hky]; exact hy
    have hk_ne_s1 : k.val ≠ s - 1 := by
      intro hks1; apply hb_nY
      have : π k = b := by
        dsimp only [π]; rw [if_pos (by omega)]
        have hk_eq : (1 : Fin M) + k = b - a := by
          ext; simp [Fin.val_add, s, Nat.mod_eq_of_lt (by omega : 1 < M), show 1 + k.val = s by omega, Nat.mod_eq_of_lt hs_lt]
        rw [add_assoc, hk_eq]; abel
      rw [← this, hky]; exact hy
    have hk_ne_s : k.val ≠ s := by
      intro hks; apply ha_nY
      have : π k = a := by
        dsimp only [π]; rw [if_neg (by omega)]
        have : (⟨k.val - s, by omega⟩ : Fin M) = 0 := by ext; dsimp; omega
        rw [this, sub_zero]
      rw [← this, hky]; exact hy
    have hk_ne_last : k.val ≠ M - 1 := by
      intro hkM; apply hb1_nY
      have : π k = b + 1 := by
        dsimp only [π]; rw [if_neg (by omega)]
        have hsum : (⟨k.val - s, by omega⟩ : Fin M) + (b - a) + 1 = 0 := by
          ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M)]
          rw [Nat.mod_add_mod, show k.val - s + (b - a).val + 1 = M by omega, Nat.mod_self]
        have h2 : - (⟨k.val - s, by omega⟩ : Fin M) = b - a + 1 := by
          apply neg_eq_of_add_eq_zero_right; rw [← add_assoc]; exact hsum
        rw [sub_eq_add_neg, h2]; abel
      rw [← this, hky]; exact hy
    by_cases hks : k.val < s
    · dsimp only [π] at hky; rw [if_pos hks] at hky
      constructor
      · refine ⟨by omega, Or.inl ?_⟩
        dsimp only [π]; rw [if_pos (by omega), ← hky]
        have h1 : (⟨k.val - 1, by omega⟩ : Fin M) + 1 = k := by
          ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)]
          rw [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
        exact eq_sub_of_add_eq (by rw [add_assoc (a + 1), h1])
      · refine ⟨by omega, Or.inr ?_⟩
        dsimp only [π]; rw [if_pos (by omega), ← hky]
        have h1 : (⟨k.val + 1, by omega⟩ : Fin M) = k + 1 := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : k.val + 1 < M)]
        rw [h1]; abel
    · dsimp only [π] at hky; rw [if_neg hks] at hky
      constructor
      · refine ⟨by omega, Or.inr ?_⟩
        dsimp only [π]; rw [if_neg (by omega), ← hky]
        have h1 : (⟨k.val - 1 - s, by omega⟩ : Fin M) + 1 = ⟨k.val - s, by omega⟩ := by
          ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)]
          rw [show k.val - 1 - s + 1 = k.val - s by omega, Nat.mod_eq_of_lt (by omega : k.val - s < M)]
        rw [← h1]; abel
      · refine ⟨by omega, Or.inl ?_⟩
        dsimp only [π]; rw [if_neg (by omega), ← hky]
        have h1 : (⟨k.val - s, by omega⟩ : Fin M) + 1 = ⟨k.val + 1 - s, by omega⟩ := by
          ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)]
          rw [show k.val - s + 1 = k.val + 1 - s by omega, Nat.mod_eq_of_lt (by omega : k.val + 1 - s < M)]
        rw [← h1]; abel
  have hπ0 : π ⟨0, hMpos⟩ = a + 1 := by
    dsimp only [π]; rw [if_pos hs_pos]; exact add_zero (a + 1)
  have hπ1 : π ⟨M - 1, by omega⟩ = b + 1 := by
    dsimp only [π]; rw [if_neg (by omega)]
    have hsum : (⟨M - 1 - s, by omega⟩ : Fin M) + (b - a) + 1 = 0 := by
      ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M)]
      rw [Nat.mod_add_mod, show M - 1 - s + (b - a).val + 1 = M by omega, Nat.mod_self]
    have h2 : - (⟨M - 1 - s, by omega⟩ : Fin M) = b - a + 1 := by
      apply neg_eq_of_add_eq_zero_right; rw [← add_assoc]; exact hsum
    rw [sub_eq_add_neg, h2]; abel
  exact hPa π hπ_ham hπ_pres (by rw [hπ0]; exact ha1) (by rw [hπ1]; exact hb1)

end Woodall

/- ### Part 2: Walk-Sequence Conversions and Bipartite Path Hopping (Lemma 2.5) -/

/-- Build a simple `F.Walk` of length `L` from an injective sequence `g : Fin (L + 1) → V`. -/
private lemma walk_of_fin_seq {V : Type*} {F : SimpleGraph V} {L : ℕ}
    (g : Fin (L + 1) → V) (hginj : Function.Injective g)
    (hgadj : ∀ i : Fin L, F.Adj (g i.castSucc) (g i.succ)) :
    ∃ p : F.Walk (g ⟨0, Nat.zero_lt_succ L⟩) (g ⟨L, Nat.lt_succ_self L⟩),
      p.IsPath ∧ p.length = L ∧ p.support = List.ofFn g := by
  induction L with
  | zero =>
    refine ⟨Walk.nil, Walk.IsPath.nil, rfl, ?_⟩
    simp [List.ofFn_succ]
  | succ L ih =>
    let g' : Fin (L + 1) → V := fun i => g i.succ
    have hg'inj : Function.Injective g' := hginj.comp (Fin.succ_injective _)
    have hg'adj : ∀ i : Fin L, F.Adj (g' i.castSucc) (g' i.succ) := fun i => hgadj i.succ
    obtain ⟨p', hp'path, hp'len, hp'supp⟩ := ih g' hg'inj hg'adj
    have h0_not : g ⟨0, Nat.zero_lt_succ (L + 1)⟩ ∉ p'.support := by
      rw [hp'supp, List.mem_ofFn]
      rintro ⟨i, hi⟩
      have := congrArg Fin.val (hginj hi)
      simp at this
    refine ⟨Walk.cons (hgadj ⟨0, Nat.zero_lt_succ L⟩) p',
      Walk.IsPath.cons hp'path h0_not, ?_, ?_⟩
    · simp only [Walk.length_cons, hp'len]
    · simp only [Walk.support_cons, hp'supp, List.ofFn_succ, g']; rfl

/-- Extract an injective vertex sequence `g : Fin (p.length + 1) → V` from a simple path `p`. -/
private lemma fin_seq_of_walk {V : Type*} {F : SimpleGraph V} {u v : V}
    (p : F.Walk u v) (hp : p.IsPath) :
    let g : Fin (p.length + 1) → V := fun i => p.getVert i.val
    Function.Injective g ∧
    g ⟨0, Nat.zero_lt_succ _⟩ = u ∧
    g ⟨p.length, Nat.lt_succ_self _⟩ = v ∧
    ∀ i : Fin p.length, F.Adj (g i.castSucc) (g i.succ) := by
  intro g
  refine ⟨?_, p.getVert_zero, p.getVert_length, fun i => p.adj_getVert_succ i.isLt⟩
  intro a b hab
  have ha : a.val < p.support.length := by rw [Walk.length_support]; exact a.isLt
  have hb : b.val < p.support.length := by rw [Walk.length_support]; exact b.isLt
  have h1 : p.support[a.val]'ha = p.support[b.val]'hb := by
    rw [← Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp a.isLt),
        ← Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp b.isLt)]
    exact hab
  exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp h1)

/-- In a bipartite graph on `(X, W)` (`Disjoint X W`), the vertices along a walk starting in `X`
alternate between `X` (even indices) and `W` (odd indices). -/
private lemma bip_seq_parity {V : Type*} {F : SimpleGraph V} {X W : Finset V}
    (hdisj : Disjoint X W)
    (hbip : ∀ u v : V, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X))
    {L : ℕ} (g : Fin (L + 1) → V) (hg0 : g ⟨0, Nat.zero_lt_succ L⟩ ∈ X)
    (hgadj : ∀ i : Fin L, F.Adj (g i.castSucc) (g i.succ)) :
    ∀ i : Fin (L + 1), (i.val % 2 = 0 → g i ∈ X) ∧ (i.val % 2 = 1 → g i ∈ W) := by
  intro i
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact ⟨fun _ => hg0, fun h => by dsimp at h; omega⟩
  | succ k ih =>
    have ⟨he, ho⟩ := ih (by omega)
    have hadj := hgadj ⟨k, by omega⟩
    rcases hbip _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · intro h0; dsimp only at h0
        exact False.elim (Finset.disjoint_left.mp hdisj h1 (ho (by dsimp; omega)))
      · intro _; exact h2
    · constructor
      · intro _; exact h2
      · intro h1'; dsimp only at h1'
        exact False.elim (Finset.disjoint_left.mp hdisj (he (by dsimp; omega)) h1)

set_option maxHeartbeats 1200000 in

set_option maxHeartbeats 1200000 in
/-- Lemma 2.5 Part 1 (Disjoint External Neighbourhoods):
given a maximum-length simple `(x1, x2)`-path `p` of length `2 * r - 2` in bipartite `F` on `(X, W)`
and `z ∈ X` not on `p`, there exists `Yidx : Finset (Fin (r - 1))` covering all `F`-neighbours of `z`
on `p` such that `{z} ∪ {xv i | i ∈ Yidx}` have pairwise disjoint neighbourhoods in `W \ Win`. -/
private theorem bip_disjoint_ext {m : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    {X W : Finset (Fin m)} (hdisj : Disjoint X W)
    (hbip : ∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X))
    {x1 x2 : Fin m} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (_hx12 : x1 ≠ x2)
    {r : ℕ} (hr2 : 2 ≤ r) (p : F.Walk x1 x2) (hp_path : p.IsPath) (hp_len : p.length = 2 * r - 2)
    (hmax : ∀ p' : F.Walk x1 x2, p'.IsPath → p'.length ≤ 2 * r - 2)
    {z : Fin m} (hzX : z ∈ X)
    (hz_notin : z ∉ Finset.univ.image (fun i : Fin r => p.getVert (2 * i.val))) :
    ∃ Yidx : Finset (Fin (r - 1)),
      (∀ i : Fin (r - 1), F.Adj z (p.getVert (2 * i.val + 1)) → i ∈ Yidx) ∧
      ∀ u ∈ insert z (Yidx.image (fun i : Fin (r - 1) => p.getVert (2 * i.val))),
      ∀ v ∈ insert z (Yidx.image (fun i : Fin (r - 1) => p.getVert (2 * i.val))),
        u ≠ v →
        Disjoint ((W \ Finset.univ.image (fun i : Fin (r - 1) => p.getVert (2 * i.val + 1))).filter (F.Adj u))
                 ((W \ Finset.univ.image (fun i : Fin (r - 1) => p.getVert (2 * i.val + 1))).filter (F.Adj v)) := by
  classical
  set Lmax := 2 * r - 2
  have hLmax_eq : Lmax = 2 * r - 2 := rfl
  have ⟨hginj, hg0, hgl, hgadj⟩ := fin_seq_of_walk p hp_path
  let g : Fin (Lmax + 1) → Fin m := fun i => p.getVert i.val
  have hg_inj : Function.Injective g := fun a b hab => by
    have h := congrArg Fin.val (hginj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
    exact Fin.ext h
  have hg_0 : g ⟨0, by omega⟩ = x1 := hg0
  have hg_L : g ⟨Lmax, by omega⟩ = x2 := by
    have hlen : p.length = Lmax := hp_len
    show p.getVert Lmax = x2; rw [← hlen]; exact p.getVert_length
  have hg_adj : ∀ i : Fin Lmax, F.Adj (g i.castSucc) (g i.succ) := fun i =>
    hgadj ⟨i.val, by omega⟩
  have hpar := bip_seq_parity hdisj hbip g (hg_0.symm ▸ hx1) hg_adj
  have hLeven : Lmax % 2 = 0 := by
    by_contra hodd
    exact Finset.disjoint_left.mp hdisj (hg_L.symm ▸ hx2) ((hpar ⟨Lmax, by omega⟩).2 (by dsimp; omega))
  let xv : Fin r → Fin m := fun i => g ⟨2 * i.val, by omega⟩
  let wv : Fin (r - 1) → Fin m := fun i => g ⟨2 * i.val + 1, by omega⟩
  have hxv_X : ∀ i : Fin r, xv i ∈ X := fun i => (hpar ⟨2 * i.val, by omega⟩).1 (by dsimp; omega)
  have hwv_W : ∀ i : Fin (r - 1), wv i ∈ W := fun i => (hpar ⟨2 * i.val + 1, by omega⟩).2 (by dsimp; omega)
  have hxv_inj : Function.Injective xv := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val (hg_inj hab); dsimp at this; omega)
  have hwv_inj : Function.Injective wv := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val (hg_inj hab); dsimp at this; omega)
  have hxv_adj_r : ∀ i : Fin (r - 1), F.Adj (xv ⟨i.val, by omega⟩) (wv i) := fun i =>
    hg_adj ⟨2 * i.val, by omega⟩
  have hwv_adj_r : ∀ i : Fin (r - 1), F.Adj (wv i) (xv ⟨i.val + 1, by omega⟩) := fun i =>
    hg_adj ⟨2 * i.val + 1, by omega⟩
  let Xin : Finset (Fin m) := Finset.univ.image xv
  let Win : Finset (Fin m) := Finset.univ.image wv
  let Wout : Finset (Fin m) := W \ Win
  have hXin_card : Xin.card = r := by rw [Finset.card_image_of_injective _ hxv_inj, Finset.card_univ, Fintype.card_fin]
  have hWin_card : Win.card = r - 1 := by rw [Finset.card_image_of_injective _ hwv_inj, Finset.card_univ, Fintype.card_fin]
  have hWin_sub : Win ⊆ W := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hwv_W i
  have hXin_sub : Xin ⊆ X := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hxv_X i
  -- Define Bipartite Hopping sets `Xb j` and `Yb j`
  let stepXY : Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m) := fun ⟨Xprev, _⟩ =>
    let Ynext := Win.filter (fun w => ∃ x ∈ Xprev, F.Adj x w)
    let Xnext := Xprev ∪ (Finset.univ.filter (fun i : Fin r =>
      ∃ (h0 : 0 < i.val) (h1 : i.val < r - 1),
        wv ⟨i.val - 1, by omega⟩ ∈ Ynext ∧ wv ⟨i.val, h1⟩ ∈ Ynext)).image xv
    (Xnext, Ynext)
  let XYbip : ℕ → Finset (Fin m) × Finset (Fin m) := fun j => stepXY^[j] ({z}, ∅)
  let Xb : ℕ → Finset (Fin m) := fun j => (XYbip j).1
  let Yb : ℕ → Finset (Fin m) := fun j => (XYbip j).2
  have hYb_sub_Win : ∀ j : ℕ, Yb j ⊆ Win := by
    intro j; cases j with
    | zero => exact Finset.empty_subset _
    | succ j =>
      have hstep : XYbip (j + 1) = stepXY (XYbip j) := Function.iterate_succ_apply' stepXY j ({z}, ∅)
      dsimp only [Yb]; rw [hstep]; exact Finset.filter_subset _ _
  have hXb_succ : ∀ j : ℕ,
      Yb (j + 1) = Win.filter (fun w => ∃ x ∈ Xb j, F.Adj x w) ∧
      Xb (j + 1) = Xb j ∪ (Finset.univ.filter (fun i : Fin r =>
        ∃ (h0 : 0 < i.val) (h1 : i.val < r - 1),
          wv ⟨i.val - 1, by omega⟩ ∈ Yb (j + 1) ∧ wv ⟨i.val, h1⟩ ∈ Yb (j + 1))).image xv := by
    intro j
    have hstep : XYbip (j + 1) = stepXY (XYbip j) := Function.iterate_succ_apply' stepXY j ({z}, ∅)
    have hY : Yb (j + 1) = Win.filter (fun w => ∃ x ∈ Xb j, F.Adj x w) := congrArg Prod.snd hstep
    refine ⟨hY, ?_⟩
    dsimp only [Xb]; rw [hstep]; dsimp only [stepXY]; rw [← hY]
  have hXb_mono : ∀ j : ℕ, Xb j ⊆ Xb (j + 1) := by
    intro j; rw [(hXb_succ j).2]; exact Finset.subset_union_left
  have hYb_mono : ∀ j : ℕ, Yb j ⊆ Yb (j + 1) := by
    intro j; cases j with
    | zero => exact Finset.empty_subset _
    | succ j =>
      intro w hw
      rw [(hXb_succ (j + 1)).1]; rw [(hXb_succ j).1] at hw
      obtain ⟨hwW, x, hx, hadj⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwW, x, hXb_mono j hx, hadj⟩
  have hYb_mono_le : ∀ {a b : ℕ}, a ≤ b → Yb a ⊆ Yb b := by
    intro a b hab; induction hab with
    | refl => exact Finset.Subset.refl _
    | @step k _ ih => exact ih.trans (hYb_mono k)
  let Y := Yb r
  let Yidx : Finset (Fin (r - 1)) := Finset.univ.filter (fun i : Fin (r - 1) => wv i ∈ Y)
  let Yminus : Finset (Fin m) := Yidx.image (fun i => xv ⟨i.val, by omega⟩)
  have hYidx_card : Yidx.card = Y.card := by
    have heq : Y = Yidx.image wv := by
      ext w; simp only [Yidx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hYb_sub_Win r hw); exact ⟨i, hw, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    rw [heq, Finset.card_image_of_injective _ hwv_inj]
  have hYminus_card : Yminus.card = Y.card := by
    rw [← hYidx_card]
    exact Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
      have := congrArg Fin.val (hxv_inj hab); dsimp at this; exact this))
  have hz_not_Yminus : z ∉ Yminus := by
    intro hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz'
    exact hz_notin (hi ▸ Finset.mem_image_of_mem xv (Finset.mem_univ _))
  -- Key Claim (Lemma 2.5 Part 1): external neighbourhoods in `Wout` of `{z} ∪ Yminus` are pairwise disjoint!
  have hdisj_ext : ∀ u ∈ insert z Yminus, ∀ v ∈ insert z Yminus, u ≠ v →
      Disjoint (Wout.filter (F.Adj u)) (Wout.filter (F.Adj v)) := by
    intro u hu v hv huv
    refine Finset.disjoint_left.mpr (fun w0 hw0u hw0v => ?_)
    have hw0_Wout : w0 ∈ Wout := (Finset.mem_filter.mp hw0u).1
    have hw0_W : w0 ∈ W := (Finset.mem_sdiff.mp hw0_Wout).1
    have hw0_notWin : w0 ∉ Win := (Finset.mem_sdiff.mp hw0_Wout).2
    have huw0 : F.Adj u w0 := (Finset.mem_filter.mp hw0u).2
    have hvw0 : F.Adj v w0 := (Finset.mem_filter.mp hw0v).2
    -- Build auxiliary graph `G*` on `Option (Fin (2 * r))` (`none = z`, `2*i = xv i`, `2*i+1 = wv i`, `2*r-1 = w*`)
    set M := 2 * r
    have hM3 : 3 ≤ M := by omega
    have : NeZero M := ⟨by omega⟩
    let wstar : Fin M := ⟨M - 1, by omega⟩
    -- Map `Option (Fin M) \ {some wstar}` to `Fin m`
    let toV : Option (Fin M) → Option (Fin m) := fun o =>
      match o with
      | none => some z
      | some k => if hk : k.val < M - 1 then some (g ⟨k.val, by omega⟩) else none
    have htoV_inj : ∀ a b : Option (Fin M), a ≠ some wstar → b ≠ some wstar → toV a = toV b → a = b := by
      intro a b ha hb heq
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some kb =>
          have hkb : kb.val < M - 1 := by
            by_contra h; apply hb; congr 1; ext; dsimp [wstar]; omega
          simp only [toV, dif_pos hkb] at heq
          have hzg : z = g ⟨kb.val, by omega⟩ := Option.some.inj heq
          by_cases hpar_k : kb.val % 2 = 0
          · exact False.elim (hz_notin (by
              rw [hzg]; exact Finset.mem_image.mpr ⟨⟨kb.val / 2, by omega⟩, Finset.mem_univ _, by
                show p.getVert (2 * (kb.val / 2)) = p.getVert kb.val; congr 1; omega⟩))
          · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hzg ▸ (hpar ⟨kb.val, by omega⟩).2 (by dsimp; omega)))
      | some ka =>
        have hka : ka.val < M - 1 := by
          by_contra h; apply ha; congr 1; ext; dsimp [wstar]; omega
        cases b with
        | none =>
          simp only [toV, dif_pos hka] at heq
          have hzg : g ⟨ka.val, by omega⟩ = z := Option.some.inj heq
          by_cases hpar_k : ka.val % 2 = 0
          · exact False.elim (hz_notin (by
              rw [← hzg]; exact Finset.mem_image.mpr ⟨⟨ka.val / 2, by omega⟩, Finset.mem_univ _, by
                show p.getVert (2 * (ka.val / 2)) = p.getVert ka.val; congr 1; omega⟩))
          · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hzg ▸ (hpar ⟨ka.val, by omega⟩).2 (by dsimp; omega)))
        | some kb =>
          have hkb : kb.val < M - 1 := by
            by_contra h; apply hb; congr 1; ext; dsimp [wstar]; omega
          simp only [toV, dif_pos hka, dif_pos hkb] at heq
          have := congrArg Fin.val (hg_inj (Option.some.inj heq))
          congr 1; exact Fin.ext this
    -- Locate the unique indices `ou, ov : Option (Fin M)` corresponding to `u, v`
    have hlocate : ∀ x ∈ insert z Yminus, ∃ o : Option (Fin M), o ≠ some wstar ∧ toV o = some x ∧
        (o = none ∨ ∃ a : Fin (r - 1), o = some ⟨2 * a.val, by omega⟩ ∧ wv a ∈ Y) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxY
      · exact ⟨none, (Option.some_ne_none _).symm, rfl, Or.inl rfl⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxY
        refine ⟨some ⟨2 * a.val, by omega⟩, ?_, ?_, Or.inr ⟨a, rfl, (Finset.mem_filter.mp ha).2⟩⟩
        · intro h; have := congrArg Fin.val (Option.some.inj h); dsimp [wstar] at this; omega
        · dsimp only [toV]; rw [dif_pos (by omega)]
    obtain ⟨ou, hou_ne, hou_eq, hou_pos⟩ := hlocate u hu
    obtain ⟨ov, hov_ne, hov_eq, hov_pos⟩ := hlocate v hv
    have houv : ou ≠ ov := fun h => huv (Option.some.inj (hou_eq.symm.trans (h ▸ hov_eq)))
    -- Define `G*` on `Option (Fin M)`
    let Gstar : SimpleGraph (Option (Fin M)) :=
      { Adj := fun a b =>
          a ≠ b ∧
          ((a = some wstar ∧ (b = some ⟨0, by omega⟩ ∨ b = some ⟨M - 2, by omega⟩)) ∨
           (b = some wstar ∧ (a = some ⟨0, by omega⟩ ∨ a = some ⟨M - 2, by omega⟩)) ∨
           (∃ x y : Fin m, toV a = some x ∧ toV b = some y ∧ F.Adj x y) ∨
           (a = ou ∧ b = ov) ∨ (a = ov ∧ b = ou))
        symm := ⟨by
          intro a b ⟨hne, h⟩
          refine ⟨hne.symm, ?_⟩
          rcases h with h1 | h2 | ⟨x, y, hx, hy, hadj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr (Or.inl ⟨y, x, hy, hx, hadj.symm⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        loopless := ⟨fun a h => h.1 rfl⟩ }
    -- Verify `Gstar` contains the cycle on `Fin M`
    have hG_cyc : ∀ i : Fin M, Gstar.Adj (some i) (some (i + 1)) := by
      intro i
      have hne : (some i : Option (Fin M)) ≠ some (i + 1) := by
        intro h; have h1 := Option.some.inj h
        have : (1 : Fin M) = 0 := by
          have := add_left_cancel (a := i) (b := 0) (c := 1) (by rw [add_zero]; exact h1)
          exact this.symm
        have := congrArg Fin.val this; simp [Nat.mod_eq_of_lt (by omega : 1 < M)] at this
      refine ⟨hne, ?_⟩
      by_cases hi1 : i.val = M - 1
      · left
        have heq1 : i = wstar := Fin.ext hi1
        have heq2 : i + 1 = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_add, hi1, Nat.mod_eq_of_lt (by omega : 1 < M), show M - 1 + 1 = M by omega]
        exact ⟨congrArg some heq1, Or.inl (congrArg some heq2)⟩
      · by_cases hi2 : i.val = M - 2
        · right; left
          have heq1 : i = ⟨M - 2, by omega⟩ := Fin.ext hi2
          have heq2 : i + 1 = wstar := by
            ext; simp [Fin.val_add, hi2, wstar, Nat.mod_eq_of_lt (by omega : 1 < M),
              show M - 2 + 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
          exact ⟨congrArg some heq2, Or.inr (congrArg some heq1)⟩
        · right; right; left
          have hi_lt : i.val < M - 2 := by omega
          have hi1_val : (i + 1 : Fin M).val = i.val + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : i.val + 1 < M)]
          refine ⟨g ⟨i.val, by omega⟩, g ⟨i.val + 1, by omega⟩, ?_, ?_, hg_adj ⟨i.val, by omega⟩⟩
          · dsimp only [toV]; rw [dif_pos (by omega)]
          · dsimp only [toV]; rw [dif_pos (by omega)]; congr 2; exact Fin.ext hi1_val
    -- Verify `Gstar` has NO Hamiltonian cycle on `Fin (M + 1)` (else replacing `ou-ov` by `u-w0-v` lengthens `p`!)
    have hG_noham : ¬ ∃ f : Fin (M + 1) → Option (Fin M),
        Function.Bijective f ∧ ∀ k : Fin (M + 1), Gstar.Adj (f k) (f (k + 1)) := by
      rintro ⟨f, hfbij, hfadj⟩
      have : NeZero (M + 1) := ⟨by omega⟩
      -- Shift `f` so `f' 0 = some wstar`
      obtain ⟨k0, hk0⟩ := hfbij.2 (some wstar)
      let f' : Fin (M + 1) → Option (Fin M) := fun j => f (k0 + j)
      have hf'bij : Function.Bijective f' := hfbij.comp (Function.bijective_iff_has_inverse.mpr
        ⟨fun j => j - k0, fun j => add_sub_cancel_left k0 j, fun j => add_sub_cancel k0 j⟩)
      have hf'adj : ∀ j : Fin (M + 1), Gstar.Adj (f' j) (f' (j + 1)) := fun j => by
        show Gstar.Adj (f (k0 + j)) (f (k0 + (j + 1))); rw [← add_assoc]; exact hfadj (k0 + j)
      have hf'0 : f' ⟨0, by omega⟩ = some wstar := by show f (k0 + 0) = _; rw [add_zero]; exact hk0
      -- The two neighbours of `wstar` in `Gstar` are `{some 0, some (M - 2)}`!
      have hwstar_nbhd : ∀ o : Option (Fin M), Gstar.Adj (some wstar) o →
          o = some ⟨0, by omega⟩ ∨ o = some ⟨M - 2, by omega⟩ := by
        intro o ⟨hne, h⟩
        rcases h with ⟨_, h0⟩ | ⟨heq, _⟩ | ⟨_, _, h1, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h0
        · exact False.elim (hne heq.symm)
        · simp [toV, wstar] at h1
        · exact False.elim (hou_ne h1.symm)
        · exact False.elim (hov_ne h1.symm)
      have h1_nb : f' ⟨1, by omega⟩ = some ⟨0, by omega⟩ ∨ f' ⟨1, by omega⟩ = some ⟨M - 2, by omega⟩ := by
        have h := hf'adj ⟨0, by omega⟩
        rw [hf'0] at h
        have h01 : (⟨0, by omega⟩ : Fin (M + 1)) + 1 = ⟨1, by omega⟩ := by
          ext; simp [Nat.mod_eq_of_lt (by omega : 1 < M + 1)]
        rw [h01] at h; exact hwstar_nbhd _ h
      have hlast_nb : f' ⟨M, by omega⟩ = some ⟨0, by omega⟩ ∨ f' ⟨M, by omega⟩ = some ⟨M - 2, by omega⟩ := by
        have h := (hf'adj ⟨M, by omega⟩).symm
        have hM1 : (⟨M, by omega⟩ : Fin (M + 1)) + 1 = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M + 1)]
        rw [hM1, hf'0] at h; exact hwstar_nbhd _ h
      have h1_ne_last : f' ⟨1, by omega⟩ ≠ f' ⟨M, by omega⟩ := fun h => by
        have hval : (1 : ℕ) = M := congrArg Fin.val (hf'bij.1 h); omega
      -- Orient the Hamiltonian path `q : Fin M → Option (Fin M)` of `Gstar - wstar` from `some 0` to `some (M - 2)`!
      let q : Fin M → Option (Fin M) :=
        if f' ⟨1, by omega⟩ = some ⟨0, by omega⟩ then fun j => f' ⟨j.val + 1, by omega⟩
        else fun j => f' ⟨M - j.val, by omega⟩
      have hq_inj : Function.Injective q := by
        intro a b hab; dsimp only [q] at hab; split_ifs at hab
        · have := congrArg Fin.val (hf'bij.1 hab); dsimp at this; exact Fin.ext (by omega)
        · have := congrArg Fin.val (hf'bij.1 hab); dsimp at this; exact Fin.ext (by omega)
      have hq_ne_wstar : ∀ j : Fin M, q j ≠ some wstar := by
        intro j h; dsimp only [q] at h; split_ifs at h
        · rw [← hf'0] at h; have := congrArg Fin.val (hf'bij.1 h); dsimp at this; omega
        · rw [← hf'0] at h; have := congrArg Fin.val (hf'bij.1 h); dsimp at this; omega
      have hq0 : q ⟨0, by omega⟩ = some ⟨0, by omega⟩ := by
        dsimp only [q]; split_ifs with h
        · exact h
        · rcases h1_nb with h1 | h1
          · exact False.elim (h h1)
          · rcases hlast_nb with h2 | h2
            · exact h2
            · exact False.elim (h1_ne_last (h1.trans h2.symm))
      have hqL : q ⟨M - 1, by omega⟩ = some ⟨M - 2, by omega⟩ := by
        dsimp only [q]; split_ifs with h <;> dsimp only
        · have heq : (⟨M - 1 + 1, by omega⟩ : Fin (M + 1)) = ⟨M, by omega⟩ := by ext; show M - 1 + 1 = M; omega
          rw [heq]
          rcases hlast_nb with h2 | h2
          · exact False.elim (h1_ne_last (h.trans h2.symm))
          · exact h2
        · have heq : (⟨M - (M - 1), by omega⟩ : Fin (M + 1)) = ⟨1, by omega⟩ := by ext; show M - (M - 1) = 1; omega
          rw [heq]
          rcases h1_nb with h1 | h1
          · exact False.elim (h h1)
          · exact h1
      have hq_adj : ∀ j : Fin (M - 1), Gstar.Adj (q ⟨j.val, by omega⟩) (q ⟨j.val + 1, by omega⟩) := by
        intro j; dsimp only [q]; split_ifs
        · have h := hf'adj ⟨j.val + 1, by omega⟩
          have heq : (⟨j.val + 1, by omega⟩ : Fin (M + 1)) + 1 = ⟨j.val + 1 + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M + 1), Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < M + 1)]
          rwa [heq] at h
        · have h := (hf'adj ⟨M - (j.val + 1), by omega⟩).symm
          have heq : (⟨M - (j.val + 1), by omega⟩ : Fin (M + 1)) + 1 = ⟨M - j.val, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M + 1),
              show M - (j.val + 1) + 1 = M - j.val by omega, Nat.mod_eq_of_lt (by omega : M - j.val < M + 1)]
          rwa [heq] at h
      -- Map `q` back to `Fin m` via `toV`!
      have htoV_some : ∀ j : Fin M, ∃ x : Fin m, toV (q j) = some x := by
        intro j
        cases hq : q j with
        | none => exact ⟨z, rfl⟩
        | some k =>
          have hk : k.val < M - 1 := by
            by_contra hge; apply hq_ne_wstar j; rw [hq]; congr 1; ext; dsimp [wstar]; omega
          exact ⟨g ⟨k.val, by omega⟩, by dsimp [toV]; rw [dif_pos hk]⟩
      let qV : Fin M → Fin m := fun j => Classical.choose (htoV_some j)
      have hqV_eq : ∀ j : Fin M, toV (q j) = some (qV j) := fun j => Classical.choose_spec (htoV_some j)
      have hqV_inj : Function.Injective qV := fun a b hab =>
        hq_inj (htoV_inj (q a) (q b) (hq_ne_wstar a) (hq_ne_wstar b) (by rw [hqV_eq, hqV_eq, hab]))
      have hqV_ne_w0 : ∀ j : Fin M, qV j ≠ w0 := by
        intro j h
        have h1 := hqV_eq j; rw [h] at h1
        cases hqj : q j with
        | none =>
          rw [hqj] at h1; dsimp [toV] at h1
          exact Finset.disjoint_left.mp hdisj hzX ((Option.some.inj h1) ▸ hw0_W)
        | some k =>
          rw [hqj] at h1; dsimp [toV] at h1
          have hk : k.val < M - 1 := by
            by_contra hge; apply hq_ne_wstar j; rw [hqj]; congr 1; ext; dsimp [wstar]; omega
          rw [dif_pos hk] at h1
          have hg_eq := Option.some.inj h1
          by_cases hk2 : k.val % 2 = 0
          · exact Finset.disjoint_left.mp hdisj ((hpar ⟨k.val, by omega⟩).1 hk2) (hg_eq ▸ hw0_W)
          · apply hw0_notWin; rw [← hg_eq]
            exact Finset.mem_image.mpr ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, by
              dsimp [wv]; congr 1; ext; dsimp; omega⟩
      -- Check each edge `q j — q (j + 1)`: either `F.Adj (qV j) (qV (j + 1))` or `{q j, q (j + 1)} = {ou, ov}`!
      have hqV_step : ∀ j : Fin (M - 1),
          F.Adj (qV ⟨j.val, by omega⟩) (qV ⟨j.val + 1, by omega⟩) ∨
          (q ⟨j.val, by omega⟩ = ou ∧ q ⟨j.val + 1, by omega⟩ = ov) ∨
          (q ⟨j.val, by omega⟩ = ov ∧ q ⟨j.val + 1, by omega⟩ = ou) := by
        intro j
        have ⟨_, h⟩ := hq_adj j
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨x, y, hx, hy, hadj⟩ | h | h
        · exact False.elim (hq_ne_wstar _ h1)
        · exact False.elim (hq_ne_wstar _ h1)
        · left
          rw [hqV_eq] at hx hy
          rw [Option.some.inj hx, Option.some.inj hy]; exact hadj
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      -- Since `F` is bipartite on `(X, W)` and `qV 0 = x1 ∈ X`, `qV (M - 1) = x2 ∈ X`, and `M - 1 = 2*r - 1` is ODD,
      -- the path `qV` MUST use `{ou, ov}` at least once (and at most once since `q` is injective!)!
      have hqV0 : qV ⟨0, by omega⟩ = x1 := by
        have h1 := hqV_eq ⟨0, by omega⟩; rw [hq0] at h1; dsimp only [toV] at h1
        rw [dif_pos (by omega)] at h1
        exact (Option.some.inj h1).symm.trans hg_0
      have hqVL : qV ⟨M - 1, by omega⟩ = x2 := by
        have h1 := hqV_eq ⟨M - 1, by omega⟩; rw [hqL] at h1; dsimp only [toV] at h1
        rw [dif_pos (by omega)] at h1
        have heq : (⟨M - 2, by omega⟩ : Fin (Lmax + 1)) = ⟨Lmax, by omega⟩ := by ext; show M - 2 = Lmax; omega
        rw [heq] at h1; exact (Option.some.inj h1).symm.trans hg_L
      have hex_uv : ∃ j0 : Fin (M - 1),
          (q ⟨j0.val, by omega⟩ = ou ∧ q ⟨j0.val + 1, by omega⟩ = ov) ∨
          (q ⟨j0.val, by omega⟩ = ov ∧ q ⟨j0.val + 1, by omega⟩ = ou) := by
        by_contra hno; push Not at hno
        let qV' : Fin ((M - 1) + 1) → Fin m := fun i => qV ⟨i.val, by omega⟩
        have hallF : ∀ j : Fin (M - 1), F.Adj (qV' j.castSucc) (qV' j.succ) := by
          intro j
          rcases hqV_step j with hF | h1 | h2
          · exact hF
          · exact False.elim ((hno j).1 h1.1 h1.2)
          · exact False.elim ((hno j).2 h2.1 h2.2)
        have hpar_q := bip_seq_parity hdisj hbip qV' (by show qV ⟨0, by omega⟩ ∈ X; rw [hqV0]; exact hx1) hallF
        have hW : qV ⟨M - 1, by omega⟩ ∈ W := (hpar_q ⟨M - 1, by omega⟩).2 (by dsimp; omega)
        exact Finset.disjoint_left.mp hdisj (by rw [hqVL]; exact hx2) hW
      obtain ⟨j0, hj0⟩ := hex_uv
      -- Because `q` is injective, `j0` is the UNIQUE step using `{ou, ov}`; insert `w0` at `j0` to get a path of length `M = 2*r > Lmax`!
      have huniq : ∀ j : Fin (M - 1), j ≠ j0 → F.Adj (qV ⟨j.val, by omega⟩) (qV ⟨j.val + 1, by omega⟩) := by
        intro j hjj0
        rcases hqV_step j with hF | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hF
        · rcases hj0 with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · exact False.elim (hjj0 (Fin.ext (by have := congrArg Fin.val (hq_inj (h1.trans k1.symm)); dsimp at this; exact this)))
          · have e1 := congrArg Fin.val (hq_inj (h1.trans k2.symm))
            have e2 := congrArg Fin.val (hq_inj (h2.trans k1.symm))
            dsimp at e1 e2; omega
        · rcases hj0 with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · have e1 := congrArg Fin.val (hq_inj (h1.trans k2.symm))
            have e2 := congrArg Fin.val (hq_inj (h2.trans k1.symm))
            dsimp at e1 e2; omega
          · exact False.elim (hjj0 (Fin.ext (by have := congrArg Fin.val (hq_inj (h1.trans k1.symm)); dsimp at this; exact this)))
      let gnew : Fin (M + 1) → Fin m := fun i =>
        if hle : i.val ≤ j0.val then qV ⟨i.val, by omega⟩
        else if heq : i.val = j0.val + 1 then w0
        else qV ⟨i.val - 1, by omega⟩
      have hgnew_inj : Function.Injective gnew := by
        intro a b hab; ext; dsimp only [gnew] at hab
        split_ifs at hab
        · have := congrArg Fin.val (hqV_inj hab); dsimp at this; omega
        · exact False.elim (hqV_ne_w0 _ hab)
        · have := congrArg Fin.val (hqV_inj hab); dsimp at this; omega
        · exact False.elim (hqV_ne_w0 _ hab.symm)
        · omega
        · exact False.elim (hqV_ne_w0 _ hab.symm)
        · have := congrArg Fin.val (hqV_inj hab); dsimp at this; omega
        · exact False.elim (hqV_ne_w0 _ hab)
        · have := congrArg Fin.val (hqV_inj hab); dsimp at this; omega
      have hgnew_adj : ∀ i : Fin M, F.Adj (gnew i.castSucc) (gnew i.succ) := by
        intro i; simp only [gnew, Fin.val_castSucc, Fin.val_succ]
        by_cases h1 : i.val < j0.val
        · rw [dif_pos (by omega), dif_pos (by omega)]
          exact huniq ⟨i.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        · by_cases h2 : i.val = j0.val
          · rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have heq : (⟨i.val, by omega⟩ : Fin M) = ⟨j0.val, by omega⟩ := Fin.ext h2
            rw [heq]
            rcases hj0 with ⟨k1, _⟩ | ⟨k1, _⟩
            · have hqVu : qV ⟨j0.val, by omega⟩ = u := Option.some.inj ((hqV_eq _).symm.trans (k1 ▸ hou_eq))
              rw [hqVu]; exact huw0
            · have hqVv : qV ⟨j0.val, by omega⟩ = v := Option.some.inj ((hqV_eq _).symm.trans (k1 ▸ hov_eq))
              rw [hqVv]; exact hvw0
          · by_cases h3 : i.val = j0.val + 1
            · rw [dif_neg (by omega), dif_pos h3, dif_neg (by omega), dif_neg (by omega)]
              have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin M) = ⟨j0.val + 1, by omega⟩ := by ext; dsimp; omega
              rw [heq]
              rcases hj0 with ⟨_, k2⟩ | ⟨_, k2⟩
              · have hqVv : qV ⟨j0.val + 1, by omega⟩ = v := Option.some.inj ((hqV_eq _).symm.trans (k2 ▸ hov_eq))
                rw [hqVv]; exact hvw0.symm
              · have hqVu : qV ⟨j0.val + 1, by omega⟩ = u := Option.some.inj ((hqV_eq _).symm.trans (k2 ▸ hou_eq))
                rw [hqVu]; exact huw0.symm
            · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
              have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin M) = ⟨(i.val - 1) + 1, by omega⟩ := by ext; dsimp; omega
              rw [heq]
              exact huniq ⟨i.val - 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      obtain ⟨pnew, hpnew_path, hpnew_len, _⟩ := walk_of_fin_seq gnew hgnew_inj hgnew_adj
      have h0new : gnew ⟨0, Nat.zero_lt_succ M⟩ = x1 := by dsimp only [gnew]; rw [dif_pos (by omega)]; exact hqV0
      have hLnew : gnew ⟨M, Nat.lt_succ_self M⟩ = x2 := by
        dsimp only [gnew]; rw [dif_neg (by omega), dif_neg (by omega)]; exact hqVL
      have hle := hmax (pnew.copy h0new hLnew) (by rw [Walk.isPath_def, Walk.support_copy]; exact hpnew_path.support_nodup)
      simp only [Walk.length_copy] at hle
      omega
    -- Apply Woodall's Hopping Lemma to `Gstar`!
    have hW := woodall_hopping Gstar hM3 hG_cyc hG_noham
    -- By induction on `j`: `w_i ∈ Yb j → 2*i + 1 ∈ wX Gstar j` and `x_i ∈ Xb j \ {z} → 2*i ∈ wY Gstar j`!
    have hinc : ∀ j : ℕ,
        (∀ i : Fin (r - 1), wv i ∈ Yb j → (⟨2 * i.val + 1, by omega⟩ : Fin M) ∈ wX Gstar j) ∧
        (∀ i : Fin r, xv i ∈ Xb j → (⟨2 * i.val, by omega⟩ : Fin M) ∈ wY Gstar j) := by
      intro j
      induction j with
      | zero =>
        refine ⟨fun i hi => False.elim (Finset.notMem_empty _ hi), fun i hi => ?_⟩
        have hzeq : xv i = z := Finset.mem_singleton.mp hi
        exact False.elim (hz_notin (hzeq ▸ Finset.mem_image_of_mem xv (Finset.mem_univ i)))
      | succ j ih =>
        have hYstep : ∀ i : Fin (r - 1), wv i ∈ Yb (j + 1) →
            (⟨2 * i.val + 1, by omega⟩ : Fin M) ∈ wX Gstar (j + 1) := by
          intro i hi
          rw [(hXb_succ j).1] at hi
          obtain ⟨_, x, hx, hadj⟩ := Finset.mem_filter.mp hi
          rw [mem_wX_succ]
          by_cases hxz : x = z
          · left
            subst x
            refine ⟨(Option.some_ne_none _).symm, Or.inr (Or.inr (Or.inl ⟨z, wv i, rfl, ?_, hadj⟩))⟩
            dsimp only [toV]; rw [dif_pos (by omega)]
          · right
            -- `x ∈ Xb j \ {z}` must be `xv i'` for some `i'`!
            have hxXin : x ∈ Xin := by
              have hsub : ∀ k : ℕ, Xb k ⊆ insert z Xin := by
                intro k; induction k with
                | zero => exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
                | succ k ihk =>
                  rw [(hXb_succ k).2]
                  exact Finset.union_subset ihk (fun y hy => by
                    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
                    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem xv (Finset.mem_univ t)))
              rcases Finset.mem_insert.mp (hsub j hx) with h1 | h2
              · exact False.elim (hxz h1)
              · exact h2
            obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hxXin
            refine ⟨⟨2 * i'.val, by omega⟩, ih.2 i' hx, ?_⟩
            refine ⟨fun h => by have := congrArg Fin.val (Option.some.inj h); dsimp at this; omega,
              Or.inr (Or.inr (Or.inl ⟨xv i', wv i, ?_, ?_, hadj⟩))⟩
            · dsimp only [toV]; rw [dif_pos (by omega)]
            · dsimp only [toV]; rw [dif_pos (by omega)]
        have hXstep : ∀ i : Fin r, xv i ∈ Xb (j + 1) →
            (⟨2 * i.val, by omega⟩ : Fin M) ∈ wY Gstar (j + 1) := by
          intro i hi
          rw [(hXb_succ j).2] at hi
          rcases Finset.mem_union.mp hi with hold | hnew
          · exact (wX_mono Gstar j).2 (ih.2 i hold)
          · obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp hnew
            have hEq : i' = i := hxv_inj heq
            subst hEq
            obtain ⟨_, h0, h1, hw1, hw2⟩ := Finset.mem_filter.mp hi'
            rw [mem_wY_succ]
            have hpred : (⟨2 * i'.val, by omega⟩ : Fin M) - 1 = ⟨2 * (i'.val - 1) + 1, by omega⟩ := by
              symm; apply eq_sub_of_add_eq
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M),
                show 2 * (i'.val - 1) + 1 + 1 = 2 * i'.val by omega, Nat.mod_eq_of_lt (by omega : 2 * i'.val < M)]
            have hsucc : (⟨2 * i'.val, by omega⟩ : Fin M) + 1 = ⟨2 * i'.val + 1, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 * i'.val + 1 < M)]
            rw [hpred, hsucc]
            exact ⟨hYstep ⟨i'.val - 1, by omega⟩ hw1, hYstep ⟨i'.val, h1⟩ hw2⟩
        exact ⟨hYstep, hXstep⟩
    have ⟨_, hPb, _, _, hPred⟩ := hW r (by omega)
    have hX1_sub_Xr : wX Gstar 1 ⊆ wX Gstar r := (wX_mono_le Gstar (by omega)).1
    -- Split on whether one of `ou, ov` is `none` (`z`) or both are in `Yminus`!
    rcases hou_pos with rfl | ⟨a, rfl, haY⟩
    · rcases hov_pos with rfl | ⟨b, rfl, hbY⟩
      · exact houv rfl
      · have hb_in_X1 : (⟨2 * b.val, by omega⟩ : Fin M) ∈ wX Gstar 1 := by
          rw [mem_wX_succ]
          exact Or.inl ⟨(Option.some_ne_none _).symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        have hb1_in_Xr : (⟨2 * b.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
          have heq : (⟨2 * b.val, by omega⟩ : Fin M) + 1 = ⟨2 * b.val + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 * b.val + 1 < M)]
          rw [heq]; exact (hinc r).1 b hbY
        exact hPb ⟨2 * b.val, by omega⟩ (hX1_sub_Xr hb_in_X1) hb1_in_Xr
    · rcases hov_pos with rfl | ⟨b, rfl, hbY⟩
      · have ha_in_X1 : (⟨2 * a.val, by omega⟩ : Fin M) ∈ wX Gstar 1 := by
          rw [mem_wX_succ]
          exact Or.inl ⟨(Option.some_ne_none _).symm, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
        have ha1_in_Xr : (⟨2 * a.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
          have heq : (⟨2 * a.val, by omega⟩ : Fin M) + 1 = ⟨2 * a.val + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 * a.val + 1 < M)]
          rw [heq]; exact (hinc r).1 a haY
        exact hPb ⟨2 * a.val, by omega⟩ (hX1_sub_Xr ha_in_X1) ha1_in_Xr
      · have hab : (⟨2 * a.val, by omega⟩ : Fin M) ≠ ⟨2 * b.val, by omega⟩ :=
          fun h => houv (congrArg some h)
        have ha1_in_Xr : (⟨2 * a.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
          have heq : (⟨2 * a.val, by omega⟩ : Fin M) + 1 = ⟨2 * a.val + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 * a.val + 1 < M)]
          rw [heq]; exact (hinc r).1 a haY
        have hb1_in_Xr : (⟨2 * b.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
          have heq : (⟨2 * b.val, by omega⟩ : Fin M) + 1 = ⟨2 * b.val + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 * b.val + 1 < M)]
          rw [heq]; exact (hinc r).1 b hbY
        have hadj_ab : Gstar.Adj (some ⟨2 * a.val, by omega⟩) (some ⟨2 * b.val, by omega⟩) :=
          ⟨houv, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        exact hPred ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩ hab ha1_in_Xr hb1_in_Xr hadj_ab
  refine ⟨Yidx, fun i hadj => ?_, hdisj_ext⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  exact hYb_mono_le (by omega : 1 ≤ r) (by
    rw [(hXb_succ 0).1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem wv (Finset.mem_univ i), z, Finset.mem_singleton_self z, hadj⟩)

set_option maxHeartbeats 1200000 in
/-- Lemma 2.5 Part 2 (`hop_spanning_ok`): Bipartite Path Hopping / Spanning `X`-Path Criterion. -/
private theorem hop_spanning_ok :
    ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)),
      Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ,
        (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1) := by
  classical
  intro m F hdec X W hdisj hbip d hdeg hcond x1 hx1 x2 hx2 hx12
  -- Common-neighbour helper: any two vertices in `X` share at least `2*d - W.card` neighbours in `W`
  have hcommon : ∀ u ∈ X, ∀ v ∈ X,
      2 * d - W.card ≤ ((W.filter (F.Adj u)) ∩ (W.filter (F.Adj v))).card := by
    intro u hu v hv
    have h1 := hdeg u hu
    have h2 := hdeg v hv
    have hu_card := Finset.card_union_add_card_inter (W.filter (F.Adj u)) (W.filter (F.Adj v))
    have hsub : (W.filter (F.Adj u)) ∪ (W.filter (F.Adj v)) ⊆ W :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    omega
  -- Existence of at least one `(x1, x2)`-path of length 2
  have hex_len2 : ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 := by
    have hpos : 0 < ((W.filter (F.Adj x1)) ∩ (W.filter (F.Adj x2))).card := by
      have := hcommon x1 hx1 x2 hx2
      rcases hcond with ⟨_, h2d⟩ | ⟨_, h2d, _⟩ <;> omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwW : w ∈ W := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).1
    have h1w : F.Adj x1 w := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
    have h2w : F.Adj x2 w := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
    refine ⟨Walk.cons h1w (Walk.cons h2w.symm Walk.nil), ?_, rfl⟩
    rw [Walk.isPath_def]; change [x1, w, x2].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun h => Finset.disjoint_left.mp hdisj hx1 (h ▸ hwW), hx12⟩,
      fun h => Finset.disjoint_left.mp hdisj hx2 (h.symm ▸ hwW)⟩
  -- Handle `X.card = 2` directly!
  rcases hcond with ⟨hX2, _⟩ | ⟨hX3, h2d, hhop⟩
  · rw [hX2]; exact hex_len2
  -- Now `3 ≤ X.card`! Take a MAXIMUM-LENGTH simple `(x1, x2)`-path in `F`!
  have hlen_le : ∀ p : F.Walk x1 x2, p.IsPath → p.length ≤ 2 * (X.card - 1) := by
    intro p hp
    have ⟨hginj, hg0, hgl, hgadj⟩ := fin_seq_of_walk p hp
    have hpar := bip_seq_parity hdisj hbip (fun i : Fin (p.length + 1) => p.getVert i.val)
      (by show p.getVert 0 ∈ X; rw [p.getVert_zero]; exact hx1) hgadj
    have hpeven : p.length % 2 = 0 := by
      by_contra hodd
      have hw : p.getVert p.length ∈ W := (hpar ⟨p.length, Nat.lt_succ_self _⟩).2 (by dsimp; omega)
      exact Finset.disjoint_left.mp hdisj (by rw [p.getVert_length]; exact hx2) hw
    set r := p.length / 2 + 1
    let Xhit : Finset (Fin m) := (Finset.range r).attach.image
      (fun i => p.getVert (2 * i.1))
    have hXhit_sub : Xhit ⊆ X := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have hi : i.1 < r := Finset.mem_range.mp i.2
      exact (hpar ⟨2 * i.1, by omega⟩).1 (by dsimp; omega)
    have hXhit_card : Xhit.card = r := by
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        have ha : a.1 < r := Finset.mem_range.mp a.2
        have hb : b.1 < r := Finset.mem_range.mp b.2
        have hval := congrArg Fin.val (hginj (a₁ := ⟨2 * a.1, by omega⟩) (a₂ := ⟨2 * b.1, by omega⟩) hab)
        dsimp at hval; exact Subtype.ext (by omega))]
      simp
    have hle := Finset.card_le_card hXhit_sub
    omega
  let PathLens := (Finset.Icc 2 (2 * (X.card - 1))).filter
    (fun L => ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = L)
  have hPL_ne : PathLens.Nonempty :=
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩, hex_len2⟩⟩
  set Lmax := PathLens.max' hPL_ne
  have hLmax_mem := Finset.max'_mem PathLens hPL_ne
  obtain ⟨p, hp_path, hp_len⟩ := (Finset.mem_filter.mp hLmax_mem).2
  have hmax : ∀ p' : F.Walk x1 x2, p'.IsPath → p'.length ≤ Lmax := by
    intro p' hp'
    by_cases h2 : 2 ≤ p'.length
    · exact Finset.le_max' PathLens p'.length
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, hlen_le p' hp'⟩, ⟨p', hp', rfl⟩⟩)
    · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hLmax_mem).1).1; omega
  -- If `Lmax = 2 * (X.card - 1)`, we are DONE!
  by_cases hdone : Lmax = 2 * (X.card - 1)
  · exact ⟨p, hp_path, hp_len.trans hdone⟩
  -- Otherwise `Lmax < 2 * (X.card - 1)`, derive a contradiction!
  exfalso
  have ⟨hginj, hg0, hgl, hgadj⟩ := fin_seq_of_walk p hp_path
  let g : Fin (Lmax + 1) → Fin m := fun i => p.getVert i.val
  have hg_inj : Function.Injective g := fun a b hab => by
    have h := congrArg Fin.val (hginj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
    exact Fin.ext h
  have hg_0 : g ⟨0, by omega⟩ = x1 := hg0
  have hg_L : g ⟨Lmax, by omega⟩ = x2 := by
    have hlen : p.length = Lmax := hp_len
    show p.getVert Lmax = x2; rw [← hlen]; exact p.getVert_length
  have hg_adj : ∀ i : Fin Lmax, F.Adj (g i.castSucc) (g i.succ) := fun i =>
    hgadj ⟨i.val, by omega⟩
  have hpar := bip_seq_parity hdisj hbip g (hg_0.symm ▸ hx1) hg_adj
  have hLeven : Lmax % 2 = 0 := by
    by_contra hodd
    exact Finset.disjoint_left.mp hdisj (hg_L.symm ▸ hx2) ((hpar ⟨Lmax, by omega⟩).2 (by dsimp; omega))
  set r := Lmax / 2 + 1
  have hr2 : 2 ≤ r := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hLmax_mem).1).1; omega
  have hr_lt : r < X.card := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hLmax_mem).1).2; omega
  have hLmax_eq : Lmax = 2 * r - 2 := by omega
  let xv : Fin r → Fin m := fun i => g ⟨2 * i.val, by omega⟩
  let wv : Fin (r - 1) → Fin m := fun i => g ⟨2 * i.val + 1, by omega⟩
  have hxv_X : ∀ i : Fin r, xv i ∈ X := fun i => (hpar ⟨2 * i.val, by omega⟩).1 (by dsimp; omega)
  have hwv_W : ∀ i : Fin (r - 1), wv i ∈ W := fun i => (hpar ⟨2 * i.val + 1, by omega⟩).2 (by dsimp; omega)
  have hxv_inj : Function.Injective xv := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val (hg_inj hab); dsimp at this; omega)
  have hwv_inj : Function.Injective wv := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val (hg_inj hab); dsimp at this; omega)
  have hxv_adj_r : ∀ i : Fin (r - 1), F.Adj (xv ⟨i.val, by omega⟩) (wv i) := fun i =>
    hg_adj ⟨2 * i.val, by omega⟩
  have hwv_adj_r : ∀ i : Fin (r - 1), F.Adj (wv i) (xv ⟨i.val + 1, by omega⟩) := fun i =>
    hg_adj ⟨2 * i.val + 1, by omega⟩
  let Xin : Finset (Fin m) := Finset.univ.image xv
  let Win : Finset (Fin m) := Finset.univ.image wv
  let Wout : Finset (Fin m) := W \ Win
  have hXin_card : Xin.card = r := by rw [Finset.card_image_of_injective _ hxv_inj, Finset.card_univ, Fintype.card_fin]
  have hWin_card : Win.card = r - 1 := by rw [Finset.card_image_of_injective _ hwv_inj, Finset.card_univ, Fintype.card_fin]
  have hWin_sub : Win ⊆ W := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hwv_W i
  have hXin_sub : Xin ⊆ X := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hxv_X i
  -- Pick `z ∈ X \ Xin`
  have hXz_ne : (X \ Xin).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hXin_sub, hXin_card]; omega
  obtain ⟨z, hz_sdiff⟩ := hXz_ne
  have hzX : z ∈ X := (Finset.mem_sdiff.mp hz_sdiff).1
  have hz_notin : z ∉ Xin := (Finset.mem_sdiff.mp hz_sdiff).2
  -- Define Bipartite Hopping sets `Xb j` and `Yb j`
  obtain ⟨Yidx, hYidx_cov, hdisj_ext⟩ :=
    bip_disjoint_ext F hdisj hbip hx1 hx2 hx12 hr2 p hp_path (hp_len.trans hLmax_eq)
      (fun p' hp' => (hmax p' hp').trans (le_of_eq hLmax_eq)) hzX hz_notin
  let Y : Finset (Fin m) := Yidx.image wv
  let Yminus : Finset (Fin m) := Yidx.image (fun i => xv ⟨i.val, by omega⟩)
  have hY_sub_Win : Y ⊆ Win := fun w hw => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact Finset.mem_image_of_mem wv (Finset.mem_univ i)
  have hY_card : Y.card = Yidx.card := Finset.card_image_of_injective _ hwv_inj
  have hYminus_card : Yminus.card = Y.card := by
    rw [hY_card]
    exact Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
      have := congrArg Fin.val (hxv_inj hab); dsimp at this; exact this))
  have hz_not_Yminus : z ∉ Yminus := by
    intro hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz'
    exact hz_notin (hi ▸ Finset.mem_image_of_mem xv (Finset.mem_univ _))
  set s := Y.card
  by_cases hs0 : s = 0
  · have hY_empty : Y = ∅ := Finset.card_eq_zero.mp hs0
    have hz_Wout : W.filter (F.Adj z) ⊆ Wout := by
      intro w hw
      have ⟨hwW, hzw⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_sdiff.mpr ⟨hwW, fun hwWin => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwWin
      have hmem : wv i ∈ Y := Finset.mem_image_of_mem wv (hYidx_cov i hzw)
      rw [hY_empty] at hmem; exact Finset.notMem_empty _ hmem
    have h0_ge2 : 2 ≤ ((W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨0, by omega⟩)))).card := by
      have := hcommon z hzX (xv ⟨0, by omega⟩) (hxv_X ⟨0, by omega⟩); omega
    have h1_ge2 : 2 ≤ ((W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨1, by omega⟩)))).card := by
      have := hcommon z hzX (xv ⟨1, by omega⟩) (hxv_X ⟨1, by omega⟩); omega
    obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h0_ge2)
    have h1_er : 0 < (((W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨1, by omega⟩)))).erase u1).card := by
      have := Finset.card_erase_le (a := u1) (s := (W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨1, by omega⟩))))
      have h2 := Finset.pred_card_le_card_erase (a := u1) (s := (W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨1, by omega⟩))))
      omega
    obtain ⟨u2, hu2_er⟩ := Finset.card_pos.mp h1_er
    have hu21 : u2 ≠ u1 := (Finset.mem_erase.mp hu2_er).1
    have hu2 := Finset.mem_of_mem_erase hu2_er
    have hu1_z : F.Adj z u1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1).1).2
    have hu1_x0 : F.Adj (xv ⟨0, by omega⟩) u1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1).2).2
    have hu2_z : F.Adj z u2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu2).1).2
    have hu2_x1 : F.Adj (xv ⟨1, by omega⟩) u2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu2).2).2
    have hu1_Wout : u1 ∈ Wout := hz_Wout (Finset.mem_inter.mp hu1).1
    have hu2_Wout : u2 ∈ Wout := hz_Wout (Finset.mem_inter.mp hu2).1
    -- Replace `g 0 — g 1 — g 2` by `g 0 — u1 — z — u2 — g 2`, giving a path of length `Lmax + 2`!
    let gnew : Fin (Lmax + 3) → Fin m := fun i =>
      if i.val = 0 then g ⟨0, by omega⟩
      else if i.val = 1 then u1
      else if i.val = 2 then z
      else if i.val = 3 then u2
      else g ⟨i.val - 2, by omega⟩
    have hu_not_g : ∀ u ∈ Wout, ∀ k : Fin (Lmax + 1), g k ≠ u := by
      intro u hu k heq
      have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
      have huN : u ∉ Win := (Finset.mem_sdiff.mp hu).2
      by_cases hk2 : k.val % 2 = 0
      · exact Finset.disjoint_left.mp hdisj ((hpar k).1 hk2) (heq ▸ huW)
      · apply huN; rw [← heq]
        exact Finset.mem_image.mpr ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, by
          dsimp [wv]; congr 1; ext; dsimp; omega⟩
    have hz_not_g : ∀ k : Fin (Lmax + 1), g k ≠ z := by
      intro k heq
      by_cases hk2 : k.val % 2 = 0
      · apply hz_notin; rw [← heq]
        exact Finset.mem_image.mpr ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, by
          dsimp [xv]; congr 1; ext; dsimp; omega⟩
      · exact Finset.disjoint_left.mp hdisj hzX (heq ▸ (hpar k).2 (by omega))
    have hgnew_inj : Function.Injective gnew := by
      intro a b hab; ext; dsimp only [gnew] at hab
      split_ifs at hab
      · omega
      · exact False.elim (hu_not_g u1 hu1_Wout _ hab)
      · exact False.elim (hz_not_g _ hab)
      · exact False.elim (hu_not_g u2 hu2_Wout _ hab)
      · have := congrArg Fin.val (hg_inj hab); dsimp at this; omega
      · exact False.elim (hu_not_g u1 hu1_Wout _ hab.symm)
      · omega
      · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hab ▸ (Finset.mem_sdiff.mp hu1_Wout).1))
      · exact False.elim (hu21 hab.symm)
      · exact False.elim (hu_not_g u1 hu1_Wout _ hab.symm)
      · exact False.elim (hz_not_g _ hab.symm)
      · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hab.symm ▸ (Finset.mem_sdiff.mp hu1_Wout).1))
      · omega
      · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hab.symm ▸ (Finset.mem_sdiff.mp hu2_Wout).1))
      · exact False.elim (hz_not_g _ hab.symm)
      · exact False.elim (hu_not_g u2 hu2_Wout _ hab.symm)
      · exact False.elim (hu21 hab)
      · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hab ▸ (Finset.mem_sdiff.mp hu2_Wout).1))
      · omega
      · exact False.elim (hu_not_g u2 hu2_Wout _ hab.symm)
      · have := congrArg Fin.val (hg_inj hab); dsimp at this; omega
      · exact False.elim (hu_not_g u1 hu1_Wout _ hab)
      · exact False.elim (hz_not_g _ hab)
      · exact False.elim (hu_not_g u2 hu2_Wout _ hab)
      · have := congrArg Fin.val (hg_inj hab); dsimp at this; omega
    have hgnew_adj : ∀ i : Fin (Lmax + 2), F.Adj (gnew i.castSucc) (gnew i.succ) := by
      intro i; simp only [gnew, Fin.val_castSucc, Fin.val_succ]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, if_neg (by omega), if_pos (by omega)]; exact hu1_x0
      · by_cases h1 : i.val = 1
        · rw [if_neg h0, if_pos h1, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; exact hu1_z.symm
        · by_cases h2 : i.val = 2
          · rw [if_neg h0, if_neg h1, if_pos h2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            exact hu2_z
          · by_cases h3 : i.val = 3
            · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3,
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have heq : (⟨i.val + 1 - 2, by omega⟩ : Fin (Lmax + 1)) = ⟨2, by omega⟩ := by ext; dsimp; omega
              rw [heq]; exact hu2_x1.symm
            · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3,
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have heq : (⟨i.val + 1 - 2, by omega⟩ : Fin (Lmax + 1)) = ⟨(i.val - 2) + 1, by omega⟩ := by ext; dsimp; omega
              rw [heq]; exact hg_adj ⟨i.val - 2, by omega⟩
    obtain ⟨pnew, hpnew_path, hpnew_len, _⟩ := walk_of_fin_seq gnew hgnew_inj hgnew_adj
    have h0new : gnew ⟨0, by omega⟩ = x1 := by dsimp only [gnew]; rw [if_pos rfl]; exact hg_0
    have hLnew : gnew ⟨Lmax + 2, by omega⟩ = x2 := by
      dsimp only [gnew]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have heq : (⟨Lmax + 2 - 2, by omega⟩ : Fin (Lmax + 1)) = ⟨Lmax, by omega⟩ := by ext; dsimp; omega
      rw [heq]; exact hg_L
    have hle := hmax (pnew.copy h0new hLnew) (by rw [Walk.isPath_def, Walk.support_copy]; exact hpnew_path.support_nodup)
    simp only [Walk.length_copy] at hle
    omega
  · -- `1 ≤ s ≤ r - 1`: sum pairwise disjoint external neighbourhoods in `Wout`!
    have hs1 : 1 ≤ s := by omega
    have hs_le : s ≤ r - 1 := by
      calc s = Y.card := rfl
        _ ≤ Win.card := Finset.card_le_card hY_sub_Win
        _ = r - 1 := hWin_card
    have hW_ge_d : d ≤ W.card := by
      calc d ≤ (W.filter (F.Adj x1)).card := hdeg x1 hx1
        _ ≤ W.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hWout_card : Wout.card = W.card - (r - 1) := by
      rw [Finset.card_sdiff_of_subset hWin_sub, hWin_card]
    have hdisj_sum : (∑ u ∈ insert z Yminus, (Wout.filter (F.Adj u)).card) ≤ Wout.card := by
      rw [← Finset.card_biUnion (fun u hu v hv huv => hdisj_ext u hu v hv huv)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
    rw [Finset.sum_insert hz_not_Yminus] at hdisj_sum
    have hz_Wout_ge : d - s ≤ (Wout.filter (F.Adj z)).card := by
      have hsub : W.filter (F.Adj z) ⊆ (Wout.filter (F.Adj z)) ∪ Y := by
        intro w hw
        have ⟨hwW, hzw⟩ := Finset.mem_filter.mp hw
        by_cases hwWin : w ∈ Win
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwWin
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem wv (hYidx_cov i hzw))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwW, hwWin⟩, hzw⟩)
      have h1 := hdeg z hzX
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hY_Wout_ge : s * (d - (r - 1)) ≤ ∑ u ∈ Yminus, (Wout.filter (F.Adj u)).card := by
      calc s * (d - (r - 1)) = ∑ _u ∈ Yminus, (d - (r - 1)) := by simp [hYminus_card, s]
        _ ≤ ∑ u ∈ Yminus, (Wout.filter (F.Adj u)).card := by
          apply Finset.sum_le_sum
          intro u hu
          have huX : u ∈ X := by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hxv_X ⟨i.val, by omega⟩
          have hsub : W.filter (F.Adj u) ⊆ (Wout.filter (F.Adj u)) ∪ Win := by
            intro w hw
            have ⟨hwW, huw⟩ := Finset.mem_filter.mp hw
            by_cases hwWin : w ∈ Win
            · exact Finset.mem_union_right _ hwWin
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwW, hwWin⟩, huw⟩)
          have h1 := hdeg u huX
          have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
    -- Pure integer arithmetic contradiction from `(d - s) + s*(d - t) ≤ W.card - t`!
    set t := r - 1
    set nu := X.card
    have ht_le : t ≤ nu - 2 := by omega
    have hd_ge : nu - 1 ≤ d := by
      by_contra hlt; push Not at hlt
      have h1 : (nu - 1) * (d + 2) ≤ (nu - 1) * nu := Nat.mul_le_mul_left _ (by omega)
      have h2 : W.card + 2 < nu := by omega
      have h3 : d + 3 ≤ nu := by omega
      have h4 : (nu - 1) * (d + 2) + (nu - 1) ≤ (nu - 1) * nu := by
        calc (nu - 1) * (d + 2) + (nu - 1) = (nu - 1) * (d + 3) := by ring
          _ ≤ (nu - 1) * nu := Nat.mul_le_mul_left _ h3
      omega
    have htotal : (d - s) + s * (d - t) ≤ W.card - t := by omega
    have hs_le_d : s ≤ d := by omega
    have ht_le_d : t ≤ d := by omega
    have ht_le_W : t ≤ W.card := by omega
    have hstep1 : (s + 1) * d + t ≤ s + s * t + W.card := by
      have hmul : s * (d - t) + s * t = s * d := by rw [← Nat.mul_add, Nat.sub_add_cancel ht_le_d]
      have hsd : (s + 1) * d = s * d + d := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmono_t : (s - 1) * t ≤ (s - 1) * (nu - 2) := Nat.mul_le_mul_left _ ht_le
    have hlin : (s + 1) * d + (nu - 2) ≤ s + s * (nu - 2) + W.card := by
      have heq1 : (s - 1) * t + t = s * t := by
        have : s - 1 + 1 = s := by omega
        calc (s - 1) * t + t = (s - 1 + 1) * t := by rw [Nat.add_mul, Nat.one_mul]
          _ = s * t := by rw [this]
      have heq2 : (s - 1) * (nu - 2) + (nu - 2) = s * (nu - 2) := by
        have : s - 1 + 1 = s := by omega
        calc (s - 1) * (nu - 2) + (nu - 2) = (s - 1 + 1) * (nu - 2) := by rw [Nat.add_mul, Nat.one_mul]
          _ = s * (nu - 2) := by rw [this]
      omega
    -- Rewrite in `ℤ` so `nlinarith` closes the affine combination of `s = 1` and `s = nu - 2` in 1 line!
    have hlinZ : ((s : ℤ) + 1) * (d : ℤ) + ((nu : ℤ) - 2) ≤ (s : ℤ) + (s : ℤ) * ((nu : ℤ) - 2) + (W.card : ℤ) := by
      have := Int.ofNat_le.mpr hlin
      push_cast [Nat.cast_sub (by omega : 2 ≤ nu)] at this
      linarith
    have h2dZ : (W.card : ℤ) + 2 ≤ 2 * (d : ℤ) := by exact_mod_cast h2d
    have hhopZ : (W.card : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ) < ((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) := by
      have := Int.ofNat_lt.mpr hhop
      push_cast [Nat.cast_sub (by omega : 1 ≤ nu)] at this
      linarith
    have hs1Z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
    have hs2Z : (s : ℤ) ≤ (nu : ℤ) - 2 := by
      have : s ≤ nu - 2 := by omega
      have := Int.ofNat_le.mpr this
      push_cast [Nat.cast_sub (by omega : 2 ≤ nu)] at this
      linarith
    nlinarith


/-- Monotonicity of the `H2` hop-spanning condition in `nu` (`2 ≤ nu ≤ nu_max`). -/
private lemma hop_mono {nu_max nu w d : ℕ}
    (h3 : 3 ≤ nu_max) (h2d : w + 2 ≤ 2 * d)
    (hhop : w + 2 + (nu_max - 1) * nu_max < (nu_max - 1) * (d + 2) + nu_max)
    (hnu2 : 2 ≤ nu) (hnule : nu ≤ nu_max) :
    (nu = 2 ∧ w + 1 ≤ 2 * d) ∨
    (3 ≤ nu ∧ w + 2 ≤ 2 * d ∧ w + 2 + (nu - 1) * nu < (nu - 1) * (d + 2) + nu) := by
  by_cases h2 : nu = 2
  · left; exact ⟨h2, by omega⟩
  · right
    refine ⟨by omega, h2d, ?_⟩
    by_cases hmax : nu_max = 3
    · have : nu = 3 := by omega
      subst this; subst hmax; exact hhop
    · -- Concave quadratic on `[3, nu_max]` in `ℤ`!
      have h2dZ : (w : ℤ) + 2 ≤ 2 * (d : ℤ) := by exact_mod_cast h2d
      have hhopZ : (w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ) <
          ((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) := by
        have := Int.ofNat_lt.mpr hhop
        push_cast [Nat.cast_sub (by omega : 1 ≤ nu_max)] at this; linarith
      have hnu3Z : (3 : ℤ) ≤ (nu : ℤ) := by exact_mod_cast (by omega : 3 ≤ nu)
      have hleZ : (nu : ℤ) ≤ (nu_max : ℤ) := by exact_mod_cast hnule
      have hgt3Z : (0 : ℤ) < (nu_max : ℤ) - 3 := by
        have : 3 < nu_max := by omega
        have := Int.ofNat_lt.mpr this; linarith
      have hQ3 : (0 : ℤ) < (3 - 1) * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + (3 - 1) * 3) := by linarith
      have hQm : (0 : ℤ) < ((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
          ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ)) := by linarith
      have hident : ((nu_max : ℤ) - 3) * (((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) -
            ((w : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ))) =
          ((nu_max : ℤ) - (nu : ℤ)) * ((3 - 1) * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + (3 - 1) * 3)) +
          ((nu : ℤ) - 3) * (((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
            ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ))) +
          ((nu_max : ℤ) - 3) * ((nu : ℤ) - 3) * ((nu_max : ℤ) - (nu : ℤ)) := by ring
      have hpos : (0 : ℤ) < ((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) -
          ((w : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ)) := by
        have hp1 : 0 ≤ ((nu_max : ℤ) - (nu : ℤ)) * ((3 - 1) * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + (3 - 1) * 3)) :=
          mul_nonneg (by linarith) (le_of_lt hQ3)
        have hp2 : 0 ≤ ((nu : ℤ) - 3) * (((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
            ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ))) :=
          mul_nonneg (by linarith) (le_of_lt hQm)
        have hp3 : 0 ≤ ((nu_max : ℤ) - 3) * ((nu : ℤ) - 3) * ((nu_max : ℤ) - (nu : ℤ)) :=
          mul_nonneg (mul_nonneg (le_of_lt hgt3Z) (by linarith)) (by linarith)
        have hpos_mul : 0 < ((nu_max : ℤ) - 3) * (((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) -
            ((w : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ))) := by
          by_cases h3eq : (nu : ℤ) = 3
          · rw [h3eq]; nlinarith
          · have hgt : 0 < (nu : ℤ) - 3 := by omega
            have : 0 < ((nu : ℤ) - 3) * (((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
                ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ))) := mul_pos hgt hQm
            linarith
        nlinarith
      have hltZ : ((w + 2 + (nu - 1) * nu : ℕ) : ℤ) < (((nu - 1) * (d + 2) + nu : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ nu)]; linarith
      exact Int.ofNat_lt.mp hltZ

/-- Convenience wrapper for `H2` (`hop_spanning_ok`): returns a `Nodup` `G`-chain `l : List (Fin N)`
of length `2 * X.card - 1` inside `X ∪ W` from `x1` to `x2`! -/
private lemma hop_path
    (hH2 : ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)), Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ, (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1))
    {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {X W : Finset (Fin N)} (hdisj : Disjoint X W)
    {d : ℕ} (hdeg : ∀ x ∈ X, d ≤ (W.filter (G.Adj x)).card)
    (hhop : (X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
      (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
        W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card))
    {x1 x2 : Fin N} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hx12 : x1 ≠ x2) :
    ∃ l : List (Fin N), l.length = 2 * X.card - 1 ∧ l.Nodup ∧
      (∀ v ∈ l, v ∈ X ∪ W) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
  classical
  let F : SimpleGraph (Fin N) :=
    { Adj := fun u v => ((u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩), h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h⟩ => G.loopless.irrefl _ h⟩ }
  have hFdeg : ∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card := by
    intro x hx
    have heq : W.filter (F.Adj x) = W.filter (G.Adj x) := by
      ext w; simp only [Finset.mem_filter, F]
      exact ⟨fun ⟨hw, _, hg⟩ => ⟨hw, hg⟩, fun ⟨hw, hg⟩ => ⟨hw, Or.inl ⟨hx, hw⟩, hg⟩⟩
    rw [heq]; exact hdeg x hx
  obtain ⟨p, hp_path, hp_len⟩ := hH2 N F X W hdisj (fun _ _ h => h.1) d hFdeg hhop x1 hx1 x2 hx2 hx12
  have hX2 : 2 ≤ X.card := by rcases hhop with ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega
  have hlen : p.support.length = 2 * X.card - 1 := by rw [Walk.length_support, hp_len]; omega
  have hne : p.support ≠ [] := Walk.support_ne_nil p
  have hsub : ∀ v ∈ p.support, v ∈ X ∪ W := by
    intro v hv
    by_cases hv1 : v = x1
    · exact hv1 ▸ Finset.mem_union_left _ hx1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hch := p.isChain_adj_support
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : p.support[0] = x1 := by rw [← List.head_eq_getElem hne]; exact Walk.head_support p
        exact False.elim (hv1 h0)
      · have hadj := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
        have h1 : (F.Adj (p.support[i - 1]'(by omega)) (p.support[i]'hi)) := by
          simpa [show i - 1 + 1 = i by omega] using hadj
        rcases h1.1 with ⟨_, hw⟩ | ⟨_, hx⟩
        · exact Finset.mem_union_right _ hw
        · exact Finset.mem_union_left _ hx
  have hchG : p.support.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    exact (List.isChain_iff_getElem.mp p.isChain_adj_support i hi).2
  exact ⟨p.support, hlen, hp_path.support_nodup, hsub, hchG, hne, Walk.head_support p, Walk.getLast_support p⟩


/-- Direct list-form `hop_path` specialized to `hop_spanning_ok`. -/
private lemma hop_path_list {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {X W : Finset (Fin N)} (hdisj : Disjoint X W)
    {d : ℕ} (hdeg : ∀ x ∈ X, d ≤ (W.filter (G.Adj x)).card)
    (hhop : (X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
      (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
        W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card))
    {x1 x2 : Fin N} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hx12 : x1 ≠ x2) :
    ∃ l : List (Fin N), l.length = 2 * X.card - 1 ∧ l.Nodup ∧
      (∀ v ∈ l, v ∈ X ∪ W) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
  classical
  exact hop_path (fun m F _ X W hd hb d hdeg hc x1 hx1 x2 hx2 hne =>
    hop_spanning_ok m F X W hd hb d hdeg hc x1 hx1 x2 hx2 hne) hdisj hdeg hhop hx1 hx2 hx12

end HopSpanning

/- === Bundled (private) from Thm2_Common.lean === -/

namespace Thm2Common

open SimpleGraph Finset
open scoped Classical

/-- Construct `cycleGraph L ⊑ G` from an injective cyclic sequence `f : Fin L → V` (`3 ≤ L`). -/
private lemma cycle_of_fin_seq {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL3 : 3 ≤ L) (f : Fin L → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  have hab' : (a - b : Fin L) = 1 ∨ (b - a : Fin L) = 1 := by
    cases L with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ m => exact hab
  rcases hab' with h | h
  · have ha : a = b + 1 := by rw [add_comm, ← h, sub_add_cancel]
    rw [ha]; exact (hf_adj b).symm
  · have hb : b = a + 1 := by rw [add_comm, ← h, sub_add_cancel]
    rw [hb]; exact hf_adj a

/-- Extract an injective cyclic sequence `f : Fin L → V` from `cycleGraph L ⊑ G` (`3 ≤ L`). -/
private lemma fin_seq_of_cycle {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL3 : 3 ≤ L) (hC : cycleGraph L ⊑ G) :
    ∃ f : Fin L → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨emb⟩ := hC
  refine ⟨emb.toHom, emb.injective', ?_⟩
  intro i
  apply emb.toHom.map_rel
  show (cycleGraph L).Adj i (i + 1)
  have h1 : (i + 1 : Fin L) - i = 1 := add_sub_cancel_left i 1
  cases L with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m => exact Or.inr h1

/-- Construct `cycleGraph L ⊑ G` from a `Nodup` list `l` of length `L ≥ 3` forming a `G`-chain
whose last element is `G`-adjacent to its head. -/
private lemma cycle_of_list {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L)
    (l : List V) (hlen : l.length = L) (hnodup : l.Nodup)
    (hchain : l.IsChain G.Adj)
    (hwrap : G.Adj (l.getLast (by intro h; simp [h] at hlen; omega))
                   (l.head (by intro h; simp [h] at hlen; omega))) :
    cycleGraph L ⊑ G := by
  have : NeZero L := ⟨by omega⟩
  have hne : l ≠ [] := by intro h; simp [h] at hlen; omega
  let f : Fin L → V := fun i => l[i.val]'(by omega)
  have hfinj : Function.Injective f := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  refine cycle_of_fin_seq hL3 f hfinj (fun i => ?_)
  have hiL := i.isLt
  by_cases hil : i.val = L - 1
  · have hi1 : (i + 1 : Fin L).val = 0 := by
      simp [Fin.val_add, hil, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega]
    have hlast : f i = l.getLast hne := by
      rw [List.getLast_eq_getElem]; show l[i.val]'(by omega) = l[l.length - 1]'(by omega); congr 1; omega
    have hhead : f (i + 1) = l.head hne := by
      rw [List.head_eq_getElem]; show l[(i + 1 : Fin L).val]'(by omega) = l[0]'(by omega); congr 1
    rw [hlast, hhead]; exact hwrap
  · have hi1 : (i + 1 : Fin L).val = i.val + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : i.val + 1 < L)]
    have hstep := List.isChain_iff_getElem.mp hchain i.val (by omega)
    simpa only [f, hi1] using hstep

/-- `IsChain` for appending two nonempty lists: requires both chains and the junction edge. -/
private lemma isChain_append_of_ne_nil {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) (hc1 : l1.IsChain R) (hc2 : l2.IsChain R)
    (hj : R (l1.getLast h1) (l2.head h2)) : (l1 ++ l2).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hc1, hc2, fun a ha b hb => ?_⟩
  rw [List.getLast?_eq_some_getLast h1] at ha
  rw [List.head?_eq_some_head h2] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]; exact hj

/-- Any `Nodup` list inside a `G`-clique forms a `G`-chain. -/
private lemma isChain_of_clique {V : Type*} {G : SimpleGraph V} {A : Finset V}
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    {l : List V} (hnodup : l.Nodup) (hmem : ∀ x ∈ l, x ∈ A) : l.IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hne : l[i] ≠ l[i + 1] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
  exact hA _ (hmem _ (List.getElem_mem _)) _ (hmem _ (List.getElem_mem _)) hne

/-- Extract an injective `Fin r → α` into any `S : Finset α` with `r ≤ S.card`. -/
private lemma finset_choose_seq {α : Type*} (S : Finset α) {r : ℕ} (hr : r ≤ S.card) :
    ∃ f : Fin r → α, Function.Injective f ∧ ∀ i : Fin r, f i ∈ S := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr
  let e : Fin r ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  exact ⟨fun i => (e i).val, fun a b hab => e.injective (Subtype.ext hab), fun i => hTS (e i).property⟩

/-- Extract a `Nodup` list of length `r` inside any `S : Finset α` with `r ≤ S.card`. -/
private lemma finset_choose_list {α : Type*} (S : Finset α) {r : ℕ} (hr : r ≤ S.card) :
    ∃ l : List α, l.length = r ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ S := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr
  exact ⟨T.toList, by rw [Finset.length_toList, hTcard], T.nodup_toList, fun x hx => hTS (Finset.mem_toList.mp hx)⟩

/-- Pick two distinct elements from a `Finset` of cardinality at least `2`. -/
private lemma exists_two_mem {α : Type*} {S : Finset α} (hS : 2 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h1 : 0 < (S.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h1
  exact ⟨u, hu, v, Finset.mem_of_mem_erase hv, (Finset.mem_erase.mp hv).1.symm⟩

/-- A `G`-clique in a `C_n`-free graph (`3 ≤ n`) has cardinality at most `n - 1`. -/
private lemma clique_card_le {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn3 : 3 ≤ n)
    (hfree : ¬ (cycleGraph n ⊑ G)) {A : Finset V}
    (hcl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) : A.card ≤ n - 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨l, hlen, hnodup, hmem⟩ := finset_choose_list A (by omega : n ≤ A.card)
  have hne : l ≠ [] := by intro h; simp [h] at hlen; omega
  have hwrap : G.Adj (l.getLast hne) (l.head hne) := by
    apply hcl _ (hmem _ (List.getLast_mem hne)) _ (hmem _ (List.head_mem hne))
    intro h
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at h
    have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
  exact hfree (cycle_of_list hn3 l hlen hnodup (isChain_of_clique hcl hnodup hmem) hwrap)

/-- Inside a `G`-clique `A`, build a `Nodup` `G`-chain of length `r` (`2 ≤ r ≤ A.card`)
starting at `u ∈ A` and ending at `v ∈ A` (`u ≠ v`). -/
private lemma clique_path_list {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    {r : ℕ} (hr2 : 2 ≤ r) (hrA : r ≤ A.card) :
    ∃ l : List V, l.length = r ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ A) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = u ∧ l.getLast hne = v := by
  have hrem : r - 2 ≤ (A \ {u, v}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)),
      Finset.card_pair huv]; omega
  obtain ⟨mid, hmlen, hmnodup, hmmem⟩ := finset_choose_list (A \ {u, v}) hrem
  let l := u :: mid ++ [v]
  have hlen : l.length = r := by simp [l, hmlen]; omega
  have hnodup : l.Nodup := by
    rw [show l = u :: (mid ++ [v]) from rfl, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hmnodup, List.nodup_singleton v, fun a ha b hb => ?_⟩
    · intro h; rcases List.mem_append.mp h with hu' | hv'
      · exact (Finset.mem_sdiff.mp (hmmem u hu')).2 (Finset.mem_insert_self _ _)
      · exact huv (List.mem_singleton.mp hv')
    · rw [List.mem_singleton.mp hb]; intro h
      exact (Finset.mem_sdiff.mp (hmmem a ha)).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hmem : ∀ x ∈ l, x ∈ A := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu
    · rcases List.mem_append.mp hx' with hx1 | hx2
      · exact (Finset.mem_sdiff.mp (hmmem x hx1)).1
      · rw [List.mem_singleton.mp hx2]; exact hv
  have hne : l ≠ [] := List.cons_ne_nil _ _
  refine ⟨l, hlen, hnodup, hmem, isChain_of_clique hA hnodup hmem, hne, rfl, ?_⟩
  simp [l]

/-- Interleave two lists of equal length: `[a0, a1, ...]` and `[b0, b1, ...]` ↦ `[a0, b0, a1, b1, ...]`. -/
private def interleaveList {α : Type*} : List α → List α → List α
  | a :: as, b :: bs => a :: b :: interleaveList as bs
  | _, _ => []

private lemma interleaveList_length {α : Type*} : ∀ (l1 l2 : List α),
    l1.length = l2.length → (interleaveList l1 l2).length = 2 * l1.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [interleaveList, List.length_cons] at h ⊢
    have := interleaveList_length as bs (by omega); omega

private lemma mem_interleaveList {α : Type*} : ∀ (l1 l2 : List α),
    l1.length = l2.length → ∀ x, x ∈ interleaveList l1 l2 ↔ x ∈ l1 ∨ x ∈ l2
  | [], [], _, x => by simp [interleaveList]
  | a :: as, b :: bs, h, x => by
    simp only [List.length_cons] at h
    simp only [interleaveList, List.mem_cons, mem_interleaveList as bs (by omega)]
    tauto

private lemma nodup_interleaveList {α : Type*} : ∀ (l1 l2 : List α),
    l1.length = l2.length → l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) →
    (interleaveList l1 l2).Nodup
  | [], [], _, _, _, _ => List.nodup_nil
  | a :: as, b :: bs, h, h1, h2, hdisj => by
    simp only [List.length_cons] at h
    rw [List.nodup_cons] at h1 h2
    simp only [interleaveList, List.nodup_cons, List.mem_cons, mem_interleaveList as bs (by omega), not_or]
    refine ⟨⟨fun hab => hdisj a (List.mem_cons_self) (hab ▸ List.mem_cons_self), h1.1,
        fun h => hdisj a List.mem_cons_self (List.mem_cons_of_mem b h)⟩,
      ⟨fun h => hdisj b (List.mem_cons_of_mem a h) List.mem_cons_self, h2.1⟩,
      nodup_interleaveList as bs (by omega) h1.2 h2.2
        (fun x hx hx' => hdisj x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b hx'))⟩

private lemma isChain_interleaveList {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : ∀ (l1 l2 : List V),
    l1.length = l2.length → (∀ x ∈ l1, x ∈ A) → (∀ x ∈ l2, x ∈ B) →
    (interleaveList l1 l2).IsChain G.Adj
  | [], [], _, _, _ => List.isChain_nil
  | [a], [b], _, h1, h2 => by
    simp only [interleaveList, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact hAB a (h1 a List.mem_cons_self) b (h2 b List.mem_cons_self)
  | a1 :: a2 :: as, b1 :: b2 :: bs, h, h1, h2 => by
    simp only [List.length_cons] at h
    rw [interleaveList, List.isChain_cons_cons]
    refine ⟨hAB a1 (h1 a1 List.mem_cons_self) b1 (h2 b1 List.mem_cons_self), ?_⟩
    rw [interleaveList, List.isChain_cons_cons]
    refine ⟨(hAB a2 (h1 a2 (List.mem_cons_of_mem _ List.mem_cons_self)) b1 (h2 b1 List.mem_cons_self)).symm, ?_⟩
    exact isChain_interleaveList hAB (a2 :: as) (b2 :: bs) (by simp; omega)
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx))

private lemma getLast_interleaveList {α : Type*} : ∀ (l1 l2 : List α) (_ : l1.length = l2.length)
    (_ : l1 ≠ []) (hne2 : l2 ≠ []) (hne : interleaveList l1 l2 ≠ []),
    (interleaveList l1 l2).getLast hne = l2.getLast hne2
  | [a], [b], _, _, _, _ => rfl
  | a1 :: a2 :: as, b1 :: b2 :: bs, hl, _, _, _ => by
    simp only [List.length_cons] at hl
    have hne' : interleaveList (a2 :: as) (b2 :: bs) ≠ [] := by simp [interleaveList]
    have hstep := getLast_interleaveList (a2 :: as) (b2 :: bs) (by simp; omega)
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hne'
    simpa only [interleaveList, List.getLast_cons hne', List.getLast_cons (List.cons_ne_nil _ _)] using hstep

/-- Build an alternating `G`-path of order `2 * m` (`m ≥ 1`) inside complete bipartite `(A, B)`
starting at `a0 ∈ A` and ending at `b0 ∈ B` (`m ≤ A.card, m ≤ B.card`). -/
private lemma bip_alt_list {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {a0 b0 : V} (ha0 : a0 ∈ A) (hb0 : b0 ∈ B)
    {m : ℕ} (hm1 : 1 ≤ m) (hAm : m ≤ A.card) (hBm : m ≤ B.card) :
    ∃ l : List V, l.length = 2 * m ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ A ∨ x ∈ B) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = a0 ∧ l.getLast hne = b0 := by
  have hAer : m - 1 ≤ (A.erase a0).card := by rw [Finset.card_erase_of_mem ha0]; omega
  have hBer : m - 1 ≤ (B.erase b0).card := by rw [Finset.card_erase_of_mem hb0]; omega
  obtain ⟨la', hla'_len, hla'_nd, hla'_mem⟩ := finset_choose_list (A.erase a0) hAer
  obtain ⟨lb', hlb'_len, hlb'_nd, hlb'_mem⟩ := finset_choose_list (B.erase b0) hBer
  let la := a0 :: la'
  let lb := lb' ++ [b0]
  have hla_len : la.length = m := by simp [la, hla'_len]; omega
  have hlb_len : lb.length = m := by simp [lb, hlb'_len]; omega
  have hla_nd : la.Nodup := List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (hla'_mem a0 h)).1 rfl, hla'_nd⟩
  have hlb_nd : lb.Nodup := by
    rw [List.nodup_append]
    refine ⟨hlb'_nd, List.nodup_singleton b0, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.mp hy]; exact (Finset.mem_erase.mp (hlb'_mem x hx)).1
  have hla_A : ∀ x ∈ la, x ∈ A := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | h
    · exact ha0
    · exact Finset.mem_of_mem_erase (hla'_mem x h)
  have hlb_B : ∀ x ∈ lb, x ∈ B := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact Finset.mem_of_mem_erase (hlb'_mem x h)
    · rw [List.mem_singleton.mp h]; exact hb0
  let l := interleaveList la lb
  have hlen : l.length = 2 * m := by rw [interleaveList_length la lb (by omega), hla_len]
  have hne : l ≠ [] := by intro h; simp [h] at hlen; omega
  have hnd : l.Nodup := nodup_interleaveList la lb (by omega) hla_nd hlb_nd
    (fun x hx1 hx2 => Finset.disjoint_left.mp hdisj (hla_A x hx1) (hlb_B x hx2))
  have hmem : ∀ x ∈ l, x ∈ A ∨ x ∈ B := fun x hx =>
    ((mem_interleaveList la lb (by omega) x).mp hx).imp (hla_A x) (hlb_B x)
  have hch : l.IsChain G.Adj := isChain_interleaveList hAB la lb (by omega) hla_A hlb_B
  have hne_lb : lb ≠ [] := List.append_ne_nil_of_right_ne_nil lb' (List.cons_ne_nil b0 [])
  have hhead : l.head hne = a0 := by
    cases hlb : lb with
    | nil => exact False.elim (hne_lb hlb)
    | cons b bs => simp [l, la, hlb, interleaveList]
  have hlast : l.getLast hne = b0 := by
    rw [getLast_interleaveList la lb (by omega) (List.cons_ne_nil _ _) hne_lb hne]
    simp [lb]
  exact ⟨l, hlen, hnd, hmem, hch, hne, hhead, hlast⟩

/-- Version A: two vertex-disjoint cross-edges between disjoint `G`-cliques `A, B`
with `A.card + B.card ≥ n` (`5 ≤ n`) produce `cycleGraph n ⊑ G`. -/
private lemma two_clique_join_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn5 : 5 ≤ n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    {u1 u2 v1 v2 : V} (hu1 : u1 ∈ A) (hu2 : u2 ∈ A) (hu12 : u1 ≠ u2)
    (hv1 : v1 ∈ B) (hv2 : v2 ∈ B) (hv12 : v1 ≠ v2)
    (he1 : G.Adj u1 v1) (he2 : G.Adj u2 v2)
    (hsum : n ≤ A.card + B.card) : cycleGraph n ⊑ G := by
  have hA2 : 2 ≤ A.card := by
    have := Finset.card_le_card (Finset.insert_subset hu1 (Finset.singleton_subset_iff.mpr hu2))
    rw [Finset.card_pair hu12] at this; exact this
  have hB2 : 2 ≤ B.card := by
    have := Finset.card_le_card (Finset.insert_subset hv1 (Finset.singleton_subset_iff.mpr hv2))
    rw [Finset.card_pair hv12] at this; exact this
  set r1 := min A.card (n - 2)
  set r2 := n - r1
  obtain ⟨la, hla_len, hla_nd, hla_A, hla_ch, hla_ne, hla_h, hla_l⟩ :=
    clique_path_list hA hu1 hu2 hu12 (by omega : 2 ≤ r1) (min_le_left _ _)
  obtain ⟨lb, hlb_len, hlb_nd, hlb_B, hlb_ch, hlb_ne, hlb_h, hlb_l⟩ :=
    clique_path_list hB hv2 hv1 hv12.symm (by omega : 2 ≤ r2) (by omega : r2 ≤ B.card)
  refine cycle_of_list (by omega) (la ++ lb) (by simp [hla_len, hlb_len]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    exact ⟨hla_nd, hlb_nd, fun a ha b hb heq => Finset.disjoint_left.mp hdisj (hla_A a ha) (heq ▸ hlb_B b hb)⟩
  · exact isChain_append_of_ne_nil hla_ne hlb_ne hla_ch hlb_ch (by rw [hla_l, hlb_h]; exact he2)
  · rw [List.getLast_append_of_ne_nil _ hlb_ne, List.head_append_of_ne_nil hla_ne, hlb_l, hla_h]
    exact he1.symm

/-- Version B: two distinct external vertices `z1, z2 ∉ A ∪ B`, each having at least `2`
`G`-neighbours in `A` and `2` in `B` (disjoint `G`-cliques with `A.card + B.card + 2 ≥ n`, `6 ≤ n`),
produce `cycleGraph n ⊑ G`. -/
private lemma two_clique_join_two_bridges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn6 : 6 ≤ n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    {z1 z2 : V} (hz12 : z1 ≠ z2)
    (hz1A : z1 ∉ A) (hz1B : z1 ∉ B) (hz2A : z2 ∉ A) (hz2B : z2 ∉ B)
    (h1A : 2 ≤ (A.filter (G.Adj z1)).card) (h1B : 2 ≤ (B.filter (G.Adj z1)).card)
    (h2A : 2 ≤ (A.filter (G.Adj z2)).card) (h2B : 2 ≤ (B.filter (G.Adj z2)).card)
    (hsum : n ≤ A.card + B.card + 2) : cycleGraph n ⊑ G := by
  obtain ⟨u1, hu1f⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (G.Adj z1)).card)
  have hu1A : u1 ∈ A := (Finset.mem_filter.mp hu1f).1
  have hz1u1 : G.Adj z1 u1 := (Finset.mem_filter.mp hu1f).2
  have h2Aer : 0 < ((A.filter (G.Adj z2)).erase u1).card := by
    have := Finset.pred_card_le_card_erase (a := u1) (s := A.filter (G.Adj z2)); omega
  obtain ⟨u2, hu2f⟩ := Finset.card_pos.mp h2Aer
  have hu12 : u1 ≠ u2 := (Finset.mem_erase.mp hu2f).1.symm
  have hu2A : u2 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2f)).1
  have hz2u2 : G.Adj z2 u2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2f)).2
  obtain ⟨v1, hv1f⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (G.Adj z1)).card)
  have hv1B : v1 ∈ B := (Finset.mem_filter.mp hv1f).1
  have hz1v1 : G.Adj z1 v1 := (Finset.mem_filter.mp hv1f).2
  have h2Ber : 0 < ((B.filter (G.Adj z2)).erase v1).card := by
    have := Finset.pred_card_le_card_erase (a := v1) (s := B.filter (G.Adj z2)); omega
  obtain ⟨v2, hv2f⟩ := Finset.card_pos.mp h2Ber
  have hv12 : v1 ≠ v2 := (Finset.mem_erase.mp hv2f).1.symm
  have hv2B : v2 ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv2f)).1
  have hz2v2 : G.Adj z2 v2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv2f)).2
  have hA2 : 2 ≤ A.card := by
    have := Finset.card_le_card (Finset.insert_subset hu1A (Finset.singleton_subset_iff.mpr hu2A))
    rw [Finset.card_pair hu12] at this; exact this
  have hB2 : 2 ≤ B.card := by
    have := Finset.card_le_card (Finset.insert_subset hv1B (Finset.singleton_subset_iff.mpr hv2B))
    rw [Finset.card_pair hv12] at this; exact this
  set r1 := min A.card (n - 4)
  set r2 := n - 2 - r1
  obtain ⟨la, hla_len, hla_nd, hla_A, hla_ch, hla_ne, hla_h, hla_l⟩ :=
    clique_path_list hA hu1A hu2A hu12 (by omega : 2 ≤ r1) (min_le_left _ _)
  obtain ⟨lb, hlb_len, hlb_nd, hlb_B, hlb_ch, hlb_ne, hlb_h, hlb_l⟩ :=
    clique_path_list hB hv2B hv1B hv12.symm (by omega : 2 ≤ r2) (by omega : r2 ≤ B.card)
  let l := (z1 :: la) ++ (z2 :: lb)
  refine cycle_of_list (by omega) l (by simp [l, hla_len, hlb_len]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h => hz1A (hla_A z1 h), hla_nd⟩,
      List.nodup_cons.mpr ⟨fun h => hz2B (hlb_B z2 h), hlb_nd⟩, fun a ha b hb heq => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact hz12 heq
    · exact hz1B (heq ▸ hlb_B b hb')
    · exact hz2A (heq ▸ hla_A a ha')
    · exact Finset.disjoint_left.mp hdisj (hla_A a ha') (heq ▸ hlb_B b hb')
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ?_ ?_ ?_
    · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hla_ne (List.isChain_singleton z1) hla_ch
        (by simp [hla_h]; exact hz1u1)
    · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlb_ne (List.isChain_singleton z2) hlb_ch
        (by simp [hlb_h]; exact hz2v2)
    · rw [List.getLast_cons hla_ne, hla_l, List.head_cons]; exact hz2u2.symm
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hlb_ne, hlb_l,
      List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hz1v1.symm

/-- Version C: one external bridge `z ∉ A ∪ B` (`≥ 2` `G`-neighbours in `A` and `2` in `B`)
plus one cross-edge `a0 b0` (`a0 ∈ A, b0 ∈ B`) with `A.card + B.card + 1 ≥ n` (`5 ≤ n`)
produces `cycleGraph n ⊑ G`. -/
private lemma two_clique_join_bridge_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn5 : 5 ≤ n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    {z a0 b0 : V} (hzA : z ∉ A) (hzB : z ∉ B)
    (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (hab : G.Adj a0 b0)
    (hzA2 : 2 ≤ (A.filter (G.Adj z)).card) (hzB2 : 2 ≤ (B.filter (G.Adj z)).card)
    (hsum : n ≤ A.card + B.card + 1) : cycleGraph n ⊑ G := by
  have hAer : 0 < ((A.filter (G.Adj z)).erase a0).card := by
    have := Finset.pred_card_le_card_erase (a := a0) (s := A.filter (G.Adj z)); omega
  obtain ⟨u1, hu1f⟩ := Finset.card_pos.mp hAer
  have hu1_ne : u1 ≠ a0 := (Finset.mem_erase.mp hu1f).1
  have hu1A : u1 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu1f)).1
  have hzu1 : G.Adj z u1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu1f)).2
  have hBer : 0 < ((B.filter (G.Adj z)).erase b0).card := by
    have := Finset.pred_card_le_card_erase (a := b0) (s := B.filter (G.Adj z)); omega
  obtain ⟨v1, hv1f⟩ := Finset.card_pos.mp hBer
  have hv1_ne : v1 ≠ b0 := (Finset.mem_erase.mp hv1f).1
  have hv1B : v1 ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1f)).1
  have hzv1 : G.Adj z v1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1f)).2
  have hA2 : 2 ≤ A.card := by
    have := Finset.card_le_card (Finset.insert_subset hu1A (Finset.singleton_subset_iff.mpr ha0))
    rw [Finset.card_pair hu1_ne] at this; exact this
  have hB2 : 2 ≤ B.card := by
    have := Finset.card_le_card (Finset.insert_subset hv1B (Finset.singleton_subset_iff.mpr hb0))
    rw [Finset.card_pair hv1_ne] at this; exact this
  set r1 := min A.card (n - 3)
  set r2 := n - 1 - r1
  obtain ⟨la, hla_len, hla_nd, hla_A, hla_ch, hla_ne, hla_h, hla_l⟩ :=
    clique_path_list hA hu1A ha0 hu1_ne (by omega : 2 ≤ r1) (min_le_left _ _)
  obtain ⟨lb, hlb_len, hlb_nd, hlb_B, hlb_ch, hlb_ne, hlb_h, hlb_l⟩ :=
    clique_path_list hB hb0 hv1B hv1_ne.symm (by omega : 2 ≤ r2) (by omega : r2 ≤ B.card)
  let l := (z :: la) ++ lb
  refine cycle_of_list (by omega) l (by simp [l, hla_len, hlb_len]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h => hzA (hla_A z h), hla_nd⟩, hlb_nd, fun a ha b hb heq => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hzB (heq ▸ hlb_B b hb)
    · exact Finset.disjoint_left.mp hdisj (hla_A a ha') (heq ▸ hlb_B b hb)
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlb_ne ?_ hlb_ch ?_
    · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hla_ne (List.isChain_singleton z) hla_ch
        (by simp [hla_h]; exact hzu1)
    · rw [List.getLast_cons hla_ne, hla_l, hlb_h]; exact hab
  · rw [List.getLast_append_of_ne_nil _ hlb_ne, hlb_l, List.head_append_of_ne_nil (List.cons_ne_nil _ _),
      List.head_cons]; exact hzv1.symm

/-- In a complete bipartite `G`-subgraph `(A, B)`, a single external vertex `z ∉ A ∪ B`
adjacent to `a0 ∈ A` and `b0 ∈ B` with `k ≤ A.card, k ≤ B.card` (`2 ≤ k`) closes a `G`-`C_{2k+1}`. -/
private lemma bip_triangle_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk2 : 2 ≤ k)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {z a0 b0 : V} (hzA : z ∉ A) (hzB : z ∉ B)
    (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (hza : G.Adj z a0) (hzb : G.Adj z b0)
    (hAk : k ≤ A.card) (hBk : k ≤ B.card) : cycleGraph (2 * k + 1) ⊑ G := by
  obtain ⟨lab, hlen, hnd, hmem, hch, hne, hhead, hlast⟩ :=
    bip_alt_list hdisj hAB ha0 hb0 (by omega : 1 ≤ k) hAk hBk
  refine cycle_of_list (by omega) (z :: lab) (by simp [hlen]) ?_ ?_ ?_
  · exact List.nodup_cons.mpr ⟨fun h => (hmem z h).elim hzA hzB, hnd⟩
  · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne (List.isChain_singleton z) hch
      (by simp [hhead]; exact hza)
  · rw [List.getLast_cons hne, hlast]; simp [hzb.symm]

/-- In a complete bipartite `G`-subgraph `(A, B)`, a 3-vertex path `z1 - z2 - z3` outside `A ∪ B`
with `G.Adj z3 a0` and `G.Adj z1 b0` (`a0 ∈ A, b0 ∈ B`) and `k - 1 ≤ A.card, k - 1 ≤ B.card` (`3 ≤ k`)
closes a `G`-`C_{2k+1}`. -/
private lemma bip_path3_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {z1 z2 z3 a0 b0 : V} (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (hz1A : z1 ∉ A) (hz1B : z1 ∉ B) (hz2A : z2 ∉ A) (hz2B : z2 ∉ B)
    (hz3A : z3 ∉ A) (hz3B : z3 ∉ B)
    (ha0 : a0 ∈ A) (hb0 : b0 ∈ B)
    (h12 : G.Adj z1 z2) (h23 : G.Adj z2 z3) (h3a : G.Adj z3 a0) (h1b : G.Adj z1 b0)
    (hAk : k - 1 ≤ A.card) (hBk : k - 1 ≤ B.card) : cycleGraph (2 * k + 1) ⊑ G := by
  obtain ⟨lab, hlen, hnd, hmem, hch, hne, hhead, hlast⟩ :=
    bip_alt_list hdisj hAB ha0 hb0 (by omega : 1 ≤ k - 1) hAk hBk
  refine cycle_of_list (by omega) ([z1, z2, z3] ++ lab) (by simp [hlen]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨by simp [hz12, hz13, hz23], hnd, fun a ha b hb heq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (hmem b hb).elim (fun h => hz1A (heq ▸ h)) (fun h => hz1B (heq ▸ h))
    · exact (hmem b hb).elim (fun h => hz2A (heq ▸ h)) (fun h => hz2B (heq ▸ h))
    · exact (hmem b hb).elim (fun h => hz3A (heq ▸ h)) (fun h => hz3B (heq ▸ h))
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne ?_ hch ?_
    · simp [List.isChain_cons_cons, h12, h23]
    · simp [hhead, h3a]
  · rw [List.getLast_append_of_ne_nil _ hne, hlast]; simp [h1b.symm]

/-- In a complete bipartite `G`-subgraph `(A, B)`, an edge `x y` (`x, y ∉ B`) with distinct
`b1, b2 ∈ B` (`G.Adj x b1, G.Adj y b2`) and `k - 1 ≤ (A \ {x, y}).card, k ≤ B.card` (`3 ≤ k`)
closes a `G`-`C_{2k+1}`. -/
private lemma bip_edge_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {x y b1 b2 : V} (hxy : x ≠ y) (hxB : x ∉ B) (hyB : y ∉ B)
    (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hb12 : b1 ≠ b2)
    (hxy_adj : G.Adj x y) (hxb1 : G.Adj x b1) (hyb2 : G.Adj y b2)
    (hAk : k - 1 ≤ (A \ {x, y}).card) (hBk : k ≤ B.card) : cycleGraph (2 * k + 1) ⊑ G := by
  let A' := A \ {x, y}
  have hA'k : k - 1 ≤ A'.card := hAk
  have hdisj' : Disjoint B A' := Finset.disjoint_of_subset_right (Finset.sdiff_subset) hdisj.symm
  have hAB' : ∀ b ∈ B, ∀ a ∈ A', G.Adj b a := fun b hb a ha =>
    (hAB a (Finset.mem_sdiff.mp ha).1 b hb).symm
  have hB1 : k - 1 ≤ (B.erase b1).card := by rw [Finset.card_erase_of_mem hb1]; omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
  have hb2_er : b2 ∈ B.erase b1 := Finset.mem_erase.mpr ⟨hb12.symm, hb2⟩
  -- Build alternating list of order `2*(k - 1)` from `b2 ∈ B.erase b1` to `a0 ∈ A'`, then append `[b1]`!
  obtain ⟨lba, hlen, hnd, hmem, hch, hne, hhead, hlast⟩ :=
    bip_alt_list (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj')
      (fun b hb a ha => hAB' b (Finset.mem_of_mem_erase hb) a ha) hb2_er ha0 (by omega : 1 ≤ k - 1) hB1 hAk
  have hb1_not : b1 ∉ lba := fun h => by
    rcases hmem b1 h with h1 | h2
    · exact (Finset.mem_erase.mp h1).1 rfl
    · exact Finset.disjoint_left.mp hdisj' hb1 h2
  have hx_not : x ∉ lba := fun h => by
    rcases hmem x h with h1 | h2
    · exact hxB (Finset.mem_of_mem_erase h1)
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self _ _)
  have hy_not : y ∉ lba := fun h => by
    rcases hmem y h with h1 | h2
    · exact hyB (Finset.mem_of_mem_erase h1)
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let l := [x, y] ++ (lba ++ [b1])
  refine cycle_of_list (by omega) l (by simp [l, hlen]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨by simp [hxy], ?_, fun a ha b hb heq => ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton b1, fun u hu v hv heq => hb1_not ((List.mem_singleton.mp hv ▸ heq) ▸ hu)⟩
    · subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases List.mem_append.mp hb with hb' | hb'
      · rcases ha with rfl | rfl; exact hx_not hb'; exact hy_not hb'
      · rw [List.mem_singleton.mp hb'] at ha
        rcases ha with rfl | rfl; exact hxB hb1; exact hyB hb1
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _)
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) ?_ ?_ ?_
    · simp [List.isChain_cons_cons, hxy_adj]
    · exact isChain_append_of_ne_nil hne (List.cons_ne_nil _ _) hch (List.isChain_singleton b1)
        (by rw [hlast]; simp [(hAB' b1 hb1 a0 ha0).symm])
    · rw [List.head_append_of_ne_nil hne, hhead]; simp [hyb2]
  · rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_singleton, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
    exact hxb1.symm

/-- Lemma 2.1 (Bipartite-to-Clean Upgrade). -/
private lemma lemma_2_1 {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {S A1 A2 : Finset V} (hdisj : Disjoint A1 A2) (hun : A1 ∪ A2 = S)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (_hdisjRB : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v))
    (_hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    (hRbip1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hRbip2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hS : 2 * k + 2 ≤ S.card) :
    ∃ c ∈ S, ∃ C1 C2 : Finset V, C1 ⊆ A1 ∧ C2 ⊆ A2 ∧ Disjoint C1 C2 ∧ C1 ∪ C2 = S.erase c ∧
      C1.card ≤ 2 * k ∧ C2.card ≤ 2 * k ∧
      (∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C1, ∀ v ∈ C2, R.Adj u v) := by
  have hA1_sub : A1 ⊆ S := hun ▸ Finset.subset_union_left
  have hA2_sub : A2 ⊆ S := hun ▸ Finset.subset_union_right
  have hA1_B : ∀ u ∈ A1, ∀ v ∈ A1, u ≠ v → B.Adj u v := fun u hu v hv hne =>
    (hcov u (hA1_sub hu) v (hA1_sub hv) hne).resolve_left (hRbip1 u hu v hv)
  have hA2_B : ∀ u ∈ A2, ∀ v ∈ A2, u ≠ v → B.Adj u v := fun u hu v hv hne =>
    (hcov u (hA2_sub hu) v (hA2_sub hv) hne).resolve_left (hRbip2 u hu v hv)
  have hA1_le : A1.card ≤ 2 * k := clique_card_le (by omega) hnoB hA1_B
  have hA2_le : A2.card ≤ 2 * k := clique_card_le (by omega) hnoB hA2_B
  have hsum : 2 * k + 1 ≤ A1.card + A2.card := by
    have := Finset.card_union_of_disjoint hdisj; rw [hun] at this; omega
  have hno_match : ∀ u1 ∈ A1, ∀ u2 ∈ A1, ∀ v1 ∈ A2, ∀ v2 ∈ A2,
      u1 ≠ u2 → v1 ≠ v2 → B.Adj u1 v1 → B.Adj u2 v2 → False := fun u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 he1 he2 =>
    hnoB (two_clique_join_edges (by omega) hdisj hA1_B hA2_B hu1 hu2 hu12 hv1 hv2 hv12 he1 he2 hsum)
  have hex_c : ∃ c ∈ S, ∀ u ∈ A1.erase c, ∀ v ∈ A2.erase c, ¬ B.Adj u v := by
    by_cases hex : ∃ u ∈ A1, ∃ v ∈ A2, B.Adj u v
    · obtain ⟨u0, hu0, v0, hv0, huv0⟩ := hex
      by_cases hex_u : ∃ v1 ∈ A2, v1 ≠ v0 ∧ B.Adj u0 v1
      · obtain ⟨v1, hv1, hv10, huv1⟩ := hex_u
        refine ⟨u0, hA1_sub hu0, fun u hu v hv hB => ?_⟩
        have hu_ne : u ≠ u0 := (Finset.mem_erase.mp hu).1
        have huA : u ∈ A1 := Finset.mem_of_mem_erase hu
        have hvA : v ∈ A2 := Finset.mem_of_mem_erase hv
        by_cases hv_eq : v = v0
        · exact hno_match u0 hu0 u huA v1 hv1 v hvA hu_ne.symm (hv_eq ▸ hv10) huv1 hB
        · exact hno_match u0 hu0 u huA v0 hv0 v hvA hu_ne.symm (Ne.symm hv_eq) huv0 hB
      · push Not at hex_u
        refine ⟨v0, hA2_sub hv0, fun u hu v hv hB => ?_⟩
        have hv_ne : v ≠ v0 := (Finset.mem_erase.mp hv).1
        have huA : u ∈ A1 := Finset.mem_of_mem_erase hu
        have hvA : v ∈ A2 := Finset.mem_of_mem_erase hv
        by_cases hu_eq : u = u0
        · exact hex_u v hvA hv_ne (hu_eq ▸ hB)
        · exact hno_match u0 hu0 u huA v0 hv0 v hvA (Ne.symm hu_eq) hv_ne.symm huv0 hB
    · push Not at hex
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨c, hc, fun u hu v hv => hex u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)⟩
  obtain ⟨c, hcS, hclean⟩ := hex_c
  refine ⟨c, hcS, A1.erase c, A2.erase c, Finset.erase_subset _ _, Finset.erase_subset _ _,
    hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
    ?_, (Finset.card_erase_le).trans hA1_le, (Finset.card_erase_le).trans hA2_le,
    fun u hu v hv hne => hA1_B u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne,
    fun u hu v hv hne => hA2_B u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne,
    fun u hu v hv => ?_⟩
  · ext x; simp only [Finset.mem_union, Finset.mem_erase, ← hun]; tauto
  · have huS : u ∈ S := hA1_sub (Finset.mem_of_mem_erase hu)
    have hvS : v ∈ S := hA2_sub (Finset.mem_of_mem_erase hv)
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hu) (h ▸ Finset.mem_of_mem_erase hv)
    exact (hcov u huS v hvS huv).resolve_right (hclean u hu v hv)

/-- Lemma 2.2 (Bipartite Absorption Lemma). -/
private lemma lemma_2_2 {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {S A0 B0 : Finset V} (hA0_sub : A0 ⊆ S) (hB0_sub : B0 ⊆ S) (hdisj0 : Disjoint A0 B0)
    (hA0_k : k + 1 ≤ A0.card) (hB0_k : k ≤ B0.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisjRB : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v))
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    (hA0_B : ∀ u ∈ A0, ∀ v ∈ A0, u ≠ v → B.Adj u v)
    (hB0_B : ∀ u ∈ B0, ∀ v ∈ B0, u ≠ v → B.Adj u v)
    (hAB_R : ∀ a ∈ A0, ∀ b ∈ B0, R.Adj a b)
    (hS : 2 * k + 2 ≤ S.card) :
    ∃ c ∈ S, ∃ C1 C2 : Finset V, Disjoint C1 C2 ∧ C1 ∪ C2 = S.erase c ∧
      C1.card ≤ 2 * k ∧ C2.card ≤ 2 * k ∧
      (∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C1, ∀ v ∈ C2, R.Adj u v) := by
  set Rest := S \ (A0 ∪ B0)
  have hno_bothR : ∀ v ∈ Rest, ¬ ((∃ a ∈ A0, R.Adj v a) ∧ (∃ b ∈ B0, R.Adj v b)) := by
    rintro v hv ⟨⟨a0, ha0, hva⟩, ⟨b0, hb0, hvb⟩⟩
    have hvnot := (Finset.mem_sdiff.mp hv).2
    have hvA : v ∉ A0 := fun h => hvnot (Finset.mem_union_left _ h)
    have hvB : v ∉ B0 := fun h => hvnot (Finset.mem_union_right _ h)
    exact hnoR (bip_triangle_cycle (by omega) hdisj0 hAB_R hvA hvB ha0 hb0 hva hvb (by omega) hB0_k)
  let Bad := Rest.filter (fun v => 2 ≤ (A0.filter (B.Adj v)).card ∧ 2 ≤ (B0.filter (B.Adj v)).card)
  have hBad_le : Bad.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := exists_two_mem (by omega : 2 ≤ Bad.card)
    have hz1R := (Finset.mem_filter.mp hz1).1
    have hz2R := (Finset.mem_filter.mp hz2).1
    have h1 := (Finset.mem_filter.mp hz1).2
    have h2 := (Finset.mem_filter.mp hz2).2
    have hz1A : z1 ∉ A0 := fun h => (Finset.mem_sdiff.mp hz1R).2 (Finset.mem_union_left _ h)
    have hz1B : z1 ∉ B0 := fun h => (Finset.mem_sdiff.mp hz1R).2 (Finset.mem_union_right _ h)
    have hz2A : z2 ∉ A0 := fun h => (Finset.mem_sdiff.mp hz2R).2 (Finset.mem_union_left _ h)
    have hz2B : z2 ∉ B0 := fun h => (Finset.mem_sdiff.mp hz2R).2 (Finset.mem_union_right _ h)
    exact hnoB (two_clique_join_two_bridges (by omega) hdisj0 hA0_B hB0_B hz12
      hz1A hz1B hz2A hz2B h1.1 h1.2 h2.1 h2.2 (by omega))
  let RestGood := Rest \ Bad
  let RestA := RestGood.filter (fun v => ∀ a ∈ A0, ¬ R.Adj v a)
  let RestB := RestGood.filter (fun v => ∀ b ∈ B0, ¬ R.Adj v b)
  have hRA_RB_disj : Disjoint RestA RestB := by
    refine Finset.disjoint_left.mpr (fun v hvA hvB => ?_)
    have hvG := (Finset.mem_filter.mp hvA).1
    have hvR := (Finset.mem_sdiff.mp hvG).1
    have hvS := (Finset.mem_sdiff.mp hvR).1
    have hvnot := (Finset.mem_sdiff.mp hvR).2
    have hnoA := (Finset.mem_filter.mp hvA).2
    have hnoB' := (Finset.mem_filter.mp hvB).2
    have hBA : A0.filter (B.Adj v) = A0 := by
      ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha
      exact (hcov v hvS a (hA0_sub ha) (fun h => hvnot (Finset.mem_union_left _ (h ▸ ha)))).resolve_left (hnoA a ha)
    have hBB : B0.filter (B.Adj v) = B0 := by
      ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hb
      exact (hcov v hvS b (hB0_sub hb) (fun h => hvnot (Finset.mem_union_right _ (h ▸ hb)))).resolve_left (hnoB' b hb)
    exact (Finset.mem_sdiff.mp hvG).2 (Finset.mem_filter.mpr ⟨hvR, by rw [hBA]; omega, by rw [hBB]; omega⟩)
  have hRA_RB_un : RestA ∪ RestB = RestGood := by
    ext v; simp only [Finset.mem_union, RestA, RestB, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      have hnb := hno_bothR v (Finset.mem_sdiff.mp hv).1
      by_cases hA : ∀ a ∈ A0, ¬ R.Adj v a
      · exact Or.inl ⟨hv, hA⟩
      · push Not at hA
        exact Or.inr ⟨hv, fun b hb hvb => hnb ⟨hA, ⟨b, hb, hvb⟩⟩⟩
  let Atil := A0 ∪ RestA
  let Btil := B0 ∪ RestB
  have hAtil_Btil_disj : Disjoint Atil Btil := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj0, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, hRA_RB_disj⟩⟩
    · refine Finset.disjoint_right.mpr (fun v hv hvA0 => ?_)
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).2 (Finset.mem_union_left _ hvA0)
    · refine Finset.disjoint_left.mpr (fun v hv hvB0 => ?_)
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).2 (Finset.mem_union_right _ hvB0)
  have hAtil_Btil_un : Atil ∪ Btil = S \ Bad := by
    ext v
    have hBad_sub : Bad ⊆ Rest := Finset.filter_subset _ _
    simp only [Atil, Btil, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hv | hv) | (hv | hv))
      · exact ⟨hA0_sub hv, fun hb => (Finset.mem_sdiff.mp (hBad_sub hb)).2 (Finset.mem_union_left _ hv)⟩
      · have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
        exact ⟨(Finset.mem_sdiff.mp h1.1).1, h1.2⟩
      · exact ⟨hB0_sub hv, fun hb => (Finset.mem_sdiff.mp (hBad_sub hb)).2 (Finset.mem_union_right _ hv)⟩
      · have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
        exact ⟨(Finset.mem_sdiff.mp h1.1).1, h1.2⟩
    · rintro ⟨hvS, hvnotBad⟩
      by_cases hv0 : v ∈ A0 ∪ B0
      · rcases Finset.mem_union.mp hv0 with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · have hvG : v ∈ RestGood := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvS, hv0⟩, hvnotBad⟩
        rw [← hRA_RB_un] at hvG
        rcases Finset.mem_union.mp hvG with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
  have hdegR_Atil : ∀ v ∈ Atil, k - 1 ≤ (B0.filter (R.Adj v)).card := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv0 | hvR
    · have : B0.filter (R.Adj v) = B0 := by
        ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hb; exact hAB_R v hv0 b hb
      rw [this]; omega
    · have hvG := (Finset.mem_filter.mp hvR).1
      have hnoA := (Finset.mem_filter.mp hvR).2
      have hvRest := (Finset.mem_sdiff.mp hvG).1
      have hvS := (Finset.mem_sdiff.mp hvRest).1
      have hvnot := (Finset.mem_sdiff.mp hvRest).2
      have hBA : A0.filter (B.Adj v) = A0 := by
        ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha
        exact (hcov v hvS a (hA0_sub ha) (fun h => hvnot (Finset.mem_union_left _ (h ▸ ha)))).resolve_left (hnoA a ha)
      have hBB_le : (B0.filter (B.Adj v)).card ≤ 1 := by
        by_contra hge; push Not at hge
        exact (Finset.mem_sdiff.mp hvG).2 (Finset.mem_filter.mpr ⟨hvRest, by rw [hBA]; omega, by omega⟩)
      have hB0_sub_un : B0 ⊆ B0.filter (R.Adj v) ∪ B0.filter (B.Adj v) := by
        intro b hb
        have hne : v ≠ b := fun h => hvnot (Finset.mem_union_right _ (h ▸ hb))
        rcases hcov v hvS b (hB0_sub hb) hne with hR | hB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hR⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hB⟩)
      have hle := (Finset.card_le_card hB0_sub_un).trans (Finset.card_union_le _ _)
      omega
  have hdegR_Btil : ∀ v ∈ Btil, k ≤ (A0.filter (R.Adj v)).card := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv0 | hvR
    · have : A0.filter (R.Adj v) = A0 := by
        ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha; exact (hAB_R a ha v hv0).symm
      rw [this]; omega
    · have hvG := (Finset.mem_filter.mp hvR).1
      have hnoB' := (Finset.mem_filter.mp hvR).2
      have hvRest := (Finset.mem_sdiff.mp hvG).1
      have hvS := (Finset.mem_sdiff.mp hvRest).1
      have hvnot := (Finset.mem_sdiff.mp hvRest).2
      have hBB : B0.filter (B.Adj v) = B0 := by
        ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hb
        exact (hcov v hvS b (hB0_sub hb) (fun h => hvnot (Finset.mem_union_right _ (h ▸ hb)))).resolve_left (hnoB' b hb)
      have hBA_le : (A0.filter (B.Adj v)).card ≤ 1 := by
        by_contra hge; push Not at hge
        exact (Finset.mem_sdiff.mp hvG).2 (Finset.mem_filter.mpr ⟨hvRest, by omega, by rw [hBB]; omega⟩)
      have hA0_sub_un : A0 ⊆ A0.filter (R.Adj v) ∪ A0.filter (B.Adj v) := by
        intro a ha
        have hne : v ≠ a := fun h => hvnot (Finset.mem_union_left _ (h ▸ ha))
        rcases hcov v hvS a (hA0_sub ha) hne with hR | hB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hR⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hB⟩)
      have hle := (Finset.card_le_card hA0_sub_un).trans (Finset.card_union_le _ _)
      omega
  have hAtil_noR : ∀ x ∈ Atil, ∀ y ∈ Atil, ¬ R.Adj x y := by
    intro x hx y hy hxy
    have hx_ne_y : x ≠ y := R.ne_of_adj hxy
    have hxB : x ∉ B0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj hx (Finset.mem_union_left _ h)
    have hyB : y ∉ B0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj hy (Finset.mem_union_left _ h)
    have hx1 := hdegR_Atil x hx
    have hy1 := hdegR_Atil y hy
    obtain ⟨b1, hb1f⟩ := Finset.card_pos.mp (by omega : 0 < (B0.filter (R.Adj x)).card)
    have hb1B : b1 ∈ B0 := (Finset.mem_filter.mp hb1f).1
    have hxb1 : R.Adj x b1 := (Finset.mem_filter.mp hb1f).2
    have hyer : 0 < ((B0.filter (R.Adj y)).erase b1).card := by
      have := Finset.pred_card_le_card_erase (a := b1) (s := B0.filter (R.Adj y)); omega
    obtain ⟨b2, hb2f⟩ := Finset.card_pos.mp hyer
    have hb12 : b1 ≠ b2 := (Finset.mem_erase.mp hb2f).1.symm
    have hb2B : b2 ∈ B0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2f)).1
    have hyb2 : R.Adj y b2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2f)).2
    have hArem : k - 1 ≤ (A0 \ {x, y}).card := by
      have h1 : A0.card ≤ (A0 \ {x, y}).card + ({x, y} : Finset V).card := by
        have hsub : A0 ⊆ (A0 \ {x, y}) ∪ {x, y} := by
          intro a ha; by_cases h : a ∈ ({x, y} : Finset V)
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hx_ne_y
      omega
    exact hnoR (bip_edge_cycle hk3 hdisj0 hAB_R hx_ne_y hxB hyB hb1B hb2B hb12 hxy hxb1 hyb2 hArem hB0_k)
  have hBtil_noR : ∀ x ∈ Btil, ∀ y ∈ Btil, ¬ R.Adj x y := by
    intro x hx y hy hxy
    have hx_ne_y : x ≠ y := R.ne_of_adj hxy
    have hxA : x ∉ A0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj (Finset.mem_union_left _ h) hx
    have hyA : y ∉ A0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj (Finset.mem_union_left _ h) hy
    have hx1 := hdegR_Btil x hx
    have hy1 := hdegR_Btil y hy
    obtain ⟨a1, ha1f⟩ := Finset.card_pos.mp (by omega : 0 < (A0.filter (R.Adj x)).card)
    have ha1A : a1 ∈ A0 := (Finset.mem_filter.mp ha1f).1
    have hxa1 : R.Adj x a1 := (Finset.mem_filter.mp ha1f).2
    have hyer : 0 < ((A0.filter (R.Adj y)).erase a1).card := by
      have := Finset.pred_card_le_card_erase (a := a1) (s := A0.filter (R.Adj y)); omega
    obtain ⟨a2, ha2f⟩ := Finset.card_pos.mp hyer
    have ha12 : a1 ≠ a2 := (Finset.mem_erase.mp ha2f).1.symm
    have ha2A : a2 ∈ A0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2f)).1
    have hya2 : R.Adj y a2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2f)).2
    have hnot_both_B0 : ¬ (x ∈ B0 ∧ y ∈ B0) := fun ⟨h1, h2⟩ =>
      hdisjRB x (hB0_sub h1) y (hB0_sub h2) ⟨hxy, hB0_B x h1 y h2 hx_ne_y⟩
    have hBrem : k - 1 ≤ (B0 \ {x, y}).card := by
      by_cases hx0 : x ∈ B0
      · have hy0 : y ∉ B0 := fun h => hnot_both_B0 ⟨hx0, h⟩
        have heq : B0 \ {x, y} = B0.erase x := by
          ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro ⟨hb, h⟩; exact ⟨fun h' => h (Or.inl h'), hb⟩
          · rintro ⟨hne, hb⟩; exact ⟨hb, fun h => h.elim hne (fun h' => hy0 (h' ▸ hb))⟩
        rw [heq, Finset.card_erase_of_mem hx0]; omega
      · by_cases hy0 : y ∈ B0
        · have heq : B0 \ {x, y} = B0.erase y := by
            ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro ⟨hb, h⟩; exact ⟨fun h' => h (Or.inr h'), hb⟩
            · rintro ⟨hne, hb⟩; exact ⟨hb, fun h => h.elim (fun h' => hx0 (h' ▸ hb)) hne⟩
          rw [heq, Finset.card_erase_of_mem hy0]; omega
        · have heq : B0 \ {x, y} = B0 := by
            ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
            intro hb h; rcases h with rfl | rfl; exact hx0 hb; exact hy0 hb
          rw [heq]; omega
    exact hnoR (bip_edge_cycle hk3 hdisj0.symm (fun b hb a ha => (hAB_R a ha b hb).symm)
      hx_ne_y hxA hyA ha1A ha2A ha12 hxy hxa1 hya2 hBrem (by omega))
  by_cases hBad0 : Bad.card = 0
  · have hBe : Bad = ∅ := Finset.card_eq_zero.mp hBad0
    have hun' : Atil ∪ Btil = S := by rw [hAtil_Btil_un, hBe, Finset.sdiff_empty]
    obtain ⟨c, hc, C1, C2, _, _, hd, hun, h1, h2, hB1, hB2, hR⟩ :=
      lemma_2_1 hk3 hAtil_Btil_disj hun' hcov hdisjRB hnoR hnoB hAtil_noR hBtil_noR hS
    exact ⟨c, hc, C1, C2, hd, hun, h1, h2, hB1, hB2, hR⟩
  · have hBad1 : Bad.card = 1 := by omega
    obtain ⟨v0, hv0eq⟩ := Finset.card_eq_one.mp hBad1
    have hv0Bad : v0 ∈ Bad := hv0eq ▸ Finset.mem_singleton_self v0
    have hv0Rest := (Finset.mem_filter.mp hv0Bad).1
    have hv0S : v0 ∈ S := (Finset.mem_sdiff.mp hv0Rest).1
    have hv0_deg := (Finset.mem_filter.mp hv0Bad).2
    have hun' : Atil ∪ Btil = S.erase v0 := by
      rw [hAtil_Btil_un, hv0eq, Finset.sdiff_singleton_eq_erase]
    have hAtil_sub : Atil ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun' ▸ Finset.mem_union_left _ hx)
    have hBtil_sub : Btil ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun' ▸ Finset.mem_union_right _ hx)
    have hAtil_B : ∀ u ∈ Atil, ∀ v ∈ Atil, u ≠ v → B.Adj u v := fun u hu v hv hne =>
      (hcov u (hAtil_sub hu) v (hAtil_sub hv) hne).resolve_left (hAtil_noR u hu v hv)
    have hBtil_B : ∀ u ∈ Btil, ∀ v ∈ Btil, u ≠ v → B.Adj u v := fun u hu v hv hne =>
      (hcov u (hBtil_sub hu) v (hBtil_sub hv) hne).resolve_left (hBtil_noR u hu v hv)
    have hv0_notA : v0 ∉ Atil := fun h => (Finset.mem_erase.mp (hun' ▸ Finset.mem_union_left _ h)).1 rfl
    have hv0_notB : v0 ∉ Btil := fun h => (Finset.mem_erase.mp (hun' ▸ Finset.mem_union_right _ h)).1 rfl
    have hv0_degA : 2 ≤ (Atil.filter (B.Adj v0)).card :=
      hv0_deg.1.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    have hv0_degB : 2 ≤ (Btil.filter (B.Adj v0)).card :=
      hv0_deg.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    have hsum_ab : 2 * k + 1 ≤ Atil.card + Btil.card + 1 := by
      have := Finset.card_union_of_disjoint hAtil_Btil_disj
      rw [hun', Finset.card_erase_of_mem hv0S] at this; omega
    refine ⟨v0, hv0S, Atil, Btil, hAtil_Btil_disj, hun',
      clique_card_le (by omega) hnoB hAtil_B, clique_card_le (by omega) hnoB hBtil_B,
      hAtil_B, hBtil_B, fun a ha b hb => ?_⟩
    have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hAtil_Btil_disj ha (h ▸ hb)
    exact (hcov a (hAtil_sub ha) b (hBtil_sub hb) hab_ne).resolve_right (fun hB =>
      hnoB (two_clique_join_bridge_edge (by omega) hAtil_Btil_disj hAtil_B hBtil_B
        hv0_notA hv0_notB ha hb hB hv0_degA hv0_degB hsum_ab))


end Thm2Common

/- === Bundled (private) from Thm2_Extract.lean === -/

namespace Thm2Thm41B1

open SimpleGraph Finset Thm2Common HopSpanning
open scoped Classical

/- ### Part 1: Step B1 (`outcome_B_extract`) -/

private lemma walk_of_nodup_chain' {V : Type*} {F : SimpleGraph V} :
    ∀ (l : List V) (hne : l ≠ []), l.Nodup → l.IsChain F.Adj →
      ∃ p : F.Walk (l.head hne) (l.getLast hne), p.support = l
  | [], hne, _, _ => absurd rfl hne
  | [a], _, _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: t, _, hnd, hch => by
    have hab : F.Adj a b := by cases hch with | cons_cons h1 _ => exact h1
    have htch : (b :: t).IsChain F.Adj := by cases hch with | cons_cons _ h2 => exact h2
    have hnd1 := List.nodup_cons.mp hnd
    obtain ⟨p, hsup⟩ := walk_of_nodup_chain' (b :: t) (List.cons_ne_nil _ _) hnd1.2 htch
    exact ⟨Walk.cons hab p, congrArg (List.cons a) hsup⟩

private lemma path_of_nodup_chain {V : Type*} {F : SimpleGraph V}
    (l : List V) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain F.Adj) :
    ∃ p : F.Walk (l.head hne) (l.getLast hne), p.IsPath ∧ p.length + 1 = l.length := by
  obtain ⟨p, hsup⟩ := walk_of_nodup_chain' l hne hnd hch
  refine ⟨p, (Walk.isPath_def p).mpr (hsup.symm ▸ hnd), ?_⟩
  have h1 := Walk.length_support p
  rw [hsup] at h1; exact h1.symm

set_option maxHeartbeats 800000 in
/-- Reversal Claim helper (one direction): in a maximum-length `(x1, x2)`-path `p` of length `2*r - 2`
in bipartite `F` on `(X, W)`, no two indices `1 <= j < l < r` can both have `>= 2` common neighbours
with `z ∈ X \ Xin` in `Wout`, provided `3*dW - w - k - 1 >= 1` and `|N_F(z) ∩ Win| <= 1`. -/
private lemma no_two_Uz_gt0 {N k r dW : ℕ} {F : SimpleGraph (Fin N)}
    {X W : Finset (Fin N)} (hdisj : Disjoint X W)
    (hbip : ∀ u v, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X))
    (hX_card : X.card = k) (hdeg : ∀ x ∈ X, dW ≤ (W.filter (F.Adj x)).card)
    (hdW_ge_k : k ≤ dW)
    {x1 x2 : Fin N} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X)
    (hr2 : 2 ≤ r) (hrk : r < k)
    (p : F.Walk x1 x2) (hp_path : p.IsPath) (hp_len : p.length = 2 * r - 2)
    (hmax : ∀ p' : F.Walk x1 x2, p'.IsPath → p'.length ≤ 2 * r - 2)
    (hrev_arith : W.card + k + 2 ≤ 3 * dW)
    {z : Fin N} (hzX : z ∈ X)
    (hz_notin : z ∉ Finset.univ.image (fun i : Fin r => p.getVert (2 * i.val)))
    (hz_Win1 : ((Finset.univ.image (fun i : Fin (r - 1) => p.getVert (2 * i.val + 1))).filter (F.Adj z)).card ≤ 1) :
    let xv : Fin r → Fin N := fun i => p.getVert (2 * i.val)
    let Win : Finset (Fin N) := Finset.univ.image (fun i : Fin (r - 1) => p.getVert (2 * i.val + 1))
    let Wout : Finset (Fin N) := W \ Win
    ∀ j l : Fin r, 1 ≤ j.val → j.val < l.val →
      2 ≤ (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv j) w)).card →
      2 ≤ (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv l) w)).card → False := by
  intro xv Win Wout j l hj1 hjl hjU hlU
  have hdW_le_W : dW ≤ W.card := (hdeg z hzX).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hp_nd : p.support.Nodup := hp_path.support_nodup
  have hp_sup_len : p.support.length = 2 * r - 1 := by rw [Walk.length_support, hp_len]; omega
  have hget : ∀ (i : ℕ) (hi : i ≤ p.length), p.getVert i = p.support[i]'(by rw [Walk.length_support]; omega) := fun i hi => by
    rw [Walk.getVert_eq_support_getElem p hi]
  have hget_inj : ∀ a b : ℕ, a ≤ 2 * r - 2 → b ≤ 2 * r - 2 → p.getVert a = p.getVert b → a = b := by
    intro a b ha hb hab
    rw [hget a (by omega), hget b (by omega)] at hab
    exact (List.Nodup.getElem_inj_iff hp_nd).mp hab
  have hpar : ∀ i : ℕ, i ≤ 2 * r - 2 → (i % 2 = 0 → p.getVert i ∈ X) ∧ (i % 2 = 1 → p.getVert i ∈ W) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨fun _ => by rw [Walk.getVert_zero]; exact hx1, fun h => by omega⟩
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hadj : F.Adj (p.getVert i) (p.getVert (i + 1)) := by
        have hch := List.isChain_iff_getElem.mp p.isChain_adj_support i (by rw [Walk.length_support]; omega)
        rw [hget i (by omega), hget (i + 1) (by omega)]; exact hch
      rcases hbip _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h => False.elim (Finset.disjoint_left.mp hdisj h1 (hprev.2 (by omega))), fun _ => h2⟩
      · exact ⟨fun _ => h2, fun h => False.elim (Finset.disjoint_left.mp hdisj (hprev.1 (by omega)) h1)⟩
  have hWin_sub : Win ⊆ W := fun w hw => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact (hpar (2 * i.val + 1) (by omega)).2 (by omega)
  have hWin_card : Win.card = r - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by have := hget_inj _ _ (by omega) (by omega) hab; omega)),
        Finset.card_univ, Fintype.card_fin]
  have hWout_card : Wout.card = W.card - (r - 1) := by rw [Finset.card_sdiff_of_subset hWin_sub, hWin_card]
  have hWout_disj_sup : ∀ w ∈ Wout, w ∉ p.support := by
    intro w hw hws
    obtain ⟨idx, hidx, hweq⟩ := List.getElem_of_mem hws
    have hw_get : p.getVert idx = w := by rw [hget idx (by omega)]; exact hweq
    by_cases hev : idx % 2 = 0
    · exact Finset.disjoint_left.mp hdisj (hw_get ▸ (hpar idx (by omega)).1 hev) (Finset.mem_sdiff.mp hw).1
    · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨⟨idx / 2, by omega⟩, Finset.mem_univ _, by
        show p.getVert (2 * (idx / 2) + 1) = w; rw [← hw_get]; congr 1; omega⟩)
  have hz_not_sup : z ∉ p.support := by
    intro hzs
    obtain ⟨idx, hidx, hzeq⟩ := List.getElem_of_mem hzs
    have hz_get : p.getVert idx = z := by rw [hget idx (by omega)]; exact hzeq
    by_cases hev : idx % 2 = 0
    · exact hz_notin (Finset.mem_image.mpr ⟨⟨idx / 2, by omega⟩, Finset.mem_univ _, by
        show p.getVert (2 * (idx / 2)) = z; rw [← hz_get]; congr 1; omega⟩)
    · exact Finset.disjoint_left.mp hdisj hzX (hz_get ▸ (hpar idx (by omega)).2 (by omega))
  -- First show `xv (j - 1)` and `xv (l - 1)` BOTH have `<= 1` common neighbour with `z` in `Wout`!
  have hno_adj_Uz : ∀ idx : Fin r, 1 ≤ idx.val →
      2 ≤ (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv idx) w)).card →
      (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv ⟨idx.val - 1, by omega⟩) w)).card ≤ 1 := by
    intro idx hidx1 hU
    by_contra hgt; push Not at hgt
    obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv ⟨idx.val - 1, by omega⟩) w)).card)
    have hu1W : u1 ∈ Wout := (Finset.mem_filter.mp hu1).1
    have hzu1 : F.Adj z u1 := (Finset.mem_filter.mp hu1).2.1
    have hprev_u1 : F.Adj (xv ⟨idx.val - 1, by omega⟩) u1 := (Finset.mem_filter.mp hu1).2.2
    have hu2_pos : 0 < ((Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv idx) w)).erase u1).card := by
      have := Finset.pred_card_le_card_erase (a := u1) (s := Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv idx) w)); omega
    obtain ⟨u2, hu2⟩ := Finset.card_pos.mp hu2_pos
    have hu21 : u2 ≠ u1 := (Finset.mem_erase.mp hu2).1
    have hu2W : u2 ∈ Wout := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).1
    have hzu2 : F.Adj z u2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).2.1
    have hidx_u2 : F.Adj (xv idx) u2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).2.2
    -- Splice `[u1, z, u2]` in place of `p.support[2*idx - 1]` (replacing 1 vertex with 3, lengthening by 2)!
    let m := 2 * idx.val - 1
    let pref := p.support.take m
    let suff := p.support.drop (m + 1)
    let lnew := pref ++ [u1, z, u2] ++ suff
    have hpref_len : pref.length = m := by simp [pref, hp_sup_len]; omega
    have hsuff_len : suff.length = 2 * r - 1 - (m + 1) := by simp [suff, hp_sup_len]
    have hpref_ne : pref ≠ [] := by intro h; rw [h] at hpref_len; simp at hpref_len; omega
    have hsuff_ne : suff ≠ [] := by intro h; rw [h] at hsuff_len; simp at hsuff_len; omega
    have hpref_sub : ∀ x ∈ pref, x ∈ p.support := fun x hx => List.mem_of_mem_take hx
    have hsuff_sub : ∀ x ∈ suff, x ∈ p.support := fun x hx => List.mem_of_mem_drop hx
    have hps_disj : ∀ a ∈ pref, ∀ b ∈ suff, a ≠ b := by
      intro a ha b hb hab; subst hab
      obtain ⟨ia, hia, haeq⟩ := List.getElem_of_mem ha
      obtain ⟨ib, hib, hbeq⟩ := List.getElem_of_mem hb
      rw [List.getElem_take] at haeq
      rw [List.getElem_drop] at hbeq
      have := (List.Nodup.getElem_inj_iff hp_nd).mp (haeq.trans hbeq.symm); omega
    have hmid_nd : ([u1, z, u2] : List (Fin N)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨fun h => Finset.disjoint_left.mp hdisj hzX (h ▸ (Finset.mem_sdiff.mp hu1W).1), hu21.symm⟩,
        fun h => Finset.disjoint_left.mp hdisj hzX (h ▸ (Finset.mem_sdiff.mp hu2W).1)⟩
    have hmid_not_sup : ∀ a ∈ p.support, ∀ b ∈ ([u1, z, u2] : List (Fin N)), a ≠ b := by
      intro a ha b hb hab; subst hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with h | h | h
      · exact hWout_disj_sup _ (h ▸ hu1W) ha
      · exact hz_not_sup (h ▸ ha)
      · exact hWout_disj_sup _ (h ▸ hu2W) ha
    have hlnew_nd : lnew.Nodup :=
      List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hp_nd.take, hmid_nd, fun a ha b hb => hmid_not_sup a (hpref_sub a ha) b hb⟩,
        hp_nd.drop, fun a ha b hb => by
          rcases List.mem_append.mp ha with h1 | h2
          · exact hps_disj a h1 b hb
          · exact (hmid_not_sup b (hsuff_sub b hb) a h2).symm⟩
    have hpref_ch : pref.IsChain F.Adj := p.isChain_adj_support.take m
    have hsuff_ch : suff.IsChain F.Adj := p.isChain_adj_support.drop (m + 1)
    have hmid_ch : ([u1, z, u2] : List (Fin N)).IsChain F.Adj :=
      List.IsChain.cons_cons hzu1.symm (List.IsChain.cons_cons hzu2 (List.IsChain.singleton u2))
    have hpref_last : pref.getLast hpref_ne = xv ⟨idx.val - 1, by omega⟩ := by
      rw [List.getLast_eq_getElem]; simp only [pref, List.getElem_take, hpref_len]
      rw [← hget (m - 1) (by omega)]; dsimp only [xv]; congr 1; omega
    have hsuff_head : suff.head hsuff_ne = xv idx := by
      rw [List.head_eq_getElem]; simp only [suff, List.getElem_drop, Nat.add_zero]
      rw [← hget (m + 1) (by omega)]; dsimp only [xv]; congr 1; omega
    have hlnew_ch : lnew.IsChain F.Adj :=
      isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hsuff_ne
        (isChain_append_of_ne_nil hpref_ne (List.cons_ne_nil _ _) hpref_ch hmid_ch (by rw [hpref_last]; exact hprev_u1))
        hsuff_ch (by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), hsuff_head]
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hidx_u2.symm)
    have hlnew_ne : lnew ≠ [] := List.append_ne_nil_of_right_ne_nil _ hsuff_ne
    obtain ⟨pnew, hpnew_path, hpnew_len⟩ := path_of_nodup_chain lnew hlnew_ne hlnew_nd hlnew_ch
    have hhd_eq : lnew.head hlnew_ne = x1 := by
      rw [List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.head_append_of_ne_nil hpref_ne, List.head_eq_getElem]
      simp only [pref, List.getElem_take]
      rw [← hget 0 (by omega)]; exact Walk.getVert_zero p
    have hlast_eq : lnew.getLast hlnew_ne = x2 := by
      rw [List.getLast_append_of_ne_nil _ hsuff_ne, List.getLast_eq_getElem]
      simp only [suff, List.getElem_drop, hsuff_len]
      have : m + 1 + (2 * r - 1 - (m + 1) - 1) = p.length := by omega
      rw [← hget (m + 1 + (2 * r - 1 - (m + 1) - 1)) (by omega), this]; exact Walk.getVert_length p
    have hle := hmax (pnew.copy hhd_eq hlast_eq) (by rw [Walk.isPath_def, Walk.support_copy]; exact hpnew_path.support_nodup)
    rw [Walk.length_copy] at hle
    have hllen : lnew.length = 2 * r + 1 := by simp [lnew, hpref_len, hsuff_len]; omega
    omega
  -- Now `xv (j - 1)` and `xv (l - 1)` BOTH have `<= 1` common neighbour with `z` in `Wout`,
  -- so each has `>= dW - (r - 1) - 1` neighbours in `Wout \ N_F(z)` (size `<= W.card - (r - 1) - (dW - 1)`)!
  let j0 : Fin r := ⟨j.val - 1, by omega⟩
  let l0 : Fin r := ⟨l.val - 1, by omega⟩
  have hj0_le : (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv j0) w)).card ≤ 1 := hno_adj_Uz j hj1 hjU
  have hl0_le : (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv l0) w)).card ≤ 1 := hno_adj_Uz l (by omega) hlU
  let Wout_noZ : Finset (Fin N) := Wout.filter (fun w => ¬ F.Adj z w)
  have hWout_noZ_le : Wout_noZ.card ≤ W.card - (r - 1) - (dW - 1) := by
    have hz_Wout : dW - 1 ≤ (Wout.filter (F.Adj z)).card := by
      have hsub : W.filter (F.Adj z) ⊆ Wout.filter (F.Adj z) ∪ Win.filter (F.Adj z) := by
        intro w hw; by_cases hwW : w ∈ Win
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwW, (Finset.mem_filter.mp hw).2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hwW⟩, (Finset.mem_filter.mp hw).2⟩)
      have h1 := hdeg z hzX
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      change (Win.filter (F.Adj z)).card ≤ 1 at hz_Win1
      omega
    have hdisj_z : Disjoint Wout_noZ (Wout.filter (F.Adj z)) :=
      Finset.disjoint_left.mpr (fun w h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    have hun_z : Wout_noZ ∪ Wout.filter (F.Adj z) = Wout := by
      ext w; simp only [Wout_noZ, Finset.mem_union, Finset.mem_filter]; tauto
    have hsum_z := Finset.card_union_of_disjoint hdisj_z
    rw [hun_z, hWout_card] at hsum_z; omega
  have hdeg_noZ : ∀ idx : Fin r, (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv idx) w)).card ≤ 1 →
      dW - (r - 1) - 1 ≤ (Wout_noZ.filter (F.Adj (xv idx))).card := by
    intro idx hle1
    have hsub : W.filter (F.Adj (xv idx)) ⊆ Wout_noZ.filter (F.Adj (xv idx)) ∪ Win ∪
        Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv idx) w) := by
      intro w hw
      have ⟨hwW, hadj⟩ := Finset.mem_filter.mp hw
      by_cases hwWin : w ∈ Win
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwWin)
      · have hwO : w ∈ Wout := Finset.mem_sdiff.mpr ⟨hwW, hwWin⟩
        by_cases hzw : F.Adj z w
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwO, hzw, hadj⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwO, hzw⟩, hadj⟩))
    have h1 := hdeg (xv idx) ((hpar (2 * idx.val) (by omega)).1 (by omega))
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le (Wout_noZ.filter (F.Adj (xv idx))) Win
    omega
  have hu0_pos : 0 < (Wout_noZ.filter (F.Adj (xv j0)) ∩ Wout_noZ.filter (F.Adj (xv l0))).card := by
    have h1 := hdeg_noZ j0 hj0_le
    have h2 := hdeg_noZ l0 hl0_le
    have hu := Finset.card_union_add_card_inter (Wout_noZ.filter (F.Adj (xv j0))) (Wout_noZ.filter (F.Adj (xv l0)))
    have hsub : Wout_noZ.filter (F.Adj (xv j0)) ∪ Wout_noZ.filter (F.Adj (xv l0)) ⊆ Wout_noZ :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hu0_pos
  have hu0O : u0 ∈ Wout := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hu0).1).1).1
  have hu0_notZ : ¬ F.Adj z u0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hu0).1).1).2
  have hj0_u0 : F.Adj (xv j0) u0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu0).1).2
  have hl0_u0 : F.Adj (xv l0) u0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu0).2).2
  -- Pick distinct `u1 ∈ N_F(z) ∩ N_F(xv j) ∩ Wout` and `u2 ∈ N_F(z) ∩ N_F(xv l) ∩ Wout` (both automatically `≠ u0` since `F.Adj z u1, F.Adj z u2`!)
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv j) w)).card)
  have hu1O : u1 ∈ Wout := (Finset.mem_filter.mp hu1).1
  have hzu1 : F.Adj z u1 := (Finset.mem_filter.mp hu1).2.1
  have hj_u1 : F.Adj (xv j) u1 := (Finset.mem_filter.mp hu1).2.2
  have hu2_pos : 0 < ((Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv l) w)).erase u1).card := by
    have := Finset.pred_card_le_card_erase (a := u1) (s := Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv l) w)); omega
  obtain ⟨u2, hu2⟩ := Finset.card_pos.mp hu2_pos
  have hu21 : u2 ≠ u1 := (Finset.mem_erase.mp hu2).1
  have hu2O : u2 ∈ Wout := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).1
  have hzu2 : F.Adj z u2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).2.1
  have hl_u2 : F.Adj (xv l) u2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).2.2
  have hu01 : u0 ≠ u1 := fun h => hu0_notZ (h ▸ hzu1)
  have hu02 : u0 ≠ u2 := fun h => hu0_notZ (h ▸ hzu2)
  -- Reversal splice:
  -- `pref := take (2*j - 1)` (ends at `xv (j - 1) = p.support[2*j - 2]`)
  -- `mid  := (drop (2*j) (take (2*l - 1))).reverse` (starts at `xv (l - 1) = p.support[2*l - 2]`, ends at `xv j = p.support[2*j]`)
  -- `suff := drop (2*l)` (starts at `xv l = p.support[2*l]`)
  -- `lnew := pref ++ [u0] ++ mid ++ [u1, z, u2] ++ suff`
  -- Length: `(2*j - 1) + 1 + (2*l - 1 - 2*j) + 3 + (2*r - 1 - 2*l) = 2*r + 1` (lengthens by 2)!
  let a := 2 * j.val - 1
  let b := 2 * l.val - 1
  let pref := p.support.take a
  let mid0 := (p.support.take b).drop (a + 1)
  let mid := mid0.reverse
  let suff := p.support.drop (b + 1)
  have hpref_len : pref.length = a := by simp [pref, hp_sup_len]; omega
  have hmid0_len : mid0.length = b - (a + 1) := by simp [mid0, hp_sup_len]; omega
  have hmid_len : mid.length = b - (a + 1) := by simp [mid, hmid0_len]
  have hsuff_len : suff.length = 2 * r - 1 - (b + 1) := by simp [suff, hp_sup_len]
  have hpref_ne : pref ≠ [] := by intro h; rw [h] at hpref_len; simp at hpref_len; omega
  have hmid0_ne : mid0 ≠ [] := by intro h; rw [h] at hmid0_len; simp at hmid0_len; omega
  have hmid_ne : mid ≠ [] := by simp [mid, hmid0_ne]
  have hsuff_ne : suff ≠ [] := by intro h; rw [h] at hsuff_len; simp at hsuff_len; omega
  -- Helper: getElem for `pref, mid0, suff` inside `p.support` (disjoint index intervals `[0, a), [a+1, b), [b+1, 2r-1)`!)
  have hpref_idx : ∀ x ∈ pref, ∃ (i : ℕ) (hi : i < p.support.length), i < a ∧ p.support[i]'hi = x := by
    intro x hx; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
    rw [List.getElem_take] at heq; exact ⟨i, by omega, by omega, heq⟩
  have hmid0_idx : ∀ x ∈ mid0, ∃ (i : ℕ) (hi : i < p.support.length), a + 1 ≤ i ∧ i < b ∧ p.support[i]'hi = x := by
    intro x hx; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop, List.getElem_take] at heq; exact ⟨a + 1 + i, by omega, by omega, by omega, heq⟩
  have hsuff_idx : ∀ x ∈ suff, ∃ (i : ℕ) (hi : i < p.support.length), b + 1 ≤ i ∧ p.support[i]'hi = x := by
    intro x hx; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop] at heq; exact ⟨b + 1 + i, by omega, by omega, heq⟩
  have hsup_mem_all : ∀ x, (x ∈ pref ∨ x ∈ mid ∨ x ∈ suff) → x ∈ p.support := by
    intro x hx; rcases hx with h1 | h2 | h3
    · exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_reverse.mp h2))
    · exact List.mem_of_mem_drop h3
  have hpm_disj : ∀ x ∈ pref, ∀ y ∈ mid, x ≠ y := by
    intro x hx y hy hxy; subst hxy
    obtain ⟨ix, hix_len, hix, hxeq⟩ := hpref_idx x hx
    obtain ⟨iy, hiy_len, hiy1, hiy2, hyeq⟩ := hmid0_idx x (List.mem_reverse.mp hy)
    have := (List.Nodup.getElem_inj_iff hp_nd).mp (hxeq.trans hyeq.symm); omega
  have hps_disj : ∀ x ∈ pref, ∀ y ∈ suff, x ≠ y := by
    intro x hx y hy hxy; subst hxy
    obtain ⟨ix, hix_len, hix, hxeq⟩ := hpref_idx x hx
    obtain ⟨iy, hiy_len, hiy1, hyeq⟩ := hsuff_idx x hy
    have := (List.Nodup.getElem_inj_iff hp_nd).mp (hxeq.trans hyeq.symm); omega
  have hms_disj : ∀ x ∈ mid, ∀ y ∈ suff, x ≠ y := by
    intro x hx y hy hxy; subst hxy
    obtain ⟨ix, hix_len, hix1, hix2, hxeq⟩ := hmid0_idx x (List.mem_reverse.mp hx)
    obtain ⟨iy, hiy_len, hiy1, hyeq⟩ := hsuff_idx x hy
    have := (List.Nodup.getElem_inj_iff hp_nd).mp (hxeq.trans hyeq.symm); omega
  have hnew_not_sup : ∀ x ∈ p.support, ∀ y ∈ ([u0, u1, z, u2] : List (Fin N)), x ≠ y := by
    intro x hx y hy hxy; subst hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h
    · exact hWout_disj_sup _ (h ▸ hu0O) hx
    · exact hWout_disj_sup _ (h ▸ hu1O) hx
    · exact hz_not_sup (h ▸ hx)
    · exact hWout_disj_sup _ (h ▸ hu2O) hx
  have hmid_ch : mid.IsChain F.Adj := by
    have h0 : mid0.IsChain F.Adj := (p.isChain_adj_support.take b).drop (a + 1)
    have hrev : ∀ (ll : List (Fin N)), ll.IsChain F.Adj → ll.reverse.IsChain F.Adj := by
      intro ll hll; induction ll with
      | nil => simp
      | cons c t ih =>
        cases t with
        | nil => simp
        | cons d s =>
          have hcd : F.Adj c d := by cases hll with | cons_cons h1 _ => exact h1
          have ht : (d :: s).IsChain F.Adj := by cases hll with | cons_cons _ h2 => exact h2
          rw [List.reverse_cons]
          refine isChain_append_of_ne_nil (by simp) (List.cons_ne_nil _ _) (ih ht) (List.IsChain.singleton c) ?_
          simp [hcd.symm]
    exact hrev mid0 h0
  let lnew := pref ++ [u0] ++ mid ++ [u1, z, u2] ++ suff
  have h123_nd : ([u1, z, u2] : List (Fin N)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun h => Finset.disjoint_left.mp hdisj hzX (h ▸ (Finset.mem_sdiff.mp hu1O).1), hu21.symm⟩,
      fun h => Finset.disjoint_left.mp hdisj hzX (h ▸ (Finset.mem_sdiff.mp hu2O).1)⟩
  have hu0_not123 : ∀ y ∈ ([u1, z, u2] : List (Fin N)), u0 ≠ y := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hu01
    · exact fun h => Finset.disjoint_left.mp hdisj hzX (h ▸ (Finset.mem_sdiff.mp hu0O).1)
    · exact hu02
  have hlnew_nd : lnew.Nodup := by
    have hnd1 : (pref ++ [u0]).Nodup := List.nodup_append.mpr ⟨hp_nd.take, List.nodup_singleton u0,
      fun x hx y hy => (List.mem_singleton.mp hy) ▸ hnew_not_sup x (hsup_mem_all x (Or.inl hx)) u0 (by simp)⟩
    have hnd2 : (pref ++ [u0] ++ mid).Nodup := List.nodup_append.mpr ⟨hnd1, List.nodup_reverse.mpr hp_nd.take.drop,
      fun x hx y hy => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hpm_disj x h1 y hy
        · exact (List.mem_singleton.mp h2) ▸ (hnew_not_sup y (hsup_mem_all y (Or.inr (Or.inl hy))) u0 (by simp)).symm⟩
    have hnd3 : (pref ++ [u0] ++ mid ++ [u1, z, u2]).Nodup := List.nodup_append.mpr ⟨hnd2, h123_nd,
      fun x hx y hy => by
        have hy4 : y ∈ ([u0, u1, z, u2] : List (Fin N)) := List.mem_cons_of_mem u0 hy
        rcases List.mem_append.mp hx with h1 | hM
        · rcases List.mem_append.mp h1 with hP | hU0
          · exact hnew_not_sup x (hsup_mem_all x (Or.inl hP)) y hy4
          · exact (List.mem_singleton.mp hU0) ▸ hu0_not123 y hy
        · exact hnew_not_sup x (hsup_mem_all x (Or.inr (Or.inl hM))) y hy4⟩
    exact List.nodup_append.mpr ⟨hnd3, hp_nd.drop, fun x hx y hy => by
      rcases List.mem_append.mp hx with h1 | h123
      · rcases List.mem_append.mp h1 with h2 | hM
        · rcases List.mem_append.mp h2 with hP | hU0
          · exact hps_disj x hP y hy
          · exact (List.mem_singleton.mp hU0) ▸ (hnew_not_sup y (hsup_mem_all y (Or.inr (Or.inr hy))) u0 (by simp)).symm
        · exact hms_disj x hM y hy
      · exact (hnew_not_sup y (hsup_mem_all y (Or.inr (Or.inr hy))) x (by simp [List.mem_cons] at h123 ⊢; tauto)).symm⟩
  -- Endpoints of `pref, mid, suff`!
  have hpref_last : pref.getLast hpref_ne = xv j0 := by
    rw [List.getLast_eq_getElem]; simp only [pref, List.getElem_take, hpref_len]
    rw [← hget (a - 1) (by omega)]; dsimp only [xv, j0]; congr 1; omega
  have hmid_hd : mid.head hmid_ne = xv l0 := by
    rw [List.head_reverse, List.getLast_eq_getElem]; simp only [mid0, List.getElem_drop, List.getElem_take, hmid0_len]
    rw [← hget (a + 1 + (b - (a + 1) - 1)) (by omega)]; dsimp only [xv, l0]; congr 1; omega
  have hmid_last : mid.getLast hmid_ne = xv j := by
    rw [List.getLast_reverse, List.head_eq_getElem]; simp only [mid0, List.getElem_drop, List.getElem_take, Nat.add_zero]
    rw [← hget (a + 1) (by omega)]; dsimp only [xv]; congr 1; omega
  have hsuff_hd : suff.head hsuff_ne = xv l := by
    rw [List.head_eq_getElem]; simp only [suff, List.getElem_drop, Nat.add_zero]
    rw [← hget (b + 1) (by omega)]; dsimp only [xv]; congr 1; omega
  have hch1 : (pref ++ [u0]).IsChain F.Adj :=
    isChain_append_of_ne_nil hpref_ne (List.cons_ne_nil _ _) (p.isChain_adj_support.take a)
      (List.IsChain.singleton u0) (by rw [hpref_last]; exact hj0_u0)
  have hch2 : (pref ++ [u0] ++ mid).IsChain F.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hmid_ne
      hch1 hmid_ch (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, hmid_hd]; exact hl0_u0.symm)
  have hch3 : (pref ++ [u0] ++ mid ++ [u1, z, u2]).IsChain F.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hmid_ne) (List.cons_ne_nil _ _)
      hch2 (List.IsChain.cons_cons hzu1.symm (List.IsChain.cons_cons hzu2 (List.IsChain.singleton u2)))
      (by rw [List.getLast_append_of_ne_nil _ hmid_ne, hmid_last]; exact hj_u1)
  have hlnew_ch : lnew.IsChain F.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hsuff_ne
      hch3 (p.isChain_adj_support.drop (b + 1)) (by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), hsuff_hd]
        simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hl_u2.symm)
  have hlnew_ne : lnew ≠ [] := List.append_ne_nil_of_right_ne_nil _ hsuff_ne
  obtain ⟨pnew, hpnew_path, hpnew_len⟩ := path_of_nodup_chain lnew hlnew_ne hlnew_nd hlnew_ch
  have hhd_eq : lnew.head hlnew_ne = x1 := by
    rw [List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hmid_ne),
        List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.head_append_of_ne_nil hpref_ne, List.head_eq_getElem]
    simp only [pref, List.getElem_take]
    rw [← hget 0 (by omega)]; exact Walk.getVert_zero p
  have hlast_eq : lnew.getLast hlnew_ne = x2 := by
    rw [List.getLast_append_of_ne_nil _ hsuff_ne, List.getLast_eq_getElem]
    simp only [suff, List.getElem_drop, hsuff_len]
    have : b + 1 + (2 * r - 1 - (b + 1) - 1) = p.length := by omega
    rw [← hget (b + 1 + (2 * r - 1 - (b + 1) - 1)) (by omega), this]; exact Walk.getVert_length p
  have hle := hmax (pnew.copy hhd_eq hlast_eq) (by rw [Walk.isPath_def, Walk.support_copy]; exact hpnew_path.support_nodup)
  rw [Walk.length_copy] at hle
  have hllen : lnew.length = 2 * r + 1 := by simp [lnew, hpref_len, hmid_len, hsuff_len]; omega
  omega

/-- Output package of Step B1 (`outcome_B_extract`): tight partition `W = A ⊔ B` with
`z0 ∈ X1 ⊆ M1`, `y0, ygood ∈ X2 ⊆ M2` and both bonus invariants! -/
private structure StepB1Result {N : ℕ} (R B : SimpleGraph (Fin N)) (W X M : Finset (Fin N)) (k dW g h : ℕ) where
  z0 : Fin N
  y0 : Fin N
  ygood : Fin N
  A : Finset (Fin N)
  Bset : Finset (Fin N)
  eA : ℕ
  X1 : Finset (Fin N)
  X2 : Finset (Fin N)
  hz0X : z0 ∈ X
  hy0X : y0 ∈ X
  hygX : ygood ∈ X
  hA_eq : A = W.filter (R.Adj z0)
  hB_eq : Bset = W \ A
  heA_eq : A.card = dW + eA
  heA_le : eA ≤ g + 2
  hX1_sub : X1 ⊆ X
  hX2_sub : X2 ⊆ X
  hz0_X1 : z0 ∈ X1
  hy0_X2 : y0 ∈ X2
  hyg_X2 : ygood ∈ X2
  hyg_ne : 2 ≤ X2.card → ygood ≠ y0
  hy0_A2 : (A.filter (R.Adj y0)).card ≤ 2
  hyg_A2 : (A.filter (R.Adj ygood)).card ≤ 2
  hX1_M1 : ∀ x ∈ X1, (Bset.filter (R.Adj x)).card ≤ g + 4 - eA ∧ A.card - (g + 4) ≤ (A.filter (R.Adj x)).card
  hX2_M2 : ∀ y ∈ X2, (A.filter (R.Adj y)).card ≤ min (g + 4) (max 3 (2 + h + eA)) ∧
                     (Bset.filter (B.Adj y)).card ≤ g + 3 - eA
  hsum_ge : k - 2 ≤ X1.card + X2.card
  hbonus1 : k - 1 ≤ X1.card + X2.card ∨ 3 ≤ X2.card
  hbonus2 : 2 ≤ X2.card ∨ ∀ x ∈ X1, (Bset.filter (R.Adj x)).card ≤ g + 3 - eA

set_option maxHeartbeats 1600000 in
/-- Step B1: from a failed `X`-spanning `(x1, x2)`-path in `R[X, W]`, extract `StepB1Result`. -/
private lemma outcome_B_extract {N k dW g h : ℕ} (hk13 : 13 ≤ k) (hh1 : h ≤ 1)
    {R B G : SimpleGraph (Fin N)} {W X M : Finset (Fin N)}
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hdisjRB : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v))
    (hdisjWM : Disjoint W M) (hXM : X ⊆ M) (hX_card : X.card = k)
    (hg_eq : W.card = 2 * dW + g) (hg1 : 1 ≤ g)
    (hX_Rdeg : ∀ x ∈ X, dW ≤ (W.filter (R.Adj x)).card)
    (hhop_s2 : W.card - (k - 2) < (dW - 2) + 2 * (dW - (k - 2)))
    (hhop_sk2 : W.card - (k - 2) < (dW - (k - 2)) + (k - 2) * (dW - (k - 2)))
    (hrev_arith : W.card + k + 2 ≤ 3 * dW)
    {x1 x2 : Fin N} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hx12 : x1 ≠ x2)
    (hno_span : ¬ ∃ l : List (Fin N), l.length = 2 * k - 1 ∧ l.Nodup ∧
      (∀ v ∈ l, v ∈ X ∪ W) ∧ l.IsChain R.Adj ∧ ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2) :
    Nonempty (StepB1Result R B W X M k dW g h) := by
  have hdisj : Disjoint X W := hdisjWM.symm.mono_left hXM
  have hdW_le_W : dW ≤ W.card := (hX_Rdeg x1 hx1).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hdW_ge_k : k ≤ dW := by omega
  -- Helper: build `M1`/`M2` membership proofs cleanly!
  have hM1_of_common : ∀ (z0 y : Fin N) (hz0 : z0 ∈ X) (hy : y ∈ X) (x : Fin N) (hx : x ∈ X),
      let A := W.filter (R.Adj z0)
      let Bset := W \ A
      let eA := A.card - dW
      (A.filter (R.Adj y)).card ≤ 2 →
      (W.filter (fun w => R.Adj x w ∧ R.Adj y w)).card ≤ 2 →
      (Bset.filter (R.Adj x)).card ≤ g + 4 - eA ∧ A.card - (g + 4) ≤ (A.filter (R.Adj x)).card := by
    intro z0 y hz0 hy x hx A Bset eA hyA2 hxy2
    have hA_ge : dW ≤ A.card := hX_Rdeg z0 hz0
    have hA_le_W : A.card ≤ W.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hB_card : Bset.card = W.card - A.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    -- `Bset.filter (R.Adj y)` has size `>= dW - 2`, so `|Bset \ N_R(y)| <= Bset.card - (dW - 2) = g + 2 - eA`!
    have hyB_ge : dW - 2 ≤ (Bset.filter (R.Adj y)).card := by
      have hsub : W.filter (R.Adj y) ⊆ A.filter (R.Adj y) ∪ Bset.filter (R.Adj y) := by
        intro w hw; by_cases hA : w ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp hw).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hA⟩, (Finset.mem_filter.mp hw).2⟩)
      have h1 := hX_Rdeg y hy
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hyB_le_B : (Bset.filter (R.Adj y)).card ≤ Bset.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hxB_le : (Bset.filter (R.Adj x)).card ≤ g + 4 - eA := by
      have hsub : Bset.filter (R.Adj x) ⊆ (Bset \ Bset.filter (R.Adj y)) ∪ W.filter (fun w => R.Adj x w ∧ R.Adj y w) := by
        intro w hw
        have ⟨hwB, hRxw⟩ := Finset.mem_filter.mp hw
        by_cases hRyw : R.Adj y w
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hwB).1, hRxw, hRyw⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwB, fun h => hRyw (Finset.mem_filter.mp h).2⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at h1
      dsimp only [eA]; omega
    have hxA_ge : A.card - (g + 4) ≤ (A.filter (R.Adj x)).card := by
      have hsub : W.filter (R.Adj x) ⊆ A.filter (R.Adj x) ∪ Bset.filter (R.Adj x) := by
        intro w hw; by_cases hA : w ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp hw).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hA⟩, (Finset.mem_filter.mp hw).2⟩)
      have h1 := hX_Rdeg x hx
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      dsimp only [eA] at hxB_le; omega
    exact ⟨hxB_le, hxA_ge⟩
  have hM2_of_A3 : ∀ (z0 y : Fin N) (hz0 : z0 ∈ X) (hy : y ∈ X),
      let A := W.filter (R.Adj z0)
      let Bset := W \ A
      let eA := A.card - dW
      (A.filter (R.Adj y)).card ≤ 3 →
      (A.filter (R.Adj y)).card ≤ min (g + 4) (max 3 (2 + h + eA)) ∧
      (Bset.filter (B.Adj y)).card ≤ g + 3 - eA := by
    intro z0 y hz0 hy A Bset eA hyA3
    have hA_ge : dW ≤ A.card := hX_Rdeg z0 hz0
    have hB_card : Bset.card = W.card - A.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hyB_R : dW - 3 ≤ (Bset.filter (R.Adj y)).card := by
      have hsub : W.filter (R.Adj y) ⊆ A.filter (R.Adj y) ∪ Bset.filter (R.Adj y) := by
        intro w hw; by_cases hA : w ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp hw).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hA⟩, (Finset.mem_filter.mp hw).2⟩)
      have h1 := hX_Rdeg y hy
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hyB_B : (Bset.filter (B.Adj y)).card ≤ g + 3 - eA := by
      have hdisj_rb : Disjoint (Bset.filter (R.Adj y)) (Bset.filter (B.Adj y)) :=
        Finset.disjoint_left.mpr (fun w h1 h2 => hdisjRB y w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩)
      have hsub : Bset.filter (R.Adj y) ∪ Bset.filter (B.Adj y) ⊆ Bset :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h1 := (Finset.card_union_of_disjoint hdisj_rb).symm.trans_le (Finset.card_le_card hsub)
      omega
    exact ⟨by omega, hyB_B⟩
  have heA_bound : ∀ (z0 y0 : Fin N) (hz0 : z0 ∈ X) (hy0 : y0 ∈ X),
      ((W.filter (R.Adj z0)).filter (R.Adj y0)).card ≤ 2 → (W.filter (R.Adj z0)).card - dW ≤ g + 2 := by
    intro z0 y0 hz0 hy0 hy02
    let A := W.filter (R.Adj z0)
    have hA_ge : dW ≤ A.card := hX_Rdeg z0 hz0
    have hA_le_W : A.card ≤ W.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hsub : W.filter (R.Adj y0) ⊆ A.filter (R.Adj y0) ∪ (W \ A) := by
      intro w hw; by_cases hA : w ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp hw).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hA⟩)
    have h1 := hX_Rdeg y0 hy0
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at h2
    dsimp only [A] at *
    omega
  have hself_B0 : ∀ z0 : Fin N, ((W \ W.filter (R.Adj z0)).filter (R.Adj z0)).card = 0 := fun z0 =>
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun w hw hR =>
      (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hR⟩)))
  -- Define bipartite graph `F` on `X, W`!
  let F : SimpleGraph (Fin N) :=
    { Adj := fun a b => ((a ∈ X ∧ b ∈ W) ∨ (a ∈ W ∧ b ∈ X)) ∧ R.Adj a b
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩), h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h⟩ => R.loopless.irrefl _ h⟩ }
  have hF_bip : ∀ u v, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X) := fun _ _ h => h.1
  have hF_deg : ∀ x ∈ X, dW ≤ (W.filter (F.Adj x)).card := by
    intro x hx
    have heq : W.filter (F.Adj x) = W.filter (R.Adj x) := by
      ext w; simp only [Finset.mem_filter, F]
      exact ⟨fun ⟨hw, _, hR⟩ => ⟨hw, hR⟩, fun ⟨hw, hR⟩ => ⟨hw, Or.inl ⟨hx, hw⟩, hR⟩⟩
    rw [heq]; exact hX_Rdeg x hx
  -- Branch 0: NO `x1`-`x2` path in `F`!
  by_cases hex_path : ∃ p : F.Walk x1 x2, p.IsPath
  swap
  · -- Disconnected: `C1 := {x ∈ X : F.Reachable x1 x}`, `C2 := X \ C1`!
    let C1 : Finset (Fin N) := X.filter (fun x => F.Reachable x1 x)
    let C2 : Finset (Fin N) := X \ C1
    have hx1_C1 : x1 ∈ C1 := Finset.mem_filter.mpr ⟨hx1, Reachable.refl x1⟩
    have hx2_C2 : x2 ∈ C2 := Finset.mem_sdiff.mpr ⟨hx2, fun h => by
      obtain ⟨w⟩ := (Finset.mem_filter.mp h).2
      exact hex_path ⟨w.toPath, w.toPath.isPath⟩⟩
    let W1 : Finset (Fin N) := W.filter (fun w => F.Reachable x1 w)
    have hdisj_C12 : Disjoint C1 C2 := Finset.disjoint_sdiff
    have hC12_un : C1 ∪ C2 = X := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    let A := W.filter (R.Adj x1)
    let Bset := W \ A
    have hA_W1 : A ⊆ W1 := fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
      Adj.reachable ⟨Or.inl ⟨hx1, (Finset.mem_filter.mp hw).1⟩, (Finset.mem_filter.mp hw).2⟩⟩
    have hW1_le : W1.card ≤ W.card - dW := by
      have hdisj_W12 : Disjoint W1 (W.filter (R.Adj x2)) := by
        refine Finset.disjoint_left.mpr (fun w h1 h2 => ?_)
        have hr1 : F.Reachable x1 w := (Finset.mem_filter.mp h1).2
        have hr2 : F.Reachable w x2 := Adj.reachable ⟨Or.inr ⟨(Finset.mem_filter.mp h2).1, hx2⟩, (Finset.mem_filter.mp h2).2.symm⟩
        exact (Finset.mem_sdiff.mp hx2_C2).2 (Finset.mem_filter.mpr ⟨hx2, hr1.trans hr2⟩)
      have hsub : W1 ∪ W.filter (R.Adj x2) ⊆ W := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h1 := (Finset.card_union_of_disjoint hdisj_W12).symm.trans_le (Finset.card_le_card hsub)
      have h2 := hX_Rdeg x2 hx2; omega
    have hC2_noA : ∀ y ∈ C2, (A.filter (R.Adj y)).card = 0 := by
      intro y hy
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun w hw hRyw => ?_))
      have hr1 : F.Reachable x1 w := (Finset.mem_filter.mp (hA_W1 hw)).2
      have hr2 : F.Reachable w y := Adj.reachable ⟨Or.inr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_sdiff.mp hy).1⟩, hRyw.symm⟩
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hr1.trans hr2⟩)
    have hC1_B : ∀ x ∈ C1, (Bset.filter (R.Adj x)).card ≤ g - (A.card - dW) := by
      intro x hx
      have hsub : Bset.filter (R.Adj x) ⊆ W1 \ A := by
        intro w hw
        have ⟨hwB, hRxw⟩ := Finset.mem_filter.mp hw
        have hr1 : F.Reachable x1 x := (Finset.mem_filter.mp hx).2
        have hr2 : F.Reachable x w := Adj.reachable ⟨Or.inl ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_sdiff.mp hwB).1⟩, hRxw⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hwB).1, hr1.trans hr2⟩, (Finset.mem_sdiff.mp hwB).2⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hA_W1] at h1
      have hA_ge : dW ≤ A.card := hX_Rdeg x1 hx1
      have hA_le_W1 : A.card ≤ W1.card := Finset.card_le_card hA_W1
      omega
    -- Pick `ygood ∈ C2` (`≠ x2` if `2 ≤ C2.card`, else `x2`)!
    have hex_yg : ∃ yg ∈ C2, (2 ≤ C2.card → yg ≠ x2) := by
      by_cases h2 : 2 ≤ C2.card
      · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx2_C2]; omega : 0 < (C2.erase x2).card)
        exact ⟨y, Finset.mem_of_mem_erase hy, fun _ => (Finset.mem_erase.mp hy).1⟩
      · exact ⟨x2, hx2_C2, fun h => absurd h h2⟩
    obtain ⟨yg, hygC2, hyg_ne⟩ := hex_yg
    have hA_ge : dW ≤ A.card := hX_Rdeg x1 hx1
    have hC12_sum : C1.card + C2.card = k := by rw [← Finset.card_union_of_disjoint hdisj_C12, hC12_un, hX_card]
    refine ⟨{
      z0 := x1, y0 := x2, ygood := yg, A := A, Bset := Bset, eA := A.card - dW,
      X1 := C1, X2 := C2, hz0X := hx1, hy0X := hx2, hygX := Finset.sdiff_subset hygC2,
      hA_eq := rfl, hB_eq := rfl, heA_eq := by omega,
      heA_le := heA_bound x1 x2 hx1 hx2 (by rw [hC2_noA x2 hx2_C2]; omega),
      hX1_sub := Finset.filter_subset _ _, hX2_sub := Finset.sdiff_subset,
      hz0_X1 := hx1_C1, hy0_X2 := hx2_C2, hyg_X2 := hygC2, hyg_ne := hyg_ne,
      hy0_A2 := by rw [hC2_noA x2 hx2_C2]; omega,
      hyg_A2 := by rw [hC2_noA yg hygC2]; omega,
      hX1_M1 := fun x hx => by
        have h1 := hC1_B x hx
        have hA_le_W1 : A.card ≤ W1.card := Finset.card_le_card hA_W1
        have hsub : W.filter (R.Adj x) ⊆ A.filter (R.Adj x) ∪ Bset.filter (R.Adj x) := by
          intro w hw; by_cases hA : w ∈ A
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp hw).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hA⟩, (Finset.mem_filter.mp hw).2⟩)
        have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h3 := hX_Rdeg x (Finset.filter_subset _ _ hx)
        exact ⟨by omega, by omega⟩,
      hX2_M2 := fun y hy => hM2_of_A3 x1 y hx1 (Finset.sdiff_subset hy) (by rw [hC2_noA y hy]; omega),
      hsum_ge := by omega,
      hbonus1 := Or.inl (by omega),
      hbonus2 := Or.inr (fun x hx => by have := hC1_B x hx; omega)
    }⟩
  -- Branch 1: `x1` and `x2` ARE connected in `F`; pick a maximum-length simple `x1`-`x2` path `p`!
  have hlen_le : ∀ (q : F.Walk x1 x2), q.IsPath → q.length ≤ 2 * k - 4 := by
    intro q hq
    -- First show `q.length ≤ 2 * k - 2` (at most `k` even-index vertices in `X`), and `≠ 2 * k - 2` by `hno_span`!
    have hq_even : q.length % 2 = 0 := by
      have hpar_q : ∀ i : ℕ, i ≤ q.length → (i % 2 = 0 → q.getVert i ∈ X) ∧ (i % 2 = 1 → q.getVert i ∈ W) := by
        intro i; induction i with
        | zero => intro _; exact ⟨fun _ => by rw [Walk.getVert_zero]; exact hx1, fun h => by omega⟩
        | succ i ih =>
          intro hi; have hp := ih (by omega)
          have hadj : F.Adj (q.getVert i) (q.getVert (i + 1)) := by
            have hch := List.isChain_iff_getElem.mp q.isChain_adj_support i (by rw [Walk.length_support]; omega)
            rw [Walk.getVert_eq_support_getElem q (by omega), Walk.getVert_eq_support_getElem q (by omega)]; exact hch
          rcases hF_bip _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨fun h => False.elim (Finset.disjoint_left.mp hdisj h1 (hp.2 (by omega))), fun _ => h2⟩
          · exact ⟨fun _ => h2, fun h => False.elim (Finset.disjoint_left.mp hdisj (hp.1 (by omega)) h1)⟩
      by_contra hodd
      exact Finset.disjoint_left.mp hdisj hx2 (Walk.getVert_length q ▸ (hpar_q q.length le_rfl).2 (by omega))
    have hq_le2 : q.length ≤ 2 * (k - 1) := by
      let ev : Fin (q.length / 2 + 1) → Fin N := fun i => q.getVert (2 * i.val)
      have hev_inj : Function.Injective ev := fun a b hab => by
        dsimp only [ev] at hab
        rw [Walk.getVert_eq_support_getElem q (by omega), Walk.getVert_eq_support_getElem q (by omega)] at hab
        have := (List.Nodup.getElem_inj_iff hq.support_nodup).mp hab; exact Fin.ext (by omega)
      have hpar_q : ∀ i : ℕ, i ≤ q.length → (i % 2 = 0 → q.getVert i ∈ X) ∧ (i % 2 = 1 → q.getVert i ∈ W) := by
        intro i; induction i with
        | zero => intro _; exact ⟨fun _ => by rw [Walk.getVert_zero]; exact hx1, fun h => by omega⟩
        | succ i ih =>
          intro hi; have hp := ih (by omega)
          have hadj : F.Adj (q.getVert i) (q.getVert (i + 1)) := by
            have hch := List.isChain_iff_getElem.mp q.isChain_adj_support i (by rw [Walk.length_support]; omega)
            rw [Walk.getVert_eq_support_getElem q (by omega), Walk.getVert_eq_support_getElem q (by omega)]; exact hch
          rcases hF_bip _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨fun h => False.elim (Finset.disjoint_left.mp hdisj h1 (hp.2 (by omega))), fun _ => h2⟩
          · exact ⟨fun _ => h2, fun h => False.elim (Finset.disjoint_left.mp hdisj (hp.1 (by omega)) h1)⟩
      have hsub : Finset.univ.image ev ⊆ X := fun v hv => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (hpar_q (2 * i.val) (by omega)).1 (by omega)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hev_inj, Finset.card_univ, Fintype.card_fin, hX_card] at h1
      omega
    by_contra hgt
    have hq_eq : q.length = 2 * k - 2 := by omega
    apply hno_span
    refine ⟨q.support, by rw [Walk.length_support, hq_eq]; omega, hq.support_nodup, ?_, ?_, Walk.support_ne_nil q,
      Walk.head_support q, Walk.getLast_support q⟩
    · intro v hv
      by_cases hv1 : v = x1
      · exact hv1 ▸ Finset.mem_union_left _ hx1
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        by_cases hi0 : i = 0
        · subst hi0; exact False.elim (hv1 (by rw [← List.head_eq_getElem (Walk.support_ne_nil q)]; exact Walk.head_support q))
        · have hadj := List.isChain_iff_getElem.mp q.isChain_adj_support (i - 1) (by omega)
          have h1 : F.Adj (q.support[i - 1]'(by omega)) (q.support[i]'hi) := by simpa [show i - 1 + 1 = i by omega] using hadj
          rcases h1.1 with ⟨_, hw⟩ | ⟨_, hx⟩
          · exact Finset.mem_union_right _ hw
          · exact Finset.mem_union_left _ hx
    · rw [List.isChain_iff_getElem]; intro i hi
      exact (List.isChain_iff_getElem.mp q.isChain_adj_support i hi).2
  -- Maximize path length over `Icc 2 (2 * k - 4)`!
  let PathLens : Finset ℕ := (Finset.Icc 2 (2 * k - 4)).filter (fun L => ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = L)
  have hPL_ne : PathLens.Nonempty := by
    obtain ⟨p0, hp0⟩ := hex_path
    have h2 : 2 ≤ p0.length := by
      have hne0 : p0.length ≠ 0 := fun h => hx12 (Walk.eq_of_length_eq_zero h)
      have hne1 : p0.length ≠ 1 := fun h => by
        cases p0 with
        | nil => simp at h
        | cons hadj p1 =>
          simp only [Walk.length_cons] at h
          have heq := Walk.eq_of_length_eq_zero (by omega : p1.length = 0)
          subst heq
          rcases hF_bip _ _ hadj with ⟨_, hW⟩ | ⟨hW, _⟩
          · exact Finset.disjoint_left.mp hdisj hx2 hW
          · exact Finset.disjoint_left.mp hdisj hx1 hW
      omega
    exact ⟨p0.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, hlen_le p0 hp0⟩, p0, hp0, rfl⟩⟩
  let Lmax := PathLens.max' hPL_ne
  have hLmax_mem : Lmax ∈ PathLens := Finset.max'_mem PathLens hPL_ne
  obtain ⟨p, hp_path, hp_len⟩ := (Finset.mem_filter.mp hLmax_mem).2
  have hLmax_ge2 : 2 ≤ Lmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hLmax_mem).1).1
  have hLmax_le : Lmax ≤ 2 * k - 4 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hLmax_mem).1).2
  have hmax : ∀ q : F.Walk x1 x2, q.IsPath → q.length ≤ Lmax := fun q hq => by
    have h2 : 2 ≤ q.length := by
      have hne0 : q.length ≠ 0 := fun h => hx12 (Walk.eq_of_length_eq_zero h)
      have hne1 : q.length ≠ 1 := fun h => by
        cases q with
        | nil => simp at h
        | cons hadj q1 =>
          simp only [Walk.length_cons] at h
          have heq := Walk.eq_of_length_eq_zero (by omega : q1.length = 0)
          subst heq
          rcases hF_bip _ _ hadj with ⟨_, hW⟩ | ⟨hW, _⟩
          · exact Finset.disjoint_left.mp hdisj hx2 hW
          · exact Finset.disjoint_left.mp hdisj hx1 hW
      omega
    exact Finset.le_max' PathLens q.length (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, hlen_le q hq⟩, q, hq, rfl⟩)
  have hpar : ∀ i : ℕ, i ≤ p.length → (i % 2 = 0 → p.getVert i ∈ X) ∧ (i % 2 = 1 → p.getVert i ∈ W) := by
    intro i; induction i with
    | zero => intro _; exact ⟨fun _ => by rw [Walk.getVert_zero]; exact hx1, fun h => by omega⟩
    | succ i ih =>
      intro hi; have hp := ih (by omega)
      have hadj : F.Adj (p.getVert i) (p.getVert (i + 1)) := by
        have hch := List.isChain_iff_getElem.mp p.isChain_adj_support i (by rw [Walk.length_support]; omega)
        rw [Walk.getVert_eq_support_getElem p (by omega), Walk.getVert_eq_support_getElem p (by omega)]; exact hch
      rcases hF_bip _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h => False.elim (Finset.disjoint_left.mp hdisj h1 (hp.2 (by omega))), fun _ => h2⟩
      · exact ⟨fun _ => h2, fun h => False.elim (Finset.disjoint_left.mp hdisj (hp.1 (by omega)) h1)⟩
  have hLeven : Lmax % 2 = 0 := by
    by_contra hodd
    exact Finset.disjoint_left.mp hdisj hx2 (Walk.getVert_length p ▸ (hpar p.length le_rfl).2 (by omega))
  let r := Lmax / 2 + 1
  have hr2 : 2 ≤ r := by omega
  have hrk : r < k := by omega
  have hLmax_eq : Lmax = 2 * r - 2 := by omega
  let xv : Fin r → Fin N := fun i => p.getVert (2 * i.val)
  let wv : Fin (r - 1) → Fin N := fun i => p.getVert (2 * i.val + 1)
  have hget_inj : ∀ a b : ℕ, a ≤ Lmax → b ≤ Lmax → p.getVert a = p.getVert b → a = b := by
    intro a b ha hb hab
    rw [Walk.getVert_eq_support_getElem p (by omega), Walk.getVert_eq_support_getElem p (by omega)] at hab
    exact (List.Nodup.getElem_inj_iff hp_path.support_nodup).mp hab
  have hxv_inj : Function.Injective xv := fun a b hab => Fin.ext (by have := hget_inj _ _ (by omega) (by omega) hab; omega)
  have hwv_inj : Function.Injective wv := fun a b hab => Fin.ext (by have := hget_inj _ _ (by omega) (by omega) hab; omega)
  have hxv_X : ∀ i, xv i ∈ X := fun i => (hpar (2 * i.val) (by omega)).1 (by omega)
  have hwv_W : ∀ i, wv i ∈ W := fun i => (hpar (2 * i.val + 1) (by omega)).2 (by omega)
  let Xin : Finset (Fin N) := Finset.univ.image xv
  let Win : Finset (Fin N) := Finset.univ.image wv
  let Wout : Finset (Fin N) := W \ Win
  let Z : Finset (Fin N) := X \ Xin
  have hXin_sub : Xin ⊆ X := fun v hv => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hxv_X i
  have hWin_sub : Win ⊆ W := fun v hv => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hwv_W i
  have hXin_card : Xin.card = r := by rw [Finset.card_image_of_injective _ hxv_inj, Finset.card_univ, Fintype.card_fin]
  have hWin_card : Win.card = r - 1 := by rw [Finset.card_image_of_injective _ hwv_inj, Finset.card_univ, Fintype.card_fin]
  have hZ_card : Z.card = k - r := by rw [Finset.card_sdiff_of_subset hXin_sub, hX_card, hXin_card]
  have hWout_card : Wout.card = W.card - (r - 1) := by rw [Finset.card_sdiff_of_subset hWin_sub, hWin_card]
  -- 1. Prove `|N_R(z) ∩ Win| <= 1` for EVERY `z ∈ Z` via `bip_disjoint_ext`!
  have hz_Win1 : ∀ z ∈ Z, (Win.filter (R.Adj z)).card ≤ 1 := by
    intro z hz
    have hzX : z ∈ X := (Finset.mem_sdiff.mp hz).1
    have hz_notin : z ∉ Xin := (Finset.mem_sdiff.mp hz).2
    obtain ⟨Yidx, hYcov, hYdisj⟩ := bip_disjoint_ext F hdisj hF_bip hx1 hx2 hx12 hr2 p hp_path
      (by omega) (fun q hq => by rw [← hLmax_eq]; exact hmax q hq) hzX hz_notin
    have hY_le1 : Yidx.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      set s := Yidx.card
      have hs2 : 2 ≤ s := hgt
      have hs_le : s ≤ r - 1 := (Finset.card_le_univ Yidx).trans (by simp)
      let Ym : Finset (Fin N) := Yidx.image (fun i : Fin (r - 1) => p.getVert (2 * i.val))
      have hYm_card : Ym.card = s := Finset.card_image_of_injective _ (fun a b hab =>
        Fin.ext (by have := hget_inj _ _ (by omega) (by omega) hab; omega))
      have hz_notYm : z ∉ Ym := fun h => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        exact hz_notin (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, hi⟩)
      have hdisj_sum : (∑ u ∈ insert z Ym, (Wout.filter (F.Adj u)).card) ≤ Wout.card := by
        rw [← Finset.card_biUnion (fun u hu v hv huv => hYdisj u hu v hv huv)]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
      rw [Finset.sum_insert hz_notYm] at hdisj_sum
      have hz_O : dW - s ≤ (Wout.filter (F.Adj z)).card := by
        have hsub : W.filter (F.Adj z) ⊆ Wout.filter (F.Adj z) ∪ Yidx.image wv := by
          intro w hw; have ⟨hwW, hzw⟩ := Finset.mem_filter.mp hw
          by_cases hwWin : w ∈ Win
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwWin
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem wv (hYcov i hzw))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwW, hwWin⟩, hzw⟩)
        have h1 := hF_deg z hzX
        have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h3 : (Yidx.image wv).card = s := Finset.card_image_of_injective _ hwv_inj
        omega
      have hYm_O : s * (dW - (r - 1)) ≤ ∑ u ∈ Ym, (Wout.filter (F.Adj u)).card := by
        calc s * (dW - (r - 1)) = ∑ _u ∈ Ym, (dW - (r - 1)) := by rw [Finset.sum_const, smul_eq_mul, hYm_card]
          _ ≤ ∑ u ∈ Ym, (Wout.filter (F.Adj u)).card := Finset.sum_le_sum (fun u hu => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
              have huX : p.getVert (2 * i.val) ∈ X := (hpar (2 * i.val) (by omega)).1 (by omega)
              have hsub : W.filter (F.Adj (p.getVert (2 * i.val))) ⊆ Wout.filter (F.Adj (p.getVert (2 * i.val))) ∪ Win := by
                intro w hw; by_cases hwWin : w ∈ Win
                · exact Finset.mem_union_right _ hwWin
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hwWin⟩, (Finset.mem_filter.mp hw).2⟩)
              have h1 := hF_deg _ huX
              have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              omega)
      -- Monotonicity: `(dW - s) + s * (dW - (k - 2))` is linear in `s`, so `>= min(at s=2, at s=k-2) > W.card - (k - 2)`!
      have hlin : (dW - s) + s * (dW - (k - 2)) ≤ W.card - (k - 2) := by
        have h1 : s * (dW - (k - 2)) ≤ s * (dW - (r - 1)) := Nat.mul_le_mul_left s (by omega)
        -- Actually `W.card - (r - 1) - (s * (dW - (r - 1)) + (dW - s))` increases with `r`? Check:
        -- `s * (dW - (r - 1)) - (W.card - (r - 1)) = s * dW - W.card - (s - 1) * (r - 1)` which DECREASES as `r` increases!
        -- So replacing `r - 1` by `k - 2` (`r - 1 <= k - 2`) ONLY MAKES `s*(dW-(r-1)) + (r-1)` SMALLER!
        have h2 : (r - 1) + (dW - s) + s * (dW - (r - 1)) ≤ W.card := by omega
        have h3 : (k - 2 - (r - 1)) * 1 ≤ (k - 2 - (r - 1)) * s := Nat.mul_le_mul_left _ (by omega)
        have h4 : (k - 2) + (dW - s) + s * (dW - (k - 2)) ≤ (r - 1) + (dW - s) + s * (dW - (r - 1)) := by
          have hr_le : r - 1 ≤ k - 2 := by omega
          have hk2_le : k - 2 ≤ dW := by omega
          have hr1_le : r - 1 ≤ dW := by omega
          have hs_le_dW : s ≤ dW := by omega
          zify [hr_le, hk2_le, hr1_le, hs_le_dW]
          have h1z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast (by omega : 1 ≤ s)
          have hrz : ((r - 1 : ℕ) : ℤ) ≤ ((k - 2 : ℕ) : ℤ) := by exact_mod_cast hr_le
          nlinarith
        omega
      -- Linear function `f(s) = (dW - s) + s * (dW - (k - 2)) = dW + s * (dW - (k - 1))` is INCREASING in `s` (since `dW >= k`)!
      have hinc : (dW - 2) + 2 * (dW - (k - 2)) ≤ (dW - s) + s * (dW - (k - 2)) := by
        have hs_le_dW : s ≤ dW := by omega
        have hk2_le : k - 2 ≤ dW := by omega
        have h2_le : 2 ≤ dW := by omega
        zify [hs_le_dW, hk2_le, h2_le]
        have h2s : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs2
        have hdk : ((k - 2 : ℕ) : ℤ) + 1 ≤ (dW : ℤ) := by exact_mod_cast (by omega : k - 2 + 1 ≤ dW)
        nlinarith
      omega
    have hsub : Win.filter (R.Adj z) ⊆ Yidx.image wv := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
      exact Finset.mem_image_of_mem wv (hYcov i ⟨Or.inl ⟨hzX, hwv_W i⟩, (Finset.mem_filter.mp hw).2⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hY_le1)
  -- Helper: `|N_R(z) ∩ N_R(x) ∩ W| <= |N_R(z) ∩ N_R(x) ∩ Wout| + 1` for `z ∈ Z`!
  have hcomm_W_le : ∀ z ∈ Z, ∀ x,
      (W.filter (fun w => R.Adj z w ∧ R.Adj x w)).card ≤
      (Wout.filter (fun w => R.Adj z w ∧ R.Adj x w)).card + 1 := by
    intro z hz x
    have hsub : W.filter (fun w => R.Adj z w ∧ R.Adj x w) ⊆
        Wout.filter (fun w => R.Adj z w ∧ R.Adj x w) ∪ Win.filter (R.Adj z) := by
      intro w hw
      have ⟨hwW, hRz, hRx⟩ := Finset.mem_filter.mp hw
      by_cases hwWin : w ∈ Win
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwWin, hRz⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwW, hwWin⟩, hRz, hRx⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := hz_Win1 z hz
    omega
  -- 2. Reversal Claim (BOTH directions!): for every `z ∈ Z`, `Uz` has size `<= 1` OR `Uz = {0, r - 1}`!
  let Bz : Fin N → Finset (Fin r) := fun z =>
    Finset.univ.filter (fun i : Fin r => (Wout.filter (fun w => R.Adj z w ∧ R.Adj (xv i) w)).card ≤ 1)
  let Uz : Fin N → Finset (Fin r) := fun z => Finset.univ \ Bz z
  have hUz_struct : ∀ z ∈ Z, (Uz z).card ≤ 1 ∨ ∀ i ∈ Uz z, i.val = 0 ∨ i.val = r - 1 := by
    intro z hz
    have hzX : z ∈ X := (Finset.mem_sdiff.mp hz).1
    have hz_notin : z ∉ Xin := (Finset.mem_sdiff.mp hz).2
    have hWinF : (Win.filter (F.Adj z)).card ≤ 1 := by
      have heq : Win.filter (F.Adj z) = Win.filter (R.Adj z) := by
        ext w; simp only [Finset.mem_filter, F]
        exact ⟨fun ⟨hw, _, hR⟩ => ⟨hw, hR⟩, fun ⟨hw, hR⟩ => ⟨hw, Or.inl ⟨hzX, hWin_sub hw⟩, hR⟩⟩
      rw [heq]; exact hz_Win1 z hz
    have hF_comm_eq : ∀ i : Fin r,
        Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv i) w) = Wout.filter (fun w => R.Adj z w ∧ R.Adj (xv i) w) := by
      intro i; ext w; simp only [Finset.mem_filter, F]
      exact ⟨fun ⟨hw, ⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨hw, h1, h2⟩,
             fun ⟨hw, h1, h2⟩ => ⟨hw, ⟨Or.inl ⟨hzX, (Finset.mem_sdiff.mp hw).1⟩, h1⟩,
               ⟨Or.inl ⟨hxv_X i, (Finset.mem_sdiff.mp hw).1⟩, h2⟩⟩⟩
    have hno_gt0 : ∀ j l : Fin r, 1 ≤ j.val → j.val < l.val → j ∈ Uz z → l ∈ Uz z → False := by
      intro j l hj1 hjl hjU hlU
      have h1 : 2 ≤ (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv j) w)).card := by
        rw [hF_comm_eq j]; have := (Finset.mem_sdiff.mp hjU).2; simp only [Bz, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
      have h2 : 2 ≤ (Wout.filter (fun w => F.Adj z w ∧ F.Adj (xv l) w)).card := by
        rw [hF_comm_eq l]; have := (Finset.mem_sdiff.mp hlU).2; simp only [Bz, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
      exact no_two_Uz_gt0 hdisj hF_bip hX_card (by convert hF_deg) hdW_ge_k hx1 hx2 hr2 hrk p hp_path (hp_len.trans hLmax_eq)
        (fun q hq => by rw [← hLmax_eq]; exact hmax q hq) hrev_arith hzX hz_notin (by convert hWinF) j l hj1 hjl (by convert h1) (by convert h2)
    have hno_ltlast : ∀ j l : Fin r, j.val < l.val → l.val < r - 1 → j ∈ Uz z → l ∈ Uz z → False := by
      intro j l hjl hll hjU hlU
      -- Apply `no_two_Uz_gt0` to `p.reverse` (`x2` to `x1`)!
      have hrev_len : p.reverse.length = 2 * r - 2 := by rw [Walk.length_reverse, hp_len, hLmax_eq]
      have hrev_path : p.reverse.IsPath := hp_path.reverse
      have hrev_max : ∀ q : F.Walk x2 x1, q.IsPath → q.length ≤ 2 * r - 2 := fun q hq => by
        have := hmax q.reverse hq.reverse; rw [Walk.length_reverse] at this; omega
      have hrev_get : ∀ t, t ≤ 2 * r - 2 → p.reverse.getVert t = p.getVert (2 * r - 2 - t) := fun t ht => by
        rw [Walk.getVert_eq_support_getElem p.reverse (by rw [hrev_len]; omega),
            Walk.getVert_eq_support_getElem p (by rw [hp_len, hLmax_eq]; omega)]
        simp only [Walk.support_reverse, List.getElem_reverse]
        congr 1; rw [Walk.length_support, hp_len, hLmax_eq]; omega
      have hrev_Xin : Finset.univ.image (fun i : Fin r => p.reverse.getVert (2 * i.val)) = Xin := by
        ext v; simp only [Xin, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; refine ⟨⟨r - 1 - i.val, by omega⟩, ?_⟩
          rw [hrev_get (2 * i.val) (by omega)]; dsimp only [xv]; congr 1; omega
        · rintro ⟨i, rfl⟩; refine ⟨⟨r - 1 - i.val, by omega⟩, ?_⟩
          rw [hrev_get (2 * (r - 1 - i.val)) (by omega)]; dsimp only [xv]; congr 1; omega
      have hrev_Win : Finset.univ.image (fun i : Fin (r - 1) => p.reverse.getVert (2 * i.val + 1)) = Win := by
        ext v; simp only [Win, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; refine ⟨⟨r - 2 - i.val, by omega⟩, ?_⟩
          rw [hrev_get (2 * i.val + 1) (by omega)]; dsimp only [wv]; congr 1; omega
        · rintro ⟨i, rfl⟩; refine ⟨⟨r - 2 - i.val, by omega⟩, ?_⟩
          rw [hrev_get (2 * (r - 2 - i.val) + 1) (by omega)]; dsimp only [wv]; congr 1; omega
      let j' : Fin r := ⟨r - 1 - l.val, by omega⟩
      let l' : Fin r := ⟨r - 1 - j.val, by omega⟩
      have hj'_eq : p.reverse.getVert (2 * j'.val) = xv l := by
        rw [hrev_get (2 * j'.val) (by omega)]; dsimp only [xv, j']; congr 1; omega
      have hl'_eq : p.reverse.getVert (2 * l'.val) = xv j := by
        rw [hrev_get (2 * l'.val) (by omega)]; dsimp only [xv, l']; congr 1; omega
      have h1 : 2 ≤ ((W \ Finset.univ.image (fun i : Fin (r - 1) => p.reverse.getVert (2 * i.val + 1))).filter
          (fun w => F.Adj z w ∧ F.Adj (p.reverse.getVert (2 * j'.val)) w)).card := by
        rw [hrev_Win, hj'_eq, hF_comm_eq l]
        have := (Finset.mem_sdiff.mp hlU).2; simp only [Bz, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
      have h2 : 2 ≤ ((W \ Finset.univ.image (fun i : Fin (r - 1) => p.reverse.getVert (2 * i.val + 1))).filter
          (fun w => F.Adj z w ∧ F.Adj (p.reverse.getVert (2 * l'.val)) w)).card := by
        rw [hrev_Win, hl'_eq, hF_comm_eq j]
        have := (Finset.mem_sdiff.mp hjU).2; simp only [Bz, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
      exact no_two_Uz_gt0 hdisj hF_bip hX_card (by convert hF_deg) hdW_ge_k hx2 hx1 hr2 hrk p.reverse hrev_path hrev_len
        hrev_max hrev_arith hzX (hrev_Xin.symm ▸ hz_notin) (by convert (hrev_Win.symm ▸ hWinF)) j' l'
        (by dsimp [j']; omega) (by dsimp [j', l']; omega) (by convert h1) (by convert h2)
    by_cases hle1 : (Uz z).card ≤ 1
    · exact Or.inl hle1
    · right; intro i hi
      obtain ⟨j, hj, hij⟩ := exists_two_mem (by omega : 2 ≤ (Uz z).card)
      -- Pick another `j ∈ Uz z` distinct from `i`!
      have hex_o : ∃ m ∈ Uz z, m ≠ i := by
        by_cases h1 : j = i
        · obtain ⟨m, hm⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi]; omega : 0 < ((Uz z).erase i).card)
          exact ⟨m, Finset.mem_of_mem_erase hm, (Finset.mem_erase.mp hm).1⟩
        · exact ⟨j, hj, h1⟩
      obtain ⟨m, hm, hmi⟩ := hex_o
      by_contra hmid; push Not at hmid
      rcases lt_or_gt_of_ne (fun h => hmi (Fin.ext h)) with hlt | hgt
      · exact hno_ltlast m i hlt (by omega) hm hi
      · exact hno_gt0 i m (by omega) hgt hi hm
  have hBz_ge : ∀ z ∈ Z, r - 2 ≤ (Bz z).card := by
    intro z hz
    have hUz_le2 : (Uz z).card ≤ 2 := by
      rcases hUz_struct z hz with h1 | h2
      · omega
      · have hsub : Uz z ⊆ ({⟨0, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin r)) := fun i hi => by
          rcases h2 i hi with h0 | hl
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext hl)))
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have h1 : (Uz z).card = r - (Bz z).card := by
      dsimp only [Uz]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  -- 3. Extraction across `r >= 5`, `r = 4`, `r = 3`, `r = 2`!
  by_cases hr5 : 5 ≤ r
  · -- Case `r >= 5`: pick `z0 ∈ Z`, `X1 := Z`, `X2 := (Bz z0).image xv`!
    obtain ⟨z0, hz0Z⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
    have hz0X : z0 ∈ X := (Finset.mem_sdiff.mp hz0Z).1
    let X2 := (Bz z0).image xv
    have hX2_card : X2.card = (Bz z0).card := Finset.card_image_of_injective _ hxv_inj
    have hBz0_ge : r - 2 ≤ (Bz z0).card := hBz_ge z0 hz0Z
    have hX2_ge3 : 3 ≤ X2.card := by omega
    obtain ⟨y0, hy0, yg, hyg, hy0g⟩ := exists_two_mem (by omega : 2 ≤ X2.card)
    have hX2_A2 : ∀ y ∈ X2, ((W.filter (R.Adj z0)).filter (R.Adj y)).card ≤ 2 := by
      intro y hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have h1 : (Wout.filter (fun w => R.Adj z0 w ∧ R.Adj (xv i) w)).card ≤ 1 := (Finset.mem_filter.mp hi).2
      have h2 := hcomm_W_le z0 hz0Z (xv i)
      have heq : (W.filter (R.Adj z0)).filter (R.Adj (xv i)) = W.filter (fun w => R.Adj z0 w ∧ R.Adj (xv i) w) := by
        ext w; simp [Finset.mem_filter, and_assoc]
      rw [heq]; omega
    let A := W.filter (R.Adj z0)
    let Bset := W \ A
    have hA_ge : dW ≤ A.card := hX_Rdeg z0 hz0X
    refine ⟨{
      z0 := z0, y0 := y0, ygood := yg, A := A, Bset := Bset, eA := A.card - dW,
      X1 := Z, X2 := X2, hz0X := hz0X,
      hy0X := by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy0; exact hxv_X i,
      hygX := by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyg; exact hxv_X i,
      hA_eq := rfl, hB_eq := rfl, heA_eq := by omega,
      heA_le := heA_bound z0 y0 hz0X (by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy0; exact hxv_X i) (hX2_A2 y0 hy0),
      hX1_sub := Finset.sdiff_subset,
      hX2_sub := fun y hy => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hxv_X i,
      hz0_X1 := hz0Z, hy0_X2 := hy0, hyg_X2 := hyg, hyg_ne := fun _ => hy0g.symm,
      hy0_A2 := hX2_A2 y0 hy0, hyg_A2 := hX2_A2 yg hyg,
      hX1_M1 := fun z hz => by
        -- `|Bz z0 ∩ Bz z| >= 2*(r - 2) - r = r - 4 >= 1`!
        have hinter_pos : 0 < (Bz z0 ∩ Bz z).card := by
          have h1 := hBz_ge z0 hz0Z; have h2 := hBz_ge z hz
          have hu := Finset.card_union_add_card_inter (Bz z0) (Bz z)
          have hle : (Bz z0 ∪ Bz z).card ≤ r := (Finset.card_le_univ _).trans (by simp)
          omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hinter_pos
        have hi0 := (Finset.mem_inter.mp hi).1
        have hiz := (Finset.mem_inter.mp hi).2
        have hcomm2 : (W.filter (fun w => R.Adj z w ∧ R.Adj (xv i) w)).card ≤ 2 := by
          have h1 := (Finset.mem_filter.mp hiz).2; have h2 := hcomm_W_le z hz (xv i); omega
        exact hM1_of_common z0 (xv i) hz0X (hxv_X i) z (Finset.sdiff_subset hz)
          (hX2_A2 (xv i) (Finset.mem_image_of_mem xv hi0)) hcomm2,
      hX2_M2 := fun y hy => hM2_of_A3 z0 y hz0X (by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hxv_X i) (by have := hX2_A2 y hy; omega),
      hsum_ge := by omega,
      hbonus1 := Or.inr hX2_ge3,
      hbonus2 := Or.inl (by omega)
    }⟩
  · by_cases hr4 : r = 4
    · -- Case `r = 4`!
      let i1 : Fin r := ⟨1, by omega⟩
      let Z0 := Z.filter (fun z => i1 ∈ Bz z)
      let Z1 := Z \ Z0
      by_cases hZ1 : Z1.Nonempty
      · obtain ⟨z0, hz0Z1⟩ := hZ1
        have hz0Z : z0 ∈ Z := Finset.sdiff_subset hz0Z1
        have hz0X : z0 ∈ X := Finset.sdiff_subset hz0Z
        have hi1_U : i1 ∈ Uz z0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hz0Z1).2 (Finset.mem_filter.mpr ⟨hz0Z, h⟩)⟩
        have hUz0_eq : Uz z0 = {i1} := by
          rcases hUz_struct z0 hz0Z with h1 | h2
          · exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hi1_U, fun j hj => by
              by_contra hne; have := Finset.one_lt_card.mpr ⟨j, hj, i1, hi1_U, hne⟩; omega⟩
          · rcases h2 i1 hi1_U with h0 | hl <;> (dsimp [i1] at *; omega)
        have hBz0_card : (Bz z0).card = 3 := by
          have h1 : (Uz z0).card = r - (Bz z0).card := by
            dsimp only [Uz]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          rw [hUz0_eq, Finset.card_singleton] at h1; omega
        let X2 := (Bz z0).image xv
        have hX2_card : X2.card = 3 := by rw [Finset.card_image_of_injective _ hxv_inj, hBz0_card]
        obtain ⟨y0, hy0, yg, hyg, hy0g⟩ := exists_two_mem (by omega : 2 ≤ X2.card)
        have hX2_A2 : ∀ y ∈ X2, ((W.filter (R.Adj z0)).filter (R.Adj y)).card ≤ 2 := by
          intro y hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          have h1 : (Wout.filter (fun w => R.Adj z0 w ∧ R.Adj (xv i) w)).card ≤ 1 := (Finset.mem_filter.mp hi).2
          have h2 := hcomm_W_le z0 hz0Z (xv i)
          have heq : (W.filter (R.Adj z0)).filter (R.Adj (xv i)) = W.filter (fun w => R.Adj z0 w ∧ R.Adj (xv i) w) := by
            ext w; simp [Finset.mem_filter, and_assoc]
          rw [heq]; omega
        let A := W.filter (R.Adj z0)
        let Bset := W \ A
        have hA_ge : dW ≤ A.card := hX_Rdeg z0 hz0X
        refine ⟨{
          z0 := z0, y0 := y0, ygood := yg, A := A, Bset := Bset, eA := A.card - dW,
          X1 := Z, X2 := X2, hz0X := hz0X,
          hy0X := by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy0; exact hxv_X i,
          hygX := by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyg; exact hxv_X i,
          hA_eq := rfl, hB_eq := rfl, heA_eq := by omega,
          heA_le := heA_bound z0 y0 hz0X (by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy0; exact hxv_X i) (hX2_A2 y0 hy0),
          hX1_sub := Finset.sdiff_subset,
          hX2_sub := fun y hy => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hxv_X i,
          hz0_X1 := hz0Z, hy0_X2 := hy0, hyg_X2 := hyg, hyg_ne := fun _ => hy0g.symm,
          hy0_A2 := hX2_A2 y0 hy0, hyg_A2 := hX2_A2 yg hyg,
          hX1_M1 := fun z hz => by
            have hinter_pos : 0 < (Bz z0 ∩ Bz z).card := by
              have h2 := hBz_ge z hz
              have hu := Finset.card_union_add_card_inter (Bz z0) (Bz z)
              have hle : (Bz z0 ∪ Bz z).card ≤ r := (Finset.card_le_univ _).trans (by simp)
              omega
            obtain ⟨i, hi⟩ := Finset.card_pos.mp hinter_pos
            have hcomm2 : (W.filter (fun w => R.Adj z w ∧ R.Adj (xv i) w)).card ≤ 2 := by
              have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2; have h2 := hcomm_W_le z hz (xv i); omega
            exact hM1_of_common z0 (xv i) hz0X (hxv_X i) z (Finset.sdiff_subset hz)
              (hX2_A2 (xv i) (Finset.mem_image_of_mem xv (Finset.mem_inter.mp hi).1)) hcomm2,
          hX2_M2 := fun y hy => hM2_of_A3 z0 y hz0X (by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hxv_X i) (by have := hX2_A2 y hy; omega),
          hsum_ge := by omega,
          hbonus1 := Or.inl (by omega),
          hbonus2 := Or.inl (by omega)
        }⟩
      · -- `Z1 = ∅`: `i1 ∈ Bz z` for ALL `z ∈ Z`! Take `z0 := xv i1`, `X2 := Z` (`card = k - 4 >= 9`),
        -- pick any `z' ∈ Z` and `i* ∈ (Bz z').erase i1`, `X1 := {xv i1, xv i*}`!
        have hall_i1 : ∀ z ∈ Z, i1 ∈ Bz z := fun z hz => by
          by_contra h; exact hZ1 ⟨z, Finset.mem_sdiff.mpr ⟨hz, fun h0 => h (Finset.mem_filter.mp h0).2⟩⟩
        obtain ⟨y0, hy0Z, yg, hygZ, hy0g⟩ := exists_two_mem (by omega : 2 ≤ Z.card)
        have his_pos : 0 < ((Bz y0).erase i1).card := by
          have := hBz_ge y0 hy0Z; rw [Finset.card_erase_of_mem (hall_i1 y0 hy0Z)]; omega
        obtain ⟨istar, histar⟩ := Finset.card_pos.mp his_pos
        have his_ne : istar ≠ i1 := (Finset.mem_erase.mp histar).1
        have his_B : istar ∈ Bz y0 := Finset.mem_of_mem_erase histar
        let z0 := xv i1
        let A := W.filter (R.Adj z0)
        let Bset := W \ A
        have hA_ge : dW ≤ A.card := hX_Rdeg z0 (hxv_X i1)
        have hZ_A2 : ∀ z ∈ Z, (A.filter (R.Adj z)).card ≤ 2 := by
          intro z hz
          have h1 : (Wout.filter (fun w => R.Adj z w ∧ R.Adj z0 w)).card ≤ 1 := (Finset.mem_filter.mp (hall_i1 z hz)).2
          have h2 := hcomm_W_le z hz z0
          have heq : A.filter (R.Adj z) = W.filter (fun w => R.Adj z w ∧ R.Adj z0 w) := by
            ext w; simp [A, Finset.mem_filter]; tauto
          rw [heq]; omega
        let X1 : Finset (Fin N) := {z0, xv istar}
        have hX1_card : X1.card = 2 := Finset.card_pair (fun h => his_ne (hxv_inj h).symm)
        refine ⟨{
          z0 := z0, y0 := y0, ygood := yg, A := A, Bset := Bset, eA := A.card - dW,
          X1 := X1, X2 := Z, hz0X := hxv_X i1, hy0X := Finset.sdiff_subset hy0Z, hygX := Finset.sdiff_subset hygZ,
          hA_eq := rfl, hB_eq := rfl, heA_eq := by omega,
          heA_le := heA_bound z0 y0 (hxv_X i1) (Finset.sdiff_subset hy0Z) (hZ_A2 y0 hy0Z),
          hX1_sub := Finset.insert_subset_iff.mpr ⟨hxv_X i1, Finset.singleton_subset_iff.mpr (hxv_X istar)⟩,
          hX2_sub := Finset.sdiff_subset,
          hz0_X1 := Finset.mem_insert_self _ _, hy0_X2 := hy0Z, hyg_X2 := hygZ, hyg_ne := fun _ => hy0g.symm,
          hy0_A2 := hZ_A2 y0 hy0Z, hyg_A2 := hZ_A2 yg hygZ,
          hX1_M1 := fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · refine ⟨by rw [hself_B0 z0]; omega, by
                have : A.filter (R.Adj z0) = A := Finset.filter_true_of_mem (fun w hw => (Finset.mem_filter.mp hw).2)
                rw [this]; omega⟩
            · rw [Finset.mem_singleton.mp hx2]
              have hcomm2 : (W.filter (fun w => R.Adj (xv istar) w ∧ R.Adj y0 w)).card ≤ 2 := by
                have h1 : (Wout.filter (fun w => R.Adj y0 w ∧ R.Adj (xv istar) w)).card ≤ 1 := (Finset.mem_filter.mp his_B).2
                have h2 := hcomm_W_le y0 hy0Z (xv istar)
                have heq : W.filter (fun w => R.Adj (xv istar) w ∧ R.Adj y0 w) = W.filter (fun w => R.Adj y0 w ∧ R.Adj (xv istar) w) := by
                  ext w; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
                rw [heq]; omega
              exact hM1_of_common z0 y0 (hxv_X i1) (Finset.sdiff_subset hy0Z) (xv istar) (hxv_X istar) (hZ_A2 y0 hy0Z) hcomm2,
          hX2_M2 := fun z hz => hM2_of_A3 z0 z (hxv_X i1) (Finset.sdiff_subset hz) (Nat.le_succ_of_le (hZ_A2 z hz)),
          hsum_ge := by omega,
          hbonus1 := Or.inr (by omega),
          hbonus2 := Or.inl (by omega)
        }⟩
    · by_cases hr3 : r = 3
      · -- Case `r = 3`: `P = (x0, w0, x1, w1, x2)`!
        let i0 : Fin r := ⟨0, by omega⟩
        let i1 : Fin r := ⟨1, by omega⟩
        let i2 : Fin r := ⟨2, by omega⟩
        let Z0 := Z.filter (fun z => i1 ∈ Bz z)
        let Z1 := Z \ Z0
        by_cases hZ1 : Z1.Nonempty
        · obtain ⟨z0, hz0Z1⟩ := hZ1
          have hz0Z : z0 ∈ Z := Finset.sdiff_subset hz0Z1
          have hz0X : z0 ∈ X := Finset.sdiff_subset hz0Z
          have hi1_U : i1 ∈ Uz z0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hz0Z1).2 (Finset.mem_filter.mpr ⟨hz0Z, h⟩)⟩
          have hUz0_eq : Uz z0 = {i1} := by
            rcases hUz_struct z0 hz0Z with h1 | h2
            · exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hi1_U, fun j hj => by
                by_contra hne; have := Finset.one_lt_card.mpr ⟨j, hj, i1, hi1_U, hne⟩; omega⟩
            · rcases h2 i1 hi1_U with h0 | hl <;> (dsimp [i1] at *; omega)
          have hi0_B : i0 ∈ Bz z0 := by
            by_contra h
            have hmem : i0 ∈ Uz z0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i0, h⟩
            rw [hUz0_eq] at hmem
            have := congrArg Fin.val (Finset.mem_singleton.mp hmem); dsimp [i0, i1] at this; omega
          have hi2_B : i2 ∈ Bz z0 := by
            by_contra h
            have hmem : i2 ∈ Uz z0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i2, h⟩
            rw [hUz0_eq] at hmem
            have := congrArg Fin.val (Finset.mem_singleton.mp hmem); dsimp [i2, i1] at this; omega
          -- Split `Z \ {z0}` into `Za` (`Uz z ≠ {i0, i2}` -> shares `i0` or `i2` in `Bz z0 ∩ Bz z` -> `M1`)
          -- and `Zb` (`Uz z = {i0, i2}` -> shares `<= 2` neighbours with `z0` in `Wout`, so `<= 3` in `A` -> `M2`)!
          let Za := Z.filter (fun z => i0 ∈ Bz z ∨ i2 ∈ Bz z)
          let Zb := (Z \ Za).erase z0
          have hz0_Za : z0 ∈ Za := Finset.mem_filter.mpr ⟨hz0Z, Or.inl hi0_B⟩
          -- Prove every `z ∈ Zb` has `|N_R(z) ∩ N_R(z0) ∩ Wout| <= 2`!
          have hZb_comm2 : ∀ z ∈ Zb, (Wout.filter (fun w => R.Adj z w ∧ R.Adj z0 w)).card ≤ 2 := by
            intro z hz
            have hzZ : z ∈ Z := Finset.sdiff_subset (Finset.mem_of_mem_erase hz)
            have hzX : z ∈ X := Finset.sdiff_subset hzZ
            have hzz0 : z ≠ z0 := (Finset.mem_erase.mp hz).1
            have hi0_Uz : i0 ∈ Uz z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz)).2 (Finset.mem_filter.mpr ⟨hzZ, Or.inl h⟩)⟩
            have hi2_Uz : i2 ∈ Uz z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz)).2 (Finset.mem_filter.mpr ⟨hzZ, Or.inr h⟩)⟩
            have hS1_ge2 : 2 ≤ (Wout.filter (fun w => R.Adj z w ∧ R.Adj (xv i0) w)).card := by
              have := (Finset.mem_sdiff.mp hi0_Uz).2; simp only [Bz, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
            let Q := Wout.filter (fun w => R.Adj z0 w ∧ R.Adj (xv i1) w)
            have hQ_ge2 : 2 ≤ Q.card := by
              have := (Finset.mem_sdiff.mp hi1_U).2; simp only [Bz, Finset.mem_filter, Finset.mem_univ, true_and] at this; dsimp only [Q]; omega
            by_contra hgt; push Not at hgt
            let C := Wout.filter (fun w => R.Adj z w ∧ R.Adj z0 w)
            have hC_ge3 : 3 ≤ C.card := by dsimp only [C]; omega
            -- Pick distinct `u0 ∈ C`, `u1 ∈ S1`, `u2 ∈ Q`!
            have hex3 : ∃ u0 ∈ C, ∃ u1 ∈ Wout.filter (fun w => R.Adj z w ∧ R.Adj (xv i0) w), ∃ u2 ∈ Q,
                u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 := by
              by_cases hQ3 : 3 ≤ Q.card
              · obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
                obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by
                  have := Finset.pred_card_le_card_erase (a := u0) (s := Wout.filter (fun w => R.Adj z w ∧ R.Adj (xv i0) w))
                  omega : 0 < ((Wout.filter (fun w => R.Adj z w ∧ R.Adj (xv i0) w)).erase u0).card)
                obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by
                  have := Finset.pred_card_le_card_erase (a := u1) (s := Q.erase u0)
                  have := Finset.pred_card_le_card_erase (a := u0) (s := Q)
                  omega : 0 < ((Q.erase u0).erase u1).card)
                exact ⟨u0, hu0, u1, Finset.mem_of_mem_erase hu1, u2, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu2),
                  (Finset.mem_erase.mp hu1).1.symm, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu2)).1.symm, (Finset.mem_erase.mp hu2).1.symm⟩
              · have hQ2 : Q.card = 2 := by omega
                have hCQ : 0 < (C \ Q).card := by
                  have hsub : C ⊆ (C \ Q) ∪ Q := fun w hw => by by_cases h : w ∈ Q; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, h⟩)
                  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
                obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hCQ
                have hu0C := (Finset.mem_sdiff.mp hu0).1
                have hu0Q := (Finset.mem_sdiff.mp hu0).2
                obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by
                  have := Finset.pred_card_le_card_erase (a := u0) (s := Wout.filter (fun w => R.Adj z w ∧ R.Adj (xv i0) w))
                  omega : 0 < ((Wout.filter (fun w => R.Adj z w ∧ R.Adj (xv i0) w)).erase u0).card)
                obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by
                  have := Finset.pred_card_le_card_erase (a := u1) (s := Q)
                  omega : 0 < (Q.erase u1).card)
                exact ⟨u0, hu0C, u1, Finset.mem_of_mem_erase hu1, u2, Finset.mem_of_mem_erase hu2,
                  (Finset.mem_erase.mp hu1).1.symm, fun h => hu0Q (h ▸ Finset.mem_of_mem_erase hu2), (Finset.mem_erase.mp hu2).1.symm⟩
            obtain ⟨u0, hu0C, u1, hu1S, u2, hu2Q, h01, h02, h12⟩ := hex3
            -- Build 9-vertex path `[xv i0, u1, z, u0, z0, u2, xv i1, wv 1, xv i2]` of length `8 > 4 = Lmax`!
            have hxv0_eq : xv i0 = x1 := Walk.getVert_zero p
            have hxv2_eq : xv i2 = x2 := by
              have : 2 * i2.val = p.length := by dsimp [i2]; omega
              dsimp only [xv]; rw [this]; exact Walk.getVert_length p
            let l9 := [xv i0, u1, z, u0, z0, u2, xv i1, wv ⟨1, by omega⟩, xv i2]
            have hX_not_W : ∀ a ∈ X, ∀ b ∈ W, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
            have hu_not_w1 : ∀ u ∈ Wout, u ≠ wv ⟨1, by omega⟩ := fun u hu h =>
              (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_image_of_mem wv (Finset.mem_univ _))
            have hz_not_xv : ∀ z' ∈ Z, ∀ i : Fin r, z' ≠ xv i := fun z' hz' i h =>
              (Finset.mem_sdiff.mp hz').2 (h ▸ Finset.mem_image_of_mem xv (Finset.mem_univ _))
            have hu0O := (Finset.mem_filter.mp hu0C).1
            have hu1O := (Finset.mem_filter.mp hu1S).1
            have hu2O := (Finset.mem_filter.mp hu2Q).1
            have hl9_nd : l9.Nodup := by
              have hne_01 : xv i0 ≠ xv i1 := fun h => by have := congrArg Fin.val (hxv_inj h); dsimp [i0, i1] at this; omega
              have hne_02 : xv i0 ≠ xv i2 := fun h => by have := congrArg Fin.val (hxv_inj h); dsimp [i0, i2] at this; omega
              have hne_12 : xv i1 ≠ xv i2 := fun h => by have := congrArg Fin.val (hxv_inj h); dsimp [i1, i2] at this; omega
              simp only [l9, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                not_false_eq_true, List.nodup_nil, and_true]
              refine ⟨⟨hX_not_W _ (hxv_X i0) _ (Finset.mem_sdiff.mp hu1O).1, (hz_not_xv z hzZ i0).symm,
                hX_not_W _ (hxv_X i0) _ (Finset.mem_sdiff.mp hu0O).1, (hz_not_xv z0 hz0Z i0).symm,
                hX_not_W _ (hxv_X i0) _ (Finset.mem_sdiff.mp hu2O).1, hne_01, hX_not_W _ (hxv_X i0) _ (hwv_W _), hne_02⟩,
                ⟨(hX_not_W _ hzX _ (Finset.mem_sdiff.mp hu1O).1).symm, h01.symm,
                (hX_not_W _ hz0X _ (Finset.mem_sdiff.mp hu1O).1).symm, h12,
                (hX_not_W _ (hxv_X i1) _ (Finset.mem_sdiff.mp hu1O).1).symm, hu_not_w1 u1 hu1O,
                (hX_not_W _ (hxv_X i2) _ (Finset.mem_sdiff.mp hu1O).1).symm⟩,
                ⟨hX_not_W _ hzX _ (Finset.mem_sdiff.mp hu0O).1, hzz0, hX_not_W _ hzX _ (Finset.mem_sdiff.mp hu2O).1,
                hz_not_xv z hzZ i1, hX_not_W _ hzX _ (hwv_W _), hz_not_xv z hzZ i2⟩,
                ⟨(hX_not_W _ hz0X _ (Finset.mem_sdiff.mp hu0O).1).symm, h02,
                (hX_not_W _ (hxv_X i1) _ (Finset.mem_sdiff.mp hu0O).1).symm, hu_not_w1 u0 hu0O,
                (hX_not_W _ (hxv_X i2) _ (Finset.mem_sdiff.mp hu0O).1).symm⟩,
                ⟨hX_not_W _ hz0X _ (Finset.mem_sdiff.mp hu2O).1, hz_not_xv z0 hz0Z i1,
                hX_not_W _ hz0X _ (hwv_W _), hz_not_xv z0 hz0Z i2⟩,
                ⟨(hX_not_W _ (hxv_X i1) _ (Finset.mem_sdiff.mp hu2O).1).symm, hu_not_w1 u2 hu2O,
                (hX_not_W _ (hxv_X i2) _ (Finset.mem_sdiff.mp hu2O).1).symm⟩,
                ⟨hX_not_W _ (hxv_X i1) _ (hwv_W _), hne_12⟩, (hX_not_W _ (hxv_X i2) _ (hwv_W _)).symm⟩
            have hF1 : F.Adj (xv i1) (wv ⟨1, by omega⟩) := by
              have hch := List.isChain_iff_getElem.mp p.isChain_adj_support 2 (by rw [Walk.length_support]; omega)
              dsimp only [xv, wv, i1]
              rw [Walk.getVert_eq_support_getElem p (by omega), Walk.getVert_eq_support_getElem p (by omega)]; exact hch
            have hF2 : F.Adj (wv ⟨1, by omega⟩) (xv i2) := by
              have hch := List.isChain_iff_getElem.mp p.isChain_adj_support 3 (by rw [Walk.length_support]; omega)
              dsimp only [xv, wv, i2]
              rw [Walk.getVert_eq_support_getElem p (by omega), Walk.getVert_eq_support_getElem p (by omega)]; exact hch
            have hl9_ch : l9.IsChain F.Adj :=
              List.IsChain.cons_cons ⟨Or.inl ⟨hxv_X i0, (Finset.mem_sdiff.mp hu1O).1⟩, (Finset.mem_filter.mp hu1S).2.2⟩
              (List.IsChain.cons_cons ⟨Or.inr ⟨(Finset.mem_sdiff.mp hu1O).1, hzX⟩, (Finset.mem_filter.mp hu1S).2.1.symm⟩
              (List.IsChain.cons_cons ⟨Or.inl ⟨hzX, (Finset.mem_sdiff.mp hu0O).1⟩, (Finset.mem_filter.mp hu0C).2.1⟩
              (List.IsChain.cons_cons ⟨Or.inr ⟨(Finset.mem_sdiff.mp hu0O).1, hz0X⟩, (Finset.mem_filter.mp hu0C).2.2.symm⟩
              (List.IsChain.cons_cons ⟨Or.inl ⟨hz0X, (Finset.mem_sdiff.mp hu2O).1⟩, (Finset.mem_filter.mp hu2Q).2.1⟩
              (List.IsChain.cons_cons ⟨Or.inr ⟨(Finset.mem_sdiff.mp hu2O).1, hxv_X i1⟩, (Finset.mem_filter.mp hu2Q).2.2.symm⟩
              (List.IsChain.cons_cons hF1 (List.IsChain.cons_cons hF2 (List.IsChain.singleton _))))))))
            obtain ⟨p9, hp9_path, hp9_len⟩ := path_of_nodup_chain l9 (List.cons_ne_nil _ _) hl9_nd hl9_ch
            have hl9_hd : l9.head (List.cons_ne_nil _ _) = x1 := by simp only [l9, List.head_cons]; exact hxv0_eq
            have hl9_last : l9.getLast (List.cons_ne_nil _ _) = x2 := by
              simp only [l9, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hxv2_eq
            have hle := hmax (p9.copy hl9_hd hl9_last) (by rw [Walk.isPath_def, Walk.support_copy]; exact hp9_path.support_nodup)
            rw [Walk.length_copy] at hle; simp only [l9, List.length_cons, List.length_nil] at hp9_len; omega
          let X1 := Za
          let X2 := ({xv i0, xv i2} : Finset (Fin N)) ∪ Zb
          let A := W.filter (R.Adj z0)
          let Bset := W \ A
          have hA_ge : dW ≤ A.card := hX_Rdeg z0 hz0X
          have hi02_ne : xv i0 ≠ xv i2 := fun h => by have := congrArg Fin.val (hxv_inj h); dsimp [i0, i2] at this; omega
          have hi0_A2 : (A.filter (R.Adj (xv i0))).card ≤ 2 := by
            have h1 := (Finset.mem_filter.mp hi0_B).2; have h2 := hcomm_W_le z0 hz0Z (xv i0)
            have heq : A.filter (R.Adj (xv i0)) = W.filter (fun w => R.Adj z0 w ∧ R.Adj (xv i0) w) := by ext w; simp only [A, Finset.mem_filter, and_assoc]
            rw [heq]; omega
          have hi2_A2 : (A.filter (R.Adj (xv i2))).card ≤ 2 := by
            have h1 := (Finset.mem_filter.mp hi2_B).2; have h2 := hcomm_W_le z0 hz0Z (xv i2)
            have heq : A.filter (R.Adj (xv i2)) = W.filter (fun w => R.Adj z0 w ∧ R.Adj (xv i2) w) := by ext w; simp only [A, Finset.mem_filter, and_assoc]
            rw [heq]; omega
          have hX12_disj : Disjoint X1 X2 := Finset.disjoint_left.mpr (fun x hx1 hx2 => by
            rcases Finset.mem_union.mp hx2 with h02 | hZb
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h02
              rcases h02 with rfl | rfl
              · exact (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hx1)).2 (Finset.mem_image_of_mem xv (Finset.mem_univ _))
              · exact (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hx1)).2 (Finset.mem_image_of_mem xv (Finset.mem_univ _))
            · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hZb)).2 hx1)
          have hX12_un : X1 ∪ X2 = Z ∪ {xv i0, xv i2} := by
            ext x; simp only [X1, X2, Zb, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
            constructor
            · rintro (h1 | h2 | ⟨_, h3, _⟩)
              · exact Or.inl (Finset.filter_subset _ _ h1)
              · exact Or.inr h2
              · exact Or.inl h3
            · rintro (hZ | h02)
              · by_cases hZa : x ∈ Za
                · exact Or.inl hZa
                · exact Or.inr (Or.inr ⟨fun h => hZa (h ▸ hz0_Za), hZ, hZa⟩)
              · exact Or.inr (Or.inl h02)
          have hZ_disj02 : Disjoint Z ({xv i0, xv i2} : Finset (Fin N)) := Finset.disjoint_right.mpr (fun x hx hZ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact (Finset.mem_sdiff.mp hZ).2 (Finset.mem_image_of_mem xv (Finset.mem_univ _)))
          have hX12_sum : X1.card + X2.card = k - 1 := by
            rw [← Finset.card_union_of_disjoint hX12_disj, hX12_un, Finset.card_union_of_disjoint hZ_disj02,
                Finset.card_pair hi02_ne, hZ_card]; omega
          have hX2_ge2 : 2 ≤ X2.card := by
            have : ({xv i0, xv i2} : Finset (Fin N)) ⊆ X2 := Finset.subset_union_left
            have := Finset.card_le_card this; rw [Finset.card_pair hi02_ne] at this; exact this
          refine ⟨{
            z0 := z0, y0 := xv i0, ygood := xv i2, A := A, Bset := Bset, eA := A.card - dW,
            X1 := X1, X2 := X2, hz0X := hz0X, hy0X := hxv_X i0, hygX := hxv_X i2,
            hA_eq := rfl, hB_eq := rfl, heA_eq := by omega,
            heA_le := heA_bound z0 (xv i0) hz0X (hxv_X i0) hi0_A2,
            hX1_sub := (Finset.filter_subset _ _).trans Finset.sdiff_subset,
            hX2_sub := Finset.union_subset (Finset.insert_subset_iff.mpr ⟨hxv_X i0, Finset.singleton_subset_iff.mpr (hxv_X i2)⟩)
              ((Finset.erase_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset)),
            hz0_X1 := hz0_Za,
            hy0_X2 := Finset.mem_union_left _ (Finset.mem_insert_self _ _),
            hyg_X2 := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            hyg_ne := fun _ => hi02_ne.symm,
            hy0_A2 := hi0_A2, hyg_A2 := hi2_A2,
            hX1_M1 := fun z hz => by
              have hzZ := (Finset.mem_filter.mp hz).1
              rcases (Finset.mem_filter.mp hz).2 with h0 | h2
              · have hc : (W.filter (fun w => R.Adj z w ∧ R.Adj (xv i0) w)).card ≤ 2 := by
                  have := (Finset.mem_filter.mp h0).2; have := hcomm_W_le z hzZ (xv i0); omega
                exact hM1_of_common z0 (xv i0) hz0X (hxv_X i0) z (Finset.sdiff_subset hzZ) hi0_A2 hc
              · have hc : (W.filter (fun w => R.Adj z w ∧ R.Adj (xv i2) w)).card ≤ 2 := by
                  have := (Finset.mem_filter.mp h2).2; have := hcomm_W_le z hzZ (xv i2); omega
                exact hM1_of_common z0 (xv i2) hz0X (hxv_X i2) z (Finset.sdiff_subset hzZ) hi2_A2 hc,
            hX2_M2 := fun y hy => by
              rcases Finset.mem_union.mp hy with h02 | hZb
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h02
                rcases h02 with rfl | rfl
                · exact hM2_of_A3 z0 (xv i0) hz0X (hxv_X i0) (Nat.le_succ_of_le hi0_A2)
                · exact hM2_of_A3 z0 (xv i2) hz0X (hxv_X i2) (Nat.le_succ_of_le hi2_A2)
              · have h1 := hZb_comm2 y hZb
                have h2 := hcomm_W_le y (Finset.sdiff_subset (Finset.mem_of_mem_erase hZb)) z0
                have heq : A.filter (R.Adj y) = W.filter (fun w => R.Adj y w ∧ R.Adj z0 w) := by ext w; simp only [A, Finset.mem_filter]; tauto
                exact hM2_of_A3 z0 y hz0X (Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_of_mem_erase hZb))) (by rw [heq]; omega),
            hsum_ge := by omega,
            hbonus1 := Or.inl (by omega),
            hbonus2 := Or.inl hX2_ge2
          }⟩
        · -- `r = 3, Z1 = ∅`: `z0 := xv i1`, `X1 := {xv i1}`, `X2 := Z` (`card = k - 3 >= 10`)!
          have hall_i1 : ∀ z ∈ Z, i1 ∈ Bz z := fun z hz => by
            by_contra h; exact hZ1 ⟨z, Finset.mem_sdiff.mpr ⟨hz, fun h0 => h (Finset.mem_filter.mp h0).2⟩⟩
          obtain ⟨y0, hy0Z, yg, hygZ, hy0g⟩ := exists_two_mem (by omega : 2 ≤ Z.card)
          let z0 := xv i1
          let A := W.filter (R.Adj z0)
          let Bset := W \ A
          have hA_ge : dW ≤ A.card := hX_Rdeg z0 (hxv_X i1)
          have hZ_A2 : ∀ z ∈ Z, (A.filter (R.Adj z)).card ≤ 2 := by
            intro z hz
            have h1 := (Finset.mem_filter.mp (hall_i1 z hz)).2; have h2 := hcomm_W_le z hz z0
            have heq : A.filter (R.Adj z) = W.filter (fun w => R.Adj z w ∧ R.Adj z0 w) := by ext w; simp only [A, Finset.mem_filter]; tauto
            rw [heq]; dsimp only [z0] at *; omega
          refine ⟨{
            z0 := z0, y0 := y0, ygood := yg, A := A, Bset := Bset, eA := A.card - dW,
            X1 := {z0}, X2 := Z, hz0X := hxv_X i1, hy0X := Finset.sdiff_subset hy0Z, hygX := Finset.sdiff_subset hygZ,
            hA_eq := rfl, hB_eq := rfl, heA_eq := by omega,
            heA_le := heA_bound z0 y0 (hxv_X i1) (Finset.sdiff_subset hy0Z) (hZ_A2 y0 hy0Z),
            hX1_sub := Finset.singleton_subset_iff.mpr (hxv_X i1), hX2_sub := Finset.sdiff_subset,
            hz0_X1 := Finset.mem_singleton_self _, hy0_X2 := hy0Z, hyg_X2 := hygZ, hyg_ne := fun _ => hy0g.symm,
            hy0_A2 := hZ_A2 y0 hy0Z, hyg_A2 := hZ_A2 yg hygZ,
            hX1_M1 := fun x hx => by
              rw [Finset.mem_singleton.mp hx]
              refine ⟨by rw [hself_B0 z0]; omega, by
                have : A.filter (R.Adj z0) = A := Finset.filter_true_of_mem (fun w hw => (Finset.mem_filter.mp hw).2)
                rw [this]; omega⟩,
            hX2_M2 := fun z hz => hM2_of_A3 z0 z (hxv_X i1) (Finset.sdiff_subset hz) (Nat.le_succ_of_le (hZ_A2 z hz)),
            hsum_ge := by simp [hZ_card]; omega,
            hbonus1 := Or.inr (by omega),
            hbonus2 := Or.inl (by omega)
          }⟩
      · -- Case `r = 2`: `P = (x1, w0, x2)`!
        have hr2_eq : r = 2 := by omega
        let i0 : Fin r := ⟨0, by omega⟩
        let i1 : Fin r := ⟨1, by omega⟩
        have hxv0_eq : xv i0 = x1 := Walk.getVert_zero p
        have hxv1_eq : xv i1 = x2 := by
          have : 2 * i1.val = p.length := by dsimp [i1]; omega
          dsimp only [xv]; rw [this]; exact Walk.getVert_length p
        -- No `z ∈ Z` can have `>= 2` common neighbours in `Wout` with BOTH `x1` and `x2` (else `x1 - u1 - z - u2 - x2` has length `4 > 2`)!
        have hZ_split : ∀ z ∈ Z, (Wout.filter (fun w => R.Adj z w ∧ R.Adj x1 w)).card ≤ 1 ∨
            (Wout.filter (fun w => R.Adj z w ∧ R.Adj x2 w)).card ≤ 1 := by
          intro z hz; by_contra hboth; push Not at hboth
          have hzX : z ∈ X := Finset.sdiff_subset hz
          obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (Wout.filter (fun w => R.Adj z w ∧ R.Adj x1 w)).card)
          obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by
            have := Finset.pred_card_le_card_erase (a := u1) (s := Wout.filter (fun w => R.Adj z w ∧ R.Adj x2 w))
            omega : 0 < ((Wout.filter (fun w => R.Adj z w ∧ R.Adj x2 w)).erase u1).card)
          have hu1O := (Finset.mem_filter.mp hu1).1
          have hu2O := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).1
          have h12 : u2 ≠ u1 := (Finset.mem_erase.mp hu2).1
          let l5 := [x1, u1, z, u2, x2]
          have hz_ne1 : z ≠ x1 := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hxv0_eq ▸ Finset.mem_image_of_mem xv (Finset.mem_univ _))
          have hz_ne2 : z ≠ x2 := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hxv1_eq ▸ Finset.mem_image_of_mem xv (Finset.mem_univ _))
          have hX_not_W : ∀ a ∈ X, ∀ b ∈ W, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
          have hl5_nd : l5.Nodup := by
            simp only [l5, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              not_false_eq_true, List.nodup_nil, and_true]
            exact ⟨⟨hX_not_W x1 hx1 u1 (Finset.mem_sdiff.mp hu1O).1, hz_ne1.symm, hX_not_W x1 hx1 u2 (Finset.mem_sdiff.mp hu2O).1, hx12⟩,
              ⟨(hX_not_W z hzX u1 (Finset.mem_sdiff.mp hu1O).1).symm, h12.symm, (hX_not_W x2 hx2 u1 (Finset.mem_sdiff.mp hu1O).1).symm⟩,
              ⟨hX_not_W z hzX u2 (Finset.mem_sdiff.mp hu2O).1, hz_ne2⟩, (hX_not_W x2 hx2 u2 (Finset.mem_sdiff.mp hu2O).1).symm⟩
          have hl5_ch : l5.IsChain F.Adj :=
            List.IsChain.cons_cons ⟨Or.inl ⟨hx1, (Finset.mem_sdiff.mp hu1O).1⟩, (Finset.mem_filter.mp hu1).2.2⟩
            (List.IsChain.cons_cons ⟨Or.inr ⟨(Finset.mem_sdiff.mp hu1O).1, hzX⟩, (Finset.mem_filter.mp hu1).2.1.symm⟩
            (List.IsChain.cons_cons ⟨Or.inl ⟨hzX, (Finset.mem_sdiff.mp hu2O).1⟩, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).2.1⟩
            (List.IsChain.cons_cons ⟨Or.inr ⟨(Finset.mem_sdiff.mp hu2O).1, hx2⟩, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).2.2.symm⟩
            (List.IsChain.singleton x2))))
          obtain ⟨p5, hp5_path, hp5_len⟩ := path_of_nodup_chain l5 (List.cons_ne_nil _ _) hl5_nd hl5_ch
          have hl5_hd : l5.head (List.cons_ne_nil _ _) = x1 := rfl
          have hl5_last : l5.getLast (List.cons_ne_nil _ _) = x2 := by
            simp only [l5, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
          have hle := hmax (p5.copy hl5_hd hl5_last) (by rw [Walk.isPath_def, Walk.support_copy]; exact hp5_path.support_nodup)
          rw [Walk.length_copy] at hle; simp only [l5, List.length_cons, List.length_nil] at hp5_len; omega
        let Z1 := Z.filter (fun z => (Wout.filter (fun w => R.Adj z w ∧ R.Adj x1 w)).card ≤ 1)
        let Z2 := Z \ Z1
        have hZ2_x2 : ∀ z ∈ Z2, (Wout.filter (fun w => R.Adj z w ∧ R.Adj x2 w)).card ≤ 1 := fun z hz =>
          (hZ_split z (Finset.sdiff_subset hz)).resolve_left (fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hz, h⟩))
        have hZ1_x1 : ∀ z ∈ Z1, (Wout.filter (fun w => R.Adj z w ∧ R.Adj x1 w)).card ≤ 1 := fun z hz => (Finset.mem_filter.mp hz).2
        -- Helper for `z0 = xi, X1 = {xi}, X2 = Zsub` (`Zsub ⊆ Z`, `2 <= Zsub.card`, `k - 2 <= 1 + Zsub.card`)!
        by_cases hZ2_le1 : Z2.card ≤ 1
        · -- `|Z1| >= k - 3 >= 10`: take `z0 = x1, X1 = {x1}, X2 = Z1` (every `z ∈ Z1` has `|N_R(z) ∩ A| <= 2`!)
          have hZ1_card : k - 3 ≤ Z1.card := by
            have := Finset.card_sdiff_of_subset (Finset.filter_subset (fun z => (Wout.filter (fun w => R.Adj z w ∧ R.Adj x1 w)).card ≤ 1) Z)
            dsimp only [Z1, Z2] at *; omega
          obtain ⟨y0, hy0, yg, hyg, hy0g⟩ := exists_two_mem (by omega : 2 ≤ Z1.card)
          let A := W.filter (R.Adj x1)
          let Bset := W \ A
          have hA_ge : dW ≤ A.card := hX_Rdeg x1 hx1
          have hZ1_A2 : ∀ z ∈ Z1, (A.filter (R.Adj z)).card ≤ 2 := fun z hz => by
            have h1 := hZ1_x1 z hz; have h2 := hcomm_W_le z (Finset.filter_subset _ _ hz) x1
            have heq : A.filter (R.Adj z) = W.filter (fun w => R.Adj z w ∧ R.Adj x1 w) := by ext w; simp only [A, Finset.mem_filter]; tauto
            rw [heq]; omega
          refine ⟨{
            z0 := x1, y0 := y0, ygood := yg, A := A, Bset := Bset, eA := A.card - dW,
            X1 := {x1}, X2 := Z1, hz0X := hx1,
            hy0X := Finset.sdiff_subset (Finset.filter_subset _ _ hy0),
            hygX := Finset.sdiff_subset (Finset.filter_subset _ _ hyg),
            hA_eq := rfl, hB_eq := rfl, heA_eq := by omega,
            heA_le := heA_bound x1 y0 hx1 (Finset.sdiff_subset (Finset.filter_subset _ _ hy0)) (hZ1_A2 y0 hy0),
            hX1_sub := Finset.singleton_subset_iff.mpr hx1,
            hX2_sub := (Finset.filter_subset _ _).trans Finset.sdiff_subset,
            hz0_X1 := Finset.mem_singleton_self _, hy0_X2 := hy0, hyg_X2 := hyg, hyg_ne := fun _ => hy0g.symm,
            hy0_A2 := hZ1_A2 y0 hy0, hyg_A2 := hZ1_A2 yg hyg,
            hX1_M1 := fun x hx => by
              rw [Finset.mem_singleton.mp hx]
              refine ⟨by rw [hself_B0 x1]; omega, by
                have : A.filter (R.Adj x1) = A := Finset.filter_true_of_mem (fun w hw => (Finset.mem_filter.mp hw).2)
                rw [this]; omega⟩,
            hX2_M2 := fun z hz => hM2_of_A3 x1 z hx1 (Finset.sdiff_subset (Finset.filter_subset _ _ hz)) (Nat.le_succ_of_le (hZ1_A2 z hz)),
            hsum_ge := by simp; omega,
            hbonus1 := Or.inr (by omega),
            hbonus2 := Or.inl (by omega)
          }⟩
        · by_cases hZ1_empty : ¬ Z1.Nonempty
          · -- `Z1 = ∅`, so `Z2 = Z` (`card = k - 2 >= 11`): take `z0 = x2, X1 = {x2}, X2 = Z2`!
            have hZ1_0 : Z1.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hZ1_empty)
            have hZ2_card : Z2.card = k - 2 := by
              have := Finset.card_sdiff_of_subset (Finset.filter_subset (fun z => (Wout.filter (fun w => R.Adj z w ∧ R.Adj x1 w)).card ≤ 1) Z)
              dsimp only [Z1, Z2] at *; omega
            obtain ⟨y0, hy0, yg, hyg, hy0g⟩ := exists_two_mem (by omega : 2 ≤ Z2.card)
            let A := W.filter (R.Adj x2)
            let Bset := W \ A
            have hA_ge : dW ≤ A.card := hX_Rdeg x2 hx2
            have hZ2_A2 : ∀ z ∈ Z2, (A.filter (R.Adj z)).card ≤ 2 := fun z hz => by
              have h1 := hZ2_x2 z hz; have h2 := hcomm_W_le z (Finset.sdiff_subset hz) x2
              have heq : A.filter (R.Adj z) = W.filter (fun w => R.Adj z w ∧ R.Adj x2 w) := by ext w; simp only [A, Finset.mem_filter]; tauto
              rw [heq]; omega
            refine ⟨{
              z0 := x2, y0 := y0, ygood := yg, A := A, Bset := Bset, eA := A.card - dW,
              X1 := {x2}, X2 := Z2, hz0X := hx2,
              hy0X := Finset.sdiff_subset (Finset.sdiff_subset hy0),
              hygX := Finset.sdiff_subset (Finset.sdiff_subset hyg),
              hA_eq := rfl, hB_eq := rfl, heA_eq := by omega,
              heA_le := heA_bound x2 y0 hx2 (Finset.sdiff_subset (Finset.sdiff_subset hy0)) (hZ2_A2 y0 hy0),
              hX1_sub := Finset.singleton_subset_iff.mpr hx2,
              hX2_sub := Finset.sdiff_subset.trans Finset.sdiff_subset,
              hz0_X1 := Finset.mem_singleton_self _, hy0_X2 := hy0, hyg_X2 := hyg, hyg_ne := fun _ => hy0g.symm,
              hy0_A2 := hZ2_A2 y0 hy0, hyg_A2 := hZ2_A2 yg hyg,
              hX1_M1 := fun x hx => by
                rw [Finset.mem_singleton.mp hx]
                refine ⟨by rw [hself_B0 x2]; omega, by
                  have : A.filter (R.Adj x2) = A := Finset.filter_true_of_mem (fun w hw => (Finset.mem_filter.mp hw).2)
                  rw [this]; omega⟩,
              hX2_M2 := fun z hz => hM2_of_A3 x2 z hx2 (Finset.sdiff_subset (Finset.sdiff_subset hz)) (Nat.le_succ_of_le (hZ2_A2 z hz)),
              hsum_ge := by simp; omega,
              hbonus1 := Or.inl (by simp; omega),
              hbonus2 := Or.inl (by omega)
            }⟩
          · -- `Z1.Nonempty` AND `2 <= Z2.card`!
            push Not at hZ1_empty hZ2_le1
            by_cases hex_z1s : ∃ z1s ∈ Z1, 3 ≤ (Wout.filter (fun w => R.Adj z1s w ∧ R.Adj x2 w)).card
            · -- `z1s ∈ Z1` has `>= 3` common neighbours with `x2` in `Wout`:
              -- then EVERY `z2 ∈ Z2` has ZERO common neighbours with `z1s` in `Wout`!
              obtain ⟨z1s, hz1s, hz1s_ge3⟩ := hex_z1s
              have hz1sZ : z1s ∈ Z := Finset.filter_subset _ _ hz1s
              have hz1sX : z1s ∈ X := Finset.sdiff_subset hz1sZ
              have hdisj_z2_z1s : ∀ z2 ∈ Z2, (Wout.filter (fun w => R.Adj z2 w ∧ R.Adj z1s w)).card = 0 := by
                intro z2 hz2; by_contra hne0
                have hpos : 0 < (Wout.filter (fun w => R.Adj z2 w ∧ R.Adj z1s w)).card := by omega
                obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hpos
                have hz2Z : z2 ∈ Z := Finset.sdiff_subset hz2
                have hz2X : z2 ∈ X := Finset.sdiff_subset hz2Z
                have hz21 : z2 ≠ z1s := fun h => (Finset.mem_sdiff.mp hz2).2 (h ▸ hz1s)
                have hS1_ge2 : 2 ≤ (Wout.filter (fun w => R.Adj z2 w ∧ R.Adj x1 w)).card := by
                  have := (Finset.mem_sdiff.mp hz2).2; simp only [Z1, Finset.mem_filter] at this; push Not at this; exact this hz2Z
                obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by
                  have := Finset.pred_card_le_card_erase (a := u0) (s := Wout.filter (fun w => R.Adj z2 w ∧ R.Adj x1 w))
                  omega : 0 < ((Wout.filter (fun w => R.Adj z2 w ∧ R.Adj x1 w)).erase u0).card)
                obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by
                  have := Finset.pred_card_le_card_erase (a := u1) (s := (Wout.filter (fun w => R.Adj z1s w ∧ R.Adj x2 w)).erase u0)
                  have := Finset.pred_card_le_card_erase (a := u0) (s := Wout.filter (fun w => R.Adj z1s w ∧ R.Adj x2 w))
                  omega : 0 < (((Wout.filter (fun w => R.Adj z1s w ∧ R.Adj x2 w)).erase u0).erase u1).card)
                have hu0O := (Finset.mem_filter.mp hu0).1
                have hu1O := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu1)).1
                have hu2O := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu2))).1
                have h01 : u1 ≠ u0 := (Finset.mem_erase.mp hu1).1
                have h02 : u2 ≠ u0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu2)).1
                have h12 : u2 ≠ u1 := (Finset.mem_erase.mp hu2).1
                let l7 := [x1, u1, z2, u0, z1s, u2, x2]
                have hX_not_W : ∀ a ∈ X, ∀ b ∈ W, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
                have hz_ne_x : ∀ z' ∈ Z, ∀ i : Fin r, z' ≠ xv i := fun z' hz' i h =>
                  (Finset.mem_sdiff.mp hz').2 (h ▸ Finset.mem_image_of_mem xv (Finset.mem_univ _))
                have hl7_nd : l7.Nodup := by
                  simp only [l7, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    not_false_eq_true, List.nodup_nil, and_true]
                  exact ⟨⟨hX_not_W x1 hx1 u1 (Finset.mem_sdiff.mp hu1O).1, (hxv0_eq ▸ hz_ne_x z2 hz2Z i0).symm,
                    hX_not_W x1 hx1 u0 (Finset.mem_sdiff.mp hu0O).1, (hxv0_eq ▸ hz_ne_x z1s hz1sZ i0).symm,
                    hX_not_W x1 hx1 u2 (Finset.mem_sdiff.mp hu2O).1, hx12⟩,
                    ⟨(hX_not_W z2 hz2X u1 (Finset.mem_sdiff.mp hu1O).1).symm, h01,
                    (hX_not_W z1s hz1sX u1 (Finset.mem_sdiff.mp hu1O).1).symm, h12.symm,
                    (hX_not_W x2 hx2 u1 (Finset.mem_sdiff.mp hu1O).1).symm⟩,
                    ⟨hX_not_W z2 hz2X u0 (Finset.mem_sdiff.mp hu0O).1, hz21,
                    hX_not_W z2 hz2X u2 (Finset.mem_sdiff.mp hu2O).1, hxv1_eq ▸ hz_ne_x z2 hz2Z i1⟩,
                    ⟨(hX_not_W z1s hz1sX u0 (Finset.mem_sdiff.mp hu0O).1).symm, h02.symm,
                    (hX_not_W x2 hx2 u0 (Finset.mem_sdiff.mp hu0O).1).symm⟩,
                    ⟨hX_not_W z1s hz1sX u2 (Finset.mem_sdiff.mp hu2O).1, hxv1_eq ▸ hz_ne_x z1s hz1sZ i1⟩,
                    (hX_not_W x2 hx2 u2 (Finset.mem_sdiff.mp hu2O).1).symm⟩
                have hl7_ch : l7.IsChain F.Adj :=
                  List.IsChain.cons_cons ⟨Or.inl ⟨hx1, (Finset.mem_sdiff.mp hu1O).1⟩, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu1)).2.2⟩
                  (List.IsChain.cons_cons ⟨Or.inr ⟨(Finset.mem_sdiff.mp hu1O).1, hz2X⟩, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu1)).2.1.symm⟩
                  (List.IsChain.cons_cons ⟨Or.inl ⟨hz2X, (Finset.mem_sdiff.mp hu0O).1⟩, (Finset.mem_filter.mp hu0).2.1⟩
                  (List.IsChain.cons_cons ⟨Or.inr ⟨(Finset.mem_sdiff.mp hu0O).1, hz1sX⟩, (Finset.mem_filter.mp hu0).2.2.symm⟩
                  (List.IsChain.cons_cons ⟨Or.inl ⟨hz1sX, (Finset.mem_sdiff.mp hu2O).1⟩, (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu2))).2.1⟩
                  (List.IsChain.cons_cons ⟨Or.inr ⟨(Finset.mem_sdiff.mp hu2O).1, hx2⟩, (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu2))).2.2.symm⟩
                  (List.IsChain.singleton x2))))))
                obtain ⟨p7, hp7_path, hp7_len⟩ := path_of_nodup_chain l7 (List.cons_ne_nil _ _) hl7_nd hl7_ch
                have hl7_hd : l7.head (List.cons_ne_nil _ _) = x1 := rfl
                have hl7_last : l7.getLast (List.cons_ne_nil _ _) = x2 := by
                  simp only [l7, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
                have hle := hmax (p7.copy hl7_hd hl7_last) (by rw [Walk.isPath_def, Walk.support_copy]; exact hp7_path.support_nodup)
                rw [Walk.length_copy] at hle; simp only [l7, List.length_cons, List.length_nil] at hp7_len; omega
              -- Take `z0 := x1, y0 := z1s, X1 := insert x1 Z2, X2 := Z1`!
              let A := W.filter (R.Adj x1)
              let Bset := W \ A
              have hA_ge : dW ≤ A.card := hX_Rdeg x1 hx1
              have hZ1_A2 : ∀ z ∈ Z1, (A.filter (R.Adj z)).card ≤ 2 := fun z hz => by
                have h1 := hZ1_x1 z hz; have h2 := hcomm_W_le z (Finset.filter_subset _ _ hz) x1
                have heq : A.filter (R.Adj z) = W.filter (fun w => R.Adj z w ∧ R.Adj x1 w) := by ext w; simp only [A, Finset.mem_filter]; tauto
                rw [heq]; omega
              have hex_yg : ∃ yg ∈ Z1, (2 ≤ Z1.card → yg ≠ z1s) := by
                by_cases h2 : 2 ≤ Z1.card
                · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz1s]; omega : 0 < (Z1.erase z1s).card)
                  exact ⟨y, Finset.mem_of_mem_erase hy, fun _ => (Finset.mem_erase.mp hy).1⟩
                · exact ⟨z1s, hz1s, fun h => absurd h h2⟩
              obtain ⟨yg, hygZ1, hyg_ne⟩ := hex_yg
              have hx1_notZ2 : x1 ∉ Z2 := fun h => (Finset.mem_sdiff.mp (Finset.sdiff_subset h)).2
                (hxv0_eq ▸ Finset.mem_image_of_mem xv (Finset.mem_univ _))
              have hZ2_B3 : ∀ z2 ∈ Z2, (Bset.filter (R.Adj z2)).card ≤ g + 3 - (A.card - dW) := by
                intro z2 hz2
                -- `|N_R(z2) ∩ N_R(z1s) ∩ W| <= 1` and `|Bset \ N_R(z1s)| <= g + 2 - eA`!
                have hcomm1 : (W.filter (fun w => R.Adj z2 w ∧ R.Adj z1s w)).card ≤ 1 := by
                  have h1 := hdisj_z2_z1s z2 hz2; have h2 := hcomm_W_le z2 (Finset.sdiff_subset hz2) z1s; omega
                have hA_le_W : A.card ≤ W.card := Finset.card_le_card (Finset.filter_subset _ _)
                have hB_card : Bset.card = W.card - A.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
                have hz1s_B : dW - 2 ≤ (Bset.filter (R.Adj z1s)).card := by
                  have hsub : W.filter (R.Adj z1s) ⊆ A.filter (R.Adj z1s) ∪ Bset.filter (R.Adj z1s) := by
                    intro w hw; by_cases hA : w ∈ A
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp hw).2⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hA⟩, (Finset.mem_filter.mp hw).2⟩)
                  have h1 := hX_Rdeg z1s hz1sX; have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
                  have h3 := hZ1_A2 z1s hz1s; omega
                have hz1s_le_B : (Bset.filter (R.Adj z1s)).card ≤ Bset.card := Finset.card_le_card (Finset.filter_subset _ _)
                have hsub : Bset.filter (R.Adj z2) ⊆ (Bset \ Bset.filter (R.Adj z1s)) ∪ W.filter (fun w => R.Adj z2 w ∧ R.Adj z1s w) := by
                  intro w hw; have ⟨hwB, hR⟩ := Finset.mem_filter.mp hw
                  by_cases h1 : R.Adj z1s w
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hwB).1, hR, h1⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwB, fun h => h1 (Finset.mem_filter.mp h).2⟩)
                have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
                rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at h1; omega
              have hZ12_card : Z1.card + Z2.card = k - 2 := by
                have := Finset.card_sdiff_of_subset (Finset.filter_subset (fun z => (Wout.filter (fun w => R.Adj z w ∧ R.Adj x1 w)).card ≤ 1) Z)
                dsimp only [Z1, Z2] at *; omega
              refine ⟨{
                z0 := x1, y0 := z1s, ygood := yg, A := A, Bset := Bset, eA := A.card - dW,
                X1 := insert x1 Z2, X2 := Z1, hz0X := hx1, hy0X := hz1sX,
                hygX := Finset.sdiff_subset (Finset.filter_subset _ _ hygZ1),
                hA_eq := rfl, hB_eq := rfl, heA_eq := by omega,
                heA_le := heA_bound x1 z1s hx1 hz1sX (hZ1_A2 z1s hz1s),
                hX1_sub := Finset.insert_subset_iff.mpr ⟨hx1, Finset.sdiff_subset.trans Finset.sdiff_subset⟩,
                hX2_sub := (Finset.filter_subset _ _).trans Finset.sdiff_subset,
                hz0_X1 := Finset.mem_insert_self _ _, hy0_X2 := hz1s, hyg_X2 := hygZ1, hyg_ne := hyg_ne,
                hy0_A2 := hZ1_A2 z1s hz1s, hyg_A2 := hZ1_A2 yg hygZ1,
                hX1_M1 := fun x hx => by
                  rcases Finset.mem_insert.mp hx with hxx | hxZ2
                  · rw [hxx]; refine ⟨by rw [hself_B0 x1]; omega, by
                      have : A.filter (R.Adj x1) = A := Finset.filter_true_of_mem (fun w hw => (Finset.mem_filter.mp hw).2)
                      rw [this]; omega⟩
                  · have hcomm2 : (W.filter (fun w => R.Adj x w ∧ R.Adj z1s w)).card ≤ 2 := by
                      have h1 := hdisj_z2_z1s x hxZ2; have h2 := hcomm_W_le x (Finset.sdiff_subset hxZ2) z1s; omega
                    exact hM1_of_common x1 z1s hx1 hz1sX x (Finset.sdiff_subset (Finset.sdiff_subset hxZ2)) (hZ1_A2 z1s hz1s) hcomm2,
                hX2_M2 := fun z hz => hM2_of_A3 x1 z hx1 (Finset.sdiff_subset (Finset.filter_subset _ _ hz)) (Nat.le_succ_of_le (hZ1_A2 z hz)),
                hsum_ge := by rw [Finset.card_insert_of_notMem hx1_notZ2]; omega,
                hbonus1 := Or.inl (by rw [Finset.card_insert_of_notMem hx1_notZ2]; omega),
                hbonus2 := Or.inr (fun x hx => by
                  rcases Finset.mem_insert.mp hx with hxx | hxZ2
                  · rw [hxx, hself_B0 x1]; omega
                  · exact hZ2_B3 x hxZ2)
              }⟩
            · -- Every `z1 ∈ Z1` has `|N_R(z1) ∩ N_R(x2) ∩ Wout| <= 2` AND `2 <= Z2.card`!
              -- Take `z0 := x2, X1 := {x2}, X2 := Z` (`y0, ygood ∈ Z2` BOTH have `|N_R(·) ∩ A| <= 2`!)
              push Not at hex_z1s
              obtain ⟨y0, hy0, yg, hyg, hy0g⟩ := exists_two_mem hZ2_le1
              let A := W.filter (R.Adj x2)
              let Bset := W \ A
              have hA_ge : dW ≤ A.card := hX_Rdeg x2 hx2
              have hZ2_A2 : ∀ z ∈ Z2, (A.filter (R.Adj z)).card ≤ 2 := fun z hz => by
                have h1 := hZ2_x2 z hz; have h2 := hcomm_W_le z (Finset.sdiff_subset hz) x2
                have heq : A.filter (R.Adj z) = W.filter (fun w => R.Adj z w ∧ R.Adj x2 w) := by ext w; simp only [A, Finset.mem_filter]; tauto
                rw [heq]; omega
              have hZ_A3 : ∀ z ∈ Z, (A.filter (R.Adj z)).card ≤ 3 := fun z hz => by
                by_cases h1 : z ∈ Z1
                · have hc := hex_z1s z h1; have h2 := hcomm_W_le z hz x2
                  have heq : A.filter (R.Adj z) = W.filter (fun w => R.Adj z w ∧ R.Adj x2 w) := by ext w; simp only [A, Finset.mem_filter]; tauto
                  rw [heq]; omega
                · have := hZ2_A2 z (Finset.mem_sdiff.mpr ⟨hz, h1⟩); omega
              refine ⟨{
                z0 := x2, y0 := y0, ygood := yg, A := A, Bset := Bset, eA := A.card - dW,
                X1 := {x2}, X2 := Z, hz0X := hx2,
                hy0X := Finset.sdiff_subset (Finset.sdiff_subset hy0),
                hygX := Finset.sdiff_subset (Finset.sdiff_subset hyg),
                hA_eq := rfl, hB_eq := rfl, heA_eq := by omega,
                heA_le := heA_bound x2 y0 hx2 (Finset.sdiff_subset (Finset.sdiff_subset hy0)) (hZ2_A2 y0 hy0),
                hX1_sub := Finset.singleton_subset_iff.mpr hx2, hX2_sub := Finset.sdiff_subset,
                hz0_X1 := Finset.mem_singleton_self _,
                hy0_X2 := Finset.sdiff_subset hy0, hyg_X2 := Finset.sdiff_subset hyg,
                hyg_ne := fun _ => hy0g.symm,
                hy0_A2 := hZ2_A2 y0 hy0, hyg_A2 := hZ2_A2 yg hyg,
                hX1_M1 := fun x hx => by
                  rw [Finset.mem_singleton.mp hx]
                  refine ⟨by rw [hself_B0 x2]; omega, by
                    have : A.filter (R.Adj x2) = A := Finset.filter_true_of_mem (fun w hw => (Finset.mem_filter.mp hw).2)
                    rw [this]; omega⟩,
                hX2_M2 := fun z hz => hM2_of_A3 x2 z hx2 (Finset.sdiff_subset hz) (hZ_A3 z hz),
                hsum_ge := by simp [hZ_card]; omega,
                hbonus1 := Or.inl (by simp [hZ_card]; omega),
                hbonus2 := Or.inl (by omega)
              }⟩


end Thm2Thm41B1

/- === Bundled (private) from Thm2_Thm41_Arith.lean === -/

namespace Thm2Thm41Arith

open Finset

/- ### 1. Branch parameter extraction (all 4 branches of Theorem 4.1) -/

/-- The 4-branch parameter condition from `def H3`. -/
private def ValidBranch (k s m h : ℕ) : Prop :=
  13 ≤ k ∧ h ≤ 1 ∧ 2 * k + 3 ≤ s ∧ s ≤ 3 * k ∧ 2 * k + 1 ≤ m ∧
  ((17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * s) ∨
   (k = 13 ∧ s = 37 ∧ m = 29 ∧ h = 0) ∨
   (k ∈ ({14, 15, 16} : Finset ℕ) ∧ s = 3 * k ∧ h = 1) ∨
   (k = 13 ∧ s = 38 ∧ m = 29))

private lemma validBranch_of_H3 {k s m : ℕ} (hk13 : 13 ≤ k)
    (hbr :
      (17 ≤ k ∧ ∃ a : ℕ, 2 * k + 1 < a ∧ a ≤ s ∧ s ≤ 3 * k ∧
        m = 8 * k + 1 - (a + s) ∧
        (8 * k + 1) * (8 * k) ≤ 6 * (a * s + k * m)) ∨
      (k = 13 ∧ s = 37 ∧ m = 29) ∨
      (k ∈ ({14, 15, 16} : Finset ℕ) ∧ s = 3 * k ∧ 2 * k + 1 ≤ m) ∨
      (k = 13 ∧ s = 38 ∧ m = 29)) :
    ∃ h : ℕ, (h = 0 → k = 13 ∧ s = 37 ∧ m = 29) ∧ ValidBranch k s m h := by
  rcases hbr with ⟨hk17, a, ha_gt, ha_le, hs_le, hm_eq, hdens⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hk_in, hs_eq, hm_ge⟩ | ⟨rfl, rfl, rfl⟩
  · have ha_sum : a + s ≤ 8 * k + 1 := by omega
    have h29 : 29 * k + 1 ≤ 10 * s := by
      by_contra hlt; push Not at hlt
      have h1 : (8 * k + 1) * (8 * k) ≤ 6 * (s * s + k * (8 * k + 1 - 2 * s)) := by
        have hstep : a * s + k * (8 * k + 1 - (a + s)) ≤ s * s + k * (8 * k + 1 - 2 * s) := by
          zify [ha_sum, show 2 * s ≤ 8 * k + 1 by omega]
          have hka : (k : ℤ) ≤ (s : ℤ) := by omega
          have has : (a : ℤ) ≤ (s : ℤ) := by omega
          nlinarith
        rw [hm_eq] at hdens; omega
      zify [show 2 * s ≤ 8 * k + 1 by omega] at h1
      have hltZ : 10 * (s : ℤ) ≤ 29 * (k : ℤ) := by omega
      have hkZ : (17 : ℤ) ≤ (k : ℤ) := by omega
      have hsZ : (2 * k + 2 : ℤ) ≤ (s : ℤ) := by omega
      nlinarith
    exact ⟨1, fun h => by omega, hk13, le_rfl, by omega, hs_le, by omega, Or.inl ⟨hk17, rfl, h29⟩⟩
  · exact ⟨0, fun _ => ⟨rfl, rfl, rfl⟩, by omega, by omega, by omega, by omega, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · have hks : k = 14 ∨ k = 15 ∨ k = 16 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in; exact hk_in
    exact ⟨1, fun h => by omega, hk13, le_rfl, by omega, by omega, hm_ge, Or.inr (Or.inr (Or.inl ⟨hk_in, hs_eq, rfl⟩))⟩
  · exact ⟨1, fun h => by omega, by omega, le_rfl, by omega, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

/- ### 2. Outcome A arithmetic (`harith_step3` and `harith_step4`) for ALL `k >= 13` -/

private def checkOA3 (k s h vr cgr : ℕ) : Bool :=
  let d0 := (s - h + 1) / 2
  if k * d0 ≤ k * vr + (s - vr) then
    let v0p := s - vr - cgr
    let nb_min := if h = 0 then k - 1 else (k + 1) / 2 - 1
    let sig := max 2 ((2 * k - vr + 1) / 2)
    let dr1 := v0p / nb_min
    let drs := v0p / (nb_min - 1)
    let drm := v0p / (k - sig + 1)
    let extra := if sig = 2 then dr1 + drs
                 else if sig = 3 then max dr1 drs + drm
                 else max (max dr1 drs + drm) (2 * drm)
    decide (k + 2 ≤ vr ∧ sig ≤ k - 1 ∧ 2 * sig + 3 ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ vr + 2 * sig + 1 ∧
      2 + (sig - 2) + 2 * h + extra < v0p)
  else true

private def checkOA4 (k s h vr cgr cr : ℕ) : Bool :=
  let d0 := (s - h + 1) / 2
  if k * d0 ≤ k * vr + (s - vr) then
    let v0 := s - vr
    let vrpp := vr - cr
    let v0pp := v0 - cgr - (1 - cr)
    if v0pp ≤ k then
      decide (3 ≤ v0pp ∧ k ≤ vrpp ∧ v0 < 2 * v0pp ∧ 2 ≤ d0 - 1 - cr ∧
        (k + 1 - v0pp = 1 ∨
         (k + 1 - v0pp = 2 ∧ (vrpp - 2) + 1 ≤ 2 * (d0 - 3 - cr)) ∨
         (3 ≤ k + 1 - v0pp ∧ (vrpp - 2) + 2 ≤ 2 * (d0 - 3 - cr) ∧
          (vrpp - 2) + 2 + (k - v0pp) * (k + 1 - v0pp) < (k - v0pp) * (d0 - 3 - cr + 2) + (k + 1 - v0pp))))
    else true
  else true

private def checkOA_ksh (k s h : ℕ) : Bool :=
  let vr_lo := k
  (List.range (2 * k + 1 - vr_lo)).all (fun dv =>
    let vr := vr_lo + dv
    (List.range (h + 1)).all (fun cgr =>
      checkOA3 k s h vr cgr &&
      checkOA4 k s h vr cgr 0 &&
      checkOA4 k s h vr cgr 1))

private def checkOA_small : Bool :=
  checkOA_ksh 13 37 0 &&
  checkOA_ksh 13 38 1 &&
  checkOA_ksh 14 42 1 &&
  checkOA_ksh 15 45 1 &&
  checkOA_ksh 16 48 1 &&
  (List.range 23).all (fun i =>
    let k := i + 17
    let s_lo := (29 * k + 10) / 10
    (List.range (3 * k + 1 - s_lo)).all (fun ds =>
      checkOA_ksh k (s_lo + ds) 1))

private lemma checkOA_small_true : checkOA_small = true := by decide

private lemma checkOA_ksh_sound {k s h : ℕ} (hk13 : 13 ≤ k) (hh1 : h ≤ 1)
    (hs_ge : 2 * k + 11 ≤ s) (hs_le : s ≤ 3 * k) (hok : checkOA_ksh k s h = true) :
    (∀ vr cgr : ℕ,
      k * ((s - h + 1) / 2) ≤ k * vr + (s - vr) → vr ≤ 2 * k → cgr ≤ h →
      let v0p := s - vr - cgr
      let nb_min := if h = 0 then k - 1 else (k + 1) / 2 - 1
      let sig := max 2 ((2 * k - vr + 1) / 2)
      let dr1 := v0p / nb_min
      let drs := v0p / (nb_min - 1)
      let drm := v0p / (k - sig + 1)
      let extra := if sig = 2 then dr1 + drs
                   else if sig = 3 then max dr1 drs + drm
                   else max (max dr1 drs + drm) (2 * drm)
      k + 2 ≤ vr ∧ sig ≤ k - 1 ∧ 2 * sig + 3 ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ vr + 2 * sig + 1 ∧
      2 + (sig - 2) + 2 * h + extra < v0p) ∧
    (∀ vr cgr cr : ℕ,
      k * ((s - h + 1) / 2) ≤ k * vr + (s - vr) → vr ≤ 2 * k → cgr ≤ h → cr ≤ 1 →
      let v0 := s - vr
      let vrpp := vr - cr
      let v0pp := v0 - cgr - (1 - cr)
      v0pp ≤ k →
      3 ≤ v0pp ∧ k ≤ vrpp ∧ v0 < 2 * v0pp ∧ 2 ≤ (s - h + 1) / 2 - 1 - cr ∧
      (k + 1 - v0pp = 1 ∨
       (k + 1 - v0pp = 2 ∧ (vrpp - 2) + 1 ≤ 2 * ((s - h + 1) / 2 - 3 - cr)) ∨
       (3 ≤ k + 1 - v0pp ∧ (vrpp - 2) + 2 ≤ 2 * ((s - h + 1) / 2 - 3 - cr) ∧
        (vrpp - 2) + 2 + (k - v0pp) * (k + 1 - v0pp) < (k - v0pp) * ((s - h + 1) / 2 - 3 - cr + 2) + (k + 1 - v0pp)))) := by
  have hvr_ge_k : ∀ vr, k * ((s - h + 1) / 2) ≤ k * vr + (s - vr) → k ≤ vr := by
    intro vr hdeg; by_contra hlt; push Not at hlt
    have h1 : k * vr ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    have h2 : k * (k + 5) ≤ k * ((s - h + 1) / 2) := Nat.mul_le_mul_left k (by omega)
    have : k * (k - 1) + s < k * (k + 5) := by
      zify [show 1 ≤ k by omega]; nlinarith
    omega
  have h1 : ∀ vr, k ≤ vr → vr ≤ 2 * k → ∀ cgr ≤ h,
      checkOA3 k s h vr cgr = true ∧ checkOA4 k s h vr cgr 0 = true ∧ checkOA4 k s h vr cgr 1 = true := by
    intro vr hvr1 hvr2 cgr hcgr
    have hvr' := (List.all_eq_true.mp hok) (vr - k) (List.mem_range.mpr (by omega))
    have hcgr' := (List.all_eq_true.mp hvr') cgr (List.mem_range.mpr (by omega))
    have heq : k + (vr - k) = vr := by omega
    simp only [heq, Bool.and_eq_true] at hcgr'
    exact ⟨hcgr'.1.1, hcgr'.1.2, hcgr'.2⟩
  constructor
  · intro vr cgr hdeg hvr hcgr
    have hc := (h1 vr (hvr_ge_k vr hdeg) hvr cgr hcgr).1
    unfold checkOA3 at hc
    rw [if_pos hdeg] at hc
    exact of_decide_eq_true hc
  · intro vr cgr cr hdeg hvr hcgr hcr v0 vrpp v0pp hv0pp
    have hcr01 : cr = 0 ∨ cr = 1 := by omega
    rcases hcr01 with rfl | rfl
    · have hc := (h1 vr (hvr_ge_k vr hdeg) hvr cgr hcgr).2.1
      unfold checkOA4 at hc
      rw [if_pos hdeg, if_pos hv0pp] at hc
      exact of_decide_eq_true hc
    · have hc := (h1 vr (hvr_ge_k vr hdeg) hvr cgr hcgr).2.2
      unfold checkOA4 at hc
      rw [if_pos hdeg, if_pos hv0pp] at hc
      exact of_decide_eq_true hc

private lemma arith_outcome_A {k s m h : ℕ} (hvb : ValidBranch k s m h) :
    (∀ vr cgr : ℕ,
      k * ((s - h + 1) / 2) ≤ k * vr + (s - vr) → vr ≤ 2 * k → cgr ≤ h →
      let v0p := s - vr - cgr
      let nb_min := if h = 0 then k - 1 else (k + 1) / 2 - 1
      let sig := max 2 ((2 * k - vr + 1) / 2)
      let dr1 := v0p / nb_min
      let drs := v0p / (nb_min - 1)
      let drm := v0p / (k - sig + 1)
      let extra := if sig = 2 then dr1 + drs
                   else if sig = 3 then max dr1 drs + drm
                   else max (max dr1 drs + drm) (2 * drm)
      k + 2 ≤ vr ∧ sig ≤ k - 1 ∧ 2 * sig + 3 ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ vr + 2 * sig + 1 ∧
      2 + (sig - 2) + 2 * h + extra < v0p) ∧
    (∀ vr cgr cr : ℕ,
      k * ((s - h + 1) / 2) ≤ k * vr + (s - vr) → vr ≤ 2 * k → cgr ≤ h → cr ≤ 1 →
      let v0 := s - vr
      let vrpp := vr - cr
      let v0pp := v0 - cgr - (1 - cr)
      v0pp ≤ k →
      3 ≤ v0pp ∧ k ≤ vrpp ∧ v0 < 2 * v0pp ∧ 2 ≤ (s - h + 1) / 2 - 1 - cr ∧
      (k + 1 - v0pp = 1 ∨
       (k + 1 - v0pp = 2 ∧ (vrpp - 2) + 1 ≤ 2 * ((s - h + 1) / 2 - 3 - cr)) ∨
       (3 ≤ k + 1 - v0pp ∧ (vrpp - 2) + 2 ≤ 2 * ((s - h + 1) / 2 - 3 - cr) ∧
        (vrpp - 2) + 2 + (k - v0pp) * (k + 1 - v0pp) < (k - v0pp) * ((s - h + 1) / 2 - 3 - cr + 2) + (k + 1 - v0pp)))) := by
  have hall := checkOA_small_true
  unfold checkOA_small at hall
  simp only [Bool.and_eq_true] at hall
  rcases hvb with ⟨hk13, hh1, hs_ge, hs_le, hm_ge, hbr⟩
  rcases hbr with ⟨hk17, rfl, h29⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hk_in, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · by_cases hk40 : k < 40
    · have hi : k - 17 ∈ List.range 23 := List.mem_range.mpr (by omega)
      have h1 := List.all_eq_true.mp hall.2 (k - 17) hi
      have heq1 : k - 17 + 17 = k := by omega
      simp only [heq1] at h1
      have hs_lo_le : (29 * k + 10) / 10 ≤ s := by omega
      have h2 := List.all_eq_true.mp h1 (s - (29 * k + 10) / 10) (List.mem_range.mpr (by omega))
      have heq2 : (29 * k + 10) / 10 + (s - (29 * k + 10) / 10) = s := by omega
      rw [heq2] at h2
      exact checkOA_ksh_sound hk13 le_rfl (by omega) hs_le h2
    · -- Closed-form proof for `k >= 40, h = 1, 29 * k + 1 <= 10 * s, s <= 3 * k`!
      push Not at hk40
      have hd0_eq : (s - 1 + 1) / 2 = s / 2 := by congr 1; omega
      have hvr_lb : ∀ vr, k * (s / 2) ≤ k * vr + (s - vr) → vr ≤ 2 * k → 14 * k ≤ 10 * vr := by
        intro vr hdeg hvr
        by_contra hlt; push Not at hlt
        let d0 := s / 2
        have hsd : s - 1 ≤ 2 * d0 := by omega
        have : 20 * (k * vr + (s - vr)) < 20 * (k * d0) := by
          zify [show vr ≤ s by omega]
          have h1 : 10 * (vr : ℤ) ≤ 14 * (k : ℤ) - 1 := by omega
          have h2 : 29 * (k : ℤ) + 1 ≤ 10 * (s : ℤ) := by omega
          have h3 : (s : ℤ) - 1 ≤ 2 * (d0 : ℤ) := by omega
          have h4 : (40 : ℤ) ≤ (k : ℤ) := by omega
          nlinarith
        dsimp only [d0] at this; omega
      constructor
      · intro vr cgr hdeg hvr hcgr
        rw [hd0_eq] at hdeg
        have hvr14 := hvr_lb vr hdeg hvr
        dsimp only
        have hnb : (k + 1) / 2 - 1 ≥ 19 := by omega
        have hsig_le : 10 * max 2 ((2 * k - vr + 1) / 2) ≤ 3 * k + 10 := by omega
        have hv0p_ge : s - vr - cgr ≥ s - vr - 1 := by omega
        have hdr1 : (s - vr - cgr) / ((k + 1) / 2 - 1) ≤ (s - vr - cgr) / 18 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hdrs : (s - vr - cgr) / ((k + 1) / 2 - 1 - 1) ≤ (s - vr - cgr) / 18 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hdrm : (s - vr - cgr) / (k - max 2 ((2 * k - vr + 1) / 2) + 1) ≤ (s - vr - cgr) / 18 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hextra : (if max 2 ((2 * k - vr + 1) / 2) = 2 then
              (s - vr - cgr) / ((k + 1) / 2 - 1) + (s - vr - cgr) / ((k + 1) / 2 - 1 - 1)
            else if max 2 ((2 * k - vr + 1) / 2) = 3 then
              max ((s - vr - cgr) / ((k + 1) / 2 - 1)) ((s - vr - cgr) / ((k + 1) / 2 - 1 - 1)) +
                (s - vr - cgr) / (k - max 2 ((2 * k - vr + 1) / 2) + 1)
            else max (max ((s - vr - cgr) / ((k + 1) / 2 - 1)) ((s - vr - cgr) / ((k + 1) / 2 - 1 - 1)) +
                (s - vr - cgr) / (k - max 2 ((2 * k - vr + 1) / 2) + 1))
              (2 * ((s - vr - cgr) / (k - max 2 ((2 * k - vr + 1) / 2) + 1)))) ≤
            2 * ((s - vr - cgr) / 18) := by
          split_ifs <;> omega
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        simp only [show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte]
        omega
      · intro vr cgr cr hdeg hvr hcgr hcr v0 vrpp v0pp hv0pp
        rw [hd0_eq] at hdeg ⊢
        have hvr14 := hvr_lb vr hdeg hvr
        dsimp only [v0, vrpp, v0pp] at hv0pp ⊢
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        by_cases ht1 : k + 1 - (s - vr - cgr - (1 - cr)) = 1
        · exact Or.inl ht1
        · by_cases ht2 : k + 1 - (s - vr - cgr - (1 - cr)) = 2
          · exact Or.inr (Or.inl ⟨ht2, by omega⟩)
          · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
            have ht3 : 3 ≤ k + 1 - (s - vr - cgr - (1 - cr)) := by omega
            have hlin1 : 2 ≤ k - (s - vr - cgr - (1 - cr)) := by omega
            have hlin2 : k + 1 - (s - vr - cgr - (1 - cr)) ≤ s / 2 - 3 - cr + 2 := by omega
            have h1 : 2 * (s / 2 - 3 - cr + 2 - (k + 1 - (s - vr - cgr - (1 - cr)))) ≤
                (k - (s - vr - cgr - (1 - cr))) * (s / 2 - 3 - cr + 2 - (k + 1 - (s - vr - cgr - (1 - cr)))) :=
              Nat.mul_le_mul_right _ hlin1
            have h2 : (k - (s - vr - cgr - (1 - cr))) * (k + 1 - (s - vr - cgr - (1 - cr))) +
                (k - (s - vr - cgr - (1 - cr))) * (s / 2 - 3 - cr + 2 - (k + 1 - (s - vr - cgr - (1 - cr)))) =
                (k - (s - vr - cgr - (1 - cr))) * (s / 2 - 3 - cr + 2) := by
              rw [← Nat.mul_add, Nat.add_sub_of_le hlin2]
            omega
  · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) hall.1.1.1.1.1
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
    rcases hk_in with rfl | rfl | rfl
    · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) hall.1.1.1.2
    · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) hall.1.1.2
    · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) hall.1.2
  · have hh1' : h = 0 ∨ h = 1 := by omega
    rcases hh1' with rfl | rfl
    · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) (by decide : checkOA_ksh 13 38 0 = true)
    · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) hall.1.1.1.1.2

/- ### 3. Outcome B Step B1 arithmetic (`hhop_s2`, `hhop_sk2`, `hrev_arith`, `h3br_arith`) -/

private lemma arith_outcome_B_extract {k s m h : ℕ} (hvb : ValidBranch k s m h) :
    let w := s - 2
    let d0 := (s - h + 1) / 2
    let dW := d0 - 2
    let g := w - 2 * dW
    w = 2 * dW + g ∧ 1 ≤ g ∧ g ≤ 3 ∧
    w - (k - 2) < (dW - 2) + 2 * (dW - (k - 2)) ∧
    w - (k - 2) < (dW - (k - 2)) + (k - 2) * (dW - (k - 2)) ∧
    w + k + 2 ≤ 3 * dW ∧
    w + 13 ≤ 3 * dW := by
  rcases hvb with ⟨hk13, hh1, hs_ge, hs_le, hm_ge, hbr⟩
  dsimp only
  have hg_basic : s - 2 = 2 * ((s - h + 1) / 2 - 2) + (s - 2 - 2 * ((s - h + 1) / 2 - 2)) ∧
      1 ≤ s - 2 - 2 * ((s - h + 1) / 2 - 2) ∧
      s - 2 - 2 * ((s - h + 1) / 2 - 2) ≤ 3 := by omega
  rcases hbr with ⟨hk17, rfl, h29⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hk_in, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨hg_basic.1, hg_basic.2.1, hg_basic.2.2, by omega, ?_, by omega, by omega⟩
    have hmul : 4 * ((s - 1 + 1) / 2 - 2 - (k - 2)) ≤ (k - 2) * ((s - 1 + 1) / 2 - 2 - (k - 2)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
    rcases hk_in with rfl | rfl | rfl <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have hh01 : h = 0 ∨ h = 1 := by omega
    rcases hh01 with rfl | rfl <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end Thm2Thm41Arith


namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (N k h eA : ℕ), 13 ≤ k → h ≤ 1 →
  ∀ (R B G : SimpleGraph (Fin N)) (S M W A B0 X1 X2 M1 M2 : Finset (Fin N)) (z0 y0 yg : Fin N),
  let dW := (S.card - h + 1) / 2 - 2
  let g := W.card - 2 * dW
  (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
  (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) ∧ ¬ (R.Adj u v ∧ G.Adj u v) ∧ ¬ (B.Adj u v ∧ G.Adj u v)) →
  Disjoint S M → (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → (∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h) →
  2 * k + 3 ≤ S.card → S.card ≤ 3 * k → 2 * k + 1 ≤ M.card →
  ((17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card) ∨ (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ h = 0) ∨
   (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ h = 1) ∨ (k = 13 ∧ S.card = 38 ∧ M.card = 29)) →
  W ⊆ S → W.card = S.card - 2 → A = W.filter (R.Adj z0) → B0 = W \ A →
  A.card = dW + eA → eA ≤ g + 2 → z0 ∈ X1 → y0 ∈ X2 → yg ∈ X2 → (2 ≤ X2.card → yg ≠ y0) →
  (A.filter (R.Adj y0)).card ≤ 2 → (A.filter (R.Adj yg)).card ≤ 2 →
  dW ≤ (W.filter (R.Adj y0)).card → dW ≤ (W.filter (R.Adj yg)).card →
  M1 = M.filter (fun x => (B0.filter (R.Adj x)).card ≤ g + 4 - eA ∧ A.card - (g + 4) ≤ (A.filter (R.Adj x)).card) →
  M2 = M.filter (fun y => (A.filter (R.Adj y)).card ≤ min (g + 4) (max 3 (2 + h + eA)) ∧
    (B0.filter (B.Adj y)).card ≤ if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA) →
  X1 ⊆ M1 → X2 ⊆ M2 → k - 2 ≤ X1.card + X2.card → (k - 1 ≤ X1.card + X2.card ∨ 3 ≤ X2.card) →
  (2 ≤ X2.card ∨ ∀ x ∈ X1, (B0.filter (R.Adj x)).card ≤ g + 3 - eA ∧ A.card - (g + 3) ≤ (A.filter (R.Adj x)).card) →
  (∃ z ∈ M, z ∉ M1 ∧ z ∉ M2) → ¬ (cycleGraph (2 * k + 1) ⊑ R) → ¬ (cycleGraph (2 * k + 1) ⊑ B) →
  ∃ V1 V2 : Finset (Fin N), V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧ S.card ≤ V1.card + V2.card + 2 ∧
  V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
  (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
   ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v)))

def H2 : Prop :=
  ∀ (N k h eA : ℕ), 13 ≤ k → h ≤ 1 →
  ∀ (R B G : SimpleGraph (Fin N)) (S M W A B0 M1 M2 : Finset (Fin N)) (z0 y0 : Fin N),
  let dW := (S.card - h + 1) / 2 - 2
  let g := W.card - 2 * dW
  (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
  (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) ∧ ¬ (R.Adj u v ∧ G.Adj u v) ∧ ¬ (B.Adj u v ∧ G.Adj u v)) →
  Disjoint S M → (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → (∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h) →
  2 * k + 3 ≤ S.card → S.card ≤ 3 * k → 2 * k + 1 ≤ M.card →
  W ⊆ S → W.card = S.card - 2 → A = W.filter (R.Adj z0) → B0 = W \ A →
  A.card = dW + eA → eA ≤ g + 2 → z0 ∈ M1 → y0 ∈ M2 →
  (A.filter (R.Adj y0)).card ≤ 2 → dW ≤ (W.filter (R.Adj y0)).card →
  M1 = M.filter (fun x => (B0.filter (R.Adj x)).card ≤ g + 4 - eA ∧ A.card - (g + 4) ≤ (A.filter (R.Adj x)).card) →
  M2 = M.filter (fun y => (A.filter (R.Adj y)).card ≤ min (g + 4) (max 3 (2 + h + eA)) ∧
    (B0.filter (B.Adj y)).card ≤ if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA) →
  (((17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card) ∨ (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ h = 0) ∨
    (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ h = 1)) ∧ (k ≤ M1.card ∨ k ≤ M2.card) ∨
   (k = 13 ∧ S.card = 38 ∧ M.card = 29 ∧ ∃ M0 : Finset (Fin N), M0 ⊆ M ∧ 15 ≤ M0.card ∧
    (∀ x ∈ M0, ∀ v ∈ S, ¬ G.Adj x v) ∧ (13 ≤ (M1 ∩ M0).card ∨ 13 ≤ (M2 ∩ M0).card ∨ M ⊆ M1 ∪ M2))) →
  ¬ (cycleGraph (2 * k + 1) ⊑ R) → ¬ (cycleGraph (2 * k + 1) ⊑ B) →
  ∃ V1 V2 : Finset (Fin N), V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧ S.card ≤ V1.card + V2.card + 2 ∧
  V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
  (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
   ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v)))

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h2b h2a N k h hk13 hh1 R B G S M X hcov hRB hRG hBG hSM hXM hXk hSind hGh hXR
    hSge hSle hMge hbr hnoR hnoB hOB
  obtain ⟨u, huS, v, hvS, x1, hx1, x2, hx2, hx12, hno_uv⟩ := hOB
  -- Ensure `W ⊆ S` has exact size `S.card - 2` (if `u = v`, erase another vertex `v' ∈ S.erase u`)!
  have hex_W : ∃ W : Finset (Fin N), W ⊆ S ∧ W.card = S.card - 2 ∧
      ¬ ∃ l : List (Fin N), l.length = 2 * k - 1 ∧ l.Nodup ∧
        (∀ z ∈ l, z ∈ X ∪ W) ∧ l.IsChain R.Adj ∧
        ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
    by_cases huv : u = v
    · obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huS]; omega : 0 < (S.erase u).card)
      refine ⟨(S.erase u).erase v', (Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem huS]; omega
      · rintro ⟨l, hl1, hl2, hl3, hl4, hl5⟩
        exact hno_uv ⟨l, hl1, hl2, fun z hz => by
          rcases Finset.mem_union.mp (hl3 z hz) with hX | hW
          · exact Finset.mem_union_left _ hX
          · exact Finset.mem_union_right _ (by rw [← huv, Finset.erase_idem]; exact Finset.erase_subset _ _ hW), hl4, hl5⟩
    · refine ⟨(S.erase u).erase v, (Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_, hno_uv⟩
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, hvS⟩), Finset.card_erase_of_mem huS]; omega
  obtain ⟨W, hWS, hWcard, hno_W⟩ := hex_W
  have hbr_vb : Thm2Thm41Arith.ValidBranch k S.card M.card h :=
    ⟨hk13, hh1, hSge, hSle, hMge,
      hbr.imp_right (fun h1 => h1.imp_right (fun h2 => h2.imp_right (fun ⟨a, b, c, _⟩ => ⟨a, b, c⟩)))⟩
  have har := Thm2Thm41Arith.arith_outcome_B_extract hbr_vb
  let dW := (S.card - h + 1) / 2 - 2
  let g := W.card - 2 * dW
  have hW_Rdeg : ∀ x ∈ X, dW ≤ (W.filter (R.Adj x)).card := by
    intro x hx
    have hsub : S.filter (R.Adj x) ⊆ W.filter (R.Adj x) ∪ (S \ W) := by
      intro w hw; by_cases hwW : w ∈ W
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwW, (Finset.mem_filter.mp hw).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hwW⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset hWS, hWcard] at h1
    have h2 := hXR x hx; dsimp only [dW]; omega
  have hg_eq : W.card = 2 * dW + g := by dsimp only [dW, g]; rw [hWcard]; exact har.1
  have hg1 : 1 ≤ g := by dsimp only [dW, g]; rw [hWcard]; exact har.2.1
  have hhop_s2 : W.card - (k - 2) < (dW - 2) + 2 * (dW - (k - 2)) := by dsimp only [dW]; rw [hWcard]; exact har.2.2.2.1
  have hhop_sk2 : W.card - (k - 2) < (dW - (k - 2)) + (k - 2) * (dW - (k - 2)) := by dsimp only [dW]; rw [hWcard]; exact har.2.2.2.2.1
  have hrev_ar : W.card + k + 2 ≤ 3 * dW := by dsimp only [dW]; rw [hWcard]; exact har.2.2.2.2.2.1
  obtain ⟨res⟩ := Thm2Thm41B1.outcome_B_extract (M := M) hk13 hh1 hcov hRB (hSM.mono_left hWS) hXM hXk
    hg_eq hg1 hW_Rdeg hhop_s2 hhop_sk2 hrev_ar hx1 hx2 hx12 hno_W
  let M1 := M.filter (fun x => (res.Bset.filter (R.Adj x)).card ≤ g + 4 - res.eA ∧
    res.A.card - (g + 4) ≤ (res.A.filter (R.Adj x)).card)
  let M2 := M.filter (fun y => (res.A.filter (R.Adj y)).card ≤ min (g + 4) (max 3 (2 + h + res.eA)) ∧
    (res.Bset.filter (B.Adj y)).card ≤ if res.eA = g + 2 ∧ h = 1 then 2 else g + 3 - res.eA)
  have hX1_M1 : res.X1 ⊆ M1 := fun x hx => Finset.mem_filter.mpr ⟨hXM (res.hX1_sub hx), res.hX1_M1 x hx⟩
  have hX2_M2 : res.X2 ⊆ M2 := fun y hy => by
    have ⟨h1, h2⟩ := res.hX2_M2 y hy
    refine Finset.mem_filter.mpr ⟨hXM (res.hX2_sub hy), h1, ?_⟩
    split_ifs with hif
    · rcases hif with ⟨heq, _⟩; omega
    · exact h2
  have hdisj_all : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) ∧ ¬ (R.Adj u v ∧ G.Adj u v) ∧ ¬ (B.Adj u v ∧ G.Adj u v) :=
    fun u v => ⟨hRB u v, hRG u v, hBG u v⟩
  have hbr_noM0 : (17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card) ∨
      (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ h = 0) ∨
      (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ h = 1) ∨
      (k = 13 ∧ S.card = 38 ∧ M.card = 29) :=
    hbr.imp_right (fun h1 => h1.imp_right (fun h2 => h2.imp_right (fun ⟨a, b, c, _⟩ => ⟨a, b, c⟩)))
  have hbon2_full : 2 ≤ res.X2.card ∨ ∀ x ∈ res.X1,
      (res.Bset.filter (R.Adj x)).card ≤ g + 3 - res.eA ∧ res.A.card - (g + 3) ≤ (res.A.filter (R.Adj x)).card :=
    res.hbonus2.imp_right (fun hB x hx => by
      have h1 := hB x hx
      have hsub : W.filter (R.Adj x) ⊆ res.A.filter (R.Adj x) ∪ res.Bset.filter (R.Adj x) := fun w hw => by
        by_cases hA : w ∈ res.A
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp hw).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨res.hB_eq ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hA⟩, (Finset.mem_filter.mp hw).2⟩)
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h3 := hW_Rdeg x (res.hX1_sub hx)
      have h4 := res.heA_eq; have h5 := res.heA_le
      exact ⟨h1, by omega⟩)
  rcases hbr with h1 | h2 | h3 | ⟨rfl, hs38, hm29, M0, hM0sub, hM0card, hM0noG⟩
  · -- Branch 1: `k >= 17`
    by_cases hbig : k ≤ M1.card ∨ k ≤ M2.card
    · exact h2a N k h res.eA hk13 hh1 R B G S M W res.A res.Bset M1 M2 res.z0 res.y0
        hcov hdisj_all hSM hSind hGh hSge hSle hMge hWS hWcard res.hA_eq res.hB_eq
        res.heA_eq res.heA_le (hX1_M1 res.hz0_X1) (hX2_M2 res.hy0_X2) res.hy0_A2 (hW_Rdeg res.y0 res.hy0X)
        rfl rfl (Or.inl ⟨Or.inl h1, hbig⟩) hnoR hnoB
    · push Not at hbig
      have hbr_pos : 0 < (M \ (M1 ∪ M2)).card := by
        have h1' : (M1 ∪ M2).card ≤ M1.card + M2.card := Finset.card_union_le M1 M2
        have hsub : M1 ∪ M2 ⊆ M := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [Finset.card_sdiff_of_subset hsub]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hbr_pos
      exact h2b N k h res.eA hk13 hh1 R B G S M W res.A res.Bset res.X1 res.X2 M1 M2 res.z0 res.y0 res.ygood
        hcov hdisj_all hSM hSind hGh hSge hSle hMge hbr_noM0 hWS hWcard res.hA_eq res.hB_eq
        res.heA_eq res.heA_le res.hz0_X1 res.hy0_X2 res.hyg_X2 res.hyg_ne res.hy0_A2 res.hyg_A2
        (hW_Rdeg res.y0 res.hy0X) (hW_Rdeg res.ygood res.hygX) rfl rfl hX1_M1 hX2_M2
        res.hsum_ge res.hbonus1 hbon2_full
        ⟨z, (Finset.mem_sdiff.mp hz).1, fun hm1 => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hm1),
          fun hm2 => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ hm2)⟩ hnoR hnoB
  · -- Branch 2: `k = 13, s = 37, m = 29, h = 0`
    by_cases hbig : k ≤ M1.card ∨ k ≤ M2.card
    · exact h2a N k h res.eA hk13 hh1 R B G S M W res.A res.Bset M1 M2 res.z0 res.y0
        hcov hdisj_all hSM hSind hGh hSge hSle hMge hWS hWcard res.hA_eq res.hB_eq
        res.heA_eq res.heA_le (hX1_M1 res.hz0_X1) (hX2_M2 res.hy0_X2) res.hy0_A2 (hW_Rdeg res.y0 res.hy0X)
        rfl rfl (Or.inl ⟨Or.inr (Or.inl h2), hbig⟩) hnoR hnoB
    · push Not at hbig
      have hbr_pos : 0 < (M \ (M1 ∪ M2)).card := by
        have h1' : (M1 ∪ M2).card ≤ M1.card + M2.card := Finset.card_union_le M1 M2
        have hsub : M1 ∪ M2 ⊆ M := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [Finset.card_sdiff_of_subset hsub]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hbr_pos
      exact h2b N k h res.eA hk13 hh1 R B G S M W res.A res.Bset res.X1 res.X2 M1 M2 res.z0 res.y0 res.ygood
        hcov hdisj_all hSM hSind hGh hSge hSle hMge hbr_noM0 hWS hWcard res.hA_eq res.hB_eq
        res.heA_eq res.heA_le res.hz0_X1 res.hy0_X2 res.hyg_X2 res.hyg_ne res.hy0_A2 res.hyg_A2
        (hW_Rdeg res.y0 res.hy0X) (hW_Rdeg res.ygood res.hygX) rfl rfl hX1_M1 hX2_M2
        res.hsum_ge res.hbonus1 hbon2_full
        ⟨z, (Finset.mem_sdiff.mp hz).1, fun hm1 => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hm1),
          fun hm2 => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ hm2)⟩ hnoR hnoB
  · -- Branch 3: `k ∈ {14, 15, 16}, s = 3k`
    by_cases hbig : k ≤ M1.card ∨ k ≤ M2.card
    · exact h2a N k h res.eA hk13 hh1 R B G S M W res.A res.Bset M1 M2 res.z0 res.y0
        hcov hdisj_all hSM hSind hGh hSge hSle hMge hWS hWcard res.hA_eq res.hB_eq
        res.heA_eq res.heA_le (hX1_M1 res.hz0_X1) (hX2_M2 res.hy0_X2) res.hy0_A2 (hW_Rdeg res.y0 res.hy0X)
        rfl rfl (Or.inl ⟨Or.inr (Or.inr h3), hbig⟩) hnoR hnoB
    · push Not at hbig
      have hbr_pos : 0 < (M \ (M1 ∪ M2)).card := by
        have h1' : (M1 ∪ M2).card ≤ M1.card + M2.card := Finset.card_union_le M1 M2
        have hsub : M1 ∪ M2 ⊆ M := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [Finset.card_sdiff_of_subset hsub]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hbr_pos
      exact h2b N k h res.eA hk13 hh1 R B G S M W res.A res.Bset res.X1 res.X2 M1 M2 res.z0 res.y0 res.ygood
        hcov hdisj_all hSM hSind hGh hSge hSle hMge hbr_noM0 hWS hWcard res.hA_eq res.hB_eq
        res.heA_eq res.heA_le res.hz0_X1 res.hy0_X2 res.hyg_X2 res.hyg_ne res.hy0_A2 res.hyg_A2
        (hW_Rdeg res.y0 res.hy0X) (hW_Rdeg res.ygood res.hygX) rfl rfl hX1_M1 hX2_M2
        res.hsum_ge res.hbonus1 hbon2_full
        ⟨z, (Finset.mem_sdiff.mp hz).1, fun hm1 => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hm1),
          fun hm2 => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ hm2)⟩ hnoR hnoB
  · -- Branch 4: `k = 13, s = 38, m = 29, |M0| >= 15`
    by_cases hM0_big : 13 ≤ (M1 ∩ M0).card ∨ 13 ≤ (M2 ∩ M0).card
    · exact h2a N 13 h res.eA hk13 hh1 R B G S M W res.A res.Bset M1 M2 res.z0 res.y0
        hcov hdisj_all hSM hSind hGh hSge hSle hMge hWS hWcard res.hA_eq res.hB_eq
        res.heA_eq res.heA_le (hX1_M1 res.hz0_X1) (hX2_M2 res.hy0_X2) res.hy0_A2 (hW_Rdeg res.y0 res.hy0X)
        rfl rfl (Or.inr ⟨rfl, hs38, hm29, M0, hM0sub, hM0card, hM0noG, hM0_big.imp_right Or.inl⟩) hnoR hnoB
    · by_cases hex_z : ∃ z ∈ M, z ∉ M1 ∧ z ∉ M2
      · exact h2b N 13 h res.eA hk13 hh1 R B G S M W res.A res.Bset res.X1 res.X2 M1 M2 res.z0 res.y0 res.ygood
          hcov hdisj_all hSM hSind hGh hSge hSle hMge hbr_noM0 hWS hWcard res.hA_eq res.hB_eq
          res.heA_eq res.heA_le res.hz0_X1 res.hy0_X2 res.hyg_X2 res.hyg_ne res.hy0_A2 res.hyg_A2
          (hW_Rdeg res.y0 res.hy0X) (hW_Rdeg res.ygood res.hygX) rfl rfl hX1_M1 hX2_M2
          res.hsum_ge res.hbonus1 hbon2_full hex_z hnoR hnoB
      · push Not at hex_z
        have hMsub12 : M ⊆ M1 ∪ M2 := fun z hz => by
          by_cases hm1 : z ∈ M1
          · exact Finset.mem_union_left _ hm1
          · exact Finset.mem_union_right _ (hex_z z hz hm1)
        exact h2a N 13 h res.eA hk13 hh1 R B G S M W res.A res.Bset M1 M2 res.z0 res.y0
          hcov hdisj_all hSM hSind hGh hSge hSle hMge hWS hWcard res.hA_eq res.hB_eq
          res.heA_eq res.heA_le (hX1_M1 res.hz0_X1) (hX2_M2 res.hy0_X2) res.hy0_A2 (hW_Rdeg res.y0 res.hy0X)
          rfl rfl (Or.inr ⟨rfl, hs38, hm29, M0, hM0sub, hM0card, hM0noG, Or.inr (Or.inr hMsub12)⟩) hnoR hnoB

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
