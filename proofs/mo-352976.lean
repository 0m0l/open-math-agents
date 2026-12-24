import OMAStatements.S_mo_352976
import Mathlib

/-!
Proof that the ↓-cofinality of the poset of nontrivial finitary partitions of `ω` is `𝔠`.

1. Upper bound. `𝔓` itself is cofinal, so `downCof ≤ card 𝔓 ≤ card (Setoid ℕ)`, and a setoid on `ℕ`
   is determined by its graph, a subset of `ℕ × ℕ`; hence `downCof ≤ 2 ^ ℵ₀ = 𝔠`.
2. A family of `𝔠` partitions. Identify `ℕ` with `ℕ × ℕ` by `pair`, so that `ℕ` is a
   disjoint union of infinite blocks `{(m, j) : j ∈ ℕ}`. On a block use either the pairing
   `{0,1}, {2,3}, {4,5}, ...` (label `j / 2`) or the cells `{0,1,2}, {3,4}, {5,6}, ...`
   (label `0` for `j ≤ 2`, else `(j + 1) / 2`). For `x : ℕ → Bool` the partition `Px x` uses
   the second pattern on block `m` exactly when `x m` is true. Every cell has at most five
   (indeed three) points and no cell is a singleton, so `Px x ∈ 𝔓`.
3. No common coarsening. If `x m ≠ y m` and a partition `Q` is coarser than both `Px x` and
   `Px y`, then consecutive points `(m, j)` and `(m, j + 1)` are always in one cell of `Q`
   (for even `j` through the pairing pattern, for odd `j` through the other one), so the
   whole infinite block `m` lies in one cell of `Q`, and `Q` is not finitary.
4. Lower bound. Given a cofinal `C ⊆ 𝔓`, choose for each `x` some `Q x ∈ C` coarser than
   `Px x`. By step 3 the map `x ↦ Q x` is injective, so `card C ≥ card (ℕ → Bool) = 𝔠`.
-/

namespace OMA.P352976
open OMA.S_mo_352976 Cardinal Set Function Nat Finset

/-- labelling of the pairing `0-1, 2-3, 4-5, ...` -/
def la (j : ℕ) : ℕ := j / 2
/-- labelling of the cells `{0,1,2}, {3,4}, {5,6}, ...` -/
def lb (j : ℕ) : ℕ := if j ≤ 2 then 0 else (j + 1) / 2

def lab (x : ℕ → Bool) (n : ℕ) : ℕ × ℕ :=
  ((unpair n).1, if x (unpair n).1 then lb (unpair n).2 else la (unpair n).2)

def Px (x : ℕ → Bool) : Setoid ℕ := Setoid.ker (lab x)

lemma lab_pair (x : ℕ → Bool) (m j : ℕ) :
    lab x (pair m j) = (m, if x m then lb j else la j) := by
  simp [lab, unpair_pair]

lemma close (x : ℕ → Bool) (m j j' : ℕ)
    (h : (if x m then lb j' else la j') = (if x m then lb j else la j)) :
    j - 2 ≤ j' ∧ j' ≤ j + 2 := by
  unfold lb la at h
  split_ifs at h <;> omega

lemma finitary (x : ℕ → Bool) : IsFinitary (Px x) := by
  refine ⟨5, fun n => ?_⟩
  set m := (unpair n).1
  set j := (unpair n).2
  have hsub : {y : ℕ | (Px x) y n} ⊆
      ((Finset.Icc (j - 2) (j + 2)).image (fun i => pair m i) : Set ℕ) := by
    intro k hk
    have hk : lab x k = lab x n := hk
    have hn : n = pair m j := by simp [m, j]
    have hk' : k = pair (unpair k).1 (unpair k).2 := (pair_unpair k).symm
    rw [hn, hk', lab_pair, lab_pair] at hk
    simp only [Prod.mk.injEq] at hk
    obtain ⟨h1, h2⟩ := hk
    rw [h1] at h2
    have := close x m j _ h2
    simp only [coe_image, coe_Icc, Finset.mem_image, Finset.mem_Icc]
    exact ⟨(unpair k).2, this, by rw [hk', h1]; simp⟩
  calc {y : ℕ | (Px x) y n}.encard
      ≤ (((Finset.Icc (j - 2) (j + 2)).image (fun i => pair m i) : Finset ℕ) : Set ℕ).encard :=
        encard_le_encard hsub
    _ = (((Finset.Icc (j - 2) (j + 2)).image (fun i => pair m i)).card : ℕ∞) :=
        encard_coe_eq_coe_finsetCard _
    _ ≤ 5 := by
        have h1 := Finset.card_image_le (s := Finset.Icc (j - 2) (j + 2)) (f := fun i => pair m i)
        have h2 : (Finset.Icc (j - 2) (j + 2)).card ≤ 5 := by simp; omega
        exact_mod_cast h1.trans h2

lemma partner (x : ℕ → Bool) (m j : ℕ) : ∃ j', j' ≠ j ∧
    (if x m then lb j' else la j') = (if x m then lb j else la j) := by
  cases x m
  · by_cases h : j % 2 = 0
    · exact ⟨j + 1, by omega, by simp [la]; omega⟩
    · exact ⟨j - 1, by omega, by simp [la]; omega⟩
  · by_cases h0 : j = 0
    · exact ⟨1, by omega, by simp [lb, h0]⟩
    by_cases h2 : j ≤ 2
    · exact ⟨0, by omega, by simp [lb, h2]⟩
    by_cases h : j % 2 = 1
    · exact ⟨j + 1, by omega, by simp [lb]; split_ifs <;> omega⟩
    · exact ⟨j - 1, by omega, by simp [lb]; split_ifs <;> omega⟩

lemma nontrivial (x : ℕ → Bool) : IsNontrivial (Px x) := by
  have : {n : ℕ | ∀ y : ℕ, (Px x) y n → y = n} = ∅ := by
    ext n
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨j', hne, heq⟩ := partner x (unpair n).1 (unpair n).2
    refine ⟨pair (unpair n).1 j', ?_, ?_⟩
    · show lab x _ = lab x n
      conv_rhs => rw [← pair_unpair n]
      rw [lab_pair, lab_pair, heq]
    · intro h
      have := congrArg (fun k => (unpair k).2) h
      simp [unpair_pair] at this
      exact hne this
  rw [IsNontrivial, this]
  exact finite_empty

lemma mem_NFP (x : ℕ → Bool) : Px x ∈ NFP := ⟨finitary x, nontrivial x⟩

lemma step (x : ℕ → Bool) (m j : ℕ)
    (h : (x m = false ∧ j % 2 = 0) ∨ (x m = true ∧ j % 2 = 1)) :
    (Px x) (pair m (j + 1)) (pair m j) := by
  show lab x _ = lab x _
  rw [lab_pair, lab_pair]
  rcases h with ⟨hx, hj⟩ | ⟨hx, hj⟩
  · simp [hx, la]; omega
  · simp [hx, lb]; split_ifs <;> omega

lemma chain (x y : ℕ → Bool) (Q : Setoid ℕ) (hx : Refines (Px x) Q) (hy : Refines (Px y) Q)
    (m : ℕ) (hm : x m ≠ y m) (j : ℕ) : Q (pair m j) (pair m 0) := by
  induction j with
  | zero => exact Q.refl _
  | succ j ih =>
    refine Q.trans ?_ ih
    have hxy : (x m = false ∧ y m = true) ∨ (x m = true ∧ y m = false) := by
      cases hxm : x m <;> cases hym : y m <;> simp_all
    rcases mod_two_eq_zero_or_one j with hj | hj
    · rcases hxy with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hx _ _ (step x m j (Or.inl ⟨h1, hj⟩))
      · exact hy _ _ (step y m j (Or.inl ⟨h2, hj⟩))
    · rcases hxy with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hy _ _ (step y m j (Or.inr ⟨h2, hj⟩))
      · exact hx _ _ (step x m j (Or.inr ⟨h1, hj⟩))

lemma not_both (x y : ℕ → Bool) (hne : x ≠ y) (Q : Setoid ℕ) (hQ : IsFinitary Q)
    (hx : Refines (Px x) Q) (hy : Refines (Px y) Q) : False := by
  obtain ⟨m, hm⟩ : ∃ m, x m ≠ y m := by
    by_contra h
    exact hne (funext fun m => by_contra fun hm => h ⟨m, hm⟩)
  obtain ⟨N, hN⟩ := hQ
  have hinf : {z : ℕ | Q z (pair m 0)}.Infinite := by
    have hsub : range (fun j => pair m j) ⊆ {z : ℕ | Q z (pair m 0)} := by
      rintro _ ⟨j, rfl⟩
      exact chain x y Q hx hy m hm j
    refine Set.Infinite.mono hsub (infinite_range_of_injective ?_)
    intro a b hab
    have := congrArg (fun k => (unpair k).2) hab
    simpa [unpair_pair] using this
  have := hN (pair m 0)
  rw [hinf.encard_eq] at this
  exact absurd this (by simp)

lemma card_setoid : mk (Setoid ℕ) ≤ 𝔠 := by
  have hinj : Function.Injective (fun r : Setoid ℕ => {p : ℕ × ℕ | r p.1 p.2}) := by
    intro r s h
    ext a b
    have := congrArg (fun S : Set (ℕ × ℕ) => (a, b) ∈ S) h
    simpa using this
  calc mk (Setoid ℕ) ≤ mk (Set (ℕ × ℕ)) := mk_le_of_injective hinj
    _ = 𝔠 := by simp [mk_set]

lemma card_bool_fun : mk (ℕ → Bool) = 𝔠 := by
  rw [← power_def]; simp

end OMA.P352976

open OMA.S_mo_352976 OMA.P352976 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_352976.main := by
  have hmem : mk NFP ∈ {κ : Cardinal | ∃ C : Set (Setoid ℕ), C ⊆ NFP ∧
      (∀ P ∈ NFP, ∃ Q ∈ C, Refines P Q) ∧ mk C = κ} :=
    ⟨NFP, subset_rfl, fun P hP => ⟨P, hP, fun _ _ h => h⟩, rfl⟩
  rw [downCof]
  apply le_antisymm
  · exact (csInf_le' hmem).trans ((mk_set_le NFP).trans card_setoid)
  · refine le_csInf ⟨_, hmem⟩ ?_
    rintro κ ⟨C, hCsub, hcof, rfl⟩
    have hch x := hcof (Px x) (mem_NFP x)
    choose Q hQC hQ using hch
    have hinj : Function.Injective (fun x : ℕ → Bool => (⟨Q x, hQC x⟩ : C)) := by
      intro x y hxy
      by_contra hne
      have hq : Q x = Q y := congrArg Subtype.val hxy
      exact not_both x y hne (Q x) (hCsub (hQC x)).1 (hQ x) (hq ▸ hQ y)
    rw [← card_bool_fun]
    exact mk_le_of_injective hinj
