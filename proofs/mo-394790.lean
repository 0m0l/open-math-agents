import OMAStatements.S_mo_394790
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proof of `mo-394790` (Partial configuration spaces `ℝ^n \ F_i` and failure of Cohen's fibration)

Complete first-principles proof of the main theorem of `OMAStatements.S_mo_394790`:
1. Subspace arrangement decomposition of `partialDiag n i` via `partitionSubspace p`.
2. Cohen's trivial fiber bundle `partialConf (n + 1) n ≃ₜ partialConf n (n - 1) × (Fin (n + 1) × ℝ)`
   constructed explicitly via Weyl chambers and logarithmic interval homeomorphisms, and the
   inductive classification `partialConf n (n - 1) ≃ₜ Fin (Nat.factorial n) × (Fin n → ℝ)`.
3. Exact homotopy equivalence `partialConf n 1 ≃ zeroSumSphere n` (`n ≥ 2`) via mean-centering
   and radial projection.
4. Path-connectedness of `partialConf n i` for `1 ≤ i` and `i + 2 ≤ n` via perturbation into
   `Conf_n(ℝ)` and adjacent-value transposition segments avoiding `F_i`.
5. Surjectivity, path-connected base, fiber dichotomy (non-path-connected vs `ℝ`), and
   non-existence of a fiber homotopy equivalence for `forgetLast : ℝ^(n+1) \ F_i → ℝ^n \ F_(i-1)`.
-/

open scoped BigOperators unitInterval Topology

namespace OMA.S_mo_394790

/-! ### Part 1: Subspace arrangement decomposition of `partialDiag n i` -/

private lemma partialDiag_zero {n : ℕ} (hn : 1 ≤ n) : partialDiag n 0 = ∅ := by
  ext x
  simp only [partialDiag, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  have hne : (Finset.univ.image x).Nonempty :=
    ⟨x ⟨0, hn⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  exact Finset.Nonempty.card_pos hne

private lemma partialDiag_eq_univ {n i : ℕ} (hni : n ≤ i) : partialDiag n i = Set.univ := by
  ext x
  simp only [partialDiag, Set.mem_ofPred_eq, Set.mem_univ, iff_true, distinctCount]
  calc
    (Finset.univ.image x).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Finset.card_fin n
    _ ≤ i := hni

private lemma partialDiag_eq_iUnion (n i : ℕ) :
    partialDiag n i = ⋃ p : Fin n → Fin i, (partitionSubspace p : Set (Fin n → ℝ)) := by
  ext x
  simp only [partialDiag, Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, partitionSubspace,
    Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk]
  constructor
  · intro hcard
    let s : Finset ℝ := Finset.univ.image x
    have hs : s.card ≤ i := hcard
    let e : s ↪ Fin i := s.equivFin.toEmbedding.trans (Fin.castLEOrderEmb hs).toEmbedding
    refine ⟨fun a => e ⟨x a, Finset.mem_image_of_mem x (Finset.mem_univ a)⟩, fun a b hab => ?_⟩
    have hsub := e.injective hab
    exact congr_arg Subtype.val hsub
  · rintro ⟨p, hp⟩
    classical
    let g : Fin i → ℝ := fun c => if h : ∃ a : Fin n, p a = c then x h.choose else 0
    have hsub : Finset.univ.image x ⊆ Finset.univ.image g := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨a, _, rfl⟩
      refine Finset.mem_image.mpr ⟨p a, Finset.mem_univ _, ?_⟩
      have hex : ∃ b : Fin n, p b = p a := ⟨a, rfl⟩
      dsimp only [g]
      rw [dif_pos hex]
      exact hp hex.choose a hex.choose_spec
    calc
      distinctCount x = (Finset.univ.image x).card := rfl
      _ ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin i)).card := Finset.card_image_le
      _ = i := Finset.card_fin i

/-! ### Part 2: Cohen's trivial fiber bundle and `partialConf n (n - 1) ≃ₜ Fin n! × ℝ^n` -/

private lemma mem_partialConf_pred_iff_injective {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    x ∈ partialConf n (n - 1) ↔ Function.Injective x := by
  simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, distinctCount]
  have hle : (Finset.univ.image x).card ≤ n := by
    calc
      (Finset.univ.image x).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  constructor
  · intro hlt
    have heq : (Finset.univ.image x).card = (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_fin]
      omega
    have hinj := Finset.card_image_iff.mp heq
    intro a b hab
    exact hinj (Finset.mem_univ a) (Finset.mem_univ b) hab
  · intro hinj
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    omega

private lemma forgetLast_mem_partialConf_pred {n : ℕ} (hn : 1 ≤ n)
    (x : partialConf (n + 1) n) : forgetLast x.1 ∈ partialConf n (n - 1) := by
  rw [mem_partialConf_pred_iff_injective hn]
  have hinj : Function.Injective x.1 :=
    (mem_partialConf_pred_iff_injective (by omega : 1 ≤ n + 1) x.1).mp x.2
  intro a b hab
  exact Fin.castSucc_injective n (hinj hab)

private noncomputable def sortPerm {n : ℕ} (y : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort y

private lemma strictMono_comp_sortPerm {n : ℕ} {y : Fin n → ℝ} (hy : Function.Injective y) :
    StrictMono (y ∘ sortPerm y) :=
  (Tuple.monotone_sort y).strictMono_of_injective (hy.comp (Tuple.sort y).injective)

private lemma sortPerm_unique {n : ℕ} {y : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (hπ : StrictMono (y ∘ π)) : sortPerm y = π := by
  have hy : Function.Injective y := by
    intro a b hab
    have h1 : (y ∘ π) (π.symm a) = (y ∘ π) (π.symm b) := by simp [hab]
    have h2 : π.symm a = π.symm b := hπ.injective h1
    exact π.symm.injective h2
  have h1 : StrictMono (y ∘ sortPerm y) := strictMono_comp_sortPerm hy
  ext i
  by_contra hne
  let e : Equiv.Perm (Fin n) := π.trans (sortPerm y).symm
  have hmono : StrictMono e := by
    intro a b hab
    have hlt : y (π a) < y (π b) := hπ hab
    have hlt' : (y ∘ sortPerm y) (e a) < (y ∘ sortPerm y) (e b) := by
      simpa [e] using hlt
    exact h1.lt_iff_lt.mp hlt'
  have hid : ∀ j : Fin n, e j = j := by
    have hfin := hmono.id_le
    intro j
    by_contra hj
    have hlt : j < e j := lt_of_le_of_ne (hfin j) (Ne.symm hj)
    have hsum1 : ∑ k : Fin n, (k : ℕ) = ∑ k : Fin n, (e k : ℕ) :=
      (Equiv.sum_comp e (fun k : Fin n => (k : ℕ))).symm
    have hsum2 : ∑ k : Fin n, (k : ℕ) < ∑ k : Fin n, (e k : ℕ) :=
      Finset.sum_lt_sum (fun k _ => hfin k) ⟨j, Finset.mem_univ j, hlt⟩
    omega
  have hi : (sortPerm y).symm (π i) = i := hid i
  have hi' : π i = sortPerm y i := (Equiv.symm_apply_eq (sortPerm y)).mp hi
  exact hne (congr_arg Fin.val hi'.symm)

private noncomputable def fiberIdx {n : ℕ} (y : Fin n → ℝ) (t : ℝ) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (fun j : Fin n => y j < t)).card, by
    have hle : (Finset.univ.filter (fun j : Fin n => y j < t)).card ≤ n := by
      calc
        (Finset.univ.filter (fun j : Fin n => y j < t)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Finset.card_fin n
    omega⟩

private lemma fiberIdx_eq_of_strictMono {n : ℕ} {y : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (_hπ : StrictMono (y ∘ π)) {t : ℝ} {k : Fin (n + 1)}
    (hlo : ∀ j : Fin n, j.1 < k.1 → y (π j) < t)
    (hhi : ∀ j : Fin n, k.1 ≤ j.1 → t < y (π j)) :
    fiberIdx y t = k := by
  ext
  change (Finset.univ.filter (fun j : Fin n => y j < t)).card = k.1
  have heq : (Finset.univ.filter (fun j : Fin n => y j < t)).card =
      (Finset.univ.filter (fun j : Fin n => y (π j) < t)).card := by
    refine Finset.card_bij (fun a _ => π.symm a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa using ha
    · intro a₁ _ a₂ _ h
      exact π.symm.injective h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨π b, by simp [hb], by simp⟩
  rw [heq]
  have hfilt : Finset.univ.filter (fun j : Fin n => y (π j) < t) =
      Finset.univ.filter (fun j : Fin n => j.1 < k.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hge
      have hgt := hhi j (not_lt.mp hge)
      linarith
    · exact hlo j
  rw [hfilt]
  have hcard : (Finset.univ.filter (fun j : Fin n => j.1 < k.1)).card =
      (Finset.range k.1).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro m hm
      have hmk : m < k.1 := Finset.mem_range.mp hm
      have hmn : m < n := lt_of_lt_of_le hmk (Nat.lt_succ_iff.mp k.2)
      exact ⟨⟨m, hmn⟩, by simp [hmk], rfl⟩
  rw [hcard, Finset.card_range]

private lemma strictMono_bounds_of_fiberIdx {n : ℕ} {y : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (hπ : StrictMono (y ∘ π)) {t : ℝ} (ht : ∀ j : Fin n, t ≠ y j) :
    (∀ j : Fin n, j.1 < (fiberIdx y t).1 → y (π j) < t) ∧
    (∀ j : Fin n, (fiberIdx y t).1 ≤ j.1 → t < y (π j)) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => y (π j) < t)
  have hcard : S.card = (fiberIdx y t).1 := by
    change (Finset.univ.filter (fun j : Fin n => y (π j) < t)).card =
      (Finset.univ.filter (fun j : Fin n => y j < t)).card
    refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact π.injective h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨π.symm b, by simp [hb], by simp⟩
  have hdown : ∀ a b : Fin n, a < b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_trans (hπ hab) hb
  have hmem_iff : ∀ j : Fin n, j ∈ S ↔ j.1 < S.card := by
    intro j
    constructor
    · intro hj
      have hsub : Finset.univ.filter (fun a : Fin n => a.1 ≤ j.1) ⊆ S := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rcases eq_or_lt_of_le ha with heq | hlt
        · exact Fin.ext heq ▸ hj
        · exact hdown a j hlt hj
      have hc : (Finset.univ.filter (fun a : Fin n => a.1 ≤ j.1)).card = j.1 + 1 := by
        have h1 : (Finset.univ.filter (fun a : Fin n => a.1 ≤ j.1)).card =
            (Finset.range (j.1 + 1)).card := by
          refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
          · intro a₁ _ a₂ _ h
            exact Fin.ext h
          · intro m hm
            have hm' : m ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            exact ⟨⟨m, lt_of_le_of_lt hm' j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [h1, Finset.card_range]
      have hle := Finset.card_le_card hsub
      omega
    · intro hj
      by_contra hnot
      have hsub : S ⊆ Finset.univ.filter (fun a : Fin n => a.1 < j.1) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hle : j ≤ a := Fin.le_def.mpr (not_lt.mp hge)
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hnot ha
        · exact hnot (hdown j a hlt ha)
      have hc : (Finset.univ.filter (fun a : Fin n => a.1 < j.1)).card = j.1 := by
        have h1 : (Finset.univ.filter (fun a : Fin n => a.1 < j.1)).card =
            (Finset.range j.1).card := by
          refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Finset.mem_range.mpr ha
          · intro a₁ _ a₂ _ h
            exact Fin.ext h
          · intro m hm
            have hm' : m < j.1 := Finset.mem_range.mp hm
            exact ⟨⟨m, lt_trans hm' j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [h1, Finset.card_range]
      have hle := Finset.card_le_card hsub
      omega
  constructor
  · intro j hj
    rw [← hcard] at hj
    have hmem : j ∈ S := (hmem_iff j).mpr hj
    exact (Finset.mem_filter.mp hmem).2
  · intro j hj
    rw [← hcard] at hj
    have hnot : j ∉ S := fun h => not_lt.mpr hj ((hmem_iff j).mp h)
    have hle : t ≤ y (π j) := not_lt.mp (by simpa [S] using hnot)
    exact lt_of_le_of_ne hle (ht (π j))

private noncomputable def intervalToReal {n : ℕ} (hn : 1 ≤ n) (s : Fin n → ℝ)
    (k : Fin (n + 1)) (t : ℝ) : ℝ :=
  if hk0 : k.1 = 0 then
    -Real.log (s ⟨0, hn⟩ - t)
  else if hkn : k.1 = n then
    Real.log (t - s ⟨n - 1, by omega⟩)
  else
    Real.log ((t - s ⟨k.1 - 1, by omega⟩) / (s ⟨k.1, by omega⟩ - t))

private noncomputable def realToInterval {n : ℕ} (hn : 1 ≤ n) (s : Fin n → ℝ)
    (k : Fin (n + 1)) (u : ℝ) : ℝ :=
  if hk0 : k.1 = 0 then
    s ⟨0, hn⟩ - Real.exp (-u)
  else if hkn : k.1 = n then
    s ⟨n - 1, by omega⟩ + Real.exp u
  else
    (s ⟨k.1 - 1, by omega⟩ + s ⟨k.1, by omega⟩ * Real.exp u) / (1 + Real.exp u)

private lemma realToInterval_bounds {n : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ} (hs : StrictMono s)
    (k : Fin (n + 1)) (u : ℝ) :
    (∀ j : Fin n, j.1 < k.1 → s j < realToInterval hn s k u) ∧
    (∀ j : Fin n, k.1 ≤ j.1 → realToInterval hn s k u < s j) := by
  unfold realToInterval
  split_ifs with hk0 hkn
  · refine ⟨fun j hj => by omega, fun j _ => ?_⟩
    have h0 : s ⟨0, hn⟩ ≤ s j := hs.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    linarith [Real.exp_pos (-u)]
  · refine ⟨fun j hj => ?_, fun j hj => by omega⟩
    have hlast : s j ≤ s ⟨n - 1, by omega⟩ := hs.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith [Real.exp_pos u]
  · have hpos : 0 < 1 + Real.exp u := by positivity
    have hlt_s : s ⟨k.1 - 1, by omega⟩ < s ⟨k.1, by omega⟩ :=
      hs (Fin.mk_lt_mk.mpr (by omega))
    have hlow : s ⟨k.1 - 1, by omega⟩ <
        (s ⟨k.1 - 1, by omega⟩ + s ⟨k.1, by omega⟩ * Real.exp u) / (1 + Real.exp u) := by
      rw [lt_div_iff₀ hpos]
      nlinarith [Real.exp_pos u]
    have hhigh : (s ⟨k.1 - 1, by omega⟩ + s ⟨k.1, by omega⟩ * Real.exp u) / (1 + Real.exp u) <
        s ⟨k.1, by omega⟩ := by
      rw [div_lt_iff₀ hpos]
      nlinarith [Real.exp_pos u]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hle : s j ≤ s ⟨k.1 - 1, by omega⟩ := hs.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · have hle : s ⟨k.1, by omega⟩ ≤ s j := hs.monotone (Fin.mk_le_mk.mpr hj)
      linarith

private lemma intervalToReal_realToInterval {n : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ}
    (hs : StrictMono s) (k : Fin (n + 1)) (u : ℝ) :
    intervalToReal hn s k (realToInterval hn s k u) = u := by
  unfold intervalToReal realToInterval
  split_ifs with hk0 hkn
  · simp [Real.log_exp]
  · simp [Real.log_exp]
  · have hpos : 0 < 1 + Real.exp u := by positivity
    have hlt_s : s ⟨k.1 - 1, by omega⟩ < s ⟨k.1, by omega⟩ :=
      hs (Fin.mk_lt_mk.mpr (by omega))
    have hne : s ⟨k.1, by omega⟩ - s ⟨k.1 - 1, by omega⟩ ≠ 0 := by linarith
    have hnum : (s ⟨k.1 - 1, by omega⟩ + s ⟨k.1, by omega⟩ * Real.exp u) / (1 + Real.exp u) -
        s ⟨k.1 - 1, by omega⟩ =
        (s ⟨k.1, by omega⟩ - s ⟨k.1 - 1, by omega⟩) * Real.exp u / (1 + Real.exp u) := by
      field_simp [hpos.ne']
      ring
    have hden : s ⟨k.1, by omega⟩ -
        (s ⟨k.1 - 1, by omega⟩ + s ⟨k.1, by omega⟩ * Real.exp u) / (1 + Real.exp u) =
        (s ⟨k.1, by omega⟩ - s ⟨k.1 - 1, by omega⟩) / (1 + Real.exp u) := by
      field_simp [hpos.ne']
      ring
    have hratio : ((s ⟨k.1 - 1, by omega⟩ + s ⟨k.1, by omega⟩ * Real.exp u) / (1 + Real.exp u) -
        s ⟨k.1 - 1, by omega⟩) /
        (s ⟨k.1, by omega⟩ -
          (s ⟨k.1 - 1, by omega⟩ + s ⟨k.1, by omega⟩ * Real.exp u) / (1 + Real.exp u)) =
        Real.exp u := by
      rw [hnum, hden]
      field_simp [hpos.ne', hne]
    rw [hratio, Real.log_exp]

private lemma realToInterval_intervalToReal {n : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ}
    {k : Fin (n + 1)} {t : ℝ}
    (hlo : ∀ j : Fin n, j.1 < k.1 → s j < t)
    (hhi : ∀ j : Fin n, k.1 ≤ j.1 → t < s j) :
    realToInterval hn s k (intervalToReal hn s k t) = t := by
  unfold realToInterval intervalToReal
  split_ifs with hk0 hkn
  · have hlt : t < s ⟨0, hn⟩ := hhi ⟨0, hn⟩ (by omega)
    rw [neg_neg, Real.exp_log (by linarith)]
    ring
  · have hlt : s ⟨n - 1, by omega⟩ < t := hlo ⟨n - 1, by omega⟩ (by omega)
    rw [Real.exp_log (by linarith)]
    ring
  · have hklt : k.1 < n + 1 := k.2
    have hlt1 : s ⟨k.1 - 1, by omega⟩ < t := hlo ⟨k.1 - 1, by omega⟩ (by dsimp; omega)
    have hlt2 : t < s ⟨k.1, by omega⟩ := hhi ⟨k.1, by omega⟩ (by dsimp; omega)
    have hpos1 : 0 < t - s ⟨k.1 - 1, by omega⟩ := by linarith
    have hpos2 : 0 < s ⟨k.1, by omega⟩ - t := by linarith
    rw [Real.exp_log (div_pos hpos1 hpos2)]
    field_simp [hpos2.ne']
    ring

private lemma cohen_trivial_bundle (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : partialConf (n + 1) n ≃ₜ partialConf n (n - 1) × (Fin (n + 1) × ℝ),
      ∀ x : partialConf (n + 1) n, (e x).1.1 = forgetLast x.1 := by
  let toFun : partialConf (n + 1) n → partialConf n (n - 1) × (Fin (n + 1) × ℝ) := fun x =>
    let y : partialConf n (n - 1) := ⟨forgetLast x.1, forgetLast_mem_partialConf_pred hn x⟩
    let s : Fin n → ℝ := y.1 ∘ sortPerm y.1
    let k : Fin (n + 1) := fiberIdx y.1 (x.1 (Fin.last n))
    (y, (k, intervalToReal hn s k (x.1 (Fin.last n))))
  let invFun : partialConf n (n - 1) × (Fin (n + 1) × ℝ) → partialConf (n + 1) n := fun p =>
    let y := p.1
    let k := p.2.1
    let u := p.2.2
    let s : Fin n → ℝ := y.1 ∘ sortPerm y.1
    let t : ℝ := realToInterval hn s k u
    ⟨Fin.snoc y.1 t, by
      change Fin.snoc y.1 t ∈ partialConf (n + 1) ((n + 1) - 1)
      rw [mem_partialConf_pred_iff_injective (by omega : 1 ≤ n + 1)]
      have hy_inj : Function.Injective y.1 :=
        (mem_partialConf_pred_iff_injective hn y.1).mp y.2
      have hs : StrictMono s := strictMono_comp_sortPerm hy_inj
      have hbd := realToInterval_bounds hn hs k u
      have ht_ne : ∀ j : Fin n, t ≠ y.1 j := by
        intro j
        let i : Fin n := (sortPerm y.1).symm j
        have hij : s i = y.1 j := by simp [s, i]
        rw [← hij]
        by_cases hlt : i.1 < k.1
        · exact (hbd.1 i hlt).ne'
        · exact (hbd.2 i (not_lt.mp hlt)).ne
      intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
      · intro _; rfl
      · intro hab
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab (ht_ne b')
      · intro hab
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab.symm (ht_ne a')
      · intro hab
        simp only [Fin.snoc_castSucc] at hab
        exact congr_arg Fin.castSucc (hy_inj hab)⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    ext j
    have hy_inj : Function.Injective (forgetLast x.1) :=
      (mem_partialConf_pred_iff_injective hn (forgetLast x.1)).mp
        (forgetLast_mem_partialConf_pred hn x)
    have hx_inj : Function.Injective x.1 :=
      (mem_partialConf_pred_iff_injective (by omega : 1 ≤ n + 1) x.1).mp x.2
    have ht_ne : ∀ i : Fin n, x.1 (Fin.last n) ≠ forgetLast x.1 i := fun i h =>
      Fin.castSucc_ne_last i (hx_inj h.symm)
    have hs : StrictMono (forgetLast x.1 ∘ sortPerm (forgetLast x.1)) :=
      strictMono_comp_sortPerm hy_inj
    have hbd := strictMono_bounds_of_fiberIdx hs ht_ne
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [invFun, toFun, Fin.snoc_last]
      exact realToInterval_intervalToReal hn hbd.1 hbd.2
    · simp only [invFun, toFun, Fin.snoc_castSucc, forgetLast]
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨y, k, u⟩
    have hy_inj : Function.Injective y.1 :=
      (mem_partialConf_pred_iff_injective hn y.1).mp y.2
    have hs : StrictMono (y.1 ∘ sortPerm y.1) := strictMono_comp_sortPerm hy_inj
    have hbd := realToInterval_bounds hn hs k u
    have hforg : forgetLast (invFun (y, (k, u))).1 = y.1 := by
      ext j
      simp [invFun, forgetLast, Fin.snoc_castSucc]
    have hk_eq : fiberIdx y.1 (realToInterval hn (y.1 ∘ sortPerm y.1) k u) = k :=
      fiberIdx_eq_of_strictMono hs hbd.1 hbd.2
    apply Prod.ext
    · apply Subtype.ext
      exact hforg
    · apply Prod.ext
      · change fiberIdx (forgetLast (invFun (y, (k, u))).1) _ = k
        rw [hforg]
        simpa [invFun, Fin.snoc_last] using hk_eq
      · change intervalToReal hn
            (forgetLast (invFun (y, (k, u))).1 ∘ sortPerm (forgetLast (invFun (y, (k, u))).1))
            (fiberIdx (forgetLast (invFun (y, (k, u))).1) _) _ = u
        simp only [hforg, invFun, Fin.snoc_last, hk_eq]
        exact intervalToReal_realToInterval hn hs k u
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let y₀ := forgetLast x₀.1
    have hy₀_inj : Function.Injective y₀ :=
      (mem_partialConf_pred_iff_injective hn y₀).mp (forgetLast_mem_partialConf_pred hn x₀)
    have hx₀_inj : Function.Injective x₀.1 :=
      (mem_partialConf_pred_iff_injective (by omega : 1 ≤ n + 1) x₀.1).mp x₀.2
    let π := sortPerm y₀
    let k₀ := fiberIdx y₀ (x₀.1 (Fin.last n))
    have hπ₀ : StrictMono (y₀ ∘ π) := strictMono_comp_sortPerm hy₀_inj
    have hbd₀ := strictMono_bounds_of_fiberIdx hπ₀ (fun i h =>
      Fin.castSucc_ne_last i (hx₀_inj h.symm))
    let U : Set (partialConf (n + 1) n) :=
      { x | (∀ a b : Fin n, a < b → forgetLast x.1 (π a) < forgetLast x.1 (π b)) ∧
        (∀ j : Fin n, j.1 < k₀.1 → forgetLast x.1 (π j) < x.1 (Fin.last n)) ∧
        (∀ j : Fin n, k₀.1 ≤ j.1 → x.1 (Fin.last n) < forgetLast x.1 (π j)) }
    have hU_open : IsOpen U := by
      have h1 : IsOpen { x : partialConf (n + 1) n |
          ∀ a : Fin n, ∀ b : Fin n, a < b → forgetLast x.1 (π a) < forgetLast x.1 (π b) } := by
        have hEq1 : { x : partialConf (n + 1) n |
            ∀ a : Fin n, ∀ b : Fin n, a < b → forgetLast x.1 (π a) < forgetLast x.1 (π b) } =
            ⋂ a : Fin n, ⋂ b : Fin n,
              { x : partialConf (n + 1) n | a < b → forgetLast x.1 (π a) < forgetLast x.1 (π b) } := by
          ext x; simp
        rw [hEq1]
        refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
        by_cases hab : a < b
        · simp only [hab, forall_true_left]
          exact isOpen_lt
            ((continuous_apply (π a).castSucc).comp continuous_subtype_val)
            ((continuous_apply (π b).castSucc).comp continuous_subtype_val)
        · simp [hab]
      have h2 : IsOpen { x : partialConf (n + 1) n |
          ∀ j : Fin n, j.1 < k₀.1 → forgetLast x.1 (π j) < x.1 (Fin.last n) } := by
        have hEq2 : { x : partialConf (n + 1) n |
            ∀ j : Fin n, j.1 < k₀.1 → forgetLast x.1 (π j) < x.1 (Fin.last n) } =
            ⋂ j : Fin n,
              { x : partialConf (n + 1) n | j.1 < k₀.1 → forgetLast x.1 (π j) < x.1 (Fin.last n) } := by
          ext x; simp
        rw [hEq2]
        refine isOpen_iInter_of_finite fun j => ?_
        by_cases hj : j.1 < k₀.1
        · simp only [hj, forall_true_left]
          exact isOpen_lt
            ((continuous_apply (π j).castSucc).comp continuous_subtype_val)
            ((continuous_apply (Fin.last n)).comp continuous_subtype_val)
        · simp [hj]
      have h3 : IsOpen { x : partialConf (n + 1) n |
          ∀ j : Fin n, k₀.1 ≤ j.1 → x.1 (Fin.last n) < forgetLast x.1 (π j) } := by
        have hEq3 : { x : partialConf (n + 1) n |
            ∀ j : Fin n, k₀.1 ≤ j.1 → x.1 (Fin.last n) < forgetLast x.1 (π j) } =
            ⋂ j : Fin n,
              { x : partialConf (n + 1) n | k₀.1 ≤ j.1 → x.1 (Fin.last n) < forgetLast x.1 (π j) } := by
          ext x; simp
        rw [hEq3]
        refine isOpen_iInter_of_finite fun j => ?_
        by_cases hj : k₀.1 ≤ j.1
        · simp only [hj, forall_true_left]
          exact isOpen_lt
            ((continuous_apply (Fin.last n)).comp continuous_subtype_val)
            ((continuous_apply (π j).castSucc).comp continuous_subtype_val)
        · simp [hj]
      have hUEq : U = { x : partialConf (n + 1) n |
          ∀ a : Fin n, ∀ b : Fin n, a < b → forgetLast x.1 (π a) < forgetLast x.1 (π b) } ∩
          { x : partialConf (n + 1) n |
            ∀ j : Fin n, j.1 < k₀.1 → forgetLast x.1 (π j) < x.1 (Fin.last n) } ∩
          { x : partialConf (n + 1) n |
            ∀ j : Fin n, k₀.1 ≤ j.1 → x.1 (Fin.last n) < forgetLast x.1 (π j) } := by
        ext x; simp [U, and_assoc]
      rw [hUEq]
      exact (h1.inter h2).inter h3
    have hx₀_U : x₀ ∈ U := ⟨fun _ _ hab => hπ₀ hab, hbd₀.1, hbd₀.2⟩
    let localTo : partialConf (n + 1) n → partialConf n (n - 1) × (Fin (n + 1) × ℝ) := fun x =>
      (⟨forgetLast x.1, forgetLast_mem_partialConf_pred hn x⟩,
        (k₀, intervalToReal hn (forgetLast x.1 ∘ π) k₀ (x.1 (Fin.last n))))
    have hEq : toFun =ᶠ[𝓝 x₀] localTo := by
      filter_upwards [hU_open.mem_nhds hx₀_U] with x hx
      have hπx : sortPerm (forgetLast x.1) = π := sortPerm_unique hx.1
      have hkx : fiberIdx (forgetLast x.1) (x.1 (Fin.last n)) = k₀ :=
        fiberIdx_eq_of_strictMono (y := forgetLast x.1) (π := π) (fun _ _ hab => hx.1 _ _ hab) hx.2.1 hx.2.2
      simp only [toFun, localTo, hπx, hkx]
    refine ContinuousAt.congr ?_ hEq.symm
    have hforg_cont : Continuous (fun x : partialConf (n + 1) n =>
        (⟨forgetLast x.1, forgetLast_mem_partialConf_pred hn x⟩ : partialConf n (n - 1))) :=
      Continuous.subtype_mk
        (continuous_pi fun j => (continuous_apply j.castSucc).comp continuous_subtype_val) _
    have hint_cont : ContinuousAt
        (fun x : partialConf (n + 1) n =>
          intervalToReal hn (forgetLast x.1 ∘ π) k₀ (x.1 (Fin.last n))) x₀ := by
      unfold intervalToReal
      split_ifs with hk0 hkn
      · have hlt : x₀.1 (Fin.last n) < forgetLast x₀.1 (π ⟨0, hn⟩) :=
          hbd₀.2 ⟨0, hn⟩ (by change k₀.1 ≤ 0; omega)
        have hc : ContinuousAt (fun x : partialConf (n + 1) n =>
            forgetLast x.1 (π ⟨0, hn⟩) - x.1 (Fin.last n)) x₀ :=
          (((continuous_apply (π ⟨0, hn⟩).castSucc).comp continuous_subtype_val).sub
            ((continuous_apply (Fin.last n)).comp continuous_subtype_val)).continuousAt
        exact (hc.log (by linarith)).neg
      · have hlt : forgetLast x₀.1 (π ⟨n - 1, by omega⟩) < x₀.1 (Fin.last n) :=
          hbd₀.1 ⟨n - 1, by omega⟩ (by change n - 1 < k₀.1; omega)
        have hc : ContinuousAt (fun x : partialConf (n + 1) n =>
            x.1 (Fin.last n) - forgetLast x.1 (π ⟨n - 1, by omega⟩)) x₀ :=
          (((continuous_apply (Fin.last n)).comp continuous_subtype_val).sub
            ((continuous_apply (π ⟨n - 1, by omega⟩).castSucc).comp
              continuous_subtype_val)).continuousAt
        exact hc.log (by linarith)
      · have hlt1 : forgetLast x₀.1 (π ⟨k₀.1 - 1, by omega⟩) < x₀.1 (Fin.last n) :=
          hbd₀.1 ⟨k₀.1 - 1, by omega⟩ (by change k₀.1 - 1 < k₀.1; omega)
        have hlt2 : x₀.1 (Fin.last n) < forgetLast x₀.1 (π ⟨k₀.1, by omega⟩) :=
          hbd₀.2 ⟨k₀.1, by omega⟩ (by change k₀.1 ≤ k₀.1; omega)
        have hnum : ContinuousAt (fun x : partialConf (n + 1) n =>
            x.1 (Fin.last n) - forgetLast x.1 (π ⟨k₀.1 - 1, by omega⟩)) x₀ :=
          (((continuous_apply (Fin.last n)).comp continuous_subtype_val).sub
            ((continuous_apply (π ⟨k₀.1 - 1, by omega⟩).castSucc).comp
              continuous_subtype_val)).continuousAt
        have hden : ContinuousAt (fun x : partialConf (n + 1) n =>
            forgetLast x.1 (π ⟨k₀.1, by omega⟩) - x.1 (Fin.last n)) x₀ :=
          (((continuous_apply (π ⟨k₀.1, by omega⟩).castSucc).comp continuous_subtype_val).sub
            ((continuous_apply (Fin.last n)).comp continuous_subtype_val)).continuousAt
        have hdiv : ContinuousAt (fun x : partialConf (n + 1) n =>
            (x.1 (Fin.last n) - forgetLast x.1 (π ⟨k₀.1 - 1, by omega⟩)) /
              (forgetLast x.1 (π ⟨k₀.1, by omega⟩) - x.1 (Fin.last n))) x₀ :=
          hnum.div hden (by linarith)
        have hpos : 0 < (x₀.1 (Fin.last n) - forgetLast x₀.1 (π ⟨k₀.1 - 1, by omega⟩)) /
            (forgetLast x₀.1 (π ⟨k₀.1, by omega⟩) - x₀.1 (Fin.last n)) :=
          div_pos (by linarith) (by linarith)
        exact hdiv.log hpos.ne'
    exact hforg_cont.continuousAt.prodMk (continuousAt_const.prodMk hint_cont)
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y₀, k₀, u₀⟩
    have hy₀_inj : Function.Injective y₀.1 :=
      (mem_partialConf_pred_iff_injective hn y₀.1).mp y₀.2
    let π := sortPerm y₀.1
    have hπ₀ : StrictMono (y₀.1 ∘ π) := strictMono_comp_sortPerm hy₀_inj
    let W : Set (partialConf n (n - 1)) :=
      { y | ∀ a b : Fin n, a < b → y.1 (π a) < y.1 (π b) }
    have hW_open : IsOpen W := by
      have hWEq : W = ⋂ a : Fin n, ⋂ b : Fin n,
          { y : partialConf n (n - 1) | a < b → y.1 (π a) < y.1 (π b) } := by
        ext y; simp [W]
      rw [hWEq]
      refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
      by_cases hab : a < b
      · simp only [hab, forall_true_left]
        exact isOpen_lt
          ((continuous_apply (π a)).comp continuous_subtype_val)
          ((continuous_apply (π b)).comp continuous_subtype_val)
      · simp [hab]
    let V : Set (partialConf n (n - 1) × (Fin (n + 1) × ℝ)) :=
      W ×ˢ ({k₀} ×ˢ Set.univ)
    have hV_open : IsOpen V :=
      hW_open.prod ((isOpen_discrete _).prod isOpen_univ)
    have hp₀_V : (y₀, (k₀, u₀)) ∈ V := ⟨fun _ _ hab => hπ₀ hab, rfl, trivial⟩
    let localVal : partialConf n (n - 1) × (Fin (n + 1) × ℝ) → (Fin (n + 1) → ℝ) := fun p =>
      Fin.snoc p.1.1 (realToInterval hn (p.1.1 ∘ π) k₀ p.2.2)
    have hEq_val : (fun p => (invFun p).1) =ᶠ[𝓝 (y₀, (k₀, u₀))] localVal := by
      filter_upwards [hV_open.mem_nhds hp₀_V] with p hp
      have hπp : sortPerm p.1.1 = π := sortPerm_unique hp.1
      have hkp : p.2.1 = k₀ := hp.2.1
      simp only [invFun, localVal, hπp, hkp]
    have hcont_t : Continuous (fun p : partialConf n (n - 1) × (Fin (n + 1) × ℝ) =>
        realToInterval hn (p.1.1 ∘ π) k₀ p.2.2) := by
      unfold realToInterval
      split_ifs with hk0 hkn
      · exact ((continuous_apply (π ⟨0, hn⟩)).comp (continuous_subtype_val.comp continuous_fst)).sub
          (Real.continuous_exp.comp (continuous_snd.comp continuous_snd).neg)
      · exact ((continuous_apply (π ⟨n - 1, by omega⟩)).comp
            (continuous_subtype_val.comp continuous_fst)).add
          (Real.continuous_exp.comp (continuous_snd.comp continuous_snd))
      · refine Continuous.div ?_ ?_ (fun p => by positivity)
        · exact ((continuous_apply (π ⟨k₀.1 - 1, by omega⟩)).comp
              (continuous_subtype_val.comp continuous_fst)).add
            (((continuous_apply (π ⟨k₀.1, by omega⟩)).comp
              (continuous_subtype_val.comp continuous_fst)).mul
              (Real.continuous_exp.comp (continuous_snd.comp continuous_snd)))
        · exact continuous_const.add (Real.continuous_exp.comp (continuous_snd.comp continuous_snd))
    have hcont_local : Continuous localVal := by
      refine continuous_pi fun j => ?_
      refine Fin.lastCases (motive := fun j => Continuous (fun p => localVal p j)) ?_ (fun j' => ?_) j
      · have h : (fun p : partialConf n (n - 1) × (Fin (n + 1) × ℝ) => localVal p (Fin.last n)) =
            fun p => realToInterval hn (p.1.1 ∘ π) k₀ p.2.2 := by
          ext p; simp [localVal, Fin.snoc_last]
        rw [h]
        exact hcont_t
      · have h : (fun p : partialConf n (n - 1) × (Fin (n + 1) × ℝ) => localVal p j'.castSucc) =
            fun p => p.1.1 j' := by
          ext p; simp [localVal, Fin.snoc_castSucc]
        rw [h]
        exact (continuous_apply j').comp (continuous_subtype_val.comp continuous_fst)
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (hcont_local.continuousAt.congr hEq_val.symm)
  exact ⟨
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv },
    fun _ => rfl⟩

private lemma cohen_homeomorph_factorial (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (partialConf n (n - 1) ≃ₜ Fin (Nat.factorial n) × (Fin n → ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have huniv : partialConf 1 0 = Set.univ := by
      rw [partialConf, partialDiag_zero le_rfl, Set.compl_empty]
    let e1 : partialConf 1 0 ≃ₜ (Fin 1 → ℝ) :=
      (Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ (Fin 1 → ℝ))
    let e2 : (Fin 1 → ℝ) ≃ₜ Fin 1 × (Fin 1 → ℝ) :=
      { toFun := fun x => (0, x)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
        continuous_toFun := continuous_const.prodMk continuous_id
        continuous_invFun := continuous_snd }
    exact ⟨e1.trans e2⟩
  | succ k hk ih =>
    obtain ⟨ek⟩ := ih
    obtain ⟨eb, _⟩ := cohen_trivial_bundle k hk
    have hfact : Nat.factorial k * (k + 1) = Nat.factorial (k + 1) := by
      rw [Nat.factorial_succ, mul_comm]
    let eFin : Fin (Nat.factorial k) × Fin (k + 1) ≃ₜ Fin (Nat.factorial (k + 1)) :=
      (finProdFinEquiv.trans (finCongr hfact)).toHomeomorphOfDiscrete
    let eSnoc : (Fin k → ℝ) × ℝ ≃ₜ (Fin (k + 1) → ℝ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun x => (forgetLast x, x (Fin.last k))
        left_inv := fun p => by
          ext j
          · simp [forgetLast, Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
        right_inv := fun x => by
          ext j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [Fin.snoc_last]
          · simp [forgetLast, Fin.snoc_castSucc]
        continuous_toFun := continuous_pi fun j => by
          refine Fin.lastCases (motive := fun j => Continuous (fun p : (Fin k → ℝ) × ℝ =>
              Fin.snoc (α := fun _ => ℝ) p.1 p.2 j)) ?_ (fun j' => ?_) j
          · convert continuous_snd using 1
            ext p; simp [Fin.snoc_last]
          · convert (continuous_apply j').comp continuous_fst using 1
            ext p; simp [Fin.snoc_castSucc]
        continuous_invFun :=
          (continuous_pi fun j => continuous_apply j.castSucc).prodMk
            (continuous_apply (Fin.last k)) }
    let eSwap : (Fin (Nat.factorial k) × (Fin k → ℝ)) × (Fin (k + 1) × ℝ) ≃ₜ
        (Fin (Nat.factorial k) × Fin (k + 1)) × ((Fin k → ℝ) × ℝ) :=
      { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
        continuous_invFun :=
          ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)) }
    exact ⟨eb.trans ((ek.prodCongr (Homeomorph.refl _)).trans
      (eSwap.trans (eFin.prodCongr eSnoc)))⟩

/-! ### Part 3: Exact homotopy equivalence `partialConf n 1 ≃ zeroSumSphere n` (`n ≥ 2`) -/

private lemma mem_partialConf_one_iff {n : ℕ} (x : Fin n → ℝ) :
    x ∈ partialConf n 1 ↔ ∃ a b : Fin n, x a ≠ x b := by
  simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, distinctCount]
  constructor
  · intro hlt
    rw [Finset.one_lt_card] at hlt
    rcases hlt with ⟨r₁, hr₁, r₂, hr₂, hne⟩
    rcases Finset.mem_image.mp hr₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨b, _, rfl⟩
    exact ⟨a, b, hne⟩
  · rintro ⟨a, b, hne⟩
    exact Finset.one_lt_card.mpr ⟨x a, Finset.mem_image_of_mem x (Finset.mem_univ a),
      x b, Finset.mem_image_of_mem x (Finset.mem_univ b), hne⟩

private noncomputable def coordMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, x k) / (n : ℝ)

private noncomputable def centeredVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k => x k - coordMean x

private noncomputable def centeredNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin n, (centeredVec x k) ^ 2)

private lemma sum_centeredVec {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∑ k : Fin n, centeredVec x k = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [centeredVec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    coordMean]
  rw [mul_div_cancel₀ _ hn0, sub_self]

private lemma centeredNorm_pos_of_mem_partialConf_one {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ partialConf n 1) : 0 < centeredNorm x := by
  obtain ⟨a, b, hne⟩ := (mem_partialConf_one_iff x).mp hx
  have hsum_pos : 0 < ∑ k : Fin n, (centeredVec x k) ^ 2 := by
    by_cases ha : centeredVec x a = 0
    · have hb : centeredVec x b ≠ 0 := by
        intro hb
        apply hne
        have h1 : x a = coordMean x := sub_eq_zero.mp ha
        have h2 : x b = coordMean x := sub_eq_zero.mp hb
        linarith
      exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨b, Finset.mem_univ b, sq_pos_of_ne_zero hb⟩
    · exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨a, Finset.mem_univ a, sq_pos_of_ne_zero ha⟩
  exact Real.sqrt_pos.mpr hsum_pos

private lemma partialConf_one_homotopyEquiv (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv (partialConf n 1) (zeroSumSphere n)) := by
  have hn1 : 1 ≤ n := by omega
  have hcont_mean : Continuous (fun x : Fin n → ℝ => coordMean x) :=
    (continuous_finsetSum Finset.univ fun k _ => continuous_apply k).div_const _
  have hcont_cent : Continuous (fun x : Fin n → ℝ => centeredVec x) :=
    continuous_pi fun k => (continuous_apply k).sub hcont_mean
  have hcont_norm : Continuous (fun x : Fin n → ℝ => centeredNorm x) :=
    Real.continuous_sqrt.comp
      (continuous_finsetSum Finset.univ fun k _ =>
        ((continuous_apply k).comp hcont_cent).pow 2)
  have hto_mem : ∀ x : partialConf n 1,
      (fun k => centeredVec x.1 k / centeredNorm x.1) ∈ zeroSumSphere n := by
    intro x
    have hr : 0 < centeredNorm x.1 := centeredNorm_pos_of_mem_partialConf_one x.2
    refine ⟨?_, ?_⟩
    · simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, sum_centeredVec hn1, zero_mul]
    · simp_rw [div_pow, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      have hsq : centeredNorm x.1 ^ 2 = ∑ k : Fin n, (centeredVec x.1 k) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
      rw [← hsq, mul_inv_cancel₀ (sq_pos_of_pos hr).ne']
  let toFun : C(partialConf n 1, zeroSumSphere n) :=
    ⟨fun x => ⟨fun k => centeredVec x.1 k / centeredNorm x.1, hto_mem x⟩,
      Continuous.subtype_mk (continuous_pi fun k =>
        ((continuous_apply k).comp (hcont_cent.comp continuous_subtype_val)).div
          (hcont_norm.comp continuous_subtype_val)
          (fun x => (centeredNorm_pos_of_mem_partialConf_one x.2).ne')) hto_mem⟩
  have hinv_mem : ∀ v : zeroSumSphere n, v.1 ∈ partialConf n 1 := by
    intro v
    rw [mem_partialConf_one_iff]
    by_contra hconst
    push Not at hconst
    have hv0 : ∀ k : Fin n, v.1 k = 0 := by
      intro k
      have hsum : ∑ j : Fin n, v.1 j = (n : ℝ) * v.1 k := by
        have : ∑ j : Fin n, v.1 j = ∑ _ : Fin n, v.1 k :=
          Finset.sum_congr rfl fun j _ => hconst j k
        rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [v.2.1] at hsum
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp hsum.symm).resolve_left hn0
    have hsq : ∑ k : Fin n, (v.1 k) ^ 2 = 0 := by simp [hv0]
    linarith [v.2.2]
  let invFun : C(zeroSumSphere n, partialConf n 1) :=
    ⟨fun v => ⟨v.1, hinv_mem v⟩, Continuous.subtype_mk continuous_subtype_val hinv_mem⟩
  have hright_eq : toFun.comp invFun = ContinuousMap.id (zeroSumSphere n) := by
    ext v k
    have hmean : coordMean v.1 = 0 := by simp [coordMean, v.2.1]
    have hcent : centeredVec v.1 = v.1 := by ext j; simp [centeredVec, hmean]
    have hnorm : centeredNorm v.1 = 1 := by simp [centeredNorm, hcent, v.2.2]
    change centeredVec v.1 k / centeredNorm v.1 = v.1 k
    rw [hcent, hnorm, div_one]
  let H_left : ContinuousMap.Homotopy (invFun.comp toFun) (ContinuousMap.id (partialConf n 1)) :=
    { toFun := fun p =>
        let t : ℝ := p.1.1
        let x := p.2
        ⟨fun k => (1 - t) * (centeredVec x.1 k / centeredNorm x.1) + t * x.1 k, by
          rw [mem_partialConf_one_iff]
          obtain ⟨a, b, hne⟩ := (mem_partialConf_one_iff x.1).mp x.2
          have hr : 0 < centeredNorm x.1 := centeredNorm_pos_of_mem_partialConf_one x.2
          have ht0 : 0 ≤ t := p.1.2.1
          have ht1 : t ≤ 1 := p.1.2.2
          have hcoeff : 0 < (1 - t) / centeredNorm x.1 + t := by
            by_cases ht : t = 0
            · rw [ht, sub_zero, add_zero]
              exact div_pos zero_lt_one hr
            · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
              have hnonneg : 0 ≤ (1 - t) / centeredNorm x.1 := div_nonneg (by linarith) hr.le
              linarith
          refine ⟨a, b, fun heq => hne ?_⟩
          have hdiff : ((1 - t) / centeredNorm x.1 + t) * (x.1 a - x.1 b) = 0 := by
            have h1 : (1 - t) * (centeredVec x.1 a / centeredNorm x.1) + t * x.1 a -
                ((1 - t) * (centeredVec x.1 b / centeredNorm x.1) + t * x.1 b) = 0 :=
              sub_eq_zero.mpr heq
            have h2 : centeredVec x.1 a - centeredVec x.1 b = x.1 a - x.1 b := by
              simp [centeredVec]
            calc
              ((1 - t) / centeredNorm x.1 + t) * (x.1 a - x.1 b)
                  = (1 - t) * ((centeredVec x.1 a - centeredVec x.1 b) / centeredNorm x.1) +
                    t * (x.1 a - x.1 b) := by rw [h2]; ring
              _ = (1 - t) * (centeredVec x.1 a / centeredNorm x.1) + t * x.1 a -
                    ((1 - t) * (centeredVec x.1 b / centeredNorm x.1) + t * x.1 b) := by ring
              _ = 0 := h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoeff.ne')⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun k =>
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (((continuous_apply k).comp (hcont_cent.comp (continuous_subtype_val.comp continuous_snd))).div
            (hcont_norm.comp (continuous_subtype_val.comp continuous_snd))
            (fun p => (centeredNorm_pos_of_mem_partialConf_one p.2.2).ne'))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)))) _
      map_zero_left := fun x => by
        apply Subtype.ext
        ext k
        simp [invFun, toFun]
      map_one_left := fun x => by
        apply Subtype.ext
        ext k
        simp }
  exact ⟨
    { toFun := toFun
      invFun := invFun
      left_inv := ⟨H_left⟩
      right_inv := ⟨hright_eq ▸ ContinuousMap.Homotopy.refl _⟩ }⟩

/-! ### Part 4: Path-connectedness of `partialConf n i` for `1 ≤ i` and `i + 2 ≤ n` -/

private lemma joinedIn_injective_of_mem_partialConf {n i : ℕ} (hi : i < n)
    {x : Fin n → ℝ} (hx : x ∈ partialConf n i) :
    ∃ y : Fin n → ℝ, Function.Injective y ∧ JoinedIn (partialConf n i) x y := by
  let v : Fin n → ℝ := fun k => (k.1 : ℝ)
  have hv_inj : Function.Injective v := fun a b h => Fin.ext (Nat.cast_injective h)
  let pairs : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => x p.1 ≠ x p.2)
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      ∀ a b : Fin n, x a ≠ x b → ε * |v a - v b| < |x a - x b| := by
    by_cases hne : pairs.Nonempty
    · let f : Fin n × Fin n → ℝ := fun p => |x p.1 - x p.2| / (|v p.1 - v p.2| + 1)
      obtain ⟨p₀, hp₀, hmin⟩ := pairs.exists_min_image f hne
      have hp₀_ne : x p₀.1 ≠ x p₀.2 := (Finset.mem_filter.mp hp₀).2
      have hf_pos : 0 < f p₀ :=
        div_pos (abs_pos.mpr (sub_ne_zero.mpr hp₀_ne)) (by positivity)
      refine ⟨f p₀ / 2, half_pos hf_pos, fun a b hab => ?_⟩
      have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      have hle : f p₀ ≤ f (a, b) := hmin (a, b) hmem
      have hden : 0 < |v a - v b| + 1 := by positivity
      calc
        (f p₀ / 2) * |v a - v b|
            ≤ (f (a, b) / 2) * |v a - v b| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < f (a, b) * (|v a - v b| + 1) := by
              have hfab : 0 < f (a, b) :=
                div_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) hden
              nlinarith [abs_nonneg (v a - v b)]
        _ = |x a - x b| := div_mul_cancel₀ _ hden.ne'
    · refine ⟨1, zero_lt_one, fun a b hab => ?_⟩
      exfalso
      exact hne ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  obtain ⟨ε, hε, hbound⟩ := hε_exists
  let γFun : I → (Fin n → ℝ) := fun t k => x k + (t.1 * ε) * v k
  have hinj_pos : ∀ t : I, 0 < t.1 → Function.Injective (γFun t) := by
    intro t ht a b hab
    by_contra hne
    have hdiff : (x a - x b) + (t.1 * ε) * (v a - v b) = 0 := by
      have h1 : γFun t a = γFun t b := hab
      dsimp only [γFun] at h1
      linarith
    by_cases hxab : x a = x b
    · rw [hxab, sub_self, zero_add] at hdiff
      have hte : t.1 * ε ≠ 0 := (mul_pos ht hε).ne'
      have hv0 : v a - v b = 0 := (mul_eq_zero.mp hdiff).resolve_left hte
      exact hne (hv_inj (sub_eq_zero.mp hv0))
    · have h1 : |x a - x b| = (t.1 * ε) * |v a - v b| := by
        have : x a - x b = -((t.1 * ε) * (v a - v b)) := eq_neg_of_add_eq_zero_left hdiff
        rw [this, abs_neg, abs_mul, abs_of_pos (mul_pos ht hε)]
      have h2 : (t.1 * ε) * |v a - v b| ≤ ε * |v a - v b| := by
        have ht1 : t.1 ≤ 1 := t.2.2
        have hmul : t.1 * ε ≤ ε := by nlinarith
        exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
      linarith [hbound a b hxab]
  let γ : Path x (γFun 1) :=
    { toFun := γFun
      continuous_toFun := continuous_pi fun k =>
        continuous_const.add (((continuous_subtype_val.mul continuous_const).mul continuous_const))
      source' := by ext k; simp [γFun]
      target' := rfl }
  refine ⟨γFun 1, hinj_pos 1 zero_lt_one, γ, fun t => ?_⟩
  by_cases ht0 : t.1 = 0
  · have hEq : γ t = x := by ext k; simp [γ, γFun, ht0]
    rwa [hEq]
  · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have hinj : Function.Injective (γ t) := hinj_pos t htpos
    simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
      distinctCount]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    exact hi

private lemma joinedIn_same_chamber {n i : ℕ} (hi : i < n)
    {x y : Fin n → ℝ} (hx : Function.Injective x) (_hy : Function.Injective y)
    (hord : ∀ a b : Fin n, x a < x b ↔ y a < y b) :
    JoinedIn (partialConf n i) x y := by
  let γ : Path x y :=
    { toFun := fun t k => (1 - t.1) * x k + t.1 * y k
      continuous_toFun := continuous_pi fun k =>
        ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      source' := by ext k; simp
      target' := by ext k; simp }
  refine ⟨γ, fun t => ?_⟩
  have hinj : Function.Injective (γ t) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hx h)) with hlt | hgt
    · have hylt : y a < y b := (hord a b).mp hlt
      have h1 : γ t a < γ t b := by
        change (1 - t.1) * x a + t.1 * y a < (1 - t.1) * x b + t.1 * y b
        by_cases ht0 : t.1 = 0
        · rw [ht0]; linarith
        · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have h2 : (1 - t.1) * x a ≤ (1 - t.1) * x b :=
            mul_le_mul_of_nonneg_left hlt.le (by linarith [t.2.2])
          have h3 : t.1 * y a < t.1 * y b := mul_lt_mul_of_pos_left hylt htpos
          linarith
      linarith
    · have hygt : y b < y a := (hord b a).mp hgt
      have h1 : γ t b < γ t a := by
        change (1 - t.1) * x b + t.1 * y b < (1 - t.1) * x a + t.1 * y a
        by_cases ht0 : t.1 = 0
        · rw [ht0]; linarith
        · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have h2 : (1 - t.1) * x b ≤ (1 - t.1) * x a :=
            mul_le_mul_of_nonneg_left hgt.le (by linarith [t.2.2])
          have h3 : t.1 * y b < t.1 * y a := mul_lt_mul_of_pos_left hygt htpos
          linarith
      linarith
  simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, distinctCount]
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  exact hi

private def permVec {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  fun k => ((π k).1 : ℝ)

private lemma permVec_injective {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (permVec π) :=
  fun _ _ h => π.injective (Fin.ext (Nat.cast_injective h))

private lemma joinedIn_permVec_adj_swap {n i : ℕ} (hin : i + 2 ≤ n)
    (π : Equiv.Perm (Fin n)) {a b : Fin n} (hadj : (π a).1 + 1 = (π b).1) :
    JoinedIn (partialConf n i) (permVec π) (permVec (π * Equiv.swap a b)) := by
  have hab_ne : a ≠ b := by
    intro h
    rw [h] at hadj
    omega
  let γ : Path (permVec π) (permVec (π * Equiv.swap a b)) :=
    { toFun := fun t k => (1 - t.1) * permVec π k + t.1 * permVec (π * Equiv.swap a b) k
      continuous_toFun := continuous_pi fun k =>
        ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      source' := by ext k; simp
      target' := by ext k; simp }
  refine ⟨γ, fun t => ?_⟩
  simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, distinctCount]
  let S : Finset (Fin n) := Finset.univ.erase b
  have hS_card : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
  have hS_inj : Set.InjOn (γ t) (S : Set (Fin n)) := by
    intro c hc d hd hcd
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
    have hval_other : ∀ k : Fin n, k ≠ a → k ≠ b → γ t k = ((π k).1 : ℝ) := by
      intro k hka hkb
      change (1 - t.1) * ((π k).1 : ℝ) + t.1 * (((π (Equiv.swap a b k)).1 : ℝ)) = ((π k).1 : ℝ)
      rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
      ring
    have hval_a : γ t a = ((π a).1 : ℝ) + t.1 := by
      change (1 - t.1) * ((π a).1 : ℝ) + t.1 * (((π (Equiv.swap a b a)).1 : ℝ)) =
        ((π a).1 : ℝ) + t.1
      rw [Equiv.swap_apply_left, ← hadj]
      push_cast
      ring
    by_cases hca : c = a
    · by_cases hda : d = a
      · rw [hca, hda]
      · exfalso
        rw [hca, hval_a, hval_other d hda hdb] at hcd
        have hsd_ne_a : (π d).1 ≠ (π a).1 := fun h => hda (π.injective (Fin.ext h))
        have hsd_ne_b : (π d).1 ≠ (π b).1 := fun h => hdb (π.injective (Fin.ext h))
        rcases lt_or_gt_of_ne hsd_ne_a with hlt | hgt
        · have hle : ((π d).1 : ℝ) + 1 ≤ ((π a).1 : ℝ) := by exact_mod_cast hlt
          linarith [t.2.1]
        · have hgt2 : (π b).1 < (π d).1 := by omega
          have hle : ((π a).1 : ℝ) + 2 ≤ ((π d).1 : ℝ) := by
            have : (π a).1 + 2 ≤ (π d).1 := by omega
            exact_mod_cast this
          linarith [t.2.2]
    · by_cases hda : d = a
      · exfalso
        rw [hda, hval_a, hval_other c hca hcb] at hcd
        have hsc_ne_a : (π c).1 ≠ (π a).1 := fun h => hca (π.injective (Fin.ext h))
        have hsc_ne_b : (π c).1 ≠ (π b).1 := fun h => hcb (π.injective (Fin.ext h))
        rcases lt_or_gt_of_ne hsc_ne_a with hlt | hgt
        · have hle : ((π c).1 : ℝ) + 1 ≤ ((π a).1 : ℝ) := by exact_mod_cast hlt
          linarith [t.2.1]
        · have hgt2 : (π b).1 < (π c).1 := by omega
          have hle : ((π a).1 : ℝ) + 2 ≤ ((π c).1 : ℝ) := by
            have : (π a).1 + 2 ≤ (π c).1 := by omega
            exact_mod_cast this
          linarith [t.2.2]
      · rw [hval_other c hca hcb, hval_other d hda hdb] at hcd
        exact π.injective (Fin.ext (Nat.cast_injective hcd))
  have hsub : S.image (γ t) ⊆ Finset.univ.image (γ t) :=
    Finset.image_subset_image (Finset.subset_univ S)
  calc
    i < n - 1 := by omega
    _ = S.card := hS_card.symm
    _ = (S.image (γ t)).card := (Finset.card_image_of_injOn hS_inj).symm
    _ ≤ (Finset.univ.image (γ t)).card := Finset.card_le_card hsub

private lemma joinedIn_permVec_swap {n i : ℕ} (hin : i + 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    JoinedIn (partialConf n i) (permVec π) (permVec (π * Equiv.swap a b)) := by
  suffices h : ∀ (d : ℕ) (π : Equiv.Perm (Fin n)) (a b : Fin n),
      (π a).1 ≤ (π b).1 → (π b).1 - (π a).1 = d →
      JoinedIn (partialConf n i) (permVec π) (permVec (π * Equiv.swap a b)) by
    rcases le_total (π a).1 (π b).1 with hle | hle
    · exact h _ π a b hle rfl
    · rw [Equiv.swap_comm]
      exact h _ π b a hle rfl
  intro d
  induction d with
  | zero =>
    intro π a b hle hdiff
    have hab : a = b := π.injective (Fin.ext (by omega))
    subst hab
    simp only [Equiv.swap_self]
    change JoinedIn (partialConf n i) (permVec π) (permVec π)
    refine JoinedIn.refl ?_
    simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, distinctCount]
    rw [Finset.card_image_of_injective _ (permVec_injective π), Finset.card_fin]
    omega
  | succ m ih =>
    intro π a b hle hdiff
    by_cases hm : m = 0
    · exact joinedIn_permVec_adj_swap hin π (by omega)
    · let c : Fin n := π.symm ⟨(π a).1 + 1, by omega⟩
      have hπc : (π c).1 = (π a).1 + 1 := by simp [c]
      have hca : c ≠ a := fun h => by rw [h] at hπc; omega
      have hcb : c ≠ b := fun h => by rw [h] at hπc; omega
      have hab : a ≠ b := fun h => by rw [h] at hdiff; omega
      have h1 : JoinedIn (partialConf n i) (permVec π) (permVec (π * Equiv.swap a c)) :=
        joinedIn_permVec_adj_swap hin π hπc.symm
      let π₁ := π * Equiv.swap a c
      have hπ₁a : (π₁ a).1 = (π a).1 + 1 := by simp [π₁, hπc]
      have hπ₁b : (π₁ b).1 = (π b).1 := by
        simp [π₁, Equiv.swap_apply_of_ne_of_ne hab.symm hcb.symm]
      have h2 : JoinedIn (partialConf n i) (permVec π₁) (permVec (π₁ * Equiv.swap a b)) :=
        ih π₁ a b (by omega) (by omega)
      let π₂ := π₁ * Equiv.swap a b
      have hπ₂c : (π₂ c).1 = (π a).1 := by
        simp [π₂, π₁, Equiv.swap_apply_of_ne_of_ne hca hcb]
      have hπ₂b : (π₂ b).1 = (π a).1 + 1 := by
        simp [π₂, π₁, Equiv.swap_apply_right, hπc]
      have h3 : JoinedIn (partialConf n i) (permVec π₂) (permVec (π₂ * Equiv.swap c b)) :=
        joinedIn_permVec_adj_swap hin π₂ (by omega)
      have hprod : π₂ * Equiv.swap c b = π * Equiv.swap a b := by
        ext k
        simp only [π₂, π₁, Equiv.Perm.mul_apply]
        by_cases hka : k = a
        · subst hka
          rw [Equiv.swap_apply_of_ne_of_ne hca.symm hab, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hab.symm hcb.symm]
        · by_cases hkb : k = b
          · subst hkb
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hca hcb,
              Equiv.swap_apply_right, Equiv.swap_apply_right]
          · by_cases hkc : k = c
            · subst hkc
              rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hca hcb]
            · rw [Equiv.swap_apply_of_ne_of_ne hkc hkb,
                Equiv.swap_apply_of_ne_of_ne hka hkb,
                Equiv.swap_apply_of_ne_of_ne hka hkc]
      rw [hprod] at h3
      exact (h1.trans h2).trans h3

private lemma joinedIn_permVec_one {n i : ℕ} (hin : i + 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    JoinedIn (partialConf n i) (permVec π) (permVec (1 : Equiv.Perm (Fin n))) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    refine JoinedIn.refl ?_
    simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, distinctCount]
    rw [Finset.card_image_of_injective _ (permVec_injective 1), Finset.card_fin]
    omega
  | swap_mul τ a b _ ih =>
    have hswap : JoinedIn (partialConf n i) (permVec (Equiv.swap a b * τ))
        (permVec ((Equiv.swap a b * τ) * Equiv.swap (τ.symm a) (τ.symm b))) :=
      joinedIn_permVec_swap hin (Equiv.swap a b * τ) (τ.symm a) (τ.symm b)
    have hmul : (Equiv.swap a b * τ) * Equiv.swap (τ.symm a) (τ.symm b) = τ := by
      ext k
      simp only [Equiv.Perm.mul_apply]
      by_cases h1 : k = τ.symm a
      · subst h1; simp
      · by_cases h2 : k = τ.symm b
        · subst h2; simp
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have h1' : τ k ≠ a := fun h => h1 (by simp [← h])
          have h2' : τ k ≠ b := fun h => h2 (by simp [← h])
          rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
    rw [hmul] at hswap
    exact hswap.trans ih

private lemma isPathConnected_partialConf {n i : ℕ} (_hi : 1 ≤ i) (hin : i + 2 ≤ n) :
    IsPathConnected (partialConf n i) := by
  have hi_lt : i < n := by omega
  let x₀ : Fin n → ℝ := permVec (1 : Equiv.Perm (Fin n))
  have hx₀ : x₀ ∈ partialConf n i := by
    simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, distinctCount]
    rw [Finset.card_image_of_injective _ (permVec_injective 1), Finset.card_fin]
    exact hi_lt
  refine ⟨x₀, hx₀, fun x hx => ?_⟩
  obtain ⟨y, hy_inj, hxy⟩ := joinedIn_injective_of_mem_partialConf hi_lt hx
  let π : Equiv.Perm (Fin n) := (sortPerm y).symm
  have hord : ∀ a b : Fin n, y a < y b ↔ permVec π a < permVec π b := by
    intro a b
    have hs : StrictMono (y ∘ sortPerm y) := strictMono_comp_sortPerm hy_inj
    constructor
    · intro hlt
      have hlt' : (y ∘ sortPerm y) (π a) < (y ∘ sortPerm y) (π b) := by
        simpa [π] using hlt
      have hfin : π a < π b := hs.lt_iff_lt.mp hlt'
      exact Nat.cast_lt.mpr hfin
    · intro hlt
      have hfin : π a < π b := Nat.cast_lt.mp hlt
      have hlt' : (y ∘ sortPerm y) (π a) < (y ∘ sortPerm y) (π b) := hs hfin
      simpa [π] using hlt'
  have hyπ : JoinedIn (partialConf n i) y (permVec π) :=
    joinedIn_same_chamber hi_lt hy_inj (permVec_injective π) hord
  have hπ0 : JoinedIn (partialConf n i) (permVec π) x₀ :=
    joinedIn_permVec_one hin π
  exact (hxy.trans (hyπ.trans hπ0)).symm

/-! ### Part 5: Fiber dichotomy and failure of the fibration property -/

private lemma forgetLast_mem_partialConf {n i : ℕ} (hi : 1 ≤ i) (x : partialConf (n + 1) i) :
    forgetLast x.1 ∈ partialConf n (i - 1) := by
  have hx : i < distinctCount x.1 := by
    simpa [partialConf, partialDiag] using x.2
  simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hsub : Finset.univ.image x.1 ⊆
      insert (x.1 (Fin.last n)) (Finset.univ.image (forgetLast x.1)) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, rfl⟩)
  have hle : distinctCount x.1 ≤ distinctCount (forgetLast x.1) + 1 := by
    calc
      (Finset.univ.image x.1).card
          ≤ (insert (x.1 (Fin.last n)) (Finset.univ.image (forgetLast x.1))).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ.image (forgetLast x.1)).card + 1 := Finset.card_insert_le _ _
  omega

private lemma forgetLast_surjective {n i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) :
    ∀ y ∈ partialConf n (i - 1), ∃ x : partialConf (n + 1) i, forgetLast x.1 = y := by
  intro y hy
  have hy_cnt : i - 1 < distinctCount y := by
    simpa [partialConf, partialDiag] using hy
  have hne : (Finset.univ.image y).Nonempty :=
    ⟨y ⟨0, by omega⟩, Finset.mem_image_of_mem y (Finset.mem_univ _)⟩
  let t : ℝ := (Finset.univ.image y).max' hne + 1
  have ht_not : t ∉ Finset.univ.image y := by
    intro hmem
    have hle := Finset.le_max' (Finset.univ.image y) t hmem
    dsimp only [t] at hle
    linarith
  have hx_mem : Fin.snoc y t ∈ partialConf (n + 1) i := by
    simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, distinctCount]
    have himg : Finset.univ.image (Fin.snoc y t) = insert t (Finset.univ.image y) := by
      ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · left; simp [Fin.snoc_last]
        · right; exact ⟨k', by simp [Fin.snoc_castSucc]⟩
      · rintro (rfl | ⟨k', rfl⟩)
        · exact ⟨Fin.last n, by simp [Fin.snoc_last]⟩
        · exact ⟨k'.castSucc, by simp [Fin.snoc_castSucc]⟩
    rw [himg, Finset.card_insert_of_notMem ht_not]
    change i < distinctCount y + 1
    omega
  refine ⟨⟨Fin.snoc y t, hx_mem⟩, ?_⟩
  ext k
  simp [forgetLast, Fin.snoc_castSucc]

private lemma fiber_dichotomy_and_no_homotopyEquiv (n i : ℕ) (hi : 1 ≤ i) (hin : i + 1 ≤ n) :
    (∀ x : partialConf (n + 1) i, forgetLast x.1 ∈ partialConf n (i - 1)) ∧
    (∀ y ∈ partialConf n (i - 1),
      ∃ x : partialConf (n + 1) i, forgetLast x.1 = y) ∧
    IsPathConnected (partialConf n (i - 1)) ∧
    ∃ y₁ y₂ : partialConf n (i - 1),
      distinctCount y₁.1 = i ∧
      i + 1 ≤ distinctCount y₂.1 ∧
      ¬ IsPathConnected { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 } ∧
      Nonempty ({ x : partialConf (n + 1) i | forgetLast x.1 = y₂.1 } ≃ₜ ℝ) ∧
      IsEmpty (ContinuousMap.HomotopyEquiv
        { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 }
        { x : partialConf (n + 1) i | forgetLast x.1 = y₂.1 }) := by
  have hbase_pc : IsPathConnected (partialConf n (i - 1)) := by
    by_cases hi1 : i = 1
    · rw [hi1, Nat.sub_self, partialConf, partialDiag_zero (by omega), Set.compl_empty]
      exact isPathConnected_univ
    · exact isPathConnected_partialConf (by omega) (by omega)
  let y₁Fun : Fin n → ℝ := fun k => ((min k.1 (i - 1) : ℕ) : ℝ)
  have hy₁_img : Finset.univ.image y₁Fun = (Finset.range i).image (fun m : ℕ => (m : ℝ)) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨min k.1 (i - 1), by omega, by simp [y₁Fun]⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨⟨m, by omega⟩, ?_⟩
      simp [y₁Fun]
      omega
  have hy₁_cnt : distinctCount y₁Fun = i := by
    change (Finset.univ.image y₁Fun).card = i
    rw [hy₁_img, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hy₁_mem : y₁Fun ∈ partialConf n (i - 1) := by
    simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    omega
  let y₂Fun : Fin n → ℝ := fun k => (k.1 : ℝ)
  have hy₂_cnt : distinctCount y₂Fun = n := by
    change (Finset.univ.image y₂Fun).card = n
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Nat.cast_injective h)),
      Finset.card_fin]
  have hy₂_mem : y₂Fun ∈ partialConf n (i - 1) := by
    simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    omega
  let y₁ : partialConf n (i - 1) := ⟨y₁Fun, hy₁_mem⟩
  let y₂ : partialConf n (i - 1) := ⟨y₂Fun, hy₂_mem⟩
  have hsnoc_y₁_mem : ∀ t : ℝ, (∀ m : ℕ, m < i → t ≠ (m : ℝ)) →
      Fin.snoc y₁Fun t ∈ partialConf (n + 1) i := by
    intro t ht
    simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, distinctCount]
    have ht_not : t ∉ Finset.univ.image y₁Fun := by
      rw [hy₁_img]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨m, hm, hm_eq⟩
      exact ht m (Finset.mem_range.mp hm) hm_eq.symm
    have himg : Finset.univ.image (Fin.snoc y₁Fun t) = insert t (Finset.univ.image y₁Fun) := by
      ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · left; simp [Fin.snoc_last]
        · right; exact ⟨k', by simp [Fin.snoc_castSucc]⟩
      · rintro (rfl | ⟨k', rfl⟩)
        · exact ⟨Fin.last n, by simp [Fin.snoc_last]⟩
        · exact ⟨k'.castSucc, by simp [Fin.snoc_castSucc]⟩
    rw [himg, Finset.card_insert_of_notMem ht_not]
    change i < distinctCount y₁Fun + 1
    omega
  let p₁ : { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 } :=
    ⟨⟨Fin.snoc y₁Fun (-1), hsnoc_y₁_mem (-1) (fun m _ h => by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith)⟩, by ext k; simp [y₁, forgetLast, Fin.snoc_castSucc]⟩
  let p₂ : { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 } :=
    ⟨⟨Fin.snoc y₁Fun (i : ℝ), hsnoc_y₁_mem (i : ℝ) (fun m hm h => by
        have hlt : (m : ℝ) < (i : ℝ) := Nat.cast_lt.mpr hm
        linarith)⟩, by ext k; simp [y₁, forgetLast, Fin.snoc_castSucc]⟩
  have hnot_joined : ¬ Joined p₁ p₂ := by
    rintro ⟨γ⟩
    let g : ℝ → ℝ := fun t => (γ (Set.projIcc 0 1 zero_le_one t)).1.1 (Fin.last n)
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (((continuous_apply (Fin.last n)).comp
        (continuous_subtype_val.comp continuous_subtype_val)).comp
        (γ.continuous.comp continuous_projIcc)).continuousOn
    have hg0 : g 0 = -1 := by
      simp [g, p₁, Fin.snoc_last]
    have hg1 : g 1 = (i : ℝ) := by
      simp [g, p₂, Fin.snoc_last]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := by
      rw [hg0, hg1]
      have hi0 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      constructor <;> linarith
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont h0_mem
    let x := (γ (Set.projIcc 0 1 zero_le_one t)).1
    have hx_forg : forgetLast x.1 = y₁Fun := (γ (Set.projIcc 0 1 zero_le_one t)).2
    have hx_last : x.1 (Fin.last n) = 0 := hgt
    have hx_sub : Finset.univ.image x.1 ⊆ Finset.univ.image y₁Fun := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [hx_last, hy₁_img]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hi, by simp⟩
      · have hk' : x.1 k'.castSucc = y₁Fun k' := congr_fun hx_forg k'
        rw [hk']
        exact Finset.mem_image_of_mem y₁Fun (Finset.mem_univ k')
    have hle : distinctCount x.1 ≤ i := by
      calc
        distinctCount x.1 ≤ distinctCount y₁Fun := Finset.card_le_card hx_sub
        _ = i := hy₁_cnt
    have hgt_i : i < distinctCount x.1 := by simpa [partialConf, partialDiag] using x.2
    omega
  have hnot_pc : ¬ IsPathConnected { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 } := by
    intro hpc
    have hjoin : JoinedIn { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 } p₁.1 p₂.1 :=
      hpc.joinedIn p₁.1 p₁.2 p₂.1 p₂.2
    obtain ⟨γ, hγ⟩ := hjoin
    apply hnot_joined
    refine ⟨⟨⟨fun t => ⟨γ t, hγ t⟩, Continuous.subtype_mk γ.continuous _⟩, ?_, ?_⟩⟩
    · apply Subtype.ext; exact γ.source
    · apply Subtype.ext; exact γ.target
  have hsnoc_y₂_mem : ∀ t : ℝ, Fin.snoc y₂Fun t ∈ partialConf (n + 1) i := by
    intro t
    simp only [partialConf, partialDiag, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
      distinctCount]
    have hsub : Finset.univ.image y₂Fun ⊆ Finset.univ.image (Fin.snoc y₂Fun t) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      exact Finset.mem_image.mpr ⟨k.castSucc, Finset.mem_univ _, by simp [Fin.snoc_castSucc]⟩
    have hle := Finset.card_le_card hsub
    change distinctCount y₂Fun ≤ (Finset.univ.image (Fin.snoc y₂Fun t)).card at hle
    omega
  have hsnoc_y₂_forg : ∀ t : ℝ,
      (⟨Fin.snoc y₂Fun t, hsnoc_y₂_mem t⟩ : partialConf (n + 1) i) ∈
        { x : partialConf (n + 1) i | forgetLast x.1 = y₂.1 } := by
    intro t
    ext k
    simp [y₂, forgetLast, Fin.snoc_castSucc]
  have hfib₂_homeo : { x : partialConf (n + 1) i | forgetLast x.1 = y₂.1 } ≃ₜ ℝ :=
    { toFun := fun x => x.1.1 (Fin.last n)
      invFun := fun t => ⟨⟨Fin.snoc y₂Fun t, hsnoc_y₂_mem t⟩, hsnoc_y₂_forg t⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        ext k
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · simp [Fin.snoc_last]
        · have hk' : x.1.1 k'.castSucc = y₂Fun k' := congr_fun x.2 k'
          simp [Fin.snoc_castSucc, hk']
      right_inv := fun t => by simp [Fin.snoc_last]
      continuous_toFun :=
        (continuous_apply (Fin.last n)).comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun k => by
        refine Fin.lastCases (motive := fun k => Continuous (fun t : ℝ => Fin.snoc (α := fun _ => ℝ) y₂Fun t k))
          ?_ (fun k' => ?_) k
        · convert continuous_id using 1
          ext t; simp [Fin.snoc_last]
        · convert continuous_const (y := y₂Fun k') using 1
          ext t; simp [Fin.snoc_castSucc]) hsnoc_y₂_mem) hsnoc_y₂_forg }
  have hno_he : IsEmpty (ContinuousMap.HomotopyEquiv
      { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 }
      { x : partialConf (n + 1) i | forgetLast x.1 = y₂.1 }) := by
    refine ⟨fun e => hnot_joined ?_⟩
    have hmid_real : Joined (hfib₂_homeo (e.toFun p₁)) (hfib₂_homeo (e.toFun p₂)) :=
      PathConnectedSpace.joined _ _
    have hmid : Joined (e.invFun (e.toFun p₁)) (e.invFun (e.toFun p₂)) := by
      have hmap := hmid_real.map (e.invFun.continuous.comp hfib₂_homeo.symm.continuous)
      simpa using hmap
    obtain ⟨H⟩ := e.left_inv
    have hleft1 : Joined (e.invFun (e.toFun p₁)) p₁ := by
      refine ⟨⟨⟨fun t => H (t, p₁), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.map_zero_left p₁, H.map_one_left p₁⟩⟩
    have hleft2 : Joined (e.invFun (e.toFun p₂)) p₂ := by
      refine ⟨⟨⟨fun t => H (t, p₂), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.map_zero_left p₂, H.map_one_left p₂⟩⟩
    exact (hleft1.symm.trans hmid).trans hleft2
  exact ⟨forgetLast_mem_partialConf hi, forgetLast_surjective hi hin, hbase_pc,
    y₁, y₂, hy₁_cnt, by change i + 1 ≤ distinctCount y₂Fun; omega, hnot_pc, ⟨hfib₂_homeo⟩, hno_he⟩

end OMA.S_mo_394790

open OMA.S_mo_394790 in
theorem OMA.solution : type_of% @OMA.S_mo_394790.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ hn => partialDiag_zero hn,
      fun _ _ hni => partialDiag_eq_univ hni,
      partialDiag_eq_iUnion⟩
  · exact ⟨cohen_homeomorph_factorial, cohen_trivial_bundle⟩
  · exact partialConf_one_homotopyEquiv
  · exact fun _ _ hi hin => isPathConnected_partialConf hi hin
  · exact fiber_dichotomy_and_no_homotopyEquiv
