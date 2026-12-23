import OMAReductions.R_mo_217404_R1
import Mathlib.Combinatorics.Hall.Basic

-- Adapted from the Apache-2.0 open batch PR #183300 by zxcipo753.

-- The weighted Hall construction is a finite version of Knuth's two-way
-- rounding (SIAM J. Discrete Math. 8 (1995), doi:10.1137/S0895480194264757).

open Finset

private lemma matchingOfWeights {A B : Type} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (h₀ : ∀ a b, 0 ≤ W a b)
    (hr : ∀ a, ∑ b, W a b = 1) (hc : ∀ b, ∑ a, W a b = 1)
    (heq : Fintype.card A = Fintype.card B) :
    ∃ e : A ≃ B, ∀ a, 0 < W a (e a) := by
  classical
  let choices (a : A) := univ.filter (fun b => 0 < W a b)
  have hall (s : Finset A) : s.card ≤ (s.biUnion choices).card := by
    let u := s.biUnion choices
    have hrow (a : A) (ha : a ∈ s) : ∑ b ∈ u, W a b = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ u), hr a]
      intro b _ hb
      apply le_antisymm _ (h₀ a b)
      apply le_of_not_gt
      intro hw
      exact hb (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨mem_univ b, hw⟩⟩)
    have hcol (b : B) : ∑ a ∈ s, W a b ≤ 1 := calc
      _ ≤ ∑ a, W a b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun a _ _ => h₀ a b)
      _ = 1 := hc b
    have hcard : (s.card : ℝ) ≤ (u.card : ℝ) := calc
      (s.card : ℝ) = ∑ a ∈ s, (1 : ℝ) := by simp
      _ = ∑ a ∈ s, ∑ b ∈ u, W a b := Finset.sum_congr rfl fun a ha => (hrow a ha).symm
      _ = ∑ b ∈ u, ∑ a ∈ s, W a b := Finset.sum_comm
      _ ≤ ∑ b ∈ u, (1 : ℝ) := Finset.sum_le_sum fun b _ => hcol b
      _ = (u.card : ℝ) := by simp
    exact_mod_cast hcard
  obtain ⟨f, hf, hs⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, heq⟩)
  exact ⟨e, fun a => (mem_filter.mp (hs a)).2⟩

private def slotClamp (x : ℝ) (j : ℕ) : ℝ := min 1 (max 0 (x - j))

private lemma slotClamp_nonneg (x : ℝ) (j : ℕ) : 0 ≤ slotClamp x j :=
  le_min (by norm_num) (le_max_left _ _)

private lemma slotClamp_le_one (x : ℝ) (j : ℕ) : slotClamp x j ≤ 1 :=
  min_le_left _ _

private lemma sum_slotClamp (m : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ m) :
    ∑ j ∈ Finset.range m, slotClamp x j = x := by
  induction m with
  | zero => simpa using le_antisymm hx0 (show x ≤ 0 by simpa using hx)
  | succ m ih =>
    have hsucc : x ≤ (m : ℝ) + 1 := by exact_mod_cast hx
    rw [Finset.sum_range_succ]
    by_cases h : x ≤ (m : ℝ)
    · rw [ih h]
      simp [slotClamp, max_eq_left (show x - (m : ℝ) ≤ 0 by linarith)]
    · have hconst : ∀ j ∈ Finset.range m, slotClamp x j = 1 := by
        intro j hj
        have h₁ : (j : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)
        have h₂ : 1 ≤ x - (j : ℝ) := by linarith [lt_of_not_ge h]
        exact min_eq_left (h₂.trans (le_max_right 0 _))
      rw [Finset.sum_congr rfl hconst]
      have hdiff : 0 ≤ x - (m : ℝ) := by linarith [lt_of_not_ge h]
      have hle : x - (m : ℝ) ≤ 1 := by linarith
      simp [slotClamp, max_eq_right hdiff, min_eq_right hle]

private lemma sum_slotClamp_fin (m : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ m) :
    ∑ j : Fin m, slotClamp x j.val = x := by
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_slotClamp m x hx0 hx

private lemma slotEndpoints (x y : ℝ) (j : ℕ) (h : slotClamp x j < slotClamp y j) :
    (j : ℝ) < y ∧ x < (j : ℝ) + 1 := by
  constructor
  · by_contra! hy
    have hz : slotClamp y j = 0 := by simp [slotClamp, max_eq_left (sub_nonpos.mpr hy)]
    linarith [slotClamp_nonneg x j]
  · by_contra! hx
    have ho : slotClamp x j = 1 :=
      min_eq_left ((by linarith : (1 : ℝ) ≤ x - j).trans (le_max_right 0 _))
    linarith [slotClamp_le_one y j]

private lemma diffSum {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

private lemma countFromSlots {M N : ℕ} (e : Fin 4 × Fin M ≃ Fin N) (i : Fin 4)
    (p : Fin N → Prop) [DecidablePred p] :
    ((univ.filter (fun j => p j ∧ (e.symm j).1 = i)).card : ℝ) =
      ∑ a : Fin M, if p (e (i, a)) then (1 : ℝ) else 0 := by
  classical
  rw [← Finset.sum_boole]
  rw [← e.sum_comp (fun j : Fin N => if p j ∧ (e.symm j).1 = i then (1 : ℝ) else 0)]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem OMA.solution : OMA.R_mo_217404_R1.H2 := by
  classical
  intro m hm V hmono hzero hlast hsum
  let M := 3 * m
  have hM : (M : ℝ) = 3 * (m : ℝ) := by simp [M]
  have hbottom (i : Fin 4) (k : Fin (12 * m + 1)) : 0 ≤ V i k := by
    rw [← hzero i]
    exact hmono i (Fin.zero_le _)
  have htop (i : Fin 4) (k : Fin (12 * m + 1)) : V i k ≤ M := by
    rw [hM, ← hlast i]
    exact hmono i (Fin.le_last _)
  let W (a : Fin 4 × Fin M) (b : Fin (12 * m)) :=
    slotClamp (V a.1 b.succ) a.2.val - slotClamp (V a.1 b.castSucc) a.2.val
  have hnonneg (a : Fin 4 × Fin M) (b : Fin (12*m)) : 0 ≤ W a b := by
    have h := hmono a.1 b.castSucc_le_succ
    exact sub_nonneg.mpr (min_le_min_left _ (max_le_max_left _ (sub_le_sub_right h _)))
  have hrow (a : Fin 4 × Fin M) : ∑ b, W a b = 1 := by
    change (∑ b : Fin (12 * m),
      ((fun k => slotClamp (V a.1 k) a.2.val) b.succ -
      (fun k => slotClamp (V a.1 k) a.2.val) b.castSucc)) = 1
    rw [diffSum (fun k => slotClamp (V a.1 k) a.2.val), hzero, hlast]
    have hhi : 1 ≤ (M : ℝ) - a.2.val := by
      have : ((a.2.val + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast a.2.isLt
      push_cast at this
      linarith
    have enter : slotClamp (3 * (m : ℝ)) a.2.val = 1 := by
      rw [← hM]
      exact min_eq_left (hhi.trans (le_max_right 0 _))
    have start : slotClamp 0 a.2.val = 0 := by
      simp [slotClamp, max_eq_left (sub_nonpos.mpr (by positivity : (0 : ℝ) ≤ a.2.val))]
    rw [enter, start, sub_zero]
  have hcol (b : Fin (12 * m)) : ∑ a, W a b = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [W, Finset.sum_sub_distrib, sum_slotClamp_fin _ _ (hbottom _ _) (htop _ _), hsum]
    simp [Fin.val_succ]
  have heq : Fintype.card (Fin 4 × Fin M) = Fintype.card (Fin (12*m)) := by
    simp [M, Fintype.card_prod]
    omega
  obtain ⟨e, he⟩ := matchingOfWeights W hnonneg hrow hcol heq
  let w (b : Fin (12*m)) := (e.symm b).1
  have hend (i : Fin 4) (j : Fin M) :
      (j.val : ℝ) < V i (e (i,j)).succ ∧ V i (e (i,j)).castSucc < (j.val : ℝ) + 1 :=
    slotEndpoints _ _ _ (sub_pos.mp (he (i,j)))
  refine ⟨w, ?_, ?_⟩
  · intro i
    have hc := countFromSlots e i (fun _ => True)
    have hr : ((univ.filter (fun b : Fin (12*m) => w b = i)).card : ℝ) = M := by
      simpa [w] using hc
    exact_mod_cast hr
  · intro i k
    let x := V i k
    let lo := max 0 (x - 1)
    let hi := min (M : ℝ) (x + 1)
    have hx0 : 0 ≤ x := hbottom i k
    have hxM : x ≤ M := htop i k
    have hlo0 : 0 ≤ lo := le_max_left _ _
    have hhiM : hi ≤ M := min_le_left _ _
    have hloM : lo ≤ M := max_le (by positivity) (by linarith)
    have hhi0 : 0 ≤ hi := le_min (by positivity) (by linarith)
    rw [countFromSlots e i (fun j => j.val < k.val)]
    apply abs_le.mpr
    have hLo (j : Fin M) :
        slotClamp lo j.val ≤ (if (e (i,j)).val < k.val then (1 : ℝ) else 0) := by
      split_ifs with ht
      · exact slotClamp_le_one _ _
      · have hk : k ≤ (e (i,j)).castSucc := by exact le_of_not_gt ht
        have hj : x < (j.val : ℝ) + 1 := (hmono i hk).trans_lt (hend i j).2
        have hj0 : (0 : ℝ) ≤ j.val := by positivity
        have hLj : lo ≤ j.val := max_le hj0 (by linarith)
        simp [slotClamp, max_eq_left (sub_nonpos.mpr hLj)]
    have hHi (j : Fin M) :
        (if (e (i,j)).val < k.val then (1 : ℝ) else 0) ≤ slotClamp hi j.val := by
      split_ifs with ht
      · have hk : (e (i,j)).succ ≤ k := by exact Nat.succ_le_of_lt ht
        have hj : (j.val : ℝ) < x := (hend i j).1.trans_le (hmono i hk)
        have hjM : (j.val : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
        have hh : (j.val : ℝ) + 1 ≤ hi := le_min hjM (by linarith)
        exact le_min (by norm_num) ((by linarith : (1 : ℝ) ≤ hi - j.val).trans (le_max_right 0 _))
      · exact slotClamp_nonneg _ _
    have hl := Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin M))) => hLo j)
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin M))) => hHi j)
    rw [sum_slotClamp_fin _ _ hlo0 hloM] at hl
    rw [sum_slotClamp_fin _ _ hhi0 hhiM] at hh
    exact ⟨by linarith [le_max_right 0 (x - 1)], by linarith [min_le_right (M : ℝ) (x + 1)]⟩
