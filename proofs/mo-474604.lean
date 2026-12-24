import OMAStatements.S_mo_474604
import Mathlib

-- Problem: A question regarding weak Whitney embedding theorem
-- Upstream: formal-conjectures statements/mo-474604.lean:0 (declaration OMA.S_mo_474604.main)
-- Credit: @magician-blue

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-163171.lean
-- The sphere zero theorem below is from the accepted proof of mo-163171 by sunidhiashtekar.
-- It adapts https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/BorsukUlam/CubicalOddZero.lean (Apache-2.0).

namespace CubicalBorsukUlam

private def kuhnVertex {k : ℕ} (b : Fin k → ℤ) (π : Equiv.Perm (Fin k)) (i : Fin (k + 1)) :
    Fin k → ℤ :=
  fun c ↦ b c + if (π c).1 < i.1 then 1 else 0

private noncomputable def cubeGrid (k : ℕ) (N : ℤ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ : Fin k ↦ Finset.Ico (-N) N

private def labelAltZMod2 {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool) : ZMod 2 :=
  if Function.Injective (fun i ↦ (τ i).1) ∧
      ∀ i : Fin m, (τ (Tuple.sort (fun j ↦ (τ j).1) i)).2 = if i.1 % 2 = 0 then b else !b
  then 1 else 0

private noncomputable def kuhnParitySum {n k : ℕ} (L : (Fin k → ℤ) → Fin n × Bool) (N : ℕ) : ZMod 2 :=
  ∑ b ∈ cubeGrid k N, ∑ π : Equiv.Perm (Fin k),
    (labelAltZMod2 true (L ∘ kuhnVertex b π) + labelAltZMod2 false (L ∘ kuhnVertex b π))

private lemma kuhnVertex_apply {k : ℕ} (b : Fin k → ℤ) (π : Equiv.Perm (Fin k))
    (i : Fin (k + 1)) (c : Fin k) :
    kuhnVertex b π i c = b c + if (π c).1 < i.1 then 1 else 0 := rfl

private lemma mem_cubeGrid {k : ℕ} {N : ℤ} {b : Fin k → ℤ} :
    b ∈ cubeGrid k N ↔ ∀ c : Fin k, -N ≤ b c ∧ b c < N := by
  simp [cubeGrid]

private def isBoolAlt : {m : ℕ} → Bool → (Fin m → Bool) → Bool
  | 0, _, _ => true
  | _ + 1, b, s => (s 0 == b) && isBoolAlt (!b) (s ∘ Fin.succ)

private def boolAltZMod2 {m : ℕ} (b : Bool) (s : Fin m → Bool) : ZMod 2 :=
  if isBoolAlt b s then 1 else 0

private lemma isBoolAlt_eq_forall : ∀ {m : ℕ} (b : Bool) (s : Fin m → Bool),
    isBoolAlt b s = true ↔ ∀ i : Fin m, s i = if i.1 % 2 = 0 then b else !b
  | 0, _, _ => by simp [isBoolAlt]
  | m + 1, b, s => by
    rw [isBoolAlt, Bool.and_eq_true, beq_iff_eq, isBoolAlt_eq_forall (!b) (s ∘ Fin.succ)]
    have hpar : ∀ j : Fin m, (if (j.1 + 1) % 2 = 0 then b else !b) =
        if j.1 % 2 = 0 then !b else b := fun j ↦ by
      by_cases hmod : j.1 % 2 = 0 <;> simp [hmod, show (j.1 + 1) % 2 = 0 ↔ j.1 % 2 ≠ 0 by omega]
    exact ⟨fun ⟨h0, htail⟩ i ↦ Fin.cases (by simpa using h0) (fun j ↦ by
        simpa [hpar j, Bool.not_not] using htail j) i,
      fun h ↦ ⟨by simpa using h 0, fun j ↦ by simpa [hpar j, Bool.not_not] using h j.succ⟩⟩

private lemma labelAltZMod2_eq_boolAltZMod2 {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool) :
    labelAltZMod2 b τ = if Function.Injective (fun i ↦ (τ i).1) then
      boolAltZMod2 b (fun i ↦ (τ (Tuple.sort (fun j ↦ (τ j).1) i)).2) else 0 := by
  unfold labelAltZMod2 boolAltZMod2
  by_cases hinj : Function.Injective (fun i ↦ (τ i).1)
  · simp only [hinj, true_and, ↓reduceIte, (isBoolAlt_eq_forall b _).symm]
  · simp [hinj]

private lemma isBoolAlt_not : ∀ {m : ℕ} (b : Bool) (s : Fin m → Bool),
    isBoolAlt b (fun i ↦ !(s i)) = isBoolAlt (!b) s
  | 0, _, _ => rfl
  | _ + 1, b, s => by
    have h0 : ((!s 0) == b) = (s 0 == !b) := by cases s 0 <;> cases b <;> rfl
    simp only [isBoolAlt, h0, show (fun i ↦ !(s i)) ∘ Fin.succ = fun i ↦ !((s ∘ Fin.succ) i)
      from rfl, isBoolAlt_not (!b) (s ∘ Fin.succ), Bool.not_not]

private lemma boolAltZMod2_succ {m : ℕ} (b : Bool) (s : Fin (m + 1) → Bool) :
    boolAltZMod2 b s = if s 0 == b then boolAltZMod2 (!b) (s ∘ Fin.succ) else 0 := by
  unfold boolAltZMod2; rw [isBoolAlt]; cases s 0 == b <;> rfl

private lemma boolAltZMod2_add_not : ∀ {m : ℕ} (b : Bool) (s : Fin (m + 1) → Bool),
    boolAltZMod2 b s + boolAltZMod2 (!b) s =
      ∑ j : Fin (m + 1), boolAltZMod2 b (s ∘ j.succAbove)
  | 0, b, s => by
    rw [Fin.sum_univ_one]; rcases Bool.eq_false_or_eq_true (s 0) with h0 | h0 <;> cases b <;>
      simp [boolAltZMod2, isBoolAlt, h0]
  | m + 1, b, s => by
    rw [Fin.sum_univ_succ, Fin.succAbove_zero]
    have hsucc : ∀ j : Fin (m + 1), boolAltZMod2 b (s ∘ j.succ.succAbove) =
        if s 0 == b then boolAltZMod2 (!b) ((s ∘ Fin.succ) ∘ j.succAbove) else 0 := fun j ↦ by
      rw [boolAltZMod2_succ]; exact congrArg (if s 0 == b then boolAltZMod2 (!b) · else 0)
        (funext fun i ↦ by simp [Function.comp])
    simp_rw [hsucc]
    by_cases hb : s 0 == b
    · have hb' : (s 0 == !b) = false := by revert hb; cases s 0 <;> cases b <;> decide
      simp only [hb, ↓reduceIte, show boolAltZMod2 b s = boolAltZMod2 (!b) (s ∘ Fin.succ) by
        simp [boolAltZMod2_succ, hb], show boolAltZMod2 (!b) s = 0 by
        simp [boolAltZMod2_succ, hb'], add_zero]
      have ih := boolAltZMod2_add_not (!b) (s ∘ Fin.succ)
      rw [Bool.not_not] at ih; rw [← ih, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    · have hb_false : (s 0 == b) = false := Bool.eq_false_iff.mpr hb
      have hb' : (s 0 == !b) = true := by revert hb_false; cases s 0 <;> cases b <;> decide
      simp [hb, boolAltZMod2_succ, hb']

/-- Flipping every boolean sign in `τ` flips the starting bit `b` of `labelAltZMod2`. -/
private lemma labelAltZMod2_not {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool) :
    labelAltZMod2 b (fun i ↦ ((τ i).1, !(τ i).2)) = labelAltZMod2 (!b) τ := by
  rw [labelAltZMod2_eq_boolAltZMod2, labelAltZMod2_eq_boolAltZMod2]
  split_ifs with hinj <;> simp [boolAltZMod2, isBoolAlt_not]

private lemma labelAltZMod2_eq_zero_of_apply_eq {m n : ℕ} (b : Bool) {τ : Fin m → Fin n × Bool}
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (heq : (τ i₁).1 = (τ i₂).1) : labelAltZMod2 b τ = 0 := by
  rw [labelAltZMod2_eq_boolAltZMod2,
    ite_eq_right_iff.mpr fun hinj ↦ False.elim (hne (hinj heq))]

private lemma labelAltZMod2_succ_eq_zero {n : ℕ} (b : Bool) (τ : Fin (n + 1) → Fin n × Bool) :
    labelAltZMod2 b τ = 0 := by
  obtain ⟨i₁, i₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ (τ i).1) (by simp)
  exact labelAltZMod2_eq_zero_of_apply_eq b hne heq

private lemma labelAltZMod2_comp_perm {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool)
    (π : Equiv.Perm (Fin m)) : labelAltZMod2 b (τ ∘ π) = labelAltZMod2 b τ := by
  rw [labelAltZMod2_eq_boolAltZMod2, labelAltZMod2_eq_boolAltZMod2]
  by_cases hc : Function.Injective (fun i ↦ (τ i).1)
  · have hcπ : Function.Injective (fun i ↦ ((τ ∘ π) i).1) := hc.comp π.injective
    simp only [hcπ, hc, ↓reduceIte]
    let c : Fin m → Fin n := fun i ↦ (τ i).1; have hc' : Function.Injective c := hc
    have hsort : (c ∘ π) ∘ Tuple.sort (c ∘ π) = c ∘ Tuple.sort c :=
      Tuple.comp_perm_comp_sort_eq_comp_sort
    have hperm : π ∘ Tuple.sort (c ∘ π) = Tuple.sort c := hc'.comp_left hsort
    exact congrArg (boolAltZMod2 b) (funext fun i ↦ congrArg (fun j ↦ (τ j).2) (congrFun hperm i))
  · simp only [show ¬ Function.Injective (fun i ↦ ((τ ∘ π) i).1) from
      fun h ↦ hc fun i j hij ↦ π.symm.injective (h (by simpa using hij)), hc, ↓reduceIte]

private lemma labelAltZMod2_of_monotone {m n : ℕ} (b : Bool) {τ : Fin m → Fin n × Bool}
    (hmono : Monotone (fun i ↦ (τ i).1)) :
    labelAltZMod2 b τ =
      if Function.Injective (fun i ↦ (τ i).1) then boolAltZMod2 b (fun i ↦ (τ i).2) else 0 := by
  rw [labelAltZMod2_eq_boolAltZMod2, Tuple.sort_eq_refl_iff_monotone.mpr hmono]; rfl

private lemma sum_zmod2_eq_zero_of_pair {α : Type*} (s : Finset α) (f : α → ZMod 2)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hfab : f a = f b)
    (hother : ∀ x ∈ s, x ≠ a → x ≠ b → f x = 0) : ∑ x ∈ s, f x = 0 := by
  classical
  have hsub : {a, b} ⊆ s := fun _ hx ↦
    (Finset.mem_insert.mp hx).elim (· ▸ ha) (Finset.mem_singleton.mp · ▸ hb)
  rw [← Finset.sum_subset hsub fun x hx hnot ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hother x hx hnot.1 hnot.2, Finset.sum_pair hab, hfab, CharTwo.add_self_eq_zero]

private lemma exists_perm_succAbove_comp {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    ∃ e : Equiv.Perm (Fin m), (σ j).succAbove = (σ ∘ j.succAbove) ∘ e := by
  let ρ : Equiv.Perm (Fin (m + 1)) := (σ j).cycleRange.symm.trans (σ.symm.trans j.cycleRange)
  let e : Equiv.Perm (Fin m) := (Equiv.Perm.decomposeFin ρ).2
  have hp : (Equiv.Perm.decomposeFin ρ).1 = 0 := by
    have h1 := Equiv.Perm.decomposeFin_symm_apply_zero
      (Equiv.Perm.decomposeFin ρ).1 (Equiv.Perm.decomposeFin ρ).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply, show ρ 0 = 0 by simp [ρ]] at h1; exact h1.symm
  have hdecomp : Equiv.Perm.decomposeFin.symm (0, e) = ρ := by
    rw [(Prod.ext hp.symm rfl : (0, e) = Equiv.Perm.decomposeFin ρ), Equiv.symm_apply_apply]
  refine ⟨e, funext fun i ↦ ?_⟩; have hi : ρ i.succ = (e i).succ := by
    rw [← hdecomp, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  simpa [ρ] using congrArg (fun x ↦ σ (j.cycleRange.symm x)) hi

private lemma labelAltZMod2_add_not_of_monotone {m n : ℕ} (b : Bool)
    {τ : Fin (m + 1) → Fin n × Bool} (hmono : Monotone (fun i ↦ (τ i).1))
    (hcomp : ∀ i₁ i₂ : Fin (m + 1), (τ i₁).1 = (τ i₂).1 → (τ i₁).2 = (τ i₂).2) :
    labelAltZMod2 b τ + labelAltZMod2 (!b) τ =
      ∑ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove) := by
  by_cases hinj : Function.Injective (fun i ↦ (τ i).1)
  · rw [labelAltZMod2_of_monotone b hmono, labelAltZMod2_of_monotone (!b) hmono]
    simp only [hinj, ↓reduceIte]
    have hfacet : ∀ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove) =
        boolAltZMod2 b ((fun i ↦ (τ i).2) ∘ j.succAbove) := fun j ↦ by
      have hm_j : Monotone (fun i ↦ ((τ ∘ j.succAbove) i).1) :=
        hmono.comp (Fin.strictMono_succAbove j).monotone
      have hi_j : Function.Injective (fun i ↦ ((τ ∘ j.succAbove) i).1) :=
        hinj.comp Fin.succAbove_right_injective
      rw [labelAltZMod2_of_monotone b hm_j]; simp only [hi_j, ↓reduceIte]; rfl
    simp_rw [hfacet]; exact boolAltZMod2_add_not b (fun i ↦ (τ i).2)
  · have hnot_sm : ¬ StrictMono (fun i ↦ (τ i).1) := fun hsm ↦ hinj hsm.injective
    rw [Fin.strictMono_iff_lt_succ, not_forall] at hnot_sm; obtain ⟨r, hr⟩ := hnot_sm
    have heq1 : (τ r.castSucc).1 = (τ r.succ).1 :=
      le_antisymm (hmono (Fin.castSucc_le_succ r)) (not_lt.mp hr)
    have heq : τ r.castSucc = τ r.succ := Prod.ext heq1 (hcomp _ _ heq1)
    rw [labelAltZMod2_eq_boolAltZMod2 b, labelAltZMod2_eq_boolAltZMod2 (!b),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hinj h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hinj h), add_zero]; symm
    refine sum_zmod2_eq_zero_of_pair Finset.univ (fun j ↦ labelAltZMod2 b (τ ∘ j.succAbove))
      (Finset.mem_univ r.castSucc) (Finset.mem_univ r.succ) r.castSucc_lt_succ.ne ?_ ?_
    · congr 1; ext i : 1; rcases lt_trichotomy i r with hlt | rfl | hgt
      · have h1 := Fin.castSucc_lt_castSucc_iff.mpr hlt
        simp [Fin.succAbove_of_castSucc_lt _ _ h1,
          Fin.succAbove_of_castSucc_lt _ _ (h1.trans r.castSucc_lt_succ)]
      · simp [heq]
      · have h1 := Fin.succ_le_castSucc_iff.mpr hgt; simp [Fin.succAbove_of_le_castSucc _ _ h1,
          Fin.succAbove_of_le_castSucc _ _ (r.castSucc_lt_succ.le.trans h1)]
    · intro j _ hj1 hj2; obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hj1.symm
      obtain ⟨i₂, hi₂⟩ := Fin.exists_succAbove_eq hj2.symm
      exact labelAltZMod2_eq_zero_of_apply_eq b
        (fun h ↦ r.castSucc_lt_succ.ne (hi₁ ▸ hi₂ ▸ congrArg j.succAbove h))
        (by simp [Function.comp, hi₁, hi₂, heq1])

private lemma labelAltZMod2_add_not {m n : ℕ} (b : Bool) {τ : Fin (m + 1) → Fin n × Bool}
    (hcomp : ∀ i₁ i₂ : Fin (m + 1), (τ i₁).1 = (τ i₂).1 → (τ i₁).2 = (τ i₂).2) :
    labelAltZMod2 b τ + labelAltZMod2 (!b) τ =
      ∑ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove) := by
  let σ := Tuple.sort (fun i ↦ (τ i).1)
  have hsum : (∑ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove)) =
      ∑ j : Fin (m + 1), labelAltZMod2 b ((τ ∘ σ) ∘ j.succAbove) := by
    rw [← Equiv.sum_comp σ]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨e, he⟩ := exists_perm_succAbove_comp σ j
    rw [show τ ∘ (σ j).succAbove = ((τ ∘ σ) ∘ j.succAbove) ∘ e by rw [he]; rfl,
      labelAltZMod2_comp_perm]
  rw [← labelAltZMod2_comp_perm b τ σ, ← labelAltZMod2_comp_perm (!b) τ σ, hsum]
  exact labelAltZMod2_add_not_of_monotone b (Tuple.monotone_sort (fun i ↦ (τ i).1))
    (fun _ _ h ↦ hcomp _ _ h)

private lemma sum_perm_zmod2_eq_zero_of_swap {m : ℕ} (r : Fin m)
    (f : Equiv.Perm (Fin (m + 1)) → ZMod 2)
    (hf : ∀ π, f (π.trans (Equiv.swap r.castSucc r.succ)) = f π) :
    ∑ π : Equiv.Perm (Fin (m + 1)), f π = 0 := by
  classical
  let P : Equiv.Perm (Fin (m + 1)) → Prop := fun π ↦ π.symm r.castSucc < π.symm r.succ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have heq : (∑ π ∈ Finset.univ.filter P, f π) =
      ∑ π ∈ Finset.univ.filter (fun π ↦ ¬ P π), f π := by
    refine Finset.sum_bij (fun π _ ↦ π.trans (Equiv.swap r.castSucc r.succ))
      (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun π hπ ↦ ?_) (fun π _ ↦ (hf π).symm)
    · rw [Finset.mem_filter] at hπ ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [P] at hπ ⊢; rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact asymm hπ.2
    · simpa [Equiv.trans_assoc] using congrArg (·.trans (Equiv.swap r.castSucc r.succ)) h
    · rw [Finset.mem_filter] at hπ
      refine ⟨π.trans (Equiv.swap r.castSucc r.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simp [Equiv.trans_assoc]⟩
      dsimp [P] at hπ ⊢; rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact lt_of_le_of_ne (not_lt.mp hπ.2) (π.symm.injective.ne r.castSucc_lt_succ.ne).symm
  rw [heq, CharTwo.add_self_eq_zero]

private def permCastSucc {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun i ↦ (π i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i ↦ (π.symm i).castSucc)
  left_inv := Fin.lastCases (by simp) fun _ ↦ by simp
  right_inv := Fin.lastCases (by simp) fun _ ↦ by simp

private lemma sum_perm_zmod2_eq_sum_permCastSucc {m : ℕ} (f : Equiv.Perm (Fin (m + 1)) → ZMod 2)
    (hf : ∀ π : Equiv.Perm (Fin (m + 1)), π.symm (Fin.last m) ≠ Fin.last m → f π = 0) :
    ∑ π : Equiv.Perm (Fin (m + 1)), f π = ∑ π' : Equiv.Perm (Fin m), f (permCastSucc π') := by
  classical
  have hinj : Function.Injective (permCastSucc (m := m)) := fun _ _ h ↦ by
    ext i : 1; simpa [permCastSucc] using congrFun (congrArg DFunLike.coe h) i.castSucc
  have hlt : ∀ (π : Equiv.Perm (Fin (m + 1))), π (Fin.last m) = Fin.last m →
      ∀ i : Fin m, (π i.castSucc).1 < m := fun π h i ↦ Nat.lt_of_le_of_ne
    (Nat.le_of_lt_succ (π i.castSucc).isLt)
    (Fin.val_ne_of_ne fun heq ↦ (Fin.castSucc_lt_last i).ne (π.injective (heq.trans h.symm)))
  rw [← Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun π _ hnot ↦ hf π fun h ↦ hnot ?_).symm
  have h' : π (Fin.last m) = Fin.last m := (π.symm_apply_eq.mp h).symm
  refine Finset.mem_image.mpr ⟨{
    toFun := fun i ↦ ⟨(π i.castSucc).1, hlt π h' i⟩
    invFun := fun i ↦ ⟨(π.symm i.castSucc).1, hlt π.symm h i⟩
    left_inv := fun i ↦ by ext; simp, right_inv := fun i ↦ by ext; simp }, Finset.mem_univ _, ?_⟩
  ext x; refine Fin.lastCases (by simp [permCastSucc, h']) (fun _ ↦ by simp [permCastSucc]) x

private lemma kuhnVertex_snoc_permCastSucc {m : ℕ} (b' : Fin m → ℤ) (s : ℤ)
    (π' : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    kuhnVertex (Fin.snoc b' s) (permCastSucc π') i.castSucc = Fin.snoc (kuhnVertex b' π' i) s := by
  ext c; refine Fin.lastCases (by simp [kuhnVertex, permCastSucc,
    not_lt.mpr (Nat.le_of_lt_succ i.isLt)]) (fun _ ↦ by simp [kuhnVertex, permCastSucc]) c

private lemma sum_cubeGrid_insertNth {m : ℕ} (N : ℤ) (c₀ : Fin (m + 1))
    (F : (Fin (m + 1) → ℤ) → ZMod 2) :
    ∑ b ∈ cubeGrid (m + 1) N, F b =
      ∑ b' ∈ cubeGrid m N, ∑ t ∈ Finset.Ico (-N) N, F (c₀.insertNth t b') := by
  rw [← Finset.sum_product_right']; symm
  refine Finset.sum_bij' (fun p _ ↦ c₀.insertNth p.1 p.2) (fun b _ ↦ (b c₀, c₀.removeNth b))
    (fun p hp ↦ ?_) (fun b hb ↦ ?_) (fun _ _ ↦ by ext <;> simp)
    (fun b _ ↦ Fin.insertNth_self_removeNth c₀ b) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_product, Finset.mem_Ico, mem_cubeGrid] at hp ⊢
    exact Fin.succAboveCases c₀ (by simpa using hp.1) (fun i ↦ by simpa using hp.2 i)
  · simp only [Finset.mem_product, Finset.mem_Ico, mem_cubeGrid] at hb ⊢
    exact ⟨hb c₀, fun i ↦ hb (c₀.succAbove i)⟩

private lemma sum_Ico_zmod2_add_succ (g : ℤ → ZMod 2) {a b : ℤ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (g t + g (t + 1)) = g a + g b := by
  have haux : ∀ k : ℕ, ∑ t ∈ Finset.Ico a (a + k), (g t + g (t + 1)) = g a + g (a + k) := by
    intro k; induction k with
    | zero => simp [CharTwo.add_self_eq_zero]
    | succ k ih =>
      have h1 : a + ↑(k + 1) = a + ↑k + 1 := by push_cast; ring
      have hIco : Finset.Ico a (a + ↑k + 1) = insert (a + ↑k) (Finset.Ico a (a + ↑k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h1, hIco, Finset.sum_insert (by simp), ih]
      generalize g a = x, g (a + ↑k) = y, g (a + ↑k + 1) = z; revert x y z; decide
  rw [show b = a + (b - a).toNat by omega, haux]

/-- In dimension `0`, `kuhnParitySum L N` equals `1 : ZMod 2`. -/
private lemma kuhnParitySum_zero {n : ℕ} (L : (Fin 0 → ℤ) → Fin n × Bool) (N : ℕ) :
    kuhnParitySum L N = 1 := by
  have hgrid : cubeGrid 0 (N : ℤ) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun _ ↦ mem_cubeGrid.mpr fun c ↦ c.elim0
  have hL : ∀ (b : Fin 0 → ℤ) (π : Equiv.Perm (Fin 0)), L ∘ kuhnVertex b π = fun _ ↦ L default :=
    fun _ _ ↦ funext fun _ ↦ congrArg L (Subsingleton.elim _ _)
  rw [kuhnParitySum, hgrid, Fintype.sum_unique, Fintype.sum_unique, hL,
    labelAltZMod2_of_monotone true (fun _ _ _ ↦ le_rfl),
    labelAltZMod2_of_monotone false (fun _ _ _ ↦ le_rfl)]
  simp only [show Function.Injective (fun _ : Fin 1 ↦ (L default).1) from
    fun i j _ ↦ Subsingleton.elim i j, ↓reduceIte]; cases (L default).2 <;> rfl

private lemma sum_perm_kuhnFacet_eq {n m : ℕ} (L : (Fin (m + 1) → ℤ) → Fin n × Bool)
    (b : Fin (m + 1) → ℤ) :
    (∑ π : Equiv.Perm (Fin (m + 1)), ∑ j : Fin (m + 2),
        labelAltZMod2 true (L ∘ kuhnVertex b π ∘ j.succAbove)) =
      ∑ π : Equiv.Perm (Fin (m + 1)),
        (labelAltZMod2 true (L ∘ kuhnVertex b π ∘ Fin.castSucc) +
         labelAltZMod2 true (L ∘ kuhnVertex (b + Pi.single (π.symm (Fin.last m)) 1) π ∘
           Fin.castSucc)) := by
  have hswap : ∀ r : Fin m, ∀ π : Equiv.Perm (Fin (m + 1)),
      kuhnVertex b (π.trans (Equiv.swap r.castSucc r.succ)) ∘ r.castSucc.succ.succAbove =
        kuhnVertex b π ∘ r.castSucc.succ.succAbove := fun r π ↦ by
    ext i c; simp only [Function.comp_apply, kuhnVertex, Equiv.trans_apply, Equiv.swap_apply_def,
      Fin.succAbove]
    split_ifs <;> simp_all only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.lt_def] <;> omega
  have hrot : ∀ π : Equiv.Perm (Fin (m + 1)),
      kuhnVertex b (π.trans (finRotate (m + 1))) ∘ Fin.succ =
        kuhnVertex (b + Pi.single (π.symm (Fin.last m)) 1) π ∘ Fin.castSucc := fun π ↦ by
    ext i c; simp only [Function.comp_apply, kuhnVertex, Equiv.trans_apply, Pi.add_apply,
      Fin.val_succ, Fin.val_castSucc]
    by_cases hc : c = π.symm (Fin.last m)
    · subst hc; simp only [Equiv.apply_symm_apply, finRotate_last, Fin.val_zero, Pi.single_eq_same,
        Fin.val_last, Nat.succ_pos _, not_lt.mpr (Nat.le_of_lt_succ i.isLt), ↓reduceIte, add_zero]
    · have hne : π c ≠ Fin.last m := fun h ↦ hc (π.eq_symm_apply.mpr h)
      simp only [Pi.single_eq_of_ne hc, coe_finRotate_of_ne_last hne, add_zero]; split_ifs <;> omega
  have hsplit : ∀ π : Equiv.Perm (Fin (m + 1)),
      (∑ j : Fin (m + 2), labelAltZMod2 true (L ∘ kuhnVertex b π ∘ j.succAbove)) =
        labelAltZMod2 true (L ∘ kuhnVertex b π ∘ Fin.succ) +
        ((∑ r : Fin m, labelAltZMod2 true (L ∘ kuhnVertex b π ∘ r.castSucc.succ.succAbove)) +
         labelAltZMod2 true (L ∘ kuhnVertex b π ∘ Fin.castSucc)) := fun π ↦ by
    rw [Fin.sum_univ_succ, Fin.succAbove_zero, Fin.sum_univ_castSucc, Fin.succ_last,
      Fin.succAbove_last]
  simp_rw [hsplit, Finset.sum_add_distrib]; rw [Finset.sum_comm (s := Finset.univ)]
  have hint : (∑ x : Fin m, ∑ y : Equiv.Perm (Fin (m + 1)),
      labelAltZMod2 true (L ∘ kuhnVertex b y ∘ x.castSucc.succ.succAbove)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ sum_perm_zmod2_eq_zero_of_swap r _ fun π ↦ by rw [hswap r π]
  rw [hint, zero_add, add_comm]; congr 1
  let erot : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun π ↦ π.trans (finRotate (m + 1)),
      invFun := fun π ↦ π.trans (finRotate (m + 1)).symm
      left_inv := fun π ↦ by ext; simp, right_inv := fun π ↦ by ext; simp }
  rw [← Fintype.sum_equiv erot _ _ (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun π _ ↦ by dsimp [erot]; rw [hrot π]

private lemma kuhnParitySum_succ {n m N : ℕ} (L : (Fin (m + 1) → ℤ) → Fin n × Bool)
    (hanti_top : ∀ x : Fin m → ℤ, (∀ c, -(N : ℤ) ≤ x c ∧ x c ≤ N) →
      L (Fin.snoc x (-(N : ℤ))) =
        ((L (Fin.snoc (-x) (N : ℤ))).1, !(L (Fin.snoc (-x) (N : ℤ))).2))
    (hlat_top : ∀ x₁ x₂ : Fin (m + 1) → ℤ,
      (∀ c, -(N : ℤ) ≤ x₁ c ∧ x₁ c ≤ N) → (∀ c, -(N : ℤ) ≤ x₂ c ∧ x₂ c ≤ N) →
      Fin.init x₁ = Fin.init x₂ →
      (∃ c : Fin m, x₁ c.castSucc = -(N : ℤ) ∨ x₁ c.castSucc = N) → L x₁ = L x₂)
    (hcomp : ∀ b ∈ cubeGrid (m + 1) N, ∀ π : Equiv.Perm (Fin (m + 1)), ∀ i₁ i₂ : Fin (m + 2),
      (L (kuhnVertex b π i₁)).1 = (L (kuhnVertex b π i₂)).1 →
        (L (kuhnVertex b π i₁)).2 = (L (kuhnVertex b π i₂)).2) :
    kuhnParitySum L N = kuhnParitySum (fun x : Fin m → ℤ ↦ L (Fin.snoc x (N : ℤ))) N := by
  let S : (Fin (m + 1) → ℤ) → Equiv.Perm (Fin (m + 1)) → ZMod 2 :=
    fun b π ↦ labelAltZMod2 true (L ∘ kuhnVertex b π ∘ Fin.castSucc)
  have h1 : kuhnParitySum L N = ∑ π : Equiv.Perm (Fin (m + 1)), ∑ b ∈ cubeGrid (m + 1) N,
      (S b π + S (b + Pi.single (π.symm (Fin.last m)) 1) π) := by
    rw [kuhnParitySum]; refine (Finset.sum_congr rfl fun b hb ↦ ?_).trans Finset.sum_comm
    have hrow : ∀ π : Equiv.Perm (Fin (m + 1)),
        labelAltZMod2 true (L ∘ kuhnVertex b π) + labelAltZMod2 false (L ∘ kuhnVertex b π) =
          ∑ j : Fin (m + 2), labelAltZMod2 true (L ∘ kuhnVertex b π ∘ j.succAbove) :=
      fun π ↦ labelAltZMod2_add_not true (hcomp b hb π)
    simp_rw [hrow]; exact sum_perm_kuhnFacet_eq L b
  have h2 : ∀ π : Equiv.Perm (Fin (m + 1)),
      (∑ b ∈ cubeGrid (m + 1) N, (S b π + S (b + Pi.single (π.symm (Fin.last m)) 1) π)) =
        ∑ b' ∈ cubeGrid m N,
          (S ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) (-(N : ℤ)) b') π +
           S ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) (N : ℤ) b') π) := fun π ↦ by
    rw [sum_cubeGrid_insertNth (N : ℤ) (π.symm (Fin.last m))]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    simp_rw [show ∀ t : ℤ, (π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) t b' +
        Pi.single (π.symm (Fin.last m)) 1 =
        (π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) (t + 1) b' from fun t ↦ by
      ext c; exact Fin.succAboveCases (π.symm (Fin.last m)) (by simp)
        (fun i ↦ by simp [Fin.succAbove_ne]) c]
    exact sum_Ico_zmod2_add_succ
      (fun t ↦ S ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) t b') π) (by omega)
  have hlat_zero : ∀ π : Equiv.Perm (Fin (m + 1)), π.symm (Fin.last m) ≠ Fin.last m →
      ∀ b' ∈ cubeGrid m N, ∀ s : ℤ, s = -(N : ℤ) ∨ s = (N : ℤ) →
      S ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) s b') π = 0 := by
    intro π hπ b' hb' s hs
    set c₀ := π.symm (Fin.last m); set x₀ := c₀.insertNth (α := fun _ ↦ ℤ) s b'
    let r : Fin m := ⟨(π (Fin.last m)).1, Nat.lt_of_le_of_ne
      (Nat.le_of_lt_succ (π (Fin.last m)).isLt)
      (Fin.val_ne_of_ne fun h ↦ hπ (π.symm_apply_eq.mpr h.symm))⟩
    have hr : Fin.init (kuhnVertex x₀ π r.castSucc.castSucc) =
        Fin.init (kuhnVertex x₀ π r.succ.castSucc) := by
      ext j; simp only [Fin.init, kuhnVertex, Fin.val_castSucc, Fin.val_succ]
      have hj := Fin.val_ne_of_ne (π.injective.ne (Fin.castSucc_lt_last j).ne)
      change x₀ j.castSucc + (if (π j.castSucc).1 < (π (Fin.last m)).1 then 1 else 0) =
        x₀ j.castSucc + (if (π j.castSucc).1 < (π (Fin.last m)).1 + 1 then 1 else 0)
      split_ifs <;> omega
    have hmem : ∀ i : Fin (m + 1), ∀ c : Fin (m + 1),
        -(N : ℤ) ≤ kuhnVertex x₀ π i.castSucc c ∧ kuhnVertex x₀ π i.castSucc c ≤ N := fun i c ↦ by
      by_cases hc : c = c₀
      · subst hc; have hvc : kuhnVertex x₀ π i.castSucc c₀ = s := by
          simp [kuhnVertex, x₀, c₀, not_lt.mpr (Nat.le_of_lt_succ i.isLt)]
        rcases hs with rfl | rfl <;> omega
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hc; have hbj := mem_cubeGrid.mp hb' j
        simp only [kuhnVertex, show x₀ c = b' j by rw [← hj]; simp [x₀]]; split_ifs <;> omega
    let d : Fin m := ⟨c₀.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ c₀.isLt) (Fin.val_ne_of_ne hπ)⟩
    have hvc : kuhnVertex x₀ π r.castSucc.castSucc d.castSucc = s := by
      rw [show d.castSucc = c₀ from Fin.ext rfl]; simp [kuhnVertex, x₀, c₀]
    exact labelAltZMod2_eq_zero_of_apply_eq true r.castSucc_lt_succ.ne
      (congrArg Prod.fst (hlat_top _ _ (hmem r.castSucc) (hmem r.succ) hr
        ⟨d, by dsimp only [Function.comp_apply]; rw [hvc]; exact hs⟩))
  have hins_last : ∀ s : ℤ, ∀ b' : Fin m → ℤ,
      (Fin.last m).insertNth (α := fun _ ↦ ℤ) s b' = Fin.snoc b' s := fun _ _ ↦ by
    ext c; exact Fin.lastCases (by simp) (fun _ ↦ by simp) c
  rw [h1, Finset.sum_congr rfl fun π _ ↦ h2 π]
  rw [sum_perm_zmod2_eq_sum_permCastSucc _ fun π hπ ↦ Finset.sum_eq_zero fun b' hb' ↦ by
    rw [hlat_zero π hπ b' hb' (-(N : ℤ)) (Or.inl rfl),
      hlat_zero π hπ b' hb' (N : ℤ) (Or.inr rfl), add_zero]]; dsimp only [S]
  simp_rw [show ∀ π' : Equiv.Perm (Fin m), (permCastSucc π').symm (Fin.last m) = Fin.last m
    from fun π' ↦ by simp [permCastSucc], hins_last]; rw [Finset.sum_comm]
  have hneg_kv : ∀ b' : Fin m → ℤ, ∀ π' : Equiv.Perm (Fin m), ∀ i : Fin (m + 1),
      -kuhnVertex b' π' i = kuhnVertex (-b' - 1) (π'.trans Fin.revPerm) i.rev := fun b' π' i ↦ by
    ext c; simp only [Pi.neg_apply, kuhnVertex, Pi.sub_apply, Pi.one_apply, Equiv.trans_apply,
      Fin.revPerm_apply, Fin.val_rev]
    have h1 := (π' c).isLt; have h2 := i.isLt; split_ifs <;> omega
  have hbot : ∀ b' ∈ cubeGrid m N, ∀ π' : Equiv.Perm (Fin m), labelAltZMod2 true
      (L ∘ kuhnVertex (Fin.snoc b' (-(N : ℤ))) (permCastSucc π') ∘ Fin.castSucc) =
      labelAltZMod2 false ((fun x ↦ L (Fin.snoc x (N : ℤ))) ∘
        kuhnVertex (-b' - 1) (π'.trans Fin.revPerm)) := fun b' hb' π' ↦ by
    set τ := (fun x : Fin m → ℤ ↦ L (Fin.snoc x (N : ℤ))) ∘
      kuhnVertex (-b' - 1) (π'.trans Fin.revPerm)
    have hpt : (L ∘ kuhnVertex (Fin.snoc b' (-(N : ℤ))) (permCastSucc π') ∘ Fin.castSucc) =
        fun i ↦ (((τ ∘ Fin.revPerm) i).1, !((τ ∘ Fin.revPerm) i).2) := by
      ext i : 1
      have hmem : ∀ c : Fin m, -(N : ℤ) ≤ kuhnVertex b' π' i c ∧ kuhnVertex b' π' i c ≤ N :=
        fun c ↦ by have hc := mem_cubeGrid.mp hb' c; simp only [kuhnVertex]; split_ifs <;> omega
      simp only [Function.comp_apply, kuhnVertex_snoc_permCastSucc]
      rw [hanti_top (kuhnVertex b' π' i) hmem, hneg_kv b' π' i]; rfl
    rw [hpt, labelAltZMod2_not true (τ ∘ Fin.revPerm), Bool.not_true,
      labelAltZMod2_comp_perm false τ Fin.revPerm]
  simp_rw [Finset.sum_add_distrib]
  have hanti_sum : ∀ G : (Fin m → ℤ) → Equiv.Perm (Fin m) → ZMod 2,
      (∑ b' ∈ cubeGrid m N, ∑ π' : Equiv.Perm (Fin m), G (-b' - 1) (π'.trans Fin.revPerm)) =
        ∑ b' ∈ cubeGrid m N, ∑ π' : Equiv.Perm (Fin m), G b' π' := fun G ↦ by
    have hmem : ∀ b' ∈ cubeGrid m N, -b' - 1 ∈ cubeGrid m N := fun b' hb' ↦
      mem_cubeGrid.mpr fun c ↦ by
        have := mem_cubeGrid.mp hb' c; simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply]; omega
    have hinv : ∀ b' : Fin m → ℤ, -(-b' - 1) - 1 = b' := fun b' ↦ by
      ext c; simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply]; omega
    refine Finset.sum_bij' (fun b' _ ↦ -b' - 1) (fun b' _ ↦ -b' - 1) hmem hmem
      (fun b' _ ↦ hinv b') (fun b' _ ↦ hinv b') fun b' _ ↦ Fintype.sum_equiv
      { toFun := fun π' ↦ π'.trans Fin.revPerm, invFun := fun π' ↦ π'.trans Fin.revPerm
        left_inv := fun π' ↦ by ext; simp, right_inv := fun π' ↦ by ext; simp } _ _ (fun _ ↦ rfl)
  have hbot_sum : (∑ b' ∈ cubeGrid m N, ∑ π' : Equiv.Perm (Fin m), labelAltZMod2 true
      (L ∘ kuhnVertex (Fin.snoc b' (-(N : ℤ))) (permCastSucc π') ∘ Fin.castSucc)) =
      ∑ b' ∈ cubeGrid m N, ∑ π' : Equiv.Perm (Fin m), labelAltZMod2 false
        ((fun x : Fin m → ℤ ↦ L (Fin.snoc x (N : ℤ))) ∘ kuhnVertex b' π') := by
    rw [← hanti_sum (fun b' π' ↦ labelAltZMod2 false
      ((fun x : Fin m → ℤ ↦ L (Fin.snoc x (N : ℤ))) ∘ kuhnVertex b' π'))]
    exact Finset.sum_congr rfl fun b' hb' ↦ Finset.sum_congr rfl fun π' _ ↦ hbot b' hb' π'
  have htop_sum : (∑ b' ∈ cubeGrid m N, ∑ π' : Equiv.Perm (Fin m), labelAltZMod2 true
      (L ∘ kuhnVertex (Fin.snoc b' (N : ℤ)) (permCastSucc π') ∘ Fin.castSucc)) =
      ∑ b' ∈ cubeGrid m N, ∑ π' : Equiv.Perm (Fin m), labelAltZMod2 true
        ((fun x : Fin m → ℤ ↦ L (Fin.snoc x (N : ℤ))) ∘ kuhnVertex b' π') :=
    Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun π' _ ↦ by
      congr 1; ext i : 1; simp [Function.comp_apply, kuhnVertex_snoc_permCastSucc]
  rw [hbot_sum, htop_sum, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b' _ ↦ Finset.sum_add_distrib.symm

private lemma snoc_mem_cube_box {m N : ℕ} {x : Fin m → ℤ} {s : ℤ}
    (hs : -(N : ℤ) ≤ s ∧ s ≤ N) (hx : ∀ j, -(N : ℤ) ≤ x j ∧ x j ≤ N) :
    ∀ c : Fin (m + 1), -(N : ℤ) ≤ Fin.snoc (α := fun _ ↦ ℤ) x s c ∧
      Fin.snoc (α := fun _ ↦ ℤ) x s c ≤ N := fun c ↦
  Fin.lastCases (by simpa using hs) (fun i ↦ by simpa using hx i) c

/-- For any dimension `k : ℕ`, mesh `N : ℕ`, and grid labeling `L : (Fin k → ℤ) → Fin n × Bool`
satisfying cubical boundary antipodality (`hanti`), lateral boundary collapse (`hlat`), and no
complementary adjacent labels in `[-N, N]^k` (`hcomp`), the total parity sum `kuhnParitySum L N`
equals `1 : ZMod 2`. -/
private theorem kuhnParitySum_eq_one {n k N : ℕ} (L : (Fin k → ℤ) → Fin n × Bool)
    (hanti : ∀ (m : Fin k) (x : Fin k → ℤ),
      (∀ c, -(N : ℤ) ≤ x c ∧ x c ≤ N) → x m = -(N : ℤ) → (∀ c, m < c → x c = (N : ℤ)) →
      L x = ((L (fun c ↦ if c < m then -x c else (N : ℤ))).1,
             !(L (fun c ↦ if c < m then -x c else (N : ℤ))).2))
    (hlat : ∀ (m : Fin k) (x₁ x₂ : Fin k → ℤ),
      (∀ c, -(N : ℤ) ≤ x₁ c ∧ x₁ c ≤ N) → (∀ c, -(N : ℤ) ≤ x₂ c ∧ x₂ c ≤ N) →
      (∀ c : Fin k, c ≠ m → x₁ c = x₂ c) → (∀ c : Fin k, m < c → x₁ c = (N : ℤ)) →
      (∃ c : Fin k, c < m ∧ (x₁ c = -(N : ℤ) ∨ x₁ c = N)) → L x₁ = L x₂)
    (hcomp : ∀ x₁ x₂ : Fin k → ℤ,
      (∀ c, -(N : ℤ) ≤ x₁ c ∧ x₁ c ≤ N) → (∀ c, -(N : ℤ) ≤ x₂ c ∧ x₂ c ≤ N) →
      (∀ c, |x₁ c - x₂ c| ≤ 1) → (L x₁).1 = (L x₂).1 → (L x₁).2 = (L x₂).2) :
    kuhnParitySum L N = 1 := by
  induction k with
  | zero => exact kuhnParitySum_zero L N
  | succ m ih =>
    have hNmem : -(N : ℤ) ≤ (N : ℤ) ∧ (N : ℤ) ≤ N := ⟨by omega, le_rfl⟩
    refine (kuhnParitySum_succ L ?_ ?_ ?_).trans (ih (fun x ↦ L (Fin.snoc x (N : ℤ))) ?_ ?_ ?_)
    · intro x hx
      have hsnoc : (fun c : Fin (m + 1) ↦
          if c < Fin.last m then -(Fin.snoc (α := fun _ ↦ ℤ) x (-(N : ℤ)) c) else (N : ℤ)) =
          Fin.snoc (-x) (N : ℤ) := by
        ext c; refine Fin.lastCases (by simp) (fun i ↦ by simp [Fin.castSucc_lt_last i]) c
      simpa only [hsnoc] using hanti (Fin.last m) (Fin.snoc x (-(N : ℤ)))
        (snoc_mem_cube_box ⟨le_rfl, by omega⟩ hx) (by simp)
        (fun c hc ↦ False.elim ((Fin.lt_def.mp hc).not_ge (Fin.le_last c)))
    · intro x₁ x₂ hx₁ hx₂ hinit ⟨c, hc⟩
      refine hlat (Fin.last m) x₁ x₂ hx₁ hx₂ (fun j hj ↦ ?_)
        (fun j hj ↦ False.elim ((Fin.lt_def.mp hj).not_ge (Fin.le_last j)))
        ⟨c.castSucc, Fin.castSucc_lt_last c, hc⟩
      let j' : Fin m := ⟨j.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne hj)⟩
      have hj' : j'.castSucc = j := Fin.ext rfl
      simpa [Fin.init, hj'] using congrFun hinit j'
    · intro b hb π i₁ i₂
      have hmem : ∀ i : Fin (m + 2), ∀ c : Fin (m + 1),
          -(N : ℤ) ≤ kuhnVertex b π i c ∧ kuhnVertex b π i c ≤ N := fun i c ↦ by
        have hc := (mem_cubeGrid.mp hb) c; simp only [kuhnVertex]; split_ifs <;> omega
      exact hcomp _ _ (hmem i₁)
        (hmem i₂) fun c ↦ by rw [abs_le]; unfold kuhnVertex; split_ifs <;> omega
    · intro r x hx hxr hgt
      have hsnoc : (fun c : Fin (m + 1) ↦
          if c < r.castSucc then -(Fin.snoc (α := fun _ ↦ ℤ) x (N : ℤ) c) else (N : ℤ)) =
          Fin.snoc (fun c : Fin m ↦ if c < r then -x c else (N : ℤ)) (N : ℤ) := by
        ext c; refine Fin.lastCases (by simp [not_lt.mpr (Fin.le_last r.castSucc)])
          (fun i ↦ by simp [Fin.castSucc_lt_castSucc_iff]) c
      simpa only [hsnoc] using hanti r.castSucc (Fin.snoc x (N : ℤ))
        (snoc_mem_cube_box hNmem hx) (by simpa using hxr)
        (fun c ↦ Fin.lastCases (fun _ ↦ by simp) (fun i hi ↦ by
          simpa using hgt i (Fin.castSucc_lt_castSucc_iff.mp hi)) c)
    · intro r x₁ x₂ hx₁ hx₂ hne hgt ⟨c, hcr, hc⟩
      refine hlat r.castSucc (Fin.snoc x₁ (N : ℤ)) (Fin.snoc x₂ (N : ℤ))
        (snoc_mem_cube_box hNmem hx₁) (snoc_mem_cube_box hNmem hx₂)
        (Fin.lastCases (fun _ ↦ by simp) fun i hi ↦ by
          simpa using hne i (fun heq ↦ hi (congrArg Fin.castSucc heq)))
        (Fin.lastCases (fun _ ↦ by simp) fun i hi ↦ by
          simpa using hgt i (Fin.castSucc_lt_castSucc_iff.mp hi))
        ⟨c.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hcr, by simpa using hc⟩
    · intro x₁ x₂ hx₁ hx₂ hdiff; refine hcomp (Fin.snoc x₁ (N : ℤ)) (Fin.snoc x₂ (N : ℤ))
        (snoc_mem_cube_box hNmem hx₁) (snoc_mem_cube_box hNmem hx₂)
        (Fin.lastCases (by simp) fun i ↦ by simpa using hdiff i)

/-- Cubical Tucker / Ky Fan complementary-label theorem: for any `n N : ℕ` (`0 < n`, `1 ≤ N`)
and any grid labeling `L : (Fin n → ℤ) → Fin n × Bool` satisfying cubical boundary antipodality
(`hanti`) and lateral boundary collapse (`hlat`), there exist adjacent integer grid points
`x₁, x₂ ∈ [-N, N]^n` with `∀ c, |x₁ c - x₂ c| ≤ 1` receiving complementary labels. -/
private theorem exists_complementary_grid_of_antipodal {n N : ℕ} (_hn : 0 < n) (_hN : 1 ≤ N)
    (L : (Fin n → ℤ) → Fin n × Bool)
    (hanti : ∀ (m : Fin n) (x : Fin n → ℤ), (∀ c, -(N : ℤ) ≤ x c ∧ x c ≤ N) →
      x m = -(N : ℤ) → (∀ c, m < c → x c = (N : ℤ)) →
      L x = ((L (fun c ↦ if c < m then -x c else (N : ℤ))).1,
             !(L (fun c ↦ if c < m then -x c else (N : ℤ))).2))
    (hlat : ∀ (m : Fin n) (x₁ x₂ : Fin n → ℤ),
      (∀ c, -(N : ℤ) ≤ x₁ c ∧ x₁ c ≤ N) → (∀ c, -(N : ℤ) ≤ x₂ c ∧ x₂ c ≤ N) →
      (∀ c : Fin n, c ≠ m → x₁ c = x₂ c) → (∀ c : Fin n, m < c → x₁ c = (N : ℤ)) →
      (∃ c : Fin n, c < m ∧ (x₁ c = -(N : ℤ) ∨ x₁ c = N)) → L x₁ = L x₂) :
    ∃ x₁ x₂ : Fin n → ℤ, (∀ c, -(N : ℤ) ≤ x₁ c ∧ x₁ c ≤ N) ∧ (∀ c, -(N : ℤ) ≤ x₂ c ∧ x₂ c ≤ N) ∧
      (∀ c, |x₁ c - x₂ c| ≤ 1) ∧ (L x₁).1 = (L x₂).1 ∧ (L x₁).2 = !(L x₂).2 := by
  by_contra hnone; push Not at hnone
  have hcomp : ∀ x₁ x₂ : Fin n → ℤ,
      (∀ c, -(N : ℤ) ≤ x₁ c ∧ x₁ c ≤ N) → (∀ c, -(N : ℤ) ≤ x₂ c ∧ x₂ c ≤ N) →
      (∀ c, |x₁ c - x₂ c| ≤ 1) → (L x₁).1 = (L x₂).1 → (L x₁).2 = (L x₂).2 :=
    fun x₁ x₂ hx₁ hx₂ hdiff h1 ↦ by
      have hne := hnone x₁ x₂ hx₁ hx₂ hdiff h1
      cases hL₁ : (L x₁).2 <;> cases hL₂ : (L x₂).2 <;> simp_all
  exact one_ne_zero ((kuhnParitySum_eq_one L hanti hlat hcomp).symm.trans
    (by simp [kuhnParitySum, labelAltZMod2_succ_eq_zero]))

end CubicalBorsukUlam

section CubeToSphereAndBorsukUlam

open CubicalBorsukUlam

private def clampOne (t : ℝ) : ℝ := max (-1) (min 1 t)

private lemma clampOne_neg (t : ℝ) : clampOne (-t) = -clampOne t := by
  simp only [clampOne, max_def, min_def]; split_ifs <;> linarith

private lemma clampOne_one : clampOne 1 = 1 := by
  simp only [clampOne, min_eq_right le_rfl, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

private noncomputable def cubeBoundaryFactor (k : ℕ) (u : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, (1 - clampOne (u i) ^ 2)

private lemma cubeBoundaryFactor_succ (k : ℕ) (u : Fin (k + 1) → ℝ) :
    cubeBoundaryFactor (k + 1) u =
      cubeBoundaryFactor k (Fin.init u) * (1 - clampOne (u (Fin.last k)) ^ 2) :=
  Fin.prod_univ_castSucc fun i ↦ 1 - clampOne (u i) ^ 2

private noncomputable def euclideanCons {k : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (Fin.cons a v.ofLp)

private lemma norm_euclideanCons_zero {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ‖euclideanCons 0 v‖ = ‖v‖ := by
  have hsq : ‖euclideanCons 0 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp [euclideanCons]
  nlinarith [norm_nonneg (euclideanCons 0 v), norm_nonneg v]

private noncomputable def cubeToSphereVec :
    (k : ℕ) → (Fin k → ℝ) → EuclideanSpace ℝ (Fin (k + 1))
  | 0, _ => WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  | k + 1, u =>
    let u' := Fin.init u; let t := clampOne (u (Fin.last k))
    euclideanCons (cubeBoundaryFactor (k + 1) u)
      (((1 + t) / 2) • cubeToSphereVec k u' - ((1 - t) / 2) • cubeToSphereVec k (-u'))

private lemma continuous_cubeToSphereVec : ∀ k : ℕ, Continuous (cubeToSphereVec k)
  | 0 => continuous_const
  | k + 1 => by
    have hclamp : Continuous clampOne := continuous_const.max (continuous_const.min continuous_id)
    have hbf : Continuous (cubeBoundaryFactor (k + 1)) := continuous_finsetProd _ fun i _ ↦
      continuous_const.sub ((hclamp.comp (continuous_apply i)).pow 2)
    have hinit : Continuous (fun u : Fin (k + 1) → ℝ ↦ Fin.init u) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have ht : Continuous (fun u : Fin (k + 1) → ℝ ↦ clampOne (u (Fin.last k))) :=
      hclamp.comp (continuous_apply (Fin.last k))
    have hvec : Continuous fun u : Fin (k + 1) → ℝ ↦
        ((1 + clampOne (u (Fin.last k))) / 2) • cubeToSphereVec k (Fin.init u) -
          ((1 - clampOne (u (Fin.last k))) / 2) • cubeToSphereVec k (-Fin.init u) :=
      (((continuous_const.add ht).div_const 2).smul ((continuous_cubeToSphereVec k).comp hinit)).sub
        (((continuous_const.sub ht).div_const 2).smul
          ((continuous_cubeToSphereVec k).comp hinit.neg))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1 + 1) ↦ ℝ)).comp (continuous_pi <|
      Fin.cases hbf fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) j).comp hvec)

private lemma cubeToSphereVec_neg_of_cubeBoundaryFactor_eq_zero {k : ℕ} {u : Fin k → ℝ}
    (hu : cubeBoundaryFactor k u = 0) : cubeToSphereVec k (-u) = -cubeToSphereVec k u := by
  cases k with
  | zero => simp [cubeBoundaryFactor] at hu
  | succ k =>
    have hbf : cubeBoundaryFactor (k + 1) (-u) = cubeBoundaryFactor (k + 1) u := by
      simp [cubeBoundaryFactor, clampOne_neg]
    ext i; refine Fin.cases (by simp [cubeToSphereVec, euclideanCons, hbf, hu]) (fun j ↦ ?_) i
    simp only [cubeToSphereVec, euclideanCons, Fin.cons_succ, show Fin.init (-u) = -Fin.init u
      from rfl, Pi.neg_apply, clampOne_neg, neg_neg, PiLp.neg_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]; ring

private lemma cubeToSphereVec_of_init_cubeBoundaryFactor_eq_zero {k : ℕ} {u : Fin (k + 1) → ℝ}
    (hu' : cubeBoundaryFactor k (Fin.init u) = 0) :
    cubeToSphereVec (k + 1) u = euclideanCons 0 (cubeToSphereVec k (Fin.init u)) := by
  have hu : cubeBoundaryFactor (k + 1) u = 0 := by rw [cubeBoundaryFactor_succ, hu', zero_mul]
  have hneg := cubeToSphereVec_neg_of_cubeBoundaryFactor_eq_zero hu'
  ext i; refine Fin.cases (by simp [cubeToSphereVec, euclideanCons, hu]) (fun j ↦ ?_) i
  simp only [cubeToSphereVec, hneg, euclideanCons, Fin.cons_succ, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul]; ring

private lemma cubeToSphereVec_of_last_eq_one {k : ℕ} {u : Fin (k + 1) → ℝ}
    (h : u (Fin.last k) = 1) :
    cubeToSphereVec (k + 1) u = euclideanCons 0 (cubeToSphereVec k (Fin.init u)) := by
  have hbf : cubeBoundaryFactor (k + 1) u = 0 := by
    rw [cubeBoundaryFactor_succ, h, clampOne_one]; ring
  ext i; refine Fin.cases (by simp [cubeToSphereVec, euclideanCons, hbf])
    (fun j ↦ by simp [cubeToSphereVec, euclideanCons, h, clampOne_one]) i

private lemma cubeToSphereVec_ne_zero : ∀ (k : ℕ) (u : Fin k → ℝ), cubeToSphereVec k u ≠ 0
  | 0, u, h0 => by simpa [cubeToSphereVec] using congrFun (congrArg WithLp.ofLp h0) 0
  | k + 1, u, h0 => by
    have hhead : cubeBoundaryFactor (k + 1) u = 0 := by
      simpa [cubeToSphereVec, euclideanCons] using congrFun (congrArg WithLp.ofLp h0) 0
    have htail : ∀ j : Fin (k + 1), cubeToSphereVec (k + 1) u j.succ = 0 := fun _ ↦ by rw [h0]; rfl
    rw [cubeBoundaryFactor_succ, mul_eq_zero] at hhead; rcases hhead with hu' | ht
    · exact cubeToSphereVec_ne_zero k (Fin.init u) (by
        ext j; have h := htail j; rwa [cubeToSphereVec_of_init_cubeBoundaryFactor_eq_zero hu'] at h)
    · rcases sq_eq_one_iff.mp (by linarith : clampOne (u (Fin.last k)) ^ 2 = 1) with ht1 | ht1
      · exact cubeToSphereVec_ne_zero k (Fin.init u) (by
          ext j; have h := htail j; simpa [cubeToSphereVec, euclideanCons, ht1] using h)
      · exact cubeToSphereVec_ne_zero k (-Fin.init u) (by
          ext j; have h := htail j; simp only [cubeToSphereVec, euclideanCons, Fin.cons_succ, ht1,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h
          exact neg_eq_zero.mp (by simpa using h))

private noncomputable def cubeToSphere (k : ℕ) (u : Fin k → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  ⟨‖cubeToSphereVec k u‖⁻¹ • cubeToSphereVec k u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (cubeToSphereVec_ne_zero k u))]⟩

private noncomputable def sphereInl (k : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  ⟨euclideanCons 0 x.1, by
    rw [mem_sphere_zero_iff_norm, norm_euclideanCons_zero, ← mem_sphere_zero_iff_norm]; exact x.2⟩

private lemma sphereInl_neg {k : ℕ} (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    sphereInl k (-x) = -sphereInl k x := by
  ext i : 2; exact Fin.cases (by simp [sphereInl, euclideanCons])
    (fun _ ↦ by simp [sphereInl, euclideanCons]) i

private lemma cubeToSphere_eq_sphereInl_of_vec_eq {k : ℕ} {u : Fin (k + 1) → ℝ}
    {u' : Fin k → ℝ} (h : cubeToSphereVec (k + 1) u = euclideanCons 0 (cubeToSphereVec k u')) :
    cubeToSphere (k + 1) u = sphereInl (k + 1) (cubeToSphere k u') := by
  ext i : 2
  simp only [cubeToSphere, sphereInl, h, norm_euclideanCons_zero, PiLp.smul_apply, smul_eq_mul]
  exact Fin.cases (by simp [euclideanCons]) (fun _ ↦ by simp [euclideanCons]) i

private lemma cubeToSphere_of_last_eq_neg_one {k : ℕ} {u : Fin (k + 1) → ℝ}
    (h : u (Fin.last k) = -1) :
    cubeToSphere (k + 1) u = -sphereInl (k + 1) (cubeToSphere k (-Fin.init u)) := by
  have hc1 : clampOne (-1) = -1 := by rw [clampOne_neg, clampOne_one]
  have hvec : cubeToSphereVec (k + 1) u = -euclideanCons 0 (cubeToSphereVec k (-Fin.init u)) := by
    have hbf : cubeBoundaryFactor (k + 1) u = 0 := by rw [cubeBoundaryFactor_succ, h, hc1]; ring
    ext i; refine Fin.cases (by simp [cubeToSphereVec, euclideanCons, hbf])
      (fun j ↦ by simp [cubeToSphereVec, euclideanCons, h, hc1]) i
  ext i : 2; change (‖cubeToSphereVec (k + 1) u‖⁻¹ • cubeToSphereVec (k + 1) u).ofLp i =
    -((sphereInl (k + 1) (cubeToSphere k (-Fin.init u))).1.ofLp i)
  rw [hvec, norm_neg, norm_euclideanCons_zero]
  exact Fin.cases (by simp [sphereInl, euclideanCons])
    (fun _ ↦ by simp [sphereInl, euclideanCons, cubeToSphere]) i

private lemma cubeToSphere_lateral_eq : ∀ {k : ℕ} (m : Fin k) (u₁ u₂ : Fin k → ℝ),
    (∀ c : Fin k, c ≠ m → u₁ c = u₂ c) → (∀ c : Fin k, m < c → u₁ c = 1) →
    (∃ c : Fin k, c < m ∧ (u₁ c = -1 ∨ u₁ c = 1)) → cubeToSphere k u₁ = cubeToSphere k u₂
  | 0, m => fun _ _ _ _ ⟨_, _, _⟩ ↦ m.elim0
  | k + 1, m => by
    refine Fin.lastCases ?_ (fun m' ↦ ?_) m
    · intro u₁ u₂ hne _ ⟨c, hcm, hc⟩; have hinit : Fin.init u₁ = Fin.init u₂ :=
        funext fun j ↦ hne j.castSucc (Fin.castSucc_lt_last j).ne
      let c' : Fin k :=
        ⟨c.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ c.isLt) (Fin.val_ne_of_ne hcm.ne)⟩
      have hbf : cubeBoundaryFactor k (Fin.init u₁) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c') <| by
          change 1 - clampOne (u₁ c) ^ 2 = 0
          rcases hc with h | h <;> rw [h] <;> simp [show clampOne (-1) = -1 by
            rw [clampOne_neg, clampOne_one], clampOne_one]
      rw [cubeToSphere_eq_sphereInl_of_vec_eq
          (cubeToSphereVec_of_init_cubeBoundaryFactor_eq_zero hbf),
        cubeToSphere_eq_sphereInl_of_vec_eq
          (cubeToSphereVec_of_init_cubeBoundaryFactor_eq_zero (by rwa [← hinit])), hinit]
    · intro u₁ u₂ hne hgt ⟨c, hcm, hc⟩
      have hu₁ : u₁ (Fin.last k) = 1 := hgt (Fin.last k) (Fin.castSucc_lt_last m')
      have hu₂ : u₂ (Fin.last k) = 1 := by
        rw [← hne (Fin.last k) (Fin.castSucc_lt_last m').ne.symm, hu₁]
      rw [cubeToSphere_eq_sphereInl_of_vec_eq (cubeToSphereVec_of_last_eq_one hu₁),
        cubeToSphere_eq_sphereInl_of_vec_eq (cubeToSphereVec_of_last_eq_one hu₂),
        cubeToSphere_lateral_eq m' (Fin.init u₁) (Fin.init u₂)
          (fun j hj ↦ hne j.castSucc (fun h ↦ hj (Fin.castSucc_inj.mp h)))
          (fun j hj ↦ hgt j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj))
          ⟨⟨c.1, by have := Fin.lt_def.mp hcm; have := m'.isLt; omega⟩,
            Fin.castSucc_lt_castSucc_iff.mp hcm, hc⟩]

private lemma cubeToSphere_antipodal_eq : ∀ {k : ℕ} (m : Fin k) (u : Fin k → ℝ),
    u m = -1 → (∀ c : Fin k, m < c → u c = 1) →
    cubeToSphere k u = -cubeToSphere k (fun c ↦ if c < m then -u c else 1)
  | 0, m => fun _ _ _ ↦ m.elim0
  | k + 1, m => by
    refine Fin.lastCases ?_ (fun m' ↦ ?_) m
    · intro u hm_val _
      rw [cubeToSphere_of_last_eq_neg_one hm_val, cubeToSphere_eq_sphereInl_of_vec_eq
        (cubeToSphereVec_of_last_eq_one (by simp :
          (fun c : Fin (k + 1) ↦ if c < Fin.last k then -u c else 1) (Fin.last k) = 1)),
        show Fin.init (fun c : Fin (k + 1) ↦ if c < Fin.last k then -u c else 1) = -Fin.init u
          from funext fun i ↦ by simp [Fin.init, Fin.castSucc_lt_last i]]
    · intro u hm_val hgt
      have hu_last : u (Fin.last k) = 1 := hgt (Fin.last k) (Fin.castSucc_lt_last m')
      have hu'_last : (fun c : Fin (k + 1) ↦ if c < m'.castSucc then -u c else 1) (Fin.last k) =
          1 := by simp [not_lt.mpr (Fin.le_last m'.castSucc)]
      rw [cubeToSphere_eq_sphereInl_of_vec_eq (cubeToSphereVec_of_last_eq_one hu_last),
        cubeToSphere_eq_sphereInl_of_vec_eq (cubeToSphereVec_of_last_eq_one hu'_last),
        show Fin.init (fun c : Fin (k + 1) ↦ if c < m'.castSucc then -u c else 1) =
          fun i : Fin k ↦ if i < m' then -Fin.init u i else 1 from
          funext fun i ↦ by simp [Fin.init, Fin.castSucc_lt_castSucc_iff],
        cubeToSphere_antipodal_eq m' (Fin.init u) (by simpa [Fin.init] using hm_val)
          (fun c hc ↦ hgt c.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hc)), sphereInl_neg]

private noncomputable def unitizeFin {n : ℕ} (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y; ‖v‖⁻¹ • v

private lemma unitizeFin_neg {n : ℕ} (y : Fin n → ℝ) : unitizeFin (-y) = -unitizeFin y := by
  have hv : (WithLp.toLp 2 (-y) : EuclideanSpace ℝ (Fin n)) = -(WithLp.toLp 2 y) := by ext i; rfl
  simp [unitizeFin, hv, smul_neg]

private lemma nonempty_filter_one_le_mul_sq {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0) :
    (Finset.univ.filter (fun c : Fin n ↦ 1 ≤ (n : ℝ) * (unitizeFin y c) ^ 2)).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
  have hv : (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    fun h ↦ hy (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h)
  have hnorm : ‖unitizeFin y‖ = 1 := by
    rw [unitizeFin, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    fun c _ ↦ not_le.mp (hemp (Finset.mem_univ c))
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq (unitizeFin y), hnorm, one_pow, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  exact lt_irrefl _ hsum

private noncomputable def vecLabelCoord {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0) : Fin n :=
  (Finset.univ.filter (fun c : Fin n ↦ 1 ≤ (n : ℝ) * (unitizeFin y c) ^ 2)).min'
    (nonempty_filter_one_le_mul_sq hn hy)

private lemma one_le_mul_sq_vecLabelCoord {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0) :
    1 ≤ (n : ℝ) * (unitizeFin y (vecLabelCoord hn hy)) ^ 2 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (nonempty_filter_one_le_mul_sq hn hy))).2

private noncomputable def vecLabel {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0) :
    Fin n × Bool := (vecLabelCoord hn hy, decide (0 ≤ unitizeFin y (vecLabelCoord hn hy)))

private lemma vecLabel_neg {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0)
    (hny : -y ≠ 0) : vecLabel hn hny = ((vecLabel hn hy).1, !(vecLabel hn hy).2) := by
  have hc : vecLabelCoord hn hny = vecLabelCoord hn hy := by
    unfold vecLabelCoord; congr 1; ext c; simp [unitizeFin_neg]
  have hne : unitizeFin y (vecLabelCoord hn hy) ≠ 0 := fun h0 ↦ by
    have h1 := one_le_mul_sq_vecLabelCoord hn hy; rw [h0] at h1; norm_num at h1
  refine Prod.ext hc ?_; simp only [vecLabel, hc, unitizeFin_neg, PiLp.neg_apply]
  by_cases hz : 0 ≤ unitizeFin y (vecLabelCoord hn hy)
  · simp [hz, (lt_of_le_of_ne hz hne.symm).not_ge]
  · simp [hz, (by linarith : 0 ≤ -unitizeFin y (vecLabelCoord hn hy))]

private lemma vecLabel_sign_eq_of_norm_sub_lt {n : ℕ} (hn : 0 < n) {y₁ y₂ : Fin n → ℝ}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hdist : ‖unitizeFin y₁ - unitizeFin y₂‖ < 1 / (n : ℝ))
    (hcoord : (vecLabel hn hy₁).1 = (vecLabel hn hy₂).1) :
    (vecLabel hn hy₁).2 = (vecLabel hn hy₂).2 := by
  let c := vecLabelCoord hn hy₁; have h1 := one_le_mul_sq_vecLabelCoord hn hy₁
  have h2 : 1 ≤ (n : ℝ) * (unitizeFin y₂ c) ^ 2 := by
    dsimp [c]; rw [show vecLabelCoord hn hy₁ = vecLabelCoord hn hy₂ from hcoord]
    exact one_le_mul_sq_vecLabelCoord hn hy₂
  have hdiff : (unitizeFin y₁ c - unitizeFin y₂ c) ^ 2 ≤ ‖unitizeFin y₁ - unitizeFin y₂‖ ^ 2 :=
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (unitizeFin y₁ i - unitizeFin y₂ i))
      (Finset.mem_univ c)).trans_eq
      (EuclideanSpace.real_norm_sq_eq (unitizeFin y₁ - unitizeFin y₂)).symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hndist : (n : ℝ) * ‖unitizeFin y₁ - unitizeFin y₂‖ < 1 := (lt_div_iff₀' hn_pos).mp hdist
  have h1d : ‖unitizeFin y₁ - unitizeFin y₂‖ < 1 := by
    nlinarith [norm_nonneg (unitizeFin y₁ - unitizeFin y₂)]
  have hsq : (n : ℝ) * (unitizeFin y₁ c - unitizeFin y₂ c) ^ 2 < 1 := by
    nlinarith [norm_nonneg (unitizeFin y₁ - unitizeFin y₂)]
  simp only [vecLabel, show vecLabelCoord hn hy₁ = c from rfl,
    show vecLabelCoord hn hy₂ = c from hcoord.symm, decide_eq_decide]
  constructor <;> intro hy <;> by_contra hy' <;> nlinarith

private noncomputable def scaleGrid (N : ℕ) {k : ℕ} (x : Fin k → ℤ) : Fin k → ℝ :=
  fun c ↦ (x c : ℝ) / (N : ℝ)

private lemma exists_zero_of_continuous_odd_sphere_succ {n : ℕ} (hn : 0 < n)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → (Fin n → ℝ)}
    (hf_cont : Continuous f) (hf_odd : ∀ x, f (-x) = -f x) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f x = 0 := by
  by_contra hnz; push Not at hnz
  have hc2s : Continuous (cubeToSphere n) := Continuous.subtype_mk (((continuous_cubeToSphereVec
    n).norm.inv₀ (fun u ↦ norm_ne_zero_iff.mpr (cubeToSphereVec_ne_zero n u))).smul
    (continuous_cubeToSphereVec n)) _
  have hunit_cont : Continuous fun u : Fin n → ℝ ↦ unitizeFin (f (cubeToSphere n u)) := by
    have hcomp : Continuous fun u : Fin n → ℝ ↦
        (WithLp.toLp 2 (f (cubeToSphere n u)) : EuclideanSpace ℝ (Fin n)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (hf_cont.comp hc2s)
    refine (hcomp.norm.inv₀ fun u ↦ norm_ne_zero_iff.mpr fun h0 ↦ hnz (cubeToSphere n u)
      (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h0)).smul hcomp
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_univ_pi fun _ ↦
    isCompact_Icc).uniformContinuousOn_of_continuous hunit_cont.continuousOn) (1 / (n : ℝ))
    (div_pos one_pos (Nat.cast_pos.mpr hn))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ); let N := max N₀ 1; have hN : 1 ≤ N := le_max_right N₀ 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  let L : (Fin n → ℤ) → Fin n × Bool := fun x ↦ vecLabel hn (hnz (cubeToSphere n (scaleGrid N x)))
  obtain ⟨x₁, x₂, hx₁, hx₂, hdiff, h1, h2⟩ := exists_complementary_grid_of_antipodal hn hN L
    (fun m x _ hxm hxgt ↦ by
      have hsc : scaleGrid N (fun c ↦ if c < m then -x c else (N : ℤ)) =
          fun c ↦ if c < m then -scaleGrid N x c else 1 := by
        ext c; by_cases hc : c < m <;> simp [scaleGrid, hc, neg_div, div_self hN0]
      have hsp := cubeToSphere_antipodal_eq m (scaleGrid N x) (by simp [scaleGrid, hxm, neg_div,
        div_self hN0]) (fun c hc ↦ by simp [scaleGrid, hxgt c hc, div_self hN0])
      rw [← hsc] at hsp; simp only [L, hsp, hf_odd]; exact vecLabel_neg hn _ _)
    (fun m x₁ x₂ _ _ hne hxgt ⟨c, hcm, hc⟩ ↦ by
      simp only [L, cubeToSphere_lateral_eq m (scaleGrid N x₁) (scaleGrid N x₂)
        (fun j hj ↦ by simp [scaleGrid, hne j hj]) (fun j hj ↦ by simp [scaleGrid, hxgt j hj,
        div_self hN0]) ⟨c, hcm, by rcases hc with hc1 | hc1 <;> [left; right] <;>
          simp [scaleGrid, hc1, neg_div, div_self hN0]⟩])
  have h1N_lt : 1 / (N : ℝ) < δ := (div_lt_iff₀ hN_pos).mpr <| by
    linarith [(div_lt_iff₀ hδ).mp (hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 1)))]
  have hmemK : ∀ x : Fin n → ℤ, (∀ c, -(N : ℤ) ≤ x c ∧ x c ≤ N) → scaleGrid N x ∈ K :=
    fun x hx c _ ↦
      ⟨(le_div_iff₀ hN_pos).mpr (by linarith [(by exact_mod_cast (hx c).1 : -(N : ℝ) ≤ x c)]),
       (div_le_iff₀ hN_pos).mpr (by linarith [(by exact_mod_cast (hx c).2 : (x c : ℝ) ≤ N)])⟩
  have hd : dist (scaleGrid N x₁) (scaleGrid N x₂) < δ := (dist_pi_lt_iff hδ).mpr fun c ↦
    lt_of_le_of_lt (by rw [scaleGrid, scaleGrid, Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos hN_pos]; exact div_le_div_of_nonneg_right (by exact_mod_cast hdiff c) hN_pos.le)
      h1N_lt
  have hnorm : ‖unitizeFin (f (cubeToSphere n (scaleGrid N x₁))) -
      unitizeFin (f (cubeToSphere n (scaleGrid N x₂)))‖ < 1 / (n : ℝ) := by
    simpa [dist_eq_norm] using hdist _ (hmemK x₁ hx₁) _ (hmemK x₂ hx₂) hd
  exact (by rw [h2]; cases (L x₂).2 <;> simp : (L x₁).2 ≠ (L x₂).2)
    (vecLabel_sign_eq_of_norm_sub_lt hn (hnz (cubeToSphere n (scaleGrid N x₁)))
      (hnz (cubeToSphere n (scaleGrid N x₂))) hnorm h1)

end CubeToSphereAndBorsukUlam

namespace Mo474604

noncomputable section

open Set Metric Filter Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Disk := {x : E 3 // x ∈ Metric.closedBall (0 : E 3) 1}
private abbrev Sphere := {x : E 7 // x ∈ Metric.sphere (0 : E 7) 1}

private def pack {n : ℕ} (v : Fin n → ℝ) : E n := WithLp.toLp 2 v

@[simp] private theorem pack_apply {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    pack v j = v j := rfl

private theorem continuous_pack {n : ℕ} : Continuous (pack (n := n)) :=
  PiLp.continuous_toLp 2 _

private theorem continuous_coord {n : ℕ} (j : Fin n) :
    Continuous (fun v : E n => v j) := PiLp.continuous_apply 2 _ j

private def diskMap (p : E 3) : Fin 6 → ℝ :=
  let xx := 4 * p 0
  let yy := 4 * p 1
  let zz := 4 * p 2
  let rad := xx ^ 2 + yy ^ 2 - 1
  ![xx ^ 2 - yy ^ 2, 2 * xx * yy, zz, rad * xx - zz * yy, rad * yy + zz * xx, 0]

private theorem continuous_diskMap : Continuous diskMap := by
  apply continuous_pi
  intro j
  have hc0 := continuous_coord (0 : Fin 3)
  have hc1 := continuous_coord (1 : Fin 3)
  have hc2 := continuous_coord (2 : Fin 3)
  fin_cases j <;> simp [diskMap] <;> fun_prop

private def cx (u : ℝ × ℝ) (z : Fin 5 → ℝ) : ℝ := (u.1 * z 0 + u.2 * z 1) / 4
private def cy (u : ℝ × ℝ) (z : Fin 5 → ℝ) : ℝ := (u.1 * z 1 - u.2 * z 0) / 4
private def rad (u : ℝ × ℝ) (z : Fin 5 → ℝ) : ℝ := (u.1 * z 3 + u.2 * z 4) / 4
private def height (u : ℝ × ℝ) (z : Fin 5 → ℝ) : ℝ := (u.1 * z 4 - u.2 * z 3) / 2
private def dx (s : ℝ) (u : ℝ × ℝ) (z : Fin 5 → ℝ) : ℝ := (1 + s * rad u z) * u.1
private def dy (s : ℝ) (u : ℝ × ℝ) (z : Fin 5 → ℝ) : ℝ := (1 + s * rad u z) * u.2

private def pairPoint (s : ℝ) (u : ℝ × ℝ) (z : Fin 5 → ℝ) : E 3 :=
  pack ![(dx s u z + s * cx u z) / 4, (dy s u z + s * cy u z) / 4,
    s * (height u z + z 2 / 2) / 4]

private theorem continuous_pairPoint {α : Type*} [TopologicalSpace α]
    {ss : α → ℝ} {uu : α → ℝ × ℝ} {zz : α → Fin 5 → ℝ}
    (hs : Continuous ss) (hu : Continuous uu) (hz : Continuous zz) :
    Continuous (fun x => pairPoint (ss x) (uu x) (zz x)) := by
  apply continuous_pack.comp
  apply continuous_pi
  intro j
  fin_cases j <;> simp [dx, dy, cx, cy, rad, height] <;> fun_prop

private def liftZ (z : Fin 5 → ℝ) : Fin 6 → ℝ := ![z 0, z 1, z 2, z 3, z 4, 0]

private theorem continuous_liftZ : Continuous liftZ := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [liftZ] <;> fun_prop

private def diffPoly (s : ℝ) (u : ℝ × ℝ) (z : Fin 5 → ℝ) : Fin 6 → ℝ :=
  let ddx := dx s u z
  let ddy := dy s u z
  let ccx := cx u z
  let ccy := cy u z
  let aa := 2 * rad u z + s * ((rad u z)^2 + ccx^2 + ccy^2)
  let bb := 2 * (ddx * ccx + ddy * ccy)
  let hh := height u z
  let kk := z 2 / 2
  ![4 * (ccx * ddx - ccy * ddy), 4 * (ccx * ddy + ccy * ddx), z 2,
    2 * (aa * ddx - hh * ddy + s * (bb * ccx - kk * ccy)),
    2 * (aa * ddy + hh * ddx + s * (bb * ccy + kk * ccx)), 0]

private theorem continuous_diffPoly {α : Type*} [TopologicalSpace α]
    {ss : α → ℝ} {uu : α → ℝ × ℝ} {zz : α → Fin 5 → ℝ}
    (hs : Continuous ss) (hu : Continuous uu) (hz : Continuous zz) :
    Continuous (fun x => diffPoly (ss x) (uu x) (zz x)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [diffPoly, dx, dy, cx, cy, rad, height] <;> fun_prop

private theorem diffPoly_zero (u : ℝ × ℝ) (z : Fin 5 → ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    diffPoly 0 u z = liftZ z := by
  ext j
  fin_cases j <;> norm_num [diffPoly, dx, dy, cx, cy, rad, height, liftZ]
  · linear_combination z 0 * hu
  · linear_combination z 1 * hu
  · linear_combination z 3 * hu
  · linear_combination z 4 * hu

private theorem diskMap_difference (s : ℝ) (u : ℝ × ℝ) (z : Fin 5 → ℝ)
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    diskMap (pairPoint s u z) - diskMap (pairPoint s (-u) (-z)) = s • diffPoly s u z := by
  have hcx : cx (-u) (-z) = cx u z := by simp [cx]
  have hcy : cy (-u) (-z) = cy u z := by simp [cy]
  have hh : height (-u) (-z) = height u z := by simp [height]
  have hr : rad (-u) (-z) = rad u z := by simp [rad]
  have hdx : dx s (-u) (-z) = -dx s u z := by simp [dx, hr]
  have hdy : dy s (-u) (-z) = -dy s u z := by simp [dy, hr]
  have hsq : dx s u z ^ 2 + dy s u z ^ 2 = (1 + s * rad u z)^2 := by
    unfold dx dy
    linear_combination (1 + s * rad u z)^2 * hu
  let aa := 2 * rad u z + s * ((rad u z)^2 + (cx u z)^2 + (cy u z)^2)
  let bb := 2 * (dx s u z * cx u z + dy s u z * cy u z)
  have hp : (dx s u z + s * cx u z)^2 + (dy s u z + s * cy u z)^2 - 1 =
      s * (aa + bb) := by
    dsimp [aa, bb]
    linear_combination hsq
  have hm : (-dx s u z + s * cx u z)^2 + (-dy s u z + s * cy u z)^2 - 1 =
      s * (aa - bb) := by
    dsimp [aa, bb]
    linear_combination hsq
  ext j
  fin_cases j <;>
    simp [diskMap, pairPoint, diffPoly, hcx, hcy, hh, hdx, hdy, show ∀ v : ℝ, 4 * (v / 4) = v by intro; ring]
  all_goals try rw [hp, hm]
  all_goals (try dsimp [aa, bb]); ring

private def rawSq (x : Sphere) : ℝ := x.1 0 ^ 2 + x.1 1 ^ 2

private theorem continuous_rawSq : Continuous rawSq :=
  (((continuous_coord 0).comp continuous_subtype_val).pow 2).add
    (((continuous_coord 1).comp continuous_subtype_val).pow 2)

private def denom (x : Sphere) : ℝ := Real.sqrt (max (1 / 64) (rawSq x))

private theorem continuous_denom : Continuous denom :=
  Real.continuous_sqrt.comp (continuous_const.max continuous_rawSq)

private theorem denom_pos (x : Sphere) : 0 < denom x :=
  Real.sqrt_pos.2 ((by norm_num : (0 : ℝ) < 1 / 64).trans_le (le_max_left _ _))

private def unitPart (x : Sphere) : ℝ × ℝ := (x.1 0 / denom x, x.1 1 / denom x)

private theorem continuous_unitPart : Continuous unitPart := by
  exact (((continuous_coord 0).comp continuous_subtype_val).div continuous_denom
    (fun x => (denom_pos x).ne')).prodMk
    (((continuous_coord 1).comp continuous_subtype_val).div continuous_denom
    (fun x => (denom_pos x).ne'))

private theorem unitPart_sq (x : Sphere) : (unitPart x).1 ^ 2 + (unitPart x).2 ^ 2 =
    rawSq x / max (1 / 64) (rawSq x) := by
  change (x.1 0 / denom x) ^ 2 + (x.1 1 / denom x) ^ 2 = _
  rw [div_pow, div_pow, ← add_div, denom, Real.sq_sqrt]
  · rfl
  · exact (by norm_num : (0 : ℝ) ≤ 1 / 64).trans (le_max_left _ _)

private theorem unitPart_unit (x : Sphere) (hx : 1 / 64 ≤ rawSq x) :
    (unitPart x).1 ^ 2 + (unitPart x).2 ^ 2 = 1 := by
  rw [unitPart_sq, max_eq_right hx, div_self]
  exact ((by norm_num : (0 : ℝ) < 1 / 64).trans_le hx).ne'

private theorem unitPart_sq_le (x : Sphere) :
    (unitPart x).1 ^ 2 + (unitPart x).2 ^ 2 ≤ 1 := by
  rw [unitPart_sq, div_le_iff₀ ((by norm_num : (0 : ℝ) < 1 / 64).trans_le (le_max_left _ _)), one_mul]
  exact le_max_right _ _

@[simp] private theorem rawSq_neg (x : Sphere) : rawSq (-x) = rawSq x := by
  simp [rawSq]

@[simp] private theorem unitPart_neg (x : Sphere) : unitPart (-x) = -unitPart x := by
  ext <;> simp [unitPart, denom, neg_div]

private def tailPart (x : Sphere) (j : Fin 5) : ℝ := x.1 (Fin.natAdd 2 j)

private theorem continuous_tailPart : Continuous tailPart := by
  exact continuous_pi fun j => (continuous_coord (Fin.natAdd 2 j)).comp continuous_subtype_val

@[simp] private theorem tailPart_neg (x : Sphere) : tailPart (-x) = -tailPart x := by
  ext j
  rfl

private def weight (x : Sphere) : ℝ := min 1 (max 0 (32 * rawSq x - 1 / 2))

private theorem continuous_weight : Continuous weight :=
  continuous_const.min (continuous_const.max ((continuous_const.mul continuous_rawSq).sub continuous_const))

@[simp] private theorem weight_neg (x : Sphere) : weight (-x) = weight x := by simp [weight]

private theorem weight_nonneg (x : Sphere) : 0 ≤ weight x :=
  le_min zero_le_one (le_max_left _ _)

private theorem weight_le (x : Sphere) : weight x ≤ 1 := min_le_left _ _

private theorem unit_when_weight_pos {x : Sphere} (hx : 0 < weight x) : 1 / 64 ≤ rawSq x := by
  by_contra! h
  have hh : 32 * rawSq x - 1 / 2 ≤ 0 := by linarith
  rw [weight, max_eq_left hh, min_eq_right zero_le_one] at hx
  exact (lt_irrefl _) hx

private theorem tail_large {x : Sphere} (hx : weight x < 1) : 1 / 4 ≤ ‖liftZ (tailPart x)‖ := by
  have hraw : rawSq x < 3 / 64 := by
    by_contra! h
    have hh : 1 ≤ 32 * rawSq x - 1 / 2 := by linarith
    rw [weight, min_eq_left (hh.trans (le_max_right _ _))] at hx
    exact (lt_irrefl _) hx
  by_contra! h
  have hcoords := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)).1 h
  have hsq (j : Fin 6) : (liftZ (tailPart x) j)^2 ≤ (1 / 4 : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hcoords j).le) 2
  have hnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hsum : ∑ j : Fin 7, (x.1 j)^2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hnorm]; norm_num
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_two] at hsum
  have hs0 := hsq 0
  have hs1 := hsq 1
  have hs2 := hsq 2
  have hs3 := hsq 3
  have hs4 := hsq 4
  change (x.1 2)^2 ≤ (1 / 4 : ℝ)^2 at hs0
  change (x.1 3)^2 ≤ (1 / 4 : ℝ)^2 at hs1
  change (x.1 4)^2 ≤ (1 / 4 : ℝ)^2 at hs2
  change (x.1 5)^2 ≤ (1 / 4 : ℝ)^2 at hs3
  change (x.1 6)^2 ≤ (1 / 4 : ℝ)^2 at hs4
  change (x.1 0)^2 + ((x.1 1)^2 + ((x.1 2)^2 + ((x.1 3)^2 +
    ((x.1 4)^2 + ((x.1 5)^2 + (x.1 6)^2))))) = 1 at hsum
  unfold rawSq at hraw
  linarith

private def prePair (s : ℝ) (x : Sphere) : E 3 := pairPoint s (unitPart x) (tailPart x)

private theorem continuous_prePair : Continuous (fun p : ℝ × Sphere => prePair p.1 p.2) :=
  continuous_pairPoint continuous_fst (continuous_unitPart.comp continuous_snd)
    (continuous_tailPart.comp continuous_snd)

private theorem prePair_zero (x : Sphere) : prePair 0 x =
    pack ![(unitPart x).1 / 4, (unitPart x).2 / 4, 0] := by
  simp [prePair, pairPoint, dx, dy]

private theorem prePair_zero_norm (x : Sphere) : ‖prePair 0 x‖ < 1 := by
  rw [prePair_zero, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_succ, Fin.sum_univ_two]
  simp only [pack_apply]
  change ((unitPart x).1 / 4)^2 + (((unitPart x).2 / 4)^2 + (0 : ℝ)^2) < 1^2
  nlinarith [unitPart_sq_le x]

private theorem prePair_zero_ne (x : Sphere) (hx : 1 / 64 ≤ rawSq x) :
    prePair 0 x ≠ prePair 0 (-x) := by
  intro heq
  rw [prePair_zero, prePair_zero, unitPart_neg] at heq
  have h0 := congrArg (fun v : E 3 => v 0) heq
  have h1 := congrArg (fun v : E 3 => v 1) heq
  change (unitPart x).1 / 4 = -(unitPart x).1 / 4 at h0
  change (unitPart x).2 / 4 = -(unitPart x).2 / 4 at h1
  have hz0 : (unitPart x).1 = 0 := by linarith
  have hz1 : (unitPart x).2 = 0 := by linarith
  simpa [hz0, hz1] using unitPart_unit x hx

private theorem uniform_open {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {P : Set (ℝ × X)} (hop : IsOpen P) (h0 : ∀ x ∈ K, (0, x) ∈ P) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, (t, x) ∈ P :=
  hK.eventually_forall_of_forall_eventually fun x hx => hop.mem_nhds (h0 x hx)

private theorem choose_parameter : ∃ s : ℝ, 0 < s ∧
    (∀ x : Sphere, ‖prePair s x‖ < 1) ∧
    (∀ x : Sphere, 1 / 64 ≤ rawSq x → prePair s x ≠ prePair s (-x)) ∧
    (∀ x : Sphere, 1 / 64 ≤ rawSq x →
      ‖diffPoly s (unitPart x) (tailPart x) - liftZ (tailPart x)‖ < 1 / 8) := by
  have : CompactSpace Sphere := inferInstance
  let K : Set Sphere := {x | 1 / 64 ≤ rawSq x}
  have hK : IsCompact K := (isClosed_le continuous_const continuous_rawSq).isCompact
  have heBall : ∀ᶠ t : ℝ in 𝓝 0, ∀ x : Sphere, ‖prePair t x‖ < 1 := by
    simpa using uniform_open (K := (univ : Set Sphere)) isCompact_univ
      (P := {p | ‖prePair p.1 p.2‖ < 1})
      (isOpen_lt continuous_prePair.norm continuous_const) (fun x _ => prePair_zero_norm x)
  have heNe : ∀ᶠ t : ℝ in 𝓝 0, ∀ x : Sphere, 1 / 64 ≤ rawSq x → prePair t x ≠ prePair t (-x) :=
    uniform_open hK (P := {p | prePair p.1 p.2 ≠ prePair p.1 (-p.2)})
      (isOpen_ne_fun continuous_prePair (continuous_prePair.comp
        (continuous_fst.prodMk (continuous_neg.comp continuous_snd)))) prePair_zero_ne
  have hd : Continuous (fun p : ℝ × Sphere =>
      diffPoly p.1 (unitPart p.2) (tailPart p.2) - liftZ (tailPart p.2)) :=
    (continuous_diffPoly continuous_fst (continuous_unitPart.comp continuous_snd)
      (continuous_tailPart.comp continuous_snd)).sub
        (continuous_liftZ.comp (continuous_tailPart.comp continuous_snd))
  have heDiff : ∀ᶠ t : ℝ in 𝓝 0, ∀ x : Sphere, 1 / 64 ≤ rawSq x →
      ‖diffPoly t (unitPart x) (tailPart x) - liftZ (tailPart x)‖ < 1 / 8 :=
    uniform_open hK (P := {p | ‖diffPoly p.1 (unitPart p.2) (tailPart p.2) - liftZ (tailPart p.2)‖ < 1 / 8})
      (isOpen_lt hd.norm continuous_const) (fun x hx => by
        change ‖diffPoly 0 (unitPart x) (tailPart x) - liftZ (tailPart x)‖ < 1 / 8
        rw [diffPoly_zero _ _ (unitPart_unit x hx), sub_self, norm_zero]
        norm_num)
  have hePos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < t := self_mem_nhdsWithin
  exact (hePos.and ((heBall.and (heNe.and heDiff)).filter_mono nhdsWithin_le_nhds)).exists

private def unpack (v : E 6) : Fin 6 → ℝ := v.ofLp

private theorem continuous_unpack : Continuous unpack :=
  PiLp.continuous_ofLp 2 _

private theorem liftZ_neg (z : Fin 5 → ℝ) : liftZ (-z) = -liftZ z := by
  ext j
  fin_cases j <;> simp [liftZ]

private theorem counterexample
    (odd_zero : ∀ {h : Sphere → Fin 6 → ℝ}, Continuous h →
      (∀ x, h (-x) = -h x) → ∃ x, h x = 0) :
    ∃ f : Disk → E 6, Continuous f ∧ (∀ x, f x 5 = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : Disk → E 6, Continuous g → Function.Injective g →
        (∀ x, dist (g x) (f x) < ε) → False := by
  obtain ⟨s, hs, hsBall, hsNe, hsDiff⟩ := choose_parameter
  let point : Sphere → Disk := fun x => ⟨prePair s x, mem_closedBall_zero_iff.mpr (hsBall x).le⟩
  have hcPoint : Continuous point :=
    (continuous_prePair.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  let f : Disk → E 6 := fun x => pack (diskMap x.1)
  refine ⟨f, continuous_pack.comp (continuous_diskMap.comp continuous_subtype_val),
    fun _ => rfl, s / 32, by positivity, ?_⟩
  intro g hg hginj hclose
  let base : Sphere → Fin 6 → ℝ := fun x => liftZ (tailPart x)
  let err : Disk → Fin 6 → ℝ := fun p => unpack (g p) - diskMap p.1
  have herr (p : Disk) : ‖err p‖ < s / 32 := by
    refine (pi_norm_lt_iff (by positivity : (0 : ℝ) < s / 32)).2 (fun j => ?_)
    change ‖(g p - f p) j‖ < s / 32
    exact (PiLp.norm_apply_le (g p - f p) j).trans_lt (by simpa [dist_eq_norm] using hclose p)
  let diff : Sphere → Fin 6 → ℝ := fun x => unpack (g (point x)) - unpack (g (point (-x)))
  have hcdiff : Continuous diff :=
    ((continuous_unpack.comp hg).comp hcPoint).sub
      ((continuous_unpack.comp hg).comp (hcPoint.comp continuous_neg))
  let result : Sphere → Fin 6 → ℝ := fun x =>
    (1 - weight x) • base x + (weight x * s⁻¹) • diff x
  have hcresult : Continuous result :=
    ((continuous_const.sub continuous_weight).smul (continuous_liftZ.comp continuous_tailPart)).add
      ((continuous_weight.mul continuous_const).smul hcdiff)
  have hodd (x : Sphere) : result (-x) = -result x := by
    have hswap : diff (-x) = -diff x := by simp [diff, neg_sub]
    simp only [result, weight_neg, base, tailPart_neg, liftZ_neg, hswap, smul_neg, neg_add_rev]
    exact add_comm _ _
  obtain ⟨x, hx⟩ := odd_zero hcresult hodd
  by_cases hfull : weight x = 1
  · have hpos : 0 < weight x := by rw [hfull]; exact zero_lt_one
    have hn : prePair s x ≠ prePair s (-x) := hsNe x (unit_when_weight_pos hpos)
    have hx' : s⁻¹ • diff x = 0 := by simpa [result, hfull] using hx
    have hdiff : diff x = 0 := (smul_eq_zero.mp hx').resolve_left (inv_ne_zero hs.ne')
    have heq : g (point x) = g (point (-x)) := by
      have hh := sub_eq_zero.mp hdiff
      ext j
      exact congrFun hh j
    exact hn (congrArg Subtype.val (hginj heq))
  have hlt : weight x < 1 := lt_of_le_of_ne (weight_le x) hfull
  have hbase : 1 / 4 ≤ ‖base x‖ := tail_large hlt
  by_cases hzero : weight x = 0
  · have hx' : base x = 0 := by simpa [result, hzero] using hx
    rw [hx', norm_zero] at hbase
    norm_num at hbase
  have hpos : 0 < weight x := lt_of_le_of_ne (weight_nonneg x) (Ne.symm hzero)
  have hunit := unit_when_weight_pos hpos
  let model := diffPoly s (unitPart x) (tailPart x)
  have hmodel : diskMap (point x).1 - diskMap (point (-x)).1 = s • model := by
    simpa [point, prePair, model] using
      diskMap_difference s (unitPart x) (tailPart x) (unitPart_unit x hunit)
  have herror : diff x - s • model = err (point x) - err (point (-x)) := by
    rw [← hmodel]
    dsimp [diff, err]
    abel
  have hsmall : ‖diff x - s • model‖ < s / 16 := by
    rw [herror]
    have ht := norm_sub_le (err (point x)) (err (point (-x)))
    linarith [herr (point x), herr (point (-x))]
  have hscaled : ‖s⁻¹ • diff x - model‖ < 1 / 16 := by
    have hscale : s⁻¹ • (diff x - s • model) = s⁻¹ • diff x - model := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [← hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    calc
      _ < s⁻¹ * (s / 16) := mul_lt_mul_of_pos_left hsmall (inv_pos.mpr hs)
      _ = _ := by field_simp
  have hin : ‖s⁻¹ • diff x - base x‖ < 1 / 4 := by
    have ht := dist_triangle (s⁻¹ • diff x) model (base x)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at ht
    linarith [hsDiff x hunit]
  have hform : result x - base x = weight x • (s⁻¹ • diff x - base x) := by
    change (1 - weight x) • base x + (weight x * s⁻¹) • diff x - base x = _
    rw [sub_smul, one_smul, smul_sub (weight x) (s⁻¹ • diff x) (base x), ← mul_smul]
    abel
  have hnear : ‖result x - base x‖ < 1 / 4 := by
    rw [hform, norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le x)).trans_lt hin
  rw [hx, zero_sub, norm_neg] at hnear
  exact (not_lt_of_ge hbase) hnear

end

end Mo474604

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474604.main) := by
  intro hyp
  obtain ⟨f, hf, hflat, ε, hε, hno⟩ := Mo474604.counterexample
    (fun hc ho => exists_zero_of_continuous_odd_sphere_succ (by decide : 0 < 6) hc ho)
  obtain ⟨g, hg, hclose⟩ := hyp 3 (by decide) f hf hflat ε hε
  exact hno g hg.continuous hg.injective hclose

