import OMAStatements.S_arxiv_1906_05614
import Mathlib

open OMA.S_arxiv_1906_05614 Filter

private abbrev M : Matrix (Fin 0) (Fin 2) ℤ := 0

private abbrev fam (_ : Fin 2) := M

private lemma bound (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : radoProbability fam n p ≤ 1 - (1-p)^n := by
  classical
  have no : ¬ HasAsymmetricRadoProperty fam (∅ : Finset (Fin n)) := by
    intro h
    obtain ⟨i,x,_⟩ := h (fun _ => 0)
    exact Finset.notMem_empty _ (x 0).property
  rw [le_sub_iff_add_le]
  unfold radoProbability
  have tot := Finset.prod_add (fun _ : Fin n => p) (fun _ => 1-p) Finset.univ
  classical
  calc
    _ = ∑ X : Finset (Fin n), ((if HasAsymmetricRadoProperty fam X then p^X.card*(1-p)^(n-X.card) else 0) + if X = ∅ then (1-p)^n else 0) := by rw [Finset.sum_add_distrib]; simp
    _ ≤ ∑ X : Finset (Fin n), p^X.card*(1-p)^(n-X.card) := by
      apply Finset.sum_le_sum
      intro X _
      by_cases e : X = ∅
      · subst X; simp [no]
      · simp [e]; split <;> first | rfl | positivity | exact mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)
    _ = 1 := by simpa [Finset.card_sdiff] using tot.symm

private lemma good : IsRadoMatrix M := by
  refine ⟨by decide, by simp [rationalRank, M], ?_, ?_⟩
  · refine ⟨fun j => ⟨j.val+1, by omega⟩, ?_, fun i => by fin_cases i⟩
    intro a b h
    have := congrArg Subtype.val h
    apply Fin.ext
    simpa using this
  · intro q h col
    exact ⟨col ⟨1, by decide⟩, fun _ => ⟨1, by decide⟩, (fun i => by fin_cases i), fun _ => rfl⟩

private lemma proj (W : Finset (Fin 2)) : projectedDimension M W = W.card := by
  have z {T : Type} [Fintype T] (B : Matrix (Fin 0) T ℤ) : rationalRank B = 0 := Nat.eq_zero_of_le_zero (by simpa [rationalRank] using (B.map fun a => (a : ℚ)).rank_le_card_height)
  simp [projectedDimension, z]

private lemma den : density M = 1 := by
  unfold density
  convert csSup_singleton (α := ℝ) 1 using 1
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, proj]
  constructor
  · rintro ⟨W,h,rfl⟩
    have := W.card_le_univ
    simp at this
    have e : W.card = 2 := by omega
    norm_num [e]
  · rintro rfl
    exact ⟨Finset.univ, by decide, by norm_num⟩

private lemma aden : asymmetricDensity M M = 1 := by
  unfold asymmetricDensity
  convert csSup_singleton (α := ℝ) 1 using 1
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, proj, den]
  constructor
  · rintro ⟨W,h,rfl⟩
    have := W.card_le_univ
    simp at this
    have e : W.card = 2 := by omega
    norm_num [e]
  · rintro rfl
    exact ⟨Finset.univ, by decide, by norm_num⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_05614.main) := by
  intro H
  obtain ⟨c,C,hc,hC,h⟩ := H 0 (fun _ => 0) (fun _ => 2) fam (fun _ => good) (fun _ _ _ => le_rfl)
  have hpos : 0 ≤ C := by linarith
  let p (n : ℕ) : Set.Icc (0:ℝ) 1 := ⟨min 1 (C / n), le_min zero_le_one (div_nonneg hpos (Nat.cast_nonneg _)), min_le_left ..⟩
  have ev : ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ) ∧ 0 < n := by filter_upwards [eventually_ge_atTop (⌈C⌉₊+1)] with n hn; exact ⟨le_trans (Nat.le_ceil C) (by exact_mod_cast (show ⌈C⌉₊ ≤ n by omega)), by omega⟩
  have pe : ∀ᶠ n : ℕ in atTop, (p n).val = C / n := by
    filter_upwards [ev] with n hn
    exact min_eq_right ((div_le_one (by exact_mod_cast hn.2)).2 hn.1)
  have lim := (h p).1 (by filter_upwards [pe] with n hn; rw [hn]; simp [fam, aden, div_eq_mul_inv, Real.rpow_neg_one])
  have L := Real.tendsto_one_add_div_pow_exp (-C)
  have hl : Tendsto (fun n : ℕ => (1-(p n).val)^n) atTop (nhds (Real.exp (-C))) := L.congr' (by filter_upwards [pe] with n hn; simp [hn, sub_eq_add_neg, neg_div])
  have := le_of_tendsto_of_tendsto' lim (tendsto_const_nhds.sub hl) (fun n => bound n _ (p n).property)
  linarith [Real.exp_pos (-C)]
