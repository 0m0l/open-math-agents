import OMAStatements.S_arxiv_2312_13256
import Mathlib

namespace OMA_H_O
open RootPairing RootPairing.Base OMA.S_arxiv_2312_13256

variable {ι M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  (P : RootPairing ι ℚ M N)

lemma s_smul (i : ι) (x : M) : weylGroup.ofIdx P i • x = x - (P.coroot' i x) • P.root i := rfl

lemma g_sub (g : P.weylGroup) (x y : M) : g • (x - y) = g • x - g • y := smul_sub g x y

lemma g_smul (g : P.weylGroup) (c : ℚ) (x : M) : g • (c • x) = c • (g • x) :=
  (Equiv.weightHom P g.1).map_smul c x

lemma g_ext {g h : P.weylGroup} (H : ∀ x : M, g • x = h • x) : g = h := by
  apply Subtype.ext
  apply Equiv.weightHom_injective P
  exact LinearEquiv.ext H

lemma s_sq (i : ι) : weylGroup.ofIdx P i * weylGroup.ofIdx P i = 1 := by
  apply g_ext
  intro x
  rw [mul_smul, one_smul]
  exact P.reflection_same i x

lemma hB [Fintype ι] (g : P.weylGroup) (x y : M) :
    P.RootForm (g • x) (g • y) = P.RootForm x y := by
  revert x y
  obtain ⟨g, hg⟩ := g
  induction hg using weylGroup.induction with
  | mem i => intro x y; exact P.rootForm_reflection_reflection_apply i x y
  | one => intro x y; rfl
  | mul g₁ g₂ hg₁ hg₂ h1 h2 =>
    intro x y
    rw [← Submonoid.mk_mul_mk _ _ _ hg₁ hg₂, mul_smul, mul_smul, h1, h2]

lemma Bpos [Fintype ι] (i : ι) : 0 < P.RootForm (P.root i) (P.root i) := by
  rw [P.rootForm_root_self]
  refine Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
  rw [P.pairing_same]; norm_num

lemma hr [Fintype ι] (i : ι) (x : M) :
    P.coroot' i x * P.RootForm (P.root i) (P.root i) = 2 * P.RootForm x (P.root i) := by
  have h := P.rootForm_reflection_reflection_apply i x (P.root i)
  rw [P.reflection_apply_self, P.reflection_apply] at h
  simp only [map_neg, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at h
  linarith

lemma conj [Fintype ι] (g : P.weylGroup) (i k : ι) (h : P.weylGroupToPerm g i = k) :
    weylGroup.ofIdx P k * g = g * weylGroup.ofIdx P i := by
  have hk : g • P.root i = P.root k := by rw [weylGroup_apply_root, h]
  apply g_ext
  intro x
  rw [mul_smul, mul_smul, s_smul, s_smul, g_sub, g_smul, hk]
  have h1 := hr P k (g • x)
  rw [← hk, hB, hB, ← hr P i x] at h1
  rw [mul_right_cancel₀ (Bpos P i).ne' h1]

variable (b : P.Base)

lemma wp_cons (k : b.support) (t : List b.support) :
    simpleWordProd P b (k :: t) = weylGroup.ofIdx P k.1 * simpleWordProd P b t := by
  simp [simpleWordProd]

lemma wp_app (k : b.support) (t : List b.support) :
    simpleWordProd P b (t ++ [k]) = simpleWordProd P b t * weylGroup.ofIdx P k.1 := by
  simp [simpleWordProd]

lemma perm_s (g : P.weylGroup) (i : ι) :
    b.IsPos (P.weylGroupToPerm (g * weylGroup.ofIdx P i) i) ↔ ¬ b.IsPos (P.weylGroupToPerm g i) := by
  rw [← IsPos.neg_iff_not]
  have : P.weylGroupToPerm (g * weylGroup.ofIdx P i) i =
      P.reflectionPerm (P.weylGroupToPerm g i) (P.weylGroupToPerm g i) := by
    apply P.root.injective
    rw [← weylGroup_apply_root, mul_smul, P.root_reflectionPerm, P.reflection_apply_self,
      ← weylGroup_apply_root]
    have : weylGroup.ofIdx P i • P.root i = - P.root i := P.reflection_apply_self i
    rw [this, smul_neg]
  rw [this]
  rfl

lemma exch [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (i : b.support) (l : List b.support) :
    ¬ b.IsPos (P.weylGroupToPerm (simpleWordProd P b l) i.1) →
    ∃ t : List b.support, t.length + 1 = l.length ∧
      simpleWordProd P b t = simpleWordProd P b l * weylGroup.ofIdx P i.1 := by
  induction l with
  | nil =>
    intro h
    refine absurd ?_ h
    simpa [simpleWordProd] using isPos_of_mem_support i.2
  | cons k t ih =>
    intro h
    by_cases hp : b.IsPos (P.weylGroupToPerm (simpleWordProd P b t) i.1)
    · have hk : P.weylGroupToPerm (simpleWordProd P b t) i.1 = k.1 := by
        by_contra hne
        apply h
        rw [wp_cons, map_mul]
        exact hp.reflectionPerm k.2 hne
      refine ⟨t, rfl, ?_⟩
      rw [wp_cons, conj P _ _ _ hk, mul_assoc, s_sq, mul_one]
    · obtain ⟨t', h1, h2⟩ := ih hp
      refine ⟨k :: t', by simp [h1], ?_⟩
      rw [wp_cons, wp_cons, h2, mul_assoc]

lemma gen [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (w : P.weylGroup) :
    ∃ l, simpleWordProd P b l = w := by
  have hs : ∀ i : ι, weylGroup.ofIdx P i ∈
      Subgroup.closure (Set.range fun j : b.support => weylGroup.ofIdx P j.1) := by
    intro i
    have hc : ∀ i j : ι, weylGroup.ofIdx P (P.reflectionPerm j i) =
        weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j := by
      intro i j
      rw [← conj P (weylGroup.ofIdx P j) i _ rfl, mul_assoc, s_sq, mul_one]
      rfl
    induction i using b.induction_reflect with
    | h₀ i h => rw [hc]; exact mul_mem (mul_mem h h) h
    | h₁ i h => exact Subgroup.subset_closure ⟨⟨i, h⟩, rfl⟩
    | h₂ i j h hj =>
      have := Subgroup.subset_closure (k := Set.range fun j : b.support => weylGroup.ofIdx P j.1)
        ⟨⟨j, hj⟩, rfl⟩
      rw [hc]; exact mul_mem (mul_mem this h) this
  have hw : w ∈ Subgroup.closure (Set.range fun j : b.support => weylGroup.ofIdx P j.1) := by
    obtain ⟨g, hg⟩ := w
    induction hg using weylGroup.induction with
    | mem i => exact hs i
    | one => exact one_mem _
    | mul g₁ g₂ hg₁ hg₂ h1 h2 => exact mul_mem h1 h2
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ⟨[j], by simp [simpleWordProd]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hy
    exact ⟨l ++ m, by simp [simpleWordProd]⟩
  | inv x _ hx =>
    obtain ⟨l, rfl⟩ := hx
    refine ⟨l.reverse, ?_⟩
    rename_i hmem
    clear hmem
    induction l with
    | nil => simp [simpleWordProd]
    | cons k t ih =>
      rw [List.reverse_cons, wp_app, ih, wp_cons, mul_inv_rev,
        inv_eq_of_mul_eq_one_left (s_sq P k.1)]

lemma len_le (l : List b.support) : wordLen P b (simpleWordProd P b l) ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, rfl⟩

lemma len_ex [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (w : P.weylGroup) :
    ∃ l, l.length = wordLen P b w ∧ simpleWordProd P b l = w := by
  obtain ⟨l, hl⟩ := gen P b w
  exact Nat.sInf_mem (s := { n : ℕ | ∃ l : List b.support, l.length = n ∧ simpleWordProd P b l = w })
    ⟨_, l, rfl, hl⟩

lemma len_neg [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (w : P.weylGroup) (i : b.support)
    (h : ¬ b.IsPos (P.weylGroupToPerm w i.1)) :
    wordLen P b (w * weylGroup.ofIdx P i.1) + 1 ≤ wordLen P b w := by
  obtain ⟨l, h1, h2⟩ := len_ex P b w
  subst h2
  obtain ⟨t, h3, h4⟩ := exch P b i l h
  rw [← h4, ← h1, ← h3]
  exact Nat.succ_le_succ (len_le P b t)

lemma fw' [Finite ι] [P.IsRootSystem] (i j : b.support) :
    (j = i → P.coroot' j.1 (fundamentalWeight P b i) = 1) ∧
    (j ≠ i → P.coroot' j.1 (fundamentalWeight P b i) = 0) := by
  classical
  have : P.coroot' j.1 (fundamentalWeight P b i) =
      P.toLinearMap (fundamentalWeight P b i) (b.toCoweightBasis j) := by
    rw [b.toCoweightBasis_apply]; rfl
  rw [this]
  unfold fundamentalWeight
  rw [LinearMap.apply_symm_toPerfPair_self, Module.Basis.dualBasis_apply_self]
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩

lemma fB [Fintype ι] [P.IsRootSystem] (i j : b.support) :
    0 ≤ P.RootForm (fundamentalWeight P b i) (P.root j.1) := by
  have h := hr P j.1 (fundamentalWeight P b i)
  have h2 := Bpos P j.1
  by_cases e : j = i
  · rw [(fw' P b i j).1 e] at h; linarith
  · rw [(fw' P b i j).2 e] at h; linarith

lemma fBpos [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (i : b.support) (k : ι) (hk : b.IsPos k) :
    0 ≤ P.RootForm (fundamentalWeight P b i) (P.root k) := by
  refine hk.induction_on_add (p := fun k => 0 ≤ P.RootForm (fundamentalWeight P b i) (P.root k))
    (fun j hj => fB P b i ⟨j, hj⟩) ?_
  intro a c d h h1 h2
  rw [h, map_add]
  exact add_nonneg h1 (fB P b i ⟨c, h2⟩)

lemma key [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (i k : b.support)
    (n : ℕ) : ∀ l : List b.support, l.length = n →
      simpleWordProd P b l • fundamentalWeight P b i = fundamentalWeight P b k →
      i = k ∧ simpleWordProd P b l ∈ parabolicSubgroup P b i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl h
  rcases List.eq_nil_or_concat l with rfl | ⟨t, j, rfl⟩
  · have h0 : fundamentalWeight P b i = fundamentalWeight P b k := by
      simpa [simpleWordProd] using h
    refine ⟨?_, one_mem _⟩
    have h1 := (fw' P b i i).1 rfl
    by_contra hne
    rw [h0, (fw' P b k i).2 hne] at h1
    exact zero_ne_one h1
  · simp only [List.concat_eq_append] at *
    have hl' : t.length + 1 = n := by simpa using hl
    by_cases hp : b.IsPos (P.weylGroupToPerm (simpleWordProd P b (t ++ [j])) j.1)
    · rw [wp_app, perm_s] at hp
      obtain ⟨t', h1, h2⟩ := exch P b j t hp
      rw [wp_app, ← h2] at h ⊢
      exact ih t'.length (by omega) t' rfl h
    · have h1 : ¬ ¬ b.IsPos (P.weylGroupToPerm (simpleWordProd P b t) j.1) := by
        rwa [wp_app, perm_s] at hp
      have h2 := fBpos P b k _ (not_not.mp h1)
      have hs : weylGroup.ofIdx P j.1 • P.root j.1 = - P.root j.1 := P.reflection_apply_self j.1
      have h3 := hB P (simpleWordProd P b (t ++ [j])) (fundamentalWeight P b i) (P.root j.1)
      rw [h, wp_app, mul_smul, hs, smul_neg, weylGroup_apply_root, map_neg] at h3
      have h4 := fB P b i j
      have h5 : P.RootForm (fundamentalWeight P b i) (P.root j.1) = 0 := by linarith
      have h6 := hr P j.1 (fundamentalWeight P b i)
      rw [h5, mul_zero] at h6
      have h7 := (mul_eq_zero.mp h6).resolve_right (Bpos P j.1).ne'
      have hji : j ≠ i := by
        intro e
        rw [(fw' P b i j).1 e] at h7
        exact one_ne_zero h7
      rw [wp_app, mul_smul, s_smul, h7, zero_smul, sub_zero] at h
      obtain ⟨h8, h9⟩ := ih t.length (by omega) t rfl h
      refine ⟨h8, ?_⟩
      rw [wp_app]
      exact mul_mem h9 (Subgroup.subset_closure ⟨j, hji, rfl⟩)

lemma stab [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (i : b.support) :
    MulAction.stabilizer P.weylGroup (fundamentalWeight P b i) = parabolicSubgroup P b i := by
  apply le_antisymm
  · intro w hw
    obtain ⟨l, rfl⟩ := gen P b w
    exact (key P b i i _ l rfl hw).2
  · unfold parabolicSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    change weylGroup.ofIdx P j.1 • fundamentalWeight P b i = fundamentalWeight P b i
    rw [s_smul, (fw' P b i j).2 hj, zero_smul, sub_zero]

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_13256.main := by
  intro ι M N _ _ _ _ _ P _ _ _ b
  cases nonempty_fintype ι
  refine ⟨fun w i => ⟨fun h => ?_, fun h => ?_⟩, fun w i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have h1 := len_neg P b (w * RootPairing.weylGroup.ofIdx P i.1) i
      (by rw [perm_s]; exact not_not.mpr h)
    rw [mul_assoc, s_sq, mul_one] at h1
    obtain ⟨l, h2, h3⟩ := len_ex P b w
    have h4 := len_le P b (l ++ [i])
    rw [wp_app, h3, List.length_append, h2] at h4
    simp only [List.length_singleton] at h4
    omega
  · by_contra hn
    have := len_neg P b w i hn
    omega
  · rw [← stab]; rfl
  · rw [← stab]; exact ⟨MulAction.orbitEquivQuotientStabilizer _ _⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨g, rfl⟩ ⟨h, hh⟩
    have h1 : (h⁻¹ * g) • OMA.S_arxiv_2312_13256.fundamentalWeight P b i =
        OMA.S_arxiv_2312_13256.fundamentalWeight P b j := by
      rw [mul_smul, inv_smul_eq_iff]; exact hh.symm
    obtain ⟨l, hl⟩ := gen P b (h⁻¹ * g)
    rw [← hl] at h1
    exact hij (key P b i j _ l rfl h1).1
