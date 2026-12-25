import OMAStatements.S_arxiv_2504_03341
import Mathlib

namespace OMA_H_S

open OMA.S_arxiv_2504_03341 RootPairing

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N}

lemma act_eq (g : P.weylGroup) (μ : N) : coweightAct g⁻¹ μ = g.1.toHom.coweightMap μ :=
  (LinearEquiv.symm_apply_eq _).2
    (congrArg (fun e : Aut P => e.toHom.coweightMap μ) (mul_inv_cancel g.1)).symm

lemma pair_act (g : P.weylGroup) (i : ι) (μ : N) :
    P.toLinearMap (P.root i) (coweightAct g⁻¹ μ)
      = P.toLinearMap (P.root (P.weylGroupToPerm g i)) μ := by
  have h := g.1.toHom.weight_coweight_transpose
  have h2 := congrArg (fun f => (f μ) (P.root i)) h
  simp at h2
  have e : g.1.toHom.weightMap (P.root i) = P.root (P.weylGroupToPerm g i) :=
    P.weylGroup_apply_root g i
  rw [e] at h2
  rw [h2, act_eq]

lemma act_one (μ : N) : coweightAct (1 : P.weylGroup) μ = μ :=
  (LinearEquiv.symm_apply_eq _).2 rfl

lemma conj1 (i j : ι) : P.reflectionPerm (P.reflectionPerm i j)
    = P.reflectionPerm i * P.reflectionPerm j * P.reflectionPerm i := by
  ext k
  apply P.root.injective
  simp only [Equiv.Perm.mul_apply, root_reflectionPerm, P.reflection_reflectionPerm]
  rfl

lemma sq1 (i : ι) : P.reflectionPerm i * P.reflectionPerm i = 1 := by ext; simp

lemma perm_neg (g : P.weylGroup) (i : ι) :
    P.weylGroupToPerm g (P.reflectionPerm i i)
      = P.reflectionPerm (P.weylGroupToPerm g i) (P.weylGroupToPerm g i) := by
  apply P.root.injective
  rw [root_reflectionPerm, ← weylGroup_apply_root, root_reflectionPerm, reflection_apply_self,
    reflection_apply_self, smul_neg, weylGroup_apply_root]

lemma pair_neg (i : ι) (μ : N) : P.toLinearMap (P.root (P.reflectionPerm i i)) μ
    = - P.toLinearMap (P.root i) μ := by
  rw [root_reflectionPerm, reflection_apply_self, map_neg, LinearMap.neg_apply]

noncomputable def π {b : P.Base} : List b.support → Equiv.Perm ι
  | [] => 1
  | a :: l => π l * P.reflectionPerm a

variable [P.IsReduced] (b : P.Base)

lemma refl_word (i : ι) :
    ∀ l₀ : List b.support, ∃ l : List b.support, π l = π l₀ * P.reflectionPerm i := by
  refine b.induction_reflect (p := fun i => ∀ l₀ : List b.support,
    ∃ l : List b.support, π l = π l₀ * P.reflectionPerm i) i ?_ ?_ ?_
  · intro i h
    rw [conj1, sq1, one_mul]
    exact h
  · exact fun j hj l₀ => ⟨⟨j, hj⟩ :: l₀, rfl⟩
  · intro k j h hj l₀
    obtain ⟨l, e⟩ := h (⟨j, hj⟩ :: l₀)
    exact ⟨⟨j, hj⟩ :: l, by simp only [π, e, conj1, mul_assoc]⟩

lemma word (g : P.weylGroup) :
    ∀ l₀ : List b.support, ∃ l : List b.support, π l = π l₀ * P.weylGroupToPerm g := by
  obtain ⟨g, hg⟩ := g
  induction hg using weylGroup.induction with
  | mem i => exact refl_word b i
  | one => exact fun l₀ => ⟨l₀, (mul_one _).symm⟩
  | mul x y _ _ ihx ihy =>
    intro l₀
    obtain ⟨l, e⟩ := ihx l₀
    obtain ⟨m, f⟩ := ihy l
    exact ⟨m, by rw [f, e, mul_assoc, ← map_mul]; rfl⟩

lemma del (m : List b.support) (a : ι) (ha : b.IsPos a) (h : ¬ b.IsPos (π m a)) :
    ∃ m' : List b.support, m'.length < m.length ∧ π m' = π m * P.reflectionPerm a := by
  induction m generalizing a with
  | nil => exact absurd ha h
  | cons j m ih =>
    by_cases e : a = j
    · exact ⟨m, by simp, by simp [π, e, mul_assoc, sq1]⟩
    · obtain ⟨m', h1, h2⟩ := ih _ (ha.reflectionPerm j.2 e) h
      exact ⟨j :: m', Nat.succ_lt_succ h1, by simp only [π, h2, conj1, mul_assoc, sq1, mul_one]⟩

lemma triv (g : P.weylGroup) (h : ∀ i, b.IsPos i → b.IsPos (P.weylGroupToPerm g i)) :
    P.weylGroupToPerm g = 1 := by
  obtain ⟨l, e⟩ := word b g []
  simp only [π, one_mul] at e
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  rcases l with _ | ⟨a, m⟩
  · exact e.symm
  have ha := b.isPos_of_mem_support a.2
  obtain ⟨m', h1, h2⟩ := del b m a ha (by
    rw [show π m a = P.weylGroupToPerm g (P.reflectionPerm a a) by rw [← e]; simp [π], perm_neg]
    exact fun c => (Base.IsPos.neg_iff_not b _).1 c (h a ha))
  exact ih _ (by simp at hn; omega) m' (h2.trans e) rfl

lemma mem_pos (i : ι) : i ∈ posRoots b ↔ b.IsPos i := by
  classical
  simp [posRoots]

open Classical in
noncomputable def ab (i : ι) : ι := if b.IsPos i then i else P.reflectionPerm i i

lemma ab_pos (i : ι) : b.IsPos (ab b i) := by
  unfold ab
  split_ifs with h
  exacts [h, (Base.IsPos.neg_iff_not b i).2 h]

lemma ab_ab (σ τ : Equiv.Perm ι) (hτ : ∀ i, τ (P.reflectionPerm i i) = P.reflectionPerm (τ i) (τ i))
    (h : ∀ i, τ (σ i) = i) (i : ι) (hi : b.IsPos i) : ab b (τ (ab b (σ i))) = i := by
  have : ¬ b.IsPos (P.reflectionPerm i i) := fun c => (Base.IsPos.neg_iff_not b i).1 c hi
  by_cases hs : b.IsPos (σ i) <;> simp [ab, hs, hτ, h, hi, this, conj1]

lemma sum_ab (g : P.weylGroup) (F : ι → ℕ) :
    ∑ i ∈ posRoots b, F (ab b (P.weylGroupToPerm g i)) = ∑ i ∈ posRoots b, F i :=
  Finset.sum_nbij' (fun i => ab b (P.weylGroupToPerm g i)) (fun i => ab b (P.weylGroupToPerm g⁻¹ i))
    (fun i _ => (mem_pos b _).2 (ab_pos b _)) (fun i _ => (mem_pos b _).2 (ab_pos b _))
    (fun i hi => ab_ab b _ _ (perm_neg g⁻¹) (by simp) i ((mem_pos b _).1 hi))
    (fun i hi => ab_ab b _ _ (perm_neg g) (by simp) i ((mem_pos b _).1 hi)) fun _ _ => rfl

open Classical in
noncomputable def hh (u : P.weylGroup) (μ : N) (k : ι) : ℤ :=
  if b.IsPos (P.weylGroupToPerm u k) then P.toLinearMap (P.root k) μ
  else P.toLinearMap (P.root k) μ - 1

lemma hh_neg (u : P.weylGroup) (μ : N) (k : ι) :
    hh b u μ (P.reflectionPerm k k) = - hh b u μ k - 1 := by
  have e : b.IsPos (P.reflectionPerm (P.weylGroupToPerm u k) (P.weylGroupToPerm u k))
      ↔ ¬ b.IsPos (P.weylGroupToPerm u k) := Base.IsPos.neg_iff_not b _
  unfold hh
  rw [pair_neg, perm_neg]
  by_cases h : b.IsPos (P.weylGroupToPerm u k)
  · rw [if_pos h, if_neg fun c => e.1 c h]
  · rw [if_neg h, if_pos (e.2 h)]; ring

lemma len_eq (u : P.weylGroup) (μ : N) :
    extLen b (u, μ) = ∑ i ∈ posRoots b, (hh b u μ i).natAbs :=
  Finset.sum_congr rfl fun i _ => by unfold hh; split_ifs <;> rfl

lemma len_mul (u v : P.weylGroup) (μ : N) :
    extLen b (extMul (u, μ) (v, 0))
      = ∑ i ∈ posRoots b, (hh b u μ (P.weylGroupToPerm v i)).natAbs := by
  rw [show extMul (u, μ) (v, 0) = (u * v, coweightAct v⁻¹ μ) by simp [extMul], len_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold hh
  rw [pair_act, map_mul]
  rfl

lemma len_w0 (g : P.weylGroup) (h0 : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm g i))
    (u : P.weylGroup) (μ : N) :
    extLen b (extMul (u, μ) (g, 0)) = ∑ i ∈ posRoots b, (hh b u μ (P.reflectionPerm i i)).natAbs := by
  rw [len_mul, ← sum_ab b g fun i => (hh b u μ (P.reflectionPerm i i)).natAbs]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ab, if_neg (h0 i ((mem_pos b _).1 hi))]
  simp [conj1]

lemma part1 (u : P.weylGroup) (μ : N) :
    inWS b (u, μ) ↔ ∀ i, b.IsPos i → 0 ≤ hh b u μ i := by
  refine ⟨fun hw i hi => ?_, fun h v => ?_⟩
  · have simple : ∀ j ∈ b.support, 0 ≤ hh b u μ j := by
      intro j hj
      by_contra hc
      have hj' := b.isPos_of_mem_support hj
      obtain ⟨s, hs⟩ : ∃ s : P.weylGroup, P.weylGroupToPerm s = P.reflectionPerm j :=
        ⟨⟨_, P.reflection_mem_weylGroup j⟩, rfl⟩
      have h1 := hw s
      rw [len_mul, len_eq, ← sum_ab b s, hs] at h1
      have e1 : ab b (P.reflectionPerm j j) = j := by
        have : ¬ b.IsPos (P.reflectionPerm j j) := fun c => (Base.IsPos.neg_iff_not b j).1 c hj'
        simp [ab, this, conj1]
      refine (Finset.sum_lt_sum (fun i hi => ?_) ⟨j, (mem_pos b _).2 hj', ?_⟩).not_ge h1
      · by_cases e : i = j
        · rw [e, e1, hh_neg]; omega
        · rw [ab, if_pos (((mem_pos b _).1 hi).reflectionPerm hj e)]
      · rw [e1, hh_neg]; omega
    refine hi.induction_on_add simple fun i j k e hih hj => ?_
    have hjh := simple j hj
    have hht := b.height_add (by simp only [← weylGroup_apply_root, e, smul_add] :
      P.root (P.weylGroupToPerm u k) = P.root (P.weylGroupToPerm u i) + P.root (P.weylGroupToPerm u j))
    unfold hh at hih hjh ⊢
    simp only [b.isPos_iff, e, map_add, LinearMap.add_apply] at hih hjh ⊢
    split_ifs at hih hjh ⊢ <;> omega
  · rw [len_mul, len_eq, ← sum_ab b v]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp := h _ (ab_pos b (P.weylGroupToPerm v i))
    rw [ab] at hp ⊢
    split_ifs at hp ⊢
    · exact le_rfl
    · rw [hh_neg] at hp ⊢; omega

end OMA_H_S

open OMA.S_arxiv_2504_03341 in
open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_03341.main := by
  intro ι _ M N _ _ P _ b w₀ h0 h1
  classical
  have hinv : w₀⁻¹ = w₀ := inv_eq_of_mul_eq_one_right h1
  refine ⟨fun w => (part1 b w.1 w.2).trans (forall₂_congr fun i _ => ?_), ?_, fun μ hμ => ?_⟩
  · unfold hh
    split_ifs <;> simp_all
  · rintro ⟨u, ν⟩ hw μ hμ
    rw [part1] at hw
    rw [show extMul (u, ν) (1, μ) = (u, ν + μ) by simp [extMul, act_one], len_w0 b w₀ h0,
      len_w0 b w₀ h0, len_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (mem_pos b _).1 hi
    have a := hw i hi'
    have c := hμ i hi'
    rw [hh_neg, hh_neg]
    unfold hh at a ⊢
    rw [map_add, map_one, Equiv.Perm.one_apply, if_pos hi']
    split_ifs at a ⊢ <;> omega
  have neg : ∀ k, b.IsPos k → P.toLinearMap (P.root k) μ ≤ -1 := fun k hk => by
    have := hμ (P.reflectionPerm _ _) ((RootPairing.Base.IsPos.neg_iff_not b _).2 (h0 k hk))
    rw [← hinv, pair_act, hinv, perm_neg, pair_neg, ← Equiv.Perm.mul_apply, ← map_mul, h1,
      map_one, Equiv.Perm.one_apply] at this
    omega
  have len : ∀ v : P.weylGroup, extLen b (extMul (1, μ) (w₀, 0)) +
      ∑ i ∈ posRoots b, (if b.IsPos (P.weylGroupToPerm v i) then 1 else 0)
        = extLen b (extMul (1, μ) (v, 0)) := by
    intro v
    rw [len_w0 b w₀ h0, len_mul, ← sum_ab b v, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := neg _ (ab_pos b (P.weylGroupToPerm v i))
    rw [ab] at this ⊢
    split_ifs at this ⊢ with hs
    · rw [hh_neg, hh, map_one, Equiv.Perm.one_apply, if_pos hs]; omega
    · simp [conj1]
  have e4 : ∀ v : P.weylGroup, extMul (v, 0) (extMul (w₀, 0) (1, coweightAct w₀ μ))
      = (v * w₀, coweightAct w₀ μ) := fun v => by simp [extMul]
  refine ⟨by simp [extMul, hinv], fun v => ⟨by rw [← len v]; omega, fun h => ?_⟩, fun v => ?_,
    fun v => ?_⟩
  · rw [← len v, add_eq_left] at h
    have hz : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm v i) := fun i hi => by
      simpa using Finset.sum_eq_zero_iff.1 h i ((mem_pos b _).2 hi)
    have t := triv b (w₀ * v) fun i hi => by
      have c := h0 (P.reflectionPerm _ _) ((RootPairing.Base.IsPos.neg_iff_not b _).2 (hz i hi))
      rw [perm_neg] at c
      rw [map_mul, Equiv.Perm.mul_apply]
      by_contra d
      exact c ((RootPairing.Base.IsPos.neg_iff_not b _).2 d)
    rw [← one_mul v, ← h1, mul_assoc, map_mul, t, mul_one]
  · rw [e4, show extMul (w₀, 0) (1, coweightAct w₀ μ) = (w₀, coweightAct w₀ μ) by simp [extMul],
      len_eq, len_eq]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := (mem_pos b _).1 hi
    have := hμ i hi'
    unfold hh
    rw [if_neg (h0 i hi')]
    split_ifs <;> omega
  · rw [e4, part1]
    intro i hi
    have := hμ i hi
    unfold hh
    split_ifs <;> omega
