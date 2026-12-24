import OMAStatements.S_arxiv_2504_03341
import Mathlib

open OMA.S_arxiv_2504_03341

namespace OMA_H_S

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N}

lemma act_eq (g : P.weylGroup) (μ : N) : coweightAct g⁻¹ μ = g.1.toHom.coweightMap μ := by
  change (RootPairing.Equiv.coweightEquiv P P (g⁻¹).1).symm μ = g.1.toHom.coweightMap μ
  rw [LinearEquiv.symm_apply_eq]
  have h : g.1 * (g⁻¹).1 = 1 := by
    change g.1 * (g.1)⁻¹ = 1
    exact mul_inv_cancel _
  have h2 := congrArg (fun e : RootPairing.Aut P => e.toHom.coweightMap μ) h
  exact h2.symm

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

lemma act_one (μ : N) : coweightAct (1 : P.weylGroup) μ = μ := by
  have := act_eq (1 : P.weylGroup) μ
  rw [inv_one] at this
  rw [this]
  rfl

noncomputable def π (P : RootPairing ι ℤ M N) (l : List ι) : Equiv.Perm ι :=
  (l.map P.reflectionPerm).prod

lemma π_cons (a : ι) (l : List ι) : π P (a :: l) = P.reflectionPerm a * π P l := by
  simp [π]

lemma π_app (l m : List ι) : π P (l ++ m) = π P l * π P m := by
  simp [π]

lemma conj1 (i j : ι) : P.reflectionPerm (P.reflectionPerm i j)
    = P.reflectionPerm i * P.reflectionPerm j * P.reflectionPerm i := by
  ext k
  apply P.root.injective
  simp only [Equiv.Perm.mul_apply, RootPairing.root_reflectionPerm, P.reflection_reflectionPerm]
  rfl

lemma sq1 (i : ι) : P.reflectionPerm i * P.reflectionPerm i = 1 := by
  ext k
  exact P.reflectionPerm_involutive i k

lemma conj (m : List ι) (i : ι) : P.reflectionPerm (π P m i)
    = π P m * P.reflectionPerm i * (π P m)⁻¹ := by
  induction m with
  | nil => simp [π]
  | cons a m ih =>
    rw [π_cons, Equiv.Perm.mul_apply, conj1, ih, mul_inv_rev]
    have : (P.reflectionPerm a)⁻¹ = P.reflectionPerm a := inv_eq_of_mul_eq_one_right (sq1 a)
    rw [this]
    simp only [mul_assoc]

variable [P.IsReduced] (b : P.Base)

lemma find (m : List ι) (hm : ∀ x ∈ m, x ∈ b.support) (a : ι) (ha : b.IsPos a)
    (h : ¬ b.IsPos (π P m a)) :
    ∃ pre j suf, m = pre ++ j :: suf ∧ π P suf a = j := by
  induction m with
  | nil => exact absurd ha (by simpa [π] using h)
  | cons j m ih =>
    by_cases hp : b.IsPos (π P m a)
    · refine ⟨[], j, m, rfl, ?_⟩
      by_contra hne
      apply h
      rw [π_cons]
      exact hp.reflectionPerm (hm j (by simp)) hne
    · obtain ⟨pre, k, suf, e, hk⟩ := ih (fun x hx => hm x (by simp [hx])) hp
      exact ⟨j :: pre, k, suf, by simp [e], hk⟩

lemma trivial_of_pos (n : ℕ) : ∀ l : List ι, l.length = n → (∀ x ∈ l, x ∈ b.support) →
    (∀ i, b.IsPos i → b.IsPos (π P l i)) → π P l = 1 := by
  letI := P.indexNeg
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl hpos
    rcases List.eq_nil_or_concat l with rfl | ⟨m, a, rfl⟩
    · simp [π]
    rw [List.concat_eq_append] at *
    have ha : a ∈ b.support := hl a (by simp)
    have hapos : b.IsPos a := by
      rw [b.isPos_iff, b.height_one_of_mem_support ha]; norm_num
    have hm : ∀ x ∈ m, x ∈ b.support := fun x hx => hl x (by simp [hx])
    have hneg : ¬ b.IsPos (π P m a) := by
      intro hc
      have h1 := hpos a hapos
      have e : π P (m ++ [a]) a = P.reflectionPerm (π P m a) (π P m a) := by
        rw [conj]
        simp [π_app, π]
      rw [e] at h1
      exact (RootPairing.Base.IsPos.neg_iff_not b (π P m a)).1 h1 hc
    obtain ⟨pre, j, suf, e, hj⟩ := find b m hm a hapos hneg
    have key : π P (m ++ [a]) = π P (pre ++ suf) := by
      have hc := conj (P := P) suf a
      rw [hj] at hc
      rw [e, π_app, π_app, π_app, π_cons, hc]
      have : π P [a] = P.reflectionPerm a := by simp [π]
      rw [this]
      simp only [mul_assoc, inv_mul_cancel_left, sq1, mul_one]
    rw [key]
    refine ih (pre ++ suf).length ?_ _ rfl ?_ ?_
    · rw [← hn, e]; simp
    · intro x hx
      apply hm
      rw [e]
      rcases List.mem_append.1 hx with h | h <;> simp [h]
    · intro i hi
      rw [← key]; exact hpos i hi

lemma refl_word (i : ι) : ∃ l : List ι, (∀ x ∈ l, x ∈ b.support) ∧ π P l = P.reflectionPerm i := by
  letI := P.indexNeg
  have pos : ∀ i, b.IsPos i →
      ∃ l : List ι, (∀ x ∈ l, x ∈ b.support) ∧ π P l = P.reflectionPerm i := by
    intro i hi
    refine RootPairing.Base.IsPos.induction_on_reflect (b := b) (i := i) hi
      (p := fun i => ∃ l : List ι, (∀ x ∈ l, x ∈ b.support) ∧ π P l = P.reflectionPerm i) ?_ ?_
    · intro j hj
      exact ⟨[j], by simpa using hj, by simp [π]⟩
    · rintro k j ⟨l, hl, e⟩ hj
      refine ⟨j :: (l ++ [j]), ?_, ?_⟩
      · intro x hx
        simp at hx
        rcases hx with rfl | h | rfl
        exacts [hj, hl x h, hj]
      · rw [π_cons, π_app, e, conj1]
        simp [π, mul_assoc]
  rcases RootPairing.Base.IsPos.or_neg b i with h | h
  · exact pos i h
  · obtain ⟨l, hl, e⟩ := pos _ h
    refine ⟨l, hl, e.trans ?_⟩
    change P.reflectionPerm (P.reflectionPerm i i) = _
    rw [conj1, sq1, one_mul]

lemma word (g : P.weylGroup) :
    ∃ l : List ι, (∀ x ∈ l, x ∈ b.support) ∧ π P l = P.weylGroupToPerm g := by
  obtain ⟨g, hg⟩ := g
  induction hg using RootPairing.weylGroup.induction with
  | mem i =>
    obtain ⟨l, hl, e⟩ := refl_word b i
    refine ⟨l, hl, e.trans ?_⟩
    ext k
    apply P.root.injective
    rw [← P.weylGroup_apply_root]
    simp [RootPairing.root_reflectionPerm]
  | one => exact ⟨[], by simp, by
      change 1 = P.weylGroupToPerm 1
      rw [map_one]⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨l, hl, e⟩ := ihx
    obtain ⟨m, hm, f⟩ := ihy
    refine ⟨l ++ m, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.1 hz with h | h
      exacts [hl z h, hm z h]
    · rw [π_app, e, f, ← map_mul]
      rfl

lemma triv (g : P.weylGroup) (h : ∀ i, b.IsPos i → b.IsPos (P.weylGroupToPerm g i)) :
    P.weylGroupToPerm g = 1 := by
  obtain ⟨l, hl, e⟩ := word b g
  rw [← e] at h ⊢
  exact trivial_of_pos b _ l rfl hl h

include b in
lemma perm_neg (g : P.weylGroup) (i : ι) :
    P.weylGroupToPerm g (P.reflectionPerm i i)
      = P.reflectionPerm (P.weylGroupToPerm g i) (P.weylGroupToPerm g i) := by
  obtain ⟨l, _, e⟩ := word b g
  rw [← e, conj]
  simp

lemma pair_neg (i : ι) (μ : N) : P.toLinearMap (P.root (P.reflectionPerm i i)) μ
    = - P.toLinearMap (P.root i) μ := by
  have : P.root (P.reflectionPerm i i) = - P.root i := by
    simp [RootPairing.root_reflectionPerm]
  rw [this, map_neg, LinearMap.neg_apply]

lemma mem_pos (i : ι) : i ∈ posRoots b ↔ b.IsPos i := by
  classical
  simp [posRoots]

open Classical in
noncomputable def ab (i : ι) : ι := if b.IsPos i then i else P.reflectionPerm i i

lemma ab_pos (i : ι) : b.IsPos (ab b i) := by
  letI := P.indexNeg
  unfold ab
  split_ifs with h
  · exact h
  · exact (RootPairing.Base.IsPos.neg_iff_not b i).2 h

lemma ab_ab (σ τ : Equiv.Perm ι) (hτ : ∀ i, τ (P.reflectionPerm i i) = P.reflectionPerm (τ i) (τ i))
    (h : ∀ i, τ (σ i) = i) (i : ι) (hi : b.IsPos i) : ab b (τ (ab b (σ i))) = i := by
  letI := P.indexNeg
  by_cases hs : b.IsPos (σ i)
  · have : ab b (σ i) = σ i := by simp [ab, hs]
    rw [this, h]; simp [ab, hi]
  · have : ab b (σ i) = P.reflectionPerm (σ i) (σ i) := by simp [ab, hs]
    rw [this, hτ, h]
    have hn : ¬ b.IsPos (P.reflectionPerm i i) := fun c =>
      (RootPairing.Base.IsPos.neg_iff_not b i).1 c hi
    unfold ab
    rw [if_neg hn]
    exact neg_neg i

lemma sum_ab (g : P.weylGroup) (F : ι → ℕ) :
    ∑ i ∈ posRoots b, F (ab b (P.weylGroupToPerm g i)) = ∑ i ∈ posRoots b, F i := by
  refine Finset.sum_bij' (fun i _ => ab b (P.weylGroupToPerm g i))
    (fun i _ => ab b (P.weylGroupToPerm g⁻¹ i)) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact (mem_pos b _).2 (ab_pos b _)
  · intro i _; exact (mem_pos b _).2 (ab_pos b _)
  · intro i hi
    refine ab_ab b _ _ (perm_neg b g⁻¹) (fun k => ?_) i ((mem_pos b _).1 hi)
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  · intro i hi
    refine ab_ab b _ _ (perm_neg b g) (fun k => ?_) i ((mem_pos b _).1 hi)
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  · intro i _; rfl

open Classical in
noncomputable def hh (u : P.weylGroup) (μ : N) (k : ι) : ℤ :=
  if b.IsPos (P.weylGroupToPerm u k) then P.toLinearMap (P.root k) μ
  else P.toLinearMap (P.root k) μ - 1

lemma hh_neg (u : P.weylGroup) (μ : N) (k : ι) :
    hh b u μ (P.reflectionPerm k k) = - hh b u μ k - 1 := by
  letI := P.indexNeg
  have e : b.IsPos (P.weylGroupToPerm u (P.reflectionPerm k k))
      ↔ ¬ b.IsPos (P.weylGroupToPerm u k) := by
    rw [perm_neg b]
    exact RootPairing.Base.IsPos.neg_iff_not b _
  unfold hh
  rw [pair_neg]
  by_cases h : b.IsPos (P.weylGroupToPerm u k)
  · rw [if_pos h, if_neg (fun c => e.1 c h)]
  · rw [if_neg h, if_pos (e.2 h)]; ring

lemma len_eq (u : P.weylGroup) (μ : N) :
    extLen b (u, μ) = ∑ i ∈ posRoots b, (hh b u μ i).natAbs := by
  unfold extLen hh
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> rfl

lemma len_mul (u v : P.weylGroup) (μ : N) :
    extLen b (extMul (u, μ) (v, 0))
      = ∑ i ∈ posRoots b, (hh b u μ (P.weylGroupToPerm v i)).natAbs := by
  have e : extMul (u, μ) (v, 0) = (u * v, coweightAct v⁻¹ μ) := by
    simp [extMul]
  rw [e, len_eq]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : P.weylGroupToPerm (u * v) i = P.weylGroupToPerm u (P.weylGroupToPerm v i) := by
    rw [map_mul]; rfl
  unfold hh
  rw [this, pair_act]

lemma part1 (u : P.weylGroup) (μ : N) :
    inWS b (u, μ) ↔ ∀ i, b.IsPos i → 0 ≤ hh b u μ i := by
  letI := P.indexNeg
  constructor
  · intro hw
    have simple : ∀ j ∈ b.support, 0 ≤ hh b u μ j := by
      intro j hj
      by_contra hc
      push Not at hc
      let s : P.weylGroup := ⟨RootPairing.Equiv.reflection P j, P.reflection_mem_weylGroup j⟩
      have hs : P.weylGroupToPerm s = P.reflectionPerm j := by
        ext k
        apply P.root.injective
        rw [← P.weylGroup_apply_root]
        simp [RootPairing.root_reflectionPerm]
        rfl
      have h1 := hw s
      rw [len_mul, len_eq, hs] at h1
      have hjp : b.IsPos j := by
        rw [b.isPos_iff, b.height_one_of_mem_support hj]; norm_num
      have hjm : j ∈ posRoots b := (mem_pos b _).2 hjp
      classical
      rw [← Finset.add_sum_erase _ _ hjm, ← Finset.add_sum_erase _ _ hjm] at h1
      have hmap : ∀ i ∈ (posRoots b).erase j, P.reflectionPerm j i ∈ (posRoots b).erase j := by
        intro i hi
        rw [Finset.mem_erase, mem_pos] at hi ⊢
        refine ⟨fun c => ?_, hi.2.reflectionPerm hj hi.1⟩
        have : i = P.reflectionPerm j j := by
          have := congrArg (P.reflectionPerm j) c
          rwa [P.reflectionPerm_involutive j i] at this
        have h2 := hi.2
        rw [this] at h2
        exact (RootPairing.Base.IsPos.neg_iff_not b j).1 h2 hjp
      have e : ∑ i ∈ (posRoots b).erase j, (hh b u μ (P.reflectionPerm j i)).natAbs
          = ∑ i ∈ (posRoots b).erase j, (hh b u μ i).natAbs :=
        Finset.sum_bij' (fun i _ => P.reflectionPerm j i) (fun i _ => P.reflectionPerm j i)
          hmap hmap (fun i _ => P.reflectionPerm_involutive j i)
          (fun i _ => P.reflectionPerm_involutive j i) (fun i _ => rfl)
      rw [e, hh_neg] at h1
      omega
    intro i hi
    have : b.IsPos i ∧ 0 ≤ hh b u μ i := by
      refine RootPairing.Base.IsPos.induction_on_add (b := b) (i := i) hi
        (p := fun i => b.IsPos i ∧ 0 ≤ hh b u μ i) ?_ ?_
      · intro j hj
        refine ⟨?_, simple j hj⟩
        rw [b.isPos_iff, b.height_one_of_mem_support hj]; norm_num
      · rintro i j k e ⟨hip, hih⟩ hj
        have hjp : b.IsPos j := by
          rw [b.isPos_iff, b.height_one_of_mem_support hj]; norm_num
        have hjh := simple j hj
        have hkp : b.IsPos k := by
          rw [b.isPos_iff] at hip hjp ⊢
          rw [b.height_add e]; omega
        refine ⟨hkp, ?_⟩
        have eu : P.root (P.weylGroupToPerm u k)
            = P.root (P.weylGroupToPerm u i) + P.root (P.weylGroupToPerm u j) := by
          have a : ∀ x, u.1.toHom.weightMap (P.root x) = P.root (P.weylGroupToPerm u x) :=
            fun x => P.weylGroup_apply_root u x
          rw [← a, ← a, ← a, e, map_add]
        have hht := b.height_add eu
        have ek : P.toLinearMap (P.root k) μ
            = P.toLinearMap (P.root i) μ + P.toLinearMap (P.root j) μ := by
          rw [e, map_add, LinearMap.add_apply]
        unfold hh at hih hjh ⊢
        simp only [b.isPos_iff] at hih hjh ⊢
        rw [ek, hht]
        split_ifs at hih hjh ⊢ <;> omega
    exact this.2
  · intro h v
    rw [len_mul, len_eq, ← sum_ab b v (fun k => (hh b u μ k).natAbs)]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hp := h _ (ab_pos b (P.weylGroupToPerm v i))
    by_cases hs : b.IsPos (P.weylGroupToPerm v i)
    · have : ab b (P.weylGroupToPerm v i) = P.weylGroupToPerm v i := by unfold ab; exact if_pos hs
      rw [this]
    · have : ab b (P.weylGroupToPerm v i)
          = P.reflectionPerm (P.weylGroupToPerm v i) (P.weylGroupToPerm v i) := by unfold ab; exact if_neg hs
      rw [this] at hp ⊢
      rw [hh_neg] at hp ⊢
      omega

lemma cond (u : P.weylGroup) (μ : N) :
    inWS b (u, μ) ↔ ∀ i : ι, b.IsPos i →
      (b.IsPos (P.weylGroupToPerm u i) → 0 ≤ P.toLinearMap (P.root i) μ) ∧
      (¬ b.IsPos (P.weylGroupToPerm u i) → 1 ≤ P.toLinearMap (P.root i) μ) := by
  rw [part1]
  refine forall_congr' (fun i => imp_congr_right (fun _ => ?_))
  unfold hh
  by_cases h : b.IsPos (P.weylGroupToPerm u i)
  · rw [if_pos h]; exact ⟨fun a => ⟨fun _ => a, fun c => absurd h c⟩, fun a => a.1 h⟩
  · rw [if_neg h]; exact ⟨fun a => ⟨fun c => absurd c h, fun _ => by omega⟩, fun a => by have := a.2 h; omega⟩

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_03341.main := by
  intro ι _ M N _ _ P _ b w₀ h0 h1
  letI := P.indexNeg
  have hinv : w₀⁻¹ = w₀ := inv_eq_of_mul_eq_one_right h1
  have hw0 : ∀ i, b.IsPos i → ab b (P.weylGroupToPerm w₀ i)
      = P.reflectionPerm (P.weylGroupToPerm w₀ i) (P.weylGroupToPerm w₀ i) := by
    intro i hi
    unfold ab; exact if_neg (h0 i hi)
  have e1 : ∀ μ : N, extMul (P := P) (1, μ) (w₀, 0) = (w₀, coweightAct w₀⁻¹ μ) := by
    intro μ; simp [extMul]
  refine ⟨fun w => OMA_H_S.cond b w.1 w.2, ?_, ?_⟩
  · rintro ⟨u, ν⟩ hw μ hμ
    rw [part1] at hw
    have e2 : extMul (P := P) (u, ν) (1, μ) = (u, ν + μ) := by
      simp [extMul, act_one]
    rw [e2, len_mul, len_mul, len_eq, ← sum_ab b w₀ (fun k => (hh b u ν k).natAbs),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := (mem_pos b _).1 hi
    have hk := ab_pos b (P.weylGroupToPerm w₀ i)
    rw [hw0 i hi'] at hk ⊢
    generalize hg : P.weylGroupToPerm w₀ i = x at hk ⊢
    have ex : x = P.reflectionPerm (P.reflectionPerm x x) (P.reflectionPerm x x) := (neg_neg x).symm
    generalize hy : P.reflectionPerm x x = y at hk ex ⊢
    subst ex
    have a := hw y hk
    have c := hμ y hk
    have d : hh b u (ν + μ) y = hh b u ν y + P.toLinearMap (P.root y) μ := by
      unfold hh
      rw [map_add]
      split_ifs <;> ring
    have f : hh b 1 μ y = P.toLinearMap (P.root y) μ := by
      unfold hh
      rw [map_one]
      exact if_pos hk
    rw [hh_neg, hh_neg, d, f]
    omega
  · intro μ hμ
    have neg : ∀ k, b.IsPos k → P.toLinearMap (P.root k) μ ≤ -1 := by
      intro k hk
      have hx := ab_pos b (P.weylGroupToPerm w₀ k)
      rw [hw0 k hk] at hx
      have := hμ _ hx
      rw [← hinv, pair_act, hinv, perm_neg b, pair_neg] at this
      have inv : P.weylGroupToPerm w₀ (P.weylGroupToPerm w₀ k) = k := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, h1, map_one]; rfl
      rw [inv] at this
      omega
    have len : ∀ v : P.weylGroup, extLen b (extMul (1, μ) (v, 0))
        = (∑ i ∈ posRoots b, (- P.toLinearMap (P.root i) μ - 1).natAbs)
          + ∑ i ∈ posRoots b, (open Classical in
              if b.IsPos (P.weylGroupToPerm v i) then 1 else 0) := by
      intro v
      rw [len_mul, ← sum_ab b v (fun k => (- P.toLinearMap (P.root k) μ - 1).natAbs),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hk := ab_pos b (P.weylGroupToPerm v i)
      have n := neg _ hk
      have f : ∀ y, b.IsPos y → hh b 1 μ y = P.toLinearMap (P.root y) μ := by
        intro y hy
        unfold hh
        rw [map_one]
        exact if_pos hy
      by_cases hs : b.IsPos (P.weylGroupToPerm v i)
      · have a : ab b (P.weylGroupToPerm v i) = P.weylGroupToPerm v i := by unfold ab; exact if_pos hs
        rw [a] at n ⊢
        rw [if_pos hs, f _ hs]
        omega
      · have a : ab b (P.weylGroupToPerm v i)
            = P.reflectionPerm (P.weylGroupToPerm v i) (P.weylGroupToPerm v i) := by unfold ab; exact if_neg hs
        rw [a] at n hk ⊢
        rw [if_neg hs]
        have c := f _ hk
        rw [hh_neg] at c
        rw [pair_neg] at n ⊢
        rw [pair_neg] at c
        omega
    have zero : ∑ i ∈ posRoots b, (open Classical in
        if b.IsPos (P.weylGroupToPerm w₀ i) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      exact if_neg (h0 i ((mem_pos b _).1 hi))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1, hinv]
      simp [extMul]
    · intro v
      rw [len, len, zero]
      refine ⟨by omega, fun h => ?_⟩
      have hz : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm v i) := by
        intro i hi c
        have := (Finset.sum_eq_zero_iff.1 (Nat.add_left_cancel h)) i ((mem_pos b _).2 hi)
        rw [if_pos c] at this
        exact one_ne_zero this
      have t : P.weylGroupToPerm (w₀ * v) = 1 := by
        refine triv b _ (fun i hi => ?_)
        have a := ab_pos b (P.weylGroupToPerm v i)
        have a' : ab b (P.weylGroupToPerm v i)
            = P.reflectionPerm (P.weylGroupToPerm v i) (P.weylGroupToPerm v i) := by
          unfold ab; exact if_neg (hz i hi)
        rw [a'] at a
        have c := h0 _ a
        rw [perm_neg b] at c
        rw [map_mul, Equiv.Perm.mul_apply]
        by_contra d
        exact c ((RootPairing.Base.IsPos.neg_iff_not b _).2 d)
      have : v = w₀⁻¹ * (w₀ * v) := by group
      rw [this, map_mul, t, mul_one, hinv]
    · intro v
      have e3 : extMul (P := P) (w₀, 0) (1, coweightAct w₀ μ) = (w₀, coweightAct w₀ μ) := by
        simp [extMul]
      have e4 : extMul (P := P) (v, 0) (w₀, coweightAct w₀ μ) = (v * w₀, coweightAct w₀ μ) := by
        simp [extMul]
      rw [e3, e4, len_eq, len_eq]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' := (mem_pos b _).1 hi
      have c := hμ i hi'
      unfold hh
      rw [if_neg (h0 i hi')]
      split_ifs <;> omega
    · intro v
      have e3 : extMul (P := P) (w₀, 0) (1, coweightAct w₀ μ) = (w₀, coweightAct w₀ μ) := by
        simp [extMul]
      have e4 : extMul (P := P) (v, 0) (w₀, coweightAct w₀ μ) = (v * w₀, coweightAct w₀ μ) := by
        simp [extMul]
      rw [e3, e4, OMA_H_S.cond]
      intro i hi
      have c := hμ i hi
      exact ⟨fun _ => by omega, fun _ => c⟩
