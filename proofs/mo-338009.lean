import OMAStatements.S_mo_338009
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group

open OMA.S_mo_338009
open RootPairing

namespace OMA

section

variable {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

private lemma reflection_sq (i : ι) : weylGroup.ofIdx P i * weylGroup.ofIdx P i = 1 := by
  apply Subtype.ext
  change RootPairing.Equiv.reflection P i * RootPairing.Equiv.reflection P i = 1
  nth_rw 1 [← RootPairing.Equiv.reflection_inv P i]
  exact inv_mul_cancel _

private lemma reflection_neg (i : ι) :
    weylGroup.ofIdx P (P.reflectionPerm i i) = weylGroup.ofIdx P i := by
  let := P.indexNeg
  change weylGroup.ofIdx P (-i) = weylGroup.ofIdx P i
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective
  change (RootPairing.Equiv.weightHom P) (RootPairing.Equiv.reflection P (-i)) =
    (RootPairing.Equiv.weightHom P) (RootPairing.Equiv.reflection P i)
  simp only [RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.reflection_weightEquiv]
  ext x
  simp [RootPairing.reflection_apply, two_smul]

private lemma reflection_conjugate_mul (i j : ι) :
    weylGroup.ofIdx P j * weylGroup.ofIdx P i =
      weylGroup.ofIdx P (P.reflectionPerm j i) * weylGroup.ofIdx P j := by
  have hc : weylGroup.ofIdx P (P.reflectionPerm j i) =
      weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j := by
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective
    change (RootPairing.Equiv.weightHom P) (RootPairing.Equiv.reflection P _) =
      (RootPairing.Equiv.weightHom P) (RootPairing.Equiv.reflection P j *
        RootPairing.Equiv.reflection P i * RootPairing.Equiv.reflection P j)
    simpa only [map_mul, RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.reflection_weightEquiv]
      using P.reflection_reflectionPerm (i := i) (j := j)
  rw [hc, mul_assoc (weylGroup.ofIdx P j * weylGroup.ofIdx P i), reflection_sq, mul_one]

private lemma perm_mul (u v : P.weylGroup) (i : ι) :
    P.weylGroupToPerm (u * v) i = P.weylGroupToPerm u (P.weylGroupToPerm v i) := rfl

private lemma perm_neg (u : P.weylGroup) (i : ι) :
    P.weylGroupToPerm u (P.reflectionPerm i i) =
      P.reflectionPerm (P.weylGroupToPerm u i) (P.weylGroupToPerm u i) := by
  let := P.indexNeg
  change P.weylGroupToPerm u (-i) = -(P.weylGroupToPerm u i)
  apply P.root.injective
  have h (j : ι) : P.root (-j) = -P.root j := P.root_eq_neg_iff.mpr rfl
  rw [← P.weylGroup_apply_root, h, smul_neg, P.weylGroup_apply_root, h]

variable (b : P.Base)

private noncomputable def word (l : List b.support) : P.weylGroup :=
  (l.map fun j => weylGroup.ofIdx P j.val).prod

private lemma word_cons (j : b.support) (l : List b.support) :
    word P b (j :: l) = weylGroup.ofIdx P j.val * word P b l := rfl

private lemma word_append (l m : List b.support) :
    word P b (l ++ m) = word P b l * word P b m := by
  simp [word]

private lemma exists_word [Finite ι] [P.IsReduced] (w : P.weylGroup) : ∃ l, word P b l = w := by
  have refl (i : ι) : ∃ l, word P b l = weylGroup.ofIdx P i := by
    induction i using b.induction_reflect with
    | h₀ i hi => rwa [reflection_neg]
    | h₁ i hi => exact ⟨[⟨i, hi⟩], by simp [word]⟩
    | h₂ i j hi hj =>
      obtain ⟨l, hl⟩ := hi
      refine ⟨⟨j, hj⟩ :: (l ++ [⟨j, hj⟩]), ?_⟩
      rw [word_cons, word_append, hl,
        show word P b [⟨j, hj⟩] = weylGroup.ofIdx P j by simp [word]]
      rw [← mul_assoc, reflection_conjugate_mul P i j, mul_assoc, reflection_sq, mul_one]
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction with
  | mem i => exact refl i
  | one => exact ⟨[], rfl⟩
  | mul u v hu hv ihu ihv =>
    obtain ⟨l, hl⟩ := ihu
    obtain ⟨m, hm⟩ := ihv
    exact ⟨l ++ m, by rw [word_append, hl, hm]; rfl⟩

private lemma word_mul_reflection (l : List b.support) (i : ι) :
    word P b l * weylGroup.ofIdx P i =
      weylGroup.ofIdx P (P.weylGroupToPerm (word P b l) i) * word P b l := by
  induction l with
  | nil => simp [word]
  | cons j l ih =>
    rw [word_cons, mul_assoc, ih, ← mul_assoc, reflection_conjugate_mul P _ j.val,
      mul_assoc, perm_mul]
    rfl

/-- If a word sends a positive root to a negative root, multiplying by its
reflection deletes a letter. -/
private lemma word_delete [Finite ι] [P.IsReduced] (l : List b.support) (i : ι) (hi : b.IsPos i)
    (hn : ¬ b.IsPos (P.weylGroupToPerm (word P b l) i)) :
    ∃ m, m.length < l.length ∧ word P b m = word P b l * weylGroup.ofIdx P i := by
  induction l with
  | nil => exact False.elim (hn hi)
  | cons j l ih =>
    by_cases h : b.IsPos (P.weylGroupToPerm (word P b l) i)
    · have he : P.weylGroupToPerm (word P b l) i = j.val := by
        by_contra hne
        exact hn (RootPairing.Base.IsPos.reflectionPerm h j.property hne)
      refine ⟨l, by simp, ?_⟩
      rw [word_cons, mul_assoc, word_mul_reflection P b l i, he, ← mul_assoc,
        reflection_sq, one_mul]
    · obtain ⟨m, hml, hm⟩ := ih h
      exact ⟨j :: m, by simpa, by rw [word_cons, hm, word_cons, mul_assoc]⟩

private lemma eq_one_of_preserves_positive [Finite ι] [P.IsReduced] (w : P.weylGroup)
    (hw : ∀ i, b.IsPos i → b.IsPos (P.weylGroupToPerm w i)) : w = 1 := by
  classical
  have hex : ∃ n, ∃ l : List b.support, l.length = n ∧ word P b l = w := by
    obtain ⟨l, hl⟩ := exists_word P b w
    exact ⟨l.length, l, rfl, hl⟩
  obtain ⟨l, hlen, hl⟩ := Nat.find_spec hex
  cases l using List.reverseRecOn with
  | nil => exact hl.symm
  | append_singleton l j =>
    have hword : word P b l * weylGroup.ofIdx P j.val = w := by
      simpa [word_append, word] using hl
    have hpos := hw j.val (b.isPos_of_mem_support j.property)
    rw [← hword, perm_mul] at hpos
    change b.IsPos (P.weylGroupToPerm (word P b l) (P.reflectionPerm j.val j.val)) at hpos
    rw [perm_neg] at hpos
    have hneg : ¬ b.IsPos (P.weylGroupToPerm (word P b l) j.val) :=
      (RootPairing.Base.IsPos.neg_iff_not b _).mp hpos
    obtain ⟨m, hml, hm⟩ := word_delete P b l j.val (b.isPos_of_mem_support j.property) hneg
    have hmin := Nat.find_min' hex ⟨m, rfl, hm.trans hword⟩
    simp at hlen
    omega

private lemma root_sum_lift (i : ι) (c : ι → ℤ)
    (hc : P.root i = ∑ j ∈ b.support, c j • P.root j) :
    P.rootSpanMem ℤ i = ∑ j ∈ b.support, c j • P.rootSpanMem ℤ j := by
  apply Subtype.ext
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using hc

private lemma positive_eval (f : P.rootSpan ℤ →ₗ[ℤ] ℤ)
    (hf : ∀ j ∈ b.support, 0 < f (P.rootSpanMem ℤ j)) {i : ι} (hi : b.IsPos i) :
    0 < f (P.rootSpanMem ℤ i) := by
  obtain ⟨c, -, hsign, hc⟩ := b.exists_root_eq_sum_int i
  have hsum : 0 < ∑ j ∈ b.support, c j := by
    simpa only [b.isPos_iff, b.height_eq_sum hc] using hi
  have hex : ∃ j ∈ b.support, 0 < c j := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos h)) hsum
  obtain ⟨j, hj, hjc⟩ := hex
  have hnonneg : ∀ k, 0 ≤ c k := by
    rcases hsign with h | h
    · exact h.le
    · exact False.elim ((not_lt_of_ge (h.le j)) hjc)
  rw [root_sum_lift P b i c hc, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact Finset.sum_pos' (fun k hk => mul_nonneg (hnonneg k) (hf k hk).le)
    ⟨j, hj, mul_pos hjc (hf j hj)⟩

private noncomputable def rootSpanAction (w : P.weylGroup) : P.rootSpan ℤ →ₗ[ℤ] P.rootSpan ℤ :=
  let map := (RootPairing.Equiv.weightHom P w.val).toLinearMap.comp (P.rootSpan ℤ).subtype
  map.codRestrict (P.rootSpan ℤ) (by
    rintro ⟨x, hx⟩
    change w • x ∈ P.rootSpan ℤ
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [P.weylGroup_apply_root]
      exact (P.rootSpanMem ℤ _).property
    | zero => simp
    | add x y _ _ hx hy => simpa only [smul_add] using (P.rootSpan ℤ).add_mem hx hy
    | smul t x _ hx => simpa only [smul_comm w t x] using (P.rootSpan ℤ).smul_mem t hx)

private lemma rootSpanAction_root (w : P.weylGroup) (i : ι) :
    rootSpanAction P w (P.rootSpanMem ℤ i) = P.rootSpanMem ℤ (P.weylGroupToPerm w i) :=
  Subtype.ext (P.weylGroup_apply_root w i)

private lemma eval_neg (f : P.rootSpan ℤ →ₗ[ℤ] ℤ) (i : ι) :
    f (P.rootSpanMem ℤ (P.reflectionPerm i i)) = -f (P.rootSpanMem ℤ i) := by
  have h : P.rootSpanMem ℤ (P.reflectionPerm i i) = -P.rootSpanMem ℤ i :=
    Subtype.ext (P.root_eq_neg_iff.mpr rfl)
  rw [h, map_neg]

/-- Every functional nonzero on the roots has a Weyl translate positive on the simple roots. -/
private lemma exists_positive_translate [Finite ι] [P.IsReduced]
    (f : P.rootSpan ℤ →ₗ[ℤ] ℤ) (hf : ∀ i, f (P.rootSpanMem ℤ i) ≠ 0) :
    ∃ g : P.weylGroup, ∀ j ∈ b.support, 0 < f (P.rootSpanMem ℤ (P.weylGroupToPerm g j)) := by
  classical
  let := Fintype.ofFinite ι
  let A := Finset.univ.filter b.IsPos
  let B : Finset (_root_.Equiv.Perm ι) :=
    Finset.univ.filter (fun q => q ∈ Set.range P.weylGroupToPerm)
  let score (q : _root_.Equiv.Perm ι) := ∑ i ∈ A, f (P.rootSpanMem ℤ (q i))
  have hB : B.Nonempty :=
    ⟨P.weylGroupToPerm 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, rfl⟩⟩⟩
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image B score hB
  obtain ⟨g, rfl⟩ : q ∈ Set.range P.weylGroupToPerm := (Finset.mem_filter.mp hq).2
  refine ⟨g, fun j hj => ?_⟩
  have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isPos_of_mem_support hj⟩
  let u := g * weylGroup.ofIdx P j
  have hmax' := hmax (P.weylGroupToPerm u)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩)
  let value (w : P.weylGroup) (i : ι) := f (P.rootSpanMem ℤ (P.weylGroupToPerm w i))
  have hflip : value u j = -value g j := by
    change f (P.rootSpanMem ℤ (P.weylGroupToPerm g (P.reflectionPerm j j))) = -value g j
    rw [perm_neg, eval_neg]
  have hperm (i : ι) (hi : i ∈ A.erase j) : P.reflectionPerm j i ∈ A.erase j := by
    obtain ⟨hij, hiA⟩ := Finset.mem_erase.mp hi
    have hip := (Finset.mem_filter.mp hiA).2
    have hpos := RootPairing.Base.IsPos.reflectionPerm hip hj hij
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
    intro he
    have h := (P.reflectionPerm j).injective (he.trans (P.reflectionPerm_self j j).symm :
      P.reflectionPerm j i = P.reflectionPerm j (P.reflectionPerm j j))
    have hip' : b.IsPos (P.reflectionPerm j j) := by rwa [← h]
    exact (RootPairing.Base.IsPos.neg_iff_not b j).mp hip' (b.isPos_of_mem_support hj)
  have heq : ∑ i ∈ A.erase j, value u i = ∑ i ∈ A.erase j, value g i := by
    refine Finset.sum_nbij' (P.reflectionPerm j) (P.reflectionPerm j)
      hperm hperm (fun i _ => ?_) (fun i _ => ?_) (fun _ _ => rfl)
    all_goals simp
  change (∑ i ∈ A, value u i) ≤ ∑ i ∈ A, value g i at hmax'
  rw [← Finset.sum_erase_add A (value u) hjA, ← Finset.sum_erase_add A (value g) hjA, heq,
    hflip] at hmax'
  have hn : value g j ≠ 0 := hf (P.weylGroupToPerm g j)
  change 0 < value g j
  omega

include b in
private lemma eq_one_of_regular_fixed [Finite ι] [P.IsReduced]
    (f : P.rootSpan ℤ →ₗ[ℤ] ℤ) (hf : ∀ i, f (P.rootSpanMem ℤ i) ≠ 0)
    (w : P.weylGroup)
    (hw : ∀ i, f (P.rootSpanMem ℤ (P.weylGroupToPerm w i)) = f (P.rootSpanMem ℤ i)) : w = 1 := by
  obtain ⟨g, hg⟩ := exists_positive_translate P b f hf
  let f' := f.comp (rootSpanAction P g)
  have hpos (i : ι) (hi : b.IsPos i) : 0 < f (P.rootSpanMem ℤ (P.weylGroupToPerm g i)) := by
    have he (j : ι) : f' (P.rootSpanMem ℤ j) = f (P.rootSpanMem ℤ (P.weylGroupToPerm g j)) := by
      simp [f', rootSpanAction_root]
    simpa only [he] using positive_eval P b f' (fun j hj => by rw [he]; exact hg j hj) hi
  have hp : ∀ i, b.IsPos i → b.IsPos (P.weylGroupToPerm (g⁻¹ * w * g) i) := by
    intro i hi
    by_contra hn
    let j := P.weylGroupToPerm (g⁻¹ * w * g) i
    have hj : b.IsPos (P.reflectionPerm j j) := (RootPairing.Base.IsPos.neg_iff_not b j).mpr hn
    have hneg := hpos _ hj
    rw [perm_neg, eval_neg] at hneg
    have hmul : P.weylGroupToPerm g j = P.weylGroupToPerm w (P.weylGroupToPerm g i) := by
      change P.weylGroupToPerm g (P.weylGroupToPerm (g⁻¹ * w * g) i) = _
      rw [← perm_mul, show g * (g⁻¹ * w * g) = w * g by group, perm_mul]
    rw [hmul, hw] at hneg
    have := hpos i hi
    omega
  have he := eq_one_of_preserves_positive P b _ hp
  calc
    w = g * (g⁻¹ * w * g) * g⁻¹ := by group
    _ = 1 := by rw [he, mul_one, mul_inv_cancel]

private lemma mem_lifted_span (I : Finset ι) (i : ι) :
    P.rootSpanMem ℤ i ∈ Submodule.span ℤ (P.rootSpanMem ℤ '' (I : Set ι)) ↔ i ∈ leviRoots P I := by
  rw [← SetLike.mem_coe, ← (Submodule.injective_subtype (P.rootSpan ℤ)).mem_set_image,
    ← Submodule.map_coe, Submodule.map_span, Set.image_image]
  rfl

private noncomputable def leviFunctional (I : Finset ι) : P.rootSpan ℤ →ₗ[ℤ] ℤ := by
  classical
  exact b.toWeightBasisInt.constr ℤ (fun j => if j.val ∈ I then 0 else 1)

open scoped Classical in
private lemma leviFunctional_simple (I : Finset ι) (j : ι) (hj : j ∈ b.support) :
    leviFunctional P b I (P.rootSpanMem ℤ j) = (if j ∈ I then 0 else 1 : ℤ) := by
  classical
  have he : b.toWeightBasisInt ⟨j, hj⟩ = P.rootSpanMem ℤ j := by apply Subtype.ext; simp
  rw [← he]
  exact b.toWeightBasisInt.constr_basis ℤ (fun k => if k.val ∈ I then 0 else 1) ⟨j, hj⟩

/-- Summing the coordinates outside a subset of a base cuts out its Levi roots. -/
private lemma leviFunctional_zero_iff (I : Finset ι) (hI : I ⊆ b.support) (i : ι) :
    leviFunctional P b I (P.rootSpanMem ℤ i) = 0 ↔ i ∈ leviRoots P I := by
  classical
  rw [← mem_lifted_span P I i]
  constructor
  · intro h
    obtain ⟨c, -, hsign, hc⟩ := b.exists_root_eq_sum_int i
    let a (j : ι) : ℤ := if j ∈ I then 0 else 1
    have ha (j : ι) : 0 ≤ a j := by dsimp [a]; split <;> omega
    have hs : ∑ j ∈ b.support, c j * a j = 0 := by
      rw [root_sum_lift P b i c hc, map_sum] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul, smul_eq_mul, leviFunctional_simple P b I j hj]
    have hz : ∀ j ∈ b.support, c j * a j = 0 := by
      rcases hsign with hp | hn
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hp.le j) (ha j)).mp hs
      · have ht : ∑ j ∈ b.support, -(c j * a j) = 0 := by
          rw [Finset.sum_neg_distrib, hs, neg_zero]
        have hh := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hn.le j) (ha j)))).mp ht
        simpa only [neg_eq_zero] using hh
    rw [root_sum_lift P b i c hc]
    apply Submodule.sum_mem
    intro j hj
    by_cases hjI : j ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjI, rfl⟩)
    · have hcz : c j = 0 := by simpa [a, hjI] using hz j hj
      simp [hcz]
  · intro h
    have hle : Submodule.span ℤ (P.rootSpanMem ℤ '' (I : Set ι)) ≤ (leviFunctional P b I).ker := by
      apply Submodule.span_le.mpr
      rintro - ⟨j, hj, rfl⟩
      change j ∈ I at hj
      change P.rootSpanMem ℤ j ∈ LinearMap.ker (leviFunctional P b I)
      rw [LinearMap.mem_ker, leviFunctional_simple P b I j (hI hj), if_pos hj]
    exact hle h

private lemma preserves_of_zero (S : Set ι) (f : P.rootSpan ℤ →ₗ[ℤ] ℤ)
    (hf : ∀ i ∈ S, f (P.rootSpanMem ℤ i) = 0) {w : P.weylGroup}
    (hw : w ∈ rootWeylSubgroup P S) :
    ∀ i, f (P.rootSpanMem ℤ (P.weylGroupToPerm w i)) = f (P.rootSpanMem ℤ i) := by
  refine Subgroup.closure_induction (k := weylGroup.ofIdx P '' S)
    (p := fun g _ => ∀ i, f (P.rootSpanMem ℤ (P.weylGroupToPerm g i)) = f (P.rootSpanMem ℤ i))
    ?_ ?_ ?_ ?_ hw
  · rintro - ⟨j, hj, rfl⟩ i
    have he : P.rootSpanMem ℤ (P.weylGroupToPerm (weylGroup.ofIdx P j) i) =
        P.rootSpanMem ℤ i - P.pairing i j • P.rootSpanMem ℤ j := by
      apply Subtype.ext
      change P.root (P.reflectionPerm j i) = P.root i - P.pairing i j • P.root j
      rw [root_reflectionPerm, reflection_apply_root]
    simp only [he, map_sub, map_smul, hf j hj, smul_zero, sub_zero]
  · intro i
    rfl
  · intro g h _ _ hg hh i
    rw [perm_mul, hg, hh]
  · intro g _ hg i
    have he : P.weylGroupToPerm g (P.weylGroupToPerm g⁻¹ i) = i := by
      rw [← perm_mul, mul_inv_cancel]
      rfl
    simpa only [he] using (hg (P.weylGroupToPerm g⁻¹ i)).symm

private lemma exists_regular_combination [Finite ι] (f g : P.rootSpan ℤ →ₗ[ℤ] ℤ)
    (h : ∀ i, f (P.rootSpanMem ℤ i) ≠ 0 ∨ g (P.rootSpanMem ℤ i) ≠ 0) :
    ∃ k : ℤ, ∀ i, (f + k • g) (P.rootSpanMem ℤ i) ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let k := (∑ i : ι, |f (P.rootSpanMem ℤ i)|) + 1
  refine ⟨k, fun i he => ?_⟩
  have hb : |f (P.rootSpanMem ℤ i)| < k := by
    have hh := Finset.single_le_sum
      (f := fun j : ι => |f (P.rootSpanMem ℤ j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [k]
    omega
  by_cases hg : g (P.rootSpanMem ℤ i) = 0
  · exact ((h i).resolve_right (not_not_intro hg)) (by simpa [hg] using he)
  · have hg' : 1 ≤ |g (P.rootSpanMem ℤ i)| := by have := abs_pos.mpr hg; omega
    have hk : 0 ≤ k := le_trans (abs_nonneg _) hb.le
    have ha : k ≤ |k * g (P.rootSpanMem ℤ i)| := by
      simpa only [abs_mul, abs_of_nonneg hk, mul_one] using mul_le_mul_of_nonneg_left hg' hk
    have hz : f (P.rootSpanMem ℤ i) + k * g (P.rootSpanMem ℤ i) = 0 := he
    have hh : k * g (P.rootSpanMem ℤ i) = -f (P.rootSpanMem ℤ i) := by omega
    rw [hh, abs_neg] at ha
    omega

end

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_338009.main := by
  intro ι X Y _ _ _ _ _ P _ M L hM hL hdisj
  obtain ⟨b, I, hI, rfl⟩ := hM
  obtain ⟨c, J, hJ, rfl⟩ := hL
  let f := leviFunctional P b I
  let g := leviFunctional P c J
  have h : ∀ i, f (P.rootSpanMem ℤ i) ≠ 0 ∨ g (P.rootSpanMem ℤ i) ≠ 0 := by
    intro i
    by_contra! hboth
    have hm := (leviFunctional_zero_iff P b I hI i).mp hboth.1
    have hl := (leviFunctional_zero_iff P c J hJ i).mp hboth.2
    have hi : i ∈ leviRoots P I ∩ leviRoots P J := ⟨hm, hl⟩
    rwa [hdisj] at hi
  obtain ⟨k, hk⟩ := exists_regular_combination P f g h
  apply le_antisymm ?_ bot_le
  intro w hw
  change w ∈ rootWeylSubgroup P (leviRoots P I) ∧
    w ∈ rootWeylSubgroup P (leviRoots P J) at hw
  have hf := preserves_of_zero P _ f (fun i hi => (leviFunctional_zero_iff P b I hI i).mpr hi) hw.1
  have hg := preserves_of_zero P _ g (fun i hi => (leviFunctional_zero_iff P c J hJ i).mpr hi) hw.2
  apply Subgroup.mem_bot.mpr
  apply eq_one_of_regular_fixed P b (f + k • g) hk w
  intro i
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hf, hg]
