import OMAStatements.S_mo_295937
import Mathlib

namespace OMA.Deep295937

open Module

variable {K : Type} [Field K]

lemma range_pow_stable {V : Type} [AddCommGroup V] [Module K V] (T : Module.End K V) (k : ℕ)
    (h : LinearMap.range (T ^ (k+1)) = LinearMap.range (T ^ k)) :
    ∀ j, LinearMap.range (T ^ (k + j)) = LinearMap.range (T ^ k) := by
  have hmap : ∀ m, LinearMap.range (T ^ (m+1)) = Submodule.map T (LinearMap.range (T ^ m)) := by
    intro m
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, hmap, ih, ← hmap, h]

lemma range_pow_bound (s : ℕ) (T : Module.End K (Fin (s+1) → K)) (hT : T ^ (s+1) = 0) :
    ∀ k, k ≤ s + 1 → finrank K (LinearMap.range (T ^ k)) + k ≤ s + 1 := by
  intro k
  induction k with
  | zero => intro _; simp only [add_zero]; exact (Submodule.finrank_le _).trans (by simp)
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hle : LinearMap.range (T ^ (k+1)) ≤ LinearMap.range (T ^ k) := by
      rw [pow_succ, Module.End.mul_eq_comp]; exact LinearMap.range_comp_le_range _ _
    rcases hle.lt_or_eq with hlt | heq
    · have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    · have h2 := range_pow_stable T k heq (s + 1 - k)
      rw [show k + (s + 1 - k) = s + 1 by omega, hT, LinearMap.range_zero] at h2
      rw [heq, ← h2, finrank_bot]
      omega

lemma chain_li (s : ℕ) (T : Module.End K (Fin (s+1) → K)) (hT : T ^ (s+1) = 0)
    (w : Fin (s+1) → K) (hw : (T ^ s) w ≠ 0) :
    LinearIndependent K (fun j : Fin (s+1) => (T ^ (j : ℕ)) w) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ n : ℕ, ∀ i : Fin (s+1), (i:ℕ) = n → g i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      have h1 := congrArg (T ^ (s - n)) hg
      rw [map_sum, map_zero] at h1
      rw [Finset.sum_eq_single i] at h1
      · rw [map_smul, ← Module.End.mul_apply, ← pow_add, show s - n + (i:ℕ) = s by omega] at h1
        exact (smul_eq_zero.mp h1).resolve_right hw
      · intro j _ hji
        rcases lt_or_gt_of_ne (show (j:ℕ) ≠ n from fun h => hji (Fin.ext (by omega))) with hlt | hgt
        · rw [ih j hlt j rfl, zero_smul, map_zero]
        · rw [map_smul, ← Module.End.mul_apply, ← pow_add]
          have : T ^ (s - n + (j:ℕ)) = 0 := by
            rw [show s - n + (j:ℕ) = (s + 1) + (s - n + j - (s+1)) by omega, pow_add, hT, zero_mul]
          rw [this, LinearMap.zero_apply, smul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
  intro i
  exact key i i rfl

end OMA.Deep295937

open Module OMA.Deep295937 in
theorem OMA.solution : type_of% @OMA.S_mo_295937.main := by
  intro K _ s t μ hμ N hN ⟨e, he⟩
  have hblock : ∀ (k : Fin t) (w : Fin (s+1) → K) (i : Fin t), i ≠ k →
      N (Pi.single k w) i = 0 := by
    intro k w i hik
    have h1 := congrFun (hN (Pi.single k w)) i
    have h2 : (fun i => μ i • (Pi.single k w : Fin t → Fin (s+1) → K) i) =
        μ k • (Pi.single k w : Fin t → Fin (s+1) → K) := by
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl]
    rw [h2, map_smul, Pi.smul_apply] at h1
    have h3 : (μ k - μ i) • N (Pi.single k w) i = 0 := by rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (fun h => hik (hμ h).symm))
  let Nb : Fin t → Module.End K (Fin (s+1) → K) := fun i =>
    (LinearMap.proj i).comp (N.comp (LinearMap.single K (fun _ : Fin t => Fin (s+1) → K) i))
  have hNb : ∀ i w, Nb i w = N (Pi.single i w) i := fun i w => rfl
  have hsingle : ∀ i w, N (Pi.single i w) = Pi.single i (Nb i w) := by
    intro i w; funext l
    by_cases hl : l = i
    · subst hl; simp [hNb]
    · rw [hblock i w l hl]; simp [hl]
  have hcomp : ∀ v i, N v i = Nb i (v i) := by
    intro v i
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rfl
    · intro k _ hki; exact hblock k (v k) i (Ne.symm hki)
    · intro h; exact absurd (Finset.mem_univ i) h
  have hpow : ∀ (n : ℕ) v i, (N ^ n) v i = (Nb i ^ n) (v i) := by
    intro n; induction n with
    | zero => intro v i; simp
    | succ n ih =>
      intro v i
      rw [pow_succ', Module.End.mul_apply, hcomp, ih, ← Module.End.mul_apply, ← pow_succ']
  have hepow : ∀ (n : ℕ) v (j : Fin (s+1)), e ((N ^ n) v) j =
      if h : j.val + n < s + 1 then e v ⟨j.val + n, h⟩ else 0 := by
    intro n; induction n with
    | zero => intro v j; rw [dif_pos (by simpa using j.isLt)]; simp
    | succ n ih =>
      intro v j
      rw [pow_succ, Module.End.mul_apply, ih]
      by_cases h1 : j.val + n < s + 1
      · rw [dif_pos h1, he]
        simp only [Fin.val_mk]
        by_cases h2 : j.val + n + 1 < s + 1
        · rw [dif_pos h2, dif_pos (by omega)]
          congr 2
        · rw [dif_neg h2, dif_neg (by omega)]
      · rw [dif_neg h1, dif_neg (by omega)]
  have hnil : ∀ v, (N ^ (s+1)) v = 0 := by
    intro v
    apply e.injective
    rw [map_zero]; funext j
    rw [hepow, dif_neg (by omega)]; rfl
  have hNbnil : ∀ i, Nb i ^ (s+1) = 0 := by
    intro i; apply LinearMap.ext; intro w
    have := hpow (s+1) (Pi.single i w) i
    rw [Pi.single_eq_same, hnil] at this
    rw [LinearMap.zero_apply, ← this]; rfl
  have hrank : ∀ i, finrank K (LinearMap.range (Nb i ^ s)) ≤ 1 := fun i => by
    have := range_pow_bound s (Nb i) (hNbnil i) s (by omega); omega
  have hss : ∀ (i : Fin t) (c : K) (u : Fin (s+1) → K),
      (Pi.single i (c • u) : Fin t → Fin (s+1) → K) = c • Pi.single i u := by
    intro i c u; funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  have hne : ∀ i0, Nb i0 ^ s ≠ 0 := by
    intro i0 h0
    have hz : ∀ i, ∃ z : Fin (s+1) → K, ∀ w, ∃ c : K, c • z = (Nb i ^ s) w := by
      intro i
      obtain ⟨v, hv⟩ := finrank_le_one_iff.mp (hrank i)
      refine ⟨v.1, fun w => ?_⟩
      obtain ⟨c, hc⟩ := hv ⟨(Nb i ^ s) w, LinearMap.mem_range_self _ w⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose z hz using hz
    let f : {i // i ≠ i0} → (Fin t → Fin (s+1) → K) := fun i => Pi.single i.1 (z i.1)
    let S := Submodule.span K (Set.range f)
    let x : Fin t → (Fin t → Fin (s+1) → K) := fun m =>
      e.symm (Pi.single (Fin.last s) (Pi.single m 1))
    let y : Fin t → (Fin t → Fin (s+1) → K) := fun m => (N ^ s) (x m)
    have hy : ∀ m, y m = e.symm (Pi.single 0 (Pi.single m 1)) := by
      intro m
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      funext j
      show e ((N ^ s) (x m)) j = _
      rw [hepow]
      by_cases hj : j.val + s < s + 1
      · rw [dif_pos hj]
        have hj0 : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        subst hj0
        have hl : (⟨(0 : Fin (s+1)).val + s, hj⟩ : Fin (s+1)) = Fin.last s := Fin.ext (by simp)
        rw [hl]
        simp [x]
      · rw [dif_neg hj]
        have hj0 : j ≠ 0 := fun h => hj (by subst h; rw [Fin.val_zero]; omega)
        simp [hj0]
    have hli : LinearIndependent K y := by
      have hfun : y = e.symm.toLinearMap ∘
          ((LinearMap.single K (fun _ : Fin (s+1) => Fin t → K) 0) ∘ (Pi.basisFun K (Fin t))) := by
        funext m; rw [hy]; simp
      rw [hfun]
      exact ((Pi.basisFun K (Fin t)).linearIndependent.map' _
        (LinearMap.ker_eq_bot.mpr (fun a b h => by simpa using congrFun h 0))).map' _ e.symm.ker
    have hyS : ∀ m, y m ∈ S := by
      intro m
      rw [← Finset.univ_sum_single (y m)]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i = i0
      · subst hi
        have : y m i = 0 := by
          show (N ^ s) (x m) i = 0
          rw [hpow, h0]; rfl
        rw [this, Pi.single_zero]; exact S.zero_mem
      · obtain ⟨c, hc⟩ := hz i (x m i)
        have : y m i = c • z i := by
          show (N ^ s) (x m) i = _
          rw [hpow, hc]
        rw [this, hss]
        exact S.smul_mem c (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    have hcard : Fintype.card (Fin t) ≤ Fintype.card {i // i ≠ i0} := by
      let y' : Fin t → S := fun m => ⟨y m, hyS m⟩
      have hli' : LinearIndependent K y' := LinearIndependent.of_comp S.subtype (by exact hli)
      calc Fintype.card (Fin t) ≤ finrank K S := hli'.fintype_card_le_finrank
        _ ≤ _ := finrank_range_le_card f
    have hc2 : Fintype.card {i // i ≠ i0} = t - 1 := by simp [Fintype.card_subtype_compl]
    have ht : 0 < t := i0.pos
    rw [hc2, Fintype.card_fin] at hcard
    omega
  have hw : ∀ i, ∃ w, (Nb i ^ s) w ≠ 0 := by
    intro i
    by_contra hc
    exact hne i (LinearMap.ext fun u => by_contra fun h => hc ⟨u, h⟩)
  choose w hw using hw
  refine ⟨fun i => basisOfLinearIndependentOfCardEqFinrank
    (chain_li s (Nb i) (hNbnil i) (w i) (hw i)) (by simp), fun i => ⟨?_, ?_⟩⟩
  · intro j
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hsingle]
    congr 1
    rw [← Module.End.mul_apply, ← pow_succ']
    simp
  · simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hsingle, Fin.val_last, ← Module.End.mul_apply, ← pow_succ', hNbnil, LinearMap.zero_apply,
      Pi.single_zero]
