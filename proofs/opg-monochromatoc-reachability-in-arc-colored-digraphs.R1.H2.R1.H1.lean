import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1_H2_R1
import Mathlib

-- Credit: @longvvy

/-!
# Proof of opg-monochromatoc-reachability-in-arc-colored-digraphs.R1.H2.R1.H1

Bousquet–Lochet–Thomassé (2017, arXiv:1703.08123): for every `k ≥ 3`, there exists `n`
depending only on `k` such that every `k`-arc-colored finite semicomplete digraph admits
a set of at most `n` vertices (each a singleton stable set) reachable from every vertex
by a monochromatic directed path.

## Proof outline
1. **Skew-symmetric minimax (`exists_skew_nonneg_prob`)**: via Hahn–Banach separation
   (`geometric_hahn_banach_compact_closed`), every skew-symmetric matrix `M` on a finite
   nonempty type admits a probability vector `w` with `M w ≥ 0` entrywise.
2. **Semicomplete fractional absorbing weight (`exists_semicomplete_prob`)**: for any
   total relation `U` on a finite nonempty set `T`, there is a probability distribution `w`
   on `T` with `∑_{y ∈ T, U x y} w y ≥ 1 / 2` for every `x ∈ T`.
3. **Color cover (`exists_color_cover`)**: when `U = ⋃_{c : Fin k} R c`, averaging yields
   a weight `w` on `T` and a cover of `T` by `k` subsets `T_c` such that every `x ∈ T_c`
   satisfies `∑_{y ∈ T, R c x y} w y ≥ 1 / (2k)`.
4. **Two-step density absorption (`exists_absorbing_of_two_step_density`)**: for a single
   transitive relation `P`, nested sets `C ⊆ B ⊆ A`, and distributions `wA` on `A` and
   `wB` on `B` witnessing `ε`-density of `B` in `A` and `C` in `B`, averaging over
   `m`-tuples from `A` with `(1 - ε) ^ m < ε` yields a set of at most `m` vertices
   absorbing `C`.
5. **Iterated partition & pigeonhole (`exists_absorbing_quasi_orders`)**: iterating the
   color cover `k + 1` times gives `k ^ (k + 1)` nested branches covering `V`; along each
   branch, some color repeats by pigeonhole, so step 4 absorbs that branch using at most
   `m` vertices. Taking the union gives an absorbing set of size at most `k ^ (k + 1) * m`.
-/

namespace BLT17

open scoped BigOperators
open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs

private lemma exists_skew_nonneg_prob {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (M : α → α → ℝ) (hM : ∀ x y, M y x = -M x y) :
    ∃ w : α → ℝ, (∀ y, 0 ≤ w y) ∧ (∑ y, w y = 1) ∧ ∀ x, 0 ≤ ∑ y, M x y * w y := by
  let Δ : Set (α → ℝ) := {w | (∀ y, 0 ≤ w y) ∧ ∑ y, w y = 1}
  have hΔ_conv : Convex ℝ Δ := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨fun y => add_nonneg (mul_nonneg ha (hw₁.1 y)) (mul_nonneg hb (hw₂.1 y)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁.2, hw₂.2, mul_one]
    exact hab
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {w : α → ℝ | ∀ y, 0 ≤ w y} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)
    have h2 : IsClosed {w : α → ℝ | ∑ y, w y = 1} :=
      isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply y) continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1) := by
    intro w hw y _
    refine ⟨hw.1 y, ?_⟩
    calc w y ≤ ∑ z : α, w z := Finset.single_le_sum (fun z _ => hw.1 z) (Finset.mem_univ y)
      _ = 1 := hw.2
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  let Llin : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun w x => ∑ y, M x y * w y
      map_add' := fun w₁ w₂ => by
        ext x
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring }
  let L : (α → ℝ) →L[ℝ] (α → ℝ) := Llin.toContinuousLinearMap
  let K : Set (α → ℝ) := L '' Δ
  let N : Set (α → ℝ) := {z | ∀ x, 0 ≤ z x}
  have hK_conv : Convex ℝ K := hΔ_conv.linear_image Llin
  have hK_compact : IsCompact K := hΔ_compact.image L.continuous
  have hN_conv : Convex ℝ N := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb _ x
    exact add_nonneg (mul_nonneg ha (hz₁ x)) (mul_nonneg hb (hz₂ x))
  have hN_closed : IsClosed N := by
    simpa only [N, Set.ofPred_forall] using
      isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  by_contra hnone
  have hdisj : Disjoint K N := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hzN
    exact hnone ⟨w, hw.1, hw.2, hzN⟩
  obtain ⟨f, u, v, hfuK, huv, hfvN⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_compact hN_conv hN_closed hdisj
  have h0N : (0 : α → ℝ) ∈ N := fun _ => le_refl 0
  have hv_neg : v < 0 := by
    have h := hfvN 0 h0N
    simpa using h
  have hu_neg : u < 0 := huv.trans hv_neg
  let e : α → (α → ℝ) := fun x => Pi.single x (1 : ℝ)
  let c : α → ℝ := fun x => f (e x)
  have hf_eq : ∀ z : α → ℝ, f z = ∑ x, c x * z x := by
    intro z
    have hz : z = ∑ x : α, z x • e x := by
      ext y
      simp [e, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hc_nonneg : ∀ x, 0 ≤ c x := by
    intro x
    by_contra hx
    push Not at hx
    let t : ℝ := (v - 1) / c x
    have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hx
    have hteN : t • e x ∈ N := by
      intro y
      simp only [Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
      split_ifs
      · linarith
      · simp
    have hlt := hfvN (t • e x) hteN
    rw [map_smul, smul_eq_mul] at hlt
    have htc : t * c x = v - 1 := div_mul_cancel₀ (v - 1) (ne_of_lt hx)
    change v < t * c x at hlt
    linarith
  have hsum_pos : 0 < ∑ x, c x := by
    obtain ⟨x₀⟩ := ‹Nonempty α›
    have heΔ : e x₀ ∈ Δ := by
      refine ⟨fun y => ?_, ?_⟩
      · simp only [e, Pi.single_apply]
        split_ifs <;> norm_num
      · simp only [e, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hlt : f (L (e x₀)) < u := hfuK (L (e x₀)) ⟨e x₀, heΔ, rfl⟩
    have hne : ∑ x, c x ≠ 0 := by
      intro h0
      have hall : ∀ x, c x = 0 := fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hc_nonneg y).mp h0 x (Finset.mem_univ x)
      have hf0 : f (L (e x₀)) = 0 := by
        rw [hf_eq]
        simp [hall]
      linarith
    exact lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hc_nonneg x) (Ne.symm hne)
  let S : ℝ := ∑ x, c x
  let p : α → ℝ := fun x => c x / S
  have hpΔ : p ∈ Δ := by
    refine ⟨fun x => div_nonneg (hc_nonneg x) hsum_pos.le, ?_⟩
    simp only [p, ← Finset.sum_div]
    exact div_self hsum_pos.ne'
  have hfp_lt : f (L p) < 0 := (hfuK (L p) ⟨p, hpΔ, rfl⟩).trans hu_neg
  have hquad_zero : ∑ x : α, ∑ y : α, p x * (M x y * p y) = 0 := by
    have hswap : ∑ x : α, ∑ y : α, p x * (M x y * p y) =
        -(∑ x : α, ∑ y : α, p x * (M x y * p y)) := by
      calc ∑ x : α, ∑ y : α, p x * (M x y * p y)
          = ∑ y : α, ∑ x : α, p x * (M x y * p y) := Finset.sum_comm
        _ = ∑ y : α, ∑ x : α, -(p y * (M y x * p x)) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            rw [hM x y]
            ring
        _ = -(∑ y : α, ∑ x : α, p y * (M y x * p x)) := by
            simp only [Finset.sum_neg_distrib]
    linarith
  have hfp_zero : f (L p) = 0 := by
    rw [hf_eq]
    have hcalc : ∑ x : α, c x * L p x = S * ∑ x : α, ∑ y : α, p x * (M x y * p y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change c x * (∑ y : α, M x y * p y) = S * ∑ y : α, p x * (M x y * p y)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hcx : S * p x = c x := mul_div_cancel₀ (c x) hsum_pos.ne'
      calc c x * (M x y * p y) = (S * p x) * (M x y * p y) := by rw [hcx]
        _ = S * (p x * (M x y * p y)) := by ring
    rw [hcalc, hquad_zero, mul_zero]
  linarith

private lemma exists_semicomplete_prob {V : Type*} [DecidableEq V]
    (T : Finset V) (hT : T.Nonempty) (U : V → V → Prop) [DecidableRel U]
    (hU : ∀ x ∈ T, ∀ y ∈ T, U x y ∨ U y x) :
    ∃ w : V → ℝ, (∀ x, 0 ≤ w x) ∧ (∀ x, x ∉ T → w x = 0) ∧
      (∑ x ∈ T, w x = 1) ∧
      ∀ x ∈ T, (1 / 2 : ℝ) ≤ ∑ y ∈ T.filter (fun y => U x y), w y := by
  have : Nonempty {x // x ∈ T} := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  let M : {x // x ∈ T} → {x // x ∈ T} → ℝ := fun x y =>
    if U x.1 y.1 then (if U y.1 x.1 then 0 else 1) else -1
  have hM : ∀ x y : {x // x ∈ T}, M y x = -M x y := by
    intro x y
    dsimp only [M]
    rcases hU x.1 x.2 y.1 y.2 with hxy | hyx
    · by_cases hyx' : U y.1 x.1 <;> simp [hxy, hyx']
    · by_cases hxy' : U x.1 y.1 <;> simp [hxy', hyx]
  obtain ⟨wT, hwT_nn, hwT_sum, hwT_M⟩ := exists_skew_nonneg_prob M hM
  let w : V → ℝ := fun x => if hx : x ∈ T then wT ⟨x, hx⟩ else 0
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [w]
    split_ifs with hx
    · exact hwT_nn ⟨x, hx⟩
    · exact le_refl 0
  · intro x hx
    simp [w, hx]
  · rw [← Finset.sum_attach T]
    calc ∑ x ∈ T.attach, w x.1 = ∑ x : {x // x ∈ T}, wT x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [w, x.2]
      _ = 1 := hwT_sum
  · intro x hx
    have hfilt : ∑ y ∈ T.filter (fun y => U x y), w y =
        ∑ y : {y // y ∈ T}, (if U x y.1 then (1 : ℝ) else 0) * wT y := by
      rw [Finset.sum_filter, ← Finset.sum_attach T]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [w, y.2]
    rw [hfilt]
    have hpt : ∀ y : {y // y ∈ T},
        ((1 + M ⟨x, hx⟩ y) / 2) * wT y ≤ (if U x y.1 then (1 : ℝ) else 0) * wT y := by
      intro y
      refine mul_le_mul_of_nonneg_right ?_ (hwT_nn y)
      dsimp only [M]
      by_cases hxy : U x y.1 <;> by_cases hyx : U y.1 x <;> (simp [hxy, hyx]; try norm_num)
    calc (1 / 2 : ℝ) = (1 / 2) * 1 + (1 / 2) * 0 := by ring
      _ ≤ (1 / 2) * (∑ y : {y // y ∈ T}, wT y) +
            (1 / 2) * (∑ y : {y // y ∈ T}, M ⟨x, hx⟩ y * wT y) := by
          rw [hwT_sum]
          have h0 := hwT_M ⟨x, hx⟩
          linarith
      _ = ∑ y : {y // y ∈ T}, ((1 + M ⟨x, hx⟩ y) / 2) * wT y := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ ≤ ∑ y : {y // y ∈ T}, (if U x y.1 then (1 : ℝ) else 0) * wT y :=
          Finset.sum_le_sum fun y _ => hpt y

private lemma exists_color_cover {V : Type*} [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    (T : Finset V) (hT : T.Nonempty) (R : Fin k → V → V → Prop) [∀ c, DecidableRel (R c)]
    (hR : ∀ x ∈ T, ∀ y ∈ T, ∃ c : Fin k, R c x y ∨ R c y x) :
    ∃ (w : V → ℝ) (part : Fin k → Finset V),
      (∀ x, 0 ≤ w x) ∧ (∀ x, x ∉ T → w x = 0) ∧ (∑ x ∈ T, w x = 1) ∧
      (∀ c, part c ⊆ T) ∧
      (∀ x ∈ T, ∃ c, x ∈ part c) ∧
      ∀ c, ∀ x ∈ part c, 1 / (2 * (k : ℝ)) ≤ ∑ y ∈ T.filter (fun y => R c x y), w y := by
  classical
  let U : V → V → Prop := fun x y => ∃ c : Fin k, R c x y
  have hU : ∀ x ∈ T, ∀ y ∈ T, U x y ∨ U y x := by
    intro x hx y hy
    obtain ⟨c, hc | hc⟩ := hR x hx y hy
    · exact Or.inl ⟨c, hc⟩
    · exact Or.inr ⟨c, hc⟩
  obtain ⟨w, hw_nn, hw_supp, hw_sum, hw_half⟩ := exists_semicomplete_prob T hT U hU
  let part : Fin k → Finset V := fun c =>
    T.filter (fun x => 1 / (2 * (k : ℝ)) ≤ ∑ y ∈ T.filter (fun y => R c x y), w y)
  refine ⟨w, part, hw_nn, hw_supp, hw_sum, fun c => Finset.filter_subset _ T, ?_, ?_⟩
  · intro x hx
    have hsub : T.filter (fun y => U x y) ⊆
        (Finset.univ : Finset (Fin k)).biUnion (fun c => T.filter (fun y => R c x y)) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyT, c, hrc⟩
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨hyT, hrc⟩⟩
    have hbi : ∑ y ∈ (Finset.univ : Finset (Fin k)).biUnion (fun c => T.filter (fun y => R c x y)),
        w y ≤ ∑ c : Fin k, ∑ y ∈ T.filter (fun y => R c x y), w y := by
      let Uset := (Finset.univ : Finset (Fin k)).biUnion (fun c => T.filter (fun y => R c x y))
      calc ∑ y ∈ Uset, w y
          ≤ ∑ y ∈ Uset, ∑ c : Fin k, if y ∈ T.filter (fun y => R c x y) then w y else 0 := by
            refine Finset.sum_le_sum fun y hy => ?_
            obtain ⟨c₀, _, hc₀⟩ := Finset.mem_biUnion.mp hy
            calc w y = (if y ∈ T.filter (fun y => R c₀ x y) then w y else 0) := by rw [if_pos hc₀]
              _ ≤ ∑ c : Fin k, if y ∈ T.filter (fun y => R c x y) then w y else 0 :=
                  Finset.single_le_sum
                    (f := fun c : Fin k => if y ∈ T.filter (fun y => R c x y) then w y else 0)
                    (fun c _ => by split_ifs <;> [exact hw_nn y; exact le_refl 0])
                    (Finset.mem_univ c₀)
        _ = ∑ c : Fin k, ∑ y ∈ Uset, if y ∈ T.filter (fun y => R c x y) then w y else 0 :=
            Finset.sum_comm
        _ = ∑ c : Fin k, ∑ y ∈ T.filter (fun y => R c x y), w y := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext y
            simp only [Uset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨⟨c, h⟩, h⟩⟩
    have hsum_le : (1 / 2 : ℝ) ≤ ∑ c : Fin k, ∑ y ∈ T.filter (fun y => R c x y), w y := by
      calc (1 / 2 : ℝ) ≤ ∑ y ∈ T.filter (fun y => U x y), w y := hw_half x hx
        _ ≤ ∑ y ∈ (Finset.univ : Finset (Fin k)).biUnion (fun c => T.filter (fun y => R c x y)),
              w y := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hw_nn y
        _ ≤ ∑ c : Fin k, ∑ y ∈ T.filter (fun y => R c x y), w y := hbi
    by_contra hnone
    push Not at hnone
    have hlt : ∀ c : Fin k, ∑ y ∈ T.filter (fun y => R c x y), w y < 1 / (2 * (k : ℝ)) := by
      intro c
      have hnot := hnone c
      simp only [part, Finset.mem_filter, hx, true_and, not_le] at hnot
      exact hnot
    have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hk_ne fun c _ => hlt c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hval : (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 / 2 := by
      field_simp [hk_pos.ne']
    linarith
  · intro c x hx
    exact (Finset.mem_filter.mp hx).2

private lemma exists_absorbing_of_two_step_density {V : Type*} [DecidableEq V]
    (P : V → V → Prop) [DecidableRel P]
    (hP_trans : ∀ x y z, P x y → P y z → P x z)
    {ε : ℝ} {m : ℕ} (hm : (1 - ε) ^ m < ε)
    {A B C : Finset V}
    (wA wB : V → ℝ)
    (hwA_nn : ∀ a, 0 ≤ wA a) (hwA_sum : ∑ a ∈ A, wA a = 1)
    (hBA : ∀ x ∈ B, ε ≤ ∑ a ∈ A.filter (fun a => P x a), wA a)
    (hwB_nn : ∀ b, 0 ≤ wB b) (hwB_sum : ∑ b ∈ B, wB b = 1)
    (hCB_dens : ∀ z ∈ C, ε ≤ ∑ b ∈ B.filter (fun b => P z b), wB b) :
    ∃ S : Finset V, S.card ≤ m ∧ ∀ z ∈ C, ∃ s ∈ S, P z s := by
  classical
  let W : (Fin m → {a // a ∈ A}) → ℝ := fun s => ∏ r : Fin m, wA (s r).1
  have hW_nn : ∀ s, 0 ≤ W s := fun s => Finset.prod_nonneg fun r _ => hwA_nn (s r).1
  have hW_sum : ∑ s : Fin m → {a // a ∈ A}, W s = 1 := by
    have h := (Fintype.prod_sum (fun (_ : Fin m) (a : {a // a ∈ A}) => wA a.1)).symm
    have hA : ∑ a : {a // a ∈ A}, wA a.1 = 1 := by
      rw [← Finset.sum_attach A (fun a => wA a)] at hwA_sum
      exact hwA_sum
    simpa only [W, hA, Finset.prod_const_one] using h
  have hmiss_le : ∀ x ∈ B,
      ∑ s ∈ (Finset.univ : Finset (Fin m → {a // a ∈ A})).filter
          (fun s => ∀ r : Fin m, ¬ P x (s r).1), W s < ε := by
    intro x hx
    let g : {a // a ∈ A} → ℝ := fun a => if ¬ P x a.1 then wA a.1 else 0
    have hfilt_eq : ∑ s ∈ (Finset.univ : Finset (Fin m → {a // a ∈ A})).filter
        (fun s => ∀ r : Fin m, ¬ P x (s r).1), W s =
        ∑ s : Fin m → {a // a ∈ A}, ∏ r : Fin m, g (s r) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hall : ∀ r : Fin m, ¬ P x (s r).1
      · rw [if_pos hall]
        refine Finset.prod_congr rfl fun r _ => ?_
        simp [g, hall r]
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨r₀, hr₀⟩ := hall
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [g, hr₀])
    rw [hfilt_eq, ← Fintype.prod_sum (fun (_ : Fin m) (a : {a // a ∈ A}) => g a)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hg_sum : ∑ a : {a // a ∈ A}, g a = ∑ a ∈ A.filter (fun a => ¬ P x a), wA a := by
      rw [Finset.sum_filter, ← Finset.sum_attach A]
      rfl
    rw [hg_sum]
    have hsplit : (∑ a ∈ A.filter (fun a => P x a), wA a) +
        (∑ a ∈ A.filter (fun a => ¬ P x a), wA a) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hwA_sum]
    have hnonneg : 0 ≤ ∑ a ∈ A.filter (fun a => ¬ P x a), wA a :=
      Finset.sum_nonneg fun a _ => hwA_nn a
    have hle1 : ∑ a ∈ A.filter (fun a => ¬ P x a), wA a ≤ 1 - ε := by
      have := hBA x hx
      linarith
    exact (pow_le_pow_left₀ hnonneg hle1 m).trans_lt hm
  have hB_ne : B.Nonempty := by
    by_contra hB
    rw [Finset.not_nonempty_iff_eq_empty] at hB
    rw [hB, Finset.sum_empty] at hwB_sum
    norm_num at hwB_sum
  have hexp_eq :
      ∑ s : Fin m → {a // a ∈ A},
          W s * ∑ x ∈ B.filter (fun x => ∀ r : Fin m, ¬ P x (s r).1), wB x =
      ∑ x ∈ B, wB x * ∑ s ∈ (Finset.univ : Finset (Fin m → {a // a ∈ A})).filter
          (fun s => ∀ r : Fin m, ¬ P x (s r).1), W s := by
    calc ∑ s : Fin m → {a // a ∈ A},
            W s * ∑ x ∈ B.filter (fun x => ∀ r : Fin m, ¬ P x (s r).1), wB x
        = ∑ s : Fin m → {a // a ∈ A}, ∑ x ∈ B,
            if (∀ r : Fin m, ¬ P x (s r).1) then W s * wB x else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
      _ = ∑ x ∈ B, ∑ s : Fin m → {a // a ∈ A},
            if (∀ r : Fin m, ¬ P x (s r).1) then W s * wB x else 0 := Finset.sum_comm
      _ = ∑ x ∈ B, wB x * ∑ s ∈ (Finset.univ : Finset (Fin m → {a // a ∈ A})).filter
            (fun s => ∀ r : Fin m, ¬ P x (s r).1), W s := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs <;> ring
  have hexp_lt :
      ∑ s : Fin m → {a // a ∈ A},
          W s * ∑ x ∈ B.filter (fun x => ∀ r : Fin m, ¬ P x (s r).1), wB x < ε := by
    rw [hexp_eq]
    have hpos_x : ∃ x₀ ∈ B, 0 < wB x₀ := by
      by_contra hno
      push Not at hno
      have h0 : ∑ x ∈ B, wB x = 0 :=
        Finset.sum_eq_zero fun x hx => le_antisymm (hno x hx) (hwB_nn x)
      linarith
    obtain ⟨x₀, hx₀, hwB_pos⟩ := hpos_x
    have hlt_sum : ∑ x ∈ B, wB x * ∑ s ∈ (Finset.univ : Finset (Fin m → {a // a ∈ A})).filter
        (fun s => ∀ r : Fin m, ¬ P x (s r).1), W s < ∑ x ∈ B, wB x * ε := by
      refine Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (hmiss_le x hx).le (hwB_nn x))
        ⟨x₀, hx₀, mul_lt_mul_of_pos_left (hmiss_le x₀ hx₀) hwB_pos⟩
    rwa [← Finset.sum_mul, hwB_sum, one_mul] at hlt_sum
  have hexists_s : ∃ s₀ : Fin m → {a // a ∈ A},
      ∑ x ∈ B.filter (fun x => ∀ r : Fin m, ¬ P x (s₀ r).1), wB x < ε := by
    by_contra hno
    push Not at hno
    have hge : ε ≤ ∑ s : Fin m → {a // a ∈ A},
        W s * ∑ x ∈ B.filter (fun x => ∀ r : Fin m, ¬ P x (s r).1), wB x := by
      calc ε = (∑ s : Fin m → {a // a ∈ A}, W s) * ε := by rw [hW_sum, one_mul]
        _ = ∑ s : Fin m → {a // a ∈ A}, W s * ε := Finset.sum_mul _ _ _
        _ ≤ ∑ s : Fin m → {a // a ∈ A},
              W s * ∑ x ∈ B.filter (fun x => ∀ r : Fin m, ¬ P x (s r).1), wB x :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hno s) (hW_nn s)
    linarith
  obtain ⟨s₀, hs₀⟩ := hexists_s
  let S : Finset V := (Finset.univ : Finset (Fin m)).image (fun r => (s₀ r).1)
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  · intro z hz
    have hhit : ∃ x ∈ B, P z x ∧ ∃ r : Fin m, P x (s₀ r).1 := by
      by_contra hno
      push Not at hno
      have hsub : B.filter (fun x => P z x) ⊆
          B.filter (fun x => ∀ r : Fin m, ¬ P x (s₀ r).1) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxB, hzx⟩
        exact Finset.mem_filter.mpr ⟨hxB, hno x hxB hzx⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hwB_nn x
      have hz_dens := hCB_dens z hz
      linarith
    obtain ⟨x, _, hzx, r, hxr⟩ := hhit
    exact ⟨(s₀ r).1, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, hP_trans z x _ hzx hxr⟩

private lemma exists_absorbing_quasi_orders {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (R : Fin k → V → V → Prop) [∀ c, DecidableRel (R c)]
    (hR_trans : ∀ c x y z, R c x y → R c y z → R c x z)
    (hR_total : ∀ x y : V, ∃ c : Fin k, R c x y ∨ R c y x)
    {m : ℕ} (hm : (1 - 1 / (2 * (k : ℝ))) ^ m < 1 / (2 * (k : ℝ))) :
    ∃ S : Finset V, S.card ≤ k ^ (k + 1) * m ∧
      ∀ v : V, ∃ s ∈ S, ∃ c : Fin k, R c v s := by
  classical
  let ε : ℝ := 1 / (2 * (k : ℝ))
  have step_spec : ∀ T : Finset V, ∃ p : (V → ℝ) × (Fin k → Finset V),
      (∀ c, p.2 c ⊆ T) ∧
      (∀ x ∈ T, ∃ c, x ∈ p.2 c) ∧
      (T.Nonempty →
        (∀ x, 0 ≤ p.1 x) ∧ (∀ x, x ∉ T → p.1 x = 0) ∧ (∑ x ∈ T, p.1 x = 1) ∧
        ∀ c, ∀ x ∈ p.2 c, ε ≤ ∑ y ∈ T.filter (fun y => R c x y), p.1 y) := by
    intro T
    by_cases hT : T.Nonempty
    · obtain ⟨w, part, h1, h2, h3, h4, h5, h6⟩ :=
        exists_color_cover hk T hT R (fun x _ y _ => hR_total x y)
      exact ⟨(w, part), h4, h5, fun _ => ⟨h1, h2, h3, h6⟩⟩
    · refine ⟨(fun _ => 0, fun _ => ∅), fun _ => Finset.empty_subset T, ?_, fun h => (hT h).elim⟩
      intro x hx
      exact (hT ⟨x, hx⟩).elim
  let stepW : Finset V → V → ℝ := fun T => (Classical.choose (step_spec T)).1
  let stepP : Finset V → Fin k → Finset V := fun T => (Classical.choose (step_spec T)).2
  have hstep_sub : ∀ T c, stepP T c ⊆ T := fun T => (Classical.choose_spec (step_spec T)).1
  have hstep_cov : ∀ T, ∀ x ∈ T, ∃ c, x ∈ stepP T c :=
    fun T => (Classical.choose_spec (step_spec T)).2.1
  have hstep_dens : ∀ T, T.Nonempty →
      (∀ x, 0 ≤ stepW T x) ∧ (∀ x, x ∉ T → stepW T x = 0) ∧ (∑ x ∈ T, stepW T x = 1) ∧
      ∀ c, ∀ x ∈ stepP T c, ε ≤ ∑ y ∈ T.filter (fun y => R c x y), stepW T y :=
    fun T => (Classical.choose_spec (step_spec T)).2.2
  let branch (seq : Fin (k + 1) → Fin k) : ℕ → Finset V :=
    Nat.rec Finset.univ (fun r acc =>
      if hr : r < k + 1 then stepP acc (seq ⟨r, hr⟩) else acc)
  have hbranch_succ : ∀ seq r, branch seq (r + 1) =
      if hr : r < k + 1 then stepP (branch seq r) (seq ⟨r, hr⟩) else branch seq r := fun _ _ => rfl
  have hbranch_mono : ∀ seq r, branch seq (r + 1) ⊆ branch seq r := by
    intro seq r
    rw [hbranch_succ]
    split_ifs with hr
    · exact hstep_sub _ _
    · exact Finset.Subset.refl _
  have hbranch_le : ∀ seq a b, a ≤ b → branch seq b ⊆ branch seq a := by
    intro seq a b hab
    induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact (hbranch_mono seq _).trans ih
  have hbranch_cover : ∀ r, r ≤ k + 1 → ∀ v : V, ∃ seq : Fin (k + 1) → Fin k, v ∈ branch seq r := by
    intro r
    induction r with
    | zero =>
      intro _ v
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      change v ∈ Finset.univ
      exact Finset.mem_univ v
    | succ r ih =>
      intro hr v
      obtain ⟨seq, hv⟩ := ih (by omega) v
      obtain ⟨c, hc⟩ := hstep_cov (branch seq r) v hv
      let seq' : Fin (k + 1) → Fin k := fun j => if j.val = r then c else seq j
      have hagree : ∀ j ≤ r, branch seq' j = branch seq j := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ihj =>
          rw [hbranch_succ, hbranch_succ]
          have hlt : j < k + 1 := by omega
          rw [dif_pos hlt, dif_pos hlt, ihj (by omega)]
          have hjne : j ≠ r := by omega
          simp [seq', hjne]
      refine ⟨seq', ?_⟩
      rw [hbranch_succ]
      have hlt : r < k + 1 := by omega
      rw [dif_pos hlt, hagree r le_rfl]
      simpa [seq'] using hc
  have hbranch_abs : ∀ seq : Fin (k + 1) → Fin k,
      ∃ S : Finset V, S.card ≤ m ∧ ∀ z ∈ branch seq (k + 1), ∃ s ∈ S, ∃ c : Fin k, R c z s := by
    intro seq
    by_cases hne : (branch seq (k + 1)).Nonempty
    · have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
      obtain ⟨i₀, l₀, hne_il, heq_il⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard
      have hex_ord : ∃ i l : Fin (k + 1), i.val < l.val ∧ seq i = seq l := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_il) with hlt | hgt
        · exact ⟨i₀, l₀, hlt, heq_il⟩
        · exact ⟨l₀, i₀, hgt, heq_il.symm⟩
      obtain ⟨i, l, hil, hcol⟩ := hex_ord
      let c : Fin k := seq i
      let A : Finset V := branch seq i.val
      let B : Finset V := branch seq (i.val + 1)
      let L : Finset V := branch seq l.val
      let C : Finset V := branch seq (l.val + 1)
      have hL_sub_B : L ⊆ B := hbranch_le seq (i.val + 1) l.val (by omega)
      have htop_sub_C : branch seq (k + 1) ⊆ C := hbranch_le seq (l.val + 1) (k + 1) (by omega)
      have hA_ne : A.Nonempty := hne.mono (hbranch_le seq i.val (k + 1) (by omega))
      have hL_ne : L.Nonempty := hne.mono (hbranch_le seq l.val (k + 1) (by omega))
      obtain ⟨hwA_nn, _, hwA_sum, hA_dens⟩ := hstep_dens A hA_ne
      obtain ⟨hwL_nn, hwL_supp, hwL_sum, hL_dens⟩ := hstep_dens L hL_ne
      have hB_eq : B = stepP A c := by
        dsimp only [B, A, c]
        rw [hbranch_succ, dif_pos i.isLt]
      have hC_eq : C = stepP L c := by
        dsimp only [C, L, c]
        rw [hbranch_succ, dif_pos l.isLt, hcol]
      have hwL_sum_B : ∑ b ∈ B, stepW L b = 1 := by
        rw [← Finset.sum_subset hL_sub_B (fun b _ hbL => hwL_supp b hbL)]
        exact hwL_sum
      have hCB_dens : ∀ z ∈ C, ε ≤ ∑ b ∈ B.filter (fun b => R c z b), stepW L b := by
        intro z hz
        have hzL : z ∈ stepP L c := hC_eq ▸ hz
        have h1 := hL_dens c z hzL
        have hfilt_sub : L.filter (fun b => R c z b) ⊆ B.filter (fun b => R c z b) :=
          Finset.filter_subset_filter _ hL_sub_B
        exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun b _ _ => hwL_nn b)
      have hBA_dens : ∀ x ∈ B, ε ≤ ∑ a ∈ A.filter (fun a => R c x a), stepW A a := by
        intro x hx
        exact hA_dens c x (hB_eq ▸ hx)
      obtain ⟨S, hScard, hSabs⟩ :=
        exists_absorbing_of_two_step_density (R c) (hR_trans c) hm
          (stepW A) (stepW L) hwA_nn hwA_sum hBA_dens hwL_nn hwL_sum_B hCB_dens
      refine ⟨S, hScard, fun z hz => ?_⟩
      obtain ⟨s, hs, hzs⟩ := hSabs z (htop_sub_C hz)
      exact ⟨s, hs, c, hzs⟩
    · refine ⟨∅, by simp, fun z hz => (hne ⟨z, hz⟩).elim⟩
  choose S_seq hS_card hS_abs using hbranch_abs
  let S : Finset V := (Finset.univ : Finset (Fin (k + 1) → Fin k)).biUnion S_seq
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ ∑ seq : Fin (k + 1) → Fin k, (S_seq seq).card := Finset.card_biUnion_le
      _ ≤ ∑ _seq : Fin (k + 1) → Fin k, m := Finset.sum_le_sum fun seq _ => hS_card seq
      _ = k ^ (k + 1) * m := by simp
  · intro v
    obtain ⟨seq, hv⟩ := hbranch_cover (k + 1) le_rfl v
    obtain ⟨s, hs, c, hvs⟩ := hS_abs seq v hv
    exact ⟨s, Finset.mem_biUnion.mpr ⟨seq, Finset.mem_univ seq, hs⟩, c, hvs⟩

end BLT17

theorem OMA.solution :
    OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1_H2_R1.H1 := by
  classical
  intro k hk
  have hk1 : 1 ≤ k := by omega
  have hε_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have h1m_lt : 1 - 1 / (2 * (k : ℝ)) < 1 := by linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε_pos h1m_lt
  refine ⟨k ^ (k + 1) * m, ?_⟩
  intro V _ G col _ hsemi
  let R : Fin k → V → V → Prop := fun c u v =>
    u = v ∨ Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) u v
  have hR_trans : ∀ c x y z, R c x y → R c y z → R c x z := by
    intro c x y z hxy hyz
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (Relation.TransGen.trans hxy hyz)
  have hR_total : ∀ x y : V, ∃ c : Fin k, R c x y ∨ R c y x := by
    intro x y
    by_cases hxy : x = y
    · exact ⟨⟨0, by omega⟩, Or.inl (Or.inl hxy)⟩
    · rcases hsemi x y hxy with hadj | hadj
      · exact ⟨col x y, Or.inl (Or.inr (Relation.TransGen.single ⟨hadj, rfl⟩))⟩
      · exact ⟨col y x, Or.inr (Or.inr (Relation.TransGen.single ⟨hadj, rfl⟩))⟩
  obtain ⟨S, hScard, hSabs⟩ :=
    BLT17.exists_absorbing_quasi_orders hk1 R hR_trans hR_total hm
  let e : {x // x ∈ S} ≃ Fin S.card :=
    (Fintype.equivFin {x // x ∈ S}).trans (finCongr (Fintype.card_coe S))
  let I : Fin (k ^ (k + 1) * m) → Set V := fun i =>
    if h : i.val < S.card then {(e.symm ⟨i.val, h⟩).1} else ∅
  have hI_union : ∀ s ∈ S, s ∈ (⋃ i, I i) := by
    intro s hs
    let idx := e ⟨s, hs⟩
    refine Set.mem_iUnion.mpr ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hScard⟩, ?_⟩
    dsimp only [I]
    rw [dif_pos idx.isLt]
    have hback : e.symm ⟨idx.val, idx.isLt⟩ = ⟨s, hs⟩ := by
      have : (⟨idx.val, idx.isLt⟩ : Fin S.card) = idx := rfl
      rw [this]
      exact e.symm_apply_apply ⟨s, hs⟩
    rw [hback]
    rfl
  refine ⟨I, ?_, ?_⟩
  · intro i u hu v hv huv _
    dsimp only [I] at hu hv
    split_ifs at hu hv
    · rw [Set.mem_singleton_iff] at hu hv
      exact huv (hu.trans hv.symm)
    · exact (Set.notMem_empty u hu).elim
  · intro v
    obtain ⟨s, hs, c, hvs⟩ := hSabs v
    rcases hvs with rfl | htr
    · exact Or.inl (hI_union v hs)
    · exact Or.inr ⟨s, hI_union s hs, c, htr⟩
