import OMAStatements.S_arxiv_2303_13687
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2303_13687

variable {k : Type} [Field k]

lemma valid {m n : ℕ}
    (μ : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k))
    (ν : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k))
    (h1 : ∀ x, μ x x = 0) (h2 : ∀ x y, μ x y = -μ y x)
    (h3 : ∀ x y z, ν z (μ x y) = ν x (μ y z)) : IsValidTorAlg μ ν := by
  refine ⟨h1, h2, fun a => ?_, fun a b c => ?_⟩
  · constructor <;> simp [torMul]
  · simp only [torMul, Prod.mk.injEq]
    refine ⟨by ring, ?_, ?_, ?_⟩
    · module
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      module
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h3]
      module

lemma fr {d N : ℕ} (e : Fin d → Fin N) (he : Function.Injective e) (S : Set (Fin N → k))
    (h1 : ∀ w ∈ S, ∀ t, (∀ i, e i ≠ t) → w t = 0)
    (h2 : ∀ i, Pi.single (e i) 1 ∈ S) : Module.finrank k (Submodule.span k S) = d := by
  have hL : Function.Injective (Function.ExtendByZero.linearMap k e) := by
    intro a b h
    funext i
    have := congrFun h (e i)
    simpa [he.extend_apply] using this
  have : Submodule.span k S = LinearMap.range (Function.ExtendByZero.linearMap k e) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro w hw
      refine ⟨w ∘ e, ?_⟩
      funext t
      by_cases h : ∃ i, e i = t
      · obtain ⟨i, rfl⟩ := h
        simp [he.extend_apply]
      · simp only [Function.ExtendByZero.linearMap_apply]
        rw [Function.extend_apply' _ _ _ h]
        exact (h1 w hw t (fun i hi => h ⟨i, hi⟩)).symm
    · rintro _ ⟨c, rfl⟩
      have : Function.ExtendByZero.linearMap k e c = ∑ i, c i • Pi.single (e i) (1:k) := by
        funext t
        rw [Finset.sum_apply]
        by_cases h : ∃ i, e i = t
        · obtain ⟨i, rfl⟩ := h
          simp [he.extend_apply, Pi.single_apply, he.eq_iff]
        · simp only [Function.ExtendByZero.linearMap_apply]
          rw [Function.extend_apply' _ _ _ h]
          symm
          apply Finset.sum_eq_zero
          intro i _
          have : t ≠ e i := fun hi => h ⟨i, hi.symm⟩
          simp [this]
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (h2 i))
  rw [this, LinearMap.finrank_range_of_inj hL, Module.finrank_fin_fun]

lemma rk {d N : ℕ} {W : Type} [AddCommGroup W] [Module k W] (e : Fin d → Fin N)
    (he : Function.Injective e) (δ : (Fin N → k) →ₗ[k] W)
    (h : ∀ f, δ f = 0 ↔ ∀ i, f (e i) = 0) : Module.finrank k (LinearMap.range δ) = d := by
  have hk : LinearMap.ker δ = LinearMap.ker (LinearMap.funLeft k k e) := by
    ext f
    simp only [LinearMap.mem_ker, h, funext_iff, LinearMap.funLeft_apply, Pi.zero_apply]
  have a := LinearMap.finrank_range_add_finrank_ker δ
  have b := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft k k e)
  rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective k k e he), finrank_top,
    Module.finrank_fin_fun, ← hk] at b
  omega

lemma pCT (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) : pInv (mu11CT k m n hm hn) = 3 := by
  have h3 : 3 ≤ m + n - 1 := by omega
  refine fr (Fin.castLE h3) (Fin.castLE_injective h3) _ ?_ ?_
  · rintro w ⟨x, y, rfl⟩ t ht
    have : 3 ≤ t.val := by
      by_contra hc
      exact ht ⟨t.val, by omega⟩ (by ext; simp)
    have a : t.val ≠ 0 := by omega
    have b : t.val ≠ 1 := by omega
    have c : t.val ≠ 2 := by omega
    simp [mu11CT, a, b, c]
  · intro i
    have key : ∀ (a b : Fin m) (j : Fin 3),
        mu11CT k m n hm hn (Pi.single a 1) (Pi.single b 1) = Pi.single (Fin.castLE h3 j) 1 →
        Pi.single (Fin.castLE h3 j) 1 ∈ {w | ∃ x y, mu11CT k m n hm hn x y = w} :=
      fun a b j h => ⟨_, _, h⟩
    fin_cases i
    · refine key ⟨1, by omega⟩ ⟨2, by omega⟩ _ ?_
      funext t
      simp [mu11CT, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> (try intros) <;> first | omega | simp_all
    · refine key ⟨2, by omega⟩ ⟨0, by omega⟩ _ ?_
      funext t
      simp [mu11CT, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> (try intros) <;> first | omega | simp_all
    · refine key ⟨0, by omega⟩ ⟨1, by omega⟩ _ ?_
      funext t
      simp [mu11CT, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> (try intros) <;> first | omega | simp_all

end OMA_H_S

open OMA.S_arxiv_2303_13687 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13687.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨valid _ _ ?_ ?_ ?_, pCT _ _ _ _, ?_, ?_⟩
    · intro x; funext t; simp [mu11CT]; split_ifs <;> ring
    · intro x y; funext t; simp [mu11CT]; split_ifs <;> ring
    · intro x y z; funext t; simp [mu11CT, mu12C]; ring
    · refine fr (d := 1) id Function.injective_id _ ?_ ?_
      · intro w _ t ht
        exact absurd (Subsingleton.elim _ _) (ht t)
      · intro i
        refine ⟨Pi.single 0 1, Pi.single 0 1, ?_⟩
        funext t
        have : t = i := Subsingleton.elim _ _
        subst this
        simp [mu12C, Pi.single_apply]
    · refine rk (d := 3) id Function.injective_id _ fun f => ⟨fun h i => ?_, fun h => ?_⟩
      · have := congrFun (LinearMap.congr_fun h (Pi.single i 1)) 0
        fin_cases i <;> simpa [deltaMap, mu12C, Pi.single_apply] using this
      · have : f = 0 := funext h
        simp [this]
  · intro m n hm hn
    refine ⟨valid _ _ ?_ ?_ ?_, pCT _ _ _ _, ?_, ?_⟩
    · intro x; funext t; simp [mu11CT]; split_ifs <;> ring
    · intro x y; funext t; simp [mu11CT]; split_ifs <;> ring
    · intro x y z; simp
    · have : Submodule.span k {w : Fin n → k | ∃ (x : Fin m → k) (f : Fin (m+n-1) → k), (0 : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k)) x f = w} = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro w ⟨x, f, rfl⟩
        rfl
      unfold qInv
      rw [this, finrank_bot]
    · have : deltaMap (0 : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k)) = 0 := by
        ext; simp [deltaMap]
      unfold rInv
      rw [this, LinearMap.range_zero, finrank_bot]
  · intro m n hm hn hmn
    refine ⟨valid _ _ ?_ ?_ ?_, ?_, ?_, ?_⟩
    · intro x; funext t; simp [mu11B]; intros; ring
    · intro x y; funext t; simp [mu11B]; split_ifs <;> ring
    · intro x y z; funext t; simp [mu11B, mu12B]
    · refine fr (d := 1) (fun _ => ⟨2, by omega⟩) (fun a b _ => Subsingleton.elim _ _) _ ?_ ?_
      · rintro w ⟨x, y, rfl⟩ t ht
        have : t.val ≠ 2 := fun h => ht 0 (by ext; exact h.symm)
        simp [mu11B, this]
      · intro i
        refine ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1, ?_⟩
        funext t
        simp [mu11B, Pi.single_apply, Fin.ext_iff]
    · refine fr (d := 1) (fun _ => ⟨0, by omega⟩) (fun a b _ => Subsingleton.elim _ _) _ ?_ ?_
      · rintro w ⟨x, y, rfl⟩ t ht
        have : t.val ≠ 0 := fun h => ht 0 (by ext; exact h.symm)
        simp [mu12B, this]
      · intro i
        refine ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨0, by omega⟩ 1, ?_⟩
        funext t
        simp [mu12B, Pi.single_apply, Fin.ext_iff]
    · have h2 : 2 ≤ m + n - 1 := by omega
      refine rk (d := 2) (Fin.castLE h2) (Fin.castLE_injective h2) _ fun f => ⟨fun h i => ?_, fun h => ?_⟩
      · have := congrFun (LinearMap.congr_fun h (Pi.single ⟨i.val, by omega⟩ 1)) ⟨0, by omega⟩
        fin_cases i <;> simpa [deltaMap, mu12B, Pi.single_apply, Fin.ext_iff, Fin.castLE] using this
      · have a : f ⟨0, by omega⟩ = 0 := h 0
        have b : f ⟨1, by omega⟩ = 0 := h 1
        ext x j
        simp [deltaMap, mu12B, a, b]
  · intro m n r hr2 hrm hn
    refine ⟨valid _ _ ?_ ?_ ?_, ?_, ?_, ?_⟩
    · intro x; simp
    · intro x y; simp
    · intro x y z; simp
    · have : Submodule.span k {w : Fin (m+n-1) → k | ∃ (x y : Fin m → k), (0 : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k)) x y = w} = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro w ⟨x, f, rfl⟩
        rfl
      unfold pInv
      rw [this, finrank_bot]
    · refine fr (d := 1) (fun _ => ⟨0, by omega⟩) (fun a b _ => Subsingleton.elim _ _) _ ?_ ?_
      · rintro w ⟨x, y, rfl⟩ t ht
        have : t.val ≠ 0 := fun h => ht 0 (by ext; exact h.symm)
        simp [mu12G, this]
      · intro i
        refine ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨0, by omega⟩ 1, ?_⟩
        funext t
        have e1 : (Pi.single ⟨0, by omega⟩ 1 : Fin m → k) = Pi.single ⟨0, by omega⟩ 1 := rfl
        by_cases ht : t.val = 0
        · have : t = ⟨0, by omega⟩ := Fin.ext ht
          rw [this]
          simp only [mu12G, LinearMap.mk₂_apply, if_true, Pi.single_eq_same]
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · have : 0 < r := by omega
            simp [this]
          · intro b _ hb
            simp [hb]
          · simp
        · have : t ≠ ⟨0, by omega⟩ := fun h => ht (by rw [h])
          simp [mu12G, ht, this]
    · have h2 : r ≤ m + n - 1 := by omega
      refine rk (d := r) (Fin.castLE h2) (Fin.castLE_injective h2) _ fun f => ⟨fun h i => ?_, fun h => ?_⟩
      · have := congrFun (LinearMap.congr_fun h (Pi.single ⟨i.val, by omega⟩ 1)) ⟨0, by omega⟩
        simp only [deltaMap, LinearMap.flip_apply, mu12G, LinearMap.mk₂_apply, if_true,
          LinearMap.zero_apply, Pi.zero_apply] at this
        rw [Finset.sum_eq_single ⟨i.val, by omega⟩] at this
        · simpa [i.isLt, Fin.castLE] using this
        · intro b _ hb
          simp [hb]
        · simp
      · ext x j
        simp only [deltaMap, LinearMap.flip_apply, mu12G, LinearMap.mk₂_apply,
          LinearMap.zero_apply, Pi.zero_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single]
        split_ifs
        · apply Finset.sum_eq_zero
          intro b _
          split_ifs with hb
          · have : f ⟨b.val, by omega⟩ = 0 := h ⟨b.val, hb⟩
            rw [this, mul_zero]
          · rfl
        · rfl
  · intro m n p q hp hn hqn hpq
    refine ⟨valid _ _ ?_ ?_ ?_, ?_, ?_, ?_⟩
    · intro x; funext t; simp [mu11H]; intros; ring
    · intro x y; funext t; simp [mu11H]; split_ifs <;> ring
    · intro x y z; funext t; simp [mu11H, mu12H]
    · have h2 : p ≤ m + n - 1 := by omega
      refine fr (d := p) (Fin.castLE h2) (Fin.castLE_injective h2) _ ?_ ?_
      · rintro w ⟨x, y, rfl⟩ t ht
        have : ¬ t.val < p := fun h => ht ⟨t.val, h⟩ (by ext; simp)
        simp [mu11H, this]
      · intro i
        refine ⟨Pi.single ⟨i.val, by omega⟩ 1, Pi.single ⟨p, by omega⟩ 1, ?_⟩
        funext t
        have hi := i.isLt
        have a : p ≠ i.val := by omega
        have b : i.val ≠ p := by omega
        simp [mu11H, Pi.single_apply, Fin.ext_iff, a, b] <;> (try split_ifs) <;> (try intros) <;> first | omega | simp_all
    · refine fr (d := q) (Fin.castLE hqn) (Fin.castLE_injective hqn) _ ?_ ?_
      · rintro w ⟨x, y, rfl⟩ t ht
        have : ¬ t.val < q := fun h => ht ⟨t.val, h⟩ (by ext; simp)
        simp [mu12H, this]
      · intro i
        have hi := i.isLt
        refine ⟨Pi.single ⟨p, by omega⟩ 1, Pi.single ⟨p + i.val, by omega⟩ 1, ?_⟩
        funext t
        simp [mu12H, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> (try intros) <;> first | omega | simp_all
    · have h2 : ∀ i : Fin q, p + i.val < m + n - 1 := fun i => by omega
      refine rk (d := q) (fun i => ⟨p + i.val, h2 i⟩) (fun a b h => by
        simp [Fin.ext_iff] at h ⊢; omega) _ fun f => ⟨fun h i => ?_, fun h => ?_⟩
      · have := congrFun (LinearMap.congr_fun h (Pi.single ⟨p, by omega⟩ 1)) ⟨i.val, by omega⟩
        simpa [deltaMap, mu12H] using this
      · ext x j
        simp [deltaMap, mu12H]
        intro a
        exact Or.inr (h ⟨j.val, a⟩)
