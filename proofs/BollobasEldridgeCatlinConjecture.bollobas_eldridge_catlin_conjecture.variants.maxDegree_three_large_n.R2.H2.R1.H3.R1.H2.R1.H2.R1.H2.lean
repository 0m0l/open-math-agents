import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Host side of the two-set case when the dense half is not almost split. Layout of the two sparse
classes, explicit gadgets for moved vertices and exceptional host vertices, a perfect matching of the
rest of the dense half (Tutte), then minimum-conflict switching.
-/

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2
open Finset
open OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1 (tutte_dich exists_sw label_perm conj_perm pairing even_of_inv)

set_option maxHeartbeats 3200000 in
/-- Minimum-conflict switching of units. `μ` pairs guest vertices, `ν` pairs host vertices, `Z` is
fixed, `R` is the relation of classes between which free guest edges run. -/
theorem switch2 {n : ℕ} (F G : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel G.Adj]
    (c b : Fin n → Fin 4) (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] (hRs : ∀ i j, R i j → R j i)
    (hRi : ∀ i, ¬ R i i) (μ ν : Fin n → Fin n)
    (Z : Finset (Fin n)) (σ₀ : Equiv.Perm (Fin n)) (e : ℕ) (a : Fin 4 → ℕ)
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3)
    (hμ : ∀ u, μ (μ u) = u) (hcμ : ∀ u, c (μ u) = c u)
    (hfix : ∀ u w, c u = c w → u ∉ Z → w ∉ Z → (μ u = u ↔ μ w = w))
    (hσμ : ∀ u, σ₀ (μ u) = ν (σ₀ u)) (hZμ : ∀ u ∈ Z, μ u ∈ Z)
    (hν : ∀ u, u ∉ Z → ¬ G.Adj (σ₀ u) (ν (σ₀ u)))
    (hcb : ∀ u, b (σ₀ u) = c u)
    (hZZ : ∀ u ∈ Z, ∀ v ∈ Z, F.Adj u v → ¬ G.Adj (σ₀ u) (σ₀ v))
    (hbi : ∀ u v, F.Adj u v → u ∉ Z → R (c u) (c v) ∨ v = μ u)
    (htyp : ∀ u, u ∉ Z → ∀ i, R i (c u) → (univ.filter fun x => G.Adj (σ₀ u) x ∧ b x = i).card ≤ e)
    (hexc : ∀ u, u ∉ Z → ∑ q ∈ Z.filter (fun q => F.Adj u q ∧ R (c u) (c q)),
      (univ.filter fun x => G.Adj (σ₀ q) x ∧ b x = c u).card ≤ a (c u))
    (hsize : ∀ u, u ∉ Z → Z.card + 1 + a (c u) + 30 * e < (univ.filter fun w => c w = c u).card)
    (ha : ∀ u, u ∉ Z → μ u = u ∨ a (c u) = 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ u v, F.Adj u v → ¬ G.Adj (σ u) (σ v) := by
  classical
  let Q : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun σ => (∀ u, b (σ u) = c u) ∧ (∀ u ∈ Z, σ u = σ₀ u) ∧ ∀ u, σ (μ u) = ν (σ u)
  let bad : Equiv.Perm (Fin n) → Finset (Fin n × Fin n) := fun σ =>
    univ.filter fun p => F.Adj p.1 p.2 ∧ G.Adj (σ p.1) (σ p.2)
  have hQ : Q.Nonempty := ⟨σ₀, by simp [Q, hcb, hσμ]⟩
  obtain ⟨σ, hσQ, hmin⟩ := exists_min_image Q (fun τ => (bad τ).card) hQ
  obtain ⟨hσb, hσZ, hσν⟩ := (mem_filter.1 hσQ).2
  -- images of free vertices are images of free vertices under the first placement
  have hfree : ∀ u, u ∉ Z → ∃ u', u' ∉ Z ∧ σ₀ u' = σ u ∧ c u' = c u := by
    intro u hu
    refine ⟨σ₀.symm (σ u), fun h => hu ?_, σ₀.apply_symm_apply _, ?_⟩
    · have h4 := hσZ _ h
      rw [σ₀.apply_symm_apply] at h4
      rw [← σ.injective h4]; exact h
    · rw [← hcb, σ₀.apply_symm_apply, hσb]
  have htyp' : ∀ u, u ∉ Z → ∀ i, R i (c u) → (univ.filter fun w => G.Adj (σ u) (σ w) ∧ c w = i).card ≤ e := by
    intro u hu i hi
    obtain ⟨u', h1, h2, h3⟩ := hfree u hu
    have h := htyp u' h1 i (by rw [h3]; exact hi)
    rw [h2] at h
    refine le_trans (le_of_eq ?_) h
    refine card_bij (fun w _ => σ w) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro w hw; simpa [hσb] using hw
    · intro y hy
      refine ⟨σ.symm y, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] at hy ⊢
      exact ⟨hy.1, by rw [← hσb, Equiv.apply_symm_apply]; exact hy.2⟩
  have hν' : ∀ u, u ∉ Z → ¬ G.Adj (σ u) (σ (μ u)) := by
    intro u hu
    obtain ⟨u', h1, h2, -⟩ := hfree u hu
    rw [hσν, ← h2]
    exact hν u' h1
  have hμZ : ∀ u, u ∉ Z → μ u ∉ Z := fun u hu h => hu (by rw [← hμ u]; exact hZμ _ h)
  -- vertices blocked by the neighbours of `z`
  have hB1 : ∀ z, z ∉ Z → ((univ.filter fun q => F.Adj z q ∧ R (c z) (c q)).biUnion fun q =>
      univ.filter fun w => G.Adj (σ q) (σ w) ∧ c w = c z).card ≤ 3 * e + a (c z) := by
    intro z hz
    refine card_biUnion_le.trans ?_
    rw [← sum_filter_add_sum_filter_not _ (fun q => q ∈ Z), add_comm]
    refine Nat.add_le_add ?_ ?_
    · calc _ ≤ ∑ _q ∈ (univ.filter fun q => F.Adj z q ∧ R (c z) (c q)).filter (fun q => ¬ q ∈ Z), e := by
            refine sum_le_sum fun q hq => ?_
            obtain ⟨h1, h2⟩ := mem_filter.1 hq
            exact htyp' q h2 (c z) (mem_filter.1 h1).2.2
        _ ≤ 3 * e := by
            rw [sum_const, smul_eq_mul]
            refine Nat.mul_le_mul_right _ (le_trans (card_le_card ?_) (hF z))
            intro q hq
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hq).1).2.1⟩
    · refine le_trans (le_of_eq ?_) (hexc z hz)
      refine sum_congr ?_ fun q hq => ?_
      · ext q; simp only [mem_filter, mem_univ, true_and]; tauto
      · rw [hσZ q (mem_filter.1 hq).1]
        refine card_bij (fun w _ => σ w) ?_ (fun _ _ _ _ h => σ.injective h) ?_
        · intro w hw; simpa [hσb] using hw
        · intro y hy
          refine ⟨σ.symm y, ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] at hy ⊢
          exact ⟨hy.1, by rw [← hσb, Equiv.apply_symm_apply]; exact hy.2⟩
  have hB2 : ∀ z, z ∉ Z → ((univ.filter fun y => G.Adj (σ z) (σ y) ∧ R (c y) (c z)).biUnion fun y =>
      univ.filter fun w => F.Adj y w).card ≤ 12 * e := by
    intro z hz
    refine (card_biUnion_le_card_mul _ _ 3 (fun y _ => hF y)).trans ?_
    have : (univ.filter fun y => G.Adj (σ z) (σ y) ∧ R (c y) (c z)).card ≤ 4 * e := by
      have h1 : (univ.filter fun y => G.Adj (σ z) (σ y) ∧ R (c y) (c z)) ⊆
          (univ.filter fun i => R i (c z)).biUnion fun i =>
            univ.filter fun y => G.Adj (σ z) (σ y) ∧ c y = i := by
        intro y hy
        simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hy ⊢
        exact ⟨c y, hy.2, hy.1, rfl⟩
      refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ e fun i hi =>
        htyp' z hz i (mem_filter.1 hi).2).trans (Nat.mul_le_mul_right _ ?_))
      exact (card_le_univ _).trans (by simp)
    omega
  have hpre : ∀ S : Finset (Fin n), (univ.filter fun w => μ w ∈ S).card = S.card := by
    intro S
    refine card_bij (fun w _ => μ w) ?_ ?_ ?_
    · intro w hw; simpa using hw
    · intro x _ y _ h; rw [← hμ x, h, hμ]
    · intro y hy; exact ⟨μ y, by simpa [hμ] using hy, hμ y⟩
  refine ⟨σ, ?_⟩
  have key : ∀ u v, u ∉ Z → F.Adj u v → ¬ G.Adj (σ u) (σ v) := by
    intro u v huZ huv hG
    have huZ' := hμZ u huZ
    have hRuv : R (c u) (c v) := by
      rcases hbi u v huv huZ with h | h
      · exact h
      · rw [h] at hG; exact absurd hG (hν' u huZ)
    set A1 : Fin n → Finset (Fin n) := fun z => (univ.filter fun q => F.Adj z q ∧ R (c z) (c q)).biUnion fun q =>
      univ.filter fun w => G.Adj (σ q) (σ w) ∧ c w = c z with hA1
    set A2 : Fin n → Finset (Fin n) := fun z => (univ.filter fun y => G.Adj (σ z) (σ y) ∧ R (c y) (c z)).biUnion fun y =>
      univ.filter fun w => F.Adj y w with hA2
    have hex : ∃ w, c w = c u ∧ w ∉ Z ∧ w ≠ μ u ∧ w ∉ A1 u ∧ w ∉ A2 u ∧ μ w ∉ A1 (μ u) ∧ μ w ∉ A2 (μ u) := by
      by_contra hno
      push Not at hno
      have b1 := hB1 u huZ
      have b2 := hB2 u huZ
      have hs := hsize u huZ
      change (A1 u).card ≤ _ at b1
      change (A2 u).card ≤ _ at b2
      rcases ha u huZ with hfx | ha0
      · have hsub : (univ.filter fun w => c w = c u) ⊆ Z ∪ (A1 u ∪ A2 u) ∪ {u} := by
          intro w hw
          have hw := (mem_filter.1 hw).2
          by_contra hn
          simp only [mem_union, mem_singleton, not_or] at hn
          obtain ⟨⟨n1, n2, n3⟩, n4⟩ := hn
          have hwf := (hfix u w hw.symm huZ n1).1 hfx
          have h9 := hno w hw n1 (by rw [hfx]; exact n4) n2 n3
          rw [hwf, hfx] at h9
          exact n3 (h9 n2)
        have h3 := card_le_card hsub
        have k1 := card_union_le (Z ∪ (A1 u ∪ A2 u)) {u}
        have k2 := card_union_le Z (A1 u ∪ A2 u)
        have k3 := card_union_le (A1 u) (A2 u)
        have c1 : ({u} : Finset (Fin n)).card = 1 := card_singleton _
        omega
      have hsub : (univ.filter fun w => c w = c u) ⊆ Z ∪ ({μ u} ∪ (A1 u ∪ (A2 u ∪
          ((univ.filter fun w => μ w ∈ A1 (μ u)) ∪ (univ.filter fun w => μ w ∈ A2 (μ u)))))) := by
        intro w hw
        have hw := (mem_filter.1 hw).2
        by_contra hn
        simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and, not_or] at hn
        obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn
        exact n6 (hno w hw n1 n2 n3 n4 n5)
      have h3 := card_le_card hsub
      have k1 := card_union_le Z ({μ u} ∪ (A1 u ∪ (A2 u ∪
          ((univ.filter fun w => μ w ∈ A1 (μ u)) ∪ (univ.filter fun w => μ w ∈ A2 (μ u))))))
      have k2 := card_union_le {μ u} (A1 u ∪ (A2 u ∪
          ((univ.filter fun w => μ w ∈ A1 (μ u)) ∪ (univ.filter fun w => μ w ∈ A2 (μ u)))))
      have k3 := card_union_le (A1 u) (A2 u ∪
          ((univ.filter fun w => μ w ∈ A1 (μ u)) ∪ (univ.filter fun w => μ w ∈ A2 (μ u))))
      have k4 := card_union_le (A2 u)
          ((univ.filter fun w => μ w ∈ A1 (μ u)) ∪ (univ.filter fun w => μ w ∈ A2 (μ u)))
      have k5 := card_union_le (univ.filter fun w => μ w ∈ A1 (μ u)) (univ.filter fun w => μ w ∈ A2 (μ u))
      rw [hpre, hpre] at k5
      have b3 := hB1 (μ u) huZ'
      have b4 := hB2 (μ u) huZ'
      have hcm := hcμ u
      have c1 : ({μ u} : Finset (Fin n)).card = 1 := card_singleton _
      change (A1 (μ u)).card ≤ _ at b3
      change (A2 (μ u)).card ≤ _ at b4
      rw [hcm] at b3
      omega
    obtain ⟨w, hwc, hwZ, hwμ, hw1, hw2, hw3, hw4⟩ := hex
    have hwZ' := hμZ w hwZ
    have hwu : w ≠ u := by
      rintro rfl
      exact hw1 (mem_biUnion.2 ⟨v, by simp [huv, hRuv], by simpa using hG.symm⟩)
    obtain ⟨s, s1, s2, s3, s4, s5, s6⟩ := exists_sw μ hμ u w hwu hwμ (hfix u w hwc.symm huZ hwZ)
    have hsc : ∀ x, c (s x) = c x := by
      intro x
      by_cases a1 : x = u
      · rw [a1, s1, hwc]
      by_cases a2 : x = w
      · rw [a2, s2, hwc]
      by_cases a3 : x = μ u
      · rw [a3, s3, hcμ, hcμ, hwc]
      by_cases a4 : x = μ w
      · rw [a4, s4, hcμ, hcμ, hwc]
      rw [s5 x a1 a2 a3 a4]
    let τ : Equiv.Perm (Fin n) := s.trans σ
    have hτ : ∀ x, τ x = σ (s x) := fun x => rfl
    have hsR : ∀ q, R (c u) (c q) → s q = q := by
      intro q hq
      refine s5 q ?_ ?_ ?_ ?_ <;> rintro rfl
      · exact hRi _ hq
      · rw [hwc] at hq; exact hRi _ hq
      · rw [hcμ] at hq; exact hRi _ hq
      · rw [hcμ, hwc] at hq; exact hRi _ hq
    have hτQ : τ ∈ Q := by
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩
      · intro x; rw [hτ, hσb, hsc]
      · intro x hx
        rw [hτ, s5 x (fun h => huZ (h ▸ hx)) (fun h => hwZ (h ▸ hx)) (fun h => huZ' (h ▸ hx))
          (fun h => hwZ' (h ▸ hx)), hσZ x hx]
      · intro x; rw [hτ, hτ, s6, hσν]
    have good : ∀ z, (z = u ∨ z = w ∨ z = μ u ∨ z = μ w) → ∀ q, F.Adj z q → ¬ G.Adj (τ z) (τ q) := by
      intro z hz q hq hGq
      have hzZ : z ∉ Z := by rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hzc : c z = c u := by
        rcases hz with rfl | rfl | rfl | rfl
        · rfl
        · exact hwc
        · exact hcμ _
        · rw [hcμ]; exact hwc
      have hsz : s z ∉ Z := by
        rcases hz with rfl | rfl | rfl | rfl
        · rw [s1]; exact hwZ
        · rw [s2]; exact huZ
        · rw [s3]; exact hwZ'
        · rw [s4]; exact huZ'
      rcases hbi z q hq hzZ with h | h
      · rw [hzc] at h
        rw [hτ, hτ, hsR q h] at hGq
        rcases hz with rfl | rfl | rfl | rfl
        · rw [s1] at hGq
          exact hw1 (mem_biUnion.2 ⟨q, by simp [hq, h], by simp [hGq.symm, hwc]⟩)
        · rw [s2] at hGq
          exact hw2 (mem_biUnion.2 ⟨q, by simp [hGq, hRs _ _ h], by simp [hq.symm]⟩)
        · rw [s3] at hGq
          exact hw3 (mem_biUnion.2 ⟨q, by simp [hq, hcμ, h], by simp [hGq.symm, hcμ, hwc]⟩)
        · rw [s4] at hGq
          exact hw4 (mem_biUnion.2 ⟨q, by simp [hGq, hcμ, hRs _ _ h], by simp [hq.symm]⟩)
      · rw [h, hτ, hτ, s6] at hGq
        exact hν' _ hsz hGq
    have hlt : (bad τ).card < (bad σ).card := by
      refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨(u, v), ?_, ?_⟩)
      · rintro ⟨p, q⟩ hpq
        simp only [bad, mem_filter, mem_univ, true_and] at hpq ⊢
        have hp : s p = p := by
          refine s5 p ?_ ?_ ?_ ?_ <;> intro h <;> exact good p (by tauto) q hpq.1 hpq.2
        have hq : s q = q := by
          refine s5 q ?_ ?_ ?_ ?_ <;> intro h <;> exact good q (by tauto) p hpq.1.symm hpq.2.symm
        rw [hτ, hτ, hp, hq] at hpq
        exact hpq
      · simp [bad, huv, hG]
      · intro h
        simp only [bad, mem_filter, mem_univ, true_and] at h
        exact good u (Or.inl rfl) v h.1 h.2
    exact absurd (hmin τ hτQ) (not_le.2 hlt)
  intro u v huv
  by_cases hu : u ∈ Z
  · by_cases hv : v ∈ Z
    · rw [hσZ u hu, hσZ v hv]; exact hZZ u hu v hv huv
    · exact fun h => key v u hv huv.symm h.symm
  · exact key u v hu huv



set_option maxHeartbeats 1600000 in
/-- Explicit placement of `Z`, a pairing of the free part of the host class 2 by host edges, and
the counting bounds give an embedding. -/
theorem finish {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (c b : Fin n → Fin 4) (Z : Finset (Fin n)) (φ ν : Fin n → Fin n) (e : ℕ) (a : Fin 4 → ℕ)
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3)
    (hcnt : ∀ i, (univ.filter fun u => c u = i).card = (univ.filter fun x => b x = i).card)
    (hφ : ∀ z ∈ Z, b (φ z) = c z) (hφi : ∀ z ∈ Z, ∀ z' ∈ Z, φ z = φ z' → z = z')
    (hφH : ∀ u ∈ Z, ∀ v ∈ Z, F.Adj u v → H.Adj (φ u) (φ v))
    (hc : ∀ u v, F.Adj u v → u ∉ Z → c u = c v → c u = 2 ∧ v ∉ Z)
    (hc2 : ∀ u v w, u ∉ Z → c u = 2 → c v = 2 → c w = 2 → F.Adj u v → F.Adj u w → v = w)
    (hν : ∀ x, b x = 2 → x ∉ Z.image φ → b (ν x) = 2 ∧ ν x ∉ Z.image φ ∧ ν (ν x) = x ∧ H.Adj x (ν x))
    (htyp : ∀ x, x ∉ Z.image φ → ∀ i, i ≠ b x → (univ.filter fun y => Hᶜ.Adj x y ∧ b y = i).card ≤ e)
    (hexc : ∀ u, u ∉ Z → ∑ q ∈ Z.filter (fun q => F.Adj u q ∧ c u ≠ c q),
      (univ.filter fun x => Hᶜ.Adj (φ q) x ∧ b x = c u).card ≤ a (c u))
    (hsize : ∀ u, u ∉ Z → Z.card + 1 + a (c u) + 30 * e < (univ.filter fun w => c w = c u).card)
    (ha : a 2 = 0) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  set Zh := Z.image φ with hZh
  let cL : Fin n → Fin 4 ⊕ Fin n := fun u => if u ∈ Z then Sum.inr (φ u) else Sum.inl (c u)
  let bL : Fin n → Fin 4 ⊕ Fin n := fun x => if x ∈ Zh then Sum.inr x else Sum.inl (b x)
  have cLi : ∀ u i, cL u = Sum.inl i ↔ u ∉ Z ∧ c u = i := by
    intro u i; by_cases h : u ∈ Z <;> simp [cL, h]
  have cLr : ∀ u x, cL u = Sum.inr x ↔ u ∈ Z ∧ φ u = x := by
    intro u i; by_cases h : u ∈ Z <;> simp [cL, h]
  have bLi : ∀ u i, bL u = Sum.inl i ↔ u ∉ Zh ∧ b u = i := by
    intro u i; by_cases h : u ∈ Zh <;> simp [bL, h]
  have bLr : ∀ u x, bL u = Sum.inr x ↔ u ∈ Zh ∧ u = x := by
    intro u i; by_cases h : u ∈ Zh <;> simp [bL, h]
  have hfree : ∀ i, (univ.filter fun u => u ∉ Z ∧ c u = i).card = (univ.filter fun x => x ∉ Zh ∧ b x = i).card := by
    intro i
    have h1 : (univ.filter fun u => c u = i).card =
        (Z.filter fun u => c u = i).card + (univ.filter fun u => u ∉ Z ∧ c u = i).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro u hu hu'
        exact (mem_filter.1 hu').2.1 (mem_filter.1 hu).1
    have h2 : (univ.filter fun u => b u = i).card =
        (Zh.filter fun u => b u = i).card + (univ.filter fun u => u ∉ Zh ∧ b u = i).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro u hu hu'
        exact (mem_filter.1 hu').2.1 (mem_filter.1 hu).1
    have h3 : (Z.filter fun u => c u = i).card = (Zh.filter fun u => b u = i).card := by
      refine card_bij (fun u _ => φ u) ?_ ?_ ?_
      · intro u hu
        obtain ⟨x, y⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨mem_image_of_mem _ x, by rw [hφ u x, y]⟩
      · intro u hu v hv h
        exact hφi u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 h
      · intro x hx
        obtain ⟨x1, x2⟩ := mem_filter.1 hx
        obtain ⟨u, hu, rfl⟩ := mem_image.1 x1
        exact ⟨u, mem_filter.2 ⟨hu, by rw [← hφ u hu, x2]⟩, rfl⟩
    have := hcnt i
    omega
  obtain ⟨σ₁, hσ₁⟩ := label_perm cL bL (by
    rintro (i | y)
    · simp only [cLi, bLi]; exact hfree i
    · simp only [cLr, bLr]
      by_cases hy : y ∈ Zh
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        have e1 : (univ.filter fun u => u ∈ Z ∧ φ u = φ z) = {z} := by
          ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩; exact hφi u h1 z hz h2
          · rintro rfl; exact ⟨hz, rfl⟩
        have e2 : (univ.filter fun u => u ∈ Zh ∧ u = φ z) = {φ z} := by
          ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro rfl; exact ⟨hy, rfl⟩
        rw [e1, e2, card_singleton, card_singleton]
      · have e1 : (univ.filter fun u => u ∈ Z ∧ φ u = y) = ∅ := by
          ext u; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hy (mem_image_of_mem _ h1)
        have e2 : (univ.filter fun u => u ∈ Zh ∧ u = y) = ∅ := by
          ext u; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hy h1
        rw [e1, e2])
  -- host pairing
  let ν' : Fin n → Fin n := fun x => if b x = 2 ∧ x ∉ Zh then ν x else x
  have ν1 : ∀ x, b x = 2 → x ∉ Zh → ν' x = ν x := fun x h1 h2 => if_pos ⟨h1, h2⟩
  have ν2 : ∀ x, ¬ (b x = 2 ∧ x ∉ Zh) → ν' x = x := fun x h => if_neg h
  have ν3 : ∀ x, ν' (ν' x) = x := by
    intro x
    by_cases h : b x = 2 ∧ x ∉ Zh
    · obtain ⟨h1, h2, h3, h4⟩ := hν x h.1 h.2
      rw [ν1 x h.1 h.2, ν1 _ h1 h2, h3]
    · rw [ν2 x h, ν2 x h]
  -- guest pairing
  let S0 : Finset (Fin n) := univ.filter fun u => u ∉ Z ∧ c u = 2
  have mS0 : ∀ u, u ∈ S0 ↔ u ∉ Z ∧ c u = 2 := by intro u; simp [S0]
  have hS0 : Even S0.card := by
    have : S0.card = (univ.filter fun x => x ∉ Zh ∧ b x = 2).card := hfree 2
    rw [this]
    refine even_of_inv _ ν fun x hx => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    obtain ⟨a1, a2, a3, a4⟩ := hν x h2 h1
    exact ⟨mem_filter.2 ⟨mem_univ _, a2, a1⟩, a3, fun h => a4.ne h.symm⟩
  let T0 := S0.filter fun u => ∃ v, F.Adj u v ∧ c v = 2
  have hp : ∀ u, ∃ v, u ∈ T0 → F.Adj u v ∧ c v = 2 := by
    intro u
    by_cases h : u ∈ T0
    · obtain ⟨v, hv⟩ := (mem_filter.1 h).2; exact ⟨v, fun _ => hv⟩
    · exact ⟨u, fun h' => absurd h' h⟩
  choose p hp using hp
  have hpT : ∀ u ∈ T0, p u ∈ T0 ∧ p (p u) = u ∧ p u ≠ u := by
    intro u hu
    obtain ⟨h1, h2⟩ := (mS0 u).1 (mem_filter.1 hu).1
    obtain ⟨h3, h4⟩ := hp u hu
    have h5 := (hc u (p u) h3 h1 (h2.trans h4.symm)).2
    have h6 : p u ∈ T0 := mem_filter.2 ⟨(mS0 _).2 ⟨h5, h4⟩, u, h3.symm, h2⟩
    obtain ⟨h7, h8⟩ := hp _ h6
    exact ⟨h6, hc2 (p u) _ _ h5 h4 h8 h2 h7 h3.symm, h3.ne'⟩
  have hT0 : Even T0.card := even_of_inv T0 p hpT
  have hS1 : Even (S0 \ T0).card := by
    have h := card_sdiff_add_card_eq_card (filter_subset (fun u => ∃ v, F.Adj u v ∧ c v = 2) S0)
    change (S0 \ T0).card + T0.card = _ at h
    rw [← h] at hS0
    exact (Nat.even_add.1 hS0).2 hT0
  obtain ⟨m, hm⟩ := hS1
  obtain ⟨μ₁, m1, m2, m3⟩ := pairing m (S0 \ T0) (by omega)
  let μ : Fin n → Fin n := fun u => if u ∈ T0 then p u else μ₁ u
  have μT : ∀ u, u ∈ T0 → μ u = p u := fun u h => if_pos h
  have μN : ∀ u, u ∉ T0 → μ u = μ₁ u := fun u h => if_neg h
  have μO : ∀ u, u ∉ S0 → μ u = u := by
    intro u h
    rw [μN u fun h' => h (mem_filter.1 h').1, m3 u fun h' => h (mem_sdiff.1 h').1]
  have μS : ∀ u ∈ S0, μ u ∈ S0 ∧ μ u ≠ u := by
    intro u hu
    by_cases h : u ∈ T0
    · rw [μT u h]; exact ⟨(mem_filter.1 (hpT u h).1).1, (hpT u h).2.2⟩
    · rw [μN u h]
      have := m2 u (mem_sdiff.2 ⟨hu, h⟩)
      exact ⟨(mem_sdiff.1 this.1).1, this.2⟩
  have hμ : ∀ u, μ (μ u) = u := by
    intro u
    by_cases h : u ∈ T0
    · rw [μT u h, μT _ (hpT u h).1, (hpT u h).2.1]
    · rw [μN u h]
      have : μ₁ u ∉ T0 := by
        by_cases hu : u ∈ S0 \ T0
        · exact (mem_sdiff.1 (m2 u hu).1).2
        · rw [m3 u hu]; exact h
      rw [μN _ this, m1]
  have hfixμ : ∀ u, μ u = u ↔ u ∉ S0 := fun u => ⟨fun h h' => (μS u h').2 h, μO u⟩
  have hfixν : ∀ x, ν' x = x ↔ ¬ (b x = 2 ∧ x ∉ Zh) := by
    intro x
    refine ⟨fun h h' => ?_, ν2 x⟩
    rw [ν1 x h'.1 h'.2] at h
    exact (hν x h'.1 h'.2).2.2.2.ne h.symm
  have hcLμ : ∀ u, cL (μ u) = cL u := by
    intro u
    by_cases h : u ∈ S0
    · have h1 := (mS0 _).1 h
      have h2 := (mS0 _).1 (μS u h).1
      rw [(cLi u 2).2 h1, (cLi _ 2).2 h2]
    · rw [μO u h]
  have hbLν : ∀ x, bL (ν' x) = bL x := by
    intro x
    by_cases h : b x = 2 ∧ x ∉ Zh
    · obtain ⟨h1, h2, -, -⟩ := hν x h.1 h.2
      rw [ν1 x h.1 h.2, (bLi x 2).2 ⟨h.2, h.1⟩, (bLi _ 2).2 ⟨h2, h1⟩]
    · rw [ν2 x h]
  obtain ⟨σ₀, hσL, hσμ⟩ := conj_perm cL bL μ ν' hμ ν3 hcLμ hbLν (by
    intro u x hux
    rw [hfixμ, hfixν, mS0, not_iff_not, and_comm (a := b x = 2), ← cLi, ← bLi, hux]) σ₁ hσ₁
  have hσZ : ∀ u ∈ Z, σ₀ u = φ u := by
    intro u hu
    have h := hσL u
    rw [(cLr u (φ u)).2 ⟨hu, rfl⟩] at h
    exact ((bLr _ _).1 h).2
  have hσN : ∀ u, u ∉ Z → σ₀ u ∉ Zh ∧ b (σ₀ u) = c u := by
    intro u hu
    have h := hσL u
    rw [(cLi u (c u)).2 ⟨hu, rfl⟩] at h
    exact (bLi _ _).1 h
  have hZμ : ∀ u ∈ Z, μ u = u := fun u hu => μO u fun h => ((mS0 u).1 h).1 hu
  obtain ⟨σ, hσ⟩ := switch2 F Hᶜ c b (fun i j => i ≠ j) (fun _ _ h => h.symm) (fun _ h => h rfl) μ ν' Z σ₀ e a hF hμ
    (by
      intro u
      by_cases h : u ∈ S0
      · rw [((mS0 _).1 (μS u h).1).2, ((mS0 _).1 h).2]
      · rw [μO u h])
    (by intro u w h h1 h2; rw [hfixμ, hfixμ, mS0, mS0, h]; tauto)
    hσμ (fun u hu => by rw [hZμ u hu]; exact hu)
    (by
      intro u hu h
      obtain ⟨h1, h2⟩ := hσN u hu
      by_cases h3 : c u = 2
      · rw [ν1 _ (h2.trans h3) h1] at h
        exact ((SimpleGraph.compl_adj _ _ _).1 h).2 (hν _ (h2.trans h3) h1).2.2.2
      · rw [ν2 _ (fun h' => h3 (h2.symm.trans h'.1))] at h
        exact Hᶜ.irrefl h)
    (by
      intro u
      by_cases h : u ∈ Z
      · rw [hσZ u h, hφ u h]
      · exact (hσN u h).2)
    (by
      intro u hu v hv huv h
      rw [hσZ u hu, hσZ v hv] at h
      exact ((SimpleGraph.compl_adj _ _ _).1 h).2 (hφH u hu v hv huv))
    (by
      intro u v huv hu
      by_cases h : c u = c v
      · right
        obtain ⟨h1, h2⟩ := hc u v huv hu h
        have hT : u ∈ T0 := mem_filter.2 ⟨(mS0 u).2 ⟨hu, h1⟩, v, huv, h ▸ h1⟩
        rw [μT u hT]
        obtain ⟨h3, h4⟩ := hp u hT
        exact hc2 u v (p u) hu h1 (h ▸ h1) h4 huv h3
      · exact Or.inl h)
    (by
      intro u hu i hi
      obtain ⟨h1, h2⟩ := hσN u hu
      exact htyp _ h1 i (by rw [h2]; exact hi))
    (by
      intro u hu
      refine le_trans (le_of_eq (sum_congr rfl fun q hq => ?_)) (hexc u hu)
      rw [hσZ q (mem_filter.1 hq).1])
    hsize (by
      intro u hu
      by_cases h : u ∈ S0
      · exact Or.inr (by rw [((mS0 u).1 h).2, ha])
      · exact Or.inl (μO u h))
  refine ⟨σ, σ.injective, fun v w hvw => ?_⟩
  by_contra hno
  exact hσ v w hvw ((SimpleGraph.compl_adj _ _ _).2 ⟨fun h => hvw.ne (σ.injective h), hno⟩)



theorem matching {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (P X : Finset (Fin n)) (Δ s : ℕ)
    (hdeg : ∀ y ∈ P, s ≤ (P.filter fun x => H.Adj y x).card)
    (hΔ : ∀ y ∈ P, (P.filter fun x => H.Adj y x).card ≤ Δ)
    (hsize : X.card + 2 * s + 2 * Δ < P.card) :
    ∀ t ≤ s, ∃ M : Finset (Fin n × Fin n), M.card = t ∧
      (∀ m ∈ M, m.1 ∈ P ∧ m.2 ∈ P ∧ H.Adj m.1 m.2 ∧ (m.1 ∉ X ∨ m.2 ∉ X)) ∧
      (∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → m.1 ≠ m'.1 ∧ m.1 ≠ m'.2 ∧ m.2 ≠ m'.1 ∧ m.2 ≠ m'.2) := by
  classical
  intro t
  induction t with
  | zero => intro _; exact ⟨∅, by simp⟩
  | succ t ih =>
    intro hts
    obtain ⟨M, hMc, hM1, hM2⟩ := ih (by omega)
    let T := M.image Prod.fst ∪ M.image Prod.snd
    have hT : T.card ≤ 2 * t := by
      have h1 := card_union_le (M.image Prod.fst) (M.image Prod.snd)
      have h2 : (M.image Prod.fst).card ≤ M.card := card_image_le
      have h3 : (M.image Prod.snd).card ≤ M.card := card_image_le
      change (M.image Prod.fst ∪ M.image Prod.snd).card ≤ _
      omega
    have hTP : T ⊆ P := by
      intro x hx
      rcases mem_union.1 hx with h | h
      · obtain ⟨m, hm, rfl⟩ := mem_image.1 h; exact (hM1 m hm).1
      · obtain ⟨m, hm, rfl⟩ := mem_image.1 h; exact (hM1 m hm).2.1
    have hex : ∃ y ∈ P, y ∉ X ∧ y ∉ T ∧ ∃ x ∈ P, x ∉ T ∧ H.Adj y x := by
      by_contra hno
      push Not at hno
      let R := (P \ X) \ T
      have hR : P.card ≤ R.card + X.card + T.card := by
        have h1 := le_card_sdiff X P
        have h2 := le_card_sdiff T (P \ X)
        change _ ≤ ((P \ X) \ T).card + _ + _
        omega
      have h1 : R.card * s ≤ T.card * Δ := by
        have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := R) (t := T) (fun y x => H.Adj y x)
        calc R.card * s = ∑ _y ∈ R, s := by simp
          _ ≤ ∑ y ∈ R, (T.bipartiteAbove (fun y x => H.Adj y x) y).card := by
            refine sum_le_sum fun y hy => ?_
            simp only [R, mem_sdiff] at hy
            refine (hdeg y hy.1.1).trans (card_le_card ?_)
            intro x hx
            rw [mem_filter] at hx
            rw [mem_bipartiteAbove]
            refine ⟨?_, hx.2⟩
            by_contra hxT
            exact hno y hy.1.1 hy.1.2 hy.2 x hx.1 hxT hx.2
          _ = ∑ x ∈ T, (R.bipartiteBelow (fun y x => H.Adj y x) x).card := h
          _ ≤ ∑ _x ∈ T, Δ := by
            refine sum_le_sum fun x hx => (card_le_card ?_).trans (hΔ x (hTP hx))
            intro y hy
            rw [mem_bipartiteBelow] at hy
            simp only [R, mem_sdiff] at hy
            exact mem_filter.2 ⟨hy.1.1.1, hy.2.symm⟩
          _ = T.card * Δ := by simp
      have h2 : T.card * Δ ≤ (2 * s) * Δ := Nat.mul_le_mul_right _ (by omega)
      have h3 : (2 * Δ + 1) * s ≤ R.card * s := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    obtain ⟨y, hyP, hyX, hyT, x, hxP, hxT, hyx⟩ := hex
    have hf : ∀ m ∈ M, m.1 ∈ T ∧ m.2 ∈ T := fun m hm =>
      ⟨mem_union_left _ (mem_image_of_mem _ hm), mem_union_right _ (mem_image_of_mem _ hm)⟩
    have hnew : ∀ m ∈ M, m.1 ≠ y ∧ m.1 ≠ x ∧ m.2 ≠ y ∧ m.2 ≠ x := by
      intro m hm
      obtain ⟨h1, h2⟩ := hf m hm
      exact ⟨fun h => hyT (h ▸ h1), fun h => hxT (h ▸ h1), fun h => hyT (h ▸ h2), fun h => hxT (h ▸ h2)⟩
    refine ⟨insert (y, x) M, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem, hMc]
      intro h; exact hyT (hf _ h).1
    · intro m hm
      rcases mem_insert.1 hm with rfl | hm
      · exact ⟨hyP, hxP, hyx, Or.inl hyX⟩
      · exact hM1 m hm
    · intro m hm m' hm' hne
      rcases mem_insert.1 hm with rfl | hm <;> rcases mem_insert.1 hm' with rfl | hm'
      · exact absurd rfl hne
      · obtain ⟨h1, h2, h3, h4⟩ := hnew m' hm'
        exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hnew m hm
        exact ⟨h1, h2, h3, h4⟩
      · exact hM2 m hm m' hm' hne


set_option maxHeartbeats 1600000 in
/-- Host layout from two almost independent quarters. -/
theorem layout {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n)
    (S : Fin 2 → Finset (Fin n)) (hS : Disjoint (S 0) (S 1)) (f e x : ℕ) (hf : 1 ≤ f) (hfe : 1000 * x ≤ e)
    (hfx : 100 * f ≤ x) (hen : 1000 * e ≤ n) (hx : n * (8 * f) ≤ e * (x - 50 * f))
    (hS1 : ∀ i, n ≤ 4 * (S i).card + 4 * f)
    (hS2 : ∀ i, ((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card ≤ f * f)
    (κ : Fin 2 → ℕ) (hκ1 : ∀ i, n ≤ 4 * κ i + 2) (hκ2 : ∀ i, 4 * κ i ≤ n + 3) :
    ∃ (B : Fin 2 → Finset (Fin n)) (X : Finset (Fin n)), Disjoint (B 0) (B 1) ∧ X.card ≤ x ∧
      (∀ y, y ∉ X → ∀ i, y ∉ B i → ((B i).filter fun x => Hᶜ.Adj y x).card ≤ e) ∧
      (∀ y, y ∉ X → ∀ i, y ∈ B i → (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ B i).card ≤ e) ∧
      (∀ y i, y ∉ B i → 40 * ((B i).filter fun x => Hᶜ.Adj y x).card ≤ 9 * n + 40 * e) ∧
      (∀ y, y ∉ X → ∀ i, y ∈ S i → y ∈ B i) ∧
      ∀ i, κ i ≤ (B i).card ∧ (B i).card ≤ κ i + x ∧ ∃ M : Finset (Fin n × Fin n), M.card = (B i).card - κ i ∧
        (∀ m ∈ M, m.1 ∈ B i ∧ m.2 ∈ B i ∧ H.Adj m.1 m.2 ∧ (m.1 ∉ X ∨ m.2 ∉ X)) ∧
        (∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → m.1 ≠ m'.1 ∧ m.1 ≠ m'.2 ∧ m.2 ≠ m'.1 ∧ m.2 ≠ m'.2) := by
  classical
  let Bd : Fin 2 → Finset (Fin n) := fun i =>
    (S i).filter fun y => f < ((S i).filter fun x => H.Adj y x).card
  have hBd : ∀ i, (Bd i).card ≤ f := by
    intro i
    have h1 : ((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card =
        ∑ y ∈ S i, ((S i).filter fun x => H.Adj y x).card := by
      simp only [card_filter, sum_product]
    have h2 : (Bd i).card * (f + 1) ≤ f * f := by
      rw [← smul_eq_mul, ← sum_const]
      calc ∑ _y ∈ Bd i, (f + 1) ≤ ∑ y ∈ Bd i, ((S i).filter fun x => H.Adj y x).card :=
            sum_le_sum fun y hy => (mem_filter.1 hy).2
        _ ≤ ∑ y ∈ S i, ((S i).filter fun x => H.Adj y x).card :=
            sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ f * f := h1 ▸ hS2 i
    by_contra h
    push Not at h
    have h3 : (f + 1) * (f + 1) ≤ (Bd i).card * (f + 1) := Nat.mul_le_mul_right _ h
    nlinarith
  let T : Fin 2 → Finset (Fin n) := fun i => S i \ Bd i
  let g : Fin n → Fin 2 → ℕ := fun y i => ((S i).filter fun x => Hᶜ.Adj y x).card
  have hTin : ∀ i, ∀ y ∈ T i, (S i).card ≤ 1 + f + g y i := by
    intro i y hy
    obtain ⟨hyS, hyB⟩ := mem_sdiff.1 hy
    have hyf : ((S i).filter fun x => H.Adj y x).card ≤ f := by
      by_contra h
      push Not at h
      exact hyB (mem_filter.2 ⟨hyS, h⟩)
    have h1 : S i ⊆ insert y (((S i).filter fun x => H.Adj y x) ∪
        ((S i).filter fun x => Hᶜ.Adj y x)) := by
      intro x hx
      simp only [mem_insert, mem_union, mem_filter, SimpleGraph.compl_adj]
      by_cases hxy : x = y
      · exact Or.inl hxy
      by_cases hxH : H.Adj y x
      · exact Or.inr (Or.inl ⟨hx, hxH⟩)
      · exact Or.inr (Or.inr ⟨hx, fun h => hxy h.symm, hxH⟩)
    have h2 := (card_le_card h1).trans (card_insert_le _ _)
    have h3 := card_union_le ((S i).filter fun x => H.Adj y x) ((S i).filter fun x => Hᶜ.Adj y x)
    change _ ≤ 1 + f + ((S i).filter fun x => Hᶜ.Adj y x).card
    omega
  have hsplit : ∀ i y, g y i +
      (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ S i).card ≤ (univ.filter fun x => Hᶜ.Adj y x).card := by
    intro i y
    change ((S i).filter fun x => Hᶜ.Adj y x).card + _ ≤ _
    rw [← card_union_of_disjoint]
    · refine card_le_card fun x hx => ?_
      simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
      tauto
    · rw [disjoint_left]
      intro x hx hx2
      simp only [mem_filter, mem_univ, true_and] at hx hx2
      exact hx2.2 hx.1
  have hTout : ∀ i, ∀ y ∈ T i, (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ S i).card ≤ 2 * f := by
    intro i y hy
    have h1 := hTin i y hy
    have h2 := hsplit i y
    have h3 := hG y
    have h4 := hS1 i
    omega
  have hTc : ∀ i, (S i).card ≤ (T i).card + f := by
    intro i
    have h1 := le_card_sdiff (Bd i) (S i)
    have h2 := hBd i
    change _ ≤ (S i \ Bd i).card + f
    omega
  have hSup : ∀ i, 4 * (S i).card ≤ n + 4 * f + 1 := by
    intro i
    have h1 := hTc i
    have h3 := hS1 i
    have h4 : 0 < (T i).card := by omega
    obtain ⟨y, hy⟩ := card_pos.1 h4
    have h5 := hTin i y hy
    have h6 := hsplit i y
    have h7 := hG y
    omega
  let P : Fin 2 → Finset (Fin n) := fun i => univ.filter fun y => 9 * n < 40 * g y i
  have mP : ∀ i y, y ∈ P i ↔ 9 * n < 40 * g y i := by intro i y; simp [P]
  have hTP : ∀ i, T i ⊆ P i := by
    intro i y hy
    rw [mP]
    have h1 := hTin i y hy
    have h4 := hS1 i
    omega
  have hg01 : ∀ y, g y 0 + g y 1 ≤ (univ.filter fun x => Hᶜ.Adj y x).card := by
    intro y
    refine le_trans (Nat.add_le_add_left (card_le_card fun x hx => ?_) _) (hsplit 0 y)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_univ _, h2, disjoint_right.1 hS h1⟩
  have hPd : Disjoint (P 0) (P 1) := by
    rw [disjoint_left]
    intro y h0 h1
    rw [mP] at h0 h1
    have := hg01 y
    have := hG y
    omega
  -- few vertices outside `S i` see many vertices of `S i`
  have hEx : ∀ (i : Fin 2) (Y : Finset (Fin n)) (k : ℕ), (∀ y ∈ Y, y ∉ S i ∧ k ≤ ((T i).filter fun x => Hᶜ.Adj y x).card) →
      Y.card * k ≤ n * (2 * f) := by
    intro i Y k hY
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Y) (t := T i) (fun w x => Hᶜ.Adj w x)
    calc Y.card * k = ∑ _w ∈ Y, k := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ Y, ((T i).bipartiteAbove (fun w x => Hᶜ.Adj w x) w).card :=
          sum_le_sum fun w hw => (hY w hw).2
      _ = ∑ x ∈ T i, (Y.bipartiteBelow (fun w x => Hᶜ.Adj w x) x).card := h
      _ ≤ ∑ _x ∈ T i, 2 * f := by
          refine sum_le_sum fun x hx => ?_
          refine (card_le_card ?_).trans (hTout i x hx)
          intro w hw
          rw [mem_bipartiteBelow] at hw
          exact mem_filter.2 ⟨mem_univ _, hw.2.symm, (hY w hw.1).1⟩
      _ = (T i).card * (2 * f) := by rw [sum_const, smul_eq_mul]
      _ ≤ n * (2 * f) := Nat.mul_le_mul_right _ (by simpa using card_le_univ (T i))
  have hgT : ∀ i y, g y i ≤ ((T i).filter fun x => Hᶜ.Adj y x).card + f := by
    intro i y
    have h1 : ((S i).filter fun x => Hᶜ.Adj y x) ⊆ ((T i).filter fun x => Hᶜ.Adj y x) ∪ Bd i := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      by_cases h : x ∈ Bd i
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨h1, h⟩, h2⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := hBd i
    change ((S i).filter fun x => Hᶜ.Adj y x).card ≤ _
    omega
  have hPS : ∀ i, (P i \ S i).card ≤ 10 * f := by
    intro i
    have h := hEx i (P i \ S i) (n / 5) (by
      intro y hy
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
      rw [mP] at h1
      have := hgT i y
      exact ⟨h2, by omega⟩)
    by_contra hc
    push Not at hc
    have h1 : (10 * f + 1) * (n / 5) ≤ (P i \ S i).card * (n / 5) := Nat.mul_le_mul_right _ hc
    have h2 : n < 5 * (n / 5) + 5 := by omega
    have h3 : 10 * f < n / 5 := by omega
    nlinarith
  have hPl : ∀ i, (S i).card ≤ (P i).card + f := fun i => (hTc i).trans (Nat.add_le_add_right (card_le_card (hTP i)) _)
  have hPu : ∀ i, (P i).card ≤ (S i).card + 10 * f := by
    intro i
    have h1 : P i ⊆ S i ∪ (P i \ S i) := by intro y hy; by_cases h : y ∈ S i <;> simp [h, hy]
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have := hPS i
    omega
  -- fillers
  obtain ⟨Φ0, hΦ0, hΦ0c⟩ := exists_subset_card_eq (s := (P 0 ∪ P 1)ᶜ) (n := κ 0 - (P 0).card) (by
    rw [card_compl, Fintype.card_fin]
    have := card_union_le (P 0) (P 1)
    have := hPu 0; have := hPu 1; have := hSup 0; have := hSup 1; have := hκ2 0
    have := hPl 0; have := hS1 0
    omega)
  obtain ⟨Φ1, hΦ1, hΦ1c⟩ := exists_subset_card_eq (s := (P 0 ∪ P 1 ∪ Φ0)ᶜ) (n := κ 1 - (P 1).card) (by
    rw [card_compl, Fintype.card_fin]
    have := card_union_le (P 0) (P 1)
    have := card_union_le (P 0 ∪ P 1) Φ0
    have := hPu 0; have := hPu 1; have := hSup 0; have := hSup 1; have := hκ2 0; have := hκ2 1
    have := hPl 0; have := hS1 0; have := hPl 1; have := hS1 1
    omega)
  let Φ : Fin 2 → Finset (Fin n) := fun i => if i = 0 then Φ0 else Φ1
  have hΦc : ∀ i, (Φ i).card = κ i - (P i).card := by
    intro i; fin_cases i
    · exact hΦ0c
    · exact hΦ1c
  have hΦP : ∀ i j, ∀ y ∈ Φ i, y ∉ P j := by
    intro i j y hy h
    have h1 : y ∉ P 0 ∪ P 1 := by
      fin_cases i
      · exact mem_compl.1 (hΦ0 hy)
      · exact fun h => mem_compl.1 (hΦ1 hy) (mem_union_left _ h)
    apply h1
    fin_cases j
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  have hΦs : ∀ i, (Φ i).card ≤ 3 * f := by
    intro i
    rw [hΦc]
    have := hPl i; have := hS1 i; have := hκ2 i
    omega
  let B : Fin 2 → Finset (Fin n) := fun i => P i ∪ Φ i
  have hBc : ∀ i, (B i).card = (P i).card + (κ i - (P i).card) := by
    intro i
    rw [← hΦc]
    refine card_union_of_disjoint ?_
    rw [disjoint_right]
    exact fun y hy => hΦP i i y hy
  have hBS : ∀ i, (B i \ S i).card ≤ 13 * f := by
    intro i
    have h1 : B i \ S i ⊆ (P i \ S i) ∪ Φ i := by
      intro y hy
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
      rcases mem_union.1 h1 with h | h
      · exact mem_union_left _ (mem_sdiff.2 ⟨h, h2⟩)
      · exact mem_union_right _ h
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have := hPS i; have := hΦs i
    omega
  have hTB : ∀ i, T i ⊆ B i := fun i => (hTP i).trans subset_union_left
  let Ex : Fin 2 → Finset (Fin n) := fun i => univ.filter fun y => y ∉ S i ∧ e / 2 + 1 ≤ ((T i).filter fun x => Hᶜ.Adj y x).card
  have hExc : (Ex 0).card + (Ex 1).card ≤ x - 50 * f := by
    have h0 := hEx 0 (Ex 0) (e / 2 + 1) fun y hy => (mem_filter.1 hy).2
    have h1 := hEx 1 (Ex 1) (e / 2 + 1) fun y hy => (mem_filter.1 hy).2
    by_contra hc
    push Not at hc
    have h2 : (x - 50 * f + 1) * (e / 2 + 1) ≤ ((Ex 0).card + (Ex 1).card) * (e / 2 + 1) := Nat.mul_le_mul_right _ hc
    have h3 : e ≤ 2 * (e / 2 + 1) := by omega
    have h4 : e * (x - 50 * f) ≤ 2 * (e / 2 + 1) * (x - 50 * f) := Nat.mul_le_mul_right _ h3
    have h5 : 0 < e / 2 + 1 := by omega
    have h6 : n * (8 * f) = 4 * (n * (2 * f)) := by ring
    rw [h6] at hx
    generalize x - 50 * f = z at *
    generalize e / 2 + 1 = w at *
    generalize n * (2 * f) = q at *
    nlinarith
  let X : Finset (Fin n) := (Ex 0 ∪ Ex 1) ∪ ((Bd 0 ∪ Bd 1) ∪ ((B 0 \ S 0) ∪ (B 1 \ S 1)))
  have hX : ∀ y, y ∉ X → ∀ i, y ∉ Ex i ∧ y ∉ Bd i ∧ y ∉ B i \ S i := by
    intro y hy i
    simp only [X, mem_union, not_or] at hy
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hy
    fin_cases i
    · exact ⟨a1, a3, a5⟩
    · exact ⟨a2, a4, a6⟩
  have hXc : X.card ≤ x := by
    have h1 := card_union_le (Ex 0 ∪ Ex 1) ((Bd 0 ∪ Bd 1) ∪ ((B 0 \ S 0) ∪ (B 1 \ S 1)))
    have h2 := card_union_le (Ex 0) (Ex 1)
    have h3 := card_union_le (Bd 0 ∪ Bd 1) ((B 0 \ S 0) ∪ (B 1 \ S 1))
    have h4 := card_union_le (Bd 0) (Bd 1)
    have h5 := card_union_le (B 0 \ S 0) (B 1 \ S 1)
    have := hBd 0; have := hBd 1; have := hBS 0; have := hBS 1
    change (_ ∪ _ : Finset (Fin n)).card ≤ x
    omega
  have hBdis : Disjoint (B 0) (B 1) := by
    rw [disjoint_left]
    intro y h0 h1
    rcases mem_union.1 h0 with h0 | h0 <;> rcases mem_union.1 h1 with h1 | h1
    · exact disjoint_left.1 hPd h0 h1
    · exact hΦP 1 0 y h1 h0
    · exact hΦP 0 1 y h0 h1
    · exact mem_compl.1 (hΦ1 h1) (mem_union_right _ h0)
  have hgen : ∀ i y, ((B i).filter fun x => Hᶜ.Adj y x).card ≤ ((T i).filter fun x => Hᶜ.Adj y x).card + 14 * f := by
    intro i y
    have h1 : ((B i).filter fun x => Hᶜ.Adj y x) ⊆ ((T i).filter fun x => Hᶜ.Adj y x) ∪ (Bd i ∪ (B i \ S i)) := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      by_cases h : x ∈ S i
      · by_cases h' : x ∈ Bd i
        · exact mem_union_right _ (mem_union_left _ h')
        · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨h, h'⟩, h2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨h1, h⟩))
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := card_union_le (Bd i) (B i \ S i)
    have := hBd i; have := hBS i
    omega
  have hTS : ∀ i y, ((T i).filter fun x => Hᶜ.Adj y x).card ≤ g y i := by
    intro i y
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  refine ⟨B, X, hBdis, hXc, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy i hyB
    obtain ⟨h1, h2, -⟩ := hX y hy i
    have hyS : y ∉ S i := fun h => hyB (hTB i (mem_sdiff.2 ⟨h, h2⟩))
    have h3 : ¬ e / 2 + 1 ≤ ((T i).filter fun x => Hᶜ.Adj y x).card := fun h =>
      h1 (mem_filter.2 ⟨mem_univ _, hyS, h⟩)
    have h4 := hgen i y
    omega
  · intro y hy i hyB
    obtain ⟨-, h2, h3⟩ := hX y hy i
    have hyS : y ∈ S i := by by_contra h; exact h3 (mem_sdiff.2 ⟨hyB, h⟩)
    have h4 := hTout i y (mem_sdiff.2 ⟨hyS, h2⟩)
    have h5 : (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ B i) ⊆ (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ S i) ∪ Bd i := by
      intro x hx
      obtain ⟨-, h6, h7⟩ := mem_filter.1 hx
      by_cases h : x ∈ S i
      · refine mem_union_right _ ?_
        by_contra h'
        exact h7 (hTB i (mem_sdiff.2 ⟨h, h'⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h6, h⟩)
    have h6 := (card_le_card h5).trans (card_union_le _ _)
    have := hBd i
    omega
  · intro y i hyB
    have h1 : ¬ 9 * n < 40 * g y i := fun h => hyB (mem_union_left _ ((mP i y).2 h))
    have h2 := hgen i y
    have h3 := hTS i y
    omega
  · intro y hy i hyS
    exact hTB i (mem_sdiff.2 ⟨hyS, (hX y hy i).2.1⟩)
  · intro i
    have c1 := hBc i
    have c2 := hPu i
    have c3 := hSup i
    have c4 := hκ1 i
    refine ⟨by omega, by omega, ?_⟩
    rcases Nat.lt_or_ge (κ i) (P i).card with hlt | hge
    swap
    · exact ⟨∅, by rw [card_empty]; omega, by simp, by simp⟩
    have hsub : P i ⊆ B i := subset_union_left
    have hpart : ∀ y ∈ P i, ((P i).filter fun x => H.Adj y x).card + ((P i).filter fun x => Hᶜ.Adj y x).card + 1 = (P i).card := by
      intro y hy
      rw [← card_erase_add_one hy, ← card_union_of_disjoint]
      · congr 2
        ext x
        simp only [mem_union, mem_filter, mem_erase, SimpleGraph.compl_adj]
        by_cases hxy : x = y
        · subst hxy; simp
        · have : y ≠ x := fun h => hxy h.symm
          tauto
      · rw [disjoint_left]
        intro x hx hx2
        exact ((SimpleGraph.compl_adj _ _ _).1 (mem_filter.1 hx2).2).2 (mem_filter.1 hx).2
    obtain ⟨M, h1, h2, h3⟩ := matching H (P i) X (n / 40 + 40 * f) ((P i).card - κ i) (by
      intro y hy
      have h1 := hpart y hy
      have h2 := hG y
      have h3 : ((P i).filter fun x => Hᶜ.Adj y x).card ≤ (univ.filter fun x => Hᶜ.Adj y x).card :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      omega) (by
      intro y hy
      have h1 := hpart y hy
      have h2 := (mP i y).1 hy
      have h3 := hgT i y
      have h4 : ((T i).filter fun x => Hᶜ.Adj y x).card ≤ ((P i).filter fun x => Hᶜ.Adj y x).card :=
        card_le_card (filter_subset_filter _ (hTP i))
      omega) (by
      have := hPl i
      have := hS1 i
      omega) _ le_rfl
    refine ⟨M, by rw [h1]; omega, fun m hm => ?_, h3⟩
    obtain ⟨a, b, c, d⟩ := h2 m hm
    exact ⟨hsub a, hsub b, c, d⟩

def Nb {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (u : Fin n) : Finset (Fin n) :=
  univ.filter fun v => v = u ∨ F.Adj u v

def Bl {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (u : Fin n) : Finset (Fin n) :=
  ((Nb F u).biUnion (Nb F)).biUnion (Nb F)

theorem mem_Nb {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {u v : Fin n} :
    v ∈ Nb F u ↔ v = u ∨ F.Adj u v := by simp [Nb]

theorem self_Nb {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] (u : Fin n) : u ∈ Nb F u :=
  mem_Nb.2 (Or.inl rfl)

theorem adj_Nb {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {u v : Fin n} (h : F.Adj u v) :
    v ∈ Nb F u := mem_Nb.2 (Or.inr h)

theorem Nb_symm {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {u v : Fin n}
    (h : v ∈ Nb F u) : u ∈ Nb F v := by
  rcases mem_Nb.1 h with rfl | h
  · exact self_Nb _
  · exact adj_Nb h.symm

theorem mem_Bl {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {u a b v : Fin n}
    (h1 : a ∈ Nb F u) (h2 : b ∈ Nb F a) (h3 : v ∈ Nb F b) : v ∈ Bl F u :=
  mem_biUnion.2 ⟨b, mem_biUnion.2 ⟨a, h1, h2⟩, h3⟩

theorem card_Nb {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (u : Fin n) : (Nb F u).card ≤ 4 := by
  have h : Nb F u ⊆ insert u (univ.filter fun v => F.Adj u v) := by
    intro v hv; simpa [Nb] using hv
  exact (card_le_card h).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (hF u)))

theorem card_Bl {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (u : Fin n) : (Bl F u).card ≤ 64 := by
  have h1 : ((Nb F u).biUnion (Nb F)).card ≤ 4 * 4 :=
    (card_biUnion_le_card_mul _ _ 4 fun v _ => card_Nb hF v).trans (Nat.mul_le_mul_right _ (card_Nb hF u))
  have h2 := card_biUnion_le_card_mul ((Nb F u).biUnion (Nb F)) (Nb F) 4 fun v _ => card_Nb hF v
  unfold Bl
  omega

/-- Pick far-apart guest vertices with prescribed properties. -/
theorem far {n : ℕ} {ι : Type*} [DecidableEq ι] (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (p : ι → Fin n → Prop) (J : Finset ι)
    (cap : ℕ) (hp : ∀ j ∈ J, ∀ R : Finset (Fin n), R.card ≤ cap → ∃ w, w ∉ R ∧ p j w)
    (hJ : J.card * 4096 ≤ cap) (d : Fin n) :
    ∃ u : ι → Fin n, (∀ j ∈ J, p j (u j)) ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Bl F (u i)) (Bl F (u j)) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => d, by simp, by simp⟩
  | insert a J ha ih =>
    rw [card_insert_of_notMem ha] at hJ
    have hne : ∀ j ∈ J, j ≠ a := by
      intro j hj h
      rw [h] at hj
      exact ha hj
    obtain ⟨u, h1, h2⟩ := ih (fun j hj => hp j (mem_insert_of_mem hj))
      ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hJ)
    let R := J.biUnion fun j => (Bl F (u j)).biUnion (Bl F)
    have hR : R.card ≤ cap := by
      have a1 : ∀ j ∈ J, ((Bl F (u j)).biUnion (Bl F)).card ≤ 64 * 64 := fun j _ =>
        (card_biUnion_le_card_mul _ _ 64 fun v _ => card_Bl hF v).trans
          (Nat.mul_le_mul_right 64 (card_Bl hF (u j)))
      have a2 := card_biUnion_le_card_mul J (fun j => (Bl F (u j)).biUnion (Bl F)) (64 * 64) a1
      change (J.biUnion fun j => (Bl F (u j)).biUnion (Bl F)).card ≤ cap
      omega
    obtain ⟨w, hw, hpw⟩ := hp a (mem_insert_self _ _) R hR
    have hfar : ∀ j ∈ J, Disjoint (Bl F w) (Bl F (u j)) := by
      intro j hj
      rw [disjoint_left]
      intro x hx hx'
      refine hw (mem_biUnion.2 ⟨j, hj, mem_biUnion.2 ⟨x, hx', ?_⟩⟩)
      obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
      obtain ⟨a', ha', hba⟩ := mem_biUnion.1 hb
      exact mem_Bl (Nb_symm hxb) (Nb_symm hba) (Nb_symm ha')
    refine ⟨Function.update u a w, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · simpa using hpw
      · rw [Function.update_of_ne (hne j hj)]; exact h1 j hj
    · intro i hi j hj hij
      rcases mem_insert.1 hi with rfl | hi' <;> rcases mem_insert.1 hj with rfl | hj'
      · exact absurd rfl hij
      · rw [Function.update_self, Function.update_of_ne hij.symm]; exact hfar j hj'
      · rw [Function.update_self, Function.update_of_ne hij]; exact (hfar i hi').symm
      · rw [Function.update_of_ne (hne i hi'), Function.update_of_ne (hne j hj')]
        exact h2 i hi' j hj' hij

/-- Many vertices of a large class have at most one neighbour in a small class. -/
theorem pickW {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (A B R : Finset (Fin n))
    (h : 3 * B.card + 2 * R.card < 2 * A.card) :
    ∃ w, w ∉ R ∧ w ∈ A ∧ (B.filter fun x => F.Adj w x).card ≤ 1 := by
  classical
  by_contra hno
  push Not at hno
  have h1 : ∑ w ∈ A \ R, 2 ≤ ∑ w ∈ A \ R, (B.filter fun x => F.Adj w x).card :=
    sum_le_sum fun w hw => hno w (mem_sdiff.1 hw).2 (mem_sdiff.1 hw).1
  have h2 : ∑ w ∈ A \ R, (B.filter fun x => F.Adj w x).card ≤ ∑ x ∈ B, 3 := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [← card_filter]
    refine le_trans (card_le_card fun w hw => ?_) (hF x)
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.symm⟩
  simp only [sum_const, smul_eq_mul] at h1 h2
  have := le_card_sdiff R A
  omega

/-- Place a paired set of guest vertices so that pairs go to host edges and each vertex goes to its
own allowed set. -/
theorem place {n : ℕ} (H : SimpleGraph (Fin n)) (π : Fin n → Fin n) (hπ : ∀ u, π (π u) = u)
    (Good : Fin n → Fin n → Prop) (U : Finset (Fin n)) (cap : ℕ) (k : ℕ) :
    ∀ T : Finset (Fin n), T.card = k → (∀ v ∈ T, π v ∈ T) → U.card + T.card ≤ cap →
    (∀ v ∈ T, ∀ U' : Finset (Fin n), U'.card ≤ cap → ∃ y y', y ∉ U' ∧ y' ∉ U' ∧ H.Adj y y' ∧
      Good v y ∧ Good (π v) y') →
    ∃ ψ : Fin n → Fin n, (∀ v ∈ T, Good v (ψ v) ∧ ψ v ∉ U ∧ (π v ≠ v → H.Adj (ψ v) (ψ (π v)))) ∧
      ∀ v ∈ T, ∀ v' ∈ T, ψ v = ψ v' → v = v' := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hT hπT hcap hav
    rcases T.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨id, by simp, by simp⟩
    let T' := (T.erase v).erase (π v)
    have mT' : ∀ x, x ∈ T' ↔ x ≠ π v ∧ x ≠ v ∧ x ∈ T := by intro x; simp [T']
    have hsub : T' ⊆ T.erase v := erase_subset _ _
    have hT'c : T'.card < T.card := lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem hv)
    obtain ⟨ψ, h1, h2⟩ := ih T'.card (hT ▸ hT'c) T' rfl (by
      intro x hx
      obtain ⟨a, b, c⟩ := (mT' x).1 hx
      refine (mT' _).2 ⟨fun h => b ?_, fun h => a ?_, hπT x c⟩
      · rw [← hπ x, h, hπ]
      · rw [← h, hπ]) (by omega) (fun x hx => hav x ((mT' x).1 hx).2.2)
    obtain ⟨y, y', hy, hy', hadj, g1, g2⟩ := hav v hv (U ∪ T'.image ψ) (by
      have := card_union_le U (T'.image ψ)
      have := card_image_le (s := T') (f := ψ)
      omega)
    simp only [mem_union, not_or] at hy hy'
    let ψ' : Fin n → Fin n := fun x => if x = v then y else if x = π v then y' else ψ x
    have e1 : ψ' v = y := by simp [ψ']
    have e2 : π v ≠ v → ψ' (π v) = y' := by intro h; simp [ψ', h]
    have e3 : ∀ x ∈ T', ψ' x = ψ x := by
      intro x hx
      obtain ⟨a, b, -⟩ := (mT' x).1 hx
      simp [ψ', a, b]
    have hcase : ∀ x ∈ T, x = v ∨ (π v ≠ v ∧ x = π v) ∨ x ∈ T' := by
      intro x hx
      by_cases a : x = v
      · exact Or.inl a
      by_cases b : x = π v
      · exact Or.inr (Or.inl ⟨fun h => a (b.trans h), b⟩)
      · exact Or.inr (Or.inr ((mT' x).2 ⟨b, a, hx⟩))
    refine ⟨ψ', ?_, ?_⟩
    · intro x hx
      rcases hcase x hx with rfl | ⟨h, rfl⟩ | h
      · rw [e1]; exact ⟨g1, hy.1, fun h => by rw [e2 h]; exact hadj⟩
      · rw [e2 h, hπ, e1]; exact ⟨g2, hy'.1, fun _ => hadj.symm⟩
      · have h' : π x ∈ T' := by
          obtain ⟨a, b, c⟩ := (mT' x).1 h
          refine (mT' _).2 ⟨fun h => b ?_, fun h => a ?_, hπT x c⟩
          · rw [← hπ x, h, hπ]
          · rw [← h, hπ]
        rw [e3 x h, e3 _ h']
        exact h1 x h
    · intro x hx x' hx' hxx
      rcases hcase x hx with rfl | ⟨h, rfl⟩ | h <;> rcases hcase x' hx' with rfl | ⟨h', rfl⟩ | h'
      · rfl
      · rw [e1, e2 h'] at hxx; exact absurd hxx hadj.ne
      · rw [e1, e3 x' h'] at hxx; exact absurd (mem_image.2 ⟨x', h', hxx.symm⟩) hy.2
      · rw [e1, e2 h] at hxx; exact absurd hxx.symm hadj.ne
      · rfl
      · rw [e2 h, e3 x' h'] at hxx; exact absurd (mem_image.2 ⟨x', h', hxx.symm⟩) hy'.2
      · rw [e1, e3 x h] at hxx; exact absurd (mem_image.2 ⟨x, h, hxx⟩) hy.2
      · rw [e2 h', e3 x h] at hxx; exact absurd (mem_image.2 ⟨x, h, hxx⟩) hy'.2
      · rw [e3 x h, e3 x' h'] at hxx; exact h2 x h x' h' hxx


/-- A perfect matching of a dense host part without a third sparse set and without a split. -/
theorem pairR {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (R : Finset (Fin n)) (x : ℕ)
    (hG : ∀ y, 4 * (univ.filter fun z => Hᶜ.Adj y z).card + 3 ≤ n) (hev : Even R.card) (hx0 : 1 ≤ x)
    (hRl : n ≤ 2 * R.card + x) (hxn : 1000 * x ≤ n)
    (h3 : ∀ A, A ⊆ R → n ≤ 4 * A.card + 8 * x → ∃ u ∈ A, ∃ v ∈ A, H.Adj u v)
    (h4 : ∀ A B, A ⊆ R → B ⊆ R → Disjoint A B → n ≤ 4 * A.card + 8 * x → n ≤ 4 * B.card + 8 * x →
      ∃ u ∈ A, ∃ v ∈ B, H.Adj u v) :
    ∃ ν : Fin n → Fin n, ∀ y ∈ R, ν y ∈ R ∧ ν (ν y) = y ∧ H.Adj y (ν y) := by
  classical
  let K : SimpleGraph {y // y ∈ R} := H.comap Subtype.val
  have hcard : Fintype.card {y // y ∈ R} = R.card := Fintype.card_coe R
  have im : ∀ A : Finset {y // y ∈ R}, (A.image Subtype.val).card = A.card := fun A =>
    card_image_of_injective _ Subtype.val_injective
  have imR : ∀ A : Finset {y // y ∈ R}, A.image Subtype.val ⊆ R := by
    intro A y hy
    obtain ⟨z, -, rfl⟩ := mem_image.1 hy
    exact z.2
  have hdeg0 : ∀ v : {y // y ∈ R}, R.card ≤ (univ.filter fun u => K.Adj v u).card + n / 4 + 1 := by
    intro v
    have h1 : R ⊆ insert v.1 (((univ.filter fun u => K.Adj v u).image Subtype.val) ∪
        (univ.filter fun z => Hᶜ.Adj v.1 z)) := by
      intro y hy
      by_cases e1 : y = v.1
      · exact e1 ▸ mem_insert_self _ _
      refine mem_insert_of_mem ?_
      by_cases e2 : H.Adj v.1 y
      · exact mem_union_left _ (mem_image.2 ⟨⟨y, hy⟩, mem_filter.2 ⟨mem_univ _, e2⟩, rfl⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, (SimpleGraph.compl_adj _ _ _).2 ⟨fun h => e1 h.symm, e2⟩⟩)
    have h2 := (card_le_card h1).trans (card_insert_le _ _)
    have h3 := card_union_le ((univ.filter fun u => K.Adj v u).image Subtype.val) (univ.filter fun z => Hᶜ.Adj v.1 z)
    rw [im] at h3
    have h5 := hG v.1
    omega
  have hdeg : ∀ v : {y // y ∈ R}, R.card - n / 4 - 1 ≤ (K.neighborSet v).ncard := by
    intro v
    have h1 : (K.neighborSet v).ncard = (univ.filter fun u => K.Adj v u).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext u
      simp
    rw [h1]
    have := hdeg0 v
    omega
  rcases tutte_dich K (R.card - n / 4 - 1) (x + 3) (hcard ▸ hev) hdeg (by rw [hcard]; omega) (by omega) (by
    intro J hJ
    by_contra hc
    push Not at hc
    obtain ⟨u, hu, v, hv, huv⟩ := h3 (J.image Subtype.val) (imR J) (by rw [im]; omega)
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
    obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
    exact hJ u' hu' v' hv' huv) with ⟨ν, h1, h2⟩ | ⟨A, hA, hA2⟩
  · refine ⟨fun y => if h : y ∈ R then (ν ⟨y, h⟩).1 else y, fun y hy => ?_⟩
    have e1 : (fun y => if h : y ∈ R then (ν ⟨y, h⟩).1 else y) y = (ν ⟨y, hy⟩).1 := by simp [hy]
    refine ⟨by rw [e1]; exact (ν ⟨y, hy⟩).2, ?_, by rw [e1]; exact h2 ⟨y, hy⟩⟩
    simp only [hy, dite_true, (ν ⟨y, hy⟩).2, Subtype.coe_eta, h1]
  · exfalso
    obtain ⟨a, ha⟩ : A.Nonempty := card_pos.1 hA.pos
    have hAc : Aᶜ.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      have h1 : A.card = R.card := by
        rw [compl_eq_empty_iff] at h
        rw [h, card_univ, hcard]
      rw [h1] at hA
      exact (Nat.not_even_iff_odd.2 hA) hev
    obtain ⟨a', ha'⟩ := hAc
    have b1 : (univ.filter fun u => K.Adj a u).card ≤ A.card := by
      refine card_le_card fun u hu => ?_
      by_contra h
      exact hA2 a ha u h (mem_filter.1 hu).2
    have b2 : (univ.filter fun u => K.Adj a' u).card ≤ Aᶜ.card := by
      refine card_le_card fun u hu => ?_
      rw [mem_compl]
      intro h
      exact hA2 u h a' (mem_compl.1 ha') (mem_filter.1 hu).2.symm
    have b3 := hdeg0 a
    have b4 := hdeg0 a'
    obtain ⟨u, hu, v, hv, huv⟩ := h4 (A.image Subtype.val) (Aᶜ.image Subtype.val) (imR _) (imR _) (by
      rw [disjoint_image Subtype.val_injective]
      exact disjoint_compl_right) (by rw [im]; omega) (by rw [im]; omega)
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
    obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
    exact hA2 u' hu' v' (mem_compl.1 hv') huv

set_option maxHeartbeats 3200000 in
/-- Explicit placement of the moved vertices, the carriers of exceptional host vertices, and all their
partners in the paired class. -/
theorem gadgets {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (d b : Fin n → Fin 4) (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3)
    (hd1 : ∀ u v, F.Adj u v → d u = d v → d u = 2)
    (hd2 : ∀ u v w, d u = 2 → d v = 2 → d w = 2 → F.Adj u v → F.Adj u w → v = w)
    (hd3 : ∀ u, d u ≠ 3) (hb3 : ∀ u, b u ≠ 3) (X Mv : Finset (Fin n)) (h : Fin n → Fin n)
    (hMb : ∀ y ∈ Mv, b y ≠ 2 ∧ b (h y) = b y ∧ h y ∉ X ∧ h y ∉ Mv ∧ H.Adj y (h y))
    (hinj : ∀ y ∈ Mv, ∀ y' ∈ Mv, h y = h y' → y = y') (w : Fin n → Fin n)
    (hw1 : ∀ y ∈ Mv, d (w y) = 2 ∧ ((univ.filter fun v => d v = b y).filter fun v => F.Adj (w y) v).card ≤ 1)
    (hw2 : ∀ y ∈ X, y ∉ Mv → d (w y) = b y)
    (hw3 : ∀ y ∈ X ∪ Mv, ∀ y' ∈ X ∪ Mv, y ≠ y' → Disjoint (Bl F (w y)) (Bl F (w y')))
    (hav : ∀ y y1, (y = y1 ∨ (y1 ∉ X ∧ b y1 ≠ 2)) → ∀ U : Finset (Fin n), U.card ≤ 64 * (X ∪ Mv).card + 1 →
      ∃ t t', t ∉ U ∧ t' ∉ U ∧ H.Adj t t' ∧ (b t = 2 ∧ t ∉ X ∧ H.Adj y t ∧ H.Adj y1 t) ∧
        (b t' = 2 ∧ t' ∉ X ∧ H.Adj y t' ∧ H.Adj y1 t')) :
    ∃ (c : Fin n → Fin 4) (Z : Finset (Fin n)) (φ : Fin n → Fin n),
      (∀ i, i ≠ 2 → (univ.filter fun u => c u = i).card = (univ.filter fun u => d u = i).card + (Mv.filter fun y => b y = i).card) ∧
      (∀ u, c u ≠ 3) ∧ (∀ z ∈ Z, b (φ z) = c z) ∧ (∀ z ∈ Z, ∀ z' ∈ Z, φ z = φ z' → z = z') ∧
      (∀ u ∈ Z, ∀ v ∈ Z, F.Adj u v → H.Adj (φ u) (φ v)) ∧
      (∀ u v, F.Adj u v → u ∉ Z → c u = c v → c u = 2 ∧ v ∉ Z) ∧
      (∀ u v w, c u = 2 → c v = 2 → c w = 2 → F.Adj u v → F.Adj u w → v = w) ∧
      X ⊆ Z.image φ ∧ Z.card ≤ 64 * (X ∪ Mv).card + 1 ∧ Even (univ.filter fun u => c u = 2 ∧ u ∉ Z).card ∧
      (∀ u, u ∉ Z → c u = 2 → ∀ q ∈ Z, F.Adj u q → c q = 2) ∧
      (∀ u, u ∉ Z → ∀ q ∈ Z, ∀ q' ∈ Z, F.Adj u q → F.Adj u q' → φ q ∈ X → φ q' ∈ X → q = q') := by
  classical
  set J := X ∪ Mv with hJ
  have MJ : ∀ y ∈ Mv, y ∈ J := fun y hy => mem_union_right _ hy
  have same : ∀ y ∈ J, ∀ y' ∈ J, ∀ v, v ∈ Bl F (w y) → v ∈ Bl F (w y') → y = y' := by
    intro y hy y' hy' v h1 h2
    by_contra hne
    exact disjoint_left.1 (hw3 y hy y' hy' hne) h1 h2
  have wB : ∀ y, w y ∈ Bl F (w y) := fun y => mem_Bl (self_Nb _) (self_Nb _) (self_Nb _)
  have winj : ∀ y ∈ J, ∀ y' ∈ J, w y = w y' → y = y' := by
    intro y hy y' hy' he
    exact same y hy y' hy' (w y) (wB y) (he ▸ wB y')
  let c : Fin n → Fin 4 := fun u => if hu : ∃ y ∈ Mv, w y = u then b hu.choose else d u
  have cM : ∀ y ∈ Mv, c (w y) = b y := by
    intro y hy
    have hu : ∃ y' ∈ Mv, w y' = w y := ⟨y, hy, rfl⟩
    have e1 : c (w y) = b hu.choose := dif_pos hu
    rw [e1, winj _ (MJ _ hu.choose_spec.1) y (MJ y hy) hu.choose_spec.2]
  have cN : ∀ u, (∀ y ∈ Mv, w y ≠ u) → c u = d u := by
    intro u hu
    exact dif_neg (by push Not; exact hu)
  have c2 : ∀ u, c u = 2 → d u = 2 := by
    intro u hu
    by_cases hm : ∃ y ∈ Mv, w y = u
    · obtain ⟨y, hy, rfl⟩ := hm
      exact (hw1 y hy).1
    · push Not at hm
      rw [← cN u hm]; exact hu
  have cJ : ∀ y ∈ J, c (w y) = b y := by
    intro y hy
    by_cases hm : y ∈ Mv
    · exact cM y hm
    · have hX : y ∈ X := (mem_union.1 hy).resolve_right hm
      rw [cN (w y) (fun y' hy' he => hm (winj y' (MJ y' hy') y hy he ▸ hy')), hw2 y hX hm]
  have cm : ∀ u v z, c u = 2 → c v = 2 → c z = 2 → F.Adj u v → F.Adj u z → v = z := fun u v z h1 h2 h3 =>
    hd2 u v z (c2 u h1) (c2 v h2) (c2 z h3)
  let K : Fin n → Finset (Fin n) := fun y => univ.filter fun u => u = w y ∨ (y ∈ Mv ∧ F.Adj (w y) u ∧ c u = b y)
  have mK : ∀ y u, u ∈ K y ↔ u = w y ∨ (y ∈ Mv ∧ F.Adj (w y) u ∧ c u = b y) := by intro y u; simp [K]
  have wK : ∀ y, w y ∈ K y := fun y => (mK y _).2 (Or.inl rfl)
  have KN : ∀ y u, u ∈ K y → u ∈ Nb F (w y) := by
    intro y u hu
    rcases (mK y u).1 hu with rfl | hu
    · exact self_Nb _
    · exact adj_Nb hu.2.1
  have cK : ∀ y ∈ J, ∀ u ∈ K y, c u = b y := by
    intro y hy u hu
    rcases (mK y u).1 hu with rfl | hu
    · exact cJ y hy
    · exact hu.2.2
  have Kuniq : ∀ y ∈ Mv, ∀ u ∈ K y, ∀ v ∈ K y, u ≠ w y → v ≠ w y → u = v := by
    intro y hy u hu v hv h1 h2
    obtain ⟨-, u1, u2⟩ := ((mK y u).1 hu).resolve_left h1
    obtain ⟨-, v1, v2⟩ := ((mK y v).1 hv).resolve_left h2
    have hdd : ∀ z, z ≠ w y → F.Adj (w y) z → c z = b y → d z = b y := by
      intro z hz hz1 hz2
      rw [← cN z]
      · exact hz2
      · intro y' hy' he
        have : y = y' := same y (MJ y hy) y' (MJ y' hy') z (mem_Bl (adj_Nb hz1) (self_Nb _) (self_Nb _)) (he ▸ wB y')
        exact hz (by rw [← he, this])
    exact card_le_one.1 (hw1 y hy).2 u (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hdd u h1 u1 u2⟩, u1⟩)
      v (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hdd v h2 v1 v2⟩, v1⟩)
  let N2 : Fin n → Finset (Fin n) := fun y => univ.filter fun v => c v = 2 ∧
    ((∃ a ∈ K y, v ∈ Nb F a) ∨ ∃ a ∈ K y, ∃ v', c v' = 2 ∧ v' ∈ Nb F a ∧ F.Adj v' v)
  have mN : ∀ y v, v ∈ N2 y ↔ c v = 2 ∧
    ((∃ a ∈ K y, v ∈ Nb F a) ∨ ∃ a ∈ K y, ∃ v', c v' = 2 ∧ v' ∈ Nb F a ∧ F.Adj v' v) := by intro y v; simp [N2]
  let Gd : Fin n → Finset (Fin n) := fun y => K y ∪ N2 y
  have KB : ∀ y, ∀ a ∈ K y, ∀ v ∈ Nb F a, v ∈ Bl F (w y) := fun y a ha v hv =>
    mem_Bl (KN y a ha) hv (self_Nb _)
  have GB : ∀ y, Gd y ⊆ Bl F (w y) := by
    intro y v hv
    rcases mem_union.1 hv with hv | hv
    · exact KB y v hv v (self_Nb _)
    · rcases ((mN y v).1 hv).2 with ⟨a, ha, hv⟩ | ⟨a, ha, v', -, hv', hvv⟩
      · exact KB y a ha v hv
      · exact mem_Bl (KN y a ha) hv' (adj_Nb hvv)
  have cl2 : ∀ y, ∀ u ∈ Gd y, ∀ v, c u = 2 → c v = 2 → F.Adj u v → v ∈ Gd y := by
    intro y u hu v h1 h2 huv
    refine mem_union_right _ ((mN y v).2 ⟨h2, ?_⟩)
    rcases mem_union.1 hu with hu | hu
    · exact Or.inl ⟨u, hu, adj_Nb huv⟩
    · rcases ((mN y u).1 hu).2 with ⟨a, ha, hv⟩ | ⟨a, ha, v', hc', hv', hvv⟩
      · exact Or.inr ⟨a, ha, u, h1, hv, huv⟩
      · rw [cm u v v' h1 h2 hc' huv hvv.symm]
        exact Or.inl ⟨a, ha, hv'⟩
  have clK : ∀ y, ∀ a ∈ K y, ∀ v, c v = 2 → F.Adj a v → v ∈ Gd y := fun y a ha v hv hav' =>
    mem_union_right _ ((mN y v).2 ⟨hv, Or.inl ⟨a, ha, adj_Nb hav'⟩⟩)
  let Z0 := J.biUnion Gd
  have mZ0 : ∀ u, u ∈ Z0 ↔ ∃ y ∈ J, u ∈ Gd y := by intro u; simp [Z0]
  have Z0c : Z0.card ≤ 64 * J.card := by
    have := card_biUnion_le_card_mul J Gd 64 fun y _ => (card_le_card (GB y)).trans (card_Bl hF _)
    change (J.biUnion Gd).card ≤ _
    omega
  -- parity
  obtain ⟨E, hE1, hEc, hEv⟩ : ∃ E : Finset (Fin n), (∀ z ∈ E, c z = 2 ∧ z ∉ Z0 ∧ ∀ v, c v = 2 → ¬ F.Adj z v) ∧
      E.card ≤ 1 ∧ Even (univ.filter fun u => c u = 2 ∧ u ∉ Z0 ∪ E).card := by
    by_cases hev : Even (univ.filter fun u => c u = 2 ∧ u ∉ Z0).card
    · exact ⟨∅, by simp, by simp, by simpa using hev⟩
    · have hz : ∃ z, c z = 2 ∧ z ∉ Z0 ∧ ∀ v, c v = 2 → ¬ F.Adj z v := by
        by_contra hno
        push Not at hno
        apply hev
        let p : Fin n → Fin n := fun z => if hz : ∃ v, c v = 2 ∧ F.Adj z v then hz.choose else z
        have hp : ∀ z, c z = 2 → z ∉ Z0 → c (p z) = 2 ∧ F.Adj z (p z) := by
          intro z h1 h2
          have hz : ∃ v, c v = 2 ∧ F.Adj z v := by
            obtain ⟨v, hv⟩ := hno z h1 h2
            exact ⟨v, hv⟩
          have e1 : p z = hz.choose := dif_pos hz
          rw [e1]
          exact hz.choose_spec
        have hpZ : ∀ z, c z = 2 → z ∉ Z0 → p z ∉ Z0 := by
          intro z h1 h2 h3
          obtain ⟨y, hy, hG⟩ := (mZ0 _).1 h3
          exact h2 ((mZ0 _).2 ⟨y, hy, cl2 y _ hG z (hp z h1 h2).1 h1 (hp z h1 h2).2.symm⟩)
        refine even_of_inv _ p ?_
        intro z hz
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
        obtain ⟨h3, h4⟩ := hp z h1 h2
        have h5 := hpZ z h1 h2
        obtain ⟨h6, h7⟩ := hp (p z) h3 h5
        exact ⟨mem_filter.2 ⟨mem_univ _, h3, h5⟩, cm (p z) _ z h3 h6 h1 h7 h4.symm, h4.ne'⟩
      obtain ⟨z, h1, h2, h3⟩ := hz
      refine ⟨{z}, ?_, by simp, ?_⟩
      · intro z' hz'
        rw [mem_singleton.1 hz']
        exact ⟨h1, h2, h3⟩
      · have h4 : (univ.filter fun u => c u = 2 ∧ u ∉ Z0 ∪ {z}) = (univ.filter fun u => c u = 2 ∧ u ∉ Z0).erase z := by
          ext u
          simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_erase]
          tauto
        rw [h4, card_erase_of_mem (mem_filter.2 ⟨mem_univ _, h1, h2⟩)]
        exact Nat.Odd.sub_odd (Nat.not_even_iff_odd.1 hev) odd_one
  let T0 := Z0.filter fun v => ∀ y ∈ J, v ∉ K y
  let T := T0 ∪ E
  have T0G : ∀ v ∈ T0, c v = 2 ∧ (∃ y ∈ J, v ∈ Gd y) ∧ ∀ y ∈ J, v ∉ K y := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    obtain ⟨y, hy, hG⟩ := (mZ0 v).1 h1
    exact ⟨((mN y v).1 ((mem_union.1 hG).resolve_left (h2 y hy))).1, ⟨y, hy, hG⟩, h2⟩
  have Tc : ∀ v ∈ T, c v = 2 := by
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · exact (T0G v hv).1
    · exact (hE1 v hv).1
  have TE : ∀ v ∈ E, ∀ y ∈ J, v ∉ Gd y := fun v hv y hy hG => (hE1 v hv).2.1 ((mZ0 v).2 ⟨y, hy, hG⟩)
  have TK : ∀ v ∈ T, ∀ y ∈ J, v ∉ K y := by
    intro v hv y hy hK
    rcases mem_union.1 hv with hv | hv
    · exact (T0G v hv).2.2 y hy hK
    · exact TE v hv y hy (mem_union_left _ hK)
  let π : Fin n → Fin n := fun u => if hu : u ∈ T ∧ ∃ v ∈ T, F.Adj u v then hu.2.choose else u
  have π1 : ∀ u ∈ T, ∀ v ∈ T, F.Adj u v → π u = v := by
    intro u hu v hv huv
    have hh : u ∈ T ∧ ∃ v ∈ T, F.Adj u v := ⟨hu, v, hv, huv⟩
    have e1 : π u = hh.2.choose := dif_pos hh
    rw [e1]
    exact cm u _ v (Tc u hu) (Tc _ hh.2.choose_spec.1) (Tc v hv) hh.2.choose_spec.2 huv
  have π2 : ∀ u, π u = u ∨ (u ∈ T ∧ π u ∈ T ∧ F.Adj u (π u)) := by
    intro u
    by_cases hu : u ∈ T ∧ ∃ v ∈ T, F.Adj u v
    · obtain ⟨h1, v, h2, h3⟩ := hu
      rw [π1 u h1 v h2 h3]
      exact Or.inr ⟨h1, h2, h3⟩
    · exact Or.inl (dif_neg hu)
  have ππ : ∀ u, π (π u) = u := by
    intro u
    rcases π2 u with h1 | ⟨h1, h2, h3⟩
    · rw [h1, h1]
    · exact π1 _ h2 u h1 h3.symm
  let Good : Fin n → Fin n → Prop := fun v t => b t = 2 ∧ t ∉ X ∧
    ∀ y ∈ J, v ∈ Gd y → H.Adj y t ∧ (y ∈ Mv → H.Adj (h y) t)
  have Tcard : T.card ≤ 64 * J.card + 1 := by
    have h1 := card_union_le T0 E
    have h2 : T0.card ≤ Z0.card := card_filter_le _ _
    change (T0 ∪ E).card ≤ _
    omega
  obtain ⟨ψ, ψ1, ψ2⟩ := place H π ππ Good ∅ (64 * J.card + 1) T.card T rfl (by
      intro v hv
      rcases π2 v with h1 | h1
      · rw [h1]; exact hv
      · exact h1.2.1) (by simpa using Tcard) (by
      intro v hv U hU
      have hπG : ∀ y ∈ J, π v ∈ Gd y → v ∈ Gd y := by
        intro y hy hG
        rcases π2 v with h1 | ⟨h1, h2, h3⟩
        · rwa [h1] at hG
        · exact cl2 y _ hG v (Tc _ h2) (Tc _ h1) h3.symm
      rcases mem_union.1 hv with hv | hv
      · obtain ⟨h1, ⟨y, hy, hG⟩, h2⟩ := T0G v hv
        have hu : ∀ y' ∈ J, v ∈ Gd y' → y' = y := fun y' hy' hG' => same y' hy' y hy v (GB _ hG') (GB _ hG)
        by_cases hm : y ∈ Mv
        · obtain ⟨m1, m2, m3, m4, m5⟩ := hMb y hm
          obtain ⟨t, t', a1, a2, a3, ⟨a4, a5, a6, a7⟩, a8, a9, a10, a11⟩ := hav y (h y) (Or.inr ⟨m3, m2 ▸ m1⟩) U hU
          refine ⟨t, t', a1, a2, a3, ⟨a4, a5, fun y' hy' hG' => ?_⟩, a8, a9, fun y' hy' hG' => ?_⟩
          · rw [hu y' hy' hG']; exact ⟨a6, fun _ => a7⟩
          · rw [hu y' hy' (hπG y' hy' hG')]; exact ⟨a10, fun _ => a11⟩
        · obtain ⟨t, t', a1, a2, a3, ⟨a4, a5, a6, a7⟩, a8, a9, a10, a11⟩ := hav y y (Or.inl rfl) U hU
          refine ⟨t, t', a1, a2, a3, ⟨a4, a5, fun y' hy' hG' => ?_⟩, a8, a9, fun y' hy' hG' => ?_⟩
          · rw [hu y' hy' hG']; exact ⟨a6, fun h => absurd h hm⟩
          · rw [hu y' hy' (hπG y' hy' hG')]; exact ⟨a10, fun h => absurd h hm⟩
      · obtain ⟨t, t', a1, a2, a3, ⟨a4, a5, a6, a7⟩, a8, a9, a10, a11⟩ := hav v v (Or.inl rfl) U hU
        exact ⟨t, t', a1, a2, a3, ⟨a4, a5, fun y' hy' hG' => absurd hG' (TE v hv y' hy')⟩, a8, a9,
          fun y' hy' hG' => absurd (hπG y' hy' hG') (TE v hv y' hy')⟩)
  let φ : Fin n → Fin n := fun u => if hu : ∃ y ∈ J, w y = u then hu.choose else
    if hu : ∃ y ∈ Mv, u ∈ K y then h hu.choose else ψ u
  have φw : ∀ y ∈ J, φ (w y) = y := by
    intro y hy
    have hu : ∃ y' ∈ J, w y' = w y := ⟨y, hy, rfl⟩
    have e1 : φ (w y) = hu.choose := dif_pos hu
    rw [e1]
    exact winj _ hu.choose_spec.1 y hy hu.choose_spec.2
  have KBs : ∀ y, ∀ u ∈ K y, u ∈ Bl F (w y) := fun y u hu => KB y u hu u (self_Nb _)
  have φp : ∀ y ∈ Mv, ∀ u ∈ K y, u ≠ w y → φ u = h y := by
    intro y hy u hu hne
    have h1 : ¬ ∃ y' ∈ J, w y' = u := by
      rintro ⟨y', hy', he⟩
      have := same y (MJ y hy) y' hy' u (KBs y u hu) (he ▸ wB y')
      exact hne (by rw [← he, this])
    have h2 : ∃ y' ∈ Mv, u ∈ K y' := ⟨y, hy, hu⟩
    have e1 : φ u = h h2.choose := by
      change dite _ _ _ = _
      rw [dif_neg h1, dif_pos h2]
    rw [e1, same _ (MJ _ h2.choose_spec.1) y (MJ y hy) u (KBs _ u h2.choose_spec.2) (KBs y u hu)]
  have φT : ∀ v ∈ T, φ v = ψ v := by
    intro v hv
    have h1 : ¬ ∃ y' ∈ J, w y' = v := by
      rintro ⟨y', hy', he⟩
      exact TK v hv y' hy' (he ▸ wK y')
    have h2 : ¬ ∃ y' ∈ Mv, v ∈ K y' := by
      rintro ⟨y', hy', he⟩
      exact TK v hv y' (MJ y' hy') he
    change dite _ _ _ = _
    rw [dif_neg h1, dif_neg h2]
  let Z := Z0 ∪ E
  have ZC : ∀ z ∈ Z, (∃ y ∈ J, z = w y) ∨ (∃ y ∈ Mv, z ∈ K y ∧ z ≠ w y) ∨ z ∈ T := by
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · by_cases hk : ∀ y ∈ J, z ∉ K y
      · exact Or.inr (Or.inr (mem_union_left _ (mem_filter.2 ⟨hz, hk⟩)))
      · push Not at hk
        obtain ⟨y, hy, hk⟩ := hk
        by_cases he : z = w y
        · exact Or.inl ⟨y, hy, he⟩
        · exact Or.inr (Or.inl ⟨y, (((mK y z).1 hk).resolve_left he).1, hk, he⟩)
    · exact Or.inr (Or.inr (mem_union_right _ hz))
  have KZ : ∀ y ∈ J, ∀ u ∈ K y, u ∈ Z := fun y hy u hu =>
    mem_union_left _ ((mZ0 u).2 ⟨y, hy, mem_union_left _ hu⟩)
  have JX : ∀ y ∈ J, y ∉ Mv → y ∈ X := fun y hy hm => (mem_union.1 hy).resolve_right hm
  -- core vertices against all of `Z`
  have core : ∀ y ∈ J, ∀ u ∈ K y, ∀ v ∈ Z, F.Adj u v → H.Adj (φ u) (φ v) := by
    intro y hy u hu v hv huv
    have hvB : v ∈ Bl F (w y) := KB y u hu v (adj_Nb huv)
    rcases ZC v hv with ⟨y', hy', rfl⟩ | ⟨y', hy', hk, hne⟩ | hT
    · have := same y hy y' hy' _ hvB (wB y')
      subst this
      have hne : u ≠ w y := huv.ne
      have hm := (((mK y u).1 hu).resolve_left hne).1
      rw [φw y hy, φp y hm u hu hne]
      exact (hMb y hm).2.2.2.2.symm
    · have := same y hy y' (MJ y' hy') _ hvB (KBs y' v hk)
      subst this
      by_cases he : u = w y
      · rw [he, φw y hy, φp y hy' v hk hne]
        exact (hMb y hy').2.2.2.2
      · exact absurd (Kuniq y hy' u hu v hk he hne) huv.ne
    · have hG := clK y u hu v (Tc v hT) huv
      have g := (ψ1 v hT).1.2.2 y hy hG
      rw [φT v hT]
      by_cases he : u = w y
      · rw [he, φw y hy]; exact g.1
      · have hm := (((mK y u).1 hu).resolve_left he).1
        rw [φp y hm u hu he]; exact g.2 hm
  refine ⟨c, Z, φ, ?_, ?_, ?_, ?_, ?_, ?_, cm, ?_, ?_, hEv, ?_, ?_⟩
  · intro i hi
    have h1 : (univ.filter fun u => c u = i) = (univ.filter fun u => d u = i) ∪ (Mv.filter fun y => b y = i).image w := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
      by_cases hm : ∃ y ∈ Mv, w y = u
      · obtain ⟨y, hy, rfl⟩ := hm
        rw [cM y hy, (hw1 y hy).1]
        constructor
        · intro hh; exact Or.inr ⟨y, ⟨hy, hh⟩, rfl⟩
        · rintro (hh | ⟨y', ⟨hy', hh⟩, he⟩)
          · exact absurd hh.symm hi
          · rw [← winj y' (MJ y' hy') y (MJ y hy) he]; exact hh
      · push Not at hm
        rw [cN u hm]
        constructor
        · exact Or.inl
        · rintro (hh | ⟨y', ⟨hy', hh⟩, he⟩)
          · exact hh
          · exact absurd he (hm y' hy')
    rw [h1, card_union_of_disjoint, card_image_of_injOn]
    · intro y hy y' hy' he
      exact winj y (MJ y (mem_filter.1 hy).1) y' (MJ y' (mem_filter.1 hy').1) he
    · rw [disjoint_left]
      intro u hu hu'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hu'
      have := (mem_filter.1 hu).2
      rw [(hw1 y (mem_filter.1 hy).1).1] at this
      exact hi this.symm
  · intro u
    by_cases hm : ∃ y ∈ Mv, w y = u
    · obtain ⟨y, hy, rfl⟩ := hm
      rw [cM y hy]; exact hb3 y
    · push Not at hm
      rw [cN u hm]; exact hd3 u
  · intro z hz
    rcases ZC z hz with ⟨y, hy, rfl⟩ | ⟨y, hy, hk, hne⟩ | hT
    · rw [φw y hy, cJ y hy]
    · rw [φp y hy z hk hne, cK y (MJ y hy) z hk]; exact (hMb y hy).2.1
    · rw [φT z hT, Tc z hT]; exact (ψ1 z hT).1.1
  · have key : ∀ z ∈ Z, ∀ z' ∈ T, φ z = φ z' → z = z' := by
      intro z hz z' hT' he
      obtain ⟨g1, g2, -⟩ := (ψ1 z' hT').1
      rw [φT z' hT'] at he
      rcases ZC z hz with ⟨y, hy, rfl⟩ | ⟨y, hy, hk, hne⟩ | hT
      · rw [φw y hy] at he
        by_cases hm : y ∈ Mv
        · exact absurd (he ▸ g1) (hMb y hm).1
        · exact absurd (he ▸ JX y hy hm) g2
      · rw [φp y hy z hk hne] at he
        have h1 := (hMb y hy).1
        rw [← (hMb y hy).2.1, he] at h1
        exact absurd g1 h1
      · rw [φT z hT] at he; exact ψ2 z hT z' hT' he
    have key2 : ∀ y ∈ J, ∀ y' ∈ Mv, y ≠ h y' := by
      intro y hy y' hy' he
      obtain ⟨-, -, h1, h2, -⟩ := hMb y' hy'
      rcases mem_union.1 hy with hh | hh
      · exact h1 (he ▸ hh)
      · exact h2 (he ▸ hh)
    intro z hz z' hz' he
    rcases ZC z' hz' with ⟨y', hy', rfl⟩ | ⟨y', hy', hk', hne'⟩ | hT'
    · rcases ZC z hz with ⟨y, hy, rfl⟩ | ⟨y, hy, hk, hne⟩ | hT
      · rw [φw y hy, φw y' hy'] at he; rw [he]
      · rw [φp y hy z hk hne, φw y' hy'] at he; exact absurd he.symm (key2 y' hy' y hy)
      · exact (key _ hz' z hT he.symm).symm
    · rcases ZC z hz with ⟨y, hy, rfl⟩ | ⟨y, hy, hk, hne⟩ | hT
      · rw [φw y hy, φp y' hy' z' hk' hne'] at he; exact absurd he (key2 y hy y' hy')
      · rw [φp y hy z hk hne, φp y' hy' z' hk' hne'] at he
        have := hinj y hy y' hy' he
        subst this
        exact Kuniq y hy z hk z' hk' hne hne'
      · exact (key _ hz' z hT he.symm).symm
    · exact key z hz z' hT' he
  · intro u hu v hv huv
    rcases ZC u hu with ⟨y, hy, rfl⟩ | ⟨y, hy, hk, hne⟩ | hT
    · exact core y hy _ (wK y) v hv huv
    · exact core y (MJ y hy) u hk v hv huv
    · rcases ZC v hv with ⟨y, hy, rfl⟩ | ⟨y, hy, hk, hne⟩ | hT'
      · exact (core y hy _ (wK y) u hu huv.symm).symm
      · exact (core y (MJ y hy) v hk u hu huv.symm).symm
      · have h1 := π1 u hT v hT' huv
        have h2 := (ψ1 u hT).2.2 (by rw [h1]; exact huv.ne')
        rw [h1] at h2
        rw [φT u hT, φT v hT']; exact h2
  · intro u v huv hu huv'
    by_cases h2 : c u = 2
    · refine ⟨h2, fun hv => hu ?_⟩
      rcases mem_union.1 hv with hv | hv
      · obtain ⟨y, hy, hG⟩ := (mZ0 v).1 hv
        exact mem_union_left _ ((mZ0 u).2 ⟨y, hy, cl2 y v hG u (huv' ▸ h2) h2 huv.symm⟩)
      · exact absurd huv.symm ((hE1 v hv).2.2 u h2)
    · exfalso
      have e1 : c u = d u := cN u fun y hy he => hu (KZ y (MJ y hy) u (he ▸ wK y))
      by_cases hm : ∃ y ∈ Mv, w y = v
      · obtain ⟨y, hy, rfl⟩ := hm
        exact hu (KZ y (MJ y hy) u ((mK y u).2 (Or.inr ⟨hy, huv.symm, by rw [huv', cM y hy]⟩)))
      · push Not at hm
        rw [e1, cN v hm] at huv'
        exact h2 (e1 ▸ hd1 u v huv huv')
  · intro y hy
    have hyJ : y ∈ J := mem_union_left _ hy
    exact mem_image.2 ⟨w y, KZ y hyJ _ (wK y), φw y hyJ⟩
  · have := card_union_le Z0 E
    change (Z0 ∪ E).card ≤ _
    omega
  · intro u hu h2 q hq huq
    rcases ZC q hq with ⟨y, hy, rfl⟩ | ⟨y, hy, hk, hne⟩ | hT
    · exact absurd (mem_union_left _ ((mZ0 u).2 ⟨y, hy, clK y _ (wK y) u h2 huq.symm⟩)) hu
    · exact absurd (mem_union_left _ ((mZ0 u).2 ⟨y, MJ y hy, clK y _ hk u h2 huq.symm⟩)) hu
    · exact Tc q hT
  · have hX' : ∀ q ∈ Z, φ q ∈ X → ∃ y ∈ J, q = w y := by
      intro q hq hqX
      rcases ZC q hq with hh | ⟨y, hy, hk, hne⟩ | hT
      · exact hh
      · rw [φp y hy q hk hne] at hqX; exact absurd hqX (hMb y hy).2.2.1
      · rw [φT q hT] at hqX; exact absurd hqX (ψ1 q hT).1.2.1
    intro u _ q hq q' hq' h1 h2 h3 h4
    obtain ⟨y, hy, rfl⟩ := hX' q hq h3
    obtain ⟨y', hy', rfl⟩ := hX' q' hq' h4
    rw [same y hy y' hy' u (KB y _ (wK y) u (adj_Nb h1.symm)) (KB y' _ (wK y') u (adj_Nb h2.symm))]

theorem orient {n : ℕ} (H : SimpleGraph (Fin n)) (B X : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (h1 : ∀ m ∈ M, m.1 ∈ B ∧ m.2 ∈ B ∧ H.Adj m.1 m.2 ∧ (m.1 ∉ X ∨ m.2 ∉ X))
    (h2 : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → m.1 ≠ m'.1 ∧ m.1 ≠ m'.2 ∧ m.2 ≠ m'.1 ∧ m.2 ≠ m'.2) :
    ∃ (A : Finset (Fin n)) (h : Fin n → Fin n), A.card = M.card ∧
      (∀ y ∈ A, y ∈ B ∧ h y ∈ B ∧ h y ∉ X ∧ h y ∉ A ∧ H.Adj y (h y)) ∧
      ∀ y ∈ A, ∀ y' ∈ A, h y = h y' → y = y' := by
  classical
  let o : Fin n × Fin n → Fin n × Fin n := fun m => if m.2 ∈ X then (m.2, m.1) else m
  have o1 : ∀ m ∈ M, (o m).1 ∈ B ∧ (o m).2 ∈ B ∧ H.Adj (o m).1 (o m).2 ∧ (o m).2 ∉ X := by
    intro m hm
    obtain ⟨a, b, c, d⟩ := h1 m hm
    by_cases hx : m.2 ∈ X
    · have e1 : o m = (m.2, m.1) := if_pos hx
      rw [e1]; exact ⟨b, a, c.symm, d.resolve_right (not_not.2 hx)⟩
    · have e1 : o m = m := if_neg hx
      rw [e1]; exact ⟨a, b, c, hx⟩
  have o2 : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → (o m).1 ≠ (o m').1 ∧ (o m).1 ≠ (o m').2 ∧ (o m).2 ≠ (o m').1 ∧ (o m).2 ≠ (o m').2 := by
    intro m hm m' hm' hne
    obtain ⟨a, b, c, d⟩ := h2 m hm m' hm' hne
    by_cases hx : m.2 ∈ X <;> by_cases hx' : m'.2 ∈ X <;> simp only [o, hx, hx', if_true, if_false]
    · exact ⟨d, c, b, a⟩
    · exact ⟨c, d, a, b⟩
    · exact ⟨b, a, d, c⟩
    · exact ⟨a, b, c, d⟩
  have oi : ∀ m ∈ M, ∀ m' ∈ M, (o m).1 = (o m').1 → m = m' := by
    intro m hm m' hm' he
    by_contra hne
    exact (o2 m hm m' hm' hne).1 he
  let h : Fin n → Fin n := fun y => if hy : ∃ m ∈ M, (o m).1 = y then (o hy.choose).2 else y
  have hh : ∀ m ∈ M, h (o m).1 = (o m).2 := by
    intro m hm
    have hy : ∃ m' ∈ M, (o m').1 = (o m).1 := ⟨m, hm, rfl⟩
    have e1 : h (o m).1 = (o hy.choose).2 := dif_pos hy
    rw [e1, oi _ hy.choose_spec.1 m hm hy.choose_spec.2]
  refine ⟨M.image fun m => (o m).1, h, card_image_of_injOn fun m hm m' hm' he => oi m hm m' hm' he, ?_, ?_⟩
  · intro y hy
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
    obtain ⟨a, b, c, d⟩ := o1 m hm
    rw [hh m hm]
    refine ⟨a, b, d, fun hc => ?_, c⟩
    obtain ⟨m', hm', he⟩ := mem_image.1 hc
    by_cases hne : m' = m
    · rw [hne] at he; exact c.ne he
    · exact (o2 m' hm' m hm hne).2.1 he
  · intro y hy y' hy' he
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
    obtain ⟨m', hm', rfl⟩ := mem_image.1 hy'
    rw [hh m hm, hh m' hm'] at he
    by_cases hne : m = m'
    · rw [hne]
    · exact absurd he (o2 m hm m' hm' hne).2.2.2

theorem tot {n : ℕ} (g : Fin n → Fin 4) : (univ.filter fun u => g u = 0).card + (univ.filter fun u => g u = 1).card +
    (univ.filter fun u => g u = 2).card + (univ.filter fun u => g u = 3).card = n := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin 4))) (f := g)
    (fun u _ => mem_coe.2 (mem_univ _))
  rw [Fin.sum_univ_four, card_univ, Fintype.card_fin] at h
  exact h.symm

set_option maxHeartbeats 3200000 in
theorem robust_nat {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (d : Fin n → Fin 4) (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3)
    (hd1 : ∀ u v, F.Adj u v → d u = d v → d u = 2)
    (hd2 : ∀ u v w, d u = 2 → d v = 2 → d w = 2 → F.Adj u v → F.Adj u w → v = w)
    (hd3 : ∀ u, d u ≠ 3) (hdc : (univ.filter fun u => d u = 2).card = n / 2)
    (hκ0 : n ≤ 4 * (univ.filter fun u => d u = 0).card + 2 ∧ 4 * (univ.filter fun u => d u = 0).card ≤ n + 3)
    (hκ1 : n ≤ 4 * (univ.filter fun u => d u = 1).card + 2 ∧ 4 * (univ.filter fun u => d u = 1).card ≤ n + 3)
    (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n)
    (S : Fin 2 → Finset (Fin n)) (hS : Disjoint (S 0) (S 1)) (f e x : ℕ) (hf : 1 ≤ f) (hfe : 1000 * x ≤ e)
    (hfx : 100 * f ≤ x) (hen : 4000 * e ≤ n) (hx : n * (8 * f) ≤ e * (x - 50 * f))
    (hS1 : ∀ i, n ≤ 4 * (S i).card + 4 * f)
    (hS2 : ∀ i, ((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card ≤ f * f)
    (h3 : ∀ A : Finset (Fin n), Disjoint (S 0) A → Disjoint (S 1) A → n ≤ 4 * A.card + 40 * e → ∃ u ∈ A, ∃ v ∈ A, H.Adj u v)
    (h4 : ∀ A B : Finset (Fin n), Disjoint A B → n ≤ 4 * A.card + 40 * e → n ≤ 4 * B.card + 40 * e → ∃ u ∈ A, ∃ v ∈ B, H.Adj u v) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  let ι : Fin 2 → Fin 4 := ![0, 1]
  have ι0 : ι 0 = 0 := rfl
  have ι1 : ι 1 = 1 := rfl
  have ι2 : ∀ j, ι j ≠ 2 := by intro j; fin_cases j <;> simp [ι]
  have cs : ∀ i : Fin 4, i ≠ 3 → i = 2 ∨ ∃ j, i = ι j := by
    intro i hi
    fin_cases i
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl rfl
    · exact absurd rfl hi
  let κ : Fin 2 → ℕ := fun i => (univ.filter fun u => d u = ι i).card
  have κa : ∀ i, n ≤ 4 * κ i + 2 := by intro i; fin_cases i; exacts [hκ0.1, hκ1.1]
  have κb : ∀ i, 4 * κ i ≤ n + 3 := by intro i; fin_cases i; exacts [hκ0.2, hκ1.2]
  have κt : κ 0 + κ 1 + n / 2 = n := by
    have h1 := tot d
    have h2 : (univ.filter fun u => d u = 3).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; exact fun u _ => hd3 u
    rw [hdc, h2] at h1
    exact h1
  obtain ⟨B, X, hBd, hXc, L1, L2, L3, L4, L5⟩ := layout H hG S hS f e x hf hfe hfx (by omega) hx hS1 hS2 κ κa κb
  let b : Fin n → Fin 4 := fun y => if y ∈ B 0 then 0 else if y ∈ B 1 then 1 else 2
  have mb : ∀ i y, b y = ι i ↔ y ∈ B i := by
    intro i y
    have hd : y ∈ B 0 → y ∉ B 1 := fun h => disjoint_left.1 hBd h
    by_cases h0 : y ∈ B 0
    · have := hd h0
      fin_cases i <;> simp [b, ι, h0, this]
    · by_cases h1 : y ∈ B 1 <;> fin_cases i <;> simp [b, ι, h0, h1]
  have hb3 : ∀ y, b y ≠ 3 := by
    intro y
    by_cases h0 : y ∈ B 0 <;> by_cases h1 : y ∈ B 1 <;> simp [b, h0, h1]
  have b2 : ∀ y, b y = 2 → ∀ i, y ∉ B i := fun y hy i hi => ι2 i (((mb i y).2 hi).symm.trans hy)
  have bc : ∀ i, (univ.filter fun y => b y = ι i) = B i := by
    intro i; ext y; simp [mb i y]
  have bC : n ≤ 2 * (univ.filter fun y => b y = 2).card + 4 * x + 1 ∧ 2 * (univ.filter fun y => b y = 2).card ≤ n := by
    have h1 := tot b
    have h2 : (univ.filter fun u => b u = 3).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; exact fun u _ => hb3 u
    have e0 : (univ.filter fun u => b u = 0).card = (B 0).card := congrArg card (bc 0)
    have e1 : (univ.filter fun u => b u = 1).card = (B 1).card := congrArg card (bc 1)
    have a0 := (L5 0).1; have a1 := (L5 1).1; have a2 := (L5 0).2.1; have a3 := (L5 1).2.1
    omega
  obtain ⟨M0, m1, m2, m3⟩ := (L5 0).2.2
  obtain ⟨M1, m1', m2', m3'⟩ := (L5 1).2.2
  obtain ⟨A0, g0, a1, a2, a3⟩ := orient H (B 0) X M0 m2 m3
  obtain ⟨A1, g1, a1', a2', a3'⟩ := orient H (B 1) X M1 m2' m3'
  have dB : ∀ y, y ∈ B 0 → y ∈ B 1 → False := fun y h h' => disjoint_left.1 hBd h h'
  let Mv := A0 ∪ A1
  let h : Fin n → Fin n := fun y => if y ∈ A0 then g0 y else g1 y
  have hh0 : ∀ y ∈ A0, h y = g0 y := fun y hy => if_pos hy
  have hh1 : ∀ y ∈ A1, h y = g1 y := fun y hy => if_neg fun h0 => dB y (a2 y h0).1 (a2' y hy).1
  have hMb : ∀ y ∈ Mv, b y ≠ 2 ∧ b (h y) = b y ∧ h y ∉ X ∧ h y ∉ Mv ∧ H.Adj y (h y) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨c1, c2, c3, c4, c5⟩ := a2 y hy
      rw [hh0 y hy, (mb 0 y).2 c1, (mb 0 _).2 c2]
      refine ⟨ι2 0, rfl, c3, fun hc => ?_, c5⟩
      rcases mem_union.1 hc with hc | hc
      · exact c4 hc
      · exact dB _ c2 (a2' _ hc).1
    · obtain ⟨c1, c2, c3, c4, c5⟩ := a2' y hy
      rw [hh1 y hy, (mb 1 y).2 c1, (mb 1 _).2 c2]
      refine ⟨ι2 1, rfl, c3, fun hc => ?_, c5⟩
      rcases mem_union.1 hc with hc | hc
      · exact dB _ (a2 _ hc).1 c2
      · exact c4 hc
  have hinj : ∀ y ∈ Mv, ∀ y' ∈ Mv, h y = h y' → y = y' := by
    intro y hy y' hy' he
    rcases mem_union.1 hy with hy | hy <;> rcases mem_union.1 hy' with hy' | hy'
    · rw [hh0 y hy, hh0 y' hy'] at he; exact a3 y hy y' hy' he
    · rw [hh0 y hy, hh1 y' hy'] at he
      exact (dB _ (a2 y hy).2.1 (he ▸ (a2' y' hy').2.1)).elim
    · rw [hh1 y hy, hh0 y' hy'] at he
      exact (dB _ (a2 y' hy').2.1 (he ▸ (a2' y hy).2.1)).elim
    · rw [hh1 y hy, hh1 y' hy'] at he; exact a3' y hy y' hy' he
  have A0c : A0.card = (B 0).card - κ 0 := a1.trans m1
  have A1c : A1.card = (B 1).card - κ 1 := a1'.trans m1'
  have Jc : (X ∪ Mv).card ≤ 3 * x := by
    have h1 := card_union_le X Mv
    have h2 : Mv.card ≤ A0.card + A1.card := card_union_le _ _
    have := (L5 0).2.1; have := (L5 1).2.1
    omega
  obtain ⟨w, hw, hw3⟩ := far F hF (fun j w => if j ∈ Mv then
      (d w = 2 ∧ ((univ.filter fun v => d v = b j).filter fun v => F.Adj w v).card ≤ 1) else d w = b j)
    (X ∪ Mv) (12288 * x) (by
      intro j hj R hR
      have hsz : ∀ i, i ≠ 3 → 12288 * x < (univ.filter fun v => d v = i).card := by
        intro i hi
        rcases cs i hi with rfl | ⟨i, rfl⟩
        · rw [hdc]; omega
        · have := κa i
          change _ < κ i
          omega
      by_cases hm : j ∈ Mv
      · simp only [hm, if_true]
        obtain ⟨i, hi⟩ := (cs (b j) (hb3 j)).resolve_left (hMb j hm).1
        obtain ⟨w, hw1, hw2, hw3⟩ := pickW F hF (univ.filter fun v => d v = 2) (univ.filter fun v => d v = b j) R (by
          rw [hdc, hi]
          have := κb i
          change 3 * κ i + _ < _
          omega)
        exact ⟨w, hw1, (mem_filter.1 hw2).2, hw3⟩
      · simp only [hm, if_false]
        obtain ⟨w, hw1, hw2⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hR (hsz (b j) (hb3 j)))
        exact ⟨w, hw2, (mem_filter.1 hw1).2⟩) (by omega) ⟨0, by omega⟩
  have dS : ∀ A : Finset (Fin n), (∀ t ∈ A, b t = 2 ∧ t ∉ X) → ∀ i, Disjoint (S i) A := by
    intro A hA i
    rw [disjoint_right]
    intro t ht htS
    exact b2 t (hA t ht).1 i (L4 t (hA t ht).2 i htS)
  obtain ⟨c, Z, φ, c1, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := gadgets F H d b hF hd1 hd2 hd3 hb3 X Mv h hMb hinj w
    (by intro y hy; have := hw y (mem_union_right _ hy); simpa only [hy, if_true] using this)
    (by intro y hy hm; have := hw y (mem_union_left _ hy); simpa only [hm, if_false] using this) hw3 (by
      intro y y1 hy1 U hU
      let A := univ.filter fun t => b t = 2 ∧ t ∉ X ∧ t ∉ U ∧ H.Adj y t ∧ H.Adj y1 t
      have mA : ∀ t, t ∈ A ↔ b t = 2 ∧ t ∉ X ∧ t ∉ U ∧ H.Adj y t ∧ H.Adj y1 t := by intro t; simp [A]
      obtain ⟨Q, hQ, hQ2⟩ : ∃ Q : Finset (Fin n), Q.card ≤ e ∧ ∀ t, b t = 2 → t ≠ y1 → ¬ H.Adj y1 t → H.Adj y t → t ∈ Q := by
        rcases hy1 with rfl | ⟨h1, h2⟩
        · exact ⟨∅, by simp, fun t _ _ q1 q2 => absurd q2 q1⟩
        · obtain ⟨i, hi⟩ := (cs (b y1) (hb3 y1)).resolve_left h2
          refine ⟨_, L2 y1 h1 i ((mb i y1).1 hi), fun t q1 q2 q3 _ => ?_⟩
          exact mem_filter.2 ⟨mem_univ _, (SimpleGraph.compl_adj _ _ _).2 ⟨q2.symm, q3⟩, b2 t q1 i⟩
      have hsub : (univ.filter fun t => b t = 2) ⊆ (A ∪ X) ∪ (U ∪ (univ.filter fun t => Hᶜ.Adj y t)) ∪ (Q ∪ {y, y1}) := by
        intro t ht
        have ht := (mem_filter.1 ht).2
        by_contra hn
        simp only [mem_union, mem_insert, mem_singleton, not_or, mem_filter, mem_univ, true_and, mA,
          SimpleGraph.compl_adj] at hn
        obtain ⟨⟨⟨n1, n2⟩, n3, n4⟩, n5, n6, n7⟩ := hn
        have p1 : H.Adj y t := by
          by_contra hc
          exact n4 ⟨fun h => n6 h.symm, hc⟩
        have p2 : H.Adj y1 t := by
          by_contra hc
          exact n5 (hQ2 t ht n7 hc p1)
        exact n1 ⟨ht, n2, n3, p1, p2⟩
      have k0 := card_le_card hsub
      have k1 := card_union_le ((A ∪ X) ∪ (U ∪ (univ.filter fun t => Hᶜ.Adj y t))) (Q ∪ {y, y1})
      have k2 := card_union_le (A ∪ X) (U ∪ (univ.filter fun t => Hᶜ.Adj y t))
      have k3 := card_union_le A X
      have k4 := card_union_le U (univ.filter fun t => Hᶜ.Adj y t)
      have k5 := card_union_le Q {y, y1}
      have k6 : ({y, y1} : Finset (Fin n)).card ≤ 2 := card_le_two
      have k7 := hG y
      obtain ⟨t, ht, t', ht', htt⟩ := h3 A (dS A (fun t ht => ⟨((mA t).1 ht).1, ((mA t).1 ht).2.1⟩) 0)
        (dS A (fun t ht => ⟨((mA t).1 ht).1, ((mA t).1 ht).2.1⟩) 1) (by omega)
      obtain ⟨p1, p2, p3, p4, p5⟩ := (mA t).1 ht
      obtain ⟨q1, q2, q3, q4, q5⟩ := (mA t').1 ht'
      exact ⟨t, t', p3, q3, htt, ⟨p1, p2, p4, p5⟩, q1, q2, q4, q5⟩)
  have Zc : Z.card ≤ 192 * x + 1 := by omega
  -- class sizes agree
  have MvF : ∀ i, (Mv.filter fun y => b y = ι i).card = (B i).card - κ i := by
    have e0 : (Mv.filter fun y => b y = ι 0) = A0 := by
      ext y
      rw [mem_filter, mb 0 y]
      constructor
      · rintro ⟨h1, h2⟩
        exact (mem_union.1 h1).resolve_right fun h3 => dB y h2 (a2' y h3).1
      · exact fun h1 => ⟨mem_union_left _ h1, (a2 y h1).1⟩
    have e1 : (Mv.filter fun y => b y = ι 1) = A1 := by
      ext y
      rw [mem_filter, mb 1 y]
      constructor
      · rintro ⟨h1, h2⟩
        exact (mem_union.1 h1).resolve_left fun h3 => dB y (a2 y h3).1 h2
      · exact fun h1 => ⟨mem_union_right _ h1, (a2' y h1).1⟩
    intro i
    fin_cases i
    · exact (congrArg card e0).trans A0c
    · exact (congrArg card e1).trans A1c
  have cι : ∀ i, (univ.filter fun u => c u = ι i).card = (univ.filter fun y => b y = ι i).card := by
    intro i
    rw [c1 (ι i) (ι2 i), MvF, bc]
    have := (L5 i).1
    change κ i + _ = _
    omega
  have c33 : (univ.filter fun u => c u = 3).card = (univ.filter fun y => b y = 3).card := by
    rw [filter_eq_empty_iff.2 fun u _ => c3 u, filter_eq_empty_iff.2 fun u _ => hb3 u]
  have hcnt : ∀ i, (univ.filter fun u => c u = i).card = (univ.filter fun y => b y = i).card := by
    intro i
    by_cases hi : i = 3
    · rw [hi]; exact c33
    rcases cs i hi with rfl | ⟨i, rfl⟩
    · have t1 := tot c
      have t2 := tot b
      have t3 : (univ.filter fun u => c u = 0).card = (univ.filter fun y => b y = 0).card := cι 0
      have t4 : (univ.filter fun u => c u = 1).card = (univ.filter fun y => b y = 1).card := cι 1
      omega
    · exact cι i
  -- the pairing of the free part of the dense class
  let R := univ.filter fun y => b y = 2 ∧ y ∉ Z.image φ
  have mR : ∀ y, y ∈ R ↔ b y = 2 ∧ y ∉ Z.image φ := by intro y; simp [R]
  have hsplitc : (univ.filter fun u => c u = 2).card = (univ.filter fun u => c u = 2 ∧ u ∉ Z).card + (Z.filter fun u => c u = 2).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext u; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
    · rw [disjoint_left]; intro u hu hu'; exact (mem_filter.1 hu).2.2 (mem_filter.1 hu').1
  have hsplitb : (univ.filter fun y => b y = 2).card = R.card + (Z.filter fun u => c u = 2).card := by
    have e1 : ((Z.filter fun u => c u = 2).image φ).card = (Z.filter fun u => c u = 2).card :=
      card_image_of_injOn fun u hu v hv he => c5 u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 he
    rw [← e1, ← card_union_of_disjoint]
    · congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_union, mR, mem_image]
      constructor
      · intro hy
        by_cases hz : ∃ a ∈ Z, φ a = y
        · obtain ⟨a, ha, rfl⟩ := hz
          exact Or.inr ⟨a, ⟨ha, (c4 a ha) ▸ hy⟩, rfl⟩
        · exact Or.inl ⟨hy, hz⟩
      · rintro (hy | ⟨a, ⟨ha, ha2⟩, rfl⟩)
        · exact hy.1
        · rw [c4 a ha]; exact ha2
    · rw [disjoint_left]
      intro y hy hy'
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hy'
      exact ((mR _).1 hy).2 (mem_image_of_mem _ (mem_filter.1 ha).1)
  have hRe : R.card = (univ.filter fun u => c u = 2 ∧ u ∉ Z).card := by
    have := hcnt 2
    omega
  have hZ2 : (Z.filter fun u => c u = 2).card ≤ Z.card := card_filter_le _ _
  have hRX : ∀ A, A ⊆ R → ∀ t ∈ A, b t = 2 ∧ t ∉ X := by
    intro A hA t ht
    obtain ⟨h1, h2⟩ := (mR t).1 (hA ht)
    exact ⟨h1, fun hX => h2 (c9 hX)⟩
  obtain ⟨ν, hν⟩ := pairR H R e hG (hRe ▸ c11) (by omega) (by omega) (by omega)
    (fun A hA hc => h3 A (dS A (hRX A hA) 0) (dS A (hRX A hA) 1) (by omega))
    (fun A A' _ _ hd h1 h2 => h4 A A' hd (by omega) (by omega))
  have xX : ∀ y, y ∉ Z.image φ → y ∉ X := fun y hy hX => hy (c9 hX)
  refine finish F H c b Z φ ν e (fun i => if i = 2 then 0 else (9 * n + 40 * e) / 40 + 3 * e) hF hcnt c4 c5 c6 c7
    (fun u v z _ h1 h2 h3 h4 h5 => c8 u v z h1 h2 h3 h4 h5) ?_ ?_ ?_ ?_ (if_pos rfl)
  · intro y h1 h2
    obtain ⟨q1, q2, q3⟩ := hν y ((mR y).2 ⟨h1, h2⟩)
    obtain ⟨q4, q5⟩ := (mR _).1 q1
    exact ⟨q4, q5, q2, q3⟩
  · intro y hy i hi
    by_cases hi3 : i = 3
    · rw [hi3, filter_eq_empty_iff.2 fun u _ hu => hb3 u hu.2]; simp
    rcases cs i hi3 with rfl | ⟨i, rfl⟩
    · obtain ⟨j, hj⟩ := (cs (b y) (hb3 y)).resolve_left hi.symm
      refine (card_le_card fun t ht => ?_).trans (L2 y (xX y hy) j ((mb j y).1 hj))
      obtain ⟨-, q1, q2⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, q1, b2 t q2 j⟩
    · refine (card_le_card fun t ht => ?_).trans (L1 y (xX y hy) i fun hc => hi ((mb i y).2 hc).symm)
      obtain ⟨-, q1, q2⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨(mb i t).1 q2, q1⟩
  · intro u hu
    rcases cs (c u) (c3 u) with h2 | ⟨i, hi⟩
    · rw [filter_eq_empty_iff.2]
      · simp
      · intro q hq hh
        exact hh.2 (h2.trans (c12 u hu h2 q hq hh.1).symm)
    · have hne : c u ≠ 2 := hi ▸ ι2 i
      simp only [hne, if_false]
      set Q := Z.filter (fun q => F.Adj u q ∧ c u ≠ c q) with hQ
      have Q3 : Q.card ≤ 3 := (card_le_card fun q hq => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.1⟩).trans (hF u)
      have Q1 : (Q.filter fun q => φ q ∈ X).card ≤ 1 := by
        rw [card_le_one]
        intro q hq q' hq'
        obtain ⟨r1, r2⟩ := mem_filter.1 hq
        obtain ⟨r1', r2'⟩ := mem_filter.1 hq'
        exact c13 u hu q (mem_filter.1 r1).1 q' (mem_filter.1 r1').1 (mem_filter.1 r1).2.1 (mem_filter.1 r1').2.1 r2 r2'
      have term : ∀ q ∈ Q, (univ.filter fun t => Hᶜ.Adj (φ q) t ∧ b t = c u).card ≤
          e + if φ q ∈ X then (9 * n + 40 * e) / 40 else 0 := by
        intro q hq
        obtain ⟨r1, r2, r3⟩ := mem_filter.1 hq
        have hnB : φ q ∉ B i := by
          intro hc
          have := (mb i _).2 hc
          rw [c4 q r1] at this
          exact r3 (hi.trans this.symm)
        have hle : (univ.filter fun t => Hᶜ.Adj (φ q) t ∧ b t = c u).card ≤ ((B i).filter fun t => Hᶜ.Adj (φ q) t).card := by
          refine card_le_card fun t ht => ?_
          obtain ⟨-, q1, q2⟩ := mem_filter.1 ht
          exact mem_filter.2 ⟨(mb i t).1 (q2.trans hi), q1⟩
        by_cases hX : φ q ∈ X
        · rw [if_pos hX]
          have := L3 (φ q) i hnB
          omega
        · rw [if_neg hX]
          have := L1 (φ q) hX i hnB
          omega
      refine (sum_le_sum term).trans ?_
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
      have z1 := Nat.mul_le_mul_right e Q3
      have z2 := Nat.mul_le_mul_right ((9 * n + 40 * e) / 40) Q1
      omega
  · intro u hu
    rcases cs (c u) (c3 u) with h2 | ⟨i, hi⟩
    · rw [h2, if_pos rfl, hcnt 2]
      omega
    · have hne : c u ≠ 2 := hi ▸ ι2 i
      rw [if_neg hne, hi, cι i, bc i]
      have := (L5 i).1
      have := κa i
      omega

set_option maxHeartbeats 1600000 in
theorem target : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro ε₃ h30 h31 ε₄ h40 h43
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε₄ / 4000 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 / 32000 := by rw [hη]; linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = η ^ 2 / 256000 := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θη : θ ≤ η := by rw [hθ]; nlinarith
  have hε : θ ^ 2 ≤ θ := by nlinarith
  refine ⟨θ ^ 2, by positivity, by rw [hη] at θη; linarith, ⌈1000000 / η ^ 2⌉₊ + 1, ?_⟩
  intro n hn F H _ _ d hF hd1 hd2 hdc hk0 hk1 hH hS3 hno3 hno4
  have hnR : 1000000 / η ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  have hnη : 1000000 ≤ (n : ℝ) * η ^ 2 := (div_le_iff₀ (by positivity)).1 hnR
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnη1 : 1000000 ≤ (n : ℝ) * η := by nlinarith
  -- constants
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = ⌊η * n⌋₊ := ⟨_, rfl⟩
  have e1 : (e : ℝ) ≤ η * n := he ▸ Nat.floor_le (by positivity)
  have e2 : η * n < e + 1 := he ▸ Nat.lt_floor_add_one _
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = ⌊(e : ℝ) / 1000⌋₊ := ⟨_, rfl⟩
  have x1 : (x : ℝ) ≤ e / 1000 := hx ▸ Nat.floor_le (by positivity)
  have x2 : (e : ℝ) / 1000 < x + 1 := hx ▸ Nat.lt_floor_add_one _
  obtain ⟨f, hf⟩ : ∃ f : ℕ, f = ⌊η * x / 64⌋₊ := ⟨_, rfl⟩
  have f1 : (f : ℝ) ≤ η * x / 64 := hf ▸ Nat.floor_le (by positivity)
  have f2 : η * x / 64 < f + 1 := hf ▸ Nat.lt_floor_add_one _
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have fθ : θ * n ≤ f := by
    have z1 : (η * n - 1) / 1000 - 1 ≤ x := by linarith
    have z2 : η * ((η * n - 1) / 1000 - 1) ≤ η * x := mul_le_mul_of_nonneg_left z1 η0.le
    have z3 : θ * n = n * η ^ 2 / 256000 := by rw [hθ]; ring
    have z4 : η * ((η * n - 1) / 1000 - 1) = n * η ^ 2 / 1000 - η * (1001 / 1000) := by ring
    rw [z3]
    linarith
  have fθ1 : (1 : ℝ) ≤ θ * n := by
    have z3 : θ * n = n * η ^ 2 / 256000 := by rw [hθ]; ring
    rw [z3]; linarith
  have f100 : 100 * (f : ℝ) ≤ x := by nlinarith
  have f100' : 100 * f ≤ x := by exact_mod_cast f100
  have hxe : 1000 * x ≤ e := by
    have : 1000 * (x : ℝ) ≤ e := by linarith
    exact_mod_cast this
  have hen : 4000 * e ≤ n := by
    have : 4000 * (e : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hfx : n * (8 * f) ≤ e * (x - 50 * f) := by
    have z1 : ((x - 50 * f : ℕ) : ℝ) = x - 50 * f := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have z2 : (n : ℝ) * (8 * f) ≤ e * ((x - 50 * f : ℕ) : ℝ) := by
      rw [z1]
      have z3 : (n : ℝ) * (8 * f) ≤ n * (8 * (η * x / 64)) := by gcongr
      have z4 : (x : ℝ) / 2 ≤ x - 50 * f := by linarith
      have z5 : (e : ℝ) * (x / 2) ≤ e * (x - 50 * f) := by gcongr
      have z6 : (η * n / 2) * (x / 2) ≤ e * (x / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      have z7 : (n : ℝ) * (8 * (η * x / 64)) = η * n * x / 8 := by ring
      have z8 : (η * n / 2) * (x / 2) = η * n * x / 4 := by ring
      have z9 : 0 ≤ η * n * x := by positivity
      linarith
    exact_mod_cast z2
  have e10 : 10 * (e : ℝ) ≤ ε₄ * n := by
    have : η * n = ε₄ * n / 4000 := by rw [hη]; ring
    have : 0 ≤ ε₄ * n := by positivity
    linarith
  have big : ∀ (A : Finset (Fin n)) (ε' : ℝ), ε₄ ≤ ε' → n ≤ 4 * A.card + 40 * e → (1 / 4 - ε') * (n : ℝ) ≤ A.card := by
    intro A ε' h1 h2
    have h3 : (n : ℝ) ≤ 4 * A.card + 40 * e := by exact_mod_cast h2
    have h4 : ε₄ * n ≤ ε' * n := mul_le_mul_of_nonneg_right h1 n0
    linarith
  have hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n := by
    intro y
    have h1 := hH y
    have h2 := H.degree_compl y
    rw [Fintype.card_fin] at h2
    have h3 : (univ.filter fun x => Hᶜ.Adj y x).card = Hᶜ.degree y := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext x
      simp
    have h4 : H.degree y < n := by simpa using H.degree_lt_card_verts y
    omega
  obtain ⟨S, hSd, hS⟩ := hS3
  have hθn : θ ^ 2 * n ≤ θ * n := mul_le_mul_of_nonneg_right hε n0
  have hff : ∀ i, ((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card ≤ f * f := by
    intro i
    have h1 := (hS i).2
    have h2 : (θ * n) * (θ * n) ≤ (f : ℝ) * f := mul_self_le_mul_self (by positivity) fθ
    have h3 : (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ f * f := by
      refine h1.trans (le_trans (le_of_eq ?_) h2)
      ring
    exact_mod_cast h3
  let D : Fin n → Fin 4 := fun u => (d u).castSucc
  have D2 : ∀ u (i : Fin 3), D u = i.castSucc ↔ d u = i := fun u i => Fin.castSucc_inj
  have D22 : ∀ u, D u = 2 ↔ d u = 2 := fun u => D2 u 2
  have Dc : ∀ i : Fin 3, (univ.filter fun u => D u = i.castSucc).card = (univ.filter fun u => d u = i).card := by
    intro i; simp only [D2]
  have D3 : ∀ u, D u ≠ 3 := fun u hu => absurd hu (Fin.castSucc_lt_last (d u)).ne
  have k0 : (univ.filter fun u => D u = 0).card = (univ.filter fun u => d u = 0).card := Dc 0
  have k1 : (univ.filter fun u => D u = 1).card = (univ.filter fun u => d u = 1).card := Dc 1
  have k2 : (univ.filter fun u => D u = 2).card = (univ.filter fun u => d u = 2).card := Dc 2
  have kt := tot D
  have k3 : (univ.filter fun u => D u = 3).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; exact fun u _ => D3 u
  refine robust_nat F H D ?_ ?_ ?_ D3 (k2.trans hdc) (by omega) (by omega) hG S (hSd (by decide)) f e x ?_ hxe f100' hen hfx
    ?_ hff ?_ ?_
  · intro u
    have h1 := (F.degree_le_maxDegree u).trans hF
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    refine le_trans (card_le_card fun v hv => ?_) h1
    rw [SimpleGraph.mem_neighborFinset]
    exact (mem_filter.1 hv).2
  · intro u v huv he
    exact (D22 u).2 (hd1 u v huv (Fin.castSucc_injective 3 he))
  · intro u v z h1 h2 h3
    exact hd2 u v z ((D22 u).1 h1) ((D22 v).1 h2) ((D22 z).1 h3)
  · have : (1 : ℝ) ≤ f := fθ1.trans fθ
    exact_mod_cast this
  · intro i
    have h1 := (hS i).1
    have h2 : (n : ℝ) ≤ 4 * (S i).card + 4 * f := by linarith
    exact_mod_cast h2
  · intro A hA0 hA1 hA
    by_contra hc
    push Not at hc
    have h01 : Disjoint (S 0) (S 1) := hSd (by decide)
    have hSb : ∀ i, (1 / 4 - ε₃) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₃ * (n : ℝ) ^ 2 := by
      intro i
      have hle : θ ^ 2 ≤ ε₃ := by rw [hη] at θη; linarith
      refine ⟨le_trans ?_ (hS i).1, (hS i).2.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (by linarith) n0
      · exact mul_le_mul_of_nonneg_right hle (by positivity)
    have hAb : (1 / 4 - ε₃) * (n : ℝ) ≤ (A.card : ℝ) ∧
          (((A ×ˢ A).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₃ * (n : ℝ) ^ 2 := by
      refine ⟨big A ε₃ h43 hA, ?_⟩
      rw [filter_eq_empty_iff.2 fun p hp => hc p.1 (mem_product.1 hp).1 p.2 (mem_product.1 hp).2]
      simp only [card_empty, Nat.cast_zero]
      positivity
    apply hno3
    refine ⟨![S 0, S 1, A], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01
      · exact hA0
      · exact h01.symm
      · exact absurd rfl hij
      · exact hA1
      · exact hA0.symm
      · exact hA1.symm
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · exact hSb 0
      · exact hSb 1
      · exact hAb
  · intro A B hAB hA hB
    by_contra hc
    push Not at hc
    apply hno4
    refine ⟨A, B, hAB, big A ε₄ le_rfl hA, big B ε₄ le_rfl hB, ?_⟩
    rw [filter_eq_empty_iff.2 fun p hp => hc p.1 (mem_product.1 hp).1 p.2 (mem_product.1 hp).2]
    simp only [card_empty, Nat.cast_zero]
    positivity

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2.target
