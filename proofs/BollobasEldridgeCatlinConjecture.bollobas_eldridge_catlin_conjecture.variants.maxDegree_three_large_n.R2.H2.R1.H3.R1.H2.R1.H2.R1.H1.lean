import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Host side of the two-set case when the dense half may be almost split.

The dense half of the host needs a perfect matching after an explicit placement `Z -> φ`. By Tutte the
only obstruction is a split into two odd sides without edges between them (`dich`). The parity is
repaired by one change of the placement:
- `two`: two unmatched guest vertices go to different sides;
- `flip2`: a neighbour of a moved vertex goes to either side. `layout2` sends each moved vertex that
  sees one side only to the dense half;
- `repair0`: no vertex is moved, the dense half has `n / 2` vertices, so a host vertex sees both sides.
-/

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1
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
      (∀ u, u ∉ Z → ∀ q ∈ Z, ∀ q' ∈ Z, F.Adj u q → F.Adj u q' → φ q ∈ X → φ q' ∈ X → q = q') ∧
      (∀ u, u ∉ Z → c u = d u) ∧ (∀ u, c u = 2 → d u = 2) ∧
      (∀ z ∈ Z, ∀ z' ∈ Z, c z = 2 → c z' = 2 → F.Adj z z' → φ z' ∈ X → φ z ∉ X ∧ ∀ v ∈ Z, F.Adj z v → v = z') ∧
      (∀ z ∈ Z, c z = 2 → φ z ∉ X → ∃ y y1, (y = y1 ∨ (y1 ∉ X ∧ b y1 ≠ 2)) ∧
        ∀ u, (u = z ∨ (u ∈ Z ∧ c u = 2 ∧ F.Adj z u ∧ φ u ∉ X)) → ∀ v ∈ Z, F.Adj u v → c v = 2 ∨ φ v = y ∨ φ v = y1) ∧
      ((∀ y ∈ X ∪ Mv, d (w y) = 2 → ∃ v, d v = 2 ∧ F.Adj (w y) v) →
        (∀ z ∈ Z, φ z ∈ X → c z = 2 → ∃ v, c v = 2 ∧ F.Adj z v) ∧
        ∀ y ∈ Mv, ∃ z ∈ Z, c z = 2 ∧ φ z ∉ X ∧ ∀ v ∈ Z, F.Adj z v → φ v = y ∨ φ v = h y) := by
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
  have hX' : ∀ q ∈ Z, φ q ∈ X → ∃ y ∈ J, q = w y := by
    intro q hq hqX
    rcases ZC q hq with hh | ⟨y, hy, hk, hne⟩ | hT
    · exact hh
    · rw [φp y hy q hk hne] at hqX; exact absurd hqX (hMb y hy).2.2.1
    · rw [φT q hT] at hqX; exact absurd hqX (ψ1 q hT).1.2.1
  have fT : ∀ z ∈ Z, c z = 2 → φ z ∉ X → z ∈ T := by
    intro z hz h2 hX
    rcases ZC z hz with ⟨y, hy, rfl⟩ | ⟨y, hy, hk, hne⟩ | hT
    · exfalso
      rw [φw y hy] at hX
      rw [cJ y hy] at h2
      by_cases hm : y ∈ Mv
      · exact (hMb y hm).1 h2
      · exact hX (JX y hy hm)
    · rw [cK y (MJ y hy) z hk] at h2
      exact absurd h2 (hMb y hy).1
    · exact hT
  have kT : ∀ u ∈ T, ∀ v ∈ Z, F.Adj u v → c v ≠ 2 → ∃ y ∈ J, u ∈ Gd y ∧ (φ v = y ∨ (y ∈ Mv ∧ φ v = h y)) ∧ v ∈ K y := by
    intro u hu v hv huv hcv
    rcases ZC v hv with ⟨y, hy, rfl⟩ | ⟨y, hy, hk, hne⟩ | hT
    · exact ⟨y, hy, clK y _ (wK y) u (Tc u hu) huv.symm, Or.inl (φw y hy), wK y⟩
    · exact ⟨y, MJ y hy, clK y _ hk u (Tc u hu) huv.symm, Or.inr ⟨hy, φp y hy v hk hne⟩, hk⟩
    · exact absurd (Tc v hT) hcv
  have G3 : ∀ z ∈ Z, ∀ z' ∈ Z, c z = 2 → c z' = 2 → F.Adj z z' → φ z' ∈ X → φ z ∉ X ∧ ∀ v ∈ Z, F.Adj z v → v = z' := by
    intro z hz z' hz' h2 h2' hzz hX
    obtain ⟨y, hy, rfl⟩ := hX' z' hz' hX
    have hby : b y = 2 := (cJ y hy).symm.trans h2'
    have hm : y ∉ Mv := fun hm => (hMb y hm).1 hby
    have hzB : z ∈ Bl F (w y) := KB y _ (wK y) z (adj_Nb hzz.symm)
    have hzX : φ z ∉ X := by
      intro hc
      obtain ⟨y', hy', he⟩ := hX' z hz hc
      have := same y hy y' hy' z hzB (he ▸ wB y')
      subst this
      exact hzz.ne he
    refine ⟨hzX, fun v hv hzv => ?_⟩
    by_cases hcv : c v = 2
    · exact cm z v (w y) h2 hcv h2' hzv hzz
    obtain ⟨y', b1, b2, -, b4⟩ := kT z (fT z hz h2 hzX) v hv hzv hcv
    have := same y hy y' b1 z hzB (GB _ b2)
    subst this
    rcases (mK y v).1 b4 with b4 | b4
    · exact b4
    · exact absurd b4.1 hm
  refine ⟨c, Z, φ, ?_, ?_, ?_, ?_, ?_, ?_, cm, ?_, ?_, hEv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro u _ q hq q' hq' h1 h2 h3 h4
    obtain ⟨y, hy, rfl⟩ := hX' q hq h3
    obtain ⟨y', hy', rfl⟩ := hX' q' hq' h4
    rw [same y hy y' hy' u (KB y _ (wK y) u (adj_Nb h1.symm)) (KB y' _ (wK y') u (adj_Nb h2.symm))]
  · intro u hu
    refine cN u fun y hy he => hu (KZ y (MJ y hy) u (he ▸ wK y))
  · exact c2
  -- extra facts for the repair of the parity
  · exact G3
  · intro z hz h2 hX
    have hT := fT z hz h2 hX
    have hu0 : ∀ y, z ∈ Gd y → ∀ u, (u = z ∨ (u ∈ Z ∧ c u = 2 ∧ F.Adj z u ∧ φ u ∉ X)) → u ∈ T ∧ u ∈ Gd y := by
      rintro y hG u (rfl | ⟨a1, a2, a3, a4⟩)
      · exact ⟨hT, hG⟩
      · exact ⟨fT u a1 a2 a4, cl2 y z hG u h2 a2 a3⟩
    by_cases hy : ∃ y ∈ J, z ∈ Gd y
    · obtain ⟨y, hy, hG⟩ := hy
      by_cases hm : y ∈ Mv
      · obtain ⟨m1, m2, m3, m4, m5⟩ := hMb y hm
        refine ⟨y, h y, Or.inr ⟨m3, m2 ▸ m1⟩, fun u hu v hv huv => ?_⟩
        obtain ⟨u1, u2⟩ := hu0 y hG u hu
        by_cases hcv : c v = 2
        · exact Or.inl hcv
        obtain ⟨y', b1, b2, b3, -⟩ := kT u u1 v hv huv hcv
        have := same y hy y' b1 u (GB _ u2) (GB _ b2)
        subst this
        rcases b3 with b3 | b3
        · exact Or.inr (Or.inl b3)
        · exact Or.inr (Or.inr b3.2)
      · refine ⟨y, y, Or.inl rfl, fun u hu v hv huv => ?_⟩
        obtain ⟨u1, u2⟩ := hu0 y hG u hu
        by_cases hcv : c v = 2
        · exact Or.inl hcv
        obtain ⟨y', b1, b2, b3, -⟩ := kT u u1 v hv huv hcv
        have := same y hy y' b1 u (GB _ u2) (GB _ b2)
        subst this
        rcases b3 with b3 | b3
        · exact Or.inr (Or.inl b3)
        · exact absurd b3.1 hm
    · push Not at hy
      refine ⟨z, z, Or.inl rfl, fun u hu v hv huv => ?_⟩
      by_cases hcv : c v = 2
      · exact Or.inl hcv
      exfalso
      rcases hu with rfl | ⟨a1, a2, a3, a4⟩
      · obtain ⟨y', b1, b2, -⟩ := kT u hT v hv huv hcv
        exact hy y' b1 b2
      · obtain ⟨y', b1, b2, -⟩ := kT u (fT u a1 a2 a4) v hv huv hcv
        exact hy y' b1 (cl2 y' u b2 z a2 h2 a3.symm)
  · intro hw4
    have par : ∀ y ∈ J, d (w y) = 2 → ∃ v, d v = 2 ∧ c v = 2 ∧ F.Adj (w y) v := by
      intro y hy h2
      obtain ⟨v, v1, v2⟩ := hw4 y hy h2
      refine ⟨v, v1, (cN v fun y' hy' he => ?_).trans v1, v2⟩
      have := same y hy y' (MJ y' hy') v (KB y _ (wK y) v (adj_Nb v2)) (he ▸ wB y')
      subst this
      exact v2.ne he
    refine ⟨?_, ?_⟩
    · intro z hz hzX h2
      obtain ⟨y, hy, rfl⟩ := hX' z hz hzX
      obtain ⟨v, -, v2, v3⟩ := par y hy (c2 _ h2)
      exact ⟨v, v2, v3⟩
    · intro y hy
      have hyJ := MJ y hy
      have hby := (hMb y hy).1
      obtain ⟨v, v1, v2, v3⟩ := par y hyJ (hw1 y hy).1
      have hG := clK y _ (wK y) v v2 v3
      have hvZ : v ∈ Z := mem_union_left _ ((mZ0 v).2 ⟨y, hyJ, hG⟩)
      have hvX : φ v ∉ X := by
        intro hc
        obtain ⟨y', hy', he⟩ := hX' v hvZ hc
        have := same y hyJ y' hy' v (KB y _ (wK y) v (adj_Nb v3)) (he ▸ wB y')
        subst this
        exact v3.ne he.symm
      refine ⟨v, hvZ, v2, hvX, fun u hu hvu => ?_⟩
      by_cases hcu : c u = 2
      · have := hd2 v u (w y) v1 (c2 u hcu) (hw1 y hy).1 hvu v3.symm
        rw [this, cJ y hyJ] at hcu
        exact absurd hcu hby
      · obtain ⟨y', b1, b2, b3, -⟩ := kT v (fT v hvZ v2 hvX) u hu hvu hcu
        have := same y hyJ y' b1 v (GB _ hG) (GB _ b2)
        subst this
        rcases b3 with b3 | b3
        · exact Or.inl b3
        · exact Or.inr b3.2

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

/-- `Q` has a perfect matching by edges of `H`. -/
def Mt {n : ℕ} (H : SimpleGraph (Fin n)) (Q : Finset (Fin n)) : Prop :=
  ∃ ν : Fin n → Fin n, ∀ y ∈ Q, ν y ∈ Q ∧ ν (ν y) = y ∧ H.Adj y (ν y)

theorem Mt_union {n : ℕ} {H : SimpleGraph (Fin n)} {Q Q' : Finset (Fin n)} (hd : Disjoint Q Q')
    (h : Mt H Q) (h' : Mt H Q') : Mt H (Q ∪ Q') := by
  classical
  obtain ⟨ν, hν⟩ := h
  obtain ⟨μ, hμ⟩ := h'
  have hno : ∀ y ∈ Q', y ∉ Q := fun y h1 h2 => disjoint_left.1 hd h2 h1
  refine ⟨fun y => if y ∈ Q then ν y else μ y, fun y hy => ?_⟩
  by_cases h1 : y ∈ Q
  · obtain ⟨a, b, c⟩ := hν y h1
    simp only [h1, a, if_true]
    exact ⟨mem_union_left _ a, b, c⟩
  · have h2 := (mem_union.1 hy).resolve_left h1
    obtain ⟨a, b, c⟩ := hμ y h2
    simp only [h1, hno _ a, if_false]
    exact ⟨mem_union_right _ a, b, c⟩

theorem Mt_pair {n : ℕ} {H : SimpleGraph (Fin n)} {s a : Fin n} (h : H.Adj s a) : Mt H {s, a} := by
  classical
  refine ⟨fun y => if y = s then a else s, fun y hy => ?_⟩
  have hne := h.ne
  rcases mem_insert.1 hy with rfl | hy
  · simp [hne.symm, h]
  · rw [mem_singleton] at hy
    subst hy
    simp [hne.symm, h.symm]

theorem Mt_clq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (Q : Finset (Fin n)) (k : ℕ)
    (hev : Even Q.card) (hk : ∀ y ∈ Q, (Q.filter fun z => Hᶜ.Adj y z).card ≤ k) (hQ : 2 * k + 20 ≤ Q.card) :
    Mt H Q := by
  classical
  let K : SimpleGraph {y // y ∈ Q} := H.comap Subtype.val
  have hcard : Fintype.card {y // y ∈ Q} = Q.card := Fintype.card_coe Q
  have im : ∀ A : Finset {y // y ∈ Q}, (A.image Subtype.val).card = A.card := fun A =>
    card_image_of_injective _ Subtype.val_injective
  have hdeg0 : ∀ v : {y // y ∈ Q}, Q.card ≤ (univ.filter fun u => K.Adj v u).card + k + 1 := by
    intro v
    have h1 : Q ⊆ insert v.1 (((univ.filter fun u => K.Adj v u).image Subtype.val) ∪
        (Q.filter fun z => Hᶜ.Adj v.1 z)) := by
      intro y hy
      by_cases e1 : y = v.1
      · exact e1 ▸ mem_insert_self _ _
      refine mem_insert_of_mem ?_
      by_cases e2 : H.Adj v.1 y
      · exact mem_union_left _ (mem_image.2 ⟨⟨y, hy⟩, mem_filter.2 ⟨mem_univ _, e2⟩, rfl⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hy, (SimpleGraph.compl_adj _ _ _).2 ⟨fun h => e1 h.symm, e2⟩⟩)
    have h2 := (card_le_card h1).trans (card_insert_le _ _)
    have h3 := card_union_le ((univ.filter fun u => K.Adj v u).image Subtype.val) (Q.filter fun z => Hᶜ.Adj v.1 z)
    rw [im] at h3
    have h5 := hk v.1 v.2
    omega
  have hdeg : ∀ v : {y // y ∈ Q}, Q.card - k - 1 ≤ (K.neighborSet v).ncard := by
    intro v
    have h1 : (K.neighborSet v).ncard = (univ.filter fun u => K.Adj v u).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext u
      simp
    rw [h1]
    have := hdeg0 v
    omega
  rcases tutte_dich K (Q.card - k - 1) (Q.card - 2 * (Q.card - k - 1)) (hcard ▸ hev) hdeg (by rw [hcard]; omega) (by omega) (by
    intro J hJ
    rcases J.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp; omega
    have b1 : (univ.filter fun u => K.Adj a u).card ≤ Jᶜ.card := by
      refine card_le_card fun u hu => ?_
      rw [mem_compl]
      exact fun h => hJ a ha u h (mem_filter.1 hu).2
    have b2 := hdeg0 a
    rw [card_compl, hcard] at b1
    have b3 : J.card ≤ Q.card := hcard ▸ card_le_univ J
    omega) with ⟨ν, h1, h2⟩ | ⟨A, hA, hA2⟩
  · refine ⟨fun y => if h : y ∈ Q then (ν ⟨y, h⟩).1 else y, fun y hy => ?_⟩
    have e1 : (fun y => if h : y ∈ Q then (ν ⟨y, h⟩).1 else y) y = (ν ⟨y, hy⟩).1 := by simp [hy]
    refine ⟨by rw [e1]; exact (ν ⟨y, hy⟩).2, ?_, by rw [e1]; exact h2 ⟨y, hy⟩⟩
    simp only [hy, dite_true, (ν ⟨y, hy⟩).2, Subtype.coe_eta, h1]
  · exfalso
    obtain ⟨a, ha⟩ : A.Nonempty := card_pos.1 hA.pos
    have hAc : Aᶜ.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      have h1 : A.card = Q.card := by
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
    have b5 : A.card ≤ Q.card := hcard ▸ card_le_univ A
    rw [card_compl, hcard] at b2
    omega

/-- A near-clique of odd size and one more vertex with a neighbour in it. -/
theorem Mt_clq1 {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (Q : Finset (Fin n)) (k : ℕ) (s a : Fin n)
    (hod : Odd Q.card) (hk : ∀ y ∈ Q, (Q.filter fun z => Hᶜ.Adj y z).card ≤ k) (hQ : 2 * k + 21 ≤ Q.card)
    (hs : s ∉ Q) (ha : a ∈ Q) (hsa : H.Adj s a) : Mt H (insert s Q) := by
  classical
  have h1 : insert s Q = {s, a} ∪ Q.erase a := by
    ext y
    simp only [mem_insert, mem_union, mem_singleton, mem_erase]
    by_cases h : y = a
    · subst h; simp [ha]
    · simp [h]
  rw [h1]
  refine Mt_union ?_ (Mt_pair hsa) (Mt_clq H _ k ?_ ?_ ?_)
  · rw [disjoint_left]
    intro y hy hy'
    obtain ⟨h2, h3⟩ := mem_erase.1 hy'
    rcases mem_insert.1 hy with rfl | hy
    · exact hs h3
    · exact h2 (mem_singleton.1 hy)
  · rw [card_erase_of_mem ha]; exact Nat.Odd.sub_odd hod odd_one
  · intro y hy
    exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hk y (mem_erase.1 hy).2)
  · rw [card_erase_of_mem ha]; omega

/-- A placement `φ` of the guest set `Z` that can be completed by switching. -/
def Ok {n : ℕ} (F H : SimpleGraph (Fin n)) (c b : Fin n → Fin 4) (X : Finset (Fin n)) (m : ℕ)
    (Z : Finset (Fin n)) (φ : Fin n → Fin n) : Prop :=
  (∀ z ∈ Z, b (φ z) = c z) ∧ (∀ z ∈ Z, ∀ z' ∈ Z, φ z = φ z' → z = z') ∧
  (∀ u ∈ Z, ∀ v ∈ Z, F.Adj u v → H.Adj (φ u) (φ v)) ∧
  (∀ u v, F.Adj u v → u ∉ Z → c u = c v → c u = 2 ∧ v ∉ Z) ∧
  X ⊆ Z.image φ ∧ Z.card ≤ m ∧
  (∀ u, u ∉ Z → c u = 2 → ∀ q ∈ Z, F.Adj u q → c q = 2) ∧
  (∀ u, u ∉ Z → ∀ q ∈ Z, ∀ q' ∈ Z, F.Adj u q → F.Adj u q' → φ q ∈ X → φ q' ∈ X → q = q')

/-- The free part of the dense class. -/
def Fr {n : ℕ} (b : Fin n → Fin 4) (Z : Finset (Fin n)) (φ : Fin n → Fin n) : Finset (Fin n) :=
  univ.filter fun y => b y = 2 ∧ y ∉ Z.image φ

theorem mFr {n : ℕ} {b : Fin n → Fin 4} {Z : Finset (Fin n)} {φ : Fin n → Fin n} {y : Fin n} :
    y ∈ Fr b Z φ ↔ b y = 2 ∧ ∀ z ∈ Z, φ z ≠ y := by simp [Fr]

/-- Two odd sides without edges between them. -/
def Sp {n : ℕ} (H : SimpleGraph (Fin n)) (R A A' : Finset (Fin n)) (k : ℕ) : Prop :=
  R = A ∪ A' ∧ Disjoint A A' ∧ (∀ u ∈ A, ∀ v ∈ A', ¬ H.Adj u v) ∧ Odd A.card ∧ Odd A'.card ∧
  n ≤ 4 * A.card + 4 * k ∧ n ≤ 4 * A'.card + 4 * k

theorem Sp.symm {n : ℕ} {H : SimpleGraph (Fin n)} {R A A' : Finset (Fin n)} {k : ℕ} (h : Sp H R A A' k) :
    Sp H R A' A k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1.trans (union_comm _ _), h2.symm, fun u hu v hv h => h3 v hv u hu h.symm, h5, h4, h7, h6⟩

theorem Sp.clq {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {R A A' : Finset (Fin n)} {k : ℕ} (h : Sp H R A A' k)
    (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n) :
    ∀ y ∈ A, (A.filter fun z => Hᶜ.Adj y z).card ≤ k := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro y hy
  have e1 : (A.filter fun z => Hᶜ.Adj y z) ∪ A' ⊆ univ.filter fun x => Hᶜ.Adj y x := by
    intro z hz
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hz with hz | hz
    · exact (mem_filter.1 hz).2
    · exact (SimpleGraph.compl_adj _ _ _).2 ⟨fun he => disjoint_left.1 h2 hy (he ▸ hz), h3 y hy z hz⟩
  have e2 := card_le_card e1
  rw [card_union_of_disjoint (disjoint_of_subset_left (filter_subset _ _) h2)] at e2
  have := hG y
  omega

theorem Ok_change {n : ℕ} {F H : SimpleGraph (Fin n)} {c b : Fin n → Fin 4} {X : Finset (Fin n)} {m : ℕ}
    {Z : Finset (Fin n)} {φ : Fin n → Fin n} (hO : Ok F H c b X m Z φ) (φ' : Fin n → Fin n)
    (h1 : ∀ z ∈ Z, φ' z = φ z ∨ (c z = 2 ∧ φ z ∉ X ∧ φ' z ∈ Fr b Z φ))
    (h2 : ∀ z ∈ Z, ∀ z' ∈ Z, φ' z = φ' z' → z = z')
    (h3 : ∀ u ∈ Z, ∀ v ∈ Z, F.Adj u v → H.Adj (φ' u) (φ' v)) : Ok F H c b X m Z φ' := by
  classical
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := hO
  have hX : ∀ z ∈ Z, φ' z ∈ X → φ z ∈ X := by
    intro z hz hx
    rcases h1 z hz with h | ⟨-, -, h⟩
    · exact h ▸ hx
    · obtain ⟨z', hz', he⟩ := mem_image.1 (o5 hx)
      exact absurd he ((mFr.1 h).2 z' hz')
  refine ⟨?_, h2, h3, o4, ?_, o6, o7, fun u hu q hq q' hq' a a' x x' => o8 u hu q hq q' hq' a a' (hX q hq x) (hX q' hq' x')⟩
  · intro z hz
    rcases h1 z hz with h | ⟨h, -, h'⟩
    · rw [h]; exact o1 z hz
    · rw [h]; exact (mFr.1 h').1
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (o5 hx)
    rcases h1 z hz with h | ⟨-, h, -⟩
    · exact mem_image.2 ⟨z, hz, h⟩
    · exact absurd hx h

/-- Move one placed vertex of the dense class; both sides become even. -/
theorem flipM {n : ℕ} {F H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {c b : Fin n → Fin 4} {X : Finset (Fin n)} {m : ℕ}
    {Z : Finset (Fin n)} {φ : Fin n → Fin n} (hO : Ok F H c b X m Z φ) {A A' : Finset (Fin n)} {k : ℕ}
    (hS : Sp H (Fr b Z φ) A A' k) (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n) (hn : 12 * k + 100 ≤ n)
    {z t a' : Fin n} (hz : z ∈ Z) (hc : c z = 2) (hX : φ z ∉ X) (ht : t ∈ A) (hv : ∀ v ∈ Z, F.Adj z v → H.Adj t (φ v))
    (ha' : a' ∈ A') (haz : H.Adj (φ z) a') : ∃ φ', Ok F H c b X m Z φ' ∧ Mt H (Fr b Z φ') := by
  classical
  have q1 := hS.clq hG
  have q2 := hS.symm.clq hG
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
  have htR : t ∈ Fr b Z φ := h1 ▸ mem_union_left _ ht
  obtain ⟨t1, t2⟩ := mFr.1 htR
  have o1 := hO.1
  have o2 := hO.2.1
  have o3 := hO.2.2.1
  have e1 : Function.update φ z t z = t := Function.update_self ..
  have e2 : ∀ v, v ≠ z → Function.update φ z t v = φ v := fun v hv => Function.update_of_ne hv ..
  refine ⟨Function.update φ z t, Ok_change hO _ ?_ ?_ ?_, ?_⟩
  · intro v hv
    by_cases h : v = z
    · subst h; rw [e1]; exact Or.inr ⟨hc, hX, htR⟩
    · exact Or.inl (e2 v h)
  · intro u hu v hv he
    by_cases h : u = z <;> by_cases h' : v = z
    · rw [h, h']
    · rw [h, e1, e2 v h'] at he; exact absurd he.symm (t2 v hv)
    · rw [h', e1, e2 u h] at he; exact absurd he (t2 u hu)
    · rw [e2 u h, e2 v h'] at he; exact o2 u hu v hv he
  · intro u hu v hv' huv
    by_cases h : u = z <;> by_cases h' : v = z
    · rw [h, h'] at huv; exact absurd huv (F.irrefl)
    · rw [h, e1, e2 v h']; exact hv v hv' (h ▸ huv)
    · rw [h', e1, e2 u h]; exact (hv u hu (h' ▸ huv.symm)).symm
    · rw [e2 u h, e2 v h']; exact o3 u hu v hv' huv
  · have hzR : φ z ∉ Fr b Z φ := fun h => (mFr.1 h).2 z hz rfl
    have hF : Fr b Z (Function.update φ z t) = A.erase t ∪ insert (φ z) A' := by
      ext y
      have m1 : y ∈ A ∨ y ∈ A' ↔ b y = 2 ∧ ∀ z ∈ Z, φ z ≠ y := by rw [← mFr, h1, mem_union]
      rw [mFr, mem_union, mem_erase, mem_insert]
      constructor
      · rintro ⟨h, h'⟩
        by_cases hy : y = φ z
        · exact Or.inr (Or.inl hy)
        have h8 : y ≠ t := fun hh => h' z hz (e1.trans hh.symm)
        have h9 := m1.2 ⟨h, fun v hv he => by
          by_cases hh : v = z
          · rw [hh] at he; exact hy he.symm
          · exact h' v hv ((e2 v hh).trans he)⟩
        tauto
      · intro h
        have h8 : y ≠ t := by
          rcases h with h | h | h
          · exact h.1
          · intro hh; exact hzR (h ▸ hh ▸ htR)
          · intro hh; exact disjoint_left.1 h2 ht (hh ▸ h)
        by_cases hy : y = φ z
        · refine ⟨by rw [hy, o1 z hz, hc], fun v hv he => ?_⟩
          by_cases hh : v = z
          · rw [hh, e1] at he; exact h8 he.symm
          · rw [e2 v hh, hy] at he; exact hh (o2 v hv z hz he)
        · obtain ⟨h9, h10⟩ := m1.1 (by tauto)
          refine ⟨h9, fun v hv he => ?_⟩
          by_cases hh : v = z
          · rw [hh, e1] at he; exact h8 he.symm
          · rw [e2 v hh] at he; exact h10 v hv he
    rw [hF]
    have hz1 : φ z ∉ A := fun h => hzR (h1 ▸ mem_union_left _ h)
    have hz2 : φ z ∉ A' := fun h => hzR (h1 ▸ mem_union_right _ h)
    refine Mt_union ?_ (Mt_clq H _ k ?_ ?_ ?_) (Mt_clq1 H A' k _ a' h5 q2 (by omega) hz2 ha' haz)
    · rw [disjoint_left]
      intro y hy hy'
      have h8 := (mem_erase.1 hy).2
      rcases mem_insert.1 hy' with rfl | h9
      · exact hz1 h8
      · exact disjoint_left.1 h2 h8 h9
    · rw [card_erase_of_mem ht]; exact Nat.Odd.sub_odd h4 odd_one
    · intro y hy
      exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (q1 y (mem_erase.1 hy).2)
    · rw [card_erase_of_mem ht]; omega

/-- A vertex outside `R` has a neighbour in a large set. -/
theorem nbr {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n) (R : Finset (Fin n)) (hR : n ≤ 4 * R.card) (s : Fin n)
    (hs : s ∉ R) : ∃ a ∈ R, H.Adj s a := by
  classical
  by_contra hno
  push Not at hno
  have h1 : R ⊆ univ.filter fun x => Hᶜ.Adj s x := fun x hx =>
    mem_filter.2 ⟨mem_univ _, (SimpleGraph.compl_adj _ _ _).2 ⟨fun he => hs (he ▸ hx), hno x hx⟩⟩
  have := card_le_card h1
  have := hG s
  omega

/-- Case 1: a placed vertex with admissible places on both sides. -/
theorem flip2 {n : ℕ} {F H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {c b : Fin n → Fin 4} {X : Finset (Fin n)} {m : ℕ}
    {Z : Finset (Fin n)} {φ : Fin n → Fin n} (hO : Ok F H c b X m Z φ) {A A' : Finset (Fin n)} {k : ℕ}
    (hS : Sp H (Fr b Z φ) A A' k) (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n) (hn : 12 * k + 100 ≤ n)
    {z : Fin n} (hz : z ∈ Z) (hc : c z = 2) (hX : φ z ∉ X) (h1 : ∃ t ∈ A, ∀ v ∈ Z, F.Adj z v → H.Adj t (φ v))
    (h2 : ∃ t ∈ A', ∀ v ∈ Z, F.Adj z v → H.Adj t (φ v)) : ∃ φ', Ok F H c b X m Z φ' ∧ Mt H (Fr b Z φ') := by
  classical
  obtain ⟨t, ht, ht'⟩ := h1
  obtain ⟨u, hu, hu'⟩ := h2
  have hc1 : (Fr b Z φ).card = A.card + A'.card := by rw [hS.1, card_union_of_disjoint hS.2.1]
  have h6 := hS.2.2.2.2.2.1
  have h7 := hS.2.2.2.2.2.2
  obtain ⟨a, ha, haz⟩ := nbr hG (Fr b Z φ) (by omega) (φ z) (fun h => (mFr.1 h).2 z hz rfl)
  rw [hS.1] at ha
  rcases mem_union.1 ha with ha | ha
  · exact flipM hO hS.symm hG hn hz hc hX hu hu' ha haz
  · exact flipM hO hS hG hn hz hc hX ht ht' ha haz

/-- Case 2: the placed vertex sees both sides and has some admissible free place. -/
theorem flip1 {n : ℕ} {F H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {c b : Fin n → Fin 4} {X : Finset (Fin n)} {m : ℕ}
    {Z : Finset (Fin n)} {φ : Fin n → Fin n} (hO : Ok F H c b X m Z φ) {A A' : Finset (Fin n)} {k : ℕ}
    (hS : Sp H (Fr b Z φ) A A' k) (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n) (hn : 12 * k + 100 ≤ n)
    {z a a' : Fin n} (hz : z ∈ Z) (hc : c z = 2) (hX : φ z ∉ X) (ha : a ∈ A) (haz : H.Adj (φ z) a)
    (ha' : a' ∈ A') (haz' : H.Adj (φ z) a')
    (h1 : ∃ t ∈ Fr b Z φ, ∀ v ∈ Z, F.Adj z v → H.Adj t (φ v)) : ∃ φ', Ok F H c b X m Z φ' ∧ Mt H (Fr b Z φ') := by
  obtain ⟨t, ht, ht'⟩ := h1
  rw [hS.1] at ht
  rcases mem_union.1 ht with ht | ht
  · exact flipM hO hS hG hn hz hc hX ht ht' ha' haz'
  · exact flipM hO hS.symm hG hn hz hc hX ht ht' ha haz

theorem sdiff_odd {n : ℕ} {A A' : Finset (Fin n)} (hd : Disjoint A A') {t t' : Fin n} (hne : t ≠ t')
    (h : (t ∈ A ∧ t' ∈ A) ∨ (t ∈ A' ∧ t' ∈ A')) (ho : Odd A.card) :
    Odd (A \ {t, t'}).card ∧ A.card ≤ (A \ {t, t'}).card + 2 := by
  classical
  have h2 : ({t, t'} : Finset (Fin n)).card = 2 := card_pair hne
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · have hs : ({t, t'} : Finset (Fin n)) ⊆ A := by
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact h
      · rw [mem_singleton.1 hy]; exact h'
    have h3 := card_le_card hs
    rw [card_sdiff_of_subset hs, h2]
    refine ⟨?_, by omega⟩
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  · have hs : A \ {t, t'} = A := by
      rw [Finset.sdiff_eq_self_iff_disjoint, disjoint_left]
      intro y hy hy'
      refine disjoint_left.1 hd hy ?_
      rcases mem_insert.1 hy' with rfl | hy'
      · exact h
      · rw [mem_singleton.1 hy']; exact h'
    rw [hs]
    exact ⟨ho, by omega⟩

/-- Move a placed pair to a free host edge; the two released vertices go to different sides. -/
theorem flipPM {n : ℕ} {F H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {c b : Fin n → Fin 4} {X : Finset (Fin n)} {m : ℕ}
    {Z : Finset (Fin n)} {φ : Fin n → Fin n} (hO : Ok F H c b X m Z φ) {A A' : Finset (Fin n)} {k : ℕ}
    (hS : Sp H (Fr b Z φ) A A' k) (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n) (hn : 12 * k + 100 ≤ n)
    {z z' t t' a a' : Fin n} (hz : z ∈ Z) (hz' : z' ∈ Z) (hc : c z = 2) (hc' : c z' = 2) (hX : φ z ∉ X) (hX' : φ z' ∉ X)
    (hzz : z ≠ z') (ht : t ∈ Fr b Z φ) (ht' : t' ∈ Fr b Z φ) (htt : H.Adj t t')
    (hv : ∀ v ∈ Z, F.Adj z v → v ≠ z' → H.Adj t (φ v)) (hv' : ∀ v ∈ Z, F.Adj z' v → v ≠ z → H.Adj t' (φ v))
    (ha : a ∈ A) (ha1 : a ≠ t) (ha2 : a ≠ t') (haz : H.Adj (φ z') a)
    (ha' : a' ∈ A') (ha1' : a' ≠ t) (ha2' : a' ≠ t') (haz' : H.Adj (φ z) a') :
    ∃ φ', Ok F H c b X m Z φ' ∧ Mt H (Fr b Z φ') := by
  classical
  have q1 := hS.clq hG
  have q2 := hS.symm.clq hG
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
  obtain ⟨t1, t2⟩ := mFr.1 ht
  obtain ⟨t1', t2'⟩ := mFr.1 ht'
  have o1 := hO.1
  have o2 := hO.2.1
  have o3 := hO.2.2.1
  obtain ⟨φ', e1, e1', e2⟩ : ∃ φ' : Fin n → Fin n, φ' z = t ∧ φ' z' = t' ∧ ∀ v, v ≠ z → v ≠ z' → φ' v = φ v :=
    ⟨fun v => if v = z then t else if v = z' then t' else φ v, by simp, by simp [hzz.symm], fun v h h' => by simp [h, h']⟩
  refine ⟨φ', Ok_change hO _ ?_ ?_ ?_, ?_⟩
  · intro v hv
    by_cases h : v = z
    · subst h; rw [e1]; exact Or.inr ⟨hc, hX, ht⟩
    by_cases h' : v = z'
    · subst h'; rw [e1']; exact Or.inr ⟨hc', hX', ht'⟩
    · exact Or.inl (e2 v h h')
  · have key : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → φ' u ≠ φ' v := by
      intro u hu v hvZ hne he
      by_cases h : u = z
      · subst h
        rw [e1] at he
        by_cases h' : v = z'
        · subst h'; rw [e1'] at he; exact htt.ne he
        · rw [e2 v hne.symm h'] at he; exact t2 v hvZ he.symm
      by_cases h' : u = z'
      · subst h'
        rw [e1'] at he
        by_cases h' : v = z
        · subst h'; rw [e1] at he; exact htt.ne he.symm
        · rw [e2 v h' hne.symm] at he; exact t2' v hvZ he.symm
      rw [e2 u h h'] at he
      by_cases k1 : v = z
      · subst k1; rw [e1] at he; exact t2 u hu he
      by_cases k2 : v = z'
      · subst k2; rw [e1'] at he; exact t2' u hu he
      rw [e2 v k1 k2] at he
      exact hne (o2 u hu v hvZ he)
    intro u hu v hv he
    by_contra hne
    exact key u hu v hv hne he
  · have k0 : ∀ v ∈ Z, F.Adj z v → H.Adj t (φ' v) := by
      intro v hv1 hv2
      by_cases h : v = z'
      · rw [h, e1']; exact htt
      · rw [e2 v hv2.ne' h]; exact hv v hv1 hv2 h
    have k1 : ∀ v ∈ Z, F.Adj z' v → H.Adj t' (φ' v) := by
      intro v hv1 hv2
      by_cases h : v = z
      · rw [h, e1]; exact htt.symm
      · rw [e2 v h hv2.ne']; exact hv' v hv1 hv2 h
    intro u hu v hv1 huv
    by_cases h : u = z
    · rw [h, e1]; exact k0 v hv1 (h ▸ huv)
    by_cases h' : u = z'
    · rw [h', e1']; exact k1 v hv1 (h' ▸ huv)
    by_cases g : v = z
    · rw [g, e1]; exact (k0 u hu (g ▸ huv.symm)).symm
    by_cases g' : v = z'
    · rw [g', e1']; exact (k1 u hu (g' ▸ huv.symm)).symm
    rw [e2 u h h', e2 v g g']; exact o3 u hu v hv1 huv
  · have hzR : φ z ∉ Fr b Z φ := fun h => (mFr.1 h).2 z hz rfl
    have hzR' : φ z' ∉ Fr b Z φ := fun h => (mFr.1 h).2 z' hz' rfl
    have hφne : φ z ≠ φ z' := fun h => hzz (o2 z hz z' hz' h)
    have hside : (t ∈ A ∧ t' ∈ A) ∨ (t ∈ A' ∧ t' ∈ A') := by
      rw [h1] at ht ht'
      rcases mem_union.1 ht with h | h <;> rcases mem_union.1 ht' with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact absurd htt (h3 t h t' h')
      · exact absurd htt.symm (h3 t' h' t h)
      · exact Or.inr ⟨h, h'⟩
    have hF : Fr b Z φ' = insert (φ z') (A \ {t, t'}) ∪ insert (φ z) (A' \ {t, t'}) := by
      ext y
      have m1 : y ∈ A ∨ y ∈ A' ↔ b y = 2 ∧ ∀ z ∈ Z, φ z ≠ y := by rw [← mFr, h1, mem_union]
      rw [mFr]
      simp only [mem_union, mem_insert, mem_sdiff, mem_singleton, not_or]
      constructor
      · rintro ⟨h, h'⟩
        by_cases hy : y = φ z
        · exact Or.inr (Or.inl hy)
        by_cases hy' : y = φ z'
        · exact Or.inl (Or.inl hy')
        have h8 : y ≠ t := fun hh => h' z hz (e1.trans hh.symm)
        have h8' : y ≠ t' := fun hh => h' z' hz' (e1'.trans hh.symm)
        have h9 := m1.2 ⟨h, fun v hv he => by
          by_cases hh : v = z
          · rw [hh] at he; exact hy he.symm
          by_cases hh' : v = z'
          · rw [hh'] at he; exact hy' he.symm
          · exact h' v hv ((e2 v hh hh').trans he)⟩
        tauto
      · intro h
        have h8 : y ≠ t ∧ y ≠ t' := by
          rcases h with (h | h) | (h | h)
          · exact ⟨fun hh => hzR' (h ▸ hh ▸ ht), fun hh => hzR' (h ▸ hh ▸ ht')⟩
          · exact h.2
          · exact ⟨fun hh => hzR (h ▸ hh ▸ ht), fun hh => hzR (h ▸ hh ▸ ht')⟩
          · exact h.2
        have h9 : ∀ v ∈ Z, v = z ∨ v = z' → φ' v ≠ y := by
          rintro v - (rfl | rfl)
          · rw [e1]; exact h8.1.symm
          · rw [e1']; exact h8.2.symm
        have h10 : b y = 2 ∧ ∀ v ∈ Z, v ≠ z → v ≠ z' → φ v ≠ y := by
          by_cases hy : y = φ z
          · exact ⟨by rw [hy, o1 z hz, hc], fun v hv k1 _ he => k1 (o2 v hv z hz (he.trans hy))⟩
          by_cases hy' : y = φ z'
          · exact ⟨by rw [hy', o1 z' hz', hc'], fun v hv _ k1 he => k1 (o2 v hv z' hz' (he.trans hy'))⟩
          · obtain ⟨g1, g2⟩ := m1.1 (by tauto)
            exact ⟨g1, fun v hv _ _ => g2 v hv⟩
        refine ⟨h10.1, fun v hv => ?_⟩
        by_cases k1 : v = z
        · exact h9 v hv (Or.inl k1)
        by_cases k2 : v = z'
        · exact h9 v hv (Or.inr k2)
        rw [e2 v k1 k2]; exact h10.2 v hv k1 k2
    rw [hF]
    obtain ⟨d1, d2⟩ := sdiff_odd h2 htt.ne hside h4
    obtain ⟨d1', d2'⟩ := sdiff_odd h2.symm htt.ne hside.symm h5
    have hz1 : φ z ∉ A := fun h => hzR (h1 ▸ mem_union_left _ h)
    have hz2 : φ z ∉ A' := fun h => hzR (h1 ▸ mem_union_right _ h)
    have hz1' : φ z' ∉ A := fun h => hzR' (h1 ▸ mem_union_left _ h)
    have hz2' : φ z' ∉ A' := fun h => hzR' (h1 ▸ mem_union_right _ h)
    refine Mt_union ?_ (Mt_clq1 H _ k _ a d1 ?_ (by omega) (fun h => hz1' (mem_sdiff.1 h).1)
      (mem_sdiff.2 ⟨ha, by simp [ha1, ha2]⟩) haz) (Mt_clq1 H _ k _ a' d1' ?_ (by omega) (fun h => hz2 (mem_sdiff.1 h).1)
      (mem_sdiff.2 ⟨ha', by simp [ha1', ha2']⟩) haz')
    · rw [disjoint_left]
      intro y hy hy'
      rcases mem_insert.1 hy with rfl | hy <;> rcases mem_insert.1 hy' with h | hy'
      · exact hφne h.symm
      · exact hz2' (mem_sdiff.1 hy').1
      · exact hz1 (h ▸ (mem_sdiff.1 hy).1)
      · exact disjoint_left.1 h2 (mem_sdiff.1 hy).1 (mem_sdiff.1 hy').1
    · intro y hy
      exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (q1 y (mem_sdiff.1 hy).1)
    · intro y hy
      exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (q2 y (mem_sdiff.1 hy).1)

/-- No vertex is moved between classes: the dense class has `n / 2` vertices, so some vertex sees both sides. -/
theorem repair0 {n : ℕ} {F H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {c b : Fin n → Fin 4} {X : Finset (Fin n)} {m : ℕ}
    {Z : Finset (Fin n)} {φ : Fin n → Fin n} (hO : Ok F H c b X m Z φ) {A A' : Finset (Fin n)} {k : ℕ}
    (hS : Sp H (Fr b Z φ) A A' k) (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n) (hn : 12 * k + 100 ≤ n)
    (hC : n ≤ 2 * (univ.filter fun y => b y = 2).card + 1)
    (cm : ∀ u v w, c u = 2 → c v = 2 → c w = 2 → F.Adj u v → F.Adj u w → v = w)
    (g3 : ∀ z ∈ Z, ∀ z' ∈ Z, c z = 2 → c z' = 2 → F.Adj z z' → φ z' ∈ X → φ z ∉ X ∧ ∀ v ∈ Z, F.Adj z v → v = z')
    (g5 : ∀ z ∈ Z, φ z ∈ X → c z = 2 → ∃ v, c v = 2 ∧ F.Adj z v) (P : Fin n → Fin n → Prop)
    (g2 : ∀ z ∈ Z, c z = 2 → φ z ∉ X → ∃ y y1, P y y1 ∧ ∀ u, (u = z ∨ (u ∈ Z ∧ c u = 2 ∧ F.Adj z u ∧ φ u ∉ X)) →
      ∀ v ∈ Z, F.Adj u v → c v = 2 ∨ φ v = y ∨ φ v = y1)
    (hav : ∀ y y1, P y y1 → ∀ U : Finset (Fin n), U.card ≤ m + 3 →
      ∃ t t', t ∉ U ∧ t' ∉ U ∧ H.Adj t t' ∧ (b t = 2 ∧ H.Adj y t ∧ H.Adj y1 t) ∧ (b t' = 2 ∧ H.Adj y t' ∧ H.Adj y1 t')) :
    ∃ φ', Ok F H c b X m Z φ' ∧ Mt H (Fr b Z φ') := by
  classical
  have q1 := hS.clq hG
  have q2 := hS.symm.clq hG
  have hS0 := hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
  have o1 := hO.1
  have o3 := hO.2.2.1
  have o4 := hO.2.2.2.1
  have o6 := hO.2.2.2.2.2.1
  have hc1 : (Fr b Z φ).card = A.card + A'.card := by rw [h1, card_union_of_disjoint h2]
  -- a vertex that sees both sides
  have self : ∀ Q : Finset (Fin n), Odd Q.card → n ≤ 4 * Q.card + 4 * k → (∀ y ∈ Q, (Q.filter fun z => Hᶜ.Adj y z).card ≤ k) →
      (univ.filter fun s => b s = 2 ∧ ∀ a ∈ Q, ¬ H.Adj s a).card ≤ (n - 3) / 4 := by
    intro Q ho hs hk
    obtain ⟨a, ha⟩ : Q.Nonempty := card_pos.1 ho.pos
    have e1 : (univ.filter fun s => b s = 2 ∧ ∀ a ∈ Q, ¬ H.Adj s a) ⊆ univ.filter fun x => Hᶜ.Adj a x := by
      intro s hs'
      obtain ⟨-, -, e2⟩ := mem_filter.1 hs'
      refine mem_filter.2 ⟨mem_univ _, (SimpleGraph.compl_adj _ _ _).2 ⟨fun he => ?_, fun h => e2 a ha h.symm⟩⟩
      subst he
      have e3 : Q.erase a ⊆ Q.filter fun z => Hᶜ.Adj a z := fun x hx =>
        mem_filter.2 ⟨(mem_erase.1 hx).2, (SimpleGraph.compl_adj _ _ _).2 ⟨(mem_erase.1 hx).1.symm, e2 x (mem_erase.1 hx).2⟩⟩
      have e4 := card_le_card e3
      rw [card_erase_of_mem ha] at e4
      have := hk a ha
      omega
    have := card_le_card e1
    have := hG a
    omega
  obtain ⟨s, hs2, ⟨a, ha, hsa⟩, a', ha', hsa'⟩ : ∃ s, b s = 2 ∧ (∃ a ∈ A, H.Adj s a) ∧ ∃ a ∈ A', H.Adj s a := by
    by_contra hno
    push Not at hno
    have e1 : (univ.filter fun y => b y = 2) ⊆ (univ.filter fun s => b s = 2 ∧ ∀ a ∈ A, ¬ H.Adj s a) ∪
        (univ.filter fun s => b s = 2 ∧ ∀ a ∈ A', ¬ H.Adj s a) := by
      intro s hs
      have hs := (mem_filter.1 hs).2
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases hh : ∃ a ∈ A, H.Adj s a
      · obtain ⟨a, ha, hh⟩ := hh
        exact Or.inr ⟨hs, hno s hs ⟨a, ha, hh⟩⟩
      · push Not at hh
        exact Or.inl ⟨hs, hh⟩
    have e2 := (card_le_card e1).trans (card_union_le _ _)
    have := self A h4 h6 q1
    have := self A' h5 h7 q2
    omega
  have hsR : s ∉ Fr b Z φ := by
    intro h
    rw [h1] at h
    rcases mem_union.1 h with h | h
    · exact h3 s h a' ha' hsa'
    · exact h3 a ha s h hsa.symm
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Z, φ z = s := by
    by_contra hno
    push Not at hno
    exact hsR (mFr.2 ⟨hs2, hno⟩)
  have hcz : c z = 2 := (o1 z hz).symm.trans hs2
  have part : ∀ v, c v = 2 → F.Adj z v → v ∈ Z := by
    intro v hv hzv
    by_contra hn
    exact (o4 v z hzv.symm hn (hv.trans hcz.symm)).2 hz
  have aR : a ∈ Fr b Z φ := h1 ▸ mem_union_left _ ha
  have aR' : a' ∈ Fr b Z φ := h1 ▸ mem_union_right _ ha'
  by_cases hX : φ z ∈ X
  · obtain ⟨v, hv, hzv⟩ := g5 z hz hX hcz
    have hvZ := part v hv hzv
    obtain ⟨k1, k2⟩ := g3 v hvZ z hz hv hcz hzv.symm hX
    refine flip2 hO hS0 hG hn hvZ hv k1 ⟨a, ha, fun u hu huv => ?_⟩ ⟨a', ha', fun u hu huv => ?_⟩
    · rw [k2 u hu huv]; exact hsa.symm
    · rw [k2 u hu huv]; exact hsa'.symm
  obtain ⟨y, y1, hP, g⟩ := g2 z hz hcz hX
  by_cases hp : ∃ v, c v = 2 ∧ F.Adj z v
  · obtain ⟨v, hv, hzv⟩ := hp
    have hvZ := part v hv hzv
    have hsv : φ v ∉ Fr b Z φ := fun h => (mFr.1 h).2 v hvZ rfl
    obtain ⟨a1, ha1, hva⟩ := nbr hG (Fr b Z φ) (by omega) (φ v) hsv
    by_cases hX' : φ v ∈ X
    · refine flip1 hO hS0 hG hn hz hcz hX ha hsa ha' hsa' ⟨a1, ha1, fun u hu hzu => ?_⟩
      rw [(g3 z hz v hvZ hcz hv hzv hX').2 u hu hzu]; exact hva.symm
    obtain ⟨t, t', u1, u2, htt, ⟨p1, p2, p3⟩, r1, r2, r3⟩ := hav y y1 hP (Z.image φ ∪ {a, a', a1}) (by
      have e1 := card_union_le (Z.image φ) {a, a', a1}
      have e2 : ({a, a', a1} : Finset (Fin n)).card ≤ 3 := card_le_three
      have e3 := card_image_le (s := Z) (f := φ)
      omega)
    simp only [mem_union, mem_insert, mem_singleton, not_or] at u1 u2
    obtain ⟨u1, w1, w2, w3⟩ := u1
    obtain ⟨u2, x1, x2, x3⟩ := u2
    have ht : t ∈ Fr b Z φ := mem_filter.2 ⟨mem_univ _, p1, u1⟩
    have ht' : t' ∈ Fr b Z φ := mem_filter.2 ⟨mem_univ _, r1, u2⟩
    have f1 : ∀ u ∈ Z, F.Adj z u → u ≠ v → H.Adj t (φ u) := by
      intro u hu hzu hne
      rcases g z (Or.inl rfl) u hu hzu with h | h | h
      · exact absurd (cm z u v hcz h hv hzu hzv) hne
      · rw [h]; exact p2.symm
      · rw [h]; exact p3.symm
    have f2 : ∀ u ∈ Z, F.Adj v u → u ≠ z → H.Adj t' (φ u) := by
      intro u hu hzu hne
      rcases g v (Or.inr ⟨hvZ, hv, hzv, hX'⟩) u hu hzu with h | h | h
      · exact absurd (cm v u z hv h hcz hzu hzv.symm) hne
      · rw [h]; exact r2.symm
      · rw [h]; exact r3.symm
    rw [h1] at ha1
    rcases mem_union.1 ha1 with ha1 | ha1
    · exact flipPM hO hS0 hG hn hz hvZ hcz hv hX hX' hzv.ne ht ht' htt f1 f2 ha1 (Ne.symm w3) (Ne.symm x3) hva
        ha' (Ne.symm w2) (Ne.symm x2) hsa'
    · exact flipPM hO hS0.symm hG hn hz hvZ hcz hv hX hX' hzv.ne ht ht' htt f1 f2 ha1 (Ne.symm w3) (Ne.symm x3) hva
        ha (Ne.symm w1) (Ne.symm x1) hsa
  · push Not at hp
    obtain ⟨t, t', u1, u2, htt, ⟨p1, p2, p3⟩, r1, r2, r3⟩ := hav y y1 hP (Z.image φ) (by
      have e3 := card_image_le (s := Z) (f := φ)
      omega)
    refine flip1 hO hS0 hG hn hz hcz hX ha hsa ha' hsa' ⟨t, mem_filter.2 ⟨mem_univ _, p1, u1⟩, fun u hu hzu => ?_⟩
    rcases g z (Or.inl rfl) u hu hzu with h | h | h
    · exact absurd hzu (hp u h)
    · rw [h]; exact p2.symm
    · rw [h]; exact p3.symm

/-- A vertex of the far side bounds the union of two near sides. -/
theorem side_le {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n) {P P0 : Finset (Fin n)} {a : Fin n}
    (h1 : ∀ t ∈ P, a ≠ t ∧ ¬ H.Adj a t) (h2 : ∀ t ∈ P0, a ≠ t ∧ ¬ H.Adj a t) :
    4 * (P0 \ P).card + 4 * P.card + 3 ≤ n := by
  classical
  have e1 : P ∪ P0 ⊆ univ.filter fun x => Hᶜ.Adj a x := by
    intro t ht
    refine mem_filter.2 ⟨mem_univ _, (SimpleGraph.compl_adj _ _ _).2 ?_⟩
    rcases mem_union.1 ht with h | h
    · exact h1 t h
    · exact h2 t h
  have e2 := card_le_card e1
  have e3 := card_union_of_disjoint (s := P) (t := P0 \ P) disjoint_sdiff
  rw [union_sdiff_self_eq_union] at e3
  have := hG a
  omega

/-- Two splits of the dense class are almost the same split. -/
theorem same_split {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n) (C P P' P0 P0' : Finset (Fin n)) (e : ℕ)
    (he : 1000 * e ≤ n) (he0 : 10 ≤ e) (hC : 2 * C.card ≤ n + 4) (c1 : P ⊆ C) (c2 : P' ⊆ C) (c3 : P0 ⊆ C)
    (d : Disjoint P P') (d0 : Disjoint P0 P0')
    (s1 : n ≤ 4 * P.card + 8 * e) (s2 : n ≤ 4 * P'.card + 8 * e) (s3 : n ≤ 4 * P0.card + 8 * e) (s4 : n ≤ 4 * P0'.card + 8 * e)
    (h : ∀ u ∈ P, ∀ v ∈ P', ¬ H.Adj u v) (h0 : ∀ u ∈ P0, ∀ v ∈ P0', ¬ H.Adj u v) :
    ((P0 \ P).card ≤ 2 * e ∧ (P0' \ P').card ≤ 2 * e) ∨ ((P0 \ P').card ≤ 2 * e ∧ (P0' \ P).card ≤ 2 * e) := by
  classical
  have meet : ∀ Q Q' : Finset (Fin n), (Q \ Q').card < Q.card → ∃ a ∈ Q, a ∈ Q' := by
    intro Q Q' hl
    by_contra hno
    push Not at hno
    rw [Finset.sdiff_eq_self_iff_disjoint.2 (disjoint_left.2 hno)] at hl
    exact lt_irrefl _ hl
  have f1 : ∀ a ∈ P, ∀ t ∈ P', a ≠ t ∧ ¬ H.Adj a t := fun a ha t ht =>
    ⟨fun he => disjoint_left.1 d ha (he ▸ ht), h a ha t ht⟩
  have f2 : ∀ a ∈ P', ∀ t ∈ P, a ≠ t ∧ ¬ H.Adj a t := fun a ha t ht =>
    ⟨fun he => disjoint_left.1 d ht (he ▸ ha), fun hh => h t ht a ha hh.symm⟩
  have g1 : ∀ a ∈ P0, ∀ t ∈ P0', a ≠ t ∧ ¬ H.Adj a t := fun a ha t ht =>
    ⟨fun he => disjoint_left.1 d0 ha (he ▸ ht), h0 a ha t ht⟩
  have g2 : ∀ a ∈ P0', ∀ t ∈ P0, a ≠ t ∧ ¬ H.Adj a t := fun a ha t ht =>
    ⟨fun he => disjoint_left.1 d0 ht (he ▸ ha), fun hh => h0 t ht a ha hh.symm⟩
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ P0, a ∈ P ∪ P' := by
    refine meet P0 (P ∪ P') ?_
    have e1 : P0 \ (P ∪ P') ⊆ C \ (P ∪ P') := sdiff_subset_sdiff c3 (Subset.refl _)
    have e2 := card_le_card e1
    rw [card_sdiff_of_subset (union_subset c1 c2), card_union_of_disjoint d] at e2
    omega
  rcases mem_union.1 ha' with ha' | ha'
  · left
    have r1 := side_le hG (f1 a ha') (g1 a ha)
    obtain ⟨u, hu, hu'⟩ := meet P0' P' (by omega)
    have r2 := side_le hG (f2 u hu') (g2 u hu)
    omega
  · right
    have r1 := side_le hG (f2 a ha') (g1 a ha)
    obtain ⟨u, hu, hu'⟩ := meet P0' P (by omega)
    have r2 := side_le hG (f1 u hu') (g2 u hu)
    omega

set_option maxHeartbeats 1600000 in
/-- Layout with moved vertices that see both sides of each split of the dense class. -/
theorem layout2 {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n)
    (S : Fin 2 → Finset (Fin n)) (hS : Disjoint (S 0) (S 1)) (f e x : ℕ) (hf : 1 ≤ f) (hfe : 1000 * x ≤ e)
    (hfx : 100 * f ≤ x) (hen : 4000 * e ≤ n) (hx : n * (8 * f) ≤ e * (x - 50 * f))
    (hS1 : ∀ i, n ≤ 4 * (S i).card + 4 * f)
    (hS2 : ∀ i, ((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card ≤ f * f)
    (κ : Fin 2 → ℕ) (hκ1 : ∀ i, n ≤ 4 * κ i + 2) (hκ2 : ∀ i, 4 * κ i ≤ n + 3) :
    ∃ (B : Fin 2 → Finset (Fin n)) (X Mv : Finset (Fin n)) (h : Fin n → Fin n), Disjoint (B 0) (B 1) ∧ X.card ≤ x ∧
      (∀ y, y ∉ X → ∀ i, y ∉ B i → ((B i).filter fun x => Hᶜ.Adj y x).card ≤ e) ∧
      (∀ y, y ∉ X → ∀ i, y ∈ B i → (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ B i).card ≤ 2 * e) ∧
      (∀ y i, y ∉ B i → 40 * ((B i).filter fun x => Hᶜ.Adj y x).card ≤ 9 * n + 80 * e) ∧
      (∀ y, y ∉ X → ∀ i, y ∈ S i → y ∈ B i) ∧
      (∀ i, κ i ≤ (B i).card ∧ (B i).card ≤ κ i + x ∧ (Mv.filter fun y => y ∈ B i).card = (B i).card - κ i) ∧
      (∀ y ∈ Mv, ∃ i, y ∈ B i ∧ h y ∈ B i ∧ h y ∉ X ∧ h y ∉ Mv ∧ H.Adj y (h y)) ∧
      (∀ y ∈ Mv, ∀ y' ∈ Mv, h y = h y' → y = y') ∧
      ∀ P P' : Finset (Fin n), (∀ t ∈ P, ∀ i, t ∉ B i) → (∀ t ∈ P', ∀ i, t ∉ B i) → Disjoint P P' →
        n ≤ 4 * P.card + 8 * e → n ≤ 4 * P'.card + 8 * e → (∀ u ∈ P, ∀ v ∈ P', ¬ H.Adj u v) →
        ∀ y ∈ Mv, 3 * e ≤ (P.filter fun t => H.Adj y t).card ∧ 3 * e ≤ (P'.filter fun t => H.Adj y t).card := by
  classical
  obtain ⟨B, X, hBd, hXc, L1, L2, L3, L4, L5⟩ := layout H hG S hS f e x hf hfe hfx (by omega) hx hS1 hS2 κ hκ1 hκ2
  obtain ⟨M0, m1, m2, m3⟩ := (L5 0).2.2
  obtain ⟨M1, m1', m2', m3'⟩ := (L5 1).2.2
  obtain ⟨A0, g0, a1, a2, a3⟩ := orient H (B 0) X M0 m2 m3
  obtain ⟨A1, g1, a1', a2', a3'⟩ := orient H (B 1) X M1 m2' m3'
  have dB : ∀ y, y ∈ B 0 → y ∈ B 1 → False := fun y h h' => disjoint_left.1 hBd h h'
  let Mv := A0 ∪ A1
  let h : Fin n → Fin n := fun y => if y ∈ A0 then g0 y else g1 y
  have hh0 : ∀ y ∈ A0, h y = g0 y := fun y hy => if_pos hy
  have hh1 : ∀ y ∈ A1, h y = g1 y := fun y hy => if_neg fun h0 => dB y (a2 y h0).1 (a2' y hy).1
  have hMb : ∀ y ∈ Mv, ∃ i, y ∈ B i ∧ h y ∈ B i ∧ h y ∉ X ∧ h y ∉ Mv ∧ H.Adj y (h y) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨c1, c2, c3, c4, c5⟩ := a2 y hy
      rw [hh0 y hy]
      refine ⟨0, c1, c2, c3, fun hc => ?_, c5⟩
      rcases mem_union.1 hc with hc | hc
      · exact c4 hc
      · exact dB _ c2 (a2' _ hc).1
    · obtain ⟨c1, c2, c3, c4, c5⟩ := a2' y hy
      rw [hh1 y hy]
      refine ⟨1, c1, c2, c3, fun hc => ?_, c5⟩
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
  have MvF : ∀ i, (Mv.filter fun y => y ∈ B i).card = (B i).card - κ i := by
    have e0 : (Mv.filter fun y => y ∈ B 0) = A0 := by
      ext y
      rw [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact (mem_union.1 h1).resolve_right fun h3 => dB y h2 (a2' y h3).1
      · exact fun h1 => ⟨mem_union_left _ h1, (a2 y h1).1⟩
    have e1 : (Mv.filter fun y => y ∈ B 1) = A1 := by
      ext y
      rw [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact (mem_union.1 h1).resolve_left fun h3 => dB y (a2 y h3).1 h2
      · exact fun h1 => ⟨mem_union_right _ h1, (a2' y h1).1⟩
    intro i
    fin_cases i
    · exact (congrArg card e0).trans A0c
    · exact (congrArg card e1).trans A1c
  have Mc : Mv.card ≤ 2 * x := by
    have h2 : Mv.card ≤ A0.card + A1.card := card_union_le _ _
    have := (L5 0).2.1; have := (L5 1).2.1
    omega
  -- the vertices that see only one side go to the dense class
  obtain ⟨Bd, b1, b2, b3⟩ : ∃ Bd : Finset (Fin n), Bd ⊆ Mv ∧
      (∀ y ∈ Bd, ∃ Q : Finset (Fin n), (∀ t ∈ Q, ∀ i, t ∉ B i) ∧ n ≤ 4 * Q.card + 8 * e ∧ (Q.filter fun t => H.Adj y t).card < 6 * e) ∧
      ∀ P P' : Finset (Fin n), (∀ t ∈ P, ∀ i, t ∉ B i \ Bd) → (∀ t ∈ P', ∀ i, t ∉ B i \ Bd) → Disjoint P P' →
        n ≤ 4 * P.card + 8 * e → n ≤ 4 * P'.card + 8 * e → (∀ u ∈ P, ∀ v ∈ P', ¬ H.Adj u v) →
        ∀ y ∈ Mv \ Bd, 3 * e ≤ (P.filter fun t => H.Adj y t).card ∧ 3 * e ≤ (P'.filter fun t => H.Adj y t).card := by
    by_cases hs : ∃ P P' : Finset (Fin n), (∀ t ∈ P, ∀ i, t ∉ B i) ∧ (∀ t ∈ P', ∀ i, t ∉ B i) ∧ Disjoint P P' ∧
        n ≤ 4 * P.card + 8 * e ∧ n ≤ 4 * P'.card + 8 * e ∧ (∀ u ∈ P, ∀ v ∈ P', ¬ H.Adj u v)
    · obtain ⟨P0, P0', q1, q2, q3, q4, q5, q6⟩ := hs
      refine ⟨Mv.filter fun y => (P0.filter fun t => H.Adj y t).card < 6 * e ∨ (P0'.filter fun t => H.Adj y t).card < 6 * e,
        filter_subset _ _, ?_, ?_⟩
      · intro y hy
        rcases (mem_filter.1 hy).2 with h | h
        · exact ⟨P0, q1, q4, h⟩
        · exact ⟨P0', q2, q5, h⟩
      · set Bd := Mv.filter fun y => (P0.filter fun t => H.Adj y t).card < 6 * e ∨ (P0'.filter fun t => H.Adj y t).card < 6 * e with hBdd
        intro P P' r1 r2 r3 r4 r5 r6 y hy
        obtain ⟨y1, y2⟩ := mem_sdiff.1 hy
        have y3 : 6 * e ≤ (P0.filter fun t => H.Adj y t).card ∧ 6 * e ≤ (P0'.filter fun t => H.Adj y t).card := by
          constructor
          · by_contra hc; exact y2 (mem_filter.2 ⟨y1, Or.inl (by omega)⟩)
          · by_contra hc; exact y2 (mem_filter.2 ⟨y1, Or.inr (by omega)⟩)
        let C := univ.filter fun t => ∀ i, t ∉ B i \ Bd
        have hCc : 2 * C.card ≤ n + 4 := by
          have w1 : ∀ i, κ i ≤ (B i \ Bd).card := by
            intro i
            have w2 : B i ⊆ (B i \ Bd) ∪ Mv.filter fun y => y ∈ B i := by
              intro t ht
              by_cases hb : t ∈ Bd
              · exact mem_union_right _ (mem_filter.2 ⟨(mem_filter.1 hb).1, ht⟩)
              · exact mem_union_left _ (mem_sdiff.2 ⟨ht, hb⟩)
            have w3 := (card_le_card w2).trans (card_union_le _ _)
            have w4 := MvF i
            have w5 := (L5 i).1
            omega
          have w6 : Disjoint C ((B 0 \ Bd) ∪ (B 1 \ Bd)) := by
            rw [disjoint_left]
            intro t ht ht'
            rcases mem_union.1 ht' with h' | h'
            · exact (mem_filter.1 ht).2 0 h'
            · exact (mem_filter.1 ht).2 1 h'
          have w7 : Disjoint (B 0 \ Bd) (B 1 \ Bd) :=
            disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hBd)
          have w8 := card_le_univ (C ∪ ((B 0 \ Bd) ∪ (B 1 \ Bd)))
          rw [card_union_of_disjoint w6, card_union_of_disjoint w7, Fintype.card_fin] at w8
          have := w1 0; have := w1 1; have := hκ1 0; have := hκ1 1
          omega
        have hsp := same_split hG C P P' P0 P0' e (by omega) (by omega) hCc
          (fun t ht => mem_filter.2 ⟨mem_univ _, r1 t ht⟩) (fun t ht => mem_filter.2 ⟨mem_univ _, r2 t ht⟩)
          (fun t ht => mem_filter.2 ⟨mem_univ _, fun i hi => q1 t ht i (mem_sdiff.1 hi).1⟩) r3 q3 r4 r5 q4 q5 r6 q6
        have cmp : ∀ Q Q0 : Finset (Fin n), (Q0 \ Q).card ≤ 2 * e → 6 * e ≤ (Q0.filter fun t => H.Adj y t).card →
            3 * e ≤ (Q.filter fun t => H.Adj y t).card := by
          intro Q Q0 z1 z2
          have z3 : (Q0.filter fun t => H.Adj y t) ⊆ (Q.filter fun t => H.Adj y t) ∪ (Q0 \ Q) := by
            intro t ht
            obtain ⟨z4, z5⟩ := mem_filter.1 ht
            by_cases z6 : t ∈ Q
            · exact mem_union_left _ (mem_filter.2 ⟨z6, z5⟩)
            · exact mem_union_right _ (mem_sdiff.2 ⟨z4, z6⟩)
          have z7 := (card_le_card z3).trans (card_union_le _ _)
          omega
        rcases hsp with ⟨v1, v2⟩ | ⟨v1, v2⟩
        · exact ⟨cmp P P0 v1 y3.1, cmp P' P0' v2 y3.2⟩
        · exact ⟨cmp P P0' v2 y3.2, cmp P' P0 v1 y3.1⟩
    · refine ⟨∅, empty_subset _, by simp, ?_⟩
      intro P P' r1 r2 r3 r4 r5 r6
      exact absurd ⟨P, P', fun t ht i => by simpa using r1 t ht i, fun t ht i => by simpa using r2 t ht i, r3, r4, r5, r6⟩ hs
  have bad : ∀ y ∈ Bd, ∃ Q : Finset (Fin n), (∀ t ∈ Q, ∀ i, t ∉ B i) ∧ n ≤ 4 * Q.card + 8 * e ∧
      Q.card ≤ (Q.filter fun t => Hᶜ.Adj y t).card + 6 * e := by
    intro y hy
    obtain ⟨Q, k1, k2, k3⟩ := b2 y hy
    refine ⟨Q, k1, k2, ?_⟩
    obtain ⟨i, hi, -⟩ := hMb y (b1 hy)
    have k4 : Q ⊆ (Q.filter fun t => Hᶜ.Adj y t) ∪ (Q.filter fun t => H.Adj y t) := by
      intro t ht
      by_cases k5 : H.Adj y t
      · exact mem_union_right _ (mem_filter.2 ⟨ht, k5⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨ht, (SimpleGraph.compl_adj _ _ _).2 ⟨fun hh => k1 t ht i (hh ▸ hi), k5⟩⟩)
    have k6 := (card_le_card k4).trans (card_union_le _ _)
    omega
  have badX : ∀ y ∈ Bd, y ∈ X := by
    intro y hy
    by_contra hX
    obtain ⟨Q, k1, k2, k3⟩ := bad y hy
    obtain ⟨i, hi, -⟩ := hMb y (b1 hy)
    have k4 := L2 y hX i hi
    have k5 : (Q.filter fun t => Hᶜ.Adj y t) ⊆ univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ B i := fun t ht =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2, k1 t (mem_filter.1 ht).1 i⟩
    have k6 := card_le_card k5
    omega
  have Bc : ∀ i, (Mv.filter fun y => y ∈ B i).card = ((Mv \ Bd).filter fun y => y ∈ B i).card + (B i ∩ Bd).card := by
    intro i
    rw [← card_union_of_disjoint]
    · congr 1
      ext t
      simp only [mem_filter, mem_union, mem_sdiff, mem_inter]
      have := @b1 t
      tauto
    · rw [disjoint_left]
      intro t ht ht'
      exact (mem_sdiff.1 (mem_filter.1 ht).1).2 (mem_inter.1 ht').2
  have Bs : ∀ i, (B i \ Bd).card + (B i ∩ Bd).card = (B i).card := fun i => card_sdiff_add_card_inter _ _
  refine ⟨fun i => B i \ Bd, X, Mv \ Bd, h, ?_, hXc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, b3⟩
  · exact disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hBd)
  · intro y hy i hi
    refine (card_le_card (filter_subset_filter _ sdiff_subset)).trans (L1 y hy i fun hc => hi (mem_sdiff.2 ⟨hc, fun hb => hy (badX y hb)⟩))
  · intro y hy i hi
    have k1 := L2 y hy i (mem_sdiff.1 hi).1
    have k2 : (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ B i \ Bd) ⊆ (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ B i) ∪ Bd := by
      intro t ht
      obtain ⟨-, k3, k4⟩ := mem_filter.1 ht
      by_cases k5 : t ∈ Bd
      · exact mem_union_right _ k5
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, k3, fun hc => k4 (mem_sdiff.2 ⟨hc, k5⟩)⟩)
    have k6 := (card_le_card k2).trans (card_union_le _ _)
    have k7 := card_le_card b1
    change (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ B i \ Bd).card ≤ _
    omega
  · intro y i hi
    have k0 : ((B i \ Bd).filter fun x => Hᶜ.Adj y x).card ≤ ((B i).filter fun x => Hᶜ.Adj y x).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    change 40 * ((B i \ Bd).filter fun x => Hᶜ.Adj y x).card ≤ _
    by_cases hy : y ∈ B i
    · have hb : y ∈ Bd := by
        by_contra hb
        exact hi (mem_sdiff.2 ⟨hy, hb⟩)
      obtain ⟨Q, k1, k2, k3⟩ := bad y hb
      have k4 : Disjoint ((B i).filter fun x => Hᶜ.Adj y x) (Q.filter fun t => Hᶜ.Adj y t) := by
        rw [disjoint_left]
        intro t ht ht'
        exact k1 t (mem_filter.1 ht').1 i (mem_filter.1 ht).1
      have k5 : ((B i).filter fun x => Hᶜ.Adj y x) ∪ (Q.filter fun t => Hᶜ.Adj y t) ⊆ univ.filter fun x => Hᶜ.Adj y x := by
        intro t ht
        rcases mem_union.1 ht with h | h <;> exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩
      have k6 := card_le_card k5
      rw [card_union_of_disjoint k4] at k6
      have := hG y
      omega
    · have := L3 y i hy
      omega
  · intro y hy i hi
    exact mem_sdiff.2 ⟨L4 y hy i hi, fun hb => hy (badX y hb)⟩
  · intro i
    have k1 := Bc i
    have k2 := Bs i
    have k3 := MvF i
    have k4 := (L5 i).1
    have k5 := (L5 i).2.1
    change κ i ≤ (B i \ Bd).card ∧ (B i \ Bd).card ≤ κ i + x ∧ ((Mv \ Bd).filter fun y => y ∈ B i \ Bd).card = (B i \ Bd).card - κ i
    have k6 : ((Mv \ Bd).filter fun y => y ∈ B i \ Bd) = (Mv \ Bd).filter fun y => y ∈ B i := by
      ext t
      simp only [mem_filter, mem_sdiff]
      tauto
    rw [k6]
    omega
  · intro y hy
    obtain ⟨i, k1, k2, k3, k4, k5⟩ := hMb y (mem_sdiff.1 hy).1
    exact ⟨i, mem_sdiff.2 ⟨k1, (mem_sdiff.1 hy).2⟩, mem_sdiff.2 ⟨k2, fun hc => k4 (b1 hc)⟩, k3, fun hc => k4 (mem_sdiff.1 hc).1, k5⟩
  · exact fun y hy y' hy' => hinj y (mem_sdiff.1 hy).1 y' (mem_sdiff.1 hy').1

/-- A perfect matching of the free part, or a split of it into two odd sides. -/
theorem dich {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (R : Finset (Fin n)) (x : ℕ)
    (hG : ∀ y, 4 * (univ.filter fun z => Hᶜ.Adj y z).card + 3 ≤ n) (hev : Even R.card) (hx0 : 8 ≤ x)
    (hRl : n ≤ 2 * R.card + x) (hxn : 1000 * x ≤ n)
    (h3 : ∀ A, A ⊆ R → n ≤ 4 * A.card + 8 * x → ∃ u ∈ A, ∃ v ∈ A, H.Adj u v) :
    Mt H R ∨ ∃ A A', Sp H R A A' x := by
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
  · left
    refine ⟨fun y => if h : y ∈ R then (ν ⟨y, h⟩).1 else y, fun y hy => ?_⟩
    have e1 : (fun y => if h : y ∈ R then (ν ⟨y, h⟩).1 else y) y = (ν ⟨y, hy⟩).1 := by simp [hy]
    refine ⟨by rw [e1]; exact (ν ⟨y, hy⟩).2, ?_, by rw [e1]; exact h2 ⟨y, hy⟩⟩
    simp only [hy, dite_true, (ν ⟨y, hy⟩).2, Subtype.coe_eta, h1]
  · right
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
    have b5 : A.card + Aᶜ.card = R.card := by rw [card_add_card_compl, hcard]
    refine ⟨A.image Subtype.val, Aᶜ.image Subtype.val, ?_, ?_, ?_, by rw [im]; exact hA, ?_, by rw [im]; omega, by rw [im]; omega⟩
    · rw [← image_union, union_compl]
      ext y
      simp
    · rw [disjoint_image Subtype.val_injective]
      exact disjoint_compl_right
    · intro u hu v hv huv
      obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
      obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
      exact hA2 u' hu' v' (mem_compl.1 hv') huv
    · rw [im]
      rw [← b5] at hev
      by_contra hc
      rw [Nat.not_odd_iff_even] at hc
      exact Nat.not_even_iff_odd.2 (hA.add_even hc) hev

/-- Two unmatched guest vertices outside `Z` repair the parity. -/
theorem two {n : ℕ} {F H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {c b : Fin n → Fin 4} {X : Finset (Fin n)} {m : ℕ}
    {Z : Finset (Fin n)} {φ : Fin n → Fin n} (hO : Ok F H c b X m Z φ) {A A' : Finset (Fin n)} {k : ℕ}
    (hS : Sp H (Fr b Z φ) A A' k) (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n) (hn : 12 * k + 100 ≤ n)
    {u v : Fin n} (hu : u ∉ Z) (hv : v ∉ Z) (huv : u ≠ v) (cu : c u = 2) (cv : c v = 2)
    (nu : ∀ z, c z = 2 → ¬ F.Adj u z) (nv : ∀ z, c z = 2 → ¬ F.Adj v z) :
    ∃ Z' φ', Ok F H c b X (m + 2) Z' φ' ∧ Mt H (Fr b Z' φ') := by
  classical
  have q1 := hS.clq hG
  have q2 := hS.symm.clq hG
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := hO
  obtain ⟨a, ha⟩ : A.Nonempty := card_pos.1 h4.pos
  obtain ⟨a', ha'⟩ : A'.Nonempty := card_pos.1 h5.pos
  have hne : a ≠ a' := fun he => disjoint_left.1 h2 ha (he ▸ ha')
  have aR : a ∈ Fr b Z φ := h1 ▸ mem_union_left _ ha
  have aR' : a' ∈ Fr b Z φ := h1 ▸ mem_union_right _ ha'
  obtain ⟨s1, s2⟩ := mFr.1 aR
  obtain ⟨s1', s2'⟩ := mFr.1 aR'
  obtain ⟨φ', e1, e1', e2⟩ : ∃ φ' : Fin n → Fin n, φ' u = a ∧ φ' v = a' ∧ ∀ z ∈ Z, φ' z = φ z :=
    ⟨fun z => if z = u then a else if z = v then a' else φ z, by simp, by simp [huv.symm], fun z hz => by
      have w1 : z ≠ u := fun he => hu (he ▸ hz)
      have w2 : z ≠ v := fun he => hv (he ▸ hz)
      simp [w1, w2]⟩
  have mZ : ∀ z, z ∈ insert u (insert v Z) ↔ z = u ∨ z = v ∨ z ∈ Z := by intro z; simp
  have nX : ∀ t ∈ Fr b Z φ, t ∉ X := by
    intro t ht hX
    obtain ⟨z, hz, he⟩ := mem_image.1 (o5 hX)
    exact (mFr.1 ht).2 z hz he
  have nZ : ∀ s, s ∉ Z → c s = 2 → (∀ z, c z = 2 → ¬ F.Adj s z) → ∀ z ∈ Z, ¬ F.Adj s z := by
    intro s hs cs ns z hz hsz
    exact ns z (o7 s hs cs z hz hsz) hsz
  refine ⟨insert u (insert v Z), φ', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    rcases (mZ z).1 hz with rfl | rfl | hz
    · rw [e1, s1, cu]
    · rw [e1', s1', cv]
    · rw [e2 z hz]; exact o1 z hz
  · intro z hz z' hz' he
    rcases (mZ z).1 hz with rfl | rfl | hy <;> rcases (mZ z').1 hz' with rfl | rfl | hz'
    · rfl
    · rw [e1, e1'] at he; exact absurd he hne
    · rw [e1, e2 z' hz'] at he; exact absurd he.symm (s2 z' hz')
    · rw [e1, e1'] at he; exact absurd he.symm hne
    · rfl
    · rw [e1', e2 z' hz'] at he; exact absurd he.symm (s2' z' hz')
    · rw [e1, e2 z hy] at he; exact absurd he (s2 z hy)
    · rw [e1', e2 z hy] at he; exact absurd he (s2' z hy)
    · rw [e2 z hy, e2 z' hz'] at he; exact o2 z hy z' hz' he
  · intro z hz z' hz' hzz
    rcases (mZ z).1 hz with rfl | rfl | hy <;> rcases (mZ z').1 hz' with rfl | rfl | hz'
    · exact absurd hzz F.irrefl
    · exact absurd hzz (nu _ cv)
    · exact absurd hzz (nZ _ hu cu nu z' hz')
    · exact absurd hzz (nv _ cu)
    · exact absurd hzz F.irrefl
    · exact absurd hzz (nZ _ hv cv nv z' hz')
    · exact absurd hzz.symm (nZ _ hu cu nu z hy)
    · exact absurd hzz.symm (nZ _ hv cv nv z hy)
    · rw [e2 z hy, e2 z' hz']; exact o3 z hy z' hz' hzz
  · intro z z' hzz hz he
    rw [mZ, not_or, not_or] at hz
    obtain ⟨p1, p2⟩ := o4 z z' hzz hz.2.2 he
    refine ⟨p1, fun hc => ?_⟩
    rcases (mZ z').1 hc with rfl | rfl | hc
    · exact nu z p1 hzz.symm
    · exact nv z p1 hzz.symm
    · exact p2 hc
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (o5 ht)
    exact mem_image.2 ⟨z, (mZ z).2 (Or.inr (Or.inr hz)), e2 z hz⟩
  · have := card_insert_le u (insert v Z)
    have := card_insert_le v Z
    omega
  · intro z hz cz q hq hzq
    rw [mZ, not_or, not_or] at hz
    rcases (mZ q).1 hq with rfl | rfl | hq
    · exact cu
    · exact cv
    · exact o7 z hz.2.2 cz q hq hzq
  · intro z hz q hq q' hq' k1 k2 k3 k4
    rw [mZ, not_or, not_or] at hz
    have back : ∀ q, q ∈ insert u (insert v Z) → φ' q ∈ X → q ∈ Z ∧ φ q ∈ X := by
      intro q hq hX
      rcases (mZ q).1 hq with rfl | rfl | hq
      · rw [e1] at hX; exact absurd hX (nX _ aR)
      · rw [e1'] at hX; exact absurd hX (nX _ aR')
      · rw [e2 q hq] at hX; exact ⟨hq, hX⟩
    obtain ⟨r1, r2⟩ := back q hq k3
    obtain ⟨r3, r4⟩ := back q' hq' k4
    exact o8 z hz.2.2 q r1 q' r3 k1 k2 r2 r4
  · have hF : Fr b (insert u (insert v Z)) φ' = A.erase a ∪ A'.erase a' := by
      ext y
      have m1 : y ∈ A ∨ y ∈ A' ↔ b y = 2 ∧ ∀ z ∈ Z, φ z ≠ y := by rw [← mFr, h1, mem_union]
      rw [mFr, mem_union, mem_erase, mem_erase]
      constructor
      · rintro ⟨p1, p2⟩
        have p3 : y ≠ a := fun he => p2 u ((mZ u).2 (Or.inl rfl)) (e1.trans he.symm)
        have p4 : y ≠ a' := fun he => p2 v ((mZ v).2 (Or.inr (Or.inl rfl))) (e1'.trans he.symm)
        have p5 := m1.2 ⟨p1, fun z hz => e2 z hz ▸ p2 z ((mZ z).2 (Or.inr (Or.inr hz)))⟩
        tauto
      · intro p
        have p3 : y ≠ a := by
          rcases p with p | p
          · exact p.1
          · exact fun he => disjoint_left.1 h2 ha (he ▸ p.2)
        have p4 : y ≠ a' := by
          rcases p with p | p
          · exact fun he => disjoint_left.1 h2 p.2 (he ▸ ha')
          · exact p.1
        obtain ⟨p1, p2⟩ := m1.1 (by tauto)
        refine ⟨p1, fun z hz => ?_⟩
        rcases (mZ z).1 hz with rfl | rfl | hz
        · rw [e1]; exact p3.symm
        · rw [e1']; exact p4.symm
        · rw [e2 z hz]; exact p2 z hz
    rw [hF]
    refine Mt_union (disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _) h2))
      (Mt_clq H _ k ?_ ?_ ?_) (Mt_clq H _ k ?_ ?_ ?_)
    · rw [card_erase_of_mem ha]; exact Nat.Odd.sub_odd h4 odd_one
    · intro y hy
      exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (q1 y (mem_erase.1 hy).2)
    · rw [card_erase_of_mem ha]; omega
    · rw [card_erase_of_mem ha']; exact Nat.Odd.sub_odd h5 odd_one
    · intro y hy
      exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (q2 y (mem_erase.1 hy).2)
    · rw [card_erase_of_mem ha']; omega

theorem tot {n : ℕ} (g : Fin n → Fin 4) : (univ.filter fun u => g u = 0).card + (univ.filter fun u => g u = 1).card +
    (univ.filter fun u => g u = 2).card + (univ.filter fun u => g u = 3).card = n := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin 4))) (f := g)
    (fun u _ => mem_coe.2 (mem_univ _))
  rw [Fin.sum_univ_four, card_univ, Fintype.card_fin] at h
  exact h.symm

set_option maxHeartbeats 6400000 in
theorem robust {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (d : Fin n → Fin 4) (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3)
    (hd1 : ∀ u v, F.Adj u v → d u = d v → d u = 2)
    (hd2 : ∀ u v w, d u = 2 → d v = 2 → d w = 2 → F.Adj u v → F.Adj u w → v = w)
    (hd3 : ∀ u, d u ≠ 3) (hdc : (univ.filter fun u => d u = 2).card = n / 2)
    (hκ0 : n ≤ 4 * (univ.filter fun u => d u = 0).card + 2 ∧ 4 * (univ.filter fun u => d u = 0).card ≤ n + 3)
    (hκ1 : n ≤ 4 * (univ.filter fun u => d u = 1).card + 2 ∧ 4 * (univ.filter fun u => d u = 1).card ≤ n + 3)
    (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n)
    (S : Fin 2 → Finset (Fin n)) (hS : Disjoint (S 0) (S 1)) (f e0 e x : ℕ) (hee : e = 2 * e0) (hf : 1 ≤ f) (hfe0 : 1000 * x ≤ e0)
    (hfx : 100 * f ≤ x) (hen : 4000 * e ≤ n) (hx : n * (8 * f) ≤ e0 * (x - 50 * f))
    (hS1 : ∀ i, n ≤ 4 * (S i).card + 4 * f)
    (hS2 : ∀ i, ((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card ≤ f * f)
    (h3 : ∀ A : Finset (Fin n), Disjoint (S 0) A → Disjoint (S 1) A → n ≤ 4 * A.card + 40 * e → ∃ u ∈ A, ∃ v ∈ A, H.Adj u v) :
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
  have hfe : 1000 * x ≤ e := by omega
  obtain ⟨B, X, Mv, h, hBd, hXc, L1', L2, L3', L4, L5, hMb0, hinj, rob⟩ := layout2 H hG S hS f e0 x hf hfe0 hfx (by omega) hx hS1 hS2 κ κa κb
  have L1 : ∀ y, y ∉ X → ∀ i, y ∉ B i → ((B i).filter fun x => Hᶜ.Adj y x).card ≤ e := fun y hy i hi => (L1' y hy i hi).trans (by omega)
  have L3 : ∀ y i, y ∉ B i → 40 * ((B i).filter fun x => Hᶜ.Adj y x).card ≤ 9 * n + 40 * e := fun y i hi => (L3' y i hi).trans (by omega)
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
  have hMb : ∀ y ∈ Mv, b y ≠ 2 ∧ b (h y) = b y ∧ h y ∉ X ∧ h y ∉ Mv ∧ H.Adj y (h y) := by
    intro y hy
    obtain ⟨i, k1, k2, k3, k4, k5⟩ := hMb0 y hy
    rw [(mb i y).2 k1, (mb i _).2 k2]
    exact ⟨ι2 i, rfl, k3, k4, k5⟩
  have MvF : ∀ i, (Mv.filter fun y => b y = ι i).card = (B i).card - κ i := by
    intro i
    simp only [mb]
    exact (L5 i).2.2
  have Mvc : Mv.card ≤ 2 * x := by
    have k1 : Mv ⊆ (Mv.filter fun y => b y = ι 0) ∪ (Mv.filter fun y => b y = ι 1) := by
      intro y hy
      obtain ⟨i, k1, -⟩ := hMb0 y hy
      have k2 := (mb i y).2 k1
      fin_cases i
      · exact mem_union_left _ (mem_filter.2 ⟨hy, k2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hy, k2⟩)
    have k2 := (card_le_card k1).trans (card_union_le _ _)
    have := MvF 0; have := MvF 1; have := (L5 0).2.1; have := (L5 1).2.1
    omega
  have Jc : (X ∪ Mv).card ≤ 3 * x := by
    have h1 := card_union_le X Mv
    omega
  -- unmatched guest vertices of the paired class
  let U2 := univ.filter fun u => d u = 2 ∧ ∀ v, d v = 2 → ¬ F.Adj u v
  obtain ⟨V, hV1, hV2⟩ : ∃ V : Finset (Fin n), V.card ≤ 1000 * x ∧ (U2.card ≤ 1000 * x → V = U2) := by
    by_cases hU : U2.card ≤ 1000 * x
    · exact ⟨U2, hU, fun _ => rfl⟩
    · exact ⟨∅, by simp, fun h => absurd h hU⟩
  obtain ⟨w, hw', hw3⟩ := far F hF (fun j w => w ∉ V ∧ if j ∈ Mv then
      (d w = 2 ∧ ((univ.filter fun v => d v = b j).filter fun v => F.Adj w v).card ≤ 1) else d w = b j)
    (X ∪ Mv) (12288 * x) (by
      intro j hj R0 hR0
      obtain ⟨R, hRd⟩ : ∃ R, R = R0 ∪ V := ⟨_, rfl⟩
      have hR : R.card ≤ 13288 * x := by
        have := card_union_le R0 V
        rw [hRd]; omega
      have hsz : ∀ i, i ≠ 3 → 13288 * x < (univ.filter fun v => d v = i).card := by
        intro i hi
        rcases cs i hi with rfl | ⟨i, rfl⟩
        · rw [hdc]; omega
        · have := κa i
          change _ < κ i
          omega
      have hout : ∀ w, w ∉ R → w ∉ R0 ∧ w ∉ V := by
        intro w hw
        rw [hRd, mem_union, not_or] at hw
        exact hw
      by_cases hm : j ∈ Mv
      · simp only [hm, if_true]
        obtain ⟨i, hi⟩ := (cs (b j) (hb3 j)).resolve_left (hMb j hm).1
        obtain ⟨w, hw1, hw2, hw3⟩ := pickW F hF (univ.filter fun v => d v = 2) (univ.filter fun v => d v = b j) R (by
          rw [hdc, hi]
          have := κb i
          change 3 * κ i + _ < _
          omega)
        exact ⟨w, (hout w hw1).1, (hout w hw1).2, (mem_filter.1 hw2).2, hw3⟩
      · simp only [hm, if_false]
        obtain ⟨w, hw1, hw2⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hR (hsz (b j) (hb3 j)))
        exact ⟨w, (hout w hw2).1, (hout w hw2).2, (mem_filter.1 hw1).2⟩) (by omega) ⟨0, by omega⟩
  have hw := fun j hj => (hw' j hj).2
  have hwV := fun j hj => (hw' j hj).1
  have dS : ∀ A : Finset (Fin n), (∀ t ∈ A, b t = 2 ∧ t ∉ X) → ∀ i, Disjoint (S i) A := by
    intro A hA i
    rw [disjoint_right]
    intro t ht htS
    exact b2 t (hA t ht).1 i (L4 t (hA t ht).2 i htS)
  have av : ∀ y y1, (y = y1 ∨ (y1 ∉ X ∧ b y1 ≠ 2)) → ∀ U : Finset (Fin n), U.card ≤ 200 * x + 3 →
      ∃ t t', t ∉ U ∧ t' ∉ U ∧ H.Adj t t' ∧ (b t = 2 ∧ t ∉ X ∧ H.Adj y t ∧ H.Adj y1 t) ∧
        (b t' = 2 ∧ t' ∉ X ∧ H.Adj y t' ∧ H.Adj y1 t') := by
    intro y y1 hy1 U hU
    let A := univ.filter fun t => b t = 2 ∧ t ∉ X ∧ t ∉ U ∧ H.Adj y t ∧ H.Adj y1 t
    have mA : ∀ t, t ∈ A ↔ b t = 2 ∧ t ∉ X ∧ t ∉ U ∧ H.Adj y t ∧ H.Adj y1 t := by intro t; simp [A]
    obtain ⟨Q, hQ, hQ2⟩ : ∃ Q : Finset (Fin n), Q.card ≤ e ∧ ∀ t, b t = 2 → t ≠ y1 → ¬ H.Adj y1 t → H.Adj y t → t ∈ Q := by
      rcases hy1 with rfl | ⟨h1, h2⟩
      · exact ⟨∅, by simp, fun t _ _ q1 q2 => absurd q2 q1⟩
      · obtain ⟨i, hi⟩ := (cs (b y1) (hb3 y1)).resolve_left h2
        refine ⟨_, (L2 y1 h1 i ((mb i y1).1 hi)).trans hee.ge, fun t q1 q2 q3 _ => ?_⟩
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
    exact ⟨t, t', p3, q3, htt, ⟨p1, p2, p4, p5⟩, q1, q2, q4, q5⟩
  obtain ⟨c, Z, φ, c1, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, g1, g2, g3, g4, g5⟩ := gadgets F H d b hF hd1 hd2 hd3 hb3 X Mv h hMb hinj w
    (by intro y hy; have := hw y (mem_union_right _ hy); simpa only [hy, if_true] using this)
    (by intro y hy hm; have := hw y (mem_union_left _ hy); simpa only [hm, if_false] using this) hw3 (fun y y1 hP U hU => av y y1 hP U (hU.trans (by omega)))
  have Zc : Z.card ≤ 192 * x + 1 := by omega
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
  have ok0 : Ok F H c b X (200 * x) Z φ := ⟨c4, c5, c6, c7, c9, by omega, c12, c13⟩
  have evR : ∀ Z φ, Ok F H c b X (200 * x + 2) Z φ → (Fr b Z φ).card = (univ.filter fun u => c u = 2 ∧ u ∉ Z).card ∧
      (univ.filter fun y => b y = 2).card ≤ (Fr b Z φ).card + Z.card := by
    clear c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 g1 g2 g3 g4 g5 ok0
    rintro Z φ ⟨c4, c5, c6, c7, c9, c10, c12, c13⟩
    have mR : ∀ y, y ∈ Fr b Z φ ↔ b y = 2 ∧ y ∉ Z.image φ := by intro y; simp [Fr]
    have hsplitc : (univ.filter fun u => c u = 2).card = (univ.filter fun u => c u = 2 ∧ u ∉ Z).card + (Z.filter fun u => c u = 2).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
      · rw [disjoint_left]; intro u hu hu'; exact (mem_filter.1 hu).2.2 (mem_filter.1 hu').1
    have hsplitb : (univ.filter fun y => b y = 2).card = (Fr b Z φ).card + (Z.filter fun u => c u = 2).card := by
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
    have hZ2 : (Z.filter fun u => c u = 2).card ≤ Z.card := card_filter_le _ _
    have := hcnt 2
    omega
  have ok2 : ∀ Z φ, Ok F H c b X (200 * x) Z φ → Ok F H c b X (200 * x + 2) Z φ :=
    fun Z φ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.trans (Nat.le_add_right _ _), h.2.2.2.2.2.2⟩
  have close : ∀ Z φ, Ok F H c b X (200 * x + 2) Z φ → Mt H (Fr b Z φ) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
    clear c4 c5 c6 c7 c9 c10 c11 c12 c13 g1 g2 g3 g4 g5 ok0
    rintro Z φ ⟨c4, c5, c6, c7, c9, Zc, c12, c13⟩ ⟨ν, hν⟩
    have mR : ∀ y, y ∈ Fr b Z φ ↔ b y = 2 ∧ y ∉ Z.image φ := by intro y; simp [Fr]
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
        refine (card_le_card fun t ht => ?_).trans ((L2 y (xX y hy) j ((mb j y).1 hj)).trans hee.ge)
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
  obtain ⟨evc, evs⟩ := evR Z φ (ok2 _ _ ok0)
  have FrX : ∀ t ∈ Fr b Z φ, b t = 2 ∧ t ∉ X := by
    intro t ht
    obtain ⟨h1, h2⟩ := mFr.1 ht
    refine ⟨h1, fun hX => ?_⟩
    obtain ⟨z, hz, he⟩ := mem_image.1 (c9 hX)
    exact h2 z hz he
  rcases dich H (Fr b Z φ) e0 hG (evc ▸ c11) (by omega) (by omega) (by omega)
    (fun A hA hc => h3 A (dS A (fun t ht => FrX t (hA ht)) 0) (dS A (fun t ht => FrX t (hA ht)) 1) (by omega)) with hM | ⟨A, A', hSp⟩
  · exact close Z φ (ok2 _ _ ok0) hM
  by_cases hU : U2.card ≤ 1000 * x
  · have hw4 : ∀ y ∈ X ∪ Mv, d (w y) = 2 → ∃ v, d v = 2 ∧ F.Adj (w y) v := by
      intro y hy h2
      by_contra hno
      push Not at hno
      apply hwV y hy
      rw [hV2 hU]
      exact mem_filter.2 ⟨mem_univ _, h2, hno⟩
    obtain ⟨g6, g7⟩ := g5 hw4
    rcases Mv.eq_empty_or_nonempty with hMe | ⟨y, hy⟩
    · obtain ⟨φ', o, m⟩ := repair0 ok0 hSp hG (by omega) (by
        have k0 := MvF 0; have k1 := MvF 1
        rw [hMe] at k0 k1
        simp only [filter_empty, card_empty] at k0 k1
        have := (L5 0).1; have := (L5 1).1
        have h1 := tot b
        have h2 : (univ.filter fun u => b u = 3).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; exact fun u _ => hb3 u
        have e0 : (univ.filter fun u => b u = 0).card = (B 0).card := congrArg card (bc 0)
        have e1 : (univ.filter fun u => b u = 1).card = (B 1).card := congrArg card (bc 1)
        omega) c8 g3 g6 (fun y y1 => y = y1 ∨ (y1 ∉ X ∧ b y1 ≠ 2)) g4 (by
        intro y y1 hP U hU
        obtain ⟨t, t', k1, k2, k3, ⟨k4, -, k5, k6⟩, k7, -, k8, k9⟩ := av y y1 hP U hU
        exact ⟨t, t', k1, k2, k3, ⟨k4, k5, k6⟩, k7, k8, k9⟩)
      exact close Z φ' (ok2 _ _ o) m
    · obtain ⟨z, hz, cz, hzX, hzv⟩ := g7 y hy
      obtain ⟨i, r1, r2, r3, r4, r5⟩ := hMb0 y hy
      have hSp' := hSp
      obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hSp'
      have sB : ∀ t ∈ Fr b Z φ, ∀ i, t ∉ B i := fun t ht => b2 t (FrX t ht).1
      have hA : ∀ t ∈ A, t ∈ Fr b Z φ := fun t ht => s1 ▸ mem_union_left _ ht
      have hA' : ∀ t ∈ A', t ∈ Fr b Z φ := fun t ht => s1 ▸ mem_union_right _ ht
      obtain ⟨p1, p2⟩ := rob A A' (fun t ht => sB t (hA t ht)) (fun t ht => sB t (hA' t ht)) s2 (by omega) (by omega) s3 y hy
      have plc : ∀ Q : Finset (Fin n), (∀ t ∈ Q, t ∈ Fr b Z φ) → 3 * e0 ≤ (Q.filter fun t => H.Adj y t).card →
          ∃ t ∈ Q, ∀ v ∈ Z, F.Adj z v → H.Adj t (φ v) := by
        intro Q hQ hc
        obtain ⟨t, t1, t2⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (L2 (h y) r3 i r2) (lt_of_lt_of_le (by omega) hc))
        obtain ⟨t3, t4⟩ := mem_filter.1 t1
        have t5 : H.Adj (h y) t := by
          by_contra hno
          exact t2 (mem_filter.2 ⟨mem_univ _, (SimpleGraph.compl_adj _ _ _).2 ⟨fun he => sB t (hQ t t3) i (he ▸ r2), hno⟩, sB t (hQ t t3) i⟩)
        refine ⟨t, t3, fun v hv hzv' => ?_⟩
        rcases hzv v hv hzv' with he | he
        · rw [he]; exact t4.symm
        · rw [he]; exact t5.symm
      obtain ⟨φ', o, m⟩ := flip2 ok0 hSp hG (by omega) hz cz hzX (plc A hA p1) (plc A' hA' p2)
      exact close Z φ' (ok2 _ _ o) m
  · have k1 : 1 < (U2 \ Z).card := by
      have := le_card_sdiff Z U2
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 k1
    obtain ⟨u1, u2⟩ := mem_sdiff.1 hu
    obtain ⟨v1, v2⟩ := mem_sdiff.1 hv
    obtain ⟨-, u3, u4⟩ := mem_filter.1 u1
    obtain ⟨-, v3, v4⟩ := mem_filter.1 v1
    obtain ⟨Z', φ', o, m⟩ := two ok0 hSp hG (by omega) u2 v2 huv ((g1 u u2).trans u3) ((g1 v v2).trans v3)
      (fun z hz => u4 z (g2 z hz)) (fun z hz => v4 z (g2 z hz))
    exact close Z' φ' o m

set_option maxHeartbeats 1600000 in
theorem target : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro ε₃ h30 h31
  obtain ⟨ε₄, h4e⟩ : ∃ ε₄ : ℝ, ε₄ = ε₃ := ⟨_, rfl⟩
  have h40 : 0 < ε₄ := h4e ▸ h30
  have h43 : ε₄ ≤ ε₃ := h4e.le
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε₄ / 8000 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 / 64000 := by rw [hη]; linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = η ^ 2 / 256000 := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θη : θ ≤ η := by rw [hθ]; nlinarith
  have hε : θ ^ 2 ≤ θ := by nlinarith
  refine ⟨θ ^ 2, by positivity, by rw [hη] at θη; linarith, ⌈1000000 / η ^ 2⌉₊ + 1, ?_⟩
  intro n hn F H _ _ d hF hd1 hd2 hdc hk0 hk1 hH hS3 hno3 _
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
  have hen : 4000 * (2 * e) ≤ n := by
    have : 4000 * (2 * (e : ℝ)) ≤ n := by nlinarith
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
  have e10 : 20 * (e : ℝ) ≤ ε₄ * n := by
    have : η * n = ε₄ * n / 8000 := by rw [hη]; ring
    have : 0 ≤ ε₄ * n := by positivity
    linarith
  have big : ∀ (A : Finset (Fin n)) (ε' : ℝ), ε₄ ≤ ε' → n ≤ 4 * A.card + 40 * (2 * e) → (1 / 4 - ε') * (n : ℝ) ≤ A.card := by
    intro A ε' h1 h2
    have h3 : (n : ℝ) ≤ 4 * A.card + 40 * (2 * e) := by exact_mod_cast h2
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
  refine robust F H D ?_ ?_ ?_ D3 (k2.trans hdc) (by omega) (by omega) hG S (hSd (by decide)) f e (2 * e) x rfl ?_ hxe f100' hen hfx
    ?_ hff ?_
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

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1.target
