import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
Rounding a rational cut preserves its mass and does not increase its cost.
The next whole edge count strengthens the weighted cuts. The two endpoints
plus their common nonneighbors also give a cut when their total size is half.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

def H1 : Prop :=
  ∀ n a b r c x y z : ℕ,
    let k := n/2
    let f := (n-1)/2
    let threshold := 50 * (n^2/50+1)
    (n = 18 ∨ n = 24 ∨ n = 26) → a+b+r = n → 11*n < 20*(a+b) → 5*(a+b) ≤ 3*n →
    87*n < 500*a → 87*n < 500*b → 8*a < 3*n → 8*b < 3*n →
    a+b ≤ c+1 → c ≤ a*b → 1000*z < 43*n^2 → 2*(a+b)^2 < 25*c → 91*n^2 < 30000*z →
    3*n^2 < 25*(c+x+y+z) → 8*(c+x+y+z) ≤ n^2 →
    x+2*z ≤ r*(f-b) → y+2*z ≤ r*(f-a) →
    threshold*r^2 ≤ 50*((k-a)*r*x+(k-a)^2*z) →
    threshold*r^2 ≤ 50*((k-b)*r*y+(k-b)^2*z) →
    threshold*a ≤ 50*((k-r)*x+a*z) → threshold*b ≤ 50*((k-r)*y+b*z) →
    threshold*b ≤ 50*((k-a)*c) → threshold*a ≤ 50*((k-b)*c) →
    threshold*(b-1) ≤ 50*((k-a)*(c-a)) → threshold*(a-1) ≤ 50*((k-b)*(c-b)) →
    threshold*(a-1) ≤ 50*((k-r-1)*x+(a-1)*z) → threshold*(b-1) ≤ 50*((k-r-1)*y+(b-1)*z) →
    (r+2 = k → threshold ≤ 50*(z+1)) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun x : V => (G.neighborSet x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := G.neighborSet u ∪ G.neighborSet v
    let R := Set.univ \ S
    let T := G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c
    G.CliqueFree 3 → 28 ≤ n → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    11240 * (∑ x, d x ^ 2) + 931 * n^3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n^3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ G.neighborSet x) < (n-1-d x) * (n-2 * d x)) →
    (∀ x, 87 * n < 500 * d x) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 100 * (d x + d y) < 71 * n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E R < 43 * n^2 →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    11 * n < 20 * S.ncard → 5 * S.ncard ≤ 3 * n → 91 * n^2 < 30000 * E R →
    (∀ x ∈ R, d x + (G.neighborSet x ∩ R).ncard < R.ncard) →
    (∀ w : V → ℚ, (∀ x, w x ∈ Set.Icc 0 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      ((50 * (n^2/50+1) : ℕ) : ℚ) ≤ 25 * ∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 V _ G _ u v a b c
  dsimp only
  intro hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem F
  classical
  let crossEdges (A B : Finset V) : ℕ := ∑ x ∈ A, #(B.filter (G.Adj x))
  have crossEdges_eq_sum_ite
      (A B : Finset V) :
      crossEdges A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
    simp only [crossEdges, Finset.card_filter]

  have crossEdges_comm
      (A B : Finset V) : crossEdges A B = crossEdges B A := by
    rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]

  have crossEdges_self_eq_two_mul_induce (S : Finset V) :
      crossEdges S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
    (two_mul_induce_edgeSet_ncard G S).symm

  have crossEdges_univ_eq_two_mul :
      crossEdges Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard G]
    dsimp only [crossEdges]
    refine Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm

  have crossEdges_union_left
      {A B C : Finset V} (hAB : Disjoint A B) :
      crossEdges (A ∪ B) C = crossEdges A C + crossEdges B C := by
    simp only [crossEdges, Finset.sum_union hAB]

  have crossEdges_union_right
      {A B C : Finset V} (hBC : Disjoint B C) :
      crossEdges A (B ∪ C) = crossEdges A B + crossEdges A C := by
    rw [crossEdges_comm, crossEdges_union_left hBC, crossEdges_comm, crossEdges_comm C A]

  let n := Fintype.card V
  let k := n / 2
  let threshold := 50 * (n^2 / 50 + 1)
  have indicator (P : Finset V) :
      (∑ i, ∑ j, if G.Adj i j then
        (if i ∈ P then (1 : ℚ) else 0) * (if j ∈ P then 1 else 0) else 0) =
        (crossEdges P P : ℚ) := by
    rw [crossEdges_eq_sum_ite]
    push_cast
    have outer (i : V) :
        (∑ j, if G.Adj i j then
          (if i ∈ P then (1 : ℚ) else 0) * (if j ∈ P then 1 else 0) else 0) =
          if i ∈ P then ∑ j ∈ P, if G.Adj i j then 1 else 0 else 0 := by
      by_cases hi : i ∈ P
      · simp only [hi, if_true, one_mul]
        rw [← Finset.sum_subset (Finset.subset_univ P)]
        · exact Finset.sum_congr rfl fun j hj => by simp [hj]
        · intro j _ hj
          simp [hj]
      · simp [hi]
    simp_rw [outer]
    rw [← Finset.sum_subset (Finset.subset_univ P)]
    · exact Finset.sum_congr rfl fun i hi => by simp [hi]
    · intro i _ hi
      simp [hi]
  have integralCut (P : Finset V) (hp : #P = k) :
      threshold ≤ 50 * (G.induce (P : Set V)).edgeSet.ncard := by
    let w : V → ℚ := fun x => if x ∈ P then 1 else 0
    have hw (x : V) : w x ∈ Set.Icc 0 1 := by
      by_cases hx : x ∈ P <;> simp [w, hx, Set.mem_Icc]
    have hm : (k : ℚ) ≤ ∑ x, w x := by
      have heq : (∑ x, w x) = (#P : ℚ) := by
        rw [← Finset.sum_subset (Finset.subset_univ P)]
        · simp [w]
        · intro x _ hx
          simp [w, hx]
      rw [heq, hp]
    have h := F w hw hm
    change (n : ℚ)^2 < 25 * (∑ i, ∑ j, if G.Adj i j then w i * w j else 0) at h
    rw [show (∑ i, ∑ j, if G.Adj i j then w i * w j else 0) =
        (crossEdges P P : ℚ) from indicator P, crossEdges_self_eq_two_mul_induce] at h
    have ht' : n^2 < 25 * (2 * (G.induce (P : Set V)).edgeSet.ncard) := by
      exact_mod_cast h
    have ht : n^2 < 50 * (G.induce (P : Set V)).edgeSet.ncard := by
      simpa only [← Nat.mul_assoc, show (25 : ℕ)*2 = 50 from rfl] using ht'
    dsimp only [threshold]
    omega
  have strongCut (w : V → ℚ) (hw : ∀ x, w x ∈ Set.Icc 0 1)
      (hm : (k : ℚ) ≤ ∑ x, w x) :
      (threshold : ℚ) ≤ 25 * ∑ i, ∑ j, if G.Adj i j then w i*w j else 0 := by
    have hk : 0 < k := by dsimp only [k]; omega
    have hsum : (0 : ℚ) < ∑ x, w x := (Nat.cast_pos.mpr hk).trans_le hm
    let t : ℚ := (k : ℚ) / ∑ x, w x
    have ht0 : 0 ≤ t := (div_pos (Nat.cast_pos.mpr hk) hsum).le
    have ht1 : t ≤ 1 := (div_le_one hsum).mpr hm
    let y : V → ℚ := fun x => t * w x
    have hy (x : V) : 0 ≤ y x ∧ y x ≤ 1 :=
      ⟨mul_nonneg ht0 (hw x).1, (mul_le_mul_of_nonneg_right ht1 (hw x).1).trans (by simpa using (hw x).2)⟩
    have hym : ∑ x, y x = (k : ℚ) := by
      simp only [y, ← Finset.mul_sum, t, div_mul_cancel₀ _ hsum.ne']
    obtain ⟨P, hP, hcost⟩ := fractional_round_exact G k n y (Finset.card_le_univ _) hy hym
    change (crossEdges P P : ℚ) ≤ _ at hcost
    rw [crossEdges_self_eq_two_mul_induce] at hcost
    have hcompare : (∑ i, ∑ j, if G.Adj i j then y i * y j else 0) ≤
        ∑ i, ∑ j, if G.Adj i j then w i * w j else 0 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · have hyw (x : V) : y x ≤ w x := by
          simpa [y] using mul_le_mul_of_nonneg_right ht1 (hw x).1
        exact mul_le_mul (hyw i) (hyw j) (hy j).1 (hw i).1
      · exact le_rfl
    have hpq : (threshold : ℚ) ≤ 50 * ((G.induce (P : Set V)).edgeSet.ncard : ℚ) := by
      exact_mod_cast integralCut P hP
    push_cast at hcost
    calc
      _ ≤ _ := hpq
      _ = 25 * (2 * ((G.induce (P : Set V)).edgeSet.ncard : ℚ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcost.trans hcompare) (by norm_num)
  have three_block_cost (A B R : Finset V)
      (hAB : Disjoint A B) (hSR : Disjoint (A ∪ B) R)
      (hfull : (A ∪ B) ∪ R = Finset.univ)
      (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
      (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
      (p q t : ℚ) (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
      (hm : ((Fintype.card V/2 : ℕ) : ℚ) ≤ #A * p + #B * q + #R * t) :
      (threshold : ℚ) ≤
        50 * (p * q * crossEdges A B + p * t * crossEdges A R +
          q * t * crossEdges B R + t^2 * (G.induce (R : Set V)).edgeSet.ncard) := by
    let w : V → ℚ := fun x => if x ∈ A then p else if x ∈ B then q else t
    have hwA : ∀ x ∈ A, w x = p := fun _ hx => if_pos hx
    have hwB : ∀ x ∈ B, w x = q := fun x hx => by
      have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hx
      simp [w, ha, hx]
    have hwR : ∀ x ∈ R, w x = t := fun x hx => by
      have disj := Finset.disjoint_left.mp hSR
      have ha : x ∉ A := fun ha => disj (Finset.mem_union_left B ha) hx
      have hb : x ∉ B := fun hb => disj (Finset.mem_union_right A hb) hx
      simp [w, ha, hb]
    have hmass : ((Fintype.card V/2 : ℕ) : ℚ) ≤ ∑ x, w x := by
      rw [← hfull, Finset.sum_union hSR, Finset.sum_union hAB,
        Finset.sum_congr rfl hwA, Finset.sum_congr rfl hwB, Finset.sum_congr rfl hwR]
      simpa using hm
    have h := strongCut w (fun x => by dsimp [w]; split_ifs <;> assumption) hmass
    have block (C D : Finset V) (i j : ℚ)
        (hi : ∀ x ∈ C, w x = i) (hj : ∀ x ∈ D, w x = j) :
        (∑ x ∈ C, ∑ y ∈ D, if G.Adj x y then w x * w y else 0) =
          i * j * (crossEdges C D : ℚ) := by
      rw [crossEdges_eq_sum_ite]
      push_cast
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [hi x hx, hj y hy]
      split_ifs <;> ring
    have hAA : crossEdges A A = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hA x hx y hy)
    have hBB : crossEdges B B = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hB x hx y hy)
    rw [← hfull, Finset.sum_union hSR, Finset.sum_union hAB] at h
    simp_rw [Finset.sum_union hSR, Finset.sum_union hAB, Finset.sum_add_distrib] at h
    rw [block A A p p hwA hwA, block A B p q hwA hwB, block A R p t hwA hwR,
      block B A q p hwB hwA, block B B q q hwB hwB, block B R q t hwB hwR,
      block R A t p hwR hwA, block R B t q hwR hwB, block R R t t hwR hwR,
      crossEdges_comm B A, crossEdges_comm R A, crossEdges_comm R B,
      hAA, hBB, crossEdges_self_eq_two_mul_induce] at h
    push_cast at h
    ring_nf at h ⊢
    exact h

  have remainder_cross_bound (u v : V) (A B R : Finset V)
      (hA : (A : Set V) = G.neighborSet u) (hB : (B : Set V) = G.neighborSet v)
      (hAB : Disjoint A B) (hSR : Disjoint (A ∪ B) R)
      (hpair : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
      crossEdges A R + 2*(G.induce (R : Set V)).edgeSet.ncard ≤
          #R * ((Fintype.card V - 1)/2 - #B) ∧
        crossEdges B R + 2*(G.induce (R : Set V)).edgeSet.ncard ≤
          #R * ((Fintype.card V - 1)/2 - #A) := by
    have hAR : Disjoint A R :=
      hSR.mono_left (fun _ hx => Finset.mem_union_left B hx)
    have hBR : Disjoint B R :=
      hSR.mono_left (fun _ hx => Finset.mem_union_right A hx)
    have out (u' w : V) (P Q : Finset V) (hP : (P : Set V) = G.neighborSet u')
        (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R) (hw : w ∈ R) :
        2*(#P + #(Q.filter (G.Adj w)) + #(R.filter (G.Adj w))) < Fintype.card V := by
      have hnu : ¬ G.Adj u' w := by
        intro hu
        have : w ∈ (P : Set V) := hP.symm ▸ (show w ∈ G.neighborSet u' from hu)
        exact Finset.disjoint_left.mp hPR this hw
      have hpq := hPQ.mono_right (Finset.filter_subset (G.Adj w) Q)
      have hpr := hPR.mono_right (Finset.filter_subset (G.Adj w) R)
      have hqr := hQR.mono (Finset.filter_subset (G.Adj w) Q) (Finset.filter_subset (G.Adj w) R)
      have hd : Disjoint (P ∪ Q.filter (G.Adj w)) (R.filter (G.Adj w)) :=
        Finset.disjoint_union_left.mpr ⟨hpr, hqr⟩
      have hsub : (P ∪ Q.filter (G.Adj w)) ∪ R.filter (G.Adj w) ⊆
          (G.neighborSet u' ∪ G.neighborSet w).toFinset := by
        intro y hy
        rw [Set.mem_toFinset, Set.mem_union]
        rcases Finset.mem_union.mp hy with hy | hy
        · rcases Finset.mem_union.mp hy with hy | hy
          · exact Or.inl (hP ▸ (show y ∈ (P : Set V) from hy))
          · exact Or.inr (Finset.mem_filter.mp hy).2
        · exact Or.inr (Finset.mem_filter.mp hy).2
      have hcount := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hpq,
        ← Set.ncard_eq_toFinset_card'] at hcount
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcount) (hpair u' w hnu)
    have bound (P : Finset V) (m : ℕ)
        (h : ∀ w ∈ R, #(P.filter (G.Adj w)) + #(R.filter (G.Adj w)) ≤ m) :
        crossEdges P R + 2*(G.induce (R : Set V)).edgeSet.ncard ≤ #R*m := by
      rw [crossEdges_comm P R, ← crossEdges_self_eq_two_mul_induce]
      simp only [crossEdges, ← Finset.sum_add_distrib]
      simpa using Finset.sum_le_sum h
    exact ⟨bound A _ (fun w hw => by have hh := out v w B A hB hAB.symm hBR hAR hw; omega),
      bound B _ (fun w hw => by have hh := out u w A B hA hAB hAR hBR hw; omega)⟩

  have edge_budget (A B R : Finset V)
      (hAB : Disjoint A B) (hSR : Disjoint (A ∪ B) R)
      (hfull : (A ∪ B) ∪ R = Finset.univ)
      (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
      (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
      crossEdges A B = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard ∧
      crossEdges A B + crossEdges A R + crossEdges B R +
        (G.induce (R : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
    have zero_self (P : Finset V) (hP : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) :
        crossEdges P P = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hP x hx y hy)
    have hS := crossEdges_self_eq_two_mul_induce (A ∪ B)
    rw [crossEdges_union_left hAB, crossEdges_union_right hAB, crossEdges_union_right hAB,
      crossEdges_comm B A, zero_self A hA, zero_self B hB] at hS
    have htot := crossEdges_univ_eq_two_mul
    rw [← hfull, crossEdges_union_left hSR, crossEdges_union_right hSR, crossEdges_union_right hSR,
      crossEdges_self_eq_two_mul_induce (A ∪ B), crossEdges_self_eq_two_mul_induce R,
      crossEdges_comm R (A ∪ B), crossEdges_union_left (C := R) hAB] at htot
    exact ⟨by omega, by omega⟩

  let S := G.neighborSet u ∪ G.neighborSet v
  let U := Set.univ \ S
  let A := (G.neighborSet u).toFinset
  let B := (G.neighborSet v).toFinset
  let R := Finset.univ \ (A ∪ B)
  have hA : (A : Set V) = G.neighborSet u := by simp [A]
  have hB : (B : Set V) = G.neighborSet v := by simp [B]
  have hSco : ((A ∪ B : Finset V) : Set V) = S := by simp [S, hA, hB]
  have hRco : (R : Set V) = U := by simp [R, U, ← hSco]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact not_adj_of_cliqueFree_three hTF huv (by simpa [B] using hzB) (by simpa [A] using hzA)
  have hSnum : S.ncard = #A + #B := by
    rw [← hSco, Set.ncard_coe_finset, Finset.card_union_of_disjoint hAB]
  have hSR : Disjoint (A ∪ B) R := Finset.disjoint_sdiff
  have hfull : (A ∪ B) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hcard : #A + #B + #R = n := by
    rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint hSR, hfull, Finset.card_univ]
  have indep (w : V) : G.IsIndepSet (G.neighborSet w) := by
    intro x hx y hy _ hxy
    exact not_adj_of_cliqueFree_three hTF hx hxy hy
  have hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hadj
    exact indep u (by simpa [A] using hx) (by simpa [A] using hy) hadj.ne hadj
  have hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hadj
    exact indep v (by simpa [B] using hx) (by simpa [B] using hy) hadj.ne hadj
  have hAc : 8 * #A < 3 * n := by
    rw [← Set.ncard_coe_finset, hA]
    exact hind _ (indep u)
  have hBc : 8 * #B < 3 * n := by
    rw [← Set.ncard_coe_finset, hB]
    exact hind _ (indep v)
  have hApos : 0 < #A := Finset.card_pos.mpr ⟨v, by simpa [A] using huv⟩
  have hBpos : 0 < #B := Finset.card_pos.mpr ⟨u, by simpa [B] using huv.symm⟩
  obtain ⟨hES, htotal⟩ := edge_budget A B R hAB hSR hfull hAi hBi
  rw [hSco] at hES
  have hcross := remainder_cross_bound u v A B R hA hB hAB hSR hpair
  have hloNat : 11*n < 20*(#A+#B) := by simpa only [← hSnum] using hlo
  have hhiNat : 5*(#A+#B) ≤ 3*n := by simpa only [← hSnum] using hhi
  have hAd : 87*n < 500*#A := by simpa [A, Set.ncard_eq_toFinset_card'] using hdeg u
  have hBd : 87*n < 500*#B := by simpa [B, Set.ncard_eq_toFinset_card'] using hdeg v
  have hvA : v ∈ A := by simpa [A] using huv
  have huB : u ∈ B := by simpa [B] using huv.symm
  have hstar : #A + #B ≤ crossEdges A B + 1 := by
    have hvrow : B.filter (G.Adj v) = B := Finset.filter_eq_self.mpr (by
      intro w hw
      have hw' : w ∈ (B : Set V) := hw
      rwa [hB] at hw')
    have hrows : #(A.erase v) ≤ ∑ w ∈ A.erase v, #(B.filter (G.Adj w)) := by
      calc
        _ = ∑ _w ∈ A.erase v, (1 : ℕ) := by simp
        _ ≤ _ := by
          refine Finset.sum_le_sum fun w hw => Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, ?_⟩⟩
          have hw' : w ∈ (A : Set V) := Finset.mem_of_mem_erase hw
          rw [hA] at hw'
          exact (show G.Adj u w from hw').symm
    have hsum := Finset.sum_erase_add A (fun w => #(B.filter (G.Adj w))) hvA
    have ha := Finset.card_erase_add_one hvA
    rw [hvrow] at hsum
    change _ = crossEdges A B at hsum
    omega
  have hcab : crossEdges A B ≤ #A * #B := by
    dsimp only [crossEdges]
    exact (Finset.sum_le_sum (fun w _ => Finset.card_filter_le _ _)).trans_eq (by simp)
  have hcover : 2*(#A+#B)^2 < 25*crossEdges A B := by
    change 2*S.ncard^2 < 25*(G.induce S).edgeSet.ncard at hDS
    rwa [← hES, hSnum] at hDS
  have hres : 91*n^2 < 30000*(G.induce (R : Set V)).edgeSet.ncard := by
    change 91*n^2 < 30000*(G.induce U).edgeSet.ncard at hRlo
    rwa [← hRco] at hRlo
  have hresHi : 1000*(G.induce (R : Set V)).edgeSet.ncard < 43*n^2 := by
    change 1000*(G.induce U).edgeSet.ncard < 43*n^2 at hR
    rwa [← hRco] at hR
  have hlowE : 3*n^2 < 25*(crossEdges A B + crossEdges A R + crossEdges B R +
      (G.induce (R : Set V)).edgeSet.ncard) := by rw [htotal]; exact heLo
  have hhighE : 8*(crossEdges A B + crossEdges A R + crossEdges B R +
      (G.induce (R : Set V)).edgeSet.ncard) ≤ n^2 := by rw [htotal]; exact heHi
  have hAk : #A ≤ k := by dsimp only [k]; omega
  have hBk : #B ≤ k := by dsimp only [k]; omega
  have hRk : #R ≤ k := by dsimp only [k]; omega
  have hAfill : k - #R ≤ #A := by dsimp only [k]; omega
  have hBfill : k - #R ≤ #B := by dsimp only [k]; omega
  have hRAfill : k - #A ≤ #R := by dsimp only [k]; omega
  have hRBfill : k - #B ≤ #R := by dsimp only [k]; omega
  have hABfill : k - #A ≤ #B := by dsimp only [k]; omega
  have hBAfill : k - #B ≤ #A := by dsimp only [k]; omega
  have hRpos : 0 < #R := by omega
  let abEdges := crossEdges A B
  let x := crossEdges A R
  let y := crossEdges B R
  let z := (G.induce (R : Set V)).edgeSet.ncard
  have cut (P Q T D : ℕ) (hD : 0 < D) (hp : P ≤ D) (hq : Q ≤ D) (ht : T ≤ D)
      (hm : k*D ≤ #A*P + #B*Q + #R*T) :
      threshold*D^2 ≤ 50*(P*Q*abEdges+P*T*x+Q*T*y+T^2*z) := by
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    have box (j : ℕ) (hj : j ≤ D) : 0 ≤ (j : ℚ)/D ∧ (j : ℚ)/D ≤ 1 :=
      ⟨by positivity, (div_le_one hDq).mpr (by exact_mod_cast hj)⟩
    have hmq : (k : ℚ) ≤ #A*((P : ℚ)/D) + #B*((Q : ℚ)/D) + #R*((T : ℚ)/D) := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, le_div_iff₀ hDq]
      exact_mod_cast hm
    have hh := three_block_cost A B R hAB hSR hfull hAi hBi
      ((P : ℚ)/D) ((Q : ℚ)/D) ((T : ℚ)/D) (box P hp) (box Q hq) (box T ht) hmq
    change (threshold : ℚ) ≤ 50*((P/D)*(Q/D)*abEdges+(P/D)*(T/D)*x+(Q/D)*(T/D)*y+(T/D)^2*z) at hh
    have hscaled := mul_le_mul_of_nonneg_right hh (pow_pos hDq 2).le
    have heq : 50*((P/D)*(Q/D)*abEdges+(P/D)*(T/D)*x+(Q/D)*(T/D)*y+(T/D)^2*z)*(D : ℚ)^2 =
        50*((P : ℚ)*Q*abEdges+P*T*x+Q*T*y+T^2*z) := by field_simp
    rw [heq] at hscaled
    exact_mod_cast hscaled
  have fill (a b : ℕ) (ha : a ≤ k) : k*b = a*b + b*(k-a) := by
    rw [Nat.mul_comm a b, ← Nat.mul_add, Nat.add_sub_of_le ha, Nat.mul_comm]
  have hAR : threshold * #R^2 ≤ 50*((k-#A)*#R*x+(k-#A)^2*z) := by
    simpa [Nat.mul_comm (k-#A) #R] using
      cut #R 0 (k-#A) #R hRpos le_rfl (Nat.zero_le _) hRAfill (by simpa using (fill #A #R hAk).le)
  have hBR : threshold * #R^2 ≤ 50*((k-#B)*#R*y+(k-#B)^2*z) := by
    simpa [Nat.mul_comm (k-#B) #R] using
      cut 0 #R (k-#B) #R hRpos (Nat.zero_le _) le_rfl hRBfill (by simpa using (fill #B #R hBk).le)
  have hRA : threshold * #A ≤ 50*((k-#R)*x+#A*z) := by
    apply Nat.le_of_mul_le_mul_right ?_ hApos
    convert cut (k-#R) 0 #A #A hApos hAfill (Nat.zero_le _) le_rfl
      (by simpa [Nat.add_comm] using (fill #R #A hRk).le) using 1 <;> ring
  have hRB : threshold * #B ≤ 50*((k-#R)*y+#B*z) := by
    apply Nat.le_of_mul_le_mul_right ?_ hBpos
    convert cut 0 (k-#R) #B #B hBpos (Nat.zero_le _) hBfill le_rfl
      (by simpa [Nat.add_comm] using (fill #R #B hRk).le) using 1 <;> ring
  have hABcut : threshold * #B ≤ 50*((k-#A)*abEdges) := by
    apply Nat.le_of_mul_le_mul_right ?_ hBpos
    convert cut #B (k-#A) 0 #B hBpos le_rfl hABfill (Nat.zero_le _)
      (by simpa using (fill #A #B hAk).le) using 1 <;> ring
  have hBAcut : threshold * #A ≤ 50*((k-#B)*abEdges) := by
    apply Nat.le_of_mul_le_mul_right ?_ hApos
    convert cut (k-#B) #A 0 #A hApos hBAfill le_rfl (Nat.zero_le _)
      (by simpa [Nat.add_comm] using (fill #B #A hBk).le) using 1 <;> ring
  have pairCut (P Q : Finset V) (hd : Disjoint P Q)
      (hQi : ∀ w ∈ Q, ∀ t ∈ Q, ¬ G.Adj w t)
      (hp : #P ≤ k) (hq : k - #P ≤ #Q) (hq0 : 0 < #Q) :
      threshold * #Q ≤ 50*((k-#P)*crossEdges P Q + #Q*(G.induce (P : Set V)).edgeSet.ncard) := by
    let t : ℚ := ((k-#P : ℕ) : ℚ) / #Q
    have hq' : (0 : ℚ) < #Q := by exact_mod_cast hq0
    have ht : t * #Q = ((k-#P : ℕ) : ℚ) := div_mul_cancel₀ _ hq'.ne'
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    have ht1 : t ≤ 1 := (div_le_one hq').mpr (by exact_mod_cast hq)
    let C := Finset.univ \ (P ∪ Q)
    let w : V → ℚ := fun x => if x ∈ P then 1 else if x ∈ Q then t else 0
    have hdC : Disjoint (P ∪ Q) C := Finset.disjoint_sdiff
    have hfullC : (P ∪ Q) ∪ C = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hwP : ∀ x ∈ P, w x = 1 := fun _ hx => if_pos hx
    have hwQ : ∀ x ∈ Q, w x = t := fun x hx => by
      have hn : x ∉ P := fun h => Finset.disjoint_left.mp hd h hx
      simp [w, hx, hn]
    have hwC : ∀ x ∈ C, w x = 0 := fun x hx => by
      have hn := (Finset.mem_sdiff.mp hx).2
      have hP : x ∉ P := fun h => hn (Finset.mem_union_left Q h)
      have hQ : x ∉ Q := fun h => hn (Finset.mem_union_right P h)
      simp [w, hP, hQ]
    have hm : (k : ℚ) ≤ ∑ x, w x := by
      rw [← hfullC, Finset.sum_union hdC, Finset.sum_union hd,
        Finset.sum_congr rfl hwP, Finset.sum_congr rfl hwQ, Finset.sum_congr rfl hwC]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
      rw [mul_comm (#Q : ℚ), ht, ← Nat.cast_add, Nat.add_sub_of_le hp]
    have hcst := strongCut w (fun x => by dsimp [w]; split_ifs <;> simp [Set.mem_Icc, ht0, ht1]) hm
    have block (J L : Finset V) (p q : ℚ)
        (hj : ∀ x ∈ J, w x = p) (hl : ∀ x ∈ L, w x = q) :
        (∑ x ∈ J, ∑ y ∈ L, if G.Adj x y then w x*w y else 0) =
          p*q*(crossEdges J L : ℚ) := by
      rw [crossEdges_eq_sum_ite]
      push_cast
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [hj x hx, hl y hy]
      split_ifs <;> ring
    have hQQ : crossEdges Q Q = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hQi x hx y hy)
    rw [← hfullC, Finset.sum_union hdC, Finset.sum_union hd] at hcst
    simp_rw [Finset.sum_union hdC, Finset.sum_union hd, Finset.sum_add_distrib] at hcst
    rw [block P P 1 1 hwP hwP, block P Q 1 t hwP hwQ, block P C 1 0 hwP hwC,
      block Q P t 1 hwQ hwP, block Q Q t t hwQ hwQ, block Q C t 0 hwQ hwC,
      block C P 0 1 hwC hwP, block C Q 0 t hwC hwQ, block C C 0 0 hwC hwC,
      hQQ, crossEdges_comm Q P, crossEdges_self_eq_two_mul_induce] at hcst
    push_cast at hcst
    have hscaled := mul_le_mul_of_nonneg_right hcst hq'.le
    have hh : (threshold : ℚ) * #Q ≤
        50*(((k-#P : ℕ) : ℚ)*crossEdges P Q + #Q*(G.induce (P : Set V)).edgeSet.ncard) := by
      calc
        _ ≤ _ := hscaled
        _ = _ := by rw [← ht]; ring_nf <;> ac_rfl
    exact_mod_cast hh
  have noEdges (P : Finset V) (hi : ∀ w ∈ P, ∀ t ∈ P, ¬ G.Adj w t) :
      (G.induce (P : Set V)).edgeSet.ncard = 0 := by
    have hh : crossEdges P P = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hi x hx y hy)
    rw [crossEdges_self_eq_two_mul_induce] at hh
    omega
  have anchorAB (P Q : Finset V) (v : V)
      (hp : 2 ≤ #Q) (hd : Disjoint P Q) (hv : v ∈ Q)
      (hPi : ∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b) (hQi : ∀ a ∈ Q, ∀ b ∈ Q, ¬ G.Adj a b)
      (hrow : ∀ a ∈ P, G.Adj v a) (hP : #P ≤ k) (hfill : k-#P < #Q) :
      threshold*(#Q-1) ≤ 50*((k-#P)*(crossEdges P Q - #P)) := by
    have hx := pairCut P (Q.erase v) (hd.mono_right (Finset.erase_subset _ _))
      (fun a ha b hb => hQi a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      hP (by rw [Finset.card_erase_of_mem hv]; omega) (by rw [Finset.card_erase_of_mem hv]; omega)
    rw [noEdges P hPi, mul_zero, add_zero, Finset.card_erase_of_mem hv] at hx
    have hrow' : P.filter (G.Adj v) = P := Finset.filter_eq_self.mpr hrow
    have hsum := Finset.sum_erase_add Q (fun a => #(P.filter (G.Adj a))) hv
    rw [hrow'] at hsum
    change crossEdges (Q.erase v) P + #P = crossEdges Q P at hsum
    rw [crossEdges_comm _ P, crossEdges_comm Q P] at hsum
    have heq : crossEdges P (Q.erase v) = crossEdges P Q - #P := by omega
    rwa [heq] at hx
  have anchorRA (P Q : Finset V) (v : V)
      (hp : 2 ≤ #Q) (hd : Disjoint P Q) (hv : v ∈ Q)
      (hQi : ∀ a ∈ Q, ∀ b ∈ Q, ¬ G.Adj a b)
      (hrow : ∀ a ∈ P, ¬ G.Adj v a) (hP : #P < k) (hfill : k-#P ≤ #Q) :
      threshold*(#Q-1) ≤ 50*((k-#P-1)*crossEdges Q P + (#Q-1)*(G.induce (P : Set V)).edgeSet.ncard) := by
    have hvP : v ∉ P := fun h => Finset.disjoint_left.mp hd h hv
    have hvQ : v ∉ Q.erase v := Finset.notMem_erase _ _
    have hd' : Disjoint (insert v P) (Q.erase v) := by
      exact Finset.disjoint_insert_left.mpr ⟨hvQ, hd.mono_right (Finset.erase_subset _ _)⟩
    have hcardP := Finset.card_insert_of_notMem hvP
    have hcardQ := Finset.card_erase_of_mem hv
    have hx := pairCut (insert v P) (Q.erase v) hd'
      (fun a ha b hb => hQi a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      (by rw [hcardP]; omega) (by rw [hcardP, hcardQ]; omega) (by rw [hcardQ]; omega)
    have empty (L : Finset V) (h : ∀ a ∈ L, ¬ G.Adj v a) : L.filter (G.Adj v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr h
    have hQrow : (Q.erase v).filter (G.Adj v) = ∅ := empty _ fun a ha =>
      hQi v hv a (Finset.mem_of_mem_erase ha)
    have hProw : P.filter (G.Adj v) = ∅ := empty _ hrow
    have hcross₁ : crossEdges (insert v P) (Q.erase v) = crossEdges P (Q.erase v) := by
      simp only [crossEdges, Finset.sum_insert hvP, hQrow, Finset.card_empty, zero_add]
    have hcross₂ : crossEdges P (Q.erase v) = crossEdges Q P := by
      rw [crossEdges_comm P (Q.erase v)]
      have hsum := Finset.sum_erase_add Q (fun a => #(P.filter (G.Adj a))) hv
      simpa only [crossEdges, hProw, Finset.card_empty, add_zero] using hsum
    have hP'row : (insert v P).filter (G.Adj v) = ∅ := empty _ (by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact G.irrefl
      · exact hrow a ha)
    have hself : crossEdges (insert v P) (insert v P) = crossEdges P P := by
      calc
        _ = crossEdges P (insert v P) := by
          simp only [crossEdges, Finset.sum_insert hvP, hP'row, Finset.card_empty, zero_add]
        _ = crossEdges (insert v P) P := crossEdges_comm _ _
        _ = _ := by
          simp only [crossEdges, Finset.sum_insert hvP, hProw, Finset.card_empty, zero_add]
    rw [crossEdges_self_eq_two_mul_induce, crossEdges_self_eq_two_mul_induce] at hself
    have heq : (G.induce (↑(insert v P) : Set V)).edgeSet.ncard =
        (G.induce (P : Set V)).edgeSet.ncard := by omega
    rw [heq, hcross₁, hcross₂, hcardP, hcardQ] at hx
    rwa [← Nat.sub_sub] at hx
  have huvR : ∀ w ∈ R, ¬ G.Adj u w ∧ ¬ G.Adj v w := by
    intro w hw
    have hmem : w ∈ U := hRco ▸ (show w ∈ (R : Set V) from hw)
    exact ⟨fun h => hmem.2 (Or.inl h), fun h => hmem.2 (Or.inr h)⟩
  have hABroot := anchorAB A B u (by omega) hAB huB hAi hBi
    (fun w hw => by simpa [A] using hw) hAk (by dsimp only [k]; omega)
  have hBAroot := anchorAB B A v (by omega) hAB.symm hvA hBi hAi
    (fun w hw => by simpa [B] using hw) hBk (by dsimp only [k]; omega)
  rw [crossEdges_comm B A] at hBAroot
  have hRAroot := anchorRA R A v (by omega)
    (hSR.symm.mono_right (fun _ h => Finset.mem_union_left B h)) hvA hAi
    (fun w hw => (huvR w hw).2) (by dsimp only [k]; omega) hAfill
  have hRBroot := anchorRA R B u (by omega)
    (hSR.symm.mono_right (fun _ h => Finset.mem_union_right A h)) huB hBi
    (fun w hw => (huvR w hw).1) (by dsimp only [k]; omega) hBfill
  have rootCut (hm : #R + 2 = k) : threshold ≤ 50 * (z + 1) := by
    let P : Finset V := {u, v}
    have hP : #P = 2 := by simp [P, huv.ne]
    have hPR : Disjoint P R := by
      apply hSR.mono_left
      intro j hj
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_union_right A huB
      · exact Finset.mem_union_left B hvA
    have hzero : crossEdges P R = 0 := by
      rw [crossEdges_eq_sum_ite]
      apply Finset.sum_eq_zero
      intro j hj
      apply Finset.sum_eq_zero
      intro l hl
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact if_neg (huvR l hl).1
      · exact if_neg (huvR l hl).2
    have htwo : crossEdges P P = 2 := by
      rw [crossEdges_eq_sum_ite]
      simp only [P, Finset.sum_pair huv.ne, G.loopless.irrefl, if_false, huv, huv.symm, if_true]
      decide
    have heq : (G.induce (↑(P ∪ R) : Set V)).edgeSet.ncard = z + 1 := by
      have h := crossEdges_self_eq_two_mul_induce (P ∪ R)
      rw [crossEdges_union_left hPR, crossEdges_union_right (A := P) hPR,
        crossEdges_union_right (A := R) hPR, crossEdges_comm R P, hzero, htwo,
        crossEdges_self_eq_two_mul_induce R] at h
      change _ = 2 * (G.induce (↑(P ∪ R) : Set V)).edgeSet.ncard at h
      change _ = (G.induce (R : Set V)).edgeSet.ncard + 1
      omega
    have hc := integralCut (P ∪ R) (by rw [Finset.card_union_of_disjoint hPR, hP]; omega)
    rwa [heq] at hc
  by_cases hlarge : 28 ≤ n
  · exact h2 V G u v a b c hTF hlarge heLo heHi hmom hmom' hind hC5 hpair hquad
      hcub hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem strongCut
  · exact h1 n #A #B #R abEdges x y z (by omega) hcard hloNat hhiNat
      hAd hBd hAc hBc hstar hcab hresHi hcover hres hlowE hhighE hcross.1 hcross.2
      hAR hBR hRA hRB hABcut hBAcut hABroot hBAroot hRAroot hRBroot rootCut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
