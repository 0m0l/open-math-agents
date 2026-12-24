import OMAReductions.R_Erdos128_erdos_128_R3
import Mathlib
/-
# Sparse halves for balanced three-colour models by a four-cycle second moment

In a triangle-free graph with three equal independent colour classes, suppose each
vertex has exactly r neighbours of each other colour. At every order and valency,
an actual floor-half spans at most 19 n²/1000 edges. No transitivity is assumed.
This includes Cayley graphs whose three independent classes are the fibres of a
homomorphism onto C₃, without commutativity or normality of the connection set.
A uniformly thinned model, with any missing edges, remains covered. On arbitrary
n-vertex graphs the 1/50 bound survives n²/1000 added edges, or n²/500 for even n.

Take both opposite neighbourhoods of a root v; they form an independent set.
Within its own colour, discount vertices in proportion to their number of common
neighbours with v. Double counting four-cycles across the opposite nonedges and
applying Cauchy–Schwarz finds a root with large enough second moment. The proof
uses a rational scalar bound and zero-loss finite rounding; the irrational maximum
of the underlying one-variable envelope is not asserted as a formal theorem.
The two residuals distinguish properly equitably colourable graphs from those with
only unequal proper three-colourings, in both cases outside the one-sided edit zone.

Credit: @connoranderson for the merged proper-three-colour parent (#35127), @iskamag
for the induced-edge sum (#1798), @bigdegenenergy for the merged rational rounding
argument (#260573). The moment argument above is our own; no priority or full
solution of unrestricted Erdős #128 is claimed.
-/
namespace OMA.R_Erdos128_erdos_128_R3_H1_R3
open SimpleGraph Finset

namespace RadiusSparse
open Finset SimpleGraph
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

theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) (L:ℚ) (hL:0≤L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℚ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℚ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=OMA.R_Erdos128_erdos_128_R3.two_mul_induce_edgeSet_ncard G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ):=by
      exact_mod_cast OMA.R_Erdos128_erdos_128_R3.two_mul_induce_edgeSet_ncard G S
    linarith [hSQ,hy_edge,hedge]
end RadiusSparse

namespace HexSides
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R3 (two_mul_induce_edgeSet_ncard)
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V]
theorem partition_sum (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V):
    2*(G.induce (S:Set V)).edgeSet.ncard+(∑u∈S, (Sᶜ.filter (G.Adj u)).card)
      =∑u∈S, G.degree u :=by
  rw[two_mul_induce_edgeSet_ncard,←sum_add_distrib]
  apply sum_congr rfl;intro u _
  rw[←card_union_of_disjoint (show Disjoint (S.filter (G.Adj u)) (Sᶜ.filter (G.Adj u)) from
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_compl_right),←filter_union,Finset.union_compl]
  rw[←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
theorem interchange (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V):
    (∑u∈S,(Sᶜ.filter (G.Adj u)).card)=(∑v∈Sᶜ,(S.filter (G.Adj v)).card):=by
  simp_rw[card_filter];rw[sum_comm];apply sum_congr rfl;intro v _
  apply sum_congr rfl;intro u _;simp[G.adj_comm]
theorem regular_sides (G:SimpleGraph V) [DecidableRel G.Adj] (k:ℕ)(deg:∀v,G.degree v=k)
    (S:Finset V)(bal:2*S.card=Fintype.card V):
    (G.induce (S:Set V)).edgeSet.ncard=(G.induce ((Sᶜ:Finset V):Set V)).edgeSet.ncard:=by
  have t:=partition_sum G S
  have u:=partition_sum G Sᶜ
  simp only [compl_compl] at u
  rw[interchange G S]at t
  have cards:=Finset.card_compl S
  have same:S.card=Sᶜ.card:=by omega
  simp only[deg,sum_const,nsmul_eq_mul]at t u
  rw[same]at t
  omega
theorem both_le (G:SimpleGraph V) [DecidableRel G.Adj](S:Finset V):
    (G.induce (S:Set V)).edgeSet.ncard+(G.induce ((Sᶜ:Finset V):Set V)).edgeSet.ncard≤G.edgeSet.ncard:=by
  have t:=partition_sum G S;have u:=partition_sum G Sᶜ
  have v: (∑x∈S,G.degree x)+(∑x∈Sᶜ,G.degree x)=∑x,G.degree x:=by rw[←sum_union disjoint_compl_right,Finset.union_compl]
  have z:=G.sum_degrees_eq_twice_card_edges
  have p:G.edgeSet.ncard=G.edgeFinset.card:=by rw [SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
  omega
omit [DecidableEq V] in
theorem induced_diff (G H:SimpleGraph V)(S:Finset V) :
    (G.induce (S:Set V)).edgeSet.ncard ≤ (H.induce (S:Set V)).edgeSet.ncard+
      ((G\H).induce (S:Set V)).edgeSet.ncard:=by
  have e: (G\H).induce (S:Set V)=(G.induce (S:Set V))\(H.induce (S:Set V)):=by ext;rfl
  rw[e,SimpleGraph.edgeSet_sdiff,add_comm]
  exact Set.ncard_le_ncard_sdiff_add_ncard _ _
end
end HexSides
namespace TernarySubmit
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem natural (H:SimpleGraph V)(tri:H.CliqueFree 3)(k r:ℕ)(e:Fin 3 × Fin k ≃ V)
    (indep:∀a i j,¬H.Adj (e (a,i)) (e (a,j)))
    (reg:∀a b:Fin 3,a≠b→∀i:Fin k,({j:Fin k|H.Adj (e (a,i)) (e (b,j))}:Set (Fin k)).ncard=r):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 1000*(H.induce (S:Set V)).edgeSet.ncard≤19*(Fintype.card V)^2:=by
  classical
  let bill {I:Type} [Fintype I]  (A:I→I→ℚ) (u v:I→ℚ):ℚ:=∑i,∑j,A i j*u i*v j
  have zeroOne (z:ℚ)(h:z=0∨z=1):0≤z∧z≤1:=by rcases h with rfl|rfl <;> norm_num
  let Role (I:Type):=I ⊕ (I ⊕ I)
  let plan {I:Type}(f g h:I→ℚ):Role I→ℚ:=Sum.elim f (Sum.elim g h)
  let block {I:Type}(A B C:I→I→ℚ):Role I→Role I→ℚ
    | .inl i,.inr (.inl j)=>A i j
    | .inr (.inl j),.inl i=>A i j
    | .inr (.inl j),.inr (.inr k)=>B j k
    | .inr (.inr k),.inr (.inl j)=>B j k
    | .inr (.inr k),.inl i=>C k i
    | .inl i,.inr (.inr k)=>C k i
    | _,_=>0
  have transpose {I:Type}[Fintype I](M:I→I→ℚ)(f g:I→ℚ):
      (∑j,∑i,M i j*g j*f i)=bill M f g:=by
    unfold bill;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  have blockBill {I:Type}[Fintype I](A B C:I→I→ℚ)(f g h:I→ℚ):
      (∑s:Role I,∑t:Role I,block A B C s t*plan f g h s*plan f g h t)=
      2*(bill A f g+bill B g h+bill C h f):=by
    simp only [Role,Fintype.sum_sum_type,block,plan,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,
        Finset.sum_add_distrib,zero_add,add_zero]
    rw[transpose C h f,transpose A f g,transpose B g h]
    change _=2*((∑i,∑j,A i j*f i*g j)+(∑i,∑j,B i j*g i*h j)+(∑i,∑j,C i j*h i*f j))
    unfold bill;ring
  have uniformGath {V U:Type}[Fintype V][Fintype U][DecidableEq U](F:V→U)(m:ℕ)
      (fib:∀s,(univ.filter fun v=>F v=s).card=m)(p:U→ℚ): (∑v,p (F v))=(m:ℚ)*∑s,p s:=by
    calc _ = ∑v:V,∑s:U,if F v=s then p s else 0:=by simp
         _ = ∑s:U,∑v:V,if F v=s then p s else 0:=sum_comm
         _ = _:=by rw[mul_sum];apply sum_congr rfl;intro s _;rw[←sum_filter];simp[fib]
  have uniformGath₂ {V U:Type}[Fintype V][Fintype U][DecidableEq U](F:V→U)(m:ℕ)
      (fib:∀s,(univ.filter fun v=>F v=s).card=m)(E:U→U→ℚ):
      (∑u,∑v,E (F u) (F v))=(m:ℚ)^2*(∑s,∑t,E s t):=by
    simp_rw[uniformGath F m fib (E (F _))];rw[←mul_sum,uniformGath F m fib (fun s=>∑t,E s t)];ring
  let common {I:Type} [Fintype I]  (A:I→I→ℚ)(x y:I):ℚ:=∑z,A x z*A y z
  let cross {I:Type} [Fintype I]  (A C:I→I→ℚ)(x y:I):ℚ:=∑v,A v x*C v y
  have interchange {I:Type} [Fintype I]  (F:I→I→I→I→ℚ):
      (∑v,∑i,∑j,∑k,F v i j k)=(∑j,∑k,∑v,∑i,F v i j k):=by
    calc _ = ∑v,∑j,∑i,∑k,F v i j k:=by apply sum_congr rfl;intro v _;rw[sum_comm]
         _ = ∑j,∑v,∑i,∑k,F v i j k:=sum_comm
         _ = ∑j,∑v,∑k,∑i,F v i j k:=by apply sum_congr rfl;intro j _;apply sum_congr rfl;intro v _;rw[sum_comm]
         _ = _:=by apply sum_congr rfl;intro j _;rw[sum_comm]
  have rectangles {I:Type} [Fintype I]  (A C:I→I→ℚ):
      (∑v,∑i,common A v i*common C v i)=(∑j,∑k,(cross A C j k)^2):=by
    simp only [common,cross,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw[interchange]
    conv_lhs => rw[sum_comm]
    apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _
    apply sum_congr rfl;intro v _;apply sum_congr rfl;intro i _;ring
  have rowCross {I:Type} [Fintype I]  (A C:I→I→ℚ)(r:ℚ)(ar:∀v,∑i,A v i=r)(cr:∀v,∑i,C v i=r):
      (∑q,∑z,cross A C q z)=(Fintype.card I:ℚ)*r^2:=by
    unfold cross
    have t(q:I):(∑z,∑v,A v q*C v z)=∑v,A v q*r:=by rw[sum_comm];simp_rw[←mul_sum,cr]
    simp_rw[t];rw[sum_comm];simp_rw[←sum_mul,ar];simp[pow_two];ring
  have cauchyNonedges {I:Type} [Fintype I]  (A B C:I→I→ℚ)(r:ℚ)(ar:∀v,∑i,A v i=r)(cr:∀v,∑i,C v i=r)
      (br:∀q,∑j,B q j=r)(bits:∀q j,B q j=0∨B q j=1)
      (triangle:∀v q z,A v q*C v z*B q z=0):
      ((Fintype.card I:ℚ)*r^2)^2≤
         ((Fintype.card I:ℚ)*((Fintype.card I:ℚ)-r))*(∑q,∑z,(cross A C q z)^2):=by
    have van(q z:I):cross A C q z*B q z=0:=by unfold cross;rw[sum_mul];simp_rw[triangle];simp
    have mask(q z:I):cross A C q z*(1-B q z)=cross A C q z:=by rw[mul_sub,mul_one,van,sub_zero]
    have bi(q z:I):(1-B q z)^2=1-B q z:=by rcases bits q z with h|h <;> simp[h]
    have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset (I×I)) (fun e=>cross A C e.1 e.2) (fun e=>1-B e.1 e.2)
    simp only [Fintype.sum_prod_type,mask,bi] at h
    simp_rw[sum_sub_distrib,br] at h
    rw[rowCross A C r ar cr]at h
    calc _ ≤ _:=h
         _ = _:=by simp;ring
  have largeSecond {I:Type} [Fintype I]  (A B C:I→I→ℚ)(r:ℚ)(hr:0<r)(size:2*r≤(Fintype.card I:ℚ))
      (ar:∀v,∑i,A v i=r)(cr:∀v,∑i,C v i=r)(br:∀q,∑j,B q j=r)(bits:∀q j,B q j=0∨B q j=1)
      (triangle:∀v q z,A v q*C v z*B q z=0):
      ∃v,4*r^4/((Fintype.card I:ℚ)-r)≤∑i,(common A v i+common C v i)^2:=by
    let k:ℚ:=Fintype.card I
    have kp:0<k:=by dsimp[k];linarith
    have kr:0<k-r:=by dsimp[k];linarith
    have bound:=cauchyNonedges A B C r ar cr br bits triangle
    change (k*r^2)^2≤(k*(k-r))*_ at bound
    have pos:k*r^4/(k-r)≤∑q,∑z,(cross A C q z)^2:=by
      apply (div_le_iff₀ kr).2
      apply le_of_mul_le_mul_left (a:=k) _ kp
      nlinarith only[bound]
    have v:4*(∑v,∑i,common A v i*common C v i)≤∑v,∑i,(common A v i+common C v i)^2:=by
      rw[mul_sum];apply sum_le_sum;intro v _;rw[mul_sum];apply sum_le_sum;intro i _
      nlinarith only[sq_nonneg (common A v i-common C v i)]
    rw[rectangles]at v
    have nonempty:Nonempty I:=Fintype.card_pos_iff.mp (by dsimp[k] at kp;exact_mod_cast kp)
    by_contra! h
    have less:(∑v,∑i,(common A v i+common C v i)^2)<∑_v:I,4*r^4/(k-r):=
      sum_lt_sum_of_nonempty univ_nonempty (fun v _=>h v)
    simp only[sum_const,card_univ,nsmul_eq_mul]at less
    change _<k*(4*r^4/(k-r)) at less
    rw[show k*(4*r^4/(k-r))=4*(k*r^4/(k-r)) by ring]at less
    linarith
  have commonRows {I:Type} [Fintype I]  (A:I→I→ℚ)(r:ℚ)(rows:∀i,∑j,A i j=r)(cols:∀j,∑i,A i j=r)(v:I):
      ∑i,common A v i=r^2:=by
    unfold common;rw[sum_comm];simp_rw[←mul_sum,cols];rw[←sum_mul,rows];ring
  have commonBox {I:Type} [Fintype I]  (A:I→I→ℚ)(r:ℚ)(row:∀i,∑j,A i j=r)(bits:∀i j,A i j=0∨A i j=1)(v i:I):
      0≤common A v i ∧ common A v i≤r:=by
    constructor
    · apply sum_nonneg;intro j _;exact mul_nonneg (zeroOne _ (bits _ _)).1 (zeroOne _ (bits _ _)).1
    · rw[←row v];apply sum_le_sum;intro j _
      exact mul_le_of_le_one_right (zeroOne _ (bits _ _)).1 (zeroOne _ (bits _ _)).2
  have triangleBills {I:Type} [Fintype I]  (A B C:I→I→ℚ)(tri:∀v q z,A v q*C v z*B q z=0)(v:I)(f:I→ℚ):
      bill A f (A v)+bill B (A v) (C v)+bill (fun z i=>C i z) (C v) f=
        ∑i,f i*(common A v i+common C v i):=by
    have edge (M:I→I→ℚ):bill M f (M v) = ∑i,f i*common M v i:=by
      unfold bill common;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
    have nob:bill B (A v) (C v)=0:=by
      have e(j k:I):B j k*A v j*C v k=0:=by rw[←tri v j k];ring
      simp[bill,e]
    have swap:bill (fun z i=>C i z) (C v) f=bill C f (C v):=transpose C f (C v)
    rw[nob,add_zero,swap,edge,edge,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
  have nineteen (x:ℚ)(lo:1/4≤x)(hi:x≤1/2):
      3*x^2*(1-2*x)/(1-x)≤171/1000:=by
    apply(div_le_iff₀ (show 0<1-x by linarith)).2
    have u:0≤(6000*x+1320)*(x-9/25)^2:=mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith only[u,lo]
  have scaleNineteen (k r:ℚ)(rp:0<r)(small:k≤4*r)(large:2*r≤k):
      3*r^2*(k-2*r)/(k-r)≤19*(3*k)^2/1000:=by
    have kp:0<k:=by linarith
    have kr:0<k-r:=by linarith
    have d0:1/4≤r/k:=(le_div_iff₀ kp).2 (by linarith)
    have d1:r/k≤1/2:=(div_le_iff₀ kp).2 (by linarith)
    have h:=mul_le_mul_of_nonneg_right (nineteen (r/k) d0 d1) (sq_nonneg k)
    calc _ = (3*(r/k)^2*(1-2*(r/k))/(1-r/k))*k^2:=by field_simp [kp.ne',kr.ne']
         _ ≤ _:=by linarith only[h]

  have weightedPlan {I:Type} [Fintype I]  (A B C:I→I→ℚ)(r:ℚ)(rp:0<r)(small:(Fintype.card I:ℚ)≤4*r)
      (large:2*r≤(Fintype.card I:ℚ))(ar:∀v,∑i,A v i=r)(ac:∀i,∑v,A v i=r)
      (cr:∀v,∑i,C v i=r)(cc:∀i,∑v,C v i=r)(br:∀q,∑j,B q j=r)
      (ab:∀i j,A i j=0∨A i j=1)(bb:∀i j,B i j=0∨B i j=1)(cb:∀i j,C i j=0∨C i j=1)
      (tri:∀v q z,A v q*C v z*B q z=0):
      ∃f g h:I→ℚ,(∀i,0≤f i∧f i≤1) ∧ (∀i,0≤g i∧g i≤1) ∧ (∀i,0≤h i∧h i≤1) ∧
        (∑i,f i)+(∑i,g i)+(∑i,h i)=3*(Fintype.card I:ℚ)/2 ∧
        bill A f g+bill B g h+bill (fun z i=>C i z) h f≤19*(3*(Fintype.card I:ℚ))^2/1000:=by
    let k:ℚ:=Fintype.card I
    have kr:0<k-r:=by dsimp[k];linarith
    obtain ⟨v,vcheap⟩:=largeSecond A B C r rp large ar cr br bb tri
    let M:I→ℚ:=fun i=>common A v i+common C v i
    have sumM:(∑i,M i)=2*r^2:=by dsimp[M];rw[sum_add_distrib,commonRows A r ar ac,commonRows C r cr cc];ring
    have box(i:I):0≤M i ∧ M i≤2*r:=by have t:=commonBox A r ar ab v i;have u:=commonBox C r cr cb v i;dsimp[M];constructor <;> linarith
    let θ:ℚ:=(4*r-k)/(4*r^2)
    have θ₀:0≤θ:=div_nonneg (by dsimp[k];linarith) (by positivity)
    have θ2:θ*(2*r)≤1:=by dsimp[θ];rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)];dsimp[k];nlinarith only[mul_le_mul_of_nonneg_right large rp.le]
    let f:I→ℚ:=fun i=>1-θ*M i
    have cost:bill A f (A v)+bill B (A v) (C v)+bill (fun z i=>C i z) (C v) f=
        2*r^2-θ*∑i,(M i)^2:=by
      rw[triangleBills A B C tri];change (∑i,(1-θ*M i)*M i)=_
      simp_rw[show ∀i,(1-θ*M i)*M i=M i-θ*(M i)^2 by intro i;ring]
      rw[sum_sub_distrib,sumM,mul_sum]
    refine ⟨f,A v,C v,fun i=>?_,fun i=>zeroOne _ (ab _ _),fun i=>zeroOne _ (cb _ _),?_,?_⟩
    · dsimp[f];constructor
      · have h:θ*M i≤1:=le_trans (mul_le_mul_of_nonneg_left (box i).2 θ₀) θ2;linarith
      · have h:=mul_nonneg θ₀ (box i).1;linarith
    · dsimp[f];rw[sum_sub_distrib,←mul_sum,sumM,ar,cr];simp only[sum_const,card_univ,nsmul_eq_mul,mul_one];change k-θ*(2*r^2)+r+r=3*k/2
      dsimp[θ];field_simp [rp.ne'];ring
    · rw[cost]
      change 4*r^4/(k-r)≤∑i,(M i)^2 at vcheap
      calc 2*r^2-θ*(∑i,(M i)^2)≤2*r^2-θ*(4*r^4/(k-r)):=sub_le_sub_left (mul_le_mul_of_nonneg_left vcheap θ₀) _
           _ = 3*r^2*(k-2*r)/(k-r):=by dsimp[θ];field_simp [rp.ne',kr.ne'];ring
           _ ≤ _:=scaleNineteen k r rp small large
  have degreeLimit {I:Type} [Fintype I]  [Nonempty I](A B C:I→I→ℚ)(r:ℚ)(ac:∀i,∑v,A v i=r)(cc:∀i,∑v,C v i=r)
      (br:∀q,∑j,B q j=r)(ab:∀i j,A i j=0∨A i j=1)(bb:∀i j,B i j=0∨B i j=1)
      (cb:∀i j,C i j=0∨C i j=1)(tri:∀v q z,A v q*C v z*B q z=0):2*r≤(Fintype.card I:ℚ):=by
    by_cases rr:r=0
    · simp[rr]
    obtain ⟨q⟩:=‹Nonempty I›
    have ez:∃z,B q z=1:=by
      by_contra! h
      have zz(z:I):B q z=0:=(bb q z).resolve_right (h z)
      have e:=br q;simp[zz]at e;exact rr e.symm
    obtain ⟨z,one⟩:=ez
    have twoBits(x y:ℚ)(a:x=0∨x=1)(b:y=0∨y=1)(t:x*y=0):x+y≤1:=by
      rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> norm_num at *
    have atMost(v:I):A v q+C v z≤1:=twoBits _ _ (ab _ _) (cb _ _) (by simpa only[one,mul_one] using tri v q z)
    have u:(∑v,(A v q+C v z))≤∑_v:I,(1:ℚ):=sum_le_sum (fun v _=>atMost v)
    rw[sum_add_distrib,ac,cc]at u;simp at u;linarith
  have allPlan {I:Type} [Fintype I]  (A B C:I→I→ℚ)(r:ℕ)(large:2*(r:ℚ)≤(Fintype.card I:ℚ))
      (ar:∀v,∑i,A v i=r)(ac:∀i,∑v,A v i=r)(cr:∀v,∑i,C v i=r)(cc:∀i,∑v,C v i=r)(br:∀q,∑j,B q j=r)
      (ab:∀i j,A i j=0∨A i j=1)(bb:∀i j,B i j=0∨B i j=1)(cb:∀i j,C i j=0∨C i j=1)
      (tri:∀v q z,A v q*C v z*B q z=0):
      ∃f g h:I→ℚ,(∀i,0≤f i∧f i≤1) ∧ (∀i,0≤g i∧g i≤1) ∧ (∀i,0≤h i∧h i≤1) ∧
        (∑i,f i)+(∑i,g i)+(∑i,h i)=3*(Fintype.card I:ℚ)/2 ∧
        bill A f g+bill B g h+bill (fun z i=>C i z) h f≤19*(3*(Fintype.card I:ℚ))^2/1000:=by
    by_cases small:(Fintype.card I:ℚ)≤4*r ∧ 0<(r:ℚ)
    · exact weightedPlan A B C r small.2 small.1 large ar ac cr cc br ab bb cb tri
    have low:4*(r:ℚ)≤(Fintype.card I:ℚ):=by
      by_cases zero:r=0
      · rw[zero];simp
      · have p:(0:ℚ)<r:=by exact_mod_cast Nat.pos_of_ne_zero zero
        exact le_of_not_ge (fun h=>small ⟨h,p⟩)
    refine ⟨fun _=>0,fun _=>1,fun _=>1/2,by simp,by simp,by norm_num,?_,?_⟩
    · simp;ring
    · simp only[bill,mul_zero,mul_one,sum_const_zero,zero_add,add_zero]
      simp_rw[←sum_mul,br];simp only[sum_const,card_univ,nsmul_eq_mul]
      have k0:0≤(Fintype.card I:ℚ):=by positivity
      nlinarith only[mul_le_mul_of_nonneg_right low k0,sq_nonneg (Fintype.card I:ℚ)]
  have pull {I:Type}[Fintype I][DecidableEq I](H:SimpleGraph V)(F:V→Role I)(m:ℕ)
      (fib:∀s,(univ.filter fun v=>F v=s).card=m)(A B C:I→I→ℚ)
      (map:∀u v,H.Adj u v → block A B C (F u) (F v)=1)(bn:∀s t,0≤block A B C s t)
      (f g h:I→ℚ)(fb:∀i,0≤f i∧f i≤1)(gb:∀i,0≤g i∧g i≤1)(hb:∀i,0≤h i∧h i≤1)
      (mass:(∑i,f i)+(∑i,g i)+(∑i,h i)=3*(Fintype.card I:ℚ)/2)
      (price:bill A f g+bill B g h+bill C h f≤19*(3*(Fintype.card I:ℚ))^2/1000):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ 1000*(H.induce (S:Set V)).edgeSet.ncard≤19*(Fintype.card V)^2:=by
    classical
    let p:=plan f g h
    have pb(s:Role I):0≤p s∧p s≤1:=by rcases s with i|i;exact fb i;rcases i with i|i;exact gb i;exact hb i
    have size:(Fintype.card V:ℚ)=(m:ℚ)*(3*(Fintype.card I:ℚ)):=by
      have u:=uniformGath F m fib (fun _=>1)
      simp[Role] at u;nlinarith only[u]
    have sumP:(∑s:Role I,p s)=3*(Fintype.card I:ℚ)/2:=by simpa [Role,p,plan,Fintype.sum_sum_type,add_assoc] using mass
    have pulled:(∑v,p (F v))=(Fintype.card V:ℚ)/2:=by rw[uniformGath F m fib p,sumP,size];ring
    have bounded (u v:V):(if H.Adj u v then p (F u)*p (F v) else 0)≤block A B C (F u) (F v)*p (F u)*p (F v):=by
      by_cases edge:H.Adj u v
      · simp[edge,map u v edge]
      · simp only[edge,if_false];exact mul_nonneg (mul_nonneg (bn _ _) (pb _).1) (pb _).1
    have energy:(∑u,∑v,if H.Adj u v then p (F u)*p (F v) else 0)≤2*(19*(Fintype.card V:ℚ)^2/1000):=by
      calc _ ≤ ∑u,∑v,block A B C (F u) (F v)*p (F u)*p (F v):=by apply sum_le_sum;intro u _;exact sum_le_sum fun v _=>bounded u v
           _ = (m:ℚ)^2*(2*(bill A f g+bill B g h+bill C h f)):=by
             rw[uniformGath₂ F m fib (fun s t=>block A B C s t*p s*p t),blockBill]
           _ ≤ _:=by rw[size];nlinarith only[mul_le_mul_of_nonneg_right price (sq_nonneg (m:ℚ))]
    obtain ⟨S,sk,se⟩:=RadiusSparse.round_to H (fun v=>p (F v)) (19*(Fintype.card V:ℚ)^2/1000) (by positivity) (fun v=>pb _) pulled.ge energy
    exact ⟨S,sk,by exact_mod_cast (show (1000:ℚ)*(H.induce (S:Set V)).edgeSet.ncard≤19*(Fintype.card V:ℚ)^2 by linarith)⟩

  by_cases zero:k=0
  · subst k;have sz:Fintype.card V=0:=by rw[←Fintype.card_congr e];simp
    have z:=OMA.R_Erdos128_erdos_128_R3.two_mul_induce_edgeSet_ncard H (∅:Finset V)
    simp only[sum_empty] at z
    exact ⟨∅,by simp[sz],by rw[sz];omega⟩
  let _:NeZero k:=⟨zero⟩
  let J:Role (Fin k) ≃ Fin 3 × Fin k:={
    toFun:=Sum.elim (fun i=>(0,i)) (Sum.elim (fun i=>(1,i)) (fun i=>(2,i)))
    invFun:=fun x=>if x.1=0 then .inl x.2 else if x.1=1 then .inr (.inl x.2) else .inr (.inr x.2)
    left_inv:=by rintro (i|(i|i)) <;> simp
    right_inv:=by rintro ⟨a,i⟩;fin_cases a <;> simp}
  let E:=J.trans e
  let M:Fin 3→Fin 3→Fin k→Fin k→ℚ:=fun a b i j=>if H.Adj (e (a,i)) (e (b,j)) then 1 else 0
  have rows(a b:Fin 3)(ne:a≠b)(i:Fin k):∑j,M a b i j=(r:ℚ):=by
    have g:=reg a b ne i
    rw[Set.ncard_eq_toFinset_card']at g
    have s:({j:Fin k|H.Adj (e (a,i)) (e (b,j))}:Set (Fin k)).toFinset=univ.filter (fun j=>H.Adj (e (a,i)) (e (b,j))):=by ext;simp
    rw[s]at g;dsimp[M];rw[←sum_filter];simp[g]
  have sy(a b:Fin 3)(i j:Fin k):M a b i j=M b a j i:=by dsimp[M];rw[H.adj_comm]
  have cols(a b:Fin 3)(ne:a≠b)(j:Fin k):∑i,M a b i j=(r:ℚ):=by simp_rw[sy a b];exact rows b a ne.symm j
  have bits(a b:Fin 3)(i j:Fin k):M a b i j=0∨M a b i j=1:=by dsimp[M];split_ifs <;> simp
  have noTri(i j l:Fin k):M 0 1 i j*M 0 2 i l*M 1 2 j l=0:=by
    dsimp[M]
    split_ifs with a c b
    all_goals first | exact (H.isIndepSet_neighborSet_of_triangleFree tri (e (0,i)) a c b.ne b).elim | norm_num
  have rac:=cols 0 1 (by decide)
  have rcc:=cols 0 2 (by decide)
  have rbr:=rows 1 2 (by decide)
  have big:=degreeLimit (M 0 1) (M 1 2) (M 0 2) r rac rcc rbr (bits 0 1) (bits 1 2) (bits 0 2) noTri
  obtain ⟨f,g,h,fb,gb,hb,hm,exp⟩:=allPlan (M 0 1) (M 1 2) (M 0 2) r big (rows 0 1 (by decide)) rac (rows 0 2 (by decide)) rcc rbr (bits 0 1) (bits 1 2) (bits 0 2) noTri
  have fib(s:Role (Fin k)):(univ.filter (fun v=>E.symm v=s)).card=1:=by
    have eq:univ.filter (fun v=>E.symm v=s)={E s}:=by ext v;simp[Equiv.symm_apply_eq]
    simp[eq]
  let A:=M 0 1;let B:=M 1 2;let C:=fun z i=>M 0 2 i z
  have map0(s t:Role (Fin k))(edge:H.Adj (E s) (E t)):block A B C s t=1:=by
    rcases s with i|(i|i) <;> rcases t with j|(j|j)
    all_goals simp only[E,J,Equiv.trans_apply,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr] at edge
    all_goals first | exact (indep _ _ _ edge).elim | simpa [block,A,B,C,M] using edge | simpa [block,A,B,C,M] using edge.symm
  have map(u v:V)(ed:H.Adj u v):block A B C (E.symm u) (E.symm v)=1:=map0 _ _ (by simpa using ed)
  have bn(s t:Role (Fin k)):0≤block A B C s t:=by
    rcases s with i|(i|i) <;> rcases t with j|(j|j) <;> simp[block,A,B,C,M] <;> split_ifs <;> norm_num
  exact pull H E.symm 1 fib A B C map bn f g h fb gb hb hm exp
end
end TernarySubmit
namespace TernarySubmit
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem modelDegree (H:SimpleGraph V)(k r:ℕ)(e:Fin 3 × Fin k ≃ V)
    (indep:∀a i j,¬H.Adj (e (a,i)) (e (a,j)))
    (reg:∀a b:Fin 3,a≠b→∀i:Fin k,({j:Fin k|H.Adj (e (a,i)) (e (b,j))}:Set (Fin k)).ncard=r)
    (v:V): (H.neighborSet v).ncard=2*r:=by
  classical
  obtain ⟨⟨a,i⟩,rfl⟩:=e.surjective v
  have row(b:Fin 3):(∑j:Fin k,if H.Adj (e (a,i)) (e (b,j)) then 1 else 0)=(if b=a then 0 else r):=by
    by_cases h:b=a
    · subst b;simp[indep]
    · have u:=reg a b (Ne.symm h) i;rw[Set.ncard_eq_toFinset_card']at u
      have eq:({j:Fin k|H.Adj (e (a,i)) (e (b,j))}:Set (Fin k)).toFinset=univ.filter (fun j=>H.Adj (e (a,i)) (e (b,j))):=by ext;simp
      rw[eq]at u;rw[←sum_filter];simp[h,u]
  rw[←H.coe_neighborFinset,Set.ncard_coe_finset,H.neighborFinset_eq_filter,card_filter]
  rw[←Equiv.sum_comp e (fun v=>if H.Adj (e (a,i)) v then 1 else 0),Fintype.sum_prod_type]
  simp_rw[row]
  have conv(b:Fin 3):(if b=a then 0 else r)=(if b≠a then r else 0):=by by_cases t:b=a <;> simp[t]
  simp_rw[conv];rw[←sum_filter]
  have eq:univ.filter (fun b:Fin 3=>b≠a)=univ.erase a:=by ext b;simp
  rw[eq];simp
/-- For even order complementary bisections match on the regular model, so only half the one-sided edit budget must be charged. Odd order works with the undoubled budget. -/
theorem edit (G H:SimpleGraph V)(tri:H.CliqueFree 3)(k r:ℕ)(e:Fin 3 × Fin k ≃ V)
    (indep:∀a i j,¬H.Adj (e (a,i)) (e (a,j)))
    (reg:∀a b:Fin 3,a≠b→∀i:Fin k,({j:Fin k|H.Adj (e (a,i)) (e (b,j))}:Set (Fin k)).ncard=r)
    (budget:1000*(G.edgeSet\H.edgeSet).ncard≤Fintype.card V^2 ∨
        (2∣Fintype.card V ∧ 500*(G.edgeSet\H.edgeSet).ncard≤Fintype.card V^2)):
    ∃A:Set V,2*A.ncard+1≥Fintype.card V ∧ 50*(G.induce A).edgeSet.ncard≤Fintype.card V^2:=by
  classical
  obtain ⟨S,hs,cost⟩:=natural H tri k r e indep reg
  have dl:=HexSides.induced_diff G H S
  have sum:=HexSides.both_le (G\H) S
  rw[SimpleGraph.edgeSet_sdiff]at sum
  rcases budget with budget|⟨even,budget⟩
  · exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,hs];omega,by omega⟩
  · have eq:2*S.card=Fintype.card V:=by omega
    have deg(x:V):H.degree x=2*r:=by have d:=modelDegree H k r e indep reg x;rw[←H.coe_neighborFinset,Set.ncard_coe_finset]at d;exact d
    have hc:=HexSides.regular_sides H (2*r) deg S eq
    have dr:=HexSides.induced_diff G H Sᶜ
    by_cases l:50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2
    · exact ⟨(S:Set V),by rw[Set.ncard_coe_finset];omega,l⟩
    · exact ⟨((Sᶜ:Finset V):Set V),by rw[Set.ncard_coe_finset,Finset.card_compl];omega,by omega⟩
end
end TernarySubmit

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (¬ (∃ (H:SimpleGraph V) (k r:ℕ) (e:Fin 3 × Fin k ≃ V), H.CliqueFree 3 ∧
      (∀ a i j, ¬ H.Adj (e (a,i)) (e (a,j))) ∧
      (∀ a b:Fin 3, a≠b → ∀ i:Fin k, ({j:Fin k | H.Adj (e (a,i)) (e (b,j))}:Set (Fin k)).ncard=r) ∧
      500*(G.edgeSet\H.edgeSet).ncard≤(Fintype.card V)^2)) →
    (∃ (k:ℕ) (e:Fin 3 × Fin k ≃ V), ∀ a i j, ¬ G.Adj (e (a,i)) (e (a,j))) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (¬ (∃ (H:SimpleGraph V) (k r:ℕ) (e:Fin 3 × Fin k ≃ V), H.CliqueFree 3 ∧
      (∀ a i j, ¬ H.Adj (e (a,i)) (e (a,j))) ∧
      (∀ a b:Fin 3, a≠b → ∀ i:Fin k, ({j:Fin k | H.Adj (e (a,i)) (e (b,j))}:Set (Fin k)).ncard=r) ∧
      500*(G.edgeSet\H.edgeSet).ncard≤(Fintype.card V)^2)) →
    (¬ (∃ (k:ℕ) (e:Fin 3 × Fin k ≃ V), ∀ a i j, ¬ G.Adj (e (a,i)) (e (a,j)))) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3.H1 :=by
  intro balanced unequal V _ G tri even4 col expandProp perfect robust
  classical
  by_contra absent
  have far:¬(∃ (H:SimpleGraph V) (k r:ℕ) (e:Fin 3 × Fin k ≃ V), H.CliqueFree 3 ∧
      (∀ a i j, ¬ H.Adj (e (a,i)) (e (a,j))) ∧
      (∀ a b:Fin 3, a≠b → ∀ i:Fin k, ({j:Fin k | H.Adj (e (a,i)) (e (b,j))}:Set (Fin k)).ncard=r) ∧
      500*(G.edgeSet\H.edgeSet).ncard≤(Fintype.card V)^2):=by
    rintro ⟨H,k,r,e,ht,indep,reg,cost⟩
    exact absent (TernarySubmit.edit G H ht k r e indep reg (Or.inr ⟨by omega,cost⟩))
  by_cases eq:(∃ (k:ℕ) (e:Fin 3 × Fin k ≃ V), ∀ a i j, ¬ G.Adj (e (a,i)) (e (a,j)))
  · exact absent (balanced V G tri even4 col expandProp perfect robust far eq)
  · exact absent (unequal V G tri even4 col expandProp perfect robust far eq)
end OMA.R_Erdos128_erdos_128_R3_H1_R3
