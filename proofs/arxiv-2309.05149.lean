import OMAStatements.S_arxiv_2309_05149
import Mathlib

open scoped BigOperators
open Filter Finset

namespace ArxivMN
open OMA.S_arxiv_2309_05149

noncomputable def bv (b : Bool) : ℝ := if b then 1 else 0

lemma bv_nonneg (b : Bool) : 0 ≤ bv b := by unfold bv; split_ifs <;> norm_num

lemma bv_le_one (b : Bool) : bv b ≤ 1 := by unfold bv; split_ifs <;> norm_num

section General
variable {I : Type*} [Fintype I]

lemma weight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ weight p b := by
  unfold weight; split_ifs <;> linarith

lemma expectation_add (p : ℝ) (f h : (I → Bool) → ℝ) :
    expectation p (fun g => f g + h g) = expectation p f + expectation p h := by
  unfold expectation; simp only [mul_add, Finset.sum_add_distrib]

lemma expectation_const_mul (p c : ℝ) (f : (I → Bool) → ℝ) :
    expectation p (fun g => c * f g) = c * expectation p f := by
  unfold expectation; rw [Finset.mul_sum]; congr 1; ext g; ring

lemma expectation_sum {J : Type*} (p : ℝ) (s : Finset J) (f : J → (I → Bool) → ℝ) :
    expectation p (fun g => ∑ j ∈ s, f j g) = ∑ j ∈ s, expectation p (f j) := by
  unfold expectation; simp only [Finset.mul_sum]; exact Finset.sum_comm

lemma expectation_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f h : (I → Bool) → ℝ}
    (hfh : ∀ g, f g ≤ h g) : expectation p f ≤ expectation p h := by
  unfold expectation
  apply Finset.sum_le_sum
  intro g _
  apply mul_le_mul_of_nonneg_left (hfh g)
  exact Finset.prod_nonneg (fun i _ => weight_nonneg h0 h1 _)

lemma expectation_prod_univ (p : ℝ) (h : I → Bool → ℝ) :
    expectation p (fun g => ∏ i, h i (g i)) = ∏ i, (p * h i true + (1 - p) * h i false) := by
  classical
  unfold expectation
  simp_rw [← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum (fun i b => weight p b * h i b)).symm]
  congr 1
  ext i
  simp [weight]

lemma expectation_one (p : ℝ) : expectation p (fun _ : I → Bool => (1 : ℝ)) = 1 := by
  have h := expectation_prod_univ (I := I) p (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]; simp

lemma expectation_monomial (p : ℝ) (A : Finset I) :
    expectation p (fun g => ∏ i ∈ A, bv (g i)) = p ^ A.card := by
  classical
  have hfun : (fun g : I → Bool => ∏ i ∈ A, bv (g i)) =
      fun g => ∏ i, (fun i b => if i ∈ A then bv b else 1) i (g i) := by
    ext g
    simp only
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hfun, expectation_prod_univ p (fun i b => if i ∈ A then bv b else 1)]
  have h2 : (∏ i, (p * (if i ∈ A then bv true else 1) + (1 - p) * (if i ∈ A then bv false else 1)))
      = ∏ i, (if i ∈ A then p else 1) := by
    congr 1; ext i; split_ifs <;> simp [bv]
  rw [h2, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma eventIndicator_nonneg (P : Prop) : 0 ≤ eventIndicator P := by
  unfold eventIndicator; split_ifs <;> norm_num

lemma probability_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : (I → Bool) → Prop) :
    0 ≤ probability p E := by
  have := expectation_mono (I := I) h0 h1 (f := fun _ => (0:ℝ)) (h := fun g => eventIndicator (E g))
    (fun g => eventIndicator_nonneg _)
  unfold probability
  refine le_trans (le_of_eq ?_) this
  unfold expectation; simp

lemma probability_le_expectation {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {E : (I → Bool) → Prop}
    {h : (I → Bool) → ℝ} (hE : ∀ g, E g → 1 ≤ h g) (hpos : ∀ g, 0 ≤ h g) :
    probability p E ≤ expectation p h := by
  unfold probability
  apply expectation_mono h0 h1
  intro g
  unfold eventIndicator
  split_ifs with hg
  · exact hE g hg
  · exact hpos g

lemma probability_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {E F : (I → Bool) → Prop}
    (hEF : ∀ g, E g → F g) : probability p E ≤ probability p F := by
  apply probability_le_expectation h0 h1
  · intro g hg; unfold eventIndicator; rw [if_pos (hEF g hg)]
  · intro g; exact eventIndicator_nonneg _

lemma probability_add_compl (p : ℝ) (E : (I → Bool) → Prop) :
    probability p E + probability p (fun g => ¬ E g) = 1 := by
  unfold probability
  rw [← expectation_add]
  rw [← expectation_one (I := I) p]
  congr 1; ext g
  unfold eventIndicator
  by_cases hg : E g
  · rw [if_pos hg, if_neg (not_not_intro hg)]; norm_num
  · rw [if_neg hg, if_pos hg]; norm_num

lemma abs_prob_sub_le {C : Type*} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (F : (I → Bool) → C) (E : Finset C) (c0 : C) :
    |probability r (fun x => F x ∈ E) - eventIndicator (c0 ∈ E)| ≤
      probability r (fun x => F x ≠ c0) := by
  by_cases hc : c0 ∈ E
  · have hI : eventIndicator (c0 ∈ E) = 1 := by unfold eventIndicator; rw [if_pos hc]
    rw [hI]
    have ha := probability_add_compl r (fun x => F x ∈ E)
    have hb : probability r (fun x => ¬ F x ∈ E) ≤ probability r (fun x => F x ≠ c0) :=
      probability_mono h0 h1 (fun x hx h => hx (h ▸ hc))
    have hc' := probability_nonneg h0 h1 (fun x => ¬ F x ∈ E)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hI : eventIndicator (c0 ∈ E) = 0 := by unfold eventIndicator; rw [if_neg hc]
    rw [hI, sub_zero, abs_of_nonneg (probability_nonneg h0 h1 _)]
    exact probability_mono h0 h1 (fun x hx h => hc (h ▸ hx))

end General

lemma variation_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : (A → Bool) → C) (g : (B → Bool) → C) (c0 : C) :
    variation p q f g ≤ probability p (fun x => f x ≠ c0) + probability q (fun x => g x ≠ c0) := by
  unfold variation
  apply ciSup_le
  intro E
  have h1 := abs_prob_sub_le hp0 hp1 f E c0
  have h2 := abs_prob_sub_le hq0 hq1 g E c0
  calc _ ≤ |probability p (fun x => f x ∈ E) - eventIndicator (c0 ∈ E)| +
        |eventIndicator (c0 ∈ E) - probability q (fun x => g x ∈ E)| := abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm (eventIndicator _)]; linarith

lemma variation_nonneg {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (p q : ℝ)
    (f : (A → Bool) → C) (g : (B → Bool) → C) : 0 ≤ variation p q f g := by
  unfold variation
  exact Real.iSup_nonneg (fun E => abs_nonneg _)

end ArxivMN

namespace ArxivMN
open OMA.S_arxiv_2309_05149

section Graph
variable {N : ℕ}

def F0 (N k : ℕ) : Family N := Finset.univ.filter (fun S : Faces N => S.card < k)

noncomputable def X (T : Finset (Fin N)) (v : Fin N) (g : Sym2 (Fin N) → Bool) : ℝ :=
  ∏ u ∈ T, bv (g s(v, u))

lemma X_nonneg (T : Finset (Fin N)) (v : Fin N) (g : Sym2 (Fin N) → Bool) : 0 ≤ X T v g :=
  Finset.prod_nonneg (fun _ _ => bv_nonneg _)

lemma X_eq (T : Finset (Fin N)) (v : Fin N) (hv : v ∉ T) (g : Sym2 (Fin N) → Bool) :
    X T v g = if v ∈ neighbors g T then 1 else 0 := by
  unfold X
  by_cases h : ∀ u ∈ T, g s(v, u) = true
  · have hmem : v ∈ neighbors g T := by
      unfold neighbors
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨hv, h⟩
    rw [if_pos hmem]
    apply Finset.prod_eq_one
    intro u hu
    simp [bv, h u hu]
  · have hmem : v ∉ neighbors g T := by
      unfold neighbors
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and]
      intro _; exact h
    rw [if_neg hmem]
    push_neg at h
    obtain ⟨u, hu, hgu⟩ := h
    apply Finset.prod_eq_zero hu
    simp [bv, hgu]

lemma injOn_edge (T U : Finset (Fin N)) (hTU : Disjoint U T) :
    Set.InjOn (fun x : Fin N × Fin N => s(x.1, x.2)) ↑(U ×ˢ T) := by
  intro x hx y hy hxy
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
  rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    have : x.1 ∈ T := by rw [h1]; exact hy.2
    exact Finset.disjoint_left.mp hTU hx.1 this

lemma prod_X_eq (T U : Finset (Fin N)) (hTU : Disjoint U T) (g : Sym2 (Fin N) → Bool) :
    ∏ v ∈ U, X T v g = ∏ e ∈ (U ×ˢ T).image (fun x : Fin N × Fin N => s(x.1, x.2)), bv (g e) := by
  rw [Finset.prod_image (injOn_edge T U hTU), Finset.prod_product]
  rfl

lemma expectation_prod_X (p : ℝ) (T U : Finset (Fin N)) (hTU : Disjoint U T) :
    expectation p (fun g => ∏ v ∈ U, X T v g) = (p ^ T.card) ^ U.card := by
  have h : (fun g : Sym2 (Fin N) → Bool => ∏ v ∈ U, X T v g) = fun g =>
      ∏ e ∈ (U ×ˢ T).image (fun x : Fin N × Fin N => s(x.1, x.2)), bv (g e) := by
    ext g; exact prod_X_eq T U hTU g
  rw [h, expectation_monomial, Finset.card_image_of_injOn (injOn_edge T U hTU),
    Finset.card_product, ← pow_mul, mul_comm]

lemma upper_tail {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (T : Finset (Fin N)) (m : ℕ) :
    probability p (fun g : Sym2 (Fin N) → Bool => m ≤ (neighbors g T).card) ≤
      ((N - T.card).choose m : ℝ) * (p ^ T.card) ^ m := by
  calc probability p (fun g : Sym2 (Fin N) → Bool => m ≤ (neighbors g T).card)
      ≤ expectation p (fun g => ∑ U ∈ (Finset.univ \ T).powersetCard m, ∏ v ∈ U, X T v g) := by
        apply probability_le_expectation h0 h1
        · intro g hg
          obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hg
          have hsub : neighbors g T ⊆ Finset.univ \ T := by
            unfold neighbors; exact Finset.filter_subset _ _
          have hUmem : U ∈ (Finset.univ \ T).powersetCard m :=
            Finset.mem_powersetCard.mpr ⟨hU.trans hsub, hUc⟩
          have hone : ∏ v ∈ U, X T v g = 1 := by
            apply Finset.prod_eq_one
            intro v hv
            have hvT : v ∉ T := (Finset.mem_sdiff.mp (hsub (hU hv))).2
            rw [X_eq T v hvT g, if_pos (hU hv)]
          calc (1:ℝ) = ∏ v ∈ U, X T v g := hone.symm
            _ ≤ _ := Finset.single_le_sum (f := fun U => ∏ v ∈ U, X T v g)
                (fun U' _ => Finset.prod_nonneg (fun v _ => X_nonneg T v g)) hUmem
        · intro g
          exact Finset.sum_nonneg (fun U _ => Finset.prod_nonneg (fun v _ => X_nonneg T v g))
    _ = ∑ U ∈ (Finset.univ \ T).powersetCard m, (p ^ T.card) ^ m := by
        rw [expectation_sum]
        apply Finset.sum_congr rfl
        intro U hU
        rw [Finset.mem_powersetCard] at hU
        have hdisj : Disjoint U T := Finset.disjoint_of_subset_left hU.1 Finset.sdiff_disjoint
        rw [expectation_prod_X p T U hdisj, hU.2]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ_sdiff, Fintype.card_fin,
          nsmul_eq_mul]

lemma expectation_prod_one_add (p c : ℝ) (T W : Finset (Fin N)) (hW : Disjoint W T) :
    expectation p (fun g => ∏ v ∈ W, (c * X T v g + 1)) = (c * p ^ T.card + 1) ^ W.card := by
  have h1 : (fun g : Sym2 (Fin N) → Bool => ∏ v ∈ W, (c * X T v g + 1)) = fun g =>
      ∑ U ∈ W.powerset, c ^ U.card * ∏ v ∈ U, X T v g := by
    ext g
    rw [Finset.prod_add (fun v => c * X T v g) (fun _ => (1:ℝ)) W]
    apply Finset.sum_congr rfl
    intro U _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  rw [h1, expectation_sum]
  have h2 : ∀ U ∈ W.powerset, expectation p (fun g => c ^ U.card * ∏ v ∈ U, X T v g) =
      (∏ v ∈ U, (c * p ^ T.card)) * ∏ v ∈ W \ U, (1:ℝ) := by
    intro U hU
    rw [expectation_const_mul,
      expectation_prod_X p T U (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hU) hW)]
    rw [Finset.prod_const_one, mul_one, Finset.prod_const, mul_pow]
  rw [Finset.sum_congr rfl h2, ← Finset.prod_add (fun _ => c * p ^ T.card) (fun _ => (1:ℝ)) W,
    Finset.prod_const]

lemma lower_tail {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (T : Finset (Fin N)) (m : ℕ) :
    probability p (fun g : Sym2 (Fin N) → Bool => (neighbors g T).card < m) ≤
      (2:ℝ) ^ m * (1 - p ^ T.card / 2) ^ (N - T.card) := by
  have hW : Disjoint (Finset.univ \ T) T := Finset.sdiff_disjoint
  have hprod : ∀ g : Sym2 (Fin N) → Bool,
      ∏ v ∈ Finset.univ \ T, ((-1/2 : ℝ) * X T v g + 1) = (1/2 : ℝ) ^ (neighbors g T).card := by
    intro g
    have hc : ∏ v ∈ Finset.univ \ T, ((-1/2 : ℝ) * X T v g + 1) =
        ∏ v ∈ Finset.univ \ T, (if v ∈ neighbors g T then (1/2 : ℝ) else 1) := by
      apply Finset.prod_congr rfl
      intro v hv
      have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
      rw [X_eq T v hvT g]
      split_ifs <;> norm_num
    rw [hc, Finset.prod_ite_mem, Finset.prod_const]
    congr 2
    apply Finset.inter_eq_right.mpr
    unfold neighbors; exact Finset.filter_subset _ _
  calc probability p (fun g : Sym2 (Fin N) → Bool => (neighbors g T).card < m)
      ≤ expectation p (fun g => (2:ℝ) ^ m * ∏ v ∈ Finset.univ \ T, ((-1/2 : ℝ) * X T v g + 1)) := by
        apply probability_le_expectation h0 h1
        · intro g hg
          rw [hprod g]
          have hle : (1/2:ℝ) ^ m ≤ (1/2) ^ (neighbors g T).card :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hg.le
          calc (1:ℝ) = 2 ^ m * (1/2) ^ m := by rw [← mul_pow]; norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
        · intro g; rw [hprod g]; positivity
    _ = (2:ℝ) ^ m * ((-1/2) * p ^ T.card + 1) ^ (Finset.univ \ T).card := by
        rw [expectation_const_mul, expectation_prod_one_add p _ T _ hW]
    _ = _ := by
        rw [Finset.card_univ_sdiff, Fintype.card_fin]
        congr 2
        ring

lemma neighbors_anti (g : Sym2 (Fin N) → Bool) {S T : Finset (Fin N)} (h : T ⊆ S) :
    neighbors g S ⊆ neighbors g T := by
  intro v hv
  unfold neighbors at *
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
  exact ⟨fun hvT => hv.1 (h hvT), fun u hu => hv.2 u (h hu)⟩

lemma MN_ne_F0 (k m : ℕ) (hN : k ≤ N) (g : Sym2 (Fin N) → Bool)
    (hne : multipleNeighbor m g ≠ F0 N k) :
    (∃ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k, m ≤ (neighbors g T).card) ∨
    (∃ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (k - 1), (neighbors g T).card < m) := by
  obtain ⟨S, hS⟩ : ∃ S, ¬ (S ∈ multipleNeighbor m g ↔ S ∈ F0 N k) := by
    by_contra hcon
    push_neg at hcon
    exact hne (Finset.ext hcon)
  unfold multipleNeighbor F0 at hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  by_cases hSk : S.card < k
  · right
    have hlt : (neighbors g S).card < m := by
      by_contra hc; push_neg at hc; exact hS ⟨fun _ => hSk, fun _ => hc⟩
    obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
      (by omega : S.card ≤ k - 1) (by simp; omega)
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩,
      lt_of_le_of_lt (Finset.card_le_card (neighbors_anti g hST)) hlt⟩
  · left
    have hge : m ≤ (neighbors g S).card := by
      by_contra hc; push_neg at hc
      exact hS ⟨fun h => absurd (lt_of_lt_of_le hc h) (lt_irrefl _), fun h => absurd h hSk⟩
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (by omega : k ≤ S.card)
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩,
      le_trans hge (Finset.card_le_card (neighbors_anti g hTS))⟩

lemma prob_MN_ne {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k m : ℕ) (hN : k ≤ N) :
    probability p (fun g : Sym2 (Fin N) → Bool => multipleNeighbor m g ≠ F0 N k) ≤
      (N.choose k : ℝ) * (((N - k).choose m : ℝ) * (p ^ k) ^ m) +
      (N.choose (k - 1) : ℝ) * ((2:ℝ) ^ m * (1 - p ^ (k - 1) / 2) ^ (N - (k - 1))) := by
  calc probability p (fun g : Sym2 (Fin N) → Bool => multipleNeighbor m g ≠ F0 N k)
      ≤ expectation p (fun g =>
          ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            eventIndicator (m ≤ (neighbors g T).card) +
          ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (k - 1),
            eventIndicator ((neighbors g T).card < m)) := by
        apply probability_le_expectation h0 h1
        · intro g hg
          have hA : 0 ≤ ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
              eventIndicator (m ≤ (neighbors g T).card) :=
            Finset.sum_nonneg (fun _ _ => eventIndicator_nonneg _)
          have hB : 0 ≤ ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (k - 1),
              eventIndicator ((neighbors g T).card < m) :=
            Finset.sum_nonneg (fun _ _ => eventIndicator_nonneg _)
          rcases MN_ne_F0 k m hN g hg with ⟨T, hT, h⟩ | ⟨T, hT, h⟩
          · have : (1:ℝ) ≤ ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
                eventIndicator (m ≤ (neighbors g T).card) := by
              calc (1:ℝ) = eventIndicator (m ≤ (neighbors g T).card) := by
                    unfold eventIndicator; rw [if_pos h]
                _ ≤ _ := Finset.single_le_sum (f := fun T => eventIndicator (m ≤ (neighbors g T).card))
                    (fun _ _ => eventIndicator_nonneg _) hT
            linarith
          · have : (1:ℝ) ≤ ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (k - 1),
                eventIndicator ((neighbors g T).card < m) := by
              calc (1:ℝ) = eventIndicator ((neighbors g T).card < m) := by
                    unfold eventIndicator; rw [if_pos h]
                _ ≤ _ := Finset.single_le_sum (f := fun T => eventIndicator ((neighbors g T).card < m))
                    (fun _ _ => eventIndicator_nonneg _) hT
            linarith
        · intro g
          exact add_nonneg (Finset.sum_nonneg (fun _ _ => eventIndicator_nonneg _))
            (Finset.sum_nonneg (fun _ _ => eventIndicator_nonneg _))
    _ = ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            probability p (fun g : Sym2 (Fin N) → Bool => m ≤ (neighbors g T).card) +
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (k - 1),
            probability p (fun g : Sym2 (Fin N) → Bool => (neighbors g T).card < m) := by
        rw [expectation_add, expectation_sum, expectation_sum]
        rfl
    _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            (((N - k).choose m : ℝ) * (p ^ k) ^ m) +
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (k - 1),
            ((2:ℝ) ^ m * (1 - p ^ (k - 1) / 2) ^ (N - (k - 1))) := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro T hT
          have := upper_tail h0 h1 T m
          rw [(Finset.mem_powersetCard.mp hT).2] at this
          exact this
        · apply Finset.sum_le_sum
          intro T hT
          have := lower_tail h0 h1 T m
          rw [(Finset.mem_powersetCard.mp hT).2] at this
          exact this
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]

lemma LM_ne (k : ℕ) (g : Slice N k → Bool) (hne : linialMeshulam g ≠ F0 N k) :
    ∃ s, g s = true := by
  by_contra hcon
  push_neg at hcon
  apply hne
  ext S
  unfold linialMeshulam F0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨h, hg⟩)
    · exact h
    · exact absurd hg (hcon _)
  · intro h; exact Or.inl h

lemma prob_LM_ne {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) :
    probability q (fun g : Slice N k → Bool => linialMeshulam g ≠ F0 N k) ≤
      (N.choose k : ℝ) * q := by
  classical
  calc probability q (fun g : Slice N k → Bool => linialMeshulam g ≠ F0 N k)
      ≤ expectation q (fun g => ∑ s : Slice N k, ∏ i ∈ ({s} : Finset (Slice N k)), bv (g i)) := by
        apply probability_le_expectation h0 h1
        · intro g hg
          obtain ⟨s, hs⟩ := LM_ne k g hg
          calc (1:ℝ) = ∏ i ∈ ({s} : Finset (Slice N k)), bv (g i) := by simp [bv, hs]
            _ ≤ _ := Finset.single_le_sum (f := fun s => ∏ i ∈ ({s} : Finset (Slice N k)), bv (g i))
                (fun s _ => Finset.prod_nonneg (fun _ _ => bv_nonneg _)) (Finset.mem_univ s)
        · intro g
          exact Finset.sum_nonneg (fun s _ => Finset.prod_nonneg (fun _ _ => bv_nonneg _))
    _ = ∑ s : Slice N k, q ^ 1 := by
        rw [expectation_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [expectation_monomial, Finset.card_singleton]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
          nsmul_eq_mul, pow_one]

end Graph
end ArxivMN

namespace ArxivMN
open OMA.S_arxiv_2309_05149 Filter Topology

section Numerics
variable {N k : ℕ}

lemma density_pos (hN : 2 ≤ N) (hk : 0 < k) : 0 < density N k := by
  unfold density
  have h1 : (1:ℝ) / N ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma density_le (hN : 2 ≤ N) : density N k ≤ k := by
  unfold density
  have : (0:ℝ) ≤ 1 / N := by positivity
  linarith

lemma edgeProb_pos (hN : 2 ≤ N) : 0 < edgeProb N k := by
  unfold edgeProb
  apply Real.rpow_pos_of_pos
  have : (2:ℝ) ≤ N := by exact_mod_cast hN
  linarith

lemma edgeProb_le_one (hN : 2 ≤ N) (hk : 0 < k) : edgeProb N k ≤ 1 := by
  unfold edgeProb
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · have := inv_pos.mpr (density_pos hN hk)
    linarith

lemma edgeProb_pow (j : ℕ) : (edgeProb N k) ^ j = (N:ℝ) ^ (-(density N k)⁻¹ * j) := by
  unfold edgeProb
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg N)]

lemma edgeProb_pow_k_le (hN : 2 ≤ N) (hk : 0 < k) : (edgeProb N k) ^ k ≤ (N:ℝ)⁻¹ := by
  rw [edgeProb_pow]
  have hN1 : (1:ℝ) ≤ N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hN1
    (?_ : -(density N k)⁻¹ * (k:ℝ) ≤ -1)) (le_of_eq (Real.rpow_neg_one _))
  have hd := density_pos hN hk
  have hdk := density_le (k := k) hN
  have : 1 ≤ (density N k)⁻¹ * k := by
    rw [inv_mul_eq_div, le_div_iff₀ hd]
    linarith
  linarith

lemma faceProb_eq (m : ℕ) : faceProb N k m = (edgeProb N k ^ k) ^ m := by
  rw [← pow_mul, edgeProb_pow]
  unfold faceProb
  congr 1
  push_cast
  ring

lemma N_mul_edgeProb_pow_ge (hN : 2 ≤ N) (hk : 0 < k) :
    (N:ℝ) ^ ((((2 * k : ℕ)) : ℝ)⁻¹) ≤ (N:ℝ) * (edgeProb N k) ^ (k - 1) := by
  rw [edgeProb_pow]
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hN0 : (0:ℝ) < N := by linarith
  rw [show (N:ℝ) * (N:ℝ) ^ (-(density N k)⁻¹ * ((k - 1 : ℕ) : ℝ)) =
      (N:ℝ) ^ (1 + -(density N k)⁻¹ * ((k - 1 : ℕ) : ℝ)) by rw [Real.rpow_add hN0, Real.rpow_one]]
  apply Real.rpow_le_rpow_of_exponent_le hN1
  have hcast : ((k - 1 : ℕ) : ℝ) = (k:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast]
  have hd := density_pos hN hk
  have ht0 : (0:ℝ) < 1 / N := by positivity
  have ht1 : (1:ℝ) / N ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN2
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hden : density N k = (k:ℝ) - 1 / N := rfl
  have key : (density N k)⁻¹ * ((k:ℝ) - 1) ≤ 1 - (((2 * k : ℕ)) : ℝ)⁻¹ := by
    rw [inv_mul_eq_div, div_le_iff₀ hd, hden]
    push_cast
    have h2k : (0:ℝ) < 2 * k := by linarith
    have e : (1 - (2 * (k:ℝ))⁻¹) * ((k:ℝ) - 1 / N) =
        (k:ℝ) - 1 / N - 1 / 2 + (1 / N) / (2 * k) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ (1 / (N:ℝ)) / (2 * k) := by positivity
    linarith
  linarith

lemma rpow_inv_NN (a k : ℕ) (hk : 0 < k) :
    (((a ^ (2 * k) : ℕ) : ℝ)) ^ ((((2 * k : ℕ)) : ℝ)⁻¹) = a := by
  rw [Nat.cast_pow]
  exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg a) (by omega)

end Numerics

def NN (k m : ℕ) : ℕ := (2 * m + 2) ^ (2 * k)

lemma NN_ge (k m : ℕ) (hk : 0 < k) : 2 * m + 2 ≤ NN k m := by
  unfold NN
  exact le_self_pow₀ (by omega) (by omega)

lemma k_le_NN (k m : ℕ) : k ≤ NN k m := by
  unfold NN
  have : 2 * k < (2 * m + 2) ^ (2 * k) := Nat.lt_pow_self (by omega)
  omega

noncomputable def Bd (k m : ℕ) : ℝ := 2 * ((NN k m : ℝ) ^ k / (m.factorial : ℝ)) +
  (NN k m : ℝ) ^ (k - 1) * ((2:ℝ) ^ m * Real.exp (((k:ℝ) - 1) / 2 - ((m:ℝ) + 1)))

lemma variation_bound (k m : ℕ) (hk : 0 < k) :
    variation (edgeProb (NN k m) k) (faceProb (NN k m) k m)
      (multipleNeighbor (n := NN k m) m) (linialMeshulam (n := NN k m) (k := k)) ≤ Bd k m := by
  have hNa := NN_ge k m hk
  have hkN := k_le_NN k m
  unfold Bd
  set N := NN k m with hNdef
  have hN : 2 ≤ N := by omega
  have hmN : m ≤ N := by omega
  have hp0 : 0 ≤ edgeProb N k := (edgeProb_pos hN).le
  have hp1 : edgeProb N k ≤ 1 := edgeProb_le_one hN hk
  have hqe : faceProb N k m = (edgeProb N k ^ k) ^ m := faceProb_eq m
  have hpk : edgeProb N k ^ k ≤ (N:ℝ)⁻¹ := edgeProb_pow_k_le hN hk
  have hpk0 : 0 ≤ edgeProb N k ^ k := pow_nonneg hp0 k
  have hq0 : 0 ≤ faceProb N k m := by rw [hqe]; exact pow_nonneg hpk0 m
  have hq1 : faceProb N k m ≤ 1 := by
    rw [hqe]; exact pow_le_one₀ hpk0 (pow_le_one₀ hp0 hp1)
  have hv := variation_le hp0 hp1 hq0 hq1 (multipleNeighbor (n := N) m)
    (linialMeshulam (n := N) (k := k)) (F0 N k)
  have hMN := prob_MN_ne (N := N) hp0 hp1 k m hkN
  have hLM := prob_LM_ne (N := N) hq0 hq1 k
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN0 : (N:ℝ) ≠ 0 := hNpos.ne'
  have hfac : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hinvm : ((N:ℝ)⁻¹) ^ m ≤ 1 / (m.factorial : ℝ) := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le hfac
    have : m.factorial ≤ N ^ m := le_trans (Nat.factorial_le_pow m) (Nat.pow_le_pow_left hmN m)
    exact_mod_cast this
  have hc1 : (N.choose k : ℝ) ≤ (N:ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow N k
  have hpm : (edgeProb N k ^ k) ^ m ≤ ((N:ℝ)⁻¹) ^ m := pow_le_pow_left₀ hpk0 hpk m
  have hB1 : (N.choose k : ℝ) * (((N - k).choose m : ℝ) * (edgeProb N k ^ k) ^ m) ≤
      (N:ℝ) ^ k / m.factorial := by
    have hc2 : ((N - k).choose m : ℝ) ≤ (N:ℝ) ^ m / m.factorial := by
      calc ((N - k).choose m : ℝ) ≤ ((N - k : ℕ) : ℝ) ^ m / m.factorial :=
            Nat.choose_le_pow_div m (N - k)
        _ ≤ (N:ℝ) ^ m / m.factorial := by
            gcongr
            exact_mod_cast Nat.sub_le N k
    calc (N.choose k : ℝ) * (((N - k).choose m : ℝ) * (edgeProb N k ^ k) ^ m)
        ≤ (N:ℝ) ^ k * ((N:ℝ) ^ m / m.factorial * ((N:ℝ)⁻¹) ^ m) :=
          mul_le_mul hc1 (mul_le_mul hc2 hpm (pow_nonneg hpk0 m) (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpk0 m)) (by positivity)
      _ = (N:ℝ) ^ k / m.factorial := by
          rw [inv_pow]
          field_simp
  have hB2 : (N.choose k : ℝ) * faceProb N k m ≤ (N:ℝ) ^ k / m.factorial := by
    rw [hqe]
    calc (N.choose k : ℝ) * (edgeProb N k ^ k) ^ m ≤ (N:ℝ) ^ k * (1 / m.factorial) :=
          mul_le_mul hc1 (le_trans hpm hinvm) (pow_nonneg hpk0 m) (by positivity)
      _ = _ := by ring
  have hB3 : (N.choose (k - 1) : ℝ) * ((2:ℝ) ^ m * (1 - edgeProb N k ^ (k - 1) / 2) ^ (N - (k - 1)))
      ≤ (N:ℝ) ^ (k - 1) * ((2:ℝ) ^ m * Real.exp (((k:ℝ) - 1) / 2 - ((m:ℝ) + 1))) := by
    have hr0 : 0 ≤ edgeProb N k ^ (k - 1) := pow_nonneg hp0 _
    have hr1 : edgeProb N k ^ (k - 1) ≤ 1 := pow_le_one₀ hp0 hp1
    have hc3 : (N.choose (k - 1) : ℝ) ≤ (N:ℝ) ^ (k - 1) := by
      exact_mod_cast Nat.choose_le_pow N (k - 1)
    have hrN : ((2 * m + 2 : ℕ) : ℝ) ≤ (N:ℝ) * edgeProb N k ^ (k - 1) := by
      have h1 := N_mul_edgeProb_pow_ge hN hk
      have h2 : (N:ℝ) ^ ((((2 * k : ℕ)) : ℝ)⁻¹) = ((2 * m + 2 : ℕ) : ℝ) := by
        rw [hNdef]; unfold NN; exact rpow_inv_NN (2 * m + 2) k hk
      rw [← h2]; exact h1
    have hexp : (1 - edgeProb N k ^ (k - 1) / 2) ^ (N - (k - 1)) ≤
        Real.exp (((k:ℝ) - 1) / 2 - ((m:ℝ) + 1)) := by
      have h1 : (1 - edgeProb N k ^ (k - 1) / 2) ^ (N - (k - 1)) ≤
          (Real.exp (-(edgeProb N k ^ (k - 1) / 2))) ^ (N - (k - 1)) :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      rw [← Real.exp_nat_mul] at h1
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have hcast : ((N - (k - 1) : ℕ) : ℝ) = (N:ℝ) - ((k:ℝ) - 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hcast]
      push_cast at hrN
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (k:ℝ) - 1) (by linarith : (0:ℝ) ≤ 1 - edgeProb N k ^ (k - 1))]
    have hnn : 0 ≤ 1 - edgeProb N k ^ (k - 1) / 2 := by linarith
    exact mul_le_mul hc3 (mul_le_mul_of_nonneg_left hexp (by positivity))
      (mul_nonneg (by positivity) (pow_nonneg hnn _)) (by positivity)
  linarith

lemma tendsto_pow_div_fact (e : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ e / (n.factorial : ℝ)) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1:ℝ) < 2)
  have h2 := FloorSemiring.tendsto_pow_div_factorial_atTop (2:ℝ)
  have h := h1.mul h2
  rw [zero_mul] at h
  refine h.congr (fun n => ?_)
  have : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  field_simp

lemma T1 (d : ℕ) :
    Tendsto (fun m : ℕ => (2 * (m:ℝ) + 2) ^ d / (m.factorial : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_pow_div_fact (d + 1)).comp (tendsto_add_atTop_nat 1)
  have h2 := h.const_mul ((2:ℝ) ^ d)
  rw [mul_zero] at h2
  refine h2.congr (fun m => ?_)
  simp only [Function.comp]
  rw [Nat.factorial_succ]
  push_cast
  rw [show (2 * (m:ℝ) + 2) = 2 * ((m:ℝ) + 1) by ring, mul_pow]
  have : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  field_simp
  ring

lemma T2 (d : ℕ) (c : ℝ) :
    Tendsto (fun m : ℕ => (2 * (m:ℝ) + 2) ^ d * ((2:ℝ) ^ m * Real.exp (c - ((m:ℝ) + 1))))
      atTop (𝓝 0) := by
  have hρ : |2 * Real.exp (-1)| < 1 := by
    rw [abs_of_pos (by positivity)]
    have h1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_gt_d9
    nlinarith [mul_pos (by linarith : (0:ℝ) < Real.exp 1 - 2) (Real.exp_pos (-1))]
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one d hρ).comp (tendsto_add_atTop_nat 1)
  have h2 := h.const_mul ((2:ℝ) ^ d * Real.exp c / 2)
  rw [mul_zero] at h2
  refine h2.congr (fun m => ?_)
  simp only [Function.comp]
  push_cast
  have he : Real.exp (c - ((m:ℝ) + 1)) = Real.exp c * Real.exp (-1) ^ (m + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [he, show (2 * (m:ℝ) + 2) = 2 * ((m:ℝ) + 1) by ring, mul_pow, mul_pow]
  ring

lemma Bd_tendsto (k : ℕ) : Tendsto (fun m => Bd k m) atTop (𝓝 0) := by
  have h := ((T1 (2 * k * k)).const_mul 2).add (T2 (2 * k * (k - 1)) (((k:ℝ) - 1) / 2))
  rw [mul_zero, add_zero] at h
  refine h.congr (fun m => ?_)
  unfold Bd NN
  push_cast
  rw [← pow_mul, ← pow_mul]

end ArxivMN

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_05149.main := by
  intro k hk
  refine ⟨ArxivMN.NN k, fun m => ?_, ?_, ?_⟩
  · have := ArxivMN.NN_ge k m hk
    omega
  · apply tendsto_atTop_mono (fun m => ?_) tendsto_id
    have := ArxivMN.NN_ge k m hk
    simp only [id]
    omega
  · exact squeeze_zero (fun m => ArxivMN.variation_nonneg _ _ _ _)
      (fun m => ArxivMN.variation_bound k m hk) (ArxivMN.Bd_tendsto k)
