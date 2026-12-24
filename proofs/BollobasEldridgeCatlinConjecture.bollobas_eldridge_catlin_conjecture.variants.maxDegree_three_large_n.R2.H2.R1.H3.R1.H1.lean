import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Embedding of a subcubic graph in an almost complete 4-partite host at the exact degree bound.
`switch`: minimum-conflict switching with the exceptional host vertices fixed in advance.
`matching`: a host class of excess size contains a matching of host edges of the needed size.
`recolor`: the 4-coloring changes to the host class sizes, with one inner edge for each unit of excess.
`core`: places the inner edges on the matchings, spreads the exceptional vertices, then switches.
`balance`, `assemble`, `clean`: the host partition from three almost independent quarter sets.
-/

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H1

open Finset

theorem switch {n : ℕ} (F G : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel G.Adj]
    (c b : Fin n → Fin 4) (Z X : Finset (Fin n)) (σ₀ : Equiv.Perm (Fin n)) (e a : ℕ)
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3)
    (hcb : ∀ u, b (σ₀ u) = c u)
    (hZZ : ∀ u ∈ Z, ∀ v ∈ Z, F.Adj u v → ¬ G.Adj (σ₀ u) (σ₀ v))
    (hbi : ∀ u v, F.Adj u v → u ∉ Z → c u ≠ c v)
    (hX : ∀ u, σ₀ u ∈ X → u ∈ Z)
    (h1 : ∀ u, u ∉ Z → ∀ v w, F.Adj u v → F.Adj u w → σ₀ v ∈ X → σ₀ w ∈ X → v = w)
    (htyp : ∀ y, y ∉ X → (univ.filter fun x => G.Adj y x ∧ b x ≠ b y).card ≤ e)
    (hexc : ∀ y ∈ X, ∀ i, i ≠ b y → (univ.filter fun x => G.Adj y x ∧ b x = i).card ≤ a)
    (hsize : ∀ i, Z.card + a + 6 * e < (univ.filter fun u => c u = i).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ u v, F.Adj u v → ¬ G.Adj (σ u) (σ v) := by
  classical
  let Q : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun σ => (∀ u, b (σ u) = c u) ∧ ∀ u ∈ Z, σ u = σ₀ u
  let bad : Equiv.Perm (Fin n) → Finset (Fin n × Fin n) := fun σ =>
    univ.filter fun p => F.Adj p.1 p.2 ∧ G.Adj (σ p.1) (σ p.2)
  have hQ : Q.Nonempty := ⟨σ₀, by simp [Q, hcb]⟩
  obtain ⟨σ, hσQ, hmin⟩ := exists_min_image Q (fun τ => (bad τ).card) hQ
  obtain ⟨hσb, hσZ⟩ := (mem_filter.1 hσQ).2
  refine ⟨σ, ?_⟩
  have key : ∀ u v, u ∉ Z → F.Adj u v → ¬ G.Adj (σ u) (σ v) := by
    intro u v huZ huv hG
    have hσX : ∀ x, σ x ∈ X → σ₀ x ∈ X := by
      intro x hx
      have h2 : σ₀ (σ₀.symm (σ x)) = σ x := σ₀.apply_symm_apply _
      have h3 : σ₀.symm (σ x) ∈ Z := hX _ (by rw [h2]; exact hx)
      have h4 := hσZ _ h3
      rw [h2] at h4
      have h5 := σ.injective h4
      rw [h5] at h2
      rw [h2]; exact hx
    let N := univ.filter (fun x => F.Adj u x)
    let B1 : Finset (Fin n) := N.biUnion fun x =>
      univ.filter fun w => c w = c u ∧ G.Adj (σ x) (σ w)
    let B2 : Finset (Fin n) := (univ.filter fun y => G.Adj (σ u) (σ y) ∧ b (σ y) ≠ b (σ u)).biUnion
      fun y => univ.filter fun w => F.Adj y w
    have hpre : ∀ (p : Fin n → Prop) [DecidablePred p],
        (univ.filter fun w => p (σ w)).card = (univ.filter fun y => p y).card := by
      intro p _
      refine card_bij (fun w _ => σ w) ?_ ?_ ?_
      · intro w hw; simpa using hw
      · intro w _ w' _ h; exact σ.injective h
      · intro y hy
        exact ⟨σ.symm y, by simpa using hy, by simp⟩
    have hB1 : B1.card ≤ 3 * e + a := by
      calc B1.card ≤ ∑ x ∈ N, (univ.filter fun w => c w = c u ∧ G.Adj (σ x) (σ w)).card :=
            card_biUnion_le
        _ ≤ ∑ x ∈ N, (e + if σ x ∈ X then a else 0) := by
            refine sum_le_sum fun x hx => ?_
            have hux : F.Adj u x := (mem_filter.1 hx).2
            have hcx := hbi u x hux huZ
            split_ifs with hxX
            · have h := hexc (σ x) hxX (c u) (by rw [hσb]; exact hcx)
              rw [← hpre (fun y => G.Adj (σ x) y ∧ b y = c u)] at h
              refine (card_le_card ?_).trans (h.trans (Nat.le_add_left _ _))
              intro w hw
              simp only [mem_filter, mem_univ, true_and] at hw ⊢
              exact ⟨hw.2, by rw [hσb]; exact hw.1⟩
            · have h := htyp (σ x) hxX
              rw [← hpre (fun y => G.Adj (σ x) y ∧ b y ≠ b (σ x))] at h
              refine (card_le_card ?_).trans h
              intro w hw
              simp only [mem_filter, mem_univ, true_and] at hw ⊢
              exact ⟨hw.2, by rw [hσb, hσb, hw.1]; exact hcx⟩
        _ = N.card * e + (N.filter fun x => σ x ∈ X).card * a := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
        _ ≤ 3 * e + 1 * a := by
            refine Nat.add_le_add (Nat.mul_le_mul_right _ (hF u)) (Nat.mul_le_mul_right _ ?_)
            rw [card_le_one]
            intro x hx y hy
            simp only [N, mem_filter, mem_univ, true_and] at hx hy
            exact h1 u huZ x y hx.1 hy.1 (hσX x hx.2) (hσX y hy.2)
        _ = 3 * e + a := by ring
    have huX : σ u ∉ X := fun h => huZ (hX u (hσX u h))
    have hB2 : B2.card ≤ 3 * e := by
      have h := htyp (σ u) huX
      rw [← hpre (fun y => G.Adj (σ u) y ∧ b y ≠ b (σ u))] at h
      calc B2.card ≤ _ * 3 := card_biUnion_le_card_mul _ _ 3 (fun y _ => hF y)
        _ ≤ e * 3 := Nat.mul_le_mul_right _ h
        _ = 3 * e := by ring
    have hex : ∃ w, c w = c u ∧ w ∉ Z ∧ w ∉ B1 ∧ w ∉ B2 := by
      by_contra hno
      push Not at hno
      have hsub : (univ.filter fun w => c w = c u) ⊆ Z ∪ B1 ∪ B2 := by
        intro w hw
        have hw := (mem_filter.1 hw).2
        by_cases h1 : w ∈ Z
        · simp [h1]
        by_cases h2 : w ∈ B1
        · simp [h2]
        simp [hno w hw h1 h2]
      have h3 := card_le_card hsub
      have h4 := card_union_le (Z ∪ B1) B2
      have h5 := card_union_le Z B1
      have h6 := hsize (c u)
      omega
    obtain ⟨w, hwc, hwZ, hw1, hw2⟩ := hex
    have hwu : w ≠ u := by
      rintro rfl
      exact hw1 (mem_biUnion.2 ⟨v, by simpa [N] using huv, by simpa using hG.symm⟩)
    let τ : Equiv.Perm (Fin n) := (Equiv.swap u w).trans σ
    have hτu : τ u = σ w := by simp [τ]
    have hτw : τ w = σ u := by simp [τ]
    have hτo : ∀ x, x ≠ u → x ≠ w → τ x = σ x := by
      intro x h1 h2; simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hτQ : τ ∈ Q := by
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · intro x
        by_cases hxu : x = u
        · rw [hxu, hτu, hσb, hwc]
        by_cases hxw : x = w
        · rw [hxw, hτw, hσb, hwc]
        rw [hτo x hxu hxw, hσb]
      · intro x hx
        rw [hτo x (fun h => huZ (h ▸ hx)) (fun h => hwZ (h ▸ hx)), hσZ x hx]
    have hnu : ∀ q, F.Adj u q → ¬ G.Adj (τ u) (τ q) := by
      intro q hq hGq
      have hqu : q ≠ u := hq.ne'
      have hqw : q ≠ w := by
        rintro rfl; exact hbi u q hq huZ hwc.symm
      rw [hτu, hτo q hqu hqw] at hGq
      exact hw1 (mem_biUnion.2 ⟨q, by simpa [N] using hq, by simpa [hwc] using hGq.symm⟩)
    have hnw : ∀ q, F.Adj w q → ¬ G.Adj (τ w) (τ q) := by
      intro q hq hGq
      have hqw : q ≠ w := hq.ne'
      have hcq := hbi w q hq hwZ
      have hqu : q ≠ u := by
        rintro rfl; exact hcq hwc
      rw [hτw, hτo q hqu hqw] at hGq
      refine hw2 (mem_biUnion.2 ⟨q, ?_, by simpa using hq.symm⟩)
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hGq, by rw [hσb, hσb, ← hwc]; exact hcq.symm⟩
    have hlt : (bad τ).card < (bad σ).card := by
      refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨(u, v), ?_, ?_⟩)
      · rintro ⟨p, q⟩ hpq
        simp only [bad, mem_filter, mem_univ, true_and] at hpq ⊢
        have hpu : p ≠ u := by rintro rfl; exact hnu q hpq.1 hpq.2
        have hpw : p ≠ w := by rintro rfl; exact hnw q hpq.1 hpq.2
        have hqu : q ≠ u := by rintro rfl; exact hnu p hpq.1.symm hpq.2.symm
        have hqw : q ≠ w := by rintro rfl; exact hnw p hpq.1.symm hpq.2.symm
        rw [hτo p hpu hpw, hτo q hqu hqw] at hpq
        exact hpq
      · simp [bad, huv, hG]
      · intro h
        simp only [bad, mem_filter, mem_univ, true_and] at h
        exact hnu v h.1 h.2
    exact absurd (hmin τ hτQ) (not_le.2 hlt)
  intro u v huv
  by_cases hu : u ∈ Z
  · by_cases hv : v ∈ Z
    · rw [hσZ u hu, hσZ v hv]; exact hZZ u hu v hv huv
    · exact fun h => key v u hv huv.symm h.symm
  · exact key u v hu huv

theorem class_perm {n : ℕ} (c b : Fin n → Fin 4)
    (h : ∀ i, (univ.filter fun u => c u = i).card = (univ.filter fun x => b x = i).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ u, b (σ u) = c u := by
  classical
  have he : ∀ i, Nonempty ({u // c u = i} ≃ {x // b x = i}) := fun i =>
    ⟨Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h i)⟩
  let E := fun i => Classical.choice (he i)
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight E).trans
    (Equiv.sigmaFiberEquiv b)), fun u => ?_⟩
  simp only [Equiv.trans_apply, Equiv.sigmaFiberEquiv, Equiv.coe_fn_symm_mk, Equiv.sigmaCongrRight_apply,
    Equiv.coe_fn_mk]
  exact (E (c u) ⟨u, rfl⟩).2

theorem extend_pairs {n : ℕ} (c b : Fin n → Fin 4)
    (h : ∀ i, (univ.filter fun u => c u = i).card = (univ.filter fun x => b x = i).card)
    (Ps : Finset (Fin n × Fin n)) (hcb : ∀ p ∈ Ps, b p.2 = c p.1)
    (hinj : ∀ p ∈ Ps, ∀ q ∈ Ps, p.1 = q.1 ↔ p.2 = q.2) :
    ∃ σ : Equiv.Perm (Fin n), (∀ u, b (σ u) = c u) ∧ ∀ p ∈ Ps, σ p.1 = p.2 := by
  classical
  induction Ps using Finset.induction_on with
  | empty =>
    obtain ⟨σ, hσ⟩ := class_perm c b h
    exact ⟨σ, hσ, by simp⟩
  | insert p Q hp ih =>
    obtain ⟨σ, hσ, hQ⟩ := ih (fun p hp => hcb p (mem_insert_of_mem hp))
      (fun p hp q hq => hinj p (mem_insert_of_mem hp) q (mem_insert_of_mem hq))
    let w := σ.symm p.2
    have hw : σ w = p.2 := σ.apply_symm_apply _
    have hcw : c w = c p.1 := by rw [← hσ, hw, hcb p (mem_insert_self _ _)]
    refine ⟨(Equiv.swap p.1 w).trans σ, ?_, ?_⟩
    · intro u
      by_cases h1 : u = p.1
      · subst h1; simp [hσ, hcw]
      by_cases h2 : u = w
      · rw [h2]; simp [hσ, hcw]
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hσ]
    · intro q hq
      rcases mem_insert.1 hq with rfl | hq
      · simp [hw]
      · have hne : q ≠ p := fun h => hp (h ▸ hq)
        have h1 : q.1 ≠ p.1 := by
          intro h1
          have h2 := (hinj q (mem_insert_of_mem hq) p (mem_insert_self _ _)).1 h1
          exact hne (Prod.ext h1 h2)
        have h2 : q.1 ≠ w := by
          intro h2
          have h3 : q.2 = p.2 := by rw [← hQ q hq, h2, hw]
          exact h1 ((hinj q (mem_insert_of_mem hq) p (mem_insert_self _ _)).2 h3)
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hQ q hq]

def nb {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (u : Fin n) : Finset (Fin n) :=
  insert u (univ.filter fun v => F.Adj u v)

def B2 {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (u : Fin n) : Finset (Fin n) :=
  (nb F u).biUnion (nb F)

def fz {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (C : Finset (Fin n)) :
    Finset (Fin n) :=
  C.biUnion fun c => (B2 F c).biUnion (B2 F)

theorem mem_nb {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {u v : Fin n} :
    v ∈ nb F u ↔ v = u ∨ F.Adj u v := by simp [nb]

theorem self_nb {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] (u : Fin n) :
    u ∈ nb F u := mem_nb.2 (Or.inl rfl)

theorem nb_symm {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {u v : Fin n}
    (h : v ∈ nb F u) : u ∈ nb F v := by
  rcases mem_nb.1 h with rfl | h
  · exact self_nb _
  · exact mem_nb.2 (Or.inr h.symm)

theorem mem_B2 {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {u v w : Fin n}
    (h1 : v ∈ nb F u) (h2 : w ∈ nb F v) : w ∈ B2 F u := mem_biUnion.2 ⟨v, h1, h2⟩

theorem B2_symm {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {u v : Fin n}
    (h : v ∈ B2 F u) : u ∈ B2 F v := by
  obtain ⟨x, h1, h2⟩ := mem_biUnion.1 h
  exact mem_B2 (nb_symm h2) (nb_symm h1)

theorem nb_sub_B2 {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {u v : Fin n}
    (h : v ∈ nb F u) : v ∈ B2 F u := mem_B2 h (self_nb v)

theorem fz_far {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {C : Finset (Fin n)}
    {u : Fin n} (h : u ∉ fz F C) : ∀ c ∈ C, Disjoint (B2 F u) (B2 F c) := by
  intro c hc
  rw [disjoint_left]
  intro x hx hxc
  exact h (mem_biUnion.2 ⟨c, hc, mem_biUnion.2 ⟨x, hxc, B2_symm hx⟩⟩)

theorem far_ne {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {u v x : Fin n}
    (h : Disjoint (B2 F u) (B2 F v)) (hx : x ∈ nb F u) : x ≠ v := by
  rintro rfl
  exact disjoint_left.1 h (nb_sub_B2 hx) (nb_sub_B2 (self_nb x))

theorem card_nb {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (u : Fin n) : (nb F u).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (hF u))

theorem card_B2 {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (u : Fin n) : (B2 F u).card ≤ 16 :=
  (card_biUnion_le_card_mul _ _ 4 fun v _ => card_nb hF v).trans
    (Nat.mul_le_mul_right 4 (card_nb hF u))

theorem card_fz {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (C : Finset (Fin n)) :
    (fz F C).card ≤ C.card * 256 :=
  card_biUnion_le_card_mul _ _ 256 fun c _ =>
    (card_biUnion_le_card_mul _ _ 16 fun v _ => card_B2 hF v).trans
      (Nat.mul_le_mul_right 16 (card_B2 hF c))

def cnt {n : ℕ} (c : Fin n → Fin 4) (i : Fin 4) : ℕ := (univ.filter fun u => c u = i).card

theorem cnt_sum {n : ℕ} (c : Fin n → Fin 4) : cnt c 0 + cnt c 1 + cnt c 2 + cnt c 3 = n := by
  have h := card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) (by simp)
  rw [Fin.sum_univ_four] at h
  simpa [cnt] using h.symm

theorem exists_class {n : ℕ} (c : Fin n → Fin 4) (i : Fin 4) (R : Finset (Fin n))
    (h : R.card < cnt c i) : ∃ u, c u = i ∧ u ∉ R := by
  by_contra hno
  push Not at hno
  have : (univ.filter fun u => c u = i) ⊆ R := fun u hu => hno u (mem_filter.1 hu).2
  have := card_le_card this
  unfold cnt at h
  omega

theorem greedy {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3)
    (c b : Fin n → Fin 4) (O E : Finset (Fin n))
    (hs : ∀ i, (O.card + E.card) * 256 < cnt c i) :
    ∃ u : Fin n → Fin n, (∀ x ∈ E, c (u x) = b x ∧ ∀ o ∈ O, Disjoint (B2 F (u x)) (B2 F o)) ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (B2 F (u x)) (B2 F (u y)) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | insert z E hz ih =>
    rw [card_insert_of_notMem hz] at hs
    obtain ⟨u, h1, h2⟩ := ih (fun i => lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (hs i))
    obtain ⟨v, hv, hvf⟩ := exists_class c (b z) (fz F (O ∪ E.image u)) (by
      have h3 := card_fz hF (O ∪ E.image u)
      have h4 := card_union_le O (E.image u)
      have h5 : (E.image u).card ≤ E.card := card_image_le
      have h6 := hs (b z)
      omega)
    have hfar := fz_far hvf
    have hu : ∀ x ∈ E, Function.update u z v x = u x := fun x hx =>
      Function.update_of_ne (by rintro rfl; exact hz hx) _ _
    refine ⟨Function.update u z v, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.1 hx with hx | hx
      · subst hx
        rw [Function.update_self]
        exact ⟨hv, fun o ho => hfar o (mem_union_left _ ho)⟩
      · rw [hu x hx]; exact h1 x hx
    · intro x hx y hy hxy
      rcases mem_insert.1 hx with h3 | h3 <;> rcases mem_insert.1 hy with h4 | h4
      · exact absurd (h3.trans h4.symm) hxy
      · rw [h3, Function.update_self, hu y h4]
        exact hfar _ (mem_union_right _ (mem_image_of_mem _ h4))
      · rw [h4, Function.update_self, hu x h3]
        exact (hfar _ (mem_union_right _ (mem_image_of_mem _ h3))).symm
      · rw [hu x h3, hu y h4]; exact h2 x h3 y h4 hxy

def dg {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (c : Fin n → Fin 4) (i : Fin 4)
    (w : Fin n) : ℕ := (univ.filter fun x => F.Adj w x ∧ c x = i).card

theorem dg_count {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (c : Fin n → Fin 4)
    (R : Finset (Fin n)) (i j k : Fin 4) (hjk : j ≠ k)
    (hs : 3 * cnt c i + 2 * R.card < 2 * (cnt c j + cnt c k))
    (hj : ∀ w, w ∉ R → c w = j → 2 ≤ dg F c i w) : ∃ w, w ∉ R ∧ c w = k ∧ dg F c i w ≤ 1 := by
  classical
  by_contra hno
  push Not at hno
  let A := (univ.filter fun w => c w = j) ∪ (univ.filter fun w => c w = k)
  have hA : A.card = cnt c j + cnt c k := by
    refine card_union_of_disjoint ?_
    rw [disjoint_left]
    intro x h1 h2
    exact hjk ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  let T := univ.filter fun w => c w = i
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := A \ R) (t := T) (fun y x => F.Adj y x)
  have h1 : (A \ R).card * 2 ≤ ∑ y ∈ A \ R, (T.bipartiteAbove (fun y x => F.Adj y x) y).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy => ?_
    have h2 : 2 ≤ dg F c i y := by
      obtain ⟨hyA, hyR⟩ := mem_sdiff.1 hy
      rcases mem_union.1 hyA with h | h
      · exact hj y hyR (mem_filter.1 h).2
      · exact hno y hyR (mem_filter.1 h).2
    refine h2.trans (card_le_card ?_)
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_bipartiteAbove, T, mem_filter, mem_univ, true_and]
    exact ⟨hx.2, hx.1⟩
  have h2 : ∑ x ∈ T, ((A \ R).bipartiteBelow (fun y x => F.Adj y x) x).card ≤ T.card * 3 := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ => (card_le_card ?_).trans (hF x)
    intro y hy
    rw [mem_bipartiteBelow] at hy
    exact mem_filter.2 ⟨mem_univ _, hy.2.symm⟩
  have h3 := le_card_sdiff R A
  have h4 : T.card = cnt c i := rfl
  omega

theorem pick {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (c : Fin n → Fin 4)
    (R : Finset (Fin n)) (i j : Fin 4) (hij : i ≠ j)
    (hs : ∀ i j k : Fin 4, 3 * cnt c i + 2 * R.card < 2 * (cnt c j + cnt c k))
    (hs2 : ∀ i, R.card + 8 < cnt c i) :
    (∃ w, w ∉ R ∧ c w = j ∧ dg F c i w ≤ 1) ∨
    (∃ k, k ≠ i ∧ k ≠ j ∧ ∃ w v, w ∉ R ∧ c w = k ∧ dg F c i w ≤ 1 ∧ v ∉ R ∧ v ∉ nb F w ∧
      c v = j ∧ dg F c k v = 0) := by
  classical
  by_cases hd : ∃ w, w ∉ R ∧ c w = j ∧ dg F c i w ≤ 1
  · exact Or.inl hd
  right
  push Not at hd
  have hkl : ∀ i j : Fin 4, i ≠ j → ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by decide
  obtain ⟨k, l, hki, hkj, hli, hlj, hkl⟩ := hkl i j hij
  obtain ⟨wk, hk1, hk2, hk3⟩ := dg_count F hF c R i j k hkj.symm (hs i j k) hd
  obtain ⟨wl, hl1, hl2, hl3⟩ := dg_count F hF c R i j l hlj.symm (hs i j l) hd
  obtain ⟨v, hv, hvR⟩ := exists_class c j (R ∪ (nb F wk ∪ nb F wl)) (by
    have h1 := card_union_le R (nb F wk ∪ nb F wl)
    have h2 := card_union_le (nb F wk) (nb F wl)
    have h3 := card_nb hF wk
    have h4 := card_nb hF wl
    have h5 := hs2 j
    omega)
  simp only [mem_union, not_or] at hvR
  have h2 := hd v hvR.1 hv
  have hsum : dg F c i v + dg F c k v + dg F c l v ≤ 3 := by
    refine le_trans ?_ (hF v)
    unfold dg
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · refine card_le_card ?_
      intro x hx
      simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
      tauto
    · rw [disjoint_left]
      intro x hx hx2
      simp only [mem_union, mem_filter, mem_univ, true_and] at hx hx2
      rcases hx with hx | hx
      · exact hli (hx2.2.symm.trans hx.2)
      · exact hkl (hx.2.symm.trans hx2.2)
    · rw [disjoint_left]
      intro x hx hx2
      simp only [mem_filter, mem_univ, true_and] at hx hx2
      exact hki (hx2.2.symm.trans hx.2)
  by_cases h0 : dg F c k v = 0
  · exact ⟨k, hki, hkj, wk, v, hk1, hk2, hk3, hvR.1, hvR.2.1, hv, h0⟩
  · exact ⟨l, hli, hlj, wl, v, hl1, hl2, hl3, hvR.1, hvR.2.2, hv, by omega⟩

structure RInv {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (c₀ c : Fin n → Fin 4)
    (C Y : Finset (Fin n)) : Prop where
  p0 : ∀ u, u ∉ C → c u = c₀ u
  p1 : Y ⊆ C
  p2 : ∀ u v, F.Adj u v → c u = c v → u ∈ Y ∨ v ∈ Y
  p3 : ∀ w ∈ Y, dg F c (c w) w ≤ 1
  p4 : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' → Disjoint (B2 F w) (B2 F w')

theorem dg_update {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (c : Fin n → Fin 4)
    (w v : Fin n) (i j : Fin 4) (h : v ∉ nb F w) : dg F (Function.update c v j) i w = dg F c i w := by
  unfold dg
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
  · rwa [Function.update_of_ne] at h2
    rintro rfl; exact h (mem_nb.2 (Or.inr h1))
  · rwa [Function.update_of_ne]
    rintro rfl; exact h (mem_nb.2 (Or.inr h1))

theorem RInv.good {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {c₀ c : Fin n → Fin 4}
    {C Y : Finset (Fin n)} (h : RInv F c₀ c C Y) (w : Fin n) (i : Fin 4) (hwC : w ∉ C)
    (hfar : ∀ y ∈ Y, Disjoint (B2 F w) (B2 F y)) (hd : dg F c i w ≤ 1) :
    RInv F c₀ (Function.update c w i) (insert w C) (insert w Y) := by
  have hne : ∀ y ∈ Y, w ∉ nb F y := fun y hy hw => far_ne (hfar y hy) (nb_symm hw) rfl
  have hww : ∀ y ∈ Y, y ≠ w := fun y hy hyw => hne y hy (hyw ▸ self_nb y)
  have hself : dg F (Function.update c w i) i w = dg F c i w := by
    unfold dg
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
    · rwa [Function.update_of_ne h1.ne'] at h2
    · rwa [Function.update_of_ne h1.ne']
  refine ⟨?_, insert_subset_insert _ h.p1, ?_, ?_, ?_⟩
  · intro u hu
    rw [mem_insert, not_or] at hu
    rw [Function.update_of_ne hu.1]; exact h.p0 u hu.2
  · intro u v huv hc
    by_cases hu : u = w
    · left; simp [hu]
    by_cases hv : v = w
    · right; simp [hv]
    rw [Function.update_of_ne hu, Function.update_of_ne hv] at hc
    rcases h.p2 u v huv hc with h1 | h1
    · left; simp [h1]
    · right; simp [h1]
  · intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · rw [Function.update_self, hself]; exact hd
    · rw [Function.update_of_ne (hww y hy), dg_update _ _ _ _ _ _ (hne y hy)]
      exact h.p3 y hy
  · intro y hy z hz hyz
    rcases mem_insert.1 hy with h3 | h3 <;> rcases mem_insert.1 hz with h4 | h4
    · exact absurd (h3.trans h4.symm) hyz
    · rw [h3]; exact hfar z h4
    · rw [h4]; exact (hfar y h3).symm
    · exact h.p4 y h3 z h4 hyz

theorem RInv.free {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {c₀ c : Fin n → Fin 4}
    {C Y : Finset (Fin n)} (h : RInv F c₀ c C Y) (v : Fin n) (k : Fin 4)
    (hfar : ∀ y ∈ Y, Disjoint (B2 F v) (B2 F y)) (hd : dg F c k v = 0) :
    RInv F c₀ (Function.update c v k) (insert v C) Y := by
  have hne : ∀ y ∈ Y, v ∉ nb F y := fun y hy hw => far_ne (hfar y hy) (nb_symm hw) rfl
  have hww : ∀ y ∈ Y, y ≠ v := fun y hy hyw => hne y hy (hyw ▸ self_nb y)
  have hd' : ∀ x, F.Adj v x → c x ≠ k := by
    intro x hx hc
    have : x ∈ univ.filter fun x => F.Adj v x ∧ c x = k := by simp [hx, hc]
    rw [card_eq_zero.1 hd] at this
    exact absurd this (notMem_empty _)
  refine ⟨?_, h.p1.trans (subset_insert _ _), ?_, ?_, h.p4⟩
  · intro u hu
    rw [mem_insert, not_or] at hu
    rw [Function.update_of_ne hu.1]; exact h.p0 u hu.2
  · intro u x hux hc
    by_cases hu : u = v
    · subst hu
      rw [Function.update_self, Function.update_of_ne hux.ne'] at hc
      exact absurd hc.symm (hd' x hux)
    by_cases hx : x = v
    · subst hx
      rw [Function.update_self, Function.update_of_ne hux.ne] at hc
      exact absurd hc (hd' u hux.symm)
    rw [Function.update_of_ne hu, Function.update_of_ne hx] at hc
    exact h.p2 u x hux hc
  · intro y hy
    rw [Function.update_of_ne (hww y hy), dg_update _ _ _ _ _ _ (hne y hy)]
    exact h.p3 y hy

theorem card_filter_update {n : ℕ} (c : Fin n → Fin 4) (Y : Finset (Fin n)) (w : Fin n) (i l : Fin 4)
    (hw : w ∈ Y) :
    (Y.filter fun u => Function.update c w i u = l).card + (if c w = l then 1 else 0) =
      (Y.filter fun u => c u = l).card + (if i = l then 1 else 0) := by
  classical
  have h1 : ∀ d : Fin n → Fin 4, (Y.filter fun u => d u = l).card =
      ((Y.erase w).filter fun u => d u = l).card + (if d w = l then 1 else 0) := by
    intro d
    conv_lhs => rw [← insert_erase hw]
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  have h2 : ((Y.erase w).filter fun u => Function.update c w i u = l) =
      ((Y.erase w).filter fun u => c u = l) := by
    refine filter_congr fun u hu => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hu)]
  rw [h1 (Function.update c w i), h1 c, h2, Function.update_self]
  omega

theorem cnt_update {n : ℕ} (c : Fin n → Fin 4) (w : Fin n) (i l : Fin 4) :
    cnt (Function.update c w i) l + (if c w = l then 1 else 0) =
      cnt c l + (if i = l then 1 else 0) :=
  card_filter_update c univ w i l (mem_univ _)

def yc {n : ℕ} (c : Fin n → Fin 4) (Y : Finset (Fin n)) (i : Fin 4) : ℕ :=
  (Y.filter fun u => c u = i).card

theorem yc_insert {n : ℕ} (c : Fin n → Fin 4) (Y : Finset (Fin n)) (w : Fin n) (i l : Fin 4)
    (hw : w ∉ Y) : yc (Function.update c w i) (insert w Y) l = yc c Y l + if i = l then 1 else 0 := by
  unfold yc
  have h2 : (Y.filter fun u => Function.update c w i u = l) = (Y.filter fun u => c u = l) := by
    refine filter_congr fun u hu => ?_
    rw [Function.update_of_ne (by rintro rfl; exact hw hu)]
  rw [filter_insert, Function.update_self, h2]
  split_ifs
  · rw [card_insert_of_notMem (by simp [hw])]
  · rfl

theorem yc_same {n : ℕ} (c : Fin n → Fin 4) (Y : Finset (Fin n)) (w : Fin n) (i l : Fin 4)
    (hw : w ∉ Y) : yc (Function.update c w i) Y l = yc c Y l := by
  unfold yc
  congr 1
  refine filter_congr fun u hu => ?_
  rw [Function.update_of_ne (by rintro rfl; exact hw hu)]

theorem recolor {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (c₀ : Fin n → Fin 4)
    (β : Fin 4 → ℕ) (hβ : β 0 + β 1 + β 2 + β 3 = n) (N₀ : ℕ)
    (hs : ∀ i j k : Fin 4, 3 * cnt c₀ i + 2 * (N₀ * 512) < 2 * (cnt c₀ j + cnt c₀ k))
    (hs2 : ∀ i, N₀ * 512 + 8 < cnt c₀ i) :
    ∀ N m : ℕ, N + m ≤ N₀ → ∀ c C Y, RInv F c₀ c C Y → C.card ≤ 2 * m →
      (∀ i, (yc c Y i = 0 ∧ β i ≤ cnt c i) ∨ (yc c Y i + cnt c₀ i ≤ cnt c i ∧ cnt c i ≤ β i)) →
      (cnt c 0 - β 0) + (cnt c 1 - β 1) + (cnt c 2 - β 2) + (cnt c 3 - β 3) ≤ N →
      ∃ c' C' Y', RInv F c₀ c' C' Y' ∧ C'.card ≤ 2 * N₀ ∧ (∀ i, cnt c' i = β i) ∧
        ∀ i, yc c' Y' i = 0 ∨ yc c' Y' i + cnt c₀ i ≤ β i := by
  classical
  intro N
  have hfin : ∀ m, m ≤ N₀ → ∀ c C Y, RInv F c₀ c C Y → C.card ≤ 2 * m →
      (∀ i, (yc c Y i = 0 ∧ β i ≤ cnt c i) ∨ (yc c Y i + cnt c₀ i ≤ cnt c i ∧ cnt c i ≤ β i)) →
      (∀ i, cnt c i = β i) →
      ∃ c' C' Y', RInv F c₀ c' C' Y' ∧ C'.card ≤ 2 * N₀ ∧ (∀ i, cnt c' i = β i) ∧
        ∀ i, yc c' Y' i = 0 ∨ yc c' Y' i + cnt c₀ i ≤ β i := by
    intro m hm c C Y hI hC hq he
    refine ⟨c, C, Y, hI, by omega, he, fun i => ?_⟩
    rcases hq i with h | h
    · exact Or.inl h.1
    · exact Or.inr (h.1.trans h.2)
  induction N with
  | zero =>
    intro m hm c C Y hI hC hq hN
    refine hfin m (by omega) c C Y hI hC hq ?_
    have h := cnt_sum c
    have b0 : cnt c 0 = β 0 := by omega
    have b1 : cnt c 1 = β 1 := by omega
    have b2 : cnt c 2 = β 2 := by omega
    have b3 : cnt c 3 = β 3 := by omega
    intro i
    fin_cases i
    exacts [b0, b1, b2, b3]
  | succ N ih =>
    intro m hm c C Y hI hC hq hN
    by_cases he : ∀ i, cnt c i = β i
    · exact hfin m (by omega) c C Y hI hC hq he
    have hsum := cnt_sum c
    have hex : ∃ i j, cnt c i < β i ∧ β j < cnt c j := by
      by_contra hno
      push Not at hno
      apply he
      by_cases h1 : ∃ i, cnt c i < β i
      · obtain ⟨i, hi⟩ := h1
        have h2 := hno i
        have a0 := h2 0 hi; have a1 := h2 1 hi; have a2 := h2 2 hi; have a3 := h2 3 hi
        have b0 : cnt c 0 = β 0 := by omega
        have b1 : cnt c 1 = β 1 := by omega
        have b2 : cnt c 2 = β 2 := by omega
        have b3 : cnt c 3 = β 3 := by omega
        intro i
        fin_cases i
        exacts [b0, b1, b2, b3]
      · push Not at h1
        have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
        have b0 : cnt c 0 = β 0 := by omega
        have b1 : cnt c 1 = β 1 := by omega
        have b2 : cnt c 2 = β 2 := by omega
        have b3 : cnt c 3 = β 3 := by omega
        intro i
        fin_cases i
        exacts [b0, b1, b2, b3]
    obtain ⟨i, j, hi, hj⟩ := hex
    have hij : i ≠ j := by rintro rfl; omega
    have hR : (fz F C).card ≤ N₀ * 512 :=
      calc (fz F C).card ≤ C.card * 256 := card_fz hF C
        _ ≤ (2 * N₀) * 256 := Nat.mul_le_mul_right _ (hC.trans (Nat.mul_le_mul_left _ (by omega)))
        _ = N₀ * 512 := by ring
    have hC0 : ∀ u, u ∉ fz F C → u ∉ C ∧ (∀ y ∈ Y, Disjoint (B2 F u) (B2 F y)) ∧
        ∀ l, dg F c l u = dg F c₀ l u := by
      intro u hu
      have hf := fz_far hu
      refine ⟨fun h => far_ne (hf u h) (self_nb u) rfl, fun y hy => hf y (hI.p1 hy), fun l => ?_⟩
      unfold dg
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      refine and_congr_right fun hx => ?_
      rw [hI.p0 x (fun h => far_ne (hf x h) (mem_nb.2 (Or.inr hx)) rfl)]
    rcases pick F hF c₀ (fz F C) i j hij
      (fun i j k => by have := hs i j k; omega) (fun i => by have := hs2 i; omega) with
      ⟨w, hwR, hwj, hwd⟩ | ⟨k, hki, hkj, w, v, hwR, hwk, hwd, hvR, hvw, hvj, hvd⟩
    · obtain ⟨hwC, hwY, hdw⟩ := hC0 w hwR
      have hcw : c w = j := (hI.p0 w hwC).trans hwj
      have hI' := hI.good w i hwC hwY (by rw [hdw]; exact hwd)
      have hcnt := cnt_update c w i
      have hyc := fun l => yc_insert c Y w i l (fun h => hwC (hI.p1 h))
      rw [hcw] at hcnt
      refine ih (m + 1) (by omega) _ _ _ hI' ?_ ?_ ?_
      · have := card_insert_le w C; omega
      · intro l
        have h1 := hcnt l
        have h2 := hyc l
        have h3 := hq l
        by_cases hli : i = l
        · subst hli
          rw [if_pos rfl, if_neg hij.symm] at h1
          rw [if_pos rfl] at h2
          omega
        by_cases hlj : j = l
        · subst hlj
          rw [if_neg hij, if_pos rfl] at h1
          rw [if_neg hij] at h2
          omega
        · rw [if_neg hli, if_neg hlj] at h1
          rw [if_neg hli] at h2
          omega
      · have hone : ∀ j : Fin 4, (if j = 0 then 1 else 0) + (if j = 1 then 1 else 0) +
            (if j = 2 then 1 else 0) + (if j = 3 then 1 else 0) = 1 := by decide
        have hj1 := hone j
        have hl : ∀ l, (cnt (Function.update c w i) l - β l) + (if j = l then 1 else 0) = cnt c l - β l := by
          intro l
          have h1 := hcnt l
          by_cases hli : i = l
          · subst hli
            rw [if_pos rfl, if_neg hij.symm] at h1
            rw [if_neg hij.symm]
            omega
          by_cases hlj : j = l
          · subst hlj
            rw [if_neg hij, if_pos rfl] at h1
            rw [if_pos rfl]
            omega
          · rw [if_neg hli, if_neg hlj] at h1
            rw [if_neg hlj]
            omega
        have a0 := hl 0; have a1 := hl 1; have a2 := hl 2; have a3 := hl 3
        omega
    · obtain ⟨hwC, hwY, hdw⟩ := hC0 w hwR
      obtain ⟨hvC, hvY, hdv⟩ := hC0 v hvR
      have hcw : c w = k := (hI.p0 w hwC).trans hwk
      have hcv : c v = j := (hI.p0 v hvC).trans hvj
      have hwv : w ≠ v := by rintro rfl; exact hvw (self_nb _)
      have hI1 := hI.free v k hvY (by rw [hdv]; exact hvd)
      have hI' := hI1.good w i (by simp [hwv, hwC]) hwY
        (by rw [dg_update _ _ _ _ _ _ hvw, hdw]; exact hwd)
      have hcnt1 := cnt_update c v k
      have hcnt2 := cnt_update (Function.update c v k) w i
      have hyc := fun l => yc_insert (Function.update c v k) Y w i l (fun h => hwC (hI.p1 h))
      have hyc1 := fun l => yc_same c Y v k l (fun h => hvC (hI.p1 h))
      rw [hcv] at hcnt1
      rw [Function.update_of_ne hwv, hcw] at hcnt2
      have hcnt : ∀ l, cnt (Function.update (Function.update c v k) w i) l + (if j = l then 1 else 0)
          = cnt c l + (if i = l then 1 else 0) := by
        intro l
        have := hcnt1 l
        have := hcnt2 l
        omega
      refine ih (m + 1) (by omega) _ _ _ hI' ?_ ?_ ?_
      · have := card_insert_le v C
        have := card_insert_le w (insert v C)
        omega
      · intro l
        have h1 := hcnt l
        have h2 := hyc l
        have h4 := hyc1 l
        have h3 := hq l
        by_cases hli : i = l
        · subst hli
          rw [if_pos rfl, if_neg hij.symm] at h1
          rw [if_pos rfl] at h2
          omega
        by_cases hlj : j = l
        · subst hlj
          rw [if_neg hij, if_pos rfl] at h1
          rw [if_neg hij] at h2
          omega
        · rw [if_neg hli, if_neg hlj] at h1
          rw [if_neg hli] at h2
          omega
      · have hone : ∀ j : Fin 4, (if j = 0 then 1 else 0) + (if j = 1 then 1 else 0) +
            (if j = 2 then 1 else 0) + (if j = 3 then 1 else 0) = 1 := by decide
        have hj1 := hone j
        have hl : ∀ l, (cnt (Function.update (Function.update c v k) w i) l - β l) + (if j = l then 1 else 0) = cnt c l - β l := by
          intro l
          have h1 := hcnt l
          by_cases hli : i = l
          · subst hli
            rw [if_pos rfl, if_neg hij.symm] at h1
            rw [if_neg hij.symm]
            omega
          by_cases hlj : j = l
          · subst hlj
            rw [if_neg hij, if_pos rfl] at h1
            rw [if_pos rfl]
            omega
          · rw [if_neg hli, if_neg hlj] at h1
            rw [if_neg hlj]
            omega
        have a0 := hl 0; have a1 := hl 1; have a2 := hl 2; have a3 := hl 3
        omega

theorem core {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (c₀ b : Fin n → Fin 4)
    (hc : ∀ u v, F.Adj u v → c₀ u ≠ c₀ v) (X : Finset (Fin n)) (N₀ e a : ℕ)
    (hs : ∀ i j k : Fin 4, 3 * cnt c₀ i + 2 * (N₀ * 512) < 2 * (cnt c₀ j + cnt c₀ k))
    (hs2 : ∀ i, N₀ * 512 + 8 < cnt c₀ i)
    (hN : (cnt c₀ 0 - cnt b 0) + (cnt c₀ 1 - cnt b 1) + (cnt c₀ 2 - cnt b 2)
      + (cnt c₀ 3 - cnt b 3) ≤ N₀)
    (htyp : ∀ y, y ∉ X → (univ.filter fun x => Hᶜ.Adj y x ∧ b x ≠ b y).card ≤ e)
    (hexc : ∀ y ∈ X, ∀ i, i ≠ b y → (univ.filter fun x => Hᶜ.Adj y x ∧ b x = i).card ≤ a)
    (hsize : ∀ i, 4 * N₀ + X.card + a + 6 * e < cnt b i)
    (hsize2 : ∀ i, (2 * N₀ + X.card) * 256 < cnt b i)
    (hM : ∀ i, cnt b i ≤ cnt c₀ i ∨ ∃ M : Finset (Fin n × Fin n), M.card = cnt b i - cnt c₀ i ∧
      (∀ m ∈ M, b m.1 = i ∧ b m.2 = i ∧ H.Adj m.1 m.2 ∧ (m.1 ∉ X ∨ m.2 ∉ X)) ∧
      (∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → m.1 ≠ m'.1 ∧ m.1 ≠ m'.2 ∧ m.2 ≠ m'.1 ∧ m.2 ≠ m'.2)) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  obtain ⟨c, C, Y, hI, hC, hcnt, hyc⟩ := recolor F hF c₀ (cnt b) (cnt_sum b) N₀ hs hs2 N₀ 0 (by omega)
    c₀ ∅ ∅ ⟨by simp, by simp, fun u v h h' => absurd h' (hc u v h), by simp, by simp⟩ (by simp)
    (fun i => by
      have h0 : yc c₀ ∅ i = 0 := by simp [yc]
      rw [h0]
      rcases le_total (cnt b i) (cnt c₀ i) with h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨by omega, h⟩) hN
  have hYc : Y.card ≤ 2 * N₀ := (card_le_card hI.p1).trans hC
  -- choose matching edges
  have hm : ∀ i, ∃ m : Fin n → Fin n × Fin n, (∀ w ∈ Y, c w = i → b (m w).1 = i ∧ b (m w).2 = i ∧
      H.Adj (m w).1 (m w).2 ∧ ((m w).1 ∉ X ∨ (m w).2 ∉ X)) ∧
      ∀ w ∈ Y, ∀ w' ∈ Y, c w = i → c w' = i → w ≠ w' → (m w).1 ≠ (m w').1 ∧ (m w).1 ≠ (m w').2 ∧
        (m w).2 ≠ (m w').1 ∧ (m w).2 ≠ (m w').2 := by
    intro i
    by_cases h0 : yc c Y i = 0
    · have h1 : ∀ w ∈ Y, c w ≠ i := by
        intro w hw hcw
        have : w ∈ Y.filter fun u => c u = i := mem_filter.2 ⟨hw, hcw⟩
        rw [card_eq_zero.1 h0] at this
        exact absurd this (notMem_empty _)
      exact ⟨fun w => (w, w), fun w hw h => absurd h (h1 w hw), fun w hw _ _ h => absurd h (h1 w hw)⟩
    have h1 : yc c Y i + cnt c₀ i ≤ cnt b i := (hyc i).resolve_left h0
    rcases hM i with h2 | ⟨M, hMc, hM1, hM2⟩
    · omega
    have hle : Fintype.card {w // w ∈ Y.filter fun u => c u = i} ≤ Fintype.card {m // m ∈ M} := by
      rw [Fintype.card_coe, Fintype.card_coe]
      change yc c Y i ≤ _
      omega
    obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun w => if h : w ∈ Y.filter fun u => c u = i then (φ ⟨w, h⟩).1 else (w, w), ?_, ?_⟩
    · intro w hw hcw
      have h : w ∈ Y.filter fun u => c u = i := mem_filter.2 ⟨hw, hcw⟩
      simp only [dif_pos h]
      exact hM1 _ (φ ⟨w, h⟩).2
    · intro w hw w' hw' hcw hcw' hne
      have h : w ∈ Y.filter fun u => c u = i := mem_filter.2 ⟨hw, hcw⟩
      have h' : w' ∈ Y.filter fun u => c u = i := mem_filter.2 ⟨hw', hcw'⟩
      simp only [dif_pos h, dif_pos h']
      refine hM2 _ (φ ⟨w, h⟩).2 _ (φ ⟨w', h'⟩).2 fun heq => hne ?_
      exact congrArg Subtype.val (φ.injective (Subtype.ext heq))
  choose m0 hm1 hm2 using hm
  let m : Fin n → Fin n × Fin n := fun w => m0 (c w) w
  have hmA : ∀ w ∈ Y, b (m w).1 = c w ∧ b (m w).2 = c w ∧
      H.Adj (m w).1 (m w).2 ∧ ((m w).1 ∉ X ∨ (m w).2 ∉ X) := fun w hw => hm1 (c w) w hw rfl
  have hmB : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' → (m w).1 ≠ (m w').1 ∧ (m w).1 ≠ (m w').2 ∧
        (m w).2 ≠ (m w').1 ∧ (m w).2 ≠ (m w').2 := by
    intro w hw w' hw' hne
    by_cases h : c w' = c w
    · have := hm2 (c w) w hw w' hw' rfl h hne
      change (m0 (c w) w).1 ≠ (m0 (c w') w').1 ∧ (m0 (c w) w).1 ≠ (m0 (c w') w').2 ∧
        (m0 (c w) w).2 ≠ (m0 (c w') w').1 ∧ (m0 (c w) w).2 ≠ (m0 (c w') w').2
      rw [h]; exact this
    · obtain ⟨a1, a2, -⟩ := hmA w hw
      obtain ⟨b1, b2, -⟩ := hmA w' hw'
      refine ⟨fun hh => h ?_, fun hh => h ?_, fun hh => h ?_, fun hh => h ?_⟩
      · rw [← a1, ← b1, hh]
      · rw [← a1, ← b2, hh]
      · rw [← a2, ← b1, hh]
      · rw [← a2, ← b2, hh]
  -- partner
  have hp : ∀ w, ∃ v, (∀ x, w ∈ Y → F.Adj w x → c x = c w → x = v) ∧ (v = w ∨ F.Adj w v ∧ c v = c w) := by
    intro w
    by_cases h : ∃ x, F.Adj w x ∧ c x = c w
    · obtain ⟨v, hv⟩ := h
      refine ⟨v, fun x hw hx hcx => ?_, Or.inr hv⟩
      have h1 := card_le_one.1 (hI.p3 w hw)
      exact h1 x (by simp [hx, hcx]) v (by simp [hv])
    · exact ⟨w, fun x _ hx hcx => absurd ⟨x, hx, hcx⟩ h, Or.inl rfl⟩
  choose p hp1 hp2 using hp
  have hpn : ∀ w, p w ∈ nb F w := fun w => mem_nb.2 ((hp2 w).imp id And.left)
  let P1 : Finset (Fin n × Fin n) := Y.image (fun w => (w, (m w).1)) ∪
    (Y.filter fun w => p w ≠ w).image (fun w => (p w, (m w).2))
  let E := X \ P1.image Prod.snd
  have hEX : E.card ≤ X.card := card_le_card sdiff_subset
  obtain ⟨u, hu1, hu2⟩ := greedy F hF c b Y E (fun i => by
    rw [hcnt i]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (hsize2 i))
  let P := P1 ∪ E.image fun x => (u x, x)
  have hPcase : ∀ q ∈ P, (∃ w ∈ Y, q = (w, (m w).1)) ∨ (∃ w ∈ Y, p w ≠ w ∧ q = (p w, (m w).2)) ∨
      ∃ x ∈ E, q = (u x, x) := by
    intro q hq
    simp only [P, P1, mem_union, mem_image, mem_filter] at hq
    rcases hq with (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨x, hx, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr (Or.inl ⟨w, hw.1, hw.2, rfl⟩)
    · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
  have hP1 : ∀ w ∈ Y, (w, (m w).1) ∈ P1 := fun w hw =>
    mem_union_left _ (mem_image.2 ⟨w, hw, rfl⟩)
  have hP2 : ∀ w ∈ Y, p w ≠ w → (p w, (m w).2) ∈ P1 := fun w hw h =>
    mem_union_right _ (mem_image.2 ⟨w, mem_filter.2 ⟨hw, h⟩, rfl⟩)
  have hE1 : ∀ q ∈ P1, q.2 ∉ E := fun q hq h => (mem_sdiff.1 h).2 (mem_image_of_mem _ hq)
  -- two pairs with close first coordinates belong to one center
  have hclose : ∀ q ∈ P, ∀ r ∈ P, ∀ z, z ∈ nb F q.1 → z ∈ nb F r.1 → q = r ∨
      ∃ w ∈ Y, p w ≠ w ∧ ((q = (w, (m w).1) ∧ r = (p w, (m w).2)) ∨
        (r = (w, (m w).1) ∧ q = (p w, (m w).2))) := by
    intro q hq r hr z hzq hzr
    have hYY : ∀ w ∈ Y, ∀ w' ∈ Y, ∀ x ∈ nb F w, ∀ x' ∈ nb F w', z ∈ nb F x → z ∈ nb F x' → w = w' := by
      intro w hw w' hw' x hx x' hx' h1 h2
      by_contra hne
      exact disjoint_left.1 (hI.p4 w hw w' hw' hne) (mem_B2 hx h1) (mem_B2 hx' h2)
    have hYE : ∀ w ∈ Y, ∀ x ∈ E, ∀ y ∈ nb F w, z ∈ nb F y → z ∈ nb F (u x) → False := by
      intro w hw x hx y hy h1 h2
      exact disjoint_left.1 ((hu1 x hx).2 w hw) (mem_B2 (self_nb _) h2) (mem_B2 hy h1)
    rcases hPcase q hq with ⟨w, hw, rfl⟩ | ⟨w, hw, hpw, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases hPcase r hr with ⟨w', hw', rfl⟩ | ⟨w', hw', hpw', rfl⟩ | ⟨x', hx', rfl⟩
    · obtain rfl := hYY w hw w' hw' _ (self_nb _) _ (self_nb _) hzq hzr
      exact Or.inl rfl
    · obtain rfl := hYY w hw w' hw' _ (self_nb _) _ (hpn _) hzq hzr
      exact Or.inr ⟨w, hw, hpw', Or.inl ⟨rfl, rfl⟩⟩
    · exact (hYE w hw x' hx' _ (self_nb _) hzq hzr).elim
    · obtain rfl := hYY w hw w' hw' _ (hpn _) _ (self_nb _) hzq hzr
      exact Or.inr ⟨w, hw, hpw, Or.inr ⟨rfl, rfl⟩⟩
    · obtain rfl := hYY w hw w' hw' _ (hpn _) _ (hpn _) hzq hzr
      exact Or.inl rfl
    · exact (hYE w hw x' hx' _ (hpn _) hzq hzr).elim
    · exact (hYE w' hw' x hx _ (self_nb _) hzr hzq).elim
    · exact (hYE w' hw' x hx _ (hpn _) hzr hzq).elim
    · left
      by_contra hne
      have hxx : x ≠ x' := by rintro rfl; exact hne rfl
      exact disjoint_left.1 (hu2 x hx x' hx' hxx) (mem_B2 (self_nb _) hzq) (mem_B2 (self_nb _) hzr)
  have hPb : ∀ q ∈ P, b q.2 = c q.1 := by
    intro q hq
    rcases hPcase q hq with ⟨w, hw, rfl⟩ | ⟨w, hw, hpw, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (hmA w hw).1
    · rw [(hmA w hw).2.1]
      exact ((hp2 w).resolve_left hpw).2.symm
    · exact (hu1 x hx).1.symm
  have hinj : ∀ q ∈ P, ∀ r ∈ P, q.1 = r.1 ↔ q.2 = r.2 := by
    intro q hq r hr
    constructor
    · intro h
      rcases hclose q hq r hr q.1 (self_nb _) (h ▸ self_nb _) with h1 | ⟨w, hw, hpw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [h1]
      · exact absurd h.symm hpw
      · exact absurd h hpw
    · intro h
      rcases hPcase q hq with ⟨w, hw, rfl⟩ | ⟨w, hw, hpw, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases hPcase r hr with ⟨w', hw', rfl⟩ | ⟨w', hw', hpw', rfl⟩ | ⟨x', hx', rfl⟩
      · by_contra hne; exact (hmB w hw w' hw' hne).1 h
      · by_cases hww : w = w'
        · subst hww; exact absurd h (hmA w hw).2.2.1.ne
        · exact absurd h (hmB w hw w' hw' hww).2.1
      · exact absurd hx' (by have := hE1 _ (hP1 w hw); simp only at h this; rwa [h] at this)
      · by_cases hww : w = w'
        · subst hww; exact absurd h.symm (hmA w hw).2.2.1.ne
        · exact absurd h (hmB w hw w' hw' hww).2.2.1
      · by_cases hww : w = w'
        · subst hww; rfl
        · exact absurd h (hmB w hw w' hw' hww).2.2.2
      · exact absurd hx' (by have := hE1 _ (hP2 w hw hpw); simp only at h this; rwa [h] at this)
      · exact absurd hx (by have := hE1 _ (hP1 w' hw'); simp only at h this; rwa [← h] at this)
      · exact absurd hx (by have := hE1 _ (hP2 w' hw' hpw'); simp only at h this; rwa [← h] at this)
      · simp only at h; subst h; rfl
  obtain ⟨σ₀, hσc, hσP⟩ := extend_pairs c b (fun i => hcnt i) P hPb hinj
  let Z := P.image Prod.fst
  have hXZ : ∀ v, σ₀ v ∈ X → v ∈ Z := by
    intro v hv
    have : ∃ q ∈ P, q.2 = σ₀ v := by
      by_cases h : σ₀ v ∈ P1.image Prod.snd
      · obtain ⟨q, hq, h⟩ := mem_image.1 h
        exact ⟨q, mem_union_left _ hq, h⟩
      · exact ⟨(u (σ₀ v), σ₀ v), mem_union_right _ (mem_image.2 ⟨σ₀ v, mem_sdiff.2 ⟨hv, h⟩, rfl⟩), rfl⟩
    obtain ⟨q, hq, h⟩ := this
    rw [← hσP q hq] at h
    exact mem_image.2 ⟨q, hq, σ₀.injective h⟩
  have hYZ : ∀ w ∈ Y, w ∈ Z := fun w hw => mem_image.2 ⟨_, mem_union_left _ (hP1 w hw), rfl⟩
  have hbi : ∀ v w, F.Adj v w → v ∉ Z → c v ≠ c w := by
    intro v w hvw hv hcc
    rcases hI.p2 v w hvw hcc with h | h
    · exact hv (hYZ v h)
    · have h1 := hp1 w v h hvw.symm hcc
      refine hv (mem_image.2 ⟨_, mem_union_left _ (hP2 w h ?_), h1.symm⟩)
      rw [← h1]; exact hvw.ne
  have hZc : Z.card ≤ 4 * N₀ + X.card := by
    have h1 : Z.card ≤ P.card := card_image_le
    have h2 : P.card ≤ P1.card + (E.image fun x => (u x, x)).card := card_union_le _ _
    have h3 : (E.image fun x => (u x, x)).card ≤ E.card := card_image_le
    have h4 : P1.card ≤ _ := card_union_le _ _
    have h5 : (Y.image (fun w => (w, (m w).1))).card ≤ Y.card := card_image_le
    have h6 : ((Y.filter fun w => p w ≠ w).image (fun w => (p w, (m w).2))).card ≤ _ := card_image_le
    have h7 : (Y.filter fun w => p w ≠ w).card ≤ Y.card := card_filter_le _ _
    omega
  obtain ⟨σ, hσ⟩ := switch F Hᶜ c b Z X σ₀ e a hF hσc (by
      intro v hv w hw hvw
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hw
      rw [hσP q hq, hσP r hr]
      rcases hclose q hq r hr q.1 (self_nb _) (mem_nb.2 (Or.inr hvw.symm)) with
        h1 | ⟨w, hwY, hpw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [h1] at hvw; exact absurd rfl hvw.ne
      · exact fun h => (SimpleGraph.compl_adj _ _ _).1 h |>.2 (hmA w hwY).2.2.1
      · exact fun h => (SimpleGraph.compl_adj _ _ _).1 h |>.2 (hmA w hwY).2.2.1.symm)
    hbi hXZ (by
      intro v hv w w' hvw hvw' hw hw'
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (hXZ w hw)
      obtain ⟨r, hr, rfl⟩ := mem_image.1 (hXZ w' hw')
      rw [hσP q hq] at hw
      rw [hσP r hr] at hw'
      rcases hclose q hq r hr v (mem_nb.2 (Or.inr hvw.symm)) (mem_nb.2 (Or.inr hvw'.symm)) with
        h1 | ⟨w, hwY, hpw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [h1]
      · rcases (hmA w hwY).2.2.2 with h | h
        · exact absurd hw h
        · exact absurd hw' h
      · rcases (hmA w hwY).2.2.2 with h | h
        · exact absurd hw' h
        · exact absurd hw h)
    htyp hexc (fun i => by
      have h1 := hsize i
      have h2 := hcnt i
      change _ < cnt c i
      omega)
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

theorem balance {n : ℕ} (P : Fin 4 → Finset (Fin n)) (κ : Fin 4 → ℕ)
    (hκ : κ 0 + κ 1 + κ 2 + κ 3 = n) :
    ∀ N : ℕ, ∀ b : Fin n → Fin 4, (∀ i, ∀ y ∈ P i, b y = i) →
      (cnt b 0 - κ 0) + (cnt b 1 - κ 1) + (cnt b 2 - κ 2) + (cnt b 3 - κ 3) ≤ N →
      ∃ b' : Fin n → Fin 4, (∀ i, ∀ y ∈ P i, b' y = i) ∧
        (univ.filter fun y => b' y ≠ b y).card ≤ N ∧
        ∀ i, cnt b' i ≤ κ i ∨ ∀ y, b' y = i → y ∈ P i := by
  classical
  intro N
  induction N with
  | zero =>
    intro b hb hN
    refine ⟨b, hb, by simp, fun i => Or.inl ?_⟩
    have b0 : cnt b 0 ≤ κ 0 := by omega
    have b1 : cnt b 1 ≤ κ 1 := by omega
    have b2 : cnt b 2 ≤ κ 2 := by omega
    have b3 : cnt b 3 ≤ κ 3 := by omega
    fin_cases i
    exacts [b0, b1, b2, b3]
  | succ N ih =>
    intro b hb hN
    by_cases hok : ∀ i, cnt b i ≤ κ i ∨ ∀ y, b y = i → y ∈ P i
    · exact ⟨b, hb, by simp, hok⟩
    push Not at hok
    obtain ⟨i, hi, y, hyi, hyP⟩ := hok
    have hsum := cnt_sum b
    have hex : ∃ j, cnt b j < κ j := by
      by_contra hno
      push Not at hno
      have a0 := hno 0; have a1 := hno 1; have a2 := hno 2; have a3 := hno 3
      have b0 : cnt b 0 ≤ κ 0 := by omega
      have b1 : cnt b 1 ≤ κ 1 := by omega
      have b2 : cnt b 2 ≤ κ 2 := by omega
      have b3 : cnt b 3 ≤ κ 3 := by omega
      have : ∀ i, cnt b i ≤ κ i := by
        intro i
        fin_cases i
        exacts [b0, b1, b2, b3]
      exact absurd (this i) (not_le.2 hi)
    obtain ⟨j, hj⟩ := hex
    have hij : i ≠ j := by rintro rfl; omega
    have hcnt := cnt_update b y j
    rw [hyi] at hcnt
    have hone : ∀ j : Fin 4, (if j = 0 then 1 else 0) + (if j = 1 then 1 else 0) +
      (if j = 2 then 1 else 0) + (if j = 3 then 1 else 0) = 1 := by decide
    have hi1 := hone i
    have hl : ∀ l, (cnt (Function.update b y j) l - κ l) + (if i = l then 1 else 0) = cnt b l - κ l := by
      intro l
      have h1 := hcnt l
      by_cases hli : i = l
      · subst hli
        rw [if_pos rfl, if_neg hij.symm] at h1
        rw [if_pos rfl]
        omega
      by_cases hlj : j = l
      · subst hlj
        rw [if_neg hij, if_pos rfl] at h1
        rw [if_neg hij]
        omega
      · rw [if_neg hli, if_neg hlj] at h1
        rw [if_neg hli]
        omega
    have a0 := hl 0; have a1 := hl 1; have a2 := hl 2; have a3 := hl 3
    obtain ⟨b', h1, h2, h3⟩ := ih (Function.update b y j) (by
      intro l z hz
      by_cases hzy : z = y
      · subst hzy
        have := hb l z hz
        rw [hyi] at this
        subst this
        exact absurd hz hyP
      · rw [Function.update_of_ne hzy]; exact hb l z hz) (by omega)
    refine ⟨b', h1, ?_, h3⟩
    have hsub : (univ.filter fun z => b' z ≠ b z) ⊆
        insert y (univ.filter fun z => b' z ≠ Function.update b y j z) := by
      intro z hz
      rw [mem_filter] at hz
      by_cases hzy : z = y
      · simp [hzy]
      · refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [Function.update_of_ne hzy]; exact hz.2
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ h2))

theorem cnt_diff {n : ℕ} (b b' : Fin n → Fin 4) (i : Fin 4) :
    cnt b i ≤ cnt b' i + (univ.filter fun y => b y ≠ b' y).card := by
  classical
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
  by_cases h : b x = b' x
  · left; rw [← h]; exact hx
  · right; exact h

theorem pick_perm (n : ℕ) (κ p : Fin 4 → ℕ) (hκ : κ 0 + κ 1 + κ 2 + κ 3 = n)
    (he : ∀ i j, κ i ≤ κ j + 1) (hp : p 0 + p 1 + p 2 + p 3 ≤ n) :
    ∃ π : Equiv.Perm (Fin 4), ∀ i, κ (π i) < p i → n ≤ 4 * κ (π i) + 2 := by
  by_cases h : ∀ i, n ≤ 4 * κ i + 2
  · exact ⟨1, fun i _ => h _⟩
  push Not at h
  obtain ⟨i₁, h1⟩ := h
  have hex : ∃ i₀, p i₀ ≤ κ i₁ := by
    by_contra hno
    push Not at hno
    have a0 := hno 0; have a1 := hno 1; have a2 := hno 2; have a3 := hno 3
    have c0 := he 0 i₁; have c1 := he 1 i₁; have c2 := he 2 i₁; have c3 := he 3 i₁
    have : κ i₁ = κ 0 ∨ κ i₁ = κ 1 ∨ κ i₁ = κ 2 ∨ κ i₁ = κ 3 := by
      fin_cases i₁ <;> simp
    omega
  obtain ⟨i₀, h0⟩ := hex
  refine ⟨Equiv.swap i₀ i₁, fun i hi => ?_⟩
  by_cases hii : i = i₀
  · subst hii
    rw [Equiv.swap_apply_left] at hi
    omega
  have hne : Equiv.swap i₀ i₁ i ≠ i₁ := by
    intro h2
    apply hii
    have := congrArg (Equiv.swap i₀ i₁) h2
    simpa using this
  generalize Equiv.swap i₀ i₁ i = k at hne hi ⊢
  have a0 := he 0 i₁; have a1 := he 1 i₁; have a2 := he 2 i₁; have a3 := he 3 i₁
  have : κ i₁ + κ k + (κ i₁ + 1) + (κ i₁ + 1) ≥ n := by
    fin_cases i₁ <;> fin_cases k <;> simp at hne a0 a1 a2 a3 ⊢ <;> omega
  omega

theorem assemble {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (c₀ : Fin n → Fin 4)
    (hc : ∀ u v, F.Adj u v → c₀ u ≠ c₀ v) (hceq : ∀ i j, cnt c₀ i ≤ cnt c₀ j + 1)
    (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n)
    (b₀ : Fin n → Fin 4) (X₀ : Finset (Fin n)) (e : ℕ) (he : 1 ≤ e) (hen : 300000 * e ≤ n)
    (hX₀ : X₀.card ≤ e)
    (htyp : ∀ y, y ∉ X₀ → (univ.filter fun x => Hᶜ.Adj y x ∧ b₀ x ≠ b₀ y).card ≤ e)
    (hb1 : ∀ i, 4 * cnt b₀ i ≤ n + 4 * e) (hb2 : ∀ i, n ≤ 4 * cnt b₀ i + 4 * e) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  let g : Fin n → Fin 4 → ℕ := fun y i => (univ.filter fun x => Hᶜ.Adj y x ∧ b₀ x = i).card
  let P : Fin 4 → Finset (Fin n) := fun i => univ.filter fun y => 9 * n < 40 * g y i
  have hPdis : ∀ y i j, y ∈ P i → y ∈ P j → i = j := by
    intro y i j hi hj
    by_contra hij
    have h1 : g y i + g y j ≤ (univ.filter fun x => Hᶜ.Adj y x).card := by
      change (univ.filter fun x => Hᶜ.Adj y x ∧ b₀ x = i).card +
        (univ.filter fun x => Hᶜ.Adj y x ∧ b₀ x = j).card ≤ _
      rw [← card_union_of_disjoint]
      · refine card_le_card fun x hx => ?_
        simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
        tauto
      · rw [disjoint_left]
        intro x hx hx2
        simp only [mem_filter, mem_univ, true_and] at hx hx2
        exact hij (hx.2.symm.trans hx2.2)
    have h2 := hG y
    have h3 := (mem_filter.1 hi).2
    have h4 := (mem_filter.1 hj).2
    omega
  -- forced classes
  have hb1ex : ∀ y, ∃ i, (∀ j, y ∈ P j → i = j) ∧ (y ∉ X₀ → i = b₀ y) := by
    intro y
    by_cases h : ∃ j, y ∈ P j
    · obtain ⟨j, hj⟩ := h
      refine ⟨j, fun k hk => hPdis y j k hj hk, fun hy => ?_⟩
      by_contra hne
      have h1 := htyp y hy
      have h2 : g y j ≤ (univ.filter fun x => Hᶜ.Adj y x ∧ b₀ x ≠ b₀ y).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, by rw [hx.2]; exact hne⟩
      have h3 := (mem_filter.1 hj).2
      omega
    · exact ⟨b₀ y, fun j hj => absurd ⟨j, hj⟩ h, fun _ => rfl⟩
  choose b₁ hb1P hb1X using hb1ex
  have hd1 : (univ.filter fun y => b₁ y ≠ b₀ y).card ≤ e := by
    refine (card_le_card fun y hy => ?_).trans hX₀
    by_contra hyX
    exact (mem_filter.1 hy).2 (hb1X y hyX)
  -- permute colours
  have hPsum : (P 0).card + (P 1).card + (P 2).card + (P 3).card ≤ n := by
    have h1 : ∀ i, (P i).card ≤ cnt b₁ i := fun i => card_le_card fun y hy =>
      mem_filter.2 ⟨mem_univ _, hb1P y i hy⟩
    have h2 := cnt_sum b₁
    have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
    omega
  obtain ⟨π, hπ⟩ := pick_perm n (cnt c₀) (fun i => (P i).card) (cnt_sum c₀) hceq hPsum
  let c : Fin n → Fin 4 := fun u => π.symm (c₀ u)
  have hcc : ∀ i, cnt c i = cnt c₀ (π i) := by
    intro i
    unfold cnt
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, c]
    exact Equiv.symm_apply_eq π
  have hκ1 : ∀ i, 4 * cnt c i ≤ n + 3 ∧ n ≤ 4 * cnt c i + 3 := by
    intro i
    rw [hcc]
    have h := cnt_sum c₀
    generalize π i = k
    have a0 := hceq 0 k; have a1 := hceq 1 k; have a2 := hceq 2 k; have a3 := hceq 3 k
    have b0 := hceq k 0; have b1 := hceq k 1; have b2 := hceq k 2; have b3 := hceq k 3
    have : cnt c₀ k = cnt c₀ 0 ∨ cnt c₀ k = cnt c₀ 1 ∨ cnt c₀ k = cnt c₀ 2 ∨ cnt c₀ k = cnt c₀ 3 := by
      fin_cases k <;> simp
    omega
  have hs1 : ∀ i, cnt b₁ i ≤ cnt b₀ i + e := fun i => (cnt_diff b₁ b₀ i).trans (by omega)
  obtain ⟨b, hbP, hbd, hbI⟩ := balance P (cnt c) (cnt_sum c) (12 * e) b₁
    (fun i y hy => hb1P y i hy) (by
      have a0 := hs1 0; have a1 := hs1 1; have a2 := hs1 2; have a3 := hs1 3
      have b0 := hb1 0; have b1 := hb1 1; have b2 := hb1 2; have b3 := hb1 3
      have c0 := hκ1 0; have c1 := hκ1 1; have c2 := hκ1 2; have c3 := hκ1 3
      omega)
  let D := univ.filter fun y => b y ≠ b₀ y
  have hD : D.card ≤ 13 * e := by
    have : D ⊆ (univ.filter fun y => b y ≠ b₁ y) ∪ (univ.filter fun y => b₁ y ≠ b₀ y) := by
      intro y hy
      simp only [D, mem_union, mem_filter, mem_univ, true_and] at hy ⊢
      by_contra hno
      push Not at hno
      exact hy (hno.1.trans hno.2)
    have h1 := (card_le_card this).trans (card_union_le _ _)
    omega
  have hD' : (univ.filter fun y => b₀ y ≠ b y).card ≤ 13 * e := by
    refine le_trans (card_le_card fun y hy => ?_) hD
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2.symm⟩
  have hbu : ∀ i, cnt b i ≤ cnt b₀ i + 13 * e := fun i =>
    (cnt_diff b b₀ i).trans (Nat.add_le_add_left hD _)
  have hbl : ∀ i, cnt b₀ i ≤ cnt b i + 13 * e := fun i =>
    (cnt_diff b₀ b i).trans (Nat.add_le_add_left hD' _)
  have hXc : (X₀ ∪ D).card ≤ 14 * e := (card_union_le _ _).trans (by omega)
  refine core F H hF c b (fun u v h h' => hc u v h (π.symm.injective h')) (X₀ ∪ D) (60 * e)
    (14 * e) (9 * n / 40 + 13 * e) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j k
    have := hκ1 i; have := hκ1 j; have := hκ1 k
    omega
  · intro i
    have := hκ1 i
    omega
  · have a0 := hbl 0; have a1 := hbl 1; have a2 := hbl 2; have a3 := hbl 3
    have b0 := hb2 0; have b1 := hb2 1; have b2 := hb2 2; have b3 := hb2 3
    have c0 := hκ1 0; have c1 := hκ1 1; have c2 := hκ1 2; have c3 := hκ1 3
    omega
  · intro y hy
    simp only [mem_union, not_or] at hy
    have hyb : b y = b₀ y := by
      by_contra h; exact hy.2 (mem_filter.2 ⟨mem_univ _, h⟩)
    have h1 : (univ.filter fun x => Hᶜ.Adj y x ∧ b x ≠ b y) ⊆
        (univ.filter fun x => Hᶜ.Adj y x ∧ b₀ x ≠ b₀ y) ∪ D := by
      intro x hx
      simp only [D, mem_union, mem_filter, mem_univ, true_and] at hx ⊢
      by_cases h : b x = b₀ x
      · left; rw [← h, ← hyb]; exact hx
      · right; exact h
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := htyp y hy.1
    omega
  · intro y _ i hi
    have h1 : (univ.filter fun x => Hᶜ.Adj y x ∧ b x = i) ⊆
        (univ.filter fun x => Hᶜ.Adj y x ∧ b₀ x = i) ∪ D := by
      intro x hx
      simp only [D, mem_union, mem_filter, mem_univ, true_and] at hx ⊢
      by_cases h : b x = b₀ x
      · left; rw [← h]; exact hx
      · right; exact h
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : ¬ 9 * n < 40 * g y i := fun h =>
      hi (hbP i y (mem_filter.2 ⟨mem_univ _, h⟩)).symm
    change _ ≤ g y i + D.card at h2
    omega
  · intro i
    have := hbl i; have := hb2 i
    omega
  · intro i
    have := hbl i; have := hb2 i
    omega
  · intro i
    rcases hbI i with h | h
    · exact Or.inl h
    by_cases hle : cnt b i ≤ cnt c i
    · exact Or.inl hle
    right
    have hPi : ∀ y, y ∈ P i ↔ b y = i := fun y => ⟨hbP i y, h y⟩
    have hPc : (P i).card = cnt b i := by
      unfold cnt
      congr 1
      ext y
      simp [hPi]
    have hκP : n ≤ 4 * cnt c i + 2 := by
      rw [hcc]
      apply hπ
      rw [hPc, ← hcc]
      omega
    have u1 := hbu i
    have u2 := hb1 i
    have u3 := hbl i
    have u4 := hb2 i
    have u5 := hκ1 i
    obtain ⟨M, hM1, hM2, hM3⟩ := matching H (P i) (X₀ ∪ D) (n / 40 + 15 * e + 1) (cnt b i - cnt c i) (by
        intro y hy
        have h1 : P i ⊆ insert y (((P i).filter fun x => H.Adj y x) ∪
            (univ.filter fun x => Hᶜ.Adj y x)) := by
          intro x hx
          simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and, SimpleGraph.compl_adj]
          by_cases hxy : x = y
          · exact Or.inl hxy
          by_cases hxH : H.Adj y x
          · exact Or.inr (Or.inl ⟨hx, hxH⟩)
          · exact Or.inr (Or.inr ⟨fun h => hxy h.symm, hxH⟩)
        have h2 := (card_le_card h1).trans (card_insert_le _ _)
        have h3 := card_union_le ((P i).filter fun x => H.Adj y x) (univ.filter fun x => Hᶜ.Adj y x)
        have h4 := hG y
        omega) (by
        intro y hy
        have h1 : ((P i).filter fun x => H.Adj y x) ⊆
            ((univ.filter fun x => b₀ x = i) \ (univ.filter fun x => Hᶜ.Adj y x ∧ b₀ x = i)) ∪ D := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          have hx3 := (hPi x).1 hx1
          by_cases h : b x = b₀ x
          · refine mem_union_left _ (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, h ▸ hx3⟩, ?_⟩)
            intro h5
            exact ((SimpleGraph.compl_adj _ _ _).1 (mem_filter.1 h5).2.1).2 hx2
          · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
        have h2 := (card_le_card h1).trans (card_union_le _ _)
        rw [card_sdiff_of_subset (by
          intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          exact hx.2)] at h2
        have h3 := (mem_filter.1 hy).2
        change _ ≤ cnt b₀ i - g y i + D.card at h2
        omega) (by omega) _ le_rfl
    exact ⟨M, hM1, fun m hm => ⟨(hPi _).1 (hM2 m hm).1, (hPi _).1 (hM2 m hm).2.1, (hM2 m hm).2.2⟩, hM3⟩

theorem clean {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3) (c₀ : Fin n → Fin 4)
    (hc : ∀ u v, F.Adj u v → c₀ u ≠ c₀ v) (hceq : ∀ i j, cnt c₀ i ≤ cnt c₀ j + 1)
    (hG : ∀ y, 4 * (univ.filter fun x => Hᶜ.Adj y x).card + 3 ≤ n)
    (S : Fin 3 → Finset (Fin n)) (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (f e : ℕ) (hf : 1 ≤ f) (hfe : 30000000 * f ≤ e) (hen : 300000 * e ≤ n) (hen2 : n ≤ 600000 * e)
    (hS1 : ∀ i, n ≤ 4 * (S i).card + 4 * f)
    (hS2 : ∀ i, ((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card ≤ f * f) :
    ∃ φ : Fin n → Fin n, Function.Injective φ ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (φ u) (φ v) := by
  classical
  let Bd : Fin 3 → Finset (Fin n) := fun i =>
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
  let T : Fin 3 → Finset (Fin n) := fun i => S i \ Bd i
  have hTin : ∀ i, ∀ y ∈ T i, (S i).card ≤ 1 + f + ((S i).filter fun x => Hᶜ.Adj y x).card := by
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
    omega
  have hsplit : ∀ i y, ((S i).filter fun x => Hᶜ.Adj y x).card +
      (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ S i).card ≤ (univ.filter fun x => Hᶜ.Adj y x).card := by
    intro i y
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
  have hSup : ∀ i, 4 * (S i).card ≤ n + 4 * f + 1 := by
    intro i
    have h1 := le_card_sdiff (Bd i) (S i)
    have h2 := hBd i
    have h3 := hS1 i
    have h4 : 0 < (T i).card := by
      change 0 < (S i \ Bd i).card
      omega
    obtain ⟨y, hy⟩ := card_pos.1 h4
    have h5 := hTin i y hy
    have h6 := hsplit i y
    have h7 := hG y
    omega
  let b₀ : Fin n → Fin 4 := fun x => if x ∈ S 0 then 0 else if x ∈ S 1 then 1 else
    if x ∈ S 2 then 2 else 3
  have d01 : ∀ x, x ∈ S 0 → x ∉ S 1 := fun _ h => disjoint_left.1 (hS (by decide : (0 : Fin 3) ≠ 1)) h
  have d02 : ∀ x, x ∈ S 0 → x ∉ S 2 := fun _ h => disjoint_left.1 (hS (by decide : (0 : Fin 3) ≠ 2)) h
  have d12 : ∀ x, x ∈ S 1 → x ∉ S 2 := fun _ h => disjoint_left.1 (hS (by decide : (1 : Fin 3) ≠ 2)) h
  have b00 : ∀ x, b₀ x = 0 ↔ x ∈ S 0 := by
    intro x; simp only [b₀]; split_ifs <;> simp_all
  have b01 : ∀ x, b₀ x = 1 ↔ x ∈ S 1 := by
    intro x
    have := d01 x
    simp only [b₀]; split_ifs <;> simp_all
  have b02 : ∀ x, b₀ x = 2 ↔ x ∈ S 2 := by
    intro x
    have := d02 x
    have := d12 x
    simp only [b₀]; split_ifs <;> simp_all
  have hbS : ∀ i : Fin 3, ∃ k : Fin 4, k ≠ 3 ∧ ∀ x, b₀ x = k ↔ x ∈ S i := by
    intro i
    fin_cases i
    · exact ⟨0, by decide, b00⟩
    · exact ⟨1, by decide, b01⟩
    · exact ⟨2, by decide, b02⟩
  have c0 : cnt b₀ 0 = (S 0).card := by unfold cnt; congr 1; ext x; simp [b00]
  have c1 : cnt b₀ 1 = (S 1).card := by unfold cnt; congr 1; ext x; simp [b01]
  have c2 : cnt b₀ 2 = (S 2).card := by unfold cnt; congr 1; ext x; simp [b02]
  have csum := cnt_sum b₀
  let TT := T 0 ∪ T 1 ∪ T 2
  let BB := Bd 0 ∪ Bd 1 ∪ Bd 2
  have hBB : BB.card ≤ 3 * f := by
    have h1 := card_union_le (Bd 0 ∪ Bd 1) (Bd 2)
    have h2 := card_union_le (Bd 0) (Bd 1)
    have := hBd 0; have := hBd 1; have := hBd 2
    change (Bd 0 ∪ Bd 1 ∪ Bd 2).card ≤ _
    omega
  have hcase : ∀ x, x ∈ BB ∨ (∃ i, x ∈ T i) ∨ b₀ x = 3 := by
    intro x
    by_cases h : ∃ i, x ∈ S i
    · obtain ⟨i, hi⟩ := h
      by_cases hB : x ∈ Bd i
      · left
        simp only [BB, mem_union]
        fin_cases i
        · exact Or.inl (Or.inl hB)
        · exact Or.inl (Or.inr hB)
        · exact Or.inr hB
      · exact Or.inr (Or.inl ⟨i, mem_sdiff.2 ⟨hi, hB⟩⟩)
    · push Not at h
      right; right
      have := h 0; have := h 1; have := h 2
      simp_all [b₀]
  have hTTm : ∀ x, x ∈ TT ↔ ∃ i, x ∈ T i := by
    intro x
    simp only [TT, mem_union]
    constructor
    · rintro ((h | h) | h)
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
    · rintro ⟨i, h⟩
      fin_cases i
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  let W := univ.filter fun x => b₀ x = 3
  let Ex := W.filter fun w => e / 4 < (TT.filter fun x => Hᶜ.Adj w x).card
  have hEx : Ex.card * (e / 4 + 1) ≤ n * (2 * f) := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Ex) (t := TT) (fun w x => Hᶜ.Adj w x)
    calc Ex.card * (e / 4 + 1) = ∑ _w ∈ Ex, (e / 4 + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ Ex, (TT.bipartiteAbove (fun w x => Hᶜ.Adj w x) w).card :=
          sum_le_sum fun w hw => (mem_filter.1 hw).2
      _ = ∑ x ∈ TT, (Ex.bipartiteBelow (fun w x => Hᶜ.Adj w x) x).card := h
      _ ≤ ∑ _x ∈ TT, 2 * f := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨i, hi⟩ := (hTTm x).1 hx
          refine (card_le_card ?_).trans (hTout i x hi)
          intro w hw
          rw [mem_bipartiteBelow] at hw
          refine mem_filter.2 ⟨mem_univ _, hw.2.symm, ?_⟩
          obtain ⟨k, hk3, hk⟩ := hbS i
          intro hwS
          have h1 := (hk w).2 hwS
          have h2 := (mem_filter.1 (mem_filter.1 hw.1).1).2
          exact hk3 (h1.symm.trans h2)
      _ = TT.card * (2 * f) := by rw [sum_const, smul_eq_mul]
      _ ≤ n * (2 * f) := Nat.mul_le_mul_right _ (by simpa using card_le_univ TT)
  have hExc : Ex.card ≤ 4800000 * f := by
    by_contra h
    push Not at h
    have h1 : (4800000 * f + 1) * e ≤ Ex.card * (4 * (e / 4 + 1)) :=
      Nat.mul_le_mul h (by omega)
    have h2 : n * (2 * f) ≤ (600000 * e) * (2 * f) := Nat.mul_le_mul_right _ hen2
    have h3 : 1 ≤ e := by omega
    nlinarith
  refine assemble F H hF c₀ hc hceq hG b₀ (BB ∪ Ex) e (by omega) hen ?_ ?_ ?_ ?_
  · have := card_union_le BB Ex
    omega
  · intro y hy
    simp only [mem_union, not_or] at hy
    rcases (hcase y).resolve_left hy.1 with ⟨i, hi⟩ | h3
    · obtain ⟨k, -, hk⟩ := hbS i
      have hyk := (hk y).2 (mem_sdiff.1 hi).1
      have h1 : (univ.filter fun x => Hᶜ.Adj y x ∧ b₀ x ≠ b₀ y) ⊆
          (univ.filter fun x => Hᶜ.Adj y x ∧ x ∉ S i) := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, fun h => hx.2 (((hk x).2 h).trans hyk.symm)⟩
      have h2 := (card_le_card h1).trans (hTout i y hi)
      omega
    · have h1 : (univ.filter fun x => Hᶜ.Adj y x ∧ b₀ x ≠ b₀ y) ⊆
          (TT.filter fun x => Hᶜ.Adj y x) ∪ BB := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
        rcases hcase x with h | h | h
        · exact Or.inr h
        · exact Or.inl ⟨(hTTm x).2 h, hx.1⟩
        · exact absurd (h.trans h3.symm) hx.2
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h4 : (TT.filter fun x => Hᶜ.Adj y x).card ≤ e / 4 := by
        by_contra h
        push Not at h
        exact hy.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h3⟩, h⟩)
      omega
  · have a0 := hSup 0; have a1 := hSup 1; have a2 := hSup 2
    have s0 := hS1 0; have s1 := hS1 1; have s2 := hS1 2
    have r0 : 4 * cnt b₀ 0 ≤ n + 4 * e := by omega
    have r1 : 4 * cnt b₀ 1 ≤ n + 4 * e := by omega
    have r2 : 4 * cnt b₀ 2 ≤ n + 4 * e := by omega
    have r3 : 4 * cnt b₀ 3 ≤ n + 4 * e := by omega
    intro i
    fin_cases i
    exacts [r0, r1, r2, r3]
  · have a0 := hSup 0; have a1 := hSup 1; have a2 := hSup 2
    have s0 := hS1 0; have s1 := hS1 1; have s2 := hS1 2
    have r0 : n ≤ 4 * cnt b₀ 0 + 4 * e := by omega
    have r1 : n ≤ 4 * cnt b₀ 1 + 4 * e := by omega
    have r2 : n ≤ 4 * cnt b₀ 2 + 4 * e := by omega
    have r3 : n ≤ 4 * cnt b₀ 3 + 4 * e := by omega
    intro i
    fin_cases i
    exacts [r0, r1, r2, r3]

theorem three_sets : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (c : Fin n → Fin 4),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1) →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ S : Fin 3 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  refine ⟨1 / (4 * 10000000000000 ^ 2), by norm_num, by norm_num, 10000000000000, ?_⟩
  intro n hn F H _ _ c hF hc hceq hH ⟨S, hS, hS12⟩
  have hdeg : ∀ (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (u : Fin n),
      (univ.filter fun v => K.Adj u v).card = K.degree u := by
    intro K _ u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  let f := n / 10000000000000
  have hf1 : 1 ≤ f := by omega
  have hnf : (n : ℝ) ≤ 2 * 10000000000000 * (f : ℝ) := by
    have : n ≤ 2 * 10000000000000 * f := by omega
    exact_mod_cast this
  have hf0 : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine clean F H (fun u => by rw [hdeg]; exact (F.degree_le_maxDegree u).trans hF) c hc hceq ?_
    S hS f (n / 300000) hf1 (by omega) (by omega) (by omega) ?_ ?_
  · intro y
    rw [hdeg, SimpleGraph.degree_compl, Fintype.card_fin]
    have h1 := hH y
    have h2 : H.degree y < n := by simpa using H.degree_lt_card_verts y
    omega
  · intro i
    have h := (hS12 i).1
    have h2 : (n : ℝ) ≤ 4 * ((S i).card : ℝ) + 4 * (f : ℝ) := by
      norm_num at h ⊢
      nlinarith
    exact_mod_cast h2
  · intro i
    have h := (hS12 i).2
    have h2 : (n : ℝ) ^ 2 ≤ (2 * 10000000000000 * (f : ℝ)) ^ 2 := by gcongr
    have h3 : (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ (f : ℝ) * f := by
      refine h.trans ?_
      norm_num at h2 ⊢
      nlinarith
    exact_mod_cast h3

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1.H1 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H1.three_sets
