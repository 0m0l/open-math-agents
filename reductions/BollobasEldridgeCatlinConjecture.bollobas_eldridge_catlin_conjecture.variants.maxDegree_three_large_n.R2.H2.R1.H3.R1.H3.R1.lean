import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1
import Mathlib

/-! Normalize the host quarter and split the guest by its disjoint four-cliques. -/

-- Credit: @bigdegenenergy

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1

open SimpleGraph

private def Sparse {n : ℕ} (η : ℝ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Finset (Fin n)) : Prop :=
  (1 / 4 - η) * (n : ℝ) ≤ (S.card : ℝ) ∧
    ((H.interedges S S).card : ℝ) ≤ η * (n : ℝ) ^ 2

/-- A sparsest quarter, with bounds on the cut and on the degree outside it. -/
private def Quarter {n : ℕ} (η : ℝ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (P : Finset (Fin n)) : Prop :=
  P.card = (n + 3) / 4 ∧
    ((H.interedges P P).card : ℝ) ≤ η * (n : ℝ) ^ 2 ∧
    (∀ Q : Finset (Fin n), Q.card = P.card →
      (H.interedges P P).card ≤ (H.interedges Q Q).card) ∧
    (Rel.interedges (fun x y => ¬ H.Adj x y) P Pᶜ).card ≤ (H.interedges P P).card ∧
    (∀ v ∉ P, 2 * (n - P.card) ≤ 3 * (H.neighborFinset v \ P).card + 1)

private def CrossMatching {n : ℕ} (H : SimpleGraph (Fin n)) (P : Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), Disjoint P S → S.card ≤ P.card →
    ∃ f : S ↪ P, ∀ v : S, H.Adj v (f v)

private def CommonNeighborEdge {n : ℕ} (ε : ℝ) (H : SimpleGraph (Fin n)) (P : Finset (Fin n)) :
    Prop :=
  ∀ D : Finset (Fin n), (D.card : ℝ) ≤ (ε / 2) * (n : ℝ) → ∀ x y : Fin n,
    ∃ a b : Fin n, a ∉ P ∪ D ∧ b ∉ P ∪ D ∧
      H.Adj x a ∧ H.Adj x b ∧ H.Adj y a ∧ H.Adj y b ∧ H.Adj a b

private def Input {n : ℕ} (ε₂ η : ℝ) (F H : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel H.Adj]
    (c : Fin n → Fin 4) (P : Finset (Fin n)) : Prop :=
  F.maxDegree = 3 ∧
    (∀ u v : Fin n, F.Adj u v → c u ≠ c v) ∧
    (∀ i j : Fin 4, (Finset.univ.filter fun v => c v = i).card ≤
      (Finset.univ.filter fun v => c v = j).card + 1) ∧
    (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) ∧
    (∃ v : Fin n, 6 * H.degree v + 6 ≤ 5 * n) ∧
    (¬ ∃ q : Fin n → Fin 4,
      (∀ u v : Fin n, q u ≠ q v → H.Adj u v) ∧
      (∀ i j : Fin 4, (Finset.univ.filter fun v => q v = i).card ≤
        (Finset.univ.filter fun v => q v = j).card + 1)) ∧
    Quarter η H P ∧
    (∀ Q : Finset (Fin n), Disjoint P Q → ¬ Sparse ε₂ H Q) ∧
    CrossMatching H P ∧ CommonNeighborEdge ε₂ H P

private def CliquePack {n k : ℕ} (G : SimpleGraph (Fin n)) (q : Fin k × Fin 4 ↪ Fin n) : Prop :=
  ∀ i a b, a ≠ b → G.Adj (q (i, a)) (q (i, b))

private abbrev OffPack {n k : ℕ} (q : Fin k × Fin 4 ↪ Fin n) :=
  { v : Fin n // v ∉ Set.range q }

private def CoversMost {n k : ℕ} (ε₂ : ℝ) (_q : Fin k × Fin 4 ↪ Fin n) : Prop :=
  (n : ℝ) ≤ 4 * (k : ℝ) + (ε₂ / 100) * (n : ℝ)

private def slots {n k : ℕ} (r : Fin k × Fin 4 ↪ Fin n) (J : Finset (Fin k)) :
    Finset (Fin n) :=
  J.image (fun i => r (i, 0))

private def Fits {n k : ℕ} (H : SimpleGraph (Fin n)) (r : Fin k × Fin 4 ↪ Fin n)
    (i : Fin k) (x : Fin n) : Prop :=
  ∀ a : Fin 4, a ≠ 0 → H.Adj x (r (i, a))

/-- Reserve full cliques for the exceptional vertices and triangles for the remaining slots. -/
private def CliqueScaffold {n k : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (P : Finset (Fin n)) (r : Fin k × Fin 4 ↪ Fin n) (J : Finset (Fin k)) : Prop := by
  classical
  exact
    slots r J ⊆ P ∧
    (∀ i ∈ J, ∀ a : Fin 4, a ≠ 0 → r (i, a) ∉ P) ∧
    (∀ i a b, a ≠ b → (i ∉ J ∨ (a ≠ 0 ∧ b ≠ 0)) → H.Adj (r (i, a)) (r (i, b))) ∧
    (∀ i ∈ J, (slots r J).card ≤ 2 * ((slots r J).filter (Fits H r i)).card) ∧
    (∀ x ∈ slots r J, J.card ≤ 2 * (J.filter (fun i => Fits H r i x)).card)

private def Independent {n : ℕ} (F : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v

def H1 : Prop :=
  ∀ (η : ℝ) (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    0 < η → 8 ≤ η * (n : ℝ) →
    (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
    (∃ S : Finset (Fin n), Sparse (η / 8) H S) →
    ∃ P : Finset (Fin n), Quarter η H P

/-- Reserve disjoint host cliques and embed the guest vertices outside the clique components. -/
def H2 : Prop :=
  ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ 1 / 8 →
    ∃ η : ℝ, 0 < η ∧ η ≤ ε₂ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
        (c : Fin n → Fin 4) (P : Finset (Fin n)), Input ε₂ η F H c P →
        ∀ (k : ℕ) (q : Fin k × Fin 4 ↪ Fin n), CliquePack F q → CoversMost ε₂ q →
          ∃ (r : Fin k × Fin 4 ↪ Fin n) (J : Finset (Fin k)), CliqueScaffold H P r J ∧
            ∃ g : OffPack q ↪ OffPack r, ∀ u v : OffPack q, F.Adj u v → H.Adj (g u) (g v)

/-- Embed a cubic-degree guest with a positive fraction of vertices outside its clique components. -/
def H3 : Prop :=
  ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ 1 / 8 →
    ∃ η : ℝ, 0 < η ∧ η ≤ ε₂ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
        (c : Fin n → Fin 4) (P : Finset (Fin n)), Input ε₂ η F H c P →
        (∃ I : Finset (Fin n), Independent F I ∧
          (ε₂ / 100) * (n : ℝ) < 7 * (4 * (I.card : ℝ) - (n : ℝ))) →
        ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

/-- A subcubic graph has either many disjoint four-cliques or a larger independent set. -/
def H4 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], F.maxDegree ≤ 3 →
    ∃ (I : Finset (Fin n)) (k : ℕ) (q : Fin k × Fin 4 ↪ Fin n),
      Independent F I ∧ CliquePack F q ∧ 8 * n ≤ 28 * I.card + 4 * k

theorem card_interedges_eq_sum {α : Type*} [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] (P Q : Finset α) :
    (Rel.interedges r P Q).card = ∑ v ∈ P, (Q.filter (r v)).card := by
  rw [Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · simp
  · intro a ha b hb hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨u, -, hu⟩ := Finset.mem_map.mp hz₁
    obtain ⟨v, -, hv⟩ := Finset.mem_map.mp hz₂
    exact hab (congrArg Prod.fst (hu.trans hv.symm))

private theorem Quarter.weaken {n : ℕ} {η η' : ℝ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] {P : Finset (Fin n)} (h : Quarter η H P) (hle : η ≤ η') :
    Quarter η' H P :=
  ⟨h.1, h.2.1.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)), h.2.2⟩

private theorem Quarter.sparse {n : ℕ} {η : ℝ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] {P : Finset (Fin n)} (h : Quarter η H P) (hη : 0 ≤ η) :
    Sparse η H P := by
  have hcard : n ≤ 4 * P.card := by rw [h.1]; omega
  have hcardR : (n : ℝ) ≤ 4 * (P.card : ℝ) := by exact_mod_cast hcard
  exact ⟨by nlinarith [mul_nonneg hη (Nat.cast_nonneg n)], h.2.1⟩

private theorem card_interedges_insert {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (S : Finset (Fin n)) {x : Fin n} (hx : x ∉ S) :
    (H.interedges (insert x S) (insert x S)).card =
      (H.interedges S S).card + 2 * (S.filter (H.Adj x)).card := by
  change (Rel.interedges H.Adj (insert x S) (insert x S)).card =
    (Rel.interedges H.Adj S S).card + 2 * (S.filter (H.Adj x)).card
  rw [card_interedges_eq_sum, card_interedges_eq_sum, Finset.sum_insert hx]
  have hrow (v : Fin n) :
      ((insert x S).filter (H.Adj v)).card =
        (S.filter (H.Adj v)).card + (if H.Adj x v then 1 else 0) := by
    rw [Finset.filter_insert]
    by_cases h : H.Adj x v
    · have h' := h.symm
      simp [h, h', Finset.card_insert_of_notMem, hx]
    · have h' : ¬ H.Adj v x := fun h' => h h'.symm
      simp [h, h']
  have hsum : (∑ v ∈ S, if H.Adj x v then (1 : ℕ) else 0) = (S.filter (H.Adj x)).card := by
    rw [← Finset.sum_filter]
    simp
  simp only [hrow, H.irrefl, if_false, add_zero, Finset.sum_add_distrib, hsum]
  omega

/-- A nonadjacent exchange cannot lower the degree inside a sparsest quarter. -/
theorem Quarter.exchange {n : ℕ} {η : ℝ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] {P : Finset (Fin n)} (hP : Quarter η H P)
    {x y : Fin n} (hx : x ∈ P) (hy : y ∉ P) (hxy : ¬ H.Adj x y) :
    (P.filter (H.Adj x)).card ≤ (P.filter (H.Adj y)).card := by
  let R := P.erase x
  have hPx : insert x R = P := Finset.insert_erase hx
  have hRx : x ∉ R := Finset.notMem_erase _ _
  have hRy : y ∉ R := fun he => hy (Finset.mem_erase.mp he).2
  have hcard : (insert y R).card = P.card := by
    rw [Finset.card_insert_of_notMem hRy, ← hPx, Finset.card_insert_of_notMem hRx]
  have hmin := hP.2.2.1 (insert y R) hcard
  have hrx := card_interedges_insert H R hRx
  have hry := card_interedges_insert H R hRy
  rw [hPx] at hrx
  have hfilter (z : Fin n) (hz : ¬ H.Adj z x) :
      P.filter (H.Adj z) = R.filter (H.Adj z) := by
    conv_lhs => rw [← hPx]
    simp [Finset.filter_insert, hz]
  rw [hfilter x H.irrefl, hfilter y (fun ha => hxy ha.symm)]
  omega

/-- Sets outside the sparsest quarter satisfy Hall's inequality up to the quarter size. -/
theorem Quarter.cross_hall {n : ℕ} {η : ℝ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] {P : Finset (Fin n)} (hP : Quarter η H P)
    (hH : ∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1)
    (S : Finset (Fin n)) (hS : Disjoint P S) (hcard : S.card ≤ P.card) :
    S.card ≤ (P.filter (fun x => ∃ y ∈ S, H.Adj x y)).card := by
  classical
  let N := P.filter (fun x => ∃ y ∈ S, H.Adj x y)
  change S.card ≤ N.card
  by_contra hsmall
  have hn : N.card < P.card := by omega
  obtain ⟨x, hx, hxN⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
  have hno (y : Fin n) (hy : y ∈ S) : ¬ H.Adj x y :=
    fun h => hxN (Finset.mem_filter.mpr ⟨hx, y, hy, h⟩)
  have hspos : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy⟩ := hspos
  have hyo : y ∉ P := fun h => (Finset.disjoint_left.mp hS) h hy
  have hsub : P.filter (H.Adj y) ⊆ N := by
    intro z hz
    obtain ⟨hzP, ha⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzP, y, hy, ha.symm⟩
  have hxnd : (P.filter (H.Adj x)).card ≤ N.card :=
    (hP.exchange hx hyo (hno y hy)).trans (Finset.card_le_card hsub)
  let O := Pᶜ.filter (H.Adj x)
  have hdis : Disjoint (P.filter (H.Adj x)) O := by
    rw [Finset.disjoint_left]
    intro z hz hzo
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp hzo).1) (Finset.mem_filter.mp hz).1
  have heq : (P.filter (H.Adj x)) ∪ O = H.neighborFinset x := by
    ext z
    by_cases hz : z ∈ P <;> simp [O, hz]
  have hd : (P.filter (H.Adj x)).card + O.card = H.degree x := by
    rw [← Finset.card_union_of_disjoint hdis, heq, H.card_neighborFinset_eq_degree]
  have hOS : S ⊆ Pᶜ.filter (fun z => ¬ H.Adj x z) := by
    intro z hz
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_compl.mpr (fun hp => (Finset.disjoint_left.mp hS) hp hz), hno z hz⟩
  have hOSle := Finset.card_le_card hOS
  have hO := Finset.card_filter_add_card_filter_not (s := Pᶜ) (H.Adj x)
  change O.card + (Pᶜ.filter (fun z => ¬ H.Adj x z)).card = Pᶜ.card at hO
  have hPC := Finset.card_add_card_compl P
  rw [Fintype.card_fin] at hPC
  have hxdeg := hH x
  have hp := hP.1
  omega

theorem Quarter.match_outside {n : ℕ} {η : ℝ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] {P : Finset (Fin n)} (hP : Quarter η H P)
    (hH : ∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) :
    CrossMatching H P := by
  classical
  intro S hS hcard
  let t (v : S) := P.filter (H.Adj v.1)
  have hHall (I : Finset S) : I.card ≤ (I.biUnion t).card := by
    let T : Finset (Fin n) := I.map (Function.Embedding.subtype _)
    have ht : T ⊆ S := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      exact u.2
    have hdis : Disjoint P T := Finset.disjoint_of_subset_right ht hS
    have h := hP.cross_hall hH T hdis ((Finset.card_le_card ht).trans hcard)
    have hEq : P.filter (fun x => ∃ y ∈ T, H.Adj x y) = I.biUnion t := by
      ext x
      rw [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hx, y, hy, ha⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨v, hv, Finset.mem_filter.mpr ⟨hx, ha.symm⟩⟩
      · rintro ⟨v, hv, hx⟩
        obtain ⟨hxP, ha⟩ := Finset.mem_filter.mp hx
        exact ⟨hxP, v.1, Finset.mem_map.mpr ⟨v, hv, rfl⟩, ha.symm⟩
    rwa [hEq, Finset.card_map] at h
  obtain ⟨f, hf, hfT⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  refine ⟨⟨fun v => ⟨f v, (Finset.mem_filter.mp (hfT v)).1⟩, fun _ _ he =>
    hf (congrArg Subtype.val he)⟩, fun v => (Finset.mem_filter.mp (hfT v)).2⟩

/-- After a small deletion, every two vertices have an edge among their common neighbors outside the quarter. -/
theorem Quarter.common_neighbor_edge {n : ℕ} {η ε : ℝ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] {P : Finset (Fin n)} (hP : Quarter η H P)
    (hH : ∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1)
    (hNo : ∀ Q : Finset (Fin n), Disjoint P Q → ¬ Sparse ε H Q)
    (hscale : 8 ≤ ε * (n : ℝ)) : CommonNeighborEdge ε H P := by
  intro D hD x y
  let B (v : Fin n) := Finset.univ.filter (fun z => ¬ H.Adj v z)
  let T := (((P ∪ D) ∪ B x) ∪ B y)ᶜ
  have hT (z : Fin n) : z ∈ T ↔ z ∉ P ∪ D ∧ H.Adj x z ∧ H.Adj y z := by
    simp [T, B, not_or, and_assoc]
  have hb (v : Fin n) : 4 * (B v).card ≤ n + 1 := by
    have heq : Finset.univ.filter (H.Adj v) = H.neighborFinset v := by ext; simp
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (H.Adj v)
    rw [heq, H.card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin] at hsum
    have hdeg := hH v
    change H.degree v + (B v).card = n at hsum
    omega
  have hsize : n ≤ 4 * T.card + 4 * D.card + 5 := by
    have h₁ := Finset.card_union_le P D
    have h₂ := Finset.card_union_le (P ∪ D) (B x)
    have h₃ := Finset.card_union_le ((P ∪ D) ∪ B x) (B y)
    have h₄ := Finset.card_add_card_compl (((P ∪ D) ∪ B x) ∪ B y)
    rw [Fintype.card_fin] at h₄
    change (((P ∪ D) ∪ B x) ∪ B y).card + T.card = n at h₄
    have hx := hb x
    have hy := hb y
    have hp := hP.1
    omega
  have hsizeR : (n : ℝ) ≤ 4 * (T.card : ℝ) + 4 * (D.card : ℝ) + 5 := by exact_mod_cast hsize
  have hlarge : (1 / 4 - ε) * (n : ℝ) ≤ (T.card : ℝ) := by linarith
  have hdis : Disjoint P T := by
    rw [Finset.disjoint_left]
    exact fun z hz hzT => (hT z).1 hzT |>.1 (Finset.mem_union_left _ hz)
  by_contra hnone
  have hEmpty : H.interedges T T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, he⟩ := H.mk_mem_interedges_iff.mp hab
    obtain ⟨haPD, hxa, hya⟩ := (hT a).mp ha
    obtain ⟨hbPD, hxb, hyb⟩ := (hT b).mp hb
    exact hnone ⟨a, b, haPD, hbPD, hxa, hxb, hya, hyb, he⟩
  have hpos : 0 ≤ ε * (n : ℝ) := by linarith
  exact hNo T hdis ⟨hlarge, by
    rw [hEmpty, Finset.card_empty, Nat.cast_zero, pow_two, ← mul_assoc]
    exact mul_nonneg hpos (Nat.cast_nonneg _)⟩

private theorem CliquePack.closed {n k : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    {q : Fin k × Fin 4 ↪ Fin n} (hq : CliquePack F q) (hF : F.maxDegree ≤ 3)
    {i : Fin k} {a : Fin 4} {v : Fin n} (hv : F.Adj (q (i, a)) v) :
    ∃ b : Fin 4, v = q (i, b) := by
  let s := ((Finset.univ : Finset (Fin 4)).erase a).image (fun b => q (i, b))
  have hcard : s.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (q.injective h))]
    simp
  have hs : s ⊆ F.neighborFinset (q (i, a)) := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact (F.mem_neighborFinset _ _).2 (hq i a b (Finset.mem_erase.mp hb).1.symm)
  have heq : s = F.neighborFinset (q (i, a)) := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [F.card_neighborFinset_eq_degree, hcard]
    exact (F.degree_le_maxDegree _).trans hF
  obtain ⟨b, -, hb⟩ := Finset.mem_image.mp (show v ∈ s by
    rw [heq]
    exact (F.mem_neighborFinset _ _).2 hv)
  exact ⟨b, hb.symm⟩

private noncomputable def splitPack {n k : ℕ} (q : Fin k × Fin 4 ↪ Fin n) :
    (Fin k × Fin 4) ⊕ OffPack q ≃ Fin n := by
  classical
  exact ((Equiv.ofInjective q q.injective).sumCongr (Equiv.refl (OffPack q))).trans
    (Equiv.sumCompl (fun v => v ∈ Set.range q))

private theorem glue {n k : ℕ} {F H : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    {q r : Fin k × Fin 4 ↪ Fin n} (hq : CliquePack F q) (hr : CliquePack H r)
    (hF : F.maxDegree ≤ 3) (g : OffPack q ↪ OffPack r)
    (hg : ∀ u v : OffPack q, F.Adj u v → H.Adj (g u) (g v)) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  let step := (Function.Embedding.refl (Fin k × Fin 4)).sumMap g
  let f : Fin n → Fin n := fun u => splitPack r (step ((splitPack q).symm u))
  have fq (x : Fin k × Fin 4) : f (q x) = r x := by
    change f (splitPack q (.inl x)) = r x
    simp only [f, Equiv.symm_apply_apply]
    rfl
  have fg (x : OffPack q) : f x = g x := by
    change f (splitPack q (.inr x)) = g x
    simp only [f, Equiv.symm_apply_apply]
    rfl
  refine ⟨f, (splitPack r).injective.comp (step.injective.comp (splitPack q).symm.injective), ?_⟩
  intro u v huv
  by_cases hu : u ∈ Set.range q
  · obtain ⟨⟨i, a⟩, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hq.closed hF huv
    rw [fq, fq]
    exact hr i a b (fun h => huv.ne (by rw [h]))
  by_cases hv : v ∈ Set.range q
  · obtain ⟨⟨i, a⟩, rfl⟩ := hv
    obtain ⟨b, hb⟩ := hq.closed hF huv.symm
    exact False.elim (hu ⟨(i, b), hb.symm⟩)
  have he := hg ⟨u, hu⟩ ⟨v, hv⟩ huv
  rw [fg ⟨u, hu⟩, fg ⟨v, hv⟩]
  exact he

private theorem mem_slots {n k : ℕ} (r : Fin k × Fin 4 ↪ Fin n)
    (J : Finset (Fin k)) (i : Fin k) (a : Fin 4) :
    r (i, a) ∈ slots r J ↔ i ∈ J ∧ a = 0 := by
  constructor
  · intro hx
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx
    have he' := r.injective he
    have hji : j = i := congrArg Prod.fst he'
    exact ⟨hji ▸ hj, (congrArg Prod.snd he').symm⟩
  · rintro ⟨hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

private theorem completeScaffold {n k : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {P : Finset (Fin n)} {r : Fin k × Fin 4 ↪ Fin n} {J : Finset (Fin k)}
    (h : CliqueScaffold H P r J) :
    ∃ r' : Fin k × Fin 4 ↪ Fin n, CliquePack H r' ∧ Set.range r' ⊆ Set.range r := by
  classical
  obtain ⟨_, _, hedges, hrows, hcols⟩ := h
  let A := slots r J
  let t (i : J) := A.filter (Fits H r i.1)
  have hcard : A.card = J.card :=
    Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst (r.injective he))
  have hall (s : Finset J) : s.card ≤ (s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    by_cases hs : 2 * s.card ≤ A.card
    · have hp : A.card ≤ 2 * (t i).card := hrows i.1 i.2
      have ht := Finset.card_le_card (Finset.subset_biUnion_of_mem t hi)
      omega
    · have hsub : A ⊆ s.biUnion t := by
        intro x hx
        by_contra hfalse
        let S : Finset (Fin k) := s.map (Function.Embedding.subtype _)
        let B := J.filter (fun i => Fits H r i x)
        have hS : S ⊆ J := by
          intro j hj
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hj
          exact a.2
        have hB : B ⊆ J := Finset.filter_subset _ _
        have hd : Disjoint S B := by
          rw [Finset.disjoint_left]
          intro j hj hjB
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
          exact hfalse (Finset.mem_biUnion.mpr
            ⟨a, ha, Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hjB).2⟩⟩)
        have hc := Finset.card_le_card (Finset.union_subset hS hB)
        rw [Finset.card_union_of_disjoint hd] at hc
        have hcS : S.card = s.card := Finset.card_map _
        have hcB : J.card ≤ 2 * B.card := hcols x hx
        omega
      have hcA := Finset.card_le_card hsub
      have hcJ : s.card ≤ J.card := by simpa using Finset.card_le_univ s
      omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hfA (i : J) : f i ∈ A := (Finset.mem_filter.mp (hft i)).1
  have hfH (i : J) : Fits H r i.1 (f i) := (Finset.mem_filter.mp (hft i)).2
  let g (p : Fin k × Fin 4) : Fin n :=
    if h : p.1 ∈ J ∧ p.2 = 0 then f ⟨p.1, h.1⟩ else r p
  have hgo (i : Fin k) (hi : i ∈ J) : g (i, 0) = f ⟨i, hi⟩ := by simp [g, hi]
  have hgr (i : Fin k) (a : Fin 4) (hkeep : i ∉ J ∨ a ≠ 0) : g (i, a) = r (i, a) := by
    rcases hkeep with hi | ha <;> simp [g, *]
  have hginj : Function.Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    by_cases hi : i ∈ J ∧ a = 0
    · obtain ⟨hi, rfl⟩ := hi
      by_cases hj : j ∈ J ∧ b = 0
      · obtain ⟨hj, rfl⟩ := hj
        rw [hgo i hi, hgo j hj] at he
        exact congrArg (fun v : J => (v.1, (0 : Fin 4))) (hf he)
      · have hb : j ∉ J ∨ b ≠ 0 := not_and_or.mp hj
        rw [hgo i hi, hgr j b hb] at he
        exact False.elim (hj ((mem_slots r J j b).mp (he ▸ hfA ⟨i, hi⟩)))
    · have ha : i ∉ J ∨ a ≠ 0 := not_and_or.mp hi
      rw [hgr i a ha] at he
      by_cases hj : j ∈ J ∧ b = 0
      · obtain ⟨hj, rfl⟩ := hj
        rw [hgo j hj] at he
        exact False.elim (hi ((mem_slots r J i a).mp (he.symm ▸ hfA ⟨j, hj⟩)))
      · rw [hgr j b (not_and_or.mp hj)] at he
        exact r.injective he
  let r' : Fin k × Fin 4 ↪ Fin n := ⟨g, hginj⟩
  refine ⟨r', ?_, ?_⟩
  · intro i a b hab
    change H.Adj (g (i, a)) (g (i, b))
    by_cases hi : i ∈ J
    · by_cases ha : a = 0
      · subst a
        rw [hgo i hi, hgr i b (Or.inr hab.symm)]
        exact hfH ⟨i, hi⟩ b hab.symm
      · by_cases hb : b = 0
        · subst b
          rw [hgr i a (Or.inr ha), hgo i hi]
          exact (hfH ⟨i, hi⟩ a ha).symm
        · rw [hgr i a (Or.inr ha), hgr i b (Or.inr hb)]
          exact hedges i a b hab (Or.inr ⟨ha, hb⟩)
    · rw [hgr i a (Or.inl hi), hgr i b (Or.inl hi)]
      exact hedges i a b hab (Or.inl hi)
  · rintro x ⟨⟨i, a⟩, rfl⟩
    change g (i, a) ∈ Set.range r
    by_cases hi : i ∈ J ∧ a = 0
    · obtain ⟨hi, rfl⟩ := hi
      rw [hgo i hi]
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hfA ⟨i, hi⟩)
      exact ⟨(j, 0), hj⟩
    · rw [hgr i a (not_and_or.mp hi)]
      exact Set.mem_range_self _

private theorem lowDegree {n : ℕ} (F H : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel H.Adj] (hF : F.maxDegree ≤ 2)
    (hH : ∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨id, Function.injective_id, fun u => Fin.elim0 u⟩
  have hcomp : Hᶜ.maxDegree ≤ (n - 1) / 4 := by
    apply Hᶜ.maxDegree_le_of_forall_degree_le
    intro v
    have hd := OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1.deg_add_compl_deg H v
    have h := hH v
    omega
  have hprod : 2 * F.maxDegree * Hᶜ.maxDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    calc
      2 * F.maxDegree * Hᶜ.maxDegree ≤ 4 * Hᶜ.maxDegree :=
        Nat.mul_le_mul_right _ (by omega)
      _ < n := by omega
  obtain ⟨f, hf⟩ :=
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1.sauer_spencer_from_scratch F Hᶜ hprod
  refine ⟨f, f.injective, fun u v huv => ?_⟩
  by_contra he
  exact hf u v huv ((SimpleGraph.compl_adj _ _ _).2
    ⟨fun h => huv.ne (f.injective h), he⟩)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 ε₂ hε₂ hε₂le
  obtain ⟨η₂, hη₂, hη₂le, N₂, h₂⟩ := h2 ε₂ hε₂ hε₂le
  obtain ⟨η₃, hη₃, hη₃le, N₃, h₃⟩ := h3 ε₂ hε₂ hε₂le
  let η := min η₂ η₃
  have hη : 0 < η := lt_min hη₂ hη₃
  have hηle : η ≤ ε₂ := (min_le_left _ _).trans hη₂le
  refine ⟨η / 8, by positivity, by linarith, max (Nat.ceil (8 / η)) (max N₂ N₃), ?_⟩
  intro n hn F H _ _ c hF hc hceq hH hsp hT hS hpair
  have hceil : Nat.ceil (8 / η) ≤ n := (le_max_left _ _).trans hn
  have hscale : 8 ≤ η * (n : ℝ) := by
    have hle : 8 / η ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    simpa [mul_comm] using (div_le_iff₀ hη).mp hle
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hemb : ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v, F.Adj u v → H.Adj (f u) (f v) := by
    by_cases hl : F.maxDegree ≤ 2
    · exact lowDegree F H hl hH
    have hF3 : F.maxDegree = 3 := by omega
    obtain ⟨P, hP⟩ := h1 η n H hη hscale hH hS
    have hPη : Quarter ε₂ H P := hP.weaken hηle
    have hQ (Q : Finset (Fin n)) (hdis : Disjoint P Q) : ¬ Sparse ε₂ H Q := by
      intro hQ
      apply hpair
      refine ⟨![P, Q], ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hdis
        · exact hdis.symm
        · exact (hij rfl).elim
      · intro i
        fin_cases i
        · exact hPη.sparse hε₂.le
        · exact hQ
    have hmatch := hP.match_outside hH
    have hscale₂ : 8 ≤ ε₂ * (n : ℝ) :=
      hscale.trans (mul_le_mul_of_nonneg_right hηle (Nat.cast_nonneg _))
    have hextend := hP.common_neighbor_edge hH hQ hscale₂
    by_cases hnear : ∃ (k : ℕ) (q : Fin k × Fin 4 ↪ Fin n), CliquePack F q ∧ CoversMost ε₂ q
    · obtain ⟨k, q, hq, hmost⟩ := hnear
      have hi₂ : Input ε₂ η₂ F H c P :=
        ⟨hF3, hc, hceq, hH, hsp, hT, hP.weaken (min_le_left _ _), hQ, hmatch, hextend⟩
      obtain ⟨r, J, hJ, g, hg⟩ := h₂ n hn₂ F H c P hi₂ k q hq hmost
      obtain ⟨r', hr', hsub⟩ := completeScaffold hJ
      let g' : OffPack q ↪ OffPack r' :=
        ⟨fun u => ⟨(g u).1, fun he => (g u).2 (hsub he)⟩,
          fun _ _ he => g.injective (Subtype.ext (congrArg (fun x : OffPack r' => x.1) he))⟩
      exact glue hq hr' hF g' hg
    · obtain ⟨I, k, q, hI, hq, hcount⟩ := h4 n F hF
      have hcountR : 8 * (n : ℝ) ≤ 28 * (I.card : ℝ) + 4 * (k : ℝ) := by
        exact_mod_cast hcount
      have hfar : 4 * (k : ℝ) + (ε₂ / 100) * (n : ℝ) < (n : ℝ) :=
        lt_of_not_ge (fun h => hnear ⟨k, q, hq, h⟩)
      exact h₃ n hn₃ F H c P
        ⟨hF3, hc, hceq, hH, hsp, hT, hP.weaken (min_le_right _ _), hQ, hmatch, hextend⟩
        ⟨I, hI, by linarith⟩
  obtain ⟨f, hf, hfE⟩ := hemb
  exact ⟨∅, ∅, f, hf, by simp, by simp, fun u v _ _ => hfE u v, by simp, by simp⟩

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1
