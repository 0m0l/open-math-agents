import OMAStatements.S_mo_460186

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

namespace OMA.P_mo_460186

open FirstOrder Filter
open scoped BigOperators Topology
open OMA.S_mo_460186

/-! A finite simple graph can be represented by one Boolean for each increasing pair. -/

private abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

private def orderedEdge {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  if huv : u < v then ⟨(u, v), huv⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt huv) h.symm⟩

private lemma orderedEdge_swap {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    orderedEdge u v h = orderedEdge v u h.symm := by
  rcases lt_or_gt_of_ne h with huv | hvu
  · simp [orderedEdge, huv, huv.not_gt]
  · simp [orderedEdge, hvu, hvu.not_gt]

private noncomputable def graphOfBits {n : ℕ} (bits : Edge n → Bool) : SimpleGraph (Fin n) := by
  classical
  exact {
    Adj := fun u v => ∃ h : u ≠ v, bits (orderedEdge u v h) = true
    symm := ⟨fun u v ⟨h, hb⟩ => ⟨h.symm, by rwa [← orderedEdge_swap u v h]⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }

private lemma graphOfBits_adj {n : ℕ} (bits : Edge n → Bool) {u v : Fin n} (h : u ≠ v) :
    (graphOfBits bits).Adj u v ↔ bits (orderedEdge u v h) = true :=
  ⟨fun ⟨_, hb⟩ => hb, fun hb => ⟨h, hb⟩⟩

private noncomputable def graphEquiv (n : ℕ) : (Edge n → Bool) ≃ SimpleGraph (Fin n) := by
  classical
  refine ⟨graphOfBits, fun G e => decide (G.Adj e.1.1 e.1.2), ?_, ?_⟩
  · intro bits
    funext e
    have he : orderedEdge e.1.1 e.1.2 e.2.ne = e := by
      simp only [orderedEdge, dif_pos e.2]
    apply Bool.eq_iff_iff.mpr
    simp [graphOfBits_adj bits e.2.ne, he]
  · intro G
    ext u v
    by_cases h : u = v
    · subst v
      exact iff_of_false ((graphOfBits _).loopless.irrefl u) (G.loopless.irrefl u)
    · rw [graphOfBits_adj _ h]
      rcases lt_or_gt_of_ne h with huv | hvu
      · simp [orderedEdge, huv]
      · simp [orderedEdge, hvu.not_gt, G.adj_comm u v]

private def edgeWeight (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

private lemma edgeWeight_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ edgeWeight q b := by
  cases b <;> simp [edgeWeight, hq.1, sub_nonneg.mpr hq.2]

private lemma edgeWeight_le_one {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    edgeWeight q b ≤ 1 := by
  cases b <;> simp [edgeWeight, hq.1, hq.2]

private lemma sum_edgeWeight (q : ℝ) : ∑ b : Bool, edgeWeight q b = 1 := by
  simp [edgeWeight]

private lemma sampleWeight_bits {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (label : Fin n → Fin k) (bits : Edge n → Bool) :
    sampleWeight p W label (graphEquiv n bits) =
      (∏ v, p (label v)) *
        ∏ e : Edge n, edgeWeight (W (label e.1.1) (label e.1.2)) (bits e) := by
  classical
  unfold sampleWeight
  congr 1
  rw [Finset.prod_subtype (p := fun e : Fin n × Fin n => e.1 < e.2) _
    (by simp) (fun e => if (graphEquiv n bits).Adj e.1 e.2 then
      W (label e.1) (label e.2) else 1 - W (label e.1) (label e.2))]
  apply Finset.prod_congr rfl
  intro e _
  change (if (graphOfBits bits).Adj e.1.1 e.1.2 then _ else _) = _
  have he : orderedEdge e.1.1 e.1.2 e.2.ne = e := by
    simp only [orderedEdge, dif_pos e.2]
  simp [graphOfBits_adj bits e.2.ne, he, edgeWeight]

/-! Product weights on coordinates outside an embedded family can be summed out. -/

private lemma sum_restrict {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
    [DecidableEq I] [DecidableEq J]
    (e : J ↪ I) (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (f : (J → A) → ℝ) :
    ∑ x : I → A, f (x ∘ e) * ∏ i, w i (x i) =
      ∑ y : J → A, f y * ∏ j, w (e j) (y j) := by
  classical
  let C := {i : I // i ∉ Set.range e}
  let t : J ⊕ C ≃ I :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl C)).trans
      (Equiv.sumCompl (fun i => i ∈ Set.range e))
  have ht (j : J) : t (.inl j) = e j := rfl
  let u : (I → A) ≃ (J → A) × (C → A) :=
    (Equiv.arrowCongr t.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow J C A)
  have hu₁ (x : I → A) (j : J) : (u x).1 j = x (e j) := by
    simp [u, ht]
  have hu₂ (x : I → A) (j : C) : (u x).2 j = x (t (.inr j)) := by
    simp [u]
  have hC : ∑ z : C → A, ∏ i : C, w (t (.inr i)) (z i) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hw]
  calc
    _ = ∑ yz : (J → A) × (C → A),
        (f yz.1 * (∏ j, w (e j) (yz.1 j))) * ∏ i : C, w (t (.inr i)) (yz.2 i) := by
      refine Eq.trans ?_ (u.sum_comp _)
      apply Finset.sum_congr rfl
      intro x _
      rw [← t.prod_comp (fun i => w i (x i)), Fintype.prod_sum_type]
      simp only [hu₁, hu₂, ht, mul_assoc]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hC, mul_one]

private lemma sum_prod_restrict {I J L A : Type*} [Fintype I] [Fintype J] [Fintype L]
    [Fintype A] [DecidableEq I] [DecidableEq J] [DecidableEq L]
    (e : J × L ↪ I) (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (f : J → (L → A) → ℝ) :
    ∑ x : I → A, (∏ j, f j (fun l => x (e (j, l)))) * ∏ i, w i (x i) =
      ∏ j, ∑ y : L → A, f j y * ∏ l, w (e (j, l)) (y l) := by
  classical
  calc
    _ = ∑ z : J × L → A, (∏ j, f j (fun l => z (j, l))) * ∏ ij, w (e ij) (z ij) :=
      sum_restrict e w hw _
    _ = ∑ z : J → L → A, ∏ j, f j (z j) * ∏ l, w (e (j, l)) (z j l) := by
      refine Eq.trans ?_ ((Equiv.curry J L A).sum_comp _)
      simp only [Fintype.prod_prod_type, Finset.prod_mul_distrib]
      rfl
    _ = _ := (Fintype.prod_sum
      (fun (j : J) (y : L → A) => f j y * ∏ l, w (e (j, l)) (y l))).symm

private lemma sum_labelWeight {k n : ℕ} (p : Fin k → ℝ) (hp : ∑ i, p i = 1) :
    ∑ label : Fin n → Fin k, ∏ v, p (label v) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hp]

private lemma sum_graphWeight {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (label : Fin n → Fin k) :
    ∑ G, sampleWeight p W label G = ∏ v, p (label v) := by
  rw [← (graphEquiv n).sum_comp]
  simp only [sampleWeight_bits, ← Finset.mul_sum]
  rw [← Fintype.prod_sum]
  simp only [sum_edgeWeight, Finset.prod_const_one, mul_one]

private lemma sampleWeight_nonneg {k n : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) :
    0 ≤ sampleWeight p W label G := by
  classical
  obtain ⟨bits, rfl⟩ := (graphEquiv n).surjective G
  rw [sampleWeight_bits]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => hp _)
    (Finset.prod_nonneg fun _ _ => edgeWeight_nonneg (hW _ _) _)

open scoped Classical in
private noncomputable def mass {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (P : (Fin n → Fin k) → SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ s : (Fin n → Fin k) × SimpleGraph (Fin n),
    if P s.1 s.2 then sampleWeight p W s.1 s.2 else 0

section Mass

variable {k n : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
variable (hp : ∀ i, 0 ≤ p i) (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
variable {P Q : (Fin n → Fin k) → SimpleGraph (Fin n) → Prop}

include hp hW

private lemma mass_nonneg : 0 ≤ mass p W P := by
  classical
  exact Finset.sum_nonneg fun s _ => by
    split_ifs
    · exact sampleWeight_nonneg hp hW _ _
    · exact le_rfl

private lemma mass_mono (h : ∀ label G, P label G → Q label G) :
    mass p W P ≤ mass p W Q := by
  classical
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : P s.1 s.2
  · simp [hs, h _ _ hs]
  · by_cases ht : Q s.1 s.2
    · simpa only [if_neg hs, if_pos ht] using sampleWeight_nonneg hp hW s.1 s.2
    · simp [hs, ht]

private lemma mass_exists_le {I : Type*} [Fintype I]
    (E : I → (Fin n → Fin k) → SimpleGraph (Fin n) → Prop) :
    mass p W (fun label G => ∃ i, E i label G) ≤ ∑ i, mass p W (E i) := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  have hn (i : I) : 0 ≤ if E i s.1 s.2 then sampleWeight p W s.1 s.2 else 0 := by
    split_ifs
    · exact sampleWeight_nonneg hp hW _ _
    · exact le_rfl
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    simpa only [if_pos hi] using Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  · exact Finset.sum_nonneg (fun i _ => hn i)

omit hp hW

private lemma mass_not (hp₁ : ∑ i, p i = 1) :
    mass p W (fun label G => ¬ P label G) = 1 - mass p W P := by
  classical
  apply eq_sub_of_add_eq
  unfold mass
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
  calc
    _ = ∑ label, ∑ G, sampleWeight p W label G := by
      apply Finset.sum_congr rfl
      intro label _
      apply Finset.sum_congr rfl
      intro G _
      by_cases h : P label G <;> simp [h]
    _ = 1 := by
      simp only [sum_graphWeight]
      exact sum_labelWeight p hp₁

end Mass

/-! Each potential witness uses its own edges to the prescribed tuple. -/

private noncomputable def adjBit {V : Type*} (G : SimpleGraph V) (u v : V) : Bool := by
  classical
  exact decide (G.Adj u v)

@[simp] private lemma adjBit_eq_true {V : Type*} (G : SimpleGraph V) (u v : V) :
    adjBit G u v = true ↔ G.Adj u v := by
  classical
  simp [adjBit]

private lemma graphEquiv_adjBit {n : ℕ} (bits : Edge n → Bool) {u v : Fin n} (h : u ≠ v) :
    adjBit (graphEquiv n bits) u v = bits (orderedEdge u v h) := by
  apply Bool.eq_iff_iff.mpr
  rw [adjBit_eq_true]
  exact graphOfBits_adj bits h

private lemma orderedEdge_eq {n : ℕ} {u v x y : Fin n} {huv : u ≠ v} {hxy : x ≠ y}
    (h : orderedEdge u v huv = orderedEdge x y hxy) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have he := congrArg (fun e : Edge n => e.val) h
  unfold orderedEdge at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> aesop

private lemma orderedEdge_weight {k n : ℕ} {W : Fin k → Fin k → ℝ}
    (hWs : ∀ i j, W i j = W j i) (label : Fin n → Fin k) {u v : Fin n} (h : u ≠ v) :
    let e := orderedEdge u v h
    W (label e.1.1) (label e.1.2) = W (label u) (label v) := by
  dsimp only
  unfold orderedEdge
  split_ifs
  · rfl
  · exact hWs _ _

private abbrev Outside {n l : ℕ} (x : Fin l ↪ Fin n) :=
  {y : Fin n // y ∉ Set.range x}

private noncomputable def witnessEdges {n l : ℕ} (x : Fin l ↪ Fin n) :
    Outside x × Fin l ↪ Edge n where
  toFun yi := orderedEdge yi.1 (x yi.2) (fun h => yi.1.property ⟨yi.2, h.symm⟩)
  inj' := by
    rintro ⟨y, i⟩ ⟨z, j⟩ hij
    change orderedEdge (y : Fin n) (x i) _ = orderedEdge (z : Fin n) (x j) _ at hij
    rcases orderedEdge_eq hij with ⟨hyz, hij⟩ | ⟨hyj, _⟩
    · exact Prod.ext (Subtype.ext hyz) (x.injective hij)
    · exact (y.property ⟨j, hyj.symm⟩).elim

private noncomputable def patternWeight {k l : ℕ} (W : Fin k → Fin k → ℝ)
    (a : Fin l → Fin k) (c : Fin k) (b : Fin l → Bool) : ℝ :=
  ∏ i, edgeWeight (W c (a i)) (b i)

private lemma patternWeight_mem {k l : ℕ} {W : Fin k → Fin k → ℝ}
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin l → Fin k) (c : Fin k) (b : Fin l → Bool) :
    patternWeight W a c b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => edgeWeight_nonneg (hW _ _) _),
    Finset.prod_le_one (fun _ _ => edgeWeight_nonneg (hW _ _) _)
      (fun _ _ => edgeWeight_le_one (hW _ _) _)⟩

private def Matches {k n l : ℕ} (x : Fin l ↪ Fin n) (c : Fin k) (b : Fin l → Bool)
    (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) (y : Outside x) : Prop :=
  label y = c ∧ ∀ i, adjBit G y (x i) = b i

private def ExtAt {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) (l : ℕ) : Prop :=
  ∀ (x : Fin l ↪ Fin n) c b, 0 < p c * patternWeight W (label ∘ x) c b →
    ∃ y : Outside x, Matches x c b label G y

open scoped Classical in
private noncomputable def rowFailure {l : ℕ} (eligible : Prop) [Decidable eligible]
    (b row : Fin l → Bool) : ℝ :=
  if eligible ∧ row = b then 0 else 1

open scoped Classical in
private lemma sum_rowFailure {l : ℕ} (q : Fin l → ℝ) (b : Fin l → Bool)
    (eligible : Prop) [Decidable eligible] :
    ∑ row : Fin l → Bool, rowFailure eligible b row * ∏ i, edgeWeight (q i) (row i) =
        1 - (if eligible then ∏ i, edgeWeight (q i) (b i) else 0) := by
  classical
  have ht : ∑ row : Fin l → Bool, ∏ i, edgeWeight (q i) (row i) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [sum_edgeWeight, Finset.prod_const_one]
  unfold rowFailure
  by_cases he : eligible
  · simp only [he, true_and, if_true]
    calc
      _ = (∑ row : Fin l → Bool, ∏ i, edgeWeight (q i) (row i)) -
          ∑ row : Fin l → Bool, if row = b then ∏ i, edgeWeight (q i) (row i) else 0 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro row _
        by_cases hr : row = b <;> simp [hr]
      _ = _ := by simp [ht]
  · simpa only [he, false_and, if_false, one_mul, sub_zero] using ht

open scoped Classical in
private lemma sum_noWitness {k n l : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hWs : ∀ i j, W i j = W j i) (x : Fin l ↪ Fin n) (c : Fin k) (b : Fin l → Bool)
    (label : Fin n → Fin k) :
    ∑ G : SimpleGraph (Fin n),
      (if ¬ ∃ y : Outside x, Matches x c b label G y then sampleWeight p W label G else 0) =
      (∏ v, p (label v)) *
        ∏ y : Outside x, (1 - (if label y = c then patternWeight W (label ∘ x) c b else 0)) := by
  classical
  let e := witnessEdges x
  let w (a : Edge n) := edgeWeight (W (label a.1.1) (label a.1.2))
  let f (y : Outside x) (row : Fin l → Bool) : ℝ :=
    rowFailure (label y = c) b row
  let L : ℝ := ∏ v, p (label v)
  calc
    _ = L * ∑ bits : Edge n → Bool,
        (∏ y : Outside x, f y (fun i => bits (e (y, i)))) * ∏ a, w a (bits a) := by
      rw [← (graphEquiv n).sum_comp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro bits _
      have hmatch (y : Outside x) :
          Matches x c b label (graphEquiv n bits) y ↔
            label y = c ∧ (fun i => bits (e (y, i))) = b := by
        simp only [Matches, funext_iff]
        apply and_congr_right
        intro _
        apply forall_congr'
        intro i
        rw [graphEquiv_adjBit bits (fun h => y.property ⟨i, h.symm⟩)]
        rfl
      by_cases hs : ∃ y : Outside x, Matches x c b label (graphEquiv n bits) y
      · obtain ⟨y, hy⟩ := hs
        have hf : f y (fun i => bits (e (y, i))) = 0 := by
          simp [f, rowFailure, (hmatch y).mp hy]
        rw [Finset.prod_eq_zero (Finset.mem_univ y) hf]
        simp [show ∃ y, Matches x c b label (graphEquiv n bits) y from ⟨y, hy⟩]
      · have hf : ∏ y : Outside x, f y (fun i => bits (e (y, i))) = 1 := by
          apply Finset.prod_eq_one
          intro y _
          simp [f, rowFailure, show ¬ (label y = c ∧ (fun i => bits (e (y, i))) = b) from
            fun h => hs ⟨y, (hmatch y).mpr h⟩]
        rw [hf]
        simp [hs, sampleWeight_bits, L, w]
    _ = L * ∏ y : Outside x, ∑ row : Fin l → Bool, f y row * ∏ i, w (e (y, i)) (row i) := by
      rw [sum_prod_restrict e w (fun a => sum_edgeWeight (W (label a.1.1) (label a.1.2)))]
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro y _
      have hw (i : Fin l) :
          w (e (y, i)) = edgeWeight (W (label y) (label (x i))) := by
        exact congrArg edgeWeight
          (orderedEdge_weight hWs label (fun h : (y : Fin n) = x i => y.property ⟨i, h.symm⟩))
      simp only [hw, f]
      rw [sum_rowFailure (fun i => W (label y) (label (x i))) b (label y = c)]
      by_cases hy : label y = c <;> simp [hy, patternWeight]

private lemma card_outside {n l : ℕ} (x : Fin l ↪ Fin n) :
    Fintype.card (Outside x) = n - l := by
  classical
  have hr := Fintype.card_congr (Equiv.ofInjective x x.injective)
  have hc := Fintype.card_congr (Equiv.sumCompl (fun y : Fin n => y ∈ Set.range x))
  simp only [Fintype.card_fin] at hr
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  change l = Fintype.card {y : Fin n // y ∈ Set.range x} at hr
  change Fintype.card {y : Fin n // y ∈ Set.range x} + Fintype.card (Outside x) = n at hc
  omega

open scoped Classical in
private lemma sum_labelOutside {k n l : ℕ} (p : Fin k → ℝ) (hp₁ : ∑ i, p i = 1)
    (x : Fin l ↪ Fin n) (c : Fin k) (q : ℝ) :
    ∑ label : Fin n → Fin k, (∏ v, p (label v)) *
      ∏ y : Outside x, (1 - (if label y = c then q else 0)) =
      (1 - p c * q) ^ (n - l) := by
  classical
  let e : Outside x ↪ Fin n := Function.Embedding.subtype _
  let f (z : Outside x → Fin k) := ∏ y, (1 - (if z y = c then q else 0))
  calc
    _ = ∑ label : Fin n → Fin k, f (label ∘ e) * ∏ v, p (label v) := by
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ z : Outside x → Fin k, f z * ∏ y, p (z y) :=
      sum_restrict e (fun _ i => p i) (fun _ => hp₁) f
    _ = _ := by
      dsimp only [f]
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (_ : Outside x) (i : Fin k) =>
        (1 - (if i = c then q else 0)) * p i)]
      have hi : ∑ i : Fin k, (1 - (if i = c then q else 0)) * p i = 1 - p c * q := by
        have hsingle : (∑ i : Fin k, (if i = c then q else 0) * p i) = q * p c := by
          simp [ite_mul]
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hp₁, hsingle, mul_comm q]
      simp only [hi, Finset.prod_const, Finset.card_univ, card_outside]

private abbrev Pattern (k l : ℕ) := (Fin l → Fin k) × Fin k × (Fin l → Bool)

private noncomputable def extensionChance {k l : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (s : Pattern k l) : ℝ :=
  p s.2.1 * patternWeight W s.1 s.2.1 s.2.2

private abbrev Feasible {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (l : ℕ) :=
  {s : Pattern k l // 0 < extensionChance p W s}

private def Fails {k n l : ℕ} (x : Fin l ↪ Fin n) (s : Pattern k l)
    (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) : Prop :=
  label ∘ x = s.1 ∧ ¬ ∃ y : Outside x, Matches x s.2.1 s.2.2 label G y

private lemma mass_fails_le {k n l : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (hWs : ∀ i j, W i j = W j i)
    (x : Fin l ↪ Fin n) (s : Pattern k l) :
    mass p W (Fails x s) ≤ (1 - extensionChance p W s) ^ (n - l) := by
  classical
  let q := patternWeight W s.1 s.2.1 s.2.2
  rw [extensionChance, ← sum_labelOutside p hp₁ x s.2.1 q]
  unfold mass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro label _
  by_cases ha : label ∘ x = s.1
  · simpa only [Fails, ha, true_and, q] using
      (sum_noWitness p W hWs x s.2.1 s.2.2 label).le
  · simp only [Fails, ha, false_and, if_false, Finset.sum_const_zero]
    apply mul_nonneg (Finset.prod_nonneg fun _ _ => hp _)
    apply Finset.prod_nonneg
    intro y _
    split_ifs
    · exact sub_nonneg.mpr (patternWeight_mem hW _ _ _).2
    · norm_num

open scoped Classical in
private noncomputable def extBound {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (l n : ℕ) : ℝ :=
  (n : ℝ) ^ l * ∑ s : Feasible p W l, (1 - extensionChance p W s.val) ^ (n - l)

private lemma base_mem {k l : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (s : Feasible p W l) :
    1 - extensionChance p W s.val ∈ Set.Ico (0 : ℝ) 1 := by
  classical
  have hc : p s.val.2.1 ≤ 1 := hp₁ ▸
    Finset.single_le_sum (f := p) (fun i _ => hp i) (Finset.mem_univ _)
  have hq := patternWeight_mem hW s.val.1 s.val.2.1 s.val.2.2
  refine ⟨sub_nonneg.mpr ?_, sub_lt_self _ s.property⟩
  unfold extensionChance
  calc
    _ ≤ p s.val.2.1 * 1 := mul_le_mul_of_nonneg_left hq.2 (hp _)
    _ ≤ 1 := by simpa only [mul_one] using hc

private lemma mass_not_extAt_le {k n l : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (hWs : ∀ i j, W i j = W j i) :
    mass (n := n) p W (fun label G => ¬ ExtAt p W label G l) ≤ extBound p W l n := by
  classical
  have hcard : (Fintype.card (Fin l ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ l := by
    have hc := Fintype.card_le_of_injective (fun x : Fin l ↪ Fin n => (x : Fin l → Fin n))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
    exact_mod_cast hc
  calc
    _ ≤ mass p W (fun label G =>
        ∃ z : (Fin l ↪ Fin n) × Feasible p W l, Fails z.1 z.2.val label G) := by
      apply mass_mono hp hW
      intro label G h
      unfold ExtAt at h
      push Not at h
      obtain ⟨x, c, b, hab, hfail⟩ := h
      exact ⟨(x, ⟨(label ∘ x, c, b), hab⟩), rfl, fun ⟨y, hy⟩ => hfail y hy⟩
    _ ≤ ∑ z : (Fin l ↪ Fin n) × Feasible p W l, mass p W (Fails z.1 z.2.val) :=
      mass_exists_le hp hW _
    _ ≤ ∑ _ : Fin l ↪ Fin n, ∑ s : Feasible p W l,
        (1 - extensionChance p W s.val) ^ (n - l) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ =>
        mass_fails_le hp hp₁ hW hWs x s.val
    _ ≤ _ := by
      simp only [extBound, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard
        (Finset.sum_nonneg fun s _ => pow_nonneg (base_mem hp hp₁ hW s).1 _)

private lemma tendsto_shifted_pow_mul (l : ℕ) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ l * a ^ (n - l)) atTop (𝓝 0) := by
  by_cases h0 : a = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop l] with n hn
    simp [h0, Nat.sub_ne_zero_of_lt hn]
  · have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one l ha.1 ha.2).mul_const (a ^ l)⁻¹
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop l] with n hn
    rw [pow_sub₀ a h0 hn, mul_assoc]

private lemma tendsto_extBound {k : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (l : ℕ) :
    Tendsto (extBound p W l) atTop (𝓝 0) := by
  classical
  unfold extBound
  simp_rw [Finset.mul_sum]
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (Finset.univ : Finset (Feasible p W l)) fun s _ =>
      tendsto_shifted_pow_mul l (base_mem hp hp₁ hW s))

/-! Graphs of positive weight only use labels and edge outcomes of positive weight. -/

private def Supported {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) : Prop :=
  (∀ v, 0 < p (label v)) ∧
    ∀ u v, u ≠ v → 0 < edgeWeight (W (label u) (label v)) (adjBit G u v)

private lemma supported_of_weight_pos {k n : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (hWs : ∀ i j, W i j = W j i) {label : Fin n → Fin k} {G : SimpleGraph (Fin n)}
    (h : 0 < sampleWeight p W label G) : Supported p W label G := by
  classical
  obtain ⟨bits, rfl⟩ := (graphEquiv n).surjective G
  rw [sampleWeight_bits] at h
  have hn := mul_ne_zero_iff.mp h.ne'
  constructor
  · intro v
    exact lt_of_le_of_ne (hp _) (fun hv =>
      hn.1 (Finset.prod_eq_zero (Finset.mem_univ v) hv.symm))
  · intro u v huv
    let e := orderedEdge u v huv
    have he := orderedEdge_weight hWs label huv
    change W (label e.1.1) (label e.1.2) = W (label u) (label v) at he
    rw [graphEquiv_adjBit bits huv, ← he]
    exact lt_of_le_of_ne (edgeWeight_nonneg (hW _ _) _) (fun hv =>
      hn.2 (Finset.prod_eq_zero (Finset.mem_univ e) hv.symm))

private def Good {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (r : ℕ)
    (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) : Prop :=
  Supported p W label G ∧ ∀ l : Fin r, ExtAt p W label G l.val

private lemma mass_not_supported {k n : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (hWs : ∀ i j, W i j = W j i) :
    mass (n := n) p W (fun label G => ¬ Supported p W label G) = 0 := by
  classical
  unfold mass
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : Supported p W s.1 s.2
  · simp [hs]
  · have hn := sampleWeight_nonneg hp hW s.1 s.2
    have hnp : ¬ 0 < sampleWeight p W s.1 s.2 :=
      fun h => hs (supported_of_weight_pos hp hW hWs h)
    simp only [if_pos hs, le_antisymm (le_of_not_gt hnp) hn]

private noncomputable def badMass {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (r n : ℕ) :
    ℝ := mass (n := n) p W (fun label G => ¬ Good p W r label G)

private lemma badMass_le {k n : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (hWs : ∀ i j, W i j = W j i) (r : ℕ) :
    badMass p W r n ≤ ∑ l : Fin r, extBound p W l.val n := by
  classical
  let E : Option (Fin r) → (Fin n → Fin k) → SimpleGraph (Fin n) → Prop
    | none => fun label G => ¬ Supported p W label G
    | some l => fun label G => ¬ ExtAt p W label G l.val
  calc
    _ ≤ mass p W (fun label G => ∃ j, E j label G) := by
      apply mass_mono hp hW
      intro label G h
      by_cases hs : Supported p W label G
      · have hn : ¬ ∀ l : Fin r, ExtAt p W label G l.val := fun hl => h ⟨hs, hl⟩
        obtain ⟨l, hl⟩ := not_forall.mp hn
        exact ⟨some l, hl⟩
      · exact ⟨none, hs⟩
    _ ≤ ∑ j, mass p W (E j) := mass_exists_le hp hW E
    _ = ∑ l : Fin r, mass p W (E (some l)) := by
      rw [Fintype.sum_option]
      change mass p W (fun label G => ¬ Supported p W label G) + _ = _
      rw [mass_not_supported hp hW hWs, zero_add]
    _ ≤ _ := Finset.sum_le_sum fun _ _ => mass_not_extAt_le hp hp₁ hW hWs

private lemma tendsto_badMass {k : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (hWs : ∀ i j, W i j = W j i) (r : ℕ) :
    Tendsto (badMass p W r) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ l : Fin r, extBound p W l.val n) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.univ : Finset (Fin r)) fun l _ =>
        tendsto_extBound hp hp₁ hW l.val)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => mass_nonneg hp hW) (fun _ => badMass_le hp hp₁ hW hWs r)

/-! A partial isomorphism of the colored graphs can match a move on either side. -/

private def ColoredMatch {k n₁ n₂ m : ℕ}
    (label₁ : Fin n₁ → Fin k) (G₁ : SimpleGraph (Fin n₁))
    (label₂ : Fin n₂ → Fin k) (G₂ : SimpleGraph (Fin n₂))
    (f : Fin m ↪ Fin n₁) (g : Fin m ↪ Fin n₂) : Prop :=
  (∀ i, label₁ (f i) = label₂ (g i)) ∧
    ∀ i j, G₁.Adj (f i) (f j) ↔ G₂.Adj (g i) (g j)

private lemma ColoredMatch.symm {k n₁ n₂ m : ℕ}
    {label₁ : Fin n₁ → Fin k} {G₁ : SimpleGraph (Fin n₁)}
    {label₂ : Fin n₂ → Fin k} {G₂ : SimpleGraph (Fin n₂)}
    {f : Fin m ↪ Fin n₁} {g : Fin m ↪ Fin n₂}
    (h : ColoredMatch label₁ G₁ label₂ G₂ f g) : ColoredMatch label₂ G₂ label₁ G₁ g f :=
  ⟨fun i => (h.1 i).symm, fun i j => (h.2 i j).symm⟩

private lemma ColoredMatch.move {k n₁ n₂ m l : ℕ}
    {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    {label₁ : Fin n₁ → Fin k} {G₁ : SimpleGraph (Fin n₁)}
    {label₂ : Fin n₂ → Fin k} {G₂ : SimpleGraph (Fin n₂)}
    {f : Fin m ↪ Fin n₁} {g : Fin m ↪ Fin n₂}
    (hm : ColoredMatch label₁ G₁ label₂ G₂ f g)
    (hs : Supported p W label₁ G₁) (he : ExtAt p W label₂ G₂ m)
    (idx : Fin l → Fin m) (x : Fin n₁) :
    ∃ (y : Fin n₂) (m' : ℕ) (f' : Fin m' ↪ Fin n₁) (g' : Fin m' ↪ Fin n₂)
      (idx' : Fin (l + 1) → Fin m'),
      m' ≤ m + 1 ∧ ColoredMatch label₁ G₁ label₂ G₂ f' g' ∧
        (f' ∘ idx' = Fin.snoc (f ∘ idx) x) ∧ (g' ∘ idx' = Fin.snoc (g ∘ idx) y) := by
  classical
  by_cases hx : x ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨g i, m, f, g, Fin.snoc idx i, Nat.le_succ _, hm, Fin.comp_snoc _ _ _,
      Fin.comp_snoc _ _ _⟩
  · let c := label₁ x
    let b (i : Fin m) := adjBit G₁ x (f i)
    have hpos : 0 < p c * patternWeight W (label₂ ∘ g) c b := by
      apply mul_pos (hs.1 x)
      apply Finset.prod_pos
      intro i _
      have h := hs.2 x (f i) (fun h => hx ⟨i, h.symm⟩)
      simpa only [b, c, Function.comp_apply, ← hm.1 i] using h
    obtain ⟨y, hy⟩ := he g c b hpos
    have ha (i : Fin m) : G₁.Adj x (f i) ↔ G₂.Adj y (g i) := by
      rw [← adjBit_eq_true G₁, ← adjBit_eq_true G₂, hy.2 i]
    refine ⟨y, m + 1, Fin.Embedding.snoc f hx, Fin.Embedding.snoc g y.property,
      Fin.snoc (Fin.castSucc ∘ idx) (Fin.last m), le_rfl, ?_, ?_, ?_⟩
    · constructor
      · intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.Embedding.snoc_last] using hy.1.symm
        | cast i => simpa only [Fin.Embedding.snoc_castSucc] using hm.1 i
      · intro i j
        cases i using Fin.lastCases <;> cases j using Fin.lastCases
        · simp [Fin.Embedding.snoc_last]
        · simpa only [Fin.Embedding.snoc_last, Fin.Embedding.snoc_castSucc] using ha _
        · simp only [Fin.Embedding.snoc_last, Fin.Embedding.snoc_castSucc]
          rw [G₁.adj_comm, G₂.adj_comm]
          exact ha _
        · simpa only [Fin.Embedding.snoc_castSucc] using hm.2 _ _
    · funext i
      cases i using Fin.lastCases <;> simp [Function.comp_def]
    · funext i
      cases i using Fin.lastCases <;> simp [Function.comp_def]

/-! The syntax lemmas for graph formulas also appear in
ShelahSpencerZeroOneLaw.zeroOne_irrational. -/

private def quantDepth : ∀ {l : ℕ}, Language.graph.BoundedFormula Empty l → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp ψ₁ ψ₂ => max (quantDepth ψ₁) (quantDepth ψ₂)
  | _, .all ψ => quantDepth ψ + 1

private lemma graph_term_eq_var {l : ℕ} (t : Language.graph.Term (Empty ⊕ Fin l)) :
    ∃ i : Fin l, t = .var (.inr i) := by
  cases t with
  | var k =>
      cases k with
      | inl e => exact e.elim
      | inr i => exact ⟨i, rfl⟩
  | func f _ => exact f.elim

private lemma rel_adj_realize {V : Type*} {l : ℕ} (G : SimpleGraph V)
    (ts : Fin 2 → Language.graph.Term (Empty ⊕ Fin l)) (v : Empty → V) (xs : Fin l → V)
    {i j : Fin l} (hi : ts 0 = .var (.inr i)) (hj : ts 1 = .var (.inr j)) :
    @Language.BoundedFormula.Realize Language.graph V G.structure Empty l
      (.rel Language.graphRel.adj ts) v xs ↔ G.Adj (xs i) (xs j) := by
  change G.Adj (@Language.Term.realize Language.graph V G.structure _ (Sum.elim v xs) (ts 0))
      (@Language.Term.realize Language.graph V G.structure _ (Sum.elim v xs) (ts 1)) ↔
    G.Adj (xs i) (xs j)
  rw [hi, hj]
  rfl

private lemma formula_agrees {k n₁ n₂ r : ℕ}
    {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    {label₁ : Fin n₁ → Fin k} {G₁ : SimpleGraph (Fin n₁)}
    {label₂ : Fin n₂ → Fin k} {G₂ : SimpleGraph (Fin n₂)}
    (h₁ : Good p W r label₁ G₁) (h₂ : Good p W r label₂ G₂) :
    ∀ {l : ℕ} (ψ : Language.graph.BoundedFormula Empty l) {m : ℕ}
      (f : Fin m ↪ Fin n₁) (g : Fin m ↪ Fin n₂) (idx : Fin l → Fin m),
      m + quantDepth ψ ≤ r → ColoredMatch label₁ G₁ label₂ G₂ f g →
      (@Language.BoundedFormula.Realize Language.graph (Fin n₁) G₁.structure Empty l
          ψ default (f ∘ idx) ↔
        @Language.BoundedFormula.Realize Language.graph (Fin n₂) G₂.structure Empty l
          ψ default (g ∘ idx)) := by
  intro l ψ
  induction ψ with
  | falsum => intros; rfl
  | equal t₁ t₂ =>
    intro m f g idx _ _
    obtain ⟨i, rfl⟩ := graph_term_eq_var t₁
    obtain ⟨j, rfl⟩ := graph_term_eq_var t₂
    simp only [Language.BoundedFormula.Realize, Language.Term.realize, Sum.elim_inr,
      Function.comp_apply, f.injective.eq_iff, g.injective.eq_iff]
  | rel R ts =>
    intro m f g idx _ hm
    cases R
    obtain ⟨i, hi⟩ := graph_term_eq_var (ts 0)
    obtain ⟨j, hj⟩ := graph_term_eq_var (ts 1)
    rw [rel_adj_realize G₁ ts default (f ∘ idx) hi hj,
      rel_adj_realize G₂ ts default (g ∘ idx) hi hj]
    exact hm.2 (idx i) (idx j)
  | imp φ ψ ihφ ihψ =>
    intro m f g idx hr hm
    have hrφ := (Nat.add_le_add_left (le_max_left (quantDepth φ) (quantDepth ψ)) m).trans hr
    have hrψ := (Nat.add_le_add_left (le_max_right (quantDepth φ) (quantDepth ψ)) m).trans hr
    exact imp_congr (ihφ f g idx hrφ hm) (ihψ f g idx hrψ hm)
  | all θ ih =>
    intro m f g idx hr hm
    simp only [quantDepth] at hr
    have hmr : m < r := by omega
    simp only [Language.BoundedFormula.Realize]
    constructor
    · intro hall y
      obtain ⟨x, m', g', f', idx', hm', hm'', hy, hx⟩ :=
        hm.symm.move h₂.1 (h₁.2 ⟨m, hmr⟩) idx y
      have hi := ih f' g' idx' (by omega) hm''.symm
      rw [hx, hy] at hi
      exact hi.mp (hall x)
    · intro hall x
      obtain ⟨y, m', f', g', idx', hm', hm'', hx, hy⟩ :=
        hm.move h₁.1 (h₂.2 ⟨m, hmr⟩) idx x
      have hi := ih f' g' idx' (by omega) hm''
      rw [hx, hy] at hi
      exact hi.mpr (hall y)

private lemma sentence_agrees {k n₁ n₂ : ℕ}
    {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    {label₁ : Fin n₁ → Fin k} {G₁ : SimpleGraph (Fin n₁)}
    {label₂ : Fin n₂ → Fin k} {G₂ : SimpleGraph (Fin n₂)}
    (φ : Language.graph.Sentence)
    (h₁ : Good p W (quantDepth φ) label₁ G₁) (h₂ : Good p W (quantDepth φ) label₂ G₂) :
    satisfies G₁ φ ↔ satisfies G₂ φ := by
  let f : Fin 0 ↪ Fin n₁ := ⟨Fin.elim0, fun i => i.elim0⟩
  let g : Fin 0 ↪ Fin n₂ := ⟨Fin.elim0, fun i => i.elim0⟩
  have hm : ColoredMatch label₁ G₁ label₂ G₂ f g :=
    ⟨fun i => i.elim0, fun i => i.elim0⟩
  have h := formula_agrees h₁ h₂ φ f g Fin.elim0 (by simp) hm
  have hf : f ∘ (Fin.elim0 : Fin 0 → Fin 0) = default := Subsingleton.elim _ _
  have hg : g ∘ (Fin.elim0 : Fin 0 → Fin 0) = default := Subsingleton.elim _ _
  simpa only [satisfies, Language.Sentence.Realize, Language.Formula.Realize, hf, hg] using h

private lemma mass_satisfies {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (φ : Language.graph.Sentence) :
    mass (n := n) p W (fun _ G => satisfies G φ) = sentenceProbability p W φ n := by
  unfold mass sentenceProbability
  rw [Fintype.sum_prod_type]

private lemma zero_one {k : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (hWs : ∀ i j, W i j = W j i)
    (φ : Language.graph.Sentence) :
    Tendsto (sentenceProbability p W φ) atTop (𝓝 0) ∨
      Tendsto (sentenceProbability p W φ) atTop (𝓝 1) := by
  classical
  let r := quantDepth φ
  have hbad := tendsto_badMass hp hp₁ hW hWs r
  by_cases h : ∃ (n : ℕ) (label : Fin n → Fin k) (G : SimpleGraph (Fin n)),
    Good p W r label G ∧ satisfies G φ
  · obtain ⟨_, _, _, hg, hφ⟩ := h
    have hl : Tendsto (fun n => mass (n := n) p W (fun _ G => ¬ satisfies G φ)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
        (fun _ => mass_nonneg hp hW) (fun _ => mass_mono hp hW fun _ _ hn hg' =>
          hn ((sentence_agrees φ hg hg').mp hφ))
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hl
    right
    simpa only [mass_not hp₁, mass_satisfies, sub_sub_cancel, sub_zero] using ht
  · have hl : Tendsto (fun n => mass (n := n) p W (fun _ G => satisfies G φ)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
        (fun _ => mass_nonneg hp hW) (fun n => mass_mono hp hW fun label G hφ hg =>
          h ⟨n, label, G, hg, hφ⟩)
    left
    simpa only [mass_satisfies] using hl

end OMA.P_mo_460186

/-- Feasible colored extensions occur with high probability and determine the truth of
each fixed graph sentence. -/
theorem OMA.solution : type_of% @OMA.S_mo_460186.main := by
  intro k _ p W hp hp₁ hW hWs φ
  have h := OMA.P_mo_460186.zero_one hp hp₁ hW hWs φ
  exact h.imp (Filter.tendsto_add_atTop_iff_nat 1).2 (Filter.tendsto_add_atTop_iff_nat 1).2
