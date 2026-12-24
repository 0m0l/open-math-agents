import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2
import Mathlib

/-!
# Local and global overlap estimates for friendly bisections

Credit: @bigdegenenergy. The finite second-moment section is copied from the merged proof of
`Green91.green_91.variants.all_friendly.R1.H1.R2.H1.R1.H1`, credit @Stefan2git.
Reference: Minzer, Sah and Sawhney, https://arxiv.org/abs/2305.03543, Sections 3 and 7.

Fix the margin `sqrt m / 100`. Write `F s` for the number of graphs in which the bisection `s`
is friendly with this margin and `J s t` for the number in which both `s` and `t` are. For
overlap `k = |t ∩ s|` the number of pairs has relative weight `C(m,k)^2 / C(2m,m)`, which
behaves like a Gaussian in `2k - m` with exponent `-(2k-m)^2/m`.

* `H1` (local estimate): for `|2k - m| ≤ m / 10` the correlation of the two events is at most
  `K * exp (L * (2k-m)^2 / m)` with some `L < 1`. The Gaussian heuristic predicts any `L > 0.61`.
  This is the only place where a sharp multiplicative constant is needed.
* `H2` (global estimate): for the remaining overlaps in `[m/100, m - m/100]`, each term is at most
  a `1/m` fraction of the target. The predicted ratio is exponentially small in `m`, so only
  exponential rates matter here.
* `H3` (near-boundary overlaps): the binomial weight of the overlaps outside `[m/100, m - m/100]`
  is at most a constant multiple of the first moment.

`main` proves in full the finite second-moment inequality, the discrete Gaussian summation
`∑ C(m,k)^2 exp (L (2k-m)^2/m) ≤ G * C(2m,m)` for `L < 1`, and the assembly of the three ranges.
-/

namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2

open Green91 Finset
open scoped Classical

/-- Local overlap estimate with a sharp constant, for `|2k - m| ≤ m / 10`. -/
def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ᶠ m : ℕ in Filter.atTop,
    ∀ s t : Finset (Fin (2 * m)), s.card = m → t.card = m →
      10 * |2 * ((t ∩ s).card : ℝ) - m| ≤ m →
      (2 : ℝ) ^ ((2 * m).choose 2) *
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G t v : ℝ)) ∧
          (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ))).card : ℝ) ≤
      K * Real.exp (L * (2 * ((t ∩ s).card : ℝ) - m) ^ 2 / m) *
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card : ℝ) ^ 2

/-- Global overlap estimate, away from the balanced overlap and from the two endpoints. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop,
    ∀ s t : Finset (Fin (2 * m)), s.card = m → t.card = m →
      (m : ℝ) < 10 * |2 * ((t ∩ s).card : ℝ) - m| →
      m / 100 ≤ (t ∩ s).card → (t ∩ s).card ≤ m - m / 100 →
      (m : ℝ) * ((2 : ℝ) ^ ((2 * m).choose 2) * ((m.choose (t ∩ s).card : ℝ) ^ 2 *
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G t v : ℝ)) ∧
          (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ))).card : ℝ))) ≤
      ((2 * m).choose m : ℝ) *
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card : ℝ) ^ 2

/-- Near-boundary overlaps: their binomial weight is at most a constant times the first moment. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in Filter.atTop,
    ∀ s : Finset (Fin (2 * m)), s.card = m →
      (∑ k ∈ (range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k),
        (m.choose k : ℝ) ^ 2) ≤
      C * ((2 * m).choose m : ℝ) *
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card : ℝ) /
        (2 : ℝ) ^ ((2 * m).choose 2)

/-- The finite second-moment inequality, proved below as `finite_moment`. -/
private def FiniteMoment : Prop :=
  ∀ (m : ℕ) (h : ℝ), ∃ (s : Finset (Fin (2*m))) (t : ℕ → Finset (Fin (2*m))),
    s.card = m ∧ (∀ k ≤ m, (t k).card = m ∧ (t k ∩ s).card = k) ∧
    ∀ C : ℝ, 0 < C →
    (
      let good := fun (G : SimpleGraph (Fin (2*m))) (u : Finset (Fin (2*m))) =>
        ∀ v, h ≤ (friendliness G u v : ℝ)
      let F : ℝ := ((univ.filter fun G : SimpleGraph (Fin (2*m)) => good G s).card : ℕ)
      let J := fun k : ℕ => (((univ.filter fun G : SimpleGraph (Fin (2*m)) =>
        good G (t k) ∧ good G s).card : ℕ) : ℝ)
      (2 : ℝ)^((2*m).choose 2) * (∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * J k) <
        C * ((2*m).choose m : ℝ) * F^2) →
    ENNReal.ofReal C⁻¹ ≤ prob (2*m) (fun G => ∃ u : Finset (Fin (2*m)), u.card = m ∧
      ∀ v, h ≤ (friendliness G u v : ℝ))

section
/- Exact overlap frequencies for oriented balanced bipartitions. -/
namespace Green91Overlap
open Finset
open scoped Classical

private abbrev cuts (m : ℕ) := (univ : Finset (Fin (2*m))).powersetCard m

theorem overlap_count {m : ℕ} (s : Finset (Fin (2*m))) (hs : s.card = m) (k : ℕ) :
    ((cuts m).filter fun t => (t ∩ s).card = k).card = (m.choose k)^2 := by
  classical
  let L := ((cuts m).filter fun t => (t ∩ s).card = k)
  let A := s.powersetCard k
  let B := sᶜ.powersetCard (m-k)
  have he : L.card = (A ×ˢ B).card := by
    apply Finset.card_bij (fun t _ => (t ∩ s,t \ s))
    · intro t ht
      obtain ⟨hb,hk⟩ := mem_filter.mp ht
      have htc := (mem_powersetCard.mp hb).2
      have hkc := card_sdiff_add_card_inter t s
      apply mem_product.mpr
      refine ⟨mem_powersetCard.mpr ⟨inter_subset_right,hk⟩,
        mem_powersetCard.mpr ⟨?_,by change (t \ s).card = m-k; omega⟩⟩
      intro x hx
      exact mem_compl.mpr (mem_sdiff.mp hx).2
    · intro t _ u _ h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      ext x
      by_cases hxs : x ∈ s
      · simpa only [mem_inter,hxs,and_true] using (Finset.ext_iff.mp h₁ x)
      · simpa only [mem_sdiff,hxs,not_false_eq_true,and_true] using (Finset.ext_iff.mp h₂ x)
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨has,hak⟩ := mem_powersetCard.mp ha
      obtain ⟨hbs,hbk⟩ := mem_powersetCard.mp hb
      have disj : Disjoint a b := disjoint_left.mpr fun x hx hy => (mem_compl.mp (hbs hy)) (has hx)
      have left : (a ∪ b) ∩ s = a := by
        ext x
        simp only [mem_inter,mem_union]
        exact ⟨fun ⟨hx,hsx⟩ => hx.elim id fun hb' => False.elim ((mem_compl.mp (hbs hb')) hsx),
          fun hx => ⟨Or.inl hx,has hx⟩⟩
      have right : (a ∪ b) \ s = b := by
        ext x
        simp only [mem_sdiff,mem_union]
        exact ⟨fun ⟨hx,hsx⟩ => hx.elim (fun ha' => False.elim (hsx (has ha'))) id,
          fun hx => ⟨Or.inr hx,mem_compl.mp (hbs hx)⟩⟩
      have hkm := card_le_card has
      refine ⟨a ∪ b,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,by rw [left,hak]⟩,
        Prod.ext left right⟩
      rw [card_union_of_disjoint disj,hak,hbk]
      omega
  change L.card = _
  rw [he,card_product,card_powersetCard,card_powersetCard,card_compl,Fintype.card_fin,hs]
  have hdiff : 2*m-m=m := by omega
  rw [hdiff,pow_two]
  by_cases hk : k ≤ m
  · rw [Nat.choose_symm hk]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k),zero_mul,zero_mul]

/-- Summing a quantity depending only on the overlap with a fixed cut. -/
theorem sum_overlap {m : ℕ} (s : Finset (Fin (2*m))) (hs : s.card = m) (q : ℕ → ℝ) :
    (∑ t ∈ cuts m, q (t ∩ s).card) =
      ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * q k := by
  classical
  have maps (t : Finset (Fin (2*m))) (_ht : t ∈ cuts m) : (t ∩ s).card ∈ range (m+1) :=
    mem_range.mpr (by have := card_le_card (inter_subset_right (s₁:=t) (s₂:=s)); omega)
  rw [← sum_fiberwise_of_maps_to' maps q]
  apply sum_congr rfl
  intro k _
  rw [sum_const, nsmul_eq_mul, overlap_count s hs k, Nat.cast_pow]

end Green91Overlap
end

section
/- Relabeling two balanced subsets by matching their four membership regions. -/
namespace Green91CutOrbit
open Finset Green91
open scoped Classical

private def bits {α : Type*} [DecidableEq α] (s t : Finset α) (x : α) : Bool × Bool :=
  (decide (x ∈ s),decide (x ∈ t))

private def cell {α : Type*} [DecidableEq α] [Fintype α] (s t : Finset α) : Bool × Bool → Finset α
  | (false,false) => (s ∪ t)ᶜ
  | (false,true) => t \ s
  | (true,false) => s \ t
  | (true,true) => s ∩ t

private lemma cell_spec {α : Type*} [DecidableEq α] [Fintype α] (s t : Finset α)
    (b : Bool × Bool) (x : α) : x ∈ cell s t b ↔ bits s t x = b := by
  rcases b with ⟨i,j⟩
  cases i <;> cases j <;> simp [cell,bits,Prod.ext_iff,and_comm]

theorem relabel_cuts {m : ℕ} (a b s t : Finset (Fin (2*m)))
    (ha : a.card = m) (hb : b.card = m) (hs : s.card = m) (ht : t.card = m)
    (hk : (a ∩ b).card = (s ∩ t).card) :
    ∃ e : Equiv.Perm (Fin (2*m)), (∀ v, v ∈ a ↔ e v ∈ s) ∧ (∀ v, v ∈ b ↔ e v ∈ t) := by
  classical
  have counts (c : Bool × Bool) : (cell a b c).card = (cell s t c).card := by
    rcases c with ⟨i,j⟩
    cases i <;> cases j
    · simp only [cell, card_compl, Fintype.card_fin]
      have := card_union_add_card_inter a b
      have := card_union_add_card_inter s t
      omega
    · change (b \ a).card = (t \ s).card
      have h₁ := card_sdiff_add_card_inter b a
      have h₂ := card_sdiff_add_card_inter t s
      rw [inter_comm b a] at h₁
      rw [inter_comm t s] at h₂
      omega
    · change (a \ b).card = (s \ t).card
      have := card_sdiff_add_card_inter a b
      have := card_sdiff_add_card_inter s t
      omega
    · exact hk
  let f (c : Bool × Bool) : {v // bits a b v = c} ≃ {v // bits s t v = c} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_of_subtype _ (cell_spec a b c), Fintype.card_of_subtype _ (cell_spec s t c)]
      exact counts c)
  let e := Equiv.ofFiberEquiv f
  have eqb (v) : bits s t (e v) = bits a b v := Equiv.ofFiberEquiv_map f v
  refine ⟨e,fun v => ?_,fun v => ?_⟩
  · have eq := congrArg Prod.fst (eqb v)
    simpa [bits,eq_iff_iff] using eq.symm
  · have eq := congrArg Prod.snd (eqb v)
    simpa [bits,eq_iff_iff] using eq.symm

private def graphEquiv {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (SimpleGraph (Fin n)) where
  toFun G := G.comap e.symm
  invFun G := G.comap e
  left_inv G := by ext x y; simp
  right_inv G := by ext x y; simp

theorem friendliness_relabel {n : ℕ} (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n))
    (s t : Finset (Fin n)) (h : ∀ v, v ∈ s ↔ e v ∈ t) (v : Fin n) :
    friendliness G s v = friendliness (G.comap e.symm) t (e v) := by
  classical
  unfold friendliness
  congr 2
  all_goals
    apply Finset.card_bijective e e.bijective
    intro w
    simp [h]

theorem joint_count_congr {m : ℕ} (a b s t : Finset (Fin (2*m)))
    (ha : a.card = m) (hb : b.card = m) (hs : s.card = m) (ht : t.card = m)
    (hk : (a ∩ b).card = (s ∩ t).card) (h : ℝ) :
    (univ.filter fun G : SimpleGraph (Fin (2*m)) =>
      (∀ v, h ≤ (friendliness G a v : ℝ)) ∧ ∀ v, h ≤ (friendliness G b v : ℝ)).card =
    (univ.filter fun G : SimpleGraph (Fin (2*m)) =>
      (∀ v, h ≤ (friendliness G s v : ℝ)) ∧ ∀ v, h ≤ (friendliness G t v : ℝ)).card := by
  classical
  obtain ⟨e,ea,eb⟩ := relabel_cuts a b s t ha hb hs ht hk
  apply Finset.card_bijective (graphEquiv e) (graphEquiv e).bijective
  intro G
  simp only [mem_filter,mem_univ,true_and]
  have tr (p q : Finset (Fin (2*m))) (hp : ∀ v, v ∈ p ↔ e v ∈ q) :
      (∀ v, h ≤ (friendliness G p v : ℝ)) ↔ ∀ v, h ≤ (friendliness (graphEquiv e G) q v : ℝ) := by
    constructor
    · intro H w
      obtain ⟨v,rfl⟩ := e.surjective w
      change h ≤ (friendliness (G.comap e.symm) q (e v) : ℝ)
      rw [← friendliness_relabel G e p q hp v]
      exact H v
    · intro H v
      rw [friendliness_relabel G e p q hp v]
      exact H (e v)
  exact and_congr (tr a s ea) (tr b t eb)

end Green91CutOrbit
end

section
/- Uniform graph probability formulas from the merged Green91.green_91 proof. -/
open Filter Asymptotics MeasureTheory ProbabilityTheory Finset
open scoped Topology

namespace Green91Proof

open Green91
open scoped Classical

/- ## Section 1: Bridge between `prob n` and finite counting -/

section Bridge

/-- Non-diagonal unordered pairs of vertices in `Fin n`. -/
private abbrev NonDiagSym2 (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

lemma card_nonDiagSym2 (n : ℕ) : Fintype.card (NonDiagSym2 n) = n.choose 2 := by
  have h : Fintype.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) = n.choose 2 := by
    have h0 := @Sym2.card_diagSet_compl (Fin n) _ _
    rwa [Fintype.card_fin] at h0
  rw [← h]
  refine Fintype.card_congr
    { toFun := fun ⟨e, he⟩ => ⟨e, he⟩
      invFun := fun ⟨e, he⟩ => ⟨e, he⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Explicit equivalence between `SimpleGraph (Fin n)` and Boolean functions on `NonDiagSym2 n`. -/
private noncomputable def simpleGraphEquivEdgeFn (n : ℕ) :
    SimpleGraph (Fin n) ≃ (NonDiagSym2 n → Bool) where
  toFun G e := decide (e.1 ∈ G.edgeSet)
  invFun f := SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ h : ¬ e.IsDiag, f ⟨e, h⟩ = true}
  left_inv G := by
    ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, huv⟩, _⟩; exact huv
    · intro huv
      have hne : u ≠ v := G.ne_of_adj huv
      refine ⟨⟨?_, huv⟩, hne⟩
      simpa [Sym2.mk_isDiag_iff] using hne
  right_inv f := by
    funext ⟨e, he⟩
    have hnd : e ∉ (Sym2.diagSet : Set (Sym2 (Fin n))) := he
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
      hnd, not_false_eq_true, and_true]
    cases hf : f ⟨e, he⟩ <;> simp [he, hf]

lemma card_simpleGraph (n : ℕ) :
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ n.choose 2 := by
  rw [Fintype.card_congr (simpleGraphEquivEdgeFn n), Fintype.card_fun, Fintype.card_bool,
    card_nonDiagSym2]

lemma prob_eq_card_mul (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = ((Finset.univ.filter P).card : ENNReal) * ((1 / 2 : ENNReal) ^ n.choose 2) := by
  unfold prob
  set μ := SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
  have hsingle : ∀ G : SimpleGraph (Fin n), μ {G} = (1 / 2 : ENNReal) ^ n.choose 2 := by
    intro G
    rw [SimpleGraph.binomialRandom_singleton]
    have hp : (unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ : ENNReal) = 1 / 2 := by
      have hnn : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (2 : NNReal)⁻¹ := by
        apply NNReal.coe_injective
        change (1 / 2 : ℝ) = ((2 : NNReal)⁻¹ : ℝ)
        norm_num
      rw [hnn, ENNReal.coe_inv two_ne_zero, one_div]
      rfl
    have hsp : (unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) : ENNReal) = 1 / 2 := by
      have hnn : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = (2 : NNReal)⁻¹ := by
        apply NNReal.coe_injective
        change (1 - 1 / 2 : ℝ) = ((2 : NNReal)⁻¹ : ℝ)
        norm_num
      rw [hnn, ENNReal.coe_inv two_ne_zero, one_div]
      rfl
    rw [hp, hsp, ← pow_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle : G.edgeSet.ncard ≤ n.choose 2 := by
      have hsub : G.edgeSet ⊆ (Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ :=
        SimpleGraph.edgeSet_subset_compl_diagSet G
      calc G.edgeSet.ncard ≤ ((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = Nat.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) := Nat.card_coe_set_eq _
        _ = Fintype.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) := (Fintype.card_eq_nat_card).symm
        _ = n.choose 2 := by
            have h0 := @Sym2.card_diagSet_compl (Fin n) _ _
            rwa [Fintype.card_fin] at h0
    rw [Nat.add_sub_of_le hle]
  have hset : {G : SimpleGraph (Fin n) | P G} =
      ⋃ G ∈ (Finset.univ.filter P : Finset (SimpleGraph (Fin n))),
        ({G} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp
  rw [hset, measure_biUnion_finset]
  · simp [hsingle]
  · intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.2 hne
  · intro G _
    have h1 : ({G} : Set (SimpleGraph (Fin n))) =
        SimpleGraph.edgeSet ⁻¹' ({G.edgeSet} : Set (Set (Sym2 (Fin n)))) := by
      ext H
      simp
    rw [h1]
    apply SimpleGraph.measurable_edgeSet
    have h2 : ({G.edgeSet} : Set (Set (Sym2 (Fin n)))) =
        ⋂ e : Sym2 (Fin n), {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} := by
      ext s
      simp [Set.ext_iff]
    rw [h2]
    refine MeasurableSet.iInter fun e => ?_
    by_cases he : e ∈ G.edgeSet
    · have h3 : {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} =
          {s : Set (Sym2 (Fin n)) | e ∈ s} := by ext s; simp [he]
      rw [h3]
      exact measurableSet_mem e
    · have h3 : {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} =
          {s : Set (Sym2 (Fin n)) | e ∈ s}ᶜ := by ext s; simp [he]
      rw [h3]
      exact (measurableSet_mem e).compl

lemma prob_eq_ofReal_card_div (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = ENNReal.ofReal
      (((Finset.univ.filter P).card : ℝ) / (2 ^ n.choose 2 : ℝ)) := by
  rw [prob_eq_card_mul]
  symm
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  congr 1
  rw [← inv_pow, ENNReal.ofReal_pow (by positivity), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp
end Bridge
end Green91Proof
end

section
/- Exact first and second moments for balanced cuts in uniform random graphs. -/
namespace Green91CutMoments
open Finset Green91 Green91Overlap
open scoped Classical
private abbrev V (m : ℕ) := Fin (2*m)
private abbrev Graph (m : ℕ) := SimpleGraph (V m)

private def qualifies {m : ℕ} (h : ℝ) (G : Graph m) (s : Finset (V m)) : Prop :=
  ∀ v, h ≤ (friendliness G s v : ℝ)

private noncomputable def count {m : ℕ} (h : ℝ) (G : Graph m) : ℕ :=
  ((cuts m).filter (qualifies h G)).card

private noncomputable def joint {m : ℕ} (h : ℝ) (s t : Finset (V m)) : ℕ :=
  (univ.filter fun G : Graph m => qualifies h G s ∧ qualifies h G t).card

private theorem cuts_nonempty (m : ℕ) : (cuts m).Nonempty :=
  powersetCard_nonempty.mpr (by simp; omega)

private noncomputable def base (m : ℕ) := (cuts_nonempty m).choose

theorem base_card (m : ℕ) : (base m).card = m := (mem_powersetCard.mp (cuts_nonempty m).choose_spec).2

private theorem have_mate {m k : ℕ} (hk : k ≤ m) :
    (((cuts m).filter fun t => (t ∩ base m).card = k)).Nonempty := by
  apply card_pos.mp
  rw [overlap_count _ (base_card _) k]
  exact pow_pos (Nat.choose_pos hk) _

private noncomputable def mate (m k : ℕ) : Finset (V m) := if h : k ≤ m then (have_mate h).choose else base m

theorem mate_spec {m k : ℕ} (hk : k ≤ m) :
    (mate m k).card = m ∧ (mate m k ∩ base m).card = k := by
  rw [mate,dif_pos hk]
  obtain ⟨hb,hi⟩ := mem_filter.mp (have_mate hk).choose_spec
  exact ⟨(mem_powersetCard.mp hb).2,hi⟩

private noncomputable def single (m : ℕ) (h : ℝ) := joint h (base m) (base m)
private noncomputable def pair (m : ℕ) (h : ℝ) (k : ℕ) := joint h (mate m k) (base m)
private noncomputable def weight {m : ℕ} (h : ℝ) (G : Graph m) (s : Finset (V m)) : ℝ :=
  if qualifies h G s then 1 else 0

private theorem count_sum {m} (h : ℝ) (G : Graph m) :
    (count h G : ℝ) = ∑ s ∈ cuts m, weight h G s := by
  simp only [count,weight,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

private theorem weight_joint {m} (h : ℝ) (s t : Finset (V m)) :
    (∑ G : Graph m, weight h G s * weight h G t) = (joint h s t : ℝ) := by
  unfold joint
  rw [Finset.card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro G _
  by_cases a : qualifies h G s <;> by_cases b : qualifies h G t <;> simp [weight,a,b]

private theorem joint_raw {m} (h : ℝ) (s t : Finset (V m)) : joint h s t =
    (univ.filter fun G : Graph m => (∀ v, h ≤ (friendliness G s v : ℝ)) ∧ ∀ v, h ≤ (friendliness G t v : ℝ)).card := by
  classical
  unfold joint
  congr 1
  ext G
  constructor <;> intro hG <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hG).2⟩

theorem joint_eq_pair {m} (h : ℝ) {s t : Finset (V m)} (hs : s ∈ cuts m) (ht : t ∈ cuts m) :
    joint h t s = pair m h (t ∩ s).card := by
  have sm := (mem_powersetCard.mp hs).2
  have tm := (mem_powersetCard.mp ht).2
  have hk : (t ∩ s).card ≤ m := (card_le_card inter_subset_right).trans_eq sm
  obtain ⟨hm,hi⟩ := mate_spec hk
  unfold pair
  rw [joint_raw,joint_raw]
  exact Green91CutOrbit.joint_count_congr _ _ _ _ tm sm hm (base_card m) hi.symm h

theorem first_moment (m : ℕ) (h : ℝ) :
    (∑ G : Graph m, (count h G : ℝ)) = ((2*m).choose m : ℝ) * single m h := by
  simp_rw [count_sum]
  rw [Finset.sum_comm]
  have same (s : Finset (V m)) (hs : s ∈ cuts m) : (∑ G : Graph m, weight h G s) = (single m h : ℝ) := by
    have hc := (mem_powersetCard.mp hs).2
    have eq := Green91CutOrbit.joint_count_congr s s (base m) (base m) hc hc (base_card m) (base_card m)
      (by simp [hc,base_card]) h
    calc
      _ = ∑ G : Graph m, weight h G s * weight h G s := by
        apply sum_congr rfl
        intro G _
        by_cases H : qualifies h G s <;> simp [weight,H]
      _ = _ := by
        rw [weight_joint,single,joint_raw,joint_raw]
        exact_mod_cast eq
  rw [sum_congr rfl same, sum_const,nsmul_eq_mul]
  simp [cuts]

private noncomputable def overlapSum (m : ℕ) (h : ℝ) : ℝ :=
  ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * pair m h k

theorem second_moment (m : ℕ) (h : ℝ) :
    (∑ G : Graph m, (count h G : ℝ)^2) = ((2*m).choose m : ℝ) * overlapSum m h := by
  have expand (G : Graph m) : (count h G : ℝ)^2 =
      ∑ s ∈ cuts m, ∑ t ∈ cuts m, weight h G t * weight h G s := by
    rw [count_sum,pow_two,Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    rw [Finset.sum_mul]
  simp_rw [expand]
  rw [Finset.sum_comm]
  have block (s : Finset (V m)) (hs : s ∈ cuts m) :
      (∑ G : Graph m, ∑ t ∈ cuts m, weight h G t * weight h G s) = overlapSum m h := by
    rw [Finset.sum_comm]
    simp_rw [weight_joint]
    calc
      _ = ∑ t ∈ cuts m, (pair m h (t ∩ s).card : ℝ) :=
        sum_congr rfl fun t ht => congrArg (fun n : ℕ => (n : ℝ)) (joint_eq_pair h hs ht)
      _ = _ := sum_overlap s (mem_powersetCard.mp hs).2 fun k => (pair m h k : ℝ)
  rw [sum_congr rfl block,sum_const,nsmul_eq_mul]
  simp [cuts]

private noncomputable def hits (m : ℕ) (h : ℝ) : Finset (Graph m) :=
  univ.filter fun G => 0 < count h G

theorem finite_second_moment_bound (m : ℕ) (h : ℝ) :
    ((2*m).choose m : ℝ) * (single m h : ℝ)^2 ≤ ((hits m h).card : ℝ) * overlapSum m h := by
  classical
  have H := sq_sum_le_card_mul_sum_sq (s:=hits m h) (f:=fun G : Graph m => (count h G : ℝ))
  have hs₁ : (∑ G ∈ hits m h, (count h G : ℝ)) = ∑ G : Graph m, (count h G : ℝ) := by
    apply Finset.sum_filter_of_ne
    intro G _ nz
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at nz
  have hs₂ : (∑ G ∈ hits m h, (count h G : ℝ)^2) = ∑ G : Graph m, (count h G : ℝ)^2 := by
    apply Finset.sum_filter_of_ne
    intro G _ nz
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at nz
  rw [hs₁,hs₂,first_moment,second_moment] at H
  let B : ℝ := (2*m).choose m
  have bpos : 0 < B := by dsimp [B]; exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  apply le_of_mul_le_mul_left (a:=B) _ bpos
  calc
    B * (B * (single m h : ℝ)^2) = (B * single m h)^2 := by ring
    _ ≤ _ := H
    _ = _ := by ring

end Green91CutMoments
end

section
/- Finite lower bound and complement symmetry for the overlap formulation. -/
namespace Green91CutProbability
open Finset Green91 Green91Overlap Green91CutMoments
open scoped Classical

private theorem hit_event (m : ℕ) (h : ℝ) : hits m h = univ.filter (fun G : Graph m =>
    ∃ s : Finset (V m), s.card = m ∧ ∀ v, h ≤ (friendliness G s v : ℝ)) := by
  classical
  ext G
  simp [hits,count,cuts,card_pos,Finset.Nonempty,qualifies]

theorem probability_of_overlap_bound (m : ℕ) (h C : ℝ) (hc : 0 < C)
    (hp : 0 < single m h)
    (bound : (2 : ℝ)^((2*m).choose 2) * overlapSum m h ≤
      C * ((2*m).choose m : ℝ) * (single m h : ℝ)^2) :
    ENNReal.ofReal C⁻¹ ≤ prob (2*m) (fun G =>
      ∃ s : Finset (V m), s.card = m ∧ ∀ v, h ≤ (friendliness G s v : ℝ)) := by
  let D : ℝ := 2^((2*m).choose 2)
  let A : ℝ := ((2*m).choose m : ℝ) * (single m h : ℝ)^2
  have ap : 0 < A := by
    dsimp only [A]
    exact mul_pos (by exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega))
      (pow_pos (by exact_mod_cast hp) _)
  have dp : 0 < D := by dsimp [D]; positivity
  have hb : D * overlapSum m h ≤ C * A := by simpa [D,A,mul_assoc] using bound
  have cs : A ≤ ((hits m h).card : ℝ) * overlapSum m h := finite_second_moment_bound m h
  have scaled := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (hits m h).card)
  have out : D ≤ ((hits m h).card : ℝ) * C := by
    apply le_of_mul_le_mul_right (a:=A) _ ap
    calc
      D * A ≤ D * (((hits m h).card : ℝ) * overlapSum m h) := mul_le_mul_of_nonneg_left cs dp.le
      _ = ((hits m h).card : ℝ) * (D * overlapSum m h) := by ring
      _ ≤ _ := scaled
      _ = _ := by ring
  rw [Green91Proof.prob_eq_ofReal_card_div]
  apply ENNReal.ofReal_le_ofReal
  calc
    C⁻¹ ≤ ((hits m h).card : ℝ) / D := by
      rw [le_div_iff₀ dp,← div_eq_inv_mul,div_le_iff₀ hc]
      exact out
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ dp.le
      apply Nat.cast_le.mpr
      apply card_le_card
      rw [hit_event]
      exact Eq.le (@Finset.filter_congr_decidable _ _ _ _ (fun _ => Classical.propDecidable _))

theorem probability_of_strict_overlap_bound (m : ℕ) (h C : ℝ) (hc : 0 < C)
    (bound : (2 : ℝ)^((2*m).choose 2) * overlapSum m h <
      C * ((2*m).choose m : ℝ) * (single m h : ℝ)^2) :
    ENNReal.ofReal C⁻¹ ≤ prob (2*m) (fun G =>
      ∃ s : Finset (V m), s.card = m ∧ ∀ v, h ≤ (friendliness G s v : ℝ)) := by
  apply probability_of_overlap_bound m h C hc _ bound.le
  by_contra hn
  have z := Nat.eq_zero_of_not_pos hn
  have nonneg : 0 ≤ (2 : ℝ)^((2*m).choose 2) * overlapSum m h := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [z,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at bound
  exact (not_lt_of_ge nonneg) bound

end Green91CutProbability
end

section
open Green91Overlap Green91CutMoments Green91CutProbability

private theorem finite_moment : FiniteMoment := by
  intro m h
  refine ⟨base m,mate m,base_card m,fun k hk => mate_spec hk,?_⟩
  intro C hc hb
  apply probability_of_strict_overlap_bound m h C hc
  let good := fun (G : Graph m) (u : Finset (V m)) => ∀ v, h ≤ (friendliness G u v : ℝ)
  let F : ℕ := (univ.filter fun G : Graph m => good G (base m)).card
  let J := fun k : ℕ => (univ.filter fun G : Graph m => good G (mate m k) ∧ good G (base m)).card
  have f : single m h = F := by
    unfold single joint F
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro G _
    exact and_self_iff
  have j (k : ℕ) : pair m h k = J k := by
    unfold pair joint J
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro G _
    rfl
  change (2 : ℝ)^((2*m).choose 2) * (∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * (J k : ℝ)) <
      C * ((2*m).choose m : ℝ) * (F : ℝ)^2 at hb
  unfold overlapSum
  simpa only [f,j] using hb

end

open Filter

section GaussianSum

/-- One step of the binomial ratio, with the Gaussian weight. -/
private lemma choose_step (m k : ℕ) (hk : m ≤ 2 * k + 1) (hkm : k < m) :
    (m.choose (k + 1) : ℝ) * Real.exp ((2 * ((k + 1 : ℕ) : ℝ) - m) ^ 2 / (2 * (m + 1))) ≤
      (m.choose k : ℝ) * Real.exp ((2 * (k : ℝ) - m) ^ 2 / (2 * (m + 1))) := by
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrec : (m.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (m.choose k : ℝ) * ((m : ℝ) - k) := by
    have h := Nat.choose_succ_right_eq m k
    have h' : ((m.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((m.choose k * (m - k) : ℕ) : ℝ) := by
      rw [h]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkm.le] at h'
    push_cast at h'
    exact h'
  set a : ℝ := 2 * (k : ℝ) + 1 - m with ha
  have ha0 : 0 ≤ a := by
    have : (m : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    rw [ha]; linarith
  have haN : a ≤ (m : ℝ) + 1 := by
    have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
    rw [ha]; linarith
  set x : ℝ := a / ((m : ℝ) + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hN]; exact haN
  have hexp : (2 * ((k + 1 : ℕ) : ℝ) - m) ^ 2 / (2 * ((m : ℝ) + 1)) =
      2 * x + (2 * (k : ℝ) - m) ^ 2 / (2 * ((m : ℝ) + 1)) := by
    rw [hx, ha]; push_cast; field_simp; ring
  -- `(1 - x) * exp (2 x) ≤ 1 + x`
  have hkey : (1 - x) * Real.exp (2 * x) ≤ 1 + x := by
    rcases eq_or_lt_of_le hx1 with h1 | h1
    · rw [h1]; norm_num
    · have hlog := Real.sum_range_le_log_div hx0 h1 1
      have h2 : 2 * x ≤ Real.log ((1 + x) / (1 - x)) := by
        simp only [Finset.sum_range_one] at hlog
        norm_num at hlog
        linarith
      have h3 : Real.exp (2 * x) ≤ (1 + x) / (1 - x) := by
        rw [← Real.exp_log (show 0 < (1 + x) / (1 - x) from div_pos (by linarith) (by linarith))]
        exact Real.exp_le_exp.mpr h2
      rw [le_div_iff₀ (by linarith)] at h3
      linarith
  have hm1 : (m : ℝ) - k = ((m : ℝ) + 1) / 2 * (1 - x) := by
    rw [hx, ha]; field_simp; ring
  have hm2 : (k : ℝ) + 1 = ((m : ℝ) + 1) / 2 * (1 + x) := by
    rw [hx, ha]; field_simp; ring
  rw [hexp, Real.exp_add]
  set E := Real.exp ((2 * (k : ℝ) - m) ^ 2 / (2 * ((m : ℝ) + 1))) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hCk : (0 : ℝ) ≤ (m.choose k : ℝ) := Nat.cast_nonneg _
  have hfin : ((m.choose (k + 1) : ℝ) * (Real.exp (2 * x) * E)) * ((k : ℝ) + 1) ≤
      ((m.choose k : ℝ) * E) * ((k : ℝ) + 1) := by
    calc ((m.choose (k + 1) : ℝ) * (Real.exp (2 * x) * E)) * ((k : ℝ) + 1)
        = ((m.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * (Real.exp (2 * x) * E) := by ring
      _ = ((m.choose k : ℝ) * E * (((m : ℝ) + 1) / 2)) * ((1 - x) * Real.exp (2 * x)) := by
          rw [hrec, hm1]; ring
      _ ≤ ((m.choose k : ℝ) * E * (((m : ℝ) + 1) / 2)) * (1 + x) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = ((m.choose k : ℝ) * E) * ((k : ℝ) + 1) := by rw [hm2]; ring
  exact le_of_mul_le_mul_right hfin hk1

private lemma choose_gauss_upper (m k : ℕ) (hk : m ≤ 2 * k + 1) (hkm : k ≤ m) :
    (m.choose k : ℝ) * Real.exp ((2 * (k : ℝ) - m) ^ 2 / (2 * (m + 1))) ≤
      (m.choose (m / 2) : ℝ) * Real.exp 1 := by
  have hstart : m / 2 ≤ k := by omega
  induction k, hstart using Nat.le_induction with
  | base =>
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    have h1 : (2 * ((m / 2 : ℕ) : ℝ) - m) ^ 2 ≤ 1 := by
      have hle : 2 * (m / 2) ≤ m := by omega
      have hge : m ≤ 2 * (m / 2) + 1 := by omega
      have hle' : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hle
      have hge' : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hge
      nlinarith
    have hN : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith
    rw [div_le_one (by linarith)]
    linarith
  | succ k hk' ih =>
    exact (choose_step m k (by omega) (by omega)).trans (ih (by omega) (by omega))

private lemma choose_gauss (m k : ℕ) (hkm : k ≤ m) :
    (m.choose k : ℝ) * Real.exp ((2 * (k : ℝ) - m) ^ 2 / (2 * (m + 1))) ≤
      (m.choose (m / 2) : ℝ) * Real.exp 1 := by
  by_cases hk : m ≤ 2 * k + 1
  · exact choose_gauss_upper m k hk hkm
  · have h := choose_gauss_upper m (m - k) (by omega) (by omega)
    rw [Nat.choose_symm hkm, Nat.cast_sub hkm] at h
    have e : (2 * ((m : ℝ) - k) - m) ^ 2 = (2 * (k : ℝ) - m) ^ 2 := by ring
    rwa [e] at h

private lemma central_sq_upper (n : ℕ) :
    (n.centralBinom : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
        2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hsq : ((n : ℝ) + 1) ^ 2 * (((n + 1).centralBinom : ℝ) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)) =
        4 * (2 * n + 1) * (2 * n + 3) * ((n.centralBinom : ℝ) ^ 2 * (2 * n + 1)) := by
      calc _ = (((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ)) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
            ring
        _ = _ := by rw [hrec]; push_cast; ring
    have hle : ((n : ℝ) + 1) ^ 2 * (((n + 1).centralBinom : ℝ) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)) ≤
        ((n : ℝ) + 1) ^ 2 * 16 ^ (n + 1) := by
      rw [hsq]
      calc 4 * (2 * (n : ℝ) + 1) * (2 * n + 3) * ((n.centralBinom : ℝ) ^ 2 * (2 * n + 1))
          ≤ 4 * (2 * (n : ℝ) + 1) * (2 * n + 3) * 16 ^ n :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (16 * ((n : ℝ) + 1) ^ 2) * 16 ^ n :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left hle (by positivity)

private lemma central_sq_lower (n : ℕ) (hn : 1 ≤ n) :
    (16 : ℝ) ^ n ≤ (n.centralBinom : ℝ) ^ 2 * (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.centralBinom, Nat.choose]
  | succ n hn ih =>
    have hrec : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
        2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : ((n : ℝ) + 1) * (((n + 1).centralBinom : ℝ) ^ 2 * (4 * ((n + 1 : ℕ) : ℝ))) =
        16 * (2 * n + 1) ^ 2 * (n.centralBinom : ℝ) ^ 2 := by
      calc _ = 4 * (((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ)) ^ 2 := by push_cast; ring
        _ = _ := by rw [hrec]; ring
    have hle : ((n : ℝ) + 1) * 16 ^ (n + 1) ≤
        ((n : ℝ) + 1) * (((n + 1).centralBinom : ℝ) ^ 2 * (4 * ((n + 1 : ℕ) : ℝ))) := by
      rw [hsq]
      calc ((n : ℝ) + 1) * 16 ^ (n + 1) = 16 * ((n : ℝ) + 1) * 16 ^ n := by ring
        _ ≤ 16 * ((n : ℝ) + 1) * ((n.centralBinom : ℝ) ^ 2 * (4 * n)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 16 * (4 * n * (n + 1)) * (n.centralBinom : ℝ) ^ 2 := by ring
        _ ≤ 16 * (2 * n + 1) ^ 2 * (n.centralBinom : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    exact le_of_mul_le_mul_left hle (by positivity)

private lemma middle_sq_upper (m : ℕ) : (m.choose (m / 2) : ℝ) ^ 2 * (m + 1) ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨h, rfl | rfl⟩
  · have e : 2 * h / 2 = h := by omega
    rw [e]
    have := central_sq_upper h
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    rw [pow_mul]
    push_cast
    norm_num
    exact this
  · have e : (2 * h + 1) / 2 = h := by omega
    rw [e]
    have h1 := central_sq_upper (h + 1)
    have hc : (h + 1).centralBinom = 2 * (2 * h + 1).choose h := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have e2 : 2 * (h + 1) = (2 * h + 1) + 1 := by ring
      rw [e2, Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    rw [hc] at h1
    have e4 : (4 : ℝ) ^ (2 * h + 1) = 4 * 16 ^ h := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [e4]
    have e5 : (16 : ℝ) ^ (h + 1) = 16 * 16 ^ h := by rw [pow_succ]; ring
    rw [e5] at h1
    push_cast at h1 ⊢
    nlinarith [sq_nonneg ((2 * h + 1).choose h : ℝ)]

private lemma middle_sq_le (m : ℕ) (hm : 1 ≤ m) :
    (m.choose (m / 2) : ℝ) ^ 2 * Real.sqrt m ≤ 2 * ((2 * m).choose m : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := middle_sq_upper m
  have h2 := central_sq_lower m hm
  rw [Nat.centralBinom_eq_two_mul_choose] at h2
  set B : ℝ := ((2 * m).choose m : ℝ)
  set M : ℝ := (m.choose (m / 2) : ℝ) ^ 2
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hM : 0 ≤ M := sq_nonneg _
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have hs0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have h3 : (4 : ℝ) ^ m ≤ 2 * B * Real.sqrt m := by
    apply le_of_sq_le_sq _ (by positivity)
    calc ((4 : ℝ) ^ m) ^ 2 = 16 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ B ^ 2 * (4 * m) := h2
      _ = (2 * B * Real.sqrt m) ^ 2 := by rw [mul_pow, mul_pow, hs]; ring
  have h4 : M * m ≤ 2 * B * Real.sqrt m := by nlinarith
  have h5 : (M * Real.sqrt m) * Real.sqrt m ≤ (2 * B) * Real.sqrt m := by
    calc (M * Real.sqrt m) * Real.sqrt m = M * Real.sqrt m ^ 2 := by ring
      _ = M * m := by rw [hs]
      _ ≤ _ := h4
  exact le_of_mul_le_mul_right h5 hs0

/-- Two-sided geometric sum around the midpoint. -/
private lemma geom_mid (m : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (f : ℕ → ℝ)
    (hf : ∀ k ≤ m, (m / 2 ≤ k → f k ≤ r ^ (k - m / 2)) ∧ (k < m / 2 → f k ≤ r ^ (m / 2 - 1 - k))) :
    ∑ k ∈ range (m + 1), f k ≤ 2 * (1 - r)⁻¹ := by
  have hsum : ∀ n : ℕ, ∑ j ∈ range n, r ^ j ≤ (1 - r)⁻¹ := fun n =>
    (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ (fun i _ => pow_nonneg hr0.le i)
      |>.trans_eq (tsum_geometric_of_lt_one hr0.le hr1)
  have hsplit : m + 1 = m / 2 + (m + 1 - m / 2) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h1 : ∑ k ∈ range (m / 2), f k ≤ (1 - r)⁻¹ := by
    calc ∑ k ∈ range (m / 2), f k ≤ ∑ k ∈ range (m / 2), r ^ (m / 2 - 1 - k) :=
          Finset.sum_le_sum fun k hk => by
            have := Finset.mem_range.mp hk
            exact (hf k (by omega)).2 this
      _ = ∑ k ∈ range (m / 2), r ^ k := Finset.sum_range_reflect (fun j => r ^ j) (m / 2)
      _ ≤ _ := hsum _
  have h2 : ∑ k ∈ range (m + 1 - m / 2), f (m / 2 + k) ≤ (1 - r)⁻¹ := by
    calc ∑ k ∈ range (m + 1 - m / 2), f (m / 2 + k) ≤ ∑ k ∈ range (m + 1 - m / 2), r ^ k :=
          Finset.sum_le_sum fun k hk => by
            have := Finset.mem_range.mp hk
            have h := (hf (m / 2 + k) (by omega)).1 (by omega)
            rwa [Nat.add_sub_cancel_left] at h
      _ ≤ _ := hsum _
  linarith

private lemma gauss_sum (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m + 1), Real.exp (-(ε * (2 * (k : ℝ) - m) ^ 2 / m)) ≤
      Real.exp 1 * (4 / ε) * Real.sqrt m := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set q := Real.sqrt m with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hm0
  have hqq : q ^ 2 = m := Real.sq_sqrt (by linarith)
  set r : ℝ := Real.exp (-(ε / q)) with hr
  have hd : 0 < ε / q := by positivity
  have hd1 : ε / q ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -(ε / q) < 0 by linarith)
    rwa [Real.exp_zero] at h
  have hpt : ∀ (k j : ℕ), (j : ℝ) ≤ |2 * (k : ℝ) - m| →
      Real.exp (-1) * Real.exp (-(ε * (2 * (k : ℝ) - m) ^ 2 / m)) ≤ r ^ j := by
    intro k j hj
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set S := |2 * (k : ℝ) - m| with hS
    have hS2 : (2 * (k : ℝ) - m) ^ 2 = S ^ 2 := (sq_abs _).symm
    rw [hS2, ← hqq]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hq0 : 0 < q := by linarith
    have e1 : ε * S ^ 2 / q ^ 2 = ε * (S / q) ^ 2 := by field_simp
    have e2 : (j : ℝ) * -(ε / q) = -(ε * (j / q)) := by ring
    rw [e1, e2]
    have h3 : (j : ℝ) / q ≤ S / q := div_le_div_of_nonneg_right hj hq0.le
    have h4 : ε * (S / q) ≤ ε * ((S / q) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (S / q - 1)]) hε.le
    have h5 : ε * (j / q) ≤ ε * (S / q) := mul_le_mul_of_nonneg_left h3 hε.le
    nlinarith
  have hg := geom_mid m r hr0 hr1
    (fun k => Real.exp (-1) * Real.exp (-(ε * (2 * (k : ℝ) - m) ^ 2 / m))) (by
      intro k hk
      constructor
      · intro h
        apply hpt
        rw [Nat.cast_sub h]
        have h1 : m ≤ 2 * (m / 2) + 1 := by omega
        have h2 : 2 * (m / 2) ≤ m := by omega
        have h1' : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have h2' : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast h2
        rcases eq_or_lt_of_le h with h3 | h3
        · rw [← h3, sub_self]; exact abs_nonneg _
        · have h3' : ((m / 2 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h3
          exact le_trans (by linarith) (le_abs_self _)
      · intro h
        apply hpt
        have h1 : (m / 2 - 1 - k) + k + 1 ≤ m / 2 := by omega
        have h2 : 2 * (m / 2) ≤ m := by omega
        have h1' : ((m / 2 - 1 - k : ℕ) : ℝ) + k + 1 ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast h1
        have h2' : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast h2
        have h0 : (0 : ℝ) ≤ ((m / 2 - 1 - k : ℕ) : ℝ) := Nat.cast_nonneg _
        exact le_trans (by linarith) (neg_le_abs _))
  rw [← Finset.mul_sum] at hg
  have hinv : (1 - r)⁻¹ ≤ 2 / ε * q := by
    have h1 : ε / q / 2 ≤ 1 - r := by
      have h2 : r ≤ (1 + ε / q)⁻¹ := by
        rw [hr, Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (ε / q)])
      have h3 : (1 + ε / q)⁻¹ ≤ 1 - ε / q / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      linarith
    calc (1 - r)⁻¹ ≤ (ε / q / 2)⁻¹ := inv_anti₀ (by positivity) h1
      _ = 2 / ε * q := by field_simp
  have hE : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  calc ∑ k ∈ range (m + 1), Real.exp (-(ε * (2 * (k : ℝ) - m) ^ 2 / m))
      = Real.exp 1 * (Real.exp (-1) *
          ∑ k ∈ range (m + 1), Real.exp (-(ε * (2 * (k : ℝ) - m) ^ 2 / m))) := by
        rw [← mul_assoc, hE, one_mul]
    _ ≤ Real.exp 1 * (2 * (2 / ε * q)) :=
        mul_le_mul_of_nonneg_left (hg.trans (by linarith)) (Real.exp_pos _).le
    _ = _ := by ring

/-- The overlap weights beat any correlation `exp (L (2k-m)^2/m)` with `L < 1`. -/
private lemma overlap_gauss_sum (L : ℝ) (hL0 : 0 < L) (hL1 : L < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop,
      ∑ k ∈ range (m + 1), (m.choose k : ℝ) ^ 2 * Real.exp (L * (2 * (k : ℝ) - m) ^ 2 / m) ≤
        A * ((2 * m).choose m : ℝ) := by
  set ε : ℝ := (1 - L) / 2 with hεd
  have hε : 0 < ε := by rw [hεd]; linarith
  have hε1 : ε ≤ 1 := by rw [hεd]; linarith
  refine ⟨Real.exp 1 ^ 2 * (Real.exp 1 * (4 / ε)) * 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Nat.ceil (1 / ε))] with m hm hm2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2' : 1 / ε ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm2)
  have hεm : 1 ≤ ε * m := by
    rw [div_le_iff₀ hε] at hm2'; linarith
  set M : ℝ := (m.choose (m / 2) : ℝ) with hM
  have hterm : ∀ k ∈ range (m + 1),
      (m.choose k : ℝ) ^ 2 * Real.exp (L * (2 * (k : ℝ) - m) ^ 2 / m) ≤
        (M ^ 2 * Real.exp 1 ^ 2) * Real.exp (-(ε * (2 * (k : ℝ) - m) ^ 2 / m)) := by
    intro k hk
    have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
    have h := choose_gauss m k hkm
    set T : ℝ := (2 * (k : ℝ) - m) ^ 2 with hT
    have hT0 : 0 ≤ T := sq_nonneg _
    have hsq : (m.choose k : ℝ) ^ 2 * Real.exp (T / (m + 1)) ≤ M ^ 2 * Real.exp 1 ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) h 2
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at h2
      have e : ((2 : ℕ) : ℝ) * (T / (2 * ((m : ℝ) + 1))) = T / (m + 1) := by
        push_cast; field_simp
      rwa [e] at h2
    have hcoef : L / m + ε / m ≤ 1 / ((m : ℝ) + 1) := by
      rw [← add_div, div_le_div_iff₀ hm0 (by linarith)]
      have : L + ε = 1 - ε := by rw [hεd]; ring
      rw [this]
      nlinarith
    have hexp : L * T / m ≤ T / (m + 1) + -(ε * T / m) := by
      have h3 := mul_le_mul_of_nonneg_left hcoef hT0
      have e1 : T * (L / m + ε / m) = L * T / m + ε * T / m := by ring
      have e2 : T * (1 / ((m : ℝ) + 1)) = T / (m + 1) := by ring
      rw [e1, e2] at h3
      linarith
    calc (m.choose k : ℝ) ^ 2 * Real.exp (L * T / m)
        ≤ (m.choose k : ℝ) ^ 2 * (Real.exp (T / (m + 1)) * Real.exp (-(ε * T / m))) := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (sq_nonneg _)
      _ = ((m.choose k : ℝ) ^ 2 * Real.exp (T / (m + 1))) * Real.exp (-(ε * T / m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
  have hg := gauss_sum ε hε hε1 m hm
  have hmid := middle_sq_le m hm
  calc _ ≤ ∑ k ∈ range (m + 1),
        (M ^ 2 * Real.exp 1 ^ 2) * Real.exp (-(ε * (2 * (k : ℝ) - m) ^ 2 / m)) :=
        Finset.sum_le_sum hterm
    _ = (M ^ 2 * Real.exp 1 ^ 2) *
        ∑ k ∈ range (m + 1), Real.exp (-(ε * (2 * (k : ℝ) - m) ^ 2 / m)) := by
        rw [Finset.mul_sum]
    _ ≤ (M ^ 2 * Real.exp 1 ^ 2) * (Real.exp 1 * (4 / ε) * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (Real.exp 1 ^ 2 * (Real.exp 1 * (4 / ε))) * (M ^ 2 * Real.sqrt m) := by ring
    _ ≤ (Real.exp 1 ^ 2 * (Real.exp 1 * (4 / ε))) * (2 * ((2 * m).choose m : ℝ)) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
    _ = _ := by ring

end GaussianSum

theorem main : H1 → H2 → H3 → OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2.H1 := by
  rintro ⟨K, hK, L, hL0, hL1, hloc⟩ hglob ⟨C, hC, hnear⟩
  obtain ⟨A, hA, hsum⟩ := overlap_gauss_sum L hL0 hL1
  have hD : 0 < K * A + 2 + C + 1 := by positivity
  refine ⟨1 / 100, by norm_num, ENNReal.ofReal (K * A + 2 + C + 1)⁻¹,
    ENNReal.ofReal_pos.mpr (inv_pos.mpr hD), ?_⟩
  filter_upwards [hloc, hglob, hnear, hsum, eventually_ge_atTop 100] with m h1 h2 h3 h4 hm
  obtain ⟨s, t, hs, ht, bound⟩ := finite_moment m ((1 / 100 : ℝ) * Real.sqrt m)
  apply bound _ hD
  dsimp only
  have h3' := h3 s hs
  set F : ℝ := ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
    ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card : ℝ) with hF
  set J : ℕ → ℝ := fun k => ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
    (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G (t k) v : ℝ)) ∧
    (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ))).card : ℝ) with hJ
  set N : ℝ := (2 : ℝ) ^ ((2 * m).choose 2) with hN
  set B : ℝ := ((2 * m).choose m : ℝ) with hB
  have hNpos : 0 < N := by positivity
  have hBpos : 0 < B := by
    rw [hB]; exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  have hF0 : 0 ≤ F := Nat.cast_nonneg _
  have hJ0 : ∀ k, 0 ≤ J k := fun k => Nat.cast_nonneg _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hJle : ∀ k, J k ≤ F := by
    intro k
    rw [hF]
    simp only [hJ]
    exact_mod_cast Finset.card_le_card (fun G hG => by
      simp only [mem_filter, mem_univ, true_and] at hG ⊢
      exact hG.2)
  have hFpos : 0 < F := by
    rcases hF0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at h3'
      simp only [mul_zero, zero_div] at h3'
      have hmem : 0 ∈ (range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k) := by
        simp only [mem_filter, mem_range]
        omega
      have hge := Finset.single_le_sum (f := fun k => (m.choose k : ℝ) ^ 2)
        (fun k _ => sq_nonneg _) hmem
      simp only [Nat.choose_zero_right, Nat.cast_one, one_pow] at hge
      linarith
  -- termwise bound over the whole range of overlaps
  have hterm : ∀ k ∈ range (m + 1), N * ((m.choose k : ℝ) ^ 2 * J k) ≤
      K * F ^ 2 * ((m.choose k : ℝ) ^ 2 * Real.exp (L * (2 * (k : ℝ) - m) ^ 2 / m)) +
        B * F ^ 2 / m +
        (if k < m / 100 ∨ m - m / 100 < k then (m.choose k : ℝ) ^ 2 else 0) * (N * F) := by
    intro k hk
    have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
    obtain ⟨htk, hov⟩ := ht k hkm
    have a1 : 0 ≤ K * F ^ 2 *
        ((m.choose k : ℝ) ^ 2 * Real.exp (L * (2 * (k : ℝ) - m) ^ 2 / m)) := by positivity
    have a2 : 0 ≤ B * F ^ 2 / m := by positivity
    have a3 : 0 ≤ (if k < m / 100 ∨ m - m / 100 < k then (m.choose k : ℝ) ^ 2 else 0) * (N * F) := by
      apply mul_nonneg _ (by positivity)
      split_ifs
      · positivity
      · exact le_rfl
    by_cases hc : 10 * |2 * (k : ℝ) - m| ≤ m
    · have h := h1 s (t k) hs htk (by rw [hov]; exact hc)
      rw [hov] at h
      have h' : N * J k ≤ K * Real.exp (L * (2 * (k : ℝ) - m) ^ 2 / m) * F ^ 2 := h
      have h'' := mul_le_mul_of_nonneg_left h' (sq_nonneg (m.choose k : ℝ))
      calc N * ((m.choose k : ℝ) ^ 2 * J k) = (m.choose k : ℝ) ^ 2 * (N * J k) := by ring
        _ ≤ (m.choose k : ℝ) ^ 2 * (K * Real.exp (L * (2 * (k : ℝ) - m) ^ 2 / m) * F ^ 2) := h''
        _ = K * F ^ 2 *
            ((m.choose k : ℝ) ^ 2 * Real.exp (L * (2 * (k : ℝ) - m) ^ 2 / m)) := by ring
        _ ≤ _ := by linarith
    · by_cases hn : k < m / 100 ∨ m - m / 100 < k
      · rw [if_pos hn]
        have h' := mul_le_mul_of_nonneg_left (hJle k)
          (mul_nonneg hNpos.le (sq_nonneg (m.choose k : ℝ)))
        have e1 : N * (m.choose k : ℝ) ^ 2 * J k = N * ((m.choose k : ℝ) ^ 2 * J k) := by ring
        have e2 : N * (m.choose k : ℝ) ^ 2 * F = (m.choose k : ℝ) ^ 2 * (N * F) := by ring
        rw [e1, e2] at h'
        linarith
      · push Not at hn
        have h := h2 s (t k) hs htk (by rw [hov]; exact not_le.mp hc)
          (by rw [hov]; exact hn.1) (by rw [hov]; exact hn.2)
        rw [hov] at h
        have h' : (m : ℝ) * (N * ((m.choose k : ℝ) ^ 2 * J k)) ≤ B * F ^ 2 := h
        have h'' : N * ((m.choose k : ℝ) ^ 2 * J k) ≤ B * F ^ 2 / m := by
          rw [le_div_iff₀ hm0]; linarith
        linarith
  have hS1 : ∑ k ∈ range (m + 1),
      K * F ^ 2 * ((m.choose k : ℝ) ^ 2 * Real.exp (L * (2 * (k : ℝ) - m) ^ 2 / m)) ≤
      K * A * B * F ^ 2 := by
    rw [← Finset.mul_sum]
    calc _ ≤ K * F ^ 2 * (A * B) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have hS2 : ∑ _k ∈ range (m + 1), B * F ^ 2 / m ≤ 2 * B * F ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hBF : 0 ≤ B * F ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hm0]
    push_cast
    nlinarith
  have hS3 : ∑ k ∈ range (m + 1),
      (if k < m / 100 ∨ m - m / 100 < k then (m.choose k : ℝ) ^ 2 else 0) * (N * F) ≤
      C * B * F ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.sum_filter]
    calc _ ≤ (C * B * F / N) * (N * F) := mul_le_mul_of_nonneg_right h3' (by positivity)
      _ = _ := by field_simp
  have htot : N * ∑ k ∈ range (m + 1), (m.choose k : ℝ) ^ 2 * J k ≤ (K * A + 2 + C) * B * F ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    calc _ ≤ K * A * B * F ^ 2 + 2 * B * F ^ 2 + C * B * F ^ 2 :=
          add_le_add (add_le_add hS1 hS2) hS3
      _ = _ := by ring
  have hpos : 0 < B * F ^ 2 := by positivity
  calc N * ∑ k ∈ range (m + 1), (m.choose k : ℝ) ^ 2 * J k ≤ (K * A + 2 + C) * B * F ^ 2 := htot
    _ < (K * A + 2 + C + 1) * B * F ^ 2 := by nlinarith

end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2
