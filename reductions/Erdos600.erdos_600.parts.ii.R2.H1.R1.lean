import OMAReductions.R_Erdos600_erdos_600_parts_ii_R2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
Delete the triangles incident to an edge of triangle multiplicity two.
Each such edge accounts for itself and at most four other edges. The
surviving subgraph has exactly one triangle per edge. This provides a
finite stability bound for the first two thresholds in Erdős Problem 600.
Source: https://www.erdosproblems.com/600.
-/
namespace OMA.R_Erdos600_erdos_600_parts_ii_R2_H1_R1
open Finset Filter Erdos600 SimpleGraph
open scoped Classical Topology

variable {V : Type} [Fintype V]

private noncomputable def sides (G : SimpleGraph V) (t : Finset V) :=
  G.edgeFinset.filter (fun e => e.toFinset ⊆ t)

private noncomputable def shared (G : SimpleGraph V) :=
  G.edgeFinset.filter (fun e => 2 ≤ (G.trianglesContaining e).card)

private def clean (G : SimpleGraph V) (t : Finset V) :=
  ∀ d ∈ sides G t, d ∉ shared G

private noncomputable def kept (G : SimpleGraph V) :=
  G.edgeFinset.filter (fun e => ∃ t ∈ G.trianglesContaining e, clean G t)

private theorem unpack {G : SimpleGraph V} {e : Sym2 V} {t : Finset V} :
    t ∈ G.trianglesContaining e ↔ G.IsNClique 3 t ∧ e.toFinset ⊆ t := by
  simp only [trianglesContaining,mem_filter,mem_cliqueFinset_iff]

private theorem side_bound {G : SimpleGraph V} {t : Finset V} (h : G.IsNClique 3 t) :
    (sides G t).card ≤ 3 := by
  have bound : (sides G t).card ≤ (t.powersetCard 2).card := by
    apply card_le_card_of_injOn (fun e : Sym2 V => e.toFinset)
    · intro e he
      obtain ⟨edge,sub⟩ := mem_filter.mp he
      exact mem_powersetCard.mpr ⟨sub,Sym2.card_toFinset_of_not_isDiag e
        (G.not_isDiag_of_mem_edgeFinset edge)⟩
    · intro e _ f _ equality
      change e.toFinset = f.toFinset at equality
      apply Sym2.ext
      intro v
      simpa only [← Sym2.mem_toFinset] using (show v∈e.toFinset ↔ v∈f.toFinset by rw [equality])
  simpa [card_powersetCard,h.card_eq] using bound

private theorem union_bound {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (k : ℕ) (h : ∀ v ∈ s, (f v).card ≤ k) : (s.biUnion f).card ≤ s.card*k := by
  calc
    _ ≤ ∑ v ∈ s, (f v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ s, k := sum_le_sum h
    _ = _ := by simp

private theorem loss_bound (G : SimpleGraph V)
    (cover : ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).Nonempty)
    (cap : ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).card≤2) :
    G.edgeFinset.card ≤ (kept G).card + 5*(shared G).card := by
  let near (d : Sym2 V) := (G.trianglesContaining d).biUnion (fun t => (sides G t).erase d)
  have localBound (d : Sym2 V) (hd : d∈shared G) : (near d).card≤4 := by
    have de := (mem_filter.mp hd).1
    have per (t : Finset V) (ht : t∈G.trianglesContaining d) : ((sides G t).erase d).card≤2 := by
      obtain ⟨cl,sub⟩ := unpack.mp ht
      have side : d∈sides G t := mem_filter.mpr ⟨de,sub⟩
      rw [card_erase_of_mem side]
      have := side_bound cl
      omega
    exact (union_bound _ _ 2 per).trans (by have := cap d de; omega)
  have inclusion : G.edgeFinset \ kept G ⊆ shared G ∪ (shared G).biUnion near := by
    intro e he
    obtain ⟨edge,gone⟩ := mem_sdiff.mp he
    obtain ⟨t,ht⟩ := cover e edge
    have dirty : ¬ clean G t := fun good => gone (mem_filter.mpr ⟨edge,t,ht,good⟩)
    unfold clean at dirty
    push Not at dirty
    obtain ⟨d,ds,hd⟩ := dirty
    by_cases eq : e=d
    · exact mem_union_left _ (eq ▸ hd)
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨d,hd,mem_biUnion.mpr ⟨t,?_,mem_erase.mpr ⟨eq,?_⟩⟩⟩
      · exact unpack.mpr ⟨(unpack.mp ht).1,(mem_filter.mp ds).2⟩
      · exact mem_filter.mpr ⟨edge,(unpack.mp ht).2⟩
  have upper := (card_le_card inclusion).trans (card_union_le _ _)
  have total := union_bound (shared G) near 4 localBound
  have count := card_le_card_sdiff_add_card (s:=G.edgeFinset) (t:=kept G)
  omega

/-- Delete at most five edges per shared edge and retain one triangle at
every edge of the resulting spanning subgraph. -/
theorem extract_graph (G : SimpleGraph V)
    (cover : ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).Nonempty)
    (cap : ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).card≤2) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ e ∈ H.edgeFinset, (H.trianglesContaining e).card=1) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card + 5*(shared G).card := by
  obtain ⟨H,hH⟩ : ∃ H : SimpleGraph V, H=fromEdgeSet (↑(kept G) : Set (Sym2 V)) := ⟨_,rfl⟩
  have edgeH (e : Sym2 V) : e ∈ H.edgeFinset ↔ e ∈ kept G := by
    rw [mem_edgeFinset,hH,edgeSet_fromEdgeSet]
    constructor
    · exact fun he => he.1
    · exact fun he => ⟨he,G.not_isDiag_of_mem_edgeFinset (mem_filter.mp he).1⟩
  have sub : H≤G := by
    apply edgeSet_subset_edgeSet.mp
    intro e he
    exact mem_edgeFinset.mp (mem_filter.mp ((edgeH e).mp (mem_edgeFinset.mpr he))).1
  have eqset : H.edgeFinset = kept G := Finset.ext edgeH
  refine ⟨H,sub,?_,by rw [eqset]; exact loss_bound G cover cap⟩
  intro e he
  obtain ⟨ge,t,ht,good⟩ := mem_filter.mp ((edgeH e).mp he)
  obtain ⟨cl,esub⟩ := unpack.mp ht
  have tH : H.IsNClique 3 t := by
    refine ⟨?_,cl.card_eq⟩
    intro u hu v hv ne
    have old := cl.isClique hu hv ne
    have inc : s(u,v).toFinset ⊆ t := by simpa [Sym2.toFinset_mk_eq] using
      (show ({u,v} : Finset V) ⊆ t from Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
    apply (H.mem_edgeSet).mp
    apply mem_edgeFinset.mp
    apply (edgeH _).mpr
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr old),t,unpack.mpr ⟨cl,inc⟩,good⟩
  have positive := Finset.card_pos.mpr (show (H.trianglesContaining e).Nonempty from
    ⟨t,unpack.mpr ⟨tH,esub⟩⟩)
  have original : (G.trianglesContaining e).card<2 := by
    by_contra! two
    exact good e (mem_filter.mpr ⟨ge,esub⟩) (mem_filter.mpr ⟨ge,two⟩)
  have included : H.trianglesContaining e ⊆ G.trianglesContaining e := by
    intro u hu
    obtain ⟨hU,inside⟩ := unpack.mp hu
    exact unpack.mpr ⟨hU.mono sub,inside⟩
  have := card_le_card included
  omega

private theorem threshold_good (n r : ℕ) : Erdos600Prop n (eFunction n r) r := by
  refine Nat.sInf_mem (s:={k : ℕ | Erdos600Prop n k r}) ?_
  refine ⟨Fintype.card (Sym2 (Fin n))+1,?_⟩
  intro G high _
  have le := Finset.card_le_univ G.edgeFinset
  omega

private theorem threshold_pos (n r : ℕ) : 0<eFunction n r := by
  by_contra! hz
  have spec := threshold_good n r (⊥ : SimpleGraph (Fin n)) (by simp; omega)
    (by intro e he; simp at he)
  simp at spec

private theorem threshold_mono (n : ℕ) : eFunction n 2 ≤ eFunction n 3 := by
  apply Nat.sInf_le
  intro G high cov
  obtain ⟨e,he,num⟩ := threshold_good n 3 G high cov
  exact ⟨e,he,by omega⟩

private theorem below_two {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ e∈G.edgeFinset,(G.trianglesContaining e).card=1) : G.edgeFinset.card<eFunction n 2 := by
  by_contra! above
  obtain ⟨e,he,ht⟩ := threshold_good n 2 G above (fun e he => Finset.card_pos.mp (by rw [h e he]; decide))
  rw [h e he] at ht
  omega

private theorem extremal_two (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.edgeFinset.card+1=eFunction n 2 ∧
      ∀ e∈G.edgeFinset, (G.trianglesContaining e).card=1 := by
  have pos := threshold_pos n 2
  have bad : ¬ Erdos600Prop n (eFunction n 2-1) 2 := by
    intro yes
    have low : eFunction n 2 ≤ eFunction n 2-1 := Nat.sInf_le yes
    omega
  unfold Erdos600Prop at bad
  push Not at bad
  obtain ⟨G,high,cover,cap⟩ := bad
  have h (e : Sym2 (Fin n)) (he : e ∈ G.edgeFinset) : (G.trianglesContaining e).card=1 := by
    have pos' := Finset.card_pos.mpr (cover e he)
    have low' := cap e he
    omega
  exact ⟨G,by have := below_two G h; omega,h⟩

/-- The finite extraction implies an exact extremal identity after charging
five edges for each edge in two triangles. The maximum is attained by a
graph whose edges all lie in exactly one triangle. -/
theorem penalized_maximum (n : ℕ) :
    IsGreatest {z : ℤ | ∃ G : SimpleGraph (Fin n),
      (∀ e∈G.edgeFinset,(G.trianglesContaining e).Nonempty) ∧
      (∀ e∈G.edgeFinset,(G.trianglesContaining e).card≤2) ∧
      z = (G.edgeFinset.card : ℤ)-5*(shared G).card} ((eFunction n 2 : ℤ)-1) := by
  constructor
  · obtain ⟨G,count,one⟩ := extremal_two n
    have no : shared G=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨edge,two⟩ := mem_filter.mp he
      rw [one e edge] at two
      omega
    refine ⟨G,fun e he => card_pos.mp (by rw [one e he]; decide),fun e he => (one e he).le.trans (by decide),?_⟩
    rw [no,Finset.card_empty]
    omega
  · rintro z ⟨G,cov,cap,rfl⟩
    obtain ⟨H,_,one,bound⟩ := extract_graph G cov cap
    have := below_two H one
    omega

/-- Uniform finite deletion bound. -/
def H1 : Prop := ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
  (∀ e∈G.edgeFinset,(G.trianglesContaining e).Nonempty) →
  (∀ e∈G.edgeFinset,(G.trianglesContaining e).card≤2) →
  ∃ H : SimpleGraph (Fin n), H≤G ∧
    (∀ e∈H.edgeFinset,(H.trianglesContaining e).card=1) ∧
    G.edgeFinset.card ≤ H.edgeFinset.card+5*(G.edgeFinset.filter (fun e => 2≤(G.trianglesContaining e).card)).card

theorem H1_holds : H1 := fun _ G cov cap => extract_graph G cov cap

/-- Near-extremizers at the upper threshold may be chosen with few doubled edges.
The allowed deficit and number of doubled edges are both relative to e(n,2). -/
def H2 : Prop := ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
  (∀ e∈G.edgeFinset,(G.trianglesContaining e).Nonempty) ∧
  (∀ e∈G.edgeFinset,(G.trianglesContaining e).card≤2) ∧
  (eFunction n 3 : ℝ) ≤ G.edgeFinset.card+1+δ*(eFunction n 2 : ℝ) ∧
  ((G.edgeFinset.filter (fun e => 2≤(G.trianglesContaining e).card)).card : ℝ) ≤ δ*(eFunction n 2 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos600_erdos_600_parts_ii_R2.H1 := by
  intro extraction stability
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [stability (ε/7) (by positivity)] with n witness
  obtain ⟨G,cov,cap,fill,sparse⟩ := witness
  obtain ⟨H,_,one,bound⟩ := extraction n G cov cap
  have smaller := below_two H one
  have hH : (H.edgeFinset.card : ℝ)+1 ≤ eFunction n 2 := by exact_mod_cast smaller
  have cost : (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card +
      5*((G.edgeFinset.filter (fun e => 2≤(G.trianglesContaining e).card)).card : ℝ) := by exact_mod_cast bound
  have ht : 0<(eFunction n 2 : ℝ) := by exact_mod_cast threshold_pos n 2
  have mono : (eFunction n 2 : ℝ) ≤ eFunction n 3 := by exact_mod_cast threshold_mono n
  have low : (1:ℝ) ≤ eFunction n 3 / (eFunction n 2 : ℝ) := (le_div_iff₀ ht).mpr (by simpa using mono)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr low)]
  apply (sub_lt_iff_lt_add).mpr
  apply (div_lt_iff₀ ht).mpr
  nlinarith [mul_pos he ht]

/-- Conversely, ratio convergence supplies the stated near-extremizers:
take a graph attaining the lower extremal threshold. It has no shared edge. -/
theorem stability_necessary (limit : OMA.R_Erdos600_erdos_600_parts_ii_R2.H1) : H2 := by
  intro δ hd
  have close := Metric.tendsto_nhds.mp limit δ hd
  filter_upwards [close] with n hn
  obtain ⟨G,cnt,one⟩ := extremal_two n
  have zero : (G.edgeFinset.filter (fun e => 2≤(G.trianglesContaining e).card))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨edge,two⟩ := mem_filter.mp he
    rw [one e edge] at two
    omega
  have ht : 0<(eFunction n 2 : ℝ) := by exact_mod_cast threshold_pos n 2
  have plus : (G.edgeFinset.card : ℝ)+1 = eFunction n 2 := by exact_mod_cast cnt
  change dist ((eFunction n 3 : ℝ)/eFunction n 2) 1 < δ at hn
  rw [Real.dist_eq,abs_lt] at hn
  have raised : (eFunction n 3 : ℝ)/eFunction n 2 < δ+1 := by linarith [hn.2]
  have bound := (div_lt_iff₀ ht).mp raised
  refine ⟨G,fun e he => card_pos.mp (by rw [one e he]; decide),fun e he => (one e he).le.trans (by decide),?_,?_⟩
  · rw [plus]
    linarith
  · rw [zero,Finset.card_empty]
    simp only [Nat.cast_zero]
    exact mul_nonneg hd.le ht.le

end OMA.R_Erdos600_erdos_600_parts_ii_R2_H1_R1
