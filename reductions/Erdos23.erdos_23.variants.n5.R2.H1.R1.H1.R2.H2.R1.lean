import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2
import Mathlib

/-! Replacing the root opposite the two populated adjacent anchors keeps both
anchors. With nine or more exceptional vertices, the replacement exposes an
independent exterior of total degree at most 49. -/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1
open Finset SimpleGraph
open scoped Classical
private theorem two_seen {G : SimpleGraph (Fin 25)} {w : (Fin 5) → (Fin 25)} {x : (Fin 25)} {i j : (Fin 5)}
    (ne : i≠j) (a : G.Adj x (w i)) (b : G.Adj x (w j)) : ¬∃! k, G.Adj x (w k) := by
  rintro ⟨k,_,hk⟩
  exact ne ((hk i a).trans (hk j b).symm)

private theorem exterior_sees_both (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (v : (Fin 5) → (Fin 25)) (cyc : (∀ i : Fin 5, G.Adj (v i) (v (i+1)))) (dom : (∀ x : Fin 25, ∃ i, G.Adj x (v i))) (anchors : (∀ x : Fin 25, (∃! i, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 1)))
    (x : (Fin 25)) (n0 : ¬ G.Adj x (v 0)) (n1 : ¬ G.Adj x (v 1)) :
    G.Adj x (v 2) ∧ G.Adj x (v 4) := by
  classical
  let h : (Fin 5) → Bool := fun i => decide (G.Adj x (v i))
  have independent (i : (Fin 5)) : ¬(h i=true ∧ h (i+1)=true) := by
    rintro ⟨a,b⟩
    exact tri _ (is3Clique_triple_iff.mpr ⟨of_decide_eq_true a,of_decide_eq_true b,cyc i⟩)
  have n0' : h 0 = false := by simp [h,n0]
  have n1' : h 1 = false := by simp [h,n1]
  have nh : ¬∃! i, h i=true := by
    intro hh
    have uniq : ∃! i, G.Adj x (v i) := by simpa [h] using hh
    exact (anchors x uniq).elim n0 n1
  have someH : ∃ i, h i=true := by simpa [h] using dom x
  have many : ∃ i j, i≠j ∧ h i=true ∧ h j=true := by
    obtain ⟨i,hi⟩ := someH
    by_contra absent
    apply nh
    refine ⟨i,hi,fun j hj => ?_⟩
    by_contra ne
    exact absent ⟨j,i,ne,hj,hi⟩
  have masks : ∀ f : (Fin 5) → Bool, f 0=false → f 1=false → (∃ i, f i=true) →
      (∃ i j, i≠j ∧ f i=true ∧ f j=true) → (∀ i, ¬(f i=true ∧ f (i+1)=true)) → f 2=true ∧ f 4=true := by decide +kernel
  simpa [h] using masks h n0' n1' someH many independent

/-- A dominating pentagon whose sole-neighbor vertices are anchored at two
adjacent roots can be replaced, within that same family, by one with at most
eight such vertices, unless some cut already loses at most 25 edges. -/
theorem adjacent_anchor_reduction (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (v : (Fin 5) → (Fin 25)) (cyc : (∀ i : Fin 5, G.Adj (v i) (v (i+1)))) (dom : (∀ x : Fin 25, ∃ i, G.Adj x (v i))) (anchors : (∀ x : Fin 25, (∃! i, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 1))) :
    (∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then 1 else 0) ≤ (50:ℕ)) ∨ ∃ z : (Fin 25), let w := (![v 0,v 1,v 2,z,v 4] : Fin 5 → Fin 25)
      (∀ i : Fin 5, G.Adj (w i) (w (i+1))) ∧ (∀ x : Fin 25, ∃ i, G.Adj x (w i)) ∧ (∀ x : Fin 25, (∃! i, G.Adj x (w i)) → G.Adj x (w 0) ∨ G.Adj x (w 1)) ∧ ((univ.filter fun x : Fin 25 => ∃! i, G.Adj x (w i))).card ≤ 8 := by
  classical
  let U : Finset (Fin 25) := univ.filter fun x => ¬G.Adj (v 0) x ∧ ¬G.Adj (v 1) x
  have inU (x : (Fin 25)) : x ∈ U ↔ ¬G.Adj (v 0) x ∧ ¬G.Adj (v 1) x := by simp [U]
  have a01 : G.Adj (v 0) (v 1) := cyc 0
  have a12 : G.Adj (v 1) (v 2) := cyc 1
  have a23 : G.Adj (v 2) (v 3) := cyc 2
  have a34 : G.Adj (v 3) (v 4) := cyc 3
  have a40 : G.Adj (v 4) (v 0) := cyc 4
  have no03 : ¬G.Adj (v 0) (v 3) :=
    fun a => tri _ (is3Clique_triple_iff.mpr ⟨a,a40.symm,a34⟩)
  have no13 : ¬G.Adj (v 1) (v 3) :=
    fun a => tri _ (is3Clique_triple_iff.mpr ⟨a12,a,a23⟩)
  have nu : U.Nonempty := ⟨v 3,(inU _).2 ⟨no03,no13⟩⟩
  obtain ⟨z,zu,zmax⟩ := U.exists_max_image (fun x => G.degree x) nu
  have uz := (inU z).1 zu
  have saw (x : (Fin 25)) (hx : x∈U) : G.Adj x (v 2) ∧ G.Adj x (v 4) :=
    exterior_sees_both G tri v cyc dom anchors x (fun a => ((inU _).1 hx).1 a.symm)
      (fun a => ((inU _).1 hx).2 a.symm)
  let w := (![v 0,v 1,v 2,z,v 4] : Fin 5 → Fin 25)
  have newC : (∀ i : Fin 5, G.Adj (w i) (w (i+1))) := by
    intro i; fin_cases i
    · exact a01
    · exact a12
    · exact (saw z zu).1.symm
    · exact (saw z zu).2
    · exact a40
  have outside (x : (Fin 25)) (hx : x∉U) : G.Adj x (w 0) ∨ G.Adj x (w 1) := by
    change G.Adj x (v 0) ∨ G.Adj x (v 1)
    by_contra! h
    exact hx ((inU x).2 ⟨fun a => h.1 a.symm,fun a => h.2 a.symm⟩)
  have newD : (∀ x : Fin 25, ∃ i, G.Adj x (w i)) := by
    intro x
    by_cases hx : x∈U
    · exact ⟨2,(saw x hx).1⟩
    · exact (outside x hx).elim (fun a => ⟨0,a⟩) (fun a => ⟨1,a⟩)
  have newA : (∀ x : Fin 25, (∃! i, G.Adj x (w i)) → G.Adj x (w 0) ∨ G.Adj x (w 1)) := by
    intro x hx
    apply outside
    intro xu
    exact two_seen (w:=w) (i:=2) (j:=4) (by decide) (saw x xu).1 (saw x xu).2 hx
  by_cases few : ((univ.filter fun x : Fin 25 => ∃! i, G.Adj x (w i))).card ≤ 8
  · exact Or.inr ⟨z,newC,newD,newA,few⟩
  left
  let X := (univ.filter fun x : Fin 25 => ∃! i, G.Adj x (w i))
  let N := G.neighborFinset z
  have ex (x : (Fin 25)) : x∈X ↔ ∃! j, G.Adj x (w j) := by simp [X]
  have nb (x : (Fin 25)) : x∈N ↔ G.Adj z x := by simp [N]
  have disXU : Disjoint X U := Finset.disjoint_left.mpr fun {x} hx hu =>
    two_seen (w:=w) (i:=2) (j:=4) (by decide) (saw x hu).1 (saw x hu).2 ((ex _).1 hx)
  have disXN : Disjoint X N := by
    apply Finset.disjoint_left.mpr
    intro x hx hn
    have u := (ex _).1 hx
    obtain h0|h1 := newA x u
    · exact two_seen (w:=w) (i:=0) (j:=3) (by decide) h0 ((nb _).1 hn).symm u
    · exact two_seen (w:=w) (i:=1) (j:=3) (by decide) h1 ((nb _).1 hn).symm u
  have disUN : Disjoint U N := Finset.disjoint_left.mpr fun {x} hu hn =>
    tri _ (is3Clique_triple_iff.mpr ⟨(nb _).1 hn,(saw z zu).1,(saw x hu).1⟩)
  have x0 : v 0 ∉ X := fun h => two_seen (w:=w) (i:=1) (j:=4) (by decide) a01 a40.symm ((ex _).1 h)
  have x1 : v 1 ∉ X := fun h => two_seen (w:=w) (i:=0) (j:=2) (by decide) a01.symm a12 ((ex _).1 h)
  have u0 : v 0 ∉ U := fun h => ((inU _).1 h).2 a01.symm
  have u1 : v 1 ∉ U := fun h => ((inU _).1 h).1 a01
  have n0 : v 0 ∉ N := fun h => uz.1 ((nb _).1 h).symm
  have n1 : v 1 ∉ N := fun h => uz.2 ((nb _).1 h).symm
  have disAll : Disjoint (X ∪ U ∪ N) {v 0,v 1} := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    rcases Finset.mem_insert.mp hp with rfl|h1
    · simpa [x0,u0,n0] using hx
    · rw [Finset.mem_singleton.mp h1] at hx
      simpa [x1,u1,n1] using hx
  have count := card_le_univ (X ∪ U ∪ N ∪ {v 0,v 1})
  rw [Finset.card_union_of_disjoint disAll, Finset.card_union_of_disjoint (disjoint_union_left.mpr ⟨disXN,disUN⟩),
    Finset.card_union_of_disjoint disXU, Finset.card_pair a01.ne] at count
  have ncard : N.card=G.degree z := G.card_neighborFinset_eq_degree z
  have sum14 : U.card + G.degree z ≤ 14 := by
    change ¬X.card ≤ 8 at few
    simp only [Fintype.card_fin] at count
    omega
  have product49 : U.card*G.degree z ≤ 49 := by
    zify at sum14 ⊢
    nlinarith [sq_nonneg ((U.card:ℤ) - (G.degree z:ℤ)),
      mul_nonneg (sub_nonneg.mpr sum14) (show 0≤14+(U.card:ℤ)+(G.degree z:ℤ) by positivity)]
  apply OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2.small_exterior G tri (v 0) (v 1) a01
  change (∑ x ∈ U, ∑ j, if G.Adj x j then 1 else 0) ≤ (51 : ℕ)
  have deg (x : (Fin 25)) : (∑ j,if G.Adj x j then 1 else 0)=G.degree x := by
    simp [← G.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.sum_boole]
  simp_rw [deg]
  calc
    _ ≤ U.card * G.degree z := by simpa using U.sum_le_card_nsmul (fun x : (Fin 25) => G.degree x) (G.degree z) zmax
    _ ≤ 51 := by omega


/-- Cut for a two-anchor dominating pentagon reduced to at most eight exceptions. -/
def H1 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let S := ∑ i,d i
    200 ≤ S → S ≤ 242 →
    (∀ i, 2*(∑ j,w i j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    (∀ p q, G.Adj p q → ¬∃ g : Fin 25 → Fin 5,
      ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    ∀ v : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (v i) (v (i+1))) → (∀ x : Fin 25, ∃ i, G.Adj x (v i)) →
    (∀ x : Fin 25, (∃! i, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 1)) → (univ.filter fun x : Fin 25 => ∃! i, G.Adj x (v i)).card ≤ 8 →
    (∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then 1 else 0) ≤ (50:ℕ))

/-- Residual case in which every dominating pentagon has sole-neighbor vertices
outside each chosen pair of consecutive roots. -/
def H2 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let S := ∑ i,d i
    200 ≤ S → S ≤ 242 →
    (∀ i, 2*(∑ j,w i j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    (∀ p q, G.Adj p q → ¬∃ g : Fin 25 → Fin 5,
      ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    (¬ ∃ u : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (u i) (u (i+1))) ∧ (∀ x : Fin 25, ∃ i, G.Adj x (u i)) ∧ (∀ x : Fin 25, (∃! i, G.Adj x (u i)) → G.Adj x (u 0) ∨ G.Adj x (u 1))) →
    ∀ v : Fin 5 → Fin 25, (∀ i, G.Adj (v i) (v (i+1))) →
    (∀ x, ∃ i, G.Adj x (v i)) →
    let X := univ.filter (fun x => ∃! i, G.Adj x (v i))
    (∃ p ∈ X, ∃ q ∈ X, G.Adj p q ∧ ∃ r ∈ X, r≠p ∧ r≠q) →
    ∃ f : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ f i=f j then 1 else 0) ≤ (50:ℕ)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2.H2 := by
  classical
  intro two_anchors other G tri w d S low high rooted induced deleted v cyc dom X adjacent
  by_cases has : ∃ u : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (u i) (u (i+1))) ∧ (∀ x : Fin 25, ∃ i, G.Adj x (u i)) ∧ (∀ x : Fin 25, (∃! i, G.Adj x (u i)) → G.Adj x (u 0) ∨ G.Adj x (u 1))
  · obtain ⟨u,cu,du,au⟩ := has
    rcases adjacent_anchor_reduction G tri u cu du au with result|⟨z,cz,dz,az,small⟩
    · exact result
    · exact two_anchors G tri low high rooted induced deleted _ cz dz az small
  · exact other G tri low high rooted induced deleted has v cyc dom adjacent

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1
