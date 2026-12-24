import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1
import Mathlib

-- Credit: @circinus-tm
-- Tuza amplification. The first step is a packing of copies with
-- no accidental triangles away from a clique of universal vertices.
-- The second asks for an eventual additive error of order n^(3/2)
-- only on graphs with at least sqrt(n) universal vertices.
-- The transfer below turns these into the exact inequality.

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R3

open SimpleGraph TuzaConjecture Finset

/-- A purely geometric construction, independent of both extremal numbers.
Use nine slope coordinates lifted by their squared norm. -/
def H1 : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (F : SimpleGraph U),
    ∃ C : ℕ, ∀ B : ℕ, 2 ≤ B →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
        (I : Type) (_ : Fintype I) (f : I → U → V) (a : Fin (B^8) → V),
        Function.Injective a ∧
        (∀ i v, a i ≠ v → G.Adj (a i) v) ∧
        Fintype.card V ≤ C * B^11 ∧ B^20 ≤ Fintype.card I ∧
        (∀ i, Function.Injective (f i)) ∧
        (∀ i x y, F.Adj x y → G.Adj (f i x) (f i y)) ∧
        (∀ i j x y s t, x ≠ y → f i x = f j s → f i y = f j t → i = j) ∧
        ∀ t : Finset V, G.IsNClique 3 t →
          (∃ i u, F.IsNClique 3 u ∧ u.image (f i) = t) ∨
          ∃ j v, a j ∈ t ∧ v ∈ t ∧ a j ≠ v

/-- A power saving in the additive error on graphs with a universal clique.
The subtraction and exponents are natural numbers. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ) (a : Fin t → V),
    N ≤ Fintype.card V → Fintype.card V ≤ t^2 →
    Function.Injective a → (∀ i v, a i ≠ v → G.Adj (a i) v) →
    (triangleCoverNumber G - 2*trianglePackingNumber G)^2 ≤ Fintype.card V ^ 3

variable {U V I : Type} {d B m : ℕ}

private theorem induced_cover [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (F : SimpleGraph U) [DecidableRel F.Adj] (G : SimpleGraph V)
    (f : U → V) (h : ∀ x y, F.Adj x y → G.Adj (f x) (f y))
    (C : Finset (Sym2 V)) (hC : IsTriangleCover G (C : Set (Sym2 V))) :
    triangleCoverNumber F ≤ (F.edgeFinset.filter fun e => e.map f ∈ C).card := by
  let c := F.edgeFinset.filter fun e => e.map f ∈ C
  have hc : IsTriangleCover F (c : Set (Sym2 U)) := by
    refine ⟨fun _ he => mem_edgeFinset.mp (mem_filter.mp he).1, ?_⟩
    intro t ht
    obtain ⟨a,b,c₀,hab,hac,hbc,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
    have hg : G.IsNClique 3 {f a,f b,f c₀} :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨h _ _ hab,h _ _ hac,h _ _ hbc⟩
    obtain ⟨e,he,hin⟩ := hC.2 _ hg
    induction e using Sym2.ind with
    | _ v w =>
      have hv : v ∈ ({a,b,c₀} : Finset U).image f := by
        simpa using hin v (by simp)
      have hw : w ∈ ({a,b,c₀} : Finset U).image f := by
        simpa using hin w (by simp)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      have hxy : x ≠ y := fun hxy => (show G.Adj (f x) (f y) from hC.1 he).ne (by rw [hxy])
      refine ⟨s(x,y), mem_filter.mpr ⟨mem_edgeFinset.mpr (ht.1 hx hy hxy),he⟩, ?_⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  exact Nat.sInf_le ⟨c,hc,Set.ncard_coe_finset c⟩

private theorem sym_inj (f : U → V) (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a using Sym2.ind with
  | _ x y =>
    induction b using Sym2.ind with
    | _ z w => simpa [Sym2.eq_iff,hf.eq_iff] using h

/-- Covering the host graph costs at least the sum of the cover numbers of
its copies if distinct copies share at most one vertex. -/
theorem cover_transfer [Fintype U] [Fintype V] [Fintype I] (F : SimpleGraph U)
    (G : SimpleGraph V) (f : I → U → V)
    (hf : ∀ i, Function.Injective (f i))
    (h : ∀ i x y, F.Adj x y → G.Adj (f i x) (f i y))
    (hd : ∀ i j x y a b, x ≠ y → f i x = f j a → f i y = f j b → i = j) :
    Fintype.card I * triangleCoverNumber F ≤ triangleCoverNumber G := by
  classical
  have all : IsTriangleCover G G.edgeSet := by
    refine ⟨fun _ h => h, ?_⟩
    intro t ht
    obtain ⟨a,b,c,hab,_,_,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact ⟨s(a,b),hab,by simp [Sym2.mem_iff]⟩
  have hn : {n | ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = n}.Nonempty :=
    ⟨_,G.edgeSet,all,rfl⟩
  obtain ⟨Z,hZ,hz⟩ := Nat.sInf_mem hn
  let C := (Set.toFinite Z).toFinset
  have hC : IsTriangleCover G (C : Set (Sym2 V)) := by simpa [C] using hZ
  let A (i : I) := F.edgeFinset.filter fun e => e.map (f i) ∈ C
  let B (i : I) := (A i).image (Sym2.map (f i))
  have hB (i) : triangleCoverNumber F ≤ (B i).card := by
    unfold B
    rw [card_image_of_injective _ (sym_inj _ (hf i))]
    exact induced_cover F G _ (h i) C hC
  have dis : (Set.univ : Set I).PairwiseDisjoint B := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hleft hright
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hleft
    obtain ⟨b,_,he⟩ := mem_image.mp hright
    induction a using Sym2.ind with
    | _ x y =>
      have hxyE : s(x,y) ∈ F.edgeFinset := (mem_filter.mp ha).1
      have hxy := (show F.Adj x y by simpa using hxyE).ne
      induction b using Sym2.ind with
      | _ u v =>
        rcases Sym2.eq_iff.mp he.symm with ⟨hx,hy⟩|⟨hx,hy⟩ <;>
          exact hij (hd _ _ _ _ _ _ hxy hx hy)
  have hc : univ.biUnion B ⊆ C := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp ha).2
  calc
    _ = ∑ _i : I, triangleCoverNumber F := by simp
    _ ≤ ∑ i : I, (B i).card := Finset.sum_le_sum (fun i _ => hB i)
    _ = (univ.biUnion B).card := (Finset.card_biUnion (by simpa using dis)).symm
    _ ≤ C.card := Finset.card_le_card hc
    _ = Z.ncard := (Set.ncard_eq_toFinset_card _).symm
    _ = triangleCoverNumber G := hz

private theorem packing_le [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V))
    (hT : IsTrianglePacking G (T : Set (Finset V))) :
    T.card ≤ trianglePackingNumber G := by
  apply le_csSup
  · refine ⟨Fintype.card (Finset V), ?_⟩
    rintro a ⟨S, _, rfl⟩
    simpa using Set.ncard_le_card S
  · exact ⟨T, hT, Set.ncard_coe_finset T⟩

private theorem shared [Fintype V] (G : SimpleGraph V) (T : Set (Finset V))
    (hT : IsTrianglePacking G T) {t u : Finset V} (ht : t ∈ T) (hu : u ∈ T)
    {x y : V} (hx : x ∈ t) (hy : y ∈ t) (hx' : x ∈ u) (hy' : y ∈ u)
    (hne : x ≠ y) : t = u := by
  by_contra hn
  exact hne ((Set.ncard_le_one_iff_subsingleton.mp (hT.2 t ht u hu hn))
    ⟨hx,hx'⟩ ⟨hy,hy'⟩)

/-- If every triangle outside the copies uses one of m designated vertices,
at most m·|V| of the packed triangles need to be counted separately. -/
theorem packing_transfer [Fintype U] [Fintype V] [Fintype I] [DecidableEq V]
    (F : SimpleGraph U) (G : SimpleGraph V)
    (f : I → U → V) (hf : ∀ i, Function.Injective (f i)) (a : Fin m → V)
    (ht : ∀ t : Finset V, G.IsNClique 3 t →
      (∃ i u, F.IsNClique 3 u ∧ u.image (f i) = t) ∨ ∃ j v, a j ∈ t ∧ v ∈ t ∧ a j ≠ v) :
    trianglePackingNumber G ≤ Fintype.card I * trianglePackingNumber F + m*Fintype.card V := by
  classical
  apply csSup_le
  · exact ⟨_,∅,by simp [IsTrianglePacking],rfl⟩
  rintro _ ⟨T,hT,rfl⟩
  let C (i : I) := univ.filter (fun u : Finset U => F.IsNClique 3 u ∧ u.image (f i) ∈ T)
  let A (i : I) := (C i).image (Finset.image (f i))
  let B (p : Fin m × V) := univ.filter (fun t : Finset V =>
    t ∈ T ∧ a p.1 ∈ t ∧ p.2 ∈ t ∧ a p.1 ≠ p.2)
  have hA (i) : (A i).card ≤ trianglePackingNumber F := by
    apply card_image_le.trans
    apply packing_le
    refine ⟨fun _ h => (mem_filter.mp h).2.1, ?_⟩
    intro t h u hu hn
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro x hx y hy
    by_contra hxy
    exact hn (Finset.image_injective (hf i)
      (shared G T hT (mem_filter.mp h).2.2 (mem_filter.mp hu).2.2
        (mem_image_of_mem _ hx.1) (mem_image_of_mem _ hy.1)
        (mem_image_of_mem _ hx.2) (mem_image_of_mem _ hy.2) (fun h => hxy (hf i h))))
  have hB (p) : (B p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t h u hu
    obtain ⟨ht,hx,hy,hxy⟩ := (mem_filter.mp h).2
    obtain ⟨hu,hx',hy',_⟩ := (mem_filter.mp hu).2
    exact shared G T hT ht hu hx hy hx' hy' hxy
  have hsub : (Set.toFinite T).toFinset ⊆ univ.biUnion A ∪ univ.biUnion B := by
    intro t h
    have h' : t ∈ T := by simpa using h
    rcases ht t (hT.1 t h') with ⟨i,u,hu,rfl⟩ | ⟨j,v,hj,hv,hne⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
        ⟨u,mem_filter.mpr ⟨mem_univ _,hu,h'⟩,rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(j,v),mem_univ _,
        mem_filter.mpr ⟨mem_univ _,h',hj,hv,hne⟩⟩)
  rw [Set.ncard_eq_toFinset_card]
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact card_biUnion_le.trans ((sum_le_sum (fun i _ => hA i)).trans (by simp))
  · exact card_biUnion_le.trans ((sum_le_sum (fun p _ => hB p)).trans (by simp))

/-- Raw size estimates. The packing error from adjoining the universal
vertices is absorbed into the multiplicity of the affine copies. -/
private theorem escape {n M C t a b x y : ℕ} (hd : 1 ≤ d)
    (hB : 2*C+2 ≤ B) (hn : n ≤ C*B^(d+2))
    (hM : B^(2*d+2) ≤ M) (ht : t ≤ B^(d-1))
    (hτ : M*a ≤ x) (hν : y ≤ M*b + t*n)
    (hbad : 2*b < a) :
    n+2 ≤ B^(d+3) ∧ B^(2*d+1) ≤ x-2*y := by
  have h1 : n+2 ≤ B^(d+3) := by
    rw [show d+3=d+2+1 by omega, pow_succ, Nat.mul_comm]
    have hp : 1 ≤ B^(d+2) := Nat.one_le_pow _ _ (by omega)
    have hh := Nat.mul_le_mul_right (B^(d+2)) (show C+2 ≤ B by omega)
    rw [add_mul] at hh
    omega
  have h2 : t*n ≤ C*B^(2*d+1) := by
    apply (Nat.mul_le_mul ht hn).trans
    rw [← mul_assoc, mul_comm _ C, mul_assoc, ← pow_add,show d-1+(d+2)=2*d+1 by omega]
  have h3 : 2*(t*n)+B^(2*d+1) ≤ M := by
    apply le_trans _ hM
    rw [show 2*d+2 = 2*d+1+1 by omega, pow_succ B (2*d+1), mul_comm _ B]
    have hh := Nat.mul_le_mul_right (B^(2*d+1)) (show 2*C+1 ≤ B by omega)
    rw [add_mul,one_mul,mul_assoc 2] at hh
    omega
  have h4 := Nat.mul_le_mul_left M (show 2*b+1 ≤ a from hbad)
  rw [mul_add,mul_one,mul_left_comm] at h4
  exact ⟨h1, by omega⟩

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R1.H2 := by
  classical
  rintro copies ⟨N, approx⟩ U _ F _
  by_contra! hbad
  obtain ⟨C, hC⟩ := copies U F
  let B := 2*C+2+N
  have hb : 1 < B := by unfold B; omega
  obtain ⟨V,instV,decV,G,I,instI,f,a,ha,hu,hn,hi,hf,hmap,hd,ht⟩ := hC B hb
  have cov := cover_transfer F G f hf hmap hd
  have pack := packing_transfer F G f hf a ht
  have he := escape (d:=9) (B:=B) (by decide)
    (show 2*C+2 ≤ B by unfold B; omega) hn hi (le_refl (B^8)) cov pack hbad
  have hn' : Fintype.card V ≤ B^12 := by
    exact (Nat.le_add_right _ _).trans he.1
  have hN : N ≤ Fintype.card V := by
    have hc := Fintype.card_le_of_injective a ha
    rw [Fintype.card_fin] at hc
    exact le_trans (by unfold B; omega : N ≤ B)
      ((Nat.le_self_pow (by decide : 8 ≠ 0) B).trans hc)
  have ht' : Fintype.card V ≤ (B^8)^2 := by
    rw [← pow_mul]
    exact hn'.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have gap := ((Nat.pow_le_pow_left he.2 2).trans
    (approx V G _ a hN ht' ha hu)).trans (Nat.pow_le_pow_left hn' 3)
  rw [← pow_mul,← pow_mul] at gap
  exact (not_lt_of_ge gap) (pow_lt_pow_right₀ hb (by decide))

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R3
