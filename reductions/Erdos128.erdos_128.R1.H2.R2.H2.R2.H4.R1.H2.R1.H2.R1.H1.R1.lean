import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1
private lemma edge_count_insert_isolated {V : Type} (G : SimpleGraph V) (R : Set V)
    (u : V) (hu : ∀ x ∈ R, ¬ G.Adj u x) :
    (G.induce (insert u R)).edgeSet.ncard = (G.induce R).edgeSet.ncard := by
  let f := (G.induceHomOfLE (Set.subset_insert u R)).toEmbedding
  have hmap : (G.induce R).map f = G.induce (insert u R) := by
    ext x y
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact hab
    · intro hxy
      have hadj : G.Adj x.val y.val := hxy
      have hx : x.val ∈ R := by
        rcases Set.mem_insert_iff.mp x.property with hx | hx
        · rcases Set.mem_insert_iff.mp y.property with hy | hy
          · rw [hx, hy] at hadj
            exact (G.irrefl hadj).elim
          · rw [hx] at hadj
            exact (hu _ hy hadj).elim
        · exact hx
      have hy : y.val ∈ R := by
        rcases Set.mem_insert_iff.mp y.property with hy | hy
        · rw [hy] at hadj
          exact (hu _ hx hadj.symm).elim
        · exact hy
      exact ⟨⟨x.val, hx⟩, ⟨y.val, hy⟩, hadj, rfl, rfl⟩
  rw [← hmap, SimpleGraph.edgeSet_map,
    Set.ncard_image_of_injective _ f.sym2Map.injective]


/-- The residual set meets the edge budget, but adding one root still leaves it too small. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v w : V) (A B D : Set V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x : V => (N x).ncard
    let C := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 23 ≤ n → ¬ G.Colorable 4 →
    53 * n ^ 2 < 500 * e → 10000 * e < 1147 * n ^ 2 →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 1000 * I.ncard < 355 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * C (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∀ x, d w ≤ d x) → 250 * d w < 57 * n →
    (∀ y, G.Adj w y → 2 * (d w + d y) ≤ n ∧ 500 * d y < 139 * n) →
    G.Adj u v → d u ≤ d v → n < 2 * (d u + d v) →
    2395 * n < 10000 * d u → 10000 * d u < 2596 * n →
    n < 4 * d v → 10000 * d v < 2632 * n → 10000 * (d u + d v) < 5191 * n →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1744 * n ^ 2 < 100000 * C R → 100000 * C R < 2146 * n ^ 2 →
    ¬ (G.induce R).Colorable 2 → (G.induce R).Colorable 3 →
    G.IsIndepSet A → G.IsIndepSet B → G.IsIndepSet D →
    Disjoint A B → Disjoint A D → Disjoint B D → A ∪ B ∪ D = R →
    D.ncard ≤ B.ncard → B.ncard ≤ A.ncard → 1000 * A.ncard < 332 * n →
    (∀ x y z, ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      2 * (N x ∪ N y ∪ N z).ncard < n) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    R.ncard + d u + d v = n →
    (∀ t x y, (t = u ∨ t = v) → ¬ G.Adj t x → ¬ G.Adj t y → ¬ G.Adj x y →
      2 * (d t + ((N x ∪ N y) \ N t).ncard) < n) →
    n ^ 2 < 50 * C (N u ∪ N v) →
    50 * C R ≤ n ^ 2 → 2 * (R.ncard + 1) + 1 < n → 108 ≤ n →
    (∀ S, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * C S) → False

/-- The residual set already exceeds the edge budget. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v w : V) (A B D : Set V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x : V => (N x).ncard
    let C := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 23 ≤ n → ¬ G.Colorable 4 →
    53 * n ^ 2 < 500 * e → 10000 * e < 1147 * n ^ 2 →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 1000 * I.ncard < 355 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * C (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∀ x, d w ≤ d x) → 250 * d w < 57 * n →
    (∀ y, G.Adj w y → 2 * (d w + d y) ≤ n ∧ 500 * d y < 139 * n) →
    G.Adj u v → d u ≤ d v → n < 2 * (d u + d v) →
    2395 * n < 10000 * d u → 10000 * d u < 2596 * n →
    n < 4 * d v → 10000 * d v < 2632 * n → 10000 * (d u + d v) < 5191 * n →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1744 * n ^ 2 < 100000 * C R → 100000 * C R < 2146 * n ^ 2 →
    ¬ (G.induce R).Colorable 2 → (G.induce R).Colorable 3 →
    G.IsIndepSet A → G.IsIndepSet B → G.IsIndepSet D →
    Disjoint A B → Disjoint A D → Disjoint B D → A ∪ B ∪ D = R →
    D.ncard ≤ B.ncard → B.ncard ≤ A.ncard → 1000 * A.ncard < 332 * n →
    (∀ x y z, ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      2 * (N x ∪ N y ∪ N z).ncard < n) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    R.ncard + d u + d v = n →
    (∀ t x y, (t = u ∨ t = v) → ¬ G.Adj t x → ¬ G.Adj t y → ¬ G.Adj x y →
      2 * (d t + ((N x ∪ N y) \ N t).ncard) < n) →
    n ^ 2 < 50 * C (N u ∪ N v) →
    n ^ 2 < 50 * C R →
    (∀ S, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * C S) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1.H1 := by
  classical
  intro low high V _ G
  dsimp only
  intro hTF hn hnot4 _ heLo heHi hMoment2 hAlpha hCycle5 _ hDensity hMoment3 hCompl
    hMin hEdgeCap hHeavy hTriple hCycle4
  obtain ⟨w, hwmin, hwdeg, hwcap⟩ := hMin
  obtain ⟨u, v, huv, hduv, hhalf, huLo, huHi, hvLo, hvHi, hmax, hRLo, hRHi, hRnot2, hR3,
    A, B, D, hAi, hBi, hDi, hAB, hAD, hBD, hcover, hDB, hBA, hAHi⟩ := hHeavy
  let n := Fintype.card V
  let N := G.neighborSet
  let R : Set V := Set.univ \ (N u ∪ N v)
  let C := fun S : Set V => (G.induce S).edgeSet.ncard
  change 1744 * n ^ 2 < 100000 * C R at hRLo
  change 100000 * C R < 2146 * n ^ 2 at hRHi
  have huvDisj : Disjoint (N u) (N v) := by
    rw [Set.disjoint_left]
    intro x hux hvx
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF v) huv.symm hvx
      (G.ne_of_adj hux) hux
  have hUnion : (N u ∪ N v).ncard = (N u).ncard + (N v).ncard :=
    Set.ncard_union_eq huvDisj
  have hRcard : R.ncard + (N u).ncard + (N v).ncard = n := by
    have hc := Set.ncard_compl_add_ncard (N u ∪ N v)
    have hR : R = (N u ∪ N v)ᶜ := by ext x; simp [R]
    rw [hR, Nat.add_assoc, ← hUnion]
    simpa only [Nat.card_eq_fintype_card] using hc
  have hOutside (t x y : V) (_ : t = u ∨ t = v) (htx : ¬ G.Adj t x)
      (hty : ¬ G.Adj t y) (hxy : ¬ G.Adj x y) :
      2 * ((N t).ncard + ((N x ∪ N y) \ N t).ncard) < n := by
    have heq : (N t ∪ N x ∪ N y).ncard =
        (N t).ncard + ((N x ∪ N y) \ N t).ncard := by
      rw [Set.union_assoc, Set.union_comm (N t), ← Set.sdiff_union_self,
        Set.ncard_union_eq Set.disjoint_sdiff_left, Nat.add_comm]
    rw [← heq]
    exact hTriple t x y htx hty hxy
  by_contra! hNoCut
  have hHeavyCut : n ^ 2 < 50 * C (N u ∪ N v) :=
    hNoCut (N u ∪ N v) (by
      rw [hUnion]
      exact Nat.le_trans (Nat.le_of_lt hhalf) (Nat.le_succ _))
  have hUVCap : 10000 * ((N u).ncard + (N v).ncard) < 5191 * n :=
    hEdgeCap u v huv
  by_cases hSparse : 50 * C R ≤ n ^ 2
  · have huR : u ∉ R := fun hu => hu.2 (Or.inr huv.symm)
    have hC : C (insert u R) = C R :=
      edge_count_insert_isolated G R u (fun x hx hux => hx.2 (Or.inl hux))
    have hSmall : 2 * (R.ncard + 1) + 1 < n := by
      by_contra! hsize
      have hbad := hNoCut (insert u R) (by rwa [Set.ncard_insert_of_notMem huR])
      change n ^ 2 < 50 * C (insert u R) at hbad
      rw [hC] at hbad
      omega
    have hnLarge : 108 ≤ n := by
      change 10000 * (N u).ncard < 2596 * n at huHi
      change 10000 * (N v).ncard < 2632 * n at hvHi
      omega
    exact low V G u v w A B D hTF hn hnot4 heLo heHi hMoment2 hAlpha hCycle5
      hDensity hMoment3 hCompl hwmin hwdeg hwcap huv hduv hhalf huLo huHi hvLo hvHi
      hUVCap hmax hRLo hRHi hRnot2 hR3 hAi hBi hDi hAB hAD hBD hcover hDB hBA
      hAHi hTriple hCycle4 hRcard hOutside hHeavyCut hSparse hSmall hnLarge hNoCut
  · exact high V G u v w A B D hTF hn hnot4 heLo heHi hMoment2 hAlpha hCycle5
      hDensity hMoment3 hCompl hwmin hwdeg hwcap huv hduv hhalf huLo huHi hvLo hvHi
      hUVCap hmax hRLo hRHi hRnot2 hR3 hAi hBi hDi hAB hAD hBD hcover hDB hBA
      hAHi hTriple hCycle4 hRcard hOutside hHeavyCut (Nat.lt_of_not_ge hSparse) hNoCut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1

