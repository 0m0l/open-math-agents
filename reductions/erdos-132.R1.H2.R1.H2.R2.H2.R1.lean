import OMAReductions.R_erdos_132_R1_H2_R1_H2_R2

/-!
# Rare distances and triangles with a circumcenter in the point set

Source: https://www.erdosproblems.com/132
Credit: @i-qedaudit

For n sites, let r count distances realized by one to n unordered pairs, and
let Q count triples of sites with their circumcenter also a site. Double
counting gives 2r + Q ≥ n-1. Thus fewer than k rare distances requires at
least n+1-2k such triples. For each center p and distance d let g(p,d) be
the number of other sites on its circle. A distance with more than n
unordered pairs must have total excess ∑p (g(p,d)-2)₊ at least two.
Let B collect radii with that property. In the remaining problem either
4|B|+2k ≥ n+1, or every pin has large total excess and all but two pins
have excess at least (n+2-4k)/4 on B alone. The common radius set and the
exceptional-center bound are both explicit. The two geometric cases remain open.
-/

namespace OMA.R_erdos_132_R1_H2_R1_H2_R2_H2_R1

open Finset OMA.S_erdos_132
open scoped Classical InnerProductSpace

theorem pin_row (A : Finset (EuclideanSpace ℝ (Fin 2))) (p) (hp : p ∈ A) :
    (∑ d ∈ A.offDiag.image (fun z => dist z.1 z.2),
      ((A.erase p).filter (fun q => dist p q = d)).card) = A.card - 1 := by
  classical
  rw [sum_card_fiberwise_eq_card_filter]
  rw [filter_true_of_mem, card_erase_of_mem hp]
  intro q hq
  obtain ⟨ne, hqA⟩ := mem_erase.mp hq
  exact mem_image.mpr ⟨(p,q), mem_offDiag.mpr ⟨hp,hqA,Ne.symm ne⟩,rfl⟩

theorem pin_fiber (A : Finset (EuclideanSpace ℝ (Fin 2))) (p) (hp : p ∈ A) (d : ℝ) :
    (((A.offDiag.filter (fun z => dist z.1 z.2 = d)).filter (fun z => z.1 = p)).card) =
      ((A.erase p).filter (fun q => dist p q = d)).card := by
  classical
  have hf : ((A.offDiag.filter (fun z => dist z.1 z.2 = d)).filter (fun z => z.1 = p)) =
      (((A.erase p).filter (fun q => dist p q = d)).image (fun q => (p,q))) := by
    ext ⟨u,v⟩
    simp only [mem_filter,mem_offDiag,mem_image,mem_erase,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_,hv,hn⟩,hd⟩,rfl⟩
      exact ⟨v,⟨⟨Ne.symm hn,hv⟩,hd⟩,rfl,rfl⟩
    · rintro ⟨q,⟨⟨hn,hq⟩,hd⟩,rfl,rfl⟩
      exact ⟨⟨⟨hp,hq,Ne.symm hn⟩,hd⟩,rfl⟩
  rw [hf, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

theorem pin_column (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) :
    (∑ p ∈ A, ((A.erase p).filter (fun q => dist p q = d)).card) =
      (A.offDiag.filter (fun z => dist z.1 z.2 = d)).card := by
  classical
  calc
    _ = ∑ p ∈ A, ((A.offDiag.filter (fun z => dist z.1 z.2 = d)).filter (fun z => z.1 = p)).card :=
      sum_congr rfl fun p hp => (pin_fiber A p hp d).symm
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
      exact fun z hz => (mem_offDiag.mp (mem_filter.mp hz).1).1

theorem count_above_two {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ≤ 2*s.card + ∑ i ∈ s, (f i - 2) := by
  calc
    _ ≤ ∑ i ∈ s, (2 + (f i - 2)) := sum_le_sum fun i _ => by omega
    _ = _ := by simp [sum_add_distrib,Nat.mul_comm]

theorem excess_le_choose_three (n : ℕ) : n-2 ≤ n.choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have hpos : 0 < n.choose 2 := Nat.choose_pos h
      rw [show 3 = 2+1 by rfl, Nat.choose_succ_succ']
      change n + 1 - 2 ≤ n.choose 2 + n.choose 3
      omega
    · omega

/-- A frequent distance needs at least two incidences beyond the first two
neighbors at its centers. The bound also controls all pinned rows separately. -/
theorem incidence_counts {X C : Type*} [DecidableEq C] (V : Finset X) (D R : Finset C)
    (g : X → C → ℕ)
    (row : ∀ p ∈ V, (∑ d ∈ D, g p d) = V.card-1)
    (heavy : ∀ d ∈ D, d ∉ R → 2*(V.card+1) ≤ ∑ p ∈ V, g p d) :
    let E := fun d => ∑ p ∈ V, (g p d - 2)
    let B := D.filter (fun d => 2 ≤ E d)
    let T := ∑ d ∈ D, E d
    D.card ≤ R.card+B.card ∧ 2*B.card ≤ T ∧
    (∀ p ∈ V, V.card-1 ≤ 2*R.card + 2*B.card + ∑ d ∈ D, (g p d - 2)) ∧
    V.card-1 ≤ 2*R.card+T := by
  classical
  let E := fun d => ∑ p ∈ V, (g p d - 2)
  let B := D.filter (fun d => 2 ≤ E d)
  let T := ∑ d ∈ D, E d
  change D.card ≤ R.card+B.card ∧ 2*B.card ≤ T ∧ _ ∧ V.card-1 ≤ 2*R.card+T
  have cover : D ⊆ R ∪ B := by
    intro d hd
    by_cases hr : d ∈ R
    · exact mem_union_left _ hr
    · have lower := heavy d hd hr
      have upper := count_above_two V (fun p => g p d)
      exact mem_union_right _ (mem_filter.mpr ⟨hd,by dsimp [E]; omega⟩)
  have size := (card_le_card cover).trans (card_union_le R B)
  have cost : 2*B.card ≤ T := by
    calc
      _ = ∑ _d ∈ B, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ d ∈ B, E d := sum_le_sum fun d hd => (mem_filter.mp hd).2
      _ ≤ ∑ d ∈ D, E d := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have pins (p : X) (hp : p ∈ V) :
      V.card-1 ≤ 2*R.card + 2*B.card + ∑ d ∈ D, (g p d - 2) := by
    have ub := count_above_two D (g p)
    rw [row p hp] at ub
    omega
  refine ⟨size,cost,pins,?_⟩
  by_cases large : V.card ≤ T
  · omega
  · have zero : ∃ p ∈ V, ∑ d ∈ D, (g p d - 2) = 0 := by
      by_contra! h
      have many : V.card ≤ T := calc
        V.card = ∑ _p ∈ V, 1 := by simp
        _ ≤ ∑ p ∈ V, ∑ d ∈ D, (g p d - 2) := sum_le_sum fun p hp => by have := h p hp; omega
        _ = T := Finset.sum_comm
      exact large many
    obtain ⟨p,hp,hz⟩ := zero
    have := pins p hp
    omega

/-- The binomial sum counts actual unordered triples of neighbors with a
common distance to the pin. Each triple is counted at its unique radius. -/
theorem pin_triples (A : Finset (EuclideanSpace ℝ (Fin 2))) (p) (hp : p ∈ A) :
    (∑ d ∈ A.offDiag.image (fun z => dist z.1 z.2),
      (((A.erase p).filter (fun q => dist p q = d)).card).choose 3) =
    (((A.erase p).powersetCard 3).filter
      (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card := by
  classical
  let D := A.offDiag.image (fun z => dist z.1 z.2)
  let F := fun d : ℝ => ((A.erase p).filter (fun q => dist p q = d)).powersetCard 3
  have hs (d : ℝ) {S} (h : S ∈ F d) :
      S ⊆ (A.erase p).filter (fun q => dist p q = d) ∧ S.card = 3 :=
    mem_powersetCard.mp h
  have disj : (D : Set ℝ).PairwiseDisjoint F := by
    intro d _ e _ hde
    apply Finset.disjoint_left.mpr
    intro S h1 h2
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < S.card by rw [(hs _ h1).2]; decide)
    exact hde (((mem_filter.mp ((hs _ h1).1 hq)).2.symm).trans
      (mem_filter.mp ((hs _ h2).1 hq)).2)
  have union : D.biUnion F = (((A.erase p).powersetCard 3).filter
      (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)) := by
    ext S
    constructor
    · intro h
      obtain ⟨d,_,hS⟩ := mem_biUnion.mp h
      have hsub := (hs d hS).1
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨fun q hq => (mem_filter.mp (hsub hq)).1,(hs d hS).2⟩,
        d, fun q hq => (mem_filter.mp (hsub hq)).2⟩
    · intro h
      obtain ⟨hset,d,hd⟩ := mem_filter.mp h
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hset
      obtain ⟨q,hq⟩ := card_pos.mp (show 0 < S.card by rw [hcard]; decide)
      obtain ⟨hne,hqA⟩ := mem_erase.mp (hsub hq)
      exact mem_biUnion.mpr ⟨d,mem_image.mpr ⟨(p,q),
        mem_offDiag.mpr ⟨hp,hqA,Ne.symm hne⟩,hd q hq⟩,
        mem_powersetCard.mpr ⟨fun y hy => mem_filter.mpr ⟨hsub hy,hd y hy⟩,hcard⟩⟩
  rw [← union,card_biUnion disj]
  simp [F,D,card_powersetCard]

/-- A radius counted by the incidence bound either has four neighbors about
one pin, or three neighbors about each of two distinct pins. -/
theorem two_witnesses {X : Type*} (V : Finset X) (f : X → ℕ) :
    (2 ≤ ∑ p ∈ V, (f p-2)) ↔
      (∃ p ∈ V, 4 ≤ f p) ∨
      ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ 3 ≤ f p ∧ 3 ≤ f q := by
  classical
  constructor
  · intro h
    by_cases hf : ∃ p ∈ V, 4 ≤ f p
    · exact Or.inl hf
    · right
      push Not at hf
      have ec : (∑ p ∈ V, (f p-2)) = (V.filter (fun p => 3 ≤ f p)).card := by
        rw [Finset.card_filter]
        refine sum_congr rfl fun p hp => ?_
        have hi := hf p hp
        split <;> omega
      obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp (show 1 < (V.filter (fun p => 3 ≤ f p)).card by omega)
      exact ⟨p,(mem_filter.mp hp).1,q,(mem_filter.mp hq).1,hne,(mem_filter.mp hp).2,(mem_filter.mp hq).2⟩
  · rintro (⟨p,hp,hf⟩ | ⟨p,hp,q,hq,ne,hf,hg⟩)
    · have one := single_le_sum (f := fun x => f x-2) (fun x _ => Nat.zero_le _) hp
      omega
    · have sub : ({p,q} : Finset X) ⊆ V := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp
        · exact hq
      have le := sum_le_sum_of_subset_of_nonneg (f := fun x => f x-2) sub
        (fun x _ _ => Nat.zero_le _)
      simp [ne] at le
      omega

/-- All radii outside B can jointly contribute at most one extra neighbor
per radius across the entire configuration. If there are at most 3n/4
distance values, at most two pins spend more than n/4 of this budget. -/
theorem outside_budget {X C : Type*} [DecidableEq C] (V : Finset X) (D : Finset C)
    (g : X → C → ℕ) (few : 4*D.card ≤ 3*V.card) :
    let E := fun d => ∑ p ∈ V, (g p d - 2)
    let B := D.filter (fun d => 2 ≤ E d)
    let W := fun p => ∑ d ∈ D \ B, (g p d - 2)
    (∑ p ∈ V, W p) ≤ (D \ B).card ∧
    ∃ Z ⊆ V, Z.card ≤ 2 ∧ ∀ p ∈ V, p ∉ Z → 4*W p ≤ V.card := by
  classical
  let E := fun d => ∑ p ∈ V, (g p d - 2)
  let B := D.filter (fun d => 2 ≤ E d)
  let W := fun p => ∑ d ∈ D \ B, (g p d - 2)
  let Z := V.filter (fun p => V.card < 4*W p)
  have bound : (∑ p ∈ V, W p) ≤ (D \ B).card := calc
    _ = ∑ d ∈ D \ B, E d := sum_comm
    _ ≤ ∑ _d ∈ D \ B, 1 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨inD,outB⟩ := mem_sdiff.mp hd
      have lt : ¬ 2 ≤ E d := fun h => outB (mem_filter.mpr ⟨inD,h⟩)
      omega
    _ = _ := by simp
  refine ⟨bound,Z,filter_subset _ _,?_,?_⟩
  · have charge : Z.card*(V.card+1) ≤ 4*D.card := calc
      _ = ∑ _p ∈ Z, (V.card+1) := by simp
      _ ≤ ∑ p ∈ Z, 4*W p := sum_le_sum fun p hp => by have := (mem_filter.mp hp).2; omega
      _ = 4*(∑ p ∈ Z, W p) := (mul_sum ..).symm
      _ ≤ 4*(∑ p ∈ V, W p) := Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega))
      _ ≤ 4*D.card := Nat.mul_le_mul_left _ (bound.trans (card_le_card sdiff_subset))
    by_contra! many
    have lower := Nat.mul_le_mul_right (V.card+1) (show 3 ≤ Z.card by omega)
    omega
  · intro p hp h
    exact le_of_not_gt (fun bad => h (mem_filter.mpr ⟨hp,bad⟩))

/-- Three distinct sites on a circle determine its center uniquely in the
plane. The affine span of their triangle is the whole plane. -/
theorem centered_triple_unique (S : Finset (EuclideanSpace ℝ (Fin 2))) (hc : 3 ≤ S.card)
    (p q : EuclideanSpace ℝ (Fin 2)) (r t : ℝ)
    (hp : ∀ x ∈ S, dist x p = r) (hq : ∀ x ∈ S, dist x q = t) : p = q := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hc
  have cs : EuclideanGeometry.Cospherical (S : Set _) := ⟨p,r,hp⟩
  let T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
    ⟨![x,y,z],cs.affineIndependent_of_mem_of_ne hx hy hz hxy hxz hyz⟩
  have span := T.span_eq_top (finrank_euclideanSpace_fin)
  have center (w) (s : ℝ) (h : ∀ a ∈ S, dist a w = s) : w = T.circumcenter := by
    refine T.eq_circumcenter_of_dist_eq (by rw [span]; trivial) (r := s) ?_
    intro i
    fin_cases i <;> first | exact h x hx | exact h y hy | exact h z hz
  exact (center p r hp).trans (center q t hq).symm

/-- The anchored sum counts exactly the triples in A whose common circle
has a center among the other sites. Distinct centers cannot count one triple. -/
theorem distinct_centered_triples (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    (∑ p ∈ A, (((A.erase p).powersetCard 3).filter
      (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card) =
    ((A.powersetCard 3).filter (fun S => ∃ p ∈ A, p ∉ S ∧
      ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card := by
  classical
  let F := fun p => ((A.erase p).powersetCard 3).filter
    (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)
  have disj : (A : Set _).PairwiseDisjoint F := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro S ha hb
    obtain ⟨hS,r,hr⟩ := mem_filter.mp ha
    obtain ⟨_,t,ht⟩ := mem_filter.mp hb
    exact hpq (centered_triple_unique S (by rw [(mem_powersetCard.mp hS).2])
      p q r t (fun x hx => (dist_comm _ _).trans (hr x hx))
      (fun x hx => (dist_comm _ _).trans (ht x hx)))
  change (∑ p ∈ A, (F p).card) = _
  rw [← card_biUnion disj]
  apply congrArg Finset.card
  ext S
  constructor
  · intro h
    obtain ⟨p,hp,hS⟩ := mem_biUnion.mp h
    obtain ⟨hsize,rad⟩ := mem_filter.mp hS
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hsize
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans (erase_subset _ _),size⟩,
      p,hp,fun h => (mem_erase.mp (sub h)).1 rfl,rad⟩
  · intro h
    obtain ⟨ss,p,hp,notmem,rad⟩ := mem_filter.mp h
    obtain ⟨sub,size⟩ := mem_powersetCard.mp ss
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨fun x hx => mem_erase.mpr ⟨fun e => notmem (e ▸ hx),sub hx⟩,size⟩,rad⟩⟩

/-- Quantitative necessary incidence conditions for few rare distances. Here
`Q p` counts unordered triangles centered at p, and `B` contains the radii
with at least two incidences above circle degree two. -/
theorem planar_counts (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    let D := A.offDiag.image (fun z => dist z.1 z.2)
    let g := fun (p : EuclideanSpace ℝ (Fin 2)) (d : ℝ) =>
      ((A.erase p).filter (fun q => dist p q = d)).card
    let E := fun d => ∑ p ∈ A, (g p d - 2)
    let B := D.filter (fun d => 2 ≤ E d)
    let U := fun p => ∑ d ∈ D, (g p d - 2)
    let Q := fun p => (((A.erase p).powersetCard 3).filter
      (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card
    D.card ≤ (rareDistances A).card + B.card ∧
    2*B.card ≤ ∑ d ∈ D, E d ∧
    (∀ p ∈ A, A.card-1 ≤ 2*(rareDistances A).card + 2*B.card + U p) ∧
    A.card-1 ≤ 2*(rareDistances A).card + ∑ d ∈ D, E d ∧
    (∀ p ∈ A, U p ≤ Q p) ∧
    A.card-1 ≤ 2*(rareDistances A).card + ∑ p ∈ A, Q p := by
  classical
  let D := A.offDiag.image (fun z => dist z.1 z.2)
  let g := fun (p : EuclideanSpace ℝ (Fin 2)) (d : ℝ) =>
    ((A.erase p).filter (fun q => dist p q = d)).card
  let E := fun d => ∑ p ∈ A, (g p d - 2)
  let B := D.filter (fun d => 2 ≤ E d)
  let U := fun p => ∑ d ∈ D, (g p d - 2)
  let Q := fun p => (((A.erase p).powersetCard 3).filter
    (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card
  have heavy (d : ℝ) (hd : d ∈ D) (hr : d ∉ rareDistances A) :
      2*(A.card+1) ≤ ∑ p ∈ A, g p d := by
    rw [show (∑ p ∈ A, g p d) = _ from pin_column A d]
    have pos := OMA.R_erdos_132_R1.multiplicity_pos hd
    have many : A.card < pairMultiplicity A d := by
      by_contra! le
      exact hr (mem_filter.mpr ⟨hd,pos,le⟩)
    unfold pairMultiplicity at many
    omega
  have hcounts := incidence_counts A D (rareDistances A) g (pin_row A) heavy
  obtain ⟨hd,hb,hpins,ht⟩ := hcounts
  have qu (p) (hp : p ∈ A) : U p ≤ Q p := by
    calc
      _ ≤ ∑ d ∈ D, (g p d).choose 3 := sum_le_sum fun d _ => excess_le_choose_three _
      _ = _ := pin_triples A p hp
  have total : (∑ d ∈ D, E d) ≤ ∑ p ∈ A, Q p := calc
    _ = ∑ p ∈ A, U p := sum_comm
    _ ≤ _ := sum_le_sum qu
  exact ⟨hd,hb,hpins,ht,qu,ht.trans (Nat.add_le_add_left total _)⟩

/-- A global bound using the number of distinct unordered triangles with
circumcenter among the sites. -/
theorem rare_and_circumcenters (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    A.card-1 ≤ 2*(rareDistances A).card +
      ((A.powersetCard 3).filter (fun S => ∃ p ∈ A, p ∉ S ∧
        ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card := by
  rw [← distinct_centered_triples]
  exact (planar_counts A).2.2.2.2.2

theorem sparse_triangles_suffice (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (budget : 2*k + (∑ p ∈ A, (((A.erase p).powersetCard 3).filter
      (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card) ≤ A.card) :
    k ≤ (rareDistances A).card := by
  have h := (planar_counts A).2.2.2.2.2
  change A.card-1 ≤ 2*(rareDistances A).card + (∑ p ∈ A, (((A.erase p).powersetCard 3).filter
      (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card) at h
  omega

/-- If fewer than k distances are rare, then either there are linearly many
radii with two witnesses, or a common small set of such radii carries large
pinned incidence sums at all but two points. -/
theorem incidence_alternatives (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (large : 4*k ≤ A.card)
    (few : (A.offDiag.image (fun z => dist z.1 z.2)).card+2 ≤ A.card/2+k)
    (failure : (rareDistances A).card < k) :
    let D := A.offDiag.image (fun z => dist z.1 z.2)
    let g := fun (p : EuclideanSpace ℝ (Fin 2)) (d : ℝ) =>
      ((A.erase p).filter (fun q => dist p q = d)).card
    let E := fun d => ∑ p ∈ A, (g p d - 2)
    let B := D.filter (fun d => 2 ≤ E d)
    let U := fun p => ∑ d ∈ D, (g p d - 2)
    let Q := fun p => (((A.erase p).powersetCard 3).filter
      (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card
    A.card+1 ≤ 2*k + (∑ p ∈ A, Q p) ∧
    (A.card+1 ≤ 4*B.card + 2*k ∨
      (4*B.card+2*k < A.card+1 ∧
      (∀ p ∈ A, A.card+1 ≤ 2*U p + 2*k) ∧
      ∃ Z ⊆ A, Z.card ≤ 2 ∧ ∀ p ∈ A, p ∉ Z →
        A.card+2 ≤ 4*(∑ d ∈ B, (g p d - 2)) + 4*k)) := by
  classical
  let D := A.offDiag.image (fun z => dist z.1 z.2)
  let g := fun (p : EuclideanSpace ℝ (Fin 2)) (d : ℝ) =>
    ((A.erase p).filter (fun q => dist p q = d)).card
  let E := fun d => ∑ p ∈ A, (g p d - 2)
  let B := D.filter (fun d => 2 ≤ E d)
  let U := fun p => ∑ d ∈ D, (g p d - 2)
  let Q := fun p => (((A.erase p).powersetCard 3).filter
    (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card
  obtain ⟨_,_,pins,_,_,global⟩ := planar_counts A
  have total : A.card+1 ≤ 2*k + ∑ p ∈ A, Q p := by
    change A.card-1 ≤ 2*(rareDistances A).card + ∑ p ∈ A, Q p at global
    omega
  refine ⟨total,?_⟩
  by_cases many : A.card+1 ≤ 4*B.card + 2*k
  · exact Or.inl many
  · right
    have each (p) (hp : p ∈ A) : A.card+1 ≤ 2*U p + 2*k := by
      have h := pins p hp
      change A.card-1 ≤ 2*(rareDistances A).card + 2*B.card + U p at h
      omega
    have size : 4*D.card ≤ 3*A.card := by
      change D.card+2 ≤ A.card/2+k at few
      omega
    obtain ⟨_,Z,sub,hz,hgood⟩ := outside_budget A D g size
    refine ⟨lt_of_not_ge many,each,Z,sub,hz,?_⟩
    intro p hp ho
    have all := each p hp
    have low := hgood p hp ho
    change 4*(∑ d ∈ D \ B, (g p d - 2)) ≤ A.card at low
    have parts : (∑ d ∈ D \ B, (g p d - 2)) + (∑ d ∈ B, (g p d - 2)) = U p :=
      sum_sdiff (filter_subset _ _)
    change A.card+2 ≤ 4*(∑ d ∈ B, (g p d - 2)) + 4*k
    omega

/-- Many distinct radii admit either four neighbors at one center or three
neighbors at each of two centers. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card+2 ≤ A.card/2+k →
    (∀ (o u v : EuclideanSpace ℝ (Fin 2)), LinearIndependent ℝ ![u,v] → 0 ≤ ⟪u,v⟫_ℝ →
      ∀ x y : ℕ → ℝ, StrictMono x → StrictMono y → ∀ r s : ℕ,
      A ≠ (((range (r+1)) ×ˢ (range (s+1))).image (fun p => o + x p.1 • u + y p.2 • v))) →
    (∀ S ⊆ A.offDiag.image (fun p => dist p.1 p.2), 2*k ≤ S.card →
      2*k*(A.card+1) < (A.offDiag.filter (fun p => dist p.1 p.2 ∈ S)).card) →
    (¬ ∃ (o : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ∀ x ∈ A, x = o ∨ dist x o = r) →
    let D := A.offDiag.image (fun z => dist z.1 z.2)
    let g := fun (p : EuclideanSpace ℝ (Fin 2)) (d : ℝ) =>
      ((A.erase p).filter (fun q => dist p q = d)).card
    let E := fun d => ∑ p ∈ A, (g p d - 2)
    let B := D.filter (fun d => 2 ≤ E d)
    let Q := fun p => (((A.erase p).powersetCard 3).filter
      (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card
    A.card+1 ≤ 2*k + (∑ p ∈ A, Q p) →
    A.card+1 ≤ 4*B.card + 2*k →
    k ≤ (rareDistances A).card

/-- The excess concentrates on a common small set of radii at all but two sites. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card+2 ≤ A.card/2+k →
    (∀ (o u v : EuclideanSpace ℝ (Fin 2)), LinearIndependent ℝ ![u,v] → 0 ≤ ⟪u,v⟫_ℝ →
      ∀ x y : ℕ → ℝ, StrictMono x → StrictMono y → ∀ r s : ℕ,
      A ≠ (((range (r+1)) ×ˢ (range (s+1))).image (fun p => o + x p.1 • u + y p.2 • v))) →
    (∀ S ⊆ A.offDiag.image (fun p => dist p.1 p.2), 2*k ≤ S.card →
      2*k*(A.card+1) < (A.offDiag.filter (fun p => dist p.1 p.2 ∈ S)).card) →
    (¬ ∃ (o : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ∀ x ∈ A, x = o ∨ dist x o = r) →
    let D := A.offDiag.image (fun z => dist z.1 z.2)
    let g := fun (p : EuclideanSpace ℝ (Fin 2)) (d : ℝ) =>
      ((A.erase p).filter (fun q => dist p q = d)).card
    let E := fun d => ∑ p ∈ A, (g p d - 2)
    let B := D.filter (fun d => 2 ≤ E d)
    let U := fun p => ∑ d ∈ D, (g p d - 2)
    let Q := fun p => (((A.erase p).powersetCard 3).filter
      (fun S => ∃ d : ℝ, ∀ q ∈ S, dist p q = d)).card
    A.card+1 ≤ 2*k + (∑ p ∈ A, Q p) →
    4*B.card + 2*k < A.card+1 →
    (∀ p ∈ A, A.card+1 ≤ 2*U p + 2*k) →
    (∃ Z ⊆ A, Z.card ≤ 2 ∧ ∀ p ∈ A, p ∉ Z →
      A.card+2 ≤ 4*(∑ d ∈ B, (g p d - 2)) + 4*k) →
    k ≤ (rareDistances A).card

theorem main : H1 → H2 → OMA.R_erdos_132_R1_H2_R1_H2_R2.H2 := by
  classical
  intro first second k
  obtain ⟨N₁,h₁⟩ := first k
  obtain ⟨N₂,h₂⟩ := second k
  refine ⟨max (4*k) (max N₁ N₂),?_⟩
  intro A hn few nongrid dense noncircle
  have hlarge := (le_max_left _ _).trans hn
  have size := (le_max_right _ _).trans hn
  have hs₁ := (le_max_left _ _).trans size
  have hs₂ := (le_max_right _ _).trans size
  by_contra! fail
  obtain ⟨total,wide | ⟨narrow,each,most⟩⟩ := incidence_alternatives A k hlarge few fail
  · exact (not_le_of_gt fail) (h₁ A hs₁ few nongrid dense noncircle total wide)
  · exact (not_le_of_gt fail) (h₂ A hs₂ few nongrid dense noncircle total narrow each most)

end OMA.R_erdos_132_R1_H2_R1_H2_R2_H2_R1
