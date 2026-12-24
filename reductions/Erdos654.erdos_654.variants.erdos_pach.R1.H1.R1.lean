import OMAReductions.R_Erdos654_erdos_654_variants_erdos_pach_R1

/-! Localize repeated distances to an apex strip and its two open sides. -/
-- Credit: @bravehon8690
namespace OMA.R_Erdos654_erdos_654_variants_erdos_pach_R1_H1_R1
open Classical EuclideanGeometry Filter Finset

/-- The base crosses the entire apex strip. -/
def H1 : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card = n →
    InGeneralPosition A → Erdos654.AtMostTwoPerCircle A →
    ∀ (t : ℝ) (X : Finset ℝ²), X ⊆ A →
    let f := fun p : ℝ² => p 0 + t * p 1
    ((A.offDiag.filter fun p =>
      (∃ x ∈ X, x ∈ AffineSubspace.perpBisector p.1 p.2) ∧
      ((∀ z ∈ X, f p.1 < f z ∧ f z < f p.2) ∨ (∀ z ∈ X, f p.2 < f z ∧ f z < f p.1))).card : ℝ)
      ≤ ε * (n : ℝ)^2

/-- Both feet strictly on the same side of the apex strip. -/
def H2 : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card = n →
    InGeneralPosition A → Erdos654.AtMostTwoPerCircle A →
    ∀ (t : ℝ) (X : Finset ℝ²), X ⊆ A →
    let f := fun p : ℝ² => p 0 + t * p 1
    ((A.offDiag.filter fun p =>
      (∃ x ∈ X, x ∈ AffineSubspace.perpBisector p.1 p.2) ∧
      ((∀ z ∈ X, f p.1 < f z ∧ f p.2 < f z) ∨ (∀ z ∈ X, f z < f p.1 ∧ f z < f p.2))).card : ℝ)
      ≤ ε * (n : ℝ)^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R4.H1.lean#L7-L23 (via LTS Wiki)
private lemma separating_projection (V : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (fun p : ℝ² => p 0 + t * p 1) (V : Set ℝ²) := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((V ×ˢ V).image
    (fun z : ℝ² × ℝ² => (z.2 0 - z.1 0) / (z.1 1 - z.2 1)))
  refine ⟨t, fun p hp q hq he => ?_⟩
  change p 0 + t * p 1 = q 0 + t * q 1 at he
  by_cases hy : p 1 = q 1
  · rw [hy] at he
    ext i
    fin_cases i
    · exact add_right_cancel he
    · exact hy
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by linarith)

theorem strips (A : Finset ℝ²) (K : ℕ) (hk : 0 < K) :
    ∃ (t : ℝ) (b : ℝ² → ℕ), (∀ x ∈ A, b x < K) ∧
      (∀ i, (A.filter fun x => b x = i).card ≤ A.card / K + 1) ∧
      ∀ x ∈ A, ∀ y ∈ A, b x < b y → x 0 + t*x 1 < y 0 + t*y 1 := by
  obtain ⟨t,ht⟩ := separating_projection A
  let f := fun x : ℝ² => x 0 + t * x 1
  let r (x : ℝ²) := (A.filter fun y => f y < f x).card
  let w := A.card / K + 1
  have hw : 0 < w := Nat.succ_pos _
  have hr (x y : ℝ²) (h : f x ≤ f y) : r x ≤ r y :=
    card_le_card (by
      intro z e
      obtain ⟨hz,e⟩ := mem_filter.mp e
      exact mem_filter.mpr ⟨hz,e.trans_le h⟩)
  have lt (x y : ℝ²) (hx : x ∈ A) (h : f x < f y) : r x < r y := by
    apply card_lt_card
    constructor
    · intro z he
      obtain ⟨hz,e⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hz,e.trans h⟩
    · intro sub
      exact (lt_irrefl (f x)) (mem_filter.mp (sub (mem_filter.mpr ⟨hx,h⟩))).2
  refine ⟨t,fun x => r x / w,?_,?_,?_⟩
  · intro x hx
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    have h : r x ≤ A.card := card_le_card (filter_subset _ _)
    have e : A.card < w*K := (Nat.div_lt_iff_lt_mul hk).mp (by unfold w; omega)
    rw [mul_comm]
    exact h.trans_lt e
  · intro i
    change _ ≤ w
    apply le_trans _ (card_range w).le
    refine card_le_card_of_injOn (fun x => r x % w) (fun x _ => mem_range.mpr (Nat.mod_lt _ hw)) ?_
    intro x hx y hy e
    obtain ⟨ax,ex⟩ := mem_filter.mp hx
    obtain ⟨ay,ey⟩ := mem_filter.mp hy
    have eq : r x = r y := by
      have mx := Nat.mod_add_div (r x) w
      have my := Nat.mod_add_div (r y) w
      dsimp only at ex ey
      rw [ex] at mx
      rw [ey] at my
      dsimp at e
      omega
    apply ht ax ay
    exact le_antisymm (le_of_not_gt fun h => (lt y x ay h).ne eq.symm)
      (le_of_not_gt fun h => (lt x y ax h).ne eq)
  · intro x _ y _ h
    exact lt_of_not_ge fun e => (not_lt_of_ge (Nat.div_le_div_right (hr y x e))) h

theorem close_count (A X : Finset ℝ²) (x : ℝ²) (hx : x ∈ A)
    (hc : Erdos654.AtMostTwoPerCircle A) :
    (A.offDiag.filter fun p => x ∈ AffineSubspace.perpBisector p.1 p.2 ∧
      (p.1 ∈ X ∨ p.2 ∈ X)).card ≤ 4 * X.card := by
  let B := A.offDiag.filter fun p => x ∈ AffineSubspace.perpBisector p.1 p.2 ∧ p.1 ∈ X
  have hB : B.card ≤ 2*X.card := by
    have him : B.image Prod.fst ⊆ X := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hp).2.2
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (card_le_card him))
    apply card_le_mul_card_image
    intro y hy
    refine (card_le_card_of_injOn Prod.snd ?_ ?_).trans (hc x hx (dist y x))
    · intro p hp
      obtain ⟨hp,eq⟩ := mem_filter.mp hp
      obtain ⟨ha,hs,_⟩ := mem_filter.mp hp
      obtain ⟨_,hz,ne⟩ := mem_offDiag.mp ha
      have hd := AffineSubspace.mem_perpBisector_iff_dist_eq'.mp hs
      have nz : p.2 ≠ x := by
        intro e
        rw [e,dist_self] at hd
        exact ne ((dist_eq_zero.mp hd).trans e.symm)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨nz,hz⟩,hd.symm.trans (by rw [eq])⟩
    · intro p hp q hq he
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  have sub : (A.offDiag.filter fun p => x ∈ AffineSubspace.perpBisector p.1 p.2 ∧
      (p.1 ∈ X ∨ p.2 ∈ X)) ⊆ B ∪ B.image Prod.swap := by
    intro p hp
    obtain ⟨ha,hs,hp⟩ := mem_filter.mp hp
    rcases hp with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hs,h⟩)
    obtain ⟨a,b,e⟩ := mem_offDiag.mp ha
    refine mem_union_right _ (mem_image.mpr ⟨p.swap,mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨b,a,e.symm⟩,?_,h⟩,rfl⟩)
    exact AffineSubspace.mem_perpBisector_iff_dist_eq'.mpr
      (AffineSubspace.mem_perpBisector_iff_dist_eq'.mp hs).symm
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by
    have hh : (B.image Prod.swap).card ≤ B.card := card_image_le
    omega))

theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_variants_erdos_pach_R1.H1 := by
  intro cross same η hη
  obtain ⟨K,hK⟩ := exists_nat_gt (16/η)
  have hk' : 0 < (K:ℝ) := lt_trans (by positivity) hK
  have hk : 0 < K := by exact_mod_cast hk'
  let ε := η / (4*K)
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [cross ε he, same ε he, eventually_ge_atTop K] with n h1 h2 hn
  intro A ha gp hc
  obtain ⟨t,b,hb,hw,ord⟩ := strips A K hk
  let f := fun p : ℝ² => p 0 + t*p 1
  let X := fun i => A.filter fun p => b p = i
  let B := fun x : ℝ² => A.offDiag.filter fun p =>
    x ∈ AffineSubspace.perpBisector p.1 p.2 ∧ (p.1 ∈ X (b x) ∨ p.2 ∈ X (b x))
  let Y := fun i => A.offDiag.filter fun p =>
    (∃ x ∈ X i, x ∈ AffineSubspace.perpBisector p.1 p.2) ∧
    ((∀ z ∈ X i, f p.1 < f z ∧ f z < f p.2) ∨ (∀ z ∈ X i, f p.2 < f z ∧ f z < f p.1))
  let Z := fun i => A.offDiag.filter fun p =>
    (∃ x ∈ X i, x ∈ AffineSubspace.perpBisector p.1 p.2) ∧
    ((∀ z ∈ X i, f p.1 < f z ∧ f p.2 < f z) ∨ (∀ z ∈ X i, f z < f p.1 ∧ f z < f p.2))
  let U := fun i => Y i ∪ Z i
  have hu (i : ℕ) : ((U i).card:ℝ) ≤ 2 * ε * (n:ℝ)^2 := by
    have hY : ((Y i).card:ℝ) ≤ ε * (n:ℝ)^2 := h1 A ha gp hc t (X i) (filter_subset _ _)
    have hZ : ((Z i).card:ℝ) ≤ ε * (n:ℝ)^2 := h2 A ha gp hc t (X i) (filter_subset _ _)
    have hh : ((U i).card:ℝ) ≤ (Y i).card + ((Z i).card:ℝ) := by
      exact_mod_cast card_union_le (Y i) (Z i)
    linarith
  have haU : (((range K).biUnion U).card:ℝ) ≤ K * (2 * ε * (n:ℝ)^2) := by
    have hu' : (((range K).biUnion U).card:ℝ) ≤ ∑ i ∈ range K, ((U i).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=range K) (t:=U))
    exact hu'.trans ((sum_le_sum fun i _ => hu i).trans (by simp))
  have haB : (A.biUnion B).card ≤ n*(4*(n/K+1)) := by
    rw [← ha]
    apply card_biUnion_le_card_mul
    intro x hx
    exact (close_count A (X (b x)) x hx hc).trans (Nat.mul_le_mul_left _ (hw _))
  let allB := A.offDiag.filter fun p => ∃ x ∈ A, x ∈ AffineSubspace.perpBisector p.1 p.2
  have cover : allB ⊆ A.biUnion B ∪ (range K).biUnion U := by
    intro p hp
    obtain ⟨hd,x,hx,heq⟩ := mem_filter.mp hp
    obtain ⟨hy,hz,_⟩ := mem_offDiag.mp hd
    by_cases h : p.1 ∈ X (b x) ∨ p.2 ∈ X (b x)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hd,heq,h⟩⟩)
    refine mem_union_right _ (mem_biUnion.mpr ⟨b x,mem_range.mpr (hb x hx),?_⟩)
    have side (y : ℝ²) (ay : y ∈ A) (no : y ∉ X (b x)) :
        (∀ z ∈ X (b x), f y < f z) ∨ (∀ z ∈ X (b x), f z < f y) := by
      have ne : b y ≠ b x := fun e => no (mem_filter.mpr ⟨ay,e⟩)
      rcases lt_or_gt_of_ne ne with k|k
      · left
        intro z h
        obtain ⟨az,ez⟩ := mem_filter.mp h
        exact ord y ay z az (by rw [ez]; exact k)
      · right
        intro z h
        obtain ⟨az,ez⟩ := mem_filter.mp h
        exact ord z az y ay (by rw [ez]; exact k)
    have hit : ∃ a ∈ X (b x), a ∈ AffineSubspace.perpBisector p.1 p.2 :=
      ⟨x,mem_filter.mpr ⟨hx,rfl⟩,heq⟩
    rcases side p.1 hy (not_or.mp h).1 with a|a <;>
      rcases side p.2 hz (not_or.mp h).2 with d|d
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,hit,Or.inl fun z h => ⟨a z h,d z h⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,hit,Or.inl fun z h => ⟨a z h,d z h⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,hit,Or.inr fun z h => ⟨d z h,a z h⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,hit,Or.inr fun z h => ⟨a z h,d z h⟩⟩)
  have htotal : (allB.card:ℝ) ≤ (n:ℝ)*(4*((↑(n/K:ℕ):ℝ)+1)) +
      (((range K).biUnion U).card:ℝ) := by
    exact_mod_cast ((card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add haB le_rfl)))
  have hkn : (K:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := hk'.trans_le hkn
  have div : (↑(n/K:ℕ):ℝ) * K ≤ n := by exact_mod_cast Nat.div_mul_le_self n K
  have hh : (16:ℝ) < K*η := (div_lt_iff₀ hη).mp hK
  have hwidth : 4*((↑(n/K:ℕ):ℝ)+1) < η*n/2 := by
    apply lt_of_mul_lt_mul_right _ hk'.le
    nlinarith [mul_lt_mul_of_pos_right hh hn']
  have hcost : K * (2 * ε * (n:ℝ)^2) = η*(n:ℝ)^2/2 := by
    unfold ε
    field_simp <;> norm_num
  rw [hcost] at haU
  change (allB.card:ℝ) < _
  nlinarith [mul_lt_mul_of_pos_left hwidth hn']

end OMA.R_Erdos654_erdos_654_variants_erdos_pach_R1_H1_R1
