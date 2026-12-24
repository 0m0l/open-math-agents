import OMAStatements.S_mo_362051

open OMA.S_mo_362051
open Set
open scoped unitInterval

namespace OMA.P_mo_362051

lemma boundary_control {X ι V : Type*} [TopologicalSpace X]
    {Z : Set X} {cell : ι → Set X} {near : ι → ι → Prop}
    {vertices : ι → Set V} {overlap : X → V → ℝ}
    (g : GromovNeighborhoods Z cell near vertices overlap) :
    NearAtBoundary Z cell near := by
  intro z hz U hU hzU
  obtain ⟨r, hr⟩ := g.controlsCells z hz U hU hzU
  obtain ⟨L, hL⟩ := g.boundedVariation
  obtain ⟨W, hW, hzW, hw⟩ := g.detectsVertex z hz (r + L)
  refine ⟨W, hW, hzW, ?_⟩
  rintro p ⟨i,j,hij,hi,hj⟩
  constructor
  · intro hp
    obtain ⟨v,hv,hv'⟩ := hw i ⟨p.1,hi,hp⟩
    apply hr j _ hj
    intro w hw'
    have h := abs_le.mp (hL z hz i j hij v hv w hw')
    linarith [h.2]
  · intro hp
    obtain ⟨w,hw',hw''⟩ := hw j ⟨p.2,hj,hp⟩
    apply hr i _ hi
    intro v hv
    have h := abs_le.mp (hL z hz i j hij v hv w hw')
    linarith [h.1]

lemma hull {X ι : Type*} [TopologicalSpace X]
    {Z A : Set X} {cell : ι → Set X} {near : ι → ι → Prop}
    (d : RipsData Z cell near) (g : NearAtBoundary Z cell near)
    (K : Set X) (hk : IsClosed K) (hb : K ∩ Z = A) :
    ∃ B : Set X, IsClosed B ∧ K ⊆ B ∧ B ∩ Z = A ∧
      IsCellSubcomplex cell (B \ Z) ∧
      (∀ i j, near i j → (cell i ∩ K).Nonempty → cell j ⊆ B) := by
  let J : Set ι := {j | ∃ i, near i j ∧ (cell i ∩ K).Nonempty}
  let S : Set X := ⋃ j ∈ J, cell j
  let B := K ∪ closure S
  have hs : ∀ x ∉ Z, x ∈ closure S → x ∈ S := by
    intro x hxZ hx
    obtain ⟨U,hU,hxU,hfin⟩ := d.locallyFinite x hxZ
    let F := J ∩ {i | (cell i ∩ U).Nonempty}
    have hf : F.Finite := hfin.subset inter_subset_right
    have hclosed : IsClosed (⋃ i ∈ F, cell i) :=
      hf.isClosed_biUnion (fun i _ => d.closedCell i)
    have hxF : x ∈ ⋃ i ∈ F, cell i := by
      by_contra h
      obtain ⟨y,hy,hyS⟩ := mem_closure_iff.mp hx
        (U ∩ (⋃ i ∈ F, cell i)ᶜ) (hU.inter hclosed.isOpen_compl) ⟨hxU,h⟩
      obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp hyS
      exact hy.2 (mem_iUnion₂.mpr ⟨i,⟨hi,⟨y,hyi,hy.1⟩⟩,hyi⟩)
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hxF
    exact mem_iUnion₂.mpr ⟨i,hi.1,hxi⟩
  have hS : S ⊆ Zᶜ := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    exact d.cellInInterior i hxi
  have hboundary : B ∩ Z = A := by
    rw [← hb]
    apply Subset.antisymm
    · rintro z ⟨hz,hzZ⟩
      refine ⟨?_,hzZ⟩
      by_contra hzk
      have hzcl : z ∈ closure S := hz.resolve_left hzk
      obtain ⟨U,hU,hzU,hu⟩ := g z hzZ Kᶜ hk.isOpen_compl hzk
      obtain ⟨y,hyU,hyS⟩ := mem_closure_iff.mp hzcl U hU hzU
      obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp hyS
      obtain ⟨i,hij,x,hxi,hxK⟩ := hj
      exact (hu (x,y) ⟨i,j,hij,hxi,hyj⟩).2 hyU hxK
    · exact fun x hx => ⟨Or.inl hx.1,hx.2⟩
  have heq : B \ Z = S := by
    apply Subset.antisymm
    · rintro x ⟨hx,hxz⟩
      rcases hx with hx | hx
      · obtain ⟨i,hi⟩ := d.interiorCovered x hxz
        exact mem_iUnion₂.mpr ⟨i,⟨i,d.nearRefl i,x,hi,hx⟩,hi⟩
      · exact hs x hxz hx
    · exact fun x hx => ⟨Or.inr (subset_closure hx),hS hx⟩
  refine ⟨B,hk.union isClosed_closure,fun x hx => Or.inl hx,hboundary,?_,?_⟩
  · rw [heq]
    refine ⟨{i | cell i ⊆ S},?_,?_⟩
    · apply Subset.antisymm
      · intro x hx
        obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨i,fun y hy => mem_iUnion₂.mpr ⟨i,hi,hy⟩,hxi⟩
      · intro x hx
        obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
        exact hi hxi
    · exact fun i j hj hij => hij.trans hj
  · intro i j hij hi x hx
    exact Or.inr (subset_closure (mem_iUnion₂.mpr ⟨j,⟨i,hij,hi⟩,hx⟩))

lemma trace_closed {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {Z A B : Set X} {H : C(I × X,X)} (p : PushesOff H Z A)
    (hB : IsClosed B) (hb : B ∩ Z = A) :
    IsClosed (pushTrace H B) ∧ B ⊆ pushTrace H B ∧ pushTrace H B ∩ Z = A := by
  have hsub : B ⊆ pushTrace H B := by
    intro x hx
    exact ⟨(0,x),⟨mem_univ _,hx⟩,p.startsAtId x⟩
  refine ⟨((isCompact_univ.prod hB.isCompact).image H.continuous).isClosed,hsub,?_⟩
  apply Subset.antisymm
  · rintro y ⟨⟨⟨t,x⟩,⟨_,hx⟩,rfl⟩,hy⟩
    by_cases ht : t = 0
    · subst t
      rw [p.startsAtId] at hy ⊢
      rw [← hb]
      exact ⟨hx,hy⟩
    · by_cases ha : x ∈ A
      · rwa [p.fixesA t x ha]
      · exact (p.leavesBoundary t ht x ha hy).elim
  · rw [← hb]
    exact fun x hx => ⟨hsub hx.1,hx.2⟩

lemma vertex_nonpos {n : ℤ} (hn : n ≤ 0) : lineVertex n ≤ 0 := by
  unfold lineVertex
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) (by positivity)

lemma half_le_vertex {n : ℤ} (hn : 1 ≤ n) : (1:ℝ)/2 ≤ lineVertex n := by
  have h : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  unfold lineVertex
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ n)]
  apply (le_div_iff₀ (by positivity : 0 < 1 + (n:ℝ))).2
  linarith

end OMA.P_mo_362051

open OMA.P_mo_362051

theorem OMA.solution : type_of% @OMA.S_mo_362051.main := by
  constructor
  · intro X ι V _ _ _ Z A cell near vertices overlap H ha d g p
    have he : IsClosed (endImage H) := by
      have hc : Continuous (fun x : X => H (1,x)) := H.continuous.comp (continuous_const.prodMk continuous_id)
      exact (isCompact_univ.image hc).isClosed
    have hb : endImage H ∩ Z = A := by
      apply Subset.antisymm
      · rintro y ⟨⟨x,_,rfl⟩,hy⟩
        by_cases hx : x ∈ A
        · change H (1,x) ∈ A
          rwa [p.fixesA 1 x hx]
        · exact (p.leavesBoundary 1 (by norm_num) x hx hy).elim
      · intro x hx
        exact ⟨⟨x,mem_univ _,p.fixesA 1 x hx⟩,ha hx⟩
    have gc := boundary_control g
    obtain ⟨B₂,c₂,e₂,b₂,s₂,_⟩ := hull d gc _ he hb
    obtain ⟨cT₂,eT₂,bT₂⟩ := trace_closed p c₂ b₂
    obtain ⟨B₁,c₁,e₁,b₁,s₁,_⟩ := hull d gc _ cT₂ bT₂
    obtain ⟨cT₁,eT₁,bT₁⟩ := trace_closed p c₁ b₁
    obtain ⟨B₀,c₀,e₀,b₀,s₀,hn⟩ := hull d gc _ cT₁ bT₁
    exact ⟨⟨B₀,B₁,B₂,c₀,c₁,c₂,eT₁.trans e₀,eT₂.trans e₁,b₀,b₁,b₂,s₀,s₁,s₂,e₂,e₀,e₁,
      fun i j hij ⟨x,hxi,hxB⟩ => hn i j hij ⟨x,hxi,eT₁ hxB⟩⟩⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · unfold linePush
      fun_prop
    · intro x
      unfold linePush
      ring
    · intro t
      unfold linePush
      ring
    · intro t ht x hx
      rcases ht with ⟨ht₀,ht₁⟩
      rcases hx with ⟨hx₀,hx₁⟩
      constructor <;> unfold linePush
      · nlinarith [mul_nonneg (show 0 ≤ 1 - 3*t/8 by linarith) (show 0 ≤ x+1 by linarith)]
      · nlinarith [mul_nonneg ht₀ (show 0 ≤ x+1 by linarith)]
    · intro t ht x hx
      rcases ht with ⟨ht₀,ht₁⟩
      rcases hx with ⟨hx₀,hx₁⟩
      constructor <;> unfold linePush
      · nlinarith [mul_pos (show 0 < 1 - 3*t/8 by linarith) (show 0 < x+1 by linarith)]
      · nlinarith [mul_pos ht₀ (show 0 < x+1 by linarith)]
    · rintro ⟨J,hJ⟩
      have hbound : ∀ x ∈ rawLineImage, x ≤ (1:ℝ)/4 := by
        rintro x ⟨y,hy,rfl⟩
        unfold linePush
        linarith [hy.2]
      have hp : (1:ℝ)/4 ∈ rawLineImage \ ({-1,1} : Set ℝ) := by
        refine ⟨⟨1,by norm_num,by norm_num [linePush]⟩,by norm_num⟩
      rw [hJ] at hp
      obtain ⟨⟨n,b⟩,hj,hp⟩ := mem_iUnion₂.mp hp
      have hu : lineCell (n,b) ⊆ rawLineImage := by
        intro y hy
        have hh : y ∈ ⋃ j ∈ J, lineCell j := mem_iUnion₂.mpr ⟨(n,b),hj,hy⟩
        rw [← hJ] at hh
        exact hh.1
      cases b
      · simp [lineCell] at hp
        by_cases hn : n ≤ 0
        · linarith [vertex_nonpos hn]
        · linarith [half_le_vertex (show 1 ≤ n by omega)]
      · simp [lineCell] at hp
        by_cases hn : n+1 ≤ 0
        · linarith [vertex_nonpos hn,hp.2]
        · have hm : lineVertex n ≤ lineVertex (n+1) := hp.1.trans hp.2
          have hv : lineVertex (n+1) ∈ lineCell (n,true) := by
            simp [lineCell,hm]
          have hh := hbound (lineVertex (n+1)) (hu hv)
          linarith [half_le_vertex (show 1 ≤ n+1 by omega)]
