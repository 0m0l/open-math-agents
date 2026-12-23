import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1

/-! A triple cover bounds the cubic degree moment. Removing the edges incident
to its high-degree tail gives a spanning capped graph. -/

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713TripleMoment

/-- A clique of heavy triples has enough unused common neighbors to realize
the expansion, by the finite marriage theorem. -/
private lemma heavy_embed {s : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (P : Finset (Fin s) → Prop) (f : Fin s ↪ V)
    (h : ∀ e, P e → s+2^s*3 ≤ (univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)).card) :
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)) ⊑ G := by
  let I := {e : Finset (Fin s) // P e} × Fin 3
  let W (x : I) := univ.filter (fun w => ∀ i ∈ x.1.val, G.Adj (f i) w)
  let B := univ.image f
  let τ (x : I) := W x \ B
  have hI : Fintype.card I ≤ 2^s*3 := by
    dsimp only [I]
    rw [Fintype.card_prod,Fintype.card_fin]
    apply Nat.mul_le_mul_right
    simpa using (Fintype.card_subtype_le P)
  have hB : B.card ≤ s := by simpa [B] using (card_image_le (s := univ) (f := f))
  have size (x : I) : Fintype.card I ≤ (τ x).card := by
    have high : s+2^s*3 ≤ (W x).card := h _ x.1.property
    have gap := le_card_sdiff B (W x)
    dsimp only [τ]
    omega
  obtain ⟨g,ginj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective τ).mp (by
    intro X
    rcases X.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    · exact (card_le_univ X).trans ((size x).trans (card_le_card (subset_biUnion_of_mem τ hx))))
  have inc (x : I) (i) (hi : i ∈ x.1.val) : G.Adj (f i) (g x) :=
    (mem_filter.mp (Finset.mem_sdiff.mp (mem x)).1).2 i hi
  have sep (i) (x : I) : f i ≠ g x :=
    fun eq => (Finset.mem_sdiff.mp (mem x)).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  let map := Sum.elim (fun i => f i) g
  have one : Function.Injective map := by
    rintro (i|x) (j|y) h
    · exact congrArg Sum.inl (f.injective h)
    · exact (sep i y h).elim
    · exact (sep j x h.symm).elim
    · exact congrArg Sum.inr (ginj h)
  refine ⟨⟨⟨map,?_⟩,one⟩⟩
  intro a b adj
  rcases adj.2 with ⟨i,e,k,rfl,rfl,hi⟩ | ⟨i,e,k,rfl,rfl,hi⟩
  · exact inc (e,k) i hi
  · exact (inc (e,k) i hi).symm

/-- If every r-subset contains a light triple, at least one in r choose
three of all triples is light. Small ground sets contribute the additive term. -/
private lemma cover_count {V : Type} (A : Finset V) (r : ℕ) (hr : 3 ≤ r)
    (L : Finset V → Prop)
    (cover : ∀ X ∈ A.powersetCard r, ∃ T ∈ X.powersetCard 3, L T) :
    A.card.choose 3 ≤ r.choose 3 * ((A.powersetCard 3).filter L).card + r^3 := by
  by_cases hA : r ≤ A.card
  · let B := (A.powersetCard 3).filter L
    let Z (T : Finset V) := (A.powersetCard r).filter (T ⊆ ·)
    have sub : A.powersetCard r ⊆ B.biUnion Z := by
      intro X hx
      obtain ⟨T,ht,l⟩ := cover X hx
      have hh := mem_powersetCard.mp ht
      exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hh.1.trans (mem_powersetCard.mp hx).1,hh.2⟩,l⟩,mem_filter.mpr ⟨hx,hh.1⟩⟩
    have rel (T) (h : T ∈ B) : (Z T).card = (A.card-3).choose (r-3) := by
      obtain ⟨hT,cT⟩ := mem_powersetCard.mp (mem_filter.mp h).1
      simpa [Z,cT] using card_filter_powersetCard_subset T A r hT (by omega)
    have count : A.card.choose r ≤ B.card * (A.card-3).choose (r-3) := by
      calc _ = (A.powersetCard r).card := (card_powersetCard ..).symm
           _ ≤ (B.biUnion Z).card := card_le_card sub
           _ ≤ ∑ T ∈ B, (Z T).card := card_biUnion_le
           _ = _ := by rw [sum_congr rfl rel]; simp
    have pos : 0 < (A.card-3).choose (r-3) := Nat.choose_pos (by omega)
    have eq := Nat.choose_mul (n := A.card) hr
    have mult := Nat.mul_le_mul_right (r.choose 3) count
    have bd : A.card.choose 3 * (A.card-3).choose (r-3) ≤
        (r.choose 3*B.card)*(A.card-3).choose (r-3) := by
      rw [← eq]
      simpa only [mul_comm,mul_left_comm,mul_assoc] using mult
    exact (Nat.le_of_mul_le_mul_right bd pos).trans (Nat.le_add_right _ _)
  · exact (Nat.choose_le_pow A.card 3).trans ((Nat.pow_le_pow_left (by omega : A.card ≤ r) 3).trans
      (Nat.le_add_left _ _))

private lemma cube_le_choose (d : ℕ) : d^3 ≤ 48*(d.choose 3+1) := by
  have h1 := Nat.choose_succ_right_eq d 1
  have h2 := Nat.choose_succ_right_eq d 2
  simp only [Nat.choose_one_right] at h1
  by_cases h : 4 ≤ d
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp at h1 h2 ⊢
    rw [show 4+k-2=2+k by omega] at h2
    have mult := congrArg (fun w : ℕ => w*(2+k)) h1
    nlinarith only [mult,h2,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]
  · interval_cases d <;> decide

/-- Every three-witness expansion of a fixed three-uniform family has a
cubic degree moment bound uniform in the order of its free hosts. -/
lemma cubic {s : ℕ} (P : Finset (Fin s) → Prop) (trip : ∀ e, P e → e.card = 3) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
        ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
      ∑ v, (G.degree v)^3 ≤ C*(Fintype.card V)^3 := by
  let r := max s 3
  let M := s+2^s*3
  refine ⟨48*(r.choose 3*M+r^3+1),?_⟩
  intro V _ G free
  let W (T : Finset V) := univ.filter (fun v => ∀ u ∈ T, G.Adj u v)
  let L (T : Finset V) := (W T).card < M
  have cover (X : Finset V) (hX : X.card = r) : ∃ T ∈ X.powersetCard 3, L T := by
    by_contra! allHigh
    have hsize : Fintype.card (Fin s) ≤ Fintype.card X := by simpa [hX,r] using le_max_left s 3
    let inc := (Function.Embedding.nonempty_of_card_le hsize).some
    let f : Fin s ↪ V := inc.trans (Function.Embedding.subtype (fun v => v ∈ X))
    apply free
    apply heavy_embed G P f
    intro e he
    let T := e.map f
    have hT : T ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      exact (inc i).property,by simp [T,trip _ he]⟩
    have low := allHigh T hT
    change ¬ (W T).card < M at low
    have eq : W T = univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w) := by
      ext w
      simp [W,T]
    simpa only [eq] using le_of_not_gt low
  let all := univ.powersetCard 3 |>.filter L
  let lights (v : V) := ((G.neighborFinset v).powersetCard 3).filter L
  have hlight : ∑ v, (lights v).card ≤ M*(Fintype.card V)^3 := by
    have eq (v) : lights v = all.filter (fun T => v ∈ W T) := by
      ext T
      simp only [lights,all,W,mem_filter,mem_powersetCard,subset_univ,true_and,mem_univ]
      constructor
      · rintro ⟨⟨ss,ht⟩,l⟩
        exact ⟨⟨ht,l⟩,fun u hu => ((G.mem_neighborFinset _ _).mp (ss hu)).symm⟩
      · rintro ⟨⟨ht,l⟩,mem⟩
        exact ⟨⟨fun u hu => (G.mem_neighborFinset _ _).mpr (mem u hu).symm,ht⟩,l⟩
    calc _ = ∑ v, ∑ T ∈ all, if v ∈ W T then 1 else 0 := by simp only [eq,card_filter]
         _ = ∑ T ∈ all, (W T).card := by rw [sum_comm]; simp
         _ ≤ ∑ _T ∈ all, M := sum_le_sum (fun T h => ((mem_filter.mp h).2 : L T).le)
         _ ≤ _ := by
           have sz : all.card ≤ (Fintype.card V)^3 := (card_filter_le ..).trans (by simp [Nat.choose_le_pow])
           simpa [mul_comm] using Nat.mul_le_mul_right M sz
  have pieces (v : V) : (G.degree v)^3 ≤ 48*(r.choose 3*(lights v).card+r^3+1) := by
    have cnt := cover_count (G.neighborFinset v) r (le_max_right ..) L
      (fun X hx => cover X (mem_powersetCard.mp hx).2)
    rw [card_neighborFinset_eq_degree] at cnt
    convert! (cube_le_choose _).trans (Nat.mul_le_mul_left 48 (Nat.add_le_add_right cnt 1)) using 1 <;> congr!
  have n3 : Fintype.card V ≤ (Fintype.card V)^3 := Nat.le_self_pow (by decide) _
  calc _ ≤ ∑ v, 48*(r.choose 3*(lights v).card+r^3+1) := sum_le_sum (fun v _ => pieces v)
       _ = 48*(r.choose 3*(∑ v, (lights v).card)+(r^3+1)*Fintype.card V) := by
         simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
         ring
       _ ≤ 48*(r.choose 3*(M*(Fintype.card V)^3)+(r^3+1)*(Fintype.card V)^3) :=
         Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hlight) (Nat.mul_le_mul_left _ n3))
       _ = _ := by ring

end E713TripleMoment
open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713TripleMoment

/-- Delete every edge incident to a high-degree vertex and count each deleted
edge at a high endpoint. -/
private lemma trim {V : Type} [Fintype V] (G : SimpleGraph V) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, (H.degree v : ℝ) ≤ δ) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card +
        ∑ v ∈ univ.filter (fun v => δ < (G.degree v : ℝ)), G.degree v := by
  let X := univ.filter (fun v => δ < (G.degree v : ℝ))
  let E := X.biUnion (fun v => G.incidenceFinset v)
  let H := G.deleteEdges E
  have sub : H ≤ G := G.deleteEdges_le _
  refine ⟨H,sub,?_,?_⟩
  · intro v
    by_cases hv : v ∈ X
    · have h0 : H.degree v = 0 := (H.degree_eq_zero v).mpr (by
        intro u adj
        have pair := deleteEdges_adj.mp adj
        apply pair.2
        apply mem_biUnion.mpr
        refine ⟨v,hv,?_⟩
        simp [mk'_mem_incidenceSet_iff,pair.1])
      convert! (show ((H.degree v : ℕ) : ℝ) ≤ δ by rw [h0]; simpa using hδ) using 1 <;> congr!
    · have lo : (G.degree v : ℝ) ≤ δ := le_of_not_gt (fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩))
      convert! (Nat.cast_le.mpr (H.degree_le_of_le (v := v) sub)).trans lo using 1 <;> congr!
  · have hE : E.card ≤ ∑ v ∈ X, G.degree v := by
      calc E.card ≤ ∑ v ∈ X, (G.incidenceFinset v).card := card_biUnion_le
           _ = _ := by simp
    have h := le_card_sdiff E G.edgeFinset
    have eq : H.edgeFinset = G.edgeFinset \ E := G.edgeFinset_deleteEdges E
    have goal : G.edgeFinset.card ≤ H.edgeFinset.card + ∑ v ∈ X, G.degree v := by rw [eq]; omega
    convert! goal using 1 <;> congr!

lemma cap_of_cubic (C : ℕ) (η : ℝ) (he : 0 < η) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∑ v, (G.degree v)^3) ≤ C*n^3 →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ v, (H.degree v : ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ)) ∧
        2*(G.edgeFinset.card : ℝ) ≤ 2*(H.edgeFinset.card : ℝ)+η*(n:ℝ)^(5/3:ℝ) := by
  let Λ := 1+2*(C:ℝ)/η
  have hΛ : 1 ≤ Λ := by dsimp [Λ]; linarith only [div_nonneg (show 0 ≤ 2*(C:ℝ) by positivity) he.le]
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  refine ⟨Λ,hΛ0,?_⟩
  intro n G moment
  by_cases hn : n = 0
  · subst n
    exact ⟨G,le_rfl,fun v => Fin.elim0 v,by simp⟩
  let z := (n:ℝ)^(1/3:ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have z3 : z^3 = n := by
    dsimp [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have z2 : z^2 = (n:ℝ)^(2/3:ℝ) := by
    dsimp [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have z5 : z^5 = (n:ℝ)^(5/3:ℝ) := by
    dsimp [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  let δ := Λ*z^2
  have hδ : 0 < δ := mul_pos hΛ0 (sq_pos_of_pos hz)
  let X := univ.filter (fun v => δ < (G.degree v : ℝ))
  let S : ℝ := ∑ v ∈ X, (G.degree v : ℝ)
  have high : δ^2*S ≤ (C:ℝ)*(n:ℝ)^3 := by
    calc δ^2*S = ∑ v ∈ X, δ^2*(G.degree v:ℝ) := mul_sum ..
         _ ≤ ∑ v ∈ X, (G.degree v:ℝ)^3 := by
           apply sum_le_sum
           intro v hv
           have inc := pow_le_pow_left₀ hδ.le ((mem_filter.mp hv).2.le) 2
           simpa only [pow_succ] using mul_le_mul_of_nonneg_right inc (Nat.cast_nonneg (G.degree v))
         _ ≤ ∑ v, (G.degree v:ℝ)^3 :=
           sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
         _ ≤ _ := by exact_mod_cast moment
  have lc : 2*(C:ℝ) ≤ η*Λ^2 := by
    have eq : η*Λ = η+2*(C:ℝ) := by dsimp only [Λ]; field_simp <;> ring
    have lt := mul_le_mul_of_nonneg_left (show Λ ≤ Λ^2 by nlinarith only [mul_nonneg hΛ0.le (sub_nonneg.mpr hΛ)]) he.le
    linarith only [eq,lt,he]
  have loss : 2*S ≤ η*z^5 := by
    apply le_of_mul_le_mul_left (a := δ^2) _ (sq_pos_of_pos hδ)
    have h := mul_le_mul_of_nonneg_right lc (pow_nonneg hz.le 9)
    rw [← z3] at high
    dsimp only [δ] at high ⊢
    nlinarith only [h,high]
  obtain ⟨H,sub,hd,hcount⟩ := trim G δ hδ.le
  refine ⟨H,sub,fun v => (hd v).trans_eq (by rw [← z2]),?_⟩
  have ed : (G.edgeFinset.card:ℝ) ≤ H.edgeFinset.card+S := by
    dsimp only [S,X]
    exact_mod_cast hcount
  rw [← z5]
  linarith only [ed,loss]

end E713TripleMoment

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro s P trip η he
  obtain ⟨C,bound⟩ := E713TripleMoment.cubic P trip
  obtain ⟨Λ,hΛ,trim⟩ := E713TripleMoment.cap_of_cubic C η he
  refine ⟨Λ,hΛ,?_⟩
  intro n G free
  apply trim n G
  simpa only [Fintype.card_fin] using bound (Fin n) G free
