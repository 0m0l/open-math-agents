import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1

/-!
The sharp upper bound for iterated substitutions at a cone apex. In a
single normalized degree band, every macroscopic subset supports many
one-root link cliques. Fill the highest level first. Its extension set
has positive density and so can receive another copy of all lower levels.
Both the depth and the level sizes are arbitrary finite parameters.
-/

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713Band

/-- Excess average degree in a capped graph gives a linear-sized set whose
degrees exceed the critical scale by half the original margin. -/
lemma high_vertices (η Λ : ℝ) (he : 0<η) (hc : 0<Λ) :
    ∃ R : ℕ, 0<R ∧ ∀ (n : ℕ), 0<n → ∀ G : SimpleGraph (Fin n),
      (∀ v, (G.degree v : ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ)) →
      (1+η)*(n:ℝ)^(5/3:ℝ) < 2*(G.edgeFinset.card:ℝ) →
      ∃ A : Finset (Fin n), n ≤ R*A.card ∧
        ∀ v ∈ A, (1+η/2)*(n:ℝ)^(2/3:ℝ) ≤ (G.degree v:ℝ) := by
  let R := ⌈2*Λ/η⌉₊+1
  refine ⟨R,by dsimp [R]; omega,?_⟩
  intro n hn G cap dense
  let z := (n:ℝ)^(2/3:ℝ)
  let a := 1+η/2
  let A := univ.filter (fun v => a*z ≤ (G.degree v:ℝ))
  have hz : 0<z := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have ha : 0<a := by dsimp [a]; positivity
  have p : (n:ℝ)^(5/3:ℝ) = (n:ℝ)*z := by
    dsimp [z]
    rw [show (5/3:ℝ)=1+2/3 by norm_num,Real.rpow_add (Nat.cast_pos.mpr hn),Real.rpow_one]
  have hand : ∑ v, (G.degree v:ℝ) = 2*(G.edgeFinset.card:ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have upper : ∑ v, (G.degree v:ℝ) ≤ (n:ℝ)*(a*z)+(A.card:ℝ)*(Λ*z) := by
    calc _ ≤ ∑ v, (a*z + if v ∈ A then Λ*z else 0) := by
           apply sum_le_sum
           intro v _
           by_cases h : v ∈ A
           · rw [if_pos h]
             linarith only [cap v,mul_nonneg ha.le hz.le]
           · rw [if_neg h,add_zero]
             exact le_of_not_ge (fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩))
         _ = _ := by rw [sum_add_distrib,← sum_filter]; simp
  have key : (n:ℝ)*(η/2) ≤ (A.card:ℝ)*Λ := by
    apply le_of_mul_le_mul_right (a := z) _ hz
    rw [p,← hand] at dense
    dsimp only [a] at upper
    linarith only [dense,upper]
  have rb : 2*Λ/η ≤ (R:ℝ) := by
    have u := Nat.le_ceil (2*Λ/η)
    dsimp only [R]
    push_cast
    linarith
  have hR := (div_le_iff₀ he).mp rb
  have mult := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α:=ℝ) A.card)
  have norm : (n:ℝ) ≤ (R:ℝ)*A.card := by
    apply le_of_mul_le_mul_right (a := η) _ he
    linarith only [key,mult]
  exact ⟨A,by exact_mod_cast norm,fun _ h => (mem_filter.mp h).2⟩

end E713Band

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


namespace E713TripleMoment

/-- A set of at least s vertices in a free host must contain a light
triple. Otherwise Hall's theorem supplies the complete expansion. -/
lemma light_in {s : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (free : (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ b=Sum.inr (e,k) ∧ i ∈ e.val)).Free G)
    (X : Finset V) (hX : s ≤ X.card) :
    ∃ T ∈ X.powersetCard 3, (univ.filter (fun v => ∀ u ∈ T, G.Adj u v)).card < s+2^s*3 := by
  by_contra! allHigh
  have hsize : Fintype.card (Fin s) ≤ Fintype.card X := by simpa using hX
  let inc := (Function.Embedding.nonempty_of_card_le hsize).some
  let f : Fin s ↪ V := inc.trans (Function.Embedding.subtype (fun v => v ∈ X))
  apply free
  apply heavy_embed G (fun e => e.card=3) f
  intro e he
  let T := e.map f
  have hT : T ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact (inc i).property,by simp [T,he]⟩
  have h := allHigh T hT
  simpa only [T,forall_mem_map] using h

lemma swap_nbrs {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    let W := fun T : Finset V => univ.filter (fun v => ∀ u ∈ T, G.Adj u v)
    A ⊆ W B ↔ B ⊆ W A := by
  intro W
  have part (S T : Finset V) (h : S ⊆ W T) : T ⊆ W S := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,fun u hu => ((mem_filter.mp (h hu)).2 v hv).symm⟩
  exact ⟨part _ _,part _ _⟩

/-- The cubic moment of all triple codegrees is O(n³), even without a
degree cap. Count light triples inside common neighborhoods and interchange
the two triples. -/
lemma cubic_codegree (s : ℕ) : ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ b=Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
    let W := fun T : Finset (Fin n) => univ.filter (fun v => ∀ u ∈ T, G.Adj u v)
    ∑ T ∈ univ.powersetCard 3, (W T).card^3 ≤ C*n^3 := by
  let r := max s 3
  let M := s+2^s*3
  refine ⟨48*(r.choose 3*M^3+r^3+1),?_⟩
  intro n G free W
  let L (T : Finset (Fin n)) := (W T).card < M
  let Y := (univ : Finset (Fin n)).powersetCard 3
  let S := Y.filter L
  let inside (T) := ((W T).powersetCard 3).filter L
  have swap (A B : Finset (Fin n)) (h : A ⊆ W B) : B ⊆ W A := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,fun u hu => ((mem_filter.mp (h hu)).2 v hv).symm⟩
  have eq (T) : inside T = S.filter (fun Q => T ⊆ W Q) := by
    ext Q
    simp only [inside,S,Y,mem_filter,mem_powersetCard,subset_univ,true_and]
    exact ⟨fun h => ⟨⟨h.1.2,h.2⟩,swap Q T h.1.1⟩,
      fun h => ⟨⟨swap T Q h.2,h.1.1⟩,h.1.2⟩⟩
  have ground (Q) : Y.filter (fun T => T ⊆ W Q) = (W Q).powersetCard 3 := by
    ext T
    simp [Y,and_comm]
  have sum : ∑ T ∈ Y, (inside T).card ≤ M^3*n^3 := by
    calc _ = ∑ T ∈ Y, ∑ Q ∈ S, if T ⊆ W Q then 1 else 0 := by simp only [eq,card_filter]
         _ = ∑ Q ∈ S, (Y.filter (fun T => T ⊆ W Q)).card := by rw [sum_comm]; simp only [card_filter]
         _ ≤ ∑ _Q ∈ S, M^3 := by
           apply sum_le_sum
           intro Q h
           rw [ground,card_powersetCard]
           exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ((mem_filter.mp h).2 : L Q).le 3)
         _ ≤ _ := by
           have cardS : S.card ≤ n^3 := (card_filter_le ..).trans (by simp [Y,Nat.choose_le_pow])
           simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm (S.card)] using Nat.mul_le_mul_left (M^3) cardS
  have yN : Y.card ≤ n^3 := by simp [Y,Nat.choose_le_pow]
  have bound (T) : (W T).card^3 ≤ 48*(r.choose 3*(inside T).card+r^3+1) := by
    have h := cover_count (W T) r (le_max_right ..) L (fun X hx => by
      obtain ⟨Q,mem,low⟩ := light_in G free X ((le_max_left ..).trans (mem_powersetCard.mp hx).2.ge)
      refine ⟨Q,mem,?_⟩
      dsimp only [L,W,M]
      convert! low using 1 <;> congr!)
    convert! (cube_le_choose _).trans (Nat.mul_le_mul_left 48 (Nat.add_le_add_right h 1)) using 1 <;> congr!
  calc _ ≤ ∑ T ∈ Y, 48*(r.choose 3*(inside T).card+r^3+1) := sum_le_sum (fun T _ => bound T)
       _ = 48*(r.choose 3*(∑ T ∈ Y,(inside T).card)+(r^3+1)*Y.card) := by
         simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id]
         ring
       _ ≤ 48*(r.choose 3*(M^3*n^3)+(r^3+1)*n^3) :=
         Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ sum) (Nat.mul_le_mul_left _ yN))
       _ = _ := by ring

end E713TripleMoment

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713Triple

/-- Fixing every branch coordinate except i leaves at most b choices for i. -/
private lemma fiber_count {s : ℕ} {V : Type} [Fintype V] (i : Fin s)
    (U : Finset (Fin s → V)) (B : ({j : Fin s // j ≠ i} → V) → Finset V) (b : ℕ)
    (size : ∀ z, (B z).card ≤ b)
    (cover : ∀ f ∈ U, f i ∈ B (fun j => f j.val)) :
    U.card ≤ (Fintype.card V)^(s-1)*b := by
  let φ := Equiv.funSplitAt i V
  let C (z : {j : Fin s // j ≠ i} → V) := (B z).image (fun v => φ.symm (v,z))
  have hs : U ⊆ univ.biUnion C := by
    intro f hf
    refine mem_biUnion.mpr ⟨fun j => f j.val, mem_univ _, mem_image.mpr ⟨f i,cover f hf,?_⟩⟩
    exact φ.symm_apply_apply f
  have bd (z) : (C z).card ≤ b := card_image_le.trans (size z)
  have hn : Fintype.card {j : Fin s // j ≠ i} = s-1 := by simp
  calc U.card ≤ (univ.biUnion C).card := card_le_card hs
       _ ≤ ∑ z, (C z).card := card_biUnion_le
       _ ≤ ∑ _z : {j : Fin s // j ≠ i} → V, b := sum_le_sum (fun z _ => bd z)
       _ = _ := by simp [hn]

/-- An unintended incidence with a witness restricts an extra coordinate to
the common neighborhood itself or to a neighbor of one of its vertices. -/
private lemma one_bad {s : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (e : Finset (Fin s)) (i : Fin s) (hi : i ∉ e) (L D : ℕ)
    (maxdeg : ∀ v, G.degree v ≤ D) :
    let W := fun (f : Fin s → V) => univ.filter (fun w => ∀ j ∈ e, G.Adj (f j) w)
    (univ.filter (fun f : Fin s → V => (W f).card ≤ L ∧
      (f i ∈ W f ∨ ∃ w ∈ W f, G.Adj w (f i)))).card ≤
      (Fintype.card V)^(s-1)*(L*(D+1)) := by
  intro W
  let T (z : {j : Fin s // j ≠ i} → V) := univ.filter (fun w =>
    ∀ (j : Fin s) (hj : j ∈ e), G.Adj (z ⟨j,fun eq => hi (eq ▸ hj)⟩) w)
  let B (z : {j : Fin s // j ≠ i} → V) := if (T z).card ≤ L
    then T z ∪ (T z).biUnion (fun v => G.neighborFinset v) else ∅
  apply fiber_count i _ B
  · intro z
    dsimp only [B]
    split_ifs with hz
    · calc _ ≤ (T z).card + ((T z).biUnion (fun v => G.neighborFinset v)).card := card_union_le _ _
           _ ≤ (T z).card + ∑ v ∈ T z, (G.neighborFinset v).card :=
             Nat.add_le_add_left card_biUnion_le _
           _ ≤ (T z).card + ∑ _v ∈ T z, D :=
             Nat.add_le_add_left (sum_le_sum (fun v _ => by simpa using maxdeg v)) _
           _ = (T z).card * (D+1) := by simp [Nat.mul_add,add_comm]
           _ ≤ _ := Nat.mul_le_mul_right _ hz
    · simp
  · intro f hf
    obtain ⟨hl,h⟩ := (mem_filter.mp hf).2
    have eq : T (fun j => f j.val) = W f := rfl
    dsimp only [B]
    rw [eq,if_pos hl]
    rcases h with h | ⟨v,hv,adj⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,(G.mem_neighborFinset _ _).mpr adj⟩)

/-- Separate three private witnesses on each triple. The proof applies to
any family of three-element sets, including those which overlap in a pair. -/
lemma private_witnesses {s : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (P : Finset (Fin s) → Prop) (triple : ∀ e, P e → e.card = 3)
    (D L : ℕ) (maxdeg : ∀ v, G.degree v ≤ D) (U : Finset (Fin s → V)) :
    let W := fun (f : Fin s → V) (e : Finset (Fin s)) =>
      univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)
    (∀ f ∈ U, Function.Injective f ∧ ∀ e, P e → 3 ≤ (W f e).card ∧ (W f e).card ≤ L) →
    (2^s*s)*(Fintype.card V)^(s-1)*(L*(D+1)) < U.card →
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)) ⊑ G := by
  intro W good many
  let bad (e : Finset (Fin s)) (i : Fin s) := if i ∈ e then ∅ else
    univ.filter (fun f : Fin s → V => (W f e).card ≤ L ∧
      (f i ∈ W f e ∨ ∃ w ∈ W f e, G.Adj w (f i)))
  let E := (univ : Finset (Finset (Fin s))).filter P
  let allBad := E.biUnion (fun e => univ.biUnion (bad e))
  have bound (e i) : (bad e i).card ≤ (Fintype.card V)^(s-1)*(L*(D+1)) := by
    dsimp only [bad]
    split_ifs with hi
    · simp
    · exact one_bad G e i hi L D maxdeg
  have hE : E.card ≤ 2^s := by simpa using (card_le_univ E)
  have total : allBad.card ≤ (2^s*s)*(Fintype.card V)^(s-1)*(L*(D+1)) := by
    calc _ ≤ ∑ e ∈ E, (univ.biUnion (bad e)).card := card_biUnion_le
         _ ≤ ∑ e ∈ E, ∑ i, (bad e i).card := sum_le_sum (fun _ _ => card_biUnion_le)
         _ ≤ ∑ _e ∈ E, ∑ _i : Fin s, (Fintype.card V)^(s-1)*(L*(D+1)) :=
           sum_le_sum (fun e _ => sum_le_sum (fun i _ => bound e i))
         _ = E.card*(s*((Fintype.card V)^(s-1)*(L*(D+1)))) := by simp
         _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_right (s*((Fintype.card V)^(s-1)*(L*(D+1)))) hE
  obtain ⟨f,hf,nobad⟩ : ∃ f ∈ U, f ∉ allBad := by
    by_contra! h
    exact (not_lt_of_ge (card_le_card h)) (total.trans_lt many)
  obtain ⟨inj,counts⟩ := good f hf
  have clean (e : {e : Finset (Fin s) // P e}) (i) (out : i ∉ e.val) (w) (hw : w ∈ W f e.val) :
      f i ≠ w ∧ ¬ G.Adj w (f i) := by
    have no : f ∉ bad e.val i := fun h => nobad (mem_biUnion.mpr
      ⟨e.val,mem_filter.mpr ⟨mem_univ _,e.property⟩,mem_biUnion.mpr ⟨i,mem_univ _,h⟩⟩)
    dsimp only [bad] at no
    rw [if_neg out] at no
    have ban : ¬(f i ∈ W f e.val ∨ ∃ v ∈ W f e.val, G.Adj v (f i)) :=
      fun h => no (mem_filter.mpr ⟨mem_univ _,(counts e.val e.property).2,h⟩)
    exact ⟨fun eq => ban (Or.inl (eq ▸ hw)),fun adj => ban (Or.inr ⟨w,hw,adj⟩)⟩
  have choose (e : {e : Finset (Fin s) // P e}) : Nonempty (Fin 3 ↪ ↥(W f e.val)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using (counts e.val e.property).1
  let g (e : {e : Finset (Fin s) // P e}) := (choose e).some
  have incid (e : {e : Finset (Fin s) // P e}) (k : Fin 3) (i) (hi : i ∈ e.val) :
      G.Adj (f i) (g e k).val := (mem_filter.mp (g e k).property).2 i hi
  have apart (e : {e : Finset (Fin s) // P e}) (k : Fin 3) (i) : f i ≠ (g e k).val := by
    by_cases hi : i ∈ e.val
    · exact (incid e k i hi).ne
    · exact (clean e i hi _ (g e k).property).1
  have sep (e e' : {e : Finset (Fin s) // P e}) (k k' : Fin 3)
      (eq : (g e k).val = (g e' k').val) : e = e' := by
    apply Subtype.ext
    apply eq_of_subset_of_card_le _ (le_of_eq ((triple _ e'.property).trans (triple _ e.property).symm))
    intro i hi
    by_contra out
    have adj := (incid e k i hi).symm
    rw [eq] at adj
    exact (clean e' i out _ (g e' k').property).2 adj
  let map := Sum.elim f (fun (p : {e : Finset (Fin s) // P e} × Fin 3) => (g p.1 p.2).val)
  have one : Function.Injective map := by
    rintro (i|⟨e,k⟩) (j|⟨e',k'⟩) h
    · exact congrArg Sum.inl (inj h)
    · exact (apart e' k' i h).elim
    · exact (apart e k j h.symm).elim
    · obtain rfl := sep e e' k k' h
      exact congrArg (fun l => Sum.inr (e,l)) ((g e).injective (Subtype.ext h))
  refine ⟨⟨⟨map,?_⟩,one⟩⟩
  intro u v adj
  rcases adj.2 with ⟨i,e,k,rfl,rfl,hi⟩ | ⟨i,e,k,rfl,rfl,hi⟩
  · exact incid e k i hi
  · exact (incid e k i hi).symm

end E713Triple

namespace E713TripleCount

/-- Fix a witness. The three coordinates on its triple must lie among its
neighbors, while all remaining coordinates are arbitrary. -/
private lemma at_witness {s n : ℕ} (G : SimpleGraph (Fin n)) (e : Finset (Fin s))
    (he : e.card = 3) (v : Fin n) :
    (univ.filter (fun f : Fin s → Fin n => ∀ i ∈ e, G.Adj (f i) v)).card =
      (G.degree v)^3*n^(s-3) := by
  let N (i : Fin s) := if i ∈ e then G.neighborFinset v else univ
  have eq : univ.filter (fun f : Fin s → Fin n => ∀ i ∈ e, G.Adj (f i) v) = Fintype.piFinset N := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ e
      · simpa [N,hi] using (h i hi).symm
      · simp [N,hi]
    · intro h i hi
      have hi' : G.Adj v (f i) := by simpa [N,hi] using h i
      exact hi'.symm
  rw [eq,Fintype.card_piFinset]
  have per (i : Fin s) : (N i).card = if i ∈ e then G.degree v else n := by
    by_cases h : i ∈ e <;> simp [N,h]
  simp_rw [per]
  rw [prod_ite,filter_mem_eq_inter,← sdiff_eq_filter]
  simp [card_sdiff_of_subset (subset_univ e),he]

private lemma tuple_mass {s n : ℕ} (G : SimpleGraph (Fin n)) (e : Finset (Fin s)) (he : e.card = 3) :
    (∑ f : Fin s → Fin n, (univ.filter (fun v => ∀ i ∈ e, G.Adj (f i) v)).card) =
      n^(s-3)*∑ v, (G.degree v)^3 := by
  simp only [card_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← card_filter,mul_comm]
  exact at_witness G e he v

/-- A positive density of copies with at least three witnesses per triple
retains half its density after imposing a fixed upper codegree cutoff. -/
lemma bounded_tuples (s k C : ℕ) :
    ∃ L : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (P : Finset (Fin s) → Prop),
      (∀ e, P e → e.card = 3) → (∑ v, (G.degree v)^3) ≤ C*n^3 →
      ∀ U : Finset (Fin s → Fin n), n^s ≤ k*U.card →
      (∀ f ∈ U, Function.Injective f ∧ ∀ e, P e →
        3 ≤ (univ.filter (fun v => ∀ i ∈ e, G.Adj (f i) v)).card) →
      ∃ A : Finset (Fin s → Fin n), n^s ≤ (2*k)*A.card ∧
        ∀ f ∈ A, Function.Injective f ∧
          ∀ e, P e → let W := univ.filter (fun v => ∀ i ∈ e, G.Adj (f i) v)
                     3 ≤ W.card ∧ W.card ≤ L := by
  let M := 2^s*C
  let L := 2*k*M+1
  refine ⟨L,?_⟩
  intro n G P trip mom U many good
  let E := (univ : Finset (Finset (Fin s))).filter P
  let W (f : Fin s → Fin n) (e : Finset (Fin s)) := univ.filter (fun v => ∀ i ∈ e, G.Adj (f i) v)
  let bad (e : Finset (Fin s)) := univ.filter (fun f : Fin s → Fin n => L < (W f e).card)
  let union := E.biUnion bad
  have each (e) (he : e ∈ E) : L*(bad e).card ≤ C*n^s := by
    have t := trip e (mem_filter.mp he).2
    have se : 3 ≤ s := by simpa [t] using card_le_univ e
    calc _ = ∑ _f ∈ bad e, L := by simp [mul_comm]
         _ ≤ ∑ f ∈ bad e, (W f e).card := sum_le_sum (fun f hf => ((mem_filter.mp hf).2 : L < (W f e).card).le)
         _ ≤ ∑ f, (W f e).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
         _ = n^(s-3)*∑ v, (G.degree v)^3 := tuple_mass G e t
         _ ≤ n^(s-3)*(C*n^3) := Nat.mul_le_mul_left _ mom
         _ = _ := by calc _ = C*(n^(s-3)*n^3) := by ring
                     _ = _ := by rw [← pow_add,Nat.sub_add_cancel se]
  have mass : L*union.card ≤ M*n^s := by
    calc _ ≤ L*∑ e ∈ E, (bad e).card := Nat.mul_le_mul_left _ card_biUnion_le
         _ = ∑ e ∈ E, L*(bad e).card := mul_sum ..
         _ ≤ ∑ _e ∈ E, C*n^s := sum_le_sum each
         _ ≤ _ := by
           have cardE : E.card ≤ 2^s := by simpa using card_le_univ E
           simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,M,mul_assoc] using Nat.mul_le_mul_right (C*n^s) cardE
  let A := U \ union
  have cut : 2*k*union.card ≤ n^s := by
    by_cases h : 0<M
    · refine Nat.le_of_mul_le_mul_right ?_ h
      calc _ ≤ L*union.card := by
             dsimp only [L]
             rw [add_mul]; nlinarith only [Nat.zero_le union.card]
           _ ≤ M*n^s := mass
           _ = _ := mul_comm ..
    · have zero : M=0 := by omega
      simp [L,zero] at mass
      simp [mass]
  refine ⟨A,?_,?_⟩
  · have parts : U.card ≤ A.card+union.card := by
      have := le_card_sdiff union U
      dsimp only [A]
      omega
    have times := Nat.mul_le_mul_left k parts
    nlinarith only [times,many,cut]
  · intro f hf
    obtain ⟨hU,hout⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨inj,low⟩ := good f hU
    refine ⟨inj,fun e he => ⟨low e he,?_⟩⟩
    exact le_of_not_gt (fun hh => hout (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,
      mem_filter.mpr ⟨mem_univ _,hh⟩⟩))

lemma cap_moment (Λ : ℝ) (hΛ : 0<Λ) (n : ℕ) (G : SimpleGraph (Fin n))
    (hd : ∀ v, (G.degree v:ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ)) :
    (∑ v, (G.degree v)^3) ≤ ⌈Λ^3⌉₊*n^3 := by
  have powN : ((n:ℝ)^(2/3:ℝ))^3=(n:ℝ)^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  have per (v) : (G.degree v:ℝ)^3 ≤ (⌈Λ^3⌉₊:ℝ)*(n:ℝ)^2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (hd v) 3
    rw [mul_pow,powN] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _))
  have sum := sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin n))) => per v)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have total : (∑ v, (G.degree v:ℝ)^3) ≤ (⌈Λ^3⌉₊:ℝ)*(n:ℝ)^3 := by linarith only [sum]
  exact_mod_cast total

end E713TripleCount

namespace E713RootCount

private lemma swap {I J : Type} (A : Finset I) (B : Finset J) (p : I→J→Prop) :
    (∑ x ∈ A, (B.filter (p x)).card) = ∑ y ∈ B, (A.filter (fun x => p x y)).card := by
  simp only [card_filter]; exact sum_comm

/-- Three incidence identities for a family of rows, excluding the diagonal
when two rows are counted. -/
lemma incidences {I V : Type} [DecidableEq I] [DecidableEq V] (A : Finset I) (Z : Finset V)
    (S : I → Finset V) (sub : ∀ x ∈ A, S x ⊆ Z) :
    let d := fun v => (A.filter (fun x => v∈S x)).card
    let w := fun e : Finset V => (A.filter (fun x => e ⊆ S x)).card
    let m := fun x y => if x=y then 0 else (S x ∩ S y).card
    let err := fun x => ∑ e ∈ (S x).powersetCard 2, if 3≤w e then w e else 0
    (∑ x ∈ A, (S x).card) = (∑ v ∈ Z, d v) ∧
    (∑ x ∈ A, ∑ y ∈ A, m x y)+(∑ x ∈ A, (S x).card) = (∑ v ∈ Z, (d v)^2) ∧
    (∀ x ∈ A, (∑ y ∈ A, (m x y).choose 2) ≤ (S x).card.choose 2+err x) ∧
    (∑ x ∈ A, err x) = (∑ e ∈ Z.powersetCard 2, if 3≤w e then (w e)^2 else 0) := by
  intro d w m err
  have restricted {B : Finset V} (h : B ⊆ Z) : Z.filter (·∈B) = B := by ext; simp +contextual [h]
  have powers {B : Finset V} (ss : B ⊆ Z) :
      (Z.powersetCard 2).filter (· ⊆ B) = B.powersetCard 2 := by
    ext e
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨t.1.trans ss,t.2⟩,t.1⟩⟩
  have allrows : (∑ x ∈ A, (S x).card) = (∑ v ∈ Z, d v) := by
    calc _ = ∑ x ∈ A, (Z.filter (·∈S x)).card := sum_congr rfl (fun x hx => by rw [restricted (sub x hx)])
         _ = _ := by convert! swap A Z (fun x v => v∈S x) using 1 <;> congr!
  have diag (x y) : (S x ∩ S y).card = m x y+if x=y then (S x).card else 0 := by
    by_cases h : x=y <;> simp [m,h]
  have both : ∑ p ∈ A×ˢA, (S p.1 ∩ S p.2).card = ∑ v ∈ Z, (d v)^2 := by
    calc _ = ∑ p ∈ A×ˢA, (Z.filter (fun v => v∈S p.1 ∩ S p.2)).card := by
           apply sum_congr rfl; intro p hp; rw [restricted (inter_subset_left.trans (sub _ (mem_product.mp hp).1))]
         _ = ∑ v ∈ Z, ((A×ˢA).filter (fun p => v∈S p.1 ∩ S p.2)).card := by
           convert! swap (A×ˢA) Z (fun p v => v∈S p.1 ∩ S p.2) using 1 <;> congr!
         _ = _ := by
           apply sum_congr rfl
           intro v _
           have eq : (A×ˢA).filter (fun p => v∈S p.1 ∩ S p.2) =
               (A.filter (fun x => v∈S x)) ×ˢ (A.filter (fun x => v∈S x)) := by
             ext p; simp [and_comm,and_left_comm,and_assoc]
           rw [eq,card_product]; simp [d,sq]
  have byrow (x) (hx : x∈A) :
      (∑ y ∈ A, (S x ∩ S y).card) = (∑ y ∈ A, m x y)+(S x).card := by
    simp_rw [diag,sum_add_distrib]; simp [hx]
  rw [sum_product] at both
  have allpairs : (∑ x ∈ A, ∑ y ∈ A, m x y)+(∑ x ∈ A, (S x).card) = (∑ v ∈ Z,(d v)^2) := by
    rw [← sum_add_distrib,← both]
    exact sum_congr rfl (fun x hx => (byrow x hx).symm)
  refine ⟨allrows,allpairs,?_,?_⟩
  · intro x hx
    let B := (S x).powersetCard 2
    have hit (y) : B.filter (fun e => e ⊆ S y) = (S x ∩ S y).powersetCard 2 := by
      ext e; simp only [B,mem_filter,mem_powersetCard,subset_inter_iff]
      tauto
    have sw : ∑ y ∈ A, ((S x ∩ S y).card).choose 2 = ∑ e ∈ B, w e := by
      calc _ = ∑ y ∈ A, (B.filter (fun e => e ⊆ S y)).card := sum_congr rfl (fun y _ => by rw [hit,card_powersetCard])
           _ = _ := by convert! swap A B (fun y e => e ⊆ S y) using 1 <;> congr!
    have each (y) : ((S x ∩ S y).card).choose 2 = (m x y).choose 2+if x=y then (S x).card.choose 2 else 0 := by
      by_cases h : x=y <;> simp [m,h]
    simp_rw [each,sum_add_distrib] at sw
    simp only [sum_ite_eq,if_pos hx] at sw
    have bound : (∑ e ∈ B, w e) ≤ 2*(S x).card.choose 2+err x := by
      have one (e) : w e ≤ 2+if 3≤w e then w e else 0 := by split_ifs <;> omega
      have tot := sum_le_sum (s:=B) (fun e _ => one e)
      rwa [sum_add_distrib,sum_const,nsmul_eq_mul,show B.card=(S x).card.choose 2 from card_powersetCard ..,mul_comm] at tot
    omega
  · let E := Z.powersetCard 2
    have count (x) (hx : x∈A) : err x = ∑ e ∈ E, if e⊆S x then (if 3≤w e then w e else 0) else 0 := by
      rw [← sum_filter,powers (sub x hx)]
    calc _ = ∑ x ∈ A, ∑ e ∈ E, if e⊆S x then (if 3≤w e then w e else 0) else 0 := sum_congr rfl count
         _ = _ := by
           rw [sum_comm]
           apply sum_congr rfl; intro e _
           by_cases h : 3≤w e
           · simp only [if_pos h]; rw [← sum_filter,sum_const,nsmul_eq_mul]; simp [w,sq]
           · simp [h]

end E713RootCount

namespace E713RootCount

private lemma choose2 (d : ℕ) : (d-1)*d = 2*d.choose 2 := by
  simpa [Nat.descFactorial_succ] using Nat.descFactorial_eq_factorial_mul_choose d 2

private lemma row_bound {I : Type} (A : Finset I) (f : I→ℕ) (d e : ℕ)
    (pairs : (∑ y ∈ A, (f y).choose 2) ≤ d.choose 2+e) :
    (∑ y ∈ A, (f y:ℝ)) ≤ A.card + Real.sqrt A.card*d + 2*Real.sqrt A.card*Real.sqrt e := by
  let v (y : I) : ℝ := ((f y-1:ℕ):ℝ)
  have minor (y) : v y^2 ≤ 2*((f y).choose 2:ℝ) := by
    dsimp only [v]
    exact_mod_cast (show (f y-1)^2 ≤ 2*(f y).choose 2 by
      rw [← choose2,sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have second := sum_le_sum (s:=A) (fun y _ => minor y)
  rw [← mul_sum] at second
  have pairR : (∑ y ∈ A, ((f y).choose 2:ℝ)) ≤ (d.choose 2:ℝ)+e := by exact_mod_cast pairs
  have maxpair : 2*(d.choose 2:ℝ) ≤ (d:ℝ)^2 := by
    exact_mod_cast (show 2*d.choose 2 ≤ d^2 by rw [← choose2,sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have var := sq_sum_le_card_mul_sum_sq (s:=A) (f:=v)
  have moment : (∑ y ∈ A, v y)^2 ≤ (A.card:ℝ)*((d:ℝ)^2+2*e) :=
    var.trans (mul_le_mul_of_nonneg_left (by linarith only [second,pairR,maxpair]) (Nat.cast_nonneg _))
  have rt := Real.le_sqrt_of_sq_le moment
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at rt
  have inner : Real.sqrt ((d:ℝ)^2+2*e) ≤ d+2*Real.sqrt e := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) e),mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Real.sqrt_nonneg e),Nat.cast_nonneg (α:=ℝ) e]
  have sum := sum_le_sum (s:=A) (fun y _ => show (f y:ℝ) ≤ 1+v y by
    dsimp only [v]; exact_mod_cast (by omega : f y ≤ 1+(f y-1)))
  rw [sum_add_distrib] at sum
  simp only [sum_const,nsmul_eq_mul,mul_one] at sum
  nlinarith only [sum,rt,mul_le_mul_of_nonneg_left inner (Real.sqrt_nonneg A.card)]

/-- A rowwise second-moment inequality. The error involves only pairs
contained in at least three rows. -/
lemma rooted {I V : Type} [DecidableEq I] [DecidableEq V] (A : Finset I) (Z : Finset V)
    (S : I → Finset V) (sub : ∀ x ∈ A, S x ⊆ Z) :
    let d := fun v => (A.filter (fun x => v∈S x)).card
    let w := fun e : Finset V => (A.filter (fun x => e ⊆ S x)).card
    let W := ∑ e ∈ Z.powersetCard 2, if 3≤w e then (w e:ℝ)^2 else 0
    (∑ v ∈ Z, ((d v:ℝ)^2-(1+Real.sqrt A.card)*(d v:ℝ))) ≤ (A.card:ℝ)^2+2*A.card*Real.sqrt W := by
  intro d w W
  let m := fun x y => if x=y then 0 else (S x ∩ S y).card
  let err := fun x => ∑ e ∈ (S x).powersetCard 2, if 3≤w e then w e else 0
  obtain ⟨rows,both,pair,error⟩ := incidences A Z S sub
  have rowsR : (∑ x ∈ A, ((S x).card:ℝ)) = ∑ v ∈ Z, (d v:ℝ) := by exact_mod_cast rows
  have bothR : (∑ x ∈ A, ∑ y ∈ A, (m x y:ℝ))+(∑ x ∈ A, ((S x).card:ℝ)) = ∑ v ∈ Z, (d v:ℝ)^2 := by exact_mod_cast both
  have errNat : (∑ x ∈ A, err x) = ∑ e ∈ Z.powersetCard 2, if 3≤w e then (w e)^2 else 0 := error
  have errR : (∑ x ∈ A, (err x:ℝ))=W := by
    have eq := congrArg (fun t : ℕ => (t:ℝ)) errNat
    push_cast [Nat.cast_ite] at eq
    exact eq
  have cs := sq_sum_le_card_mul_sum_sq (s:=A) (f:=fun x => Real.sqrt (err x:ℝ))
  simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)] at cs
  rw [errR] at cs
  have rt := Real.le_sqrt_of_sq_le cs
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at rt
  have one (x) (hx : x ∈ A) := row_bound A (m x) (S x).card (err x) (pair x hx)
  have total := sum_le_sum one
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at total
  rw [rowsR] at total bothR
  rw [sum_sub_distrib,← mul_sum]
  have last := mul_le_mul_of_nonneg_left rt (show 0 ≤ 2*Real.sqrt (A.card:ℝ) by positivity)
  have eq := congrArg (fun v : ℝ => v*Real.sqrt W) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) A.card))
  nlinarith only [total,bothR,last,eq]

end E713RootCount

namespace E713RootCount

lemma edge_root (n : ℕ) (G : SimpleGraph (Fin n)) (x : Fin n) (Z : Finset (Fin n)) :
    let d := fun v => ((G.neighborFinset x ∩ G.neighborFinset v).card:ℝ)
    let c := fun T : Finset (Fin n) => (univ.filter (fun w => ∀ v ∈ T, G.Adj v w)).card
    let W := ∑ e ∈ Z.powersetCard 2, if 3≤c (insert x e) then (c (insert x e):ℝ)^2 else 0
    (∑ v ∈ Z, ((d v)^2-(1+Real.sqrt (G.degree x))*(d v))) ≤ (G.degree x:ℝ)^2+2*(G.degree x:ℝ)*Real.sqrt W := by
  intro d c W
  let A := G.neighborFinset x
  let S (y : Fin n) := Z ∩ G.neighborFinset y
  have count := rooted A Z S (fun _ _ => inter_subset_left)
  dsimp only at count
  have size : A.card = G.degree x := G.card_neighborFinset_eq_degree x
  rw [size] at count
  have dv (v) (hv : v∈Z) : (A.filter (fun y => v∈S y)).card = (G.neighborFinset x ∩ G.neighborFinset v).card := by
    apply congrArg Finset.card; ext y
    simp [A,S,hv,G.adj_comm]
  have ew (e) (he : e∈Z.powersetCard 2) : (A.filter (fun y => e⊆S y)).card = c (insert x e) := by
    apply congrArg Finset.card; ext y
    simp only [A,S,mem_filter,mem_neighborFinset,mem_univ,true_and,forall_mem_insert,subset_inter_iff]
    have se := (mem_powersetCard.mp he).1
    simp only [se,true_and]
    constructor
    · rintro ⟨xy,h⟩
      exact ⟨xy,fun v hv => ((G.mem_neighborFinset _ _).mp (h hv)).symm⟩
    · rintro ⟨xy,h⟩
      exact ⟨xy,fun v hv => (G.mem_neighborFinset _ _).mpr (h v hv).symm⟩
  have wt : (∑ e ∈ Z.powersetCard 2, if 3≤(A.filter (fun y => e⊆S y)).card then ((A.filter (fun y => e⊆S y)).card:ℝ)^2 else 0)=W := by
    apply sum_congr rfl; intro e he; rw [ew e he]
  rw [wt] at count
  apply le_trans (le_of_eq ?_) count
  apply sum_congr rfl; intro v hv; rw [dv v hv]

end E713RootCount

namespace E713Strong

/-- Pigeonhole the normalized degrees in a fixed-width band. Its lower
endpoint b is above one and every retained degree is at most b squared. -/
lemma bands (a Λ : ℝ) (ha : 1<a) (hΛ : 0<Λ) :
    ∃ K : ℕ, 0<K ∧ ∀ {V : Type} (A : Finset V) (d : V→ℝ),
    (∀ v ∈ A, a≤d v ∧ d v≤Λ) → ∃ B ⊆ A, A.card ≤ K*B.card ∧
      ∃ b : ℝ, a≤b ∧ b≤Λ+a ∧ ∀ v ∈ B, b≤d v ∧ d v≤b^2 := by
  let w := a*(a-1)/2
  have hw : 0<w := by dsimp [w]; positivity
  let K := ⌈Λ/w⌉₊+1
  have hK : 0 < K := by dsimp [K]; omega
  refine ⟨K,hK,?_⟩
  intro V A d bounds
  by_cases empty : A=∅
  · subst A; exact ⟨∅,Subset.rfl,by simp,a,le_rfl,by linarith,by simp⟩
  have nonemptyA := nonempty_iff_ne_empty.mpr empty
  let tag (v : V) := ⌊(d v-a)/w⌋₊
  let cell (j : ℕ) := A.filter (fun v => tag v=j)
  have hwv (v) (hv : v∈A) : 0 ≤ (d v-a)/w := div_nonneg (sub_nonneg.mpr (bounds v hv).1) hw.le
  have maps (v) (hv : v∈A) : tag v∈range K := by
    have lim : (tag v:ℝ) ≤ Λ/w := (Nat.floor_le (hwv v hv)).trans (div_le_div_of_nonneg_right (by linarith only [(bounds v hv).2,ha]) hw.le)
    have capped : tag v≤⌈Λ/w⌉₊ := by exact_mod_cast lim.trans (Nat.le_ceil _)
    exact mem_range.mpr (Nat.lt_succ_of_le capped)
  obtain ⟨j,hj,largest⟩ := (range K).exists_max_image (fun k => (cell k).card) (nonempty_range_iff.mpr (by omega))
  refine ⟨cell j,filter_subset ..,?_,a+j*w,by linarith only [show 0≤(j:ℝ)*w by positivity],?_,?_⟩
  · calc A.card = ∑ t ∈ range K, (cell t).card := card_eq_sum_card_fiberwise maps
         _ ≤ ∑ _t ∈ range K, (cell j).card := sum_le_sum largest
         _ = _ := by simp
  · by_cases e : A.Nonempty
    · have nonempty : (cell j).Nonempty := by
        obtain ⟨v,hv⟩ := e
        have p : 0 < (cell (tag v)).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
        exact card_pos.mp (p.trans_le (largest _ (maps v hv)))
      obtain ⟨v,hv⟩ := nonempty
      obtain ⟨mem,eq⟩ := mem_filter.mp hv
      have fl := (le_div_iff₀ hw).mp (Nat.floor_le (hwv v mem))
      change (tag v:ℝ)*w ≤ d v-a at fl
      rw [eq] at fl
      linarith only [fl,(bounds v mem).2,ha]
    · exact (e nonemptyA).elim
  · intro v hv
    obtain ⟨mem,eq⟩ := mem_filter.mp hv
    have low := (le_div_iff₀ hw).mp (Nat.floor_le (hwv v mem))
    have up := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one ((d v-a)/w))
    change (tag v:ℝ)*w ≤ d v-a at low
    change d v-a < ((tag v:ℝ)+1)*w at up
    rw [eq] at low up
    refine ⟨by linarith,?_⟩
    have prod := mul_nonneg (show 0≤(j:ℝ)*w by positivity) (show 0≤2*a-1 by linarith)
    dsimp only [w] at up ⊢
    dsimp only [w] at prod
    nlinarith only [up,prod,sq_nonneg ((j:ℝ)*(a*(a-1)/2)),mul_nonneg (show 0≤a by linarith) (show 0≤a-1 by linarith)]

end E713Strong

namespace E713Strong

private lemma swap_card {I J : Type} (A : Finset I) (B : Finset J) (p : I → J → Prop) :
    ∑ i ∈ A, (B.filter (p i)).card = ∑ j ∈ B, (A.filter (fun i => p i j)).card := by
  simp only [card_filter]
  exact sum_comm

set_option maxHeartbeats 1500000 in
/-- Count rooted triples and triples with two different roots in either order. -/
lemma double_triples {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V] (X : Finset V) (S : I → Finset V) (sub : ∀ i, S i ⊆ X) :
    let E := X.powersetCard 3
    let W := fun T : Finset V => univ.filter (fun i => T ⊆ S i)
    let m := fun i j => if i=j then 0 else (S i ∩ S j).card
    (∑ T ∈ E, (W T).card) = ∑ i, (S i).card.choose 3 ∧
    (∑ T ∈ E, (W T).card^2) = (∑ i, ∑ j, (m i j).choose 3) + ∑ i, (S i).card.choose 3 := by
  intro E W m
  have restrict (B : Finset V) (ss : B ⊆ X) : E.filter (· ⊆ B) = B.powersetCard 3 := by
    ext t
    simp only [E,mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans ss,h.2⟩,h.1⟩⟩
  constructor
  · calc _ = ∑ i, (E.filter (· ⊆ S i)).card := by
           convert! swap_card E (univ : Finset I) (fun (t : Finset V) i => t ⊆ S i) using 1 <;> congr!
         _ = _ := sum_congr rfl (fun i _ => by rw [restrict _ (sub i),card_powersetCard])
  · have prod (T : Finset V) : ((W T) ×ˢ (W T)) = univ.filter (fun ij : I × I => T ⊆ S ij.1 ∩ S ij.2) := by
      ext p
      simp only [W,mem_product,mem_univ,mem_filter,true_and,subset_inter_iff]
    have diag (i) : ∑ j, ((S i ∩ S j).card).choose 3 = (∑ j, (m i j).choose 3)+(S i).card.choose 3 := by
      have term (j) : ((S i ∩ S j).card).choose 3 = (m i j).choose 3 + if i=j then (S i).card.choose 3 else 0 := by
        by_cases h : i=j
        · subst j; simp [m]
        · simp [m,h]
      simp_rw [term,sum_add_distrib]
      simp
    calc _ = ∑ T ∈ E, (univ.filter (fun ij : I × I => T ⊆ S ij.1 ∩ S ij.2)).card := by
           apply sum_congr rfl
           intro T _
           rw [← prod,card_product,sq]
         _ = ∑ ij : I × I, (E.filter (· ⊆ S ij.1 ∩ S ij.2)).card := by
           convert! swap_card E (univ : Finset (I × I)) (fun (t : Finset V) ij => t ⊆ S ij.1 ∩ S ij.2) using 1 <;> congr!
         _ = ∑ i, ∑ j, ((S i ∩ S j).card).choose 3 := by
           rw [Fintype.sum_prod_type]
           apply sum_congr rfl
           intro i _
           apply sum_congr rfl
           intro j _
           rw [restrict _ (inter_subset_left.trans (sub i)),card_powersetCard]
         _ = _ := by simp_rw [diag,sum_add_distrib]


set_option maxHeartbeats 1600000 in
/-- Double counting a triple with two common neighbors controls the
third moment of the off-diagonal pair codegrees. -/
lemma pair_cube (s : ℕ) : ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ b=Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
    let m := fun x y => if x=y then 0 else (G.neighborFinset x ∩ G.neighborFinset y).card
    (∑ x, ∑ y, (m x y)^3) ≤ C*n^3 := by
  obtain ⟨C0,all⟩ := E713TripleMoment.cubic_codegree s
  refine ⟨48*(C0+1),?_⟩
  intro n G free m
  let Y := (univ : Finset (Fin n)).powersetCard 3
  let c (T : Finset (Fin n)) := (univ.filter (fun w => ∀ v∈T,G.Adj v w)).card
  have cube := all n G free
  change ∑ T ∈ Y, c T^3 ≤ C0*n^3 at cube
  have count := (double_triples univ (fun i : Fin n => G.neighborFinset i) (fun _ => subset_univ _)).2
  have eq (T : Finset (Fin n)) : univ.filter (fun i => T⊆G.neighborFinset i) =
      univ.filter (fun w => ∀ v∈T,G.Adj v w) := by
    ext i; simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun s v h => ((G.mem_neighborFinset _ _).mp (s h)).symm,fun s v h => (G.mem_neighborFinset _ _).mpr (s v h).symm⟩
  dsimp only at count
  simp_rw [eq] at count
  have choose : (∑ x, ∑ y, (m x y).choose 3) ≤ C0*n^3 := by
    refine (Nat.le_add_right _ _).trans (count.symm.le.trans ((sum_le_sum ?_).trans cube))
    intro T _
    change c T^2 ≤ c T^3
    by_cases h : c T=0
    · simp [h]
    · exact Nat.pow_le_pow_right (by omega) (by omega)
  have sum := sum_le_sum (s:=univ) (fun x (_ : x∈(univ:Finset (Fin n))) =>
    sum_le_sum (s:=univ) (fun y _ => (show (m x y)^3 ≤ 48*((m x y).choose 3+1) from by
      let d := m x y
      by_cases h : d<3
      · change d^3 ≤ 48*(d.choose 3+1); interval_cases d <;> decide
      · have id := Nat.descFactorial_eq_factorial_mul_choose d 3
        change (d-2)*((d-1)*(d*1)) = 6*d.choose 3 at id
        change d^3 ≤ 48*(d.choose 3+1)
        have a : d ≤ 3*(d-2) := by omega
        have b : d ≤ 2*(d-1) := by omega
        have t := Nat.mul_le_mul_right d (Nat.mul_le_mul a b)
        nlinarith only [t,id])))
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at sum
  have size : n*n ≤ n^3 := by
    cases n with
    | zero => simp
    | succ n => nlinarith only [Nat.zero_le (n*n*(n+1)),Nat.zero_le n]
  nlinarith only [sum,choose,size]

set_option maxHeartbeats 1600000 in
/-- Lower bound the sum of pair codegrees on a band by the squared sum
of its degrees. The diagonal costs at most the sum of those degrees. -/
lemma pair_sum {n : ℕ} (hn : 0<n) (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (z b Λ : ℝ) (hz : 0<z) (z3 : z^3=n) (hb : 0≤b) (hΛ : 0≤Λ)
    (low : ∀ v ∈ B, b*z^2 ≤ (G.degree v:ℝ)) (cap : ∀ v, (G.degree v:ℝ) ≤ Λ*z^2) :
    let m := fun x y => if x=y then 0 else (G.neighborFinset x ∩ G.neighborFinset y).card
    b^2*(B.card:ℝ)^2*z ≤ (∑ x∈B, ∑ y∈B, (m x y:ℝ))+Λ*n*z^2 := by
  intro m
  let f (v : Fin n) := (B.filter (fun x => v∈G.neighborFinset x)).card
  obtain ⟨rows,both,_,_⟩ := E713RootCount.incidences B univ (fun i : Fin n => G.neighborFinset i) (fun _ _ => subset_univ _)
  simp only [card_neighborFinset_eq_degree] at rows both
  have rowsR : ∑ x ∈ B, (G.degree x:ℝ) = ∑ v, (f v:ℝ) := by exact_mod_cast rows
  have bothR : (∑ x ∈ B, ∑ y ∈ B, (m x y:ℝ)) + (∑ x ∈ B, (G.degree x:ℝ)) = ∑ v, (f v:ℝ)^2 := by exact_mod_cast both
  have cs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun v => (f v:ℝ))
  simp only [card_univ,Fintype.card_fin,← rowsR,← bothR] at cs
  have lo := sum_le_sum low
  have hi := sum_le_sum (s:=B) (fun v _ => cap v)
  simp only [sum_const,nsmul_eq_mul] at lo hi
  have sq := pow_le_pow_left₀ (show 0 ≤ (B.card:ℝ)*(b*z^2) by positivity) lo 2
  have bn : (B.card:ℝ) ≤ n := by exact_mod_cast (show B.card≤n by simpa using card_le_univ B)
  have upper := hi.trans (mul_le_mul_of_nonneg_right bn (show 0≤Λ*z^2 by positivity))
  apply le_of_mul_le_mul_right (a:=(n:ℝ)) _ (Nat.cast_pos.mpr hn)
  calc b^2*(B.card:ℝ)^2*z*n = ((B.card:ℝ)*(b*z^2))^2 := by rw [← z3]; ring
       _ ≤ _ := sq
       _ ≤ _ := cs
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg (α:=ℝ) n)]

end E713Strong

namespace E713Strong

/-- Maximizing the excess over a linear vertex charge gives a nonempty
induced subgraph with linear minimum degree. -/
lemma dense_core {n : ℕ} (hn : 0<n) (B : Finset (Fin n)) (R : SimpleGraph (Fin n))
    (ρ : ℝ) (hp : 0<ρ)
    (many : ρ*(n:ℝ)^2 ≤ (((B×ˢB).filter (fun p => R.Adj p.1 p.2)).card:ℝ)) :
    ∃ A ⊆ B, (ρ/4)*(n:ℝ) ≤ A.card ∧ ∀ x ∈ A, (ρ/4)*(n:ℝ) ≤ (A ∩ R.neighborFinset x).card := by
  let E (A : Finset (Fin n)) := (A×ˢA).filter (fun p => R.Adj p.1 p.2)
  let h := (ρ/2)*(n:ℝ)
  let score (A : Finset (Fin n)) : ℝ := (E A).card - h*A.card
  obtain ⟨A,hA,best⟩ := B.powerset.exists_max_image score ⟨B,mem_powerset.mpr Subset.rfl⟩
  have sub := mem_powerset.mp hA
  have pos : 0<score A := by
    have bn : (B.card:ℝ) ≤ n := by exact_mod_cast (show B.card≤n by simpa using card_le_univ B)
    have start := best B (mem_powerset.mpr Subset.rfl)
    have le := mul_le_mul_of_nonneg_left bn (show 0≤h by dsimp [h]; positivity)
    change ρ*(n:ℝ)^2 ≤ ((E B).card:ℝ) at many
    dsimp only [score,h] at start le ⊢
    nlinarith only [start,many,le,mul_pos hp (sq_pos_of_pos (Nat.cast_pos.mpr hn))]
  have minD (x) (hx : x∈A) : (ρ/4)*(n:ℝ) ≤ (A ∩ R.neighborFinset x).card := by
    let N := A ∩ R.neighborFinset x
    let C := A.erase x
    have cover : E A ⊆ (E C ∪ N.image (fun y => (x,y))) ∪ N.image (fun y => (y,x)) := by
      intro p hp
      obtain ⟨⟨ha,hb⟩,edge⟩ := (show (p.1∈A ∧ p.2∈A) ∧ R.Adj p.1 p.2 from
        ⟨mem_product.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
      by_cases l : p.1=x
      · apply mem_union_left; apply mem_union_right
        exact mem_image.mpr ⟨p.2,mem_inter.mpr ⟨hb,(R.mem_neighborFinset _ _).mpr (l ▸ edge)⟩,by simp [← l]⟩
      by_cases r : p.2=x
      · apply mem_union_right
        exact mem_image.mpr ⟨p.1,mem_inter.mpr ⟨ha,(R.mem_neighborFinset _ _).mpr (r ▸ edge.symm)⟩,by simp [← r]⟩
      apply mem_union_left; apply mem_union_left
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨l,ha⟩,mem_erase.mpr ⟨r,hb⟩⟩,edge⟩
    have cut := (card_le_card cover).trans (card_union_le _ _)
    have cnt : (E A).card ≤ (E C).card+2*N.card := by
      have l := card_union_le (E C) (N.image (fun y => (x,y)))
      have u := card_image_le (f:=fun y => (x,y)) (s:=N)
      have v := card_image_le (f:=fun y => (y,x)) (s:=N)
      omega
    have ec : C.card+1=A.card := card_erase_add_one hx
    have scoreA := best C (mem_powerset.mpr ((erase_subset ..).trans sub))
    dsimp only [score,h] at scoreA
    have a : (C.card:ℝ)+1=A.card := by exact_mod_cast ec
    have b : ((E A).card:ℝ) ≤ (E C).card+2*N.card := by exact_mod_cast cnt
    change _ ≤ (N.card:ℝ)
    nlinarith only [scoreA,b,congrArg (fun z : ℝ => (ρ/2)*(n:ℝ)*z) a]
  have nonempty : A.Nonempty := by
    by_contra! empty
    simp [empty,score,E] at pos
  obtain ⟨x,hx⟩ := nonempty
  exact ⟨A,sub,(minD x hx).trans (by exact_mod_cast card_le_card (inter_subset_left (s₂:=R.neighborFinset x))),minD⟩

end E713Strong

namespace E713Strong

/-- A cubic moment prevents the excess in a first moment from concentrating
on a vanishing set of large entries. -/
lemma above_threshold {I : Type} (B : Finset I) (v : I→ℝ) (κ z L : ℝ) (hk : 0≤κ) (hz : 0<z) (hL : 0<L)
    (hv : ∀ p∈B, 0≤v p) :
    (∑ p ∈ B, v p) ≤ κ*z*B.card + L*z*((B.filter (fun p => κ*z≤v p)).card:ℝ) + (∑ p ∈ B, (v p)^3)/(L*z)^2 := by
  have hp : 0 < L*z := mul_pos hL hz
  have per (p) (mem : p∈B) : v p ≤ κ*z+(if κ*z≤v p then L*z else 0)+(v p)^3/(L*z)^2 := by
    have pos : 0≤(v p)^3/(L*z)^2 := div_nonneg (pow_nonneg (hv p mem) _) (sq_nonneg _)
    by_cases strong : κ*z≤v p
    · rw [if_pos strong]
      by_cases big : v p ≤ L*z
      · linarith only [big,pos,mul_nonneg hk hz.le]
      · have sq := pow_le_pow_left₀ hp.le (le_of_not_ge big) 2
        have tail : v p ≤ (v p)^3/(L*z)^2 := by
          apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
          nlinarith only [mul_le_mul_of_nonneg_left sq (hv p mem)]
        linarith only [tail,hp,mul_nonneg hk hz.le]
    · rw [if_neg strong,add_zero]; linarith only [lt_of_not_ge strong,pos]
  have all := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,← sum_div] at all
  simpa only [nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using all

lemma dense_pairs {n : ℕ} (z Λ θ L g b : ℝ) (hz : 0<z) (z3 : z^3=n)
    (hΛ : 0≤Λ) (ht : 0<θ) (hL : 0<L) (hb : 0≤b) (hg : 0<g) (bgap : b+2*g≤b^2)
    (capcost : Λ≤θ*z^2) (B : Finset (Fin n)) (scale : 4*θ*(n:ℝ)^2 ≤ g*(B.card:ℝ)^2)
    (v : Fin n×Fin n→ℕ) (C : ℕ) (cut : (C:ℝ)≤θ*L^2)
    (cube : (∑ p ∈ B×ˢB, (v p:ℝ)^3) ≤ (C:ℝ)*(n:ℝ)^3)
    (low : b^2*(B.card:ℝ)^2*z ≤ (∑ p ∈ B×ˢB, (v p:ℝ))+Λ*n*z^2) :
    (θ/L)*(n:ℝ)^2 ≤ (((B×ˢB).filter (fun p => (b+g)*z≤(v p:ℝ))).card:ℝ) := by
  let E := (B×ˢB).filter (fun p => (b+g)*z≤(v p:ℝ))
  have tail : (∑ p ∈ B×ˢB, (v p:ℝ)^3)/(L*z)^2 ≤ θ*(n:ℝ)^2*z := by
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos hL hz))).mpr
    apply cube.trans
    calc (C:ℝ)*(n:ℝ)^3 ≤ θ*L^2*(n:ℝ)^3 := mul_le_mul_of_nonneg_right cut (by positivity)
         _ = _ := by rw [← z3]; ring
  have diag : Λ*n*z^2 ≤ θ*(n:ℝ)^2*z := by
    calc _ ≤ (θ*z^2)*n*z^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right capcost (by positivity)) (sq_nonneg _)
         _ = _ := by rw [← z3]; ring
  have upper := above_threshold (B×ˢB) (fun p => (v p:ℝ)) (b+g) z L (by positivity) hz hL (fun _ _ => Nat.cast_nonneg _)
  change _ ≤ (b+g)*z*((B×ˢB).card:ℝ)+L*z*E.card+_ at upper
  rw [card_product,Nat.cast_mul] at upper
  have bnd := mul_le_mul_of_nonneg_right bgap (show 0≤(B.card:ℝ)^2*z by positivity)
  have excess := mul_le_mul_of_nonneg_right scale hz.le
  change (θ/L)*(n:ℝ)^2 ≤ E.card
  apply le_of_mul_le_mul_right (a:=z*L) _ (mul_pos hz hL)
  have eq : θ/L*L=θ := div_mul_cancel₀ θ hL.ne'
  have norm := congrArg (fun u : ℝ => u*(n:ℝ)^2*z) eq
  nlinarith only [upper,low,bnd,excess,tail,diag,norm,mul_nonneg (show 0≤θ*(n:ℝ)^2 by positivity) hz.le]

end E713Strong

namespace E713Strong

set_option maxHeartbeats 1600000 in
/-- The cubic pair moment and a degree band supply a symmetric graph of
strong partners. On each of its edges the rooted codegree has positive excess. -/
lemma local_host (s r : ℕ) (a Λ : ℝ) (ha : 1<a) (hc : 0<Λ) :
    ∃ σ : ℝ, 0<σ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ b=Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
    (∀ v, (G.degree v : ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ)) →
    ∀ (B : Finset (Fin n)) (b : ℝ), a≤b → n≤r*B.card →
    (∀ v∈B, b*(n:ℝ)^(2/3:ℝ) ≤ (G.degree v:ℝ) ∧ (G.degree v:ℝ) ≤ b^2*(n:ℝ)^(2/3:ℝ)) →
    let d := fun x v => ((G.neighborFinset x ∩ G.neighborFinset v).card:ℝ)
    ∃ (A : Finset (Fin n)) (R : SimpleGraph (Fin n)), A ⊆ B ∧ σ*(n:ℝ) ≤ A.card ∧ ∀ x ∈ A,
      let W := A ∩ R.neighborFinset x
      σ*(n:ℝ) ≤ W.card ∧ ∀ v ∈ W, (a*(a-1)/4)*(n:ℝ)^(2/3:ℝ) ≤ (d x v)^2-(1+Real.sqrt (G.degree x))*(d x v) := by
  obtain ⟨C,moment⟩ := pair_cube s
  let g := a*(a-1)/2
  have hg : 0<g := by dsimp [g]; positivity
  let L0 := ((r+1:ℕ):ℝ)
  have h0' : 0<L0 := by dsimp [L0]; positivity
  let θ := g/(4*L0^2)
  have ht : 0<θ := div_pos hg (by positivity)
  let L := 1+C/θ
  have hL1 : 1≤L := by dsimp [L]; linarith only [div_nonneg (Nat.cast_nonneg (α:=ℝ) C) ht.le]
  have hL : 0<L := by linarith
  have cut : (C:ℝ) ≤ θ*L^2 := by
    have u : (C:ℝ)/θ ≤ L := by dsimp [L]; linarith
    have le := (div_le_iff₀ ht).mp u
    nlinarith only [le,mul_nonneg ht.le (mul_nonneg (show 0≤L-1 by linarith) hL.le)]
  let z (n : ℕ) := (n:ℝ)^(1/3:ℝ)
  have top : Tendsto z atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  refine ⟨(θ/L)/4,by positivity,?_⟩
  filter_upwards [top.eventually_ge_atTop 1,top.eventually_ge_atTop (Λ/θ),top.eventually_ge_atTop (2/g),eventually_gt_atTop 0] with n z1 zΛ zg hn
  intro G free cap B b ab sz band d
  have hz : 0<z n := by linarith
  have z2 : (z n)^2 = (n:ℝ)^(2/3:ℝ) := by
    dsimp only [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have z3 : (z n)^3 = (n:ℝ) := by
    dsimp only [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have deglo (v) (hv : v∈B) : b*(z n)^2 ≤ (G.degree v:ℝ) := z2 ▸ (band v hv).1
  have deghi (v) (hv : v∈B) : (G.degree v:ℝ) ≤ b^2*(z n)^2 := z2 ▸ (band v hv).2
  have hb : 0≤b := by linarith
  have gap : b+2*g ≤ b^2 := by
    dsimp only [g]
    nlinarith only [mul_nonneg (show 0≤b-a by linarith) (show 0≤b+a-1 by linarith)]
  have global : (n:ℝ) ≤ L0*B.card := by
    dsimp only [L0]
    exact_mod_cast sz.trans (Nat.mul_le_mul_right _ (Nat.le_succ r))
  have scale : 4*θ*(n:ℝ)^2 ≤ g*(B.card:ℝ)^2 := by
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) global 2
    rw [mul_pow] at sq
    have eq : 4*θ*L0^2=g := by dsimp only [θ]; field_simp
    nlinarith only [mul_le_mul_of_nonneg_left sq (show 0 ≤ 4*θ by positivity),congrArg (fun x : ℝ => x*(B.card:ℝ)^2) eq]
  let m (p : Fin n×Fin n) := if p.1=p.2 then 0 else (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
  have cube : (∑ p∈B×ˢB, (m p:ℝ)^3) ≤ (C:ℝ)*(n:ℝ)^3 := by
    have upper : (∑ p : Fin n×Fin n, (m p)^3) ≤ C*n^3 := by
      rw [Fintype.sum_prod_type]; exact moment n G free
    exact_mod_cast (sum_le_sum_of_subset_of_nonneg (subset_univ (B×ˢB)) (fun p _ _ => Nat.zero_le ((m p)^3))).trans upper
  have low := pair_sum hn G B (z n) b Λ hz z3 hb hc.le deglo (fun v => z2 ▸ cap v)
  have loss : Λ≤θ*(z n)^2 := by
    have h := (div_le_iff₀ ht).mp zΛ
    nlinarith only [h,mul_nonneg ht.le (mul_nonneg (show 0≤z n-1 by linarith) hz.le)]
  have total := dense_pairs (z n) Λ θ L g b hz z3 hc.le ht hL hb hg gap loss B scale m C cut cube
    (by rw [sum_product]; exact low)
  let R : SimpleGraph (Fin n) := {
    Adj := fun x y => (b+g)*z n ≤ (m (x,y):ℝ)
    symm := ⟨fun x y h => by
      have eq : m (x,y)=m (y,x) := by simp only [m,eq_comm,inter_comm (G.neighborFinset x) (G.neighborFinset y)]
      rwa [← eq]⟩
    loopless := ⟨fun x h => by
      have pos : 0 < (b+g)*z n := mul_pos (by linarith) hz
      simpa [m,not_le_of_gt pos] using h⟩ }
  have all : (θ/L)*(n:ℝ)^2 ≤ (((B×ˢB).filter (fun p => R.Adj p.1 p.2)).card:ℝ) := by
    convert! total using 1 <;> congr!
  obtain ⟨A,AB,largeA,minD⟩ := dense_core hn B R (θ/L) (div_pos ht hL) all
  refine ⟨A,R,AB,largeA,fun x hx => ⟨minD x hx,?_⟩⟩
  intro v hv
  have edge := (R.mem_neighborFinset _ _).mp (mem_inter.mp hv).2
  have ne := edge.ne
  have strong : (b+g)*z n ≤ d x v := by
    change _ ≤ (m (x,v):ℝ) at edge
    simpa only [m,if_neg ne,d] using edge
  have sqr : Real.sqrt (G.degree x) ≤ b*z n := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg hb hz.le,?_⟩
    simpa only [mul_pow] using deghi x (AB hx)
  have fine := (div_le_iff₀ hg).mp zg
  have extra : (g/2)*z n ≤ d x v-(1+Real.sqrt (G.degree x)) := by nlinarith only [strong,sqr,fine]
  have base : z n ≤ d x v := by
    have one : 1≤b+g := by linarith
    nlinarith only [strong,mul_le_mul_of_nonneg_right one hz.le]
  have both := mul_le_mul extra base hz.le ((show 0≤(g/2)*z n by positivity).trans extra)
  rw [← z2]
  change a*(a-1)/4*(z n)^2 ≤ _
  dsimp only [g] at both
  nlinarith only [both]

end E713Strong

namespace E713Links

/-- Each three-set contributes its heavy weight to exactly three roots. -/
lemma tail_roots {V : Type} [Fintype V] (Y : Finset (Finset V)) (three : ∀ T ∈ Y, T.card=3)
    (w : Finset V→ℝ) :
    (∑ x : V, ∑ T ∈ Y.filter (fun t => x∈t), w T) = 3*∑ T ∈ Y, w T := by
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [← sum_filter]
  simp [three T hT]

end E713Links
namespace E713Box
lemma rotate {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (f : X → Y → Z → ℕ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z := by
  rw [sum_comm]; apply sum_congr rfl; intro y _; rw [sum_comm]

end E713Box
namespace E713Product

/-- Replace one vertex of a relation by a structured tuple. It suffices
to count admissible tuples on every fiber of at least half the mean density. -/
lemma replace {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W] [Nonempty V]
    (P : X → Y → V → Prop) (Q : Y → W → X → Prop) (k j : ℕ)
    (rich : Fintype.card X*Fintype.card Y*Fintype.card V ≤ k*∑ x, ∑ y, ∑ v, if P x y v then 1 else 0)
    (lift : ∀ x y, Fintype.card V ≤ 2*k*(univ.filter (P x y)).card →
      Fintype.card W ≤ j*(univ.filter (fun w => Q y w x)).card) :
    Fintype.card Y*Fintype.card W*Fintype.card X ≤ (2*k*j)*∑ y, ∑ w, ∑ x, if Q y w x then 1 else 0 := by
  let m := Fintype.card V
  let d (p : X×Y) := (univ.filter (P p.1 p.2)).card
  let A := univ.filter (fun p => m ≤ 2*k*d p)
  have hm : 0 < m := Fintype.card_pos
  have many : Fintype.card (X×Y)*m ≤ k*∑ p, d p := by
    simpa only [Fintype.card_prod,d,m,card_filter,Fintype.sum_prod_type] using rich
  have singles (p) : 2*k*d p ≤ m + if p ∈ A then 2*k*m else 0 := by
    by_cases h : p ∈ A
    · rw [if_pos h]; have := Nat.mul_le_mul_left (2*k) (show d p ≤ m from card_le_univ _); omega
    · rw [if_neg h,add_zero]
      exact le_of_not_ge (fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩))
  have upper := sum_le_sum (s:=univ) (fun p _ => singles p)
  rw [← mul_sum,sum_add_distrib,← sum_filter] at upper
  simp only [sum_const,card_univ,nsmul_eq_mul,filter_mem_eq_inter,univ_inter] at upper
  have count : Fintype.card (X×Y) ≤ 2*k*A.card := by
    apply Nat.le_of_mul_le_mul_right _ hm
    nlinarith only [many,upper]
  let w (p : X×Y) := (univ.filter (fun t => Q p.2 t p.1)).card
  have goods : A.card*Fintype.card W ≤ j*∑ p, w p := by
    calc _ = ∑ _p ∈ A, Fintype.card W := by simp
         _ ≤ ∑ p ∈ A, j*w p := sum_le_sum (fun p hp => lift p.1 p.2 (mem_filter.mp hp).2)
         _ ≤ j*∑ p, w p := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp))
  have mass : Fintype.card (X×Y)*Fintype.card W ≤ (2*k)*(j*∑ p, w p) := (Nat.mul_le_mul_right (Fintype.card W) count).trans (by
    rw [mul_assoc]; exact Nat.mul_le_mul_left (2*k) goods)
  simp only [Fintype.sum_prod_type,w,card_filter,Fintype.card_prod] at mass
  rw [E713Box.rotate] at mass
  simpa only [mul_assoc,mul_comm,mul_left_comm] using mass

/-- Every dense fiber is nonempty, even when the tuple replacing its
distinguished coordinate has no coordinates. -/
lemma fiber_nonempty {V : Type} [Fintype V] [Nonempty V] (A : Finset V) (k : ℕ)
    (large : Fintype.card V ≤ k*A.card) : A.Nonempty := by
  by_contra! empty
  simp [empty] at large

end E713Product

namespace E713Box
/-- Noninjective tuples have two equal coordinates, so their count is
smaller by one power of the host order. -/
lemma noninjective (s n : ℕ) :
    (univ.filter (fun f : Fin s→Fin n => ¬ Function.Injective f)).card ≤ s*s*n^(s-1) := by
  let bad (i : Fin s) := univ.filter (fun f : Fin s→Fin n => ∃ j : {j : Fin s // j≠i}, f i=f j.val)
  have each (i) : (bad i).card ≤ n^(s-1)*s := by
    have count := E713Triple.fiber_count i (bad i) (fun z => univ.image z) s (fun z => by
      exact card_image_le.trans (by simp)) (by
      intro f hf
      obtain ⟨j,h⟩ := (mem_filter.mp hf).2
      exact mem_image.mpr ⟨j,mem_univ _,h.symm⟩)
    simpa only [Fintype.card_fin] using count
  have cover : univ.filter (fun f : Fin s→Fin n => ¬ Function.Injective f) ⊆ univ.biUnion bad := by
    intro f hf
    have notinj := (mem_filter.mp hf).2
    simp only [Function.Injective,not_forall] at notinj
    obtain ⟨i,j,e,ne⟩ := notinj
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,⟨⟨j,Ne.symm ne⟩,e⟩⟩⟩
  calc _ ≤ _ := card_le_card cover
       _ ≤ ∑ i, (bad i).card := card_biUnion_le
       _ ≤ ∑ _i : Fin s, n^(s-1)*s := sum_le_sum (fun i _ => each i)
       _ = _ := by simp [mul_comm,mul_left_comm,mul_assoc]

lemma injective_part (s h : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ U : Finset (Fin s→Fin n), n^s ≤ h*U.card →
    n^s ≤ 2*h*(U.filter Function.Injective).card := by
  filter_upwards [eventually_ge_atTop (2*h*s*s)] with n hn
  intro U size
  have split := card_filter_add_card_filter_not (fun f : Fin s→Fin n => Function.Injective f) (s:=U)
  have bad := (card_le_card (filter_subset_filter (fun f : Fin s→Fin n => ¬ Function.Injective f) (subset_univ U))).trans (noninjective s n)
  have low : 2*h*(U.filter (fun f => ¬Function.Injective f)).card ≤ n^s := by
    cases s with
    | zero =>
      simp only [Nat.zero_mul,Nat.le_zero] at bad
      rw [bad]; simp
    | succ s =>
      have bound := Nat.mul_le_mul_left (2*h) bad
      have mul := Nat.mul_le_mul_right (n^s) hn
      simpa only [Nat.succ_sub_one,pow_succ,mul_comm,mul_left_comm,mul_assoc] using
        bound.trans (by simpa only [Nat.succ_sub_one,mul_assoc] using mul)
  nlinarith only [size,low,congrArg (h*·) split]

end E713Box
namespace E713Cone

/-- Hereditary positive density at every fixed macroscopic scale forces
many labelled cliques. The density may deteriorate at each recursive step. -/
lemma link_cliques {T : ℕ→Type} (ok : ∀ {n}, T n→Finset (Fin n)→Prop)
    (down : ∀ {n} (t : T n) (X Y : Finset (Fin n)), Y⊆X → ok t X → ok t Y)
    (L : ∀ {n}, T n→SimpleGraph (Fin n))
    (density : ∀ r : ℕ, ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (t : T n) (X : Finset (Fin n)), ok t X → n≤r*X.card →
      n^2 ≤ c*∑ x ∈ X, (X ∩ (L t).neighborFinset x).card)
    (q r : ℕ) : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (t : T n) (X : Finset (Fin n)), ok t X → n≤r*X.card →
      ∃ U : Finset (Fin q→Fin n), n^q ≤ k*U.card ∧ ∀ f ∈ U, (∀ i, f i∈X) ∧
      ∀ i j, i≠j → (L t).Adj (f i) (f j) := by
  induction q generalizing r with
  | zero =>
    refine ⟨1,Eventually.of_forall ?_⟩
    intro n t X good large
    refine ⟨{Fin.elim0},by simp,fun f hf => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  | succ q ih =>
    obtain ⟨c,hd⟩ := density r
    obtain ⟨j,hj⟩ := ih (2*c)
    refine ⟨2*c*j,?_⟩
    filter_upwards [hd,hj,eventually_gt_atTop 0] with n dense count hn
    intro t X valid size
    let N (x : Fin n) := X ∩ (L t).neighborFinset x
    let S := X.filter (fun x => n≤2*c*(N x).card)
    have mass := dense t X valid size
    have per (x) (hx : x∈X) : 2*c*(N x).card ≤ n+if x∈S then 2*c*n else 0 := by
      by_cases h : x∈S
      · rw [if_pos h]
        have lim : (N x).card ≤ n := by simpa using card_le_univ (N x)
        have := Nat.mul_le_mul_left (2*c) lim; omega
      · rw [if_neg h,add_zero]
        exact le_of_not_ge (fun g => h (mem_filter.mpr ⟨hx,g⟩))
    have upper := sum_le_sum per
    rw [← mul_sum,sum_add_distrib,← sum_filter] at upper
    have eq : X.filter (fun x => x∈S) = S := filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
    simp only [sum_const,nsmul_eq_mul,eq] at upper
    have xn : X.card ≤ n := by simpa using card_le_univ X
    have many : n≤2*c*S.card := by
      apply Nat.le_of_mul_le_mul_right _ hn
      nlinarith only [mass,upper,Nat.mul_le_mul_right n xn]
    let U (x : Fin n) := univ.filter (fun f : Fin q→Fin n => (∀ i, f i∈N x) ∧ ∀ i j, i≠j → (L t).Adj (f i) (f j))
    have enough (x) (hx : x∈S) : n^q ≤ j*(U x).card := by
      obtain ⟨A,sa,ok⟩ := count t (N x) (down t X (N x) inter_subset_left valid) (mem_filter.mp hx).2
      exact sa.trans (Nat.mul_le_mul_left _ (card_le_card (fun f hf => mem_filter.mpr ⟨mem_univ _,ok f hf⟩)))
    let B (x : Fin n) := (U x).image (Fin.cons (n:=q) (α:=fun _ => Fin n) x)
    have inject (x : Fin n) : Function.Injective (Fin.cons (n:=q) (α:=fun _ => Fin n) x) := by
      intro f g h; funext i; simpa using congrFun h i.succ
    have unique : (S : Set (Fin n)).PairwiseDisjoint B := by
      intro x hx y hy ne
      apply Finset.disjoint_left.mpr
      intro f hf hg
      obtain ⟨u,hu,h1⟩ := mem_image.mp hf
      obtain ⟨v,hv,h2⟩ := mem_image.mp hg
      exact ne (by simpa using congrFun (h1.trans h2.symm) 0)
    refine ⟨S.biUnion B,?_,?_⟩
    · rw [card_biUnion unique]
      have sums := sum_le_sum enough
      simp only [sum_const,nsmul_eq_mul,← mul_sum] at sums
      have cards (x) : (B x).card=(U x).card := card_image_of_injective _ (inject x)
      simp_rw [cards]
      calc n^(q+1) = n*n^q := by ring
           _ ≤ (2*c*S.card)*n^q := Nat.mul_le_mul_right _ many
           _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (2*c) sums]
    · intro f hf
      obtain ⟨x,hx,hf⟩ := mem_biUnion.mp hf
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
      obtain ⟨inside,clique⟩ := (mem_filter.mp hu).2
      refine ⟨Fin.cases (by simpa using (mem_filter.mp hx).1) (fun i => by simpa using (mem_inter.mp (inside i)).1),?_⟩
      intro i j
      refine Fin.cases ?_ (fun a => ?_) i j
      · intro j
        refine Fin.cases (by simp) (fun b _ => ?_) j
        simpa using ((L t).mem_neighborFinset _ _).mp (mem_inter.mp (inside b)).2
      · intro j
        refine Fin.cases (fun _ => ?_) (fun b ne => ?_) j
        · simpa using (((L t).mem_neighborFinset _ _).mp (mem_inter.mp (inside a)).2).symm
        · simpa using clique a b (fun e => ne (congrArg Fin.succ e))

end E713Cone

namespace E713Cone

lemma pair_edges {n : ℕ} (R : SimpleGraph (Fin n)) (Z : Finset (Fin n)) (S : Finset (Finset (Fin n)))
    (valid : ∀ e∈S, e∈Z.powersetCard 2 ∧ ∀ v w, e={v,w} → R.Adj v w) :
    S.card ≤ ∑ v ∈ Z, (Z ∩ R.neighborFinset v).card := by
  let T := (Z×ˢZ).filter (fun p => R.Adj p.1 p.2)
  have cover : S ⊆ T.image (fun p => {p.1,p.2}) := by
    intro e he
    obtain ⟨h,all⟩ := valid e he
    obtain ⟨sub,card⟩ := mem_powersetCard.mp h
    obtain ⟨v,w,ne,rfl⟩ := card_eq_two.mp card
    exact mem_image.mpr ⟨⟨v,w⟩,mem_filter.mpr ⟨mem_product.mpr ⟨sub (by simp),sub (by simp)⟩,all _ _ rfl⟩,rfl⟩
  refine (card_le_card cover).trans (card_image_le.trans ?_)
  have eq (v) : Z ∩ R.neighborFinset v=Z.filter (R.Adj v) := by ext; simp
  simp only [T,card_filter,sum_product,eq]
  apply le_of_eq; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  by_cases h : R.Adj x y <;> simp only [h,if_true,if_false]

/-- At one fixed scale a cubic moment suffices to turn a positive
squared-weight count into ordinary link edges. -/
lemma unweight (B δ : ℝ) (hB : 0≤B) (hd : 0<δ) :
    ∃ k : ℕ, ∀ {I : Type} (A : Finset I) (c : I→ℕ) (n : ℕ),
    (∑ e ∈ A, (c e:ℝ)^3) ≤ B*(n:ℝ)^2 →
    δ*(n:ℝ)^2 ≤ (∑ e ∈ A, if 3≤c e then (c e:ℝ)^2 else 0) →
    n^2 ≤ k*(A.filter (fun e => 3≤c e)).card := by
  let M := 1+2*B/δ
  have hm : 0 < M := by dsimp [M]; positivity
  have bd : 2*B ≤ δ*M := by
    dsimp [M]; field_simp; linarith
  let k := ⌈2*M^2/δ⌉₊
  refine ⟨k,?_⟩
  intro I A c n cube rich
  have per (e : I) : (if 3≤c e then (c e:ℝ)^2 else 0) ≤ (if 3≤c e then M^2 else 0)+(c e:ℝ)^3/M := by
    by_cases good : 3≤c e
    · rw [if_pos good,if_pos good]
      by_cases low : (c e:ℝ) ≤ M
      · linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) low 2,show 0≤(c e:ℝ)^3/M by positivity]
      · have tail : (c e:ℝ)^2 ≤ (c e:ℝ)^3/M := by
          apply (le_div_iff₀ hm).mpr
          nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge low) (sq_nonneg (c e:ℝ))]
        linarith only [tail,sq_nonneg M]
    · simp only [if_neg good,zero_add]; positivity
  have sum := sum_le_sum (s:=A) (fun e _ => per e)
  rw [sum_add_distrib] at sum
  have first : (∑ e∈A, if 3≤c e then M^2 else 0) = ((A.filter (fun e => 3≤c e)).card:ℝ)*M^2 := by rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [first,← sum_div] at sum
  have tail : (∑ e∈A, (c e:ℝ)^3)/M ≤ δ/2*(n:ℝ)^2 := by
    apply (div_le_iff₀ hm).mpr
    nlinarith only [cube,mul_le_mul_of_nonneg_right bd (sq_nonneg (n:ℝ))]
  have ceil := (div_le_iff₀ hd).mp (Nat.le_ceil (2*M^2/δ))
  change _ ≤ (k:ℝ)*δ at ceil
  suffices lim : (n:ℝ)^2 ≤ (k:ℝ)*(A.filter (fun e => 3≤c e)).card by exact_mod_cast lim
  apply le_of_mul_le_mul_left (a:=δ) _ hd
  nlinarith only [rich,sum,tail,mul_le_mul_of_nonneg_right ceil (Nat.cast_nonneg (α:=ℝ) (A.filter (fun e => 3≤c e)).card)]

/-- The link cubic moment at a root includes each pair in a partner set. -/
lemma root_cube {n : ℕ} (x : Fin n) (Z : Finset (Fin n)) (outside : x∉Z) (c : Finset (Fin n)→ℕ) :
    (∑ e∈Z.powersetCard 2, (c (insert x e):ℝ)^3) ≤
    ∑ T∈(univ.powersetCard 3).filter (fun T : Finset (Fin n) => x∈T), (c T:ℝ)^3 := by
  let A := Z.powersetCard 2
  have miss (e) (he : e∈A) : x∉e := fun h => outside ((mem_powersetCard.mp he).1 h)
  have inj : Set.InjOn (insert x) (A : Set (Finset (Fin n))) := by
    intro e he f hf eq
    have ee := congrArg (fun t : Finset (Fin n) => t.erase x) eq
    simpa [erase_insert,erase_eq_of_notMem (miss e he),erase_eq_of_notMem (miss f hf)] using ee
  have sub : A.image (insert x) ⊆ (univ.powersetCard 3).filter (fun T : Finset (Fin n) => x∈T) := by
    intro T h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem (miss e he),(mem_powersetCard.mp he).2]⟩,mem_insert_self ..⟩
  calc _ = ∑ T∈A.image (insert x), (c T:ℝ)^3 := (sum_image inj).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

end E713Cone

namespace E713Cone

set_option maxHeartbeats 1200000 in
lemma rooted_cliques_in (q r0 : ℕ) (Λ g B : ℝ) (hc : 0<Λ) (hg : 0<g) (hB : 0≤B) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (x : Fin n) (X : Finset (Fin n)),
      let c := fun T : Finset (Fin n) => (univ.filter (fun w => ∀ v∈T,G.Adj v w)).card
      let d := fun v => ((G.neighborFinset x ∩ G.neighborFinset v).card:ℝ)
      x∉X → (G.degree x:ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ) →
      (∑ T ∈ (univ.powersetCard 3).filter (fun T : Finset (Fin n) => x∈T), (c T:ℝ)^3) ≤ B*(n:ℝ)^2 →
      (∀ v∈X,g*(n:ℝ)^(2/3:ℝ) ≤ (d v)^2-(1+Real.sqrt (G.degree x))*d v) → n≤r0*X.card →
      ∃ U : Finset (Fin q→Fin n), n^q ≤ k*U.card ∧ ∀ f ∈ U, (∀ i, f i∈X) ∧ ∀ i j, i≠j →
        3≤c {x,f i,f j} := by
  let c {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) := (univ.filter (fun w => ∀ v∈T,G.Adj v w)).card
  let L {n : ℕ} (t : SimpleGraph (Fin n)×Fin n) := SimpleGraph.fromRel (fun v w => 3≤c t.1 {t.2,v,w})
  letI {n : ℕ} (t : SimpleGraph (Fin n)×Fin n) : DecidableRel (L t).Adj := fun _ _ => Classical.propDecidable _
  let ok {n : ℕ} (t : SimpleGraph (Fin n)×Fin n) (X : Finset (Fin n)) := t.2∉X ∧
      (t.1.degree t.2:ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ) ∧
      (∑ T ∈ (univ.powersetCard 3).filter (fun T : Finset (Fin n) => t.2∈T), (c t.1 T:ℝ)^3) ≤ B*(n:ℝ)^2 ∧
      ∀ v∈X, let d := ((t.1.neighborFinset t.2 ∩ t.1.neighborFinset v).card:ℝ)
             g*(n:ℝ)^(2/3:ℝ) ≤ d^2-(1+Real.sqrt (t.1.degree t.2))*d
  have down {n} (t : SimpleGraph (Fin n)×Fin n) (X Y : Finset (Fin n)) (sub : Y⊆X) (h : ok t X) : ok t Y :=
    ⟨fun w => h.1 (sub w),h.2.1,h.2.2.1,fun v hv => h.2.2.2 v (sub hv)⟩
  have dense (r : ℕ) : ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (t : SimpleGraph (Fin n)×Fin n) (Z : Finset (Fin n)), ok t Z → n≤r*Z.card →
      n^2 ≤ j*∑ v∈Z,(Z ∩ (L t).neighborFinset v).card := by
    let R := ((r+1:ℕ):ℝ)
    have hR : 0<R := by dsimp [R]; positivity
    let δ := (g/(4*Λ*R))^2
    have hδ : 0<δ := sq_pos_of_pos (div_pos hg (by positivity))
    obtain ⟨j,ordinary⟩ := unweight B δ hB hδ
    refine ⟨j,?_⟩
    let z (n : ℕ) := (n:ℝ)^(1/3:ℝ)
    have top : Tendsto z atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
    filter_upwards [top.eventually_ge_atTop (2*Λ^2*R/g),eventually_gt_atTop 0] with n grow hn
    rintro ⟨G,x⟩ Z ⟨outside,cap,cubic,point⟩ big
    have size : (n:ℝ) ≤ R*Z.card := by dsimp only [R]; exact_mod_cast big.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    let W := ∑ e∈Z.powersetCard 2, if 3≤c G (insert x e) then (c G (insert x e):ℝ)^2 else 0
    let D := (G.degree x:ℝ)
    have hz : 0<z n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    have z2 : (z n)^2=(n:ℝ)^(2/3:ℝ) := by dsimp only [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
    have z3 : (z n)^3=(n:ℝ) := by dsimp only [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
    have deg : D≤Λ*(z n)^2 := z2 ▸ cap
    have deg2 := pow_le_pow_left₀ (show 0≤D from Nat.cast_nonneg _) deg 2
    have mass := sum_le_sum point
    simp only [sum_const,nsmul_eq_mul,← z2] at mass
    have root := E713RootCount.edge_root n G x Z
    change _ ≤ D^2+2*D*Real.sqrt W at root
    have loss : R*D^2 ≤ (g/2)*(z n)^2*n := by
      have g4 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp grow) (show 0≤(z n)^4 by positivity)
      rw [← z3]
      nlinarith only [g4,mul_le_mul_of_nonneg_left deg2 hR.le]
    have raw : g*(n:ℝ) ≤ (4*Λ*R)*Real.sqrt W := by
      apply le_of_mul_le_mul_right (a:=(z n)^2) _ (sq_pos_of_pos hz)
      have zc := mul_le_mul_of_nonneg_left size (show 0≤g*(z n)^2 by positivity)
      have wgt := mul_le_mul_of_nonneg_left (mass.trans root) hR.le
      have maxd := mul_le_mul_of_nonneg_right deg (mul_nonneg hR.le (Real.sqrt_nonneg W))
      nlinarith only [zc,wgt,loss,maxd]
    have u : g/(4*Λ*R)*n ≤ Real.sqrt W := by
      rwa [div_mul_eq_mul_div,div_le_iff₀ (show 0<4*Λ*R by positivity),mul_comm (Real.sqrt W)]
    have nonneg : 0≤W := sum_nonneg (fun e _ => by split_ifs <;> positivity)
    have rich : δ*(n:ℝ)^2≤W := by
      simpa only [δ,mul_pow,Real.sq_sqrt nonneg] using pow_le_pow_left₀ (by positivity : 0≤g/(4*Λ*R)*n) u 2
    have count := ordinary (Z.powersetCard 2) (fun e => c G (insert x e)) n ((root_cube x Z outside (c G)).trans cubic) rich
    apply count.trans (Nat.mul_le_mul_left _ (pair_edges (L (G,x)) Z _ ?_))
    intro e he
    obtain ⟨pair,good⟩ := mem_filter.mp he
    refine ⟨pair,?_⟩; rintro v w rfl
    have ne : v≠w := by rintro rfl; simpa using (mem_powersetCard.mp pair).2
    exact ⟨ne,Or.inl good⟩
  obtain ⟨k,copies⟩ := link_cliques (@ok) (@down) (@L) dense q r0
  refine ⟨k,?_⟩
  filter_upwards [copies] with n host
  intro G x X c' d outside cap cubic pt large
  obtain ⟨U,size,all⟩ := host (G,x) X ⟨outside,cap,cubic,pt⟩ large
  refine ⟨U,size,?_⟩; intro f hf; refine ⟨(all f hf).1,?_⟩; intro i j ne
  have edge := (all f hf).2 i j ne
  rcases edge.2 with h | h
  · exact h
  · simpa only [Finset.pair_comm (f i) (f j)] using h

end E713Cone

namespace E713Cone

lemma typical {n : ℕ} (hn : 0<n) (A : Finset (Fin n)) (σ : ℝ) (hs : 0<σ) (C : ℕ)
    (mass : σ*(n:ℝ) ≤ A.card) (c : Finset (Fin n)→ℕ)
    (cube : (∑ T∈(univ:Finset (Fin n)).powersetCard 3, (c T:ℝ)^3) ≤ (C:ℝ)*(n:ℝ)^3) :
    let B := 1+6*(C:ℝ)/σ
    let w := fun x => ∑ T∈(univ.powersetCard 3).filter (fun T : Finset (Fin n) => x∈T), (c T:ℝ)^3
    ∃ X ⊆ A, (σ/2)*(n:ℝ) ≤ X.card ∧ ∀ x∈X, w x ≤ B*(n:ℝ)^2 := by
  intro B w
  let bad := A.filter (fun x => B*(n:ℝ)^2 < w x)
  have hB : 0<B := by dsimp only [B]; positivity
  have coef : (6*(C:ℝ)) ≤ σ*B := by dsimp only [B]; field_simp; nlinarith only [hs]
  have total := E713Links.tail_roots ((univ:Finset (Fin n)).powersetCard 3)
    (fun T ht => (mem_powersetCard.mp ht).2) (fun T => (c T:ℝ)^3)
  have total' : (∑ x, w x) ≤ 3*(C:ℝ)*(n:ℝ)^3 := by
    have eq : (∑ x, w x) = 3*∑ T∈(univ:Finset (Fin n)).powersetCard 3, (c T:ℝ)^3 := by convert! total using 1 <;> congr!
    rw [eq]; linarith only [cube]
  have cost : (bad.card:ℝ)*(B*(n:ℝ)^2) ≤ 3*(C:ℝ)*(n:ℝ)^3 := by
    calc _ = ∑ _x∈bad, B*(n:ℝ)^2 := by simp
         _ ≤ ∑ x∈bad,w x := sum_le_sum (fun x hx => ((mem_filter.mp hx).2 : _ < w x).le)
         _ ≤ ∑ x, w x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))
         _ ≤ _ := total'
  have small : (bad.card:ℝ) ≤ (σ/2)*n := by
    apply le_of_mul_le_mul_right (a:=B*(n:ℝ)^2) _ (mul_pos hB (sq_pos_of_pos (Nat.cast_pos.mpr hn)))
    nlinarith only [cost,mul_le_mul_of_nonneg_right coef (show 0≤(n:ℝ)^3 by positivity)]
  refine ⟨A \ bad,sdiff_subset,?_,?_⟩
  · have cnt := le_card_sdiff bad A
    have sum : (A.card:ℝ) ≤ ((A \ bad).card:ℝ)+bad.card := by exact_mod_cast (by omega : A.card ≤ (A \ bad).card+bad.card)
    linarith only [sum,mass,small]
  · intro x hx
    exact le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))

end E713Cone
namespace E713Layer

set_option maxHeartbeats 1600000 in
/-- On every macroscopic subset of the same degree band, many ordered
right cliques have many choices for a common left root. -/
lemma stars (s : ℕ) (a Λ : ℝ) (ha : 1<a) (hc : 0<Λ) (J : Type) [Fintype J] (r : ℕ) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (SimpleGraph.fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
      (∀ v, (G.degree v:ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ)) →
      ∀ (Y : Finset (Fin n)) (b : ℝ), a≤b → n≤r*Y.card →
      (∀ v∈Y, b*(n:ℝ)^(2/3:ℝ) ≤ (G.degree v:ℝ) ∧ (G.degree v:ℝ) ≤ b^2*(n:ℝ)^(2/3:ℝ)) →
      let c := fun T : Finset (Fin n) => (univ.filter (fun w => ∀ v∈T,G.Adj v w)).card
      Fintype.card (J→Fin n)*n ≤ k*∑ f : J→Fin n, ∑ x : Fin n,
        if x∈Y ∧ (∀ v, f v∈Y) ∧ ∀ v w, v≠w → 3≤c {x,f v,f w} then 1 else 0 := by
  obtain ⟨σ,hs,localHosts⟩ := E713Strong.local_host s r a Λ ha hc
  obtain ⟨C,cubic⟩ := E713TripleMoment.cubic_codegree s
  let g := a*(a-1)/4
  have hg : 0<g := by dsimp only [g]; positivity
  let B := 1+6*(C:ℝ)/σ
  have hB : 0≤B := by dsimp only [B]; positivity
  let R := ⌈1/σ⌉₊
  let K := ⌈2/σ⌉₊
  obtain ⟨j,cliques⟩ := E713Cone.rooted_cliques_in (Fintype.card J) R Λ g B hc hg hB
  refine ⟨K*j,?_⟩
  filter_upwards [localHosts,cliques,eventually_gt_atTop 0] with n host count hn
  intro G free cap Y b ab large band c
  obtain ⟨A,T,sub,size,all⟩ := host G free cap Y b ab large band
  have cube : (∑ t∈(univ:Finset (Fin n)).powersetCard 3, (c t:ℝ)^3) ≤ (C:ℝ)*(n:ℝ)^3 := by exact_mod_cast cubic n G free
  obtain ⟨X,XA,big,regular⟩ := E713Cone.typical hn A σ hs C size c cube
  have scale (d : ℝ) (hd : 0<d) (t : ℕ) (sz : d*(n:ℝ) ≤ t) : n≤⌈1/d⌉₊*t := by
    have mul := (div_le_iff₀ hd).mp (Nat.le_ceil (1/d))
    have h : (n:ℝ) ≤ (⌈1/d⌉₊:ℝ)*t := by
      apply le_of_mul_le_mul_right (a:=d) _ hd
      nlinarith only [sz,mul_le_mul_of_nonneg_right mul (Nat.cast_nonneg (α:=ℝ) t)]
    exact_mod_cast h
  have manyX : n≤K*X.card := by simpa only [K,one_div_div] using scale (σ/2) (by positivity) X.card big
  let good (x : Fin n) (f : J→Fin n) := x∈Y ∧ (∀ v, f v∈Y) ∧ ∀ v w, v≠w → 3≤c {x,f v,f w}
  have each (x) (hx : x∈X) : Fintype.card (J→Fin n) ≤ j*(univ.filter (good x)).card := by
    let W := A ∩ T.neighborFinset x
    obtain ⟨many,pt⟩ := all x (XA hx)
    have out : x∉W := fun h => T.irrefl ((T.mem_neighborFinset _ _).mp (mem_inter.mp h).2)
    obtain ⟨U,sz,qual⟩ := count G x W out (cap x) (regular x hx) pt (scale σ hs W.card many)
    let ψ := Fintype.equivFin J
    let back (f : Fin (Fintype.card J)→Fin n) (v : J) := f (ψ v)
    have inj : Function.Injective back := by intro f f' h; funext v; obtain ⟨u,rfl⟩ := ψ.surjective v; exact congrFun h u
    have incl : U.image back ⊆ univ.filter (good x) := by
      intro f hf; obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
      obtain ⟨inside,cl⟩ := qual u hu
      exact mem_filter.mpr ⟨mem_univ _,sub (XA hx),fun v => sub (mem_inter.mp (inside (ψ v))).1,fun v w ne => cl _ _ (ψ.injective.ne ne)⟩
    have cnt := card_le_card incl
    rw [card_image_of_injective _ inj] at cnt
    simpa only [Fintype.card_fun,Fintype.card_fin] using sz.trans (Nat.mul_le_mul_left j cnt)
  have sum := sum_le_sum each
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at sum
  have more := sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun x _ _ => Nat.zero_le (univ.filter (good x)).card)
  have allsum := Nat.mul_le_mul_left K (sum.trans (Nat.mul_le_mul_left j more))
  have times := Nat.mul_le_mul_right (Fintype.card (J→Fin n)) manyX
  rw [sum_comm]
  simp only [good,card_filter] at allsum
  nlinarith only [allsum,times]

end E713Layer

namespace E713Layer

set_option maxHeartbeats 1800000 in
/-- Fill the higher equal-level pair first. Its extension set is the
ambient set for the lower levels, so the process may be iterated. -/
lemma layer_copies (s : ℕ) (a Λ : ℝ) (ha : 1<a) (hc : 0<Λ) (h : ℕ)
    (S : Type) [Fintype S] (b : S→Fin h) (r : ℕ) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (SimpleGraph.fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
      (∀ v, (G.degree v:ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ)) →
      ∀ (Y : Finset (Fin n)) (d : ℝ), a≤d → n≤r*Y.card →
      (∀ v∈Y, d*(n:ℝ)^(2/3:ℝ) ≤ (G.degree v:ℝ) ∧ (G.degree v:ℝ) ≤ d^2*(n:ℝ)^(2/3:ℝ)) →
      let c := fun T : Finset (Fin n) => (univ.filter (fun w => ∀ v∈T,G.Adj v w)).card
      ∃ U : Finset (S→Fin n), Fintype.card (S→Fin n) ≤ k*U.card ∧ ∀ f ∈ U, (∀ i, f i∈Y) ∧
      ∀ i j l, b i<b j → b j=b l → j≠l → 3≤c {f i,f j,f l} := by
  induction h generalizing S r with
  | zero =>
    refine ⟨r^(Fintype.card S),Eventually.of_forall ?_⟩
    intro n G free cap X d ad size band c
    let U := Fintype.piFinset (fun _ : S => X)
    refine ⟨U,?_,fun f hf => ⟨fun i => (Fintype.mem_piFinset.mp hf) i,fun i => Fin.elim0 (b i)⟩⟩
    simpa only [U,Fintype.card_fun,Fintype.card_fin,Fintype.card_piFinset,prod_const,card_univ,mul_pow] using Nat.pow_le_pow_left size (Fintype.card S)
  | succ h ih =>
    let I := {i : S // (b i).val<h}
    let J := {i : S // ¬(b i).val<h}
    letI : DecidableEq I := fun _ _ => Classical.propDecidable _
    letI : DecidableEq J := fun _ _ => Classical.propDecidable _
    let addr (i : I) := (b i.val).castLT i.property
    obtain ⟨k,apex⟩ := stars s a Λ ha hc J r
    obtain ⟨u,lower⟩ := ih I addr (2*k)
    refine ⟨2*k*u,?_⟩
    filter_upwards [apex,lower,eventually_gt_atTop 0] with n fresh prior hn
    intro G free cap X d ad size band c
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let P (_ : Unit) (f : J→Fin n) (x : Fin n) := x∈X ∧ (∀ v, f v∈X) ∧ ∀ v w, v≠w → 3≤c {x,f v,f w}
    let Q (f : J→Fin n) (g : I→Fin n) (_ : Unit) := (∀ v, f v∈X) ∧ (∀ y, g y∈X) ∧
      (∀ i j l, addr i<addr j → addr j=addr l → j≠l → 3≤c {g i,g j,g l}) ∧ ∀ i j l, j≠l → 3≤c {g i,f j,f l}
    have start : Fintype.card Unit * Fintype.card (J→Fin n)*Fintype.card (Fin n) ≤ k*∑ z, ∑ f, ∑ x, @ite ℕ (P z f x) (Classical.propDecidable _) 1 0 := by
      simp only [Fintype.card_unique,one_mul,Fintype.card_fin,Fintype.sum_unique]
      refine (fresh G free cap X d ad size band).trans (le_of_eq ?_)
      apply congrArg (k*·); apply sum_congr rfl; intro f _; apply sum_congr rfl; intro x _
      by_cases hp : P () f x <;> first | exact (if_pos hp).trans (if_pos hp).symm | exact (if_neg hp).trans (if_neg hp).symm
    have many := E713Product.replace P Q k u start (by
      intro z f large
      letI (x : Fin n) : Decidable (P z f x) := Classical.propDecidable _
      letI (g : I→Fin n) : Decidable (Q f g z) := Classical.propDecidable _
      let X' := @Finset.filter (Fin n) (P z f) (fun _ => Classical.propDecidable _) univ
      have incl : X'⊆X := fun x hx => ((mem_filter.mp hx).2 : P z f x).1
      have big : Fintype.card (Fin n) ≤ 2*k*X'.card := large
      obtain ⟨x,hx⟩ := E713Product.fiber_nonempty X' _ big
      have inside : ∀ v, f v∈X := ((mem_filter.mp hx).2 : P z f x).2.1
      obtain ⟨U,sz,ok⟩ := prior G free cap X' d ad (by simpa only [Fintype.card_fin] using big) (fun v hv => band v (incl hv))
      apply sz.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro g hg
      obtain ⟨fits,below⟩ := ok g hg
      apply mem_filter.mpr
      exact ⟨mem_univ _,inside,fun i => incl (fits i),below,fun i => ((mem_filter.mp (fits i)).2 : P z f (g i)).2.2⟩)
    simp only [Fintype.card_unique,mul_one,Fintype.sum_unique] at many
    let D := (J→Fin n)×(I→Fin n)
    let U := univ.filter (fun t : D => Q t.1 t.2 ())
    let map (t : D) (v : S) : Fin n := if hv : (b v).val<h then t.2 ⟨v,hv⟩ else t.1 ⟨v,hv⟩
    have low (t) (v : I) : map t v.val=t.2 v := by simp [map,v.property]
    have high (t) (v : J) : map t v.val=t.1 v := by simp [map,v.property]
    let φ : D ≃ (S→Fin n) :=
      { toFun := map
        invFun := fun f => (fun v => f v.val,fun v => f v.val)
        left_inv := fun t => Prod.ext (funext (high t)) (funext (low t))
        right_inv := by intro f; funext v; dsimp only [map]; split <;> rfl }
    refine ⟨U.image φ,?_,?_⟩
    · rw [card_image_of_injective _ φ.injective,← Fintype.card_congr φ]
      simp only [D,Fintype.card_prod,U,card_filter,Fintype.sum_prod_type]
      refine many.trans (le_of_eq ?_)
      apply congrArg ((2*k*u)*·); apply sum_congr rfl; intro f _; apply sum_congr rfl; intro g _
      by_cases hp : Q f g () <;> first | exact (if_pos hp).trans (if_pos hp).symm | exact (if_neg hp).trans (if_neg hp).symm
    · intro f hf
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
      obtain ⟨jX,iX,below,cross⟩ := (mem_filter.mp ht).2
      refine ⟨?_,?_⟩
      · intro v; change map t v∈X
        by_cases d : (b v).val<h
        · rw [low t (⟨v,d⟩:I)]; exact iX _
        · rw [high t (⟨v,d⟩:J)]; exact jX _
      · intro i j l ij jl ne
        have li : (b i).val<h := by have a := (b j).isLt; change (b i).val<(b j).val at ij; omega
        let i' : I := ⟨i,li⟩
        change 3≤c {map t i,map t j,map t l}
        by_cases lj : (b j).val<h
        · let j' : I := ⟨j,lj⟩
          let l' : I := ⟨l,jl ▸ lj⟩
          have eq : addr j'=addr l' := by apply Fin.ext; change (b j).val=(b l).val; rw [jl]
          simpa only [← low] using below i' j' l' ij eq (fun e => ne (congrArg Subtype.val e))
        · let j' : J := ⟨j,lj⟩
          let l' : J := ⟨l,jl ▸ lj⟩
          simpa only [← low,← high] using cross i' j' l' (fun e => ne (congrArg Subtype.val e))

end E713Layer

namespace E713Layer

lemma plentiful (s h : ℕ) (b : Fin s → Fin h) (η Λ : ℝ) (he : 0<η) (hc : 0<Λ) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
    (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
    (1+η)*(n : ℝ)^(5/3 : ℝ) < 2*(G.edgeFinset.card : ℝ) →
    ∃ U : Finset (Fin s → Fin n), n^s ≤ j*U.card ∧ ∀ f ∈ U, Function.Injective f ∧
      ∀ e : Finset (Fin s), (e.card=3 ∧ ∃ i j k, b i<b j ∧ b j=b k ∧ j≠k ∧ e={i,j,k}) →
        3 ≤ (univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)).card := by
  let a := 1+η/2
  have ha : 1<a := by dsimp only [a]; linarith
  obtain ⟨R,_,select⟩ := E713Band.high_vertices η Λ he hc
  obtain ⟨K,_,part⟩ := E713Strong.bands a Λ ha hc
  obtain ⟨k,copies⟩ := layer_copies s a Λ ha hc h (Fin s) b (R*K)
  refine ⟨2*k,?_⟩
  filter_upwards [copies,E713Box.injective_part s k,eventually_gt_atTop 0] with n rich thin hn
  intro G free cap dense
  obtain ⟨A,large,degs⟩ := select n hn G cap dense
  let w := (n:ℝ)^(2/3:ℝ)
  have hw : 0<w := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  obtain ⟨B,sub,size,d,ad,_,inside⟩ := part A (fun v => (G.degree v:ℝ)/w)
    (fun v hv => ⟨(le_div_iff₀ hw).mpr (degs v hv),(div_le_iff₀ hw).mpr (cap v)⟩)
  have big : n≤(R*K)*B.card := by rw [mul_assoc]; exact large.trans (Nat.mul_le_mul_left R size)
  obtain ⟨U,cnt,good⟩ := rich G free cap B d ad big
    (fun v hv => ⟨(le_div_iff₀ hw).mp (inside v hv).1,(div_le_iff₀ hw).mp (inside v hv).2⟩)
  refine ⟨U.filter Function.Injective,thin U (by simpa only [Fintype.card_fun,Fintype.card_fin] using cnt),?_⟩
  intro f hf
  obtain ⟨inU,inj⟩ := mem_filter.mp hf
  refine ⟨inj,?_⟩
  rintro e ⟨_,i,j,k,ij,jk,ne,rfl⟩
  simpa using (good f inU).2 i j k ij jk ne

end E713Layer

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro s h b ε he
  let P := fun e : Finset (Fin s) => e.card=3 ∧ ∃ i j k, b i<b j ∧ b j=b k ∧ j≠k ∧ e={i,j,k}
  have trip (e) (h : P e) : e.card=3 := h.1
  obtain ⟨C₀,bound⟩ := E713TripleMoment.cubic P trip
  obtain ⟨Λ,hΛ,trim⟩ := E713TripleMoment.cap_of_cubic C₀ (ε/2) (by positivity)
  have density := E713Layer.plentiful s h b (ε/2) Λ (by positivity) hΛ
  obtain ⟨j,many⟩ := density
  obtain ⟨L,thin⟩ := E713TripleCount.bounded_tuples s j ⌈Λ^3⌉₊
  let k := 2*j
  let C := 2^s*s*L*k
  let z (n : ℕ) := (n:ℝ)^(1/3:ℝ)
  have top : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [many,top.eventually_ge_atTop 1,top.eventually_gt_atTop ((C:ℝ)*(Λ+2)),eventually_ge_atTop 1]
    with n hn z1 zC n1
  let D := ⌈Λ*(z n)^2⌉₊
  have z2 : (z n)^2 = (n:ℝ)^(2/3:ℝ) := by
    dsimp only [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have z3 : (z n)^3 = (n:ℝ) := by
    dsimp only [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have cut : C*(D+1)<n := by
    have capD := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Λ*(z n)^2)).le
    change (D:ℝ) ≤ _ at capD
    have one := one_le_pow₀ z1 (n := 2)
    have lo : (D:ℝ)+1 ≤ (Λ+2)*(z n)^2 := by linarith
    have lt := mul_lt_mul_of_pos_right zC (sq_pos_of_pos (by linarith : 0<z n))
    have mult := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) C)
    have res : (C:ℝ)*((D:ℝ)+1)<n := by rw [← z3]; nlinarith only [lt,mult]
    exact_mod_cast res
  let F := SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)
  change (extremalNumber n F : ℝ) ≤ _
  have pos : 0 ≤ (1+ε)*(1/2:ℝ)*(n:ℝ)^(5/3:ℝ) := by positivity
  suffices bound : ∀ (G : SimpleGraph (Fin n)), F.Free G →
        (G.edgeFinset.card : ℝ) ≤ (1+ε)*(1/2:ℝ)*(n:ℝ)^(5/3:ℝ) by
    simpa only [Fintype.card_fin] using (extremalNumber_le_iff_of_nonneg (V := Fin n) F pos).mpr
      (fun {G} _ hf => by convert! bound G hf using 1 <;> congr!)
  intro G free
  by_contra! excess
  obtain ⟨H,sub,hd,loss⟩ := trim n G (by simpa only [Fintype.card_fin] using bound (Fin n) G free)
  have hfree : F.Free H := fun h => free (h.trans (IsContained.of_le sub))
  have dense : (1+ε/2)*(n:ℝ)^(5/3:ℝ)<2*(H.edgeFinset.card:ℝ) := by linarith only [loss,excess]
  obtain ⟨U₀,size,plentiful⟩ := hn H (fun embed => hfree ((E713Class.expansion_mono P (fun e => e.card = 3) (fun _ h => h.1)).trans embed)) hd dense
  obtain ⟨U,num,good⟩ := thin n H P trip (E713TripleCount.cap_moment Λ hΛ n H hd) U₀ size plentiful
  have capN (v) : H.degree v ≤ D := by
    have lo := hd v
    rw [← z2] at lo
    exact_mod_cast lo.trans (Nat.le_ceil _)
  apply hfree
  apply E713Triple.private_witnesses H P trip D L capN U good
  rw [Fintype.card_fin]
  suffices small : k*((2^s*s)*n^(s-1)*(L*(D+1))) < n^s by
    by_contra! ge
    exact (Nat.not_lt_of_ge (num.trans (Nat.mul_le_mul_left k ge))) small
  cases s with
  | zero => simp
  | succ t =>
    have posN : 0 < n^t := pow_pos (by omega) _
    have m := Nat.mul_lt_mul_of_pos_right cut posN
    dsimp only [C] at m
    simpa only [Nat.succ_sub_one,pow_succ n,mul_comm,mul_left_comm,mul_assoc] using m

