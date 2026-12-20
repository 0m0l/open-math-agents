import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R2

/-!
The complete tripartite three-witness expansion has the sharp upper
coefficient one half at exponent five thirds. A cubic codegree estimate
makes the rich triples dense on one macroscopic set. Three consecutive
coordinate duplications count tripartite boxes. Removing repeated branch
coordinates and separating witnesses produces the forbidden expansion.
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

/-- Truncate the signed second moment at M; only positive triples have
positive weight below the cutoff. -/
lemma local_weight {I : Type} [DecidableEq I] (X Y : Finset I) (sub : X ⊆ Y) (c : I → ℕ) (M : ℕ) :
    (∑ t ∈ X, (c t:ℝ)*((c t:ℝ)-2)) ≤
      (M:ℝ)^2*((X.filter (fun t => 3 ≤ c t)).card:ℝ) +
      ∑ t ∈ Y.filter (fun t => M < c t), (c t:ℝ)^2 := by
  have each (t) : (c t:ℝ)*((c t:ℝ)-2) ≤
      (if 3 ≤ c t then (M:ℝ)^2 else 0) + (if M<c t then (c t:ℝ)^2 else 0) := by
    by_cases high : M < c t
    · rw [if_pos high]
      split_ifs <;> nlinarith only [Nat.cast_nonneg (α:=ℝ) (c t),sq_nonneg (M:ℝ)]
    · rw [if_neg high,add_zero]
      by_cases pos : 3 ≤ c t
      · rw [if_pos pos]
        have h : (c t:ℝ) ≤ M := by exact_mod_cast le_of_not_gt high
        nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) h 2,Nat.cast_nonneg (α:=ℝ) (c t)]
      · rw [if_neg pos]
        have h : (c t:ℝ) ≤ 2 := by exact_mod_cast (by omega : c t ≤ 2)
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h)
  have sm := sum_le_sum (s := X) (fun t _ => each t)
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_comm] at sm
  apply sm.trans
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub) (fun _ _ _ => sq_nonneg _))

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

namespace E713Incidence

private lemma swap_card {I J : Type} (A : Finset I) (B : Finset J) (p : I → J → Prop) :
    ∑ i ∈ A, (B.filter (p i)).card = ∑ j ∈ B, (A.filter (fun i => p i j)).card := by
  simp only [card_filter]
  exact sum_comm

set_option maxHeartbeats 1500000 in
/-- Count rooted triples and triples with two different roots in either order. -/
lemma double_triples {I V : Type} [Fintype I] (X : Finset V) (S : I → Finset V) (sub : ∀ i, S i ⊆ X) :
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

/-- The first moment of row degrees and of off-diagonal common-row counts. -/
lemma row_sums {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    let S := fun i => X ∩ G.neighborFinset i
    let m := fun i j => if i=j then 0 else (S i ∩ S j).card
    (∑ i, (S i).card) = ∑ x ∈ X, G.degree x ∧
    ∀ i, (∑ j, m i j) + (S i).card = ∑ x ∈ S i, G.degree x := by
  intro S m
  have count (A : Finset (Fin n)) : (∑ j, (A ∩ G.neighborFinset j).card) = ∑ x ∈ A, G.degree x := by
    have eq (j) : A ∩ G.neighborFinset j = A.filter (fun v => G.Adj v j) := by
      ext v
      simp only [mem_inter,mem_neighborFinset,mem_filter,G.adj_comm]
    simp_rw [eq]
    rw [swap_card]
    apply sum_congr rfl
    intro x _
    have eq' : univ.filter (fun i => G.Adj x i) = G.neighborFinset x := by ext i; simp
    rw [eq',card_neighborFinset_eq_degree]
  refine ⟨count X,?_⟩
  intro i
  rw [← count]
  have term (j) : (S i ∩ G.neighborFinset j).card = m i j+ if i=j then (S i).card else 0 := by
    by_cases h : i=j
    · subst j; simp [m,S,inter_assoc]
    · have eq : S i ∩ S j = S i ∩ G.neighborFinset j := by
        dsimp only [S]; ext v; simp [and_assoc,and_left_comm]
      simp [m,h,eq]
  simp_rw [term,sum_add_distrib]
  simp

end E713Incidence

namespace E713Incidence

private lemma choose_three (d : ℕ) :
    6*(d.choose 3 : ℝ) = (d:ℝ)*((d:ℝ)-1)*((d:ℝ)-2) := by
  by_cases hd : 2 ≤ d
  · have h := Nat.descFactorial_eq_factorial_mul_choose d 3
    change (d-2)*((d-1)*(d*1)) = 6*d.choose 3 at h
    have hr : ((d:ℝ)-2)*(((d:ℝ)-1)*((d:ℝ)*1))=6*(d.choose 3:ℝ) := by
      have hc := congrArg (fun t : ℕ => (t:ℝ)) h
      simpa only [Nat.cast_mul,Nat.cast_sub hd,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_ofNat,Nat.cast_one] using hc
    linarith only [hr]
  · interval_cases d <;> norm_num [Nat.choose]

lemma choose_le_cube (d : ℕ) : 6*(d.choose 3:ℝ) ≤ (d:ℝ)^3 := by
  rw [choose_three]
  by_cases hd : d=0
  · simp [hd]
  · have h : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr h),h]

lemma cube_lower (θ : ℝ) (ht : 0<θ) : ∃ B : ℝ, 0<B ∧
    ∀ d : ℕ, (1-θ)*(d:ℝ)^3-B ≤ 6*(d.choose 3:ℝ) := by
  let B := (3/θ)^3+1
  have hB : 0<B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro d
  by_cases h : 3/θ ≤ d
  · have h' := (div_le_iff₀ ht).mp h
    rw [choose_three]
    nlinarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (d:ℝ)),hB,Nat.cast_nonneg (α := ℝ) d]
  · have upper := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) d) (le_of_not_ge h) 3
    have pos : 0 ≤ θ*(d:ℝ)^3 := by positivity
    dsimp only [B]
    linarith only [upper,pos,Nat.cast_nonneg (α := ℝ) (d.choose 3)]

/-- Hölder at exponent three, with the common n^(2/3) degree scale cancelled. -/
lemma cubic_rows {n : ℕ} (hn : 0<n) (z : ℝ) (hz : 0<z) (h3 : z^3=n)
    (b D : ℝ) (hb : 0≤b) (hD : 0≤D) (f : Fin n → ℕ)
    (mass : b*z^2*D ≤ ∑ j, (f j:ℝ)) : b^3*D^3 ≤ ∑ j, (f j:ℝ)^3 := by
  have ho : (∑ j, (f j:ℝ))^3 ≤ (n:ℝ)^2*∑ j, (f j:ℝ)^3 := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := fun j => (f j:ℝ)) univ
      (by norm_num : (1:ℝ) ≤ 3) (fun j _ => Nat.cast_nonneg _)
    norm_num at h
    exact h
  have hpow := (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hb (sq_nonneg _)) hD) mass 3).trans ho
  apply le_of_mul_le_mul_left (a := (n:ℝ)^2) _ (by positivity)
  calc (n:ℝ)^2*(b^3*D^3) = (b*z^2*D)^3 := by rw [← h3]; ring
       _ ≤ _ := hpow

end E713Incidence

namespace E713Incidence

set_option maxHeartbeats 1500000 in
/-- The off-diagonal second factorial moment of common-neighbor counts has
a positive excess on any set of sufficiently high-degree vertices. Its error
is quadratic in the host order and is independent of the size of the set. -/
lemma weighted_excess (a : ℝ) (ha : 1<a) :
    ∃ d B : ℝ, 0<d ∧ 0≤B ∧ ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (X : Finset (Fin n)),
      (∀ x ∈ X, a*(n:ℝ)^(2/3:ℝ) ≤ (G.degree x:ℝ)) →
      let c := fun T : Finset (Fin n) => ((univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card : ℝ)
      d*(X.card.choose 3:ℝ) ≤ (∑ T ∈ X.powersetCard 3, c T*(c T-2)) + B*(n:ℝ)^2 := by
  let b := (1+a)/2
  have b1 : 1<b := by dsimp only [b]; linarith
  have ba : b<a := by dsimp only [b]; linarith
  have bp : 0<b := zero_lt_one.trans b1
  have b3 : 1<b^3 := one_lt_pow₀ b1 (by decide)
  let d := (b^3-1)/2
  have hd : 0<d := by dsimp [d]; linarith
  let θ := d/b^3
  have ht : 0<θ := div_pos hd (pow_pos bp 3)
  have coeff : (1-θ)*b^3=1+d := by
    dsimp only [θ,d]
    field_simp
    ring
  have ht1 : 0 ≤ 1-θ := nonneg_of_mul_nonneg_left (by rw [coeff]; positivity) (pow_pos bp 3)
  obtain ⟨B,hB,choose⟩ := cube_lower θ ht
  refine ⟨d,B,hd,hB.le,?_⟩
  let z (n : ℕ) := (n:ℝ)^(1/3:ℝ)
  have top : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop 1,top.eventually_ge_atTop (1/(a-b)),eventually_gt_atTop 0]
    with n z1 zn hn
  intro G X high c
  have hz : 0<z n := zero_lt_one.trans_le z1
  have z2 : (z n)^2=(n:ℝ)^(2/3:ℝ) := by
    dsimp only [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have z3 : (z n)^3=n := by
    dsimp only [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have deg (x) (hx : x ∈ X) : b*(z n)^2+1 ≤ (G.degree x:ℝ) := by
    have hi := high x hx
    rw [← z2] at hi
    have big := (div_le_iff₀ (sub_pos.mpr ba)).mp zn
    have zle : z n ≤ (z n)^2 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr z1)]
    have more := mul_le_mul_of_nonneg_left zle (sub_nonneg.mpr ba.le)
    linarith only [hi,big,more]
  let S := fun i => X ∩ G.neighborFinset i
  let m := fun i j => if i=j then 0 else (S i ∩ S j).card
  let D := fun i => (S i).card
  have rows := row_sums G X
  have root (i) : b*(z n)^2*(D i:ℝ) ≤ ∑ j, (m i j:ℝ) := by
    have eq : (∑ j, (m i j:ℝ)) + (D i:ℝ) = ∑ x ∈ S i, (G.degree x:ℝ) := by exact_mod_cast rows.2 i
    have h := sum_le_sum (s := S i) (fun x hx => deg x (mem_inter.mp hx).1)
    simp only [sum_const,nsmul_eq_mul] at h
    change (D i:ℝ)*(b*(z n)^2+1) ≤ _ at h
    linarith only [eq,h]
  have all : b*(z n)^2*(X.card:ℝ) ≤ ∑ i, (D i:ℝ) := by
    have eq : (∑ i, (D i:ℝ)) = ∑ x ∈ X, (G.degree x:ℝ) := by exact_mod_cast rows.1
    have h := sum_le_sum (s := X) (fun x hx => deg x hx)
    simp only [sum_const,nsmul_eq_mul] at h
    linarith only [eq,h,Nat.cast_nonneg (α:=ℝ) X.card]
  let DS := ∑ i, (D i:ℝ)^3
  let MS := ∑ i, ∑ j, (m i j:ℝ)^3
  have dsum : b^3*(X.card:ℝ)^3 ≤ DS := cubic_rows hn (z n) hz z3 b X.card bp.le (by positivity) D all
  have msum : b^3*DS ≤ MS := by
    dsimp only [DS,MS]
    rw [mul_sum]
    exact sum_le_sum (fun i _ => cubic_rows hn (z n) hz z3 b (D i) bp.le (by positivity) (m i) (root i))
  let DC := ∑ i, ((D i).choose 3:ℝ)
  let MC := ∑ i, ∑ j, ((m i j).choose 3:ℝ)
  have dCH : 6*DC ≤ DS := by
    dsimp only [DS,DC]
    rw [mul_sum]
    exact sum_le_sum (fun i _ => choose_le_cube (D i))
  have mCH : (1-θ)*MS-B*(n:ℝ)^2 ≤ 6*MC := by
    have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
      sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => choose (m i j)))
    simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    dsimp only [MS,MC]
    linarith only [h]
  let E := X.powersetCard 3
  let W := fun T : Finset (Fin n) => univ.filter (fun w => T ⊆ S w)
  have val (T) (h : T ∈ E) : ((W T).card:ℝ)=c T := by
    have xx := (mem_powersetCard.mp h).1
    congr 2
    ext v
    simp only [W,S,mem_filter,mem_univ,true_and]
    exact ⟨fun ss u hu => ((G.mem_neighborFinset _ _).mp (mem_inter.mp (ss hu)).2).symm,
      fun mem u hu => mem_inter.mpr ⟨xx hu,(G.mem_neighborFinset _ _).mpr (mem u hu).symm⟩⟩
  have ids := double_triples X S (fun _ => inter_subset_left)
  have first : ∑ T ∈ E, c T = DC := by
    rw [← sum_congr rfl val]
    dsimp only [DC,D]
    have natId : (∑ x ∈ E, (W x).card) = ∑ i, (S i).card.choose 3 := by
      convert! ids.1 using 1 <;> congr!
    exact_mod_cast natId
  have second : ∑ T ∈ E, (c T)^2 = MC+DC := by
    rw [← sum_congr rfl (fun T h => congrArg (fun x : ℝ => x^2) (val T h))]
    dsimp only [MC,DC,D]
    have natId : (∑ x ∈ E, (W x).card^2) = (∑ i, ∑ j, (m i j).choose 3) + ∑ i, (S i).card.choose 3 := by
      convert! ids.2 using 1 <;> congr!
    exact_mod_cast natId
  have weight : ∑ T ∈ E, c T*(c T-2) = MC-DC := by
    simp_rw [mul_sub,← sq,sum_sub_distrib,← sum_mul,first,second]
    ring
  have mcLower := mul_le_mul_of_nonneg_left msum ht1
  rw [←mul_assoc,coeff] at mcLower
  have d2 : (X.card:ℝ)^3 ≤ DS  := by
    have t := mul_nonneg (sub_nonneg.mpr b3.le) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) X.card) 3)
    linarith only [t,dsum]
  have gap := mul_le_mul_of_nonneg_left ((choose_le_cube X.card).trans d2) hd.le
  change _ ≤ (∑ T ∈ E, _)+_
  rw [weight]
  nlinarith only [mcLower,mCH,dCH,gap,mul_nonneg hB.le (sq_nonneg (n:ℝ))]

end E713Incidence

namespace E713Box

/-- A single macroscopic degree set needs only the global cubic moment.
Its size is fixed before the codegree cutoff is chosen. -/
lemma rich_density (s : ℕ) (η Λ : ℝ) (he : 0<η) (hc : 0<Λ) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ b=Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
    (∀ v, (G.degree v : ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ)) →
    (1+η)*(n:ℝ)^(5/3:ℝ) < 2*(G.edgeFinset.card:ℝ) →
    n^3 ≤ j*((univ.powersetCard 3).filter (fun T : Finset (Fin n) =>
        3 ≤ (univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card)).card := by
  obtain ⟨C,cubic⟩ := E713TripleMoment.cubic_codegree s
  obtain ⟨R,hR,select⟩ := E713Band.high_vertices η Λ he hc
  obtain ⟨d,B,hd,hB,weighted⟩ := E713Incidence.weighted_excess (1+η/2) (by linarith)
  let r := (R:ℝ)^3
  have hr : 0<r := pow_pos (Nat.cast_pos.mpr hR) _
  let t := d/(48*r)
  have ht : 0<t := div_pos hd (by positivity)
  have td : t*(r*48)=d := by dsimp [t]; field_simp
  let M := ⌈4*(C:ℝ)/t⌉₊+1
  have hm : 0 < M := by dsimp [M]; omega
  have ct : 4*(C:ℝ) ≤ t*M := by
    have h := Nat.le_ceil (4*(C:ℝ)/t)
    have g : 4*(C:ℝ)/t ≤ (M:ℝ) := h.trans (by dsimp only [M]; push_cast; linarith)
    linarith only [(div_le_iff₀ ht).mp g]
  let k := ⌈2*(M:ℝ)^2/t⌉₊
  refine ⟨k,?_⟩
  filter_upwards [weighted,eventually_ge_atTop (⌈4*(B+d)/t⌉₊),eventually_gt_atTop 0] with n gap large hn
  intro G free cap dense
  obtain ⟨A,hA,degs⟩ := select n hn G cap dense
  let c (T : Finset (Fin n)) := (univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card
  let Y := (univ : Finset (Fin n)).powersetCard 3
  let E := Y.filter (fun T => 3 ≤ c T)
  let H := Y.filter (fun T => M<c T)
  have moment := cubic n G free
  change ∑ T ∈ Y, c T^3 ≤ C*n^3 at moment
  have realMom : ∑ T ∈ Y, (c T:ℝ)^3 ≤ (C:ℝ)*(n:ℝ)^3 := by exact_mod_cast moment
  have heavy : (M:ℝ)*(∑ T ∈ H, (c T:ℝ)^2) ≤ (C:ℝ)*(n:ℝ)^3 := by
    rw [mul_sum]
    refine (sum_le_sum (g:=fun T => (c T:ℝ)^3) ?_).trans ((sum_le_sum_of_subset_of_nonneg (show H ⊆ Y from filter_subset _ _) (fun T _ _ => by positivity)).trans realMom)
    intro T hT
    have cmp : (M:ℝ) ≤ c T := by exact_mod_cast ((mem_filter.mp hT).2 : M<c T).le
    nlinarith only [mul_le_mul_of_nonneg_right cmp (sq_nonneg (c T:ℝ))]
  have tail : 4*(∑ T ∈ H, (c T:ℝ)^2) ≤ t*(n:ℝ)^3 := by
    apply le_of_mul_le_mul_left (a:=(M:ℝ)) _ (Nat.cast_pos.mpr hm)
    nlinarith only [heavy,mul_le_mul_of_nonneg_right ct (show 0 ≤ (n:ℝ)^3 by positivity)]
  have mass := E713Band.local_weight (A.powersetCard 3) Y (powersetCard_mono (subset_univ _)) c M
  have incl : ((A.powersetCard 3).filter (fun T => 3 ≤ c T)).card ≤ E.card :=
    card_le_card (filter_subset_filter _ (powersetCard_mono (subset_univ _)))
  have mm := mul_le_mul_of_nonneg_left (show (((A.powersetCard 3).filter (fun T => 3 ≤ c T)).card:ℝ) ≤ E.card by exact_mod_cast incl) (sq_nonneg (M:ℝ))
  have wt := gap G A degs
  change d*(A.card.choose 3:ℝ) ≤ (∑ T ∈ A.powersetCard 3, (c T:ℝ)*((c T:ℝ)-2))+B*(n:ℝ)^2 at wt
  have cube : (A.card:ℝ)^3 ≤ 48*((A.card.choose 3:ℝ)+1) := by
    exact_mod_cast E713TripleMoment.cube_le_choose A.card
  have ac : (n:ℝ) ≤ (R:ℝ)*A.card := by exact_mod_cast hA
  have n3 := pow_le_pow_left₀ (Nat.cast_nonneg _) ac 3
  rw [mul_pow] at n3
  have lower : t*(n:ℝ)^3 ≤ d*(A.card.choose 3:ℝ)+d := by
    calc _ ≤ t*(r*(A.card:ℝ)^3) := mul_le_mul_of_nonneg_left n3 ht.le
         _ ≤ t*(r*(48*((A.card.choose 3:ℝ)+1))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cube hr.le) ht.le
         _ = _ := by nlinarith only [congrArg (fun x : ℝ => x*(A.card.choose 3:ℝ)) td,td]
  have grow : 4*(B+d)/t ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast large)
  have posN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have error : 4*(B*(n:ℝ)^2+d) ≤ t*(n:ℝ)^3 := by
    have g := (div_le_iff₀ ht).mp grow
    nlinarith only [mul_le_mul_of_nonneg_right g (sq_nonneg (n:ℝ)),mul_le_mul_of_nonneg_left (one_le_pow₀ posN (n:=2)) hd.le]
  change _ ≤ (M:ℝ)^2*_+∑ T ∈ H, (c T:ℝ)^2 at mass
  have final : t*(n:ℝ)^3 ≤ (2*(M:ℝ)^2)*(E.card:ℝ) := by linarith only [lower,wt,mass,mm,tail,error]
  have ceil := (div_le_iff₀ ht).mp (Nat.le_ceil (2*(M:ℝ)^2/t))
  change _ ≤ (k:ℝ)*t at ceil
  have result : (n:ℝ)^3 ≤ (k:ℝ)*E.card := by
    apply le_of_mul_le_mul_left (a:=t) _ ht
    nlinarith only [final,mul_le_mul_of_nonneg_right ceil (Nat.cast_nonneg (α:=ℝ) E.card)]
  exact_mod_cast result

end E713Box

namespace E713Box

/-- Duplicating a coordinate preserves a positive fraction of all tuples.
At least a fixed fraction of the fibers have half the original density. -/
lemma replicate_coord {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [Nonempty Y]
    (P : X → Y → Prop) (k : ℕ)
    (many : Fintype.card X * Fintype.card Y ≤ k*∑ x, ∑ y, if P x y then 1 else 0) :
    Fintype.card X * Fintype.card (I → Y) ≤
      (2*k)^(Fintype.card I+1)*∑ x, ∑ f : I → Y, if ∀ i, P x (f i) then 1 else 0 := by
  let m := Fintype.card Y
  let q := Fintype.card I
  let d (x : X) := (univ.filter (P x)).card
  let A := univ.filter (fun x => m ≤ 2*k*d x)
  have sumd : (∑ x, d x) = ∑ x, ∑ y, if P x y then 1 else 0 := by simp only [d,card_filter]
  rw [← sumd] at many
  have hm : 0 < m := Fintype.card_pos
  have lim (x) : d x ≤ m := card_le_univ _
  have singles (x) : 2*k*d x ≤ m + if x ∈ A then 2*k*m else 0 := by
    by_cases h : x ∈ A
    · rw [if_pos h]; have := Nat.mul_le_mul_left (2*k) (lim x); omega
    · rw [if_neg h,add_zero]
      exact le_of_not_ge (fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩))
  have upper := sum_le_sum (s:=univ) (fun x _ => singles x)
  rw [← mul_sum,sum_add_distrib,← sum_filter] at upper
  simp only [sum_const,card_univ,nsmul_eq_mul,filter_mem_eq_inter,univ_inter] at upper
  have manyA : Fintype.card X ≤ A.card*(2*k) := by
    apply Nat.le_of_mul_le_mul_right _ hm
    dsimp only [m] at upper ⊢
    nlinarith only [many,upper]
  have power : ∀ x, (∑ f : I → Y, if ∀ i, P x (f i) then 1 else 0) = (d x)^q := by
    intro x
    rw [← card_filter]
    have eq : univ.filter (fun f : I → Y => ∀ i, P x (f i)) =
        Fintype.piFinset (fun _ : I => univ.filter (P x)) := by ext f; simp
    rw [eq,Fintype.card_piFinset]; simp [d,q]
  simp_rw [power]
  rw [Fintype.card_fun]
  change Fintype.card X*m^q ≤ (2*k)^(q+1)*∑ x, d x^q
  calc _ ≤ A.card*(2*k)*m^q := Nat.mul_le_mul_right _ manyA
       _ = (2*k)*(∑ _x ∈ A, m^q) := by simp; ring
       _ ≤ (2*k)*(∑ x ∈ A, (2*k*d x)^q) := by
           apply Nat.mul_le_mul_left; apply sum_le_sum; intro x hx
           exact Nat.pow_le_pow_left (mem_filter.mp hx).2 _
       _ = (2*k)^(q+1)*(∑ x ∈ A, d x^q) := by simp_rw [mul_pow,← mul_sum]; rw [pow_succ]; ring
       _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp))

lemma replicate_last {X Y V I : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype I] [Nonempty V]
    (P : X → Y → V → Prop) (k : ℕ)
    (many : Fintype.card X * Fintype.card Y * Fintype.card V ≤ k*∑ x, ∑ y, ∑ v, if P x y v then 1 else 0) :
    Fintype.card X * Fintype.card Y * Fintype.card (I → V) ≤
      (2*k)^(Fintype.card I+1)*∑ x, ∑ y, ∑ f : I → V, if ∀ i, P x y (f i) then 1 else 0 := by
  have m := replicate_coord (I:=I) (fun p : X×Y => P p.1 p.2) k
  simpa only [Fintype.card_prod,Fintype.sum_prod_type] using m (by simpa only [Fintype.card_prod,Fintype.sum_prod_type] using many)

lemma rotate {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (f : X → Y → Z → ℕ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z := by
  rw [sum_comm]; apply sum_congr rfl; intro y _; rw [sum_comm]

private lemma clone_rotate {X Y V I : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype I] [Nonempty V]
    (P : X → Y → V → Prop) (k : ℕ)
    (many : Fintype.card X * Fintype.card Y * Fintype.card V ≤ k*∑ x, ∑ y, ∑ v, if P x y v then 1 else 0) :
    Fintype.card Y * Fintype.card (I → V) * Fintype.card X ≤
    (2*k)^(Fintype.card I+1)*∑ y, ∑ f : I → V, ∑ x, @ite ℕ (∀ i, P x y (f i)) (Classical.propDecidable _) 1 0 := by
  have raw := replicate_last (I:=I) P k many
  rw [rotate] at raw
  calc _ = Fintype.card X*Fintype.card Y*Fintype.card (I→V) := by ring
       _ ≤ _ := raw
       _ = _ := by
         apply congrArg ((2*k)^(Fintype.card I+1)*·)
         apply sum_congr rfl; intro y _; apply sum_congr rfl; intro f _
         apply sum_congr rfl; intro x _
         by_cases h : ∀ i, P x y (f i) <;> simp only [h,if_true,if_false]

/-- Three consecutive coordinate duplications count the complete tripartite box. -/
lemma boxes {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (k : ℕ) :
    ∃ h : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → V → V → Prop),
      (Fintype.card V^3 ≤ k*∑ x, ∑ y, ∑ z, if P x y z then 1 else 0) →
      Fintype.card (I→V)*Fintype.card (J→V)*Fintype.card (K→V) ≤
      h*∑ f : I→V, ∑ g : J→V, ∑ l : K→V, if ∀ i j k, P (f i) (g j) (l k) then 1 else 0 := by
  let a := (2*k)^(Fintype.card K+1)
  let b := (2*a)^(Fintype.card I+1)
  let h := (2*b)^(Fintype.card J+1)
  refine ⟨h,?_⟩
  intro V _ _ P start
  have one := clone_rotate (I:=K) P k (by simpa [pow_succ] using start)
  have two := clone_rotate (I:=I) (fun y (l : K→V) x => ∀ k, P x y (l k)) a one
  have three := clone_rotate (I:=J) (fun (l : K→V) (f : I→V) y => ∀ i k, P (f i) y (l k)) b two
  refine le_trans three (le_of_eq ?_)
  apply congrArg (h*·)
  apply sum_congr rfl; intro f _; apply sum_congr rfl; intro g _; apply sum_congr rfl; intro l _
  by_cases cond : ∀ i j k, P (f i) (g j) (l k)
  · have hh : ∀ j i k, P (f i) (g j) (l k) := fun j i => cond i j
    rw [if_pos hh,if_pos cond]
  · have hh : ¬ ∀ j i k, P (f i) (g j) (l k) := fun ok => cond (fun i j => ok j i)
    simp only [cond,hh,if_false]

end E713Box

namespace E713Box

/-- Unpack the three tuples using the colour of each branch. -/
lemma rainbow_tuples (s : ℕ) (b : Fin s→Fin 3) (k : ℕ) :
    ∃ h : ℕ, ∀ (n : ℕ), 0<n → ∀ E : Finset (Finset (Fin n)), E ⊆ univ.powersetCard 3 →
      n^3 ≤ k*E.card → ∃ U : Finset (Fin s→Fin n), n^s ≤ h*U.card ∧ ∀ f ∈ U,
        ∀ i j l, b i=0 → b j=1 → b l=2 → {f i,f j,f l} ∈ E := by
  let I := {i : Fin s // b i=0}
  let J := {i : Fin s // b i=1}
  let K := {i : Fin s // b i=2}
  letI : DecidableEq I := fun _ _ => Classical.propDecidable _
  letI : DecidableEq J := fun _ _ => Classical.propDecidable _
  letI : DecidableEq K := fun _ _ => Classical.propDecidable _
  obtain ⟨h,box⟩ := boxes (I:=I) (J:=J) (K:=K) k
  refine ⟨h,?_⟩
  intro n hn E uniform many
  let V := Fin n
  have : Nonempty V := ⟨⟨0,hn⟩⟩
  let P (x y z : V) := {x,y,z} ∈ E
  let triples := (univ : Finset (V×V×V)).filter (fun t => P t.1 t.2.1 t.2.2)
  have hit : E ⊆ triples.image (fun t => {t.1,t.2.1,t.2.2}) := by
    intro e he
    obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp (uniform he)).2
    exact mem_image.mpr ⟨⟨x,y,z⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have starts : Fintype.card V^3 ≤ k*∑ x, ∑ y, ∑ z, if P x y z then 1 else 0 := by
    have cmp := many.trans (Nat.mul_le_mul_left k ((card_le_card hit).trans card_image_le))
    simpa only [triples,card_filter,Fintype.sum_prod_type,V,Fintype.card_fin] using cmp
  have mass := box V P (starts.trans (le_of_eq (by
    apply congrArg (k*·)
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _
    by_cases v : P x y z <;> simp only [v,if_true,if_false])))
  let T := (I→V) × (J→V) × (K→V)
  let map (u : T) (i : Fin s) : V := if h0 : b i=0 then u.1 ⟨i,h0⟩ else
    if h1 : b i=1 then u.2.1 ⟨i,h1⟩ else u.2.2 ⟨i,by have := (b i).isLt; omega⟩
  have z0 (u : T) (i : I) : map u i.val = u.1 i := by simp [map,i.property]
  have z1 (u : T) (i : J) : map u i.val = u.2.1 i := by simp [map,i.property]
  have z2 (u : T) (i : K) : map u i.val = u.2.2 i := by simp [map,i.property]
  let φ : T ≃ (Fin s→V) :=
    { toFun := map
      invFun := fun f => (fun i => f i.val,fun j => f j.val,fun l => f l.val)
      left_inv := fun t => Prod.ext (funext (z0 t)) (Prod.ext (funext (z1 t)) (funext (z2 t)))
      right_inv := by intro f; funext i; dsimp only [map]; split <;> simp_all }
  have total : n^s = Fintype.card (I→V)*Fintype.card (J→V)*Fintype.card (K→V) := by
    simpa only [T,V,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,mul_assoc] using (Fintype.card_congr φ).symm
  let U := (univ : Finset T).filter (fun t => ∀ (i:I) (j:J) (l:K), P (t.1 i) (t.2.1 j) (t.2.2 l))
  have count : U.card = ∑ f : I→V, ∑ g : J→V, ∑ l : K→V, if ∀ i j a, P (f i) (g j) (l a) then 1 else 0 := by
    simp only [U,T,card_filter,Fintype.sum_prod_type]
  refine ⟨U.image φ,?_,?_⟩
  · rw [card_image_of_injective _ φ.injective,total,count]
    refine mass.trans (le_of_eq ?_)
    apply congrArg (h*·)
    apply sum_congr rfl; intro f _; apply sum_congr rfl; intro g _; apply sum_congr rfl; intro l _
    by_cases a : ∀ i j k, P (f i) (g j) (l k)
    · rw [if_pos a,if_pos a]
    · rw [if_neg a,if_neg a]
  · intro f hf i j l hi hj hl
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    change {map u i,map u j,map u l} ∈ E
    have good := (mem_filter.mp hu).2 (⟨i,hi⟩:I) (⟨j,hj⟩:J) (⟨l,hl⟩:K)
    simpa only [← z0,← z1,← z2,P] using good

end E713Box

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

namespace E713Box

lemma plentiful (s : ℕ) (b : Fin s → Fin 3) (η Λ : ℝ) (he : 0<η) (hc : 0<Λ) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
    (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
    (1+η)*(n : ℝ)^(5/3 : ℝ) < 2*(G.edgeFinset.card : ℝ) →
    ∃ U : Finset (Fin s → Fin n), n^s ≤ j*U.card ∧ ∀ f ∈ U, Function.Injective f ∧
      ∀ e : Finset (Fin s), (e.card=3 ∧ ∃ i j k, b i=0 ∧ b j=1 ∧ b k=2 ∧ e={i,j,k}) →
        3 ≤ (univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)).card := by
  obtain ⟨k,rich⟩ := rich_density s η Λ he hc
  obtain ⟨h,boxes⟩ := rainbow_tuples s b k
  refine ⟨2*h,?_⟩
  filter_upwards [rich,injective_part s h,eventually_gt_atTop 0] with n many count hn
  intro G free cap dense
  let E := (univ.powersetCard 3).filter (fun T : Finset (Fin n) =>
        3 ≤ (univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card)
  obtain ⟨U,size,good⟩ := boxes n hn E (filter_subset ..) (many G free cap dense)
  refine ⟨U.filter Function.Injective,count U size,?_⟩
  intro f hf
  obtain ⟨hU,inj⟩ := mem_filter.mp hf
  refine ⟨inj,?_⟩
  rintro e ⟨_,i,j,k,hi,hj,hk,rfl⟩
  have g := (mem_filter.mp (good f hU i j k hi hj hk)).2
  simpa using g

end E713Box

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R2.H1 := by
  intro s b ε he
  let P := fun e : Finset (Fin s) => e.card=3 ∧ ∃ i j k, b i=0 ∧ b j=1 ∧ b k=2 ∧ e={i,j,k}
  have trip (e) (h : P e) : e.card=3 := h.1
  obtain ⟨C₀,bound⟩ := E713TripleMoment.cubic P trip
  obtain ⟨Λ,hΛ,trim⟩ := E713TripleMoment.cap_of_cubic C₀ (ε/2) (by positivity)
  have density := E713Box.plentiful s b (ε/2) Λ (by positivity) hΛ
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

