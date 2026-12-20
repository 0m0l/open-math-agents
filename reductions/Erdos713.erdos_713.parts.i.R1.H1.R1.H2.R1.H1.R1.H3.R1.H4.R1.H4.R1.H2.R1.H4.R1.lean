import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1

/-!
The ordered-pair colouring criterion is the zero uniform Turán-density
characterization of Reiher, Rödl and Schacht. A capped incidence graph supplies
a linear-sized set on which the positive triples are uniformly dense. Removing
few triples preserves this density with a slightly larger tolerance. Thus
ordinary three-uniform hypergraph removal upgrades one copy to a positive
density of labelled copies. The same removal hypothesis controls the heavy
codegree tail: each large common neighborhood has a Ramsey certificate, and
each deleted light triple is charged only a bounded number of times.
-/

open SimpleGraph Finset Filter
open scoped Classical Topology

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

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713Certificate

/-- A complete bounded-codegree branch family cannot have positive density
in a capped host free of the complete three-witness expansion. -/
lemma sparse (s k L : ℕ) (Λ : ℝ) (hΛ : 0<Λ) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : SimpleGraph (Fin n)),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ b=Sum.inr (e,k) ∧ i ∈ e.val)).Free H → (∀ v, (H.degree v : ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ)) →
    ∀ U : Finset (Fin s → Fin n), n^s ≤ k*U.card →
    (∀ f ∈ U, Function.Injective f ∧ ∀ e : Finset (Fin s), e.card=3 →
      let W := univ.filter (fun w => ∀ i ∈ e, H.Adj (f i) w)
      3 ≤ W.card ∧ W.card ≤ L) → False := by
  let C := 2^s*s*L*k
  let z (n : ℕ) := (n:ℝ)^(1/3:ℝ)
  have top : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop 1,top.eventually_gt_atTop ((C:ℝ)*(Λ+2)),eventually_ge_atTop 1]
    with n z1 zC n1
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
  intro H free hd U num good
  have capN (v) : H.degree v ≤ D := by
    have lo := hd v
    rw [← z2] at lo
    exact_mod_cast lo.trans (Nat.le_ceil _)
  apply free
  apply E713Triple.private_witnesses H (fun e : Finset (Fin s) => e.card=3) (fun _ h => h) D L capN U good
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


/-- Every triple with a Ramsey-sized common neighborhood has a certificate:
s branches with all their triple codegrees between three and the heavy
threshold. Every such triple of branches is also witnessed by the original
triple. -/
lemma certificate (ramsey : ∀ s : ℕ, ∃ D : ℕ, ∀ (V : Type) (U : Finset V) (red : Finset V → Prop), D ≤ U.card →
    (∃ A ⊆ U, A.card=s ∧ ∀ T ∈ A.powersetCard 3, red T) ∨
    (∃ A ⊆ U, A.card=s ∧ ∀ T ∈ A.powersetCard 3, ¬red T)) (s : ℕ) :
    ∃ D : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ b=Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
    let W := fun T : Finset (Fin n) => univ.filter (fun w => ∀ u ∈ T, G.Adj u w)
    ∀ T : Finset (Fin n), T.card=3 → D ≤ (W T).card →
      ∃ f : Fin s ↪ Fin n, ∀ e : Finset (Fin s), e.card=3 →
        T ⊆ W (e.image f) ∧ (W (e.image f)).card < s+2^s*3 := by
  obtain ⟨D,force⟩ := ramsey s
  refine ⟨D,?_⟩
  intro n G free W T ct high
  let L (Q : Finset (Fin n)) := (W Q).card < s+2^s*3
  rcases force (Fin n) (W T) L high with ⟨A,sub,card,all⟩ | ⟨A,sub,card,all⟩
  · let bij := (A.equivFinOfCardEq card).symm
    let f := bij.toEmbedding.trans (Function.Embedding.subtype (fun v => v ∈ A))
    refine ⟨f,?_⟩
    intro e sized
    have hQ : e.image f ∈ A.powersetCard 3 := by
      apply mem_powersetCard.mpr
      refine ⟨?_,by rw [card_image_of_injective _ f.injective,sized]⟩
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (bij i).property
    refine ⟨?_,all _ hQ⟩
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro u hu
    have hh := sub ((mem_powersetCard.mp hQ).1 hu)
    exact ((mem_filter.mp hh).2 v hv).symm
  · obtain ⟨Q,hq,low⟩ := E713TripleMoment.light_in G free A card.ge
    apply False.elim (all _ hq ?_)
    dsimp only [L,W]
    convert! low using 1 <;> congr!

end E713Certificate

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1

/-- Finite two-colour Ramsey theorem for triples. -/
def H1 : Prop := ∀ s : ℕ, ∃ D : ℕ, ∀ (V : Type) (U : Finset V) (red : Finset V → Prop), D ≤ U.card →
    (∃ A ⊆ U, A.card=s ∧ ∀ T ∈ A.powersetCard 3, red T) ∨
    (∃ A ⊆ U, A.card=s ∧ ∀ T ∈ A.powersetCard 3, ¬red T)

/-- The one-copy implication of the ordered-pair colouring theorem,
in its vertex-subset uniform-density formulation. -/
def H2 : Prop := ∀ (s : ℕ) (q : Fin s → Fin s → Fin 3) (d : ℝ), 0<d →
    ∃ β : ℝ, 0<β ∧ ∃ N : ℕ, ∀ (n : ℕ) (A : Finset (Fin n)) (E : Finset (Finset (Fin n))),
      N ≤ A.card → E ⊆ A.powersetCard 3 → (∀ X ⊆ A, d*(X.card.choose 3 : ℝ)-β*(A.card:ℝ)^3 ≤ ((E ∩ X.powersetCard 3).card:ℝ)) →
      let P := fun e : Finset (Fin s) => e.card=3 ∧ ∃ i j k, i<j ∧ j<k ∧
      e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2
      ∃ f : Fin s → Fin n, Function.Injective f ∧ (∀ i, f i ∈ A) ∧ ∀ e, P e → e.image f ∈ E

/-- The labelled three-uniform hypergraph removal lemma. -/
def H3 : Prop := ∀ (s : ℕ) (P : Finset (Fin s) → Prop), (∀ e, P e → e.card=3) →
    ∀ γ : ℝ, 0<γ → ∃ k N : ℕ, ∀ (n : ℕ) (A : Finset (Fin n)) (E : Finset (Finset (Fin n))),
      N ≤ A.card → E ⊆ A.powersetCard 3 →
      (∃ U : Finset (Fin s → Fin n), A.card^s ≤ k*U.card ∧ ∀ f ∈ U, Function.Injective f ∧ (∀ i, f i ∈ A) ∧ ∀ e, P e → e.image f ∈ E) ∨
      ∃ D ⊆ E, (D.card:ℝ) ≤ γ*(A.card:ℝ)^3 ∧ ¬ ∃ f : Fin s → Fin n, Function.Injective f ∧ (∀ i, f i ∈ A) ∧ ∀ e, P e → e.image f ∈ (E \ D)

/-- Positive excess in the common-neighbor second moment on sets of high-degree vertices. -/
def H4 : Prop := ∀ a : ℝ, 1<a → ∃ d B : ℝ, 0<d ∧ 0≤B ∧ ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (X : Finset (Fin n)),
      (∀ x ∈ X, a*(n:ℝ)^(2/3:ℝ) ≤ (G.degree x:ℝ)) →
      let c := fun T : Finset (Fin n) => ((univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card : ℝ)
      d*(X.card.choose 3:ℝ) ≤ (∑ T ∈ X.powersetCard 3, c T*(c T-2)) + B*(n:ℝ)^2

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713Certificate

/-- Remove a small number of bounded-codegree triples to destroy every
complete base. Each removed triple can be charged by only boundedly many
Ramsey certificates. -/
lemma few_huge (ramsey : ∀ s : ℕ, ∃ D : ℕ, ∀ (V : Type) (U : Finset V) (red : Finset V → Prop), D ≤ U.card →
    (∃ A ⊆ U, A.card=s ∧ ∀ T ∈ A.powersetCard 3, red T) ∨
    (∃ A ⊆ U, A.card=s ∧ ∀ T ∈ A.powersetCard 3, ¬red T)) (removal : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3)
    (s : ℕ) (Λ : ℝ) (hΛ : 0<Λ) :
    ∃ D : ℕ, 0<D ∧ ∀ β : ℝ, 0<β → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card=3} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ b=Sum.inr (e,k) ∧ i ∈ e.val)).Free G → (∀ v, (G.degree v:ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ)) →
      let W := fun T : Finset (Fin n) => univ.filter (fun w => ∀ u ∈ T, G.Adj u w)
      (((univ.powersetCard 3).filter (fun T => D<(W T).card)).card:ℝ) ≤ β*(n:ℝ)^3 := by
  let M := s+2^s*3
  have hM : 0<M := by dsimp only [M]; positivity
  obtain ⟨D,cert⟩ := certificate ramsey s
  refine ⟨D+1,by omega,?_⟩
  intro β hβ
  let γ := β/(M:ℝ)^3
  have hg : 0<γ := div_pos hβ (by positivity)
  obtain ⟨k,N,clear⟩ := removal s (fun e => e.card=3) (fun _ h => h) γ hg
  filter_upwards [sparse s k M Λ hΛ,eventually_ge_atTop N] with n notMany big
  intro G free cap W
  let Y := (univ : Finset (Fin n)).powersetCard 3
  let E := Y.filter (fun Q => 3 ≤ (W Q).card ∧ (W Q).card < M)
  let Heavy := Y.filter (fun T => D+1<(W T).card)
  have nN : N ≤ (univ : Finset (Fin n)).card := by simpa using big
  have sub : E ⊆ Y := filter_subset ..
  obtain ⟨Z,subZ,cost,avoid⟩ := (clear n univ E nN sub).resolve_left (by
    rintro ⟨U,many,good⟩
    apply notMany G free cap U (by simpa using many)
    intro f hf
    obtain ⟨inj,_,pos⟩ := good f hf
    refine ⟨inj,?_⟩
    intro e he
    have hh := (mem_filter.mp (pos e he)).2
    have eq : W (e.image f) = univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w) := by
      ext w
      simp [W,forall_mem_image]
    dsimp only
    rw [←eq]
    exact ⟨hh.1,hh.2.le⟩)
  have charge : Heavy ⊆ Z.biUnion (fun Q => (W Q).powersetCard 3) := by
    intro T ht
    obtain ⟨trip,large⟩ := mem_filter.mp ht
    have ct := (mem_powersetCard.mp trip).2
    obtain ⟨f,valid⟩ := cert n G free T ct (by change D ≤ (W T).card; omega)
    by_contra outside
    apply avoid
    refine ⟨f,f.injective,fun _ => mem_univ _,?_⟩
    intro e he
    obtain ⟨inside,light⟩ := valid e he
    have size : 3 ≤ (W (e.image f)).card := by
      rw [← ct]
      convert! card_le_card inside using 1 <;> congr!
    have light' : (W (e.image f)).card < M := by convert! light using 1 <;> congr!
    have inE : e.image f ∈ E := mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_image_of_injective _ f.injective,he]⟩,size,light'⟩
    refine Finset.mem_sdiff.mpr ⟨inE,?_⟩
    intro deleted
    apply outside
    apply mem_biUnion.mpr
    refine ⟨_,deleted,mem_powersetCard.mpr ⟨?_,ct⟩⟩
    convert! inside using 1 <;> congr!
  have count : Heavy.card ≤ M^3*Z.card := by
    calc _ ≤ (Z.biUnion (fun Q => (W Q).powersetCard 3)).card := card_le_card charge
         _ ≤ ∑ Q ∈ Z, ((W Q).powersetCard 3).card := card_biUnion_le
         _ ≤ ∑ _Q ∈ Z, M^3 := by
           apply sum_le_sum
           intro Q hQ
           rw [card_powersetCard]
           exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (mem_filter.mp (subZ hQ)).2.2.le 3)
         _ = _ := by simp [mul_comm]
  have cost' : (Z.card:ℝ) ≤ γ*(n:ℝ)^3 := by simpa using cost
  have mul := mul_le_mul_of_nonneg_left cost' (pow_nonneg (Nat.cast_nonneg (α:=ℝ) M) 3)
  have norm : (M:ℝ)^3*γ=β := by dsimp only [γ]; field_simp
  have count' : (Heavy.card:ℝ) ≤ (M:ℝ)^3*Z.card := by exact_mod_cast count
  calc (Heavy.card:ℝ) ≤ (M:ℝ)^3*Z.card := count'
       _ ≤ _ := by rwa [← mul_assoc,norm] at mul

/-- A uniform cubic moment and a vanishing count give a vanishing squared
mass. The truncation used in this interpolation can depend on the error. -/
lemma squared_tail (ramsey : ∀ s : ℕ, ∃ D : ℕ, ∀ (V : Type) (U : Finset V) (red : Finset V → Prop), D ≤ U.card →
    (∃ A ⊆ U, A.card=s ∧ ∀ T ∈ A.powersetCard 3, red T) ∨
    (∃ A ⊆ U, A.card=s ∧ ∀ T ∈ A.powersetCard 3, ¬red T)) (removal : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3) :
    ∀ (s : ℕ) (Λ : ℝ), 0<Λ → ∃ M : ℕ, 0<M ∧ ∀ γ : ℝ, 0<γ →
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G → (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
      let c := fun T : Finset (Fin n) => (univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card
      (∑ T ∈ (univ.powersetCard 3).filter (fun t => M<c t), (c T:ℝ)^2) ≤ γ*(n:ℝ)^3 := by
  intro s Λ hΛ
  obtain ⟨C,cubic⟩ := E713TripleMoment.cubic_codegree s
  obtain ⟨D,hD,few⟩ := few_huge ramsey removal s Λ hΛ
  refine ⟨D,hD,?_⟩
  intro γ hg
  let K := 1+(2*(C:ℝ))/γ
  have hK : 0<K := by dsimp only [K]; positivity
  let β := γ/(2*K^2)
  have hb : 0<β := div_pos hg (by positivity)
  filter_upwards [few β hb] with n countAt
  intro G free cap c
  let Y := (univ : Finset (Fin n)).powersetCard 3
  let H := Y.filter (fun t => D<c t)
  have num : (H.card:ℝ) ≤ β*(n:ℝ)^3 := countAt G free cap
  have cub : ∑ t ∈ Y, (c t:ℝ)^3 ≤ (C:ℝ)*(n:ℝ)^3 := by
    dsimp only [Y,c]
    exact_mod_cast cubic n G free
  have each (t) : (c t:ℝ)^2 ≤ K^2+(c t:ℝ)^3/K := by
    by_cases h : (c t:ℝ)≤K
    · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans (le_add_of_nonneg_right (by positivity))
    · have big := mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg (c t:ℝ))
      apply le_of_mul_le_mul_right (a := K) _ hK
      rw [add_mul,div_mul_cancel₀ _ hK.ne']
      nlinarith only [big,pow_nonneg hK.le 3]
  have sum := sum_le_sum (s := H) (fun t _ => each t)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div] at sum
  have less : ∑ t ∈ H, (c t:ℝ)^3 ≤ (C:ℝ)*(n:ℝ)^3 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)).trans cub
  have mult : (H.card:ℝ)*K^2 ≤ (γ/2)*(n:ℝ)^3 := by
    have h := mul_le_mul_of_nonneg_right num (sq_nonneg K)
    have eq : β*K^2=γ/2 := by dsimp only [β]; field_simp
    nlinarith only [h,congrArg (fun u : ℝ => u*(n:ℝ)^3) eq]
  have factor : (C:ℝ) ≤ (γ/2)*K := by
    dsimp only [K]; field_simp; linarith
  have tail : (∑ t ∈ H, (c t:ℝ)^3)/K ≤ (γ/2)*(n:ℝ)^3 := by
    rw [div_le_iff₀ hK]
    nlinarith only [less,mul_le_mul_of_nonneg_right factor (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3)]
  change (∑ t ∈ H, (c t:ℝ)^2) ≤ _
  linarith only [sum,mult,tail]

end E713Certificate

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1

lemma uniform_band (tail : ∀ (s : ℕ) (Λ : ℝ), 0<Λ → ∃ M : ℕ, 0<M ∧ ∀ γ : ℝ, 0<γ →
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G → (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
      let c := fun T : Finset (Fin n) => (univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card
      (∑ T ∈ (univ.powersetCard 3).filter (fun t => M<c t), (c T:ℝ)^2) ≤ γ*(n:ℝ)^3) (weighted : H4) : ∀ (s : ℕ) (η Λ : ℝ), 0<η → 0<Λ → ∃ d : ℝ, 0<d ∧ ∃ R : ℕ,
    ∀ β : ℝ, 0<β → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G → (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
    (1+η)*(n : ℝ)^(5/3 : ℝ) < 2*(G.edgeFinset.card : ℝ) →
    ∃ A : Finset (Fin n), n ≤ R*A.card ∧
      let E := (A.powersetCard 3).filter (fun T : Finset (Fin n) => 3 ≤ (univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card)
      ∀ X ⊆ A, d*(X.card.choose 3 : ℝ)-β*(A.card:ℝ)^3 ≤ ((E ∩ X.powersetCard 3).card:ℝ) := by
  intro s η Λ he hΛ
  obtain ⟨M,hM,heavy⟩ := tail s Λ hΛ
  obtain ⟨d,B,hd,hB,moment⟩ := weighted (1+η/2) (by linarith)
  obtain ⟨R,hR,select⟩ := E713Band.high_vertices η Λ he hΛ
  let m := (M:ℝ)^2
  let r := (R:ℝ)^3
  have hm : 0 < m := sq_pos_of_pos (Nat.cast_pos.mpr hM)
  have hr : 0<r := pow_pos (Nat.cast_pos.mpr hR) _
  refine ⟨d/m,div_pos hd hm,R,?_⟩
  intro β hβ
  let γ := β*m/(2*r)
  have hg : 0<γ := div_pos (mul_pos hβ hm) (by positivity)
  have eq : 2*γ*r = β*m := by dsimp only [γ]; field_simp
  filter_upwards [heavy γ hg,moment,eventually_gt_atTop (⌈B/γ⌉₊),eventually_gt_atTop 0]
    with n tailAt momentAt big hn
  intro G free cap dense
  obtain ⟨A,aN,degs⟩ := select n hn G cap dense
  refine ⟨A,aN,?_⟩
  let c (T : Finset (Fin n)) := (univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card
  let E := (A.powersetCard 3).filter (fun T => 3 ≤ c T)
  change ∀ X ⊆ A, d/m*(X.card.choose 3:ℝ)-β*(A.card:ℝ)^3 ≤ ((E ∩ X.powersetCard 3).card:ℝ)
  intro X sub
  have mom := momentAt G X (fun v hv => degs v (sub hv))
  have tailG := tailAt G free cap
  let Y := (univ : Finset (Fin n)).powersetCard 3
  have wgt := E713Band.local_weight (X.powersetCard 3) Y (powersetCard_mono (subset_univ _)) c M
  have eqE : (X.powersetCard 3).filter (fun T => 3 ≤ c T) = E ∩ X.powersetCard 3 := by
    ext T
    simp only [E,mem_filter,mem_inter,mem_powersetCard]
    exact ⟨fun h => ⟨⟨⟨h.1.1.trans sub,h.1.2⟩,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [eqE] at wgt
  have nc : (n:ℝ) ≤ (R:ℝ)*A.card := by exact_mod_cast aN
  have n3 := pow_le_pow_left₀ (Nat.cast_nonneg _) nc 3
  rw [mul_pow] at n3
  change (n:ℝ)^3 ≤ r*(A.card:ℝ)^3 at n3
  have size : 2*γ*(n:ℝ)^3 ≤ β*m*(A.card:ℝ)^3 := by
    rw [← eq]
    nlinarith only [mul_le_mul_of_nonneg_left n3 (show 0 ≤ 2*γ by positivity)]
  have dom : B*(n:ℝ)^2 ≤ γ*(n:ℝ)^3 := by
    have grow : B/γ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast big.le)
    have lim := (div_le_iff₀ hg).mp grow
    nlinarith only [mul_le_mul_of_nonneg_right lim (sq_nonneg (n:ℝ))]
  change ∑ T ∈ Y.filter (fun t => M < c t), (c T:ℝ)^2 ≤ γ*(n:ℝ)^3 at tailG
  change d*(X.card.choose 3:ℝ) ≤ (∑ T ∈ X.powersetCard 3, (c T:ℝ)*((c T:ℝ)-2)) + B*(n:ℝ)^2 at mom
  change _ ≤ m*((E ∩ X.powersetCard 3).card:ℝ)+_ at wgt
  apply le_of_mul_le_mul_left (a := m) _ hm
  have mult : m*(d/m)=d := by field_simp
  nlinarith only [mom,wgt,tailG,dom,size,congrArg (fun t : ℝ => t*(X.card.choose 3:ℝ)) mult]

private lemma deletion_loss {V : Type} [DecidableEq V] (E D X : Finset (Finset V)) :
    (E ∩ X).card ≤ ((E \ D) ∩ X).card+D.card := by
  have sub : E ∩ X ⊆ ((E \ D) ∩ X) ∪ D := by
    intro e he
    by_cases h : e ∈ D
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_inter.mp he).1,h⟩,(mem_inter.mp he).2⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro ramsey force removal weighted s q η Λ he hΛ
  have band := uniform_band (E713Certificate.squared_tail ramsey removal) weighted
  let P := fun e : Finset (Fin s) => e.card=3 ∧ ∃ i j k, i<j ∧ j<k ∧
      e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2
  obtain ⟨d,hd,R,sets⟩ := band s η Λ he hΛ
  obtain ⟨β,hβ,N,find⟩ := force s q d hd
  obtain ⟨k,N',clear⟩ := removal s P (fun _ h => h.1) (β/2) (by positivity)
  refine ⟨R^s*k,?_⟩
  filter_upwards [sets (β/2) (by positivity),eventually_gt_atTop (R*(N+N'))] with n bandAt large
  intro G free cap dense
  obtain ⟨A,lin,lower⟩ := bandAt G free cap dense
  let E := (A.powersetCard 3).filter (fun T : Finset (Fin n) => 3 ≤ (univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card)
  have sub : E ⊆ A.powersetCard 3 := filter_subset ..
  have cardA : N+N' ≤ A.card := by
    by_contra! contra
    exact (not_lt_of_ge (lin.trans (Nat.mul_le_mul_left _ contra.le))) large
  have packed : ∃ U : Finset (Fin s → Fin n), A.card^s ≤ k*U.card ∧ ∀ f ∈ U, Function.Injective f ∧ (∀ i, f i ∈ A) ∧ ∀ e, P e → e.image f ∈ E := by
    rcases clear n A E ((Nat.le_add_left N' N).trans cardA) sub with copies | ⟨D,_,size,avoid⟩
    · exact copies
    · exfalso
      apply avoid
      apply find n A (E \ D) ((Nat.le_add_right N N').trans cardA) (sdiff_subset.trans sub)
      intro X hX
      have hv := lower X hX
      change _ ≤ ((E ∩ X.powersetCard 3).card:ℝ) at hv
      have loss : ((E ∩ X.powersetCard 3).card:ℝ) ≤ ((E \ D) ∩ X.powersetCard 3).card + (D.card:ℝ) := by
        exact_mod_cast deletion_loss E D (X.powersetCard 3)
      linarith only [hv,loss,size]
  obtain ⟨U,many,valid⟩ := packed
  refine ⟨U,?_,?_⟩
  · calc n^s ≤ (R*A.card)^s := Nat.pow_le_pow_left lin s
         _ ≤ (R^s*k)*U.card := by rw [mul_pow,mul_assoc]; exact Nat.mul_le_mul_left _ many
  · intro f hf
    obtain ⟨inj,_,copy⟩ := valid f hf
    refine ⟨inj,?_⟩
    intro e he
    have pos := (mem_filter.mp (copy e he)).2
    change 3 ≤ (univ.filter (fun w => ∀ u ∈ e.image f, G.Adj u w)).card at pos
    simpa only [forall_mem_image] using pos

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
