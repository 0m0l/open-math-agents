import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1

/-! The connected Erdős–Hajnal step reduces to module-prime forbidden graphs. -/

/- Finite homogeneous-set bounds equivalent to reciprocal-exponent Erdős–Hajnal bounds. -/

namespace EHSubstitution
open SimpleGraph Filter Finset
open scoped Classical

private def HomBound {A : Type} (G : SimpleGraph A) (s : ℕ) : Prop :=
  ∀ t : Finset A, (G.IsClique (t : Set A) ∨ G.IsIndepSet (t : Set A)) → t.card ≤ s

theorem bound_of_embedding {A B : Type} {G : SimpleGraph A} {J : SimpleGraph B}
    (f : G ↪g J) {s : ℕ} (h : HomBound J s) : HomBound G s := by
  classical
  intro t ht
  have hmap : (J.IsClique ((t.map f.toEmbedding : Finset B) : Set B) ∨
      J.IsIndepSet ((t.map f.toEmbedding : Finset B) : Set B)) := by
    rcases ht with cl | ind
    · left
      intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact f.map_rel_iff.mpr (cl ha hb (fun he => hxy (congrArg f he)))
    · right
      intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact fun hadj => ind ha hb (fun he => hxy (congrArg f he)) (f.map_rel_iff.mp hadj)
  simpa only [card_map] using h (t.map f.toEmbedding) hmap

theorem homBound_iff {A : Type} [Finite A] (G : SimpleGraph A) (s : ℕ) :
    HomBound G s ↔ G.indepNum ≤ s ∧ G.cliqueNum ≤ s := by
  constructor
  · intro h
    obtain ⟨I,hI,hi⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨C,hC,hc⟩ := G.exists_isNClique_cliqueNum
    exact ⟨hi ▸ h I (Or.inr hI),hc ▸ h C (Or.inl hC)⟩
  · intro h t ht
    rcases ht with hcl | hind
    · exact (IsClique.card_le_cliqueNum (tc := hcl)).trans h.2
    · exact (IsIndepSet.card_le_indepNum hind).trans h.1

private def PowerBound {A : Type} (H : SimpleGraph A) (K : ℕ) : Prop :=
  ∀ {B : Type} [Fintype B] (G : SimpleGraph B) (s : ℕ), 2 ≤ s →
    (¬ Nonempty (H ↪g G)) → HomBound G s → Fintype.card B ≤ s^K

theorem contains_iff {A B : Type} (H : SimpleGraph A) (G : SimpleGraph B) :
    Nonempty (H ↪g G) ↔ ∃ f : A ↪ B, H = G.comap f := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEmbedding,?_⟩
    ext a b
    exact f.map_rel_iff.symm
  · rintro ⟨f,he⟩
    refine ⟨⟨f,?_⟩⟩
    intro a b
    rw [he]
    rfl

theorem powBound_of_EH {A : Type} [Fintype A] [DecidableEq A]
    (H : SimpleGraph A) (k : ℕ)
    (h : Erdos61.IsErdosHajnalLowerBound H (fun n => (n:ℝ)^(1/((k:ℝ)+1)))) :
    ∃ K : ℕ, PowerBound H K := by
  classical
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨max N (k+1),?_⟩
  intro B _ G s hs hfree hhom
  let n := Fintype.card B
  by_cases hsmall : n<N
  · have hn1 : n ≤ 2^n := (Nat.lt_pow_self (by decide : 1<2)).le
    have hpow1 : 2^n ≤ s^n := Nat.pow_le_pow_left hs n
    have hpow2 : s^n ≤ s^(max N (k+1)) := Nat.pow_le_pow_right (by omega) (hsmall.le.trans (le_max_left ..))
    exact hn1.trans (hpow1.trans hpow2)
  let f : Fin n ≃ B := (Fintype.equivFin B).symm
  let J := G.comap f
  let jf : J ↪g G := ⟨f.toEmbedding,fun {_ _} => Iff.rfl⟩
  have noJ : ¬ ∃ g : A ↪ Fin n, H = J.comap g := by
    intro he
    obtain ⟨g⟩ := (contains_iff H J).mpr he
    exact hfree ⟨jf.comp g⟩
  have upper := (homBound_iff J s).mp (bound_of_embedding jf hhom)
  have lower := hN n (by omega) J noJ
  have hreal : (n:ℝ)^(1/((k:ℝ)+1)) ≤ s := by
    rcases lower with hI | hC
    · exact hI.trans (by exact_mod_cast upper.1)
    · exact hC.trans (by exact_mod_cast upper.2)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hreal
    (show (0:ℝ) ≤ (k:ℝ)+1 by positivity)
  rw [← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ))] at hh
  rw [show (1/((k:ℝ)+1))*((k:ℝ)+1)=1 by field_simp,Real.rpow_one] at hh
  have castEq : ((k:ℝ)+1) = ((k+1:ℕ):ℝ) := by push_cast; rfl
  rw [castEq,Real.rpow_natCast] at hh
  have power : n ≤ s^(k+1) := by exact_mod_cast hh
  exact power.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))

theorem EH_of_powBound {A : Type} [Fintype A] [DecidableEq A]
    (H : SimpleGraph A) (K : ℕ) (h : PowerBound H K) :
    Erdos61.IsErdosHajnalLowerBound H (fun n => (n:ℝ)^(1/((K:ℝ)+1))) := by
  classical
  refine Filter.eventually_atTop.mpr ⟨2^K+1,?_⟩
  intro n hn G hfree
  let s := max G.indepNum G.cliqueNum
  have hhom : HomBound G (max 2 s) := (homBound_iff G _).mpr
    ⟨(le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩
  have hb := h G (max 2 s) (le_max_left ..) (fun h => hfree ((contains_iff H G).mp h)) hhom
  rw [Fintype.card_fin] at hb
  have hs : 2<s := by
    by_contra! low
    rw [max_eq_left low] at hb
    omega
  rw [max_eq_right hs.le] at hb
  have hb' : n ≤ s^(K+1) := hb.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have power := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ))
    (show (n:ℝ) ≤ (s:ℝ)^(K+1) by exact_mod_cast hb')
    (show (0:ℝ) ≤ 1/((K:ℝ)+1) by positivity)
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ (s:ℝ))] at power
  have castEq : (((K+1:ℕ):ℝ)) = (K:ℝ)+1 := by push_cast; rfl
  rw [castEq,show ((K:ℝ)+1)*(1/((K:ℝ)+1))=1 by field_simp,Real.rpow_one] at power
  rcases le_total G.indepNum G.cliqueNum with hc | hi
  · right
    simpa only [s,max_eq_right hc] using power
  · left
    simpa only [s,max_eq_left hi] using power

end EHSubstitution

/- The finite copy-counting and binomial estimates for vertex substitution. -/

namespace EHSubstitution
open SimpleGraph Finset
open scoped Classical BigOperators

private noncomputable instance embFintype {A B : Type} [Fintype A] [Fintype B]
    (H : SimpleGraph A) (G : SimpleGraph B) : Fintype (H ↪g G) :=
  Fintype.ofInjective (fun f : H ↪g G => (f : A → B)) DFunLike.coe_injective

theorem copies_lower {A B : Type} [Fintype A] [Fintype B] (H : SimpleGraph A)
    (G : SimpleGraph B) (t : ℕ) (hA : Fintype.card A ≤ t) (hB : t ≤ Fintype.card B)
    (hit : ∀ s : Finset B, s.card=t → Nonempty (H ↪g G.induce (s : Set B))) :
    (Fintype.card B).choose (Fintype.card A) ≤ Fintype.card (H ↪g G) * t.choose (Fintype.card A) := by
  classical
  let N := Fintype.card B
  let m := Fintype.card A
  let T : Finset (Finset B) := (Finset.univ : Finset B).powersetCard t
  let image (e : H ↪g G) : Finset B := Finset.univ.map e.toEmbedding
  let family (e : H ↪g G) : Finset (Finset B) := T.filter (image e ⊆ ·)
  have size (e : H ↪g G) : (image e).card=m := by simp [image,m]
  have hsub : T ⊆ (Finset.univ : Finset (H ↪g G)).biUnion family := by
    intro s hs
    obtain ⟨_,hsize⟩ := mem_powersetCard.mp hs
    obtain ⟨e⟩ := hit s hsize
    let j : H ↪g G := (SimpleGraph.Embedding.induce (G := G) (s : Set B)).comp e
    refine mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hs,?_⟩⟩
    intro b hb
    obtain ⟨a,_,rfl⟩ := mem_map.mp hb
    exact (e a).property
  have size_family (e : H ↪g G) : (family e).card = (N-m).choose (t-m) := by
    change (((Finset.univ : Finset B).powersetCard t).filter (image e ⊆ ·)).card =
      (N-m).choose (t-m)
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by rw [size]; exact hA),
      size,card_univ]
  have bound : N.choose t ≤ Fintype.card (H ↪g G) * (N-m).choose (t-m) := by
    calc
      N.choose t = T.card := by simp [T,N]
      _ ≤ ((Finset.univ : Finset (H ↪g G)).biUnion family).card := card_le_card hsub
      _ ≤ ∑ e : H ↪g G, (family e).card := card_biUnion_le
      _ = Fintype.card (H ↪g G) * (N-m).choose (t-m) := by simp [size_family]
  have positive : 0 < (N-m).choose (t-m) := Nat.choose_pos (by omega)
  have mulBound := Nat.mul_le_mul_right (t.choose m) bound
  rw [Nat.choose_mul hA] at mulBound
  exact Nat.le_of_mul_le_mul_right
    (by simpa only [mul_assoc,mul_left_comm,mul_comm] using mulBound) positive

theorem count_cancel (N t a c : ℕ) (hN : 0 < N) (hAt : a+1 ≤ t) (hHalf : 2*t ≤ N)
    (h : N.choose (a+1) ≤ N^a*c*t.choose (a+1)) :
    N ≤ 2^(a+1)*c*t^(a+1) := by
  have hcut : N ≤ 2*(N+1-(a+1)) := by omega
  have lower : (N+1-(a+1))^(a+1) ≤ (a+1).factorial * N.choose (a+1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial N (a+1)
  have upper : (a+1).factorial * t.choose (a+1) ≤ t^(a+1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow t (a+1)
  have hm : N^a*N ≤ N^a*(2^(a+1)*c*t^(a+1)) := by
    calc
      N^a*N = N^(a+1) := (pow_succ _ _).symm
      _ ≤ (2*(N+1-(a+1)))^(a+1) := Nat.pow_le_pow_left hcut _
      _ = 2^(a+1)*(N+1-(a+1))^(a+1) := mul_pow _ _ _
      _ ≤ 2^(a+1)*((a+1).factorial * N.choose (a+1)) := Nat.mul_le_mul_left _ lower
      _ ≤ 2^(a+1)*((a+1).factorial * (N^a*c*t.choose (a+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
      _ = (N^a*(2^(a+1)*c))*((a+1).factorial*t.choose (a+1)) := by ac_rfl
      _ ≤ (N^a*(2^(a+1)*c))*t^(a+1) := Nat.mul_le_mul_left _ upper
      _ = N^a*(2^(a+1)*c*t^(a+1)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hm (Nat.pow_pos hN)

end EHSubstitution

/- Alon–Pach–Solymosi closure under substitution at one vertex. -/

namespace EHSubstitution
open SimpleGraph Finset
open scoped Classical BigOperators

private def replace {A C : Type} (H : SimpleGraph (Option A)) (F : SimpleGraph C) :
    SimpleGraph (A ⊕ C) where
  Adj
    | .inl a, .inl b => H.Adj (some a) (some b)
    | .inl a, .inr _ => H.Adj (some a) none
    | .inr _, .inl b => H.Adj none (some b)
    | .inr a, .inr b => F.Adj a b
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by
    intro a
    cases a with
    | inl a => exact H.irrefl
    | inr a => exact F.irrefl⟩

private def extensions {A B : Type} (H : SimpleGraph (Option A)) (G : SimpleGraph B)
    (f : A → B) : Set B :=
  {v | ∃ e : H ↪g G, e none=v ∧ ∀ a, e (some a)=f a}

theorem combine_embeddings {A B C : Type} [Nonempty C] {H : SimpleGraph (Option A)}
    {G : SimpleGraph B} {F : SimpleGraph C} (f : A → B)
    (e : F ↪g G.induce (extensions H G f)) :
    Nonempty (replace H F ↪g G) := by
  classical
  have lift (c : C) : ∃ j : H ↪g G, j none=(e c).val ∧ ∀ a, j (some a)=f a :=
    (e c).property
  choose j hNone hSome using lift
  let f₀ : A ⊕ C → B := Sum.elim f fun c => (e c).val
  have inj : Function.Injective f₀ := by
    intro a b same
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        let c := Classical.choice (inferInstance : Nonempty C)
        change f a=f b at same
        have h : j c (some a)=j c (some b) := by simpa only [hSome c] using same
        exact congrArg Sum.inl (Option.some.inj ((j c).injective h))
      | inr b =>
        change f a=(e b).val at same
        have h : j b (some a)=j b none := by simpa only [hSome b,hNone b] using same
        have bad : some a = (none : Option A) := (j b).injective h
        cases bad
    | inr a =>
      cases b with
      | inl b =>
        change (e a).val=f b at same
        have h : j a (some b)=j a none := by simpa only [hSome a,hNone a] using same.symm
        have bad : some b = (none : Option A) := (j a).injective h
        cases bad
      | inr b => exact congrArg Sum.inr (e.injective (Subtype.ext same))
  refine ⟨⟨⟨f₀,inj⟩,?_⟩⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      let c := Classical.choice (inferInstance : Nonempty C)
      change G.Adj (f a) (f b) ↔ H.Adj (some a) (some b)
      rw [← hSome c a,← hSome c b]
      exact (j c).map_rel_iff
    | inr b =>
      change G.Adj (f a) (e b).val ↔ H.Adj (some a) none
      rw [← hSome b a,← hNone b]
      exact (j b).map_rel_iff
  | inr a =>
    cases b with
    | inl b =>
      change G.Adj (e a).val (f b) ↔ H.Adj none (some b)
      rw [← hSome a b,← hNone a]
      exact (j a).map_rel_iff
    | inr b =>
      exact e.map_rel_iff

theorem copies_upper {A B C : Type} [Fintype A] [Fintype B] [Nonempty C]
    (H : SimpleGraph (Option A)) (G : SimpleGraph B) (F : SimpleGraph C)
    {L s : ℕ} (hL : PowerBound F L) (hs : 2 ≤ s) (hhom : HomBound G s)
    (hfree : ¬ Nonempty (replace H F ↪g G)) :
    Fintype.card (H ↪g G) ≤ (Fintype.card B)^(Fintype.card A)*s^L := by
  classical
  have extBound (f : A → B) : Fintype.card (extensions H G f) ≤ s^L := by
    exact hL (G.induce (extensions H G f)) s hs (by rintro ⟨e⟩; exact hfree (combine_embeddings f e))
      (bound_of_embedding (SimpleGraph.Embedding.induce _) hhom)
  let emb (e : H ↪g G) : Σ f : A → B, extensions H G f :=
    ⟨fun a => e (some a),⟨e none,e,rfl,fun _ => rfl⟩⟩
  have hemb : Function.Injective emb := by
    intro e₁ e₂ he
    have hs := congrArg Sigma.fst he
    have hn : e₁ none=e₂ none :=
      congrArg (fun x : Σ f : A → B, extensions H G f => x.2.val) he
    apply DFunLike.ext
    intro a
    cases a with
    | none => exact hn
    | some a => exact congrFun hs a
  calc
    _ ≤ Fintype.card (Σ f : A → B, extensions H G f) := Fintype.card_le_of_injective emb hemb
    _ = ∑ f : A → B, Fintype.card (extensions H G f) := Fintype.card_sigma
    _ ≤ ∑ _ : A → B, s^L := Finset.sum_le_sum fun f _ => extBound f
    _ = _ := by simp

theorem powBound_replace {A C : Type} [Fintype A] [Nonempty C]
    (H : SimpleGraph (Option A)) (F : SimpleGraph C) {K L : ℕ}
    (hK : PowerBound H K) (hL : PowerBound F L) :
    ∃ M : ℕ, PowerBound (replace H F) M := by
  classical
  let a := Fintype.card A
  let U := K+a+2
  refine ⟨max (U+1) ((a+1)+L+U*(a+1)),?_⟩
  intro B _ G s hs hfree hhom
  let N := Fintype.card B
  let t := s^K+a+1
  have hsp : 0<s := by omega
  have ht : t ≤ s^U := by
    have hpos : 1 ≤ s^K := Nat.pow_pos hsp
    have hsum : (a+2 : ℕ) ≤ 2^(a+2) := (Nat.lt_pow_self (by decide : 1<2)).le
    calc
      t ≤ s^K * (a+2) := by
        dsimp only [t]
        have hm := Nat.mul_le_mul_left (a+1) hpos
        nlinarith only [hm]
      _ ≤ s^K * 2^(a+2) := Nat.mul_le_mul_left _ hsum
      _ ≤ s^K * s^(a+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
      _ = s^U := by rw [← pow_add]; rfl
  by_cases small : N<2*t
  · exact small.le.trans ((Nat.mul_le_mul hs ht).trans (by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hsp (le_max_left ..)))
  have hhalf : 2*t ≤ N := by omega
  have h1 : a+1 ≤ t := by dsimp [t]; omega
  have hB : t ≤ N := by omega
  have hit (W : Finset B) (hW : W.card=t) : Nonempty (H ↪g G.induce (W : Set B)) := by
    by_contra empty
    have hb := hK (G.induce (W : Set B)) s hs empty
      (bound_of_embedding (SimpleGraph.Embedding.induce _) hhom)
    have hsize : Fintype.card (W : Set B) = W.card :=
      @Fintype.card_coe B W (inferInstance : Fintype (W : Set B))
    rw [hsize,hW] at hb
    dsimp only [t] at hb
    omega
  have upper := copies_upper H G F hL hs hhom hfree
  have lower := copies_lower H G t (by simpa [a] using h1) hB hit
  have cb : N.choose (a+1) ≤ N^a*s^L*t.choose (a+1) := by
    rw [Fintype.card_option] at lower
    exact lower.trans (Nat.mul_le_mul_right _ upper)
  have c := count_cancel N t a (s^L) (by omega) h1 hhalf cb
  calc
    N ≤ 2^(a+1)*s^L*t^(a+1) := c
    _ ≤ s^(a+1)*s^L*(s^U)^(a+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)) (Nat.pow_le_pow_left ht _)
    _ = s^((a+1)+L+U*(a+1)) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ s^(max (U+1) ((a+1)+L+U*(a+1))) := Nat.pow_le_pow_right hsp (le_max_right ..)

theorem reciprocal_replace {A C : Type} [Fintype A] [Fintype C] [Nonempty C]
    [DecidableEq A] [DecidableEq C] (H : SimpleGraph (Option A)) (F : SimpleGraph C)
    (k l : ℕ)
    (hK : Erdos61.IsErdosHajnalLowerBound H (fun n => (n:ℝ)^(1/((k:ℝ)+1))))
    (hL : Erdos61.IsErdosHajnalLowerBound F (fun n => (n:ℝ)^(1/((l:ℝ)+1)))) :
    ∃ M : ℕ, Erdos61.IsErdosHajnalLowerBound (replace H F)
      (fun n => (n:ℝ)^(1/((M:ℝ)+1))) := by
  obtain ⟨K,pH⟩ := powBound_of_EH H k hK
  obtain ⟨L,pF⟩ := powBound_of_EH F l hL
  obtain ⟨M,hr⟩ := powBound_replace H F pH pF
  exact ⟨M,EH_of_powBound _ M hr⟩

end EHSubstitution

/- A nontrivial module splits off a strictly smaller forbidden graph. -/

namespace EHSubstitution
open SimpleGraph
open scoped Classical

private def IsModule {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v ↔ G.Adj u w

private def ModularPrime {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, 2 ≤ S.card → S.card < Fintype.card V → ¬ IsModule G S

private noncomputable def outsideRepresentative {V : Type} (S : Finset V) (v : S) :
    Option {x : V // x∉S} ↪ V where
  toFun := fun a => a.elim v Subtype.val
  inj' := by
    intro a b he
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have eq : (v:V) = b.val := he
        exact (b.property (eq ▸ v.property)).elim
    | some a =>
      cases b with
      | none =>
        have eq : a.val = (v:V) := he
        exact (a.property (eq.symm ▸ v.property)).elim
      | some b => exact congrArg some (Subtype.ext he)

private noncomputable def splitEquiv {V : Type} (S : Finset V) : ({x : V // x∉S} ⊕ S) ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun := fun x => if h : x∈S then Sum.inr ⟨x,h⟩ else Sum.inl ⟨x,h⟩
  left_inv := by
    intro x
    cases x with
    | inl a => simp [a.property]
    | inr a => simp [a.property]
  right_inv := by
    intro x
    by_cases hx : x∈S <;> simp [hx]

private noncomputable def moduleIso {V : Type} (G : SimpleGraph V) (S : Finset V) (v : S)
    (hs : IsModule G S) :
    replace (G.comap (outsideRepresentative S v)) (G.induce (S : Set V)) ≃g G := by
  refine ⟨splitEquiv S,?_⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b =>
      change G.Adj a.val b.val ↔ G.Adj a.val v.val
      exact hs a.val a.property b.val b.property v.val v.property
  | inr a =>
    cases b with
    | inl b =>
      change G.Adj a.val b.val ↔ G.Adj v.val b.val
      exact ⟨fun h => ((hs b.val b.property a.val a.property v.val v.property).mp h.symm).symm,
        fun h => ((hs b.val b.property a.val a.property v.val v.property).mpr h.symm).symm⟩
    | inr b => rfl

theorem powBound_iso {A B : Type} {G : SimpleGraph A} {J : SimpleGraph B}
    (e : G ≃g J) {K : ℕ} (bound : PowerBound G K) : PowerBound J K := by
  intro C _ H s hs hf hh
  apply bound H s hs _ hh
  rintro ⟨f⟩
  exact hf ⟨f.comp e.symm.toRelEmbedding⟩

theorem prime_powBound_suffices
    (prime : ∀ {V : Type} [Fintype V] (G : SimpleGraph V), ModularPrime G → ∃ K, PowerBound G K)
    {V : Type} [Fintype V] (G : SimpleGraph V) : ∃ K, PowerBound G K := by
  classical
  generalize hg : Fintype.card V = m
  induction m using Nat.strong_induction_on generalizing V with
  | h m ih =>
    by_cases hprime : ModularPrime G
    · exact prime G hprime
    · unfold ModularPrime at hprime
      push Not at hprime
      obtain ⟨S,h2,hS,hm⟩ := hprime
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<S.card by omega)
      let J := G.comap (outsideRepresentative S ⟨v,hv⟩)
      let F := G.induce (S : Set V)
      let : Nonempty S := ⟨⟨v,hv⟩⟩
      have cardF : Fintype.card S = S.card := Fintype.card_coe S
      have cardJ : Fintype.card (Option {x : V // x∉S}) = m-S.card+1 := by
        rw [Fintype.card_option,Fintype.card_subtype_compl,cardF,hg]
      obtain ⟨K,k⟩ := ih (m-S.card+1) (by omega) J cardJ
      obtain ⟨L,l⟩ := ih S.card (by omega) F cardF
      obtain ⟨M,hM⟩ := powBound_replace J F k l
      exact ⟨M,powBound_iso (moduleIso G S ⟨v,hv⟩ hm) hM⟩

theorem assigned_from_prime
    (prime : ∀ (m : ℕ) (H : SimpleGraph (Fin m)), ModularPrime H →
      ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n:ℝ)^(1/((k:ℝ)+1)))) :
    OMA.R_Erdos61_erdos_61_R1_H2_R1.H2 := by
  classical
  have all_prime {V : Type} [Fintype V] (G : SimpleGraph V) (hG : ModularPrime G) :
      ∃ k, PowerBound G k := by
    let f := (Fintype.equivFin V).symm
    let H := G.comap f
    have prime_H : ModularPrime H := by
      intro S h2 hS hm
      let T := S.map f.toEmbedding
      have hT : T.card=S.card := Finset.card_map _
      have fm : IsModule G T := by
        intro u hu v hv w hw
        obtain ⟨u',rfl⟩ := f.surjective u
        obtain ⟨v',hv',rfl⟩ := Finset.mem_map.mp hv
        obtain ⟨w',hw',rfl⟩ := Finset.mem_map.mp hw
        have hu' : u' ∉ S := fun hu' => hu (Finset.mem_map.mpr ⟨u',hu',rfl⟩)
        exact hm u' hu' v' hv' w' hw'
      have hh : T.card<Fintype.card V := by
        rw [hT]
        simpa [f] using hS
      exact hG T (hT.symm ▸ h2) hh fm
    obtain ⟨k,hk⟩ := prime _ H prime_H
    obtain ⟨K,p⟩ := powBound_of_EH H k hk
    let e : H ≃g G := ⟨f,fun {_ _} => Iff.rfl⟩
    exact ⟨K,powBound_iso e p⟩
  intro m H _ _ _ _
  obtain ⟨k,p⟩ := prime_powBound_suffices (fun G hG => all_prime G hG) H
  exact ⟨k,EH_of_powBound H k p⟩

end EHSubstitution

/- Trivial forbidden graphs in the module-prime reduction. -/

namespace EHSubstitution
open SimpleGraph Finset
open scoped Classical

theorem powerBound_small (m : ℕ) (hm : m ≤ 2) (H : SimpleGraph (Fin m)) : PowerBound H 1 := by
  classical
  intro B _ G s hs avoid hom
  simp only [pow_one]
  by_contra! many
  have nonempty : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  interval_cases m
  · apply avoid
    refine ⟨⟨⟨Fin.elim0,fun i _ _ => Fin.elim0 i⟩,?_⟩⟩
    intro a _
    exact Fin.elim0 a
  · let b : B := Classical.choice nonempty
    apply avoid
    refine ⟨⟨⟨fun _ => b,fun _ _ _ => Subsingleton.elim _ _⟩,?_⟩⟩
    intro a c
    have hc : a=c := Subsingleton.elim _ _
    rw [hc]
    change G.Adj b b ↔ H.Adj c c
    exact iff_of_false (G.irrefl) (H.irrefl)
  · have hEdge : ∃ a b : B, G.Adj a b := by
      by_contra! he
      have hs' := hom (Finset.univ : Finset B) (Or.inr (fun a _ b _ _ => he a b))
      simp only [Finset.card_univ] at hs'
      omega
    have hNonedge : ∃ a b : B, a ≠ b ∧ ¬G.Adj a b := by
      by_contra! he
      have hs' := hom (Finset.univ : Finset B) (Or.inl (fun a _ b _ hab => he a b hab))
      simp only [Finset.card_univ] at hs'
      omega
    have pair : ∃ a b : B, a ≠ b ∧ (G.Adj a b ↔ H.Adj 0 1) := by
      by_cases hh : H.Adj 0 1
      · obtain ⟨a,b,h⟩ := hEdge
        exact ⟨a,b,h.ne,iff_of_true h hh⟩
      · obtain ⟨a,b,hab,h⟩ := hNonedge
        exact ⟨a,b,hab,iff_of_false h hh⟩
    obtain ⟨a,b,hab,pair⟩ := pair
    let f : Fin 2 → B := ![a,b]
    have inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f,Ne.symm hab]
    apply avoid
    refine ⟨⟨⟨f,inj⟩,?_⟩⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact iff_of_false G.irrefl H.irrefl
    · exact pair
    · exact ⟨fun h => (pair.mp h.symm).symm,fun h => (pair.mpr h.symm).symm⟩
    · exact iff_of_false G.irrefl H.irrefl

end EHSubstitution

/- Prime forbidden graphs below four vertices are trivial cases. -/

namespace EHSubstitution
open SimpleGraph
open scoped Classical

theorem no_prime_three (G : SimpleGraph (Fin 3)) : ¬ ModularPrime G := by
  intro prime
  have obstruction (i j k : Fin 3) (hij : i ≠ j)
      (cover : ∀ u : Fin 3, u=i ∨ u=j ∨ u=k)
      (adj : G.Adj k i ↔ G.Adj k j) : False := by
    let S : Finset (Fin 3) := {i,j}
    have cardS : S.card=2 := by simp [S,hij]
    apply prime S (by omega) (by simp [cardS])
    intro u hu a ha b hb
    have uk : u=k := by
      rcases cover u with e | e | e
      · exact (hu (by simp [S,e])).elim
      · exact (hu (by simp [S,e])).elim
      · exact e
    subst u
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact adj
    · exact adj.symm
    · rfl
  by_cases h0 : G.Adj 0 1 ↔ G.Adj 0 2
  · exact obstruction 1 2 0 (by decide) (by decide) h0
  by_cases h1 : G.Adj 0 1 ↔ G.Adj 1 2
  · exact obstruction 0 2 1 (by decide) (by decide) ((G.adj_comm 1 0).trans h1)
  have h2 : G.Adj 0 2 ↔ G.Adj 1 2 := by tauto
  exact obstruction 0 1 2 (by decide) (by decide)
    ((G.adj_comm 2 0).trans (h2.trans (G.adj_comm 1 2)))

theorem assigned_from_prime_ge_four
    (prime : ∀ (m : ℕ) (H : SimpleGraph (Fin m)), 4 ≤ m → ModularPrime H →
      ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n:ℝ)^(1/((k:ℝ)+1)))) :
    OMA.R_Erdos61_erdos_61_R1_H2_R1.H2 := by
  apply assigned_from_prime
  intro m H hprime
  by_cases h : 4 ≤ m
  · exact prime m H h hprime
  have hsmall : m ≤ 2 := by
    by_contra! hsmall
    have he : m=3 := by omega
    subst m
    exact no_prime_three H hprime
  exact ⟨1,EH_of_powBound H 1 (powerBound_small m hsmall H)⟩

end EHSubstitution

/-
Reduce the connected reciprocal-exponent branch to module-prime forbidden graphs.
The finite copy-counting proof is the single-vertex form of the substitution
theorem of Alon, Pach, and Solymosi (2001). The remaining cases are separated at
five vertices, where the required bounds are known in the literature.
-/

namespace OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1
open SimpleGraph EHSubstitution

/-- The prime forbidden graphs on four or five vertices. -/
def H1 : Prop := ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    4 ≤ m → m ≤ 5 →
    (∀ S : Finset (Fin m), 2 ≤ S.card → S.card < m →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n:ℝ)^(1/((k:ℝ)+1)))

/-- Prime forbidden graphs on at least six vertices. -/
def H2 : Prop := ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    6 ≤ m →
    (∀ S : Finset (Fin m), 2 ≤ S.card → S.card < m →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n:ℝ)^(1/((k:ℝ)+1)))

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R1_H2_R1.H2 := by
  intro lo hi
  apply assigned_from_prime_ge_four
  intro m H h4 hprime
  have modfree : ∀ S : Finset (Fin m), 2 ≤ S.card → S.card < m →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w) := by
    simpa only [ModularPrime,IsModule,Fintype.card_fin] using hprime
  by_cases h : m ≤ 5
  · exact lo m H h4 h modfree
  · exact hi m H (by omega) modfree

end OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1

