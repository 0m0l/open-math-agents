import OMAReductions.R_Green69_green_69_R1

/-!
Green 69 for k ≥ 3, reduced to a sparse pairing question and a geometric
criterion for many concurrent joins.

A record is one physical line, marked at three distinct points. A matching
of records may have several possible partners for a particular point.
A second moment argument recovers one-to-one point correspondences on
a dense subfamily if each role uses only linearly many point pairs.
The argument can be applied again to any dense subset. Earlier partners
lie outside every later domain. Pigeonholing the three possible pivots
gives as many disjoint families of joins as desired at one common pivot.
-/
namespace OMA.R_Green69_green_69_R1_H2_R1
open Finset Green69
open scoped Classical

/-- Any dense marked family admits a dense matching across a common
pivot role, using only linearly many distinct point pairs in each role.
The matching is on lines. The induced relations on points need not be functions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A → δ * (A.card : ℝ)^2 ≤ T.card →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∃ S ⊆ T, β * (A.card : ℝ)^2 ≤ S.card ∧
        ∃ (j : Fin 3) (f : AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ)),
          Set.InjOn f (↑S) ∧ (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
          ∀ i, ((S.image fun u => (p u i, p (f u) i)).card : ℝ) ≤ K * A.card

/-- A fixed number of disjoint families of joins, all aligned on a dense
set of original lines, suffices for cubic capture. Within each role every
transfer preserves and reflects equality of marked points. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, 0 < m ∧ ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∀ S ⊆ T, δ * (A.card : ℝ)^2 ≤ S.card →
      ∀ (j : Fin 3) (F : Finset (AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ))),
      m ≤ F.card →
      (∀ f ∈ F, (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
        ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i) →
      (∀ f ∈ F, ∀ g ∈ F, ∀ u ∈ S, ∀ v ∈ S, f u = g v → f = g) →
      ∃ B ⊆ A, c * A.card ≤ B.card ∧ OnCubic B

/-- Select a common auxiliary value. For each key its multiplicity is
exactly the number of auxiliary values witnessing that key. -/
lemma select_witness {I X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (S : Finset I) (x d : I → X) (key : I → Y)
    (ha : A.Nonempty) (hd : ∀ u ∈ S, d u ∈ A)
    (hu : ∀ u ∈ S, ∀ v ∈ S, x u = x v → d u = d v → u = v)
    (hx : ∀ u ∈ S, ∀ v ∈ S, key u = key v → x u = x v) :
    ∃ U ⊆ S, S.card^2 ≤ (S.image key).card * (A.card * U.card) ∧
      ∀ u ∈ U, ∀ v ∈ U, x u = x v → key u = key v := by
  let fiber (y : Y) := S.filter (fun u => key u = y)
  let hits (a : X) := S.filter (fun u => a ∈ (fiber (key u)).image d)
  have hmaps : Set.MapsTo key (↑S) (↑(S.image key)) :=
    fun _ hu => mem_image_of_mem _ hu
  have hc (y : Y) : ((fiber y).image d).card = (fiber y).card := by
    apply card_image_of_injOn
    intro u h v h' e
    obtain ⟨us,ue⟩ := mem_filter.mp h
    obtain ⟨vs,ve⟩ := mem_filter.mp h'
    exact hu u us v vs (hx u us v vs (ue.trans ve.symm)) e
  have hh : ∑ a ∈ A, (hits a).card = ∑ y ∈ S.image key, (fiber y).card^2 := by
    calc
      _ = ∑ u ∈ S, (A.filter (fun a => a ∈ (fiber (key u)).image d)).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun a u => a ∈ (fiber (key u)).image d)
      _ = ∑ u ∈ S, (fiber (key u)).card := by
        refine sum_congr rfl fun u _ => ?_
        have he : A.filter (fun a => a ∈ (fiber (key u)).image d) =
            (fiber (key u)).image d := by
          ext a
          rw [mem_filter, and_iff_right_iff_imp]
          intro h
          obtain ⟨v,hv,rfl⟩ := mem_image.mp h
          exact hd v (mem_filter.mp hv).1
        rw [he,hc]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to' (g := key) (fun i hi => mem_image_of_mem key hi)
          (fun y => (fiber y).card)]
        exact sum_congr rfl fun y _ => by rw [sum_const,smul_eq_mul,sq]
  obtain ⟨a,_,hmax⟩ := A.exists_max_image (fun a => (hits a).card) ha
  refine ⟨hits a,filter_subset ..,?_,?_⟩
  · have cs := sum_mul_sq_le_sq_mul_sq (S.image key)
      (fun _ => (1 : ℕ)) (fun y => (fiber y).card)
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
    calc
      _ = (∑ y ∈ S.image key, (fiber y).card)^2 := congrArg (· ^ 2) (card_eq_sum_card_fiberwise hmaps)
      _ ≤ _ := cs
      _ ≤ _ := by
        rw [← hh]
        exact Nat.mul_le_mul_left _ ((sum_le_sum hmax).trans_eq (by rw [sum_const, smul_eq_mul]))
  · intro u h v h' e
    obtain ⟨us,hu'⟩ := mem_filter.mp h
    obtain ⟨vs,hv'⟩ := mem_filter.mp h'
    obtain ⟨w,hw,dw⟩ := mem_image.mp hu'
    obtain ⟨z,hz,dz⟩ := mem_image.mp hv'
    obtain ⟨ws,we⟩ := mem_filter.mp hw
    obtain ⟨zs,ze⟩ := mem_filter.mp hz
    have ewz := hu w ws z zs ((hx w ws u us we).trans
      (e.trans (hx z zs v vs ze).symm)) (dw.trans dz.symm)
    exact we.symm.trans ((congrArg key ewz).trans ze)

lemma dense_witness {I X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (S : Finset I) (x d : I → X) (key : I → Y)
    (ha : A.Nonempty) (hd : ∀ u ∈ S, d u ∈ A)
    (hu : ∀ u ∈ S, ∀ v ∈ S, x u = x v → d u = d v → u = v)
    (hx : ∀ u ∈ S, ∀ v ∈ S, key u = key v → x u = x v)
    {β K : ℝ} (hb : 0 < β) (hk : 0 < K)
    (many : β * (A.card : ℝ)^2 ≤ S.card)
    (few : ((S.image key).card : ℝ) ≤ K * A.card) :
    ∃ U ⊆ S, β^2 / K * (A.card : ℝ)^2 ≤ U.card ∧
      ∀ u ∈ U, ∀ v ∈ U, x u = x v → key u = key v := by
  obtain ⟨U,us,hu',funct⟩ := select_witness A S x d key ha hd hu hx
  refine ⟨U,us,?_,funct⟩
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have hmul : 0 < K * (A.card : ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ hmul
  calc
    _ = (β * (A.card : ℝ)^2)^2 := by field_simp
    _ ≤ (S.card : ℝ)^2 := pow_le_pow_left₀ (by positivity) many 2
    _ ≤ ((S.image key).card : ℝ) * (A.card * (U.card : ℝ)) := by exact_mod_cast hu'
    _ ≤ K * (A.card : ℝ) * (A.card * (U.card : ℝ)) :=
      mul_le_mul_of_nonneg_right few (by positivity)
    _ = _ := by ring

/-- On a dense subset each relation on points becomes a bijection
between its two projections. The bound is uniform over the input families. -/
lemma synchronize (J : Finset (Fin 3)) (β K : ℝ) (hb : 0 < β) (hk : 0 < K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {I X : Type} [DecidableEq X]
      (A : Finset X) (S : Finset I) (p q : I → Fin 3 → X),
      A.Nonempty → β * (A.card : ℝ)^2 ≤ S.card →
      (∀ u ∈ S, ∀ i, p u i ∈ A ∧ q u i ∈ A) →
      (∀ i, ∀ u ∈ S, ∀ v ∈ S, p u i = p v i → p u (i+1) = p v (i+1) → u = v) →
      (∀ i, ∀ u ∈ S, ∀ v ∈ S, q u i = q v i → q u (i+1) = q v (i+1) → u = v) →
      (∀ i, ((S.image fun u => (p u i, q u i)).card : ℝ) ≤ K * A.card) →
      ∃ U ⊆ S, γ * (A.card : ℝ)^2 ≤ U.card ∧
        ∀ i ∈ J, ∀ u ∈ U, ∀ v ∈ U, q u i = q v i ↔ p u i = p v i := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨β,hb,?_⟩
    intro I X _ A S p q _ h _ _ _ _
    exact ⟨S,Subset.rfl,h,by simp⟩
  | @insert i J _ ih =>
    obtain ⟨γ,hg,base⟩ := ih
    refine ⟨(γ^2/K)^2/K,by positivity,?_⟩
    intro I X _ A S p q ha h mem uniqP uniqQ few
    obtain ⟨R,rs,hr,prev⟩ := base A S p q ha h mem uniqP uniqQ few
    let key (u : I) := (p u i,q u i)
    have sparse (B : Finset I) (bs : B ⊆ S) :
        ((B.image key).card : ℝ) ≤ K * A.card :=
      (Nat.cast_le.mpr (card_le_card (image_mono key bs))).trans (few i)
    obtain ⟨V,vr,hv,fwd⟩ := dense_witness A R (fun u => p u i) (fun u => p u (i+1))
      key ha (fun u hu => (mem u (rs hu) _).1)
      (fun u hu v hv => uniqP i u (rs hu) v (rs hv))
      (fun _ _ _ _ e => (Prod.mk.inj e).1) hg hk hr (sparse R rs)
    have vs := vr.trans rs
    obtain ⟨U,uv,hu,bwd⟩ := dense_witness A V (fun u => q u i) (fun u => q u (i+1))
      key ha (fun u hu => (mem u (vs hu) _).2)
      (fun u hu v hv => uniqQ i u (vs hu) v (vs hv))
      (fun _ _ _ _ e => (Prod.mk.inj e).2) (by positivity) hk hv (sparse V vs)
    refine ⟨U,uv.trans vs,hu,?_⟩
    intro j hj u h₁ v h₂
    rcases mem_insert.mp hj with rfl | hJ
    · exact ⟨fun e => (Prod.mk.inj (bwd u h₁ v h₂ e)).1,
        fun e => (Prod.mk.inj (fwd u (uv h₁) v (uv h₂) e)).2⟩
    · exact prev j hJ u (vr (uv h₁)) v (vr (uv h₂))

lemma marked_pair_unique {T : Finset (AffineSubspace ℝ (ℝ × ℝ))}
    {A : Finset (ℝ × ℝ)} {p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ}
    (marks : ∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
      L = line[ℝ, p L 0, p L 1]) (i : Fin 3) :
    ∀ u ∈ T, ∀ v ∈ T, p u i = p v i → p u (i+1) = p v (i+1) → u = v := by
  have eqL (u) (hu : u ∈ T) : line[ℝ, p u i, p u (i+1)] = u := by
    obtain ⟨inj,mem,eq⟩ := marks u hu
    have h₁ := eq.le (mem i).2
    have h₂ := eq.le (mem (i+1)).2
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne h₁ h₂
      (inj.ne (show i ≠ i + 1 by fin_cases i <;> decide))).trans eq.symm
  intro u hu v hv h h'
  calc
    u = _ := (eqL u hu).symm
    _ = line[ℝ, p v i, p v (i+1)] := by rw [h,h']
    _ = _ := eqL v hv

lemma one_partner (h : H1) (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A → δ * (A.card : ℝ)^2 ≤ T.card →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∃ U ⊆ T, γ * (A.card : ℝ)^2 ≤ U.card ∧
        ∃ (j : Fin 3) (f : AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ)),
          (∀ u ∈ U, f u ∈ T ∧ f u ∉ U ∧ p (f u) j = p u j) ∧
          ∀ i, ∀ u ∈ U, ∀ v ∈ U, p (f u) i = p (f v) i ↔ p u i = p v i := by
  obtain ⟨β,K,hb,hK,N,matchings⟩ := h k hk δ hδ
  obtain ⟨γ,hg,sync⟩ := synchronize univ β K hb hK
  refine ⟨γ,hg,max N 1,?_⟩
  intro A T p hn cap many marks
  obtain ⟨S,st,large,j,f,inj,valid,few⟩ :=
    matchings A T p ((le_max_left ..).trans hn) cap many marks
  have ha : A.Nonempty := card_pos.mp ((le_max_right ..).trans hn)
  obtain ⟨U,us,hu,aligned⟩ := sync A S p (fun u => p (f u)) ha large
    (fun u h i => ⟨((marks u (st h)).2.1 i).1,((marks (f u) (valid u h).1).2.1 i).1⟩)
    (fun i u h v g => marked_pair_unique marks i u (st h) v (st g))
    (fun i u h v g a b => inj h g
      (marked_pair_unique marks i (f u) (valid u h).1 (f v) (valid v g).1 a b)) few
  refine ⟨U,us.trans st,hu,j,f,?_,fun i => aligned i (mem_univ _)⟩
  intro u h
  exact ⟨(valid u (us h)).1,fun h' => (valid u (us h)).2.1 (us h'),(valid u (us h)).2.2⟩

/-- The first transfer sends the whole first domain outside it.
All later domains and their images are inside it. -/
lemma many_partners (h : H1) (k : ℕ) (hk : 3 ≤ k) (r : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A → δ * (A.card : ℝ)^2 ≤ T.card →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∃ S ⊆ T, γ * (A.card : ℝ)^2 ≤ S.card ∧
      ∃ F : Finset (AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ)),
        F.card = r ∧
        (∀ f ∈ F, ∃ j, (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
          ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i) ∧
        (∀ f ∈ F, ∀ g ∈ F, ∀ u ∈ S, ∀ v ∈ S, f u = g v → f = g) := by
  induction r generalizing δ with
  | zero =>
    refine ⟨δ,hδ,0,?_⟩
    intro A T p _ _ many _
    exact ⟨T,Subset.rfl,many,∅,rfl,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨β,hb,N,first⟩ := one_partner h k hk δ hδ
    obtain ⟨γ,hg,M,more⟩ := ih β hb
    refine ⟨γ,hg,max (max N M) 1,?_⟩
    intro A T p hn cap many marks
    have hnm := (le_max_left ..).trans hn
    obtain ⟨B,bt,large,j,f,hf,ef⟩ := first A T p ((le_max_left ..).trans hnm) cap many marks
    obtain ⟨S,sb,hs,F,hF,valid,sep⟩ :=
      more A B p ((le_max_right ..).trans hnm) cap large (fun u hu => marks u (bt hu))
    have ha : 0 < (A.card : ℝ) := by
      exact_mod_cast (show 1 ≤ A.card from (le_max_right ..).trans hn)
    have pos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hs
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast pos)
    have inside (g) (hg' : g ∈ F) (v) (hv : v ∈ S) : g v ∈ B := by
      obtain ⟨_,good,_⟩ := valid g hg'
      exact (good v hv).1
    have new : f ∉ F := fun mem => (hf w (sb hw)).2.1 (inside f mem w hw)
    refine ⟨S,sb.trans bt,hs,insert f F,by rw [card_insert_of_notMem new,hF],?_,?_⟩
    · intro g hmem
      rcases mem_insert.mp hmem with rfl | hmem
      · exact ⟨j,fun u hu => ⟨(hf u (sb hu)).1,fun a => (hf u (sb hu)).2.1 (sb a),
          (hf u (sb hu)).2.2⟩,fun i u hu v hv => ef i u (sb hu) v (sb hv)⟩
      · obtain ⟨i,good,e⟩ := valid g hmem
        exact ⟨i,fun u hu => ⟨bt (good u hu).1,(good u hu).2⟩,e⟩
    · intro g hg' l hl u hu v hv e
      rcases mem_insert.mp hg' with rfl | hgg <;> rcases mem_insert.mp hl with rfl | hll
      · rfl
      · exact ((hf u (sb hu)).2.1 (e.symm ▸ inside l hll v hv)).elim
      · exact ((hf v (sb hv)).2.1 (e ▸ inside g hgg u hu)).elim
      · exact sep g hgg l hll u hu v hv e

lemma common_pivot {X Y : Type} (m : ℕ) (p : X → Fin 3 → Y) (T S : Finset X)
    (F : Finset (X → X)) (hF : F.card = 3 * m)
    (valid : ∀ f ∈ F, ∃ j, (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
      ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i) :
    ∃ j, ∃ G ⊆ F, m ≤ G.card ∧ ∀ f ∈ G,
      (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
      ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i := by
  choose! pivot good using valid
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := F) (t := univ) (f := pivot) (n := m)
    (fun _ _ => mem_univ _) univ_nonempty (by simp [hF])
  refine ⟨j,F.filter fun f => pivot f = j,filter_subset ..,hj,?_⟩
  intro f h
  obtain ⟨hf,rfl⟩ := mem_filter.mp h
  exact good f hf

/-- Count physical lines once. The ordered-pair fiber estimate adapts the
argument in Green69.green_69.R5.H1, with a coarser upper bound k². -/
lemma rich_line_bound (A : Finset (ℝ × ℝ)) (k : ℕ) (h : AtMostOnLine k A) :
    ∃ T : Finset (AffineSubspace ℝ (ℝ × ℝ)), tripleLines A = ↑T ∧
      numPairsWithThird A ≤ T.card * k^2 := by
  let E := (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧
    ∃ z ∈ A, z ≠ e.1 ∧ z ≠ e.2 ∧ z ∈ line[ℝ, e.1, e.2])
  let carrier := fun e : (ℝ × ℝ) × (ℝ × ℝ) => line[ℝ, e.1, e.2]
  let T := E.image carrier
  have he : tripleLines A = ↑T := by
    ext L
    constructor
    · rintro ⟨x,hx,y,hy,z,hz,xy,zx,zy,col,rfl⟩
      exact mem_image.mpr ⟨(x,y),mem_filter.mpr
        ⟨mem_product.mpr ⟨hx,hy⟩,xy,z,hz,zx,zy,col⟩,rfl⟩
    · intro hl
      obtain ⟨⟨x,y⟩,ht,rfl⟩ := mem_image.mp (show L ∈ T from hl)
      obtain ⟨hxy,xy,z,hz,zx,zy,col⟩ := mem_filter.mp ht
      exact ⟨x,(mem_product.mp hxy).1,y,(mem_product.mp hxy).2,z,hz,xy,zx,zy,col,rfl⟩
  refine ⟨T,he,?_⟩
  have bound (L) (hl : L ∈ T) : (E.filter fun e => carrier e = L).card ≤ k^2 := by
    let P := A.filter (fun a => a ∈ L)
    have hp : P.card ≤ k := by
      apply h P (filter_subset ..)
      obtain ⟨x,_,y,_,_,_,_,_,_,_,eq⟩ := (show L ∈ tripleLines A by rw [he]; exact hl)
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨x, y -ᵥ x, fun a ha => ?_⟩
      have ha' : a ∈ line[ℝ,x,y] := eq.le (mem_filter.mp ha).2
      rw [← vsub_vadd a x, vadd_left_mem_affineSpan_pair] at ha'
      obtain ⟨r,hr⟩ := ha'
      exact ⟨r, by rw [hr,vsub_vadd]⟩
    have hs : (E.filter fun e => carrier e = L) ⊆ P ×ˢ P := by
      intro e he'
      obtain ⟨hE,eq⟩ := mem_filter.mp he'
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hE).1
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,eq.le (left_mem_affineSpan_pair _ _ _)⟩,
        mem_filter.mpr ⟨hy,eq.le (right_mem_affineSpan_pair _ _ _)⟩⟩
    calc
      _ ≤ (P ×ˢ P).card := card_le_card hs
      _ = P.card^2 := by rw [card_product,sq]
      _ ≤ k^2 := Nat.pow_le_pow_left hp 2
  have hm : Set.MapsTo carrier (↑E) (↑T) := fun _ hu => mem_image_of_mem _ hu
  calc
    numPairsWithThird A = E.card := by unfold numPairsWithThird E; congr 1
    _ = _ := card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _ ∈ T, k^2 := sum_le_sum bound
    _ = _ := by rw [sum_const, smul_eq_mul]

lemma mark_lines (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
    (he : tripleLines A = ↑T) :
    ∃ p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ,
      ∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1] := by
  have hex (L) (h : L ∈ T) :
      ∃ q : Fin 3 → ℝ × ℝ, Function.Injective q ∧ (∀ i, q i ∈ A ∧ q i ∈ L) ∧
        L = line[ℝ,q 0,q 1] := by
    obtain ⟨x,hx,y,hy,z,hz,xy,zx,zy,col,rfl⟩ := (show L ∈ tripleLines A by rw [he]; exact h)
    refine ⟨![x,y,z],?_,?_,rfl⟩
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [xy,Ne.symm xy,zx,Ne.symm zx,zy,Ne.symm zy]
    · intro i
      fin_cases i
      · exact ⟨hx,left_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hy,right_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hz,col⟩
  choose! p good using hex
  exact ⟨p,good⟩

/-- Handle the finite size threshold using the singleton construction
from Green69.green_69.R5. -/
lemma small_set (A : Finset (ℝ × ℝ)) (N : ℕ) (hn : A.card < N)
    (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1 / ((N : ℝ)+1)) :
    ∃ B ⊆ A, c * A.card ≤ B.card ∧ OnCubic B := by
  by_cases h : A = ∅
  · exact ⟨∅,empty_subset _,by simp [h],MvPolynomial.X 0,MvPolynomial.X_ne_zero 0,
      (MvPolynomial.totalDegree_X 0).le.trans (by decide),by simp⟩
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
  refine ⟨{x},singleton_subset_iff.mpr hx,?_,MvPolynomial.X 0 - MvPolynomial.C x.1,?_,?_,?_⟩
  · have ha : (A.card : ℝ) ≤ N + (1 : ℝ) := by exact_mod_cast (show A.card ≤ N + 1 by omega)
    rw [card_singleton,Nat.cast_one]
    calc
      _ ≤ c * ((N : ℝ)+1) := mul_le_mul_of_nonneg_left ha hc.le
      _ ≤ _ := (le_div_iff₀ (by positivity : 0 < (N : ℝ)+1)).mp hc'
  · intro e
    have he := congrArg (MvPolynomial.eval ![x.1 + 1,x.2]) e
    simp at he
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_X 0).le.trans (by decide)) (by simp))
  · intro a hm
    rw [mem_singleton.mp hm]
    simp

theorem main : H1 → H2 → OMA.R_Green69_green_69_R1.H2 := by
  intro pair cubic k hk δ hδ
  have pk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨m,_,conclude⟩ := cubic k hk
  obtain ⟨γ,hg,N,amplify⟩ := many_partners pair k hk (3*m) (δ / (k : ℝ)^2) (by positivity)
  obtain ⟨c,hc,M,finish⟩ := conclude γ hg
  let d := min c (1 / ((max N M : ℕ) + (1 : ℝ)))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro A cap many
  by_cases hn : max N M ≤ A.card
  · obtain ⟨T,he,ht⟩ := rich_line_bound A k cap
    obtain ⟨p,marks⟩ := mark_lines A T he
    have dense : δ / (k : ℝ)^2 * (A.card : ℝ)^2 ≤ T.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (k : ℝ)^2)]
      exact many.trans (by exact_mod_cast ht)
    obtain ⟨S,st,hs,F,hF,aligned,sep⟩ :=
      amplify A T p ((le_max_left ..).trans hn) cap dense marks
    obtain ⟨j,G,gf,hG,good⟩ := common_pivot m p T S F hF aligned
    obtain ⟨B,ba,big,onCurve⟩ :=
      finish A T p ((le_max_right ..).trans hn) cap marks S st hs j G hG good
        (fun f hf g h => sep f (gf hf) g (gf h))
    exact ⟨B,ba,(mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)).trans big,onCurve⟩
  · exact small_set A (max N M) (lt_of_not_ge hn) d hd (min_le_right ..)

end OMA.R_Green69_green_69_R1_H2_R1
