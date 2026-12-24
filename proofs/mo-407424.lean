import OMAStatements.S_mo_407424

namespace Cofinal

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Filter Set Cardinal OMA.S_mo_407424

private lemma finite_lang : Finite Language.graph.Symbols := by
  let c : Language.graph.Symbols := Sum.inr ⟨2,adj⟩
  have h : ∀ s : Language.graph.Symbols, s = c := by
    rintro (⟨n,f⟩|⟨n,r⟩)
    · exact isEmptyElim f
    cases r
    rfl
  exact Finite.of_surjective (fun _ : Unit => c) (fun s => ⟨(),(h s).symm⟩)

private abbrev ltStr : Language.graph.Structure ℕ where
  RelMap | .adj => fun x => x 0 < x 1

private def R {M : Type} [Language.graph.Structure M] (x y : M) : Prop :=
  RelMap adj ![x,y]

private lemma prodRel (U : Ultrafilter ℕ) {M : ℕ → Type}
    [∀ i, Language.graph.Structure (M i)] (x y : ∀ i, M i) :
    R (x : (U : Filter ℕ).Product M) (y : (U : Filter ℕ).Product M) ↔
      ∀ᶠ i in (U : Filter ℕ), R (x i) (y i) := by
  let b : Fin 2 → ∀ i, M i := ![x,y]
  have hb : ![(x : (U : Filter ℕ).Product M), (y : (U : Filter ℕ).Product M)] =
      (fun j => (b j : (U : Filter ℕ).Product M)) := by
    funext j
    fin_cases j <;> rfl
  unfold R
  rw [hb]
  refine (relMap_quotient_mk' ((U : Filter ℕ).productSetoid M) adj b).trans ?_
  change (∀ᶠ i in (U : Filter ℕ), RelMap adj (fun j => b j i)) ↔ _
  have hx (i : ℕ) : (fun j => b j i) = ![x i,y i] := by
    funext j
    fin_cases j <;> rfl
  simp_rw [hx]

private lemma representatives {U V : Ultrafilter ℕ} (h : Below U V) :
    ∃ (M : ℕ → Type) (r : ∀ i, M i → M i → Prop)
        (F : (ℕ → ℕ) → ∀ i, M i),
      (∀ f g, (∀ᶠ n in (U : Filter ℕ), f n < g n) ↔
        ∀ᶠ n in (V : Filter ℕ), r n (F f n) (F g n)) ∧
      (∀ z : ∀ i, M i, ∃ f, ∀ᶠ n in (V : Filter ℕ), F f n = z n) := by
  let _ := finite_lang
  let _ := ltStr
  let A := fun _ : ℕ => ℕ
  obtain ⟨M,inst,_,⟨e⟩⟩ := h Language.graph A
  let F (f : ℕ → ℕ) := Quotient.out (e (f : (U : Filter ℕ).Product A))
  have he (f : ℕ → ℕ) : (F f : (V : Filter ℕ).Product M) = e (f : (U : Filter ℕ).Product A) :=
    Quotient.out_eq _
  refine ⟨M,fun _ => R,F,?_,?_⟩
  · intro f g
    rw [← prodRel V (F f) (F g),he,he]
    let x := (f : (U : Filter ℕ).Product A)
    let y := (g : (U : Filter ℕ).Product A)
    have hxy : e ∘ ![x,y] = ![e x,e y] := by
      funext j
      fin_cases j <;> rfl
    refine (prodRel U (M := A) f g).symm.trans ?_
    have hh := e.map_rel adj ![x,y]
    rw [hxy] at hh
    exact hh.symm
  intro z
  obtain ⟨x,hx⟩ := e.surjective (z : (V : Filter ℕ).Product M)
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  exact ⟨f,Quotient.exact ((he f).trans hx)⟩

private lemma initial {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ cofinite)
    (p : ℕ → ℕ → Prop) (h : ∀ i, ∀ᶠ n in (V : Filter ℕ), p n i) :
    ∃ d : ℕ → ℕ, Tendsto d (V : Filter ℕ) atTop ∧ ∀ n k, k < d n → p n k := by
  classical
  have H (n : ℕ) : ∃ k, n ≤ k ∨ ¬ p n k := ⟨n,Or.inl le_rfl⟩
  refine ⟨fun n => Nat.find (H n), tendsto_atTop.2 ?_,?_⟩
  · intro b
    rw [Nat.cofinite_eq_atTop] at hV
    have e : ∀ᶠ n in (V : Filter ℕ), ∀ k ∈ Set.Iio b, p n k :=
      (eventually_all_finite (finite_Iio b)).mpr fun i _ => h i
    filter_upwards [e,(eventually_ge_atTop b).filter_mono hV] with n hn hn'
    by_contra! hlt
    exact (Nat.find_spec (H n)).elim (fun h => (hlt.trans_le hn').not_ge h)
      (fun h => h (hn _ hlt))
  · intro n k hk
    exact of_not_not fun h => Nat.find_min (H n) hk (Or.inr h)

private lemma above {U : Ultrafilter ℕ} {f : ℕ → ℕ} :
    Tendsto f (U : Filter ℕ) atTop ↔ ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), k < f n :=
  ⟨fun h k => h.eventually (eventually_gt_atTop k),
    fun h => tendsto_atTop.2 fun k => (h k).mono fun _ e => e.le⟩

/-- We only need one instance of the preorder, for the natural number
order. Take representatives of the standard elements on the V side.
At each coordinate inspect a finite initial segment on which these
representatives are correctly ordered. The lengths can tend to infinity
modulo V, even if the individual factors are not linear orders. -/
private lemma transfer (U V : Ultrafilter ℕ) (_hU : (U : Filter ℕ) ≤ cofinite)
    (hV : (V : Filter ℕ) ≤ cofinite) (h : Below U V) (I : Type) :
    HasBound U I ↔ HasBound V I := by
  obtain ⟨M,r,F,hr,hs⟩ := representatives h
  let c (k : ℕ) := F (fun _ => k)
  have he (f : ℕ → ℕ) : Tendsto f (U : Filter ℕ) atTop →
      ∃ d : ℕ → ℕ, Tendsto d (V : Filter ℕ) atTop ∧
        ∀ n k, k < d n → r n (c k n) (F f n) := by
    intro hf
    exact initial hV _ fun k => (hr _ _).mp (above.mp hf k)
  have horder (k : ℕ) : ∀ᶠ n in (V : Filter ℕ), ∀ j ∈ Set.Iio k, r n (c j n) (c k n) :=
    (eventually_all_finite (finite_Iio k)).mpr fun j hj =>
      (hr _ _).mp (Eventually.of_forall fun _ => hj)
  obtain ⟨L,hL,hgood⟩ := initial hV _ horder
  have liftSmall (g : ℕ → ℕ) (hg : Tendsto g (V : Filter ℕ) atTop) :
      ∃ (f k : ℕ → ℕ), Tendsto f (U : Filter ℕ) atTop ∧
        ∀ᶠ n in (V : Filter ℕ), k n < g n ∧ F f n = c (k n) n := by
    let k (n : ℕ) := min (g n) (L n) - 1
    obtain ⟨f,hf⟩ := hs (fun n => c (k n) n)
    refine ⟨f,k,above.mpr ?_,?_⟩
    · intro i
      apply (hr _ _).mpr
      filter_upwards [hf,above.mp hg (i+1),above.mp hL (i+1)] with n hn h₁ h₂
      rw [hn]
      exact hgood n (k n) (by unfold k; omega) i (show i < k n by unfold k; omega)
    filter_upwards [hf,above.mp hg 0] with n hn h₁
    exact ⟨by unfold k; omega,hn⟩
  constructor
  · intro hu g hg
    choose f k hf hk using fun i => liftSmall (g i) (hg i)
    obtain ⟨b,hb,hb'⟩ := hu f hf
    obtain ⟨d,hd,hd'⟩ := he b hb
    refine ⟨d,hd,fun i => ?_⟩
    have H : ∀ᶠ n in (V : Filter ℕ), ¬ r n (F (f i) n) (F b n) := by
      rw [Ultrafilter.eventually_not, ← hr]
      intro h'
      obtain ⟨n,h₁,h₂⟩ := (h'.and (hb' i)).exists
      exact h₁.not_ge h₂.le
    filter_upwards [H,hk i] with n hn hk'
    apply lt_of_le_of_lt _ hk'.1
    exact le_of_not_gt fun hlt => hn (hk'.2.symm ▸ hd' n _ hlt)
  intro hv f hf
  choose d hd hd' using fun i => he (f i) (hf i)
  obtain ⟨g,hg,hg'⟩ := hv d hd
  obtain ⟨b,k,hb,hk⟩ := liftSmall g hg
  refine ⟨b,hb,fun i => (hr _ _).mpr ?_⟩
  filter_upwards [hk,hg' i] with n hn hl
  rw [hn.2]
  exact hd' i n _ (hn.1.trans hl)

/-! Realizing lower cofinalities by independent functions. -/

variable {J : Type}

private def Free (g : J → ℕ → ℕ) : Prop :=
  ∀ s : Set J, s.Finite → ∀ v : J → ℕ, ∃ n, ∀ j ∈ s, g j n = v j

private lemma independent (h : #J ≤ 𝔠) : ∃ g : J → ℕ → ℕ, Free g := by
  classical
  have hc : #J ≤ #(ℕ → Bool) := by
    rw [← power_def, mk_bool, mk_nat]
    exact h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hc
  let X := Σ t : Finset ℕ, (t → Bool) → ℕ
  have : Nonempty X := ⟨⟨∅,fun _ => 0⟩⟩
  obtain ⟨d,hd⟩ := exists_surjective_nat X
  refine ⟨fun j n => (d n).2 (fun i => e j i), ?_⟩
  intro s hs v
  have := hs.to_subtype
  have sep (a b : s) : ∃ n, e a n = e b n → a = b := by
    by_contra! h
    exact (h 0).2 (Subtype.ext (e.injective (funext fun n => (h n).1)))
  choose w hw using sep
  let t := (finite_range (fun p : s × s => w p.1 p.2)).toFinset
  let u : s → t → Bool := fun a k => e a k
  have hu : Function.Injective u := by
    intro a b hab
    have hm : w a b ∈ t := by
      simp only [t,Set.Finite.mem_toFinset]
      exact ⟨(a,b),rfl⟩
    exact hw a b (congrFun hab ⟨w a b,hm⟩)
  let f := Function.extend u (fun a => v a) (fun _ => 0)
  obtain ⟨n,hn⟩ := hd ⟨t,f⟩
  refine ⟨n,fun j hj => ?_⟩
  dsimp only
  rw [hn]
  exact hu.extend_apply (fun a => v a) (fun _ => 0) ⟨j,hj⟩

private def Box (g : J → ℕ → ℕ) (s : Set J) (x n : ℕ) : Prop :=
  ∀ j ∈ s, g j n = g j x

private def Good (g : J → ℕ → ℕ) (D : Filter ℕ) : Prop :=
  ∀ s : Set J, s.Finite → ∀ x, ∃ᶠ n in D, Box g s x n

private lemma maximal_filter (g : J → ℕ → ℕ) :
    ∃ D : Filter ℕ, Minimal (Good g) D := by
  let S : Set (Filter ℕ)ᵒᵈ := {D | Good g D}
  have ht : OrderDual.toDual (⊤ : Filter ℕ) ∈ S := by
    intro s _ x hx
    exact (show ∀ n, ¬ Box g s x n from eventually_top.mp hx) x (fun _ _ => rfl)
  suffices ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ b ∈ S, ∀ z ∈ c, z ≤ b by
    obtain ⟨m,_,hm⟩ := zorn_le_nonempty₀ S this _ ht
    exact ⟨m,hm.1,fun _ h e => hm.2 h e⟩
  intro c hc chain y hy
  let f : c → Filter ℕ := fun a => a.val
  have : Nonempty c := ⟨⟨y,hy⟩⟩
  have hd : Directed (· ≥ ·) f := by
    intro a b
    rcases chain.total a.property b.property with h|h
    · exact ⟨b,h,le_rfl⟩
    · exact ⟨a,le_rfl,h⟩
  refine ⟨OrderDual.toDual (iInf f),?_,fun z hz => iInf_le f ⟨z,hz⟩⟩
  intro s hs x hx
  obtain ⟨a,ha⟩ := (mem_iInf_of_directed hd {n | ¬ Box g s x n}).mp hx
  exact hc a.property s hs x ha

/-- At the point x a finite set of coordinates from B forces A modulo D. -/
private def LocalAt (g : J → ℕ → ℕ) (D : Filter ℕ) (B : Set J) (x : ℕ) (A : Set ℕ) : Prop :=
  ∃ s : Set J, s.Finite ∧ s ⊆ B ∧ ∀ᶠ n in D, Box g s x n → n ∈ A

private def Early (g : J → ℕ → ℕ) (D : Filter ℕ) (B : Set J) (A : Set ℕ) : Prop :=
  ∀ x, LocalAt g D univ x A → LocalAt g D B x A

private lemma has_box {g : J → ℕ → ℕ} {D : Filter ℕ} (hm : Minimal (Good g) D)
    {A : Set ℕ} (h : ∃ᶠ n in D, n ∈ A) : ∃ x, LocalAt g D univ x A := by
  by_contra! hn
  have hh : Good g (D ⊓ 𝓟 Aᶜ) := by
    intro s hs x hx
    apply hn x
    refine ⟨s,hs,subset_univ _,?_⟩
    filter_upwards [eventually_inf_principal.mp hx] with n he
    exact fun hb => by_contra fun ha => he ha hb
  have le := hm.2 hh inf_le_left
  exact h ((le.trans inf_le_right : D ≤ 𝓟 Aᶜ) (mem_principal_self _))

variable {g : J → ℕ → ℕ} {D : Filter ℕ} {B C : Set J} {x : ℕ} {A A' : Set ℕ}

private lemma LocalAt.mono (h : LocalAt g D B x A) (hBC : B ⊆ C) (hAA' : A ⊆ A') :
    LocalAt g D C x A' := by
  obtain ⟨s,hf,hs,hh⟩ := h
  exact ⟨s,hf,hs.trans hBC,hh.mono fun _ he hb => hAA' (he hb)⟩

private lemma LocalAt.inter (h : LocalAt g D B x A) (h' : LocalAt g D B x A') :
    LocalAt g D B x (A ∩ A') := by
  obtain ⟨s,hf,hs,hh⟩ := h
  obtain ⟨t,ht,hts,h'⟩ := h'
  refine ⟨s ∪ t,hf.union ht,union_subset hs hts,?_⟩
  filter_upwards [hh,h'] with n hn hn'
  exact fun b => ⟨hn fun j hj => b j (Or.inl hj),hn' fun j hj => b j (Or.inr hj)⟩

private lemma of_mem (h : A ∈ D) : Early g D B A :=
  fun _ _ => ⟨∅,finite_empty,empty_subset _,(eventually_mem_set.mpr h).mono fun _ e _ => e⟩

private lemma Early.mono (h : Early g D B A) (hBC : B ⊆ C) : Early g D C A :=
  fun x e => (h x e).mono hBC Subset.rfl

private lemma Early.inter (h : Early g D B A) (h' : Early g D B A') :
    Early g D B (A ∩ A') :=
  fun x e => (h x (e.mono Subset.rfl inter_subset_left)).inter
    (h' x (e.mono Subset.rfl inter_subset_right))

private lemma eq_local (g : J → ℕ → ℕ) (D : Filter ℕ) (x : ℕ) {j : J} (hj : j ∈ B) :
    LocalAt g D B x {n | g j n = g j x} :=
  ⟨{j},finite_singleton _,singleton_subset_iff.mpr hj,
    Eventually.of_forall fun _ h => h j (mem_singleton _)⟩


private lemma value_early (hm : Good g D) {j : J} (hj : j ∈ B) (p : ℕ → Prop) :
    Early g D B {n | p (g j n)} := by
  intro x hx
  obtain ⟨s,hf,_,hh⟩ := hx.inter (eq_local g D x (mem_univ j))
  obtain ⟨n,hb,hn⟩ := frequently_iff_forall_eventually_exists_and.mp (hm s hf x) hh
  have he : p (g j x) := (hn hb).2 ▸ (show p (g j n) from (hn hb).1)
  apply (eq_local g D x hj).mono Subset.rfl
  intro m hm'
  change g j m = g j x at hm'
  change p (g j m)
  rwa [hm']

private lemma compare_early {j : J} (hj : j ∈ B) {f : ℕ → ℕ}
    (hf : ∀ k, Early g D B {n | k < f n}) :
    Early g D B {n | g j n < f n} := by
  intro x hx
  have ha : LocalAt g D univ x {n | g j x < f n} := by
    apply (hx.inter (eq_local g D x (mem_univ j))).mono Subset.rfl
    intro n hn
    change g j x < f n
    rw [← show g j n = g j x from hn.2]
    exact hn.1
  apply ((hf _ x ha).inter (eq_local g D x hj)).mono Subset.rfl
  intro n hn
  change g j n < f n
  rw [show g j n = g j x from hn.2]
  exact hn.1

/-- All the sets forced using only coordinates in B and accepted by V
generate a filter. -/
private def part (g : J → ℕ → ℕ) (D : Filter ℕ) (B : Set J) (V : Ultrafilter ℕ) :
    Filter ℕ where
  sets := {s | ∃ A ∈ V, Early g D B A ∧ A ⊆ s}
  univ_sets := ⟨univ,univ_mem,of_mem univ_mem,Subset.rfl⟩
  sets_of_superset := by
    rintro a b ⟨A,hA,hE,hs⟩ hab
    exact ⟨A,hA,hE,hs.trans hab⟩
  inter_sets := by
    rintro a b ⟨A,hA,hE,hs⟩ ⟨B,hB,hF,ht⟩
    exact ⟨A ∩ B,inter_mem hA hB,hE.inter hF,inter_subset_inter hs ht⟩

private lemma patch (hg : Free g) (hm : Minimal (Good g) D)
    {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ D) {j : J} (hj : j ∉ B) (k : ℕ) :
    ∃ W : Ultrafilter ℕ, (W : Filter ℕ) ≤ part g D B V ∧ {n | g j n = k} ∈ W := by
  have hp : ∃ᶠ n in part g D B V, g j n = k := by
    apply frequently_iff_forall_eventually_exists_and.mpr
    rintro p ⟨A,hA,hE,hs⟩
    have hpos : ∃ᶠ n in D, n ∈ A :=
      fun hn => (show ∀ᶠ n in (V : Filter ℕ), n ∈ A from hA).frequently (hV hn)
    obtain ⟨x,hx⟩ := has_box hm hpos
    obtain ⟨s,hf,hsB,hh⟩ := hE x hx
    classical
    obtain ⟨y,hy⟩ := hg (insert j s) (hf.insert j) (fun i => if i = j then k else g i x)
    obtain ⟨n,hb,hn⟩ := frequently_iff_forall_eventually_exists_and.mp
      (hm.1 (insert j s) (hf.insert j) y) hh
    refine ⟨n,?_,hs (hn ?_)⟩
    · rw [hb j (mem_insert _ _),hy j (mem_insert _ _),if_pos rfl]
    intro i hi
    have he : i ≠ j := by rintro rfl; exact hj (hsB hi)
    rw [hb i (mem_insert_of_mem _ hi),hy i (mem_insert_of_mem _ hi),if_neg he]
  obtain ⟨W,hW⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hp)
  exact ⟨W,hW.trans inf_le_left,(hW.trans inf_le_right) (mem_principal_self _)⟩

private lemma extend_stage (hg : Free g) (hm : Minimal (Good g) D)
    {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ D) {j : J} (hj : j ∉ B) :
    ∃ W : Ultrafilter ℕ, (W : Filter ℕ) ≤ D ∧
      (∀ A, Early g D B A → A ∈ V → A ∈ W) ∧ Tendsto (g j) (W : Filter ℕ) atTop ∧
      (∀ f : ℕ → ℕ, (∀ k, Early g D B {n | k < f n}) →
        Tendsto f (V : Filter ℕ) atTop → ∀ᶠ n in (W : Filter ℕ), g j n < f n) := by
  choose T hT ht using patch hg hm hV hj
  let W := (hyperfilter ℕ).bind T
  have h (A : Set ℕ) (he : Early g D B A) (ha : A ∈ V) : A ∈ W := by
    change ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), A ∈ T k
    exact Eventually.of_forall fun k => hT k (show A ∈ part g D B V from ⟨A,ha,he,Subset.rfl⟩)
  refine ⟨W,fun A ha => h A (of_mem ha) (hV ha), h,above.mpr ?_,?_⟩
  · intro l
    change ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ∀ᶠ n in (T k : Filter ℕ), l < g j n
    filter_upwards [(eventually_gt_atTop l).filter_mono Nat.hyperfilter_le_atTop] with k hk
    filter_upwards [ht k] with n hn
    exact lt_of_lt_of_eq hk (Eq.symm hn)
  intro f he hf
  change ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ∀ᶠ n in (T k : Filter ℕ), g j n < f n
  apply Eventually.of_forall
  intro k
  have hh : {n | k < f n} ∈ T k := hT k (show {n | k < f n} ∈ part g D B V from
    ⟨_,above.mp hf k,he k,Subset.rfl⟩)
  filter_upwards [ht k,hh] with n hn h'
  exact lt_of_eq_of_lt hn h'

private abbrev Ext (D : Filter ℕ) := {U : Ultrafilter ℕ // (U : Filter ℕ) ≤ D}

/-- Take an ultrafilter limit along the order. The empty case is used
only at the first stage of the recursion. -/
private lemma limit_exists [NeBot D] {T : Type} [LinearOrder T] (w : T → Ext D) :
    ∃ V : Ext D, ∀ A : Set ℕ, ∀ t : T, (∀ s ≥ t, A ∈ (w s).val) → A ∈ V.val := by
  cases isEmpty_or_nonempty T with
  | inl he =>
    exact ⟨⟨Ultrafilter.of D,Ultrafilter.of_le D⟩,fun _ t => isEmptyElim t⟩
  | inr h =>
    let L := Ultrafilter.of (atTop : Filter T)
    refine ⟨⟨L.bind (fun t => (w t).val),?_⟩,?_⟩
    · intro A hA
      change ∀ᶠ t in (L : Filter T), A ∈ (w t).val
      exact Eventually.of_forall fun t => (w t).property hA
    intro A t ht
    change ∀ᶠ s in (L : Filter T), A ∈ (w s).val
    exact ((eventually_ge_atTop t).mono ht).filter_mono (Ultrafilter.of_le _)

variable [LinearOrder J]

private def Supported (g : J → ℕ → ℕ) (D : Filter ℕ) (j : J) (f : ℕ → ℕ) : Prop :=
  ∀ k, Early g D (Iio j) {n | k < f n} ∧ Early g D (Iio j) {n | ¬ k < f n}

private lemma stages [WellFoundedLT J] (hg : Free g) (hm : Minimal (Good g) D) :
    ∃ U : Ultrafilter ℕ,
      (∀ j, Tendsto (g j) (U : Filter ℕ) atTop) ∧
      ∀ j f, Supported g D j f → Tendsto f (U : Filter ℕ) atTop →
        ∀ᶠ n in (U : Filter ℕ), g j n < f n := by
  classical
  have : NeBot D := by
    refine ⟨fun h => hm.1 ∅ finite_empty 0 ?_⟩
    rw [h]
    simp
  let before (j : J) (p : (i : J) → i < j → Ext D) :=
    (limit_exists (fun i : Iio j => p i i.property)).choose
  have step (j : J) (V : Ext D) := extend_stage hg hm V.property
    (B := Iio j) (j := j) (lt_irrefl j)
  let nextU (j : J) (V : Ext D) : Ext D :=
    ⟨(step j V).choose,(step j V).choose_spec.1⟩
  let body (j : J) (p : (i : J) → i < j → Ext D) := nextU j (before j p)
  let W : J → Ext D := wellFounded_lt.fix body
  let V (j : J) := before j (fun i _ => W i)
  have he (j : J) : W j = nextU j (V j) := by
    unfold W
    rw [WellFounded.fix_eq]
  have keep (i : J) (A : Set ℕ) (ha : Early g D (Iic i) A) (hw : A ∈ (W i).val) :
      ∀ j, i < j → A ∈ (V j).val := by
    intro j
    refine wellFounded_lt.induction (C := fun k : J => i < k → A ∈ (V k).val) j ?_
    · intro j ih hij
      apply (limit_exists (fun k : Iio j => W k)).choose_spec A ⟨i,hij⟩
      intro k hk
      rcases lt_or_eq_of_le (show i ≤ k.val from hk) with hlt | heq
      · rw [he]
        exact (step k.val (V k.val)).choose_spec.2.1 A
          (ha.mono (Iic_subset_Iio.mpr hlt)) (ih k.val (mem_Iio.mp k.property) hlt)
      · rwa [← heq]
  obtain ⟨U,hu⟩ := limit_exists W
  have keep' (i : J) (A : Set ℕ) (ha : Early g D (Iic i) A) (hw : A ∈ (W i).val) :
      A ∈ U.val := by
    apply hu A i
    intro j hij
    rcases lt_or_eq_of_le hij with hlt|rfl
    · rw [he]
      exact (step j (V j)).choose_spec.2.1 A (ha.mono (Iic_subset_Iio.mpr hlt))
        (keep i A ha hw j hlt)
    · exact hw
  have persist (i : J) (A : Set ℕ) (ha : Early g D (Iio i) A) (hv : A ∈ (V i).val) :
      A ∈ U.val := by
    apply keep' i A (ha.mono Iio_subset_Iic_self)
    rw [he]
    exact (step i (V i)).choose_spec.2.1 A ha hv
  refine ⟨U.val,fun j => above.mpr fun k => ?_,?_⟩
  · apply keep' j {n | k < g j n} (value_early hm.1 (mem_Iic.mpr le_rfl) (fun v => k < v))
    rw [he]
    exact above.mp (step j (V j)).choose_spec.2.2.1 k
  intro j f hs hf
  have hv : Tendsto f ((V j).val : Filter ℕ) atTop := by
    apply above.mpr
    intro k
    by_contra hn
    have hh := persist j _ (hs k).2 (Ultrafilter.eventually_not.mpr hn)
    exact (Ultrafilter.eventually_not.mp hh) (above.mp hf k)
  apply keep' j {n | g j n < f n}
    (compare_early (mem_Iic.mpr le_rfl) fun k => (hs k).1.mono Iio_subset_Iic_self)
  rw [he]
  exact (step j (V j)).choose_spec.2.2.2 f (fun k => (hs k).1) hv

omit [LinearOrder J] in
/-- Only countably many coordinates need to be retained. At each natural
number where a finite box forces A, select one such witness. -/
private lemma countable_support (g : J → ℕ → ℕ) (D : Filter ℕ) (A : Set ℕ) :
    ∃ B : Set J, B.Countable ∧ Early g D B A := by
  classical
  have H (x : ℕ) : ∃ s : Set J, s.Finite ∧
      (LocalAt g D univ x A → ∀ᶠ n in D, Box g s x n → n ∈ A) := by
    by_cases h : LocalAt g D univ x A
    · obtain ⟨s,hf,_,he⟩ := h
      exact ⟨s,hf,fun _ => he⟩
    exact ⟨∅,finite_empty,fun e => (h e).elim⟩
  choose s hf he using H
  exact ⟨⋃ x, s x,countable_iUnion fun x => (hf x).countable,
    fun x h => ⟨s x,hf x,subset_iUnion s x,he x h⟩⟩

private lemma one_support (g : J → ℕ → ℕ) (D : Filter ℕ) (f : ℕ → ℕ)
    (hc : ℵ₀ < Order.cof J) : ∃ j, Supported g D j f := by
  choose s hs h using fun k => countable_support g D {n | k < f n}
  choose t ht h' using fun k => countable_support g D {n | ¬ k < f n}
  have he : (⋃ k, s k ∪ t k).Countable := countable_iUnion fun k => (hs k).union (ht k)
  have he' : ¬ IsCofinal (⋃ k, s k ∪ t k) := fun h =>
    hc.not_ge ((Order.cof_le h).trans (mk_le_aleph0_iff.mpr he.to_subtype))
  obtain ⟨j,hj⟩ := not_isCofinal_iff.mp he'
  refine ⟨j,fun k => ⟨(h k).mono ?_,(h' k).mono ?_⟩⟩
  · exact fun _ hx => hj _ (mem_iUnion.mpr ⟨k,Or.inl hx⟩)
  · exact fun _ hx => hj _ (mem_iUnion.mpr ⟨k,Or.inr hx⟩)

private lemma realizeOrder [WellFoundedLT J] [Nonempty J]
    (hc : ℵ₀ < Order.cof J) (hr : Order.cof J = #J) (hle : #J ≤ 𝔠) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧
      ∀ I : Type, HasBound U I ↔ #I < #J := by
  classical
  obtain ⟨g,hg⟩ := independent hle
  obtain ⟨D,hm⟩ := maximal_filter g
  obtain ⟨U,hu,h⟩ := stages hg hm
  refine ⟨U,?_,fun I => ⟨?_,?_⟩⟩
  · rcases U.le_cofinite_or_eq_pure with hfree|⟨n,rfl⟩
    · exact hfree
    let j := Classical.arbitrary J
    have hh : g j n < g j n := above.mp (hu j) (g j n)
    exact (lt_irrefl _ hh).elim
  · intro hb
    by_contra! hle'
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle'
    obtain ⟨f,hf,hf'⟩ := hb (fun i => g (Function.invFun e i)) (fun _ => hu _)
    obtain ⟨j,hj⟩ := one_support g D f hc
    obtain ⟨i,hi⟩ := Function.invFun_surjective e.injective j
    have H := hf' i
    rw [hi] at H
    obtain ⟨n,h₁,h₂⟩ := ((h j f hj hf).and H).exists
    exact h₁.not_ge h₂.le
  intro hi f hf
  choose j hj using fun i => one_support g D (f i) hc
  have hn : ¬ IsCofinal (range j) := by
    intro ht
    exact hi.not_ge (hr.symm.le.trans ((Order.cof_le ht).trans mk_range_le))
  obtain ⟨k,hk⟩ := not_isCofinal_iff.mp hn
  refine ⟨g k,hu k,fun i => h k _ ?_ (hf i)⟩
  have hs : Iio (j i) ⊆ Iio k := Iio_subset_Iio (hk _ (mem_range_self i)).le
  exact fun l => ⟨(hj i l).1.mono hs,(hj i l).2.mono hs⟩

private lemma realizeCard (κ : Cardinal.{0}) (hr : κ.IsRegular)
    (hu : ℵ₀ < κ) (hle : κ ≤ 𝔠) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧
      ∀ I : Type, HasBound U I ↔ #I < κ := by
  have hc : Order.cof κ.ord.ToType = κ := (Ordinal.cof_toType _).trans hr.cof_ord
  have : Nonempty κ.ord.ToType := Cardinal.mk_ne_zero_iff.mp
    (by rw [mk_ord_toType]; exact (aleph0_pos.trans hu).ne')
  simpa only [mk_ord_toType] using realizeOrder (J := κ.ord.ToType)
    (hu.trans_eq hc.symm) (hc.trans (mk_ord_toType κ).symm)
    (by rwa [mk_ord_toType])

end Cofinal

open OMA.S_mo_407424 Cofinal Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_407424.main := by
  refine ⟨transfer,realizeCard,?_⟩
  intro h
  obtain ⟨U,hu,hu'⟩ := realizeCard ℵ₁ isRegular_aleph_one aleph0_lt_aleph_one h.le
  obtain ⟨V,hv,hv'⟩ := realizeCard (Order.succ ℵ₁)
    (isRegular_succ aleph0_lt_aleph_one.le)
    (aleph0_lt_aleph_one.trans (Order.lt_succ _)) (Order.succ_le_of_lt h)
  let I := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hI : #I = ℵ₁ := mk_ord_toType _
  have hn : ¬ HasBound U I := fun he => (hu' I |>.mp he).ne hI
  have hy : HasBound V I := (hv' I).mpr (hI.trans_lt (Order.lt_succ _))
  exact ⟨U,V,hu,hv,fun e => hn ((transfer U V hu hv e I).mpr hy),
    fun e => hn ((transfer V U hv hu e I).mp hy)⟩
