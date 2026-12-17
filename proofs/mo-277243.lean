import OMAStatements.S_mo_277243

namespace Counter277243
open Set Filter Topology
open scoped Pointwise
open OMA.S_mo_277243

section CompactPatterns
variable {X K A : Type*} {H : Type} [TopologicalSpace X] [TopologicalSpace H]
variable [TopologicalSpace K] [TopologicalSpace A] [CompactSpace K] [DiscreteTopology A]

lemma locallyPattern (F : X × K → A) (hF : Continuous F) (x : X) :
    {y | ∀ p, F (y,p) = F (x,p)} ∈ 𝓝 x := by
  let R : Set (K × X) := {z | F (z.2,z.1) = F (x,z.1)}
  have hc : Continuous (fun z : K × X => (F (z.2,z.1), F (x,z.1))) :=
    (hF.comp (continuous_snd.prodMk continuous_fst)).prodMk
      (hF.comp (continuous_const.prodMk continuous_fst))
  have hR : IsOpen R := (isOpen_discrete (diagonal A)).preimage hc
  have h : R ∈ (nhdsSet (univ : Set K)) ×ˢ 𝓝 x := by
    apply isCompact_univ.mem_nhdsSet_prod_of_forall
    intro p _
    rw [← nhds_prod_eq]
    exact hR.mem_nhds rfl
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp h
  apply mem_of_superset ht
  intro y hy p
  have hh : (p,y) ∈ s ×ˢ t := ⟨subset_of_mem_nhdsSet hs (mem_univ p), hy⟩
  exact hst hh

lemma finiteOnCompact {T Y : Type*} {L : Set H} (hL : IsCompact L) (b : T → H) (g : T → Y)
    (h : ∀ x : H, ∃ U : Set H, IsOpen U ∧ x ∈ U ∧ (g '' (b ⁻¹' U)).Finite) :
    ∃ U, IsOpen U ∧ L ⊆ U ∧ (g '' (b ⁻¹' U)).Finite := by
  classical
  choose U hUo hUx hUf using h
  have hc : L ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hUx x⟩
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover U hUo hc
  refine ⟨⋃ i ∈ (s : Set H), U i, isOpen_iUnion (fun i => isOpen_iUnion fun _ => hUo i), hs, ?_⟩
  simp only [preimage_iUnion, image_iUnion]
  exact s.finite_toSet.biUnion (fun i _ => hUf i)

variable [Group H] [IsTopologicalGroup H] [T2Space H]

lemma ambientPattern {T : Type*} (b : T → H) (k : K → H) (hk : Continuous k)
    (hi : Function.Injective k) (a : T → K → K)
    (ha : ∀ x p, b x * k p * (b x)⁻¹ = k (a x p)) (e : K → A) (he : Continuous e) :
    ∀ x : H, ∃ U : Set H, IsOpen U ∧ x ∈ U ∧
      ((fun y => fun p => e (a y p)) '' (b ⁻¹' U)).Finite := by
  classical
  let C := closure (range b)
  have hkb : IsClosed (range k) := (isCompact_range hk).isClosed
  have hm (x : C) (p : K) : (x : H) * k p * (x : H)⁻¹ ∈ range k := by
    apply closure_minimal _ (hkb.preimage ((continuous_id.mul continuous_const).mul continuous_inv)) x.2
    rintro _ ⟨y, rfl⟩
    exact ⟨a y p, (ha y p).symm⟩
  let v (z : C × K) : K := (hm z.1 z.2).choose
  have hv (z : C × K) : k (v z) = (z.1 : H) * k z.2 * (z.1 : H)⁻¹ := (hm z.1 z.2).choose_spec
  have hvc : Continuous v := by
    apply (hk.isClosedEmbedding hi).isEmbedding.isInducing.continuous_iff.mpr
    change Continuous (fun z : C × K => k (v z))
    simp only [hv]
    have hc : Continuous (fun z : C × K => (z.1 : H)) := continuous_subtype_val.comp continuous_fst
    exact (hc.mul (hk.comp continuous_snd)).mul hc.inv
  intro x
  by_cases hx : x ∈ C
  · let u : C := ⟨x,hx⟩
    obtain ⟨W, hWs, hWo, hWu⟩ := mem_nhds_iff.mp (locallyPattern (fun z => e (v z)) (he.comp hvc) u)
    obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hWo
    refine ⟨U, hUo, hWu, (finite_singleton (fun p => e (v (u,p)))).subset ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    let y' : C := ⟨b y, subset_closure (mem_range_self _)⟩
    have heq (p : K) : v (y',p) = a y p := hi ((hv (y',p)).trans (ha y p))
    apply mem_singleton_iff.mpr
    funext p
    simpa only [heq] using (hWs (show y' ∈ Subtype.val ⁻¹' U from hy) p)
  · refine ⟨Cᶜ, isClosed_closure.isOpen_compl, hx, finite_empty.subset ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact False.elim (hy (subset_closure (mem_range_self _)))

lemma featherPatterns {T : Type*} [TopologicalSpace T] [One T]
    (b : T → H) (hb : Continuous b) (hb1 : b 1 = 1) (k : K → H) (hk : Continuous k)
    (hi : Function.Injective k) (a : T → K → K)
    (ha : ∀ x p, b x * k p * (b x)⁻¹ = k (a x p))
    (hH : IsFeathered H) :
    ∃ U : ℕ → Set T, (∀ n, U n ∈ 𝓝 (1 : T)) ∧
      ∀ e : K → A, Continuous e → ∃ n, ((fun y => fun p => e (a y p)) '' (U n)).Finite := by
  obtain ⟨L, ⟨l, hl⟩, hL, V, hVo, hV⟩ := hH
  let U : ℕ → Set T := fun n => (fun y => b y * l) ⁻¹' V n
  have hc : Continuous (fun y => b y * l) := hb.mul continuous_const
  refine ⟨U, ?_, ?_⟩
  · intro n
    apply hc.continuousAt.preimage_mem_nhds
    rw [hb1, one_mul]
    exact (hVo n).1.mem_nhds ((hVo n).2 hl)
  · intro e he
    let t : H → H := fun z => z * l⁻¹
    have ht : Continuous t := continuous_id.mul continuous_const
    let g : T → K → A := fun y p => e (a y p)
    obtain ⟨W, hWo, hWs, hWf⟩ := finiteOnCompact (hL.image ht) b g (ambientPattern b k hk hi a ha e he)
    obtain ⟨n, hn⟩ := hV (t ⁻¹' W) (hWo.preimage ht) (fun z hz => hWs (mem_image_of_mem t hz))
    refine ⟨n, hWf.subset (image_mono ?_)⟩
    intro y hy
    have hh := hn hy
    change (b y * l) * l⁻¹ ∈ W at hh
    simpa [mul_assoc] using hh
end CompactPatterns

abbrev I := ℕ → Bool
abbrev D := Multiplicative ℤ
abbrev E := Multiplicative (ZMod 2)
instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩
instance : TopologicalSpace E := ⊥
instance : DiscreteTopology E := ⟨rfl⟩
abbrev P := I → D → E

def cut (n : ℕ) (x : I) : Fin n → Bool := fun j => x j

lemma cut_mono {m n : ℕ} (h : m ≤ n) {x y : I} (e : cut n x = cut n y) :
    cut m x = cut m y := by
  funext j
  exact congrFun e ⟨j, lt_of_lt_of_le j.isLt h⟩

def Bsub : Subgroup (I → D) where
  carrier := {b | ∃ n, ∀ x y, cut n x = cut n y → b x = b y}
  one_mem' := ⟨0, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, fun x y h => congrArg₂ (· * ·) (hm x y (cut_mono (le_max_left ..) h)) (hn x y (cut_mono (le_max_right ..) h))⟩
  inv_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, fun x y h => congrArg Inv.inv (hn x y h)⟩
abbrev B := ↥Bsub

def ev (i : I) (b : B) : D := b.val i

lemma finiteControls (U : Set B) (h : U ∈ 𝓝 (1 : B)) :
    ∃ S : Finset I, ∀ b : B, (∀ i ∈ S, ev i b = 1) → b ∈ U := by
  have hind : IsInducing (Subtype.val : B → I → D) := ⟨rfl⟩
  rw [hind.nhds_eq_comap] at h
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp h
  rw [nhds_pi] at hV
  obtain ⟨S, hS, t, ht, hSt⟩ := Filter.mem_pi.mp hV
  refine ⟨hS.toFinset, fun b hb => hVU (hSt ?_)⟩
  intro i hi
  change ev i b ∈ t i
  rw [hb i (hS.mem_toFinset.mpr hi)]
  exact mem_of_mem_nhds (ht i)

lemma separate (i : I) (S : Finset I) (hi : i ∉ S) (d : D) :
    ∃ b : B, ev i b = d ∧ ∀ j ∈ S, ev j b = 1 := by
  classical
  have h (j : I) (hj : j ∈ S) : ∃ k : ℕ, j k ≠ i k := by
    by_contra h
    push Not at h
    exact hi ((funext h : j = i) ▸ hj)
  let a : I → ℕ := fun j => if hj : j ∈ S then (h j hj).choose + 1 else 0
  let n := S.sup a
  let f : I → D := fun j => if cut n j = cut n i then d else 1
  let b : B := ⟨f, ⟨n, fun x y e => by simp only [f, e]⟩⟩
  refine ⟨b, by simp [ev, b, f], ?_⟩
  intro j hj
  have hle : a j ≤ n := Finset.le_sup (f := a) hj
  have hk : (h j hj).choose < n := by
    simpa only [a, dif_pos hj, Nat.succ_le_iff] using hle
  have hne : cut n j ≠ cut n i := fun he => (h j hj).choose_spec (congrFun he ⟨_, hk⟩)
  change f j = 1
  exact if_neg hne

lemma obstruction (U : ℕ → Set B) (hU : ∀ n, U n ∈ 𝓝 (1 : B)) :
    ∃ i : I, ∀ n, ev i '' U n = univ := by
  classical
  choose S hS using fun n => finiteControls (U n) (hU n)
  let C : Set I := ⋃ n, (S n : Set I)
  obtain ⟨g, hg⟩ := countable_iff_exists_subset_range.mp (countable_iUnion fun n => (S n).finite_toSet.countable : C.Countable)
  let i : I := fun n => !(g n n)
  have hi : i ∉ C := by
    intro hi
    obtain ⟨n, hn⟩ := hg hi
    have hh := congrFun hn n
    change g n n = !g n n at hh
    cases h : g n n <;> simp [h] at hh
  refine ⟨i, fun n => eq_univ_of_forall ?_⟩
  intro d
  obtain ⟨b, hb, h⟩ := separate i (S n) (fun hin => hi (mem_iUnion.mpr ⟨n,hin⟩)) d
  exact ⟨b, hS n b h, hb⟩

lemma evalInj (i : I) : Function.Injective (fun d : D => fun p : P => p i d) := by
  classical
  intro a b h
  by_contra hab
  obtain ⟨v,hv⟩ := exists_ne (1 : E)
  let p : P := fun _ k => if k = a then v else 1
  exact hv (by simpa [p, Ne.symm hab] using congrFun h p)

def shift : B →* MulAut P where
  toFun b := {
    toFun := fun p i j => p i (j * ev i b)
    invFun := fun p i j => p i (j * (ev i b)⁻¹)
    left_inv := by intro p; funext i j; simp [mul_assoc]
    right_inv := by intro p; funext i j; simp [mul_assoc]
    map_mul' := by intros; rfl }
  map_one' := by apply MulEquiv.ext; intro p; funext i j; change p i (j * 1) = p i j; rw [mul_one]
  map_mul' := by intro a b; apply MulEquiv.ext; intro p; funext i j; change p i (j * (ev i a * ev i b)) = p i ((j * ev i a) * ev i b); rw [mul_assoc]

abbrev G := SemidirectProduct P B shift
instance : TopologicalSpace G := TopologicalSpace.induced (fun x : G => (x.left, x.right)) inferInstance
lemma pairInd : IsInducing (fun x : G => (x.left, x.right)) := ⟨rfl⟩
lemma cLeft : Continuous (fun x : G => x.left) := continuous_fst.comp pairInd.continuous
lemma cRight : Continuous (fun x : G => x.right) := continuous_snd.comp pairInd.continuous
lemma cEv (i : I) : Continuous (ev i) := (continuous_apply i).comp continuous_subtype_val
lemma cShift : Continuous (fun x : B × P => shift x.1 x.2) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  let g : B × P → D := fun x => j * ev i x.1
  have hg : Continuous g := continuous_const.mul ((cEv i).comp continuous_fst)
  apply continuous_discrete_rng.mpr
  intro e
  have heq : (fun x : B × P => shift x.1 x.2 i j) ⁻¹' {e} = ⋃ d : D, (g ⁻¹' {d}) ∩ {x : B × P | x.2 i d ∈ ({e} : Set E)} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    change x.2 i (g x) = e ↔ ∃ d, g x = d ∧ x.2 i d = e
    constructor
    · exact fun h => ⟨g x, rfl, h⟩
    · rintro ⟨d, hd, h⟩; rwa [hd]
  rw [heq]
  exact isOpen_iUnion fun d => ((isOpen_discrete _).preimage hg).inter ((isOpen_discrete _).preimage ((continuous_apply d).comp ((continuous_apply i).comp continuous_snd)))

instance : IsTopologicalGroup G where
  continuous_mul := by
    apply pairInd.continuous_iff.mpr
    exact (((cLeft.comp continuous_fst).mul (cShift.comp ((cRight.comp continuous_fst).prodMk (cLeft.comp continuous_snd)))).prodMk ((cRight.comp continuous_fst).mul (cRight.comp continuous_snd)))
  continuous_inv := by
    apply pairInd.continuous_iff.mpr
    exact (cShift.comp (cRight.inv.prodMk cLeft.inv)).prodMk cRight.inv

instance : T2Space G := (show IsEmbedding (fun x : G => (x.left, x.right)) from ⟨pairInd, by rintro ⟨a,b⟩ ⟨c,d⟩ e; cases e; rfl⟩).t2Space

lemma cMk (b : B) : Continuous (fun p : P => (⟨p,b⟩ : G)) :=
  pairInd.continuous_iff.mpr (continuous_id.prodMk continuous_const)
lemma cInl : Continuous (SemidirectProduct.inl (φ := shift) : P → G) := cMk 1
lemma cInr : Continuous (SemidirectProduct.inr (φ := shift) : B → G) :=
  pairInd.continuous_iff.mpr (continuous_const.prodMk continuous_id)

instance : Countable B := by
  let F : (Σ n : ℕ, (Fin n → Bool) → D) → B := fun ⟨n,f⟩ => ⟨fun x => f (cut n x), ⟨n, fun x y h => congrArg f h⟩⟩
  apply Function.Surjective.countable (f := F)
  rintro ⟨b, n, hb⟩
  let fill (v : Fin n → Bool) (j : ℕ) : Bool := if h : j < n then v ⟨j,h⟩ else false
  refine ⟨⟨n,b ∘ fill⟩, Subtype.ext (funext fun x => hb _ _ ?_)⟩
  funext j
  exact dif_pos j.isLt

instance : SigmaCompactSpace G := by
  let s (b : B) : Set G := range (fun p : P => (⟨p,b⟩ : G))
  refine SigmaCompactSpace.of_countable (range s) (countable_range s) ?_ ?_
  · rintro _ ⟨b,rfl⟩; exact isCompact_range (cMk b)
  · apply eq_univ_of_forall
    intro x
    exact mem_sUnion.mpr ⟨s x.right, mem_range_self _, x.left, rfl⟩

lemma weakG : IsWeaklyFeathered G := by
  have h : range (SemidirectProduct.inl (φ := shift)) = (fun x : G => x.right) ⁻¹' ({1} : Set B) := by
    ext ⟨p,b⟩
    change (∃ a : P, (⟨a,1⟩ : G) = ⟨p,b⟩) ↔ b = 1
    exact ⟨fun ⟨_,h⟩ => (congrArg SemidirectProduct.right h).symm, fun h => ⟨p, by rw [h]⟩⟩
  refine ⟨_, range_nonempty _, isCompact_range cInl, ?_⟩
  rw [h]
  apply IsGδ.preimage cRight
  have he : ({1} : Set B) = ⋂ b : {b : B // b ≠ 1}, ({(b : B)} : Set B)ᶜ := by
    ext b
    simp only [mem_singleton_iff, mem_iInter, mem_compl_iff]
    exact ⟨fun h a eq => a.property (eq.symm.trans h), fun h => by by_contra hn; exact h ⟨b,hn⟩ rfl⟩
  rw [he]
  exact IsGδ.iInter_of_isOpen fun _ => isClosed_singleton.isOpen_compl

lemma narrow {T : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LindelofSpace T] :
    IsOmegaNarrow T := by
  intro U hU hne
  obtain ⟨u, hu⟩ := hne
  let V (x : T) := (fun y : T => x⁻¹ * y) ⁻¹' U
  let W (x : T) := (fun y : T => y * x⁻¹) ⁻¹' U
  have hV : (univ : Set T) ⊆ ⋃ x, V x := by
    intro y _
    refine mem_iUnion.mpr ⟨y * u⁻¹, ?_⟩
    change (y * u⁻¹)⁻¹ * y ∈ U
    simpa [mul_assoc] using hu
  have hW : (univ : Set T) ⊆ ⋃ x, W x := by
    intro y _
    refine mem_iUnion.mpr ⟨u⁻¹ * y, ?_⟩
    change y * (u⁻¹ * y)⁻¹ ∈ U
    simpa [← mul_assoc] using hu
  obtain ⟨s, hs, hVs⟩ := isLindelof_univ.elim_countable_subcover V (fun x => hU.preimage (continuous_const.mul continuous_id)) hV
  obtain ⟨t, ht, hWt⟩ := isLindelof_univ.elim_countable_subcover W (fun x => hU.preimage (continuous_id.mul continuous_const)) hW
  refine ⟨s ∪ t, hs.union ht, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx, hv⟩ := mem_iUnion₂.mp (hVs (mem_univ y))
    exact ⟨x, Or.inl hx, x⁻¹ * y, hv, by simp⟩
  · intro y
    obtain ⟨x, hx, hv⟩ := mem_iUnion₂.mp (hWt (mem_univ y))
    exact ⟨x, Or.inr hx, y * x⁻¹, hv, by simp⟩

lemma noInj {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hH : IsFeathered H) (f : G →* H)
    (hf : Continuous (f : G → H)) (hi : Function.Injective f) : False := by
  let b : B →* H := f.comp (SemidirectProduct.inr (φ := shift))
  let k : P →* H := f.comp (SemidirectProduct.inl (φ := shift))
  have hconj (x : B) (p : P) : b x * k p * (b x)⁻¹ = k (shift x p) := by
    simpa [b, k, map_mul, map_inv] using congrArg f (SemidirectProduct.inl_aut (φ := shift) x p).symm
  obtain ⟨U, hU, hpat⟩ := featherPatterns (A := E) b (hf.comp cInr) (map_one b)
    k (hf.comp cInl) (hi.comp SemidirectProduct.inl_injective) (fun x p => shift x p) hconj hH
  obtain ⟨i, hall⟩ := obstruction U hU
  obtain ⟨n, hn⟩ := hpat (fun p => p i 1) ((continuous_apply (1 : D)).comp (continuous_apply i))
  have hr : (range (fun d : D => fun p : P => p i d)).Finite := by
    apply hn.subset
    rintro _ ⟨d, rfl⟩
    have hd : d ∈ ev i '' U n := by rw [hall n]; exact mem_univ d
    obtain ⟨x, hx, hxd⟩ := hd
    refine ⟨x, hx, ?_⟩
    funext p
    change p i (1 * ev i x) = p i d
    rw [one_mul, hxd]
  apply (infinite_univ : (univ : Set D).Infinite)
  refine Set.Finite.of_finite_image (f := fun d : D => fun p : P => p i d) ?_ (evalInj i).injOn
  rwa [image_univ]

end Counter277243

open Counter277243 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277243.main) := by
  intro h
  obtain ⟨H, gH, tH, hg, hT, hF, f, hf, hi⟩ := h G narrow weakG
  letI : Group H := gH
  letI : TopologicalSpace H := tH
  letI : IsTopologicalGroup H := hg
  letI : T2Space H := hT
  exact noInj hF f hf hi
