import OMAStatements.S_mo_473053
import Mathlib
open OMA.S_mo_473053 ProfiniteGrp.ProfiniteCompletion
namespace OMA_Helpers
open CategoryTheory

abbrev j := etaFn (GrpCat.of F₂)

lemma extendHom (P : ProfiniteGrp.{0}) (f : F₂ →* P) :
    ∃ g : completedF₂ →* P, Continuous g ∧ ∀ x, g (j x) = f x := by
  let h : GrpCat.of F₂ ⟶ GrpCat.of P := GrpCat.ofHom f
  let g := ProfiniteGrp.ProfiniteCompletion.lift (P := P) h
  exact ⟨g.hom.toMonoidHom, g.hom.continuous, fun x =>
    congrArg (fun k : GrpCat.of F₂ ⟶ GrpCat.of P => k x) (lift_eta (P := P) h)⟩


abbrev A := completedF₂
abbrev E := A →* A
abbrev J : F₂ →* A := (eta (GrpCat.of F₂)).hom

structure View where
  G : Type
  [grp : Group G]
  [fin : Finite G]
  π : A →* G
  op : ∀ s : Set G, IsOpen (π ⁻¹' s)

variable (f : E)

def it (n : ℕ) : E where
  toFun := f^[n]
  map_one' := Function.iterate_fixed (f.map_one) n
  map_mul' x y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul]

def stage (v : View) (n : ℕ) : Subgroup A :=
  let := v.grp
  ((v.π.comp (it f n)).range).comap v.π

def K : Subgroup F₂ := ⨅ (v : View) (n : ℕ), (stage f v n).comap J

lemma memK (x : F₂) : x ∈ K f ↔ ∀ (v : View) (n : ℕ), ∃ y, v.π (f^[n] y) = v.π (j x) := by
  simp only [K, Subgroup.mem_iInf]
  rfl

lemma stage_le (v : View) {n m : ℕ} (h : n ≤ m) : stage f v m ≤ stage f v n := by
  rintro x ⟨y,hy⟩
  refine ⟨f^[m-n] y, ?_⟩
  change v.π (f^[n] (f^[m-n] y)) = _
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le h]
  exact hy

def pair (v w : View) : View :=
  let := v.grp
  let := w.grp
  let := v.fin
  let := w.fin
  { G := v.G × w.G
    π := v.π.prod w.π
    op := by
      intro s
      rw [isOpen_iff_mem_nhds]
      intro x hx
      exact Filter.mem_of_superset (Filter.inter_mem
        ((v.op {v.π x}).mem_nhds (show v.π x ∈ ({v.π x} : Set v.G) from rfl))
        ((w.op {w.π x}).mem_nhds (show w.π x ∈ ({w.π x} : Set w.G) from rfl)))
        (by
          rintro y ⟨hy,hz⟩
          change (v.π y, w.π y) ∈ s
          rwa [show v.π y = v.π x from hy, show w.π y = w.π x from hz]) }

lemma separate (s : Finset F₂) :
    ∃ (v : View) (n : ℕ), ∀ x ∈ s, j x ∈ stage f v n → x ∈ K f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{ G := Unit, π := 1, op := fun s => (continuous_const (y := (1 : Unit))).isOpen_preimage s (isOpen_discrete _) }, 0, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨v,n,h⟩ := ih
    by_cases hx : x ∈ K f
    · exact ⟨v,n,by simpa [hx] using h⟩
    rw [memK] at hx
    push Not at hx
    obtain ⟨w,m,hw⟩ := hx
    refine ⟨pair v w, n+m, ?_⟩
    intro z hz hz'
    rcases Finset.mem_insert.mp hz with rfl | hs
    · obtain ⟨y,hy⟩ := stage_le f (pair v w) (Nat.le_add_left m n) hz'
      exact (hw y (congrArg Prod.snd hy)).elim
    · obtain ⟨y,hy⟩ := stage_le f (pair v w) (Nat.le_add_right n m) hz'
      exact h z hs ⟨y,congrArg Prod.fst hy⟩

variable {G : Type} [Group G]

lemma potential (φ : K f →* G) :
    ∃ b : F₂ → G, b 1 = 1 ∧ ∀ x y : F₂, ∀ h : x⁻¹ * y ∈ K f,
      b y = b x * φ ⟨_,h⟩ := by
  let t (x : F₂) := Quotient.out (QuotientGroup.mk x : F₂ ⧸ K f)
  have ht (x : F₂) : (t x)⁻¹ * x ∈ K f := QuotientGroup.eq.mp (Quotient.out_eq _)
  let c (x : F₂) := φ ⟨_,ht x⟩
  refine ⟨fun x => (c 1)⁻¹ * c x, inv_mul_cancel _, ?_⟩
  intro x y h
  have e : t x = t y := congrArg Quotient.out (QuotientGroup.eq.mpr h)
  rw [mul_assoc]
  apply congrArg ((c 1)⁻¹ * ·)
  unfold c
  rw [← map_mul]
  apply congrArg φ
  apply Subtype.ext
  change (t y)⁻¹ * y = (t x)⁻¹ * x * (x⁻¹ * y)
  rw [e]
  group

open FreeGroup (of)
lemma path (w x : F₂) :
    ∃ S : Finset F₂, ∀ {Y : Type} (ρ : F₂ →* Equiv.Perm Y) (d : F₂ → Y),
      (∀ i : Fin 2, ∀ y ∈ S, ρ (of i) (d y) = d (of i * y)) →
      ρ w (d x) = d (w * x) := by
  classical
  induction w using FreeGroup.induction_on generalizing x with
  | C1 => exact ⟨∅, by simp⟩
  | of i => exact ⟨{x}, fun _ _ h => h i x (by simp)⟩
  | inv_of i ih =>
    obtain ⟨S,h⟩ := ih ((of i)⁻¹ * x)
    refine ⟨S, ?_⟩
    intro Y ρ d H
    rw [map_inv]
    apply (ρ (of i)).symm_apply_eq.mpr
    rw [h ρ d H, mul_inv_cancel_left]
  | mul u v hu hv =>
    obtain ⟨S,h⟩ := hu (v*x)
    obtain ⟨T,k⟩ := hv x
    refine ⟨S ∪ T, ?_⟩
    intro Y ρ d H
    rw [map_mul, Equiv.Perm.mul_apply, k ρ d (fun i y hy => H i y
      (Finset.mem_union_right _ hy)), h ρ d (fun i y hy => H i y
      (Finset.mem_union_left _ hy)), mul_assoc]

def twist {X : Type} (p : Equiv.Perm X) (l : X → G) : Equiv.Perm (X × G) where
  toFun z := (p z.1, l z.1 * z.2)
  invFun z := (p.symm z.1, (l (p.symm z.1))⁻¹ * z.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]

lemma period (hf : Continuous f) (ρ : A →* G) (hc : Continuous ρ) (N : ℕ) :
    ∃ n ≥ N, ∀ x ∈ K f, ρ (f^[n] (j x)) = ρ (j x) := by
  let r (n : ℕ) := (ρ.comp (it f n)).comp J
  let : Finite (F₂ →* G) := Finite.of_equiv _ (FreeGroup.lift (α := Fin 2) (β := G))
  have ex : ∃ a b : ℕ, a < b ∧ r ((N+1)*a) = r ((N+1)*b) := by
    by_contra! h
    refine @not_finite ℕ _ ?_
    apply Finite.of_injective (fun a : ℕ => r ((N+1)*a))
    intro a b e
    exact le_antisymm (le_of_not_gt fun H => h b a H e.symm)
      (le_of_not_gt fun H => h a b H e)
  obtain ⟨a,b,hab,e⟩ := ex
  let m := (N+1)*a
  let n := (N+1)*(b-a)
  have he : (fun y => ρ (f^[m+n] y)) = fun y => ρ (f^[m] y) := by
    apply (denseRange (GrpCat.of F₂)).equalizer (hc.comp (hf.iterate _)) (hc.comp (hf.iterate _))
    have hn : m+n = (N+1)*b := by unfold m n; rw [← mul_add, Nat.add_sub_of_le hab.le]
    funext x
    simp only [Function.comp_apply, hn]
    exact DFunLike.congr_fun e.symm x
  let v : View := { G := G × G, π := ρ.prod (ρ.comp (it f n))
                    op := by
                      intro s
                      exact (hc.prodMk (hc.comp (hf.iterate n))).isOpen_preimage s (isOpen_discrete _) }
  refine ⟨n, by unfold n; nlinarith [Nat.sub_pos_of_lt hab], ?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := (memK f x).mp hx v m
  have E := congrFun he y
  rw [add_comm, Function.iterate_add_apply] at E
  exact (congrArg Prod.snd hy).symm.trans (E.trans (congrArg Prod.fst hy))

variable {X : Type} [Finite X]

def compatible (p : Equiv.Perm X) (r : Equiv.Perm (X × G)) :=
  ∀ x g, r (x,g) = (p x, (r (x,1)).2 * g)

omit [TopologicalSpace G] [DiscreteTopology G] in
lemma twLift (p : A →* Equiv.Perm X) (l : Fin 2 → X → G)
    [TopologicalSpace (Equiv.Perm X)] [DiscreteTopology (Equiv.Perm X)]
    [TopologicalSpace (Equiv.Perm (X × G))] [DiscreteTopology (Equiv.Perm (X × G))]
    (hp : Continuous p) :
    ∃ R : A →* Equiv.Perm (X × G), Continuous R ∧
      (∀ i, R (j (of i)) = twist (p (j (of i))) (l i)) ∧
      ∀ y, compatible (p y) (R y) := by
  let r := FreeGroup.lift fun i => twist (p (j (of i))) (l i)
  obtain ⟨R,hR,e⟩ := extendHom (ProfiniteGrp.of (Equiv.Perm (X × G))) r
  refine ⟨R,hR, fun i => (e _).trans (FreeGroup.lift_apply_of), ?_⟩
  intro y
  apply (denseRange (GrpCat.of F₂)).induction_on (p := fun y => compatible (p y) (R y))
  · exact (show IsClosed {z : Equiv.Perm X × Equiv.Perm (X × G) | compatible z.1 z.2}
      from isClosed_discrete _).preimage (hp.prodMk hR)
  intro w
  change compatible (p (j w)) (R (j w))
  rw [e]
  change compatible ((p.comp J) w) (r w)
  induction w using FreeGroup.induction_on with
  | C1 => simp [compatible]
  | of i =>
    rw [show r (of i) = _ from FreeGroup.lift_apply_of]
    intro x g
    change (_, _ * g) = (_, (_ * (1 : G)) * g)
    rw [mul_one]
    rfl
  | inv_of i _ =>
    rw [map_inv, map_inv, show r (of i) = _ from FreeGroup.lift_apply_of]
    intro x g
    change (_, _ * g) = (_, (_ * (1 : G)) * g)
    rw [mul_one]
    rfl
  | mul u v hu hv =>
    rw [map_mul, map_mul]
    intro x g
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hv x g, hu, hv x 1, hu _ (_ * 1)]
    simp [mul_assoc]

omit [DiscreteTopology G] in
lemma descend (hf : Continuous f) (p : A →* Equiv.Perm X) (a : X)
    [TopologicalSpace (Equiv.Perm (X × G))] [DiscreteTopology (Equiv.Perm (X × G))]
    (R : A →* Equiv.Perm (X × G)) (hR : Continuous R)
    (hc : ∀ y, compatible (p y) (R y)) (m : ℕ)
    (hm : ∀ y, p (f^[m] y) a = a) :
    ∃ ψ : A →* G, Continuous ψ ∧ ∀ x ∈ K f, ψ (f (j x)) = (R (j x) (a,1)).2 := by
  obtain ⟨n,hn,he⟩ := period f hf R hR (m+1)
  let k := n-1
  have hk (y : A) : p (it f k y) a = a := by
    change p (f^[k] y) a = a
    have e : k = m + (k-m) := by unfold k; omega
    rw [e, Function.iterate_add_apply, hm]
  let ψ : A →* G := {
    toFun y := (R (it f k y) (a,1)).2
    map_one' := by simp
    map_mul' x y := by
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, hc (it f k y), hk, mul_one, hc]
  }
  refine ⟨ψ, (continuous_of_discreteTopology (f := fun σ : Equiv.Perm (X × G) =>
    (σ (a,1)).2)).comp (hR.comp (hf.iterate k)), ?_⟩
  intro x hx
  change (R (f^[k] (f (j x))) (a,1)).2 = _
  rw [← Function.iterate_succ_apply, show k.succ=n by unfold k; omega, he x hx]

lemma approx (hf : Continuous f) (φ : K f →* G) (s : Finset (K f)) :
    ∃ ψ : A →* G, Continuous ψ ∧ ∀ x ∈ s, ψ (f (j x.val)) = φ x := by
  classical
  obtain ⟨b,hb,hb'⟩ := potential f φ
  choose S hs using fun x : K f => path x.val 1
  let T := s.biUnion S
  obtain ⟨v,m,hv⟩ := separate f ((T ×ˢ T).image fun z => z.1⁻¹ * z.2)
  let := v.grp
  let := v.fin
  let H := (v.π.comp (it f m)).range
  let Y := v.G ⧸ H
  let p := (MulAction.toPermHom v.G Y).comp v.π
  let a : Y := QuotientGroup.mk (1 : v.G)
  have ep (x : A) : p x a = (QuotientGroup.mk (v.π x) : Y) := by
    change (QuotientGroup.mk (v.π x * 1) : Y) = _
    rw [mul_one]
  have hm (y : A) : p (f^[m] y) a = a := by
    rw [ep]
    symm
    rw [QuotientGroup.eq, inv_one, one_mul]
    exact ⟨y,rfl⟩
  let q (x : F₂) := p (J x) a
  have lab (i : Fin 2) (z : Y) : ∃ g : G, ∀ x ∈ T, q x = z → g * b x = b (of i * x) := by
    by_cases h : ∃ x ∈ T, q x = z
    · obtain ⟨x,hx,rfl⟩ := h
      refine ⟨b (of i * x) * (b x)⁻¹, ?_⟩
      intro y hy he
      have hxy : x⁻¹ * y ∈ K f := by
        apply hv _ (Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩)
        change v.π (J (x⁻¹ * y)) ∈ H
        rw [map_mul, map_inv, map_mul, map_inv, ← QuotientGroup.eq, ← ep, ← ep]
        exact he.symm
      have e : (of i * x)⁻¹ * (of i * y) = x⁻¹ * y := by group
      rw [hb' x y hxy, hb' (of i * x) (of i * y) (e.symm ▸ hxy), mul_assoc,
        inv_mul_cancel_left]
      exact congrArg (fun k => b (of i * x) * φ k) (Subtype.ext e.symm)
    · exact ⟨1,fun x hx he => (h ⟨x,hx,he⟩).elim⟩
  choose l hl using lab
  let : TopologicalSpace (Equiv.Perm Y) := ⊥
  let : DiscreteTopology (Equiv.Perm Y) := ⟨rfl⟩
  let : TopologicalSpace (Equiv.Perm (Y × G)) := ⊥
  let : DiscreteTopology (Equiv.Perm (Y × G)) := ⟨rfl⟩
  have hp : Continuous p := continuous_def.mpr fun s _ => v.op ((MulAction.toPermHom v.G Y) ⁻¹' s)
  obtain ⟨R,hR,hr,hc⟩ := twLift p l hp
  obtain ⟨ψ,hψ,e⟩ := descend f hf p a R hR hc m hm
  refine ⟨ψ,hψ,?_⟩
  intro x hx
  rw [e _ x.property]
  have eq := hs x (R.comp J) (fun y => (q y,b y)) (by
    intro i y hy
    change R (j (of i)) (q y,b y) = _
    rw [hr]
    exact Prod.ext (by unfold q; rw [map_mul, map_mul]; rfl)
      (hl i _ _ (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩) rfl))
  have hq : q 1 = a := by simp [q]
  rw [hq, hb, mul_one] at eq
  have h1 : 1⁻¹ * x.val ∈ K f := by simp
  exact (congrArg Prod.snd eq).trans ((hb' 1 x.val h1).trans (by
    rw [hb, one_mul]; exact congrArg φ (Subtype.ext (by simp))))

abbrev B := IsFreeGroup.Generators (K f)

lemma periodic (hf : Continuous f) (h : Nontrivial (B f)) (ρ : A →* G) (hc : Continuous ρ) :
    ∃ n : ℕ, ∀ x, ρ (f (f^[n] x)) = ρ x := by
  classical
  let C := {g : A →* G // Continuous g}
  let ev (g : C) (i : Fin 2) := g.val (j (of i))
  have hi : Function.Injective ev := by
    intro g k e
    have eq : g.val.comp J = k.val.comp J := FreeGroup.ext_hom _ _ (fun i => congrFun e i)
    apply Subtype.ext
    exact DFunLike.ext' ((denseRange (GrpCat.of F₂)).equalizer g.property k.property
      (funext fun x => DFunLike.congr_fun eq x))
  let := Finite.of_injective ev hi
  let : Nonempty C := ⟨⟨ρ,hc⟩⟩
  let d : C → C := fun g => ⟨g.val.comp f,g.property.comp hf⟩
  obtain ⟨u,v,huv⟩ := h.exists_pair_ne
  let a := IsFreeGroup.of u
  let b := IsFreeGroup.of v
  let t (g : C) : Fin 2 → G := ![g.val (j a.val), g.val (j b.val)]
  have hs : Function.Surjective (t ∘ d) := by
    intro y
    let φ : K f →* G := IsFreeGroup.lift fun i => if i = u then y 0 else y 1
    obtain ⟨ψ,hψ,e⟩ := approx f hf φ {a,b}
    refine ⟨⟨ψ,hψ⟩, ?_⟩
    funext i
    fin_cases i
    · change ψ (f (j a.val)) = y 0
      rw [e a (by simp)]
      simp [φ,a,IsFreeGroup.lift_of]
    · change ψ (f (j b.val)) = y 1
      rw [e b (by simp)]
      simp [φ,b,IsFreeGroup.lift_of,huv.symm]
  have hd : Function.Injective d := by
    have sur : Function.Surjective ((t ∘ d) ∘ Function.invFun ev) := by
      intro y
      obtain ⟨x,hx⟩ := hs y
      exact ⟨ev x, by rw [Function.comp_apply, Function.leftInverse_invFun hi x, hx]⟩
    intro x y he
    apply hi
    apply Finite.injective_iff_surjective.mpr sur
    simp only [Function.comp_apply, Function.leftInverse_invFun hi x, Function.leftInverse_invFun hi y, he]
  let σ : Equiv.Perm C := Equiv.ofBijective d ⟨hd,Finite.injective_iff_surjective.mp hd⟩
  let r : C := ⟨ρ,hc⟩
  have H (k : ℕ) (x : A) : ((σ ^ k) r).val x = ρ (f^[k] x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply]
      exact ih (f x)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
  refine ⟨n,fun x => ?_⟩
  rw [← Function.iterate_succ_apply' f, ← hn, ← H, pow_orderOf_eq_one]
  rfl

lemma bij (hf : Continuous f) (h : Nontrivial (B f)) : Function.Bijective f := by
  have hits (x : A) (U : Set A) (ho : IsOpen U) (hx : x ∈ U) :
      ∃ n : ℕ, f (f^[n] x) ∈ U := by
    obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (ho.preimage (continuous_const.mul continuous_id' : Continuous (fun y : A => x * y)))
      (by simpa using hx)
    obtain ⟨n,hn⟩ := periodic f hf h (QuotientGroup.mk' N.toSubgroup) QuotientGroup.continuous_mk
    have e := (QuotientGroup.eq.mp (hn x).symm)
    have H := hN e
    change x * (x⁻¹ * f (f^[n] x)) ∈ U at H
    exact ⟨n, by simpa using H⟩
  constructor
  · intro x y he
    by_contra hne
    obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (X := A) (x := x⁻¹ * y)) (by exact fun e => hne (inv_mul_eq_one.mp (Eq.symm e)))
    obtain ⟨n,hn⟩ := periodic f hf h (QuotientGroup.mk' N.toSubgroup) QuotientGroup.continuous_mk
    have e := (hn x).symm
    rw [← Function.iterate_succ_apply' f, Function.iterate_succ_apply, he,
      ← Function.iterate_succ_apply, Function.iterate_succ_apply', hn] at e
    exact hN (QuotientGroup.eq.mp e) rfl
  · intro x
    by_contra hx
    obtain ⟨n,hn⟩ := hits x _ (isCompact_range hf).isClosed.isOpen_compl hx
    exact hn ⟨_,rfl⟩

abbrev Z := Multiplicative ℤ

lemma primitive (u : F₂) (hu : ∀ (n : ℕ) [NeZero n],
    ∃ ψ : F₂ →* Multiplicative (ZMod n), ψ u = Multiplicative.ofAdd 1) :
    ∃ ψ : F₂ →* Z, ψ u = Multiplicative.ofAdd 1 := by
  let L : AddSubgroup ℤ := (MonoidHom.eval (N := Z) u).range.toAddSubgroup
  obtain ⟨z,hz⟩ := IsAddCyclic.exists_generator (α := L)
  let n := if z.val = 0 then 2 else z.val.natAbs
  have hn : n ≠ 0 := by unfold n; split <;> simp_all
  let : NeZero n := ⟨hn⟩
  obtain ⟨ψ,hψ⟩ := hu n
  let g : F₂ →* Z := FreeGroup.lift fun i =>
    Multiplicative.ofAdd ((ψ (of i)).toAdd.val : ℤ)
  let r : Z →* Multiplicative (ZMod n) :=
    AddMonoidHom.toMultiplicative (Int.castRingHom (ZMod n)).toAddMonoidHom
  have e : r.comp g = ψ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply]
    unfold g
    rw [FreeGroup.lift_apply_of]
    apply Multiplicative.toAdd.injective
    change (((ψ (of i)).toAdd.val : ℤ) : ZMod n) = _
    simp
  have hm : (g u).toAdd ∈ L := ⟨g,rfl⟩
  have hd : z.val ∣ (g u).toAdd := by
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hz ⟨_,hm⟩)
    exact ⟨k,by simpa [mul_comm] using (congrArg Subtype.val hk).symm⟩
  have hd' : (n : ℤ) ∣ (g u).toAdd := by
    unfold n
    split
    · rename_i h
      rw [h,zero_dvd_iff] at hd
      simp [hd]
    · simpa using hd
  have eq : ((g u).toAdd : ZMod n) = 1 :=
    congrArg Multiplicative.toAdd ((DFunLike.congr_fun e u).trans hψ)
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd'] at eq
  have dd : (n : ℤ) ∣ 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using eq.symm)
  change (1 : ℤ) ∈ L
  have hnL : (n : ℤ) ∈ L := by
    unfold n at *
    split at dd
    · norm_num at dd
    · simp only [if_neg ‹z.val ≠ 0›, Int.natCast_natAbs]
      rcases le_total 0 z.val with h | h
      · rw [abs_of_nonneg h]; exact z.property
      · rw [abs_of_nonpos h]; exact L.neg_mem z.property
  obtain ⟨k,hk⟩ := dd
  rw [hk,mul_comm]
  simpa using L.zsmul_mem hnL k

lemma forward (w : F₂) (hw : ∀ g : F₂ →* F₂, g w = w → Function.Bijective g)
    (hf : Continuous f) (he : f (j w) = j w) : Function.Bijective f := by
  classical
  by_cases h : Nontrivial (B f)
  · exact bij f hf h
  have sub := not_nontrivial_iff_subsingleton.mp h
  have hwK : w ∈ K f := (memK f w).mpr fun v n =>
    ⟨j w,congrArg v.π (Function.iterate_fixed he n)⟩
  have ret : ∃ g : F₂ →* Z, ∃ d : Z →* F₂, (d.comp g).comp (K f).subtype = (K f).subtype := by
    cases isEmpty_or_nonempty (B f) with
    | inl h0 =>
      exact ⟨1,1,IsFreeGroup.ext_hom (fun i => (h0.false i).elim)⟩
    | inr h1 =>
      obtain ⟨i⟩ := h1
      let u := IsFreeGroup.of i
      have ex : ∀ (n : ℕ) [NeZero n], ∃ ψ : F₂ →* Multiplicative (ZMod n),
          ψ u.val = Multiplicative.ofAdd 1 := by
        intro n hn
        let M := Multiplicative (ZMod n)
        let : TopologicalSpace M := ⊥
        let : DiscreteTopology M := ⟨rfl⟩
        let φ : K f →* M := IsFreeGroup.lift fun _ => Multiplicative.ofAdd 1
        obtain ⟨ψ,_,e⟩ := approx f hf φ {u}
        exact ⟨(ψ.comp f).comp J,(e u (by simp)).trans (IsFreeGroup.lift_of _ _)⟩
      obtain ⟨g,hg⟩ := primitive u.val ex
      refine ⟨g,zpowersHom F₂ u.val,IsFreeGroup.ext_hom ?_⟩
      intro k
      rw [sub.elim k i]
      change (zpowersHom F₂ u.val) (g u.val) = u.val
      rw [hg]
      exact zpow_one _
  obtain ⟨g,d,hd⟩ := ret
  have hi := (hw (d.comp g) (DFunLike.congr_fun hd ⟨w,hwK⟩)).1
  have e : (of 0 : F₂) * of 1 = of 1 * of 0 := by
    apply hi
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_mul g, map_mul g, mul_comm]
  exact absurd e (by decide)
open FreeGroup
lemma traceSet {X : Type} [MulAction F₂ X] (w : F₂) (x : X) :
    ∃ S : Finset X, x ∈ S ∧ w • x ∈ S ∧
      ∀ (T : Finset X), S ⊆ T → ∀ (ρ : F₂ →* Equiv.Perm T),
        (∀ (i : Fin 2) (a : T), (of i : F₂) • a.val ∈ T →
          (ρ (of i) a).val = (of i : F₂) • a.val) →
        ∀ a : T, a.val = x → (ρ w a).val = w • x := by
  classical
  induction w using FreeGroup.induction_on generalizing x with
  | C1 => exact ⟨{x}, by simp⟩
  | of i =>
    refine ⟨{x, (of i : F₂) • x}, by simp, by simp, ?_⟩
    intro T ht ρ h a ha
    subst x
    exact h i a (ht (by simp))
  | inv_of i ih =>
    let y := (of i : F₂)⁻¹ • x
    obtain ⟨S, hy, hx, h⟩ := ih y
    have e : (of i : F₂) • y = x := smul_inv_smul _ _
    refine ⟨S, e ▸ hx, hy, ?_⟩
    intro T ht ρ hr a ha
    let b : T := ⟨y, ht hy⟩
    have eq : ρ (of i) b = a := Subtype.ext ((h T ht ρ hr b rfl).trans (e.trans ha.symm))
    rw [_root_.map_inv, ← eq]
    exact congrArg Subtype.val ((ρ (of i)).symm_apply_apply b)
  | mul u v hu hv =>
    obtain ⟨S, hx, hvx, H⟩ := hv x
    obtain ⟨U, _, huv, K⟩ := hu (v • x)
    rw [mul_smul]
    refine ⟨S ∪ U, Finset.mem_union_left _ hx, Finset.mem_union_right _ huv, ?_⟩
    intro T ht ρ hr a ha
    rw [_root_.map_mul, Equiv.Perm.mul_apply]
    exact K T (Finset.subset_union_right.trans ht) ρ hr _
      (H T (Finset.subset_union_left.trans ht) ρ hr a ha)

lemma simulate {X : Type} [MulAction F₂ X] (s : Finset F₂) (x : X) :
    ∃ (T : Finset X) (ρ : F₂ →* Equiv.Perm T) (a : T), a.val = x ∧
      ∀ w ∈ s, (ρ w a).val = w • x := by
  classical
  choose S hs using fun w : F₂ => traceSet w x
  let T := insert x (s.biUnion S)
  have he (i : Fin 2) : ∃ σ : Equiv.Perm T, ∀ a : T, (of i : F₂) • a.val ∈ T →
      (σ a).val = (of i : F₂) • a.val := by
    let D := {a : T // (of i : F₂) • a.val ∈ T}
    let g : D → T := fun a => ⟨_, a.property⟩
    obtain ⟨σ, h⟩ := Equiv.Perm.exists_extending_pair (fun a : D => a.val) g
      Subtype.val_injective (by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        exact (MulAction.injective (of i : F₂)) (congrArg Subtype.val hab))
    exact ⟨σ, fun a ha => congrArg Subtype.val (h ⟨a, ha⟩)⟩
  choose σ hσ using he
  refine ⟨T, FreeGroup.lift σ, ⟨x, by simp [T]⟩, rfl, fun w hw =>
    (hs w).2.2 T (fun z hz => Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨w, hw, hz⟩)) _ ?_ _ rfl⟩
  intro i
  rw [FreeGroup.lift_apply_of]
  exact hσ i
lemma onto (f : F₂ →* F₂) (hd : DenseRange (j ∘ f)) : Function.Surjective f := by
  classical
  intro z
  let X := F₂ ⧸ f.range
  let x : X := QuotientGroup.mk (1 : F₂)
  obtain ⟨T, ρ, a, ha, h⟩ := simulate (insert z (Finset.univ.image fun i : Fin 2 => f (of i))) x
  have fix : ∀ w : F₂, ρ (f w) a = a := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      apply Subtype.ext
      rw [h _ (by simp), ha]
      change (QuotientGroup.mk (f (of i) * 1) : X) = QuotientGroup.mk 1
      symm
      rw [QuotientGroup.eq, inv_one, one_mul, mul_one]
      exact ⟨_, rfl⟩
    | inv_of i ih =>
      rw [_root_.map_inv, _root_.map_inv]
      exact (ρ (f (of i))).symm_apply_eq.mpr ih.symm
    | mul u v hu hv => simp [_root_.map_mul, hv, hu]
  let : TopologicalSpace (Equiv.Perm T) := ⊥
  let : DiscreteTopology (Equiv.Perm T) := ⟨rfl⟩
  obtain ⟨g, hg, he⟩ := extendHom (ProfiniteGrp.of (Equiv.Perm T)) ρ
  have hz : g (j z) a = a := by
    apply hd.induction_on (p := fun b => g b a = a)
    · exact (show IsClosed {σ : Equiv.Perm T | σ a = a} from isClosed_discrete _).preimage hg
    · intro w
      rw [Function.comp_apply, he, fix]
  rw [he] at hz
  have eq := h z (by simp)
  rw [hz, ha] at eq
  change (QuotientGroup.mk (1 : F₂) : X) = QuotientGroup.mk (z * 1) at eq
  rw [QuotientGroup.eq, inv_one, one_mul, mul_one] at eq
  exact eq

lemma inj : Function.Injective j := by
  intro u v huv
  obtain ⟨T, ρ, a, _, h⟩ := simulate {u,v} (1 : F₂)
  let : TopologicalSpace (Equiv.Perm T) := ⊥
  let : DiscreteTopology (Equiv.Perm T) := ⟨rfl⟩
  obtain ⟨g, _, he⟩ := extendHom (ProfiniteGrp.of (Equiv.Perm T)) ρ
  have eq := congrArg (fun b => (g b a).val) huv
  simpa only [he, h u (by simp), h v (by simp), smul_eq_mul, mul_one] using eq

lemma reflect (w : F₂) (hw : ∀ g : completedF₂ →* completedF₂, Continuous g →
    g (j w) = j w → Function.Bijective g) :
    ∀ f : F₂ →* F₂, f w = w → Function.Bijective f := by
  intro f hf
  obtain ⟨g,hg,he⟩ := extendHom completedF₂ ((eta (GrpCat.of F₂)).hom.comp f)
  change ∀ x, g (j x) = j (f x) at he
  obtain ⟨hi,hs⟩ := hw g hg ((he w).trans (congrArg j hf))
  refine ⟨fun x y e => inj (hi (by rw [he, he, e])), onto f ?_⟩
  have eq : j ∘ f = g ∘ j := funext fun x => (he x).symm
  rw [eq]
  exact hs.denseRange.comp (denseRange _) hg

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_473053.main := by
  intro w
  exact ⟨fun h f => OMA_Helpers.forward f w h, OMA_Helpers.reflect w⟩
