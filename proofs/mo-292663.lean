import OMAStatements.S_mo_292663
import Mathlib

open OMA.S_mo_292663 Module
namespace TDProof
noncomputable section
variable {H k V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [IsTDGroup H] [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  (p : SmoothRep H k V) (K : Subgroup H)

lemma finiteOrbit (v : V) {C : Set H} (hc : IsCompact C) :
    ((fun g => p.toFun g v) '' C).Finite := by
  obtain ⟨L, _, ho, hl⟩ := p.smooth v
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun g : H => (Homeomorph.mulLeft g) '' (L : Set H))
    (fun g => (Homeomorph.mulLeft g).isOpenMap _ ho)
    (fun g _ => Set.mem_iUnion.mpr ⟨g, 1, L.one_mem, mul_one g⟩)
  apply (t.finite_toSet.image (fun g => p.toFun g v)).subset
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hg)
  obtain ⟨h, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
  exact ⟨x, h, by change p.toFun x v = p.toFun (x * y) v
                  rw [map_mul, End.mul_apply, hl y hy]⟩

def diff : Submodule k V where
  carrier := {x | ∃ S : Set V, S.Finite ∧ ∀ T : V →ₗ[k] V,
    (∀ v ∈ S, ∀ g ∈ K, T (p.toFun g v) = T v) → T x = 0}
  zero_mem' := ⟨∅, Set.finite_empty, fun T _ => map_zero T⟩
  add_mem' := by
    rintro x y ⟨S, hs, h⟩ ⟨R, hr, j⟩
    refine ⟨S ∪ R, hs.union hr, fun T ht => ?_⟩
    rw [map_add, h T (fun v hv => ht v (.inl hv)), j T (fun v hv => ht v (.inr hv)), add_zero]
  smul_mem' := by
    rintro a x ⟨S, hs, h⟩
    exact ⟨S, hs, fun T ht => by rw [map_smul, h T ht, smul_zero]⟩

lemma delta (v : V) (g : H) (hg : g ∈ K) : p.toFun g v - v ∈ diff p K :=
  ⟨{v}, Set.finite_singleton _, fun T ht => by
    rw [map_sub, ht v rfl g hg, sub_self]⟩

lemma unique (hc : IsCompact (K : Set H)) (x : V)
    (hx : x ∈ fixedSubspace p K) (hd : x ∈ diff p K) : x = 0 := by
  classical
  obtain ⟨S, hs, h⟩ := hd
  let R := ⋃ v ∈ S, (fun g => p.toFun g v) '' (K : Set H)
  have hr : R.Finite := hs.biUnion fun v _ => finiteOrbit p v hc
  letI := hr.fintype
  let F : K → R → V := fun g v => p.toFun g.val v.val
  have hf : (Set.range F).Finite := by
    apply (Set.Finite.pi' (fun v : R => finiteOrbit p v.val hc)).subset
    rintro _ ⟨g, rfl⟩ v
    exact ⟨g.val, g.property, rfl⟩
  let I := Set.range F
  letI : Fintype I := hf.fintype
  letI : Nonempty I := ⟨⟨F 1, 1, rfl⟩⟩
  choose r er using fun i : I => i.property
  let T := ∑ i : I, p.toFun (r i).val
  have ht : T x = 0 := by
    apply h
    intro v hv g hg
    let a : K := ⟨g, hg⟩
    have act (b : K) (w : R) : p.toFun b.val w.val ∈ R := by
      obtain ⟨u, hu⟩ := Set.mem_iUnion.mp w.property
      obtain ⟨hu', y, hy, ey⟩ := Set.mem_iUnion.mp hu
      exact Set.mem_iUnion₂.mpr ⟨u, hu', b.val * y, K.mul_mem b.property hy, by
        dsimp only at ey ⊢
        rw [map_mul, End.mul_apply, ey]⟩
    let shift (b : K) (i : I) : I := ⟨F (r i * b), _, rfl⟩
    have es (b : K) (i : I) (w : R) :
        (shift b i).val w = i.val ⟨_, act b w⟩ := by
      change p.toFun ((r i).val * b.val) w.val = _
      rw [map_mul, End.mul_apply]
      exact congrFun (er i) ⟨_, act b w⟩
    have inj : Function.Injective (shift a) := by
      intro i j e
      apply Subtype.ext
      funext w
      have q := congrArg (fun z : I => z.val ⟨_, act a⁻¹ w⟩) e
      change (shift a i).val _ = (shift a j).val _ at q
      rw [es, es] at q
      have eq : (⟨_, act a ⟨_, act a⁻¹ w⟩⟩ : R) = w := by
        apply Subtype.ext
        change (p.toFun g * p.toFun g⁻¹) w.val = _
        rw [← map_mul, mul_inv_cancel, map_one, End.one_apply]
      rwa [eq] at q
    dsimp [T]
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    apply Fintype.sum_bijective (shift a) ⟨inj, Finite.surjective_of_injective inj⟩
    intro i
    have m : v ∈ R := Set.mem_iUnion₂.mpr ⟨v, hv, 1, K.one_mem, by simp⟩
    refine Eq.trans ?_ (congrFun (er (shift a i)) ⟨v, m⟩).symm
    · change p.toFun (r i).val (p.toFun g v) = p.toFun ((r i).val * g) v
      rw [map_mul, End.mul_apply]
  change (∑ i : I, p.toFun (r i).val) x = 0 at ht
  rw [LinearMap.sum_apply] at ht
  simp only [hx _ (r _).property, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k] at ht
  exact (smul_eq_zero.mp ht).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

lemma avg (hc : IsCompact (K : Set H)) (v : V) :
    ∃ w : fixedSubspace p K, w.val - v ∈ diff p K ∧
      ∀ (W : Submodule k V), (∀ g ∈ K, p.toFun g v ∈ W) → w.val ∈ W := by
  classical
  let S := (fun g => p.toFun g v) '' (K : Set H)
  letI : Fintype S := (finiteOrbit p v hc).fintype
  letI : Nonempty S := ⟨⟨v, 1, K.one_mem, by simp⟩⟩
  let n : k := Fintype.card S
  have hn : n ≠ 0 := by unfold n; exact_mod_cast Fintype.card_ne_zero
  let w := n⁻¹ • ∑ i : S, i.val
  have fix : w ∈ fixedSubspace p K := by
    intro g hg
    unfold w
    rw [map_smul, map_sum]
    congr 1
    have act (i : S) : p.toFun g i.val ∈ S := by
      obtain ⟨a, ha, e⟩ := i.property
      exact ⟨g*a, K.mul_mem hg ha, by simp only [map_mul, End.mul_apply] at *; rw [e]⟩
    let f : S → S := fun i => ⟨_, act i⟩
    have inj : Function.Injective f := by
      intro i j e
      have q := congrArg (fun x : S => p.toFun g⁻¹ x.val) e
      change (p.toFun g⁻¹ * p.toFun g) i.val = (p.toFun g⁻¹ * p.toFun g) j.val at q
      rw [← map_mul, inv_mul_cancel, map_one] at q
      exact Subtype.ext q
    exact Fintype.sum_bijective f ⟨inj, Finite.surjective_of_injective inj⟩ _ _ (fun _ => rfl)
  refine ⟨⟨w, fix⟩, ?_, fun W h => W.smul_mem _ (W.sum_mem fun i _ => ?_)⟩
  · have m : n⁻¹ • ∑ i : S, (i.val - v) ∈ diff p K := by
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      rintro ⟨_, g, hg, rfl⟩ _
      exact delta p K v g hg
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, smul_sub, inv_smul_smul₀ hn] at m
    exact m
  · obtain ⟨g, hg, e⟩ := i.property
    rw [← e]
    exact h g hg

lemma proj (hc : IsCompact (K : Set H)) :
    ∃ P : V →ₗ[k] fixedSubspace p K,
      (∀ v : fixedSubspace p K, P v.val = v) ∧
      (∀ g ∈ K, ∀ v, P (p.toFun g v) = P v) ∧
      ∀ v (W : Submodule k V), (∀ g ∈ K, p.toFun g v ∈ W) → (P v).val ∈ W := by
  choose f h using avg p K hc
  have eq (x y : fixedSubspace p K) (m : x.val - y.val ∈ diff p K) : x = y :=
    Subtype.ext (sub_eq_zero.mp (unique p K hc _ (x-y).property m))
  let P : V →ₗ[k] fixedSubspace p K := {
    toFun := f
    map_add' := by
      intro x y
      apply eq
      have m := (diff p K).sub_mem (h (x+y)).1 ((diff p K).add_mem (h x).1 (h y).1)
      simp only [Submodule.coe_add]
      convert m using 1
      abel
    map_smul' := by
      intro a x
      apply eq
      have m := (diff p K).sub_mem (h (a • x)).1 ((diff p K).smul_mem a (h x).1)
      rw [smul_sub] at m
      simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
      convert m using 1
      abel }
  refine ⟨P, fun v => eq _ _ (h v.val).1, ?_, fun v => (h v).2⟩
  intro g hg v
  apply eq
  have m := (diff p K).sub_mem ((diff p K).add_mem (h (p.toFun g v)).1
    (delta p K v g hg)) (h v).1
  rw [sub_add_sub_cancel, sub_sub_sub_cancel_right] at m
  exact m

lemma vanish (L : Dual k V) (hl : ∀ g ∈ K, ∀ v, L (p.toFun g v) = L v)
    (x : V) (hx : x ∈ diff p K) : L x = 0 := by
  obtain ⟨S, _, h⟩ := hx
  have e := h (L.smulRight x) (fun v _ g hg => by simp [hl g hg])
  exact (smul_eq_zero.mp (show L x • x = 0 from e)).elim id (fun z => by rw [z, map_zero])

abbrev D := fixedSubspace (smoothDualRep p) K

def res : D p K →ₗ[k] Dual k (fixedSubspace p K) where
  toFun l := l.val.val.comp (fixedSubspace p K).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma injRes (hc : IsCompact (K : Set H)) : Function.Injective (res p K) := by
  intro l t h
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  obtain ⟨w, hw, _⟩ := avg p K hc v
  have aux (f : D p K) : f.val.val v = res p K f w := by
    have hi : ∀ g ∈ K, ∀ x, f.val.val (p.toFun g x) = f.val.val x := by
      intro g hg x
      have e := congrArg (fun z : SmoothDual p => z.val x) (f.property g⁻¹ (K.inv_mem hg))
      change f.val.val (p.toFun (g⁻¹)⁻¹ x) = _ at e
      rwa [inv_inv] at e
    have e := vanish p K _ hi _ hw
    rw [map_sub] at e
    exact (sub_eq_zero.mp e).symm
  exact (aux l).trans ((LinearMap.congr_fun h w).trans (aux t).symm)

lemma extend (ho : IsOpen (K : Set H)) (hc : IsCompact (K : Set H))
    (P : V →ₗ[k] fixedSubspace p K) (hi : ∀ g ∈ K, ∀ v, P (p.toFun g v) = P v)
    (l : Dual k (fixedSubspace p K)) : ∃ f : D p K, f.val.val = l.comp P := by
  have e : ∀ g ∈ K, contragredientAction p g (l.comp P) = l.comp P := by
    intro g hg
    ext x
    exact congrArg l (hi g⁻¹ (K.inv_mem hg) x)
  exact ⟨⟨⟨_, K, hc, ho, e⟩, fun g hg => Subtype.ext (e g hg)⟩, rfl⟩

lemma duality (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H)) :
    Nonempty (D p K ≃ₗ[k] Dual k (fixedSubspace p K)) := by
  refine ⟨LinearEquiv.ofBijective (res p K) ⟨injRes p K hc, ?_⟩⟩
  intro l
  obtain ⟨P, hp, hi, _⟩ := proj p K hc
  obtain ⟨f, hf⟩ := extend p K ho hc P hi l
  refine ⟨f, LinearMap.ext fun v => ?_⟩
  change f.val.val v.val = l v
  rw [hf, LinearMap.comp_apply, hp]

lemma irreducible (ir : IsIrreducible p) (ad : IsAdmissible p) :
    IsIrreducible (smoothDualRep p) := by
  constructor
  · letI := ir.1
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨L, hc, ho, h⟩ := p.smooth v
    let x : fixedSubspace p L := ⟨v, h⟩
    obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one k (show x ≠ 0 from fun e => hv (congrArg Subtype.val e))
    obtain ⟨e⟩ := duality p L hc ho
    obtain ⟨f, rfl⟩ := e.surjective l
    refine ⟨f.val, 0, fun he => ?_⟩
    have z : f = 0 := Subtype.ext he
    simp [z] at hl
  intro W hw
  let A := (W.map (SmoothDual p).subtype).dualCoannihilator
  have ha (v : V) : v ∈ A ↔ ∀ f ∈ W, f.val v = 0 := by
    unfold A
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · exact fun h f hf => h _ ⟨f, hf, rfl⟩
    · rintro h _ ⟨f, hf, rfl⟩
      exact h f hf
  have stable : ∀ g : H, ∀ v ∈ A, p.toFun g v ∈ A := by
    intro g v hv
    apply (ha _).mpr
    intro f hf
    have e := (ha v).mp hv _ (hw g⁻¹ f hf)
    change f.val (p.toFun (g⁻¹)⁻¹ v) = 0 at e
    rwa [inv_inv] at e
  rcases ir.2 A stable with bot | top
  · right
    apply top_unique
    intro l _
    obtain ⟨L, hc, ho, hl⟩ := (smoothDualRep p).smooth l
    let U := W.comap (D p L).subtype
    let B := U.map (res p L)
    letI := ad L hc ho
    have bz : B.dualCoannihilator = ⊥ := by
      apply bot_unique
      intro x hx
      rw [Submodule.mem_dualCoannihilator] at hx
      have m : x.val ∈ A := by
        apply (ha _).mpr
        intro f hf
        obtain ⟨w, hd, hm⟩ := avg (smoothDualRep p) L hc f
        have mw := hm W (fun g _ => hw g f hf)
        have z : w.val.val x.val = 0 := hx _ ⟨w, mw, rfl⟩
        have e := vanish (smoothDualRep p) L
          ((Dual.eval k V x.val).comp (SmoothDual p).subtype)
          (fun g hg t => congrArg t.val (x.property g⁻¹ (L.inv_mem hg))) _ hd
        change w.val.val x.val - f.val x.val = 0 at e
        exact (sub_eq_zero.mp e).symm.trans z
      rw [bot, Submodule.mem_bot] at m
      rw [Submodule.mem_bot]
      exact Subtype.ext m
    letI : Module.Finite k (Dual k (fixedSubspace p L)) := by infer_instance
    letI : Module.Finite k B := Module.Finite.of_injective B.subtype B.subtype_injective
    have bt : B = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := B), bz, Submodule.dualAnnihilator_bot]
    let y : D p L := ⟨l, hl⟩
    obtain ⟨t, ht, et⟩ := show res p L y ∈ B by rw [bt]; trivial
    exact (show y ∈ U from (injRes p L hc et) ▸ ht)
  · left
    apply bot_unique
    intro f hf
    rw [Submodule.mem_bot]
    exact Subtype.ext (LinearMap.ext fun x => (ha x).mp (by rw [top]; trivial) f hf)

lemma cyclic (ir : IsIrreducible p) (v : V) (hv : v ≠ 0) (W : Submodule k V)
    (h : ∀ g : H, p.toFun g v ∈ W) : W = ⊤ := by
  let U := ⨅ g : H, W.comap (p.toFun g)
  have m (x : V) : x ∈ U ↔ ∀ g, p.toFun g x ∈ W := by
    simp [U]
  have s : ∀ g : H, ∀ x ∈ U, p.toFun g x ∈ U := by
    intro g x hx
    apply (m _).mpr
    intro a
    simpa only [map_mul, End.mul_apply] using (m x).mp hx (a*g)
  rcases ir.2 U s with z | t
  · have e := (m v).mpr h
    rw [z, Submodule.mem_bot] at e
    contradiction
  apply top_unique
  intro x _
  simpa using (m x).mp (by rw [t]; trivial) 1

abbrev Good (f : H → k) := HasCompactSupportModCenter f

def compactSpace {X : Type} [AddCommGroup X] [Module k X]
    (F : H → X →ₗ[k] k) : Submodule k X where
  carrier := {x | Good (fun g => F g x)}
  zero_mem' := ⟨∅, isCompact_empty, fun g h => (h (map_zero _)).elim⟩
  add_mem' := by
    rintro x y ⟨C, hc, h⟩ ⟨D', hd, j⟩
    refine ⟨C ∪ D', hc.union hd, fun g hg => ?_⟩
    simp only [map_add] at hg
    by_cases e : F g x = 0
    · obtain ⟨z, hz, c, h' , r⟩ := j g (by simpa [e] using hg)
      exact ⟨z, hz, c, .inr h', r⟩
    · obtain ⟨z, hz, c, h', r⟩ := h g e
      exact ⟨z, hz, c, .inl h', r⟩
  smul_mem' := by
    rintro a x ⟨C, hc, h⟩
    exact ⟨C, hc, fun g hg => h g fun e => hg (by dsimp only at e ⊢; rw [map_smul, e, smul_zero])⟩

lemma spread (ir : IsIrreducible p) (v : V) (hv : v ≠ 0) (l : SmoothDual p)
    (h : Good (matrixCoeff p v l)) (x : V) : Good (matrixCoeff p x l) := by
  let W := compactSpace (fun g => l.val.comp (p.toFun g))
  suffices W = ⊤ from show x ∈ W by rw [this]; trivial
  apply cyclic p ir v hv
  obtain ⟨C, hc, h⟩ := h
  intro a
  refine ⟨(fun c => c * a⁻¹) '' C, hc.image (continuous_id.mul continuous_const), fun g hg => ?_⟩
  obtain ⟨z, hz, c, m, e⟩ := h (g*a) (by
    unfold matrixCoeff
    rw [map_mul, End.mul_apply]
    exact hg)
  exact ⟨z, hz, _, ⟨c, m, rfl⟩, by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩

lemma allGood (ir : IsIrreducible p) (ad : IsAdmissible p)
    (v : V) (l : SmoothDual p) (nz : ∃ g, matrixCoeff p v l g ≠ 0)
    (h : Good (matrixCoeff p v l)) (x : V) (f : SmoothDual p) :
    Good (matrixCoeff p x f) := by
  obtain ⟨b, hb⟩ := nz
  have hv : v ≠ 0 := by rintro rfl; simp [matrixCoeff] at hb
  have hl : l ≠ 0 := by rintro rfl; simp [matrixCoeff] at hb
  let W := compactSpace (X := SmoothDual p) (fun g => (Dual.eval k V (p.toFun g x)).comp (SmoothDual p).subtype)
  suffices W = ⊤ from show f ∈ W by rw [this]; trivial
  apply cyclic _ (irreducible p ir ad) l hl
  obtain ⟨C, hc, j⟩ := spread p ir v hv l h x
  intro a
  refine ⟨(fun c => a * c) '' C, hc.image (continuous_const.mul continuous_id), fun g hg => ?_⟩
  obtain ⟨z, hz, c, m, e⟩ := j (a⁻¹*g) (by
    unfold matrixCoeff
    rw [map_mul, End.mul_apply]
    exact hg)
  refine ⟨z, hz, _, ⟨c, m, rfl⟩, ?_⟩
  rw [← mul_assoc, ← (Subgroup.mem_center_iff.mp hz a), mul_assoc, ← e, mul_inv_cancel_left]

lemma admissible (ir : IsIrreducible p)
    (ω : Subgroup.center H →* kˣ) (hw : HasCentralCharacter p ω)
    (v : V) (hv : v ≠ 0) (h : ∀ l, Good (matrixCoeff p v l)) :
    IsAdmissible p := by
  intro L hc ho
  obtain ⟨P, hp, hi, _⟩ := proj p L hc
  let S := Set.range fun g => P (p.toFun g v)
  have st : Submodule.span k S = ⊤ := by
    have e := cyclic p ir v hv ((Submodule.span k S).comap P)
      (fun g => Submodule.subset_span (show P (p.toFun g v) ∈ S from ⟨g, rfl⟩))
    apply top_unique
    intro x _
    have m : x.val ∈ (Submodule.span k S).comap P := by rw [e]; trivial
    rwa [Submodule.mem_comap, hp] at m
  obtain ⟨B, bs, be, bi⟩ := exists_linearIndependent k S
  have bt : Submodule.span k B = ⊤ := be.trans st
  let b := Basis.mk bi (by rw [Subtype.range_coe, bt])
  let l : Dual k (fixedSubspace p L) := b.constr k (fun _ => (1 : k))
  obtain ⟨f, ef⟩ := extend p L ho hc P hi l
  obtain ⟨C, hC, j⟩ := h f.val
  let R := P '' ((fun g => p.toFun g v) '' C)
  have rt : Submodule.span k R = ⊤ := by
    apply top_unique
    rw [← bt]
    · apply Submodule.span_le.mpr
      intro x hx
      have ex : l x = 1 := by
        have q := b.constr_basis k (fun _ => (1 : k)) (⟨x, hx⟩ : B)
        simpa [b, l, Basis.mk_apply] using q
      obtain ⟨g, rfl⟩ := bs hx
      obtain ⟨z, hz, c, mc, eg⟩ := j g (by
        unfold matrixCoeff
        rw [ef, LinearMap.comp_apply, ex]
        exact one_ne_zero)
      change P (p.toFun g v) ∈ Submodule.span k R
      rw [eg, map_mul, End.mul_apply, hw ⟨z, hz⟩, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, mc, rfl⟩, rfl⟩)
  exact ⟨Submodule.fg_def.mpr ⟨R, (finiteOrbit p v hC).image P, rt⟩⟩

end
end TDProof

theorem OMA.solution : type_of% @OMA.S_mo_292663.main := by
  intro H _ _ _ _ k _ _ V _ _ p
  refine ⟨TDProof.duality p, TDProof.irreducible p, ?_, ?_⟩
  · rintro ir ad ⟨v, l, nz, h⟩
    exact TDProof.allGood p ir ad v l nz h
  · rintro ir ⟨ω, hw⟩ ⟨v, hv, h⟩
    exact ⟨TDProof.admissible p ir ω hw v hv h, fun x l => TDProof.spread p ir v hv l (h l) x⟩
