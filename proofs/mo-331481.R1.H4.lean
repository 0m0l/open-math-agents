import OMAReductions.R_mo_331481_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
The image D of multiplication by p^N has exactly p^(rn) points killed by p^n.
Its first layer has a basis of r characters into the rational circle. Extend
these characters to D by divisibility, then count again at each finite layer.
-/

open OMA.S_mo_331481

namespace PrimaryCorank

noncomputable section

variable {A : Type*} [AddCommGroup A] {p n r : ℕ}

private abbrev layer (A : Type*) [AddCommGroup A] (p n : ℕ) :=
  AddSubgroup.torsionBy A ((p : ℤ)^n)

private lemma mem_layer {x : A} :
    x ∈ layer A p n ↔ (p^n : ℕ) • x = 0 := by
  change (p:ℤ)^n • x = 0 ↔ _
  rw [← Nat.cast_pow, natCast_zsmul]

private lemma layer_mono (A : Type*) [AddCommGroup A] (p : ℕ) :
    Monotone (layer A p) := by
  intro a b hab x hx
  rw [mem_layer] at hx ⊢
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, pow_add, mul_smul, hx, smul_zero]

private lemma mem_primary {x : A} :
    x ∈ primaryPart A p ↔ ∃ n : ℕ, (p^n : ℕ) • x = 0 := by
  rw [primaryPart, AddSubgroup.mem_iSup_of_directed (layer_mono A p).directed_le]
  simp only [mem_layer]

-- Passing to the primary part does not change any finite layer.
private lemma primary_card (A : Type*) [AddCommGroup A] (p n : ℕ) :
    Nat.card (layer (primaryPart A p) p n) = Nat.card (layer A p n) := by
  let e : layer (primaryPart A p) p n ≃ layer A p n :=
    { toFun := fun x => ⟨x.val.val, mem_layer.mpr (by
        have hx := mem_layer.mp x.property
        exact congrArg (primaryPart A p).subtype hx)⟩
      invFun := fun x => ⟨⟨x.val, mem_primary.mpr ⟨n,mem_layer.mp x.property⟩⟩,
        mem_layer.mpr (by
          apply Subtype.ext
          change (p^n : ℕ) • (x.val : A) = 0
          exact mem_layer.mp x.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

private def scale (A : Type*) [AddCommGroup A] (k : ℕ) : A →+ A :=
  { toFun := (k • ·)
    map_zero' := smul_zero _
    map_add' := fun x y => smul_add _ x y }


-- Count a layer of the image by choosing one preimage of each point.
private lemma image_card (A : Type*) [AddCommGroup A] (p n N : ℕ) :
    Nat.card (layer A p (n+N)) =
      Nat.card (layer (scale A (p^N)).range p n) * Nat.card (layer A p N) := by
  let f := scale A (p^N)
  let D := f.range
  have lift : ∀ y : layer D p n, ∃ x : A, (p^N : ℕ) • x = y.val.val :=
    fun y => y.val.property
  choose s hs using lift
  let g : layer D p n × layer A p N → layer A p (n+N) :=
    fun z => ⟨s z.1 + z.2.val, mem_layer.mpr (by
      rw [pow_add, mul_smul, smul_add, hs, mem_layer.mp z.2.property, add_zero]
      have hr := mem_layer.mp z.1.property
      exact congrArg D.subtype hr)⟩
  have hg (z : layer D p n × layer A p N) :
      (p^N : ℕ) • (g z).val = z.1.val.val := by
    change (p^N : ℕ) • (s z.1 + z.2.val) = _
    rw [smul_add, hs, mem_layer.mp z.2.property, add_zero]
  have hbij : Function.Bijective g := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      have hac : a = c := by
        apply Subtype.ext
        apply Subtype.ext
        exact (hg (a,b)).symm.trans ((congrArg (fun z => (p^N : ℕ) • z.val) h).trans (hg (c,d)))
      subst c
      have he : s a + b.val = s a + d.val := congrArg Subtype.val h
      exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
    · intro x
      let y : layer D p n := ⟨⟨f x.val, ⟨x.val,rfl⟩⟩, mem_layer.mpr (by
        apply Subtype.ext
        change (p^n : ℕ) • ((p^N : ℕ) • x.val) = 0
        rw [← mul_smul, ← pow_add]
        exact mem_layer.mp x.property)⟩
      refine ⟨(y,⟨x.val - s y, mem_layer.mpr ?_⟩),?_⟩
      · rw [smul_sub, hs]
        exact sub_self _
      · apply Subtype.ext
        exact add_sub_cancel _ _
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective g hbij).symm

private lemma image_layers {N : ℕ}
    (growth : ∀ m ≥ N, 0 < Nat.card (layer A p m) ∧
      Nat.card (layer A p (m+1)) = p^r * Nat.card (layer A p m)) :
    ∀ m : ℕ, Nat.card (layer (scale A (p^N)).range p m) = (p^r)^m := by
  intro m
  have h : Nat.card (layer A p (m+N)) = (p^r)^m * Nat.card (layer A p N) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add, growth (m+N) (by omega) |>.2, ih, pow_succ']
      exact (Nat.mul_assoc _ _ _).symm
  rw [image_card A p m N] at h
  exact Nat.eq_of_mul_eq_mul_right (growth N le_rfl).1 h

-- Exact growth also gives division inside D. The image of multiplication
-- by p^k has as many elements at every level as D itself.
private lemma image_surj (hp : p.Prime)
    (tors : ∀ x : A, ∃ n : ℕ, (p^n : ℕ) • x = 0)
    (size : ∀ m : ℕ, Nat.card (layer A p m) = (p^r)^m) (k : ℕ) (x : A) :
    ∃ y : A, (p^k : ℕ) • y = x := by
  obtain ⟨m,hm⟩ := tors x
  let f := scale A (p^k)
  let D := f.range
  let inc : layer D p m → layer A p m := fun u =>
    ⟨u.val.val,mem_layer.mpr (congrArg D.subtype (mem_layer.mp u.property))⟩
  have hcard : Nat.card (layer D p m) = Nat.card (layer A p m) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (layer A p k) by
      rw [size]
      exact pow_pos (pow_pos hp.pos r) k)
    rw [← image_card A p m k, size, size, size, pow_add]
  have : Finite (layer A p m) := Nat.finite_of_card_ne_zero (by
    rw [size]
    exact pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))
  have hinj : Function.Injective inc := by
    intro u v h
    have e : (inc u).val = (inc v).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext e)
  obtain ⟨v,hv⟩ := ((Nat.bijective_iff_injective_and_card inc).mpr
    ⟨hinj,hcard⟩).2 ⟨x,mem_layer.mpr hm⟩
  obtain ⟨y,hy⟩ := v.val.property
  exact ⟨y,hy.trans (congrArg Subtype.val hv)⟩

private lemma quotient_finite {N : ℕ} (hfin : 0 < Nat.card (layer A p N))
    (hd : ∀ x : (scale A (p^N)).range, ∃ y : (scale A (p^N)).range, (p^N : ℕ) • y = x) :
    Finite (A ⧸ (scale A (p^N)).range) := by
  let f := scale A (p^N)
  let D := f.range
  have : Finite (layer A p N) := (Nat.card_pos_iff.mp hfin).2
  apply Finite.of_surjective (fun z : layer A p N => QuotientAddGroup.mk' D z.val)
  intro q
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective D q
  obtain ⟨y,hy⟩ := hd ⟨f x,x,rfl⟩
  have he : (p^N : ℕ) • y.val = (p^N : ℕ) • x := congrArg D.subtype hy
  refine ⟨⟨x-y.val,mem_layer.mpr (by rw [smul_sub,he,sub_self])⟩, ?_⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have heq : x-y.val-x = -y.val := by abel
  rw [heq]
  exact D.neg_mem y.property

private abbrev Circle := AddCircle (1:ℚ)
private abbrev RatMod := ℚ ⧸ (Int.castAddHom ℚ).range

private def changeCircle : Circle ≃+ RatMod :=
  QuotientAddGroup.quotientAddEquivOfEq (by
    ext x
    rw [AddSubgroup.mem_zmultiples_iff, AddMonoidHom.mem_range]
    simp [zsmul_eq_mul])

private lemma circle_card (hp : p.Prime) (n : ℕ) :
    Nat.card (layer Circle p n) = p^n := by
  let : Fact (0 < (1:ℚ)) := ⟨by decide⟩
  let m := p^n
  have hm : 0 < m := pow_pos hp.pos _
  let a := ((1 / (m:ℚ) : ℚ) : Circle)
  have ho : addOrderOf a = m := AddCircle.addOrderOf_period_div hm
  have he : layer Circle p n = AddSubgroup.zmultiples a := by
    apply le_antisymm
    · intro x hx
      obtain ⟨i,_,hi⟩ := (AddCircle.nsmul_eq_zero_iff hm).mp (mem_layer.mp hx)
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨(i:ℤ), ?_⟩
      rw [natCast_zsmul]
      unfold a
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      rw [mul_one] at hi
      simpa [div_eq_mul_inv] using hi
    · rw [AddSubgroup.zmultiples_le, mem_layer]
      change m • a = 0
      exact ho ▸ addOrderOf_nsmul_eq_zero a
  rw [he,Nat.card_zmultiples,ho]

-- Two finite elementary abelian groups of the same order have the same rank.

private lemma same_dim (K : Type*) [Field K] (U V : Type*) [AddCommGroup U] [AddCommGroup V]
    [Module K U] [Module K V] [Fintype U] [Fintype V]
    (h : Module.finrank K U = Module.finrank K V) : Nonempty (U ≃+ V) := by
  have hu : Module.Finite K U := ⟨Finset.univ, by simp⟩
  have hv : Module.Finite K V := ⟨Finset.univ, by simp⟩
  exact ⟨(LinearEquiv.ofFinrankEq (R := K) U V h).toAddEquiv⟩

private lemma match_first (hp : p.Prime)
    (size : Nat.card (layer A p 1) = p^r) :
    Nonempty (layer A p 1 ≃+ (Fin r → layer Circle p 1)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (layer A p 1) := AddCommGroup.zmodModule (by
    intro x
    apply Subtype.ext
    change p • x.val = 0
    simpa only [pow_one] using mem_layer.mp x.property)
  let : Module (ZMod p) (layer Circle p 1) := AddCommGroup.zmodModule (by
    intro x
    apply Subtype.ext
    change p • x.val = 0
    simpa only [pow_one] using mem_layer.mp x.property)
  have : Finite (layer A p 1) := Nat.finite_of_card_ne_zero (by
    rw [size]
    exact pow_ne_zero _ hp.ne_zero)
  have : Finite (layer Circle p 1) := Nat.finite_of_card_ne_zero (by
    rw [circle_card hp, pow_one]
    exact hp.ne_zero)
  let := Fintype.ofFinite (layer A p 1)
  let := Fintype.ofFinite (layer Circle p 1)
  have hc : Nat.card (layer A p 1) = Nat.card (Fin r → layer Circle p 1) := by
    rw [size, Nat.card_fun, circle_card hp, pow_one, Nat.card_fin]
  have hd : Module.finrank (ZMod p) (layer A p 1) =
      Module.finrank (ZMod p) (Fin r → layer Circle p 1) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod p) (V := layer A p 1),
      Module.card_eq_pow_finrank (K := ZMod p) (V := Fin r → layer Circle p 1),
      ZMod.card] at hc
    exact Nat.pow_right_injective hp.two_le hc
  exact same_dim (ZMod p) (layer A p 1) (Fin r → layer Circle p 1) hd

private lemma extend (hp : p.Prime)
    (tors : ∀ x : A, ∃ n : ℕ, (p^n : ℕ) • x = 0)
    (size : ∀ m : ℕ, Nat.card (layer A p m) = (p^r)^m) :
    ∃ F : A →+ (Fin r → Circle), Function.Injective F := by
  obtain ⟨e⟩ := match_first hp (r := r) (by simpa using size 1 :
    Nat.card (layer A p 1) = p^r)
  let coord (i : Fin r) : layer A p 1 →+ Circle :=
    { toFun := fun x => (e x i).val
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have ex (i : Fin r) : ∃ f : A →+ Circle, f.comp (layer A p 1).subtype = coord i :=
    (Module.Baer.of_divisible Circle).extension_property_addMonoidHom
      _ (layer A p 1).subtype_injective (coord i)
  choose f hf using ex
  let F : A →+ (Fin r → Circle) := AddMonoidHom.pi f
  have first (x : A) (hx : p • x = 0) (hz : F x = 0) : x = 0 := by
    let y : layer A p 1 := ⟨x,mem_layer.mpr (by simpa only [pow_one] using hx)⟩
    have he : e y = 0 := by
      ext i
      change coord i y = 0
      rw [← hf]
      exact congrFun hz i
    have hy := e.injective (he.trans e.map_zero.symm)
    exact congrArg Subtype.val hy
  have inj (x : A) (hz : F x = 0) : x = 0 := by
    obtain ⟨n,hn⟩ := tors x
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      apply ih
      rw [pow_succ', mul_smul] at hn
      exact first _ hn (by rw [map_nsmul,hz,smul_zero])
  refine ⟨F, fun x y h => ?_⟩
  exact sub_eq_zero.mp (inj (x-y) (by rw [map_sub,h,sub_self]))

-- On each layer the extended map is a bijection by the exact count.
private lemma fills_layer (hp : p.Prime)
    (size : ∀ m : ℕ, Nat.card (layer A p m) = (p^r)^m)
    (F : A →+ (Fin r → Circle)) (hF : Function.Injective F) (m : ℕ)
    (y : Fin r → Circle) (hy : ∀ i, y i ∈ layer Circle p m) :
    ∃ x : A, F x = y := by
  have hmem (x : layer A p m) (i : Fin r) : F x.val i ∈ layer Circle p m := by
    apply mem_layer.mpr
    have h := congrArg F (mem_layer.mp x.property)
    rw [map_nsmul, map_zero] at h
    exact congrFun h i
  let g : layer A p m → Fin r → layer Circle p m :=
    fun x i => ⟨F x.val i,hmem x i⟩
  have hi : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    apply hF
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have : Finite (layer Circle p m) := Nat.finite_of_card_ne_zero (by
    rw [circle_card hp]; exact pow_ne_zero _ hp.ne_zero)
  have hb : Function.Bijective g := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨hi, ?_⟩
    rw [size, Nat.card_fun, circle_card hp, Nat.card_fin, ← pow_mul, ← pow_mul, mul_comm r m]
  obtain ⟨x,hx⟩ := hb.2 (fun i => ⟨y i,hy i⟩)
  exact ⟨x.val,funext fun i => congrArg Subtype.val (congrFun hx i)⟩

private lemma product_iso (hp : p.Prime)
    (tors : ∀ x : A, ∃ n : ℕ, (p^n : ℕ) • x = 0)
    (size : ∀ m : ℕ, Nat.card (layer A p m) = (p^r)^m) :
    Nonempty (A ≃+ (Fin r → PruferGroup p)) := by
  obtain ⟨F,hF⟩ := extend hp tors size
  have lands (x : A) (i : Fin r) : changeCircle (F x i) ∈ primaryPart RatMod p := by
    obtain ⟨n,hn⟩ := tors x
    refine mem_primary.mpr ⟨n, ?_⟩
    rw [← map_nsmul]
    have h := congrArg F hn
    rw [map_nsmul, map_zero] at h
    have hz : (p^n : ℕ) • F x i = 0 := congrFun h i
    rw [hz, map_zero]
  let G : A →+ (Fin r → PruferGroup p) :=
    { toFun := fun x i => ⟨changeCircle (F x i), lands x i⟩
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  refine ⟨AddEquiv.ofBijective G ⟨?_,?_⟩⟩
  · intro a b h
    apply hF
    funext i
    apply changeCircle.injective
    have he : (G a i).val = (G b i).val := congrArg Subtype.val (congrFun h i)
    exact he
  · intro z
    have hz (i : Fin r) : ∃ m, (z i).val ∈ layer RatMod p m := by
      obtain ⟨n,hn⟩ := mem_primary.mp (z i).property
      exact ⟨n,mem_layer.mpr hn⟩
    choose k hk using hz
    obtain ⟨m,hm⟩ := Finite.bddAbove_range k
    let y := fun i => changeCircle.symm (z i).val
    have hy (i : Fin r) : y i ∈ layer Circle p m := by
      have hle : k i ≤ m := hm ⟨i,rfl⟩
      have hi := mem_layer.mp (layer_mono RatMod p hle (hk i))
      apply mem_layer.mpr
      unfold y
      rw [← map_nsmul,hi,map_zero]
    obtain ⟨x,hx⟩ := fills_layer hp size F hF m y hy
    refine ⟨x, ?_⟩
    funext i
    apply Subtype.ext
    change changeCircle (F x i) = (z i).val
    rw [hx]
    exact changeCircle.apply_symm_apply _

private theorem reconstruct (A : Type*) [AddCommGroup A] (p r : ℕ) (hp : p.Prime)
    (hg : ∃ N : ℕ, ∀ n ≥ N, 0 < Nat.card (layer A p n) ∧
      Nat.card (layer A p (n+1)) = p^r * Nat.card (layer A p n)) :
    HasCorank A p r := by
  obtain ⟨N,hN⟩ := hg
  let P := primaryPart A p
  let D := (scale P (p^N)).range
  have hP (n) (hn : N ≤ n) :
      0 < Nat.card (layer P p n) ∧
        Nat.card (layer P p (n+1)) = p^r * Nat.card (layer P p n) := by
    unfold P
    rw [primary_card,primary_card]
    exact hN n hn
  have size : ∀ m : ℕ, Nat.card (layer D p m) = (p^r)^m := image_layers hP
  have tors (x : D) : ∃ n : ℕ, (p^n : ℕ) • x = 0 := by
    obtain ⟨n,hn⟩ := mem_primary.mp x.val.property
    exact ⟨n,Subtype.ext (Subtype.ext hn)⟩
  exact ⟨D,quotient_finite (hP N le_rfl).1 (image_surj hp tors size N),
    product_iso hp tors size⟩

end
end PrimaryCorank

theorem OMA.solution : OMA.R_mo_331481_R1.H4 := by
  intro A _ p r hp h
  exact PrimaryCorank.reconstruct A p r hp h
