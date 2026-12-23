import OMAStatements.S_mo_119681

namespace OMA.Centralizers

open OMA.S_mo_119681

variable {p : ℕ} [Fact p.Prime]

private abbrev C (p : ℕ) := Multiplicative (ZMod p)

private def shift (Q : Type) [Group Q] (A : Type) [Group A] : Q →* MulAut (Q → A) where
  toFun q :=
    { toFun := fun f x => f (x*q)
      invFun := fun f x => f (x*q⁻¹)
      left_inv := fun f => by ext x; simp [mul_assoc]
      right_inv := fun f => by ext x; simp [mul_assoc]
      map_mul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' := by intro q r; ext f x; simp [mul_assoc]

private abbrev ExtG (p : ℕ) (Q : Type) [Group Q] := SemidirectProduct (Q → C p) Q (shift Q (C p))

private def sectionAt {Q : Type} [Group Q] (b : Q → C p) : Q →* ExtG p Q where
  toFun q := ⟨fun x => b x / b (x*q), q⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext x; simp
    · rfl
  map_mul' := by
    intro g h
    apply SemidirectProduct.ext
    · funext x
      change b x / b (x*(g*h)) = b x / b (x*g) * (b (x*g) / b ((x*g)*h))
      rw [mul_assoc]
      simp [div_eq_mul_inv,mul_assoc]
    · rfl

private noncomputable def normFn {Q : Type} [Group Q] [Finite Q] (H : Subgroup Q) :
    (Q → C p) →* (Q → C p) := by
  classical
  letI := Fintype.ofFinite H
  exact
    { toFun := fun f x => ∏ h : H, f (h.val*x)
      map_one' := by ext; simp
      map_mul' := by intro f g; ext; simp [Finset.prod_mul_distrib] }

private noncomputable def normHom {Q : Type} [Group Q] [Finite Q] (H : Subgroup Q) :
    ExtG p Q →* ExtG p Q :=
  SemidirectProduct.map (normFn H) (MonoidHom.id Q) (by
    intro q
    ext f x
    classical
    simp [normFn,shift,mul_assoc])

private theorem normSection {Q : Type} [Group Q] [Finite Q] (H : Subgroup Q)
    (b : Q → C p) (q : Q) :
    normHom H (sectionAt b q) = sectionAt (normFn H b) q := by
  classical
  apply SemidirectProduct.ext
  · funext x
    simp [normHom,sectionAt,normFn,Finset.prod_div_distrib,mul_assoc]
  · rfl

private noncomputable def delta {Q : Type} [Group Q] : Q → C p := by
  classical
  exact fun x => if x=1 then Multiplicative.ofAdd 1 else 1

private theorem normDelta {Q : Type} [Group Q] [Finite Q] (H : Subgroup Q) [DecidablePred (· ∈ H)] (x : Q) :
    normFn H (delta (p := p)) x = if x ∈ H then Multiplicative.ofAdd 1 else 1 := by
  classical
  letI := Fintype.ofFinite H
  change (∏ h : H, delta ((h:Q)*x)) = _
  by_cases hx : x ∈ H
  · rw [if_pos hx]
    let h : H := ⟨x⁻¹,H.inv_mem hx⟩
    rw [Finset.prod_eq_single h]
    · simp [h,delta]
    · intro y _ hy
      have different : (y:Q)*x ≠ 1 := by
        intro eq
        apply hy
        exact Subtype.ext (eq_inv_of_mul_eq_one_left eq)
      simp [delta,different]
    · simp
  · rw [if_neg hx]
    apply Finset.prod_eq_one
    intro y _
    have different : (y:Q)*x ≠ 1 := fun eq =>
      hx ((eq_inv_of_mul_eq_one_right eq) ▸ H.inv_mem y.property)
    simp [delta,different]

private theorem sameSection {Q : Type} [Group Q] [Finite Q] (H : Subgroup Q)
    {q : Q} (hq : q ∈ H) :
    sectionAt (normFn H (delta (p := p))) q = sectionAt 1 q := by
  classical
  apply SemidirectProduct.ext
  · funext x
    simp [sectionAt,normDelta,H.mul_mem_cancel_right hq]
  · rfl

omit [Fact p.Prime] in
private theorem finitePP (Q : ProfiniteGrp.{0}) [Finite Q] (hp : IsPGroup p Q) : ProP p Q :=
  fun _ _ ne => ⟨Q,inferInstance,hp,ContinuousMonoidHom.id _,ne⟩

private theorem extP {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q) : IsPGroup p (ExtG p Q) := by
  obtain ⟨k,hk⟩ := hQ.exists_card_eq
  apply IsPGroup.of_card (n := Nat.card Q+k)
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod,Nat.card_fun,pow_add,hk]
  have ac : Nat.card (C p) = p := by change Nat.card (ZMod p) = p; simp
  simp [ac]

private theorem productP {Q R : Type} [Group Q] [Group R] [Finite Q] [Finite R]
    (hq : IsPGroup p Q) (hr : IsPGroup p R) : IsPGroup p (Q × R) := by
  obtain ⟨a,ha⟩ := hq.exists_card_eq
  obtain ⟨b,hb⟩ := hr.exists_card_eq
  exact IsPGroup.of_card (n := a+b) (by rw [Nat.card_prod,ha,hb,pow_add])

private theorem fixedProduct {T : Type} [Group T] [Fintype T] (hpT : IsPGroup p T)
    (f : T → C p) (a : T) (hne : a ≠ 1) (fixed : ∀ x, f (x*a) = f x) :
    ∏ x, f x = 1 := by
  classical
  let K := Subgroup.zpowers a
  let R := Set.range (Quotient.out : T ⧸ K → T)
  let e : R × K ≃ T := Equiv.ofBijective (fun x => (x.1:T)*(x.2:T))
    (Subgroup.isComplement_range_left (H := K) Quotient.out_eq')
  have inv (y : K) (x : T) : f (x*y.val) = f x := by
    obtain ⟨d,hd⟩ := mem_powers_iff_mem_zpowers.mpr y.property
    rw [← hd]
    clear hd
    induction d with
    | zero => simp
    | succ d ih => simpa [pow_succ,← mul_assoc,fixed] using ih
  have ⟨k,hk⟩ := hpT.exists_orderOf_eq_pow a
  have kp : k ≠ 0 := by
    rintro rfl
    exact hne (orderOf_eq_one_iff.mp (by simpa using hk))
  have card : Fintype.card K = p^k := by rw [← Nat.card_eq_fintype_card]; exact (Nat.card_zpowers a).trans hk
  have killed (v : C p) : v^Fintype.card K = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,nsmul_eq_mul,card,Nat.cast_pow,ZMod.natCast_self,zero_pow kp]
    simp
  calc
    ∏ x, f x = ∏ y : R × K, f (e y) := (e.prod_comp f).symm
    _ = ∏ x : R, ∏ y : K, f ((x:T)*(y:T)) := Fintype.prod_prod_type _
    _ = 1 := by simp [inv,killed]

private theorem normFixed {Q : Type} [Group Q] [Finite Q] (H : Subgroup Q) (hpQ : IsPGroup p Q)
    (w : ExtG p Q) {a : Q} (ha : a ∈ H) (hne : a ≠ 1) (hc : Commute w (sectionAt 1 a)) :
    normFn H w.left 1 = 1 := by
  classical
  letI := Fintype.ofFinite H
  have fixed (x : Q) := congrArg (fun z : ExtG p Q => z.left x) hc.eq
  have eq (x : Q) : w.left (x*a) = w.left x := by
    have h := (fixed x).symm
    change (1 / 1 : C p) * w.left (x*a) = w.left x * (1 / 1) at h
    simpa using h
  simpa [normFn] using fixedProduct (hpQ.to_subgroup H) (fun h : H => w.left h.val)
    (⟨a,ha⟩: H) (fun h => hne (congrArg Subtype.val h)) (fun x => eq x.val)

private def discHom {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace Y] (f : X →* Y) : X →ₜ* Y := ⟨f,continuous_of_discreteTopology⟩

variable {n : ℕ} {F : Fin n → ProfiniteGrp.{0}} {G : ProfiniteGrp.{0}} {ι : ∀ j, F j →ₜ* G}

private theorem finiteImage (hc : Coproduct p F G ι) {Q : Type} [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q] [IsTopologicalGroup Q]
    (hpQ : IsPGroup p Q) (q : G →ₜ* Q) (j : Fin n) (a : F j) (ha : q (ι j a) ≠ 1)
    (z : G) (hz : Commute z (ι j a)) : q z ∈ (q.comp (ι j)).toMonoidHom.range := by
  classical
  let H := (q.comp (ι j)).toMonoidHom.range
  let W := ExtG p Q
  letI : Finite W := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  letI : TopologicalSpace W := ⊥
  letI : DiscreteTopology W := ⟨rfl⟩
  let Y := ProfiniteGrp.of W
  have hY : ProP p Y := finitePP Y (extP hpQ)
  let qj := fun i => q.comp (ι i)
  let s0 : Q →ₜ* W := discHom (sectionAt 1)
  let s1 : Q →ₜ* W := discHom (sectionAt delta)
  let sN : Q →ₜ* W := discHom (sectionAt (normFn H delta))
  let N : W →ₜ* W := discHom (normHom H)
  let fam := fun i => (if i=j then s0 else s1).comp (qj i)
  obtain ⟨w,hw⟩ := (hc Y hY).surjective fam
  have atFactor (i : Fin n) (x : F i) : w (ι i x) = (if i=j then s0 else s1) (q (ι i x)) :=
    DFunLike.congr_fun (congrFun hw i) x
  have push : N.comp w = sN.comp q := by
    apply (hc Y hY).injective
    funext i
    apply ContinuousMonoidHom.ext
    intro x
    change normHom H (w (ι i x)) = sectionAt (normFn H delta) (q (ι i x))
    rw [atFactor]
    by_cases h : i=j
    · subst i
      rw [if_pos rfl]
      change normHom H (sectionAt 1 _) = _
      rw [normSection,map_one,sameSection H (show q (ι j x) ∈ H from ⟨x,rfl⟩)]
    · rw [if_neg h]
      exact normSection H _ _
  have comm : Commute (w z) (sectionAt 1 (q (ι j a))) := by
    have eq := hz.map w.toMonoidHom
    change Commute (w z) (w (ι j a)) at eq
    rw [atFactor,if_pos rfl] at eq
    exact eq
  have one := normFixed H hpQ (w z) (show q (ι j a) ∈ H from ⟨a,rfl⟩) ha comm
  have val := congrArg (fun t : W => t.left 1) (DFunLike.congr_fun push z)
  change normFn H (w z).left 1 = normFn H delta 1 / normFn H delta (1*(q z)) at val
  rw [one,one_mul,normDelta,normDelta,if_pos H.one_mem] at val
  by_contra hx
  change q z ∉ H at hx
  rw [if_neg hx,div_one] at val
  exact one_ne_zero (α := ZMod p) (congrArg Multiplicative.toAdd val.symm)

private theorem centralizer (hF : ∀ i, ProP p (F i)) (hG : ProP p G) (cop : Coproduct p F G ι)
    (j : Fin n) (a : F j) (ha : a ≠ 1) (z : G) :
    Commute z (ι j a) ↔ ∃ b : F j, ι j b = z ∧ Commute b a := by
  classical
  let fam : ∀ i, F i →ₜ* F j := fun i => if e : i=j then by subst i; exact ContinuousMonoidHom.id _ else 1
  obtain ⟨r,hr⟩ := (cop (F j) (hF j)).surjective fam
  have re (b : F j) : r (ι j b) = b := by
    have h := DFunLike.congr_fun (congrFun hr j) b
    simpa [fam] using h
  constructor
  · intro hz
    refine ⟨r z,?_,?_⟩
    · by_contra ne
      obtain ⟨Q,hfin,hQ,f,hf⟩ := hG _ _ ne
      have nonid : ι j a ≠ 1 := by
        intro eq
        exact ha (by simpa [re] using congrArg r eq)
      obtain ⟨P,pfin,hP,g,hg⟩ := hG _ _ nonid
      let q := (f.prod (f.comp ((ι j).comp r))).prod g
      have neq : q (ι j a) ≠ 1 := fun eq => hg ((show g (ι j a) = 1 from congrArg Prod.snd eq).trans (map_one g).symm)
      obtain ⟨b,hb⟩ := finiteImage cop (productP (productP hQ hQ) hP) q j a neq z hz
      have h1 := congrArg (fun y : (Q × Q) × P => y.1.1) hb
      have h2 := congrArg (fun y : (Q × Q) × P => y.1.2) hb
      change f (ι j b) = f z at h1
      change f (ι j (r (ι j b))) = f (ι j (r z)) at h2
      rw [re] at h2
      exact hf (h2.symm.trans h1)
    · have h := hz.map r.toMonoidHom
      change Commute (r z) (r (ι j a)) at h
      rwa [re] at h
  · rintro ⟨b,rfl,h⟩
    exact h.map (ι j).toMonoidHom

end OMA.Centralizers

theorem OMA.solution : type_of% @OMA.S_mo_119681.main := by
  intro p _ n F G ι hF hG cop j a ha z
  exact OMA.Centralizers.centralizer hF hG cop j a ha z

