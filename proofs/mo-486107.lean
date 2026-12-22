import OMAStatements.S_mo_486107

namespace OMA.MixedLength

open OMA.S_mo_486107
open scoped Classical

variable {k : ℕ}

private abbrev E (r : Fin k → ℕ) := (i : Fin k) → Fin (r i+1) →₀ ℕ
private noncomputable def deg {r : Fin k → ℕ} (x : E r) (i : Fin k) := (x i).toMultiset.card
private abbrev Fib (r : Fin k → ℕ) (u : Fin k → ℕ) := {x : E r // deg x = u}

private theorem degAdd {r : Fin k → ℕ} (a b : E r) : deg (a+b) = deg a + deg b := by
  funext i
  simp [deg]

private noncomputable def symEquiv (r u : Fin k → ℕ) : Fib r u ≃ ((i : Fin k) → Sym (Fin (r i+1)) (u i)) where
  toFun x i := ⟨(x.val i).toMultiset,congrFun x.property i⟩
  invFun y := ⟨fun i => (y i).val.toFinsupp,by funext i; simp [deg,(y i).property]⟩
  left_inv x := by apply Subtype.ext; funext i; simp
  right_inv y := by funext i; apply Subtype.ext; simp

private noncomputable instance fiberFT (r u : Fin k → ℕ) : Fintype (Fib r u) :=
  Fintype.ofEquiv _ (symEquiv r u).symm

private theorem fibCard (r u : Fin k → ℕ) : Nat.card (Fib r u) = ∏ i, (u i+r i).choose (r i) := by
  rw [Nat.card_congr (symEquiv r u),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [show r i+1+u i-1=u i+r i by omega,← Nat.choose_symm_add]

private noncomputable def gate {r : Fin k → ℕ} (b x : E r) : ℚ := if b ≤ x then 1 else 0

private noncomputable def shifted {r : Fin k → ℕ} (b : E r) (u : Fin k → ℕ) (hu : deg b ≤ u) :
    {x : Fib r u // b ≤ x.val} ≃ Fib r (u-deg b) where
  toFun x := ⟨x.val.val-b,by
    have h := degAdd (x.val.val-b) b
    rw [tsub_add_cancel_of_le x.property,x.val.property] at h
    funext i
    have := congrFun h i
    change u i = deg (x.val.val-b) i + deg b i at this
    change _ = u i-deg b i
    omega⟩
  invFun y := ⟨⟨y.val+b,by rw [degAdd,y.property,tsub_add_cancel_of_le hu]⟩,le_add_self⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact tsub_add_cancel_of_le x.property
  right_inv y := by apply Subtype.ext; exact add_tsub_cancel_right _ _

private noncomputable def mass (r u : Fin k → ℕ) (f : E r → ℚ) := ∑ x : Fib r u, f x.val

private def polys (r : Fin k → ℕ) : Submodule ℚ (E r → ℚ) where
  carrier := {f | ∃ (P : MvPolynomial (Fin k) ℚ) (B : ℕ), ∀ u : Fin k → ℕ,
    (∀ i, B ≤ u i) → mass r u f = MvPolynomial.eval (fun i => (u i : ℚ)) P}
  zero_mem' := ⟨0,0,by simp [mass]⟩
  add_mem' := by
    rintro f g ⟨P,B,h⟩ ⟨Q,C,h'⟩
    refine ⟨P+Q,max B C,fun u hu => ?_⟩
    rw [map_add,← h u (fun i => (le_max_left ..).trans (hu i)),← h' u (fun i => (le_max_right ..).trans (hu i))]
    simp [mass,Finset.sum_add_distrib]
  smul_mem' := by
    rintro c f ⟨P,B,h⟩
    refine ⟨MvPolynomial.C c * P,B,fun u hu => ?_⟩
    simp [← h u hu,mass,Finset.mul_sum]

private noncomputable def univPoly (i : Fin k) (p : Polynomial ℚ) : MvPolynomial (Fin k) ℚ :=
  p.eval₂ MvPolynomial.C (MvPolynomial.X i)

private theorem evalUniv (i : Fin k) (p : Polynomial ℚ) (u : Fin k → ℕ) :
    MvPolynomial.eval (fun j => (u j : ℚ)) (univPoly i p) = p.eval (u i : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [univPoly,Polynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | monomial n c => simp [univPoly,Polynomial.eval₂_monomial]

private theorem gatePoly {r : Fin k → ℕ} (b : E r) : gate b ∈ polys r := by
  classical
  refine ⟨∏ i, univPoly i (Polynomial.preHilbertPoly ℚ (r i) (deg b i)),Finset.univ.sup (deg b),?_⟩
  intro u hu
  have hb : deg b ≤ u := fun i => (Finset.le_sup (f := deg b) (Finset.mem_univ i)).trans (hu i)
  have m : mass r u (gate b) = (Nat.card {x : Fib r u // b ≤ x.val} : ℚ) := by
    simp [mass,gate,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [m,Nat.card_congr (shifted b u hb),fibCard,Nat.cast_prod,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [evalUniv,Polynomial.preHilbertPoly_eq_choose_sub_add ℚ _ (hb i)]
  rfl

private noncomputable def flags (r : Fin k → ℕ) : Submodule ℚ (E r → ℚ) :=
  Submodule.span ℚ (Set.range gate)

private theorem flag {r : Fin k → ℕ} (b : E r) : gate b ∈ flags r :=
  Submodule.subset_span ⟨b,rfl⟩

private theorem flagOne (r : Fin k → ℕ) : (1 : E r → ℚ) ∈ flags r := by
  have h : gate (0 : E r) = 1 := by funext x; simp [gate]
  exact h ▸ flag (0 : E r)

private theorem flagMul {r : Fin k → ℕ} {f g : E r → ℚ} (hf : f ∈ flags r) (hg : g ∈ flags r) :
    f*g ∈ flags r := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨a,rfl⟩ := hf
    obtain ⟨b,rfl⟩ := hg
    have h : gate a * gate b = gate (a⊔b) := by
      funext x
      by_cases h : a ≤ x <;> by_cases h' : b ≤ x <;> simp [gate,sup_le_iff,h,h']
    rw [h]; exact flag _
  | zero_left => simp
  | zero_right => simp
  | add_left f g x _ _ _ hf hg => simpa [add_mul] using (flags r).add_mem hf hg
  | add_right f g x _ _ _ hf hg => simpa [mul_add] using (flags r).add_mem hf hg
  | smul_left c f g _ _ h => simpa [smul_mul_assoc] using (flags r).smul_mem c h
  | smul_right c f g _ _ h => simpa [mul_smul_comm] using (flags r).smul_mem c h

private theorem downFlag {r : Fin k → ℕ} (s : Set (E r)) (hs : IsUpperSet s) :
    (fun x => if x ∈ s then (0:ℚ) else 1) ∈ flags r := by
  classical
  let M := {x | Minimal (· ∈ s) x}
  have hfin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain (by
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab)))
  let t := hfin.toFinset
  have hmem (x : E r) : x ∈ s ↔ ∃ b ∈ t, b ≤ x := by
    constructor
    · intro hx
      obtain ⟨b,le,hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE s).exists_le_minimal hx
      exact ⟨b,hfin.mem_toFinset.mpr hm,le⟩
    · rintro ⟨b,hb,le⟩
      exact hs le (hfin.mem_toFinset.mp hb).1
  have eq : (fun x => if x ∈ s then (0:ℚ) else 1) = ∏ b ∈ t, (1-gate b) := by
    funext x
    rw [Finset.prod_apply]
    by_cases hx : x ∈ s
    · obtain ⟨b,hb,le⟩ := (hmem x).mp hx
      rw [if_pos hx,Finset.prod_eq_zero hb (by simp [gate,le])]
    · rw [if_neg hx]
      symm
      apply Finset.prod_eq_one
      intro b hb
      have h : ¬ b ≤ x := fun le => hx ((hmem x).mpr ⟨_,hb,le⟩)
      simp [gate,h]
  rw [eq]
  induction t using Finset.induction_on with
  | empty => simpa using flagOne r
  | insert b t hb ih => rw [Finset.prod_insert hb]; exact flagMul ((flags r).sub_mem (flagOne _) (flag _)) ih

private theorem antitonePoly {r : Fin k → ℕ} (f : E r → ℕ) (hf : Antitone f) :
    (fun x => (f x : ℚ)) ∈ polys r := by
  classical
  have lower (x : E r) : f x ≤ f 0 := hf (show 0 ≤ x from bot_le)
  have hh (j : ℕ) : (fun x => if f x ≤ j then (0:ℚ) else 1) ∈ flags r :=
    by
      convert downFlag {x : E r | f x ≤ j} (fun a b hab ha => (hf hab).trans ha) using 1
      congr 1
      funext x
      by_cases hx : f x ≤ j <;> simp [hx]
  have decomp : (fun x => (f x : ℚ)) = ∑ j ∈ Finset.range (f 0), (fun x => if f x ≤ j then 0 else 1) := by
    funext x
    rw [Finset.sum_apply]
    simp_rw [show ∀ j : ℕ, (if f x ≤ j then (0:ℚ) else 1) = (if j < f x then 1 else 0) from fun j => by split_ifs <;> first | rfl | omega | contradiction]
    rw [← Finset.sum_filter]
    have h : (Finset.range (f 0)).filter (fun j => j < f x) = Finset.range (f x) := by
      ext j; have := lower x; simp; omega
    simp [h]
  apply (Submodule.span_le.mpr (fun _ ⟨b,e⟩ => e ▸ gatePoly b) : flags r ≤ polys r)
  rw [decomp]
  exact (flags r).sum_mem (fun j _ => hh j)


private theorem stepLength {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (K : Submodule A V) (v : V) :
    Module.length A ↥(K ⊔ Submodule.span A {v}) = Module.length A K +
      Module.length A (A ⧸ K.comap (LinearMap.toSpanSingleton A V v)) := by
  let N := K ⊔ Submodule.span A {v}
  let p := K.comap N.subtype
  have hv : v ∈ N := (show Submodule.span A {v} ≤ N from le_sup_right) (Submodule.subset_span (Set.mem_singleton v))
  let s : A →ₗ[A] N ⧸ p := p.mkQ.comp (LinearMap.toSpanSingleton A N ⟨v,hv⟩)
  have surj : Function.Surjective s := by
    intro q
    obtain ⟨⟨x,hx⟩,rfl⟩ := p.mkQ_surjective q
    obtain ⟨y,hy,z,hz,eq⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨c,(Submodule.Quotient.eq p).mpr ?_⟩
    change c • v - x ∈ K
    rw [← eq]
    simpa using K.neg_mem hy
  have ker : LinearMap.ker s = K.comap (LinearMap.toSpanSingleton A V v) := by
    ext c
    change p.mkQ (c • (⟨v,hv⟩ : N)) = 0 ↔ c • v ∈ K
    exact Submodule.Quotient.mk_eq_zero _
  have h := Module.length_eq_add_of_exact (LinearMap.ker p.mkQ).subtype p.mkQ
    (Submodule.subtype_injective _) p.mkQ_surjective (LinearMap.exact_subtype_ker_map _)
  rw [Submodule.ker_mkQ] at h
  have hk : Module.length A p = Module.length A K :=
    (Submodule.comapSubtypeEquivOfLe (show K ≤ N from le_sup_left)).length_eq
  have hh := (s.quotKerEquivOfSurjective surj).length_eq
  rw [ker] at hh
  exact h.trans (congrArg₂ (·+·) hk hh.symm)

private theorem filteredLength {A V ι : Type} [CommRing A] [AddCommGroup V] [Module A V]
    [LinearOrder ι] [Fintype ι] (v : ι → V) :
    Module.length A ↥(Submodule.span A (Set.range v)) =
      ∑ i, Module.length A (A ⧸ (Submodule.span A (v '' Set.Iio i)).comap (LinearMap.toSpanSingleton A V (v i))) := by
  classical
  let W (s : Finset ι) := Submodule.span A (v '' (s : Set ι))
  have calcLen (s : Finset ι) : Module.length A ↥(W s) =
      ∑ i ∈ s, Module.length A (A ⧸ (W (s.filter (· < i))).comap (LinearMap.toSpanSingleton A V (v i))) := by
    induction s using Finset.induction_on_max with
    | empty =>
      have ew : W ∅ = ⊥ := by unfold W; rw [Finset.coe_empty,Set.image_empty,Submodule.span_empty]
      rw [ew,Module.length_bot,Finset.sum_empty]
    | insert a s big ih =>
      have ha : a ∉ s := fun h => (big a h).false
      have wa : W (insert a s) = W s ⊔ Submodule.span A {v a} := by
        unfold W
        rw [Finset.coe_insert,Set.image_insert_eq,Submodule.span_insert,sup_comm]
      rw [wa,stepLength,ih,Finset.sum_insert ha,add_comm]
      congr 1
      · have eq : (insert a s).filter (· < a) = s := by
          ext x; simp; grind
        rw [eq]
      · apply Finset.sum_congr rfl
        intro i hi
        have eq : (insert a s).filter (· < i) = s.filter (· < i) := by
          ext x; have := big i hi; simp; grind
        rw [eq]
  have eq (i : ι) : ((Finset.univ.filter (· < i) : Finset ι) : Set ι) = Set.Iio i := by ext j; simp [Set.mem_Iio]
  have leq : W Finset.univ = Submodule.span A (Set.range v) := by unfold W; rw [Finset.coe_univ,Set.image_univ]
  rw [← leq,calcLen]
  apply Finset.sum_congr rfl
  intro i _
  have heq : W (Finset.univ.filter (· < i)) = Submodule.span A (v '' Set.Iio i) := by unfold W; rw [eq]
  rw [heq]

private noncomputable def mon {A : Type} [CommRing A] {r : Fin k → ℕ}
    (g : (i : Fin k) → Fin (r i+1) → A) (a : E r) : A := ∏ i, ((a i).toMultiset.map (g i)).prod

private theorem monAdd {A : Type} [CommRing A] {r : Fin k → ℕ}
    (g : (i : Fin k) → Fin (r i+1) → A) (a b : E r) : mon g (a+b) = mon g a * mon g b := by
  simp [mon,Finset.prod_mul_distrib]

private theorem rowSpan {A α : Type} [CommRing A] (g : α → A) (n : ℕ) :
    (Ideal.span (Set.range g))^n = Ideal.span (Set.range (fun x : Sym α n => (x.val.map g).prod)) := by
  classical
  open scoped Pointwise in
    induction n with
    | zero =>
      have eq : Set.range (fun x : Sym α 0 => (x.val.map g).prod) = {1} := by
        ext x
        constructor
        · rintro ⟨s,rfl⟩
          change (s.val.map g).prod = 1
          rw [show s.val = 0 from Multiset.card_eq_zero.mp s.property]; simp
        · rintro rfl
          exact ⟨⟨0,rfl⟩,by simp⟩
      rw [eq,pow_zero,Ideal.span_singleton_one,Ideal.one_eq_top]
    | succ n ih =>
      rw [pow_succ,ih,Ideal.span_mul_span']
      congr 1
      ext x
      constructor
      · rintro ⟨y,⟨s,rfl⟩,z,⟨j,rfl⟩,rfl⟩
        exact ⟨Sym.cons j s,by change ((j ::ₘ s.val).map g).prod = _; simp [mul_comm]⟩
      · rintro ⟨s,rfl⟩
        obtain ⟨j,q,rfl⟩ := s.exists_eq_cons_of_succ
        exact ⟨_,⟨q,rfl⟩,_,⟨j,rfl⟩,by change _ = ((j ::ₘ q.val).map g).prod; simp [mul_comm]⟩

private theorem spansComponent {A : Type} [CommRing A] {r : Fin k → ℕ}
    (g : (i : Fin k) → Fin (r i+1) → A) (J : Fin k → Ideal A) (hJ : ∀ i, Ideal.span (Set.range (g i)) = J i)
    (u : Fin k → ℕ) : component J u = Ideal.span (Set.range fun x : Fib r u => mon g x.val) := by
  classical
  open scoped Pointwise in
    unfold component
    simp_rw [← hJ,rowSpan]
    rw [Ideal.prod_span]
    congr 1
    ext z
    rw [Set.mem_fintype_prod]
    constructor
    · rintro ⟨f,hf,rfl⟩
      choose y hy using hf
      refine ⟨(symEquiv r u).symm y,?_⟩
      change (∏ i, (((y i).val.toFinsupp).toMultiset.map (g i)).prod) = _
      apply Finset.prod_congr rfl
      intro i _
      simpa only [Multiset.toFinsupp_toMultiset] using hy i
    · rintro ⟨x,rfl⟩
      exact ⟨fun i => ((x.val i).toMultiset.map (g i)).prod,fun i => ⟨symEquiv r u x i,rfl⟩,rfl⟩


private abbrev Slot (r : Fin k → ℕ) := (i : Fin k) × Fin (r i+1)

private noncomputable def key {r : Fin k → ℕ} (x : E r) : Lex (Fin (Fintype.card (Slot r)) → ℕ) :=
  toLex fun j => let s := (Fintype.equivFin (Slot r)).symm j; x s.1 s.2

private theorem keyInj (r : Fin k → ℕ) : Function.Injective (key (r := r)) := by
  intro a b h
  funext i
  ext j
  have hh := congrFun (congrArg ofLex h) ((Fintype.equivFin (Slot r)) ⟨i,j⟩)
  let eval (x : E r) (s : Slot r) := x s.1 s.2
  change eval a ((Fintype.equivFin (Slot r)).symm ((Fintype.equivFin (Slot r)) ⟨i,j⟩)) = eval b _ at hh
  rw [Equiv.symm_apply_apply] at hh
  exact hh

private theorem shiftLess {r : Fin k → ℕ} {a b : E r} (h : key a < key b) (c : E r) :
    key (a+c) < key (b+c) := by
  change key a + key c < key b + key c
  exact add_lt_add_left h _

variable {A : Type} [CommRing A] {r : Fin k → ℕ}

private noncomputable def earlier (g : (i : Fin k) → Fin (r i+1) → A) (a : E r) : Ideal A :=
  Ideal.span {z | ∃ b : E r, deg b = deg a ∧ key b < key a ∧ mon g b = z}

private noncomputable def coeffIdeal (I : Ideal A) (J : Fin k → Ideal A)
    (g : (i : Fin k) → Fin (r i+1) → A) (a : E r) : Ideal A :=
  Submodule.comap (LinearMap.toSpanSingleton A A (mon g a)) (I*component J (deg a) ⊔ earlier g a)

private theorem componentAdd (J : Fin k → Ideal A) (u v : Fin k → ℕ) :
    component J (u+v) = component J u * component J v := by simp [component,pow_add,Finset.prod_mul_distrib]

private theorem memberMon (g : (i : Fin k) → Fin (r i+1) → A) (J : Fin k → Ideal A)
    (hJ : ∀ i, Ideal.span (Set.range (g i)) = J i) (a : E r) : mon g a ∈ component J (deg a) := by
  rw [spansComponent g J hJ]
  exact Ideal.subset_span ⟨⟨a,rfl⟩,rfl⟩

private theorem includesBase (I : Ideal A) (J : Fin k → Ideal A) (g : (i : Fin k) → Fin (r i+1) → A)
    (hJ : ∀ i, Ideal.span (Set.range (g i)) = J i) (a : E r) : I ≤ coeffIdeal I J g a := by
  intro x hx
  apply (show I*component J (deg a) ≤ I*component J (deg a) ⊔ earlier g a from le_sup_left)
  exact Ideal.mul_mem_mul hx (memberMon g J hJ a)

private theorem coeffMono (I : Ideal A) (J : Fin k → Ideal A) (g : (i : Fin k) → Fin (r i+1) → A)
    (hJ : ∀ i, Ideal.span (Set.range (g i)) = J i) : Monotone (coeffIdeal I J g) := by
  intro a b hab
  let c := b-a
  have bc : b = a+c := (add_tsub_cancel_of_le hab).symm
  rw [bc]
  have shift : earlier g a ≤ Submodule.comap (LinearMap.toSpanSingleton A A (mon g c)) (earlier g (a+c)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨d,hd,less,rfl⟩
    change mon g d * mon g c ∈ earlier g (a+c)
    exact Ideal.subset_span ⟨d+c,by rw [degAdd,degAdd,hd],shiftLess less _,monAdd g d c⟩
  intro x hx
  change x * mon g a ∈ I*component J (deg a) ⊔ earlier g a at hx
  change x * mon g (a+c) ∈ I*component J (deg (a+c)) ⊔ earlier g (a+c)
  obtain ⟨v,hv,w,hw,eq⟩ := Submodule.mem_sup.mp hx
  rw [monAdd,← mul_assoc,← eq,add_mul]
  apply Submodule.mem_sup.mpr
  refine ⟨_,?_,_,shift hw,rfl⟩
  rw [degAdd,componentAdd,← mul_assoc]
  exact Ideal.mul_mem_mul hv (memberMon g J hJ c)

private structure Ranked (r u : Fin k → ℕ) where
  idx : Fib r u

private def rankedEquiv (r u : Fin k → ℕ) : Ranked r u ≃ Fib r u :=
  ⟨Ranked.idx,Ranked.mk,fun _ => rfl,fun _ => rfl⟩

private noncomputable instance rankedFin (r u : Fin k → ℕ) : Fintype (Ranked r u) :=
  Fintype.ofEquiv _ (rankedEquiv r u).symm

private noncomputable instance rankedOrder (r u : Fin k → ℕ) : LinearOrder (Ranked r u) :=
  LinearOrder.lift' (fun x : Ranked r u => key x.idx.val)
    ((keyInj r).comp (Subtype.val_injective.comp (rankedEquiv r u).injective))

private theorem pieceLength (I : Ideal A) (J : Fin k → Ideal A)
    (g : (i : Fin k) → Fin (r i+1) → A) (hJ : ∀ i, Ideal.span (Set.range (g i)) = J i) (u : Fin k → ℕ) :
    Module.length A (Piece I J u) = ∑ x : Fib r u, Module.length A (A ⧸ coeffIdeal I J g x.val) := by
  classical
  let H := component J u
  let K := I*H
  let f : H →ₗ[A] A ⧸ K := K.mkQ.comp H.subtype
  let v := fun x : Ranked r u => mon g x.idx.val
  let w := fun x : Ranked r u => K.mkQ (v x)
  rw [← (rankedEquiv r u).sum_comp (fun x : Fib r u => Module.length A (A ⧸ coeffIdeal I J g x.val))]
  have hr : LinearMap.range f = Submodule.span A (Set.range w) := by
    change LinearMap.range (K.mkQ.comp H.subtype) = _
    rw [LinearMap.range_comp,Submodule.range_subtype]
    have eq : H = Submodule.span A (Set.range v) := by
      rw [show H = _ from spansComponent g J hJ u]
      apply congrArg (Submodule.span A)
      ext t
      exact ⟨fun ⟨x,h⟩ => ⟨⟨x⟩,h⟩,fun ⟨x,h⟩ => ⟨x.idx,h⟩⟩
    rw [eq,Submodule.map_span,← Set.range_comp]
    rfl
  have hk : LinearMap.ker f = Submodule.comap H.subtype K := by
    ext x
    exact Submodule.Quotient.mk_eq_zero _
  have len := f.quotKerEquivRange.length_eq
  rw [hk,hr] at len
  refine len.trans ((filteredLength w).trans ?_)
  apply Finset.sum_congr rfl
  intro x _
  have pred : Submodule.span A (v '' Set.Iio x) = earlier g x.idx.val := by
    apply congrArg (Submodule.span A)
    ext z
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b.idx.val,b.idx.property.trans x.idx.property.symm,hb,rfl⟩
    · rintro ⟨b,hd,hb,rfl⟩
      exact ⟨⟨⟨b,hd.trans x.idx.property⟩⟩,hb,rfl⟩
  have im : Submodule.span A (w '' Set.Iio x) = Submodule.map K.mkQ (earlier g x.idx.val) := by
    rw [← pred,Submodule.map_span,Set.image_image]
  have same : (Submodule.span A (w '' Set.Iio x)).comap (LinearMap.toSpanSingleton A (A ⧸ K) (w x)) =
      coeffIdeal I J g x.idx.val := by
    rw [im]
    ext t
    change K.mkQ (t * v x) ∈ Submodule.map K.mkQ (earlier g x.idx.val) ↔ t * v x ∈ I*component J (deg x.idx.val) ⊔ earlier g x.idx.val
    rw [← Submodule.mem_comap,Submodule.comap_map_eq,Submodule.ker_mkQ,x.idx.property,sup_comm]
  exact (Submodule.quotEquivOfEq _ _ same).length_eq


private theorem quotientLength {U V : Ideal A} (h : U ≤ V) :
    Module.length A (A ⧸ V) ≤ Module.length A (A ⧸ U) := by
  let f : (A ⧸ U) →ₗ[A] (A ⧸ V) := U.liftQ V.mkQ (by rwa [Submodule.ker_mkQ])
  apply Module.length_le_of_surjective f
  intro x
  obtain ⟨a,rfl⟩ := V.mkQ_surjective x
  exact ⟨U.mkQ a,rfl⟩

private theorem conclude [IsNoetherianRing A] (I : Ideal A) (J : Fin k → Ideal A)
    (hi : Module.length A (A ⧸ I) ≠ ⊤) :
    ∃ (P : MvPolynomial (Fin k) ℚ) (B : ℕ), ∀ u : Fin k → ℕ, (∀ i, B ≤ u i) →
      ∃ m : ℕ, Module.length A (Piece I J u) = m ∧ MvPolynomial.eval (fun i => (u i : ℚ)) P = m := by
  classical
  have gen (i : Fin k) : ∃ (d : ℕ) (g : Fin (d+1) → A), Ideal.span (Set.range g) = J i := by
    obtain ⟨d,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian (J i))
    refine ⟨d,Fin.cons 0 g,?_⟩
    change Submodule.span A (Set.range (Fin.cons 0 g)) = J i
    rw [Fin.range_cons,Submodule.span_insert_zero,hg]
  choose r g hJ using gen
  let ℓ := fun a : E r => Module.length A (A ⧸ coeffIdeal I J g a)
  have fin (a : E r) : ℓ a ≠ ⊤ := ne_top_of_le_ne_top hi (quotientLength (includesBase I J g hJ a))
  let q := fun a : E r => (ℓ a).toNat
  have mono : Antitone q := fun a b hab => ENat.toNat_le_toNat (quotientLength (coeffMono I J g hJ hab)) (fin a)
  obtain ⟨P,B,hP⟩ := antitonePoly q mono
  refine ⟨P,B,fun u hu => ⟨∑ x : Fib r u, q x.val,?_,?_⟩⟩
  · rw [pieceLength I J g hJ,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact (ENat.natCast_toNat (fin x.val)).symm
  · simpa [mass] using (hP u hu).symm

end OMA.MixedLength

theorem OMA.solution : type_of% @OMA.S_mo_486107.main := by
  intro A _ _ _ n J h
  let I := J 0
  have prime : IsLocalRing.maximalIdeal A ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes,h,Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  haveI := IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I prime
  haveI : IsArtinian A (A ⧸ I) := isArtinian_of_surjective_algebraMap (R := A ⧸ I) (Ideal.Quotient.mk_surjective (I := I))
  exact OMA.MixedLength.conclude I J (Module.length_ne_top (R := A) (M := A ⧸ I))


