import OMAStatements.S_mo_264926
import Mathlib

/-!
Compare the four coordinates at the fifth point to recover the scalar.
Bound the perturbations simultaneously over the finite index sets before
choosing each successive twist.
-/

open scoped TensorProduct in
open OMA.S_mo_264926 Filter Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_264926.main := by
  classical
  have frame : FrameTest := by
    have scalar (R : Type) [CommRing R] (T : V R →ₗ[R] V R) (h : FixesFrame T) :
        ∃ u : R, ∀ v : V R, T v = u • v := by
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨u,hu⟩⟩ := h
      have decomp (x y z w : R) :
          T (x,y,z,w) = (x*a,y*b,z*c,w*d) := by
        have eq : (x,y,z,w) = x • direction (0 : R) + y • north R +
            z • point 0 0 + w • outside R := by
          simp [direction,north,point,outside,Prod.mk_add_mk]
        rw [eq,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,ha,hb,hc,hd]
        simp [direction,north,point,outside,Prod.mk_add_mk]
      unfold fifth at hu
      rw [decomp] at hu
      simp at hu
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hu
      exact ⟨d,fun ⟨x,y,z,w⟩ => by rw [decomp]; simp [mul_comm]⟩
    refine ⟨scalar,?_⟩
    intro F _ T hin h a b c e
    obtain ⟨u,hu⟩ := scalar F T h
    have hn : u ≠ 0 := by
      intro he
      have hh := hin ((hu (point 0 0)).trans (by rw [he,zero_smul,map_zero]))
      simp [point] at hh
    rw [hu] at e
    simp [point] at e
    exact mul_left_cancel₀ hn (by rw [e.1,e.2])
  have degrees : MarkingDegrees := by
    intro n m c b
    have ec : ∀ᶠ u : ℤ in atTop, ∀ i, 2 * |c i| < u :=
      eventually_all.mpr fun i => eventually_gt_atTop _
    filter_upwards [ec,eventually_gt_atTop (0 : ℤ)] with u hu up
    have gap (i : Fin n) : 2 * |c i| < u^2 := (hu i).trans_le (by nlinarith)
    have eb : ∀ᶠ d : ℤ in atTop, ∀ j, 2 * |b u j| < d :=
      eventually_all.mpr fun j => eventually_gt_atTop _
    have ep : ∀ᶠ d : ℤ in atTop, ∀ i, pointDeg u c i < d :=
      eventually_all.mpr fun i => eventually_gt_atTop _
    filter_upwards [eb,ep,eventually_gt_atTop (2*(m:ℤ)+2)] with d hd hp dp
    refine ⟨up,by omega,?_,?_,?_,?_⟩
    · intro i j hij
      have lt : (i.val : ℤ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
      have sq : (i.val+1 : ℤ)^2 + 1 ≤ (j.val+1 : ℤ)^2 := by nlinarith
      unfold pointDeg
      nlinarith [mul_le_mul_of_nonneg_left sq (sq_nonneg u),gap i,gap j,
        le_abs_self (c i),neg_le_abs (c j)]
    · intro i j hij
      have lt : (i.val : ℤ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
      unfold lineDeg
      nlinarith [hd i,hd j,le_abs_self (b u i),neg_le_abs (b u j)]
    · intro i
      refine ⟨?_,hp i⟩
      unfold pointDeg
      have h : 1 ≤ (i.val+1 : ℤ)^2 := by nlinarith [Nat.cast_nonneg (α := ℤ) i.val]
      nlinarith [gap i,neg_le_abs (c i),mul_le_mul_of_nonneg_left h (sq_nonneg u)]
    · intro j
      have hj : (j.val : ℤ) < m := by exact_mod_cast j.isLt
      unfold lineDeg
      constructor <;> nlinarith [hd j,le_abs_self (b u j),neg_le_abs (b u j)]
  have grid (E : Type) [Field E] (a : E) (p : ℤ[X]) (hp : aeval a p = 0)
      (hd : aeval a (derivative p) ≠ 0) : ∃ S, RigidGrid a p S := by
    let nice (S : Finset E) := 0 ∈ S ∧ 1 ∈ S ∧ a ∈ S
    have laws {S : Finset E} (h : nice S) {R : Type} [CommRing R] {f g d : E → R}
        (H : Grid S f g d) :
        (∀ x ∈ S, g x = f x ∧ d x = f x) ∧
        (∀ x ∈ S, ∀ y ∈ S, x+y ∈ S → f (x+y) = f x + f y) ∧
        (∀ x ∈ S, ∀ y ∈ S, x*y ∈ S → f (x*y) = f x * f y) := by
      obtain ⟨z,o,_⟩ := h
      obtain ⟨fz,fo,gz,go,hg⟩ := H
      have dm (x) (hx : x ∈ S) : d x = g x := by
        have h := hg 0 z 0 z 1 o x hx x hx (by simp [incident])
        simpa [incident,fz,gz,fo,sub_eq_zero] using h
      have gf (x) (hx : x ∈ S) : g x = f x := by
        have h := hg 0 z 0 z x hx x hx 1 o (by simp [incident])
        exact (show f x = g x by simpa [incident,fz,gz,dm 1 o,go,sub_eq_zero] using h).symm
      refine ⟨fun x hx => ⟨gf x hx,(dm x hx).trans (gf x hx)⟩,?_,?_⟩
      · intro x hx y hy hs
        have h := hg 0 z y hy x hx (x+y) hs 1 o (by unfold incident; ring)
        unfold incident at h
        rw [fz,gf y hy,gf _ hs,dm 1 o,go] at h
        linear_combination -h
      · intro x hx y hy hs
        have h := hg 0 z 0 z x hx (x*y) hs y hy (by simp [incident])
        unfold incident at h
        rw [fz,gz,gf _ hs,dm y hy,gf y hy] at h
        linear_combination -h
    let good (q : ℤ[X]) (S : Finset E) := aeval a q ∈ S ∧
      ∀ T : Finset E, S ⊆ T → nice T → ∀ (R : Type) [CommRing R] (f g d : E → R),
        Grid T f g d → f (aeval a q) = aeval (f a) q
    let built (q : ℤ[X]) := ∃ S, good q S ∧ ∀ y ∈ S, ∃ t, aeval a t = y ∧ good t S
    have basic (q : ℤ[X]) (h : good q {aeval a q}) : built q :=
      ⟨_,h,by simpa only [Finset.mem_singleton] using
        (fun y (e : y = aeval a q) => Exists.intro q (And.intro e.symm h))⟩
    have zero : built 0 := by
      apply basic
      refine ⟨Finset.mem_singleton_self _,?_⟩
      intro T _ _ R _ f g d H
      simpa using H.1
    have one : built 1 := by
      apply basic
      refine ⟨Finset.mem_singleton_self _,?_⟩
      intro T _ _ R _ f g d H
      simpa using H.2.1
    have varX : built X := by
      apply basic
      refine ⟨Finset.mem_singleton_self _,?_⟩
      intro T _ _ R _ f g d H
      simp
    have minus : built (-1) := by
      apply basic
      refine ⟨Finset.mem_singleton_self _,?_⟩
      intro T sub h R _ f g d H
      have hm : (-1 : E) ∈ T := sub (by simp)
      have eq := (laws h H).2.1 _ hm 1 h.2.1 (by simpa using h.1)
      simp [H.1,H.2.1] at eq
      simp
      linear_combination -eq
    have combine (q t : ℤ[X]) (hq : built q) (ht : built t) (b : Bool) :
        built (if b then q+t else q*t) := by
      obtain ⟨S,hs,us⟩ := hq
      obtain ⟨T,ht,ut⟩ := ht
      let w := if b then q+t else q*t
      let U := insert (aeval a w) (S ∪ T)
      have su : S ⊆ U := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
      have tu : T ⊆ U := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
      have hw : good w U := by
        refine ⟨Finset.mem_insert_self _ _,?_⟩
        intro V sub h R _ f g d H
        have u := sub (su hs.1)
        have v := sub (tu ht.1)
        have l := hs.2 V (su.trans sub) h R f g d H
        have r := ht.2 V (tu.trans sub) h R f g d H
        have m : aeval a w ∈ V := sub (Finset.mem_insert_self _ _)
        cases b
        · simp only [w,Bool.false_eq_true,if_false,map_mul] at m ⊢
          rw [(laws h H).2.2 _ u _ v m,l,r]
        · simp only [w,if_true,map_add] at m ⊢
          rw [(laws h H).2.1 _ u _ v m,l,r]
      refine ⟨U,hw,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with e|e
      · exact ⟨w,e.symm,hw⟩
      rcases Finset.mem_union.mp e with m|m
      · obtain ⟨v,hv,mv,H⟩ := us y m
        exact ⟨v,hv,su mv,fun V sub => H V (su.trans sub)⟩
      · obtain ⟨v,hv,mv,H⟩ := ut y m
        exact ⟨v,hv,tu mv,fun V sub => H V (tu.trans sub)⟩
    have build (q : ℤ[X]) : built q := by
      induction q using Polynomial.induction_on with
      | C m =>
        induction m using Int.induction_on with
        | zero => simpa using zero
        | succ n ih => simpa using combine _ _ ih one true
        | pred n ih => simpa [sub_eq_add_neg] using combine _ _ ih minus true
      | add q t h k => exact combine q t h k true
      | monomial n m ih =>
        rw [pow_succ,← mul_assoc]
        exact combine _ _ ih varX false
    obtain ⟨S,hs,us⟩ := build p
    let T := insert 0 (insert 1 (insert a S))
    have st : S ⊆ T := by intro x hx; simp [T,hx]
    have h : nice T := by simp [nice,T]
    have root (R : Type) [CommRing R] (f g d : E → R) (H : Grid T f g d) :
        aeval (f a) p = 0 := by rw [← hs.2 T st h R f g d H,hp,H.1]
    have coord (y) (hy : y ∈ T) : ∃ q : ℤ[X], aeval a q = y ∧
        ∀ (R : Type) [CommRing R] (f g d : E → R), Grid T f g d →
          f y = aeval (f a) q ∧ g y = f y ∧ d y = f y := by
      suffices v : ∃ q, aeval a q = y ∧ good q T by
        obtain ⟨q,rfl,hq⟩ := v
        exact ⟨q,rfl,fun R _ f g d H => ⟨hq.2 T (by rfl) h R f g d H,(laws h H).1 _ hy⟩⟩
      simp only [T,Finset.mem_insert] at hy
      rcases hy with rfl|rfl|e|m
      · exact ⟨0,map_zero _,by simpa using h.1,fun _ _ _ _ _ _ _ _ H => by simpa using H.1⟩
      · exact ⟨1,map_one _,by simpa using h.2.1,fun _ _ _ _ _ _ _ _ H => by simpa using H.2.1⟩
      · exact ⟨X,by simp [e],by simpa using h.2.2,fun _ _ _ _ _ _ _ _ _ => by simp⟩
      · obtain ⟨q,e,mq,H⟩ := us y m
        exact ⟨q,e,st mq,fun V sub => H V (st.trans sub)⟩
    refine ⟨T,h.1,h.2.1,h.2.2,⟨rfl,rfl,rfl,rfl,fun _ _ _ _ _ _ _ _ _ _ e => e⟩,coord,root,?_⟩
    intro R _ i f g d H hsq x hx
    have ev (q : ℤ[X]) : aeval (i a) q = i (aeval a q) := by
      let j : E →ₐ[ℤ] R := { i with commutes' := by intro n; simp }
      exact aeval_algHom_apply j a q
    have eq := aeval_add_of_sq_eq_zero p (i a) _ hsq
    rw [add_sub_cancel,root R f g d H,ev,hp,map_zero,zero_add,ev] at eq
    have e := ((isUnit_iff_ne_zero.mpr hd).map i).mul_right_inj.mp (eq.symm.trans (mul_zero _).symm)
    obtain ⟨q,hq,Hq⟩ := coord x hx
    obtain ⟨u,v,w⟩ := Hq R f g d H
    rw [sub_eq_zero.mp e,ev,hq] at u
    exact ⟨u,v.trans u,w.trans u⟩
  have marked (E : Type) [Field E] (a : E) (p : ℤ[X]) (S : Finset E)
      (H : RigidGrid a p S) : MarkedRigid S a := by
    obtain ⟨z,o,_,_,_,_,rig⟩ := H
    constructor
    · refine ⟨rfl,rfl,⟨-1,1,?_⟩,fun m _ => ⟨rfl,1,m,?_⟩,
        fun x _ y _ => ⟨rfl,⟨1,y,?_⟩,⟨1,x,?_⟩⟩,?_⟩
      · simp [point,outside,fifth,Prod.mk_add_mk]
      · simp [direction,north,Prod.mk_add_mk]
      · simp [point,north,Prod.mk_add_mk]
      · simp [point,direction,Prod.mk_add_mk]
      · intro x _ y _ u _ v _ m _ h
        refine ⟨1,u-x,?_⟩
        unfold incident at h
        simp [point,direction,Prod.mk_add_mk]
        linear_combination -h
    · intro R _ i P D M sq
      obtain ⟨p0,_,⟨b,c,hc⟩,hd,hp,hj⟩ := M
      let f := fun x => (P x 0).1
      let g := fun y => (P 0 y).2.1
      let d := fun m => (D m).2.1
      have de (m) (hm : m ∈ S) : D m = direction (d m) := by
        obtain ⟨_,u,v,h⟩ := hd m hm
        have h1 := (hd m hm).1
        unfold d
        rw [h] at h1 ⊢
        simp [direction,north,Prod.mk_add_mk] at h1 ⊢
        exact h1
      have pe (x) (hx : x ∈ S) (y) (hy : y ∈ S) : P x y = point (f x) (g y) := by
        obtain ⟨h,⟨u,v,e⟩,⟨w,t,l⟩⟩ := hp x hx y hy
        have hu := congrArg (fun r : V R => r.2.2.1) e
        have hw := congrArg (fun r : V R => r.2.2.1) l
        simp [north,direction,h,(hp x hx 0 z).1,(hp 0 z y hy).1] at hu hw
        rw [← hu] at e
        rw [← hw] at l
        obtain ⟨l₀,t₀,e₀⟩ := (hp x hx 0 z).2.2
        have k := congrArg (fun r : V R => r.2.2.2) e₀
        rw [p0] at k
        simp [direction,point] at k
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext h ?_))
        · change (P x y).1 = f x
          rw [e]
          simp [north,f]
        · change (P x y).2.1 = g y
          rw [l]
          simp [direction,g]
        · change (P x y).2.2.2 = 0
          rw [e]
          simp [north,k]
      rw [pe 1 o 1 o] at hc
      simp [point,outside,fifth,Prod.mk_add_mk] at hc
      have gr : Grid S f g d := by
        refine ⟨by simp [f,p0,point],hc.1.trans hc.2.2.1.symm,
          by simp [g,p0,point],hc.2.1.trans hc.2.2.1.symm,?_⟩
        intro x hx y hy u hu v hv m hm h
        obtain ⟨l,t,e⟩ := hj x hx y hy u hu v hv m hm h
        rw [pe x hx y hy,pe u hu v hv,de m hm] at e
        simp [point,direction,Prod.mk_add_mk] at e
        obtain ⟨e1,e2,e3⟩ := e
        unfold incident
        rw [e1,e2,← e3]
        ring
      have eq := rig R i f g d gr sq
      exact ⟨fun x hx y hy => by rw [pe x hx y hy,(eq x hx).1,(eq y hy).2.1],
        fun m hm => by rw [de m hm,(eq m hm).2.2]⟩
  have obstruction (K L : Type) [Field K] [Field L] [Algebra K L] (a : L) (p : ℤ[X])
      (ha : a ∉ Set.range (algebraMap K L)) (hp : aeval a p = 0)
      (hd : aeval a (derivative p) ≠ 0) : ¬ ClosedConstants K := by
    rintro ⟨k,_,_,⟨j⟩⟩
    let i := (algebraMap K L).comp j
    let q := p.map (algebraMap ℤ k)
    have eq : q.map i = p.map (algebraMap ℤ L) := by
      unfold q
      rw [Polynomial.map_map,Subsingleton.elim (i.comp (algebraMap ℤ k)) (algebraMap ℤ L)]
    have hq : q ≠ 0 := by
      intro h
      rw [h,Polynomial.map_zero] at eq
      apply hd
      rw [← eval_map_algebraMap,← derivative_map,← eq,derivative_zero,eval_zero]
    have hr : IsRoot (q.map i) a := by rw [eq,IsRoot,eval_map_algebraMap,hp]
    obtain ⟨u,hu⟩ := (IsAlgClosed.splits q).mem_range_of_isRoot hq hr
    exact ha ⟨j u,hu⟩
  have neg (K : Type) [Field K] : Constructed K → ¬ ClosedConstants K := by
    rintro ⟨a,p,_,ha,_,hp,hd,_⟩
    exact obstruction K _ _ p ha hp hd
  have missing (K : Type) [Field K] (hn : ¬ ClosedConstants K) : Missing K := by
    let W := AlgebraicClosure K
    have aux (k : Type) [Field k] [PerfectField k] [Algebra k W]
        (lift : ∀ q : k[X], ∃ (p : ℤ[X]) (b : k), b ≠ 0 ∧
          p.map (algebraMap ℤ k) = C b * q) : Missing K := by
      let F := algebraicClosure k W
      have ex : ∃ a : F, a.val ∉ Set.range (algebraMap K W) := by
        by_contra! h
        choose f hf using h
        have inj := (algebraMap K W).injective
        apply hn
        refine ⟨F,inferInstance,IsAlgClosure.isAlgClosed k,⟨{
          toFun := f
          map_zero' := inj (by rw [hf,map_zero]; rfl)
          map_one' := inj (by rw [hf,map_one]; rfl)
          map_add' := fun x y => inj (by rw [hf,map_add,hf,hf]; rfl)
          map_mul' := fun x y => inj (by rw [hf,map_mul,hf,hf]; rfl) }⟩⟩
      obtain ⟨a,ha⟩ := ex
      let q := minpoly k a.val
      have hq : aeval a.val q = 0 := minpoly.aeval _ _
      have sep : q.Separable := PerfectField.separable_of_irreducible
        (minpoly.irreducible (mem_algebraicClosure_iff.mp a.property).isIntegral)
      obtain ⟨p,b,hb,e⟩ := lift q
      have ev (t : ℤ[X]) : aeval a.val t = aeval a.val (t.map (algebraMap ℤ k)) := by
        rw [← eval_map_algebraMap,← eval_map_algebraMap,Polynomial.map_map,
          Subsingleton.elim ((algebraMap k W).comp (algebraMap ℤ k)) (algebraMap ℤ W)]
      refine ⟨a.val,p,ha,?_,?_⟩
      · rw [ev,e,map_mul,hq,mul_zero]
      · rw [ev,← derivative_map,e,derivative_C_mul,map_mul,aeval_C]
        exact mul_ne_zero ((_root_.map_ne_zero _).mpr hb) (sep.aeval_derivative_ne_zero hq)
    rcases CharP.exists' W with h|⟨n,hn',hc⟩
    · apply aux ℚ
      intro q
      let M := nonZeroDivisors ℤ
      obtain ⟨b,hb,e⟩ := IsLocalization.integerNormalization_spec M q
      refine ⟨_,(b : ℚ),by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hb),e.trans ?_⟩
      rw [← smul_eq_C_mul]
      exact (Int.cast_smul_eq_zsmul ℚ b q).symm
    · let _ := ZMod.algebra W n
      apply aux (ZMod n)
      intro q
      have sur : Function.Surjective (algebraMap ℤ (ZMod n)) := by
        intro x
        exact ⟨x.val,by simp⟩
      obtain ⟨p,hp⟩ := Polynomial.map_surjective _ sur q
      exact ⟨p,1,one_ne_zero,by rw [hp,map_one,one_mul]⟩
  have evZ {A B : Type} [CommRing A] [CommRing B] (i : A →+* B) (a : A) (q : ℤ[X]) :
      aeval (i a) q = i (aeval a q) := by
    let j : A →ₐ[ℤ] B := { i with commutes' := by intro n; simp }
    exact aeval_algHom_apply j a q
  have descend (Ω T : Type) [Field Ω] [IsAlgClosed Ω] [CommRing T] [Nontrivial T]
      [Algebra Ω T] (h : (nilradical T).IsPrime) (z : T) (p : ℤ[X])
      (hp : aeval z p = 0) (hd : IsUnit (aeval z (derivative p))) :
      z ∈ Set.range (algebraMap Ω T) := by
    clear frame degrees grid marked obstruction neg missing
    let i := Ideal.Quotient.mk (nilradical T)
    let j := i.comp (algebraMap Ω T)
    let q := p.map (algebraMap ℤ Ω)
    have em : q.map j = p.map (algebraMap ℤ (T ⧸ nilradical T)) := by
      unfold q
      rw [Polynomial.map_map,Subsingleton.elim (j.comp (algebraMap ℤ Ω)) (algebraMap ℤ _)]
    have hq : q ≠ 0 := by
      intro e
      have hh := hd.map i
      erw [← evZ i,← eval_map_algebraMap,← derivative_map,← em,e,
        Polynomial.map_zero,derivative_zero,eval_zero] at hh
      exact not_isUnit_zero hh
    have hr : IsRoot (q.map j) (i z) := by
      erw [em,IsRoot,eval_map_algebraMap,evZ i,hp,map_zero]
    obtain ⟨b,hb⟩ := (IsAlgClosed.splits q).mem_range_of_isRoot hq hr
    let y := algebraMap Ω T b - z
    have hn : IsNilpotent y := by
      rw [← mem_nilradical,← Ideal.Quotient.eq_zero_iff_mem]
      change i (algebraMap Ω T b - z) = 0
      rw [map_sub,sub_eq_zero]
      exact hb
    have hz : aeval (algebraMap Ω T b) p = 0 := by
      rw [evZ]
      have hh : j (aeval b p) = j 0 := by erw [← evZ j,hb,evZ i,hp,map_zero,map_zero]
      rw [j.injective hh,map_zero]
    obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add (p.map (algebraMap ℤ T)) z y
    rw [derivative_map,eval_map_algebraMap,eval_map_algebraMap,eval_map_algebraMap,hp,
      show z + y = algebraMap Ω T b by unfold y; abel,hz] at hc
    have u := ((Commute.all c y).isNilpotent_mul_left hn).isUnit_add_left_of_commute hd
      (Commute.all _ _)
    have hy : y = 0 := u.mul_right_inj.mp (by rw [mul_zero]; linear_combination hc)
    exact ⟨b,sub_eq_zero.mp hy⟩
  have chart (K L Ω A : Type) [Field K] [Field L] [Algebra K L] [Field Ω]
      [IsAlgClosed Ω] [Algebra K Ω] [CommRing A] [IsDomain A] [Algebra L A]
      [Algebra K A] [IsScalarTower K L A] (a : L) (p : ℤ[X])
      (ha : a ∉ Set.range (algebraMap K L)) (hp : aeval a p = 0)
      (hd : aeval a (derivative p) ≠ 0) : ChartSplits K Ω A := by
    clear frame degrees grid marked obstruction neg missing
    let T := Ω ⊗[K] A
    have nr : ¬ IrreducibleSpace (PrimeSpectrum T) := by
      intro ht
      have h := (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical).mp ht
      let i : A →ₐ[K] T := Algebra.TensorProduct.includeRight
      let j := i.toRingHom.comp (algebraMap L A)
      obtain ⟨b,hb⟩ := descend Ω T h (j a) p (by rw [evZ,hp,map_zero])
        (by rw [evZ]; exact (isUnit_iff_ne_zero.mpr hd).map j)
      have notin : algebraMap L A a ∉ (Algebra.linearMap K A).range := by
        rintro ⟨k,hk⟩
        change algebraMap K A k = _ at hk
        rw [IsScalarTower.algebraMap_apply K L A] at hk
        exact ha ⟨k,(algebraMap L A).injective hk⟩
      obtain ⟨l,hl,e⟩ := Submodule.exists_dual_map_eq_bot_of_notMem notin inferInstance
      have h1 : l 1 = 0 := by
        apply (show l 1 ∈ (⊥ : Submodule K K) → l 1 = 0 from fun h => h)
        rw [← e]
        exact ⟨1,⟨1,map_one (algebraMap K A)⟩,rfl⟩
      change b ⊗ₜ[K] (1 : A) = (1 : Ω) ⊗ₜ[K] (algebraMap L A a) at hb
      have eq := congrArg (fun t => TensorProduct.rid K Ω (l.lTensor Ω t)) hb
      simp only [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,h1,zero_smul] at eq
      exact (smul_ne_zero hl one_ne_zero) eq.symm
    refine ⟨inferInstance,nr,?_⟩
    intro X Y _ _ π u v hu hv he
    have irr := (IrreducibleSpace.isIrreducible_univ _).image u hu.continuous.continuousOn
    rw [Set.image_univ] at irr
    obtain ⟨C,hC,hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ irr
    refine ⟨C,hC,fun h => nr ?_⟩
    have e : v ⁻¹' (π ⁻¹' C) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      apply hsub
      change v x ∈ π ⁻¹' Set.range u
      rw [he]
      exact Set.mem_range_self x
    exact (irreducibleSpace_def _).mpr ⟨Set.univ_nonempty,by have hp' := h.2.preimage hv; rw [e] at hp'; exact hp'⟩
  have orbit (K L Ω : Type) [Field K] [Field L] [Algebra K L] [Field Ω]
      [IsAlgClosed Ω] [Algebra K Ω] (a : L) (p : ℤ[X]) (ha : a ∉ Set.range (algebraMap K L))
      (hi : IsIntegral K a) (hp : aeval a p = 0) (hd : aeval a (derivative p) ≠ 0) :
      OrbitCharts K L Ω a p := by
    obtain ⟨S,hS⟩ := grid L a p hp hd
    refine ⟨ha,hi,hp,hd,⟨S,hS,marked L a p S hS⟩,?_,?_⟩
    · intro b
      have ne : pivot L b ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => MvPolynomial.X_ne_zero _
      have : IsDomain (Frames L b) := IsLocalization.Away.isDomain (S := Frames L b) ne
      exact chart K L Ω (Frames L b) a p ha hp hd
    · intro r b _ _ f hf
      have : IsDomain (Localization.Away f) := IsLocalization.Away.isDomain (S := Localization.Away f) hf
      exact chart K L Ω (Localization.Away f) a p ha hp hd
  have pos (K : Type) [Field K] (hn : ¬ ClosedConstants K) : Constructed K := by
    have h := missing K hn
    obtain ⟨a,p,ha,hp,hd⟩ := h
    refine ⟨a,p,IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a),?_⟩
    let L := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure K))
    let b := IntermediateField.AdjoinSimple.gen K a
    let j : L →+* AlgebraicClosure K := L.val.toRingHom
    apply orbit K L _ b p
    · rintro ⟨k,hk⟩
      exact ha ⟨k,congrArg j hk⟩
    · exact Algebra.IsIntegral.isIntegral _
    · apply j.injective
      rw [← evZ,map_zero]
      exact hp
    · intro h
      apply hd
      change aeval (j b) _ = _
      erw [evZ j,h,map_zero]
  have geom (k F B : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
      [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] :
      IsDomain (F ⊗[k] B) := by
    clear frame degrees grid marked obstruction neg missing evZ descend chart orbit pos
    have spec (b : B) (hb : b ≠ 0) : ∃ g : B →ₐ[k] k, g b ≠ 0 := by
      have j : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
      have ex : ∃ m : Ideal B, m.IsMaximal ∧ b ∉ m := by
        by_contra! h
        apply hb
        change b ∈ (⊥ : Ideal B)
        rw [← isJacobsonRing_iff_prime_eq.mp j _ Ideal.isPrime_bot]
        exact Ideal.mem_sInf.mpr fun m hm => h m hm.2
      obtain ⟨m,hm,hn⟩ := ex
      let _ : Field (B ⧸ m) := Ideal.Quotient.field m
      have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
      let φ : (B ⧸ m) →ₐ[k] k := IsAlgClosed.lift
      refine ⟨φ.comp (Ideal.Quotient.mkₐ k m),?_⟩
      intro he
      apply hn
      exact Ideal.Quotient.eq_zero_iff_mem.mp (φ.injective (he.trans (map_zero φ).symm))
    let l := Module.Free.chooseBasis k F
    let e := TensorProduct.equivFinsuppOfBasisLeft (N := B) l
    let ev (g : B →ₐ[k] k) := Algebra.TensorProduct.lift (AlgHom.id k F)
      ((Algebra.ofId k F).comp g) (fun _ _ => Commute.all _ _)
    have coord (g : B →ₐ[k] k) (t : F ⊗[k] B) (i) :
        g (e t i) = l.repr (ev g t) i := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx,hy]
      | tmul x y =>
        simp only [e,TensorProduct.equivFinsuppOfBasisLeft_apply_tmul,Finsupp.mapRange_apply,
          ev,Algebra.TensorProduct.lift_tmul,AlgHom.id_apply,AlgHom.comp_apply,Algebra.ofId_apply]
        rw [mul_comm,← Algebra.smul_def,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul,
          smul_eq_mul,mul_comm]
    have coeff (t : F ⊗[k] B) (ht : t ≠ 0) : ∃ i, e t i ≠ 0 := by
      by_contra! h
      exact ht (e.injective (by ext i; simp [h]))
    refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨?_,inferInstance⟩
    constructor
    intro x y he
    by_contra! hn
    obtain ⟨i,hi⟩ := coeff x hn.1
    obtain ⟨j,hj⟩ := coeff y hn.2
    obtain ⟨g,hg⟩ := spec _ (mul_ne_zero hi hj)
    rw [map_mul,coord,coord] at hg
    have eq := congrArg (ev g) he
    rw [map_mul,map_zero] at eq
    rcases mul_eq_zero.mp eq with h|h <;> simp [h] at hg
  refine ⟨frame,degrees,fun K _ => ⟨neg K,pos K⟩,?_,?_,?_⟩
  · intro k K _ _ _ _ Ω _ _ _ _ A _ _ _ P hP
    clear frame degrees grid marked obstruction neg missing evZ descend chart orbit pos
    have := hP.1.1
    let i : A →ₐ[k] K ⊗[k] A := Algebra.TensorProduct.includeRight
    let Q := P.comap i
    have : Q.IsPrime := Ideal.comap_isPrime _ _
    have := geom k K (A ⧸ Q)
    let e := Algebra.TensorProduct.tensorQuotientEquiv (R := k) K A K Q
    have dom : IsDomain ((K ⊗[k] A) ⧸ Q.map i) := e.symm.toMulEquiv.isDomain
    have pr := (Ideal.Quotient.isDomain_iff_prime (Q.map i)).mp dom
    have le : Q.map i ≤ P := Ideal.map_le_iff_le_comap.mpr le_rfl
    have eq := le.antisymm (hP.2 ⟨pr,bot_le⟩ le)
    rw [← eq]
    have := geom k Ω (A ⧸ Q)
    let g := Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[K] Ω) e.symm
    let t := Algebra.TensorProduct.cancelBaseChange (R := k) (S := K) K Ω (A ⧸ Q)
    exact (g.trans t).toMulEquiv.isDomain
  · intro K _ _
    apply pos
    rintro ⟨k,_,_,⟨j⟩⟩
    exact @_root_.not_finite k inferInstance (Finite.of_injective j j.injective)
  · clear frame degrees grid marked obstruction neg missing evZ descend chart pos geom
    refine orbit ℝ ℂ ℂ Complex.I (X^2+1) ?_ (Algebra.IsIntegral.isIntegral _) ?_ ?_
    · rintro ⟨x,h⟩
      simpa using congrArg Complex.im h
    · simp [Complex.I_sq]
    · simp [derivative_pow,Complex.I_ne_zero]
      rw [show (2 : ℤ[X]) = 1 + 1 by norm_num,map_add,map_one]
      norm_num
