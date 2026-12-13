import OMAStatements.S_mo_275245
import Mathlib

-- Problem: mo-275245
-- Upstream: https://mathoverflow.net/questions/275245
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_275245
namespace OMA.Aux_mo_275245
variable {A B D G : Type} {C : A → A → A → Prop} {E : B → B → B → Prop}
  {H : D → D → D → Prop} [AddCommGroup G]

lemma scale (z : ℤ) (g : G) : zsmulGroup z g = z • g := by
  have hn (n : ℕ) : nsmulGroup n g = n • g := by
    induction n with
    | zero => simp [nsmulGroup]
    | succ n ih => rw [nsmulGroup, ih, succ_nsmul]
  cases z <;> simp [zsmulGroup, hn, negSucc_zsmul]

variable (p : A → G) (hp : ∀ a b c, C a b c → p c = p a + p b)

lemma lc (a : A) : k0Lift p hp (k0Class a) = p a := by
  change evalFree p [(1,a)] = _
  simp [evalFree, scale]

lemma la (x y : K0 A C) : k0Lift p hp (k0Add x y) = k0Lift p hp x + k0Lift p hp y := by
  refine Quot.inductionOn x fun l => Quot.inductionOn y fun m => ?_
  change evalFree p (l ++ m) = evalFree p l + evalFree p m
  induction l <;> simp_all only [List.nil_append, List.cons_append, evalFree, zero_add, add_assoc]

lemma ln (x : K0 A C) : k0Lift p hp (k0Neg x) = -k0Lift p hp x := by
  refine Quot.inductionOn x fun l => ?_
  change evalFree p (negFree l) = -evalFree p l
  induction l <;> simp_all [negFree, evalFree, scale, add_comm]

lemma lz : k0Lift p hp k0Zero = 0 := rfl

lemma sep {x y : K0 A C} (h : ∀ (T : Type) [AddCommGroup T] (q : A → T)
    (hq : ∀ a b c, C a b c → q c = q a + q b), k0Lift q hq x = k0Lift q hq y) : x = y := by
  revert h
  refine Quot.inductionOn x fun l => Quot.inductionOn y fun m => ?_
  exact fun e => Quot.sound e

instance : Zero (K0 A C) := ⟨k0Zero⟩
instance : Add (K0 A C) := ⟨k0Add⟩
instance : Neg (K0 A C) := ⟨k0Neg⟩
instance group : AddCommGroup (K0 A C) where
  add := k0Add
  zero := k0Zero
  neg := k0Neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by apply sep; intros; simp only [show (· + ·) = @k0Add A C from rfl, la, add_assoc]
  add_comm a b := by apply sep; intros; simp only [show (· + ·) = @k0Add A C from rfl, la, add_comm]
  zero_add a := by apply sep; intros; simp only [show (· + ·) = @k0Add A C from rfl, show (0 : K0 A C) = k0Zero from rfl, la, lz]; simp
  add_zero a := by apply sep; intros; simp only [show (· + ·) = @k0Add A C from rfl, show (0 : K0 A C) = k0Zero from rfl, la, lz]; simp
  neg_add_cancel a := by apply sep; intros; simp only [show (· + ·) = @k0Add A C from rfl, show (0 : K0 A C) = k0Zero from rfl, la, ln, lz]; simp

def liftH : K0 A C →+ G where
  toFun := k0Lift p hp
  map_zero' := rfl
  map_add' := la p hp

lemma gen (a : A) : liftH p hp (k0Class a) = p a := lc p hp a

lemma rel (a b c : A) (h : C a b c) :
    k0Class (Cone := C) c = k0Class a + k0Class b := by
  change _ = k0Add _ _
  apply sep
  intro T _ q hq
  rw [la, lc, lc, lc, hq a b c h]

lemma shift (s : A → A) (z : A) (hz : C z z z) (hs : ∀ a, C a (s a) z) (a : A) :
    k0Class (Cone := C) (s a) = -k0Class a := by
  have e := rel _ _ _ hz
  have h := rel _ _ _ (hs a)
  have ez : k0Class (Cone := C) z = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
  exact eq_neg_of_add_eq_zero_right (h.symm.trans ez)

lemma ind {P : K0 A C → Prop} (z : P 0) (g : ∀ a, P (k0Class a))
    (ad : ∀ x y, P x → P y → P (x+y)) (ng : ∀ x, P x → P (-x)) (u : K0 A C) : P u := by
  refine Quot.inductionOn u fun l => ?_
  induction l with
  | nil => exact z
  | cons a l ih =>
    obtain ⟨c,a⟩ := a
    have e : Quot.mk (K0Rel A C) ((c,a)::l) =
        c • k0Class (Cone := C) a + (show K0 A C from Quot.mk (K0Rel A C) l) := by
      apply sep (C := C)
      intro T _ q hq
      change evalFree q ((c,a)::l) = liftH q hq _
      rw [evalFree, scale, map_add, map_zsmul, gen]
      rfl
    rw [e]
    apply ad _ _ _ ih
    have hn (n : ℕ) : P (n • k0Class a) := by
      induction n with
      | zero => simpa using z
      | succ n ih => rw [succ_nsmul]; exact ad _ _ ih (g a)
    cases c with
    | ofNat n => simpa using hn n
    | negSucc n => simpa [negSucc_zsmul] using ng _ (hn (n+1))


lemma hext (f g : K0 A C →+ G) (h : ∀ a, f (k0Class a) = g (k0Class a)) : f = g := by
  ext x
  induction x using ind with
  | z => simp
  | g a => exact h a
  | ad x y hx hy => simp [hx, hy]
  | ng x hx => simp [hx]

lemma bil (f : A → B → D)
    (l : ∀ a b c, C a b c → ∀ x, H (f a x) (f b x) (f c x))
    (r : ∀ a x y z, E x y z → H (f a x) (f a y) (f a z)) :
    ∃ t : K0 A C →+ K0 B E →+ K0 D H, ∀ a b, t (k0Class a) (k0Class b) = k0Class (f a b) := by
  let m (a : A) : K0 B E →+ K0 D H := liftH (fun b => k0Class (f a b))
    (fun x y z h => rel _ _ _ (r a x y z h))
  have hm (a b : _) : m a (k0Class b) = k0Class (f a b) := gen _ _ _
  have e : ∀ a b c, C a b c → m c = m a + m b := by
    intro a b c h
    apply hext
    intro x
    rw [AddMonoidHom.add_apply, hm, hm, hm]
    exact rel _ _ _ (l a b c h x)
  exact ⟨liftH m e, fun a b => by rw [gen, hm]⟩

lemma ns (n : ℕ) (x : K0 A C) : k0Nsmul n x = n • x := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih => rw [k0Nsmul, ih, succ_nsmul]; rfl

lemma completion [AddCommMonoid A] (hc : ∀ a b, C a b (a+b))
    (hi : Function.Injective p) (hd : ∀ v, ∃ a b, v = p a - p b)
    (ha : ∀ a b c, C a b c → p c = p a + p b) :
    ∃ (t : K0 A C → G) (s : G → K0 A C), (∀ x, s (t x) = x) ∧
      (∀ y, t (s y) = y) ∧ ∀ a, t (k0Class a) = p a := by
  let t := liftH p ha
  have ht (a) : t (k0Class a) = p a := gen _ _ _
  have rep (x : K0 A C) : ∃ a b, x = k0Class a - k0Class b := by
    induction x using ind with
    | z => exact ⟨0,0,(sub_self _).symm⟩
    | g a => exact ⟨a+a,a, by rw [rel _ _ _ (hc a a), add_sub_cancel_right]⟩
    | ad x y hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      exact ⟨a+c,b+d,by rw [rel _ _ _ (hc a c), rel _ _ _ (hc b d)]; abel⟩
    | ng x hx =>
      obtain ⟨a,b,rfl⟩ := hx
      exact ⟨b,a,neg_sub _ _⟩
  have inj : Function.Injective t := by
    apply (injective_iff_map_eq_zero t).2
    intro x h
    obtain ⟨a,b,rfl⟩ := rep x
    rw [map_sub, ht, ht, sub_eq_zero] at h
    rw [hi h, sub_self]
  have sur : Function.Surjective t := by
    intro v
    obtain ⟨a,b,rfl⟩ := hd v
    exact ⟨k0Class a - k0Class b, by rw [map_sub, ht, ht]⟩
  let e := Equiv.ofBijective t ⟨inj,sur⟩
  exact ⟨t,e.symm,e.left_inv,e.right_inv,ht⟩

lemma sn (n : ℕ) (f : Fin n → ℕ) : sumFinNat n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => rw [sumFinNat, ih, Fin.sum_univ_castSucc]; rfl

lemma si (n : ℕ) (f : Fin n → ℤ) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_castSucc]; rfl


lemma system (r : ℕ) :
    IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro F A B C h i
    unfold VecCone at h
    simp only [matApply, sn, h, mul_add, Finset.sum_add_distrib]
  · intro F G H h x i
    unfold MatCone at h
    simp only [matApply, sn, h, add_mul, Finset.sum_add_distrib]
  · intro x
    funext i
    simp [matApply, sn, matId]
  · intro F G x
    funext i
    simp only [matApply, matComp, sn, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  · intro F G H X h i j
    unfold MatCone at h
    simp only [matComp, sn, h, add_mul, Finset.sum_add_distrib]
  · intro F X Y Z h i j
    unfold MatCone at h
    simp only [matComp, sn, h, mul_add, Finset.sum_add_distrib]

lemma az (f : A → A) [AddCommGroup A] (hf : ∀ x y, f (x+y) = f x + f y) : f 0 = 0 := by
  simpa using (hf 0 0).symm

end OMA.Aux_mo_275245
open OMA.Aux_mo_275245

theorem OMA.solution : type_of% @OMA.S_mo_275245.main := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro A B _ _ d e f hd he hf
    have dz := az d hd
    have ez := az e he
    have fz : f 0 = 0 := by simpa using (hf 0 0).symm
    simp only [coneDiff, Prod.mk.injEq, he, ← add_assoc]
    constructor
    · intro h
      exact ⟨fun a => (h (a,0)).1, fun b => by simpa [dz, fz, ez] using (h (0,b)).2,
        fun a => by simpa [ez] using (h (a,0)).2⟩
    · rintro ⟨h,k,l⟩ p
      simp [h,k,l]
  · intro A _ d hd p
    simp [coneDiff, coneIdHomotopy, az d hd, add_left_comm]
  · intro A C
    refine ⟨fun x y z => add_assoc x y z, fun x y => add_comm x y,
      fun x => ⟨zero_add x, neg_add_cancel x⟩, fun a b c h => rel a b c h,
      fun s z hz hs a => shift s z hz hs a, ?_⟩
    intro G _ p hp
    refine ⟨lc p hp, la p hp, ?_⟩
    intro q hq ha _ hz u
    let m : K0 A C →+ G := ⟨⟨q,hz⟩,ha⟩
    have e : m = liftH p hp := hext _ _ fun a => (hq a).trans (gen p hp a).symm
    exact DFunLike.congr_fun e u
  · intro A B C E f i m h
    obtain ⟨hr,hl,hi,hm,ml,mr⟩ := h
    obtain ⟨t,ht⟩ := bil f hl hr
    obtain ⟨u,hu⟩ := bil m (fun a b c h x => ml a b c x h) mr
    have unit (x : K0 A C) : t (k0Class i) x = x := by
      induction x using ind <;> simp_all only [map_zero, map_add, map_neg]
    refine ⟨fun a => t a, fun a => u a, ht, hu, fun a => map_add (t a),
      fun a b x => DFunLike.congr_fun (map_add t a b) x, unit, ?_, ?_, ?_⟩
    · intro a b x
      change t (u a b) x = t a (t b x)
      induction a using ind with
      | z => simp
      | ad a c ha hc => simp [ha,hc]
      | ng a ha => simp [ha]
      | g a =>
        induction b using ind with
        | z => simp
        | ad b c hb hc => simp [hb,hc]
        | ng b hb => simp [hb]
        | g b =>
          rw [hu]
          induction x using ind with
          | z => simp
          | ad x y hx hy => simp [hx,hy]
          | ng x hx => simp [hx]
          | g x => rw [ht,ht,ht,hm]
    · intro s z hz hs x
      change t (k0Class s) x = -x
      induction x using ind with
      | z => simp
      | ad x y hx hy => simp [hx,hy, add_comm]
      | ng x hx => simp [hx]
      | g x => rw [ht]; exact shift (f s) z hz hs x
    · intro x hx n hn e
      apply hx n hn
      rw [ns] at e ⊢
      have v := DFunLike.congr_fun (congrArg t e) x
      change t (n • k0Class i) x = t 0 x at v
      change n • x = 0
      simpa [unit] using v

  · intro r
    refine ⟨system r, ?_⟩
    obtain ⟨v,w,vw,wv,hv⟩ := completion (C := VecCone r)
      (fun a i => (a i : ℤ)) (fun _ _ _ => rfl)
      (by intro a b h; funext i; exact Int.ofNat_inj.mp <| congrFun h i)
      (by
        intro x
        refine ⟨fun i => (x i).toNat, fun i => (-x i).toNat, ?_⟩
        funext i
        simp only [Pi.sub_apply]
        omega)
      (by intro a b c h; funext i; simp [h i])
    obtain ⟨m,n,mn,nm,hm⟩ := completion (C := MatCone r)
      (fun a i j => (a i j : ℤ)) (fun _ _ _ _ => rfl)
      (by intro a b h; funext i j; exact Int.ofNat_inj.mp <| congrFun (congrFun h i) j)
      (by
        intro x
        refine ⟨fun i j => (x i j).toNat, fun i j => (-x i j).toNat, ?_⟩
        funext i j
        simp only [Pi.sub_apply]
        omega)
      (by intro a b c h; funext i j; simp [h i j])
    refine ⟨v,w,m,n,vw,wv,mn,nm,?_,?_⟩
    · intro M x
      rw [hv,hm,hv]
      funext i
      simp [matApply, matVecInt, sn, si]
    · intro M N
      rw [hm,hm,hm]
      funext i j
      simp [matComp, matMulInt, sn, si]
  · let C : Unit → Unit → Unit → Prop := fun _ _ _ => True
    let E : Unit → Unit → Unit → Prop := fun _ _ _ => False
    refine ⟨Unit, Unit, C, E, fun _ x => x, (), fun _ _ => (), ?_, ?_, ?_⟩
    · simp [IsExactEndoSystem, C, E]
    · intro x
      change x = 0
      induction x using ind with
      | z => rfl
      | g a =>
        have e := rel (C := C) a a a trivial
        exact add_left_cancel (e.symm.trans (add_zero _).symm)
      | ad x y hx hy => simp [hx,hy]
      | ng x hx => simp [hx]
    · intro h
      let p : Unit → ℤ := fun _ => 1
      have hp : ∀ a b c, E a b c → p c = p a + p b := fun _ _ _ h => False.elim h
      have e := congrArg (k0Lift p hp) h
      rw [lc, lz] at e
      exact one_ne_zero e
