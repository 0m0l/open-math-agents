import OMAStatements.S_mo_154628

/-!
# A recursive presentation by block elimination

Source https://mathoverflow.net/questions/154628 by Floresza.

Background and related methods include H. Holm, *K-groups for rings
of finite Cohen–Macaulay type*, Z. Flores, *G-groups of Cohen–Macaulay
rings with n-cluster tilting objects*, and L. N. Vaserstein, *On the
Whitehead determinant for semi-local rings*. In particular one must
take care with small residue fields when comparing with stable K₁.

Here we compute directly in the unstabilized automorphism group. Use
the separated split to give global coordinates. There is just one
nontrivial interchange in multiplying two coordinate expressions.
It produces the transfer relation as well as two substitutions by
automorphisms in the off-diagonal groups. These substitutions are
invisible in the coinvariants. We construct the two inverse maps to
verify the completeness of the resulting presentation.
-/

namespace SplitAut
open OMA.S_mo_154628 Multiplicative
noncomputable section
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

theorem separated_of_local [IsLocalRing (Module.End R X)]
    (hn : ∀ (x : Y →ₗ[R] X) (y : X →ₗ[R] Y), x.comp y ≠ LinearMap.id) :
    Separated R X Y := by
  intro x y
  let z : Module.End R X := x.comp y
  have h : IsUnit (1+z + -z) := by simp
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with hu|hu
  · exact (Module.End.isUnit_iff _).mp hu
  have hi : IsUnit z := by simpa using hu.neg
  obtain ⟨w,hw⟩ := hi.exists_right_inv
  exact (hn x (y.comp w) hw).elim

abbrev Aut (R X Y : Type*) [Ring R] [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] := (X × Y) ≃ₗ[R] (X × Y)

def upper (x : Y →ₗ[R] X) : Aut R X Y where
  toFun z := (z.1 + x z.2,z.2)
  invFun z := (z.1 - x z.2,z.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  map_add' := by intro z w; simp; abel
  map_smul' := by intro r z; simp [smul_add]

def lower (y : X →ₗ[R] Y) : Aut R X Y where
  toFun z := (z.1,y z.1 + z.2)
  invFun z := (z.1,z.2 - y z.1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  map_add' := by intro z w; simp; abel
  map_smul' := by intro r z; simp [smul_add]

def diag (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) : Aut R X Y := a.prodCongr b

def form (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) :=
  lower y * diag a b * upper x

variable (a c : X ≃ₗ[R] X) (b d : Y ≃ₗ[R] Y)
  (x v : Y →ₗ[R] X) (y w : X →ₗ[R] Y)

theorem form_apply (m : X) (n : Y) :
    form a b x y (m,n) = (a (m + x n),y (a (m + x n)) + b n) := rfl

theorem unique_form (h : form a b x y = form c d v w) :
    a = c ∧ b = d ∧ x = v ∧ y = w := by
  have he (m : X) (n : Y) := DFunLike.congr_fun h (m,n)
  simp only [form_apply,Prod.mk.injEq] at he
  have ha : a = c := by ext m; simpa using (he m 0).1
  subst c
  have hx : x = v := by ext n; exact a.injective (by simpa using (he 0 n).1)
  subst v
  have hy : y = w := by ext m; simpa using (he (a.symm m) 0).2
  subst w
  exact ⟨rfl,by ext n; exact add_left_cancel (he 0 n).2,rfl,rfl⟩

theorem upper_add : upper (x+v) = upper x * upper v := by
  ext z
  · change z.1 + (x z.2 + v z.2) = z.1 + v z.2 + x z.2
    abel
  · rfl

theorem lower_add : lower (y+w) = lower y * lower w := by
  ext z
  · rfl
  · change y z.1 + w z.1 + z.2 = y z.1 + (w z.1 + z.2)
    abel

theorem diag_mul : diag (a*c) (b*d) = diag a b * diag c d := by ext <;> rfl

theorem diag_up : diag a b * upper x = upper (act a b x) * diag a b := by
  ext z
  · change a (z.1 + x z.2) = a z.1 + a (x (b.symm (b z.2)))
    simp
  · rfl

theorem diag_lo : diag a b * lower y = lower (act b a y) * diag a b := by
  ext z
  · rfl
  · change b (y z.1 + z.2) = b (y (a.symm (a z.1))) + b z.2
    simp

end

/-! ## Existence of a triangular decomposition -/

noncomputable section
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

def top (g : Aut R X Y) := (LinearMap.fst R X Y).comp (g.toLinearMap.comp (LinearMap.inl R X Y))
def right (g : Aut R X Y) := (LinearMap.fst R X Y).comp (g.toLinearMap.comp (LinearMap.inr R X Y))
def left (g : Aut R X Y) := (LinearMap.snd R X Y).comp (g.toLinearMap.comp (LinearMap.inl R X Y))
def bot (g : Aut R X Y) := (LinearMap.snd R X Y).comp (g.toLinearMap.comp (LinearMap.inr R X Y))

theorem block (g : Aut R X Y) (m : X) (n : Y) :
    g (m,n) = (top g m + right g n, left g m + bot g n) := by
  rw [show (m,n) = (m,(0:Y)) + ((0:X),n) by simp,map_add]
  rfl

theorem top_comp (h : Separated R X Y) (g : Aut R X Y) :
    Function.Bijective (top g ∘ top g.symm) := by
  have he : top g ∘ top g.symm = fun m => m + (-right g) (left g.symm m) := by
    funext m
    have hm := congrArg Prod.fst (g.apply_symm_apply (m,0))
    change (g (top g.symm m,left g.symm m)).1 = m at hm
    rw [block] at hm
    simp only [Function.comp_apply,LinearMap.neg_apply]
    exact (eq_sub_of_add_eq hm).trans (sub_eq_add_neg _ _)
  rw [he]
  exact h _ _

theorem top_bijective (h : Separated R X Y) (g : Aut R X Y) :
    Function.Bijective (top g) :=
  ⟨fun _ _ he => (top_comp h g.symm).1 (congrArg (top g.symm) he),
   fun m => by obtain ⟨n,hn⟩ := (top_comp h g).2 m; exact ⟨top g.symm n,hn⟩⟩

theorem exists_form (h : Separated R X Y) (g : Aut R X Y) :
    ∃ a b x y, g = form a b x y := by
  let a := LinearEquiv.ofBijective (top g) (top_bijective h g)
  let x := a.symm.toLinearMap.comp (right g)
  let y := (left g).comp a.symm.toLinearMap
  let e := bot g - y.comp (right g)
  have he (m : X) (n : Y) :
      g (m,n) = (a (m + x n), y (a (m + x n)) + e n) := by
    rw [block]
    have h₁ : a (m+x n) = top g m + right g n := by
      rw [map_add]
      exact congrArg (fun t => top g m + t) (a.apply_symm_apply _)
    rw [h₁,map_add,show y (top g m) = left g m from
      congrArg (left g) (a.symm_apply_apply m)]
    show (_,_) = (_,left g m + y (right g n) + (bot g n - y (right g n)))
    congr 1
    abel
  have hz (n : Y) : g (-x n,n) = (0,e n) := by rw [he]; simp
  have hb : Function.Bijective e := by
    constructor
    · intro n k hk
      exact congrArg Prod.snd (g.injective ((hz n).trans (by rw [hk,hz])))
    · intro t
      obtain ⟨⟨m,n⟩,hm⟩ := g.surjective (0,t)
      rw [he,Prod.mk.injEq] at hm
      exact ⟨n,by simpa [hm.1] using hm.2⟩
  refine ⟨a,LinearEquiv.ofBijective e hb,x,y,?_⟩
  apply LinearEquiv.ext
  rintro ⟨m,n⟩
  exact he m n

end

/-! ## Exchanging an upper and a lower shear -/

noncomputable section
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

variable (a c p : X ≃ₗ[R] X) (b d q : Y ≃ₗ[R] Y)
  (x v : Y →ₗ[R] X) (y w : X →ₗ[R] Y)

theorem pivots (h : Separated R X Y) :
    ∃ (p : X ≃ₗ[R] X) (q : Y ≃ₗ[R] Y),
      (∀ m, p m = m + x (y m)) ∧ (∀ n, q n = n + y (x n)) := by
  let u := LinearMap.id + x.comp y
  let p : X ≃ₗ[R] X := LinearEquiv.ofBijective u (h x y)
  let v : Module.End R Y := 1 + y.comp x
  have hx (n : Y) : p (x n) = x (v n) := (map_add x n (y (x n))).symm
  have hy (m : X) : v (y m) = y (p m) := (map_add y m (x (y m))).symm
  have hv : Function.Bijective v := by
    constructor
    · intro n k he
      have hm := p.injective ((hx n).trans ((congrArg x he).trans (hx k).symm))
      change n + y (x n) = k + y (x k) at he
      rw [hm] at he
      exact add_right_cancel he
    · intro n
      refine ⟨n-y (p.symm (x n)),?_⟩
      rw [map_sub,hy,p.apply_symm_apply]
      exact add_sub_cancel_right n (y (x n))
  exact ⟨p,LinearEquiv.ofBijective v hv,fun _ => rfl,fun _ => rfl⟩

theorem interchange (hp : ∀ m, p m = m + x (y m)) (hq : ∀ n, q n = n + y (x n)) :
    upper x * lower y = form p q⁻¹ (act p.symm 1 x) (act 1 p y) := by
  have hi (n : Y) : y (p.symm (x n)) + q.symm n = n := by
    apply q.injective
    have hy (m : X) : q (y m) = y (p m) := by rw [hq,hp,map_add]
    rw [map_add,hy,p.apply_symm_apply,q.apply_symm_apply,hq n,add_comm]
  apply LinearEquiv.ext
  rintro ⟨m,n⟩
  change (m + x (y m + n),y m+n) =
    (p (m+p.symm (x n)),y (p.symm (p (m+p.symm (x n)))) + q.symm n)
  rw [p.symm_apply_apply,map_add y,add_assoc (y m),hi,map_add p,p.apply_symm_apply,hp,map_add x,
    add_assoc]

theorem up_diag :
    upper x * diag a b = diag a b * upper (act a.symm b.symm x) := by
  ext z
  · change a z.1 + x (b z.2) = a (z.1 + a.symm (x (b z.2)))
    simp
  · rfl

theorem form_mul (hp : ∀ m, p m = m + x (w m)) (hq : ∀ n, q n = n + w (x n)) :
    form a b x y * form c d v w =
    form (a*p*c) (b*q⁻¹*d) (act c.symm d.symm (act p.symm 1 x) + v)
      (y + act b a (act 1 p w)) := by
  have hs := interchange p q x w hp hq
  unfold form at *
  rw [lower_add,diag_mul,diag_mul,upper_add]
  simp only [mul_assoc]
  rw [← mul_assoc (upper x) (lower w),hs]
  simp only [mul_assoc]
  rw [← mul_assoc (diag a b) (lower _),diag_lo,← mul_assoc (upper _) (diag c d),up_diag]
  simp only [mul_assoc]

end

/-! ## Finite families including repeated summands -/

noncomputable section
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

theorem sep_symm (h : Separated R X Y) : Separated R Y X := by
  intro y x
  obtain ⟨p,q,_,hq⟩ := pivots x y h
  rw [show (fun n => n + y (x n)) = ⇑q from funext (fun n => (hq n).symm)]
  exact q.bijective

theorem sep_local_pair [IsLocalRing (Module.End R X)] [IsLocalRing (Module.End R Y)]
    (hn : ¬ Nonempty (X ≃ₗ[R] Y)) : Separated R X Y := by
  apply separated_of_local
  intro x y he
  let e : Module.End R Y := y.comp x
  have hy (m : X) : x (y m) = m := DFunLike.congr_fun he m
  have h : IsUnit (e + (1-e)) := by simp
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with hu|hu
  · have hi : y.comp x = LinearMap.id := by
      ext n
      apply ((Module.End.isUnit_iff e).mp hu).1
      change y (x (y (x n))) = y (x n)
      rw [hy]
    exact hn ⟨LinearEquiv.ofLinearMap y x hi he⟩
  · have hz (m : X) : y m = 0 := by
      apply ((Module.End.isUnit_iff (1-e)).mp hu).1
      rw [map_zero]
      change y m - y (x (y m)) = 0
      rw [hy,sub_self]
    apply (one_ne_zero : (1 : Module.End R X) ≠ 0)
    ext m
    exact (hy m).symm.trans (by rw [hz,map_zero]; rfl)

variable {ι : Type*} (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

theorem sep_sum (h : ∀ i, Separated R X (M i)) (f : ∀ i, M i →ₗ[R] X)
    (g : ∀ i, X →ₗ[R] M i) (s : Finset ι) :
    Function.Bijective (fun m => m + ∑ i ∈ s, f i (g i m)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,add_zero]; exact Function.bijective_id
  | @insert i s hi ih =>
    let u : Module.End R X := 1 + ∑ j ∈ s, (f j).comp (g j)
    have hu (m : X) : u m = m + ∑ j ∈ s, f j (g j m) := by
      simp [u,LinearMap.sum_apply]
    have hb : Function.Bijective u := by simp_rw [← hu] at ih; exact ih
    let a := LinearEquiv.ofBijective u hb
    have hm := (h i) (a.symm.toLinearMap.comp (f i)) (g i)
    have he : (fun m => m + ∑ j ∈ insert i s, f j (g j m)) =
        a ∘ (fun m => m + (a.symm.toLinearMap.comp (f i)) (g i m)) := by
      funext m
      rw [Function.comp_apply,map_add,Finset.sum_insert hi]
      change _ = a m + a (a.symm (f i (g i m)))
      rw [a.apply_symm_apply,show a m = _ from hu m]
      abel
    rw [he]
    exact a.bijective.comp hm

theorem sep_pi [Fintype ι] (h : ∀ i, Separated R X (M i)) :
    Separated R X (∀ i, M i) := by
  classical
  intro x y
  have ha := sep_sum M h (fun i => x.comp (LinearMap.single R M i))
    (fun i => (LinearMap.proj i).comp y) Finset.univ
  simp only [LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.single_apply,
    ← map_sum,LinearMap.sum_single_apply] at ha
  exact ha

theorem sep_blocks [Fintype ι] {κ : Type*} [Fintype κ]
    (N : κ → Type*) [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    [∀ i, IsLocalRing (Module.End R (M i))] [∀ j, IsLocalRing (Module.End R (N j))]
    (hn : ∀ i j, ¬ Nonempty (M i ≃ₗ[R] N j)) :
    Separated R (∀ i, M i) (∀ j, N j) :=
  sep_symm (sep_pi M fun i => sep_symm (sep_pi N fun j => sep_local_pair (hn i j)))

end

/-! ## Characters of the product and the proposed relations -/

noncomputable section
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

variable {C : Type*} [CommGroup C] (f : Blocks R X Y →* C)

def D (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) := f (coordinates a b 0 0)
def U (x : Y →ₗ[R] X) := f (coordinates 1 1 x 0)
def L (y : X →ₗ[R] Y) := f (coordinates 1 1 0 y)

theorem coord_mul (a c : X ≃ₗ[R] X) (b d : Y ≃ₗ[R] Y) (x v : Y →ₗ[R] X) (y w : X →ₗ[R] Y) :
    coordinates a b x y * coordinates c d v w = coordinates (a*c) (b*d) (x+v) (y+w) := rfl

theorem eval (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) :
    f (coordinates a b x y) = D f a b * U f x * L f y := by
  simp only [D,U,L,← map_mul,coord_mul,mul_one,zero_add,add_zero]

theorem D_mul (a c : X ≃ₗ[R] X) (b d : Y ≃ₗ[R] Y) :
    D f (a*c) (b*d) = D f a b * D f c d := by
  simp only [D,← map_mul,coord_mul,zero_add]

theorem U_add (x v : Y →ₗ[R] X) : U f (x+v) = U f x * U f v := by
  simp only [U,← map_mul,coord_mul,mul_one,zero_add]

theorem L_add (y w : X →ₗ[R] Y) : L f (y+w) = L f y * L f w := by
  simp only [L,← map_mul,coord_mul,mul_one,zero_add]

structure Respects : Prop where
  up (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) : U f (act a b x) = U f x
  lo (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (y : X →ₗ[R] Y) : L f (act b a y) = L f y
  tr (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y)
    (ha : ∀ m, a m = m + x (y m)) (hb : ∀ n, b n = n + y (x n)) : D f a b⁻¹ = 1

theorem respects_iff :
    Respects f ↔ relations R X Y ≤ (Abelianization.lift f).ker := by
  rw [relations,Subgroup.closure_le]
  constructor
  · rintro h z hz
    change Relation z at hz
    cases hz with
    | upper a b x =>
      rw [SetLike.mem_coe,MonoidHom.mem_ker,Abelianization.lift_apply_of]
      change U f (act a b x - x) = 1
      apply mul_right_cancel (b := U f x)
      rw [← U_add,sub_add_cancel,h.up,one_mul]
    | lower a b y =>
      rw [SetLike.mem_coe,MonoidHom.mem_ker,Abelianization.lift_apply_of]
      change L f (act b a y - y) = 1
      apply mul_right_cancel (b := L f y)
      rw [← L_add,sub_add_cancel,h.lo,one_mul]
    | transfer x y a b ha hb =>
      rw [SetLike.mem_coe,MonoidHom.mem_ker,Abelianization.lift_apply_of]
      exact h.tr x y a b ha hb
  · intro h
    have hh (v : Blocks R X Y) (hv : Relation (Abelianization.of v)) : f v = 1 :=
      (Abelianization.lift_apply_of f v).symm.trans (MonoidHom.mem_ker.mp (h hv))
    constructor
    · intro a b x
      have hu : U f (act a b x - x) = 1 := hh _ (.upper a b x)
      calc U f (act a b x) = U f ((act a b x - x) + x) := by rw [sub_add_cancel]
           _ = U f x := by rw [U_add,hu,one_mul]
    · intro a b y
      have hl : L f (act b a y - y) = 1 := hh _ (.lower a b y)
      calc L f (act b a y) = L f ((act b a y - y) + y) := by rw [sub_add_cancel]
           _ = L f y := by rw [L_add,hl,one_mul]
    · exact fun x y a b ha hb => hh _ (.transfer x y a b ha hb)

end

/-! ## Descent to the automorphism group -/

noncomputable section
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

def assemble (z : Blocks R X Y) : Aut R X Y :=
  form z.1.1 z.1.2 z.2.1.toAdd z.2.2.toAdd

theorem assembles (h : Separated R X Y) : Function.Bijective (@assemble R X Y _ _ _ _ _) := by
  constructor
  · rintro ⟨⟨a,b⟩,x,y⟩ ⟨⟨c,d⟩,v,w⟩ he
    obtain ⟨ha,hb,hx,hy⟩ := unique_form a c b d x.toAdd v.toAdd y.toAdd w.toAdd he
    exact Prod.ext (Prod.ext ha hb) (Prod.ext (congrArg ofAdd hx) (congrArg ofAdd hy))
  · intro g
    obtain ⟨a,b,x,y,he⟩ := exists_form h g
    exact ⟨coordinates a b x y,he.symm⟩

def factor (h : Separated R X Y) : Blocks R X Y ≃ Aut R X Y :=
  Equiv.ofBijective assemble (assembles h)

variable {C : Type*} [CommGroup C] {f : Blocks R X Y →* C} (h : Separated R X Y)

def reduce (f : Blocks R X Y →* C) (g : Aut R X Y) := f ((factor h).symm g)

theorem reduce_form (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) :
    reduce h f (form a b x y) = f (coordinates a b x y) :=
  congrArg f ((factor h).symm_apply_apply (coordinates a b x y))

theorem reduce_mul (hf : Respects f) (g k : Aut R X Y) :
    reduce h f (g*k) = reduce h f g * reduce h f k := by
  obtain ⟨a,b,x,y,rfl⟩ := exists_form h g
  obtain ⟨c,d,v,w,rfl⟩ := exists_form h k
  obtain ⟨p,q,hp,hq⟩ := pivots x w h
  rw [form_mul a c p b d q x v y w hp hq]
  simp only [reduce_form,eval,D_mul,U_add,L_add,hf.up,hf.lo,hf.tr x w p q hp hq,mul_one]
  ac_rfl

def descend (hf : Respects f) : Aut R X Y →* C where
  toFun := reduce h f
  map_mul' := reduce_mul h hf
  map_one' := by
    have hi := reduce_mul h hf 1 1
    rw [one_mul] at hi
    exact (mul_left_cancel (hi.symm.trans (mul_one _).symm))

end

/-! ## Necessity of the relations -/

noncomputable section
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

theorem diag_one : diag (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) = 1 := by ext <;> rfl

theorem upper_zero : upper (0 : Y →ₗ[R] X) = 1 := by
  apply LinearEquiv.ext
  intro z
  change (z.1 + 0,z.2) = z
  simp

theorem lower_zero : lower (0 : X →ₗ[R] Y) = 1 := by
  apply LinearEquiv.ext
  intro z
  change (z.1,0 + z.2) = z
  simp

def expand : Blocks R X Y →* Abelianization (Aut R X Y) where
  toFun z := Abelianization.of (assemble z)
  map_one' := by
    change Abelianization.of (form (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) 0 0) = 1
    simp only [form,diag_one,upper_zero,lower_zero,one_mul,map_one]
  map_mul' := by
    rintro ⟨⟨a,b⟩,x,y⟩ ⟨⟨c,d⟩,v,w⟩
    change Abelianization.of (form (a*c) (b*d) (x.toAdd+v.toAdd) (y.toAdd+w.toAdd)) =
      Abelianization.of (form a b x.toAdd y.toAdd) * Abelianization.of (form c d v.toAdd w.toAdd)
    simp only [form,diag_mul,upper_add,lower_add,map_mul]
    ac_rfl

theorem expand_D (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) :
    D expand a b = Abelianization.of (diag a b) := by
  change Abelianization.of (lower 0 * diag a b * upper 0) = _
  rw [lower_zero,upper_zero,one_mul,mul_one]

theorem expand_U (x : Y →ₗ[R] X) : U expand x = Abelianization.of (upper x) := by
  change Abelianization.of (lower 0 * diag 1 1 * upper x) = _
  rw [lower_zero,diag_one,one_mul,one_mul]

theorem expand_L (y : X →ₗ[R] Y) : L expand y = Abelianization.of (lower y) := by
  change Abelianization.of (lower y * diag 1 1 * upper 0) = _
  rw [upper_zero,diag_one,mul_one,mul_one]

theorem of_up (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) :
    Abelianization.of (upper (act a b x)) = Abelianization.of (upper x) := by
  apply mul_right_cancel (b := Abelianization.of (diag a b))
  rw [← map_mul,← diag_up,map_mul,mul_comm]

theorem of_lo (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (y : X →ₗ[R] Y) :
    Abelianization.of (lower (act b a y)) = Abelianization.of (lower y) := by
  apply mul_right_cancel (b := Abelianization.of (diag a b))
  rw [← map_mul,← diag_lo,map_mul,mul_comm]

theorem expand_respects : Respects (expand : Blocks R X Y →* _) := by
  constructor
  · intro a b x
    rw [expand_U,expand_U,of_up]
  · intro a b y
    rw [expand_L,expand_L,of_lo]
  · intro x y a b ha hb
    rw [expand_D]
    have hi := congrArg Abelianization.of (interchange a b x y ha hb)
    simp only [form,map_mul,of_up,of_lo] at hi
    apply mul_right_cancel (b := Abelianization.of (upper x) * Abelianization.of (lower y))
    rw [one_mul]
    refine Eq.trans ?_ hi.symm
    rw [mul_comm (Abelianization.of (upper x)),← mul_assoc,
      mul_comm (Abelianization.of (diag a b⁻¹))]

end

/-! ## The quotient isomorphism -/

noncomputable section
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

abbrev Answer (R X Y : Type*) [Ring R] [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] := Abelianization (Blocks R X Y) ⧸ relations R X Y

def projection : Blocks R X Y →* Answer R X Y :=
  (QuotientGroup.mk' (relations R X Y)).comp Abelianization.of

theorem of_onto {G : Type*} [Group G] (t : Abelianization G) :
    ∃ g, Abelianization.of g = t :=
  QuotientGroup.mk'_surjective (commutator G) t

theorem projection_respects : Respects (projection : Blocks R X Y →* _) := by
  apply (respects_iff _).mpr
  intro z hz
  obtain ⟨g,rfl⟩ := of_onto z
  rw [MonoidHom.mem_ker,Abelianization.lift_apply_of]
  exact (QuotientGroup.eq_one_iff _).mpr hz

def backward : Answer R X Y →* Abelianization (Aut R X Y) :=
  QuotientGroup.lift (relations R X Y) (Abelianization.lift expand)
    ((respects_iff _).mp expand_respects)

variable (h : Separated R X Y)

def forward : Abelianization (Aut R X Y) →* Answer R X Y :=
  Abelianization.lift (descend h projection_respects)

theorem forward_apply (z : Blocks R X Y) :
    forward h (Abelianization.of (assemble z)) = projection z := by
  rw [forward,Abelianization.lift_apply_of]
  exact congrArg projection ((factor h).symm_apply_apply z)

theorem backward_apply (z : Blocks R X Y) :
    backward (projection z) = Abelianization.of (assemble z) := rfl

theorem forward_bijective : Function.Bijective (forward h) := by
  have hi : Function.LeftInverse backward (forward h) := by
    intro t
    obtain ⟨g,rfl⟩ := of_onto t
    obtain ⟨z,rfl⟩ := (assembles h).surjective g
    rw [forward_apply,backward_apply]
  refine ⟨hi.injective,?_⟩
  intro t
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (relations R X Y) t
  obtain ⟨z,rfl⟩ := of_onto u
  exact ⟨_,forward_apply h z⟩

def iso := MulEquiv.ofBijective (forward h) (forward_bijective h)

include h in
theorem in_comm (z : Blocks R X Y) :
    assemble z ∈ commutator (Aut R X Y) ↔ Abelianization.of z ∈ relations R X Y := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker]
  rw [← (forward_bijective h).injective.eq_iff,forward_apply,map_one]
  exact QuotientGroup.eq_one_iff _

end

/-! ## An independent test for a single shear -/

noncomputable section
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

def shearClass : (Y →ₗ[R] X) →+ Additive (Abelianization (Aut R X Y)) where
  toFun x := Additive.ofMul (Abelianization.of (upper x))
  map_zero' := by rw [upper_zero,map_one]; rfl
  map_add' x v := by rw [upper_add,map_mul]; rfl

theorem differences_le : differences R X Y ≤
    (shearClass : (Y →ₗ[R] X) →+ _).ker := by
  rw [differences,AddSubgroup.closure_le]
  rintro z ⟨a,b,x,rfl⟩
  rw [SetLike.mem_coe,AddMonoidHom.mem_ker,map_sub,sub_eq_zero]
  exact congrArg Additive.ofMul (of_up a b x)

def upperProjection : Blocks R X Y →* Multiplicative ((Y →ₗ[R] X) ⧸ differences R X Y) where
  toFun z := ofAdd (QuotientAddGroup.mk' (differences R X Y) z.2.1.toAdd)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem upperProjection_respects : Respects (upperProjection : Blocks R X Y →* _) := by
  constructor
  · intro a b x
    apply congrArg ofAdd
    symm
    apply QuotientAddGroup.eq.mpr
    rw [add_comm,← sub_eq_add_neg]
    exact AddSubgroup.subset_closure ⟨a,b,x,rfl⟩
  · intros; rfl
  · intros; rfl

theorem shear_criterion (h : Separated R X Y) (x : Y →ₗ[R] X) :
    upper x ∈ commutator (Aut R X Y) ↔ x ∈ differences R X Y := by
  constructor
  · intro hx
    let φ := descend h upperProjection_respects
    have he : φ (upper x) = 1 := MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker φ hx)
    have hm := reduce_form (f := upperProjection) h 1 1 x 0
    rw [form,lower_zero,diag_one,one_mul,one_mul] at hm
    exact (QuotientAddGroup.eq_zero_iff x).mp (congrArg toAdd (hm.symm.trans he))
  · intro hx
    rw [← Abelianization.ker_of,MonoidHom.mem_ker]
    exact congrArg Additive.toMul (AddMonoidHom.mem_ker.mp (differences_le hx))

end
end SplitAut

open SplitAut OMA.S_mo_154628 in
theorem OMA.solution : type_of% @OMA.S_mo_154628.main := by
  intro R X Y _ _ _ _ _
  refine ⟨?_,?_,fun _ hn => separated_of_local hn,?_⟩
  · intro ι κ _ _ M N _ _ _ _ _ _ hn
    exact sep_blocks M N hn
  · intro h x g he
    have hg : g = upper x := by
      apply LinearEquiv.ext
      rintro ⟨m,n⟩
      exact he m n
    rw [hg]
    exact shear_criterion h x
  intro h
  refine ⟨iso h,?_⟩
  intro g
  obtain ⟨a,b,x,y,rfl⟩ := exists_form h g
  exact ⟨a,b,x,y,form_apply a b x y,forward_apply h (coordinates a b x y),
    in_comm h (coordinates a b x y)⟩
