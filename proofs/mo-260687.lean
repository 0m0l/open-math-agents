import OMAStatements.S_mo_260687
import Mathlib

open OMA.S_mo_260687
namespace Shift
noncomputable section

variable (R : OMA.S_mo_260687.CommRing) (M : RMod R)

local instance ringInst : _root_.CommRing R.Carrier :=
  @CommRing.ofMinimalAxioms _ ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
    R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.mul_comm R.one_mul R.left_distrib

local instance : Zero M.Carrier := ⟨M.zero⟩
local instance : Add M.Carrier := ⟨M.add⟩
local instance : Neg M.Carrier := ⟨M.neg⟩
local instance groupInst : AddCommGroup M.Carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero a := (M.add_comm _ _).trans (M.zero_add _)
  add_comm := M.add_comm
  neg_add_cancel := M.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

local instance modInst : Module R.Carrier M.Carrier where
  smul := M.smul
  one_smul := M.one_smul
  mul_smul := M.mul_smul
  add_smul := M.add_smul
  smul_add := M.smul_add
  smul_zero a := by
    have h := M.smul_add a M.zero M.zero
    rw [M.zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  zero_smul x := by
    have h := M.add_smul R.zero R.zero x
    rw [R.zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm

lemma rp (a : R.Carrier) (n : ℕ) : ringPow R a n = a ^ n := by
  induction n with
  | zero => exact (pow_zero a).symm
  | succ n ih => rw [ringPow, ih, pow_succ]; rfl

variable {R}
def den (g : R.Carrier) (k : ℕ) : Submonoid.powers g := ⟨g ^ k, k, rfl⟩

def raw (g : R.Carrier) (p : M.Carrier × ℕ) : LocalizedModule (Submonoid.powers g) M.Carrier :=
  LocalizedModule.mk p.1 (den g p.2)

lemma rel (g : R.Carrier) (p q : M.Carrier × ℕ) :
    LocRel R M g p q ↔ raw M g p = raw M g q := by
  simp only [LocRel, rp, raw, LocalizedModule.mk_eq]
  change (∃ t : ℕ, g ^ t • (g ^ q.2 • p.1 + -(g ^ p.2 • q.1)) = (0 : M.Carrier)) ↔ _
  simp only [← sub_eq_add_neg, smul_sub, sub_eq_zero]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨den g t,h⟩
  · rintro ⟨⟨u,t,rfl⟩,h⟩
    exact ⟨t,h⟩

def leqv (g : R.Carrier) : LocMod R M g ≃ LocalizedModule (Submonoid.powers g) M.Carrier :=
  Equiv.ofBijective (Quot.lift (raw M g) (fun p q => (rel M g p q).mp)) (by
    constructor
    · intro a b
      induction a using Quot.inductionOn with
      | _ p =>
        induction b using Quot.inductionOn with
        | _ q => exact fun h => Quot.sound ((rel M g p q).mpr h)
    · apply LocalizedModule.induction_on
      rintro x ⟨_, k, rfl⟩
      exact ⟨Quot.mk _ (x,k),rfl⟩)

local instance locInst (g : R.Carrier) : AddCommGroup (LocMod R M g) :=
  (leqv M g).addCommGroup

def L (g : R.Carrier) : LocMod R M g ≃+ LocalizedModule (Submonoid.powers g) M.Carrier :=
  (leqv M g).addEquiv

def frac (g : R.Carrier) (k : ℕ) (x : M.Carrier) : LocMod R M g :=
  Quot.mk _ (x,k)

lemma lf (g : R.Carrier) (k : ℕ) (x : M.Carrier) :
    L M g (frac M g k x) = LocalizedModule.mk x (den g k) := rfl

lemma fadd (g : R.Carrier) (k l : ℕ) (x y : M.Carrier) :
    frac M g k x + frac M g l y = frac M g (k+l) (g^l • x + g^k • y) := by
  apply (L M g).injective
  rw [map_add, lf, lf, lf, LocalizedModule.mk_add_mk]
  have h : den g (k+l) = den g k * den g l := Subtype.ext (pow_add g k l)
  rw [h]
  rfl

lemma fzero (g : R.Carrier) (k : ℕ) : frac M g k 0 = 0 := by
  apply (L M g).injective
  rw [map_zero, lf, LocalizedModule.zero_mk]

lemma feq (g : R.Carrier) (k l : ℕ) (x y : M.Carrier) :
    frac M g k x = frac M g l y ↔
    ∃ t : ℕ, g^t • (g^l • x) = g^t • (g^k • y) := by
  rw [← (L M g).injective.eq_iff, lf, lf, LocalizedModule.mk_eq]
  constructor
  · rintro ⟨⟨_,t,rfl⟩,h⟩
    exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    exact ⟨den g t,h⟩

lemma grow (g : R.Carrier) (k l : ℕ) (x : M.Carrier) :
    frac M g (k+l) (g^l • x) = frac M g k x := by
  apply (feq ..).mpr
  exact ⟨0, by rw [pow_add, mul_smul]⟩

def F (g : R.Carrier) (k : ℕ) : M.Carrier →+ LocMod R M g where
  toFun := frac M g k
  map_zero' := fzero M g k
  map_add' x y := by rw [fadd, ← smul_add, grow]

lemma clear (g : R.Carrier) (k : ℕ) (x : M.Carrier) (h : frac M g k x = 0) :
    ∃ t : ℕ, g^t • x = 0 := by
  rw [← fzero M g 0, feq] at h
  simpa using h

def res (g h a : R.Carrier) (e : h = a*g) : LocMod R M g → LocMod R M h :=
  Quot.lift (fun p : M.Carrier × ℕ => frac M h p.2 (a^p.2 • p.1)) (by
    rintro ⟨x,k⟩ ⟨y,l⟩ hp
    have H : frac M g k x = frac M g l y := Quot.sound hp
    obtain ⟨t,ht⟩ := (feq ..).mp H
    apply (feq ..).mpr
    refine ⟨t, ?_⟩
    dsimp only
    rw [e]
    simp only [mul_pow, ← mul_smul]
    simp only [← mul_smul] at ht
    convert congrArg (fun z : M.Carrier => (a^t * a^l * a^k) • z) ht using 1 <;>
      rw [← mul_smul] <;> congr 1 <;> ring)

variable {M} {r n : ℕ}

abbrev T (r n : ℕ) := Fin n → Fin r
abbrev A (M : RMod R) (r n : ℕ) := T r n → M.Carrier

def D (w : Fin r → R.Carrier) : A M r n →ₗ[R.Carrier] A M r (n+1) where
  toFun x t := ∑ j : Fin (n+1), (-1:ℤ)^j.val • (w (t j) • x (t ∘ j.succAbove))
  map_add' x y := by
    funext t
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext t
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_comm (w _), smul_comm _ c]

def front (x : A M r (n+1)) (i : Fin r) : A M r n := fun t => x (Fin.cons i t)

lemma dc (w : Fin r → R.Carrier) (x : A M r (n+1)) (i : Fin r) :
    front (D w x) i = w i • x - D w (front x i) := by
  funext t
  change (∑ j : Fin (n+2), (-1:ℤ)^j.val •
    (w ((Fin.cons i t : T r (n+2)) j) • x (Fin.cons i t ∘ j.succAbove))) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.val_succ,
    Fin.cons_succ, Fin.cons_comp_succ_succAbove, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, Pi.sub_apply, Pi.smul_apply, sub_eq_add_neg]
  have e : Fin.cons i t ∘ (0 : Fin (n+2)).succAbove = t := by ext; simp
  rw [e]
  rfl

lemma dz (w : Fin r → R.Carrier) (x : A M r 0) (t : T r 1) :
    D w x t = w (t 0) • x Fin.elim0 := by
  change (∑ j : Fin 1, (-1:ℤ)^j.val • (w (t j) • x (t ∘ j.succAbove))) = _
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  congr 2
  exact Subsingleton.elim _ _

lemma dd (w : Fin r → R.Carrier) (x : A M r n) : D w (D w x) = 0 := by
  induction n with
  | zero =>
    funext t
    rw [← Fin.cons_self_tail t]
    change front (D w (D w x)) (t 0) (Fin.tail t) = 0
    rw [dc, Pi.sub_apply, Pi.smul_apply, dz, dz, front, dz, Fin.cons_zero,
      smul_comm, sub_self]
  | succ n ih =>
    funext t
    rw [← Fin.cons_self_tail t]
    change front (D w (D w x)) (t 0) (Fin.tail t) = 0
    rw [dc, dc, map_sub, map_smul, ih, sub_zero, sub_self]
    rfl

lemma dex (w c : Fin r → R.Carrier) (hc : ∑ i, c i * w i = 1)
    (x : A M r (n+1)) (hx : D w x = 0) : ∃ y : A M r n, D w y = x := by
  refine ⟨∑ i, c i • front x i, ?_⟩
  have H (i : Fin r) : D w (front x i) = w i • x := by
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← dc, hx]
    rfl
  simp only [map_sum, map_smul, H, ← mul_smul, ← Finset.sum_smul, hc, one_smul]

variable (f : Fin r → R.Carrier)

lemma rsum (v : Fin n → R.Carrier) : ringFinSum R v = ∑ i, v i := by
  induction n with
  | zero => rw [ringFinSum, Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ n ih => rw [ringFinSum, ih, Fin.sum_univ_castSucc]; rfl

lemma cover (h : IsUnitCover R f) (k : ℕ) :
    ∃ c : Fin r → R.Carrier, ∑ i, c i * f i ^ k = 1 := by
  obtain ⟨c,hc⟩ := h
  rw [rsum] at hc
  have H := (Ideal.eq_top_iff_one (Ideal.span (Set.range f))).mpr
    (Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,hc⟩)
  have E := (Ideal.eq_top_iff_one _).mp (Ideal.span_pow_eq_top _ H k)
  rw [← Set.range_comp] at E
  exact Ideal.mem_span_range_iff_exists_fun.mp E

def P (t : T r n) := ringFinProd R (fun j => f (t j))

lemma prod (t : T r n) : P f t = ∏ j, f (t j) := by
  unfold P
  induction n with
  | zero => rw [ringFinProd, Finset.univ_eq_empty, Finset.prod_empty]; rfl
  | succ n ih =>
    rw [ringFinProd, ih (fun i => t i.castSucc), Fin.prod_univ_castSucc]
    rfl

lemma splitP (t : T r (n+1)) (j : Fin (n+1)) :
    P f t = f (t j) * P f (t ∘ j.succAbove) := by
  rw [prod, prod]
  exact Fin.prod_univ_succAbove (fun i => f (t i)) j

abbrev B (M : RMod R) (f : Fin r → R.Carrier) (n : ℕ) :=
  ∀ t : T r n, LocMod R M (P f t)

def liftF (k : ℕ) : A M r n →+ B M f n where
  toFun x t := F M (P f t) k (x t)
  map_zero' := by funext t; exact fzero M _ _
  map_add' x y := by funext t; exact map_add (F M _ _) _ _

def up (l : ℕ) (x : A M r n) : A M r n := fun t => P f t ^ l • x t

lemma raiseF (k l : ℕ) (x : A M r n) : liftF f (k+l) (up f l x) = liftF f k x :=
  funext fun _ => grow M _ _ _ _

lemma common (a : B M f n) : ∃ (k : ℕ) (x : A M r n), liftF f k x = a := by
  classical
  have H (t : T r n) : ∃ k x, frac M (P f t) k x = a t := by
    generalize a t = b
    induction b using Quot.inductionOn with
    | _ p => exact ⟨p.2,p.1,rfl⟩
  choose k x hx using H
  let l := Finset.univ.sup k
  refine ⟨l,fun t => P f t ^ (l-k t) • x t,?_⟩
  funext t
  change frac M _ l _ = _
  nth_rw 1 [← Nat.add_sub_of_le (show k t ≤ l from Finset.le_sup (Finset.mem_univ t))]
  rw [grow,hx]

lemma clearAll (k : ℕ) (x : A M r n) (h : liftF f k x = 0) : ∃ l, up f l x = 0 := by
  classical
  choose u hu using fun t => clear M (P f t) k (x t) (congrFun h t)
  let l := Finset.univ.sup u
  refine ⟨l,?_⟩
  funext t
  change P f t ^ l • x t = 0
  rw [← Nat.sub_add_cancel (show u t ≤ l from Finset.le_sup (Finset.mem_univ t)),
    pow_add, mul_smul, hu, smul_zero]

def w (k : ℕ) (i : Fin r) := f i ^ k

lemma upD (k l : ℕ) (x : A M r n) :
    D (w f (k+l)) (up f l x) = up f l (D (w f k) x) := by
  funext t
  simp only [D, LinearMap.coe_mk, AddHom.coe_mk, up, w, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm (P f t ^ l), ← mul_smul, ← mul_smul, splitP f t j, mul_pow, pow_add]
  congr 2
  ring

def d (a : B M f n) : B M f (n+1) := fun t =>
  ∑ j : Fin (n+1), (-1:ℤ)^j.val • res M _ _ _ (splitP f t j) (a (t ∘ j.succAbove))

lemma dl (k : ℕ) (x : A M r n) : d f (liftF f k x) = liftF f k (D (w f k) x) := by
  funext t
  change _ = F M (P f t) k (∑ j : Fin (n+1), (-1:ℤ)^j.val •
    (w f k (t j) • x (t ∘ j.succAbove)))
  rw [map_sum]
  simp only [map_zsmul]
  rfl

lemma da (a b : B M f n) : d f (a+b) = d f a + d f b := by
  obtain ⟨k,x,rfl⟩ := common f a
  obtain ⟨l,y,rfl⟩ := common f b
  rw [← raiseF f k l x, ← raiseF f l k y, Nat.add_comm l k, ← map_add,
    dl, dl, dl, map_add, map_add]

lemma d2 (a : B M f n) : d f (d f a) = 0 := by
  obtain ⟨k,x,rfl⟩ := common f a
  rw [dl, dl, dd, map_zero]

lemma exactD (h : IsUnitCover R f) (a : B M f (n+1)) (ha : d f a = 0) :
    ∃ b : B M f n, d f b = a := by
  obtain ⟨k,x,rfl⟩ := common f a
  rw [dl] at ha
  obtain ⟨l,hl⟩ := clearAll f _ _ ha
  rw [← upD] at hl
  obtain ⟨c,hc⟩ := cover f h (k+l)
  obtain ⟨y,hy⟩ := dex (w f (k+l)) c hc _ hl
  exact ⟨liftF f (k+l) y, by rw [dl,hy,raiseF]⟩

lemma aug (x : M.Carrier) :
    d f (liftF f 0 (fun _ : T r 0 => x)) = cechAug R M f x := by
  rw [dl]
  funext t
  change frac M _ 0 (D _ _ t) = frac M _ 0 x
  rw [dz, w, pow_zero, one_smul]

lemma augInj (h : IsUnitCover R f) (x y : M.Carrier)
    (e : cechAug R M f x = cechAug R M f y) : x = y := by
  rw [← aug, ← aug, dl, dl] at e
  have E := @sub_eq_zero (B M f 1) _ _ _ |>.mpr e
  rw [← map_sub, ← map_sub] at E
  obtain ⟨l,hl⟩ := clearAll f _ _ E
  rw [← upD] at hl
  have H (i : Fin r) : f i ^ (0+l) • (x-y) = 0 := by
    have H := congrFun hl (fun _ => i)
    rw [dz] at H
    simpa [up, P, ringFinProd, w, show R.one = (1 : R.Carrier) from rfl] using H
  obtain ⟨c,hc⟩ := cover f h (0+l)
  apply sub_eq_zero.mp
  calc
    x - y = (∑ i, c i * f i ^ (0+l)) • (x-y) := by rw [hc, one_smul]
    _ = 0 := by simp only [Finset.sum_smul, mul_smul, H, smul_zero, Finset.sum_const_zero]

lemma augEx (h : IsUnitCover R f) (a : B M f 1) :
    d f a = 0 ↔ ∃ x : M.Carrier, cechAug R M f x = a := by
  constructor
  · intro ha
    obtain ⟨b,rfl⟩ := exactD f h a ha
    obtain ⟨k,x,rfl⟩ := common f b
    refine ⟨x Fin.elim0, ?_⟩
    rw [← aug]
    congr 1
    funext t
    change frac M _ 0 _ = frac M _ k _
    rw [Subsingleton.elim t (Fin.elim0 : T r 0)]
    apply (feq ..).mpr
    exact ⟨0, by change (1 : R.Carrier)^0 • ((1 : R.Carrier)^k • _) =
                   (1 : R.Carrier)^0 • ((1 : R.Carrier)^0 • _)
                 simp⟩
  · rintro ⟨x,rfl⟩
    rw [← aug, d2]

abbrev ab (X : Type) [AddCommGroup X] : AbGrp where
  Carrier := X
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  add_comm := add_comm

def ce (M : RMod R) (f : Fin r → R.Carrier) : OMA.S_mo_260687.CochainComplex where
  obj p := ab (B M f (p+1))
  diff _ := ⟨d f, da f⟩
  d_comp_d _ := d2 f

def lg (M : RMod R) (g : R.Carrier) := ab (LocMod R M g)

lemma asum {X : Type} [AddCommGroup X] (v : Fin n → X) :
    abFinSum (ab X) v = ∑ j, v j := by
  induction n with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + v (Fin.last n)) (ih (fun i => v i.castSucc))

lemma asign {X : Type} [AddCommGroup X] (j : ℕ) (x : X) :
    abAltSign (ab X) j x = (-1:ℤ)^j • x := by
  change (if j % 2 = 0 then x else -x) = _
  split_ifs with h
  · rw [(Nat.even_iff.mpr h).neg_one_pow, one_smul]
  · rw [(Nat.odd_iff.mpr (by omega : j % 2 = 1)).neg_one_pow, neg_one_smul]

lemma formula (a : B M f (n+1)) (t : T r (n+2)) (v : Fin (n+2) → M.Carrier × ℕ)
    (h : ∀ j, a (t ∘ skipFin j) = Quot.mk _ (v j)) :
    d f a t = abFinSum (lg M (P f t)) (fun j : Fin (n+2) =>
      abAltSign (lg M (P f t)) j.val
        (frac M (P f t) (v j).2 (M.smul (ringPow R (f (t j)) (v j).2) (v j).1))) := by
  unfold lg d
  rw [asum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [asign, rp]
  have hj := h j
  change a (t ∘ j.succAbove) = Quot.mk _ (v j) at hj
  rw [hj]
  rfl

lemma mz {X Y : AbGrp} (f : AbHom X Y) : f.toFun X.zero = Y.zero := by
  have H := f.map_add X.zero X.zero
  rw [X.zero_add] at H
  have E := congrArg (Y.add (Y.neg (f.toFun X.zero))) H
  rw [← Y.add_assoc, Y.add_left_neg, Y.zero_add] at E
  exact E.symm

def z (X Y : AbGrp) : AbHom X Y :=
  ⟨fun _ => Y.zero, fun _ _ => (Y.zero_add _).symm⟩

def comp {X Y Z : AbGrp} (g : AbHom Y Z) (f : AbHom X Y) : AbHom X Z :=
  ⟨fun x => g.toFun (f.toFun x), fun _ _ => by rw [f.map_add, g.map_add]⟩

abbrev V (n : ℕ) := Fin n → ZMod 2

def e (n : ℕ) : V n ≃ (F2Vec n).Carrier :=
  Equiv.arrowCongr (Equiv.refl _) finTwoEquiv

variable {n : ℕ}
lemma ea (x y : V n) : e n (x+y) = (F2Vec n).add (e n x) (e n y) := by
  funext i
  exact (show ∀ a b : Fin 2, finTwoEquiv (a+b) = xor (finTwoEquiv a) (finTwoEquiv b)
    from by decide) (x i) (y i)

lemma ez : e n 0 = (F2Vec n).zero := rfl

variable {m l : ℕ}

def lin (u : AbHom (F2Vec n) (F2Vec m)) : V n →ₗ[ZMod 2] V m where
  toFun x := (e m).symm (u.toFun (e n x))
  map_add' x y := by
    apply (e m).injective
    rw [ea, u.map_add, Equiv.apply_symm_apply, ea, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  map_smul' c x := by
    have hc : c = 0 ∨ c = 1 := (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c
    rcases hc with rfl | rfl
    · simp only [RingHom.id_apply, zero_smul, ez, mz]
      exact (e m).symm_apply_eq.mpr ez.symm
    · simp

lemma extend (u : AbHom (F2Vec n) (F2Vec m))
    (hu : ∀ x, u.toFun x = (F2Vec m).zero → x = (F2Vec n).zero)
    (v : AbHom (F2Vec n) (F2Vec l)) :
    ∃ b : AbHom (F2Vec m) (F2Vec l), ∀ x, b.toFun (u.toFun x) = v.toFun x := by
  have hinj : LinearMap.ker (lin u) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply (e n).injective
    rw [ez]
    apply hu
    exact ((e m).symm_apply_eq.mp hx).trans ez
  obtain ⟨s,hs⟩ := (lin u).exists_leftInverse_of_injective hinj
  refine ⟨⟨fun y => v.toFun (e n (s ((e m).symm y))), ?_⟩, ?_⟩
  · intro y z
    obtain ⟨a,rfl⟩ := (e m).surjective y
    obtain ⟨b,rfl⟩ := (e m).surjective z
    rw [← ea, Equiv.symm_apply_apply, map_add, ea, v.map_add,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · intro x
    obtain ⟨a,rfl⟩ := (e n).surjective x
    change v.toFun (e n (s (lin u a))) = _
    rw [show s (lin u a) = a from DFunLike.congr_fun hs a]

lemma empty {d : ℕ} (h : d = 0) (x y : (F2Vec d).Carrier) : x = y := by
  subst d
  exact funext fun i => Fin.elim0 i

lemma iq (I : RepA3) (h : IsInQ I) : IsInjectiveInQ I := by
  refine ⟨h,?_⟩
  intro U W _ hw i hi p
  obtain ⟨b,hb⟩ := extend i.f2 hi.2.2 p.f2
  refine ⟨⟨z _ _, z _ _, b, fun _ => empty h.2 _ _, ?_⟩,
    fun _ => empty h.1 _ _, fun _ => empty h.2 _ _,hb⟩
  intro y
  rw [empty hw.2 y (F2Vec W.d1).zero, mz, mz]
  exact (mz I.beta).symm

lemma gs {U W X : RepA3} (i : RepA3Hom U W) (p : RepA3Hom W X)
    (s : RepA3SES i p) (h : IsInQ U) : IsShortExact (gammaMap i) (gammaMap p) := by
  have K {d b c : ℕ} {u : AbHom (F2Vec d) (F2Vec b)} {v : AbHom (F2Vec b) (F2Vec c)}
      (hd : d = 0) (se : IsShortExact u v) (y) (hy : v.toFun y = (F2Vec c).zero) :
      y = (F2Vec b).zero := by
    obtain ⟨a,rfl⟩ := (se.2.1 y).mp hy
    rw [empty hd a (F2Vec d).zero, mz]
  refine ⟨fun _ _ => Subtype.ext (empty h.1 _ _), ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      have hy' : y = (gammaObj W).zero :=
        Subtype.ext (K h.1 s.1 y.val (congrArg Subtype.val hy))
      exact ⟨_,(mz (gammaMap i)).trans hy'.symm⟩
    · rintro ⟨a,rfl⟩
      have ha : a = (gammaObj U).zero := Subtype.ext (empty h.1 _ _)
      rw [ha,mz,mz]
  · intro x
    obtain ⟨y,hy⟩ := s.1.2.2 x.val
    exact ⟨⟨y,K h.2 s.2.1 _ (by rw [p.comm01,hy]; exact x.property)⟩,Subtype.ext hy⟩

def ident (X : AbGrp) : AbHom X X := ⟨id,fun _ _ => rfl⟩

def I2 : RepA3 := ⟨0,1,1,z _ _,ident _,fun _ => rfl⟩
def I1 : RepA3 := ⟨1,1,0,ident _,z _ _,fun _ => rfl⟩
def I0 : RepA3 := ⟨1,0,0,z _ _,z _ _,fun _ => rfl⟩

lemma inj2 : IsInjectiveRepA3 I2 := by
  intro U W i hi p
  obtain ⟨b,hb⟩ := extend i.f2 hi.2.2 p.f2
  refine ⟨⟨z _ _,comp b W.beta,b,?_,fun _ => rfl⟩,fun _ => empty rfl _ _,?_,hb⟩
  · intro x
    change b.toFun (W.beta.toFun (W.alpha.toFun x)) = _
    rw [W.comp_zero,mz]
    rfl
  · intro y
    change b.toFun (W.beta.toFun (i.f1.toFun y)) = _
    rw [← i.comm12,hb]
    exact p.comm12 y

lemma inj1 : IsInjectiveRepA3 I1 := by
  intro U W i hi p
  obtain ⟨b,hb⟩ := extend i.f1 hi.2.1 p.f1
  refine ⟨⟨comp b W.alpha,b,z _ _,fun _ => rfl,fun _ => rfl⟩,?_,hb,fun _ => empty rfl _ _⟩
  intro x
  change b.toFun (W.alpha.toFun (i.f0.toFun x)) = _
  rw [← i.comm01,hb]
  exact p.comm01 x

lemma inj0 : IsInjectiveRepA3 I0 := by
  intro U W i hi p
  obtain ⟨b,hb⟩ := extend i.f0 hi.1 p.f0
  exact ⟨⟨b,z _ _,z _ _,fun _ => rfl,fun _ => rfl⟩,hb,
    fun _ => empty rfl _ _,fun _ => empty rfl _ _⟩

def eps : RepA3Hom simpleS2 I2 := ⟨z _ _,z _ _,ident _,fun _ => rfl,fun _ => rfl⟩
def d0 : RepA3Hom I2 I1 := ⟨z _ _,ident _,z _ _,fun _ => rfl,fun _ => rfl⟩
def d1 : RepA3Hom I1 I0 := ⟨ident _,z _ _,z _ _,fun _ => rfl,fun _ => rfl⟩
def q : RepA3Hom I2 simpleS1 :=
  ⟨z _ _,ident _,z _ _,fun _ => rfl,fun _ => empty rfl _ _⟩
def j1 : RepA3Hom simpleS1 I1 := ⟨z _ _,ident _,z _ _,fun _ => rfl,fun _ => rfl⟩

lemma zi {X Y : AbGrp} : IsExactAt (z X Y) (ident Y) :=
  fun _ => ⟨fun h => ⟨X.zero,h.symm⟩,by rintro ⟨_,rfl⟩; rfl⟩

lemma iz {X Y : AbGrp} : IsExactAt (ident X) (z X Y) :=
  fun x => ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩

lemma zz {X Y : AbGrp} : IsExactAt (z X (F2Vec 0)) (z _ Y) :=
  fun _ => ⟨fun _ => ⟨X.zero,empty rfl _ _⟩, fun _ => rfl⟩

lemma ses : RepA3SES eps q :=
  ⟨⟨fun _ _ => empty rfl _ _, zz, fun _ => ⟨(F2Vec 0).zero,empty rfl _ _⟩⟩,
   ⟨fun _ _ => empty rfl _ _, zi,fun x => ⟨x,rfl⟩⟩,
   ⟨fun _ h => h, iz,fun _ => ⟨(F2Vec 1).zero,empty rfl _ _⟩⟩⟩

def trivialDiff (o : ℕ → AbGrp) : OMA.S_mo_260687.CochainComplex :=
  ⟨o,fun _ => z _ _,fun _ _ => rfl⟩

def C := trivialDiff (fun
  | 0 => gammaObj I2
  | 1 => gammaObj I1
  | 2 => gammaObj I0
  | _ => F2Vec 0)

def C1 := trivialDiff (fun n => C.obj (n+1))

lemma g2 : IsTrivialAb (gammaObj I2) := fun _ => Subtype.ext (empty rfl _ _)
lemma g1 : IsTrivialAb (gammaObj I1) := fun x => Subtype.ext x.property

lemma gd (y : (gammaObj I1).Carrier) :
    (gammaObj I0).zero = (gammaMap d1).toFun y := by rw [g1 y,mz]

lemma nonzero : ¬ CohomVanishes C 2 := by
  intro h
  obtain ⟨x,hx⟩ := h (⟨fun _ => true,rfl⟩ : (gammaObj I0).Carrier) rfl
  exact Bool.false_ne_true (congrFun (congrArg Subtype.val hx) ⟨0,Nat.zero_lt_one⟩)

lemma shift {T : CohomTheory} {X Y Z : T.Obj} (s : T.SES X Y Z) (i : ℕ)
    (hy : IsTrivialAb (T.H (i+1) Y))
    (sur : ∀ z, ∃ y, (T.mapG s i).toFun y = z) : IsTrivialAb (T.H (i+1) X) := by
  intro x
  obtain ⟨z,rfl⟩ := (T.exact_at_F1 s i x).mp (hy _)
  exact (T.exact_at_F3 s i z).mpr (sur z)

end
end Shift

open Shift

theorem OMA.solution : type_of% @OMA.S_mo_260687.main := by
  refine ⟨?_,?_,⟨iq,@gs,⟨⟨rfl,rfl⟩,fun h => Nat.one_ne_zero h.2⟩,?_⟩,?_⟩
  · intro T Q X h
    obtain ⟨Y,Z,s,hy⟩ := Q.embed X h
    exact Shift.shift s 0 hy (Q.exactSections s h).2.2
  · intro T Q i
    induction i with
    | zero =>
      intro X h
      obtain ⟨Y,Z,hY,hZ,s,hy⟩ := Q.embed X h
      exact Shift.shift s 0 (hy 0) (Q.exactSections s h hY hZ).2.2
    | succ i ih =>
      intro X h
      obtain ⟨Y,Z,hY,hZ,s,hy⟩ := Q.embed X h
      exact Shift.shift s _ (hy _) (fun z => ⟨_,(mz _).trans (ih Z hZ z).symm⟩)
  · refine ⟨I2,I1,I0,eps,d0,d1,q,j1,inj2,inj1,inj0,fun h => Nat.one_ne_zero h.2,
      ⟨ses.1.1,ses.2.1.1,ses.2.2.1⟩,⟨zz,zi,iz⟩,⟨zi,iz,zz⟩,
      ⟨fun x => ⟨x,rfl⟩,fun _ => ⟨(F2Vec 1).zero,empty rfl _ _⟩,
        fun _ => ⟨(F2Vec 0).zero,empty rfl _ _⟩⟩,ses,
      ⟨fun _ _ => empty rfl _ _,fun _ h => h,fun _ _ => empty rfl _ _⟩,
      ⟨zi,iz,zz⟩,?_,?_⟩
    · exact ⟨C,rfl,rfl,rfl,fun x => (g1 ((gammaMap d0).toFun x)).symm,gd,
        fun _ _ => empty rfl _ _,fun x _ => g2 x,
        fun x _ => ⟨(gammaObj I2).zero,(g1 x).symm⟩,nonzero⟩
    · exact ⟨C1,rfl,rfl,gd,fun _ _ => empty rfl _ _,fun x _ => g1 x,nonzero⟩
  · intro R M r f h
    refine ⟨ce M f,lg M,fun _ => rfl,?_,?_,fun _ => rfl,?_,augInj f h,?_,?_⟩
    · intro g e
      exact (fzero M g 0).symm
    · intro g e x y k l
      unfold locAddRaw
      rw [rp,rp]
      exact fadd M g k l x y
    · intro n e e' a t et v hv
      exact formula f a t v hv
    · intro a e
      exact augEx f h a
    · intro p a ha
      exact exactD f h a ha
