import OMAStatements.S_mo_475720
import Mathlib

-- Credit: @pankajarm
-- Proof written from scratch (Frobenius reciprocity by explicit adjunction maps, exactness via
-- averaging projectors, formal consequences of the split parabolic system structure, dimension count,
-- and explicit GL_2(F_3) computations over the custom rationals).

namespace OMA.X475720
open OMA.S_mo_475720

universe u

section FD
variable {K : Type u} (F : FieldData K)

theorem fd_add_zero (a : K) : F.add a F.zero = a := by rw [F.add_comm, F.zero_add]

theorem fd_mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have hadd : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have := congrArg (F.add (F.neg (F.mul a F.zero))) hadd
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at this; exact this

theorem fd_zero_mul (a : K) : F.mul F.zero a = F.zero := by rw [F.mul_comm, fd_mul_zero]

theorem fd_mul_one (a : K) : F.mul a F.one = a := by rw [F.mul_comm, F.one_mul]

theorem fd_inv_mul (a : K) (h : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a h]

end FD

section KV
variable {K : Type u} {F : FieldData K} (V : KVec F)

theorem kv_add_zero (x : V.V) : V.add x V.zero = x := by rw [V.add_comm, V.zero_add]

theorem kv_add_neg (x : V.V) : V.add x (V.neg x) = V.zero := by rw [V.add_comm, V.add_left_neg]

theorem kv_zero_smul (x : V.V) : V.smul F.zero x = V.zero := by
  have h : V.add (V.smul F.zero x) (V.smul F.zero x) = V.smul F.zero x := by
    rw [← V.add_smul, F.zero_add]
  have := congrArg (V.add (V.neg (V.smul F.zero x))) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at this; exact this

theorem kv_smul_zero (c : K) : V.smul c V.zero = V.zero := by
  rw [← kv_zero_smul V V.zero, ← V.mul_smul, fd_mul_zero]

theorem kv_add_left_cancel {x y z : V.V} (h : V.add x y = V.add x z) : y = z := by
  have := congrArg (V.add (V.neg x)) h
  rwa [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at this

theorem kv_neg_one_smul (x : V.V) : V.smul (F.neg F.one) x = V.neg x := by
  apply kv_add_left_cancel V (x := x)
  rw [kv_add_neg]
  conv => lhs; lhs; rw [← V.one_smul x]
  rw [← V.add_smul, F.add_comm, F.add_left_neg, kv_zero_smul]

theorem kv_eq_of_sub {x y : V.V} (h : V.add x (V.neg y) = V.zero) : x = y := by
  have := congrArg (fun z => V.add z y) h
  rwa [V.add_assoc, V.add_left_neg, kv_add_zero, V.zero_add] at this

theorem kv_sub_self (x : V.V) : V.add x (V.neg x) = V.zero := kv_add_neg V x

theorem kv_neg_add (x y : V.V) : V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  rw [← kv_neg_one_smul, V.smul_add, kv_neg_one_smul, kv_neg_one_smul]

theorem kv_smul_neg (c : K) (x : V.V) : V.smul c (V.neg x) = V.neg (V.smul c x) := by
  rw [← kv_neg_one_smul V x, ← V.mul_smul, F.mul_comm, V.mul_smul, kv_neg_one_smul]

theorem kv_neg_zero : V.neg V.zero = V.zero := by
  rw [← kv_neg_one_smul, kv_smul_zero]

theorem kv_neg_neg (x : V.V) : V.neg (V.neg x) = x := by
  apply kv_add_left_cancel V (x := V.neg x)
  rw [kv_add_neg, V.add_left_neg]

theorem kv_sub_eq_zero_iff {x y : V.V} : V.add x (V.neg y) = V.zero ↔ x = y :=
  ⟨kv_eq_of_sub V, fun h => h ▸ kv_add_neg V x⟩

/-- (a - b) + (b - c) = a - c -/
theorem kv_sub_trans (a b c : V.V) :
    V.add (V.add a (V.neg b)) (V.add b (V.neg c)) = V.add a (V.neg c) := by
  rw [V.add_assoc, ← V.add_assoc (V.neg b), V.add_left_neg, V.zero_add]

theorem kv_neg_sub (a b : V.V) : V.neg (V.add a (V.neg b)) = V.add b (V.neg a) := by
  rw [kv_neg_add, kv_neg_neg, V.add_comm]

theorem kv_sub_add_sub (a b c d : V.V) :
    V.add (V.add a (V.neg b)) (V.add c (V.neg d)) =
      V.add (V.add a c) (V.neg (V.add b d)) := by
  rw [kv_neg_add, V.add_assoc, V.add_assoc, ← V.add_assoc (V.neg b) c,
    V.add_comm (V.neg b) c, V.add_assoc c]

theorem kv_smul_sub (k : K) (a b : V.V) :
    V.smul k (V.add a (V.neg b)) = V.add (V.smul k a) (V.neg (V.smul k b)) := by
  rw [V.smul_add, kv_smul_neg]

end KV

section RepBasics
variable {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}

theorem rh_zero {ρ₁ ρ₂ : Rep grp F} (f : RepHom ρ₁ ρ₂) : f.toFun ρ₁.vec.zero = ρ₂.vec.zero := by
  rw [← kv_zero_smul ρ₁.vec ρ₁.vec.zero, f.map_smul, kv_zero_smul]

theorem rh_neg {ρ₁ ρ₂ : Rep grp F} (f : RepHom ρ₁ ρ₂) (x : ρ₁.vec.V) :
    f.toFun (ρ₁.vec.neg x) = ρ₂.vec.neg (f.toFun x) := by
  rw [← kv_neg_one_smul ρ₁.vec x, f.map_smul, kv_neg_one_smul]

theorem rh_sub {ρ₁ ρ₂ : Rep grp F} (f : RepHom ρ₁ ρ₂) (x y : ρ₁.vec.V) :
    f.toFun (ρ₁.vec.add x (ρ₁.vec.neg y)) = ρ₂.vec.add (f.toFun x) (ρ₂.vec.neg (f.toFun y)) := by
  rw [f.map_add, rh_neg]

theorem rep_act_zero (ρ : Rep grp F) (g : G) : ρ.act g ρ.vec.zero = ρ.vec.zero := by
  calc ρ.act g ρ.vec.zero = ρ.act g (ρ.vec.smul F.zero ρ.vec.zero) := by rw [kv_zero_smul]
    _ = ρ.vec.zero := by rw [ρ.act_smul, kv_zero_smul]

theorem rep_act_neg (ρ : Rep grp F) (g : G) (x : ρ.vec.V) :
    ρ.act g (ρ.vec.neg x) = ρ.vec.neg (ρ.act g x) := by
  rw [← kv_neg_one_smul ρ.vec x, ρ.act_smul, kv_neg_one_smul]

theorem rephom_ext {ρ₁ ρ₂ : Rep grp F} {f g : RepHom ρ₁ ρ₂} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

theorem gd_mul_one_one (a : G) : grp.mul (grp.mul grp.one a) grp.one = a := by
  rw [grp.one_mul, grp.mul_one]

theorem jm_neg {ρ : Rep grp F} {N : SubgroupData G grp} {x : ρ.vec.V}
    (h : JacquetMem ρ N x) : JacquetMem ρ N (ρ.vec.neg x) := by
  rw [← kv_neg_one_smul]; exact JacquetMem.smul _ h

theorem jm_of_eq {ρ : Rep grp F} {N : SubgroupData G grp} {a b : ρ.vec.V}
    (h : jacquetMk ρ N a = jacquetMk ρ N b) : JacquetMem ρ N (ρ.vec.add a (ρ.vec.neg b)) := by
  have hE := Quot.eqvGen_exact h
  clear h
  induction hE with
  | rel x y hxy => exact hxy
  | refl x => rw [kv_add_neg]; exact JacquetMem.zero
  | symm x y _ ih => rw [← kv_neg_sub]; exact jm_neg ih
  | trans x y z _ _ ih1 ih2 => rw [← kv_sub_trans ρ.vec x y z]; exact JacquetMem.add ih1 ih2

theorem jmk_eq {ρ : Rep grp F} {N : SubgroupData G grp} {a b : ρ.vec.V}
    (h : JacquetMem ρ N (ρ.vec.add a (ρ.vec.neg b))) : jacquetMk ρ N a = jacquetMk ρ N b :=
  Quot.sound h

/-- Pushing Jacquet membership along equivariant maps. -/
theorem jm_map {ρ₁ ρ₂ : Rep grp F} {N : SubgroupData G grp} (f : RepHom ρ₁ ρ₂) {x : ρ₁.vec.V}
    (h : JacquetMem ρ₁ N x) : JacquetMem ρ₂ N (f.toFun x) := by
  induction h with
  | zero => rw [rh_zero]; exact JacquetMem.zero
  | gen n hn v => rw [f.map_add, rh_neg, f.map_act]; exact JacquetMem.gen n hn _
  | add _ _ ih1 ih2 => rw [f.map_add]; exact JacquetMem.add ih1 ih2
  | smul c _ ih => rw [f.map_smul]; exact JacquetMem.smul c ih

/-- Linear `N`-invariant functionals vanish on `V(N)`. -/
theorem jm_functional {ρ : Rep grp F} {N : SubgroupData G grp} (X : KVec F)
    (φ : ρ.vec.V → X.V)
    (hadd : ∀ x y, φ (ρ.vec.add x y) = X.add (φ x) (φ y))
    (hsmul : ∀ c x, φ (ρ.vec.smul c x) = X.smul c (φ x))
    (hinv : ∀ n, N.mem n → ∀ v, φ (ρ.act n v) = φ v) {x : ρ.vec.V}
    (h : JacquetMem ρ N x) : φ x = X.zero := by
  have hzero : φ ρ.vec.zero = X.zero := by
    rw [← kv_zero_smul ρ.vec ρ.vec.zero, hsmul, kv_zero_smul]
  have hneg : ∀ x, φ (ρ.vec.neg x) = X.neg (φ x) := fun x => by
    rw [← kv_neg_one_smul ρ.vec x, hsmul, kv_neg_one_smul]
  induction h with
  | zero => exact hzero
  | gen n hn v => rw [hadd, hneg, hinv n hn, kv_add_neg]
  | add _ _ ih1 ih2 => rw [hadd, ih1, ih2, X.zero_add]
  | smul c _ ih => rw [hsmul, ih, kv_smul_zero]

end RepBasics

section Frob
variable {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
  (sf : SmoothFilter grp) (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
  (σ : Rep (SubgroupGrp L.M) F)

theorem piv_ext {a b : ParabolicIndVec sf L δ σ} (h : a.fn = b.fn) : a = b := by
  cases a; cases b; cases h; rfl

theorem ind_fn_N (v : ParabolicIndVec sf L δ σ) (n : G) (hn : L.N.mem n) :
    v.fn n = v.fn grp.one := by
  have h := v.equivar (SubgroupGrp L.M).one n hn grp.one
  change v.fn (grp.mul (grp.mul grp.one n) grp.one) = _ at h
  rw [gd_mul_one_one, δ.val_one, σ.act_one, σ.vec.one_smul] at h
  exact h

theorem ind_fn_M (v : ParabolicIndVec sf L δ σ) (m : { x : G // L.M.mem x }) :
    v.fn m.1 = σ.vec.smul (δ.val m) (σ.act m (v.fn grp.one)) := by
  have h := v.equivar m grp.one L.N.one_mem grp.one
  rw [grp.mul_one, grp.mul_one] at h
  exact h

variable {L δ σ} in
/-- The Frobenius evaluation functional. -/
def frobEv {ρ : Rep grp F} (f : RepHom ρ (parabolicIndRep sf L δ σ)) (v : ρ.vec.V) : σ.vec.V :=
  (f.toFun v).fn grp.one

theorem frobEv_jm {ρ : Rep grp F} (f : RepHom ρ (parabolicIndRep sf L δ σ)) {x : ρ.vec.V}
    (h : JacquetMem ρ L.N x) : frobEv sf f x = σ.vec.zero := by
  apply jm_functional σ.vec (frobEv sf f) _ _ _ h
  · intro x y; unfold frobEv; rw [f.map_add]; rfl
  · intro c x; unfold frobEv; rw [f.map_smul]; rfl
  · intro n hn v; unfold frobEv; rw [f.map_act]
    show (f.toFun v).fn (grp.mul grp.one n) = _
    rw [grp.one_mul]; exact ind_fn_N sf L δ σ (f.toFun v) n hn

def frobTo {ρ : Rep grp F} (f : RepHom ρ (parabolicIndRep sf L δ σ)) :
    RepHom (jacquetModule ρ L δ) σ where
  toFun := Quot.lift (frobEv sf f) (fun a b h => by
    have h2 := frobEv_jm sf L δ σ f h
    unfold frobEv at h2 ⊢
    rw [f.map_add, rh_neg] at h2
    exact kv_eq_of_sub σ.vec h2)
  map_add x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    show frobEv sf f (ρ.vec.add a b) = σ.vec.add (frobEv sf f a) (frobEv sf f b)
    unfold frobEv; rw [f.map_add]; rfl
  map_smul c x := by
    induction x using Quot.ind with | _ a =>
    show frobEv sf f (ρ.vec.smul c a) = σ.vec.smul c (frobEv sf f a)
    unfold frobEv; rw [f.map_smul]; rfl
  map_act m x := by
    induction x using Quot.ind with | _ a =>
    show frobEv sf f (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 a)) = σ.act m (frobEv sf f a)
    unfold frobEv
    rw [f.map_smul, f.map_act]
    show σ.vec.smul (F.inv (δ.val m)) ((f.toFun a).fn (grp.mul grp.one m.1)) = _
    rw [grp.one_mul]; erw [ind_fn_M sf L δ σ (f.toFun a) m]
    rw [← σ.vec.mul_smul, fd_inv_mul F _ (δ.val_ne_zero m), σ.vec.one_smul]

theorem frobTo_apply {ρ : Rep grp F} (f : RepHom ρ (parabolicIndRep sf L δ σ)) (v : ρ.vec.V) :
    (frobTo sf L δ σ f).toFun (jacquetMk ρ L.N v) = (f.toFun v).fn grp.one := rfl

theorem jmk_act_N {ρ : Rep grp F} (m : G) (hm : L.M.mem m) (n : G) (hn : L.N.mem n) (w : ρ.vec.V) :
    jacquetMk ρ L.N (ρ.act m (ρ.act n w)) = jacquetMk ρ L.N (ρ.act m w) := by
  apply jmk_eq
  have : ρ.act m (ρ.act n w) = ρ.act (grp.mul (grp.mul m n) (grp.inv m)) (ρ.act m w) := by
    rw [← ρ.act_mul, ← ρ.act_mul, grp.mul_assoc, grp.mul_assoc, grp.inv_mul_cancel, grp.mul_one]
  rw [this]
  exact JacquetMem.gen _ (L.norm m n hm hn) _

def frobFromVec {ρ : Rep grp F} (hsm : IsSmoothRep sf ρ) (g : RepHom (jacquetModule ρ L δ) σ)
    (v : ρ.vec.V) : ParabolicIndVec sf L δ σ where
  fn x := g.toFun (jacquetMk ρ L.N (ρ.act x v))
  equivar m n hn x := by
    rw [ρ.act_mul, ρ.act_mul, jmk_act_N L m.1 m.2 n hn]
    have h1 := g.map_act m (jacquetMk ρ L.N (ρ.act x v))
    have h2 : (jacquetModule ρ L δ).act m (jacquetMk ρ L.N (ρ.act x v)) =
        (jacquetModule ρ L δ).vec.smul (F.inv (δ.val m))
          (jacquetMk ρ L.N (ρ.act m.1 (ρ.act x v))) := rfl
    rw [h2] at h1; erw [g.map_smul] at h1
    rw [← h1, ← σ.vec.mul_smul, F.mul_inv_cancel _ (δ.val_ne_zero m), σ.vec.one_smul]
  smooth := by
    obtain ⟨H, hO, hH⟩ := hsm v
    exact ⟨H, hO, fun x h hh => by
      show g.toFun (jacquetMk ρ L.N (ρ.act (grp.mul x h) v)) = g.toFun (jacquetMk ρ L.N (ρ.act x v))
      rw [ρ.act_mul, hH h hh]⟩

def frobFrom {ρ : Rep grp F} (hsm : IsSmoothRep sf ρ) (g : RepHom (jacquetModule ρ L δ) σ) :
    RepHom ρ (parabolicIndRep sf L δ σ) where
  toFun v := frobFromVec sf L δ σ hsm g v
  map_add v w := by
    apply piv_ext; funext x
    show g.toFun (jacquetMk ρ L.N (ρ.act x (ρ.vec.add v w))) =
      σ.vec.add (g.toFun (jacquetMk ρ L.N (ρ.act x v))) (g.toFun (jacquetMk ρ L.N (ρ.act x w)))
    rw [ρ.act_add]; exact g.map_add (jacquetMk ρ L.N _) (jacquetMk ρ L.N _)
  map_smul c v := by
    apply piv_ext; funext x
    show g.toFun (jacquetMk ρ L.N (ρ.act x (ρ.vec.smul c v))) =
      σ.vec.smul c (g.toFun (jacquetMk ρ L.N (ρ.act x v)))
    rw [ρ.act_smul]; exact g.map_smul c (jacquetMk ρ L.N _)
  map_act h v := by
    apply piv_ext; funext x
    show g.toFun (jacquetMk ρ L.N (ρ.act x (ρ.act h v))) =
      g.toFun (jacquetMk ρ L.N (ρ.act (grp.mul x h) v))
    rw [ρ.act_mul]

theorem frob_left {ρ : Rep grp F} (hsm : IsSmoothRep sf ρ)
    (f : RepHom ρ (parabolicIndRep sf L δ σ)) :
    frobFrom sf L δ σ hsm (frobTo sf L δ σ f) = f := by
  apply rephom_ext; funext v
  apply piv_ext; funext x
  show (f.toFun (ρ.act x v)).fn grp.one = (f.toFun v).fn x
  rw [f.map_act]
  show (f.toFun v).fn (grp.mul grp.one x) = _
  rw [grp.one_mul]

theorem frob_right {ρ : Rep grp F} (hsm : IsSmoothRep sf ρ)
    (g : RepHom (jacquetModule ρ L δ) σ) :
    frobTo sf L δ σ (frobFrom sf L δ σ hsm g) = g := by
  apply rephom_ext; funext q
  induction q using Quot.ind with | _ a =>
  show g.toFun (jacquetMk ρ L.N (ρ.act grp.one a)) = g.toFun (jacquetMk ρ L.N a)
  rw [ρ.act_one]

theorem frobTo_nonzero {ρ : Rep grp F} (f : RepHom ρ (parabolicIndRep sf L δ σ))
    (hf : RepHomNonzero f) : RepHomNonzero (frobTo sf L δ σ f) := by
  obtain ⟨v, hv⟩ := hf
  by_contra hcon
  apply hv
  apply piv_ext; funext x
  have h1 : (frobTo sf L δ σ f).toFun (jacquetMk ρ L.N (ρ.act x v)) = σ.vec.zero := by
    by_contra h2; exact hcon ⟨_, h2⟩
  rw [frobTo_apply, f.map_act] at h1
  change (f.toFun v).fn (grp.mul grp.one x) = σ.vec.zero at h1
  rw [grp.one_mul] at h1
  exact h1

end Frob

theorem nonzero_of_hom {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ₁ ρ₂ : Rep grp F} (f : RepHom ρ₁ ρ₂) (hf : RepHomNonzero f) : RepNonzero ρ₁ := by
  obtain ⟨v, hv⟩ := hf
  refine ⟨v, fun h => hv ?_⟩
  rw [h, rh_zero]

theorem part1 : ∀ {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
      (sf : SmoothFilter grp) (L : LeviDecomp grp)
      (δ : CharData (SubgroupGrp L.M) F)
      (ρ : Rep grp F), IsSmoothRep sf ρ →
      ∀ (σ : Rep (SubgroupGrp L.M) F),
      ∃ (toJ : RepHom ρ (parabolicIndRep sf L δ σ) → RepHom (jacquetModule ρ L δ) σ)
        (fromJ : RepHom (jacquetModule ρ L δ) σ → RepHom ρ (parabolicIndRep sf L δ σ)),
        (∀ f, fromJ (toJ f) = f) ∧ (∀ g, toJ (fromJ g) = g) := by
  intro G grp K F sf L δ ρ hsm σ
  exact ⟨frobTo sf L δ σ, frobFrom sf L δ σ hsm, frob_left sf L δ σ hsm, frob_right sf L δ σ hsm⟩

end OMA.X475720


namespace OMA.X475720
open OMA.S_mo_475720

universe u

section Exact
variable {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}

theorem avg_kill {ρ : Rep grp F} {N : SubgroupData G grp} (avg : UnipotentAveraging ρ N)
    {z : ρ.vec.V} (h : JacquetMem ρ N z) : ∃ i, avg.proj i z = ρ.vec.zero := by
  have hz : ∀ i, avg.proj i ρ.vec.zero = ρ.vec.zero := fun i => by
    calc avg.proj i ρ.vec.zero = avg.proj i (ρ.vec.smul F.zero ρ.vec.zero) := by
          rw [kv_zero_smul]
      _ = ρ.vec.zero := by rw [avg.proj_smul, kv_zero_smul]
  induction h with
  | zero => obtain ⟨i⟩ := avg.nonempty; exact ⟨i, hz i⟩
  | gen n hn v => exact avg.kills_gen n hn v
  | add _ _ ih1 ih2 =>
    obtain ⟨i, hi⟩ := ih1
    obtain ⟨j, hj⟩ := ih2
    obtain ⟨k, hk⟩ := avg.directed i j
    exact ⟨k, by rw [avg.proj_add, (hk _).1 hi, (hk _).2 hj, ρ.vec.zero_add]⟩
  | smul c _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, by rw [avg.proj_smul, hi, kv_smul_zero]⟩

theorem exact_core {ρ : Rep grp F} {N : SubgroupData G grp} (avg : UnipotentAveraging ρ N)
    (W : SubRep ρ) (x : (SubRepToRep W).vec.V) (h : JacquetMem ρ N x.1) :
    JacquetMem (SubRepToRep W) N x := by
  obtain ⟨i, hi⟩ := avg_kill avg h
  have h2 := avg.sub_mem_jacquet W i x
  have h3 : (⟨avg.proj i x.1, avg.preserves_subrep W i x.1 x.2⟩ : (SubRepToRep W).vec.V) =
      (SubRepToRep W).vec.zero := Subtype.ext hi
  rw [h3, kv_neg_zero, kv_add_zero] at h2
  exact h2

end Exact

theorem part2 : ∀ {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
      (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
      (ρ : Rep grp F), UnipotentAveraging ρ L.N → ∀ (W : SubRep ρ),
      ∀ x y : (jacquetModule (SubRepToRep W) L δ).vec.V,
        (jacquetMap L δ (subRepIncl W)).toFun x =
        (jacquetMap L δ (subRepIncl W)).toFun y → x = y := by
  intro G grp K F L δ ρ avg W x y h
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  have h1 : jacquetMk ρ L.N a.1 = jacquetMk ρ L.N b.1 := h
  apply jmk_eq
  apply exact_core avg W
  exact jm_of_eq h1

section SubQ
variable {H : Type u} {hg : GroupData H} {K : Type u} {F : FieldData K}

def SubQ (σ ρ : Rep hg F) : Prop :=
  ∃ (A : SubRep ρ) (h : RepHom (SubRepToRep A) σ), ∀ s, ∃ x, h.toFun x = s

def imageSub {T J : Rep hg F} (α : RepHom T J) : SubRep J where
  mem y := ∃ t, α.toFun t = y
  zero_mem := ⟨T.vec.zero, rh_zero α⟩
  add_mem := fun ⟨t1, h1⟩ ⟨t2, h2⟩ => ⟨T.vec.add t1 t2, by rw [α.map_add, h1, h2]⟩
  neg_mem := fun ⟨t, h⟩ => ⟨T.vec.neg t, by rw [rh_neg, h]⟩
  smul_mem := fun c _ ⟨t, h⟩ => ⟨T.vec.smul c t, by rw [α.map_smul, h]⟩
  act_mem := fun g _ ⟨t, h⟩ => ⟨T.act g t, by rw [α.map_act, h]⟩

def rhComp {ρ₁ ρ₂ ρ₃ : Rep hg F} (g : RepHom ρ₂ ρ₃) (f : RepHom ρ₁ ρ₂) : RepHom ρ₁ ρ₃ where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul c x := by rw [f.map_smul, g.map_smul]
  map_act a x := by rw [f.map_act, g.map_act]

theorem surj_of_irr {τ σ : Rep hg F} (g : RepHom τ σ) (hgn : RepHomNonzero g)
    (hσ : IsIrreducible σ) : ∀ s, ∃ t, g.toFun t = s := by
  rcases hσ.2 (imageSub g) with h | h
  · exfalso
    obtain ⟨v, hv⟩ := hgn
    exact hv (h _ ⟨v, rfl⟩)
  · exact h

theorem subQ_of_push {T J σ : Rep hg F} (α : RepHom T J) (β : RepHom T σ)
    (hβ : ∀ s, ∃ t, β.toFun t = s)
    (hc : ∀ t t', α.toFun t = α.toFun t' → β.toFun t = β.toFun t') : SubQ σ J := by
  classical
  have key : ∀ (y : (SubRepToRep (imageSub α)).vec.V) t, α.toFun t = y.1 →
      β.toFun (Classical.choose y.2) = β.toFun t := fun y t ht =>
    hc _ _ ((Classical.choose_spec y.2).trans ht.symm)
  refine ⟨imageSub α,
    { toFun := fun y => β.toFun (Classical.choose y.2)
      map_add := ?_, map_smul := ?_, map_act := ?_ }, ?_⟩
  · intro y1 y2
    rw [key ((SubRepToRep (imageSub α)).vec.add y1 y2)
      (T.vec.add (Classical.choose y1.2) (Classical.choose y2.2)) ?_, β.map_add]
    show α.toFun _ = J.vec.add y1.1 y2.1
    rw [α.map_add, Classical.choose_spec y1.2, Classical.choose_spec y2.2]
  · intro c y
    rw [key ((SubRepToRep (imageSub α)).vec.smul c y)
      (T.vec.smul c (Classical.choose y.2)) ?_, β.map_smul]
    show α.toFun _ = J.vec.smul c y.1
    rw [α.map_smul, Classical.choose_spec y.2]
  · intro a y
    rw [key ((SubRepToRep (imageSub α)).act a y)
      (T.act a (Classical.choose y.2)) ?_, β.map_act]
    show α.toFun _ = J.act a y.1
    rw [α.map_act, Classical.choose_spec y.2]
  · intro s
    obtain ⟨t, rfl⟩ := hβ s
    exact ⟨⟨α.toFun t, t, rfl⟩, key _ t rfl⟩

theorem isSubq_of_subQ {σ ρ : Rep hg F} (h : SubQ σ ρ) : IsSubquotient σ ρ := by
  obtain ⟨A, f, hf⟩ := h
  refine ⟨A,
    { mem := fun v => ∃ hv : A.mem v, f.toFun ⟨v, hv⟩ = σ.vec.zero
      zero_mem := ⟨A.zero_mem, rh_zero f⟩
      add_mem := fun {x y} ⟨hx, h1⟩ ⟨hy, h2⟩ => ⟨A.add_mem hx hy, by
        have := f.map_add ⟨x, hx⟩ ⟨y, hy⟩
        rw [h1, h2, σ.vec.zero_add] at this; exact this⟩
      neg_mem := fun {x} ⟨hx, h1⟩ => ⟨A.neg_mem hx, by
        have := rh_neg f ⟨x, hx⟩
        rw [h1, kv_neg_zero] at this; exact this⟩
      smul_mem := fun c {x} ⟨hx, h1⟩ => ⟨A.smul_mem c hx, by
        have := f.map_smul c ⟨x, hx⟩
        rw [h1, kv_smul_zero] at this; exact this⟩
      act_mem := fun g {x} ⟨hx, h1⟩ => ⟨A.act_mem g hx, by
        have := f.map_act g ⟨x, hx⟩
        rw [h1, rep_act_zero] at this; exact this⟩ },
    fun v ⟨hv, _⟩ => hv, f, hf, fun x => ⟨fun h => ⟨x.2, h⟩, fun ⟨_, h⟩ => h⟩⟩

theorem subQ_of_isSubq {σ ρ : Rep hg F} (h : IsSubquotient σ ρ) : SubQ σ ρ := by
  obtain ⟨W1, _, _, f, hf, _⟩ := h
  exact ⟨W1, f, hf⟩

theorem filt_step {J σ : Rep hg F} (fil : FiniteFiltration J) (A : SubRep J)
    (h : RepHom (SubRepToRep A) σ) (hs : ∀ s, ∃ x, h.toFun x = s) (hσ : IsIrreducible σ) :
    ∃ i : Fin fil.len,
      (∀ x : (SubRepToRep A).vec.V, (fil.sub ⟨i.1, Nat.lt_succ_of_lt i.2⟩).mem x.1 →
        h.toFun x = σ.vec.zero) ∧
      (∀ s, ∃ x : (SubRepToRep A).vec.V,
        (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).mem x.1 ∧ h.toFun x = s) := by
  classical
  let P : ℕ → Prop := fun k => ∃ hk : k ≤ fil.len, ∃ x : (SubRepToRep A).vec.V,
    (fil.sub ⟨k, Nat.lt_succ_of_le hk⟩).mem x.1 ∧ h.toFun x ≠ σ.vec.zero
  have hex : ∃ k, P k := by
    obtain ⟨s, hs0⟩ := hσ.1
    obtain ⟨x, hx⟩ := hs s
    exact ⟨fil.len, le_refl _, x, fil.top_univ _, by rw [hx]; exact hs0⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ k, k < Nat.find hex → ¬ P k := fun k hk => Nat.find_min hex hk
  obtain ⟨hk, x0, hx0F, hx0⟩ := hspec
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    revert hk x0 hx0F hx0
    rw [h0]
    intro hk x0 hx0F hx0
    apply hx0
    have : x0 = (SubRepToRep A).vec.zero := Subtype.ext (fil.bot_zero _ hx0F)
    rw [this, rh_zero]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hjlt : j < fil.len := by omega
  refine ⟨⟨j, hjlt⟩, ?_, ?_⟩
  · intro x hx
    by_contra hcon
    exact hmin j (by omega) ⟨Nat.le_of_lt hjlt, x, hx, hcon⟩
  · let W : SubRep σ :=
      { mem := fun s => ∃ x : (SubRepToRep A).vec.V,
          (fil.sub ⟨j + 1, Nat.succ_lt_succ hjlt⟩).mem x.1 ∧ h.toFun x = s
        zero_mem := ⟨(SubRepToRep A).vec.zero, (fil.sub _).zero_mem, rh_zero h⟩
        add_mem := fun ⟨x1, h1, e1⟩ ⟨x2, h2, e2⟩ =>
          ⟨(SubRepToRep A).vec.add x1 x2, (fil.sub _).add_mem h1 h2, by rw [h.map_add, e1, e2]⟩
        neg_mem := fun ⟨x1, h1, e1⟩ =>
          ⟨(SubRepToRep A).vec.neg x1, (fil.sub _).neg_mem h1, by rw [rh_neg, e1]⟩
        smul_mem := fun c _ ⟨x1, h1, e1⟩ =>
          ⟨(SubRepToRep A).vec.smul c x1, (fil.sub _).smul_mem c h1, by rw [h.map_smul, e1]⟩
        act_mem := fun g _ ⟨x1, h1, e1⟩ =>
          ⟨(SubRepToRep A).act g x1, (fil.sub _).act_mem g h1, by rw [h.map_act, e1]⟩ }
    rcases hσ.2 W with hW | hW
    · exfalso
      revert hk x0 hx0F hx0
      rw [hj]
      intro hk x0 hx0F hx0
      exact hx0 (hW _ ⟨x0, hx0F, rfl⟩)
    · exact hW

def interSub {ρ : Rep hg F} (A B : SubRep ρ) : SubRep ρ where
  mem v := A.mem v ∧ B.mem v
  zero_mem := ⟨A.zero_mem, B.zero_mem⟩
  add_mem := fun h1 h2 => ⟨A.add_mem h1.1 h2.1, B.add_mem h1.2 h2.2⟩
  neg_mem := fun h1 => ⟨A.neg_mem h1.1, B.neg_mem h1.2⟩
  smul_mem := fun c _ h1 => ⟨A.smul_mem c h1.1, B.smul_mem c h1.2⟩
  act_mem := fun g _ h1 => ⟨A.act_mem g h1.1, B.act_mem g h1.2⟩

def restrHom {ρ τ : Rep hg F} {A B : SubRep ρ} (hAB : ∀ v, A.mem v → B.mem v)
    (f : RepHom (SubRepToRep B) τ) : RepHom (SubRepToRep A) τ where
  toFun x := f.toFun ⟨x.1, hAB x.1 x.2⟩
  map_add x y := f.map_add ⟨x.1, hAB x.1 x.2⟩ ⟨y.1, hAB y.1 y.2⟩
  map_smul c x := f.map_smul c ⟨x.1, hAB x.1 x.2⟩
  map_act g x := f.map_act g ⟨x.1, hAB x.1 x.2⟩

theorem subQ_piece {J σ piece : Rep hg F} (F1 F0 A : SubRep J)
    (h : RepHom (SubRepToRep A) σ)
    (h0 : ∀ x : (SubRepToRep A).vec.V, F0.mem x.1 → h.toFun x = σ.vec.zero)
    (h1 : ∀ s, ∃ x : (SubRepToRep A).vec.V, F1.mem x.1 ∧ h.toFun x = s)
    (q : RepHom (SubRepToRep F1) piece)
    (hq : ∀ x, q.toFun x = piece.vec.zero ↔ F0.mem x.1) : SubQ σ piece := by
  apply subQ_of_push (T := SubRepToRep (interSub A F1))
    (restrHom (A := interSub A F1) (B := F1) (fun v hv => hv.2) q)
    (restrHom (A := interSub A F1) (B := A) (fun v hv => hv.1) h)
  · intro s
    obtain ⟨x, hx, rfl⟩ := h1 s
    exact ⟨⟨x.1, x.2, hx⟩, rfl⟩
  · intro t t' he
    have e1 := rh_sub (restrHom (A := interSub A F1) (B := F1) (fun v hv => hv.2) q) t t'
    rw [he, kv_add_neg] at e1
    have e2 := rh_sub (restrHom (A := interSub A F1) (B := A) (fun v hv => hv.1) h) t t'
    generalize (SubRepToRep (interSub A F1)).vec.add t ((SubRepToRep (interSub A F1)).vec.neg t') = d
      at e1 e2
    obtain ⟨dv, dp⟩ := d
    have hF0 : F0.mem dv := (hq ⟨dv, dp.2⟩).1 e1
    have e3 : h.toFun ⟨dv, dp.1⟩ = σ.vec.zero := h0 ⟨dv, dp.1⟩ hF0
    exact kv_eq_of_sub σ.vec (e2.symm.trans e3)

theorem jmap_surj {G : Type u} {grp : GroupData G} {ρ₁ ρ₂ : Rep grp F} (L : LeviDecomp grp)
    (δ : CharData (SubgroupGrp L.M) F) (f : RepHom ρ₁ ρ₂) (hf : ∀ y, ∃ x, f.toFun x = y) :
    ∀ y, ∃ x, (jacquetMap L δ f).toFun x = y := by
  intro y
  induction y using Quot.ind with | _ a =>
  obtain ⟨x, rfl⟩ := hf a
  exact ⟨jacquetMk ρ₁ L.N x, rfl⟩

end SubQ

theorem ind_smooth {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
    (σ : Rep (SubgroupGrp L.M) F) : IsSmoothRep sf (parabolicIndRep sf L δ σ) := by
  intro v
  obtain ⟨H, hO, hH⟩ := v.smooth
  exact ⟨H, hO, fun h hh => piv_ext sf L δ σ (funext fun x => hH x h hh)⟩

theorem part3_one (S : SplitParabolicSystem.{u})
    (χ : CharData (SubgroupGrp (S.levi S.borelIdx).M) S.F)
    (π : Rep S.grp S.F)
    (hsm : IsSmoothRep S.sf π)
    (hcf : IsCompositionFactor π
        (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ))) :
    RepNonzero (jacquetModule π (S.levi S.borelIdx) (S.modChar S.borelIdx)) := by
  obtain ⟨hirr, W1, W2, _, f, hfs, _⟩ := hcf
  obtain ⟨p, σ, hσ, hcusp, φ, hφ⟩ := S.jacquet_subrep π hsm hirr
  by_cases hp : p = S.borelIdx
  · subst hp
    exact nonzero_of_hom _ (frobTo_nonzero S.sf _ _ σ φ hφ)
  · exfalso
    apply hcusp hp
    have hI := ind_smooth S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)
    have avg := S.averaging p _ hI
    have hg := surj_of_irr _ (frobTo_nonzero S.sf _ _ σ φ hφ) hσ
    have hsub := subQ_of_push (jacquetMap (S.levi p) (S.modChar p) (subRepIncl W1))
      (rhComp (frobTo S.sf (S.levi p) (S.modChar p) σ φ) (jacquetMap (S.levi p) (S.modChar p) f))
      (by
        intro s
        obtain ⟨t, rfl⟩ := hg s
        obtain ⟨t', rfl⟩ := jmap_surj (S.levi p) (S.modChar p) f hfs t
        exact ⟨t', rfl⟩)
      (fun t t' he => by rw [part2 (S.levi p) (S.modChar p) _ avg W1 t t' he])
    obtain ⟨fil, hfil⟩ := S.geom_lemma p χ
    obtain ⟨A, h, hs⟩ := hsub
    obtain ⟨i, h0, h1⟩ := filt_step fil A h hs hσ
    obtain ⟨w, q, hqs, hqk⟩ := hfil i
    have hsq := isSubq_of_subQ (subQ_piece _ _ A h h0 h1 q hqk)
    obtain ⟨f', hf'⟩ := S.supercuspidal_splits p σ (S.wAct w χ) hσ hcusp hsq
    exact nonzero_of_hom _ (frobTo_nonzero (S.leviSmooth p) (S.borelInLevi p)
      (S.borelInLeviMod p) _ f' hf')

end OMA.X475720


namespace OMA.X475720
open OMA.S_mo_475720

universe u

open Classical in
noncomputable def fdField {K : Type u} (F : FieldData K) : Field K :=
  letI i0 : Zero K := ⟨F.zero⟩
  letI i2 : Add K := ⟨F.add⟩
  letI i3 : Neg K := ⟨F.neg⟩
  { add := F.add
    zero := F.zero
    neg := F.neg
    mul := F.mul
    one := F.one
    inv a := if a = F.zero then F.zero else F.inv a
    sub a b := F.add a (F.neg b)
    div a b := F.mul a (if b = F.zero then F.zero else F.inv b)
    add_assoc := F.add_assoc
    zero_add := F.zero_add
    add_zero := fd_add_zero F
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := F.add_left_neg
    add_comm := F.add_comm
    mul_assoc := F.mul_assoc
    one_mul := F.one_mul
    mul_one := fd_mul_one F
    left_distrib := F.left_distrib
    right_distrib a b c := by
      show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
      rw [F.mul_comm, F.left_distrib, F.mul_comm c, F.mul_comm c]
    zero_mul := fd_zero_mul F
    mul_zero := fd_mul_zero F
    mul_comm := F.mul_comm
    exists_pair_ne := ⟨F.one, F.zero, F.one_ne_zero⟩
    mul_inv_cancel a ha := by
      have ha' : a ≠ F.zero := ha
      show F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
      rw [if_neg ha']
      exact F.mul_inv_cancel a ha'
    inv_zero := by
      show (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
      rw [if_pos rfl]
    sub_eq_add_neg _ _ := rfl
    div_eq_mul_inv _ _ := rfl
    nnqsmul := _
    qsmul := _ }

theorem klin_zero {K : Type u} {F : FieldData K} {V₁ V₂ : KVec F} (e : KLinMap V₁ V₂) :
    e.toFun V₁.zero = V₂.zero := by
  rw [← kv_zero_smul V₁ V₁.zero, e.map_smul, kv_zero_smul]

theorem chain_bound {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) {ρ : Rep grp F} (hρ : IsSmoothRep sf ρ) (L : LeviDecomp grp)
    (δ : CharData (SubgroupGrp L.M) F) (avg : UnipotentAveraging ρ L.N) (d : ℕ)
    (emb : KLinMap (jacquetModule ρ L δ).vec (CoordVec F d))
    (hinj : ∀ x y, emb.toFun x = emb.toFun y → x = y)
    (fil : FiniteFiltration ρ) (hcs : IsCompositionSeries ρ fil)
    (hnz : ∀ π : Rep grp F, IsSmoothRep sf π → IsCompositionFactor π ρ →
      RepNonzero (jacquetModule π L δ)) : fil.len ≤ d := by
  let _ := fdField F
  let U : SubRep ρ → Submodule K (Fin d → K) := fun W =>
    { carrier := {y | ∃ v, W.mem v ∧ emb.toFun (jacquetMk ρ L.N v) = y}
      zero_mem' := ⟨ρ.vec.zero, W.zero_mem, klin_zero emb⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨ρ.vec.add a b, W.add_mem ha hb,
          emb.map_add (jacquetMk ρ L.N a) (jacquetMk ρ L.N b)⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        exact ⟨ρ.vec.smul c a, W.smul_mem c ha, emb.map_smul c (jacquetMk ρ L.N a)⟩ }
  have hlt : ∀ i : Fin fil.len, U (fil.sub ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <
      U (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
    intro i
    refine lt_of_le_of_ne ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, fil.mono i v hv, rfl⟩
    · intro heq
      obtain ⟨π, hirr, f, hfs, hfk⟩ := hcs i
      have hπs : IsSmoothRep sf π := by
        intro y
        obtain ⟨x, rfl⟩ := hfs y
        obtain ⟨H, hO, hH⟩ := hρ x.1
        exact ⟨H, hO, fun h hh => by
          rw [← f.map_act]; congr 1; exact Subtype.ext (hH h hh)⟩
      have hcf : IsCompositionFactor π ρ := ⟨hirr, _, _, fil.mono i, f, hfs, hfk⟩
      obtain ⟨q, hq⟩ := hnz π hπs hcf
      obtain ⟨y, rfl⟩ := Quot.exists_rep q
      obtain ⟨x, rfl⟩ := hfs y
      have hx : emb.toFun (jacquetMk ρ L.N x.1) ∈ U (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) :=
        ⟨x.1, x.2, rfl⟩
      rw [← heq] at hx
      obtain ⟨w, hw, hwe⟩ := hx
      have h1 := hinj _ _ hwe
      have h2 := jm_of_eq h1.symm
      have hw' := fil.mono i w hw
      have h3 := exact_core avg (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
        ((SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).vec.add x
          ((SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).vec.neg ⟨w, hw'⟩)) h2
      have h4 := jm_map f h3
      have h5 : f.toFun ⟨w, hw'⟩ = π.vec.zero := (hfk _).2 hw
      have e := rh_sub f x ⟨w, hw'⟩
      rw [h5, kv_neg_zero, kv_add_zero] at e
      rw [e] at h4
      exact hq (jmk_eq (by rw [kv_neg_zero, kv_add_zero]; exact h4))
  have hchain : ∀ k (hk : k ≤ fil.len),
      k ≤ Module.finrank K (U (fil.sub ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have hl := Submodule.finrank_lt_finrank_of_lt (hlt ⟨k, hk⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 hl)
  have h1 := hchain fil.len le_rfl
  have h2 := Submodule.finrank_le (U (fil.sub ⟨fil.len, Nat.lt_succ_of_le le_rfl⟩))
  rw [Module.finrank_fin_fun] at h2
  exact le_trans h1 h2

theorem part4_one (S : SplitParabolicSystem.{u})
    (χ : CharData (SubgroupGrp (S.levi S.borelIdx).M) S.F)
    (d : Nat)
    (emb : KLinMap
        (jacquetModule
          (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ))
          (S.levi S.borelIdx) (S.modChar S.borelIdx)).vec
        (CoordVec S.F d))
    (hinj : ∀ x y, emb.toFun x = emb.toFun y → x = y)
    (fil : FiniteFiltration
        (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)))
    (hcs : IsCompositionSeries
        (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)) fil) :
    fil.len ≤ d := by
  have hI := ind_smooth S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)
  exact chain_bound S.sf hI (S.levi S.borelIdx) (S.modChar S.borelIdx)
    (S.averaging S.borelIdx _ hI) d emb hinj fil hcs
    (fun π hs hcf => part3_one S χ π hs hcf)

end OMA.X475720


namespace OMA.X475720
open OMA.S_mo_475720

/-! ### `RatQ` embeds into `ℚ` -/

def toQ : RatQ → ℚ := Quot.lift (fun a : Int × Nat => (a.1 : ℚ) / ((a.2 : ℚ) + 1)) (by
  intro a b h
  unfold RatRel at h
  simp only [Int.ofNat_eq_natCast] at h
  have hq : ((a.1 * ((b.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) = ((b.1 * ((a.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [h]
  push_cast at hq
  have ha : (a.2 : ℚ) + 1 ≠ 0 := by positivity
  have hb : (b.2 : ℚ) + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff ha hb]
  linarith)

theorem toQ_mk (n : Int) (d : Nat) : toQ (ratMk n d) = (n : ℚ) / ((d : ℚ) + 1) := rfl

theorem natsub_cast (a b : ℕ) : ((((a + 1) * (b + 1) - 1 : ℕ) : ℚ) + 1) = ((a : ℚ) + 1) * ((b : ℚ) + 1) := by
  have h : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have h2 : ((((a + 1) * (b + 1) - 1 + 1 : ℕ)) : ℚ) = (((a + 1) * (b + 1) : ℕ) : ℚ) := by rw [h]
  push_cast at h2
  exact h2

theorem toQ_add (x y : RatQ) : toQ (ratField.add x y) = toQ x + toQ y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  show toQ (ratMk (a.1 * Int.ofNat (b.2 + 1) + b.1 * Int.ofNat (a.2 + 1)) ((a.2 + 1) * (b.2 + 1) - 1)) =
    toQ (ratMk a.1 a.2) + toQ (ratMk b.1 b.2)
  rw [toQ_mk, toQ_mk, toQ_mk, natsub_cast]
  simp only [Int.ofNat_eq_natCast]
  push_cast
  have ha : (a.2 : ℚ) + 1 ≠ 0 := by positivity
  have hb : (b.2 : ℚ) + 1 ≠ 0 := by positivity
  field_simp

theorem toQ_mul (x y : RatQ) : toQ (ratField.mul x y) = toQ x * toQ y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  show toQ (ratMk (a.1 * b.1) ((a.2 + 1) * (b.2 + 1) - 1)) =
    toQ (ratMk a.1 a.2) * toQ (ratMk b.1 b.2)
  rw [toQ_mk, toQ_mk, toQ_mk, natsub_cast]
  push_cast
  have ha : (a.2 : ℚ) + 1 ≠ 0 := by positivity
  have hb : (b.2 : ℚ) + 1 ≠ 0 := by positivity
  field_simp

theorem toQ_neg (x : RatQ) : toQ (ratField.neg x) = - toQ x := by
  induction x using Quot.ind with | _ a =>
  show toQ (ratMk (-a.1) a.2) = - toQ (ratMk a.1 a.2)
  rw [toQ_mk, toQ_mk]
  push_cast
  ring

theorem toQ_zero : toQ ratField.zero = 0 := by
  show toQ (ratMk 0 0) = 0
  rw [toQ_mk]; simp

theorem toQ_one : toQ ratField.one = 1 := by
  show toQ (ratMk 1 0) = 1
  rw [toQ_mk]; simp

theorem toQ_inj {x y : RatQ} (h : toQ x = toQ y) : x = y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply Quot.sound
  unfold RatRel
  have h' : toQ (ratMk a.1 a.2) = toQ (ratMk b.1 b.2) := h
  rw [toQ_mk, toQ_mk] at h'
  have ha : (a.2 : ℚ) + 1 ≠ 0 := by positivity
  have hb : (b.2 : ℚ) + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff ha hb] at h'
  simp only [Int.ofNat_eq_natCast]
  have : ((a.1 * ((b.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) = ((b.1 * ((a.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast this

theorem toQ_inv (x : RatQ) (hx : toQ x ≠ 0) : toQ (ratField.inv x) = (toQ x)⁻¹ := by
  have hx' : x ≠ ratField.zero := fun h => hx (by rw [h, toQ_zero])
  have h := congrArg toQ (ratField.mul_inv_cancel x hx')
  rw [toQ_mul, toQ_one] at h
  field_simp
  linarith

theorem toQ_ne {x y : RatQ} (h : toQ x ≠ toQ y) : x ≠ y := fun e => h (e ▸ rfl)

end OMA.X475720


namespace OMA.X475720
open OMA.S_mo_475720

/-! ### Coset representatives and the Bruhat-type decomposition of `GL_2(𝔽_3)` -/

def rr : Fin 4 → GL2F3
  | 0 => ⟨1, 0, 0, 1, by decide⟩
  | 1 => ⟨1, 0, 1, 1, by decide⟩
  | 2 => ⟨1, 0, 2, 1, by decide⟩
  | 3 => ⟨0, 1, 1, 0, by decide⟩

def ptOf (x : GL2F3) : Fin 4 := p1Act x 0

def bOf (x : GL2F3) : GL2F3 := gl2Mul x (gl2Inv (rr (ptOf x)))

def mOf (x : GL2F3) : GL2F3 :=
  if h : (((bOf x).a.1 * (bOf x).d.1 + 2 * ((0 : Fin 3).1 * (0 : Fin 3).1)) % 3) ≠ 0 then
    ⟨(bOf x).a, 0, 0, (bOf x).d, h⟩
  else gl2Grp.one

def nOf (x : GL2F3) : GL2F3 :=
  ⟨1, (bOf x).a * (bOf x).b, 0, 1, by simp⟩

theorem gl2_forall {P : GL2F3 → Prop}
    (h : ∀ a b c d : Fin 3, ∀ hd : ((a.1 * d.1 + 2 * (b.1 * c.1)) % 3) ≠ 0, P ⟨a, b, c, d, hd⟩) :
    ∀ x, P x := fun x => by cases x; exact h _ _ _ _ _

theorem decomp_all : ∀ x : GL2F3,
    x = gl2Mul (gl2Mul (mOf x) (nOf x)) (rr (ptOf x)) ∧ (mOf x).b.1 = 0 ∧ (mOf x).c.1 = 0 :=
  gl2_forall (by decide)

theorem nOf_mem (x : GL2F3) : gl2Borel.N.mem (nOf x) := ⟨rfl, rfl, rfl⟩

theorem mOf_mem (x : GL2F3) : gl2Borel.M.mem (mOf x) := ⟨(decomp_all x).2.1, (decomp_all x).2.2⟩

end OMA.X475720


namespace OMA.X475720
open OMA.S_mo_475720

theorem ptOf_rr : ∀ j : Fin 4, ptOf (rr j) = j := by decide

theorem mOf_rr : ∀ j : Fin 4, mOf (rr j) = gl2Grp.one := by decide

theorem decomp_equiv_aux : ∀ ma md nb : Fin 3,
    ∀ hm : ((ma.1 * md.1 + 2 * ((0 : Fin 3).1 * (0 : Fin 3).1)) % 3) ≠ 0,
    ∀ x : GL2F3,
      mOf (gl2Mul (gl2Mul ⟨ma, 0, 0, md, hm⟩ ⟨1, nb, 0, 1, by simp⟩) x) =
        gl2Mul ⟨ma, 0, 0, md, hm⟩ (mOf x) ∧
      ptOf (gl2Mul (gl2Mul ⟨ma, 0, 0, md, hm⟩ ⟨1, nb, 0, 1, by simp⟩) x) = ptOf x := by
  intro ma md nb hm
  exact gl2_forall (by revert ma md nb hm; decide)

theorem decomp_equiv (m n x : GL2F3) (hm : gl2Borel.M.mem m) (hn : gl2Borel.N.mem n) :
    mOf (gl2Mul (gl2Mul m n) x) = gl2Mul m (mOf x) ∧
      ptOf (gl2Mul (gl2Mul m n) x) = ptOf x := by
  obtain ⟨ma, mb, mc, md, hdm⟩ := m
  obtain ⟨na, nb, nc, nd, hdn⟩ := n
  obtain ⟨hmb, hmc⟩ := hm
  obtain ⟨hna, hnc, hnd⟩ := hn
  have e1 : mb = 0 := Fin.ext hmb
  have e2 : mc = 0 := Fin.ext hmc
  have e3 : na = 1 := Fin.ext hna
  have e4 : nc = 0 := Fin.ext hnc
  have e5 : nd = 1 := Fin.ext hnd
  subst e1 e2 e3 e4 e5
  exact decomp_equiv_aux ma md nb hdm x

def trivSub : SubgroupData GL2F3 gl2Grp where
  mem h := h = gl2Grp.one
  one_mem := rfl
  mul_mem := by rintro _ _ rfl rfl; exact gl2Grp.one_mul _
  inv_mem := by rintro _ rfl; rfl

abbrev IndQ (χ : CharData (SubgroupGrp gl2Borel.M) ratField) : Rep gl2Grp ratField :=
  parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep χ)

def mkInd (χ : CharData (SubgroupGrp gl2Borel.M) ratField) (a : Fin 4 → RatQ) :
    ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep χ) where
  fn x := ratField.mul (χ.val ⟨mOf x, mOf_mem x⟩) (a (ptOf x))
  equivar m n hn x := by
    obtain ⟨h1, h2⟩ := decomp_equiv m.1 n x m.2 hn
    have hs : (⟨mOf (gl2Mul (gl2Mul m.1 n) x), mOf_mem _⟩ : { x // gl2Borel.M.mem x }) =
        (SubgroupGrp gl2Borel.M).mul m ⟨mOf x, mOf_mem x⟩ := Subtype.ext h1
    show ratField.mul (χ.val ⟨mOf (gl2Mul (gl2Mul m.1 n) x), mOf_mem _⟩)
        (a (ptOf (gl2Mul (gl2Mul m.1 n) x))) =
      ratField.mul ratField.one (ratField.mul (χ.val m)
        (ratField.mul (χ.val ⟨mOf x, mOf_mem x⟩) (a (ptOf x))))
    rw [hs, χ.val_mul, h2, ratField.one_mul, ratField.mul_assoc]
  smooth := ⟨trivSub, trivial, fun g h hh => by
    have hh' : h = gl2Grp.one := hh
    subst hh'
    show ratField.mul (χ.val ⟨mOf (gl2Grp.mul g gl2Grp.one), _⟩) (a (ptOf (gl2Grp.mul g gl2Grp.one))) =
      ratField.mul (χ.val ⟨mOf g, _⟩) (a (ptOf g))
    simp only [gl2Grp.mul_one]⟩

theorem mkInd_rr (χ : CharData (SubgroupGrp gl2Borel.M) ratField) (a : Fin 4 → RatQ) (j : Fin 4) :
    (mkInd χ a).fn (rr j) = a j := by
  have hs : (⟨mOf (rr j), mOf_mem _⟩ : { x // gl2Borel.M.mem x }) = (SubgroupGrp gl2Borel.M).one :=
    Subtype.ext (mOf_rr j)
  show ratField.mul (χ.val ⟨mOf (rr j), mOf_mem _⟩) (a (ptOf (rr j))) = a j
  rw [hs, χ.val_one, ratField.one_mul, ptOf_rr]

theorem ind_val (χ : CharData (SubgroupGrp gl2Borel.M) ratField)
    (f : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep χ)) (x : GL2F3) :
    f.fn x = ratField.mul ratField.one
      (ratField.mul (χ.val ⟨mOf x, mOf_mem x⟩) (f.fn (rr (ptOf x)))) := by
  have h := f.equivar ⟨mOf x, mOf_mem x⟩ (nOf x) (nOf_mem x) (rr (ptOf x))
  change f.fn (gl2Mul (gl2Mul (mOf x) (nOf x)) (rr (ptOf x))) = _ at h
  rw [← (decomp_all x).1] at h
  exact h

theorem ind_ext (χ : CharData (SubgroupGrp gl2Borel.M) ratField)
    (f f' : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep χ))
    (h : ∀ j, f.fn (rr j) = f'.fn (rr j)) : f = f' := by
  apply piv_ext
  funext x
  rw [ind_val χ f x, ind_val χ f' x, h]

theorem act_coord (χ : CharData (SubgroupGrp gl2Borel.M) ratField)
    (f : (IndQ χ).vec.V) (g : GL2F3) (j : Fin 4) :
    ((IndQ χ).act g f).fn (rr j) = ratField.mul ratField.one
      (ratField.mul (χ.val ⟨mOf (gl2Mul (rr j) g), mOf_mem _⟩)
        (f.fn (rr (ptOf (gl2Mul (rr j) g))))) :=
  ind_val χ f (gl2Mul (rr j) g)

end OMA.X475720


namespace OMA.X475720
open OMA.S_mo_475720

def uu : GL2F3 := ⟨1, 1, 0, 1, by decide⟩
def tt : GL2F3 := ⟨1, 0, 0, 2, by decide⟩
def ww : GL2F3 := ⟨0, 1, 1, 0, by decide⟩

abbrev IR : Rep gl2Grp ratField := IndQ gl2ChiReg

def ev (f : IR.vec.V) (x : GL2F3) : RatQ :=
  ParabolicIndVec.fn (sf := gl2Smooth) (L := gl2Borel) (δ := gl2TrivDelta) (σ := CharRep gl2ChiReg) f x

def cq (f : IR.vec.V) (j : Fin 4) : ℚ := toQ (ev f (rr j))

theorem ev_add (a b : IR.vec.V) (x : GL2F3) : ev (IR.vec.add a b) x = ratField.add (ev a x) (ev b x) :=
  rfl

theorem ev_smul (c : RatQ) (a : IR.vec.V) (x : GL2F3) :
    ev (IR.vec.smul c a) x = ratField.mul c (ev a x) := rfl

theorem ev_act (g : GL2F3) (a : IR.vec.V) (x : GL2F3) : ev (IR.act g a) x = ev a (gl2Mul x g) := rfl

theorem ev_zero (x : GL2F3) : ev IR.vec.zero x = ratField.zero := rfl

theorem cq_add (a b : IR.vec.V) (j : Fin 4) : cq (IR.vec.add a b) j = cq a j + cq b j := by
  unfold cq; rw [ev_add, toQ_add]

theorem cq_smul (c : RatQ) (a : IR.vec.V) (j : Fin 4) : cq (IR.vec.smul c a) j = toQ c * cq a j := by
  unfold cq; rw [ev_smul, toQ_mul]

theorem chiReg_q (m : { x // gl2Borel.M.mem x }) :
    toQ (gl2ChiReg.val m) = if m.1.a.1 = 1 then 1 else -1 := by
  show toQ (if m.1.a.1 = 1 then ratField.one else ratField.neg ratField.one) = _
  split_ifs
  · exact toQ_one
  · rw [toQ_neg, toQ_one]

theorem ev_val (f : IR.vec.V) (x : GL2F3) :
    ev f x = ratField.mul ratField.one
      (ratField.mul (gl2ChiReg.val ⟨mOf x, mOf_mem x⟩) (ev f (rr (ptOf x)))) :=
  ind_val gl2ChiReg f x

theorem cq_act (f : IR.vec.V) (g : GL2F3) (j : Fin 4) :
    cq (IR.act g f) j = (if (mOf (gl2Mul (rr j) g)).a.1 = 1 then 1 else -1) *
      cq f (ptOf (gl2Mul (rr j) g)) := by
  unfold cq
  rw [ev_act, ev_val, toQ_mul, toQ_mul, toQ_one, one_mul, chiReg_q]

theorem cq_u0 (f : IR.vec.V) : cq (IR.act uu f) 0 = cq f 0 := by
  rw [cq_act, show ptOf (gl2Mul (rr 0) uu) = 0 by decide,
    show (mOf (gl2Mul (rr 0) uu)).a.1 = 1 by decide]; norm_num
theorem cq_u1 (f : IR.vec.V) : cq (IR.act uu f) 1 = - cq f 2 := by
  rw [cq_act, show ptOf (gl2Mul (rr 1) uu) = 2 by decide,
    show (mOf (gl2Mul (rr 1) uu)).a.1 = 2 by decide]; norm_num
theorem cq_u2 (f : IR.vec.V) : cq (IR.act uu f) 2 = cq f 3 := by
  rw [cq_act, show ptOf (gl2Mul (rr 2) uu) = 3 by decide,
    show (mOf (gl2Mul (rr 2) uu)).a.1 = 1 by decide]; norm_num
theorem cq_u3 (f : IR.vec.V) : cq (IR.act uu f) 3 = - cq f 1 := by
  rw [cq_act, show ptOf (gl2Mul (rr 3) uu) = 1 by decide,
    show (mOf (gl2Mul (rr 3) uu)).a.1 = 2 by decide]; norm_num

theorem cq_t0 (f : IR.vec.V) : cq (IR.act tt f) 0 = cq f 0 := by
  rw [cq_act, show ptOf (gl2Mul (rr 0) tt) = 0 by decide,
    show (mOf (gl2Mul (rr 0) tt)).a.1 = 1 by decide]; norm_num
theorem cq_t1 (f : IR.vec.V) : cq (IR.act tt f) 1 = cq f 2 := by
  rw [cq_act, show ptOf (gl2Mul (rr 1) tt) = 2 by decide,
    show (mOf (gl2Mul (rr 1) tt)).a.1 = 1 by decide]; norm_num
theorem cq_t2 (f : IR.vec.V) : cq (IR.act tt f) 2 = cq f 1 := by
  rw [cq_act, show ptOf (gl2Mul (rr 2) tt) = 1 by decide,
    show (mOf (gl2Mul (rr 2) tt)).a.1 = 1 by decide]; norm_num
theorem cq_t3 (f : IR.vec.V) : cq (IR.act tt f) 3 = - cq f 3 := by
  rw [cq_act, show ptOf (gl2Mul (rr 3) tt) = 3 by decide,
    show (mOf (gl2Mul (rr 3) tt)).a.1 = 2 by decide]; norm_num

theorem cq_w0 (f : IR.vec.V) : cq (IR.act ww f) 0 = cq f 3 := by
  rw [cq_act, show ptOf (gl2Mul (rr 0) ww) = 3 by decide,
    show (mOf (gl2Mul (rr 0) ww)).a.1 = 1 by decide]; norm_num
theorem cq_w1 (f : IR.vec.V) : cq (IR.act ww f) 1 = - cq f 1 := by
  rw [cq_act, show ptOf (gl2Mul (rr 1) ww) = 1 by decide,
    show (mOf (gl2Mul (rr 1) ww)).a.1 = 2 by decide]; norm_num
theorem cq_w2 (f : IR.vec.V) : cq (IR.act ww f) 2 = cq f 2 := by
  rw [cq_act, show ptOf (gl2Mul (rr 2) ww) = 2 by decide,
    show (mOf (gl2Mul (rr 2) ww)).a.1 = 1 by decide]; norm_num
theorem cq_w3 (f : IR.vec.V) : cq (IR.act ww f) 3 = cq f 0 := by
  rw [cq_act, show ptOf (gl2Mul (rr 3) ww) = 0 by decide,
    show (mOf (gl2Mul (rr 3) ww)).a.1 = 1 by decide]; norm_num

theorem ir_ext (f f' : IR.vec.V) (h : ∀ j, cq f j = cq f' j) : f = f' :=
  ind_ext gl2ChiReg f f' (fun j => toQ_inj (h j))

theorem cq_zero (j : Fin 4) : cq IR.vec.zero j = 0 := toQ_zero

def sum3 (f : IR.vec.V) : IR.vec.V :=
  IR.vec.add f (IR.vec.add (IR.act uu f) (IR.act uu (IR.act uu f)))

def proj0 (f : IR.vec.V) : IR.vec.V := IR.vec.add (sum3 f) (IR.act tt (sum3 f))

theorem proj0_mem (W : SubRep IR) (f : IR.vec.V) (hf : W.mem f) : W.mem (proj0 f) := by
  have h1 : W.mem (sum3 f) :=
    W.add_mem hf (W.add_mem (W.act_mem _ hf) (W.act_mem _ (W.act_mem _ hf)))
  exact W.add_mem h1 (W.act_mem _ h1)

theorem proj0_cq (f : IR.vec.V) :
    cq (proj0 f) 0 = 6 * cq f 0 ∧ cq (proj0 f) 1 = 0 ∧ cq (proj0 f) 2 = 0 ∧
      cq (proj0 f) 3 = 0 := by
  simp only [proj0, sum3, cq_add, cq_t0, cq_t1, cq_t2, cq_t3, cq_u0, cq_u1, cq_u2, cq_u3]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem reg_irred : IsIrreducible IR := by
  refine ⟨⟨mkInd gl2ChiReg (fun _ => ratField.one), ?_⟩, fun W => ?_⟩
  · intro h
    have h2 := congrArg (fun v : IR.vec.V => cq v 0) h
    simp only [cq_zero] at h2
    have h3 : cq (mkInd gl2ChiReg (fun _ => ratField.one)) 0 = 1 := by
      unfold cq ev; rw [mkInd_rr, toQ_one]
    rw [h3] at h2
    norm_num at h2
  · by_cases hW : ∀ v, W.mem v → v = IR.vec.zero
    · exact Or.inl hW
    · right
      push Not at hW
      obtain ⟨f, hf, hne⟩ := hW
      have hj : ∃ j, cq f j ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hne
        apply ir_ext
        intro j
        rw [hc j, cq_zero]
      obtain ⟨j, hj⟩ := hj
      have hf1 : W.mem (IR.act (rr j) f) := W.act_mem _ hf
      have hc0 : cq (IR.act (rr j) f) 0 ≠ 0 := by
        have : ev (IR.act (rr j) f) (rr 0) = ev f (rr j) := by
          rw [ev_act]
          show ev f (gl2Grp.mul gl2Grp.one (rr j)) = _
          rw [gl2Grp.one_mul]
        unfold cq; rw [this]; exact hj
      generalize IR.act (rr j) f = f1 at hf1 hc0
      obtain ⟨p0, p1, p2, p3⟩ := proj0_cq f1
      have hp : toQ (ev (proj0 f1) (rr 0)) ≠ 0 := by
        show cq (proj0 f1) 0 ≠ 0
        rw [p0]; exact mul_ne_zero (by norm_num) hc0
      let e0 := IR.vec.smul (ratField.inv (ev (proj0 f1) (rr 0))) (proj0 f1)
      have he0 : W.mem e0 := W.smul_mem _ (proj0_mem W f1 hf1)
      have hinv : toQ (ratField.inv (ev (proj0 f1) (rr 0))) * cq (proj0 f1) 0 = 1 := by
        rw [toQ_inv _ hp]; exact inv_mul_cancel₀ hp
      have q0 : cq e0 0 = 1 := by rw [cq_smul, hinv]
      have q1 : cq e0 1 = 0 := by rw [cq_smul, p1, mul_zero]
      have q2 : cq e0 2 = 0 := by rw [cq_smul, p2, mul_zero]
      have q3 : cq e0 3 = 0 := by rw [cq_smul, p3, mul_zero]
      clear_value e0
      intro h
      have hcomb : W.mem (IR.vec.add (IR.vec.smul (ev h (rr 0)) e0)
          (IR.vec.add (IR.vec.smul (ev h (rr 3)) (IR.act ww e0))
            (IR.vec.add (IR.vec.smul (ev h (rr 2)) (IR.act uu (IR.act ww e0)))
              (IR.vec.smul (ratField.neg (ev h (rr 1))) (IR.act uu (IR.act uu (IR.act ww e0))))))) := by
        have h3 : W.mem (IR.act ww e0) := W.act_mem _ he0
        have h2 : W.mem (IR.act uu (IR.act ww e0)) := W.act_mem _ h3
        have h1 : W.mem (IR.act uu (IR.act uu (IR.act ww e0))) := W.act_mem _ h2
        exact W.add_mem (W.smul_mem _ he0) (W.add_mem (W.smul_mem _ h3)
          (W.add_mem (W.smul_mem _ h2) (W.smul_mem _ h1)))
      have heq : h = IR.vec.add (IR.vec.smul (ev h (rr 0)) e0)
          (IR.vec.add (IR.vec.smul (ev h (rr 3)) (IR.act ww e0))
            (IR.vec.add (IR.vec.smul (ev h (rr 2)) (IR.act uu (IR.act ww e0)))
              (IR.vec.smul (ratField.neg (ev h (rr 1))) (IR.act uu (IR.act uu (IR.act ww e0)))))) := by
        apply ir_ext
        intro k
        rw [cq_add, cq_smul, cq_add, cq_smul, cq_add, cq_smul, cq_smul, toQ_neg]
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · rw [cq_w0, cq_u0, cq_w0, cq_u0, cq_u0, cq_w0, q0, q3]; unfold cq; ring
        · rw [cq_w1, cq_u1, cq_w2, cq_u1, cq_u2, cq_w3, q0, q1, q2]; unfold cq; ring
        · rw [cq_w2, cq_u2, cq_w3, cq_u2, cq_u3, cq_w1, q0, q1, q2]; unfold cq; ring
        · rw [cq_w3, cq_u3, cq_w1, cq_u3, cq_u1, cq_w2, q0, q1, q2, q3]; unfold cq; ring
      rw [heq]; exact hcomb

end OMA.X475720


namespace OMA.X475720
open OMA.S_mo_475720

universe u

theorem jacquet_nonzero_of_functional {G : Type u} {grp : GroupData G} {K : Type u}
    {F : FieldData K} (ρ : Rep grp F) (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
    (X : KVec F) (φ : ρ.vec.V → X.V)
    (hadd : ∀ x y, φ (ρ.vec.add x y) = X.add (φ x) (φ y))
    (hsmul : ∀ c x, φ (ρ.vec.smul c x) = X.smul c (φ x))
    (hinv : ∀ n, L.N.mem n → ∀ v, φ (ρ.act n v) = φ v) (v : ρ.vec.V) (hv : φ v ≠ X.zero) :
    RepNonzero (jacquetModule ρ L δ) := by
  refine ⟨jacquetMk ρ L.N v, fun h => hv ?_⟩
  have hm := jm_of_eq (ρ := ρ) (N := L.N) (a := v) (b := ρ.vec.zero) h
  rw [kv_neg_zero, kv_add_zero] at hm
  exact jm_functional X φ hadd hsmul hinv hm

theorem ind_jacquet_nonzero {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
    (σ : Rep (SubgroupGrp L.M) F) (v : ParabolicIndVec sf L δ σ)
    (hv : v.fn grp.one ≠ σ.vec.zero) :
    RepNonzero (jacquetModule (parabolicIndRep sf L δ σ) L δ) := by
  apply jacquet_nonzero_of_functional _ L δ σ.vec
    (fun f : ParabolicIndVec sf L δ σ => f.fn grp.one) (fun _ _ => rfl) (fun _ _ => rfl) _ v hv
  intro n hn f
  show f.fn (grp.mul grp.one n) = f.fn grp.one
  rw [grp.one_mul]
  exact ind_fn_N sf L δ σ f n hn

/-! ### (5a) -/
theorem p5a : ∃ t, gl2ChiRegConj.val t ≠ gl2ChiReg.val t := by
  refine ⟨⟨tt, rfl, rfl⟩, ?_⟩
  show (if tt.d.1 = 1 then ratField.one else ratField.neg ratField.one) ≠
    (if tt.a.1 = 1 then ratField.one else ratField.neg ratField.one)
  rw [if_neg (by decide), if_pos (by decide)]
  apply toQ_ne
  rw [toQ_neg, toQ_one]
  norm_num

/-! ### (5c) -/
theorem p5c : RepNonzero (jacquetModule
    (parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg)) gl2Borel gl2TrivDelta) := by
  apply ind_jacquet_nonzero _ _ _ _ (mkInd gl2ChiReg (fun _ => ratField.one))
  have : (mkInd gl2ChiReg (fun _ => ratField.one)).fn gl2Grp.one = ratField.one :=
    mkInd_rr gl2ChiReg _ 0
  rw [this]
  exact ratField.one_ne_zero

/-! ### (5e) -/
theorem p5e : RepNonzero (jacquetModule gl2TrivRep gl2Borel gl2TrivDelta) := by
  apply jacquet_nonzero_of_functional gl2TrivRep gl2Borel gl2TrivDelta gl2TrivRep.vec id
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) ratField.one
  exact ratField.one_ne_zero

/-! ### (5g) -/
theorem p1Act_N_aux : ∀ a b c d : Fin 3, ∀ hd : ((a.1 * d.1 + 2 * (b.1 * c.1)) % 3) ≠ 0,
    (a.1 = 1 ∧ c.1 = 0 ∧ d.1 = 1) → p1Act ⟨a, b, c, d, hd⟩ 0 = 0 := by decide

theorem p1Act_N : ∀ n : GL2F3, gl2Borel.N.mem n → p1Act n 0 = 0 := by
  apply gl2_forall
  intro a b c d hd hn
  exact p1Act_N_aux a b c d hd hn

def stVec1 : SteinbergVec :=
  ⟨fun i => if i.1 = 0 then ratField.one else if i.1 = 1 then ratField.neg ratField.one
      else ratField.zero, by
    show ratField.add (ratField.add ratField.one (ratField.neg ratField.one))
      (ratField.add ratField.zero ratField.zero) = ratField.zero
    apply toQ_inj
    rw [toQ_add, toQ_add, toQ_add, toQ_neg, toQ_one, toQ_zero]
    norm_num⟩

theorem p5g : RepNonzero (jacquetModule gl2SteinbergRep gl2Borel gl2TrivDelta) := by
  apply jacquet_nonzero_of_functional gl2SteinbergRep gl2Borel gl2TrivDelta gl2TrivRep.vec
    (fun u : SteinbergVec => u.v 0) (fun _ _ => rfl) (fun _ _ => rfl) _ stVec1
  · exact ratField.one_ne_zero
  · intro n hn u
    show u.v (p1Act n 0) = u.v 0
    rw [p1Act_N n hn]

/-! ### Trivial representation -/

theorem fd_cancel {K : Type u} (F : FieldData K) (y v : K) (hv : v ≠ F.zero) :
    F.mul (F.mul y (F.inv v)) v = y := by
  rw [F.mul_assoc, fd_inv_mul F v hv, fd_mul_one]

theorem triv_irred : IsIrreducible gl2TrivRep := by
  refine ⟨⟨ratField.one, ratField.one_ne_zero⟩, fun W => ?_⟩
  by_cases hW : ∀ v, W.mem v → v = gl2TrivRep.vec.zero
  · exact Or.inl hW
  · right
    push Not at hW
    obtain ⟨v, hv, hne⟩ := hW
    intro y
    have := W.smul_mem (ratField.mul y (ratField.inv v)) hv
    have e : gl2TrivRep.vec.smul (ratField.mul y (ratField.inv v)) v = y := fd_cancel ratField y v hne
    rw [e] at this
    exact this

abbrev I1 : Rep gl2Grp ratField := IndQ gl2TrivDelta

def constSub : SubRep I1 where
  mem f := ∀ x, ParabolicIndVec.fn (sf := gl2Smooth) (L := gl2Borel) (δ := gl2TrivDelta)
    (σ := CharRep gl2TrivDelta) f x = ParabolicIndVec.fn (sf := gl2Smooth) (L := gl2Borel)
    (δ := gl2TrivDelta) (σ := CharRep gl2TrivDelta) f gl2Grp.one
  zero_mem := fun _ => rfl
  add_mem := fun {f g} hf hg x => by
    show ratField.add _ _ = ratField.add _ _
    rw [hf x, hg x]
  neg_mem := fun {f} hf x => by
    show ratField.neg _ = ratField.neg _
    rw [hf x]
  smul_mem := fun c {f} hf x => by
    show ratField.mul c _ = ratField.mul c _
    rw [hf x]
  act_mem := fun g {f} hf x => by
    show f.fn (gl2Grp.mul x g) = f.fn (gl2Grp.mul gl2Grp.one g)
    rw [hf, hf (gl2Grp.mul gl2Grp.one g)]

def zeroSub : SubRep I1 where
  mem f := ∀ x, ParabolicIndVec.fn (sf := gl2Smooth) (L := gl2Borel) (δ := gl2TrivDelta)
    (σ := CharRep gl2TrivDelta) f x = ratField.zero
  zero_mem := fun _ => rfl
  add_mem := fun {f g} hf hg x => by
    show ratField.add _ _ = _
    rw [hf x, hg x, ratField.zero_add]
  neg_mem := fun {f} hf x => by
    show ratField.neg _ = _
    rw [hf x]
    exact kv_neg_zero gl2TrivRep.vec
  smul_mem := fun c {f} hf x => by
    show ratField.mul c _ = _
    rw [hf x]
    exact fd_mul_zero ratField c
  act_mem := fun g {f} hf x => hf _

def constVec (y : RatQ) : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta) where
  fn _ := y
  equivar _ _ _ _ := by
    show y = ratField.mul ratField.one (ratField.mul ratField.one y)
    rw [ratField.one_mul, ratField.one_mul]
  smooth := ⟨trivSub, trivial, fun _ _ _ => rfl⟩

theorem p5d : IsCompositionFactor gl2TrivRep I1 := by
  refine ⟨triv_irred, constSub, zeroSub, fun v hv x => by rw [hv x, hv gl2Grp.one], ?_⟩
  refine ⟨{ toFun := fun f => ParabolicIndVec.fn (sf := gl2Smooth) (L := gl2Borel)
              (δ := gl2TrivDelta) (σ := CharRep gl2TrivDelta) f.1 gl2Grp.one
            map_add := fun _ _ => rfl
            map_smul := fun _ _ => rfl
            map_act := fun g f => by
              show f.1.fn (gl2Grp.mul gl2Grp.one g) = f.1.fn gl2Grp.one
              exact f.2 _ }, ?_, ?_⟩
  · intro y
    exact ⟨⟨constVec y, fun _ => rfl⟩, rfl⟩
  · intro f
    constructor
    · intro h x
      rw [f.2 x]; exact h
    · intro h; exact h _

end OMA.X475720


namespace OMA.X475720
open OMA.S_mo_475720

/-! ### Steinberg representation -/

def sv (u : SteinbergVec) (i : Fin 4) : ℚ := toQ (u.v i)

theorem st_ext (u w : SteinbergVec) (h : ∀ i, sv u i = sv w i) : u = w := by
  cases u; cases w; congr; funext i; exact toQ_inj (h i)

theorem sv_add (u w : gl2SteinbergRep.vec.V) (i : Fin 4) :
    sv (gl2SteinbergRep.vec.add u w) i = sv u i + sv w i := toQ_add _ _
theorem sv_smul (c : RatQ) (u : gl2SteinbergRep.vec.V) (i : Fin 4) :
    sv (gl2SteinbergRep.vec.smul c u) i = toQ c * sv u i := toQ_mul _ _
theorem sv_neg (u : gl2SteinbergRep.vec.V) (i : Fin 4) :
    sv (gl2SteinbergRep.vec.neg u) i = - sv u i := toQ_neg _
theorem sv_zero (i : Fin 4) : sv gl2SteinbergRep.vec.zero i = 0 := toQ_zero
theorem sv_act (g : GL2F3) (u : gl2SteinbergRep.vec.V) (i : Fin 4) :
    sv (gl2SteinbergRep.act g u) i = sv u (p1Act g i) := rfl

theorem sv_sum (u : SteinbergVec) : sv u 0 + sv u 1 + sv u 2 + sv u 3 = 0 := by
  have h := congrArg toQ u.sum_zero
  rw [toQ_add, toQ_add, toQ_add, toQ_zero] at h
  have h' : toQ (u.v 0) + toQ (u.v 1) + (toQ (u.v 2) + toQ (u.v 3)) = 0 := h
  unfold sv
  linarith

theorem pu0 : p1Act uu 0 = 0 := by decide
theorem pu1 : p1Act uu 1 = 2 := by decide
theorem pu2 : p1Act uu 2 = 3 := by decide
theorem pu3 : p1Act uu 3 = 1 := by decide
theorem pt0 : p1Act tt 0 = 0 := by decide
theorem pt1 : p1Act tt 1 = 2 := by decide
theorem pt2 : p1Act tt 2 = 1 := by decide
theorem pt3 : p1Act tt 3 = 3 := by decide
theorem pw0 : p1Act ww 0 = 3 := by decide
theorem pw1 : p1Act ww 1 = 1 := by decide
theorem pw2 : p1Act ww 2 = 2 := by decide
theorem pw3 : p1Act ww 3 = 0 := by decide

theorem st_irred : IsIrreducible gl2SteinbergRep := by
  refine ⟨⟨stVec1, fun h => ?_⟩, fun W => ?_⟩
  · have h2 := congrArg (fun u => sv u 0) h
    simp only [sv_zero] at h2
    have h1 : sv stVec1 0 = 1 := by
      show toQ ratField.one = 1
      exact toQ_one
    rw [h1] at h2
    norm_num at h2
  · by_cases hW : ∀ v, W.mem v → v = gl2SteinbergRep.vec.zero
    · exact Or.inl hW
    · right
      push Not at hW
      obtain ⟨u, hu, hne⟩ := hW
      have hnz : ∃ i, sv u i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hne (st_ext _ _ (fun i => by rw [hc i, sv_zero]))
      have hv : ∃ v, W.mem v ∧ sv v 1 ≠ sv v 2 := by
        by_cases h12 : sv u 1 = sv u 2
        · by_cases h23 : sv u 2 = sv u 3
          · refine ⟨gl2SteinbergRep.act uu (gl2SteinbergRep.act ww u),
              W.act_mem _ (W.act_mem _ hu), ?_⟩
            simp only [sv_act, pu1, pu2, pw2, pw3]
            intro h20
            obtain ⟨i, hi⟩ := hnz
            have hs := sv_sum u
            apply hi
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
              linarith
          · exact ⟨gl2SteinbergRep.act uu u, W.act_mem _ hu, by
              simp only [sv_act, pu1, pu2]; exact h23⟩
        · exact ⟨u, hu, h12⟩
      obtain ⟨v, hvW, hv12⟩ := hv
      have hdq : toQ (ratField.add (v.v 1) (ratField.neg (v.v 2))) ≠ 0 := by
        rw [toQ_add, toQ_neg]
        intro h; apply hv12; unfold sv; linarith
      have hinv := toQ_inv _ hdq
      let d := gl2SteinbergRep.vec.smul (ratField.inv (ratField.add (v.v 1) (ratField.neg (v.v 2))))
        (gl2SteinbergRep.vec.add v (gl2SteinbergRep.vec.neg (gl2SteinbergRep.act tt v)))
      have hd : W.mem d := W.smul_mem _ (W.add_mem hvW (W.neg_mem (W.act_mem _ hvW)))
      have hq : toQ (ratField.add (v.v 1) (ratField.neg (v.v 2))) = sv v 1 - sv v 2 := by
        rw [toQ_add, toQ_neg]; unfold sv; ring
      have hne' : sv v 1 - sv v 2 ≠ 0 := sub_ne_zero.mpr hv12
      have d0 : sv d 0 = 0 := by
        simp only [d, sv_smul, sv_add, sv_neg, sv_act, pt0]; ring
      have d1 : sv d 1 = 1 := by
        simp only [d, sv_smul, sv_add, sv_neg, sv_act, pt1]
        rw [hinv, hq, ← sub_eq_add_neg]; exact inv_mul_cancel₀ hne'
      have d2 : sv d 2 = -1 := by
        simp only [d, sv_smul, sv_add, sv_neg, sv_act, pt2]
        rw [hinv, hq, show sv v 2 + -sv v 1 = -(sv v 1 - sv v 2) by ring, mul_neg,
          inv_mul_cancel₀ hne']
      have d3 : sv d 3 = 0 := by
        simp only [d, sv_smul, sv_add, sv_neg, sv_act, pt3]; ring
      clear_value d
      intro x
      have hcomb : W.mem (gl2SteinbergRep.vec.add
          (gl2SteinbergRep.vec.smul (x.v 0) (gl2SteinbergRep.act ww (gl2SteinbergRep.act uu d)))
          (gl2SteinbergRep.vec.add (gl2SteinbergRep.vec.smul (ratField.add (x.v 0) (x.v 1)) d)
            (gl2SteinbergRep.vec.smul (ratField.add (ratField.add (x.v 0) (x.v 1)) (x.v 2))
              (gl2SteinbergRep.act uu (gl2SteinbergRep.act uu d))))) :=
        W.add_mem (W.smul_mem _ (W.act_mem _ (W.act_mem _ hd)))
          (W.add_mem (W.smul_mem _ hd) (W.smul_mem _ (W.act_mem _ (W.act_mem _ hd))))
      have heq : x = gl2SteinbergRep.vec.add
          (gl2SteinbergRep.vec.smul (x.v 0) (gl2SteinbergRep.act ww (gl2SteinbergRep.act uu d)))
          (gl2SteinbergRep.vec.add (gl2SteinbergRep.vec.smul (ratField.add (x.v 0) (x.v 1)) d)
            (gl2SteinbergRep.vec.smul (ratField.add (ratField.add (x.v 0) (x.v 1)) (x.v 2))
              (gl2SteinbergRep.act uu (gl2SteinbergRep.act uu d)))) := by
        apply st_ext
        intro k
        have hs := sv_sum x
        simp only [sv_add, sv_smul, sv_act, toQ_add]
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
          simp only [pu0, pu1, pu2, pu3, pw0, pw1, pw2, pw3, d0, d1, d2, d3] <;>
          unfold sv at hs ⊢ <;> linarith
      rw [heq]; exact hcomb

end OMA.X475720


namespace OMA.X475720
open OMA.S_mo_475720

theorem pt_rr_mul : ∀ (g : GL2F3) (i : Fin 4), ptOf (gl2Mul (rr i) g) = p1Act g i :=
  gl2_forall (by decide)

def ev1 (f : I1.vec.V) (x : GL2F3) : RatQ :=
  ParabolicIndVec.fn (sf := gl2Smooth) (L := gl2Borel) (δ := gl2TrivDelta)
    (σ := CharRep gl2TrivDelta) f x

theorem ev1_val (f : I1.vec.V) (x : GL2F3) : ev1 f x = ev1 f (rr (ptOf x)) := by
  have h := ind_val gl2TrivDelta f x
  unfold ev1
  rw [h]
  show ratField.mul ratField.one (ratField.mul ratField.one (ev1 f (rr (ptOf x)))) =
    ev1 f (rr (ptOf x))
  rw [ratField.one_mul, ratField.one_mul]

theorem ev1_act_rr (g : GL2F3) (f : I1.vec.V) (i : Fin 4) :
    ev1 (I1.act g f) (rr i) = ev1 f (rr (p1Act g i)) := by
  show ev1 f (gl2Mul (rr i) g) = _
  rw [ev1_val, pt_rr_mul]

theorem qsum (a b c d : RatQ) :
    toQ (ratField.add (ratField.add a b) (ratField.add c d)) = toQ a + toQ b + (toQ c + toQ d) := by
  rw [toQ_add, toQ_add, toQ_add]

def stSub : SubRep I1 where
  mem f := ratField.add (ratField.add (ev1 f (rr 0)) (ev1 f (rr 1)))
    (ratField.add (ev1 f (rr 2)) (ev1 f (rr 3))) = ratField.zero
  zero_mem := by
    apply toQ_inj
    show toQ (ratField.add (ratField.add ratField.zero ratField.zero)
      (ratField.add ratField.zero ratField.zero)) = _
    rw [qsum, toQ_zero]; ring
  add_mem := fun {f g} hf hg => by
    have h1 := congrArg toQ hf
    have h2 := congrArg toQ hg
    rw [qsum, toQ_zero] at h1 h2
    apply toQ_inj
    show toQ (ratField.add (ratField.add (ratField.add (ev1 f (rr 0)) (ev1 g (rr 0)))
      (ratField.add (ev1 f (rr 1)) (ev1 g (rr 1))))
      (ratField.add (ratField.add (ev1 f (rr 2)) (ev1 g (rr 2)))
        (ratField.add (ev1 f (rr 3)) (ev1 g (rr 3))))) = _
    rw [qsum, toQ_zero, toQ_add, toQ_add, toQ_add, toQ_add]
    linarith
  neg_mem := fun {f} hf => by
    have h1 := congrArg toQ hf
    rw [qsum, toQ_zero] at h1
    apply toQ_inj
    show toQ (ratField.add (ratField.add (ratField.neg (ev1 f (rr 0))) (ratField.neg (ev1 f (rr 1))))
      (ratField.add (ratField.neg (ev1 f (rr 2))) (ratField.neg (ev1 f (rr 3))))) = _
    rw [qsum, toQ_zero, toQ_neg, toQ_neg, toQ_neg, toQ_neg]
    linarith
  smul_mem := fun c {f} hf => by
    have h1 := congrArg toQ hf
    rw [qsum, toQ_zero] at h1
    apply toQ_inj
    show toQ (ratField.add (ratField.add (ratField.mul c (ev1 f (rr 0))) (ratField.mul c (ev1 f (rr 1))))
      (ratField.add (ratField.mul c (ev1 f (rr 2))) (ratField.mul c (ev1 f (rr 3))))) = _
    rw [qsum, toQ_zero, toQ_mul, toQ_mul, toQ_mul, toQ_mul]
    linear_combination toQ c * h1
  act_mem := fun g {f} hf => by
    show ratField.add (ratField.add (ev1 (I1.act g f) (rr 0)) (ev1 (I1.act g f) (rr 1)))
      (ratField.add (ev1 (I1.act g f) (rr 2)) (ev1 (I1.act g f) (rr 3))) = ratField.zero
    rw [ev1_act_rr, ev1_act_rr, ev1_act_rr, ev1_act_rr]
    exact (gl2SteinbergRep.act g ⟨fun i => ev1 f (rr i), hf⟩).sum_zero

def stPhi : RepHom (SubRepToRep stSub) gl2SteinbergRep where
  toFun f := ⟨fun i => ev1 f.1 (rr i), f.2⟩
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act g f := by
    apply st_ext
    intro i
    show toQ (ev1 (I1.act g f.1) (rr i)) = toQ (ev1 f.1 (rr (p1Act g i)))
    rw [ev1_act_rr]

theorem p5f : IsCompositionFactor gl2SteinbergRep I1 := by
  refine ⟨st_irred, stSub, zeroSub, ?_, stPhi, ?_, ?_⟩
  · intro f hf
    have e : ∀ i, ev1 f (rr i) = ratField.zero := fun i => hf (rr i)
    show ratField.add (ratField.add (ev1 f (rr 0)) (ev1 f (rr 1)))
      (ratField.add (ev1 f (rr 2)) (ev1 f (rr 3))) = ratField.zero
    rw [e, e, e, e]
    apply toQ_inj
    rw [qsum, toQ_zero]; ring
  · intro u
    have hm : ∀ i, ev1 (mkInd gl2TrivDelta u.v) (rr i) = u.v i := fun i => mkInd_rr _ _ i
    refine ⟨⟨mkInd gl2TrivDelta u.v, ?_⟩, ?_⟩
    · show ratField.add (ratField.add (ev1 (mkInd gl2TrivDelta u.v) (rr 0))
        (ev1 (mkInd gl2TrivDelta u.v) (rr 1)))
        (ratField.add (ev1 (mkInd gl2TrivDelta u.v) (rr 2))
          (ev1 (mkInd gl2TrivDelta u.v) (rr 3))) = ratField.zero
      rw [hm, hm, hm, hm]
      exact u.sum_zero
    · apply st_ext
      intro i
      show toQ (ev1 (mkInd gl2TrivDelta u.v) (rr i)) = toQ (u.v i)
      rw [hm]
  · intro f
    constructor
    · intro h y
      have e : ∀ i, ev1 f.1 (rr i) = ratField.zero := fun i =>
        congrArg (fun w : SteinbergVec => w.v i) h
      show ev1 f.1 y = ratField.zero
      rw [ev1_val, e]
    · intro h
      apply st_ext
      intro i
      show toQ (ev1 f.1 (rr i)) = toQ ratField.zero
      rw [show ev1 f.1 (rr i) = ratField.zero from h (rr i)]

end OMA.X475720


namespace OMA.X475720
open OMA.S_mo_475720

def ofQ (q : ℚ) : RatQ := ratMk q.num (q.den - 1)

theorem toQ_ofQ (q : ℚ) : toQ (ofQ q) = q := by
  unfold ofQ
  rw [toQ_mk]
  have h : ((q.den - 1 : ℕ) : ℚ) + 1 = (q.den : ℚ) := by
    have h1 : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
    exact_mod_cast h1
  rw [h]
  exact Rat.num_div_den q

def cv (u : CuspVec) (i : Fin 3) : ℚ := toQ (u.x i)

theorem cu_ext (u w : CuspVec) (h : ∀ i, cv u i = cv w i) : u = w := by
  cases u; cases w; congr; funext i; exact toQ_inj (h i)

theorem cv_add (u w : gl2CuspidalRep.vec.V) (i : Fin 3) :
    cv (gl2CuspidalRep.vec.add u w) i = cv u i + cv w i := toQ_add _ _
theorem cv_smul (c : RatQ) (u : gl2CuspidalRep.vec.V) (i : Fin 3) :
    cv (gl2CuspidalRep.vec.smul c u) i = toQ c * cv u i := toQ_mul _ _
theorem cv_neg (u : gl2CuspidalRep.vec.V) (i : Fin 3) :
    cv (gl2CuspidalRep.vec.neg u) i = - cv u i := toQ_neg _
theorem cv_zero (i : Fin 3) : cv gl2CuspidalRep.vec.zero i = 0 := toQ_zero
theorem cv_act (g : GL2F3) (u : gl2CuspidalRep.vec.V) (i : Fin 3) :
    cv (gl2CuspidalRep.act g u) i = cv u (gl2ToS3 (gl2Grp.inv g) i) := rfl

theorem cv_sum (u : CuspVec) : cv u 0 + cv u 1 + cv u 2 = 0 := by
  have h := congrArg toQ u.sum_zero
  rw [toQ_add, toQ_add, toQ_zero] at h
  have h' : toQ (u.x 0) + toQ (u.x 1) + toQ (u.x 2) = 0 := h
  unfold cv
  linarith

theorem pc0 : gl2ToS3 (gl2Grp.inv uu) 0 = 2 := by decide
theorem pc1 : gl2ToS3 (gl2Grp.inv uu) 1 = 0 := by decide
theorem pc2 : gl2ToS3 (gl2Grp.inv uu) 2 = 1 := by decide

def cuVec (q : Fin 3 → ℚ) (hq : q 0 + q 1 + q 2 = 0) : CuspVec :=
  ⟨fun i => ofQ (q i), by
    apply toQ_inj
    show toQ (ratField.add (ratField.add (ofQ (q 0)) (ofQ (q 1))) (ofQ (q 2))) = toQ ratField.zero
    rw [toQ_add, toQ_add, toQ_ofQ, toQ_ofQ, toQ_ofQ, toQ_zero, hq]⟩

theorem cv_cuVec (q : Fin 3 → ℚ) (hq : q 0 + q 1 + q 2 = 0) (i : Fin 3) :
    cv (cuVec q hq) i = q i := toQ_ofQ _

theorem cusp_irred : IsIrreducible gl2CuspidalRep := by
  refine ⟨⟨cuVec (fun i => ((i.1 : ℕ) : ℚ) - 1) (by
      show ((0 : ℕ) : ℚ) - 1 + (((1 : ℕ) : ℚ) - 1) + (((2 : ℕ) : ℚ) - 1) = 0
      norm_num), fun h => ?_⟩, fun W => ?_⟩
  · have h2 := congrArg (fun u => cv u 0) h
    simp only [cv_zero, cv_cuVec] at h2
    have h3 : ((((0 : Fin 3).1 : ℕ) : ℚ) - 1) = -1 := by norm_num
    rw [h3] at h2
    norm_num at h2
  · by_cases hW : ∀ v, W.mem v → v = gl2CuspidalRep.vec.zero
    · exact Or.inl hW
    · right
      push Not at hW
      obtain ⟨u, hu, hne⟩ := hW
      have hs := cv_sum u
      have hD : cv u 0 ^ 2 + cv u 0 * cv u 1 + cv u 1 ^ 2 ≠ 0 := by
        intro hD
        apply hne
        have e1 : cv u 1 ^ 2 = 0 := by
          nlinarith [sq_nonneg (2 * cv u 0 + cv u 1), sq_nonneg (cv u 1)]
        have h1 : cv u 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 e1
        have e0 : cv u 0 ^ 2 = 0 := by rw [h1] at hD; nlinarith
        have h0 : cv u 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 e0
        apply cu_ext
        intro i
        rw [cv_zero]
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
          linarith
      intro t
      have ht := cv_sum t
      have hcomb : W.mem (gl2CuspidalRep.vec.add
          (gl2CuspidalRep.vec.smul (ofQ ((cv t 0 * cv u 0 - cv t 1 * cv u 2) / (cv u 0 ^ 2 + cv u 0 * cv u 1 + cv u 1 ^ 2))) u)
          (gl2CuspidalRep.vec.smul (ofQ ((cv u 0 * cv t 1 - cv u 1 * cv t 0) / (cv u 0 ^ 2 + cv u 0 * cv u 1 + cv u 1 ^ 2)))
            (gl2CuspidalRep.act uu u))) :=
        W.add_mem (W.smul_mem _ hu) (W.smul_mem _ (W.act_mem _ hu))
      have heq : t = gl2CuspidalRep.vec.add
          (gl2CuspidalRep.vec.smul (ofQ ((cv t 0 * cv u 0 - cv t 1 * cv u 2) / (cv u 0 ^ 2 + cv u 0 * cv u 1 + cv u 1 ^ 2))) u)
          (gl2CuspidalRep.vec.smul (ofQ ((cv u 0 * cv t 1 - cv u 1 * cv t 0) / (cv u 0 ^ 2 + cv u 0 * cv u 1 + cv u 1 ^ 2)))
            (gl2CuspidalRep.act uu u)) := by
        apply cu_ext
        intro k
        have ha2 : cv u 2 = -cv u 0 - cv u 1 := by linarith
        have ht2 : cv t 2 = -cv t 0 - cv t 1 := by linarith
        rw [cv_add, cv_smul, cv_smul, toQ_ofQ, toQ_ofQ, cv_act]
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
          simp only [pc0, pc1, pc2, ha2, ht2] <;>
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD] <;> ring
      rw [heq]; exact hcomb

theorem uu_mem : gl2Borel.N.mem uu := ⟨rfl, rfl, rfl⟩

theorem cusp_jacquet_zero : ¬ RepNonzero (jacquetModule gl2CuspidalRep gl2Borel gl2TrivDelta) := by
  rintro ⟨q, hq⟩
  obtain ⟨y, rfl⟩ := Quot.exists_rep q
  apply hq
  apply jmk_eq
  rw [kv_neg_zero, kv_add_zero]
  have hs := cv_sum y
  let c : ℚ := (cv y 1 - cv y 0) / 3
  let w : gl2CuspidalRep.vec.V := cuVec ![c, c - cv y 1, c + cv y 0] (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue,
      Matrix.head_cons, Matrix.tail_cons, c]
    ring)
  have hw : y = gl2CuspidalRep.vec.add (gl2CuspidalRep.act uu w) (gl2CuspidalRep.vec.neg w) := by
    apply cu_ext
    intro k
    rw [cv_add, cv_neg, cv_act]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      simp only [pc0, pc1, pc2, w, cv_cuVec] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue,
        Matrix.head_cons, Matrix.tail_cons, c] <;> linarith
  rw [hw]
  exact JacquetMem.gen uu uu_mem w

end OMA.X475720

namespace OMA.X475720
open OMA.S_mo_475720

universe u

theorem allParts : type_of% @OMA.S_mo_475720.main.{u} :=
  ⟨part1, part2, fun S χ π hs hcf => part3_one S χ π hs hcf,
    fun S χ _ d emb hinj fil hcs => part4_one S χ d emb hinj fil hcs,
    ⟨p5a, reg_irred, p5c, p5d, p5e, p5f, p5g, cusp_irred, cusp_jacquet_zero⟩⟩

end OMA.X475720

theorem OMA.solution : type_of% @OMA.S_mo_475720.main := OMA.X475720.allParts
