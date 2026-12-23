import OMAStatements.S_mo_421357
import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Relation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Group

namespace OMA.Mo421357

open OMA.S_mo_421357

local instance asGroup (P : Grp) : Group P.G where
  mul := P.mul
  one := P.one
  inv := P.inv
  mul_assoc := P.mul_assoc
  one_mul := P.one_mul
  mul_one := P.mul_one
  inv_mul_cancel := P.inv_mul_cancel

private theorem actMul {G : Grp} (M : GGroup G) (g h : G.G) (x : M.M.G) :
    M.act (g * h) x = M.act g (M.act h x) := M.act_mul g h x

private theorem actOne {G : Grp} (M : GGroup G) (g : G.G) :
    M.act g 1 = 1 := M.act_id g

private theorem actOp {G : Grp} (M : GGroup G) (g : G.G) (x y : M.M.G) :
    M.act g (x * y) = M.act g x * M.act g y := M.act_op g x y

private theorem actInv {G : Grp} (M : GGroup G) (g : G.G) (x : M.M.G) :
    M.act g x⁻¹ = (M.act g x)⁻¹ := M.act_inv g x

private theorem homMul {G : Grp} {A B : GGroup G} (f : GGroupHom A B) (x y : A.M.G) :
    f.toFun (x * y) = f.toFun x * f.toFun y := f.map_mul x y

private theorem homInv {G : Grp} {A B : GGroup G} (f : GGroupHom A B) (x : A.M.G) :
    f.toFun x⁻¹ = (f.toFun x)⁻¹ := f.map_inv x

private theorem homOne {G : Grp} {A B : GGroup G} (f : GGroupHom A B) :
    f.toFun 1 = 1 := f.map_one

private theorem cocycle {G : Grp} {M : GGroup G} (a : Z1 M) (g h : G.G) :
    a.1 (g * h) = a.1 g * M.act g (a.1 h) := a.2 g h

private abbrev class1 {G : Grp} {M : GGroup G} (a : Z1 M) : H1 M :=
  Quot.mk (Cohom1 M) a

private theorem cohom1_iff {G : Grp} {M : GGroup G} {a b : Z1 M} :
    class1 a = class1 b ↔ Cohom1 M a b := by
  refine ⟨?_, Quot.sound⟩
  intro e
  have E := Quot.eqvGen_exact e
  clear e
  induction E with
  | rel _ _ h => exact h
  | refl a =>
    exact ⟨1, fun g => by
      change a.1 g = (1 : M.M.G)⁻¹ * (a.1 g * M.act g 1)
      simp [actOne]⟩
  | symm a b _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m⁻¹, fun g => ?_⟩
    change a.1 g = (m⁻¹)⁻¹ * (b.1 g * M.act g m⁻¹)
    have h : b.1 g = m⁻¹ * (a.1 g * M.act g m) := hm g
    simp [h, actInv, mul_assoc]
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨m, hm⟩ := ih₁
    obtain ⟨n, hn⟩ := ih₂
    refine ⟨m * n, fun g => ?_⟩
    change c.1 g = (m * n)⁻¹ * (a.1 g * M.act g (m * n))
    have h₁ : b.1 g = m⁻¹ * (a.1 g * M.act g m) := hm g
    have h₂ : c.1 g = n⁻¹ * (b.1 g * M.act g n) := hn g
    simp only [h₁, h₂, actOp, mul_inv_rev, mul_assoc]

private def gauge {G : Grp} {M : GGroup G} (a : Z1 M) (m : M.M.G) : Z1 M :=
  ⟨fun g => m⁻¹ * (a.1 g * M.act g m), fun g h => by
    change m⁻¹ * (a.1 (g * h) * M.act (g * h) m) =
      (m⁻¹ * (a.1 g * M.act g m)) * M.act g (m⁻¹ * (a.1 h * M.act h m))
    simp only [cocycle, actMul, actOp, actInv]
    group⟩

private theorem gauge_related {G : Grp} {M : GGroup G} (a : Z1 M) (m : M.M.G) :
    Cohom1 M a (gauge a m) :=
  ⟨m, fun _ => rfl⟩

private theorem map_gauge {G : Grp} {A B : GGroup G} (f : GGroupHom A B)
    (a : Z1 A) (m : A.M.G) :
    mapZ1 f (gauge a m) = gauge (mapZ1 f a) (f.toFun m) := by
  apply Subtype.ext
  funext g
  change f.toFun (m⁻¹ * (a.1 g * A.act g m)) =
    (f.toFun m)⁻¹ * (f.toFun (a.1 g) * B.act g (f.toFun m))
  simp only [homMul, homInv, f.map_act]


private theorem cocycle_one {G : Grp} {M : GGroup G} (a : Z1 M) :
    a.1 (1 : G.G) = 1 := by
  have h := cocycle a 1 1
  change a.1 ((1 : G.G) * 1) = a.1 1 * M.act G.one (a.1 1) at h
  rw [one_mul, M.act_one] at h
  exact mul_left_cancel ((mul_one _).trans h) |>.symm

private abbrev twisted {G : Grp} {M : GGroup G} (a : Z1 M) : GGroup G where
  M := M.M
  act g x := a.1 g * (M.act g x * (a.1 g)⁻¹)
  act_one x := by
    change a.1 (1 : G.G) * (M.act G.one x * (a.1 1)⁻¹) = x
    simp [cocycle_one, M.act_one]
  act_mul g h x := by
    change a.1 (g * h) * (M.act (g * h) x * (a.1 (g * h))⁻¹) =
      a.1 g * (M.act g (a.1 h * (M.act h x * (a.1 h)⁻¹)) * (a.1 g)⁻¹)
    simp only [cocycle, actMul, actOp, actInv]
    group
  act_op g x y := by
    change a.1 g * (M.act g (x * y) * (a.1 g)⁻¹) =
      (a.1 g * (M.act g x * (a.1 g)⁻¹)) * (a.1 g * (M.act g y * (a.1 g)⁻¹))
    rw [actOp]
    group
  act_id g := by
    change a.1 g * (M.act g 1 * (a.1 g)⁻¹) = 1
    simp [actOne]
  act_inv g x := by
    change a.1 g * (M.act g x⁻¹ * (a.1 g)⁻¹) = (a.1 g * (M.act g x * (a.1 g)⁻¹))⁻¹
    rw [actInv]
    group

private def twistTo {G : Grp} {M : GGroup G} (a : Z1 M) (b : Z1 (twisted a)) : Z1 M :=
  ⟨fun g => b.1 g * a.1 g, fun g h => by
    change b.1 (g * h) * a.1 (g * h) = (b.1 g * a.1 g) * M.act g (b.1 h * a.1 h)
    have hb : b.1 (g * h) = b.1 g * (a.1 g * (M.act g (b.1 h) * (a.1 g)⁻¹)) :=
      b.2 g h
    rw [hb, cocycle a, actOp]
    group⟩

private def twistFrom {G : Grp} {M : GGroup G} (a b : Z1 M) : Z1 (twisted a) :=
  ⟨fun g => b.1 g * (a.1 g)⁻¹, fun g h => by
    change b.1 (g * h) * (a.1 (g * h))⁻¹ =
      (b.1 g * (a.1 g)⁻¹) * (a.1 g * (M.act g (b.1 h * (a.1 h)⁻¹) * (a.1 g)⁻¹))
    rw [cocycle a, cocycle b, actOp, actInv]
    group⟩

private def twistingBijection {G : Grp} {M : GGroup G} (a : Z1 M) :
    Bijection (H1 (twisted a)) (H1 M) where
  toFun := Quot.lift (fun b => class1 (twistTo a b)) (by
    rintro b c ⟨m, hm⟩
    apply Quot.sound
    refine ⟨m, fun g => ?_⟩
    change c.1 g * a.1 g = m⁻¹ * ((b.1 g * a.1 g) * M.act g m)
    have h : c.1 g = m⁻¹ * (b.1 g * (a.1 g * (M.act g m * (a.1 g)⁻¹))) := hm g
    rw [h]
    group)
  invFun := Quot.lift (fun b => class1 (twistFrom a b)) (by
    rintro b c ⟨m, hm⟩
    apply Quot.sound
    refine ⟨m, fun g => ?_⟩
    change c.1 g * (a.1 g)⁻¹ =
      m⁻¹ * ((b.1 g * (a.1 g)⁻¹) * (a.1 g * (M.act g m * (a.1 g)⁻¹)))
    have h : c.1 g = m⁻¹ * (b.1 g * M.act g m) := hm g
    rw [h]
    group)
  left_inv := by
    intro q
    induction q using Quot.inductionOn with
    | _ b =>
      change class1 (twistFrom a (twistTo a b)) = class1 b
      congr 1
      apply Subtype.ext
      funext g
      exact mul_inv_cancel_right (b.1 g) (a.1 g)
  right_inv := by
    intro q
    induction q using Quot.inductionOn with
    | _ b =>
      change class1 (twistTo a (twistFrom a b)) = class1 b
      congr 1
      apply Subtype.ext
      funext g
      exact inv_mul_cancel_right (b.1 g) (a.1 g)

private theorem twisting_base {G : Grp} {M : GGroup G} (a : Z1 M) :
    (twistingBijection a).toFun (baseH1 (twisted a)) = class1 a := by
  change class1 (twistTo a (trivZ1 (twisted a))) = class1 a
  congr 1
  apply Subtype.ext
  funext g
  exact one_mul (a.1 g)

section Exact

variable {G : Grp} {A B C : GGroup G} (S : ShortExactGGroup A B C)

private theorem pi_iota (x : A.M.G) : S.π.toFun (S.ι.toFun x) = 1 :=
  (S.exact _).2 ⟨x, rfl⟩

private noncomputable def liftElem (c : C.M.G) : B.M.G :=
  Classical.choose (S.π_surj c)

private theorem liftElem_spec (c : C.M.G) : S.π.toFun (liftElem S c) = c :=
  Classical.choose_spec (S.π_surj c)

private noncomputable def kerElem (b : B.M.G) (h : S.π.toFun b = 1) : A.M.G :=
  Classical.choose ((S.exact b).1 h)

private theorem kerElem_spec (b : B.M.G) (h : S.π.toFun b = 1) :
    S.ι.toFun (kerElem S b h) = b :=
  Classical.choose_spec ((S.exact b).1 h)

private noncomputable def pullCocycle (b : Z1 B) (h : ∀ g, S.π.toFun (b.1 g) = 1) : Z1 A :=
  ⟨fun g => kerElem S (b.1 g) (h g), fun g k => S.ι_inj _ _ (by
    change S.ι.toFun (kerElem S (b.1 (g * k)) (h (g * k))) =
      S.ι.toFun (kerElem S (b.1 g) (h g) * A.act g (kerElem S (b.1 k) (h k)))
    rw [homMul, S.ι.map_act]
    simp only [kerElem_spec, cocycle])⟩

private theorem pullCocycle_spec (b : Z1 B) (h : ∀ g, S.π.toFun (b.1 g) = 1) :
    mapZ1 S.ι (pullCocycle S b h) = b := by
  apply Subtype.ext
  funext g
  exact kerElem_spec S (b.1 g) (h g)

private theorem coboundary_val (b : B.M.G) (g : G.G) :
    (gauge (trivZ1 B) b).1 g = b⁻¹ * B.act g b := by
  change b⁻¹ * (1 * B.act g b) = _
  rw [one_mul]

private theorem boundary_kernel (b : B.M.G) (hb : ∀ g, C.act g (S.π.toFun b) = S.π.toFun b) :
    ∀ g, S.π.toFun ((gauge (trivZ1 B) b).1 g) = 1 := by
  intro g
  rw [coboundary_val, homMul, homInv, S.π.map_act, hb, inv_mul_cancel]

private noncomputable def boundary (b : B.M.G)
    (hb : ∀ g, C.act g (S.π.toFun b) = S.π.toFun b) : Z1 A :=
  pullCocycle S (gauge (trivZ1 B) b) (boundary_kernel S b hb)

private theorem boundary_val (b : B.M.G)
    (hb : ∀ g, C.act g (S.π.toFun b) = S.π.toFun b) (g : G.G) :
    S.ι.toFun ((boundary S b hb).1 g) = b⁻¹ * B.act g b := by
  have e := congrArg (fun z : Z1 B => z.1 g)
    (pullCocycle_spec S (gauge (trivZ1 B) b) (boundary_kernel S b hb))
  exact e.trans (coboundary_val b g)

private theorem boundary_fiber (b₁ b₂ : B.M.G)
    (h₁ : ∀ g, C.act g (S.π.toFun b₁) = S.π.toFun b₁)
    (h₂ : ∀ g, C.act g (S.π.toFun b₂) = S.π.toFun b₂) :
    class1 (boundary S b₁ h₁) = class1 (boundary S b₂ h₂) ↔
      ∃ t : H0 B, S.π.toFun b₂ = S.π.toFun t.1 * S.π.toFun b₁ := by
  rw [cohom1_iff]
  constructor
  · rintro ⟨m, hm⟩
    let d := b₁ * S.ι.toFun m
    have e (g : G.G) : b₂⁻¹ * B.act g b₂ = d⁻¹ * B.act g d := by
      have h := congrArg S.ι.toFun (hm g)
      change S.ι.toFun ((boundary S b₂ h₂).1 g) =
        S.ι.toFun (m⁻¹ * ((boundary S b₁ h₁).1 g * A.act g m)) at h
      simp only [homMul, homInv, boundary_val, S.ι.map_act] at h
      dsimp only [d]
      simp only [h, actOp, mul_inv_rev, mul_assoc]
    have fixed (g : G.G) : B.act g (b₂ * d⁻¹) = b₂ * d⁻¹ := by
      have k : B.act g b₂ = b₂ * (d⁻¹ * B.act g d) := by
        rw [← e g]
        group
      rw [actOp, actInv, k]
      group
    refine ⟨⟨b₂ * d⁻¹, fixed⟩, ?_⟩
    change S.π.toFun b₂ = S.π.toFun (b₂ * d⁻¹) * S.π.toFun b₁
    simp only [d, homMul, homInv, pi_iota, mul_one, inv_mul_cancel_right]
  · rintro ⟨t, ht⟩
    change S.π.toFun b₂ = S.π.toFun t.1 * S.π.toFun b₁ at ht
    let d := t.1 * b₁
    have hd : S.π.toFun (d⁻¹ * b₂) = 1 := by
      simp only [d, homMul, homInv, ← ht, inv_mul_cancel]
    obtain ⟨m, hm⟩ := (S.exact _).1 hd
    have hb : b₂ = d * S.ι.toFun m := by
      rw [hm]
      group
    refine ⟨m, fun g => S.ι_inj _ _ ?_⟩
    change S.ι.toFun ((boundary S b₂ h₂).1 g) =
      S.ι.toFun (m⁻¹ * ((boundary S b₁ h₁).1 g * A.act g m))
    simp only [homMul, homInv, boundary_val, S.ι.map_act]
    rw [hb]
    simp only [d, actOp, t.2 g]
    group

private theorem lift_fixed (c : H0 C) (g : G.G) :
    C.act g (S.π.toFun (liftElem S c.1)) = S.π.toFun (liftElem S c.1) := by
  rw [liftElem_spec, c.2]

private noncomputable def deltaZero (c : H0 C) : H1 A :=
  class1 (boundary S (liftElem S c.1) (lift_fixed S c))

private theorem fixed_one : ∀ g, B.act g (1 : B.M.G) = 1 := actOne B

private theorem deltaZero_any (c : H0 C) (b : B.M.G) (hb : S.π.toFun b = c.1)
    (hf : ∀ g, C.act g (S.π.toFun b) = S.π.toFun b) :
    deltaZero S c = class1 (boundary S b hf) := by
  apply (boundary_fiber S _ _ _ _).2
  refine ⟨⟨1, fixed_one⟩, ?_⟩
  change S.π.toFun b = S.π.toFun (1 : B.M.G) * S.π.toFun (liftElem S c.1)
  rw [homOne, one_mul, liftElem_spec, hb]

private theorem deltaZero_fiber (c₁ c₂ : H0 C) :
    deltaZero S c₁ = deltaZero S c₂ ↔
      ∃ t : H0 B, c₂.1 = C.M.mul (S.π.toFun t.1) c₁.1 := by
  unfold deltaZero
  rw [boundary_fiber, liftElem_spec, liftElem_spec]
  rfl

private theorem deltaZero_base :
    deltaZero S (⟨1, actOne C⟩ : H0 C) = baseH1 A := by
  let c : H0 C := ⟨1, actOne C⟩
  have h : S.π.toFun (1 : B.M.G) = c.1 := homOne S.π
  have hf (g : G.G) : C.act g (S.π.toFun (1 : B.M.G)) = S.π.toFun (1 : B.M.G) := by
    rw [h]
    exact c.2 g
  change deltaZero S c = _
  rw [deltaZero_any S c 1 h hf]
  apply congrArg (class1 (M := A))
  apply Subtype.ext
  funext g
  apply S.ι_inj
  change S.ι.toFun ((boundary S 1 hf).1 g) = S.ι.toFun (1 : A.M.G)
  simp [boundary_val, actOne, homOne]

private theorem deltaZero_at_base (c : H0 C) :
    deltaZero S c = baseH1 A ↔ ∃ b : H0 B, S.π.toFun b.1 = c.1 := by
  have e := deltaZero_fiber S (⟨1, actOne C⟩ : H0 C) c
  rw [deltaZero_base S] at e
  change baseH1 A = deltaZero S c ↔ (∃ b : H0 B, c.1 = S.π.toFun b.1 * 1) at e
  simpa only [mul_one, eq_comm] using e

private theorem fixed_exact (b : H0 B) :
    S.π.toFun b.1 = C.M.one ↔ ∃ a : H0 A, S.ι.toFun a.1 = b.1 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (S.exact _).1 h
    refine ⟨⟨a, fun g => S.ι_inj _ _ ?_⟩, ha⟩
    rw [S.ι.map_act, ha, b.2]
  · rintro ⟨a, ha⟩
    exact (S.exact _).2 ⟨a.1, ha⟩

private theorem iota_exact (x : H1 A) :
    mapH1 S.ι x = baseH1 B ↔ ∃ c : H0 C, deltaZero S c = x := by
  induction x using Quot.inductionOn with
  | _ a =>
    change class1 (mapZ1 S.ι a) = class1 (trivZ1 B) ↔
      ∃ c : H0 C, deltaZero S c = class1 a
    constructor
    · intro e
      obtain ⟨b, hb⟩ := cohom1_iff.mp e.symm
      have h (g : G.G) : S.ι.toFun (a.1 g) = b⁻¹ * B.act g b :=
        (hb g).trans (coboundary_val b g)
      have hf (g : G.G) : C.act g (S.π.toFun b) = S.π.toFun b := by
        have k := congrArg S.π.toFun (h g)
        simp only [pi_iota, homMul, homInv, S.π.map_act] at k
        calc
          C.act g (S.π.toFun b) = S.π.toFun b * ((S.π.toFun b)⁻¹ * C.act g (S.π.toFun b)) :=
            (mul_inv_cancel_left _ _).symm
          _ = S.π.toFun b := by rw [← k, mul_one]
      let c : H0 C := ⟨S.π.toFun b, hf⟩
      refine ⟨c, (deltaZero_any S c b rfl hf).trans ?_⟩
      apply congrArg (class1 (M := A))
      apply Subtype.ext
      funext g
      exact S.ι_inj _ _ ((boundary_val S b hf g).trans (h g).symm)
    · rintro ⟨c, hc⟩
      have hm := congrArg (mapH1 S.ι) hc
      change class1 (mapZ1 S.ι (boundary S (liftElem S c.1) (lift_fixed S c))) =
        class1 (mapZ1 S.ι a) at hm
      unfold boundary at hm
      rw [pullCocycle_spec] at hm
      exact hm.symm.trans (Quot.sound (gauge_related (trivZ1 B) (liftElem S c.1))).symm

private theorem pi_exact (y : H1 B) :
    mapH1 S.π y = baseH1 C ↔ ∃ x : H1 A, mapH1 S.ι x = y := by
  induction y using Quot.inductionOn with
  | _ b =>
    change class1 (mapZ1 S.π b) = class1 (trivZ1 C) ↔
      ∃ x : H1 A, mapH1 S.ι x = class1 b
    constructor
    · intro e
      obtain ⟨m, hm⟩ := cohom1_iff.mp e
      let t := liftElem S m
      have he : mapZ1 S.π (gauge b t) = trivZ1 C := by
        rw [map_gauge]
        change gauge (mapZ1 S.π b) (S.π.toFun (liftElem S m)) = trivZ1 C
        rw [liftElem_spec]
        exact Subtype.ext (funext fun g => (hm g).symm)
      have hk (g : G.G) : S.π.toFun ((gauge b t).1 g) = 1 :=
        congrArg (fun z : Z1 C => z.1 g) he
      refine ⟨class1 (pullCocycle S (gauge b t) hk), ?_⟩
      change class1 (mapZ1 S.ι (pullCocycle S (gauge b t) hk)) = class1 b
      rw [pullCocycle_spec]
      exact (Quot.sound (gauge_related b t)).symm
    · rintro ⟨x, hx⟩
      have e : mapH1 S.π (mapH1 S.ι x) = baseH1 C := by
        induction x using Quot.inductionOn with
        | _ a =>
          change class1 (mapZ1 S.π (mapZ1 S.ι a)) = class1 (trivZ1 C)
          exact congrArg (class1 (M := C)) (Subtype.ext (funext fun g => pi_iota S (a.1 g)))
      rw [hx] at e
      exact e

end Exact

section Central

variable {G : Grp} {A B C : GGroup G} (S : ShortExactGGroup A B C)
variable (hc : IsCentralExt S)

private abbrev class2 (f : Z2 A) : H2 A := Quot.mk (Cohom2 A) f

include S hc in
private theorem central_comm (x y : A.M.G) : x * y = y * x := by
  apply S.ι_inj
  simp only [homMul]
  exact hc x (S.ι.toFun y)

include S hc in
private theorem central_left_comm (x y z : A.M.G) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, central_comm S hc x y, mul_assoc]

private def cob (u : G.G → A.M.G) (g h : G.G) : A.M.G :=
  u g * (A.act g (u h) * (u (g * h))⁻¹)

include S hc in
private theorem cob_mul (u v : G.G → A.M.G) (g h : G.G) :
    cob (fun k => u k * v k) g h = cob u g h * cob v g h := by
  simp only [cob, actOp, mul_inv_rev, mul_assoc, central_comm S hc, central_left_comm S hc]

include S hc in
private theorem cohom2_iff {a b : Z2 A} : class2 a = class2 b ↔ Cohom2 A a b := by
  refine ⟨?_, Quot.sound⟩
  intro e
  have E := Quot.eqvGen_exact e
  clear e
  induction E with
  | rel _ _ h => exact h
  | refl a =>
    refine ⟨fun _ => 1, fun g h => ?_⟩
    change a.1 g h = cob (fun _ => 1) g h * a.1 g h
    simp [cob, actOne]
  | symm a b _ ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨fun g => (u g)⁻¹, fun g h => ?_⟩
    change a.1 g h = cob (fun g => (u g)⁻¹) g h * b.1 g h
    have e : cob (fun g => (u g)⁻¹) g h * cob u g h = 1 := by
      rw [← cob_mul S hc]
      simp [cob, actOne]
    have k : b.1 g h = cob u g h * a.1 g h := hu g h
    rw [k, ← mul_assoc, e, one_mul]
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨u, hu⟩ := ih₁
    obtain ⟨v, hv⟩ := ih₂
    refine ⟨fun g => v g * u g, fun g h => ?_⟩
    change c.1 g h = cob (fun g => v g * u g) g h * a.1 g h
    have h₁ : b.1 g h = cob u g h * a.1 g h := hu g h
    have h₂ : c.1 g h = cob v g h * b.1 g h := hv g h
    rw [h₂, h₁, cob_mul S hc, mul_assoc]

private noncomputable def liftCo (c : Z1 C) (g : G.G) : B.M.G :=
  liftElem S (c.1 g)

private theorem liftCo_spec (c : Z1 C) (g : G.G) :
    S.π.toFun (liftCo S c g) = c.1 g := liftElem_spec S _

private def defect (l : G.G → B.M.G) (g h : G.G) : B.M.G :=
  (l g * B.act g (l h)) * (l (g * h))⁻¹

private theorem defect_kernel (c : Z1 C) (g h : G.G) :
    S.π.toFun (defect (liftCo S c) g h) = 1 := by
  simp only [defect, homMul, homInv, S.π.map_act, liftCo_spec, ← cocycle c, mul_inv_cancel]

private noncomputable def factor (c : Z1 C) (g h : G.G) : A.M.G :=
  kerElem S (defect (liftCo S c) g h) (defect_kernel S c g h)

private theorem factor_spec (c : Z1 C) (g h : G.G) :
    liftCo S c g * B.act g (liftCo S c h) =
      S.ι.toFun (factor S c g h) * liftCo S c (g * h) := by
  rw [factor, kerElem_spec, defect, inv_mul_cancel_right]

include hc in
private theorem central_image (a : A.M.G) (b : B.M.G) :
    S.ι.toFun a * b = b * S.ι.toFun a := hc a b

private noncomputable def obstruction (central : IsCentralExt S) (c : Z1 C) : Z2 A :=
  ⟨factor S c, fun g h k => by
    apply S.ι_inj
    change S.ι.toFun (A.act g (factor S c h k) * factor S c g (h * k)) =
      S.ι.toFun (factor S c (g * h) k * factor S c g h)
    simp only [homMul]
    apply mul_right_cancel (b := liftCo S c (g * (h * k)))
    calc
      _ = liftCo S c g * B.act g (liftCo S c h * B.act h (liftCo S c k)) := by
        rw [factor_spec S c h k, actOp, ← S.ι.map_act,
          ← mul_assoc (liftCo S c g), ← central_image S central (A.act g (factor S c h k)),
          mul_assoc (S.ι.toFun (A.act g (factor S c h k))) (liftCo S c g),
          factor_spec S c g (h * k)]
        exact mul_assoc _ _ _
      _ = _ := by
        rw [actOp, ← actMul, ← mul_assoc, factor_spec S c g h, mul_assoc,
          factor_spec S c (g * h) k, ← mul_assoc,
          central_image S central (factor S c g h), mul_assoc g h k]⟩

include hc in
private theorem corrected_product (c : Z1 C) (u : G.G → A.M.G) (g h : G.G) :
    (S.ι.toFun (u g) * liftCo S c g) * B.act g (S.ι.toFun (u h) * liftCo S c h) =
      S.ι.toFun ((u g * A.act g (u h)) * factor S c g h) * liftCo S c (g * h) := by
  simp only [actOp, ← S.ι.map_act, homMul, mul_assoc]
  have e : liftCo S c g * (S.ι.toFun (A.act g (u h)) * B.act g (liftCo S c h)) =
      S.ι.toFun (A.act g (u h)) * (liftCo S c g * B.act g (liftCo S c h)) := by
    rw [← mul_assoc, ← central_image S hc (A.act g (u h)) (liftCo S c g), mul_assoc]
  rw [e, factor_spec]

include hc in
private theorem correction_iff (c : Z1 C) (u : G.G → A.M.G) (g h : G.G) :
    (1 : A.M.G) = cob u g h * factor S c g h ↔
      u (g * h) = (u g * A.act g (u h)) * factor S c g h := by
  rw [cob, ← mul_assoc (u g), mul_assoc (u g * A.act g (u h)),
    central_comm S hc ((u (g * h))⁻¹) (factor S c g h), ← mul_assoc, eq_comm (a := (1 : A.M.G)),
    mul_inv_eq_one, eq_comm]

include hc in
private theorem obstruction_zero (c : Z1 C) :
    class2 (obstruction S hc c) = baseH2 A ↔ ∃ b : Z1 B, mapZ1 S.π b = c := by
  change class2 (obstruction S hc c) = class2 (trivZ2 A) ↔ _
  rw [cohom2_iff S hc]
  constructor
  · rintro ⟨u, hu⟩
    let b : Z1 B := ⟨fun g => S.ι.toFun (u g) * liftCo S c g, fun g h => by
      change S.ι.toFun (u (g * h)) * liftCo S c (g * h) =
        (S.ι.toFun (u g) * liftCo S c g) * B.act g (S.ι.toFun (u h) * liftCo S c h)
      rw [corrected_product S hc, (correction_iff S hc c u g h).1 (hu g h)]⟩
    refine ⟨b, Subtype.ext (funext fun g => ?_)⟩
    change S.π.toFun (S.ι.toFun (u g) * liftCo S c g) = c.1 g
    simp only [homMul, pi_iota, liftCo_spec, one_mul]
  · rintro ⟨b, hb⟩
    have hb' (g : G.G) : S.π.toFun (b.1 g) = c.1 g :=
      congrArg (fun z : Z1 C => z.1 g) hb
    have hk (g : G.G) : S.π.toFun (b.1 g * (liftCo S c g)⁻¹) = 1 := by
      rw [homMul, homInv, hb', liftCo_spec, mul_inv_cancel]
    let u (g : G.G) := kerElem S (b.1 g * (liftCo S c g)⁻¹) (hk g)
    have hB (g : G.G) : b.1 g = S.ι.toFun (u g) * liftCo S c g := by
      change b.1 g = S.ι.toFun (kerElem S (b.1 g * (liftCo S c g)⁻¹) (hk g)) * liftCo S c g
      rw [kerElem_spec, inv_mul_cancel_right]
    refine ⟨u, fun g h => (correction_iff S hc c u g h).2 ?_⟩
    apply S.ι_inj
    apply mul_right_cancel (b := liftCo S c (g * h))
    rw [← hB (g * h), ← corrected_product S hc, ← hB g, ← hB h, cocycle]

private theorem strict_lift_iff (c : Z1 C) :
    (∃ b : Z1 B, mapZ1 S.π b = c) ↔ ∃ y : H1 B, mapH1 S.π y = class1 c := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨class1 b, congrArg (class1 (M := C)) hb⟩
  · rintro ⟨y, hy⟩
    induction y using Quot.inductionOn with
    | _ b =>
      change class1 (mapZ1 S.π b) = class1 c at hy
      obtain ⟨m, hm⟩ := cohom1_iff.mp hy
      refine ⟨gauge b (liftElem S m), ?_⟩
      rw [map_gauge, liftElem_spec]
      exact Subtype.ext (funext fun g => (hm g).symm)

include hc in
private theorem deltaOne_exists :
    ∃ δ : H1 C → H2 A, ∀ z, δ z = baseH2 A ↔ ∃ y : H1 B, mapH1 S.π y = z := by
  have rep (z : H1 C) : ∃ c : Z1 C, class1 c = z := Quot.exists_rep z
  refine ⟨fun z => class2 (obstruction S hc (Classical.choose (rep z))), fun z => ?_⟩
  rw [obstruction_zero, strict_lift_iff, Classical.choose_spec (rep z)]

end Central

private def twoGroup : Grp where
  G := Bool
  mul := xor
  one := false
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide

private def ofGroup (X : Type) [Group X] : Grp where
  G := X
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul_cancel := inv_mul_cancel
  mul_inv_cancel := mul_inv_cancel

private def trivialAction (G M : Grp) : GGroup G where
  M := M
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_op _ _ _ := rfl
  act_id _ := rfl
  act_inv _ _ := rfl

private abbrev permutationGroup := trivialAction twoGroup (ofGroup (Equiv.Perm (Fin 3)))

private def involutionCocycle (p : Equiv.Perm (Fin 3)) (hp : p * p = 1) :
    Z1 permutationGroup :=
  ⟨fun (g : Bool) => if g then p else 1, fun g h => by
    change (if xor g h then p else 1) =
      (if (show Bool from g) then p else 1) * (if (show Bool from h) then p else 1)
    cases g <;> cases h <;> simp [hp]⟩

private def swapFirst : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private def swapLast : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private theorem swapFirst_sq : swapFirst * swapFirst = 1 := Equiv.swap_mul_self 0 1

private theorem swapLast_sq : swapLast * swapLast = 1 := Equiv.swap_mul_self 1 2

private theorem perm_product_ne : (1 : Equiv.Perm (Fin 3)) ≠
    (swapFirst * swapLast) * (swapFirst * swapLast) := by
  intro h
  have he := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
  exact (by decide : (0 : Fin 3) ≠ 2) he

end OMA.Mo421357

open OMA.S_mo_421357 OMA.Mo421357

theorem OMA.solution : type_of% @OMA.S_mo_421357.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G M a
    exact ⟨twisted a, rfl, fun _ _ => rfl, twistingBijection a, twisting_base a⟩
  · intro G A B C S
    exact ⟨deltaZero S, fixed_exact S, deltaZero_fiber S, deltaZero_at_base S,
      iota_exact S, pi_exact S⟩
  · intro G A B C S hc
    exact deltaOne_exists S hc
  · refine ⟨twoGroup, permutationGroup, involutionCocycle swapFirst swapFirst_sq,
      involutionCocycle swapLast swapLast_sq, ?_⟩
    intro h
    have e := h true true
    change (1 : Equiv.Perm (Fin 3)) * 1 = (swapFirst * swapLast) * (swapFirst * swapLast) at e
    exact perm_product_ne ((one_mul _).symm.trans e)
