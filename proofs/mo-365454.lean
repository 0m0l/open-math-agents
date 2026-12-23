import OMAStatements.S_mo_365454

namespace OMA.X_mo_365454

open CategoryTheory MonoidAlgebra
open scoped TensorProduct

universe u

private abbrev Fun (K G : Type u) := G → K

variable {K : Type u} [Field K]

private noncomputable def ev {G : Type u} (x : G) : Fun K G →ₐ[K] K :=
  Pi.evalAlgHom K (fun _ => K) x

private noncomputable def sep (A G : Type u) [Semiring A] [Algebra K A] [Fintype G] [DecidableEq G] :
    A ⊗[K] Fun K G ≃ₐ[K] (G → A) :=
  Algebra.TensorProduct.piScalarRight K K A G

private noncomputable def fiber {A G : Type u} [Semiring A] [Algebra K A] [Fintype G] [DecidableEq G]
    (y : G) : A ⊗[K] Fun K G →ₐ[K] A :=
  (Pi.evalAlgHom K (fun _ => A) y).comp (sep (K := K) A G).toAlgHom

@[simp] private theorem fiber_tmul {A G : Type u} [Semiring A] [Algebra K A] [Fintype G] [DecidableEq G]
    (y : G) (a : A) (b : Fun K G) :
    fiber (K := K) y (a ⊗ₜ[K] b) = b y • a := rfl

private noncomputable def ev₂ {G H : Type u} [Fintype H] [DecidableEq H] (x : G) (y : H) :
    Fun K G ⊗[K] Fun K H →ₐ[K] K :=
  (ev (K := K) x).comp (fiber (K := K) y)

@[simp] private theorem ev₂_tmul {G H : Type u} [Fintype H] [DecidableEq H]
    (x : G) (y : H) (a : Fun K G) (b : Fun K H) :
    ev₂ (K := K) x y (a ⊗ₜ[K] b) = a x * b y := by
  change b y * a x = _
  exact mul_comm _ _

private theorem ext₂ {G H : Type u} [Fintype H] [DecidableEq H] {p q : Fun K G ⊗[K] Fun K H}
    (h : ∀ x y, ev₂ (K := K) x y p = ev₂ (K := K) x y q) : p = q :=
  (sep (K := K) (Fun K G) H).injective (funext fun y => funext fun x => h x y)

private noncomputable def splitRight {A B G : Type u} [Semiring A] [Algebra K A]
    [Semiring B] [Algebra K B] [Fintype G] [DecidableEq G] :
    A ⊗[K] (B ⊗[K] Fun K G) ≃ₐ[K] (G → A ⊗[K] B) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) (sep (K := K) B G)).trans
    (Algebra.TensorProduct.piRight K K A (fun _ : G => B))

private theorem splitRight_apply {A B G : Type u} [Semiring A] [Algebra K A]
    [Semiring B] [Algebra K B] [Fintype G] [DecidableEq G]
    (p : A ⊗[K] (B ⊗[K] Fun K G)) (z : G) :
    splitRight (K := K) p z = Algebra.TensorProduct.map (AlgHom.id K A) (fiber (K := K) z) p := by
  induction p with
  | zero => simp
  | tmul a b => rfl
  | add p q hp hq =>
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hp hq

private noncomputable def delta {G : Type u} [Mul G] [Fintype G] [DecidableEq G] :
    Fun K G →ₐ[K] (Fun K G ⊗[K] Fun K G) :=
  (sep (K := K) (Fun K G) G).symm.toAlgHom.comp
    (AlgHom.pi (fun y => AlgHom.pi (fun x => ev (K := K) (x*y))))

@[simp] private theorem eval_delta {G : Type u} [Mul G] [Fintype G] [DecidableEq G]
    (f : Fun K G) (x y : G) : ev₂ (K := K) x y (delta (K := K) f) = f (x*y) := by
  change sep (K := K) (Fun K G) G ((sep (K := K) (Fun K G) G).symm (fun y x => f (x*y))) y x = _
  rw [AlgEquiv.apply_symm_apply]

private theorem coassoc_fun {G : Type u} [Group G] [Fintype G] [DecidableEq G] :
    (Algebra.TensorProduct.assoc K K K (Fun K G) (Fun K G) (Fun K G)).toAlgHom.comp
      ((Algebra.TensorProduct.map (delta (K := K)) (AlgHom.id K (Fun K G))).comp (delta (K := K))) =
    (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (delta (K := K))).comp (delta (K := K)) := by
  ext f : 1
  apply (splitRight (K := K)).injective
  funext z
  rw [splitRight_apply, splitRight_apply]
  apply ext₂
  intro x y
  let E := fun p : Fun K G ⊗[K] (Fun K G ⊗[K] Fun K G) =>
    ev₂ (K := K) x y (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (fiber (K := K) z) p)
  have hl (p : Fun K G ⊗[K] Fun K G) :
      E ((Algebra.TensorProduct.assoc K K K (Fun K G) (Fun K G) (Fun K G))
        (Algebra.TensorProduct.map (delta (K := K)) (AlgHom.id K (Fun K G)) p)) =
      ev₂ (K := K) (x*y) z p := by
    induction p with
    | zero => simp [E]
    | tmul a b =>
      change E ((Algebra.TensorProduct.assoc K K K (Fun K G) (Fun K G) (Fun K G))
        (delta (K := K) a ⊗ₜ[K] b)) = _
      have hi (D : Fun K G ⊗[K] Fun K G) :
          E ((Algebra.TensorProduct.assoc K K K (Fun K G) (Fun K G) (Fun K G))
            (D ⊗ₜ[K] b)) = ev₂ (K := K) x y D * b z := by
        induction D with
        | zero => simp [E]
        | tmul c d => simp [E]; ring
        | add c d hc hd => simp [E, TensorProduct.add_tmul, add_mul, ← hc, ← hd]
      rw [hi, eval_delta, ev₂_tmul]
    | add p q hp hq =>
      simpa [E, map_add] using congrArg₂ (· + ·) hp hq
  have hr (p : Fun K G ⊗[K] Fun K G) :
      E (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (delta (K := K)) p) =
      ev₂ (K := K) x (y*z) p := by
    induction p with
    | zero => simp [E]
    | tmul a b =>
      simp only [E, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ev₂_tmul]
      change a x * ev₂ (K := K) y z (delta (K := K) b) = _
      rw [eval_delta]
    | add p q hp hq => simpa [E, map_add] using congrArg₂ (· + ·) hp hq
  change E ((Algebra.TensorProduct.assoc K K K (Fun K G) (Fun K G) (Fun K G))
    (Algebra.TensorProduct.map (delta (K := K)) (AlgHom.id K (Fun K G)) (delta (K := K) f))) =
    E (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (delta (K := K)) (delta (K := K) f))
  rw [hl, hr, eval_delta, eval_delta, mul_assoc]

private theorem left_fun {G : Type u} [Group G] [Fintype G] [DecidableEq G] :
    (Algebra.TensorProduct.map (ev (K := K) (1 : G)) (AlgHom.id K (Fun K G))).comp (delta (K := K)) =
      (Algebra.TensorProduct.lid K (Fun K G)).symm := by
  ext f : 1
  apply (Algebra.TensorProduct.lid K (Fun K G)).injective
  funext x
  have h (p : Fun K G ⊗[K] Fun K G) :
      Algebra.TensorProduct.lid K (Fun K G)
        (Algebra.TensorProduct.map (ev (K := K) (1:G)) (AlgHom.id K (Fun K G)) p) x = ev₂ (K := K) (1:G) x p := by
    induction p with
    | zero => simp
    | tmul a b => change a 1 * b x = _; rw [ev₂_tmul]
    | add p q hp hq => simpa using congrArg₂ (· + ·) hp hq
  change Algebra.TensorProduct.lid K (Fun K G)
    (Algebra.TensorProduct.map (ev (K := K) (1:G)) (AlgHom.id K (Fun K G)) (delta (K := K) f)) x =
      (Algebra.TensorProduct.lid K (Fun K G) ((Algebra.TensorProduct.lid K (Fun K G)).symm f)) x
  rw [h, eval_delta, one_mul, AlgEquiv.apply_symm_apply]

private theorem right_fun {G : Type u} [Group G] [Fintype G] [DecidableEq G] :
    (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (ev (K := K) (1 : G))).comp (delta (K := K)) =
      (Algebra.TensorProduct.rid K K (Fun K G)).symm := by
  ext f : 1
  apply (Algebra.TensorProduct.rid K K (Fun K G)).injective
  funext x
  have h (p : Fun K G ⊗[K] Fun K G) :
      Algebra.TensorProduct.rid K K (Fun K G)
        (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (ev (K := K) (1:G)) p) x = ev₂ (K := K) x (1:G) p := by
    induction p with
    | zero => simp
    | tmul a b => change b 1 * a x = _; rw [ev₂_tmul, mul_comm]
    | add p q hp hq => simpa using congrArg₂ (· + ·) hp hq
  change Algebra.TensorProduct.rid K K (Fun K G)
    (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (ev (K := K) (1:G)) (delta (K := K) f)) x =
      (Algebra.TensorProduct.rid K K (Fun K G) ((Algebra.TensorProduct.rid K K (Fun K G)).symm f)) x
  rw [h, eval_delta, mul_one, AlgEquiv.apply_symm_apply]

private noncomputable instance (priority := 2000) funBialgebra {G : Type u} [Group G] [Fintype G] [DecidableEq G] :
    Bialgebra K (Fun K G) :=
  Bialgebra.ofAlgHom (delta (K := K)) (ev (K := K) 1) coassoc_fun left_fun right_fun

private noncomputable instance (priority := 2000) funCoalgebraStruct {G : Type u}
    [Group G] [Fintype G] [DecidableEq G] : CoalgebraStruct K (Fun K G) :=
  (funBialgebra (K := K) (G := G)).toCoalgebraStruct

private noncomputable def pull {G H : Type u} (h : H → G) : Fun K G →ₐ[K] Fun K H :=
  AlgHom.pi fun x => ev (K := K) (h x)

private noncomputable instance (priority := 2000) funHopf {G : Type u} [Group G] [Fintype G] [DecidableEq G] :
    HopfAlgebra K (Fun K G) := by
  refine HopfAlgebra.ofAlgHom (pull (K := K) Inv.inv) ?_ ?_
  · ext f : 1
    funext x
    have h (p : Fun K G ⊗[K] Fun K G) :
        Algebra.TensorProduct.lift (pull (K := K) Inv.inv) (AlgHom.id K (Fun K G)) (fun _ _ => Commute.all _ _) p x =
          ev₂ (K := K) x⁻¹ x p := by
      induction p with
      | zero => simp
      | tmul a b => rw [Algebra.TensorProduct.lift_tmul, ev₂_tmul]; rfl
      | add p q hp hq => simpa using congrArg₂ (· + ·) hp hq
    change Algebra.TensorProduct.lift (pull (K := K) Inv.inv) (AlgHom.id K (Fun K G))
      (fun _ _ => Commute.all _ _) (delta (K := K) f) x = f 1
    rw [h, eval_delta, inv_mul_cancel]
  · ext f : 1
    funext x
    have h (p : Fun K G ⊗[K] Fun K G) :
        Algebra.TensorProduct.lift (AlgHom.id K (Fun K G)) (pull (K := K) Inv.inv) (fun _ _ => Commute.all _ _) p x =
          ev₂ (K := K) x x⁻¹ p := by
      induction p with
      | zero => simp
      | tmul a b => rw [Algebra.TensorProduct.lift_tmul, ev₂_tmul]; rfl
      | add p q hp hq => simpa using congrArg₂ (· + ·) hp hq
    change Algebra.TensorProduct.lift (AlgHom.id K (Fun K G)) (pull (K := K) Inv.inv)
      (fun _ _ => Commute.all _ _) (delta (K := K) f) x = f 1
    rw [h, eval_delta, mul_inv_cancel]

private noncomputable def restriction {G H : Type u} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (h : G →* H) : Fun K H →ₐc[K] Fun K G := by
  refine BialgHom.ofAlgHom (pull (K := K) h) ?_ ?_
  · ext f : 1
    change f (h 1) = f 1
    rw [map_one]
  · ext f : 1
    apply ext₂
    intro x y
    have he (p : Fun K H ⊗[K] Fun K H) :
        ev₂ (K := K) x y (Algebra.TensorProduct.map (pull (K := K) h) (pull (K := K) h) p) = ev₂ (K := K) (h x) (h y) p := by
      induction p with
      | zero => simp
      | tmul a b => simp; rfl
      | add p q hp hq => simpa using congrArg₂ (· + ·) hp hq
    symm
    change ev₂ (K := K) x y (delta (K := K) (pull (K := K) h f)) = ev₂ (K := K) x y (Algebra.TensorProduct.map (pull (K := K) h) (pull (K := K) h) (delta (K := K) f))
    rw [he, eval_delta, eval_delta]
    change f (h (x*y)) = f (h x*h y)
    rw [map_mul]


private abbrev Two := ULift.{u} (Multiplicative (ZMod 2))
private abbrev flip : Two.{u} := ULift.up (Multiplicative.ofAdd 1)

private theorem flip_ne : (flip : Two.{u}) ≠ 1 := by decide

private theorem flip_sq : (flip : Two.{u}) * flip = 1 := by decide

private theorem two_cases (x : Two.{u}) : x = 1 ∨ x = flip := by
  obtain ⟨x⟩ := x
  fin_cases x <;> decide

private def sign (g x : Two.{u}) : K := if g = 1 ∨ x = 1 then 1 else -1

private theorem sign_mul (g x y : Two.{u}) :
    sign (K := K) g (x*y) = sign (K := K) g x * sign (K := K) g y := by
  rcases two_cases x with rfl | rfl <;> rcases two_cases y with rfl | rfl <;>
    rcases two_cases g with rfl | rfl <;> simp [sign, flip_ne, flip_sq]

private def characters : Two.{u} →* Fun K Two.{u} where
  toFun g := sign g
  map_one' := by funext x; simp [sign]
  map_mul' g h := by
    funext x
    change sign (K := K) (g*h) x = sign (K := K) g x * sign (K := K) h x
    simpa [sign, or_comm] using sign_mul (K := K) x g h

private theorem groupAlg_ext {G A : Type u} [Group G] [Semiring A] [Algebra K A]
    {f g : MonoidAlgebra K G →ₐ[K] A}
    (h : ∀ x, f (of K G x) = g (of K G x)) : f = g := by
  apply AlgHom.ext
  intro p
  induction p using MonoidAlgebra.induction_on with
  | of x => exact h x
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul a b hb => simp only [map_smul, hb]

private noncomputable def fourier : MonoidAlgebra K Two.{u} →ₐc[K] Fun K Two.{u} := by
  let l := MonoidAlgebra.lift K (Fun K Two.{u}) Two.{u} (characters (K := K))
  refine BialgHom.ofAlgHom l ?_ ?_
  · apply groupAlg_ext
    intro g
    change (l (of K Two.{u} g)) 1 = _
    rw [show l (of K Two.{u} g) = characters (K := K) g from lift_of _ _]
    change sign (K := K) g 1 = Coalgebra.counit (R := K) (of K Two.{u} g)
    simp [sign, MonoidAlgebra.of_apply]
  · apply groupAlg_ext
    intro g
    apply ext₂
    rw [show (Bialgebra.comulAlgHom K (Fun K Two.{u})).comp l (of K Two.{u} g) =
      delta (K := K) (characters (K := K) g) from
      congrArg (delta (K := K)) (lift_of _ _)]
    have h : Coalgebra.comul (R := K) (of K Two.{u} g) =
        of K Two.{u} g ⊗ₜ[K] of K Two.{u} g := (MonoidAlgebra.isGroupLikeElem_of g).comul_eq_tmul_self
    intro x y
    symm
    change ev₂ (K := K) x y (delta (K := K) (characters (K := K) g)) =
      ev₂ (K := K) x y (Algebra.TensorProduct.map l l (Coalgebra.comul (R := K) (of K Two.{u} g)))
    rw [h, Algebra.TensorProduct.map_tmul, eval_delta, ev₂_tmul,
      show l (of K Two.{u} g) = characters (K := K) g from lift_of _ _]
    exact sign_mul g x y

private theorem fourier_of (g x : Two.{u}) :
    fourier (K := K) (of K Two.{u} g) x = sign (K := K) g x := by
  exact congrFun (lift_of (characters (K := K)) g) x

private noncomputable def fourierEquiv [CharZero K] : MonoidAlgebra K Two.{u} ≃ₐc[K] Fun K Two.{u} := by
  apply BialgEquiv.ofBijective (fourier (K := K))
  have hdim : Module.finrank K (MonoidAlgebra K Two.{u}) = Module.finrank K (Fun K Two.{u}) := by
    calc
      _ = Module.finrank K (Two.{u} →₀ K) := (MonoidAlgebra.coeffLinearEquiv K).finrank_eq
      _ = Fintype.card Two.{u} := Module.finrank_finsupp_self K
      _ = _ := (Module.finrank_fintype_fun_eq_card K).symm
  suffices hs : Function.Surjective (fourier (K := K)) from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (fourier (K := K)).toLinearMap)).mpr hs, hs⟩
  intro f
  refine ⟨((f 1 + f flip)/2) • of K Two.{u} 1 + ((f 1 - f flip)/2) • of K Two.{u} flip, ?_⟩
  funext x
  rw [map_add, map_smul, map_smul]
  change ((f 1 + f flip)/2) * (fourier (K := K) (of K Two.{u} 1) x) +
    ((f 1 - f flip)/2) * (fourier (K := K) (of K Two.{u} flip) x) = f x
  rw [fourier_of, fourier_of]
  rcases two_cases x with rfl | rfl <;> simp [sign, flip_ne] <;> ring

private def fromTwo {G : Type u} [Group G] (g : G) (h : g*g=1) : Two.{u} →* G where
  toFun x := if x=1 then 1 else g
  map_one' := by simp
  map_mul' a b := by
    rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl <;> simp [flip_ne, flip_sq, h]

private theorem fromTwo_flip {G : Type u} [Group G] (g : G) (h : g*g=1) :
    fromTwo g h flip = g := by
  simp [fromTwo, flip_ne]


private noncomputable def probe {A : Type u} [Semiring A] [Algebra K A]
    (f g : A →ₐ[K] K) : A ⊗[K] A →ₐ[K] K :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

private theorem probe_map {A B : Type u} [Semiring A] [Algebra K A]
    [Semiring B] [Algebra K B] (j : A →ₐ[K] B) (f g : B →ₐ[K] K) (p : A ⊗[K] A) :
    probe f g (Algebra.TensorProduct.map j j p) = probe (f.comp j) (g.comp j) p := by
  induction p with
  | zero => simp
  | tmul a b => simp [probe]
  | add p q hp hq => simpa using congrArg₂ (· + ·) hp hq

private theorem probe_swap {A : Type u} [Semiring A] [Algebra K A] (f g : A →ₐ[K] K)
    (p : A ⊗[K] A) : probe f g (TensorProduct.comm K A A p) = probe g f p := by
  induction p with
  | zero => simp
  | tmul a b => simp [probe, mul_comm]
  | add p q hp hq => simpa using congrArg₂ (· + ·) hp hq

private theorem commuting_scores {A B : Type u} [Semiring A] [Bialgebra K A]
    [Semiring B] [Bialgebra K B] [Coalgebra.IsCocomm K B]
    (j : A →ₐc[K] B) (f g : B →ₐ[K] K) (p : A) :
    probe (f.comp j.toAlgHom) (g.comp j.toAlgHom) (Coalgebra.comul p) =
    probe (g.comp j.toAlgHom) (f.comp j.toAlgHom) (Coalgebra.comul p) := by
  have h : Algebra.TensorProduct.map j.toAlgHom j.toAlgHom (Coalgebra.comul p) =
      Coalgebra.comul (R := K) (j p) :=
    DFunLike.congr_fun j.map_comp_comulAlgHom p
  rw [← probe_map, ← probe_map, h, ← probe_swap f g, Coalgebra.comm_comul]

private theorem probe_fun {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (x y : G) (p : Fun K G) :
    probe (ev (K := K) x) (ev (K := K) y) (Coalgebra.comul p) = p (x*y) := by
  have h (z : Fun K G ⊗[K] Fun K G) :
      probe (ev (K := K) x) (ev (K := K) y) z = ev₂ (K := K) x y z := by
    induction z with
    | zero => simp
    | tmul a b => simp [probe]; rfl
    | add a b ha hb => simpa using congrArg₂ (· + ·) ha hb
  change probe (ev (K := K) x) (ev (K := K) y) (delta (K := K) p) = _
  rw [h, eval_delta]

private theorem factor_pair {F : GrpCat.{u} ⥤ HopfAlgCat.{u} K} [F.IsRightAdjoint]
    (H : HopfAlgCat.{u} K) (G₁ G₂ : Type u) [Group G₁] [Group G₂]
    (f : H ⟶ F.obj (GrpCat.of G₁)) (g : H ⟶ F.obj (GrpCat.of G₂)) :
    ∃ j : H ⟶ F.obj (GrpCat.of (G₁ × G₂)),
      j ≫ F.map (GrpCat.ofHom (MonoidHom.fst G₁ G₂)) = f ∧
      j ≫ F.map (GrpCat.ofHom (MonoidHom.snd G₁ G₂)) = g := by
  let adj := Adjunction.ofIsRightAdjoint F
  let a := (adj.homEquiv H (GrpCat.of G₁)).symm f
  let b := (adj.homEquiv H (GrpCat.of G₂)).symm g
  let p : F.leftAdjoint.obj H ⟶ GrpCat.of (G₁ × G₂) := GrpCat.ofHom (a.hom.prod b.hom)
  refine ⟨adj.homEquiv H (GrpCat.of (G₁ × G₂)) p, ?_, ?_⟩
  · rw [← adj.homEquiv_naturality_right]
    change adj.homEquiv H (GrpCat.of G₁) a = f
    exact Equiv.apply_symm_apply _ _
  · rw [← adj.homEquiv_naturality_right]
    change adj.homEquiv H (GrpCat.of G₂) b = g
    exact Equiv.apply_symm_apply _ _

private abbrev ThreeSym := ULift.{u} (Equiv.Perm (Fin 3))
private def alpha : ThreeSym.{u} := ULift.up (Equiv.swap 0 1)
private def beta : ThreeSym.{u} := ULift.up (Equiv.swap 1 2)

private theorem alpha_sq : (alpha : ThreeSym.{u}) * alpha = 1 := by decide
private theorem beta_sq : (beta : ThreeSym.{u}) * beta = 1 := by decide
private theorem alpha_beta : (alpha : ThreeSym.{u}) * beta ≠ beta * alpha := by decide

private theorem not_right [CharZero K] :
    ¬(OMA.S_mo_365454.groupHopfAlgebra K).IsRightAdjoint := by
  intro h
  let F := OMA.S_mo_365454.groupHopfAlgebra K
  let : F.IsRightAdjoint := h
  let H := HopfAlgCat.of K (Fun K ThreeSym.{u})
  let G := GrpCat.of Two.{u}
  let P := GrpCat.of (Two.{u} × Two.{u})
  let e := fourierEquiv (K := K)
  let f := e.symm.toBialgHom.comp (restriction (K := K) (fromTwo alpha alpha_sq))
  let g := e.symm.toBialgHom.comp (restriction (K := K) (fromTwo beta beta_sq))
  let fH : H ⟶ F.obj G := HopfAlgCat.ofHom f
  let gH : H ⟶ F.obj G := HopfAlgCat.ofHom g
  obtain ⟨j, hj₁, hj₂⟩ := factor_pair (F := F) H Two.{u} Two.{u} fH gH
  let A : F.obj P ⟶ F.obj G := F.map (GrpCat.ofHom (MonoidHom.fst Two.{u} Two.{u}))
  let B : F.obj P ⟶ F.obj G := F.map (GrpCat.ofHom (MonoidHom.snd Two.{u} Two.{u}))
  let score := (ev (K := K) flip).comp e.toAlgEquiv.toAlgHom
  let f₁ : F.obj P →ₐ[K] K := score.comp A.toBialgHom.toAlgHom
  let f₂ : F.obj P →ₐ[K] K := score.comp B.toBialgHom.toAlgHom
  have hf₁ : f₁.comp j.toBialgHom.toAlgHom = ev (K := K) alpha := by
    have h₁ : A.toBialgHom.comp j.toBialgHom = f :=
      congrArg HopfAlgCat.Hom.toBialgHom hj₁
    change score.comp (A.toBialgHom.comp j.toBialgHom).toAlgHom = _
    rw [h₁]
    apply AlgHom.ext
    intro p
    change e (e.symm (restriction (K := K) (fromTwo alpha alpha_sq) p)) flip = p alpha
    rw [e.apply_symm_apply]
    change p (fromTwo alpha alpha_sq flip) = p alpha
    rw [fromTwo_flip]
  have hf₂ : f₂.comp j.toBialgHom.toAlgHom = ev (K := K) beta := by
    have h₂ : B.toBialgHom.comp j.toBialgHom = g :=
      congrArg HopfAlgCat.Hom.toBialgHom hj₂
    change score.comp (B.toBialgHom.comp j.toBialgHom).toAlgHom = _
    rw [h₂]
    apply AlgHom.ext
    intro p
    change e (e.symm (restriction (K := K) (fromTwo beta beta_sq) p)) flip = p beta
    rw [e.apply_symm_apply]
    change p (fromTwo beta beta_sq flip) = p beta
    rw [fromTwo_flip]
  let p : H := fun x => if x = alpha * beta then 1 else 0
  have : Coalgebra.IsCocomm K (F.obj P) :=
    inferInstanceAs (Coalgebra.IsCocomm K (MonoidAlgebra K (Two.{u} × Two.{u})))
  have hc := commuting_scores j.toBialgHom f₁ f₂ p
  rw [hf₁, hf₂, probe_fun, probe_fun] at hc
  simp [p, alpha_beta.symm] at hc

end OMA.X_mo_365454

universe u

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365454.main) := by
  intro h
  let K := ULift.{_} ℚ
  have : CharZero K := ⟨fun m n hmn => by
    have he := congrArg ULift.down hmn
    exact Nat.cast_injective (R := ℚ) he⟩
  exact OMA.X_mo_365454.not_right (K := K) (h K)
