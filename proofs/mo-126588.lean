import OMAStatements.S_mo_126588

/- Counterexample to Li Yu's question (MathOverflow 126588, statement PR #174321).
Over F₃ the
Klein four group has projective trivial representation. Over F₂ consider the
three central extension parameters for the squares of the basis lifts and
their commutator. Killing all relator coordinates and fixing both basis lifts
forces every parameter and every generator lift coordinate to vanish. This
gives at least one more relator than generator in every presentation. -/

namespace KleinPresentation
abbrev K := ZMod 2
abbrev G := Multiplicative (K × K)

structure E (M : Type*) (a b c : M) where
  x : K
  y : K
  z : M

namespace E

theorem ext {M : Type*} {a b c : M} {u v : E M a b c}
    (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; congr

variable {M : Type*} [AddCommGroup M] [Module K M] {a b c : M}

instance : One (E M a b c) := ⟨⟨0,0,0⟩⟩
instance : Mul (E M a b c) := ⟨fun v w =>
  ⟨v.x+w.x, v.y+w.y, v.z+w.z + (v.x*w.x) • a + (v.y*w.y) • b + (v.x*w.y) • c⟩⟩
instance : Inv (E M a b c) := ⟨fun v =>
  ⟨-v.x,-v.y,-v.z + (v.x*v.x) • a + (v.y*v.y) • b + (v.x*v.y) • c⟩⟩
omit [Module K M] in
@[simp] lemma one_x : (1 : E M a b c).x = 0 := rfl
omit [Module K M] in
@[simp] lemma one_y : (1 : E M a b c).y = 0 := rfl
omit [Module K M] in
@[simp] lemma one_z : (1 : E M a b c).z = 0 := rfl
@[simp] lemma mul_x (v w : E M a b c) : (v*w).x = v.x+w.x := rfl
@[simp] lemma mul_y (v w : E M a b c) : (v*w).y = v.y+w.y := rfl
@[simp] lemma mul_z (v w : E M a b c) : (v*w).z =
    v.z+w.z + (v.x*w.x) • a + (v.y*w.y) • b + (v.x*w.y) • c := rfl
@[simp] lemma inv_x (v : E M a b c) : v⁻¹.x = -v.x := rfl
@[simp] lemma inv_y (v : E M a b c) : v⁻¹.y = -v.y := rfl
@[simp] lemma inv_z (v : E M a b c) : v⁻¹.z =
    -v.z + (v.x*v.x) • a + (v.y*v.y) • b + (v.x*v.y) • c := rfl

instance : Group (E M a b c) where
  mul_assoc u v w := by apply E.ext <;> simp [mul_add,add_mul,add_smul] <;> abel
  one_mul v := by apply E.ext <;> simp
  mul_one v := by apply E.ext <;> simp
  inv_mul_cancel v := by
    apply E.ext <;> simp only [mul_x,mul_y,mul_z,inv_x,inv_y,inv_z,one_x,one_y,one_z,neg_mul,neg_smul] <;> abel

def proj : E M a b c →* G where
  toFun v := Multiplicative.ofAdd (v.x,v.y)
  map_one' := rfl
  map_mul' _ _ := rfl

variable {N : Type*} [AddCommGroup N] [Module K N]
def map (f : M →ₗ[K] N) : E M a b c →* E N (f a) (f b) (f c) where
  toFun v := ⟨v.x,v.y,f v.z⟩
  map_one' := by apply E.ext <;> simp
  map_mul' v w := by apply E.ext <;> simp

end E

private def ex : G := Multiplicative.ofAdd (1,0)
private def ey : G := Multiplicative.ofAdd (0,1)

private lemma split_obstruction {a b c : K} (s : G →* E K a b c)
    (hx : s ex = ⟨1,0,0⟩) (hy : s ey = ⟨0,1,0⟩) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ ∀ g, (s g).z = 0 := by
  have hxx : ex*ex = 1 := by decide
  have hyy : ey*ey = 1 := by decide
  have hxy : ex*ey = ey*ex := by decide
  have ha := congrArg E.z ((s.map_mul ex ex).symm.trans (by rw [hxx,map_one]))
  have hb := congrArg E.z ((s.map_mul ey ey).symm.trans (by rw [hyy,map_one]))
  have hc := congrArg E.z (show s ex * s ey = s ey * s ex by rw [← map_mul, ← map_mul, hxy])
  rw [hx] at ha
  rw [hy] at hb
  rw [hx,hy] at hc
  change 0+0+(1*1:K)•a+(0*0:K)•b+(1*0:K)•c = 0 at ha
  change 0+0+(0*0:K)•a+(1*1:K)•b+(0*1:K)•c = 0 at hb
  change 0+0+(1*0:K)•a+(0*1:K)•b+(1*1:K)•c =
    0+0+(0*1:K)•a+(1*0:K)•b+(0*0:K)•c at hc
  simp only [mul_zero,mul_one,zero_smul,one_smul,add_zero,zero_add] at ha hb hc
  refine ⟨ha,hb,hc,fun g => ?_⟩
  have all : ∀ g : G, g = 1 ∨ g = ex ∨ g = ey ∨ g = ex*ey := by decide
  rcases all g with rfl|rfl|rfl|rfl
  · rw [map_one]; rfl
  · rw [hx]
  · rw [hy]
  · rw [map_mul,hx,hy]
    change 0+0+(1*0:K)•a+(0*1:K)•b+(1*1:K)•c = 0
    simp [hc]

/-- Fix words for the two basis vectors. The linear equations on generator lifts
and the three cocycle parameters come from the relators and these two words. -/
private theorem relator_bound {m n : ℕ} (rels : Fin n → FreeGroup (Fin m))
    (e : PresentedGroup (Set.range rels) ≃* G) : m+1 ≤ n := by
  classical
  let R := Set.range rels
  let ρ := e.toMonoidHom.comp (PresentedGroup.mk R)
  have hsur : Function.Surjective ρ := e.surjective.comp (PresentedGroup.mk_surjective R)
  obtain ⟨X,hX⟩ := hsur ex
  obtain ⟨Y,hY⟩ := hsur ey
  -- Compute the central coordinate of each word as a linear form in all parameters.
  let A := (Fin m ⊕ Fin 3) → K
  let coord (i : Fin m ⊕ Fin 3) : Module.Dual K A := LinearMap.proj i
  let a := coord (.inr 0)
  let b := coord (.inr 1)
  let c := coord (.inr 2)
  let gen (i : Fin m) : E (Module.Dual K A) a b c :=
    ⟨(ρ (FreeGroup.of i)).toAdd.1, (ρ (FreeGroup.of i)).toAdd.2, coord (.inl i)⟩
  let L := FreeGroup.lift gen
  have base : E.proj.comp L = ρ := by
    apply FreeGroup.ext_hom
    intro i
    simp [L,gen,E.proj]
  have proj (w) : E.proj (L w) = ρ w := DFunLike.congr_fun base w
  let word : Fin n ⊕ Fin 2 → FreeGroup (Fin m) :=
    Sum.elim rels (fun j => if j = 0 then X else Y)
  let equations : A →ₗ[K] ((Fin n ⊕ Fin 2) → K) :=
    LinearMap.pi (fun i => (L (word i)).z)
  have inj : Function.Injective equations := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    have zeroAt (i) : (L (word i)).z t = 0 := congrFun ht i
    let ev : Module.Dual K A →ₗ[K] K := {
      toFun := fun v => v t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    let L' := (E.map (a:=a) (b:=b) (c:=c) ev).comp L
    let gen' := fun i => L' (FreeGroup.of i)
    have hlift : FreeGroup.lift gen' = L' := by
      apply FreeGroup.ext_hom
      intro i
      simp [gen']
    have hrels (r) (hr : r ∈ R) : FreeGroup.lift gen' r = 1 := by
      obtain ⟨j,rfl⟩ := hr
      have hb : ρ (rels j) = 1 := by
        change e (PresentedGroup.mk R (rels j)) = 1
        rw [PresentedGroup.one_of_mem (Set.mem_range_self j),map_one]
      have hbase := (proj (rels j)).trans hb
      rw [hlift]
      apply E.ext
      · exact congrArg (fun v : G => v.toAdd.1) hbase
      · exact congrArg (fun v : G => v.toAdd.2) hbase
      · exact zeroAt (.inl j)
    -- At a common zero the lifted word map descends to the Klein four group.
    let s := (PresentedGroup.toGroup hrels).comp e.symm.toMonoidHom
    have descent (w) : s (ρ w) = L' w := by
      change PresentedGroup.toGroup hrels (e.symm (e (PresentedGroup.mk R w))) = _
      rw [e.symm_apply_apply]
      change FreeGroup.lift gen' w = L' w
      rw [hlift]
    have hx : s ex = ⟨1,0,0⟩ := by
      rw [← hX,descent]
      have p := (proj X).trans hX
      exact E.ext (congrArg (fun v : G => v.toAdd.1) p)
        (congrArg (fun v : G => v.toAdd.2) p) (zeroAt (.inr 0))
    have hy : s ey = ⟨0,1,0⟩ := by
      rw [← hY,descent]
      have p := (proj Y).trans hY
      exact E.ext (congrArg (fun v : G => v.toAdd.1) p)
        (congrArg (fun v : G => v.toAdd.2) p) (zeroAt (.inr 1))
    obtain ⟨ha,hb,hc,hs⟩ := split_obstruction s hx hy
    funext i
    rcases i with i|j
    · have h := hs (ρ (FreeGroup.of i))
      rw [descent] at h
      change (coord (.inl i)) t = 0
      simpa [L',L,E.map,gen,ev] using h
    · fin_cases j
      exacts [ha,hb,hc]
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [A,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin] at dim
  omega

end KleinPresentation


open CategoryTheory
open scoped MonoidAlgebra

universe u

private lemma finite_homology_vanish (k G : Type u) [Field k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] (A : Rep.{u} k G) (n : ℕ) :
    Subsingleton (groupHomology A (n+1)) := by
  classical
  let e := Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)
  let T := Rep.trivial k G k
  let M := e.functor.obj T
  let : Module.Projective k[G] M := Module.projective_of_isSemisimpleRing _ _
  let : Projective T := e.toAdjunction.projective_of_map_projective T
    (inferInstanceAs (Projective M))
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((Rep.isZero_Tor_succ_of_projective A T n).of_iso (groupHomologyIsoTor A _))

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private lemma klein_vanish : Subsingleton
    (groupHomology (Rep.trivial (ULift.{u} (ZMod 3)) (ULift.{u} Klein) (ULift.{u} (ZMod 3))) 2) := by
  let : NeZero (Nat.card (ULift.{u} Klein) : ULift.{u} (ZMod 3)) := by
    constructor
    rw [Nat.card_ulift, show Nat.card Klein = 4 by change Nat.card (ZMod 2 × ZMod 2) = 4; simp [Nat.card_eq_fintype_card]]
    exact fun h => (by decide : (4 : ZMod 3) ≠ 0) (congrArg ULift.down h)
  exact finite_homology_vanish _ _ _ 1

private theorem obstruction : ¬ (type_of% @OMA.S_mo_126588.main.{u}) := by
  intro claim
  obtain ⟨m,n,rels,⟨e⟩,hk⟩ := claim (ULift.{u} Klein) 3 ⟨by decide, klein_vanish⟩
  have lo := KleinPresentation.relator_bound rels (e.trans MulEquiv.ulift)
  let d := Matrix.toLin' (OMA.S_mo_126588.presentationBoundary 3 rels)
  have inj : Function.Injective d := LinearMap.ker_eq_bot.mp
    (Submodule.subsingleton_iff_eq_bot.mp hk)
  have hi := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hi
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126588.main) := obstruction
