import OMAStatements.S_mo_95337

-- Problem: Subgroups of M-groups
-- Upstream: formal-conjectures statements/mo-95337.lean:0 (declaration OMA.S_mo_95337.main)
-- Credit: @bdilouya

/- Counterexample of order 57344.

   See E. C. Dade, Math. Z. 133 (1973), 313-317, and the discussion
   on MathOverflow 55103 for the nonmonomial normal subgroup phenomenon.
   Here a single irreducible character must rule out ALL monomial sources.

   A dihedral quotient confines linear inducers to three index-two
   subgroups. The construction uses an extraspecial group, a rotation
   of order seven, a swap, and two different pairings of binary planes.
   For each of the three subgroups one can choose a central character
   so that linear induction is incompatible with its degree sum.
   For the whole group a suitable eigenline always gives induction.
-/

section
namespace Twists
abbrev Bit := ZMod 2
end Twists
end

section
namespace Twists
abbrev Vec := Bit × Bit × Bit
abbrev Sev := ZMod 7

theorem two (i : Bit) : i = 0 ∨ i = 1 := by decide +revert
@[simp] theorem dbl (i : Bit) : i + i = 0 := by decide +revert
@[simp] theorem ng (i : Bit) : -i = i := by decide +revert
@[simp] theorem dblV (x : Vec) : x + x = 0 := by decide +revert
@[simp] theorem ngV (x : Vec) : -x = x := by decide +revert

def dot (x y : Vec) : Bit := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def rot (i : Sev) (x : Vec) : Vec :=
  let (a,b,c) := x
  match i.val with
  | 0 => (a,b,c)
  | 1 => (c,b+c,a+b)
  | 2 => (a+b,a+c,b)
  | 3 => (b,a+b+c,b+c)
  | 4 => (b+c,a,a+c)
  | 5 => (a+c,c,a+b+c)
  | _ => (a+b+c,a+b,a)

@[simp] theorem rot0 (x : Vec) : rot 0 x = x := rfl
@[simp] theorem rotZ (i : Sev) : rot i 0 = 0 := by decide +revert
@[simp] theorem dotZ (x : Vec) : dot x 0 = 0 := by simp [dot]
@[simp] theorem dotZ' (x : Vec) : dot 0 x = 0 := by simp [dot]
theorem dot_symm (x y : Vec) : dot x y = dot y x := by unfold dot; ring
theorem dot_add (x y z : Vec) : dot (x+y) z = dot x z + dot y z := by
  simp [dot]; ring
theorem dot_add' (x y z : Vec) : dot x (y+z) = dot x y + dot x z := by
  simp [dot]; ring
set_option maxHeartbeats 1800000 in
theorem rot_add (i : Sev) (x y : Vec) : rot i (x+y) = rot i x + rot i y := by decide +revert
set_option maxHeartbeats 1800000 in
theorem rot_rot (i j : Sev) (x : Vec) : rot i (rot j x) = rot (i+j) x := by decide +revert
set_option maxHeartbeats 1800000 in
theorem dot_rot (i : Sev) (x y : Vec) : dot (rot i x) (rot (-i) y) = dot x y := by decide +revert
theorem rot_trans (x y : Vec) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ i : Sev, rot i x = y := by decide +revert
theorem dot_sep (x : Vec) (hx : x ≠ 0) : ∃ y, dot x y = 1 := by decide +revert
theorem rot_diff (i : Sev) (hi : i ≠ 0) (x : Vec) : ∃ y, rot i y + y = x := by decide +revert
theorem zero_sev (i : Sev) (hi : i ≠ 0) : ∃ n : ℕ, n • i = 1 := by
  obtain ⟨j,h⟩ : ∃ j : Sev, j*i=1 := by decide +revert
  exact ⟨j.val, by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, h]⟩
end Twists
end

section
namespace Twists
structure Gamma where
  x : Vec
  y : Vec
  k : Sev
  u : Bit
  v : Bit
  t : Bit
  r : Bit
  z : Bit
  a : Bit
  c : Bit
deriving DecidableEq
def gTuple : Gamma ≃ Vec × Vec × Sev × Bit × Bit × Bit × Bit × Bit × Bit × Bit :=
  ⟨fun g => (g.x,g.y,g.k,g.u,g.v,g.t,g.r,g.z,g.a,g.c), fun (x,y,k,u,v,t,r,z,a,c) => ⟨x,y,k,u,v,t,r,z,a,c⟩, fun _ => rfl, fun _ => rfl⟩
instance : Fintype Gamma := Fintype.ofEquiv _ gTuple.symm
namespace Gamma

theorem ext {g h : Gamma} (hx : g.x = h.x) (hy : g.y = h.y) (hk : g.k = h.k) (hu : g.u = h.u) (hv : g.v = h.v) (ht : g.t = h.t) (hr : g.r = h.r) (hz : g.z = h.z) (ha : g.a = h.a) (hc : g.c = h.c) : g=h := by
  cases g; cases h
  simp_all only


def sx (g : Gamma) (x y : Vec) := rot g.k (if g.t = 0 then x else y)
def sy (g : Gamma) (x y : Vec) := rot (-g.k) (if g.t = 0 then y else x)
def sk (g : Gamma) (k : Sev) := if g.t = 0 then k else -k
def prodG (g h : Gamma) : Gamma :=
  ⟨g.x + g.sx h.x h.y,
   g.y + g.sy h.x h.y,
   g.k + g.sk h.k,
   g.u+h.u,
   g.v+h.v,
   g.t+h.t,
   g.r+h.r,
   g.z + h.z + g.t * dot h.x h.y + dot g.y (g.sx h.x h.y) + g.u*h.t + g.v*h.r,
   g.a + h.a + (g.u+g.v)*h.t + g.u*h.r,
   g.c + h.c + g.v*h.u⟩
instance : Mul Gamma := ⟨prodG⟩
instance : One Gamma := ⟨⟨0,0,0,0,0,0,0,0,0,0⟩⟩

@[simp] theorem mx (g h : Gamma) : (g*h).x = g.x + g.sx h.x h.y := rfl
@[simp] theorem ox : (1 : Gamma).x = 0 := rfl
@[simp] theorem my (g h : Gamma) : (g*h).y = g.y + g.sy h.x h.y := rfl
@[simp] theorem oy : (1 : Gamma).y = 0 := rfl
@[simp] theorem mK (g h : Gamma) : (g*h).k = g.k + g.sk h.k := rfl
@[simp] theorem ok : (1 : Gamma).k = 0 := rfl
@[simp] theorem mu (g h : Gamma) : (g*h).u = g.u+h.u := rfl
@[simp] theorem ou : (1 : Gamma).u = 0 := rfl
@[simp] theorem mv (g h : Gamma) : (g*h).v = g.v+h.v := rfl
@[simp] theorem ov : (1 : Gamma).v = 0 := rfl
@[simp] theorem mt (g h : Gamma) : (g*h).t = g.t+h.t := rfl
@[simp] theorem ot : (1 : Gamma).t = 0 := rfl
@[simp] theorem mr (g h : Gamma) : (g*h).r = g.r+h.r := rfl
@[simp] theorem or : (1 : Gamma).r = 0 := rfl
@[simp] theorem mz (g h : Gamma) : (g*h).z = g.z + h.z + g.t * dot h.x h.y + dot g.y (g.sx h.x h.y) + g.u*h.t + g.v*h.r := rfl
@[simp] theorem oz : (1 : Gamma).z = 0 := rfl
@[simp] theorem ma (g h : Gamma) : (g*h).a = g.a + h.a + (g.u+g.v)*h.t + g.u*h.r := rfl
@[simp] theorem oa : (1 : Gamma).a = 0 := rfl
@[simp] theorem mc (g h : Gamma) : (g*h).c = g.c + h.c + g.v*h.u := rfl
@[simp] theorem oc : (1 : Gamma).c = 0 := rfl

theorem mid (g : Gamma) : g*1 = g := by
  apply Gamma.ext <;> simp [sx,sy,sk]
theorem idm (g : Gamma) : 1*g = g := by
  apply Gamma.ext <;> simp [sx,sy,sk]
theorem br (k : Sev) (x y : Vec) : dot (rot (-k) y) (rot k x) = dot y x := by
  rw [dot_symm, dot_rot, dot_symm x]
theorem mas (g h l : Gamma) : g*h*l = g*(h*l) := by
  have two0 : (1:Bit)+1=0 := dbl 1
  apply Gamma.ext
  · rcases two g.t with hg|hg <;> rcases two h.t with hh|hh <;>
      simp [sx,sy,sk,hg,hh,two0,rot_add,rot_rot,add_assoc]
  · rcases two g.t with hg|hg <;> rcases two h.t with hh|hh <;>
      simp [sx,sy,sk,hg,hh,two0,rot_add,rot_rot,add_assoc,add_comm (-(g.k))]
  · rcases two g.t with hg|hg <;> rcases two h.t with hh|hh <;>
      simp [sk,hg,hh,two0,add_assoc,add_comm,add_left_comm]
  · simp [add_assoc]
  · simp [add_assoc]
  · simp [add_assoc]
  · simp [add_assoc]
  · rcases two g.t with hg|hg <;> rcases two h.t with hh|hh <;>
      simp [sx,sy,sk,hg,hh,two0,rot_add,rot_rot,dot_add,dot_add',dot_rot, dot_symm l.y l.x] <;>
      simp only [← rot_rot,br,dot_symm (rot h.k l.x) h.y,dot_symm (rot h.k l.y) h.y] <;> (try ring_nf) <;> (try simp [show (2 : Bit) = 0 from rfl])
  · simp; ring
  · simp; ring
def gi (g : Gamma) : Gamma :=
  ⟨if g.t = 0 then rot (-g.k) g.x else rot g.k g.y,
    if g.t = 0 then rot g.k g.y else rot (-g.k) g.x,
    -(g.sk g.k),g.u,g.v,g.t,g.r,
    g.z + (1 + g.t)*dot g.x g.y + g.u*g.t + g.v*g.r,
    g.a + (g.u+g.v)*g.t + g.u*g.r, g.c + g.v*g.u⟩
instance : Inv Gamma := ⟨gi⟩
theorem mir (g : Gamma) : g*g⁻¹=1 := by
  change g * gi g = 1
  rcases two g.t with ht|ht <;>
    apply Gamma.ext <;>
    simp [gi,sk,sx,sy, ht,rot_rot,br,dot_rot,dot_symm g.y g.x] <;>
    ring_nf <;> simp [show (2 : Bit) = 0 from rfl]
instance : Group Gamma := Group.ofRightAxioms mas mid mir
theorem cardG : Nat.card Gamma = 57344 := by
  rw [Nat.card_congr gTuple]
  simp [Vec,Bit,Sev]
end Gamma
end Twists
end

section
open OMA.S_mo_95337
namespace Twists
open CategoryTheory

variable {G : Type} [Group G]

private theorem mono_eigenline (V : FDRep ℂ G) (I : Subgroup G) (w : V) (hw : w ≠ 0) :
    ∃ (K : Subgroup G) (ψ : K →* ℂˣ), K ≤ I ∧
      (∀ g ∈ I, (∃ c : ℂ, V.ρ g w = c • w) → g ∈ K) ∧
      (∀ k : K, V.ρ k.val w = (ψ k : ℂ) • w) := by
  let K : Subgroup G :=
    { carrier := {g | g ∈ I ∧ ∃ c : ℂ, V.ρ g w = c • w}
      one_mem' := ⟨I.one_mem, 1, by simp⟩
      mul_mem' := by
        rintro g h ⟨hg, c, hc⟩ ⟨hh, d, hd⟩
        exact ⟨I.mul_mem hg hh, d*c, by rw [map_mul, Module.End.mul_apply, hd, map_smul, hc,
          mul_smul]⟩
      inv_mem' := by
        rintro g ⟨hg, c, hc⟩
        have h : w = c • V.ρ g⁻¹ w := by
          rw [← map_smul, ← hc, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
          rfl
        have hn : c ≠ 0 := by
          intro h0
          exact hw (by simpa [h0] using h)
        exact ⟨I.inv_mem hg, c⁻¹, by rw [eq_inv_smul_iff₀ hn, h.symm]⟩ }
  choose f hf using (fun k : K => (show ∃ c : ℂ, V.ρ k.val w = c • w from k.property.2))
  let ψ : K →* ℂ :=
    { toFun := f
      map_one' := by
        apply smul_left_injective ℂ hw
        dsimp only
        rw [← hf]
        simp
      map_mul' := by
        intro a b
        apply smul_left_injective ℂ hw
        dsimp only
        rw [← hf, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hf, map_smul, hf,
          mul_comm, mul_smul] }
  exact ⟨K, ψ.toHomUnits, fun _ h => h.1, fun _ hi he => ⟨hi, he⟩, hf⟩

/-- A normalizing element fixing an eigencharacter can be adjoined while
retaining an eigenvector with that character. -/
theorem extend_eigen (V : FDRep ℂ G) (A I : Subgroup G) (le : A ≤ I)
    (v : V) (hv : v ≠ 0) (θ : A →* ℂˣ)
    (eig : ∀ a : A, V.ρ a.val v = (θ a : ℂ) • v) (x : G) (hx : x ∈ I)
    (norm : ∀ a : A, x⁻¹*a.val*x ∈ A)
    (hinv : ∀ a : A, V.ρ (x⁻¹*a.val*x) v = (θ a : ℂ) • v) :
    ∃ (K : Subgroup G) (w : V) (ψ : K →* ℂˣ), A ≤ K ∧ K ≤ I ∧ x ∈ K ∧ w ≠ 0 ∧
      (∀ k : K, V.ρ k.val w = (ψ k : ℂ) • w) ∧ (∀ a : A, V.ρ a.val w = (θ a : ℂ) • w) := by
  let E : Submodule ℂ V :=
    { carrier := {y | ∀ a : A, V.ρ a.val y = (θ a : ℂ) • y}
      zero_mem' := by intro a; simp
      add_mem' := by intro u y hu hy a; rw [map_add, hu a, hy a, smul_add]
      smul_mem' := by intro c u hu a; rw [map_smul, hu a, smul_comm] }
  have hE : ∀ y ∈ E, V.ρ x y ∈ E := by
    intro y hy a
    let b : A := ⟨x⁻¹*a.val*x, norm a⟩
    have hb : (θ b : ℂ) = (θ a : ℂ) := smul_left_injective ℂ hv ((eig b).symm.trans (hinv a))
    rw [← Module.End.mul_apply, ← map_mul, show a.val*x=x*b.val by dsimp [b]; group,
        map_mul, Module.End.mul_apply, hy b, map_smul, hb]
  let : Nontrivial E := ⟨⟨⟨v, eig⟩, 0, fun e => hv (congr_arg Subtype.val e)⟩⟩
  let T : Module.End ℂ E := (V.ρ x).restrict hE
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hn : w.val ≠ 0 := fun e => hw.2 (Subtype.ext e)
  obtain ⟨K, ψ, hK, hline, he⟩ := mono_eigenline V I w.val hn
  refine ⟨K, w.val, ψ, ?_, hK, hline x hx ⟨c, congr_arg Subtype.val hw.apply_eq_smul⟩, hn,
    he, w.property⟩
  intro a ha
  exact hline _ (le ha) ⟨_, w.property ⟨a,ha⟩⟩

private theorem mono_scalar (V : FDRep ℂ G) [Simple V] (T : Module.End ℂ V)
    (hc : ∀ g : G, T * V.ρ g = V.ρ g * T) : ∃ c : ℂ, c • (1 : Module.End ℂ V) = T := by
  let F : V ⟶ V := ⟨InducedCategory.homMk (ModuleCat.ofHom T), fun g => by
    ext1
    exact hc g⟩
  obtain ⟨c, h⟩ := CategoryTheory.endomorphism_simple_eq_smul_id ℂ F
  exact ⟨c, congr_arg (fun f : V ⟶ V => f.hom.hom.hom) h⟩

variable [Finite G]

private theorem mono_coeff (V : FDRep ℂ G) (K : Subgroup G)
    (v : V) (hv : v ≠ 0) (ψ : K →* ℂˣ) (eig : ∀ a : K, V.ρ a.val v = (ψ a : ℂ) • v)
    (hsep : ∀ x : G, x ∉ K → ∃ a b : K, a.val*x = x*b.val ∧ ψ a ≠ ψ b) :
    ∃ ℓ : V →ₗ[ℂ] ℂ, (∀ k : K, ℓ (V.ρ k.val v) = (ψ k : ℂ)) ∧
      (∀ x : G, x ∉ K → ℓ (V.ρ x v) = 0) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let ℓ : V →ₗ[ℂ] ℂ := (Fintype.card K : ℂ)⁻¹ •
    ∑ a : K, (ψ a⁻¹ : ℂ) • f.comp (V.ρ a.val)
  have hlin (a : K) (y : V) : ℓ (V.ρ a.val y) = (ψ a : ℂ) * ℓ y := by
    simp only [ℓ, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, smul_eq_mul]
    rw [mul_left_comm (ψ a : ℂ), Finset.mul_sum (a := (ψ a : ℂ))]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ ?_
    intro b
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, map_mul, Module.End.mul_apply,
      mul_inv_rev, Units.val_mul]
    rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, one_mul]
  have hℓ : ℓ v = 1 := by
    have hc : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [ℓ, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, smul_eq_mul]
    simp_rw [eig, map_smul, hf, smul_eq_mul, mul_one, ← Units.val_mul, ← map_mul,
      inv_mul_cancel, map_one, Units.val_one]
    simp [hc]
  refine ⟨ℓ, fun k => by rw [hlin, hℓ, mul_one], ?_⟩
  intro x hx
  obtain ⟨a,b,hab,hne⟩ := hsep x hx
  have h : (ψ a : ℂ) * ℓ (V.ρ x v) = (ψ b : ℂ) * ℓ (V.ρ x v) := by
    rw [← hlin, ← Module.End.mul_apply, ← map_mul, hab, map_mul, Module.End.mul_apply, eig,
        map_smul, map_smul, smul_eq_mul]
  by_contra hn
  exact hne (Units.ext (mul_right_cancel₀ hn h))

private theorem mono_induced (V : FDRep ℂ G) [Simple V] (K : Subgroup G)
    (v : V) (hv : v ≠ 0) (ψ : K →* ℂˣ) (eig : ∀ a : K, V.ρ a.val v = (ψ a : ℂ) • v)
    (hsep : ∀ x : G, x ∉ K → ∃ a b : K, a.val*x = x*b.val ∧ ψ a ≠ ψ b) :
    ∀ g : G, inducedClassFun K (fun h => (ψ h : ℂ)) g = V.character g := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨ℓ, hon, hoff⟩ := mono_coeff V K v hv ψ eig hsep
  let P := ℓ.smulRight v
  let S := ∑ x : G, V.ρ x⁻¹ * P * V.ρ x
  have hc : ∀ g : G, S * V.ρ g = V.ρ g * S := by
    intro g
    unfold S
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ ?_
    intro x
    simp only [Equiv.coe_mulRight, mul_inv_rev, map_mul]
    simp only [← mul_assoc, ← map_mul V.ρ g g⁻¹, mul_inv_cancel, map_one, one_mul]
  have hp (x : G) : (V.ρ x⁻¹ * P * V.ρ x) v = if x ∈ K then v else 0 := by
    rw [Module.End.mul_apply, Module.End.mul_apply, show P = ℓ.smulRight v from rfl,
      LinearMap.smulRight_apply]
    split
    · rename_i h
      rw [hon ⟨x,h⟩, ← eig ⟨x,h⟩, ← Module.End.mul_apply]
      simp [← map_mul]
    · rename_i h
      simp [hoff x h]
  have hS : S = (Nat.card K : ℂ) • (1 : Module.End ℂ V) := by
    obtain ⟨c, hc'⟩ := mono_scalar V S hc
    have hSv : S v = (Nat.card K : ℂ) • v := by
      unfold S
      rw [LinearMap.sum_apply, ← Fintype.sum_subtype_add_sum_subtype (fun x : G => x ∈ K)]
      have hn (x : {x : G // x ∉ K}) : x.val ∉ K := x.property
      simp [hp, hn, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
    rw [← hc'] at hSv ⊢
    rw [LinearMap.smul_apply, Module.End.one_apply] at hSv
    rw [smul_left_injective ℂ hv hSv]
  intro g
  have htrace (x : G) :
      LinearMap.trace ℂ V ((V.ρ x⁻¹ * P * V.ρ x) * V.ρ g) =
        if h : x*g*x⁻¹ ∈ K then (ψ ⟨x*g*x⁻¹,h⟩ : ℂ) else 0 := by
    rw [mul_assoc (V.ρ x⁻¹ * P), LinearMap.trace_mul_cycle, ← map_mul, ← map_mul]
    have hs (y : G) : V.ρ y * P = ℓ.smulRight (V.ρ y v) := by
      ext u
      simp [P]
    rw [hs, LinearMap.trace_smulRight]
    split
    · rename_i h; exact hon ⟨_,h⟩
    · rename_i h; exact hoff _ h
  have hcard : (Nat.card K : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold inducedClassFun
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_congr _ _ htrace, ← map_sum, ← Finset.sum_mul,
    show (∑ x : G, V.ρ x⁻¹ * P * V.ρ x) = S from rfl,
    hS, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hcard]
  rfl

omit [Finite G] in
theorem start_eigen (V : FDRep ℂ G) [Simple V] :
    ∃ (v : V) (θ : (⊥ : Subgroup G) →* ℂˣ), v ≠ 0 ∧
      (∀ a : (⊥ : Subgroup G), V.ρ a.val v = (θ a : ℂ) • v) := by
  have he : ∃ v : V, v ≠ 0 := by
    by_contra! h
    apply id_nonzero V
    ext x
    exact h x
  obtain ⟨v,hv⟩ := he
  refine ⟨v, 1, hv, fun a => ?_⟩
  simp [Subgroup.mem_bot.mp a.property]

private theorem mono_max (V : FDRep ℂ G) (A I : Subgroup G) (le : A ≤ I)
    (v : V) (hv : v ≠ 0) (θ : A →* ℂˣ)
    (eig : ∀ a : A, V.ρ a.val v = (θ a : ℂ) • v)
    (hcomm : ∀ x ∈ I, ∀ y ∈ I, x*y*x⁻¹*y⁻¹ ∈ A) :
    ∃ (K : Subgroup G) (w : V) (ψ : K →* ℂˣ) (hAK : A ≤ K), K ≤ I ∧ w ≠ 0 ∧
      (∀ k : K, V.ρ k.val w = (ψ k : ℂ) • w) ∧ (∀ a : A, ψ ⟨a.val, hAK a.property⟩ = θ a) ∧
      (∀ x ∈ I, x ∉ K → ∃ a b : K, a.val*x = x*b.val ∧ ψ a ≠ ψ b) := by
  classical
  let S : Set (Subgroup G) := {K | A ≤ K ∧ K ≤ I ∧ ∃ (w : V) (ψ : K →* ℂˣ), w ≠ 0 ∧
    (∀ k : K, V.ρ k.val w = (ψ k : ℂ) • w) ∧ (∀ a : A, V.ρ a.val w = (θ a : ℂ) • w)}
  have h0 : S.Nonempty := ⟨A, le_rfl, le, v, θ, hv, eig, eig⟩
  obtain ⟨K, ⟨hAK, hKI, w, ψ, hw, he, ha⟩, hmax⟩ := S.toFinite.exists_maximal h0
  have heq (a : A) : ψ ⟨a.val, hAK a.property⟩ = θ a :=
    Units.ext (smul_left_injective ℂ hw ((he ⟨_, hAK a.property⟩).symm.trans (ha a)))
  refine ⟨K, w, ψ, hAK, hKI, hw, he, heq, ?_⟩
  intro x hi hx
  by_contra! hh
  have hn : ∀ k : K, x⁻¹*k.val*x ∈ K := by
    intro k
    have hm := K.mul_mem (hAK (hcomm _ (I.inv_mem hi) _ (hKI k.property))) k.property
    simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one] using hm
  have hp : ∀ k : K, V.ρ (x⁻¹*k.val*x) w = (ψ k : ℂ) • w := by
    intro k
    have eq : ψ k = ψ ⟨_, hn k⟩ := hh k ⟨_, hn k⟩ (by dsimp; group)
    rw [eq]
    exact he ⟨_, hn k⟩
  obtain ⟨L, u, φ, hkl, hli, hxl, hu, hφ, huk⟩ :=
    extend_eigen V K I hKI w hw ψ he x hi hn hp
  have hl : L ∈ S := by
    refine ⟨hAK.trans hkl, hli, u, φ, hu, hφ, fun a => ?_⟩
    rw [← heq a]
    exact huk ⟨_, hAK a.property⟩
  exact hx (hmax hl hkl hxl)

/-- Extend a weight over a larger group when its commutators act trivially
under that weight. -/
theorem grow_eigen (V : FDRep ℂ G) (A I : Subgroup G) (le : A ≤ I)
    (v : V) (hv : v ≠ 0) (θ : A →* ℂˣ) (eig : ∀ a : A, V.ρ a.val v = (θ a : ℂ) • v)
    (hc : ∀ x ∈ I, ∀ y ∈ I, ∃ b : A, x*y = b.val*(y*x) ∧ θ b = 1) :
    ∃ (w : V) (ψ : I →* ℂˣ), w ≠ 0 ∧
      (∀ k : I, V.ρ k.val w = (ψ k : ℂ) • w) ∧ (∀ a : A, ψ ⟨a.val,le a.property⟩ = θ a) := by
  have hcomm : ∀ x ∈ I, ∀ y ∈ I, x*y*x⁻¹*y⁻¹ ∈ A := by
    intro x hx y hy
    obtain ⟨b, hb, _⟩ := hc x hx y hy
    rw [hb, show b.val*(y*x)*x⁻¹*y⁻¹ = b.val by group]
    exact b.property
  obtain ⟨K,w,ψ,hAK,hKI,hw,he,heq,hs⟩ := mono_max V A I le v hv θ eig hcomm
  have hIK : I ≤ K := by
    intro x hx
    by_contra hk
    obtain ⟨a,b,hab,hne⟩ := hs _ hx hk
    obtain ⟨d,hd,hd'⟩ := hc _ hx _ (hKI b.property)
    have he' : a = (⟨d.val, hAK d.property⟩ : K) * b := by
      apply Subtype.ext
      rw [Subgroup.coe_mul]
      exact mul_right_cancel ((hab.trans hd).trans (mul_assoc _ _ _).symm)
    exact hne (by rw [he', map_mul, heq d, hd', one_mul])
  obtain rfl := le_antisymm hKI hIK
  exact ⟨w, ψ, hw, he, heq⟩

/-- A separating inertia subgroup with an abelian quotient yields induction
from a linear character of an intermediate subgroup. -/
theorem mono_of_inertia (V : FDRep ℂ G) [Simple V] (A I : Subgroup G) (le : A ≤ I)
    (v : V) (hv : v ≠ 0) (θ : A →* ℂˣ)
    (eig : ∀ a : A, V.ρ a.val v = (θ a : ℂ) • v)
    (hcomm : ∀ x ∈ I, ∀ y ∈ I, x*y*x⁻¹*y⁻¹ ∈ A)
    (hsep : ∀ x : G, x ∉ I → ∃ a b : A, a.val*x = x*b.val ∧ θ a ≠ θ b) :
    ∃ (K : Subgroup G) (ψ : K →* ℂˣ), ∀ g, inducedClassFun K (fun h => (ψ h : ℂ)) g =
      V.character g := by
  obtain ⟨K,w,ψ,hAK,_,hw,he,heq,hs⟩ := mono_max V A I le v hv θ eig hcomm
  refine ⟨K, ψ, mono_induced V K w hw ψ he ?_⟩
  intro x hx
  by_cases hi : x ∈ I
  · exact hs _ hi hx
  · obtain ⟨a,b,hab,hab'⟩ := hsep x hi
    exact ⟨⟨_, hAK a.property⟩, ⟨_, hAK b.property⟩, hab, by rw [heq a, heq b]; exact hab'⟩
end Twists
end

section
open OMA.S_mo_95337
namespace Twists.Gamma

def slim (b d : Bit) : Subgroup Gamma where
  carrier := {g | g.t = 0 ∧ g.k = 0 ∧ g.y = 0 ∧ g.v = b*g.u ∧ g.r = d*g.u}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨gt,gk,gy,gv,gr⟩ ⟨ht,hk,hy,hv,hr⟩
    simp [sk,sy,gt,gk,gy,gv,gr,ht,hk,hy,hv,hr,mul_add]
  inv_mem' := by
    rintro g ⟨gt,gk,gy,gv,gr⟩
    change (gi g).t = _ ∧ (gi g).k = _ ∧ (gi g).y = _ ∧ (gi g).v = b*(gi g).u ∧
      (gi g).r = d*(gi g).u
    simp [gi,sk,gt,gk,gy,gv,gr]

theorem slim_iff (b d : Bit) (g : Gamma) :
    g ∈ slim b d ↔ g.t = 0 ∧ g.k = 0 ∧ g.y = 0 ∧ g.v = b*g.u ∧ g.r = d*g.u := Iff.rfl

theorem slim_ab {b d : Bit} {g h : Gamma} (hg : g ∈ slim b d) (hh : h ∈ slim b d) :
    g*h = h*g := by
  obtain ⟨gt,gk,gy,gv,gr⟩ := (slim_iff ..).mp hg
  obtain ⟨ht,hk,hy,hv,hr⟩ := (slim_iff ..).mp hh
  apply Gamma.ext <;> simp [sx,sk,sy,gt,gk,gy,gv,gr,ht,hk,hy,hv,hr,add_comm] <;> ring

def baseX : Subgroup Gamma where
  carrier := {g | g ∈ slim 0 0 ∧ g.u = 0}
  one_mem' := ⟨(slim 0 0).one_mem, rfl⟩
  mul_mem' := by
    rintro g h ⟨gm,gu⟩ ⟨hm,hu⟩
    exact ⟨(slim 0 0).mul_mem gm hm, by simp [gu,hu]⟩
  inv_mem' := by
    rintro g ⟨gm,gu⟩
    exact ⟨(slim 0 0).inv_mem gm,gu⟩

theorem base_le (b d : Bit) : baseX ≤ slim b d := by
  intro g hg
  obtain ⟨gm,gu⟩ := (show g ∈ slim 0 0 ∧ g.u=0 from hg)
  simpa [slim_iff,gu] using gm

def eps3 (i j k : Bit) : Gamma := ⟨0,0,0,0,0,0,0,i,j,k⟩
def cen3 (i j k : Bit) : baseX :=
  ⟨eps3 i j k, ⟨by simp [slim_iff,eps3],rfl⟩⟩

theorem cen_add (i j k i' j' k' : Bit) :
    cen3 (i+i') (j+j') (k+k') = cen3 i j k * cen3 i' j' k' := by
  apply Subtype.ext
  change _ = eps3 i j k * eps3 i' j' k'
  apply Gamma.ext <;> simp [cen3,eps3,sk,sy,sx]

theorem cen_zero : cen3 0 0 0 = 1 := rfl
theorem cen_alt (θ : baseX →* ℂˣ) (i j k : Bit) :
    θ (cen3 i j k) = 1 ∨ θ (cen3 i j k) = -1 := by
  have hh : θ (cen3 i j k) * θ (cen3 i j k) = 1 := by
    rw [← map_mul, ← cen_add, dbl, dbl, dbl, cen_zero,map_one]
  have hh' : (θ (cen3 i j k) : ℂ) * (θ (cen3 i j k) : ℂ) = 1 := by exact congrArg Units.val hh
  rcases mul_self_eq_one_iff.mp hh' with hm|hm
  · exact Or.inl (Units.ext hm)
  · exact Or.inr (Units.ext hm)


theorem profile (θ : baseX →* ℂˣ) (hn : θ (cen3 1 0 0) ≠ 1) :
    ∃ b d : Bit, ∀ i j k : Bit, i + b*j + d*k = 1 → θ (cen3 i j k) ≠ 1 := by
  have neg := (cen_alt θ 1 0 0).resolve_left hn
  obtain ⟨b,hb⟩ : ∃ b : Bit, ∀ j : Bit, θ (cen3 0 j 0) = θ (cen3 (b*j) 0 0) := by
    rcases cen_alt θ 0 1 0 with ha|ha
    · exact ⟨0, by intro j; rcases two j with rfl|rfl <;> simp [ha, cen_zero]⟩
    · exact ⟨1, by intro j; rcases two j with rfl|rfl <;> simp [ha, neg]⟩
  obtain ⟨d,hd⟩ : ∃ d : Bit, ∀ k : Bit, θ (cen3 0 0 k) = θ (cen3 (d*k) 0 0) := by
    rcases cen_alt θ 0 0 1 with ha|ha
    · exact ⟨0, by intro k; rcases two k with rfl|rfl <;> simp [ha, cen_zero]⟩
    · exact ⟨1, by intro k; rcases two k with rfl|rfl <;> simp [ha, neg]⟩
  refine ⟨b,d,fun i j k he => ?_⟩
  have split : cen3 i j k = cen3 i 0 0 * cen3 0 j 0 * cen3 0 0 k := by
    simp [← cen_add]
  rw [split, map_mul, map_mul, hb, hd, ← map_mul, ← map_mul, ← cen_add, ← cen_add, he, zero_add, zero_add]
  exact hn

theorem slip (u v r b d : Bit) :
    (1 + b*r + v*d) + b*((1+b)+r+u*d) + d*(b*u+v) = 1 := by decide +revert

def pole (b d : Bit) : Gamma := ⟨0,0,0,1,b,0,d,0,0,0⟩

theorem slip_eq (g : Gamma) (ht : g.t = 1) (b d : Bit) :
    (eps3 (1+b*g.r+g.v*d) ((1+b)+g.r+g.u*d) (b*g.u+g.v) * pole b d) * g =
      g * pole b d := by
  apply Gamma.ext <;> simp [eps3,pole,sk,sx,sy,ht,add_comm] <;>
    ring_nf <;> simp [show (2:Bit) = 0 from rfl]

end Twists.Gamma
end

section
open OMA.S_mo_95337
namespace Twists.Gamma

section
variable {G : Type} [Group G]

/-- Stabilizer of a linear character of a normal subgroup. -/
def iStab (N : Subgroup G) (hn : ∀ g : G, ∀ n : N, g*n.val*g⁻¹ ∈ N)
    (θ : N →* ℂˣ) : Subgroup G where
  carrier := {g | ∀ a b : N, a.val*g = g*b.val → θ a = θ b}
  one_mem' := by
    intro a b h
    exact congr_arg θ (Subtype.ext (by simpa using h))
  mul_mem' := by
    intro x y hx hy a b h
    let c : N := ⟨y*b.val*y⁻¹, hn y b⟩
    have eq : c.val*y = y*b.val := by dsimp [c]; group
    apply (hx a c _).trans (hy c b eq)
    exact mul_right_cancel (show a.val*x*y = x*c.val*y by
      rw [mul_assoc, h, mul_assoc, mul_assoc, eq])
  inv_mem' := by
    intro x hx a b h
    have h' := congr_arg (fun u => x*u*x) h
    exact (hx b a (by simpa only [mul_assoc, inv_mul_cancel, mul_inv_cancel_left, mul_one]
      using h'.symm)).symm

theorem iStab_le (N : Subgroup G) (hn : ∀ g : G, ∀ n : N, g*n.val*g⁻¹ ∈ N)
    (θ : N →* ℂˣ) : N ≤ iStab N hn θ := by
  intro x hx a b h
  let s : N := ⟨x,hx⟩
  have h' : a*s = s*b := Subtype.ext h
  have he := congr_arg θ h'
  rw [map_mul, map_mul, mul_comm (θ s)] at he
  exact mul_right_cancel he

theorem iStab_sep (N : Subgroup G) (hn : ∀ g : G, ∀ n : N, g*n.val*g⁻¹ ∈ N)
    (θ : N →* ℂˣ) : ∀ x : G, x ∉ iStab N hn θ →
      ∃ a b : N, a.val*x = x*b.val ∧ θ a ≠ θ b := by
  intro x hx
  change ¬ (∀ a b : N, a.val*x = x*b.val → θ a = θ b) at hx
  push Not at hx
  exact hx

private theorem iBridge [Finite G] (V : FDRep ℂ G) [CategoryTheory.Simple V]
    (N : Subgroup G) (hn : ∀ g : G, ∀ n : N, g*n.val*g⁻¹ ∈ N)
    (hcy : ∀ x y : G, x*y*x⁻¹*y⁻¹ ∉ N →
      ∀ K : Subgroup G, N ≤ K → x*y*x⁻¹*y⁻¹ ∈ K → ∀ p q : G, p*q*p⁻¹*q⁻¹ ∈ K)
    (w : V) (hw : w ≠ 0) (θ : N →* ℂˣ)
    (eig : ∀ a : N, V.ρ a.val w = (θ a : ℂ) • w) :
    ∃ (K : Subgroup G) (ψ : K →* ℂˣ), ∀ g, inducedClassFun K (fun h => (ψ h : ℂ)) g =
      V.character g := by
  let I := iStab N hn θ
  have le := iStab_le N hn θ
  by_cases hc : ∀ x ∈ I, ∀ y ∈ I, x*y*x⁻¹*y⁻¹ ∈ N
  · exact mono_of_inertia V N I le w hw θ eig hc (iStab_sep N hn θ)
  push Not at hc
  obtain ⟨x,hx,y,hy,hxy⟩ := hc
  let u := x*y*x⁻¹*y⁻¹
  have hu : u ∈ I := I.mul_mem (I.mul_mem (I.mul_mem hx hy) (I.inv_mem hx)) (I.inv_mem hy)
  have hp : ∀ a : N, V.ρ (u⁻¹*a.val*u) w = (θ a : ℂ) • w := by
    intro a
    let b : N := ⟨u⁻¹*a.val*u, by simpa only [inv_inv] using hn (u⁻¹) a⟩
    have hab : θ a = θ b := hu a b (by dsimp [b]; group)
    rw [hab]
    exact eig b
  obtain ⟨K,v,ψ,hk,_,hu',hv,he,_⟩ :=
    extend_eigen V N ⊤ le_top w hw θ eig u (Subgroup.mem_top _)
      (fun a => by simpa only [inv_inv] using hn (u⁻¹) a) hp
  exact mono_of_inertia V K ⊤ le_top v hv ψ he
    (fun p _ q _ => hcy _ _ hxy K hk hu' p q) (fun _ h => (h (Subgroup.mem_top _)).elim)
end

private theorem iInv (g : Gamma) : g⁻¹ = gi g := rfl

private def iZero (g : Gamma) := g.u = 0 ∧ g.v = 0 ∧ g.t = 0 ∧ g.r = 0

private def iN : Subgroup Gamma where
  carrier := {g | g.k = 0 ∧ iZero g}
  one_mem' := by simp [iZero]
  mul_mem' := by
    rintro x y ⟨hx,hu,hv,ht,hr⟩ ⟨hy,hu',hv',ht',hr'⟩
    simp [iZero, sk, hx, hy, hu,hu',hv,hv',ht,ht',hr,hr']
  inv_mem' := by
    rintro x ⟨hx,hu,hv,ht,hr⟩
    simp [iInv, gi, sk, iZero, hx, hu,hv,ht,hr]

private def iZ : Subgroup Gamma where
  carrier := {g | g ∈ iN ∧ g.x = 0 ∧ g.y = 0 ∧ g.a = 0 ∧ g.c = 0}
  one_mem' := ⟨iN.one_mem, rfl, rfl, rfl, rfl⟩
  mul_mem' := by
    rintro x y ⟨hx,hxx,hxy,hxa,hxc⟩ ⟨hy,hyx,hyy,hya,hyc⟩
    refine ⟨iN.mul_mem hx hy, ?_⟩
    obtain ⟨_,hu,hv,_,_⟩ := hx
    simp [sx,sy,hxx,hxy,hxa,hxc,hyx,hyy,hya,hyc,hu,hv]
  inv_mem' := by
    rintro x ⟨hx,hxx,hxy,hxa,hxc⟩
    refine ⟨iN.inv_mem hx, ?_⟩
    obtain ⟨_,hu,hv,_,_⟩ := hx
    simp [iInv,gi,hxx,hxy,hxa,hxc,hu,hv]

private theorem iNorm (g : Gamma) (n : iN) : g*n.val*g⁻¹ ∈ iN := by
  obtain ⟨hk,hu,hv,ht,hr⟩ := n.property
  change (g*n.val*g⁻¹).k = 0 ∧ iZero (g*n.val*g⁻¹)
  by_cases hh : g.t = 0 <;> simp [iInv,gi,sk,iZero,hk,hu,hv,ht,hr,hh]

private theorem iSmall (x y : Gamma) (hx : x ∈ iN) (hy : y ∈ iN) : x*y*x⁻¹*y⁻¹ ∈ iZ := by
  refine ⟨iN.mul_mem (iNorm x ⟨y, hy⟩) (iN.inv_mem hy), ?_⟩
  obtain ⟨hk,hu,hv,ht,hr⟩ := hx
  obtain ⟨hk',hu',hv',ht',hr'⟩ := hy
  simp [iInv,gi,sx,sy,sk,hk,hu,hv,ht,hr,hk',hu',hv',ht',hr',add_comm,add_left_comm]

private theorem iComm (x y : Gamma) : iZero (x*y*x⁻¹*y⁻¹) := by
  simp [iZero, iInv, gi,add_comm,add_left_comm]

private theorem iPow (x : Gamma) (hx : iZero x) (n : ℕ) :
    (x^n).k = n • x.k ∧ iZero (x^n) := by
  obtain ⟨hu,hv,ht,hr⟩ := hx
  induction n with
  | zero => simp [iZero]
  | succ n ih =>
    obtain ⟨hk,hu',hv',ht',hr'⟩ := ih
    simp [iZero,pow_succ,sk,hk,hu,hv,ht,hr,hu',hv',ht',hr',add_mul]

private theorem iCyclic (x y : Gamma) (hh : x*y*x⁻¹*y⁻¹ ∉ iN)
    (K : Subgroup Gamma) (hn : iN ≤ K) (hk : x*y*x⁻¹*y⁻¹ ∈ K) (p q : Gamma) :
    p*q*p⁻¹*q⁻¹ ∈ K := by
  let s := x*y*x⁻¹*y⁻¹
  let b := p*q*p⁻¹*q⁻¹
  have hne : s.k ≠ 0 := fun h => hh ⟨h,iComm x y⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let n := (b.k/s.k).val
  have heq : n • s.k = b.k := by
    dsimp [n]
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hne]
  obtain ⟨h,hu,hv,ht,hr⟩ := iPow s (iComm x y) n
  obtain ⟨hbu,hbv,hbt,hbr⟩ : iZero b := iComm p q
  have hi : (s^n)⁻¹*b ∈ iN := by
    change ((s^n)⁻¹*b).k = 0 ∧ iZero ((s^n)⁻¹*b)
    simp [iInv,gi,sk,iZero,h,heq,hu,hv,ht,hr,hbu,hbv,hbt,hbr]
  have hk' : s^n ∈ K := K.pow_mem hk n
  have hb := K.mul_mem hk' (hn hi)
  rw [mul_inv_cancel_left] at hb
  exact hb

theorem inactive (V : FDRep ℂ Gamma) [CategoryTheory.Simple V] (w : V) (hw : w ≠ 0)
    (hz : V.ρ (⟨0,0,0,0,0,0,0,1,0,0⟩ : Gamma) w = w) :
    ∃ (K : Subgroup Gamma) (ψ : K →* ℂˣ), ∀ g, inducedClassFun K (fun h => (ψ h : ℂ)) g =
      V.character g := by
  have he : ∀ d : iZ, V.ρ d.val w = ((1 : iZ →* ℂˣ) d : ℂ) • w := by
    intro d
    obtain ⟨⟨hk,hu,hv,ht,hr⟩,hx,hy,ha,hc⟩ := d.property
    rcases two d.val.z with h|h
    · have hd : d.val = 1 := Gamma.ext hx hy hk hu hv ht hr h ha hc
      simp [hd]
    · have hd : d.val = ⟨0,0,0,0,0,0,0,1,0,0⟩ := Gamma.ext hx hy hk hu hv ht hr h ha hc
      simpa only [hd, MonoidHom.one_apply, Units.val_one, one_smul] using hz
  have hle : iZ ≤ iN := fun _ h => h.1
  obtain ⟨u,ψ,hu,hu',_⟩ := grow_eigen V iZ iN hle w hw 1 he (by
    intro x hx y hy
    exact ⟨⟨_, iSmall x y hx hy⟩, by dsimp; group, rfl⟩)
  exact iBridge V iN iNorm iCyclic u hu ψ hu'

end Twists.Gamma
end

section
open OMA.S_mo_95337
namespace Twists.Gamma

variable {b d : Bit}
def agrees (θ : slim b d →* ℂˣ) (g : Gamma) : Prop :=
  ∀ a e : slim b d, a.val*g = g*e.val → θ a = θ e

theorem agree_zero (θ : slim b d →* ℂˣ)
    (hs : ∀ i j k : Bit, i + b*j + d*k = 1 →
      θ ⟨eps3 i j k,base_le b d (cen3 i j k).property⟩ ≠ 1)
    (g : Gamma) (hg : agrees θ g) : g.t = 0 := by
  rcases two g.t with ht|ht
  · exact ht
  let p : slim b d := ⟨pole b d,by simp [slim_iff,pole]⟩
  let a : slim b d := ⟨eps3 (1+b*g.r+g.v*d) ((1+b)+g.r+g.u*d) (b*g.u+g.v),
    by simp [slim_iff,eps3]⟩
  have he := hg (a*p) p (slip_eq g ht b d)
  rw [map_mul] at he
  exact False.elim (hs _ _ _ (slip g.u g.v g.r b d)
    (mul_right_cancel (he.trans (one_mul _).symm)))

theorem sl_norm (g : Gamma) (gt : g.t = 0) (w : slim b d) :
    g*w.val*g⁻¹ ∈ slim b d := by
  obtain ⟨wt,wk,wy,wv,wr⟩ := (slim_iff ..).mp w.property
  change g*w.val*gi g ∈ slim b d
  simp [slim_iff,gi,sy,sk,gt,wt,wk,wy,wv,wr,rot_rot,add_comm,add_left_comm]
  simp [← add_assoc]

def slI (θ : slim b d →* ℂˣ)
    (hz : ∀ g : Gamma, agrees θ g → g.t = 0) : Subgroup Gamma where
  carrier := {g | agrees θ g}
  one_mem' := by
    intro a e h
    exact congrArg θ (Subtype.ext (by simpa using h))
  mul_mem' := by
    intro x y hx hy a e h
    let w : slim b d := ⟨y*e.val*y⁻¹,sl_norm y (hz y hy) e⟩
    have eq : w.val*y = y*e.val := by dsimp [w]; group
    apply (hx a w _).trans (hy w e eq)
    exact mul_right_cancel (show a.val*x*y = x*w.val*y by
      rw [mul_assoc, h, mul_assoc, mul_assoc, eq])
  inv_mem' := by
    intro x hx a e h
    have h' := congr_arg (fun u => x*u*x) h
    exact (hx e a (by simpa only [mul_assoc, inv_mul_cancel, mul_inv_cancel_left, mul_one]
      using h'.symm)).symm

def xx (w : Vec) : Gamma := ⟨w,0,0,0,0,0,0,0,0,0⟩
theorem ag_y (θ : slim b d →* ℂˣ)
    (hn : θ ⟨eps3 1 0 0,base_le b d (cen3 1 0 0).property⟩ ≠ 1)
    (g : Gamma) (gt : g.t = 0) (gk : g.k = 0) (hg : agrees θ g) : g.y = 0 := by
  by_contra h
  obtain ⟨w,hw⟩ := dot_sep _ h
  let e : slim b d := ⟨xx w,by simp [slim_iff,xx]⟩
  let z : slim b d := ⟨eps3 1 0 0, base_le b d (cen3 1 0 0).property⟩
  have h' : (z*e).val*g = g*e.val := by
    change eps3 1 0 0 * xx w * g = g * xx w
    apply Gamma.ext <;> simp [eps3,xx,sx,sy,sk,gt,gk,hw,add_comm]
  have hv := hg (z*e) e h'
  rw [map_mul] at hv
  exact hn (mul_right_cancel (hv.trans (one_mul _).symm))

theorem active (V : FDRep ℂ Gamma) [CategoryTheory.Simple V]
    (w : V) (hw : w ≠ 0) (χ : baseX →* ℂˣ)
    (eig : ∀ a : baseX, V.ρ a.val w = (χ a : ℂ) • w)
    (hn : χ (cen3 1 0 0) ≠ 1) :
    ∃ (K : Subgroup Gamma) (ψ : K →* ℂˣ), ∀ g, inducedClassFun K (fun h => (ψ h : ℂ)) g =
      V.character g := by
  obtain ⟨b,d,hbd⟩ := profile χ hn
  obtain ⟨v,θ,hv,he,hee⟩ := grow_eigen V baseX (slim b d) (base_le b d) w hw χ eig
    (fun _ hx _ hy => ⟨1, by rw [slim_ab hx hy]; simp, map_one χ⟩)
  have hs : ∀ i j k : Bit, i+b*j+d*k = 1 →
      θ ⟨eps3 i j k,base_le b d (cen3 i j k).property⟩ ≠ 1 :=
    fun i j k heq => (hee (cen3 i j k)).trans_ne (hbd i j k heq)
  have hz := agree_zero θ hs
  let I := slI θ hz
  have hi : slim b d ≤ I := by
    intro x hx a e h
    exact congrArg θ (Subtype.ext (mul_right_cancel (h.trans (slim_ab hx e.property))))
  refine mono_of_inertia V _ I hi v hv θ he ?_ ?_
  · intro x hx y hy
    have xt := hz x hx
    have yt := hz y hy
    let m := x*y*x⁻¹*y⁻¹
    have hm : m ∈ I := I.mul_mem (I.mul_mem (I.mul_mem hx hy) (I.inv_mem hx)) (I.inv_mem hy)
    have mt := hz m hm
    have me : m*(y*x) = x*y := by dsimp [m]; group
    have mk0 : m.k = 0 := by
      have eq := congrArg Gamma.k me
      simpa [sk,xt,yt,mt,add_comm y.k x.k] using eq
    have my0 := ag_y θ (hs 1 0 0 (by simp)) m mt mk0 hm
    have mu0 : m.u = 0 := by simpa [add_comm y.u x.u] using congrArg Gamma.u me
    have mv0 : m.v = 0 := by simpa [add_comm y.v x.v] using congrArg Gamma.v me
    have mr0 : m.r = 0 := by simpa [add_comm y.r x.r] using congrArg Gamma.r me
    exact (slim_iff _ _ m).mpr ⟨mt,mk0,my0,by simp [mv0,mu0],by simp [mr0,mu0]⟩
  · intro x hx
    change ¬ (∀ a e : slim b d, a.val*x = x*e.val → θ a = θ e) at hx
    push Not at hx
    exact hx
theorem isM : IsMGroup Gamma := by
  intro V hV
  obtain ⟨v,φ,hv,he⟩ := start_eigen V
  obtain ⟨w,χ,hw,eig,_⟩ := grow_eigen V ⊥ baseX bot_le v hv φ he
    (fun _ hx _ hy => ⟨1,by rw [slim_ab (base_le 0 0 hx) (base_le 0 0 hy)]; simp,map_one φ⟩)
  by_cases hn : χ (cen3 1 0 0) = 1
  · apply inactive V w hw
    have hfix := eig (cen3 1 0 0)
    rw [hn, Units.val_one, one_smul] at hfix
    exact hfix
  · exact active V w hw χ eig hn

end Twists.Gamma
end

section
open OMA.S_mo_95337
namespace Twists

noncomputable section
private theorem dih_cases (a : Bit) : a = 0 ∨ a = 1 := by
  revert a
  decide

private def dihSign (a : Bit) : ℂ := if a = 0 then 1 else -1

private theorem dih_sign_add (a b : Bit) : dihSign (a + b) = dihSign a * dihSign b := by
  rcases dih_cases a with rfl | rfl <;> rcases dih_cases b with rfl | rfl <;>
    simp [dihSign, CharTwo.add_self_eq_zero]

variable {G : Type} [Group G] (x y c : G → Bit)
  (mx : ∀ g h, x (g*h) = x g + x h)
  (my : ∀ g h, y (g*h) = y g + y h)
  (mc : ∀ g h, c (g*h) = c g + c h + y g * x h)

private theorem dih_at_one (z : G → Bit) (hz : ∀ g h, z (g*h) = z g + z h) :
    z 1 = 0 := by
  simpa only [mul_one, CharTwo.add_self_eq_zero] using hz 1 1

private theorem dih_at_inv (z : G → Bit) (hz : ∀ g h, z (g*h) = z g + z h) (g : G) :
    z g⁻¹ = z g := by
  apply add_left_cancel (a := z g)
  rw [← hz, mul_inv_cancel, dih_at_one z hz, CharTwo.add_self_eq_zero]

include mx mc in
private theorem dih_c_one : c 1 = 0 := by
  simpa only [mul_one, CharTwo.add_self_eq_zero, dih_at_one x mx, mul_zero, add_zero] using mc 1 1

/-- Signed translation in two coordinates. -/
private def dihAction (a b k : Bit) : (Bit → ℂ) →ₗ[ℂ] (Bit → ℂ) where
  toFun f j := dihSign (k + a*j) * f (j + b)
  map_add' f f' := by ext j; simp [mul_add]
  map_smul' r f := by ext j; simp [mul_left_comm]

private theorem dih_act (a b k : Bit) (f : Bit → ℂ) (j : Bit) :
    dihAction a b k f j = dihSign (k + a*j) * f (j + b) := rfl

private theorem dih_trace (a b k : Bit) :
    LinearMap.trace ℂ _ (dihAction a b k) =
      if a = 0 ∧ b = 0 then 2 * dihSign k else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Bit), Matrix.trace]
  have hu : (Finset.univ : Finset Bit) = {0, 1} := by decide
  rw [hu]
  rcases dih_cases a with rfl | rfl <;>
    rcases dih_cases b with rfl | rfl <;>
    rcases dih_cases k with rfl | rfl <;>
    simp [Matrix.diag_apply, dih_act, CharTwo.add_self_eq_zero, dihSign]

include mx my mc in
private def dihRep : Representation ℂ G (Bit → ℂ) where
  toFun g := dihAction (x g) (y g) (c g)
  map_one' := by
    ext f j
    rw [dih_at_one x mx, dih_at_one y my, dih_c_one x y c mx mc]
    simp [dih_act, dihSign]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext j
    simp only [Module.End.mul_apply, dih_act, mx, my, mc, ← mul_assoc, ← dih_sign_add]
    rw [show c g + c h + y g * x h + (x g + x h) * j =
      c g + x g * j + (c h + x h * (j + y g)) by ring, add_assoc j (y g) (y h)]

include mx my mc in
private theorem dih_character (g : G) :
    (FDRep.of (dihRep x y c mx my mc)).character g =
      if x g = 0 ∧ y g = 0 then 2 * dihSign (c g) else 0 := by
  exact dih_trace (x g) (y g) (c g)

private theorem dih_zero_sum [Fintype G] (z : G → Bit)
    (hz : ∀ g h, z (g*h) = z g + z h) (a : G) (ha : z a = 1) :
    ∑ g, dihSign (z g) = 0 := by
  have h := Equiv.sum_comp (Equiv.mulLeft a) (fun g => dihSign (z g))
  change ∑ g, dihSign (z (a * g)) = ∑ g, dihSign (z g) at h
  simp only [hz, ha, dih_sign_add, ← Finset.mul_sum] at h
  rw [show dihSign 1 = -1 by simp [dihSign]] at h
  linear_combination (-1 / 2 : ℂ) * h

include mx my mc in
private theorem dih_char_product (g : G) :
    (FDRep.of (dihRep x y c mx my mc)).character g *
      (FDRep.of (dihRep x y c mx my mc)).character g⁻¹ =
      1 + dihSign (x g) + dihSign (y g) + dihSign (x g + y g) := by
  rw [dih_character, dih_character, dih_at_inv x mx, dih_at_inv y my, dih_sign_add]
  by_cases hx : x g = 0
  · by_cases hy : y g = 0
    · have hc : c g⁻¹ = c g := by
        apply add_left_cancel (a := c g)
        simpa [dih_c_one x y c mx mc, hy, CharTwo.add_self_eq_zero] using (mc g g⁻¹).symm
      rw [hc]
      rcases dih_cases (c g) with h0 | h1 <;> simp [dihSign, *] <;> ring
    · simp [dihSign, hx, hy]
  · by_cases hy : y g = 0 <;> simp [dihSign, hx, hy]

include mx my mc in
private theorem dih_simple [Fintype G] (surj : ∀ i j, ∃ g, x g = i ∧ y g = j) :
    CategoryTheory.Simple (FDRep.of (dihRep x y c mx my mc)) := by
  obtain ⟨a,hax,hay⟩ := surj 1 0
  obtain ⟨b,_,hby⟩ := surj 0 1
  have mxy : ∀ g h, x (g*h) + y (g*h) = (x g + y g) + (x h + y h) := by
    intros
    rw [mx, my]
    ac_rfl
  rw [FDRep.simple_iff_char_is_norm_one]
  simp only [dih_char_product, Finset.sum_add_distrib]
  rw [dih_zero_sum x mx a hax, dih_zero_sum y my b hby,
    dih_zero_sum (fun g => x g + y g) mxy a (by simp [hax, hay])]
  simp

private theorem dih_index [Fintype G] (H : Subgroup G) (θ : H →* ℂˣ)
    (ha : inducedClassFun H (fun h => (θ h : ℂ)) 1 = 2) : H.index = 2 := by
  have hn : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hb : (Nat.card H : ℂ)⁻¹ * Nat.card G = 2 := by
    have h1 (p : (1 : G) ∈ H) : θ ⟨1, p⟩ = 1 := map_one θ
    simpa [inducedClassFun, finsum_eq_sum_of_fintype, h1] using ha
  rw [← H.card_mul_index, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul] at hb
  exact_mod_cast hb

private theorem dih_ker [Fintype G] (H : Subgroup G) (θ : H →* ℂˣ)
    (hi : H.index = 2) (g : G)
    (ne : inducedClassFun H (fun h => (θ h : ℂ)) g ≠ 0) : g ∈ H := by
  classical
  by_contra hg
  have hn (z : G) : z * g * z⁻¹ ∉ H := by
    simp only [Subgroup.mul_mem_iff_of_index_two hi, H.inv_mem_iff, hg]
    tauto
  apply ne
  simp [inducedClassFun, hn]

include mx my in
private theorem dih_kernel_plane (surj : ∀ i j, ∃ g, x g = i ∧ y g = j)
    (H : Subgroup G) (hi : H.index = 2)
    (ker : ∀ g : G, x g = 0 → y g = 0 → g ∈ H) :
    ∃ i j : Bit, (i ≠ 0 ∨ j ≠ 0) ∧ ∀ g : G, g ∈ H ↔ i*x g + j*y g = 0 := by
  classical
  obtain ⟨a,hax,hay⟩ := surj 1 0
  obtain ⟨b,hbx,hby⟩ := surj 0 1
  let z : G → Bit := fun g => if g ∈ H then 0 else 1
  have z0 (g : G) : g ∈ H ↔ z g = 0 := by simp [z]
  have zm (g h : G) : z (g*h) = z g + z h := by
    by_cases hg : g ∈ H <;> by_cases hh : h ∈ H <;>
      simp [z, Subgroup.mul_mem_iff_of_index_two hi, hg, hh, CharTwo.add_self_eq_zero]
  have eq (g h : G) (hx : x g = x h) (hy : y g = y h) : z g = z h := by
    apply add_right_cancel (b := z h)
    rw [← zm, CharTwo.add_self_eq_zero, ← z0]
    apply ker <;> simp [mx, my, hx, hy, CharTwo.add_self_eq_zero]
  have coord (g : G) : z g = z a*x g + z b*y g := by
    rcases dih_cases (x g) with hx | hx <;> rcases dih_cases (y g) with hy | hy
    · rw [hx, hy, mul_zero, mul_zero, zero_add, ← z0]
      exact ker g hx hy
    · simpa only [hx, hy, mul_zero, mul_one, zero_add] using
        eq g b (hx.trans hbx.symm) (hy.trans hby.symm)
    · simpa only [hx, hy, mul_zero, mul_one, add_zero] using
        eq g a (hx.trans hax.symm) (hy.trans hay.symm)
    · have e := eq g (a*b) (by simp [mx, hax, hbx, hx]) (by simp [my, hay, hby, hy])
      rw [e, zm, hx, hy, mul_one, mul_one]
  refine ⟨z a, z b, ?_, fun g => by rw [z0, coord g]⟩
  by_contra! ht
  have hall : H = ⊤ := by
    apply top_unique
    intro g _
    rw [z0, coord g, ht.1, ht.2, zero_mul, zero_mul, zero_add]
  have := Subgroup.index_eq_one.mpr hall
  omega

/-- A two-dimensional irreducible representation which vanishes off the common
kernel forces any linear induction source to be one of the three hyperplanes. -/
theorem dihedral_bad {G : Type} [Group G] [Finite G] (x y c : G → Bit)
    (mx : ∀ g h, x (g*h) = x g + x h)
    (my : ∀ g h, y (g*h) = y g + y h)
    (mc : ∀ g h, c (g*h) = c g + c h + y g * x h)
    (surj : ∀ i j, ∃ g, x g = i ∧ y g = j)
    (bad : ∀ H : Subgroup G, (∃ i j : Bit, (i ≠ 0 ∨ j ≠ 0) ∧
      ∀ g : G, g ∈ H ↔ i*x g + j*y g = 0) → ¬ IsMGroup H) :
    ¬ (∀ V : FDRep ℂ G, CategoryTheory.Simple V →
      ∃ H : Subgroup G, IsMGroup H ∧ ∃ θ : H →* ℂˣ, ∀ g,
        inducedClassFun H (fun h => (θ h : ℂ)) g = V.character g) := by
  classical
  let _ := Fintype.ofFinite G
  intro pos
  obtain ⟨H, hM, θ, eq⟩ := pos _ (dih_simple x y c mx my mc surj)
  have hi : H.index = 2 := by
    apply dih_index H θ
    rw [eq, dih_character, dih_at_one x mx, dih_at_one y my, dih_c_one x y c mx mc]
    simp [dihSign]
  apply bad H _ hM
  apply dih_kernel_plane x y mx my surj H hi
  intro g hx hy
  apply dih_ker H θ hi g
  rw [eq, dih_character, hx, hy]
  rcases dih_cases (c g) with h | h <;> simp [dihSign, h]

end
end Twists
end

section
open OMA.S_mo_95337
namespace Twists
open CategoryTheory
open scoped MonoidAlgebra
noncomputable section
variable {H : Type} [Group H] [Fintype H]

private theorem slice_reg [DecidableEq H] (g : H) :
    LinearMap.trace ℂ ℂ[H] (Representation.ofModule' (G := H) (k := ℂ) ℂ[H] g) =
      if g = 1 then (Nat.card H : ℂ) else 0 := by
  classical
  let b : Module.Basis H ℂ ℂ[H] :=
    Finsupp.basisSingleOne.map (MonoidAlgebra.coeffLinearEquiv ℂ).symm
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have h (x : H) :
      b.repr ((Representation.ofModule' (G := H) (k := ℂ) ℂ[H] g) (b x)) x =
        if g = 1 then (1 : ℂ) else 0 := by
    change (MonoidAlgebra.single g 1 * MonoidAlgebra.single x (1 : ℂ)).coeff x = _
    rw [MonoidAlgebra.single_mul_single]
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, h]
  split <;> simp_all [Nat.card_eq_fintype_card]

private theorem slice_simple (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V)
    [ρ.IsIrreducible] : Simple (FDRep.of ρ) := by
  let := invertibleOfNonzero (NeZero.ne (Nat.card H : ℂ))
  have hh := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one] at hh
  rw [FDRep.simple_iff_char_is_norm_one]
  exact ((inv_mul_eq_one₀ (NeZero.ne (Nat.card H : ℂ))).mp hh).symm

private theorem slice_transfer (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V) (g : H)
    (A : ℂ[H] →ₗ[ℂ] V) (B : V →ₗ[ℂ] ℂ[H]) (h : A ∘ₗ B = ρ g) :
    (FDRep.of ρ).character g = LinearMap.trace ℂ _ (B ∘ₗ A) := by
  rw [LinearMap.trace_comp_comm', h]
  rfl

private theorem slice_sum (H : Type) [Group H] [Fintype H] [DecidableEq H] :
    ∃ (n : ℕ) (V : Fin n → FDRep ℂ H), (∀ i, Simple (V i)) ∧
    ∀ g : H, ∑ i, (V i).character g = if g = 1 then (Nat.card H : ℂ) else 0 := by
  classical
  obtain ⟨n, S, d, hs⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp ℂ[H] ℂ[H]
  let e : ℂ[H] ≃ₗ[ℂ[H]] ((i : Fin n) → S i) :=
    d.trans DFinsupp.linearEquivFunOnFintype
  let modS : ∀ i, Module ℂ (RestrictScalars ℂ ℂ[H] (S i)) := fun i => RestrictScalars.module ℂ ℂ[H] _
  let re (i : Fin n) : RestrictScalars ℂ ℂ[H] (S i) ≃ₗ[ℂ] (S i) :=
    { RestrictScalars.addEquiv ℂ ℂ[H] (S i) with
      map_smul' := by
        intro c x
        change algebraMap ℂ ℂ[H] c • ((RestrictScalars.addEquiv ℂ ℂ[H] (S i)) x) = c • ((RestrictScalars.addEquiv ℂ ℂ[H] (S i)) x)
        rw [IsScalarTower.algebraMap_smul] }
  let mf : ∀ i, Module.Finite ℂ (RestrictScalars ℂ ℂ[H] (S i)) := fun i => .equiv (re i).symm
  let ρ (i : Fin n) : Representation ℂ H (RestrictScalars ℂ ℂ[H] (S i)) := Representation.ofModule (S i)
  refine ⟨n, fun i => @FDRep.of ℂ H _ _ (RestrictScalars ℂ ℂ[H] (S i)) _ (modS i) (mf i) (ρ i), ?_, ?_⟩
  · intro i
    have hh : @Representation.IsIrreducible H ℂ (RestrictScalars ℂ ℂ[H] (S i)) _ _ _ (modS i) (ρ i) :=
      (Representation.isSimpleModule_iff_irreducible_ofModule _).mp (hs i)
    exact @slice_simple H _ _ (RestrictScalars ℂ ℂ[H] (S i)) _ (modS i) (mf i) (ρ i) hh
  intro g
  let L := Representation.ofModule' (G := H) (k := ℂ) ℂ[H] g
  let E := e.restrictScalars ℂ
  let A (i : Fin n) : ℂ[H] →ₗ[ℂ] RestrictScalars ℂ ℂ[H] (S i) :=
    (re i).symm.toLinearMap.comp ((LinearMap.proj i).comp E.toLinearMap)
  let B (i : Fin n) : RestrictScalars ℂ ℂ[H] (S i) →ₗ[ℂ] ℂ[H] :=
    E.symm.toLinearMap.comp ((LinearMap.single ℂ (fun j => S j) i).comp (re i).toLinearMap)
  have AB (i : Fin n) : A i ∘ₗ (L ∘ₗ B i) = ρ i g := by
    apply LinearMap.ext
    intro v
    change e (MonoidAlgebra.single g (1 : ℂ) • e.symm (Pi.single i (re i v))) i =
      (MonoidAlgebra.single g (1 : ℂ) • (re i v) : S i)
    rw [map_smul, LinearEquiv.apply_symm_apply]
    simp
  have BA : ∑ i, (L ∘ₗ B i) ∘ₗ A i = L := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum]
    congr 1
    apply E.injective
    funext i
    simp [A, B]
  rw [← slice_reg g]
  change _ = LinearMap.trace ℂ _ L
  rw [← BA, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact @slice_transfer H _ _ (RestrictScalars ℂ ℂ[H] (S i)) _ (modS i) (mf i)
    (ρ i) g (A i) (L ∘ₗ B i) (AB i)

private theorem slice_central (V : FDRep ℂ H) [Simple V] (x : H)
    (hx : ∀ g, x * g = g * x) : ∃ c : ℂ, ∀ g, V.character (x*g) = c * V.character g := by
  have := invertibleOfNonzero (NeZero.ne (Nat.card H : ℂ))
  have hh := Representation.card_inv_mul_sum_char_mul_char_eq_finrank V.ρ V.ρ
  change (Nat.card H : ℂ)⁻¹ * ∑ g, V.character g * V.character g⁻¹ = _ at hh
  rw [(FDRep.simple_iff_char_is_norm_one V).mp inferInstance, inv_mul_cancel₀ (NeZero.ne _)] at hh
  have hr : Module.finrank ℂ (Representation.IntertwiningMap V.ρ V.ρ) = 1 := by
    exact_mod_cast hh.symm
  let T : Representation.IntertwiningMap V.ρ V.ρ :=
    ⟨V.ρ x, fun g => by
      change V.ρ x * V.ρ g = V.ρ g * V.ρ x
      rw [← map_mul, ← map_mul, hx]⟩
  have : Nontrivial (Representation.IntertwiningMap V.ρ V.ρ) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Representation.IntertwiningMap V.ρ V.ρ)
    one_ne_zero).mp hr T
  have he : V.ρ x = c • (1 : Module.End ℂ V) := by
    exact congrArg Representation.IntertwiningMap.toLinearMap hc.symm
  refine ⟨c, fun g => ?_⟩
  simp [FDRep.character, map_mul, he]

open scoped Classical in
private theorem slice_mult {n : ℕ} [DecidableEq H] (V : Fin n → FDRep ℂ H)
    (hs : ∀ i, Simple (V i))
    (hr : ∀ g : H, ∑ i, (V i).character g = if g = 1 then (Nat.card H : ℂ) else 0)
    (i : Fin n) :
    (Finset.univ.filter fun j => (V j).character = (V i).character).card =
      Module.finrank ℂ (V i) := by
  classical
  have := invertibleOfNonzero (NeZero.ne (Nat.card H : ℂ))
  have hp (j : Fin n) :
      (Nat.card H : ℂ)⁻¹ * ∑ g, (V j).character g * (V i).character g⁻¹ =
        if (V j).character = (V i).character then (1 : ℂ) else 0 := by
    by_cases he : (V j).character = (V i).character
    · rw [if_pos he, he, (FDRep.simple_iff_char_is_norm_one _).mp (hs i),
        inv_mul_cancel₀ (NeZero.ne _)]
    rw [FDRep.char_orthonormal, if_neg he, if_neg]
    rintro ⟨e⟩
    exact he (FDRep.char_iso e)
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hp j)
  rw [← Finset.mul_sum, Finset.sum_comm] at h
  simp_rw [← Finset.sum_mul, hr, ite_mul, zero_mul] at h
  simp at h
  exact h.symm

open scoped Classical in
private theorem slice_coeff (Z : Subgroup H) [Fintype Z] (hz : ∀ z : Z, ∀ h : H, (z:H)*h=h*z)
    (lam : Z →* ℂˣ) (V : FDRep ℂ H) [Simple V] :
    ∑ z : Z, (lam z : ℂ)⁻¹ * V.character (z : H) =
      if ∀ z : Z, V.character (z : H) = (lam z : ℂ) * V.character 1 then
        (Nat.card Z : ℂ) * V.character 1 else 0 := by
  classical
  split
  · next hv =>
      simp [hv, Nat.card_eq_fintype_card]
  · next hv =>
      push Not at hv
      obtain ⟨z,hz'⟩ := hv
      obtain ⟨c,hc⟩ := slice_central V z (hz z)
      have hc' : c ≠ (lam z : ℂ) := fun e => hz' (by simpa [e] using hc 1)
      let f : Z → ℂ := fun y => (lam y : ℂ)⁻¹ * V.character (y : H)
      have hs : (lam z : ℂ) * (∑ y, f y) = c * ∑ y, f y := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft z) f]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        simp only [f, Equiv.coe_mulLeft, map_mul, Units.val_mul, Subgroup.coe_mul, hc]
        field_simp
      exact (mul_eq_mul_right_iff.mp hs).resolve_left hc'.symm

open scoped Classical in
private theorem slice_profiles [DecidableEq H]
    (Z : Subgroup H) [Fintype Z] (hz : ∀ z : Z, ∀ h : H, (z:H)*h=h*z)
    (lam : Z →* ℂˣ) (hH : Nat.card H = 28672) (hz8 : Nat.card Z = 8) :
    ∃ V : FDRep ℂ H, Simple V ∧
      (∀ z : Z, V.character (z : H) = (lam z : ℂ) * V.character 1) ∧
      Module.finrank ℂ V ≤ 59 ∧ ¬ 32 ∣ Module.finrank ℂ V := by
  classical
  obtain ⟨n, V, hs, hr⟩ := slice_sum H
  let χ := fun i => (V i).character
  let P : (H → ℂ) → Prop := fun ψ => ∀ z : Z, ψ (z : H) = (lam z : ℂ) * ψ 1
  let deg : (H → ℂ) → ℕ := fun ψ => ⌊(ψ 1).re⌋₊
  have hd (i) : deg (χ i) = Module.finrank ℂ (V i) := by
    simp [deg, χ]
  let T := (Finset.univ.image χ).filter P
  have h1 : (Nat.card Z : ℂ) * ∑ i, (if P (χ i) then (deg (χ i) : ℂ) else 0) =
      Nat.card H := by
    rw [Finset.mul_sum]
    have he (i : Fin n) : (Nat.card Z : ℂ) * (if P (χ i) then (deg (χ i) : ℂ) else 0) =
        ∑ z : Z, (lam z : ℂ)⁻¹ * (V i).character (z : H) := by
      rw [slice_coeff Z hz lam (V i), hd]
      change _ = if P (χ i) then _ else _
      simp [mul_ite]
    simp_rw [he]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hr]
    simp
  have h2 : (∑ i, (if P (χ i) then deg (χ i) else 0)) = 3584 := by
    rw [hz8, hH] at h1
    have hnat : 8 * (∑ i, (if P (χ i) then deg (χ i) else 0)) = 28672 := by
      exact_mod_cast h1
    omega
  have h3 : ∑ ψ ∈ T, deg ψ ^ 2 = 3584 := by
    rw [← h2, ← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun i => P (χ i)))
      (t := (Finset.univ.image χ).filter P) (g := χ)
      (by intro i hi; simp only [Finset.mem_filter] at *; exact ⟨Finset.mem_image_of_mem χ hi.1, hi.2⟩)]
    apply Finset.sum_congr rfl
    intro ψ hψ
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hψ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    have hf : ((Finset.univ.filter fun j => P (χ j)).filter fun j => χ j = χ i) =
        (Finset.univ.filter fun j => χ j = χ i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_iff_right_of_imp (fun h => h.symm ▸ hp)
    rw [hf]
    have hf' : (Finset.univ.filter fun j => χ j = χ i).card = deg (χ i) :=
      (slice_mult V hs hr i).trans (hd i).symm
    rw [Finset.sum_congr rfl (fun j hj => congrArg deg (Finset.mem_filter.mp hj).2)]
    simp [hf', sq]
  obtain ⟨ψ,hψ,hn⟩ : ∃ ψ ∈ T, ¬ 32 ∣ deg ψ := by
    by_contra! hh
    have hh' : 1024 ∣ ∑ ψ ∈ T, deg ψ ^ 2 := by
      refine Finset.dvd_sum (fun ψ hψ => ?_)
      exact pow_dvd_pow_of_dvd (hh ψ hψ) 2
    rw [h3] at hh'
    omega
  have hle : deg ψ ^ 2 ≤ 3584 := by
    rw [← h3]
    exact Finset.single_le_sum (f := fun ψ => deg ψ ^ 2) (fun _ _ => Nat.zero_le _) hψ
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hψ
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
  rw [hd i] at hn hle
  refine ⟨V i, hs i, hp, ?_, hn⟩
  nlinarith

theorem slice_witness {H : Type} [Group H] [Finite H] (Z : Subgroup H)
    (hz : ∀ z : Z, ∀ h : H, (z:H)*h=h*z) (lam : Z →* ℂˣ)
    (hH : Nat.card H = 28672) (hz8 : Nat.card Z = 8) (hm : IsMGroup H) :
    ∃ (K : Subgroup H) (θ : K →* ℂˣ) (le : Z ≤ K),
      (∀ z : Z, θ ⟨z, le z.property⟩ = lam z) ∧ K.index ≤ 59 ∧ ¬ 32 ∣ K.index := by
  classical
  let := Fintype.ofFinite H
  obtain ⟨V,hs,hv,hb,hn⟩ := slice_profiles Z hz lam hH hz8
  obtain ⟨K, θ, hθ⟩ := hm V hs
  have hc : (Nat.card K : ℂ)⁻¹ * (Fintype.card H : ℂ) = (K.index : ℂ) := by
    rw [← Nat.card_eq_fintype_card, ← K.card_mul_index, Nat.cast_mul,
      inv_mul_cancel_left₀ (NeZero.ne _)]
  have hi : K.index = Module.finrank ℂ V := by
    have h := hθ 1
    simp only [inducedClassFun, finsum_eq_sum_of_fintype, mul_one, mul_inv_cancel,
      dif_pos K.one_mem, FDRep.char_one] at h
    have he : (K.index : ℂ) = Module.finrank ℂ V := by
      rw [← hc, ← h]
      change _ = (Nat.card K : ℂ)⁻¹ * ∑ _x : H, (θ 1 : ℂ)
      simp
    exact_mod_cast he
  rw [← hi] at hb hn
  have hi' : (K.index : ℂ) ≠ 0 := by
    exact_mod_cast (show K.index ≠ 0 by omega)
  have hv' (z : Z) : inducedClassFun K (fun k => (θ k : ℂ)) (z : H) =
      (lam z : ℂ) * K.index := by
    rw [hθ, hv, FDRep.char_one, hi]
  have he (z : Z) (x : H) : x * (z : H) * x⁻¹ = z := by rw [← hz, mul_inv_cancel_right]
  have hall : ∀ z : Z, (z : H) ∈ K := by
    intro z
    by_contra h
    have h0 := hv' z
    simp only [inducedClassFun, finsum_eq_sum_of_fintype, he] at h0
    simp [h, hi'] at h0
  have le : Z ≤ K := fun z h => hall ⟨z,h⟩
  refine ⟨K, θ, le, ?_, hb, hn⟩
  intro z
  apply Units.ext
  apply mul_right_cancel₀ hi'
  rw [← hv']
  simp only [inducedClassFun, finsum_eq_sum_of_fintype, he, dif_pos (le z.property)]
  change _ = (Nat.card K : ℂ)⁻¹ * ∑ _x : H, (θ ⟨z, le z.property⟩ : ℂ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hc, mul_comm]
end
end Twists
end

section
namespace Twists

/-- A rotation-stable and swap-stable isotropic subgroup must vanish.
The polynomial R² + R³ + I kills one coordinate and is invertible on the other. -/
theorem spin_absurd (S : Vec → Vec → Prop) (h0 : S 0 0)
    (ha : ∀ x y x' y', S x y → S x' y' → S (x+x') (y+y'))
    (hrot : ∀ i : Sev, ∀ x y, S x y → S (rot i x) (rot (-i) y))
    (hs : ∀ x y, S x y → S y x)
    (hi : ∀ x y x' y', S x y → S x' y' → dot x y' + dot y x' = 0)
    (hne : ∃ x y, S x y ∧ (x ≠ 0 ∨ y ≠ 0)) : False := by
  obtain ⟨x,y,hxy,hx⟩ : ∃ x y, S x y ∧ x ≠ 0 := by
    obtain ⟨x,y,h,hx|hy⟩ := hne
    · exact ⟨x,y,h,hx⟩
    · exact ⟨y,x,hs x y h,hy⟩
  have hkill : ∀ t : Vec, rot (-(-2)) t + rot (-(-3)) t + t = 0 := by decide
  have hinv : ∀ t : Vec, t ≠ 0 → rot (-2) t + rot (-3) t + t ≠ 0 := by decide
  let z := rot (-2) x + rot (-3) x + x
  have hz : S z 0 := by
    have h := ha _ _ _ _ (ha _ _ _ _ (hrot (-2) x y hxy) (hrot (-3) x y hxy)) hxy
    rwa [hkill] at h
  have hz' : z ≠ 0 := hinv x hx
  have hall : ∀ w, S w 0 := by
    intro w
    by_cases hw : w = 0
    · exact hw.symm ▸ h0
    obtain ⟨i,rfl⟩ := rot_trans z w hz' hw
    simpa using hrot i z 0 hz
  obtain ⟨w,hw⟩ := dot_sep z hz'
  have h := hi z 0 0 w hz (hs w 0 (hall w))
  simp [hw] at h

end Twists
end

section
namespace Twists

abbrev Oct := Vec × Vec × Bit × Bit

def omega8 (x y : Oct) : Bit :=
  dot x.1 y.2.1 + dot x.2.1 y.1 + x.2.2.1*y.2.2.2 + x.2.2.2*y.2.2.1

theorem omega8_add (x y z : Oct) : omega8 (x + y) z = omega8 x z + omega8 y z := by
  simp [omega8, dot_add, add_mul]
  ac_rfl

theorem omega8_add' (x y z : Oct) : omega8 x (y + z) = omega8 x y + omega8 x z := by
  simp [omega8, dot_add', mul_add]
  ac_rfl

theorem omega8_sep (x : Oct) (hx : x ≠ 0) : ∃ y, omega8 x y = 1 := by
  obtain ⟨a,b,c,d⟩ := x
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      rcases two c with rfl | rfl
      · rcases two d with rfl | rfl
        · exact (hx rfl).elim
        · exact ⟨(0,0,1,0), by simp [omega8]⟩
      · exact ⟨(0,0,0,1), by simp [omega8]⟩
    · obtain ⟨t,ht⟩ := dot_sep b hb
      exact ⟨(t,0,0,0), by simp [omega8, ht]⟩
  · obtain ⟨t,ht⟩ := dot_sep a ha
    exact ⟨(0,t,0,0), by simp [omega8, ht]⟩

private def omegaSign (t : Bit) : ℤ := if t = 0 then 1 else -1

private theorem omegaSign_add (i j : Bit) :
    omegaSign (i + j) = omegaSign i * omegaSign j := by
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> simp [omegaSign]

private theorem omega8_zero_sum (x : Oct) (hx : x ≠ 0) :
    ∑ y, omegaSign (omega8 x y) = 0 := by
  obtain ⟨a,ha⟩ := omega8_sep x hx
  have h := Equiv.sum_comp (Equiv.addLeft a) (fun y => omegaSign (omega8 x y))
  change ∑ y, omegaSign (omega8 x (a + y)) = ∑ y, omegaSign (omega8 x y) at h
  simp only [omega8_add', ha, omegaSign_add, show omegaSign 1 = -1 by simp [omegaSign],
    neg_one_mul, Finset.sum_neg_distrib] at h
  omega

private theorem omega8_orthogonal (x y : Oct) :
    ∑ z, omegaSign (omega8 x z) * omegaSign (omega8 y z) = if x = y then 256 else 0 := by
  simp only [← omegaSign_add, ← omega8_add]
  by_cases h : x = y
  · subst y
    have hxx : x + x = 0 := by ext <;> simp
    simp [hxx, omegaSign, omega8, Fintype.card_prod, Bit, Vec, Oct, ZMod.card]
  · rw [if_neg h]
    apply omega8_zero_sum
    intro he
    apply h
    apply add_right_cancel (b := y)
    rw [he]
    ext <;> simp

private theorem omega8_parseval (S : Finset Oct) :
    ∑ z, (∑ x ∈ S, omegaSign (omega8 x z)) ^ 2 = (S.card : ℤ) * 256 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ S, (256 : ℤ) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [Finset.sum_comm]
      simp [omega8_orthogonal, hx]
    _ = _ := by simp

/-- Orthogonality of the signs gives the bound even when S is not a subspace. -/
theorem iso_bound (S : Set Oct) (iso : ∀ x ∈ S, ∀ y ∈ S, omega8 x y = 0) :
    S.ncard ≤ 16 := by
  classical
  let T := S.toFinset
  have mem (x : Oct) : x ∈ T ↔ x ∈ S := Set.mem_toFinset
  let f : Oct → ℤ := fun z => (∑ x ∈ T, omegaSign (omega8 x z)) ^ 2
  have he (z : Oct) (hz : z ∈ T) : f z = (T.card : ℤ)^2 := by
    have hsum : ∑ x ∈ T, omegaSign (omega8 x z) = ∑ _ ∈ T, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [omegaSign, iso x ((mem x).mp hx) z ((mem z).mp hz)]
    simp [f, hsum]
  have h : (T.card : ℤ) * (T.card : ℤ) ^ 2 ≤ (T.card : ℤ) * 256 := by
    calc
      _ = ∑ _ ∈ T, (T.card : ℤ)^2 := by simp
      _ = ∑ z ∈ T, f z := (Finset.sum_congr rfl he).symm
      _ ≤ ∑ z, f z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun _ _ _ => sq_nonneg _)
      _ = _ := omega8_parseval T
  rw [Set.ncard_eq_toFinset_card']
  change T.card ≤ 16
  by_contra! hgt
  have hp : (16 : ℤ) < T.card := by exact_mod_cast hgt
  have := (mul_le_mul_iff_right₀ (show 0 < (T.card : ℤ) by omega)).mp h
  nlinarith

end Twists
end

section
namespace Twists.Gamma

private theorem profile_inj (i j b u v u' v' : Bit) (hij : i ≠ 0 ∨ j ≠ 0)
    (hb : i + b*j = 1) (h : i*u + j*v = 0) (h' : i*u' + j*v' = 0)
    (he : v + b*u = v' + b*u') : u = u' ∧ v = v' := by
  decide +revert

/-- On the part with no rotation and no swap the commutator test gives
an isotropic projection. At most three central bits are forgotten. -/
theorem size_bound (K : Subgroup Gamma) (i j b : Bit) (hij : i ≠ 0 ∨ j ≠ 0)
    (hb : i + b*j = 1) (hs : ∀ g ∈ K, i*g.u + j*g.v = 0)
    (hc : ∀ g ∈ K, ∀ h ∈ K, g.t = 0 → g.k = 0 → h.t = 0 → h.k = 0 →
      dot g.x h.y + dot g.y h.x + (g.v + b*g.u)*h.r + (h.v + b*h.u)*g.r = 0) :
    Nat.card {g : K // g.val.t = 0 ∧ g.val.k = 0} ≤ 128 := by
  let T := {g : K // g.val.t = 0 ∧ g.val.k = 0}
  let p : T → Oct := fun g => (g.val.val.x, g.val.val.y,
    g.val.val.v + b*g.val.val.u, g.val.val.r)
  let S := Set.range p
  have st : S.ncard ≤ 16 := by
    apply iso_bound
    rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩
    simpa only [p, omega8, mul_comm (h.val.val.v + b*h.val.val.u) g.val.val.r] using
      hc _ g.val.property _ h.val.property g.property.1 g.property.2 h.property.1 h.property.2
  let f : T → S × Bit × Bit × Bit :=
    fun g => (⟨p g, g, rfl⟩,g.val.val.z,g.val.val.a,g.val.val.c)
  have inj : Function.Injective f := by
    intro g h he
    have he' : p g = p h := congrArg (fun z => z.1.val) he
    simp only [p, Prod.mk.injEq] at he'
    obtain ⟨hx, hy, hbuv, hr⟩ := he'
    obtain ⟨hu,hv⟩ := profile_inj i j b _ _ _ _ hij hb
      (hs _ g.val.property) (hs _ h.val.property) hbuv
    have he'' := congrArg Prod.snd he
    simp only [f, Prod.mk.injEq] at he''
    exact Subtype.ext (Subtype.ext (Gamma.ext hx hy (g.property.2.trans h.property.2.symm)
      hu hv (g.property.1.trans h.property.1.symm) hr he''.1 he''.2.1 he''.2.2))
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod, Nat.card_coe_set_eq, show Nat.card (Bit × Bit × Bit) = 8 by simp [Bit]] at h
  change Nat.card T ≤ 128
  omega

private def swapQuot (K : Subgroup Gamma) : K →* Multiplicative Bit where
  toFun g := Multiplicative.ofAdd g.val.t
  map_one' := rfl
  map_mul' _ _ := rfl

private def rotQuot (K : Subgroup Gamma) :
    (swapQuot K).ker →* Multiplicative Sev where
  toFun g := Multiplicative.ofAdd g.val.val.k
  map_one' := rfl
  map_mul' g h := by
    apply congrArg Multiplicative.ofAdd
    change (g.val.val * h.val.val).k = g.val.val.k + h.val.val.k
    have ht : g.val.val.t = 0 := g.property
    simp [sk, ht]

private theorem rot_card_le (K : Subgroup Gamma)
    (h : Nat.card {g : K // g.val.t = 0 ∧ g.val.k = 0} ≤ 128) :
    Nat.card (rotQuot K).ker ≤ 128 := by
  let f : (rotQuot K).ker → {g : K // g.val.t = 0 ∧ g.val.k = 0} :=
    fun g => ⟨g.val.val, g.val.property, g.property⟩
  have inj : Function.Injective f := by
    intro g g' e
    have he := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext he)
  exact (Nat.card_le_card_of_injective f inj).trans h

private theorem bound_quotient (n : ℕ) (h : 448 < n) (hu : n ≤ 896)
    (hr : 7 ∣ n) (hd : n ∣ 28672) : 32 ∣ 28672 / n := by
  let q := 28672 / n
  have hq : 32 ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : n > 0)).mpr
    omega
  have hdq : q ∣ 2 ^ 12 := by
    obtain ⟨m,hm⟩ := hr
    refine ⟨m, ?_⟩
    have he : q*n = 28672 := Nat.div_mul_cancel hd
    rw [hm, mul_left_comm] at he
    omega
  obtain ⟨k, hk, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdq
  have h5 : 5 ≤ k := by
    by_contra! hlt
    rw [eq] at hq
    interval_cases k <;> norm_num at hq
  change 2 ^ 5 ∣ q
  rw [eq]
  exact pow_dvd_pow 2 h5

private theorem coords_exist (K : Subgroup Gamma) (i j b : Bit) (hij : i ≠ 0 ∨ j ≠ 0)
    (hb : i + b*j = 1) (hs : ∀ g ∈ K, i*g.u + j*g.v = 0)
    (big : 448 < Nat.card K) :
    ∃ g ∈ K, g.t = 0 ∧ g.k = 0 ∧ g.u = 0 ∧ g.v = 0 ∧ g.r = 0 ∧
      (g.x ≠ 0 ∨ g.y ≠ 0) := by
  by_contra! absent
  let f : K → Sev × Bit × Bit × Bit × Bit × Bit × Bit :=
    fun g => (g.val.k,g.val.t,g.val.v+b*g.val.u,g.val.r,g.val.z,g.val.a,g.val.c)
  have inj : Function.Injective f := by
    intro g h e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨hk,ht,hbuv,hr,hz,ha,hc⟩ := e
    obtain ⟨hu,hv⟩ := profile_inj i j b _ _ _ _ hij hb
      (hs _ g.property) (hs _ h.property) hbuv
    let d := g.val * h.val⁻¹
    have hd : d ∈ K := K.mul_mem g.property (K.inv_mem h.property)
    have de : d * h.val = g.val := by
      unfold d
      rw [mul_assoc, inv_mul_cancel, mul_one]
    have dt : d.t = 0 := by
      apply add_right_cancel (b := h.val.t)
      rw [← mt, de, ht, zero_add]
    have dk : d.k = 0 := by
      apply add_right_cancel (b := h.val.k)
      have e := congrArg k de
      simpa [sk, dt, hk] using e
    have du : d.u = 0 := by
      apply add_right_cancel (b := h.val.u)
      rw [← mu, de, hu, zero_add]
    have dv : d.v = 0 := by
      apply add_right_cancel (b := h.val.v)
      rw [← mv, de, hv, zero_add]
    have dr : d.r = 0 := by
      apply add_right_cancel (b := h.val.r)
      rw [← mr, de, hr, zero_add]
    obtain ⟨dx,dy⟩ := absent d hd dt dk du dv dr
    have ex : g.val.x = h.val.x := by rw [← de]; simp [sx, dt, dk, dx]
    have ey : g.val.y = h.val.y := by rw [← de]; simp [sy, dt, dk, dy]
    exact Subtype.ext (Gamma.ext ex ey hk hu hv ht hr hz ha hc)
  have h := Nat.card_le_card_of_injective f inj
  have hsmall : Nat.card K ≤ 448 := by simpa [Bit,Sev] using h
  exact (not_lt_of_ge hsmall) big

private theorem swap_bound (K : Subgroup Gamma) : (swapQuot K).ker.index ≤ 2 := by
  rw [Subgroup.index_ker]
  apply Nat.le_trans (Nat.le_of_dvd Nat.card_pos (swapQuot K).range.card_subgroup_dvd_card)
  rw [Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_zmod]

private theorem rot_divides (K : Subgroup Gamma) : (rotQuot K).ker.index ∣ 7 := by
  rw [Subgroup.index_ker]
  have h := (rotQuot K).range.card_subgroup_dvd_card
  rw [Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_zmod] at h
  exact h

/-- Size and index force a nontrivial rotation, a swap, and a nontrivial
pair in the kernel of the four binary coordinates and rotation. -/
theorem full_bound (K : Subgroup Gamma) (i j b : Bit) (hij : i ≠ 0 ∨ j ≠ 0)
    (hb : i + b*j = 1) (hs : ∀ g ∈ K, i*g.u + j*g.v = 0)
    (hc : ∀ g ∈ K, ∀ h ∈ K, g.t = 0 → g.k = 0 → h.t = 0 → h.k = 0 →
      dot g.x h.y + dot g.y h.x + (g.v + b*g.u)*h.r + (h.v + b*h.u)*g.r = 0)
    (big : 448 < Nat.card K) (hn : ¬ 32 ∣ 28672 / Nat.card K) (hd : Nat.card K ∣ 28672) :
    (∃ g ∈ K, g.t = 0 ∧ g.k ≠ 0) ∧ (∃ g ∈ K, g.t = 1) ∧
    (∃ g ∈ K, g.t = 0 ∧ g.k = 0 ∧ g.u = 0 ∧ g.v = 0 ∧ g.r = 0 ∧
      (g.x ≠ 0 ∨ g.y ≠ 0)) := by
  have hc0 := rot_card_le K (size_bound K i j b hij hb hs hc)
  have he := (rotQuot K).ker.card_mul_index
  have ht := (swapQuot K).ker.card_mul_index
  have h7 : (rotQuot K).ker.index = 7 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (rot_divides K) with h1 | h7
    · rw [h1, mul_one] at he
      have : Nat.card K ≤ 128*2 := by
        rw [← ht, ← he]
        exact Nat.mul_le_mul hc0 (swap_bound K)
      omega
    · exact h7
  refine ⟨?_, ?_, coords_exist K i j b hij hb hs big⟩
  · by_contra! hnone
    have ih : (rotQuot K).ker = ⊤ := by
      apply top_unique
      intro g _
      change g.val.val.k = 0
      exact hnone g.val.val g.val.property g.property
    have h1 := Subgroup.index_eq_one.mpr ih
    omega
  · by_contra! hnone
    have ih : (swapQuot K).ker = ⊤ := by
      apply top_unique
      intro g _
      change g.val.t = 0
      exact (two g.val.t).resolve_right (hnone g.val g.property)
    rw [Subgroup.index_eq_one.mpr ih, mul_one] at ht
    rw [h7, ht] at he
    apply hn
    apply bound_quotient _ big _ _ hd
    · omega
    · rw [← he]
      exact dvd_mul_left _ _

end Twists.Gamma
end

section
open OMA.S_mo_95337
namespace Twists.Gamma

private theorem bcard (H : Subgroup Gamma) (i j : Bit) (hij : i ≠ 0 ∨ j ≠ 0)
    (hh : ∀ g : Gamma, g ∈ H ↔ i*g.u + j*g.v = 0) : Nat.card H = 28672 := by
  let f : Gamma →* Multiplicative Bit := {
    toFun := fun g => Multiplicative.ofAdd (i*g.u + j*g.v)
    map_one' := by simp
    map_mul' := by
      intro g h
      change i*(g*h).u + j*(g*h).v = i*g.u + j*g.v + (i*h.u + j*h.v)
      simp
      ring }
  have hk : H = f.ker := by
    ext g
    exact hh g
  have hs : Function.Surjective f := by
    intro x
    rcases hij with hi | hj
    · have hi' := (two i).resolve_left hi
      refine ⟨⟨0,0,0, x.toAdd,0,0,0,0,0,0⟩, ?_⟩
      change i * x.toAdd + j * 0 = x.toAdd
      simp [hi']
    · have hj' := (two j).resolve_left hj
      refine ⟨⟨0,0,0, 0,x.toAdd,0,0,0,0,0⟩, ?_⟩
      change i * 0 + j * x.toAdd = x.toAdd
      simp [hj']
  have hi : H.index = 2 := by
    rw [hk, Subgroup.index_eq_card, Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective f hs).toEquiv]
    exact Nat.card_zmod 2
  have hc := H.index_mul_card
  rw [hi, cardG] at hc
  omega

private def bmk (z a c : Bit) : Gamma := ⟨0,0,0,0,0,0,0,z,a,c⟩

private def bZ (H : Subgroup Gamma) : Subgroup H where
  carrier := {g | g.val.x = 0 ∧ g.val.y = 0 ∧ g.val.k = 0 ∧ g.val.u = 0 ∧
    g.val.v = 0 ∧ g.val.t = 0 ∧ g.val.r = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨gx,gy,gk,gu,gv,gt,gr⟩ ⟨hx,hy,hk,hu,hv,ht,hr⟩
    simp [gx,gy,gk,gu,gv,gt,gr,hx,hy,hk,hu,hv,ht,hr,sx,sy,sk]
  inv_mem' := by
    rintro g ⟨gx,gy,gk,gu,gv,gt,gr⟩
    have he : (g.val)⁻¹ = gi g.val := rfl
    simp [he,gi,sk,gx,gy,gk,gu,gv,gt,gr]

private theorem bZ_eq {H : Subgroup Gamma} (z : bZ H) :
    bmk z.val.val.z z.val.val.a z.val.val.c = z.val.val := by
  obtain ⟨gx,gy,gk,gu,gv,gt,gr⟩ := z.property
  apply Gamma.ext <;> simp [bmk,gx,gy,gk,gu,gv,gt,gr]

private theorem bZ_central {H : Subgroup Gamma} (z : bZ H) (g : H) :
    (z : H) * g = g * (z : H) := by
  apply Subtype.ext
  change z.val.val * g.val = g.val * z.val.val
  rw [← bZ_eq z]
  apply Gamma.ext <;> simp [bmk,sx,sy,sk,add_comm]

private theorem bZ_size {H : Subgroup Gamma} (h : ∀ z a c, bmk z a c ∈ H) :
    Nat.card (bZ H) = 8 := by
  let e : bZ H ≃ Bit × Bit × Bit := {
    toFun := fun g => (g.val.val.z, g.val.val.a,g.val.val.c)
    invFun := fun p => ⟨⟨bmk p.1 p.2.1 p.2.2, h _ _ _⟩, rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    left_inv := fun g => Subtype.ext (Subtype.ext (bZ_eq g))
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp [Bit]

private def bsign (p : Bit) : ℂˣ := if p = 0 then 1 else -1

private theorem bsign_add (p q : Bit) : bsign (p+q) = bsign p * bsign q := by
  rcases two p with rfl|rfl <;> rcases two q with rfl|rfl <;> simp [bsign]

private def bLam (H : Subgroup Gamma) (b : Bit) : bZ H →* ℂˣ where
  toFun := fun g => bsign (g.val.val.z + b*g.val.val.a)
  map_one' := by simp [bsign]
  map_mul' := by
    intro g h
    rw [← bsign_add]
    congr 1
    simp only [Subgroup.coe_mul]
    rw [← bZ_eq g, ← bZ_eq h]
    simp [bmk,sx]
    ring

private theorem bswap (g h : Gamma) (gt : g.t = 0) (gk : g.k = 0)
    (ht : h.t = 0) (hk : h.k = 0) :
    g*h = bmk ((g*h).z + (h*g).z) ((g*h).a + (h*g).a)
        ((g*h).c + (h*g).c) * (h*g) := by
  apply Gamma.ext <;> simp [bmk, sx, sy, sk, gt, gk, ht, hk, add_assoc]
  all_goals first | ac_rfl | (ring_nf; simp [show (2 : Bit) = 0 from rfl])

private theorem bpair {H : Subgroup Gamma} (K : Subgroup H) (θ : K →* ℂˣ)
    (le : bZ H ≤ K) (b : Bit) (hθ : ∀ z : bZ H, θ ⟨z, le z.property⟩ = bLam H b z)
    (hz : ∀ z a c, bmk z a c ∈ H)
    (g : Gamma) (hg : g ∈ K.map H.subtype) (h : Gamma) (hh : h ∈ K.map H.subtype)
    (gt : g.t = 0) (gk : g.k = 0) (ht : h.t = 0) (hk : h.k = 0) :
    dot g.x h.y + dot g.y h.x + (g.v + b*g.u)*h.r + (h.v + b*h.u)*g.r = 0 := by
  obtain ⟨g',hg',eg⟩ := Subgroup.mem_map.mp hg
  obtain ⟨h',hh',eh⟩ := Subgroup.mem_map.mp hh
  let X : K := ⟨g', hg'⟩
  let Y : K := ⟨h', hh'⟩
  let Z : bZ H := ⟨⟨bmk ((g*h).z + (h*g).z) ((g*h).a + (h*g).a)
        ((g*h).c + (h*g).c), hz _ _ _⟩, rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ht0 : X * Y = (⟨Z.val, le Z.property⟩ : K) * (Y * X) := by
    apply Subtype.ext
    apply Subtype.ext
    change (H.subtype g') * (H.subtype h') = Z.val.val * (H.subtype h' * H.subtype g')
    rw [eg, eh]
    exact bswap g h gt gk ht hk
  have hsign : bLam H b Z = 1 := by
    have he := congrArg θ ht0
    rw [map_mul, map_mul, map_mul, hθ Z, mul_comm (θ X)] at he
    exact mul_right_cancel (show bLam H b Z * (θ Y * θ X) = 1 * (θ Y * θ X) by rw [one_mul, ← he])
  change bsign ((g*h).z + (h*g).z + b*((g*h).a + (h*g).a)) = 1 at hsign
  have hzero (x : Bit) (hx : bsign x = 1) : x = 0 := by
    by_contra hne
    have he := congrArg Units.val hx
    simp [bsign, hne] at he
    norm_num at he
  have he := hzero _ hsign
  rw [← he]
  simp [gt,gk,ht,hk,sx,dot_symm h.y g.x]
  ring_nf
  simp [show (2 : Bit) = 0 from rfl]

private def bS (K : Subgroup Gamma) (x y : Vec) : Prop :=
  ∃ g ∈ K, g.t = 0 ∧ g.k = 0 ∧ g.u = 0 ∧ g.v = 0 ∧ g.r = 0 ∧ g.x = x ∧ g.y = y

private theorem bConj (K : Subgroup Gamma) (g : Gamma) (hg : g ∈ K)
    (x y : Vec) (hxy : bS K x y) : bS K (g.sx x y) (g.sy x y) := by
  obtain ⟨h,hh,ht,hk,hu,hv,hr,rfl,rfl⟩ := hxy
  let p := g*h*g⁻¹
  have he : p*g = g*h := by simp [p]
  have pt : p.t = 0 := by simpa [ht] using congrArg Gamma.t he
  have pk : p.k = 0 := by simpa [pt,hk,sk] using congrArg Gamma.k he
  refine ⟨p, K.mul_mem (K.mul_mem hg hh) (K.inv_mem hg), pt, pk, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hu] using congrArg Gamma.u he
  · simpa [hv] using congrArg Gamma.v he
  · simpa [hr] using congrArg Gamma.r he
  · apply add_right_cancel (b := g.x)
    simpa [sx,pt,pk,add_comm g.x] using congrArg Gamma.x he
  · apply add_right_cancel (b := g.y)
    simpa [sy,pt,pk,add_comm g.y] using congrArg Gamma.y he

private theorem bRot (K : Subgroup Gamma) (g : Gamma) (hg : g ∈ K)
    (gt : g.t = 0) (gk : g.k ≠ 0)
    (i : Sev) (x y : Vec) (hs : bS K x y) : bS K (rot i x) (rot (-i) y) := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n • g.k = i := by
    obtain ⟨m,hm⟩ := zero_sev g.k gk
    exact ⟨i.val * m, by rw [mul_smul,hm,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]⟩
  rw [← hn]
  clear hn
  induction n with
  | zero => simpa
  | succ n ih =>
    simpa [sx,sy,gt,succ_nsmul,add_mul,rot_rot,neg_add,add_comm] using bConj K g hg _ _ ih

private theorem bExclude (K : Subgroup Gamma) (b : Bit)
    (hc : ∀ g ∈ K, ∀ h ∈ K, g.t = 0 → g.k = 0 → h.t = 0 → h.k = 0 →
      dot g.x h.y + dot g.y h.x + (g.v + b*g.u)*h.r + (h.v + b*h.u)*g.r = 0)
    (h : (∃ g ∈ K, g.t = 0 ∧ g.k ≠ 0) ∧ (∃ g ∈ K, g.t = 1) ∧
      (∃ g ∈ K, g.t = 0 ∧ g.k = 0 ∧ g.u = 0 ∧ g.v = 0 ∧ g.r = 0 ∧
        (g.x ≠ 0 ∨ g.y ≠ 0))) : False := by
  obtain ⟨⟨g,hg,gt,gk⟩, ⟨s,hs,st⟩, ⟨p,hp,pt,pk,pu,pv,pr,hne⟩⟩ := h
  have hrot := bRot K g hg gt gk
  apply spin_absurd (bS K) _ _ hrot
  · intro x y hxy
    simpa [sx,sy,st,rot_rot] using hrot (-s.k) _ _ (bConj K s hs x y hxy)
  · rintro _ _ _ _ ⟨u,hu,ut,uk,_,_,ur,rfl,rfl⟩ ⟨v,hv,vt,vk,_,_,vr,rfl,rfl⟩
    simpa [ur,vr] using hc u hu v hv ut uk vt vk
  · exact ⟨p.x,p.y,⟨p,hp,pt,pk,pu,pv,pr,rfl,rfl⟩,hne⟩
  · exact ⟨1,K.one_mem,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro _ _ _ _ ⟨u,hu,ut,uk,uu,uv,ur,rfl,rfl⟩ ⟨v,hv,vt,vk,vu,vv,vr,rfl,rfl⟩
    refine ⟨u*v, K.mul_mem hu hv, ?_⟩
    simp [sx,sy,sk,ut,uk,uu,uv,ur,vt,vk,vu,vv,vr]

/-- Every hyperplane over the dihedral quotient fails monomiality. -/
theorem bad (H : Subgroup Gamma) (hh : ∃ i j : Bit, (i ≠ 0 ∨ j ≠ 0) ∧
    ∀ g : Gamma, g ∈ H ↔ i*g.u + j*g.v = 0) : ¬ IsMGroup H := by
  intro hm
  obtain ⟨i,j,hij,hh⟩ := hh
  obtain ⟨b,hb⟩ : ∃ b : Bit, i + b*j = 1 := by
    exact (by decide : ∀ i j : Bit, (i ≠ 0 ∨ j ≠ 0) → ∃ b : Bit, i + b*j = 1) i j hij
  have hz : ∀ z a c, bmk z a c ∈ H := by
    intro z a c
    simp [hh,bmk]
  have hs := bcard H i j hij hh
  obtain ⟨K,θ,le,hθ,hi,hd⟩ := slice_witness (bZ H) bZ_central (bLam H b)
    hs (bZ_size hz) hm
  let L := K.map H.subtype
  have hl : Nat.card L = Nat.card K := Subgroup.card_map_of_injective H.subtype_injective
  have hv : ∀ g ∈ L, i*g.u + j*g.v = 0 := by
    intro g hg
    obtain ⟨x,_,rfl⟩ := Subgroup.mem_map.mp hg
    exact (hh _).mp x.property
  have he : Nat.card L * K.index = 28672 := by rw [hl,K.card_mul_index,hs]
  have hbig : 448 < Nat.card L := by
    by_contra! ha
    have hle := Nat.mul_le_mul ha hi
    omega
  have hv' : ¬ 32 ∣ 28672 / Nat.card L := by
    rw [Nat.div_eq_of_eq_mul_right Nat.card_pos he.symm]
    exact hd
  have hc := bpair K θ le b hθ hz
  exact bExclude L b hc (full_bound L i j b hij hb hv hc hbig hv' ⟨K.index,he.symm⟩)

end Twists.Gamma
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95337.main) := by
  intro h
  exact Twists.dihedral_bad Twists.Gamma.u Twists.Gamma.v Twists.Gamma.c
    Twists.Gamma.mu Twists.Gamma.mv Twists.Gamma.mc
    (fun i j => ⟨⟨0,0,0,i,j,0,0,0,0,0⟩,rfl,rfl⟩)
    Twists.Gamma.bad (h Twists.Gamma Twists.Gamma.isM)
