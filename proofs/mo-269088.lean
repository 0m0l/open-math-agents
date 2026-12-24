import OMAStatements.S_mo_269088
import Mathlib

-- Problem: mo-269088
-- Upstream: https://mathoverflow.net/questions/269088
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_269088
open OMA.S_mo_269088 Function

universe u
section
variable {X Y Z U V W : Type u}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V] in
lemma prodEx {f : X → Y} {g : Y → Z} {h : U → V} {k : V → W}
    (a : Exact f g) (b : Exact h k) : Exact (Prod.map f h) (Prod.map g k) := by
  rintro ⟨y,v⟩
  constructor
  · intro e
    obtain ⟨x,hx⟩ := (a y).mp (congrArg Prod.fst e)
    obtain ⟨w,hw⟩ := (b v).mp (congrArg Prod.snd e)
    exact ⟨(x,w), Prod.ext hx hw⟩
  · rintro ⟨⟨x,w⟩,he⟩
    rw [← he]
    exact Prod.ext (a.apply_apply_eq_zero x) (b.apply_apply_eq_zero w)

lemma cancel {a : X →ₗ[ℤ] Y} {b : Y →ₗ[ℤ] Z} {c : X →ₗ[ℤ] U} {d : U →ₗ[ℤ] Z}
    (eq : b.comp a = d.comp c) (ha : Bijective a) (hc : Bijective c)
    (hb : Bijective b) : Bijective d := by
  apply (Bijective.of_comp_iff d hc).mp
  change Bijective (d.comp c)
  rw [← eq]
  exact hb.comp ha

lemma transfer {a : X →ₗ[ℤ] Y} {b : Y →ₗ[ℤ] Z} {c : X →ₗ[ℤ] U} {d : U →ₗ[ℤ] Z}
    (eq : b.comp a = d.comp c) (ha : Bijective a) (hd : Bijective d)
    (hc : Injective c) : Injective b := by
  intro x y e
  obtain ⟨p,rfl⟩ := ha.2 x
  obtain ⟨q,rfl⟩ := ha.2 y
  change b.comp a p = b.comp a q at e
  rw [eq] at e
  exact congrArg a (hc (hd.1 e))

lemma chase {f : X →ₗ[ℤ] Y} {g : Y →ₗ[ℤ] Z} {h : U →ₗ[ℤ] V} {k : V →ₗ[ℤ] W}
    {a : X →ₗ[ℤ] U} {b : Y →ₗ[ℤ] V} {c : Z →ₗ[ℤ] W}
    (e : h.comp a = b.comp f) (s : k.comp b = c.comp g)
    (ha : Bijective a) (hb : Bijective b) (top : Exact f g)
    (sur : Surjective g) (bot : Exact h k) :
    Injective c ∧ Set.range c = Set.range k := by
  have sq (y : Y) : k (b y) = c (g y) := DFunLike.congr_fun s y
  constructor
  · apply (injective_iff_map_eq_zero c).mpr
    intro z hz
    obtain ⟨y,rfl⟩ := sur z
    obtain ⟨u,hu⟩ := (bot _).mp ((sq y).trans hz)
    obtain ⟨x,rfl⟩ := ha.2 u
    have eq : f x = y := hb.1 ((DFunLike.congr_fun e x).symm.trans hu)
    rw [← eq]
    exact top.apply_apply_eq_zero x
  · ext w
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := sur z
      exact ⟨b y,sq y⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨y,rfl⟩ := hb.2 v
      exact ⟨g y,(sq y).symm⟩

lemma onto {a : X →ₗ[ℤ] Y} {b : Y →ₗ[ℤ] Z} {c : Z →ₗ[ℤ] U}
    (e : Exact a b) (s : Exact b c) (hc : Injective c) : Surjective a :=
  fun y => (e y).mp (hc ((s.apply_apply_eq_zero y).trans (map_zero c).symm))

lemma boundary {a : X →ₗ[ℤ] Y} {b : Y →ₗ[ℤ] Z} {c : Z →ₗ[ℤ] U}
    {d : V →ₗ[ℤ] Z} {f : V →ₗ[ℤ] W} {g : W →ₗ[ℤ] U}
    (eq : c.comp d = g.comp f) (hd : Bijective d) (hg : Bijective g)
    (e : Exact a b) (s : Exact b c) :
    ∃ t : Y →ₗ[ℤ] LinearMap.ker f, Exact a t ∧ Surjective t := by
  let l := LinearEquiv.ofBijective d hd
  have inv (z : Z) : d (l.symm z) = z := l.apply_symm_apply z
  have mem (y : Y) : f (l.symm (b y)) = 0 := by
    apply hg.1
    rw [map_zero, ← LinearMap.comp_apply, ← eq, LinearMap.comp_apply, inv]
    exact s.apply_apply_eq_zero y
  refine ⟨(l.symm.toLinearMap.comp b).codRestrict _ mem, ?_, ?_⟩
  · intro y
    rw [← e y, ← Subtype.val_inj]
    change l.symm (b y) = 0 ↔ _
    exact map_eq_zero_iff _ l.symm.injective
  · rintro ⟨v,hv⟩
    change f v = 0 at hv
    have h : c (d v) = 0 := by
      rw [← LinearMap.comp_apply, eq, LinearMap.comp_apply, hv, map_zero]
    obtain ⟨y,hy⟩ := (s _).mp h
    refine ⟨y, Subtype.ext ?_⟩
    change l.symm (b y) = v
    rw [hy]
    exact l.symm_apply_apply v
end

variable (S : KunnethSystem.{u})

lemma mono {C F A : S.Alg} {v : S.Hom C F} {m : S.Hom F A}
    (ex : S.IsExactSeq v m) (sur : ∀ i, Surjective (S.KMap m i)) :
    ∀ i, Injective (S.KMap v i) := by
  let inst := S.kGroup
  obtain ⟨d,h⟩ := S.sixTermExact ex
  intro i
  obtain ⟨j,rfl⟩ : ∃ j : ZMod 2, j + 1 = i := ⟨i - 1, sub_add_cancel _ _⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := ((h j).2.2 x).mp hx
  obtain ⟨z,rfl⟩ := sur j y
  exact (h j).2.1.apply_apply_eq_zero z

lemma isoMap {C F : S.Alg} (v : S.Hom C F) (B : S.Alg)
    (hv : ∀ i, Bijective (S.KMap v i)) (i : ZMod 2) :
    letI := S.kGroup
    Bijective (gradedTensorMap (H' := S.K B) (H'' := S.K B)
      (S.KMap v) (fun _ => LinearMap.id) i) := by
  let inst := S.kGroup
  exact (TensorProduct.map_bijective (hv 0)
    (show Bijective (LinearMap.id : S.K B i →ₗ[ℤ] S.K B i) from bijective_id)).prodMap
    (TensorProduct.map_bijective (hv 1)
    (show Bijective (LinearMap.id : S.K B (i+1) →ₗ[ℤ] S.K B (i+1)) from bijective_id))

lemma freeCase (hyp : Hypothesis1 S) (A B : S.Alg) (n : S.IsNuclear A)
    (fr : letI := S.kGroup; ∀ i, Module.Free ℤ (S.K B i)) :
    ∀ i, Bijective (S.alpha A B i) := by
  let inst := S.kGroup
  have base (X : S.Alg) (nx : S.IsNuclear X) (fx : ∀ i, Module.Free ℤ (S.K X i))
      (i : ZMod 2) : Bijective (S.alpha X B i) := by
    obtain ⟨D,g,bd,hg⟩ := S.bootstrap_iso_of_free X fx
    exact cancel (S.alpha_natural_left g B i) (S.alpha_bijective_of_bootstrap B bd i)
      (isoMap S g B hg i) (hyp D X B g (S.nuclear_of_bootstrap bd) nx fr hg i)
  obtain ⟨C,F,v,m,ex,bf,nc,_,fc,sur⟩ := S.free_resolution A
  obtain ⟨_,h⟩ := S.sixTermExact ex
  obtain ⟨_,t⟩ := S.sixTermExact (S.exact_rTensor B n ex)
  have ac := base C (nc n) fc
  have af := S.alpha_bijective_of_bootstrap B bf
  have inj := mono S ex sur
  have freeB : ∀ i, Module.Free ℤ (S.K B i) := fr
  intro i
  have p := chase (S.alpha_natural_left v B i) (S.alpha_natural_left m B i)
    (ac i) (af i)
    (prodEx (rTensor_exact (S.K B i) (h 0).1 (sur 0))
      (rTensor_exact (S.K B (i+1)) (h 1).1 (sur 1)))
    ((LinearMap.rTensor_surjective (S.K B i) (sur 0)).prodMap
      (LinearMap.rTensor_surjective (S.K B (i+1)) (sur 1))) (t i).1
  refine ⟨p.1, fun y => ?_⟩
  change y ∈ Set.range (S.alpha A B i)
  rw [p.2]
  apply onto (t i).2.1 (t i).2.2 _ y
  exact transfer (S.alpha_natural_left v B (i+1)) (ac _) (af _)
    ((Module.Flat.rTensor_preserves_injective_linearMap (M := S.K B (i+1)) _ (inj 0)).prodMap
      (Module.Flat.rTensor_preserves_injective_linearMap (M := S.K B (i+1+1)) _ (inj 1)))

lemma full (hyp : Hypothesis1 S) : KunnethExactSeq S := by
  let inst := S.kGroup
  intro A B C F v m n ex ff fc sur
  obtain ⟨_,h⟩ := S.sixTermExact ex
  obtain ⟨_,t⟩ := S.sixTermExact (S.exact_lTensor n ex)
  have ac := freeCase S hyp A C n fc
  have af := freeCase S hyp A F n ff
  choose β hb using fun i => boundary (S.alpha_natural_right A v (i+1))
    (ac _) (af _) (t i).2.1 (t i).2.2
  refine ⟨β, fun i => ?_⟩
  have p := chase (S.alpha_natural_right A v i) (S.alpha_natural_right A m i)
    (ac i) (af i)
    (prodEx (lTensor_exact (S.K A 0) (h i).1 (sur i))
      (lTensor_exact (S.K A 1) (h (i+1)).1 (sur (i+1))))
    ((LinearMap.lTensor_surjective (S.K A 0) (sur i)).prodMap
      (LinearMap.lTensor_surjective (S.K A 1) (sur (i+1)))) (t i).1
  refine ⟨p.1, ?_, (hb i).2⟩
  intro y
  rw [p.2]
  exact (hb i).1 y

lemma torsion (hyp : Hypothesis1 S) : KunnethTorsionFree S := by
  let inst := S.kGroup
  intro A B n tf i
  obtain ⟨C,F,v,m,ex,_,_,ff,fc,sur⟩ := S.free_resolution B
  obtain ⟨β,hb⟩ := full S hyp A B C F v m n ex ff fc sur
  obtain ⟨_,h⟩ := S.sixTermExact ex
  have inj := mono S ex sur
  have flat (j : ZMod 2) : Module.Flat ℤ (S.K B j) := by
    have ht := tf j
    infer_instance
  have monoT (j : ZMod 2) : Injective (gradedTensorMap (G' := S.K A) (G'' := S.K A)
      (fun _ => LinearMap.id) (S.KMap v) j) :=
    (LinearMap.lTensor_injective_of_exact_of_flat _ (sur j) _ (inj j) (h j).1
      (S.K A 0)).prodMap
      (LinearMap.lTensor_injective_of_exact_of_flat _ (sur (j+1)) _ (inj (j+1))
        (h (j+1)).1 (S.K A 1))
  refine ⟨(hb i).1, fun y => ((hb i).2.1 y).mp ?_⟩
  apply Subtype.ext
  apply monoT (i+1)
  exact (β i y).property.trans (map_zero _).symm

end OMA.Aux_mo_269088

open OMA.S_mo_269088 OMA.Aux_mo_269088 in
theorem OMA.solution : type_of% @OMA.S_mo_269088.main := by
  intro S
  let inst := S.kGroup
  refine ⟨⟨torsion S, ?_⟩, full S⟩
  intro ht A D B f na nd fr hf i
  have tf (j : ZMod 2) : Module.IsTorsionFree ℤ (S.K B j) := by
    have h := fr j
    infer_instance
  exact cancel (S.alpha_natural_left f B i).symm (isoMap S f B hf i)
    (ht A B na tf i) (ht D B nd tf i)
