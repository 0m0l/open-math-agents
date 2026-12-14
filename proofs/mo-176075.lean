import OMAStatements.S_mo_176075

open OMA.S_mo_176075
open Set Filter Multiplicative
open scoped Topology

namespace OMA.P_mo_176075

abbrev B := ZMod 2
abbrev V := ℕ → B
abbrev N := Multiplicative (B × V)

def forms : AddSubgroup (V →+ B) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' := fun hf hg => hf.add hg
  neg_mem' := fun hf => hf.neg

abbrev H := Multiplicative forms
instance : TopologicalSpace H := ⊥
instance : DiscreteTopology H := ⟨rfl⟩

def eval (h : H) (v : V) : B := h.toAdd.val v

lemma eval_cont (h : H) : Continuous (eval h) := h.toAdd.property

def shear (h : H) : MulAut N where
  toFun x := ofAdd (x.toAdd.1 + eval h x.toAdd.2, x.toAdd.2)
  invFun x := ofAdd (x.toAdd.1 - eval h x.toAdd.2, x.toAdd.2)
  left_inv x := by
    change ofAdd (_ - _, x.toAdd.2) = x
    simp
  right_inv x := by
    change ofAdd (_ + _, x.toAdd.2) = x
    simp
  map_mul' x y := by
    change ofAdd ((x.toAdd.1 + y.toAdd.1) + eval h (x.toAdd.2 + y.toAdd.2),
      x.toAdd.2 + y.toAdd.2) = ofAdd ((x.toAdd.1 + eval h x.toAdd.2) +
      (y.toAdd.1 + eval h y.toAdd.2), x.toAdd.2 + y.toAdd.2)
    apply congrArg ofAdd
    apply Prod.ext
    · change (x.toAdd.1 + y.toAdd.1) + eval h (x.toAdd.2 + y.toAdd.2) = _
      rw [show eval h (x.toAdd.2 + y.toAdd.2) =
        eval h x.toAdd.2 + eval h y.toAdd.2 from map_add h.toAdd.val _ _]
      abel
    · rfl

def act : H →* MulAut N where
  toFun := shear
  map_one' := by
    ext x : 1
    change ofAdd (x.toAdd.1 + (0 : B), x.toAdd.2) = x
    simp
  map_mul' h k := by
    ext x : 1
    change ofAdd (x.toAdd.1 + (eval h x.toAdd.2 + eval k x.toAdd.2), x.toAdd.2) =
      ofAdd ((x.toAdd.1 + eval k x.toAdd.2) + eval h x.toAdd.2, x.toAdd.2)
    apply congrArg ofAdd
    apply Prod.ext
    · change x.toAdd.1 + (eval h x.toAdd.2 + eval k x.toAdd.2) = _
      abel
    · rfl

abbrev G := N ⋊[act] H

instance : TopologicalSpace G := TopologicalSpace.induced SemidirectProduct.equivProd inferInstance

def home : G ≃ₜ N × H where
  toEquiv := SemidirectProduct.equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

lemma cl : Continuous (SemidirectProduct.left : G → N) := home.continuous.fst
lemma cr : Continuous (SemidirectProduct.right : G → H) := home.continuous.snd

lemma act_cont : Continuous (fun p : H × N => act p.1 p.2) := by
  apply continuous_prod_of_discrete_left.mpr
  intro h
  change Continuous (fun x : N => ofAdd (x.toAdd.1 + eval h x.toAdd.2, x.toAdd.2))
  exact continuous_ofAdd.comp ((continuous_toAdd.fst.add ((eval_cont h).comp continuous_toAdd.snd)).prodMk continuous_toAdd.snd)

instance : IsTopologicalGroup G where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    exact ((cl.comp continuous_fst).mul (act_cont.comp
      ((cr.comp continuous_fst).prodMk (cl.comp continuous_snd)))).prodMk
      ((cr.comp continuous_fst).mul (cr.comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    exact (act_cont.comp (cr.inv.prodMk cl.inv)).prodMk cr.inv

def proj (i : ℕ) : G →* Multiplicative B where
  toFun g := ofAdd (g.left.toAdd.2 i)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma core_kernel {K : Type} [Group K] [TopologicalSpace K] [DiscreteTopology K]
    (f : G →* K) (hf : Continuous f) {x : G} (hx : x ∈ invariantCore G) : f x = 1 := by
  have h := hx (f ⁻¹' {1}) ((isClosed_discrete _).preimage hf)
    (((isOpen_discrete _).preimage hf).mem_nhds (by simp)) (by
      intro g y hy
      change f y = 1 at hy
      change f (g * y * g⁻¹) = 1
      simp [hy])
  exact h

def vec (n : ℕ) : V := fun i => if i = n then 1 else 0

def el (b : B) (v : V) : G := ⟨ofAdd (b,v), 1⟩

def coordForm (i : ℕ) : H := ofAdd ⟨
  { toFun := fun v => v i
    map_zero' := rfl
    map_add' := fun _ _ => rfl }, continuous_apply i⟩

lemma el_lim (b : B) : Tendsto (fun n => el b (vec n)) atTop (𝓝 (el b 0)) := by
  have hv : Tendsto vec atTop (𝓝 (0 : V)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_atTop_of_eventually_const (i₀ := i+1)
    intro n hn
    simp [vec, show i ≠ n by omega]
  have hc : Continuous (fun v : V => el b v) := by
    apply continuous_induced_rng.mpr
    exact (continuous_ofAdd.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const
  exact (hc.tendsto 0).comp hv

lemma el_conj (n : ℕ) :
    (SemidirectProduct.inr (coordForm n) : G) * el 0 (vec n) *
      (SemidirectProduct.inr (coordForm n) : G)⁻¹ = el 1 (vec n) := by
  change SemidirectProduct.inr (coordForm n) * SemidirectProduct.inl
    (ofAdd (0, vec n)) * (SemidirectProduct.inr (coordForm n) : G)⁻¹ = _
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  change el (0 + vec n n) (vec n) = el 1 (vec n)
  rw [zero_add, show vec n n = 1 by simp [vec]]

lemma central_mem : el 1 0 ∈ invariantCore G := by
  intro S hs ho hi
  have h0 : el 0 0 = 1 := rfl
  have he : ∀ᶠ n in atTop, el 0 (vec n) ∈ S :=
    (el_lim 0).eventually (h0 ▸ ho)
  apply hs.mem_of_tendsto (el_lim 1)
  filter_upwards [he] with n hn
  rw [← el_conj]
  exact hi _ _ hn

end OMA.P_mo_176075

open OMA.P_mo_176075

theorem OMA.solution : type_of% @OMA.S_mo_176075.main := by
  refine ⟨G, inferInstance, inferInstance, home.isEmbedding.t2Space, inferInstance,
    home.locallyCompactSpace_iff.mpr inferInstance, ⟨el 1 0, central_mem, ?_⟩, ?_⟩
  · intro h
    have hh := congrArg (fun x : G => x.left.toAdd.1) h
    exact one_ne_zero hh
  · let U : Set G := {x | x.left.toAdd.1 = 0}
    refine ⟨U, ((isOpen_discrete ({0} : Set B)).preimage
      (continuous_toAdd.comp cl).fst).mem_nhds rfl, ?_⟩
    ext x : 1
    constructor
    · rintro ⟨hx, hu⟩
      have hr : x.right = 1 := core_kernel SemidirectProduct.rightHom cr hx
      have hl : x.left.toAdd.2 = 0 := funext fun i =>
        core_kernel (proj i) (continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp cl).snd)) hx
      exact SemidirectProduct.ext (Prod.ext hu hl) hr
    · intro hx
      have h : x = 1 := hx
      subst x
      exact ⟨fun S _ hS _ => mem_of_mem_nhds hS, rfl⟩
