import OMAStatements.S_mo_335750

import Mathlib

-- Credit: @pankajarm

/-
Proof outline. Strong algebraic goodness of `G` is shown to be equivalent to the vanishing of
`H^{n+1}(G, I(G,V))` for all vector spaces `V`, where `I(G,V)` is the space of representative functions
`G → V` with right translation (dimension shifting along `M → I(G,M)`).
* Finite index: `I(G,V)` is coinduced from `I(H,V)`, so Shapiro's lemma applies.
* `F_r ⋊ Q`: `H^1(F_r, I(G,V)) = 0` by an explicit primitive, `H^{≥2}(F_r, -) = 0`, and
  `I(G,V)^{F_r} = I(Q,V)`, so a Hochschild-Serre type dimension shift applies.
* Artin combing: the inverse of `F_n ⋊ B_n → B_{n+1}` is built from the action on right cosets.
-/


namespace OMA.X422
noncomputable section
open CategoryTheory

section Basic
variable {k : Type} [Field k] {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module k V]

/-- inhomogeneous differential -/
def dd (ρ : Representation k G V) (n : ℕ) : ((Fin n → G) → V) →ₗ[k] ((Fin (n + 1) → G) → V) where
  toFun f g := ρ (g 0) (f fun i => g i.succ) + Finset.univ.sum fun j : Fin (n + 1) =>
        (-1 : k) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g)
  map_add' f g := by
    ext
    simp [Finset.sum_add_distrib, add_add_add_comm]
  map_smul' r f := by
    ext
    simp [Finset.smul_sum, ← smul_assoc, mul_comm r]

theorem dd_apply (ρ : Representation k G V) (n : ℕ) (f : (Fin n → G) → V) (g : Fin (n + 1) → G) :
    dd ρ n f g = ρ (g 0) (f fun i => g i.succ) + Finset.univ.sum fun j : Fin (n + 1) =>
        (-1 : k) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g) := rfl

theorem dd_dd (ρ : Representation k G V) (n : ℕ) (f : (Fin n → G) → V) :
    dd ρ (n + 1) (dd ρ n f) = 0 := by
  have h := groupCohomology.inhomogeneousCochains.d_comp_d (A := Rep.of ρ) (n := n)
  have h2 := congrArg (fun t => t.hom f) h
  exact h2

/-- `H^{n+1} = 0` -/
def Ex (ρ : Representation k G V) (n : ℕ) : Prop :=
  ∀ f : (Fin (n + 1) → G) → V, dd ρ (n + 1) f = 0 → ∃ h, dd ρ n h = f

theorem d_hom_eq (ρ : Representation k G V) (n : ℕ) (x : (Fin n → G) → V) :
    ((groupCohomology.inhomogeneousCochains (Rep.of ρ)).d n (n + 1)).hom x = dd ρ n x := by
  rw [groupCohomology.inhomogeneousCochains.d_def]; rfl

theorem ex_iff (ρ : Representation k G V) (n : ℕ) :
    Ex ρ n ↔ Limits.IsZero (groupCohomology (Rep.of ρ) (n + 1)) := by
  rw [groupCohomology, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := h x ((d_hom_eq ρ (n + 1) x).symm.trans hx)
    exact ⟨y, (d_hom_eq ρ n y).trans hy⟩
  · intro h x hx
    obtain ⟨y, hy⟩ := h x ((d_hom_eq ρ (n + 1) x).trans hx)
    exact ⟨y, (d_hom_eq ρ n y).symm.trans hy⟩

variable {W : Type} [AddCommGroup W] [Module k W]
variable {U : Type} [AddCommGroup U] [Module k U]

theorem dd_map (ρ : Representation k G V) (σ : Representation k G W) (T : V →ₗ[k] W)
    (hT : ∀ g v, T (ρ g v) = σ g (T v)) (n : ℕ) (f : (Fin n → G) → V) :
    dd σ n (fun g => T (f g)) = fun g => T (dd ρ n f g) := by
  funext g
  simp [dd_apply, hT, map_sum]

/-- transport of vanishing along equivariant isos -/
theorem Ex.congr {ρ : Representation k G V} {σ : Representation k G W} (e : V ≃ₗ[k] W)
    (he : ∀ g v, e (ρ g v) = σ g (e v)) {n : ℕ} (h : Ex ρ n) : Ex σ n := by
  intro f hf
  have he' : ∀ g w, e.symm (σ g w) = ρ g (e.symm w) := by
    intro g w; apply e.injective; rw [he]; simp
  obtain ⟨u, hu⟩ := h (fun g => e.symm (f g)) (by
    have := dd_map σ ρ e.symm.toLinearMap he' (n + 1) f
    rw [hf] at this
    exact this.trans (by funext g; simp))
  refine ⟨fun g => e (u g), ?_⟩
  have := dd_map ρ σ e.toLinearMap he n u
  rw [hu] at this
  simpa using this

/-- short exact sequence data -/
structure SES (ρA : Representation k G V) (ρC : Representation k G W) (ρB : Representation k G U)
    (i : V →ₗ[k] W) (p : W →ₗ[k] U) : Prop where
  hi : ∀ g v, i (ρA g v) = ρC g (i v)
  hp : ∀ g v, p (ρC g v) = ρB g (p v)
  inj : Function.Injective i
  surj : Function.Surjective p
  exact : ∀ c, p c = 0 → ∃ a, i a = c
  zero : ∀ a, p (i a) = 0

theorem lift_fun {X : Type} {p : W →ₗ[k] U} (hp : Function.Surjective p) (f : X → U) :
    ∃ F : X → W, ∀ x, p (F x) = f x :=
  ⟨fun x => (hp (f x)).choose, fun x => (hp (f x)).choose_spec⟩

theorem SES.factor {ρA : Representation k G V} {ρC : Representation k G W}
    {ρB : Representation k G U} {i : V →ₗ[k] W} {p : W →ₗ[k] U} (S : SES ρA ρC ρB i p)
    {X : Type} (f : X → W) (hf : ∀ x, p (f x) = 0) : ∃ F : X → V, ∀ x, i (F x) = f x :=
  ⟨fun x => (S.exact _ (hf x)).choose, fun x => (S.exact _ (hf x)).choose_spec⟩

theorem SES.left {ρA : Representation k G V} {ρC : Representation k G W}
    {ρB : Representation k G U} {i : V →ₗ[k] W} {p : W →ₗ[k] U} (S : SES ρA ρC ρB i p) {n : ℕ}
    (hB : Ex ρB n) (hC : Ex ρC (n + 1)) : Ex ρA (n + 1) := by
  intro f hf
  obtain ⟨h, hh⟩ := hC (fun g => i (f g)) (by
    rw [dd_map ρA ρC i S.hi, hf]; funext g; simp)
  obtain ⟨u, hu⟩ := hB (fun g => p (h g)) (by
    rw [dd_map ρC ρB p S.hp, hh]; funext g; exact S.zero _)
  obtain ⟨u', hu'⟩ := lift_fun S.surj u
  obtain ⟨a, ha⟩ := S.factor (h - dd ρC n u') (by
    intro g
    have := congrFun (dd_map ρC ρB p S.hp n u') g
    simp only [hu', hu] at this
    simp [← this])
  refine ⟨a, ?_⟩
  funext g
  apply S.inj
  have h1 := congrFun (dd_map ρA ρC i S.hi (n + 1) a) g
  rw [← h1]
  have h2 : (fun g => i (a g)) = h - dd ρC n u' := funext ha
  rw [h2, map_sub, dd_dd, sub_zero, hh]

theorem SES.right {ρA : Representation k G V} {ρC : Representation k G W}
    {ρB : Representation k G U} {i : V →ₗ[k] W} {p : W →ₗ[k] U} (S : SES ρA ρC ρB i p) {n : ℕ}
    (hC : Ex ρC n) (hA : Ex ρA (n + 1)) : Ex ρB n := by
  intro f hf
  obtain ⟨f', hf'⟩ := lift_fun S.surj f
  have hpf : (fun g => p (f' g)) = f := funext hf'
  obtain ⟨a, ha⟩ := S.factor (dd ρC (n + 1) f') (by
    intro g
    have := congrFun (dd_map ρC ρB p S.hp (n + 1) f') g
    rw [hpf, hf] at this
    exact this.symm)
  have hia : (fun g => i (a g)) = dd ρC (n + 1) f' := funext ha
  obtain ⟨b, hb⟩ := hA a (by
    funext g
    apply S.inj
    have h1 := congrFun (dd_map ρA ρC i S.hi (n + 2) a) g
    rw [← h1, hia, dd_dd]; simp)
  have hib := dd_map ρA ρC i S.hi (n + 1) b
  rw [hb, hia] at hib
  obtain ⟨u, hu⟩ := hC (f' - fun g => i (b g)) (by rw [map_sub, hib, sub_self])
  refine ⟨fun g => p (u g), ?_⟩
  rw [dd_map ρC ρB p S.hp, hu]
  funext g
  simp [S.zero, hf']

end Basic
end
end OMA.X422

namespace OMA.X422
noncomputable section

section Coind
variable {k : Type} [Field k] {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module k V]

/-- right translation on all functions -/
def rT (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V] :
    Representation k G (G → V) where
  toFun g :=
    { toFun := fun φ x => φ (x * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]

@[simp] theorem rT_apply (g : G) (φ : G → V) (x : G) : rT k G V g φ x = φ (x * g) := rfl

theorem contract_succ_cons {n : ℕ} (x : G) (g : Fin (n + 1) → G) (j : Fin (n + 1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons x g : Fin (n + 2) → G) =
      Fin.cons x (Fin.contractNth j (· * ·) g) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
    simp
  · rw [Fin.cons_succ]
    rcases lt_trichotomy (r : ℕ) j with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_lt _ _ _ _ h, ← Fin.succ_castSucc, Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_eq _ _ _ _ h, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.cons_succ]

theorem contract_zero_cons {n : ℕ} (x : G) (g : Fin (n + 1) → G) :
    Fin.contractNth 0 (· * ·) (Fin.cons x g : Fin (n + 2) → G) =
      Fin.cons (x * g 0) (fun i => g i.succ) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
    simp
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
    simp

/-- The basic contracting homotopy. -/
theorem key_homotopy (ρ : Representation k G V) {n : ℕ} (f : (Fin (n + 1) → G) → V)
    (hf : dd ρ (n + 1) f = 0) (g : Fin (n + 1) → G) (x : G) :
    dd (rT k G V) n (fun g x => f (Fin.cons x g)) g x = ρ x (f g) := by
  have h := congrFun hf (Fin.cons x g)
  rw [dd_apply, Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ, contract_succ_cons, contract_zero_cons,
    Pi.zero_apply] at h
  rw [dd_apply]
  simp only [Pi.add_apply, rT_apply, Finset.sum_apply, Pi.smul_apply]
  have h3 : ∀ j : Fin (n + 1), (-1 : k) ^ ((j.succ : ℕ) + 1) • f (Fin.cons x (Fin.contractNth j (· * ·) g))
      = - ((-1 : k) ^ ((j : ℕ) + 1) • f (Fin.cons x (Fin.contractNth j (· * ·) g))) := by
    intro j
    rw [Fin.val_succ, pow_succ _ ((j : ℕ) + 1)]
    simp
  simp only [h3, Finset.sum_neg_distrib] at h
  simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul] at h
  have h4 : ρ x (f g) = ρ x (f fun i => g i) := rfl
  rw [h4, ← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

theorem ex_rT (n : ℕ) : Ex (rT k G V) n := by
  intro f hf
  refine ⟨fun g x => f (Fin.cons x g) 1, ?_⟩
  funext g x
  have h := key_homotopy (rT k G V) f hf g x
  have h2 := congrFun h 1
  simp only [rT_apply, one_mul] at h2
  rw [← h2]
  simp [dd_apply]

/-- representative functions valued in `V` -/
def IR (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V] :
    Submodule k (G → V) where
  carrier := {φ | ∃ W : Submodule k (G → V), FiniteDimensional k W ∧ φ ∈ W ∧
    ∀ g, ∀ ψ ∈ W, rT k G V g ψ ∈ W}
  zero_mem' := ⟨⊥, inferInstance, Submodule.zero_mem _, fun g ψ h => by
    rw [Submodule.mem_bot] at h ⊢; rw [h, map_zero]⟩
  add_mem' := by
    rintro a b ⟨W, h1, h2, h3⟩ ⟨W', h1', h2', h3'⟩
    refine ⟨W ⊔ W', inferInstance, Submodule.add_mem_sup h2 h2', ?_⟩
    intro g ψ h
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
    rw [map_add]
    exact Submodule.add_mem_sup (h3 g y hy) (h3' g z hz)
  smul_mem' := by
    rintro c a ⟨W, h1, h2, h3⟩
    exact ⟨W, h1, W.smul_mem c h2, h3⟩

theorem IR_stable (g : G) (φ : G → V) (h : φ ∈ IR k G V) : rT k G V g φ ∈ IR k G V := by
  obtain ⟨W, h1, h2, h3⟩ := h
  exact ⟨W, h1, h3 g φ h2, h3⟩

theorem mem_IR_of {W : Submodule k (G → V)} [FiniteDimensional k W]
    (h : ∀ g, ∀ ψ ∈ W, rT k G V g ψ ∈ W) {φ : G → V} (hφ : φ ∈ W) : φ ∈ IR k G V :=
  ⟨W, inferInstance, hφ, h⟩

/-- the subrepresentation on a stable submodule -/
def subR (ρ : Representation k G V) (W : Submodule k V) (h : ∀ g, ∀ v ∈ W, ρ g v ∈ W) :
    Representation k G W where
  toFun g := (ρ g).restrict (h g)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp] theorem subR_apply (ρ : Representation k G V) (W : Submodule k V)
    (h : ∀ g, ∀ v ∈ W, ρ g v ∈ W) (g : G) (v : W) : (subR ρ W h g v : V) = ρ g v := rfl

/-- the quotient representation -/
def quoR (ρ : Representation k G V) (W : Submodule k V) (h : ∀ g, ∀ v ∈ W, ρ g v ∈ W) :
    Representation k G (V ⧸ W) where
  toFun g := W.mapQ W (ρ g) (h g)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp] theorem quoR_mk (ρ : Representation k G V) (W : Submodule k V)
    (h : ∀ g, ∀ v ∈ W, ρ g v ∈ W) (g : G) (v : V) :
    quoR ρ W h g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v) := rfl

/-- the regular representation on representative functions -/
def rI (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V] :
    Representation k G (IR k G V) := subR (rT k G V) (IR k G V) IR_stable

/-- the working form of strong algebraic goodness -/
def Good (k G : Type) [Field k] [Group G] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] (n : ℕ), Ex (rI k G V) n

/-- locally finite -/
def LF (ρ : Representation k G V) : Prop :=
  ∀ v, ∃ W : Submodule k V, FiniteDimensional k W ∧ v ∈ W ∧ ∀ g, ∀ w ∈ W, ρ g w ∈ W

theorem LF_rI : LF (rI k G V) := by
  rintro ⟨φ, W, h1, h2, h3⟩
  refine ⟨W.comap (IR k G V).subtype, ?_, h2, fun g w hw => h3 g _ hw⟩
  exact Module.Finite.of_injective
    ((IR k G V).subtype.restrict (p := W.comap (IR k G V).subtype) (q := W) (fun x hx => hx))
    (fun a b h => by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun t : W => (t : G → V)) h)

theorem LF_quo (ρ : Representation k G V) (hρ : LF ρ) (N : Submodule k V)
    (h : ∀ g, ∀ v ∈ N, ρ g v ∈ N) : LF (quoR ρ N h) := by
  intro v
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨W, h1, h2, h3⟩ := hρ v
  refine ⟨W.map N.mkQ, inferInstance, ⟨v, h2, rfl⟩, ?_⟩
  rintro g _ ⟨w, hw, rfl⟩
  exact ⟨ρ g w, h3 g w hw, rfl⟩

variable {W : Type} [AddCommGroup W] [Module k W]

/-- equivariant linear maps between function spaces preserve representative functions,
possibly along a group homomorphism -/
theorem IR_map {H : Type} [Group H] (T : (G → V) →ₗ[k] (H → W)) (e : H → G)
    (hT : ∀ h φ, T (rT k G V (e h) φ) = rT k H W h (T φ)) {φ : G → V} (hφ : φ ∈ IR k G V) :
    T φ ∈ IR k H W := by
  obtain ⟨X, h1, h2, h3⟩ := hφ
  refine ⟨X.map T, inferInstance, ⟨φ, h2, rfl⟩, ?_⟩
  rintro g _ ⟨w, hw, rfl⟩
  exact ⟨_, h3 (e g) w hw, hT _ _⟩

/-- orbit map of a locally finite representation -/
def orb (ρ : Representation k G V) : V →ₗ[k] (G → V) where
  toFun v x := ρ x v
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem orb_equiv (ρ : Representation k G V) (g : G) (v : V) :
    orb ρ (ρ g v) = rT k G V g (orb ρ v) := by
  ext x; simp [orb]

theorem orb_mem (ρ : Representation k G V) (h : LF ρ) (v : V) : orb ρ v ∈ IR k G V := by
  obtain ⟨X, h1, h2, h3⟩ := h v
  refine ⟨X.map (orb ρ), inferInstance, ⟨v, h2, rfl⟩, ?_⟩
  rintro g _ ⟨w, hw, rfl⟩
  exact ⟨_, h3 g w hw, orb_equiv _ _ _⟩

def orbI (ρ : Representation k G V) (h : LF ρ) : V →ₗ[k] IR k G V :=
  (orb ρ).codRestrict _ (orb_mem ρ h)

theorem orbI_inj (ρ : Representation k G V) (h : LF ρ) : Function.Injective (orbI ρ h) := by
  intro a b hab
  have := congrFun (congrArg Subtype.val hab) 1
  simpa [orbI, orb] using this

theorem orbI_equiv (ρ : Representation k G V) (h : LF ρ) (g : G) (v : V) :
    orbI ρ h (ρ g v) = rI k G V g (orbI ρ h v) :=
  Subtype.ext (orb_equiv ρ g v)

end Coind
end
end OMA.X422

namespace OMA.X422
noncomputable section

section Alg
variable {k : Type} [Field k] {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module k V]
variable {W : Type} [AddCommGroup W] [Module k W]

/-- elementary algebraic cochains -/
def elt {n : ℕ} (h : Fin n → G → k) (v : V) : (Fin n → G) → V :=
  fun g => (∏ r, h r (g r)) • v

/-- algebraic cochains -/
def AlgS (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V] (n : ℕ) :
    Submodule k ((Fin n → G) → V) :=
  Submodule.span k {f | ∃ (h : Fin n → G → k) (v : V), (∀ r, h r ∈ IR k G k) ∧ f = elt h v}

theorem elt_mem {n : ℕ} {h : Fin n → G → k} (v : V) (hh : ∀ r, h r ∈ IR k G k) :
    elt h v ∈ AlgS k G V n := Submodule.subset_span ⟨h, v, hh, rfl⟩

theorem alg_zero (f : (Fin 0 → G) → V) : f ∈ AlgS k G V 0 := by
  have : f = elt (k := k) (fun r => r.elim0) (f default) := by
    funext g
    simp [elt, Subsingleton.elim g default]
  rw [this]
  exact elt_mem _ (fun r => r.elim0)

theorem alg_map (T : V →ₗ[k] W) {n : ℕ} {f : (Fin n → G) → V} (hf : f ∈ AlgS k G V n) :
    (fun g => T (f g)) ∈ AlgS k G W n := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨h, v, hh, rfl⟩ := h
    have : (fun g => T (elt h v g)) = elt h (T v) := by funext g; simp [elt]
    rw [this]; exact elt_mem _ hh
  | zero =>
    have : (fun g => T ((0 : (Fin n → G) → V) g)) = 0 := by funext g; simp
    rw [this]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have := Submodule.add_mem _ ha hb
    convert this using 1
    funext g; simp
  | smul c a _ ha =>
    have := Submodule.smul_mem _ c ha
    convert this using 1
    funext g; simp

theorem alg_lift {p : V →ₗ[k] W} (hp : Function.Surjective p) {n : ℕ} {f : (Fin n → G) → W}
    (hf : f ∈ AlgS k G W n) : ∃ F ∈ AlgS k G V n, ∀ g, p (F g) = f g := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨h, v, hh, rfl⟩ := h
    obtain ⟨v, rfl⟩ := hp v
    exact ⟨elt h v, elt_mem _ hh, fun g => by simp [elt]⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun g => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨A, hA, hA'⟩ := ha
    obtain ⟨B, hB, hB'⟩ := hb
    exact ⟨A + B, Submodule.add_mem _ hA hB, fun g => by simp [hA', hB']⟩
  | smul c a _ ha =>
    obtain ⟨A, hA, hA'⟩ := ha
    exact ⟨c • A, Submodule.smul_mem _ c hA, fun g => by simp [hA']⟩

theorem alg_retract {i : V →ₗ[k] W} (hi : Function.Injective i) {n : ℕ} {f : (Fin n → G) → V}
    (hf : (fun g => i (f g)) ∈ AlgS k G W n) : f ∈ AlgS k G V n := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have := alg_map s hf
  convert this using 1
  funext g
  exact (LinearMap.congr_fun hs (f g)).symm

theorem coef (ρ : Representation k G V) (hρ : LF ρ) (v : V) :
    ∃ (m : ℕ) (c : Fin m → G → k) (e : Fin m → V), (∀ i, c i ∈ IR k G k) ∧
      ∀ y, ρ y v = ∑ i, c i y • e i := by
  obtain ⟨X, h1, h2, h3⟩ := hρ v
  let b := Module.finBasis k X
  refine ⟨_, fun i y => b.repr ⟨ρ y v, h3 y v h2⟩ i, fun i => b i, fun i => ?_, fun y => ?_⟩
  · have hl : LF (subR ρ X h3) := fun x => ⟨⊤, inferInstance, trivial, fun _ _ _ => trivial⟩
    have := orb_mem _ hl ⟨v, h2⟩
    exact IR_map (W := k) (H := G)
      { toFun := fun φ x => b.repr (φ x) i
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp } id (fun _ _ => rfl) this
  · have := congrArg Subtype.val (b.sum_repr ⟨ρ y v, h3 y v h2⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at this
    exact this.symm

theorem comul {h : G → k} (hh : h ∈ IR k G k) :
    ∃ (m : ℕ) (u c : Fin m → G → k), (∀ i, u i ∈ IR k G k) ∧ (∀ i, c i ∈ IR k G k) ∧
      ∀ x y, h (x * y) = ∑ i, u i x * c i y := by
  obtain ⟨m, c, e, h1, h2⟩ := coef (rI k G k) LF_rI ⟨h, hh⟩
  refine ⟨m, fun i => e i, c, fun i => (e i).2, h1, fun x y => ?_⟩
  have := congrFun (congrArg Subtype.val (h2 y)) x
  have h3 : ((rI k G k y) ⟨h, hh⟩ : G → k) x = h (x * y) := rfl
  rw [h3] at this
  rw [this]
  simp [Finset.sum_apply, mul_comm]

theorem one_mem_IR : (fun _ => 1 : G → k) ∈ IR k G k := by
  refine mem_IR_of (W := Submodule.span k {fun _ => 1}) ?_ (Submodule.subset_span rfl)
  intro g ψ h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩

theorem prod_contract_aux {n : ℕ} (h : Fin n → G → k) (j : Fin n) (u : G → k)
    (g : Fin (n + 1) → G) (r : Fin n) (hr' : r ≠ j) :
    Function.update h j u r (g (j.succ.succAbove r)) =
      h r (Fin.contractNth j.castSucc (· * ·) g r) := by
  rw [Function.update_of_ne hr']
  congr 1
  rcases lt_or_gt_of_ne (fun h => hr' (Fin.ext h) : (r : ℕ) ≠ j) with h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h), Fin.succAbove_of_castSucc_lt]
    simp [Fin.lt_def]; omega
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h), Fin.succAbove_of_le_castSucc]
    simp [Fin.le_def]; omega

theorem prod_contract {n : ℕ} (h : Fin n → G → k) (j : Fin n) (u c : G → k) (g : Fin (n + 1) → G) :
    ∏ r, ((Fin.insertNth j.succ c (Function.update h j u) : Fin (n + 1) → G → k) r) (g r) =
      (u (g j.castSucc) * c (g j.succ)) *
        ∏ r ∈ Finset.univ.erase j, h r (Fin.contractNth j.castSucc (· * ·) g r) := by
  rw [Fin.prod_univ_succAbove _ j.succ]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => Function.update h j u i (g (j.succ.succAbove i))) (Finset.mem_univ j)]
  simp only [Function.update_self]
  have e : ∏ r ∈ Finset.univ.erase j, Function.update h j u r (g (j.succ.succAbove r)) =
      ∏ r ∈ Finset.univ.erase j, h r (Fin.contractNth j.castSucc (· * ·) g r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    exact prod_contract_aux h j u g r (Finset.ne_of_mem_erase hr)
  rw [e, Fin.succAbove_of_castSucc_lt _ _ (by simp)]
  ring

theorem alg_contract {n : ℕ} {f : (Fin n → G) → V} (hf : f ∈ AlgS k G V n) (j : Fin (n + 1)) :
    (fun g => f (Fin.contractNth j (· * ·) g)) ∈ AlgS k G V (n + 1) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨h, v, hh, rfl⟩ := h
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have : (fun g : Fin (n + 1) → G => elt h v (Fin.contractNth (Fin.last n) (· * ·) g)) =
          elt (Fin.snoc h (fun _ => 1) : Fin (n + 1) → G → k) v := by
        funext g
        simp only [elt, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
      rw [this]
      refine elt_mem _ fun r => ?_
      refine Fin.lastCases ?_ (fun r => ?_) r
      · rw [Fin.snoc_last]; exact one_mem_IR
      · rw [Fin.snoc_castSucc]; exact hh r
    · obtain ⟨m, u, c, hu, hc, huc⟩ := comul (hh j)
      have : (fun g : Fin (n + 1) → G => elt h v (Fin.contractNth j.castSucc (· * ·) g)) =
          ∑ i, elt (Fin.insertNth j.succ (c i) (Function.update h j (u i)) :
            Fin (n + 1) → G → k) v := by
        funext g
        rw [Finset.sum_apply]
        simp only [elt, prod_contract]
        rw [← Finset.sum_smul, ← Finset.sum_mul, ← huc,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
      rw [this]
      refine Submodule.sum_mem _ fun i _ => elt_mem _ fun r => ?_
      refine Fin.succAboveCases j.succ ?_ (fun r => ?_) r
      · rw [Fin.insertNth_apply_same]; exact hc i
      · rw [Fin.insertNth_apply_succAbove]
        by_cases hr : r = j
        · subst hr; rw [Function.update_self]; exact hu i
        · rw [Function.update_of_ne hr]; exact hh r
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

theorem alg_first (ρ : Representation k G V) (hρ : LF ρ) {n : ℕ} {f : (Fin n → G) → V}
    (hf : f ∈ AlgS k G V n) :
    (fun g : Fin (n + 1) → G => ρ (g 0) (f fun i => g i.succ)) ∈ AlgS k G V (n + 1) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨h, v, hh, rfl⟩ := h
    obtain ⟨m, c, e, h1, h2⟩ := coef ρ hρ v
    have : (fun g : Fin (n + 1) → G => ρ (g 0) (elt h v fun i => g i.succ)) =
        ∑ i, elt (Fin.cons (c i) h : Fin (n + 1) → G → k) (e i) := by
      funext g
      rw [Finset.sum_apply]
      simp only [elt, map_smul, h2, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Finset.smul_sum, smul_smul, mul_comm]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => elt_mem _ fun r => ?_
    refine Fin.cases ?_ (fun r => ?_) r
    · exact h1 i
    · exact hh r
  | zero =>
    have : (fun g : Fin (n + 1) → G => ρ (g 0) ((0 : (Fin n → G) → V) fun i => g i.succ)) = 0 := by
      funext g; simp
    rw [this]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have := Submodule.add_mem _ ha hb
    convert this using 1
    funext g; simp
  | smul c a _ ha =>
    have := Submodule.smul_mem _ c ha
    convert this using 1
    funext g; simp

theorem alg_dd (ρ : Representation k G V) (hρ : LF ρ) {n : ℕ} {f : (Fin n → G) → V}
    (hf : f ∈ AlgS k G V n) : dd ρ n f ∈ AlgS k G V (n + 1) := by
  have : dd ρ n f = (fun g : Fin (n + 1) → G => ρ (g 0) (f fun i => g i.succ)) +
      ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
        (fun g => f (Fin.contractNth j (· * ·) g)) := by
    funext g
    simp [dd_apply]
  rw [this]
  exact Submodule.add_mem _ (alg_first ρ hρ hf)
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (alg_contract hf j))

theorem alg_shift {n : ℕ} {f : (Fin (n + 1) → G) → V} (hf : f ∈ AlgS k G V (n + 1)) :
    ∃ F ∈ AlgS k G (IR k G V) n, ∀ g x, (F g : G → V) x = f (Fin.cons x g) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨h, v, hh, rfl⟩ := h
    have hw : (fun x => h 0 x • v) ∈ IR k G V :=
      IR_map (H := G)
        { toFun := fun (φ : G → k) x => φ x • v
          map_add' := fun _ _ => by ext; simp [add_smul]
          map_smul' := fun _ _ => by ext; simp [mul_smul] } id (fun _ _ => rfl) (hh 0)
    refine ⟨elt (fun r => h r.succ) ⟨_, hw⟩, elt_mem _ fun r => hh _, fun g x => ?_⟩
    simp only [elt, Submodule.coe_smul, Pi.smul_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, smul_smul, mul_comm]
  | zero => exact ⟨0, Submodule.zero_mem _, fun g x => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨A, hA, hA'⟩ := ha
    obtain ⟨B, hB, hB'⟩ := hb
    exact ⟨A + B, Submodule.add_mem _ hA hB, fun g x => by simp [hA', hB']⟩
  | smul c a _ ha =>
    obtain ⟨A, hA, hA'⟩ := ha
    exact ⟨c • A, Submodule.smul_mem _ c hA, fun g x => by simp [hA']⟩

end Alg
end
end OMA.X422

namespace OMA.X422
noncomputable section

section Cmp
variable {k : Type} [Field k] {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module k V]
variable {W : Type} [AddCommGroup W] [Module k W]

def Cob (ρ : Representation k G V) : ∀ n, ((Fin n → G) → V) → Prop
  | 0, f => f = 0
  | n + 1, f => ∃ h, dd ρ n h = f

def ACob (ρ : Representation k G V) : ∀ n, ((Fin n → G) → V) → Prop
  | 0, f => f = 0
  | n + 1, f => ∃ h ∈ AlgS k G V n, dd ρ n h = f

theorem Cob.dd_zero {ρ : Representation k G V} : ∀ {n} {f : (Fin n → G) → V}, Cob ρ n f →
    dd ρ n f = 0
  | 0, f, h => by rw [show f = 0 from h, map_zero]
  | n + 1, f, ⟨h, hh⟩ => by rw [← hh, dd_dd]

theorem ACob.dd_zero {ρ : Representation k G V} : ∀ {n} {f : (Fin n → G) → V}, ACob ρ n f →
    dd ρ n f = 0
  | 0, f, h => by rw [show f = 0 from h, map_zero]
  | n + 1, f, ⟨h, _, hh⟩ => by rw [← hh, dd_dd]

theorem ACob.alg {ρ : Representation k G V} (hρ : LF ρ) : ∀ {n} {f : (Fin n → G) → V}, ACob ρ n f →
    f ∈ AlgS k G V n
  | 0, f, _ => alg_zero f
  | n + 1, f, ⟨h, hA, hh⟩ => by rw [← hh]; exact alg_dd ρ hρ hA

theorem Cob.neg {ρ : Representation k G V} : ∀ {n} {f : (Fin n → G) → V}, Cob ρ n f →
    Cob ρ n (-f)
  | 0, f, h => by rw [show f = 0 from h]; exact neg_zero
  | n + 1, f, ⟨h, hh⟩ => ⟨-h, by rw [map_neg, hh]⟩

theorem Cob.lift {ρ : Representation k G V} {σ : Representation k G W} {p : V →ₗ[k] W}
    (hp : ∀ g v, p (ρ g v) = σ g (p v)) (hs : Function.Surjective p) :
    ∀ {n} {f : (Fin n → G) → W}, Cob σ n f → ∃ f', Cob ρ n f' ∧ (fun g => p (f' g)) = f
  | 0, f, h => ⟨0, rfl, by rw [show f = 0 from h]; funext g; simp⟩
  | n + 1, f, ⟨h, hh⟩ => by
    obtain ⟨h', hh'⟩ := lift_fun hs h
    refine ⟨dd ρ n h', ⟨h', rfl⟩, ?_⟩
    rw [← dd_map ρ σ p hp, show (fun g => p (h' g)) = h from funext hh', hh]

theorem ACob.lift {ρ : Representation k G V} {σ : Representation k G W} {p : V →ₗ[k] W}
    (hp : ∀ g v, p (ρ g v) = σ g (p v)) (hs : Function.Surjective p) :
    ∀ {n} {f : (Fin n → G) → W}, ACob σ n f → ∃ f', ACob ρ n f' ∧ (fun g => p (f' g)) = f
  | 0, f, h => ⟨0, rfl, by rw [show f = 0 from h]; funext g; simp⟩
  | n + 1, f, ⟨h, hA, hh⟩ => by
    obtain ⟨h', hA', hh'⟩ := alg_lift hs hA
    refine ⟨dd ρ n h', ⟨h', hA', rfl⟩, ?_⟩
    rw [← dd_map ρ σ p hp, show (fun g => p (h' g)) = h from funext hh', hh]

/-- the quotient of `I(G,V)` by `V` -/
theorem range_stable (ρ : Representation k G V) (h : LF ρ) :
    ∀ g, ∀ v ∈ LinearMap.range (orbI ρ h), rI k G V g v ∈ LinearMap.range (orbI ρ h) := by
  rintro g _ ⟨v, rfl⟩
  exact ⟨ρ g v, orbI_equiv ρ h g v⟩

theorem ses_orb (ρ : Representation k G V) (h : LF ρ) :
    SES ρ (rI k G V) (quoR (rI k G V) _ (range_stable ρ h)) (orbI ρ h)
      (LinearMap.range (orbI ρ h)).mkQ where
  hi := orbI_equiv ρ h
  hp := fun _ _ => rfl
  inj := orbI_inj ρ h
  surj := Submodule.mkQ_surjective _
  exact := fun c hc => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    exact hc
  zero := fun a => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨a, rfl⟩

def Sur (k G : Type) [Field k] [Group G] (n : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] (ρ : Representation k G V), LF ρ →
    ∀ f, dd ρ n f = 0 → ∃ z ∈ AlgS k G V n, dd ρ n z = 0 ∧ Cob ρ n (f - z)

def Inj (k G : Type) [Field k] [Group G] (n : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] (ρ : Representation k G V), LF ρ →
    ∀ f ∈ AlgS k G V n, Cob ρ n f → ACob ρ n f

theorem sur_step (hG : Good k G) {n : ℕ} (hS : Sur k G n) : Sur k G (n + 1) := by
  intro V _ _ ρ hρ f hf
  have S := ses_orb ρ hρ
  obtain ⟨h, hh⟩ := hG V n (fun g => orbI ρ hρ (f g)) (by
    rw [dd_map ρ _ _ S.hi, hf]; funext g; simp)
  obtain ⟨z, hz, hz0, hzc⟩ := hS _ _ (LF_quo (rI k G V) LF_rI _ (range_stable ρ hρ))
    (fun g => (LinearMap.range (orbI ρ hρ)).mkQ (h g)) (by
      rw [dd_map _ _ _ S.hp, hh]; funext g; exact S.zero _)
  obtain ⟨z', hz', hzz⟩ := alg_lift S.surj hz
  obtain ⟨c, hc, hcz⟩ := hzc.lift S.hp S.surj
  obtain ⟨a, ha⟩ := S.factor (h - z' - c) (by
    intro g
    have := congrFun hcz g
    simp only [Pi.sub_apply] at this
    simp only [Pi.sub_apply, map_sub, hzz]
    rw [this]; simp)
  have ha' : (fun g => orbI ρ hρ (a g)) = h - z' - c := funext ha
  have hda := dd_map ρ _ _ S.hi n a
  rw [ha', map_sub, map_sub, hh, hc.dd_zero, sub_zero] at hda
  refine ⟨f - dd ρ n a, ?_, by rw [map_sub, hf, dd_dd, sub_zero], ⟨a, by abel⟩⟩
  apply alg_retract (orbI_inj ρ hρ)
  have : (fun g => orbI ρ hρ ((f - dd ρ n a) g)) = dd (rI k G V) n z' := by
    funext g
    have := congrFun hda g
    simp only [Pi.sub_apply] at this
    simp only [Pi.sub_apply, map_sub, ← this]
    abel
  rw [this]
  exact alg_dd _ LF_rI hz'

theorem inj_step {n : ℕ} (hS : Sur k G n) (hI : Inj k G n) : Inj k G (n + 1) := by
  rintro V _ _ ρ hρ f hf ⟨h, hh⟩
  have S := ses_orb ρ hρ
  have hf0 : dd ρ (n + 1) f = 0 := by rw [← hh, dd_dd]
  obtain ⟨h', hA', hh'⟩ := alg_shift hf
  have hdh : dd (rI k G V) n h' = fun g => orbI ρ hρ (f g) := by
    funext g
    apply Subtype.ext
    funext x
    have h1 := key_homotopy ρ f hf0 g x
    have h2 := dd_map (rI k G V) (rT k G V) (IR k G V).subtype (fun _ _ => rfl) n h'
    have h3 : (fun g => (IR k G V).subtype (h' g)) = fun g x => f (Fin.cons x g) := by
      funext g x; exact hh' g x
    rw [h3] at h2
    have h4 := congrFun (congrFun h2 g) x
    rw [h1] at h4
    exact h4.symm
  obtain ⟨z, hz, hz0, hzc⟩ := hS _ _ (LF_rI (k := k) (G := G) (V := V))
    ((fun g => orbI ρ hρ (h g)) - h') (by
      rw [map_sub, dd_map ρ _ _ S.hi, hh, hdh, sub_self])
  have hAlg : (fun g => (LinearMap.range (orbI ρ hρ)).mkQ ((h' + z) g)) ∈
      AlgS k G (IR k G V ⧸ LinearMap.range (orbI ρ hρ)) n :=
    alg_map _ (Submodule.add_mem _ hA' hz)
  have hcob : Cob (quoR (rI k G V) _ (range_stable ρ hρ)) n
      (fun g => (LinearMap.range (orbI ρ hρ)).mkQ ((h' + z) g)) := by
    have h5 : (fun g => (LinearMap.range (orbI ρ hρ)).mkQ ((h' + z) g)) =
        -(fun g => (LinearMap.range (orbI ρ hρ)).mkQ
          (((fun g => orbI ρ hρ (h g)) - h' - z) g)) := by
      funext g
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, map_sub, map_add]
      rw [S.zero]; abel
    rw [h5]
    apply Cob.neg
    cases n with
    | zero =>
      have : (fun g => orbI ρ hρ (h g)) - h' - z = 0 := hzc
      rw [this]; funext g; simp
    | succ n =>
      obtain ⟨u, hu⟩ := hzc
      exact ⟨fun g => (LinearMap.range (orbI ρ hρ)).mkQ (u g), by rw [dd_map _ _ _ S.hp, hu]⟩
  obtain ⟨c, hc, hcz⟩ := (hI _ _ (LF_quo (rI k G V) LF_rI _ (range_stable ρ hρ)) _ hAlg hcob).lift
    S.hp S.surj
  obtain ⟨a, ha⟩ := S.factor (h' + z - c) (by
    intro g
    have := congrFun hcz g
    simp only [Pi.sub_apply, map_sub] at this ⊢
    rw [this, sub_self])
  have ha' : (fun g => orbI ρ hρ (a g)) = h' + z - c := funext ha
  refine ⟨a, ?_, ?_⟩
  · apply alg_retract (orbI_inj ρ hρ)
    rw [ha']
    exact Submodule.sub_mem _ (Submodule.add_mem _ hA' hz) (hc.alg LF_rI)
  · have hda := dd_map ρ _ _ S.hi n a
    rw [ha', map_sub, map_add, hz0, hc.dd_zero, sub_zero, add_zero, hdh] at hda
    funext g
    exact (S.inj (congrFun hda g)).symm

theorem sur_inj (hG : Good k G) : ∀ n, Sur k G n ∧ Inj k G n
  | 0 => ⟨fun V _ _ ρ _ f hf => ⟨f, alg_zero f, hf, sub_self f⟩, fun V _ _ ρ _ f _ h => h⟩
  | n + 1 => ⟨sur_step hG (sur_inj hG n).1, inj_step (sur_inj hG n).1 (sur_inj hG n).2⟩

/-- an algebraic cocycle in `I(G,V)` is a coboundary -/
theorem alg_ex {n : ℕ} {f : (Fin (n + 1) → G) → IR k G V}
    (hf : f ∈ AlgS k G (IR k G V) (n + 1)) (h0 : dd (rI k G V) (n + 1) f = 0) :
    ∃ h, dd (rI k G V) n h = f := by
  obtain ⟨F, _, hF⟩ := alg_shift hf
  have hmem : ∀ g, (fun x => (f (Fin.cons x g) : G → V) 1) ∈ IR k G V := by
    intro g
    have := IR_map (H := G) (W := V)
      { toFun := fun (φ : G → IR k G V) x => (φ x : G → V) 1
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp } id (fun _ _ => rfl) (F g).2
    simpa [hF] using this
  refine ⟨fun g => ⟨_, hmem g⟩, ?_⟩
  funext g
  apply Subtype.ext
  funext x
  have h1 := dd_map (rI k G V) (rT k G V) (IR k G V).subtype (fun _ _ => rfl) (n + 1) f
  rw [h0] at h1
  have h2 := key_homotopy (rT k G V) (fun g => (IR k G V).subtype (f g))
    (h1.trans (by funext g; simp)) g x
  have h3 := congrFun h2 1
  have h4 := dd_map (rI k G V) (rT k G V) (IR k G V).subtype (fun _ _ => rfl) n
    (fun g => ⟨_, hmem g⟩)
  have h5 := congrFun (congrFun h4 g) x
  refine h5.symm.trans ?_
  simp only [rT_apply, one_mul] at h3
  refine Eq.trans ?_ h3
  simp [dd_apply]

end Cmp
end
end OMA.X422

namespace OMA.X422
noncomputable section
open OMA.S_mo_335750

instance gI (G : Grp) : Group G.car where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

abbrev kRing {K : Type} (F : KField K) : CommRing K :=
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  letI : Add K := ⟨F.add⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Mul K := ⟨F.mul⟩
  have hz : ∀ a, F.mul a F.zero = F.zero := fun a => by
    have h := F.left_distrib a F.zero F.zero
    rw [F.zero_add] at h
    have h2 := congrArg (fun t => F.add t (F.neg (F.mul a F.zero))) h
    simp only [F.add_neg, F.add_assoc] at h2
    rw [F.add_comm (F.mul a F.zero) F.zero, F.zero_add] at h2
    exact h2.symm
  {
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fun a => by show F.add a F.zero = a; rw [F.add_comm]; exact F.zero_add a
  add_comm := F.add_comm
  neg_add_cancel := fun a => by show F.add (F.neg a) a = F.zero; rw [F.add_comm]; exact F.add_neg a
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fun a => by show F.mul a F.one = a; rw [F.mul_comm]; exact F.one_mul a
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c, F.mul_comm c]
  zero_mul := fun a => by
    show F.mul F.zero a = F.zero
    rw [F.mul_comm]; exact hz a
  mul_zero := hz
  mul_comm := F.mul_comm
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl }

open Classical in
abbrev fld {K : Type} (F : KField K) : Field K :=
  letI := kRing F
  letI : Inv K := ⟨fun a => if a = 0 then 0 else F.inv a⟩
  { kRing F with
    inv := fun a => if a = 0 then 0 else F.inv a
    exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
    mul_inv_cancel := fun a ha => by
      show a * (if a = 0 then 0 else F.inv a) = 1
      rw [if_neg ha]; exact F.mul_inv a ha
    inv_zero := by
      show (if (0 : K) = 0 then 0 else F.inv 0) = (0 : K)
      rw [if_pos rfl]
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

abbrev mGrp {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) : AddCommGroup M :=
  letI : Zero M := ⟨R.zero⟩
  letI : Add M := ⟨R.add⟩
  letI : Neg M := ⟨R.neg⟩
  {
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := fun a => by show R.add a R.zero = a; rw [R.add_comm]; exact R.zero_add a
  add_comm := R.add_comm
  neg_add_cancel := fun a => by show R.add (R.neg a) a = R.zero; rw [R.add_comm]; exact R.add_neg a
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl }

abbrev mMod {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) :
    @Module K M (fld F).toSemiring (mGrp R).toAddCommMonoid :=
  letI := fld F
  letI := mGrp R
  { smul := R.smul
    one_smul := R.one_smul
    mul_smul := R.mul_smul
    smul_zero := fun c => by
      have h := R.smul_add c R.zero R.zero
      have h0 : (R.add R.zero R.zero) = R.zero := R.zero_add _
      rw [h0] at h
      exact add_eq_left.mp (show R.smul c R.zero + R.smul c R.zero = R.smul c R.zero from h.symm)
    smul_add := R.smul_add
    add_smul := R.add_smul
    zero_smul := fun x => by
      have h := R.add_smul (0 : K) 0 x
      rw [show F.add (0 : K) 0 = 0 from add_zero (0 : K)] at h
      exact add_eq_left.mp (show R.smul 0 x + R.smul 0 x = R.smul 0 x from h.symm) }

theorem finSum_eq {α : Type} [AddCommMonoid α] (z : α) (ad : α → α → α)
    (hz : z = 0) (ha : ∀ x y, ad x y = x + y) : ∀ {n : Nat} (f : Fin n → α),
    finSum z ad f = ∑ i, f i
  | 0, f => by simp [finSum, hz]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    show ad (finSum z ad (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩) = _
    rw [ha, finSum_eq z ad hz ha]
    rfl

theorem finProd_eq {α : Type} [CommMonoid α] (z : α) (ad : α → α → α)
    (hz : z = 1) (ha : ∀ x y, ad x y = x * y) : ∀ {n : Nat} (f : Fin n → α),
    finProd z ad f = ∏ i, f i
  | 0, f => by simp [finProd, hz]
  | n + 1, f => by
    rw [Fin.prod_univ_castSucc]
    show ad (finProd z ad (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩) = _
    rw [ha, finProd_eq z ad hz ha]
    rfl

section
variable {K : Type} (F : KField K) {G : Grp} {V : Type} [AddCommGroup V]

/-- a representation in the sense of the statement from a Mathlib one -/
abbrev toG (m : @Module K V (fld F).toSemiring _)
    (ρ : @Representation K G.car V (fld F).toSemiring _ _ m) : GRep F G V :=
  letI := fld F
  { zero := 0
    add := (· + ·)
    neg := fun a => -a
    smul := fun c v => c • v
    act := fun g v => ρ g v
    add_assoc := add_assoc
    zero_add := zero_add
    add_comm := add_comm
    add_neg := add_neg_cancel
    smul_add := smul_add
    add_smul := fun c d x => add_smul c d x
    mul_smul := fun c d x => mul_smul c d x
    one_smul := fun x => one_smul K x
    act_one := fun x => by
      show ρ (1 : G.car) x = x
      rw [map_one]; rfl
    act_mul := fun g h x => by
      show ρ (g * h : G.car) x = _
      rw [map_mul]; rfl
    act_add := fun g => map_add (ρ g)
    act_smul := fun g => map_smul (ρ g) }

/-- the Mathlib representation of a representation in the sense of the statement -/
abbrev rho {M : Type} (R : GRep F G M) :
    @Representation K G.car M (fld F).toSemiring _ (mGrp R).toAddCommMonoid (mMod R) :=
  letI := fld F
  letI := mGrp R
  letI := mMod R
  { toFun := fun g =>
      { toFun := R.act g
        map_add' := R.act_add g
        map_smul' := R.act_smul g }
    map_one' := by ext x; exact R.act_one x
    map_mul' := fun g h => by ext x; exact R.act_mul g h x }

theorem toG_rho {M : Type} (R : GRep F G M) : @toG K F G M (mGrp R) (mMod R) (rho F R) = R := rfl

variable (m : @Module K V (fld F).toSemiring _)
    (ρ : @Representation K G.car V (fld F).toSemiring _ _ m)

theorem face_eq {n : ℕ} (j : Fin n) (g : Fin (n + 1) → G.car) :
    mulFace j g = Fin.contractNth j.castSucc (· * ·) g := by
  funext r
  unfold mulFace
  split_ifs with h1 h2
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h1)]; rfl
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h2)]
    obtain rfl : r = j := Fin.ext h2
    rfl
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]; rfl

theorem last_eq {n : ℕ} (g : Fin (n + 1) → G.car) :
    dropLast g = Fin.contractNth (Fin.last n) (· * ·) g := by
  funext r
  rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]; rfl

theorem sign_eq (j : ℕ) (x : V) :
    letI := fld F
    signNeg (fun a : V => -a) j x = (-1 : K) ^ j • x := by
  letI := fld F
  show signNeg (fun a : V => -a) j x = (-1 : K) ^ j • x
  unfold signNeg
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.2 h), one_smul]
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_smul, one_smul]

theorem cob_eq (n : ℕ) (f : (Fin n → G.car) → V) :
    coboundary (toG F m ρ) n f = @dd K (fld F) _ _ _ _ m ρ n f := by
  letI := fld F
  funext g
  rw [dd_apply, Fin.sum_univ_castSucc, ← last_eq, ← add_assoc]
  show ((ρ _ _) + finSum (0 : V) (· + ·) _) + _ = _
  rw [finSum_eq (0 : V) (· + ·) rfl (fun _ _ => rfl)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← face_eq]
    exact sign_eq F m _ _
  · exact sign_eq F m _ _

theorem repFun_iff (h : G.car → K) :
    letI := fld F
    IsRepFun F G h ↔ h ∈ IR K G.car K := by
  letI := fld F
  constructor
  · rintro ⟨d, u, c, hc⟩
    let X := Submodule.span K (Set.range fun g => rT K G.car K g h)
    have hX : X ≤ Submodule.span K (Set.range u) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, rfl⟩
      have : rT K G.car K g h = ∑ j, c g j • u j := by
        funext x
        rw [Finset.sum_apply]
        exact (hc g x).trans (finSum_eq _ _ rfl (fun _ _ => rfl) _)
      show rT K G.car K g h ∈ _
      rw [this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have : FiniteDimensional K (Submodule.span K (Set.range u)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range u)
    have : FiniteDimensional K X := Submodule.finiteDimensional_of_le hX
    refine mem_IR_of (W := X) ?_ (Submodule.subset_span ⟨1, by beta_reduce; rw [map_one]; rfl⟩)
    intro g ψ hψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨g', rfl⟩ := hψ
      exact Submodule.subset_span ⟨g * g', by beta_reduce; rw [map_mul]; rfl⟩
    | zero => rw [map_zero]; exact X.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact X.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact X.smul_mem _ ha
  · intro hh
    obtain ⟨d, u, c, _, _, h3⟩ := comul hh
    refine ⟨d, u, fun g j => c j g, fun g x => ?_⟩
    refine (h3 x g).trans (Eq.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
      (finSum_eq F.zero F.add rfl (fun _ _ => rfl) _).symm)

theorem alg_iff (n : ℕ) (f : (Fin n → G.car) → V) :
    IsAlgCochain (toG F m ρ) n f ↔ f ∈ @AlgS K G.car V (fld F) _ _ m n := by
  letI := fld F
  constructor
  · rintro ⟨d, v, h, h1, h2⟩
    have : f = ∑ a, elt (h a) (v a) := by
      funext g
      rw [Finset.sum_apply, h2 g]
      refine (finSum_eq (0 : V) (· + ·) rfl (fun _ _ => rfl) _).trans ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      show finProd _ _ _ • v a = _
      rw [finProd_eq F.one F.mul rfl (fun _ _ => rfl)]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun a _ => elt_mem _ fun r => (repFun_iff F _).1 (h1 a r)
  · intro hf
    obtain ⟨d, c, s, hs⟩ := Submodule.mem_span_set'.1 hf
    choose h v h1 h2 using fun i => (s i).2
    refine ⟨d, fun i => c i • v i, h, fun a r => (repFun_iff F _).2 (h1 a r), fun g => ?_⟩
    rw [← hs, Finset.sum_apply]
    refine Eq.symm ((finSum_eq (0 : V) (· + ·) rfl (fun _ _ => rfl) _).trans ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    show finProd _ _ _ • c a • v a = c a • (s a : (Fin n → G.car) → V) g
    rw [finProd_eq F.one F.mul rfl (fun _ _ => rfl), h2 a, smul_comm]
    rfl

theorem lf_iff : IsLocallyFinite (toG F m ρ) ↔ @LF K (fld F) _ _ _ _ m ρ := by
  letI := fld F
  have key : ∀ {d : ℕ} (e : Fin d → V) (x : V),
      (∃ c : Fin d → K, x = finSum (toG F m ρ).zero (toG F m ρ).add
        (fun j => (toG F m ρ).smul (c j) (e j))) ↔ x ∈ Submodule.span K (Set.range e) := by
    intro d e x
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun c => ?_
    rw [finSum_eq (α := V) _ _ rfl (fun _ _ => rfl)]
    exact eq_comm
  constructor
  · intro h v
    obtain ⟨d, e, h1, h2⟩ := h v
    refine ⟨Submodule.span K (Set.range e), FiniteDimensional.span_of_finite K (Set.finite_range e),
      (key e v).1 h1, fun g w hw => ?_⟩
    induction hw using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨j, rfl⟩ := hψ
      exact (key e _).1 (h2 g j)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  · intro h v
    obtain ⟨X, h1, h2, h3⟩ := h v
    let b := Module.finBasis K X
    have hs : Submodule.span K (Set.range fun i => (b i : V)) = X := by
      have := congrArg (Submodule.map X.subtype) b.span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
      exact this
    refine ⟨_, fun i => (b i : V), (key _ _).2 (by rw [hs]; exact h2), fun g j => (key _ _).2 ?_⟩
    rw [hs]
    exact h3 g _ (b j).2

theorem icob_iff (n : ℕ) (f : (Fin n → G.car) → V) :
    IsCoboundary (toG F m ρ) n f ↔ @Cob K (fld F) _ _ _ _ m ρ n f := by
  cases n with
  | zero => exact ⟨fun h => funext h, fun h g => congrFun h g⟩
  | succ n =>
    refine exists_congr fun h => ?_
    exact ⟨fun h' => funext fun g => (congrFun (cob_eq F m ρ n h) g).symm.trans (h' g),
      fun h' g => (congrFun (cob_eq F m ρ n h) g).trans (congrFun h' g)⟩

theorem iacob_iff (n : ℕ) (f : (Fin n → G.car) → V) :
    IsAlgCoboundary (toG F m ρ) n f ↔ @ACob K (fld F) _ _ _ _ m ρ n f := by
  cases n with
  | zero => exact ⟨fun h => funext h, fun h g => congrFun h g⟩
  | succ n =>
    refine exists_congr fun h => and_congr (alg_iff F m ρ n h) ?_
    exact ⟨fun h' => funext fun g => (congrFun (cob_eq F m ρ n h) g).symm.trans (h' g),
      fun h' g => (congrFun (cob_eq F m ρ n h) g).trans (congrFun h' g)⟩

theorem icoc_iff (n : ℕ) (f : (Fin n → G.car) → V) :
    IsCocycle (toG F m ρ) n f ↔ @dd K (fld F) _ _ _ _ m ρ n f = 0 := by
  exact ⟨fun h' => funext fun g => (congrFun (cob_eq F m ρ n f) g).symm.trans (h' g),
      fun h' g => (congrFun (cob_eq F m ρ n f) g).trans (congrFun h' g)⟩

theorem sub_eq (n : ℕ) (a b : (Fin n → G.car) → V) :
    cochainSub (toG F m ρ) a b = a - b := by
  funext g
  exact (sub_eq_add_neg _ _).symm

theorem Cob.add {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} : ∀ {n} {f f' : (Fin n → G) → V}, Cob ρ n f →
    Cob ρ n f' → Cob ρ n (f + f')
  | 0, f, f', h, h' => by rw [show f = 0 from h, show f' = 0 from h']; exact add_zero _
  | n + 1, f, f', ⟨h, hh⟩, ⟨h', hh'⟩ => ⟨h + h', by rw [map_add, hh, hh']⟩

theorem icobs_iff (n : ℕ) (a b : (Fin n → G.car) → V) :
    IsCoboundary (toG F m ρ) n (cochainSub (toG F m ρ) a b) ↔ @Cob K (fld F) _ _ _ _ m ρ n (a - b) := by
  rw [← icob_iff, sub_eq]

theorem iacobs_iff (n : ℕ) (a b : (Fin n → G.car) → V) :
    IsAlgCoboundary (toG F m ρ) n (cochainSub (toG F m ρ) a b) ↔
      @ACob K (fld F) _ _ _ _ m ρ n (a - b) := by
  rw [← iacob_iff, sub_eq]

/-- underlying function of a cocycle -/
def vc {F : KField K} {m : @Module K V (fld F).toSemiring _}
    {ρ : @Representation K G.car V (fld F).toSemiring _ _ m} {n : ℕ}
    (a : Cocycle (toG F m ρ) n) : (Fin n → G.car) → V := a.1

theorem eqv_cob (n : ℕ) {a b : Cocycle (toG F m ρ) n}
    (h : Relation.EqvGen (fun a b : Cocycle (toG F m ρ) n =>
      IsCoboundary (toG F m ρ) n (cochainSub (toG F m ρ) a.1 b.1)) a b) :
    @Cob K (fld F) _ _ _ _ m ρ n (vc a - vc b) := by
  letI := fld F
  induction h with
  | rel x y h => exact (icobs_iff F m ρ n _ _).1 h
  | refl x =>
    rw [sub_self]
    cases n with
    | zero => rfl
    | succ n => exact ⟨0, map_zero _⟩
  | symm x y _ h =>
    have := h.neg
    rwa [neg_sub] at this
  | trans x y z _ _ h1 h2 =>
    have := h1.add h2
    rwa [sub_add_sub_cancel] at this

theorem good_of_strong (h : IsStronglyAlgGood F G) : letI := fld F; Good K G.car := by
  letI := fld F
  intro V _ _ n f hf
  let R := toG F _ (rI K G.car V)
  have hR : IsLocallyFinite R := (lf_iff F _ _).2 LF_rI
  obtain ⟨x, hx⟩ := (h _ R hR (n + 1)).2 (Quot.mk _ ⟨f, (icoc_iff F _ _ _ _).2 hf⟩)
  induction x using Quot.ind with
  | _ a =>
    obtain ⟨u, hu⟩ := eqv_cob F _ _ _ (Quot.eqvGen_exact hx)
    obtain ⟨w, hw⟩ := alg_ex ((alg_iff F _ _ _ _).1 a.2.1) ((icoc_iff F _ _ _ _).1 a.2.2)
    refine ⟨w - u, ?_⟩
    rw [map_sub, hw, hu]
    exact sub_sub_cancel (vc ⟨a.1, a.2.2⟩) f

theorem strong_of_good' (hG : letI := fld F; Good K G.car)
    (hR : IsLocallyFinite (toG F m ρ)) (n : ℕ) : IsBijective (compMap (toG F m ρ) n) := by
  letI := fld F
  have hρ : LF ρ := (lf_iff F _ _).1 hR
  obtain ⟨hS, hI⟩ := sur_inj hG n
  constructor
  · intro x y hxy
    induction x using Quot.ind with
    | _ a =>
    induction y using Quot.ind with
    | _ b =>
    have h1 := eqv_cob F _ _ _ (Quot.eqvGen_exact hxy)
    refine Quot.sound ?_
    refine (iacobs_iff F m ρ n _ _).2 ?_
    exact hI V ρ hρ _ (Submodule.sub_mem _ ((alg_iff F _ _ _ _).1 a.2.1)
      ((alg_iff F _ _ _ _).1 b.2.1)) h1
  · intro y
    induction y using Quot.ind with
    | _ c =>
    obtain ⟨z, hz, hz0, hzc⟩ := hS V ρ hρ (vc c) ((icoc_iff F _ _ _ _).1 c.2)
    refine ⟨Quot.mk _ ⟨z, (alg_iff F _ _ _ _).2 hz, (icoc_iff F _ _ _ _).2 hz0⟩, ?_⟩
    refine Quot.sound ?_
    refine (icobs_iff F m ρ n _ _).2 ?_
    have := hzc.neg
    rw [neg_sub] at this
    exact this

theorem strong_of_good (hG : letI := fld F; Good K G.car) : IsStronglyAlgGood F G :=
  fun M R hR n => @strong_of_good' K F G M (mGrp R) (mMod R) (rho F R) hG hR n

end

theorem fin_lf {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (h : IsFinDim R) :
    IsLocallyFinite R := by
  obtain ⟨d, e, coord, h1, _⟩ := h
  exact fun v => ⟨d, e, ⟨coord v, h1 v⟩, fun g j => ⟨coord _, h1 _⟩⟩

theorem strong_alg {K : Type} {F : KField K} {G : Grp} (h : IsStronglyAlgGood F G) :
    IsAlgebraicallyGood F G := fun M R hR => h M R (fin_lf R hR)

end
end OMA.X422

namespace OMA.X422
noncomputable section

section FinIdx
variable {k : Type} [Field k] {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module k V]

theorem good_of_subsingleton [Subsingleton G] : Good k G := by
  intro V _ _ n
  have htop : ∀ φ : G → V, φ ∈ IR k G V := by
    intro φ
    have : ∀ g (ψ : G → V), rT k G V g ψ = ψ := by
      intro g ψ; funext x; rw [rT_apply]; exact congrArg _ (Subsingleton.elim _ _)
    exact mem_IR_of (W := Submodule.span k {φ}) (fun g ψ h => by rw [this]; exact h)
      (Submodule.subset_span rfl)
  exact (ex_rT (k := k) (G := G) (V := V) n).congr
    (LinearEquiv.ofBijective (LinearMap.codRestrict (IR k G V) LinearMap.id htop)
      ⟨fun a b h => congrArg Subtype.val h, fun b => ⟨b.1, rfl⟩⟩) (fun _ _ => rfl)

theorem IR_ind (S : Subgroup G) {m : ℕ} (t : Fin m → G) (ht : ∀ g, ∃ i, g * (t i)⁻¹ ∈ S)
    (φ : G → V) (h : ∀ i, (fun s : S => φ (s * t i)) ∈ IR k S V) : φ ∈ IR k G V := by
  choose W h1 h2 h3 using h
  let U : Submodule k (S → V) := ⨆ i, W i
  have hU : ∀ g, ∀ ψ ∈ U, rT k S V g ψ ∈ U := by
    intro g ψ hψ
    induction hψ using Submodule.iSup_induction' with
    | mem i x hx => exact Submodule.mem_iSup_of_mem i (h3 i g x hx)
    | zero => rw [map_zero]; exact U.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
  let L : (G → V) →ₗ[k] (Fin m → (S → V)) :=
    { toFun := fun φ i s => φ (s * t i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let X : Submodule k (G → V) := (Submodule.pi Set.univ fun _ => U).comap L
  have hX : ∀ φ, φ ∈ X ↔ ∀ i, (fun s : S => φ (s * t i)) ∈ U := by
    intro φ; simp [X, L, Submodule.mem_pi]
  have : FiniteDimensional k X := by
    refine Module.Finite.of_injective
      (LinearMap.pi (fun i => LinearMap.codRestrict U ((LinearMap.proj i).comp (L.comp X.subtype))
        (fun x => (hX _).1 x.2 i)) : X →ₗ[k] (Fin m → U)) ?_
    intro a b hab
    apply Subtype.ext
    funext g
    obtain ⟨i, hi⟩ := ht g
    have := congrFun (congrArg Subtype.val (congrFun hab i)) ⟨_, hi⟩
    have h4 : (a : G → V) (g * (t i)⁻¹ * t i) = (b : G → V) (g * (t i)⁻¹ * t i) := this
    simpa using h4
  refine mem_IR_of (W := X) ?_ ((hX φ).2 fun i => Submodule.mem_iSup_of_mem i (h2 i))
  intro g ψ hψ
  rw [hX] at hψ ⊢
  intro i
  obtain ⟨j, hj⟩ := ht (t i * g)
  convert hU ⟨_, hj⟩ _ (hψ j) using 1
  funext s
  simp [mul_assoc]

theorem IR_res (S : Subgroup G) {φ : G → V} (hφ : φ ∈ IR k G V) (x : G) :
    (fun s : S => φ (s * x)) ∈ IR k S V :=
  IR_map (H := S)
    { toFun := fun (φ : G → V) (s : S) => φ s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } S.subtype (fun _ _ => rfl) (IR_stable x φ hφ)

theorem good_finite_index (S : Subgroup G) {m : ℕ} (t : Fin m → G)
    (ht : ∀ g, ∃ i, g * (t i)⁻¹ ∈ S) (hS : Good k S) : Good k G := by
  intro V _ _ n
  have h1 : Ex (V := Representation.coindV S.subtype (rI k S V))
      (Representation.coind S.subtype (rI k S V)) n := by
    rw [ex_iff]
    exact ((ex_iff _ _).1 (hS V n)).of_iso (groupCohomology.coindIso (Rep.of (rI k S V)) (n + 1))
  let L : IR k G V →ₗ[k] Representation.coindV S.subtype (rI k S V) :=
    { toFun := fun φ => ⟨fun x => ⟨fun s => φ.1 (s * x), IR_res S φ.2 x⟩, by
        intro g h
        apply Subtype.ext
        funext s
        show φ.1 (s * (g * h)) = φ.1 ((s * g : S) * h)
        simp [mul_assoc]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro a b hab
      apply Subtype.ext
      funext x
      have h2 : (L a).1 x = (L b).1 x := by rw [hab]
      have h3 := congrFun (congrArg Subtype.val h2) 1
      have h4 : a.1 ((1 : S) * x) = b.1 ((1 : S) * x) := h3
      simpa using h4
    · intro Φ
      have hΦ : ∀ (s : S) (x : G), (Φ.1 (s * x)).1 1 = (Φ.1 x).1 s := by
        intro s x
        have h2 := congrFun (congrArg Subtype.val (Φ.2 s x)) 1
        refine h2.trans ?_
        show (Φ.1 x).1 (1 * s) = _
        rw [one_mul]
      refine ⟨⟨fun x => (Φ.1 x).1 1, IR_ind S t ht _ fun i => ?_⟩, ?_⟩
      · simp only [hΦ]
        exact (Φ.1 (t i)).2
      · apply Subtype.ext
        funext x
        apply Subtype.ext
        funext s
        exact hΦ s x
  let e := LinearEquiv.ofBijective L hL
  refine h1.congr e.symm fun g v => ?_
  obtain ⟨φ, rfl⟩ := e.surjective v
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  funext x
  apply Subtype.ext
  funext s
  show φ.1 (s * (x * g)) = φ.1 (s * x * g)
  rw [mul_assoc]

end FinIdx
end
end OMA.X422

namespace OMA.X422
noncomputable section

section Low
variable {k : Type} [Field k] {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module k V]

theorem dd0 (ρ : Representation k G V) (f : (Fin 0 → G) → V) (g : Fin 1 → G) :
    dd ρ 0 f g = ρ (g 0) (f default) - f default := by
  rw [dd_apply]
  simp [Subsingleton.elim _ (default : Fin 0 → G), sub_eq_add_neg]

theorem dd1 (ρ : Representation k G V) (f : (Fin 1 → G) → V) (x y : G) :
    dd ρ 1 f ![x, y] = ρ x (f fun _ => y) - f (fun _ => x * y) + f (fun _ => x) := by
  rw [dd_apply]
  have e1 : (fun i : Fin 1 => (![x, y] : Fin 2 → G) i.succ) = fun _ => y := by
    funext i; fin_cases i; rfl
  have e2 : Fin.contractNth (0 : Fin 2) (· * ·) (![x, y] : Fin 2 → G) = fun _ => x * y := by
    funext i; fin_cases i; rfl
  have e3 : Fin.contractNth (1 : Fin 2) (· * ·) (![x, y] : Fin 2 → G) = fun _ => x := by
    funext i; fin_cases i; rfl
  rw [Fin.sum_univ_two, e1, e2, e3]
  simp
  abel

def IsC (ρ : Representation k G V) (c : G → V) : Prop := ∀ x y, c (x * y) = c x + ρ x (c y)

theorem isC_of (ρ : Representation k G V) {f : (Fin 1 → G) → V} (hf : dd ρ 1 f = 0) :
    IsC ρ (fun x => f fun _ => x) := by
  intro x y
  have := congrFun hf ![x, y]
  rw [dd1, Pi.zero_apply] at this
  beta_reduce
  rw [← sub_eq_zero, ← neg_eq_zero, ← this]
  abel

theorem dd_of_isC (ρ : Representation k G V) {c : G → V} (hc : IsC ρ c) :
    dd ρ 1 (fun g => c (g 0)) = 0 := by
  funext g
  have : g = ![g 0, g 1] := by funext i; fin_cases i <;> rfl
  rw [this, dd1]
  simp only [hc (g 0) (g 1)]
  simp

theorem ex0_iff (ρ : Representation k G V) :
    Ex ρ 0 ↔ ∀ c, IsC ρ c → ∃ v, ∀ x, c x = ρ x v - v := by
  constructor
  · intro h c hc
    obtain ⟨u, hu⟩ := h (fun g => c (g 0)) (dd_of_isC ρ hc)
    refine ⟨u default, fun x => ?_⟩
    have := congrFun hu fun _ => x
    rw [dd0] at this
    exact this.symm
  · intro h f hf
    obtain ⟨v, hv⟩ := h _ (isC_of ρ hf)
    refine ⟨fun _ => v, ?_⟩
    funext g
    rw [dd0, ← hv]
    congr 1
    funext i; fin_cases i; rfl

theorem IsC.one {ρ : Representation k G V} {c : G → V} (hc : IsC ρ c) : c 1 = 0 := by
  have := hc 1 1
  rw [map_one, mul_one] at this
  simpa using this

theorem IsC.inv {ρ : Representation k G V} {c : G → V} (hc : IsC ρ c) (x : G) :
    c x⁻¹ = - ρ x⁻¹ (c x) := by
  have := hc x⁻¹ x
  rw [inv_mul_cancel, hc.one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem range_stable' (ρ : Representation k G V) :
    ∀ g, ∀ v ∈ LinearMap.range (orb ρ), rT k G V g v ∈ LinearMap.range (orb ρ) := by
  rintro g _ ⟨v, rfl⟩
  exact ⟨ρ g v, orb_equiv ρ g v⟩

theorem ses_all (ρ : Representation k G V) :
    SES ρ (rT k G V) (quoR (rT k G V) _ (range_stable' ρ)) (orb ρ)
      (LinearMap.range (orb ρ)).mkQ where
  hi := orb_equiv ρ
  hp := fun _ _ => rfl
  inj := by
    intro a b hab
    have := congrFun hab 1
    simpa [orb] using this
  surj := Submodule.mkQ_surjective _
  exact := fun c hc => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    exact hc
  zero := fun a => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨a, rfl⟩

end Low

section Free
variable {k : Type} [Field k] {X : Type}
variable {V : Type} [AddCommGroup V] [Module k V]
variable {W : Type} [AddCommGroup W] [Module k W]

theorem free_lift (ρ : Representation k (FreeGroup X) V) (σ : Representation k (FreeGroup X) W)
    (p : V →ₗ[k] W) (hp : ∀ g v, p (ρ g v) = σ g (p v)) (hs : Function.Surjective p)
    (c : FreeGroup X → W) (hc : IsC σ c) :
    ∃ c' : FreeGroup X → V, IsC ρ c' ∧ ∀ w, p (c' w) = c w := by
  choose a ha using fun x => hs (c (FreeGroup.of x))
  have hinv : ∀ g v, ρ g⁻¹ (ρ g v) = v := fun g v => by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  have hinv' : ∀ g v, ρ g (ρ g⁻¹ v) = v := fun g v => by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  let T : FreeGroup X →* Equiv.Perm V := FreeGroup.lift fun x =>
    { toFun := fun v => ρ (FreeGroup.of x) v + a x
      invFun := fun v => ρ (FreeGroup.of x)⁻¹ (v - a x)
      left_inv := fun v => by simp [hinv]
      right_inv := fun v => by beta_reduce; rw [hinv']; simp }
  have hT : ∀ w, (∀ v, T w v = ρ w v + T w 0) ∧ p (T w 0) = c w := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simp [hc.one]
    | of x =>
      have : ∀ v, T (FreeGroup.of x) v = ρ (FreeGroup.of x) v + a x := by
        intro v; simp [T]
      exact ⟨fun v => by rw [this, this, map_zero, zero_add], by rw [this, map_zero, zero_add, ha]⟩
    | inv_of x h =>
      have h1 : ∀ u, T (FreeGroup.of x)⁻¹ u =
          ρ (FreeGroup.of x)⁻¹ u - ρ (FreeGroup.of x)⁻¹ (T (FreeGroup.of x) 0) := by
        intro u
        rw [map_inv, Equiv.Perm.inv_eq_iff_eq, h.1, map_sub, hinv', hinv']
        abel
      refine ⟨fun v => by rw [h1, h1 0, map_zero (ρ _)]; abel, ?_⟩
      rw [h1, map_zero, zero_sub, map_neg, hp, h.2, hc.inv]
    | mul x y hx hy =>
      have h1 : ∀ u, T (x * y) u = ρ (x * y) u + (ρ x (T y 0) + T x 0) := by
        intro u
        rw [map_mul, Equiv.Perm.mul_apply, hx.1, hy.1, map_add, map_mul]
        simp [add_assoc]
      refine ⟨fun v => by rw [h1, h1 0, map_zero (ρ (x * y)), zero_add], ?_⟩
      rw [h1, map_zero, zero_add, map_add, hp, hy.2, hx.2, hc, add_comm]
  refine ⟨fun w => T w 0, fun x y => ?_, fun w => (hT w).2⟩
  beta_reduce
  rw [map_mul, Equiv.Perm.mul_apply, (hT x).1, add_comm]

theorem free_ex (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module k V]
    (ρ : Representation k (FreeGroup X) V), Ex ρ (n + 1) := by
  induction n with
  | zero =>
    intro V _ _ ρ f hf
    have S := ses_all ρ
    obtain ⟨h, hh⟩ := ex_rT (k := k) (G := FreeGroup X) (V := V) 1 (fun g => orb ρ (f g)) (by
      rw [dd_map ρ _ _ S.hi, hf]; funext g; simp)
    have h1 := isC_of (quoR (rT k (FreeGroup X) V) _ (range_stable' ρ))
      (f := fun g => (LinearMap.range (orb ρ)).mkQ (h g)) (by
        rw [dd_map _ _ _ S.hp, hh]; funext g; exact S.zero _)
    obtain ⟨c, hc, hcp⟩ := free_lift _ _ _ S.hp S.surj _ h1
    obtain ⟨a, ha⟩ := S.factor (h - fun g => c (g 0)) (by
      intro g
      simp only [Pi.sub_apply, map_sub, hcp]
      rw [sub_eq_zero]
      congr 2
      funext i; fin_cases i; rfl)
    refine ⟨a, ?_⟩
    have h2 := dd_map ρ _ _ S.hi 1 a
    rw [show (fun g => orb ρ (a g)) = h - fun g => c (g 0) from funext ha, map_sub, hh,
      dd_of_isC _ hc, sub_zero] at h2
    funext g
    exact (S.inj (congrFun h2 g)).symm
  | succ n ih =>
    intro V _ _ ρ
    exact (ses_all ρ).left (ih _ _) (ex_rT _)

end Free

section HS
variable {k : Type} [Field k] {E N Q : Type} [Group E] [Group N] [Group Q]
variable (i : N →* E) (π : E →* Q) (s : Q →* E)

/-- split extension data -/
structure Spl : Prop where
  sec : ∀ q, π (s q) = q
  ker : ∀ x, π x = 1 → ∃ w, i w = x
  zero : ∀ w, π (i w) = 1
  inj : Function.Injective i

variable {i π s}
variable {V : Type} [AddCommGroup V] [Module k V]
variable {W : Type} [AddCommGroup W] [Module k W]
variable {U : Type} [AddCommGroup U] [Module k U]

/-- the normal component of an element -/
def Spl.wd (H : Spl i π s) (x : E) : N := (H.ker ((s (π x))⁻¹ * x) (by simp [H.sec])).choose

theorem Spl.wd_spec (H : Spl i π s) (x : E) : s (π x) * i (H.wd x) = x := by
  rw [Spl.wd, (H.ker ((s (π x))⁻¹ * x) (by simp [H.sec])).choose_spec]; simp

theorem Spl.wd_eq (H : Spl i π s) (q : Q) (w : N) : H.wd (s q * i w) = w := by
  apply H.inj
  have := H.wd_spec (s q * i w)
  rw [map_mul, H.sec, H.zero, mul_one] at this
  exact mul_left_cancel this

/-- conjugation -/
def Spl.th (H : Spl i π s) (x : E) (w : N) : N :=
  (H.ker (x⁻¹ * i w * x) (by simp [H.zero])).choose

theorem Spl.th_spec (H : Spl i π s) (x : E) (w : N) : x * i (H.th x w) = i w * x := by
  rw [Spl.th, (H.ker (x⁻¹ * i w * x) (by simp [H.zero])).choose_spec]; group

/-- invariants of the normal subgroup -/
def invV (i : N →* E) (ρ : Representation k E V) : Submodule k V where
  carrier := {v | ∀ w, ρ (i w) v = v}
  zero_mem' := fun w => map_zero _
  add_mem' := fun ha hb w => by rw [map_add, ha w, hb w]
  smul_mem' := fun c a ha w => by rw [map_smul, ha w]

theorem mul_ap (ρ : Representation k E V) (x y : E) (v : V) : ρ (x * y) v = ρ x (ρ y v) := by
  rw [map_mul]; rfl

theorem inv_stable (H : Spl i π s) (ρ : Representation k E V) (x : E) (v : V)
    (hv : v ∈ invV i ρ) : ρ x v ∈ invV i ρ := by
  intro w
  rw [← mul_ap, ← H.th_spec, mul_ap, hv]

def invQ (H : Spl i π s) (ρ : Representation k E V) : Representation k Q (invV i ρ) :=
  subR (ρ.comp s) (invV i ρ) (fun q v hv => inv_stable H ρ (s q) v hv)

theorem SES.comp {ρA : Representation k E V} {ρC : Representation k E W}
    {ρB : Representation k E U} {ι : V →ₗ[k] W} {p : W →ₗ[k] U} (S : SES ρA ρC ρB ι p)
    (j : N →* E) : SES (ρA.comp j) (ρC.comp j) (ρB.comp j) ι p :=
  ⟨fun g => S.hi (j g), fun g => S.hp (j g), S.inj, S.surj, S.exact, S.zero⟩

theorem inv_map {ρA : Representation k E V} {ρC : Representation k E W} (ι : V →ₗ[k] W)
    (hi : ∀ g v, ι (ρA g v) = ρC g (ι v)) : ∀ v ∈ invV i ρA, ι v ∈ invV i ρC := by
  intro v hv w
  rw [← hi, hv]

theorem SES.inv (H : Spl i π s) {ρA : Representation k E V} {ρC : Representation k E W}
    {ρB : Representation k E U} {ι : V →ₗ[k] W} {p : W →ₗ[k] U} (S : SES ρA ρC ρB ι p)
    (h1 : Ex (ρA.comp i) 0) :
    SES (invQ H ρA) (invQ H ρC) (invQ H ρB) (ι.restrict (inv_map ι S.hi))
      (p.restrict (inv_map p S.hp)) where
  hi := fun g v => Subtype.ext (S.hi _ _)
  hp := fun g v => Subtype.ext (S.hp _ _)
  inj := fun a b h => Subtype.ext (S.inj (congrArg Subtype.val h))
  zero := fun a => Subtype.ext (S.zero _)
  exact := by
    rintro ⟨c, hc⟩ h
    obtain ⟨a, rfl⟩ := S.exact c (congrArg Subtype.val h)
    exact ⟨⟨a, fun w => S.inj (by rw [S.hi, hc])⟩, rfl⟩
  surj := by
    rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := S.surj b
    obtain ⟨a, ha⟩ := S.factor (fun w => ρC (i w) c - c) (fun w => by
      rw [map_sub, S.hp, hb, sub_self])
    rw [ex0_iff] at h1
    obtain ⟨v, hv⟩ := h1 a (by
      intro x y
      apply S.inj
      rw [map_add, ha, ha]
      show _ = _ + ι (ρA (i x) (a y))
      rw [S.hi, ha, map_mul, map_mul, map_sub]
      show ρC (i x) (ρC (i y) c) - c = _
      abel)
    refine ⟨⟨c - ι v, fun w => ?_⟩, Subtype.ext ?_⟩
    · have h3 : ι (ρA (i w) v - v) = ρC (i w) c - c := by
        rw [← ha w, hv w]; rfl
      rw [map_sub, S.hi] at h3
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub, h3]
    · show p (c - ι v) = p c
      rw [map_sub, S.zero, sub_zero]

theorem ex_rT_N (H : Spl i π s) (n : ℕ) : Ex ((rT k E V).comp i) n := by
  let L : (E → V) →ₗ[k] (N → (Q → V)) :=
    { toFun := fun φ w q => φ (s q * i w)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro a b h
      funext x
      have := congrFun (congrFun h (H.wd x)) (π x)
      have h2 : a (s (π x) * i (H.wd x)) = b (s (π x) * i (H.wd x)) := this
      rwa [H.wd_spec] at h2
    · intro ψ
      refine ⟨fun x => ψ (H.wd x) (π x), ?_⟩
      funext w q
      show ψ (H.wd (s q * i w)) (π (s q * i w)) = ψ w q
      rw [H.wd_eq, map_mul, H.sec, H.zero, mul_one]
  let e := LinearEquiv.ofBijective L hL
  refine (ex_rT (k := k) (G := N) (V := Q → V) n).congr e.symm fun g v => ?_
  obtain ⟨φ, rfl⟩ := e.surjective v
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  funext w q
  show φ (s q * i (w * g)) = φ (s q * i w * i g)
  rw [map_mul, mul_assoc]

theorem inv_rT (φ : E → V) (h : φ ∈ invV i (rT k E V)) (x : E) (w : N) : φ (x * i w) = φ x :=
  congrFun (h w) x

theorem ex_rT_Q (H : Spl i π s) (n : ℕ) : Ex (invQ H (rT k E V)) n := by
  let L : invV i (rT k E V) →ₗ[k] (Q → V) :=
    { toFun := fun φ q => φ.1 (s q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro a b h
      apply Subtype.ext
      funext x
      have h2 : a.1 (s (π x)) = b.1 (s (π x)) := congrFun h (π x)
      rwa [← inv_rT _ a.2 _ (H.wd x), ← inv_rT _ b.2 _ (H.wd x), H.wd_spec] at h2
    · intro ψ
      refine ⟨⟨fun x => ψ (π x), fun w => ?_⟩, ?_⟩
      · funext x
        show ψ (π (x * i w)) = _
        rw [map_mul, H.zero, mul_one]
      · funext q
        show ψ (π (s q)) = _
        rw [H.sec]
  let e := LinearEquiv.ofBijective L hL
  refine (ex_rT (k := k) (G := Q) (V := V) n).congr e.symm fun g v => ?_
  obtain ⟨φ, rfl⟩ := e.surjective v
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  funext q
  show φ.1 (s (q * g)) = φ.1 (s q * s g)
  rw [map_mul]

theorem hs (H : Spl i π s) (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module k V]
    (ρ : Representation k E V), (∀ q, Ex (ρ.comp i) q) → (∀ q, Ex (invQ H ρ) q) → Ex ρ n := by
  induction n with
  | zero =>
    intro V _ _ ρ h1 h2
    rw [ex0_iff]
    intro c hc
    obtain ⟨v, hv⟩ := (ex0_iff _).1 (h1 0) (fun w => c (i w)) (fun x y => by
      beta_reduce; rw [map_mul, hc]; rfl)
    have hv' : ∀ w, c (i w) = ρ (i w) v - v := hv
    let c' : E → V := fun x => c x - (ρ x v - v)
    have hc' : IsC ρ c' := by
      intro x y
      simp only [c', hc x y, mul_ap, map_sub]
      abel
    have hN : ∀ w, c' (i w) = 0 := fun w => by simp only [c', hv', sub_self]
    have hR : ∀ x w, c' (x * i w) = c' x := fun x w => by rw [hc', hN, map_zero, add_zero]
    have hL : ∀ x w, c' (i w * x) = ρ (i w) (c' x) := fun x w => by rw [hc', hN, zero_add]
    have hI : ∀ x, c' x ∈ invV i ρ := by
      intro x w
      rw [← hL, ← H.th_spec, hR]
    obtain ⟨u, hu⟩ := (ex0_iff _).1 (h2 0) (fun q => ⟨c' (s q), hI _⟩) (fun x y => by
      apply Subtype.ext
      show c' (s (x * y)) = c' (s x) + ρ (s x) (c' (s y))
      rw [map_mul, hc'])
    refine ⟨u.1 + v, fun x => ?_⟩
    have h3 : c' (s (π x)) = ρ (s (π x)) u.1 - u.1 := congrArg Subtype.val (hu (π x))
    have h4 : c' x = ρ x u.1 - u.1 := by
      rw [← H.wd_spec x, hR, h3, mul_ap, u.2]
    rw [map_add, ← sub_eq_zero]
    rw [← sub_eq_zero] at h4
    rw [← h4]
    simp only [c']
    abel
  | succ n ih =>
    intro V _ _ ρ h1 h2
    have S := ses_all ρ
    refine S.left (ih _ _ (fun q => ?_) (fun q => ?_)) (ex_rT _)
    · exact (S.comp i).right (ex_rT_N H q) (h1 (q + 1))
    · exact (S.inv H (h1 0)).right (ex_rT_Q H q) (h2 (q + 1))

end HS
end
end OMA.X422

namespace OMA.X422
noncomputable section

section T4
variable {k : Type} [Field k] {E Q X : Type} [Group E] [Group Q] [Finite X]
variable {i : FreeGroup X →* E} {π : E →* Q} {s : Q →* E}
variable {V : Type} [AddCommGroup V] [Module k V]

omit [Finite X] in
theorem isC_mem {A : Type} [AddCommGroup A] [Module k A]
    (ρ : Representation k (FreeGroup X) A) {c : FreeGroup X → A} (hc : IsC ρ c) (W : Submodule k A)
    (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) (h : ∀ x, c (FreeGroup.of x) ∈ W) : ∀ w, c w ∈ W := by
  intro w
  induction w using FreeGroup.induction_on with
  | C1 => rw [hc.one]; exact W.zero_mem
  | of x => exact h x
  | inv_of x h => rw [hc.inv]; exact W.neg_mem (hW _ _ h)
  | mul x y hx hy => rw [hc]; exact W.add_mem hx (hW _ _ hy)

omit [Finite X] in
theorem isC_ext {A : Type} [AddCommGroup A] [Module k A]
    (ρ : Representation k (FreeGroup X) A) {c c' : FreeGroup X → A} (hc : IsC ρ c) (hc' : IsC ρ c')
    (h : ∀ x, c (FreeGroup.of x) = c' (FreeGroup.of x)) : c = c' := by
  funext w
  induction w using FreeGroup.induction_on with
  | C1 => rw [hc.one, hc'.one]
  | of x => exact h x
  | inv_of x h => rw [hc.inv, hc'.inv, h]
  | mul x y hx hy => rw [hc, hc', hx, hy]

/-- Every cocycle of the free group in representative functions of `E` is a coboundary. -/
theorem h1_rep (H : Spl i π s) : Ex ((rI k E V).comp i) 0 := by
  rw [ex0_iff]
  intro c hc
  -- a finite dimensional stable subspace containing all values
  obtain ⟨W, hWf, hWs, hWc⟩ : ∃ W : Submodule k (E → V), FiniteDimensional k W ∧
      (∀ g, ∀ ψ ∈ W, rT k E V g ψ ∈ W) ∧ ∀ w, (c w : E → V) ∈ W := by
    choose W h1 h2 h3 using fun x => (c (FreeGroup.of x)).2
    have hU : ∀ g, ∀ ψ ∈ ⨆ x, W x, rT k E V g ψ ∈ ⨆ x, W x := by
      intro g ψ hψ
      induction hψ using Submodule.iSup_induction' with
      | mem i x hx => exact Submodule.mem_iSup_of_mem i (h3 i g x hx)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    refine ⟨⨆ x, W x, inferInstance, hU, ?_⟩
    refine isC_mem ((rT k E V).comp i) (c := fun w => (c w : E → V)) ?_ _
      (fun g => hU (i g)) (fun x => Submodule.mem_iSup_of_mem x (h2 x))
    intro x y
    exact congrArg Subtype.val (hc x y)
  let Z : Submodule k (FreeGroup X → (E → V)) :=
    { carrier := {b | (∀ w, b w ∈ W) ∧ IsC ((rT k E V).comp i) b}
      zero_mem' := ⟨fun w => W.zero_mem, fun x y => by
        simp only [Pi.zero_apply, map_zero, add_zero]⟩
      add_mem' := by
        rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨fun w => W.add_mem (h1 w) (h3 w), fun x y => ?_⟩
        simp only [Pi.add_apply, map_add, h2 x y, h4 x y]
        abel
      smul_mem' := by
        rintro r a ⟨h1, h2⟩
        refine ⟨fun w => W.smul_mem r (h1 w), fun x y => ?_⟩
        simp only [Pi.smul_apply, map_smul, h2 x y, smul_add] }
  have hZf : FiniteDimensional k Z := by
    refine Module.Finite.of_injective
      ({ toFun := fun b x => ⟨b.1 (FreeGroup.of x), b.2.1 _⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Z →ₗ[k] (X → W)) ?_
    intro a b hab
    apply Subtype.ext
    exact isC_ext _ a.2.2 b.2.2 fun x => congrArg Subtype.val (congrFun hab x)
  let T : (FreeGroup X → (E → V)) →ₗ[k] (E → V) :=
    { toFun := fun b x => b (H.wd x) (s (π x))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcZ : (fun w => (c w : E → V)) ∈ Z := ⟨hWc, fun x y => congrArg Subtype.val (hc x y)⟩
  have hwd : ∀ x g, H.wd (x * g) = H.th (s (π g)) (H.wd x) * H.wd g := by
    intro x g
    have : x * g = s (π (x * g)) * i (H.th (s (π g)) (H.wd x) * H.wd g) := by
      rw [map_mul, map_mul, map_mul, mul_assoc, ← mul_assoc (s (π g)), H.th_spec, mul_assoc,
        H.wd_spec, ← mul_assoc, H.wd_spec]
    conv_lhs => rw [this]
    rw [H.wd_eq]
  have hstab : ∀ g, ∀ ψ ∈ Z.map T ⊔ W, rT k E V g ψ ∈ Z.map T ⊔ W := by
    intro g ψ hψ
    obtain ⟨_, ⟨b, hb, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.1 hψ
    rw [map_add]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (hWs g y hy))
    have key : rT k E V g (T b) = T (fun w => rT k E V (s (π g)) (b (H.th (s (π g)) w))) +
        rT k E V (s (π g)) (b (H.wd g)) := by
      funext x
      show b (H.wd (x * g)) (s (π (x * g))) =
        b (H.th (s (π g)) (H.wd x)) (s (π x) * s (π g)) + b (H.wd g) (x * s (π g))
      rw [hwd, hb.2]
      show b _ _ + b (H.wd g) (s (π (x * g)) * i _) = _
      rw [map_mul, map_mul, mul_assoc, H.th_spec, ← mul_assoc, H.wd_spec]
    rw [key]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, ⟨fun w => hWs _ _ (hb.1 _), ?_⟩, rfl⟩)
      (Submodule.mem_sup_right (hWs _ _ (hb.1 _)))
    intro x y
    have hth : H.th (s (π g)) (x * y) = H.th (s (π g)) x * H.th (s (π g)) y := by
      apply H.inj
      apply mul_left_cancel (a := s (π g))
      rw [H.th_spec, map_mul, map_mul, ← mul_assoc, H.th_spec, mul_assoc, mul_assoc, H.th_spec]
    funext z
    have h5 := congrFun (hb.2 (H.th (s (π g)) x) (H.th (s (π g)) y)) (z * s (π g))
    show b (H.th (s (π g)) (x * y)) (z * s (π g)) =
      b (H.th (s (π g)) x) (z * s (π g)) + b (H.th (s (π g)) y) (z * i x * s (π g))
    rw [hth]
    refine h5.trans ?_
    show _ + b (H.th (s (π g)) y) (z * s (π g) * i (H.th (s (π g)) x)) = _
    rw [mul_assoc, H.th_spec, ← mul_assoc]
  have hψ : T (fun w => (c w : E → V)) ∈ IR k E V :=
    mem_IR_of (W := Z.map T ⊔ W) hstab (Submodule.mem_sup_left ⟨_, hcZ, rfl⟩)
  refine ⟨⟨_, hψ⟩, fun w => ?_⟩
  apply Subtype.ext
  funext x
  show (c w : E → V) x = (c (H.wd (x * i w)) : E → V) (s (π (x * i w))) -
    (c (H.wd x) : E → V) (s (π x))
  have h1 : H.wd (x * i w) = H.wd x * w := by
    conv_lhs => rw [← H.wd_spec x, mul_assoc, ← map_mul]
    rw [H.wd_eq]
  rw [h1, map_mul, H.zero, mul_one, hc]
  show _ = (c (H.wd x) : E → V) (s (π x)) + (c w : E → V) (s (π x) * i (H.wd x)) - _
  rw [H.wd_spec]
  abel

theorem inv_rep (H : Spl i π s) (n : ℕ) (hQ : Ex (rI k Q V) n) : Ex (V := invV i (rI k E V)) (invQ H (rI k E V)) n := by
  let L : invV i (rI k E V) →ₗ[k] IR k Q V :=
    { toFun := fun φ => ⟨fun q => φ.1.1 (s q), IR_map (H := Q)
        { toFun := fun (φ : E → V) (q : Q) => φ (s q)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } s (fun h φ => by
            funext q
            show φ (s q * s h) = φ (s (q * h))
            rw [map_mul]) φ.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hin : ∀ (a : invV i (rI k E V)) (x : E), a.1.1 x = a.1.1 (s (π x)) := by
    intro a x
    have := congrFun (congrArg Subtype.val (a.2 (H.wd x))) (s (π x))
    have h2 : a.1.1 (s (π x) * i (H.wd x)) = a.1.1 (s (π x)) := this
    rwa [H.wd_spec] at h2
  have hL : Function.Bijective L := by
    constructor
    · intro a b h
      apply Subtype.ext
      apply Subtype.ext
      funext x
      rw [hin a, hin b]
      exact congrFun (congrArg Subtype.val h) (π x)
    · intro ψ
      refine ⟨⟨⟨fun x => ψ.1 (π x), IR_map (H := E)
        { toFun := fun (φ : Q → V) (x : E) => φ (π x)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } π (fun h φ => by
            funext q
            show φ (π q * π h) = φ (π (q * h))
            rw [map_mul]) ψ.2⟩, fun w => ?_⟩, ?_⟩
      · apply Subtype.ext
        funext x
        show ψ.1 (π (x * i w)) = ψ.1 (π x)
        rw [map_mul, H.zero, mul_one]
      · apply Subtype.ext
        funext q
        show ψ.1 (π (s q)) = _
        rw [H.sec]
  let e := LinearEquiv.ofBijective L hL
  refine hQ.congr e.symm fun g v => ?_
  obtain ⟨φ, rfl⟩ := e.surjective v
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  funext q
  show φ.1.1 (s (q * g)) = φ.1.1 (s q * s g)
  rw [map_mul]

/-- split extensions by finitely generated free groups -/
theorem good_split (H : Spl i π s) (hQ : Good k Q) : Good k E := by
  intro V _ _ n
  refine hs H n _ _ (fun q => ?_) (fun q => inv_rep H q (hQ V q))
  cases q with
  | zero => exact h1_rep H
  | succ q => exact free_ex q _ _

/-- transport along group isomorphisms -/
theorem good_iso {G G' : Type} [Group G] [Group G'] (e : G ≃* G') (h : Good k G) : Good k G' := by
  refine good_split (X := Empty) (i := 1) (π := e.symm.toMonoidHom) (s := e.toMonoidHom)
    ⟨fun q => by simp, fun x hx => ⟨1, ?_⟩, fun w => by simp, fun a b _ => ?_⟩ h
  · have : e.symm x = 1 := hx
    rw [map_one]
    exact (e.symm.map_eq_one_iff.1 this).symm
  · exact Subsingleton.elim a b

end T4
end
end OMA.X422

namespace OMA.X422
noncomputable section
open OMA.S_mo_335750

theorem part3 {K : Type} (F : KField K) (G : Grp) (H : Subgrp G) (hf : FiniteIndex H)
    (h : IsStronglyAlgGood F (SubgrpGrp H)) : IsStronglyAlgGood F G := by
  let _ := fld F
  apply strong_of_good
  have h1 : Good K (SubgrpGrp H).car := good_of_strong F h
  let S : Subgroup G.car :=
    { carrier := {x | H.mem x}
      mul_mem' := fun ha hb => H.mul_mem ha hb
      one_mem' := H.one_mem
      inv_mem' := fun ha => H.inv_mem ha }
  let e : (SubgrpGrp H).car ≃* S :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨m, reps, hr⟩ := hf
  exact good_finite_index S reps hr (good_iso e h1)

/-- the free group of the statement is Mathlib's free group -/
def feq (r : ℕ) : FreeGroup (Fin r) ≃* (FreeGrp r).car where
  toFun := Quot.map id (by
    rintro _ _ ⟨⟩
    simpa using FreeRel.cancel _ _ _ _)
  invFun := Quot.map id (by
    rintro _ _ ⟨l₁, l₂, a, b⟩
    simpa using FreeGroup.Red.Step.not (L₁ := l₁) (L₂ := l₂) (x := a) (b := b))
  left_inv := by rintro ⟨x⟩; rfl
  right_inv := by rintro ⟨x⟩; rfl
  map_mul' := by rintro ⟨x⟩ ⟨y⟩; rfl

theorem act_one' {Q N : Grp} (α : GrpAction Q N) (q : Q.car) : α.act q N.one = N.one := by
  have h : α.act q ((1 : N.car) * 1) = α.act q 1 * α.act q 1 := α.act_map_mul q 1 1
  rw [mul_one] at h
  exact left_eq_mul.1 h

theorem part4 {K : Type} (F : KField K) (r : ℕ) (Q : Grp) (α : GrpAction Q (FreeGrp r))
    (h : IsStronglyAlgGood F Q) : IsStronglyAlgGood F (SemiDirect (FreeGrp r) Q α) := by
  let _ := fld F
  apply strong_of_good
  have h1 : Good K Q.car := good_of_strong F h
  let i : FreeGroup (Fin r) →* (SemiDirect (FreeGrp r) Q α).car := MonoidHom.mk'
    (fun w => (feq r w, Q.one)) (fun a b => by
      refine Prod.ext ?_ (Q.one_mul _).symm
      show feq r (a * b) = feq r a * α.act Q.one (feq r b)
      rw [α.act_one, map_mul])
  let π : (SemiDirect (FreeGrp r) Q α).car →* Q.car := MonoidHom.mk' (fun x => x.2) (fun _ _ => rfl)
  let s : Q.car →* (SemiDirect (FreeGrp r) Q α).car := MonoidHom.mk'
    (fun q => ((FreeGrp r).one, q)) (fun a b => by
      refine Prod.ext ?_ rfl
      show (FreeGrp r).one = (FreeGrp r).mul (FreeGrp r).one (α.act a (FreeGrp r).one)
      rw [act_one', (FreeGrp r).one_mul])
  refine good_split (i := i) (π := π) (s := s) ⟨fun q => rfl, fun x hx => ?_, fun w => rfl, ?_⟩ h1
  · refine ⟨(feq r).symm x.1, Prod.ext ?_ ?_⟩
    · show feq r ((feq r).symm x.1) = x.1
      exact (feq r).apply_symm_apply _
    · exact Eq.symm hx
  · intro a b hab
    exact (feq r).injective (congrArg Prod.fst hab)

end
end OMA.X422

namespace OMA.X422
noncomputable section
open OMA.S_mo_335750

section Braid

abbrev Br (m : ℕ) : Type := (BraidGrp (m + 1)).car

/-- generators indexed by naturals -/
def sg (m : ℕ) (i : ℕ) : Br m :=
  if h : i < m then Quot.mk _ [((⟨i, h⟩ : Fin (m + 1 - 1)), true)] else 1

theorem sg_of_lt {m i : ℕ} (h : i < m) :
    sg m i = Quot.mk _ [((⟨i, h⟩ : Fin (m + 1 - 1)), true)] := dif_pos h

theorem sg_ge {m i : ℕ} (h : ¬ i < m) : sg m i = 1 := dif_neg h

theorem sg_comm (m i j : ℕ) (h : i + 2 ≤ j) : sg m i * sg m j = sg m j * sg m i := by
  by_cases hj : j < m
  · rw [sg_of_lt hj, sg_of_lt (by omega : i < m)]
    exact Quot.sound (BraidRel.farComm [] [] _ _ true h)
  · rw [sg_ge hj]; simp

theorem sg_braid (m i : ℕ) (h : i + 1 < m) :
    sg m i * sg m (i + 1) * sg m i = sg m (i + 1) * sg m i * sg m (i + 1) := by
  rw [sg_of_lt h, sg_of_lt (by omega : i < m)]
  exact Quot.sound (BraidRel.braid [] [] _ _ true rfl)

def mkB (m : ℕ) (w : List (SignedGen (Fin (m + 1 - 1)))) : Br m := Quot.mk _ w

theorem mkB_append (m : ℕ) (a b : List (SignedGen (Fin (m + 1 - 1)))) :
    mkB m (a ++ b) = mkB m a * mkB m b := rfl

theorem br_ind {m : ℕ} {p : Br m → Prop} (one : p 1) (gen : ∀ i < m, p (sg m i))
    (inv : ∀ a, p a → p a⁻¹) (mul : ∀ a b, p a → p b → p (a * b)) (b : Br m) : p b := by
  induction b using Quot.ind with
  | _ w =>
    induction w with
    | nil => exact one
    | cons s t ih =>
      change p (mkB m ([s] ++ t))
      rw [mkB_append]
      refine mul _ _ ?_ ih
      obtain ⟨⟨i, hi⟩, b⟩ := s
      have hi' : i < m := hi
      have hs := gen i hi'
      cases b with
      | true => rw [sg_of_lt hi'] at hs; exact hs
      | false =>
        have h2 := inv _ hs
        rw [sg_of_lt hi'] at h2
        exact h2

variable {H : Type} [Group H]

/-- value of a letter -/
def lv {m : ℕ} (f : ℕ → H) (s : SignedGen (Fin (m + 1 - 1))) : H :=
  if s.2 then f s.1.1 else (f s.1.1)⁻¹

theorem lv_cancel {m : ℕ} (f : ℕ → H) (a : Fin (m + 1 - 1)) (b : Bool) :
    lv f (a, b) * lv f (a, !b) = 1 := by
  cases b <;> simp [lv]

/-- universal property of the braid group -/
def bl (m : ℕ) (f : ℕ → H) (h1 : ∀ i j, i + 2 ≤ j → j < m → f i * f j = f j * f i)
    (h2 : ∀ i, i + 1 < m → f i * f (i + 1) * f i = f (i + 1) * f i * f (i + 1)) : Br m →* H where
  toFun := Quot.lift (fun w => (w.map (lv f)).prod) (by
    rintro _ _ (⟨l₁, l₂, a, b⟩ | ⟨l₁, l₂, i, j, b, h⟩ | ⟨l₁, l₂, i, j, b, h⟩)
    · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, lv_cancel]
    · have h3 := h1 i.1 j.1 h j.2
      have h4 : lv f (i, b) * lv f (j, b) = lv f (j, b) * lv f (i, b) := by
        cases b
        · simp only [lv]
          have := congrArg (·⁻¹) h3
          simpa using this.symm
        · simpa [lv] using h3
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, h4]
    · have h3 := h2 i.1 (by rw [h]; exact j.2)
      rw [h] at h3
      have h4 : lv f (i, b) * (lv f (j, b) * lv f (i, b)) =
          lv f (j, b) * (lv f (i, b) * lv f (j, b)) := by
        cases b
        · simp only [lv]
          have := congrArg (·⁻¹) h3
          simpa using this
        · simpa [lv, mul_assoc] using h3
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, h4])
  map_one' := rfl
  map_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    show ((x ++ y).map (lv f)).prod = (x.map (lv f)).prod * (y.map (lv f)).prod
    rw [List.map_append, List.prod_append]

theorem bl_sg (m : ℕ) (f : ℕ → H) (h1) (h2) {i : ℕ} (hi : i < m) : bl m f h1 h2 (sg m i) = f i := by
  rw [sg_of_lt hi]
  show ((([_] : List _).map (lv f)).prod) = f i
  simp [lv]

end Braid

section Theta
variable (m : ℕ)

abbrev Fr (m : ℕ) : Type := FreeGroup (Fin (m + 1))

def xg (k : ℕ) : Fr m := if h : k < m + 1 then FreeGroup.of ⟨k, h⟩ else 1

theorem xg_fin (k : Fin (m + 1)) : xg m k = FreeGroup.of k := dif_pos k.2

/-- generator images under the Artin action -/
def tv (j k : ℕ) : Fr m :=
  if k = j then xg m (j + 1) else if k = j + 1 then (xg m (j + 1))⁻¹ * xg m j * xg m (j + 1)
  else xg m k

def tv' (j k : ℕ) : Fr m :=
  if k = j then xg m j * xg m (j + 1) * (xg m j)⁻¹ else if k = j + 1 then xg m j
  else xg m k

def th0 (j : ℕ) : Fr m →* Fr m := FreeGroup.lift fun k => tv m j k
def th0' (j : ℕ) : Fr m →* Fr m := FreeGroup.lift fun k => tv' m j k

theorem th0_xg (j k : ℕ) (hj : j < m) : th0 m j (xg m k) = tv m j k := by
  by_cases hk : k < m + 1
  · rw [xg, dif_pos hk, th0, FreeGroup.lift_apply_of]
  · rw [xg, dif_neg hk, map_one, tv, if_neg (by omega), if_neg (by omega), xg, dif_neg hk]

theorem th0'_xg (j k : ℕ) (hj : j < m) : th0' m j (xg m k) = tv' m j k := by
  by_cases hk : k < m + 1
  · rw [xg, dif_pos hk, th0', FreeGroup.lift_apply_of]
  · rw [xg, dif_neg hk, map_one, tv', if_neg (by omega), if_neg (by omega), xg, dif_neg hk]

theorem fr_ext {H : Type} [Monoid H] {f g : Fr m →* H} (h : ∀ k, f (xg m k) = g (xg m k)) : f = g := by
  apply FreeGroup.ext_hom
  intro k
  rw [← xg_fin]; exact h k

def tha (j : ℕ) : MulAut (Fr m) :=
  if hj : j < m then
    { toFun := th0 m j
      invFun := th0' m j
      left_inv := fun w => by
        have : (th0' m j).comp (th0 m j) = MonoidHom.id _ := by
          apply fr_ext
          intro k
          rw [MonoidHom.comp_apply, th0_xg m j k hj, tv]
          split_ifs with h1 h2
          · subst h1; rw [th0'_xg m _ _ hj, tv', if_neg (by omega), if_pos rfl]; rfl
          · subst h2
            simp only [map_mul, map_inv, th0'_xg m _ _ hj, tv', if_true,
              if_neg (show ¬ j + 1 = j by omega), MonoidHom.id_apply]
            group
          · rw [th0'_xg m _ _ hj, tv', if_neg h1, if_neg h2]; rfl
        exact DFunLike.congr_fun this w
      right_inv := fun w => by
        have : (th0 m j).comp (th0' m j) = MonoidHom.id _ := by
          apply fr_ext
          intro k
          rw [MonoidHom.comp_apply, th0'_xg m j k hj, tv']
          split_ifs with h1 h2
          · subst h1
            simp only [map_mul, map_inv, th0_xg m _ _ hj, tv, if_true,
              if_neg (show ¬ k + 1 = k by omega), if_neg (show ¬ k = k + 1 by omega),
              MonoidHom.id_apply]
            group
          · subst h2; rw [th0_xg m _ _ hj, tv, if_pos rfl]; rfl
          · rw [th0_xg m _ _ hj, tv, if_neg h1, if_neg h2]; rfl
        exact DFunLike.congr_fun this w
      map_mul' := map_mul _ }
  else 1

theorem tha_xg (j k : ℕ) (hj : j < m) : tha m j (xg m k) = tv m j k := by
  rw [tha, dif_pos hj]; exact th0_xg m j k hj

theorem aut_ext {a b : MulAut (Fr m)} (h : ∀ k, a (xg m k) = b (xg m k)) : a = b := by
  have := fr_ext m (f := a.toMonoidHom) (g := b.toMonoidHom) h
  exact MulEquiv.ext fun x => DFunLike.congr_fun this x

theorem tha_comm (i j : ℕ) (h : i + 2 ≤ j) (hj : j < m) :
    tha m i * tha m j = tha m j * tha m i := by
  apply aut_ext
  intro k
  have hi : i < m := by omega
  rw [MulAut.mul_apply, MulAut.mul_apply, tha_xg m j k hj, tha_xg m i k hi]
  unfold tv
  split_ifs <;> try omega
  all_goals
    simp only [map_mul, map_inv, tha_xg m _ _ hj, tha_xg m _ _ hi]
    unfold tv
    split_ifs <;> first | rfl | omega

theorem tha_braid (i : ℕ) (h : i + 1 < m) :
    tha m i * tha m (i + 1) * tha m i = tha m (i + 1) * tha m i * tha m (i + 1) := by
  apply aut_ext
  intro k
  have hi : i < m := by omega
  simp only [MulAut.mul_apply]
  have e0 : tha m i (xg m i) = xg m (i + 1) := by rw [tha_xg m _ _ hi, tv, if_pos rfl]
  have e1 : tha m i (xg m (i + 1)) = (xg m (i + 1))⁻¹ * xg m i * xg m (i + 1) := by
    rw [tha_xg m _ _ hi, tv, if_neg (by omega), if_pos rfl]
  have e2 : tha m i (xg m (i + 2)) = xg m (i + 2) := by
    rw [tha_xg m _ _ hi, tv, if_neg (by omega), if_neg (by omega)]
  have f0 : tha m (i + 1) (xg m i) = xg m i := by
    rw [tha_xg m _ _ h, tv, if_neg (by omega), if_neg (by omega)]
  have f1 : tha m (i + 1) (xg m (i + 1)) = xg m (i + 2) := by rw [tha_xg m _ _ h, tv, if_pos rfl]
  have f2 : tha m (i + 1) (xg m (i + 2)) = (xg m (i + 2))⁻¹ * xg m (i + 1) * xg m (i + 2) := by
    rw [tha_xg m _ _ h, tv, if_neg (by omega), if_pos rfl]
  by_cases h0 : k = i
  · subst h0; simp only [e0, e1, e2, f0, f1, f2]
  by_cases h1 : k = i + 1
  · subst h1; simp only [map_mul, map_inv, e0, e1, e2, f0, f1, f2]
  by_cases h2 : k = i + 2
  · subst h2; simp only [map_mul, map_inv, e0, e1, e2, f0, f1, f2]; group
  have g1 : tha m i (xg m k) = xg m k := by rw [tha_xg m _ _ hi, tv, if_neg h0, if_neg h1]
  have g2 : tha m (i + 1) (xg m k) = xg m k := by rw [tha_xg m _ _ h, tv, if_neg h1, if_neg h2]
  simp only [g1, g2]

/-- the Artin representation -/
def Th : Br m →* MulAut (Fr m) := bl m (tha m) (tha_comm m) (tha_braid m)

theorem Th_sg {j : ℕ} (hj : j < m) : Th m (sg m j) = tha m j := bl_sg m _ _ _ hj

end Theta
end
end OMA.X422

namespace OMA.X422
noncomputable section
open OMA.S_mo_335750

section Geo
variable (m : ℕ)

abbrev sp (i : ℕ) : Br (m + 1) := sg (m + 1) i

def TT : ℕ → Br (m + 1)
  | 0 => 1
  | j + 1 => TT j * sp m (m - j)

theorem TT_lt (j : ℕ) : ∀ i, i + 1 < m + 1 - j → TT m j * sp m i = sp m i * TT m j := by
  induction j with
  | zero => intro i _; simp [TT]
  | succ j ih =>
    intro i hi
    rw [TT, mul_assoc, ← sg_comm (m + 1) i (m - j) (by omega), ← mul_assoc, ih i (by omega), mul_assoc]

theorem TT_gt (j : ℕ) : j ≤ m + 1 → ∀ i, m + 1 - j < i → i ≤ m →
    TT m j * sp m i = sp m (i - 1) * TT m j := by
  induction j with
  | zero => intro _ i h1 h2; omega
  | succ j ih =>
    intro hj i h1 h2
    rcases Nat.lt_or_ge (m - j + 1) i with h | h
    · rw [TT, mul_assoc, sg_comm (m + 1) (m - j) i (by omega), ← mul_assoc,
        ih (by omega) i (by omega) h2, mul_assoc]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have e1 : m - (j' + 1) = i' := by omega
      have e2 : m - j' = i' + 1 := by omega
      rw [TT, TT, e1, e2, Nat.add_sub_cancel]
      have h3 := sg_braid (m + 1) i' (by omega)
      have h4 := TT_lt m j' i' (by omega)
      calc TT m j' * sp m (i' + 1) * sp m i' * sp m (i' + 1)
          = TT m j' * (sp m (i' + 1) * sp m i' * sp m (i' + 1)) := by simp only [mul_assoc]
        _ = TT m j' * (sp m i' * sp m (i' + 1) * sp m i') := by rw [h3]
        _ = (TT m j' * sp m i') * (sp m (i' + 1) * sp m i') := by simp only [mul_assoc]
        _ = _ := by rw [h4]; simp only [mul_assoc]

def tt (k : ℕ) : Br (m + 1) := TT m (m + 1 - k)

theorem tt_top : tt m (m + 1) = 1 := by simp [tt, TT]

theorem tt_step {k : ℕ} (hk : k ≤ m) : tt m k = tt m (k + 1) * sp m k := by
  have e1 : m + 1 - k = (m - k) + 1 := by omega
  have e2 : m + 1 - (k + 1) = m - k := by omega
  have e3 : m - (m - k) = k := by omega
  rw [tt, tt, e1, e2, TT, e3]

theorem tt_lt {i k : ℕ} (h : i + 1 < k) (hk : k ≤ m + 1) : tt m k * sp m i = sp m i * tt m k :=
  TT_lt m _ i (by omega)

theorem tt_gt {i k : ℕ} (h : k < i) (hi : i ≤ m) : tt m k * sp m i = sp m (i - 1) * tt m k :=
  TT_gt m _ (by omega) i (by omega) hi

/-- the standard pure braid generators -/
def Ak (k : ℕ) : Br (m + 1) := tt m (k + 1) * (sp m k * sp m k) * (tt m (k + 1))⁻¹

theorem Ak_comm {j k : ℕ} (hj : j < m) (hk : k ≤ m) (h : j + 1 < k ∨ k < j) :
    sp m j * Ak m k = Ak m k * sp m j := by
  rcases h with h | h
  · have h1 : Commute (sp m j) (tt m (k + 1)) := (tt_lt m (by omega) (by omega)).symm
    have h2 : Commute (sp m j) (sp m k) := sg_comm _ _ _ (by omega)
    exact ((h1.mul_right (h2.mul_right h2)).mul_right h1.inv_right)
  · have h1 : tt m (k + 1) * sp m (j + 1) = sp m j * tt m (k + 1) :=
      tt_gt m (i := j + 1) (by omega) (by omega)
    have h2 : Commute (sp m (j + 1)) (sp m k * sp m k) := by
      have : Commute (sp m (j + 1)) (sp m k) := (sg_comm _ _ _ (by omega)).symm
      exact this.mul_right this
    have h3 : (tt m (k + 1))⁻¹ * sp m j = sp m (j + 1) * (tt m (k + 1))⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, mul_inv_cancel_right]
    calc sp m j * Ak m k = (sp m j * tt m (k + 1)) * (sp m k * sp m k) * (tt m (k + 1))⁻¹ := by
          simp only [Ak, mul_assoc]
      _ = tt m (k + 1) * (sp m (j + 1) * (sp m k * sp m k)) * (tt m (k + 1))⁻¹ := by
          rw [← h1]; simp only [mul_assoc]
      _ = tt m (k + 1) * (sp m k * sp m k) * (sp m (j + 1) * (tt m (k + 1))⁻¹) := by
          rw [h2.eq]; simp only [mul_assoc]
      _ = _ := by rw [← h3]; simp only [Ak, mul_assoc]

theorem grp1 {G : Type} [Group G] (a b u : G) (h : a * b * a = b * a * b) (hu : u * a = a * u) :
    a * (u * b * (a * a) * (u * b)⁻¹) = (u * (b * b) * u⁻¹) * a := by
  have hu' : u⁻¹ * a = a * u⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hu, mul_inv_cancel_right]
  have h1 : a * b * (a * a) = b * b * a * b := by
    calc a * b * (a * a) = (a * b * a) * a := by simp only [mul_assoc]
      _ = b * (a * b * a) := by 
                                conv_lhs => rw [h]
                                simp only [mul_assoc]
      _ = b * (b * a * b) := by rw [h]
      _ = _ := by simp only [mul_assoc]
  calc a * (u * b * (a * a) * (u * b)⁻¹) = (a * u) * (b * (a * a)) * (b⁻¹ * u⁻¹) := by
        simp only [mul_assoc, mul_inv_rev]
    _ = u * (a * b * (a * a)) * b⁻¹ * u⁻¹ := by rw [← hu]; simp only [mul_assoc]
    _ = u * (b * b) * (a * u⁻¹) := by rw [h1]; group
    _ = _ := by rw [← hu']; simp only [mul_assoc]

theorem grp2 {G : Type} [Group G] (a b u : G) (h : a * b * a = b * a * b) (hu : u * a = a * u) :
    a * (u * (b * b) * u⁻¹) =
      (u * (b * b) * u⁻¹)⁻¹ * (u * b * (a * a) * (u * b)⁻¹) * (u * (b * b) * u⁻¹) * a := by
  have hu' : u⁻¹ * a = a * u⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hu, mul_inv_cancel_right]
  have h1 : b * b * a * (b * b) = b * a * a * b * a := by
    calc b * b * a * (b * b) = b * (b * a * b) * b := by simp only [mul_assoc]
      _ = b * (a * b * a) * b := by rw [h]
      _ = b * a * (b * a * b) := by simp only [mul_assoc]
      _ = b * a * (a * b * a) := by rw [h]
      _ = _ := by simp only [mul_assoc]
  apply mul_left_cancel (a := u * (b * b) * u⁻¹)
  calc u * (b * b) * u⁻¹ * (a * (u * (b * b) * u⁻¹))
      = u * (b * b) * (u⁻¹ * a) * u * (b * b) * u⁻¹ := by simp only [mul_assoc]
    _ = u * (b * b * a * (b * b)) * u⁻¹ := by rw [hu']; group
    _ = u * (b * a * a * b) * (a * u⁻¹) := by rw [h1]; simp only [mul_assoc]
    _ = _ := by rw [← hu']; group

theorem Ak_eq {j : ℕ} (hj : j < m) :
    Ak m j = tt m (j + 2) * sp m (j + 1) * (sp m j * sp m j) * (tt m (j + 2) * sp m (j + 1))⁻¹ := by
  rw [Ak, tt_step m (by omega : j + 1 ≤ m)]

theorem Ak_step1 {j : ℕ} (hj : j < m) : sp m j * Ak m j = Ak m (j + 1) * sp m j := by
  rw [Ak_eq m hj, Ak]
  exact grp1 _ _ _ (sg_braid _ _ (by omega)) (tt_lt m (by omega) (by omega))

theorem Ak_step2 {j : ℕ} (hj : j < m) :
    sp m j * Ak m (j + 1) = (Ak m (j + 1))⁻¹ * Ak m j * Ak m (j + 1) * sp m j := by
  rw [Ak_eq m hj, Ak]
  exact grp2 _ _ _ (sg_braid _ _ (by omega)) (tt_lt m (by omega) (by omega))

/-- inclusion of braid groups -/
def io : Br m →* Br (m + 1) := bl m (sp m) (fun i j h _ => sg_comm _ i j h)
  (fun i h => sg_braid _ i (by omega))

theorem io_sg {i : ℕ} (hi : i < m) : io m (sg m i) = sp m i := bl_sg m _ _ _ hi

def fA : Fr m →* Br (m + 1) := FreeGroup.lift fun k => Ak m k

theorem fA_xg {k : ℕ} (hk : k ≤ m) : fA m (xg m k) = Ak m k := by
  rw [xg, dif_pos (by omega), fA, FreeGroup.lift_apply_of]

theorem fA_conj (g : Br m) : ∀ w, fA m (Th m g w) = io m g * fA m w * (io m g)⁻¹ := by
  induction g using br_ind with
  | one => intro w; simp
  | gen j hj =>
    have : (fA m).comp (Th m (sg m j)).toMonoidHom =
        (MulAut.conj (io m (sg m j))).toMonoidHom.comp (fA m) := by
      apply fr_ext
      intro k
      show fA m (Th m (sg m j) (xg m k)) = io m (sg m j) * fA m (xg m k) * (io m (sg m j))⁻¹
      rw [Th_sg m hj, tha_xg m _ _ hj, io_sg m hj, eq_mul_inv_iff_mul_eq, tv]
      by_cases hk : k ≤ m
      · split_ifs with h1 h2
        · subst h1
          rw [fA_xg m hk, fA_xg m (by omega), Ak_step1 m hj]
        · subst h2
          rw [map_mul, map_mul, map_inv, fA_xg m hk, fA_xg m (by omega), Ak_step2 m hj]
        · rw [fA_xg m hk, Ak_comm m hj hk (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), xg, dif_neg (by omega)]
        simp
    exact fun w => DFunLike.congr_fun this w
  | inv a ih =>
    intro w
    have h1 := ih (Th m a⁻¹ w)
    have h2 : Th m a (Th m a⁻¹ w) = w := by
      rw [map_inv]; exact MulAut.apply_inv_self _ _ _
    rw [h2] at h1
    rw [h1, map_inv (io m)]; group
  | mul a b ha hb =>
    intro w
    rw [map_mul, MulAut.mul_apply, ha, hb, map_mul]; group

abbrev E0 : Type := SemidirectProduct (Fr m) (Br m) (Th m)

def Ph : E0 m →* Br (m + 1) := SemidirectProduct.lift (fA m) (io m) (fun g => by
  ext1 k
  exact fA_conj m g _)

theorem Ph_inl (w : Fr m) : Ph m (SemidirectProduct.inl w) = fA m w :=
  SemidirectProduct.lift_inl _ _ _ _
theorem Ph_inr (w : Br m) : Ph m (SemidirectProduct.inr w) = io m w :=
  SemidirectProduct.lift_inr _ _ _ _

end Geo
end
end OMA.X422

namespace OMA.X422
noncomputable section
open OMA.S_mo_335750

section Wreath
variable (m : ℕ)

def se (i : ℕ) : E0 m := SemidirectProduct.inr (sg m i)
def xe (k : ℕ) : E0 m := SemidirectProduct.inl (xg m k)

theorem se_comm {i j : ℕ} (h : i + 2 ≤ j) : se m i * se m j = se m j * se m i := by
  rw [se, se, ← map_mul, sg_comm m i j h, map_mul]

theorem se_braid {i : ℕ} (h : i + 1 < m) :
    se m i * se m (i + 1) * se m i = se m (i + 1) * se m i * se m (i + 1) := by
  rw [se, se, ← map_mul, ← map_mul, sg_braid m i h, map_mul, map_mul]

theorem se_xe {j k : ℕ} (hj : j < m) :
    se m j * xe m k = SemidirectProduct.inl (tv m j k) * se m j := by
  rw [← tha_xg m j k hj, ← Th_sg m hj, SemidirectProduct.inl_aut]
  simp only [se, xe, mul_assoc, ← map_mul, inv_mul_cancel, mul_one]
  simp

theorem se_xe_ne {j k : ℕ} (hj : j < m) (h1 : k ≠ j) (h2 : k ≠ j + 1) :
    se m j * xe m k = xe m k * se m j := by
  rw [se_xe m hj, tv, if_neg h1, if_neg h2]; rfl

theorem se_xe_eq {j : ℕ} (hj : j < m) : se m j * xe m j = xe m (j + 1) * se m j := by
  rw [se_xe m hj, tv, if_pos rfl]; rfl

theorem se_xe_two {j : ℕ} (hj : j < m) :
    se m j * (xe m j * xe m (j + 1)) = xe m j * xe m (j + 1) * se m j := by
  have h1 : se m j * xe m (j + 1) = (xe m (j + 1))⁻¹ * xe m j * xe m (j + 1) * se m j := by
    rw [se_xe m hj, tv, if_neg (by omega), if_pos rfl]
    simp only [xe, map_mul, map_inv]
  rw [← mul_assoc, se_xe_eq m hj, mul_assoc, h1]
  group

abbrev Om : Type := E0 m × ℕ

def mv (i : ℕ) (z : Om m) : Om m :=
  if m + 1 < z.2 then z else if i + 1 < z.2 then (z.1 * se m i, z.2)
  else if i + 1 = z.2 then (z.1, i) else if i = z.2 then (z.1 * xe m i, i + 1)
  else (z.1 * se m (i - 1), z.2)

def mv' (i : ℕ) (z : Om m) : Om m :=
  if m + 1 < z.2 then z else if i + 1 < z.2 then (z.1 * (se m i)⁻¹, z.2)
  else if i + 1 = z.2 then (z.1 * (xe m i)⁻¹, i) else if i = z.2 then (z.1, i + 1)
  else (z.1 * (se m (i - 1))⁻¹, z.2)

variable {m}

theorem mv_big {i k : ℕ} (e : E0 m) (h : m + 1 < k) : mv m i (e, k) = (e, k) := if_pos h
theorem mv_lt {i k : ℕ} (e : E0 m) (h : i + 1 < k) (hk : k ≤ m + 1) :
    mv m i (e, k) = (e * se m i, k) := by
  simp only [mv]; rw [if_neg (by omega), if_pos h]
theorem mv_pr {i k : ℕ} (e : E0 m) (h : k = i + 1) (hk : k ≤ m + 1) : mv m i (e, k) = (e, i) := by
  simp only [mv]; rw [if_neg (by omega), if_neg (by omega), if_pos h.symm]
theorem mv_eq {i k : ℕ} (e : E0 m) (h : k = i) (hk : i ≤ m) :
    mv m i (e, k) = (e * xe m i, i + 1) := by
  simp only [mv]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h.symm]
theorem mv_gt {i k : ℕ} (e : E0 m) (h : k < i) (hk : i ≤ m) :
    mv m i (e, k) = (e * se m (i - 1), k) := by
  simp only [mv]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

variable (m)

def pm (i : ℕ) : Equiv.Perm (Om m) :=
  if hi : i ≤ m then
    { toFun := mv m i
      invFun := mv' m i
      left_inv := by
        rintro ⟨e, k⟩
        rcases lt_or_ge (m + 1) k with h | h
        · rw [mv_big e h]; exact if_pos h
        rcases lt_trichotomy k i with h1 | h1 | h1
        · rw [mv_gt e h1 hi]; dsimp only [mv']
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          simp
        · rw [mv_eq e h1 hi]; dsimp only [mv']
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          simp [h1]
        · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
          · rw [mv_pr e h2.symm h]; dsimp only [mv']
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
            exact Prod.ext rfl h2
          · rw [mv_lt e h2 h]; dsimp only [mv']
            rw [if_neg (by omega), if_pos h2]
            simp
      right_inv := by
        rintro ⟨e, k⟩
        dsimp only [mv']
        rcases lt_or_ge (m + 1) k with h | h
        · rw [if_pos h, mv_big e h]
        rcases lt_trichotomy k i with h1 | h1 | h1
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            mv_gt _ h1 hi]
          simp
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1.symm,
            mv_pr _ rfl (by omega), h1]
        · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
          · rw [if_neg (by omega), if_neg (by omega), if_pos h2, mv_eq _ rfl hi]
            exact Prod.ext (by simp) h2
          · rw [if_neg (by omega), if_pos h2, mv_lt _ h2 h]
            simp }
  else 1

variable {m}
theorem pm_ap {i : ℕ} (hi : i ≤ m) (z : Om m) : pm m i z = mv m i z := by
  rw [pm, dif_pos hi]; rfl

theorem pm_comm (i j : ℕ) (h : i + 2 ≤ j) (hj : j < m + 1) : pm m j * pm m i = pm m i * pm m j := by
  ext1 ⟨e, k⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pm_ap (by omega), pm_ap (by omega),
    pm_ap (by omega), pm_ap (by omega)]
  rcases lt_or_ge (m + 1) k with hk | hk
  · rw [mv_big _ hk, mv_big _ hk, mv_big _ hk]
  have hjm : j ≤ m := by omega
  have him : i ≤ m := by omega
  rcases lt_trichotomy k i with h1 | h1 | h1
  · rw [mv_gt _ h1 him, mv_gt _ (by omega) hjm, mv_gt _ (by omega) hjm, mv_gt _ h1 him,
      mul_assoc, mul_assoc, se_comm m (by omega : (i - 1) + 2 ≤ j - 1)]
  · subst h1
    rw [mv_eq _ rfl him, mv_gt _ (by omega) hjm, mv_gt _ (by omega) hjm, mv_eq _ rfl him,
      mul_assoc, mul_assoc, se_xe_ne m (by omega) (by omega) (by omega)]
  rcases Nat.eq_or_lt_of_le h1 with h2 | h2
  · subst h2
    rw [mv_pr _ rfl (by omega), mv_gt _ (by omega) hjm, mv_gt _ (by omega) hjm, mv_pr _ rfl (by omega)]
  rcases lt_trichotomy k j with h3 | h3 | h3
  · rw [mv_lt _ h2 hk, mv_gt _ h3 hjm, mv_gt _ h3 hjm, mv_lt _ h2 hk, mul_assoc, mul_assoc,
      se_comm m (by omega)]
  · subst h3
    rw [mv_lt _ h2 hk, mv_eq _ rfl hjm, mv_eq _ rfl hjm, mv_lt _ (by omega) (by omega),
      mul_assoc, mul_assoc, se_xe_ne m (by omega) (by omega) (by omega)]
  rcases Nat.eq_or_lt_of_le h3 with h4 | h4
  · subst h4
    rw [mv_lt _ h2 hk, mv_pr _ rfl (by omega), mv_pr _ rfl (by omega), mv_lt _ (by omega) (by omega)]
  · rw [mv_lt _ h2 hk, mv_lt _ h4 hk, mv_lt _ h4 hk, mv_lt _ h2 hk, mul_assoc, mul_assoc,
      se_comm m h]

theorem pm_braid (i : ℕ) (h : i + 1 < m + 1) :
    pm m i * pm m (i + 1) * pm m i = pm m (i + 1) * pm m i * pm m (i + 1) := by
  ext1 ⟨e, k⟩
  have hi : i ≤ m := by omega
  have hj : i + 1 ≤ m := by omega
  simp only [Equiv.Perm.mul_apply, pm_ap hi, pm_ap hj]
  rcases lt_or_ge (m + 1) k with hk | hk
  · simp only [mv_big _ hk]
  rcases lt_trichotomy k i with h1 | h1 | h1
  · have h1' : k < i + 1 := by omega
    rw [mv_gt e h1 hi, mv_gt _ h1' hj, mv_gt _ h1 hi, mv_gt e h1' hj, mv_gt _ h1 hi,
      mv_gt _ h1' hj]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have := se_braid m (i := i') (by omega)
    simp only [Nat.add_sub_cancel]
    rw [mul_assoc, mul_assoc, ← mul_assoc (se m i'), this]
    simp only [mul_assoc]
  · subst h1
    rw [mv_eq e rfl hi, mv_eq _ rfl hj, mv_lt (k := k + 1 + 1) _ (by omega) (by omega),
      mv_gt (k := k) e (by omega) hj, mv_eq _ rfl hi, mv_eq _ rfl hj]
    simp only [Nat.add_sub_cancel]
    have := se_xe_two m (j := k) (by omega)
    simp only [mul_assoc] at this ⊢
    rw [this]
  rcases Nat.eq_or_lt_of_le h1 with h2 | h2
  · subst h2
    show mv m i (mv m (i + 1) (mv m i (e, i + 1))) = mv m (i + 1) (mv m i (mv m (i + 1) (e, i + 1)))
    rw [mv_pr (k := i + 1) e rfl (by omega), mv_gt (k := i) _ (by omega) hj, mv_eq _ rfl hi,
      mv_eq e rfl hj, mv_lt (k := i + 1 + 1) _ (by omega) (by omega),
      mv_pr (k := i + 1 + 1) _ rfl (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [mul_assoc, mul_assoc, se_xe_eq m (by omega)]
  rcases Nat.eq_or_lt_of_le h2 with h3 | h3
  · subst h3
    show mv m i (mv m (i + 1) (mv m i (e, i + 1 + 1))) =
      mv m (i + 1) (mv m i (mv m (i + 1) (e, i + 1 + 1)))
    rw [mv_lt (k := i + 1 + 1) e (by omega) hk, mv_pr (k := i + 1 + 1) _ rfl hk,
      mv_pr (k := i + 1) _ rfl (by omega), mv_pr (k := i + 1 + 1) e rfl hk,
      mv_pr (k := i + 1) _ rfl (by omega), mv_gt (k := i) _ (by omega) hj]
    simp only [Nat.add_sub_cancel]
  · have h3' : i + 1 + 1 < k := h3
    rw [mv_lt e h2 hk, mv_lt _ h3' hk, mv_lt _ h2 hk, mv_lt e h3' hk, mv_lt _ h2 hk,
      mv_lt _ h3' hk]
    have := se_braid m (i := i) (by omega)
    simp only [mul_assoc] at this ⊢
    rw [this]

variable (m)
/-- the coset action, as a homomorphism to the opposite permutation group -/
def Ps : Br (m + 1) →* (Equiv.Perm (Om m))ᵐᵒᵖ :=
  bl (m + 1) (fun i => MulOpposite.op (pm m i))
    (fun i j h hj => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, pm_comm i j h hj])
    (fun i h => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        ← mul_assoc, ← mul_assoc, pm_braid i h])

def Rr (b : Br (m + 1)) (z : Om m) : Om m := (Ps m b).unop z

theorem Rr_one (z : Om m) : Rr m 1 z = z := by simp [Rr]
theorem Rr_mul (a b : Br (m + 1)) (z : Om m) : Rr m (a * b) z = Rr m b (Rr m a z) := by
  simp [Rr, map_mul]
theorem Rr_inv (a : Br (m + 1)) (z : Om m) : Rr m a (Rr m a⁻¹ z) = z := by
  rw [← Rr_mul, inv_mul_cancel, Rr_one]
theorem Rr_inv_eq {a : Br (m + 1)} {z z' : Om m} (h : Rr m a z = z') : Rr m a⁻¹ z' = z := by
  rw [← h, ← Rr_mul, mul_inv_cancel, Rr_one]
theorem Rr_sp {i : ℕ} (hi : i ≤ m) (z : Om m) : Rr m (sp m i) z = mv m i z := by
  rw [Rr, Ps, bl_sg _ _ _ _ (by omega)]
  exact pm_ap hi z

theorem Ph_se {i : ℕ} (hi : i < m) : Ph m (se m i) = sp m i := by
  rw [se, Ph_inr, io_sg m hi]
theorem Ph_xe {k : ℕ} (hk : k ≤ m) : Ph m (xe m k) = Ak m k := by
  rw [xe, Ph_inl, fA_xg m hk]

/-- the coset identity -/
theorem coset (b : Br (m + 1)) : ∀ (e : E0 m) (k : ℕ),
    (m + 1 < k → Rr m b (e, k) = (e, k)) ∧
    (k ≤ m + 1 → (Rr m b (e, k)).2 ≤ m + 1 ∧
      Ph m (Rr m b (e, k)).1 * tt m (Rr m b (e, k)).2 = Ph m e * tt m k * b) := by
  induction b using br_ind with
  | one => intro e k; rw [Rr_one]; exact ⟨fun _ => rfl, fun h => ⟨h, by rw [mul_one]⟩⟩
  | gen i hi =>
    have hi' : i ≤ m := by omega
    intro e k
    rw [Rr_sp m hi']
    refine ⟨fun h => mv_big e h, fun h => ?_⟩
    rcases lt_trichotomy k i with h1 | h1 | h1
    · rw [mv_gt e h1 hi']
      refine ⟨h, ?_⟩
      rw [map_mul, Ph_se m (by omega), mul_assoc, mul_assoc, tt_gt m h1 hi']
    · rw [mv_eq e h1 hi']
      refine ⟨by simpa using hi', ?_⟩
      subst h1
      rw [map_mul, Ph_xe m hi', tt_step m hi', Ak]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · rw [mv_pr e h2.symm h]
        refine ⟨by simp only; omega, ?_⟩
        subst h2
        rw [tt_step m hi', mul_assoc]
      · rw [mv_lt e h2 h]
        refine ⟨h, ?_⟩
        rw [map_mul, Ph_se m (by omega), mul_assoc, mul_assoc, tt_lt m h2 h]
  | inv a ih =>
    intro e k
    refine ⟨fun h => Rr_inv_eq m ((ih e k).1 h), fun h => ?_⟩
    have h1 := Rr_inv m a (e, k)
    generalize Rr m a⁻¹ (e, k) = z at h1 ⊢
    obtain ⟨e', k'⟩ := z
    have hk' : k' ≤ m + 1 := by
      by_contra hc
      rw [(ih e' k').1 (by omega)] at h1
      have : k' = k := congrArg Prod.snd h1
      omega
    refine ⟨hk', ?_⟩
    have h2 := ((ih e' k').2 hk').2
    rw [h1] at h2
    show Ph m e' * tt m k' = _
    rw [h2]; group
  | mul a b ha hb =>
    intro e k
    refine ⟨fun h => by rw [Rr_mul, (ha e k).1 h, (hb e k).1 h], fun h => ?_⟩
    obtain ⟨h1, h2⟩ := (ha e k).2 h
    obtain ⟨h3, h4⟩ := (hb (Rr m a (e, k)).1 (Rr m a (e, k)).2).2 h1
    rw [Rr_mul]
    refine ⟨h3, ?_⟩
    refine h4.trans ?_
    rw [h2, mul_assoc]

theorem Rr_tt {k : ℕ} (hk : k ≤ m + 1) (e : E0 m) : Rr m (tt m k) (e, m + 1) = (e, k) := by
  induction hk using Nat.decreasingInduction with
  | self => rw [tt_top, Rr_one]
  | of_succ k hk ih =>
    rw [tt_step m (by omega), Rr_mul, ih, Rr_sp m (by omega), mv_pr (k := k + 1) _ rfl hk]

theorem Rr_Ph (e' : E0 m) : ∀ e, Rr m (Ph m e') (e, m + 1) = (e * e', m + 1) := by
  have hinv : ∀ a, (∀ e, Rr m (Ph m a) (e, m + 1) = (e * a, m + 1)) →
      ∀ e, Rr m (Ph m a⁻¹) (e, m + 1) = (e * a⁻¹, m + 1) := by
    intro a h e
    rw [map_inv]
    apply Rr_inv_eq
    rw [h, inv_mul_cancel_right]
  have hmul : ∀ a b, (∀ e, Rr m (Ph m a) (e, m + 1) = (e * a, m + 1)) →
      (∀ e, Rr m (Ph m b) (e, m + 1) = (e * b, m + 1)) →
      ∀ e, Rr m (Ph m (a * b)) (e, m + 1) = (e * (a * b), m + 1) := by
    intro a b ha hb e
    rw [map_mul, Rr_mul, ha, hb, mul_assoc]
  have hone : ∀ e, Rr m (Ph m 1) (e, m + 1) = (e * 1, m + 1) := by
    intro e; rw [map_one, Rr_one, mul_one]
  rw [← SemidirectProduct.inl_left_mul_inr_right e']
  refine hmul _ _ ?_ ?_
  · generalize e'.left = w
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact hone
    | of k =>
      intro e
      rw [← xg_fin]
      have hk : (k : ℕ) ≤ m := by omega
      show Rr m (Ph m (xe m k)) _ = (e * xe m k, _)
      rw [Ph_xe m hk, Ak, Rr_mul, Rr_mul, Rr_mul, Rr_tt m (by omega),
        Rr_sp m hk (e, (k : ℕ) + 1), mv_pr (k := (k : ℕ) + 1) _ rfl (by omega),
        Rr_sp m hk, mv_eq _ rfl hk]
      exact Rr_inv_eq m (Rr_tt m (by omega) _)
    | inv_of k h => rw [map_inv]; exact hinv _ h
    | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  · generalize e'.right = w
    induction w using br_ind with
    | one => rw [map_one]; exact hone
    | gen j hj =>
      intro e
      show Rr m (Ph m (se m j)) _ = (e * se m j, _)
      rw [Ph_se m hj, Rr_sp m (by omega), mv_lt _ (by omega) le_rfl]
    | inv a h => rw [map_inv]; exact hinv _ h
    | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb

/-- the inverse map -/
def La (b : Br (m + 1)) : E0 m := (Rr m b (1, m + 1)).1

theorem La_Ph (e : E0 m) : La m (Ph m e) = e := by rw [La, Rr_Ph, one_mul]

end Wreath
end
end OMA.X422

namespace OMA.X422
noncomputable section
open OMA.S_mo_335750

def toEq {n : ℕ} (p : OMA.S_mo_335750.Perm n) : Equiv.Perm (Fin n) :=
  ⟨p.toFun, p.invFun, p.left_inv, p.right_inv⟩

theorem toEq_inj {n : ℕ} {p q : OMA.S_mo_335750.Perm n} (h : toEq p = toEq q) : p = q := by
  have h1 : p.toFun = q.toFun := congrArg Equiv.toFun h
  have h2 : p.invFun = q.invFun := congrArg Equiv.invFun h
  cases p; cases q; cases h1; cases h2; rfl

def prm (n : ℕ) : (BraidGrp n).car →* Equiv.Perm (Fin n) :=
  MonoidHom.mk' (fun b => toEq (braidToPermFn n b)) (fun a b =>
    congrArg toEq ((braidToPerm n).map_mul a b))

theorem pure_iff {n : ℕ} (b : (BraidGrp n).car) : (PureBraidSubgrp n).mem b ↔ prm n b = 1 := by
  constructor
  · intro h
    exact congrArg toEq h
  · intro h
    exact toEq_inj (q := (SymGrp n).one) h

theorem adj_val {n : ℕ} (i : Fin (n - 1)) (x : Fin n) : (adjSwapFn i x : ℕ) =
    if (x : ℕ) = i then (i : ℕ) + 1 else if (x : ℕ) = i + 1 then (i : ℕ) else x := by
  unfold adjSwapFn
  split_ifs <;> rfl

section
variable (m : ℕ)

theorem prm_sg {i : ℕ} (hi : i < m) (x : Fin (m + 1)) : (prm (m + 1) (sg m i) x : ℕ) =
    if (x : ℕ) = i then i + 1 else if (x : ℕ) = i + 1 then i else x := by
  rw [sg_of_lt hi]
  exact adj_val (n := m + 1) ⟨i, hi⟩ x

theorem io_prm (b : Br m) :
    (∀ x : Fin (m + 1), prm (m + 2) (io m b) x.castSucc = (prm (m + 1) b x).castSucc) ∧
      prm (m + 2) (io m b) (Fin.last (m + 1)) = Fin.last (m + 1) := by
  induction b using br_ind with
  | one => simp
  | gen i hi =>
    rw [io_sg m hi]
    constructor
    · intro x
      apply Fin.ext
      rw [prm_sg (m + 1) (by omega), Fin.val_castSucc, Fin.val_castSucc, prm_sg m hi]
    · apply Fin.ext
      rw [prm_sg (m + 1) (by omega), Fin.val_last, if_neg (by omega), if_neg (by omega)]
  | inv a h =>
    rw [map_inv, map_inv, map_inv]
    constructor
    · intro x
      rw [Equiv.Perm.inv_eq_iff_eq, h.1]
      simp
    · rw [Equiv.Perm.inv_eq_iff_eq, h.2]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul]
    constructor
    · intro x
      rw [Equiv.Perm.mul_apply, hb.1, ha.1, Equiv.Perm.mul_apply]
    · rw [Equiv.Perm.mul_apply, hb.2, ha.2]

theorem io_pure (b : Br m) : prm (m + 2) (io m b) = 1 ↔ prm (m + 1) b = 1 := by
  constructor
  · intro h
    ext1 x
    have := (io_prm m b).1 x
    rw [h] at this
    exact (Fin.castSucc_injective _ this).symm
  · intro h
    ext1 x
    refine Fin.lastCases ?_ (fun x => ?_) x
    · exact (io_prm m b).2
    · rw [(io_prm m b).1, h]; rfl

theorem sp_sq {k : ℕ} (hk : k ≤ m) : prm (m + 2) (sp m k * sp m k) = 1 := by
  ext1 x
  apply Fin.ext
  rw [map_mul, Equiv.Perm.mul_apply, prm_sg (m + 1) (by omega), prm_sg (m + 1) (by omega),
    Equiv.Perm.one_apply]
  split_ifs <;> omega

theorem Ak_prm {k : ℕ} (hk : k ≤ m) : prm (m + 2) (Ak m k) = 1 := by
  rw [Ak, map_mul, map_mul, sp_sq m hk, mul_one, map_inv, mul_inv_cancel]

theorem fA_prm (w : Fr m) : prm (m + 2) (fA m w) = 1 := by
  have : (prm (m + 2)).comp (fA m) = 1 := by
    apply FreeGroup.ext_hom
    intro k
    rw [← xg_fin, MonoidHom.comp_apply, fA_xg m (by omega), Ak_prm m (by omega)]; rfl
  exact DFunLike.congr_fun this w

theorem Ph_prm (e : E0 m) : prm (m + 2) (Ph m e) = prm (m + 2) (io m e.right) := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right e]
  rw [map_mul, Ph_inl, Ph_inr, map_mul, fA_prm, one_mul]

theorem tt_prm {k : ℕ} (hk : k ≤ m + 1) :
    prm (m + 2) (tt m k) ⟨k, by omega⟩ = Fin.last (m + 1) := by
  induction hk using Nat.decreasingInduction with
  | self => rw [tt_top, map_one]; rfl
  | of_succ k hk ih =>
    rw [tt_step m (by omega), map_mul, Equiv.Perm.mul_apply]
    have : prm (m + 2) (sp m k) ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
      apply Fin.ext
      rw [prm_sg (m + 1) hk]
      exact if_pos rfl
    rw [this, ih]

theorem Ph_La {p : Br (m + 1)} (hp : prm (m + 2) p = 1) : Ph m (La m p) = p := by
  obtain ⟨h1, h2⟩ := (coset m p 1 (m + 1)).2 le_rfl
  rw [tt_top, map_one, one_mul, one_mul] at h2
  have h3 := tt_prm m h1
  have h4 : prm (m + 2) (Ph m (Rr m p (1, m + 1)).1) (Fin.last (m + 1)) =
      ⟨(Rr m p (1, m + 1)).2, by omega⟩ := by
    rw [← h3, ← Equiv.Perm.mul_apply, ← map_mul, h2, hp]; rfl
  rw [Ph_prm, (io_prm m _).2] at h4
  have h5 : m + 1 = (Rr m p (1, m + 1)).2 := congrArg Fin.val h4
  rw [← h5, tt_top, mul_one] at h2
  exact h2

/-- action of the pure braid group on the free group -/
def alp : GrpAction (PureBraidGrp (m + 1)) (FreeGrp (m + 1)) where
  act q n := feq (m + 1) (Th m q.1 ((feq (m + 1)).symm n))
  act_one n := by
    show feq (m + 1) (Th m 1 ((feq (m + 1)).symm n)) = n
    rw [map_one]; exact (feq (m + 1)).apply_symm_apply n
  act_mul q₁ q₂ n := by
    show feq (m + 1) (Th m (q₁.1 * q₂.1) ((feq (m + 1)).symm n)) = _
    rw [map_mul, (feq (m + 1)).symm_apply_apply]; rfl
  act_map_mul q a b := by
    show feq (m + 1) (Th m q.1 ((feq (m + 1)).symm (a * b))) = _
    rw [map_mul, map_mul, map_mul]; rfl

def Jm (x : (SemiDirect (FreeGrp (m + 1)) (PureBraidGrp (m + 1)) (alp m)).car) : E0 m :=
  ⟨(feq (m + 1)).symm x.1, x.2.1⟩

theorem Jm_mul (x y : (SemiDirect (FreeGrp (m + 1)) (PureBraidGrp (m + 1)) (alp m)).car) :
    Jm m (x * y) = Jm m x * Jm m y := by
  refine SemidirectProduct.ext ?_ rfl
  show (feq (m + 1)).symm (x.1 * feq (m + 1) (Th m x.2.1 ((feq (m + 1)).symm y.1))) =
    (feq (m + 1)).symm x.1 * Th m x.2.1 ((feq (m + 1)).symm y.1)
  rw [map_mul, (feq (m + 1)).symm_apply_apply]

theorem Ph_pure (e : E0 m) : prm (m + 2) (Ph m e) = 1 ↔ prm (m + 1) e.right = 1 := by
  rw [Ph_prm, io_pure]

theorem La_pure {p : Br (m + 1)} (hp : prm (m + 2) p = 1) : prm (m + 1) (La m p).right = 1 := by
  rw [← Ph_pure, Ph_La m hp, hp]

def tf (p : (PureBraidGrp (m + 2)).car) :
    (SemiDirect (FreeGrp (m + 1)) (PureBraidGrp (m + 1)) (alp m)).car :=
  (feq (m + 1) (La m p.1).left, ⟨(La m p.1).right,
    (pure_iff (n := m + 1) _).2 (La_pure m ((pure_iff (n := m + 2) _).1 p.2))⟩)

theorem Jm_tf (p : (PureBraidGrp (m + 2)).car) : Jm m (tf m p) = La m p.1 := by
  refine SemidirectProduct.ext ?_ rfl
  exact (feq (m + 1)).symm_apply_apply _

def ivf (x : (SemiDirect (FreeGrp (m + 1)) (PureBraidGrp (m + 1)) (alp m)).car) :
    (PureBraidGrp (m + 2)).car :=
  ⟨Ph m (Jm m x), (pure_iff (n := m + 2) _).2 ((Ph_pure m _).2 ((pure_iff (n := m + 1) _).1 x.2.2))⟩

theorem tf_ivf (x) : tf m (ivf m x) = x := by
  have h : La m (ivf m x).1 = Jm m x := La_Ph m _
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show feq (m + 1) (La m (ivf m x).1).left = x.1
    rw [h]; exact (feq (m + 1)).apply_symm_apply _
  · show (La m (ivf m x).1).right = x.2.1
    rw [h]; rfl

theorem ivf_tf (p) : ivf m (tf m p) = p := by
  apply Subtype.ext
  show Ph m (Jm m (tf m p)) = p.1
  rw [Jm_tf, Ph_La m ((pure_iff (n := m + 2) _).1 p.2)]

theorem ivf_mul (x y) : ivf m (x * y) = ivf m x * ivf m y := by
  apply Subtype.ext
  show Ph m (Jm m (x * y)) = Ph m (Jm m x) * Ph m (Jm m y)
  rw [Jm_mul, map_mul]

def comb : GrpIso (PureBraidGrp (m + 2))
    (SemiDirect (FreeGrp (m + 1)) (PureBraidGrp (m + 1)) (alp m)) where
  toFun := tf m
  invFun := ivf m
  map_mul a b := by
    show tf m (a * b) = tf m a * tf m b
    rw [← tf_ivf m (tf m a * tf m b), ivf_mul, ivf_tf, ivf_tf]
  left_inv := ivf_tf m
  right_inv := tf_ivf m

end

theorem part5 (n : ℕ) (hn : 1 ≤ n) : ∃ (α : GrpAction (PureBraidGrp n) (FreeGrp n)),
    Nonempty (GrpIso (PureBraidGrp (n + 1)) (SemiDirect (FreeGrp n) (PureBraidGrp n) α)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨alp m, ⟨comb m⟩⟩

theorem strong_iso {K : Type} (F : KField K) {G H : Grp} (e : GrpIso G H)
    (h : IsStronglyAlgGood F H) : IsStronglyAlgGood F G := by
  let _ := fld F
  let e' : G.car ≃* H.car := ⟨⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩, e.map_mul⟩
  exact strong_of_good F (good_iso e'.symm (good_of_strong F h))

theorem part1 {K : Type} (F : KField K) (n : ℕ) (hn : 1 ≤ n) :
    IsStronglyAlgGood F (PureBraidGrp n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    let _ := fld F
    apply strong_of_good
    have h1 : ∀ b : Br 0, b = 1 := by
      intro b
      induction b using br_ind with
      | one => rfl
      | gen i hi => omega
      | inv a h => rw [h, inv_one]
      | mul a b ha hb => rw [ha, hb, mul_one]
    have : Subsingleton (PureBraidGrp 1).car :=
      ⟨fun a b => Subtype.ext ((h1 a.1).trans (h1 b.1).symm)⟩
    exact good_of_subsingleton
  | succ n hn ih =>
    obtain ⟨α, ⟨e⟩⟩ := part5 n hn
    exact strong_iso F e (part4 F n _ α ih)

open Classical in
theorem pure_fin (n : ℕ) : FiniteIndex (PureBraidSubgrp n) := by
  let e := Fintype.equivFin (Equiv.Perm (Fin n))
  refine ⟨_, fun j => if h : ∃ b, prm n b = e.symm j then h.choose else 1, fun g => ?_⟩
  refine ⟨e (prm n g), ?_⟩
  have h : ∃ b, prm n b = e.symm (e (prm n g)) := ⟨g, by simp⟩
  beta_reduce
  rw [dif_pos h, pure_iff]
  show prm n (g * h.choose⁻¹) = 1
  rw [map_mul, map_inv, h.choose_spec]
  simp

theorem part2 {K : Type} (F : KField K) (n : ℕ) (hn : 1 ≤ n) :
    IsStronglyAlgGood F (BraidGrp n) :=
  part3 F _ (PureBraidSubgrp n) (pure_fin n) (part1 F n hn)

end
end OMA.X422

theorem OMA.solution : type_of% @OMA.S_mo_335750.main :=
  ⟨fun _ F n hn => ⟨OMA.X422.strong_alg (OMA.X422.part1 F n hn), OMA.X422.part1 F n hn⟩,
    fun _ F n hn => ⟨OMA.X422.strong_alg (OMA.X422.part2 F n hn), OMA.X422.part2 F n hn⟩,
    fun _ F G H hf h => OMA.X422.part3 F G H hf h,
    fun _ F r Q α h => OMA.X422.part4 F r Q α h,
    fun n hn => OMA.X422.part5 n hn⟩
