import OMAStatements.S_mo_250410
open OMA.S_mo_250410

namespace CE

section CertPart
open Module

/-- Auslander--Reiten style certificate for a finite list of modules `T j`. -/
structure Cert (K A : Type) [Field K] [Ring A] [Algebra K A] {ι : Type} [Fintype ι]
    [DecidableEq ι] (T : ι → Type) [∀ j, AddCommGroup (T j)] [∀ j, Module K (T j)]
    [∀ j, Module A (T j)] where
  deg : ι → ℕ
  src : ∀ j, Fin (deg j) → ι
  tau : ι → ι
  g : ∀ j i, T (src j i) →ₗ[A] T j
  u : ∀ j i, T (tau j) →ₗ[A] T (src j i)
  hinj : ∀ j (y : T (tau j)), (∀ i, u j i y = 0) → y = 0
  hzero : ∀ j (y : T (tau j)), ∑ i, g j i (u j i y) = 0
  hexact : ∀ j (z : ∀ i, T (src j i)), ∑ i, g j i (z i) = 0 → ∃ y, ∀ i, u j i y = z i
  F : ∀ j, ℕ → Submodule K (T j)
  F0 : ∀ j, F j 0 = ⊤
  Fg : ∀ j i n y, y ∈ F (src j i) n → g j i y ∈ F j (n + 1)
  L : ℕ
  Fend : ∀ j, F j L = ⊥
  inj : ι → ℕ
  hcount : ∀ k, finrank K (T k) + ∑ j, (if tau j = k then finrank K (T j) else 0)
    = (∑ j, ∑ i, (if src j i = k then finrank K (T j) else 0)) + inj k

lemma count_arith {ι : Type} [Fintype ι] [DecidableEq ι] (t h d inj : ι → ℕ) (deg : ι → ℕ)
    (src : ∀ j, Fin (deg j) → ι) (tau : ι → ι)
    (h1 : ∀ j, h j + h (tau j) = d j + ∑ i, h (src j i))
    (h2 : ∀ k, t k + ∑ j, (if tau j = k then t j else 0)
      = (∑ j, ∑ i, (if src j i = k then t j else 0)) + inj k) :
    ∑ j, d j * t j = ∑ k, inj k * h k := by
  have e1 : ∑ k, h k * ∑ j, (if tau j = k then t j else 0) = ∑ j, t j * h (tau j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have e2 : ∑ k, h k * ∑ j, ∑ i, (if src j i = k then t j else 0)
      = ∑ j, t j * ∑ i, h (src j i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have h1' : ∑ j, t j * (h j + h (tau j)) = ∑ j, t j * (d j + ∑ i, h (src j i)) :=
    Finset.sum_congr rfl fun j _ => by rw [h1 j]
  have h2' : ∑ k, h k * (t k + ∑ j, (if tau j = k then t j else 0))
      = ∑ k, h k * ((∑ j, ∑ i, (if src j i = k then t j else 0)) + inj k) :=
    Finset.sum_congr rfl fun k _ => by rw [h2 k]
  simp only [mul_add, Finset.sum_add_distrib] at h1' h2'
  rw [e1, e2] at h2'
  have e3 : ∑ j, t j * h j = ∑ j, h j * t j := Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e4 : ∑ j, t j * d j = ∑ j, d j * t j := Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e5 : ∑ j, h j * inj j = ∑ j, inj j * h j := Finset.sum_congr rfl fun j _ => mul_comm _ _
  omega

lemma exists_quot_lift {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (R : Submodule K V) :
    ∃ φ : Fin (finrank K (V ⧸ R)) → V, ∀ α : V, ∃ r : Fin (finrank K (V ⧸ R)) → K,
      α - ∑ l, r l • φ l ∈ R := by
  let b := Module.finBasis K (V ⧸ R)
  choose φ hφ using fun l => R.mkQ_surjective (b l)
  refine ⟨φ, fun α => ⟨fun l => b.repr (R.mkQ α) l, ?_⟩⟩
  refine (Submodule.Quotient.mk_eq_zero R).mp ?_
  change R.mkQ (_ - _) = 0
  rw [map_sub, map_sum]
  simp only [map_smul, hφ]
  rw [b.sum_repr, sub_self]

lemma indec_retract {A N T : Type} [Ring A] [AddCommGroup N] [Module A N] [AddCommGroup T]
    [Module A T] (hN : IsIndecomposable A N) (hT : Nontrivial T) (p : N →ₗ[A] T)
    (s : T →ₗ[A] N) (h : ∀ y, p (s y) = y) : Nonempty (N ≃ₗ[A] T) := by
  have hc : IsCompl (LinearMap.ker p) (LinearMap.range s) := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x hx ⟨y, rfl⟩
      rw [LinearMap.mem_ker, h] at hx
      rw [hx, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨x - s (p x), ?_, s (p x), ⟨_, rfl⟩, by abel⟩
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
  rcases hN.2 _ _ hc with h0 | h0
  · exact ⟨LinearEquiv.ofBijective p ⟨LinearMap.ker_eq_bot.mp h0, fun y => ⟨s y, h y⟩⟩⟩
  · exfalso
    obtain ⟨y, hy⟩ := exists_ne (0 : T)
    apply hy
    have : s y = 0 := by
      have h1 : s y ∈ LinearMap.range s := ⟨y, rfl⟩
      rwa [h0, Submodule.mem_bot] at h1
    rw [← h y, this, map_zero]

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

lemma finite_hom (N T : Type) [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
    [FiniteDimensional K N] [AddCommGroup T] [Module A T] [Module K T] [IsScalarTower K A T]
    [FiniteDimensional K T] : FiniteDimensional K (N →ₗ[A] T) := by
  let f : (N →ₗ[A] T) →ₗ[K] (N →ₗ[K] T) := LinearMap.restrictScalarsₗ K A N T K
  exact FiniteDimensional.of_injective f (LinearMap.restrictScalars_injective K)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → Type} [∀ j, AddCommGroup (T j)]
  [∀ j, Module K (T j)] [∀ j, Module A (T j)] [∀ j, IsScalarTower K A (T j)]

noncomputable def Cert.Phi (c : Cert K A T) (N : Type) [AddCommGroup N] [Module A N] (j : ι) :
    (∀ i, N →ₗ[A] T (c.src j i)) →ₗ[K] (N →ₗ[A] T j) where
  toFun β := ∑ i, c.g j i ∘ₗ β i
  map_add' β β' := by simp [LinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' r β := by
    ext v
    simp [LinearMap.sum_apply, Finset.smul_sum]

noncomputable def Cert.Psi (c : Cert K A T) (N : Type) [AddCommGroup N] [Module A N] (j : ι) :
    (N →ₗ[A] T (c.tau j)) →ₗ[K] (∀ i, N →ₗ[A] T (c.src j i)) where
  toFun β i := c.u j i ∘ₗ β
  map_add' β β' := by
    funext i
    simp [LinearMap.comp_add]
  map_smul' r β := by
    funext i
    ext v
    simp

lemma Cert.Phi_apply (c : Cert K A T) (N : Type) [AddCommGroup N] [Module A N] (j : ι)
    (β : ∀ i, N →ₗ[A] T (c.src j i)) (v : N) : c.Phi N j β v = ∑ i, c.g j i (β i v) := by
  simp [Cert.Phi, LinearMap.sum_apply]

lemma Cert.Psi_inj (c : Cert K A T) (N : Type) [AddCommGroup N] [Module A N] (j : ι) :
    Function.Injective (c.Psi N j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro β hβ
  ext v
  refine c.hinj j _ fun i => ?_
  exact LinearMap.congr_fun (congr_fun hβ i) v

lemma Cert.ker_Phi (c : Cert K A T) (N : Type) [AddCommGroup N] [Module A N] (j : ι) :
    LinearMap.ker (c.Phi N j) = LinearMap.range (c.Psi N j) := by
  apply le_antisymm
  · intro β hβ
    rw [LinearMap.mem_ker] at hβ
    have h0 : ∀ v, ∑ i, c.g j i (β i v) = 0 := fun v => by
      rw [← c.Phi_apply N j β v, hβ, LinearMap.zero_apply]
    choose y hy using fun v => c.hexact j (fun i => β i v) (h0 v)
    refine ⟨{ toFun := y, map_add' := fun v w => ?_, map_smul' := fun a v => ?_ }, ?_⟩
    · rw [← sub_eq_zero]
      refine c.hinj j _ fun i => ?_
      rw [map_sub, map_add, hy, hy, hy, map_add, sub_self]
    · rw [← sub_eq_zero]
      refine c.hinj j _ fun i => ?_
      rw [map_sub, RingHom.id_apply, map_smul, hy, hy, map_smul, sub_self]
    · funext i
      ext v
      exact hy v i
  · rintro _ ⟨β, rfl⟩
    rw [LinearMap.mem_ker]
    ext v
    rw [c.Phi_apply]
    exact c.hzero j (β v)

/-- multiplicity of `T j` in `N` -/
noncomputable def Cert.d (c : Cert K A T) (N : Type) [AddCommGroup N] [Module A N] (j : ι) : ℕ :=
  finrank K ((N →ₗ[A] T j) ⧸ LinearMap.range (c.Phi N j))

variable [∀ j, FiniteDimensional K (T j)]

lemma Cert.hom_count (c : Cert K A T) (N : Type) [AddCommGroup N] [Module A N] [Module K N]
    [IsScalarTower K A N] [FiniteDimensional K N] (j : ι) :
    finrank K (N →ₗ[A] T j) + finrank K (N →ₗ[A] T (c.tau j))
      = c.d N j + ∑ i, finrank K (N →ₗ[A] T (c.src j i)) := by
  have : ∀ k, FiniteDimensional K (N →ₗ[A] T k) := fun k => finite_hom N (T k)
  have h1 := LinearMap.finrank_range_add_finrank_ker (c.Phi N j)
  rw [c.ker_Phi, LinearMap.finrank_range_of_inj (c.Psi_inj N j), finrank_pi_fintype] at h1
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (c.Phi N j))
  unfold Cert.d
  omega

lemma Cert.sum_d (c : Cert K A T) (N : Type) [AddCommGroup N] [Module A N] [Module K N]
    [IsScalarTower K A N] [FiniteDimensional K N] :
    ∑ j, c.d N j * finrank K (T j) = ∑ k, c.inj k * finrank K (N →ₗ[A] T k) :=
  count_arith (fun j => finrank K (T j)) (fun j => finrank K (N →ₗ[A] T j)) (c.d N) c.inj c.deg
    c.src c.tau (c.hom_count N) c.hcount

/-- the `K`-dimension of maps into the injectives is at most the dimension of the module -/
def HomBound (K A : Type) [Field K] [Ring A] [Algebra K A] {ι : Type} [Fintype ι]
    (T : ι → Type) [∀ j, AddCommGroup (T j)] [∀ j, Module K (T j)] [∀ j, Module A (T j)]
    [∀ j, IsScalarTower K A (T j)] (inj : ι → ℕ) : Prop :=
  ∀ (N : Type) [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
    [FiniteDimensional K N], ∑ k, inj k * finrank K (N →ₗ[A] T k) ≤ finrank K N

/-- the listed modules cogenerate every finite-dimensional module -/
def Separates (K A : Type) [Field K] [Ring A] [Algebra K A] {ι : Type}
    (T : ι → Type) [∀ j, AddCommGroup (T j)] [∀ j, Module A (T j)] : Prop :=
  ∀ (N : Type) [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
    [FiniteDimensional K N] (v : N), v ≠ 0 → ∃ k, ∃ f : N →ₗ[A] T k, f v ≠ 0

lemma Cert.exists_phi (c : Cert K A T) (N : Type) [AddCommGroup N] [Module A N] [Module K N]
    [IsScalarTower K A N] [FiniteDimensional K N] (j : ι) :
    ∃ φ : Fin (c.d N j) → (N →ₗ[A] T j), ∀ α : N →ₗ[A] T j,
      ∃ (r : Fin (c.d N j) → K) (β : ∀ i, N →ₗ[A] T (c.src j i)),
        ∀ v, α v = ∑ l, r l • φ l v + ∑ i, c.g j i (β i v) := by
  have : FiniteDimensional K (N →ₗ[A] T j) := finite_hom N (T j)
  obtain ⟨φ, hφ⟩ := exists_quot_lift (LinearMap.range (c.Phi N j))
  refine ⟨φ, fun α => ?_⟩
  obtain ⟨r, β, hβ⟩ := hφ α
  refine ⟨r, β, fun v => ?_⟩
  have h := LinearMap.congr_fun hβ v
  rw [c.Phi_apply, LinearMap.sub_apply, LinearMap.sum_apply] at h
  rw [h]
  simp only [LinearMap.smul_apply]
  exact (add_sub_cancel _ _).symm

omit [∀ j, FiniteDimensional K (T j)] in
lemma Cert.factor (c : Cert K A T) (N : Type) [AddCommGroup N] [Module A N]
    (φ : ∀ j, Fin (c.d N j) → (N →ₗ[A] T j))
    (hφ : ∀ j (α : N →ₗ[A] T j), ∃ (r : Fin (c.d N j) → K) (β : ∀ i, N →ₗ[A] T (c.src j i)),
        ∀ v, α v = ∑ l, r l • φ j l v + ∑ i, c.g j i (β i v)) (n : ℕ) :
    ∀ j (α : N →ₗ[A] T j), ∃ γ : (∀ j, Fin (c.d N j) → T j) →ₗ[A] T j,
      ∀ v, α v - γ (fun j l => φ j l v) ∈ c.F j n := by
  induction n with
  | zero =>
    intro j α
    refine ⟨0, fun v => ?_⟩
    rw [c.F0]
    trivial
  | succ n ih =>
    intro j α
    obtain ⟨r, β, h⟩ := hφ j α
    choose γ hγ using fun i => ih _ (β i)
    refine ⟨∑ l, r l • (LinearMap.proj l ∘ₗ LinearMap.proj j) + ∑ i, c.g j i ∘ₗ γ i,
      fun v => ?_⟩
    have e : α v - (∑ l, r l • (LinearMap.proj l ∘ₗ LinearMap.proj j) + ∑ i, c.g j i ∘ₗ γ i :
        (∀ j, Fin (c.d N j) → T j) →ₗ[A] T j) (fun j l => φ j l v)
        = ∑ i, c.g j i (β i v - γ i (fun j l => φ j l v)) := by
      rw [h v]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, map_sub, Finset.sum_sub_distrib]
      abel
    rw [e]
    exact Submodule.sum_mem _ fun i _ => c.Fg j i n _ (hγ i v)

theorem cert_iso (c : Cert K A T) (hN : HomBound K A T c.inj) (hsep : Separates K A T)
    (N : Type) [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
    [FiniteDimensional K N] :
    ∃ d : ι → ℕ, Nonempty (N ≃ₗ[A] (∀ j, Fin (d j) → T j)) ∧
      ∑ j, d j * finrank K (T j) = finrank K N ∧
      ∀ j, d j = 0 → ∀ f : N →ₗ[A] T j, ∃ β : ∀ i, N →ₗ[A] T (c.src j i),
        f = ∑ i, c.g j i ∘ₗ β i := by
  choose φ hφ using c.exists_phi N
  let Φ : N →ₗ[A] (∀ j, Fin (c.d N j) → T j) := LinearMap.pi fun j => LinearMap.pi fun l => φ j l
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    obtain ⟨k, f, hf⟩ := hsep N v hne
    obtain ⟨γ, hγ⟩ := c.factor N φ hφ c.L k f
    have h := hγ v
    have h0 : (fun j l => φ j l v) = (0 : ∀ j, Fin (c.d N j) → T j) := hv
    rw [h0, map_zero, sub_zero, c.Fend, Submodule.mem_bot] at h
    exact hf h
  have hdim : finrank K (∀ j, Fin (c.d N j) → T j) = ∑ j, c.d N j * finrank K (T j) := by
    rw [finrank_pi_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finrank_pi_fintype]
    simp
  have hle : finrank K N ≤ finrank K (∀ j, Fin (c.d N j) → T j) :=
    LinearMap.finrank_le_finrank_of_injective (f := Φ.restrictScalars K) hinj
  have hge : ∑ j, c.d N j * finrank K (T j) ≤ finrank K N := by
    rw [c.sum_d N]
    exact hN N
  have heq : finrank K N = finrank K (∀ j, Fin (c.d N j) → T j) := by omega
  have hsurj : Function.Surjective (Φ.restrictScalars K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
  refine ⟨c.d N, ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩⟩, by omega, fun j hj f => ?_⟩
  obtain ⟨r, β, h⟩ := hφ j f
  refine ⟨β, ?_⟩
  ext v
  have h0 : ∑ l, r l • φ j l v = 0 :=
    Finset.sum_eq_zero fun l _ => absurd l.2 (by omega)
  rw [h v, h0, zero_add, LinearMap.sum_apply]
  rfl

theorem cert_indec_iso (c : Cert K A T) (hN : HomBound K A T c.inj) (hsep : Separates K A T)
    (N : Type) [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
    [FiniteDimensional K N] (hI : IsIndecomposable A N) :
    ∃ j, Nontrivial (T j) ∧ Nonempty (N ≃ₗ[A] T j) := by
  obtain ⟨d, ⟨e⟩, -, -⟩ := cert_iso c hN hsep N
  have hex : ∃ j, ∃ _ : Fin (d j), Nontrivial (T j) := by
    by_contra hno
    push Not at hno
    have : Nontrivial N := hI.1
    obtain ⟨x, hx⟩ := exists_ne (0 : N)
    apply hx
    apply e.injective
    funext j l
    have := hno j l
    exact Subsingleton.elim _ _
  obtain ⟨j, l, hT⟩ := hex
  refine ⟨j, hT, indec_retract hI hT ((LinearMap.proj l ∘ₗ LinearMap.proj j) ∘ₗ e.toLinearMap)
    (e.symm.toLinearMap ∘ₗ (LinearMap.single A (fun j => Fin (d j) → T j) j ∘ₗ
      LinearMap.single A (fun _ : Fin (d j) => T j) l)) fun y => ?_⟩
  simp

lemma cert_factor_small (c : Cert K A T) (hN : HomBound K A T c.inj) (hsep : Separates K A T)
    (N : Type) [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
    [FiniteDimensional K N] (j : ι) (hlt : finrank K N < finrank K (T j)) (f : N →ₗ[A] T j) :
    ∃ β : ∀ i, N →ₗ[A] T (c.src j i), f = ∑ i, c.g j i ∘ₗ β i := by
  obtain ⟨d, -, hd, hf⟩ := cert_iso c hN hsep N
  refine hf j ?_ f
  by_contra h0
  have h1 : d j * finrank K (T j) ≤ ∑ j, d j * finrank K (T j) :=
    Finset.single_le_sum (f := fun j => d j * finrank K (T j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have h2 : finrank K (T j) ≤ d j * finrank K (T j) :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  omega

theorem cert_indec (c : Cert K A T) (hN : HomBound K A T c.inj) (hsep : Separates K A T)
    (j : ι) (hT : Nontrivial (T j))
    (hid : ¬ ∃ β : ∀ i, T j →ₗ[A] T (c.src j i), ∀ y, ∑ i, c.g j i (β i y) = y) :
    IsIndecomposable A (T j) := by
  refine ⟨hT, fun N₁ N₂ hc => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  have key : ∀ P Q : Submodule A (T j), IsCompl P Q → Q ≠ ⊥ →
      ∃ β : ∀ i, P →ₗ[A] T (c.src j i), P.subtype = ∑ i, c.g j i ∘ₗ β i := by
    intro P Q hPQ hQ
    have : FiniteDimensional K P :=
      inferInstanceAs (FiniteDimensional K (P.restrictScalars K))
    refine cert_factor_small c hN hsep P j ?_ P.subtype
    have hne : P.restrictScalars K ≠ ⊤ := by
      intro h
      rw [Submodule.restrictScalars_eq_top_iff] at h
      rw [h] at hPQ
      exact hQ (by simpa using hPQ.disjoint)
    exact Submodule.finrank_lt hne
  obtain ⟨β₁, hβ₁⟩ := key N₁ N₂ hc h2
  obtain ⟨β₂, hβ₂⟩ := key N₂ N₁ hc.symm h1
  refine hid ⟨fun i => β₁ i ∘ₗ N₁.projectionOnto N₂ hc + β₂ i ∘ₗ N₂.projectionOnto N₁ hc.symm,
    fun y => ?_⟩
  have e1 := LinearMap.congr_fun hβ₁ (N₁.projectionOnto N₂ hc y)
  have e2 := LinearMap.congr_fun hβ₂ (N₂.projectionOnto N₁ hc.symm y)
  have e3 := Submodule.projection_add_projection_eq_self hc y
  rw [Submodule.projection_apply, Submodule.projection_apply] at e3
  rw [LinearMap.sum_apply] at e1 e2
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, Finset.sum_add_distrib]
    at e1 e2 ⊢
  rw [← e1, ← e2]
  exact e3

theorem cert_repFinite (c : Cert K A T) (hN : HomBound K A T c.inj) (hsep : Separates K A T)
    [FiniteDimensional K A] : IsRepFinite A := by
  refine ⟨Set.range fun j => ModuleCat.of A (T j), Set.finite_range _, fun M hM hI => ?_⟩
  let _ : Module K M := Module.compHom M (algebraMap K A)
  have : IsScalarTower K A M := ⟨fun k a v => by
    change (k • a) • v = algebraMap K A k • a • v
    rw [Algebra.smul_def, mul_smul]⟩
  have : FiniteDimensional K M := Module.Finite.trans A M
  obtain ⟨j, -, ⟨e⟩⟩ := cert_indec_iso c hN hsep M hI
  exact ⟨_, ⟨j, rfl⟩, ⟨e.toModuleIso⟩⟩

end CertPart


abbrev K := ZMod 2

inductive Gen | e | x | b | c

open FreeAlgebra in
inductive Rel : FreeAlgebra K Gen → FreeAlgebra K Gen → Prop
  | ee : Rel (ι K Gen.e * ι K Gen.e) (ι K Gen.e)
  | ex : Rel (ι K Gen.e * ι K Gen.x) (ι K Gen.x)
  | xe : Rel (ι K Gen.x * ι K Gen.e) (ι K Gen.x)
  | be : Rel (ι K Gen.b * ι K Gen.e) (ι K Gen.b)
  | eb : Rel (ι K Gen.e * ι K Gen.b) 0
  | ec : Rel (ι K Gen.e * ι K Gen.c) (ι K Gen.c)
  | ce : Rel (ι K Gen.c * ι K Gen.e) 0
  | x4 : Rel (ι K Gen.x * ι K Gen.x * ι K Gen.x * ι K Gen.x) 0
  | bxx : Rel (ι K Gen.b * ι K Gen.x * ι K Gen.x) 0
  | cb : Rel (ι K Gen.c * ι K Gen.b) 0
  | bc : Rel (ι K Gen.b * ι K Gen.c) 0
  | xc : Rel (ι K Gen.x * ι K Gen.c) 0

/-- the 8-dimensional algebra with basis 1, e, x, x^2, x^3, b, b x, c -/
def A : Type := RingQuot Rel

noncomputable instance : Ring A := inferInstanceAs (Ring (RingQuot Rel))
noncomputable instance : Algebra K A := inferInstanceAs (Algebra K (RingQuot Rel))

noncomputable def gen (s : Gen) : A := RingQuot.mkAlgHom K Rel (FreeAlgebra.ι K s)

/-- a representation of `A` on `Fin n → K` by four matrices -/
structure RepData where
  n : ℕ
  E : Matrix (Fin n) (Fin n) K
  X : Matrix (Fin n) (Fin n) K
  B : Matrix (Fin n) (Fin n) K
  C : Matrix (Fin n) (Fin n) K
  ee : E * E = E
  ex : E * X = X
  xe : X * E = X
  be : B * E = B
  eb : E * B = 0
  ec : E * C = C
  ce : C * E = 0
  x4 : X * X * X * X = 0
  bxx : B * X * X = 0
  cb : C * B = 0
  bc : B * C = 0
  xc : X * C = 0

def RepData.mat (D : RepData) : Gen → Matrix (Fin D.n) (Fin D.n) K
  | Gen.e => D.E
  | Gen.x => D.X
  | Gen.b => D.B
  | Gen.c => D.C

lemma RepData.lift_rel (D : RepData) {p q : FreeAlgebra K Gen} (h : Rel p q) :
    FreeAlgebra.lift K D.mat p = FreeAlgebra.lift K D.mat q := by
  cases h <;> simp [RepData.mat, D.ee, D.ex, D.xe, D.be, D.eb, D.ec, D.ce, D.x4, D.bxx, D.cb,
    D.bc, D.xc]

noncomputable def RepData.rhoM (D : RepData) : A →ₐ[K] Matrix (Fin D.n) (Fin D.n) K :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K D.mat, fun _ _ h => D.lift_rel h⟩

lemma RepData.rhoM_gen (D : RepData) (s : Gen) : D.rhoM (gen s) = D.mat s := by
  unfold RepData.rhoM gen
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

noncomputable def RepData.rho (D : RepData) : A →ₐ[K] Module.End K (Fin D.n → K) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin D.n) (Fin D.n) K ≃ₐ[K] _).toAlgHom.comp D.rhoM

def RepData.T (D : RepData) : Type := Fin D.n → K

instance (D : RepData) : AddCommGroup D.T := inferInstanceAs (AddCommGroup (Fin D.n → K))
instance (D : RepData) : Module K D.T := inferInstanceAs (Module K (Fin D.n → K))
instance (D : RepData) : FiniteDimensional K D.T :=
  inferInstanceAs (FiniteDimensional K (Fin D.n → K))
noncomputable instance (D : RepData) : Module A D.T :=
  Module.compHom (Fin D.n → K) (D.rho : A →+* Module.End K (Fin D.n → K))

lemma RepData.smul_def (D : RepData) (a : A) (v : D.T) : a • v = D.rho a v := rfl

lemma RepData.gen_smul (D : RepData) (s : Gen) (v : D.T) :
    gen s • v = (D.mat s).mulVec v := by
  change (Matrix.toLinAlgEquiv' (D.rhoM (gen s))) v = _
  rw [D.rhoM_gen]; rfl

instance (D : RepData) : IsScalarTower K A D.T := ⟨fun k a v => by
  rw [RepData.smul_def, RepData.smul_def, map_smul]; rfl⟩

lemma RepData.finrank_T (D : RepData) : Module.finrank K D.T = D.n := by
  change Module.finrank K (Fin D.n → K) = D.n
  simp

end CE

namespace CE

/-! ### 1. relations -/

noncomputable def pi : FreeAlgebra K Gen →ₐ[K] A := RingQuot.mkAlgHom K Rel

lemma pi_rel {p q : FreeAlgebra K Gen} (h : Rel p q) : pi p = pi q :=
  RingQuot.mkAlgHom_rel K h

lemma pi_surjective : Function.Surjective pi := RingQuot.mkAlgHom_surjective K Rel

lemma pi_gen (s : Gen) : pi (FreeAlgebra.ι K s) = gen s := rfl

lemma gen_ee : gen Gen.e * gen Gen.e = gen Gen.e := by
  simpa only [map_mul, pi_gen] using pi_rel Rel.ee
lemma gen_ex : gen Gen.e * gen Gen.x = gen Gen.x := by
  simpa only [map_mul, pi_gen] using pi_rel Rel.ex
lemma gen_xe : gen Gen.x * gen Gen.e = gen Gen.x := by
  simpa only [map_mul, pi_gen] using pi_rel Rel.xe
lemma gen_be : gen Gen.b * gen Gen.e = gen Gen.b := by
  simpa only [map_mul, pi_gen] using pi_rel Rel.be
lemma gen_eb : gen Gen.e * gen Gen.b = 0 := by
  simpa only [map_mul, map_zero, pi_gen] using pi_rel Rel.eb
lemma gen_ec : gen Gen.e * gen Gen.c = gen Gen.c := by
  simpa only [map_mul, pi_gen] using pi_rel Rel.ec
lemma gen_ce : gen Gen.c * gen Gen.e = 0 := by
  simpa only [map_mul, map_zero, pi_gen] using pi_rel Rel.ce
lemma gen_x4 : gen Gen.x * gen Gen.x * gen Gen.x * gen Gen.x = 0 := by
  simpa only [map_mul, map_zero, pi_gen] using pi_rel Rel.x4
lemma gen_bxx : gen Gen.b * gen Gen.x * gen Gen.x = 0 := by
  simpa only [map_mul, map_zero, pi_gen] using pi_rel Rel.bxx
lemma gen_cb : gen Gen.c * gen Gen.b = 0 := by
  simpa only [map_mul, map_zero, pi_gen] using pi_rel Rel.cb
lemma gen_bc : gen Gen.b * gen Gen.c = 0 := by
  simpa only [map_mul, map_zero, pi_gen] using pi_rel Rel.bc
lemma gen_xc : gen Gen.x * gen Gen.c = 0 := by
  simpa only [map_mul, map_zero, pi_gen] using pi_rel Rel.xc
lemma gen_cc : gen Gen.c * gen Gen.c = 0 := by
  rw [← gen_ec, ← mul_assoc, mul_assoc (gen Gen.e), gen_ce, mul_zero, zero_mul]
lemma gen_xb : gen Gen.x * gen Gen.b = 0 := by
  rw [← gen_xe, mul_assoc, gen_eb, mul_zero]
lemma gen_bb : gen Gen.b * gen Gen.b = 0 := by
  rw [← gen_be, mul_assoc, ← mul_assoc (gen Gen.e), gen_eb, zero_mul, mul_zero]
lemma gen_cx : gen Gen.c * gen Gen.x = 0 := by
  rw [← gen_ex, ← mul_assoc, gen_ce, zero_mul]

/-! ### 2. induction and generation -/

lemma A_induction {p : A → Prop} (hk : ∀ k : K, p (algebraMap K A k)) (hg : ∀ s, p (gen s))
    (ha : ∀ a b, p a → p b → p (a + b)) (hm : ∀ a b, p a → p b → p (a * b)) (a : A) : p a := by
  obtain ⟨u, rfl⟩ := pi_surjective a
  induction u using FreeAlgebra.induction with
  | grade0 r => simpa using hk r
  | grade1 s => exact hg s
  | mul a b ha hb => rw [map_mul]; exact hm _ _ ha hb
  | add a b h1 h2 => rw [map_add]; exact ha _ _ h1 h2

lemma adjoin_gen : Algebra.adjoin K (Set.range gen) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  induction a using A_induction with
  | hk k => exact Subalgebra.algebraMap_mem _ k
  | hg s => exact Algebra.subset_adjoin ⟨s, rfl⟩
  | ha a b h1 h2 => exact add_mem (h1 trivial) (h2 trivial)
  | hm a b h1 h2 => exact mul_mem (h1 trivial) (h2 trivial)

/-! ### 3. homomorphisms -/

lemma map_smul_of_gen {P Q : Type} [AddCommGroup P] [Module K P] [Module A P]
    [IsScalarTower K A P] [AddCommGroup Q] [Module K Q] [Module A Q] [IsScalarTower K A Q]
    (f : P →ₗ[K] Q) (h : ∀ s v, f (gen s • v) = gen s • f v) (a : A) :
    ∀ v, f (a • v) = a • f v := by
  induction a using A_induction with
  | hk k => intro v; rw [algebraMap_smul, algebraMap_smul, map_smul]
  | hg s => exact h s
  | ha a b h1 h2 => intro v; rw [add_smul, add_smul, map_add, h1, h2]
  | hm a b h1 h2 => intro v; rw [mul_smul, mul_smul, h1, h2]

def mkHom {P Q : Type} [AddCommGroup P] [Module K P] [Module A P]
    [IsScalarTower K A P] [AddCommGroup Q] [Module K Q] [Module A Q] [IsScalarTower K A Q]
    (f : P →ₗ[K] Q) (h : ∀ s v, f (gen s • v) = gen s • f v) : P →ₗ[A] Q where
  toFun := f
  map_add' := f.map_add
  map_smul' a v := map_smul_of_gen f h a v

@[simp] lemma mkHom_apply {P Q : Type} [AddCommGroup P] [Module K P] [Module A P]
    [IsScalarTower K A P] [AddCommGroup Q] [Module K Q] [Module A Q] [IsScalarTower K A Q]
    (f : P →ₗ[K] Q) (h : ∀ s v, f (gen s • v) = gen s • f v) (v : P) : mkHom f h v = f v := rfl

def RepData.linHom (D D' : RepData) (M : Matrix (Fin D'.n) (Fin D.n) K) : D.T →ₗ[K] D'.T :=
  (Matrix.mulVecLin M : (Fin D.n → K) →ₗ[K] (Fin D'.n → K))

lemma RepData.linHom_apply (D D' : RepData) (M : Matrix (Fin D'.n) (Fin D.n) K) (v : D.T) :
    RepData.linHom D D' M v = M.mulVec v := rfl

noncomputable def RepData.hom (D D' : RepData) (M : Matrix (Fin D'.n) (Fin D.n) K)
    (h : ∀ s, M * D.mat s = D'.mat s * M) : D.T →ₗ[A] D'.T :=
  mkHom (RepData.linHom D D' M) (fun s v => by
    refine Eq.trans (congrArg (RepData.linHom D D' M) (D.gen_smul s v))
      (Eq.trans ?_ (D'.gen_smul s (RepData.linHom D D' M v)).symm)
    exact (Matrix.mulVec_mulVec _ _ _).trans
      ((congrArg (fun N => Matrix.mulVec N v) (h s)).trans (Matrix.mulVec_mulVec _ _ _).symm))

lemma RepData.hom_apply (D D' : RepData) (M : Matrix (Fin D'.n) (Fin D.n) K)
    (h : ∀ s, M * D.mat s = D'.mat s * M) (v : D.T) :
    RepData.hom D D' M h v = M.mulVec v := rfl

/-! ### 4. dimension -/

noncomputable def word : Fin 8 → A :=
  ![1, gen Gen.e, gen Gen.x, gen Gen.x * gen Gen.x, gen Gen.x * gen Gen.x * gen Gen.x,
    gen Gen.b, gen Gen.b * gen Gen.x, gen Gen.c]

lemma gen_mul_word (s : Gen) (i : Fin 8) :
    gen s * word i = 0 ∨ ∃ j, gen s * word i = word j := by
  cases s <;> fin_cases i
  · exact Or.inr ⟨1, by simp [word]⟩
  · exact Or.inr ⟨1, by simp [word, gen_ee]⟩
  · exact Or.inr ⟨2, by simp [word, gen_ex]⟩
  · exact Or.inr ⟨3, by simp [word, ← mul_assoc, gen_ex]⟩
  · exact Or.inr ⟨4, by simp [word, ← mul_assoc, gen_ex]⟩
  · exact Or.inl (by simp [word, gen_eb])
  · exact Or.inl (by simp [word, ← mul_assoc, gen_eb])
  · exact Or.inr ⟨7, by simp [word, gen_ec]⟩
  · exact Or.inr ⟨2, by simp [word]⟩
  · exact Or.inr ⟨2, by simp [word, gen_xe]⟩
  · exact Or.inr ⟨3, by simp [word]⟩
  · exact Or.inr ⟨4, by simp [word, ← mul_assoc]⟩
  · exact Or.inl (by simp [word, ← mul_assoc, gen_x4])
  · exact Or.inl (by simp [word, gen_xb])
  · exact Or.inl (by simp [word, ← mul_assoc, gen_xb])
  · exact Or.inl (by simp [word, gen_xc])
  · exact Or.inr ⟨5, by simp [word]⟩
  · exact Or.inr ⟨5, by simp [word, gen_be]⟩
  · exact Or.inr ⟨6, by simp [word]⟩
  · exact Or.inl (by simp [word, ← mul_assoc, gen_bxx])
  · exact Or.inl (by simp [word, ← mul_assoc, gen_bxx])
  · exact Or.inl (by simp [word, gen_bb])
  · exact Or.inl (by simp [word, ← mul_assoc, gen_bb])
  · exact Or.inl (by simp [word, gen_bc])
  · exact Or.inr ⟨7, by simp [word]⟩
  · exact Or.inl (by simp [word, gen_ce])
  · exact Or.inl (by simp [word, gen_cx])
  · exact Or.inl (by simp [word, ← mul_assoc, gen_cx])
  · exact Or.inl (by simp [word, ← mul_assoc, gen_cx])
  · exact Or.inl (by simp [word, gen_cb])
  · exact Or.inl (by simp [word, ← mul_assoc, gen_cb])
  · exact Or.inl (by simp [word, gen_cc])

lemma mul_mem_span (a : A) : ∀ t ∈ Submodule.span K (Set.range word),
    a * t ∈ Submodule.span K (Set.range word) := by
  induction a using A_induction with
  | hk k =>
    intro t ht
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ k ht
  | hg s =>
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i, rfl⟩ := ht
      rcases gen_mul_word s i with h | ⟨j, h⟩
      · rw [h]; exact Submodule.zero_mem _
      · rw [h]; exact Submodule.subset_span ⟨j, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add t u _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul k t _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ k h1
  | ha a b h1 h2 => intro t ht; rw [add_mul]; exact Submodule.add_mem _ (h1 t ht) (h2 t ht)
  | hm a b h1 h2 => intro t ht; rw [mul_assoc]; exact h1 _ (h2 t ht)

lemma span_word : Submodule.span K (Set.range word) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have h := mul_mem_span a 1 (Submodule.subset_span ⟨0, rfl⟩)
  rwa [mul_one] at h

instance finite : FiniteDimensional K A :=
  ⟨by rw [← span_word]; exact Submodule.fg_span (Set.finite_range word)⟩

lemma finrank_A_le : Module.finrank K A ≤ 8 := by
  have h := finrank_range_le_card (R := K) word
  rw [Set.finrank, span_word, finrank_top] at h
  simpa using h

/-! ### 5. simple modules are one-dimensional -/

lemma exists_line {S : Type} [AddCommGroup S] [Module A S] [Nontrivial S] :
    ∃ v : S, v ≠ 0 ∧ (gen Gen.e • v = v ∨ gen Gen.e • v = 0) ∧ gen Gen.x • v = 0 ∧
      gen Gen.b • v = 0 ∧ gen Gen.c • v = 0 := by
  by_cases he : ∀ s : S, gen Gen.e • s = 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : S)
    refine ⟨v, hv, Or.inr (he v), ?_, ?_, ?_⟩
    · rw [← gen_ex, mul_smul, he]
    · rw [← gen_be, mul_smul, he, smul_zero]
    · rw [← gen_ec, mul_smul, he]
  · push Not at he
    obtain ⟨s, hs⟩ := he
    have hx : ∃ v : S, v ≠ 0 ∧ gen Gen.e • v = v ∧ gen Gen.x • v = 0 := by
      have hex : ∀ t : S, gen Gen.e • gen Gen.x • t = gen Gen.x • t := fun t => by
        rw [← mul_smul, gen_ex]
      by_cases h1 : gen Gen.x • gen Gen.e • s = 0
      · exact ⟨_, hs, by rw [← mul_smul, gen_ee], h1⟩
      by_cases h2 : gen Gen.x • gen Gen.x • gen Gen.e • s = 0
      · exact ⟨_, h1, hex _, h2⟩
      by_cases h3 : gen Gen.x • gen Gen.x • gen Gen.x • gen Gen.e • s = 0
      · exact ⟨_, h2, hex _, h3⟩
      · refine ⟨_, h3, hex _, ?_⟩
        rw [← mul_smul, ← mul_smul, ← mul_smul, gen_x4, zero_smul]
    obtain ⟨v, hv, hev, hxv⟩ := hx
    by_cases hb : gen Gen.b • v = 0
    · refine ⟨v, hv, Or.inl hev, hxv, hb, ?_⟩
      rw [← hev, ← mul_smul, gen_ce, zero_smul]
    · refine ⟨_, hb, Or.inr ?_, ?_, ?_, ?_⟩
      · rw [← mul_smul, gen_eb, zero_smul]
      · rw [← mul_smul, gen_xb, zero_smul]
      · rw [← mul_smul, gen_bb, zero_smul]
      · rw [← mul_smul, gen_cb, zero_smul]

theorem split (S : Type) [AddCommGroup S] [Module A S] [Module K S] [IsScalarTower K A S]
    (hS : IsSimpleModule A S) : Module.finrank K S = 1 := by
  have := IsSimpleModule.nontrivial A S
  obtain ⟨v, hv, h1, h2, h3, h4⟩ := exists_line (S := S)
  have key : ∀ a : A, ∃ k : K, k • v = a • v := by
    intro a
    induction a using A_induction with
    | hk k => exact ⟨k, (algebraMap_smul A k v).symm⟩
    | hg s =>
      cases s
      · rcases h1 with h | h
        · exact ⟨1, by rw [h, one_smul]⟩
        · exact ⟨0, by rw [h, zero_smul]⟩
      · exact ⟨0, by rw [h2, zero_smul]⟩
      · exact ⟨0, by rw [h3, zero_smul]⟩
      · exact ⟨0, by rw [h4, zero_smul]⟩
    | ha a b h1 h2 =>
      obtain ⟨k, hk⟩ := h1
      obtain ⟨l, hl⟩ := h2
      exact ⟨k + l, by rw [add_smul, add_smul, hk, hl]⟩
    | hm a b h1 h2 =>
      obtain ⟨k, hk⟩ := h1
      obtain ⟨l, hl⟩ := h2
      refine ⟨l * k, ?_⟩
      rw [mul_smul, mul_smul, ← hl, hk]
      exact (smul_comm a l v).symm
  refine finrank_eq_one v hv fun w => ?_
  obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hv w
  obtain ⟨k, hk⟩ := key a
  exact ⟨k, by rw [hk, ← ha]; rfl⟩

/-! ### 6. the idempotent is primitive -/

def D1 : RepData where
  n := 1
  E := 1
  X := 0
  B := 0
  C := 0
  ee := by decide
  ex := by decide
  xe := by decide
  be := by decide
  eb := by decide
  ec := by decide
  ce := by decide
  x4 := by decide
  bxx := by decide
  cb := by decide
  bc := by decide
  xc := by decide

lemma corner (a : A) : ∃ k l m n : K, gen Gen.e * a * gen Gen.e = k • gen Gen.e + l • gen Gen.x +
    m • (gen Gen.x * gen Gen.x) + n • (gen Gen.x * gen Gen.x * gen Gen.x) := by
  have h : a ∈ Submodule.span K (Set.range word) := by rw [span_word]; trivial
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i, rfl⟩ := ht
    fin_cases i
    · exact ⟨1, 0, 0, 0, by simp [word, gen_ee]⟩
    · exact ⟨1, 0, 0, 0, by simp [word, gen_ee]⟩
    · exact ⟨0, 1, 0, 0, by simp [word, gen_ex, gen_xe]⟩
    · exact ⟨0, 0, 1, 0, by simp [word, ← mul_assoc, gen_ex]; simp [mul_assoc, gen_xe]⟩
    · exact ⟨0, 0, 0, 1, by simp [word, ← mul_assoc, gen_ex]; simp [mul_assoc, gen_xe]⟩
    · exact ⟨0, 0, 0, 0, by simp [word, gen_eb]⟩
    · exact ⟨0, 0, 0, 0, by simp [word, ← mul_assoc, gen_eb]⟩
    · exact ⟨0, 0, 0, 0, by simp [word, mul_assoc, gen_ce]⟩
  | zero => exact ⟨0, 0, 0, 0, by simp⟩
  | add t u _ _ h1 h2 =>
    obtain ⟨k, l, m, n, h⟩ := h1
    obtain ⟨k', l', m', n', h'⟩ := h2
    refine ⟨k + k', l + l', m + m', n + n', ?_⟩
    rw [mul_add, add_mul, h, h']
    simp only [add_smul]
    abel
  | smul r t _ h1 =>
    obtain ⟨k, l, m, n, h⟩ := h1
    refine ⟨r * k, r * l, r * m, r * n, ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, h]
    simp only [mul_smul, smul_add]

lemma corner_aux : ∀ k l m n : K, (0 : Matrix (Fin 1) (Fin 1) K) =
    k • 1 + l • 0 + m • (0 * 0) + n • (0 * 0 * 0) → k = 0 := by decide

lemma corner_zero (f : A) (hf : IsIdempotentElem f) (h : gen Gen.e * f * gen Gen.e = f)
    (h0 : D1.rhoM f = 0) : f = 0 := by
  obtain ⟨k, l, m, n, hk⟩ := corner f
  rw [h] at hk
  have hk0 : k = 0 := by
    have h1 := congrArg D1.rhoM hk
    rw [h0] at h1
    simp only [map_add, map_smul, map_mul, RepData.rhoM_gen] at h1
    exact corner_aux k l m n h1
  subst hk0
  have hu : f = gen Gen.x * (l • 1 + m • gen Gen.x + n • (gen Gen.x * gen Gen.x)) := by
    rw [hk]
    simp [mul_add, mul_assoc]
  have hc : Commute (gen Gen.x) (l • 1 + m • gen Gen.x + n • (gen Gen.x * gen Gen.x)) := by
    refine Commute.add_right (Commute.add_right ?_ ?_) ?_
    · exact (Commute.one_right _).smul_right l
    · exact (Commute.refl _).smul_right m
    · exact ((Commute.refl _).mul_right (Commute.refl _)).smul_right n
  have h4 : f ^ 4 = 0 := by
    rw [hu, hc.mul_pow]
    have : gen Gen.x ^ 4 = 0 := by rw [← gen_x4]; simp only [pow_succ, pow_zero, one_mul]
    rw [this, zero_mul]
  rw [← hf.pow_succ_eq 3]
  exact h4

lemma mat_one_cases : ∀ M N : Matrix (Fin 1) (Fin 1) K, M + N = 1 → M * N = 0 →
    M = 0 ∨ N = 0 := by decide

theorem prim : IsPrimitiveIdempotent (gen Gen.e) := by
  have hE : D1.rhoM (gen Gen.e) = 1 := D1.rhoM_gen Gen.e
  refine ⟨gen_ee, ?_, ?_⟩
  · intro h
    rw [h, map_zero] at hE
    exact absurd hE (by decide)
  · intro f g hf hg hfg hgf h
    have h1 : gen Gen.e * f * gen Gen.e = f := by
      rw [h, add_mul, hf.eq, hgf, add_zero, mul_add, hf.eq, hfg, add_zero]
    have h2 : gen Gen.e * g * gen Gen.e = g := by
      rw [h, add_mul, hg.eq, hfg, zero_add, mul_add, hg.eq, hgf, zero_add]
    have h3 : D1.rhoM f + D1.rhoM g = 1 := by rw [← map_add, ← h, hE]
    have h4 : D1.rhoM f * D1.rhoM g = 0 := by rw [← map_mul, hfg, map_zero]
    rcases mat_one_cases _ _ h3 h4 with h5 | h5
    · exact Or.inl (corner_zero f hf h1 h5)
    · exact Or.inr (corner_zero g hg h2 h5)

/-! ### 7. the two injective modules -/

def I0 : RepData where
  n := 5
  E := !![1,0,0,0,0; 0,1,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,0]
  X := !![0,1,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,0; 0,0,0,0,0]
  B := 0
  C := !![0,0,0,0,1; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0]
  ee := by decide +kernel
  ex := by decide +kernel
  xe := by decide +kernel
  be := by decide +kernel
  eb := by decide +kernel
  ec := by decide +kernel
  ce := by decide +kernel
  x4 := by decide +kernel
  bxx := by decide +kernel
  cb := by decide +kernel
  bc := by decide +kernel
  xc := by decide +kernel

def I1 : RepData where
  n := 3
  E := !![0,0,0; 0,1,0; 0,0,1]
  X := !![0,0,0; 0,0,1; 0,0,0]
  B := !![0,1,0; 0,0,0; 0,0,0]
  C := 0
  ee := by decide +kernel
  ex := by decide +kernel
  xe := by decide +kernel
  be := by decide +kernel
  eb := by decide +kernel
  ec := by decide +kernel
  ce := by decide +kernel
  x4 := by decide +kernel
  bxx := by decide +kernel
  cb := by decide +kernel
  bc := by decide +kernel
  xc := by decide +kernel

def c0 (i : Fin 5) : I0.T →ₗ[K] K := (LinearMap.proj i : (Fin 5 → K) →ₗ[K] K)
def c1 (i : Fin 3) : I1.T →ₗ[K] K := (LinearMap.proj i : (Fin 3 → K) →ₗ[K] K)

lemma c0_ext {v w : I0.T} (h : ∀ i, c0 i v = c0 i w) : v = w := funext h
lemma c1_ext {v w : I1.T} (h : ∀ i, c1 i v = c1 i w) : v = w := funext h

lemma c0_smul (s : Gen) (i : Fin 5) (v : I0.T) :
    c0 i (gen s • v) = ∑ j : Fin 5, (I0.mat s : Matrix (Fin 5) (Fin 5) K) i j * c0 j v :=
  congrFun (I0.gen_smul s v) i
lemma c1_smul (s : Gen) (i : Fin 3) (v : I1.T) :
    c1 i (gen s • v) = ∑ j : Fin 3, (I1.mat s : Matrix (Fin 3) (Fin 3) K) i j * c1 j v :=
  congrFun (I1.gen_smul s v) i

lemma c0_e0 (v : I0.T) : c0 0 (gen Gen.e • v) = c0 0 v := by
  simp only [c0_smul]
  simp [RepData.mat, I0, Fin.sum_univ_succ]
lemma c0_x (v : I0.T) : c0 0 (gen Gen.x • v) = c0 1 v ∧ c0 1 (gen Gen.x • v) = c0 2 v ∧
    c0 2 (gen Gen.x • v) = c0 3 v := by
  simp only [c0_smul]
  simp [RepData.mat, I0, Fin.sum_univ_succ]
lemma c0_c (v : I0.T) : c0 0 (gen Gen.c • v) = c0 4 v := by
  simp only [c0_smul]
  simp [RepData.mat, I0, Fin.sum_univ_succ]
lemma c1_e0 (v : I1.T) : c1 0 (gen Gen.e • v) = 0 := by
  simp only [c1_smul]
  simp [RepData.mat, I1, Fin.sum_univ_succ]
lemma c1_b (v : I1.T) : c1 0 (gen Gen.b • v) = c1 1 v := by
  simp only [c1_smul]
  simp [RepData.mat, I1, Fin.sum_univ_succ]
lemma c1_x (v : I1.T) : c1 1 (gen Gen.x • v) = c1 2 v := by
  simp only [c1_smul]
  simp [RepData.mat, I1, Fin.sum_univ_succ]

section inj
variable {N : Type} [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]

/-- left multiplication as a `K`-linear map -/
noncomputable def lm (a : A) : N →ₗ[K] N := leftMul K a

@[simp] lemma lm_apply (a : A) (v : N) : lm a v = a • v := rfl

noncomputable def I0lin (μ : N →ₗ[K] K) : N →ₗ[K] I0.T :=
  (LinearMap.pi ![μ ∘ₗ lm (gen Gen.e), μ ∘ₗ lm (gen Gen.x), μ ∘ₗ lm (gen Gen.x * gen Gen.x),
    μ ∘ₗ lm (gen Gen.x * gen Gen.x * gen Gen.x), μ ∘ₗ lm (gen Gen.c)] : N →ₗ[K] (Fin 5 → K))

noncomputable def I1lin (μ : N →ₗ[K] K) : N →ₗ[K] I1.T :=
  (LinearMap.pi ![μ ∘ₗ lm (1 - gen Gen.e), μ ∘ₗ lm (gen Gen.b), μ ∘ₗ lm (gen Gen.b * gen Gen.x)] :
    N →ₗ[K] (Fin 3 → K))

lemma c0_I0lin (μ : N →ₗ[K] K) (v : N) (i : Fin 5) : c0 i (I0lin μ v) =
    (![μ (gen Gen.e • v), μ (gen Gen.x • v), μ ((gen Gen.x * gen Gen.x) • v),
      μ ((gen Gen.x * gen Gen.x * gen Gen.x) • v), μ (gen Gen.c • v)] : Fin 5 → K) i := by
  fin_cases i <;> rfl

lemma c1_I1lin (μ : N →ₗ[K] K) (v : N) (i : Fin 3) : c1 i (I1lin μ v) =
    (![μ ((1 - gen Gen.e) • v), μ (gen Gen.b • v), μ ((gen Gen.b * gen Gen.x) • v)] :
      Fin 3 → K) i := by
  fin_cases i <;> rfl

noncomputable def I0hom (μ : N →ₗ[K] K) : N →ₗ[A] I0.T :=
  mkHom (I0lin μ) (fun s v => by
    apply c0_ext
    intro i
    rw [c0_smul]
    simp only [c0_I0lin]
    cases s <;> fin_cases i <;>
      simp [RepData.mat, I0, Fin.sum_univ_succ, smul_smul, mul_assoc, gen_ee, gen_ex, gen_xe,
        gen_eb, gen_ec, gen_ce, gen_cb, gen_xc, gen_cc, gen_xb, gen_cx]
    all_goals simp [← mul_assoc, gen_x4])

noncomputable def I1hom (μ : N →ₗ[K] K) : N →ₗ[A] I1.T :=
  mkHom (I1lin μ) (fun s v => by
    apply c1_ext
    intro i
    rw [c1_smul]
    simp only [c1_I1lin]
    cases s <;> fin_cases i <;>
      simp [RepData.mat, I1, Fin.sum_univ_succ, smul_smul, sub_mul, mul_assoc, gen_ee, gen_ex,
        gen_xe, gen_be, gen_eb, gen_ec, gen_bc, gen_xc, gen_xb, gen_bb]
    all_goals simp [← mul_assoc, gen_bxx])

lemma I0hom_apply (μ : N →ₗ[K] K) (v : N) : c0 0 (I0hom μ v) = μ (gen Gen.e • v) := rfl
lemma I1hom_apply (μ : N →ₗ[K] K) (v : N) : c1 0 (I1hom μ v) = μ ((1 - gen Gen.e) • v) := rfl

theorem hsep (v : N) (hv : v ≠ 0) :
    (∃ f : N →ₗ[A] I0.T, f v ≠ 0) ∨ (∃ f : N →ₗ[A] I1.T, f v ≠ 0) := by
  by_cases h : gen Gen.e • v = 0
  · right
    by_contra hc
    push Not at hc
    refine hv ((Module.forall_dual_apply_eq_zero_iff K v).1 fun μ => ?_)
    have h1 := I1hom_apply μ v
    rw [hc, map_zero, sub_smul, h, sub_zero, one_smul] at h1
    exact h1.symm
  · left
    by_contra hc
    push Not at hc
    refine h ((Module.forall_dual_apply_eq_zero_iff K _).1 fun μ => ?_)
    have h1 := I0hom_apply μ v
    rw [hc, map_zero] at h1
    exact h1.symm

omit [Module K N] [IsScalarTower K A N] in
lemma I0_hom_ext (f : N →ₗ[A] I0.T) (h : ∀ v, c0 0 (f v) = 0) : f = 0 := by
  have h1 : ∀ v, c0 1 (f v) = 0 := fun v => by rw [← (c0_x (f v)).1, ← map_smul]; exact h _
  have h2 : ∀ v, c0 2 (f v) = 0 := fun v => by rw [← (c0_x (f v)).2.1, ← map_smul]; exact h1 _
  have h3 : ∀ v, c0 3 (f v) = 0 := fun v => by rw [← (c0_x (f v)).2.2, ← map_smul]; exact h2 _
  have h4 : ∀ v, c0 4 (f v) = 0 := fun v => by rw [← c0_c (f v), ← map_smul]; exact h _
  refine LinearMap.ext fun v => c0_ext fun i => ?_
  rw [LinearMap.zero_apply, map_zero]
  fin_cases i
  exacts [h v, h1 v, h2 v, h3 v, h4 v]

omit [Module K N] [IsScalarTower K A N] in
lemma I1_hom_ext (f : N →ₗ[A] I1.T) (h : ∀ v, c1 0 (f v) = 0) : f = 0 := by
  have h1 : ∀ v, c1 1 (f v) = 0 := fun v => by rw [← c1_b (f v), ← map_smul]; exact h _
  have h2 : ∀ v, c1 2 (f v) = 0 := fun v => by rw [← c1_x (f v), ← map_smul]; exact h1 _
  refine LinearMap.ext fun v => c1_ext fun i => ?_
  rw [LinearMap.zero_apply, map_zero]
  fin_cases i
  exacts [h v, h1 v, h2 v]

noncomputable def pairing : ((N →ₗ[A] I0.T) × (N →ₗ[A] I1.T)) →ₗ[K] (N →ₗ[K] K) where
  toFun p := c0 0 ∘ₗ p.1.restrictScalars K + c1 0 ∘ₗ p.2.restrictScalars K
  map_add' p q := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' k p := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add]

lemma pairing_apply (p : (N →ₗ[A] I0.T) × (N →ₗ[A] I1.T)) (v : N) :
    pairing p v = c0 0 (p.1 v) + c1 0 (p.2 v) := rfl

lemma pairing_injective : Function.Injective (pairing (N := N)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨f, h⟩ hp
  have hp' : ∀ v, c0 0 (f v) + c1 0 (h v) = 0 := fun v => by
    rw [← pairing_apply (f, h) v, hp, LinearMap.zero_apply]
  have hf : ∀ v, c0 0 (f v) = 0 := fun v => by
    have h1 := hp' (gen Gen.e • v)
    rwa [f.map_smul, h.map_smul, c0_e0, c1_e0, add_zero] at h1
  have hh : ∀ v, c1 0 (h v) = 0 := fun v => by
    have h1 := hp' v
    rwa [hf, zero_add] at h1
  rw [I0_hom_ext f hf, I1_hom_ext h hh]
  rfl

instance hom_finite [FiniteDimensional K N] (D : RepData) : FiniteDimensional K (N →ₗ[A] D.T) :=
  Module.Finite.of_injective (LinearMap.restrictScalarsₗ K A N D.T K)
    (LinearMap.restrictScalars_injective K)

theorem hN [FiniteDimensional K N] :
    Module.finrank K (N →ₗ[A] I0.T) + Module.finrank K (N →ₗ[A] I1.T) ≤ Module.finrank K N := by
  rw [← Module.finrank_prod, ← Subspace.dual_finrank_eq (K := K) (V := N)]
  exact LinearMap.finrank_le_finrank_of_injective pairing_injective

end inj

/-! ### 8. nonsplit criterion -/

noncomputable def RepData.homMat {D D' : RepData} (f : D.T →ₗ[A] D'.T) : Matrix (Fin D'.n) (Fin D.n) K :=
  LinearMap.toMatrix' (f.restrictScalars K : (Fin D.n → K) →ₗ[K] (Fin D'.n → K))

lemma RepData.homMat_mulVec {D D' : RepData} (f : D.T →ₗ[A] D'.T) (v : D.T) :
    (RepData.homMat f).mulVec v = f v :=
  LinearMap.toMatrix'_mulVec (f.restrictScalars K : (Fin D.n → K) →ₗ[K] (Fin D'.n → K)) v

lemma mat_ext_mulVec {m n : ℕ} {M N : Matrix (Fin m) (Fin n) K}
    (h : ∀ v : Fin n → K, M.mulVec v = N.mulVec v) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

lemma RepData.homMat_comm {D D' : RepData} (f : D.T →ₗ[A] D'.T) (s : Gen) :
    D'.mat s * RepData.homMat f = RepData.homMat f * D.mat s := by
  apply mat_ext_mulVec
  intro (v : D.T)
  refine (Matrix.mulVec_mulVec _ _ _).symm.trans (Eq.trans ?_ (Matrix.mulVec_mulVec _ _ _))
  have h1 : (RepData.homMat f).mulVec ((D.mat s).mulVec v) = f (gen s • v) :=
    (RepData.homMat_mulVec f _).trans (congrArg f (D.gen_smul s v).symm)
  have h2 : (D'.mat s).mulVec ((RepData.homMat f).mulVec v) = gen s • f v :=
    (congrArg (Matrix.mulVec (D'.mat s)) (RepData.homMat_mulVec f v)).trans
      (D'.gen_smul s (f v)).symm
  exact h2.trans ((f.map_smul (gen s) v).symm.trans h1.symm)

lemma trace_comm_zero {m n : ℕ} (Ds : Matrix (Fin n) (Fin n) K) (Ss : Matrix (Fin m) (Fin m) K)
    (P : Matrix (Fin n) (Fin m) K) (B : Matrix (Fin m) (Fin n) K) (h : Ss * B = B * Ds) :
    Matrix.trace ((Ds * P - P * Ss) * B) = 0 := by
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc P, Matrix.trace_mul_comm Ds, sub_self]

theorem nonsplit (D : RepData) (m : ℕ) (S : Fin m → RepData)
    (G : ∀ i, Matrix (Fin D.n) (Fin (S i).n) K) (θ : Matrix (Fin D.n) (Fin D.n) K)
    (P : ∀ i, Gen → Matrix (Fin D.n) (Fin (S i).n) K)
    (hP : ∀ i, θ * G i =
      (D.mat Gen.e * P i Gen.e - P i Gen.e * (S i).mat Gen.e) +
      (D.mat Gen.x * P i Gen.x - P i Gen.x * (S i).mat Gen.x) +
      (D.mat Gen.b * P i Gen.b - P i Gen.b * (S i).mat Gen.b) +
      (D.mat Gen.c * P i Gen.c - P i Gen.c * (S i).mat Gen.c))
    (hθ : Matrix.trace θ = 1) (β : ∀ i, D.T →ₗ[A] (S i).T) :
    ¬ ∀ y : D.T, ∑ i, (G i).mulVec (β i y) = (y : Fin D.n → K) := by
  intro hy
  have h1 : ∑ i, G i * RepData.homMat (β i) = 1 := by
    apply mat_ext_mulVec
    intro v
    rw [Matrix.sum_mulVec, Matrix.one_mulVec]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hy v)
    exact (Matrix.mulVec_mulVec _ _ _).symm.trans
      (congrArg (Matrix.mulVec (G i)) (RepData.homMat_mulVec (β i) v))
  have h2 : Matrix.trace θ = 0 := by
    rw [← Matrix.mul_one θ, ← h1, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Matrix.mul_assoc, hP i, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      trace_comm_zero _ _ _ _ (RepData.homMat_comm (β i) Gen.e),
      trace_comm_zero _ _ _ _ (RepData.homMat_comm (β i) Gen.x),
      trace_comm_zero _ _ _ _ (RepData.homMat_comm (β i) Gen.b),
      trace_comm_zero _ _ _ _ (RepData.homMat_comm (β i) Gen.c)]
    simp
  rw [hθ] at h2
  exact one_ne_zero h2

/-! ### 9. vertex dimension -/

lemma finrank_vertex (D : RepData) :
    Module.finrank K (LinearMap.range (leftMul K (M := D.T) (gen Gen.e))) = D.E.rank := by
  have h : leftMul K (M := D.T) (gen Gen.e) =
      (Matrix.mulVecLin D.E : (Fin D.n → K) →ₗ[K] (Fin D.n → K)) :=
    LinearMap.ext fun v => D.gen_smul Gen.e v
  rw [h]
  rfl

lemma le_finrank_vertex (D : RepData) (r : ℕ) (hr : r ≤ D.n)
    (hE : D.E = Matrix.diagonal (fun i => if i.val < r then 1 else 0)) :
    r ≤ Module.finrank K (LinearMap.range (leftMul K (M := D.T) (gen Gen.e))) := by
  rw [finrank_vertex, hE, Matrix.rank_diagonal]
  have h := Fintype.card_le_of_injective
    (fun i : Fin r => (⟨⟨i.val, i.isLt.trans_le hr⟩, by simp⟩ :
      {j : Fin D.n // (if j.val < r then (1 : K) else 0) ≠ 0}))
    (fun i j hij => by simpa [Fin.ext_iff] using hij)
  simpa using h


noncomputable def nL : List ℕ := [
  2, 4, 1, 2, 3, 4, 5, 3, 2, 8, 6, 6, 4, 7, 3, 11, 7, 4, 6, 5, 9, 5, 11, 10, 10, 7, 5, 3, 12, 5,
  11, 6, 14, 10, 7, 13, 9, 8, 18, 15, 8, 13, 9, 8, 9, 19, 12, 7, 5, 4, 14, 10, 15, 13, 17, 9, 11,
  6, 18, 7, 16, 14, 17, 13, 9, 8, 15, 10, 13, 8, 21, 16, 8, 19, 11, 14, 25, 17, 9, 20, 14, 14,
  12, 26, 18, 6, 9, 20, 12, 18, 12, 24, 15, 6, 22, 12, 16, 10, 25, 16, 10, 19, 13, 13, 23, 17, 7,
  17, 10, 21, 11, 15, 11, 11, 8, 16, 4, 12, 9, 5, 1, 0]

noncomputable def tauL : List ℕ := [
  3, 14, 26, 121, 31, 2, 49, 57, 64, 69, 8, 86, 93, 97, 12, 103, 13, 106, 121, 120, 110, 112, 17,
  18, 115, 117, 19, 118, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 4, 38,
  39, 5, 0, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 6, 58, 59, 60, 61,
  62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 9, 76, 77, 10, 78, 79, 80, 81, 82, 83, 84, 85,
  87, 88, 89, 90, 91, 92, 11, 94, 95, 96, 98, 99, 100, 101, 102, 104, 105, 107, 108, 15, 16, 109,
  1, 111, 113, 114, 116, 121]

noncomputable def srcL : List (List ℕ) := [
  [5], [16], [31], [2], [2, 37], [4, 3], [55], [64], [69, 7], [8, 75], [9], [92], [97],
  [12, 103], [13], [107, 13], [14, 15], [110], [120, 17], [18], [115, 17], [115], [20, 18],
  [19, 22], [20, 21, 117], [118, 24], [23], [25, 119], [24, 22], [24], [28, 23], [26, 30],
  [28, 29, 25], [27, 32], [33], [32, 30], [32], [35, 31], [35, 36, 33], [34, 38], [39], [38, 37],
  [38], [41, 4], [5, 43], [41, 42, 39], [40, 45], [44, 0], [47], [46], [45, 43], [45], [50, 44],
  [47, 52], [50, 51, 46], [49, 54], [53, 48], [56], [54, 52], [54], [58, 53], [56, 60],
  [58, 59, 55], [6, 62], [61, 57], [63], [62, 60], [62], [66, 61], [64, 68], [66, 67, 63],
  [65, 70], [71], [70, 68], [70], [73, 69], [73, 74, 71], [72, 76], [77], [76, 75], [76],
  [79, 9], [10, 81], [79, 80, 77], [78, 83], [82], [84], [83, 81], [83], [87, 82], [85, 89],
  [87, 88, 84], [86, 91], [90], [91, 89], [91], [94, 90], [93, 96], [94, 95, 92], [11, 98], [99],
  [98, 96], [98], [101, 97], [101, 102, 99], [100, 104], [105], [104, 103], [104],
  [107, 108, 105], [106, 109], [109, 15], [109], [111, 16], [1, 113], [111, 112, 110], [114],
  [115, 113], [117, 114], [116, 118], [119], []]

noncomputable def wL : List ℕ := [
  0x5a00000024, 0x6d00000051000000370000001b, 61, 62, 0x580000003e00000022,
  0x1000000590000003f00000023, 0x5d0000004100000043000000270000000b, 0x2a000000460000007c,
  0x470000002b, 0xa000000620000004600000048000000480000002c0000002c00000010,
  0xb0000006300000047000000490000002d00000011, 0x670000004b0000004d000000310000003100000015,
  0x690000004f0000003300000017, 0x120000006a0000005000000050000000340000003400000018,
  0x130000005100000035,
  0x130000006b0000006b0000004f00000051000000510000003500000035000000350000001900000019,
  0x140000006c000000500000005200000036000000360000001a, 0x5100000053000000370000001b,
  0x520000003600000054000000380000001c00000000, 0x5300000055000000390000001d00000001,
  0x160000006e00000052000000540000005400000038000000380000001c0000001c,
  0x6e0000005400000038000000380000001c,
  0x170000006f0000005300000037000000550000005500000039000000390000001d0000001d00000001,
  0x18000000700000005400000056000000560000003a0000003a0000001e0000001e00000002,
  0x170000006f0000005300000055000000550000003900000039000000390000001d0000001d,
  0x7000000054000000560000003a0000003a0000001e0000001e, 0x1900000071000000570000003b0000001f,
  0x570000003b0000001f,
  0x1800000070000000540000003800000056000000560000003a0000003a0000003a0000001e0000001e00000002,
  0x1800000054000000560000003a0000001e,
  0x19000000710000005500000057000000570000003b0000003b0000003b0000001f0000001f00000003,
  0x1a00000072000000580000003c0000003c00000020,
  0x190000007100000055000000550000003900000057000000570000003b0000003b0000003b0000001f0000001f0000001f00000003,
  0x1a000000560000003a00000058000000580000003c0000003c000000200000002000000004,
  0x1b000000570000003b000000590000003d0000002100000005,
  0x1a00000072000000560000005600000058000000580000003c0000003c0000003c00000020000000200000002000000004,
  0x72000000560000003a000000580000003c0000003c000000200000002000000004,
  0x1b0000007300000057000000590000003d0000003d0000002100000021,
  0x1b0000007300000057000000570000003b0000005900000059000000590000003d0000003d0000003d0000003d000000210000002100000021000000210000000500000005,
  0x1c0000007400000058000000580000003c0000005a0000005a0000003e0000003e0000003e0000002200000022000000220000000600000006,
  0x75000000590000005b0000003f0000003f000000230000002300000007,
  0x1c00000074000000580000003c0000005a0000005a0000003e0000003e0000003e00000022000000220000002200000006,
  0x1c000000580000005a0000005a0000003e0000003e000000220000002200000006,
  0x590000003d0000005b0000003f0000003f000000230000002300000007,
  0x20000005a0000003e0000005c0000004000000040000000240000002400000008,
  0x1d0000001d0000007500000059000000590000003d0000005b0000005b0000005b0000003f0000003f0000003f0000003f000000230000002300000023000000230000000700000007,
  0x1e000000760000005a0000005c0000005c00000040000000400000004000000024000000240000002400000008,
  0x5b0000003f0000005d00000041000000250000002500000009, 0x400000005e00000042000000260000000a,
  0x1f0000005d0000004100000025,
  0x1e0000005a0000005a0000003e0000005c0000005c0000004000000040000000400000002400000024000000240000000800000008,
  0x1e000000760000005a0000003e0000005c0000004000000040000000240000002400000008,
  0x1f000000030000005b0000005b0000003f0000005d0000005d0000004100000041000000410000002500000025000000250000000900000009,
  0x200000005c0000005c000000400000005e0000005e00000042000000420000002600000026000000260000000a0000000a,
  0x1f000000770000005b0000005b0000003f0000005d0000005d00000041000000410000004100000041000000250000002500000025000000250000000900000009,
  0x200000005c000000400000005e000000420000004200000026000000260000000a,
  0x210000005d000000410000005f0000005f000000430000004300000027000000270000000b0000000b,
  0x220000005e0000006000000044000000280000000c,
  0x2000000004000000780000005c0000005c000000400000005e0000005e00000042000000420000004200000042000000260000002600000026000000260000000a0000000a,
  0x5c0000005e000000420000004200000026000000260000000a,
  0x21000000790000005d0000005d000000410000005f0000005f000000430000004300000043000000270000002700000027000000270000000b0000000b,
  0x220000007a0000005e0000004200000060000000600000004400000044000000440000002800000028000000280000000c0000000c,
  0x21000000050000005d0000005d000000410000005f0000005f00000043000000430000004300000043000000270000002700000027000000270000000b0000000b,
  0x60000005e0000005e00000042000000600000004400000044000000440000002800000028000000280000000c0000000c,
  0x230000007b0000005f00000061000000450000004500000029000000290000000d,
  0x70000005f00000061000000450000004500000029000000290000000d,
  0x220000005e0000005e000000420000006000000060000000440000004400000044000000280000002800000028000000280000000c0000000c,
  0x22000000060000005e0000004200000060000000440000004400000028000000280000000c,
  0x230000005f0000004300000061000000610000004500000045000000450000002900000029000000290000000d0000000d,
  0x24000000600000006200000046000000460000002a0000002a0000000e,
  0x23000000070000005f0000005f0000005f000000430000004300000061000000610000004500000045000000450000004500000029000000290000002900000029000000290000000d0000000d0000000d,
  0x240000000800000060000000600000004400000062000000620000004600000046000000460000002a0000002a0000002a0000002a0000000e0000000e,
  0x25000000610000004500000063000000470000002b0000002b0000000f,
  0x2400000008000000600000006000000044000000440000006200000062000000460000004600000046000000460000002a0000002a0000002a0000002a0000000e0000000e0000000e,
  0x6000000060000000440000006200000046000000460000002a0000002a0000002a0000000e0000000e,
  0x2500000009000000610000006100000045000000630000004700000047000000470000002b0000002b0000002b0000000f0000000f,
  0x2500000009000000610000006100000061000000450000004500000063000000630000006300000047000000470000004700000047000000470000002b0000002b0000002b0000002b0000002b0000002b0000000f0000000f0000000f0000000f,
  0x260000006200000062000000460000004600000064000000640000004800000048000000480000002c0000002c0000002c0000002c000000100000001000000010,
  0x63000000470000006500000049000000490000002d0000002d0000001100000011,
  0x260000000a000000620000006200000062000000460000006400000064000000480000004800000048000000480000002c0000002c0000002c0000002c0000002c000000100000001000000010,
  0x260000000a000000620000004600000064000000640000004800000048000000480000002c0000002c0000002c0000001000000010,
  0xb000000630000006300000047000000650000004900000049000000490000002d0000002d0000002d0000002d0000001100000011,
  0xc000000640000006400000048000000660000004a0000004a0000002e0000002e0000002e0000001200000012,
  0x27000000270000000b000000630000006300000063000000470000004700000065000000650000006500000049000000490000004900000049000000490000002d0000002d0000002d0000002d0000002d0000002d00000011000000110000001100000011,
  0x280000000c00000064000000640000004800000066000000660000004a0000004a0000004a0000004a0000002e0000002e0000002e0000002e000000120000001200000012,
  0x65000000670000004b0000002f0000002f00000013,
  0x290000000d00000065000000670000004b0000004b0000002f0000002f00000013,
  0x280000000c0000006400000064000000480000004800000066000000660000004a0000004a0000004a0000004a0000002e0000002e0000002e0000002e0000002e000000120000001200000012,
  0x28000000640000006400000048000000660000004a0000004a0000002e0000002e0000002e0000001200000012,
  0x290000000d0000006500000065000000490000004900000067000000670000004b0000004b0000004b0000002f0000002f0000002f0000002f000000130000001300000013,
  0x2a000000660000004a00000068000000680000004c0000004c0000003000000030000000300000001400000014,
  0x290000000d000000650000006500000065000000490000004900000067000000670000004b0000004b0000004b0000004b0000004b0000002f0000002f0000002f0000002f0000002f0000002f00000013000000130000001300000013,
  0x2a0000000e00000066000000660000004a000000680000004c0000004c0000004c000000300000003000000030000000300000001400000014,
  0x2b0000004b000000690000004d0000003100000015,
  0x2a0000000e0000006600000066000000660000004a0000004a00000068000000680000004c0000004c0000004c0000004c000000300000003000000030000000300000003000000014000000140000001400000014,
  0xe000000660000004a000000680000004c0000004c0000004c0000003000000030000000300000001400000014,
  0x2b00000067000000670000004b00000069000000690000004d0000004d0000004d00000031000000310000003100000031000000150000001500000015,
  0x2c000000680000004c0000006a0000004e0000004e00000032000000320000001600000016,
  0x2b0000000f0000000f0000006700000067000000670000004b0000004b00000069000000690000004d0000004d0000004d0000004d0000004d00000031000000310000003100000031000000310000003100000015000000150000001500000015,
  0x1000000068000000680000004c0000004c0000006a0000004e0000004e0000004e00000032000000320000003200000032000000160000001600000016,
  0x11000000690000004d0000006b0000004f0000004f00000033000000330000001700000017,
  0x2c0000001000000068000000680000004c0000006a0000006a0000004e0000004e0000004e0000004e0000003200000032000000320000003200000032000000160000001600000016,
  0x2c0000001000000068000000680000004c0000006a0000004e0000004e0000003200000032000000320000001600000016,
  0x2d00000011000000690000004d0000006b0000004f0000004f0000004f0000003300000033000000330000001700000017,
  0x2d000000110000006900000069000000690000004d0000004d0000006b0000006b0000004f0000004f0000004f0000004f00000033000000330000003300000033000000330000003300000017000000170000001700000017,
  0x2e000000120000006a0000006a0000004e0000006c0000006c00000050000000500000005000000034000000340000003400000034000000180000001800000018,
  0x2f0000006b0000006d00000051000000350000003500000019,
  0x2e000000120000006a0000006a0000004e0000004e0000006c00000050000000500000005000000034000000340000003400000034000000180000001800000018,
  0x6a0000004e0000006c00000050000000500000003400000034000000340000001800000018,
  0x2f000000130000006b0000006b0000004f0000004f0000006d0000006d00000051000000510000005100000051000000350000003500000035000000350000003500000019000000190000001900000019,
  0x300000006c000000500000006e00000052000000520000003600000036000000360000001a0000001a,
  0x140000006c0000006c000000500000006e000000520000005200000052000000360000003600000036000000360000001a0000001a0000001a,
  0x30000000140000006c000000500000006e000000520000005200000036000000360000001a0000001a,
  0x150000006d000000510000006f00000053000000530000003700000037000000370000001b0000001b,
  0x6e00000052000000700000005400000038000000380000001c0000001c,
  0x31000000150000006d0000006d000000510000006f000000530000005300000053000000370000003700000037000000370000001b0000001b0000001b,
  0x7100000055000000390000001d,
  0x32000000160000006e000000520000007000000054000000540000003800000038000000380000001c0000001c,
  0x330000006f00000053000000710000005500000039000000390000001d0000001d,
  0x340000001e0000003a0000005600000072, 53, 0]

noncomputable def EL : List ℕ := [
  1, 0x200000001, 1, 1, 0x200000001, 0x200000001, 0x40000000200000001, 0x40000000200000000,
  0x200000001, 0x1000000008000000040000000200000001, 0x40000000200000001,
  0x8000000040000000200000001, 0x40000000200000001, 0x1000000008000000040000000200000001,
  0x200000001, 0x40000000200000001000000008000000040000000200000001, 0x8000000040000000200000001,
  0x40000000200000001, 0x8000000040000000200000001, 0x8000000040000000200000001,
  0x200000001000000008000000040000000200000001, 0x8000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001, 0x1000000008000000040000000200000001,
  0x40000000200000001, 0x40000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001, 0x40000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001, 0x8000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001, 0x8000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001, 0x1000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001, 0x200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001, 0x8000000040000000200000001, 0x40000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001, 0x8000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001, 0x200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001, 0x200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x1000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001,
  0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001,
  0x8000000040000000200000001, 0x8000000040000000200000001000000008000000040000000200000001,
  0x200000001000000008000000040000000200000001, 0x8000000040000000200000001, 0, 0]

noncomputable def XL : List ℕ := [
  0, 0x100000000, 0, 0, 0x100000000, 0x100000000, 0x20000000100000000, 0x400000000, 0x100000000,
  0x400000002000000010000000000000000, 0x20000000100000000, 0x6000000010000000000000000,
  0x20000000100000000, 0x400000002000000000000000100000000, 0x100000000,
  0x18000000140000000200000000000000010000000000000000, 0x6000000010000000000000000,
  0x20000000100000000, 0x4000000020000000100000000, 0x4000000020000000100000000,
  0x80000000400000002000000010000000000000000, 0x4000000010000000100000000,
  0x10000000080000000400000002000000000000000100000000,
  0x10000000080000000400000002000000000000000100000000,
  0x8000000040000000000000002000000010000000000000000, 0x800000002000000030000000000000000,
  0x20000000100000000, 0x20000000100000000,
  0x1000000008000000000000000400000002000000000000000100000000, 0x20000000100000000,
  0x1000000008000000000000000400000002000000000000000100000000, 0x2000000000000000100000000,
  0x2000000010000000080000000c0000000200000000000000000000000100000000,
  0x10000000080000000400000002000000010000000000000000, 0x4000000020000000100000000,
  0x2000000010000000080000000c0000000200000000000000000000000100000000,
  0x80000000400000002000000000000000100000000, 0x400000002000000030000000000000000,
  0x200000000800000004000000020000000100000001800000004000000020000000000000000000000010000000000000000,
  0x40000000a00000001000000008000000040000000000000002000000010000000000000000,
  0x80000000400000002000000000000000100000000,
  0x400000001000000008000000040000000600000001000000000000000000000000,
  0x10000000080000000400000002000000000000000100000000,
  0x100000000400000002000000010000000000000000, 0x100000000400000002000000010000000000000000,
  0x20000000100000000400000002000000010000000080000000c000000020000000100000000000000000000000000000000,
  0x400000001000000008000000040000000200000000000000000000000100000000,
  0x800000004000000010000000000000000, 0x4000000020000000100000000, 0x20000000100000000,
  0x80000000400000001000000008000000040000000200000001000000000000000000000000,
  0x80000000400000006000000010000000000000000,
  0x80000000400000001000000008000000040000000200000001000000000000000000000000,
  0x400000002000000010000000080000000200000001000000000000000000000000,
  0x3000000028000000020000000100000000800000004000000000000000200000001000000000000000000000000,
  0x80000000400000002000000010000000100000000,
  0x2000000010000000080000000400000002000000010000000000000000, 0x4000000020000000100000000,
  0x3000000028000000020000000100000000800000004000000000000000200000001000000000000000000000000,
  0x100000000400000002000000010000000000000000,
  0x18000000140000000200000001000000008000000000000000200000001000000000000000000000000,
  0xc0000000a00000001000000008000000040000000000000002000000010000000000000000,
  0x3000000028000000020000000100000000800000004000000000000000200000001000000000000000000000000,
  0x800000001000000008000000040000000200000000000000010000000000000000,
  0x180000000400000002000000000000000100000000, 0x100000000400000002000000010000000000000000,
  0x18000000140000000200000001000000008000000000000000200000001000000000000000000000000,
  0x100000000400000002000000010000000000000000,
  0xc0000000a00000001000000008000000040000000000000002000000010000000000000000,
  0x180000000400000002000000000000000100000000,
  0x60000000500000000800000004000000020000000100000000400000004000000020000000100000000000000000000000000000000,
  0x10000000080000000200000000800000004000000020000000000000001000000000000000000000000,
  0x800000004000000010000000000000000,
  0x300000002800000004000000020000000100000000800000004000000040000000200000001000000000000000000000000,
  0x6000000010000000080000000200000001000000000000000000000000,
  0x600000001000000008000000040000000200000002000000010000000000000000,
  0x40000000180000001400000002000000008000000040000000200000001000000008000000000000000400000004000000020000000100000000000000000000000000000000,
  0x3000000028000000040000000200000001000000004000000020000000100000000000000000000000000000000,
  0x30000000080000000400000002000000010000000000000000,
  0x80000000300000000800000002000000010000000080000000400000000000000020000000200000001000000000000000000000000,
  0xc0000000a00000001000000008000000040000000000000002000000010000000000000000,
  0x100000000200000000800000004000000020000000000000001000000010000000000000000,
  0x4000000010000000040000000200000000000000010000000000000000,
  0x40000000200000000c00000002000000010000000040000000200000001000000008000000040000000000000002000000020000000100000000000000000000000000000000,
  0x600000001800000004000000020000000100000000800000000000000040000000200000001000000000000000000000000,
  0x800000004000000010000000000000000, 0x180000000400000002000000000000000100000000,
  0x80000000400000000800000004000000010000000080000000400000002000000000000000100000001000000000000000000000000,
  0x6000000008000000040000000200000002000000010000000000000000,
  0x2000000010000000040000000200000000800000004000000020000000000000001000000000000000000000000,
  0x400000002000000010000000080000000200000001000000000000000000000000,
  0x600000005000000002000000010000000080000000200000001000000008000000040000000200000000000000010000000100000000000000000000000000000000,
  0xc0000000100000002800000024000000020000000200000000000000010000000000000000,
  0x4000000020000000100000000,
  0x18000000140000000100000000800000004000000010000000080000000400000002000000000000000100000000000000000000000000000000,
  0x800000001000000008000000040000000200000001000000010000000000000000,
  0x3000000028000000040000000200000001000000004000000020000000100000000000000000000000000000000,
  0x30000000080000000400000002000000010000000000000000,
  0x300000002800000002000000010000000080000000400000001000000000000000080000000400000002000000000000000100000000000000000000000000000000,
  0x20000000040000000200000000800000004000000020000000100000001000000000000000000000000,
  0x20000000080000000400000002000000010000000000000000,
  0x60000000500000000800000004000000020000000100000000000000004000000020000000100000000000000000000000000000000,
  0x4000000010000000040000000200000000000000010000000000000000,
  0x600000001000000008000000040000000000000002000000010000000000000000,
  0x1800000014000000030000000280000002400000022000000008000000000000000400000002000000010000000000000000000000000000000000000000,
  0x2000000010000000040000000100000000800000004000000000000000200000001000000000000000000000000,
  0x800000004000000010000000000000000,
  0x18000000060000000500000004800000004000000000000000200000001000000000000000000000000,
  0x6000000010000000080000000200000001000000000000000000000000,
  0x10000000060000000100000000c0000000a000000090000000080000000400000000000000020000000100000000000000000000000000000000,
  0x6000000010000000080000000200000001000000000000000000000000,
  0x20000000040000000300000002800000004000000020000000000000001000000000000000000000000,
  0x30000000080000000400000002000000010000000000000000,
  0x40000000100000000c0000000200000001000000000000000000000000,
  0x100000000800000002000000010000000000000000,
  0x20000000040000000300000002800000004000000020000000000000001000000000000000000000000,
  0x4000000020000000100000000, 0x40000000100000000c0000000200000001000000000000000000000000,
  0x100000000800000002000000010000000000000000, 0x80000000400000002, 0, 0]

noncomputable def BL : List ℕ := [
  0x100000000, 0x2000000010000000000000000, 0, 0, 0x10000000000000000, 0x10000000000000000,
  0x200000001000000000000000000000000, 2, 0, 0x4000000010000000000000000000000000000000000000000,
  0x200000001000000000000000000000000, 0x40000000100000000000000000000000000000000,
  0x2000000000000000000000000, 0x60000000000000000000000000000000000000000, 0,
  0x100000000c0000000200000000000000000000000000000000000000000000000000000000,
  0x40000000100000000000000000000000000000000, 0x1000000000000000000000000,
  0x20000000100000000000000000000000000000000, 0x200000000000000000000000000000000,
  0x800000003000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000,
  0x10000000060000000100000000000000000000000000000000000000000000000000000000,
  0x100000000600000000000000000000000000000000000000000000000000000000,
  0x180000000300000000000000000000000000000000000000000000000000000000,
  0x4000000010000000000000000000000000000000000000000, 0x2000000000000000000000000, 0,
  0x3000000006000000010000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000,
  0x30000000060000000000000000000000000000000000000000000000000000000000000000,
  0x600000000000000000000000000000000,
  0x60000000080000000600000001000000000000000000000000000000000000000000000000000000000000000000000000,
  0x40000000100000000000000000000000000000000000000000000000000000000,
  0x20000000100000000000000000000000000000000,
  0x600000000800000006000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000600000001000000000000000000000000000000000000000000000000,
  0xc000000020000000000000000000000000000000000000000,
  0x180000000300000002c0000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x8000000018000000040000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000006000000000000000000000000000000000000000000000000,
  0x300000000c00000001000000000000000000000000000000000000000000000000000000000000000000000000,
  0x600000000000000000000000000000000000000000000000000000000,
  0x600000001000000000000000000000000000000000000000000000000,
  0x600000001000000000000000000000000000000000000000000000000,
  0xc000000020000000180000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x6000000006000000000000000000000000000000000000000000000000000000000000000000000000,
  0x6000000010000000000000000000000000000000000000000, 0x100000000000000000000000000000000, 0,
  0x100000000c0000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x180000000400000001000000000000000000000000000000000000000000000000,
  0x100000000c0000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000c00000001000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000100000000c00000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x400000001000000000000000000000000000000000000000000000000,
  0x8000000010000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000,
  0x200000000100000000c00000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x6000000000000000000000000000000000000000000000000,
  0x100000000100000000c000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80000000080000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000c00000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x180000000400000003000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000002000000000000000000000000000000000000000000000000,
  0x6000000000000000000000000000000000000000000000000,
  0x100000000c000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x600000001000000000000000000000000000000000000000000000000,
  0x80000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000000000,
  0x80000000200000001800000004000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x300000000c000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x6000000010000000000000000000000000000000000000000,
  0x4000000010000000040000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000c000000010000000000000000000000000000000000000000000000000000000000000000,
  0x100000000400000002000000000000000000000000000000000000000000000000000000000000000000000000,
  0x30000000080000000200000000c00000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x40000000180000000200000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80000000100000000000000000000000000000000000000000000000000000000,
  0xc00000002000000008000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x30000000080000000300000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1800000004000000030000000000000000000000000000000000000000000000000000000000000000,
  0x18000000040000000100000000800000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000100000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x60000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000000000,
  0x600000001000000004000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000004000000020000000000000000000000000000000000000000000000000000000000000000,
  0x30000000080000000400000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xc00000002000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000c00000002000000004000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000040000000200000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x10000000060000000100000000400000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x800000003000000000000000000000000000000000000000000000000000000000000000000000000,
  0x400000001800000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80000000100000000000000000000000000000000000000000000000000000000,
  0x100000000600000001000000004000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000005000000006000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x40000000300000000000000000000000000000000000000000000000000000000,
  0x4000000018000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1800000004000000030000000000000000000000000000000000000000000000000000000000000000,
  0x800000001000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000008000000030000000080000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x600000000800000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x60000000000000000000000000000000000000000,
  0x400000001000000004000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xc000000020000000000000000000000000000000000000000000000000000000000000000,
  0x180000001200000000400000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xc000000020000000000000000000000000000000000000000000000000000000000000000,
  0x6000000048000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80000000100000000000000000000000000000000000000000000000000000000,
  0x18000000010000000000000000000000000000000000000000000000000000000000000000,
  0xc00000001000000000000000000000000000000000000000000000000,
  0x6000000048000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0, 0x18000000010000000000000000000000000000000000000000000000000000000000000000,
  0xc00000001000000000000000000000000000000000000000000000000, 0, 0, 0]

noncomputable def CL : List ℕ := [
  0, 0, 0, 2, 0, 0x800000000, 0, 0, 0, 0x8000000080000000000000000000000000,
  0x200000000000000000, 0, 0, 0x4000000000000000000000000000000000, 0x400000000,
  0x400000000000000000000000000000000000000000000000000, 0x40000000000000000000000000, 0, 0, 0,
  0x1000000000000000000000000000000000000000000, 0,
  0x400000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000, 0, 0x100000000000000000, 0,
  0x80000000000000000000000000000000000000000000000000000000000, 0x100000000000000000,
  0x40000000000000000000000000000000000000000000000000000000000, 0x20000000000000000000000000,
  0x20000000000000000000000000000000000000000000000000000000000000000000,
  0x200000002000000000000000000000000000000000000000000, 0x40000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000, 0,
  0x8000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x40000000000000000000000000000000000000000000000000000000000000000000, 0,
  0x100000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000, 0, 0x100000000000000000000000000,
  0x40000000400000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x8000000000000000000000000000000000000000000000000000000000000000000, 0, 0,
  0x80000000000000000,
  0x2000000020000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000,
  0x4000000040000000000000000000000020000000000000000000000000000000000000000000,
  0x10000000100000000000000000000000000000000000000000000000000000000000,
  0x100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x40000000400000000000000000000000000000000000000000000000000, 0x20000000000000000000000000,
  0x200000002000000000000000000000000000000010000000000000000000000000000000000000000000000000000,
  0, 0x800000008000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000020000000000000000000000000000000000000000000000000000000000000000000,
  0x100000001000000000000000000000000000000008000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000, 0x80000000000000000000000000,
  0x400000004000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000000100000000000000000000000000,
  0x1000000010000000000000000000000000000000000000000000000000000000000000000000,
  0x800000000000000000000000000000000000000000,
  0x10000000100000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x800000008000000000000000000000004000000000000000000000000000000000000000000000000000,
  0x8000000000000000000000000000000000,
  0x40000000400000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0, 0x20000000100000000000000000000000000000000000000000000000000000000000,
  0x100000001000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0,
  0x80000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000020000000100000001000000010000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000000000000,
  0x8000000000000000000000000000000000000000000,
  0x20000000200000003000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000001000000010000000100000001000000000000000000000000000000000000000000000000000000000000,
  0, 0x1000000008000000080000000000000000000000000,
  0x8000000080000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80000000000000000000000000000000000000000000000000000000000,
  0x200000002000000000000000000000001000000000000000000000000000000000000000000000000000000000000,
  0x8000000080000000000000000000000000000000000000000000000000000000000,
  0x80000000800000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x4000000000000000200000002000000000000000000000000000000000000000000000000000,
  0x20000000000000000000000000,
  0x2000000020000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x800000000000000000000000000000000000000000000000000,
  0x80000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000,
  0x1000000010000000080000000800000008000000080000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000000000000000000000000,
  0x4000000040000000200000002000000020000000200000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000008000000000000000000000000000000000000000000,
  0x10000000080000000800000008000000000000000000000000000000000000000000,
  0x400000004000000020000000200000002000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000001000000000000000000000000800000000000000000000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000,
  0x1000000008000000080000000800000000000000000000000000000000000000000000000000000000000, 0,
  0x10000000000000000800000008000000080000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x40000000000000000000000000000000000000000000000000000000000,
  0x40000000400000000000000000000000000000000000000000000000000000000000,
  0x400000002000000020000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000000, 0,
  0x800000000000000040000000400000000000000000000000000000000000000000000000000000000000, 0,
  0x80000000000000004000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000, 16, 0, 0]

noncomputable def GmL : List (List ℕ) := [
  [0x400000001], [0x20000000100000000400000001], [4], [1], [0x100000000, 0x200000000800000002],
  [0x40000000200000001, 0x2000000000000000100000000], [0x8000000040000000100000000400000001],
  [0x40000001000000080], [0x1000000004, 0x200000004],
  [0x2000000000000000100000000, 0x1000000008000000020000000080000000c0000000100000001800000002],
  [0x800000004000000020000000100000000400000001],
  [0x10000000040000000100000000200000003000000002], [0x100000000200000000800000002],
  [0x80000000000000004000000000000000200000001, 0x8000000040000000080000000c0000000100000001800000002],
  [0x400000001000000004],
  [0x800000004000000060000000100000000200000003000000004000000020000000700000000400000006, 0x4000000000000000200000000000000010000000080000000000000004000000020000000000000001],
  [0x4000000000000000000000002000000000000000100000000, 0x400000002000000008000000040000000100000000800000002],
  [0x100000000400000001000000002],
  [0x100000000000000000000000000000000, 0x80000000000000004000000020000000100000000],
  [0x2000000008000000040000000200000001],
  [0x40000000300000000800000000800000018000000028000000180000000300000001, 0x8000000000000000400000000000000020000000000000001],
  [0x100000000380000000580000004800000005],
  [0x10000000080000000400000000000000020000000100000000800000004000000020000000100000000, 0x200000001000000000000000080000000000000004000000000000000200000001],
  [0x1000000000000000080000000000000004000000000000000200000001, 0x400000002000000010000000040000000200000001000000008000000040000000200000001],
  [0x100000000800000004000000020000000100000000000000008000000040000000200000001, 0x100000000000000008000000080000000600000004000000040000000100000001, 0x40000000200000001000000006000000040000000040000001c000000100000000300000002],
  [0x800000004000000010000000080000000c0000000200000001, 0x100000000800000002000000004000000180000000100000003],
  [0x20000000100000000400000001000000004], [0x100000000800000002, 0x20000000400000008],
  [0x2000000010000000080000000000000004000000020000000100000000800000004000000020000000100000000, 0x4000000020000000100000000800000004000000020000000000000001000000008000000040000000200000001],
  [0x20000000080000000600000000c00000003],
  [0x80000000400000002000000008000000040000000200000001000000008000000040000000200000001, 0x20000000100000000800000004000000020000000000000001000000008000000040000000200000001],
  [0x100000000800000004000000000000000200000001, 0x4000000020000000080000000200000001000000004],
  [0x80000000400000000000000020000000100000000800000004000000020000000100000000800000000000000040000000200000001, 0x1000000000000000080000000000000000000000040000000000000002000000020000000000000001000000000000000000000000, 0x4000000020000000200000000000000010000000100000000c000000080000000800000001000000030000000200000000],
  [0x40000000000000002000000000000000100000000, 0x200000000c0000000200000001800000010000000030000000200000000e0000000c00000001],
  [0x200000001000000008000000040000000100000000400000001],
  [0x2000000010000000080000000400000001000000008000000040000000200000001000000008000000040000000200000001, 0x400000002000000000000000100000000800000004000000020000000100000000800000000000000040000000200000001],
  [0x10000000040000000200000000800000006000000010000000040000000200000001],
  [0x100000000800000004000000010000000040000000200000000800000004, 0x2000000010000000000000000800000004000000020000000000000001],
  [0x10000000080000000400000002000000000000000000000001000000008000000000000000400000002000000010000000000000000800000004000000020000000000000001, 0x10000000080000000800000004000000020000000000000000000000008000000100000000000000000000000020000000400000004000000000000000100000000, 0x2000000000000000100000000000000008000000060000000200000006000000018000000080000000800000018000000060000000200000000000000060000000100000001],
  [0x400000000000000000000000200000001000000000000000080000000000000000000000040000000000000000000000020000000000000001, 0x200000001000000004000000080000000200000001400000018000000018000000240000003000000000800000024000000300000000300000002],
  [0x200000001000000002000000008000000040000000100000000800000002],
  [0x20000000100000000800000002000000010000000080000000200000001000000008000000020000000100000000800000002, 0x80000000400000002000000000000000000000001000000000000000080000000400000000000000020000000100000000],
  [0x200000000c00000000800000004000000008000000040000000180000000400000001],
  [0x40000000200000001000000004000000020000000080000000400000001, 0x400000000000000000000000000000002000000000000000100000000],
  [0x80000000400000000000000000000000000000002000000000000000100000000, 0x8000000040000000200000001000000008000000040000000200000001],
  [0x10000000080000000000000004000000020000000000000001000000008000000000000000400000002000000010000000000000000800000004000000020000000000000001, 0x100000000000000000000000080000000000000000000000060000000400000004000000018000000100000001000000010000000060000000400000004000000000000000100000000, 0x40000000400000002000000018000000080000000400000003000000010000000000000000e0000000a000000080000000000000001c0000001400000010000000100000000300000001],
  [0x8000000040000000000000002000000000000000100000000800000000000000040000000200000001, 0x60000000100000000c00000000400000018000000004000000080000003000000000c000000080000003000000003],
  [0x80000000400000002000000010000000040000000200000001, 0x2000000000000000000000000000000000000000100000000],
  [0x2000000010000000080000000400000001], [0x800000001000000004000000008],
  [0x4000000008000000040000000200000001000000008000000020000000100000000800000002000000010000000080000000200000001, 0x800000004000000000000000200000000000000010000000080000000000000004000000020000000000000001],
  [0x2000000010000000040000000200000000c000000018000000140000000180000000400000001],
  [0x20000000000000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x10000000000000000800000004000000000000000200000000000000010000000080000000000000004000000020000000000000001],
  [0x4000000020000000000000001000000000000000080000000000000004000000020000000000000001, 0x4000000010000000080000000400000002000000010000000080000000400000001000000008000000040000000200000001],
  [0x200000000000000010000000080000000400000002000000010000000000000000800000004000000020000000000000001000000008000000040000000200000001, 0x20000000100000000800000008000000040000000200000002000000018000000100000001000000000000000020000000400000004000000000000000100000001, 0x800000004000000020000000000000000000000018000000100000000600000003000000020000000200000000c0000000600000004000000040000000100000000],
  [0x80000000000000000000000040000000000000002000000000000000100000000, 0x10000000020000000100000000400000000c0000002800000000c0000002800000001],
  [0x100000000800000002000000010000000080000000400000002000000010000000080000000200000001, 0x100000000000000008000000000000000400000000000000020000000000000001],
  [0x4000000020000000080000000200000000800000002],
  [0x100000000000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x40000000200000000000000010000000080000000400000002000000010000000000000000800000004000000020000000000000001000000008000000040000000200000001],
  [0x600000000c000000018000000040000000180000000400000003],
  [0x20000000080000000400000002000000010000000080000000400000002000000010000000080000000200000001000000008000000040000000200000001, 0x1000000000000000080000000400000002000000010000000080000000000000004000000020000000000000001000000008000000040000000200000001],
  [0x40000000000000002000000010000000080000000400000000000000020000000100000000000000008000000040000000200000001, 0x800000004000000020000000080000000400000002000000010000000080000000400000002000000010000000080000000200000001],
  [0x2000000010000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x400000000000000000000000200000000000000008000000180000000800000008000000020000000600000002000000020000000100000000, 0x10000000000000000800000008000000040000000200000002000000018000000100000001000000000000000060000000400000004000000000000000100000001],
  [0x1000000008000000000000000000000000000000040000000000000000000000020000000000000001, 0x800000006000000040000000100000000c000000018000000040000001000000001800000004000000100000000300000002],
  [0x20000000100000000800000002000000008000000040000000100000000800000002, 0x200000000000000010000000080000000000000004000000000000000200000001],
  [0x100000000800000001000000008000000040000000100000000800000002],
  [0x100000000400000002000000010000000080000000400000002000000010000000080000000200000001000000008000000040000000200000001, 0x80000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001],
  [0x10000000080000000200000001000000004000000028000000240000000280000002400000001],
  [0x4000000020000000080000000400000002000000010000000080000000400000002000000010000000080000000200000001, 0x2000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001],
  [0x10000000040000000200000001000000008000000040000000200000001, 0x100000000800000002000000008000000040000000100000000800000002],
  [0x40000000000000000000000020000000100000000000000008000000040000000200000000000000010000000080000000400000000000000020000000100000000800000004000000000000000200000001, 0x2000000010000000080000000000000000000000040000000000000002000000020000000180000001000000000000000000000000600000004000000000000000000000000000000010000000000000000, 0x100000000c000000040000000c0000000200000002000000010000000000000000e0000000a000000020000000a00000001c00000014000000040000001400000008000000030000000100000003],
  [0x800000000000000040000000000000000000000020000000000000001000000008000000000000000000000004000000020000000000000001, 0x1000000008000000050000000600000000c0000000100000002000000005000000060000000c0000000050000000c800000060000000c00000000500000006],
  [0x800000002000000008000000040000000100000000200000001000000002],
  [0x100000000800000004000000020000000080000000400000002000000010000000080000000400000002000000010000000080000000400000002000000010000000040000000200000001, 0x1000000000000000000000000800000000000000040000000200000001000000000000000080000000400000002000000000000000100000000800000004000000000000000200000001],
  [0x2000000010000000040000000300000000200000001000000002000000010000000080000000200000001],
  [0x4000000020000000100000000800000004000000010000000040000000200000001000000004000000020000000100000000400000002, 0x8000000000000000000000004000000000000000200000000000000010000000080000000000000004000000020000000000000001],
  [0x40000000200000000000000010000000080000000400000002000000000000000100000000800000000000000040000000200000001000000008000000000000000000000004000000020000000100000000800000000000000040000000200000001, 0x60000000400000004000000010000000100000000800000000000000000000000600000004000000040000000400000004000000018000000040000001000000010000000100000001000000003000000020000000200000002, 0x800000004000000030000000100000000000000008000000000000000600000002000000040000000180000000c000000080000000000000018000000028000000140000000c00000008000000000000002800000003000000010000000000000003],
  [0x8000000000000000400000000000000020000000000000001000000000000000000000000800000000000000000000000400000002000000000000000000000001, 0x1000000001000000060000000040000000800000003800000030000000008000000440000005000000000200000021000000240000001c000000002000000090000000c],
  [0x80000000200000000800000002000000010000000040000000200000000400000002],
  [0x100000000800000004000000020000000100000000800000002000000010000000040000000200000001000000008000000020000000100000000800000004000000020000000080000000400000002, 0x200000001000000000000000080000000400000002000000000000000100000000000000008000000040000000200000000000000000000000100000000800000004000000000000000200000001],
  [0x10000000080000000300000000c00000001000000008000000030000000280000002400000000c0000000a0000000900000000600000005],
  [0x4000000020000000100000000400000002000000008000000040000000200000000800000004000000020000000100000000400000002, 0x8000000000000000400000002000000000000000000000001000000018000000000000000000000004000000060000000000000001],
  [0x200000000000000010000000080000000000000000000000040000000000000000000000020000000000000001, 0x20000000100000000800000004000000020000000100000000800000002000000010000000080000000200000001],
  [0x80000000400000002000000010000000080000000000000004000000000000000200000001000000000000000080000000400000002000000010000000000000000800000004000000020000000100000000800000000000000040000000200000001, 0x200000000000000010000000080000000800000000000000040000000000000001000000020000000200000000a0000000c000000040000000c00000000000000014000000180000001000000008000000180000000000000001000000020000000200000000, 0x1000000010000000000000000c0000000800000008000000030000000100000000c000000040000000000000001800000028000000200000002000000020000000030000000500000000800000040000000400000004000000003000000050000000400000004],
  [0x1000000008000000000000000400000000000000000000000200000001000000000000000000000000800000004000000000000000200000001, 0x3000000008000000030000000200000000c00000000800000030000000018000000140000001000000070000000006000000050000000400000034000000003000000020000000e],
  [0x4000000008000000040000000100000000800000002],
  [0x200000001000000008000000010000000040000000200000000400000002000000004],
  [0x200000000800000004000000020000000080000000400000002000000010000000040000000200000001000000008000000020000000100000000800000004000000020000000080000000400000002, 0x2000000010000000080000000000000004000000000000000200000000000000010000000080000000400000000000000020000000100000000800000004000000000000000200000001],
  [0x1000000006000000010000000040000000180000000280000000400000001c000000120000000100000000600000001],
  [0x800000004000000020000000100000000800000004000000020000000100000000800000004000000020000000080000000400000002000000010000000040000000200000001, 0x80000000400000002000000000000000100000000000000008000000000000000400000002000000000000000100000000800000004000000000000000200000001],
  [0x2000000000000000000000001000000000000000080000000000000004000000020000000000000001, 0x200000000800000002000000008000000040000000200000001000000004000000020000000100000000400000002],
  [0x800000004000000000000000200000001000000008000000040000000200000001000000000000000080000000400000002000000010000000000000000800000004000000020000000100000000800000000000000040000000200000001, 0x8000000000000000200000004000000000000000100000001000000008000000080000000200000004000000040000000000000000000000004000000080000000800000018000000000000000000000001000000020000000200000000, 0x20000000100000000c000000040000000400000002000000000000000180000001000000003000000048000000500000001000000050000000030000000480000005000000040000000100000005000000006000000010000000200000002],
  [0x1000000008000000000000000400000000000000020000000000000001000000008000000000000000000000004000000020000000000000001, 0x8000000040000000180000003000000002000000008000000014000000180000004800000000e00000009000000040000002c0000000030000000a],
  [0x8000000020000000100000000400000001000000002],
  [0x800000004000000020000000100000000800000004000000020000000100000000800000004000000020000000100000000800000002000000010000000080000000400000002000000008000000040000000200000001, 0x20000000100000000000000008000000040000000200000001000000008000000040000000000000002000000010000000080000000000000004000000020000000100000000800000000000000040000000200000001],
  [0x4000000008000000060000000180000000300000000800000004000000018000000020000000100000000600000001],
  [0x200000000800000004000000010000000040000000200000001000000008000000040000000100000000800000004000000020000000080000000400000002, 0x800000000000000040000000200000001000000008000000000000000400000002000000000000000100000000800000004000000000000000200000001],
  [0x20000000000000001000000008000000000000000400000000000000020000000000000001, 0x8000000040000000100000000800000002000000010000000040000000200000000400000002],
  [0x200000000000000010000000080000000400000002000000010000000080000000400000002000000000000000100000000800000004000000020000000000000001000000008000000040000000200000001000000008000000040000000200000001, 0x80000000000000004000000040000000400000002000000000000000100000000000000006000000040000000c000000040000000400000000c000000080000001800000008000000000000000800000001000000030000000100000001, 0x4000000020000000200000001800000010000000000000000400000004000000020000000200000001800000004000000080000000800000000000000038000000240000002800000028000000080000000000000003000000020000000200000000],
  [0x2000000000000000100000000000000000000000000000000800000000000000000000000400000006000000000000000000000001, 0xc000000008000000100000000600000004000000018000000018000000040000005000000000c000000010000000a000000280000000060000000100000004],
  [0x8000000040000000100000000400000002000000010000000040000000200000000400000002],
  [0x1000000008000000020000000100000000400000001000000008000000040000000200000001000000008000000020000000100000000800000004000000020000000080000000400000002, 0x8000000000000000400000002000000010000000080000000400000000000000020000000100000000800000000000000040000000200000001000000008000000040000000200000001],
  [0x1000000004000000030000000280000000200000000800000002800000024000000014000000020000001100000000a00000009],
  [0x40000000200000001000000004000000020000000080000000400000002000000008000000040000000200000000400000002, 0x200000000000000010000000080000000400000000000000020000000100000000000000008000000040000000200000001],
  [0x4000000020000000000000001000000008000000000000000400000002000000010000000080000000400000002000000010000000000000000800000004000000020000000100000000800000000000000040000000200000001, 0x10000000080000000600000004000000000000000100000000000000008000000080000000600000002000000060000000600000001c000000080000001800000008000000080000000800000003000000020000000000000000, 0x8000000060000000200000002000000018000000080000000400000000000000038000000100000003000000010000000070000000180000005000000010000000500000000000000007000000050000000100000005],
  [0x200000000000000010000000080000000000000004000000000000000200000001000000000000000000000000800000004000000000000000200000001, 0x40000000200000000c000000180000000300000000400000008000000014000000180000001000000000a000000010000000c00000028000000005000000060000000c],
  [0x10000000040000000080000000200000000400000002000000004],
  [0x40000000200000001000000008000000020000000100000000800000002000000010000000080000000200000001000000008000000040000000080000000400000002, 0x100000000800000000000000040000000000000002000000010000000080000000400000002000000000000000100000000800000004000000000000000200000001],
  [0x40000000100000000c00000002800000024000000014000000120000001100000000200000001],
  [0x100000000800000004000000020000000100000000800000000000000040000000000000002000000010000000080000000000000004000000020000000100000000800000000000000040000000200000001, 0x200000002000000010000000100000000800000000000000060000000400000000000000000000000180000001400000004000000140000001400000003000000020000000200000002, 0x10000000080000000600000004000000010000000000000000c000000040000000300000001800000008000000180000000500000003800000020000000300000002000000006000000030000000200000000],
  [0x4000000020000000000000001000000000000000080000000000000004000000020000000000000001, 0x10000000020000000080000000600000000a0000001c00000000500000016000000040000000010000000a],
  [0x800000004000000020000000100000000400000001000000008000000040000000100000000800000004000000020000000080000000400000002, 0x400000002000000030000000080000000000000000000000040000000600000000000000010000000080000001c000000000000000200000003],
  [0x100000000800000006000000018000000020000000040000000200000000a0000000900000000600000005],
  [0x400000002000000008000000040000000200000001000000004000000020000000100000000400000002, 0x4000000020000000100000000000000000000000080000000000000004000000020000000000000001],
  [0x800000004000000000000000000000000000000020000000000000001, 0x20000000100000000800000004000000010000000080000000200000001],
  [0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x40000000200000001000000000000000080000000400000003000000010000000200000000c00000004000000000000000c000000030000000100000003, 0x400000000000000020000000200000001000000008000000060000000400000000000000018000000140000000400000014000000030000000200000002],
  [0x20000000100000000800000002],
  [0x80000000400000002000000008000000040000000200000001000000004000000020000000100000000400000002, 0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001],
  [0x8000000020000000100000000800000004000000010000000080000000200000001, 0x8000000040000000200000001000000008000000040000000200000001],
  [0x1000000020000000400000008, 0x10000000002000000080000001000000020], [16], []]

noncomputable def UmL : List (List ℕ) := [
  [0x2000000000000000100000000], [0x4000000000000000000000002000000000000000100000000],
  [0x100000000800000004000000000000000200000001], [0],
  [4, 0x2000000010000000000000000800000004000000020000000000000001], [0x100000000, 1],
  [0x80000000000000000000000040000000000000002000000000000000100000000],
  [0x200000000000000010000000080000000000000004000000000000000200000001],
  [0x10000000040000000200000001000000008000000040000000200000001, 0x40000001000000080],
  [0x1000000004, 0x8000000000000000000000004000000000000000200000000000000010000000080000000000000004000000020000000000000001],
  [0x2000000000000000100000000],
  [0x1000000008000000000000000400000000000000020000000000000001000000008000000000000000000000004000000020000000000000001],
  [0x20000000000000001000000008000000000000000400000000000000020000000000000001],
  [0x100000000200000000800000002, 0x200000000000000010000000080000000400000000000000020000000100000000000000008000000040000000200000001],
  [0x80000000000000004000000000000000200000001],
  [0x100000000800000000000000040000000000000002000000010000000080000000400000002000000000000000100000000800000004000000000000000200000001, 0x8000000040000000080000000c0000000100000001800000002],
  [0x400000001000000004, 0x4000000000000000200000000000000010000000080000000000000004000000020000000000000001],
  [0x4000000020000000000000001000000000000000080000000000000004000000020000000000000001], [0, 0],
  [0x100000000000000000000000000000000],
  [0x400000000000000020000000200000001000000008000000060000000400000000000000018000000140000000400000014000000030000000200000002, 0x100000000400000001000000002],
  [0x40000000200000001000000000000000080000000400000003000000010000000200000000c00000004000000000000000c000000030000000100000003],
  [0x8000000000000000400000000000000020000000000000001, 0x80000000000000004000000020000000100000000],
  [0x2000000008000000040000000200000001, 0x200000001000000000000000080000000000000004000000000000000200000001],
  [0x40000000300000000800000000800000018000000028000000180000000300000001, 0x100000000380000000580000004800000005, 0x80000000400000002000000008000000040000000200000001000000004000000020000000100000000400000002],
  [0x8000000020000000100000000800000004000000010000000080000000200000001, 0x40000000200000001000000006000000040000000040000001c000000100000000300000002],
  [0x1000000000000000080000000000000004000000000000000200000001],
  [0x800000004000000010000000080000000c0000000200000001, 0x10000000002000000080000001000000020],
  [0x100000000800000004000000020000000100000000000000008000000040000000200000001, 0x10000000080000000400000000000000020000000100000000800000004000000020000000100000000],
  [0x100000000000000008000000080000000600000004000000040000000100000001],
  [0x4000000020000000100000000800000004000000020000000000000001000000008000000040000000200000001, 0x400000002000000010000000040000000200000001000000008000000040000000200000001],
  [0x20000000100000000400000001000000004, 0x20000000100000000800000004000000020000000000000001000000008000000040000000200000001],
  [0x2000000010000000080000000000000004000000020000000100000000800000004000000020000000100000000, 0x20000000080000000600000000c00000003, 0x100000000800000002000000004000000180000000100000003],
  [0x100000000800000002, 0x4000000020000000200000000000000010000000100000000c000000080000000800000001000000030000000200000000],
  [0x40000000000000002000000000000000100000000],
  [0x80000000400000000000000020000000100000000800000004000000020000000100000000800000000000000040000000200000001, 0x80000000400000002000000008000000040000000200000001000000008000000040000000200000001],
  [0x1000000000000000080000000000000000000000040000000000000002000000020000000000000001000000000000000000000000],
  [0x400000002000000000000000100000000800000004000000020000000100000000800000000000000040000000200000001, 0x4000000020000000080000000200000001000000004],
  [0x2000000010000000080000000400000001000000008000000040000000200000001000000008000000040000000200000001, 0x10000000040000000200000000800000006000000010000000040000000200000001, 0x200000000c0000000200000001800000010000000030000000200000000e0000000c00000001],
  [0x200000001000000008000000040000000100000000400000001, 0x2000000000000000100000000000000008000000060000000200000006000000018000000080000000800000018000000060000000200000000000000060000000100000001],
  [0x400000000000000000000000200000001000000000000000080000000000000000000000040000000000000000000000020000000000000001],
  [0x10000000080000000400000002000000000000000000000001000000008000000000000000400000002000000010000000000000000800000004000000020000000000000001, 0x100000000800000004000000010000000040000000200000000800000004],
  [0x10000000080000000800000004000000020000000000000000000000008000000100000000000000000000000020000000400000004000000000000000100000000],
  [0x80000000400000002000000000000000000000001000000000000000080000000400000000000000020000000100000000, 0x200000000800000002],
  [0x40000000200000001, 0x400000000000000000000000000000002000000000000000100000000],
  [0x20000000100000000800000002000000010000000080000000200000001000000008000000020000000100000000800000002, 0x200000000c00000000800000004000000008000000040000000180000000400000001, 0x200000001000000004000000080000000200000001400000018000000018000000240000003000000000800000024000000300000000300000002],
  [0x200000001000000002000000008000000040000000100000000800000002, 0x40000000400000002000000018000000080000000400000003000000010000000000000000e0000000a000000080000000000000001c0000001400000010000000100000000300000001],
  [0x80000000400000000000000000000000000000002000000000000000100000000, 0x400000001],
  [0x2000000000000000000000000000000000000000100000000],
  [0x8000000040000000000000002000000000000000100000000800000000000000040000000200000001],
  [0x10000000080000000000000004000000020000000000000001000000008000000000000000400000002000000010000000000000000800000004000000020000000000000001, 0x40000000200000001000000004000000020000000080000000400000001],
  [0x100000000000000000000000080000000000000000000000060000000400000004000000018000000100000001000000010000000060000000400000004000000000000000100000000],
  [0x800000004000000000000000200000000000000010000000080000000000000004000000020000000000000001, 0x8000000040000000200000001000000008000000040000000200000001],
  [0x80000000400000002000000010000000040000000200000001, 0x10000000000000000800000004000000000000000200000000000000010000000080000000000000004000000020000000000000001],
  [0x4000000008000000040000000200000001000000008000000020000000100000000800000002000000010000000080000000200000001, 0x2000000010000000040000000200000000c000000018000000140000000180000000400000001, 0x60000000100000000c00000000400000018000000004000000080000003000000000c000000080000003000000003],
  [0x800000001000000004000000008, 0x800000004000000020000000000000000000000018000000100000000600000003000000020000000200000000c0000000600000004000000040000000100000000],
  [0x4000000020000000000000001000000000000000080000000000000004000000020000000000000001, 0x2000000010000000080000000400000001],
  [0x100000000000000008000000000000000400000000000000020000000000000001],
  [0x200000000000000010000000080000000400000002000000010000000000000000800000004000000020000000000000001000000008000000040000000200000001, 0x20000000000000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001],
  [0x20000000100000000800000008000000040000000200000002000000018000000100000001000000000000000020000000400000004000000000000000100000001],
  [0x40000000200000000000000010000000080000000400000002000000010000000000000000800000004000000020000000000000001000000008000000040000000200000001, 0x4000000010000000080000000400000002000000010000000080000000400000001000000008000000040000000200000001],
  [0x100000000800000002000000010000000080000000400000002000000010000000080000000200000001, 0x1000000000000000080000000400000002000000010000000080000000000000004000000020000000000000001000000008000000040000000200000001],
  [0x100000000000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x600000000c000000018000000040000000180000000400000003, 0x10000000020000000100000000400000000c0000002800000000c0000002800000001],
  [0x8000000040000000100000000400000001, 0x10000000000000000800000008000000040000000200000002000000018000000100000001000000000000000060000000400000004000000000000000100000001],
  [0x40000000000000002000000010000000080000000400000000000000020000000100000000000000008000000040000000200000001, 0x4000000020000000080000000200000000800000002],
  [0x1000000008000000000000000000000000000000040000000000000000000000020000000000000001],
  [0x2000000010000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x20000000080000000400000002000000010000000080000000400000002000000010000000080000000200000001000000008000000040000000200000001],
  [0x400000000000000000000000200000000000000008000000180000000800000008000000020000000600000002000000020000000100000000],
  [0x80000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x800000004000000020000000080000000400000002000000010000000080000000400000002000000010000000080000000200000001],
  [0x20000000100000000800000002000000008000000040000000100000000800000002, 0x2000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001],
  [0x100000000400000002000000010000000080000000400000002000000010000000080000000200000001000000008000000040000000200000001, 0x10000000080000000200000001000000004000000028000000240000000280000002400000001, 0x800000006000000040000000100000000c000000018000000040000001000000001800000004000000100000000300000002],
  [0x100000000800000001000000008000000040000000100000000800000002, 0x100000000c000000040000000c0000000200000002000000010000000000000000e0000000a000000020000000a00000001c00000014000000040000001400000008000000030000000100000003],
  [0x800000000000000040000000000000000000000020000000000000001000000008000000000000000000000004000000020000000000000001],
  [0x40000000000000000000000020000000100000000000000008000000040000000200000000000000010000000080000000400000000000000020000000100000000800000004000000000000000200000001, 0x4000000020000000080000000400000002000000010000000080000000400000002000000010000000080000000200000001],
  [0x2000000010000000080000000000000000000000040000000000000002000000020000000180000001000000000000000000000000600000004000000000000000000000000000000010000000000000000],
  [0x1000000000000000000000000800000000000000040000000200000001000000000000000080000000400000002000000000000000100000000800000004000000000000000200000001, 0x100000000800000002000000008000000040000000100000000800000002],
  [0x100000000800000004000000020000000080000000400000002000000010000000080000000400000002000000010000000080000000400000002000000010000000040000000200000001, 0x2000000010000000040000000300000000200000001000000002000000010000000080000000200000001, 0x1000000008000000050000000600000000c0000000100000002000000005000000060000000c0000000050000000c800000060000000c00000000500000006],
  [0x800000002000000008000000040000000100000000200000001000000002, 0x800000004000000030000000100000000000000008000000000000000600000002000000040000000180000000c000000080000000000000018000000028000000140000000c00000008000000000000002800000003000000010000000000000003],
  [0x8000000000000000400000000000000020000000000000001000000000000000000000000800000000000000000000000400000002000000000000000000000001],
  [0x40000000200000000000000010000000080000000400000002000000000000000100000000800000000000000040000000200000001000000008000000000000000000000004000000020000000100000000800000000000000040000000200000001, 0x4000000020000000100000000800000004000000010000000040000000200000001000000004000000020000000100000000400000002],
  [0x60000000400000004000000010000000100000000800000000000000000000000600000004000000040000000400000004000000018000000040000001000000010000000100000001000000003000000020000000200000002],
  [0x200000001000000000000000080000000400000002000000000000000100000000000000008000000040000000200000000000000000000000100000000800000004000000000000000200000001, 0x1000000008000000020000000080000000c0000000100000001800000002],
  [0x800000004000000020000000100000000400000001, 0x8000000000000000400000002000000000000000000000001000000018000000000000000000000004000000060000000000000001],
  [0x100000000800000004000000020000000100000000800000002000000010000000040000000200000001000000008000000020000000100000000800000004000000020000000080000000400000002, 0x10000000080000000300000000c00000001000000008000000030000000280000002400000000c0000000a0000000900000000600000005, 0x1000000001000000060000000040000000800000003800000030000000008000000440000005000000000200000021000000240000001c000000002000000090000000c],
  [0x80000000200000000800000002000000010000000040000000200000000400000002, 0x1000000010000000000000000c0000000800000008000000030000000100000000c000000040000000000000001800000028000000200000002000000020000000030000000500000000800000040000000400000004000000003000000050000000400000004],
  [0x200000000000000010000000080000000000000000000000040000000000000000000000020000000000000001],
  [0x1000000008000000000000000400000000000000000000000200000001000000000000000000000000800000004000000000000000200000001],
  [0x80000000400000002000000010000000080000000000000004000000000000000200000001000000000000000080000000400000002000000010000000000000000800000004000000020000000100000000800000000000000040000000200000001, 0x4000000020000000100000000400000002000000008000000040000000200000000800000004000000020000000100000000400000002],
  [0x200000000000000010000000080000000800000000000000040000000000000001000000020000000200000000a0000000c000000040000000c00000000000000014000000180000001000000008000000180000000000000001000000020000000200000000],
  [0x2000000010000000080000000000000004000000000000000200000000000000010000000080000000400000000000000020000000100000000800000004000000000000000200000001, 0x20000000100000000800000004000000020000000100000000800000002000000010000000080000000200000001],
  [0x4000000008000000040000000100000000800000002, 0x80000000400000002000000000000000100000000000000008000000000000000400000002000000000000000100000000800000004000000000000000200000001],
  [0x200000000800000004000000020000000080000000400000002000000010000000040000000200000001000000008000000020000000100000000800000004000000020000000080000000400000002, 0x1000000006000000010000000040000000180000000280000000400000001c000000120000000100000000600000001, 0x3000000008000000030000000200000000c00000000800000030000000018000000140000001000000070000000006000000050000000400000034000000003000000020000000e],
  [0x200000001000000008000000010000000040000000200000000400000002000000004, 0x20000000100000000c000000040000000400000002000000000000000180000001000000003000000048000000500000001000000050000000030000000480000005000000040000000100000005000000006000000010000000200000002],
  [0x2000000000000000000000001000000000000000080000000000000004000000020000000000000001],
  [0x800000004000000000000000200000001000000008000000040000000200000001000000000000000080000000400000002000000010000000000000000800000004000000020000000100000000800000000000000040000000200000001, 0x800000004000000020000000100000000800000004000000020000000100000000800000004000000020000000080000000400000002000000010000000040000000200000001],
  [0x8000000000000000200000004000000000000000100000001000000008000000080000000200000004000000040000000000000000000000004000000080000000800000018000000000000000000000001000000020000000200000000],
  [0x20000000100000000000000008000000040000000200000001000000008000000040000000000000002000000010000000080000000000000004000000020000000100000000800000000000000040000000200000001, 0x200000000800000002000000008000000040000000200000001000000004000000020000000100000000400000002],
  [0x8000000020000000100000000400000001000000002, 0x800000000000000040000000200000001000000008000000000000000400000002000000000000000100000000800000004000000000000000200000001],
  [0x800000004000000020000000100000000800000004000000020000000100000000800000004000000020000000100000000800000002000000010000000080000000400000002000000008000000040000000200000001, 0x4000000008000000060000000180000000300000000800000004000000018000000020000000100000000600000001, 0x8000000040000000180000003000000002000000008000000014000000180000004800000000e00000009000000040000002c0000000030000000a],
  [0x10000000040000000100000000200000003000000002, 0x4000000020000000200000001800000010000000000000000400000004000000020000000200000001800000004000000080000000800000000000000038000000240000002800000028000000080000000000000003000000020000000200000000],
  [0x2000000000000000100000000000000000000000000000000800000000000000000000000400000006000000000000000000000001],
  [0x200000000000000010000000080000000400000002000000010000000080000000400000002000000000000000100000000800000004000000020000000000000001000000008000000040000000200000001000000008000000040000000200000001, 0x200000000800000004000000010000000040000000200000001000000008000000040000000100000000800000004000000020000000080000000400000002],
  [0x80000000000000004000000040000000400000002000000000000000100000000000000006000000040000000c000000040000000400000000c000000080000001800000008000000000000000800000001000000030000000100000001],
  [0x8000000000000000400000002000000010000000080000000400000000000000020000000100000000800000000000000040000000200000001000000008000000040000000200000001, 0x8000000040000000100000000800000002000000010000000040000000200000000400000002],
  [0x1000000008000000020000000100000000400000001000000008000000040000000200000001000000008000000020000000100000000800000004000000020000000080000000400000002, 0x1000000004000000030000000280000000200000000800000002800000024000000014000000020000001100000000a00000009, 0xc000000008000000100000000600000004000000018000000018000000040000005000000000c000000010000000a000000280000000060000000100000004],
  [0x8000000040000000100000000400000002000000010000000040000000200000000400000002, 0x8000000060000000200000002000000018000000080000000400000000000000038000000100000003000000010000000070000000180000005000000010000000500000000000000007000000050000000100000005],
  [0x200000000000000010000000080000000000000004000000000000000200000001000000000000000000000000800000004000000000000000200000001],
  [0x4000000020000000000000001000000008000000000000000400000002000000010000000080000000400000002000000010000000000000000800000004000000020000000100000000800000000000000040000000200000001, 0x40000000200000001000000004000000020000000080000000400000002000000008000000040000000200000000400000002],
  [0x10000000080000000600000004000000000000000100000000000000008000000080000000600000002000000060000000600000001c000000080000001800000008000000080000000800000003000000020000000000000000],
  [0x40000000200000001000000008000000020000000100000000800000002000000010000000080000000200000001000000008000000040000000080000000400000002, 0x40000000100000000c00000002800000024000000014000000120000001100000000200000001, 0x40000000200000000c000000180000000300000000400000008000000014000000180000001000000000a000000010000000c00000028000000005000000060000000c],
  [0x10000000040000000080000000200000000400000002000000004, 0x10000000080000000600000004000000010000000000000000c000000040000000300000001800000008000000180000000500000003800000020000000300000002000000006000000030000000200000000],
  [0x100000000800000004000000020000000100000000800000000000000040000000000000002000000010000000080000000000000004000000020000000100000000800000000000000040000000200000001, 0x800000004000000060000000100000000200000003000000004000000020000000700000000400000006],
  [0x200000002000000010000000100000000800000000000000060000000400000000000000000000000180000001400000004000000140000001400000003000000020000000200000002],
  [0x400000002000000030000000080000000000000000000000040000000600000000000000010000000080000001c000000000000000200000003, 0x400000002000000008000000040000000100000000800000002],
  [0x20000000100000000400000001, 0x4000000020000000100000000000000000000000080000000000000004000000020000000000000001],
  [0x800000004000000020000000100000000400000001000000008000000040000000100000000800000004000000020000000080000000400000002, 0x100000000800000006000000018000000020000000040000000200000000a0000000900000000600000005, 0x10000000020000000080000000600000000a0000001c00000000500000016000000040000000010000000a],
  [0x800000004000000000000000000000000000000020000000000000001],
  [0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x400000002000000008000000040000000200000001000000004000000020000000100000000400000002],
  [0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x20000000100000000800000004000000010000000080000000200000001],
  [0x20000000100000000800000002, 0x8000000040000000200000001000000008000000040000000200000001],
  [0x1000000020000000400000008], []]

noncomputable def RmL : List (List ℕ) := [
  [0x800000002], [0x400000000800000002], [0x2000000010000000080000000200000001], [0],
  [0, 0x800000004000000010000000080000000400000001], [0, 1], [0x100000000200000000800000002],
  [0x1000000004000000020000000080000000200000001],
  [0x800000000000000040000000200000000000000008000000000000000200000001, 0x100000000000000000000000200000000000000040000000000000000],
  [0, 0x200000000400000001000000004000000020000000080000000400000001], [0x800000002],
  [0x40000000200000000800000002000000008000000040000000080000000400000001],
  [0x2000000008000000040000000100000000400000001],
  [0, 0x1000000004000000020000000100000000400000002000000008000000040000000200000001],
  [0x20000000080000000200000001],
  [0x10000000000000000000000000800000004000000020000000200000000800000002000000020000000080000000000000001, 0x400000002000000000000000000000000000000008000000000000000000000002000000000000000100000000],
  [0, 0x400000001000000004000000020000000080000000400000001],
  [0x400000002000000008000000020000000080000000400000001], [0, 0], [16],
  [0x800000002000000000000000040000000000000002000000000000000040000000080000000100000005, 0x80000000000000004000000040000000200000002000000020000000000000000],
  [0x800000004000000020000000080000000400000003000000010000000060000000200000000600000002],
  [0, 0x20000000080000000400000002], [0, 0x1000000008000000020000000080000000200000001],
  [0, 0x10000000000000000000000000000000000000000800000000000000000000000000000004000000000000000000000001, 0x800000004000000020000000000000001000000008000000040000000200000006000000010000000080000000400000014000000020000000100000002],
  [0x1000000000000000000000000000000002000000000000000000000000800000008000000000000000000000000, 0x20000000100000000800000000000000020000000600000000000000018000000100000000100000003],
  [0x8000000020000000080000000200000001],
  [0x4000000020000000000000000000000000000000040000000000000001, 0x100000000000000000000000010000000200000004000000040000000800000000],
  [0, 0x4000000020000000100000000400000002000000010000000080000000400000002],
  [0x10000000040000000080000001800000002],
  [0x10000000000000000000000000000000000000000000000000000000000, 0x20000000100000000800000000000000040000000200000001000000008000000040000000200000001],
  [0, 0x400000002000000010000000080000000400000001000000008000000040000000200000001],
  [0, 0x10000000000000000000000004000000000000000200000002000000000000000000000000, 0x400000002000000010000000100000000c00000008000000080000000300000002],
  [0, 0x1000000008000000010000000020000000600000000c00000008], [0x200000000800000002],
  [0x2000000000000000000000000000000000000000000000000000000000000000000, 0x4000000020000000100000000000000008000000040000000200000001000000008000000040000000200000001],
  [0x200000000800000001000000004000000008],
  [0x2000000000000000080000000000000000000000010000000000000000200000001, 0x2000000010000000000000000800000000000000040000000200000000000000010000000000000000],
  [0, 0x100000000800000008000000000000000000000000000000010000000000000000000000004000000040000000000000000, 0x20000000000000001000000000000000080000000200000006000000008000000080000001800000002000000000000000600000001],
  [0, 0x20000000080000000200000001800000008000000030000000100000000300000001000000002],
  [0x4000000008000000040000000100000000200000000400000001],
  [0x4000000000000000040000000000000000000000004000000000000000000000000400000001, 0x80000000400000002000000000000000100000000000000008000000040000000000000002000000010000000000000000],
  [0x100000000800000002000000010000000010000000200000000100000002000000002],
  [0x100000000800000000000000008000000000000000100000000000000002, 0x40000000000000002000000000000000100000000],
  [0, 0x800000000800000002],
  [0, 0x40000000400000004000000010000000100000001000000010000000040000000400000000000000040000000000000000, 0x400000002000000008000000100000000400000001000000000000000300000000a00000008000000000000000e00000001400000010000000100000001c0000000100000003],
  [0, 0x40000000100000000c000000040000000200000001800000008000000008000000300000001800000000800000030000000180000000300000001],
  [0x100000000000000000800000000, 0x20000000000000001], [0x4000000002],
  [0x40000000200000000800000002000000010000000040000000200000001],
  [0x20000000100000000000000000000000000000000040000000000000000000000004000000000000000000000000400000000, 0x8000000040000000200000000000000010000000080000000000000004000000020000000000000001],
  [0x400000000800000000800000018000000010000000300000000100000003000000002],
  [0, 0x8000000040000000200000001000000008000000040000000200000001],
  [0, 0x20000000080000000400000001000000004000000020000000080000000400000001],
  [0, 0x200000002000000000000000080000000800000004000000020000000200000000000000010000000100000000000000000000000040000000400000000000000000000000100000001, 0x8000000000000000400000002000000000000000000000001800000010000000100000000300000002000000020000000400000000600000004000000040000000c0000000100000000],
  [0, 0x1000000008000000040000000040000000c0000000280000000800000018000000028000000080000001800000002],
  [0x400000000000000000000000000000000000000000400000000, 0x100000000800000004000000020000000000000001],
  [0x10000000040000000100000000400000001],
  [0, 0x400000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001],
  [0x10000000080000000400000001000000008000000010000000300000000100000002000000002],
  [0x1000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000, 0x10000000000000000800000004000000020000000100000000800000004000000020000000000000001000000008000000040000000200000001],
  [0, 0x8000000020000000100000000800000004000000020000000080000000400000001000000008000000040000000200000001],
  [0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x400000000000000000000000200000000000000008000000180000000800000008000000020000000600000002000000020000000100000000, 0x10000000000000000800000008000000040000000200000002000000018000000100000001000000000000000060000000400000004000000000000000100000001],
  [0, 0x100000000400000001000000008000000010000000300000000100000003000000002],
  [0x4000000000000000100000000000000002000000000000000040000000000000001, 0x2000000010000000000000000800000000000000040000000000000002000000000000000100000000],
  [0x40000000200000000200000000400000001],
  [0x800000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000, 0x80000000000000004000000020000000100000000800000004000000020000000100000000800000004000000000000000200000001000000008000000040000000200000001],
  [0x4000000008000000030000000200000000300000002000000002],
  [0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000, 0x2000000010000000080000000000000004000000020000000100000000800000004000000020000000100000000800000004000000000000000200000001],
  [0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x100000000000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001],
  [0, 0x20000000000000000000000000000000000000000200000002000000010000000000000000000000000000000040000000000000000000000000000000000000000, 0x10000000040000000c00000002000000010000000000000000a000000020000000a000000040000000140000000400000014000000080000000100000003],
  [0, 0x80000000600000002000000008000000020000000060000000c000000020000000060000000c0000000200000000600000002],
  [0x400000001000000002000000008000000040000000080000000400000001],
  [0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000, 0x10000000080000000000000004000000020000000100000000800000004000000020000000100000000800000004000000000000000200000001],
  [0x100000000800000004000000008000000020000000040000000c0000000040000000c000000004],
  [0x200000000000000008000000000000000000000000800000000000000000000000080000000000000001, 0x80000000400000000000000020000000000000001000000008000000000000000400000002000000000000000100000000],
  [0, 0x400000004000000040000000100000001000000000000000000000000400000004000000040000000400000001000000010000000100000001000000000000000020000000200000002, 0x80000000400000001000000000000000300000000800000000000000020000000400000000c00000008000000000000001800000000c00000008000000000000002800000014000000010000000000000003],
  [0, 0x100000000800000006000000020000000080000000300000001000000005000000010000000300000000240000001c000000040000000c00000000c00000004],
  [0x1000000004000000010000000040000000080000000100000000800000001],
  [0x4000000000000000080000000000000000000000000000000040000000000000000000000000000000010000000000000000000000001, 0x2000000010000000080000000400000002000000000000000100000000000000008000000040000000200000000000000010000000080000000400000000000000020000000100000000],
  [0x2000000060000000080000000200000000200000006000000000800000028000000100000000040000000c],
  [0x8000000000000000000000000800000000000000010000000000000000000000001000000000000000000000000080000000000000001, 0x80000000400000000000000020000000000000001000000018000000000000000400000006000000000000000100000000],
  [0, 0x2000000008000000040000000080000000c0000000080000000c00000001],
  [0, 0x10000000080000000800000000000000000000000000000002000000020000000000000000c000000040000000c000000000000000c000000018000000100000000800000018000000000000001800000002000000020000000000000002, 0x10000000000000000c00000008000000080000000100000002000000004000000000000000c00000002800000020000000200000002000000038000000050000000080000004000000040000000400000007000000005000000040000000400000007],
  [0, 0x20000000020000000600000000c000000040000000300000001000000001000000070000000300000000040000003400000014000000080000000020000000e00000006],
  [0x8000000020000000100000000200000000400000001],
  [0x40000000200000000800000001000000008000000010000000080000000200000001],
  [0x100000000000000000000000000000000100000000000000000000000008000000000000000000000000000000004000000000000000000000000000000000000000010000000000000000000000001, 0x2000000010000000080000000000000004000000020000000000000001000000008000000040000000000000002000000010000000080000000400000000000000020000000100000000],
  [0x200000000800000004000000008000000010000000200000000300000001000000070000000008000000180000002800000000400000008],
  [0x100000000000000000000000000000000080000000000000000, 0x80000000400000002000000010000000080000000400000002000000000000000100000000800000004000000000000000200000001],
  [0, 0x100000000800000004000000010000000040000000100000000800000002000000010000000080000000200000001],
  [0, 0x80000000800000000000000040000000000000000000000010000000100000000800000008000000000000000400000004000000000000000000000000000000008000000080000001800000000000000000000000000000002000000020000000000000000, 0x20000000000000001000000004000000040000000c0000000200000000000000018000000100000001000000004800000050000000100000005000000030000000048000000500000004000000010000000500000003000000001000000020000000200000006],
  [0, 0x8000000040000000300000001000000004000000008000000180000000180000004800000008000000380000000040000002c0000000c0000001400000000a0000000200000004],
  [0x4000000008000000020000000080000000400000001],
  [0x4000000000000000000000000000000000000000010000000000000000000000000, 0x2000000010000000080000000400000002000000010000000080000000400000002000000010000000080000000000000004000000020000000100000000800000000000000040000000200000001],
  [0x8000000010000000200000000400000001000000002000000040000000014000000100000002000000000400000008],
  [0x10000000000000000200000000000000008000000000000000000000000000000000000000020000000000000000000000000000000010000000000000000000000001, 0x8000000000000000400000000000000020000000000000001000000008000000040000000200000000000000010000000080000000400000000000000020000000100000000],
  [0, 0x80000000200000001000000008000000040000000100000000800000002000000010000000080000000200000001],
  [0, 0x40000000400000004000000020000000000000001000000000000000040000000c000000040000000400000004000000008000000180000000800000000000000080000000800000001000000030000000100000001, 0x40000000200000001800000010000000000000000400000004000000020000000200000000400000008000000080000000000000018000000024000000280000002800000008000000000000003800000003000000020000000200000000],
  [0x40000000000000004000000040000000000000000, 0x1000000008000000010000000300000000400000001000000005000000010000000200000000000000002800000008000000100000000040000000c],
  [0x20000000080000000080000000100000001800000001],
  [0x4000000000000000000000000800000000000000020000000000000000000000000000000000000000000000000400000000000000000000000000000000000000001000000000000000000000000000000001, 0x8000000000000000400000002000000000000000100000000000000008000000040000000200000001000000008000000000000000400000002000000010000000080000000000000004000000020000000100000000],
  [0x8000000020000000040000000100000000300000002000000060000000018000000100000003000000000c00000008],
  [0x800000000000000000000000100000000000000000000000010000000000000000000000001000000008000000000000000000000001, 0x200000001000000000000000080000000400000000000000020000000100000000000000008000000040000000000000000000000020000000100000000],
  [0, 0x1000000008000000080000000400000000000000000000000000000000000000008000000080000000600000002000000060000000600000000000000008000000180000000800000008000000080000000000000002000000000000000000000000, 0x80000000000000002000000020000000400000000800000018000000040000000000000003800000010000000300000001000000010000000018000000500000001000000050000000000000002000000005000000010000000500000002],
  [0, 0x2000000018000000080000000300000001000000008000000018000000100000002800000000c0000002800000004000000140000000060000000c00000002],
  [0x8000000020000000100000000400000001000000008000000010000000080000000200000001],
  [0x40000000000000000000000004000000000000000000000000000000004000000000000000000000000000000002000000010000000000000000000000001, 0x1000000008000000040000000000000002000000010000000000000000800000004000000020000000000000001000000008000000040000000000000000000000020000000100000000],
  [0x40000000200000000800000018000000020000000080000000300000001000000001800000010000000280000000040000000c],
  [0, 0x2000000020000000200000001000000010000000000000000000000004000000000000000000000000000000014000000040000001400000014000000140000000000000002000000020000000200000002, 0x1000000008000000060000000400000000000000010000000000000000400000008000000018000000080000001800000028000000038000000200000003000000020000000700000002000000003000000020000000000000006],
  [0, 0x10000000080000000200000006000000010000000060000000200000001c0000000c0000000400000001600000004000000060000000a00000000a0000000200000006],
  [0x10000000000000000000000000000000000000000080000000200000000000000000000000020000000000000000000000000000000010000000000000000000000001, 0x400000002000000030000000080000000000000000000000040000000600000000000000010000000080000001c00000000000000020000000300000000],
  [0x4000000010000000040000000080000001800000000c0000001c000000040000000040000000c],
  [0x10000000000000000000000000800000000000000000000000080000000000000001, 0x4000000020000000200000001000000008000000080000000400000002000000060000000100000001],
  [0, 0x400000002000000010000000020000000080000000400000001],
  [0, 0x200000001000000000000000080000000000000004000000040000000300000001000000020000000100000000c00000004000000000000000c0000000000000003000000010000000300000000, 0x4000000000000000200000002000000010000000100000000800000000000000060000000400000000000000000000000180000001400000004000000140000001400000003000000020000000200000002],
  [0x80000000400000000400000001],
  [0x1000000000000000000000000000000000000000008000000000000000000000000000000008000000000000000000000001, 0x4000000020000000000000001000000008000000040000000200000000000000010000000080000000400000000000000020000000100000000],
  [0x40000000000000000000000000000000000000000200000000000000000000000040000000000000000, 0x80000000400000002000000010000000000000000800000004000000000000000200000001],
  [0, 0x8000000040000000200000001000000008000000040000000200000001],
  [0x1000000020000000400000008], []]

noncomputable def SmL : List (List ℕ) := [
  [0x20000000000000001], [0x80000000400000000000000020000000000000001], [0x10000000000000000],
  [1], [2, 0x40000000000000000000000000000000100000000], [0x40000000200000001, 0x800000000],
  [0x1000000008000000000000000400000000000000020000000000000001],
  [0x100000000000000000000000200000000000000040000000000000000],
  [0x200000000000000010000000000000000, 0],
  [0x1800000006, 0x80000000400000000000000020000000000000001000000000000000000000000400000000000000000000000100000000],
  [0x2000000010000000080000000400000000000000020000000000000001],
  [0x20000000000000001000000000000000080000000000000000000000040000000600000000000000000000000100000000],
  [0x80000000000000000000000040000000000000002000000000000000100000000],
  [0x20000000180000000600000001, 0x400000000000000000000000000000001000000000000000000000000400000000000000000000000000000000],
  [0x4000000000000000200000000000000010000000000000000],
  [0x400000002000000030000000080000000000000000000000000000000200000000000000010000000000000001400000000000000020000000300000000, 0x4000000000000000080000000000000000],
  [0x400000000800000002, 0x20000000000000001000000000000000000000000400000000000000000000000100000000],
  [0x80000000000000004000000000000000200000000000000000000000100000000],
  [16, 0x20000000080000000400000002], [0x100000000000000008000000040000000200000001],
  [0x1000000000000000080000000400000000000000000000000300000002000000000000000080000000400000000000000000000000200000000, 1],
  [0x10000000000000000000000000000000000000000800000000000000000000000600000002000000000000000000000001],
  [0x4000000020000000100000000400000002000000010000000080000000400000002, 0x8000000000000000000000000000000001],
  [0x8000000020000000080000000200000001, 0x20000000100000000000000000000000040000000000000001000000000000000040000000000000000],
  [0x2000000010000000080000000400000002000000008000000040000000200000001, 0x1000000000, 0],
  [0x4000000020000000000000001000000000000000040000000200000001, 0x80000000000000000],
  [0x10000000080000000000000004000000000000000200000000000000010000000000000000],
  [0x400000002000000000000000100000000, 0],
  [0x800000004000000020000000080000000400000002000000010000000080000000400000002, 0x10000000000000000000000000000000000000000000000000000000001],
  [0x10000000000000000800000000000000040000000000000000000000020000000000000001],
  [0x4000000020000000100000000000000008000000040000000200000001000000008000000040000000200000001, 0],
  [0x2000000010000000080000000200000001, 0x40000000000000000000000000000000000000000],
  [0x20000000100000000400000002000000010000000080000000400000002000000010000000040000000200000001, 0x800000000000000000000000008, 0],
  [0x200000000800000002, 0x20000000000000000000000010000000080000000000000004000000000000000000000001000000000000000000000000400000001],
  [0x40000000200000001000000008000000000000000400000000000000020000000000000001],
  [0x100000000800000004000000020000000000000001000000008000000040000000200000001000000008000000040000000200000001, 0],
  [0x100000000000000008000000040000000000000002000000000000000100000000800000000000000040000000200000001],
  [0x80000000400000002000000000000000100000000000000008000000040000000000000002000000010000000000000000, 0],
  [0x20000000100000000800000004000000008000000040000000100000000800000004000000010000000080000000400000001, 0x2000000010000000000000000200000000000000002000000002, 0],
  [0x4000000008000000040000000100000000200000000400000001, 0x200000000000000010000000000000000000000000000000020000000000000000000000008000000040000000000000000000000010000000080000000000000002],
  [0x8000000040000000000000000000000020000000000000001000000008000000000000000400000002000000000000000100000000],
  [0x10000000080000000400000000000000020000000100000000800000000000000040000000200000001000000000000000080000000400000002000000000000000100000000, 0],
  [0x1000000000000000000000000800000000000000000000000400000002000000000000000000000001000000008000000000000000000000004000000020000000000000001],
  [0x8000000040000000200000000000000010000000080000000000000004000000020000000000000001, 0],
  [0x100000000800000000800000002, 0x40000000200000001000000000000000040000000000000001],
  [0x20000000100000000400000002000000008000000040000000100000000800000004000000010000000080000000400000001, 0x400000000800000000000000010000000000000000200000000000000002000000002, 0],
  [0x40000000200000000800000002000000010000000040000000200000001, 0x8000000000000000000000000000000000000000000000000000000010000000000000000000000000000000040000000000000000000000000000000080000000000000000],
  [0x4000000020000000100000000800000000000000040000000200000001, 0],
  [0x100000000800000004000000020000000000000001],
  [0x80000000000000000000000040000000000000002000000000000000000000001000000000000000000000000],
  [0x2000000000000000000000001000000008000000040000000200000001000000000000000080000000400000002000000000000000100000000800000004000000000000000200000001, 0],
  [0x2000000010000000000000000800000004000000000000000000000002000000000000000000000001000000008000000000000000000000004000000020000000000000001],
  [0x400000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x20000000000000000000000000000000000000000000000000000000000000000000],
  [0x400000002000000008000000020000000080000000400000001, 0x10000000000000000800000000000000000000000100000000000000004000000000000000000000001000000000000000000000000200000000],
  [0x1000000004000000020000000100000000800000004000000010000000080000000400000001000000008000000040000000200000001, 0x80000000000000000000000000000000000000000200000000000000002000000000, 0],
  [0x100000000200000000800000002, 0x8000000040000000000000000000000000000000000000000000000010000000000000000000000000000000040000000000000001],
  [0x400000002000000000000000100000000800000004000000020000000100000000800000004000000000000000200000001, 0],
  [0x2000000010000000000000000800000000000000040000000000000002000000000000000100000000],
  [0x2000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
  [0x4000000000000000000000002000000000000000000000001000000008000000000000000000000004000000020000000000000001],
  [0x80000000000000004000000020000000100000000800000004000000020000000100000000800000004000000000000000200000001000000008000000040000000200000001, 0],
  [0x200000000800000004000000020000000100000000400000002000000008000000040000000200000001, 0x10000000000000000000000000000000000000000000000000800000000000000000000000100000000000000000000000000000000000000000],
  [0x100000000800000000000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0, 0],
  [0x40000000200000000200000000400000001, 0x1000000000000000080000000000000000000000010000000000000000000000008000000040000000000000000000000010000000080000000000000002],
  [0x10000000080000000400000000000000020000000000000001000000008000000000000000400000002000000000000000100000000, 0],
  [0x80000000400000000000000000000000200000001000000008000000000000000400000002000000000000000100000000],
  [0x400000000000000020000000100000000800000004000000020000000100000000800000004000000000000000200000001000000008000000040000000200000001, 0],
  [0x20000000100000000000000008000000040000000000000002000000000000000000000001000000008000000000000000000000004000000020000000000000001],
  [0x10000000080000000000000004000000020000000100000000800000004000000020000000100000000800000004000000000000000200000001, 0],
  [0x800000000000000040000000200000001000000008000000040000000200000001, 0],
  [0x1000000002000000010000000040000000200000001000000004000000020000000100000000400000002000000010000000080000000200000001, 0x800000004000000008000000000000000000000000800000000000000008000000004, 0],
  [0x400000001000000002000000008000000040000000080000000400000001, 0x80000000000000000000000000000000200000000000000008000000000000000400000000000000000000000000000001000000000000000000000000000000002000000010000000000000000000000002],
  [0x80000000000000004000000000000000200000001000000000000000080000000000000000000000040000000200000000000000000000000100000000],
  [0x400000002000000010000000080000000000000004000000020000000100000000800000004000000020000000100000000800000004000000020000000100000000800000000000000040000000200000001, 0],
  [0x4000000020000000000000001000000000000000080000000000000000000000040000000200000000000000000000000100000000800000004000000000000000200000001],
  [0x2000000010000000080000000400000002000000000000000100000000000000008000000040000000200000000000000010000000080000000400000000000000020000000100000000, 0],
  [0x1000000008000000020000000100000000800000004000000010000000080000000200000001000000008000000040000000080000000400000002000000010000000040000000200000001, 0x400000000000000002000000000000000040000000000000000200000001000000000000000008, 0],
  [0x1000000004000000010000000040000000080000000100000000800000001, 0x80000000000000002000000000000000000000000800000000000000000000000000000002000000010000000000000000000000000000000000000000400000002000000000000000000000000400000002],
  [0x100000000000000008000000000000000400000000000000020000000100000000000000008000000040000000000000000000000020000000100000000],
  [0x80000000400000002000000010000000080000000400000000000000020000000100000000000000008000000040000000200000001000000000000000080000000400000002000000010000000080000000000000004000000020000000100000000, 0],
  [0x2000000010000000000000000000000008000000000000000400000000000000020000000100000000000000000000000080000000400000002000000000000000000000000000000010000000080000000400000000000000000000000200000001],
  [0x2000000010000000080000000000000004000000020000000000000001000000008000000040000000000000002000000010000000080000000400000000000000020000000100000000, 0],
  [0x8000000020000000100000000200000000400000001, 0x400000000000000000000000080000000400000000000000000000000100000000800000000000000000000000200000000],
  [0x100000000800000004000000020000000100000000400000001000000008000000020000000100000000800000004000000010000000080000000400000002000000010000000040000000200000001, 0x200000000000000000000000008000000000000000200000000000000000000000040000000000000000000000002000000000000000008, 0],
  [0x40000000200000000800000001000000008000000010000000080000000200000001, 0x20000000100000000000000000000000080000000000000000000000000000000000000001000000000000000000000000000000004000000020000000000000000000000000000000000000000400000002000000000000000000000000000000004],
  [0x2000000000000000000000001000000008000000000000000400000002000000000000000100000000],
  [0x1000000008000000040000000000000000000000020000000000000001000000008000000000000000000000004000000020000000000000000000000010000000000000000],
  [0x8000000000000000400000002000000010000000000000000800000004000000020000000100000000000000008000000040000000200000001000000000000000080000000400000002000000010000000080000000000000004000000020000000100000000, 0],
  [0x800000000000000000000000400000002000000000000000100000000000000000000000080000000000000000000000000000000400000002000000000000000000000000000000010000000080000000400000000000000000000000200000001],
  [0x2000000010000000080000000400000002000000010000000080000000400000002000000010000000080000000000000004000000020000000100000000800000000000000040000000200000001, 0],
  [0x4000000008000000020000000080000000400000001, 0x8000000000000000000000000000000020000000000000001000000000000000040000000000000000000000010000000000000000000000000000000020000000000000000],
  [0x80000000400000001000000008000000040000000200000001000000008000000020000000100000000800000004000000010000000080000000400000002000000010000000040000000200000001, 0x200000000000000000000000000000000040000000000000000000000002000000000000000008, 0],
  [0x40000000200000000800000002000000008000000040000000080000000400000001, 0x100000000000000004000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000200000001000000000000000000000000000000002],
  [0x200000000000000010000000080000000000000004000000000000000200000000000000000000000100000000],
  [0x2000000010000000080000000400000002000000010000000080000000400000002000000010000000080000000400000002000000000000000100000000800000004000000020000000100000000000000008000000040000000200000001, 0],
  [0x80000000000000000000000040000000000000002000000000000000100000000000000000000000080000000400000002000000000000000000000001000000000000000080000000400000000000000000000000200000001],
  [0x8000000000000000400000002000000000000000100000000000000008000000040000000200000001000000008000000000000000400000002000000010000000080000000000000004000000020000000100000000, 0],
  [0x2000000008000000040000000100000000400000001, 0x1000000000000000000000000000000000000000020000000000000000000000008000000000000000000000000000000020000000000000000],
  [0x1000000004000000020000000100000000800000004000000020000000100000000800000002000000010000000080000000400000001000000008000000040000000200000001000000008000000040000000200000001, 0x8000000000000000000000000000000000000000000000000040000000000000000000000002000000000000000000, 0],
  [0x20000000080000000080000000000000000800000001, 0x800000000000000000000000400000000000000010000000000000000400000000000000000000000000000002000000010000000000000000000000000000000040000000100000002000000000000000000000000400000002],
  [0x200000001000000000000000080000000000000004000000020000000100000000000000008000000040000000000000000000000020000000100000000],
  [0x40000000200000000000000010000000080000000000000004000000000000000200000001000000008000000040000000200000001000000000000000080000000400000002000000010000000080000000000000004000000020000000100000000, 0],
  [0x1000000000000000080000000000000004000000020000000000000001000000000000000080000000000000000000000000000000400000002000000000000000000000000000000010000000080000000400000000000000000000000200000001],
  [0x1000000008000000040000000000000002000000010000000000000000800000004000000020000000000000001000000008000000040000000000000000000000020000000100000000, 0],
  [0x400000002000000008000000040000000100000000800000004000000020000000100000000800000004000000010000000080000000400000002000000010000000040000000200000001, 0x100000000200000000000000000000000000000000000000000000000002000000000000000008, 0],
  [0x8000000020000000100000000400000001000000008000000010000000080000000200000001, 0x1000000000000000000000000000000004000000000000000000000000000000008000000000000000000000000000000020000000000000000000000000000000000000000400000002000000000000000000000000000000004],
  [0x4000000000000000200000000000000000000000100000000000000008000000000000000000000004000000020000000000000000000000010000000000000000],
  [0x1000000008000000040000000200000000000000010000000080000000400000000000000020000000100000000800000000000000040000000200000001000000008000000000000000000000004000000020000000100000000, 0],
  [0x200000000000000010000000000000000800000000000000000000000400000002000000000000000000000000000000010000000080000000400000000000000000000000200000001],
  [0x10000000080000000400000002000000010000000080000000200000000800000004000000020000000080000000400000002000000010000000040000000200000001, 0x400000000000000010000000000000000100000000000000000000000008, 0],
  [0x400000002000000008000000020000000080000000400000001, 0x100000000000000000000000000000000000000000000000040000000000000000000000000000000000000001000000000000000000000000000000002],
  [0x400000002000000010000000080000000000000004000000000000000200000001000000008000000000000000400000002000000010000000080000000000000004000000020000000100000000, 0],
  [0x4000000020000000000000001000000000000000080000000000000004000000000000000000000002000000010000000000000000000000000000000080000000400000000000000000000000200000001],
  [0x4000000020000000000000001000000008000000040000000200000000000000010000000080000000400000000000000020000000100000000, 0],
  [0x80000000400000000400000001, 0x2000000010000000000000000800000000000000000000000200000000],
  [0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0],
  [0x80000000400000002000000000000000100000000],
  [0x800000004000000020000000000000001000000008000000040000000200000000000000010000000080000000400000000000000020000000100000000, 0],
  [0x1000000000000000080000000400000002000000010000000000000000800000004000000000000000200000001, 0],
  [0x1000000020000000400000008, 0x100000000000000000000000000000000000000000000000000000000000000000],
  [0x100000000000000000000000000000000], []]

noncomputable def thetaN : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

noncomputable def PL : List (List ℕ) := [
  [0, 0x20000000200000000000000000000000000000000800000008000000040000000000000000000000000000000040000000a00000000000000000, 0x20000000100000001000000000000000000000000000000000000000040000000000000000000, 0x200000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
  [0, 0, 0, 0],
  [0, 0x40000000c0000000000000000000000000000000080000002800000018000000000000000000000001000000030, 0x80000000000000000000000000000000100000003000, 0x800000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]]

/-- ones at the positions `32 * i`, `i < 32` -/
def MASK : ℕ := (2 ^ 1024 - 1) / (2 ^ 32 - 1)

/-- ones at the positions `33 * i`, `i < 32` -/
def DIAG : ℕ := (2 ^ 1056 - 1) / (2 ^ 33 - 1)

/-- packed matrix product with inner dimension `m` -/
noncomputable def mulN (m P Q : ℕ) : ℕ :=
  Nat.rec 0 (fun k ih => Nat.xor ih
    (Nat.mul (Nat.land (Nat.shiftRight P k) MASK)
      (Nat.land (Nat.shiftRight Q (Nat.mul 32 k)) 4294967295))) m

/-- packed identity matrix of size `n` -/
def oneN (n : ℕ) : ℕ := Nat.mod DIAG (Nat.pow 2 (Nat.mul 32 n))

def b2 (t : Bool) : ZMod 2 := bif t then 1 else 0

lemma b2_xor (s t : Bool) : b2 (s ^^ t) = b2 s + b2 t := by revert s t; decide
lemma b2_and (s t : Bool) : b2 (s && t) = b2 s * b2 t := by revert s t; decide

def toM (r c P : ℕ) : Matrix (Fin r) (Fin c) (ZMod 2) :=
  fun i l => b2 (P.testBit (32 * i.1 + l.1))

lemma mask_bit : ∀ i < 32, ∀ l < 32, l ≠ 0 → MASK.testBit (32 * i + l) = false := by
  decide +kernel
lemma mask_bit0 : ∀ i < 32, MASK.testBit (32 * i) = true := by decide +kernel
lemma diag_bit : ∀ i < 32, ∀ l < 32, DIAG.testBit (32 * i + l) = decide (i = l) := by
  decide +kernel

lemma mul_bit (b : ℕ) (hb : b < 2 ^ 32) (l : ℕ) (hl : l < 32) : ∀ (n q : ℕ),
    (∀ i ≤ n, ∀ l < 32, l ≠ 0 → q.testBit (32 * i + l) = false) →
    (q * b).testBit (32 * n + l) = (q.testBit (32 * n) && b.testBit l) := by
  have one_bit : ∀ i : ℕ, i ≠ 0 → Nat.testBit 1 i = false := fun i h =>
    Nat.testBit_lt_two_pow (Nat.one_lt_two_pow h)
  have key : ∀ q : ℕ, (∀ l < 32, l ≠ 0 → q.testBit l = false) →
      q * b = 2 ^ 32 * (q / 2 ^ 32 * b) + (bif q.testBit 0 then b else 0) := by
    intro q hq
    have h1 : q % 2 ^ 32 = (bif q.testBit 0 then 1 else 0) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < 32
      · by_cases h0 : i = 0
        · subst h0; cases q.testBit 0 <;> simp
        · rw [hq i hi h0]
          cases q.testBit 0
          · simp
          · simp [one_bit i h0]
      · have h0 : i ≠ 0 := by omega
        cases q.testBit 0
        · simp [hi]
        · simp [hi, one_bit i h0]
    have h2 := Nat.div_add_mod q (2 ^ 32)
    calc q * b = (2 ^ 32 * (q / 2 ^ 32) + q % 2 ^ 32) * b := by rw [h2]
      _ = _ := by rw [h1]; cases q.testBit 0 <;> simp <;> ring
  have hlt : ∀ q : ℕ, (bif q.testBit 0 then b else 0) < 2 ^ 32 := by
    intro q; cases q.testBit 0
    · simp
    · simpa using hb
  intro n
  induction n with
  | zero =>
    intro q hq
    rw [key q (fun l h h0 => by simpa using hq 0 le_rfl l h h0),
      Nat.testBit_two_pow_mul_add _ (hlt q)]
    simp only [Nat.mul_zero, Nat.zero_add, hl, if_true]
    cases q.testBit 0 <;> simp
  | succ n ih =>
    intro q hq
    rw [key q (fun l h h0 => by simpa using hq 0 (Nat.zero_le _) l h h0),
      Nat.testBit_two_pow_mul_add _ (hlt q), if_neg (by omega),
      show 32 * (n + 1) + l - 32 = 32 * n + l by omega, ih, Nat.testBit_div_two_pow]
    · rfl
    · intro i hi l h h0
      rw [Nat.testBit_div_two_pow, show 32 * i + l + 32 = 32 * (i + 1) + l by ring]
      exact hq (i + 1) (by omega) l h h0

lemma term_bit (P Q k i l : ℕ) (hi : i < 32) (hl : l < 32) :
    (Nat.mul (Nat.land (Nat.shiftRight P k) MASK)
      (Nat.land (Nat.shiftRight Q (Nat.mul 32 k)) 4294967295)).testBit (32 * i + l) =
    (P.testBit (32 * i + k) && Q.testBit (32 * k + l)) := by
  change (((P >>> k) &&& MASK) * ((Q >>> (32 * k)) &&& 4294967295)).testBit (32 * i + l) = _
  have e : (4294967295 : ℕ) = 2 ^ 32 - 1 := by norm_num
  rw [mul_bit _ _ l hl i]
  · rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_and,
      mask_bit0 i hi, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    simp [hl, Nat.add_comm]
  · intro i' hi' l' hl' h0
    rw [Nat.testBit_and, mask_bit i' (by omega) l' hl' h0, Bool.and_false]
  · rw [e, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)

lemma toM_mulN (r m c P Q : ℕ) (hr : r ≤ 32) (hc : c ≤ 32) :
    toM r c (mulN m P Q) = toM r m P * toM m c Q := by
  ext i l
  rw [Matrix.mul_apply]
  induction m with
  | zero => simp [toM, mulN, b2]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' : b2 ((mulN m P Q).testBit (32 * i.1 + l.1)) =
        ∑ k : Fin m, toM r m P i k * toM m c Q k l := ih
    have h : (mulN (m + 1) P Q).testBit (32 * i.1 + l.1) =
        ((mulN m P Q).testBit (32 * i.1 + l.1) ^^
          (P.testBit (32 * i.1 + m) && Q.testBit (32 * m + l.1))) := by
      rw [← term_bit P Q m i.1 l.1 (by omega) (by omega)]
      exact Nat.testBit_xor ..
    change b2 ((mulN (m + 1) P Q).testBit (32 * i.1 + l.1)) = _
    rw [h, b2_xor, b2_and, ih']
    rfl

lemma toM_xor (r c P Q : ℕ) : toM r c (Nat.xor P Q) = toM r c P + toM r c Q := by
  ext i l
  change b2 ((P ^^^ Q).testBit _) = _
  rw [Nat.testBit_xor, b2_xor]; rfl

lemma toM_zero (r c : ℕ) : toM r c 0 = 0 := by
  ext i l; simp [toM, b2]

lemma toM_oneN (n : ℕ) (hn : n ≤ 32) : toM n n (oneN n) = 1 := by
  ext i l
  change b2 ((DIAG % 2 ^ (32 * n)).testBit (32 * i.1 + l.1)) = _
  rw [Nat.testBit_mod_two_pow, diag_bit i.1 (by omega) l.1 (by omega)]
  have h : 32 * i.1 + l.1 < 32 * n := by omega
  by_cases e : i = l
  · subst e; simp [h, b2]
  · have e' : i.1 ≠ l.1 := fun h => e (Fin.ext h)
    simp [h, e, e', b2]

/-! ### access functions -/

noncomputable def nD (j : ℕ) : ℕ := nL.getD j 0
noncomputable def tD (j : ℕ) : ℕ := tauL.getD j 0
noncomputable def dg (j : ℕ) : ℕ := (srcL.getD j []).length
noncomputable def sD (j i : ℕ) : ℕ := (srcL.getD j []).getD i 0
/-- weight of the basis vector `a` of module `j` -/
noncomputable def wD (j a : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (wL.getD j 0) (Nat.mul 32 a)) 4294967295
noncomputable def eN (j : ℕ) : ℕ := EL.getD j 0
noncomputable def xN (j : ℕ) : ℕ := XL.getD j 0
noncomputable def bN (j : ℕ) : ℕ := BL.getD j 0
noncomputable def cN (j : ℕ) : ℕ := CL.getD j 0
noncomputable def gN (j i : ℕ) : ℕ := (GmL.getD j []).getD i 0
noncomputable def uN (j i : ℕ) : ℕ := (UmL.getD j []).getD i 0
noncomputable def rN (j i : ℕ) : ℕ := (RmL.getD j []).getD i 0
noncomputable def sN (j i : ℕ) : ℕ := (SmL.getD j []).getD i 0
noncomputable def pN (i s : ℕ) : ℕ := (PL.getD i []).getD s 0

/-- `f 0`, ..., `f (n - 1)` are all true -/
noncomputable def allN (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun j ih => Bool.rec false (f j) ih) n

lemma all_range {f : ℕ → Bool} {n : ℕ} (h : allN f n = true) {j : ℕ} (hj : j < n) :
    f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change Bool.rec false (f n) (allN f n) = true at h
    cases e : allN f n with
    | false => rw [e] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [e] at h
      by_cases h1 : j = n
      · subst h1; exact h
      · exact ih e (by omega)

/-- the check is split in eight parts to keep the memory of the kernel low -/
lemma all8 (f : ℕ → Bool)
    (h0 : allN (fun j => f (Nat.add 0 j)) 16 = true)
    (h1 : allN (fun j => f (Nat.add 16 j)) 16 = true)
    (h2 : allN (fun j => f (Nat.add 32 j)) 16 = true)
    (h3 : allN (fun j => f (Nat.add 48 j)) 16 = true)
    (h4 : allN (fun j => f (Nat.add 64 j)) 16 = true)
    (h5 : allN (fun j => f (Nat.add 80 j)) 16 = true)
    (h6 : allN (fun j => f (Nat.add 96 j)) 16 = true)
    (h7 : allN (fun j => f (Nat.add 112 j)) 10 = true) :
    ∀ j < 122, f j = true := by
  intro j hj
  have key : ∀ c m, allN (fun j => f (Nat.add c j)) m = true → c ≤ j → j < c + m → f j = true := by
    intro c m h h1 h2
    have := all_range h (show j - c < m by omega)
    have e : Nat.add c (j - c) = j := by change c + (j - c) = j; omega
    simpa only [e] using this
  rcases (by omega : j < 16 ∨ (16 ≤ j ∧ j < 32) ∨ (32 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 64) ∨
    (64 ≤ j ∧ j < 80) ∨ (80 ≤ j ∧ j < 96) ∨ (96 ≤ j ∧ j < 112) ∨ (112 ≤ j ∧ j < 122)) with
    h | h | h | h | h | h | h | h
  · exact key 0 16 h0 (by omega) (by omega)
  · exact key 16 16 h1 h.1 h.2
  · exact key 32 16 h2 h.1 h.2
  · exact key 48 16 h3 h.1 h.2
  · exact key 64 16 h4 h.1 h.2
  · exact key 80 16 h5 h.1 h.2
  · exact key 96 16 h6 h.1 h.2
  · exact key 112 10 h7 h.1 h.2

lemma of_beq {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-- xor-sum -/
noncomputable def xsum (f : ℕ → ℕ) (d : ℕ) : ℕ := Nat.rec 0 (fun i ih => Nat.xor ih (f i)) d

lemma toM_xsum (r c : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    toM r c (xsum f d) = ∑ i : Fin d, toM r c (f i) := by
  induction d with
  | zero => rw [Fin.sum_univ_zero]; exact toM_zero r c
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    change toM r c (Nat.xor (xsum f d) (f d)) = _
    rw [toM_xor, ih]; rfl

noncomputable def nsum (f : ℕ → ℕ) (d : ℕ) : ℕ := Nat.rec 0 (fun i ih => Nat.add ih (f i)) d

lemma nsum_eq (f : ℕ → ℕ) (d : ℕ) : nsum f d = ∑ i ∈ Finset.range d, f i := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-! ### the modules -/

noncomputable def relB (n e x b c : ℕ) : Bool :=
  Nat.ble n 32 && Nat.beq (mulN n e e) e && Nat.beq (mulN n e x) x && Nat.beq (mulN n x e) x &&
  Nat.beq (mulN n b e) b && Nat.beq (mulN n e b) 0 && Nat.beq (mulN n e c) c &&
  Nat.beq (mulN n c e) 0 && Nat.beq (mulN n (mulN n (mulN n x x) x) x) 0 &&
  Nat.beq (mulN n (mulN n b x) x) 0 && Nat.beq (mulN n c b) 0 && Nat.beq (mulN n b c) 0 &&
  Nat.beq (mulN n x c) 0

noncomputable def relC (j : ℕ) : Bool :=
    relB (nD j) (eN j) (xN j) (bN j) (cN j)

lemma relB_all : ∀ j < 122, relC j = true :=
  all8 relC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma getD_big {α : Type} (L : List α) (d : α) (j : ℕ) (h : L.length ≤ j) : L.getD j d = d := by
  simp [List.getD, List.getElem?_eq_none h]

lemma relB_ok (j : ℕ) : relB (nD j) (eN j) (xN j) (bN j) (cN j) = true := by
  by_cases h : j < 122
  · exact relB_all _ h
  · have hn : nL.length = 122 := by decide +kernel
    have he : EL.length = 122 := by decide +kernel
    have hx : XL.length = 122 := by decide +kernel
    have hb : BL.length = 122 := by decide +kernel
    have hc : CL.length = 122 := by decide +kernel
    unfold nD eN xN bN cN
    rw [getD_big nL _ _ (by omega), getD_big EL _ _ (by omega), getD_big XL _ _ (by omega),
      getD_big BL _ _ (by omega), getD_big CL _ _ (by omega)]
    decide +kernel

lemma relB_spec {n e x b c : ℕ} (h : relB n e x b c = true) :
    n ≤ 32 ∧ mulN n e e = e ∧ mulN n e x = x ∧ mulN n x e = x ∧ mulN n b e = b ∧
    mulN n e b = 0 ∧ mulN n e c = c ∧ mulN n c e = 0 ∧
    mulN n (mulN n (mulN n x x) x) x = 0 ∧ mulN n (mulN n b x) x = 0 ∧ mulN n c b = 0 ∧
    mulN n b c = 0 ∧ mulN n x c = 0 := by
  simp only [relB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨Nat.le_of_ble_eq_true h0, of_beq h1, of_beq h2, of_beq h3, of_beq h4, of_beq h5,
    of_beq h6, of_beq h7, of_beq h8, of_beq h9, of_beq h10, of_beq h11, of_beq h12⟩

lemma nD_le (j : ℕ) : nD j ≤ 32 := (relB_spec (relB_ok j)).1

/-- the module number `j` (for `j ≥ 121` the zero module) -/
noncomputable def TD (j : ℕ) : RepData :=
  have h := relB_spec (relB_ok j)
  have m := fun P Q => toM_mulN (nD j) (nD j) (nD j) P Q h.1 h.1
  have z := toM_zero (nD j) (nD j)
  { n := nD j
    E := toM _ _ (eN j)
    X := toM _ _ (xN j)
    B := toM _ _ (bN j)
    C := toM _ _ (cN j)
    ee := by rw [← m, h.2.1]
    ex := by rw [← m, h.2.2.1]
    xe := by rw [← m, h.2.2.2.1]
    be := by rw [← m, h.2.2.2.2.1]
    eb := by rw [← m, h.2.2.2.2.2.1, z]
    ec := by rw [← m, h.2.2.2.2.2.2.1]
    ce := by rw [← m, h.2.2.2.2.2.2.2.1, z]
    x4 := by rw [← m, ← m, ← m, h.2.2.2.2.2.2.2.2.1, z]
    bxx := by rw [← m, ← m, h.2.2.2.2.2.2.2.2.2.1, z]
    cb := by rw [← m, h.2.2.2.2.2.2.2.2.2.2.1, z]
    bc := by rw [← m, h.2.2.2.2.2.2.2.2.2.2.2.1, z]
    xc := by rw [← m, h.2.2.2.2.2.2.2.2.2.2.2.2, z] }

/-- `G_{j,i} : T_{src j i} → T_j` -/
noncomputable def GM (j i : ℕ) : Matrix (Fin (TD j).n) (Fin (TD (sD j i)).n) K :=
  toM (nD j) (nD (sD j i)) (gN j i)
/-- `U_{j,i} : T_{tau j} → T_{src j i}` -/
noncomputable def UM (j i : ℕ) : Matrix (Fin (TD (sD j i)).n) (Fin (TD (tD j)).n) K :=
  toM (nD (sD j i)) (nD (tD j)) (uN j i)
/-- `R_{j,i} : T_{src j i} → T_{tau j}` -/
noncomputable def RM (j i : ℕ) : Matrix (Fin (TD (tD j)).n) (Fin (TD (sD j i)).n) K :=
  toM (nD (tD j)) (nD (sD j i)) (rN j i)
/-- `S_{j,i} : T_j → T_{src j i}` -/
noncomputable def SM (j i : ℕ) : Matrix (Fin (TD (sD j i)).n) (Fin (TD j).n) K :=
  toM (nD (sD j i)) (nD j) (sN j i)

/-! ### intertwining (d) -/

/-- `g : T_k → T_j` commutes with the four generators -/
noncomputable def comB (j k g : ℕ) : Bool :=
  Nat.beq (mulN (nD j) (eN j) g) (mulN (nD k) g (eN k)) &&
  Nat.beq (mulN (nD j) (xN j) g) (mulN (nD k) g (xN k)) &&
  Nat.beq (mulN (nD j) (bN j) g) (mulN (nD k) g (bN k)) &&
  Nat.beq (mulN (nD j) (cN j) g) (mulN (nD k) g (cN k))

noncomputable def homM (j k g : ℕ) : Matrix (Fin (TD j).n) (Fin (TD k).n) K := toM (nD j) (nD k) g

lemma comB_spec {j k g : ℕ} (h : comB j k g = true) (s : Gen) :
    (TD j).mat s * homM j k g = homM j k g * (TD k).mat s := by
  simp only [comB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have a := fun P => toM_mulN (nD j) (nD j) (nD k) P g (nD_le j) (nD_le k)
  have b := fun Q => toM_mulN (nD j) (nD k) (nD k) g Q (nD_le j) (nD_le k)
  cases s
  · exact (a _).symm.trans ((congrArg _ (of_beq h1)).trans (b _))
  · exact (a _).symm.trans ((congrArg _ (of_beq h2)).trans (b _))
  · exact (a _).symm.trans ((congrArg _ (of_beq h3)).trans (b _))
  · exact (a _).symm.trans ((congrArg _ (of_beq h4)).trans (b _))

noncomputable def comGB (j : ℕ) : Bool :=
    allN (fun i =>
    comB j (sD j i) (gN j i)) (dg j)

lemma comG_all : ∀ j < 122, comGB j = true :=
  all8 comGB (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def comUB (j : ℕ) : Bool :=
    allN (fun i =>
    comB (sD j i) (tD j) (uN j i)) (dg j)

lemma comU_all : ∀ j < 122, comUB j = true :=
  all8 comUB (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem GM_comm {j i : ℕ} (hj : j < 122) (hi : i < dg j) (s : Gen) :
    (TD j).mat s * GM j i = GM j i * (TD (sD j i)).mat s :=
  comB_spec (all_range (comG_all _ hj) hi) s

theorem UM_comm {j i : ℕ} (hj : j < 122) (hi : i < dg j) (s : Gen) :
    (TD (sD j i)).mat s * UM j i = UM j i * (TD (tD j)).mat s :=
  comB_spec (all_range (comU_all _ hj) hi) s

/-! ### splitting (a), (b), (c) -/

noncomputable def splitB (j : ℕ) : Bool :=
    allN (fun i => allN (fun l =>
      Nat.beq (Nat.xor (mulN (nD j) (sN j i) (gN j l)) (mulN (nD (tD j)) (uN j i) (rN j l)))
        (bif Nat.beq i l then oneN (nD (sD j i)) else 0)) (dg j)) (dg j)

lemma split_all : ∀ j < 122, splitB j = true :=
  all8 splitB (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem split_same {j i : ℕ} (hj : j < 122) (hi : i < dg j) :
    SM j i * GM j i + UM j i * RM j i = 1 := by
  have h := of_beq (all_range (all_range (split_all _ hj) hi) hi)
  have e : Nat.beq i i = true := Nat.beq_refl i
  rw [e, cond_true] at h
  have h' := congrArg (toM (nD (sD j i)) (nD (sD j i))) h
  rw [toM_xor, toM_mulN _ _ _ _ _ (nD_le _) (nD_le _), toM_mulN _ _ _ _ _ (nD_le _) (nD_le _),
    toM_oneN _ (nD_le _)] at h'
  exact h'

theorem split_ne {j i l : ℕ} (hj : j < 122) (hi : i < dg j) (hl : l < dg j) (hne : i ≠ l) :
    SM j i * GM j l + UM j i * RM j l = 0 := by
  have h := of_beq (all_range (all_range (split_all _ hj) hi) hl)
  have e : Nat.beq i l = false := by
    rw [Bool.eq_false_iff]; exact fun h => hne (of_beq h)
  rw [e, cond_false] at h
  have h' := congrArg (toM (nD (sD j i)) (nD (sD j l))) h
  rw [toM_xor, toM_mulN _ _ _ _ _ (nD_le _) (nD_le _), toM_mulN _ _ _ _ _ (nD_le _) (nD_le _),
    toM_zero] at h'
  exact h'

noncomputable def RUB (j : ℕ) : Bool :=
    Nat.beq (xsum (fun i => mulN (nD (sD j i)) (rN j i) (uN j i)) (dg j)) (oneN (nD (tD j))) &&
    Nat.beq (xsum (fun i => mulN (nD (sD j i)) (gN j i) (uN j i)) (dg j)) 0

lemma RU_all : ∀ j < 122, RUB j = true :=
  all8 RUB (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem RU_one {j : ℕ} (hj : j < 122) : ∑ i : Fin (dg j), RM j i * UM j i = 1 := by
  have h : (_ && _) = true := RU_all _ hj
  rw [Bool.and_eq_true] at h
  have h' := congrArg (toM (nD (tD j)) (nD (tD j))) (of_beq h.1)
  rw [toM_xsum, toM_oneN _ (nD_le _)] at h'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  exact (toM_mulN _ _ _ _ _ (nD_le _) (nD_le _)).symm

theorem GU_zero {j : ℕ} (hj : j < 122) : ∑ i : Fin (dg j), GM j i * UM j i = 0 := by
  have h : (_ && _) = true := RU_all _ hj
  rw [Bool.and_eq_true] at h
  have h' := congrArg (toM (nD j) (nD (tD j))) (of_beq h.2)
  rw [toM_xsum, toM_zero] at h'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  exact (toM_mulN _ _ _ _ _ (nD_le _) (nD_le _)).symm

/-! ### weights (e) -/

noncomputable def wtB (j : ℕ) : Bool :=
    allN (fun i => Nat.beq (nsum (fun a => nsum (fun b =>
    Nat.mul (Nat.land (Nat.shiftRight (gN j i) (Nat.add (Nat.mul 32 a) b)) 1)
      (Nat.sub (Nat.succ (wD (sD j i) b)) (wD j a))) (nD (sD j i))) (nD j)) 0)
    (dg j)

lemma wt_all : ∀ j < 122, wtB j = true :=
  all8 wtB (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wt_lt {j i : ℕ} (hj : j < 122) (hi : i < dg j) (a : Fin (TD j).n)
    (b : Fin (TD (sD j i)).n) (h : GM j i a b ≠ 0) : wD (sD j i) b < wD j a := by
  have h1 := of_beq (all_range (wt_all _ hj) hi)
  rw [nsum_eq, Finset.sum_eq_zero_iff] at h1
  have h2 := h1 a.1 (Finset.mem_range.2 a.2)
  rw [nsum_eq, Finset.sum_eq_zero_iff] at h2
  have h3 := h2 b.1 (Finset.mem_range.2 b.2)
  have h4 : Nat.testBit (gN j i) (32 * a.1 + b.1) = true := by
    by_contra h3
    rw [Bool.not_eq_true] at h3
    apply h
    change b2 (Nat.testBit (gN j i) (32 * a.1 + b.1)) = 0
    rw [h3]; rfl
  change ((gN j i >>> (32 * a.1 + b.1)) &&& 1) * (wD (sD j i) b + 1 - wD j a) = 0 at h3
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit, h4] at h3
  simp only [Bool.toNat_true, Nat.one_mul] at h3
  omega

/-! ### count (f); `119` is `I0`, `7` is `I1`, `121` is the zero module -/

noncomputable def countB (k : ℕ) : Bool :=
    Nat.beq (nD k + nsum (fun j => bif Nat.beq (tD j) k then nD j else 0) 122)
      (nsum (fun j => nsum (fun i => bif Nat.beq (sD j i) k then nD j else 0) (dg j)) 122 +
        (bif Nat.beq k 7 || Nat.beq k 119 then 1 else bif Nat.beq k 121 then 8 else 0))

lemma count_all : ∀ j < 122, countB j = true :=
  all8 countB (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cond_beq (a b c : ℕ) : (bif Nat.beq a b then c else 0) = if a = b then c else 0 := by
  by_cases h : a = b
  · subst h; simp
  · have e : Nat.beq a b = false := by
      rw [Bool.eq_false_iff]; exact fun h' => h (of_beq h')
    rw [e, if_neg h]; rfl

theorem count {k : ℕ} (hk : k < 121) :
    (TD k).n + ∑ j ∈ Finset.range 122, (if tD j = k then (TD j).n else 0) =
      ∑ j ∈ Finset.range 122, ∑ i ∈ Finset.range (dg j), (if sD j i = k then (TD j).n else 0) +
        (if k = 7 ∨ k = 119 then 1 else 0) := by
  have h := of_beq (count_all _ (show k < 122 by omega))
  simp only [nsum_eq] at h
  have e : Nat.beq k 121 = false := by
    rw [Bool.eq_false_iff]; exact fun h' => absurd (of_beq h') (by omega)
  have e2 : (bif Nat.beq k 7 || Nat.beq k 119 then 1 else bif Nat.beq k 121 then 8 else 0) =
      if k = 7 ∨ k = 119 then 1 else 0 := by
    rw [e]
    by_cases h7 : k = 7
    · subst h7; rfl
    · by_cases h9 : k = 119
      · subst h9; rfl
      · have a : Nat.beq k 7 = false := by
          rw [Bool.eq_false_iff]; exact fun h' => h7 (of_beq h')
        have b : Nat.beq k 119 = false := by
          rw [Bool.eq_false_iff]; exact fun h' => h9 (of_beq h')
        rw [a, b]; simp [h7, h9]
  rw [e2] at h
  simp only [cond_beq] at h
  exact h

/-! ### module 83 (h) -/

noncomputable def thetaM : Matrix (Fin (TD 83).n) (Fin (TD 83).n) K :=
  toM (nD 83) (nD 83) thetaN
/-- `s = 0, 1, 2, 3` for the generators e, x, b, c -/
noncomputable def PM (i s : ℕ) : Matrix (Fin (TD 83).n) (Fin (TD (sD 83 i)).n) K :=
  toM (nD 83) (nD (sD 83 i)) (pN i s)

lemma theta_all : allN (fun i =>
    Nat.beq (mulN (nD 83) thetaN (gN 83 i))
      (Nat.xor (Nat.xor
        (Nat.xor (mulN (nD 83) (eN 83) (pN i 0)) (mulN (nD (sD 83 i)) (pN i 0) (eN (sD 83 i))))
        (Nat.xor (mulN (nD 83) (xN 83) (pN i 1)) (mulN (nD (sD 83 i)) (pN i 1) (xN (sD 83 i)))))
      (Nat.xor
        (Nat.xor (mulN (nD 83) (bN 83) (pN i 2)) (mulN (nD (sD 83 i)) (pN i 2) (bN (sD 83 i))))
        (Nat.xor (mulN (nD 83) (cN 83) (pN i 3)) (mulN (nD (sD 83 i)) (pN i 3) (cN (sD 83 i)))))
      )) (dg 83) = true := by decide +kernel

theorem theta_eq {i : ℕ} (hi : i < dg 83) : thetaM * GM 83 i =
    ((TD 83).E * PM i 0 + PM i 0 * (TD (sD 83 i)).E +
      ((TD 83).X * PM i 1 + PM i 1 * (TD (sD 83 i)).X)) +
    ((TD 83).B * PM i 2 + PM i 2 * (TD (sD 83 i)).B +
      ((TD 83).C * PM i 3 + PM i 3 * (TD (sD 83 i)).C)) := by
  have h := congrArg (toM (nD 83) (nD (sD 83 i))) (of_beq (all_range theta_all hi))
  simp only [toM_xor, toM_mulN _ _ _ _ _ (nD_le _) (nD_le _)] at h
  exact h

lemma nD_83 : nD 83 = 26 := by decide +kernel

theorem theta_trace : thetaM.trace = 1 := by
  have h : ∀ m : ℕ, m = 26 → (toM m m thetaN).trace = 1 := by
    rintro m rfl
    decide +kernel
  exact h _ nD_83

/-! ### the special modules -/

lemma special : nD 121 = 0 ∧ nD 119 = 5 ∧ nD 7 = 3 := by decide +kernel


/-! ### assembling the certificate -/

section Glue
open Matrix

noncomputable def rngB (j : ℕ) : Bool :=
  Nat.blt (tD j) 122 && allN (fun i => Nat.blt (sD j i) 122) (dg j)

lemma rng_all : ∀ j < 122, rngB j = true :=
  all8 rngB (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma tD_lt {j : ℕ} (hj : j < 122) : tD j < 122 := by
  have h := rng_all j hj
  simp only [rngB, Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.1

lemma sD_lt {j i : ℕ} (hj : j < 122) (hi : i < dg j) : sD j i < 122 := by
  have h := rng_all j hj
  simp only [rngB, Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true (all_range h.2 hi)

abbrev TT (j : Fin 122) : Type := (TD j.1).T

lemma glue_inj {j : ℕ} (hj : j < 122) (y : Fin (TD (tD j)).n → K)
    (h : ∀ i : Fin (dg j), UM j i *ᵥ y = 0) : y = 0 := by
  have h1 := congrArg (fun M => M *ᵥ y) (RU_one hj)
  simp only [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero,
    Finset.sum_const_zero, Matrix.one_mulVec] at h1
  exact h1.symm

lemma glue_zero {j : ℕ} (hj : j < 122) (y : Fin (TD (tD j)).n → K) :
    ∑ i : Fin (dg j), GM j i *ᵥ (UM j i *ᵥ y) = 0 := by
  have h1 := congrArg (fun M => M *ᵥ y) (GU_zero hj)
  simp only [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec] at h1
  exact h1

lemma glue_exact {j : ℕ} (hj : j < 122) (z : ∀ i : Fin (dg j), Fin (TD (sD j i)).n → K)
    (h : ∑ i : Fin (dg j), GM j i *ᵥ z i = 0) :
    ∃ y : Fin (TD (tD j)).n → K, ∀ i : Fin (dg j), UM j i *ᵥ y = z i := by
  refine ⟨∑ l : Fin (dg j), RM j l *ᵥ z l, fun i => ?_⟩
  have h1 : ∑ l : Fin (dg j), (SM j i * GM j l + UM j i * RM j l) *ᵥ z l = z i := by
    rw [Finset.sum_eq_single i]
    · rw [split_same hj i.2, Matrix.one_mulVec]
    · intro l _ hl
      rw [split_ne hj i.2 l.2 (fun h => hl (Fin.ext h.symm)), Matrix.zero_mulVec]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : ∑ l : Fin (dg j), SM j i *ᵥ (GM j l *ᵥ z l) = 0 := by
    rw [← Matrix.mulVec_sum, h, Matrix.mulVec_zero]
  simp only [Matrix.add_mulVec, Finset.sum_add_distrib, ← Matrix.mulVec_mulVec] at h1
  rw [h2, zero_add] at h1
  rw [Matrix.mulVec_sum]
  exact h1

/-- vectors supported on basis elements of weight at least `n` -/
def filt (j n : ℕ) : Submodule K (TD j).T where
  carrier := {v | ∀ a : Fin (TD j).n, wD j a < n → (v : Fin (TD j).n → K) a = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {v w} hv hw a ha => by
    change (v : Fin (TD j).n → K) a + (w : Fin (TD j).n → K) a = 0
    rw [hv a ha, hw a ha, add_zero]
  smul_mem' := fun k v hv a ha => by
    change k * (v : Fin (TD j).n → K) a = 0
    rw [hv a ha, mul_zero]

lemma filt_step {j i n : ℕ} (hj : j < 122) (hi : i < dg j) (y : Fin (TD (sD j i)).n → K)
    (hy : ∀ b, wD (sD j i) b.1 < n → y b = 0) (a : Fin (TD j).n) (ha : wD j a < n + 1) :
    (GM j i *ᵥ y) a = 0 := by
  change ∑ b, GM j i a b * y b = 0
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h : GM j i a b = 0
  · rw [h, zero_mul]
  · have h1 := wt_lt hj hi a b h
    rw [hy b (by omega), mul_zero]

noncomputable def injD (k : ℕ) : ℕ :=
  bif Nat.beq k 7 || Nat.beq k 119 then 1 else if k = 121 then 8 else 0

lemma injD_zero {k : ℕ} (h1 : k ≠ 119) (h2 : k ≠ 7) (h3 : k ≠ 121) : injD k = 0 := by
  have a : Nat.beq k 7 = false := Bool.eq_false_iff.2 fun h => h2 (of_beq h)
  have b : Nat.beq k 119 = false := Bool.eq_false_iff.2 fun h => h1 (of_beq h)
  rw [injD, a, b, if_neg h3]
  rfl

lemma count' {k : ℕ} (hk : k < 122) :
    (TD k).n + ∑ j ∈ Finset.range 122, (if tD j = k then (TD j).n else 0) =
      ∑ j ∈ Finset.range 122, ∑ i ∈ Finset.range (dg j), (if sD j i = k then (TD j).n else 0) +
        injD k := by
  have h := of_beq (count_all _ hk)
  simp only [nsum_eq, cond_beq] at h
  exact h

lemma filt_zero (j : ℕ) : filt j 0 = ⊤ :=
  eq_top_iff.2 fun _ _ _ ha => absurd ha (Nat.not_lt_zero _)

lemma lt_sup_succ {α : Type} [Fintype α] (f : α → ℕ) (x : α) : f x < Finset.univ.sup f + 1 :=
  Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x))

lemma exists_top : ∃ L : ℕ, ∀ j : Fin 122, filt j.1 L = ⊥ := by
  have key : ∃ L : ℕ, ∀ p : (Σ j : Fin 122, Fin (TD j.1).n), wD p.1.1 p.2.1 < L :=
    ⟨_, lt_sup_succ (fun p : (Σ j : Fin 122, Fin (TD j.1).n) => wD p.1.1 p.2.1)⟩
  obtain ⟨L, hL⟩ := key
  exact ⟨L, fun j => eq_bot_iff.2 fun _ hv =>
    (Submodule.mem_bot K).2 (funext fun a => hv a (hL ⟨j, a⟩))⟩

lemma count_fin (N : ℕ) (a td d : ℕ → ℕ) (s : ℕ → ℕ → ℕ) (I k : ℕ)
    (h : a k + ∑ j ∈ Finset.range N, (if td j = k then a j else 0) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range (d j), (if s j i = k then a j else 0) + I) :
    a k + ∑ j : Fin N, (if td j.1 = k then a j.1 else 0) =
      (∑ j : Fin N, ∑ i : Fin (d j.1), (if s j.1 i.1 = k then a j.1 else 0)) + I := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if td j = k then a j else 0) N, h]
  refine congrArg (fun t => t + I) ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range (d j),
    (if s j i = k then a j else 0)) N]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Fin.sum_univ_eq_sum_range (fun i => if s j.1 i = k then a j.1 else 0) (d j.1)).symm

lemma glue_count (k : Fin 122) :
    Module.finrank K (TT k) + ∑ j : Fin 122,
      (if (⟨tD j.1, tD_lt j.2⟩ : Fin 122) = k then Module.finrank K (TT j) else 0) =
    (∑ j : Fin 122, ∑ i : Fin (dg j.1),
      (if (⟨sD j.1 i.1, sD_lt j.2 i.2⟩ : Fin 122) = k then Module.finrank K (TT j) else 0)) +
      injD k.1 := by
  simp only [RepData.finrank_T, Fin.ext_iff]
  exact count_fin 122 (fun j => (TD j).n) tD dg sD (injD k.1) k.1 (count' k.2)

noncomputable def cert : Cert K A TT where
  deg := fun j => dg j.1
  src := fun j i => ⟨sD j.1 i.1, sD_lt j.2 i.2⟩
  tau := fun j => ⟨tD j.1, tD_lt j.2⟩
  g := fun j i => RepData.hom (TD (sD j.1 i.1)) (TD j.1) (GM j.1 i.1)
    (fun s => (GM_comm j.2 i.2 s).symm)
  u := fun j i => RepData.hom (TD (tD j.1)) (TD (sD j.1 i.1)) (UM j.1 i.1)
    (fun s => (UM_comm j.2 i.2 s).symm)
  hinj := fun j y h => glue_inj j.2 y h
  hzero := fun j y => glue_zero j.2 y
  hexact := fun j z h => glue_exact j.2 z h
  F := fun j n => filt j.1 n
  F0 := fun j => filt_zero j.1
  Fg := fun j i _ y hy => fun a ha => filt_step j.2 i.2 y hy a ha
  L := Classical.choose exists_top
  Fend := Classical.choose_spec exists_top
  inj := fun k => injD k.1
  hcount := glue_count

lemma RepData.ext' (D D' : RepData) (h : D.n = D'.n)
    (hE : ∀ i j, D.E i j = D'.E (Fin.cast h i) (Fin.cast h j))
    (hX : ∀ i j, D.X i j = D'.X (Fin.cast h i) (Fin.cast h j))
    (hB : ∀ i j, D.B i j = D'.B (Fin.cast h i) (Fin.cast h j))
    (hC : ∀ i j, D.C i j = D'.C (Fin.cast h i) (Fin.cast h j)) : D = D' := by
  obtain ⟨n, E, X, B, C, _, _, _, _, _, _, _, _, _, _, _, _⟩ := D
  obtain ⟨n', E', X', B', C', _, _, _, _, _, _, _, _, _, _, _, _⟩ := D'
  dsimp only at h
  subst h
  have e1 : E = E' := Matrix.ext hE
  have e2 : X = X' := Matrix.ext hX
  have e3 : B = B' := Matrix.ext hB
  have e4 : C = C' := Matrix.ext hC
  subst e1 e2 e3 e4
  rfl

def ent0E : Matrix (Fin 5) (Fin 5) (ZMod 2) := I0.E
def ent0X : Matrix (Fin 5) (Fin 5) (ZMod 2) := I0.X
def ent0B : Matrix (Fin 5) (Fin 5) (ZMod 2) := I0.B
def ent0C : Matrix (Fin 5) (Fin 5) (ZMod 2) := I0.C

lemma ent0 : (∀ i j : Fin 5, b2 ((eN 119).testBit (32 * i.1 + j.1)) - ent0E i j = 0) ∧
    (∀ i j : Fin 5, b2 ((xN 119).testBit (32 * i.1 + j.1)) - ent0X i j = 0) ∧
    (∀ i j : Fin 5, b2 ((bN 119).testBit (32 * i.1 + j.1)) - ent0B i j = 0) ∧
    (∀ i j : Fin 5, b2 ((cN 119).testBit (32 * i.1 + j.1)) - ent0C i j = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

def ent1E : Matrix (Fin 3) (Fin 3) (ZMod 2) := I1.E
def ent1X : Matrix (Fin 3) (Fin 3) (ZMod 2) := I1.X
def ent1B : Matrix (Fin 3) (Fin 3) (ZMod 2) := I1.B
def ent1C : Matrix (Fin 3) (Fin 3) (ZMod 2) := I1.C

lemma ent1 : (∀ i j : Fin 3, b2 ((eN 7).testBit (32 * i.1 + j.1)) - ent1E i j = 0) ∧
    (∀ i j : Fin 3, b2 ((xN 7).testBit (32 * i.1 + j.1)) - ent1X i j = 0) ∧
    (∀ i j : Fin 3, b2 ((bN 7).testBit (32 * i.1 + j.1)) - ent1B i j = 0) ∧
    (∀ i j : Fin 3, b2 ((cN 7).testBit (32 * i.1 + j.1)) - ent1C i j = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma TD_119 : TD 119 = I0 :=
  RepData.ext' _ _ special.2.1
    (fun i j => sub_eq_zero.1 (ent0.1 (Fin.cast special.2.1 i)
      (Fin.cast special.2.1 j)))
    (fun i j => sub_eq_zero.1 (ent0.2.1 (Fin.cast special.2.1 i)
      (Fin.cast special.2.1 j)))
    (fun i j => sub_eq_zero.1 (ent0.2.2.1 (Fin.cast special.2.1 i)
      (Fin.cast special.2.1 j)))
    (fun i j => sub_eq_zero.1 (ent0.2.2.2 (Fin.cast special.2.1 i)
      (Fin.cast special.2.1 j)))

lemma TD_7 : TD 7 = I1 :=
  RepData.ext' _ _ special.2.2
    (fun i j => sub_eq_zero.1 (ent1.1 (Fin.cast special.2.2 i)
      (Fin.cast special.2.2 j)))
    (fun i j => sub_eq_zero.1 (ent1.2.1 (Fin.cast special.2.2 i)
      (Fin.cast special.2.2 j)))
    (fun i j => sub_eq_zero.1 (ent1.2.2.1 (Fin.cast special.2.2 i)
      (Fin.cast special.2.2 j)))
    (fun i j => sub_eq_zero.1 (ent1.2.2.2 (Fin.cast special.2.2 i)
      (Fin.cast special.2.2 j)))

lemma sum_inj (f : ℕ → ℕ) (h0 : f 121 = 0) :
    ∑ k : Fin 122, injD k.1 * f k.1 = f 119 + f 7 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => injD k * f k) 122]
  have h : ∀ k ∈ Finset.range 122, injD k * f k =
      (if k = 119 then f 119 else 0) + (if k = 7 then f 7 else 0) := by
    intro k _
    by_cases h1 : k = 119
    · subst h1; simp [injD]
    · by_cases h2 : k = 7
      · subst h2; simp [injD]
      · by_cases h3 : k = 121
        · subst h3; simp [h0]
        · rw [injD_zero h1 h2 h3, if_neg h1, if_neg h2, zero_mul, add_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

lemma homBound : HomBound K A TT cert.inj := by
  intro N _ _ _ _ _
  change ∑ k : Fin 122, injD k.1 * Module.finrank K (N →ₗ[A] (TD k.1).T) ≤ _
  rw [sum_inj (fun k => Module.finrank K (N →ₗ[A] (TD k).T)) ?_]
  · rw [TD_119, TD_7]
    exact hN
  · have h : Subsingleton (TD 121).T := by
      have : IsEmpty (Fin (TD 121).n) := by
        have h0 : (TD 121).n = 0 := special.1
        rw [h0]; infer_instance
      exact inferInstanceAs (Subsingleton (Fin (TD 121).n → K))
    have : Subsingleton (N →ₗ[A] (TD 121).T) :=
      ⟨fun f g => LinearMap.ext fun v => Subsingleton.elim _ _⟩
    exact Module.finrank_zero_of_subsingleton

lemma separates : Separates K A TT := by
  intro N _ _ _ _ _ v hv
  rcases hsep v hv with h | h
  · rw [← TD_119] at h
    exact ⟨⟨119, by decide⟩, h⟩
  · rw [← TD_7] at h
    exact ⟨⟨7, by decide⟩, h⟩

lemma neg_mat {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) : -M = M := by
  ext i j
  exact ZMod.neg_eq_self_mod_two _

/-- with a variable index nothing can be evaluated by the unifier -/
lemma indec_gen (j : ℕ) (hj : j < 122) (hn : 0 < (TD j).n)
    (θ : Matrix (Fin (TD j).n) (Fin (TD j).n) K)
    (P : ∀ i : ℕ, Gen → Matrix (Fin (TD j).n) (Fin (TD (sD j i)).n) K)
    (hP : ∀ i : ℕ, i < dg j → θ * GM j i =
      ((TD j).E * P i Gen.e + P i Gen.e * (TD (sD j i)).E +
        ((TD j).X * P i Gen.x + P i Gen.x * (TD (sD j i)).X)) +
      ((TD j).B * P i Gen.b + P i Gen.b * (TD (sD j i)).B +
        ((TD j).C * P i Gen.c + P i Gen.c * (TD (sD j i)).C)))
    (hθ : θ.trace = 1) : IsIndecomposable A (TD j).T := by
  refine cert_indec cert homBound separates ⟨j, hj⟩ ?_ ?_
  · refine Module.nontrivial_of_finrank_pos (R := K) ?_
    rw [RepData.finrank_T]
    exact hn
  · rintro ⟨β, hβ⟩
    refine nonsplit (TD j) (dg j) (fun i => TD (sD j i.1)) (fun i => GM j i.1) θ
      (fun i => P i.1) (fun i => ?_) hθ β hβ
    rw [hP i.1 i.2]
    simp only [sub_eq_add_neg, neg_mat, RepData.mat, add_assoc]

noncomputable def PG (i : ℕ) (s : Gen) : Matrix (Fin (TD 83).n) (Fin (TD (sD 83 i)).n) K :=
  PM i (match s with
    | Gen.e => 0
    | Gen.x => 1
    | Gen.b => 2
    | Gen.c => 3)

lemma big_n : (TD 83).n = 26 := nD_83

lemma big_pos : 0 < (TD 83).n := lt_of_lt_of_eq (by decide : 0 < 26) big_n.symm

lemma lt83 : 83 < 122 := by decide

lemma big_indec : IsIndecomposable A (TD 83).T :=
  indec_gen 83 lt83 big_pos thetaM PG (fun _ hi => theta_eq hi) theta_trace

lemma ent83 : ∀ i j : Fin 26, b2 ((eN 83).testBit (32 * i.1 + j.1)) =
    if i.1 = j.1 then (if i.1 < 18 then (1 : K) else 0) else 0 := by decide +kernel

lemma big_dim : 18 ≤ Module.finrank K
    (LinearMap.range (leftMul K (M := (TD 83).T) (gen Gen.e))) := by
  refine le_finrank_vertex _ 18 (le_of_le_of_eq (by decide : 18 ≤ 26) big_n.symm) ?_
  ext i j
  refine (ent83 (Fin.cast big_n i) (Fin.cast big_n j)).trans ?_
  simp [Matrix.diagonal_apply, Fin.ext_iff]

end Glue

end CE

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250410.main) := by
  intro h
  have h1 := h CE.K CE.A CE.split (CE.cert_repFinite CE.cert CE.homBound CE.separates)
    (CE.TD 83).T (Module.Finite.of_restrictScalars_finite CE.K CE.A _) CE.big_indec
    (CE.gen CE.Gen.e) CE.prim
  have h2 := CE.big_dim
  have h3 := CE.finrank_A_le
  omega
