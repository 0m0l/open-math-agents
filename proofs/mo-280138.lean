import OMAStatements.S_mo_280138
import Mathlib

namespace OMA.Pf_mo_280138
open OMA.S_mo_280138

section general

variable {A : Type} [CommRing A]

/-- Two projective covers of the same module have isomorphic kernels. -/
theorem cover_unique {P P' M : Type} [AddCommGroup P] [Module A P] [AddCommGroup P']
    [Module A P'] [AddCommGroup M] [Module A M] (π : P →ₗ[A] M) (π' : P' →ₗ[A] M)
    (h : IsProjectiveCover π) (h' : IsProjectiveCover π') :
    Nonempty (LinearMap.ker π ≃ₗ[A] LinearMap.ker π') := by
  obtain ⟨hP, hs, hsup⟩ := h
  obtain ⟨hP', hs', hsup'⟩ := h'
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property π' π hs'
  have hφ' : ∀ x, π' (φ x) = π x := fun x => by rw [← hφ]; rfl
  have hφs : Function.Surjective φ := by
    have hr : LinearMap.range φ = ⊤ := by
      apply hsup'
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, hx⟩ := hs (π' y)
      have hy : y = φ x + (y - φ x) := by abel
      rw [hy]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub, hφ', hx, sub_self]
    exact LinearMap.range_eq_top.mp hr
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ LinearMap.id hφs
  have hσ' : ∀ y, φ (σ y) = y := fun y => by
    have h1 := congrArg (fun f => f y) hσ
    simpa using h1
  have hσs : LinearMap.range σ = ⊤ := by
    apply hsup
    rw [eq_top_iff]
    intro x _
    have hx : x = σ (φ x) + (x - σ (φ x)) := by abel
    rw [hx]
    refine Submodule.add_mem_sup ⟨φ x, rfl⟩ ?_
    have h2 : π (σ (φ x)) = π x := by rw [← hφ' (σ (φ x)), hσ', hφ']
    rw [LinearMap.mem_ker, map_sub, h2, sub_self]
  have hφi : Function.Injective φ := by
    intro x y hxy
    obtain ⟨x', rfl⟩ := LinearMap.range_eq_top.mp hσs x
    obtain ⟨y', rfl⟩ := LinearMap.range_eq_top.mp hσs y
    rw [hσ', hσ'] at hxy
    rw [hxy]
  have hmaps : ∀ x ∈ LinearMap.ker π, φ x ∈ LinearMap.ker π' := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hφ', hx]
  refine ⟨LinearEquiv.ofBijective (φ.restrict hmaps) ⟨?_, ?_⟩⟩
  · intro x y hxy
    apply Subtype.ext
    apply hφi
    exact congrArg Subtype.val hxy
  · intro y
    obtain ⟨x, hx⟩ := hφs y.1
    have hxk : x ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, ← hφ', hx]
      exact LinearMap.mem_ker.mp y.2
    exact ⟨⟨x, hxk⟩, Subtype.ext hx⟩

/-- A submodule of a finite free module all of whose coordinates lie in an ideal inside the
Jacobson radical is superfluous (Nakayama). -/
theorem superfluous_of_le {n : ℕ} (I : Ideal A) (hI : I ≤ Ideal.jacobson ⊥)
    (Z : Submodule A (Fin n → A)) (hZ : ∀ v ∈ Z, ∀ j, v j ∈ I) :
    ∀ N : Submodule A (Fin n → A), N ⊔ Z = ⊤ → N = ⊤ := by
  intro N hN
  have hZle : Z ≤ I • (⊤ : Submodule A (Fin n → A)) := by
    intro v hv
    have hsum : v = ∑ j, v j • (Pi.single j (1 : A) : Fin n → A) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hZ v hv j) Submodule.mem_top
  have htop : (⊤ : Submodule A (Fin n → A)) ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hI
      (hN.symm.le.trans (sup_le_sup_left hZle N))
  exact eq_top_iff.mpr htop

/-- The bidiagonal map `(Dv)_j = p v_j + q v_{j+1}`. -/
def Dm (p q : A) (n : ℕ) : (Fin (n + 2) → A) →ₗ[A] (Fin (n + 1) → A) where
  toFun v j := p * v j.castSucc + q * v j.succ
  map_add' v w := by
    ext j
    simp only [Pi.add_apply]
    ring
  map_smul' r v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Multiplication by `s` on the rank one free module. -/
def g0 (s : A) : (Fin 1 → A) →ₗ[A] A where
  toFun v := s * v 0
  map_add' v w := by
    simp only [Pi.add_apply]
    ring
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable [Algebra (ZMod 2) A]

/-- The data of an explicit minimal resolution of the simple module over a four-dimensional
local algebra with basis `1, x, y, s` over `ZMod 2`. -/
structure Data (A : Type) [CommRing A] [Algebra (ZMod 2) A] where
  s : A
  a : A →ₗ[ZMod 2] ZMod 2
  d : A →ₗ[ZMod 2] ZMod 2
  p : ℕ → A
  q : ℕ → A
  t : ℕ → A
  b : ℕ → A →ₗ[ZMod 2] ZMod 2
  c : ℕ → A →ₗ[ZMod 2] ZMod 2
  hs : ∀ v, s * v = a v • s
  hs0 : s ≠ 0
  hp : ∀ k v, p k * v = a v • p k + b k v • s
  hq : ∀ k v, q k * v = a v • q k + c k v • s
  hdec : ∀ k v, v = a v • (1 : A) + b k v • q (k + 1) + c k v • p (k + 1) + d v • s
  hind : ∀ k (α β γ : ZMod 2), α • p k + β • q k + γ • s = 0 → α = 0 ∧ β = 0 ∧ γ = 0
  hpt : ∀ k, p (k + 1) * t k = s
  hqt : ∀ k, q (k + 1) * t k = 0
  hpp : ∀ k, p k * p (k + 1) = 0
  hqq : ∀ k, q k * q (k + 1) = 0
  hpq : ∀ k, p k * q (k + 1) + q k * p (k + 1) = 0
  hsp : ∀ k, s * p k = 0
  hsq : ∀ k, s * q k = 0
  hnil : ∀ v, a v = 0 → v * v * v = 0
  ha1 : a 1 = 1
  hdim : Module.finrank (ZMod 2) A = 4

/-- The syzygy modules: `Z D n` is the `(n+1)`-st syzygy of the simple module, inside `A^(n+1)`. -/
def Z (D : Data A) : (n : ℕ) → Submodule A (Fin (n + 1) → A)
  | 0 => LinearMap.ker (g0 D.s)
  | (n + 1) => LinearMap.ker (Dm (D.p (n + 1)) (D.q (n + 1)) n)

theorem mem_Z0 (D : Data A) (v : Fin 1 → A) : v ∈ Z D 0 ↔ D.a (v 0) = 0 := by
  show D.s * v 0 = 0 ↔ _
  rw [D.hs]
  constructor
  · intro h
    rcases smul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h D.hs0
  · intro h
    rw [h, zero_smul]

theorem ker_good (D : Data A) (k n : ℕ) (v : Fin (n + 2) → A)
    (hv : Dm (D.p k) (D.q k) n v = 0) :
    (∀ j, D.a (v j) = 0) ∧ ∀ i : Fin (n + 1), D.b k (v i.castSucc) = D.c k (v i.succ) := by
  have key : ∀ i : Fin (n + 1), D.a (v i.castSucc) = 0 ∧ D.a (v i.succ) = 0 ∧
      D.b k (v i.castSucc) = D.c k (v i.succ) := by
    intro i
    have h := congrFun hv i
    change D.p k * v i.castSucc + D.q k * v i.succ = 0 at h
    rw [D.hp, D.hq] at h
    have h2 : D.a (v i.castSucc) • D.p k + D.a (v i.succ) • D.q k +
        (D.b k (v i.castSucc) + D.c k (v i.succ)) • D.s = 0 := by
      rw [add_smul, ← h]
      abel
    obtain ⟨h3, h4, h5⟩ := D.hind k _ _ _ h2
    refine ⟨h3, h4, ?_⟩
    have h6 := eq_neg_of_add_eq_zero_left h5
    rw [h6, ZMod.neg_eq_self_mod_two]
  refine ⟨?_, fun i => (key i).2.2⟩
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · have h7 := (key 0).1
    simpa using h7
  · exact (key i).2.1

theorem good_range (D : Data A) (k n : ℕ) (v : Fin (n + 1) → A) (ha : ∀ j, D.a (v j) = 0)
    (hbc : ∀ i : Fin n, D.b k (v i.castSucc) = D.c k (v i.succ)) :
    ∃ w : Fin (n + 2) → A, Dm (D.p (k + 1)) (D.q (k + 1)) n w = v := by
  let τ : Fin (n + 2) → ZMod 2 :=
    Fin.cons (α := fun _ => ZMod 2) (D.c k (v 0)) (fun j => D.b k (v j))
  let σ : Fin (n + 2) → ZMod 2 :=
    Fin.snoc (α := fun _ => ZMod 2) (fun j => D.d (v j)) 0
  have hτ : ∀ j : Fin (n + 1), τ j.castSucc = D.c k (v j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [τ]
    · rw [← Fin.succ_castSucc]
      simp only [τ, Fin.cons_succ]
      exact hbc i
  refine ⟨fun i => τ i • (1 : A) + σ i • D.t k, ?_⟩
  ext j
  show D.p (k + 1) * (τ j.castSucc • (1 : A) + σ j.castSucc • D.t k) +
    D.q (k + 1) * (τ j.succ • (1 : A) + σ j.succ • D.t k) = v j
  have h1 : τ j.succ = D.b k (v j) := by simp [τ]
  have h2 : σ j.castSucc = D.d (v j) := by simp [σ]
  rw [hτ, h1, h2]
  conv_rhs => rw [D.hdec k (v j)]
  rw [ha j]
  simp only [mul_add, mul_smul_comm, mul_one, D.hpt, D.hqt, smul_zero, zero_smul, add_zero,
    zero_add]
  abel

theorem comp_zero (D : Data A) (k n : ℕ) (w : Fin (n + 3) → A) :
    Dm (D.p k) (D.q k) n (Dm (D.p (k + 1)) (D.q (k + 1)) (n + 1) w) = 0 := by
  ext j
  show D.p k * (D.p (k + 1) * w j.castSucc.castSucc + D.q (k + 1) * w j.castSucc.succ) +
    D.q k * (D.p (k + 1) * w j.succ.castSucc + D.q (k + 1) * w j.succ.succ) = 0
  rw [Fin.succ_castSucc]
  linear_combination (w j.castSucc.castSucc) * D.hpp k + (w j.succ.castSucc) * D.hpq k +
    (w j.succ.succ) * D.hqq k

theorem comp_zero0 (D : Data A) (w : Fin 2 → A) :
    g0 D.s (Dm (D.p 1) (D.q 1) 0 w) = 0 := by
  show D.s * (D.p 1 * w (Fin.castSucc 0) + D.q 1 * w (Fin.succ 0)) = 0
  linear_combination (w (Fin.castSucc 0)) * D.hsp 1 + (w (Fin.succ 0)) * D.hsq 1

/-- Exactness of the explicit complex. -/
theorem range_eq (D : Data A) (n : ℕ) :
    LinearMap.range (Dm (D.p (n + 1)) (D.q (n + 1)) n) = Z D n := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    cases n with
    | zero => exact LinearMap.mem_ker.mpr (comp_zero0 D w)
    | succ m => exact LinearMap.mem_ker.mpr (comp_zero D (m + 1) m w)
  · intro v hv
    cases n with
    | zero =>
      have h0 := (mem_Z0 D v).mp hv
      obtain ⟨w, hw⟩ := good_range D 0 0 v
        (fun j => by rw [Fin.fin_one_eq_zero j]; exact h0) (fun i => i.elim0)
      exact ⟨w, hw⟩
    | succ m =>
      obtain ⟨h1, h2⟩ := ker_good D (m + 1) m v (LinearMap.mem_ker.mp hv)
      obtain ⟨w, hw⟩ := good_range D (m + 1) (m + 1) v h1 h2
      exact ⟨w, hw⟩

/-- The maximal ideal, as the annihilator of the socle element. -/
def Iof (D : Data A) : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A A D.s)

theorem mem_Iof (D : Data A) (x : A) : x ∈ Iof D ↔ D.a x = 0 := by
  rw [Iof, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, D.hs]
  constructor
  · intro h
    rcases smul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h D.hs0
  · intro h
    rw [h, zero_smul]

theorem Iof_le (D : Data A) : Iof D ≤ Ideal.jacobson ⊥ := by
  intro x hx
  have h0 := (mem_Iof D x).mp hx
  have h3 : x ^ 3 = 0 := by
    rw [pow_succ, pow_two]
    exact D.hnil x h0
  have hr : x ∈ (⊥ : Ideal A).radical := ⟨3, by rw [h3]; exact Submodule.zero_mem _⟩
  exact Ideal.radical_le_jacobson hr

theorem Z_coord (D : Data A) (n : ℕ) (v : Fin (n + 1) → A) (hv : v ∈ Z D n) (j : Fin (n + 1)) :
    v j ∈ Iof D := by
  rw [mem_Iof]
  cases n with
  | zero =>
    rw [Fin.fin_one_eq_zero j]
    exact (mem_Z0 D v).mp hv
  | succ m => exact (ker_good D (m + 1) m v (LinearMap.mem_ker.mp hv)).1 j

theorem Z_superfluous (D : Data A) (n : ℕ) :
    ∀ N : Submodule A (Fin (n + 1) → A), N ⊔ Z D n = ⊤ → N = ⊤ :=
  superfluous_of_le (Iof D) (Iof_le D) (Z D n) (fun v hv j => Z_coord D n v hv j)

/-- Dimension of an `A`-submodule equals that of a `ZMod 2`-submodule with the same elements. -/
theorem finrank_eq_of_mem_iff {V : Type} [AddCommGroup V] [Module A V] [Module (ZMod 2) V]
    [IsScalarTower (ZMod 2) A V] (S : Submodule A V) (T : Submodule (ZMod 2) V)
    (h : ∀ x, x ∈ S ↔ x ∈ T) : Module.finrank (ZMod 2) S = Module.finrank (ZMod 2) T :=
  LinearEquiv.finrank_eq
    { toFun := fun x => ⟨x.1, (h x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (h x.1).mpr x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem fin_of (D : Data A) : Module.Finite (ZMod 2) A :=
  Module.finite_of_finrank_pos (by rw [D.hdim]; norm_num)

theorem finrank_pi (D : Data A) (m : ℕ) : Module.finrank (ZMod 2) (Fin m → A) = 4 * m := by
  have _hfin := fin_of D
  rw [Module.finrank_pi_fintype]
  simp [D.hdim, mul_comm]

theorem rank_nullity (D : Data A) {m : ℕ} {W : Type} [AddCommGroup W] [Module A W]
    [Module (ZMod 2) W] [IsScalarTower (ZMod 2) A W] (f : (Fin m → A) →ₗ[A] W) :
    Module.finrank (ZMod 2) (LinearMap.range f) + Module.finrank (ZMod 2) (LinearMap.ker f)
      = 4 * m := by
  have _hfin := fin_of D
  have h := LinearMap.finrank_range_add_finrank_ker (f.restrictScalars (ZMod 2))
  rw [finrank_pi D m] at h
  rw [finrank_eq_of_mem_iff (LinearMap.range f) (LinearMap.range (f.restrictScalars (ZMod 2)))
      (fun x => Iff.rfl),
    finrank_eq_of_mem_iff (LinearMap.ker f) (LinearMap.ker (f.restrictScalars (ZMod 2)))
      (fun x => Iff.rfl)]
  exact h

theorem finrank_Z0 (D : Data A) : Module.finrank (ZMod 2) (Z D 0) = 3 := by
  have h := rank_nullity D (g0 D.s)
  have hr : Module.finrank (ZMod 2) (LinearMap.range (g0 D.s)) = 1 := by
    have e1 := finrank_eq_of_mem_iff (LinearMap.range (g0 D.s))
      (Submodule.span (ZMod 2) {D.s}) (by
        intro x
        rw [Submodule.mem_span_singleton]
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨D.a (v 0), (D.hs (v 0)).symm⟩
        · rintro ⟨k, rfl⟩
          refine ⟨fun _ => k • (1 : A), ?_⟩
          show D.s * (k • (1 : A)) = k • D.s
          rw [mul_smul_comm, mul_one])
    rw [e1]
    exact finrank_span_singleton D.hs0
  rw [hr] at h
  have h2 : Module.finrank (ZMod 2) (LinearMap.ker (g0 D.s)) = 3 := by omega
  exact h2

theorem finrank_Z (D : Data A) : ∀ n, Module.finrank (ZMod 2) (Z D n) = 2 * n + 3
  | 0 => finrank_Z0 D
  | (n + 1) => by
    have h := rank_nullity D (Dm (D.p (n + 1)) (D.q (n + 1)) n)
    rw [range_eq D n, finrank_Z D n] at h
    have h2 : Module.finrank (ZMod 2) (LinearMap.ker (Dm (D.p (n + 1)) (D.q (n + 1)) n))
        = 2 * (n + 1) + 3 := by omega
    exact h2

/-- Every syzygy sequence of the simple module has dimensions `2 n + 1`. -/
theorem syz_dims (D : Data A) (M P : ℕ → Type) [∀ n, AddCommGroup (M n)]
    [∀ n, Module A (M n)] [∀ n, Module (ZMod 2) (M n)] [∀ n, IsScalarTower (ZMod 2) A (M n)]
    [∀ n, AddCommGroup (P n)] [∀ n, Module A (P n)] (π : ∀ n, P n →ₗ[A] M n)
    (h : IsSyzygySequence π) : ∀ n, Module.finrank (ZMod 2) (M n) = 2 * n + 1 := by
  obtain ⟨hsimple, hcov, hiso⟩ := h
  have _hnt := IsSimpleModule.nontrivial A (M 0)
  obtain ⟨m0, hm0⟩ := exists_ne (0 : M 0)
  let F : (Fin 1 → A) →ₗ[A] M 0 :=
    (LinearMap.toSpanSingleton A (M 0) m0) ∘ₗ (LinearMap.proj 0)
  have hFs : Function.Surjective F := fun y => by
    obtain ⟨x, hx⟩ := IsSimpleModule.toSpanSingleton_surjective A hm0 y
    exact ⟨fun _ => x, hx⟩
  have hk1 : ∀ x : A, D.a x = 0 → x • m0 = 0 := by
    intro x hx
    have h3 : x • x • x • m0 = 0 := by
      rw [smul_smul, smul_smul, D.hnil x hx, zero_smul]
    rcases eq_bot_or_eq_top (LinearMap.ker (LinearMap.lsmul A (M 0) x)) with hb | ht
    · have hinj : Function.Injective (LinearMap.lsmul A (M 0) x) := LinearMap.ker_eq_bot.mp hb
      have h4 : x • x • m0 = 0 := hinj (by simpa using h3)
      exact hinj (by simpa using h4)
    · have hmem : m0 ∈ LinearMap.ker (LinearMap.lsmul A (M 0) x) := by
        rw [ht]
        exact Submodule.mem_top
      simpa using hmem
  have hkey : ∀ x : A, x • m0 = 0 ↔ D.a x = 0 := by
    intro x
    refine ⟨fun hx => ?_, hk1 x⟩
    by_contra hne
    have h01 : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
    have ha := h01 _ hne
    have hy : D.a (x - 1) = 0 := by rw [map_sub, ha, D.ha1, sub_self]
    have h5 := hk1 (x - 1) hy
    rw [sub_smul, one_smul, hx, zero_sub, neg_eq_zero] at h5
    exact hm0 h5
  have hker : LinearMap.ker F = Z D 0 := by
    ext v
    rw [LinearMap.mem_ker, mem_Z0]
    exact hkey (v 0)
  have hFcov : IsProjectiveCover F :=
    ⟨inferInstance, hFs, by rw [hker]; exact Z_superfluous D 0⟩
  have hiso' : ∀ n, Nonempty (M (n + 1) ≃ₗ[A] Z D n) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨e1⟩ := hiso 0
      obtain ⟨e2⟩ := cover_unique (π 0) F (hcov 0) hFcov
      exact ⟨e1.trans (e2.trans (LinearEquiv.ofEq _ _ hker))⟩
    | succ n ih =>
      obtain ⟨e0⟩ := ih
      obtain ⟨e1⟩ := hiso (n + 1)
      have hmem : ∀ w, Dm (D.p (n + 1)) (D.q (n + 1)) n w ∈ Z D n := fun w => by
        rw [← range_eq D n]
        exact ⟨w, rfl⟩
      let G : (Fin (n + 2) → A) →ₗ[A] M (n + 1) :=
        e0.symm.toLinearMap ∘ₗ (Dm (D.p (n + 1)) (D.q (n + 1)) n).codRestrict (Z D n) hmem
      have hGker : LinearMap.ker G = Z D (n + 1) := by
        ext w
        show e0.symm ((Dm (D.p (n + 1)) (D.q (n + 1)) n).codRestrict (Z D n) hmem w) = 0 ↔
          Dm (D.p (n + 1)) (D.q (n + 1)) n w = 0
        rw [LinearEquiv.map_eq_zero_iff]
        exact Subtype.ext_iff
      have hGs : Function.Surjective G := by
        intro y
        have hy : (e0 y).1 ∈ LinearMap.range (Dm (D.p (n + 1)) (D.q (n + 1)) n) := by
          rw [range_eq D n]
          exact (e0 y).2
        obtain ⟨w, hw⟩ := hy
        refine ⟨w, ?_⟩
        show e0.symm ((Dm (D.p (n + 1)) (D.q (n + 1)) n).codRestrict (Z D n) hmem w) = y
        have h6 : (Dm (D.p (n + 1)) (D.q (n + 1)) n).codRestrict (Z D n) hmem w = e0 y :=
          Subtype.ext hw
        rw [h6, LinearEquiv.symm_apply_apply]
      have hGcov : IsProjectiveCover G :=
        ⟨inferInstance, hGs, by rw [hGker]; exact Z_superfluous D (n + 1)⟩
      obtain ⟨e2⟩ := cover_unique (π (n + 1)) G (hcov (n + 1)) hGcov
      exact ⟨e1.trans (e2.trans (LinearEquiv.ofEq _ _ hGker))⟩
  intro n
  cases n with
  | zero =>
    have h := rank_nullity D F
    rw [hker, finrank_Z0 D] at h
    have h7 : Module.finrank (ZMod 2) (LinearMap.range F) = Module.finrank (ZMod 2) (M 0) := by
      rw [LinearMap.range_eq_top.mpr hFs]
      exact (Submodule.topEquiv.restrictScalars (ZMod 2)).finrank_eq
    omega
  | succ n =>
    obtain ⟨e⟩ := hiso' n
    rw [(e.restrictScalars (ZMod 2)).finrank_eq, finrank_Z D n]
    ring

end general

section concrete

def X (e : ZMod 2) : Alg e := ⟨0, 1, 0, 0⟩
def Y (e : ZMod 2) : Alg e := ⟨0, 0, 1, 0⟩
def U (e : ZMod 2) : Alg e := ⟨0, 1, 1, 0⟩
def S (e : ZMod 2) : Alg e := ⟨0, 0, 0, 1⟩

def la (e : ZMod 2) : Alg e →ₗ[ZMod 2] ZMod 2 where
  toFun := Alg.a
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def lb (e : ZMod 2) : Alg e →ₗ[ZMod 2] ZMod 2 where
  toFun := Alg.b
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def lc (e : ZMod 2) : Alg e →ₗ[ZMod 2] ZMod 2 where
  toFun := Alg.c
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def ld (e : ZMod 2) : Alg e →ₗ[ZMod 2] ZMod 2 where
  toFun := Alg.d
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def lbc (e : ZMod 2) : Alg e →ₗ[ZMod 2] ZMod 2 where
  toFun := fun v => v.b + v.c
  map_add' := fun x y => by
    show x.b + y.b + (x.c + y.c) = x.b + x.c + (y.b + y.c)
    ring
  map_smul' := fun k x => by
    show k * x.b + k * x.c = k * (x.b + x.c)
    ring

def equivFun (e : ZMod 2) : Alg e ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun v := ![v.a, v.b, v.c, v.d]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  map_add' := fun x y => by
    ext i
    fin_cases i <;> rfl
  map_smul' := fun k x => by
    ext i
    fin_cases i <;> rfl
  left_inv := fun x => by
    cases x
    rfl
  right_inv := fun f => by
    ext i
    fin_cases i <;> rfl

theorem finrank_alg (e : ZMod 2) : Module.finrank (ZMod 2) (Alg e) = 4 := by
  rw [(equivFun e).finrank_eq]
  simp

/-- Resolution data for `F_2[x,y]/(x^2, y^2)`. -/
def data0 : Data (Alg 0) where
  s := S 0
  a := la 0
  d := ld 0
  p := fun _ => Y 0
  q := fun _ => X 0
  t := fun _ => X 0
  b := fun _ => lb 0
  c := fun _ => lc 0
  hs := by decide
  hs0 := by decide
  hp := fun _ => by decide
  hq := fun _ => by decide
  hdec := fun _ => by decide
  hind := fun _ => by decide
  hpt := fun _ => by decide
  hqt := fun _ => by decide
  hpp := fun _ => by decide
  hqq := fun _ => by decide
  hpq := fun _ => by decide
  hsp := fun _ => by decide
  hsq := fun _ => by decide
  hnil := by decide
  ha1 := rfl
  hdim := finrank_alg 0

def pB (β : Bool) : Alg 1 := if β then X 1 else U 1

def bB (β : Bool) : Alg 1 →ₗ[ZMod 2] ZMod 2 := if β then lbc 1 else lc 1

/-- Resolution data for `F_2[x,y]/(x^2 + x y, y^2)`. -/
def data1 : Data (Alg 1) where
  s := S 1
  a := la 1
  d := ld 1
  p := fun k => pB k.bodd
  q := fun k => pB (!k.bodd)
  t := fun k => pB (!k.bodd)
  b := fun k => bB k.bodd
  c := fun k => bB (!k.bodd)
  hs := by decide
  hs0 := by decide
  hp := by
    intro k
    generalize k.bodd = β
    revert β
    decide
  hq := by
    intro k
    generalize k.bodd = β
    revert β
    decide
  hdec := by
    intro k
    simp only [Nat.bodd_succ]
    generalize k.bodd = β
    revert β
    decide
  hind := by
    intro k
    generalize k.bodd = β
    revert β
    decide
  hpt := by
    intro k
    simp only [Nat.bodd_succ]
    generalize k.bodd = β
    revert β
    decide
  hqt := by
    intro k
    simp only [Nat.bodd_succ]
    generalize k.bodd = β
    revert β
    decide
  hpp := by
    intro k
    simp only [Nat.bodd_succ]
    generalize k.bodd = β
    revert β
    decide
  hqq := by
    intro k
    simp only [Nat.bodd_succ]
    generalize k.bodd = β
    revert β
    decide
  hpq := by
    intro k
    simp only [Nat.bodd_succ]
    generalize k.bodd = β
    revert β
    decide
  hsp := by
    intro k
    generalize k.bodd = β
    revert β
    decide
  hsq := by
    intro k
    generalize k.bodd = β
    revert β
    decide
  hnil := by decide
  ha1 := rfl
  hdim := finrank_alg 1

theorem not_iso : ¬ Nonempty (Alg 0 ≃ₐ[ZMod 2] Alg 1) := by
  rintro ⟨φ⟩
  have h0 : ∀ z : Alg 0, z * z = 0 ∨ z * z = 1 := by decide
  have h1 : X 1 * X 1 ≠ 0 ∧ X 1 * X 1 ≠ 1 := by decide
  rcases h0 (φ.symm (X 1)) with h | h
  · have h2 := congrArg φ h
    rw [map_mul, AlgEquiv.apply_symm_apply, map_zero] at h2
    exact h1.1 h2
  · have h2 := congrArg φ h
    rw [map_mul, AlgEquiv.apply_symm_apply, map_one] at h2
    exact h1.2 h2

theorem loc (e : ZMod 2) : IsLocalRing (Alg e) := by
  have _hnt : Nontrivial (Alg e) := ⟨⟨0, 1, by revert e; decide⟩⟩
  have hu : ∀ (e : ZMod 2) (x : Alg e), x.a = 1 → x * (x * x * x) = 1 := by decide
  have ho : ∀ (e : ZMod 2) (x : Alg e), x.a = 1 ∨ (1 - x).a = 1 := by decide
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rcases ho e x with h | h
  · exact Or.inl (IsUnit.of_mul_eq_one _ (hu e x h))
  · exact Or.inr (IsUnit.of_mul_eq_one _ (hu e (1 - x) h))

theorem frob (e : ZMod 2) :
    ∃ lam : Alg e →ₗ[ZMod 2] ZMod 2, ∀ x : Alg e, x ≠ 0 → ∃ y : Alg e, lam (x * y) ≠ 0 := by
  refine ⟨ld e, ?_⟩
  revert e
  decide

end concrete

end OMA.Pf_mo_280138

theorem OMA.solution : type_of% @OMA.S_mo_280138.main := by
  refine ⟨OMA.Pf_mo_280138.not_iso, fun e => ⟨OMA.Pf_mo_280138.loc e, OMA.Pf_mo_280138.frob e, ?_⟩⟩
  have he : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  rcases he e with rfl | rfl
  · intro M P _ _ _ _ _ _ π h n
    exact OMA.Pf_mo_280138.syz_dims OMA.Pf_mo_280138.data0 M P π h n
  · intro M P _ _ _ _ _ _ π h n
    exact OMA.Pf_mo_280138.syz_dims OMA.Pf_mo_280138.data1 M P π h n
