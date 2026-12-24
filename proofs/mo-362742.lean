import OMAStatements.S_mo_362742
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace MO362742Proof

open CategoryTheory OMA.S_mo_362742

/-! ### Part 1A: Amitsur faithfully flat descent for finite jointly surjective flat covers -/

/-- The product of two flat `T`-modules is flat. -/
lemma flat_prod {T M₁ M₂ : Type} [CommRing T] [AddCommGroup M₁] [Module T M₁]
    [AddCommGroup M₂] [Module T M₂] [Module.Flat T M₁] [Module.Flat T M₂] :
    Module.Flat T (M₁ × M₂) := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N₁ N₂ _ _ _ _ f hf x y hxy
  have hcomm1 : (LinearMap.lTensor M₁ f).comp (LinearMap.rTensor N₁ (LinearMap.fst T M₁ M₂)) =
      (LinearMap.rTensor N₂ (LinearMap.fst T M₁ M₂)).comp (LinearMap.lTensor (M₁ × M₂) f) :=
    TensorProduct.ext' fun _ _ => rfl
  have hcomm2 : (LinearMap.lTensor M₂ f).comp (LinearMap.rTensor N₁ (LinearMap.snd T M₁ M₂)) =
      (LinearMap.rTensor N₂ (LinearMap.snd T M₁ M₂)).comp (LinearMap.lTensor (M₁ × M₂) f) :=
    TensorProduct.ext' fun _ _ => rfl
  have h1 : LinearMap.lTensor M₁ f (LinearMap.rTensor N₁ (LinearMap.fst T M₁ M₂) x) =
      LinearMap.lTensor M₁ f (LinearMap.rTensor N₁ (LinearMap.fst T M₁ M₂) y) := by
    exact (LinearMap.congr_fun hcomm1 x).trans
      ((congrArg (LinearMap.rTensor N₂ (LinearMap.fst T M₁ M₂)) hxy).trans
        (LinearMap.congr_fun hcomm1 y).symm)
  have h2 : LinearMap.lTensor M₂ f (LinearMap.rTensor N₁ (LinearMap.snd T M₁ M₂) x) =
      LinearMap.lTensor M₂ f (LinearMap.rTensor N₁ (LinearMap.snd T M₁ M₂) y) := by
    exact (LinearMap.congr_fun hcomm2 x).trans
      ((congrArg (LinearMap.rTensor N₂ (LinearMap.snd T M₁ M₂)) hxy).trans
        (LinearMap.congr_fun hcomm2 y).symm)
  have hx1 := Module.Flat.lTensor_preserves_injective_linearMap (M := M₁) f hf h1
  have hx2 := Module.Flat.lTensor_preserves_injective_linearMap (M := M₂) f hf h2
  have hdecomp : ∀ z : TensorProduct T (M₁ × M₂) N₁,
      z = LinearMap.rTensor N₁ (LinearMap.inl T M₁ M₂)
            (LinearMap.rTensor N₁ (LinearMap.fst T M₁ M₂) z) +
          LinearMap.rTensor N₁ (LinearMap.inr T M₁ M₂)
            (LinearMap.rTensor N₁ (LinearMap.snd T M₁ M₂) z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
      simp only [map_add]
      conv_lhs => rw [hu, hv]
      abel
    | tmul p n =>
      change p ⊗ₜ[T] n = (p.1, (0 : M₂)) ⊗ₜ[T] n + ((0 : M₁), p.2) ⊗ₜ[T] n
      rw [← TensorProduct.add_tmul]
      congr 1; ext <;> simp
  rw [hdecomp x, hdecomp y, hx1, hx2]

/-- A finite product of flat `T`-modules is flat. -/
lemma flat_pi_fin {T : Type} [CommRing T] :
    ∀ (k : ℕ) (A : Fin k → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module T (A i)],
      (∀ i, Module.Flat T (A i)) → Module.Flat T (∀ i : Fin k, A i)
  | 0, A, _, _, _ =>
      have _ : Subsingleton (∀ i : Fin 0, A i) := ⟨fun f g => funext fun i => Fin.elim0 i⟩
      Module.Flat.of_linearEquiv
        ({ toFun := fun _ => 0, invFun := fun _ => 0,
           left_inv := fun x => Subsingleton.elim _ x,
           right_inv := fun _ => rfl,
           map_add' := fun _ _ => rfl,
           map_smul' := fun _ _ => rfl } : (∀ i : Fin 0, A i) ≃ₗ[T] PUnit.{1})
  | k + 1, A, _, _, hf => by
      have _ : Module.Flat T (A 0) := hf 0
      have _ : Module.Flat T (∀ i : Fin k, A i.succ) :=
        flat_pi_fin k (fun i => A i.succ) (fun i => hf i.succ)
      let e : (∀ i : Fin (k + 1), A i) ≃ₗ[T] A 0 × (∀ i : Fin k, A i.succ) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have _ : Module.Flat T (A 0 × (∀ i : Fin k, A i.succ)) := flat_prod
      exact Module.Flat.of_linearEquiv e

/-- A finite family of flat `T`-algebras jointly surjective on `Spec` has faithfully flat product. -/
lemma faithfullyFlat_pi {T : Type} [CommRing T] {k : ℕ} (A : Fin k → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra T (A i)]
    (hflat : ∀ i, Module.Flat T (A i))
    (hsurj : ∀ P : Ideal T, P.IsPrime →
      ∃ (i : Fin k) (Q : Ideal (A i)), Q.IsPrime ∧ Ideal.comap (algebraMap T (A i)) Q = P) :
    Module.FaithfullyFlat T (∀ i : Fin k, A i) := by
  let B := ∀ i : Fin k, A i
  have _ : Module.Flat T B := flat_pi_fin k A hflat
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  refine ⟨inferInstance, fun I hI htop => ?_⟩
  obtain ⟨M, hMmax, hIM⟩ := I.exists_le_maximal hI
  obtain ⟨i, Q, hQp, hcomap⟩ := hsurj M hMmax.isPrime
  have h1mem : (1 : B) ∈ (I • (⊤ : Submodule T B)) := by rw [htop]; trivial
  have hle : I • (⊤ : Submodule T B) ≤
      (Q.comap (Pi.evalRingHom A i)).restrictScalars T := by
    rw [Submodule.smul_le]
    intro t ht b _
    change (t • b) i ∈ Q
    have htb : (t • b) i = algebraMap T (A i) t * b i := Algebra.smul_def t (b i)
    rw [htb]
    have htQ : algebraMap T (A i) t ∈ Q := by
      change t ∈ Ideal.comap (algebraMap T (A i)) Q
      rw [hcomap]; exact hIM ht
    exact Q.mul_mem_right (b i) htQ
  exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q (hle h1mem) isUnit_one)

/-- If `B` is a faithfully flat `T`-algebra and `(1 : B) ⊗ₜ m = 0` in `B ⊗_T M`, then `m = 0`. -/
lemma zero_of_one_tmul_eq_zero {T B M : Type} [CommRing T] [CommRing B] [Algebra T B]
    [Module.FaithfullyFlat T B] [AddCommGroup M] [Module T M] {m : M}
    (h : (1 : B) ⊗ₜ[T] m = (0 : TensorProduct T B M)) : m = 0 := by
  let I : Ideal T :=
    { carrier := {t : T | t • m = 0}
      add_mem' := fun {a b} ha hb => by change (a + b) • m = 0; rw [add_smul, ha, hb, add_zero]
      zero_mem' := zero_smul T m
      smul_mem' := fun c {x} hx => by change (c * x) • m = 0; rw [mul_smul, hx, smul_zero] }
  suffices htop : I = ⊤ by
    have h1 : (1 : T) ∈ I := htop ▸ Submodule.mem_top
    simpa [I] using h1
  by_contra hne
  have hBne : I • (⊤ : Submodule T B) ≠ ⊤ :=
    ((Module.FaithfullyFlat.iff_flat_and_proper_ideal T B).mp inferInstance).2 I hne
  let S : Submodule T M := Submodule.span T {m}
  have hinj : Function.Injective (LinearMap.lTensor B S.subtype) :=
    Module.Flat.lTensor_preserves_injective_linearMap S.subtype Subtype.val_injective
  have hS0 : (1 : B) ⊗ₜ[T] (⟨m, Submodule.mem_span_singleton_self m⟩ : S) = 0 :=
    hinj (by rw [LinearMap.lTensor_tmul, map_zero]; exact h)
  have hwd : ∀ x : S, ∃ q : B ⧸ (I • (⊤ : Submodule T B)),
      ∀ t : T, t • m = x.1 → Submodule.Quotient.mk (algebraMap T B t) = q := fun x => by
    obtain ⟨t₀, ht₀⟩ := Submodule.mem_span_singleton.mp x.2
    refine ⟨Submodule.Quotient.mk (algebraMap T B t₀), fun t ht => ?_⟩
    rw [Submodule.Quotient.eq]
    have hmem : t - t₀ ∈ I := by
      change (t - t₀) • m = 0; rw [sub_smul, ht, ht₀, sub_self]
    have heq : algebraMap T B t - algebraMap T B t₀ = (t - t₀) • (1 : B) := by
      rw [Algebra.smul_def, mul_one, map_sub]
    rw [heq]
    exact Submodule.smul_mem_smul hmem Submodule.mem_top
  let ψ : S →ₗ[T] B ⧸ (I • (⊤ : Submodule T B)) :=
    { toFun := fun x => Classical.choose (hwd x)
      map_add' := fun x y => by
        obtain ⟨tx, htx⟩ := Submodule.mem_span_singleton.mp x.2
        obtain ⟨ty, hty⟩ := Submodule.mem_span_singleton.mp y.2
        have hxy : (tx + ty) • m = (x + y).1 := by rw [add_smul, htx, hty]; rfl
        rw [← Classical.choose_spec (hwd x) tx htx,
            ← Classical.choose_spec (hwd y) ty hty,
            ← Classical.choose_spec (hwd (x + y)) (tx + ty) hxy,
            map_add, Submodule.Quotient.mk_add]
      map_smul' := fun r x => by
        obtain ⟨tx, htx⟩ := Submodule.mem_span_singleton.mp x.2
        have hrx : (r * tx) • m = (r • x).1 := by rw [mul_smul, htx]; rfl
        rw [← Classical.choose_spec (hwd x) tx htx,
            ← Classical.choose_spec (hwd (r • x)) (r * tx) hrx,
            RingHom.id_apply, ← Submodule.Quotient.mk_smul, map_mul, ← Algebra.smul_def] }
  let J : Submodule T B := I • (⊤ : Submodule T B)
  have hmulJ : ∀ (b : B) {y : B}, y ∈ J → b * y ∈ J := fun b {y} hy => by
    refine Submodule.smul_induction_on hy (fun r hr z _ => ?_) (fun u v hu hv => ?_)
    · rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    · rw [mul_add]; exact J.add_mem hu hv
  let qmul : B → B ⧸ J →ₗ[T] B ⧸ J := fun b =>
    Submodule.liftQ J ((Submodule.mkQ J).comp (LinearMap.mulLeft T b)) (fun y hy => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hmulJ b hy)
  have hqmul_mk : ∀ b y : B, qmul b (Submodule.Quotient.mk y) = Submodule.Quotient.mk (b * y) :=
    fun _ _ => rfl
  let bil : B →ₗ[T] S →ₗ[T] B ⧸ J :=
    { toFun := fun b => (qmul b).comp ψ
      map_add' := fun b₁ b₂ => LinearMap.ext fun x => by
        obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective J (ψ x)
        simp only [LinearMap.comp_apply, LinearMap.add_apply, ← hq, hqmul_mk, add_mul,
          Submodule.Quotient.mk_add]
      map_smul' := fun r b => LinearMap.ext fun x => by
        obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective J (ψ x)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, ← hq, hqmul_mk,
          smul_mul_assoc, Submodule.Quotient.mk_smul] }
  have h1eval : TensorProduct.lift bil ((1 : B) ⊗ₜ[T] ⟨m, Submodule.mem_span_singleton_self m⟩) =
      Submodule.Quotient.mk (1 : B) := by
    rw [TensorProduct.lift.tmul]
    change qmul 1 (ψ ⟨m, Submodule.mem_span_singleton_self m⟩) = Submodule.Quotient.mk (1 : B)
    have hψm : ψ ⟨m, Submodule.mem_span_singleton_self m⟩ = Submodule.Quotient.mk (1 : B) := by
      change Classical.choose (hwd ⟨m, Submodule.mem_span_singleton_self m⟩) = _
      rw [← Classical.choose_spec (hwd ⟨m, Submodule.mem_span_singleton_self m⟩) 1 (one_smul T m),
        map_one]
    rw [hψm, hqmul_mk, one_mul]
  rw [hS0, map_zero] at h1eval
  have h1mem : (1 : B) ∈ I • (⊤ : Submodule T B) :=
    (Submodule.Quotient.mk_eq_zero _).mp h1eval.symm
  exact hBne (eq_top_iff.mpr fun b _ => by
    have hb : b = b * 1 := (mul_one b).symm
    rw [hb]
    refine Submodule.smul_induction_on h1mem (fun r hr z _ => ?_) (fun u v hu hv => ?_)
    · rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    · rw [mul_add]; exact Submodule.add_mem _ hu hv)

/-- Amitsur separation for a finite jointly faithfully flat family of `T`-algebras. -/
lemma amitsur_sep {T : Type} [CommRing T] {k : ℕ} (A : Fin k → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra T (A i)]
    [Module.FaithfullyFlat T (∀ i : Fin k, A i)]
    {t₁ t₂ : T} (h : ∀ i, algebraMap T (A i) t₁ = algebraMap T (A i) t₂) :
    t₁ = t₂ :=
  by
  apply sub_eq_zero.mp
  refine zero_of_one_tmul_eq_zero (T := T) (B := ∀ i : Fin k, A i) (M := T) ?_
  have h0 : (t₁ - t₂) • (1 : ∀ i : Fin k, A i) = 0 := funext fun i => by
    simp only [Pi.smul_apply, Pi.one_apply, Pi.zero_apply, Algebra.smul_def, mul_one,
      map_sub, h i, sub_self]
  have h1 : (t₁ - t₂) • (1 : T) = t₁ - t₂ := mul_one (t₁ - t₂)
  rw [← h1, ← TensorProduct.smul_tmul (R := T) (R' := T) (t₁ - t₂)
    (1 : ∀ i : Fin k, A i) (1 : T), h0, TensorProduct.zero_tmul]

/-- Amitsur gluing for a finite jointly faithfully flat family of `T`-algebras. -/
lemma amitsur_glue {T : Type} [CommRing T] {k : ℕ} (A : Fin k → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra T (A i)]
    [Module.FaithfullyFlat T (∀ i : Fin k, A i)]
    (b : ∀ i : Fin k, A i)
    (h : ∀ i j : Fin k, (b i) ⊗ₜ[T] (1 : A j) = (1 : A i) ⊗ₜ[T] (b j)) :
    ∃ t : T, ∀ i : Fin k, algebraMap T (A i) t = b i := by
  let B := ∀ i : Fin k, A i
  let inc : ∀ i : Fin k, A i →ₗ[T] B := fun i =>
    { toFun := fun a l => if hl : l = i then hl ▸ a else 0
      map_add' := fun a₁ a₂ => funext fun l => by
        change (if hl : l = i then hl ▸ (a₁ + a₂) else 0) =
          (if hl : l = i then hl ▸ a₁ else 0) + (if hl : l = i then hl ▸ a₂ else 0)
        by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
      map_smul' := fun t a => funext fun l => by
        change (if hl : l = i then hl ▸ (t • a) else 0) =
          t • (if hl : l = i then hl ▸ a else 0)
        by_cases hl : l = i
        · subst hl; simp
        · simp [hl] }
  have hsingle : ∀ x : B, x = ∑ i : Fin k, inc i (x i) := fun x => by
    ext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · change x l = (if hl : l = l then hl ▸ x l else 0); simp
    · intro i _ hne; have hli : l ≠ i := Ne.symm hne
      change (if hl : l = i then hl ▸ x i else 0) = 0; simp [hli]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hBB : b ⊗ₜ[T] (1 : B) = (1 : B) ⊗ₜ[T] b := by
    have hb : b = ∑ i : Fin k, inc i (b i) := hsingle b
    have h1 : (1 : B) = ∑ j : Fin k, inc j (1 : A j) := hsingle 1
    calc b ⊗ₜ[T] (1 : B)
        = (∑ i : Fin k, inc i (b i)) ⊗ₜ[T] (∑ j : Fin k, inc j (1 : A j)) := by
            rw [← hb, ← h1]
      _ = ∑ i : Fin k, ∑ j : Fin k,
            TensorProduct.map (inc i) (inc j) ((b i) ⊗ₜ[T] (1 : A j)) := by
            simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.map_tmul]
            exact Finset.sum_comm
      _ = ∑ i : Fin k, ∑ j : Fin k,
            TensorProduct.map (inc i) (inc j) ((1 : A i) ⊗ₜ[T] (b j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h i j]
      _ = (∑ i : Fin k, inc i (1 : A i)) ⊗ₜ[T] (∑ j : Fin k, inc j (b j)) := by
            simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.map_tmul]
            exact Finset.sum_comm
      _ = (1 : B) ⊗ₜ[T] b := by rw [← h1, ← hb]
  let rangeSub : Submodule T B := LinearMap.range (Algebra.linearMap T B)
  let π : B →ₗ[T] B ⧸ rangeSub := Submodule.mkQ rangeSub
  have hπ1 : π 1 = 0 := (Submodule.Quotient.mk_eq_zero rangeSub).mpr ⟨1, map_one (algebraMap T B)⟩
  have hzero : (1 : B) ⊗ₜ[T] π b = (0 : TensorProduct T B (B ⧸ rangeSub)) := by
    calc (1 : B) ⊗ₜ[T] π b
        = LinearMap.lTensor B π ((1 : B) ⊗ₜ[T] b) := rfl
      _ = LinearMap.lTensor B π (b ⊗ₜ[T] (1 : B)) := by rw [← hBB]
      _ = b ⊗ₜ[T] π 1 := rfl
      _ = 0 := by rw [hπ1, TensorProduct.tmul_zero]
  have hπb : π b = 0 := zero_of_one_tmul_eq_zero hzero
  obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero rangeSub).mp hπb
  exact ⟨t, fun i => congrFun ht i⟩

/-! ### Part 1B: Basic group lemmas and unipotent semidirect products `G ⋉_τ 𝔾_a^M` -/

lemma group_mul_inv_cancel (G : AffineAlgGroup) (R : Type) [CommRing R] [Algebra ℂ R]
    (g : G.O →ₐ[ℂ] R) : G.mul R g (G.inv R g) = G.one R := by
  calc G.mul R g (G.inv R g)
      = G.mul R (G.one R) (G.mul R g (G.inv R g)) := (G.one_mul R _).symm
    _ = G.mul R (G.mul R (G.inv R (G.inv R g)) (G.inv R g)) (G.mul R g (G.inv R g)) := by
          rw [G.inv_mul_cancel R (G.inv R g)]
    _ = G.mul R (G.inv R (G.inv R g))
          (G.mul R (G.mul R (G.inv R g) g) (G.inv R g)) := by
          rw [G.mul_assoc, G.mul_assoc]
    _ = G.one R := by
          rw [G.inv_mul_cancel R g, G.one_mul, G.inv_mul_cancel]

lemma group_inv_one (G : AffineAlgGroup) (R : Type) [CommRing R] [Algebra ℂ R] :
    G.inv R (G.one R) = G.one R := by
  rw [← G.mul_one R (G.inv R (G.one R)), G.inv_mul_cancel]

lemma group_inv_mul (G : AffineAlgGroup) (R : Type) [CommRing R] [Algebra ℂ R]
    (g h : G.O →ₐ[ℂ] R) :
    G.inv R (G.mul R g h) = G.mul R (G.inv R h) (G.inv R g) := by
  calc G.inv R (G.mul R g h)
      = G.mul R (G.inv R (G.mul R g h)) (G.one R) := (G.mul_one R _).symm
    _ = G.mul R (G.inv R (G.mul R g h))
          (G.mul R (G.mul R g h) (G.mul R (G.inv R h) (G.inv R g))) := by
          have hmid : G.mul R (G.mul R g h) (G.mul R (G.inv R h) (G.inv R g)) = G.one R := by
            rw [G.mul_assoc, ← G.mul_assoc R h (G.inv R h), group_mul_inv_cancel,
              G.one_mul, group_mul_inv_cancel]
          rw [hmid]
    _ = G.mul R (G.inv R h) (G.inv R g) := by
          rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]

/-- The antipode `S : G.O →ₐ[ℂ] G.O` representing inversion on `G`. -/
def antipode (G : AffineAlgGroup) : G.O →ₐ[ℂ] G.O :=
  G.inv G.O (AlgHom.id ℂ G.O)

lemma inv_eq_comp_antipode (G : AffineAlgGroup) {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.O →ₐ[ℂ] R) : G.inv R g = g.comp (antipode G) :=
  (G.map_inv g (AlgHom.id ℂ G.O)).symm

lemma evalCoact_map {A R S : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] {n : ℕ}
    (coact : Fin n → MvPolynomial (Fin n) A) (φ : R →ₐ[ℂ] S)
    (g : A →ₐ[ℂ] R) (x : Fin n → R) :
    evalCoact coact (φ.comp g) (fun i => φ (x i)) = fun i => φ (evalCoact coact g x i) := by
  funext i
  simp only [evalCoact]
  induction coact i using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X, map_mul, hp]

/-- Matrix-vector product `(A, e) ↦ A e`. -/
def matVec {R : Type} [CommRing R] {M : ℕ} (A : Matrix (Fin M) (Fin M) R) (e : Fin M → R) :
    Fin M → R :=
  fun i => ∑ j : Fin M, A i j * e j

lemma matVec_one {R : Type} [CommRing R] {M : ℕ} (e : Fin M → R) :
    matVec (1 : Matrix (Fin M) (Fin M) R) e = e := by
  funext i
  simp [matVec, Matrix.one_apply]

lemma matVec_mul {R : Type} [CommRing R] {M : ℕ} (A B : Matrix (Fin M) (Fin M) R)
    (e : Fin M → R) : matVec (A * B) e = matVec A (matVec B e) := by
  funext i
  simp only [matVec, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma matVec_zero {R : Type} [CommRing R] {M : ℕ} (A : Matrix (Fin M) (Fin M) R) :
    matVec A (0 : Fin M → R) = 0 := by
  funext i; simp [matVec]

lemma matVec_add {R : Type} [CommRing R] {M : ℕ} (A : Matrix (Fin M) (Fin M) R)
    (e₁ e₂ : Fin M → R) : matVec A (e₁ + e₂) = matVec A e₁ + matVec A e₂ := by
  funext i; simp [matVec, mul_add, Finset.sum_add_distrib]

lemma matVec_neg {R : Type} [CommRing R] {M : ℕ} (A : Matrix (Fin M) (Fin M) R)
    (e : Fin M → R) : matVec A (-e) = -matVec A e := by
  funext i; simp [matVec]

lemma map_matVec_eval {A R S : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] {M : ℕ}
    (φ : R →ₐ[ℂ] S) (g : A →ₐ[ℂ] R) (τ : Matrix (Fin M) (Fin M) A) (e : Fin M → R) :
    (fun i => φ (matVec (evalMatrix g τ) e i)) =
      matVec (evalMatrix (φ.comp g) τ) (fun i => φ (e i)) := by
  funext i
  simp [matVec, evalMatrix, map_sum, map_mul]

/-- Construct an `R`-point `(g, e)` of `G × 𝔾_a^M` (`O = MvPolynomial (Fin M) G.O`). -/
noncomputable def sdMk {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    {M : ℕ} (g : A →ₐ[ℂ] R) (e : Fin M → R) : MvPolynomial (Fin M) A →ₐ[ℂ] R where
  toRingHom := MvPolynomial.eval₂Hom g.toRingHom e
  commutes' c := by
    change MvPolynomial.eval₂ g.toRingHom e (MvPolynomial.C (algebraMap ℂ A c)) = algebraMap ℂ R c
    rw [MvPolynomial.eval₂_C]
    exact g.commutes c

/-- Extract the `G`-component of an `R`-point of `G × 𝔾_a^M`. -/
noncomputable def sdBase {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    {M : ℕ} (f : MvPolynomial (Fin M) A →ₐ[ℂ] R) : A →ₐ[ℂ] R :=
  f.comp (IsScalarTower.toAlgHom ℂ A (MvPolynomial (Fin M) A))

/-- Extract the `𝔾_a^M`-component of an `R`-point of `G × 𝔾_a^M`. -/
noncomputable def sdVec {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    {M : ℕ} (f : MvPolynomial (Fin M) A →ₐ[ℂ] R) : Fin M → R :=
  fun l => f (MvPolynomial.X l)

lemma sdBase_mk {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    {M : ℕ} (g : A →ₐ[ℂ] R) (e : Fin M → R) : sdBase (sdMk g e) = g := by
  ext a
  change MvPolynomial.eval₂ g.toRingHom e (MvPolynomial.C a) = g a
  exact MvPolynomial.eval₂_C g.toRingHom e a

lemma sdVec_mk {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    {M : ℕ} (g : A →ₐ[ℂ] R) (e : Fin M → R) : sdVec (sdMk g e) = e := by
  funext l
  change MvPolynomial.eval₂ g.toRingHom e (MvPolynomial.X l) = e l
  exact MvPolynomial.eval₂_X g.toRingHom e l

lemma sd_ext {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    {M : ℕ} {f₁ f₂ : MvPolynomial (Fin M) A →ₐ[ℂ] R}
    (hb : sdBase f₁ = sdBase f₂) (hv : sdVec f₁ = sdVec f₂) : f₁ = f₂ := by
  apply AlgHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact AlgHom.congr_fun hb a
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p l hp =>
    have hl : f₁ (MvPolynomial.X l) = f₂ (MvPolynomial.X l) := congrFun hv l
    rw [map_mul, map_mul, hp, hl]

lemma sdMk_base_vec {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    {M : ℕ} (f : MvPolynomial (Fin M) A →ₐ[ℂ] R) : sdMk (sdBase f) (sdVec f) = f :=
  sd_ext (sdBase_mk _ _) (sdVec_mk _ _)

lemma comp_sdMk {A R S : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] {M : ℕ}
    (φ : R →ₐ[ℂ] S) (g : A →ₐ[ℂ] R) (e : Fin M → R) :
    φ.comp (sdMk g e) = sdMk (φ.comp g) (fun l => φ (e l)) :=
  sd_ext (by rw [sdBase_mk]; ext a; exact congrArg φ (AlgHom.congr_fun (sdBase_mk g e) a))
    (by rw [sdVec_mk]; funext l; exact congrArg φ (congrFun (sdVec_mk g e) l))

/-- A linear representation `τ : G → GL_M` of an affine algebraic group `G`. -/
structure LinearRep (G : AffineAlgGroup) (M : ℕ) where
  mat : Matrix (Fin M) (Fin M) G.O
  map_one : ∀ (R : Type) [CommRing R] [Algebra ℂ R], evalMatrix (G.one R) mat = 1
  map_mul : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R),
    evalMatrix (G.mul R g h) mat = evalMatrix g mat * evalMatrix h mat

/-- The split semidirect product affine algebraic group `G ⋉_τ 𝔾_a^M`, with group law
`(g₁, e₁) * (g₂, e₂) = (g₁ * g₂, e₁ + τ(g₁) e₂)`. -/
noncomputable def semidirectGroup {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M) :
    AffineAlgGroup where
  O := MvPolynomial (Fin M) G.O
  finiteType := Algebra.FiniteType.trans (S := G.O) inferInstance inferInstance
  one R _ _ := sdMk (G.one R) 0
  mul R _ _ f₁ f₂ :=
    sdMk (G.mul R (sdBase f₁) (sdBase f₂))
      (sdVec f₁ + matVec (evalMatrix (sdBase f₁) τ.mat) (sdVec f₂))
  inv R _ _ f :=
    sdMk (G.inv R (sdBase f)) (-matVec (evalMatrix (G.inv R (sdBase f)) τ.mat) (sdVec f))
  one_mul R _ _ f := by
    apply sd_ext
    · simp [sdBase_mk, G.one_mul]
    · simp [sdVec_mk, sdBase_mk, τ.map_one R, matVec_one]
  mul_one R _ _ f := by
    apply sd_ext
    · simp [sdBase_mk, G.mul_one]
    · simp [sdVec_mk, matVec_zero]
  mul_assoc R _ _ f₁ f₂ f₃ := by
    apply sd_ext
    · simp [sdBase_mk, G.mul_assoc]
    · simp only [sdVec_mk, sdBase_mk, τ.map_mul R, matVec_mul, matVec_add, add_assoc]
  inv_mul_cancel R _ _ f := by
    apply sd_ext
    · simp [sdBase_mk, G.inv_mul_cancel]
    · simp [sdVec_mk, sdBase_mk]
  map_one φ := by
    rw [comp_sdMk, G.map_one φ]
    congr 1; funext l; exact map_zero φ
  map_mul φ f₁ f₂ := by
    rw [comp_sdMk, G.map_mul]
    apply sd_ext
    · simp [sdBase_mk]; rfl
    · simp only [sdVec_mk]
      funext l
      simp only [Pi.add_apply, map_add]
      congr 1
      exact congrFun (map_matVec_eval φ (sdBase f₁) τ.mat (sdVec f₂)) l
  map_inv φ f := by
    rw [comp_sdMk, G.map_inv]
    apply sd_ext
    · simp [sdBase_mk]; rfl
    · simp only [sdVec_mk]
      funext l
      simp only [Pi.neg_apply, map_neg]
      congr 1
      exact (congrFun (map_matVec_eval φ (G.inv _ (sdBase f)) τ.mat (sdVec f)) l).trans
        (by rw [G.map_inv]; rfl)

lemma sd_mul_mk {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R : Type} [CommRing R] [Algebra ℂ R] (g₁ g₂ : G.O →ₐ[ℂ] R) (e₁ e₂ : Fin M → R) :
    (semidirectGroup τ).mul R (sdMk g₁ e₁) (sdMk g₂ e₂) =
      sdMk (G.mul R g₁ g₂) (e₁ + matVec (evalMatrix g₁ τ.mat) e₂) := by
  change sdMk _ _ = _
  simp only [sdBase_mk, sdVec_mk]

/-- Block upper-unipotent `(N + M + 1) × (N + M + 1)` matrix `diag(ρ, [τ, X; 0, 1])`. -/
noncomputable def sdBlockMat {A : Type} [CommRing A] {N M : ℕ}
    (ρ : Matrix (Fin N) (Fin N) A) (τ : Matrix (Fin M) (Fin M) A) :
    Matrix (Fin (N + M + 1)) (Fin (N + M + 1)) (MvPolynomial (Fin M) A) := fun i j =>
  if hi : i.1 < N then
    if hj : j.1 < N then MvPolynomial.C (ρ ⟨i.1, hi⟩ ⟨j.1, hj⟩) else 0
  else if hi2 : i.1 < N + M then
    if j.1 < N then 0
    else if hj2 : j.1 < N + M then
      MvPolynomial.C (τ ⟨i.1 - N, by omega⟩ ⟨j.1 - N, by omega⟩)
    else MvPolynomial.X ⟨i.1 - N, by omega⟩
  else
    if j.1 < N + M then 0 else 1

lemma sdBlockMat_b11 {A : Type} [CommRing A] {N M : ℕ}
    (ρ : Matrix (Fin N) (Fin N) A) (τ : Matrix (Fin M) (Fin M) A)
    {i j : Fin (N + M + 1)} (hi : i.1 < N) (hj : j.1 < N) :
    sdBlockMat ρ τ i j = MvPolynomial.C (ρ ⟨i.1, hi⟩ ⟨j.1, hj⟩) := by
  simp only [sdBlockMat, dif_pos hi, dif_pos hj]

lemma sdBlockMat_b10 {A : Type} [CommRing A] {N M : ℕ}
    (ρ : Matrix (Fin N) (Fin N) A) (τ : Matrix (Fin M) (Fin M) A)
    {i j : Fin (N + M + 1)} (hi : i.1 < N) (hj : ¬ j.1 < N) :
    sdBlockMat ρ τ i j = 0 := by
  simp only [sdBlockMat, dif_pos hi, dif_neg hj]

lemma sdBlockMat_b21 {A : Type} [CommRing A] {N M : ℕ}
    (ρ : Matrix (Fin N) (Fin N) A) (τ : Matrix (Fin M) (Fin M) A)
    {i j : Fin (N + M + 1)} (hi1 : ¬ i.1 < N) (hi2 : i.1 < N + M) (hj1 : j.1 < N) :
    sdBlockMat ρ τ i j = 0 := by
  simp only [sdBlockMat, dif_neg hi1, dif_pos hi2, if_pos hj1]

lemma sdBlockMat_b22 {A : Type} [CommRing A] {N M : ℕ}
    (ρ : Matrix (Fin N) (Fin N) A) (τ : Matrix (Fin M) (Fin M) A)
    {i j : Fin (N + M + 1)} (hi1 : ¬ i.1 < N) (hi2 : i.1 < N + M)
    (hj1 : ¬ j.1 < N) (hj2 : j.1 < N + M) :
    sdBlockMat ρ τ i j =
      MvPolynomial.C (τ ⟨i.1 - N, by omega⟩ ⟨j.1 - N, by omega⟩) := by
  simp only [sdBlockMat, dif_neg hi1, dif_pos hi2, if_neg hj1, dif_pos hj2]

lemma sdBlockMat_b23 {A : Type} [CommRing A] {N M : ℕ}
    (ρ : Matrix (Fin N) (Fin N) A) (τ : Matrix (Fin M) (Fin M) A)
    {i j : Fin (N + M + 1)} (hi1 : ¬ i.1 < N) (hi2 : i.1 < N + M)
    (hj1 : ¬ j.1 < N) (hj2 : ¬ j.1 < N + M) :
    sdBlockMat ρ τ i j = MvPolynomial.X ⟨i.1 - N, by omega⟩ := by
  simp only [sdBlockMat, dif_neg hi1, dif_pos hi2, if_neg hj1, dif_neg hj2]

lemma sdBlockMat_b30 {A : Type} [CommRing A] {N M : ℕ}
    (ρ : Matrix (Fin N) (Fin N) A) (τ : Matrix (Fin M) (Fin M) A)
    {i j : Fin (N + M + 1)} (hi1 : ¬ i.1 < N) (hi2 : ¬ i.1 < N + M) (hj2 : j.1 < N + M) :
    sdBlockMat ρ τ i j = 0 := by
  simp only [sdBlockMat, dif_neg hi1, dif_neg hi2, if_pos hj2]

lemma sdBlockMat_b33 {A : Type} [CommRing A] {N M : ℕ}
    (ρ : Matrix (Fin N) (Fin N) A) (τ : Matrix (Fin M) (Fin M) A)
    {i j : Fin (N + M + 1)} (hi1 : ¬ i.1 < N) (hi2 : ¬ i.1 < N + M) (hj2 : ¬ j.1 < N + M) :
    sdBlockMat ρ τ i j = 1 := by
  simp only [sdBlockMat, dif_neg hi1, dif_neg hi2, if_neg hj2]

/-- If `G` is unipotent and `τ : G → U_M` is upper-triangular unipotent, then `G ⋉_τ 𝔾_a^M` is
unipotent via the `(N + M + 1) × (N + M + 1)` upper-unipotent block matrix `sdBlockMat ρ τ`. -/
lemma isUnipotent_semidirectGroup {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    (hG : IsUnipotent G) (hτ : IsUpperUnipotent τ.mat) :
    IsUnipotent (semidirectGroup τ) := by
  obtain ⟨N, ρ, hρ_uni, hρ_hom, hρ_gen⟩ := hG
  refine ⟨N + M + 1, sdBlockMat ρ τ.mat, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    by_cases h1 : i.1 < N
    · rw [sdBlockMat_b11 ρ τ.mat h1 h1, hρ_uni.1]; exact MvPolynomial.C_1
    · by_cases h2 : i.1 < N + M
      · rw [sdBlockMat_b22 ρ τ.mat h1 h2 h1 h2, hτ.1]; exact MvPolynomial.C_1
      · exact sdBlockMat_b33 ρ τ.mat h1 h2 h2
  · intro i j hji
    have hlt : j.1 < i.1 := hji
    by_cases hi1 : i.1 < N
    · have hj1 : j.1 < N := by omega
      rw [sdBlockMat_b11 ρ τ.mat hi1 hj1, hρ_uni.2 ⟨i.1, hi1⟩ ⟨j.1, hj1⟩ hlt]
      exact MvPolynomial.C_0
    · by_cases hi2 : i.1 < N + M
      · by_cases hj1 : j.1 < N
        · exact sdBlockMat_b21 ρ τ.mat hi1 hi2 hj1
        · have hj2 : j.1 < N + M := by omega
          rw [sdBlockMat_b22 ρ τ.mat hi1 hi2 hj1 hj2,
            hτ.2 _ _ (Fin.mk_lt_mk.mpr (by omega))]
          exact MvPolynomial.C_0
      · exact sdBlockMat_b30 ρ τ.mat hi1 hi2 (by omega)
  · intro R _ _
    have eval0 : ∀ (f : (semidirectGroup τ).O →ₐ[ℂ] R),
        f (0 : MvPolynomial (Fin M) G.O) = 0 := fun f => map_zero f
    have eval1 : ∀ (f : (semidirectGroup τ).O →ₐ[ℂ] R),
        f (1 : MvPolynomial (Fin M) G.O) = 1 := fun f => map_one f
    have evalC : ∀ (f : (semidirectGroup τ).O →ₐ[ℂ] R) (a : G.O),
        f (MvPolynomial.C a) = sdBase f a := fun _ _ => rfl
    have evalX : ∀ (f : (semidirectGroup τ).O →ₐ[ℂ] R) (l : Fin M),
        f (MvPolynomial.X l) = sdVec f l := fun _ _ => rfl
    have h1b : sdBase ((semidirectGroup τ).one R) = G.one R := sdBase_mk _ _
    have h1v : sdVec ((semidirectGroup τ).one R) = 0 := sdVec_mk _ _
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [evalMatrix, Matrix.one_apply]
      by_cases hi1 : i.1 < N
      · by_cases hj1 : j.1 < N
        · rw [sdBlockMat_b11 ρ τ.mat hi1 hj1, evalC, h1b]
          have h1 := congrFun (congrFun (hρ_hom R).1 ⟨i.1, hi1⟩) ⟨j.1, hj1⟩
          simp only [evalMatrix, Matrix.one_apply, Fin.ext_iff] at h1 ⊢
          exact h1
        · have hne : i ≠ j := fun he => hj1 (he ▸ hi1)
          rw [sdBlockMat_b10 ρ τ.mat hi1 hj1, eval0, if_neg hne]
      · by_cases hi2 : i.1 < N + M
        · by_cases hj1 : j.1 < N
          · have hne : i ≠ j := fun he => hi1 (he.symm ▸ hj1)
            rw [sdBlockMat_b21 ρ τ.mat hi1 hi2 hj1, eval0, if_neg hne]
          · by_cases hj2 : j.1 < N + M
            · rw [sdBlockMat_b22 ρ τ.mat hi1 hi2 hj1 hj2, evalC, h1b]
              have h1 := congrFun (congrFun (τ.map_one R) ⟨i.1 - N, by omega⟩)
                ⟨j.1 - N, by omega⟩
              simp only [evalMatrix, Matrix.one_apply, Fin.ext_iff] at h1
              have hiff : i.1 - N = j.1 - N ↔ i = j := by rw [Fin.ext_iff]; omega
              rw [h1]
              by_cases hij : i = j
              · rw [if_pos hij, if_pos (hiff.mpr hij)]
              · rw [if_neg hij, if_neg (mt hiff.mp hij)]
            · have hne : i ≠ j := fun he => hj2 (he ▸ hi2)
              rw [sdBlockMat_b23 ρ τ.mat hi1 hi2 hj1 hj2, evalX, h1v, Pi.zero_apply, if_neg hne]
        · by_cases hj2 : j.1 < N + M
          · have hne : i ≠ j := fun he => hi2 (he.symm ▸ hj2)
            rw [sdBlockMat_b30 ρ τ.mat hi1 hi2 hj2, eval0, if_neg hne]
          · have heq : i = j := Fin.ext (by omega)
            rw [sdBlockMat_b33 ρ τ.mat hi1 hi2 hj2, eval1, if_pos heq]
    · intro f₁ f₂
      have sum3 : ∀ F : Fin (N + M + 1) → R,
          (∑ k : Fin (N + M + 1), F k) =
            (∑ k : Fin N, F ⟨k.1, by omega⟩) +
            (∑ k : Fin M, F ⟨N + k.1, by omega⟩) +
            F ⟨N + M, by omega⟩ := fun F => by
        rw [Fin.sum_univ_castSucc]
        refine congrArg (· + F ⟨N + M, by omega⟩) ?_
        exact Fin.sum_univ_add (fun k : Fin (N + M) => F ⟨k.1, by omega⟩)
      have hbase : sdBase ((semidirectGroup τ).mul R f₁ f₂) =
          G.mul R (sdBase f₁) (sdBase f₂) := sdBase_mk _ _
      have hvec : sdVec ((semidirectGroup τ).mul R f₁ f₂) =
          sdVec f₁ + matVec (evalMatrix (sdBase f₁) τ.mat) (sdVec f₂) := sdVec_mk _ _
      have hsub_add : ∀ k : Fin M, (⟨N + k.1 - N, by omega⟩ : Fin M) = k :=
        fun k => Fin.ext (by dsimp; omega)
      have hm1 : ¬ N + M < N := by omega
      have hm2 : ¬ N + M < N + M := by omega
      ext i j
      simp only [evalMatrix, Matrix.mul_apply]
      rw [sum3]
      by_cases hi1 : i.1 < N
      · have hs2 : (∑ k : Fin M, f₁ (sdBlockMat ρ τ.mat i ⟨N + k.1, by omega⟩) *
            f₂ (sdBlockMat ρ τ.mat ⟨N + k.1, by omega⟩ j)) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rw [sdBlockMat_b10 ρ τ.mat hi1 (by dsimp; omega), eval0, zero_mul]
        have hs3 : f₁ (sdBlockMat ρ τ.mat i ⟨N + M, by omega⟩) *
            f₂ (sdBlockMat ρ τ.mat ⟨N + M, by omega⟩ j) = 0 := by
          rw [sdBlockMat_b10 ρ τ.mat hi1 hm1, eval0, zero_mul]
        rw [hs2, add_zero, hs3, add_zero]
        by_cases hj1 : j.1 < N
        · rw [sdBlockMat_b11 ρ τ.mat hi1 hj1, evalC, hbase]
          have hm := congrFun (congrFun ((hρ_hom R).2 (sdBase f₁) (sdBase f₂))
            ⟨i.1, hi1⟩) ⟨j.1, hj1⟩
          simp only [evalMatrix, Matrix.mul_apply] at hm
          rw [hm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sdBlockMat_b11 ρ τ.mat hi1 k.2, sdBlockMat_b11 ρ τ.mat k.2 hj1, evalC, evalC]
        · rw [sdBlockMat_b10 ρ τ.mat hi1 hj1, eval0]
          exact (Finset.sum_eq_zero fun k _ => by
            rw [sdBlockMat_b10 ρ τ.mat k.2 hj1, eval0, mul_zero]).symm
      · by_cases hi2 : i.1 < N + M
        · have hs1 : (∑ k : Fin N, f₁ (sdBlockMat ρ τ.mat i ⟨k.1, by omega⟩) *
              f₂ (sdBlockMat ρ τ.mat ⟨k.1, by omega⟩ j)) = 0 :=
            Finset.sum_eq_zero fun k _ => by
              rw [sdBlockMat_b21 ρ τ.mat hi1 hi2 k.2, eval0, zero_mul]
          rw [hs1, zero_add]
          by_cases hj1 : j.1 < N
          · rw [sdBlockMat_b21 ρ τ.mat hi1 hi2 hj1, eval0]
            have hs2 : (∑ k : Fin M, f₁ (sdBlockMat ρ τ.mat i ⟨N + k.1, by omega⟩) *
                f₂ (sdBlockMat ρ τ.mat ⟨N + k.1, by omega⟩ j)) = 0 :=
              Finset.sum_eq_zero fun k _ => by
                rw [sdBlockMat_b21 ρ τ.mat (by dsimp; omega) (by dsimp; omega) hj1,
                  eval0, mul_zero]
            have hs3 : f₁ (sdBlockMat ρ τ.mat i ⟨N + M, by omega⟩) *
                f₂ (sdBlockMat ρ τ.mat ⟨N + M, by omega⟩ j) = 0 := by
              have h30 : sdBlockMat ρ τ.mat ⟨N + M, by omega⟩ j = 0 :=
                sdBlockMat_b30 ρ τ.mat hm1 hm2 (by omega)
              rw [h30, eval0, mul_zero]
            rw [hs2, hs3, add_zero]
          · by_cases hj2 : j.1 < N + M
            · have hs3 : f₁ (sdBlockMat ρ τ.mat i ⟨N + M, by omega⟩) *
                  f₂ (sdBlockMat ρ τ.mat ⟨N + M, by omega⟩ j) = 0 := by
                rw [sdBlockMat_b30 ρ τ.mat hm1 hm2 hj2, eval0, mul_zero]
              rw [hs3, add_zero, sdBlockMat_b22 ρ τ.mat hi1 hi2 hj1 hj2, evalC, hbase]
              have hm := congrFun (congrFun (τ.map_mul R (sdBase f₁) (sdBase f₂))
                ⟨i.1 - N, by omega⟩) ⟨j.1 - N, by omega⟩
              simp only [evalMatrix, Matrix.mul_apply] at hm
              rw [hm]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk1 : ¬ (⟨N + k.1, by omega⟩ : Fin (N + M + 1)).1 < N := by dsimp; omega
              have hk2 : (⟨N + k.1, by omega⟩ : Fin (N + M + 1)).1 < N + M := by dsimp; omega
              rw [sdBlockMat_b22 ρ τ.mat hi1 hi2 hk1 hk2,
                sdBlockMat_b22 ρ τ.mat hk1 hk2 hj1 hj2, evalC, evalC, hsub_add k]
            · rw [sdBlockMat_b23 ρ τ.mat hi1 hi2 hj1 hj2, evalX, hvec, Pi.add_apply,
                sdBlockMat_b23 ρ τ.mat hi1 hi2 hm1 hm2,
                sdBlockMat_b33 ρ τ.mat hm1 hm2 hj2, eval1, mul_one, evalX, add_comm]
              refine congrArg (· + sdVec f₁ ⟨i.1 - N, by omega⟩) ?_
              simp only [matVec, evalMatrix]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk1 : ¬ (⟨N + k.1, by omega⟩ : Fin (N + M + 1)).1 < N := by dsimp; omega
              have hk2 : (⟨N + k.1, by omega⟩ : Fin (N + M + 1)).1 < N + M := by dsimp; omega
              rw [sdBlockMat_b22 ρ τ.mat hi1 hi2 hk1 hk2,
                sdBlockMat_b23 ρ τ.mat hk1 hk2 hj1 hj2, evalC, evalX, hsub_add k]
        · have hs1 : (∑ k : Fin N, f₁ (sdBlockMat ρ τ.mat i ⟨k.1, by omega⟩) *
              f₂ (sdBlockMat ρ τ.mat ⟨k.1, by omega⟩ j)) = 0 :=
            Finset.sum_eq_zero fun k _ => by
              rw [sdBlockMat_b30 ρ τ.mat hi1 hi2 (by dsimp; omega), eval0, zero_mul]
          have hs2 : (∑ k : Fin M, f₁ (sdBlockMat ρ τ.mat i ⟨N + k.1, by omega⟩) *
              f₂ (sdBlockMat ρ τ.mat ⟨N + k.1, by omega⟩ j)) = 0 :=
            Finset.sum_eq_zero fun k _ => by
              rw [sdBlockMat_b30 ρ τ.mat hi1 hi2 (by dsimp; omega), eval0, zero_mul]
          have h33a : sdBlockMat ρ τ.mat i ⟨N + M, by omega⟩ = 1 :=
            sdBlockMat_b33 ρ τ.mat hi1 hi2 (by dsimp; omega)
          rw [hs1, hs2, add_zero, zero_add, h33a, eval1, one_mul]
          by_cases hj2 : j.1 < N + M
          · have h30b : sdBlockMat ρ τ.mat ⟨N + M, by omega⟩ j = 0 :=
              sdBlockMat_b30 ρ τ.mat hm1 hm2 hj2
            rw [sdBlockMat_b30 ρ τ.mat hi1 hi2 hj2, h30b, eval0, eval0]
          · have h33b : sdBlockMat ρ τ.mat ⟨N + M, by omega⟩ j = 1 :=
              sdBlockMat_b33 ρ τ.mat hm1 hm2 hj2
            rw [sdBlockMat_b33 ρ τ.mat hi1 hi2 hj2, h33b, eval1, eval1]
  · let S := Algebra.adjoin ℂ
      {x : (semidirectGroup τ).O | ∃ i j : Fin (N + M + 1), sdBlockMat ρ τ.mat i j = x}
    have hC : ∀ a : G.O, (MvPolynomial.C a : MvPolynomial (Fin M) G.O) ∈ S := fun a => by
      have ha : a ∈ Algebra.adjoin ℂ {x : G.O | ∃ i j : Fin N, ρ i j = x} :=
        hρ_gen ▸ Algebra.mem_top
      let cAlg0 : G.O →ₐ[ℂ] (semidirectGroup τ).O :=
        IsScalarTower.toAlgHom ℂ G.O (MvPolynomial (Fin M) G.O)
      let S₀ : Subalgebra ℂ G.O :=
        { carrier := {x : G.O | cAlg0 x ∈ S}
          mul_mem' := fun {x y} hx hy => by
            change cAlg0 (x * y) ∈ S; rw [map_mul]; exact S.mul_mem hx hy
          one_mem' := by change cAlg0 1 ∈ S; rw [map_one]; exact S.one_mem
          add_mem' := fun {x y} hx hy => by
            change cAlg0 (x + y) ∈ S; rw [map_add]; exact S.add_mem hx hy
          zero_mem' := by change cAlg0 0 ∈ S; rw [map_zero]; exact S.zero_mem
          algebraMap_mem' := fun c => by
            change cAlg0 (algebraMap ℂ G.O c) ∈ S
            rw [cAlg0.commutes]; exact S.algebraMap_mem c }
      have hle : Algebra.adjoin ℂ {x : G.O | ∃ i j : Fin N, ρ i j = x} ≤ S₀ :=
        Algebra.adjoin_le fun _ ⟨i, j, hij⟩ => hij ▸ Algebra.subset_adjoin
          ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, sdBlockMat_b11 ρ τ.mat i.2 j.2⟩
      exact hle ha
    have hX : ∀ l : Fin M, (MvPolynomial.X l : MvPolynomial (Fin M) G.O) ∈ S := fun l => by
      refine Algebra.subset_adjoin ⟨⟨N + l.1, by omega⟩, ⟨N + M, by omega⟩, ?_⟩
      rw [sdBlockMat_b23 ρ τ.mat (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega)]
      congr 1; ext; dsimp; omega
    rw [eq_top_iff]
    intro (p : MvPolynomial (Fin M) G.O) _
    refine MvPolynomial.induction_on p hC (fun u v hu hv => S.add_mem hu hv)
      (fun u l hu => S.mul_mem hu (hX l))

/-- Construct an `R`-point `(g, e)` of `semidirectGroup τ`. -/
noncomputable def sdPt {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (e : Fin M → R) :
    (semidirectGroup τ).O →ₐ[ℂ] R :=
  sdMk g e

/-- `G`-component of an `R`-point of `semidirectGroup τ`. -/
noncomputable def sdPtBase {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R : Type} [CommRing R] [Algebra ℂ R] (f : (semidirectGroup τ).O →ₐ[ℂ] R) : G.O →ₐ[ℂ] R :=
  sdBase f

/-- `𝔾_a^M`-component of an `R`-point of `semidirectGroup τ`. -/
noncomputable def sdPtVec {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R : Type} [CommRing R] [Algebra ℂ R] (f : (semidirectGroup τ).O →ₐ[ℂ] R) : Fin M → R :=
  sdVec f

lemma sdPtBase_mk {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (e : Fin M → R) :
    sdPtBase τ (sdPt τ g e) = g := sdBase_mk g e

lemma sdPtVec_mk {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (e : Fin M → R) :
    sdPtVec τ (sdPt τ g e) = e := sdVec_mk g e

lemma sdPt_base_vec {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R : Type} [CommRing R] [Algebra ℂ R] (f : (semidirectGroup τ).O →ₐ[ℂ] R) :
    sdPt τ (sdPtBase τ f) (sdPtVec τ f) = f := sdMk_base_vec f

lemma sdPt_one {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    (R : Type) [CommRing R] [Algebra ℂ R] :
    sdPt τ (G.one R) 0 = (semidirectGroup τ).one R := rfl

lemma sdPtBase_one {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    (R : Type) [CommRing R] [Algebra ℂ R] :
    sdPtBase τ ((semidirectGroup τ).one R) = G.one R := sdBase_mk _ _

lemma sdPtVec_one {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    (R : Type) [CommRing R] [Algebra ℂ R] :
    sdPtVec τ ((semidirectGroup τ).one R) = 0 := sdVec_mk _ _

lemma sdPtBase_mul {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R : Type} [CommRing R] [Algebra ℂ R] (f₁ f₂ : (semidirectGroup τ).O →ₐ[ℂ] R) :
    sdPtBase τ ((semidirectGroup τ).mul R f₁ f₂) = G.mul R (sdPtBase τ f₁) (sdPtBase τ f₂) :=
  sdBase_mk _ _

lemma sdPtVec_mul {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R : Type} [CommRing R] [Algebra ℂ R] (f₁ f₂ : (semidirectGroup τ).O →ₐ[ℂ] R) :
    sdPtVec τ ((semidirectGroup τ).mul R f₁ f₂) =
      sdPtVec τ f₁ + matVec (evalMatrix (sdPtBase τ f₁) τ.mat) (sdPtVec τ f₂) :=
  sdVec_mk _ _

lemma sdPt_mul {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R : Type} [CommRing R] [Algebra ℂ R] (g₁ g₂ : G.O →ₐ[ℂ] R) (e₁ e₂ : Fin M → R) :
    (semidirectGroup τ).mul R (sdPt τ g₁ e₁) (sdPt τ g₂ e₂) =
      sdPt τ (G.mul R g₁ g₂) (e₁ + matVec (evalMatrix g₁ τ.mat) e₂) :=
  sd_mul_mk τ g₁ g₂ e₁ e₂

lemma comp_sdPt {G : AffineAlgGroup} {M : ℕ} (τ : LinearRep G M)
    {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (g : G.O →ₐ[ℂ] R) (e : Fin M → R) :
    φ.comp (sdPt τ g e) = sdPt τ (φ.comp g) (fun l => φ (e l)) :=
  comp_sdMk φ g e

/-! ### Part 2: Split semidirect quotient-stack equivalence and coordinate-extension chains -/

/-- Evaluate a polynomial map `Fin a → MvPolynomial (Fin b) ℂ` on `R`-points. -/
noncomputable def evalPolyMap {a b : ℕ} (F : Fin a → MvPolynomial (Fin b) ℂ)
    {R : Type} [CommRing R] [Algebra ℂ R] (y : Fin b → R) : Fin a → R :=
  fun i => MvPolynomial.eval₂ (algebraMap ℂ R) y (F i)

lemma evalPolyMap_comp {a b : ℕ} (F : Fin a → MvPolynomial (Fin b) ℂ)
    {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (y : Fin b → R) :
    evalPolyMap F (fun j => φ (y j)) = fun i => φ (evalPolyMap F y i) := by
  funext i
  simp only [evalPolyMap]
  induction F i using MvPolynomial.induction_on with
  | C c => simp [AlgHom.commutes]
  | add p q hp hq => rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X, map_mul, hp]

/-- A split semidirect reduction from `(G, ℂ^n, α)` to `(G ⋉_τ 𝔾_a^M, ℂ^{n'}, α')`: a
`(G ⋉_τ 𝔾_a^M)`-equivariant polynomial map `proj : ℂ^{n'} → ℂ^n` admitting a polynomial section
`sect : ℂ^n → ℂ^{n'}` and a polynomial fiber coordinate `divN : ℂ^{n'} → 𝔾_a^M` identifying
`ℂ^{n'}` with a trivial `𝔾_a^M`-torsor over `ℂ^n`. -/
structure SplitSemidirectReduction {G : AffineAlgGroup} {n n' M : ℕ}
    (α : AlgAction G n) (τ : LinearRep G M) (α' : AlgAction (semidirectGroup τ) n') where
  projPoly : Fin n → MvPolynomial (Fin n') ℂ
  proj_act : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (e : Fin M → R)
    (y : Fin n' → R),
    evalPolyMap projPoly (evalCoact α'.coact (sdPt τ g e) y) =
      evalCoact α.coact g (evalPolyMap projPoly y)
  sect : ∀ {R : Type} [CommRing R] [Algebra ℂ R], (Fin n → R) → (Fin n' → R)
  sect_map : ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (x : Fin n → R),
    sect (fun i => φ (x i)) = fun j => φ (sect x j)
  proj_sect : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (x : Fin n → R),
    evalPolyMap projPoly (sect x) = x
  divN : ∀ {R : Type} [CommRing R] [Algebra ℂ R], (Fin n' → R) → (Fin M → R)
  divN_map : ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (y : Fin n' → R),
    divN (fun j => φ (y j)) = fun l => φ (divN y l)
  act_divN : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (y : Fin n' → R),
    evalCoact α'.coact (sdPt τ (G.one R) (divN y)) (sect (evalPolyMap projPoly y)) = y
  divN_act_sect : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (e : Fin M → R) (x : Fin n → R),
    divN (evalCoact α'.coact (sdPt τ (G.one R) e) (sect x)) = e

section SemidirectStackEquiv

variable {G : AffineAlgGroup} {n n' M : ℕ} {α : AlgAction G n} {τ : LinearRep G M}
  {α' : AlgAction (semidirectGroup τ) n'} (sr : SplitSemidirectReduction α τ α')

/-- The induced polynomial `1`-cocycle `c(g, x) = divN((g, 0) · sect(x)) ∈ 𝔾_a^M(R)`. -/
noncomputable def srCoc {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.O →ₐ[ℂ] R) (x : Fin n → R) : Fin M → R :=
  sr.divN (evalCoact α'.coact (sdPt τ g 0) (sr.sect x))

lemma srCoc_map {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (g : G.O →ₐ[ℂ] R) (x : Fin n → R) :
    srCoc sr (φ.comp g) (fun i => φ (x i)) = fun l => φ (srCoc sr g x l) := by
  have h0 : (fun l : Fin M => φ (0 : R)) = 0 := funext fun _ => map_zero φ
  simp only [srCoc, sr.sect_map φ x, ← sr.divN_map φ]
  congr 1
  rw [← evalCoact_map α'.coact φ (sdPt τ g 0) (sr.sect x), comp_sdPt τ]
  have h0' : (fun l : Fin M => φ ((0 : Fin M → R) l)) = 0 := h0
  rw [h0']

lemma sr_act_sect {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.O →ₐ[ℂ] R) (e : Fin M → R) (x : Fin n → R) :
    evalCoact α'.coact (sdPt τ g e) (sr.sect x) =
      evalCoact α'.coact (sdPt τ (G.one R) (e + srCoc sr g x))
        (sr.sect (evalCoact α.coact g x)) := by
  have hfac : sdPt τ g e = (semidirectGroup τ).mul R (sdPt τ (G.one R) e) (sdPt τ g 0) := by
    rw [sdPt_mul τ, G.one_mul, matVec_zero, add_zero]
  have hg0 : evalCoact α'.coact (sdPt τ g 0) (sr.sect x) =
      evalCoact α'.coact (sdPt τ (G.one R) (srCoc sr g x))
        (sr.sect (evalCoact α.coact g x)) := by
    have h := sr.act_divN R (evalCoact α'.coact (sdPt τ g 0) (sr.sect x))
    rw [sr.proj_act, sr.proj_sect] at h
    exact h.symm
  rw [hfac, α'.mul_act, hg0, ← α'.mul_act, sdPt_mul τ, G.one_mul, τ.map_one R, matVec_one]

lemma sr_act_fiber {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.O →ₐ[ℂ] R) (e e₀ : Fin M → R) (x : Fin n → R) :
    evalCoact α'.coact (sdPt τ g e) (evalCoact α'.coact (sdPt τ (G.one R) e₀) (sr.sect x)) =
      evalCoact α'.coact
        (sdPt τ (G.one R) (e + matVec (evalMatrix g τ.mat) e₀ + srCoc sr g x))
        (sr.sect (evalCoact α.coact g x)) := by
  rw [← α'.mul_act, sdPt_mul τ, G.mul_one, sr_act_sect]

lemma srCoc_one {R : Type} [CommRing R] [Algebra ℂ R] (x : Fin n → R) :
    srCoc sr (G.one R) x = 0 :=
  sr.divN_act_sect R 0 x

lemma srCoc_mul {R : Type} [CommRing R] [Algebra ℂ R]
    (g₁ g₂ : G.O →ₐ[ℂ] R) (x : Fin n → R) :
    srCoc sr (G.mul R g₁ g₂) x =
      matVec (evalMatrix g₁ τ.mat) (srCoc sr g₂ x) + srCoc sr g₁ (evalCoact α.coact g₂ x) := by
  have h1 := sr_act_sect sr (G.mul R g₁ g₂) 0 x
  rw [zero_add] at h1
  have hmul : sdPt τ (G.mul R g₁ g₂) (0 : Fin M → R) =
      (semidirectGroup τ).mul R (sdPt τ g₁ 0) (sdPt τ g₂ 0) := by
    rw [sdPt_mul τ, matVec_zero, add_zero]
  rw [hmul, α'.mul_act, sr_act_sect sr g₂ 0 x, zero_add,
    sr_act_fiber sr g₁ 0 (srCoc sr g₂ x), zero_add, ← α.mul_act] at h1
  have h2 := congrArg sr.divN h1
  rw [sr.divN_act_sect, sr.divN_act_sect] at h2
  exact h2.symm

lemma sr_eq_sect_of_divN_zero {R : Type} [CommRing R] [Algebra ℂ R]
    {y : Fin n' → R} (hy : sr.divN y = 0) :
    y = sr.sect (evalPolyMap sr.projPoly y) := by
  have h := (sr.act_divN R y).symm
  rw [hy] at h
  rw [sdPt_one] at h; exact h.trans (α'.one_act R _)

lemma sr_divN_sect {R : Type} [CommRing R] [Algebra ℂ R] (x : Fin n → R) :
    sr.divN (sr.sect x) = 0 := by
  have h := sr.divN_act_sect R 0 x
  rwa [sdPt_one, α'.one_act R (sr.sect x)] at h

lemma sr_divN_neg_act {R : Type} [CommRing R] [Algebra ℂ R] (y : Fin n' → R) :
    sr.divN (evalCoact α'.coact (sdPt τ (G.one R) (-sr.divN y)) y) = 0 := by
  set e₀ := sr.divN y
  have hy : y = evalCoact α'.coact (sdPt τ (G.one R) e₀)
      (sr.sect (evalPolyMap sr.projPoly y)) := (sr.act_divN R y).symm
  conv_lhs => rw [hy]
  rw [← α'.mul_act, sdPt_mul τ, G.one_mul, τ.map_one R, matVec_one, neg_add_cancel,
    sr.divN_act_sect]

lemma sr_divN_slice_act {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.O →ₐ[ℂ] R) {y : Fin n' → R} (hy : sr.divN y = 0) :
    sr.divN (evalCoact α'.coact (sdPt τ g (-srCoc sr g (evalPolyMap sr.projPoly y))) y) = 0 := by
  rw [sr_eq_sect_of_divN_zero sr hy, sr.proj_sect, sr_act_sect sr,
    neg_add_cancel, sr.divN_act_sect]

lemma sr_slice_mul {R : Type} [CommRing R] [Algebra ℂ R]
    (g₁ g₂ : G.O →ₐ[ℂ] R) (x : Fin n → R) :
    (semidirectGroup τ).mul R (sdPt τ g₁ (-srCoc sr g₁ (evalCoact α.coact g₂ x)))
      (sdPt τ g₂ (-srCoc sr g₂ x)) =
      sdPt τ (G.mul R g₁ g₂) (-srCoc sr (G.mul R g₁ g₂) x) := by
  rw [sdPt_mul τ, srCoc_mul, matVec_neg]
  congr 1; funext l; simp [add_comm]

lemma coverMap_comm {T : Type} [CommRing T] [Algebra ℂ T] (c : StandardFppfCover T)
    (i j : Fin c.arity) :
    (coverInl c i j).comp (coverMap c i) = (coverInr c i j).comp (coverMap c j) := by
  ext t
  change (algebraMap T (c.ring i) t) ⊗ₜ[T] (1 : c.ring j) =
    (1 : c.ring i) ⊗ₜ[T] (algebraMap T (c.ring j) t)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact (TensorProduct.smul_tmul' t (1 : c.ring i) (1 : c.ring j)).trans
    (TensorProduct.tmul_smul t (1 : c.ring i) (1 : c.ring j)).symm

/-- Forward functor `[ℂ^n / G](Spec R) ⥤ [ℂ^{n'} / (G ⋉_τ 𝔾_a^M)](Spec R)`. -/
noncomputable def srForward (R : Type) [CommRing R] [Algebra ℂ R] :
    QuotientStackObj α R ⥤ QuotientStackObj α' R where
  obj Q :=
    { sec := fun T _ _ s => (Fin M → T) × Q.sec T s
      res := fun s φ ep => (fun l => φ (ep.1 l), Q.res s φ ep.2)
      res_id := fun s ep => Prod.ext rfl (Q.res_id s ep.2)
      res_comp := fun s φ ψ ep => Prod.ext rfl (Q.res_comp s φ ψ ep.2)
      sheaf_sep := fun {T} _ _ s c ep₁ ep₂ h => by
        have _ : Module.FaithfullyFlat T (∀ i : Fin c.arity, c.ring i) :=
          faithfullyFlat_pi c.ring (fun i => inferInstance) c.jointlySurjective
        refine Prod.ext (funext fun l => ?_)
          (Q.sheaf_sep s c ep₁.2 ep₂.2 fun i => congrArg Prod.snd (h i))
        exact amitsur_sep c.ring fun i => congrFun (congrArg Prod.fst (h i)) l
      sheaf_glue := fun {T} _ _ s c ps h => by
        have _ : Module.FaithfullyFlat T (∀ i : Fin c.arity, c.ring i) :=
          faithfullyFlat_pi c.ring (fun i => inferInstance) c.jointlySurjective
        have hfst_rec : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (u v : T →ₐ[ℂ] A) (huv : u = v)
            {F : (T →ₐ[ℂ] A) → Type} (x : (Fin M → A) × F u),
            (@Eq.rec _ u (fun g _ => (Fin M → A) × F g) x v huv).1 = x.1 := by
          intro A _ _ u v huv _ _; subst huv; rfl
        have hsnd_rec : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (u v : T →ₐ[ℂ] A) (huv : u = v)
            {F : (T →ₐ[ℂ] A) → Type} (x : (Fin M → A) × F u),
            (@Eq.rec _ u (fun g _ => (Fin M → A) × F g) x v huv).2 =
              @Eq.rec _ u (fun g _ => F g) x.2 v huv := by
          intro A _ _ u v huv _ _; subst huv; rfl
        have he : ∀ l : Fin M, ∃ t : T, ∀ i : Fin c.arity, algebraMap T (c.ring i) t = (ps i).1 l :=
          fun l => amitsur_glue c.ring (fun i => (ps i).1 l) fun i j => by
            have hij := congrFun (congrArg Prod.fst (h i j (coverMap_comm c i j))) l
            have hfr := congrFun (hfst_rec _ _ (coverMap_comm c i j)
              (F := fun g => Q.sec _ (g.comp s))
              (fun l => coverInl c i j ((ps i).1 l),
                Q.res ((coverMap c i).comp s) (coverInl c i j) (ps i).2)) l
            exact hfr.symm.trans hij
        obtain ⟨q, hq⟩ := Q.sheaf_glue s c (fun i => (ps i).2) fun i j hcomm => by
          have hij := congrArg Prod.snd (h i j hcomm)
          have hsr := hsnd_rec _ _ hcomm (F := fun g => Q.sec _ (g.comp s))
            (fun l => coverInl c i j ((ps i).1 l),
              Q.res ((coverMap c i).comp s) (coverInl c i j) (ps i).2)
          exact hsr.symm.trans hij
        refine ⟨(fun l => Classical.choose (he l), q), fun i => Prod.ext (funext fun l => ?_) (hq i)⟩
        exact Classical.choose_spec (he l) i
      smul := fun {T} _ _ s f ep =>
        (sdPtVec τ f + matVec (evalMatrix (sdPtBase τ f) τ.mat) ep.1 +
          srCoc sr (sdPtBase τ f) (Q.toSpace s ep.2),
         Q.smul s (sdPtBase τ f) ep.2)
      one_smul := fun {T} _ _ s ep => by
        apply Prod.ext
        · dsimp only
          rw [sdPtVec_one, sdPtBase_one, τ.map_one T, matVec_one, srCoc_one, zero_add, add_zero]
        · dsimp only; rw [sdPtBase_one, Q.one_smul]
      mul_smul := fun {T} _ _ s f₁ f₂ ep => by
        have hb := sdPtBase_mul τ f₁ f₂
        have hv : sdVec ((semidirectGroup τ).mul T f₁ f₂) =
            sdPtVec τ f₁ + matVec (evalMatrix (sdPtBase τ f₁) τ.mat) (sdPtVec τ f₂) := sdPtVec_mk τ _ _
        apply Prod.ext
        · dsimp only
          rw [sdPtVec_mul τ f₁ f₂, hb, Q.toSpace_smul, srCoc_mul sr, τ.map_mul T,
            matVec_mul, matVec_add, matVec_add]
          funext l; simp only [Pi.add_apply]; ring
        · dsimp only; rw [hb, Q.mul_smul]
      res_smul := fun s φ f ep => by
        have hsb : sdPtBase τ (φ.comp f) = φ.comp (sdPtBase τ f) := rfl
        have hsv : sdPtVec τ (φ.comp f) = fun l => φ (sdPtVec τ f l) := rfl
        apply Prod.ext
        · dsimp only
          have hts : Q.toSpace (φ.comp s) (Q.res s φ ep.2) = fun i => φ (Q.toSpace s ep.2 i) :=
            funext fun i => Q.toSpace_res s φ ep.2 i
          rw [hsb, hsv, hts, srCoc_map sr, ← map_matVec_eval φ (sdPtBase τ f) τ.mat ep.1]
          funext l; simp only [Pi.add_apply, map_add]
        · exact Q.res_smul s φ (sdPtBase τ f) ep.2
      simply_transitive := fun {T} _ _ s ep₁ ep₂ => by
        obtain ⟨g, hg, hguniq⟩ := Q.simply_transitive s ep₁.2 ep₂.2
        let e : Fin M → T :=
          ep₂.1 - (matVec (evalMatrix g τ.mat) ep₁.1 + srCoc sr g (Q.toSpace s ep₁.2))
        refine ⟨sdPt τ g e, ?_, ?_⟩
        · apply Prod.ext
          · dsimp only; rw [sdPtBase_mk τ, sdPtVec_mk τ]; funext l; simp only [e, Pi.add_apply, Pi.sub_apply]; ring
          · dsimp only; rw [sdPtBase_mk τ]; exact hg
        · intro f hf
          have hfg : sdPtBase τ f = g := hguniq (sdPtBase τ f) (congrArg Prod.snd hf)
          have hfe : sdPtVec τ f = e := by
            have h1 := congrArg Prod.fst hf
            dsimp only at h1
            rw [hfg] at h1
            funext l
            have hl := congrFun h1 l
            simp only [Pi.add_apply] at hl
            simp only [e, Pi.sub_apply, Pi.add_apply]
            rw [← hl]; ring
          rw [← sdPt_base_vec τ f, hfg, hfe]
      locally_nonempty := fun s => by
        obtain ⟨c, hc⟩ := Q.locally_nonempty s
        exact ⟨c, fun i => ⟨(0, Classical.choice (hc i))⟩⟩
      toSpace := fun {T} _ _ s ep =>
        evalCoact α'.coact (sdPt τ (G.one T) ep.1) (sr.sect (Q.toSpace s ep.2))
      toSpace_res := fun {T₁ T₂} _ _ _ _ s φ ep j => by
        have hts : Q.toSpace (φ.comp s) (Q.res s φ ep.2) = fun i => φ (Q.toSpace s ep.2 i) :=
          funext fun i => Q.toSpace_res s φ ep.2 i
        have h1 := congrFun (evalCoact_map α'.coact φ (sdPt τ (G.one T₁) ep.1)
          (sr.sect (Q.toSpace s ep.2))) j
        rw [comp_sdPt τ, G.map_one φ, ← sr.sect_map φ, ← hts] at h1
        exact h1
      toSpace_smul := fun {T} _ _ s f ep => by
        dsimp only
        rw [Q.toSpace_smul, ← sr_act_fiber, sdPt_base_vec τ] }
  map η :=
    { app := fun s ep => (ep.1, η.app s ep.2)
      naturality := fun s φ ep => Prod.ext rfl (η.naturality s φ ep.2)
      map_smul := fun s f ep => by
        apply Prod.ext
        · dsimp only; rw [η.map_toSpace]
        · exact η.map_smul s (sdPtBase τ f) ep.2
      map_toSpace := fun s ep => by dsimp only; rw [η.map_toSpace] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inverse functor `[ℂ^{n'} / (G ⋉_τ 𝔾_a^M)](Spec R) ⥤ [ℂ^n / G](Spec R)` by cutting out the
slice `divN = 0`. -/
noncomputable def srInverse (R : Type) [CommRing R] [Algebra ℂ R] :
    QuotientStackObj α' R ⥤ QuotientStackObj α R where
  obj Q' :=
    { sec := fun T _ _ s => {p' : Q'.sec T s // sr.divN (Q'.toSpace s p') = 0}
      res := fun s φ p =>
        ⟨Q'.res s φ p.1, by
          have hts : Q'.toSpace (φ.comp s) (Q'.res s φ p.1) = fun j => φ (Q'.toSpace s p.1 j) :=
            funext fun j => Q'.toSpace_res s φ p.1 j
          rw [hts, sr.divN_map, p.2]
          exact funext fun _ => map_zero φ⟩
      res_id := fun s p => Subtype.ext (Q'.res_id s p.1)
      res_comp := fun s φ ψ p => Subtype.ext (Q'.res_comp s φ ψ p.1)
      sheaf_sep := fun s c p₁ p₂ h =>
        Subtype.ext (Q'.sheaf_sep s c p₁.1 p₂.1 fun i => congrArg Subtype.val (h i))
      sheaf_glue := fun {T} _ _ s c ps h => by
        have _ : Module.FaithfullyFlat T (∀ i : Fin c.arity, c.ring i) :=
          faithfullyFlat_pi c.ring (fun i => inferInstance) c.jointlySurjective
        have hval_rec : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (u v : T →ₐ[ℂ] A) (huv : u = v)
            {F : (T →ₐ[ℂ] A) → Type} {P : ∀ g, F g → Prop} (x : {y : F u // P u y}),
            (@Eq.rec _ u (fun g _ => {y : F g // P g y}) x v huv).1 =
              @Eq.rec _ u (fun g _ => F g) x.1 v huv := by
          intro A _ _ u v huv _ _ _; subst huv; rfl
        obtain ⟨p', hp'⟩ := Q'.sheaf_glue s c (fun i => (ps i).1) fun i j hcomm => by
          have hij := congrArg Subtype.val (h i j hcomm)
          exact (hval_rec _ _ hcomm
            (F := fun g => Q'.sec _ (g.comp s))
            (P := fun g q => sr.divN (Q'.toSpace (g.comp s) q) = 0) _).symm.trans hij
        have hdiv : sr.divN (Q'.toSpace s p') = 0 := funext fun l =>
          amitsur_sep c.ring fun i => by
            change coverMap c i (sr.divN (Q'.toSpace s p') l) = coverMap c i 0
            rw [map_zero]
            rw [← congrFun (sr.divN_map (coverMap c i) (Q'.toSpace s p')) l]
            have hts : (fun j => coverMap c i (Q'.toSpace s p' j)) =
                Q'.toSpace ((coverMap c i).comp s) (ps i).1 := by
              rw [← hp' i]; funext j; exact (Q'.toSpace_res s (coverMap c i) p' j).symm
            rw [hts]
            exact congrFun (ps i).2 l
        exact ⟨⟨p', hdiv⟩, fun i => Subtype.ext (hp' i)⟩
      smul := fun s g p =>
        ⟨Q'.smul s (sdPt τ g (-srCoc sr g (evalPolyMap sr.projPoly (Q'.toSpace s p.1)))) p.1, by
          rw [Q'.toSpace_smul]
          exact sr_divN_slice_act sr g p.2⟩
      one_smul := fun {T} _ _ s p => Subtype.ext <| by
        dsimp only
        rw [srCoc_one sr, neg_zero, sdPt_one]
        exact Q'.one_smul s p.1
      mul_smul := fun {T} _ _ s g₁ g₂ p => Subtype.ext <| by
        dsimp only
        rw [Q'.toSpace_smul, sr.proj_act, ← Q'.mul_smul, sr_slice_mul]
      res_smul := fun s φ g p => Subtype.ext <| by
        dsimp only
        rw [Q'.res_smul, comp_sdPt τ]
        congr 1; congr 1
        have hts : Q'.toSpace (φ.comp s) (Q'.res s φ p.1) = fun j => φ (Q'.toSpace s p.1 j) :=
          funext fun j => Q'.toSpace_res s φ p.1 j
        rw [hts, evalPolyMap_comp, srCoc_map]
        funext l; exact map_neg φ _
      simply_transitive := fun {T} _ _ s p₁ p₂ => by
        obtain ⟨f, hf, hfuniq⟩ := Q'.simply_transitive s p₁.1 p₂.1
        have hfe : sdPtVec τ f = -srCoc sr (sdPtBase τ f) (evalPolyMap sr.projPoly (Q'.toSpace s p₁.1)) := by
          have hts := congrArg (fun q => sr.divN (Q'.toSpace s q)) hf
          rw [p₂.2, Q'.toSpace_smul] at hts
          conv_lhs at hts =>
            rw [← sdPt_base_vec τ f, sr_eq_sect_of_divN_zero sr p₁.2, sr_act_sect, sr.divN_act_sect]
          exact eq_neg_of_add_eq_zero_left hts
        refine ⟨sdPtBase τ f, Subtype.ext (by dsimp only; rw [← hfe, sdPt_base_vec τ]; exact hf), ?_⟩
        intro g hg
        have hgf := hfuniq (sdPt τ g (-srCoc sr g (evalPolyMap sr.projPoly (Q'.toSpace s p₁.1))))
          (congrArg Subtype.val hg)
        simpa [sdPtBase_mk τ] using congrArg (sdPtBase τ) hgf
      locally_nonempty := fun {T} _ _ s => by
        obtain ⟨c, hc⟩ := Q'.locally_nonempty s
        refine ⟨c, fun i => ?_⟩
        let p' := Classical.choice (hc i)
        let y := Q'.toSpace ((coverMap c i).comp s) p'
        refine ⟨⟨Q'.smul ((coverMap c i).comp s)
          (sdPt τ (G.one (c.ring i)) (-sr.divN y)) p', ?_⟩⟩
        rw [Q'.toSpace_smul]; exact sr_divN_neg_act sr y
      toSpace := fun s p => evalPolyMap sr.projPoly (Q'.toSpace s p.1)
      toSpace_res := fun s φ p i => by
        have hts : Q'.toSpace (φ.comp s) (Q'.res s φ p.1) = fun j => φ (Q'.toSpace s p.1 j) :=
          funext fun j => Q'.toSpace_res s φ p.1 j
        rw [hts, evalPolyMap_comp]
      toSpace_smul := fun s g p => by
        dsimp only; rw [Q'.toSpace_smul, sr.proj_act] }
  map η' :=
    { app := fun s p => ⟨η'.app s p.1, by rw [η'.map_toSpace]; exact p.2⟩
      naturality := fun s φ p => Subtype.ext (η'.naturality s φ p.1)
      map_smul := fun s g p => Subtype.ext <| by
        dsimp only; rw [← η'.map_smul, η'.map_toSpace]
      map_toSpace := fun s p => by dsimp only; rw [η'.map_toSpace] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Fiberwise equivalence `[ℂ^n / G](Spec R) ≌ [ℂ^{n'} / (G ⋉_τ 𝔾_a^M)](Spec R)`. -/
noncomputable def srFiberEquiv (R : Type) [CommRing R] [Algebra ℂ R] :
    QuotientStackObj α R ≌ QuotientStackObj α' R :=
  CategoryTheory.Equivalence.mk (srForward sr R) (srInverse sr R)
    (NatIso.ofComponents
      (fun Q =>
        { hom :=
            { app := fun {T} _ _ s p =>
                ⟨((0 : Fin M → T), p), sr.divN_act_sect T 0 (Q.toSpace s p)⟩
              naturality := fun s φ p => Subtype.ext (Prod.ext (funext fun _ => (map_zero φ).symm) rfl)
              map_smul := fun {T} _ _ s g p => Subtype.ext <| by
                apply Prod.ext
                · set y₀ := evalCoact α'.coact (sdPt τ (G.one T) 0) (sr.sect (Q.toSpace s p))
                  set f₀ := sdPt τ g (-srCoc sr g (evalPolyMap sr.projPoly y₀))
                  change (0 : Fin M → T) =
                    sdPtVec τ f₀ + matVec (evalMatrix (sdPtBase τ f₀) τ.mat) 0 +
                      srCoc sr (sdPtBase τ f₀) (Q.toSpace s p)
                  rw [sdPtVec_mk τ, sdPtBase_mk τ, matVec_zero, add_zero]
                  have hy₀ : evalPolyMap sr.projPoly y₀ = Q.toSpace s p := by
                    dsimp only [y₀]; rw [sr.proj_act, sr.proj_sect, α.one_act]
                  rw [hy₀, neg_add_cancel]
                · change Q.smul s g p = Q.smul s (sdPtBase τ (sdPt τ g _)) p
                  rw [sdPtBase_mk τ]
              map_toSpace := fun {T} _ _ s p => by
                change evalPolyMap sr.projPoly
                  (evalCoact α'.coact (sdPt τ (G.one T) 0) (sr.sect (Q.toSpace s p))) =
                  Q.toSpace s p
                rw [sr.proj_act, sr.proj_sect, α.one_act] }
          inv :=
            { app := fun s p => p.1.2
              naturality := fun _ _ _ => rfl
              map_smul := fun s g p => by
                change Q.smul s (sdPtBase τ (sdPt τ g _)) p.1.2 = Q.smul s g p.1.2
                rw [sdPtBase_mk τ]
              map_toSpace := fun {T} _ _ s p => by
                change Q.toSpace s p.1.2 = evalPolyMap sr.projPoly
                  (evalCoact α'.coact (sdPt τ (G.one T) p.1.1) (sr.sect (Q.toSpace s p.1.2)))
                rw [sr.proj_act, sr.proj_sect, α.one_act] }
          hom_inv_id := rfl
          inv_hom_id := by
            change QuotientStackHom.mk _ _ _ _ = QuotientStackHom.mk _ _ _ _
            congr 1; funext T _ _ s p
            apply Subtype.ext; apply Prod.ext
            · have hp : sr.divN (evalCoact α'.coact (sdPt τ (G.one T) p.1.1)
                  (sr.sect (Q.toSpace s p.1.2))) = 0 := p.2
              rw [sr.divN_act_sect] at hp
              exact hp.symm
            · rfl })
      (fun _ => rfl))
    (NatIso.ofComponents
      (fun Q' =>
        { hom :=
            { app := fun {T} _ _ s ep => Q'.smul s (sdPt τ (G.one T) ep.1) ep.2.1
              naturality := fun {T₁ T₂} _ _ _ _ s φ ep => by
                change Q'.smul (φ.comp s) (sdPt τ (G.one T₂) (fun l => φ (ep.1 l)))
                    (Q'.res s φ ep.2.1) =
                  Q'.res s φ (Q'.smul s (sdPt τ (G.one T₁) ep.1) ep.2.1)
                rw [Q'.res_smul, comp_sdPt τ, G.map_one φ]
              map_smul := fun {T} _ _ s f ep => by
                change Q'.smul s (sdPt τ (G.one T)
                    (sdPtVec τ f + matVec (evalMatrix (sdPtBase τ f) τ.mat) ep.1 +
                      srCoc sr (sdPtBase τ f) (evalPolyMap sr.projPoly (Q'.toSpace s ep.2.1))))
                    (Q'.smul s (sdPt τ (sdPtBase τ f)
                      (-srCoc sr (sdPtBase τ f) (evalPolyMap sr.projPoly (Q'.toSpace s ep.2.1))))
                      ep.2.1) =
                  Q'.smul s f (Q'.smul s (sdPt τ (G.one T) ep.1) ep.2.1)
                rw [← Q'.mul_smul, ← Q'.mul_smul]
                congr 1
                rw [sdPt_mul τ, G.one_mul, τ.map_one T, matVec_one, add_neg_cancel_right]
                conv_rhs => rw [← sdPt_base_vec τ f, sdPt_mul τ, G.mul_one]
              map_toSpace := fun {T} _ _ s ep => by
                change Q'.toSpace s (Q'.smul s (sdPt τ (G.one T) ep.1) ep.2.1) =
                  evalCoact α'.coact (sdPt τ (G.one T) ep.1)
                    (sr.sect (evalPolyMap sr.projPoly (Q'.toSpace s ep.2.1)))
                rw [Q'.toSpace_smul, ← sr_eq_sect_of_divN_zero sr ep.2.2] }
          inv :=
            { app := fun {T} _ _ s p' =>
                (sr.divN (Q'.toSpace s p'),
                 ⟨Q'.smul s (sdPt τ (G.one T) (-sr.divN (Q'.toSpace s p'))) p', by
                    rw [Q'.toSpace_smul]
                    exact sr_divN_neg_act sr (Q'.toSpace s p')⟩)
              naturality := fun {T₁ T₂} _ _ _ _ s φ p' => by
                have hts : Q'.toSpace (φ.comp s) (Q'.res s φ p') =
                    fun j => φ (Q'.toSpace s p' j) :=
                  funext fun j => Q'.toSpace_res s φ p' j
                apply Prod.ext
                · change sr.divN (Q'.toSpace (φ.comp s) (Q'.res s φ p')) =
                    fun l => φ (sr.divN (Q'.toSpace s p') l)
                  rw [hts, sr.divN_map]
                · apply Subtype.ext
                  change Q'.smul (φ.comp s)
                      (sdPt τ (G.one T₂) (-sr.divN (Q'.toSpace (φ.comp s) (Q'.res s φ p'))))
                      (Q'.res s φ p') =
                    Q'.res s φ (Q'.smul s (sdPt τ (G.one T₁) (-sr.divN (Q'.toSpace s p'))) p')
                  rw [Q'.res_smul, comp_sdPt τ, G.map_one φ, hts, sr.divN_map]
                  congr 2; funext l; exact (map_neg φ _).symm
              map_smul := fun {T} _ _ s f p' => by
                set y := Q'.toSpace s p'
                set x := evalPolyMap sr.projPoly y
                set e₀ := sr.divN y
                have hfy : sr.divN (Q'.toSpace s (Q'.smul s f p')) =
                    sdPtVec τ f + matVec (evalMatrix (sdPtBase τ f) τ.mat) e₀ + srCoc sr (sdPtBase τ f) x := by
                  rw [Q'.toSpace_smul]
                  change sr.divN (evalCoact α'.coact f y) = _
                  have hy : y = evalCoact α'.coact (sdPt τ (G.one T) e₀) (sr.sect x) :=
                    (sr.act_divN T y).symm
                  rw [hy]
                  conv_lhs => rw [← sdPt_base_vec τ f]
                  rw [sr_act_fiber sr, sr.divN_act_sect]
                apply Prod.ext
                · change sr.divN (Q'.toSpace s (Q'.smul s f p')) =
                    sdPtVec τ f + matVec (evalMatrix (sdPtBase τ f) τ.mat) e₀ +
                      srCoc sr (sdPtBase τ f)
                        (evalPolyMap sr.projPoly (Q'.toSpace s (Q'.smul s (sdPt τ (G.one T) (-e₀)) p')))
                  rw [hfy, Q'.toSpace_smul, sr.proj_act, α.one_act]
                · apply Subtype.ext
                  change Q'.smul s (sdPt τ (G.one T) (-sr.divN (Q'.toSpace s (Q'.smul s f p'))))
                      (Q'.smul s f p') =
                    Q'.smul s (sdPt τ (sdPtBase τ f) (-srCoc sr (sdPtBase τ f)
                      (evalPolyMap sr.projPoly (Q'.toSpace s (Q'.smul s (sdPt τ (G.one T) (-e₀)) p')))))
                      (Q'.smul s (sdPt τ (G.one T) (-e₀)) p')
                  rw [hfy, Q'.toSpace_smul, sr.proj_act, α.one_act, ← Q'.mul_smul, ← Q'.mul_smul]
                  congr 1
                  rw [← sdPt_base_vec τ f, sdPt_mul τ, sdPt_mul τ, G.one_mul, G.mul_one,
                    τ.map_one T, matVec_one, matVec_neg]
                  simp only [sdPtBase_mk τ, sdPtVec_mk τ]
                  congr 1; funext l; simp only [Pi.add_apply, Pi.neg_apply]; ring
              map_toSpace := fun {T} _ _ s p' => by
                change evalCoact α'.coact (sdPt τ (G.one T) (sr.divN (Q'.toSpace s p')))
                  (sr.sect (evalPolyMap sr.projPoly
                    (Q'.toSpace s (Q'.smul s (sdPt τ (G.one T) (-sr.divN (Q'.toSpace s p'))) p')))) =
                  Q'.toSpace s p'
                rw [Q'.toSpace_smul, sr.proj_act, α.one_act, sr.act_divN] }
          hom_inv_id := by
            change QuotientStackHom.mk _ _ _ _ = QuotientStackHom.mk _ _ _ _
            congr 1; funext T _ _ s ep
            have hdiv : sr.divN (Q'.toSpace s (Q'.smul s (sdPt τ (G.one T) ep.1) ep.2.1)) = ep.1 := by
              rw [Q'.toSpace_smul, sr_eq_sect_of_divN_zero sr ep.2.2, sr.divN_act_sect]
            apply Prod.ext
            · exact hdiv
            · apply Subtype.ext
              change Q'.smul s (sdPt τ (G.one T)
                  (-sr.divN (Q'.toSpace s (Q'.smul s (sdPt τ (G.one T) ep.1) ep.2.1))))
                  (Q'.smul s (sdPt τ (G.one T) ep.1) ep.2.1) = ep.2.1
              rw [hdiv, ← Q'.mul_smul, sdPt_mul τ, G.one_mul, τ.map_one T, matVec_one,
                neg_add_cancel]
              rw [sdPt_one]; exact Q'.one_smul s ep.2.1
          inv_hom_id := by
            change QuotientStackHom.mk _ _ _ _ = QuotientStackHom.mk _ _ _ _
            congr 1; funext T _ _ s p'
            change Q'.smul s (sdPt τ (G.one T) (sr.divN (Q'.toSpace s p')))
              (Q'.smul s (sdPt τ (G.one T) (-sr.divN (Q'.toSpace s p'))) p') = p'
            rw [← Q'.mul_smul, sdPt_mul τ, G.one_mul, τ.map_one T, matVec_one, add_neg_cancel]
            rw [sdPt_one]; exact Q'.one_smul s p' })
      (fun η' => by
        change QuotientStackHom.mk _ _ _ _ = QuotientStackHom.mk _ _ _ _
        congr 1; funext T _ _ s ep
        exact (η'.map_smul s (sdPt τ (G.one T) ep.1) ep.2.1).symm))

/-- A split semidirect reduction induces an equivalence of algebraic quotient stacks over `ℂ`. -/
noncomputable def SplitSemidirectReduction.toQuotientStackEquiv : QuotientStackEquiv α α' where
  equiv R _ _ := srFiberEquiv sr R
  baseChangeIso _ := Iso.refl _
  baseChangeIso_id _ _ _ _ := rfl
  baseChangeIso_comp _ _ _ := (Category.id_comp _).symm

end SemidirectStackEquiv

/-- Reflexivity of `QuotientStackEquiv`. -/
def quotientStackEquivRefl {G : AffineAlgGroup} {n : ℕ} (α : AlgAction G n) :
    QuotientStackEquiv α α where
  equiv _ _ _ := CategoryTheory.Equivalence.refl
  baseChangeIso _ := Iso.refl _
  baseChangeIso_id _ _ _ _ := rfl
  baseChangeIso_comp _ _ _ := (Category.id_comp _).symm

/-- Transitivity of `QuotientStackEquiv`. -/
def quotientStackEquivTrans {G₁ G₂ G₃ : AffineAlgGroup} {n₁ n₂ n₃ : ℕ}
    {α₁ : AlgAction G₁ n₁} {α₂ : AlgAction G₂ n₂} {α₃ : AlgAction G₃ n₃}
    (E₁ : QuotientStackEquiv α₁ α₂) (E₂ : QuotientStackEquiv α₂ α₃) :
    QuotientStackEquiv α₁ α₃ where
  equiv R _ _ := (E₁.equiv R).trans (E₂.equiv R)
  baseChangeIso ψ :=
    (Functor.associator _ _ _).trans
      ((Functor.isoWhiskerLeft (E₁.equiv _).functor (E₂.baseChangeIso ψ)).trans
        ((Functor.associator _ _ _).symm.trans
          ((Functor.isoWhiskerRight (E₁.baseChangeIso ψ) (E₂.equiv _).functor).trans
            (Functor.associator _ _ _))))
  baseChangeIso_id R _ _ P := by
    change 𝟙 _ ≫ (E₂.baseChangeIso (AlgHom.id ℂ R)).hom.app ((E₁.equiv R).functor.obj P) ≫
        𝟙 _ ≫ ((E₂.equiv R).functor.map ((E₁.baseChangeIso (AlgHom.id ℂ R)).hom.app P) ≫
        𝟙 _) = 𝟙 _
    rw [E₁.baseChangeIso_id, E₂.baseChangeIso_id]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans
      ((Category.id_comp _).trans ((Category.comp_id _).trans
        ((E₂.equiv R).functor.map_id _))))
  baseChangeIso_comp {R₁ R₂ R₃} _ _ _ _ _ _ ψ₁ ψ₂ P := by
    have hbc : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
        (ψ : A →ₐ[ℂ] B) (Q : QuotientStackObj α₁ A),
        ((Functor.associator (E₁.equiv A).functor (E₂.equiv A).functor (stackPullback α₃ ψ)).trans
          ((Functor.isoWhiskerLeft (E₁.equiv A).functor (E₂.baseChangeIso ψ)).trans
            ((Functor.associator (E₁.equiv A).functor (stackPullback α₂ ψ)
                (E₂.equiv B).functor).symm.trans
              ((Functor.isoWhiskerRight (E₁.baseChangeIso ψ) (E₂.equiv B).functor).trans
                (Functor.associator (stackPullback α₁ ψ) (E₁.equiv B).functor
                  (E₂.equiv B).functor))))).hom.app Q =
          (E₂.baseChangeIso ψ).hom.app ((E₁.equiv A).functor.obj Q) ≫
            (E₂.equiv B).functor.map ((E₁.baseChangeIso ψ).hom.app Q) := fun ψ Q => by
      dsimp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
        Functor.associator_hom_app, Functor.associator_inv_app,
        Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
        Functor.whiskerLeft_app, Functor.whiskerRight_app]
      simp only [Category.id_comp, Category.comp_id]
    refine (hbc (ψ₂.comp ψ₁) P).trans ?_
    refine Eq.trans ?_
      (congrArg₂ (· ≫ ·) (congrArg (stackPullback α₃ ψ₂).map (hbc ψ₁ P).symm)
        (hbc ψ₂ ((stackPullback α₁ ψ₁).obj P)).symm)
    have h1 := E₁.baseChangeIso_comp ψ₁ ψ₂ P
    have h2 := E₂.baseChangeIso_comp ψ₁ ψ₂ ((E₁.equiv R₁).functor.obj P)
    have hnat := ((E₂.baseChangeIso ψ₂).hom.naturality ((E₁.baseChangeIso ψ₁).hom.app P)).symm
    change QuotientStackHom.mk _ _ _ _ = QuotientStackHom.mk _ _ _ _
    congr 1; funext T _ _ s p
    have ha1 := congrArg (fun η => η.app s)
      ((congrArg (E₂.equiv R₃).functor.map h1).trans ((E₂.equiv R₃).functor.map_comp _ _))
    have ha2 := congrArg (fun η => η.app s p) h2
    have han := congrArg (fun η => η.app s) hnat
    change (((E₂.equiv R₃).functor.map ((E₁.baseChangeIso (ψ₂.comp ψ₁)).hom.app P)).app s)
      (((E₂.baseChangeIso (ψ₂.comp ψ₁)).hom.app ((E₁.equiv R₁).functor.obj P)).app s p) = _
    rw [ha2, congrFun ha1]
    exact congrArg
      (((E₂.equiv R₃).functor.map ((E₁.baseChangeIso ψ₂).hom.app
        ((stackPullback α₁ ψ₁).obj P))).app s)
      (congrFun han
        (((E₂.baseChangeIso ψ₁).hom.app ((E₁.equiv R₁).functor.obj P)).app (s.comp ψ₂) p))

/-- A finite chain of unipotent split semidirect reductions `(G, ℂ^n, α) ⇝ (G', ℂ^{n'}, α')`. -/
inductive ReductionChain :
    ∀ {G G' : AffineAlgGroup} {n n' : ℕ}, AlgAction G n → AlgAction G' n' → Type 1
  | refl {G : AffineAlgGroup} {n : ℕ} (α : AlgAction G n) : ReductionChain α α
  | step {G G₁ : AffineAlgGroup} {n n₁ n₂ M : ℕ} {α : AlgAction G n}
      {α₁ : AlgAction G₁ n₁} {τ : LinearRep G₁ M}
      {α₂ : AlgAction (semidirectGroup τ) n₂}
      (prev : ReductionChain α α₁) (hτ : IsUpperUnipotent τ.mat)
      (sr : SplitSemidirectReduction α₁ τ α₂) : ReductionChain α α₂

/-- Every `ReductionChain` preserves unipotence of the acting group. -/
lemma ReductionChain.isUnipotent {G G' : AffineAlgGroup} {n n' : ℕ}
    {α : AlgAction G n} {α' : AlgAction G' n'} (rc : ReductionChain α α')
    (hG : IsUnipotent G) : IsUnipotent G' := by
  induction rc with
  | refl _ => exact hG
  | step _ hτ _ ih => exact isUnipotent_semidirectGroup _ ih hτ

/-- Every `ReductionChain` induces a `QuotientStackEquiv`. -/
noncomputable def ReductionChain.toQuotientStackEquiv {G G' : AffineAlgGroup} {n n' : ℕ}
    {α : AlgAction G n} {α' : AlgAction G' n'} (rc : ReductionChain α α') :
    QuotientStackEquiv α α' :=
  match rc with
  | .refl α => quotientStackEquivRefl α
  | .step prev _ sr =>
      quotientStackEquivTrans prev.toQuotientStackEquiv
        (SplitSemidirectReduction.toQuotientStackEquiv sr)

/-- Extend an action `α : AlgAction G n` to `ℂ^{n + 1}` by `z' = z + q(g; x)` given the `1`-cocycle
identities for `q`. -/
noncomputable def mkCoordExtAction {G : AffineAlgGroup} {n : ℕ} (α : AlgAction G n)
    (q : MvPolynomial (Fin n) G.O)
    (hq_one : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (x : Fin n → R),
      MvPolynomial.eval₂ (G.one R).toRingHom x q = 0)
    (hq_mul : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (x : Fin n → R),
      MvPolynomial.eval₂ (G.mul R g h).toRingHom x q =
        MvPolynomial.eval₂ h.toRingHom x q +
          MvPolynomial.eval₂ g.toRingHom (evalCoact α.coact h x) q) :
    AlgAction G (n + 1) where
  coact := Fin.snoc (fun i : Fin n => MvPolynomial.rename Fin.castSucc (α.coact i))
    (MvPolynomial.X (Fin.last n) + MvPolynomial.rename Fin.castSucc q)
  one_act R _ _ xz := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [evalCoact, Fin.snoc_last, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_rename]
      rw [hq_one, add_zero]
    · simp only [evalCoact, Fin.snoc_castSucc, MvPolynomial.eval₂_rename]
      exact congrFun (α.one_act R (xz ∘ Fin.castSucc)) j
  mul_act R _ _ g h xz := by
    have hinit : evalCoact
        (Fin.snoc (fun i : Fin n => MvPolynomial.rename Fin.castSucc (α.coact i))
          (MvPolynomial.X (Fin.last n) + MvPolynomial.rename Fin.castSucc q))
        h xz ∘ Fin.castSucc = evalCoact α.coact h (xz ∘ Fin.castSucc) := by
      funext j
      simp [evalCoact, Fin.snoc_castSucc, MvPolynomial.eval₂_rename]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [evalCoact, Fin.snoc_last, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_rename, hinit]
      rw [hq_mul, add_assoc]
    · simp only [evalCoact, Fin.snoc_castSucc, MvPolynomial.eval₂_rename, hinit]
      exact congrFun (α.mul_act R g h (xz ∘ Fin.castSucc)) j

/-- Pull back a `1`-cocycle `q ∈ G.O[x_1, …, x_n]` along a `SplitSemidirectReduction` to obtain a
`1`-cocycle `q' ∈ (G ⋉_τ 𝔾_a^M).O[y_1, …, y_{n'}]` and an extended `SplitSemidirectReduction` on
`ℂ^{n + 1} ← ℂ^{n' + 1}`. -/
noncomputable def extendStep {G : AffineAlgGroup} {n n' M : ℕ}
    {α : AlgAction G n} {τ : LinearRep G M} {α' : AlgAction (semidirectGroup τ) n'}
    (sr : SplitSemidirectReduction α τ α')
    (αExt : AlgAction G (n + 1)) (q : MvPolynomial (Fin n) G.O)
    (hinit : ∀ j : Fin n, αExt.coact j.castSucc = MvPolynomial.rename Fin.castSucc (α.coact j))
    (hlast : αExt.coact (Fin.last n) =
      MvPolynomial.X (Fin.last n) + MvPolynomial.rename Fin.castSucc q) :
    Σ' (q' : MvPolynomial (Fin n') (semidirectGroup τ).O)
       (α'Ext : AlgAction (semidirectGroup τ) (n' + 1)),
       (∀ j : Fin n', α'Ext.coact j.castSucc = MvPolynomial.rename Fin.castSucc (α'.coact j)) ∧
       (α'Ext.coact (Fin.last n') =
         MvPolynomial.X (Fin.last n') + MvPolynomial.rename Fin.castSucc q') ∧
       Nonempty (SplitSemidirectReduction αExt τ α'Ext) := by
  have hExt_act : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R)
      (xz : Fin (n + 1) → R),
      evalCoact αExt.coact g xz =
        Fin.snoc (evalCoact α.coact g (xz ∘ Fin.castSucc))
          (xz (Fin.last n) + MvPolynomial.eval₂ g.toRingHom (xz ∘ Fin.castSucc) q) := by
    intro R _ _ g xz; funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [evalCoact, hlast, MvPolynomial.eval₂_rename]
    · simp [evalCoact, hinit j, MvPolynomial.eval₂_rename]
  have hq_one : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (x : Fin n → R),
      MvPolynomial.eval₂ (G.one R).toRingHom x q = 0 := fun R _ _ x => by
    have h := congrFun (αExt.one_act R (Fin.snoc x 0)) (Fin.last n)
    rw [hExt_act] at h
    simpa [Fin.snoc_last, Fin.snoc_castSucc] using h
  have hq_mul : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (x : Fin n → R),
      MvPolynomial.eval₂ (G.mul R g h).toRingHom x q =
        MvPolynomial.eval₂ h.toRingHom x q +
          MvPolynomial.eval₂ g.toRingHom (evalCoact α.coact h x) q := fun R _ _ g h x => by
    have hm := congrFun (αExt.mul_act R g h (Fin.snoc x 0)) (Fin.last n)
    rw [hExt_act, hExt_act, hExt_act] at hm
    have hsc : (Fin.snoc x (0 : R) ∘ Fin.castSucc) = x := funext fun j => Fin.snoc_castSucc _ _ j
    have hsc2 : ∀ (u : Fin n → R) (z : R), (Fin.snoc u z ∘ Fin.castSucc) = u :=
      fun u z => funext fun j => Fin.snoc_castSucc _ _ j
    simpa [Fin.snoc_last, hsc, hsc2] using hm
  let cHom : G.O →+* MvPolynomial (Fin n') (semidirectGroup τ).O :=
    MvPolynomial.C.comp (MvPolynomial.C : G.O →+* MvPolynomial (Fin M) G.O)
  let q' : MvPolynomial (Fin n') (semidirectGroup τ).O :=
    MvPolynomial.eval₂ cHom
      (fun i : Fin n => MvPolynomial.map (algebraMap ℂ (semidirectGroup τ).O) (sr.projPoly i)) q
  have hq'_eval : ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (f : (semidirectGroup τ).O →ₐ[ℂ] R) (y : Fin n' → R),
      MvPolynomial.eval₂ f.toRingHom y q' =
        MvPolynomial.eval₂ (sdPtBase τ f).toRingHom (evalPolyMap sr.projPoly y) q := by
    intro R _ _ f y
    have hmap_eval : ∀ i : Fin n,
        MvPolynomial.eval₂ f.toRingHom y
          (MvPolynomial.map (algebraMap ℂ (semidirectGroup τ).O) (sr.projPoly i)) =
          evalPolyMap sr.projPoly y i := fun i => by
      rw [MvPolynomial.eval₂_map]
      have hcomp : f.toRingHom.comp (algebraMap ℂ (semidirectGroup τ).O) = algebraMap ℂ R :=
        RingHom.ext f.commutes
      rw [hcomp]; rfl
    suffices hgen : ∀ p : MvPolynomial (Fin n) G.O,
        MvPolynomial.eval₂ f.toRingHom y
          (MvPolynomial.eval₂ cHom
            (fun i : Fin n => MvPolynomial.map (algebraMap ℂ (semidirectGroup τ).O)
              (sr.projPoly i)) p) =
          MvPolynomial.eval₂ (sdPtBase τ f).toRingHom (evalPolyMap sr.projPoly y) p from
      hgen q
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
      exact MvPolynomial.eval₂_C f.toRingHom y (MvPolynomial.C a)
    | add u v hu hv =>
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, hu, hv]
    | mul_X u i hu =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hu, hmap_eval i]
  let α'Ext : AlgAction (semidirectGroup τ) (n' + 1) :=
    mkCoordExtAction α' q'
      (fun R _ _ y => by
        rw [hq'_eval, sdPtBase_one, hq_one])
      (fun R _ _ f₁ f₂ y => by
        rw [hq'_eval, hq'_eval, hq'_eval]
        have hb := sdPtBase_mul τ f₁ f₂
        have hpr : evalPolyMap sr.projPoly (evalCoact α'.coact f₂ y) =
            evalCoact α.coact (sdPtBase τ f₂) (evalPolyMap sr.projPoly y) := by
          conv_lhs => rw [← sdPt_base_vec τ f₂]
          exact sr.proj_act R _ _ y
        rw [hb, hpr, hq_mul])
  have hα'Ext_init : ∀ j : Fin n',
      α'Ext.coact j.castSucc = MvPolynomial.rename Fin.castSucc (α'.coact j) :=
    fun j => by dsimp only [α'Ext, mkCoordExtAction]; exact Fin.snoc_castSucc _ _ j
  have hα'Ext_last : α'Ext.coact (Fin.last n') =
      MvPolynomial.X (Fin.last n') + MvPolynomial.rename Fin.castSucc q' :=
    by dsimp only [α'Ext, mkCoordExtAction]; exact Fin.snoc_last _ _
  have hα'Ext_act : ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (f : (semidirectGroup τ).O →ₐ[ℂ] R) (yz : Fin (n' + 1) → R),
      evalCoact α'Ext.coact f yz =
        Fin.snoc (evalCoact α'.coact f (yz ∘ Fin.castSucc))
          (yz (Fin.last n') +
            MvPolynomial.eval₂ (sdPtBase τ f).toRingHom
              (evalPolyMap sr.projPoly (yz ∘ Fin.castSucc)) q) := by
    intro R _ _ f yz; funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [evalCoact, hα'Ext_last, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_rename, Fin.snoc_last]
      congr 1; exact hq'_eval R f (yz ∘ Fin.castSucc)
    · simp [evalCoact, hα'Ext_init j, MvPolynomial.eval₂_rename]
  let projExt : Fin (n + 1) → MvPolynomial (Fin (n' + 1)) ℂ :=
    Fin.snoc (fun i : Fin n => MvPolynomial.rename Fin.castSucc (sr.projPoly i))
      (MvPolynomial.X (Fin.last n'))
  have hprojExt : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (yz : Fin (n' + 1) → R),
      evalPolyMap projExt yz =
        Fin.snoc (evalPolyMap sr.projPoly (yz ∘ Fin.castSucc)) (yz (Fin.last n')) := by
    intro R _ _ yz; funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [evalPolyMap, projExt]
    · simp [evalPolyMap, projExt, MvPolynomial.eval₂_rename]
  have hsc_snoc : ∀ {A : Type} {k : ℕ} (u : Fin k → A) (z : A),
      (Fin.snoc u z : Fin (k + 1) → A) ∘ Fin.castSucc = u :=
    fun u z => funext fun j => Fin.snoc_castSucc _ _ j
  refine ⟨q', α'Ext, hα'Ext_init, hα'Ext_last, ⟨{
    projPoly := projExt
    proj_act := fun R _ _ g e yz => by
      rw [hα'Ext_act, hprojExt, hprojExt, hExt_act]
      simp only [hsc_snoc, Fin.snoc_last, sdPtBase_mk τ, sr.proj_act]
    sect := fun xz => Fin.snoc (sr.sect (xz ∘ Fin.castSucc)) (xz (Fin.last n))
    sect_map := fun φ xz => by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]
        exact congrFun (sr.sect_map φ (xz ∘ Fin.castSucc)) j
    proj_sect := fun R _ _ xz => by
      rw [hprojExt]
      simp only [hsc_snoc, Fin.snoc_last, sr.proj_sect]
      funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
    divN := fun yz => sr.divN (yz ∘ Fin.castSucc)
    divN_map := fun φ yz => sr.divN_map φ (yz ∘ Fin.castSucc)
    act_divN := fun R _ _ yz => by
      rw [hprojExt, hα'Ext_act]
      simp only [hsc_snoc, Fin.snoc_last, sdPtBase_mk τ, sr.proj_sect, hq_one, add_zero, sr.act_divN]
      funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
    divN_act_sect := fun R _ _ e xz => by
      rw [hα'Ext_act]
      simp only [hsc_snoc, sr.divN_act_sect] }⟩⟩

/-- Extend an entire `ReductionChain α₀ α₁` by an additional triangular coordinate
`x_{n + 1}' = x_{n + 1} + q(g; x_1, …, x_n)`. -/
lemma extendChain {G₀ G₁ : AffineAlgGroup} {n₀ n₁ : ℕ}
    {α₀ : AlgAction G₀ n₀} {α₁ : AlgAction G₁ n₁}
    (rc : ReductionChain α₀ α₁)
    (α₀Ext : AlgAction G₀ (n₀ + 1)) (q₀ : MvPolynomial (Fin n₀) G₀.O)
    (hinit : ∀ j : Fin n₀, α₀Ext.coact j.castSucc = MvPolynomial.rename Fin.castSucc (α₀.coact j))
    (hlast : α₀Ext.coact (Fin.last n₀) =
      MvPolynomial.X (Fin.last n₀) + MvPolynomial.rename Fin.castSucc q₀) :
    ∃ (q₁ : MvPolynomial (Fin n₁) G₁.O) (α₁Ext : AlgAction G₁ (n₁ + 1)),
      (∀ j : Fin n₁, α₁Ext.coact j.castSucc = MvPolynomial.rename Fin.castSucc (α₁.coact j)) ∧
      (α₁Ext.coact (Fin.last n₁) =
        MvPolynomial.X (Fin.last n₁) + MvPolynomial.rename Fin.castSucc q₁) ∧
      Nonempty (ReductionChain α₀Ext α₁Ext) := by
  induction rc with
  | refl _ => exact ⟨q₀, α₀Ext, hinit, hlast, ⟨ReductionChain.refl α₀Ext⟩⟩
  | step _ hτ sr ih =>
    obtain ⟨qMid, αMidExt, hMidInit, hMidLast, ⟨rcMid⟩⟩ := ih α₀Ext q₀ hinit hlast
    obtain ⟨q₂, α₂Ext, h2Init, h2Last, ⟨srExt⟩⟩ :=
      extendStep sr αMidExt qMid hMidInit hMidLast
    exact ⟨q₂, α₂Ext, h2Init, h2Last, ⟨ReductionChain.step rcMid hτ srExt⟩⟩

/-! ### Part 3: Truncated Tensor-Word Algebra & Symmetric Polynomial Section (Core Engine!) -/

/-- Words of length `≤ d` over the alphabet `Fin m`. -/
abbrev Word (m d : ℕ) : Type := Σ k : Fin (d + 1), Fin k.1 → Fin m

/-- Nonempty words of length `1 ≤ k ≤ d` over `Fin m`. -/
abbrev PWord (m d : ℕ) : Type := {w : Word m d // 0 < w.1.1}

/-- The empty word of length `0`. -/
def emptyWord (m d : ℕ) : Word m d := ⟨⟨0, Nat.zero_lt_succ d⟩, Fin.elim0⟩

/-- Append a letter `j : Fin m` to the end of a word `K` of length `k < d`. -/
def snocWord {m d : ℕ} (K : Word m d) (hK : K.1.1 < d) (j : Fin m) : Word m d :=
  ⟨⟨K.1.1 + 1, Nat.succ_lt_succ hK⟩, Fin.snoc K.2 j⟩

lemma snocWord_pos {m d : ℕ} (K : Word m d) (hK : K.1.1 < d) (j : Fin m) :
    0 < (snocWord K hK j).1.1 :=
  Nat.succ_pos K.1.1

/-- Prefix (all letters except last) of a nonempty word `I : PWord m d`. -/
def initWord {m d : ℕ} (I : PWord m d) : Word m d :=
  ⟨⟨I.1.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) I.1.1.2⟩,
   fun r => I.1.2 ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le _ _)⟩⟩

lemma initWord_lt {m d : ℕ} (I : PWord m d) : (initWord I).1.1 < d := by
  change I.1.1.1 - 1 < d
  have h1 : I.1.1.1 ≤ d := Nat.lt_succ_iff.mp I.1.1.2
  have h2 : 0 < I.1.1.1 := I.2
  omega

/-- Last letter of a nonempty word `I : PWord m d`. -/
def lastLetter {m d : ℕ} (I : PWord m d) : Fin m :=
  I.1.2 ⟨I.1.1.1 - 1, Nat.sub_lt I.2 Nat.one_pos⟩

/-- Every nonempty word decomposes uniquely as `snocWord (initWord I) (initWord_lt I) (lastLetter I)`. -/
lemma snocWord_init_last {m d : ℕ} (I : PWord m d) :
    snocWord (initWord I) (initWord_lt I) (lastLetter I) = I.1 := by
  rcases I with ⟨⟨⟨k, hk⟩, f⟩, hpos⟩
  cases k with
  | zero => exact absurd hpos (lt_irrefl 0)
  | succ k' =>
    dsimp [snocWord, initWord, lastLetter]
    congr 1
    ext r
    simp only [Fin.snoc]
    split_ifs with hr
    · rfl
    · have heq : (⟨k', by omega⟩ : Fin (k' + 1)) = r := Fin.ext (by dsimp; omega)
      exact congrArg (fun x : Fin m => x.1) (congrArg f heq)

lemma initWord_snoc {m d : ℕ} (K : Word m d) (hK : K.1.1 < d) (j : Fin m) :
    initWord ⟨snocWord K hK j, snocWord_pos K hK j⟩ = K := by
  rcases K with ⟨⟨k, hk⟩, f⟩
  dsimp [initWord, snocWord]
  congr 1
  ext r
  simp [Fin.snoc, r.2]

lemma lastLetter_snoc {m d : ℕ} (K : Word m d) (hK : K.1.1 < d) (j : Fin m) :
    lastLetter ⟨snocWord K hK j, snocWord_pos K hK j⟩ = j := by
  rcases K with ⟨⟨k, hk⟩, f⟩
  dsimp [lastLetter, snocWord]
  simp [Fin.snoc]

/-- Strict lexicographic order on tuples `Fin k → Fin m`. -/
def tupleLt {m : ℕ} : ∀ {k : ℕ}, (Fin k → Fin m) → (Fin k → Fin m) → Prop
  | 0, _, _ => False
  | _ + 1, f, g => f 0 < g 0 ∨ (f 0 = g 0 ∧ tupleLt (fun r => f r.succ) (fun r => g r.succ))

lemma tupleLt_irrefl {m : ℕ} : ∀ {k : ℕ} (f : Fin k → Fin m), ¬ tupleLt f f
  | 0, _, h => h
  | _ + 1, f, h => by
    rcases h with hlt | ⟨_, hrest⟩
    · exact lt_irrefl (f 0) hlt
    · exact tupleLt_irrefl (fun r => f r.succ) hrest

lemma tupleLt_trans {m : ℕ} :
    ∀ {k : ℕ} {f g h : Fin k → Fin m}, tupleLt f g → tupleLt g h → tupleLt f h
  | 0, _, _, _, hfg, _ => hfg
  | _ + 1, _, _, _, hfg, hgh => by
    rcases hfg with h1 | ⟨e1, r1⟩ <;> rcases hgh with h2 | ⟨e2, r2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h1.trans_eq e2)
    · exact Or.inl (e1.trans_lt h2)
    · exact Or.inr ⟨e1.trans e2, tupleLt_trans r1 r2⟩

lemma tupleLt_trichotomy {m : ℕ} :
    ∀ {k : ℕ} (f g : Fin k → Fin m), tupleLt f g ∨ f = g ∨ tupleLt g f
  | 0, f, g => Or.inr (Or.inl (funext fun r => Fin.elim0 r))
  | _ + 1, f, g => by
    rcases lt_trichotomy (f 0) (g 0) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases tupleLt_trichotomy (fun r => f r.succ) (fun r => g r.succ) with h1 | h2 | h3
      · exact Or.inl (Or.inr ⟨heq, h1⟩)
      · refine Or.inr (Or.inl (funext fun r => Fin.cases heq (congrFun h2) r))
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h3⟩))
    · exact Or.inr (Or.inr (Or.inl hgt))

/-- Descending strict total order on `Word m d`: `wordDesc I K` iff `K` has strictly smaller length
than `I`, or equal length and `tupleLt K.2 I.2`. Under this order, `I` precedes `K` whenever
`e_K` appears in `ρ(g)(e_I)` (with `K ≠ I`), making both `ρ_push` and `τ` strictly triangular! -/
def wordDesc {m d : ℕ} (I K : Word m d) : Prop :=
  K.1.1 < I.1.1 ∨ ∃ h : K.1 = I.1, tupleLt (fun r => K.2 (r.cast (congrArg Fin.val h.symm))) I.2

lemma wordDesc_irrefl {m d : ℕ} (I : Word m d) : ¬ wordDesc I I := by
  rintro (hlt | ⟨_, ht⟩)
  · exact lt_irrefl _ hlt
  · exact tupleLt_irrefl I.2 ht

lemma wordDesc_trans {m d : ℕ} {I J K : Word m d} (h1 : wordDesc I J) (h2 : wordDesc J K) :
    wordDesc I K := by
  rcases I with ⟨kI, fI⟩; rcases J with ⟨kJ, fJ⟩; rcases K with ⟨kK, fK⟩
  rcases h1 with hlt1 | ⟨e1, t1⟩ <;> rcases h2 with hlt2 | ⟨e2, t2⟩
  · exact Or.inl (lt_trans hlt2 hlt1)
  · dsimp only at e2 hlt1; exact Or.inl (e2 ▸ hlt1)
  · dsimp only at e1 hlt2; exact Or.inl (e1.symm ▸ hlt2)
  · dsimp only at e1 e2 t1 t2; cases e1; cases e2; exact Or.inr ⟨rfl, tupleLt_trans t2 t1⟩

lemma wordDesc_total {m d : ℕ} (I K : Word m d) : wordDesc I K ∨ I = K ∨ wordDesc K I := by
  rcases I with ⟨kI, fI⟩; rcases K with ⟨kK, fK⟩
  rcases lt_trichotomy kK.1 kI.1 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have hk : kK = kI := Fin.ext heq
    subst hk
    rcases tupleLt_trichotomy fK fI with t1 | t2 | t3
    · exact Or.inl (Or.inr ⟨rfl, t1⟩)
    · subst t2; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, t3⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Any finite type with a strict total order admits an order-preserving equivalence from `Fin N`. -/
noncomputable def equivFinOfStrictTotal {α : Type} [Fintype α] (r : α → α → Prop)
    (hirr : ∀ a, ¬ r a a) (htr : ∀ {a b c}, r a b → r b c → r a c)
    (htot : ∀ a b, r a b ∨ a = b ∨ r b a) :
    {e : Fin (Fintype.card α) ≃ α // ∀ i j : Fin (Fintype.card α), i < j ↔ r (e i) (e j)} := by
  classical
  let lo : LinearOrder α :=
    { le := fun a b => r a b ∨ a = b
      lt := r
      le_refl := fun a => Or.inr rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with h1 | rfl
        · rcases hbc with h2 | rfl
          · exact Or.inl (htr h1 h2)
          · exact Or.inl h1
        · exact hbc
      lt_iff_le_not_ge := fun a b =>
        ⟨fun h => ⟨Or.inl h, fun hba => by
          rcases hba with h2 | heq
          · exact hirr a (htr h h2)
          · exact hirr a (heq ▸ h)⟩,
         fun ⟨hab, hnba⟩ => hab.resolve_right fun he => hnba (Or.inr he.symm)⟩
      le_antisymm := fun a b hab hba => by
        rcases hab with h1 | rfl
        · rcases hba with h2 | rfl
          · exact absurd (htr h1 h2) (hirr a)
          · rfl
        · rfl
      le_total := fun a b => by
        rcases htot a b with h1 | rfl | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl h2)
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq α
      toDecidableLT := Classical.decRel r }
  let oe : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  exact ⟨oe.toEquiv, fun i j => oe.lt_iff_lt.symm⟩

/-! ### Truncated tensor representation `rhoCoeff` for affine-unitriangular maps -/

/-- Recursive word-matrix coefficient `[e_K in ρ(a, L)(e_I)]` of the algebra endomorphism
`ρ(a, L)` of `T(k^m)` sending `e_j ↦ a_j · 1 + ∑_p L_{j, p} e_p`, for general lists of letters. -/
def rhoList {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (L : Fin m → Fin m → A) :
    List (Fin m) → List (Fin m) → A
  | [], [] => 1
  | [], _ :: _ => 0
  | j :: js, [] => a j * rhoList a L js []
  | j :: js, p :: ps => a j * rhoList a L js (p :: ps) + L j p * rhoList a L js ps

/-- Convert a word `I : Word m d` to `List (Fin m)` of length `I.1.1`. -/
def wordToList {m d : ℕ} (I : Word m d) : List (Fin m) := List.ofFn I.2

lemma wordToList_injective {m d : ℕ} : Function.Injective (@wordToList m d) := by
  rintro ⟨⟨k₁, hk₁⟩, f₁⟩ ⟨⟨k₂, hk₂⟩, f₂⟩ h
  have hlen : k₁ = k₂ := by
    have := congrArg List.length h
    simpa [wordToList] using this
  subst hlen
  congr 1
  exact List.ofFn_injective h

lemma map_rhoList {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {m : ℕ}
    (a : Fin m → A) (L : Fin m → Fin m → A) :
    ∀ (u v : List (Fin m)),
      φ (rhoList a L u v) = rhoList (fun j => φ (a j)) (fun j p => φ (L j p)) u v
  | [], [] => map_one φ
  | [], _ :: _ => map_zero φ
  | j :: js, [] => by simp only [rhoList, map_mul, map_rhoList φ a L js []]
  | j :: js, p :: ps => by
    simp only [rhoList, map_add, map_mul, map_rhoList φ a L js (p :: ps), map_rhoList φ a L js ps]

lemma rhoList_len_gt {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (L : Fin m → Fin m → A) :
    ∀ (u v : List (Fin m)), u.length < v.length → rhoList a L u v = 0
  | [], _ :: _, _ => rfl
  | j :: js, p :: ps, h => by
    simp only [List.length_cons] at h
    have h1 : js.length < (p :: ps).length := by simp only [List.length_cons]; omega
    have h2 : js.length < ps.length := by omega
    simp only [rhoList, rhoList_len_gt a L js (p :: ps) h1,
      rhoList_len_gt a L js ps h2, mul_zero, add_zero]

lemma rhoList_id {A : Type} [CommRing A] {m : ℕ} [DecidableEq (Fin m)] :
    ∀ (u v : List (Fin m)),
      rhoList (0 : Fin m → A) (fun j p : Fin m => if j = p then 1 else 0) u v =
        if u = v then 1 else 0
  | [], [] => by simp [rhoList]
  | [], _ :: _ => by simp [rhoList]
  | j :: js, [] => by simp [rhoList]
  | j :: js, p :: ps => by
    simp only [rhoList, Pi.zero_apply, zero_mul, zero_add, rhoList_id js ps, List.cons.injEq]
    by_cases hjp : j = p <;> by_cases hjs : js = ps <;> simp [hjp, hjs]

/-- Unitriangularity of `rhoList`: when `L` is lower-unitriangular (`L j j = 1` and `L j p = 0` for
`j < p`), `rhoList a L u u = 1` and `rhoList a L u v ≠ 0` implies `v.length < u.length`, or
`v.length = u.length` and `v ≤_lex u`. -/
lemma rhoList_diag {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (L : Fin m → Fin m → A)
    (hdiag : ∀ j, L j j = 1) :
    ∀ u : List (Fin m), rhoList a L u u = 1
  | [] => rfl
  | j :: js => by
    simp only [rhoList, rhoList_len_gt a L js (j :: js) (Nat.lt_succ_self _),
      hdiag j, rhoList_diag a L hdiag js, mul_zero, zero_add, mul_one]

lemma rhoList_same_len_eq {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (L : Fin m → Fin m → A) :
    ∀ {u v : List (Fin m)}, u.length = v.length →
      rhoList a L u v = match u, v with
        | [], [] => 1
        | j :: js, p :: ps => L j p * rhoList a L js ps
        | _, _ => 0
  | [], [], _ => rfl
  | j :: js, p :: ps, h => by
    simp only [List.length_cons] at h
    have h1 : js.length < (p :: ps).length := by simp only [List.length_cons]; omega
    simp only [rhoList, rhoList_len_gt a L js (p :: ps) h1, mul_zero, zero_add]

lemma rhoList_tri {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (L : Fin m → Fin m → A)
    (htri : ∀ j p : Fin m, j < p → L j p = 0) :
    ∀ {k : ℕ} (f g : Fin k → Fin m),
      rhoList a L (List.ofFn f) (List.ofFn g) ≠ 0 → g = f ∨ tupleLt g f
  | 0, f, g, _ => Or.inl (funext fun r => Fin.elim0 r)
  | k + 1, f, g, hne => by
    rw [List.ofFn_succ, List.ofFn_succ,
      rhoList_same_len_eq a L (by simp)] at hne
    dsimp only at hne
    have hL : L (f 0) (g 0) ≠ 0 := left_ne_zero_of_mul hne
    have hr : rhoList a L (List.ofFn fun r => f r.succ) (List.ofFn fun r => g r.succ) ≠ 0 :=
      right_ne_zero_of_mul hne
    rcases lt_trichotomy (g 0) (f 0) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases rhoList_tri a L htri (fun r => f r.succ) (fun r => g r.succ) hr with he | ht
      · exact Or.inl (funext fun r => Fin.cases heq (congrFun he) r)
      · exact Or.inr (Or.inr ⟨heq, ht⟩)
    · exact absurd (htri (f 0) (g 0) hgt) hL

/-- Multiplicativity of `rhoList` under affine composition `(a₁, L₁) ∘ (a₂, L₂) =
(a₁ + L₁ a₂, L₁ L₂)` (note contravariant order: `rho((g*h)⁻¹) = rho(h⁻¹ * g⁻¹)`):
`∑_{w : Word m d} rhoList a₂ L₂ u w * rhoList a₁ L₁ w v = rhoList (a₂ + L₂ a₁) (L₂ L₁) u v`! -/
lemma rhoList_comp {A : Type} [CommRing A] {m : ℕ}
    (a₁ a₂ : Fin m → A) (L₁ L₂ : Fin m → Fin m → A) :
    ∀ (d : ℕ) (u v : List (Fin m)), u.length ≤ d →
      (∑ w : Word m d, rhoList a₂ L₂ u (wordToList w) * rhoList a₁ L₁ (wordToList w) v) =
        rhoList (fun j => a₂ j + ∑ q : Fin m, L₂ j q * a₁ q)
          (fun j p => ∑ q : Fin m, L₂ j q * L₁ q p) u v := by
  -- Helper splitting `∑ w : Word m (d' + 1)` into `w = []` plus `∑ q : Fin m, ∑ w' : Word m d', q :: w'`.
  have sumSplit : ∀ (d' : ℕ) (F : List (Fin m) → A),
      (∑ w : Word m (d' + 1), F (wordToList w)) =
        F [] + ∑ q : Fin m, ∑ w' : Word m d', F (q :: wordToList w') := fun d' F => by
    rw [Fintype.sum_sigma, Fin.sum_univ_succ]
    congr 1
    · exact Fintype.sum_unique (fun x : Fin 0 → Fin m => F (wordToList ⟨0, x⟩))
    · calc ∑ i : Fin (d' + 1), ∑ x : Fin i.succ.1 → Fin m, F (List.ofFn x)
          = ∑ i : Fin (d' + 1), ∑ q : Fin m, ∑ x' : Fin i.1 → Fin m, F (q :: List.ofFn x') := by
              refine Finset.sum_congr rfl fun i _ => ?_
              let e : (Fin m × (Fin i.1 → Fin m)) ≃ (Fin (i.1 + 1) → Fin m) :=
                { toFun := fun p => Fin.cons p.1 p.2
                  invFun := fun f => (f 0, Fin.tail f)
                  left_inv := fun ⟨q, x'⟩ => by ext <;> simp
                  right_inv := fun f => Fin.cons_self_tail f }
              have he : (∑ x : Fin (i.1 + 1) → Fin m, F (List.ofFn x)) =
                  ∑ p : Fin m × (Fin i.1 → Fin m), F (List.ofFn (e p)) :=
                (Equiv.sum_comp e (fun x : Fin (i.1 + 1) → Fin m => F (List.ofFn x))).symm
              change (∑ x : Fin (i.1 + 1) → Fin m, F (List.ofFn x)) = _
              rw [he, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x' _ => ?_
              simp [e, List.ofFn_succ]
        _ = ∑ q : Fin m, ∑ w' : Word m d', F (q :: wordToList w') := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ =>
                (Fintype.sum_sigma (fun w' : Word m d' => F (q :: wordToList w'))).symm
  intro d
  induction d with
  | zero =>
    intro u v hu
    cases u with
    | nil =>
      have hsub : Unique (Word m 0) :=
        { default := emptyWord m 0
          uniq := fun ⟨⟨k, hk⟩, f⟩ => by
            have hk0 : k = 0 := by omega
            subst hk0; congr 1; ext r; exact Fin.elim0 r }
      rw [Fintype.sum_eq_single (emptyWord m 0) (fun w hw => absurd (Subsingleton.elim w _) hw)]
      have hd : wordToList (emptyWord m 0) = [] := rfl
      rw [hd]
      cases v <;> simp [rhoList]
    | cons _ _ => simp at hu
  | succ d' ih =>
    intro u v hu
    cases u with
    | nil =>
      rw [sumSplit d' (fun l => rhoList a₂ L₂ [] l * rhoList a₁ L₁ l v)]
      simp only [rhoList, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
      cases v <;> simp [rhoList]
    | cons j js =>
      have hjs : js.length ≤ d' := Nat.le_of_succ_le_succ hu
      rw [sumSplit d' (fun l => rhoList a₂ L₂ (j :: js) l * rhoList a₁ L₁ l v)]
      have h_ih : ∀ v' : List (Fin m),
          (∑ w' : Word m d', rhoList a₂ L₂ js (wordToList w') *
            rhoList a₁ L₁ (wordToList w') v') =
          rhoList (fun i => a₂ i + ∑ q : Fin m, L₂ i q * a₁ q)
            (fun i p => ∑ q : Fin m, L₂ i q * L₁ q p) js v' :=
        fun v' => ih js v' hjs
      have hsum_nil : (∑ w' : Word m d',
          rhoList a₂ L₂ js (wordToList w') * rhoList a₁ L₁ (wordToList w') v) =
          rhoList a₂ L₂ js [] * rhoList a₁ L₁ [] v +
            ∑ q : Fin m, ∑ w' : Word m d',
              rhoList a₂ L₂ js (q :: wordToList w') * rhoList a₁ L₁ (q :: wordToList w') v := by
        cases d' with
        | zero =>
          have hjs0 : js = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hjs)
          subst hjs0
          have hsub : Unique (Word m 0) :=
            { default := emptyWord m 0
              uniq := fun ⟨⟨k, hk⟩, f⟩ => by
                have hk0 : k = 0 := by omega
                subst hk0; congr 1; ext r; exact Fin.elim0 r }
          rw [Fintype.sum_eq_single (emptyWord m 0) (fun w hw => absurd (Subsingleton.elim w _) hw)]
          have hd : wordToList (emptyWord m 0) = [] := rfl
          rw [hd]; simp [rhoList]
        | succ d'' =>
          rw [sumSplit d'' (fun l => rhoList a₂ L₂ js l * rhoList a₁ L₁ l v)]
          refine congrArg (rhoList a₂ L₂ js [] * rhoList a₁ L₁ [] v + ·)
            (Finset.sum_congr rfl fun q _ => ?_)
          -- Terms with `|w'| = d'' + 1` have `|q :: w'| = d'' + 2 > |js|`, hence vanish.
          have hlen_le : ∀ w' : Word m (d'' + 1), d'' + 1 ≤ w'.1.1 →
              rhoList a₂ L₂ js (q :: wordToList w') = 0 := fun w' hw =>
            rhoList_len_gt a₂ L₂ js (q :: wordToList w') (by
              simp only [wordToList, List.length_cons, List.length_ofFn]; omega)
          rw [Fintype.sum_sigma, Fintype.sum_sigma]
          symm; rw [Fin.sum_univ_castSucc (n := d'' + 1)]
          exact add_eq_left.mpr (Finset.sum_eq_zero fun x _ => by
            exact (congrArg (· * _) (hlen_le ⟨Fin.last (d'' + 1), x⟩ le_rfl)).trans (zero_mul _))
      cases v with
      | nil =>
        simp only [rhoList]
        calc a₂ j * rhoList a₂ L₂ js [] * 1 +
              ∑ q : Fin m, ∑ w' : Word m d',
                (a₂ j * rhoList a₂ L₂ js (q :: wordToList w') +
                  L₂ j q * rhoList a₂ L₂ js (wordToList w')) *
                  (a₁ q * rhoList a₁ L₁ (wordToList w') [])
            = a₂ j * (rhoList a₂ L₂ js [] * rhoList a₁ L₁ [] [] +
                ∑ q : Fin m, ∑ w' : Word m d',
                  rhoList a₂ L₂ js (q :: wordToList w') *
                    rhoList a₁ L₁ (q :: wordToList w') []) +
              ∑ q : Fin m, L₂ j q * a₁ q *
                (∑ w' : Word m d', rhoList a₂ L₂ js (wordToList w') *
                  rhoList a₁ L₁ (wordToList w') []) := by
              simp only [rhoList, mul_one, add_mul, Finset.sum_add_distrib, mul_add,
                Finset.mul_sum, add_assoc]
              refine congrArg (a₂ j * rhoList a₂ L₂ js [] + ·) (congrArg₂ (· + ·) ?_ ?_)
              · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w' _ => by ring
              · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w' _ => by ring
          _ = (a₂ j + ∑ q : Fin m, L₂ j q * a₁ q) *
                rhoList (fun i => a₂ i + ∑ q : Fin m, L₂ i q * a₁ q)
                  (fun i p => ∑ q : Fin m, L₂ i q * L₁ q p) js [] := by
              rw [← hsum_nil]
              simp only [h_ih []]
              rw [add_mul, Finset.sum_mul]
      | cons p ps =>
        simp only [rhoList]
        calc a₂ j * rhoList a₂ L₂ js [] * 0 +
              ∑ q : Fin m, ∑ w' : Word m d',
                (a₂ j * rhoList a₂ L₂ js (q :: wordToList w') +
                  L₂ j q * rhoList a₂ L₂ js (wordToList w')) *
                  (a₁ q * rhoList a₁ L₁ (wordToList w') (p :: ps) +
                    L₁ q p * rhoList a₁ L₁ (wordToList w') ps)
            = a₂ j * (rhoList a₂ L₂ js [] * rhoList a₁ L₁ [] (p :: ps) +
                ∑ q : Fin m, ∑ w' : Word m d',
                  rhoList a₂ L₂ js (q :: wordToList w') *
                    rhoList a₁ L₁ (q :: wordToList w') (p :: ps)) +
              (∑ q : Fin m, L₂ j q * a₁ q *
                (∑ w' : Word m d', rhoList a₂ L₂ js (wordToList w') *
                  rhoList a₁ L₁ (wordToList w') (p :: ps))) +
              (∑ q : Fin m, L₂ j q * L₁ q p *
                (∑ w' : Word m d', rhoList a₂ L₂ js (wordToList w') *
                  rhoList a₁ L₁ (wordToList w') ps)) := by
              simp only [rhoList, mul_zero, zero_add]
              calc ∑ q : Fin m, ∑ w' : Word m d',
                    (a₂ j * rhoList a₂ L₂ js (q :: wordToList w') +
                      L₂ j q * rhoList a₂ L₂ js (wordToList w')) *
                      (a₁ q * rhoList a₁ L₁ (wordToList w') (p :: ps) +
                        L₁ q p * rhoList a₁ L₁ (wordToList w') ps)
                  = ∑ q : Fin m, ∑ w' : Word m d',
                      ((a₂ j * (rhoList a₂ L₂ js (q :: wordToList w') *
                        (a₁ q * rhoList a₁ L₁ (wordToList w') (p :: ps) +
                          L₁ q p * rhoList a₁ L₁ (wordToList w') ps))) +
                       (L₂ j q * a₁ q * (rhoList a₂ L₂ js (wordToList w') *
                          rhoList a₁ L₁ (wordToList w') (p :: ps)) +
                        L₂ j q * L₁ q p * (rhoList a₂ L₂ js (wordToList w') *
                          rhoList a₁ L₁ (wordToList w') ps))) :=
                    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w' _ => by ring
                _ = _ := by
                    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
          _ = _ := by
              rw [← hsum_nil]
              simp only [h_ih (p :: ps), h_ih ps]
              rw [add_mul, Finset.sum_mul, Finset.sum_mul]

/-- Evaluation identity: `∑_{K : Word m d} rhoList a L u K * ∏_{r ∈ K} z_r = ∏_{j ∈ u} (a_j + ∑_p L_{j,p} z_p)`. -/
lemma rhoList_eval {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (L : Fin m → Fin m → A)
    (z : Fin m → A) :
    ∀ (d : ℕ) (u : List (Fin m)), u.length ≤ d →
      (∑ K : Word m d, rhoList a L u (wordToList K) * ((wordToList K).map z).prod) =
        ((u.map fun j => a j + ∑ p : Fin m, L j p * z p).prod) := by
  have sumSplit : ∀ (d' : ℕ) (F : List (Fin m) → A),
      (∑ w : Word m (d' + 1), F (wordToList w)) =
        F [] + ∑ p : Fin m, ∑ w' : Word m d', F (p :: wordToList w') := fun d' F => by
    rw [Fintype.sum_sigma, Fin.sum_univ_succ]
    congr 1
    · exact Fintype.sum_unique (fun x : Fin 0 → Fin m => F (wordToList ⟨0, x⟩))
    · calc ∑ i : Fin (d' + 1), ∑ x : Fin i.succ.1 → Fin m, F (List.ofFn x)
          = ∑ i : Fin (d' + 1), ∑ p : Fin m, ∑ x' : Fin i.1 → Fin m, F (p :: List.ofFn x') := by
              refine Finset.sum_congr rfl fun i _ => ?_
              let e : (Fin m × (Fin i.1 → Fin m)) ≃ (Fin (i.1 + 1) → Fin m) :=
                { toFun := fun q => Fin.cons q.1 q.2
                  invFun := fun f => (f 0, Fin.tail f)
                  left_inv := fun ⟨q, x'⟩ => by ext <;> simp
                  right_inv := fun f => Fin.cons_self_tail f }
              have he : (∑ x : Fin (i.1 + 1) → Fin m, F (List.ofFn x)) =
                  ∑ p : Fin m × (Fin i.1 → Fin m), F (List.ofFn (e p)) :=
                (Equiv.sum_comp e (fun x : Fin (i.1 + 1) → Fin m => F (List.ofFn x))).symm
              change (∑ x : Fin (i.1 + 1) → Fin m, F (List.ofFn x)) = _
              rw [he, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x' _ => ?_
              simp [e, List.ofFn_succ]
        _ = _ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ =>
                (Fintype.sum_sigma (fun w' : Word m d' => F (p :: wordToList w'))).symm
  intro d
  induction d with
  | zero =>
    intro u hu
    cases u with
    | nil =>
      have _ : Unique (Word m 0) :=
        { default := emptyWord m 0
          uniq := fun ⟨⟨k, _⟩, _⟩ => by
            have hk0 : k = 0 := by omega
            subst hk0; congr 1; ext r; exact Fin.elim0 r }
      rw [Fintype.sum_eq_single (emptyWord m 0) (fun w hw => absurd (Subsingleton.elim w _) hw)]
      have hd : wordToList (emptyWord m 0) = [] := rfl
      rw [hd]; simp [rhoList]
    | cons _ _ => simp at hu
  | succ d' ih =>
    intro u hu
    cases u with
    | nil =>
      rw [sumSplit d' (fun l => rhoList a L [] l * (l.map z).prod)]; simp [rhoList]
    | cons j js =>
      have hjs : js.length ≤ d' := Nat.le_of_succ_le_succ hu
      rw [sumSplit d' (fun l => rhoList a L (j :: js) l * (l.map z).prod)]
      have htail : (rhoList a L js [] * 1 +
          ∑ p : Fin m, ∑ K' : Word m d',
            rhoList a L js (p :: wordToList K') * (z p * ((wordToList K').map z).prod)) =
          ((js.map fun i => a i + ∑ p : Fin m, L i p * z p).prod) := by
        rw [← ih js hjs]
        cases d' with
        | zero =>
          have hjs0 : js = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hjs)
          subst hjs0
          have _ : Unique (Word m 0) :=
            { default := emptyWord m 0
              uniq := fun ⟨⟨k, _⟩, _⟩ => by
                have hk0 : k = 0 := by omega
                subst hk0; congr 1; ext r; exact Fin.elim0 r }
          rw [Fintype.sum_eq_single (emptyWord m 0) (fun w hw => absurd (Subsingleton.elim w _) hw)]
          have hd : wordToList (emptyWord m 0) = [] := rfl
          rw [hd]; simp [rhoList]
        | succ d'' =>
          rw [sumSplit d'' (fun l => rhoList a L js l * (l.map z).prod)]
          simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons]
          refine congrArg (rhoList a L js [] * 1 + ·) (Finset.sum_congr rfl fun p _ => ?_)
          rw [Fintype.sum_sigma, Fintype.sum_sigma]
          have hlast0 : (∑ x : Fin (d'' + 1) → Fin m,
              rhoList a L js (p :: wordToList ⟨Fin.last (d'' + 1), x⟩) *
                (z p * ((wordToList ⟨Fin.last (d'' + 1), x⟩).map z).prod)) = 0 :=
            Finset.sum_eq_zero fun x _ => by
              have hgt : js.length < (p :: wordToList ⟨Fin.last (d'' + 1), x⟩).length := by
                simp only [wordToList, List.length_cons, List.length_ofFn, Fin.val_last]; omega
              rw [rhoList_len_gt a L js _ hgt, zero_mul]
          let Fk : Fin (d'' + 2) → A := fun k =>
            ∑ y : Fin k.1 → Fin m, rhoList a L js (p :: wordToList ⟨k, y⟩) *
              (z p * ((wordToList ⟨k, y⟩).map z).prod)
          change (∑ k : Fin (d'' + 2), Fk k) = ∑ i : Fin (d'' + 1), Fk i.castSucc
          rw [Fin.sum_univ_castSucc, show Fk (Fin.last (d'' + 1)) = 0 from hlast0, add_zero]
      simp only [rhoList, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons]
      calc a j * rhoList a L js [] * 1 +
            ∑ p : Fin m, ∑ K' : Word m d',
              (a j * rhoList a L js (p :: wordToList K') +
                L j p * rhoList a L js (wordToList K')) *
                (z p * ((wordToList K').map z).prod)
          = a j * (rhoList a L js [] * 1 +
              ∑ p : Fin m, ∑ K' : Word m d',
                rhoList a L js (p :: wordToList K') * (z p * ((wordToList K').map z).prod)) +
            ∑ p : Fin m, L j p * z p *
              (∑ K' : Word m d', rhoList a L js (wordToList K') * ((wordToList K').map z).prod) := by
            simp only [mul_one, add_mul, Finset.sum_add_distrib, mul_add, add_assoc]
            refine congrArg (a j * rhoList a L js [] + ·) ?_
            simp only [Finset.mul_sum]
            refine congrArg₂ (· + ·) ?_ ?_
            · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun K' _ => by ring
            · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun K' _ => by ring
        _ = (a j + ∑ p : Fin m, L j p * z p) *
              ((js.map fun i => a i + ∑ p : Fin m, L i p * z p).prod) := by
            rw [htail]
            simp only [ih js hjs]
            rw [add_mul, Finset.sum_mul]

/-- Right-append law of `rhoList` (gives the semidirect conjugation identity `T4` in ONE line!):
`rhoList a L (u ++ [p]) v = a p * rhoList a L u v + (if v = v' ++ [q] then rhoList a L u v' * L p q else 0)`. -/
lemma rhoList_append_singleton {A : Type} [CommRing A] {m : ℕ}
    (a : Fin m → A) (L : Fin m → Fin m → A) (p : Fin m) :
    ∀ (u v : List (Fin m)),
      rhoList a L (u ++ [p]) v =
        a p * rhoList a L u v +
          match v.reverse with
          | [] => 0
          | q :: revInit => rhoList a L u revInit.reverse * L p q
  | [], [] => by simp [rhoList]
  | [], [q] => by simp [rhoList]
  | [], q₁ :: q₂ :: qs => by
    have hrev : (q₁ :: q₂ :: qs).reverse = qs.reverse ++ [q₂, q₁] := by
      simp [List.reverse_cons, List.append_assoc]
    rcases hrc : (q₁ :: q₂ :: qs).reverse with _ | ⟨ql, rinit⟩
    · have := congrArg List.length hrc; simp at this
    · have hrne : rinit.reverse ≠ [] := by
        intro he
        have := congrArg List.length hrc
        have h0 : rinit.length = 0 := by simpa using congrArg List.length he
        simp [h0] at this
      cases hr : rinit.reverse with
      | nil => exact absurd hr hrne
      | cons _ _ => simp [rhoList, hr]
  | j :: js, [] => by
    simp only [List.cons_append, rhoList, List.reverse_nil, add_zero,
      rhoList_append_singleton a L p js []]
    ring
  | j :: js, q :: qs => by
    have hqrev : (q :: qs).reverse = qs.reverse ++ [q] := List.reverse_cons
    simp only [List.cons_append, rhoList,
      rhoList_append_singleton a L p js (q :: qs),
      rhoList_append_singleton a L p js qs]
    cases hqr : qs.reverse with
    | nil =>
      have hqs : qs = [] := by
        simpa using congrArg List.reverse hqr
      subst hqs
      simp [rhoList]; ring
    | cons ql rinit =>
      have hfull : (q :: qs).reverse = ql :: (rinit ++ [q]) := by
        rw [hqrev, hqr]; rfl
      have hinit : (rinit ++ [q]).reverse = q :: rinit.reverse := by simp
      rw [hfull]
      dsimp only
      rw [hinit]
      simp only [rhoList]
      ring

/-- Permutation covariance of `rhoList`: permuting `u` and `v` simultaneously leaves `rhoList`
unchanged — even simpler, `rhoList a L (u₁ ++ u₂) (v₁ ++ v₂)` is indexed by subsets of `Fin k`, so
for ANY permutation `σ : Perm (Fin k)` and `v : Fin r → Fin m`, there is a bijection of words `u`
of length `k` preserving `List.Perm` and sending `rhoList a L u (ofFn (v ∘ τ)) = rhoList a L u' (ofFn v)`! -/
lemma rhoList_eq_sum_strictMono {A : Type} [CommRing A] {m : ℕ}
    (a : Fin m → A) (L : Fin m → Fin m → A) :
    ∀ {k r : ℕ} (f : Fin k → Fin m) (g : Fin r → Fin m),
      rhoList a L (List.ofFn f) (List.ofFn g) =
        ∑ emb : {e : Fin r → Fin k // StrictMono e},
          (∏ i : Fin r, L (f (emb.1 i)) (g i)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin k => j ∉ Set.range emb.1), a (f j))
  | 0, 0, f, g => by
    have _ : Unique {e : Fin 0 → Fin 0 // StrictMono e} :=
      { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
        uniq := fun ⟨e, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
    rw [Fintype.sum_unique]; simp [rhoList]
  | 0, r + 1, f, g => by
    have _ : IsEmpty {e : Fin (r + 1) → Fin 0 // StrictMono e} :=
      ⟨fun ⟨e, _⟩ => Fin.elim0 (e 0)⟩
    simp [rhoList]
  | k + 1, 0, f, g => by
    have hstep := rhoList_eq_sum_strictMono (k := k) (r := 0) a L (fun t => f t.succ) g
    rw [List.ofFn_zero] at hstep
    rw [List.ofFn_succ, List.ofFn_zero, rhoList, hstep]
    have _ : Unique {e : Fin 0 → Fin (k + 1) // StrictMono e} :=
      { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
        uniq := fun ⟨e, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
    have _ : Unique {e : Fin 0 → Fin k // StrictMono e} :=
      { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
        uniq := fun ⟨e, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp [Fin.prod_univ_succ]
  | k + 1, r + 1, f, g => by
    classical
    have hg_eq : List.ofFn g = g 0 :: List.ofFn (fun i : Fin r => g i.succ) := List.ofFn_succ
    have hf_eq : List.ofFn f = f 0 :: List.ofFn (fun t : Fin k => f t.succ) := List.ofFn_succ
    rw [hf_eq, hg_eq, rhoList, ← hg_eq,
      rhoList_eq_sum_strictMono (k := k) (r := r + 1) a L (fun t => f t.succ) g,
      rhoList_eq_sum_strictMono (k := k) (r := r) a L (fun t => f t.succ) (fun i => g i.succ)]
    -- Partition `{e : Fin (r+1) → Fin (k+1) // StrictMono e}` by whether `e 0 = 0` or `0 < e 0`.
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun emb : {e : Fin (r + 1) → Fin (k + 1) // StrictMono e} => emb.1 0 ≠ 0)]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun (emb : {e : Fin (r + 1) → Fin k // StrictMono e}) _ =>
          ⟨fun i => (emb.1 i).succ, fun i₁ i₂ h => Fin.succ_lt_succ_iff.mpr (emb.2 h)⟩)
        (fun emb _ => by simp)
        (fun e₁ _ e₂ _ h => Subtype.ext (funext fun i =>
          Fin.succ_inj.mp (congrFun (congrArg Subtype.val h) i)))
        (fun emb hemb => by
          have hne0 : emb.1 0 ≠ 0 := (Finset.mem_filter.mp hemb).2
          have hpos : ∀ i : Fin (r + 1), emb.1 i ≠ 0 := fun i h0 => by
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · exact hne0 h0
            · have := emb.2 (Fin.succ_pos i')
              rw [h0] at this; exact Fin.not_lt_zero _ this
          refine ⟨⟨fun i => (emb.1 i).pred (hpos i), fun i₁ i₂ h => by
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact emb.2 h⟩,
            Finset.mem_univ _, Subtype.ext (funext fun i => Fin.succ_pred (emb.1 i) (hpos i))⟩)
        (fun emb _ => ?_)
      have hflt : (∏ j ∈ Finset.univ.filter
            (fun j : Fin (k + 1) => j ∉ Set.range (fun i => (emb.1 i).succ)), a (f j)) =
          a (f 0) * ∏ j ∈ Finset.univ.filter
            (fun j : Fin k => j ∉ Set.range emb.1), a (f j.succ) := by
        have h0mem : (0 : Fin (k + 1)) ∈ Finset.univ.filter
            (fun j : Fin (k + 1) => j ∉ Set.range (fun i => (emb.1 i).succ)) := by
          simp
        rw [← Finset.mul_prod_erase _ _ h0mem]
        congr 1
        symm
        refine Finset.prod_bij (fun (j : Fin k) _ => j.succ)
          (fun j hj => by
            have hnj : j ∉ Set.range emb.1 := (Finset.mem_filter.mp hj).2
            refine Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun ⟨i, hi⟩ => hnj ⟨i, Fin.succ_inj.mp hi⟩⟩⟩)
          (fun _ _ _ _ => Fin.succ_inj.mp)
          (fun j hj => by
            obtain ⟨hne0, hflt'⟩ := Finset.mem_erase.mp hj
            have hnj := (Finset.mem_filter.mp hflt').2
            refine ⟨j.pred hne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun ⟨i, hi⟩ => hnj ⟨i, by dsimp only; rw [hi, Fin.succ_pred]⟩⟩,
              Fin.succ_pred j hne0⟩)
          (fun _ _ => rfl)
      rw [hflt]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun (emb : {e : Fin r → Fin k // StrictMono e}) _ =>
          ⟨Fin.cases 0 (fun i => (emb.1 i).succ), fun i₁ i₂ h => by
            rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨i₁', rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨i₂', rfl⟩
            · exact absurd h (lt_irrefl 0)
            · exact Fin.succ_pos _
            · exact absurd h (Fin.not_lt_zero _)
            · exact Fin.succ_lt_succ_iff.mpr (emb.2 (Fin.succ_lt_succ_iff.mp h))⟩)
        (fun _ _ => by simp)
        (fun e₁ _ e₂ _ h => Subtype.ext (funext fun i => by
          have hi := congrFun (congrArg Subtype.val h) i.succ
          simp only [Fin.cases_succ] at hi
          exact Fin.succ_inj.mp hi))
        (fun emb hemb => by
          have he0 : emb.1 0 = 0 := by simpa using (Finset.mem_filter.mp hemb).2
          have hpos : ∀ i : Fin r, emb.1 i.succ ≠ 0 := fun i h0 => by
            have := emb.2 (Fin.succ_pos i)
            rw [he0, h0] at this; exact lt_irrefl 0 this
          refine ⟨⟨fun i => (emb.1 i.succ).pred (hpos i), fun i₁ i₂ h => by
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
            exact emb.2 (Fin.succ_lt_succ_iff.mpr h)⟩, Finset.mem_univ _,
            Subtype.ext (funext fun i => Fin.cases he0.symm
              (fun i' => Fin.succ_pred (emb.1 i'.succ) (hpos i')) i)⟩)
        (fun emb _ => ?_)
      have hprodL : (∏ i : Fin (r + 1),
            L (f (Fin.cases 0 (fun i' => (emb.1 i').succ) i)) (g i)) =
          L (f 0) (g 0) * ∏ i : Fin r, L (f (emb.1 i).succ) (g i.succ) :=
        Fin.prod_univ_succ _
      have hflt : (∏ j ∈ Finset.univ.filter
            (fun j : Fin (k + 1) =>
              j ∉ Set.range (Fin.cases (0 : Fin (k + 1)) (fun i => (emb.1 i).succ))), a (f j)) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin k => j ∉ Set.range emb.1), a (f j.succ) := by
        refine (Finset.prod_bij (fun (j : Fin k) _ => j.succ)
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at hj ⊢
            rintro ⟨i, hi⟩
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · exact Fin.succ_ne_zero j hi.symm
            · exact hj ⟨i', Fin.succ_inj.mp hi⟩)
          (fun _ _ _ _ => Fin.succ_inj.mp)
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at hj
            have hj0 : j ≠ 0 := fun h0 => hj ⟨0, h0.symm⟩
            obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
            refine ⟨j', ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]
            rintro ⟨i', hi'⟩
            exact hj ⟨i'.succ, congrArg Fin.succ hi'⟩)
          (fun _ _ => rfl)).symm
      rw [hprodL, hflt]; ring

/-- **Key Symmetry Theorem**: If `u : Word m d → A` is symmetric under all letter permutations
(`u ⟨k, f ∘ σ⟩ = u ⟨k, f⟩`), then `rhoPush(u)_K := ∑_I u_I * rhoList a L I K` is ALSO symmetric
under all letter permutations!! -/
lemma rhoPush_perm {A : Type} [CommRing A] {m d : ℕ}
    (a : Fin m → A) (L : Fin m → Fin m → A) (u : Word m d → A)
    (hu : ∀ (k : Fin (d + 1)) (f : Fin k.1 → Fin m) (τ : Equiv.Perm (Fin k.1)),
      u ⟨k, f ∘ τ⟩ = u ⟨k, f⟩)
    (r : Fin (d + 1)) (g : Fin r.1 → Fin m) (σ : Equiv.Perm (Fin r.1)) :
    (∑ I : Word m d, u I * rhoList a L (wordToList I) (List.ofFn (g ∘ σ))) =
      ∑ I : Word m d, u I * rhoList a L (wordToList I) (List.ofFn g) := by
  classical
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [wordToList, rhoList_eq_sum_strictMono, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun emb _ => ?_
  -- Given `emb : Fin r ↪o Fin k` and `σ : Perm (Fin r)`, construct `τ : Perm (Fin k)` such that
  -- `τ (emb i) = emb (σ i)` for all `i : Fin r` and `τ j = j` for `j ∉ range emb`.
  have hemb_inj : Function.Injective emb.1 := emb.2.injective
  let τFun : Fin k.1 → Fin k.1 := fun j =>
    if hj : ∃ i : Fin r.1, emb.1 i = j then emb.1 (σ hj.choose) else j
  let τInv : Fin k.1 → Fin k.1 := fun j =>
    if hj : ∃ i : Fin r.1, emb.1 i = j then emb.1 (σ.symm hj.choose) else j
  have hτ_emb : ∀ i : Fin r.1, τFun (emb.1 i) = emb.1 (σ i) := fun i => by
    have hex : ∃ i', emb.1 i' = emb.1 i := ⟨i, rfl⟩
    simp only [τFun, dif_pos hex]
    rw [hemb_inj hex.choose_spec]
  have hτi_emb : ∀ i : Fin r.1, τInv (emb.1 i) = emb.1 (σ.symm i) := fun i => by
    have hex : ∃ i', emb.1 i' = emb.1 i := ⟨i, rfl⟩
    simp only [τInv, dif_pos hex]
    rw [hemb_inj hex.choose_spec]
  let τ : Equiv.Perm (Fin k.1) :=
    { toFun := τFun
      invFun := τInv
      left_inv := fun j => by
        by_cases hj : ∃ i, emb.1 i = j
        · rcases hj with ⟨i, rfl⟩; rw [hτ_emb, hτi_emb, σ.symm_apply_apply]
        · simp [τFun, τInv, hj]
      right_inv := fun j => by
        by_cases hj : ∃ i, emb.1 i = j
        · rcases hj with ⟨i, rfl⟩; rw [hτi_emb, hτ_emb, σ.apply_symm_apply]
        · simp [τFun, τInv, hj] }
  let fEquiv : (Fin k.1 → Fin m) ≃ (Fin k.1 → Fin m) :=
    { toFun := fun f => f ∘ τ
      invFun := fun f => f ∘ τ.symm
      left_inv := fun f => funext fun j => by simp
      right_inv := fun f => funext fun j => by simp }
  rw [← fEquiv.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only [fEquiv, Equiv.coe_fn_mk]
  rw [hu k f τ]
  congr 1
  congr 1
  · have hrhs : (∏ i : Fin r, L (f (emb.1 i)) (g i)) =
        ∏ i : Fin r, L (f (emb.1 (σ i))) (g (σ i)) :=
      (Equiv.prod_comp σ (fun i : Fin r => L (f (emb.1 i)) (g i))).symm
    refine (Finset.prod_congr rfl fun i _ => ?_).trans hrhs.symm
    change L (f (τFun (emb.1 i))) (g (σ i)) = L (f (emb.1 (σ i))) (g (σ i))
    rw [hτ_emb]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hnot : ¬ ∃ i, emb.1 i = j := (Finset.mem_filter.mp hj).2
    change a (f (τFun j)) = a (f j)
    simp [τFun, hnot]

/-! ### Weight multi-index, multinomial count, and symmetric polynomial section `sigmaWord` -/

/-- Multi-index weight `wt I : Fin m →₀ ℕ` counting occurrences of each letter in `I`. -/
noncomputable def wordWt {m d : ℕ} (I : Word m d) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (Finset.univ.filter (fun r : Fin I.1.1 => I.2 r = j)).card

lemma wordWt_apply {m d : ℕ} (I : Word m d) (j : Fin m) :
    wordWt I j = (Finset.univ.filter (fun r : Fin I.1.1 => I.2 r = j)).card := rfl

lemma sum_wordWt {m d : ℕ} (I : Word m d) : (∑ j : Fin m, wordWt I j) = I.1.1 := by
  simp only [wordWt_apply]
  rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun r h₁ h₂ =>
    hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
  have huniv : Finset.univ.biUnion (fun j : Fin m => Finset.univ.filter (fun r => I.2 r = j)) =
      Finset.univ := by
    ext r; simp
  rw [huniv, Finset.card_fin]

/-- Two words of length `≤ d` have the same `wordWt` iff one is obtained from the other by a letter
permutation! -/
lemma wordWt_eq_iff {m d : ℕ} (I K : Word m d) :
    wordWt I = wordWt K ↔
      ∃ (hk : I.1 = K.1) (σ : Equiv.Perm (Fin I.1.1)),
        (fun r => K.2 (r.cast (congrArg Fin.val hk))) = I.2 ∘ σ := by
  constructor
  · intro h
    have hlen : I.1.1 = K.1.1 := by rw [← sum_wordWt I, ← sum_wordWt K, h]
    rcases I with ⟨kI, fI⟩; rcases K with ⟨kK, fK⟩
    have hk : kI = kK := Fin.ext hlen
    subst hk
    refine ⟨rfl, ?_⟩
    -- Build a fiberwise bijection `{r | fK r = j} ≃ {r | fI r = j}` for each `j : Fin m`.
    have hcard : ∀ j : Fin m,
        (Finset.univ.filter (fun r => fK r = j)).card =
          (Finset.univ.filter (fun r => fI r = j)).card :=
      fun j => (Finsupp.ext_iff.mp h j).symm
    have hbij : ∀ j : Fin m,
        Nonempty ({r : Fin kI.1 // fK r = j} ≃ {r : Fin kI.1 // fI r = j}) := fun j =>
      ⟨Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hcard j)⟩
    let eJ : ∀ j : Fin m, {r : Fin kI.1 // fK r = j} ≃ {r : Fin kI.1 // fI r = j} :=
      fun j => Classical.choice (hbij j)
    let σ : Equiv.Perm (Fin kI.1) :=
      { toFun := fun r => (eJ (fK r) ⟨r, rfl⟩).1
        invFun := fun r => ((eJ (fI r)).symm ⟨r, rfl⟩).1
        left_inv := fun r => by
          have hgen : ∀ (s₀ : Fin kI.1) (j : Fin m) (hj : fI s₀ = j),
              ((eJ (fI s₀)).symm ⟨s₀, rfl⟩).1 = ((eJ j).symm ⟨s₀, hj⟩).1 := by
            intro s₀ j hj; subst hj; rfl
          dsimp only
          rw [hgen ((eJ (fK r) ⟨r, rfl⟩).1) (fK r) (eJ (fK r) ⟨r, rfl⟩).2]
          exact congrArg Subtype.val ((eJ (fK r)).symm_apply_apply ⟨r, rfl⟩)
        right_inv := fun r => by
          have hgen : ∀ (s₀ : Fin kI.1) (j : Fin m) (hj : fK s₀ = j),
              (eJ (fK s₀) ⟨s₀, rfl⟩).1 = (eJ j ⟨s₀, hj⟩).1 := by
            intro s₀ j hj; subst hj; rfl
          dsimp only
          rw [hgen (((eJ (fI r)).symm ⟨r, rfl⟩).1) (fI r) ((eJ (fI r)).symm ⟨r, rfl⟩).2]
          exact congrArg Subtype.val ((eJ (fI r)).apply_symm_apply ⟨r, rfl⟩) }
    refine ⟨σ, funext fun r => ((eJ (fK r) ⟨r, rfl⟩).2).symm⟩
  · rintro ⟨hk, σ, hf⟩
    rcases I with ⟨kI, fI⟩; rcases K with ⟨kK, fK⟩
    cases hk
    ext j
    have hfk : fK = fI ∘ σ := hf
    rw [hfk]
    simp only [wordWt_apply, Function.comp_apply]
    refine Finset.card_bij (fun r _ => σ.symm r)
      (fun r hr => by simpa using (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h => σ.symm.injective h)
      (fun r hr => ⟨σ r, by simpa using (Finset.mem_filter.mp hr).2, σ.symm_apply_apply r⟩)

/-- For every multi-index `s : Fin m →₀ ℕ` with `∑ j, s j ≤ d`, the set `{I : Word m d | wordWt I = s}`
is nonempty! -/
lemma card_wordWt_pos {m d : ℕ} (s : Fin m →₀ ℕ) (hs : (s.sum fun _ c => c) ≤ d) :
    0 < (Finset.univ.filter (fun I : Word m d => wordWt I = s)).card := by
  classical
  have hsum : (∑ j : Fin m, s j) ≤ d := by
    have : s.sum (fun _ c => c) = ∑ j : Fin m, s j :=
      (Finset.sum_subset (Finset.subset_univ s.support)
      (fun j _ hj => Finsupp.notMem_support_iff.mp hj))
    omega
  -- Build a list of length `∑ j, s j` having `s j` copies of each `j : Fin m`.
  let L : List (Fin m) := (List.finRange m).flatMap fun j => List.replicate (s j) j
  have hLlen : L.length = ∑ j : Fin m, s j := by
    rw [Fin.sum_univ_def]
    simp [L, List.length_flatMap]
  let I : Word m d := ⟨⟨L.length, Nat.lt_succ_of_le (hLlen ▸ hsum)⟩, fun r => L.get r⟩
  refine Finset.card_pos.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  ext j
  rw [wordWt_apply]
  have hcnt : (Finset.univ.filter (fun r : Fin L.length => L.get r = j)).card = L.count j := by
    rw [List.count_eq_length_filter]
    have : (L.filter (· == j)).length =
        (Finset.univ.filter (fun r : Fin L.length => L.get r = j)).card := by
      clear hsum hs I hLlen
      induction L with
      | nil => simp
      | cons x xs ih =>
        have hcard_succ : (Finset.univ.filter (fun r : Fin (xs.length + 1) => (x :: xs).get r = j)).card =
            (if x = j then 1 else 0) +
              (Finset.univ.filter (fun r : Fin xs.length => xs.get r = j)).card := by
          rw [Fin.card_filter_univ_succ']
          by_cases h0 : x = j
          · subst h0; simp
          · simp [h0]
        change (List.filter (fun y => y == j) (x :: xs)).length =
          (Finset.univ.filter (fun r : Fin (xs.length + 1) => (x :: xs).get r = j)).card
        rw [List.filter_cons, hcard_succ]
        by_cases hxj : x = j
        · subst hxj; simp [ih, Nat.add_comm]
        · have hbeq : (x == j) = false := beq_false_of_ne hxj
          simp [hxj, hbeq, ih]
    exact this.symm
  rw [hcnt]
  dsimp only [L]
  rw [List.count_flatMap]
  have hfn : (List.count j ∘ fun i : Fin m => List.replicate (s i) i) =
      fun i : Fin m => if i = j then s i else 0 := funext fun i => by
    rw [Function.comp_apply, List.count_replicate]
    by_cases hij : i = j <;> simp [hij]
  rw [hfn]
  have hnodup := List.nodup_finRange m
  have hmem : j ∈ List.finRange m := List.mem_finRange j
  have : ∀ l : List (Fin m), l.Nodup → j ∈ l →
      (l.map fun i => if i = j then s i else 0).sum = s j := by
    intro l hl hm
    induction l with
    | nil => cases hm
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.sum_cons]
      by_cases hxj : x = j
      · subst hxj
        have hzero : (xs.map fun i => if i = x then s i else 0).sum = 0 :=
          List.sum_eq_zero fun y hy => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
            exact if_neg (fun hix : i = x => hl.1 (hix ▸ hi))
        simp [hzero]
      · simp only [if_neg hxj, zero_add]
        exact ih hl.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm hxj))
  exact this _ hnodup hmem

/-- Number of words `I : Word m d` of weight `s` (equals `(|s|)! / ∏_j (s_j)!`, always `≥ 1` when
`|s| ≤ d`!). -/
noncomputable def wtMult (m d : ℕ) (s : Fin m →₀ ℕ) : ℕ :=
  (Finset.univ.filter (fun I : Word m d => wordWt I = s)).card

/-- Symmetric section `sigmaWord`: divides each coefficient `q.coeff (wordWt I)` by the positive
integer `wtMult m d (wordWt I)` (using `ℂ`-algebra scalar `(wtMult : ℂ)⁻¹`)! No factorials even
needed! -/
noncomputable def sigmaWord {A : Type} [CommRing A] [Algebra ℂ A] {m d : ℕ}
    (q : MvPolynomial (Fin m) A) (I : Word m d) : A :=
  ((wtMult m d (wordWt I) : ℂ)⁻¹) • MvPolynomial.coeff (wordWt I) q

lemma map_sigmaWord {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) {m d : ℕ} (q : MvPolynomial (Fin m) A) (I : Word m d) :
    φ (sigmaWord q I) = sigmaWord (MvPolynomial.map φ.toRingHom q) I := by
  simp [sigmaWord, map_smul, MvPolynomial.coeff_map]

lemma sigmaWord_perm {A : Type} [CommRing A] [Algebra ℂ A] {m d : ℕ}
    (q : MvPolynomial (Fin m) A) (k : Fin (d + 1)) (f : Fin k.1 → Fin m)
    (σ : Equiv.Perm (Fin k.1)) :
    sigmaWord (d := d) q ⟨k, f ∘ σ⟩ = sigmaWord (d := d) q ⟨k, f⟩ := by
  have hwt : wordWt (⟨k, f ∘ σ⟩ : Word m d) = wordWt (⟨k, f⟩ : Word m d) :=
    (wordWt_eq_iff _ _).mpr ⟨rfl, σ.symm, funext fun r => by simp⟩
  simp only [sigmaWord, hwt]

/-- Generating-polynomial monomial `∏_r X_{I_r} = MvPolynomial.monomial (wordWt I) 1`. -/
lemma prod_X_eq_monomial {A : Type} [CommRing A] [Nontrivial A] {m d : ℕ} (I : Word m d) :
    ((wordToList I).map (MvPolynomial.X (R := A))).prod =
      MvPolynomial.monomial (wordWt I) (1 : A) := by
  rcases I with ⟨⟨k, hk⟩, f⟩
  have hgen : ∀ (n : ℕ) (g : Fin n → Fin m),
      ((List.ofFn g).map (MvPolynomial.X (R := A))).prod =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j =>
            (Finset.univ.filter (fun r : Fin n => g r = j)).card) (1 : A) := by
    intro n
    induction n with
    | zero =>
      intro g
      simp only [List.ofFn_zero, List.map_nil, List.prod_nil]
      have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin m => (0 : ℕ)) = 0 := by ext; rfl
      simp [h0]
    | succ n' ih =>
      intro g
      rw [List.ofFn_succ, List.map_cons, List.prod_cons, ih (fun r => g r.succ),
        MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      refine congrArg (fun t => MvPolynomial.monomial t (1 : A)) (Finsupp.ext fun j => ?_)
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      change (if g 0 = j then 1 else 0) +
        (Finset.univ.filter (fun r : Fin n' => g r.succ = j)).card =
        (Finset.univ.filter (fun r : Fin (n' + 1) => g r = j)).card
      exact (Fin.card_filter_univ_succ' (fun r : Fin (n' + 1) => g r = j)).symm
  exact hgen k f

/-- Uniqueness of symmetric word vectors: over any `ℂ`-algebra `A`, if `u₁, u₂ : Word m d → A` are
both permutation-symmetric and have the same generating polynomial in `MvPolynomial (Fin m) A`,
then `u₁ = u₂`! -/
lemma eq_of_symm_of_genPoly {A : Type} [CommRing A] [Algebra ℂ A] {m d : ℕ}
    {u₁ u₂ : Word m d → A}
    (h₁ : ∀ (k : Fin (d + 1)) (f : Fin k.1 → Fin m) (σ : Equiv.Perm (Fin k.1)),
      u₁ ⟨k, f ∘ σ⟩ = u₁ ⟨k, f⟩)
    (h₂ : ∀ (k : Fin (d + 1)) (f : Fin k.1 → Fin m) (σ : Equiv.Perm (Fin k.1)),
      u₂ ⟨k, f ∘ σ⟩ = u₂ ⟨k, f⟩)
    (hgen : (∑ I : Word m d, MvPolynomial.monomial (wordWt I) (u₁ I)) =
      ∑ I : Word m d, MvPolynomial.monomial (wordWt I) (u₂ I)) :
    u₁ = u₂ := by
  classical
  have hwt_eq : ∀ {u : Word m d → A},
      (∀ (k : Fin (d + 1)) (f : Fin k.1 → Fin m) (σ : Equiv.Perm (Fin k.1)),
        u ⟨k, f ∘ σ⟩ = u ⟨k, f⟩) →
      ∀ I K : Word m d, wordWt I = wordWt K → u K = u I := by
    intro u hu I K hIK
    obtain ⟨hk, σ, hf⟩ := (wordWt_eq_iff I K).mp hIK
    rcases I with ⟨kI, fI⟩; rcases K with ⟨kK, fK⟩
    cases hk
    have hfk : fK = fI ∘ σ := hf
    rw [hfk, hu kI fI σ]
  funext I₀
  have hcoeff := congrArg (MvPolynomial.coeff (wordWt I₀)) hgen
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoeff
  have hsimp : ∀ (u : Word m d → A),
      (∀ I K, wordWt I = wordWt K → u K = u I) →
      (∑ I : Word m d, if wordWt I = wordWt I₀ then u I else 0) =
        (wtMult m d (wordWt I₀) : ℂ) • u I₀ := by
    intro u hu
    rw [← Finset.sum_filter]
    have : (∑ I ∈ Finset.univ.filter (fun I : Word m d => wordWt I = wordWt I₀), u I) =
        ∑ _I ∈ Finset.univ.filter (fun I : Word m d => wordWt I = wordWt I₀), u I₀ :=
      Finset.sum_congr rfl fun I hI => hu I₀ I (Finset.mem_filter.mp hI).2.symm
    rw [this, Finset.sum_const]
    change (wtMult m d (wordWt I₀)) • u I₀ = (wtMult m d (wordWt I₀) : ℂ) • u I₀
    rw [Nat.cast_smul_eq_nsmul ℂ]
  rw [hsimp u₁ (hwt_eq h₁), hsimp u₂ (hwt_eq h₂)] at hcoeff
  have hpos : 0 < wtMult m d (wordWt I₀) := by
    refine Finset.card_pos.mpr ⟨I₀, by simp⟩
  have hne : (wtMult m d (wordWt I₀) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have := congrArg ((wtMult m d (wordWt I₀) : ℂ)⁻¹ • ·) hcoeff
  simpa [smul_smul, inv_mul_cancel₀ hne, one_smul] using this

/-- Generating polynomial of `sigmaWord q` equals `q` whenever `q.totalDegree ≤ d`. -/
lemma genPoly_sigmaWord {A : Type} [CommRing A] [Algebra ℂ A] {m d : ℕ}
    (q : MvPolynomial (Fin m) A) (hq : q.totalDegree ≤ d) :
    (∑ I : Word m d, MvPolynomial.monomial (wordWt I) (sigmaWord q I)) = q := by
  classical
  ext s
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, sigmaWord]
  rw [← Finset.sum_filter]
  by_cases hmem : s ∈ q.support
  · have hs : (s.sum fun _ c => c) ≤ d := le_trans (MvPolynomial.le_totalDegree hmem) hq
    have hpos : 0 < wtMult m d s := card_wordWt_pos s hs
    have hne : (wtMult m d s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    have hcongr : (∑ I ∈ Finset.univ.filter (fun I : Word m d => wordWt I = s),
          (wtMult m d (wordWt I) : ℂ)⁻¹ • MvPolynomial.coeff (wordWt I) q) =
        ∑ _I ∈ Finset.univ.filter (fun I : Word m d => wordWt I = s),
          (wtMult m d s : ℂ)⁻¹ • MvPolynomial.coeff s q :=
      Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]
    rw [hcongr, Finset.sum_const]
    change (wtMult m d s) • ((wtMult m d s : ℂ)⁻¹ • MvPolynomial.coeff s q) = _
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hne, one_smul]
  · have hq0 : MvPolynomial.coeff s q = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hq0]
    exact Finset.sum_eq_zero fun I hI => by rw [(Finset.mem_filter.mp hI).2, hq0, smul_zero]

/-- Evaluation corollary: `∑_I sigmaWord q I * ∏_{j ∈ I} y_j = eval y q`. -/
lemma eval_sigmaWord {A : Type} [CommRing A] [Algebra ℂ A] {m d : ℕ}
    (q : MvPolynomial (Fin m) A) (hq : q.totalDegree ≤ d) (y : Fin m → A) :
    (∑ I : Word m d, sigmaWord q I * ((wordToList I).map y).prod) = MvPolynomial.eval y q := by
  conv_rhs => rw [← genPoly_sigmaWord q hq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  change ((List.ofFn I.2).map y).prod = (wordWt I).prod (fun j c => y j ^ c)
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  suffices hprod : ∀ (k : ℕ) (f : Fin k → Fin m),
      ((List.ofFn f).map y).prod =
        ∏ i : Fin m, y i ^ (Finset.univ.filter (fun r : Fin k => f r = i)).card by
    simpa only [wordWt_apply] using hprod I.1.1 I.2
  intro k
  induction k with
  | zero => intro f; simp
  | succ k' ih =>
    intro f
    rw [List.ofFn_succ, List.map_cons, List.prod_cons, ih (fun r => f r.succ)]
    have hsplit : ∀ j : Fin m,
        (Finset.univ.filter (fun r : Fin (k' + 1) => f r = j)).card =
          (if f 0 = j then 1 else 0) +
            (Finset.univ.filter (fun r : Fin k' => f r.succ = j)).card := fun j => by
      exact Fin.card_filter_univ_succ' (fun r : Fin (k' + 1) => f r = j)
    simp only [hsplit, pow_add]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single (f 0) (fun j hne => by simp [Ne.symm hne])]
    simp

/-- **Master Equivariance Theorem for `sigmaWord`**: for any `q : MvPolynomial (Fin m) A` of total
degree `≤ d` and any affine-linear substitution `Y_j ↦ a_j + ∑_p L_{j, p} Y_p`,
`∑_I sigmaWord q I * rhoList a L I K = sigmaWord (q(a + L Y)) K` for ALL `K : Word m d`!! -/
lemma rhoPush_sigmaWord {A : Type} [CommRing A] [Algebra ℂ A] {m d : ℕ}
    (a : Fin m → A) (L : Fin m → Fin m → A)
    (q : MvPolynomial (Fin m) A) (hq : q.totalDegree ≤ d) :
    let sub : Fin m → MvPolynomial (Fin m) A := fun j =>
      MvPolynomial.C (a j) + ∑ p : Fin m, MvPolynomial.C (L j p) * MvPolynomial.X p
    let qSub : MvPolynomial (Fin m) A := MvPolynomial.eval₂ MvPolynomial.C sub q
    ∀ K : Word m d,
      (∑ I : Word m d, sigmaWord q I * rhoList a L (wordToList I) (wordToList K)) =
        sigmaWord qSub K := by
  intro sub qSub
  have hsub_deg : ∀ j : Fin m, (sub j).totalDegree ≤ 1 := fun j => by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp
    · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun p _ => ?_)
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      by_cases hnt : Nontrivial A
      · exact le_of_eq (MvPolynomial.totalDegree_X p)
      · have _ : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
        rw [Subsingleton.elim (MvPolynomial.X p : MvPolynomial (Fin m) A) 0]; simp
  have hqSub_deg : qSub.totalDegree ≤ d := by
    dsimp only [qSub]
    rw [MvPolynomial.eval₂_eq']
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    calc ∑ j : Fin m, ((sub j) ^ s j).totalDegree
        ≤ ∑ j : Fin m, s j * 1 := Finset.sum_le_sum fun j _ =>
          le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hsub_deg j))
      _ = s.sum fun _ c => c := by
          simp only [mul_one]; exact (Finset.sum_subset (Finset.subset_univ s.support)
            (fun j _ hj => Finsupp.notMem_support_iff.mp hj)).symm
      _ ≤ d := le_trans (MvPolynomial.le_totalDegree hs) hq
  let u₁ : Word m d → A := fun K =>
    ∑ I : Word m d, sigmaWord q I * rhoList a L (wordToList I) (wordToList K)
  let u₂ : Word m d → A := sigmaWord qSub
  refine congrFun (eq_of_symm_of_genPoly (u₁ := u₁) (u₂ := u₂)
    (fun r g σ => rhoPush_perm a L (sigmaWord q) (sigmaWord_perm q) r g σ)
    (sigmaWord_perm qSub) ?_)
  rw [genPoly_sigmaWord qSub hqSub_deg]
  -- Evaluate LHS generating polynomial via `rhoList_eval` in `MvPolynomial (Fin m) A`.
  have hmon : ∀ K : Word m d,
      MvPolynomial.monomial (wordWt K) (u₁ K) =
        MvPolynomial.C (u₁ K) * ((wordToList K).map (MvPolynomial.X (R := A))).prod := fun K => by
    by_cases hnt : Nontrivial A
    · rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    · have _ : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
      exact Subsingleton.elim _ _
  calc ∑ K : Word m d, MvPolynomial.monomial (wordWt K) (u₁ K)
      = ∑ K : Word m d, ∑ I : Word m d, MvPolynomial.C (sigmaWord q I) *
          (MvPolynomial.C (rhoList a L (wordToList I) (wordToList K)) *
            ((wordToList K).map (MvPolynomial.X (R := A))).prod) := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [hmon K]
          simp only [u₁, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    _ = ∑ I : Word m d, MvPolynomial.C (sigmaWord q I) *
          ((wordToList I).map sub).prod := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          have hev := rhoList_eval (fun j => MvPolynomial.C (a j))
            (fun j p => MvPolynomial.C (L j p)) (MvPolynomial.X (R := A)) d
            (wordToList I) (by simp [wordToList]; exact Nat.lt_succ_iff.mp I.1.2)
          rw [← hev]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [← map_rhoList (MvPolynomial.C (R := A) (σ := Fin m))]
    _ = qSub := by
          let qP : MvPolynomial (Fin m) (MvPolynomial (Fin m) A) :=
            MvPolynomial.map MvPolynomial.C q
          have hqP_deg : qP.totalDegree ≤ d := Finset.sup_le fun s hs =>
            le_trans (MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ q hs)) hq
          have hev := eval_sigmaWord (d := d) qP hqP_deg sub
          have hsig : ∀ I : Word m d, sigmaWord (d := d) qP I = MvPolynomial.C (sigmaWord q I) :=
            fun I => (map_sigmaWord (Algebra.ofId A (MvPolynomial (Fin m) A) |>.restrictScalars ℂ)
              q I).symm
          have hsig' : ∀ I : Word m d, sigmaWord (d := d) qP I = MvPolynomial.C (sigmaWord q I) := by
            intro I
            simp only [sigmaWord, qP, MvPolynomial.coeff_map, Algebra.smul_def, map_mul]
            rfl
          simp only [hsig'] at hev
          rw [hev]
          simp [qP, qSub, MvPolynomial.eval_map]

/-! ### Part 4: One-shot tensor-word semidirect linearization and inductive proof of `main` -/

/-- Extract lower-unitriangular affine-linear coefficients `(a, L)` from an action that is both
affine linear and triangular. -/
lemma extract_unitriangular_linear {G : AffineAlgGroup} {m : ℕ} (α : AlgAction G m)
    (hLin : IsAffineLinear α) (hTri : IsTriangular α) :
    ∃ (a : Fin m → G.O) (L : Fin m → Fin m → G.O),
      (∀ j : Fin m, L j j = 1) ∧
      (∀ j p : Fin m, j < p → L j p = 0) ∧
      (∀ j : Fin m,
        α.coact j = MvPolynomial.C (a j) +
          ∑ p : Fin m, MvPolynomial.C (L j p) * MvPolynomial.X p) := by
  let a : Fin m → G.O := fun j => MvPolynomial.coeff 0 (α.coact j)
  let L : Fin m → Fin m → G.O := fun j p =>
    if p < j then MvPolynomial.coeff (Finsupp.single p 1) (α.coact j)
    else if p = j then 1 else 0
  refine ⟨a, L, fun j => by simp [L], fun j p hjp => by simp [L, not_lt_of_gt hjp, ne_of_gt hjp],
    fun j => ?_⟩
  by_cases hnt : Nontrivial G.O
  · obtain ⟨pj, hpj⟩ := hTri j
    have hren_zero : ∀ (p : Fin m), ¬ p < j →
        ∀ (u : MvPolynomial {t : Fin m // t < j} G.O),
          MvPolynomial.coeff (Finsupp.single p 1) (MvPolynomial.rename Subtype.val u) = 0 := by
      intro p hp u
      induction u using MvPolynomial.induction_on' with
      | monomial s c =>
        rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
        refine if_neg fun hs => ?_
        have hsp := congrArg (fun f : Fin m →₀ ℕ => f p) hs
        simp only [Finsupp.single_eq_same] at hsp
        have hmap0 : (Finsupp.mapDomain Subtype.val s) p = 0 := by
          unfold Finsupp.mapDomain; rw [Finsupp.sum_apply]
          exact Finset.sum_eq_zero fun t _ =>
            Finsupp.single_eq_of_ne (fun htp : p = t.1 => hp (htp ▸ t.2))
        omega
      | add u₁ u₂ h₁ h₂ => rw [map_add, MvPolynomial.coeff_add, h₁, h₂, add_zero]
    ext s
    have hrhs : MvPolynomial.coeff s
          (MvPolynomial.C (a j) + ∑ p : Fin m, MvPolynomial.C (L j p) * MvPolynomial.X p) =
        (if s = 0 then a j else 0) + ∑ p : Fin m, if s = Finsupp.single p 1 then L j p else 0 := by
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      congr 1
      · by_cases hs : s = 0 <;> simp [hs, eq_comm]
      · refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hsp : s = Finsupp.single p 1 <;> simp [hsp, eq_comm]
    rw [hrhs]
    have h0_ne : ∀ p : Fin m, (0 : Fin m →₀ ℕ) ≠ Finsupp.single p 1 := fun p h => by
      have := congrArg (fun f : Fin m →₀ ℕ => f p) h; simp at this
    by_cases hs0 : s = 0
    · subst hs0
      simp [h0_ne, a]
    · rw [if_neg hs0, zero_add]
      by_cases hmem : s ∈ (α.coact j).support
      · have hdeg : (s.sum fun _ c => c) ≤ 1 :=
          le_trans (MvPolynomial.le_totalDegree hmem) (hLin j)
        have hsum : (∑ p : Fin m, s p) = 1 := by
          have hle : (∑ p : Fin m, s p) ≤ 1 := by
            rwa [← Finset.sum_subset (Finset.subset_univ s.support)
              (fun p _ hp => Finsupp.notMem_support_iff.mp hp)]
          have hpos : 0 < ∑ p : Fin m, s p := by
            by_contra h0
            apply hs0; ext p
            have := Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0) p (Finset.mem_univ p)
            exact this
          omega
        obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin m, s p₀ ≠ 0 := by
          by_contra hall; have hall : ∀ p : Fin m, s p = 0 := fun p => Classical.not_not.mp (fun h => hall ⟨p, h⟩); simp [hall] at hsum
        have hs_eq : s = Finsupp.single p₀ 1 := by
          have hp1 : s p₀ = 1 := by
            have hle := Finset.single_le_sum (f := fun p : Fin m => s p)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ p₀)
            omega
          ext p
          by_cases hpp : p = p₀
          · subst hpp; simp [hp1]
          · rw [Finsupp.single_eq_of_ne hpp]
            have h2 : s p₀ + s p ≤ ∑ q : Fin m, s q := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
              exact Nat.add_le_add_left
                (Finset.single_le_sum (f := fun q : Fin m => s q) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hpp, Finset.mem_univ p⟩)) _
            omega
        have hsingle_inj : ∀ p : Fin m, Finsupp.single p₀ 1 = Finsupp.single p 1 → p = p₀ := by
          intro p h
          by_contra hne
          have := congrArg (fun f : Fin m →₀ ℕ => f p) h
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
          exact one_ne_zero this.symm
        rw [hs_eq, Finset.sum_eq_single p₀
          (fun p _ hne => if_neg fun h => hne (hsingle_inj p h))
          (fun h => absurd (Finset.mem_univ p₀) h), if_pos rfl]
        dsimp only [L]
        by_cases hlt : p₀ < j
        · rw [if_pos hlt]
        · rw [if_neg hlt, hpj, MvPolynomial.coeff_add, hren_zero p₀ hlt pj, add_zero,
            MvPolynomial.coeff_X]
          by_cases heq : p₀ = j
          · subst heq; simp
          · have hne : Finsupp.single j 1 ≠ Finsupp.single p₀ 1 := fun h =>
              heq (hsingle_inj j h.symm).symm
            simp [heq, hne]
      · have hcz : MvPolynomial.coeff s (α.coact j) = 0 :=
          MvPolynomial.notMem_support_iff.mp hmem
        rw [hcz]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hsp
        · subst hsp
          dsimp only [L]
          by_cases hlt : p < j
          · rw [if_pos hlt, hcz]
          · rw [if_neg hlt]
            by_cases heq : p = j
            · subst heq
              rw [if_pos rfl]
              rw [hpj, MvPolynomial.coeff_add, hren_zero p hlt pj, add_zero,
                MvPolynomial.coeff_X, if_pos rfl] at hcz
              exact hcz
            · exact if_neg heq
        · rfl
  · have _ : Subsingleton G.O := not_nontrivial_iff_subsingleton.mp hnt
    ext s; exact Subsingleton.elim _ _

/-- If `L` is lower-triangular and `wordDesc J I`, then `rhoList a L (wordToList I) (wordToList J) = 0`. -/
lemma rhoList_eq_zero_of_wordDesc {A : Type} [CommRing A] {m d : ℕ}
    (a : Fin m → A) (L : Fin m → Fin m → A) (htri : ∀ j p : Fin m, j < p → L j p = 0)
    {I J : Word m d} (h : wordDesc J I) :
    rhoList a L (wordToList I) (wordToList J) = 0 := by
  rcases I with ⟨kI, fI⟩; rcases J with ⟨kJ, fJ⟩
  rcases h with hlt | ⟨heq, htup⟩
  · exact rhoList_len_gt a L _ _ (by simp only [wordToList, List.length_ofFn]; exact hlt)
  · dsimp only at heq htup; cases heq
    by_contra hne
    rcases rhoList_tri a L htri fI fJ hne with hfeq | h2
    · exact tupleLt_irrefl fI (hfeq ▸ htup)
    · exact tupleLt_irrefl fI (tupleLt_trans htup h2)

/-- Strict total ascending order on `PWord m d` (reverse of `wordDesc`). -/
def pwordAsc {m d : ℕ} (I J : PWord m d) : Prop := wordDesc J.1 I.1

/-- If `wordDesc J.1 I.1` for `I, J : PWord m d` and `Li` is lower-triangular, then
`rhoList ai Li (initWord I) (initWord J) * Li (lastLetter I) (lastLetter J) = 0`. -/
lemma tauWord_tri {A : Type} [CommRing A] {m d : ℕ} (ai : Fin m → A) (Li : Fin m → Fin m → A)
    (hLi_tri : ∀ j p : Fin m, j < p → Li j p = 0)
    {I J : PWord m d} (h : wordDesc J.1 I.1) :
    rhoList ai Li (wordToList (initWord I)) (wordToList (initWord J)) *
      Li (lastLetter I) (lastLetter J) = 0 := by
  have hlen_init : ∀ P : PWord m d, (wordToList (initWord P)).length = P.1.1.1 - 1 := fun P => by
    simp [wordToList, initWord]
  rcases h with hlt | ⟨heq, htup⟩
  · have hposI : 0 < I.1.1.1 := I.2
    rw [rhoList_len_gt ai Li _ _ (by rw [hlen_init, hlen_init]; omega), zero_mul]
  · rcases I with ⟨⟨⟨kI, hkI⟩, fI⟩, hIpos⟩
    rcases J with ⟨⟨⟨kJ, hkJ⟩, fJ⟩, hJpos⟩
    have hk : kI = kJ := congrArg Fin.val heq
    subst hk
    obtain ⟨k', rfl⟩ : ∃ k', kI = k' + 1 := ⟨kI - 1, (Nat.sub_add_cancel hIpos).symm⟩
    have hsplit_gen : ∀ (n : ℕ) (u v : Fin (n + 1) → Fin m), tupleLt u v →
        tupleLt (fun r : Fin n => u r.castSucc) (fun r : Fin n => v r.castSucc) ∨
          ((fun r : Fin n => u r.castSucc) = (fun r : Fin n => v r.castSucc) ∧
            u (Fin.last n) < v (Fin.last n)) := by
      intro n
      induction n with
      | zero =>
        intro u v huv
        exact Or.inr ⟨funext fun r => Fin.elim0 r, huv.resolve_right fun ⟨_, h2⟩ => h2⟩
      | succ n' ih =>
        intro u v huv
        rcases huv with h0 | ⟨h0, htail⟩
        · exact Or.inl (Or.inl h0)
        · rcases ih (u ∘ Fin.succ) (v ∘ Fin.succ) htail with hl | ⟨he, hlast⟩
          · exact Or.inl (Or.inr ⟨h0, hl⟩)
          · exact Or.inr ⟨funext fun r => Fin.cases h0 (fun t => congrFun he t) r, hlast⟩
    have hsplit := hsplit_gen k' fI fJ htup
    rcases hsplit with hinit_lt | ⟨hinit_eq, hlast_lt⟩
    · have hdesc : wordDesc (initWord ⟨⟨⟨k' + 1, hkJ⟩, fJ⟩, hJpos⟩)
          (initWord ⟨⟨⟨k' + 1, hkI⟩, fI⟩, hIpos⟩) := Or.inr ⟨rfl, hinit_lt⟩
      rw [rhoList_eq_zero_of_wordDesc ai Li hLi_tri hdesc, zero_mul]
    · have hll : Li (lastLetter ⟨⟨⟨k' + 1, hkI⟩, fI⟩, hIpos⟩)
          (lastLetter ⟨⟨⟨k' + 1, hkJ⟩, fJ⟩, hJpos⟩) = 0 := hLi_tri _ _ hlast_lt
      rw [hll, mul_zero]

/-- Descending fiber-division recursion `divNAux y u rem K` computing the unique `N = 𝔾_a^M`
element taking `sect(Ψ(y, u))` to `(y, u)`. -/
def divNAux {R : Type} [CommRing R] {m d : ℕ} (y : Fin m → R) (u : Word m d → R) :
    ∀ (rem : ℕ) (K : Word m d), d - K.1.1 ≤ rem → R
  | 0, K, _ => -u K
  | rem + 1, K, hrem =>
      -u K + if hK : K.1.1 < d then
        ∑ j : Fin m,
          divNAux y u rem (snocWord K hK j) (by simp only [snocWord]; omega) * y j
      else 0

lemma divNAux_indep {R : Type} [CommRing R] {m d : ℕ} (y : Fin m → R) (u : Word m d → R) :
    ∀ (r₁ r₂ : ℕ) (K : Word m d) (h₁ : d - K.1.1 ≤ r₁) (h₂ : d - K.1.1 ≤ r₂),
      divNAux y u r₁ K h₁ = divNAux y u r₂ K h₂
  | 0, 0, _, _, _ => rfl
  | 0, r₂ + 1, K, h₁, _ => by
      have hn : ¬ K.1.1 < d := by omega
      simp [divNAux, dif_neg hn]
  | r₁ + 1, 0, K, _, h₂ => by
      have hn : ¬ K.1.1 < d := by omega
      simp [divNAux, dif_neg hn]
  | r₁ + 1, r₂ + 1, K, _, _ => by
      simp only [divNAux]
      congr 1
      split_ifs with hK
      · refine Finset.sum_congr rfl fun j _ => congrArg (· * y j) (divNAux_indep y u r₁ r₂ _ _ _)
      · rfl

/-- Canonical polynomial fiber coordinate `divNWord y u K ∈ R`. -/
def divNWord {R : Type} [CommRing R] {m d : ℕ} (y : Fin m → R) (u : Word m d → R)
    (K : Word m d) : R :=
  divNAux y u (d - K.1.1) K le_rfl

lemma divNWord_eq {R : Type} [CommRing R] {m d : ℕ} (y : Fin m → R) (u : Word m d → R)
    (K : Word m d) :
    divNWord y u K = -u K + if hK : K.1.1 < d then
      ∑ j : Fin m, divNWord y u (snocWord K hK j) * y j else 0 := by
  have hstep : divNWord y u K = divNAux y u (d - K.1.1 + 1) K (Nat.le_succ _) :=
    divNAux_indep y u _ _ K _ _
  rw [hstep]
  simp only [divNAux]
  congr 1
  split_ifs with hK
  · refine Finset.sum_congr rfl fun j _ => congrArg (· * y j) (divNAux_indep y u _ _ _ _ _)
  · rfl

lemma divNWord_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m d : ℕ}
    (y : Fin m → R) (u : Word m d → R) (K : Word m d) :
    divNWord (fun j => φ (y j)) (fun I => φ (u I)) K = φ (divNWord y u K) := by
  suffices h : ∀ (rem : ℕ) (K : Word m d) (hr : d - K.1.1 ≤ rem),
      divNAux (fun j => φ (y j)) (fun I => φ (u I)) rem K hr = φ (divNAux y u rem K hr) from
    h (d - K.1.1) K le_rfl
  intro rem
  induction rem with
  | zero => intro K _; simp [divNAux]
  | succ rem ih =>
    intro K hr
    simp only [divNAux, map_add, map_neg]
    congr 1
    split_ifs with hK
    · simp only [map_sum, map_mul, ih]
    · exact (map_zero φ).symm

lemma map_eq_eval₂_C_X {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (p : MvPolynomial σ A) :
    MvPolynomial.map φ p = MvPolynomial.eval₂ (MvPolynomial.C.comp φ) MvPolynomial.X p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add u v hu hv => rw [map_add, MvPolynomial.eval₂_add, hu, hv]
  | mul_X u i hu => rw [map_mul, MvPolynomial.map_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hu]

lemma sum_word_dite_pos {R : Type} [AddCommMonoid R] {m d : ℕ} (F : PWord m d → R) :
    (∑ I : Word m d, if h : 0 < I.1.1 then F ⟨I, h⟩ else 0) = ∑ P : PWord m d, F P := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : Word m d => 0 < I.1.1),
    Finset.sum_eq_zero (s := Finset.univ.filter fun I : Word m d => ¬ 0 < I.1.1)
      (fun I hI => dif_neg (Finset.mem_filter.mp hI).2), add_zero]
  refine (Finset.sum_bij (fun (P : PWord m d) _ => P.1)
    (fun P _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2⟩)
    (fun _ _ _ _ => Subtype.ext)
    (fun I hI => ⟨⟨I, (Finset.mem_filter.mp hI).2⟩, Finset.mem_univ _, rfl⟩)
    (fun P _ => ?_)).symm
  simp only [dif_pos P.2]

lemma sum_word_dite_lt {R : Type} [AddCommMonoid R] {m d : ℕ}
    (F : ∀ I : Word m d, I.1.1 < d → R) :
    (∑ I : Word m d, if h : I.1.1 < d then F I h else 0) =
      ∑ I : {K : Word m d // K.1.1 < d}, F I.1 I.2 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : Word m d => I.1.1 < d),
    Finset.sum_eq_zero (s := Finset.univ.filter fun I : Word m d => ¬ I.1.1 < d)
      (fun I hI => dif_neg (Finset.mem_filter.mp hI).2), add_zero]
  refine (Finset.sum_bij (fun (I : {K : Word m d // K.1.1 < d}) _ => I.1)
    (fun I _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.2⟩)
    (fun _ _ _ _ => Subtype.ext)
    (fun I hI => ⟨⟨I, (Finset.mem_filter.mp hI).2⟩, Finset.mem_univ _, rfl⟩)
    (fun I _ => ?_)).symm
  simp only [dif_pos I.2]

lemma deg_X_le_one {A σ : Type} [CommRing A] (t : σ) :
    (MvPolynomial.X t : MvPolynomial σ A).totalDegree ≤ 1 := by
  by_cases hnt : Nontrivial A
  · exact le_of_eq (MvPolynomial.totalDegree_X t)
  · have _ : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim (MvPolynomial.X t : MvPolynomial σ A) 0]; simp

lemma deg_CX_le_one {A σ : Type} [CommRing A] (c : A) (t : σ) :
    (MvPolynomial.C c * MvPolynomial.X t : MvPolynomial σ A).totalDegree ≤ 1 :=
  le_trans (MvPolynomial.totalDegree_mul _ _)
    (by rw [MvPolynomial.totalDegree_C, zero_add]; exact deg_X_le_one t)

lemma deg_affine_le_one {A σ ι : Type} [CommRing A] (s : Finset ι)
    (c₀ : A) (c : ι → A) (v : ι → σ) :
    (MvPolynomial.C c₀ + ∑ i ∈ s, MvPolynomial.C (c i) * MvPolynomial.X (v i) :
      MvPolynomial σ A).totalDegree ≤ 1 :=
  le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1)
      (le_trans (MvPolynomial.totalDegree_finsetSum _ _)
        (Finset.sup_le fun i _ => deg_CX_le_one (c i) (v i))))

lemma deg_coactU_le_one {A σ ι₁ : Type} [CommRing A]
    (s₁ : Finset ι₁) (r₁ : ι₁ → A) (v₁ : ι₁ → σ) (b₁ : ι₁ → A)
    (cSub : MvPolynomial σ A) (hcSub : cSub.totalDegree ≤ 1)
    (cAdd : MvPolynomial σ A) (hcAdd : cAdd.totalDegree ≤ 1) :
    ((∑ i ∈ s₁, MvPolynomial.C (r₁ i) * (MvPolynomial.X (v₁ i) + MvPolynomial.C (b₁ i))) -
      cSub + cAdd).totalDegree ≤ 1 := by
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ hcAdd)
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ hcSub)
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le (deg_X_le_one (v₁ i)) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))

lemma tri_rearrange {G : Type} [AddCommGroup G] (x c s b t : G) :
    (x + c + s) - b + t = x + (c + s - b + t) := by abel

lemma eval_list_prod_X {R σ : Type} [CommRing R] [Algebra ℂ R] (z : σ → R) {m : ℕ}
    (v : Fin m → σ) (L : List (Fin m)) :
    MvPolynomial.eval₂ (algebraMap ℂ R) z
      ((L.map fun j : Fin m => (MvPolynomial.X (v j) : MvPolynomial σ ℂ)).prod) =
      (L.map fun j => z (v j)).prod := by
  induction L with
  | nil => exact MvPolynomial.eval₂_one _ _
  | cons j js ih =>
    rw [List.map_cons, List.prod_cons, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      ih, List.map_cons, List.prod_cons]

lemma split_unitri_sum {A σ : Type} [CommRing A] {N : ℕ}
    (c : Fin N → A) (v : Fin N → MvPolynomial σ A) (r : Fin N)
    (hdiag : c r = 1) (htri : ∀ s : Fin N, r < s → c s = 0) :
    (∑ s : Fin N, MvPolynomial.C (c s) * v s) =
      v r + ∑ s : {t : Fin N // t < r}, MvPolynomial.C (c s.1) * v s.1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hdiag, MvPolynomial.C_1, one_mul]
  congr 1
  have hsub : (∑ s : {t : Fin N // t < r}, MvPolynomial.C (c s.1) * v s.1) =
      ∑ s ∈ Finset.univ.filter (fun t : Fin N => t < r), MvPolynomial.C (c s) * v s :=
    Finset.sum_bij (fun (s : {t : Fin N // t < r}) _ => s.1)
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
      (fun _ _ _ _ => Subtype.ext)
      (fun s hs => ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsub]
  refine (Finset.sum_subset
    (fun s hs => Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hs).2, Finset.mem_univ _⟩)
    (fun s hs hns => ?_)).symm
  have hne : s ≠ r := (Finset.mem_erase.mp hs).1
  have hnl : ¬ s < r := fun h => hns (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [htri s (lt_of_le_of_ne (le_of_not_gt hnl) hne.symm), MvPolynomial.C_0, zero_mul]

lemma wordToList_snoc {m d : ℕ} (I₀ : Word m d) (hI : I₀.1.1 < d) (p : Fin m) :
    wordToList (snocWord I₀ hI p) = wordToList I₀ ++ [p] := by
  rcases I₀ with ⟨⟨k, hk⟩, f⟩
  apply List.ext_getElem
  · simp [wordToList, snocWord]
  · intro idx h1 h2
    simp only [wordToList, snocWord, List.getElem_ofFn, Fin.snoc]
    by_cases hlt : idx < k
    · rw [dif_pos hlt, List.getElem_append_left (by simp; exact hlt)]; simp
    · have heq : idx = k := by simp [wordToList, snocWord] at h1; omega
      subst heq
      rw [dif_neg (lt_irrefl idx), List.getElem_append_right (by simp)]; simp

lemma wordToList_pword {m d : ℕ} (P : PWord m d) :
    wordToList P.1 = wordToList (initWord P) ++ [lastLetter P] := by
  conv_lhs => rw [← snocWord_init_last P]
  exact wordToList_snoc (initWord P) (initWord_lt P) (lastLetter P)

lemma sum_word_snoc {R : Type} [AddCommMonoid R] {m d : ℕ}
    (F : PWord m d → Word m d → Fin m → R) :
    (∑ I : Word m d, if h : I.1.1 < d then
      ∑ p : Fin m, F ⟨snocWord I h p, snocWord_pos I h p⟩ I p else 0) =
      ∑ P : PWord m d, F P (initWord P) (lastLetter P) := by
  let Slt := {I : Word m d // I.1.1 < d}
  let eqv : Slt × Fin m ≃ PWord m d :=
    { toFun := fun Ip => ⟨snocWord Ip.1.1 Ip.1.2 Ip.2, snocWord_pos Ip.1.1 Ip.1.2 Ip.2⟩
      invFun := fun P => (⟨initWord P, initWord_lt P⟩, lastLetter P)
      left_inv := fun ⟨⟨I, hI⟩, p⟩ =>
        Prod.ext (Subtype.ext (initWord_snoc I hI p)) (lastLetter_snoc I hI p)
      right_inv := fun P => Subtype.ext (snocWord_init_last P) }
  have h1 : (∑ I : Word m d, if h : I.1.1 < d then
      ∑ p : Fin m, F ⟨snocWord I h p, snocWord_pos I h p⟩ I p else 0) =
      ∑ Ip : Slt × Fin m, F (eqv Ip) Ip.1.1 Ip.2 := by
    rw [Fintype.sum_prod_type]
    exact sum_word_dite_lt (fun I h => ∑ p : Fin m, F ⟨snocWord I h p, snocWord_pos I h p⟩ I p)
  rw [h1, ← Equiv.sum_comp eqv (fun P : PWord m d => F P (initWord P) (lastLetter P))]
  refine Finset.sum_congr rfl fun ⟨⟨I, hI⟩, p⟩ _ => ?_
  have hi : initWord (eqv (⟨I, hI⟩, p)) = I := initWord_snoc I hI p
  have hl : lastLetter (eqv (⟨I, hI⟩, p)) = p := lastLetter_snoc I hI p
  rw [hi, hl]

lemma rhoList_pword_eq {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] {m d : ℕ}
    (g : A →ₐ[ℂ] R) (ai : Fin m → A) (Li : Fin m → Fin m → A)
    (P : PWord m d) (K : Word m d) :
    g (rhoList ai Li (wordToList P.1) (wordToList K)) =
      g (ai (lastLetter P)) * g (rhoList ai Li (wordToList (initWord P)) (wordToList K)) +
        if hpos : 0 < K.1.1 then
          g (Li (lastLetter P) (lastLetter ⟨K, hpos⟩)) *
            g (rhoList ai Li (wordToList (initWord P)) (wordToList (initWord ⟨K, hpos⟩)))
        else 0 := by
  rw [wordToList_pword P, rhoList_append_singleton, map_add, map_mul]
  congr 1
  by_cases hpos : 0 < K.1.1
  · have hrevK : (wordToList K).reverse =
        lastLetter ⟨K, hpos⟩ :: (wordToList (initWord ⟨K, hpos⟩)).reverse := by
      change (wordToList (⟨K, hpos⟩ : PWord m d).1).reverse = _
      rw [wordToList_pword ⟨K, hpos⟩, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
    rw [dif_pos hpos, hrevK]; dsimp only
    rw [List.reverse_reverse, map_mul, mul_comm]
  · have hk0 : K.1.1 = 0 := by omega
    have hnil : wordToList K = [] :=
      List.eq_nil_of_length_eq_zero (by simp [wordToList, hk0])
    rw [dif_neg hpos, hnil, List.reverse_nil, map_zero]

lemma psiZ_actN_eq {R : Type} [CommRing R] {m d M : ℕ} (eM : Fin M ≃ PWord m d)
    (e : Fin M → R) (y : Fin m → R) (u : Word m d → R) :
    (∑ K : Word m d,
      (u K - (if hpos : 0 < K.1.1 then e (eM.symm ⟨K, hpos⟩) else 0) +
        (if hlt : K.1.1 < d then
          ∑ j : Fin m, e (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩) * y j else 0)) *
        ((wordToList K).map y).prod) =
      ∑ K : Word m d, u K * ((wordToList K).map y).prod := by
  have hsnoc_prod : ∀ (K : Word m d) (hK : K.1.1 < d) (j : Fin m),
      ((wordToList (snocWord K hK j)).map y).prod = ((wordToList K).map y).prod * y j := by
    intro K hK j
    rw [wordToList_snoc K hK j, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]
  have hsplit : (∑ K : Word m d,
      (u K - (if hpos : 0 < K.1.1 then e (eM.symm ⟨K, hpos⟩) else 0) +
        (if hlt : K.1.1 < d then
          ∑ j : Fin m, e (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩) * y j else 0)) *
        ((wordToList K).map y).prod) =
      (∑ K : Word m d, u K * ((wordToList K).map y).prod) -
        (∑ K : Word m d, if h : 0 < K.1.1 then
          e (eM.symm ⟨K, h⟩) * ((wordToList K).map y).prod else 0) +
        (∑ K : Word m d, if h : K.1.1 < d then
          ∑ j : Fin m, e (eM.symm ⟨snocWord K h j, snocWord_pos K h j⟩) *
            ((wordToList (snocWord K h j)).map y).prod else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hp : 0 < K.1.1
    · by_cases hl : K.1.1 < d
      · simp only [dif_pos hp, dif_pos hl, add_mul, sub_mul, Finset.sum_mul, hsnoc_prod]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by ring)
      · simp only [dif_pos hp, dif_neg hl]; ring
    · by_cases hl : K.1.1 < d
      · simp only [dif_neg hp, dif_pos hl, add_mul, sub_mul, zero_mul, Finset.sum_mul, hsnoc_prod]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by ring)
      · simp only [dif_neg hp, dif_neg hl]; ring
  rw [hsplit]
  let F : PWord m d → R := fun P => e (eM.symm P) * ((wordToList P.1).map y).prod
  have h1 := sum_word_dite_pos F
  have h2 := sum_word_snoc (fun P (_ : Word m d) (_ : Fin m) => F P)
  dsimp only [F] at h1 h2
  rw [h1, h2, sub_add_cancel]

lemma divNWord_actN_sect {R : Type} [CommRing R] {m d M : ℕ} [DecidableEq (Word m d)]
    (eM : Fin M ≃ PWord m d) (e : Fin M → R) (y : Fin m → R) (z₀ : R) :
    (fun l : Fin M => divNWord y
      (fun K : Word m d =>
        (if K = emptyWord m d then z₀ else 0) -
          (if hpos : 0 < K.1.1 then e (eM.symm ⟨K, hpos⟩) else 0) +
          (if hlt : K.1.1 < d then
            ∑ j : Fin m, e (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩) * y j else 0))
      (eM l).1) = e := by
  have hne0 : ∀ {K : Word m d}, 0 < K.1.1 → K ≠ emptyWord m d :=
    fun h he => by rw [he] at h; exact lt_irrefl 0 h
  suffices hall : ∀ (rem : ℕ) (P : PWord m d), d - P.1.1.1 ≤ rem →
      divNWord y (fun K : Word m d =>
        (if K = emptyWord m d then z₀ else 0) -
          (if hpos : 0 < K.1.1 then e (eM.symm ⟨K, hpos⟩) else 0) +
          (if hlt : K.1.1 < d then
            ∑ j : Fin m, e (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩) * y j else 0))
        P.1 = e (eM.symm P) by
    funext l; simpa using hall (d - (eM l).1.1.1) (eM l) le_rfl
  intro rem
  induction rem with
  | zero =>
    intro P hrem
    have hnl : ¬ P.1.1.1 < d := by omega
    rw [divNWord_eq, dif_neg hnl, add_zero, if_neg (hne0 P.2), dif_pos P.2, dif_neg hnl]; ring
  | succ rem ih =>
    intro P hrem
    rw [divNWord_eq, if_neg (hne0 P.2), dif_pos P.2]
    by_cases hlt : P.1.1.1 < d
    · rw [dif_pos hlt, dif_pos hlt]
      have hse : (∑ j : Fin m, divNWord y _ (snocWord P.1 hlt j) * y j) =
          ∑ j : Fin m, e (eM.symm ⟨snocWord P.1 hlt j, snocWord_pos P.1 hlt j⟩) * y j :=
        Finset.sum_congr rfl fun j _ => congrArg (· * y j)
          (ih ⟨snocWord P.1 hlt j, snocWord_pos P.1 hlt j⟩ (by simp [snocWord]; omega))
      rw [hse]; ring
    · rw [dif_neg hlt, dif_neg hlt]; ring

lemma actN_divNWord_eq {R : Type} [CommRing R] {m d M : ℕ} [DecidableEq (Word m d)]
    (eM : Fin M ≃ PWord m d) (y : Fin m → R) (u : Word m d → R) :
    (fun K : Word m d =>
      (if K = emptyWord m d then ∑ I : Word m d, u I * ((wordToList I).map y).prod else 0) -
        (if hpos : 0 < K.1.1 then
          (fun l : Fin M => divNWord y u (eM l).1) (eM.symm ⟨K, hpos⟩) else 0) +
        (if hlt : K.1.1 < d then
          ∑ j : Fin m,
            (fun l : Fin M => divNWord y u (eM l).1)
              (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩) * y j
         else 0)) = u := by
  let e₀ : Fin M → R := fun l => divNWord y u (eM l).1
  let s₀ : R := ∑ I : Word m d, u I * ((wordToList I).map y).prod
  let u' : Word m d → R := fun K =>
    (if K = emptyWord m d then s₀ else 0) -
      (if hpos : 0 < K.1.1 then e₀ (eM.symm ⟨K, hpos⟩) else 0) +
      (if hlt : K.1.1 < d then
        ∑ j : Fin m, e₀ (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩) * y j else 0)
  change u' = u
  have hpos_of_ne : ∀ {K : Word m d}, K ≠ emptyWord m d → 0 < K.1.1 := by
    rintro ⟨⟨k, hk⟩, f⟩ hne; by_contra h0; have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    subst hk0; apply hne; dsimp [emptyWord]; congr 1; funext r; exact Fin.elim0 r
  have hpos_eq : ∀ K : Word m d, K ≠ emptyWord m d → u' K = u K := fun K hne => by
    have hpos := hpos_of_ne hne
    dsimp only [u', e₀]
    rw [if_neg hne, dif_pos hpos, Equiv.apply_symm_apply, divNWord_eq y u K]
    by_cases hlt : K.1.1 < d
    · rw [dif_pos hlt, dif_pos hlt]
      have hs : (∑ j : Fin m, divNWord y u (eM (eM.symm ⟨snocWord K hlt j,
          snocWord_pos K hlt j⟩)).1 * y j) =
          ∑ j : Fin m, divNWord y u (snocWord K hlt j) * y j :=
        Finset.sum_congr rfl fun j _ => by rw [Equiv.apply_symm_apply]
      rw [hs]; ring
    · rw [dif_neg hlt, dif_neg hlt]; ring
  have hpsi : (∑ K : Word m d, u' K * ((wordToList K).map y).prod) = s₀ := by
    refine (psiZ_actN_eq eM e₀ y (fun K => if K = emptyWord m d then s₀ else 0)).trans ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hnil : wordToList (emptyWord m d) = [] := rfl
    rw [hnil, List.map_nil, List.prod_nil, mul_one]
  have h0_eq : u' (emptyWord m d) = u (emptyWord m d) := by
    dsimp only [s₀] at hpsi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (emptyWord m d))] at hpsi
    conv_rhs at hpsi => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (emptyWord m d))]
    have hrest : (∑ K ∈ Finset.univ.erase (emptyWord m d), u' K * ((wordToList K).map y).prod) =
        ∑ K ∈ Finset.univ.erase (emptyWord m d), u K * ((wordToList K).map y).prod :=
      Finset.sum_congr rfl fun K hK => by rw [hpos_eq K (Finset.mem_erase.mp hK).1]
    rw [hrest] at hpsi
    have hnil : wordToList (emptyWord m d) = [] := rfl
    simpa [hnil] using add_right_cancel hpsi
  funext K
  by_cases hK : K = emptyWord m d
  · subst hK; exact h0_eq
  · exact hpos_eq K hK

lemma ite_map_zero {α R S : Type} [Zero R] [Zero S] (p : α → Prop) [DecidablePred p]
    (φ : R → S) (h0 : φ 0 = 0) (r : R) (a : α) :
    (if p a then φ r else 0) = φ (if p a then r else 0) := by
  by_cases h : p a
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, h0]

lemma eval_projPoly_last {R : Type} [CommRing R] [Algebra ℂ R] {m d W : ℕ}
    (eW : Fin W ≃ Word m d) (inY : Fin m → Fin (m + W)) (inU : Fin W → Fin (m + W))
    (z : Fin (m + W) → R) :
    MvPolynomial.eval₂ (algebraMap ℂ R) z
      (∑ r : Fin W, MvPolynomial.X (inU r) *
        ((wordToList (eW r)).map fun j : Fin m =>
          (MvPolynomial.X (inY j) : MvPolynomial (Fin (m + W)) ℂ)).prod) =
      ∑ K : Word m d, z (inU (eW.symm K)) *
        ((wordToList K).map fun j => z (inY j)).prod := by
  change MvPolynomial.eval₂Hom (algebraMap ℂ R) z _ = _
  rw [map_sum, ← Equiv.sum_comp eW]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Equiv.symm_apply_apply]
  change MvPolynomial.eval₂ (algebraMap ℂ R) z _ = _
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, eval_list_prod_X z inY (wordToList (eW r))]

/-- Upper-unipotent truncated tensor-word representation `τ : LinearRep G M` on `PWord m d`. -/
noncomputable def buildTauRep {G : AffineAlgGroup} {m d M : ℕ}
    (ai : Fin m → G.O) (Li : Fin m → Fin m → G.O) (eM : Fin M ≃ PWord m d)
    (hLi_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (j p : Fin m),
      (G.one R) (Li j p) = if j = p then 1 else 0)
    (hLi_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (j r : Fin m),
      (G.mul R g h) (Li j r) = ∑ p : Fin m, h (Li j p) * g (Li p r))
    (hrho_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (u v : List (Fin m)),
      (G.one R) (rhoList ai Li u v) = if u = v then 1 else 0)
    (hrho_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R)
      (d' : ℕ) (u v : List (Fin m)), u.length ≤ d' →
      (G.mul R g h) (rhoList ai Li u v) =
        ∑ K : Word m d', h (rhoList ai Li u (wordToList K)) *
          g (rhoList ai Li (wordToList K) v)) :
    LinearRep G M :=
  let tauWord : PWord m d → PWord m d → G.O := fun J I =>
    rhoList ai Li (wordToList (initWord I)) (wordToList (initWord J)) *
      Li (lastLetter I) (lastLetter J)
  { mat := fun l₂ l₁ => tauWord (eM l₂) (eM l₁)
    map_one := fun R _ _ => by
      classical
      ext l₂ l₁
      simp only [evalMatrix, tauWord, map_mul, hrho_one, hLi_one, Matrix.one_apply]
      by_cases he : l₂ = l₁
      · subst he; simp
      · rw [if_neg he]
        by_cases hi : wordToList (initWord (eM l₁)) = wordToList (initWord (eM l₂))
        · have hinit_eq : initWord (eM l₁) = initWord (eM l₂) := wordToList_injective hi
          have hlast_ne : lastLetter (eM l₁) ≠ lastLetter (eM l₂) := fun hll => by
            apply he; apply eM.injective
            have h1 := snocWord_init_last (eM l₁)
            have h2 := snocWord_init_last (eM l₂)
            have hsn_congr : ∀ (K₁ K₂ : Word m d) (hK₁ : K₁.1.1 < d) (hK₂ : K₂.1.1 < d)
                (r₁ r₂ : Fin m), K₁ = K₂ → r₁ = r₂ →
                snocWord K₁ hK₁ r₁ = snocWord K₂ hK₂ r₂ := by
              intro K₁ K₂ _ _ r₁ r₂ hK hr; subst hK; subst hr; rfl
            have hval : (eM l₁).1 = (eM l₂).1 := by
              rw [← h1, ← h2]; exact hsn_congr _ _ _ _ _ _ hinit_eq hll
            exact Subtype.ext hval.symm
          simp [hi, hlast_ne]
        · simp [hi]
    map_mul := fun R _ _ g h => by
      classical
      ext l₂ l₁
      have hd_pos : 0 < d := lt_of_lt_of_le (eM l₁).2 (Nat.le_of_lt_succ (eM l₁).1.1.2)
      have hlen1 : (wordToList (initWord (eM l₁))).length ≤ d - 1 := by
        have := initWord_lt (eM l₁)
        simp only [wordToList, List.length_ofFn]; omega
      simp only [evalMatrix, Matrix.mul_apply, tauWord, map_mul,
        hrho_mul g h (d - 1) _ _ hlen1, hLi_mul g h]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      let pEquiv : Word m (d - 1) × Fin m ≃ PWord m d :=
        { toFun := fun ⟨K, r⟩ =>
            let Kd : Word m d := ⟨⟨K.1.1, by omega⟩, K.2⟩
            ⟨snocWord Kd (by dsimp [Kd]; omega) r, snocWord_pos Kd (by dsimp [Kd]; omega) r⟩
          invFun := fun P =>
            (⟨⟨(initWord P).1.1, by have := initWord_lt P; omega⟩, (initWord P).2⟩,
             lastLetter P)
          left_inv := fun ⟨⟨⟨k, hk⟩, f⟩, r⟩ => by
            have hsn := initWord_snoc (d := d) ⟨⟨k, by omega⟩, f⟩ (by dsimp; omega) r
            have hll := lastLetter_snoc (d := d) ⟨⟨k, by omega⟩, f⟩ (by dsimp; omega) r
            apply Prod.ext
            · have hconv : ∀ (w₁ w₂ : Word m d) (h₁ : w₁.1.1 < d - 1 + 1)
                  (h₂ : w₂.1.1 < d - 1 + 1), w₁ = w₂ →
                  (⟨⟨w₁.1.1, h₁⟩, w₁.2⟩ : Word m (d - 1)) = ⟨⟨w₂.1.1, h₂⟩, w₂.2⟩ := by
                intro w₁ w₂ _ _ hw; subst hw; rfl
              exact hconv _ ⟨⟨k, by omega⟩, f⟩ _ hk hsn
            · exact hll
          right_inv := fun P => Subtype.ext (snocWord_init_last P) }
      symm
      have hre1 : (∑ l : Fin M, g (tauWord (eM l₂) (eM l)) * h (tauWord (eM l) (eM l₁))) =
          ∑ P : PWord m d, g (tauWord (eM l₂) P) * h (tauWord P (eM l₁)) :=
        Equiv.sum_comp eM (fun P => g (tauWord (eM l₂) P) * h (tauWord P (eM l₁)))
      have hre2 : (∑ P : PWord m d, g (tauWord (eM l₂) P) * h (tauWord P (eM l₁))) =
          ∑ Kr : Word m (d - 1) × Fin m,
            g (tauWord (eM l₂) (pEquiv Kr)) * h (tauWord (pEquiv Kr) (eM l₁)) :=
        (Equiv.sum_comp pEquiv
          (fun P => g (tauWord (eM l₂) P) * h (tauWord P (eM l₁)))).symm
      simp only [tauWord, map_mul] at hre1 hre2
      rw [hre1, hre2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun r _ => ?_
      have hinitP : wordToList (initWord (pEquiv (K, r))) = wordToList K := by
        change wordToList (initWord ⟨snocWord _ _ r, _⟩) = wordToList K
        rw [initWord_snoc]; rfl
      have hlastP : lastLetter (pEquiv (K, r)) = r :=
        lastLetter_snoc (d := d) ⟨⟨K.1.1, by omega⟩, K.2⟩ (by dsimp; omega) r
      simp only [hinitP, hlastP]; ring }

/-- Pointwise affine `G`-action on tensor-word coordinates `Word m d → R`. -/
noncomputable def twActGU {G : AffineAlgGroup} {m d : ℕ}
    (ai : Fin m → G.O) (Li : Fin m → Fin m → G.O) (q : MvPolynomial (Fin m) G.O)
    {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.O →ₐ[ℂ] R) (u : Word m d → R) (K : Word m d) : R :=
  ∑ I : Word m d,
    (u I + sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) I) *
      g (rhoList ai Li (wordToList I) (wordToList K))

/-- Pointwise vector-group `𝔾_a^M`-action on tensor-word coordinates `Word m d → R`. -/
noncomputable def twActNU {m d M : ℕ} (eM : Fin M ≃ PWord m d)
    {R : Type} [CommRing R]
    (e : Fin M → R) (y : Fin m → R) (u : Word m d → R) (K : Word m d) : R :=
  u K - (if hpos : 0 < K.1.1 then e (eM.symm ⟨K, hpos⟩) else 0) +
    (if hlt : K.1.1 < d then
      ∑ j : Fin m, e (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩) * y j else 0)

/-- Multiplicativity `twActGU (g * h) u = twActGU g (twActGU h u)` for a degree-`≤ d` 1-cocycle. -/
lemma twActGU_mul {G : AffineAlgGroup} {m d : ℕ}
    (a ai : Fin m → G.O) (L Li : Fin m → Fin m → G.O)
    (q : MvPolynomial (Fin m) G.O) (hq_deg : q.totalDegree ≤ d)
    (ha_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (j : Fin m), (G.one R) (a j) = 0)
    (hL_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (j p : Fin m),
      (G.one R) (L j p) = if j = p then 1 else 0)
    (ha_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (j : Fin m),
      (G.mul R g h) (a j) = g (a j) + ∑ p : Fin m, g (L j p) * h (a p))
    (hL_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (j r : Fin m),
      (G.mul R g h) (L j r) = ∑ p : Fin m, g (L j p) * h (L p r))
    (hai_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (j : Fin m),
      g (ai j) = (G.inv R g) (a j))
    (hLi_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (j p : Fin m),
      g (Li j p) = (G.inv R g) (L j p))
    (hq_map_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R),
      MvPolynomial.map (G.mul R g h).toRingHom q =
        MvPolynomial.map h.toRingHom q +
          MvPolynomial.eval₂ MvPolynomial.C
            (fun j : Fin m => MvPolynomial.C (h (a j)) +
              ∑ p : Fin m, MvPolynomial.C (h (L j p)) * MvPolynomial.X p)
            (MvPolynomial.map g.toRingHom q))
    (hrho_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R)
      (d' : ℕ) (u v : List (Fin m)), u.length ≤ d' →
      (G.mul R g h) (rhoList ai Li u v) =
        ∑ K : Word m d', h (rhoList ai Li u (wordToList K)) *
          g (rhoList ai Li (wordToList K) v))
    {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (u : Word m d → R) :
    twActGU ai Li q (G.mul R g h) u = twActGU ai Li q g (twActGU ai Li q h u) := by
  classical
  have hqg_deg : (MvPolynomial.map g.toRingHom q).totalDegree ≤ d :=
    le_trans (Finset.sup_le fun s hs =>
      MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ q hs)) hq_deg
  have hsig_add : ∀ (p₁ p₂ : MvPolynomial (Fin m) R) (I : Word m d),
      sigmaWord (d := d) (p₁ + p₂) I = sigmaWord (d := d) p₁ I + sigmaWord (d := d) p₂ I :=
    fun p₁ p₂ I => by simp [sigmaWord, MvPolynomial.coeff_add, smul_add]
  have hsig_mul : ∀ I : Word m d,
      sigmaWord (d := d) (MvPolynomial.map (G.mul R g h).toRingHom q) I =
        sigmaWord (d := d) (MvPolynomial.map h.toRingHom q) I +
          ∑ J : Word m d, sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) J *
            rhoList (fun j => h (a j)) (fun j p => h (L j p))
              (wordToList J) (wordToList I) := fun I => by
    rw [hq_map_mul, hsig_add]; congr 1
    exact (rhoPush_sigmaWord (fun j => h (a j)) (fun j p => h (L j p))
      (MvPolynomial.map g.toRingHom q) hqg_deg I).symm
  have hcancel : ∀ (J L₀ : Word m d),
      (∑ I : Word m d,
        rhoList (fun j => h (a j)) (fun j p => h (L j p)) (wordToList J) (wordToList I) *
          h (rhoList ai Li (wordToList I) (wordToList L₀))) =
        if J = L₀ then 1 else 0 := fun J L₀ => by
    have hlenJ : (wordToList J).length ≤ d := by
      simp only [wordToList, List.length_ofFn]; exact Nat.le_of_lt_succ J.1.2
    have hmap : ∀ I : Word m d, h (rhoList ai Li (wordToList I) (wordToList L₀)) =
        rhoList (fun j => h (ai j)) (fun j p => h (Li j p))
          (wordToList I) (wordToList L₀) := fun I => map_rhoList h.toRingHom _ _ _ _
    simp only [hmap]; rw [rhoList_comp _ _ _ _ d _ _ hlenJ]
    have ha_c : (fun j : Fin m => h (a j) + ∑ p : Fin m, h (L j p) * h (ai p)) =
        (0 : Fin m → R) := funext fun j => by
      simp only [hai_eval, ← ha_mul h (G.inv R h), group_mul_inv_cancel, ha_one, Pi.zero_apply]
    have hL_c : (fun j r : Fin m => ∑ p : Fin m, h (L j p) * h (Li p r)) =
        fun j r => if j = r then (1 : R) else 0 := funext fun j => funext fun r => by
      simp only [hLi_eval, ← hL_mul h (G.inv R h), group_mul_inv_cancel, hL_one]
    rw [ha_c, hL_c, rhoList_id]
    by_cases hJL : J = L₀
    · subst hJL; simp
    · rw [if_neg hJL, if_neg (fun he => hJL (wordToList_injective he))]
  funext K
  have hstep1 : twActGU ai Li q (G.mul R g h) u K =
      ∑ L₀ : Word m d,
        (∑ I : Word m d,
          (u I + sigmaWord (d := d) (MvPolynomial.map (G.mul R g h).toRingHom q) I) *
            h (rhoList ai Li (wordToList I) (wordToList L₀))) *
          g (rhoList ai Li (wordToList L₀) (wordToList K)) := by
    dsimp only [twActGU]
    calc ∑ I : Word m d,
          (u I + sigmaWord (d := d) (MvPolynomial.map (G.mul R g h).toRingHom q) I) *
            (G.mul R g h) (rhoList ai Li (wordToList I) (wordToList K))
        = ∑ I : Word m d, ∑ L₀ : Word m d,
            ((u I + sigmaWord (d := d) (MvPolynomial.map (G.mul R g h).toRingHom q) I) *
              h (rhoList ai Li (wordToList I) (wordToList L₀))) *
              g (rhoList ai Li (wordToList L₀) (wordToList K)) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          have hlenI : (wordToList I).length ≤ d := by
            simp only [wordToList, List.length_ofFn]; exact Nat.le_of_lt_succ I.1.2
          rw [hrho_mul g h d _ _ hlenI, Finset.mul_sum]
          exact Finset.sum_congr rfl fun L₀ _ => (mul_assoc _ _ _).symm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun L₀ _ => (Finset.sum_mul _ _ _).symm
  rw [hstep1]; dsimp only [twActGU]
  refine Finset.sum_congr rfl fun L₀ _ => congrArg (· * _) ?_
  have hsplit : (∑ I : Word m d,
      (u I + sigmaWord (d := d) (MvPolynomial.map (G.mul R g h).toRingHom q) I) *
        h (rhoList ai Li (wordToList I) (wordToList L₀))) =
      (∑ I : Word m d,
        (u I + sigmaWord (d := d) (MvPolynomial.map h.toRingHom q) I) *
          h (rhoList ai Li (wordToList I) (wordToList L₀))) +
      ∑ J : Word m d, sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) J *
        (∑ I : Word m d,
          rhoList (fun j => h (a j)) (fun j p => h (L j p)) (wordToList J) (wordToList I) *
            h (rhoList ai Li (wordToList I) (wordToList L₀))) := by
    simp only [hsig_mul, ← add_assoc, add_mul, Finset.sum_add_distrib]
    congr 1; simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  rw [hsplit]; congr 1
  simp only [hcancel, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Semidirect intertwining `twActGU g (twActNU e y u) = twActNU (τ(g) e) (g · y) (twActGU g u)`. -/
lemma twActGU_conj_twActNU {G : AffineAlgGroup} {m d M : ℕ}
    (ai : Fin m → G.O) (Li : Fin m → Fin m → G.O) (q : MvPolynomial (Fin m) G.O)
    (eM : Fin M ≃ PWord m d) (tauMat : Matrix (Fin M) (Fin M) G.O)
    (htauMat : ∀ l₂ l₁ : Fin M, tauMat l₂ l₁ =
      rhoList ai Li (wordToList (initWord (eM l₁))) (wordToList (initWord (eM l₂))) *
        Li (lastLetter (eM l₁)) (lastLetter (eM l₂)))
    {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (e : Fin M → R)
    (y gy : Fin m → R)
    (hinv_y : ∀ j : Fin m, g (ai j) + ∑ p : Fin m, g (Li j p) * gy p = y j)
    (u : Word m d → R) :
    twActGU ai Li q g (twActNU eM e y u) =
      twActNU eM (matVec (evalMatrix g tauMat) e) gy (twActGU ai Li q g u) := by
  classical
  have htauP : ∀ J : PWord m d,
      matVec (evalMatrix g tauMat) e (eM.symm J) =
        ∑ P : PWord m d, e (eM.symm P) *
          g (rhoList ai Li (wordToList (initWord P)) (wordToList (initWord J))) *
          g (Li (lastLetter P) (lastLetter J)) := fun J => by
    simp only [matVec, evalMatrix, htauMat, Equiv.apply_symm_apply, map_mul]
    rw [← Equiv.sum_comp eM.symm]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [Equiv.apply_symm_apply]; ring
  funext K
  have hdiff : twActGU ai Li q g (twActNU eM e y u) K = twActGU ai Li q g u K +
      (-(∑ I : Word m d, (if h : 0 < I.1.1 then
          e (eM.symm ⟨I, h⟩) * g (rhoList ai Li (wordToList I) (wordToList K)) else 0)) +
       (∑ I : Word m d, (if h : I.1.1 < d then
          ∑ p : Fin m, e (eM.symm ⟨snocWord I h p, snocWord_pos I h p⟩) * y p *
            g (rhoList ai Li (wordToList I) (wordToList K)) else 0))) := by
    dsimp only [twActGU, twActNU]
    calc ∑ I : Word m d,
          (u I - (if h : 0 < I.1.1 then e (eM.symm ⟨I, h⟩) else 0) +
            (if h : I.1.1 < d then
              ∑ p : Fin m, e (eM.symm ⟨snocWord I h p, snocWord_pos I h p⟩) * y p else 0) +
            sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) I) *
            g (rhoList ai Li (wordToList I) (wordToList K))
        = ∑ I : Word m d,
            (((u I + sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) I) *
                g (rhoList ai Li (wordToList I) (wordToList K))) +
             (-(if h : 0 < I.1.1 then
                e (eM.symm ⟨I, h⟩) * g (rhoList ai Li (wordToList I) (wordToList K)) else 0) +
              (if h : I.1.1 < d then
                ∑ p : Fin m, e (eM.symm ⟨snocWord I h p, snocWord_pos I h p⟩) * y p *
                  g (rhoList ai Li (wordToList I) (wordToList K)) else 0))) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hp : 0 < I.1.1
          · by_cases hl : I.1.1 < d
            · simp only [dif_pos hp, dif_pos hl, add_mul, sub_mul, Finset.sum_mul]; ring
            · simp only [dif_pos hp, dif_neg hl]; ring
          · by_cases hl : I.1.1 < d
            · simp only [dif_neg hp, dif_pos hl, add_mul, sub_mul, Finset.sum_mul]; ring
            · simp only [dif_neg hp, dif_neg hl]; ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hdiff,
    sum_word_dite_pos (fun P => e (eM.symm P) * g (rhoList ai Li (wordToList P.1) (wordToList K))),
    sum_word_snoc (fun P I p => e (eM.symm P) * y p * g (rhoList ai Li (wordToList I) (wordToList K)))]
  dsimp only [twActNU]
  rw [sub_eq_add_neg, add_assoc]
  refine congrArg (twActGU ai Li q g u K + ·) ?_
  have hcomb : -(∑ P : PWord m d,
        e (eM.symm P) * g (rhoList ai Li (wordToList P.1) (wordToList K))) +
      (∑ P : PWord m d,
        e (eM.symm P) * y (lastLetter P) *
          g (rhoList ai Li (wordToList (initWord P)) (wordToList K))) =
      ∑ P : PWord m d, e (eM.symm P) *
        (-g (rhoList ai Li (wordToList P.1) (wordToList K)) +
          y (lastLetter P) * g (rhoList ai Li (wordToList (initWord P)) (wordToList K))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  rw [hcomb]
  have hterm : ∀ P : PWord m d,
      e (eM.symm P) * (-g (rhoList ai Li (wordToList P.1) (wordToList K)) +
        y (lastLetter P) * g (rhoList ai Li (wordToList (initWord P)) (wordToList K))) =
      -(if hpos : 0 < K.1.1 then
          e (eM.symm P) *
            g (rhoList ai Li (wordToList (initWord P)) (wordToList (initWord ⟨K, hpos⟩))) *
            g (Li (lastLetter P) (lastLetter ⟨K, hpos⟩))
        else 0) +
      (if hlt : K.1.1 < d then
        ∑ r : Fin m,
          (e (eM.symm P) *
            g (rhoList ai Li (wordToList (initWord P))
              (wordToList (initWord ⟨snocWord K hlt r, snocWord_pos K hlt r⟩))) *
            g (Li (lastLetter P)
              (lastLetter ⟨snocWord K hlt r, snocWord_pos K hlt r⟩))) * gy r
       else 0) := fun P => by
    rw [rhoList_pword_eq g ai Li P K, ← hinv_y (lastLetter P)]
    have hpart2 : e (eM.symm P) *
        ((∑ r : Fin m, g (Li (lastLetter P) r) * gy r) *
          g (rhoList ai Li (wordToList (initWord P)) (wordToList K))) =
        if hlt : K.1.1 < d then
          ∑ r : Fin m,
            (e (eM.symm P) *
              g (rhoList ai Li (wordToList (initWord P))
                (wordToList (initWord ⟨snocWord K hlt r, snocWord_pos K hlt r⟩))) *
              g (Li (lastLetter P)
                (lastLetter ⟨snocWord K hlt r, snocWord_pos K hlt r⟩))) * gy r
        else 0 := by
      by_cases hlt : K.1.1 < d
      · rw [dif_pos hlt, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [initWord_snoc, lastLetter_snoc]; ring
      · rw [dif_neg hlt]
        have hgt : (wordToList (initWord P)).length < (wordToList K).length := by
          have := initWord_lt P
          simp only [wordToList, List.length_ofFn]; omega
        rw [rhoList_len_gt ai Li _ _ hgt, map_zero, mul_zero, mul_zero]
    rw [← hpart2]
    by_cases hpos : 0 < K.1.1
    · rw [dif_pos hpos, dif_pos hpos]; ring
    · rw [dif_neg hpos, dif_neg hpos]; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  · refine congrArg Neg.neg ?_
    by_cases hpos : 0 < K.1.1
    · rw [dif_pos hpos, htauP ⟨K, hpos⟩]
      exact Finset.sum_congr rfl fun P _ => dif_pos hpos
    · rw [dif_neg hpos]; exact Finset.sum_eq_zero fun P _ => dif_neg hpos
  · by_cases hlt : K.1.1 < d
    · rw [dif_pos hlt]
      refine (Finset.sum_congr rfl fun P _ => dif_pos hlt).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [htauP ⟨snocWord K hlt r, snocWord_pos K hlt r⟩, Finset.sum_mul]
    · rw [dif_neg hlt]; exact Finset.sum_eq_zero fun P _ => dif_neg hlt

/-- Evaluation `G`-equivariance: `psiZ (g · y) (twActGU g u) = psiZ y u + q_g(y)`. -/
lemma twPsiZ_actGU {G : AffineAlgGroup} {m d : ℕ}
    (ai : Fin m → G.O) (Li : Fin m → Fin m → G.O)
    (q : MvPolynomial (Fin m) G.O) (hq_deg : q.totalDegree ≤ d)
    {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R)
    (y gy : Fin m → R)
    (hinv_y : ∀ j : Fin m, g (ai j) + ∑ p : Fin m, g (Li j p) * gy p = y j)
    (u : Word m d → R) :
    (∑ K : Word m d, twActGU ai Li q g u K * ((wordToList K).map gy).prod) =
      (∑ K : Word m d, u K * ((wordToList K).map y).prod) +
        MvPolynomial.eval₂ g.toRingHom y q := by
  calc (∑ K : Word m d, twActGU ai Li q g u K * ((wordToList K).map gy).prod)
      = ∑ I : Word m d,
          (u I + sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) I) *
            (∑ K : Word m d, g (rhoList ai Li (wordToList I) (wordToList K)) *
              ((wordToList K).map gy).prod) := by
        simp only [twActGU, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ I : Word m d,
          (u I + sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) I) *
            ((wordToList I).map y).prod := by
        refine Finset.sum_congr rfl fun I _ =>
          congrArg ((u I + sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) I) * ·) ?_
        have hlenI : (wordToList I).length ≤ d := by
          simp only [wordToList, List.length_ofFn]; exact Nat.le_of_lt_succ I.1.2
        have hmap : ∀ K : Word m d, g (rhoList ai Li (wordToList I) (wordToList K)) =
            rhoList (fun j => g (ai j)) (fun j p => g (Li j p))
              (wordToList I) (wordToList K) := fun K => map_rhoList g.toRingHom _ _ _ _
        simp only [hmap]; rw [rhoList_eval _ _ gy d _ hlenI]
        congr 1; apply List.map_congr_left; intro j _; exact hinv_y j
    _ = _ := by
        have hsp_sum : (∑ I : Word m d,
            (u I + sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) I) *
              ((wordToList I).map y).prod) =
            (∑ K : Word m d, u K * ((wordToList K).map y).prod) +
              ∑ I : Word m d, sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) I *
                ((wordToList I).map y).prod := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun I _ => add_mul _ _ _
        rw [hsp_sum]; congr 1
        have hqg_deg : (MvPolynomial.map g.toRingHom q).totalDegree ≤ d :=
          le_trans (Finset.sup_le fun s hs =>
            MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ q hs)) hq_deg
        have hev := eval_sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) hqg_deg y
        rw [MvPolynomial.eval_map] at hev; exact hev

/-- **Core One-Shot Tensor-Word Semidirect Linearization Theorem**: given an action `α` of `G` on
`ℂ^m` that is both affine linear and triangular, and a one-coordinate triangular extension `αExt`
on `ℂ^{m + 1}` with `z' = z + q(g; y)`, there exists an upper-triangular unipotent linear
representation `τ : G → U_M` and an action `α'` of `G ⋉_τ 𝔾_a^M` on `ℂ^{m + W}` that is BOTH
affine linear AND triangular, together with a `SplitSemidirectReduction αExt τ α'`. -/
lemma tensorWordStep {G : AffineAlgGroup} {m : ℕ} (α : AlgAction G m)
    (hLin : IsAffineLinear α) (hTri : IsTriangular α)
    (αExt : AlgAction G (m + 1)) (q : MvPolynomial (Fin m) G.O)
    (hinit : ∀ j : Fin m, αExt.coact j.castSucc = MvPolynomial.rename Fin.castSucc (α.coact j))
    (hlast : αExt.coact (Fin.last m) =
      MvPolynomial.X (Fin.last m) + MvPolynomial.rename Fin.castSucc q) :
    ∃ (M n' : ℕ) (τ : LinearRep G M) (α' : AlgAction (semidirectGroup τ) n'),
      IsUpperUnipotent τ.mat ∧ IsAffineLinear α' ∧ IsTriangular α' ∧
      Nonempty (SplitSemidirectReduction αExt τ α') := by
  classical
  -- Step 1: Extract lower-unitriangular coefficients `(a, L)` of `α` and `(ai, Li)` of `α⁻¹`.
  obtain ⟨a, L, hL_diag, hL_tri, hcoact⟩ := extract_unitriangular_linear α hLin hTri
  have hα_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (y : Fin m → R)
      (j : Fin m), evalCoact α.coact g y j = g (a j) + ∑ p : Fin m, g (L j p) * y p := by
    intro R _ _ g y j
    simp [evalCoact, hcoact j]
  have ha_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (j : Fin m), (G.one R) (a j) = 0 := by
    intro R _ _ j
    have h := congrFun (α.one_act R 0) j
    rw [hα_eval] at h; simpa using h
  have hL_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (j p : Fin m),
      (G.one R) (L j p) = if j = p then 1 else 0 := by
    intro R _ _ j p
    have h := congrFun (α.one_act R (fun r => if r = p then 1 else 0)) j
    rw [hα_eval, ha_one, zero_add] at h
    simpa [eq_comm] using h
  have ha_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (j : Fin m),
      (G.mul R g h) (a j) = g (a j) + ∑ p : Fin m, g (L j p) * h (a p) := by
    intro R _ _ g h j
    have hm := congrFun (α.mul_act R g h 0) j
    simp only [hα_eval, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hm
    exact hm
  have hL_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (j r : Fin m),
      (G.mul R g h) (L j r) = ∑ p : Fin m, g (L j p) * h (L p r) := by
    intro R _ _ g h j r
    have hm := congrFun (α.mul_act R g h (fun t => if t = r then 1 else 0)) j
    simp only [hα_eval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, mul_add, Finset.sum_add_distrib, ← add_assoc] at hm
    rw [ha_mul] at hm
    exact add_left_cancel hm
  let ai : Fin m → G.O := fun j => antipode G (a j)
  let Li : Fin m → Fin m → G.O := fun j p => antipode G (L j p)
  have hLi_diag : ∀ j : Fin m, Li j j = 1 := fun j => by simp [Li, hL_diag j]
  have hLi_tri : ∀ j p : Fin m, j < p → Li j p = 0 := fun j p h => by simp [Li, hL_tri j p h]
  have hai_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (j : Fin m),
      g (ai j) = (G.inv R g) (a j) := fun g j => by rw [inv_eq_comp_antipode]; rfl
  have hLi_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (j p : Fin m),
      g (Li j p) = (G.inv R g) (L j p) := fun g j p => by rw [inv_eq_comp_antipode]; rfl
  have hai_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (j : Fin m), (G.one R) (ai j) = 0 := by
    intro R _ _ j; rw [hai_eval, group_inv_one, ha_one]
  have hLi_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (j p : Fin m),
      (G.one R) (Li j p) = if j = p then 1 else 0 := by
    intro R _ _ j p; rw [hLi_eval, group_inv_one, hL_one]
  have hai_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (j : Fin m),
      (G.mul R g h) (ai j) = h (ai j) + ∑ p : Fin m, h (Li j p) * g (ai p) := by
    intro R _ _ g h j
    simp only [hai_eval, hLi_eval, group_inv_mul, ha_mul]
  have hLi_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (j r : Fin m),
      (G.mul R g h) (Li j r) = ∑ p : Fin m, h (Li j p) * g (Li p r) := by
    intro R _ _ g h j r
    simp only [hLi_eval, group_inv_mul, hL_mul]
  have hinv_y : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (y : Fin m → R)
      (j : Fin m), g (ai j) + ∑ p : Fin m, g (Li j p) * evalCoact α.coact g y p = y j := by
    intro R _ _ g y j
    simp only [hai_eval, hLi_eval, ← hα_eval (G.inv R g), ← α.mul_act, G.inv_mul_cancel, α.one_act]
  -- Extract polynomial 1-cocycle laws for `q`.
  have hExt_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R)
      (xz : Fin (m + 1) → R),
      evalCoact αExt.coact g xz =
        Fin.snoc (evalCoact α.coact g (xz ∘ Fin.castSucc))
          (xz (Fin.last m) + MvPolynomial.eval₂ g.toRingHom (xz ∘ Fin.castSucc) q) := by
    intro R _ _ g xz; funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [evalCoact, hlast, MvPolynomial.eval₂_rename]
    · simp [evalCoact, hinit j, MvPolynomial.eval₂_rename]
  have hq_one_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (y : Fin m → R),
      MvPolynomial.eval₂ (G.one R).toRingHom y q = 0 := by
    intro R _ _ y
    have h := congrFun (αExt.one_act R (Fin.snoc y 0)) (Fin.last m)
    rw [hExt_eval] at h; simpa [Fin.snoc_last, Fin.snoc_castSucc] using h
  have hq_mul_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (y : Fin m → R),
      MvPolynomial.eval₂ (G.mul R g h).toRingHom y q =
        MvPolynomial.eval₂ h.toRingHom y q +
          MvPolynomial.eval₂ g.toRingHom (evalCoact α.coact h y) q := by
    intro R _ _ g h y
    have hm := congrFun (αExt.mul_act R g h (Fin.snoc y 0)) (Fin.last m)
    rw [hExt_eval, hExt_eval, hExt_eval] at hm
    have hsc : ∀ (u : Fin m → R) (z : R), (Fin.snoc u z ∘ Fin.castSucc) = u :=
      fun u z => funext fun j => Fin.snoc_castSucc _ _ j
    simpa [Fin.snoc_last, hsc] using hm
  have hq_map_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R],
      MvPolynomial.map (G.one R).toRingHom q = 0 := by
    intro R _ _
    let cAlg : R →ₐ[ℂ] MvPolynomial (Fin m) R :=
      IsScalarTower.toAlgHom ℂ R (MvPolynomial (Fin m) R)
    have h := hq_one_eval (R := MvPolynomial (Fin m) R) MvPolynomial.X
    rw [← G.map_one cAlg] at h
    have hmeq : MvPolynomial.map (G.one R).toRingHom q =
        MvPolynomial.eval₂ (cAlg.comp (G.one R)).toRingHom MvPolynomial.X q :=
      map_eq_eval₂_C_X (G.one R).toRingHom q
    exact hmeq.trans h
  have hq_map_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R),
      MvPolynomial.map (G.mul R g h).toRingHom q =
        MvPolynomial.map h.toRingHom q +
          MvPolynomial.eval₂ MvPolynomial.C
            (fun j : Fin m => MvPolynomial.C (h (a j)) +
              ∑ p : Fin m, MvPolynomial.C (h (L j p)) * MvPolynomial.X p)
            (MvPolynomial.map g.toRingHom q) := by
    intro R _ _ g h
    let cAlg : R →ₐ[ℂ] MvPolynomial (Fin m) R :=
      IsScalarTower.toAlgHom ℂ R (MvPolynomial (Fin m) R)
    have hm := hq_mul_eval (R := MvPolynomial (Fin m) R) (cAlg.comp g) (cAlg.comp h)
      MvPolynomial.X
    rw [← G.map_mul cAlg g h] at hm
    have hmeq : ∀ f : G.O →ₐ[ℂ] R,
        MvPolynomial.eval₂ (cAlg.comp f).toRingHom MvPolynomial.X q =
          MvPolynomial.map f.toRingHom q := fun f => (map_eq_eval₂_C_X f.toRingHom q).symm
    rw [hmeq, hmeq] at hm
    rw [hm]; congr 1
    have hsub : evalCoact α.coact (cAlg.comp h) (MvPolynomial.X : Fin m → MvPolynomial (Fin m) R) =
        fun j : Fin m => MvPolynomial.C (h (a j)) +
          ∑ p : Fin m, MvPolynomial.C (h (L j p)) * MvPolynomial.X p := by
      funext j; rw [hα_eval]; rfl
    rw [hsub, MvPolynomial.eval₂_map]; rfl
  -- Step 2: Tensor-word dimensions, total orderings, and upper-unipotent `τ : LinearRep G M`.
  let d : ℕ := q.totalDegree
  let W : ℕ := Fintype.card (Word m d)
  let M : ℕ := Fintype.card (PWord m d)
  let eWpkg := equivFinOfStrictTotal (@wordDesc m d)
    (fun I => wordDesc_irrefl I) (fun h1 h2 => wordDesc_trans h1 h2)
    (fun I K => wordDesc_total I K)
  let eW : Fin W ≃ Word m d := eWpkg.1
  have heW : ∀ r₁ r₂ : Fin W, r₁ < r₂ → wordDesc (eW r₁) (eW r₂) := fun r₁ r₂ => (eWpkg.2 r₁ r₂).mp
  let eMpkg := equivFinOfStrictTotal (@pwordAsc m d)
    (fun I => wordDesc_irrefl I.1) (fun h1 h2 => wordDesc_trans h2 h1)
    (fun I J => by
      rcases wordDesc_total J.1 I.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h.symm))
      · exact Or.inr (Or.inr h))
  let eM : Fin M ≃ PWord m d := eMpkg.1
  have heM : ∀ l₁ l₂ : Fin M, l₁ < l₂ → wordDesc (eM l₂).1 (eM l₁).1 := fun l₁ l₂ => (eMpkg.2 l₁ l₂).mp
  have hrho_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (u v : List (Fin m)),
      (G.one R) (rhoList ai Li u v) = if u = v then 1 else 0 := by
    intro R _ _ u v
    change (G.one R).toRingHom (rhoList ai Li u v) = _
    rw [map_rhoList]
    have ha0 : (fun j => (G.one R).toRingHom (ai j)) = (0 : Fin m → R) :=
      funext fun j => hai_one j
    have hL0 : (fun j p => (G.one R).toRingHom (Li j p)) =
        fun j p => if j = p then (1 : R) else 0 := funext fun j => funext fun p => hLi_one j p
    rw [ha0, hL0, rhoList_id]
  have hrho_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R)
      (d' : ℕ) (u v : List (Fin m)), u.length ≤ d' →
      (G.mul R g h) (rhoList ai Li u v) =
        ∑ K : Word m d', h (rhoList ai Li u (wordToList K)) *
          g (rhoList ai Li (wordToList K) v) := by
    intro R _ _ g h d' u v hu
    change (G.mul R g h).toRingHom (rhoList ai Li u v) = _
    rw [map_rhoList]
    have ha1 : (fun j => (G.mul R g h).toRingHom (ai j)) =
        fun j => h (ai j) + ∑ p : Fin m, h (Li j p) * g (ai p) := funext fun j => hai_mul g h j
    have hL1 : (fun j r => (G.mul R g h).toRingHom (Li j r)) =
        fun j r => ∑ p : Fin m, h (Li j p) * g (Li p r) :=
      funext fun j => funext fun r => hLi_mul g h j r
    rw [ha1, hL1, ← rhoList_comp (fun j => g (ai j)) (fun j => h (ai j))
      (fun j p => g (Li j p)) (fun j p => h (Li j p)) d' u v hu]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hh : rhoList (fun j => h (ai j)) (fun j p => h (Li j p)) u (wordToList K) =
        h (rhoList ai Li u (wordToList K)) := (map_rhoList h.toRingHom ai Li _ _).symm
    have hg : rhoList (fun j => g (ai j)) (fun j p => g (Li j p)) (wordToList K) v =
        g (rhoList ai Li (wordToList K) v) := (map_rhoList g.toRingHom ai Li _ _).symm
    rw [hh, hg]
  let τ : LinearRep G M := buildTauRep ai Li eM hLi_one hLi_mul hrho_one hrho_mul
  have hτ_uni : IsUpperUnipotent τ.mat :=
    ⟨fun l => by
      change rhoList ai Li (wordToList (initWord (eM l))) (wordToList (initWord (eM l))) *
        Li (lastLetter (eM l)) (lastLetter (eM l)) = 1
      rw [rhoList_diag ai Li hLi_diag, hLi_diag, mul_one],
     fun l₂ l₁ hlt => tauWord_tri ai Li hLi_tri (heM l₁ l₂ hlt)⟩
  -- Step 3: Build the affine-linear, triangular action `α'` of `G' = semidirectGroup τ` on `ℂ^{m + W}`.
  let G' := semidirectGroup τ
  let inY : Fin m → Fin (m + W) := fun j => Fin.castAdd W j
  let inU : Fin W → Fin (m + W) := fun r => Fin.natAdd m r
  let zY : ∀ {R : Type}, (Fin (m + W) → R) → (Fin m → R) := fun z j => z (inY j)
  let zU : ∀ {R : Type}, (Fin (m + W) → R) → (Word m d → R) := fun z K => z (inU (eW.symm K))
  let mkZ : ∀ {R : Type}, (Fin m → R) → (Word m d → R) → (Fin (m + W) → R) :=
    fun y u i => if hi : i.1 < m then y ⟨i.1, hi⟩ else u (eW ⟨i.1 - m, by omega⟩)
  have zY_mk : ∀ {R : Type} (y : Fin m → R) (u : Word m d → R), zY (mkZ y u) = y := by
    intro R y u; funext j; simp [zY, mkZ, inY, j.2]
  have zU_mk : ∀ {R : Type} (y : Fin m → R) (u : Word m d → R), zU (mkZ y u) = u := by
    intro R y u; funext K
    have h1 : ¬ m + (eW.symm K).1 < m := by omega
    have h2 : (⟨m + (eW.symm K).1 - m, by omega⟩ : Fin W) = eW.symm K := Fin.ext (by dsimp; omega)
    simp [zU, mkZ, inU, h1]
  have mkZ_ext : ∀ {R : Type} {z₁ z₂ : Fin (m + W) → R},
      zY z₁ = zY z₂ → zU z₁ = zU z₂ → z₁ = z₂ := by
    intro R z₁ z₂ hy hu; funext i
    by_cases hi : i.1 < m
    · exact congrFun hy ⟨i.1, hi⟩
    · have h := congrFun hu (eW ⟨i.1 - m, by omega⟩)
      simp only [zU, Equiv.symm_apply_apply] at h
      have hi_eq : inU ⟨i.1 - m, by omega⟩ = i := Fin.ext (by dsimp [inU]; omega)
      rwa [hi_eq] at h
  have mkZ_eta : ∀ {R : Type} (z : Fin (m + W) → R), mkZ (zY z) (zU z) = z :=
    fun z => mkZ_ext (zY_mk _ _) (zU_mk _ _)
  let cG' : G.O → G'.O := fun x => MvPolynomial.C x
  let xG' : Fin M → G'.O := fun l => MvPolynomial.X l
  let linY : Fin m → MvPolynomial (Fin (m + W)) G'.O := fun j =>
    MvPolynomial.C (cG' (a j)) +
      ∑ p : Fin m, MvPolynomial.C (cG' (L j p)) * MvPolynomial.X (inY p)
  let coact' : Fin (m + W) → MvPolynomial (Fin (m + W)) G'.O := fun i =>
    if hi : i.1 < m then linY ⟨i.1, hi⟩
    else
      let K : Word m d := eW ⟨i.1 - m, by omega⟩
      (∑ s : Fin W,
        MvPolynomial.C (cG' (rhoList ai Li (wordToList (eW s)) (wordToList K))) *
          (MvPolynomial.X (inU s) + MvPolynomial.C (cG' (sigmaWord (d := d) q (eW s))))) -
      (if hpos : 0 < K.1.1 then MvPolynomial.C (xG' (eM.symm ⟨K, hpos⟩)) else 0) +
      (if hlt : K.1.1 < d then
        ∑ j : Fin m,
          MvPolynomial.C (xG' (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩)) * linY j
       else 0)
  -- Semantic R-point formulas `actGU` and `actNU`:
  let actGU : ∀ {R : Type} [CommRing R] [Algebra ℂ R],
      (G.O →ₐ[ℂ] R) → (Word m d → R) → (Word m d → R) := fun g u K =>
    ∑ I : Word m d,
      (u I + sigmaWord (d := d) (MvPolynomial.map g.toRingHom q) I) *
        g (rhoList ai Li (wordToList I) (wordToList K))
  let actNU : ∀ {R : Type} [CommRing R] [Algebra ℂ R],
      (Fin M → R) → (Fin m → R) → (Word m d → R) → (Word m d → R) := fun e y u K =>
    u K - (if hpos : 0 < K.1.1 then e (eM.symm ⟨K, hpos⟩) else 0) +
      (if hlt : K.1.1 < d then
        ∑ j : Fin m, e (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩) * y j else 0)
  have heval_coact' : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (f : G'.O →ₐ[ℂ] R)
      (z : Fin (m + W) → R),
      evalCoact coact' f z =
        mkZ (evalCoact α.coact (sdPtBase τ f) (zY z))
          (actNU (sdPtVec τ f) (evalCoact α.coact (sdPtBase τ f) (zY z))
            (actGU (sdPtBase τ f) (zU z))) := by
    intro R _ _ f z
    have hfC : ∀ x : G.O, f.toRingHom (cG' x) = sdPtBase τ f x := fun _ => rfl
    have hfX : ∀ l : Fin M, f.toRingHom (xG' l) = sdPtVec τ f l := fun _ => rfl
    have hlinY : ∀ j : Fin m, MvPolynomial.eval₂ f.toRingHom z (linY j) =
        evalCoact α.coact (sdPtBase τ f) (zY z) j := fun j => by
      rw [hα_eval]
      simp only [linY, MvPolynomial.eval₂_add, MvPolynomial.eval₂_C, hfC, zY]
      congr 1
      change MvPolynomial.eval₂Hom f.toRingHom z (∑ p : Fin m, _) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => by
        change MvPolynomial.eval₂ f.toRingHom z _ = _
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, hfC]
    apply mkZ_ext
    · rw [zY_mk]; funext j
      change MvPolynomial.eval₂ f.toRingHom z (coact' (inY j)) = _
      simp only [coact', inY, Fin.val_castAdd, dif_pos j.2]
      exact hlinY j
    · rw [zU_mk]; funext K
      set r := eW.symm K
      have hK : eW r = K := eW.apply_symm_apply K
      have hn : ¬ (inU r).1 < m := by simp [inU]
      have hsub : (⟨(inU r).1 - m, by omega⟩ : Fin W) = r := Fin.ext (by simp [inU])
      change MvPolynomial.eval₂ f.toRingHom z (coact' (inU r)) = _
      simp only [coact', dif_neg hn, hsub, hK, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub]
      dsimp only [actNU, actGU]
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
      · change MvPolynomial.eval₂Hom f.toRingHom z (∑ s : Fin W, _) = _
        rw [map_sum, ← Equiv.sum_comp eW]
        refine Finset.sum_congr rfl fun s _ => ?_
        change MvPolynomial.eval₂ f.toRingHom z _ = _
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, hfC, hfC]
        have hsig : sdPtBase τ f (sigmaWord (d := d) q (eW s)) =
            sigmaWord (d := d) (MvPolynomial.map (sdPtBase τ f).toRingHom q) (eW s) :=
          map_sigmaWord (sdPtBase τ f) q (eW s)
        have hzU : z (inU s) = zU z (eW s) := by simp [zU]
        rw [hsig, hzU, mul_comm]
      · split_ifs with hpos
        · rw [MvPolynomial.eval₂_C, hfX]
        · exact MvPolynomial.eval₂_zero _ _
      · split_ifs with hlt
        · change MvPolynomial.eval₂Hom f.toRingHom z (∑ j : Fin m, _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change MvPolynomial.eval₂ f.toRingHom z _ = _
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, hfX, hlinY j]
        · exact MvPolynomial.eval₂_zero _ _
  -- Group laws for `actGU`, `actNU`, and semidirect intertwining.
  have hactGU_one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (u : Word m d → R),
      actGU (G.one R) u = u := by
    intro R _ _ u; funext K
    have hsig0 : ∀ I : Word m d, sigmaWord (d := d) (MvPolynomial.map (G.one R).toRingHom q) I = 0 :=
      fun I => by rw [hq_map_one]; simp [sigmaWord]
    simp only [actGU, hsig0, add_zero, hrho_one]
    rw [Finset.sum_eq_single K
      (fun I _ hne => by rw [if_neg (fun h => hne (wordToList_injective h)), mul_zero])
      (fun h => absurd (Finset.mem_univ K) h)]
    simp
  have hactGU_mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R)
      (u : Word m d → R),
      actGU (G.mul R g h) u = actGU g (actGU h u) := fun g h u =>
    twActGU_mul a ai L Li q (le_refl d) ha_one hL_one ha_mul hL_mul hai_eval hLi_eval
      hq_map_mul hrho_mul g h u
  have hactNU_zero : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (y : Fin m → R) (u : Word m d → R),
      actNU (0 : Fin M → R) y u = u := by
    intro R _ _ y u; funext K
    dsimp only [actNU]
    have h1 : (if hpos : 0 < K.1.1 then (0 : Fin M → R) (eM.symm ⟨K, hpos⟩) else 0) = 0 := by
      by_cases hp : 0 < K.1.1
      · exact dif_pos hp
      · exact dif_neg hp
    have h2 : (if hlt : K.1.1 < d then
        ∑ j : Fin m, (0 : Fin M → R) (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩) * y j
        else 0) = 0 := by
      by_cases hl : K.1.1 < d
      · rw [dif_pos hl]; exact Finset.sum_eq_zero fun j _ => zero_mul _
      · exact dif_neg hl
    rw [h1, h2, sub_zero, add_zero]
  have hactNU_add : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (e₁ e₂ : Fin M → R)
      (y : Fin m → R) (u : Word m d → R),
      actNU (e₁ + e₂) y u = actNU e₁ y (actNU e₂ y u) := by
    intro R _ _ e₁ e₂ y u; funext K
    dsimp only [actNU]
    by_cases hp : 0 < K.1.1
    · by_cases hl : K.1.1 < d
      · simp only [dif_pos hp, dif_pos hl, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      · simp only [dif_pos hp, dif_neg hl, Pi.add_apply]; ring
    · by_cases hl : K.1.1 < d
      · simp only [dif_neg hp, dif_pos hl, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      · simp only [dif_neg hp, dif_neg hl]; ring
  -- Semidirect intertwining `actGU g (actNU e y u) = actNU (τ(g) e) (g · y) (actGU g u)`.
  have hconj : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R) (e : Fin M → R)
      (y : Fin m → R) (u : Word m d → R),
      actGU g (actNU e y u) =
        actNU (matVec (evalMatrix g τ.mat) e) (evalCoact α.coact g y) (actGU g u) :=
    fun g e y u => twActGU_conj_twActNU ai Li q eM τ.mat (fun _ _ => rfl) g e y
      (evalCoact α.coact g y) (hinv_y g y) u
  -- Assemble `α' : AlgAction G' (m + W)`.
  let α' : AlgAction G' (m + W) :=
    { coact := coact'
      one_act := fun R _ _ z => by
        rw [heval_coact', sdPtBase_one, sdPtVec_one, α.one_act, hactGU_one, hactNU_zero, mkZ_eta]
      mul_act := fun R _ _ f₁ f₂ z => by
        rw [heval_coact', heval_coact', heval_coact', zY_mk, zU_mk,
          sdPtBase_mul τ f₁ f₂, sdPtVec_mul τ f₁ f₂, α.mul_act, hactGU_mul, hactNU_add, hconj] }
  -- Prove `IsAffineLinear α'`.
  have hdeg_linY : ∀ j : Fin m, (linY j).totalDegree ≤ 1 := fun j =>
    deg_affine_le_one Finset.univ (cG' (a j)) (fun p => cG' (L j p)) inY
  have hLin' : IsAffineLinear α' := fun i => by
    change (coact' i).totalDegree ≤ 1
    by_cases hi : i.1 < m
    · simp only [coact', dif_pos hi]; exact hdeg_linY ⟨i.1, hi⟩
    · simp only [coact', dif_neg hi]
      set K := eW ⟨i.1 - m, by omega⟩
      refine deg_coactU_le_one Finset.univ
        (fun s => cG' (rhoList ai Li (wordToList (eW s)) (wordToList K))) inU
        (fun s => cG' (sigmaWord (d := d) q (eW s))) _ ?_ _ ?_
      · by_cases hpos : 0 < K.1.1
        · rw [dif_pos hpos, MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
        · rw [dif_neg hpos, MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
      · by_cases hlt : K.1.1 < d
        · rw [dif_pos hlt]
          refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]; exact hdeg_linY j
        · rw [dif_neg hlt, MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
  -- Prove `IsTriangular α'`.
  have hlinY_lt : ∀ (i : Fin (m + W)) (hi : m ≤ i.1) (j : Fin m),
      ∃ pj : MvPolynomial {t : Fin (m + W) // t < i} G'.O,
        linY j = MvPolynomial.rename Subtype.val pj := fun i hi j =>
    ⟨MvPolynomial.C (cG' (a j)) + ∑ p : Fin m,
      MvPolynomial.C (cG' (L j p)) *
        MvPolynomial.X (⟨inY p, Fin.mk_lt_mk.mpr (lt_of_lt_of_le p.2 hi)⟩ :
          {t : Fin (m + W) // t < i}),
     by simp only [linY, map_add, map_sum, map_mul, MvPolynomial.rename_C,
          MvPolynomial.rename_X]⟩
  have hTri' : IsTriangular α' := fun i => by
    change ∃ p : MvPolynomial {t : Fin (m + W) // t < i} G'.O,
      coact' i = MvPolynomial.X i + MvPolynomial.rename Subtype.val p
    by_cases hi : i.1 < m
    · let j : Fin m := ⟨i.1, hi⟩
      have hij : inY j = i := Fin.ext rfl
      refine ⟨MvPolynomial.C (cG' (a j)) +
        ∑ p : {t : Fin m // t < j},
          MvPolynomial.C (cG' (L j p.1)) *
            MvPolynomial.X ⟨inY p.1, Fin.mk_lt_mk.mpr p.2⟩, ?_⟩
      have hsp := split_unitri_sum (A := G'.O) (σ := Fin (m + W))
        (fun p : Fin m => cG' (L j p)) (fun p : Fin m => MvPolynomial.X (inY p)) j
        (by rw [hL_diag j]; exact MvPolynomial.C_1)
        (fun p hgt => by rw [hL_tri j p hgt]; exact MvPolynomial.C_0)
      have hci : coact' i = linY j := dif_pos hi
      rw [hci]; dsimp only [linY]
      rw [hsp, hij, map_add, MvPolynomial.rename_C, map_sum]
      have hse : (∑ p : {t : Fin m // t < j},
          MvPolynomial.rename Subtype.val
            (MvPolynomial.C (cG' (L j p.1)) *
              MvPolynomial.X (⟨inY p.1, Fin.mk_lt_mk.mpr p.2⟩ : {t : Fin (m + W) // t < i}))) =
          ∑ p : {t : Fin m // t < j},
            MvPolynomial.C (cG' (L j p.1)) * MvPolynomial.X (inY p.1) :=
        Finset.sum_congr rfl fun p _ => by
          rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
      rw [hse, ← add_assoc, add_comm (MvPolynomial.C (cG' (a j))), add_assoc]
    · let r : Fin W := ⟨i.1 - m, by omega⟩
      have hir : inU r = i := Fin.ext (by dsimp [inU, r]; omega)
      have hmi : m ≤ i.1 := by omega
      let K : Word m d := eW r
      let pLin : Fin m → MvPolynomial {t : Fin (m + W) // t < i} G'.O :=
        fun j => Classical.choose (hlinY_lt i hmi j)
      have hpLin : ∀ j : Fin m, MvPolynomial.rename Subtype.val (pLin j) = linY j :=
        fun j => (Classical.choose_spec (hlinY_lt i hmi j)).symm
      refine ⟨MvPolynomial.C (cG' (sigmaWord (d := d) q K)) +
        (∑ s : {t : Fin W // t < r},
          MvPolynomial.C (cG' (rhoList ai Li (wordToList (eW s.1)) (wordToList K))) *
            (MvPolynomial.X (⟨inU s.1, hir ▸ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left s.2 m)⟩ :
                {t : Fin (m + W) // t < i}) +
              MvPolynomial.C (cG' (sigmaWord (d := d) q (eW s.1))))) -
        (if hpos : 0 < K.1.1 then MvPolynomial.C (xG' (eM.symm ⟨K, hpos⟩)) else 0) +
        (if hlt : K.1.1 < d then
          ∑ j : Fin m,
            MvPolynomial.C (xG' (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩)) * pLin j
         else 0), ?_⟩
      simp only [coact', dif_neg hi]
      change (∑ s : Fin W,
          MvPolynomial.C (cG' (rhoList ai Li (wordToList (eW s)) (wordToList K))) *
            (MvPolynomial.X (inU s) + MvPolynomial.C (cG' (sigmaWord (d := d) q (eW s))))) - _ + _ = _
      have hsp := split_unitri_sum (A := G'.O) (σ := Fin (m + W))
        (fun s : Fin W => cG' (rhoList ai Li (wordToList (eW s)) (wordToList K)))
        (fun s : Fin W => MvPolynomial.X (inU s) +
          MvPolynomial.C (cG' (sigmaWord (d := d) q (eW s)))) r
        (by rw [rhoList_diag ai Li hLi_diag]; exact MvPolynomial.C_1)
        (fun s hgt => by
          rw [rhoList_eq_zero_of_wordDesc ai Li hLi_tri (heW r s hgt)]
          exact MvPolynomial.C_0)
      have hXir : (MvPolynomial.X (inU r) : MvPolynomial (Fin (m + W)) G'.O) =
          MvPolynomial.X i := congrArg MvPolynomial.X hir
      rw [hsp, hXir]
      have hren_sub :
          MvPolynomial.rename (R := G'.O)
            (Subtype.val : {t : Fin (m + W) // t < i} → Fin (m + W))
            (if hpos : 0 < K.1.1 then MvPolynomial.C (xG' (eM.symm ⟨K, hpos⟩)) else 0) =
            (if hpos : 0 < K.1.1 then MvPolynomial.C (xG' (eM.symm ⟨K, hpos⟩)) else 0) := by
        by_cases hpos : 0 < K.1.1
        · rw [dif_pos hpos, dif_pos hpos, MvPolynomial.rename_C]
        · rw [dif_neg hpos, dif_neg hpos, map_zero]
      have hren_add :
          MvPolynomial.rename (R := G'.O)
            (Subtype.val : {t : Fin (m + W) // t < i} → Fin (m + W))
            (if hlt : K.1.1 < d then
              ∑ j : Fin m, MvPolynomial.C
                (xG' (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩)) * pLin j
             else 0) =
            (if hlt : K.1.1 < d then
              ∑ j : Fin m, MvPolynomial.C
                (xG' (eM.symm ⟨snocWord K hlt j, snocWord_pos K hlt j⟩)) * linY j
             else 0) := by
        by_cases hlt : K.1.1 < d
        · rw [dif_pos hlt, dif_pos hlt, map_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [map_mul, MvPolynomial.rename_C, hpLin j]
        · rw [dif_neg hlt, dif_neg hlt, map_zero]
      rw [map_add, map_sub, map_add, hren_sub, hren_add, MvPolynomial.rename_C, map_sum]
      have hsum_eq : (∑ s : {t : Fin W // t < r},
          MvPolynomial.rename Subtype.val
            (MvPolynomial.C (cG' (rhoList ai Li (wordToList (eW s.1)) (wordToList K))) *
              (MvPolynomial.X (⟨inU s.1, hir ▸ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left s.2 m)⟩ :
                {t : Fin (m + W) // t < i}) +
                MvPolynomial.C (cG' (sigmaWord (d := d) q (eW s.1)))))) =
          ∑ s : {t : Fin W // t < r},
            MvPolynomial.C (cG' (rhoList ai Li (wordToList (eW s.1)) (wordToList K))) *
              (MvPolynomial.X (inU s.1) +
                MvPolynomial.C (cG' (sigmaWord (d := d) q (eW s.1)))) :=
        Finset.sum_congr rfl fun s _ => by
          rw [map_mul, map_add, MvPolynomial.rename_C, MvPolynomial.rename_X,
            MvPolynomial.rename_C]
      rw [hsum_eq]
      exact tri_rearrange _ _ _ _ _
  -- Step 4: Construct `SplitSemidirectReduction αExt τ α'`.
  let projPoly : Fin (m + 1) → MvPolynomial (Fin (m + W)) ℂ :=
    Fin.snoc (fun j : Fin m => MvPolynomial.X (inY j))
      (∑ r : Fin W, MvPolynomial.X (inU r) *
        ((wordToList (eW r)).map fun j : Fin m =>
          (MvPolynomial.X (inY j) : MvPolynomial (Fin (m + W)) ℂ)).prod)
  let psiZ : ∀ {R : Type} [CommRing R], (Fin m → R) → (Word m d → R) → R :=
    fun y u => ∑ K : Word m d, u K * ((wordToList K).map y).prod
  have hproj_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (z : Fin (m + W) → R),
      evalPolyMap projPoly z = Fin.snoc (zY z) (psiZ (zY z) (zU z)) := by
    intro R _ _ z; funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hl : evalPolyMap projPoly z (Fin.last m) = _ :=
        congrArg (MvPolynomial.eval₂ (algebraMap ℂ R) z) (Fin.snoc_last _ _)
      rw [hl, Fin.snoc_last]
      exact eval_projPoly_last eW inY inU z
    · have hj : evalPolyMap projPoly z j.castSucc = MvPolynomial.eval₂ (algebraMap ℂ R) z
          (MvPolynomial.X (inY j)) :=
        congrArg (MvPolynomial.eval₂ (algebraMap ℂ R) z) (Fin.snoc_castSucc _ _ j)
      rw [hj, MvPolynomial.eval₂_X, Fin.snoc_castSucc]
  have hpsi_actN : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (e : Fin M → R)
      (y : Fin m → R) (u : Word m d → R), psiZ y (actNU e y u) = psiZ y u :=
    fun e y u => psiZ_actN_eq eM e y u
  -- `psiZ` is `G`-equivariant under `actGU`: `psiZ (g · y) (actGU g u) = psiZ y u + q_g(y)`.
  have hpsi_actG : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R)
      (y : Fin m → R) (u : Word m d → R),
      psiZ (evalCoact α.coact g y) (actGU g u) =
        psiZ y u + MvPolynomial.eval₂ g.toRingHom y q :=
    fun g y u => twPsiZ_actGU ai Li q (le_refl d) g y (evalCoact α.coact g y) (hinv_y g y) u
  -- Section `sectU` and polynomial fiber-division `divN`.
  let sectU : ∀ {R : Type} [CommRing R], R → (Word m d → R) :=
    fun z₀ K => if K = emptyWord m d then z₀ else 0
  have hpsi_sect : ∀ {R : Type} [CommRing R] (y : Fin m → R) (z₀ : R),
      psiZ y (sectU z₀) = z₀ := fun y z₀ => by
    simp only [psiZ, sectU, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hnil : wordToList (emptyWord m d) = [] := rfl
    rw [hnil, List.map_nil, List.prod_nil, mul_one]
  have hsc_snoc : ∀ {A : Type} (y : Fin m → A) (z₀ : A),
      (Fin.snoc y z₀ : Fin (m + 1) → A) ∘ Fin.castSucc = y :=
    fun y z₀ => funext fun j => Fin.snoc_castSucc _ _ j
  refine ⟨M, m + W, τ, α', hτ_uni, hLin', hTri', ⟨{
    projPoly := projPoly
    proj_act := fun R _ _ g e z => by
      rw [heval_coact', hproj_eval, hproj_eval, hExt_eval]
      rw [zY_mk, zU_mk, sdPtBase_mk τ, sdPtVec_mk τ, hsc_snoc, Fin.snoc_last,
        hpsi_actN, hpsi_actG]
    sect := fun xz => mkZ (xz ∘ Fin.castSucc) (sectU (xz (Fin.last m)))
    sect_map := fun {R S} _ _ _ _ φ xz => by
      apply mkZ_ext
      · rw [zY_mk]; funext j
        exact (congrArg φ (congrFun (zY_mk (xz ∘ Fin.castSucc) (sectU (xz (Fin.last m)))) j)).symm
      · rw [zU_mk]; funext K
        have hzU := congrArg φ (congrFun (zU_mk (xz ∘ Fin.castSucc) (sectU (xz (Fin.last m)))) K)
        refine Eq.trans ?_ hzU.symm
        exact ite_map_zero (· = emptyWord m d) φ (map_zero φ) (xz (Fin.last m)) K
    proj_sect := fun R _ _ xz => by
      rw [hproj_eval, zY_mk, zU_mk, hpsi_sect]
      exact funext fun i => Fin.lastCases (Fin.snoc_last _ _) (Fin.snoc_castSucc _ _) i
    divN := fun z l => divNWord (zY z) (zU z) (eM l).1
    divN_map := fun φ z => funext fun l => divNWord_map φ.toRingHom (zY z) (zU z) (eM l).1
    act_divN := fun R _ _ z => by
      rw [hproj_eval, heval_coact', sdPtBase_mk τ, sdPtVec_mk τ, zY_mk, zU_mk,
        hsc_snoc, Fin.snoc_last, α.one_act, hactGU_one]
      exact mkZ_ext (zY_mk _ _) ((zU_mk _ _).trans (actN_divNWord_eq eM (zY z) (zU z)))
    divN_act_sect := fun R _ _ e xz => by
      rw [heval_coact', sdPtBase_mk τ, sdPtVec_mk τ, zY_mk, zU_mk, α.one_act, hactGU_one,
        zY_mk, zU_mk]
      exact divNWord_actN_sect eM e (xz ∘ Fin.castSucc) (xz (Fin.last m)) }⟩⟩

/-- Restrict a triangular action `α : AlgAction G (n + 1)` to its first `n` coordinates `ℂ^n` and
extract its last-coordinate polynomial `q : MvPolynomial (Fin n) G.O`. -/
lemma restrictTriangular {G : AffineAlgGroup} {n : ℕ} (α : AlgAction G (n + 1))
    (hTri : IsTriangular α) :
    ∃ (α₀ : AlgAction G n) (q : MvPolynomial (Fin n) G.O),
      IsTriangular α₀ ∧
      (∀ j : Fin n, α.coact j.castSucc = MvPolynomial.rename Fin.castSucc (α₀.coact j)) ∧
      (α.coact (Fin.last n) =
        MvPolynomial.X (Fin.last n) + MvPolynomial.rename Fin.castSucc q) := by
  have hinit_poly : ∀ j : Fin n,
      ∃ (pj : MvPolynomial {t : Fin n // t < j} G.O),
        α.coact j.castSucc = MvPolynomial.rename Fin.castSucc
          (MvPolynomial.X j + MvPolynomial.rename Subtype.val pj) := fun j => by
    obtain ⟨p, hp⟩ := hTri j.castSucc
    let emb : {t : Fin (n + 1) // t < j.castSucc} → {t : Fin n // t < j} :=
      fun t => ⟨⟨t.1.1, lt_trans t.2 j.2⟩, Fin.mk_lt_mk.mpr t.2⟩
    refine ⟨MvPolynomial.rename emb p, ?_⟩
    rw [hp, map_add, MvPolynomial.rename_X, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    rfl
  let pj : ∀ j : Fin n, MvPolynomial {t : Fin n // t < j} G.O :=
    fun j => Classical.choose (hinit_poly j)
  let coact₀ : Fin n → MvPolynomial (Fin n) G.O :=
    fun j => MvPolynomial.X j + MvPolynomial.rename Subtype.val (pj j)
  have hinit : ∀ j : Fin n, α.coact j.castSucc = MvPolynomial.rename Fin.castSucc (coact₀ j) :=
    fun j => Classical.choose_spec (hinit_poly j)
  have heval_init : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : G.O →ₐ[ℂ] R)
      (xz : Fin (n + 1) → R),
      evalCoact α.coact g xz ∘ Fin.castSucc = evalCoact coact₀ g (xz ∘ Fin.castSucc) := by
    intro R _ _ g xz; funext j
    simp [evalCoact, hinit j, MvPolynomial.eval₂_rename]
  have hsc : ∀ {R : Type} [CommRing R] (x : Fin n → R), (Fin.snoc x (0 : R) ∘ Fin.castSucc) = x :=
    fun x => funext fun j => Fin.snoc_castSucc _ _ j
  let α₀ : AlgAction G n :=
    { coact := coact₀
      one_act := fun R _ _ x => by
        have h := congrArg (· ∘ Fin.castSucc) (α.one_act R (Fin.snoc x 0))
        rwa [heval_init, hsc] at h
      mul_act := fun R _ _ g h x => by
        have hm := congrArg (· ∘ Fin.castSucc) (α.mul_act R g h (Fin.snoc x 0))
        rwa [heval_init, heval_init, heval_init, hsc] at hm }
  obtain ⟨plast, hplast⟩ := hTri (Fin.last n)
  let embLast : {t : Fin (n + 1) // t < Fin.last n} → Fin n := fun t => ⟨t.1.1, t.2⟩
  refine ⟨α₀, MvPolynomial.rename embLast plast, fun j => ⟨pj j, rfl⟩, hinit, ?_⟩
  rw [hplast, MvPolynomial.rename_rename]; rfl

/-- **Strong Inductive Linearization Theorem**: every triangular action `α` of any affine algebraic
group `G` on `ℂ^n` admits a finite chain of unipotent split semidirect reductions to an action `α'`
of `G'` on `ℂ^{n'}` that is simultaneously affine linear and triangular. -/
lemma linearize_chain :
    ∀ (n : ℕ) {G : AffineAlgGroup} (α : AlgAction G n), IsTriangular α →
      ∃ (n' : ℕ) (G' : AffineAlgGroup) (α' : AlgAction G' n'),
        IsAffineLinear α' ∧ IsTriangular α' ∧ Nonempty (ReductionChain α α')
  | 0, G, α, hTri =>
      ⟨0, G, α, fun i => Fin.elim0 i, hTri, ⟨ReductionChain.refl α⟩⟩
  | n + 1, G, α, hTri => by
      obtain ⟨α₀, q₀, hTri₀, hinit₀, hlast₀⟩ := restrictTriangular α hTri
      obtain ⟨m, G₁, α₁, hLin₁, hTri₁, ⟨rc₀⟩⟩ := linearize_chain n α₀ hTri₀
      obtain ⟨q₁, α₁Ext, hinit₁, hlast₁, ⟨rcExt⟩⟩ := extendChain rc₀ α q₀ hinit₀ hlast₀
      obtain ⟨M, n', τ, α', hτ_uni, hLin', hTri', ⟨sr⟩⟩ :=
        tensorWordStep α₁ hLin₁ hTri₁ α₁Ext q₁ hinit₁ hlast₁
      exact ⟨n', semidirectGroup τ, α', hLin', hTri', ⟨ReductionChain.step rcExt hτ_uni sr⟩⟩

end MO362742Proof

/-- Every triangular algebraic unipotent quotient stack `[ℂ^n / G]` over `ℂ` is equivalent as an
algebraic quotient stack over `ℂ` to an affine linear unipotent quotient stack `[ℂ^{n'} / G']`. -/
theorem OMA.solution : type_of% @OMA.S_mo_362742.main := by
  intro n G hG α hTri
  obtain ⟨n', G', α', hLin', _, ⟨rc⟩⟩ := MO362742Proof.linearize_chain n α hTri
  exact ⟨n', G', rc.isUnipotent hG, α', hLin', ⟨rc.toQuotientStackEquiv⟩⟩
