import OMAStatements.S_mo_334852
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Mo334852Proof

open OMA.S_mo_334852

/-! ## Section 1: Schanuel's lemma and 2-periodic infinite projective dimension -/

section GlobalDim

private lemma split_surj_equiv {R E P : Type} [Ring R]
    [AddCommGroup E] [Module R E] [AddCommGroup P] [Module R P]
    [Module.Projective R P] (π : E →ₗ[R] P) (hπ : Function.Surjective π) :
    Nonempty (E ≃ₗ[R] (LinearMap.ker π × P)) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hps : ∀ p : P, π (s p) = p := LinearMap.congr_fun hs
  have hmem : ∀ x : E, x - s (π x) ∈ LinearMap.ker π := fun x => by
    rw [LinearMap.mem_ker, map_sub, hps, sub_self]
  refine ⟨
    { toFun := fun x => (⟨x - s (π x), hmem x⟩, π x)
      invFun := fun z => z.1.1 + s z.2
      map_add' := fun x y => Prod.ext
        (Subtype.ext (by
          change (x + y) - s (π (x + y)) = (x - s (π x)) + (y - s (π y))
          simp only [map_add]; abel))
        (π.map_add x y)
      map_smul' := fun r x => Prod.ext
        (Subtype.ext (by
          change r • x - s (π (r • x)) = r • (x - s (π x))
          rw [map_smul, map_smul, smul_sub]))
        (π.map_smul r x)
      left_inv := fun x => sub_add_cancel x (s (π x))
      right_inv := fun z => Prod.ext
        (Subtype.ext (by
          change (z.1.1 + s z.2) - s (π (z.1.1 + s z.2)) = z.1.1
          rw [map_add, LinearMap.mem_ker.mp z.1.2, zero_add, hps, add_sub_cancel_right]))
        (by change π (z.1.1 + s z.2) = z.2; rw [map_add, LinearMap.mem_ker.mp z.1.2, zero_add,
          hps]) }⟩

private lemma schanuel {R P Q N : Type} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup N] [Module R N] [Module.Projective R P] [Module.Projective R Q]
    (p : P →ₗ[R] N) (hp : Function.Surjective p)
    (q : Q →ₗ[R] N) (hq : Function.Surjective q) :
    Nonempty ((LinearMap.ker q × P) ≃ₗ[R] (LinearMap.ker p × Q)) := by
  let E : Submodule R (P × Q) :=
    LinearMap.ker (p.comp (LinearMap.fst R P Q) - q.comp (LinearMap.snd R P Q))
  have hE : ∀ z : P × Q, z ∈ E ↔ p z.1 = q z.2 := fun z => by simp [E, sub_eq_zero]
  let π₁ : E →ₗ[R] P := (LinearMap.fst R P Q).comp E.subtype
  let π₂ : E →ₗ[R] Q := (LinearMap.snd R P Q).comp E.subtype
  have hπ₁ : Function.Surjective π₁ := fun x => by
    obtain ⟨y, hy⟩ := hq (p x); exact ⟨⟨(x, y), (hE _).mpr hy.symm⟩, rfl⟩
  have hπ₂ : Function.Surjective π₂ := fun y => by
    obtain ⟨x, hx⟩ := hp (q y); exact ⟨⟨(x, y), (hE _).mpr hx⟩, rfl⟩
  obtain ⟨e₁⟩ := split_surj_equiv π₁ hπ₁
  obtain ⟨e₂⟩ := split_surj_equiv π₂ hπ₂
  have k₁ : LinearMap.ker π₁ ≃ₗ[R] LinearMap.ker q :=
    { toFun := fun z => ⟨z.1.1.2, by
        have h1 : z.1.1.1 = 0 := z.2
        have h2 : p z.1.1.1 = q z.1.1.2 := (hE z.1.1).mp z.1.2
        rw [LinearMap.mem_ker, ← h2, h1, map_zero]⟩
      invFun := fun y =>
        ⟨⟨(0, y.1), (hE _).mpr (by rw [map_zero, LinearMap.mem_ker.mp y.2])⟩, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext (show (0 : P) = z.1.1.1 from
        (z.2 : z.1.1.1 = 0).symm) rfl))
      right_inv := fun _ => rfl }
  have k₂ : LinearMap.ker π₂ ≃ₗ[R] LinearMap.ker p :=
    { toFun := fun z => ⟨z.1.1.1, by
        have h1 : z.1.1.2 = 0 := z.2
        have h2 : p z.1.1.1 = q z.1.1.2 := (hE z.1.1).mp z.1.2
        rw [LinearMap.mem_ker, h2, h1, map_zero]⟩
      invFun := fun x =>
        ⟨⟨(x.1, 0), (hE _).mpr (by rw [map_zero, LinearMap.mem_ker.mp x.2])⟩, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl (show (0 : Q) = z.1.1.2 from
        (z.2 : z.1.1.2 = 0).symm)))
      right_inv := fun _ => rfl }
  exact ⟨((k₁.prodCongr (LinearEquiv.refl R P)).symm.trans e₁.symm).trans
    (e₂.trans (k₂.prodCongr (LinearEquiv.refl R Q)))⟩

private lemma exists_proj_surj (R N : Type) [Ring R] [AddCommGroup N] [Module R N] :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P) (p : P →ₗ[R] N),
      Module.Projective R P ∧ Function.Surjective p :=
  ⟨N →₀ R, inferInstance, inferInstance, Finsupp.linearCombination R id,
    inferInstance, fun x => ⟨Finsupp.single x 1, by simp⟩⟩

private lemma proj_prod {R M N : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (_ : Module.Projective R M) (_ : Module.Projective R N) :
    Module.Projective R (M × N) :=
  inferInstance

private lemma proj_of_equiv {R M N : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (_ : Module.Projective R M) : Module.Projective R N :=
  Module.Projective.of_equiv e

private lemma proj_of_prod_left {R M N : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (_ : Module.Projective R (M × N)) : Module.Projective R M :=
  Module.Projective.of_split (LinearMap.inl R M N) (LinearMap.fst R M N)
    (LinearMap.ext fun _ => rfl)

private lemma hasProjDimLE_of_equiv {R : Type} [Ring R] :
    ∀ {d : ℕ} {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
      (M ≃ₗ[R] N) → HasProjDimLE R d M → HasProjDimLE R d N
  | 0, _, _, _, _, _, _, e, h => proj_of_equiv e h
  | d + 1, _, _, _, _, _, _, e, ⟨P, iA, iM, p, hP, hp, hk⟩ =>
      ⟨P, iA, iM, e.toLinearMap.comp p, hP, e.surjective.comp hp,
        hasProjDimLE_of_equiv (LinearEquiv.ofEq _ _ (by ext x; simp)) hk⟩

private lemma hasProjDimLE_prod_proj {R : Type} [Ring R] :
    ∀ {d : ℕ} {M Q : Type} [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q],
      Module.Projective R Q → HasProjDimLE R d M → HasProjDimLE R d (M × Q)
  | 0, _, _, _, _, _, _, hQ, hM => proj_prod hM hQ
  | d + 1, _, Q, _, _, _, _, hQ, ⟨P, _, _, p, hP, hp, hk⟩ => by
      let f : P × Q →ₗ[R] _ × Q := p.prodMap LinearMap.id
      have ke : LinearMap.ker p ≃ₗ[R] LinearMap.ker f :=
        { toFun := fun x => ⟨(x.1, 0), Prod.ext (LinearMap.mem_ker.mp x.2) rfl⟩
          invFun := fun z => ⟨z.1.1, (Prod.mk.inj z.2).1⟩
          map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
          map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm)
          left_inv := fun _ => rfl
          right_inv := fun z => Subtype.ext (Prod.ext rfl (Prod.mk.inj z.2).2.symm) }
      exact ⟨P × Q, inferInstance, inferInstance, f, proj_prod hP hQ,
        hp.prodMap Function.surjective_id, hasProjDimLE_of_equiv ke hk⟩

private lemma hasProjDimLE_of_prod_left {R : Type} [Ring R] :
    ∀ {d : ℕ} {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
      HasProjDimLE R d (M × N) → HasProjDimLE R d M
  | 0, _, _, _, _, _, _, h => proj_of_prod_left h
  | d + 1, M, N, _, _, _, _, ⟨P, _, _, p, hP, hp, hk⟩ => by
      obtain ⟨Q₁, _, _, q₁, hQ₁, hq₁⟩ := exists_proj_surj R M
      obtain ⟨Q₂, _, _, q₂, hQ₂, hq₂⟩ := exists_proj_surj R N
      let q : Q₁ × Q₂ →ₗ[R] M × N := q₁.prodMap q₂
      have hQ : Module.Projective R (Q₁ × Q₂) := proj_prod hQ₁ hQ₂
      obtain ⟨eS⟩ := schanuel p hp q (hq₁.prodMap hq₂)
      have h1 : HasProjDimLE R d (LinearMap.ker q) :=
        hasProjDimLE_of_prod_left (hasProjDimLE_of_equiv eS.symm (hasProjDimLE_prod_proj hQ hk))
      have ke : LinearMap.ker q ≃ₗ[R] (LinearMap.ker q₁ × LinearMap.ker q₂) :=
        { toFun := fun z => (⟨z.1.1, (Prod.mk.inj z.2).1⟩, ⟨z.1.2, (Prod.mk.inj z.2).2⟩)
          invFun := fun w => ⟨(w.1.1, w.2.1),
            Prod.ext (LinearMap.mem_ker.mp w.1.2) (LinearMap.mem_ker.mp w.2.2)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact ⟨Q₁, _, _, q₁, hQ₁, hq₁,
        hasProjDimLE_of_prod_left (hasProjDimLE_of_equiv ke h1)⟩

private lemma hasProjDimLE_ker {R Q N : Type} [Ring R]
    [AddCommGroup Q] [Module R Q] [AddCommGroup N] [Module R N]
    (hQ : Module.Projective R Q) (q : Q →ₗ[R] N) (hq : Function.Surjective q)
    {d : ℕ} (h : HasProjDimLE R (d + 1) N) :
    HasProjDimLE R d (LinearMap.ker q) := by
  obtain ⟨P, _, _, p, _, hp, hk⟩ := h
  obtain ⟨eS⟩ := schanuel p hp q hq
  exact hasProjDimLE_of_prod_left
    (hasProjDimLE_of_equiv eS.symm (hasProjDimLE_prod_proj hQ hk))

private def leftPrin (B : Type) [Ring B] (z : B) : Submodule B B where
  carrier := {x : B | ∃ y : B, x = y * z}
  add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, (add_mul y₁ y₂ z).symm⟩
  zero_mem' := ⟨0, (zero_mul z).symm⟩
  smul_mem' := by rintro r _ ⟨y, rfl⟩; exact ⟨r * y, (mul_assoc r y z).symm⟩

private lemma proj_leftPrin_idemp {B : Type} [Ring B] {e : B} (he : e * e = e) :
    Module.Projective B (leftPrin B e) := by
  let r : B →ₗ[B] leftPrin B e :=
    { toFun := fun x => ⟨x * e, ⟨x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x y e)
      map_smul' := fun s x => Subtype.ext (mul_assoc s x e) }
  refine Module.Projective.of_split (leftPrin B e).subtype r (LinearMap.ext fun z => ?_)
  obtain ⟨y, hy⟩ := z.2
  exact Subtype.ext (by change z.1 * e = z.1; rw [hy, mul_assoc, he])

private lemma not_proj_two_periodic_step {K B : Type} [Field K] [Ring B] [Algebra K B]
    {e₂ a b : B} (he₂ : e₂ * e₂ = e₂) (haL : e₂ * a = a) (hbR : b * e₂ = b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b * a = 0)
    (hcorner : ∀ u : B, e₂ * u = u → u * e₂ = u → ∃ c : K, u = c • e₂) :
    ¬ Module.Projective B (leftPrin B a) := by
  let f : leftPrin B e₂ →ₗ[B] leftPrin B a :=
    { toFun := fun x => ⟨x.1 * a, ⟨x.1, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 a)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x.1 a) }
  have hf : Function.Surjective f := by
    rintro ⟨_, y, rfl⟩
    exact ⟨⟨y * e₂, ⟨y, rfl⟩⟩, Subtype.ext (by change (y * e₂) * a = y * a; rw [mul_assoc, haL])⟩
  intro hproj
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  let aEl : leftPrin B a := ⟨a, ⟨1, (one_mul a).symm⟩⟩
  let u : B := (s aEl).1
  have huR : u * e₂ = u := by
    obtain ⟨y, hy⟩ := (s aEl).2
    change (s aEl).1 * e₂ = (s aEl).1
    rw [hy, mul_assoc, he₂]
  have huL : e₂ * u = u := by
    have h1 : (s (e₂ • aEl)).1 = e₂ * u := congrArg Subtype.val (s.map_smul e₂ aEl)
    rw [show e₂ • aEl = aEl from Subtype.ext haL] at h1
    exact h1.symm
  obtain ⟨c, hc⟩ := hcorner u huL huR
  have hua : u * a = a := congrArg Subtype.val (LinearMap.congr_fun hs aEl)
  have hca : c • a = a := by
    calc c • a = c • (e₂ * a) := by rw [haL]
      _ = (c • e₂) * a := (smul_mul_assoc c e₂ a).symm
      _ = u * a := by rw [hc]
      _ = a := hua
  have hc1 : c = 1 := by
    by_contra hne
    have hsub : (c - 1) • a = 0 := by rw [sub_smul, hca, one_smul, sub_self]
    have haz : a = 0 := by
      have h2 := congrArg ((c - 1)⁻¹ • ·) hsub
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at h2
      exact h2
    exact ha0 haz
  have hue : u = e₂ := by rw [hc, hc1, one_smul]
  have hbu : b * u = 0 := by
    have h1 : (s (b • aEl)).1 = b * u := congrArg Subtype.val (s.map_smul b aEl)
    rw [show b • aEl = 0 from Subtype.ext hba, map_zero] at h1
    exact h1.symm
  rw [hue, hbR] at hbu
  exact hb0 hbu

private lemma not_hasFiniteGlobalDim_of_two_periodic
    {K B : Type} [Field K] [Ring B] [Algebra K B] {e₀ e₂ a b : B}
    (he₀ : e₀ * e₀ = e₀) (he₂ : e₂ * e₂ = e₂)
    (haL : e₂ * a = a) (hbL : e₀ * b = b) (hbR : b * e₂ = b) (haR : a * e₀ = a)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hex₀ : ∀ x : B, x * e₀ = x → (x * b = 0 ↔ ∃ y : B, x = y * a))
    (hex₂ : ∀ x : B, x * e₂ = x → (x * a = 0 ↔ ∃ y : B, x = y * b))
    (hc₀ : ∀ u : B, e₀ * u = u → u * e₀ = u → ∃ c : K, u = c • e₀)
    (hc₂ : ∀ u : B, e₂ * u = u → u * e₂ = u → ∃ c : K, u = c • e₂) :
    ¬ HasFiniteGlobalDim B := by
  have hba : b * a = 0 := (hex₂ b hbR).mpr ⟨1, (one_mul b).symm⟩
  have hab : a * b = 0 := (hex₀ a haR).mpr ⟨1, (one_mul a).symm⟩
  let fa : leftPrin B e₂ →ₗ[B] leftPrin B a :=
    { toFun := fun x => ⟨x.1 * a, ⟨x.1, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 a)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x.1 a) }
  let fb : leftPrin B e₀ →ₗ[B] leftPrin B b :=
    { toFun := fun x => ⟨x.1 * b, ⟨x.1, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 b)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x.1 b) }
  have hfa : Function.Surjective fa := by
    rintro ⟨_, y, rfl⟩
    exact ⟨⟨y * e₂, ⟨y, rfl⟩⟩, Subtype.ext (by change (y * e₂) * a = y * a; rw [mul_assoc, haL])⟩
  have hfb : Function.Surjective fb := by
    rintro ⟨_, y, rfl⟩
    exact ⟨⟨y * e₀, ⟨y, rfl⟩⟩, Subtype.ext (by change (y * e₀) * b = y * b; rw [mul_assoc, hbL])⟩
  have kera : LinearMap.ker fa ≃ₗ[B] leftPrin B b :=
    { toFun := fun z => ⟨z.1.1, by
        obtain ⟨y, hy⟩ := z.1.2
        exact (hex₂ z.1.1 (by rw [hy, mul_assoc, he₂])).mp (congrArg Subtype.val z.2)⟩
      invFun := fun w => ⟨⟨w.1, by
          obtain ⟨y, hy⟩ := w.2
          exact ⟨y * b, by rw [hy, mul_assoc, hbR]⟩⟩,
        Subtype.ext (by
          obtain ⟨y, hy⟩ := w.2
          change w.1 * a = 0
          rw [hy, mul_assoc, hba, mul_zero])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have kerb : LinearMap.ker fb ≃ₗ[B] leftPrin B a :=
    { toFun := fun z => ⟨z.1.1, by
        obtain ⟨y, hy⟩ := z.1.2
        exact (hex₀ z.1.1 (by rw [hy, mul_assoc, he₀])).mp (congrArg Subtype.val z.2)⟩
      invFun := fun w => ⟨⟨w.1, by
          obtain ⟨y, hy⟩ := w.2
          exact ⟨y * a, by rw [hy, mul_assoc, haR]⟩⟩,
        Subtype.ext (by
          obtain ⟨y, hy⟩ := w.2
          change w.1 * b = 0
          rw [hy, mul_assoc, hab, mul_zero])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP₀ : Module.Projective B (leftPrin B e₀) := proj_leftPrin_idemp he₀
  have hP₂ : Module.Projective B (leftPrin B e₂) := proj_leftPrin_idemp he₂
  have hstep : ∀ d : ℕ,
      ¬ HasProjDimLE B d (leftPrin B a) ∧ ¬ HasProjDimLE B d (leftPrin B b) := by
    intro d
    induction d with
    | zero =>
        exact ⟨not_proj_two_periodic_step he₂ haL hbR ha0 hb0 hba hc₂,
          not_proj_two_periodic_step he₀ hbL haR hb0 ha0 hab hc₀⟩
    | succ d ih =>
        exact ⟨fun ha => ih.2 (hasProjDimLE_of_equiv kera (hasProjDimLE_ker hP₂ fa hfa ha)),
          fun hb => ih.1 (hasProjDimLE_of_equiv kerb (hasProjDimLE_ker hP₀ fb hfb hb))⟩
  rintro ⟨d, hd⟩
  exact (hstep d).1 (hd (leftPrin B a))

private structure PullMod {R S : Type} [Ring R] [Ring S] (e : R ≃+* S) (N : Type) where
  val : N

private instance instAddPullMod {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
  (N : Type) [AddCommGroup N] :
    AddCommGroup (PullMod e N) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg PullMod.mk (add_assoc _ _ _)
  zero_add _ := congrArg PullMod.mk (zero_add _)
  add_zero _ := congrArg PullMod.mk (add_zero _)
  add_comm _ _ := congrArg PullMod.mk (add_comm _ _)
  neg_add_cancel _ := congrArg PullMod.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg PullMod.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg PullMod.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg PullMod.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg PullMod.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg PullMod.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg PullMod.mk (SubNegMonoid.zsmul_neg' _ _)

private instance instModPullMod {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    (N : Type) [AddCommGroup N] [Module S N] : Module R (PullMod e N) where
  smul r x := ⟨e r • x.val⟩
  one_smul x := congrArg PullMod.mk (by change e 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul r s x := congrArg PullMod.mk (by
    change e (r * s) • x.val = e r • (e s • x.val); rw [map_mul, mul_smul])
  smul_zero r := congrArg PullMod.mk (smul_zero (e r))
  smul_add r x y := congrArg PullMod.mk (smul_add (e r) x.val y.val)
  add_smul r s x := congrArg PullMod.mk (by
    change e (r + s) • x.val = e r • x.val + e s • x.val; rw [map_add, add_smul])
  zero_smul x := congrArg PullMod.mk (by rw [map_zero, zero_smul])

private lemma proj_of_pullMod {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    {N : Type} [AddCommGroup N] [Module S N]
    (_ : Module.Projective R (PullMod e N)) : Module.Projective S N := by
  refine Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hf => ?_
  let fR : PullMod e E →ₗ[R] PullMod e F :=
    { toFun := fun x => ⟨f x.val⟩
      map_add' := fun x y => congrArg PullMod.mk (f.map_add x.val y.val)
      map_smul' := fun r x => congrArg PullMod.mk (f.map_smul (e r) x.val) }
  let gR : PullMod e N →ₗ[R] PullMod e F :=
    { toFun := fun x => ⟨g x.val⟩
      map_add' := fun x y => congrArg PullMod.mk (g.map_add x.val y.val)
      map_smul' := fun r x => congrArg PullMod.mk (g.map_smul (e r) x.val) }
  have hfR : Function.Surjective fR := fun (y : PullMod e F) => by
    obtain ⟨x, hx⟩ := hf y.val; exact ⟨⟨x⟩, congrArg PullMod.mk hx⟩
  obtain ⟨hR, hh⟩ := Module.projective_lifting_property fR gR hfR
  refine ⟨
    { toFun := fun x => (hR ⟨x⟩).val
      map_add' := fun x y => congrArg PullMod.val (hR.map_add ⟨x⟩ ⟨y⟩)
      map_smul' := fun s x => by
        have h1 := congrArg PullMod.val (hR.map_smul (e.symm s) ⟨x⟩)
        change (hR ⟨e (e.symm s) • x⟩).val = e (e.symm s) • (hR ⟨x⟩).val at h1
        rw [e.apply_symm_apply] at h1
        exact h1 },
    LinearMap.ext fun x => congrArg PullMod.val (LinearMap.congr_fun hh ⟨x⟩)⟩

private lemma hasProjDimLE_of_pullMod {R S : Type} [Ring R] [Ring S] (e : R ≃+* S) :
    ∀ {d : ℕ} {N : Type} [AddCommGroup N] [Module S N],
      HasProjDimLE R d (PullMod e N) → HasProjDimLE S d N
  | 0, _, _, _, h => proj_of_pullMod e h
  | d + 1, N, _, _, ⟨P, _, _, p, hP, hp, hk⟩ => by
      let pS : PullMod e.symm P →ₗ[S] N :=
        { toFun := fun x => (p x.val).val
          map_add' := fun x y => congrArg PullMod.val (p.map_add x.val y.val)
          map_smul' := fun s x => by
            have h1 := congrArg PullMod.val (p.map_smul (e.symm s) x.val)
            change (p (e.symm s • x.val)).val = e (e.symm s) • (p x.val).val at h1
            rw [e.apply_symm_apply] at h1
            exact h1 }
      have dbl : P ≃ₗ[R] PullMod e (PullMod e.symm P) :=
        { toFun := fun x => ⟨⟨x⟩⟩
          invFun := fun x => x.val.val
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => congrArg (fun z => PullMod.mk (PullMod.mk z))
            (by change r • x = e.symm (e r) • x; rw [e.symm_apply_apply])
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hPS : Module.Projective S (PullMod e.symm P) :=
        proj_of_pullMod e (proj_of_equiv dbl hP)
      have hpS : Function.Surjective pS := fun y => by
        obtain ⟨x, hx⟩ := hp ⟨y⟩; exact ⟨⟨x⟩, congrArg PullMod.val hx⟩
      have ke : LinearMap.ker p ≃ₗ[R] PullMod e (LinearMap.ker pS) :=
        { toFun := fun z => ⟨⟨⟨z.1⟩, congrArg PullMod.val z.2⟩⟩
          invFun := fun z => ⟨z.val.1.val, congrArg PullMod.mk z.val.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun r z => congrArg PullMod.mk (Subtype.ext (congrArg PullMod.mk
            (by change r • z.1 = e.symm (e r) • z.1; rw [e.symm_apply_apply])))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact ⟨PullMod e.symm P, inferInstance, inferInstance, pS, hPS, hpS,
        hasProjDimLE_of_pullMod e (hasProjDimLE_of_equiv ke hk)⟩

private lemma hasFiniteGlobalDim_of_ringEquiv {R S : Type} [Ring R] [Ring S]
    (e : R ≃+* S) : HasFiniteGlobalDim R → HasFiniteGlobalDim S
  | ⟨d, hd⟩ => ⟨d, fun N _ _ => hasProjDimLE_of_pullMod e (hd (PullMod e N))⟩

private def endRingEquiv {R M N : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : Module.End R M ≃+* Module.End R N where
  toFun f := e.toLinearMap.comp (f.comp e.symm.toLinearMap)
  invFun g := e.symm.toLinearMap.comp (g.comp e.toLinearMap)
  left_inv f := LinearMap.ext fun x => by simp
  right_inv g := LinearMap.ext fun y => by simp
  map_mul' f g := LinearMap.ext fun y => by simp
  map_add' f g := LinearMap.ext fun y => by simp

end GlobalDim

/-! ## Section 2: The 3-vertex acyclic quiver and 6-dimensional bound quiver algebra -/

section TriAlgebra

private structure TriV where
  idx : Fin 3

private instance instFintypeTriV : Fintype TriV :=
  Fintype.ofEquiv (Fin 3)
    { toFun := TriV.mk
      invFun := TriV.idx
      left_inv := fun _ => rfl
      right_inv := fun v => by cases v; rfl }

private inductive TriHom : TriV → TriV → Type
  | a : TriHom ⟨0⟩ ⟨1⟩
  | b : TriHom ⟨1⟩ ⟨2⟩
  | c : TriHom ⟨0⟩ ⟨2⟩

private instance instQuiverTriV : Quiver.{0} TriV := ⟨TriHom⟩

private lemma triHom_lt {v w : TriV} (f : v ⟶ w) : v.idx.1 < w.idx.1 := by
  cases f <;> simp

private lemma triHomFintype_exists : ∀ v w : TriV, Nonempty (Fintype (v ⟶ w))
  | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩ => ⟨⟨{TriHom.a}, fun f => by cases f; exact Finset.mem_singleton_self _⟩⟩
  | ⟨⟨1, _⟩⟩, ⟨⟨2, _⟩⟩ => ⟨⟨{TriHom.b}, fun f => by cases f; exact Finset.mem_singleton_self _⟩⟩
  | ⟨⟨0, _⟩⟩, ⟨⟨2, _⟩⟩ => ⟨⟨{TriHom.c}, fun f => by cases f; exact Finset.mem_singleton_self _⟩⟩
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩ => ⟨⟨∅, fun f => by cases f⟩⟩
  | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩ => ⟨⟨∅, fun f => by cases f⟩⟩
  | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩ => ⟨⟨∅, fun f => by cases f⟩⟩
  | ⟨⟨2, _⟩⟩, ⟨⟨0, _⟩⟩ => ⟨⟨∅, fun f => by cases f⟩⟩
  | ⟨⟨2, _⟩⟩, ⟨⟨1, _⟩⟩ => ⟨⟨∅, fun f => by cases f⟩⟩
  | ⟨⟨2, _⟩⟩, ⟨⟨2, _⟩⟩ => ⟨⟨∅, fun f => by cases f⟩⟩

private lemma triPath_bound {v w : TriV} (p : Quiver.Path v w) :
    v.idx.1 + p.length ≤ w.idx.1 := by
  induction p with
  | nil => simp
  | cons p f ih =>
      have hf := triHom_lt f
      rw [Quiver.Path.length_cons]
      omega

private lemma triV_acyclic : IsAcyclicQuiver TriV := fun _ p => by
  have h := triPath_bound p; omega

private lemma triV_connected : IsConnectedQuiver TriV := by
  refine ⟨⟨⟨0⟩⟩, fun v w => ?_⟩
  let sV := Quiver.Symmetrify TriV
  have fr0 : ∀ u : TriV, Nonempty (@Quiver.Path sV _ ⟨0⟩ u) := fun ⟨u⟩ => by
    fin_cases u
    · exact ⟨Quiver.Path.nil⟩
    · exact ⟨Quiver.Path.nil.cons (Sum.inl TriHom.a)⟩
    · exact ⟨Quiver.Path.nil.cons (Sum.inl TriHom.c)⟩
  have to0 : ∀ u : TriV, Nonempty (@Quiver.Path sV _ u ⟨0⟩) := fun ⟨u⟩ => by
    fin_cases u
    · exact ⟨Quiver.Path.nil⟩
    · exact ⟨Quiver.Path.nil.cons (Sum.inr TriHom.a)⟩
    · exact ⟨Quiver.Path.nil.cons (Sum.inr TriHom.c)⟩
  obtain ⟨p₁⟩ := to0 v
  obtain ⟨p₂⟩ := fr0 w
  exact ⟨p₁.comp p₂⟩

/-- Helper: transport `AddCommGroup` and `Module K` from `Fin d → K` along a bijection. -/
private structure TriP (K : Type) where
  val : Fin 7 → K

private lemma TriP.ext {K : Type} {x y : TriP K} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; exact congrArg TriP.mk (funext h)

private def triPMul {K : Type} [Field K] (x y : TriP K) : TriP K :=
  ⟨![x.val 0 * y.val 0,
     x.val 1 * y.val 1,
     x.val 2 * y.val 2,
     x.val 1 * y.val 3 + x.val 3 * y.val 0,
     x.val 2 * y.val 4 + x.val 4 * y.val 1,
     x.val 2 * y.val 5 + x.val 5 * y.val 0,
     x.val 2 * y.val 6 + x.val 4 * y.val 3 + x.val 6 * y.val 0]⟩

private def triPOne (K : Type) [Field K] : TriP K := ⟨![1, 1, 1, 0, 0, 0, 0]⟩

private instance instRingTriP (K : Type) [Field K] : Ring (TriP K) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  one := triPOne K
  mul := triPMul
  add_assoc _ _ _ := TriP.ext fun _ => add_assoc _ _ _
  zero_add _ := TriP.ext fun _ => zero_add _
  add_zero _ := TriP.ext fun _ => add_zero _
  add_comm _ _ := TriP.ext fun _ => add_comm _ _
  neg_add_cancel _ := TriP.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := TriP.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := TriP.ext fun _ => zero_nsmul _
  nsmul_succ _ _ := TriP.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := TriP.ext fun _ => zero_zsmul _
  zsmul_succ' _ _ := TriP.ext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := TriP.ext fun _ => SubNegMonoid.zsmul_neg' _ _
  mul_assoc x y z := TriP.ext fun i => by
    change (triPMul (triPMul x y) z).val i = (triPMul x (triPMul y z)).val i
    fin_cases i <;> simp [triPMul] <;> ring
  one_mul x := TriP.ext fun i => by
    change (triPMul (triPOne K) x).val i = x.val i
    fin_cases i <;> simp [triPMul, triPOne]
  mul_one x := TriP.ext fun i => by
    change (triPMul x (triPOne K)).val i = x.val i
    fin_cases i <;> simp [triPMul, triPOne]
  left_distrib x y z := TriP.ext fun i => by
    change (triPMul x ⟨y.val + z.val⟩).val i = (triPMul x y).val i + (triPMul x z).val i
    fin_cases i <;> simp [triPMul] <;> ring
  right_distrib x y z := TriP.ext fun i => by
    change (triPMul ⟨x.val + y.val⟩ z).val i = (triPMul x z).val i + (triPMul y z).val i
    fin_cases i <;> simp [triPMul] <;> ring
  zero_mul x := TriP.ext fun i => by
    change (triPMul ⟨0⟩ x).val i = 0
    fin_cases i <;> simp [triPMul]
  mul_zero x := TriP.ext fun i => by
    change (triPMul x ⟨0⟩).val i = 0
    fin_cases i <;> simp [triPMul]

private lemma triP_zero_val {K : Type} [Field K] (i : Fin 7) : (0 : TriP K).val i = 0 := rfl
private lemma triP_add_val {K : Type} [Field K] (x y : TriP K) (i : Fin 7) :
    (x + y).val i = x.val i + y.val i := rfl
private lemma triP_one_val {K : Type} [Field K] (i : Fin 7) :
    (1 : TriP K).val i = (triPOne K).val i := rfl
private lemma triP_mul_val {K : Type} [Field K] (x y : TriP K) (i : Fin 7) :
    (x * y).val i = (triPMul x y).val i := rfl

private instance instModKTriP (K : Type) [Field K] : Module K (TriP K) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := TriP.ext fun _ => one_smul K _
  mul_smul r s x := TriP.ext fun i => mul_smul r s (x.val i)
  smul_zero r := TriP.ext fun _ => smul_zero r
  smul_add r x y := TriP.ext fun i => smul_add r (x.val i) (y.val i)
  add_smul r s x := TriP.ext fun i => add_smul r s (x.val i)
  zero_smul x := TriP.ext fun i => zero_smul K (x.val i)

private lemma triP_smul_val {K : Type} [Field K] (r : K) (x : TriP K) (i : Fin 7) :
    (r • x).val i = r * x.val i := rfl

private instance instAlgTriP (K : Type) [Field K] : Algebra K (TriP K) :=
  Algebra.ofModule
    (fun r x y => TriP.ext fun i => by
      fin_cases i <;> simp [triP_mul_val, triP_smul_val, triPMul] <;> ring)
    (fun r x y => TriP.ext fun i => by
      fin_cases i <;> simp [triP_mul_val, triP_smul_val, triPMul] <;> ring)

private def triPBasis {K : Type} [Field K] (j : Fin 7) : TriP K :=
  ⟨fun i => if i = j then 1 else 0⟩

private def triPE {K : Type} [Field K] (v : TriV) : TriP K :=
  triPBasis ⟨v.idx.1, by omega⟩

private def triPArr {K : Type} [Field K] {v w : TriV} (f : v ⟶ w) : TriP K :=
  match f with
  | TriHom.a => triPBasis 3
  | TriHom.b => triPBasis 4
  | TriHom.c => triPBasis 5

private def idxToPath : Fin 7 → (v : TriV) × (w : TriV) × Quiver.Path v w
  | ⟨0, _⟩ => ⟨⟨0⟩, ⟨0⟩, .nil⟩
  | ⟨1, _⟩ => ⟨⟨1⟩, ⟨1⟩, .nil⟩
  | ⟨2, _⟩ => ⟨⟨2⟩, ⟨2⟩, .nil⟩
  | ⟨3, _⟩ => ⟨⟨0⟩, ⟨1⟩, Quiver.Path.nil.cons TriHom.a⟩
  | ⟨4, _⟩ => ⟨⟨1⟩, ⟨2⟩, Quiver.Path.nil.cons TriHom.b⟩
  | ⟨5, _⟩ => ⟨⟨0⟩, ⟨2⟩, Quiver.Path.nil.cons TriHom.c⟩
  | ⟨6, _⟩ => ⟨⟨0⟩, ⟨2⟩, (Quiver.Path.nil.cons TriHom.a).cons TriHom.b⟩

private lemma idxToPath_surj : Function.Surjective idxToPath := by
  rintro ⟨v, w, p⟩
  match p with
  | .nil =>
      rcases v with ⟨u⟩
      fin_cases u
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  | .cons .nil f =>
      cases f
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  | .cons (.cons .nil f) g =>
      cases f
      · cases g; exact ⟨6, rfl⟩
      · cases g
      · cases g
  | .cons (.cons (.cons _ f) g) h =>
      cases f
      · cases g; cases h
      · cases g
      · cases g

private lemma idxToPath_inj : Function.Injective idxToPath := fun i j hij => by
  have h1 : (idxToPath i).1 = (idxToPath j).1 := congrArg Sigma.fst hij
  have h2 : (idxToPath i).2.1 = (idxToPath j).2.1 := by rw [hij]
  have h3 : (idxToPath i).2.2.length = (idxToPath j).2.2.length :=
    congrArg (fun s : (v : TriV) × (w : TriV) × Quiver.Path v w => s.2.2.length) hij
  fin_cases i <;> fin_cases j <;>
    (first | rfl | (exfalso; simp [idxToPath, Quiver.Path.length_cons,
      Quiver.Path.length_nil] at h1 h2 h3))

private noncomputable def triPathEquiv :
    Fin 7 ≃ ((v : TriV) × (w : TriV) × Quiver.Path v w) :=
  Equiv.ofBijective idxToPath ⟨idxToPath_inj, idxToPath_surj⟩

private lemma evalPath_idxToPath {K : Type} [Field K] (j : Fin 7) :
    evalPath (triPE (K := K)) triPArr (idxToPath j).2.2 = triPBasis j := by
  fin_cases j <;> refine TriP.ext fun i => ?_ <;> fin_cases i <;>
    simp [idxToPath, evalPath, triPE, triPArr, triPBasis, triP_mul_val, triPMul]

private lemma triP_sum_val {K α : Type} [Field K] (s : Finset α) (f : α → TriP K) (i : Fin 7) :
    (∑ a ∈ s, f a).val i = ∑ a ∈ s, (f a).val i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, triP_add_val, ih]

private lemma triP_isPathAlgebra (K : Type) [Field K] :
    IsPathAlgebra K TriV (TriP K) triPE triPArr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine TriP.ext fun i => ?_
    have hsum : ∑ v : TriV, triPE (K := K) v =
        ∑ u : Fin 3, triPE (K := K) ⟨u⟩ :=
      (Fintype.sum_equiv
        { toFun := TriV.mk, invFun := TriV.idx,
          left_inv := fun _ => rfl, right_inv := fun v => by cases v; rfl }
        (fun u => triPE (K := K) ⟨u⟩) (fun v => triPE (K := K) v)
        (fun _ => rfl)).symm
    rw [hsum, triP_sum_val, Fin.sum_univ_three, triP_one_val]
    fin_cases i <;> simp [triPE, triPBasis, triPOne]
  · rintro ⟨u⟩; refine TriP.ext fun i => ?_
    fin_cases u <;> fin_cases i <;> simp [triPE, triPBasis, triP_mul_val, triPMul]
  · rintro ⟨u₁⟩ ⟨u₂⟩ hvw; refine TriP.ext fun i => ?_
    fin_cases u₁ <;> fin_cases u₂ <;> (try exact (hvw rfl).elim) <;>
      fin_cases i <;> simp [triPE, triPBasis, triP_mul_val, triP_zero_val, triPMul]
  · intro v w f
    cases f <;> constructor <;> refine TriP.ext fun i => ?_ <;>
      fin_cases i <;> simp [triPE, triPArr, triPBasis, triP_mul_val, triPMul]
  · rw [← linearIndependent_equiv triPathEquiv]
    refine Fintype.linearIndependent_iff.mpr fun g hg j => ?_
    have h0 : (∑ k : Fin 7, g k • triPBasis (K := K) k).val j = 0 := by
      have heq : ∑ k : Fin 7, g k • triPBasis (K := K) k = 0 := by
        have happ : ∀ k : Fin 7,
            evalPath (triPE (K := K)) triPArr (triPathEquiv k).2.2 = triPBasis k :=
          fun k => evalPath_idxToPath k
        simpa [Function.comp_def, happ] using hg
      rw [heq]; rfl
    rw [triP_sum_val] at h0
    simpa [triP_smul_val, triPBasis] using h0
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j : Fin 7, x.val j • triPBasis (K := K) j := TriP.ext fun i => by
      rw [triP_sum_val]; simp [triP_smul_val, triPBasis]
    rw [hx]
    refine Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idxToPath j, evalPath_idxToPath (K := K) j⟩)

private structure TriA (K : Type) where
  val : Fin 6 → K

private lemma TriA.ext {K : Type} {x y : TriA K} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; exact congrArg TriA.mk (funext h)

private def triAMul {K : Type} [Field K] (x y : TriA K) : TriA K :=
  ⟨![x.val 0 * y.val 0,
     x.val 1 * y.val 1,
     x.val 2 * y.val 2,
     x.val 1 * y.val 3 + x.val 3 * y.val 0,
     x.val 2 * y.val 4 + x.val 4 * y.val 1,
     x.val 2 * y.val 5 + x.val 5 * y.val 0]⟩

private def triAOne (K : Type) [Field K] : TriA K := ⟨![1, 1, 1, 0, 0, 0]⟩

private instance instRingTriA (K : Type) [Field K] : Ring (TriA K) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  one := triAOne K
  mul := triAMul
  add_assoc _ _ _ := TriA.ext fun _ => add_assoc _ _ _
  zero_add _ := TriA.ext fun _ => zero_add _
  add_zero _ := TriA.ext fun _ => add_zero _
  add_comm _ _ := TriA.ext fun _ => add_comm _ _
  neg_add_cancel _ := TriA.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := TriA.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := TriA.ext fun _ => zero_nsmul _
  nsmul_succ _ _ := TriA.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := TriA.ext fun _ => zero_zsmul _
  zsmul_succ' _ _ := TriA.ext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := TriA.ext fun _ => SubNegMonoid.zsmul_neg' _ _
  mul_assoc x y z := TriA.ext fun i => by
    change (triAMul (triAMul x y) z).val i = (triAMul x (triAMul y z)).val i
    fin_cases i <;> simp [triAMul] <;> ring
  one_mul x := TriA.ext fun i => by
    change (triAMul (triAOne K) x).val i = x.val i
    fin_cases i <;> simp [triAMul, triAOne]
  mul_one x := TriA.ext fun i => by
    change (triAMul x (triAOne K)).val i = x.val i
    fin_cases i <;> simp [triAMul, triAOne]
  left_distrib x y z := TriA.ext fun i => by
    change (triAMul x ⟨y.val + z.val⟩).val i = (triAMul x y).val i + (triAMul x z).val i
    fin_cases i <;> simp [triAMul] <;> ring
  right_distrib x y z := TriA.ext fun i => by
    change (triAMul ⟨x.val + y.val⟩ z).val i = (triAMul x z).val i + (triAMul y z).val i
    fin_cases i <;> simp [triAMul] <;> ring
  zero_mul x := TriA.ext fun i => by
    change (triAMul ⟨0⟩ x).val i = 0
    fin_cases i <;> simp [triAMul]
  mul_zero x := TriA.ext fun i => by
    change (triAMul x ⟨0⟩).val i = 0
    fin_cases i <;> simp [triAMul]

private lemma triA_zero_val {K : Type} [Field K] (i : Fin 6) : (0 : TriA K).val i = 0 := rfl
private lemma triA_add_val {K : Type} [Field K] (x y : TriA K) (i : Fin 6) :
    (x + y).val i = x.val i + y.val i := rfl
private lemma triA_one_val {K : Type} [Field K] (i : Fin 6) :
    (1 : TriA K).val i = (triAOne K).val i := rfl
private lemma triA_mul_val {K : Type} [Field K] (x y : TriA K) (i : Fin 6) :
    (x * y).val i = (triAMul x y).val i := rfl

private instance instModKTriA (K : Type) [Field K] : Module K (TriA K) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := TriA.ext fun _ => one_smul K _
  mul_smul r s x := TriA.ext fun i => mul_smul r s (x.val i)
  smul_zero r := TriA.ext fun _ => smul_zero r
  smul_add r x y := TriA.ext fun i => smul_add r (x.val i) (y.val i)
  add_smul r s x := TriA.ext fun i => add_smul r s (x.val i)
  zero_smul x := TriA.ext fun i => zero_smul K (x.val i)

private lemma triA_smul_val {K : Type} [Field K] (r : K) (x : TriA K) (i : Fin 6) :
    (r • x).val i = r * x.val i := rfl

private instance instAlgTriA (K : Type) [Field K] : Algebra K (TriA K) :=
  Algebra.ofModule
    (fun r x y => TriA.ext fun i => by
      fin_cases i <;> simp [triA_mul_val, triA_smul_val, triAMul] <;> ring)
    (fun r x y => TriA.ext fun i => by
      fin_cases i <;> simp [triA_mul_val, triA_smul_val, triAMul] <;> ring)

private lemma triA_algMap_val {K : Type} [Field K] (r : K) (i : Fin 6) :
    (algebraMap K (TriA K) r).val i = r * (triAOne K).val i := by
  rw [Algebra.algebraMap_eq_smul_one, triA_smul_val, triA_one_val]

private instance instFinKTriA (K : Type) [Field K] : Module.Finite K (TriA K) :=
  Module.Finite.equiv
    { toFun := TriA.mk
      invFun := TriA.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun x => by cases x; rfl }

private def triProj (K : Type) [Field K] : TriP K →ₐ[K] TriA K where
  toFun x := ⟨fun i => x.val i.castSucc⟩
  map_one' := TriA.ext fun i => by fin_cases i <;> rfl
  map_mul' x y := TriA.ext fun i => by
    fin_cases i <;> simp [triP_mul_val, triA_mul_val, triPMul, triAMul]
  map_zero' := TriA.ext fun _ => rfl
  map_add' _ _ := TriA.ext fun _ => rfl
  commutes' r := TriA.ext fun i => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    fin_cases i <;> rfl

private lemma triA_isAcyclicQuiverAlgebra (K : Type) [Field K] :
    IsAcyclicQuiverAlgebra K (TriA K) := by
  let I : TwoSidedIdeal (TriP K) := TwoSidedIdeal.ker (triProj K).toRingHom
  let kerSub : Submodule K (TriP K) := LinearMap.ker (triProj K).toLinearMap
  have hpow2 : arrowIdealPow K TriV (TriP K) triPE triPArr 2 = kerSub := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨v, w, p, hlen, rfl⟩
      obtain ⟨j, hj⟩ := idxToPath_surj ⟨v, w, p⟩
      have hj6 : j = 6 := by
        have hl : (idxToPath j).2.2.length = p.length :=
          congrArg (fun s : (v : TriV) × (w : TriV) × Quiver.Path v w => s.2.2.length) hj
        have hq := Quiver.Path.length_cons (V := TriV)
        fin_cases j <;> (first | rfl | (simp [idxToPath, hq, Quiver.Path.length_nil] at hl; omega))
      have hev : evalPath (triPE (K := K)) triPArr p = triPBasis 6 := by
        have h1 : evalPath (triPE (K := K)) triPArr (idxToPath j).2.2 =
            evalPath (triPE (K := K)) triPArr p :=
          congrArg (fun s : (v : TriV) × (w : TriV) × Quiver.Path v w =>
            evalPath (triPE (K := K)) triPArr s.2.2) hj
        rw [← h1, hj6, evalPath_idxToPath]
      change triProj K (evalPath triPE triPArr p) = 0
      rw [hev]
      exact TriA.ext fun i => by fin_cases i <;> rfl
    · intro x hx
      have h0 : ∀ i : Fin 6, x.val i.castSucc = 0 :=
        fun i => congrArg (fun z : TriA K => z.val i) hx
      have hxeq : x = x.val 6 • triPBasis (K := K) 6 := TriP.ext fun j => by
        fin_cases j
        · simpa [triP_smul_val, triPBasis] using h0 0
        · simpa [triP_smul_val, triPBasis] using h0 1
        · simpa [triP_smul_val, triPBasis] using h0 2
        · simpa [triP_smul_val, triPBasis] using h0 3
        · simpa [triP_smul_val, triPBasis] using h0 4
        · simpa [triP_smul_val, triPBasis] using h0 5
        · simp [triP_smul_val, triPBasis]
      rw [hxeq]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨0⟩, ⟨2⟩, (idxToPath 6).2.2, by simp [idxToPath],
        evalPath_idxToPath (K := K) 6⟩
  have hset : (arrowIdealPow K TriV (TriP K) triPE triPArr 2 : Set (TriP K)) = (I : Set
    (TriP K)) := by
    rw [hpow2]; rfl
  refine ⟨TriV, inferInstance, instQuiverTriV,
    fun v w => Classical.choice (triHomFintype_exists v w),
    TriP K, inferInstance, inferInstance, triPE, triPArr, I, triProj K,
    triV_connected, triV_acyclic, triP_isPathAlgebra K,
    ⟨2, le_rfl, hset.le, hset.ge⟩, ?_, fun _ => Iff.rfl⟩
  intro y
  exact ⟨⟨fun j => if h : j.1 < 6 then y.val ⟨j.1, h⟩ else 0⟩,
    TriA.ext fun i => by fin_cases i <;> rfl⟩

/-! ## Section 3: Explicit left `TriA K`-modules, Hom spaces, and Q1/Q2 disproof -/

private def triAE {K : Type} [Field K] (i : Fin 6) : TriA K :=
  ⟨fun j => if j = i then 1 else 0⟩

private abbrev lmodDim : Fin 7 → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 4

private structure MAt (K : Type) (t : Fin 7) where
  v : Fin (lmodDim t) → K

private lemma LMod.ext {K : Type} {t : Fin 7} {x y : MAt K t}
    (h : ∀ i, x.v i = y.v i) : x = y := by
  cases x; cases y; exact congrArg MAt.mk (funext h)

private instance instAddMAt (K : Type) [Field K] (t : Fin 7) :
    AddCommGroup (MAt K t) where
  zero := ⟨0⟩
  add x y := ⟨x.v + y.v⟩
  neg x := ⟨-x.v⟩
  sub x y := ⟨x.v - y.v⟩
  nsmul n x := ⟨n • x.v⟩
  zsmul n x := ⟨n • x.v⟩
  add_assoc _ _ _ := LMod.ext fun _ => add_assoc _ _ _
  zero_add _ := LMod.ext fun _ => zero_add _
  add_zero _ := LMod.ext fun _ => add_zero _
  add_comm _ _ := LMod.ext fun _ => add_comm _ _
  neg_add_cancel _ := LMod.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := LMod.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := LMod.ext fun _ => zero_nsmul _
  nsmul_succ _ _ := LMod.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := LMod.ext fun _ => zero_zsmul _
  zsmul_succ' _ _ := LMod.ext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := LMod.ext fun _ => SubNegMonoid.zsmul_neg' _ _

private instance instModKMAt (K : Type) [Field K] (t : Fin 7) :
    Module K (MAt K t) where
  smul r x := ⟨r • x.v⟩
  one_smul _ := LMod.ext fun _ => one_smul K _
  mul_smul r s x := LMod.ext fun i => mul_smul r s (x.v i)
  smul_zero r := LMod.ext fun _ => smul_zero r
  smul_add r x y := LMod.ext fun i => smul_add r (x.v i) (y.v i)
  add_smul r s x := LMod.ext fun i => add_smul r s (x.v i)
  zero_smul x := LMod.ext fun i => zero_smul K (x.v i)

private lemma lmod_zero_v {K : Type} [Field K] {t : Fin 7} (i : Fin (lmodDim t)) :
    (0 : MAt K t).v i = 0 := rfl
private lemma lmod_add_v {K : Type} [Field K] {t : Fin 7} (x y : MAt K t) (i : Fin (lmodDim t)) :
    (x + y).v i = x.v i + y.v i := rfl
private lemma lmod_ksmul_v {K : Type} [Field K] {t : Fin 7} (c : K) (x : MAt K t)
    (i : Fin (lmodDim t)) : (c • x).v i = c * x.v i := rfl

private instance instFinKMAt (K : Type) [Field K] (t : Fin 7) :
    Module.Finite K (MAt K t) :=
  Module.Finite.equiv
    { toFun := MAt.mk, invFun := MAt.v, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl,
      right_inv := fun x => by cases x; rfl }

private def lmodAct {K : Type} [Field K] : ∀ (t : Fin 7), TriA K →
    (Fin (lmodDim t) → K) → (Fin (lmodDim t) → K)
  | 0, r, v => ![r.val 0 * v 0, r.val 1 * v 1 + r.val 3 * v 0, r.val 2 * v 2 + r.val 5 * v 0]
  | 1, r, v => ![r.val 1 * v 0, r.val 2 * v 1 + r.val 4 * v 0]
  | 2, r, v => ![r.val 2 * v 0]
  | 3, r, v => ![r.val 0 * v 0]
  | 4, r, v => ![r.val 1 * v 0 + r.val 3 * v 1, r.val 0 * v 1]
  | 5, r, v => ![r.val 2 * v 0 + r.val 4 * v 1 + r.val 5 * v 2, r.val 1 * v 1, r.val 0 * v 2]
  | 6, r, v =>
      ![r.val 0 * v 0, r.val 1 * v 1 + r.val 3 * v 0,
        r.val 2 * v 2 + r.val 5 * v 0 + r.val 4 * v 3, r.val 1 * v 3]

private instance instModAMAt (K : Type) [Field K] (t : Fin 7) :
    Module (TriA K) (MAt K t) where
  smul r x := ⟨lmodAct t r x.v⟩
  one_smul x := LMod.ext fun i => by
    change lmodAct t 1 x.v i = x.v i
    fin_cases t <;> fin_cases i <;>
      (simp [lmodAct, triA_one_val, triAOne]; try rfl)
  mul_smul r s x := LMod.ext fun i => by
    change lmodAct t (r * s) x.v i = lmodAct t r (lmodAct t s x.v) i
    fin_cases t <;> fin_cases i <;> simp [lmodAct, triA_mul_val, triAMul] <;> ring
  smul_zero r := LMod.ext fun i => by
    change lmodAct t r 0 i = 0
    fin_cases t <;> fin_cases i <;> simp [lmodAct]
  smul_add r x y := LMod.ext fun i => by
    change lmodAct t r (x.v + y.v) i = lmodAct t r x.v i + lmodAct t r y.v i
    fin_cases t <;> fin_cases i <;> simp [lmodAct] <;> ring
  add_smul r s x := LMod.ext fun i => by
    change lmodAct t (r + s) x.v i = lmodAct t r x.v i + lmodAct t s x.v i
    fin_cases t <;> fin_cases i <;> simp [lmodAct, triA_add_val] <;> ring
  zero_smul x := LMod.ext fun i => by
    change lmodAct t 0 x.v i = 0
    fin_cases t <;> fin_cases i <;> simp [lmodAct, triA_zero_val]

private lemma fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i; exacts [h0, h1, h2]

private lemma fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  fin_cases i; exacts [h0, h1, h2, h3]

private lemma mat_smul_v {K : Type} [Field K] {t : Fin 7} (r : TriA K) (x : MAt K t)
    (i : Fin (lmodDim t)) :
    (r • x).v i = lmodAct t r x.v i := rfl

private instance instTowerMAt (K : Type) [Field K] (t : Fin 7) :
    IsScalarTower K (TriA K) (MAt K t) :=
  ⟨fun c r x => LMod.ext fun i => by
    fin_cases t <;> fin_cases i <;>
      simp [mat_smul_v, lmod_ksmul_v, triA_smul_val, lmodAct] <;> ring⟩

private abbrev M0 (K : Type) := MAt K 0
private abbrev M1 (K : Type) := MAt K 1
private abbrev M2 (K : Type) := MAt K 2
private abbrev M3 (K : Type) := MAt K 3
private abbrev M4 (K : Type) := MAt K 4
private abbrev M5 (K : Type) := MAt K 5
private abbrev M6 (K : Type) := MAt K 6

private def triADecomp (K : Type) [Field K] :
    TriA K ≃ₗ[TriA K] (M0 K × M1 K × M2 K) where
  toFun x := (⟨![x.val 0, x.val 3, x.val 5]⟩, ⟨![x.val 1, x.val 4]⟩, ⟨![x.val 2]⟩)
  invFun z := ⟨![z.1.v 0, z.2.1.v 0, z.2.2.v 0, z.1.v 1, z.2.1.v 1, z.1.v 2]⟩
  map_add' _ _ := Prod.ext (LMod.ext fun i => by fin_cases i <;> rfl)
    (Prod.ext (LMod.ext fun i => by fin_cases i <;> rfl)
      (LMod.ext fun i => by fin_cases i; rfl))
  map_smul' r x := Prod.ext
    (LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct, triA_mul_val, triAMul])
    (Prod.ext
      (LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct, triA_mul_val, triAMul])
      (LMod.ext fun i => by fin_cases i; simp [mat_smul_v, lmodAct, triA_mul_val, triAMul]))
  left_inv x := TriA.ext fun i => by fin_cases i <;> rfl
  right_inv z := Prod.ext (LMod.ext fun i => by fin_cases i <;> rfl)
    (Prod.ext (LMod.ext fun i => by fin_cases i <;> rfl)
      (LMod.ext fun i => by fin_cases i; rfl))

private abbrev TriDA (K : Type) := M3 K × M4 K × M5 K

private lemma triDA_isDual (K : Type) [Field K] :
    IsKLinearDualLeft K (TriA K) (TriA K) (TriDA K) := by
  let toD : TriDA K →ₗ[K] Module.Dual K (TriA K) :=
    { toFun := fun d =>
        { toFun := fun y =>
            d.1.v 0 * y.val 0 + d.2.1.v 0 * y.val 1 + d.2.1.v 1 * y.val 3 +
              d.2.2.v 0 * y.val 2 + d.2.2.v 1 * y.val 4 + d.2.2.v 2 * y.val 5
          map_add' := fun y z => by simp only [triA_add_val]; ring
          map_smul' := fun c y => by
            simp only [triA_smul_val, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun d₁ d₂ => LinearMap.ext fun y => by
        change (d₁.1.v 0 + d₂.1.v 0) * y.val 0 + (d₁.2.1.v 0 + d₂.2.1.v 0) * y.val 1 +
            (d₁.2.1.v 1 + d₂.2.1.v 1) * y.val 3 + (d₁.2.2.v 0 + d₂.2.2.v 0) * y.val 2 +
            (d₁.2.2.v 1 + d₂.2.2.v 1) * y.val 4 + (d₁.2.2.v 2 + d₂.2.2.v 2) * y.val 5 =
          (d₁.1.v 0 * y.val 0 + d₁.2.1.v 0 * y.val 1 + d₁.2.1.v 1 * y.val 3 +
            d₁.2.2.v 0 * y.val 2 + d₁.2.2.v 1 * y.val 4 + d₁.2.2.v 2 * y.val 5) +
          (d₂.1.v 0 * y.val 0 + d₂.2.1.v 0 * y.val 1 + d₂.2.1.v 1 * y.val 3 +
            d₂.2.2.v 0 * y.val 2 + d₂.2.2.v 1 * y.val 4 + d₂.2.2.v 2 * y.val 5)
        ring
      map_smul' := fun c d => LinearMap.ext fun y => by
        change (c * d.1.v 0) * y.val 0 + (c * d.2.1.v 0) * y.val 1 +
            (c * d.2.1.v 1) * y.val 3 + (c * d.2.2.v 0) * y.val 2 +
            (c * d.2.2.v 1) * y.val 4 + (c * d.2.2.v 2) * y.val 5 =
          c * (d.1.v 0 * y.val 0 + d.2.1.v 0 * y.val 1 + d.2.1.v 1 * y.val 3 +
            d.2.2.v 0 * y.val 2 + d.2.2.v 1 * y.val 4 + d.2.2.v 2 * y.val 5)
        ring }
  let frD : Module.Dual K (TriA K) →ₗ[K] TriDA K :=
    { toFun := fun φ =>
        (⟨![φ (triAE 0)]⟩, ⟨![φ (triAE 1), φ (triAE 3)]⟩,
          ⟨![φ (triAE 2), φ (triAE 4), φ (triAE 5)]⟩)
      map_add' := fun _ _ => Prod.ext (LMod.ext fun i => by fin_cases i; rfl)
        (Prod.ext (LMod.ext fun i => by fin_cases i <;> rfl)
          (LMod.ext fun i => by fin_cases i <;> rfl))
      map_smul' := fun _ _ => Prod.ext (LMod.ext fun i => by fin_cases i; rfl)
        (Prod.ext (LMod.ext fun i => by fin_cases i <;> rfl)
          (LMod.ext fun i => by fin_cases i <;> rfl)) }
  refine ⟨
    { toFun := toD, invFun := frD, map_add' := toD.map_add, map_smul' := toD.map_smul,
      left_inv := fun d => Prod.ext
        (LMod.ext fun i => by fin_cases i; simp [toD, frD, triAE])
        (Prod.ext (LMod.ext fun i => by fin_cases i <;> simp [toD, frD, triAE])
          (LMod.ext fun i => by fin_cases i <;> (simp [toD, frD, triAE]; try rfl))),
      right_inv := fun φ => LinearMap.ext fun y => by
        have hy : y = y.val 0 • triAE 0 + y.val 1 • triAE 1 + y.val 2 • triAE 2 +
            y.val 3 • triAE 3 + y.val 4 • triAE 4 + y.val 5 • triAE 5 :=
          TriA.ext fun i => by fin_cases i <;> simp [triAE, triA_add_val, triA_smul_val]
        conv_rhs => rw [hy]
        simp only [toD, frD, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring }, ?_⟩
  intro a d y
  change (a • d.1).v 0 * y.val 0 + (a • d.2.1).v 0 * y.val 1 + (a • d.2.1).v 1 * y.val 3 +
      (a • d.2.2).v 0 * y.val 2 + (a • d.2.2).v 1 * y.val 4 + (a • d.2.2).v 2 * y.val 5 =
    d.1.v 0 * (y * a).val 0 + d.2.1.v 0 * (y * a).val 1 + d.2.1.v 1 * (y * a).val 3 +
      d.2.2.v 0 * (y * a).val 2 + d.2.2.v 1 * (y * a).val 4 + d.2.2.v 2 * (y * a).val 5
  simp only [mat_smul_v, lmodAct, triA_mul_val, triAMul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private def alphaMap (K : Type) [Field K] : M0 K →ₗ[TriA K] M5 K where
  toFun x := ⟨![x.v 2, 0, x.v 0]⟩
  map_add' x y := LMod.ext fun i => by fin_cases i <;> simp [lmod_add_v]
  map_smul' r x := LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct]

private def betaMap (K : Type) [Field K] : M5 K →ₗ[TriA K] M0 K where
  toFun x := ⟨![0, x.v 1, 0]⟩
  map_add' x y := LMod.ext fun i => by fin_cases i <;> simp [lmod_add_v]
  map_smul' r x := LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct]

private lemma beta_comp_alpha (K : Type) [Field K] :
    (betaMap K).comp (alphaMap K) = 0 :=
  LinearMap.ext fun _ => LMod.ext fun i => by fin_cases i <;> rfl

private lemma alpha_comp_beta (K : Type) [Field K] :
    (alphaMap K).comp (betaMap K) = 0 :=
  LinearMap.ext fun _ => LMod.ext fun i => by fin_cases i <;> rfl

private lemma m0_hom_form {K N : Type} [Field K] [AddCommGroup N] [Module (TriA K) N]
    (f : M0 K →ₗ[TriA K] N) (x : M0 K) :
    f x = (⟨![x.v 0, 0, 0, x.v 1, 0, x.v 2]⟩ : TriA K) • f ⟨![1, 0, 0]⟩ := by
  rw [← f.map_smul]
  exact congrArg f (LMod.ext fun i => by fin_cases i <;> (simp [mat_smul_v, lmodAct]; try rfl))

private lemma m0_gen_e0 {K N : Type} [Field K] [AddCommGroup N] [Module (TriA K) N]
    (f : M0 K →ₗ[TriA K] N) :
    triAE (K := K) 0 • f ⟨![1, 0, 0]⟩ = f ⟨![1, 0, 0]⟩ := by
  rw [← f.map_smul]
  exact congrArg f (LMod.ext fun i => by fin_cases i <;> simp [triAE, mat_smul_v, lmodAct])

private lemma m5_decomp {K : Type} [Field K] (w : M5 K) :
    w = w.v 0 • (triAE (K := K) 4 • (⟨![0, 1, 0]⟩ : M5 K)) +
      w.v 1 • (⟨![0, 1, 0]⟩ : M5 K) + w.v 2 • (⟨![0, 0, 1]⟩ : M5 K) :=
  LMod.ext fun i => by
    fin_cases i <;> (simp [triAE, lmod_add_v, lmod_ksmul_v, mat_smul_v, lmodAct]; try rfl)

private lemma m5_gen_props {K N : Type} [Field K] [AddCommGroup N] [Module (TriA K) N]
    (h : M5 K →ₗ[TriA K] N) :
    triAE (K := K) 1 • h ⟨![0, 1, 0]⟩ = h ⟨![0, 1, 0]⟩ ∧
      triAE (K := K) 0 • h ⟨![0, 0, 1]⟩ = h ⟨![0, 0, 1]⟩ ∧
      triAE (K := K) 3 • h ⟨![0, 0, 1]⟩ = 0 ∧
      triAE (K := K) 4 • h ⟨![0, 1, 0]⟩ = triAE (K := K) 5 • h ⟨![0, 0, 1]⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h.map_smul]
    exact congrArg h (LMod.ext fun i => by fin_cases i <;> simp [triAE, mat_smul_v, lmodAct])
  · rw [← h.map_smul]
    exact congrArg h (LMod.ext fun i => by fin_cases i <;> simp [triAE, mat_smul_v, lmodAct])
  · rw [← h.map_smul, show triAE (K := K) 3 • (⟨![0, 0, 1]⟩ : M5 K) = 0 from
      LMod.ext fun i => by fin_cases i <;> simp [triAE, mat_smul_v, lmodAct, lmod_zero_v],
      map_zero]
  · rw [← h.map_smul, ← h.map_smul]
    exact congrArg h (LMod.ext fun i => by fin_cases i <;> simp [triAE, mat_smul_v, lmodAct])

private lemma m5_hom_apply {K : Type} [Field K] {t : Fin 7}
    (g : M5 K →ₗ[TriA K] MAt K t) (w : M5 K) :
    g w = w.v 0 • (triAE (K := K) 4 • g ⟨![0, 1, 0]⟩) +
      w.v 1 • g ⟨![0, 1, 0]⟩ + w.v 2 • g ⟨![0, 0, 1]⟩ := by
  conv_lhs => rw [m5_decomp w]
  simp only [map_add, LinearMap.map_smul_of_tower, map_smul]

private lemma end_m0_scalar {K : Type} [Field K] (f : M0 K →ₗ[TriA K] M0 K) :
    ∃ c : K, f = c • LinearMap.id := by
  have hu := m0_gen_e0 f
  have h1 : (f ⟨![1, 0, 0]⟩).v 1 = 0 := by
    simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M0 K => z.v 1) hu).symm
  have h2 : (f ⟨![1, 0, 0]⟩).v 2 = 0 := by
    simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M0 K => z.v 2) hu).symm
  refine ⟨(f ⟨![1, 0, 0]⟩).v 0, LinearMap.ext fun x => ?_⟩
  rw [m0_hom_form f x]
  refine LMod.ext fun i => ?_
  change _ = (f ⟨![1, 0, 0]⟩).v 0 * x.v i
  fin_cases i
  · simp [mat_smul_v, lmodAct]; ring
  · simp [h1, mat_smul_v, lmodAct]; ring
  · rw [mat_smul_v]; dsimp only [lmodAct]
    change 0 * (f ⟨![1, 0, 0]⟩).v 2 + x.v 2 * (f ⟨![1, 0, 0]⟩).v 0 =
      (f ⟨![1, 0, 0]⟩).v 0 * x.v 2
    ring

private lemma end_m5_scalar {K : Type} [Field K] (g : M5 K →ₗ[TriA K] M5 K) :
    ∃ c : K, g = c • LinearMap.id := by
  obtain ⟨hp1, hp2, _, hbc⟩ := m5_gen_props g
  have h10 : (g ⟨![0, 1, 0]⟩).v 0 = 0 := by
    simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M5 K => z.v 0) hp1).symm
  have h12 : (g ⟨![0, 1, 0]⟩).v 2 = 0 := by
    simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M5 K => z.v 2) hp1).symm
  have h20 : (g ⟨![0, 0, 1]⟩).v 0 = 0 := by
    simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M5 K => z.v 0) hp2).symm
  have h21 : (g ⟨![0, 0, 1]⟩).v 1 = 0 := by
    simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M5 K => z.v 1) hp2).symm
  have heq : (g ⟨![0, 0, 1]⟩).v 2 = (g ⟨![0, 1, 0]⟩).v 1 := by
    simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M5 K => z.v 0) hbc).symm
  refine ⟨(g ⟨![0, 1, 0]⟩).v 1, LinearMap.ext fun w => ?_⟩
  rw [m5_hom_apply g w]
  exact LMod.ext fun i => by
    fin_cases i
    · change _ = (g ⟨![0, 1, 0]⟩).v 1 * w.v 0
      simp [h10, h20, triAE, lmod_add_v, lmod_ksmul_v, mat_smul_v, lmodAct]; ring
    · change _ = (g ⟨![0, 1, 0]⟩).v 1 * w.v 1
      simp [h21, triAE, lmod_add_v, lmod_ksmul_v, mat_smul_v, lmodAct]; ring
    · change w.v 0 * (triAE (K := K) 4 • g ⟨![0, 1, 0]⟩).v 2 +
          w.v 1 * (g ⟨![0, 1, 0]⟩).v 2 + w.v 2 * (g ⟨![0, 0, 1]⟩).v 2 =
        (g ⟨![0, 1, 0]⟩).v 1 * w.v 2
      have ht : (triAE (K := K) 4 • g ⟨![0, 1, 0]⟩).v 2 = 0 := by
        simp [triAE, mat_smul_v, lmodAct]
      rw [ht, h12, heq]; ring

private def ExactTarget {K : Type} [Field K] (N : Type) [AddCommGroup N]
    [Module (TriA K) N] : Prop :=
  (∀ f : M0 K →ₗ[TriA K] N, f.comp (betaMap K) = 0 ↔
      ∃ g : M5 K →ₗ[TriA K] N, f = g.comp (alphaMap K)) ∧
    (∀ g : M5 K →ₗ[TriA K] N, g.comp (alphaMap K) = 0 ↔
      ∃ f : M0 K →ₗ[TriA K] N, g = f.comp (betaMap K))

private lemma exactTarget_prod {K N₁ N₂ : Type} [Field K]
    [AddCommGroup N₁] [Module (TriA K) N₁] [AddCommGroup N₂] [Module (TriA K) N₂]
    (h₁ : ExactTarget (K := K) N₁) (h₂ : ExactTarget (K := K) N₂) :
    ExactTarget (K := K) (N₁ × N₂) := by
  refine ⟨fun f => ⟨fun hf => ?_, ?_⟩, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨g₁, hg₁⟩ := (h₁.1 ((LinearMap.fst _ N₁ N₂).comp f)).mp
      (LinearMap.ext fun x => congrArg Prod.fst (LinearMap.congr_fun hf x))
    obtain ⟨g₂, hg₂⟩ := (h₂.1 ((LinearMap.snd _ N₁ N₂).comp f)).mp
      (LinearMap.ext fun x => congrArg Prod.snd (LinearMap.congr_fun hf x))
    exact ⟨g₁.prod g₂, LinearMap.ext fun x =>
      Prod.ext (LinearMap.congr_fun hg₁ x) (LinearMap.congr_fun hg₂ x)⟩
  · rintro ⟨g, rfl⟩; rw [LinearMap.comp_assoc, alpha_comp_beta, LinearMap.comp_zero]
  · obtain ⟨f₁, hf₁⟩ := (h₁.2 ((LinearMap.fst _ N₁ N₂).comp g)).mp
      (LinearMap.ext fun x => congrArg Prod.fst (LinearMap.congr_fun hg x))
    obtain ⟨f₂, hf₂⟩ := (h₂.2 ((LinearMap.snd _ N₁ N₂).comp g)).mp
      (LinearMap.ext fun x => congrArg Prod.snd (LinearMap.congr_fun hg x))
    exact ⟨f₁.prod f₂, LinearMap.ext fun x =>
      Prod.ext (LinearMap.congr_fun hf₁ x) (LinearMap.congr_fun hf₂ x)⟩
  · rintro ⟨f, rfl⟩; rw [LinearMap.comp_assoc, beta_comp_alpha, LinearMap.comp_zero]

private lemma exactTarget_all (K : Type) [Field K] (t : Fin 7) :
    ExactTarget (K := K) (MAt K t) := by
  fin_cases t
  · -- M0
    refine ⟨fun f => ⟨fun hf => ?_, fun ⟨g, hg⟩ => by
        rw [hg, LinearMap.comp_assoc, alpha_comp_beta, LinearMap.comp_zero]⟩,
      fun g => ⟨fun _ => ?_, fun ⟨f, hf⟩ => by
        rw [hf, LinearMap.comp_assoc, beta_comp_alpha, LinearMap.comp_zero]⟩⟩
    · obtain ⟨c, rfl⟩ := end_m0_scalar f
      have hc : c = 0 := by
        simpa [betaMap, lmod_ksmul_v, lmod_zero_v] using
          congrArg (fun z : M0 K => z.v 1) (LinearMap.congr_fun hf ⟨![0, 1, 0]⟩)
      exact ⟨0, by simp [hc]⟩
    · obtain ⟨hp1, hp2, ha2, _⟩ := m5_gen_props g
      have h10 : (g ⟨![0, 1, 0]⟩).v 0 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M0 K => z.v 0) hp1).symm
      have h12 : (g ⟨![0, 1, 0]⟩).v 2 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M0 K => z.v 2) hp1).symm
      have h20 : (g ⟨![0, 0, 1]⟩).v 0 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using congrArg (fun z : M0 K => z.v 1) ha2
      have h2z : g ⟨![0, 0, 1]⟩ = 0 := LMod.ext fun i => by
        have hi := (congrArg (fun z : M0 K => z.v i) hp2).symm
        fin_cases i
        · exact h20
        · exact (by simpa [triAE, mat_smul_v, lmodAct] using hi : _ = (0 : K))
        · exact (by simpa [triAE, mat_smul_v, lmodAct] using hi : _ = (0 : K))
      refine ⟨(g ⟨![0, 1, 0]⟩).v 1 • LinearMap.id, LinearMap.ext fun w => ?_⟩
      rw [m5_hom_apply g w, h2z, smul_zero, add_zero]
      exact LMod.ext fun i => by
        fin_cases i
        · simp [betaMap, h10, triAE, lmod_add_v, lmod_ksmul_v, mat_smul_v, lmodAct]
        · simp [betaMap, triAE, lmod_add_v, lmod_ksmul_v, mat_smul_v, lmodAct]; ring
        · rw [lmod_add_v, lmod_ksmul_v, lmod_ksmul_v]
          change w.v 0 * (triAE (K := K) 4 • g ⟨![0, 1, 0]⟩).v 2 + w.v 1 * (g ⟨![0, 1, 0]⟩).v 2 =
            (g ⟨![0, 1, 0]⟩).v 1 * 0
          rw [h12]; simp [triAE, mat_smul_v, lmodAct]
  · -- M1
    have h0 : ∀ f : M0 K →ₗ[TriA K] M1 K, f = 0 := fun f => by
      have hfz : f ⟨![1, 0, 0]⟩ = 0 := LMod.ext fun i => by
        have := congrArg (fun z : M1 K => z.v i) (m0_gen_e0 f)
        fin_cases i <;> simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using this.symm
      exact LinearMap.ext fun x => by rw [m0_hom_form f x, hfz, smul_zero]; rfl
    have h5 : ∀ g : M5 K →ₗ[TriA K] M1 K, g = 0 := fun g => by
      obtain ⟨hp1, hp2, _, hbc⟩ := m5_gen_props g
      have h2z : g ⟨![0, 0, 1]⟩ = 0 := LMod.ext fun i => by
        have := congrArg (fun z : M1 K => z.v i) hp2
        fin_cases i <;> simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using this.symm
      have h10 : (g ⟨![0, 1, 0]⟩).v 0 = 0 := by
        rw [h2z, smul_zero] at hbc
        simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using
          congrArg (fun z : M1 K => z.v 1) hbc
      have h1z : g ⟨![0, 1, 0]⟩ = 0 := LMod.ext fun i => by
        have hi := (congrArg (fun z : M1 K => z.v i) hp1).symm
        fin_cases i
        · exact h10
        · exact (by simpa [triAE, mat_smul_v, lmodAct] using hi : _ = (0 : K))
      exact LinearMap.ext fun w => by rw [m5_hom_apply g w, h1z, h2z]; simp
    exact ⟨fun f => by rw [h0 f]; exact ⟨fun _ => ⟨0, by simp⟩, fun _ => rfl⟩,
      fun g => by rw [h5 g]; exact ⟨fun _ => ⟨0, by simp⟩, fun _ => rfl⟩⟩
  · -- M2
    have h0 : ∀ f : M0 K →ₗ[TriA K] M2 K, f = 0 := fun f => by
      have hfz : f ⟨![1, 0, 0]⟩ = 0 := LMod.ext fun i => by
        have := congrArg (fun z : M2 K => z.v i) (m0_gen_e0 f)
        fin_cases i; simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using this.symm
      exact LinearMap.ext fun x => by rw [m0_hom_form f x, hfz, smul_zero]; rfl
    have h5 : ∀ g : M5 K →ₗ[TriA K] M2 K, g = 0 := fun g => by
      obtain ⟨hp1, hp2, _, _⟩ := m5_gen_props g
      have h1z : g ⟨![0, 1, 0]⟩ = 0 := LMod.ext fun i => by
        have := congrArg (fun z : M2 K => z.v i) hp1
        fin_cases i; simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using this.symm
      have h2z : g ⟨![0, 0, 1]⟩ = 0 := LMod.ext fun i => by
        have := congrArg (fun z : M2 K => z.v i) hp2
        fin_cases i; simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using this.symm
      exact LinearMap.ext fun w => by rw [m5_hom_apply g w, h1z, h2z]; simp
    exact ⟨fun f => by rw [h0 f]; exact ⟨fun _ => ⟨0, by simp⟩, fun _ => rfl⟩,
      fun g => by rw [h5 g]; exact ⟨fun _ => ⟨0, by simp⟩, fun _ => rfl⟩⟩
  · -- M3
    refine ⟨fun f => ⟨fun _ => ?_, fun ⟨g, hg⟩ => by
        rw [hg, LinearMap.comp_assoc, alpha_comp_beta, LinearMap.comp_zero]⟩,
      fun g => ⟨fun hg => ?_, fun ⟨f, hf⟩ => by
        rw [hf, LinearMap.comp_assoc, beta_comp_alpha, LinearMap.comp_zero]⟩⟩
    · let c := (f ⟨![1, 0, 0]⟩).v 0
      refine ⟨{ toFun := fun w => ⟨![c * w.v 2]⟩
                map_add' := fun _ _ => LMod.ext fun i => by fin_cases i; simp [lmod_add_v]; ring
                map_smul' := fun _ _ => LMod.ext fun i => by
                  fin_cases i; simp [mat_smul_v, lmodAct]; ring },
        LinearMap.ext fun x => ?_⟩
      rw [m0_hom_form f x]
      exact LMod.ext fun i => by fin_cases i; simp [c, alphaMap, mat_smul_v, lmodAct]; ring
    · obtain ⟨hp1, _, _, _⟩ := m5_gen_props g
      have h1z : g ⟨![0, 1, 0]⟩ = 0 := LMod.ext fun i => by
        have := congrArg (fun z : M3 K => z.v i) hp1
        fin_cases i; simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using this.symm
      have h2z : g ⟨![0, 0, 1]⟩ = 0 := LinearMap.congr_fun hg ⟨![1, 0, 0]⟩
      exact ⟨0, LinearMap.ext fun w => by rw [m5_hom_apply g w, h1z, h2z]; simp⟩
  · -- M4
    let phi (c : K) : M0 K →ₗ[TriA K] M4 K :=
      { toFun := fun x => ⟨![c * x.v 1, c * x.v 0]⟩
        map_add' := fun _ _ => LMod.ext fun i => by fin_cases i <;> simp [lmod_add_v] <;> ring
        map_smul' := fun _ _ => LMod.ext fun i => by
          fin_cases i <;> simp [mat_smul_v, lmodAct] <;> ring }
    refine ⟨fun f => ⟨fun hf => ?_, fun ⟨g, hg⟩ => by
        rw [hg, LinearMap.comp_assoc, alpha_comp_beta, LinearMap.comp_zero]⟩,
      fun g => ⟨fun _ => ?_, fun ⟨f, hf⟩ => by
        rw [hf, LinearMap.comp_assoc, beta_comp_alpha, LinearMap.comp_zero]⟩⟩
    · have hu0 : (f ⟨![1, 0, 0]⟩).v 0 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using
          (congrArg (fun z : M4 K => z.v 0) (m0_gen_e0 f)).symm
      have hfeq : f = phi ((f ⟨![1, 0, 0]⟩).v 1) := LinearMap.ext fun x => by
        rw [m0_hom_form f x]
        exact LMod.ext fun i => by fin_cases i <;> simp [phi, hu0, mat_smul_v, lmodAct] <;> ring
      have hc : (f ⟨![1, 0, 0]⟩).v 1 = 0 := by
        have h1 := congrArg (fun z : M4 K => z.v 0) (LinearMap.congr_fun hf ⟨![0, 1, 0]⟩)
        rw [hfeq] at h1
        simpa [phi, betaMap, lmod_zero_v] using h1
      exact ⟨0, LinearMap.ext fun x => by
        rw [hfeq]; exact LMod.ext fun i => by fin_cases i <;> simp [phi, hc, lmod_zero_v]⟩
    · obtain ⟨hp1, hp2, ha2, _⟩ := m5_gen_props g
      have h11 : (g ⟨![0, 1, 0]⟩).v 1 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M4 K => z.v 1) hp1).symm
      have h21 : (g ⟨![0, 0, 1]⟩).v 1 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using
          congrArg (fun z : M4 K => z.v 0) ha2
      have h2z : g ⟨![0, 0, 1]⟩ = 0 := LMod.ext fun i => by
        have hi := (congrArg (fun z : M4 K => z.v i) hp2).symm
        fin_cases i
        · exact (by simpa [triAE, mat_smul_v, lmodAct] using hi : _ = (0 : K))
        · exact h21
      refine ⟨phi ((g ⟨![0, 1, 0]⟩).v 0), LinearMap.ext fun w => ?_⟩
      rw [m5_hom_apply g w, h2z, smul_zero, add_zero]
      exact LMod.ext fun i => by
        (fin_cases i <;>
          simp [phi, betaMap, h11, triAE, lmod_add_v, lmod_ksmul_v, mat_smul_v, lmodAct]); ring
  · -- M5
    refine ⟨fun f => ⟨fun _ => ?_, fun ⟨g, hg⟩ => by
        rw [hg, LinearMap.comp_assoc, alpha_comp_beta, LinearMap.comp_zero]⟩,
      fun g => ⟨fun hg => ?_, fun ⟨f, hf⟩ => by
        rw [hf, LinearMap.comp_assoc, beta_comp_alpha, LinearMap.comp_zero]⟩⟩
    · have hu := m0_gen_e0 f
      have h0 : (f ⟨![1, 0, 0]⟩).v 0 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M5 K => z.v 0) hu).symm
      have h1 : (f ⟨![1, 0, 0]⟩).v 1 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M5 K => z.v 1) hu).symm
      refine ⟨(f ⟨![1, 0, 0]⟩).v 2 • LinearMap.id, LinearMap.ext fun x => ?_⟩
      rw [m0_hom_form f x]
      exact LMod.ext (fin3
        (by simp [h0, alphaMap, mat_smul_v, lmod_ksmul_v, lmodAct]; ring)
        (by simp [h1, alphaMap, mat_smul_v, lmod_ksmul_v, lmodAct])
        (by simp [alphaMap, mat_smul_v, lmod_ksmul_v, lmodAct]; ring))
    · obtain ⟨c, rfl⟩ := end_m5_scalar g
      have hc : c = 0 := by
        simpa [alphaMap, lmod_ksmul_v, lmod_zero_v] using
          congrArg (fun z : M5 K => z.v 2) (LinearMap.congr_fun hg ⟨![1, 0, 0]⟩)
      exact ⟨0, by simp [hc]⟩
  · -- M6
    let psi (c : K) : M0 K →ₗ[TriA K] M6 K :=
      { toFun := fun x => ⟨![c * x.v 0, c * x.v 1, c * x.v 2, 0]⟩
        map_add' := fun _ _ => LMod.ext fun i => by fin_cases i <;> simp [lmod_add_v] <;> ring
        map_smul' := fun _ _ => LMod.ext fun i => by
          fin_cases i <;> simp [mat_smul_v, lmodAct] <;> ring }
    refine ⟨fun f => ⟨fun hf => ?_, fun ⟨g, hg⟩ => by
        rw [hg, LinearMap.comp_assoc, alpha_comp_beta, LinearMap.comp_zero]⟩,
      fun g => ⟨fun _ => ?_, fun ⟨f, hf⟩ => by
        rw [hf, LinearMap.comp_assoc, beta_comp_alpha, LinearMap.comp_zero]⟩⟩
    · have hu := m0_gen_e0 f
      have h1 : (f ⟨![1, 0, 0]⟩).v 1 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M6 K => z.v 1) hu).symm
      have h2 : (f ⟨![1, 0, 0]⟩).v 2 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M6 K => z.v 2) hu).symm
      have h3 : (f ⟨![1, 0, 0]⟩).v 3 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M6 K => z.v 3) hu).symm
      have hfeq : f = psi ((f ⟨![1, 0, 0]⟩).v 0) := LinearMap.ext fun x => by
        rw [m0_hom_form f x]
        exact LMod.ext fun i => by
          fin_cases i <;> simp [psi, h1, h2, h3, mat_smul_v, lmodAct] <;> ring
      have hc : (f ⟨![1, 0, 0]⟩).v 0 = 0 := by
        have h' := congrArg (fun z : M6 K => z.v 1) (LinearMap.congr_fun hf ⟨![0, 1, 0]⟩)
        rw [hfeq] at h'
        simpa [psi, betaMap, lmod_zero_v] using h'
      exact ⟨0, LinearMap.ext fun x => by
        rw [hfeq]; exact LMod.ext fun i => by fin_cases i <;> simp [psi, hc, lmod_zero_v]⟩
    · obtain ⟨hp1, hp2, ha2, hbc⟩ := m5_gen_props g
      have h20 : (g ⟨![0, 0, 1]⟩).v 0 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using
          congrArg (fun z : M6 K => z.v 1) ha2
      have h2z : g ⟨![0, 0, 1]⟩ = 0 := LMod.ext fun i => by
        have hi := (congrArg (fun z : M6 K => z.v i) hp2).symm
        fin_cases i
        · exact h20
        · exact (by simpa [triAE, mat_smul_v, lmodAct] using hi : _ = (0 : K))
        · exact (by simpa [triAE, mat_smul_v, lmodAct] using hi : _ = (0 : K))
        · exact (by simpa [triAE, mat_smul_v, lmodAct] using hi : _ = (0 : K))
      have h13 : (g ⟨![0, 1, 0]⟩).v 3 = 0 := by
        rw [h2z, smul_zero] at hbc
        simpa [triAE, mat_smul_v, lmodAct, lmod_zero_v] using
          congrArg (fun z : M6 K => z.v 2) hbc
      have h10 : (g ⟨![0, 1, 0]⟩).v 0 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M6 K => z.v 0) hp1).symm
      have h12 : (g ⟨![0, 1, 0]⟩).v 2 = 0 := by
        simpa [triAE, mat_smul_v, lmodAct] using (congrArg (fun z : M6 K => z.v 2) hp1).symm
      refine ⟨psi ((g ⟨![0, 1, 0]⟩).v 1), LinearMap.ext fun w => ?_⟩
      rw [m5_hom_apply g w, h2z, smul_zero, add_zero]
      exact LMod.ext fun i => by
        fin_cases i
        · simp [psi, betaMap, h10, triAE, lmod_add_v, lmod_ksmul_v, mat_smul_v, lmodAct]
        · simp [psi, betaMap, triAE, lmod_add_v, lmod_ksmul_v, mat_smul_v, lmodAct]; ring
        · rw [lmod_add_v, lmod_ksmul_v, lmod_ksmul_v]
          have ht : (triAE (K := K) 4 • g ⟨![0, 1, 0]⟩).v 2 = 0 := by
            simp [triAE, mat_smul_v, lmodAct, h13]
          change w.v 0 * (triAE (K := K) 4 • g ⟨![0, 1, 0]⟩).v 2 + w.v 1 * (g ⟨![0, 1, 0]⟩).v 2 =
            (g ⟨![0, 1, 0]⟩).v 1 * 0
          rw [ht, h12]; ring
        · rw [lmod_add_v, lmod_ksmul_v, lmod_ksmul_v]
          have ht : (triAE (K := K) 4 • g ⟨![0, 1, 0]⟩).v 3 = 0 := by
            simp [triAE, mat_smul_v, lmodAct]
          change w.v 0 * (triAE (K := K) 4 • g ⟨![0, 1, 0]⟩).v 3 + w.v 1 * (g ⟨![0, 1, 0]⟩).v 3 = 0
          rw [ht, h13]; ring

private lemma not_finGlDim_end_triple {K W : Type} [Field K]
    [AddCommGroup W] [Module K W] [Module (TriA K) W] [IsScalarTower K (TriA K) W]
    (hW : ExactTarget (K := K) W) :
    ¬ HasFiniteGlobalDim (Module.End (TriA K) (M0 K × M5 K × W)) := by
  let S := M0 K × M5 K × W
  have hS : ExactTarget (K := K) S :=
    exactTarget_prod (exactTarget_all K 0) (exactTarget_prod (exactTarget_all K 5) hW)
  let i0 : M0 K →ₗ[TriA K] S := LinearMap.inl (TriA K) (M0 K) (M5 K × W)
  let p0 : S →ₗ[TriA K] M0 K := LinearMap.fst (TriA K) (M0 K) (M5 K × W)
  let i2 : M5 K →ₗ[TriA K] S :=
    (LinearMap.inr (TriA K) (M0 K) (M5 K × W)).comp (LinearMap.inl (TriA K) (M5 K) W)
  let p2 : S →ₗ[TriA K] M5 K :=
    (LinearMap.fst (TriA K) (M5 K) W).comp (LinearMap.snd (TriA K) (M0 K) (M5 K × W))
  let e0 : Module.End (TriA K) S := i0.comp p0
  let e2 : Module.End (TriA K) S := i2.comp p2
  let a : Module.End (TriA K) S := i2.comp ((alphaMap K).comp p0)
  let b : Module.End (TriA K) S := i0.comp ((betaMap K).comp p2)
  refine not_hasFiniteGlobalDim_of_two_periodic (K := K)
    (e₀ := e0) (e₂ := e2) (a := a) (b := b)
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro ha
    exact one_ne_zero (congrArg (fun z : M5 K => z.v 2)
      (congrArg (fun s : S => s.2.1) (LinearMap.congr_fun ha (⟨![1, 0, 0]⟩, 0, 0))))
  · intro hb
    exact one_ne_zero (congrArg (fun z : M0 K => z.v 1)
      (congrArg Prod.fst (LinearMap.congr_fun hb (0, ⟨![0, 1, 0]⟩, 0))))
  · intro x hx
    refine ⟨fun hxb => ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨g, hg⟩ := (hS.1 (x.comp i0)).mp
        (LinearMap.ext fun w => LinearMap.congr_fun hxb (i2 w))
      refine ⟨g.comp p2, LinearMap.ext fun s => ?_⟩
      rw [← hx]
      exact LinearMap.congr_fun hg (p0 s)
    · rw [hy]
      exact LinearMap.ext fun s => by
        change y (i2 (alphaMap K (betaMap K (p2 s)))) = 0
        rw [show alphaMap K (betaMap K (p2 s)) = 0 from
          LinearMap.congr_fun (alpha_comp_beta K) (p2 s), map_zero, map_zero]
  · intro x hx
    refine ⟨fun hxa => ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨f, hf⟩ := (hS.2 (x.comp i2)).mp
        (LinearMap.ext fun v => LinearMap.congr_fun hxa (i0 v))
      refine ⟨f.comp p0, LinearMap.ext fun s => ?_⟩
      rw [← hx]
      exact LinearMap.congr_fun hf (p2 s)
    · rw [hy]
      exact LinearMap.ext fun s => by
        change y (i0 (betaMap K (alphaMap K (p0 s)))) = 0
        rw [show betaMap K (alphaMap K (p0 s)) = 0 from
          LinearMap.congr_fun (beta_comp_alpha K) (p0 s), map_zero, map_zero]
  · intro u huL huR
    obtain ⟨c, hc⟩ := end_m0_scalar (p0.comp (u.comp i0))
    refine ⟨c, LinearMap.ext fun s => ?_⟩
    calc u s = (e0 * (u * e0)) s := by rw [huR, huL]
      _ = i0 ((p0.comp (u.comp i0)) (p0 s)) := rfl
      _ = i0 (c • p0 s) := by rw [hc]; rfl
      _ = (c • e0) s := i0.map_smul_of_tower c (p0 s)
  · intro u huL huR
    obtain ⟨c, hc⟩ := end_m5_scalar (p2.comp (u.comp i2))
    refine ⟨c, LinearMap.ext fun s => ?_⟩
    calc u s = (e2 * (u * e2)) s := by rw [huR, huL]
      _ = i2 ((p2.comp (u.comp i2)) (p2 s)) := rfl
      _ = i2 (c • p2 s) := by rw [hc]; rfl
      _ = (c • e2) s := i2.map_smul_of_tower c (p2 s)

private lemma not_finGlDim_ADA (K : Type) [Field K] :
    ¬ HasFiniteGlobalDim (Module.End (TriA K) (TriA K × TriDA K)) := by
  let W := M1 K × M2 K × M3 K × M4 K
  have hW : ExactTarget (K := K) W :=
    exactTarget_prod (exactTarget_all K 1)
      (exactTarget_prod (exactTarget_all K 2)
        (exactTarget_prod (exactTarget_all K 3) (exactTarget_all K 4)))
  let sw : (TriA K × TriDA K) ≃ₗ[TriA K] (M0 K × M5 K × W) :=
    ((triADecomp K).prodCongr (LinearEquiv.refl (TriA K) (TriDA K))).trans
      { toFun := fun z => (z.1.1, z.2.2.2, z.1.2.1, z.1.2.2, z.2.1, z.2.2.1)
        invFun := fun w => ((w.1, w.2.2.1, w.2.2.2.1), (w.2.2.2.2.1, w.2.2.2.2.2, w.2.1))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact fun h => not_finGlDim_end_triple hW (hasFiniteGlobalDim_of_ringEquiv (endRingEquiv sw) h)

private abbrev MPre (K : Type) := M0 K × M5 K × M1 K × M2 K × M3 K × M4 K × M6 K

private lemma not_finGlDim_MPre (K : Type) [Field K] :
    ¬ HasFiniteGlobalDim (Module.End (TriA K) (MPre K)) :=
  not_finGlDim_end_triple
    (exactTarget_prod (exactTarget_all K 1)
      (exactTarget_prod (exactTarget_all K 2)
        (exactTarget_prod (exactTarget_all K 3)
          (exactTarget_prod (exactTarget_all K 4) (exactTarget_all K 6)))))

private lemma not_question2 : ¬ Question2 := fun h2 =>
  not_finGlDim_ADA ℂ (h2 ℂ (TriA ℂ) (triA_isAcyclicQuiverAlgebra ℂ) (TriDA ℂ) (triDA_isDual ℂ))

/-! ## Section 4: Additive closures, generator-cogenerators (Q1), and functorial finiteness -/

private lemma inAdd_self {R M : Type} [Ring R] [AddCommGroup M] [Module R M] :
    InAdd R M M :=
  ⟨1, { toFun := fun x _ => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    { toFun := fun f => f 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    LinearMap.ext fun _ => rfl⟩

private lemma inAdd_subsingleton {R M X : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] [Subsingleton X] : InAdd R M X :=
  ⟨0, 0, 0, LinearMap.ext fun x => Subsingleton.elim _ x⟩

private lemma inAdd_of_split {R M X Y : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (i : Y →ₗ[R] X) (p : X →ₗ[R] Y) (hpi : p.comp i = LinearMap.id)
    (hX : InAdd R M X) : InAdd R M Y := by
  obtain ⟨k, iX, pX, hX'⟩ := hX
  refine ⟨k, iX.comp i, p.comp pX, LinearMap.ext fun y => ?_⟩
  change p (pX (iX (i y))) = y
  rw [show pX (iX (i y)) = i y from LinearMap.congr_fun hX' (i y)]
  exact LinearMap.congr_fun hpi y

private lemma inAdd_of_equiv {R M X Y : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (e : X ≃ₗ[R] Y) (hX : InAdd R M X) : InAdd R M Y :=
  inAdd_of_split e.symm.toLinearMap e.toLinearMap (LinearMap.ext e.apply_symm_apply) hX

private lemma inAdd_prod {R M X Y : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (hX : InAdd R M X) (hY : InAdd R M Y) : InAdd R M (X × Y) := by
  obtain ⟨k₁, i₁, p₁, hp₁⟩ := hX
  obtain ⟨k₂, i₂, p₂, hp₂⟩ := hY
  refine ⟨k₁ + k₂,
    { toFun := fun z => Fin.addCases (i₁ z.1) (i₂ z.2)
      map_add' := fun z w => funext fun j => by
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp
      map_smul' := fun r z => funext fun j => by
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp },
    { toFun := fun f => (p₁ (fun a => f (Fin.castAdd k₂ a)), p₂ (fun b => f (Fin.natAdd k₁ b)))
      map_add' := fun f g => Prod.ext (p₁.map_add _ _) (p₂.map_add _ _)
      map_smul' := fun r f => Prod.ext (p₁.map_smul r _) (p₂.map_smul r _) },
    LinearMap.ext fun z => Prod.ext ?_ ?_⟩
  · simpa using LinearMap.congr_fun hp₁ z.1
  · simpa using LinearMap.congr_fun hp₂ z.2

private lemma inAdd_pi {R M : Type} [Ring R] [AddCommGroup M] [Module R M] :
    ∀ {n : ℕ} {F : Fin n → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module R (F j)],
      (∀ j, InAdd R M (F j)) → InAdd R M (∀ j, F j)
  | 0, _, _, _, _ => inAdd_subsingleton
  | n + 1, F, _, _, h => by
      have hrec : InAdd R M (∀ j : Fin n, F j.succ) := inAdd_pi fun j => h j.succ
      let e : (F 0 × (∀ j : Fin n, F j.succ)) ≃ₗ[R] (∀ j : Fin (n + 1), F j) :=
        { toFun := fun z => Fin.cases z.1 z.2
          invFun := fun f => (f 0, fun j => f j.succ)
          map_add' := fun z w => funext fun j => Fin.cases rfl (fun _ => rfl) j
          map_smul' := fun r z => funext fun j => Fin.cases rfl (fun _ => rfl) j
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun j => Fin.cases rfl (fun _ => rfl) j }
      exact inAdd_of_equiv e (inAdd_prod (h 0) hrec)

private lemma inAdd_fg_proj {A M P : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module A P] (hA : InAdd A M A)
    (hfin : Module.Finite A P) (_ : Module.Projective A P) : InAdd A M P := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  exact inAdd_of_split s p hs (inAdd_pi fun _ => hA)

private structure KView (K A E : Type) where
  val : E

private instance instAddKView (K A E : Type) [AddCommGroup E] :
    AddCommGroup (KView K A E) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg KView.mk (add_assoc _ _ _)
  zero_add _ := congrArg KView.mk (zero_add _)
  add_zero _ := congrArg KView.mk (add_zero _)
  add_comm _ _ := congrArg KView.mk (add_comm _ _)
  neg_add_cancel _ := congrArg KView.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg KView.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg KView.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg KView.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg KView.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg KView.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg KView.mk (SubNegMonoid.zsmul_neg' _ _)

private instance instModKKView (K A E : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup E] [Module A E] : Module K (KView K A E) where
  smul r x := ⟨algebraMap K A r • x.val⟩
  one_smul x := congrArg KView.mk (by
    change algebraMap K A 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul r s x := congrArg KView.mk (by
    change algebraMap K A (r * s) • x.val = algebraMap K A r • (algebraMap K A s • x.val)
    rw [map_mul, mul_smul])
  smul_zero r := congrArg KView.mk (smul_zero _)
  smul_add r x y := congrArg KView.mk (smul_add _ x.val y.val)
  add_smul r s x := congrArg KView.mk (by
    change algebraMap K A (r + s) • x.val = algebraMap K A r • x.val + algebraMap K A s • x.val
    rw [map_add, add_smul])
  zero_smul x := congrArg KView.mk (by rw [map_zero, zero_smul])

private lemma kview_finite (K A E : Type) [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [AddCommGroup E] [Module A E] (hE : Module.Finite A E) :
    Module.Finite K (KView K A E) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A E
  let pK : (Fin n → A) →ₗ[K] KView K A E :=
    { toFun := fun f => ⟨p f⟩
      map_add' := fun f g => congrArg KView.mk (p.map_add f g)
      map_smul' := fun r f => congrArg KView.mk (by
        have h1 : r • f = algebraMap K A r • f := funext fun j =>
          (algebraMap_smul A r (f j)).symm
        change p (r • f) = algebraMap K A r • p f
        rw [h1, p.map_smul]) }
  exact Module.Finite.of_surjective pK fun y => by
    obtain ⟨f, hf⟩ := hp y.val; exact ⟨f, congrArg KView.mk hf⟩

private def toKViewMap (K : Type) {A E F : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (u : E →ₗ[A] F) : KView K A E →ₗ[K] KView K A F where
  toFun x := ⟨u x.val⟩
  map_add' x y := congrArg KView.mk (u.map_add x.val y.val)
  map_smul' r x := congrArg KView.mk (u.map_smul (algebraMap K A r) x.val)

private noncomputable def exists_fin_k_equiv (K V : Type) [Field K]
    [AddCommGroup V] [Module K V] (_ : Module.Finite K V) :
    (n : ℕ) × (V ≃ₗ[K] (Fin n → K)) :=
  ⟨Module.finrank K V, (Module.finBasis K V).equivFun⟩

private lemma finite_A_of_kview (K A E : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup E] [Module A E] (hK : Module.Finite K (KView K A E)) :
    Module.Finite A E := by
  obtain ⟨n, e⟩ := exists_fin_k_equiv K (KView K A E) hK
  let p : (Fin n → A) →ₗ[A] E :=
    { toFun := fun f => ∑ j : Fin n, f j • (e.symm (Pi.single j 1)).val
      map_add' := fun f g => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine Module.Finite.of_surjective p fun x => ?_
  refine ⟨fun j => algebraMap K A (e ⟨x⟩ j), ?_⟩
  have hx : (⟨x⟩ : KView K A E) = ∑ j : Fin n, e ⟨x⟩ j • e.symm (Pi.single j 1) := by
    apply e.injective
    ext i
    simp [Pi.single_apply]
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → KView K A E),
      (∑ j ∈ s, g j).val = ∑ j ∈ s, (g j).val := by
    intro s g
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact congrArg ((g a).val + ·) ih
  exact ((congrArg KView.val hx).trans (hsum Finset.univ _)).symm

private lemma inAdd_fg_inj {K A DA M E : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [AddCommGroup DA] [Module K DA] [Module A DA]
    [AddCommGroup M] [Module A M] [AddCommGroup E] [Module A E]
    (hDA : IsKLinearDualLeft K A A DA) (hmDA : InAdd A M DA)
    (hfin : Module.Finite A E) (hinj : Module.Injective A E) : InAdd A M E := by
  obtain ⟨eD, heD⟩ := hDA
  obtain ⟨n, eK⟩ := exists_fin_k_equiv K (KView K A E) (kview_finite K A E hfin)
  let coord (j : Fin n) (x : E) : Module.Dual K A :=
    { toFun := fun y => eK ⟨y • x⟩ j
      map_add' := fun y z => by
        have h1 : (⟨(y + z) • x⟩ : KView K A E) = ⟨y • x⟩ + ⟨z • x⟩ :=
          congrArg KView.mk (add_smul y z x)
        rw [h1, map_add, Pi.add_apply]
      map_smul' := fun r y => by
        have h1 : (⟨(r • y) • x⟩ : KView K A E) = r • ⟨y • x⟩ :=
          congrArg KView.mk (by rw [Algebra.smul_def, mul_smul])
        change eK ⟨(r • y) • x⟩ j = r * eK ⟨y • x⟩ j
        rw [h1, eK.map_smul, Pi.smul_apply, smul_eq_mul] }
  let ι : E →ₗ[A] (Fin n → DA) :=
    { toFun := fun x j => eD.symm (coord j x)
      map_add' := fun x₁ x₂ => funext fun j => by
        have h1 : coord j (x₁ + x₂) = coord j x₁ + coord j x₂ := LinearMap.ext fun y => by
          change eK ⟨y • (x₁ + x₂)⟩ j = eK ⟨y • x₁⟩ j + eK ⟨y • x₂⟩ j
          have h2 : (⟨y • (x₁ + x₂)⟩ : KView K A E) = ⟨y • x₁⟩ + ⟨y • x₂⟩ :=
            congrArg KView.mk (smul_add y x₁ x₂)
          rw [h2, map_add, Pi.add_apply]
        change eD.symm (coord j (x₁ + x₂)) = eD.symm (coord j x₁) + eD.symm (coord j x₂)
        rw [h1, map_add]
      map_smul' := fun a x => funext fun j => eD.injective (LinearMap.ext fun y => by
        change eD (eD.symm (coord j (a • x))) y = eD (a • eD.symm (coord j x)) y
        rw [eD.apply_symm_apply, heD, eD.apply_symm_apply]
        change eK ⟨y • (a • x)⟩ j = eK ⟨(y * a) • x⟩ j
        rw [← mul_smul]) }
  have hι : Function.Injective ι := fun x₁ x₂ hx => by
    have hsub : ι (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    have hk : eK ⟨x₁ - x₂⟩ = 0 := funext fun j => by
      have h1 := congrArg (fun d => eD d 1) (congrFun hsub j)
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, eD.apply_symm_apply, Pi.zero_apply,
        map_zero, LinearMap.zero_apply] at h1
      simpa [coord, one_smul] using h1
    exact sub_eq_zero.mp (congrArg KView.val (eK.injective (hk.trans eK.map_zero.symm)))
  obtain ⟨p, hp⟩ := hinj.out ι hι LinearMap.id
  exact inAdd_of_split ι p (LinearMap.ext hp) (inAdd_pi fun _ => hmDA)

private lemma isGenCogen_of_contains {K A DA M : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [AddCommGroup DA] [Module K DA] [Module A DA]
    [AddCommGroup M] [Module A M] (hfinM : Module.Finite A M)
    (hDA : IsKLinearDualLeft K A A DA) (hA : InAdd A M A) (hmDA : InAdd A M DA) :
    IsGeneratorCogenerator A M :=
  ⟨hfinM, fun _ _ _ hf hp => inAdd_fg_proj hA hf hp,
    fun _ _ _ hf hi => inAdd_fg_inj hDA hmDA hf hi⟩

private lemma kview_equiv_finK {K A E : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup E] [Module K E] [Module A E] [IsScalarTower K A E]
    (_ : Module.Finite K E) : Module.Finite K (KView K A E) :=
  Module.Finite.equiv
    { toFun := KView.mk
      invFun := KView.val
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => congrArg KView.mk (algebraMap_smul A r x).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma fin_prod {R M N : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hM : Module.Finite R M) (hN : Module.Finite R N) :
    Module.Finite R (M × N) := by
  obtain ⟨m, pm, hpm⟩ := Module.Finite.exists_fin' R M
  obtain ⟨n, pn, hpn⟩ := Module.Finite.exists_fin' R N
  let p : (Fin (m + n) → R) →ₗ[R] (M × N) :=
    { toFun := fun f => (pm fun i => f (Fin.castAdd n i), pn fun j => f (Fin.natAdd m j))
      map_add' := fun _ _ => Prod.ext (pm.map_add _ _) (pn.map_add _ _)
      map_smul' := fun r _ => Prod.ext (pm.map_smul r _) (pn.map_smul r _) }
  refine Module.Finite.of_surjective p fun ⟨x, y⟩ => ?_
  obtain ⟨fm, rfl⟩ := hpm x
  obtain ⟨fn, rfl⟩ := hpn y
  exact ⟨Fin.addCases fm fn, Prod.ext
    (congrArg pm (funext fun i => Fin.addCases_left i))
    (congrArg pn (funext fun j => Fin.addCases_right j))⟩

private lemma fin_pi {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.Finite R M) : ∀ d : ℕ, Module.Finite R (Fin d → M)
  | 0 => Module.Finite.of_surjective (0 : R →ₗ[R] (Fin 0 → M))
      fun f => ⟨0, funext fun j => Fin.elim0 j⟩
  | d + 1 => by
      have := fin_prod hM (fin_pi hM d)
      let e : (M × (Fin d → M)) →ₗ[R] (Fin (d + 1) → M) :=
        { toFun := fun z => Fin.cases z.1 z.2
          map_add' := fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j
          map_smul' := fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j }
      exact Module.Finite.of_surjective e
        fun f => ⟨(f 0, fun j => f j.succ), funext fun j => Fin.cases rfl (fun _ => rfl) j⟩

private lemma proj_pi {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.Projective R M) : ∀ d : ℕ, Module.Projective R (Fin d → M)
  | 0 => Module.Projective.of_lifting_property fun _ _ _ =>
      ⟨0, LinearMap.ext fun f => by
        rw [show f = 0 from funext fun j => Fin.elim0 j, map_zero, map_zero]⟩
  | d + 1 => proj_of_equiv
      { toFun := fun z : M × (Fin d → M) => Fin.cases z.1 z.2
        invFun := fun f => (f 0, fun j => f j.succ)
        map_add' := fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j
        map_smul' := fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun j => Fin.cases rfl (fun _ => rfl) j }
      (proj_prod hM (proj_pi hM d))

private lemma not_question1 : ¬ Question1 := fun h1 => by
  have hfinDA : Module.Finite (TriA ℂ) (TriDA ℂ) :=
    finite_A_of_kview ℂ (TriA ℂ) (TriDA ℂ) (kview_equiv_finK inferInstance)
  have hfinM : Module.Finite (TriA ℂ) (TriA ℂ × TriDA ℂ) := fin_prod inferInstance hfinDA
  have hA : InAdd (TriA ℂ) (TriA ℂ × TriDA ℂ) (TriA ℂ) :=
    inAdd_of_split (LinearMap.inl _ _ _) (LinearMap.fst _ _ _) (LinearMap.ext fun _ => rfl)
      inAdd_self
  have hmDA : InAdd (TriA ℂ) (TriA ℂ × TriDA ℂ) (TriDA ℂ) :=
    inAdd_of_split (LinearMap.inr _ _ _) (LinearMap.snd _ _ _) (LinearMap.ext fun _ => rfl)
      inAdd_self
  have hgc : IsGeneratorCogenerator (TriA ℂ) (TriA ℂ × TriDA ℂ) :=
    isGenCogen_of_contains hfinM (triDA_isDual ℂ) hA hmDA
  exact not_finGlDim_ADA ℂ
    (h1 ℂ (TriA ℂ) (triA_isAcyclicQuiverAlgebra ℂ) (TriA ℂ × TriDA ℂ) hgc)

private lemma exists_hom_kspan {K A U V : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
    (hU : Module.Finite A U) (hV : Module.Finite A V) :
    ∃ (r : ℕ) (hs : Fin r → (U →ₗ[A] V)),
      ∀ h : U →ₗ[A] V, ∃ c : Fin r → K,
        ∀ u : U, h u = ∑ l : Fin r, algebraMap K A (c l) • hs l u := by
  have hKvU := kview_finite K A U hU
  have hKvV := kview_finite K A V hV
  let sub : Submodule K (KView K A U →ₗ[K] KView K A V) :=
    { carrier := {φ | ∃ h : U →ₗ[A] V, φ = toKViewMap K h}
      zero_mem' := ⟨0, rfl⟩
      add_mem' := by rintro _ _ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩; exact ⟨h₁ + h₂, rfl⟩
      smul_mem' := by
        rintro c _ ⟨h, rfl⟩
        refine ⟨{ toFun := fun u => algebraMap K A c • h u
                  map_add' := fun u₁ u₂ => by rw [map_add, smul_add]
                  map_smul' := fun a u => by
                    dsimp only [RingHom.id_apply]
                    rw [map_smul, smul_smul, Algebra.commutes, mul_smul] },
          LinearMap.ext fun _ => rfl⟩ }
  have hfinHom : Module.Finite K (KView K A U →ₗ[K] KView K A V) :=
    let ⟨_, eU⟩ := exists_fin_k_equiv K (KView K A U) hKvU
    let ⟨_, eV⟩ := exists_fin_k_equiv K (KView K A V) hKvV
    Module.Finite.equiv (LinearEquiv.arrowCongr eU.symm eV.symm)
  have hfinSub : Module.Finite K sub :=
    have := hfinHom; inferInstance
  obtain ⟨r, eS⟩ := exists_fin_k_equiv K sub hfinSub
  have hpick : ∀ l : Fin r, ∃ h : U →ₗ[A] V, (eS.symm (Pi.single l 1)).1 = toKViewMap K h :=
    fun l => (eS.symm (Pi.single l 1)).2
  choose hs hhs using hpick
  refine ⟨r, hs, fun h => ?_⟩
  let sh : sub := ⟨toKViewMap K h, ⟨h, rfl⟩⟩
  refine ⟨eS sh, fun u => ?_⟩
  have hdecomp : sh = ∑ l : Fin r, eS sh l • eS.symm (Pi.single l 1) :=
    eS.injective (funext fun i => by simp [Pi.single_apply])
  have happ : (sh.1 ⟨u⟩).val =
      ((∑ l : Fin r, eS sh l • (eS.symm (Pi.single l 1)).1) ⟨u⟩).val := by
    have h1 : sh.1 = ∑ l : Fin r, eS sh l • (eS.symm (Pi.single l 1)).1 := by
      simpa using congrArg Subtype.val hdecomp
    rw [h1]
  have hsum : ∀ (s : Finset (Fin r)) (g : Fin r → KView K A V),
      (∑ l ∈ s, g l).val = ∑ l ∈ s, (g l).val := by
    intro s g
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact congrArg ((g a).val + ·) ih
  change (sh.1 ⟨u⟩).val = _
  rw [happ, LinearMap.sum_apply, hsum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.smul_apply, hhs l]; rfl

private lemma isFuncFinite_of_finK {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [AddCommGroup M] [Module A M] (hM : Module.Finite A M) :
    IsFunctoriallyFiniteAdd A M := by
  intro X _ _ hX
  constructor
  · obtain ⟨r, gs, hgs⟩ := exists_hom_kspan (K := K) hM hX
    refine ⟨Fin r → M, inferInstance, inferInstance,
      fin_pi hM r, inAdd_pi fun _ => inAdd_self,
      ⟨{ toFun := fun z => ∑ l : Fin r, gs l (z l)
         map_add' := fun z w => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
         map_smul' := fun a z => by
           simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] },
       fun C' _ _ ⟨k, i, p, hpi⟩ g' => ?_⟩⟩
    classical
    let sng (s : Fin k) : M →ₗ[A] (Fin k → M) := LinearMap.single A (fun _ : Fin k => M) s
    choose c hc using fun s : Fin k => hgs (g'.comp (p.comp (sng s)))
    refine ⟨{ toFun := fun y l => ∑ s : Fin k, algebraMap K A (c s l) • i y s
              map_add' := fun y₁ y₂ => funext fun l => by
                simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
              map_smul' := fun a y => funext fun l => by
                simp only [map_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
                  smul_smul, Algebra.commutes] },
      LinearMap.ext fun y => ?_⟩
    change ∑ l : Fin r, gs l (∑ s : Fin k, algebraMap K A (c s l) • i y s) = g' y
    simp_rw [map_sum, map_smul]
    rw [Finset.sum_comm]
    calc ∑ s : Fin k, ∑ l : Fin r, algebraMap K A (c s l) • gs l (i y s)
        = ∑ s : Fin k, g' (p (Pi.single s (i y s))) := Finset.sum_congr rfl fun s _ => (hc s _).symm
      _ = g' (p (∑ s : Fin k, Pi.single s (i y s))) := by rw [← map_sum, ← map_sum]
      _ = g' (p (i y)) := congrArg (fun z => g' (p z))
          (funext fun t => by simp [Finset.sum_apply, Pi.single_apply])
      _ = g' y := congrArg g' (LinearMap.congr_fun hpi y)
  · obtain ⟨r, fs, hfs⟩ := exists_hom_kspan (K := K) hX hM
    refine ⟨Fin r → M, inferInstance, inferInstance,
      fin_pi hM r, inAdd_pi fun _ => inAdd_self,
      ⟨{ toFun := fun x l => fs l x
         map_add' := fun _ _ => funext fun l => (fs l).map_add _ _
         map_smul' := fun a _ => funext fun l => (fs l).map_smul a _ },
       fun C' _ _ ⟨k, i, p, hpi⟩ f' => ?_⟩⟩
    let prj (s : Fin k) : (Fin k → M) →ₗ[A] M :=
      { toFun := fun z => z s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    choose c hc using fun s : Fin k => hfs ((prj s).comp (i.comp f'))
    refine ⟨{ toFun := fun z => p (fun s => ∑ l : Fin r, algebraMap K A (c s l) • z l)
              map_add' := fun z₁ z₂ => by
                rw [← p.map_add]; refine congrArg p (funext fun s => ?_)
                change ∑ l, algebraMap K A (c s l) • (z₁ l + z₂ l) =
                  (∑ l, algebraMap K A (c s l) • z₁ l) + ∑ l, algebraMap K A (c s l) • z₂ l
                simp only [smul_add, Finset.sum_add_distrib]
              map_smul' := fun a z => by
                dsimp only [RingHom.id_apply]
                rw [← p.map_smul]; refine congrArg p (funext fun s => ?_)
                simp only [Pi.smul_apply, Finset.smul_sum, smul_smul, Algebra.commutes] },
      LinearMap.ext fun x => ?_⟩
    change p (fun s => ∑ l : Fin r, algebraMap K A (c s l) • fs l x) = f' x
    have heq : (fun s : Fin k => ∑ l : Fin r, algebraMap K A (c s l) • fs l x) = i (f' x) :=
      funext fun s => (hc s x).symm
    rw [heq]
    exact LinearMap.congr_fun hpi (f' x)

/-! ## Section 5: Minimal projective presentations and transpose uniqueness/additivity -/

private def SurjEndoInj (R : Type) [Ring R] : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Module R P], Module.Finite R P →
    ∀ u : P →ₗ[R] P, Function.Surjective u → Function.Injective u

private lemma k_inj_of_surj {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (_ : Module.Finite K V) {u : V →ₗ[K] V} (hu : Function.Surjective u) :
    Function.Injective u := by
  have h := LinearMap.finrank_range_add_finrank_ker u
  rw [LinearMap.range_eq_top.mpr hu, finrank_top] at h
  have hk0 : Module.finrank K (LinearMap.ker u) = 0 := by omega
  refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun x hx => ?_)
  let b := (Module.finBasis K (LinearMap.ker u)).equivFun
  have hbx : b ⟨x, hx⟩ = 0 := funext fun j => Fin.elim0 (hk0 ▸ j)
  exact congrArg Subtype.val (b.injective (hbx.trans b.map_zero.symm))

private lemma surjEndoInj_of_finK (K A : Type) [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] : SurjEndoInj A := fun P _ _ hP u hu => by
  have hK := kview_finite K A P hP
  have hsu : Function.Surjective (toKViewMap K u) := fun y => by
    obtain ⟨x, hx⟩ := hu y.val; exact ⟨⟨x⟩, congrArg KView.mk hx⟩
  have hinj := k_inj_of_surj hK hsu
  exact fun x y hxy => congrArg KView.val (hinj (congrArg KView.mk hxy))

private structure OpKView (K A E : Type) where
  val : E

private instance instAddOpKView (K A E : Type) [AddCommGroup E] :
    AddCommGroup (OpKView K A E) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg OpKView.mk (add_assoc _ _ _)
  zero_add _ := congrArg OpKView.mk (zero_add _)
  add_zero _ := congrArg OpKView.mk (add_zero _)
  add_comm _ _ := congrArg OpKView.mk (add_comm _ _)
  neg_add_cancel _ := congrArg OpKView.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg OpKView.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg OpKView.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg OpKView.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg OpKView.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg OpKView.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg OpKView.mk (SubNegMonoid.zsmul_neg' _ _)

private instance instModKOpKView (K A E : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup E] [Module Aᵐᵒᵖ E] : Module K (OpKView K A E) where
  smul r x := ⟨MulOpposite.op (algebraMap K A r) • x.val⟩
  one_smul x := congrArg OpKView.mk (by
    change MulOpposite.op (algebraMap K A 1) • x.val = x.val
    rw [map_one, MulOpposite.op_one, one_smul])
  mul_smul r s x := congrArg OpKView.mk (by
    change MulOpposite.op (algebraMap K A (r * s)) • x.val =
      MulOpposite.op (algebraMap K A r) • (MulOpposite.op (algebraMap K A s) • x.val)
    rw [mul_comm r s, map_mul, MulOpposite.op_mul, mul_smul])
  smul_zero _ := congrArg OpKView.mk (smul_zero _)
  smul_add _ x y := congrArg OpKView.mk (smul_add _ x.val y.val)
  add_smul r s x := congrArg OpKView.mk (by
    change MulOpposite.op (algebraMap K A (r + s)) • x.val =
      MulOpposite.op (algebraMap K A r) • x.val + MulOpposite.op (algebraMap K A s) • x.val
    rw [map_add, MulOpposite.op_add, add_smul])
  zero_smul x := congrArg OpKView.mk (by
    rw [map_zero, MulOpposite.op_zero, zero_smul])

private lemma opKView_finite (K A E : Type) [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [AddCommGroup E] [Module Aᵐᵒᵖ E] (hE : Module.Finite Aᵐᵒᵖ E) :
    Module.Finite K (OpKView K A E) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ E
  let pK : (Fin n → A) →ₗ[K] OpKView K A E :=
    { toFun := fun f => ⟨p fun j => MulOpposite.op (f j)⟩
      map_add' := fun _ _ => congrArg OpKView.mk (p.map_add _ _)
      map_smul' := fun r f => congrArg OpKView.mk (by
        have h1 : (fun j => MulOpposite.op (r • f j)) =
            MulOpposite.op (algebraMap K A r) • fun j => MulOpposite.op (f j) :=
          funext fun j => congrArg MulOpposite.op
            ((Algebra.smul_def r (f j)).trans (Algebra.commutes r (f j)))
        change p (fun j => MulOpposite.op (r • f j)) =
          MulOpposite.op (algebraMap K A r) • p fun j => MulOpposite.op (f j)
        rw [h1, p.map_smul]) }
  exact Module.Finite.of_surjective pK fun y => by
    obtain ⟨f, hf⟩ := hp y.val
    exact ⟨fun j => (f j).unop, congrArg OpKView.mk hf⟩

private lemma finite_op_of_opKView (K A E : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup E] [Module Aᵐᵒᵖ E] (hK : Module.Finite K (OpKView K A E)) :
    Module.Finite Aᵐᵒᵖ E := by
  obtain ⟨n, e⟩ := exists_fin_k_equiv K (OpKView K A E) hK
  let p : (Fin n → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] E :=
    { toFun := fun f => ∑ j : Fin n, f j • (e.symm (Pi.single j 1)).val
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine Module.Finite.of_surjective p fun x => ?_
  refine ⟨fun j => MulOpposite.op (algebraMap K A (e ⟨x⟩ j)), ?_⟩
  have hx : (⟨x⟩ : OpKView K A E) = ∑ j : Fin n, e ⟨x⟩ j • e.symm (Pi.single j 1) :=
    e.injective (funext fun i => by simp [Pi.single_apply])
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → OpKView K A E),
      (∑ j ∈ s, g j).val = ∑ j ∈ s, (g j).val := fun s g => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]; exact congrArg ((g a).val + ·) ih
  exact ((congrArg OpKView.val hx).trans (hsum Finset.univ _)).symm

private lemma surjEndoInj_op_of_finK (K A : Type) [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] : SurjEndoInj Aᵐᵒᵖ := fun P _ _ hP u hu => by
  have hK := opKView_finite K A P hP
  let uK : OpKView K A P →ₗ[K] OpKView K A P :=
    { toFun := fun x => ⟨u x.val⟩
      map_add' := fun x y => congrArg OpKView.mk (u.map_add x.val y.val)
      map_smul' := fun r x => congrArg OpKView.mk (u.map_smul _ x.val) }
  have hinj := k_inj_of_surj hK (u := uK) fun y => by
    obtain ⟨x, hx⟩ := hu y.val; exact ⟨⟨x⟩, congrArg OpKView.mk hx⟩
  exact fun x y hxy => congrArg OpKView.val (hinj (congrArg OpKView.mk hxy))

private lemma isSuperfluous_bot {R P : Type} [Ring R] [AddCommGroup P] [Module R P] :
    IsSuperfluousSubmodule (⊥ : Submodule R P) :=
  fun T hT => by simpa using hT

private lemma isSuperfluous_subsingleton {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    [Subsingleton P] (S : Submodule R P) : IsSuperfluousSubmodule S :=
  fun T _ => eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 0]; exact T.zero_mem

private lemma isSuperfluous_mono {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    {S₁ S₂ : Submodule R P} (h : S₁ ≤ S₂) (h₂ : IsSuperfluousSubmodule S₂) :
    IsSuperfluousSubmodule S₁ :=
  fun T hT => h₂ T (eq_top_iff.mpr (by rw [← hT]; exact sup_le_sup_right h T))

private lemma isSuperfluous_sup {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    {S₁ S₂ : Submodule R P} (h₁ : IsSuperfluousSubmodule S₁) (h₂ : IsSuperfluousSubmodule S₂) :
    IsSuperfluousSubmodule (S₁ ⊔ S₂) :=
  fun T hT => h₂ T (h₁ (S₂ ⊔ T) (by rwa [sup_assoc] at hT))

private lemma isSuperfluous_map {R P Q : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] {S : Submodule R P} (hS : IsSuperfluousSubmodule S)
    (l : P →ₗ[R] Q) : IsSuperfluousSubmodule (S.map l) := fun T hT => by
  have hc : S ⊔ T.comap l = ⊤ := eq_top_iff.mpr fun x _ => by
    have hlx : l x ∈ S.map l ⊔ T := by rw [hT]; trivial
    rcases Submodule.mem_sup.mp hlx with ⟨_, ⟨s, hs, rfl⟩, t, ht, hst⟩
    refine Submodule.mem_sup.mpr ⟨s, hs, x - s, ?_, add_sub_cancel s x⟩
    change l (x - s) ∈ T
    rw [map_sub, ← hst, add_sub_cancel_left]
    exact ht
  have hct := hS (T.comap l) hc
  have hle : S.map l ≤ T := by
    rintro _ ⟨s, _, rfl⟩
    have : s ∈ T.comap l := by rw [hct]; trivial
    exact this
  rwa [sup_eq_right.mpr hle] at hT

private lemma isSuperfluous_prod {R P Q : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] {S₁ : Submodule R P} {S₂ : Submodule R Q}
    (h₁ : IsSuperfluousSubmodule S₁) (h₂ : IsSuperfluousSubmodule S₂) :
    IsSuperfluousSubmodule (S₁.prod S₂) := by
  have heq : S₁.prod S₂ = S₁.map (LinearMap.inl R P Q) ⊔ S₂.map (LinearMap.inr R P Q) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, hy⟩
      exact Submodule.mem_sup.mpr
        ⟨(x, 0), ⟨x, hx, rfl⟩, (0, y), ⟨y, hy, rfl⟩, Prod.ext (add_zero x) (zero_add y)⟩
    · rintro h
      rcases Submodule.mem_sup.mp h with ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, hxy⟩
      have h1 : x' = x := by simpa using congrArg Prod.fst hxy
      have h2 : y' = y := by simpa using congrArg Prod.snd hxy
      exact ⟨h1 ▸ hx', h2 ▸ hy'⟩
  rw [heq]
  exact isSuperfluous_sup (isSuperfluous_map h₁ _) (isSuperfluous_map h₂ _)

private lemma surj_of_comp_cover {R P Z : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup Z] [Module R Z] {p : P →ₗ[R] Z} (hsup : IsSuperfluousSubmodule (LinearMap.ker p))
    {u : P →ₗ[R] P} (hpu : p.comp u = p) : Function.Surjective u := by
  refine LinearMap.range_eq_top.mp (hsup (LinearMap.range u) (eq_top_iff.mpr fun x _ => ?_))
  refine Submodule.mem_sup.mpr ⟨x - u x, ?_, u x, ⟨x, rfl⟩, sub_add_cancel x (u x)⟩
  rw [LinearMap.mem_ker, map_sub, show p (u x) = p x from LinearMap.congr_fun hpu x, sub_self]

private lemma projCover_iso {R P Q Z : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup Z] [Module R Z]
    (hR : SurjEndoInj R) {p : P →ₗ[R] Z} {q : Q →ₗ[R] Z}
    (hp : IsProjectiveCover p) (hq : IsProjectiveCover q) :
    ∃ α : P ≃ₗ[R] Q, q.comp α.toLinearMap = p := by
  obtain ⟨hPf, hPp, hPs, hPk⟩ := hp
  obtain ⟨_, hQp, hQs, hQk⟩ := hq
  obtain ⟨u, hu⟩ := Module.projective_lifting_property q p hQs
  obtain ⟨v, hv⟩ := Module.projective_lifting_property p q hPs
  have hvu_surj : Function.Surjective (v.comp u) :=
    surj_of_comp_cover hPk (by rw [← LinearMap.comp_assoc, hv, hu])
  have hvu_inj : Function.Injective (v.comp u) := hR P hPf (v.comp u) hvu_surj
  have hu_inj : Function.Injective u := fun _ _ h => hvu_inj (congrArg v h)
  have huv_surj : Function.Surjective (u.comp v) :=
    surj_of_comp_cover hQk (by rw [← LinearMap.comp_assoc, hu, hv])
  have hu_surj : Function.Surjective u := fun y => by
    obtain ⟨y', hy'⟩ := huv_surj y; exact ⟨v y', hy'⟩
  exact ⟨LinearEquiv.ofBijective u ⟨hu_inj, hu_surj⟩, hu⟩

private lemma minProjPres_iso {R P₁ P₀ Q₁ Q₀ Z : Type} [Ring R]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₀] [Module R Q₀]
    [AddCommGroup Z] [Module R Z] (hR : SurjEndoInj R)
    {f : P₁ →ₗ[R] P₀} {p : P₀ →ₗ[R] Z} {g : Q₁ →ₗ[R] Q₀} {q : Q₀ →ₗ[R] Z}
    (hf : IsMinimalProjPresentation f p) (hg : IsMinimalProjPresentation g q) :
    ∃ (α₁ : P₁ ≃ₗ[R] Q₁) (α₀ : P₀ ≃ₗ[R] Q₀),
      g.comp α₁.toLinearMap = α₀.toLinearMap.comp f := by
  obtain ⟨hp, hP₁f, hP₁p, hfr, hfk⟩ := hf
  obtain ⟨hq, hQ₁f, hQ₁p, hgr, hgk⟩ := hg
  obtain ⟨α₀, hα₀⟩ := projCover_iso hR hp hq
  let f' : P₁ →ₗ[R] LinearMap.ker q :=
    { toFun := fun x => ⟨α₀ (f x), by
        have hx : f x ∈ LinearMap.ker p := hfr ▸ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, show q (α₀ (f x)) = p (f x) from LinearMap.congr_fun hα₀ (f x)]
        exact hx⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun r x => Subtype.ext (by simp) }
  let g' : Q₁ →ₗ[R] LinearMap.ker q :=
    { toFun := fun y => ⟨g y, hgr ▸ ⟨y, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (g.map_add x y)
      map_smul' := fun r x => Subtype.ext (g.map_smul r x) }
  have hf's : Function.Surjective f' := fun ⟨y, hy⟩ => by
    have h1 : α₀.symm y ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, ← LinearMap.congr_fun hα₀ (α₀.symm y)]
      simpa using hy
    obtain ⟨x, hx⟩ := hfr.symm ▸ h1
    exact ⟨x, Subtype.ext (by change α₀ (f x) = y; rw [hx, α₀.apply_symm_apply])⟩
  have hg's : Function.Surjective g' := fun ⟨y, hy⟩ => by
    obtain ⟨x, hx⟩ := hgr.symm ▸ hy; exact ⟨x, Subtype.ext hx⟩
  have hf'k : LinearMap.ker f' = LinearMap.ker f := by
    ext x; simp [f']
  have hg'k : LinearMap.ker g' = LinearMap.ker g := by
    ext x; simp [g']
  obtain ⟨α₁, hα₁⟩ := projCover_iso hR
    ⟨hP₁f, hP₁p, hf's, hf'k.symm ▸ hfk⟩ ⟨hQ₁f, hQ₁p, hg's, hg'k.symm ▸ hgk⟩
  exact ⟨α₁, α₀, LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hα₁ x)⟩

private abbrev TrCoker {R P₁ P₀ : Type} [Ring R] [AddCommGroup P₁] [Module R P₁]
    [AddCommGroup P₀] [Module R P₀] (f : P₁ →ₗ[R] P₀) : Type :=
  (P₁ →ₗ[R] R) ⧸ LinearMap.range (dualHomMap f)

private noncomputable def trCokerEquivOfIso {R P₁ P₀ Q₁ Q₀ : Type} [Ring R]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₀] [Module R Q₀]
    {f : P₁ →ₗ[R] P₀} {g : Q₁ →ₗ[R] Q₀} (α₁ : P₁ ≃ₗ[R] Q₁) (α₀ : P₀ ≃ₗ[R] Q₀)
    (hcomm : g.comp α₁.toLinearMap = α₀.toLinearMap.comp f) :
    TrCoker g ≃ₗ[Rᵐᵒᵖ] TrCoker f := by
  let toM : (Q₁ →ₗ[R] R) →ₗ[Rᵐᵒᵖ] TrCoker f :=
    (Submodule.mkQ _).comp (dualHomMap α₁.toLinearMap)
  have hto : LinearMap.range (dualHomMap g) ≤ LinearMap.ker toM := by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ.comp α₀.toLinearMap, ?_⟩
    change (φ.comp α₀.toLinearMap).comp f = (φ.comp g).comp α₁.toLinearMap
    rw [LinearMap.comp_assoc, ← hcomm, LinearMap.comp_assoc]
  let frM : (P₁ →ₗ[R] R) →ₗ[Rᵐᵒᵖ] TrCoker g :=
    (Submodule.mkQ _).comp (dualHomMap α₁.symm.toLinearMap)
  have hfr : LinearMap.range (dualHomMap f) ≤ LinearMap.ker frM := by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ.comp α₀.symm.toLinearMap, ?_⟩
    exact LinearMap.ext fun y => by
      change φ (α₀.symm (g y)) = φ (f (α₁.symm y))
      have h1 := LinearMap.congr_fun hcomm (α₁.symm y)
      change g (α₁ (α₁.symm y)) = α₀ (f (α₁.symm y)) at h1
      rw [α₁.apply_symm_apply] at h1
      rw [h1, α₀.symm_apply_apply]
  let F := Submodule.liftQ _ toM hto
  let G := Submodule.liftQ _ frM hfr
  exact
    { toFun := F
      invFun := G
      map_add' := F.map_add
      map_smul' := F.map_smul
      left_inv := fun z => by
        refine Submodule.Quotient.induction_on _ z fun ψ => ?_
        apply congrArg (Submodule.mkQ _)
        exact LinearMap.ext fun y => congrArg ψ (α₁.apply_symm_apply y)
      right_inv := fun z => by
        refine Submodule.Quotient.induction_on _ z fun ψ => ?_
        apply congrArg (Submodule.mkQ _)
        exact LinearMap.ext fun x => congrArg ψ (α₁.symm_apply_apply x) }

private lemma minProjPres_comp_equiv {R P₁ P₀ Z Z' : Type} [Ring R]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    [AddCommGroup Z] [Module R Z] [AddCommGroup Z'] [Module R Z']
    {f : P₁ →ₗ[R] P₀} {p : P₀ →ₗ[R] Z} (hf : IsMinimalProjPresentation f p)
    (e : Z ≃ₗ[R] Z') : IsMinimalProjPresentation f (e.toLinearMap.comp p) := by
  obtain ⟨⟨hPf, hPp, hPs, hPk⟩, h1, h2, hfr, hfk⟩ := hf
  have hker : LinearMap.ker (e.toLinearMap.comp p) = LinearMap.ker p := by
    ext x; simp
  exact ⟨⟨hPf, hPp, e.surjective.comp hPs, hker.symm ▸ hPk⟩, h1, h2, hker.symm ▸ hfr, hfk⟩

private lemma minProjPres_prod {R P₁ P₀ Z Q₁ Q₀ W : Type} [Ring R]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀] [AddCommGroup Z] [Module R Z]
    [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₀] [Module R Q₀] [AddCommGroup W] [Module R W]
    {f : P₁ →ₗ[R] P₀} {p : P₀ →ₗ[R] Z} {g : Q₁ →ₗ[R] Q₀} {q : Q₀ →ₗ[R] W}
    (hf : IsMinimalProjPresentation f p) (hg : IsMinimalProjPresentation g q) :
    IsMinimalProjPresentation (f.prodMap g) (p.prodMap q) := by
  obtain ⟨⟨hP₀f, hP₀p, hPs, hPk⟩, hP₁f, hP₁p, hfr, hfk⟩ := hf
  obtain ⟨⟨hQ₀f, hQ₀p, hQs, hQk⟩, hQ₁f, hQ₁p, hgr, hgk⟩ := hg
  have hkp : LinearMap.ker (p.prodMap q) = (LinearMap.ker p).prod (LinearMap.ker q) := by
    ext ⟨x, y⟩; simp
  have hkf : LinearMap.ker (f.prodMap g) = (LinearMap.ker f).prod (LinearMap.ker g) := by
    ext ⟨x, y⟩; simp
  have hrf : LinearMap.range (f.prodMap g) = (LinearMap.range f).prod (LinearMap.range g) := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_range, Submodule.mem_prod, Prod.exists, LinearMap.prodMap_apply,
      Prod.mk.injEq]
    exact ⟨fun ⟨a, b, ha, hb⟩ => ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨a, b, ha, hb⟩⟩
  refine ⟨⟨fin_prod hP₀f hQ₀f, proj_prod hP₀p hQ₀p,
      hPs.prodMap hQs, hkp ▸ isSuperfluous_prod hPk hQk⟩,
    fin_prod hP₁f hQ₁f, proj_prod hP₁p hQ₁p,
    by rw [hrf, hkp, hfr, hgr], hkf ▸ isSuperfluous_prod hfk hgk⟩

private noncomputable def trCokerProdEquiv {R P₁ P₀ Q₁ Q₀ : Type} [Ring R]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₀] [Module R Q₀]
    (f : P₁ →ₗ[R] P₀) (g : Q₁ →ₗ[R] Q₀) :
    TrCoker (f.prodMap g) ≃ₗ[Rᵐᵒᵖ] (TrCoker f × TrCoker g) := by
  let toM : (P₁ × Q₁ →ₗ[R] R) →ₗ[Rᵐᵒᵖ] (TrCoker f × TrCoker g) :=
    ((Submodule.mkQ (LinearMap.range (dualHomMap f))).comp
        (dualHomMap (LinearMap.inl R P₁ Q₁))).prod
      ((Submodule.mkQ (LinearMap.range (dualHomMap g))).comp
        (dualHomMap (LinearMap.inr R P₁ Q₁)))
  have hto : LinearMap.range (dualHomMap (f.prodMap g)) ≤ LinearMap.ker toM := by
    rintro _ ⟨φ, rfl⟩
    refine Prod.ext
      ((Submodule.Quotient.mk_eq_zero _).mpr
        ⟨φ.comp (LinearMap.inl R P₀ Q₀), LinearMap.ext fun x => ?_⟩)
      ((Submodule.Quotient.mk_eq_zero _).mpr
        ⟨φ.comp (LinearMap.inr R P₀ Q₀), LinearMap.ext fun y => ?_⟩)
    · change φ (f x, 0) = φ (f x, g 0); rw [g.map_zero]
    · change φ (0, g y) = φ (f 0, g y); rw [f.map_zero]
  let F := Submodule.liftQ _ toM hto
  let G₁ : TrCoker f →ₗ[Rᵐᵒᵖ] TrCoker (f.prodMap g) :=
    Submodule.liftQ _ ((Submodule.mkQ _).comp (dualHomMap (LinearMap.fst R P₁ Q₁)))
      (by rintro _ ⟨φ, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ.comp (LinearMap.fst R P₀ Q₀), rfl⟩)
  let G₂ : TrCoker g →ₗ[Rᵐᵒᵖ] TrCoker (f.prodMap g) :=
    Submodule.liftQ _ ((Submodule.mkQ _).comp (dualHomMap (LinearMap.snd R P₁ Q₁)))
      (by rintro _ ⟨φ, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ.comp (LinearMap.snd R P₀ Q₀), rfl⟩)
  exact
    { toFun := F
      invFun := fun z => G₁ z.1 + G₂ z.2
      map_add' := F.map_add
      map_smul' := F.map_smul
      left_inv := fun z => Submodule.Quotient.induction_on _ z fun ψ => by
        change Submodule.mkQ _ ((ψ.comp (LinearMap.inl R P₁ Q₁)).comp (LinearMap.fst R P₁ Q₁)) +
          Submodule.mkQ _ ((ψ.comp (LinearMap.inr R P₁ Q₁)).comp (LinearMap.snd R P₁ Q₁)) =
          Submodule.mkQ _ ψ
        rw [← map_add]
        refine congrArg (Submodule.mkQ _) (LinearMap.ext fun ⟨x, y⟩ => ?_)
        change ψ (x, 0) + ψ (0, y) = ψ (x, y)
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      right_inv := fun ⟨z₁, z₂⟩ =>
        Submodule.Quotient.induction_on _ z₁ fun ψ₁ =>
          Submodule.Quotient.induction_on _ z₂ fun ψ₂ => by
            change F (G₁ (Submodule.mkQ _ ψ₁) + G₂ (Submodule.mkQ _ ψ₂)) = _
            rw [map_add]
            have h1 : F (G₁ (Submodule.mkQ _ ψ₁)) = (Submodule.mkQ _ ψ₁, 0) :=
              Prod.ext rfl (by
                change Submodule.mkQ _ ((ψ₁.comp (LinearMap.fst R P₁ Q₁)).comp
                  (LinearMap.inr R P₁ Q₁)) = 0
                rw [show (ψ₁.comp (LinearMap.fst R P₁ Q₁)).comp (LinearMap.inr R P₁ Q₁) = 0 from
                  LinearMap.ext fun _ => ψ₁.map_zero, map_zero])
            have h2 : F (G₂ (Submodule.mkQ _ ψ₂)) = (0, Submodule.mkQ _ ψ₂) :=
              Prod.ext (by
                change Submodule.mkQ _ ((ψ₂.comp (LinearMap.snd R P₁ Q₁)).comp
                  (LinearMap.inl R P₁ Q₁)) = 0
                rw [show (ψ₂.comp (LinearMap.snd R P₁ Q₁)).comp (LinearMap.inl R P₁ Q₁) = 0 from
                  LinearMap.ext fun _ => ψ₂.map_zero, map_zero]) rfl
            change F (G₁ (Submodule.mkQ _ ψ₁)) + F (G₂ (Submodule.mkQ _ ψ₂)) =
              (Submodule.mkQ _ ψ₁, Submodule.mkQ _ ψ₂)
            rw [h1, h2, Prod.mk_add_mk, add_zero, zero_add] }

private lemma minProjPres_proj {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    (hPf : Module.Finite R P) (hPp : Module.Projective R P) :
    IsMinimalProjPresentation (0 : PUnit →ₗ[R] P) (LinearMap.id : P →ₗ[R] P) :=
  ⟨⟨hPf, hPp, Function.surjective_id,
      (LinearMap.ker_id (R := R) (M := P)).symm ▸ isSuperfluous_bot⟩,
    Module.Finite.of_surjective (0 : R →ₗ[R] PUnit) fun _ => ⟨0, rfl⟩,
    Module.Projective.of_lifting_property fun _ g _ =>
      ⟨0, LinearMap.ext fun u => by rw [Subsingleton.elim u 0, map_zero, map_zero]⟩,
    by rw [LinearMap.range_zero, LinearMap.ker_id],
    isSuperfluous_subsingleton _⟩

private lemma m_proj (K : Type) [Field K] :
    Module.Projective (TriA K) (M0 K) ∧ Module.Projective (TriA K) (M1 K) ∧
      Module.Projective (TriA K) (M2 K) := by
  have h := proj_of_equiv (triADecomp K) (inferInstance : Module.Projective (TriA K) (TriA K))
  have h12 : Module.Projective (TriA K) (M1 K × M2 K) :=
    Module.Projective.of_split (LinearMap.inr (TriA K) (M0 K) (M1 K × M2 K))
      (LinearMap.snd (TriA K) (M0 K) (M1 K × M2 K)) (LinearMap.ext fun _ => rfl)
  have h2 : Module.Projective (TriA K) (M2 K) :=
    Module.Projective.of_split (LinearMap.inr (TriA K) (M1 K) (M2 K))
      (LinearMap.snd (TriA K) (M1 K) (M2 K)) (LinearMap.ext fun _ => rfl)
  exact ⟨proj_of_prod_left h, proj_of_prod_left h12, h2⟩

private lemma m_finA (K : Type) [Field K] (t : Fin 7) : Module.Finite (TriA K) (MAt K t) :=
  finite_A_of_kview K (TriA K) (MAt K t) (kview_equiv_finK inferInstance)

private abbrev rmodDim : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3

private structure NAt (K : Type) (s : Fin 3) where
  v : Fin (rmodDim s) → K

private lemma NAt.ext {K : Type} {s : Fin 3} {x y : NAt K s}
    (h : ∀ i, x.v i = y.v i) : x = y := by
  cases x; cases y; exact congrArg NAt.mk (funext h)

private instance instAddNAt (K : Type) [Field K] (s : Fin 3) : AddCommGroup (NAt K s) where
  zero := ⟨0⟩
  add x y := ⟨x.v + y.v⟩
  neg x := ⟨-x.v⟩
  sub x y := ⟨x.v - y.v⟩
  nsmul n x := ⟨n • x.v⟩
  zsmul n x := ⟨n • x.v⟩
  add_assoc _ _ _ := NAt.ext fun _ => add_assoc _ _ _
  zero_add _ := NAt.ext fun _ => zero_add _
  add_zero _ := NAt.ext fun _ => add_zero _
  add_comm _ _ := NAt.ext fun _ => add_comm _ _
  neg_add_cancel _ := NAt.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := NAt.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := NAt.ext fun _ => zero_nsmul _
  nsmul_succ _ _ := NAt.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := NAt.ext fun _ => zero_zsmul _
  zsmul_succ' _ _ := NAt.ext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := NAt.ext fun _ => SubNegMonoid.zsmul_neg' _ _

private instance instModKNAt (K : Type) [Field K] (s : Fin 3) : Module K (NAt K s) where
  smul c x := ⟨c • x.v⟩
  one_smul _ := NAt.ext fun _ => one_smul K _
  mul_smul c d x := NAt.ext fun i => mul_smul c d (x.v i)
  smul_zero c := NAt.ext fun _ => smul_zero c
  smul_add c x y := NAt.ext fun i => smul_add c (x.v i) (y.v i)
  add_smul c d x := NAt.ext fun i => add_smul c d (x.v i)
  zero_smul x := NAt.ext fun i => zero_smul K (x.v i)

private lemma nat_zero_v {K : Type} [Field K] {s : Fin 3} (i : Fin (rmodDim s)) :
    (0 : NAt K s).v i = 0 := rfl
private lemma nat_add_v {K : Type} [Field K] {s : Fin 3} (x y : NAt K s) (i : Fin (rmodDim s)) :
    (x + y).v i = x.v i + y.v i := rfl
private lemma nat_ksmul_v {K : Type} [Field K] {s : Fin 3} (c : K) (x : NAt K s)
    (i : Fin (rmodDim s)) : (c • x).v i = c * x.v i := rfl

private def rmodAct {K : Type} [Field K] : ∀ (s : Fin 3), TriA K →
    (Fin (rmodDim s) → K) → (Fin (rmodDim s) → K)
  | 0, r, y => ![y 0 * r.val 0]
  | 1, r, y => ![y 0 * r.val 1, y 0 * r.val 3 + y 1 * r.val 0]
  | 2, r, y => ![y 0 * r.val 2, y 0 * r.val 4 + y 1 * r.val 1, y 0 * r.val 5 + y 2 * r.val 0]

private instance instModOpNAt (K : Type) [Field K] (s : Fin 3) :
    Module (TriA K)ᵐᵒᵖ (NAt K s) where
  smul r x := ⟨rmodAct s r.unop x.v⟩
  one_smul x := NAt.ext fun i => by
    change rmodAct s 1 x.v i = x.v i
    fin_cases s <;> fin_cases i <;> (simp [rmodAct, triA_one_val, triAOne]; try rfl)
  mul_smul r t x := NAt.ext fun i => by
    change rmodAct s (t.unop * r.unop) x.v i = rmodAct s r.unop (rmodAct s t.unop x.v) i
    fin_cases s <;> fin_cases i <;> simp [rmodAct, triA_mul_val, triAMul] <;> ring
  smul_zero r := NAt.ext fun i => by
    change rmodAct s r.unop 0 i = 0
    fin_cases s <;> fin_cases i <;> simp [rmodAct]
  smul_add r x y := NAt.ext fun i => by
    change rmodAct s r.unop (x.v + y.v) i = rmodAct s r.unop x.v i + rmodAct s r.unop y.v i
    fin_cases s <;> fin_cases i <;> simp [rmodAct] <;> ring
  add_smul r t x := NAt.ext fun i => by
    change rmodAct s (r.unop + t.unop) x.v i = rmodAct s r.unop x.v i + rmodAct s t.unop x.v i
    fin_cases s <;> fin_cases i <;> simp [rmodAct, triA_add_val] <;> ring
  zero_smul x := NAt.ext fun i => by
    change rmodAct s 0 x.v i = 0
    fin_cases s <;> fin_cases i <;> simp [rmodAct, triA_zero_val]

private lemma nat_smul_v {K : Type} [Field K] {s : Fin 3} (r : TriA K) (x : NAt K s)
    (i : Fin (rmodDim s)) : (MulOpposite.op r • x).v i = rmodAct s r x.v i := rfl

private abbrev N0 (K : Type) := NAt K 0
private abbrev N1 (K : Type) := NAt K 1
private abbrev N2 (K : Type) := NAt K 2

private def triAOpDecomp (K : Type) [Field K] :
    (TriA K)ᵐᵒᵖ ≃ₗ[(TriA K)ᵐᵒᵖ] (N0 K × N1 K × N2 K) where
  toFun x := (⟨![x.unop.val 0]⟩, ⟨![x.unop.val 1, x.unop.val 3]⟩,
    ⟨![x.unop.val 2, x.unop.val 4, x.unop.val 5]⟩)
  invFun z := MulOpposite.op ⟨![z.1.v 0, z.2.1.v 0, z.2.2.v 0, z.2.1.v 1, z.2.2.v 1, z.2.2.v 2]⟩
  map_add' _ _ := Prod.ext (NAt.ext fun i => by fin_cases i; rfl)
    (Prod.ext (NAt.ext fun i => by fin_cases i <;> rfl)
      (NAt.ext fun i => by fin_cases i <;> rfl))
  map_smul' r x := by
    have hmul : (r • x).unop = x.unop * r.unop := rfl
    have hval : ∀ k : Fin 6, (r • x).unop.val k = (triAMul x.unop r.unop).val k :=
      fun k => by rw [hmul, triA_mul_val]
    refine Prod.ext (NAt.ext fun i => ?_) (Prod.ext (NAt.ext fun i => ?_) (NAt.ext fun i => ?_))
    · fin_cases i; exact (hval 0).trans (rfl)
    · fin_cases i
      · exact hval 1
      · exact hval 3
    · fin_cases i
      · exact hval 2
      · exact hval 4
      · exact hval 5
  left_inv x := MulOpposite.unop_injective (TriA.ext fun i => by fin_cases i <;> rfl)
  right_inv z := Prod.ext (NAt.ext fun i => by fin_cases i; rfl)
    (Prod.ext (NAt.ext fun i => by fin_cases i <;> rfl)
      (NAt.ext fun i => by fin_cases i <;> rfl))

private lemma n_proj_fin (K : Type) [Field K] :
    (Module.Projective (TriA K)ᵐᵒᵖ (N0 K) ∧ Module.Finite (TriA K)ᵐᵒᵖ (N0 K)) ∧
      (Module.Projective (TriA K)ᵐᵒᵖ (N1 K) ∧ Module.Finite (TriA K)ᵐᵒᵖ (N1 K)) ∧
      (Module.Projective (TriA K)ᵐᵒᵖ (N2 K) ∧ Module.Finite (TriA K)ᵐᵒᵖ (N2 K)) := by
  let e := triAOpDecomp K
  have h := proj_of_equiv e (inferInstance : Module.Projective (TriA K)ᵐᵒᵖ (TriA K)ᵐᵒᵖ)
  have h12 : Module.Projective (TriA K)ᵐᵒᵖ (N1 K × N2 K) :=
    Module.Projective.of_split (LinearMap.inr (TriA K)ᵐᵒᵖ (N0 K) (N1 K × N2 K))
      (LinearMap.snd (TriA K)ᵐᵒᵖ (N0 K) (N1 K × N2 K)) (LinearMap.ext fun _ => rfl)
  have h2 : Module.Projective (TriA K)ᵐᵒᵖ (N2 K) :=
    Module.Projective.of_split (LinearMap.inr (TriA K)ᵐᵒᵖ (N1 K) (N2 K))
      (LinearMap.snd (TriA K)ᵐᵒᵖ (N1 K) (N2 K)) (LinearMap.ext fun _ => rfl)
  have hf0 : Module.Finite (TriA K)ᵐᵒᵖ (N0 K) :=
    Module.Finite.of_surjective
      ((LinearMap.fst (TriA K)ᵐᵒᵖ (N0 K) (N1 K × N2 K)).comp e.toLinearMap)
      (Prod.fst_surjective.comp e.surjective)
  have hf12 : Module.Finite (TriA K)ᵐᵒᵖ (N1 K × N2 K) :=
    Module.Finite.of_surjective
      ((LinearMap.snd (TriA K)ᵐᵒᵖ (N0 K) (N1 K × N2 K)).comp e.toLinearMap)
      (Prod.snd_surjective.comp e.surjective)
  have hf1 : Module.Finite (TriA K)ᵐᵒᵖ (N1 K) := by
    have := hf12
    exact Module.Finite.of_surjective (LinearMap.fst (TriA K)ᵐᵒᵖ (N1 K) (N2 K)) Prod.fst_surjective
  have hf2 : Module.Finite (TriA K)ᵐᵒᵖ (N2 K) := by
    have := hf12
    exact Module.Finite.of_surjective (LinearMap.snd (TriA K)ᵐᵒᵖ (N1 K) (N2 K)) Prod.snd_surjective
  exact ⟨⟨proj_of_prod_left h, hf0⟩, ⟨proj_of_prod_left h12, hf1⟩, ⟨h2, hf2⟩⟩

/-- Radical-square-zero left projective cover infrastructure over `TriA K`. -/
private def isRadA {K : Type} [Field K] (r : TriA K) : Prop :=
  r.val 0 = 0 ∧ r.val 1 = 0 ∧ r.val 2 = 0

private lemma isRadA_mul_left {K : Type} [Field K] {r : TriA K} (hr : isRadA r) (s : TriA K) :
    isRadA (s * r) :=
  ⟨by simp [triA_mul_val, triAMul, hr.1], by simp [triA_mul_val, triAMul, hr.2.1],
    by simp [triA_mul_val, triAMul, hr.2.2]⟩

private lemma isRadA_mul_right {K : Type} [Field K] {r : TriA K} (hr : isRadA r) (s : TriA K) :
    isRadA (r * s) :=
  ⟨by simp [triA_mul_val, triAMul, hr.1], by simp [triA_mul_val, triAMul, hr.2.1],
    by simp [triA_mul_val, triAMul, hr.2.2]⟩

private lemma isRadA_mul_zero {K : Type} [Field K] {r s : TriA K}
    (hr : isRadA r) (hs : isRadA s) : r * s = 0 :=
  TriA.ext fun i => by
    fin_cases i <;>
      simp [triA_mul_val, triA_zero_val, triAMul, hr.1, hr.2.1, hr.2.2, hs.1, hs.2.1, hs.2.2]

private def radSubL {K : Type} [Field K] (Z : Type) [AddCommGroup Z] [Module (TriA K) Z] :
    Submodule (TriA K) Z :=
  Submodule.span (TriA K) {x : Z | ∃ (r : TriA K) (z : Z), isRadA r ∧ r • z = x}

private lemma rad_smul_radSubL {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K) Z]
    {u : Z} (hu : u ∈ radSubL (K := K) Z) {r : TriA K} (hr : isRadA r) : r • u = 0 := by
  have hall : ∀ q : TriA K, isRadA q → q • u = 0 :=
    Submodule.span_induction
      (p := fun x _ => ∀ q : TriA K, isRadA q → q • x = 0)
      (mem := fun _ h q hq => by
        rcases h with ⟨s, z, hs, rfl⟩
        rw [← mul_smul, isRadA_mul_zero hq hs, zero_smul])
      (zero := fun q _ => smul_zero q)
      (add := fun _ _ _ _ hx hy q hq => by rw [smul_add, hx q hq, hy q hq, add_zero])
      (smul := fun a _ _ hx q hq => by rw [← mul_smul]; exact hx (q * a) (isRadA_mul_right hq a))
      hu
  exact hall r hr

private lemma isSuperfluous_radSubL (K Z : Type) [Field K] [AddCommGroup Z]
    [Module (TriA K) Z] : IsSuperfluousSubmodule (radSubL (K := K) Z) := fun T hT => by
  have hle : radSubL (K := K) Z ≤ T := Submodule.span_le.mpr fun _ ⟨r, z, hr, hrz⟩ => by
    have hz : z ∈ radSubL (K := K) Z ⊔ T := by rw [hT]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, t, ht, hut⟩
    rw [← hrz, ← hut, smul_add, rad_smul_radSubL hu hr, zero_add]
    exact T.smul_mem r ht
  rwa [sup_eq_right.mpr hle] at hT

private lemma mem_radSubL {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K) Z]
    {r : TriA K} (hr : isRadA r) (z : Z) : r • z ∈ radSubL (K := K) Z :=
  Submodule.subset_span ⟨r, z, hr, rfl⟩

private lemma map_radSubL {K U V : Type} [Field K] [AddCommGroup U] [Module (TriA K) U]
    [AddCommGroup V] [Module (TriA K) V] (l : U →ₗ[TriA K] V) {u : U}
    (hu : u ∈ radSubL (K := K) U) : l u ∈ radSubL (K := K) V :=
  Submodule.span_induction (p := fun x _ => l x ∈ radSubL (K := K) V)
    (mem := fun _ h => by rcases h with ⟨r, w, hr, rfl⟩; rw [l.map_smul]; exact mem_radSubL hr _)
    (zero := by rw [map_zero]; exact Submodule.zero_mem _)
    (add := fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (smul := fun a _ _ hb => by rw [map_smul]; exact Submodule.smul_mem _ a hb) hu

private def radSubR {K : Type} [Field K] (Z : Type) [AddCommGroup Z] [Module (TriA K)ᵐᵒᵖ Z] :
    Submodule (TriA K)ᵐᵒᵖ Z :=
  Submodule.span (TriA K)ᵐᵒᵖ
    {x : Z | ∃ (r : TriA K) (z : Z), isRadA r ∧ MulOpposite.op r • z = x}

private lemma rad_smul_radSubR {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K)ᵐᵒᵖ Z]
    {u : Z} (hu : u ∈ radSubR (K := K) Z) {r : TriA K} (hr : isRadA r) :
    MulOpposite.op r • u = 0 := by
  have hall : ∀ q : TriA K, isRadA q → MulOpposite.op q • u = 0 :=
    Submodule.span_induction
      (p := fun x _ => ∀ q : TriA K, isRadA q → MulOpposite.op q • x = 0)
      (mem := fun _ h q hq => by
        rcases h with ⟨s, z, hs, rfl⟩
        rw [← mul_smul, show MulOpposite.op q * MulOpposite.op s = 0 from
          congrArg MulOpposite.op (isRadA_mul_zero hs hq), zero_smul])
      (zero := fun _ _ => smul_zero _)
      (add := fun _ _ _ _ hx hy q hq => by rw [smul_add, hx q hq, hy q hq, add_zero])
      (smul := fun a _ _ hx q hq => by
        rw [← mul_smul]; exact hx (a.unop * q) (isRadA_mul_left hq a.unop)) hu
  exact hall r hr

private lemma isSuperfluous_radSubR (K Z : Type) [Field K] [AddCommGroup Z]
    [Module (TriA K)ᵐᵒᵖ Z] : IsSuperfluousSubmodule (radSubR (K := K) Z) := fun T hT => by
  have hle : radSubR (K := K) Z ≤ T := Submodule.span_le.mpr fun _ ⟨r, z, hr, hrz⟩ => by
    have hz : z ∈ radSubR (K := K) Z ⊔ T := by rw [hT]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, t, ht, hut⟩
    rw [← hrz, ← hut, smul_add, rad_smul_radSubR hu hr, zero_add]
    exact T.smul_mem _ ht
  rwa [sup_eq_right.mpr hle] at hT

private lemma mem_radSubR {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K)ᵐᵒᵖ Z]
    {r : TriA K} (hr : isRadA r) (z : Z) : MulOpposite.op r • z ∈ radSubR (K := K) Z :=
  Submodule.subset_span ⟨r, z, hr, rfl⟩

private lemma map_radSubR {K U V : Type} [Field K] [AddCommGroup U] [Module (TriA K)ᵐᵒᵖ U]
    [AddCommGroup V] [Module (TriA K)ᵐᵒᵖ V] (l : U →ₗ[(TriA K)ᵐᵒᵖ] V) {u : U}
    (hu : u ∈ radSubR (K := K) U) : l u ∈ radSubR (K := K) V :=
  Submodule.span_induction (p := fun x _ => l x ∈ radSubR (K := K) V)
    (mem := fun _ h => by rcases h with ⟨r, w, hr, rfl⟩; rw [l.map_smul]; exact mem_radSubR hr _)
    (zero := by rw [map_zero]; exact Submodule.zero_mem _)
    (add := fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (smul := fun a _ _ hb => by rw [map_smul]; exact Submodule.smul_mem _ a hb) hu

private def triAVert {K : Type} [Field K] : Fin 3 → TriA K
  | 0 => triAE 0
  | 1 => triAE 1
  | 2 => triAE 2

private lemma triAE_idem_orth {K : Type} [Field K] (j l : Fin 3) :
    triAVert (K := K) j * triAVert l = if j = l then triAVert j else 0 := by
  fin_cases j <;> fin_cases l <;>
    exact TriA.ext fun i => by
      fin_cases i <;> simp [triAVert, triAE, triA_mul_val, triA_zero_val, triAMul]

private lemma triAE_sum_one {K : Type} [Field K] :
    triAVert (K := K) 0 + triAVert 1 + triAVert 2 = 1 :=
  TriA.ext fun i => by fin_cases i <;> simp [triAVert, triAE, triA_add_val, triA_one_val, triAOne]

private def mHead {K : Type} : ∀ j : Fin 3, MAt K ⟨j.1, by omega⟩ → K
  | 0, x => x.v 0
  | 1, x => x.v 0
  | 2, x => x.v 0

private def nHead {K : Type} : ∀ j : Fin 3, NAt K j → K
  | 0, y => y.v 0
  | 1, y => y.v 0
  | 2, y => y.v 0

private def mFromGen {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K) Z] :
    ∀ (j : Fin 3) (z : Z), triAVert (K := K) j • z = z → (MAt K ⟨j.1, by omega⟩ →ₗ[TriA K] Z)
  | 0, z, hz =>
      { toFun := fun x => (⟨![x.v 0, 0, 0, x.v 1, 0, x.v 2]⟩ : TriA K) • z
        map_add' := fun x y => by
          rw [← add_smul]; refine congrArg (· • z) (TriA.ext fun i => ?_)
          fin_cases i <;> simp [triA_add_val, lmod_add_v]
        map_smul' := fun r x => by
          dsimp only [RingHom.id_apply]
          rw [← hz, ← mul_smul, ← mul_smul, ← mul_smul]
          refine congrArg (· • z) (TriA.ext fun i => ?_)
          fin_cases i <;> simp [triAVert, triAE, mat_smul_v, lmodAct, triA_mul_val, triAMul] }
  | 1, z, hz =>
      { toFun := fun x => (⟨![0, x.v 0, 0, 0, x.v 1, 0]⟩ : TriA K) • z
        map_add' := fun x y => by
          rw [← add_smul]; refine congrArg (· • z) (TriA.ext fun i => ?_)
          fin_cases i <;> simp [triA_add_val, lmod_add_v]
        map_smul' := fun r x => by
          dsimp only [RingHom.id_apply]
          rw [← hz, ← mul_smul, ← mul_smul, ← mul_smul]
          refine congrArg (· • z) (TriA.ext fun i => ?_)
          fin_cases i <;> simp [triAVert, triAE, mat_smul_v, lmodAct, triA_mul_val, triAMul] }
  | 2, z, hz =>
      { toFun := fun x => (⟨![0, 0, x.v 0, 0, 0, 0]⟩ : TriA K) • z
        map_add' := fun x y => by
          rw [← add_smul]; refine congrArg (· • z) (TriA.ext fun i => ?_)
          fin_cases i <;> simp [triA_add_val, lmod_add_v]
        map_smul' := fun r x => by
          dsimp only [RingHom.id_apply]
          rw [← hz, ← mul_smul, ← mul_smul, ← mul_smul]
          refine congrArg (· • z) (TriA.ext fun i => ?_)
          fin_cases i <;> simp [triAVert, triAE, mat_smul_v, lmodAct, triA_mul_val, triAMul] }

private lemma m_mem_radSubL {K : Type} [Field K] (j : Fin 3)
    (x : MAt K ⟨j.1, by omega⟩) (hx : mHead j x = 0) : x ∈ radSubL (K := K) _ := by
  match j, x, hx with
  | 0, x, hx =>
    change x.v 0 = 0 at hx
    have h : x = (⟨![0, 0, 0, x.v 1, 0, x.v 2]⟩ : TriA K) • (⟨![1, 0, 0]⟩ : M0 K) :=
      LMod.ext (fin3 (by simp [hx, mat_smul_v, lmodAct]) (by simp [mat_smul_v, lmodAct])
        (by simp [mat_smul_v, lmodAct]))
    rw [h]; exact mem_radSubL ⟨rfl, rfl, rfl⟩ _
  | 1, x, hx =>
    change x.v 0 = 0 at hx
    have h : x = (⟨![0, 0, 0, 0, x.v 1, 0]⟩ : TriA K) • (⟨![1, 0]⟩ : M1 K) :=
      LMod.ext fun i => by fin_cases i <;> simp [hx, mat_smul_v, lmodAct]
    rw [h]; exact mem_radSubL ⟨rfl, rfl, rfl⟩ _
  | 2, x, hx =>
    have h : x = 0 := LMod.ext fun i => by fin_cases i; exact hx
    rw [h]; exact Submodule.zero_mem _

private lemma mFromGen_mod_rad {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K) Z]
    (j : Fin 3) (z : Z) (hz : triAVert (K := K) j • z = z)
    (x : MAt K ⟨j.1, by omega⟩) :
    Submodule.mkQ (radSubL (K := K) Z) (mFromGen j z hz x) =
      algebraMap K (TriA K) (mHead j x) • Submodule.mkQ (radSubL (K := K) Z) z := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  fin_cases j
  · change mFromGen 0 z hz x - algebraMap K (TriA K) (x.v 0) • z ∈ _
    have h : mFromGen 0 z hz x - algebraMap K (TriA K) (x.v 0) • z =
        (⟨![0, 0, 0, x.v 1, 0, x.v 2]⟩ : TriA K) • z := by
      change (⟨![x.v 0, 0, 0, x.v 1, 0, x.v 2]⟩ : TriA K) • z - _ = _
      rw [← hz, ← mul_smul, ← mul_smul, ← sub_smul, ← mul_smul]
      refine congrArg (· • z) (TriA.ext fun i => ?_)
      fin_cases i <;>
        simp [triAVert, triAE, triA_mul_val, triA_algMap_val, triAOne, triAMul,
          show ∀ a b : TriA K, ∀ k, (a - b).val k = a.val k - b.val k from fun _ _ _ => rfl]
    rw [h]; exact mem_radSubL ⟨rfl, rfl, rfl⟩ z
  · change mFromGen 1 z hz x - algebraMap K (TriA K) (x.v 0) • z ∈ _
    have h : mFromGen 1 z hz x - algebraMap K (TriA K) (x.v 0) • z =
        (⟨![0, 0, 0, 0, x.v 1, 0]⟩ : TriA K) • z := by
      change (⟨![0, x.v 0, 0, 0, x.v 1, 0]⟩ : TriA K) • z - _ = _
      rw [← hz, ← mul_smul, ← mul_smul, ← sub_smul, ← mul_smul]
      refine congrArg (· • z) (TriA.ext fun i => ?_)
      fin_cases i <;>
        simp [triAVert, triAE, triA_mul_val, triA_algMap_val, triAOne, triAMul,
          show ∀ a b : TriA K, ∀ k, (a - b).val k = a.val k - b.val k from fun _ _ _ => rfl]
    rw [h]; exact mem_radSubL ⟨rfl, rfl, rfl⟩ z
  · change mFromGen 2 z hz x - algebraMap K (TriA K) (x.v 0) • z ∈ _
    have h : mFromGen 2 z hz x - algebraMap K (TriA K) (x.v 0) • z = 0 := by
      have h0 : (⟨![0, 0, x.v 0, 0, 0, 0]⟩ : TriA K) * triAVert 2 -
          algebraMap K (TriA K) (x.v 0) * triAVert 2 = 0 := TriA.ext fun i => by
        fin_cases i <;>
          simp [triAVert, triAE, triA_mul_val, triA_algMap_val, triAOne, triAMul, triA_zero_val,
            show ∀ a b : TriA K, ∀ k, (a - b).val k = a.val k - b.val k from fun _ _ _ => rfl]
      change (⟨![0, 0, x.v 0, 0, 0, 0]⟩ : TriA K) • z -
        algebraMap K (TriA K) (x.v 0) • z = 0
      have hz2 : triAVert 2 • z = z := hz
      rw [← hz2, ← mul_smul, ← mul_smul, ← sub_smul, h0, zero_smul]
    rw [h]; exact Submodule.zero_mem _

private lemma exists_kbasis_idemp_L {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K) Z]
    (hZ : Module.Finite (TriA K) Z) (j : Fin 3) :
    ∃ (d : ℕ) (zs : Fin d → Z),
      (∀ i, triAVert (K := K) j • zs i = zs i) ∧
      (∀ w : Z ⧸ radSubL (K := K) Z, ∃ c : Fin d → K,
        triAVert (K := K) j • w =
          ∑ i : Fin d, algebraMap K (TriA K) (c i) •
            Submodule.mkQ (radSubL (K := K) Z) (zs i)) ∧
      (∀ c : Fin d → K,
        ∑ i : Fin d, algebraMap K (TriA K) (c i) •
            Submodule.mkQ (radSubL (K := K) Z) (zs i) = 0 →
          ∀ i, c i = 0) := by
  let Q := Z ⧸ radSubL (K := K) Z
  have hQf : Module.Finite (TriA K) Q :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hQk : Module.Finite K (KView K (TriA K) Q) := kview_finite K (TriA K) Q hQf
  let ej : TriA K := triAVert j
  have hej : ej * ej = ej := by simpa [ej] using triAE_idem_orth (K := K) j j
  let sub : Submodule K (KView K (TriA K) Q) :=
    { carrier := {q | ej • q.val = q.val}
      zero_mem' := by change ej • (0 : Q) = 0; exact smul_zero ej
      add_mem' := fun {a b} ha hb => by
        change ej • (a.val + b.val) = a.val + b.val; rw [smul_add, ha, hb]
      smul_mem' := fun r {a} ha => by
        change ej • (algebraMap K (TriA K) r • a.val) = algebraMap K (TriA K) r • a.val
        rw [smul_smul, ← Algebra.commutes, ← smul_smul, ha] }
  have hsubF : Module.Finite K sub := by have := hQk; exact inferInstance
  obtain ⟨d, eS⟩ := exists_fin_k_equiv K sub hsubF
  let b (i : Fin d) : sub := eS.symm (Pi.single i 1)
  have hlift : ∀ i : Fin d, ∃ z : Z, ej • z = z ∧ Submodule.mkQ (radSubL (K := K) Z) z =
    (b i).1.val :=
    fun i => by
      obtain ⟨z₀, hz₀⟩ := Submodule.mkQ_surjective (radSubL (K := K) Z) (b i).1.val
      exact ⟨ej • z₀, by rw [← mul_smul, hej], by rw [map_smul, hz₀, (b i).2]⟩
  choose zs hzs₁ hzs₂ using hlift
  have hsumV : ∀ (s : Finset (Fin d)) (g : Fin d → KView K (TriA K) Q),
      (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := fun s g => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]; exact congrArg ((g a).val + ·) ih
  refine ⟨d, zs, hzs₁, fun w => ?_, fun c hc i => ?_⟩
  · let sw : sub := ⟨⟨ej • w⟩, by change ej • (ej • w) = ej • w; rw [← mul_smul, hej]⟩
    refine ⟨eS sw, ?_⟩
    have hd : sw = ∑ l : Fin d, eS sw l • b l :=
      eS.injective (funext fun l => by simp [b, Pi.single_apply])
    have h1 : sw.1 = ∑ l : Fin d, eS sw l • (b l).1 := by simpa using congrArg Subtype.val hd
    exact ((congrArg KView.val h1).trans (hsumV Finset.univ _)).trans
      (Finset.sum_congr rfl fun l _ => by
        change algebraMap K (TriA K) (eS sw l) • (b l).1.val = _; rw [hzs₂ l])
  · have hsum0 : (∑ l : Fin d, c l • (b l).1 : KView K (TriA K) Q).val = 0 := by
      rw [hsumV]
      refine (Finset.sum_congr rfl fun l _ => ?_).trans hc
      change algebraMap K (TriA K) (c l) • (b l).1.val = _; rw [hzs₂ l]
    have hkv : (∑ l : Fin d, c l • b l : sub) = 0 := Subtype.ext (by
      have hs : (∑ l : Fin d, c l • b l : sub).1 = ∑ l : Fin d, c l • (b l).1 := by simp
      rw [← hs] at hsum0
      cases h : (∑ l : Fin d, c l • b l : sub).1
      rw [h] at hsum0; subst hsum0; rfl)
    have h3 := congrFun (congrArg eS hkv) i
    simpa [b, Pi.single_apply] using h3

private lemma exists_projCover_left {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K) Z]
    (hZ : Module.Finite (TriA K) Z) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module (TriA K) P) (p : P →ₗ[TriA K] Z),
      IsProjectiveCover p := by
  obtain ⟨d₀, z₀, hz₀, hsp₀, hli₀⟩ := exists_kbasis_idemp_L (K := K) hZ 0
  obtain ⟨d₁, z₁, hz₁, hsp₁, hli₁⟩ := exists_kbasis_idemp_L (K := K) hZ 1
  obtain ⟨d₂, z₂, hz₂, hsp₂, hli₂⟩ := exists_kbasis_idemp_L (K := K) hZ 2
  obtain ⟨hP₀, hP₁, hP₂⟩ := m_proj K
  let P := (Fin d₀ → M0 K) × (Fin d₁ → M1 K) × (Fin d₂ → M2 K)
  have hPf : Module.Finite (TriA K) P :=
    fin_prod (fin_pi (m_finA K 0) d₀) (fin_prod (fin_pi (m_finA K 1) d₁) (fin_pi (m_finA K 2) d₂))
  have hPp : Module.Projective (TriA K) P :=
    proj_prod (proj_pi hP₀ d₀) (proj_prod (proj_pi hP₁ d₁) (proj_pi hP₂ d₂))
  let p : P →ₗ[TriA K] Z :=
    { toFun := fun x =>
        (∑ i : Fin d₀, mFromGen 0 (z₀ i) (hz₀ i) (x.1 i)) +
          (∑ i : Fin d₁, mFromGen 1 (z₁ i) (hz₁ i) (x.2.1 i)) +
          (∑ i : Fin d₂, mFromGen 2 (z₂ i) (hz₂ i) (x.2.2 i))
      map_add' := fun x y => by
        have h0 : ∑ i, mFromGen 0 (z₀ i) (hz₀ i) (x.1 i + y.1 i) =
            (∑ i, mFromGen 0 (z₀ i) (hz₀ i) (x.1 i)) + ∑ i, mFromGen 0 (z₀ i) (hz₀ i) (y.1 i) := by
          simp only [map_add, Finset.sum_add_distrib]
        have h1 : ∑ i, mFromGen 1 (z₁ i) (hz₁ i) (x.2.1 i + y.2.1 i) =
            (∑ i, mFromGen 1 (z₁ i) (hz₁ i) (x.2.1 i)) + ∑ i, mFromGen 1 (z₁ i) (hz₁ i)
              (y.2.1 i) := by
          simp only [map_add, Finset.sum_add_distrib]
        have h2 : ∑ i, mFromGen 2 (z₂ i) (hz₂ i) (x.2.2 i + y.2.2 i) =
            (∑ i, mFromGen 2 (z₂ i) (hz₂ i) (x.2.2 i)) + ∑ i, mFromGen 2 (z₂ i) (hz₂ i)
              (y.2.2 i) := by
          simp only [map_add, Finset.sum_add_distrib]
        change (∑ i, mFromGen 0 (z₀ i) (hz₀ i) (x.1 i + y.1 i)) +
          (∑ i, mFromGen 1 (z₁ i) (hz₁ i) (x.2.1 i + y.2.1 i)) +
          (∑ i, mFromGen 2 (z₂ i) (hz₂ i) (x.2.2 i + y.2.2 i)) = _
        rw [h0, h1, h2]; abel
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply]
        change (∑ i, mFromGen 0 (z₀ i) (hz₀ i) (r • x.1 i)) +
          (∑ i, mFromGen 1 (z₁ i) (hz₁ i) (r • x.2.1 i)) +
          (∑ i, mFromGen 2 (z₂ i) (hz₂ i) (r • x.2.2 i)) = _
        simp only [map_smul, Finset.smul_sum, smul_add] }
  let mk := Submodule.mkQ (radSubL (K := K) Z)
  have hpmod : ∀ x : P, mk (p x) =
      (∑ i : Fin d₀, algebraMap K (TriA K) ((x.1 i).v 0) • mk (z₀ i)) +
        (∑ i : Fin d₁, algebraMap K (TriA K) ((x.2.1 i).v 0) • mk (z₁ i)) +
        (∑ i : Fin d₂, algebraMap K (TriA K) ((x.2.2 i).v 0) • mk (z₂ i)) := fun x => by
    simp only [p, mk, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, mFromGen_mod_rad]; rfl
  have hps : Function.Surjective p := by
    refine LinearMap.range_eq_top.mp
      (isSuperfluous_radSubL K Z (LinearMap.range p) (eq_top_iff.mpr fun z _ => ?_))
    obtain ⟨c₀, hc₀⟩ := hsp₀ (mk z)
    obtain ⟨c₁, hc₁⟩ := hsp₁ (mk z)
    obtain ⟨c₂, hc₂⟩ := hsp₂ (mk z)
    let x : P := (fun i => ⟨![c₀ i, 0, 0]⟩, fun i => ⟨![c₁ i, 0]⟩, fun i => ⟨![c₂ i]⟩)
    refine Submodule.mem_sup.mpr ⟨z - p x, ?_, p x, ⟨x, rfl⟩, sub_add_cancel z (p x)⟩
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
    change mk z = mk (p x)
    rw [hpmod x]
    have h1 : mk z = triAVert (K := K) 0 • mk z +
        triAVert (K := K) 1 • mk z + triAVert (K := K) 2 • mk z := by
      rw [← add_smul, ← add_smul, triAE_sum_one, one_smul]
    conv_lhs => rw [h1, hc₀, hc₁, hc₂]
    rfl
  have hpk : LinearMap.ker p ≤ radSubL (K := K) P := fun x hx => by
    have h0 : mk (p x) = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]
    rw [hpmod x] at h0
    have hej_mk : ∀ (j l : Fin 3) (z : Z), triAVert (K := K) l • z = z →
        triAVert (K := K) j • mk z = if j = l then mk z else 0 := fun j l z hz => by
      rw [← map_smul, ← hz, ← mul_smul, triAE_idem_orth]
      split_ifs with hjl
      · subst hjl; rw [hz]
      · rw [zero_smul, map_zero]
    have hc₀ : ∀ i, (x.1 i).v 0 = 0 := hli₀ _ (by
      have h := congrArg (triAVert (K := K) 0 • ·) h0
      simp only [smul_add, Finset.smul_sum, smul_zero] at h
      have hcm : ∀ (c : K) (w : Z ⧸ radSubL (K := K) Z), triAVert (K := K) 0 • (algebraMap K
        (TriA K) c • w) = algebraMap K (TriA K) c • (triAVert 0 • w) :=
        fun c w => by rw [smul_smul, ← Algebra.commutes, ← smul_smul]
      simp_rw [hcm] at h
      have hs0 : ∀ i, triAVert (K := K) 0 • mk (z₀ i) = mk (z₀ i) :=
        fun i => by simpa using hej_mk 0 0 (z₀ i) (hz₀ i)
      have hs1 : ∀ i, triAVert (K := K) 0 • mk (z₁ i) = 0 :=
        fun i => by simpa using hej_mk 0 1 (z₁ i) (hz₁ i)
      have hs2 : ∀ i, triAVert (K := K) 0 • mk (z₂ i) = 0 :=
        fun i => by simpa using hej_mk 0 2 (z₂ i) (hz₂ i)
      simp [hs0, hs1, hs2] at h; exact h)
    have hc₁ : ∀ i, (x.2.1 i).v 0 = 0 := hli₁ _ (by
      have h := congrArg (triAVert (K := K) 1 • ·) h0
      simp only [smul_add, Finset.smul_sum, smul_zero] at h
      have hcm : ∀ (c : K) (w : Z ⧸ radSubL (K := K) Z), triAVert (K := K) 1 • (algebraMap K
        (TriA K) c • w) = algebraMap K (TriA K) c • (triAVert 1 • w) :=
        fun c w => by rw [smul_smul, ← Algebra.commutes, ← smul_smul]
      simp_rw [hcm] at h
      have hs0 : ∀ i, triAVert (K := K) 1 • mk (z₀ i) = 0 :=
        fun i => by simpa using hej_mk 1 0 (z₀ i) (hz₀ i)
      have hs1 : ∀ i, triAVert (K := K) 1 • mk (z₁ i) = mk (z₁ i) :=
        fun i => by simpa using hej_mk 1 1 (z₁ i) (hz₁ i)
      have hs2 : ∀ i, triAVert (K := K) 1 • mk (z₂ i) = 0 :=
        fun i => by simpa using hej_mk 1 2 (z₂ i) (hz₂ i)
      simp [hs0, hs1, hs2] at h; exact h)
    have hc₂ : ∀ i, (x.2.2 i).v 0 = 0 := hli₂ _ (by
      have h := congrArg (triAVert (K := K) 2 • ·) h0
      simp only [smul_add, Finset.smul_sum, smul_zero] at h
      have hcm : ∀ (c : K) (w : Z ⧸ radSubL (K := K) Z), triAVert (K := K) 2 • (algebraMap K
        (TriA K) c • w) = algebraMap K (TriA K) c • (triAVert 2 • w) :=
        fun c w => by rw [smul_smul, ← Algebra.commutes, ← smul_smul]
      simp_rw [hcm] at h
      have hs0 : ∀ i, triAVert (K := K) 2 • mk (z₀ i) = 0 :=
        fun i => by simpa using hej_mk 2 0 (z₀ i) (hz₀ i)
      have hs1 : ∀ i, triAVert (K := K) 2 • mk (z₁ i) = 0 :=
        fun i => by simpa using hej_mk 2 1 (z₁ i) (hz₁ i)
      have hs2 : ∀ i, triAVert (K := K) 2 • mk (z₂ i) = mk (z₂ i) :=
        fun i => by simpa using hej_mk 2 2 (z₂ i) (hz₂ i)
      simp [hs0, hs1, hs2] at h; exact h)

    classical
    have hx_eq : x =
        (∑ i : Fin d₀, (Pi.single i (x.1 i), (0 : Fin d₁ → M1 K), (0 : Fin d₂ → M2 K))) +
        (∑ i : Fin d₁, ((0 : Fin d₀ → M0 K), Pi.single i (x.2.1 i), (0 : Fin d₂ → M2 K))) +
        (∑ i : Fin d₂, ((0 : Fin d₀ → M0 K), (0 : Fin d₁ → M1 K), Pi.single i (x.2.2 i))) := by
      refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (funext fun t => ?_)) <;>
        simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun i _ => map_radSubL (V := P)
        ((LinearMap.inl (TriA K) _ _).comp (LinearMap.single (TriA K) (fun _ => M0 K) i))
        (m_mem_radSubL 0 (x.1 i) (hc₀ i))
    · exact Submodule.sum_mem _ fun i _ => map_radSubL (V := P)
        ((LinearMap.inr (TriA K) _ _).comp ((LinearMap.inl (TriA K) _ _).comp
          (LinearMap.single (TriA K) (fun _ => M1 K) i)))
        (m_mem_radSubL 1 (x.2.1 i) (hc₁ i))
    · exact Submodule.sum_mem _ fun i _ => map_radSubL (V := P)
        ((LinearMap.inr (TriA K) _ _).comp ((LinearMap.inr (TriA K) _ _).comp
          (LinearMap.single (TriA K) (fun _ => M2 K) i)))
        (m_mem_radSubL 2 (x.2.2 i) (hc₂ i))
  exact ⟨P, inferInstance, inferInstance, p, hPf, hPp, hps,
    isSuperfluous_mono hpk (isSuperfluous_radSubL K P)⟩

private lemma finite_sub_of_finK {K A P : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [AddCommGroup P] [Module A P]
    (hP : Module.Finite A P) (S : Submodule A P) : Module.Finite A S := by
  have hPk := kview_finite K A P hP
  let subK : Submodule K (KView K A P) :=
    { carrier := {x | x.val ∈ S}
      zero_mem' := S.zero_mem
      add_mem' := fun {_ _} ha hb => S.add_mem ha hb
      smul_mem' := fun r {_} ha => S.smul_mem (algebraMap K A r) ha }
  have hsubK : Module.Finite K subK := by have := hPk; exact inferInstance
  have := hsubK
  let eqv : subK ≃ₗ[K] KView K A S :=
    { toFun := fun x => ⟨⟨x.1.val, x.2⟩⟩
      invFun := fun y => ⟨⟨y.val.1⟩, y.val.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact finite_A_of_kview K A S (Module.Finite.equiv eqv)

private lemma exists_minProjPres_left {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K) Z]
    (hZ : Module.Finite (TriA K) Z) :
    ∃ (P₁ P₀ : Type) (_ : AddCommGroup P₁) (_ : Module (TriA K) P₁)
      (_ : AddCommGroup P₀) (_ : Module (TriA K) P₀)
      (f : P₁ →ₗ[TriA K] P₀) (p : P₀ →ₗ[TriA K] Z),
      IsMinimalProjPresentation f p := by
  obtain ⟨P₀, _, _, p, hp⟩ := exists_projCover_left hZ
  have hkF : Module.Finite (TriA K) (LinearMap.ker p) := finite_sub_of_finK (K := K) hp.1 _
  obtain ⟨P₁, _, _, f₀, hf₀f, hf₀p, hf₀s, hf₀k⟩ := exists_projCover_left hkF
  let f : P₁ →ₗ[TriA K] P₀ := (LinearMap.ker p).subtype.comp f₀
  have hfr : LinearMap.range f = LinearMap.ker p := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact (f₀ y).2
    · intro hx; obtain ⟨y, hy⟩ := hf₀s ⟨x, hx⟩; exact ⟨y, congrArg Subtype.val hy⟩
  have hfk : LinearMap.ker f = LinearMap.ker f₀ := by ext y; simp [f]
  exact ⟨P₁, P₀, inferInstance, inferInstance, inferInstance, inferInstance, f, p,
    hp, hf₀f, hf₀p, hfr, hfk.symm ▸ hf₀k⟩

private def nFromGen {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K)ᵐᵒᵖ Z] :
    ∀ (j : Fin 3) (z : Z), MulOpposite.op (triAVert (K := K) j) • z = z →
      (NAt K j →ₗ[(TriA K)ᵐᵒᵖ] Z)
  | 0, z, hz =>
      { toFun := fun y => MulOpposite.op (⟨![y.v 0, 0, 0, 0, 0, 0]⟩ : TriA K) • z
        map_add' := fun x y => by
          rw [← add_smul]; refine congrArg (· • z) (congrArg MulOpposite.op (TriA.ext fun i => ?_))
          fin_cases i <;> simp [triA_add_val, nat_add_v]
        map_smul' := fun r y => by
          dsimp only [RingHom.id_apply]
          rw [← hz, ← mul_smul, ← mul_smul, ← mul_smul]
          have hrv : (r • y).v = rmodAct 0 r.unop y.v := rfl
          have heq : triAVert 0 * (⟨![(r • y).v 0, 0, 0, 0, 0, 0]⟩ : TriA K) =
              (triAVert 0 * ⟨![y.v 0, 0, 0, 0, 0, 0]⟩) * r.unop :=
            TriA.ext fun i => by
              fin_cases i <;> simp [hrv, triAVert, triAE, rmodAct, triA_mul_val, triAMul]
          exact congrArg (· • z) ((congrArg MulOpposite.op heq).trans
            (by simp [MulOpposite.op_mul, mul_assoc])) }
  | 1, z, hz =>
      { toFun := fun y => MulOpposite.op (⟨![0, y.v 0, 0, y.v 1, 0, 0]⟩ : TriA K) • z
        map_add' := fun x y => by
          rw [← add_smul]; refine congrArg (· • z) (congrArg MulOpposite.op (TriA.ext fun i => ?_))
          fin_cases i <;> simp [triA_add_val, nat_add_v]
        map_smul' := fun r y => by
          dsimp only [RingHom.id_apply]
          rw [← hz, ← mul_smul, ← mul_smul, ← mul_smul]
          have hrv : (r • y).v = rmodAct 1 r.unop y.v := rfl
          have heq : triAVert 1 * (⟨![0, (r • y).v 0, 0, (r • y).v 1, 0, 0]⟩ : TriA K) =
              (triAVert 1 * ⟨![0, y.v 0, 0, y.v 1, 0, 0]⟩) * r.unop :=
            TriA.ext fun i => by
              fin_cases i <;> simp [hrv, triAVert, triAE, rmodAct, triA_mul_val, triAMul]
          exact congrArg (· • z) ((congrArg MulOpposite.op heq).trans
            (by simp [MulOpposite.op_mul, mul_assoc])) }
  | 2, z, hz =>
      { toFun := fun y => MulOpposite.op (⟨![0, 0, y.v 0, 0, y.v 1, y.v 2]⟩ : TriA K) • z
        map_add' := fun x y => by
          rw [← add_smul]; refine congrArg (· • z) (congrArg MulOpposite.op (TriA.ext fun i => ?_))
          fin_cases i <;> simp [triA_add_val, nat_add_v]
        map_smul' := fun r y => by
          dsimp only [RingHom.id_apply]
          rw [← hz, ← mul_smul, ← mul_smul, ← mul_smul]
          have hrv : (r • y).v = rmodAct 2 r.unop y.v := rfl
          have heq :
              triAVert 2 * (⟨![0, 0, (r • y).v 0, 0, (r • y).v 1, (r • y).v 2]⟩ : TriA K) =
              (triAVert 2 * ⟨![0, 0, y.v 0, 0, y.v 1, y.v 2]⟩) * r.unop :=
            TriA.ext fun i => by
              fin_cases i <;> simp [hrv, triAVert, triAE, rmodAct, triA_mul_val, triAMul]
          exact congrArg (· • z) ((congrArg MulOpposite.op heq).trans
            (by simp [MulOpposite.op_mul, mul_assoc])) }

private lemma n_mem_radSubR {K : Type} [Field K] (j : Fin 3)
    (y : NAt K j) (hy : nHead j y = 0) : y ∈ radSubR (K := K) (NAt K j) := by
  fin_cases j
  · have h : y = 0 := NAt.ext fun i => by fin_cases i; exact hy
    rw [h]; exact Submodule.zero_mem _
  · change y.v 0 = 0 at hy
    have h : y = MulOpposite.op (⟨![0, 0, 0, y.v 1, 0, 0]⟩ : TriA K) • (⟨![1, 0]⟩ : N1 K) :=
      NAt.ext fun i => by fin_cases i <;> simp [hy, nat_smul_v, rmodAct]
    rw [h]; exact mem_radSubR ⟨rfl, rfl, rfl⟩ _
  · change y.v 0 = 0 at hy
    have h : y = MulOpposite.op (⟨![0, 0, 0, 0, y.v 1, y.v 2]⟩ : TriA K) •
        (⟨![1, 0, 0]⟩ : N2 K) :=
      NAt.ext (fin3 (by simp [hy, nat_smul_v, rmodAct]) (by simp [nat_smul_v, rmodAct])
        (by simp [nat_smul_v, rmodAct]))
    rw [h]; exact mem_radSubR ⟨rfl, rfl, rfl⟩ _

private lemma nFromGen_mod_rad {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K)ᵐᵒᵖ Z]
    (j : Fin 3) (z : Z) (hz : MulOpposite.op (triAVert (K := K) j) • z = z) (y : NAt K j) :
    Submodule.mkQ (radSubR (K := K) Z) (nFromGen j z hz y) =
      MulOpposite.op (algebraMap K (TriA K) (nHead j y)) •
        Submodule.mkQ (radSubR (K := K) Z) z := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  fin_cases j
  · change nFromGen 0 z hz y - MulOpposite.op (algebraMap K (TriA K) (y.v 0)) • z ∈ _
    have h : nFromGen 0 z hz y - MulOpposite.op (algebraMap K (TriA K) (y.v 0)) • z = 0 := by
      have h0 : MulOpposite.op (⟨![y.v 0, 0, 0, 0, 0, 0]⟩ : TriA K) *
            MulOpposite.op (triAVert 0) -
          MulOpposite.op (algebraMap K (TriA K) (y.v 0)) * MulOpposite.op (triAVert 0) = 0 :=
        MulOpposite.unop_injective (TriA.ext fun i => by
          fin_cases i <;>
            simp [triAVert, triAE, triA_mul_val, triA_algMap_val, triAOne, triAMul, triA_zero_val,
              show ∀ a b : TriA K, ∀ k, (a - b).val k = a.val k - b.val k from fun _ _ _ => rfl])
      change MulOpposite.op (⟨![y.v 0, 0, 0, 0, 0, 0]⟩ : TriA K) • z -
        MulOpposite.op (algebraMap K (TriA K) (y.v 0)) • z = 0
      have hz0 : MulOpposite.op (triAVert 0) • z = z := hz
      rw [← hz0, ← mul_smul, ← mul_smul, ← sub_smul, h0, zero_smul]
    rw [h]; exact Submodule.zero_mem _
  · change nFromGen 1 z hz y - MulOpposite.op (algebraMap K (TriA K) (y.v 0)) • z ∈ _
    have h : nFromGen 1 z hz y - MulOpposite.op (algebraMap K (TriA K) (y.v 0)) • z =
        MulOpposite.op (⟨![0, 0, 0, y.v 1, 0, 0]⟩ : TriA K) • z := by
      change MulOpposite.op (⟨![0, y.v 0, 0, y.v 1, 0, 0]⟩ : TriA K) • z - _ = _
      rw [← hz, ← mul_smul, ← mul_smul, ← sub_smul, ← mul_smul]
      refine congrArg (· • z) (MulOpposite.unop_injective (TriA.ext fun i => ?_))
      fin_cases i <;>
        simp [triAVert, triAE, triA_mul_val, triA_algMap_val, triAOne, triAMul,
          show ∀ a b : TriA K, ∀ k, (a - b).val k = a.val k - b.val k from fun _ _ _ => rfl]
    rw [h]; exact mem_radSubR ⟨rfl, rfl, rfl⟩ z
  · change nFromGen 2 z hz y - MulOpposite.op (algebraMap K (TriA K) (y.v 0)) • z ∈ _
    have h : nFromGen 2 z hz y - MulOpposite.op (algebraMap K (TriA K) (y.v 0)) • z =
        MulOpposite.op (⟨![0, 0, 0, 0, y.v 1, y.v 2]⟩ : TriA K) • z := by
      change MulOpposite.op (⟨![0, 0, y.v 0, 0, y.v 1, y.v 2]⟩ : TriA K) • z - _ = _
      rw [← hz, ← mul_smul, ← mul_smul, ← sub_smul, ← mul_smul]
      refine congrArg (· • z) (MulOpposite.unop_injective (TriA.ext fun i => ?_))
      fin_cases i <;>
        simp [triAVert, triAE, triA_mul_val, triA_algMap_val, triAOne, triAMul,
          show ∀ a b : TriA K, ∀ k, (a - b).val k = a.val k - b.val k from fun _ _ _ => rfl]
    rw [h]; exact mem_radSubR ⟨rfl, rfl, rfl⟩ z

private lemma exists_kbasis_idemp_R {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K)ᵐᵒᵖ Z]
    (hZ : Module.Finite (TriA K)ᵐᵒᵖ Z) (j : Fin 3) :
    ∃ (d : ℕ) (zs : Fin d → Z),
      (∀ i, MulOpposite.op (triAVert (K := K) j) • zs i = zs i) ∧
      (∀ w : Z ⧸ radSubR (K := K) Z, ∃ c : Fin d → K,
        MulOpposite.op (triAVert (K := K) j) • w =
          ∑ i : Fin d, MulOpposite.op (algebraMap K (TriA K) (c i)) •
            Submodule.mkQ (radSubR (K := K) Z) (zs i)) ∧
      (∀ c : Fin d → K,
        ∑ i : Fin d, MulOpposite.op (algebraMap K (TriA K) (c i)) •
            Submodule.mkQ (radSubR (K := K) Z) (zs i) = 0 →
          ∀ i, c i = 0) := by
  let Q := Z ⧸ radSubR (K := K) Z
  have hQf : Module.Finite (TriA K)ᵐᵒᵖ Q :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hQk : Module.Finite K (OpKView K (TriA K) Q) := opKView_finite K (TriA K) Q hQf
  let ej : (TriA K)ᵐᵒᵖ := MulOpposite.op (triAVert j)
  have hej : ej * ej = ej := by
    change MulOpposite.op (triAVert j * triAVert j) = MulOpposite.op (triAVert j)
    rw [triAE_idem_orth, if_pos rfl]
  let sub : Submodule K (OpKView K (TriA K) Q) :=
    { carrier := {q | ej • q.val = q.val}
      zero_mem' := by change ej • (0 : Q) = 0; exact smul_zero ej
      add_mem' := fun {a b} ha hb => by
        change ej • (a.val + b.val) = a.val + b.val; rw [smul_add, ha, hb]
      smul_mem' := fun r {a} ha => by
        change ej • (MulOpposite.op (algebraMap K (TriA K) r) • a.val) =
          MulOpposite.op (algebraMap K (TriA K) r) • a.val
        rw [smul_smul, ← MulOpposite.op_mul, Algebra.commutes, MulOpposite.op_mul, ← smul_smul,
          ha] }
  have hsubF : Module.Finite K sub := by have := hQk; exact inferInstance
  obtain ⟨d, eS⟩ := exists_fin_k_equiv K sub hsubF
  let b (i : Fin d) : sub := eS.symm (Pi.single i 1)
  have hlift : ∀ i : Fin d, ∃ z : Z, ej • z = z ∧
      Submodule.mkQ (radSubR (K := K) Z) z = (b i).1.val := fun i => by
    obtain ⟨z₀, hz₀⟩ := Submodule.mkQ_surjective (radSubR (K := K) Z) (b i).1.val
    exact ⟨ej • z₀, by rw [← mul_smul, hej], by rw [map_smul, hz₀, (b i).2]⟩
  choose zs hzs₁ hzs₂ using hlift
  have hsumV : ∀ (s : Finset (Fin d)) (g : Fin d → OpKView K (TriA K) Q),
      (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := fun s g => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]; exact congrArg ((g a).val + ·) ih
  refine ⟨d, zs, hzs₁, fun w => ?_, fun c hc i => ?_⟩
  · let sw : sub := ⟨⟨ej • w⟩, by change ej • (ej • w) = ej • w; rw [← mul_smul, hej]⟩
    refine ⟨eS sw, ?_⟩
    have hd : sw = ∑ l : Fin d, eS sw l • b l :=
      eS.injective (funext fun l => by simp [b, Pi.single_apply])
    have h1 : sw.1 = ∑ l : Fin d, eS sw l • (b l).1 := by
      simpa using congrArg Subtype.val hd
    have h2 := (congrArg OpKView.val h1).trans (hsumV Finset.univ _)
    exact h2.trans (Finset.sum_congr rfl fun l _ => by
      change MulOpposite.op (algebraMap K (TriA K) (eS sw l)) • (b l).1.val = _
      rw [hzs₂ l])
  · have hsum0 : (∑ l : Fin d, c l • (b l).1 : OpKView K (TriA K) Q).val = 0 := by
      rw [hsumV]
      refine (Finset.sum_congr rfl fun l _ => ?_).trans hc
      change MulOpposite.op (algebraMap K (TriA K) (c l)) • (b l).1.val = _
      rw [hzs₂ l]
    have hkv : (∑ l : Fin d, c l • b l : sub) = 0 := Subtype.ext (by
      have hs : (∑ l : Fin d, c l • b l : sub).1 = ∑ l : Fin d, c l • (b l).1 := by simp
      rw [← hs] at hsum0
      cases h : (∑ l : Fin d, c l • b l : sub).1
      rw [h] at hsum0; subst hsum0; rfl)
    have h3 := congrFun (congrArg eS hkv) i
    simpa [b, Pi.single_apply] using h3

private lemma exists_projCover_right {K Z : Type} [Field K] [AddCommGroup Z] [Module (TriA K)ᵐᵒᵖ Z]
    (hZ : Module.Finite (TriA K)ᵐᵒᵖ Z) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module (TriA K)ᵐᵒᵖ Q) (q : Q →ₗ[(TriA K)ᵐᵒᵖ] Z),
      IsProjectiveCover q := by
  obtain ⟨d₀, z₀, hz₀, hsp₀, hli₀⟩ := exists_kbasis_idemp_R (K := K) hZ 0
  obtain ⟨d₁, z₁, hz₁, hsp₁, hli₁⟩ := exists_kbasis_idemp_R (K := K) hZ 1
  obtain ⟨d₂, z₂, hz₂, hsp₂, hli₂⟩ := exists_kbasis_idemp_R (K := K) hZ 2
  obtain ⟨⟨hP₀, hF₀⟩, ⟨hP₁, hF₁⟩, ⟨hP₂, hF₂⟩⟩ := n_proj_fin K
  let Q := (Fin d₀ → N0 K) × (Fin d₁ → N1 K) × (Fin d₂ → N2 K)
  have hQf : Module.Finite (TriA K)ᵐᵒᵖ Q :=
    fin_prod (fin_pi hF₀ d₀) (fin_prod (fin_pi hF₁ d₁) (fin_pi hF₂ d₂))
  have hQp : Module.Projective (TriA K)ᵐᵒᵖ Q :=
    proj_prod (proj_pi hP₀ d₀) (proj_prod (proj_pi hP₁ d₁) (proj_pi hP₂ d₂))
  let q : Q →ₗ[(TriA K)ᵐᵒᵖ] Z :=
    { toFun := fun x =>
        (∑ i : Fin d₀, nFromGen 0 (z₀ i) (hz₀ i) (x.1 i)) +
          (∑ i : Fin d₁, nFromGen 1 (z₁ i) (hz₁ i) (x.2.1 i)) +
          (∑ i : Fin d₂, nFromGen 2 (z₂ i) (hz₂ i) (x.2.2 i))
      map_add' := fun x y => by
        have h0 : ∑ i, nFromGen 0 (z₀ i) (hz₀ i) (x.1 i + y.1 i) =
            (∑ i, nFromGen 0 (z₀ i) (hz₀ i) (x.1 i)) + ∑ i, nFromGen 0 (z₀ i) (hz₀ i) (y.1 i) := by
          simp only [map_add, Finset.sum_add_distrib]
        have h1 : ∑ i, nFromGen 1 (z₁ i) (hz₁ i) (x.2.1 i + y.2.1 i) =
            (∑ i, nFromGen 1 (z₁ i) (hz₁ i) (x.2.1 i)) + ∑ i, nFromGen 1 (z₁ i) (hz₁ i)
              (y.2.1 i) := by
          simp only [map_add, Finset.sum_add_distrib]
        have h2 : ∑ i, nFromGen 2 (z₂ i) (hz₂ i) (x.2.2 i + y.2.2 i) =
            (∑ i, nFromGen 2 (z₂ i) (hz₂ i) (x.2.2 i)) + ∑ i, nFromGen 2 (z₂ i) (hz₂ i)
              (y.2.2 i) := by
          simp only [map_add, Finset.sum_add_distrib]
        change (∑ i, nFromGen 0 (z₀ i) (hz₀ i) (x.1 i + y.1 i)) +
          (∑ i, nFromGen 1 (z₁ i) (hz₁ i) (x.2.1 i + y.2.1 i)) +
          (∑ i, nFromGen 2 (z₂ i) (hz₂ i) (x.2.2 i + y.2.2 i)) = _
        rw [h0, h1, h2]; abel
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply]
        change (∑ i, nFromGen 0 (z₀ i) (hz₀ i) (r • x.1 i)) +
          (∑ i, nFromGen 1 (z₁ i) (hz₁ i) (r • x.2.1 i)) +
          (∑ i, nFromGen 2 (z₂ i) (hz₂ i) (r • x.2.2 i)) = _
        simp only [map_smul, Finset.smul_sum, smul_add] }
  let mk := Submodule.mkQ (radSubR (K := K) Z)
  have hqmod : ∀ x : Q, mk (q x) =
      (∑ i : Fin d₀, MulOpposite.op (algebraMap K (TriA K) ((x.1 i).v 0)) • mk (z₀ i)) +
        (∑ i : Fin d₁, MulOpposite.op (algebraMap K (TriA K) ((x.2.1 i).v 0)) • mk (z₁ i)) +
        (∑ i : Fin d₂, MulOpposite.op (algebraMap K (TriA K) ((x.2.2 i).v 0)) • mk (z₂ i)) :=
    fun x => by simp only [q, mk, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum,
      nFromGen_mod_rad]; rfl
  have hqs : Function.Surjective q := by
    refine LinearMap.range_eq_top.mp
      (isSuperfluous_radSubR K Z (LinearMap.range q) (eq_top_iff.mpr fun z _ => ?_))
    obtain ⟨c₀, hc₀⟩ := hsp₀ (mk z)
    obtain ⟨c₁, hc₁⟩ := hsp₁ (mk z)
    obtain ⟨c₂, hc₂⟩ := hsp₂ (mk z)
    let x : Q := (fun i => ⟨![c₀ i]⟩, fun i => ⟨![c₁ i, 0]⟩, fun i => ⟨![c₂ i, 0, 0]⟩)
    refine Submodule.mem_sup.mpr ⟨z - q x, ?_, q x, ⟨x, rfl⟩, sub_add_cancel z (q x)⟩
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
    change mk z = mk (q x)
    rw [hqmod x]
    have h1 : mk z = MulOpposite.op (triAVert (K := K) 0) • mk z +
        MulOpposite.op (triAVert (K := K) 1) • mk z +
        MulOpposite.op (triAVert (K := K) 2) • mk z := by
      rw [← add_smul, ← add_smul, ← MulOpposite.op_add, ← MulOpposite.op_add,
        triAE_sum_one, MulOpposite.op_one, one_smul]
    conv_lhs => rw [h1, hc₀, hc₁, hc₂]
    rfl
  have hqk : LinearMap.ker q ≤ radSubR (K := K) Q := fun x hx => by
    have h0 : mk (q x) = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]
    rw [hqmod x] at h0
    have hej_mk : ∀ (j l : Fin 3) (z : Z),
        MulOpposite.op (triAVert (K := K) l) • z = z →
        MulOpposite.op (triAVert (K := K) j) • mk z = if j = l then mk z else 0 :=
      fun j l z hz => by
        rw [← map_smul, ← hz, ← mul_smul, ← MulOpposite.op_mul, triAE_idem_orth]
        by_cases hjl : j = l
        · subst hjl; rw [if_pos rfl, if_pos rfl, hz]
        · rw [if_neg hjl, if_neg (Ne.symm hjl), MulOpposite.op_zero, zero_smul, map_zero]
    have hcomm : ∀ (j : Fin 3) (c : K) (w : Z ⧸ radSubR (K := K) Z),
        MulOpposite.op (triAVert (K := K) j) •
            (MulOpposite.op (algebraMap K (TriA K) c) • w) =
          MulOpposite.op (algebraMap K (TriA K) c) •
            (MulOpposite.op (triAVert j) • w) := fun j c w => by
      rw [smul_smul, ← MulOpposite.op_mul, Algebra.commutes, MulOpposite.op_mul, ← smul_smul]
    have hc₀ : ∀ i, (x.1 i).v 0 = 0 := hli₀ _ (by
      have h := congrArg (MulOpposite.op (triAVert (K := K) 0) • ·) h0
      simp only [smul_add, Finset.smul_sum, smul_zero] at h
      simp_rw [hcomm 0] at h
      have hs0 : ∀ i, MulOpposite.op (triAVert (K := K) 0) • mk (z₀ i) = mk (z₀ i) :=
        fun i => by simpa using hej_mk 0 0 (z₀ i) (hz₀ i)
      have hs1 : ∀ i, MulOpposite.op (triAVert (K := K) 0) • mk (z₁ i) = 0 :=
        fun i => by simpa using hej_mk 0 1 (z₁ i) (hz₁ i)
      have hs2 : ∀ i, MulOpposite.op (triAVert (K := K) 0) • mk (z₂ i) = 0 :=
        fun i => by simpa using hej_mk 0 2 (z₂ i) (hz₂ i)
      simp [hs0, hs1, hs2] at h; exact h)
    have hc₁ : ∀ i, (x.2.1 i).v 0 = 0 := hli₁ _ (by
      have h := congrArg (MulOpposite.op (triAVert (K := K) 1) • ·) h0
      simp only [smul_add, Finset.smul_sum, smul_zero] at h
      simp_rw [hcomm 1] at h
      have hs0 : ∀ i, MulOpposite.op (triAVert (K := K) 1) • mk (z₀ i) = 0 :=
        fun i => by simpa using hej_mk 1 0 (z₀ i) (hz₀ i)
      have hs1 : ∀ i, MulOpposite.op (triAVert (K := K) 1) • mk (z₁ i) = mk (z₁ i) :=
        fun i => by simpa using hej_mk 1 1 (z₁ i) (hz₁ i)
      have hs2 : ∀ i, MulOpposite.op (triAVert (K := K) 1) • mk (z₂ i) = 0 :=
        fun i => by simpa using hej_mk 1 2 (z₂ i) (hz₂ i)
      simp [hs0, hs1, hs2] at h; exact h)
    have hc₂ : ∀ i, (x.2.2 i).v 0 = 0 := hli₂ _ (by
      have h := congrArg (MulOpposite.op (triAVert (K := K) 2) • ·) h0
      simp only [smul_add, Finset.smul_sum, smul_zero] at h
      simp_rw [hcomm 2] at h
      have hs0 : ∀ i, MulOpposite.op (triAVert (K := K) 2) • mk (z₀ i) = 0 :=
        fun i => by simpa using hej_mk 2 0 (z₀ i) (hz₀ i)
      have hs1 : ∀ i, MulOpposite.op (triAVert (K := K) 2) • mk (z₁ i) = 0 :=
        fun i => by simpa using hej_mk 2 1 (z₁ i) (hz₁ i)
      have hs2 : ∀ i, MulOpposite.op (triAVert (K := K) 2) • mk (z₂ i) = mk (z₂ i) :=
        fun i => by simpa using hej_mk 2 2 (z₂ i) (hz₂ i)
      simp [hs0, hs1, hs2] at h; exact h)

    classical
    have hx_eq : x =
        (∑ i : Fin d₀, (Pi.single i (x.1 i), (0 : Fin d₁ → N1 K), (0 : Fin d₂ → N2 K))) +
        (∑ i : Fin d₁, ((0 : Fin d₀ → N0 K), Pi.single i (x.2.1 i), (0 : Fin d₂ → N2 K))) +
        (∑ i : Fin d₂, ((0 : Fin d₀ → N0 K), (0 : Fin d₁ → N1 K), Pi.single i (x.2.2 i))) := by
      refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (funext fun t => ?_)) <;>
        simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun i _ => map_radSubR (V := Q)
        ((LinearMap.inl (TriA K)ᵐᵒᵖ _ _).comp (LinearMap.single (TriA K)ᵐᵒᵖ (fun _ => N0 K) i))
        (n_mem_radSubR 0 (x.1 i) (hc₀ i))
    · exact Submodule.sum_mem _ fun i _ => map_radSubR (V := Q)
        ((LinearMap.inr (TriA K)ᵐᵒᵖ _ _).comp ((LinearMap.inl (TriA K)ᵐᵒᵖ _ _).comp
          (LinearMap.single (TriA K)ᵐᵒᵖ (fun _ => N1 K) i)))
        (n_mem_radSubR 1 (x.2.1 i) (hc₁ i))
    · exact Submodule.sum_mem _ fun i _ => map_radSubR (V := Q)
        ((LinearMap.inr (TriA K)ᵐᵒᵖ _ _).comp ((LinearMap.inr (TriA K)ᵐᵒᵖ _ _).comp
          (LinearMap.single (TriA K)ᵐᵒᵖ (fun _ => N2 K) i)))
        (n_mem_radSubR 2 (x.2.2 i) (hc₂ i))
  exact ⟨Q, inferInstance, inferInstance, q, hQf, hQp, hqs,
    isSuperfluous_mono hqk (isSuperfluous_radSubR K Q)⟩

private lemma exists_minProjPres_right {K Z : Type} [Field K] [AddCommGroup Z]
    [Module (TriA K)ᵐᵒᵖ Z] (hZ : Module.Finite (TriA K)ᵐᵒᵖ Z) :
    ∃ (Q₁ Q₀ : Type) (_ : AddCommGroup Q₁) (_ : Module (TriA K)ᵐᵒᵖ Q₁)
      (_ : AddCommGroup Q₀) (_ : Module (TriA K)ᵐᵒᵖ Q₀)
      (g : Q₁ →ₗ[(TriA K)ᵐᵒᵖ] Q₀) (q : Q₀ →ₗ[(TriA K)ᵐᵒᵖ] Z),
      IsMinimalProjPresentation g q := by
  obtain ⟨Q₀, _, _, q, hq⟩ := exists_projCover_right hZ
  have hkF : Module.Finite (TriA K)ᵐᵒᵖ (LinearMap.ker q) := by
    have hQk := opKView_finite K (TriA K) Q₀ hq.1
    let subK : Submodule K (OpKView K (TriA K) Q₀) :=
      { carrier := {x | x.val ∈ LinearMap.ker q}
        zero_mem' := (LinearMap.ker q).zero_mem
        add_mem' := fun {_ _} ha hb => (LinearMap.ker q).add_mem ha hb
        smul_mem' := fun _ {_} ha => (LinearMap.ker q).smul_mem _ ha }
    have hsubF : Module.Finite K subK := by have := hQk; exact inferInstance
    have := hsubF
    let eqv : subK ≃ₗ[K] OpKView K (TriA K) (LinearMap.ker q) :=
      { toFun := fun x => ⟨⟨x.1.val, x.2⟩⟩, invFun := fun y => ⟨⟨y.val.1⟩, y.val.2⟩,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact finite_op_of_opKView K (TriA K) (LinearMap.ker q) (Module.Finite.equiv eqv)
  obtain ⟨Q₁, _, _, g₀, hg₀f, hg₀p, hg₀s, hg₀k⟩ := exists_projCover_right hkF
  let g : Q₁ →ₗ[(TriA K)ᵐᵒᵖ] Q₀ := (LinearMap.ker q).subtype.comp g₀
  have hgr : LinearMap.range g = LinearMap.ker q := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact (g₀ y).2
    · intro hx; obtain ⟨y, hy⟩ := hg₀s ⟨x, hx⟩; exact ⟨y, congrArg Subtype.val hy⟩
  have hgk : LinearMap.ker g = LinearMap.ker g₀ := by ext y; simp [g]
  exact ⟨Q₁, Q₀, inferInstance, inferInstance, inferInstance, inferInstance, g, q,
    hq, hg₀f, hg₀p, hgr, hgk.symm ▸ hg₀k⟩

/-! ## Section 6: Explicit `τ_1` and `τ_1⁻` orbits, `1`-precluster tilting, and Q3 disproof -/

private structure DualL (K A T : Type) [Field K] [AddCommGroup T] [Module K T] where
  fn : Module.Dual K T

private instance instAddDualL (K A T : Type) [Field K] [AddCommGroup T] [Module K T] :
    AddCommGroup (DualL K A T) where
  zero := ⟨0⟩
  add x y := ⟨x.fn + y.fn⟩
  neg x := ⟨-x.fn⟩
  sub x y := ⟨x.fn - y.fn⟩
  nsmul n x := ⟨n • x.fn⟩
  zsmul n x := ⟨n • x.fn⟩
  add_assoc _ _ _ := congrArg DualL.mk (add_assoc _ _ _)
  zero_add _ := congrArg DualL.mk (zero_add _)
  add_zero _ := congrArg DualL.mk (add_zero _)
  add_comm _ _ := congrArg DualL.mk (add_comm _ _)
  neg_add_cancel _ := congrArg DualL.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg DualL.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg DualL.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg DualL.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg DualL.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg DualL.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg DualL.mk (SubNegMonoid.zsmul_neg' _ _)

private instance instModKDualL (K A T : Type) [Field K] [AddCommGroup T] [Module K T] :
    Module K (DualL K A T) where
  smul c x := ⟨c • x.fn⟩
  one_smul _ := congrArg DualL.mk (one_smul K _)
  mul_smul c d x := congrArg DualL.mk (mul_smul c d x.fn)
  smul_zero c := congrArg DualL.mk (smul_zero c)
  smul_add c x y := congrArg DualL.mk (smul_add c x.fn y.fn)
  add_smul c d x := congrArg DualL.mk (add_smul c d x.fn)
  zero_smul x := congrArg DualL.mk (zero_smul K x.fn)

private noncomputable def dualLeft_equiv_of_opEquiv {K A T₁ T₂ Y₁ Y₂ : Type}
    [Field K] [Ring A] [Algebra K A]
    [AddCommGroup T₁] [Module K T₁] [Module Aᵐᵒᵖ T₁]
    [AddCommGroup T₂] [Module K T₂] [Module Aᵐᵒᵖ T₂]
    [AddCommGroup Y₁] [Module K Y₁] [Module A Y₁]
    [AddCommGroup Y₂] [Module K Y₂] [Module A Y₂]
    (hc₁ : ∀ (r : K) (t : T₁), r • t = MulOpposite.op (algebraMap K A r) • t)
    (hc₂ : ∀ (r : K) (t : T₂), r • t = MulOpposite.op (algebraMap K A r) • t)
    (eT : T₁ ≃ₗ[Aᵐᵒᵖ] T₂)
    (h₁ : IsKLinearDualLeft K A T₁ Y₁) (h₂ : IsKLinearDualLeft K A T₂ Y₂) :
    Y₂ ≃ₗ[A] Y₁ := by
  let e₁ := Classical.choose h₁
  have he₁ := Classical.choose_spec h₁
  let e₂ := Classical.choose h₂
  have he₂ := Classical.choose_spec h₂
  let eTK : T₁ →ₗ[K] T₂ :=
    { toFun := eT
      map_add' := eT.map_add
      map_smul' := fun r t => by rw [hc₁, eT.map_smul, ← hc₂]; rfl }
  let eTKs : T₂ →ₗ[K] T₁ :=
    { toFun := eT.symm
      map_add' := eT.symm.map_add
      map_smul' := fun r t => by rw [hc₂, eT.symm.map_smul, ← hc₁]; rfl }
  exact
    { toFun := fun y => e₁.symm ((e₂ y).comp eTK)
      invFun := fun y => e₂.symm ((e₁ y).comp eTKs)
      map_add' := fun y z => e₁.injective (LinearMap.ext fun t => by simp)
      map_smul' := fun a y => e₁.injective (LinearMap.ext fun t => by
        rw [e₁.apply_symm_apply, he₁, e₁.apply_symm_apply]
        change e₂ (a • y) (eT t) = e₂ y (eT (MulOpposite.op a • t))
        rw [he₂, eT.map_smul])
      left_inv := fun y => e₂.injective (LinearMap.ext fun t => by
        simp [eTK, eTKs])
      right_inv := fun y => e₁.injective (LinearMap.ext fun t => by
        simp [eTK, eTKs]) }

private lemma dualLeft_prod {K A T₁ T₂ Y₁ Y₂ : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup T₁] [Module K T₁] [Module Aᵐᵒᵖ T₁]
    [AddCommGroup T₂] [Module K T₂] [Module Aᵐᵒᵖ T₂]
    [AddCommGroup Y₁] [Module K Y₁] [Module A Y₁]
    [AddCommGroup Y₂] [Module K Y₂] [Module A Y₂]
    (h₁ : IsKLinearDualLeft K A T₁ Y₁) (h₂ : IsKLinearDualLeft K A T₂ Y₂) :
    IsKLinearDualLeft K A (T₁ × T₂) (Y₁ × Y₂) := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨
    { toFun := fun y => (e₁ y.1).comp (LinearMap.fst K T₁ T₂) +
        (e₂ y.2).comp (LinearMap.snd K T₁ T₂)
      invFun := fun φ => (e₁.symm (φ.comp (LinearMap.inl K T₁ T₂)),
        e₂.symm (φ.comp (LinearMap.inr K T₁ T₂)))
      map_add' := fun y z => LinearMap.ext fun t => by simp; abel
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp
      left_inv := fun y => Prod.ext
        (e₁.injective (LinearMap.ext fun t => by simp))
        (e₂.injective (LinearMap.ext fun t => by simp))
      right_inv := fun φ => LinearMap.ext fun ⟨t₁, t₂⟩ => by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, e₁.apply_symm_apply, e₂.apply_symm_apply, LinearMap.inl_apply,
          LinearMap.inr_apply]
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add] },
    fun a y t => by simp [he₁, he₂]⟩

private structure OpWrap (K : Type) (P₁ P₀ : Type) [Field K]
    [AddCommGroup P₁] [Module (TriA K) P₁] [AddCommGroup P₀] [Module (TriA K) P₀]
    (f : P₁ →ₗ[TriA K] P₀) where
  val : TrCoker f

private instance instAddOpWrap (K P₁ P₀ : Type) [Field K]
    [AddCommGroup P₁] [Module (TriA K) P₁] [AddCommGroup P₀] [Module (TriA K) P₀]
    (f : P₁ →ₗ[TriA K] P₀) : AddCommGroup (OpWrap K P₁ P₀ f) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg OpWrap.mk (add_assoc _ _ _)
  zero_add _ := congrArg OpWrap.mk (zero_add _)
  add_zero _ := congrArg OpWrap.mk (add_zero _)
  add_comm _ _ := congrArg OpWrap.mk (add_comm _ _)
  neg_add_cancel _ := congrArg OpWrap.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg OpWrap.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg OpWrap.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg OpWrap.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg OpWrap.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg OpWrap.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg OpWrap.mk (SubNegMonoid.zsmul_neg' _ _)

private instance instModOpOpWrap (K P₁ P₀ : Type) [Field K]
    [AddCommGroup P₁] [Module (TriA K) P₁] [AddCommGroup P₀] [Module (TriA K) P₀]
    (f : P₁ →ₗ[TriA K] P₀) : Module (TriA K)ᵐᵒᵖ (OpWrap K P₁ P₀ f) where
  smul r x := ⟨r • x.val⟩
  one_smul x := congrArg OpWrap.mk (one_smul _ x.val)
  mul_smul r s x := congrArg OpWrap.mk (mul_smul r s x.val)
  smul_zero r := congrArg OpWrap.mk (smul_zero r)
  smul_add r x y := congrArg OpWrap.mk (smul_add r x.val y.val)
  add_smul r s x := congrArg OpWrap.mk (add_smul r s x.val)
  zero_smul x := congrArg OpWrap.mk (zero_smul _ x.val)

private instance instModKOpWrap (K P₁ P₀ : Type) [Field K]
    [AddCommGroup P₁] [Module (TriA K) P₁] [AddCommGroup P₀] [Module (TriA K) P₀]
    (f : P₁ →ₗ[TriA K] P₀) : Module K (OpWrap K P₁ P₀ f) where
  smul r x := ⟨MulOpposite.op (algebraMap K (TriA K) r) • x.val⟩
  one_smul x := congrArg OpWrap.mk (by
    change MulOpposite.op (algebraMap K (TriA K) 1) • x.val = x.val
    rw [map_one, MulOpposite.op_one, one_smul])
  mul_smul r s x := congrArg OpWrap.mk (by
    change MulOpposite.op (algebraMap K (TriA K) (r * s)) • x.val =
      MulOpposite.op (algebraMap K (TriA K) r) •
        (MulOpposite.op (algebraMap K (TriA K) s) • x.val)
    rw [mul_comm r s, map_mul, MulOpposite.op_mul, mul_smul])
  smul_zero r := congrArg OpWrap.mk (smul_zero _)
  smul_add r x y := congrArg OpWrap.mk (smul_add _ x.val y.val)
  add_smul r s x := congrArg OpWrap.mk (by
    change MulOpposite.op (algebraMap K (TriA K) (r + s)) • x.val =
      MulOpposite.op (algebraMap K (TriA K) r) • x.val +
        MulOpposite.op (algebraMap K (TriA K) s) • x.val
    rw [map_add, MulOpposite.op_add, add_smul])
  zero_smul x := congrArg OpWrap.mk (by
    change MulOpposite.op (algebraMap K (TriA K) 0) • x.val = 0
    rw [map_zero, MulOpposite.op_zero, zero_smul])

private lemma opWrap_compat {K P₁ P₀ : Type} [Field K]
    [AddCommGroup P₁] [Module (TriA K) P₁] [AddCommGroup P₀] [Module (TriA K) P₀]
    (f : P₁ →ₗ[TriA K] P₀) (r : K) (t : OpWrap K P₁ P₀ f) :
    r • t = MulOpposite.op (algebraMap K (TriA K) r) • t := rfl

private def opWrapEquiv {K P₁ P₀ : Type} [Field K]
    [AddCommGroup P₁] [Module (TriA K) P₁] [AddCommGroup P₀] [Module (TriA K) P₀]
    (f : P₁ →ₗ[TriA K] P₀) : OpWrap K P₁ P₀ f ≃ₗ[(TriA K)ᵐᵒᵖ] TrCoker f where
  toFun := OpWrap.val
  invFun := OpWrap.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private instance instModADualLOpWrap (K P₁ P₀ : Type) [Field K]
    [AddCommGroup P₁] [Module (TriA K) P₁] [AddCommGroup P₀] [Module (TriA K) P₀]
    (f : P₁ →ₗ[TriA K] P₀) : Module (TriA K) (DualL K (TriA K) (OpWrap K P₁ P₀ f)) where
  smul a x :=
    ⟨{ toFun := fun t => x.fn (MulOpposite.op a • t)
       map_add' := fun t₁ t₂ => by rw [smul_add, map_add]
       map_smul' := fun r t => by
         change x.fn (MulOpposite.op a • (MulOpposite.op (algebraMap K (TriA K) r) • t)) = _
         rw [smul_smul, ← MulOpposite.op_mul, Algebra.commutes,
           MulOpposite.op_mul, ← smul_smul]; exact x.fn.map_smul r _ }⟩
  one_smul x := congrArg DualL.mk (LinearMap.ext fun t => by
    change x.fn (MulOpposite.op 1 • t) = x.fn t; rw [MulOpposite.op_one, one_smul])
  mul_smul a b x := congrArg DualL.mk (LinearMap.ext fun t => by
    change x.fn (MulOpposite.op (a * b) • t) = x.fn (MulOpposite.op b • (MulOpposite.op a • t))
    rw [MulOpposite.op_mul, mul_smul])
  smul_zero _ := congrArg DualL.mk (LinearMap.ext fun _ => rfl)
  smul_add _ _ _ := congrArg DualL.mk (LinearMap.ext fun _ => rfl)
  add_smul a b x := congrArg DualL.mk (LinearMap.ext fun t => by
    change x.fn (MulOpposite.op (a + b) • t) = _; rw [MulOpposite.op_add, add_smul, map_add]; rfl)
  zero_smul x := congrArg DualL.mk (LinearMap.ext fun t => by
    change x.fn (MulOpposite.op 0 • t) = 0; rw [MulOpposite.op_zero, zero_smul, map_zero])

private lemma dualL_isDual {K P₁ P₀ : Type} [Field K]
    [AddCommGroup P₁] [Module (TriA K) P₁] [AddCommGroup P₀] [Module (TriA K) P₀]
    (f : P₁ →ₗ[TriA K] P₀) :
    IsKLinearDualLeft K (TriA K) (OpWrap K P₁ P₀ f) (DualL K (TriA K) (OpWrap K P₁ P₀ f)) :=
  ⟨{ toFun := DualL.fn, invFun := DualL.mk, map_add' := fun _ _ => rfl,
     map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl },
   fun _ _ _ => rfl⟩

private def HasGoodTau1 (K C : Type) [Field K] [AddCommGroup C] [Module (TriA K) C] : Prop :=
  ∃ (P₁ P₀ : Type) (_ : AddCommGroup P₁) (_ : Module (TriA K) P₁)
    (_ : AddCommGroup P₀) (_ : Module (TriA K) P₀)
    (f : P₁ →ₗ[TriA K] P₀) (p : P₀ →ₗ[TriA K] C)
    (Y : Type) (_ : AddCommGroup Y) (_ : Module K Y) (_ : Module (TriA K) Y),
    IsMinimalProjPresentation f p ∧
      InAdd (TriA K) (MPre K) Y ∧
      IsKLinearDualLeft K (TriA K) (OpWrap K P₁ P₀ f) Y

private lemma hasGoodTau1_spec {K C : Type} [Field K] [AddCommGroup C] [Module (TriA K) C]
    (h : HasGoodTau1 K C) :
    (∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module K Y) (_ : Module (TriA K) Y),
      IsTauN K (TriA K) 1 C Y ∧ InAdd (TriA K) (MPre K) Y) ∧
    (∀ (Y' : Type) [AddCommGroup Y'] [Module K Y'] [Module (TriA K) Y'],
      IsTauN K (TriA K) 1 C Y' → InAdd (TriA K) (MPre K) Y') := by
  obtain ⟨P₁, P₀, _, _, _, _, f, p, Y, _, _, _, hfp, hYin, hYD⟩ := h
  refine ⟨⟨Y, inferInstance, inferInstance, inferInstance,
    ⟨C, inferInstance, inferInstance, OpWrap K P₁ P₀ f,
      inferInstance, inferInstance, inferInstance,
      ⟨LinearEquiv.refl (TriA K) C⟩,
      ⟨P₁, P₀, inferInstance, inferInstance, inferInstance, inferInstance,
        f, p, hfp, ⟨opWrapEquiv f⟩⟩,
      opWrap_compat f, hYD⟩, hYin⟩, ?_⟩
  intro Y' _ _ _ ⟨Z, _, _, T, _, _, _, ⟨eZ⟩, ⟨Q₁, Q₀, _, _, _, _, g, q, hgq, ⟨eT⟩⟩, hTc, hY'D⟩
  obtain ⟨α₁, α₀, hcomm⟩ :=
    minProjPres_iso (surjEndoInj_of_finK K (TriA K)) hfp (minProjPres_comp_equiv hgq eZ)
  let eTO : T ≃ₗ[(TriA K)ᵐᵒᵖ] OpWrap K P₁ P₀ f :=
    eT.trans ((trCokerEquivOfIso α₁ α₀ hcomm).trans (opWrapEquiv f).symm)
  exact inAdd_of_equiv (dualLeft_equiv_of_opEquiv hTc (opWrap_compat f) eTO hY'D hYD) hYin

private lemma hasGoodTau1_prod {K C₁ C₂ : Type} [Field K]
    [AddCommGroup C₁] [Module (TriA K) C₁] [AddCommGroup C₂] [Module (TriA K) C₂]
    (h₁ : HasGoodTau1 K C₁) (h₂ : HasGoodTau1 K C₂) : HasGoodTau1 K (C₁ × C₂) := by
  obtain ⟨P₁, P₀, _, _, _, _, f₁, p₁, Y₁, _, _, _, hf₁, hY₁, hD₁⟩ := h₁
  obtain ⟨Q₁, Q₀, _, _, _, _, f₂, p₂, Y₂, _, _, _, hf₂, hY₂, hD₂⟩ := h₂
  have hpc : ∀ (r : K) (t : OpWrap K P₁ P₀ f₁ × OpWrap K Q₁ Q₀ f₂),
      r • t = MulOpposite.op (algebraMap K (TriA K) r) • t := fun _ _ => rfl
  let eOp : OpWrap K (P₁ × Q₁) (P₀ × Q₀) (f₁.prodMap f₂) ≃ₗ[(TriA K)ᵐᵒᵖ]
      (OpWrap K P₁ P₀ f₁ × OpWrap K Q₁ Q₀ f₂) :=
    (opWrapEquiv _).trans ((trCokerProdEquiv f₁ f₂).trans
      ((opWrapEquiv f₁).symm.prodCongr (opWrapEquiv f₂).symm))
  let DY := DualL K (TriA K) (OpWrap K (P₁ × Q₁) (P₀ × Q₀) (f₁.prodMap f₂))
  have hDY : IsKLinearDualLeft K (TriA K) _ DY := dualL_isDual (f₁.prodMap f₂)
  let eY : (Y₁ × Y₂) ≃ₗ[TriA K] DY :=
    dualLeft_equiv_of_opEquiv (opWrap_compat _) hpc eOp hDY (dualLeft_prod hD₁ hD₂)
  exact ⟨P₁ × Q₁, P₀ × Q₀, inferInstance, inferInstance, inferInstance, inferInstance,
    f₁.prodMap f₂, p₁.prodMap p₂, DY, inferInstance, inferInstance, inferInstance,
    minProjPres_prod hf₁ hf₂, inAdd_of_equiv eY (inAdd_prod hY₁ hY₂), hDY⟩

private lemma hasGoodTau1_summand {K S C : Type} [Field K]
    [AddCommGroup S] [Module (TriA K) S] [AddCommGroup C] [Module (TriA K) C]
    (hSf : Module.Finite (TriA K) S) (hS : HasGoodTau1 K S)
    (i : C →ₗ[TriA K] S) (q : S →ₗ[TriA K] C) (hqi : q.comp i = LinearMap.id) :
    HasGoodTau1 K C := by
  have hqs : Function.Surjective q := fun c => ⟨i c, LinearMap.congr_fun hqi c⟩
  have hCf : Module.Finite (TriA K) C := Module.Finite.of_surjective q hqs
  let D := LinearMap.ker q
  have hDf : Module.Finite (TriA K) D := finite_sub_of_finK (K := K) hSf D
  let eCD : (C × D) ≃ₗ[TriA K] S :=
    { toFun := fun z => i z.1 + z.2.1
      invFun := fun s => (q s, ⟨s - i (q s), by
        rw [LinearMap.mem_ker, map_sub, show q (i (q s)) = q s from
          LinearMap.congr_fun hqi (q s), sub_self]⟩)
      map_add' := fun z w => by simp; abel
      map_smul' := fun r z => by simp [smul_add]
      left_inv := fun ⟨c, ⟨d, hd⟩⟩ => by
        have hqc : q (i c + d) = c := by
          rw [map_add, show q (i c) = c from LinearMap.congr_fun hqi c,
            LinearMap.mem_ker.mp hd, add_zero]
        exact Prod.ext hqc (Subtype.ext (by dsimp only; rw [hqc, add_sub_cancel_left]))
      right_inv := fun s => add_sub_cancel (i (q s)) s }
  obtain ⟨P₁, P₀, _, _, _, _, fC, pC, hfC⟩ := exists_minProjPres_left hCf
  obtain ⟨Q₁, Q₀, _, _, _, _, fD, pD, hfD⟩ := exists_minProjPres_left hDf
  obtain ⟨R₁, R₀, _, _, _, _, fS, pS, YS, _, _, _, hfS, hYS, hDS⟩ := hS
  obtain ⟨α₁, α₀, hcomm⟩ := minProjPres_iso (surjEndoInj_of_finK K (TriA K))
    (minProjPres_comp_equiv (minProjPres_prod hfC hfD) eCD) hfS
  let eOp : OpWrap K R₁ R₀ fS ≃ₗ[(TriA K)ᵐᵒᵖ]
      (OpWrap K P₁ P₀ fC × OpWrap K Q₁ Q₀ fD) :=
    (opWrapEquiv fS).trans ((trCokerEquivOfIso α₁ α₀ hcomm).trans
      ((trCokerProdEquiv fC fD).trans
        ((opWrapEquiv fC).symm.prodCongr (opWrapEquiv fD).symm)))
  let YC := DualL K (TriA K) (OpWrap K P₁ P₀ fC)
  let YD := DualL K (TriA K) (OpWrap K Q₁ Q₀ fD)
  have hDC : IsKLinearDualLeft K (TriA K) _ YC := dualL_isDual fC
  have hDD : IsKLinearDualLeft K (TriA K) _ YD := dualL_isDual fD
  let eY : (YC × YD) ≃ₗ[TriA K] YS :=
    dualLeft_equiv_of_opEquiv (opWrap_compat fS) (fun _ _ => rfl) eOp hDS (dualLeft_prod hDC hDD)
  have hYCin : InAdd (TriA K) (MPre K) YC :=
    inAdd_of_split (LinearMap.inl (TriA K) YC YD) (LinearMap.fst (TriA K) YC YD)
      (LinearMap.ext fun _ => rfl) (inAdd_of_equiv eY.symm hYS)
  exact ⟨P₁, P₀, inferInstance, inferInstance, inferInstance, inferInstance,
    fC, pC, YC, inferInstance, inferInstance, inferInstance, hfC, hYCin, hDC⟩

private lemma m_inAdd_MPre (K : Type) [Field K] (t : Fin 7) :
    InAdd (TriA K) (MPre K) (MAt K t) := by
  have spl : ∀ {X Y : Type} [AddCommGroup X] [Module (TriA K) X]
      [AddCommGroup Y] [Module (TriA K) Y],
      InAdd (TriA K) (MPre K) (X × Y) →
        InAdd (TriA K) (MPre K) X ∧ InAdd (TriA K) (MPre K) Y := fun h =>
    ⟨inAdd_of_split (LinearMap.inl _ _ _) (LinearMap.fst _ _ _) (LinearMap.ext fun _ => rfl) h,
     inAdd_of_split (LinearMap.inr _ _ _) (LinearMap.snd _ _ _) (LinearMap.ext fun _ => rfl) h⟩
  obtain ⟨h0, r1⟩ := spl (inAdd_self : InAdd (TriA K) (MPre K) (MPre K))
  obtain ⟨h5, r2⟩ := spl r1
  obtain ⟨h1, r3⟩ := spl r2
  obtain ⟨h2, r4⟩ := spl r3
  obtain ⟨h3, r5⟩ := spl r4
  obtain ⟨h4, h6⟩ := spl r5
  fin_cases t
  exacts [h0, h1, h2, h3, h4, h5, h6]

private def mGen {K : Type} [Field K] : ∀ j : Fin 3, MAt K ⟨j.1, by omega⟩
  | 0 => ⟨![1, 0, 0]⟩
  | 1 => ⟨![1, 0]⟩
  | 2 => ⟨![1]⟩

private def homMEquivN (K : Type) [Field K] :
    ∀ j : Fin 3, (MAt K ⟨j.1, by omega⟩ →ₗ[TriA K] TriA K) ≃ₗ[(TriA K)ᵐᵒᵖ] NAt K j
  | 0 =>
      { toFun := fun φ => ⟨![(φ ⟨![1, 0, 0]⟩).val 0]⟩
        invFun := fun y => mFromGen 0 ⟨![y.v 0, 0, 0, 0, 0, 0]⟩
          (TriA.ext fun i => by fin_cases i <;> simp [triAVert, triAE, triA_mul_val, triAMul])
        map_add' := fun _ _ => NAt.ext fun i => by fin_cases i; rfl
        map_smul' := fun r φ => NAt.ext fun i => by
          fin_cases i; exact triA_mul_val (φ ⟨![1, 0, 0]⟩) r.unop 0
        left_inv := fun φ => LinearMap.ext fun x => by
          have he := m0_gen_e0 φ
          rw [m0_hom_form φ x]
          refine TriA.ext fun i => ?_
          have hi : ∀ k : Fin 6, (triAE 0 * φ ⟨![1, 0, 0]⟩).val k = (φ ⟨![1, 0, 0]⟩).val k :=
            fun k => congrArg (fun z : TriA K => z.val k) he
          have h3 := hi 3; have h5 := hi 5; have h1 := hi 1; have h2 := hi 2; have h4 := hi 4
          simp [triAE, triA_mul_val, triAMul] at h1 h2 h3 h4 h5
          change ((⟨![x.v 0, 0, 0, x.v 1, 0, x.v 2]⟩ : TriA K) *
            ⟨![(φ ⟨![1, 0, 0]⟩).val 0, 0, 0, 0, 0, 0]⟩).val i = _
          fin_cases i <;> simp [triA_mul_val, triAMul, ← h1, ← h2, ← h3, ← h4, ← h5]
        right_inv := fun y => NAt.ext fun i => by
          fin_cases i; change ((⟨![1, 0, 0, 0, 0, 0]⟩ : TriA K) * _).val 0 = _
          simp [triA_mul_val, triAMul] }
  | 1 =>
      { toFun := fun φ => ⟨![(φ ⟨![1, 0]⟩).val 1, (φ ⟨![1, 0]⟩).val 3]⟩
        invFun := fun y => mFromGen 1 ⟨![0, y.v 0, 0, y.v 1, 0, 0]⟩
          (TriA.ext fun i => by fin_cases i <;> simp [triAVert, triAE, triA_mul_val, triAMul])
        map_add' := fun _ _ => NAt.ext fun i => by fin_cases i <;> rfl
        map_smul' := fun r φ => NAt.ext fun i => by
          have hv : ∀ k, ((r • φ) ⟨![1, 0]⟩).val k = (triAMul (φ ⟨![1, 0]⟩) r.unop).val k :=
            fun k => triA_mul_val _ _ k
          fin_cases i
          · exact hv 1
          · exact hv 3
        left_inv := fun φ => LinearMap.ext fun x => by
          have he : triAE (K := K) 1 * φ ⟨![1, 0]⟩ = φ ⟨![1, 0]⟩ :=
            (φ.map_smul (triAE 1) ⟨![1, 0]⟩).symm.trans
              (congrArg φ (LMod.ext fun k => by fin_cases k <;> simp [triAE, mat_smul_v, lmodAct]))
          have hx : φ x = (⟨![0, x.v 0, 0, 0, x.v 1, 0]⟩ : TriA K) * φ ⟨![1, 0]⟩ := by
            change _ = (⟨![0, x.v 0, 0, 0, x.v 1, 0]⟩ : TriA K) • φ ⟨![1, 0]⟩; rw [← φ.map_smul]
            exact congrArg φ (LMod.ext fun k => by fin_cases k <;> simp [mat_smul_v, lmodAct])
          rw [hx]
          have hi : ∀ k : Fin 6, (triAE 1 * φ ⟨![1, 0]⟩).val k = (φ ⟨![1, 0]⟩).val k :=
            fun k => congrArg (fun z : TriA K => z.val k) he
          have h0 := hi 0; have h2 := hi 2; have h4 := hi 4; have h5 := hi 5
          simp [triAE, triA_mul_val, triAMul] at h0 h2 h4 h5
          refine TriA.ext fun i => ?_
          change ((⟨![0, x.v 0, 0, 0, x.v 1, 0]⟩ : TriA K) *
            ⟨![0, (φ ⟨![1, 0]⟩).val 1, 0, (φ ⟨![1, 0]⟩).val 3, 0, 0]⟩).val i = _
          fin_cases i <;> simp [triA_mul_val, triAMul, ← h0, ← h2, ← h4, ← h5]
        right_inv := fun y => NAt.ext fun i => by
          fin_cases i
          · exact (triA_mul_val _ _ 1).trans (one_mul _)
          · exact (triA_mul_val _ _ 3).trans (by simp [triAMul]) }
  | 2 =>
      { toFun := fun φ => ⟨![(φ ⟨![1]⟩).val 2, (φ ⟨![1]⟩).val 4, (φ ⟨![1]⟩).val 5]⟩
        invFun := fun y => mFromGen 2 ⟨![0, 0, y.v 0, 0, y.v 1, y.v 2]⟩
          (TriA.ext fun i => by fin_cases i <;> simp [triAVert, triAE, triA_mul_val, triAMul])
        map_add' := fun _ _ => NAt.ext fun i => by fin_cases i <;> rfl
        map_smul' := fun r φ => NAt.ext fun i => by
          have hv : ∀ k, ((r • φ) ⟨![1]⟩).val k = (triAMul (φ ⟨![1]⟩) r.unop).val k :=
            fun k => triA_mul_val _ _ k
          fin_cases i
          · exact hv 2
          · exact hv 4
          · exact hv 5
        left_inv := fun φ => LinearMap.ext fun x => by
          have he : triAE (K := K) 2 * φ ⟨![1]⟩ = φ ⟨![1]⟩ :=
            (φ.map_smul (triAE 2) ⟨![1]⟩).symm.trans
              (congrArg φ (LMod.ext fun k => by fin_cases k; simp [triAE, mat_smul_v, lmodAct]))
          have hx : φ x = (⟨![0, 0, x.v 0, 0, 0, 0]⟩ : TriA K) * φ ⟨![1]⟩ := by
            change _ = (⟨![0, 0, x.v 0, 0, 0, 0]⟩ : TriA K) • φ ⟨![1]⟩; rw [← φ.map_smul]
            exact congrArg φ (LMod.ext fun k => by fin_cases k; simp [mat_smul_v, lmodAct])
          rw [hx]
          have hi : ∀ k : Fin 6, (triAE 2 * φ ⟨![1]⟩).val k = (φ ⟨![1]⟩).val k :=
            fun k => congrArg (fun z : TriA K => z.val k) he
          have h0 := hi 0; have h1 := hi 1; have h3 := hi 3
          simp [triAE, triA_mul_val, triAMul] at h0 h1 h3
          refine TriA.ext fun i => ?_
          change ((⟨![0, 0, x.v 0, 0, 0, 0]⟩ : TriA K) *
            ⟨![0, 0, (φ ⟨![1]⟩).val 2, 0, (φ ⟨![1]⟩).val 4, (φ ⟨![1]⟩).val 5]⟩).val i = _
          fin_cases i <;> simp [triA_mul_val, triAMul, ← h0, ← h1, ← h3]
        right_inv := fun y => NAt.ext (fin3
          ((triA_mul_val _ _ 2).trans (one_mul _))
          ((triA_mul_val _ _ 4).trans (by simp [triAMul]))
          ((triA_mul_val _ _ 5).trans (by simp [triAMul]))) }

private def dualProdEquiv {R A B : Type} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    (A × B →ₗ[R] R) ≃ₗ[Rᵐᵒᵖ] ((A →ₗ[R] R) × (B →ₗ[R] R)) where
  toFun ψ := (ψ.comp (LinearMap.inl R A B), ψ.comp (LinearMap.inr R A B))
  invFun p := p.1.comp (LinearMap.fst R A B) + p.2.comp (LinearMap.snd R A B)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := LinearMap.ext fun ⟨a, b⟩ => by
    change ψ (a, 0) + ψ (0, b) = ψ (a, b); rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  right_inv _ := Prod.ext (LinearMap.ext fun _ => by simp) (LinearMap.ext fun _ => by simp)

private lemma mkDualViaCoker {K P₁ P₀ Y V : Type} [Field K]
    [AddCommGroup P₁] [Module (TriA K) P₁] [AddCommGroup P₀] [Module (TriA K) P₀]
    [AddCommGroup Y] [Module K Y] [Module (TriA K) Y]
    [AddCommGroup V] [Module K V] [Module (TriA K)ᵐᵒᵖ V]
    (hVc : ∀ (r : K) (v : V), r • v = MulOpposite.op (algebraMap K (TriA K) r) • v)
    (f : P₁ →ₗ[TriA K] P₀)
    (eP₁ : (P₁ →ₗ[TriA K] TriA K) ≃ₗ[(TriA K)ᵐᵒᵖ] V)
    (pair : Y →ₗ[K] Module.Dual K V) (hpair_inj : Function.Injective pair)
    (hvan : ∀ (y : Y) (φ : P₀ →ₗ[TriA K] TriA K), pair y (eP₁ (φ.comp f)) = 0)
    (hsurj : ∀ ψ : Module.Dual K V,
      (∀ φ : P₀ →ₗ[TriA K] TriA K, ψ (eP₁ (φ.comp f)) = 0) → ∃ y : Y, pair y = ψ)
    (hact : ∀ (a : TriA K) (y : Y) (v : V), pair (a • y) v = pair y (MulOpposite.op a • v)) :
    IsKLinearDualLeft K (TriA K) (OpWrap K P₁ P₀ f) Y := by
  have heK : ∀ (r : K) (ψ : P₁ →ₗ[TriA K] TriA K),
      eP₁ (MulOpposite.op (algebraMap K (TriA K) r) • ψ) = r • eP₁ ψ :=
    fun r ψ => by rw [eP₁.map_smul, ← hVc]
  let toD : Y →ₗ[K] Module.Dual K (OpWrap K P₁ P₀ f) :=
    { toFun := fun y =>
        { toFun := fun t =>
            Quotient.liftOn' t.val (fun ψ => pair y (eP₁ ψ)) fun ψ₁ ψ₂ h => by
              have hq : Submodule.Quotient.mk (p := LinearMap.range (dualHomMap f)) ψ₁ =
                  Submodule.Quotient.mk ψ₂ := Quotient.sound h
              have hsub : ψ₁ - ψ₂ ∈ LinearMap.range (dualHomMap f) :=
                (Submodule.Quotient.eq _).mp hq
              rcases hsub with ⟨φ, hφ⟩
              change pair y (eP₁ ψ₁) = pair y (eP₁ ψ₂)
              rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hφ]
              exact hvan y φ
          map_add' := fun ⟨v₁⟩ ⟨v₂⟩ =>
            Submodule.Quotient.induction_on _ v₁ fun ψ₁ =>
              Submodule.Quotient.induction_on _ v₂ fun ψ₂ => by
                change pair y (eP₁ (ψ₁ + ψ₂)) = pair y (eP₁ ψ₁) + pair y (eP₁ ψ₂)
                rw [map_add, map_add]
          map_smul' := fun r ⟨v⟩ =>
            Submodule.Quotient.induction_on _ v fun ψ => by
              change pair y (eP₁ (MulOpposite.op (algebraMap K (TriA K) r) • ψ)) =
                r • pair y (eP₁ ψ)
              rw [heK, map_smul] }
      map_add' := fun y₁ y₂ => LinearMap.ext fun t => by
        rcases t with ⟨tv⟩
        refine Submodule.Quotient.induction_on _ tv fun ψ => ?_
        change pair (y₁ + y₂) (eP₁ ψ) = pair y₁ (eP₁ ψ) + pair y₂ (eP₁ ψ)
        rw [map_add]; rfl
      map_smul' := fun r y => LinearMap.ext fun t => by
        rcases t with ⟨tv⟩
        refine Submodule.Quotient.induction_on _ tv fun ψ => ?_
        change pair (r • y) (eP₁ ψ) = r * pair y (eP₁ ψ)
        rw [map_smul]; rfl }
  have hbij : Function.Bijective toD := by
    refine ⟨fun y₁ y₂ hy => hpair_inj (LinearMap.ext fun v => ?_), fun Φ => ?_⟩
    · have h1 := LinearMap.congr_fun hy ⟨Submodule.mkQ _ (eP₁.symm v)⟩
      change pair y₁ (eP₁ (eP₁.symm v)) = pair y₂ (eP₁ (eP₁.symm v)) at h1
      simpa using h1
    · let ψ : Module.Dual K V :=
        { toFun := fun v => Φ ⟨Submodule.mkQ _ (eP₁.symm v)⟩
          map_add' := fun v₁ v₂ => by
            rw [map_add, map_add]; exact Φ.map_add ⟨_⟩ ⟨_⟩
          map_smul' := fun r v => by
            rw [hVc, map_smul, map_smul]; exact Φ.map_smul r ⟨_⟩ }
      obtain ⟨y, hy⟩ := hsurj ψ fun φ => by
        change Φ ⟨Submodule.mkQ _ (eP₁.symm (eP₁ (φ.comp f)))⟩ = 0
        rw [eP₁.symm_apply_apply,
          show Submodule.mkQ (LinearMap.range (dualHomMap f)) (φ.comp f) = 0 from
            (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, rfl⟩]
        exact Φ.map_zero
      refine ⟨y, LinearMap.ext fun t => ?_⟩
      rcases t with ⟨tv⟩
      refine Submodule.Quotient.induction_on _ tv fun ξ => ?_
      change pair y (eP₁ ξ) = Φ ⟨Submodule.mkQ _ ξ⟩
      rw [hy]; change Φ ⟨Submodule.mkQ _ (eP₁.symm (eP₁ ξ))⟩ = _; rw [eP₁.symm_apply_apply]
  refine ⟨LinearEquiv.ofBijective toD hbij, fun a y t => ?_⟩
  rcases t with ⟨tv⟩
  refine Submodule.Quotient.induction_on _ tv fun ξ => ?_
  change pair (a • y) (eP₁ ξ) = pair y (eP₁ (MulOpposite.op a • ξ))
  rw [eP₁.map_smul, hact]

private lemma nat_compat {K : Type} [Field K] (s : Fin 3) (r : K) (y : NAt K s) :
    r • y = MulOpposite.op (algebraMap K (TriA K) r) • y :=
  by
    fin_cases s
    · exact NAt.ext fun i => by
        fin_cases i; simp [nat_ksmul_v, nat_smul_v, rmodAct, triA_algMap_val, triAOne]; ring
    · exact NAt.ext fun i => by
        fin_cases i <;> (simp [nat_ksmul_v, nat_smul_v, rmodAct, triA_algMap_val, triAOne]; ring)
    · exact NAt.ext (fin3
        (by simp [nat_ksmul_v, nat_smul_v, rmodAct, triA_algMap_val, triAOne]; ring)
        (by simp [nat_ksmul_v, nat_smul_v, rmodAct, triA_algMap_val, triAOne]; ring)
        (by simp [nat_ksmul_v, nat_smul_v, rmodAct, triA_algMap_val, triAOne]; ring))

private lemma tau1_M3 (K : Type) [Field K] : HasGoodTau1 K (M3 K) := by
  obtain ⟨hP₀, hP₁, hP₂⟩ := m_proj K
  have hF := m_finA K
  let p : M0 K →ₗ[TriA K] M3 K :=
    { toFun := fun x => ⟨![x.v 0]⟩
      map_add' := fun _ _ => LMod.ext fun i => by fin_cases i; rfl
      map_smul' := fun _ _ => LMod.ext fun i => by fin_cases i; simp [mat_smul_v, lmodAct] }
  let f : M1 K × M2 K →ₗ[TriA K] M0 K :=
    { toFun := fun z => ⟨![0, z.1.v 0, z.2.v 0]⟩
      map_add' := fun _ _ => LMod.ext fun i => by fin_cases i <;> simp [lmod_add_v]
      map_smul' := fun _ _ => LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct] }
  have hfp : IsMinimalProjPresentation f p :=
    ⟨⟨hF 0, hP₀, fun y => ⟨⟨![y.v 0, 0, 0]⟩, LMod.ext fun i => by fin_cases i; rfl⟩,
        isSuperfluous_mono (fun x hx => m_mem_radSubL 0 x
          (congrArg (fun z : M3 K => z.v 0) hx)) (isSuperfluous_radSubL K _)⟩,
      fin_prod (hF 1) (hF 2), proj_prod hP₁ hP₂,
      by ext x; constructor
         · rintro ⟨z, rfl⟩; exact LMod.ext fun i => by fin_cases i; rfl
         · intro hx; have h0 : x.v 0 = 0 := congrArg (fun z : M3 K => z.v 0) hx
           exact ⟨(⟨![x.v 1, 0]⟩, ⟨![x.v 2]⟩), LMod.ext (fin3 h0.symm rfl rfl)⟩,
      isSuperfluous_mono (fun z hz => by
        have h1 : z.1.v 0 = 0 := congrArg (fun x : M0 K => x.v 1) hz
        have h2 : z.2.v 0 = 0 := congrArg (fun x : M0 K => x.v 2) hz
        have hle1 : z.1 ∈ radSubL (K := K) (M1 K) := m_mem_radSubL 1 z.1 h1
        have hz2 : z.2 = 0 := LMod.ext fun i => by fin_cases i; exact h2
        rw [show z = (z.1, 0) from Prod.ext rfl hz2]
        exact map_radSubL (LinearMap.inl (TriA K) (M1 K) (M2 K)) hle1)
        (isSuperfluous_radSubL K _)⟩
  let eP₁ : (M1 K × M2 K →ₗ[TriA K] TriA K) ≃ₗ[(TriA K)ᵐᵒᵖ] (N1 K × N2 K) :=
    dualProdEquiv.trans ((homMEquivN K 1).prodCongr (homMEquivN K 2))
  let pair : M6 K →ₗ[K] Module.Dual K (N1 K × N2 K) :=
    { toFun := fun x =>
        { toFun := fun uw =>
            x.v 1 * uw.1.v 0 + x.v 0 * uw.1.v 1 -
              x.v 2 * uw.2.v 0 - x.v 3 * uw.2.v 1 - x.v 0 * uw.2.v 2
          map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, nat_add_v]; ring
          map_smul' := fun _ _ => by
            simp only [Prod.smul_fst, Prod.smul_snd, nat_ksmul_v, RingHom.id_apply,
              smul_eq_mul]; ring }
      map_add' := fun x y => LinearMap.ext fun uw => by
        change (x.v 1 + y.v 1) * uw.1.v 0 + (x.v 0 + y.v 0) * uw.1.v 1 - (x.v 2 +
          y.v 2) * uw.2.v 0 - (x.v 3 + y.v 3) * uw.2.v 1 - (x.v 0 + y.v 0) * uw.2.v 2 =
          (x.v 1 * uw.1.v 0 + x.v 0 * uw.1.v 1 - x.v 2 * uw.2.v 0 - x.v 3 * uw.2.v 1 -
          x.v 0 * uw.2.v 2) + (y.v 1 * uw.1.v 0 + y.v 0 * uw.1.v 1 - y.v 2 * uw.2.v 0 -
          y.v 3 * uw.2.v 1 - y.v 0 * uw.2.v 2); ring
      map_smul' := fun c x => LinearMap.ext fun uw => by
        change (c * x.v 1) * uw.1.v 0 + (c * x.v 0) * uw.1.v 1 - (c * x.v 2) * uw.2.v 0 -
          (c * x.v 3) * uw.2.v 1 - (c * x.v 0) * uw.2.v 2 = c * (x.v 1 * uw.1.v 0 +
          x.v 0 * uw.1.v 1 - x.v 2 * uw.2.v 0 - x.v 3 * uw.2.v 1 - x.v 0 * uw.2.v 2); ring }
  have heval : ∀ φ : M0 K →ₗ[TriA K] TriA K,
      eP₁ (φ.comp f) = (⟨![0, (φ ⟨![1, 0, 0]⟩).val 0]⟩, ⟨![0, 0, (φ ⟨![1, 0, 0]⟩).val 0]⟩) :=
    fun φ => by
      have h1 : φ (f (⟨![1, 0]⟩, 0)) = triAE 3 * φ ⟨![1, 0, 0]⟩ := by
        rw [m0_hom_form]; rfl
      have h2 : φ (f (0, ⟨![1]⟩)) = triAE 5 * φ ⟨![1, 0, 0]⟩ := by
        rw [m0_hom_form]; rfl
      exact Prod.ext
        (NAt.ext fun i => by
          fin_cases i <;>
            (change (φ (f (⟨![1, 0]⟩, 0))).val _ = _
             rw [h1]; simp [triAE, triA_mul_val, triAMul]))
        (NAt.ext fun i => by
          fin_cases i <;>
            (change (φ (f (0, ⟨![1]⟩))).val _ = _
             rw [h2]; simp [triAE, triA_mul_val, triAMul]))
  refine ⟨M1 K × M2 K, M0 K, inferInstance, inferInstance, inferInstance, inferInstance,
    f, p, M6 K, inferInstance, inferInstance, inferInstance, hfp, m_inAdd_MPre K 6,
    mkDualViaCoker (fun r z => Prod.ext (nat_compat 1 r z.1) (nat_compat 2 r z.2))
      f eP₁ pair ?_ ?_ ?_ ?_⟩
  · intro x y hxy
    have ev : ∀ u1 u2, (pair x) (u1, u2) = (pair y) (u1, u2) :=
      fun u1 u2 => LinearMap.congr_fun hxy (u1, u2)
    exact LMod.ext (fin4
      (by simpa [pair, nat_zero_v] using ev ⟨![0, 1]⟩ 0)
      (by simpa [pair, nat_zero_v] using ev ⟨![1, 0]⟩ 0)
      (by simpa [pair, nat_zero_v] using ev 0 ⟨![1, 0, 0]⟩)
      (by simpa [pair, nat_zero_v] using ev 0 ⟨![0, 1, 0]⟩))
  · intro y φ; rw [heval φ]; simp [pair]
  · intro ψ hψ
    have hrel : ψ (⟨![0, 1]⟩, 0) + ψ (0, ⟨![0, 0, 1]⟩) = 0 := by
      have h := hψ ((homMEquivN K 0).symm ⟨![1]⟩)
      rw [heval] at h
      have hv : ((homMEquivN K 0).symm ⟨![1]⟩ ⟨![1, 0, 0]⟩).val 0 = 1 :=
        congrArg (fun z : N0 K => z.v 0) ((homMEquivN K 0).apply_symm_apply ⟨![1]⟩)
      rw [hv, show ((⟨![0, 1]⟩ : N1 K), (⟨![0, 0, 1]⟩ : N2 K)) =
        (⟨![0, 1]⟩, 0) + (0, ⟨![0, 0, 1]⟩) from
          Prod.ext (add_zero _).symm (zero_add _).symm, map_add] at h
      exact h
    refine ⟨⟨![ψ (⟨![0, 1]⟩, 0), ψ (⟨![1, 0]⟩, 0),
        -ψ (0, ⟨![1, 0, 0]⟩), -ψ (0, ⟨![0, 1, 0]⟩)]⟩, LinearMap.ext fun uw => ?_⟩
    have huw : uw = uw.1.v 0 • ((⟨![1, 0]⟩ : N1 K), (0 : N2 K)) +
        uw.1.v 1 • (⟨![0, 1]⟩, 0) + uw.2.v 0 • (0, ⟨![1, 0, 0]⟩) +
        uw.2.v 1 • (0, ⟨![0, 1, 0]⟩) + uw.2.v 2 • (0, ⟨![0, 0, 1]⟩) :=
      Prod.ext
        (NAt.ext fun i => by fin_cases i <;> simp [nat_add_v, nat_ksmul_v])
        (NAt.ext (fin3 (by simp [nat_add_v, nat_ksmul_v])
          (by simp [nat_add_v, nat_ksmul_v]) (by simp [nat_add_v, nat_ksmul_v])))
    have h5 : ψ (0, ⟨![0, 0, 1]⟩) = -ψ (⟨![0, 1]⟩, 0) := eq_neg_of_add_eq_zero_right hrel
    conv_rhs => rw [huw]
    simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul, h5,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · intro a y uw
    simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, mat_smul_v, lmodAct,
      Prod.smul_fst, Prod.smul_snd, nat_smul_v, rmodAct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma tau1_M4 (K : Type) [Field K] : HasGoodTau1 K (M4 K) := by
  obtain ⟨hP₀, hP₁, hP₂⟩ := m_proj K
  have hF := m_finA K
  let p : M0 K →ₗ[TriA K] M4 K :=
    { toFun := fun x => ⟨![x.v 1, x.v 0]⟩
      map_add' := fun _ _ => LMod.ext fun i => by fin_cases i <;> rfl
      map_smul' := fun _ _ => LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct] }
  let f : M2 K →ₗ[TriA K] M0 K :=
    { toFun := fun w => ⟨![0, 0, w.v 0]⟩
      map_add' := fun _ _ => LMod.ext fun i => by fin_cases i <;> simp [lmod_add_v]
      map_smul' := fun _ _ => LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct] }
  have hfp : IsMinimalProjPresentation f p :=
    ⟨⟨hF 0, hP₀, fun y => ⟨⟨![y.v 1, y.v 0, 0]⟩, LMod.ext fun i => by fin_cases i <;> rfl⟩,
        isSuperfluous_mono (fun x hx => m_mem_radSubL 0 x
          (congrArg (fun z : M4 K => z.v 1) hx)) (isSuperfluous_radSubL K _)⟩,
      hF 2, hP₂,
      by ext x; constructor
         · rintro ⟨w, rfl⟩; exact LMod.ext fun i => by fin_cases i <;> rfl
         · intro hx
           have h0 : x.v 0 = 0 := congrArg (fun z : M4 K => z.v 1) hx
           have h1 : x.v 1 = 0 := congrArg (fun z : M4 K => z.v 0) hx
           exact ⟨⟨![x.v 2]⟩, LMod.ext (fin3 h0.symm h1.symm rfl)⟩,
      isSuperfluous_mono (fun w hw => m_mem_radSubL 2 w
        (congrArg (fun x : M0 K => x.v 2) hw)) (isSuperfluous_radSubL K _)⟩
  let pair : M1 K →ₗ[K] Module.Dual K (N2 K) :=
    { toFun := fun x =>
        { toFun := fun w => x.v 1 * w.v 0 + x.v 0 * w.v 1
          map_add' := fun _ _ => by simp only [nat_add_v]; ring
          map_smul' := fun _ _ => by simp only [nat_ksmul_v, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun x y => LinearMap.ext fun uw => by
        change (x.v 1 + y.v 1) * uw.v 0 + (x.v 0 + y.v 0) * uw.v 1 = (x.v 1 * uw.v 0 +
          x.v 0 * uw.v 1) + (y.v 1 * uw.v 0 + y.v 0 * uw.v 1); ring
      map_smul' := fun c x => LinearMap.ext fun uw => by
        change (c * x.v 1) * uw.v 0 + (c * x.v 0) * uw.v 1 = c * (x.v 1 * uw.v 0 +
          x.v 0 * uw.v 1); ring }
  have heval : ∀ φ : M0 K →ₗ[TriA K] TriA K,
      homMEquivN K 2 (φ.comp f) = ⟨![0, 0, (φ ⟨![1, 0, 0]⟩).val 0]⟩ := fun φ => by
    have h1 : φ (f ⟨![1]⟩) = triAE 5 * φ ⟨![1, 0, 0]⟩ := by rw [m0_hom_form]; rfl
    exact NAt.ext fun i => by
      fin_cases i <;>
        (change (φ (f ⟨![1]⟩)).val _ = _; rw [h1]; simp [triAE, triA_mul_val, triAMul])
  refine ⟨M2 K, M0 K, inferInstance, inferInstance, inferInstance, inferInstance,
    f, p, M1 K, inferInstance, inferInstance, inferInstance, hfp, m_inAdd_MPre K 1,
    mkDualViaCoker (nat_compat 2) f (homMEquivN K 2) pair ?_ ?_ ?_ ?_⟩
  · intro x y hxy
    exact LMod.ext fun i => by
      fin_cases i
      · simpa [pair] using LinearMap.congr_fun hxy ⟨![0, 1, 0]⟩
      · simpa [pair] using LinearMap.congr_fun hxy ⟨![1, 0, 0]⟩
  · intro y φ; rw [heval φ]; simp [pair]
  · intro ψ hψ
    have h2 : ψ ⟨![0, 0, 1]⟩ = 0 := by
      have h := hψ ((homMEquivN K 0).symm ⟨![1]⟩)
      rw [heval] at h
      have hv : ((homMEquivN K 0).symm ⟨![1]⟩ ⟨![1, 0, 0]⟩).val 0 = 1 :=
        congrArg (fun z : N0 K => z.v 0) ((homMEquivN K 0).apply_symm_apply ⟨![1]⟩)
      rwa [hv] at h
    refine ⟨⟨![ψ ⟨![0, 1, 0]⟩, ψ ⟨![1, 0, 0]⟩]⟩, LinearMap.ext fun w => ?_⟩
    have hw : w = w.v 0 • (⟨![1, 0, 0]⟩ : N2 K) + w.v 1 • ⟨![0, 1, 0]⟩ +
        w.v 2 • ⟨![0, 0, 1]⟩ :=
      NAt.ext (fin3 (by simp [nat_add_v, nat_ksmul_v]) (by simp [nat_add_v, nat_ksmul_v])
        (by simp [nat_add_v, nat_ksmul_v]))
    conv_rhs => rw [hw]
    simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul, h2,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · intro a y w
    simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, mat_smul_v, lmodAct, nat_smul_v, rmodAct,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma tau1_M5 (K : Type) [Field K] : HasGoodTau1 K (M5 K) := by
  obtain ⟨hP₀, hP₁, hP₂⟩ := m_proj K
  have hF := m_finA K
  let p : M1 K × M0 K →ₗ[TriA K] M5 K :=
    { toFun := fun z => ⟨![z.1.v 1 + z.2.v 2, z.1.v 0, z.2.v 0]⟩
      map_add' := fun _ _ => LMod.ext fun i => by (fin_cases i <;> simp [lmod_add_v]); ring
      map_smul' := fun _ _ => LMod.ext fun i => by
        (fin_cases i <;> simp [mat_smul_v, lmodAct]); ring }
  let f : M2 K × M1 K →ₗ[TriA K] M1 K × M0 K :=
    { toFun := fun z => (⟨![0, z.1.v 0]⟩, ⟨![0, z.2.v 0, -z.1.v 0]⟩)
      map_add' := fun _ _ => Prod.ext
        (LMod.ext fun i => by fin_cases i <;> simp [lmod_add_v])
        (LMod.ext fun i => by (fin_cases i <;> simp [lmod_add_v]); ring)
      map_smul' := fun _ _ => Prod.ext
        (LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct])
        (LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct]) }
  have hfp : IsMinimalProjPresentation f p :=
    ⟨⟨fin_prod (hF 1) (hF 0), proj_prod hP₁ hP₀,
        fun y => ⟨(⟨![y.v 1, y.v 0]⟩, ⟨![y.v 2, 0, 0]⟩),
          LMod.ext (fin3 (add_zero _) rfl rfl)⟩,
        isSuperfluous_mono (fun z hz => by
          have hz' : z = (z.1, 0) + (0, z.2) := Prod.ext (add_zero _).symm (zero_add _).symm
          rw [hz']
          exact Submodule.add_mem _
            (map_radSubL (LinearMap.inl (TriA K) (M1 K) (M0 K)) (m_mem_radSubL 1 z.1
              (congrArg (fun y : M5 K => y.v 1) hz)))
            (map_radSubL (LinearMap.inr (TriA K) (M1 K) (M0 K)) (m_mem_radSubL 0 z.2
              (congrArg (fun y : M5 K => y.v 2) hz))))
          (isSuperfluous_radSubL K _)⟩,
      fin_prod (hF 2) (hF 1), proj_prod hP₂ hP₁,
      by ext z; constructor
         · rintro ⟨w, rfl⟩; exact LMod.ext (fin3 (add_neg_cancel _) rfl rfl)
         · intro hz
           have h1 : z.1.v 0 = 0 := congrArg (fun y : M5 K => y.v 1) hz
           have h2 : z.2.v 0 = 0 := congrArg (fun y : M5 K => y.v 2) hz
           have h0 : z.1.v 1 + z.2.v 2 = 0 := congrArg (fun y : M5 K => y.v 0) hz
           refine ⟨(⟨![z.1.v 1]⟩, ⟨![z.2.v 1, 0]⟩), Prod.ext
             (LMod.ext fun i => by fin_cases i <;> simp [f, h1])
             (LMod.ext (fin3 h2.symm rfl (eq_neg_of_add_eq_zero_right h0).symm))⟩,
      isSuperfluous_mono (fun z hz => by
        have hz' : z = (z.1, 0) + (0, z.2) := Prod.ext (add_zero _).symm (zero_add _).symm
        rw [hz']
        exact Submodule.add_mem _
          (map_radSubL (LinearMap.inl (TriA K) (M2 K) (M1 K)) (m_mem_radSubL 2 z.1
            (congrArg (fun w : M1 K × M0 K => w.1.v 1) hz)))
          (map_radSubL (LinearMap.inr (TriA K) (M2 K) (M1 K)) (m_mem_radSubL 1 z.2
            (congrArg (fun w : M1 K × M0 K => w.2.v 1) hz))))
        (isSuperfluous_radSubL K _)⟩
  let eP₁ : (M2 K × M1 K →ₗ[TriA K] TriA K) ≃ₗ[(TriA K)ᵐᵒᵖ] (N2 K × N1 K) :=
    dualProdEquiv.trans ((homMEquivN K 2).prodCongr (homMEquivN K 1))
  let pair : M0 K →ₗ[K] Module.Dual K (N2 K × N1 K) :=
    { toFun := fun x =>
        { toFun := fun wt =>
            x.v 2 * wt.1.v 0 + x.v 0 * (wt.1.v 2 + wt.2.v 1) + x.v 1 * wt.2.v 0
          map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, nat_add_v]; ring
          map_smul' := fun _ _ => by
            simp only [Prod.smul_fst, Prod.smul_snd, nat_ksmul_v, RingHom.id_apply,
              smul_eq_mul]; ring }
      map_add' := fun x y => LinearMap.ext fun uw => by
        change (x.v 2 + y.v 2) * uw.1.v 0 + (x.v 0 + y.v 0) * (uw.1.v 2 + uw.2.v 1) + (x.v 1 +
          y.v 1) * uw.2.v 0 = (x.v 2 * uw.1.v 0 + x.v 0 * (uw.1.v 2 + uw.2.v 1) +
          x.v 1 * uw.2.v 0) + (y.v 2 * uw.1.v 0 + y.v 0 * (uw.1.v 2 + uw.2.v 1) +
          y.v 1 * uw.2.v 0); ring
      map_smul' := fun c x => LinearMap.ext fun uw => by
        change (c * x.v 2) * uw.1.v 0 + (c * x.v 0) * (uw.1.v 2 + uw.2.v 1) +
          (c * x.v 1) * uw.2.v 0 = c * (x.v 2 * uw.1.v 0 + x.v 0 * (uw.1.v 2 + uw.2.v 1) +
          x.v 1 * uw.2.v 0); ring }
  have heval : ∀ φ : M1 K × M0 K →ₗ[TriA K] TriA K,
      eP₁ (φ.comp f) =
        (⟨![0, (φ (⟨![1, 0]⟩, 0)).val 1, -(φ (0, ⟨![1, 0, 0]⟩)).val 0]⟩,
         ⟨![0, (φ (0, ⟨![1, 0, 0]⟩)).val 0]⟩) := fun φ => by
    have h1 : φ (f (⟨![1]⟩, 0)) =
        triAE 4 * φ (⟨![1, 0]⟩, 0) - triAE 5 * φ (0, ⟨![1, 0, 0]⟩) := by
      have hspl : f (⟨![1]⟩, 0) =
          triAE (K := K) 4 • ((⟨![1, 0]⟩ : M1 K), (0 : M0 K)) -
            triAE (K := K) 5 • ((0 : M1 K), (⟨![1, 0, 0]⟩ : M0 K)) :=
        Prod.ext (LMod.ext fun i => by
            change (f (⟨![1]⟩, 0)).1.v i =
              (triAE 4 • (⟨![1, 0]⟩ : M1 K)).v i - (triAE 5 • (0 : M1 K)).v i
            fin_cases i <;> simp [f, triAE, mat_smul_v, lmodAct, lmod_zero_v])
          (LMod.ext (fin3
            (by change (0 : K) = (triAE 4 • (0 : M0 K)).v 0 - (triAE 5 • (⟨![1, 0, 0]⟩ : M0 K)).v 0
                simp [triAE, mat_smul_v, lmodAct, lmod_zero_v])
            (by change (0 : K) = (triAE 4 • (0 : M0 K)).v 1 - (triAE 5 • (⟨![1, 0, 0]⟩ : M0 K)).v 1
                simp [triAE, mat_smul_v, lmodAct, lmod_zero_v])
            (by change (-1 : K) = (triAE 4 • (0 : M0 K)).v 2 - (triAE 5 • (⟨![1, 0, 0]⟩ : M0 K)).v 2
                simp [triAE, mat_smul_v, lmodAct, lmod_zero_v])))
      rw [hspl, map_sub, map_smul, map_smul]; rfl
    have h2 : φ (f (0, ⟨![1, 0]⟩)) = triAE 3 * φ (0, ⟨![1, 0, 0]⟩) := by
      have hspl : f (0, ⟨![1, 0]⟩) =
          triAE (K := K) 3 • ((0 : M1 K), (⟨![1, 0, 0]⟩ : M0 K)) :=
        Prod.ext (by change (⟨![0, 0]⟩ : M1 K) = triAE 3 • 0
                     rw [smul_zero]; exact LMod.ext fun i => by fin_cases i <;> rfl)
          (LMod.ext (fin3 (by simp [f, triAE, mat_smul_v, lmodAct])
            (by simp [f, triAE, mat_smul_v, lmodAct])
            (by simp [f, triAE, mat_smul_v, lmodAct, lmod_zero_v])))
      rw [hspl, map_smul]; rfl
    exact Prod.ext
      (NAt.ext fun i => by
        fin_cases i <;>
          (change (φ (f (⟨![1]⟩, 0))).val _ = _; rw [h1]
           simp [triAE, triA_mul_val, triAMul,
             show ∀ a b : TriA K, ∀ k, (a - b).val k = a.val k - b.val k from
               fun _ _ _ => rfl]))
      (NAt.ext fun i => by
        fin_cases i <;>
          (change (φ (f (0, ⟨![1, 0]⟩))).val _ = _; rw [h2]
           simp [triAE, triA_mul_val, triAMul]))
  refine ⟨M2 K × M1 K, M1 K × M0 K, inferInstance, inferInstance, inferInstance, inferInstance,
    f, p, M0 K, inferInstance, inferInstance, inferInstance, hfp, m_inAdd_MPre K 0,
    mkDualViaCoker (fun r z => Prod.ext (nat_compat 2 r z.1) (nat_compat 1 r z.2))
      f eP₁ pair ?_ ?_ ?_ ?_⟩
  · intro x y hxy
    exact LMod.ext (fin3
      (by simpa [pair, nat_zero_v] using LinearMap.congr_fun hxy (0, ⟨![0, 1]⟩))
      (by simpa [pair, nat_zero_v] using LinearMap.congr_fun hxy (0, ⟨![1, 0]⟩))
      (by simpa [pair, nat_zero_v] using LinearMap.congr_fun hxy (⟨![1, 0, 0]⟩, 0)))
  · intro y φ; rw [heval φ]; simp [pair]
  · intro ψ hψ
    have hb : ψ (⟨![0, 1, 0]⟩, 0) = 0 := by
      let φ₁ := ((homMEquivN K 1).symm ⟨![1, 0]⟩).comp (LinearMap.fst _ (M1 K) (M0 K))
      have h := hψ φ₁; rw [heval] at h
      have hv : (φ₁ (⟨![1, 0]⟩, 0)).val 1 = 1 :=
        congrArg (fun z : N1 K => z.v 0) ((homMEquivN K 1).apply_symm_apply ⟨![1, 0]⟩)
      have hv0 : (φ₁ (0, ⟨![1, 0, 0]⟩)).val 0 = 0 :=
        congrArg (fun z : TriA K => z.val 0) ((homMEquivN K 1).symm ⟨![1, 0]⟩).map_zero
      rw [hv, hv0, neg_zero, show (⟨![0, 0]⟩ : N1 K) = 0 from
        NAt.ext fun i => by fin_cases i <;> rfl] at h
      exact h
    have hc : ψ (⟨![0, 0, 1]⟩, 0) = ψ (0, ⟨![0, 1]⟩) := by
      let φ₀ := ((homMEquivN K 0).symm ⟨![1]⟩).comp (LinearMap.snd _ (M1 K) (M0 K))
      have h := hψ φ₀; rw [heval] at h
      have hv : (φ₀ (0, ⟨![1, 0, 0]⟩)).val 0 = 1 :=
        congrArg (fun z : N0 K => z.v 0) ((homMEquivN K 0).apply_symm_apply ⟨![1]⟩)
      have hv1 : (φ₀ (⟨![1, 0]⟩, 0)).val 1 = 0 :=
        congrArg (fun z : TriA K => z.val 1) ((homMEquivN K 0).symm ⟨![1]⟩).map_zero
      rw [hv, hv1, show ((⟨![0, 0, -1]⟩ : N2 K), (⟨![0, 1]⟩ : N1 K)) =
        (0, ⟨![0, 1]⟩) - (⟨![0, 0, 1]⟩, 0) from Prod.ext
          (NAt.ext (fin3 (sub_zero (0 : K)).symm (sub_zero (0 : K)).symm (zero_sub (1 : K)).symm))
          (sub_zero _).symm, map_sub] at h
      exact (sub_eq_zero.mp h).symm
    refine ⟨⟨![ψ (0, ⟨![0, 1]⟩), ψ (0, ⟨![1, 0]⟩), ψ (⟨![1, 0, 0]⟩, 0)]⟩,
      LinearMap.ext fun wt => ?_⟩
    have hwt : wt = wt.1.v 0 • ((⟨![1, 0, 0]⟩ : N2 K), (0 : N1 K)) +
        wt.1.v 1 • (⟨![0, 1, 0]⟩, 0) + wt.1.v 2 • (⟨![0, 0, 1]⟩, 0) +
        wt.2.v 0 • (0, ⟨![1, 0]⟩) + wt.2.v 1 • (0, ⟨![0, 1]⟩) :=
      Prod.ext (NAt.ext (fin3 (by simp [nat_add_v, nat_ksmul_v])
          (by simp [nat_add_v, nat_ksmul_v])
          (by simp [nat_add_v, nat_ksmul_v])))
        (NAt.ext fun i => by fin_cases i <;> simp [nat_add_v, nat_ksmul_v])
    conv_rhs => rw [hwt]
    simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul, hb, hc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · intro a y wt
    simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, mat_smul_v, lmodAct,
      Prod.smul_fst, Prod.smul_snd, nat_smul_v, rmodAct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma tau1_M6 (K : Type) [Field K] : HasGoodTau1 K (M6 K) := by
  obtain ⟨hP₀, hP₁, hP₂⟩ := m_proj K
  have hF := m_finA K
  let p : M0 K × M1 K →ₗ[TriA K] M6 K :=
    { toFun := fun z => ⟨![z.1.v 0, z.1.v 1, z.1.v 2 + z.2.v 1, z.2.v 0]⟩
      map_add' := fun _ _ => LMod.ext fun i => by (fin_cases i <;> simp [lmod_add_v]); ring
      map_smul' := fun _ _ => LMod.ext fun i => by
        (fin_cases i <;> simp [mat_smul_v, lmodAct]); ring }
  let f : M2 K →ₗ[TriA K] M0 K × M1 K :=
    { toFun := fun w => (⟨![0, 0, w.v 0]⟩, ⟨![0, -w.v 0]⟩)
      map_add' := fun _ _ => Prod.ext
        (LMod.ext fun i => by fin_cases i <;> simp [lmod_add_v])
        (LMod.ext fun i => by (fin_cases i <;> simp [lmod_add_v]); ring)
      map_smul' := fun _ _ => Prod.ext
        (LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct])
        (LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct]) }
  have hfp : IsMinimalProjPresentation f p :=
    ⟨⟨fin_prod (hF 0) (hF 1), proj_prod hP₀ hP₁,
        fun y => ⟨(⟨![y.v 0, y.v 1, y.v 2]⟩, ⟨![y.v 3, 0]⟩),
          LMod.ext (fin4 rfl rfl (add_zero _) rfl)⟩,
        isSuperfluous_mono (fun z hz => by
          rw [show z = (z.1, 0) + (0, z.2) from Prod.ext (add_zero _).symm (zero_add _).symm]
          exact Submodule.add_mem _
            (map_radSubL (LinearMap.inl (TriA K) (M0 K) (M1 K)) (m_mem_radSubL 0 z.1
              (congrArg (fun y : M6 K => y.v 0) hz)))
            (map_radSubL (LinearMap.inr (TriA K) (M0 K) (M1 K)) (m_mem_radSubL 1 z.2
              (congrArg (fun y : M6 K => y.v 3) hz))))
          (isSuperfluous_radSubL K _)⟩,
      hF 2, hP₂,
      by ext z; constructor
         · rintro ⟨w, rfl⟩; exact LMod.ext (fin4 rfl rfl (add_neg_cancel _) rfl)
         · intro hz
           have h0 : z.1.v 0 = 0 := congrArg (fun y : M6 K => y.v 0) hz
           have h1 : z.1.v 1 = 0 := congrArg (fun y : M6 K => y.v 1) hz
           have h3 : z.2.v 0 = 0 := congrArg (fun y : M6 K => y.v 3) hz
           have h2 : z.1.v 2 + z.2.v 1 = 0 := congrArg (fun y : M6 K => y.v 2) hz
           exact ⟨⟨![z.1.v 2]⟩, Prod.ext (LMod.ext (fin3 h0.symm h1.symm rfl))
             (LMod.ext fun i => by fin_cases i; exacts [h3.symm,
               (eq_neg_of_add_eq_zero_right h2).symm])⟩,
      isSuperfluous_mono (fun w hw => m_mem_radSubL 2 w
        (congrArg (fun z : M0 K × M1 K => z.1.v 2) hw)) (isSuperfluous_radSubL K _)⟩
  let pair : M2 K →ₗ[K] Module.Dual K (N2 K) :=
    { toFun := fun x =>
        { toFun := fun w => x.v 0 * w.v 0
          map_add' := fun _ _ => by simp only [nat_add_v]; ring
          map_smul' := fun _ _ => by simp only [nat_ksmul_v, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun x y => LinearMap.ext fun uw => by
        change (x.v 0 + y.v 0) * uw.v 0 = (x.v 0 * uw.v 0) + (y.v 0 * uw.v 0); ring
      map_smul' := fun c x => LinearMap.ext fun uw => by
        change (c * x.v 0) * uw.v 0 = c * (x.v 0 * uw.v 0); ring }
  have heval : ∀ φ : M0 K × M1 K →ₗ[TriA K] TriA K,
      homMEquivN K 2 (φ.comp f) =
        ⟨![0, -(φ (0, ⟨![1, 0]⟩)).val 1, (φ (⟨![1, 0, 0]⟩, 0)).val 0]⟩ := fun φ => by
    have h1 : φ (f ⟨![1]⟩) =
        triAE 5 * φ (⟨![1, 0, 0]⟩, 0) - triAE 4 * φ (0, ⟨![1, 0]⟩) := by
      have hspl : f ⟨![1]⟩ =
          triAE (K := K) 5 • ((⟨![1, 0, 0]⟩ : M0 K), (0 : M1 K)) -
            triAE (K := K) 4 • ((0 : M0 K), (⟨![1, 0]⟩ : M1 K)) :=
        Prod.ext
          (LMod.ext (fin3
            (by change (0 : K) = (triAE 5 • (⟨![1, 0, 0]⟩ : M0 K)).v 0 - (triAE 4 • (0 : M0 K)).v 0
                simp [triAE, mat_smul_v, lmodAct, lmod_zero_v])
            (by change (0 : K) = (triAE 5 • (⟨![1, 0, 0]⟩ : M0 K)).v 1 - (triAE 4 • (0 : M0 K)).v 1
                simp [triAE, mat_smul_v, lmodAct, lmod_zero_v])
            (by change (1 : K) = (triAE 5 • (⟨![1, 0, 0]⟩ : M0 K)).v 2 - (triAE 4 • (0 : M0 K)).v 2
                simp [triAE, mat_smul_v, lmodAct, lmod_zero_v])))
          (LMod.ext fun i => by
            change (f ⟨![1]⟩).2.v i =
              (triAE 5 • (0 : M1 K)).v i - (triAE 4 • (⟨![1, 0]⟩ : M1 K)).v i
            fin_cases i <;> simp [f, triAE, mat_smul_v, lmodAct, lmod_zero_v])
      rw [hspl, map_sub, map_smul, map_smul]; rfl
    exact NAt.ext fun i => by
      fin_cases i <;>
        (change (φ (f ⟨![1]⟩)).val _ = _; rw [h1]
         simp [triAE, triA_mul_val, triAMul,
           show ∀ a b : TriA K, ∀ k, (a - b).val k = a.val k - b.val k from
             fun _ _ _ => rfl])
  refine ⟨M2 K, M0 K × M1 K, inferInstance, inferInstance, inferInstance, inferInstance,
    f, p, M2 K, inferInstance, inferInstance, inferInstance, hfp, m_inAdd_MPre K 2,
    mkDualViaCoker (nat_compat 2) f (homMEquivN K 2) pair ?_ ?_ ?_ ?_⟩
  · intro x y hxy
    exact LMod.ext fun i => by
      fin_cases i; simpa [pair] using LinearMap.congr_fun hxy ⟨![1, 0, 0]⟩
  · intro y φ; rw [heval φ]; simp [pair]
  · intro ψ hψ
    have h1 : ψ ⟨![0, 1, 0]⟩ = 0 := by
      let φ₁ := ((homMEquivN K 1).symm ⟨![-1, 0]⟩).comp (LinearMap.snd _ (M0 K) (M1 K))
      have h := hψ φ₁; rw [heval] at h
      have hv : (φ₁ (0, ⟨![1, 0]⟩)).val 1 = -1 :=
        congrArg (fun z : N1 K => z.v 0) ((homMEquivN K 1).apply_symm_apply ⟨![-1, 0]⟩)
      have hv0 : (φ₁ (⟨![1, 0, 0]⟩, 0)).val 0 = 0 :=
        congrArg (fun z : TriA K => z.val 0) ((homMEquivN K 1).symm ⟨![-1, 0]⟩).map_zero
      rwa [hv, neg_neg, hv0] at h
    have h2 : ψ ⟨![0, 0, 1]⟩ = 0 := by
      let φ₀ := ((homMEquivN K 0).symm ⟨![1]⟩).comp (LinearMap.fst _ (M0 K) (M1 K))
      have h := hψ φ₀; rw [heval] at h
      have hv : (φ₀ (⟨![1, 0, 0]⟩, 0)).val 0 = 1 :=
        congrArg (fun z : N0 K => z.v 0) ((homMEquivN K 0).apply_symm_apply ⟨![1]⟩)
      have hv1 : (φ₀ (0, ⟨![1, 0]⟩)).val 1 = 0 :=
        congrArg (fun z : TriA K => z.val 1) ((homMEquivN K 0).symm ⟨![1]⟩).map_zero
      rwa [hv, hv1, neg_zero] at h
    refine ⟨⟨![ψ ⟨![1, 0, 0]⟩]⟩, LinearMap.ext fun w => ?_⟩
    have hw : w = w.v 0 • (⟨![1, 0, 0]⟩ : N2 K) + w.v 1 • ⟨![0, 1, 0]⟩ +
        w.v 2 • ⟨![0, 0, 1]⟩ :=
      NAt.ext (fin3 (by simp [nat_add_v, nat_ksmul_v]) (by simp [nat_add_v, nat_ksmul_v])
        (by simp [nat_add_v, nat_ksmul_v]))
    conv_rhs => rw [hw]
    simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul, h1, h2,
      Matrix.cons_val_zero]; ring
  · intro a y w
    simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, mat_smul_v, lmodAct, nat_smul_v, rmodAct,
      Matrix.cons_val_zero]; ring

private lemma tau1_MAt (K : Type) [Field K] (t : Fin 7) : HasGoodTau1 K (MAt K t) := by
  obtain ⟨hP₀, hP₁, hP₂⟩ := m_proj K
  have hF := m_finA K
  have hprojCase : ∀ (P : Type) [AddCommGroup P] [Module (TriA K) P],
      Module.Finite (TriA K) P → Module.Projective (TriA K) P → HasGoodTau1 K P :=
    fun P _ _ hf hp => by
      let f : PUnit →ₗ[TriA K] P := 0
      have hss : Subsingleton (OpWrap K PUnit P f) :=
        ⟨fun a b => congrArg OpWrap.mk
          (Submodule.Quotient.induction_on _ a.val fun ψ₁ =>
            Submodule.Quotient.induction_on _ b.val fun ψ₂ =>
              congrArg (Submodule.mkQ _) (LinearMap.ext fun u => by
                rw [Subsingleton.elim u 0, map_zero, map_zero]))⟩
      refine ⟨PUnit, P, inferInstance, inferInstance, inferInstance, inferInstance,
        f, LinearMap.id, PUnit, inferInstance, inferInstance, inferInstance,
        minProjPres_proj hf hp, inAdd_subsingleton,
        ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
           map_add' := fun _ _ => (add_zero 0).symm, map_smul' := fun _ _ => (smul_zero _).symm,
           left_inv := fun _ => rfl,
           right_inv := fun φ => LinearMap.ext fun x => by
             change (0 : K) = φ x; rw [hss.elim x 0, map_zero] },
         fun _ _ _ => rfl⟩⟩
  fin_cases t
  · exact hprojCase (M0 K) (hF 0) hP₀
  · exact hprojCase (M1 K) (hF 1) hP₁
  · exact hprojCase (M2 K) (hF 2) hP₂
  · exact tau1_M3 K
  · exact tau1_M4 K
  · exact tau1_M5 K
  · exact tau1_M6 K

/-- Inverse translate `τ_1⁻` infrastructure and explicit computation on all `MAt K t`. -/
private structure DualR (K A C : Type) [Field K] [AddCommGroup C] [Module K C] where
  fn : Module.Dual K C

private instance instAddDualR (K A C : Type) [Field K] [AddCommGroup C] [Module K C] :
    AddCommGroup (DualR K A C) where
  zero := ⟨0⟩
  add x y := ⟨x.fn + y.fn⟩
  neg x := ⟨-x.fn⟩
  sub x y := ⟨x.fn - y.fn⟩
  nsmul n x := ⟨n • x.fn⟩
  zsmul n x := ⟨n • x.fn⟩
  add_assoc _ _ _ := congrArg DualR.mk (add_assoc _ _ _)
  zero_add _ := congrArg DualR.mk (zero_add _)
  add_zero _ := congrArg DualR.mk (add_zero _)
  add_comm _ _ := congrArg DualR.mk (add_comm _ _)
  neg_add_cancel _ := congrArg DualR.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg DualR.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg DualR.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg DualR.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg DualR.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg DualR.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg DualR.mk (SubNegMonoid.zsmul_neg' _ _)

private instance instModKDualR (K A C : Type) [Field K] [AddCommGroup C] [Module K C] :
    Module K (DualR K A C) where
  smul r x := ⟨r • x.fn⟩
  one_smul _ := congrArg DualR.mk (one_smul K _)
  mul_smul r s x := congrArg DualR.mk (mul_smul r s x.fn)
  smul_zero r := congrArg DualR.mk (smul_zero r)
  smul_add r x y := congrArg DualR.mk (smul_add r x.fn y.fn)
  add_smul r s x := congrArg DualR.mk (add_smul r s x.fn)
  zero_smul x := congrArg DualR.mk (zero_smul K x.fn)

private instance instModOpDualR (K A C : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup C] [Module K C] [Module A C] [IsScalarTower K A C] :
    Module Aᵐᵒᵖ (DualR K A C) where
  smul a x :=
    ⟨{ toFun := fun m => x.fn (a.unop • m)
       map_add' := fun m₁ m₂ => by rw [smul_add, map_add]
       map_smul' := fun r m => by
         rw [← algebraMap_smul A r m, smul_smul, ← Algebra.commutes, ← smul_smul,
           algebraMap_smul]; exact x.fn.map_smul r _ }⟩
  one_smul x := congrArg DualR.mk (LinearMap.ext fun m => by
    change x.fn (1 • m) = x.fn m; rw [one_smul])
  mul_smul a b x := congrArg DualR.mk (LinearMap.ext fun m => by
    change x.fn ((b.unop * a.unop) • m) = x.fn (b.unop • (a.unop • m)); rw [mul_smul])
  smul_zero _ := congrArg DualR.mk (LinearMap.ext fun _ => rfl)
  smul_add _ _ _ := congrArg DualR.mk (LinearMap.ext fun _ => rfl)
  add_smul a b x := congrArg DualR.mk (LinearMap.ext fun m => by
    change x.fn ((a.unop + b.unop) • m) = _; rw [add_smul, map_add]; rfl)
  zero_smul x := congrArg DualR.mk (LinearMap.ext fun m => by
    change x.fn (0 • m) = 0; rw [zero_smul, map_zero])

private lemma dualR_compat (K A C : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup C] [Module K C] [Module A C] [IsScalarTower K A C]
    (r : K) (x : DualR K A C) :
    r • x = MulOpposite.op (algebraMap K A r) • x :=
  congrArg DualR.mk (LinearMap.ext fun m => by
    change r * x.fn m = x.fn (algebraMap K A r • m)
    rw [algebraMap_smul, map_smul, smul_eq_mul])

private lemma dualR_isDual (K A C : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup C] [Module K C] [Module A C] [IsScalarTower K A C] :
    IsKLinearDualRight K A C (DualR K A C) :=
  ⟨{ toFun := DualR.fn, invFun := DualR.mk, map_add' := fun _ _ => rfl,
     map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl },
   fun _ _ _ => rfl⟩

private noncomputable def dualR_equiv_of_isDual {K A C D : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup C] [Module K C] [Module A C] [IsScalarTower K A C]
    [AddCommGroup D] [Module K D] [Module Aᵐᵒᵖ D] (hD : IsKLinearDualRight K A C D) :
    D ≃ₗ[Aᵐᵒᵖ] DualR K A C := by
  let e := Classical.choose hD
  have he := Classical.choose_spec hD
  exact
    { toFun := fun d => ⟨e d⟩
      invFun := fun x => e.symm x.fn
      map_add' := fun d₁ d₂ => congrArg DualR.mk (e.map_add d₁ d₂)
      map_smul' := fun a d => congrArg DualR.mk (LinearMap.ext fun m => he a.unop d m)
      left_inv := e.symm_apply_apply
      right_inv := fun x => congrArg DualR.mk (e.apply_symm_apply x.fn) }

private def dualR_prodEquiv (K A C₁ C₂ : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup C₁] [Module K C₁] [Module A C₁] [IsScalarTower K A C₁]
    [AddCommGroup C₂] [Module K C₂] [Module A C₂] [IsScalarTower K A C₂] :
    (DualR K A C₁ × DualR K A C₂) ≃ₗ[Aᵐᵒᵖ] DualR K A (C₁ × C₂) where
  toFun z := ⟨z.1.fn.comp (LinearMap.fst K C₁ C₂) + z.2.fn.comp (LinearMap.snd K C₁ C₂)⟩
  invFun x := (⟨x.fn.comp (LinearMap.inl K C₁ C₂)⟩, ⟨x.fn.comp (LinearMap.inr K C₁ C₂)⟩)
  map_add' x y := congrArg DualR.mk (LinearMap.ext fun c => by
    change (x.1.fn c.1 + y.1.fn c.1) + (x.2.fn c.2 + y.2.fn c.2) =
      (x.1.fn c.1 + x.2.fn c.2) + (y.1.fn c.1 + y.2.fn c.2); abel)
  map_smul' _ _ := congrArg DualR.mk (LinearMap.ext fun _ => rfl)
  left_inv _ := Prod.ext (congrArg DualR.mk (LinearMap.ext fun _ => by simp))
    (congrArg DualR.mk (LinearMap.ext fun _ => by simp))
  right_inv x := congrArg DualR.mk (LinearMap.ext fun ⟨c₁, c₂⟩ => by
    change x.fn (c₁, 0) + x.fn (0, c₂) = x.fn (c₁, c₂)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add])

private def dualR_congr (K A : Type) {C₁ C₂ : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup C₁] [Module K C₁] [Module A C₁] [IsScalarTower K A C₁]
    [AddCommGroup C₂] [Module K C₂] [Module A C₂] [IsScalarTower K A C₂]
    (e : C₁ ≃ₗ[A] C₂) : DualR K A C₂ ≃ₗ[Aᵐᵒᵖ] DualR K A C₁ :=
  let eK : C₁ →ₗ[K] C₂ :=
    { toFun := e, map_add' := e.map_add,
      map_smul' := fun r c => by rw [← algebraMap_smul A r c, e.map_smul, algebraMap_smul]; rfl }
  let eKs : C₂ →ₗ[K] C₁ :=
    { toFun := e.symm, map_add' := e.symm.map_add,
      map_smul' := fun r c => by
        rw [← algebraMap_smul A r c, e.symm.map_smul, algebraMap_smul]; rfl }
  { toFun := fun x => ⟨x.fn.comp eK⟩
    invFun := fun x => ⟨x.fn.comp eKs⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun a x => congrArg DualR.mk (LinearMap.ext fun c =>
      congrArg x.fn (e.map_smul a.unop c).symm)
    left_inv := fun x => congrArg DualR.mk (LinearMap.ext fun c =>
      congrArg x.fn (e.apply_symm_apply c))
    right_inv := fun x => congrArg DualR.mk (LinearMap.ext fun c =>
      congrArg x.fn (e.symm_apply_apply c)) }

private lemma dualR_finOp {K C : Type} [Field K] [AddCommGroup C] [Module K C]
    [Module (TriA K) C] [IsScalarTower K (TriA K) C] (hC : Module.Finite (TriA K) C) :
    Module.Finite (TriA K)ᵐᵒᵖ (DualR K (TriA K) C) := by
  have hKvC := kview_finite K (TriA K) C hC
  have hCk : Module.Finite K C := Module.Finite.equiv
    { toFun := fun x : KView K (TriA K) C => x.val
      invFun := KView.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun r c => algebraMap_smul (TriA K) r c.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨n, eC⟩ := exists_fin_k_equiv K C hCk
  have hDk : Module.Finite K (DualR K (TriA K) C) :=
    Module.Finite.equiv ((LinearEquiv.arrowCongr eC.symm (LinearEquiv.refl K K)).trans
      { toFun := DualR.mk, invFun := DualR.fn, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact finite_op_of_opKView K (TriA K) (DualR K (TriA K) C) (Module.Finite.equiv
    { toFun := fun x : DualR K (TriA K) C => (⟨x⟩ : OpKView K (TriA K) _)
      invFun := OpKView.val
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => congrArg OpKView.mk (dualR_compat K (TriA K) C r x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

private lemma dualR_zero_fn {K A C : Type} [Field K] [AddCommGroup C] [Module K C] :
    (0 : DualR K A C).fn = 0 := rfl

private structure LeftOfOpOp (R T : Type) where
  val : T

private instance instAddLeftOfOpOp (R T : Type) [AddCommGroup T] :
    AddCommGroup (LeftOfOpOp R T) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg LeftOfOpOp.mk (add_assoc _ _ _)
  zero_add _ := congrArg LeftOfOpOp.mk (zero_add _)
  add_zero _ := congrArg LeftOfOpOp.mk (add_zero _)
  add_comm _ _ := congrArg LeftOfOpOp.mk (add_comm _ _)
  neg_add_cancel _ := congrArg LeftOfOpOp.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg LeftOfOpOp.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg LeftOfOpOp.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg LeftOfOpOp.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg LeftOfOpOp.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg LeftOfOpOp.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg LeftOfOpOp.mk (SubNegMonoid.zsmul_neg' _ _)

private instance instModLeftOfOpOp (R T : Type) [Ring R] [AddCommGroup T] [Module Rᵐᵒᵖᵐᵒᵖ T] :
    Module R (LeftOfOpOp R T) where
  smul r x := ⟨MulOpposite.op (MulOpposite.op r) • x.val⟩
  one_smul x := congrArg LeftOfOpOp.mk (one_smul _ x.val)
  mul_smul r s x := congrArg LeftOfOpOp.mk (mul_smul
    (MulOpposite.op (MulOpposite.op r)) (MulOpposite.op (MulOpposite.op s)) x.val)
  smul_zero _ := congrArg LeftOfOpOp.mk (smul_zero _)
  smul_add _ x y := congrArg LeftOfOpOp.mk (smul_add _ x.val y.val)
  add_smul r s x := congrArg LeftOfOpOp.mk (add_smul
    (MulOpposite.op (MulOpposite.op r)) (MulOpposite.op (MulOpposite.op s)) x.val)
  zero_smul x := congrArg LeftOfOpOp.mk (zero_smul _ x.val)

private def leftOfOpOpCongr {R T₁ T₂ : Type} [Ring R]
    [AddCommGroup T₁] [Module Rᵐᵒᵖᵐᵒᵖ T₁] [AddCommGroup T₂] [Module Rᵐᵒᵖᵐᵒᵖ T₂]
    (e : T₁ ≃ₗ[Rᵐᵒᵖᵐᵒᵖ] T₂) : LeftOfOpOp R T₁ ≃ₗ[R] LeftOfOpOp R T₂ where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  map_add' x y := congrArg LeftOfOpOp.mk (e.map_add x.val y.val)
  map_smul' r x := congrArg LeftOfOpOp.mk (by
    dsimp only [RingHom.id_apply]
    exact e.map_smul (MulOpposite.op (MulOpposite.op r)) x.val)
  left_inv x := congrArg LeftOfOpOp.mk (e.symm_apply_apply x.val)
  right_inv y := congrArg LeftOfOpOp.mk (e.apply_symm_apply y.val)

private def HasGoodTau1Inv (K C : Type) [Field K] [AddCommGroup C] [Module K C]
    [Module (TriA K) C] [IsScalarTower K (TriA K) C] : Prop :=
  ∃ (Q₁ Q₀ : Type) (_ : AddCommGroup Q₁) (_ : Module (TriA K)ᵐᵒᵖ Q₁)
    (_ : AddCommGroup Q₀) (_ : Module (TriA K)ᵐᵒᵖ Q₀)
    (g : Q₁ →ₗ[(TriA K)ᵐᵒᵖ] Q₀) (q : Q₀ →ₗ[(TriA K)ᵐᵒᵖ] DualR K (TriA K) C),
    IsMinimalProjPresentation g q ∧
      InAdd (TriA K) (MPre K) (LeftOfOpOp (TriA K) (TrCoker g))

private lemma hasGoodTau1Inv_spec {K C : Type} [Field K] [AddCommGroup C] [Module K C]
    [Module (TriA K) C] [IsScalarTower K (TriA K) C] (h : HasGoodTau1Inv K C) :
    (∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module (TriA K) Y),
      IsTauNInv K (TriA K) 1 C Y ∧ InAdd (TriA K) (MPre K) Y) ∧
    (∀ (Y' : Type) [AddCommGroup Y'] [Module (TriA K) Y'],
      IsTauNInv K (TriA K) 1 C Y' → InAdd (TriA K) (MPre K) Y') := by
  obtain ⟨Q₁, Q₀, _, _, _, _, g, q, hgq, hLin⟩ := h
  refine ⟨⟨LeftOfOpOp (TriA K) (TrCoker g), inferInstance, inferInstance,
    ⟨DualR K (TriA K) C, inferInstance, inferInstance, inferInstance,
      DualR K (TriA K) C, inferInstance, inferInstance,
      dualR_compat K (TriA K) C, dualR_isDual K (TriA K) C,
      ⟨LinearEquiv.refl _ _⟩,
      ⟨Q₁, Q₀, inferInstance, inferInstance, inferInstance, inferInstance, g, q, hgq,
        ⟨{ toFun := fun x => x.val, invFun := LeftOfOpOp.mk,
           left_inv := fun _ => rfl, right_inv := fun _ => rfl,
           map_add' := fun _ _ => rfl },
         fun _ _ => rfl⟩⟩⟩, hLin⟩, ?_⟩
  intro Y' _ _ ⟨DC, _, _, _, Z, _, _, _, hDC, ⟨eZ⟩,
    ⟨R₁, R₀, _, _, _, _, g', q', hg'q', ⟨eY, heY⟩⟩⟩
  let eZD : Z ≃ₗ[(TriA K)ᵐᵒᵖ] DualR K (TriA K) C := eZ.trans (dualR_equiv_of_isDual hDC)
  obtain ⟨α₁, α₀, hcomm⟩ := minProjPres_iso (surjEndoInj_op_of_finK K (TriA K))
    hgq (minProjPres_comp_equiv hg'q' eZD)
  let eL : LeftOfOpOp (TriA K) (TrCoker g) ≃ₗ[TriA K] LeftOfOpOp (TriA K) (TrCoker g') :=
    leftOfOpOpCongr (trCokerEquivOfIso α₁ α₀ hcomm).symm
  let eY' : LeftOfOpOp (TriA K) (TrCoker g') ≃ₗ[TriA K] Y' :=
    { toFun := fun x => eY.symm x.val
      invFun := fun y => ⟨eY y⟩
      map_add' := fun x y => eY.symm.map_add x.val y.val
      map_smul' := fun r x => eY.injective (by
        rw [eY.apply_symm_apply, heY, eY.apply_symm_apply]; rfl)
      left_inv := fun x => congrArg LeftOfOpOp.mk (eY.apply_symm_apply x.val)
      right_inv := eY.symm_apply_apply }
  exact inAdd_of_equiv (eL.trans eY') hLin

private lemma hasGoodTau1Inv_prod {K C₁ C₂ : Type} [Field K]
    [AddCommGroup C₁] [Module K C₁] [Module (TriA K) C₁] [IsScalarTower K (TriA K) C₁]
    [AddCommGroup C₂] [Module K C₂] [Module (TriA K) C₂] [IsScalarTower K (TriA K) C₂]
    (h₁ : HasGoodTau1Inv K C₁) (h₂ : HasGoodTau1Inv K C₂) :
    HasGoodTau1Inv K (C₁ × C₂) := by
  obtain ⟨Q₁, Q₀, _, _, _, _, g₁, q₁, hg₁, hL₁⟩ := h₁
  obtain ⟨R₁, R₀, _, _, _, _, g₂, q₂, hg₂, hL₂⟩ := h₂
  let eTr := trCokerProdEquiv g₁ g₂
  let eP : (LeftOfOpOp (TriA K) (TrCoker g₁) × LeftOfOpOp (TriA K) (TrCoker g₂)) ≃ₗ[TriA K]
      LeftOfOpOp (TriA K) (TrCoker (g₁.prodMap g₂)) :=
    { toFun := fun z => ⟨eTr.symm (z.1.val, z.2.val)⟩
      invFun := fun x => (⟨(eTr x.val).1⟩, ⟨(eTr x.val).2⟩)
      map_add' := fun z w => congrArg LeftOfOpOp.mk
        (eTr.symm.map_add (z.1.val, z.2.val) (w.1.val, w.2.val))
      map_smul' := fun r z => congrArg LeftOfOpOp.mk
        (eTr.symm.map_smul (MulOpposite.op (MulOpposite.op r)) (z.1.val, z.2.val))
      left_inv := fun z => by
        have h := eTr.apply_symm_apply (z.1.val, z.2.val)
        exact Prod.ext (congrArg LeftOfOpOp.mk (congrArg Prod.fst h))
          (congrArg LeftOfOpOp.mk (congrArg Prod.snd h))
      right_inv := fun x => congrArg LeftOfOpOp.mk (eTr.symm_apply_apply x.val) }
  exact ⟨Q₁ × R₁, Q₀ × R₀, inferInstance, inferInstance, inferInstance, inferInstance,
    g₁.prodMap g₂, (dualR_prodEquiv K (TriA K) C₁ C₂).toLinearMap.comp (q₁.prodMap q₂),
    minProjPres_comp_equiv (minProjPres_prod hg₁ hg₂) (dualR_prodEquiv K (TriA K) C₁ C₂),
    inAdd_of_equiv eP (inAdd_prod hL₁ hL₂)⟩

private structure KerWrap (K A S C : Type) [Ring A] [AddCommGroup S] [Module A S]
    [AddCommGroup C] [Module A C] (q : S →ₗ[A] C) where
  val : S
  prop : q val = 0

private lemma KerWrap.ext {K A S C : Type} [Ring A] [AddCommGroup S] [Module A S]
    [AddCommGroup C] [Module A C] {q : S →ₗ[A] C} {x y : KerWrap K A S C q}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance instAddKerWrap (K A S C : Type) [Ring A] [AddCommGroup S] [Module A S]
    [AddCommGroup C] [Module A C] (q : S →ₗ[A] C) : AddCommGroup (KerWrap K A S C q) where
  zero := ⟨0, q.map_zero⟩
  add x y := ⟨x.val + y.val, by rw [map_add, x.prop, y.prop, add_zero]⟩
  neg x := ⟨-x.val, by rw [map_neg, x.prop, neg_zero]⟩
  sub x y := ⟨x.val - y.val, by rw [map_sub, x.prop, y.prop, sub_zero]⟩
  nsmul n x := ⟨n • x.val, by rw [map_nsmul, x.prop, nsmul_zero]⟩
  zsmul n x := ⟨n • x.val, by rw [map_zsmul, x.prop, zsmul_zero]⟩
  add_assoc _ _ _ := KerWrap.ext (add_assoc _ _ _)
  zero_add _ := KerWrap.ext (zero_add _)
  add_zero _ := KerWrap.ext (add_zero _)
  add_comm _ _ := KerWrap.ext (add_comm _ _)
  neg_add_cancel _ := KerWrap.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := KerWrap.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := KerWrap.ext (zero_nsmul _)
  nsmul_succ _ _ := KerWrap.ext (succ_nsmul _ _)
  zsmul_zero' _ := KerWrap.ext (zero_zsmul _)
  zsmul_succ' _ _ := KerWrap.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := KerWrap.ext (SubNegMonoid.zsmul_neg' _ _)

private instance instModAKerWrap (K A S C : Type) [Ring A] [AddCommGroup S] [Module A S]
    [AddCommGroup C] [Module A C] (q : S →ₗ[A] C) : Module A (KerWrap K A S C q) where
  smul a x := ⟨a • x.val, by rw [map_smul, x.prop, smul_zero]⟩
  one_smul _ := KerWrap.ext (one_smul A _)
  mul_smul a b x := KerWrap.ext (mul_smul a b x.val)
  smul_zero a := KerWrap.ext (smul_zero a)
  smul_add a x y := KerWrap.ext (smul_add a x.val y.val)
  add_smul a b x := KerWrap.ext (add_smul a b x.val)
  zero_smul x := KerWrap.ext (zero_smul A x.val)

private instance instModKKerWrap (K A S C : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup S] [Module K S] [Module A S] [IsScalarTower K A S]
    [AddCommGroup C] [Module A C] (q : S →ₗ[A] C) : Module K (KerWrap K A S C q) where
  smul r x := ⟨r • x.val, by rw [← algebraMap_smul A r x.val, map_smul, x.prop, smul_zero]⟩
  one_smul _ := KerWrap.ext (one_smul K _)
  mul_smul r s x := KerWrap.ext (mul_smul r s x.val)
  smul_zero r := KerWrap.ext (smul_zero r)
  smul_add r x y := KerWrap.ext (smul_add r x.val y.val)
  add_smul r s x := KerWrap.ext (add_smul r s x.val)
  zero_smul x := KerWrap.ext (zero_smul K x.val)

private instance instTowerKerWrap (K A S C : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup S] [Module K S] [Module A S] [IsScalarTower K A S]
    [AddCommGroup C] [Module A C] (q : S →ₗ[A] C) :
    IsScalarTower K A (KerWrap K A S C q) :=
  ⟨fun r a x => KerWrap.ext (smul_assoc r a x.val)⟩

private lemma hasGoodTau1Inv_summand {K S C : Type} [Field K]
    [AddCommGroup S] [Module K S] [Module (TriA K) S] [IsScalarTower K (TriA K) S]
    [AddCommGroup C] [Module K C] [Module (TriA K) C] [IsScalarTower K (TriA K) C]
    (hSf : Module.Finite (TriA K) S) (hS : HasGoodTau1Inv K S)
    (i : C →ₗ[TriA K] S) (q : S →ₗ[TriA K] C) (hqi : q.comp i = LinearMap.id) :
    HasGoodTau1Inv K C := by
  have hCf : Module.Finite (TriA K) C :=
    Module.Finite.of_surjective q fun c => ⟨i c, LinearMap.congr_fun hqi c⟩
  let D := KerWrap K (TriA K) S C q
  have hDf : Module.Finite (TriA K) D := by
    have := finite_sub_of_finK (K := K) hSf (LinearMap.ker q)
    exact Module.Finite.equiv
      { toFun := fun x : LinearMap.ker q => (⟨x.1, x.2⟩ : D)
        invFun := fun y => ⟨y.val, y.prop⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eCD : (C × D) ≃ₗ[TriA K] S :=
    { toFun := fun z => i z.1 + z.2.val
      invFun := fun s => (q s, ⟨s - i (q s), by
        rw [map_sub, show q (i (q s)) = q s from LinearMap.congr_fun hqi (q s), sub_self]⟩)
      map_add' := fun z w => by
        change i (z.1 + w.1) + (z.2.val + w.2.val) = (i z.1 + z.2.val) + (i w.1 + w.2.val)
        rw [map_add]; abel
      map_smul' := fun r z => by
        change i (r • z.1) + r • z.2.val = r • (i z.1 + z.2.val); rw [map_smul, smul_add]
      left_inv := fun ⟨c, d⟩ => by
        have hqc : q (i c + d.val) = c := by
          rw [map_add, show q (i c) = c from LinearMap.congr_fun hqi c, d.prop, add_zero]
        exact Prod.ext hqc (KerWrap.ext (by dsimp only; rw [hqc, add_sub_cancel_left]))
      right_inv := fun s => add_sub_cancel (i (q s)) s }
  obtain ⟨Q₁, Q₀, _, _, _, _, gC, qC, hgC⟩ := exists_minProjPres_right (dualR_finOp hCf)
  obtain ⟨R₁, R₀, _, _, _, _, gD, qD, hgD⟩ := exists_minProjPres_right (dualR_finOp hDf)
  obtain ⟨U₁, U₀, _, _, _, _, gS, qS, hgS, hLS⟩ := hS
  let eD : (DualR K (TriA K) C × DualR K (TriA K) D) ≃ₗ[(TriA K)ᵐᵒᵖ] DualR K (TriA K) S :=
    (dualR_prodEquiv K (TriA K) C D).trans (dualR_congr K (TriA K) eCD.symm)
  obtain ⟨α₁, α₀, hcomm⟩ := minProjPres_iso (surjEndoInj_op_of_finK K (TriA K))
    (minProjPres_comp_equiv (minProjPres_prod hgC hgD) eD) hgS
  let eTr := (trCokerEquivOfIso α₁ α₀ hcomm).trans (trCokerProdEquiv gC gD)
  let eL : LeftOfOpOp (TriA K) (TrCoker gS) ≃ₗ[TriA K]
      (LeftOfOpOp (TriA K) (TrCoker gC) × LeftOfOpOp (TriA K) (TrCoker gD)) :=
    { toFun := fun x => (⟨(eTr x.val).1⟩, ⟨(eTr x.val).2⟩)
      invFun := fun z => ⟨eTr.symm (z.1.val, z.2.val)⟩
      map_add' := fun x y => Prod.ext
        (congrArg LeftOfOpOp.mk (congrArg Prod.fst (eTr.map_add x.val y.val)))
        (congrArg LeftOfOpOp.mk (congrArg Prod.snd (eTr.map_add x.val y.val)))
      map_smul' := fun r x => Prod.ext
        (congrArg LeftOfOpOp.mk (congrArg Prod.fst
          (eTr.map_smul (MulOpposite.op (MulOpposite.op r)) x.val)))
        (congrArg LeftOfOpOp.mk (congrArg Prod.snd
          (eTr.map_smul (MulOpposite.op (MulOpposite.op r)) x.val)))
      left_inv := fun x => congrArg LeftOfOpOp.mk (eTr.symm_apply_apply x.val)
      right_inv := fun z => by
        change (LeftOfOpOp.mk (eTr (eTr.symm (z.1.val, z.2.val))).1,
          LeftOfOpOp.mk (eTr (eTr.symm (z.1.val, z.2.val))).2) = z
        rw [eTr.apply_symm_apply] }
  exact ⟨Q₁, Q₀, inferInstance, inferInstance, inferInstance, inferInstance, gC, qC, hgC,
    inAdd_of_split (LinearMap.inl _ _ _) (LinearMap.fst _ _ _) (LinearMap.ext fun _ => rfl)
      (inAdd_of_equiv eL hLS)⟩

private def homNEquivM (K : Type) [Field K] :
    ∀ j : Fin 3,
      LeftOfOpOp (TriA K) (NAt K j →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ) ≃ₗ[TriA K]
        MAt K ⟨j.1, by omega⟩
  | 0 =>
      { toFun := fun φ => ⟨![(φ.val ⟨![1]⟩).unop.val 0, (φ.val ⟨![1]⟩).unop.val 3,
          (φ.val ⟨![1]⟩).unop.val 5]⟩
        invFun := fun x => ⟨nFromGen 0 (MulOpposite.op ⟨![x.v 0, 0, 0, x.v 1, 0, x.v 2]⟩)
          (MulOpposite.unop_injective (TriA.ext fun i => by
            fin_cases i <;> simp [triAVert, triAE, triA_mul_val, triAMul]))⟩
        map_add' := fun _ _ => LMod.ext fun i => by fin_cases i <;> rfl
        map_smul' := fun r φ => LMod.ext fun i => by
          have hv : ∀ k, ((r • φ).val ⟨![1]⟩).unop.val k =
              (triAMul r (φ.val ⟨![1]⟩).unop).val k := fun k => triA_mul_val _ _ k
          fin_cases i
          · exact hv 0
          · exact hv 3
          · exact hv 5
        left_inv := fun φ => congrArg LeftOfOpOp.mk (LinearMap.ext fun y =>
          MulOpposite.unop_injective (by
            have he : (φ.val ⟨![1]⟩).unop * triAE 0 = (φ.val ⟨![1]⟩).unop := by
              have h1 := φ.val.map_smul (MulOpposite.op (triAE 0)) ⟨![1]⟩
              rw [show MulOpposite.op (triAE 0) • (⟨![1]⟩ : N0 K) = ⟨![1]⟩ from
                NAt.ext fun k => by fin_cases k; simp [triAE, nat_smul_v, rmodAct]] at h1
              exact congrArg MulOpposite.unop h1.symm
            have hy : (φ.val y).unop = (φ.val ⟨![1]⟩).unop * ⟨![y.v 0, 0, 0, 0, 0, 0]⟩ := by
              have h1 := φ.val.map_smul (MulOpposite.op (⟨![y.v 0, 0, 0, 0, 0, 0]⟩ : TriA K)) ⟨![1]⟩
              rw [show MulOpposite.op (⟨![y.v 0, 0, 0, 0, 0, 0]⟩ : TriA K) • (⟨![1]⟩ : N0 K) =
                y from
                NAt.ext fun k => by fin_cases k; simp [nat_smul_v, rmodAct]] at h1
              exact congrArg MulOpposite.unop h1
            rw [hy]
            have hi := fun k => congrArg (fun z : TriA K => z.val k) he
            have h1 := hi 1; have h2 := hi 2; have h4 := hi 4
            simp [triAE, triA_mul_val, triAMul] at h1 h2 h4
            refine TriA.ext fun i => ?_
            change ((⟨![(φ.val ⟨![1]⟩).unop.val 0, 0, 0, (φ.val ⟨![1]⟩).unop.val 3, 0,
              (φ.val ⟨![1]⟩).unop.val 5]⟩ : TriA K) * ⟨![y.v 0, 0, 0, 0, 0, 0]⟩).val i = _
            fin_cases i <;> simp [triA_mul_val, triAMul, ← h1, ← h2, ← h4]))
        right_inv := fun x => LMod.ext (fin3
          ((triA_mul_val _ _ 0).trans (mul_one _))
          ((triA_mul_val _ _ 3).trans (by simp [triAMul]))
          ((triA_mul_val _ _ 5).trans (by simp [triAMul]))) }
  | 1 =>
      { toFun := fun φ => ⟨![(φ.val ⟨![1, 0]⟩).unop.val 1, (φ.val ⟨![1, 0]⟩).unop.val 4]⟩
        invFun := fun x => ⟨nFromGen 1 (MulOpposite.op ⟨![0, x.v 0, 0, 0, x.v 1, 0]⟩)
          (MulOpposite.unop_injective (TriA.ext fun i => by
            fin_cases i <;> simp [triAVert, triAE, triA_mul_val, triAMul]))⟩
        map_add' := fun _ _ => LMod.ext fun i => by fin_cases i <;> rfl
        map_smul' := fun r φ => LMod.ext fun i => by
          have hv : ∀ k, ((r • φ).val ⟨![1, 0]⟩).unop.val k =
              (triAMul r (φ.val ⟨![1, 0]⟩).unop).val k := fun k => triA_mul_val _ _ k
          fin_cases i
          · exact hv 1
          · exact hv 4
        left_inv := fun φ => congrArg LeftOfOpOp.mk (LinearMap.ext fun y =>
          MulOpposite.unop_injective (by
            have he : (φ.val ⟨![1, 0]⟩).unop * triAE 1 = (φ.val ⟨![1, 0]⟩).unop := by
              have h1 := φ.val.map_smul (MulOpposite.op (triAE 1)) ⟨![1, 0]⟩
              rw [show MulOpposite.op (triAE 1) • (⟨![1, 0]⟩ : N1 K) = ⟨![1, 0]⟩ from
                NAt.ext fun k => by fin_cases k <;> simp [triAE, nat_smul_v, rmodAct]] at h1
              exact congrArg MulOpposite.unop h1.symm
            have hy : (φ.val y).unop = (φ.val ⟨![1, 0]⟩).unop * ⟨![0, y.v 0, 0, y.v 1, 0, 0]⟩ := by
              have h1 := φ.val.map_smul (MulOpposite.op (⟨![0, y.v 0, 0, y.v 1, 0, 0]⟩ : TriA K))
                ⟨![1, 0]⟩
              rw [show MulOpposite.op (⟨![0, y.v 0, 0, y.v 1, 0, 0]⟩ : TriA K) •
                  (⟨![1, 0]⟩ : N1 K) = y from
                NAt.ext fun k => by fin_cases k <;> simp [nat_smul_v, rmodAct]] at h1
              exact congrArg MulOpposite.unop h1
            rw [hy]
            have hi := fun k => congrArg (fun z : TriA K => z.val k) he
            have h0 := hi 0; have h2 := hi 2; have h3 := hi 3; have h5 := hi 5
            simp [triAE, triA_mul_val, triAMul] at h0 h2 h3 h5
            refine TriA.ext fun i => ?_
            change ((⟨![0, (φ.val ⟨![1, 0]⟩).unop.val 1, 0, 0, (φ.val ⟨![1, 0]⟩).unop.val 4,
              0]⟩ : TriA K) * ⟨![0, y.v 0, 0, y.v 1, 0, 0]⟩).val i = _
            fin_cases i <;> simp [triA_mul_val, triAMul, ← h0, ← h2, ← h3, ← h5]))
        right_inv := fun x => LMod.ext fun i => by
          fin_cases i
          · exact (triA_mul_val _ _ 1).trans (mul_one _)
          · exact (triA_mul_val _ _ 4).trans (by simp [triAMul]) }
  | 2 =>
      { toFun := fun φ => ⟨![(φ.val ⟨![1, 0, 0]⟩).unop.val 2]⟩
        invFun := fun x => ⟨nFromGen 2 (MulOpposite.op ⟨![0, 0, x.v 0, 0, 0, 0]⟩)
          (MulOpposite.unop_injective (TriA.ext fun i => by
            fin_cases i <;> simp [triAVert, triAE, triA_mul_val, triAMul]))⟩
        map_add' := fun _ _ => LMod.ext fun i => by fin_cases i; rfl
        map_smul' := fun r φ => LMod.ext fun i => by
          fin_cases i; exact triA_mul_val r (φ.val ⟨![1, 0, 0]⟩).unop 2
        left_inv := fun φ => congrArg LeftOfOpOp.mk (LinearMap.ext fun y =>
          MulOpposite.unop_injective (by
            have he : (φ.val ⟨![1, 0, 0]⟩).unop * triAE 2 = (φ.val ⟨![1, 0, 0]⟩).unop := by
              have h1 := φ.val.map_smul (MulOpposite.op (triAE 2)) ⟨![1, 0, 0]⟩
              rw [show MulOpposite.op (triAE 2) • (⟨![1, 0, 0]⟩ : N2 K) = ⟨![1, 0, 0]⟩ from
                NAt.ext fun k => by fin_cases k <;> simp [triAE, nat_smul_v, rmodAct]] at h1
              exact congrArg MulOpposite.unop h1.symm
            have hy : (φ.val y).unop =
                (φ.val ⟨![1, 0, 0]⟩).unop * ⟨![0, 0, y.v 0, 0, y.v 1, y.v 2]⟩ := by
              have h1 := φ.val.map_smul
                (MulOpposite.op (⟨![0, 0, y.v 0, 0, y.v 1, y.v 2]⟩ : TriA K)) ⟨![1, 0, 0]⟩
              rw [show MulOpposite.op (⟨![0, 0, y.v 0, 0, y.v 1, y.v 2]⟩ : TriA K) •
                  (⟨![1, 0, 0]⟩ : N2 K) = y from
                NAt.ext (fin3 (by simp [nat_smul_v, rmodAct]) (by simp [nat_smul_v, rmodAct])
                  (by simp [nat_smul_v, rmodAct]))] at h1
              exact congrArg MulOpposite.unop h1
            rw [hy]
            have hi := fun k => congrArg (fun z : TriA K => z.val k) he
            have h0 := hi 0; have h1 := hi 1; have h3 := hi 3; have h4 := hi 4; have h5 := hi 5
            simp [triAE, triA_mul_val, triAMul] at h0 h1 h3 h4 h5
            refine TriA.ext fun i => ?_
            change ((⟨![0, 0, (φ.val ⟨![1, 0, 0]⟩).unop.val 2, 0, 0, 0]⟩ : TriA K) *
              ⟨![0, 0, y.v 0, 0, y.v 1, y.v 2]⟩).val i = _
            fin_cases i <;> simp [triA_mul_val, triAMul, ← h0, ← h1, ← h3, ← h4, ← h5]))
        right_inv := fun x => LMod.ext fun i => by
          fin_cases i; change ((⟨![0, 0, x.v 0, 0, 0, 0]⟩ : TriA K) * _).val 2 = _
          simp [triA_mul_val, triAMul] }

private noncomputable def opCokerIso {K Q₁ Q₀ U Y : Type} [Field K]
    [AddCommGroup Q₁] [Module (TriA K)ᵐᵒᵖ Q₁] [AddCommGroup Q₀] [Module (TriA K)ᵐᵒᵖ Q₀]
    [AddCommGroup U] [Module (TriA K) U] [AddCommGroup Y] [Module (TriA K) Y]
    (g : Q₁ →ₗ[(TriA K)ᵐᵒᵖ] Q₀)
    (eQ₁ : LeftOfOpOp (TriA K) (Q₁ →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ) ≃ₗ[TriA K] U)
    (π : U →ₗ[TriA K] Y) (hπs : Function.Surjective π)
    (hker : ∀ ψ : Q₁ →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ,
      π (eQ₁ ⟨ψ⟩) = 0 ↔ ∃ φ : Q₀ →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ, φ.comp g = ψ) :
    LeftOfOpOp (TriA K) (TrCoker g) ≃ₗ[TriA K] Y := by
  let F : LeftOfOpOp (TriA K) (TrCoker g) →ₗ[TriA K] Y :=
    { toFun := fun x =>
        Quotient.liftOn' x.val (fun ψ => π (eQ₁ ⟨ψ⟩)) fun ψ₁ ψ₂ h => by
          have hq : Submodule.Quotient.mk (p := LinearMap.range (dualHomMap g)) ψ₁ =
              Submodule.Quotient.mk ψ₂ := Quotient.sound h
          have hsub : ψ₁ - ψ₂ ∈ LinearMap.range (dualHomMap g) :=
            (Submodule.Quotient.eq _).mp hq
          rcases hsub with ⟨φ, hφ⟩
          change π (eQ₁ ⟨ψ₁⟩) = π (eQ₁ ⟨ψ₂⟩)
          rw [← sub_eq_zero, ← map_sub, ← map_sub]
          exact (hker (ψ₁ - ψ₂)).mpr ⟨φ, hφ⟩
      map_add' := fun ⟨v₁⟩ ⟨v₂⟩ =>
        Submodule.Quotient.induction_on _ v₁ fun ψ₁ =>
          Submodule.Quotient.induction_on _ v₂ fun ψ₂ => by
            change π (eQ₁ (⟨ψ₁⟩ + ⟨ψ₂⟩)) = π (eQ₁ ⟨ψ₁⟩) + π (eQ₁ ⟨ψ₂⟩)
            rw [map_add, map_add]
      map_smul' := fun r ⟨v⟩ =>
        Submodule.Quotient.induction_on _ v fun ψ => by
          change π (eQ₁ (r • ⟨ψ⟩)) = r • π (eQ₁ ⟨ψ⟩)
          rw [map_smul, map_smul] }
  refine LinearEquiv.ofBijective F ⟨fun ⟨v₁⟩ ⟨v₂⟩ =>
    Submodule.Quotient.induction_on _ v₁ fun ψ₁ =>
      Submodule.Quotient.induction_on _ v₂ fun ψ₂ hx => ?_, fun y => ?_⟩
  · have h0 : π (eQ₁ ⟨ψ₁ - ψ₂⟩) = 0 := by
      have hx' : π (eQ₁ ⟨ψ₁⟩) = π (eQ₁ ⟨ψ₂⟩) := hx
      change π (eQ₁ (⟨ψ₁⟩ - ⟨ψ₂⟩)) = 0; rw [map_sub, map_sub, hx', sub_self]
    exact congrArg LeftOfOpOp.mk
      (sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr ((hker _).mp h0)))
  · obtain ⟨u, rfl⟩ := hπs y
    exact ⟨⟨Submodule.mkQ _ (eQ₁.symm u).val⟩, by
      change π (eQ₁ (eQ₁.symm u)) = π u; rw [eQ₁.apply_symm_apply]⟩

private def leftDualProdEquiv {K A B : Type} [Field K]
    [AddCommGroup A] [Module (TriA K)ᵐᵒᵖ A] [AddCommGroup B] [Module (TriA K)ᵐᵒᵖ B] :
    LeftOfOpOp (TriA K) (A × B →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ) ≃ₗ[TriA K]
      (LeftOfOpOp (TriA K) (A →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ) ×
       LeftOfOpOp (TriA K) (B →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ)) where
  toFun ψ := (⟨ψ.val.comp (LinearMap.inl _ A B)⟩, ⟨ψ.val.comp (LinearMap.inr _ A B)⟩)
  invFun p := ⟨p.1.val.comp (LinearMap.fst _ A B) + p.2.val.comp (LinearMap.snd _ A B)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := Prod.ext (congrArg LeftOfOpOp.mk (LinearMap.ext fun _ => rfl))
    (congrArg LeftOfOpOp.mk (LinearMap.ext fun _ => rfl))
  left_inv ψ := congrArg LeftOfOpOp.mk (LinearMap.ext fun ⟨a, b⟩ => by
    change ψ.val (a, 0) + ψ.val (0, b) = ψ.val (a, b)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add])
  right_inv _ := Prod.ext (congrArg LeftOfOpOp.mk (LinearMap.ext fun _ => by simp))
    (congrArg LeftOfOpOp.mk (LinearMap.ext fun _ => by simp))

private def dualR_MAt_coord (K : Type) [Field K] (t : Fin 7) (j : Fin (lmodDim t)) :
    MAt K t :=
  ⟨fun i => if i = j then 1 else 0⟩

private lemma tau1Inv_M0 (K : Type) [Field K] : HasGoodTau1Inv K (M0 K) := by
  obtain ⟨⟨hP₀, hF₀⟩, ⟨hP₁, hF₁⟩, ⟨hP₂, hF₂⟩⟩ := n_proj_fin K
  let q : N1 K × N2 K →ₗ[(TriA K)ᵐᵒᵖ] DualR K (TriA K) (M0 K) :=
    { toFun := fun yw =>
        ⟨{ toFun := fun m => (yw.1.v 1 + yw.2.v 2) * m.v 0 + yw.1.v 0 * m.v 1 + yw.2.v 0 * m.v 2
           map_add' := fun _ _ => by simp only [lmod_add_v]; ring
           map_smul' := fun _ _ => by
             simp only [lmod_ksmul_v, RingHom.id_apply, smul_eq_mul]; ring }⟩
      map_add' := fun a b => congrArg DualR.mk (LinearMap.ext fun m => by
        change ((a.1.v 1 + b.1.v 1) + (a.2.v 2 + b.2.v 2)) * m.v 0 + (a.1.v 0 + b.1.v 0) * m.v 1 +
          (a.2.v 0 + b.2.v 0) * m.v 2 = ((a.1.v 1 + a.2.v 2) * m.v 0 + a.1.v 0 * m.v 1 +
          a.2.v 0 * m.v 2) + ((b.1.v 1 + b.2.v 2) * m.v 0 + b.1.v 0 * m.v 1 + b.2.v 0 * m.v 2)
        ring)
      map_smul' := fun r yw => congrArg DualR.mk (LinearMap.ext fun m => by
        change ((MulOpposite.op r.unop • yw.1).v 1 + (MulOpposite.op r.unop • yw.2).v 2) * m.v 0 +
            (MulOpposite.op r.unop • yw.1).v 0 * m.v 1 +
            (MulOpposite.op r.unop • yw.2).v 0 * m.v 2 =
          (yw.1.v 1 + yw.2.v 2) * (r.unop • m).v 0 + yw.1.v 0 * (r.unop • m).v 1 +
            yw.2.v 0 * (r.unop • m).v 2
        simp only [nat_smul_v, rmodAct, mat_smul_v, lmodAct,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) }
  let g : N0 K × N1 K →ₗ[(TriA K)ᵐᵒᵖ] N1 K × N2 K :=
    { toFun := fun sz => (⟨![0, sz.1.v 0]⟩, ⟨![0, sz.2.v 0, -sz.1.v 0]⟩)
      map_add' := fun _ _ => Prod.ext
        (NAt.ext fun i => by fin_cases i <;> simp [nat_add_v])
        (NAt.ext fun i => by (fin_cases i <;> simp [nat_add_v]); ring)
      map_smul' := fun r sz => Prod.ext
        (NAt.ext fun i => by
          change ![0, (r • sz.1).v 0] i = rmodAct 1 r.unop ![0, sz.1.v 0] i
          fin_cases i <;> simp [rmodAct, show (r • sz.1).v 0 = sz.1.v 0 * r.unop.val 0 from rfl])
        (NAt.ext fun i => by
          change ![0, (r • sz.2).v 0, -(r • sz.1).v 0] i =
            rmodAct 2 r.unop ![0, sz.2.v 0, -sz.1.v 0] i
          fin_cases i <;> simp [rmodAct, show (r • sz.1).v 0 = sz.1.v 0 * r.unop.val 0 from rfl,
            show (r • sz.2).v 0 = sz.2.v 0 * r.unop.val 1 from rfl]) }
  have hgq : IsMinimalProjPresentation g q :=
    ⟨⟨fin_prod hF₁ hF₂, proj_prod hP₁ hP₂,
        fun d => ⟨(⟨![d.fn ⟨![0, 1, 0]⟩, d.fn ⟨![1, 0, 0]⟩]⟩,
            ⟨![d.fn ⟨![0, 0, 1]⟩, 0, 0]⟩),
          congrArg DualR.mk (LinearMap.ext fun m => by
            have hm : m = m.v 0 • (⟨![1, 0, 0]⟩ : M0 K) + m.v 1 • ⟨![0, 1, 0]⟩ +
                m.v 2 • ⟨![0, 0, 1]⟩ :=
              LMod.ext (fin3 (by simp [lmod_add_v, lmod_ksmul_v]) (by simp [lmod_add_v,
                lmod_ksmul_v]) (by simp [lmod_add_v, lmod_ksmul_v]))
            conv_rhs => rw [hm]
            simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)⟩,
        isSuperfluous_mono (fun yw hyw => by
          have ev := fun m => LinearMap.congr_fun (congrArg DualR.fn hyw) m
          rw [show yw = (yw.1, 0) + (0, yw.2) from Prod.ext (add_zero _).symm (zero_add _).symm]
          exact Submodule.add_mem _
            (map_radSubR (LinearMap.inl (TriA K)ᵐᵒᵖ (N1 K) (N2 K)) (n_mem_radSubR 1 yw.1
              (show yw.1.v 0 = 0 by simpa [q, dualR_zero_fn] using
                (ev ⟨![0, 1, 0]⟩ : (q yw).fn ⟨![0, 1, 0]⟩ = 0))))
            (map_radSubR (LinearMap.inr (TriA K)ᵐᵒᵖ (N1 K) (N2 K)) (n_mem_radSubR 2 yw.2
              (show yw.2.v 0 = 0 by simpa [q, dualR_zero_fn] using
                (ev ⟨![0, 0, 1]⟩ : (q yw).fn ⟨![0, 0, 1]⟩ = 0)))))
          (isSuperfluous_radSubR K _)⟩,
      fin_prod hF₀ hF₁, proj_prod hP₀ hP₁,
      by ext yw; constructor
         · rintro ⟨sz, rfl⟩
           exact congrArg DualR.mk (LinearMap.ext fun m => by simp [g])
         · intro hyw
           have ev := fun m => LinearMap.congr_fun (congrArg DualR.fn hyw) m
           have h1 : yw.1.v 0 = 0 := by simpa [q, dualR_zero_fn] using (ev ⟨![0, 1, 0]⟩ :
             (q yw).fn ⟨![0, 1, 0]⟩ = 0)
           have h2 : yw.2.v 0 = 0 := by simpa [q, dualR_zero_fn] using (ev ⟨![0, 0, 1]⟩ :
             (q yw).fn ⟨![0, 0, 1]⟩ = 0)
           have h0 : yw.1.v 1 + yw.2.v 2 = 0 := by simpa [q, dualR_zero_fn] using (ev ⟨![1, 0,
             0]⟩ : (q yw).fn ⟨![1, 0, 0]⟩ = 0)
           exact ⟨(⟨![yw.1.v 1]⟩, ⟨![yw.2.v 1, 0]⟩), Prod.ext
             (NAt.ext fun i => by fin_cases i <;> simp [g, h1])
             (NAt.ext (fin3 h2.symm rfl (eq_neg_of_add_eq_zero_right h0).symm))⟩,
      isSuperfluous_mono (fun sz hsz => by
        rw [show sz = (sz.1, 0) + (0, sz.2) from Prod.ext (add_zero _).symm (zero_add _).symm]
        exact Submodule.add_mem _
          (map_radSubR (LinearMap.inl (TriA K)ᵐᵒᵖ (N0 K) (N1 K)) (n_mem_radSubR 0 sz.1
            (congrArg (fun z : N1 K × N2 K => z.1.v 1) hsz)))
          (map_radSubR (LinearMap.inr (TriA K)ᵐᵒᵖ (N0 K) (N1 K)) (n_mem_radSubR 1 sz.2
            (congrArg (fun z : N1 K × N2 K => z.2.v 1) hsz))))
        (isSuperfluous_radSubR K _)⟩
  let eQ₁ : LeftOfOpOp (TriA K) (N0 K × N1 K →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ) ≃ₗ[TriA K]
      (M0 K × M1 K) :=
    leftDualProdEquiv.trans ((homNEquivM K 0).prodCongr (homNEquivM K 1))
  let π : M0 K × M1 K →ₗ[TriA K] M5 K :=
    { toFun := fun xz => ⟨![xz.1.v 2 + xz.2.v 1, xz.2.v 0, xz.1.v 0]⟩
      map_add' := fun _ _ => LMod.ext fun i => by (fin_cases i <;> simp [lmod_add_v]); ring
      map_smul' := fun _ _ => LMod.ext fun i => by
        (fin_cases i <;> simp [mat_smul_v, lmodAct]); ring }
  have heval : ∀ φ : N1 K × N2 K →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ,
      eQ₁ ⟨φ.comp g⟩ =
        (⟨![0, (φ (⟨![1, 0]⟩, 0)).unop.val 1, -(φ (0, ⟨![1, 0, 0]⟩)).unop.val 2]⟩,
         ⟨![0, (φ (0, ⟨![1, 0, 0]⟩)).unop.val 2]⟩) := fun φ => by
    have h1 : (φ (g (⟨![1]⟩, 0))).unop =
        (φ (⟨![1, 0]⟩, 0)).unop * triAE 3 - (φ (0, ⟨![1, 0, 0]⟩)).unop * triAE 5 := by
      have hspl : g (⟨![1]⟩, 0) =
          MulOpposite.op (triAE (K := K) 3) • ((⟨![1, 0]⟩ : N1 K), (0 : N2 K)) -
            MulOpposite.op (triAE (K := K) 5) • ((0 : N1 K), (⟨![1, 0, 0]⟩ : N2 K)) :=
        Prod.ext
          (NAt.ext fun i => by
            change ![0, (1 : K)] i = (MulOpposite.op (triAE 3) • (⟨![1, 0]⟩ : N1 K)).v i -
              (MulOpposite.op (triAE 5) • (0 : N1 K)).v i
            fin_cases i <;> simp [triAE, nat_smul_v, rmodAct, nat_zero_v])
          (NAt.ext (fin3
            (by change (0 : K) = (MulOpposite.op (triAE 3) • (0 : N2 K)).v 0 -
                  (MulOpposite.op (triAE 5) • (⟨![1, 0, 0]⟩ : N2 K)).v 0
                simp [triAE, nat_smul_v, rmodAct, nat_zero_v])
            (by change (0 : K) = (MulOpposite.op (triAE 3) • (0 : N2 K)).v 1 -
                  (MulOpposite.op (triAE 5) • (⟨![1, 0, 0]⟩ : N2 K)).v 1
                simp [triAE, nat_smul_v, rmodAct, nat_zero_v])
            (by change (-1 : K) = (MulOpposite.op (triAE 3) • (0 : N2 K)).v 2 -
                  (MulOpposite.op (triAE 5) • (⟨![1, 0, 0]⟩ : N2 K)).v 2
                simp [triAE, nat_smul_v, rmodAct, nat_zero_v])))
      rw [hspl, map_sub, map_smul, map_smul]; rfl
    have h2 : (φ (g (0, ⟨![1, 0]⟩))).unop = (φ (0, ⟨![1, 0, 0]⟩)).unop * triAE 4 := by
      have hspl : g (0, ⟨![1, 0]⟩) =
          MulOpposite.op (triAE (K := K) 4) • ((0 : N1 K), (⟨![1, 0, 0]⟩ : N2 K)) :=
        Prod.ext (by change (⟨![0, 0]⟩ : N1 K) = MulOpposite.op (triAE 4) • 0
                     rw [smul_zero]; exact NAt.ext fun i => by fin_cases i <;> rfl)
          (NAt.ext (fin3 (by simp [g, triAE, nat_smul_v, rmodAct])
            (by simp [g, triAE, nat_smul_v, rmodAct])
            (by simp [g, triAE, nat_smul_v, rmodAct, nat_zero_v])))
      rw [hspl, map_smul]; rfl
    exact Prod.ext
      (LMod.ext (fin3
        (by have hs : ∀ a b : TriA K, (a - b).val 0 = a.val 0 - b.val 0 := fun _ _ => rfl
            exact (congrArg (fun z : TriA K => z.val 0) h1).trans
              ((hs _ _).trans (by simp [triAE, triA_mul_val, triAMul])))
        (by have hs : ∀ a b : TriA K, (a - b).val 3 = a.val 3 - b.val 3 := fun _ _ => rfl
            exact (congrArg (fun z : TriA K => z.val 3) h1).trans
              ((hs _ _).trans (by simp [triAE, triA_mul_val, triAMul])))
        (by have hs : ∀ a b : TriA K, (a - b).val 5 = a.val 5 - b.val 5 := fun _ _ => rfl
            exact (congrArg (fun z : TriA K => z.val 5) h1).trans
              ((hs _ _).trans (by simp [triAE, triA_mul_val, triAMul])))))
      (LMod.ext fun i => by
        fin_cases i
        · exact (congrArg (fun z : TriA K => z.val 1) h2).trans
            (by simp [triAE, triA_mul_val, triAMul])
        · exact (congrArg (fun z : TriA K => z.val 4) h2).trans
            (by simp [triAE, triA_mul_val, triAMul]))
  refine ⟨N0 K × N1 K, N1 K × N2 K, inferInstance, inferInstance, inferInstance, inferInstance,
    g, q, hgq, inAdd_of_equiv (opCokerIso g eQ₁ π
      (fun y => ⟨(⟨![y.v 2, 0, y.v 0]⟩, ⟨![y.v 1, 0]⟩),
        LMod.ext (fin3 (add_zero _) rfl rfl)⟩) fun ψ => ⟨fun h0 => ?_, ?_⟩).symm
      (m_inAdd_MPre K 5)⟩
  · let u := eQ₁ ⟨ψ⟩
    have hu2 : u.1.v 0 = 0 := congrArg (fun y : M5 K => y.v 2) h0
    have hu1 : u.2.v 0 = 0 := congrArg (fun y : M5 K => y.v 1) h0
    have hu0 : u.1.v 2 + u.2.v 1 = 0 := congrArg (fun y : M5 K => y.v 0) h0
    let φ₁ := ((homNEquivM K 1).symm ⟨![u.1.v 1, 0]⟩).val
    let φ₂ := ((homNEquivM K 2).symm ⟨![u.2.v 1]⟩).val
    let φ := φ₁.comp (LinearMap.fst _ (N1 K) (N2 K)) + φ₂.comp (LinearMap.snd _ (N1 K) (N2 K))
    refine ⟨φ, congrArg LeftOfOpOp.val (eQ₁.injective ((heval φ).trans ?_))⟩
    have hv1 : (φ (⟨![1, 0]⟩, 0)).unop.val 1 = u.1.v 1 := by
      change (φ₁ ⟨![1, 0]⟩ + φ₂ 0).unop.val 1 = u.1.v 1; rw [map_zero, add_zero]
      exact congrArg (fun z : M1 K => z.v 0) ((homNEquivM K 1).apply_symm_apply ⟨![u.1.v 1, 0]⟩)
    have hv2 : (φ (0, ⟨![1, 0, 0]⟩)).unop.val 2 = u.2.v 1 := by
      change (φ₁ 0 + φ₂ ⟨![1, 0, 0]⟩).unop.val 2 = u.2.v 1; rw [map_zero, zero_add]
      exact congrArg (fun z : M2 K => z.v 0) ((homNEquivM K 2).apply_symm_apply ⟨![u.2.v 1]⟩)
    rw [hv1, hv2]
    exact Prod.ext
      (LMod.ext (fin3 hu2.symm rfl (eq_neg_of_add_eq_zero_left hu0).symm))
      (LMod.ext fun i => by fin_cases i; exacts [hu1.symm, rfl])
  · rintro ⟨φ, rfl⟩; rw [heval φ]; exact LMod.ext (fin3 (neg_add_cancel _) rfl rfl)

private lemma tau1Inv_M1 (K : Type) [Field K] : HasGoodTau1Inv K (M1 K) := by
  obtain ⟨⟨hP₀, hF₀⟩, ⟨hP₁, hF₁⟩, ⟨hP₂, hF₂⟩⟩ := n_proj_fin K
  let q : N2 K →ₗ[(TriA K)ᵐᵒᵖ] DualR K (TriA K) (M1 K) :=
    { toFun := fun w =>
        ⟨{ toFun := fun m => w.v 1 * m.v 0 + w.v 0 * m.v 1
           map_add' := fun _ _ => by simp only [lmod_add_v]; ring
           map_smul' := fun _ _ => by
             simp only [lmod_ksmul_v, RingHom.id_apply, smul_eq_mul]; ring }⟩
      map_add' := fun a b => congrArg DualR.mk (LinearMap.ext fun m => by
        change (a.v 1 + b.v 1) * m.v 0 + (a.v 0 + b.v 0) * m.v 1 = (a.v 1 * m.v 0 +
          a.v 0 * m.v 1) + (b.v 1 * m.v 0 + b.v 0 * m.v 1); ring)
      map_smul' := fun r w => congrArg DualR.mk (LinearMap.ext fun m => by
        change (MulOpposite.op r.unop • w).v 1 * m.v 0 + (MulOpposite.op r.unop • w).v 0 * m.v 1 =
          w.v 1 * (r.unop • m).v 0 + w.v 0 * (r.unop • m).v 1
        simp only [nat_smul_v, rmodAct, mat_smul_v, lmodAct,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring) }
  let g : N0 K →ₗ[(TriA K)ᵐᵒᵖ] N2 K :=
    { toFun := fun s => ⟨![0, 0, s.v 0]⟩
      map_add' := fun _ _ => NAt.ext fun i => by fin_cases i <;> simp [nat_add_v]
      map_smul' := fun r s => NAt.ext fun i => by
        change ![0, 0, (r • s).v 0] i = rmodAct 2 r.unop ![0, 0, s.v 0] i
        fin_cases i <;> simp [rmodAct, show (r • s).v 0 = s.v 0 * r.unop.val 0 from rfl] }
  have hgq : IsMinimalProjPresentation g q :=
    ⟨⟨hF₂, hP₂, fun d => ⟨⟨![d.fn ⟨![0, 1]⟩, d.fn ⟨![1, 0]⟩, 0]⟩,
        congrArg DualR.mk (LinearMap.ext fun m => by
          have hm : m = m.v 0 • (⟨![1, 0]⟩ : M1 K) + m.v 1 • ⟨![0, 1]⟩ :=
            LMod.ext fun i => by
              fin_cases i
              · simp [lmod_add_v, lmod_ksmul_v]
              · simp [lmod_add_v, lmod_ksmul_v]
          conv_rhs => rw [hm]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring)⟩,
        isSuperfluous_mono (fun w hw => n_mem_radSubR 2 w
          (show w.v 0 = 0 by simpa [q, dualR_zero_fn] using
            (LinearMap.congr_fun (congrArg DualR.fn hw) ⟨![0,
            1]⟩ : (q w).fn ⟨![0, 1]⟩ = 0)))
          (isSuperfluous_radSubR K _)⟩,
      hF₀, hP₀,
      by ext w; constructor
         · rintro ⟨s, rfl⟩; exact congrArg DualR.mk (LinearMap.ext fun _ => by simp [g])
         · intro hw
           have h0 : w.v 0 = 0 := by
             simpa [q, dualR_zero_fn] using (LinearMap.congr_fun (congrArg DualR.fn hw) ⟨![0,
               1]⟩ : (q w).fn ⟨![0, 1]⟩ = 0)
           have h1 : w.v 1 = 0 := by
             simpa [q, dualR_zero_fn] using (LinearMap.congr_fun (congrArg DualR.fn hw) ⟨![1,
               0]⟩ : (q w).fn ⟨![1, 0]⟩ = 0)
           exact ⟨⟨![w.v 2]⟩, NAt.ext (fin3 h0.symm h1.symm rfl)⟩,
      isSuperfluous_mono (fun s hs => n_mem_radSubR 0 s
        (congrArg (fun w : N2 K => w.v 2) hs)) (isSuperfluous_radSubR K _)⟩
  let π : M0 K →ₗ[TriA K] M4 K :=
    { toFun := fun x => ⟨![x.v 1, x.v 0]⟩
      map_add' := fun _ _ => LMod.ext fun i => by fin_cases i <;> rfl
      map_smul' := fun _ _ => LMod.ext fun i => by fin_cases i <;> simp [mat_smul_v, lmodAct] }
  have heval : ∀ φ : N2 K →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ,
      homNEquivM K 0 ⟨φ.comp g⟩ = ⟨![0, 0, (φ ⟨![1, 0, 0]⟩).unop.val 2]⟩ := fun φ => by
    have h1 : (φ (g ⟨![1]⟩)).unop = (φ ⟨![1, 0, 0]⟩).unop * triAE 5 := by
      have hspl : g ⟨![1]⟩ = MulOpposite.op (triAE 5) • (⟨![1, 0, 0]⟩ : N2 K) :=
        NAt.ext (fin3 (by rw [nat_smul_v]; simp [g, triAE, rmodAct])
          (by rw [nat_smul_v]; simp [g, triAE, rmodAct])
          (by rw [nat_smul_v]; simp [g, triAE, rmodAct]))
      rw [hspl, map_smul]; rfl
    exact LMod.ext (fin3
      ((congrArg (fun z : TriA K => z.val 0) h1).trans (by simp [triAE, triA_mul_val, triAMul]))
      ((congrArg (fun z : TriA K => z.val 3) h1).trans (by simp [triAE, triA_mul_val, triAMul]))
      ((congrArg (fun z : TriA K => z.val 5) h1).trans (by simp [triAE, triA_mul_val, triAMul])))
  refine ⟨N0 K, N2 K, inferInstance, inferInstance, inferInstance, inferInstance,
    g, q, hgq, inAdd_of_equiv (opCokerIso g (homNEquivM K 0) π
      (fun y => ⟨⟨![y.v 1, y.v 0, 0]⟩, LMod.ext fun i => by fin_cases i <;> rfl⟩)
      fun ψ => ⟨fun h0 => ?_, ?_⟩).symm (m_inAdd_MPre K 4)⟩
  · let u := homNEquivM K 0 ⟨ψ⟩
    have hu0 : u.v 0 = 0 := congrArg (fun y : M4 K => y.v 1) h0
    have hu1 : u.v 1 = 0 := congrArg (fun y : M4 K => y.v 0) h0
    let φ := ((homNEquivM K 2).symm ⟨![u.v 2]⟩).val
    refine ⟨φ, congrArg LeftOfOpOp.val ((homNEquivM K 0).injective ((heval φ).trans ?_))⟩
    have hv : (φ ⟨![1, 0, 0]⟩).unop.val 2 = u.v 2 :=
      congrArg (fun z : M2 K => z.v 0) ((homNEquivM K 2).apply_symm_apply ⟨![u.v 2]⟩)
    rw [hv]; exact LMod.ext (fin3 hu0.symm hu1.symm rfl)
  · rintro ⟨φ, rfl⟩; rw [heval φ]; exact LMod.ext fun i => by fin_cases i <;> rfl

private lemma tau1Inv_M2 (K : Type) [Field K] : HasGoodTau1Inv K (M2 K) := by
  obtain ⟨⟨hP₀, hF₀⟩, ⟨hP₁, hF₁⟩, ⟨hP₂, hF₂⟩⟩ := n_proj_fin K
  let q : N2 K →ₗ[(TriA K)ᵐᵒᵖ] DualR K (TriA K) (M2 K) :=
    { toFun := fun w =>
        ⟨{ toFun := fun m => w.v 0 * m.v 0
           map_add' := fun _ _ => by simp only [lmod_add_v]; ring
           map_smul' := fun _ _ => by
             simp only [lmod_ksmul_v, RingHom.id_apply, smul_eq_mul]; ring }⟩
      map_add' := fun a b => congrArg DualR.mk (LinearMap.ext fun m => by
        change (a.v 0 + b.v 0) * m.v 0 = (a.v 0 * m.v 0) + (b.v 0 * m.v 0); ring)
      map_smul' := fun r w => congrArg DualR.mk (LinearMap.ext fun m => by
        change (MulOpposite.op r.unop • w).v 0 * m.v 0 = w.v 0 * (r.unop • m).v 0
        simp only [nat_smul_v, rmodAct, mat_smul_v, lmodAct, Matrix.cons_val_zero]; ring) }
  let g : N1 K × N0 K →ₗ[(TriA K)ᵐᵒᵖ] N2 K :=
    { toFun := fun ys => ⟨![0, ys.1.v 0, ys.2.v 0]⟩
      map_add' := fun _ _ => NAt.ext fun i => by fin_cases i <;> simp [nat_add_v]
      map_smul' := fun r ys => NAt.ext fun i => by
        change ![0, (r • ys.1).v 0, (r • ys.2).v 0] i = rmodAct 2 r.unop ![0, ys.1.v 0, ys.2.v 0] i
        fin_cases i <;> simp [rmodAct, show (r • ys.1).v 0 = ys.1.v 0 * r.unop.val 1 from rfl,
          show (r • ys.2).v 0 = ys.2.v 0 * r.unop.val 0 from rfl] }
  have hgq : IsMinimalProjPresentation g q :=
    ⟨⟨hF₂, hP₂, fun d => ⟨⟨![d.fn ⟨![1]⟩, 0, 0]⟩,
        congrArg DualR.mk (LinearMap.ext fun m => by
          have hm : m = m.v 0 • (⟨![1]⟩ : M2 K) :=
            LMod.ext fun i => by fin_cases i; simp [lmod_ksmul_v]
          conv_rhs => rw [hm]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul,
            Matrix.cons_val_zero]; ring)⟩,
        isSuperfluous_mono (fun w hw => n_mem_radSubR 2 w
          (show w.v 0 = 0 by simpa [q, dualR_zero_fn] using
            (LinearMap.congr_fun (congrArg DualR.fn hw) ⟨![1]⟩ :
            (q w).fn ⟨![1]⟩ = 0)))
          (isSuperfluous_radSubR K _)⟩,
      fin_prod hF₁ hF₀, proj_prod hP₁ hP₀,
      by ext w; constructor
         · rintro ⟨ys, rfl⟩; exact congrArg DualR.mk (LinearMap.ext fun _ => by simp [g])
         · intro hw
           have h0 : w.v 0 = 0 := by
             simpa [q, dualR_zero_fn] using (LinearMap.congr_fun (congrArg DualR.fn hw) ⟨![1]⟩ :
               (q w).fn ⟨![1]⟩ = 0)
           exact ⟨(⟨![w.v 1, 0]⟩, ⟨![w.v 2]⟩), NAt.ext (fin3 h0.symm rfl rfl)⟩,
      isSuperfluous_mono (fun ys hys => by
        rw [show ys = (ys.1, 0) + (0, ys.2) from Prod.ext (add_zero _).symm (zero_add _).symm]
        exact Submodule.add_mem _
          (map_radSubR (LinearMap.inl (TriA K)ᵐᵒᵖ (N1 K) (N0 K)) (n_mem_radSubR 1 ys.1
            (congrArg (fun w : N2 K => w.v 1) hys)))
          (map_radSubR (LinearMap.inr (TriA K)ᵐᵒᵖ (N1 K) (N0 K)) (n_mem_radSubR 0 ys.2
            (congrArg (fun w : N2 K => w.v 2) hys))))
        (isSuperfluous_radSubR K _)⟩
  let eQ₁ : LeftOfOpOp (TriA K) (N1 K × N0 K →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ) ≃ₗ[TriA K]
      (M1 K × M0 K) :=
    leftDualProdEquiv.trans ((homNEquivM K 1).prodCongr (homNEquivM K 0))
  let π : M1 K × M0 K →ₗ[TriA K] M6 K :=
    { toFun := fun ux => ⟨![ux.2.v 0, ux.2.v 1, ux.2.v 2 - ux.1.v 1, -ux.1.v 0]⟩
      map_add' := fun _ _ => LMod.ext fun i => by fin_cases i <;> simp [lmod_add_v] <;> ring
      map_smul' := fun _ _ => LMod.ext fun i => by
        (fin_cases i <;> simp [mat_smul_v, lmodAct]); ring }
  have heval : ∀ φ : N2 K →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ,
      eQ₁ ⟨φ.comp g⟩ =
        (⟨![0, (φ ⟨![1, 0, 0]⟩).unop.val 2]⟩,
         ⟨![0, 0, (φ ⟨![1, 0, 0]⟩).unop.val 2]⟩) := fun φ => by
    have h1 : (φ (g (⟨![1, 0]⟩, 0))).unop = (φ ⟨![1, 0, 0]⟩).unop * triAE 4 := by
      have hspl : g (⟨![1, 0]⟩, 0) = MulOpposite.op (triAE 4) • (⟨![1, 0, 0]⟩ : N2 K) :=
        NAt.ext (fin3 (by rw [nat_smul_v]; simp [g, triAE, rmodAct])
          (by rw [nat_smul_v]; simp [g, triAE, rmodAct])
          (by rw [nat_smul_v]; simp [g, triAE, rmodAct, nat_zero_v]))
      rw [hspl, map_smul]; rfl
    have h2 : (φ (g (0, ⟨![1]⟩))).unop = (φ ⟨![1, 0, 0]⟩).unop * triAE 5 := by
      have hspl : g (0, ⟨![1]⟩) = MulOpposite.op (triAE 5) • (⟨![1, 0, 0]⟩ : N2 K) :=
        NAt.ext (fin3 (by rw [nat_smul_v]; simp [g, triAE, rmodAct])
          (by rw [nat_smul_v]; simp [g, triAE, rmodAct, nat_zero_v])
          (by rw [nat_smul_v]; simp [g, triAE, rmodAct]))
      rw [hspl, map_smul]; rfl
    exact Prod.ext
      (LMod.ext fun i => by
        fin_cases i
        · exact (congrArg (fun z : TriA K => z.val 1) h1).trans
            (by simp [triAE, triA_mul_val, triAMul])
        · exact (congrArg (fun z : TriA K => z.val 4) h1).trans
            (by simp [triAE, triA_mul_val, triAMul]))
      (LMod.ext (fin3
        ((congrArg (fun z : TriA K => z.val 0) h2).trans (by simp [triAE, triA_mul_val, triAMul]))
        ((congrArg (fun z : TriA K => z.val 3) h2).trans (by simp [triAE, triA_mul_val, triAMul]))
        ((congrArg (fun z : TriA K => z.val 5) h2).trans (by simp [triAE, triA_mul_val, triAMul]))))
  refine ⟨N1 K × N0 K, N2 K, inferInstance, inferInstance, inferInstance, inferInstance,
    g, q, hgq, inAdd_of_equiv (opCokerIso g eQ₁ π
      (fun y => ⟨(⟨![-y.v 3, 0]⟩, ⟨![y.v 0, y.v 1, y.v 2]⟩),
        LMod.ext (fin4 rfl rfl (sub_zero _) (neg_neg _))⟩) fun ψ => ⟨fun h0 => ?_, ?_⟩).symm
      (m_inAdd_MPre K 6)⟩
  · let u := eQ₁ ⟨ψ⟩
    have hx0 : u.2.v 0 = 0 := congrArg (fun y : M6 K => y.v 0) h0
    have hx1 : u.2.v 1 = 0 := congrArg (fun y : M6 K => y.v 1) h0
    have hu0 : u.1.v 0 = 0 := neg_eq_zero.mp (congrArg (fun y : M6 K => y.v 3) h0)
    have h2 : u.2.v 2 = u.1.v 1 := sub_eq_zero.mp (congrArg (fun y : M6 K => y.v 2) h0)
    let φ := ((homNEquivM K 2).symm ⟨![u.1.v 1]⟩).val
    refine ⟨φ, congrArg LeftOfOpOp.val (eQ₁.injective ((heval φ).trans ?_))⟩
    have hv : (φ ⟨![1, 0, 0]⟩).unop.val 2 = u.1.v 1 :=
      congrArg (fun z : M2 K => z.v 0) ((homNEquivM K 2).apply_symm_apply ⟨![u.1.v 1]⟩)
    rw [hv]
    exact Prod.ext (LMod.ext fun i => by fin_cases i; exacts [hu0.symm, rfl])
      (LMod.ext (fin3 hx0.symm hx1.symm h2.symm))
  · rintro ⟨φ, rfl⟩; rw [heval φ]; exact LMod.ext (fin4 rfl rfl (sub_self _) neg_zero)

private lemma tau1Inv_M6 (K : Type) [Field K] : HasGoodTau1Inv K (M6 K) := by
  obtain ⟨⟨hP₀, hF₀⟩, ⟨hP₁, hF₁⟩, ⟨hP₂, hF₂⟩⟩ := n_proj_fin K
  let q : N1 K × N2 K →ₗ[(TriA K)ᵐᵒᵖ] DualR K (TriA K) (M6 K) :=
    { toFun := fun yw =>
        ⟨{ toFun := fun m =>
             (yw.1.v 1 + yw.2.v 2) * m.v 0 + yw.1.v 0 * m.v 1 +
               yw.2.v 0 * m.v 2 + yw.2.v 1 * m.v 3
           map_add' := fun _ _ => by simp only [lmod_add_v]; ring
           map_smul' := fun _ _ => by
             simp only [lmod_ksmul_v, RingHom.id_apply, smul_eq_mul]; ring }⟩
      map_add' := fun a b => congrArg DualR.mk (LinearMap.ext fun m => by
        change ((a.1.v 1 + b.1.v 1) + (a.2.v 2 + b.2.v 2)) * m.v 0 + (a.1.v 0 + b.1.v 0) * m.v 1 +
          (a.2.v 0 + b.2.v 0) * m.v 2 + (a.2.v 1 + b.2.v 1) * m.v 3 = ((a.1.v 1 +
          a.2.v 2) * m.v 0 + a.1.v 0 * m.v 1 + a.2.v 0 * m.v 2 + a.2.v 1 * m.v 3) + ((b.1.v 1 +
          b.2.v 2) * m.v 0 + b.1.v 0 * m.v 1 + b.2.v 0 * m.v 2 + b.2.v 1 * m.v 3); ring)
      map_smul' := fun r yw => congrArg DualR.mk (LinearMap.ext fun m => by
        change ((MulOpposite.op r.unop • yw.1).v 1 + (MulOpposite.op r.unop • yw.2).v 2) * m.v 0 +
            (MulOpposite.op r.unop • yw.1).v 0 * m.v 1 +
            (MulOpposite.op r.unop • yw.2).v 0 * m.v 2 +
            (MulOpposite.op r.unop • yw.2).v 1 * m.v 3 =
          (yw.1.v 1 + yw.2.v 2) * (r.unop • m).v 0 + yw.1.v 0 * (r.unop • m).v 1 +
            yw.2.v 0 * (r.unop • m).v 2 + yw.2.v 1 * (r.unop • m).v 3
        simp only [nat_smul_v, rmodAct, mat_smul_v, lmodAct,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) }
  let g : N0 K →ₗ[(TriA K)ᵐᵒᵖ] N1 K × N2 K :=
    { toFun := fun s => (⟨![0, s.v 0]⟩, ⟨![0, 0, -s.v 0]⟩)
      map_add' := fun _ _ => Prod.ext
        (NAt.ext fun i => by fin_cases i <;> simp [nat_add_v])
        (NAt.ext fun i => by (fin_cases i <;> simp [nat_add_v]); ring)
      map_smul' := fun r s => Prod.ext
        (NAt.ext fun i => by
          change ![0, (r • s).v 0] i = rmodAct 1 r.unop ![0, s.v 0] i
          fin_cases i <;> simp [rmodAct, show (r • s).v 0 = s.v 0 * r.unop.val 0 from rfl])
        (NAt.ext fun i => by
          change ![0, 0, -(r • s).v 0] i = rmodAct 2 r.unop ![0, 0, -s.v 0] i
          fin_cases i <;> simp [rmodAct, show (r • s).v 0 = s.v 0 * r.unop.val 0 from rfl]) }
  have hgq : IsMinimalProjPresentation g q :=
    ⟨⟨fin_prod hF₁ hF₂, proj_prod hP₁ hP₂,
        fun d => ⟨(⟨![d.fn ⟨![0, 1, 0, 0]⟩, d.fn ⟨![1, 0, 0, 0]⟩]⟩,
            ⟨![d.fn ⟨![0, 0, 1, 0]⟩, d.fn ⟨![0, 0, 0, 1]⟩, 0]⟩),
          congrArg DualR.mk (LinearMap.ext fun m => by
            have hm : m = m.v 0 • (⟨![1, 0, 0, 0]⟩ : M6 K) + m.v 1 • ⟨![0, 1, 0, 0]⟩ +
                m.v 2 • ⟨![0, 0, 1, 0]⟩ + m.v 3 • ⟨![0, 0, 0, 1]⟩ :=
              LMod.ext (fin4 (by simp [lmod_add_v, lmod_ksmul_v]) (by simp [lmod_add_v,
                lmod_ksmul_v])
                (by simp [lmod_add_v, lmod_ksmul_v]) (by simp [lmod_add_v, lmod_ksmul_v]))
            conv_rhs => rw [hm]
            simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)⟩,
        isSuperfluous_mono (fun yw hyw => by
          have ev := fun m => LinearMap.congr_fun (congrArg DualR.fn hyw) m
          rw [show yw = (yw.1, 0) + (0, yw.2) from Prod.ext (add_zero _).symm (zero_add _).symm]
          exact Submodule.add_mem _
            (map_radSubR (LinearMap.inl (TriA K)ᵐᵒᵖ (N1 K) (N2 K)) (n_mem_radSubR 1 yw.1
              (show yw.1.v 0 = 0 by simpa [q, dualR_zero_fn] using
                (ev ⟨![0, 1, 0, 0]⟩ : (q yw).fn ⟨![0, 1, 0, 0]⟩ =
                0))))
            (map_radSubR (LinearMap.inr (TriA K)ᵐᵒᵖ (N1 K) (N2 K)) (n_mem_radSubR 2 yw.2
              (show yw.2.v 0 = 0 by simpa [q, dualR_zero_fn] using
                (ev ⟨![0, 0, 1, 0]⟩ : (q yw).fn ⟨![0, 0, 1, 0]⟩ =
                0)))))
          (isSuperfluous_radSubR K _)⟩,
      hF₀, hP₀,
      by ext yw; constructor
         · rintro ⟨s, rfl⟩; exact congrArg DualR.mk (LinearMap.ext fun _ => by simp [g])
         · intro hyw
           have ev := fun m => LinearMap.congr_fun (congrArg DualR.fn hyw) m
           have h10 : yw.1.v 0 = 0 := by simpa [q, dualR_zero_fn] using (ev ⟨![0, 1, 0, 0]⟩ :
             (q yw).fn ⟨![0, 1, 0, 0]⟩ = 0)
           have h20 : yw.2.v 0 = 0 := by simpa [q, dualR_zero_fn] using (ev ⟨![0, 0, 1, 0]⟩ :
             (q yw).fn ⟨![0, 0, 1, 0]⟩ = 0)
           have h21 : yw.2.v 1 = 0 := by simpa [q, dualR_zero_fn] using (ev ⟨![0, 0, 0, 1]⟩ :
             (q yw).fn ⟨![0, 0, 0, 1]⟩ = 0)
           have h0 : yw.1.v 1 + yw.2.v 2 = 0 := by simpa [q, dualR_zero_fn] using (ev ⟨![1, 0, 0,
             0]⟩ : (q yw).fn ⟨![1, 0, 0, 0]⟩ = 0)
           exact ⟨⟨![yw.1.v 1]⟩, Prod.ext
             (NAt.ext fun i => by fin_cases i <;> simp [g, h10])
             (NAt.ext (fin3 h20.symm h21.symm (eq_neg_of_add_eq_zero_right h0).symm))⟩,
      isSuperfluous_mono (fun s hs => n_mem_radSubR 0 s
        (congrArg (fun z : N1 K × N2 K => z.1.v 1) hs)) (isSuperfluous_radSubR K _)⟩
  let π : M0 K →ₗ[TriA K] M3 K :=
    { toFun := fun x => ⟨![x.v 0]⟩
      map_add' := fun _ _ => LMod.ext fun i => by fin_cases i; rfl
      map_smul' := fun _ _ => LMod.ext fun i => by fin_cases i; simp [mat_smul_v, lmodAct] }
  have heval : ∀ φ : N1 K × N2 K →ₗ[(TriA K)ᵐᵒᵖ] (TriA K)ᵐᵒᵖ,
      homNEquivM K 0 ⟨φ.comp g⟩ =
        ⟨![0, (φ (⟨![1, 0]⟩, 0)).unop.val 1, -(φ (0, ⟨![1, 0, 0]⟩)).unop.val 2]⟩ := fun φ => by
    have h1 : (φ (g ⟨![1]⟩)).unop =
        (φ (⟨![1, 0]⟩, 0)).unop * triAE 3 - (φ (0, ⟨![1, 0, 0]⟩)).unop * triAE 5 := by
      have hspl : g ⟨![1]⟩ =
          MulOpposite.op (triAE (K := K) 3) • ((⟨![1, 0]⟩ : N1 K), (0 : N2 K)) -
            MulOpposite.op (triAE (K := K) 5) • ((0 : N1 K), (⟨![1, 0, 0]⟩ : N2 K)) :=
        Prod.ext
          (NAt.ext fun i => by
            change ![0, (1 : K)] i = (MulOpposite.op (triAE 3) • (⟨![1, 0]⟩ : N1 K)).v i -
              (MulOpposite.op (triAE 5) • (0 : N1 K)).v i
            fin_cases i <;> simp [triAE, nat_smul_v, rmodAct, nat_zero_v])
          (NAt.ext (fin3
            (by change (0 : K) = (MulOpposite.op (triAE 3) • (0 : N2 K)).v 0 -
                  (MulOpposite.op (triAE 5) • (⟨![1, 0, 0]⟩ : N2 K)).v 0
                simp [triAE, nat_smul_v, rmodAct, nat_zero_v])
            (by change (0 : K) = (MulOpposite.op (triAE 3) • (0 : N2 K)).v 1 -
                  (MulOpposite.op (triAE 5) • (⟨![1, 0, 0]⟩ : N2 K)).v 1
                simp [triAE, nat_smul_v, rmodAct, nat_zero_v])
            (by change (-1 : K) = (MulOpposite.op (triAE 3) • (0 : N2 K)).v 2 -
                  (MulOpposite.op (triAE 5) • (⟨![1, 0, 0]⟩ : N2 K)).v 2
                simp [triAE, nat_smul_v, rmodAct, nat_zero_v])))
      rw [hspl, map_sub, map_smul, map_smul]; rfl
    exact LMod.ext (fin3
      (by have hs : ∀ a b : TriA K, (a - b).val 0 = a.val 0 - b.val 0 := fun _ _ => rfl
          exact (congrArg (fun z : TriA K => z.val 0) h1).trans
            ((hs _ _).trans (by simp [triAE, triA_mul_val, triAMul])))
      (by have hs : ∀ a b : TriA K, (a - b).val 3 = a.val 3 - b.val 3 := fun _ _ => rfl
          exact (congrArg (fun z : TriA K => z.val 3) h1).trans
            ((hs _ _).trans (by simp [triAE, triA_mul_val, triAMul])))
      (by have hs : ∀ a b : TriA K, (a - b).val 5 = a.val 5 - b.val 5 := fun _ _ => rfl
          exact (congrArg (fun z : TriA K => z.val 5) h1).trans
            ((hs _ _).trans (by simp [triAE, triA_mul_val, triAMul]))))
  refine ⟨N0 K, N1 K × N2 K, inferInstance, inferInstance, inferInstance, inferInstance,
    g, q, hgq, inAdd_of_equiv (opCokerIso g (homNEquivM K 0) π
      (fun y => ⟨⟨![y.v 0, 0, 0]⟩, LMod.ext fun i => by fin_cases i; rfl⟩)
      fun ψ => ⟨fun h0 => ?_, ?_⟩).symm (m_inAdd_MPre K 3)⟩
  · let u := homNEquivM K 0 ⟨ψ⟩
    have hu0 : u.v 0 = 0 := congrArg (fun y : M3 K => y.v 0) h0
    let φ₁ := ((homNEquivM K 1).symm ⟨![u.v 1, 0]⟩).val
    let φ₂ := ((homNEquivM K 2).symm ⟨![-u.v 2]⟩).val
    let φ := φ₁.comp (LinearMap.fst _ (N1 K) (N2 K)) + φ₂.comp (LinearMap.snd _ (N1 K) (N2 K))
    refine ⟨φ, congrArg LeftOfOpOp.val ((homNEquivM K 0).injective ((heval φ).trans ?_))⟩
    have hv1 : (φ (⟨![1, 0]⟩, 0)).unop.val 1 = u.v 1 := by
      change (φ₁ ⟨![1, 0]⟩ + φ₂ 0).unop.val 1 = u.v 1; rw [map_zero, add_zero]
      exact congrArg (fun z : M1 K => z.v 0) ((homNEquivM K 1).apply_symm_apply ⟨![u.v 1, 0]⟩)
    have hv2 : (φ (0, ⟨![1, 0, 0]⟩)).unop.val 2 = -u.v 2 := by
      change (φ₁ 0 + φ₂ ⟨![1, 0, 0]⟩).unop.val 2 = -u.v 2; rw [map_zero, zero_add]
      exact congrArg (fun z : M2 K => z.v 0) ((homNEquivM K 2).apply_symm_apply ⟨![-u.v 2]⟩)
    rw [hv1, hv2, neg_neg]; exact LMod.ext (fin3 hu0.symm rfl rfl)
  · rintro ⟨φ, rfl⟩; rw [heval φ]; exact LMod.ext fun i => by fin_cases i; rfl

private lemma tau1Inv_MAt (K : Type) [Field K] (t : Fin 7) : HasGoodTau1Inv K (MAt K t) := by
  obtain ⟨⟨hP₀, hF₀⟩, ⟨hP₁, hF₁⟩, ⟨hP₂, hF₂⟩⟩ := n_proj_fin K
  have hinjCase : ∀ {C : Type} [AddCommGroup C] [Module K C] [Module (TriA K) C]
      [IsScalarTower K (TriA K) C] (j : Fin 3),
      IsKLinearDualRight K (TriA K) C (NAt K j) → HasGoodTau1Inv K C :=
    fun j hD => by
      have hpf : Module.Projective (TriA K)ᵐᵒᵖ (NAt K j) ∧
          Module.Finite (TriA K)ᵐᵒᵖ (NAt K j) := by
        fin_cases j; exacts [⟨hP₀, hF₀⟩, ⟨hP₁, hF₁⟩, ⟨hP₂, hF₂⟩]
      let eD := dualR_equiv_of_isDual hD
      let g : PUnit →ₗ[(TriA K)ᵐᵒᵖ] NAt K j := 0
      have hss : Subsingleton (LeftOfOpOp (TriA K) (TrCoker g)) :=
        ⟨fun a b => congrArg LeftOfOpOp.mk
          (Submodule.Quotient.induction_on _ a.val fun ψ₁ =>
            Submodule.Quotient.induction_on _ b.val fun ψ₂ =>
              congrArg (Submodule.mkQ _) (LinearMap.ext fun u => by
                rw [Subsingleton.elim u 0, map_zero, map_zero]))⟩
      exact ⟨PUnit, NAt K j, inferInstance, inferInstance, inferInstance, inferInstance,
        g, eD.toLinearMap.comp LinearMap.id,
        minProjPres_comp_equiv (minProjPres_proj hpf.2 hpf.1) eD,
        @inAdd_subsingleton (TriA K) (MPre K) _ _ _ _ _ _ hss⟩
  have mkStdDual : ∀ (s : Fin 7) (D : Type) [AddCommGroup D] [Module K D] [Module (TriA K)ᵐᵒᵖ D]
      (toF : D →ₗ[K] (Fin (lmodDim s) → K)) (frF : (Fin (lmodDim s) → K) →ₗ[K] D),
      (∀ d, frF (toF d) = d) → (∀ v, toF (frF v) = v) →
      (∀ (a : TriA K) (d : D) (m : MAt K s),
        ∑ i, toF (MulOpposite.op a • d) i * m.v i = ∑ i, toF d i * (a • m).v i) →
      IsKLinearDualRight K (TriA K) (MAt K s) D :=
    fun s D _ _ _ toF frF hL hR hA =>
      ⟨{ toFun := fun d =>
           { toFun := fun m => ∑ i, toF d i * m.v i
             map_add' := fun _ _ => by simp only [lmod_add_v, mul_add, Finset.sum_add_distrib]
             map_smul' := fun c _ => by
               simp only [lmod_ksmul_v, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
               exact Finset.sum_congr rfl fun _ _ => by ring }
         invFun := fun φ => frF fun i => φ (dualR_MAt_coord K s i)
         map_add' := fun d₁ d₂ => LinearMap.ext fun m => by
           change ∑ i, toF (d₁ + d₂) i * m.v i =
             (∑ i, toF d₁ i * m.v i) + ∑ i, toF d₂ i * m.v i
           simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
         map_smul' := fun c d => LinearMap.ext fun m => by
           change ∑ i, toF (c • d) i * m.v i = c * ∑ i, toF d i * m.v i
           simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
         left_inv := fun d => by
           have heq : (fun i => ∑ k, toF d k * (dualR_MAt_coord K s i).v k) = toF d :=
             funext fun i => by simp [dualR_MAt_coord]
           change frF (fun i => ∑ k, toF d k * (dualR_MAt_coord K s i).v k) = d
           rw [heq, hL]
         right_inv := fun φ => LinearMap.ext fun m => by
           change ∑ i, toF (frF _) i * m.v i = φ m
           rw [hR]
           have hm : m = ∑ i, m.v i • dualR_MAt_coord K s i := LMod.ext fun k => by
             have hs : ∀ (S : Finset (Fin (lmodDim s))) (g : Fin (lmodDim s) → MAt K s),
                 (∑ i ∈ S, g i).v k = ∑ i ∈ S, (g i).v k := fun S g => by
               induction S using Finset.induction_on with
               | empty => rfl
               | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lmod_add_v, ih]
             rw [hs]; simp [lmod_ksmul_v, dualR_MAt_coord]
           conv_rhs => rw [hm, map_sum]
           exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm] },
       hA⟩
  fin_cases t
  · exact tau1Inv_M0 K
  · exact tau1Inv_M1 K
  · exact tau1Inv_M2 K
  · -- t = 3: injective, D(M3) = N0
    exact hinjCase 0 (mkStdDual 3 (N0 K)
      { toFun := NAt.v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      { toFun := fun v => ⟨v⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun _ => rfl) (fun _ => rfl) fun a d m => by
        simp [nat_smul_v, rmodAct, mat_smul_v, lmodAct]; ring)
  · -- t = 4: injective, D(M4) = N1
    exact hinjCase 1 (mkStdDual 4 (N1 K)
      { toFun := NAt.v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      { toFun := fun v => ⟨v⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun _ => rfl) (fun _ => rfl) fun a d m => by
        simp [Fin.sum_univ_two, nat_smul_v, rmodAct, mat_smul_v, lmodAct]; ring)
  · -- t = 5: injective, D(M5) = N2
    exact hinjCase 2 (mkStdDual 5 (N2 K)
      { toFun := NAt.v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      { toFun := fun v => ⟨v⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun _ => rfl) (fun _ => rfl) fun a d m => by
        simp [Fin.sum_univ_three, nat_smul_v, rmodAct, mat_smul_v, lmodAct]; ring)
  · exact tau1Inv_M6 K
private lemma hasGoodTau1_pi (K : Type) [Field K] (hM : HasGoodTau1 K (MPre K)) :
    ∀ k : ℕ, HasGoodTau1 K (Fin k → MPre K)
  | 0 =>
      let f : PUnit →ₗ[TriA K] (Fin 0 → MPre K) := 0
      have hss : Subsingleton (OpWrap K PUnit (Fin 0 → MPre K) f) :=
        ⟨fun a b => congrArg OpWrap.mk
          (Submodule.Quotient.induction_on _ a.val fun ψ₁ =>
            Submodule.Quotient.induction_on _ b.val fun ψ₂ =>
              congrArg (Submodule.mkQ _) (LinearMap.ext fun u => by
                rw [Subsingleton.elim u 0, map_zero, map_zero]))⟩
      ⟨PUnit, Fin 0 → MPre K, inferInstance, inferInstance, inferInstance, inferInstance,
        f, LinearMap.id, PUnit, inferInstance, inferInstance, inferInstance,
        minProjPres_proj (Module.Finite.of_surjective (0 : TriA K →ₗ[TriA K] _)
          fun x => ⟨0, Subsingleton.elim _ x⟩)
          (Module.Projective.of_lifting_property fun _ _ _ =>
            ⟨0, LinearMap.ext fun x => by
              rw [show x = 0 from funext fun j => Fin.elim0 j, map_zero, map_zero]⟩),
        inAdd_subsingleton,
        ⟨{ toFun := fun _ => 0, invFun := fun _ => 0, map_add' := fun _ _ => (add_zero 0).symm,
           map_smul' := fun _ _ => (smul_zero _).symm, left_inv := fun _ => rfl,
           right_inv := fun φ => LinearMap.ext fun x => by
             change (0 : K) = φ x; rw [hss.elim x 0, map_zero] },
         fun _ _ _ => rfl⟩⟩
  | k + 1 => by
      have hMfin : Module.Finite (TriA K) (MPre K) :=
        fin_prod (m_finA K 0) (fin_prod (m_finA K 5) (fin_prod (m_finA K 1)
          (fin_prod (m_finA K 2) (fin_prod (m_finA K 3) (fin_prod (m_finA K 4) (m_finA K 6))))))
      have hfin : Module.Finite (TriA K) (MPre K × (Fin k → MPre K)) :=
        fin_prod hMfin (fin_pi hMfin k)
      let e : (Fin (k + 1) → MPre K) ≃ₗ[TriA K] (MPre K × (Fin k → MPre K)) :=
        { toFun := fun z => (z 0, fun j => z j.succ)
          invFun := fun p => Fin.cases p.1 p.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun z => funext fun j => Fin.cases rfl (fun _ => rfl) j
          right_inv := fun _ => rfl }
      exact hasGoodTau1_summand hfin (hasGoodTau1_prod hM (hasGoodTau1_pi K hM k))
        e.toLinearMap e.symm.toLinearMap (LinearMap.ext e.symm_apply_apply)

private lemma hasGoodTau1Inv_pi (K : Type) [Field K] (hM : HasGoodTau1Inv K (MPre K)) :
    ∀ k : ℕ, HasGoodTau1Inv K (Fin k → MPre K)
  | 0 => by
      let g : PUnit →ₗ[(TriA K)ᵐᵒᵖ] DualR K (TriA K) (Fin 0 → MPre K) := 0
      have hssD : Subsingleton (DualR K (TriA K) (Fin 0 → MPre K)) :=
        ⟨fun a b => congrArg DualR.mk (LinearMap.ext fun x => by
          rw [Subsingleton.elim x 0, map_zero, map_zero])⟩
      have hss : Subsingleton (LeftOfOpOp (TriA K) (TrCoker g)) :=
        ⟨fun a b => congrArg LeftOfOpOp.mk
          (Submodule.Quotient.induction_on _ a.val fun ψ₁ =>
            Submodule.Quotient.induction_on _ b.val fun ψ₂ =>
              congrArg (Submodule.mkQ _) (LinearMap.ext fun u => by
                rw [Subsingleton.elim u 0, map_zero, map_zero]))⟩
      exact ⟨PUnit, _, inferInstance, inferInstance, inferInstance, inferInstance,
        g, LinearMap.id,
        minProjPres_proj (Module.Finite.of_surjective (0 : (TriA K)ᵐᵒᵖ →ₗ[(TriA K)ᵐᵒᵖ] _)
            fun x => ⟨0, hssD.elim _ x⟩)
          (Module.Projective.of_lifting_property fun _ _ _ =>
            ⟨0, LinearMap.ext fun x => by rw [hssD.elim x 0, map_zero, map_zero]⟩),
        @inAdd_subsingleton (TriA K) (MPre K) _ _ _ _ _ _ hss⟩
  | k + 1 => by
      have hMfin : Module.Finite (TriA K) (MPre K) :=
        fin_prod (m_finA K 0) (fin_prod (m_finA K 5) (fin_prod (m_finA K 1)
          (fin_prod (m_finA K 2) (fin_prod (m_finA K 3) (fin_prod (m_finA K 4) (m_finA K 6))))))
      have hfin : Module.Finite (TriA K) (MPre K × (Fin k → MPre K)) :=
        fin_prod hMfin (fin_pi hMfin k)
      let e : (Fin (k + 1) → MPre K) ≃ₗ[TriA K] (MPre K × (Fin k → MPre K)) :=
        { toFun := fun z => (z 0, fun j => z j.succ)
          invFun := fun p => Fin.cases p.1 p.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun z => funext fun j => Fin.cases rfl (fun _ => rfl) j
          right_inv := fun _ => rfl }
      exact hasGoodTau1Inv_summand hfin (hasGoodTau1Inv_prod hM (hasGoodTau1Inv_pi K hM k))
        e.toLinearMap e.symm.toLinearMap (LinearMap.ext e.symm_apply_apply)

private lemma mpre_isPreclusterTilting (K : Type) [Field K] :
    IsPreclusterTilting K (TriA K) 1 (MPre K) := by
  have hfinM : Module.Finite (TriA K) (MPre K) :=
    fin_prod (m_finA K 0) (fin_prod (m_finA K 5) (fin_prod (m_finA K 1)
      (fin_prod (m_finA K 2) (fin_prod (m_finA K 3) (fin_prod (m_finA K 4) (m_finA K 6))))))
  have hA : InAdd (TriA K) (MPre K) (TriA K) :=
    inAdd_of_equiv (triADecomp K).symm
      (inAdd_prod (m_inAdd_MPre K 0) (inAdd_prod (m_inAdd_MPre K 1) (m_inAdd_MPre K 2)))
  have hDA : InAdd (TriA K) (MPre K) (TriDA K) :=
    inAdd_prod (m_inAdd_MPre K 3) (inAdd_prod (m_inAdd_MPre K 4) (m_inAdd_MPre K 5))
  have hT : HasGoodTau1 K (MPre K) :=
    hasGoodTau1_prod (tau1_MAt K 0) (hasGoodTau1_prod (tau1_MAt K 5)
      (hasGoodTau1_prod (tau1_MAt K 1) (hasGoodTau1_prod (tau1_MAt K 2)
        (hasGoodTau1_prod (tau1_MAt K 3) (hasGoodTau1_prod (tau1_MAt K 4) (tau1_MAt K 6))))))
  have hTI : HasGoodTau1Inv K (MPre K) :=
    hasGoodTau1Inv_prod (tau1Inv_MAt K 0) (hasGoodTau1Inv_prod (tau1Inv_MAt K 5)
      (hasGoodTau1Inv_prod (tau1Inv_MAt K 1) (hasGoodTau1Inv_prod (tau1Inv_MAt K 2)
        (hasGoodTau1Inv_prod (tau1Inv_MAt K 3)
          (hasGoodTau1Inv_prod (tau1Inv_MAt K 4) (tau1Inv_MAt K 6))))))
  refine ⟨le_rfl, isGenCogen_of_contains hfinM (triDA_isDual K) hA hDA, ?_, ?_, ?_,
    isFuncFinite_of_finK (K := K) hfinM⟩
  · intro C _ _ ⟨k, i, q, hqi⟩
    exact hasGoodTau1_spec
      (hasGoodTau1_summand (fin_pi hfinM k)
        (hasGoodTau1_pi K hT k) i q hqi)
  · intro C _ _ _ _ ⟨k, i, q, hqi⟩
    exact hasGoodTau1Inv_spec
      (hasGoodTau1Inv_summand (fin_pi hfinM k)
        (hasGoodTau1Inv_pi K hTI k) i q hqi)
  · intro i hpos hlt; omega

private lemma not_question3 : ¬ Question3 := fun h3 =>
  not_finGlDim_MPre ℂ
    (h3 ℂ (TriA ℂ) (triA_isAcyclicQuiverAlgebra ℂ) 1 (MPre ℂ) (mpre_isPreclusterTilting ℂ))

end TriAlgebra

end Mo334852Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334852.main) := by
  rintro (h1 | h2 | h3)
  · exact Mo334852Proof.not_question1 h1
  · exact Mo334852Proof.not_question2 h2
  · exact Mo334852Proof.not_question3 h3
