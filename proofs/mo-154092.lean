import OMAStatements.S_mo_154092
import Mathlib

universe u

namespace OMA_H_S

variable {R : Type} [CommRing R]

def Chain (d : ℕ) (A B : Type) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] : Prop :=
  ∃ (M : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module R (M i)) (P : Fin d → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module R (P i)) (_ : ∀ i, Module.Projective R (P i)) (f : ∀ i : Fin d, P i →ₗ[R] M i.castSucc), Nonempty (M 0 ≃ₗ[R] A) ∧ Nonempty (M (Fin.last d) ≃ₗ[R] B) ∧ ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[R] M i.succ)

lemma schanuel {P Q A : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup A] [Module R A] [Module.Projective R P] [Module.Projective R Q]
    (f : P →ₗ[R] A) (g : Q →ₗ[R] A) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Nonempty ((LinearMap.ker f × Q) ≃ₗ[R] (LinearMap.ker g × P)) := by
  obtain ⟨a, ha⟩ := Module.projective_lifting_property g f hg
  obtain ⟨b, hb⟩ := Module.projective_lifting_property f g hf
  have ha' : ∀ x, g (a x) = f x := fun x => LinearMap.congr_fun ha x
  have hb' : ∀ x, f (b x) = g x := fun x => LinearMap.congr_fun hb x
  have m1 : ∀ x : LinearMap.ker f × Q, x.2 - a (x.1.1 + b x.2) ∈ LinearMap.ker g := fun x => by
    have h : f x.1.1 = 0 := x.1.2
    rw [LinearMap.mem_ker, map_sub, ha', map_add, h, zero_add, hb', sub_self]
  have m2 : ∀ y : LinearMap.ker g × P, y.2 - b (y.1.1 + a y.2) ∈ LinearMap.ker f := fun y => by
    have h : g y.1.1 = 0 := y.1.2
    rw [LinearMap.mem_ker, map_sub, hb', map_add, h, zero_add, ha', sub_self]
  have e1 : ∀ x : LinearMap.ker f × Q, x.2 - a (x.1.1 + b x.2) + a (x.1.1 + b x.2) = x.2 := fun x => sub_add_cancel _ _
  have e2 : ∀ y : LinearMap.ker g × P, y.2 - b (y.1.1 + a y.2) + b (y.1.1 + a y.2) = y.2 := fun y => sub_add_cancel _ _
  exact ⟨{
    toFun := fun x => (⟨_, m1 x⟩, x.1.1 + b x.2)
    invFun := fun y => (⟨_, m2 y⟩, y.1.1 + a y.2)
    map_add' := fun x y => by
      refine Prod.ext (Subtype.ext ?_) ?_
      · change (x.2 + y.2) - a ((x.1.1 + y.1.1) + b (x.2 + y.2)) = (x.2 - a (x.1.1 + b x.2)) + (y.2 - a (y.1.1 + b y.2))
        simp only [map_add]; abel
      · change (x.1.1 + y.1.1) + b (x.2 + y.2) = (x.1.1 + b x.2) + (y.1.1 + b y.2)
        simp only [map_add]; abel
    map_smul' := fun c x => by
      refine Prod.ext (Subtype.ext ?_) ?_
      · change c • x.2 - a (c • x.1.1 + b (c • x.2)) = c • (x.2 - a (x.1.1 + b x.2))
        simp only [map_add, map_smul, smul_sub, smul_add]
      · change c • x.1.1 + b (c • x.2) = c • (x.1.1 + b x.2)
        simp only [map_smul, smul_add]
    left_inv := fun x => by
      refine Prod.ext (Subtype.ext ?_) (e1 x)
      change (x.1.1 + b x.2) - b (x.2 - a (x.1.1 + b x.2) + a (x.1.1 + b x.2)) = x.1.1
      rw [e1 x, add_sub_cancel_right]
    right_inv := fun y => by
      refine Prod.ext (Subtype.ext ?_) (e2 y)
      change (y.1.1 + a y.2) - a (y.2 - b (y.1.1 + a y.2) + b (y.1.1 + a y.2)) = y.1.1
      rw [e2 y, add_sub_cancel_right] }⟩

lemma proj_prod_left {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [Module.Projective R (A × B)] : Module.Projective R A :=
  Module.Projective.of_split (LinearMap.inl R A B) (LinearMap.fst R A B) (by ext; simp)

lemma key (d : ℕ) : ∀ (M N : Fin (d + 1) → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (P Q : Fin d → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
    [∀ i, Module.Projective R (P i)] [∀ i, Module.Projective R (Q i)]
    (f : ∀ i : Fin d, P i →ₗ[R] M i.castSucc) (g : ∀ i : Fin d, Q i →ₗ[R] N i.castSucc)
    (_ : ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[R] M i.succ))
    (_ : ∀ i : Fin d, Function.Surjective (g i) ∧ Nonempty (LinearMap.ker (g i) ≃ₗ[R] N i.succ))
    (X Y : Type) [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [Module.Projective R X] [Module.Projective R Y] (_ : (M 0 × X) ≃ₗ[R] (N 0 × Y))
    [Module.Projective R (N (Fin.last d))], Module.Projective R (M (Fin.last d)) := by
  induction d with
  | zero =>
    intro M N _ _ _ _ P Q _ _ _ _ _ _ f g _ _ X Y _ _ _ _ _ _ e _
    have : Module.Projective R (N 0) := ‹Module.Projective R (N (Fin.last 0))›
    have : Module.Projective R (M 0 × X) := Module.Projective.of_equiv e.symm
    exact proj_prod_left (R := R) (A := M 0) (B := X)
  | succ d ih =>
    intro M N _ _ _ _ P Q _ _ _ _ _ _ f g hf hg X Y _ _ _ _ _ _ e hN
    obtain ⟨sf, ⟨ef⟩⟩ := hf 0
    obtain ⟨sg, ⟨eg⟩⟩ := hg 0
    let F : (P 0 × X) →ₗ[R] (M 0 × X) := (f 0).prodMap LinearMap.id
    let G : (Q 0 × Y) →ₗ[R] (M 0 × X) := e.symm.toLinearMap ∘ₗ (g 0).prodMap LinearMap.id
    have hF : Function.Surjective F := by
      rintro ⟨a, x⟩
      obtain ⟨p, hp⟩ := sf a
      exact ⟨(p, x), Prod.ext hp rfl⟩
    have hG : Function.Surjective G := by
      intro z
      obtain ⟨q, hq⟩ := sg (e z).1
      refine ⟨(q, (e z).2), ?_⟩
      have : ((g 0).prodMap LinearMap.id) (q, (e z).2) = e z := Prod.ext hq rfl
      change e.symm (((g 0).prodMap LinearMap.id) (q, (e z).2)) = z
      rw [this, e.symm_apply_apply]
    have kF : LinearMap.ker (f 0) ≃ₗ[R] LinearMap.ker F :=
      LinearEquiv.ofBijective
        (LinearMap.codRestrict (LinearMap.ker F) (LinearMap.inl R (P 0) X ∘ₗ (LinearMap.ker (f 0)).subtype)
          (fun c => by
            have : f 0 c.1 = 0 := c.2
            exact Prod.ext this rfl))
        ⟨fun a b h => Subtype.ext (congrArg (fun z => z.1.1) h), by
          rintro ⟨⟨p, x⟩, h⟩
          have h' : f 0 p = 0 ∧ x = 0 := Prod.ext_iff.1 (show ((f 0).prodMap LinearMap.id) (p, x) = 0 from h)
          exact ⟨⟨p, h'.1⟩, Subtype.ext (Prod.ext rfl h'.2.symm)⟩⟩
    have kG : LinearMap.ker (g 0) ≃ₗ[R] LinearMap.ker G :=
      LinearEquiv.ofBijective
        (LinearMap.codRestrict (LinearMap.ker G) (LinearMap.inl R (Q 0) Y ∘ₗ (LinearMap.ker (g 0)).subtype)
          (fun c => by
            have : g 0 c.1 = 0 := c.2
            have h0 : ((g 0).prodMap (LinearMap.id : Y →ₗ[R] Y)) (c.1, 0) = 0 := Prod.ext this rfl
            exact (congrArg e.symm h0).trans (map_zero e.symm)))
        ⟨fun a b h => Subtype.ext (congrArg (fun z => z.1.1) h), by
          rintro ⟨⟨p, x⟩, h⟩
          have h' : g 0 p = 0 ∧ x = 0 := by
            have h2 : ((g 0).prodMap LinearMap.id) (p, x) = 0 :=
              e.symm.injective (h.trans (map_zero e.symm).symm)
            exact Prod.ext_iff.1 h2
          exact ⟨⟨p, h'.1⟩, Subtype.ext (Prod.ext rfl h'.2.symm)⟩⟩
    obtain ⟨s⟩ := schanuel F G hF hG
    have E : (M (Fin.succ 0) × (Q 0 × Y)) ≃ₗ[R] (N (Fin.succ 0) × (P 0 × X)) :=
      ((ef.symm.trans kF).prodCongr (LinearEquiv.refl R _)).trans
        (s.trans ((kG.symm.trans eg).prodCongr (LinearEquiv.refl R _)))
    have : Module.Projective R (N (Fin.succ (Fin.last d))) := hN
    exact ih (fun i => M i.succ) (fun i => N i.succ) (fun i => P i.succ) (fun i => Q i.succ)
      (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ) (fun i => hg i.succ)
      (Q 0 × Y) (P 0 × X) E

lemma part1 (d : ℕ) (A B C : Type) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (h1 : Chain (R := R) d A B) (h2 : Chain (R := R) d A C)
    (hC : Module.Projective R C) : Module.Projective R B := by
  obtain ⟨M, _, _, P, _, _, _, f, ⟨a⟩, ⟨b⟩, hf⟩ := h1
  obtain ⟨N, _, _, Q, _, _, _, g, ⟨a'⟩, ⟨c⟩, hg⟩ := h2
  have : Module.Projective R (N (Fin.last d)) := Module.Projective.of_equiv c.symm
  have := key d M N P Q f g hf hg PUnit PUnit ((a.trans a'.symm).prodCongr (LinearEquiv.refl R _))
  exact Module.Projective.of_equiv b

lemma finlast [IsNoetherianRing R] (d : ℕ) : ∀ (M : Fin (d + 1) → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (P : Fin d → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    (f : ∀ i : Fin d, P i →ₗ[R] M i.castSucc)
    (_ : ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[R] M i.succ))
    [Module.Finite R (M 0)], Module.Finite R (M (Fin.last d)) := by
  induction d with
  | zero => intro M _ _ P _ _ _ f _ h; exact h
  | succ d ih =>
    intro M _ _ P _ _ _ f hf _
    obtain ⟨_, ⟨e⟩⟩ := hf 0
    have : Module.Finite R (M (Fin.succ 0)) := Module.Finite.equiv e
    exact ih (fun i => M i.succ) (fun i => P i.succ) (fun i => f i.succ) (fun i => hf i.succ)

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_154092.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ d A B C _ _ _ _ _ _ h1 h2 hC
    exact part1 d A B C h1 h2 hC
  · intro R _ _ _ d A B C _ _ _ _ _ _ _ h1 h2 hC
    obtain ⟨M, i1, i2, P, i3, i4, i5, i6, f, ⟨a⟩, ⟨b⟩, hf⟩ := h1
    have hp : Module.Projective R B := part1 d A B C ⟨M, i1, i2, P, i3, i4, i5, f, ⟨a⟩, ⟨b⟩, hf⟩ h2 hC
    have : Module.Finite R (M 0) := Module.Finite.equiv a.symm
    have := finlast d M P f hf
    have : Module.Finite R B := Module.Finite.equiv b
    exact ⟨Module.free_of_flat_of_isLocalRing, this⟩
  · intro k _
    letI : Algebra (DualNumber k) k := (TrivSqZeroExt.fstHom k k k).toRingHom.toAlgebra
    have hsm : ∀ (r : DualNumber k) (x : k), r • x = r.fst * x := fun r x => rfl
    let π : DualNumber k →ₗ[DualNumber k] k :=
      { toFun := fun r => r.fst
        map_add' := fun a b => rfl
        map_smul' := fun a b => by simp [hsm, mul_comm] }
    have hπ : Function.Surjective π := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
    let ι : k →ₗ[DualNumber k] DualNumber k :=
      { toFun := fun x => TrivSqZeroExt.inr x
        map_add' := fun a b => TrivSqZeroExt.inr_add k a b
        map_smul' := fun a b => by
          ext
          · simp [hsm]
          · simp [hsm, DualNumber.snd_mul, mul_comm] }
    have hker : Nonempty (LinearMap.ker π ≃ₗ[DualNumber k] k) := by
      refine ⟨(LinearEquiv.ofBijective (LinearMap.codRestrict (LinearMap.ker π) ι (fun x => by
        change (TrivSqZeroExt.inr x : DualNumber k).fst = 0
        simp)) ⟨fun a b h => ?_, ?_⟩).symm⟩
      · exact TrivSqZeroExt.inr_injective (congrArg Subtype.val h)
      · rintro ⟨r, hr⟩
        have hr' : r.fst = 0 := hr
        refine ⟨r.snd, Subtype.ext ?_⟩
        change TrivSqZeroExt.inr r.snd = r
        ext <;> simp [hr']
    have hchain : ∀ d : ℕ, ∃ (M : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module (DualNumber k) (M i)) (P : Fin d → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module (DualNumber k) (P i)) (_ : ∀ i, Module.Free (DualNumber k) (P i)) (_ : ∀ i, Module.Finite (DualNumber k) (P i)) (f : ∀ i : Fin d, P i →ₗ[DualNumber k] M i.castSucc), Nonempty (M 0 ≃ₗ[DualNumber k] k) ∧ Nonempty (M (Fin.last d) ≃ₗ[DualNumber k] k) ∧ ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[DualNumber k] M i.succ) := by
      intro d
      exact ⟨fun _ => k, inferInstance, inferInstance, fun _ => DualNumber k, inferInstance, inferInstance,
        inferInstance, inferInstance, fun _ => π, ⟨LinearEquiv.refl _ _⟩, ⟨LinearEquiv.refl _ _⟩,
        fun _ => ⟨hπ, hker⟩⟩
    have hnp : ¬ Module.Projective (DualNumber k) k := by
      intro h
      obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
      have h1 : (s 1).fst = 1 := LinearMap.congr_fun hs 1
      have h2 : (DualNumber.eps : DualNumber k) • (1 : k) = 0 := by simp [hsm]
      have h3 : (DualNumber.eps : DualNumber k) * s 1 = 0 := by
        rw [← smul_eq_mul, ← map_smul, h2, map_zero]
      have h4 := congrArg TrivSqZeroExt.snd h3
      simp [DualNumber.snd_mul, h1] at h4
    refine ⟨hchain, hnp, ?_⟩
    rintro ⟨d, K, _, _, hK, h⟩
    obtain ⟨M, i1, i2, P, i3, i4, i5, i6, f, a, b, hf⟩ := hchain d
    exact hnp (part1 d k k K ⟨M, i1, i2, P, i3, i4, fun i => inferInstance, f, a, b, hf⟩ h hK)
