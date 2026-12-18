import OMAStatements.S_mo_112017
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Abel

open OMA.S_mo_112017

namespace OMA.P_mo_112017

universe u

section BuildSeq

private def BuildProp (A : ℕ → Type*) (P0 : A 0 → Prop)
    (Ps : ∀ k, A k → A (k + 1) → Prop) : ∀ k, A k → Prop
  | 0, x => P0 x
  | k + 1, x => ∃ a : A k, Ps k a x

private def buildGo {A : ℕ → Type*} {P0 : A 0 → Prop}
    {Ps : ∀ k, A k → A (k + 1) → Prop}
    (base : { x : A 0 // P0 x })
    (step : ∀ k (x : A k), BuildProp A P0 Ps k x → { y : A (k + 1) // Ps k x y }) :
    ∀ k, { x : A k // BuildProp A P0 Ps k x }
  | 0 => ⟨base.1, base.2⟩
  | k + 1 =>
    let p := buildGo base step k
    let q := step k p.1 p.2
    ⟨q.1, ⟨p.1, q.2⟩⟩

private def buildSeq {A : ℕ → Type*} {P0 : A 0 → Prop}
    {Ps : ∀ k, A k → A (k + 1) → Prop}
    (base : { x : A 0 // P0 x })
    (step : ∀ k (x : A k), BuildProp A P0 Ps k x → { y : A (k + 1) // Ps k x y }) :
    Σ' seq : ∀ k, A k, P0 (seq 0) ∧ ∀ k, Ps k (seq k) (seq (k + 1)) :=
  ⟨fun k => (buildGo base step k).1, base.2,
    fun k => (step k (buildGo base step k).1 (buildGo base step k).2).2⟩

end BuildSeq

section Trace

variable {R : Type u} [Ring R]

private lemma hsTrace_comp_comm {P Q : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (ψ : P →ₗ[R] Q) (χ : Q →ₗ[R] P) :
    hsTrace R P (χ ∘ₗ ψ) = hsTrace R Q (ψ ∘ₗ χ) := by
  classical
  dsimp only [hsTrace]
  set hP := Module.Finite.exists_comp_eq_id_of_projective R P
  set n := hP.choose
  set p := hP.choose_spec.choose
  set i := hP.choose_spec.choose_spec.choose
  have hpi : p ∘ₗ i = LinearMap.id := hP.choose_spec.choose_spec.choose_spec.2.2
  set hQ := Module.Finite.exists_comp_eq_id_of_projective R Q
  set m := hQ.choose
  set q := hQ.choose_spec.choose
  set j := hQ.choose_spec.choose_spec.choose
  have hqj : q ∘ₗ j = LinearMap.id := hQ.choose_spec.choose_spec.choose_spec.2.2
  let A : (Fin n → R) →ₗ[R] (Fin m → R) := j ∘ₗ ψ ∘ₗ p
  let B : (Fin m → R) →ₗ[R] (Fin n → R) := i ∘ₗ χ ∘ₗ q
  have expand_m : ∀ v : Fin m → R, v = ∑ l : Fin m, v l • Pi.single l 1 := by
    intro v; ext l'; simp [Finset.sum_apply, Pi.single_apply]
  have expand_n : ∀ v : Fin n → R, v = ∑ k : Fin n, v k • Pi.single k 1 := by
    intro v; ext k'; simp [Finset.sum_apply, Pi.single_apply]
  have lhs_eq : ∑ k : Fin n, i ((χ ∘ₗ ψ) (p (Pi.single k 1))) k =
      ∑ k : Fin n, ∑ l : Fin m, A (Pi.single k 1) l * B (Pi.single l 1) k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : i ((χ ∘ₗ ψ) (p (Pi.single k 1))) = B (A (Pi.single k 1)) := by
      change i (χ (ψ (p (Pi.single k 1)))) = i (χ (q (j (ψ (p (Pi.single k 1))))))
      have := congrArg (fun f : Q →ₗ[R] Q => i (χ (f (ψ (p (Pi.single k 1)))))) hqj
      simpa using this.symm
    rw [h1]
    conv_lhs => rw [expand_m (A (Pi.single k 1))]
    simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
  have rhs_eq : ∑ l : Fin m, j ((ψ ∘ₗ χ) (q (Pi.single l 1))) l =
      ∑ l : Fin m, ∑ k : Fin n, B (Pi.single l 1) k * A (Pi.single k 1) l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : j ((ψ ∘ₗ χ) (q (Pi.single l 1))) = A (B (Pi.single l 1)) := by
      change j (ψ (χ (q (Pi.single l 1)))) = j (ψ (p (i (χ (q (Pi.single l 1))))))
      have := congrArg (fun f : P →ₗ[R] P => j (ψ (f (χ (q (Pi.single l 1)))))) hpi
      simpa using this.symm
    rw [h1]
    conv_lhs => rw [expand_n (B (Pi.single l 1))]
    simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
  rw [lhs_eq, rhs_eq]
  refine QuotientAddGroup.eq.2 ?_
  rw [neg_add_eq_sub, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k l => A (Pi.single k 1) l * B (Pi.single l 1) k), ← Finset.sum_sub_distrib]
  refine sum_mem fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine sum_mem fun k _ => ?_
  exact AddSubgroup.subset_closure ⟨(B (Pi.single l 1) k, A (Pi.single k 1) l), rfl⟩

private lemma hsTrace_add {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (φ₁ φ₂ : P →ₗ[R] P) :
    hsTrace R P (φ₁ + φ₂) = hsTrace R P φ₁ + hsTrace R P φ₂ := by
  dsimp only [hsTrace]
  simp only [LinearMap.add_apply, map_add, Pi.add_apply, Finset.sum_add_distrib,
    QuotientAddGroup.mk_add]

private lemma hsTrace_zero {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] :
    hsTrace R P (0 : P →ₗ[R] P) = 0 := by
  dsimp only [hsTrace]
  simp [QuotientAddGroup.mk_zero]

private lemma hsTrace_sub {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (φ₁ φ₂ : P →ₗ[R] P) :
    hsTrace R P (φ₁ - φ₂) = hsTrace R P φ₁ - hsTrace R P φ₂ := by
  have h := hsTrace_add (R := R) (φ₁ - φ₂) φ₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma hsTrace_subsingleton {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] [Subsingleton P] (φ : P →ₗ[R] P) :
    hsTrace R P φ = 0 := by
  rw [Subsingleton.elim φ 0, hsTrace_zero]

private lemma hsTrace_prod {P Q : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    [Module.Finite R (P × Q)] [Module.Projective R (P × Q)]
    (φ : P × Q →ₗ[R] P × Q) :
    hsTrace R (P × Q) φ =
      hsTrace R P (LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q) +
      hsTrace R Q (LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q) := by
  have hφ : φ =
      LinearMap.inl R P Q ∘ₗ (LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q) ∘ₗ LinearMap.fst R P Q +
      LinearMap.inl R P Q ∘ₗ (LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q) ∘ₗ LinearMap.snd R P Q +
      LinearMap.inr R P Q ∘ₗ (LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q) ∘ₗ LinearMap.fst R P Q +
      LinearMap.inr R P Q ∘ₗ (LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q) ∘ₗ LinearMap.snd R P Q := by
    refine LinearMap.ext fun ⟨a, b⟩ => Prod.ext ?_ ?_
    · have hab : (a, b) = (a, (0 : Q)) + ((0 : P), b) := by simp
      conv_lhs => rw [hab, map_add]
      simp
    · have hab : (a, b) = (a, (0 : Q)) + ((0 : P), b) := by simp
      conv_lhs => rw [hab, map_add]
      simp
  conv_lhs => rw [hφ]
  rw [hsTrace_add, hsTrace_add, hsTrace_add]
  have t1 : hsTrace R (P × Q)
      (LinearMap.inl R P Q ∘ₗ (LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q) ∘ₗ LinearMap.fst R P Q) =
      hsTrace R P (LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q) := by
    rw [hsTrace_comp_comm (R := R) ((LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q) ∘ₗ LinearMap.fst R P Q)
      (LinearMap.inl R P Q)]
    have h1 : (((LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q) ∘ₗ LinearMap.fst R P Q) ∘ₗ
        LinearMap.inl R P Q) = LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q := by
      refine LinearMap.ext fun a => by simp
    rw [h1]
  have t2 : hsTrace R (P × Q)
      (LinearMap.inl R P Q ∘ₗ (LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q) ∘ₗ LinearMap.snd R P Q) = 0 := by
    rw [hsTrace_comp_comm (R := R) ((LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q) ∘ₗ LinearMap.snd R P Q)
      (LinearMap.inl R P Q)]
    have h2 : (((LinearMap.fst R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q) ∘ₗ LinearMap.snd R P Q) ∘ₗ
        LinearMap.inl R P Q) = 0 := by
      refine LinearMap.ext fun a => ?_
      change LinearMap.fst R P Q (φ (LinearMap.inr R P Q (0 : Q))) = 0
      rw [map_zero, map_zero, map_zero]
    rw [h2, hsTrace_zero]
  have t3 : hsTrace R (P × Q)
      (LinearMap.inr R P Q ∘ₗ (LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q) ∘ₗ LinearMap.fst R P Q) = 0 := by
    rw [hsTrace_comp_comm (R := R) ((LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q) ∘ₗ LinearMap.fst R P Q)
      (LinearMap.inr R P Q)]
    have h3 : (((LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inl R P Q) ∘ₗ LinearMap.fst R P Q) ∘ₗ
        LinearMap.inr R P Q) = 0 := by
      refine LinearMap.ext fun b => ?_
      change LinearMap.snd R P Q (φ (LinearMap.inl R P Q (0 : P))) = 0
      rw [map_zero, map_zero, map_zero]
    rw [h3, hsTrace_zero]
  have t4 : hsTrace R (P × Q)
      (LinearMap.inr R P Q ∘ₗ (LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q) ∘ₗ LinearMap.snd R P Q) =
      hsTrace R Q (LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q) := by
    rw [hsTrace_comp_comm (R := R) ((LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q) ∘ₗ LinearMap.snd R P Q)
      (LinearMap.inr R P Q)]
    have h4 : (((LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q) ∘ₗ LinearMap.snd R P Q) ∘ₗ
        LinearMap.inr R P Q) = LinearMap.snd R P Q ∘ₗ φ ∘ₗ LinearMap.inr R P Q := by
      refine LinearMap.ext fun b => by simp
    rw [h4]
  rw [t1, t2, t3, t4, add_zero, add_zero]

end Trace

section Lifting

variable {R : Type u} [Ring R]

private lemma lift_into_range {A B C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module.Projective R B]
    [AddCommGroup C] [Module R C]
    (g : A →ₗ[R] C) (f : B →ₗ[R] C) (hmem : ∀ x, f x ∈ LinearMap.range g) :
    ∃ h : B →ₗ[R] A, g ∘ₗ h = f := by
  let f' := f.codRestrict (LinearMap.range g) hmem
  have hlift := Module.projective_lifting_property g.rangeRestrict f'
    (LinearMap.surjective_rangeRestrict g)
  refine ⟨hlift.choose, LinearMap.ext fun x => ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hlift.choose_spec x)
  simpa [f'] using this

private lemma lift_to_res {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : FinFGPRes R M) (Q : FinFGPRes R N)
    (f : M →ₗ[R] N) :
    ∃ (φ : ∀ k, @LinearMap R R _ _ (RingHom.id R) (P.P k) (Q.P k)
        (P.addCommGroup k).toAddCommMonoid (Q.addCommGroup k).toAddCommMonoid
        (P.module k) (Q.module k)),
      (letI := P.addCommGroup 0; letI := P.module 0
       letI := Q.addCommGroup 0; letI := Q.module 0
       Q.aug ∘ₗ φ 0 = f ∘ₗ P.aug) ∧
      (∀ k,
       letI := P.addCommGroup k; letI := P.module k
       letI := P.addCommGroup (k + 1); letI := P.module (k + 1)
       letI := Q.addCommGroup k; letI := Q.module k
       letI := Q.addCommGroup (k + 1); letI := Q.module (k + 1)
       Q.d k ∘ₗ φ (k + 1) = φ k ∘ₗ P.d k) := by
  let A : ℕ → Type u := fun k =>
    letI := P.addCommGroup k; letI := P.module k
    letI := Q.addCommGroup k; letI := Q.module k
    P.P k →ₗ[R] Q.P k
  let P0 : A 0 → Prop := fun φ0 =>
    letI := P.addCommGroup 0; letI := P.module 0
    letI := Q.addCommGroup 0; letI := Q.module 0
    Q.aug ∘ₗ φ0 = f ∘ₗ P.aug
  let Ps : ∀ k, A k → A (k + 1) → Prop := fun k φk φk1 =>
    letI := P.addCommGroup k; letI := P.module k
    letI := P.addCommGroup (k + 1); letI := P.module (k + 1)
    letI := Q.addCommGroup k; letI := Q.module k
    letI := Q.addCommGroup (k + 1); letI := Q.module (k + 1)
    Q.d k ∘ₗ φk1 = φk ∘ₗ P.d k
  have step0 : ∃ φ0 : A 0, P0 φ0 := by
    letI := P.addCommGroup 0; letI := P.module 0; letI := P.projective 0
    letI := Q.addCommGroup 0; letI := Q.module 0
    exact Module.projective_lifting_property Q.aug (f ∘ₗ P.aug) Q.surj_aug
  have stepS : ∀ k (x : A k), BuildProp A P0 Ps k x → { y : A (k + 1) // Ps k x y } := by
    intro k
    cases k with
    | zero =>
      intro x ok
      letI := P.addCommGroup 0; letI := P.module 0
      letI := P.addCommGroup 1; letI := P.module 1; letI := P.projective 1
      letI := Q.addCommGroup 0; letI := Q.module 0
      letI := Q.addCommGroup 1; letI := Q.module 1
      have hmem : ∀ z, (x ∘ₗ P.d 0) z ∈ LinearMap.range (Q.d 0) := by
        intro z
        rw [Q.exact_zero, LinearMap.mem_ker]
        have ok' : P0 x := ok
        have hc : Q.aug (x (P.d 0 z)) = f (P.aug (P.d 0 z)) := LinearMap.congr_fun ok' (P.d 0 z)
        change Q.aug (x (P.d 0 z)) = 0
        rw [hc]
        have hker : P.d 0 z ∈ LinearMap.ker P.aug := by
          rw [← P.exact_zero]; exact LinearMap.mem_range_self _ z
        rw [LinearMap.mem_ker.1 hker, map_zero]
      have hl := lift_into_range (R := R) (Q.d 0) (x ∘ₗ P.d 0) hmem
      exact ⟨hl.choose, hl.choose_spec⟩
    | succ r =>
      intro x ok
      letI := P.addCommGroup r; letI := P.module r
      letI := P.addCommGroup (r + 1); letI := P.module (r + 1)
      letI := P.addCommGroup (r + 2); letI := P.module (r + 2); letI := P.projective (r + 2)
      letI := Q.addCommGroup r; letI := Q.module r
      letI := Q.addCommGroup (r + 1); letI := Q.module (r + 1)
      letI := Q.addCommGroup (r + 2); letI := Q.module (r + 2)
      have hmem : ∀ z, (x ∘ₗ P.d (r + 1)) z ∈ LinearMap.range (Q.d (r + 1)) := by
        intro z
        obtain ⟨a, hx⟩ := ok
        rw [Q.exact_succ r, LinearMap.mem_ker]
        have hc : Q.d r (x (P.d (r + 1) z)) = a (P.d r (P.d (r + 1) z)) :=
          LinearMap.congr_fun hx (P.d (r + 1) z)
        change Q.d r (x (P.d (r + 1) z)) = 0
        rw [hc]
        have hker : P.d (r + 1) z ∈ LinearMap.ker (P.d r) := by
          rw [← P.exact_succ r]; exact LinearMap.mem_range_self _ z
        rw [LinearMap.mem_ker.1 hker, map_zero]
      have hl := lift_into_range (R := R) (Q.d (r + 1)) (x ∘ₗ P.d (r + 1)) hmem
      exact ⟨hl.choose, hl.choose_spec⟩
  exact ⟨(buildSeq ⟨step0.choose, step0.choose_spec⟩ stepS).1,
    (buildSeq ⟨step0.choose, step0.choose_spec⟩ stepS).2⟩

private lemma exists_lift {M : Type u} [AddCommGroup M] [Module R M]
    (P : FinFGPRes R M) (f : M →ₗ[R] M) : Nonempty (ResLift P f) := by
  obtain ⟨φ, h0, hd⟩ := lift_to_res P P f
  exact ⟨⟨φ, h0, hd⟩⟩

private lemma altTrace_eq_of_le {M : Type u} [AddCommGroup M] [Module R M]
    (P : FinFGPRes R M) {f : M →ₗ[R] M} (L : ResLift P f) {N : ℕ} (hN : P.bound ≤ N) :
    altTrace P L = ∑ k ∈ Finset.range N,
      letI := P.addCommGroup k; letI := P.module k
      letI := P.finite k; letI := P.projective k
      (-1 : ℤ) ^ k • hsTrace R (P.P k) (L.map k) := by
  dsimp only [altTrace]
  refine Finset.sum_subset (Finset.range_mono hN) fun k hk1 hk2 => ?_
  rw [Finset.mem_range] at hk2
  have hle : P.bound ≤ k := Nat.le_of_not_lt hk2
  letI := P.addCommGroup k; letI := P.module k
  letI := P.finite k; letI := P.projective k
  haveI : Subsingleton (P.P k) := P.vanish k hle
  rw [hsTrace_subsingleton (R := R) (L.map k), smul_zero]

private lemma altTrace_zero_of_lift_zero {M : Type u} [AddCommGroup M] [Module R M]
    (P : FinFGPRes R M) (L : ResLift P (0 : M →ₗ[R] M)) :
    altTrace P L = 0 := by
  let A : ℕ → Type u := fun k =>
    letI := P.addCommGroup k; letI := P.module k
    letI := P.addCommGroup (k + 1); letI := P.module (k + 1)
    P.P k →ₗ[R] P.P (k + 1)
  let P0 : A 0 → Prop := fun h0 =>
    letI := P.addCommGroup 0; letI := P.module 0
    letI := P.addCommGroup 1; letI := P.module 1
    P.d 0 ∘ₗ h0 = L.map 0
  let Ps : ∀ k, A k → A (k + 1) → Prop := fun k hk hk1 =>
    letI := P.addCommGroup k; letI := P.module k
    letI := P.addCommGroup (k + 1); letI := P.module (k + 1)
    letI := P.addCommGroup (k + 2); letI := P.module (k + 2)
    P.d (k + 1) ∘ₗ hk1 = L.map (k + 1) - hk ∘ₗ P.d k
  have base : { h0 : A 0 // P0 h0 } := by
    letI := P.addCommGroup 0; letI := P.module 0; letI := P.projective 0
    letI := P.addCommGroup 1; letI := P.module 1
    have hmem : ∀ x, L.map 0 x ∈ LinearMap.range (P.d 0) := by
      intro x
      rw [P.exact_zero, LinearMap.mem_ker]
      have := LinearMap.congr_fun L.comm_aug x
      simpa using this
    have hl := lift_into_range (R := R) (P.d 0) (L.map 0) hmem
    exact ⟨hl.choose, hl.choose_spec⟩
  have stepS : ∀ k (x : A k), BuildProp A P0 Ps k x → { y : A (k + 1) // Ps k x y } := by
    intro k
    cases k with
    | zero =>
      intro x ok
      letI := P.addCommGroup 0; letI := P.module 0
      letI := P.addCommGroup 1; letI := P.module 1; letI := P.projective 1
      letI := P.addCommGroup 2; letI := P.module 2
      have hmem : ∀ z, (L.map 1 - x ∘ₗ P.d 0) z ∈ LinearMap.range (P.d 1) := by
        intro z
        rw [P.exact_succ 0, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
        have h1 : P.d 0 (L.map 1 z) = L.map 0 (P.d 0 z) := LinearMap.congr_fun (L.comm_d 0) z
        rw [h1]
        have ok' : P0 x := ok
        exact (LinearMap.congr_fun ok' (P.d 0 z)).symm
      have hl := lift_into_range (R := R) (P.d 1) (L.map 1 - x ∘ₗ P.d 0) hmem
      exact ⟨hl.choose, hl.choose_spec⟩
    | succ r =>
      intro x ok
      letI := P.addCommGroup r; letI := P.module r
      letI := P.addCommGroup (r + 1); letI := P.module (r + 1)
      letI := P.addCommGroup (r + 2); letI := P.module (r + 2); letI := P.projective (r + 2)
      letI := P.addCommGroup (r + 3); letI := P.module (r + 3)
      have hmem : ∀ z, (L.map (r + 2) - x ∘ₗ P.d (r + 1)) z ∈ LinearMap.range (P.d (r + 2)) := by
        intro z
        obtain ⟨a, hx⟩ := ok
        rw [P.exact_succ (r + 1), LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
        have h1 : P.d (r + 1) (L.map (r + 2) z) = L.map (r + 1) (P.d (r + 1) z) :=
          LinearMap.congr_fun (L.comm_d (r + 1)) z
        rw [h1]
        have h2 : P.d (r + 1) (x (P.d (r + 1) z)) =
            (L.map (r + 1) - a ∘ₗ P.d r) (P.d (r + 1) z) :=
          LinearMap.congr_fun hx (P.d (r + 1) z)
        change L.map (r + 1) (P.d (r + 1) z) = P.d (r + 1) (x (P.d (r + 1) z))
        rw [h2, LinearMap.sub_apply, LinearMap.comp_apply]
        have hker : P.d (r + 1) z ∈ LinearMap.ker (P.d r) := by
          rw [← P.exact_succ r]; exact LinearMap.mem_range_self _ z
        rw [LinearMap.mem_ker.1 hker, map_zero, sub_zero]
      have hl := lift_into_range (R := R) (P.d (r + 2)) (L.map (r + 2) - x ∘ₗ P.d (r + 1)) hmem
      exact ⟨hl.choose, hl.choose_spec⟩
  let res := buildSeq base stepS
  let h := res.1
  have hh0 : P0 (h 0) := res.2.1
  have hhs : ∀ k, Ps k (h k) (h (k + 1)) := res.2.2
  let T : ℕ → R ⧸ commutatorSubgroup R := fun k =>
    letI := P.addCommGroup k; letI := P.module k
    letI := P.finite k; letI := P.projective k
    letI := P.addCommGroup (k + 1); letI := P.module (k + 1)
    letI := P.finite (k + 1); letI := P.projective (k + 1)
    hsTrace R (P.P (k + 1)) (h k ∘ₗ P.d k)
  let g : ℕ → R ⧸ commutatorSubgroup R
    | 0 => 0
    | k + 1 => (-1 : ℤ) ^ k • T k
  have hterm : ∀ k,
      (letI := P.addCommGroup k; letI := P.module k
       letI := P.finite k; letI := P.projective k
       (-1 : ℤ) ^ k • hsTrace R (P.P k) (L.map k)) = g (k + 1) - g k := by
    intro k
    cases k with
    | zero =>
      letI := P.addCommGroup 0; letI := P.module 0
      letI := P.finite 0; letI := P.projective 0
      letI := P.addCommGroup 1; letI := P.module 1
      letI := P.finite 1; letI := P.projective 1
      have h0 : L.map 0 = P.d 0 ∘ₗ h 0 := hh0.symm
      dsimp only [g, T]
      rw [sub_zero, pow_zero, one_zsmul, one_zsmul, h0]
      exact hsTrace_comp_comm (R := R) (h 0) (P.d 0)
    | succ m =>
      letI := P.addCommGroup m; letI := P.module m
      letI := P.finite m; letI := P.projective m
      letI := P.addCommGroup (m + 1); letI := P.module (m + 1)
      letI := P.finite (m + 1); letI := P.projective (m + 1)
      letI := P.addCommGroup (m + 2); letI := P.module (m + 2)
      letI := P.finite (m + 2); letI := P.projective (m + 2)
      have hm : L.map (m + 1) = P.d (m + 1) ∘ₗ h (m + 1) + h m ∘ₗ P.d m :=
        (sub_eq_iff_eq_add.1 (hhs m).symm)
      have hpow : (-1 : ℤ) ^ (m + 1) = - ((-1 : ℤ) ^ m) := by rw [pow_succ, mul_neg_one]
      dsimp only [g, T]
      rw [hm, hsTrace_add, hsTrace_comp_comm (R := R) (h (m + 1)) (P.d (m + 1))]
      rw [zsmul_add]
      conv_lhs => rhs; rw [hpow, neg_zsmul]
      rw [← sub_eq_add_neg]
  dsimp only [altTrace]
  simp_rw [hterm]
  rw [Finset.sum_range_sub g P.bound]
  cases hb : P.bound with
  | zero => simp [g]
  | succ b =>
    simp only [g, T, sub_zero]
    letI := P.addCommGroup b; letI := P.module b
    letI := P.finite b; letI := P.projective b
    letI := P.addCommGroup (b + 1); letI := P.module (b + 1)
    letI := P.finite (b + 1); letI := P.projective (b + 1)
    haveI : Subsingleton (P.P (b + 1)) := P.vanish (b + 1) (by omega)
    rw [hsTrace_subsingleton (R := R), smul_zero]

private lemma altTrace_eq_of_lift {M : Type u} [AddCommGroup M] [Module R M]
    (P : FinFGPRes R M) (f : M →ₗ[R] M) (L₁ L₂ : ResLift P f) :
    altTrace P L₁ = altTrace P L₂ := by
  let Ldiff : ResLift P (0 : M →ₗ[R] M) :=
    { map := fun k =>
        letI := P.addCommGroup k; letI := P.module k
        L₁.map k - L₂.map k
      comm_aug := by
        letI := P.addCommGroup 0; letI := P.module 0
        rw [LinearMap.comp_sub, L₁.comm_aug, L₂.comm_aug, sub_self, LinearMap.zero_comp]
      comm_d := fun k => by
        letI := P.addCommGroup k; letI := P.module k
        letI := P.addCommGroup (k + 1); letI := P.module (k + 1)
        rw [LinearMap.comp_sub, LinearMap.sub_comp, L₁.comm_d, L₂.comm_d] }
  have hsub : altTrace P L₁ - altTrace P L₂ = altTrace P Ldiff := by
    dsimp only [altTrace, Ldiff]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    letI := P.addCommGroup k; letI := P.module k
    letI := P.finite k; letI := P.projective k
    rw [hsTrace_sub, zsmul_sub]
  rw [altTrace_zero_of_lift_zero P Ldiff] at hsub
  exact sub_eq_zero.1 hsub

private lemma altTrace_eq_of_res {M : Type u} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (P Q : FinFGPRes R M) (LP : ResLift P f) (LQ : ResLift Q f) :
    altTrace P LP = altTrace Q LQ := by
  obtain ⟨φ, hφ0, hφd⟩ := lift_to_res P Q LinearMap.id
  obtain ⟨ψ, hψ0, hψd⟩ := lift_to_res Q P LinearMap.id
  let LP' : ResLift P f :=
    { map := fun k =>
        letI := P.addCommGroup k; letI := P.module k
        letI := Q.addCommGroup k; letI := Q.module k
        LP.map k ∘ₗ ψ k ∘ₗ φ k
      comm_aug := by
        letI := P.addCommGroup 0; letI := P.module 0
        letI := Q.addCommGroup 0; letI := Q.module 0
        ext x
        have c1 := LinearMap.congr_fun LP.comm_aug (ψ 0 (φ 0 x))
        have c2 := LinearMap.congr_fun hψ0 (φ 0 x)
        have c3 := LinearMap.congr_fun hφ0 x
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at c1 c2 c3 ⊢
        rw [c1, c2, c3]
      comm_d := fun k => by
        letI := P.addCommGroup k; letI := P.module k
        letI := P.addCommGroup (k + 1); letI := P.module (k + 1)
        letI := Q.addCommGroup k; letI := Q.module k
        letI := Q.addCommGroup (k + 1); letI := Q.module (k + 1)
        ext x
        have c1 := LinearMap.congr_fun (LP.comm_d k) (ψ (k + 1) (φ (k + 1) x))
        have c2 := LinearMap.congr_fun (hψd k) (φ (k + 1) x)
        have c3 := LinearMap.congr_fun (hφd k) x
        simp only [LinearMap.comp_apply] at c1 c2 c3 ⊢
        rw [c1, c2, c3] }
  let LQ' : ResLift Q f :=
    { map := fun k =>
        letI := P.addCommGroup k; letI := P.module k
        letI := Q.addCommGroup k; letI := Q.module k
        φ k ∘ₗ LP.map k ∘ₗ ψ k
      comm_aug := by
        letI := P.addCommGroup 0; letI := P.module 0
        letI := Q.addCommGroup 0; letI := Q.module 0
        ext x
        have c1 := LinearMap.congr_fun hφ0 (LP.map 0 (ψ 0 x))
        have c2 := LinearMap.congr_fun LP.comm_aug (ψ 0 x)
        have c3 := LinearMap.congr_fun hψ0 x
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at c1 c2 c3 ⊢
        rw [c1, c2, c3]
      comm_d := fun k => by
        letI := P.addCommGroup k; letI := P.module k
        letI := P.addCommGroup (k + 1); letI := P.module (k + 1)
        letI := Q.addCommGroup k; letI := Q.module k
        letI := Q.addCommGroup (k + 1); letI := Q.module (k + 1)
        ext x
        have c1 := LinearMap.congr_fun (hφd k) (LP.map (k + 1) (ψ (k + 1) x))
        have c2 := LinearMap.congr_fun (LP.comm_d k) (ψ (k + 1) x)
        have c3 := LinearMap.congr_fun (hψd k) x
        simp only [LinearMap.comp_apply] at c1 c2 c3 ⊢
        rw [c1, c2, c3] }
  rw [altTrace_eq_of_lift P f LP LP', altTrace_eq_of_lift Q f LQ LQ']
  rw [altTrace_eq_of_le P LP' (le_max_left P.bound Q.bound),
      altTrace_eq_of_le Q LQ' (le_max_right P.bound Q.bound)]
  refine Finset.sum_congr rfl fun k _ => ?_
  letI := P.addCommGroup k; letI := P.module k; letI := P.finite k; letI := P.projective k
  letI := Q.addCommGroup k; letI := Q.module k; letI := Q.finite k; letI := Q.projective k
  refine congrArg ((-1 : ℤ) ^ k • ·) ?_
  dsimp only [LP', LQ']
  have hassoc : (LP.map k ∘ₗ ψ k ∘ₗ φ k : P.P k →ₗ[R] P.P k) = (LP.map k ∘ₗ ψ k) ∘ₗ φ k := by
    ext x; rfl
  rw [hassoc]
  exact hsTrace_comp_comm (R := R) (φ k) (LP.map k ∘ₗ ψ k)

end Lifting

section Horseshoe

variable {R : Type u} [Ring R]

private lemma horseshoe_additivity
    {M' M M'' : Type u} [AddCommGroup M'] [Module R M']
    [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M'']
    (ι : M' →ₗ[R] M) (π : M →ₗ[R] M'')
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π)
    (f' : M' →ₗ[R] M') (f : M →ₗ[R] M) (f'' : M'' →ₗ[R] M'')
    (hcomm₁ : f ∘ₗ ι = ι ∘ₗ f') (hcomm₂ : π ∘ₗ f = f'' ∘ₗ π)
    (P' : FinFGPRes R M') (P'' : FinFGPRes R M'') :
    ∃ P : FinFGPRes R M, ∀ (LP' : ResLift P' f') (LP : ResLift P f) (LP'' : ResLift P'' f''),
      altTrace P LP = altTrace P' LP' + altTrace P'' LP'' := by
  have hs₀_ex : ∃ s₀ : (letI := P''.addCommGroup 0; letI := P''.module 0; P''.P 0 →ₗ[R] M),
      (letI := P''.addCommGroup 0; letI := P''.module 0; π ∘ₗ s₀ = P''.aug) := by
    letI := P''.addCommGroup 0; letI := P''.module 0; letI := P''.projective 0
    exact Module.projective_lifting_property π P''.aug hπ
  let s₀ := hs₀_ex.choose
  have hs₀ : (letI := P''.addCommGroup 0; letI := P''.module 0; π ∘ₗ s₀ = P''.aug) :=
    hs₀_ex.choose_spec
  let aug0 : (letI := P'.addCommGroup 0; letI := P'.module 0
              letI := P''.addCommGroup 0; letI := P''.module 0
              P'.P 0 × P''.P 0 →ₗ[R] M) :=
    letI := P'.addCommGroup 0; letI := P'.module 0
    letI := P''.addCommGroup 0; letI := P''.module 0
    (ι ∘ₗ P'.aug).coprod s₀
  have hsurj_aug : Function.Surjective aug0 := by
    letI := P'.addCommGroup 0; letI := P'.module 0
    letI := P''.addCommGroup 0; letI := P''.module 0
    intro m
    obtain ⟨x'', hx''⟩ := P''.surj_aug (π m)
    have hker : m - s₀ x'' ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply π s₀, hs₀, hx'', sub_self]
    rw [← hex] at hker
    obtain ⟨y', hy'⟩ := hker
    obtain ⟨x', hx'⟩ := P'.surj_aug y'
    exact ⟨(x', x''), by simp [aug0, hx', hy']⟩
  have hmem_im : ∀ m, π m = 0 →
      (letI := P'.addCommGroup 0; letI := P'.module 0
       m ∈ LinearMap.range (ι ∘ₗ P'.aug)) := by
    intro m hm
    letI := P'.addCommGroup 0; letI := P'.module 0
    have hker : m ∈ LinearMap.range ι := hex ▸ LinearMap.mem_ker.2 hm
    obtain ⟨y', hy'⟩ := hker
    obtain ⟨x', hx'⟩ := P'.surj_aug y'
    exact ⟨x', by simp [hx', hy']⟩
  let Aδ : ℕ → Type u := fun k =>
    letI := P'.addCommGroup k; letI := P'.module k
    letI := P''.addCommGroup (k + 1); letI := P''.module (k + 1)
    P''.P (k + 1) →ₗ[R] P'.P k
  let Pδ0 : Aδ 0 → Prop := fun δ0 =>
    letI := P'.addCommGroup 0; letI := P'.module 0
    letI := P''.addCommGroup 0; letI := P''.module 0
    letI := P''.addCommGroup 1; letI := P''.module 1
    (ι ∘ₗ P'.aug) ∘ₗ δ0 = - (s₀ ∘ₗ P''.d 0)
  let Pδs : ∀ k, Aδ k → Aδ (k + 1) → Prop := fun k δk δk1 =>
    letI := P'.addCommGroup k; letI := P'.module k
    letI := P'.addCommGroup (k + 1); letI := P'.module (k + 1)
    letI := P''.addCommGroup (k + 1); letI := P''.module (k + 1)
    letI := P''.addCommGroup (k + 2); letI := P''.module (k + 2)
    P'.d k ∘ₗ δk1 = - (δk ∘ₗ P''.d (k + 1))
  have baseδ : { δ0 : Aδ 0 // Pδ0 δ0 } := by
    letI := P'.addCommGroup 0; letI := P'.module 0
    letI := P''.addCommGroup 0; letI := P''.module 0
    letI := P''.addCommGroup 1; letI := P''.module 1; letI := P''.projective 1
    have hmem : ∀ x'', (- (s₀ ∘ₗ P''.d 0)) x'' ∈ LinearMap.range (ι ∘ₗ P'.aug) := by
      intro x''
      refine hmem_im _ ?_
      rw [LinearMap.neg_apply, map_neg, LinearMap.comp_apply,
        ← LinearMap.comp_apply π s₀, hs₀]
      have hker : P''.d 0 x'' ∈ LinearMap.ker P''.aug := by
        rw [← P''.exact_zero]; exact LinearMap.mem_range_self _ x''
      rw [LinearMap.mem_ker.1 hker, neg_zero]
    have hl := lift_into_range (R := R) (ι ∘ₗ P'.aug) (- (s₀ ∘ₗ P''.d 0)) hmem
    exact ⟨hl.choose, hl.choose_spec⟩
  have stepδ : ∀ k (x : Aδ k), BuildProp Aδ Pδ0 Pδs k x → { y : Aδ (k + 1) // Pδs k x y } := by
    intro k
    cases k with
    | zero =>
      intro x ok
      letI := P'.addCommGroup 0; letI := P'.module 0
      letI := P'.addCommGroup 1; letI := P'.module 1
      letI := P''.addCommGroup 0; letI := P''.module 0
      letI := P''.addCommGroup 1; letI := P''.module 1
      letI := P''.addCommGroup 2; letI := P''.module 2; letI := P''.projective 2
      have hmem : ∀ x'', (- (x ∘ₗ P''.d 1)) x'' ∈ LinearMap.range (P'.d 0) := by
        intro x''
        rw [P'.exact_zero, LinearMap.mem_ker]
        apply hι
        have ok' : Pδ0 x := ok
        have hok := LinearMap.congr_fun ok' (P''.d 1 x'')
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.neg_apply,
          LinearMap.comp_apply] at hok
        rw [map_zero, LinearMap.neg_apply, map_neg, map_neg, LinearMap.comp_apply, hok, neg_neg]
        have hker : P''.d 1 x'' ∈ LinearMap.ker (P''.d 0) := by
          rw [← P''.exact_succ 0]; exact LinearMap.mem_range_self _ x''
        rw [LinearMap.mem_ker.1 hker, map_zero]
      have hl := lift_into_range (R := R) (P'.d 0) (- (x ∘ₗ P''.d 1)) hmem
      exact ⟨hl.choose, hl.choose_spec⟩
    | succ r =>
      intro x ok
      letI := P'.addCommGroup r; letI := P'.module r
      letI := P'.addCommGroup (r + 1); letI := P'.module (r + 1)
      letI := P'.addCommGroup (r + 2); letI := P'.module (r + 2)
      letI := P''.addCommGroup (r + 1); letI := P''.module (r + 1)
      letI := P''.addCommGroup (r + 2); letI := P''.module (r + 2)
      letI := P''.addCommGroup (r + 3); letI := P''.module (r + 3); letI := P''.projective (r + 3)
      have hmem : ∀ x'', (- (x ∘ₗ P''.d (r + 2))) x'' ∈ LinearMap.range (P'.d (r + 1)) := by
        intro x''
        obtain ⟨a, hx⟩ := ok
        rw [P'.exact_succ r, LinearMap.mem_ker]
        rw [LinearMap.neg_apply, map_neg, LinearMap.comp_apply,
          ← LinearMap.comp_apply (P'.d r) x, hx]
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, neg_neg]
        have hker : P''.d (r + 2) x'' ∈ LinearMap.ker (P''.d (r + 1)) := by
          rw [← P''.exact_succ (r + 1)]; exact LinearMap.mem_range_self _ x''
        rw [LinearMap.mem_ker.1 hker, map_zero]
      have hl := lift_into_range (R := R) (P'.d (r + 1)) (- (x ∘ₗ P''.d (r + 2))) hmem
      exact ⟨hl.choose, hl.choose_spec⟩
  let δres := buildSeq baseδ stepδ
  let δ := δres.1
  have hδ0 : Pδ0 (δ 0) := δres.2.1
  have hδs : ∀ k, Pδs k (δ k) (δ (k + 1)) := δres.2.2
  let d_prod : ∀ k,
      (letI := P'.addCommGroup k; letI := P'.module k
       letI := P'.addCommGroup (k + 1); letI := P'.module (k + 1)
       letI := P''.addCommGroup k; letI := P''.module k
       letI := P''.addCommGroup (k + 1); letI := P''.module (k + 1)
       P'.P (k + 1) × P''.P (k + 1) →ₗ[R] P'.P k × P''.P k) := fun k =>
    letI := P'.addCommGroup k; letI := P'.module k
    letI := P'.addCommGroup (k + 1); letI := P'.module (k + 1)
    letI := P''.addCommGroup k; letI := P''.module k
    letI := P''.addCommGroup (k + 1); letI := P''.module (k + 1)
    (P'.d k).prodMap (P''.d k) +
      LinearMap.inl R (P'.P k) (P''.P k) ∘ₗ δ k ∘ₗ LinearMap.snd R (P'.P (k + 1)) (P''.P (k + 1))
  have hex0 : (letI := P'.addCommGroup 0; letI := P'.module 0
               letI := P'.addCommGroup 1; letI := P'.module 1
               letI := P''.addCommGroup 0; letI := P''.module 0
               letI := P''.addCommGroup 1; letI := P''.module 1
               LinearMap.range (d_prod 0) = LinearMap.ker aug0) := by
    letI := P'.addCommGroup 0; letI := P'.module 0
    letI := P'.addCommGroup 1; letI := P'.module 1
    letI := P''.addCommGroup 0; letI := P''.module 0
    letI := P''.addCommGroup 1; letI := P''.module 1
    ext ⟨y', y''⟩
    constructor
    · rintro ⟨⟨x', x''⟩, hxy⟩
      rw [← hxy, LinearMap.mem_ker]
      have h1 : P'.aug (P'.d 0 x') = 0 := by
        rw [← LinearMap.mem_ker, ← P'.exact_zero]; exact LinearMap.mem_range_self _ x'
      have h2 := LinearMap.congr_fun hδ0 x''
      simp only [d_prod, aug0, LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.comp_apply,
        LinearMap.inl_apply, LinearMap.snd_apply, LinearMap.coprod_apply, Prod.mk_add_mk,
        add_zero, map_add, h1, map_zero, zero_add]
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h2
      rw [h2, neg_add_cancel]
    · intro hy
      rw [LinearMap.mem_ker] at hy
      have hpi : P''.aug y'' = 0 := by
        have := congrArg π hy
        rw [map_zero] at this
        have hcomp : π (aug0 (y', y'')) = P''.aug y'' := by
          simp only [aug0, LinearMap.coprod_apply, LinearMap.comp_apply, map_add]
          have hpi_im : π (ι (P'.aug y')) = 0 := by
            rw [← LinearMap.mem_ker, ← hex]; exact LinearMap.mem_range_self _ _
          have hs_eq : π (s₀ y'') = P''.aug y'' := LinearMap.congr_fun hs₀ y''
          rw [hpi_im, hs_eq, zero_add]
        exact hcomp.symm.trans this
      have hy'' : y'' ∈ LinearMap.range (P''.d 0) := P''.exact_zero.symm ▸ LinearMap.mem_ker.2 hpi
      obtain ⟨x'', hx''⟩ := hy''
      have h2 := LinearMap.congr_fun hδ0 x''
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h2
      have hzero : ι (P'.aug (y' - δ 0 x'')) = 0 := by
        rw [map_sub, map_sub, h2, sub_neg_eq_add]
        simpa [aug0, hx''] using hy
      have hy' : y' - δ 0 x'' ∈ LinearMap.range (P'.d 0) := by
        rw [P'.exact_zero, LinearMap.mem_ker]
        exact hι (by simpa using hzero)
      obtain ⟨x', hx'⟩ := hy'
      refine ⟨(x', x''), ?_⟩
      ext <;> simp [d_prod, hx', hx'']
  have hexs : ∀ k, (letI := P'.addCommGroup k; letI := P'.module k
                    letI := P'.addCommGroup (k + 1); letI := P'.module (k + 1)
                    letI := P'.addCommGroup (k + 2); letI := P'.module (k + 2)
                    letI := P''.addCommGroup k; letI := P''.module k
                    letI := P''.addCommGroup (k + 1); letI := P''.module (k + 1)
                    letI := P''.addCommGroup (k + 2); letI := P''.module (k + 2)
                    LinearMap.range (d_prod (k + 1)) = LinearMap.ker (d_prod k)) := by
    intro k
    letI := P'.addCommGroup k; letI := P'.module k
    letI := P'.addCommGroup (k + 1); letI := P'.module (k + 1)
    letI := P'.addCommGroup (k + 2); letI := P'.module (k + 2)
    letI := P''.addCommGroup k; letI := P''.module k
    letI := P''.addCommGroup (k + 1); letI := P''.module (k + 1)
    letI := P''.addCommGroup (k + 2); letI := P''.module (k + 2)
    ext ⟨y', y''⟩
    constructor
    · rintro ⟨⟨x', x''⟩, hxy⟩
      rw [← hxy, LinearMap.mem_ker]
      have h1 : P'.d k (P'.d (k + 1) x') = 0 := by
        rw [← LinearMap.mem_ker, ← P'.exact_succ k]; exact LinearMap.mem_range_self _ x'
      have h2 : P''.d k (P''.d (k + 1) x'') = 0 := by
        rw [← LinearMap.mem_ker, ← P''.exact_succ k]; exact LinearMap.mem_range_self _ x''
      have h3 := LinearMap.congr_fun (hδs k) x''
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h3
      ext
      · simp [d_prod, h1, h3]
      · simp [d_prod, h2]
    · intro hy
      rw [LinearMap.mem_ker] at hy
      have hy''_ker : P''.d k y'' = 0 := by
        have := congrArg Prod.snd hy
        simpa [d_prod] using this
      obtain ⟨x'', hx''⟩ := P''.exact_succ k |>.symm ▸ LinearMap.mem_ker.2 hy''_ker
      have h3 := LinearMap.congr_fun (hδs k) x''
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h3
      have hy'_ker : P'.d k (y' - δ (k + 1) x'') = 0 := by
        rw [map_sub, h3, sub_neg_eq_add]
        have := congrArg Prod.fst hy
        simpa [d_prod, hx''] using this
      obtain ⟨x', hx'⟩ := P'.exact_succ k |>.symm ▸ LinearMap.mem_ker.2 hy'_ker
      refine ⟨(x', x''), ?_⟩
      ext <;> simp [d_prod, hx', hx'']
  let P : FinFGPRes R M :=
    { P := fun k => P'.P k × P''.P k
      addCommGroup := fun k =>
        letI := P'.addCommGroup k; letI := P''.addCommGroup k; inferInstance
      module := fun k =>
        letI := P'.addCommGroup k; letI := P'.module k
        letI := P''.addCommGroup k; letI := P''.module k
        inferInstance
      finite := fun k =>
        letI := P'.addCommGroup k; letI := P'.module k; letI := P'.finite k
        letI := P''.addCommGroup k; letI := P''.module k; letI := P''.finite k
        inferInstance
      projective := fun k =>
        letI := P'.addCommGroup k; letI := P'.module k; letI := P'.projective k
        letI := P''.addCommGroup k; letI := P''.module k; letI := P''.projective k
        inferInstance
      aug := aug0
      d := d_prod
      surj_aug := hsurj_aug
      exact_zero := hex0
      exact_succ := hexs
      bound := max P'.bound P''.bound
      vanish := fun k hk => by
        have h1 : Subsingleton (P'.P k) := P'.vanish k (le_trans (le_max_left _ _) hk)
        have h2 : Subsingleton (P''.P k) := P''.vanish k (le_trans (le_max_right _ _) hk)
        exact ⟨fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (h1.elim a1 a2) (h2.elim b1 b2)⟩ }
  refine ⟨P, fun LP' LP LP'' => ?_⟩
  let Au : ℕ → Type u := fun k =>
    letI := P'.addCommGroup k; letI := P'.module k
    letI := P''.addCommGroup k; letI := P''.module k
    P''.P k →ₗ[R] P'.P k
  let Pu0 : Au 0 → Prop := fun u0 =>
    letI := P'.addCommGroup 0; letI := P'.module 0
    letI := P''.addCommGroup 0; letI := P''.module 0
    (ι ∘ₗ P'.aug) ∘ₗ u0 = f ∘ₗ s₀ - s₀ ∘ₗ LP''.map 0
  let Pus : ∀ k, Au k → Au (k + 1) → Prop := fun k uk uk1 =>
    letI := P'.addCommGroup k; letI := P'.module k
    letI := P'.addCommGroup (k + 1); letI := P'.module (k + 1)
    letI := P''.addCommGroup k; letI := P''.module k
    letI := P''.addCommGroup (k + 1); letI := P''.module (k + 1)
    P'.d k ∘ₗ uk1 = LP'.map k ∘ₗ δ k + uk ∘ₗ P''.d k - δ k ∘ₗ LP''.map (k + 1)
  have baseu : { u0 : Au 0 // Pu0 u0 } := by
    letI := P'.addCommGroup 0; letI := P'.module 0
    letI := P''.addCommGroup 0; letI := P''.module 0; letI := P''.projective 0
    have hmem : ∀ x'', (f ∘ₗ s₀ - s₀ ∘ₗ LP''.map 0) x'' ∈ LinearMap.range (ι ∘ₗ P'.aug) := by
      intro x''
      refine hmem_im _ ?_
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      have h1 : π (f (s₀ x'')) = f'' (π (s₀ x'')) := LinearMap.congr_fun hcomm₂ (s₀ x'')
      have h2 : π (s₀ x'') = P''.aug x'' := LinearMap.congr_fun hs₀ x''
      have h3 : π (s₀ (LP''.map 0 x'')) = P''.aug (LP''.map 0 x'') :=
        LinearMap.congr_fun hs₀ (LP''.map 0 x'')
      have h4 : P''.aug (LP''.map 0 x'') = f'' (P''.aug x'') :=
        LinearMap.congr_fun LP''.comm_aug x''
      rw [h1, h2, h3, h4, sub_self]
    have hl := lift_into_range (R := R) (ι ∘ₗ P'.aug) (f ∘ₗ s₀ - s₀ ∘ₗ LP''.map 0) hmem
    exact ⟨hl.choose, hl.choose_spec⟩
  have stepu : ∀ k (x : Au k), BuildProp Au Pu0 Pus k x → { y : Au (k + 1) // Pus k x y } := by
    intro k
    cases k with
    | zero =>
      intro x ok
      letI := P'.addCommGroup 0; letI := P'.module 0
      letI := P'.addCommGroup 1; letI := P'.module 1
      letI := P''.addCommGroup 0; letI := P''.module 0
      letI := P''.addCommGroup 1; letI := P''.module 1; letI := P''.projective 1
      let rhs := LP'.map 0 ∘ₗ δ 0 + x ∘ₗ P''.d 0 - δ 0 ∘ₗ LP''.map 1
      have hmem : ∀ x'', rhs x'' ∈ LinearMap.range (P'.d 0) := by
        intro x''
        rw [P'.exact_zero, LinearMap.mem_ker]
        apply hι
        rw [map_zero]
        have ok' : Pu0 x := ok
        have h_aug_LP' := LinearMap.congr_fun LP'.comm_aug (δ 0 x'')
        have h_d_LP'' := LinearMap.congr_fun (LP''.comm_d 0) x''
        have h_u0 := LinearMap.congr_fun ok' (P''.d 0 x'')
        have h_δ0 := LinearMap.congr_fun hδ0 x''
        have h_δ0' := LinearMap.congr_fun hδ0 (LP''.map 1 x'')
        simp only [rhs, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          map_sub, map_add]
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply] at h_aug_LP' h_d_LP'' h_u0 h_δ0 h_δ0'
        rw [show ι (P'.aug (LP'.map 0 (δ 0 x''))) = f (ι (P'.aug (δ 0 x''))) from by
          rw [h_aug_LP', ← LinearMap.comp_apply ι f', ← hcomm₁, LinearMap.comp_apply]]
        rw [h_δ0, h_u0, h_δ0', h_d_LP'']
        simp only [map_neg, sub_neg_eq_add]
        abel
      have hl := lift_into_range (R := R) (P'.d 0) rhs hmem
      exact ⟨hl.choose, hl.choose_spec⟩
    | succ r =>
      intro x ok
      letI := P'.addCommGroup r; letI := P'.module r
      letI := P'.addCommGroup (r + 1); letI := P'.module (r + 1)
      letI := P'.addCommGroup (r + 2); letI := P'.module (r + 2)
      letI := P''.addCommGroup r; letI := P''.module r
      letI := P''.addCommGroup (r + 1); letI := P''.module (r + 1)
      letI := P''.addCommGroup (r + 2); letI := P''.module (r + 2); letI := P''.projective (r + 2)
      let rhs := LP'.map (r + 1) ∘ₗ δ (r + 1) + x ∘ₗ P''.d (r + 1) - δ (r + 1) ∘ₗ LP''.map (r + 2)
      have hmem : ∀ x'', rhs x'' ∈ LinearMap.range (P'.d (r + 1)) := by
        intro x''
        obtain ⟨a, hx⟩ := ok
        rw [P'.exact_succ r, LinearMap.mem_ker]
        have h_d_LP' := LinearMap.congr_fun (LP'.comm_d r) (δ (r + 1) x'')
        have h_d_LP'' := LinearMap.congr_fun (LP''.comm_d (r + 1)) x''
        have h_u := LinearMap.congr_fun hx (P''.d (r + 1) x'')
        have h_δ := LinearMap.congr_fun (hδs r) x''
        have h_δ' := LinearMap.congr_fun (hδs r) (LP''.map (r + 2) x'')
        have h_dd : P''.d r (P''.d (r + 1) x'') = 0 := by
          rw [← LinearMap.mem_ker, ← P''.exact_succ r]; exact LinearMap.mem_range_self _ x''
        simp only [rhs, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          map_sub, map_add]
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.neg_apply] at h_d_LP' h_d_LP'' h_u h_δ h_δ'
        change P'.d r (LP'.map (r + 1) (δ (r + 1) x'')) + P'.d r (x (P''.d (r + 1) x'')) -
          P'.d r (δ (r + 1) (LP''.map (r + 2) x'')) = 0
        rw [h_d_LP', h_δ, h_u, h_δ', h_d_LP'', h_dd, map_zero, add_zero,
          map_neg, sub_neg_eq_add]
        abel
      have hl := lift_into_range (R := R) (P'.d (r + 1)) rhs hmem
      exact ⟨hl.choose, hl.choose_spec⟩
  let ures := buildSeq baseu stepu
  let u := ures.1
  have hu0 : Pu0 (u 0) := ures.2.1
  have hus : ∀ k, Pus k (u k) (u (k + 1)) := ures.2.2
  let LP_built : ResLift P f :=
    { map := fun k =>
        letI := P'.addCommGroup k; letI := P'.module k
        letI := P''.addCommGroup k; letI := P''.module k
        (LP'.map k).prodMap (LP''.map k) +
          LinearMap.inl R (P'.P k) (P''.P k) ∘ₗ u k ∘ₗ LinearMap.snd R (P'.P k) (P''.P k)
      comm_aug := by
        letI := P'.addCommGroup 0; letI := P'.module 0
        letI := P''.addCommGroup 0; letI := P''.module 0
        refine LinearMap.ext fun x => ?_
        obtain ⟨x', x''⟩ := x
        have h1 := LinearMap.congr_fun LP'.comm_aug x'
        have h2 := LinearMap.congr_fun hu0 x''
        have h3 := LinearMap.congr_fun hcomm₁ (P'.aug x')
        simp only [P, aug0, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prodMap_apply,
          LinearMap.inl_apply, LinearMap.snd_apply, LinearMap.coprod_apply, Prod.mk_add_mk,
          add_zero, map_add]
        simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1 h2 h3
        rw [h1, ← h3, h2]
        abel
      comm_d := fun k => by
        letI := P'.addCommGroup k; letI := P'.module k
        letI := P'.addCommGroup (k + 1); letI := P'.module (k + 1)
        letI := P''.addCommGroup k; letI := P''.module k
        letI := P''.addCommGroup (k + 1); letI := P''.module (k + 1)
        refine LinearMap.ext fun x => ?_
        obtain ⟨x', x''⟩ := x
        refine Prod.ext ?_ ?_
        · have h1 := LinearMap.congr_fun (LP'.comm_d k) x'
          have h2 := LinearMap.congr_fun (hus k) x''
          simp only [P, d_prod, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prodMap_apply,
            LinearMap.inl_apply, LinearMap.snd_apply, Prod.mk_add_mk, add_zero, map_add]
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at h1 h2
          rw [h1, h2]
          abel
        · have h2 := LinearMap.congr_fun (LP''.comm_d k) x''
          simp only [P, d_prod, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prodMap_apply,
            LinearMap.inl_apply, LinearMap.snd_apply, Prod.mk_add_mk, add_zero]
          exact h2 }
  rw [altTrace_eq_of_lift P f LP LP_built]
  rw [altTrace_eq_of_le P' LP' (le_max_left P'.bound P''.bound),
      altTrace_eq_of_le P'' LP'' (le_max_right P'.bound P''.bound)]
  dsimp only [altTrace, P]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  letI := P'.addCommGroup k; letI := P'.module k; letI := P'.finite k; letI := P'.projective k
  letI := P''.addCommGroup k; letI := P''.module k; letI := P''.finite k; letI := P''.projective k
  haveI : Module.Finite R (P'.P k × P''.P k) := inferInstance
  haveI : Module.Projective R (P'.P k × P''.P k) := inferInstance
  rw [hsTrace_prod (R := R) (LP_built.map k), zsmul_add]
  refine congrArg₂ (· + ·)
    (congrArg ((-1 : ℤ) ^ k • ·) (congrArg (hsTrace R (P'.P k)) (LinearMap.ext fun x' => ?_)))
    (congrArg ((-1 : ℤ) ^ k • ·) (congrArg (hsTrace R (P''.P k)) (LinearMap.ext fun x'' => ?_)))
  · simp [LP_built]
  · simp [LP_built]

end Horseshoe

end OMA.P_mo_112017

theorem OMA.solution : type_of% @OMA.S_mo_112017.main := by
  intro R _
  refine ⟨fun f P => OMA.P_mo_112017.exists_lift P f,
    fun f P Q LP LQ => OMA.P_mo_112017.altTrace_eq_of_res f P Q LP LQ,
    fun ι π hι hπ hex f' f f'' h1 h2 P' P'' =>
      OMA.P_mo_112017.horseshoe_additivity ι π hι hπ hex f' f f'' h1 h2 P' P''⟩
