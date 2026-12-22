import OMAStatements.S_mo_366676
import Mathlib

open scoped Matrix

namespace OMA.P_mo_366676

open OMA.S_mo_366676

section Section1

variable {R : Type} [CommRing R]

lemma classOf_eq_of_iso {C D : FinLenComplex R} (h : AreIso C.1 D.1) :
    classOf C = classOf D := by
  change (QuotientAddGroup.mk (FreeAbelianGroup.of C) : FreeAbelianGroup (FinLenComplex R) ⧸ K0mRel R) =
    QuotientAddGroup.mk (FreeAbelianGroup.of D)
  rw [QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of C - FreeAbelianGroup.of D ∈ K0mRel R :=
    AddSubgroup.subset_closure (Or.inl (Or.inl ⟨C, D, h, rfl⟩))
  simpa [neg_add_eq_sub, sub_eq_add_neg] using AddSubgroup.neg_mem _ hmem

lemma classOf_eq_zero_of_exact {C : FinLenComplex R} (h : C.1.IsExact) :
    classOf C = 0 := by
  change (QuotientAddGroup.mk (FreeAbelianGroup.of C) : FreeAbelianGroup (FinLenComplex R) ⧸ K0mRel R) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl (Or.inr ⟨C, h, rfl⟩))

lemma classOf_eq_add_of_ses {C' C C'' : FinLenComplex R}
    (s : ShortExactSeq C'.1 C.1 C''.1) :
    classOf C = classOf C' + classOf C'' := by
  have h : (QuotientAddGroup.mk (FreeAbelianGroup.of C) :
      FreeAbelianGroup (FinLenComplex R) ⧸ K0mRel R) =
      QuotientAddGroup.mk (FreeAbelianGroup.of C' + FreeAbelianGroup.of C'') := by
    rw [QuotientAddGroup.eq]
    have hmem : FreeAbelianGroup.of C - FreeAbelianGroup.of C' - FreeAbelianGroup.of C'' ∈ K0mRel R :=
      AddSubgroup.subset_closure (Or.inr ⟨C', C, C'', ⟨s⟩, rfl⟩)
    have hneg := AddSubgroup.neg_mem _ hmem
    convert hneg using 1
    abel
  rw [QuotientAddGroup.mk_add] at h
  exact h

lemma areIso_refl (C : BoundedFreeComplex R) : AreIso C C :=
  ⟨⟨fun _ => LinearMap.id, fun _ => rfl⟩, fun _ => Function.bijective_id⟩

lemma areIso_symm {C D : BoundedFreeComplex R} (h : AreIso C D) : AreIso D C := by
  rcases h with ⟨φ, hφ⟩
  let e : ∀ n, (Fin (C.rank n) → R) ≃ₗ[R] (Fin (D.rank n) → R) :=
    fun n => LinearEquiv.ofBijective (φ.f n) (hφ n)
  refine ⟨⟨fun n => (e n).symm.toLinearMap, fun n => ?_⟩, fun n => (e n).symm.bijective⟩
  apply LinearMap.ext; intro v
  apply (e n).injective
  have hc := LinearMap.congr_fun (φ.comm n) ((e (n + 1)).symm v)
  simpa [e] using hc.symm

lemma areIso_trans {C D E : BoundedFreeComplex R} (h1 : AreIso C D) (h2 : AreIso D E) :
    AreIso C E := by
  rcases h1 with ⟨φ, hφ⟩
  rcases h2 with ⟨ψ, hψ⟩
  refine ⟨⟨fun n => (ψ.f n).comp (φ.f n), fun n => ?_⟩, fun n => (hψ n).comp (hφ n)⟩
  apply LinearMap.ext; intro v
  have h1c := LinearMap.congr_fun (φ.comm n) v
  have h2c := LinearMap.congr_fun (ψ.comm n) (φ.f (n + 1) v)
  simp only [LinearMap.comp_apply] at h1c h2c ⊢
  rw [h2c, h1c]

def splitVec (R : Type) [CommRing R] (m n : ℕ) :
    (Fin (m + n) → R) ≃ₗ[R] (Fin m → R) × (Fin n → R) where
  toFun v := (fun i => v (finSumFinEquiv (Sum.inl i)), fun j => v (finSumFinEquiv (Sum.inr j)))
  invFun p k := Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
  left_inv v := by
    ext k
    rcases hk : finSumFinEquiv.symm k with i | j
    · have : k = finSumFinEquiv (Sum.inl i) := by rw [← hk, Equiv.apply_symm_apply]
      simp [this]
    · have : k = finSumFinEquiv (Sum.inr j) := by rw [← hk, Equiv.apply_symm_apply]
      simp [this]
  right_inv p := by
    ext i <;> simp
  map_add' v w := by ext i <;> rfl
  map_smul' c v := by ext i <;> rfl

def unshift (C : BoundedFreeComplex R) : BoundedFreeComplex R where
  rank n := C.rank (n + 1)
  bounded := by
    rcases C.bounded with ⟨a, b, h⟩
    exact ⟨a - 1, b - 1, fun n hn => h (n + 1) (by omega)⟩
  d n := -(C.d (n + 1))
  d_comp n := by
    apply LinearMap.ext; intro v
    have hc := LinearMap.congr_fun (C.d_comp (n + 1)) v
    simpa [LinearMap.comp_apply] using hc

lemma d_comp_cast (C : BoundedFreeComplex R) {a b c : ℤ}
    (hab : a + 1 = b) (hbc : b + 1 = c) (v : Fin (C.rank c) → R) :
    C.d a (fun i => C.d b (fun j => v (finCongr (congrArg C.rank hbc) j))
      (finCongr (congrArg C.rank hab) i)) = 0 := by
  subst hab; subst hbc
  exact LinearMap.congr_fun (C.d_comp a) v

def shift (C : BoundedFreeComplex R) : BoundedFreeComplex R where
  rank n := C.rank (n - 1)
  bounded := by
    rcases C.bounded with ⟨a, b, h⟩
    exact ⟨a + 1, b + 1, fun n hn => h (n - 1) (by omega)⟩
  d n :=
    { toFun := fun v j =>
        -(C.d (n - 1) (fun i => v (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n + 1 - 1)) i)) j)
      map_add' := fun v w => by
        ext j
        have h : (fun i => (v + w) (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n + 1 - 1)) i)) =
            (fun i => v (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n + 1 - 1)) i)) +
            (fun i => w (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n + 1 - 1)) i)) := rfl
        rw [h, map_add]; simp [add_comm]
      map_smul' := fun c v => by
        ext j
        have h : (fun i => (c • v) (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n + 1 - 1)) i)) =
            c • (fun i => v (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n + 1 - 1)) i)) := rfl
        rw [h, map_smul]; simp }
  d_comp n := by
    apply LinearMap.ext; intro v
    ext j
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply]
    have h1 : (fun i => -(C.d (n + 1 - 1)
        (fun k => v (finCongr (congrArg C.rank (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1)) k))
        (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n + 1 - 1)) i))) =
        -(fun i => C.d (n + 1 - 1)
        (fun k => v (finCongr (congrArg C.rank (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1)) k))
        (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n + 1 - 1)) i)) := rfl
    rw [h1, map_neg, Pi.neg_apply, neg_neg]
    exact congr_fun (d_comp_cast C (by omega : n - 1 + 1 = n + 1 - 1)
      (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1) v) j

def coneId (C : BoundedFreeComplex R) : BoundedFreeComplex R where
  rank n := C.rank (n + 1) + C.rank n
  bounded := by
    rcases C.bounded with ⟨a, b, h⟩
    exact ⟨a - 1, b, fun n hn => by
      have h1 : C.rank (n + 1) = 0 := h (n + 1) (by omega)
      have h2 : C.rank n = 0 := h n (by omega)
      omega⟩
  d n :=
    { toFun := fun v =>
        let p := splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) v
        (splitVec R (C.rank (n + 1)) (C.rank n)).symm (-(C.d (n + 1) p.1) + p.2, C.d n p.2)
      map_add' := fun v w => by
        apply (splitVec R (C.rank (n + 1)) (C.rank n)).injective
        simp only [map_add, LinearEquiv.apply_symm_apply]
        ext j
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.neg_apply, map_add]
          abel
        · simp only [Prod.snd_add, Pi.add_apply, map_add]
      map_smul' := fun c v => by
        apply (splitVec R (C.rank (n + 1)) (C.rank n)).injective
        simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply]
        ext j
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.add_apply,
            Pi.neg_apply, smul_eq_mul, map_smul]
          ring
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_smul] }
  d_comp n := by
    apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      LinearEquiv.apply_symm_apply]
    have hc1 := LinearMap.congr_fun (C.d_comp (n + 1))
      (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1)) v).1
    have hc2 := LinearMap.congr_fun (C.d_comp n)
      (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1)) v).2
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hc1 hc2
    have hpair : (-(C.d (n + 1) (-(C.d (n + 1 + 1)
        (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1)) v).1) +
        (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1)) v).2)) +
        C.d (n + 1) (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1)) v).2,
        C.d n (C.d (n + 1) (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1)) v).2)) = 0 := by
      ext j
      · simp [map_add, map_neg, hc1]
      · simp [hc2]
    rw [hpair, map_zero]

lemma coneId_isExact (C : BoundedFreeComplex R) : (coneId C).IsExact := by
  intro n
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, rfl⟩
    exact LinearMap.congr_fun ((coneId C).d_comp n) v
  · intro hw
    have hw' : (-(C.d (n + 1) (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).1) +
        (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).2,
        C.d n (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).2) = (0, 0) := by
      have h1 := congr_arg (splitVec R (C.rank (n + 1)) (C.rank n)) hw
      have h2 : splitVec R (C.rank (n + 1)) (C.rank n) ((coneId C).d n w) =
          (-(C.d (n + 1) (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).1) +
            (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).2,
            C.d n (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).2) :=
        (splitVec R (C.rank (n + 1)) (C.rank n)).apply_symm_apply _
      rw [h2] at h1
      have h0 : splitVec R (C.rank (n + 1)) (C.rank n) 0 = (0, 0) :=
        (splitVec R (C.rank (n + 1)) (C.rank n)).map_zero
      exact h1.trans h0
    have hfst : -(C.d (n + 1) (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).1) +
        (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).2 = 0 := congr_arg Prod.fst hw'
    have hy : (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).2 =
        C.d (n + 1) (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).1 :=
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hfst)
    let u : Fin ((coneId C).rank (n + 1 + 1)) → R :=
      (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1))).symm
        (0, (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).1)
    refine ⟨u, ?_⟩
    apply (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1))).injective
    have h3 : splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) ((coneId C).d (n + 1) u) =
        (-(C.d (n + 1 + 1) (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1)) u).1) +
          (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1)) u).2,
          C.d (n + 1) (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1)) u).2) :=
      (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1))).apply_symm_apply _
    rw [h3]
    have hu : splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1)) u =
        (0, (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) w).1) :=
      (splitVec R (C.rank (n + 1 + 1 + 1)) (C.rank (n + 1 + 1))).apply_symm_apply _
    rw [hu]
    ext j
    · simp only [map_zero, neg_zero, zero_add]
    · simp only [hy]

def sesUnshiftCone (C : BoundedFreeComplex R) :
    ShortExactSeq (unshift C) (coneId C) C where
  i :=
    { f := fun n =>
        { toFun := fun x => (splitVec R (C.rank (n + 1)) (C.rank n)).symm (x, 0)
          map_add' := fun x y => by
            let x' : Fin (C.rank (n + 1)) → R := x
            let y' : Fin (C.rank (n + 1)) → R := y
            change (splitVec R (C.rank (n + 1)) (C.rank n)).symm (x' + y', 0) =
              (splitVec R (C.rank (n + 1)) (C.rank n)).symm (x', 0) +
              (splitVec R (C.rank (n + 1)) (C.rank n)).symm (y', 0)
            rw [← map_add]; congr 1; ext j <;> simp
          map_smul' := fun c x => by
            let x' : Fin (C.rank (n + 1)) → R := x
            change (splitVec R (C.rank (n + 1)) (C.rank n)).symm (c • x', 0) =
              c • (splitVec R (C.rank (n + 1)) (C.rank n)).symm (x', 0)
            rw [← map_smul]; congr 1; ext j <;> simp }
      comm := fun n => by
        apply LinearMap.ext; intro v
        apply (splitVec R (C.rank (n + 1)) (C.rank n)).injective
        have h1 : splitVec R (C.rank (n + 1)) (C.rank n)
            ((coneId C).d n ((splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1))).symm (v, 0))) =
            (-(C.d (n + 1) v) + 0, C.d n 0) := by
          change splitVec R (C.rank (n + 1)) (C.rank n)
            ((splitVec R (C.rank (n + 1)) (C.rank n)).symm
              (-(C.d (n + 1) (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1))
                ((splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1))).symm (v, 0))).1) +
                (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1))
                ((splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1))).symm (v, 0))).2,
                C.d n (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1))
                ((splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1))).symm (v, 0))).2)) = _
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        have h2 : splitVec R (C.rank (n + 1)) (C.rank n)
            ((splitVec R (C.rank (n + 1)) (C.rank n)).symm (-(C.d (n + 1) v), 0)) =
            (-(C.d (n + 1) v), 0) :=
          (splitVec R (C.rank (n + 1)) (C.rank n)).apply_symm_apply _
        change splitVec R (C.rank (n + 1)) (C.rank n)
            ((coneId C).d n ((splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1))).symm (v, 0))) =
            splitVec R (C.rank (n + 1)) (C.rank n)
            ((splitVec R (C.rank (n + 1)) (C.rank n)).symm (-(C.d (n + 1) v), 0))
        rw [h1, h2, add_zero, map_zero] }
  p :=
    { f := fun n =>
        { toFun := fun w => (splitVec R (C.rank (n + 1)) (C.rank n) w).2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := fun n => by
        apply LinearMap.ext; intro v
        change C.d n (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) v).2 =
          (splitVec R (C.rank (n + 1)) (C.rank n) ((coneId C).d n v)).2
        have h1 : splitVec R (C.rank (n + 1)) (C.rank n) ((coneId C).d n v) =
            (-(C.d (n + 1) (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) v).1) +
              (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) v).2,
              C.d n (splitVec R (C.rank (n + 1 + 1)) (C.rank (n + 1)) v).2) :=
          (splitVec R (C.rank (n + 1)) (C.rank n)).apply_symm_apply _
        rw [h1] }
  inj n := by
    intro x y hxy
    let x' : Fin (C.rank (n + 1)) → R := x
    let y' : Fin (C.rank (n + 1)) → R := y
    have h1 : (splitVec R (C.rank (n + 1)) (C.rank n)).symm (x', 0) =
        (splitVec R (C.rank (n + 1)) (C.rank n)).symm (y', 0) := hxy
    have h2 := congr_arg (splitVec R (C.rank (n + 1)) (C.rank n)) h1
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
    exact congr_arg Prod.fst h2
  surj n := fun y =>
    ⟨(splitVec R (C.rank (n + 1)) (C.rank n)).symm (0, y), by
      change (splitVec R (C.rank (n + 1)) (C.rank n)
        ((splitVec R (C.rank (n + 1)) (C.rank n)).symm (0, y))).2 = y
      rw [LinearEquiv.apply_symm_apply]⟩
  exact n := by
    ext w
    change (∃ x, (splitVec R (C.rank (n + 1)) (C.rank n)).symm (x, 0) = w) ↔
      (splitVec R (C.rank (n + 1)) (C.rank n) w).2 = 0
    constructor
    · rintro ⟨x, rfl⟩; rw [LinearEquiv.apply_symm_apply]
    · intro hw
      refine ⟨(splitVec R (C.rank (n + 1)) (C.rank n) w).1, ?_⟩
      apply (splitVec R (C.rank (n + 1)) (C.rank n)).injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      · rfl
      · simp [hw]

lemma hasFinLen_of_isExact {C : BoundedFreeComplex R} (h : C.IsExact) : C.HasFinLen := by
  intro n
  have hsub : Subsingleton (C.homology n) := by
    unfold BoundedFreeComplex.homology
    refine ⟨fun x y => ?_⟩
    induction x using Quotient.inductionOn' with
    | h x =>
      induction y using Quotient.inductionOn' with
      | h y =>
        apply Quotient.sound'
        rw [Submodule.quotientRel_def]
        change (x - y).1 ∈ LinearMap.range (C.d (n + 1))
        rw [h n]
        exact (x - y).2
  have : Module.length R (C.homology n) = 0 := Module.length_eq_zero_iff.mpr hsub
  rw [this]
  exact WithTop.coe_lt_top 0

lemma classOf_unshift (C : FinLenComplex R) (hu : (unshift C.1).HasFinLen) :
    classOf ⟨unshift C.1, hu⟩ = -classOf C := by
  have hc : (coneId C.1).HasFinLen := hasFinLen_of_isExact (coneId_isExact C.1)
  have hses := classOf_eq_add_of_ses (C' := ⟨unshift C.1, hu⟩) (C := ⟨coneId C.1, hc⟩)
    (C'' := C) (sesUnshiftCone C.1)
  have hzero : classOf ⟨coneId C.1, hc⟩ = 0 := classOf_eq_zero_of_exact (coneId_isExact C.1)
  rw [hzero] at hses
  exact eq_neg_of_add_eq_zero_left hses.symm

lemma d_cast_eq (C : BoundedFreeComplex R) {a b : ℤ} (h : a = b)
    (v : Fin (C.rank (b + 1)) → R) (j : Fin (C.rank a)) :
    C.d a (fun i => v (finCongr (congrArg C.rank (by omega)) i)) j =
      C.d b v (finCongr (congrArg C.rank h) j) := by
  subst h; rfl

lemma areIso_shift_unshift (C : BoundedFreeComplex R) : AreIso (shift (unshift C)) C := by
  refine ⟨⟨fun n =>
    { toFun := fun v i => v (finCongr (congrArg C.rank (by omega : n = n - 1 + 1)) i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }, fun n => ?_⟩, fun n => ?_⟩
  · apply LinearMap.ext; intro v
    ext j
    change C.d n (fun i => v (finCongr (congrArg C.rank (by omega : n + 1 = n + 1 - 1 + 1)) i)) j =
      -(-(C.d (n - 1 + 1) (fun i => v (finCongr (congrArg C.rank (by omega : n - 1 + 1 + 1 = n + 1 - 1 + 1)) i))
        (finCongr (congrArg C.rank (by omega : n = n - 1 + 1)) j)))
    rw [neg_neg]
    exact d_cast_eq C (by omega : n = n - 1 + 1)
      (fun i => v (finCongr (congrArg C.rank (by omega : n - 1 + 1 + 1 = n + 1 - 1 + 1)) i)) j
  · constructor
    · intro x y hxy
      ext i
      have := congr_fun hxy (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n)) i)
      have hcast : finCongr (congrArg C.rank (by omega : n = n - 1 + 1))
          (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n)) i) = i := by
        apply Fin.ext; rfl
      exact hcast ▸ this
    · intro y
      refine ⟨fun i => y (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n)) i), ?_⟩
      ext i; simp [finCongr]

end Section1

section Section2

variable {R : Type} [CommRing R]

noncomputable def dF [IsDomain R] (C : BoundedFreeComplex R) (n : ℤ) :
    (Fin (C.rank (n + 1)) → FractionRing R) →ₗ[FractionRing R]
    (Fin (C.rank n) → FractionRing R) :=
  Matrix.toLin' ((LinearMap.toMatrix' (C.d n)).map (algebraMap R (FractionRing R)))

def IsExactOverF [IsDomain R] (C : BoundedFreeComplex R) : Prop :=
  ∀ n : ℤ, LinearMap.range (dF C (n + 1)) = LinearMap.ker (dF C n)

lemma dF_comp_algebraMap [IsDomain R] (C : BoundedFreeComplex R) (n : ℤ)
    (v : Fin (C.rank (n + 1)) → R) :
    dF C n (fun i => algebraMap R (FractionRing R) (v i)) =
      fun j => algebraMap R (FractionRing R) (C.d n v j) := by
  ext j
  simp only [dF, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  have h := congr_fun (LinearMap.toMatrix'_mulVec (C.d n) v) j
  simp only [Matrix.mulVec, dotProduct] at h
  rw [← h, map_sum]
  congr 1
  ext i
  rw [map_mul]

lemma dF_comp [IsDomain R] (C : BoundedFreeComplex R) (n : ℤ) :
    (dF C n).comp (dF C (n + 1)) = 0 := by
  have hmat : ((LinearMap.toMatrix' (C.d n)).map (algebraMap R (FractionRing R))) *
      ((LinearMap.toMatrix' (C.d (n + 1))).map (algebraMap R (FractionRing R))) = 0 := by
    rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp, C.d_comp n, map_zero]
    ext i j; simp
  apply LinearMap.ext; intro v
  ext j
  simp only [dF, LinearMap.comp_apply, LinearMap.zero_apply, Matrix.toLin'_apply,
    Matrix.mulVec_mulVec, hmat, Matrix.zero_mulVec, Pi.zero_apply]

lemma exists_nonzero_mem_maximalIdeal [IsDomain R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) :
    ∃ π : R, π ∈ IsLocalRing.maximalIdeal R ∧ π ≠ 0 := by
  have hnf : ¬ IsField R := (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hdim).1
  by_contra h
  push Not at h
  apply hnf
  rw [IsLocalRing.isField_iff_maximalIdeal_eq]
  ext x
  simp only [Ideal.mem_bot]
  exact ⟨h x, fun hx => hx ▸ Submodule.zero_mem _⟩

lemma isArtinianRing_quotient_span [IsDomain R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) {r : R} (hr : r ≠ 0) :
    IsArtinianRing (R ⧸ Ideal.span {r}) := by
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_iff]
  have hr' : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hr
  have hle := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr'
  rw [hdim] at hle
  by_contra hgt
  push Not at hgt
  have hge1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {r}) := by
    cases hd : ringKrullDim (R ⧸ Ideal.span {r}) with
    | bot => rw [hd] at hgt; exact absurd hgt (not_lt_of_ge bot_le)
    | coe e =>
      rw [hd] at hgt
      have hpos : (0 : ℕ∞) < e := WithBot.coe_lt_coe.mp hgt
      have h1 : (1 : ℕ∞) ≤ e := Order.one_le_iff_pos.mpr hpos
      exact WithBot.coe_le_coe.mpr h1
  have h2 : (2 : WithBot ℕ∞) ≤ 1 := by
    calc (2 : WithBot ℕ∞) = 1 + 1 := rfl
      _ ≤ ringKrullDim (R ⧸ Ideal.span {r}) + 1 := add_le_add_left hge1 1
      _ ≤ 1 := hle
  exact absurd h2 (by decide)

lemma isExactOverF_of_hasFinLen [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) {C : BoundedFreeComplex R} (hfin : C.HasFinLen) :
    IsExactOverF C := by
  obtain ⟨π, hπm, hπ0⟩ := exists_nonzero_mem_maximalIdeal hdim
  intro n
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    exact LinearMap.congr_fun (dF_comp C n) u
  · intro hv
    have hlen : Module.length R (C.homology n) ≠ ⊤ := ne_of_lt (hfin n)
    rw [Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian] at hlen
    have hNoeth : IsNoetherian R (C.homology n) := hlen.1
    have hArt : IsArtinian R (C.homology n) := hlen.2
    let S_chain : Set (Submodule R (C.homology n)) :=
      Set.range (fun k : ℕ => (Ideal.span {π ^ k}) • (⊤ : Submodule R (C.homology n)))
    have hSne : S_chain.Nonempty := ⟨_, 0, rfl⟩
    have hwf : WellFounded ((· < ·) : Submodule R (C.homology n) → Submodule R (C.homology n) → Prop) := by
      rwa [isArtinian_iff] at hArt
    obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, (Ideal.span {π ^ k}) • (⊤ : Submodule R (C.homology n)) =
        hwf.min S_chain hSne := hwf.min_mem S_chain hSne
    have hle_next : (Ideal.span {π ^ (k + 1)}) • (⊤ : Submodule R (C.homology n)) ≤
        (Ideal.span {π ^ k}) • (⊤ : Submodule R (C.homology n)) := by
      apply Submodule.smul_mono_left
      rw [Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow π (Nat.le_succ k)
    have hstab : (Ideal.span {π ^ (k + 1)}) • (⊤ : Submodule R (C.homology n)) =
        (Ideal.span {π ^ k}) • (⊤ : Submodule R (C.homology n)) := by
      apply le_antisymm hle_next
      by_contra hnotle
      have hlt : (Ideal.span {π ^ (k + 1)}) • (⊤ : Submodule R (C.homology n)) <
          (Ideal.span {π ^ k}) • (⊤ : Submodule R (C.homology n)) :=
        lt_of_le_not_ge hle_next hnotle
      rw [hk_eq] at hlt
      exact hwf.not_lt_min S_chain (⟨k + 1, rfl⟩ : _ ∈ S_chain) hlt
    have hsmul : (Ideal.span {π ^ k}) • (⊤ : Submodule R (C.homology n)) ≤
        (Ideal.span {π}) • ((Ideal.span {π ^ k}) • (⊤ : Submodule R (C.homology n))) := by
      conv_lhs => rw [← hstab, pow_succ', ← Ideal.span_singleton_mul_span_singleton, mul_smul]
    have hfg : ((Ideal.span {π ^ k}) • (⊤ : Submodule R (C.homology n))).FG :=
      hNoeth.noetherian _
    have hle_jac : Ideal.span {π} ≤ Ideal.jacobson ⊥ := by
      rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact hπm
    have hbot : (Ideal.span {π ^ k}) • (⊤ : Submodule R (C.homology n)) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfg hsmul hle_jac
    have hclear : ∃ (s : R) (w : Fin (C.rank (n + 1)) → R), s ≠ 0 ∧
        ∀ i, algebraMap R (FractionRing R) s * v i = algebraMap R (FractionRing R) (w i) := by
      classical
      have h1 : ∀ i : Fin (C.rank (n + 1)), ∃ p : R × nonZeroDivisors R,
          algebraMap R (FractionRing R) p.2.1 * v i = algebraMap R (FractionRing R) p.1 := by
        intro i
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (v i)
        exact ⟨⟨a, b⟩, by rw [mul_comm]; exact hab⟩
      choose p hp using h1
      let s : R := ∏ i : Fin (C.rank (n + 1)), (p i).2.1
      have hs : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
        nonZeroDivisors.ne_zero (p i).2.2
      let w : Fin (C.rank (n + 1)) → R := fun i =>
        (∏ j ∈ Finset.univ.erase i, (p j).2.1) * (p i).1
      refine ⟨s, w, hs, fun i => ?_⟩
      have hprod : s = (∏ j ∈ Finset.univ.erase i, (p j).2.1) * (p i).2.1 := by
        simpa [s, mul_comm] using
          (Finset.mul_prod_erase Finset.univ (fun j => (p j).2.1) (Finset.mem_univ i)).symm
      rw [hprod, map_mul, mul_assoc, hp i, ← map_mul]
    obtain ⟨s, w, hs0, hsw⟩ := hclear
    have hw_ker : w ∈ LinearMap.ker (C.d n) := by
      rw [LinearMap.mem_ker]
      ext j
      apply IsFractionRing.injective R (FractionRing R)
      change algebraMap R (FractionRing R) (C.d n w j) = algebraMap R (FractionRing R) 0
      rw [map_zero]
      have h1 := congr_fun (dF_comp_algebraMap C n w) j
      have h2 : (fun i => algebraMap R (FractionRing R) (w i)) =
          algebraMap R (FractionRing R) s • v := by
        ext i; exact (hsw i).symm
      rw [h2, map_smul, hv, smul_zero] at h1
      exact h1.symm
    let xw : C.homology n := Submodule.Quotient.mk ⟨w, hw_ker⟩
    have hmem_bot : (π ^ k) • xw = 0 := by
      have hmem : (π ^ k) • xw ∈
          (Ideal.span {π ^ k}) • (⊤ : Submodule R (C.homology n)) :=
        Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
      rw [hbot] at hmem
      exact (Submodule.mem_bot R).mp hmem
    have hmk : (Submodule.Quotient.mk (⟨(π ^ k) • w, Submodule.smul_mem _ _ hw_ker⟩ : LinearMap.ker (C.d n)) :
        LinearMap.ker (C.d n) ⧸
          (LinearMap.range (C.d (n + 1))).comap (LinearMap.ker (C.d n)).subtype) = 0 :=
      hmem_bot
    rw [Submodule.Quotient.mk_eq_zero] at hmk
    obtain ⟨u, hu⟩ := hmk
    have hπs : algebraMap R (FractionRing R) (π ^ k * s) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
        (mul_ne_zero (pow_ne_zero k hπ0) hs0)
    refine ⟨(algebraMap R (FractionRing R) (π ^ k * s))⁻¹ •
      (fun i => algebraMap R (FractionRing R) (u i)), ?_⟩
    rw [map_smul, dF_comp_algebraMap]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    have huj : C.d (n + 1) u j = π ^ k * w j := congr_fun hu j
    rw [huj, map_mul (algebraMap R (FractionRing R)) (π ^ k) (w j), ← hsw j]
    rw [show (algebraMap R (FractionRing R) (π ^ k * s))⁻¹ *
        (algebraMap R (FractionRing R) (π ^ k) * (algebraMap R (FractionRing R) s * v j)) =
      ((algebraMap R (FractionRing R) (π ^ k * s))⁻¹ *
        algebraMap R (FractionRing R) (π ^ k * s)) * v j by
      rw [map_mul]; ring]
    rw [inv_mul_cancel₀ hπs, one_mul]

lemma hasFinLen_of_isExactOverF [IsDomain R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) {C : BoundedFreeComplex R} (hex : IsExactOverF C) :
    C.HasFinLen := by
  intro n
  have hne : Module.length R (C.homology n) ≠ ⊤ := by
    rw [Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
    have hnoeth : IsNoetherian R (C.homology n) :=
      show IsNoetherian R (LinearMap.ker (C.d n) ⧸
        (LinearMap.range (C.d (n + 1))).comap (LinearMap.ker (C.d n)).subtype) from inferInstance
    refine ⟨hnoeth, ?_⟩
    obtain ⟨S, hS⟩ := hnoeth.noetherian (⊤ : Submodule R (C.homology n))
    have htor : ∀ x : C.homology n, ∃ r : R, r ≠ 0 ∧ r • x = 0 := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ w =>
        have hv : (fun i => algebraMap R (FractionRing R) (w.1 i)) ∈ LinearMap.ker (dF C n) := by
          rw [LinearMap.mem_ker, dF_comp_algebraMap]
          ext j
          have := congr_fun w.2 j
          simp [this]
        rw [← hex n] at hv
        obtain ⟨u, hu⟩ := hv
        have hclear : ∃ (r : R) (u' : Fin (C.rank (n + 1 + 1)) → R), r ≠ 0 ∧
            ∀ i, algebraMap R (FractionRing R) r * u i = algebraMap R (FractionRing R) (u' i) := by
          classical
          have h1 : ∀ i : Fin (C.rank (n + 1 + 1)), ∃ p : R × nonZeroDivisors R,
              algebraMap R (FractionRing R) p.2.1 * u i = algebraMap R (FractionRing R) p.1 := by
            intro i
            obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (u i)
            exact ⟨⟨a, b⟩, by rw [mul_comm]; exact hab⟩
          choose p hp using h1
          let r : R := ∏ i : Fin (C.rank (n + 1 + 1)), (p i).2.1
          have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
            nonZeroDivisors.ne_zero (p i).2.2
          let u' : Fin (C.rank (n + 1 + 1)) → R := fun i =>
            (∏ j ∈ Finset.univ.erase i, (p j).2.1) * (p i).1
          refine ⟨r, u', hr, fun i => ?_⟩
          have hprod : r = (∏ j ∈ Finset.univ.erase i, (p j).2.1) * (p i).2.1 := by
            simpa [r, mul_comm] using
              (Finset.mul_prod_erase Finset.univ (fun j => (p j).2.1) (Finset.mem_univ i)).symm
          rw [hprod, map_mul, mul_assoc, hp i, ← map_mul]
        obtain ⟨r, u', hr0, hru⟩ := hclear
        refine ⟨r, hr0, ?_⟩
        change (Submodule.Quotient.mk ⟨r • w.1, Submodule.smul_mem _ _ w.2⟩ : C.homology n) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨u', ?_⟩
        ext j
        apply IsFractionRing.injective R (FractionRing R)
        have h1 := congr_fun (dF_comp_algebraMap C (n + 1) u') j
        have h2 : (fun i => algebraMap R (FractionRing R) (u' i)) =
            algebraMap R (FractionRing R) r • u := by
          ext i; exact (hru i).symm
        rw [h2, map_smul, hu] at h1
        simpa [Pi.smul_apply, smul_eq_mul, map_mul] using h1.symm
    choose f hf0 hfz using htor
    let r : R := ∏ x ∈ S, f x
    have hr0 : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hf0 x
    have hr_ann : ∀ y : C.homology n, r • y = 0 := by
      intro y
      have hy : y ∈ Submodule.span R (S : Set (C.homology n)) := by rw [hS]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro x hx
        have hdiv : f x ∣ r := Finset.dvd_prod_of_mem f hx
        rcases hdiv with ⟨q, hq⟩
        rw [hq, mul_comm, mul_smul, hfz x, smul_zero]
      · simp
      · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
      · intro c x _ hx; rw [smul_comm, hx, smul_zero]
    have hArtRing : IsArtinianRing (R ⧸ Ideal.span {r}) := isArtinianRing_quotient_span hdim hr0
    let actHom : R →+* Module.End ℤ (C.homology n) :=
      { toFun := fun a =>
          { toFun := fun y => a • y
            map_add' := smul_add a
            map_smul' := fun z y => by simp only [RingHom.id_apply]; exact smul_comm a z y }
        map_one' := by apply LinearMap.ext; intro y; exact one_smul R y
        map_mul' := fun a b => by apply LinearMap.ext; intro y; exact mul_smul a b y
        map_zero' := by apply LinearMap.ext; intro y; exact zero_smul R y
        map_add' := fun a b => by apply LinearMap.ext; intro y; exact add_smul a b y }
    let smulHom : (R ⧸ Ideal.span {r}) →+* Module.End ℤ (C.homology n) :=
      Ideal.Quotient.lift (Ideal.span {r}) actHom (by
        intro a ha
        rw [Ideal.mem_span_singleton] at ha
        rcases ha with ⟨q, rfl⟩
        apply LinearMap.ext; intro y
        change (r * q) • y = 0
        rw [mul_comm, mul_smul, hr_ann y, smul_zero])
    let mQuot : Module (R ⧸ Ideal.span {r}) (C.homology n) := Module.compHom (C.homology n) smulHom
    have hsmul_eq : ∀ (a : R) (y : C.homology n),
        @HSMul.hSMul (R ⧸ Ideal.span {r}) (C.homology n) (C.homology n) (@instHSMul _ _ mQuot.toSMul)
          (Ideal.Quotient.mk (Ideal.span {r}) a) y = a • y := fun _ _ => rfl
    have hfinQuot : @Module.Finite (R ⧸ Ideal.span {r}) (C.homology n) _ _ mQuot := by
      let := mQuot
      rw [Module.finite_def]
      refine ⟨S, ?_⟩
      apply top_unique
      intro y _
      have hy : y ∈ Submodule.span R (S : Set (C.homology n)) := by rw [hS]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro x hx; exact Submodule.subset_span hx
      · exact Submodule.zero_mem _
      · intro x z _ _ hx hz; exact Submodule.add_mem _ hx hz
      · intro c x _ hx
        change c • x ∈ _
        rw [← hsmul_eq c x]
        exact Submodule.smul_mem _ _ hx
    have hArtQuot : @IsArtinian (R ⧸ Ideal.span {r}) (C.homology n) _ _ mQuot := by
      let := mQuot
      have := hArtRing
      have := hfinQuot
      exact inferInstance
    rw [isArtinian_iff] at hArtQuot ⊢
    let liftSub : Submodule R (C.homology n) → @Submodule (R ⧸ Ideal.span {r}) (C.homology n) _ _ mQuot :=
      fun N =>
        { carrier := N
          add_mem' := N.add_mem'
          zero_mem' := N.zero_mem'
          smul_mem' := fun c x hx => by
            induction c using Quotient.inductionOn' with
            | h a =>
              change @HSMul.hSMul (R ⧸ Ideal.span {r}) (C.homology n) (C.homology n)
                (@instHSMul _ _ mQuot.toSMul) (Ideal.Quotient.mk (Ideal.span {r}) a) x ∈ N
              rw [hsmul_eq]
              exact N.smul_mem a hx }
    exact InvImage.wf liftSub hArtQuot
  exact lt_top_iff_ne_top.mpr hne

end Section2

section Section3

variable {R : Type} [CommRing R]

def matComplex {k : ℕ} (A : Matrix (Fin k) (Fin k) R) : BoundedFreeComplex R where
  rank n := if n = 0 ∨ n = 1 then k else 0
  bounded := ⟨0, 1, fun n hn => by
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    simp [h0, h1]⟩
  d n :=
    if hn : n = 0 then
      hn.symm ▸ Matrix.toLin' A
    else 0
  d_comp n := by
    by_cases hn : n = 0
    · subst hn
      apply LinearMap.ext; intro v
      ext i
      simp
    · apply LinearMap.ext; intro v
      ext i
      simp [hn]

lemma matComplex_d_eq_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) R) {n : ℤ} (hn : n ≠ 0) :
    (matComplex A).d n = 0 :=
  dif_neg hn

lemma mulComplex_d_eq_zero (r : R) {n : ℤ} (hn : n ≠ 0) :
    (mulComplex R r).d n = 0 :=
  dif_neg hn

lemma mulComplex_areIso_matComplex (r : R) :
    AreIso (mulComplex R r) (matComplex (Matrix.of fun _ _ : Fin 1 => r)) := by
  refine ⟨⟨fun n => LinearMap.id, fun n => ?_⟩, fun _ => Function.bijective_id⟩
  by_cases hn : n = 0
  · subst hn
    apply LinearMap.ext; intro v
    ext i
    change ((Matrix.of fun _ _ : Fin 1 => r).mulVec v) i = r * v ⟨0, by simp [mulComplex]⟩
    simp [Matrix.mulVec, dotProduct]
    rfl
  · apply LinearMap.ext; intro v
    change (matComplex (Matrix.of fun _ _ : Fin 1 => r)).d n v = (mulComplex R r).d n v
    rw [matComplex_d_eq_zero _ hn, mulComplex_d_eq_zero _ hn]
    rfl

lemma matComplex_isExact_of_isUnit {k : ℕ} {A : Matrix (Fin k) (Fin k) R}
    (hA : IsUnit A) : (matComplex A).IsExact := by
  rcases hA with ⟨U, rfl⟩
  intro n
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  by_cases h0 : n = 0
  · subst h0
    constructor
    · rintro ⟨u, rfl⟩
      exact LinearMap.congr_fun ((matComplex U.1).d_comp 0) u
    · intro hv
      refine ⟨0, ?_⟩
      simp only [map_zero]
      let v' : Fin k → R := v
      have hv' : U.1.mulVec v' = 0 := hv
      have hmul := congr_arg (fun w => U.inv.mulVec w) hv'
      rw [Matrix.mulVec_mulVec, U.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul.symm
  · by_cases hm1 : n = -1
    · subst hm1
      constructor
      · intro _
        rw [matComplex_d_eq_zero _ (by omega)]; rfl
      · intro _
        let v' : Fin k → R := v
        refine ⟨U.inv.mulVec v', ?_⟩
        change U.1.mulVec (U.inv.mulVec v') = v'
        rw [Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]
    · have hr : (matComplex U.1).rank (n + 1) = 0 := by
        simp only [matComplex]; rw [if_neg]; omega
      have hsub : Subsingleton (Fin ((matComplex U.1).rank (n + 1)) → R) := by
        rw [hr]; infer_instance
      exact ⟨fun _ => by rw [matComplex_d_eq_zero _ h0]; rfl, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

lemma mulComplex_isExact_of_isUnit {u : R} (hu : IsUnit u) : (mulComplex R u).IsExact := by
  rcases hu with ⟨U, rfl⟩
  intro n
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  by_cases h0 : n = 0
  · subst h0
    constructor
    · rintro ⟨w, rfl⟩; exact LinearMap.congr_fun ((mulComplex R U.1).d_comp 0) w
    · intro hv
      refine ⟨0, ?_⟩
      simp only [map_zero]
      let v' : Fin 1 → R := v
      change (0 : Fin 1 → R) = v'
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have h1 : U.1 * v' 0 = 0 := congr_fun hv ⟨0, by simp [mulComplex]⟩
      have h2 := congr_arg (fun x => U.inv * x) h1
      rw [← mul_assoc, U.inv_val, one_mul, mul_zero] at h2
      exact h2.symm
  · by_cases hm1 : n = -1
    · subst hm1
      constructor
      · intro _
        rw [mulComplex_d_eq_zero _ (by omega)]; rfl
      · intro _
        let v' : Fin 1 → R := v
        refine ⟨fun _ => U.inv * v' 0, ?_⟩
        change (fun _ : Fin 1 => U.1 * (U.inv * v' 0)) = v'
        ext i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        rw [← mul_assoc, U.val_inv, one_mul]
    · have hr : (mulComplex R U.1).rank (n + 1) = 0 := by
        simp only [mulComplex]; rw [if_neg]; omega
      have hsub : Subsingleton (Fin ((mulComplex R U.1).rank (n + 1)) → R) := by
        rw [hr]; infer_instance
      exact ⟨fun _ => by rw [mulComplex_d_eq_zero _ h0]; rfl, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

lemma matComplex_isExactOverF_of_det_ne_zero [IsDomain R] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) R} (hA : A.det ≠ 0) :
    IsExactOverF (matComplex A) := by
  let AF : Matrix (Fin k) (Fin k) (FractionRing R) := A.map (algebraMap R (FractionRing R))
  have hdet : AF.det ≠ 0 := by
    change (RingHom.mapMatrix (algebraMap R (FractionRing R)) A).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hA
  have hunit : IsUnit AF := (Matrix.isUnit_iff_isUnit_det AF).mpr (isUnit_iff_ne_zero.mpr hdet)
  rcases hunit with ⟨U, hU⟩
  have hAF : ∀ v : Fin k → FractionRing R,
      dF (matComplex A) 0 v = AF.mulVec v := by
    intro v
    have hmat : LinearMap.toMatrix' ((matComplex A).d 0) = A := by
      change LinearMap.toMatrix' (Matrix.toLin' A) = A
      exact LinearMap.toMatrix'_toLin' A
    change (Matrix.toLin' ((LinearMap.toMatrix' ((matComplex A).d 0)).map (algebraMap R (FractionRing R)))) v = AF.mulVec v
    rw [hmat]
    rfl
  intro n
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  by_cases h0 : n = 0
  · subst h0
    constructor
    · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun (dF_comp (matComplex A) 0) u
    · intro hv
      refine ⟨0, ?_⟩
      simp only [map_zero]
      let v' : Fin k → FractionRing R := v
      have hv' : U.1.mulVec v' = 0 := by
        rw [hU]; exact (hAF v').symm.trans hv
      have hmul := congr_arg (fun w => U.inv.mulVec w) hv'
      rw [Matrix.mulVec_mulVec, U.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul.symm
  · by_cases hm1 : n = -1
    · subst hm1
      constructor
      · intro _
        have h0F : dF (matComplex A) (-1) = 0 := by
          unfold dF; rw [matComplex_d_eq_zero _ (by omega), map_zero]
          have : Matrix.map (0 : Matrix (Fin ((matComplex A).rank (-1)))
              (Fin ((matComplex A).rank (-1 + 1))) R) (algebraMap R (FractionRing R)) = 0 := by
            ext i j; simp
          rw [this, map_zero]
        rw [h0F]; rfl
      · intro _
        let v' : Fin k → FractionRing R := v
        refine ⟨U.inv.mulVec v', ?_⟩
        change dF (matComplex A) 0 (U.inv.mulVec v') = v'
        rw [hAF, ← hU, Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]
    · have hr : (matComplex A).rank (n + 1) = 0 := by
        simp only [matComplex]; rw [if_neg]; omega
      have hsub : Subsingleton (Fin ((matComplex A).rank (n + 1)) → FractionRing R) := by
        rw [hr]; infer_instance
      have hdnF : dF (matComplex A) n = 0 := by
        unfold dF; rw [matComplex_d_eq_zero _ h0, map_zero]
        have : Matrix.map (0 : Matrix (Fin ((matComplex A).rank n))
            (Fin ((matComplex A).rank (n + 1))) R) (algebraMap R (FractionRing R)) = 0 := by
          ext i j; simp
        rw [this, map_zero]
      exact ⟨fun _ => by rw [hdnF]; rfl, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

lemma matComplex_hasFinLen_of_det_ne_zero [IsDomain R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) {k : ℕ} {A : Matrix (Fin k) (Fin k) R} (hA : A.det ≠ 0) :
    (matComplex A).HasFinLen :=
  hasFinLen_of_isExactOverF hdim (matComplex_isExactOverF_of_det_ne_zero hA)

lemma mulComplex_hasFinLen [IsDomain R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) {a : R} (ha : a ≠ 0) :
    (mulComplex R a).HasFinLen := by
  have hex : IsExactOverF (mulComplex R a) := by
    have h1 := matComplex_isExactOverF_of_det_ne_zero (A := Matrix.of fun _ _ : Fin 1 => a) (by
      rw [Matrix.det_unique]; exact ha)
    have heq : ∀ n, dF (mulComplex R a) n = dF (matComplex (Matrix.of fun _ _ : Fin 1 => a)) n := by
      intro n
      have hd : (mulComplex R a).d n = (matComplex (Matrix.of fun _ _ : Fin 1 => a)).d n := by
        by_cases hn : n = 0
        · subst hn
          apply LinearMap.ext; intro v; ext i
          change a * v ⟨0, by simp [mulComplex]⟩ = ((Matrix.of fun _ _ : Fin 1 => a).mulVec v) i
          simp [Matrix.mulVec, dotProduct]
          rfl
        · rw [mulComplex_d_eq_zero _ hn, matComplex_d_eq_zero _ hn]; rfl
      unfold dF
      rw [hd]
      rfl
    intro n
    rw [heq (n + 1), heq n]
    exact h1 n
  exact hasFinLen_of_isExactOverF hdim hex

lemma matComplex_areIso_of_mul_units {k : ℕ} (A U V : Matrix (Fin k) (Fin k) R)
    (hU : IsUnit U) (hV : IsUnit V) :
    AreIso (matComplex A) (matComplex (U * A * V)) := by
  rcases hU with ⟨u, rfl⟩
  rcases hV with ⟨v, rfl⟩
  refine ⟨⟨fun n =>
    if hn1 : n = 1 then
      hn1.symm ▸ Matrix.toLin' v.inv
    else if hn0 : n = 0 then
      hn0.symm ▸ Matrix.toLin' u.1
    else 0, fun n => ?_⟩, fun n => ?_⟩
  · by_cases hn0 : n = 0
    · subst hn0
      apply LinearMap.ext; intro x
      let x' : Fin k → R := x
      change (u.1 * A * v.1).mulVec (v.inv.mulVec x') = u.1.mulVec (A.mulVec x')
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        v.val_inv, Matrix.mul_one]
    · apply LinearMap.ext; intro x
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        matComplex_d_eq_zero _ hn0, matComplex_d_eq_zero _ hn0]
      simp
  · by_cases hn1 : n = 1
    · subst hn1
      change Function.Bijective (Matrix.toLin' v.inv)
      refine ⟨fun x y hxy => ?_, fun y => ⟨v.1.mulVec y, ?_⟩⟩
      · have h := congr_arg (fun w => v.1.mulVec w) hxy
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, v.val_inv] using h
      · simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    · by_cases hn0 : n = 0
      · subst hn0
        change Function.Bijective (Matrix.toLin' u.1)
        refine ⟨fun x y hxy => ?_, fun y => ⟨u.inv.mulVec y, ?_⟩⟩
        · have h := congr_arg (fun w => u.inv.mulVec w) hxy
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, u.inv_val] using h
        · simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
      · have hr : (matComplex A).rank n = 0 := by simp [matComplex, hn0, hn1]
        have hr' : (matComplex (u.1 * A * v.1)).rank n = 0 := by simp [matComplex, hn0, hn1]
        have hsub : Subsingleton (Fin ((matComplex A).rank n) → R) := by rw [hr]; infer_instance
        have hsub' : Subsingleton (Fin ((matComplex (u.1 * A * v.1)).rank n) → R) := by rw [hr']; infer_instance
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

def sesMatBlock {m n : ℕ} (B : Matrix (Fin m) (Fin m) R) (C : Matrix (Fin m) (Fin n) R)
    (A : Matrix (Fin n) (Fin n) R) :
    ShortExactSeq (matComplex B)
      (matComplex ((Matrix.fromBlocks B C 0 A).reindex finSumFinEquiv finSumFinEquiv))
      (matComplex A) where
  i :=
    { f := fun deg =>
        if h0 : deg = 0 then
          h0.symm ▸ ((splitVec R m n).symm.toLinearMap.comp (LinearMap.inl R (Fin m → R) (Fin n → R)))
        else if h1 : deg = 1 then
          h1.symm ▸ ((splitVec R m n).symm.toLinearMap.comp (LinearMap.inl R (Fin m → R) (Fin n → R)))
        else 0
      comm := fun deg => by
        by_cases h0 : deg = 0
        · subst h0
          apply LinearMap.ext; intro x
          let x' : Fin m → R := x
          apply (splitVec R m n).injective
          have h1 : splitVec R m n ((splitVec R m n).symm (B.mulVec x', 0)) = (B.mulVec x', 0) :=
            (splitVec R m n).apply_symm_apply _
          change splitVec R m n (((Matrix.fromBlocks B C 0 A).reindex finSumFinEquiv finSumFinEquiv).mulVec
            ((splitVec R m n).symm (x', 0))) = splitVec R m n ((splitVec R m n).symm (B.mulVec x', 0))
          rw [h1]
          ext i
          · change (((Matrix.fromBlocks B C 0 A).reindex finSumFinEquiv finSumFinEquiv).mulVec
                (fun k => Sum.elim x' 0 (finSumFinEquiv.symm k))) (finSumFinEquiv (Sum.inl i)) =
              B.mulVec x' i
            simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
              Equiv.symm_apply_apply]
            rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
            simp
          · change (((Matrix.fromBlocks B C 0 A).reindex finSumFinEquiv finSumFinEquiv).mulVec
                (fun k => Sum.elim x' 0 (finSumFinEquiv.symm k))) (finSumFinEquiv (Sum.inr i)) = 0
            simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
              Equiv.symm_apply_apply]
            rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
            simp
        · apply LinearMap.ext; intro x
          rw [LinearMap.comp_apply, LinearMap.comp_apply,
            matComplex_d_eq_zero _ h0, matComplex_d_eq_zero _ h0]
          exact (map_zero _).symm }
  p :=
    { f := fun deg =>
        if h0 : deg = 0 then
          h0.symm ▸ ((LinearMap.snd R (Fin m → R) (Fin n → R)).comp (splitVec R m n).toLinearMap)
        else if h1 : deg = 1 then
          h1.symm ▸ ((LinearMap.snd R (Fin m → R) (Fin n → R)).comp (splitVec R m n).toLinearMap)
        else 0
      comm := fun deg => by
        by_cases h0 : deg = 0
        · subst h0
          apply LinearMap.ext; intro w
          let w' : Fin (m + n) → R := w
          ext j
          let j' : Fin n := j
          change A.mulVec (fun i => w' (finSumFinEquiv (Sum.inr i))) j' =
            (((Matrix.fromBlocks B C 0 A).reindex finSumFinEquiv finSumFinEquiv).mulVec w')
              (finSumFinEquiv (Sum.inr j'))
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply]
          rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
          simp
        · apply LinearMap.ext; intro w
          rw [LinearMap.comp_apply, LinearMap.comp_apply,
            matComplex_d_eq_zero _ h0, matComplex_d_eq_zero _ h0]
          exact (map_zero _).symm }
  inj deg := by
    by_cases h0 : deg = 0
    · subst h0
      intro x y hxy
      let x' : Fin m → R := x
      let y' : Fin m → R := y
      have h1 : (splitVec R m n).symm (x', 0) = (splitVec R m n).symm (y', 0) := hxy
      have h2 := congr_arg (splitVec R m n) h1
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
      exact congr_arg Prod.fst h2
    · by_cases h1 : deg = 1
      · subst h1
        intro x y hxy
        let x' : Fin m → R := x
        let y' : Fin m → R := y
        have h1' : (splitVec R m n).symm (x', 0) = (splitVec R m n).symm (y', 0) := hxy
        have h2 := congr_arg (splitVec R m n) h1'
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
        exact congr_arg Prod.fst h2
      · have hr : (matComplex B).rank deg = 0 := by simp [matComplex, h0, h1]
        have hsub : Subsingleton (Fin ((matComplex B).rank deg) → R) := by rw [hr]; infer_instance
        intro x y _; exact Subsingleton.elim x y
  surj deg := by
    by_cases h0 : deg = 0
    · subst h0
      intro y
      let y' : Fin n → R := y
      refine ⟨(splitVec R m n).symm (0, y'), ?_⟩
      change (splitVec R m n ((splitVec R m n).symm (0, y'))).2 = y'
      rw [LinearEquiv.apply_symm_apply]
    · by_cases h1 : deg = 1
      · subst h1
        intro y
        let y' : Fin n → R := y
        refine ⟨(splitVec R m n).symm (0, y'), ?_⟩
        change (splitVec R m n ((splitVec R m n).symm (0, y'))).2 = y'
        rw [LinearEquiv.apply_symm_apply]
      · have hr : (matComplex A).rank deg = 0 := by simp [matComplex, h0, h1]
        have hsub : Subsingleton (Fin ((matComplex A).rank deg) → R) := by rw [hr]; infer_instance
        intro y; exact ⟨0, Subsingleton.elim _ _⟩
  exact deg := by
    by_cases h0 : deg = 0
    · subst h0
      ext w
      change (∃ x : Fin m → R, (splitVec R m n).symm (x, 0) = w) ↔ (splitVec R m n w).2 = 0
      constructor
      · rintro ⟨x, rfl⟩; simp
      · intro hw
        refine ⟨(splitVec R m n w).1, ?_⟩
        apply (splitVec R m n).injective
        rw [LinearEquiv.apply_symm_apply]
        ext j
        · rfl
        · simp [hw]
    · by_cases h1 : deg = 1
      · subst h1
        ext w
        change (∃ x : Fin m → R, (splitVec R m n).symm (x, 0) = w) ↔ (splitVec R m n w).2 = 0
        constructor
        · rintro ⟨x, rfl⟩; simp
        · intro hw
          refine ⟨(splitVec R m n w).1, ?_⟩
          apply (splitVec R m n).injective
          rw [LinearEquiv.apply_symm_apply]
          ext j
          · rfl
          · simp [hw]
      · have hr : (matComplex ((Matrix.fromBlocks B C 0 A).reindex finSumFinEquiv finSumFinEquiv)).rank deg = 0 := by
          simp [matComplex, h0, h1]
        have hrA : (matComplex A).rank deg = 0 := by simp [matComplex, h0, h1]
        have hsub : Subsingleton (Fin ((matComplex ((Matrix.fromBlocks B C 0 A).reindex finSumFinEquiv finSumFinEquiv)).rank deg) → R) := by
          rw [hr]; infer_instance
        have hsubA : Subsingleton (Fin ((matComplex A).rank deg) → R) := by
          rw [hrA]; infer_instance
        ext w
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

lemma classOf_matComplex_mul [IsDomain R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) {k : ℕ}
    {A B : Matrix (Fin k) (Fin k) R} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    classOf ⟨matComplex (A * B), matComplex_hasFinLen_of_det_ne_zero hdim (by rw [Matrix.det_mul]; exact mul_ne_zero hA hB)⟩ =
      classOf ⟨matComplex A, matComplex_hasFinLen_of_det_ne_zero hdim hA⟩ +
      classOf ⟨matComplex B, matComplex_hasFinLen_of_det_ne_zero hdim hB⟩ := by
  let re : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R ≃+* Matrix (Fin (k + k)) (Fin (k + k)) R :=
    Matrix.reindexRingEquiv R finSumFinEquiv
  let M : Matrix (Fin (k + k)) (Fin (k + k)) R := re (Matrix.fromBlocks B 1 0 A)
  let U : Matrix (Fin (k + k)) (Fin (k + k)) R := re (Matrix.fromBlocks 1 0 A (-1))
  let V : Matrix (Fin (k + k)) (Fin (k + k)) R := re (Matrix.fromBlocks 0 1 1 (-B))
  let Vinv : Matrix (Fin (k + k)) (Fin (k + k)) R := re (Matrix.fromBlocks B 1 1 0)
  let D : Matrix (Fin (k + k)) (Fin (k + k)) R := re (Matrix.fromBlocks 1 0 0 (A * B))
  have hU : IsUnit U := by
    refine ⟨⟨U, U, ?_, ?_⟩, rfl⟩ <;>
    · simp only [U, ← map_mul, Matrix.fromBlocks_multiply, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
        neg_neg, add_zero, zero_add, add_neg_cancel, Matrix.fromBlocks_one, map_one]
  have hV : IsUnit V := by
    refine ⟨⟨V, Vinv, ?_, ?_⟩, rfl⟩
    · simp only [V, Vinv, ← map_mul, Matrix.fromBlocks_multiply, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
        neg_zero, add_zero, zero_add, add_neg_cancel, Matrix.fromBlocks_one, map_one]
    · simp only [V, Vinv, ← map_mul, Matrix.fromBlocks_multiply, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
        neg_zero, add_zero, zero_add, add_neg_cancel, Matrix.fromBlocks_one, map_one]
  have hUMV : U * M * V = D := by
    simp only [U, M, V, D, ← map_mul, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
      neg_zero, add_zero, zero_add, add_neg_cancel]
  have hdetM : M.det ≠ 0 := by
    change ((Matrix.fromBlocks B 1 0 A).reindex finSumFinEquiv finSumFinEquiv).det ≠ 0
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hB hA
  have hdetD : D.det ≠ 0 := by
    change ((Matrix.fromBlocks 1 0 0 (A * B)).reindex finSumFinEquiv finSumFinEquiv).det ≠ 0
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
      Matrix.det_mul]
    exact mul_ne_zero hA hB
  have hses1 := classOf_eq_add_of_ses
    (C' := ⟨matComplex B, matComplex_hasFinLen_of_det_ne_zero hdim hB⟩)
    (C := ⟨matComplex M, matComplex_hasFinLen_of_det_ne_zero hdim hdetM⟩)
    (C'' := ⟨matComplex A, matComplex_hasFinLen_of_det_ne_zero hdim hA⟩)
    (sesMatBlock B 1 A)
  have hiso : AreIso (matComplex M) (matComplex D) := by
    rw [← hUMV]
    exact matComplex_areIso_of_mul_units M U V hU hV
  have hMD := classOf_eq_of_iso
    (C := ⟨matComplex M, matComplex_hasFinLen_of_det_ne_zero hdim hdetM⟩)
    (D := ⟨matComplex D, matComplex_hasFinLen_of_det_ne_zero hdim hdetD⟩) hiso
  have h1fl : (matComplex (1 : Matrix (Fin k) (Fin k) R)).HasFinLen :=
    hasFinLen_of_isExact (matComplex_isExact_of_isUnit isUnit_one)
  have hses2 := classOf_eq_add_of_ses
    (C' := ⟨matComplex (1 : Matrix (Fin k) (Fin k) R), h1fl⟩)
    (C := ⟨matComplex D, matComplex_hasFinLen_of_det_ne_zero hdim hdetD⟩)
    (C'' := ⟨matComplex (A * B), matComplex_hasFinLen_of_det_ne_zero hdim (by rw [Matrix.det_mul]; exact mul_ne_zero hA hB)⟩)
    (sesMatBlock 1 0 (A * B))
  have h1zero : classOf ⟨matComplex (1 : Matrix (Fin k) (Fin k) R), h1fl⟩ = 0 :=
    classOf_eq_zero_of_exact (matComplex_isExact_of_isUnit isUnit_one)
  rw [h1zero, zero_add] at hses2
  rw [← hses2, ← hMD, hses1, add_comm]

lemma classOf_mulComplex_mul [IsDomain R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    classOf ⟨mulComplex R (a * b), mulComplex_hasFinLen hdim (mul_ne_zero ha hb)⟩ =
      classOf ⟨mulComplex R a, mulComplex_hasFinLen hdim ha⟩ +
      classOf ⟨mulComplex R b, mulComplex_hasFinLen hdim hb⟩ := by
  let A : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ => a
  let B : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ => b
  have hAB : A * B = Matrix.of fun _ _ => a * b := by
    ext i j; simp [A, B, Matrix.mul_apply]
  have h1 := classOf_eq_of_iso
    (C := ⟨mulComplex R (a * b), mulComplex_hasFinLen hdim (mul_ne_zero ha hb)⟩)
    (D := ⟨matComplex (A * B), matComplex_hasFinLen_of_det_ne_zero hdim (by rw [hAB, Matrix.det_unique]; exact mul_ne_zero ha hb)⟩)
    (show AreIso (mulComplex R (a * b)) (matComplex (A * B)) by
      rw [hAB]; exact mulComplex_areIso_matComplex (a * b))
  have h2 := classOf_eq_of_iso
    (C := ⟨mulComplex R a, mulComplex_hasFinLen hdim ha⟩)
    (D := ⟨matComplex A, matComplex_hasFinLen_of_det_ne_zero hdim (by rw [Matrix.det_unique]; exact ha)⟩)
    (mulComplex_areIso_matComplex a)
  have h3 := classOf_eq_of_iso
    (C := ⟨mulComplex R b, mulComplex_hasFinLen hdim hb⟩)
    (D := ⟨matComplex B, matComplex_hasFinLen_of_det_ne_zero hdim (by rw [Matrix.det_unique]; exact hb)⟩)
    (mulComplex_areIso_matComplex b)
  rw [h1, h2, h3]
  exact classOf_matComplex_mul hdim (by rw [Matrix.det_unique]; exact ha) (by rw [Matrix.det_unique]; exact hb)

noncomputable def Phi0 [IsDomain R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1) :
    (FractionRing R)ˣ →* Multiplicative (K0m R) where
  toFun u :=
    let p := Classical.choose (IsLocalization.surj (nonZeroDivisors R) u.1)
    have hp : u.1 * algebraMap R (FractionRing R) p.2.1 = algebraMap R (FractionRing R) p.1 :=
      Classical.choose_spec (IsLocalization.surj (nonZeroDivisors R) u.1)
    have hb : p.2.1 ≠ 0 := nonZeroDivisors.ne_zero p.2.2
    have ha : p.1 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hp
      have hb' : algebraMap R (FractionRing R) p.2.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb
      exact mul_ne_zero u.ne_zero hb' hp
    Multiplicative.ofAdd
      (classOf ⟨mulComplex R p.1, mulComplex_hasFinLen hdim ha⟩ -
       classOf ⟨mulComplex R p.2.1, mulComplex_hasFinLen hdim hb⟩)
  map_one' := by
    dsimp only
    set p := Classical.choose (IsLocalization.surj (nonZeroDivisors R) (1 : (FractionRing R)ˣ).1)
    have hp : (1 : FractionRing R) * algebraMap R (FractionRing R) p.2.1 =
        algebraMap R (FractionRing R) p.1 :=
      Classical.choose_spec (IsLocalization.surj (nonZeroDivisors R) (1 : (FractionRing R)ˣ).1)
    rw [one_mul] at hp
    have heq : p.2.1 = p.1 := IsFractionRing.injective R (FractionRing R) hp
    have hsub : classOf ⟨mulComplex R p.1, mulComplex_hasFinLen hdim (by
        rw [← heq]; exact nonZeroDivisors.ne_zero p.2.2)⟩ -
      classOf ⟨mulComplex R p.2.1, mulComplex_hasFinLen hdim (nonZeroDivisors.ne_zero p.2.2)⟩ = 0 := by
      have hC : (⟨mulComplex R p.1, mulComplex_hasFinLen hdim (by
          rw [← heq]; exact nonZeroDivisors.ne_zero p.2.2)⟩ : FinLenComplex R) =
        ⟨mulComplex R p.2.1, mulComplex_hasFinLen hdim (nonZeroDivisors.ne_zero p.2.2)⟩ := by
        ext; exact congr_arg (mulComplex R) heq.symm
      rw [hC, sub_self]
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1
  map_mul' u v := by
    dsimp only
    set p := Classical.choose (IsLocalization.surj (nonZeroDivisors R) (u * v).1)
    have hp := Classical.choose_spec (IsLocalization.surj (nonZeroDivisors R) (u * v).1)
    set p1 := Classical.choose (IsLocalization.surj (nonZeroDivisors R) u.1)
    have hp1 := Classical.choose_spec (IsLocalization.surj (nonZeroDivisors R) u.1)
    set p2 := Classical.choose (IsLocalization.surj (nonZeroDivisors R) v.1)
    have hp2 := Classical.choose_spec (IsLocalization.surj (nonZeroDivisors R) v.1)
    have hb : p.2.1 ≠ 0 := nonZeroDivisors.ne_zero p.2.2
    have hb1 : p1.2.1 ≠ 0 := nonZeroDivisors.ne_zero p1.2.2
    have hb2 : p2.2.1 ≠ 0 := nonZeroDivisors.ne_zero p2.2.2
    have ha : p.1 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hp
      exact mul_ne_zero (u * v).ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb) hp
    have ha1 : p1.1 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hp1
      exact mul_ne_zero u.ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb1) hp1
    have ha2 : p2.1 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hp2
      exact mul_ne_zero v.ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb2) hp2
    have heq : p.1 * (p1.2.1 * p2.2.1) = p.2.1 * (p1.1 * p2.1) := by
      apply IsFractionRing.injective R (FractionRing R)
      simp only [map_mul]
      rw [← hp, ← hp1, ← hp2]
      change (u.1 * v.1) * algebraMap R (FractionRing R) p.2.1 *
        (algebraMap R (FractionRing R) p1.2.1 * algebraMap R (FractionRing R) p2.2.1) = _
      ring
    have h1 := classOf_mulComplex_mul hdim ha (mul_ne_zero hb1 hb2)
    have h2 := classOf_mulComplex_mul hdim hb1 hb2
    have h3 := classOf_mulComplex_mul hdim hb (mul_ne_zero ha1 ha2)
    have h4 := classOf_mulComplex_mul hdim ha1 ha2
    have h5 : classOf ⟨mulComplex R (p.1 * (p1.2.1 * p2.2.1)),
        mulComplex_hasFinLen hdim (mul_ne_zero ha (mul_ne_zero hb1 hb2))⟩ =
      classOf ⟨mulComplex R (p.2.1 * (p1.1 * p2.1)),
        mulComplex_hasFinLen hdim (mul_ne_zero hb (mul_ne_zero ha1 ha2))⟩ := by
      congr 1; ext; exact congr_arg (mulComplex R) heq
    rw [h1, h2, h3, h4] at h5
    change Multiplicative.ofAdd
      (classOf ⟨mulComplex R p.1, mulComplex_hasFinLen hdim ha⟩ -
       classOf ⟨mulComplex R p.2.1, mulComplex_hasFinLen hdim hb⟩) =
      Multiplicative.ofAdd
      (classOf ⟨mulComplex R p1.1, mulComplex_hasFinLen hdim ha1⟩ -
       classOf ⟨mulComplex R p1.2.1, mulComplex_hasFinLen hdim hb1⟩) *
      Multiplicative.ofAdd
      (classOf ⟨mulComplex R p2.1, mulComplex_hasFinLen hdim ha2⟩ -
       classOf ⟨mulComplex R p2.2.1, mulComplex_hasFinLen hdim hb2⟩)
    rw [← ofAdd_add]
    congr 1
    have := congr_arg (fun z => z - classOf ⟨mulComplex R p.2.1, mulComplex_hasFinLen hdim hb⟩ -
      classOf ⟨mulComplex R p1.2.1, mulComplex_hasFinLen hdim hb1⟩ -
      classOf ⟨mulComplex R p2.2.1, mulComplex_hasFinLen hdim hb2⟩) h5
    abel_nf at this ⊢
    exact this

lemma Phi0_apply_div [IsDomain R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    Multiplicative.toAdd (Phi0 hdim (unitOfNonzero R a ha / unitOfNonzero R b hb)) =
      classOf ⟨mulComplex R a, mulComplex_hasFinLen hdim ha⟩ -
      classOf ⟨mulComplex R b, mulComplex_hasFinLen hdim hb⟩ := by
  dsimp only [Phi0, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  set p := Classical.choose (IsLocalization.surj (nonZeroDivisors R)
    (unitOfNonzero R a ha / unitOfNonzero R b hb).1)
  have hp : (unitOfNonzero R a ha / unitOfNonzero R b hb).1 * algebraMap R (FractionRing R) p.2.1 =
      algebraMap R (FractionRing R) p.1 :=
    Classical.choose_spec (IsLocalization.surj (nonZeroDivisors R)
      (unitOfNonzero R a ha / unitOfNonzero R b hb).1)
  have hpb : p.2.1 ≠ 0 := nonZeroDivisors.ne_zero p.2.2
  have hpa : p.1 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hp
    exact mul_ne_zero (unitOfNonzero R a ha / unitOfNonzero R b hb).ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hpb) hp
  have heq : p.1 * b = p.2.1 * a := by
    apply IsFractionRing.injective R (FractionRing R)
    simp only [map_mul]
    rw [← hp]
    have hdiv : (unitOfNonzero R a ha / unitOfNonzero R b hb).1 =
        algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b := by
      simp [unitOfNonzero]
    rw [hdiv]
    have hbF : algebraMap R (FractionRing R) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb
    field_simp [hbF]
  have h1 := classOf_mulComplex_mul hdim hpa hb
  have h2 := classOf_mulComplex_mul hdim hpb ha
  have h3 : classOf ⟨mulComplex R (p.1 * b), mulComplex_hasFinLen hdim (mul_ne_zero hpa hb)⟩ =
      classOf ⟨mulComplex R (p.2.1 * a), mulComplex_hasFinLen hdim (mul_ne_zero hpb ha)⟩ := by
    congr 1; ext; exact congr_arg (mulComplex R) heq
  rw [h1, h2] at h3
  change classOf ⟨mulComplex R p.1, mulComplex_hasFinLen hdim hpa⟩ -
    classOf ⟨mulComplex R p.2.1, mulComplex_hasFinLen hdim hpb⟩ = _
  have := congr_arg (fun z => z - classOf ⟨mulComplex R p.2.1, mulComplex_hasFinLen hdim hpb⟩ -
    classOf ⟨mulComplex R b, mulComplex_hasFinLen hdim hb⟩) h3
  abel_nf at this ⊢
  exact this

noncomputable def PhiQuot [IsDomain R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1) :
    ((FractionRing R)ˣ ⧸ unitSubgroup R) →* Multiplicative (K0m R) :=
  QuotientGroup.lift (unitSubgroup R) (Phi0 hdim) (by
    rintro x ⟨u, rfl⟩
    have hu : u.1 ≠ 0 := u.ne_zero
    have hdiv : Units.map (algebraMap R (FractionRing R)).toMonoidHom u =
        unitOfNonzero R u.1 hu / unitOfNonzero R 1 one_ne_zero := by
      ext
      simp [unitOfNonzero]
    rw [hdiv]
    change Phi0 hdim _ = Multiplicative.ofAdd 0
    have h := Phi0_apply_div hdim hu one_ne_zero
    have h1 : classOf ⟨mulComplex R u.1, mulComplex_hasFinLen hdim hu⟩ = 0 :=
      classOf_eq_zero_of_exact (mulComplex_isExact_of_isUnit u.isUnit)
    have h2 : classOf ⟨mulComplex R 1, mulComplex_hasFinLen hdim one_ne_zero⟩ = 0 :=
      classOf_eq_zero_of_exact (mulComplex_isExact_of_isUnit isUnit_one)
    rw [h1, h2, sub_self] at h
    exact Multiplicative.toAdd.injective (by simpa using h))

noncomputable def Phi [IsDomain R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1) :
    Additive ((FractionRing R)ˣ ⧸ unitSubgroup R) →+ K0m R where
  toFun x := Multiplicative.toAdd (PhiQuot hdim (Additive.toMul x))
  map_zero' := by simp
  map_add' x y := by simp [toMul_add, map_mul, toAdd_mul]

noncomputable def PhiRange [IsDomain R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1) :
    AddSubgroup (K0m R) where
  carrier := Set.range (Phi hdim)
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, (Phi hdim).map_add x y⟩
  zero_mem' := ⟨0, (Phi hdim).map_zero⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, (Phi hdim).map_neg x⟩

lemma Phi_apply_div [IsDomain R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    Phi hdim (Additive.ofMul (QuotientGroup.mk (unitOfNonzero R a ha / unitOfNonzero R b hb))) =
      classOf ⟨mulComplex R a, mulComplex_hasFinLen hdim ha⟩ -
      classOf ⟨mulComplex R b, mulComplex_hasFinLen hdim hb⟩ :=
  Phi0_apply_div hdim ha hb

lemma classOf_mulComplex_mem_range [IsDomain R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1)
    {a : R} (ha : a ≠ 0) :
    classOf ⟨mulComplex R a, mulComplex_hasFinLen hdim ha⟩ ∈ PhiRange hdim := by
  refine ⟨Additive.ofMul (QuotientGroup.mk (unitOfNonzero R a ha / unitOfNonzero R 1 one_ne_zero)), ?_⟩
  rw [Phi_apply_div hdim ha one_ne_zero,
    classOf_eq_zero_of_exact (C := ⟨mulComplex R 1, mulComplex_hasFinLen hdim one_ne_zero⟩)
      (mulComplex_isExact_of_isUnit isUnit_one), sub_zero]

lemma classOf_matComplex_diagonal_mem_range [IsDomain R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) :
    ∀ (k : ℕ) (d : Fin k → R) (hd : (Matrix.diagonal d).det ≠ 0),
      classOf ⟨matComplex (Matrix.diagonal d), matComplex_hasFinLen_of_det_ne_zero hdim hd⟩ ∈
        PhiRange hdim := by
  intro k
  induction k with
  | zero =>
    intro d hd
    have hex : (matComplex (Matrix.diagonal d)).IsExact := by
      intro n
      have hr : (matComplex (Matrix.diagonal d)).rank (n + 1) = 0 := by simp [matComplex]
      have hr' : (matComplex (Matrix.diagonal d)).rank n = 0 := by simp [matComplex]
      have hsub : Subsingleton (Fin ((matComplex (Matrix.diagonal d)).rank (n + 1)) → R) := by
        rw [hr]; infer_instance
      have hsub' : Subsingleton (Fin ((matComplex (Matrix.diagonal d)).rank n) → R) := by
        rw [hr']; infer_instance
      ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    rw [classOf_eq_zero_of_exact hex]
    exact AddSubgroup.zero_mem _
  | succ k ih =>
    intro d hd
    rw [Matrix.det_diagonal] at hd
    have hd_all : ∀ i : Fin (k + 1), d i ≠ 0 := fun i =>
      (Finset.prod_ne_zero_iff.mp hd) i (Finset.mem_univ i)
    let d1 : Fin k → R := fun i => d i.castSucc
    let d2 : Fin 1 → R := fun _ => d (Fin.last k)
    have hblock : Matrix.diagonal d =
        (Matrix.fromBlocks (Matrix.diagonal d1) 0 0 (Matrix.diagonal d2)).reindex
          finSumFinEquiv finSumFinEquiv := by
      ext i j
      rcases hi : finSumFinEquiv.symm i with i1 | i2 <;>
      rcases hj : finSumFinEquiv.symm j with j1 | j2
      · have hi' : i = i1.castSucc := by
          have := Equiv.apply_symm_apply finSumFinEquiv i
          rw [hi] at this; exact this.symm
        have hj' : j = j1.castSucc := by
          have := Equiv.apply_symm_apply finSumFinEquiv j
          rw [hj] at this; exact this.symm
        subst hi'; subst hj'
        simp [d1, Matrix.reindex_apply, Matrix.diagonal]
      · have hi' : i = i1.castSucc := by
          have := Equiv.apply_symm_apply finSumFinEquiv i
          rw [hi] at this; exact this.symm
        have hj' : j = Fin.last k := by
          have := Equiv.apply_symm_apply finSumFinEquiv j
          rw [hj] at this
          have hj2 : j2 = 0 := Subsingleton.elim _ _
          subst hj2; exact this.symm
        subst hi'; subst hj'
        simp [Matrix.reindex_apply, Matrix.diagonal, Fin.castSucc_ne_last]
      · have hi' : i = Fin.last k := by
          have := Equiv.apply_symm_apply finSumFinEquiv i
          rw [hi] at this
          have hi2 : i2 = 0 := Subsingleton.elim _ _
          subst hi2; exact this.symm
        have hj' : j = j1.castSucc := by
          have := Equiv.apply_symm_apply finSumFinEquiv j
          rw [hj] at this; exact this.symm
        subst hi'; subst hj'
        simp [Matrix.reindex_apply, Matrix.diagonal, (Fin.castSucc_ne_last j1).symm]
      · have hi' : i = Fin.last k := by
          have := Equiv.apply_symm_apply finSumFinEquiv i
          rw [hi] at this
          have hi2 : i2 = 0 := Subsingleton.elim _ _
          subst hi2; exact this.symm
        have hj' : j = Fin.last k := by
          have := Equiv.apply_symm_apply finSumFinEquiv j
          rw [hj] at this
          have hj2 : j2 = 0 := Subsingleton.elim _ _
          subst hj2; exact this.symm
        subst hi'; subst hj'
        simp [d2, Matrix.reindex_apply, Matrix.diagonal]
    have hd1 : (Matrix.diagonal d1).det ≠ 0 := by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hd_all i.castSucc
    have hd2 : (Matrix.diagonal d2).det ≠ 0 := by
      rw [Matrix.det_diagonal]; simp [d2, hd_all (Fin.last k)]
    have hses := classOf_eq_add_of_ses
      (C' := ⟨matComplex (Matrix.diagonal d1), matComplex_hasFinLen_of_det_ne_zero hdim hd1⟩)
      (C := ⟨matComplex ((Matrix.fromBlocks (Matrix.diagonal d1) 0 0 (Matrix.diagonal d2)).reindex
        finSumFinEquiv finSumFinEquiv), by rw [← hblock]; exact matComplex_hasFinLen_of_det_ne_zero hdim (by rw [Matrix.det_diagonal]; exact hd)⟩)
      (C'' := ⟨matComplex (Matrix.diagonal d2), matComplex_hasFinLen_of_det_ne_zero hdim hd2⟩)
      (sesMatBlock (Matrix.diagonal d1) 0 (Matrix.diagonal d2))
    have hrew : classOf ⟨matComplex (Matrix.diagonal d),
        matComplex_hasFinLen_of_det_ne_zero hdim (by rw [Matrix.det_diagonal]; exact hd)⟩ =
      classOf ⟨matComplex ((Matrix.fromBlocks (Matrix.diagonal d1) 0 0 (Matrix.diagonal d2)).reindex
        finSumFinEquiv finSumFinEquiv), by rw [← hblock]; exact matComplex_hasFinLen_of_det_ne_zero hdim (by rw [Matrix.det_diagonal]; exact hd)⟩ := by
      congr 1; ext; exact congr_arg matComplex hblock
    rw [hrew, hses]
    apply AddSubgroup.add_mem
    · exact ih d1 hd1
    · have hiso : AreIso (matComplex (Matrix.diagonal d2)) (mulComplex R (d (Fin.last k))) := by
        apply areIso_symm
        have heq : Matrix.diagonal d2 = Matrix.of fun _ _ : Fin 1 => d (Fin.last k) := by
          ext i j; simp [d2, Subsingleton.elim i j]
        rw [heq]; exact mulComplex_areIso_matComplex (d (Fin.last k))
      rw [classOf_eq_of_iso (D := ⟨mulComplex R (d (Fin.last k)),
        mulComplex_hasFinLen hdim (hd_all (Fin.last k))⟩) hiso]
      exact classOf_mulComplex_mem_range hdim (hd_all (Fin.last k))

lemma classOf_matComplex_transvec_mem_range [IsDomain R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) {k : ℕ} (i j : Fin k) (hij : i ≠ j)
    {s : R} (hs : s ≠ 0) (r : R) :
    let T : Matrix (Fin k) (Fin k) R := s • 1 + r • Matrix.single i j 1
    ∀ hT : T.det ≠ 0,
      classOf ⟨matComplex T, matComplex_hasFinLen_of_det_ne_zero hdim hT⟩ ∈ PhiRange hdim := by
  intro T hT
  -- Conjugate T by a permutation sending j to Fin.last (k - 1) so T becomes block upper-triangular
  -- with diagonal blocks s • 1_{k-1} and s • 1_1!
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) R := σ.toPEquiv.toMatrix
  let Pinv : Matrix (Fin (m + 1)) (Fin (m + 1)) R := σ.symm.toPEquiv.toMatrix
  have hP : IsUnit P := by
    refine ⟨⟨P, Pinv, ?_, ?_⟩, rfl⟩
    · simp [P, Pinv, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
    · simp [P, Pinv, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
  have hPinv : IsUnit Pinv := by
    refine ⟨⟨Pinv, P, ?_, ?_⟩, rfl⟩
    · simp [P, Pinv, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
    · simp [P, Pinv, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
  -- P * T * Pinv has entry (a, b) = T (σ.symm a) (σ.symm b)
  let T' : Matrix (Fin (m + 1)) (Fin (m + 1)) R := P * T * Pinv
  have hT'_apply : ∀ a b : Fin (m + 1), T' a b = T (σ.symm a) (σ.symm b) := by
    intro a b
    have hsymm : σ.symm = σ := Equiv.symm_swap j (Fin.last m)
    simp only [T', P, Pinv, Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      hsymm, Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hinv : ∀ x, σ (σ x) = x := fun x => by
      have := σ.symm_apply_apply x
      rwa [hsymm] at this
    have hsum : (∑ x : Fin (m + 1), if σ x = b then T (σ a) x else 0) =
        ∑ x : Fin (m + 1), if x = σ b then T (σ a) x else 0 := by
      congr 1; ext x
      by_cases hx : σ x = b
      · have : x = σ b := by rw [← hx, hinv]
        simp [this, hinv]
      · have : x ≠ σ b := fun h => hx (by rw [h, hinv])
        simp [hx, this]
    rw [hsum]
    simp
  let Cblk : Matrix (Fin m) (Fin 1) R :=
    Matrix.of fun a _ => T' a.castSucc (Fin.last m)
  have hT'_eq : T' = (Matrix.fromBlocks (Matrix.diagonal fun _ : Fin m => s) Cblk 0
      (Matrix.diagonal fun _ : Fin 1 => s)).reindex finSumFinEquiv finSumFinEquiv := by
    ext a b
    rcases ha : finSumFinEquiv.symm a with a1 | a2 <;>
    rcases hb : finSumFinEquiv.symm b with b1 | b2
    · have ha' : a = a1.castSucc := by
        have := Equiv.apply_symm_apply finSumFinEquiv a; rw [ha] at this; exact this.symm
      have hb' : b = b1.castSucc := by
        have := Equiv.apply_symm_apply finSumFinEquiv b; rw [hb] at this; exact this.symm
      subst ha'; subst hb'
      rw [hT'_apply]
      have hne : σ.symm b1.castSucc ≠ j := by
        intro heq
        have := congr_arg σ heq
        rw [Equiv.apply_symm_apply] at this
        have : b1.castSucc = Fin.last m := by simpa [σ] using this
        exact Fin.castSucc_ne_last b1 this
      simp [T, Matrix.reindex_apply, Matrix.single, hne.symm, Matrix.one_apply, Matrix.diagonal]
    · have ha' : a = a1.castSucc := by
        have := Equiv.apply_symm_apply finSumFinEquiv a; rw [ha] at this; exact this.symm
      have hb' : b = Fin.last m := by
        have := Equiv.apply_symm_apply finSumFinEquiv b; rw [hb] at this
        have hb2 : b2 = 0 := Subsingleton.elim _ _; subst hb2; exact this.symm
      subst ha'; subst hb'
      simp [Cblk, Matrix.reindex_apply]
    · have ha' : a = Fin.last m := by
        have := Equiv.apply_symm_apply finSumFinEquiv a; rw [ha] at this
        have ha2 : a2 = 0 := Subsingleton.elim _ _; subst ha2; exact this.symm
      have hb' : b = b1.castSucc := by
        have := Equiv.apply_symm_apply finSumFinEquiv b; rw [hb] at this; exact this.symm
      subst ha'; subst hb'
      rw [hT'_apply]
      have hne1 : σ.symm (Fin.last m) ≠ σ.symm b1.castSucc := by
        intro heq; exact (Fin.castSucc_ne_last b1).symm (σ.symm.injective heq)
      have hne2 : σ.symm b1.castSucc ≠ j := by
        intro heq
        have := congr_arg σ heq
        rw [Equiv.apply_symm_apply] at this
        have : b1.castSucc = Fin.last m := by simpa [σ] using this
        exact Fin.castSucc_ne_last b1 this
      simp [T, Matrix.reindex_apply, Matrix.single, hne1, hne2.symm]
    · have ha' : a = Fin.last m := by
        have := Equiv.apply_symm_apply finSumFinEquiv a; rw [ha] at this
        have ha2 : a2 = 0 := Subsingleton.elim _ _; subst ha2; exact this.symm
      have hb' : b = Fin.last m := by
        have := Equiv.apply_symm_apply finSumFinEquiv b; rw [hb] at this
        have hb2 : b2 = 0 := Subsingleton.elim _ _; subst hb2; exact this.symm
      subst ha'; subst hb'
      rw [hT'_apply]
      have hσ : σ.symm (Fin.last m) = j := by simp [σ]
      rw [hσ]
      simp [T, Matrix.reindex_apply, Matrix.single, hij, Matrix.diagonal]
  have hdetT' : T'.det ≠ 0 := by
    rw [hT'_eq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_diagonal, Matrix.det_diagonal]
    simp [hs]
  have hiso := matComplex_areIso_of_mul_units T P Pinv hP hPinv
  have heq_cls := classOf_eq_of_iso
    (C := ⟨matComplex T, matComplex_hasFinLen_of_det_ne_zero hdim hT⟩)
    (D := ⟨matComplex T', matComplex_hasFinLen_of_det_ne_zero hdim hdetT'⟩) hiso
  rw [heq_cls]
  have hdet1 : (Matrix.diagonal fun _ : Fin m => s).det ≠ 0 := by rw [Matrix.det_diagonal]; simp [hs]
  have hdet2 : (Matrix.diagonal fun _ : Fin 1 => s).det ≠ 0 := by rw [Matrix.det_diagonal]; simp [hs]
  have hses := classOf_eq_add_of_ses
    (C' := ⟨matComplex (Matrix.diagonal fun _ : Fin m => s), matComplex_hasFinLen_of_det_ne_zero hdim hdet1⟩)
    (C := ⟨matComplex ((Matrix.fromBlocks (Matrix.diagonal fun _ : Fin m => s) Cblk 0
      (Matrix.diagonal fun _ : Fin 1 => s)).reindex finSumFinEquiv finSumFinEquiv),
      by rw [← hT'_eq]; exact matComplex_hasFinLen_of_det_ne_zero hdim hdetT'⟩)
    (C'' := ⟨matComplex (Matrix.diagonal fun _ : Fin 1 => s), matComplex_hasFinLen_of_det_ne_zero hdim hdet2⟩)
    (sesMatBlock (Matrix.diagonal fun _ : Fin m => s) Cblk (Matrix.diagonal fun _ : Fin 1 => s))
  have hrew : classOf ⟨matComplex T', matComplex_hasFinLen_of_det_ne_zero hdim hdetT'⟩ =
      classOf ⟨matComplex ((Matrix.fromBlocks (Matrix.diagonal fun _ : Fin m => s) Cblk 0
        (Matrix.diagonal fun _ : Fin 1 => s)).reindex finSumFinEquiv finSumFinEquiv),
        by rw [← hT'_eq]; exact matComplex_hasFinLen_of_det_ne_zero hdim hdetT'⟩ := by
    congr 1; ext; exact congr_arg matComplex hT'_eq
  rw [hrew, hses]
  exact AddSubgroup.add_mem _
    (classOf_matComplex_diagonal_mem_range hdim m (fun _ => s) hdet1)
    (classOf_matComplex_diagonal_mem_range hdim 1 (fun _ => s) hdet2)

lemma classOf_matComplex_mem_range [IsDomain R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) {k : ℕ}
    {A : Matrix (Fin k) (Fin k) R} (hA : A.det ≠ 0) :
    classOf ⟨matComplex A, matComplex_hasFinLen_of_det_ne_zero hdim hA⟩ ∈ PhiRange hdim := by
  let ι := algebraMap R (FractionRing R)
  have hι : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  obtain ⟨L, L', D, hfac⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (A.map ι)
  -- Helper: clear denominators for any list of transvections over FractionRing R
  have hclear_list : ∀ (ts : List (Matrix.TransvectionStruct (Fin k) (FractionRing R))),
      ∃ (s : R) (M : Matrix (Fin k) (Fin k) R) (_ : s ≠ 0) (hM : M.det ≠ 0),
        M.map ι = ι s • (ts.map Matrix.TransvectionStruct.toMatrix).prod ∧
        classOf ⟨matComplex M, matComplex_hasFinLen_of_det_ne_zero hdim hM⟩ ∈ PhiRange hdim := by
    intro ts
    induction ts with
    | nil =>
      refine ⟨1, 1, one_ne_zero, by simp, by simp [Matrix.map_one], ?_⟩
      rw [classOf_eq_zero_of_exact (matComplex_isExact_of_isUnit isUnit_one)]
      exact AddSubgroup.zero_mem _
    | cons t ts ih =>
      obtain ⟨s', M', hs', hM', hmap', hmem'⟩ := ih
      obtain ⟨⟨r, b⟩, hrb⟩ := IsLocalization.surj (nonZeroDivisors R) t.c
      have hb : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
      let T : Matrix (Fin k) (Fin k) R := b.1 • 1 + r • Matrix.single t.i t.j 1
      have hTmap : T.map ι = ι b.1 • t.toMatrix := by
        ext x y
        simp only [T, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, Matrix.single, Matrix.TransvectionStruct.toMatrix,
          Matrix.transvection, Matrix.of_apply, map_add, map_mul]
        by_cases hxy : x = y <;> by_cases hx : t.i = x ∧ t.j = y
        · rcases hx with ⟨rfl, rfl⟩; exact absurd hxy t.hij
        · subst hxy
          have hne : ¬(t.i = x ∧ t.j = x) := fun ⟨h1, h2⟩ => t.hij (h1.trans h2.symm)
          simp [hne]
        · rcases hx with ⟨rfl, rfl⟩
          simp only [hxy, ↓reduceIte, mul_zero, zero_add, and_self, mul_one, map_one, map_zero]
          change ι r = ι b.1 * t.c
          rw [mul_comm]
          exact hrb.symm
        · simp [hxy, hx]
      have hTdet : T.det ≠ 0 := by
        intro h0
        have h1 : (T.map ι).det = 0 := by
          change (RingHom.mapMatrix ι T).det = 0
          rw [← RingHom.map_det, h0, map_zero]
        rw [hTmap, Matrix.det_smul, Matrix.TransvectionStruct.det, mul_one] at h1
        have h2 : ι b.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr hb
        exact pow_ne_zero _ h2 h1
      have hTmem := classOf_matComplex_transvec_mem_range hdim t.i t.j t.hij hb r hTdet
      refine ⟨b.1 * s', T * M', mul_ne_zero hb hs',
        by rw [Matrix.det_mul]; exact mul_ne_zero hTdet hM', ?_, ?_⟩
      · rw [Matrix.map_mul, hTmap, hmap', map_mul, List.map_cons, List.prod_cons,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      · rw [classOf_matComplex_mul hdim hTdet hM']
        exact AddSubgroup.add_mem _ hTmem hmem'
  obtain ⟨s1, M1, hs1, hM1, hmap1, hmem1⟩ := hclear_list L
  obtain ⟨s2, M2, hs2, hM2, hmap2, hmem2⟩ := hclear_list L'
  -- Clear denominators for diagonal D
  have hD_ne : ∀ i : Fin k, D i ≠ 0 := by
    have hdetA : (A.map ι).det ≠ 0 := by
      change (RingHom.mapMatrix ι A).det ≠ 0
      rw [← RingHom.map_det]; exact (map_ne_zero_iff ι hι).mpr hA
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdetA
    have hDprod : (∏ i : Fin k, D i) ≠ 0 := fun h0 => by simp [h0] at hdetA
    exact fun i => Finset.prod_ne_zero_iff.mp hDprod i (Finset.mem_univ i)
  have hclearD : ∃ (sD : R) (dR : Fin k → R),
      sD ≠ 0 ∧ (Matrix.diagonal dR).det ≠ 0 ∧
      (Matrix.diagonal dR).map ι = ι sD • Matrix.diagonal D := by
    classical
    have h1 : ∀ i : Fin k, ∃ p : R × nonZeroDivisors R, ι p.2.1 * D i = ι p.1 := by
      intro i
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (D i)
      exact ⟨⟨a, b⟩, by rw [mul_comm]; exact hab⟩
    choose p hp using h1
    let sD : R := ∏ i : Fin k, (p i).2.1
    have hsD : sD ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (p i).2.2
    let dR : Fin k → R := fun i => (∏ j ∈ Finset.univ.erase i, (p j).2.1) * (p i).1
    have hmapD : (Matrix.diagonal dR).map ι = ι sD • Matrix.diagonal D := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
        have hprod : sD = (∏ j ∈ Finset.univ.erase x, (p j).2.1) * (p x).2.1 := by
          simpa [sD, mul_comm] using
            (Finset.mul_prod_erase Finset.univ (fun j => (p j).2.1) (Finset.mem_univ x)).symm
        rw [hprod, map_mul, map_mul, mul_assoc, hp x]
      · simp [Matrix.diagonal_apply_ne, hxy]
    have hdetD : (Matrix.diagonal dR).det ≠ 0 := by
      intro h0
      have h1 : ((Matrix.diagonal dR).map ι).det = 0 := by
        change (RingHom.mapMatrix ι (Matrix.diagonal dR)).det = 0
        rw [← RingHom.map_det, h0, map_zero]
      rw [hmapD, Matrix.det_smul, Matrix.det_diagonal] at h1
      have hsDF : ι sD ≠ 0 := (map_ne_zero_iff ι hι).mpr hsD
      have hDp : (∏ i : Fin k, D i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hD_ne i
      exact mul_ne_zero (pow_ne_zero _ hsDF) hDp h1
    exact ⟨sD, dR, hsD, hdetD, hmapD⟩
  obtain ⟨sD, dR, hsD, hdRdet, hmapD⟩ := hclearD
  let S : R := s1 * sD * s2
  have hS : S ≠ 0 := mul_ne_zero (mul_ne_zero hs1 hsD) hs2
  have hEq : Matrix.diagonal (fun _ : Fin k => S) * A = M1 * Matrix.diagonal dR * M2 := by
    ext x y
    apply hι
    have hmat : (Matrix.diagonal (fun _ : Fin k => S) * A).map ι =
        (M1 * Matrix.diagonal dR * M2).map ι := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hmap1, hmapD, hmap2]
      have hdiagS : (Matrix.diagonal (fun _ : Fin k => S)).map ι = ι S • (1 : Matrix (Fin k) (Fin k) (FractionRing R)) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [hdiagS, Matrix.smul_mul, Matrix.one_mul, hfac]
      simp only [S, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      ring
    exact congr_fun (congr_fun hmat x) y
  have hSdet : (Matrix.diagonal (fun _ : Fin k => S)).det ≠ 0 := by
    rw [Matrix.det_diagonal]; simp [hS]
  have hSmem := classOf_matComplex_diagonal_mem_range hdim k (fun _ => S) hSdet
  have hDmem := classOf_matComplex_diagonal_mem_range hdim k dR hdRdet
  have hLHS := classOf_matComplex_mul hdim hSdet hA
  have hRHS1 := classOf_matComplex_mul hdim (by rw [Matrix.det_mul]; exact mul_ne_zero hM1 hdRdet) hM2
  have hRHS2 := classOf_matComplex_mul hdim hM1 hdRdet
  have hEqCls : classOf ⟨matComplex (Matrix.diagonal (fun _ : Fin k => S) * A),
      matComplex_hasFinLen_of_det_ne_zero hdim (by rw [Matrix.det_mul]; exact mul_ne_zero hSdet hA)⟩ =
    classOf ⟨matComplex (M1 * Matrix.diagonal dR * M2),
      matComplex_hasFinLen_of_det_ne_zero hdim (by rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hM1 hdRdet) hM2)⟩ := by
    congr 1; ext; exact congr_arg matComplex hEq
  rw [hLHS, hRHS1, hRHS2] at hEqCls
  have hAeq : classOf ⟨matComplex A, matComplex_hasFinLen_of_det_ne_zero hdim hA⟩ =
      classOf ⟨matComplex M1, matComplex_hasFinLen_of_det_ne_zero hdim hM1⟩ +
      classOf ⟨matComplex (Matrix.diagonal dR), matComplex_hasFinLen_of_det_ne_zero hdim hdRdet⟩ +
      classOf ⟨matComplex M2, matComplex_hasFinLen_of_det_ne_zero hdim hM2⟩ -
      classOf ⟨matComplex (Matrix.diagonal (fun _ : Fin k => S)), matComplex_hasFinLen_of_det_ne_zero hdim hSdet⟩ := by
    rw [← hEqCls]; abel
  rw [hAeq]
  exact AddSubgroup.sub_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ hmem1 hDmem) hmem2) hSmem

end Section3

section Section4

variable {R : Type} [CommRing R]

def directSum (C D : BoundedFreeComplex R) : BoundedFreeComplex R where
  rank n := C.rank n + D.rank n
  bounded := by
    rcases C.bounded with ⟨a1, b1, h1⟩
    rcases D.bounded with ⟨a2, b2, h2⟩
    refine ⟨min a1 a2, max b1 b2, fun n hn => ?_⟩
    have hc : C.rank n = 0 := h1 n (by omega)
    have hd : D.rank n = 0 := h2 n (by omega)
    omega
  d n :=
    { toFun := fun v =>
        let p := splitVec R (C.rank (n + 1)) (D.rank (n + 1)) v
        (splitVec R (C.rank n) (D.rank n)).symm (C.d n p.1, D.d n p.2)
      map_add' := fun v w => by
        apply (splitVec R (C.rank n) (D.rank n)).injective
        simp only [map_add, LinearEquiv.apply_symm_apply]
        ext j
        · simp only [Prod.fst_add, Pi.add_apply, map_add]
        · simp only [Prod.snd_add, Pi.add_apply, map_add]
      map_smul' := fun c v => by
        apply (splitVec R (C.rank n) (D.rank n)).injective
        simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply]
        ext j
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, map_smul]
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_smul] }
  d_comp n := by
    apply LinearMap.ext; intro v
    apply (splitVec R (C.rank n) (D.rank n)).injective
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      LinearEquiv.apply_symm_apply, map_zero]
    have hc := LinearMap.congr_fun (C.d_comp n)
      (splitVec R (C.rank (n + 1 + 1)) (D.rank (n + 1 + 1)) v).1
    have hd := LinearMap.congr_fun (D.d_comp n)
      (splitVec R (C.rank (n + 1 + 1)) (D.rank (n + 1 + 1)) v).2
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hc hd
    rw [hc, hd]; rfl

def sesDirectSum (C D : BoundedFreeComplex R) : ShortExactSeq C (directSum C D) D where
  i :=
    { f := fun n =>
        { toFun := fun x => (splitVec R (C.rank n) (D.rank n)).symm (x, 0)
          map_add' := fun x y => by
            let x' : Fin (C.rank n) → R := x
            let y' : Fin (C.rank n) → R := y
            change (splitVec R (C.rank n) (D.rank n)).symm (x' + y', 0) =
              (splitVec R (C.rank n) (D.rank n)).symm (x', 0) +
              (splitVec R (C.rank n) (D.rank n)).symm (y', 0)
            rw [← map_add]; congr 1; ext j <;> simp
          map_smul' := fun c x => by
            let x' : Fin (C.rank n) → R := x
            change (splitVec R (C.rank n) (D.rank n)).symm (c • x', 0) =
              c • (splitVec R (C.rank n) (D.rank n)).symm (x', 0)
            rw [← map_smul]; congr 1; ext j <;> simp }
      comm := fun n => by
        apply LinearMap.ext; intro v
        apply (splitVec R (C.rank n) (D.rank n)).injective
        change splitVec R (C.rank n) (D.rank n)
          ((splitVec R (C.rank n) (D.rank n)).symm
            (C.d n (splitVec R (C.rank (n + 1)) (D.rank (n + 1))
              ((splitVec R (C.rank (n + 1)) (D.rank (n + 1))).symm (v, 0))).1,
             D.d n (splitVec R (C.rank (n + 1)) (D.rank (n + 1))
              ((splitVec R (C.rank (n + 1)) (D.rank (n + 1))).symm (v, 0))).2)) =
          splitVec R (C.rank n) (D.rank n) ((splitVec R (C.rank n) (D.rank n)).symm (C.d n v, 0))
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, map_zero] }
  p :=
    { f := fun n =>
        { toFun := fun w => (splitVec R (C.rank n) (D.rank n) w).2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := fun n => by
        apply LinearMap.ext; intro w
        change D.d n (splitVec R (C.rank (n + 1)) (D.rank (n + 1)) w).2 =
          (splitVec R (C.rank n) (D.rank n) ((directSum C D).d n w)).2
        have h1 : splitVec R (C.rank n) (D.rank n) ((directSum C D).d n w) =
            (C.d n (splitVec R (C.rank (n + 1)) (D.rank (n + 1)) w).1,
             D.d n (splitVec R (C.rank (n + 1)) (D.rank (n + 1)) w).2) :=
          (splitVec R (C.rank n) (D.rank n)).apply_symm_apply _
        rw [h1] }
  inj n := by
    intro x y hxy
    have h2 := congr_arg (splitVec R (C.rank n) (D.rank n)) hxy
    change (splitVec R (C.rank n) (D.rank n) ((splitVec R (C.rank n) (D.rank n)).symm (x, 0))) =
      (splitVec R (C.rank n) (D.rank n) ((splitVec R (C.rank n) (D.rank n)).symm (y, 0))) at h2
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
    exact congr_arg Prod.fst h2
  surj n := fun y =>
    ⟨(splitVec R (C.rank n) (D.rank n)).symm (0, y), by
      change (splitVec R (C.rank n) (D.rank n)
        ((splitVec R (C.rank n) (D.rank n)).symm (0, y))).2 = y
      rw [LinearEquiv.apply_symm_apply]⟩
  exact n := by
    ext w
    change (∃ x, (splitVec R (C.rank n) (D.rank n)).symm (x, 0) = w) ↔
      (splitVec R (C.rank n) (D.rank n) w).2 = 0
    constructor
    · rintro ⟨x, rfl⟩; rw [LinearEquiv.apply_symm_apply]
    · intro hw
      refine ⟨(splitVec R (C.rank n) (D.rank n) w).1, ?_⟩
      apply (splitVec R (C.rank n) (D.rank n)).injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      · rfl
      · simp [hw]

lemma isExactOverF_directSum [IsDomain R] {C D : BoundedFreeComplex R}
    (hC : IsExactOverF C) (hD : IsExactOverF D) : IsExactOverF (directSum C D) := by
  let F := FractionRing R
  intro n
  have hdF : ∀ (m : ℤ) (v : Fin (C.rank (m + 1) + D.rank (m + 1)) → F),
      dF (directSum C D) m v =
        (splitVec F (C.rank m) (D.rank m)).symm
          (dF C m (splitVec F (C.rank (m + 1)) (D.rank (m + 1)) v).1,
           dF D m (splitVec F (C.rank (m + 1)) (D.rank (m + 1)) v).2) := by
    intro m v
    let rhs : (Fin (C.rank (m + 1) + D.rank (m + 1)) → F) →ₗ[F] (Fin (C.rank m + D.rank m) → F) :=
      { toFun := fun w => (splitVec F (C.rank m) (D.rank m)).symm
          (dF C m (splitVec F (C.rank (m + 1)) (D.rank (m + 1)) w).1,
           dF D m (splitVec F (C.rank (m + 1)) (D.rank (m + 1)) w).2)
        map_add' := fun w1 w2 => by
          apply (splitVec F (C.rank m) (D.rank m)).injective
          simp only [map_add, LinearEquiv.apply_symm_apply]; ext j <;> simp
        map_smul' := fun c w => by
          apply (splitVec F (C.rank m) (D.rank m)).injective
          simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply]; ext j <;> simp }
    have hlin : dF (directSum C D) m = rhs := by
      apply (Pi.basisFun (FractionRing R) (Fin ((directSum C D).rank (m + 1)))).ext
      intro k
      have h1 : (Pi.basisFun (FractionRing R) (Fin ((directSum C D).rank (m + 1)))) k =
          fun t => algebraMap R (FractionRing R) ((Pi.single k (1 : R) : Fin ((directSum C D).rank (m + 1)) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [h1, dF_comp_algebraMap]
      apply (splitVec F (C.rank m) (D.rank m)).injective
      change splitVec F (C.rank m) (D.rank m)
        (fun j => algebraMap R F ((directSum C D).d m (Pi.single k (1 : R)) j)) =
        (splitVec F (C.rank m) (D.rank m)) ((splitVec F (C.rank m) (D.rank m)).symm _)
      rw [LinearEquiv.apply_symm_apply]
      have hsp1 : (splitVec (FractionRing R) (C.rank (m + 1)) (D.rank (m + 1))
          (fun t => algebraMap R (FractionRing R) ((Pi.single k (1 : R) : Fin ((directSum C D).rank (m + 1)) → R) t))).1 =
          fun j => algebraMap R (FractionRing R) ((splitVec R (C.rank (m + 1)) (D.rank (m + 1)) (Pi.single k (1 : R))).1 j) := rfl
      have hsp2 : (splitVec (FractionRing R) (C.rank (m + 1)) (D.rank (m + 1))
          (fun t => algebraMap R (FractionRing R) ((Pi.single k (1 : R) : Fin ((directSum C D).rank (m + 1)) → R) t))).2 =
          fun j => algebraMap R (FractionRing R) ((splitVec R (C.rank (m + 1)) (D.rank (m + 1)) (Pi.single k (1 : R))).2 j) := rfl
      have hds : splitVec R (C.rank m) (D.rank m) ((directSum C D).d m (Pi.single k (1 : R))) =
          (C.d m (splitVec R (C.rank (m + 1)) (D.rank (m + 1)) (Pi.single k (1 : R))).1,
           D.d m (splitVec R (C.rank (m + 1)) (D.rank (m + 1)) (Pi.single k (1 : R))).2) :=
        (splitVec R (C.rank m) (D.rank m)).apply_symm_apply _
      rw [Prod.ext_iff]
      constructor
      · change (splitVec (FractionRing R) (C.rank m) (D.rank m)
            (fun j => algebraMap R (FractionRing R) ((directSum C D).d m (Pi.single k (1 : R)) j))).1 =
            dF C m (splitVec (FractionRing R) (C.rank (m + 1)) (D.rank (m + 1))
              (fun t => algebraMap R (FractionRing R) ((Pi.single k (1 : R) : Fin ((directSum C D).rank (m + 1)) → R) t))).1
        rw [hsp1, dF_comp_algebraMap]
        ext j
        have hj := congr_fun (congr_arg Prod.fst hds) j
        exact congr_arg (algebraMap R (FractionRing R)) hj
      · change (splitVec (FractionRing R) (C.rank m) (D.rank m)
            (fun j => algebraMap R (FractionRing R) ((directSum C D).d m (Pi.single k (1 : R)) j))).2 =
            dF D m (splitVec (FractionRing R) (C.rank (m + 1)) (D.rank (m + 1))
              (fun t => algebraMap R (FractionRing R) ((Pi.single k (1 : R) : Fin ((directSum C D).rank (m + 1)) → R) t))).2
        rw [hsp2, dF_comp_algebraMap]
        ext j
        have hj := congr_fun (congr_arg Prod.snd hds) j
        exact congr_arg (algebraMap R (FractionRing R)) hj
    exact LinearMap.congr_fun hlin v
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun (dF_comp (directSum C D) n) u
  · intro hv
    let v' : Fin (C.rank (n + 1) + D.rank (n + 1)) → F := v
    have hv0 : (splitVec F (C.rank n) (D.rank n)).symm
        (dF C n (splitVec F (C.rank (n + 1)) (D.rank (n + 1)) v').1,
         dF D n (splitVec F (C.rank (n + 1)) (D.rank (n + 1)) v').2) = 0 :=
      (hdF n v').symm.trans hv
    have hpair := congr_arg (splitVec F (C.rank n) (D.rank n)) hv0
    rw [LinearEquiv.apply_symm_apply, map_zero] at hpair
    have hv1 : (splitVec F (C.rank (n + 1)) (D.rank (n + 1)) v').1 ∈ LinearMap.ker (dF C n) :=
      congr_arg Prod.fst hpair
    have hv2 : (splitVec F (C.rank (n + 1)) (D.rank (n + 1)) v').2 ∈ LinearMap.ker (dF D n) :=
      congr_arg Prod.snd hpair
    rw [← hC n] at hv1
    rw [← hD n] at hv2
    obtain ⟨u1, hu1⟩ := hv1
    obtain ⟨u2, hu2⟩ := hv2
    refine ⟨(splitVec F (C.rank (n + 1 + 1)) (D.rank (n + 1 + 1))).symm (u1, u2), ?_⟩
    change dF (directSum C D) (n + 1) ((splitVec F (C.rank (n + 1 + 1)) (D.rank (n + 1 + 1))).symm (u1, u2)) = v'
    rw [hdF (n + 1), LinearEquiv.apply_symm_apply, hu1, hu2]
    exact (splitVec F (C.rank (n + 1)) (D.rank (n + 1))).symm_apply_apply v'

lemma isExactOverF_unshift [IsDomain R] {C : BoundedFreeComplex R} (hC : IsExactOverF C) :
    IsExactOverF (unshift C) := by
  let F := FractionRing R
  intro n
  have hd : ∀ m, dF (unshift C) m = -(dF C (m + 1)) := by
    intro m
    apply (Pi.basisFun (FractionRing R) (Fin ((unshift C).rank (m + 1)))).ext
    intro k
    have h1 : (Pi.basisFun (FractionRing R) (Fin ((unshift C).rank (m + 1)))) k =
        fun t => algebraMap R (FractionRing R) ((Pi.single k (1 : R) : Fin ((unshift C).rank (m + 1)) → R) t) := by
      ext t; simp [Pi.basisFun_apply, Pi.single_apply]
    rw [h1, dF_comp_algebraMap]
    change (fun j => algebraMap R (FractionRing R) ((unshift C).d m (Pi.single k (1 : R)) j)) =
      -(dF C (m + 1) (fun t => algebraMap R (FractionRing R) ((Pi.single k (1 : R) : Fin (C.rank (m + 1 + 1)) → R) t)))
    rw [dF_comp_algebraMap]
    ext i
    let i' : Fin (C.rank (m + 1)) := i
    exact map_neg (algebraMap R (FractionRing R)) (C.d (m + 1) (Pi.single k (1 : R)) i')
  rw [hd (n + 1), hd n]
  ext v
  let v' : Fin (C.rank (n + 1 + 1)) → FractionRing R := v
  change v' ∈ LinearMap.range (-(dF C (n + 1 + 1))) ↔ v' ∈ LinearMap.ker (-(dF C (n + 1)))
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
  constructor
  · rintro ⟨u, hu⟩
    have : v' ∈ LinearMap.range (dF C (n + 1 + 1)) := ⟨-u, by simpa [map_neg] using hu⟩
    rwa [hC (n + 1)] at this
  · intro hv
    have : v' ∈ LinearMap.range (dF C (n + 1 + 1)) := by rwa [hC (n + 1)]
    rcases this with ⟨u, hu⟩
    exact ⟨-u, by simp [map_neg, hu]⟩

lemma isExactOverF_shift [IsDomain R] {C : BoundedFreeComplex R} (hC : IsExactOverF C) :
    IsExactOverF (shift C) := by
  let F := FractionRing R
  intro n
  have hd : ∀ (m : ℤ) (v : Fin (C.rank (m + 1 - 1)) → F),
      dF (shift C) m v =
        -(dF C (m - 1) (fun i => v (finCongr (congrArg C.rank (by omega : m - 1 + 1 = m + 1 - 1)) i))) := by
    intro m v
    let rhs : (Fin (C.rank (m + 1 - 1)) → F) →ₗ[F] (Fin (C.rank (m - 1)) → F) :=
      (-(dF C (m - 1))).comp
        (LinearEquiv.funCongrLeft F F (finCongr (congrArg C.rank (by omega : m - 1 + 1 = m + 1 - 1)))).toLinearMap
    have hlin : dF (shift C) m = rhs := by
      apply (Pi.basisFun (FractionRing R) (Fin ((shift C).rank (m + 1)))).ext
      intro k
      have h1 : (Pi.basisFun (FractionRing R) (Fin ((shift C).rank (m + 1)))) k =
          fun t => algebraMap R (FractionRing R) ((Pi.single k (1 : R) : Fin ((shift C).rank (m + 1)) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [h1, dF_comp_algebraMap]
      change (fun j => algebraMap R (FractionRing R) ((shift C).d m (Pi.single k (1 : R)) j)) =
        -(dF C (m - 1) (fun i => algebraMap R (FractionRing R) ((Pi.single k (1 : R) : Fin (C.rank (m + 1 - 1)) → R)
          (finCongr (congrArg C.rank (by omega : m - 1 + 1 = m + 1 - 1)) i))))
      rw [dF_comp_algebraMap]
      ext j
      change algebraMap R (FractionRing R) (-(C.d (m - 1)
          (fun i => (Pi.single k (1 : R) : Fin ((shift C).rank (m + 1)) → R)
            (Fin.cast (congrArg C.rank (by omega : m - 1 + 1 = m + 1 - 1)) i)) j)) =
        -(algebraMap R (FractionRing R) (C.d (m - 1)
          (fun i => (Pi.single k (1 : R) : Fin (C.rank (m + 1 - 1)) → R)
            (finCongr (congrArg C.rank (by omega : m - 1 + 1 = m + 1 - 1)) i)) j))
      rw [map_neg]; rfl
    exact LinearMap.congr_fun hlin v
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun (dF_comp (shift C) n) u
  · intro hv
    let v' : Fin (C.rank (n + 1 - 1)) → F := v
    have hv0 : -(dF C (n - 1) (fun i => v' (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n + 1 - 1)) i))) = 0 :=
      (hd n v').symm.trans hv
    rw [neg_eq_zero] at hv0
    have hv' : (fun i => v' (finCongr (congrArg C.rank (by omega : n - 1 + 1 = n + 1 - 1)) i)) ∈
        LinearMap.range (dF C (n - 1 + 1)) := by
      rw [hC (n - 1)]; exact hv0
    obtain ⟨u, hu⟩ := hv'
    refine ⟨fun k => -(u (finCongr (congrArg C.rank (by omega : n + 1 + 1 - 1 = n - 1 + 1 + 1)) k)), ?_⟩
    change dF (shift C) (n + 1)
      (fun k : Fin (C.rank (n + 1 + 1 - 1)) =>
        -(u (finCongr (congrArg C.rank (by omega : n + 1 + 1 - 1 = n - 1 + 1 + 1)) k))) = v'
    rw [hd (n + 1)]
    ext j
    have h1 : ∀ (a b : ℤ) (hab : a = b) (w : Fin (C.rank (b + 1)) → F) (idx : Fin (C.rank a)),
        dF C a (fun i => w (finCongr (congrArg C.rank (by omega)) i)) idx =
        dF C b w (finCongr (congrArg C.rank hab) idx) := by
      rintro a _ rfl w idx; rfl
    have hneg : (fun i => -(u (finCongr (congrArg C.rank (by omega : n + 1 + 1 - 1 = n - 1 + 1 + 1))
        (finCongr (congrArg C.rank (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1)) i)))) =
        -(fun i => u (finCongr (congrArg C.rank (by omega : n + 1 - 1 + 1 = n - 1 + 1 + 1)) i)) := by
      ext i; rfl
    rw [hneg, map_neg, neg_neg]
    have h2 := h1 (n + 1 - 1) (n - 1 + 1) (by omega) u j
    rw [h2, hu]
    rfl

lemma hasFinLen_unshift [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) {C : BoundedFreeComplex R} (hC : C.HasFinLen) :
    (unshift C).HasFinLen :=
  hasFinLen_of_isExactOverF hdim (isExactOverF_unshift (isExactOverF_of_hasFinLen hdim hC))

lemma hasFinLen_shift [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) {C : BoundedFreeComplex R} (hC : C.HasFinLen) :
    (shift C).HasFinLen :=
  hasFinLen_of_isExactOverF hdim (isExactOverF_shift (isExactOverF_of_hasFinLen hdim hC))

lemma classOf_shift [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) (C : FinLenComplex R) :
    classOf ⟨shift C.1, hasFinLen_shift hdim C.2⟩ = -classOf C := by
  have hu : (unshift (shift C.1)).HasFinLen := hasFinLen_unshift hdim (hasFinLen_shift hdim C.2)
  have h1 := classOf_unshift ⟨shift C.1, hasFinLen_shift hdim C.2⟩ hu
  -- shift (unshift C) ≅ C, and unshift (shift C) ≅ C
  have hiso : AreIso (unshift (shift C.1)) C.1 := by
    refine ⟨⟨fun n =>
      { toFun := fun v i => v (finCongr (congrArg C.1.rank (by omega : n = n + 1 - 1)) i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }, fun n => ?_⟩, fun n => ?_⟩
    · apply LinearMap.ext; intro v; ext j
      change C.1.d n (fun i => v (finCongr (congrArg C.1.rank (by omega : n + 1 = n + 1 + 1 - 1)) i)) j =
        -(-(C.1.d (n + 1 - 1) (fun i => v (finCongr (congrArg C.1.rank (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1)) i))
          (finCongr (congrArg C.1.rank (by omega : n = n + 1 - 1)) j)))
      rw [neg_neg]
      exact d_cast_eq C.1 (by omega : n = n + 1 - 1)
        (fun i => v (finCongr (congrArg C.1.rank (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1)) i)) j
    · constructor
      · intro x y hxy; ext i
        have := congr_fun hxy (finCongr (congrArg C.1.rank (by omega : n + 1 - 1 = n)) i)
        have hc : finCongr (congrArg C.1.rank (by omega : n = n + 1 - 1))
            (finCongr (congrArg C.1.rank (by omega : n + 1 - 1 = n)) i) = i := by
          apply Fin.ext; rfl
        exact hc ▸ this
      · intro y
        refine ⟨fun i => y (finCongr (congrArg C.1.rank (by omega : n + 1 - 1 = n)) i), ?_⟩
        ext i; simp [finCongr]
  have h2 := classOf_eq_of_iso (C := ⟨unshift (shift C.1), hu⟩) (D := C) hiso
  rw [h2] at h1
  rw [h1, neg_neg]

lemma isExactOverF_of_iso [IsDomain R] {C D : BoundedFreeComplex R}
    (h : AreIso C D) (hC : IsExactOverF C) : IsExactOverF D := by
  let F := FractionRing R
  rcases h with ⟨φ, hφ⟩
  let e : ∀ n, (Fin (C.rank n) → R) ≃ₗ[R] (Fin (D.rank n) → R) :=
    fun n => LinearEquiv.ofBijective (φ.f n) (hφ n)
  let φF : ∀ n, (Fin (C.rank n) → F) →ₗ[F] (Fin (D.rank n) → F) :=
    fun n => Matrix.toLin' ((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F))
  let ψF : ∀ n, (Fin (D.rank n) → F) →ₗ[F] (Fin (C.rank n) → F) :=
    fun n => Matrix.toLin' ((LinearMap.toMatrix' (e n).symm.toLinearMap).map (algebraMap R F))
  have hcomp1 : ∀ n, (φF n).comp (ψF n) = LinearMap.id := by
    intro n
    have hmat : ((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)) *
        ((LinearMap.toMatrix' (e n).symm.toLinearMap).map (algebraMap R F)) = 1 := by
      rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
      have : (e n).toLinearMap.comp (e n).symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro v; exact (e n).apply_symm_apply v
      rw [this, LinearMap.toMatrix'_id]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    apply LinearMap.ext; intro v
    change (((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)).mulVec
      (((LinearMap.toMatrix' (e n).symm.toLinearMap).map (algebraMap R F)).mulVec v)) = v
    rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec]
  have hcomp2 : ∀ n, (ψF n).comp (φF n) = LinearMap.id := by
    intro n
    have hmat : ((LinearMap.toMatrix' (e n).symm.toLinearMap).map (algebraMap R F)) *
        ((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)) = 1 := by
      rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
      have : (e n).symm.toLinearMap.comp (e n).toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro v; exact (e n).symm_apply_apply v
      rw [this, LinearMap.toMatrix'_id]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    apply LinearMap.ext; intro v
    change (((LinearMap.toMatrix' (e n).symm.toLinearMap).map (algebraMap R F)).mulVec
      (((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)).mulVec v)) = v
    rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec]
  have hcomm : ∀ n, (dF D n).comp (φF (n + 1)) = (φF n).comp (dF C n) := by
    intro n
    have hmat : ((LinearMap.toMatrix' (D.d n)).map (algebraMap R F)) *
        ((LinearMap.toMatrix' (e (n + 1)).toLinearMap).map (algebraMap R F)) =
        ((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)) *
        ((LinearMap.toMatrix' (C.d n)).map (algebraMap R F)) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
      congr 2
      exact φ.comm n
    apply LinearMap.ext; intro v
    change (((LinearMap.toMatrix' (D.d n)).map (algebraMap R F)).mulVec
      (((LinearMap.toMatrix' (e (n + 1)).toLinearMap).map (algebraMap R F)).mulVec v)) =
      (((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)).mulVec
      (((LinearMap.toMatrix' (C.d n)).map (algebraMap R F)).mulVec v))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]
  intro n
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun (dF_comp D n) u
  · intro hv
    have hw_ker : ψF (n + 1) v ∈ LinearMap.ker (dF C n) := by
      rw [LinearMap.mem_ker]
      have h1 := LinearMap.congr_fun (hcomm n) (ψF (n + 1) v)
      simp only [LinearMap.comp_apply] at h1
      have h2 : φF (n + 1) (ψF (n + 1) v) = v := LinearMap.congr_fun (hcomp1 (n + 1)) v
      rw [h2, hv] at h1
      have h3 := congr_arg (ψF n) h1.symm
      rw [map_zero] at h3
      have h4 : ψF n (φF n (dF C n (ψF (n + 1) v))) = dF C n (ψF (n + 1) v) :=
        LinearMap.congr_fun (hcomp2 n) _
      rwa [h4] at h3
    rw [← hC n] at hw_ker
    obtain ⟨u, hu⟩ := hw_ker
    refine ⟨φF (n + 1 + 1) u, ?_⟩
    have h1 := LinearMap.congr_fun (hcomm (n + 1)) u
    simp only [LinearMap.comp_apply] at h1
    rw [h1, hu]
    exact LinearMap.congr_fun (hcomp1 (n + 1)) v

def SupportIn (C : BoundedFreeComplex R) (a b : ℤ) : Prop :=
  ∀ n : ℤ, n < a ∨ b < n → C.rank n = 0

lemma classOf_mem_PhiRange_of_support01 [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) (C : FinLenComplex R) (hsup : SupportIn C.1 0 1) :
    classOf C ∈ PhiRange hdim := by
  let F := FractionRing R
  have hex : IsExactOverF C.1 := isExactOverF_of_hasFinLen hdim C.2
  have hbij : Function.Bijective (dF C.1 0) := by
    constructor
    · rw [← LinearMap.ker_eq_bot]
      rw [← hex 0]
      have hr2 : C.1.rank (0 + 1 + 1) = 0 := hsup 2 (by omega)
      have hsub : Subsingleton (Fin (C.1.rank (0 + 1 + 1)) → F) := by rw [hr2]; infer_instance
      ext v
      simp only [LinearMap.mem_range, Submodule.mem_bot]
      exact ⟨fun ⟨u, hu⟩ => by rw [Subsingleton.elim u 0, map_zero] at hu; exact hu.symm,
        fun hv => ⟨0, by rw [map_zero, hv]⟩⟩
    · rw [← LinearMap.range_eq_top]
      have hker : LinearMap.ker (dF C.1 (-1)) = ⊤ := by
        have hrm1 : C.1.rank (-1) = 0 := hsup (-1) (by omega)
        have hsub : Subsingleton (Fin (C.1.rank (-1)) → F) := by rw [hrm1]; infer_instance
        ext v; simp [Subsingleton.elim _ (0 : Fin (C.1.rank (-1)) → F)]
      have hexm1 := hex (-1)
      simpa using hexm1.trans hker
  have hrank : C.1.rank (0 + 1) = C.1.rank 0 := by
    have heq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (dF C.1 0) hbij)
    simpa [Module.finrank_pi] using heq
  let k : ℕ := C.1.rank 0
  let e1 : Fin (C.1.rank (0 + 1)) ≃ Fin k := finCongr hrank
  let A : Matrix (Fin k) (Fin k) R :=
    LinearMap.toMatrix' ((C.1.d 0).comp (LinearEquiv.funCongrLeft R R e1).toLinearMap)
  have hiso : AreIso C.1 (matComplex A) := by
    refine ⟨⟨fun n =>
      if h0 : n = 0 then
        h0.symm ▸ LinearMap.id
      else if h1 : n = 1 then
        h1.symm ▸ (LinearEquiv.funCongrLeft R R e1.symm).toLinearMap
      else 0, fun n => ?_⟩, fun n => ?_⟩
    · by_cases h0 : n = 0
      · subst h0
        apply LinearMap.ext; intro v
        change A.mulVec (fun i => v (e1.symm i)) = C.1.d 0 v
        have h1 := LinearMap.toMatrix'_mulVec
          ((C.1.d 0).comp (LinearEquiv.funCongrLeft R R e1).toLinearMap) (fun i => v (e1.symm i))
        rw [h1]
        change C.1.d 0 (fun j => v (e1.symm (e1 j))) = C.1.d 0 v
        have hve : (fun j => v (e1.symm (e1 j))) = v := by ext j; simp
        rw [hve]
      · apply LinearMap.ext; intro v
        have hd1 : (matComplex A).d n = 0 := matComplex_d_eq_zero A h0
        have hrC : C.1.rank n = 0 ∨ C.1.rank (n + 1) = 0 := by
          by_cases h1 : n = 1
          · right; exact hsup (n + 1) (by omega)
          · left; exact hsup n (by omega)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hd1, LinearMap.zero_apply]
        rcases hrC with hrn | hrn1
        · have hsub : Subsingleton (Fin (C.1.rank n) → R) := by rw [hrn]; infer_instance
          rw [Subsingleton.elim (C.1.d n v) 0, map_zero]
        · have hsub : Subsingleton (Fin (C.1.rank (n + 1)) → R) := by rw [hrn1]; infer_instance
          rw [Subsingleton.elim v 0, map_zero, map_zero]
    · by_cases h0 : n = 0
      · subst h0; exact Function.bijective_id
      · by_cases h1 : n = 1
        · subst h1; exact (LinearEquiv.funCongrLeft R R e1.symm).bijective
        · have hrC : C.1.rank n = 0 := hsup n (by omega)
          have hrM : (matComplex A).rank n = 0 := by simp [matComplex, h0, h1]
          have hsubC : Subsingleton (Fin (C.1.rank n) → R) := by rw [hrC]; infer_instance
          have hsubM : Subsingleton (Fin ((matComplex A).rank n) → R) := by rw [hrM]; infer_instance
          exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hAFdet : (A.map (algebraMap R F)).det = 0 := by
      change (RingHom.mapMatrix (algebraMap R F) A).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    have hAFbij : Function.Bijective (Matrix.toLin' (A.map (algebraMap R F))) := by
      have heq : Matrix.toLin' (A.map (algebraMap R F)) =
          (dF C.1 0).comp (LinearEquiv.funCongrLeft F F e1).toLinearMap := by
        apply (Pi.basisFun F (Fin k)).ext
        intro j
        have h1 : (Pi.basisFun F (Fin k)) j = fun t => algebraMap R F ((Pi.single j (1 : R) : Fin k → R) t) := by
          ext t; simp [Pi.basisFun_apply, Pi.single_apply]
        rw [h1]
        change (A.map (algebraMap R F)).mulVec (fun t => algebraMap R F ((Pi.single j (1 : R) : Fin k → R) t)) =
          dF C.1 0 (fun t => algebraMap R F ((Pi.single j (1 : R) : Fin k → R) (e1 t)))
        have hd0 : dF C.1 0 (fun t => algebraMap R F ((Pi.single j (1 : R) : Fin k → R) (e1 t))) =
            fun i => algebraMap R F (C.1.d 0 (fun t => (Pi.single j (1 : R) : Fin k → R) (e1 t)) i) :=
          dF_comp_algebraMap C.1 0 _
        rw [hd0]
        ext i
        have h2 := congr_fun (LinearMap.toMatrix'_mulVec
          ((C.1.d 0).comp (LinearEquiv.funCongrLeft R R e1).toLinearMap) (Pi.single j (1 : R))) i
        change (A.map (algebraMap R F)).mulVec (fun t => algebraMap R F ((Pi.single j (1 : R) : Fin k → R) t)) i = _
        have h3 : (A.map (algebraMap R F)).mulVec (fun t => algebraMap R F ((Pi.single j (1 : R) : Fin k → R) t)) i =
            algebraMap R F (A.mulVec (Pi.single j (1 : R)) i) := by
          simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
        rw [h3, h2]; rfl
      rw [heq]
      exact hbij.comp (LinearEquiv.funCongrLeft F F e1).bijective
    have hunit : IsUnit (A.map (algebraMap R F)) := by
      let le : (Fin k → F) ≃ₗ[F] (Fin k → F) := LinearEquiv.ofBijective _ hAFbij
      refine ⟨⟨A.map (algebraMap R F), LinearMap.toMatrix' le.symm.toLinearMap, ?_, ?_⟩, rfl⟩
      · rw [← LinearMap.toMatrix'_toLin' (A.map (algebraMap R F)), ← LinearMap.toMatrix'_comp]
        have : Matrix.toLin' (A.map (algebraMap R F)) ∘ₗ le.symm.toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro v; exact le.apply_symm_apply v
        rw [this, LinearMap.toMatrix'_id]
      · rw [← LinearMap.toMatrix'_toLin' (A.map (algebraMap R F)), ← LinearMap.toMatrix'_comp]
        have : le.symm.toLinearMap ∘ₗ Matrix.toLin' (A.map (algebraMap R F)) = LinearMap.id := by
          apply LinearMap.ext; intro v; exact le.symm_apply_apply v
        rw [this, LinearMap.toMatrix'_id]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit) hAFdet
  rw [classOf_eq_of_iso (D := ⟨matComplex A, matComplex_hasFinLen_of_det_ne_zero hdim hAdet⟩) hiso]
  exact classOf_matComplex_mem_range hdim hAdet

lemma shift_shift_mem_PhiRange [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) (C : FinLenComplex R) :
    ∀ k : ℤ, ∃ D : FinLenComplex R,
      (∀ n : ℤ, D.1.rank n = C.1.rank (n - k)) ∧
      (classOf D ∈ PhiRange hdim ↔ classOf C ∈ PhiRange hdim) := by
  suffices ∀ (m : ℕ) (C : FinLenComplex R),
      (∃ D : FinLenComplex R, (∀ n, D.1.rank n = C.1.rank (n - m)) ∧
        (classOf D ∈ PhiRange hdim ↔ classOf C ∈ PhiRange hdim)) ∧
      (∃ D : FinLenComplex R, (∀ n, D.1.rank n = C.1.rank (n + m)) ∧
        (classOf D ∈ PhiRange hdim ↔ classOf C ∈ PhiRange hdim)) by
    intro k
    cases k with
    | ofNat m => exact (this m C).1
    | negSucc m =>
      obtain ⟨D, hr, hiff⟩ := (this (m + 1) C).2
      exact ⟨D, fun n => by rw [hr n]; congr 1, hiff⟩
  intro m
  induction m with
  | zero =>
    intro C
    exact ⟨⟨C, fun n => by simp, Iff.rfl⟩, ⟨C, fun n => by simp, Iff.rfl⟩⟩
  | succ m ih =>
    intro C
    constructor
    · obtain ⟨D, hr, hiff⟩ := (ih C).1
      refine ⟨⟨shift D.1, hasFinLen_shift hdim D.2⟩, fun n => ?_, ?_⟩
      · change D.1.rank (n - 1) = C.1.rank (n - (m + 1 : ℕ))
        rw [hr (n - 1)]; congr 1; omega
      · rw [classOf_shift hdim D, AddSubgroup.neg_mem_iff, hiff]
    · obtain ⟨D, hr, hiff⟩ := (ih C).2
      refine ⟨⟨unshift D.1, hasFinLen_unshift hdim D.2⟩, fun n => ?_, ?_⟩
      · change D.1.rank (n + 1) = C.1.rank (n + (m + 1 : ℕ))
        rw [hr (n + 1)]; congr 1; omega
      · rw [classOf_unshift D (hasFinLen_unshift hdim D.2), AddSubgroup.neg_mem_iff, hiff]

set_option maxHeartbeats 1600000 in
lemma classOf_mem_PhiRange_of_support_top1 [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) :
    ∀ (w : ℕ) (C : FinLenComplex R), SupportIn C.1 (1 - w) 1 →
      classOf C ∈ PhiRange hdim := by
  intro w
  induction w with
  | zero =>
    intro C hsup
    have hexF : IsExactOverF C.1 := isExactOverF_of_hasFinLen hdim C.2
    have hr1 : C.1.rank 1 = 0 := by
      have hr2 : C.1.rank (0 + 1 + 1) = 0 := hsup (0 + 1 + 1) (by omega)
      have hr0 : C.1.rank 0 = 0 := hsup 0 (by omega)
      have hsub2 : Subsingleton (Fin (C.1.rank (0 + 1 + 1)) → FractionRing R) := by rw [hr2]; infer_instance
      have hsub0 : Subsingleton (Fin (C.1.rank 0) → FractionRing R) := by rw [hr0]; infer_instance
      have hker : LinearMap.ker (dF C.1 0) = ⊤ := by
        ext v; simp [Subsingleton.elim _ (0 : Fin (C.1.rank 0) → FractionRing R)]
      have hrng : LinearMap.range (dF C.1 (0 + 1)) = ⊥ := by
        ext v
        simp only [LinearMap.mem_range, Submodule.mem_bot]
        exact ⟨fun ⟨u, hu⟩ => by rw [Subsingleton.elim u 0, map_zero] at hu; exact hu.symm,
          fun hv => ⟨0, by rw [map_zero, hv]⟩⟩
      have hbot_top : (⊥ : Submodule (FractionRing R) (Fin (C.1.rank (0 + 1)) → FractionRing R)) = ⊤ := by
        rw [← hrng, hexF 0, hker]
      by_contra hne
      have hpos : 0 < C.1.rank (0 + 1) := Nat.pos_of_ne_zero hne
      let e0 : Fin (C.1.rank (0 + 1)) → FractionRing R := Pi.single ⟨0, hpos⟩ 1
      have hmem : e0 ∈ (⊥ : Submodule (FractionRing R) _) := by rw [hbot_top]; trivial
      have h0 := congr_fun ((Submodule.mem_bot _).mp hmem) ⟨0, hpos⟩
      simp [e0] at h0
    have hex : C.1.IsExact := by
      intro n
      have hr : C.1.rank (n + 1) = 0 := by
        by_cases h1 : n + 1 = 1
        · rw [h1]; exact hr1
        · exact hsup (n + 1) (by omega)
      have hr' : C.1.rank n = 0 := by
        by_cases h1 : n = 1
        · rw [h1]; exact hr1
        · exact hsup n (by omega)
      have hsub : Subsingleton (Fin (C.1.rank (n + 1)) → R) := by rw [hr]; infer_instance
      have hsub' : Subsingleton (Fin (C.1.rank n) → R) := by rw [hr']; infer_instance
      ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    rw [classOf_eq_zero_of_exact hex]
    exact AddSubgroup.zero_mem _
  | succ w ih =>
    intro C hsup
    cases w with
    | zero =>
      exact classOf_mem_PhiRange_of_support01 hdim C (by simpa using hsup)
    | succ w =>
      -- C is supported in [-(w + 1), 1] (top degree = 1, next = 0, next = -1)!
      let F := FractionRing R
      have hexF : IsExactOverF C.1 := isExactOverF_of_hasFinLen hdim C.2
      have hr2 : C.1.rank (0 + 1 + 1) = 0 := hsup (0 + 1 + 1) (by omega)
      have hdF0_inj : Function.Injective (dF C.1 0) := by
        rw [← LinearMap.ker_eq_bot, ← hexF 0]
        have hsub : Subsingleton (Fin (C.1.rank (0 + 1 + 1)) → F) := by rw [hr2]; infer_instance
        ext v
        simp only [LinearMap.mem_range, Submodule.mem_bot]
        exact ⟨fun ⟨u, hu⟩ => by rw [Subsingleton.elim u 0, map_zero] at hu; exact hu.symm,
          fun hv => ⟨0, by rw [map_zero, hv]⟩⟩
      -- Pick a complementary subset of standard basis vectors in degree 0
      let W : Submodule F (Fin (C.1.rank 0) → F) := LinearMap.range (dF C.1 0)
      let q : (Fin (C.1.rank 0) → F) →ₗ[F] (Fin (C.1.rank 0) → F) ⧸ W := W.mkQ
      let stdQ : Fin (C.1.rank 0) → (Fin (C.1.rank 0) → F) ⧸ W := fun j => q (Pi.single j 1)
      have hspanQ : Submodule.span F (Set.range stdQ) = ⊤ := by
        apply top_unique
        intro z _
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W z
        have hv : v = ∑ j : Fin (C.1.rank 0), v j • Pi.single j (1 : F) := by
          ext i; simp [Pi.single_apply]
        rw [show Submodule.Quotient.mk v = q v from rfl, hv, map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range stdQ)
      rw [hspanQ] at hs_span
      have hs_fin : s.Finite := (Set.finite_range stdQ).subset hs_sub
      letI : Fintype s := hs_fin.fintype
      let m : ℕ := Fintype.card s
      let eS : Fin m ≃ s := (Fintype.equivFin s).symm
      have hchoose : ∀ t : Fin m, ∃ j : Fin (C.1.rank 0), stdQ j = (eS t).1 := fun t =>
        hs_sub (eS t).2
      choose idx hidx using hchoose
      let inclJ : (Fin m → R) →ₗ[R] (Fin (C.1.rank 0) → R) :=
        { toFun := fun y => ∑ t : Fin m, y t • Pi.single (idx t) (1 : R)
          map_add' := fun y1 y2 => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c y => by simp [mul_smul, Finset.smul_sum] }
      let inclJF : (Fin m → F) →ₗ[F] (Fin (C.1.rank 0) → F) :=
        { toFun := fun y => ∑ t : Fin m, y t • Pi.single (idx t) (1 : F)
          map_add' := fun y1 y2 => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c y => by simp [mul_smul, Finset.smul_sum] }
      have hinclJF_li : LinearIndependent F (fun t : Fin m => q (Pi.single (idx t) (1 : F))) := by
        have hcomp : (fun t : Fin m => q (Pi.single (idx t) (1 : F))) = (Subtype.val ∘ eS) := by
          ext t; exact hidx t
        rw [hcomp]
        exact hs_li.comp eS eS.injective
      have hinclJF_span : Submodule.span F (Set.range fun t : Fin m => q (Pi.single (idx t) (1 : F))) = ⊤ := by
        have hr : Set.range (fun t : Fin m => q (Pi.single (idx t) (1 : F))) = s := by
          ext z; simp only [Set.mem_range]
          constructor
          · rintro ⟨t, rfl⟩; change stdQ (idx t) ∈ s; rw [hidx t]; exact (eS t).2
          · intro hz; refine ⟨eS.symm ⟨z, hz⟩, ?_⟩; change stdQ (idx _) = z; rw [hidx]; simp
        rw [hr]; exact hs_span
      -- Combine dF C 0 and inclJF: (Fin (C.1.rank 1) → F) × (Fin m → F) →ₗ[F] (Fin (C.1.rank 0) → F)
      let combF : (Fin (C.1.rank 1) → F) × (Fin m → F) →ₗ[F] (Fin (C.1.rank 0) → F) :=
        { toFun := fun p => dF C.1 0 p.1 + inclJF p.2
          map_add' := fun p1 p2 => by simp [map_add]; abel
          map_smul' := fun c p => by simp [map_smul, smul_add] }
      have hcomb_bij : Function.Bijective combF := by
        constructor
        · rintro ⟨x1, y1⟩ ⟨x2, y2⟩ hxy
          change dF C.1 0 x1 + inclJF y1 = dF C.1 0 x2 + inclJF y2 at hxy
          have hsub0 : dF C.1 0 (x1 - x2) + inclJF (y1 - y2) = 0 := by
            calc dF C.1 0 (x1 - x2) + inclJF (y1 - y2)
                = (dF C.1 0 x1 + inclJF y1) - (dF C.1 0 x2 + inclJF y2) := by
                  rw [map_sub, map_sub]; abel
              _ = 0 := sub_eq_zero.mpr hxy
          have hq0 : q (inclJF (y1 - y2)) = 0 := by
            have h1 := congr_arg q hsub0
            rw [map_add, map_zero] at h1
            have hW : q (dF C.1 0 (x1 - x2)) = 0 :=
              (Submodule.Quotient.mk_eq_zero W).mpr ⟨x1 - x2, rfl⟩
            rw [hW, zero_add] at h1; exact h1
          have hy_eq : y1 = y2 := by
            have hsum : ∑ t : Fin m, (y1 - y2) t • q (Pi.single (idx t) (1 : F)) = 0 := by
              simpa [inclJF, map_sum, map_smul] using hq0
            have h0 := Fintype.linearIndependent_iff.mp hinclJF_li (y1 - y2) hsum
            ext t; exact sub_eq_zero.mp (h0 t)
          subst hy_eq
          simp only [sub_self, map_zero, add_zero] at hsub0
          have hx_eq : x1 = x2 := sub_eq_zero.mp (hdF0_inj (by rwa [map_zero]))
          exact Prod.ext hx_eq rfl
        · intro u
          have hu_span : q u ∈ Submodule.span F (Set.range fun t : Fin m => q (Pi.single (idx t) (1 : F))) := by
            rw [hinclJF_span]; trivial
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu_span
          obtain ⟨c, hc⟩ := hu_span
          let y : Fin m → F := fun t => c t
          have hqy : q (inclJF y) = q u := by
            simpa [inclJF, y, map_sum, map_smul, Finsupp.sum_fintype] using hc
          have hmemW : u - inclJF y ∈ W := by
            rw [← Submodule.Quotient.mk_eq_zero W]
            change q (u - inclJF y) = 0
            rw [map_sub, hqy, sub_self]
          obtain ⟨x, hx⟩ := hmemW
          exact ⟨(x, y), by change dF C.1 0 x + inclJF y = u; rw [hx, sub_add_cancel]⟩
      -- Build elemJ = matComplex (1 : Matrix (Fin m) (Fin m) R), exact!
      let elemJ : BoundedFreeComplex R := matComplex (1 : Matrix (Fin m) (Fin m) R)
      have helemJ_exact : elemJ.IsExact := matComplex_isExact_of_isUnit isUnit_one
      have helemJ_fl : elemJ.HasFinLen := hasFinLen_of_isExact helemJ_exact
      -- Build M' (isomorphic to directSum C elemJ via shear in degree 0)
      let dM'0 : (Fin (C.1.rank 1 + m) → R) →ₗ[R] (Fin (C.1.rank 0 + m) → R) :=
        { toFun := fun v =>
            let p := splitVec R (C.1.rank 1) m v
            (splitVec R (C.1.rank 0) m).symm (C.1.d 0 p.1 + inclJ p.2, p.2)
          map_add' := fun v w => by
            apply (splitVec R (C.1.rank 0) m).injective
            dsimp only
            simp only [map_add, LinearEquiv.apply_symm_apply]
            ext j
            · simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel
            · simp only [map_add, Prod.snd_add, Pi.add_apply]
          map_smul' := fun c v => by
            apply (splitVec R (C.1.rank 0) m).injective
            dsimp only
            simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply]
            ext j
            · simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.add_apply,
                smul_eq_mul]; ring
            · simp only [map_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] }
      let dM'm1 : (Fin (C.1.rank 0 + m) → R) →ₗ[R] (Fin (C.1.rank (-1) + 0) → R) :=
        { toFun := fun v =>
            let p := splitVec R (C.1.rank 0) m v
            (splitVec R (C.1.rank (-1)) 0).symm (C.1.d (-1) (p.1 - inclJ p.2), 0)
          map_add' := fun v w => by
            apply (splitVec R (C.1.rank (-1)) 0).injective
            dsimp only
            simp only [map_add, LinearEquiv.apply_symm_apply]
            ext j
            · simp only [map_add, map_sub, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply]; abel
            · exact Fin.elim0 j
          map_smul' := fun c v => by
            apply (splitVec R (C.1.rank (-1)) 0).injective
            dsimp only
            simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply]
            ext j
            · simp only [map_smul, map_sub, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply,
                smul_eq_mul]; ring
            · exact Fin.elim0 j }
      let shear0 : (Fin (C.1.rank 0 + m) → R) ≃ₗ[R] (Fin (C.1.rank 0 + m) → R) :=
        { toFun := fun v =>
            let p := splitVec R (C.1.rank 0) m v
            (splitVec R (C.1.rank 0) m).symm (p.1 + inclJ p.2, p.2)
          invFun := fun v =>
            let p := splitVec R (C.1.rank 0) m v
            (splitVec R (C.1.rank 0) m).symm (p.1 - inclJ p.2, p.2)
          left_inv := fun v => by
            apply (splitVec R (C.1.rank 0) m).injective
            dsimp only
            rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, add_sub_cancel_right]
          right_inv := fun v => by
            apply (splitVec R (C.1.rank 0) m).injective
            dsimp only
            rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, sub_add_cancel]
          map_add' := fun v w => by
            apply (splitVec R (C.1.rank 0) m).injective
            dsimp only
            simp only [map_add, LinearEquiv.apply_symm_apply]
            ext j
            · simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel
            · simp only [Prod.snd_add, Pi.add_apply]
          map_smul' := fun c v => by
            apply (splitVec R (C.1.rank 0) m).injective
            dsimp only
            simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply]
            ext j
            · simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.add_apply,
                smul_eq_mul]; ring
            · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul] }
      let M' : BoundedFreeComplex R :=
        { rank := fun n => (directSum C.1 elemJ).rank n
          bounded := (directSum C.1 elemJ).bounded
          d := fun n =>
            if h0 : n = 0 then h0.symm ▸ dM'0
            else if hm1 : n = -1 then hm1.symm ▸ dM'm1
            else (directSum C.1 elemJ).d n
          d_comp := fun n => by
            by_cases h0 : n = 0
            · subst h0
              apply LinearMap.ext; intro v
              have hr2' : (directSum C.1 elemJ).rank (0 + 1 + 1) = 0 := by
                change C.1.rank (0 + 1 + 1) + elemJ.rank (0 + 1 + 1) = 0
                rw [hr2]; simp [elemJ, matComplex]
              have hsub : Subsingleton (Fin ((directSum C.1 elemJ).rank (0 + 1 + 1)) → R) := by
                rw [hr2']; infer_instance
              rw [Subsingleton.elim v 0, map_zero, map_zero]
            · by_cases hm1 : n = -1
              · subst hm1
                apply LinearMap.ext; intro v
                let v' : Fin (C.1.rank 1 + m) → R := v
                apply (splitVec R (C.1.rank (-1)) 0).injective
                change splitVec R (C.1.rank (-1)) 0 (dM'm1 (dM'0 v')) =
                  splitVec R (C.1.rank (-1)) 0 0
                have h0v : splitVec R (C.1.rank 0) m (dM'0 v') =
                    (C.1.d 0 (splitVec R (C.1.rank 1) m v').1 + inclJ (splitVec R (C.1.rank 1) m v').2,
                     (splitVec R (C.1.rank 1) m v').2) :=
                  (splitVec R (C.1.rank 0) m).apply_symm_apply _
                have hm1v : splitVec R (C.1.rank (-1)) 0 (dM'm1 (dM'0 v')) =
                    (C.1.d (-1) ((splitVec R (C.1.rank 0) m (dM'0 v')).1 -
                      inclJ (splitVec R (C.1.rank 0) m (dM'0 v')).2), 0) :=
                  (splitVec R (C.1.rank (-1)) 0).apply_symm_apply _
                rw [hm1v, h0v]
                dsimp only
                rw [add_sub_cancel_right]
                have hc : C.1.d (-1) (C.1.d 0 (splitVec R (C.1.rank 1) m v').1) = 0 := by
                  have h := LinearMap.congr_fun (C.1.d_comp (-1)) (splitVec R (C.1.rank 1) m v').1
                  simpa using h
                rw [hc, map_zero]; rfl
              · by_cases hm2 : n = -2
                · subst hm2
                  apply LinearMap.ext; intro v
                  let v' : Fin (C.1.rank 0 + m) → R := v
                  apply (splitVec R (C.1.rank (-2)) 0).injective
                  change splitVec R (C.1.rank (-2)) 0 ((directSum C.1 elemJ).d (-2) (dM'm1 v')) =
                    splitVec R (C.1.rank (-2)) 0 0
                  have hm1v : splitVec R (C.1.rank (-1)) 0 (dM'm1 v') =
                      (C.1.d (-1) ((splitVec R (C.1.rank 0) m v').1 - inclJ (splitVec R (C.1.rank 0) m v').2), 0) :=
                    (splitVec R (C.1.rank (-1)) 0).apply_symm_apply _
                  have hm2v : splitVec R (C.1.rank (-2)) 0 ((directSum C.1 elemJ).d (-2) (dM'm1 v')) =
                      (C.1.d (-2) (splitVec R (C.1.rank (-1)) 0 (dM'm1 v')).1,
                       elemJ.d (-2) (splitVec R (C.1.rank (-1)) 0 (dM'm1 v')).2) :=
                    (splitVec R (C.1.rank (-2)) 0).apply_symm_apply _
                  rw [hm2v, hm1v]
                  dsimp only
                  have hc : C.1.d (-2) (C.1.d (-1) ((splitVec R (C.1.rank 0) m v').1 -
                      inclJ (splitVec R (C.1.rank 0) m v').2)) = 0 := by
                    have h := LinearMap.congr_fun (C.1.d_comp (-2))
                      ((splitVec R (C.1.rank 0) m v').1 - inclJ (splitVec R (C.1.rank 0) m v').2)
                    simpa using h
                  rw [hc, (splitVec R (C.1.rank (-2)) 0).map_zero]
                  ext j
                  · rfl
                  · exact Fin.elim0 j
                · have h1 : n + 1 ≠ 0 := by omega
                  have h2 : n + 1 ≠ -1 := by omega
                  simp only [dif_neg h0, dif_neg hm1, dif_neg h1, dif_neg h2]
                  exact (directSum C.1 elemJ).d_comp n }
      -- AreIso (directSum C.1 elemJ) M' via shear (u, y) ↦ (u + inclJ y, y) in degree 0!
      have hIsoM' : AreIso (directSum C.1 elemJ) M' := by
        refine ⟨⟨fun n => if h0 : n = 0 then h0.symm ▸ shear0.toLinearMap else LinearMap.id, fun n => ?_⟩, fun n => ?_⟩
        · by_cases h0 : n = 0
          · subst h0
            apply LinearMap.ext; intro v
            apply (splitVec R (C.1.rank 0) m).injective
            change splitVec R (C.1.rank 0) m (dM'0 v) =
              splitVec R (C.1.rank 0) m (shear0 ((directSum C.1 elemJ).d 0 v))
            have hL : splitVec R (C.1.rank 0) m (dM'0 v) =
                (C.1.d 0 (splitVec R (C.1.rank 1) m v).1 + inclJ (splitVec R (C.1.rank 1) m v).2,
                 (splitVec R (C.1.rank 1) m v).2) :=
              (splitVec R (C.1.rank 0) m).apply_symm_apply _
            have hDS : splitVec R (C.1.rank 0) m ((directSum C.1 elemJ).d 0 v) =
                (C.1.d 0 (splitVec R (C.1.rank 1) m v).1,
                 elemJ.d 0 (splitVec R (C.1.rank 1) m v).2) :=
              (splitVec R (C.1.rank 0) m).apply_symm_apply _
            have hR : splitVec R (C.1.rank 0) m (shear0 ((directSum C.1 elemJ).d 0 v)) =
                ((splitVec R (C.1.rank 0) m ((directSum C.1 elemJ).d 0 v)).1 +
                  inclJ (splitVec R (C.1.rank 0) m ((directSum C.1 elemJ).d 0 v)).2,
                 (splitVec R (C.1.rank 0) m ((directSum C.1 elemJ).d 0 v)).2) :=
              (splitVec R (C.1.rank 0) m).apply_symm_apply _
            have hed : elemJ.d 0 (splitVec R (C.1.rank 1) m v).2 = (splitVec R (C.1.rank 1) m v).2 := by
              change (1 : Matrix (Fin m) (Fin m) R).mulVec _ = _; exact Matrix.one_mulVec _
            rw [hL, hR, hDS, hed]
          · by_cases hm1 : n = -1
            · subst hm1
              apply LinearMap.ext; intro v
              apply (splitVec R (C.1.rank (-1)) 0).injective
              change splitVec R (C.1.rank (-1)) 0 (dM'm1 (shear0 v)) =
                splitVec R (C.1.rank (-1)) 0 ((directSum C.1 elemJ).d (-1) v)
              have hS : splitVec R (C.1.rank 0) m (shear0 v) =
                  ((splitVec R (C.1.rank 0) m v).1 + inclJ (splitVec R (C.1.rank 0) m v).2,
                   (splitVec R (C.1.rank 0) m v).2) :=
                (splitVec R (C.1.rank 0) m).apply_symm_apply _
              have hL : splitVec R (C.1.rank (-1)) 0 (dM'm1 (shear0 v)) =
                  (C.1.d (-1) ((splitVec R (C.1.rank 0) m (shear0 v)).1 -
                    inclJ (splitVec R (C.1.rank 0) m (shear0 v)).2), 0) :=
                (splitVec R (C.1.rank (-1)) 0).apply_symm_apply _
              have hR : splitVec R (C.1.rank (-1)) 0 ((directSum C.1 elemJ).d (-1) v) =
                  (C.1.d (-1) (splitVec R (C.1.rank 0) m v).1,
                   elemJ.d (-1) (splitVec R (C.1.rank 0) m v).2) :=
                (splitVec R (C.1.rank (-1)) 0).apply_symm_apply _
              have hed : elemJ.d (-1) (splitVec R (C.1.rank 0) m v).2 = 0 := by
                ext j; exact Fin.elim0 j
              rw [hL, hS, hR]
              dsimp only
              rw [add_sub_cancel_right, hed]; rfl
            · apply LinearMap.ext; intro v
              have h1 : n + 1 ≠ 0 := by omega
              have hd : M'.d n = (directSum C.1 elemJ).d n := by
                change (if h : n = 0 then _ else if h' : n = -1 then _ else (directSum C.1 elemJ).d n) = _
                rw [dif_neg h0, dif_neg hm1]
              rw [LinearMap.comp_apply, LinearMap.comp_apply, dif_neg h0, dif_neg h1,
                LinearMap.id_apply, LinearMap.id_apply, hd]
        · by_cases h0 : n = 0
          · subst h0; exact shear0.bijective
          · simp only [dif_neg h0]; exact Function.bijective_id
      -- Build C2 (supported in [0, 1]) and Q (supported in [-(w + 1), 0])
      let dC20 : (Fin (C.1.rank 1 + m) → R) →ₗ[R] (Fin (C.1.rank 0) → R) :=
        { toFun := fun v =>
            let p := splitVec R (C.1.rank 1) m v
            C.1.d 0 p.1 + inclJ p.2
          map_add' := fun v w => by
            dsimp only; simp only [map_add, Prod.fst_add, Prod.snd_add]; abel
          map_smul' := fun c v => by
            dsimp only; simp only [RingHom.id_apply, map_smul, Prod.smul_fst, Prod.smul_snd, smul_add] }
      let C2 : BoundedFreeComplex R :=
        { rank := fun n => if n = 1 then C.1.rank 1 + m else if n = 0 then C.1.rank 0 else 0
          bounded := ⟨0, 1, fun n hn => by
            have h1 : n ≠ 1 := by omega
            have h0 : n ≠ 0 := by omega
            simp [h1, h0]⟩
          d := fun n => if h0 : n = 0 then h0.symm ▸ dC20 else 0
          d_comp := fun n => by
            by_cases h0 : n = 0
            · subst h0; apply LinearMap.ext; intro v; simp
            · apply LinearMap.ext; intro v; simp [h0] }
      have hqrank : ∀ k : ℤ, k ≠ 1 → k ≠ 0 →
          (if k = 1 then 0 else if k = 0 then m else C.1.rank k) = C.1.rank k := fun k h1 h0 => by
        simp [h1, h0]
      let Q : BoundedFreeComplex R :=
        { rank := fun n => if n = 1 then 0 else if n = 0 then m else C.1.rank n
          bounded := ⟨1 - (w + 2), 0, fun n hn => by
            by_cases h1 : n = 1
            · simp [h1]
            · by_cases h0 : n = 0
              · omega
              · simp [h1, h0, hsup n (by omega)]⟩
          d := fun n =>
            if hm1 : n = -1 then
              hm1.symm ▸ (-(C.1.d (-1)).comp inclJ)
            else if hlt : n < -1 then
              { toFun := fun v i =>
                  C.1.d n (fun k => v (finCongr (hqrank (n + 1) (by omega) (by omega)).symm k))
                    (finCongr (hqrank n (by omega) (by omega)) i)
                map_add' := fun v w => by
                  ext i
                  have h1 : (fun k => (v + w) (finCongr (hqrank (n + 1) (by omega) (by omega)).symm k)) =
                    (fun k => v (finCongr (hqrank (n + 1) (by omega) (by omega)).symm k)) +
                    (fun k => w (finCongr (hqrank (n + 1) (by omega) (by omega)).symm k)) := rfl
                  rw [h1, map_add]; rfl
                map_smul' := fun c v => by
                  ext i
                  have h1 : (fun k => (c • v) (finCongr (hqrank (n + 1) (by omega) (by omega)).symm k)) =
                    c • (fun k => v (finCongr (hqrank (n + 1) (by omega) (by omega)).symm k)) := rfl
                  rw [h1, map_smul]; rfl }
            else 0
          d_comp := fun n => by
            by_cases hm1 : n = -1
            · subst hm1; apply LinearMap.ext; intro v; simp
            · by_cases hm2 : n = -2
              · subst hm2
                apply LinearMap.ext; intro v; ext i
                change C.1.d (-2) (-(C.1.d (-1) (inclJ v))) (finCongr (hqrank (-2) (by omega) (by omega)) i) = 0
                rw [map_neg, Pi.neg_apply]
                have hc : C.1.d (-2) (C.1.d (-1) (inclJ v)) = 0 := by
                  have h := LinearMap.congr_fun (C.1.d_comp (-2)) (inclJ v)
                  simpa using h
                rw [hc]; simp
              · by_cases hlt : n < -1
                · have hlt' : n + 1 < -1 := by omega
                  have hm1' : n + 1 ≠ -1 := by omega
                  apply LinearMap.ext; intro v; ext i
                  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
                    dif_neg hm1, dif_pos hlt, dif_neg hm1', dif_pos hlt',
                    LinearMap.coe_mk, AddHom.coe_mk]
                  have harg : (fun k => C.1.d (n + 1)
                      (fun t => v (finCongr (hqrank (n + 1 + 1) (by omega) (by omega)).symm t))
                      (finCongr (hqrank (n + 1) (by omega) (by omega))
                        (finCongr (hqrank (n + 1) (by omega) (by omega)).symm k))) =
                      C.1.d (n + 1) (fun t => v (finCongr (hqrank (n + 1 + 1) (by omega) (by omega)).symm t)) := by
                    ext k; congr 1
                  rw [harg]
                  have hc := LinearMap.congr_fun (C.1.d_comp n)
                    (fun t => v (finCongr (hqrank (n + 1 + 1) (by omega) (by omega)).symm t))
                  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hc
                  exact congr_fun hc _
                · apply LinearMap.ext; intro v; simp [hm1, hlt] }
      -- Prove IsExactOverF C2
      have hC2_dF0 : ∀ v : Fin (C.1.rank 1 + m) → F,
          dF C2 0 v = combF (splitVec F (C.1.rank 1) m v) := by
        intro v
        have hlin : dF C2 0 = combF.comp (splitVec (FractionRing R) (C.1.rank 1) m).toLinearMap := by
          apply (Pi.basisFun (FractionRing R) (Fin (C2.rank (0 + 1)))).ext
          intro k
          let k' : Fin (C.1.rank 1 + m) := k
          have h1 : (Pi.basisFun (FractionRing R) (Fin (C2.rank (0 + 1)))) k =
              fun t => algebraMap R (FractionRing R) ((Pi.single k' (1 : R) : Fin (C.1.rank 1 + m) → R) t) := by
            ext t; simp [Pi.basisFun_apply, Pi.single_apply, k']
          have hdC2 : dF C2 0 (fun t => algebraMap R (FractionRing R) ((Pi.single k' (1 : R) : Fin (C.1.rank 1 + m) → R) t)) =
              fun i => algebraMap R (FractionRing R) (C2.d 0 (Pi.single k' (1 : R)) i) :=
            dF_comp_algebraMap C2 0 (Pi.single k' (1 : R))
          rw [h1]
          refine hdC2.trans ?_
          change (fun i => algebraMap R (FractionRing R)
            ((C.1.d 0 (splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).1 +
              inclJ (splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).2) i)) =
            dF C.1 0 (splitVec (FractionRing R) (C.1.rank 1) m
              (fun t => algebraMap R (FractionRing R) ((Pi.single k' (1 : R) : Fin (C.1.rank 1 + m) → R) t))).1 +
            inclJF (splitVec (FractionRing R) (C.1.rank 1) m
              (fun t => algebraMap R (FractionRing R) ((Pi.single k' (1 : R) : Fin (C.1.rank 1 + m) → R) t))).2
          have hsp1 : (splitVec (FractionRing R) (C.1.rank 1) m
              (fun t => algebraMap R (FractionRing R) ((Pi.single k' (1 : R) : Fin (C.1.rank 1 + m) → R) t))).1 =
              fun j => algebraMap R (FractionRing R) ((splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).1 j) := rfl
          have hsp2 : (splitVec (FractionRing R) (C.1.rank 1) m
              (fun t => algebraMap R (FractionRing R) ((Pi.single k' (1 : R) : Fin (C.1.rank 1 + m) → R) t))).2 =
              fun j => algebraMap R (FractionRing R) ((splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).2 j) := rfl
          have hd0 : dF C.1 0 (fun j => algebraMap R (FractionRing R) ((splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).1 j)) =
              fun i => algebraMap R (FractionRing R) (C.1.d 0 (splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).1 i) :=
            dF_comp_algebraMap C.1 0 (splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).1
          rw [hsp1, hsp2]
          ext i
          change algebraMap R (FractionRing R)
              (C.1.d 0 (splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).1 i +
               inclJ (splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).2 i) =
            dF C.1 0 (fun j => algebraMap R (FractionRing R) ((splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).1 j)) i +
            inclJF (fun j => algebraMap R (FractionRing R) ((splitVec R (C.1.rank 1) m (Pi.single k' (1 : R))).2 j)) i
          rw [congr_fun hd0 i]
          simp only [Pi.add_apply, map_add, inclJ, inclJF, LinearMap.coe_mk, AddHom.coe_mk,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Pi.single_apply]
          congr 1; apply Finset.sum_congr rfl; intro t _
          by_cases hti : idx t = i <;> simp [hti]
        exact LinearMap.congr_fun hlin v
      have hC2_exF : IsExactOverF C2 := by
        intro n
        ext v
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        by_cases h0 : n = 0
        · subst h0
          constructor
          · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun (dF_comp C2 0) u
          · intro hv
            refine ⟨0, ?_⟩; simp only [map_zero]
            let v' : Fin (C.1.rank 1 + m) → F := v
            have hv' : combF (splitVec F (C.1.rank 1) m v') = 0 := (hC2_dF0 v').symm.trans hv
            have h0' : splitVec F (C.1.rank 1) m v' = 0 := hcomb_bij.1 (by rwa [map_zero])
            exact ((splitVec F (C.1.rank 1) m).injective (h0'.trans (map_zero _).symm)).symm
        · by_cases hm1 : n = -1
          · subst hm1
            constructor
            · intro _
              have hd : C2.d (-1) = 0 := by simp [C2]
              have hdF : dF C2 (-1) = 0 := by
                unfold dF; rw [hd, map_zero]
                have : Matrix.map (0 : Matrix (Fin (C2.rank (-1))) (Fin (C2.rank (-1 + 1))) R)
                    (algebraMap R F) = 0 := by ext i j; simp
                rw [this, map_zero]
              rw [hdF]; rfl
            · intro _
              obtain ⟨p, hp⟩ := hcomb_bij.2 v
              refine ⟨(splitVec F (C.1.rank 1) m).symm p, ?_⟩
              change dF C2 0 ((splitVec F (C.1.rank 1) m).symm p) = v
              rw [hC2_dF0, LinearEquiv.apply_symm_apply, hp]
          · have hr : C2.rank (n + 1) = 0 := by
              change (if n + 1 = 1 then C.1.rank 1 + m else if n + 1 = 0 then C.1.rank 0 else 0) = 0
              have h1 : n + 1 ≠ 1 := by omega
              have h2 : n + 1 ≠ 0 := by omega
              simp [h1, h2]
            have hsub : Subsingleton (Fin (C2.rank (n + 1)) → F) := by rw [hr]; infer_instance
            have hd : C2.d n = 0 := dif_neg h0
            have hdF : dF C2 n = 0 := by
              unfold dF; rw [hd, map_zero]
              have : Matrix.map (0 : Matrix (Fin (C2.rank n)) (Fin (C2.rank (n + 1))) R)
                  (algebraMap R F) = 0 := by ext i j; simp
              rw [this, map_zero]
            exact ⟨fun _ => by rw [hdF]; rfl, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
      -- Prove IsExactOverF Q
      have hQ_dFm1 : ∀ y : Fin m → F, dF Q (-1) y = -(dF C.1 (-1) (inclJF y)) := by
        intro y
        have hlin : dF Q (-1) = -(dF C.1 (-1)).comp inclJF := by
          apply (Pi.basisFun (FractionRing R) (Fin (Q.rank (-1 + 1)))).ext
          intro t
          let t' : Fin m := t
          have h1 : (Pi.basisFun (FractionRing R) (Fin (Q.rank (-1 + 1)))) t =
              fun k => algebraMap R (FractionRing R) ((Pi.single t' (1 : R) : Fin m → R) k) := by
            ext k; simp [Pi.basisFun_apply, Pi.single_apply, t']
          have hdQ : dF Q (-1) (fun k => algebraMap R (FractionRing R) ((Pi.single t' (1 : R) : Fin m → R) k)) =
              fun i => algebraMap R (FractionRing R) (Q.d (-1) (Pi.single t (1 : R)) i) :=
            dF_comp_algebraMap Q (-1) (Pi.single t (1 : R))
          rw [h1]
          refine hdQ.trans ?_
          change (fun i => algebraMap R (FractionRing R) (-(C.1.d (-1) (inclJ (Pi.single t' (1 : R))) i))) =
            -(dF C.1 (-1) (inclJF (fun k => algebraMap R (FractionRing R) ((Pi.single t' (1 : R) : Fin m → R) k))))
          have hincl : inclJF (fun k => algebraMap R (FractionRing R) ((Pi.single t' (1 : R) : Fin m → R) k)) =
              fun j => algebraMap R (FractionRing R) (inclJ (Pi.single t' (1 : R)) j) := by
            ext j
            simp only [inclJ, inclJF, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Pi.single_apply]
            apply Finset.sum_congr rfl; intro s _
            by_cases hst : s = t' <;> by_cases hsj : idx s = j <;> simp [hst, hsj]
          have hdm1 : dF C.1 (-1) (fun j => algebraMap R (FractionRing R) (inclJ (Pi.single t' (1 : R)) j)) =
              fun i => algebraMap R (FractionRing R) (C.1.d (-1) (inclJ (Pi.single t' (1 : R))) i) :=
            dF_comp_algebraMap C.1 (-1) (inclJ (Pi.single t' (1 : R)))
          rw [hincl]
          ext i
          change algebraMap R (FractionRing R) (-(C.1.d (-1) (inclJ (Pi.single t' (1 : R))) i)) =
            -(dF C.1 (-1) (fun j => algebraMap R (FractionRing R) (inclJ (Pi.single t' (1 : R)) j)) i)
          rw [congr_fun hdm1 i, map_neg]
        exact LinearMap.congr_fun hlin y
      have hQ_exF : IsExactOverF Q := by
        intro n
        ext v
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        by_cases h0 : n ≥ 0
        · have hr : Q.rank (n + 1) = 0 := by
            by_cases h1 : n + 1 = 1
            · simp [Q, h1]
            · have h2 : n + 1 ≠ 0 := by omega
              simp [Q, h1, h2, hsup (n + 1) (by omega)]
          have hsub : Subsingleton (Fin (Q.rank (n + 1)) → F) := by rw [hr]; infer_instance
          have hd : Q.d n = 0 := by
            change (if hm1 : n = -1 then _ else if hlt : n < -1 then _ else 0) = 0
            rw [dif_neg (by omega), dif_neg (by omega)]
          have hdF : dF Q n = 0 := by
            unfold dF; rw [hd, map_zero]
            have : Matrix.map (0 : Matrix (Fin (Q.rank n)) (Fin (Q.rank (n + 1))) R)
                (algebraMap R F) = 0 := by ext i j; simp
            rw [this, map_zero]
          exact ⟨fun _ => by rw [hdF]; rfl, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
        · by_cases hm1 : n = -1
          · subst hm1
            constructor
            · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun (dF_comp Q (-1)) u
            · intro hv
              refine ⟨0, ?_⟩; simp only [map_zero]
              let v' : Fin m → F := v
              have hv' : inclJF v' ∈ LinearMap.ker (dF C.1 (-1)) :=
                neg_eq_zero.mp ((hQ_dFm1 v').symm.trans hv)
              have hmem : inclJF v' ∈ W := by rwa [← hexF (-1)] at hv'
              obtain ⟨x, hx⟩ := hmem
              have hpair : combF (x, -v') = 0 := by
                change dF C.1 0 x + inclJF (-v') = 0
                rw [hx, map_neg, add_neg_cancel]
              have h0' : (x, -v') = 0 := hcomb_bij.1 (by rwa [map_zero])
              have hv0 : -v' = 0 := congr_arg Prod.snd h0'
              exact (neg_eq_zero.mp hv0).symm
          · by_cases hm2 : n = -2
            · subst hm2
              constructor
              · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun (dF_comp Q (-2)) u
              · intro hv
                -- Q.d (-2) agrees with C.1.d (-2)
                have hQ2 : ∀ w : Fin (C.1.rank (-2 + 1)) → FractionRing R,
                    dF Q (-2) (fun i => w (finCongr (hqrank (-2 + 1) (by omega) (by omega)) i)) =
                    fun j => dF C.1 (-2) w (finCongr (hqrank (-2) (by omega) (by omega)) j) := by
                  intro w
                  have hlin : (dF Q (-2)).comp (LinearEquiv.funCongrLeft (FractionRing R) (FractionRing R)
                        (finCongr (hqrank (-2 + 1) (by omega) (by omega)))).toLinearMap =
                      (LinearEquiv.funCongrLeft (FractionRing R) (FractionRing R)
                        (finCongr (hqrank (-2) (by omega) (by omega)))).toLinearMap.comp (dF C.1 (-2)) := by
                    apply (Pi.basisFun (FractionRing R) (Fin (C.1.rank (-2 + 1)))).ext
                    intro k
                    have h1 : (Pi.basisFun (FractionRing R) (Fin (C.1.rank (-2 + 1)))) k =
                        fun t => algebraMap R (FractionRing R) ((Pi.single k (1 : R) : Fin (C.1.rank (-2 + 1)) → R) t) := by
                      ext t; simp [Pi.basisFun_apply, Pi.single_apply]
                    rw [h1]
                    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
                    change dF Q (-2) (fun i => algebraMap R (FractionRing R)
                        ((Pi.single k (1 : R) : Fin (C.1.rank (-2 + 1)) → R)
                          (finCongr (hqrank (-2 + 1) (by omega) (by omega)) i))) =
                      fun j => dF C.1 (-2) (fun t => algebraMap R (FractionRing R)
                        ((Pi.single k (1 : R) : Fin (C.1.rank (-2 + 1)) → R) t))
                        (finCongr (hqrank (-2) (by omega) (by omega)) j)
                    rw [dF_comp_algebraMap, dF_comp_algebraMap]
                    ext j
                    simp only [Q, dif_neg (by omega : (-2 : ℤ) ≠ -1), dif_pos (by omega : (-2 : ℤ) < -1),
                      LinearMap.coe_mk, AddHom.coe_mk]
                    congr 2
                  exact LinearMap.congr_fun hlin w
                let w : Fin (C.1.rank (-2 + 1)) → FractionRing R :=
                  fun i => v (finCongr (hqrank (-2 + 1) (by omega) (by omega)).symm i)
                have hw_ker : w ∈ LinearMap.ker (dF C.1 (-2)) := by
                  rw [LinearMap.mem_ker]
                  ext j
                  have h1 := congr_fun (hQ2 w) (finCongr (hqrank (-2) (by omega) (by omega)).symm j)
                  have hwv : (fun i => w (finCongr (hqrank (-2 + 1) (by omega) (by omega)) i)) = v := by
                    ext i; simp only [w]; congr 1
                  rw [hwv, hv] at h1
                  have hjj : finCongr (hqrank (-2) (by omega) (by omega))
                      (finCongr (hqrank (-2) (by omega) (by omega)).symm j) = j := by apply Fin.ext; rfl
                  rw [hjj] at h1
                  exact h1.symm
                rw [← hexF (-2)] at hw_ker
                obtain ⟨u, hu⟩ := hw_ker
                obtain ⟨⟨x, y⟩, hxy⟩ := hcomb_bij.2 u
                refine ⟨-y, ?_⟩
                change dF Q (-1) (-y) = v
                rw [hQ_dFm1, map_neg, map_neg, neg_neg]
                have hc0 : dF C.1 (-1) (dF C.1 0 x) = 0 := by
                  let x' : Fin (C.1.rank (-1 + 1 + 1)) → FractionRing R := x
                  exact LinearMap.congr_fun (dF_comp C.1 (-1)) x'
                have hu0 : dF C.1 (-1) u = w := hu
                have hu' : dF C.1 (-1) (inclJF y) = w := by
                  have h1 := congr_arg (dF C.1 (-1)) hxy
                  change dF C.1 (-1) (dF C.1 0 x + inclJF y) = dF C.1 (-1) u at h1
                  rw [map_add, hc0, zero_add, hu0] at h1
                  exact h1
                ext i
                have := congr_fun hu' (finCongr (hqrank (-2 + 1) (by omega) (by omega)) i)
                simpa [w] using this
            · -- n < -2: Q agrees with C.1 in degrees n + 2, n + 1, n
              have hlt : n < -2 := by omega
              have hQn : ∀ (k : ℤ) (hk : k < -1) (w : Fin (C.1.rank (k + 1)) → FractionRing R),
                  dF Q k (fun i => w (finCongr (hqrank (k + 1) (by omega) (by omega)) i)) =
                  fun j => dF C.1 k w (finCongr (hqrank k (by omega) (by omega)) j) := by
                intro k hk w
                have hlin : (dF Q k).comp (LinearEquiv.funCongrLeft (FractionRing R) (FractionRing R)
                      (finCongr (hqrank (k + 1) (by omega) (by omega)))).toLinearMap =
                    (LinearEquiv.funCongrLeft (FractionRing R) (FractionRing R)
                      (finCongr (hqrank k (by omega) (by omega)))).toLinearMap.comp (dF C.1 k) := by
                  apply (Pi.basisFun (FractionRing R) (Fin (C.1.rank (k + 1)))).ext
                  intro idx0
                  have h1 : (Pi.basisFun (FractionRing R) (Fin (C.1.rank (k + 1)))) idx0 =
                      fun t => algebraMap R (FractionRing R) ((Pi.single idx0 (1 : R) : Fin (C.1.rank (k + 1)) → R) t) := by
                    ext t; simp [Pi.basisFun_apply, Pi.single_apply]
                  rw [h1]
                  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
                  change dF Q k (fun i => algebraMap R (FractionRing R)
                      ((Pi.single idx0 (1 : R) : Fin (C.1.rank (k + 1)) → R)
                        (finCongr (hqrank (k + 1) (by omega) (by omega)) i))) =
                    fun j => dF C.1 k (fun t => algebraMap R (FractionRing R)
                      ((Pi.single idx0 (1 : R) : Fin (C.1.rank (k + 1)) → R) t))
                      (finCongr (hqrank k (by omega) (by omega)) j)
                  rw [dF_comp_algebraMap, dF_comp_algebraMap]
                  ext j
                  simp only [Q, dif_neg (by omega : k ≠ -1), dif_pos hk,
                    LinearMap.coe_mk, AddHom.coe_mk]
                  congr 2
                exact LinearMap.congr_fun hlin w
              constructor
              · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun (dF_comp Q n) u
              · intro hv
                let w : Fin (C.1.rank (n + 1)) → FractionRing R :=
                  fun i => v (finCongr (hqrank (n + 1) (by omega) (by omega)).symm i)
                have hw_ker : w ∈ LinearMap.ker (dF C.1 n) := by
                  rw [LinearMap.mem_ker]
                  ext j
                  have h1 := congr_fun (hQn n (by omega) w)
                    (finCongr (hqrank n (by omega) (by omega)).symm j)
                  have hwv : (fun i => w (finCongr (hqrank (n + 1) (by omega) (by omega)) i)) = v := by
                    ext i; simp only [w]; congr 1
                  rw [hwv, hv] at h1
                  have hjj : finCongr (hqrank n (by omega) (by omega))
                      (finCongr (hqrank n (by omega) (by omega)).symm j) = j := by
                    apply Fin.ext; rfl
                  rw [hjj] at h1
                  exact h1.symm
                rw [← hexF n] at hw_ker
                obtain ⟨u, hu⟩ := hw_ker
                refine ⟨fun i => u (finCongr (hqrank (n + 1 + 1) (by omega) (by omega)) i), ?_⟩
                rw [hQn (n + 1) (by omega) u, hu]
                ext i; simp only [w]; congr 1
      -- Build ShortExactSeq Q M' C2!
      have hsesQMC : ShortExactSeq Q M' C2 :=
        { i :=
            { f := fun n =>
                if h1 : n = 1 then 0
                else if h0 : n = 0 then
                  h0.symm ▸ ((splitVec R (C.1.rank 0) m).symm.toLinearMap.comp
                    (LinearMap.inr R (Fin (C.1.rank 0) → R) (Fin m → R)))
                else
                  { toFun := fun v =>
                      (splitVec R (C.1.rank n) (elemJ.rank n)).symm
                        (fun i => v (finCongr (hqrank n h1 h0).symm i), 0)
                    map_add' := fun v w => by
                      apply (splitVec R (C.1.rank n) (elemJ.rank n)).injective
                      change splitVec R (C.1.rank n) (elemJ.rank n)
                          ((splitVec R (C.1.rank n) (elemJ.rank n)).symm (fun i => (v + w) (finCongr (hqrank n h1 h0).symm i), 0)) =
                        splitVec R (C.1.rank n) (elemJ.rank n)
                          ((splitVec R (C.1.rank n) (elemJ.rank n)).symm (fun i => v (finCongr (hqrank n h1 h0).symm i), 0) +
                           (splitVec R (C.1.rank n) (elemJ.rank n)).symm (fun i => w (finCongr (hqrank n h1 h0).symm i), 0))
                      rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply,
                        LinearEquiv.apply_symm_apply]
                      ext j
                      · rfl
                      · simp
                    map_smul' := fun c v => by
                      apply (splitVec R (C.1.rank n) (elemJ.rank n)).injective
                      change splitVec R (C.1.rank n) (elemJ.rank n)
                          ((splitVec R (C.1.rank n) (elemJ.rank n)).symm (fun i => (c • v) (finCongr (hqrank n h1 h0).symm i), 0)) =
                        splitVec R (C.1.rank n) (elemJ.rank n)
                          (c • (splitVec R (C.1.rank n) (elemJ.rank n)).symm (fun i => v (finCongr (hqrank n h1 h0).symm i), 0))
                      rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply]
                      ext j
                      · rfl
                      · simp }
              comm := fun n => by
                by_cases h0 : n = 0
                · subst h0
                  apply LinearMap.ext; intro v
                  have hr : Q.rank (0 + 1) = 0 := rfl
                  have hsub : Subsingleton (Fin (Q.rank (0 + 1)) → R) := by rw [hr]; infer_instance
                  rw [Subsingleton.elim v 0, map_zero, map_zero]
                · by_cases hm1 : n = -1
                  · subst hm1
                    apply LinearMap.ext; intro y
                    apply (splitVec R (C.1.rank (-1)) 0).injective
                    change splitVec R (C.1.rank (-1)) 0 ((splitVec R (C.1.rank (-1)) 0).symm
                      (C.1.d (-1) ((splitVec R (C.1.rank 0) m ((splitVec R (C.1.rank 0) m).symm (0, y))).1 -
                        inclJ (splitVec R (C.1.rank 0) m ((splitVec R (C.1.rank 0) m).symm (0, y))).2), 0)) =
                      splitVec R (C.1.rank (-1)) 0 ((splitVec R (C.1.rank (-1)) 0).symm
                        (-(C.1.d (-1) (inclJ y)), 0))
                    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
                      LinearEquiv.apply_symm_apply, zero_sub, map_neg]
                  · by_cases hlt : n < -1
                    · apply LinearMap.ext; intro v
                      have hn1 : n ≠ 1 := by omega
                      have hn1' : n + 1 ≠ 1 := by omega
                      have hn0' : n + 1 ≠ 0 := by omega
                      have hdM : M'.d n = (directSum C.1 elemJ).d n := by
                        change (if h : n = 0 then _ else if h' : n = -1 then _ else (directSum C.1 elemJ).d n) = _
                        rw [dif_neg h0, dif_neg hm1]
                      rw [LinearMap.comp_apply, LinearMap.comp_apply, hdM]
                      apply (splitVec R (C.1.rank n) (elemJ.rank n)).injective
                      simp only [dif_neg hn1, dif_neg h0, dif_neg hn1', dif_neg hn0',
                        LinearMap.coe_mk, AddHom.coe_mk]
                      change splitVec R (C.1.rank n) (elemJ.rank n) ((splitVec R (C.1.rank n) (elemJ.rank n)).symm
                        (C.1.d n (splitVec R (C.1.rank (n + 1)) (elemJ.rank (n + 1))
                          ((splitVec R (C.1.rank (n + 1)) (elemJ.rank (n + 1))).symm (_, 0))).1,
                         elemJ.d n (splitVec R (C.1.rank (n + 1)) (elemJ.rank (n + 1))
                          ((splitVec R (C.1.rank (n + 1)) (elemJ.rank (n + 1))).symm (_, 0))).2)) =
                        splitVec R (C.1.rank n) (elemJ.rank n) ((splitVec R (C.1.rank n) (elemJ.rank n)).symm (_, 0))
                      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
                        LinearEquiv.apply_symm_apply, map_zero]
                      congr 1; ext j
                      simp only [Q, dif_neg hm1, dif_pos hlt, LinearMap.coe_mk, AddHom.coe_mk]
                      congr 1
                    · -- n ≥ 1: both M'.rank n = 0 or M'.rank (n+1) = 0
                      apply LinearMap.ext; intro v
                      have hr : Q.rank (n + 1) = 0 := by
                        have h1 : n + 1 ≠ 1 := by omega
                        have h2 : n + 1 ≠ 0 := by omega
                        simp [Q, h1, h2, hsup (n + 1) (by omega)]
                      have hsub : Subsingleton (Fin (Q.rank (n + 1)) → R) := by rw [hr]; infer_instance
                      rw [Subsingleton.elim v 0, map_zero, map_zero] }
          p :=
            { f := fun n =>
                if h1 : n = 1 then h1.symm ▸ LinearMap.id
                else if h0 : n = 0 then
                  h0.symm ▸ ((LinearMap.fst R (Fin (C.1.rank 0) → R) (Fin m → R)).comp
                    (splitVec R (C.1.rank 0) m).toLinearMap)
                else 0
              comm := fun n => by
                by_cases h0 : n = 0
                · subst h0
                  apply LinearMap.ext; intro v
                  change C.1.d 0 (splitVec R (C.1.rank 1) m v).1 + inclJ (splitVec R (C.1.rank 1) m v).2 =
                    (splitVec R (C.1.rank 0) m ((splitVec R (C.1.rank 0) m).symm
                      (C.1.d 0 (splitVec R (C.1.rank 1) m v).1 + inclJ (splitVec R (C.1.rank 1) m v).2,
                       (splitVec R (C.1.rank 1) m v).2))).1
                  rw [LinearEquiv.apply_symm_apply]
                · apply LinearMap.ext; intro v
                  by_cases h1 : n = 1
                  · subst h1
                    have hr2' : M'.rank (1 + 1) = 0 := by
                      change C.1.rank (0 + 1 + 1) + elemJ.rank (1 + 1) = 0
                      rw [hr2]; simp [elemJ, matComplex]
                    have hsub : Subsingleton (Fin (M'.rank (1 + 1)) → R) := by rw [hr2']; infer_instance
                    rw [Subsingleton.elim v 0, map_zero, map_zero]
                  · have hrC2 : C2.rank n = 0 := by simp [C2, h1, h0]
                    have hsub : Subsingleton (Fin (C2.rank n) → R) := by rw [hrC2]; infer_instance
                    exact Subsingleton.elim _ _ }
          inj := fun n => by
            by_cases h1 : n = 1
            · subst h1
              have hsub : Subsingleton (Fin (Q.rank 1) → R) := by change Subsingleton (Fin 0 → R); infer_instance
              intro x y _; exact Subsingleton.elim x y
            · by_cases h0 : n = 0
              · subst h0
                intro x y hxy
                let x' : Fin m → R := x
                let y' : Fin m → R := y
                have h1' : (splitVec R (C.1.rank 0) m).symm (0, x') = (splitVec R (C.1.rank 0) m).symm (0, y') := hxy
                have h2 := congr_arg (splitVec R (C.1.rank 0) m) h1'
                rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
                exact congr_arg Prod.snd h2
              · intro x y hxy
                have h2 : splitVec R (C.1.rank n) (elemJ.rank n)
                    ((splitVec R (C.1.rank n) (elemJ.rank n)).symm (fun i => x (finCongr (hqrank n h1 h0).symm i), 0)) =
                  splitVec R (C.1.rank n) (elemJ.rank n)
                    ((splitVec R (C.1.rank n) (elemJ.rank n)).symm (fun i => y (finCongr (hqrank n h1 h0).symm i), 0)) := by
                  have hxy' : (splitVec R (C.1.rank n) (elemJ.rank n)).symm (fun i => x (finCongr (hqrank n h1 h0).symm i), 0) =
                      (splitVec R (C.1.rank n) (elemJ.rank n)).symm (fun i => y (finCongr (hqrank n h1 h0).symm i), 0) := by
                    dsimp only at hxy; rw [dif_neg h1, dif_neg h0] at hxy; exact hxy
                  exact congr_arg (splitVec R (C.1.rank n) (elemJ.rank n)) hxy'
                rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
                have hfst := congr_arg Prod.fst h2
                ext i
                have hi := congr_fun hfst (finCongr (hqrank n h1 h0) i)
                have hc : finCongr (hqrank n h1 h0).symm (finCongr (hqrank n h1 h0) i) = i := by
                  apply Fin.ext; rfl
                exact hc ▸ hi
          surj := fun n => by
            by_cases h1 : n = 1
            · subst h1; intro y; exact ⟨y, rfl⟩
            · by_cases h0 : n = 0
              · subst h0
                intro y
                let y' : Fin (C.1.rank 0) → R := y
                refine ⟨(splitVec R (C.1.rank 0) m).symm (y', 0), ?_⟩
                change (splitVec R (C.1.rank 0) m ((splitVec R (C.1.rank 0) m).symm (y', 0))).1 = y'
                rw [LinearEquiv.apply_symm_apply]
              · have hr : C2.rank n = 0 := by simp [C2, h1, h0]
                have hsub : Subsingleton (Fin (C2.rank n) → R) := by rw [hr]; infer_instance
                intro y; exact ⟨0, Subsingleton.elim _ _⟩
          exact := fun n => by
            by_cases h1 : n = 1
            · subst h1
              ext w
              change (∃ x : Fin (Q.rank 1) → R, (0 : (Fin (Q.rank 1) → R) →ₗ[R] Fin (M'.rank 1) → R) x = w) ↔
                (LinearMap.id : (Fin (M'.rank 1) → R) →ₗ[R] Fin (C2.rank 1) → R) w = 0
              simp [eq_comm]
            · by_cases h0 : n = 0
              · subst h0
                ext w
                change (∃ y : Fin m → R, (splitVec R (C.1.rank 0) m).symm (0, y) = w) ↔
                  (splitVec R (C.1.rank 0) m w).1 = 0
                constructor
                · rintro ⟨y, rfl⟩; rw [LinearEquiv.apply_symm_apply]
                · intro hw
                  refine ⟨(splitVec R (C.1.rank 0) m w).2, ?_⟩
                  apply (splitVec R (C.1.rank 0) m).injective
                  rw [LinearEquiv.apply_symm_apply]; ext j
                  · simp [hw]
                  · rfl
              · have hrE : elemJ.rank n = 0 := by simp [elemJ, matComplex, h0, h1]
                have hrC2 : C2.rank n = 0 := by simp [C2, h1, h0]
                have hsubC2 : Subsingleton (Fin (C2.rank n) → R) := by rw [hrC2]; infer_instance
                ext w
                simp only [LinearMap.mem_range, LinearMap.mem_ker, dif_neg h1, dif_neg h0,
                  LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, iff_true]
                refine ⟨fun i => (splitVec R (C.1.rank n) (elemJ.rank n) w).1 (finCongr (by simp [Q, h1, h0]) i), ?_⟩
                apply (splitVec R (C.1.rank n) (elemJ.rank n)).injective
                change splitVec R (C.1.rank n) (elemJ.rank n)
                    ((splitVec R (C.1.rank n) (elemJ.rank n)).symm
                      (fun i => (splitVec R (C.1.rank n) (elemJ.rank n) w).1
                        (finCongr (hqrank n h1 h0) (finCongr (hqrank n h1 h0).symm i)), 0)) =
                  splitVec R (C.1.rank n) (elemJ.rank n) w
                rw [LinearEquiv.apply_symm_apply]
                ext j
                · congr 1
                · have hsubE : Subsingleton (Fin (elemJ.rank n) → R) := by rw [hrE]; infer_instance
                  exact congr_fun (Subsingleton.elim _ _) j }
      -- Combine everything!
      have hDS_fl : (directSum C.1 elemJ).HasFinLen :=
        hasFinLen_of_isExactOverF hdim (isExactOverF_directSum hexF (isExactOverF_of_hasFinLen hdim helemJ_fl))
      have hM'_fl : M'.HasFinLen :=
        hasFinLen_of_isExactOverF hdim
          (isExactOverF_of_iso hIsoM' (isExactOverF_directSum hexF (isExactOverF_of_hasFinLen hdim helemJ_fl)))
      have hC2_fl : C2.HasFinLen := hasFinLen_of_isExactOverF hdim hC2_exF
      have hQ_fl : Q.HasFinLen := hasFinLen_of_isExactOverF hdim hQ_exF
      have h1 := classOf_eq_add_of_ses (C' := C) (C := ⟨directSum C.1 elemJ, hDS_fl⟩)
        (C'' := ⟨elemJ, helemJ_fl⟩) (sesDirectSum C.1 elemJ)
      rw [classOf_eq_zero_of_exact (C := ⟨elemJ, helemJ_fl⟩) helemJ_exact, add_zero] at h1
      have h2 := classOf_eq_of_iso (C := ⟨directSum C.1 elemJ, hDS_fl⟩) (D := ⟨M', hM'_fl⟩) hIsoM'
      have h3 := classOf_eq_add_of_ses (C' := ⟨Q, hQ_fl⟩) (C := ⟨M', hM'_fl⟩)
        (C'' := ⟨C2, hC2_fl⟩) hsesQMC
      have hCeq : classOf C = classOf ⟨Q, hQ_fl⟩ + classOf ⟨C2, hC2_fl⟩ := by
        rw [← h1, h2, h3]
      rw [hCeq]
      apply AddSubgroup.add_mem
      · -- Shift Q up by 1 so it's supported in [1 - (w + 1), 1] and apply IH!
        have hsQ : (shift Q).HasFinLen := hasFinLen_shift hdim hQ_fl
        have hsupQ : SupportIn (shift Q) (1 - (w + 1)) 1 := by
          intro n hn
          change Q.rank (n - 1) = 0
          by_cases h1 : n - 1 = 1
          · simp [Q, h1]
          · by_cases h0 : n - 1 = 0
            · omega
            · simp [Q, h1, h0, hsup (n - 1) (by omega)]
        have hmemQ := ih ⟨shift Q, hsQ⟩ hsupQ
        rw [classOf_shift hdim ⟨Q, hQ_fl⟩] at hmemQ
        simpa using AddSubgroup.neg_mem _ hmemQ
      · exact classOf_mem_PhiRange_of_support01 hdim ⟨C2, hC2_fl⟩ (fun n hn => by
          have h1 : n ≠ 1 := by omega
          have h0 : n ≠ 0 := by omega
          simp [C2, h1, h0])

lemma Phi_surjective [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) : Function.Surjective (Phi hdim) := by
  -- Every generator classOf C is in PhiRange hdim
  have hgen : ∀ C : FinLenComplex R, classOf C ∈ PhiRange hdim := by
    intro C
    rcases C.1.bounded with ⟨a, b, hbd⟩
    obtain ⟨D, hr, hiff⟩ := shift_shift_mem_PhiRange hdim C (1 - b)
    rw [← hiff]
    let w : ℕ := (b - a).toNat
    have hsupD : SupportIn D.1 (1 - w) 1 := by
      intro n hn
      rw [hr n]
      exact hbd (n - (1 - b)) (by omega)
    exact classOf_mem_PhiRange_of_support_top1 hdim w D hsupD
  intro z
  change z ∈ PhiRange hdim
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    induction x using FreeAbelianGroup.induction_on with
    | zero => exact AddSubgroup.zero_mem _
    | of C => exact hgen C
    | neg C _ =>
      change -classOf C ∈ PhiRange hdim
      exact AddSubgroup.neg_mem _ (hgen C)
    | add x y hx hy =>
      change QuotientAddGroup.mk x + QuotientAddGroup.mk y ∈ PhiRange hdim
      exact AddSubgroup.add_mem _ hx hy

end Section4

section Section5

variable {R : Type} [CommRing R]

local instance (priority := high) [IsDomain R] :
    CommGroup ((FractionRing R)ˣ ⧸ unitSubgroup R) :=
  QuotientGroup.Quotient.commGroup (unitSubgroup R)

-- Section 5: Injectivity of Phi via Reidemeister determinant
-- =========================================================================

-- 5.1. Direct summand of Fin m -> R over a local ring is free of finite rank
lemma free_of_direct_summand_local [IsLocalRing R]
    {P : Type} [AddCommGroup P] [Module R P] {m : ℕ}
    (i : P →ₗ[R] (Fin m → R)) (r : (Fin m → R) →ₗ[R] P)
    (hri : r.comp i = LinearMap.id) :
    ∃ d : ℕ, Nonempty ((Fin d → R) ≃ₗ[R] P) := by
  have hr_surj : Function.Surjective r := fun y => ⟨i y, LinearMap.congr_fun hri y⟩
  have hP_fin : Module.Finite R P := Module.Finite.of_surjective r hr_surj
  let mI : Ideal R := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let M : Submodule R P := mI • (⊤ : Submodule R P)
  let Q := P ⧸ M
  have hM_ann : ∀ (a : R), a ∈ mI → ∀ (q : Q), a • q = 0 := by
    intro a ha q
    induction q using Submodule.Quotient.induction_on with
    | _ p =>
      change Submodule.Quotient.mk (a • p) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul ha trivial
  let _ : Module k Q :=
    { smul := fun c q => Quotient.liftOn' c (fun a => a • q) (fun a b hab => by
        have hsub : a - b ∈ mI := by
          have h1 : (Ideal.Quotient.mk mI a) = (Ideal.Quotient.mk mI b) := Quotient.sound' hab
          exact Ideal.Quotient.eq.mp h1
        have h0 := hM_ann (a - b) hsub q
        rw [sub_smul, sub_eq_zero] at h0
        exact h0)
      one_smul := fun q => one_smul R q
      mul_smul := fun c1 c2 q => by
        induction c1 using Quotient.inductionOn' with | _ a =>
        induction c2 using Quotient.inductionOn' with | _ b =>
        exact mul_smul a b q
      smul_zero := fun c => by
        induction c using Quotient.inductionOn' with | _ a =>
        exact smul_zero a
      smul_add := fun c q1 q2 => by
        induction c using Quotient.inductionOn' with | _ a =>
        exact smul_add a q1 q2
      add_smul := fun c1 c2 q => by
        induction c1 using Quotient.inductionOn' with | _ a =>
        induction c2 using Quotient.inductionOn' with | _ b =>
        exact add_smul a b q
      zero_smul := fun q => zero_smul R q }
  have hsmul_mk : ∀ (a : R) (q : Q), (IsLocalRing.residue R a) • q = a • q := fun _ _ => rfl
  have hQ_fin_R : Module.Finite R Q := Module.Finite.of_surjective M.mkQ M.mkQ_surjective
  have hQ_fin_k : Module.Finite k Q := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := Q)
    refine ⟨⟨S, ?_⟩⟩
    rw [eq_top_iff]
    intro q _
    have hq : q ∈ Submodule.span R (S : Set Q) := by rw [hS]; trivial
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span k (S : Set Q)) ?_ ?_ ?_ ?_ hq
    · intro x hx; exact Submodule.subset_span hx
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have : a • x = (IsLocalRing.residue R a) • x := rfl
      rw [this]
      exact Submodule.smul_mem _ _ hx
  let d := Module.finrank k Q
  let b : Module.Basis (Fin d) k Q := Module.finBasis k Q
  have hlift : ∀ j : Fin d, ∃ x : P, M.mkQ x = b j := fun j => M.mkQ_surjective (b j)
  choose x hx using hlift
  let f : (Fin d → R) →ₗ[R] P :=
    { toFun := fun v => ∑ j, v j • x j
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, mul_smul] }
  have hf_surj : Function.Surjective f := by
    let N : Submodule R P := LinearMap.range f
    have htop : (⊤ : Submodule R P) ≤ N ⊔ mI • (⊤ : Submodule R P) := by
      intro p _
      let c := b.repr (M.mkQ p)
      have hlift_c : ∀ j : Fin d, ∃ a : R, IsLocalRing.residue R a = c j :=
        fun j => Ideal.Quotient.mk_surjective (c j)
      choose v hv using hlift_c
      have hmk : M.mkQ (p - f v) = 0 := by
        rw [map_sub, sub_eq_zero]
        have h1 : M.mkQ (f v) = ∑ j, (c j) • b j := by
          simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hx]
          apply Finset.sum_congr rfl; intro j _
          rw [← hv j, hsmul_mk]
        rw [h1]
        have hsr := (b.sum_repr (M.mkQ p)).symm
        simpa [c, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hsr
      have hmemM : p - f v ∈ M := (Submodule.Quotient.mk_eq_zero M).mp hmk
      have hp : p = f v + (p - f v) := by abel
      rw [hp]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ hmemM
    have hfg : (⊤ : Submodule R P).FG := Module.Finite.fg_top
    have hjac : mI ≤ Ideal.jacobson (⊥ : Ideal R) := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hNtop : N = ⊤ := by
      rw [eq_top_iff]
      exact Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac htop
    intro p
    have : p ∈ N := by rw [hNtop]; trivial
    exact this
  have hlift_e : ∀ t : Fin m, ∃ w : Fin d → R, f w = r (Pi.single t (1 : R)) :=
    fun t => hf_surj (r (Pi.single t 1))
  choose w hw using hlift_e
  let g : (Fin m → R) →ₗ[R] (Fin d → R) :=
    { toFun := fun u => ∑ t, u t • w t
      map_add' := fun u1 u2 => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum, mul_smul] }
  have hfg_eq : f.comp g = r := by
    apply (Pi.basisFun R (Fin m)).ext
    intro t
    have h1 : (Pi.basisFun R (Fin m)) t = Pi.single t (1 : R) := Pi.basisFun_apply R (Fin m) t
    rw [LinearMap.comp_apply, h1]
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hw]
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ hne; simp [Pi.single_eq_of_ne hne]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  let s : P →ₗ[R] (Fin d → R) := g.comp i
  have hfs : f.comp s = LinearMap.id := by
    dsimp only [s]; rw [← LinearMap.comp_assoc, hfg_eq, hri]
  let K : Submodule R (Fin d → R) := LinearMap.ker f
  let π : (Fin d → R) →ₗ[R] K :=
    { toFun := fun u => ⟨u - s (f u), by
        rw [LinearMap.mem_ker, map_sub]
        have : f (s (f u)) = f u := LinearMap.congr_fun hfs (f u)
        rw [this, sub_self]⟩
      map_add' := fun u1 u2 => by ext j; simp [map_add]; abel
      map_smul' := fun c u => by ext j; simp [map_smul, smul_sub] }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    ext j
    have hfu : f u = 0 := hu
    simp [π, hfu]
  have hK_fin : Module.Finite R K := Module.Finite.of_surjective π hπ_surj
  have hK_le : (⊤ : Submodule R K) ≤ mI • (⊤ : Submodule R K) := by
    rintro ⟨u, hu⟩ _
    have hu_mem : ∀ j : Fin d, u j ∈ mI := by
      have hfu : f u = 0 := hu
      have hq0 : ∑ j : Fin d, (IsLocalRing.residue R (u j)) • b j = 0 := by
        have h1 := congr_arg M.mkQ hfu
        rw [map_zero] at h1
        simpa [f, map_sum, map_smul, hx, hsmul_mk] using h1
      have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun j => IsLocalRing.residue R (u j)) hq0
      intro j
      exact Ideal.Quotient.eq_zero_iff_mem.mp (h0 j)
    have hdecomp : (⟨u, hu⟩ : K) = ∑ j : Fin d, u j • π (Pi.single j (1 : R)) := by
      have hu_eq : u = ∑ j : Fin d, u j • (Pi.single j (1 : R) : Fin d → R) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hπu : π u = ⟨u, hu⟩ := by
        ext j; have hfu : f u = 0 := hu; simp [π, hfu]
      rw [← hπu]
      conv_lhs => rw [hu_eq]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro j _; rw [map_smul]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hu_mem j) trivial
  have hjac : mI ≤ Ideal.jacobson (⊥ : Ideal R) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hK_bot : (⊤ : Submodule R K) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot mI (⊤ : Submodule R K) Module.Finite.fg_top hK_le hjac
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hmem : (⟨u, hu⟩ : K) ∈ (⊥ : Submodule R K) := by rw [← hK_bot]; trivial
    exact congr_arg Subtype.val ((Submodule.mem_bot R).mp hmem)
  exact ⟨d, ⟨LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩⟩⟩

-- 5.2. Determinant modulo unitSubgroup R
lemma linearEquiv_det_isUnit {S : Type} [CommRing S] {m : ℕ}
    (e : (Fin m → S) ≃ₗ[S] (Fin m → S)) : IsUnit (LinearMap.det e.toLinearMap) := by
  have h : LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hc : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro v; exact e.apply_symm_apply v
    rw [hc, LinearMap.det_id]
  exact isUnit_iff_exists_inv.mpr ⟨LinearMap.det e.symm.toLinearMap, h⟩

noncomputable def detMod [IsDomain R] {m n : ℕ}
    (φ : (Fin m → FractionRing R) ≃ₗ[FractionRing R] (Fin n → FractionRing R)) :
    (FractionRing R)ˣ ⧸ unitSubgroup R :=
  let hmn : m = n := by
    have h := φ.finrank_eq
    simpa [Module.finrank_fin_fun] using h
  let ψ : (Fin m → FractionRing R) ≃ₗ[FractionRing R] (Fin m → FractionRing R) :=
    φ.trans (LinearEquiv.funCongrLeft (FractionRing R) (FractionRing R) (finCongr hmn))
  have hne : LinearMap.det ψ.toLinearMap ≠ 0 :=
    isUnit_iff_ne_zero.mp (linearEquiv_det_isUnit ψ)
  QuotientGroup.mk (Units.mk0 (LinearMap.det ψ.toLinearMap) hne)

lemma detMod_eq_of_eq [IsDomain R] {m : ℕ}
    (φ : (Fin m → FractionRing R) ≃ₗ[FractionRing R] (Fin m → FractionRing R)) :
    detMod (R := R) φ =
      QuotientGroup.mk (Units.mk0 (LinearMap.det φ.toLinearMap)
        (isUnit_iff_ne_zero.mp (linearEquiv_det_isUnit φ))) := by
  unfold detMod
  congr 1

lemma detMod_eq_one_of_zero [IsDomain R]
    (φ : (Fin 0 → FractionRing R) ≃ₗ[FractionRing R] (Fin 0 → FractionRing R)) :
    detMod (R := R) φ = 1 := by
  rw [detMod_eq_of_eq]
  have hφ : φ.toLinearMap = LinearMap.id := by apply LinearMap.ext; intro v; ext i; exact Fin.elim0 i
  have h1 : Units.mk0 (LinearMap.det φ.toLinearMap) (isUnit_iff_ne_zero.mp (linearEquiv_det_isUnit φ)) = 1 := by
    ext; simp [hφ]
  rw [h1, QuotientGroup.mk_one]

lemma detMod_trans [IsDomain R] {m n k : ℕ}
    (φ : (Fin m → FractionRing R) ≃ₗ[FractionRing R] (Fin n → FractionRing R))
    (ψ : (Fin n → FractionRing R) ≃ₗ[FractionRing R] (Fin k → FractionRing R)) :
    detMod (R := R) (φ.trans ψ) = detMod (R := R) φ * detMod (R := R) ψ := by
  have hmn : m = n := by simpa [Module.finrank_fin_fun] using φ.finrank_eq
  have hnk : n = k := by simpa [Module.finrank_fin_fun] using ψ.finrank_eq
  subst hmn; subst hnk
  rw [detMod_eq_of_eq, detMod_eq_of_eq, detMod_eq_of_eq, ← QuotientGroup.mk_mul]
  congr 1; ext
  change LinearMap.det (ψ.toLinearMap.comp φ.toLinearMap) =
    LinearMap.det φ.toLinearMap * LinearMap.det ψ.toLinearMap
  rw [LinearMap.det_comp, mul_comm]

lemma detMod_refl [IsDomain R] (m : ℕ) :
    detMod (R := R) (LinearEquiv.refl (FractionRing R) (Fin m → FractionRing R)) = 1 := by
  rw [detMod_eq_of_eq]
  have h : Units.mk0 (LinearMap.det (LinearEquiv.refl (FractionRing R) (Fin m → FractionRing R)).toLinearMap)
      (isUnit_iff_ne_zero.mp (linearEquiv_det_isUnit _)) = 1 := by
    ext; simp
  rw [h, QuotientGroup.mk_one]

lemma detMod_symm [IsDomain R] {m n : ℕ}
    (φ : (Fin m → FractionRing R) ≃ₗ[FractionRing R] (Fin n → FractionRing R)) :
    detMod (R := R) φ.symm = (detMod (R := R) φ)⁻¹ := by
  have h := detMod_trans (R := R) φ φ.symm
  rw [LinearEquiv.self_trans_symm, detMod_refl] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma detMod_baseChange [IsDomain R] {m n : ℕ}
    (e : (Fin m → R) ≃ₗ[R] (Fin n → R))
    (φ : (Fin m → FractionRing R) ≃ₗ[FractionRing R] (Fin n → FractionRing R))
    (hφ : ∀ v : Fin m → R, φ (fun i => algebraMap R (FractionRing R) (v i)) =
      fun j => algebraMap R (FractionRing R) (e v j)) :
    detMod (R := R) φ = 1 := by
  have hmn : m = n := by simpa [Module.finrank_fin_fun] using φ.finrank_eq
  subst hmn
  rw [detMod_eq_of_eq, QuotientGroup.eq_one_iff]
  have hmat : LinearMap.toMatrix' φ.toLinearMap =
      (LinearMap.toMatrix' e.toLinearMap).map (algebraMap R (FractionRing R)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.map_apply, LinearMap.toMatrix'_apply]
    have h1 : (Pi.single j (1 : FractionRing R) : Fin m → FractionRing R) =
        fun t => algebraMap R (FractionRing R) ((Pi.single j (1 : R) : Fin m → R) t) := by
      ext t; simp [Pi.single_apply]
    change φ (Pi.single j 1) i = _
    rw [h1, hφ]; rfl
  have hdet : LinearMap.det φ.toLinearMap = algebraMap R (FractionRing R) (LinearMap.det e.toLinearMap) := by
    rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix', hmat]
    change (RingHom.mapMatrix (algebraMap R (FractionRing R)) (LinearMap.toMatrix' e.toLinearMap)).det = _
    rw [← RingHom.map_det]
  have hu : IsUnit (LinearMap.det e.toLinearMap) := linearEquiv_det_isUnit e
  obtain ⟨uR, huR⟩ := hu
  refine ⟨uR, ?_⟩
  ext
  simp [Units.coe_map, hdet, huR]

lemma detMod_funCongrLeft [IsDomain R] {m n : ℕ} (e : Fin m ≃ Fin n) :
    detMod (R := R) (LinearEquiv.funCongrLeft (FractionRing R) (FractionRing R) e) = 1 :=
  detMod_baseChange (LinearEquiv.funCongrLeft R R e)
    (LinearEquiv.funCongrLeft (FractionRing R) (FractionRing R) e) (fun _ => rfl)

lemma detMod_blockUpper [IsDomain R] {m₁ m₂ n₁ n₂ : ℕ}
    (φ : (Fin (m₁ + m₂) → FractionRing R) ≃ₗ[FractionRing R] (Fin (n₁ + n₂) → FractionRing R))
    (φ₁ : (Fin m₁ → FractionRing R) ≃ₗ[FractionRing R] (Fin n₁ → FractionRing R))
    (φ₂ : (Fin m₂ → FractionRing R) ≃ₗ[FractionRing R] (Fin n₂ → FractionRing R))
    (h1 : ∀ x : Fin m₁ → FractionRing R,
      φ ((splitVec (FractionRing R) m₁ m₂).symm (x, 0)) =
        (splitVec (FractionRing R) n₁ n₂).symm (φ₁ x, 0))
    (h2 : ∀ y : Fin m₂ → FractionRing R,
      (splitVec (FractionRing R) n₁ n₂ (φ ((splitVec (FractionRing R) m₁ m₂).symm (0, y)))).2 = φ₂ y) :
    detMod (R := R) φ = detMod (R := R) φ₁ * detMod (R := R) φ₂ := by
  have hm1 : m₁ = n₁ := by simpa [Module.finrank_fin_fun] using φ₁.finrank_eq
  have hm2 : m₂ = n₂ := by simpa [Module.finrank_fin_fun] using φ₂.finrank_eq
  subst hm1; subst hm2
  rw [detMod_eq_of_eq, detMod_eq_of_eq, detMod_eq_of_eq, ← QuotientGroup.mk_mul]
  congr 1; ext
  simp only [Units.val_mul, Units.val_mk0]
  let F := FractionRing R
  let M : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) F := LinearMap.toMatrix' φ.toLinearMap
  let M1 : Matrix (Fin m₁) (Fin m₁) F := LinearMap.toMatrix' φ₁.toLinearMap
  let M2 : Matrix (Fin m₂) (Fin m₂) F := LinearMap.toMatrix' φ₂.toLinearMap
  let B : Matrix (Fin m₁) (Fin m₂) F := fun i j =>
    (splitVec F m₁ m₂ (φ ((splitVec F m₁ m₂).symm (0, Pi.single j 1)))).1 i
  have hblk : M.reindex finSumFinEquiv.symm finSumFinEquiv.symm = Matrix.fromBlocks M1 B 0 M2 := by
    ext s t
    cases s with
    | inl i =>
      cases t with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          M, M1, LinearMap.toMatrix'_apply]
        have heq : (Pi.single (Fin.castAdd m₂ j) (1 : F) : Fin (m₁ + m₂) → F) =
            (splitVec F m₁ m₂).symm (Pi.single j 1, 0) := by
          apply (splitVec F m₁ m₂).injective
          rw [LinearEquiv.apply_symm_apply]
          ext k
          · simp [splitVec, Pi.single_apply, Fin.castAdd_inj]
          · simp [splitVec, Pi.single_apply]
            intro h; have := congr_arg Fin.val h; simp at this; omega
        change φ (Pi.single (Fin.castAdd m₂ j) 1) (Fin.castAdd m₂ i) = φ₁ (Pi.single j 1) i
        rw [heq, h1]
        exact congr_fun (congr_arg Prod.fst ((splitVec F m₁ m₂).apply_symm_apply (φ₁ (Pi.single j 1), 0))) i
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
          M, B, LinearMap.toMatrix'_apply]
        have heq : (Pi.single (Fin.natAdd m₁ j) (1 : F) : Fin (m₁ + m₂) → F) =
            (splitVec F m₁ m₂).symm (0, Pi.single j 1) := by
          apply (splitVec F m₁ m₂).injective
          rw [LinearEquiv.apply_symm_apply]
          ext k
          · simp [splitVec, Pi.single_apply]
            intro h; have := congr_arg Fin.val h; simp at this; omega
          · simp [splitVec, Pi.single_apply]
        change φ (Pi.single (Fin.natAdd m₁ j) 1) (Fin.castAdd m₂ i) = _
        rw [heq]; rfl
    | inr i =>
      cases t with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
          M, LinearMap.toMatrix'_apply, Matrix.zero_apply]
        have heq : (Pi.single (Fin.castAdd m₂ j) (1 : F) : Fin (m₁ + m₂) → F) =
            (splitVec F m₁ m₂).symm (Pi.single j 1, 0) := by
          apply (splitVec F m₁ m₂).injective
          rw [LinearEquiv.apply_symm_apply]
          ext k
          · simp [splitVec, Pi.single_apply, Fin.castAdd_inj]
          · simp [splitVec, Pi.single_apply]
            intro h; have := congr_arg Fin.val h; simp at this; omega
        change φ (Pi.single (Fin.castAdd m₂ j) 1) (Fin.natAdd m₁ i) = 0
        rw [heq, h1]
        exact congr_fun (congr_arg Prod.snd ((splitVec F m₁ m₂).apply_symm_apply (φ₁ (Pi.single j 1), 0))) i
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
          M, M2, LinearMap.toMatrix'_apply]
        have heq : (Pi.single (Fin.natAdd m₁ j) (1 : F) : Fin (m₁ + m₂) → F) =
            (splitVec F m₁ m₂).symm (0, Pi.single j 1) := by
          apply (splitVec F m₁ m₂).injective
          rw [LinearEquiv.apply_symm_apply]
          ext k
          · simp [splitVec, Pi.single_apply]
            intro h; have := congr_arg Fin.val h; simp at this; omega
          · simp [splitVec, Pi.single_apply]
        change φ (Pi.single (Fin.natAdd m₁ j) 1) (Fin.natAdd m₁ i) = φ₂ (Pi.single j 1) i
        rw [heq]
        exact congr_fun (h2 (Pi.single j 1)) i
  rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix']
  change M.det = M1.det * M2.det
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm M, hblk, Matrix.det_fromBlocks_zero₂₁]

-- 5.3. ExactChoice and Reidemeister torsion tau
structure ExactChoice [IsDomain R] (C : BoundedFreeComplex R) where
  k : ℤ → ℕ
  B : ∀ n : ℤ, (Fin (k n) → FractionRing R) ≃ₗ[FractionRing R] LinearMap.ker (dF C n)
  s : ∀ n : ℤ, (Fin (k n) → FractionRing R) →ₗ[FractionRing R]
        (Fin (C.rank (n + 1 + 1)) → FractionRing R)
  hs : ∀ (n : ℤ) (y : Fin (k n) → FractionRing R), dF C (n + 1) (s n y) = (B n y).1

lemma ExactChoice.exists [IsDomain R] {C : BoundedFreeComplex R} (hC : IsExactOverF C) :
    Nonempty (ExactChoice C) := by
  let F := FractionRing R
  let k : ℤ → ℕ := fun n => Module.finrank F (LinearMap.ker (dF C n))
  let B : ∀ n, (Fin (k n) → F) ≃ₗ[F] LinearMap.ker (dF C n) :=
    fun n => (Module.finBasis F (LinearMap.ker (dF C n))).equivFun.symm
  have hlift : ∀ (n : ℤ) (j : Fin (k n)),
      ∃ u : Fin (C.rank (n + 1 + 1)) → F, dF C (n + 1) u = (B n (Pi.single j 1)).1 := by
    intro n j
    have hmem : ((B n (Pi.single j 1)).1 : Fin (C.rank (n + 1)) → F) ∈ LinearMap.range (dF C (n + 1)) := by
      rw [hC n]; exact (B n (Pi.single j 1)).2
    exact hmem
  choose u hu using fun n => hlift n
  let s : ∀ n, (Fin (k n) → F) →ₗ[F] (Fin (C.rank (n + 1 + 1)) → F) :=
    fun n =>
      { toFun := fun y => ∑ j, y j • u n j
        map_add' := fun y1 y2 => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c y => by simp [Finset.smul_sum, mul_smul] }
  refine ⟨⟨k, B, s, fun n y => ?_⟩⟩
  have hlin : (dF C (n + 1)).comp (s n) = (LinearMap.ker (dF C n)).subtype.comp (B n).toLinearMap := by
    apply (Pi.basisFun F (Fin (k n))).ext; intro j
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.basisFun_apply]
    change dF C (n + 1) (∑ t, (Pi.single j (1 : F) : Fin (k n) → F) t • u n t) = (B n (Pi.single j 1)).1
    rw [Finset.sum_eq_single j]
    · simp [hu n j]
    · intro t _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact LinearMap.congr_fun hlin y

noncomputable def ExactChoice.L [IsDomain R] {C : BoundedFreeComplex R}
    (hC : IsExactOverF C) (E : ExactChoice C) (n : ℤ) :
    (Fin (E.k (n + 1) + E.k n) → FractionRing R) ≃ₗ[FractionRing R]
      (Fin (C.rank (n + 1 + 1)) → FractionRing R) :=
  let F := FractionRing R
  let f : (Fin (E.k (n + 1) + E.k n) → F) →ₗ[F] (Fin (C.rank (n + 1 + 1)) → F) :=
    { toFun := fun v =>
        let p := splitVec F (E.k (n + 1)) (E.k n) v
        (E.B (n + 1) p.1).1 + E.s n p.2
      map_add' := fun v w => by
        dsimp only; simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun c v => by
        dsimp only; simp only [RingHom.id_apply, map_smul, Prod.smul_fst, Prod.smul_snd,
          SetLike.val_smul, smul_add] }
  LinearEquiv.ofBijective f <| by
    constructor
    · intro v w hvw
      have hsub : f (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      set p := splitVec F (E.k (n + 1)) (E.k n) (v - w)
      have h0 : (E.B (n + 1) p.1).1 + E.s n p.2 = 0 := hsub
      have hd : dF C (n + 1) ((E.B (n + 1) p.1).1 + E.s n p.2) = 0 := by rw [h0, map_zero]
      rw [map_add, (E.B (n + 1) p.1).2, zero_add, E.hs n p.2] at hd
      have hp2 : p.2 = 0 := (E.B n).injective (by apply Subtype.ext; simpa using hd)
      rw [hp2, map_zero, add_zero] at h0
      have hp1 : p.1 = 0 := (E.B (n + 1)).injective (by apply Subtype.ext; simpa using h0)
      have hp0 : p = 0 := Prod.ext hp1 hp2
      exact sub_eq_zero.mp ((splitVec F (E.k (n + 1)) (E.k n)).injective (hp0.trans (map_zero _).symm))
    · intro w
      have hdw : dF C (n + 1) w ∈ LinearMap.ker (dF C n) := by
        rw [← hC n]; exact ⟨w, rfl⟩
      let y : Fin (E.k n) → F := (E.B n).symm ⟨dF C (n + 1) w, hdw⟩
      have hker : w - E.s n y ∈ LinearMap.ker (dF C (n + 1)) := by
        rw [LinearMap.mem_ker, map_sub, E.hs n y]
        have hBy : (E.B n y).1 = dF C (n + 1) w :=
          congr_arg Subtype.val ((E.B n).apply_symm_apply ⟨dF C (n + 1) w, hdw⟩)
        rw [hBy, sub_self]
      let x : Fin (E.k (n + 1)) → F := (E.B (n + 1)).symm ⟨w - E.s n y, hker⟩
      refine ⟨(splitVec F (E.k (n + 1)) (E.k n)).symm (x, y), ?_⟩
      change (E.B (n + 1) (splitVec F (E.k (n + 1)) (E.k n)
          ((splitVec F (E.k (n + 1)) (E.k n)).symm (x, y))).1).1 +
        E.s n (splitVec F (E.k (n + 1)) (E.k n)
          ((splitVec F (E.k (n + 1)) (E.k n)).symm (x, y))).2 = w
      rw [LinearEquiv.apply_symm_apply]
      have hBx : (E.B (n + 1) x).1 = w - E.s n y :=
        congr_arg Subtype.val ((E.B (n + 1)).apply_symm_apply ⟨w - E.s n y, hker⟩)
      rw [hBx, sub_add_cancel]

lemma ExactChoice.k_eq_zero_of_rank_zero [IsDomain R] {C : BoundedFreeComplex R}
    (E : ExactChoice C) {n : ℤ} (hr : C.rank (n + 1) = 0) : E.k n = 0 := by
  have hsub : Subsingleton (LinearMap.ker (dF C n)) := by
    have h1 : Subsingleton (Fin (C.rank (n + 1)) → FractionRing R) := by rw [hr]; infer_instance
    exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hfr : Module.finrank (FractionRing R) (LinearMap.ker (dF C n)) = 0 := Module.finrank_zero_of_subsingleton
  have h := (E.B n).finrank_eq
  simpa [Module.finrank_fin_fun, hfr] using h

def signZ (n : ℤ) : ℤ := if Even n then 1 else -1

lemma signZ_add_one (n : ℤ) : signZ (n + 1) = -signZ n := by
  unfold signZ
  by_cases h : Even n
  · have h1 : ¬Even (n + 1) := by rw [Int.even_add_one]; exact not_not.mpr h
    simp [h, h1]
  · have h1 : Even (n + 1) := by rw [Int.even_add_one]; exact h
    simp [h, h1]

noncomputable def tauWith [IsDomain R] {C : BoundedFreeComplex R} (hC : IsExactOverF C)
    (E : ExactChoice C) (p q : ℤ) : (FractionRing R)ˣ ⧸ unitSubgroup R :=
  ∏ n ∈ Finset.Icc p q, (detMod (R := R) (E.L hC n)) ^ signZ n

lemma prod_Icc_telescope {G : Type} [CommGroup G] (f : ℤ → G) (p q : ℤ) (hpq : p ≤ q) :
    (∏ n ∈ Finset.Icc p q, (f (n + 1) * f n) ^ signZ n) =
      (f (q + 1)) ^ signZ q * (f p) ^ signZ p := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, q = p + d := ⟨(q - p).toNat, by omega⟩
  subst hd
  induction d with
  | zero =>
    simp [mul_zpow]
  | succ d ih =>
    have hsplit : Finset.Icc p (p + ↑(d + 1)) = insert (p + (d + 1 : ℤ)) (Finset.Icc p (p + ↑d)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (p + (d + 1 : ℤ)) ∉ Finset.Icc p (p + ↑d) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert hnotmem, ih (by omega)]
    rw [mul_zpow]
    have hsign : signZ (p + (d + 1 : ℤ)) + signZ (p + (d : ℤ)) = 0 := by
      have h1 : p + (d + 1 : ℤ) = (p + (d : ℤ)) + 1 := by ring
      rw [h1, signZ_add_one]; ring
    have hcancel : (f (p + (d + 1 : ℤ))) ^ signZ (p + (d + 1 : ℤ)) *
        (f (p + (d : ℤ) + 1)) ^ signZ (p + (d : ℤ)) = 1 := by
      have heq : p + (d + 1 : ℤ) = p + (d : ℤ) + 1 := by ring
      rw [← heq, ← zpow_add, hsign, zpow_zero]
    have h1 : p + (d + 1 : ℤ) + 1 = p + ↑(d + 1) + 1 := by push_cast; ring
    have h2 : p + (d + 1 : ℤ) = p + ↑(d + 1) := by push_cast; ring
    calc (f (p + (d + 1 : ℤ) + 1)) ^ signZ (p + (d + 1 : ℤ)) *
            (f (p + (d + 1 : ℤ))) ^ signZ (p + (d + 1 : ℤ)) *
            ((f (p + ↑d + 1)) ^ signZ (p + ↑d) * (f p) ^ signZ p)
        = (f (p + (d + 1 : ℤ) + 1)) ^ signZ (p + (d + 1 : ℤ)) *
            ((f (p + (d + 1 : ℤ))) ^ signZ (p + (d + 1 : ℤ)) *
              (f (p + (d : ℤ) + 1)) ^ signZ (p + (d : ℤ))) *
            (f p) ^ signZ p := by group
      _ = (f (p + ↑(d + 1) + 1)) ^ signZ (p + ↑(d + 1)) * (f p) ^ signZ p := by
          rw [hcancel, mul_one, h1, h2]

lemma tauWith_eq_of_choice [IsDomain R] {C : BoundedFreeComplex R} (hC : IsExactOverF C)
    {a b p q : ℤ} (hsup : SupportIn C a b) (hp : p ≤ a - 2) (hq : b ≤ q) (hpq : p ≤ q)
    (E₁ E₂ : ExactChoice C) :
    tauWith hC E₁ p q = tauWith hC E₂ p q := by
  let F := FractionRing R
  let g : ∀ n, (Fin (E₁.k n) → F) ≃ₗ[F] (Fin (E₂.k n) → F) :=
    fun n => (E₁.B n).trans (E₂.B n).symm
  have hstep : ∀ n : ℤ,
      detMod (R := R) (E₁.L hC n) * (detMod (R := R) (E₂.L hC n))⁻¹ =
        detMod (R := R) (g (n + 1)) * detMod (R := R) (g n) := by
    intro n
    rw [← detMod_symm, ← detMod_trans]
    apply detMod_blockUpper ((E₁.L hC n).trans (E₂.L hC n).symm) (g (n + 1)) (g n)
    · intro x
      apply (E₂.L hC n).injective
      rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      change (E₁.B (n + 1) (splitVec F _ _ ((splitVec F _ _).symm (x, 0))).1).1 +
          E₁.s n (splitVec F _ _ ((splitVec F _ _).symm (x, 0))).2 =
        (E₂.B (n + 1) (splitVec F _ _ ((splitVec F _ _).symm (g (n + 1) x, 0))).1).1 +
          E₂.s n (splitVec F _ _ ((splitVec F _ _).symm (g (n + 1) x, 0))).2
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_zero, map_zero, add_zero, add_zero]
      exact (congr_arg Subtype.val ((E₂.B (n + 1)).apply_symm_apply (E₁.B (n + 1) x))).symm
    · intro y
      set u := (E₂.L hC n).symm (E₁.L hC n ((splitVec F (E₁.k (n + 1)) (E₁.k n)).symm (0, y)))
      have hu : E₂.L hC n u = E₁.L hC n ((splitVec F (E₁.k (n + 1)) (E₁.k n)).symm (0, y)) :=
        (E₂.L hC n).apply_symm_apply _
      have hd := congr_arg (dF C (n + 1)) hu
      change dF C (n + 1) ((E₂.B (n + 1) (splitVec F _ _ u).1).1 + E₂.s n (splitVec F _ _ u).2) =
        dF C (n + 1) ((E₁.B (n + 1) (splitVec F _ _ ((splitVec F _ _).symm (0, y))).1).1 +
          E₁.s n (splitVec F _ _ ((splitVec F _ _).symm (0, y))).2) at hd
      rw [LinearEquiv.apply_symm_apply, map_zero, ZeroMemClass.coe_zero, zero_add,
        map_add, (E₂.B (n + 1) _).2, zero_add, E₂.hs n, E₁.hs n] at hd
      have hBeq : E₂.B n (splitVec F (E₂.k (n + 1)) (E₂.k n) u).2 = E₁.B n y := Subtype.ext hd
      have hres := congr_arg (E₂.B n).symm hBeq
      rw [(E₂.B n).symm_apply_apply] at hres
      exact hres
  have hdiv : tauWith hC E₁ p q * (tauWith hC E₂ p q)⁻¹ = 1 := by
    unfold tauWith
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    have hterm : ∀ n ∈ Finset.Icc p q,
        (detMod (R := R) (E₁.L hC n)) ^ signZ n *
          ((detMod (R := R) (E₂.L hC n)) ^ signZ n)⁻¹ =
        (detMod (R := R) (g (n + 1)) * detMod (R := R) (g n)) ^ signZ n := by
      intro n _
      rw [← inv_zpow, ← mul_zpow, hstep n]
    rw [Finset.prod_congr rfl hterm, prod_Icc_telescope (fun m => detMod (R := R) (g m)) p q hpq]
    have hkp : E₁.k p = 0 := E₁.k_eq_zero_of_rank_zero (hsup (p + 1) (by omega))
    have hkq : E₁.k (q + 1) = 0 := E₁.k_eq_zero_of_rank_zero (hsup (q + 1 + 1) (by omega))
    have hkp2 : E₂.k p = 0 := E₂.k_eq_zero_of_rank_zero (hsup (p + 1) (by omega))
    have hkq2 : E₂.k (q + 1) = 0 := E₂.k_eq_zero_of_rank_zero (hsup (q + 1 + 1) (by omega))
    have hgp : detMod (R := R) (g p) = 1 := by
      have hg0 : g p = (LinearEquiv.funCongrLeft F F (finCongr hkp.symm)).trans
          ((LinearEquiv.refl F (Fin 0 → F)).trans (LinearEquiv.funCongrLeft F F (finCongr hkp2))) := by
        apply LinearEquiv.ext; intro v; ext i; exact absurd i.2 (by omega)
      rw [hg0, detMod_trans, detMod_trans, detMod_refl, detMod_funCongrLeft, detMod_funCongrLeft]
      simp
    have hgq : detMod (R := R) (g (q + 1)) = 1 := by
      have hg0 : g (q + 1) = (LinearEquiv.funCongrLeft F F (finCongr hkq.symm)).trans
          ((LinearEquiv.refl F (Fin 0 → F)).trans (LinearEquiv.funCongrLeft F F (finCongr hkq2))) := by
        apply LinearEquiv.ext; intro v; ext i; exact absurd i.2 (by omega)
      rw [hg0, detMod_trans, detMod_trans, detMod_refl, detMod_funCongrLeft, detMod_funCongrLeft]
      simp
    rw [hgp, hgq, one_zpow, one_zpow, one_mul]
  exact eq_of_mul_inv_eq_one hdiv

lemma detMod_L_eq_one_of_rank_zero [IsDomain R] {C : BoundedFreeComplex R} (hC : IsExactOverF C)
    (E : ExactChoice C) {n : ℤ} (hr : C.rank (n + 1 + 1) = 0) :
    detMod (R := R) (E.L hC n) = 1 := by
  have hk : E.k (n + 1) + E.k n = 0 := by
    have h := (E.L hC n).finrank_eq
    simpa [Module.finrank_fin_fun, hr] using h
  have heq : E.L hC n = (LinearEquiv.funCongrLeft (FractionRing R) (FractionRing R) (finCongr hk.symm)).trans
      ((LinearEquiv.refl (FractionRing R) (Fin 0 → FractionRing R)).trans
        (LinearEquiv.funCongrLeft (FractionRing R) (FractionRing R) (finCongr hr))) := by
    apply LinearEquiv.ext; intro v; ext i; exact absurd i.2 (by omega)
  rw [heq, detMod_trans, detMod_trans, detMod_refl, detMod_funCongrLeft, detMod_funCongrLeft]
  simp

lemma tauWith_eq_of_bounds [IsDomain R] {C : BoundedFreeComplex R} (hC : IsExactOverF C)
    (E : ExactChoice C) {a b p q p' q' : ℤ} (hsup : SupportIn C a b)
    (hp : p ≤ a - 2) (hq : b ≤ q) (hp' : p' ≤ a - 2) (hq' : b ≤ q') :
    tauWith hC E p q = tauWith hC E p' q' := by
  unfold tauWith
  have h1 : ∀ n ∈ Finset.Icc p q, n ∉ Finset.Icc (a - 2) b →
      (detMod (R := R) (E.L hC n)) ^ signZ n = 1 := by
    intro n _ hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rw [detMod_L_eq_one_of_rank_zero hC E (hsup (n + 1 + 1) (by omega)), one_zpow]
  have h2 : ∀ n ∈ Finset.Icc p' q', n ∉ Finset.Icc (a - 2) b →
      (detMod (R := R) (E.L hC n)) ^ signZ n = 1 := by
    intro n _ hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rw [detMod_L_eq_one_of_rank_zero hC E (hsup (n + 1 + 1) (by omega)), one_zpow]
  have hsub1 : Finset.Icc (a - 2) b ⊆ Finset.Icc p q := Finset.Icc_subset_Icc hp hq
  have hsub2 : Finset.Icc (a - 2) b ⊆ Finset.Icc p' q' := Finset.Icc_subset_Icc hp' hq'
  rw [← Finset.prod_subset hsub1 h1, ← Finset.prod_subset hsub2 h2]

noncomputable def tau [IsDomain R] (C : BoundedFreeComplex R) (hC : IsExactOverF C) :
    (FractionRing R)ˣ ⧸ unitSubgroup R :=
  let a := C.bounded.choose
  let b := C.bounded.choose_spec.choose
  tauWith hC (Classical.choice (ExactChoice.exists hC)) (min a b - 2) (max a b)

lemma tau_eq_tauWith [IsDomain R] {C : BoundedFreeComplex R} (hC : IsExactOverF C)
    (E : ExactChoice C) {a b p q : ℤ} (hsup : SupportIn C a b)
    (hp : p ≤ a - 2) (hq : b ≤ q) (hpq : p ≤ q) :
    tau C hC = tauWith hC E p q := by
  unfold tau
  set a0 := C.bounded.choose
  set b0 := C.bounded.choose_spec.choose
  have hsup0 : SupportIn C (min a0 b0) (max a0 b0) := by
    intro n hn
    exact C.bounded.choose_spec.choose_spec n (by
      rcases hn with h | h
      · left; exact lt_of_lt_of_le h (min_le_left _ _)
      · right; exact lt_of_le_of_lt (le_max_right _ _) h)
  let p0 := min (min a0 b0 - 2) p
  let q0 := max (max a0 b0) q
  have hsup_both : SupportIn C (min (min a0 b0) a) (max (max a0 b0) b) := by
    intro n hn; exact hsup n (by
      rcases hn with h | h
      · left; exact lt_of_lt_of_le h (min_le_right _ _)
      · right; exact lt_of_le_of_lt (le_max_right _ _) h)
  have h1 := tauWith_eq_of_bounds hC (Classical.choice (ExactChoice.exists hC))
    (p := min a0 b0 - 2) (q := max a0 b0) (p' := p0) (q' := q0) hsup0
    (le_refl _) (le_refl _) (min_le_left _ _) (le_max_left _ _)
  have h2 := tauWith_eq_of_choice hC hsup_both
    (by omega : p0 ≤ min (min a0 b0) a - 2)
    (by omega : max (max a0 b0) b ≤ q0)
    (by omega : p0 ≤ q0)
    (Classical.choice (ExactChoice.exists hC)) E
  have h3 := tauWith_eq_of_bounds hC E (p := p0) (q := q0) (p' := p) (q' := q) hsup
    (by omega : p0 ≤ a - 2) (by omega : b ≤ q0) hp hq
  exact h1.trans (h2.trans h3)

-- 5.4. Property A: tau is invariant under isomorphism
lemma tau_eq_of_iso [IsDomain R] {C D : BoundedFreeComplex R}
    (hC : IsExactOverF C) (hD : IsExactOverF D) (hiso : AreIso C D) :
    tau C hC = tau D hD := by
  let F := FractionRing R
  rcases hiso with ⟨φ, hφ⟩
  let e : ∀ n, (Fin (C.rank n) → R) ≃ₗ[R] (Fin (D.rank n) → R) :=
    fun n => LinearEquiv.ofBijective (φ.f n) (hφ n)
  let φF : ∀ n, (Fin (C.rank n) → F) ≃ₗ[F] (Fin (D.rank n) → F) := fun n =>
    LinearEquiv.ofLinear
      (Matrix.toLin' ((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)))
      (Matrix.toLin' ((LinearMap.toMatrix' (e n).symm.toLinearMap).map (algebraMap R F)))
      (by
        apply LinearMap.ext; intro v
        have hmat : ((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)) *
            ((LinearMap.toMatrix' (e n).symm.toLinearMap).map (algebraMap R F)) = 1 := by
          rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
          have : (e n).toLinearMap.comp (e n).symm.toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro x; exact (e n).apply_symm_apply x
          rw [this, LinearMap.toMatrix'_id]
          ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        change (((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)).mulVec
          (((LinearMap.toMatrix' (e n).symm.toLinearMap).map (algebraMap R F)).mulVec v)) = v
        rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec])
      (by
        apply LinearMap.ext; intro v
        have hmat : ((LinearMap.toMatrix' (e n).symm.toLinearMap).map (algebraMap R F)) *
            ((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)) = 1 := by
          rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
          have : (e n).symm.toLinearMap.comp (e n).toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro x; exact (e n).symm_apply_apply x
          rw [this, LinearMap.toMatrix'_id]
          ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        change (((LinearMap.toMatrix' (e n).symm.toLinearMap).map (algebraMap R F)).mulVec
          (((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)).mulVec v)) = v
        rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec])
  have hφF_alg : ∀ (n : ℤ) (v : Fin (C.rank n) → R),
      φF n (fun i => algebraMap R F (v i)) = fun j => algebraMap R F (e n v j) := by
    intro n v; ext j
    change (((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)).mulVec
      (fun i => algebraMap R F (v i))) j = _
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∀ i, ((LinearMap.toMatrix' (e n).toLinearMap).map (algebraMap R F)) j i *
        algebraMap R F (v i) = algebraMap R F (LinearMap.toMatrix' (e n).toLinearMap j i * v i) := fun i => by
      simp [Matrix.map_apply, map_mul]
    simp_rw [h1, ← map_sum]; congr 1
    exact congr_fun (LinearMap.toMatrix'_mulVec (e n).toLinearMap v) j
  have hφF_det : ∀ n, detMod (R := R) (φF n) = 1 :=
    fun n => detMod_baseChange (e n) (φF n) (hφF_alg n)
  have hcommF : ∀ (n : ℤ) (v : Fin (C.rank (n + 1)) → F),
      dF D n (φF (n + 1) v) = φF n (dF C n v) := by
    intro n
    have hlin : (dF D n).comp (φF (n + 1)).toLinearMap = (φF n).toLinearMap.comp (dF C n) := by
      apply (Pi.basisFun F (Fin (C.rank (n + 1)))).ext; intro k
      have h1 : (Pi.basisFun F (Fin (C.rank (n + 1)))) k =
          fun t => algebraMap R F ((Pi.single k (1 : R) : Fin (C.rank (n + 1)) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h1]
      change dF D n (φF (n + 1) (fun t => algebraMap R F ((Pi.single k (1 : R) : Fin (C.rank (n + 1)) → R) t))) =
        φF n (dF C n (fun t => algebraMap R F ((Pi.single k (1 : R) : Fin (C.rank (n + 1)) → R) t)))
      rw [hφF_alg, dF_comp_algebraMap, dF_comp_algebraMap, hφF_alg]
      ext j
      have hc := LinearMap.congr_fun (φ.comm n) (Pi.single k (1 : R))
      exact congr_arg (algebraMap R F) (congr_fun hc j)
    exact LinearMap.congr_fun hlin
  obtain ⟨EC⟩ := ExactChoice.exists hC
  let ED : ExactChoice D :=
    { k := EC.k
      B := fun n =>
        (EC.B n).trans
          (LinearEquiv.ofBijective
            { toFun := fun z => ⟨φF (n + 1) z.1, by
                rw [LinearMap.mem_ker, hcommF, z.2, map_zero]⟩
              map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
              map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
            ⟨fun z1 z2 h => Subtype.ext ((φF (n + 1)).injective (congr_arg Subtype.val h)),
             fun w => ⟨⟨(φF (n + 1)).symm w.1, by
                rw [LinearMap.mem_ker]
                apply (φF n).injective
                rw [← hcommF, (φF (n + 1)).apply_symm_apply, w.2, map_zero]⟩,
               Subtype.ext ((φF (n + 1)).apply_symm_apply w.1)⟩⟩)
      s := fun n => (φF (n + 1 + 1)).toLinearMap.comp (EC.s n)
      hs := fun n y => by
        change dF D (n + 1) (φF (n + 1 + 1) (EC.s n y)) = φF (n + 1) (EC.B n y).1
        rw [hcommF, EC.hs n y] }
  have hL : ∀ n, ED.L hD n = (EC.L hC n).trans (φF (n + 1 + 1)) := by
    intro n; apply LinearEquiv.ext; intro v
    change φF (n + 1 + 1) (EC.B (n + 1) (splitVec F _ _ v).1).1 +
        φF (n + 1 + 1) (EC.s n (splitVec F _ _ v).2) =
      φF (n + 1 + 1) ((EC.B (n + 1) (splitVec F _ _ v).1).1 + EC.s n (splitVec F _ _ v).2)
    rw [map_add]
  obtain ⟨a1, b1, hsup1⟩ := C.bounded
  obtain ⟨a2, b2, hsup2⟩ := D.bounded
  let a := min (min a1 b1) (min a2 b2)
  let b := max (max a1 b1) (max a2 b2)
  have hsupC : SupportIn C a b := fun n hn => hsup1 n (by omega)
  have hsupD : SupportIn D a b := fun n hn => hsup2 n (by omega)
  rw [tau_eq_tauWith hC EC hsupC (le_refl (a - 2)) (le_refl b) (by omega),
      tau_eq_tauWith hD ED hsupD (le_refl (a - 2)) (le_refl b) (by omega)]
  unfold tauWith
  apply Finset.prod_congr rfl; intro n _
  rw [hL n, detMod_trans, hφF_det]
  simp

-- 5.5. Property B: tau C = 1 for exact complexes over a local ring
lemma tau_eq_one_of_isExact [IsDomain R] [IsLocalRing R]
    {C : BoundedFreeComplex R} (hC : IsExactOverF C) (hex : C.IsExact) :
    tau C hC = 1 := by
  let F := FractionRing R
  obtain ⟨a0, b0, hsup0⟩ := C.bounded
  let a := min a0 b0
  let b := max a0 b0
  have hsup : SupportIn C a b := fun n hn => hsup0 n (by omega)
  -- By induction upward from a - 2, every ker (C.d n) is free of finite rank!
  have hker_free : ∀ n : ℤ, ∃ k : ℕ, Nonempty ((Fin k → R) ≃ₗ[R] LinearMap.ker (C.d n)) := by
    have hind : ∀ m : ℕ, ∃ k : ℕ, Nonempty ((Fin k → R) ≃ₗ[R] LinearMap.ker (C.d (a - 2 + m))) := by
      intro m
      induction m with
      | zero =>
        refine ⟨0, ⟨?_⟩⟩
        have hr : C.rank (a - 2 + (0 : ℕ) + 1) = 0 := hsup _ (by omega)
        have hsub : Subsingleton (LinearMap.ker (C.d (a - 2 + (0 : ℕ)))) := by
          have h1 : Subsingleton (Fin (C.rank (a - 2 + (0 : ℕ) + 1)) → R) := by rw [hr]; infer_instance
          exact ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
        exact LinearEquiv.ofBijective 0
          ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
      | succ m ih =>
        obtain ⟨k, ⟨BR⟩⟩ := ih
        let n0 : ℤ := a - 2 + m
        have hn_eq : a - 2 + ↑(m + 1) = n0 + 1 := by push_cast; ring
        rw [hn_eq]
        -- Build R-section sR : (Fin k -> R) -> (Fin (C.rank (n0 + 1 + 1)) -> R) of C.d (n0 + 1)
        have hlift : ∀ j : Fin k, ∃ u : Fin (C.rank (n0 + 1 + 1)) → R,
            C.d (n0 + 1) u = (BR (Pi.single j 1)).1 := by
          intro j
          have hmem : ((BR (Pi.single j 1)).1 : Fin (C.rank (n0 + 1)) → R) ∈ LinearMap.range (C.d (n0 + 1)) := by
            rw [hex n0]; exact (BR (Pi.single j 1)).2
          exact hmem
        choose u hu using hlift
        let sR : (Fin k → R) →ₗ[R] (Fin (C.rank (n0 + 1 + 1)) → R) :=
          { toFun := fun y => ∑ j, y j • u j
            map_add' := fun y1 y2 => by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun c y => by simp [Finset.smul_sum, mul_smul] }
        have hsR : ∀ y, C.d (n0 + 1) (sR y) = (BR y).1 := by
          intro y
          have hlin : (C.d (n0 + 1)).comp sR = (LinearMap.ker (C.d n0)).subtype.comp BR.toLinearMap := by
            apply (Pi.basisFun R (Fin k)).ext; intro j
            rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.basisFun_apply]
            change C.d (n0 + 1) (∑ t, (Pi.single j (1 : R) : Fin k → R) t • u t) = (BR (Pi.single j 1)).1
            rw [Finset.sum_eq_single j]
            · simp [hu j]
            · intro t _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          exact LinearMap.congr_fun hlin y
        -- ker (C.d (n0 + 1)) is a direct summand of Fin (C.rank (n0 + 1 + 1)) -> R
        let ret : (Fin (C.rank (n0 + 1 + 1)) → R) →ₗ[R] LinearMap.ker (C.d (n0 + 1)) :=
          { toFun := fun v =>
              let y := BR.symm ⟨C.d (n0 + 1) v, by rw [← hex n0]; exact ⟨v, rfl⟩⟩
              ⟨v - sR y, by
                rw [LinearMap.mem_ker, map_sub, hsR y]
                have hBy : (BR y).1 = C.d (n0 + 1) v :=
                  congr_arg Subtype.val (BR.apply_symm_apply ⟨C.d (n0 + 1) v, _⟩)
                rw [hBy, sub_self]⟩
            map_add' := fun v1 v2 => by
              ext i; dsimp only
              have : (⟨C.d (n0 + 1) (v1 + v2), by rw [← hex n0]; exact ⟨v1 + v2, rfl⟩⟩ : LinearMap.ker (C.d n0)) =
                  ⟨C.d (n0 + 1) v1, by rw [← hex n0]; exact ⟨v1, rfl⟩⟩ +
                  ⟨C.d (n0 + 1) v2, by rw [← hex n0]; exact ⟨v2, rfl⟩⟩ := Subtype.ext (map_add _ _ _)
              rw [this, map_add, map_add]; simp [sub_eq_add_neg]; abel
            map_smul' := fun c v => by
              ext i; dsimp only
              have : (⟨C.d (n0 + 1) (c • v), by rw [← hex n0]; exact ⟨c • v, rfl⟩⟩ : LinearMap.ker (C.d n0)) =
                  c • ⟨C.d (n0 + 1) v, by rw [← hex n0]; exact ⟨v, rfl⟩⟩ := Subtype.ext (map_smul _ _ _)
              rw [this, map_smul, map_smul]; simp [smul_sub] }
        have hri : ret.comp (LinearMap.ker (C.d (n0 + 1))).subtype = LinearMap.id := by
          apply LinearMap.ext; rintro ⟨v, hv⟩; ext i
          change (v - sR (BR.symm ⟨C.d (n0 + 1) v, by rw [← hex n0]; exact ⟨v, rfl⟩⟩)) i = v i
          have h0 : (⟨C.d (n0 + 1) v, by rw [← hex n0]; exact ⟨v, rfl⟩⟩ : LinearMap.ker (C.d n0)) = 0 := Subtype.ext hv
          rw [h0, map_zero, map_zero, sub_zero]
        exact free_of_direct_summand_local (LinearMap.ker (C.d (n0 + 1))).subtype ret hri
    intro n
    by_cases hlt : n < a - 2
    · refine ⟨0, ⟨?_⟩⟩
      have hr : C.rank (n + 1) = 0 := hsup (n + 1) (by omega)
      have hsub : Subsingleton (LinearMap.ker (C.d n)) := by
        have h1 : Subsingleton (Fin (C.rank (n + 1)) → R) := by rw [hr]; infer_instance
        exact ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
      exact LinearEquiv.ofBijective 0
        ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    · have hge : a - 2 ≤ n := by omega
      have heq : n = a - 2 + (n - (a - 2)).toNat := by omega
      rw [heq]; exact hind (n - (a - 2)).toNat
  choose kR hBR using hker_free
  let BR : ∀ n, (Fin (kR n) → R) ≃ₗ[R] LinearMap.ker (C.d n) := fun n => Classical.choice (hBR n)
  -- For each n, pick R-section sR n of C.d (n + 1)
  have hliftR : ∀ (n : ℤ) (j : Fin (kR n)), ∃ u : Fin (C.rank (n + 1 + 1)) → R,
      C.d (n + 1) u = (BR n (Pi.single j 1)).1 := by
    intro n j
    have hmem : ((BR n (Pi.single j 1)).1 : Fin (C.rank (n + 1)) → R) ∈ LinearMap.range (C.d (n + 1)) := by
      rw [hex n]; exact (BR n (Pi.single j 1)).2
    exact hmem
  choose uR huR using fun n => hliftR n
  let sR : ∀ n, (Fin (kR n) → R) →ₗ[R] (Fin (C.rank (n + 1 + 1)) → R) := fun n =>
    { toFun := fun y => ∑ j, y j • uR n j
      map_add' := fun y1 y2 => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by simp [Finset.smul_sum, mul_smul] }
  have hsR : ∀ (n : ℤ) (y : Fin (kR n) → R), C.d (n + 1) (sR n y) = (BR n y).1 := by
    intro n y
    have hlin : (C.d (n + 1)).comp (sR n) = (LinearMap.ker (C.d n)).subtype.comp (BR n).toLinearMap := by
      apply (Pi.basisFun R (Fin (kR n))).ext; intro j
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.basisFun_apply]
      change C.d (n + 1) (∑ t, (Pi.single j (1 : R) : Fin (kR n) → R) t • uR n t) = (BR n (Pi.single j 1)).1
      rw [Finset.sum_eq_single j]
      · simp [huR n j]
      · intro t _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact LinearMap.congr_fun hlin y
  -- Integral isomorphism eR n : (Fin (kR (n + 1) + kR n) -> R) ≃ₗ[R] (Fin (C.rank (n + 1 + 1)) -> R)
  let eR : ∀ n, (Fin (kR (n + 1) + kR n) → R) ≃ₗ[R] (Fin (C.rank (n + 1 + 1)) → R) := fun n =>
    let f : (Fin (kR (n + 1) + kR n) → R) →ₗ[R] (Fin (C.rank (n + 1 + 1)) → R) :=
      { toFun := fun v =>
          let p := splitVec R (kR (n + 1)) (kR n) v
          (BR (n + 1) p.1).1 + sR n p.2
        map_add' := fun v w => by
          dsimp only; simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
        map_smul' := fun c v => by
          dsimp only; simp only [RingHom.id_apply, map_smul, Prod.smul_fst, Prod.smul_snd,
            SetLike.val_smul, smul_add] }
    LinearEquiv.ofBijective f <| by
      constructor
      · intro v w hvw
        have hsub : f (v - w) = 0 := by rw [map_sub, hvw, sub_self]
        set p := splitVec R (kR (n + 1)) (kR n) (v - w)
        have h0 : (BR (n + 1) p.1).1 + sR n p.2 = 0 := hsub
        have hd := congr_arg (C.d (n + 1)) h0
        rw [map_zero, map_add, (BR (n + 1) p.1).2, zero_add, hsR n p.2] at hd
        have hp2 : p.2 = 0 := (BR n).injective (by apply Subtype.ext; simpa using hd)
        rw [hp2, map_zero, add_zero] at h0
        have hp1 : p.1 = 0 := (BR (n + 1)).injective (by apply Subtype.ext; simpa using h0)
        exact sub_eq_zero.mp ((splitVec R (kR (n + 1)) (kR n)).injective
          ((Prod.ext hp1 hp2).trans (map_zero _).symm))
      · intro w
        have hdw : C.d (n + 1) w ∈ LinearMap.ker (C.d n) := by rw [← hex n]; exact ⟨w, rfl⟩
        let y := (BR n).symm ⟨C.d (n + 1) w, hdw⟩
        have hker : w - sR n y ∈ LinearMap.ker (C.d (n + 1)) := by
          rw [LinearMap.mem_ker, map_sub, hsR n y]
          have hBy : (BR n y).1 = C.d (n + 1) w :=
            congr_arg Subtype.val ((BR n).apply_symm_apply ⟨C.d (n + 1) w, hdw⟩)
          rw [hBy, sub_self]
        let x := (BR (n + 1)).symm ⟨w - sR n y, hker⟩
        refine ⟨(splitVec R (kR (n + 1)) (kR n)).symm (x, y), ?_⟩
        change (BR (n + 1) (splitVec R _ _ ((splitVec R _ _).symm (x, y))).1).1 +
          sR n (splitVec R _ _ ((splitVec R _ _).symm (x, y))).2 = w
        rw [LinearEquiv.apply_symm_apply]
        have hBx : (BR (n + 1) x).1 = w - sR n y :=
          congr_arg Subtype.val ((BR (n + 1)).apply_symm_apply ⟨w - sR n y, hker⟩)
        rw [hBx, sub_add_cancel]
  -- Base change BR and sR to F to get an ExactChoice E whose E.L n is base change of eR n!
  let BR_map : ∀ n, (Fin (kR n) → R) →ₗ[R] (Fin (C.rank (n + 1)) → R) :=
    fun n => (LinearMap.ker (C.d n)).subtype.comp (BR n).toLinearMap
  let BF_map : ∀ n, (Fin (kR n) → F) →ₗ[F] (Fin (C.rank (n + 1)) → F) := fun n =>
    Matrix.toLin' ((LinearMap.toMatrix' (BR_map n)).map (algebraMap R F))
  have hBF_alg : ∀ (n : ℤ) (x : Fin (kR n) → R),
      BF_map n (fun i => algebraMap R F (x i)) = fun j => algebraMap R F ((BR n x).1 j) := by
    intro n x; ext j
    change (((LinearMap.toMatrix' (BR_map n)).map (algebraMap R F)).mulVec (fun i => algebraMap R F (x i))) j = _
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∀ i, ((LinearMap.toMatrix' (BR_map n)).map (algebraMap R F)) j i * algebraMap R F (x i) =
        algebraMap R F ((LinearMap.toMatrix' (BR_map n)) j i * x i) := fun i => by simp [Matrix.map_apply, map_mul]
    simp_rw [h1, ← map_sum]; congr 1
    exact congr_fun (LinearMap.toMatrix'_mulVec (BR_map n) x) j
  let sF : ∀ n, (Fin (kR n) → F) →ₗ[F] (Fin (C.rank (n + 1 + 1)) → F) := fun n =>
    Matrix.toLin' ((LinearMap.toMatrix' (sR n)).map (algebraMap R F))
  have hsF_alg : ∀ (n : ℤ) (y : Fin (kR n) → R),
      sF n (fun i => algebraMap R F (y i)) = fun j => algebraMap R F (sR n y j) := by
    intro n y; ext j
    change (((LinearMap.toMatrix' (sR n)).map (algebraMap R F)).mulVec (fun i => algebraMap R F (y i))) j = _
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∀ i, ((LinearMap.toMatrix' (sR n)).map (algebraMap R F)) j i * algebraMap R F (y i) =
        algebraMap R F ((LinearMap.toMatrix' (sR n)) j i * y i) := fun i => by simp [Matrix.map_apply, map_mul]
    simp_rw [h1, ← map_sum]; congr 1
    exact congr_fun (LinearMap.toMatrix'_mulVec (sR n) y) j
  have hBF_ker : ∀ (n : ℤ) (x : Fin (kR n) → F), dF C n (BF_map n x) = 0 := by
    intro n
    have hlin : (dF C n).comp (BF_map n) = 0 := by
      apply (Pi.basisFun F (Fin (kR n))).ext; intro j
      have h1 : (Pi.basisFun F (Fin (kR n))) j =
          fun t => algebraMap R F ((Pi.single j (1 : R) : Fin (kR n) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [LinearMap.comp_apply, LinearMap.zero_apply, h1, hBF_alg, dF_comp_algebraMap]
      ext i; have h0 := (BR n (Pi.single j 1)).2; rw [LinearMap.mem_ker] at h0; rw [h0]; simp
    exact LinearMap.congr_fun hlin
  have hsF_eq : ∀ (n : ℤ) (y : Fin (kR n) → F), dF C (n + 1) (sF n y) = BF_map n y := by
    intro n
    have hlin : (dF C (n + 1)).comp (sF n) = BF_map n := by
      apply (Pi.basisFun F (Fin (kR n))).ext; intro j
      have h1 : (Pi.basisFun F (Fin (kR n))) j =
          fun t => algebraMap R F ((Pi.single j (1 : R) : Fin (kR n) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [LinearMap.comp_apply, h1, hsF_alg, hBF_alg, dF_comp_algebraMap]
      ext i; exact congr_arg (algebraMap R F) (congr_fun (hsR n (Pi.single j 1)) i)
    exact LinearMap.congr_fun hlin
  -- Base change of eR n is bijective, so BF_map n is bijective onto ker (dF C n)!
  let eF : ∀ n, (Fin (kR (n + 1) + kR n) → F) ≃ₗ[F] (Fin (C.rank (n + 1 + 1)) → F) := fun n =>
    LinearEquiv.ofLinear
      (Matrix.toLin' ((LinearMap.toMatrix' (eR n).toLinearMap).map (algebraMap R F)))
      (Matrix.toLin' ((LinearMap.toMatrix' (eR n).symm.toLinearMap).map (algebraMap R F)))
      (by
        apply LinearMap.ext; intro v
        have hmat : ((LinearMap.toMatrix' (eR n).toLinearMap).map (algebraMap R F)) *
            ((LinearMap.toMatrix' (eR n).symm.toLinearMap).map (algebraMap R F)) = 1 := by
          rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
          have : (eR n).toLinearMap.comp (eR n).symm.toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro x; exact (eR n).apply_symm_apply x
          rw [this, LinearMap.toMatrix'_id]
          ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        change (((LinearMap.toMatrix' (eR n).toLinearMap).map (algebraMap R F)).mulVec
          (((LinearMap.toMatrix' (eR n).symm.toLinearMap).map (algebraMap R F)).mulVec v)) = v
        rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec])
      (by
        apply LinearMap.ext; intro v
        have hmat : ((LinearMap.toMatrix' (eR n).symm.toLinearMap).map (algebraMap R F)) *
            ((LinearMap.toMatrix' (eR n).toLinearMap).map (algebraMap R F)) = 1 := by
          rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
          have : (eR n).symm.toLinearMap.comp (eR n).toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro x; exact (eR n).symm_apply_apply x
          rw [this, LinearMap.toMatrix'_id]
          ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        change (((LinearMap.toMatrix' (eR n).symm.toLinearMap).map (algebraMap R F)).mulVec
          (((LinearMap.toMatrix' (eR n).toLinearMap).map (algebraMap R F)).mulVec v)) = v
        rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec])
  have heF_alg : ∀ (n : ℤ) (v : Fin (kR (n + 1) + kR n) → R),
      eF n (fun i => algebraMap R F (v i)) = fun j => algebraMap R F (eR n v j) := by
    intro n v; ext j
    change (((LinearMap.toMatrix' (eR n).toLinearMap).map (algebraMap R F)).mulVec
      (fun i => algebraMap R F (v i))) j = _
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∀ i, ((LinearMap.toMatrix' (eR n).toLinearMap).map (algebraMap R F)) j i *
        algebraMap R F (v i) = algebraMap R F (LinearMap.toMatrix' (eR n).toLinearMap j i * v i) := fun i => by
      simp [Matrix.map_apply, map_mul]
    simp_rw [h1, ← map_sum]; congr 1
    exact congr_fun (LinearMap.toMatrix'_mulVec (eR n).toLinearMap v) j
  have heF_eq : ∀ (n : ℤ) (v : Fin (kR (n + 1) + kR n) → F),
      eF n v = BF_map (n + 1) (splitVec F (kR (n + 1)) (kR n) v).1 +
        sF n (splitVec F (kR (n + 1)) (kR n) v).2 := by
    intro n
    let rhs : (Fin (kR (n + 1) + kR n) → F) →ₗ[F] (Fin (C.rank (n + 1 + 1)) → F) :=
      { toFun := fun v => BF_map (n + 1) (splitVec F (kR (n + 1)) (kR n) v).1 +
          sF n (splitVec F (kR (n + 1)) (kR n) v).2
        map_add' := fun _ _ => by simp [map_add]; abel
        map_smul' := fun _ _ => by simp [map_smul, smul_add] }
    have hlin : (eF n).toLinearMap = rhs := by
      apply (Pi.basisFun F (Fin (kR (n + 1) + kR n))).ext; intro j
      have h1 : (Pi.basisFun F (Fin (kR (n + 1) + kR n))) j =
          fun t => algebraMap R F ((Pi.single j (1 : R) : Fin (kR (n + 1) + kR n) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [h1]
      change eF n (fun t => algebraMap R F ((Pi.single j (1 : R) : Fin (kR (n + 1) + kR n) → R) t)) =
        BF_map (n + 1) (fun t => algebraMap R F ((splitVec R _ _ (Pi.single j (1 : R))).1 t)) +
        sF n (fun t => algebraMap R F ((splitVec R _ _ (Pi.single j (1 : R))).2 t))
      rw [heF_alg, hBF_alg, hsF_alg]
      ext i
      change algebraMap R F ((BR (n + 1) (splitVec R _ _ (Pi.single j (1 : R))).1).1 i +
          sR n (splitVec R _ _ (Pi.single j (1 : R))).2 i) = _
      rw [map_add]; rfl
    exact LinearMap.congr_fun hlin
  have hBF_bij : ∀ n, Function.Bijective (fun x : Fin (kR n) → F =>
      (⟨BF_map n x, hBF_ker n x⟩ : LinearMap.ker (dF C n))) := by
    intro n
    have hprev : n = (n - 1) + 1 := by omega
    constructor
    · intro x1 x2 hx
      have h0 : BF_map n (x1 - x2) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congr_arg Subtype.val hx)
      have h1 : eF (n - 1) ((splitVec F (kR ((n - 1) + 1)) (kR (n - 1))).symm
          (fun i => (x1 - x2) (finCongr (congrArg kR hprev.symm) i), 0)) = 0 := by
        rw [heF_eq, LinearEquiv.apply_symm_apply, map_zero, add_zero]
        have hcast : ∀ (m1 m2 : ℤ) (hm : m1 = m2) (v : Fin (kR m2) → F),
            BF_map m1 (fun i => v (finCongr (congrArg kR hm) i)) =
              fun j => BF_map m2 v (finCongr (congrArg C.rank (by omega)) j) := by
          rintro m1 _ rfl v; rfl
        rw [hcast ((n - 1) + 1) n hprev.symm (x1 - x2), h0]; rfl
      have h2 := (eF (n - 1)).injective (h1.trans (map_zero _).symm)
      have h3 := congr_arg (splitVec F (kR ((n - 1) + 1)) (kR (n - 1))) h2
      rw [LinearEquiv.apply_symm_apply, map_zero] at h3
      have h4 := congr_arg Prod.fst h3
      ext i
      have hi := congr_fun h4 (finCongr (congrArg kR hprev) i)
      dsimp only at hi
      have hc : finCongr (congrArg kR hprev.symm) (finCongr (congrArg kR hprev) i) = i := by
        apply Fin.ext; rfl
      rw [hc] at hi
      exact sub_eq_zero.mp hi
    · rintro ⟨w, hw⟩
      rw [← hC n] at hw
      obtain ⟨u, hu⟩ := hw
      have h2 := congr_arg (dF C (n + 1)) ((eF n).apply_symm_apply u).symm
      rw [hu, heF_eq, map_add, hBF_ker, zero_add, hsF_eq] at h2
      exact ⟨(splitVec F (kR (n + 1)) (kR n) ((eF n).symm u)).2, Subtype.ext h2.symm⟩
  let BFn : ∀ n, (Fin (kR n) → F) ≃ₗ[F] LinearMap.ker (dF C n) := fun n =>
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨BF_map n x, hBF_ker n x⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      (hBF_bij n)
  let EF : ExactChoice C :=
    { k := kR
      B := BFn
      s := sF
      hs := fun n y => hsF_eq n y }
  have hEL : ∀ n, EF.L hC n = eF n := fun n => by
    apply LinearEquiv.ext; intro v
    change BF_map (n + 1) (splitVec F (kR (n + 1)) (kR n) v).1 +
        sF n (splitVec F (kR (n + 1)) (kR n) v).2 = eF n v
    exact (heF_eq n v).symm
  rw [tau_eq_tauWith hC EF hsup (le_refl (a - 2)) (le_refl b) (by omega)]
  unfold tauWith
  apply Finset.prod_eq_one; intro n _
  rw [hEL n, detMod_baseChange (eR n) (eF n) (heF_alg n), one_zpow]

-- 5.6. Property D: tau (mulComplex R a) = mk (unitOfNonzero R a ha)
lemma tau_mulComplex [IsDomain R] {a : R} (ha : a ≠ 0)
    (hM : IsExactOverF (mulComplex R a)) :
    tau (mulComplex R a) hM = QuotientGroup.mk (unitOfNonzero R a ha) := by
  let F := FractionRing R
  let C := mulComplex R a
  have haF : algebraMap R F a ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr ha
  have hdF0 : ∀ (v : Fin (C.rank (0 + 1)) → F) (i : Fin (C.rank 0)),
      dF C 0 v i = algebraMap R F a * v ⟨0, by simp [C, mulComplex]⟩ := by
    intro v i
    have hv : v = v ⟨0, by simp [C, mulComplex]⟩ •
        (fun t => algebraMap R F ((Pi.single ⟨0, by simp [C, mulComplex]⟩ (1 : R) : Fin (C.rank (0 + 1)) → R) t)) := by
      ext j
      have hj : j = ⟨0, by simp [C, mulComplex]⟩ := by
        apply Fin.ext; have := j.2; simp [C, mulComplex] at this; omega
      subst hj; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_smul, dF_comp_algebraMap, Pi.smul_apply, smul_eq_mul]
    have hc : C.d 0 (Pi.single ⟨0, by simp [C, mulComplex]⟩ (1 : R)) i = a := by
      change a * (Pi.single ⟨0, by simp [C, mulComplex]⟩ (1 : R) : Fin (C.rank (0 + 1)) → R) ⟨0, _⟩ = a
      simp [Pi.single_apply]
    rw [hc, mul_comm]
  have hdFm1 : dF C (-1) = 0 := by
    apply (Pi.basisFun F (Fin (C.rank (-1 + 1)))).ext; intro j
    have h1 : (Pi.basisFun F (Fin (C.rank (-1 + 1)))) j =
        fun t => algebraMap R F ((Pi.single j (1 : R) : Fin (C.rank (-1 + 1)) → R) t) := by
      ext t; simp [Pi.basisFun_apply, Pi.single_apply]
    rw [h1, dF_comp_algebraMap]; ext i
    have h0 : C.d (-1) = 0 := by
      unfold C mulComplex; dsimp only; exact dif_neg (by omega)
    rw [h0]; simp
  let Bm1_lin : (Fin 1 → F) →ₗ[F] LinearMap.ker (dF C (-1)) :=
    { toFun := fun v => ⟨fun _ => v 0, by rw [LinearMap.mem_ker, hdFm1]; rfl⟩
      map_add' := fun _ _ => Subtype.ext (by ext _; rfl)
      map_smul' := fun _ _ => Subtype.ext (by ext _; rfl) }
  let Bm1 : (Fin 1 → F) ≃ₗ[F] LinearMap.ker (dF C (-1)) :=
    LinearEquiv.ofBijective Bm1_lin
      ⟨fun v1 v2 h => by
        ext i; rw [Fin.eq_zero i]
        exact congr_fun (congr_arg Subtype.val h) ⟨0, by simp [C, mulComplex]⟩,
       fun ⟨w, _⟩ => ⟨fun _ => w ⟨0, by simp [C, mulComplex]⟩, Subtype.ext (by
        ext j
        have hj : j = ⟨0, by simp [C, mulComplex]⟩ := Fin.ext (by have := j.2; simp [C, mulComplex] at this; omega)
        subst hj; rfl)⟩⟩
  let sm1 : (Fin 1 → F) →ₗ[F] (Fin (C.rank (-1 + 1 + 1)) → F) :=
    { toFun := fun y _ => (algebraMap R F a)⁻¹ * y 0
      map_add' := fun _ _ => by ext _; simp [mul_add]
      map_smul' := fun _ _ => by ext _; simp [mul_left_comm] }
  let E : ExactChoice C :=
    { k := fun n => if n = -1 then 1 else 0
      B := fun n =>
        if hm1 : n = -1 then hm1.symm ▸ Bm1
        else
          LinearEquiv.ofBijective 0
            ⟨fun x y _ => by
              have h0 : (if n = -1 then 1 else 0) = 0 := if_neg hm1
              have hsub : Subsingleton (Fin (if n = -1 then 1 else 0) → F) := by rw [h0]; infer_instance
              exact Subsingleton.elim x y,
             fun ⟨w, hw⟩ => ⟨0, Subtype.ext (by
              by_cases h0 : n = 0
              · subst h0
                ext j
                have hzero := congr_fun hw ⟨0, by simp [C, mulComplex]⟩
                rw [hdF0 w ⟨0, by simp [C, mulComplex]⟩] at hzero
                have hw0 : w ⟨0, by simp [C, mulComplex]⟩ = 0 :=
                  (mul_eq_zero.mp hzero).resolve_left haF
                have hj : j = ⟨0, by simp [C, mulComplex]⟩ := Fin.ext (by have := j.2; simp [C, mulComplex] at this; omega)
                subst hj; exact hw0.symm
              · have hr : C.rank (n + 1) = 0 := by simp [C, mulComplex]; omega
                have hsub : Subsingleton (Fin (C.rank (n + 1)) → F) := by rw [hr]; infer_instance
                exact Subsingleton.elim _ _)⟩⟩
      s := fun n =>
        if hm1 : n = -1 then hm1.symm ▸ sm1 else 0
      hs := fun n y => by
        by_cases hm1 : n = -1
        · subst hm1; ext i
          let y' : Fin 1 → F := y
          change dF C (-1 + 1) (sm1 y') i = (Bm1 y').1 i
          have h0 : dF C (-1 + 1) (sm1 y') i = algebraMap R F a * (sm1 y' ⟨0, by simp [C, mulComplex]⟩) :=
            hdF0 (sm1 y') i
          rw [h0]
          change algebraMap R F a * ((algebraMap R F a)⁻¹ * y' 0) = y' 0
          rw [← mul_assoc, mul_inv_cancel₀ haF, one_mul]
        · simp only [dif_neg hm1]
          have h0 : (if n = -1 then 1 else 0) = 0 := if_neg hm1
          have hsub : Subsingleton (Fin (if n = -1 then 1 else 0) → F) := by rw [h0]; infer_instance
          rw [Subsingleton.elim y 0, map_zero, map_zero]; rfl }
  have hsup : SupportIn C 0 1 := fun n hn => by
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    simp [C, mulComplex, h0, h1]
  rw [tau_eq_tauWith hM E hsup (le_refl (-2 : ℤ)) (le_refl (1 : ℤ)) (by omega)]
  unfold tauWith
  have hIcc : Finset.Icc (-2 : ℤ) 1 = {-2, -1, 0, 1} := by decide
  rw [hIcc]
  have h0 : detMod (R := R) (E.L hM 0) = 1 := detMod_L_eq_one_of_rank_zero hM E (by simp [mulComplex])
  have h1 : detMod (R := R) (E.L hM 1) = 1 := detMod_L_eq_one_of_rank_zero hM E (by simp [mulComplex])
  have hm2 : detMod (R := R) (E.L hM (-2)) = 1 := by
    have hdim1 : E.k (-2 + 1) + E.k (-2) = 1 := by simp [E]
    have hdim2 : C.rank (-2 + 1 + 1) = 1 := by simp [C, mulComplex]
    let φm2 : (Fin 1 → F) ≃ₗ[F] (Fin 1 → F) :=
      (LinearEquiv.funCongrLeft F F (finCongr hdim1)).trans
        ((E.L hM (-2)).trans (LinearEquiv.funCongrLeft F F (finCongr hdim2.symm)))
    have hdet_eq : detMod (R := R) (E.L hM (-2)) = detMod (R := R) φm2 := by
      dsimp only [φm2]
      rw [detMod_trans, detMod_trans, detMod_funCongrLeft, detMod_funCongrLeft]
      simp
    have hφm2 : φm2 = LinearEquiv.refl F (Fin 1 → F) := by
      apply LinearEquiv.ext; intro v; ext i
      rw [Fin.eq_zero i]
      change (E.B (-1) _).1 _ + E.s (-2) _ _ = v 0
      have hs0 : E.s (-2) = 0 := by simp [E]
      rw [hs0, LinearMap.zero_apply, Pi.zero_apply, add_zero]
      change v (finCongr hdim1 (Fin.castAdd (E.k (-2)) (0 : Fin 1))) = v 0
      rw [Fin.eq_zero (finCongr hdim1 _)]
    rw [hdet_eq, hφm2, detMod_refl]
  have hm1 : detMod (R := R) (E.L hM (-1)) = (QuotientGroup.mk (unitOfNonzero R a ha))⁻¹ := by
    have hdim1 : E.k (-1 + 1) + E.k (-1) = 1 := by simp [E]
    have hdim2 : C.rank (-1 + 1 + 1) = 1 := by simp [C, mulComplex]
    let φ1 : (Fin 1 → F) ≃ₗ[F] (Fin 1 → F) :=
      (LinearEquiv.funCongrLeft F F (finCongr hdim1)).trans
        ((E.L hM (-1)).trans (LinearEquiv.funCongrLeft F F (finCongr hdim2.symm)))
    have hdet_eq : detMod (R := R) (E.L hM (-1)) = detMod (R := R) φ1 := by
      dsimp only [φ1]
      rw [detMod_trans, detMod_trans, detMod_funCongrLeft, detMod_funCongrLeft]
      simp
    rw [hdet_eq, detMod_eq_of_eq, ← QuotientGroup.mk_inv]
    congr 1; ext
    simp only [Units.val_mk0, Units.val_inv_eq_inv_val, unitOfNonzero]
    rw [← LinearMap.det_toMatrix']
    have hmat : LinearMap.toMatrix' φ1.toLinearMap = Matrix.of fun _ _ : Fin 1 => (algebraMap R F a)⁻¹ := by
      ext i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi; subst hj
      rw [LinearMap.toMatrix'_apply]
      change (E.B 0 _).1 _ + E.s (-1) _ _ = (algebraMap R F a)⁻¹
      have hB0 : ∀ x : Fin (E.k 0) → F, (E.B 0 x).1 = 0 := fun x => by
        have hsub : Subsingleton (Fin (E.k 0) → F) := by change Subsingleton (Fin 0 → F); infer_instance
        rw [Subsingleton.elim x 0, map_zero]; rfl
      rw [hB0, Pi.zero_apply, zero_add]
      have hsm1 : E.s (-1) = sm1 := by simp [E]
      rw [hsm1]
      have hidx : finCongr hdim1 (Fin.natAdd (E.k (-1 + 1)) (0 : Fin 1)) = (0 : Fin 1) := Fin.eq_zero _
      change (algebraMap R F a)⁻¹ *
          ((Pi.single (0 : Fin 1) (1 : F) : Fin 1 → F) (finCongr hdim1 (Fin.natAdd (E.k (-1 + 1)) (0 : Fin 1)))) =
        (algebraMap R F a)⁻¹
      rw [hidx, Pi.single_eq_same, mul_one]
    rw [hmat, Matrix.det_fin_one]; rfl
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    show (-2 : ℤ) ≠ -1 by omega, show (-2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 1 by omega,
    show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, show (0 : ℤ) ≠ 1 by omega,
    or_self, not_false_eq_true, hm2, hm1, h0, h1, one_zpow, one_mul, mul_one]
  have hexp : signZ (-1 : ℤ) = -1 := by decide
  rw [hexp]; simp

-- 5.7. Property C: tau is multiplicative on short exact sequences
def shuffleVec (S : Type) [CommRing S] (a1 a2 b1 b2 : ℕ) :
    (Fin ((a1 + b1) + (a2 + b2)) → S) ≃ₗ[S] (Fin ((a1 + a2) + (b1 + b2)) → S) where
  toFun v :=
    let p := splitVec S (a1 + b1) (a2 + b2) v
    let p1 := splitVec S a1 b1 p.1
    let p2 := splitVec S a2 b2 p.2
    (splitVec S (a1 + a2) (b1 + b2)).symm
      ((splitVec S a1 a2).symm (p1.1, p2.1), (splitVec S b1 b2).symm (p1.2, p2.2))
  invFun w :=
    let q := splitVec S (a1 + a2) (b1 + b2) w
    let q1 := splitVec S a1 a2 q.1
    let q2 := splitVec S b1 b2 q.2
    (splitVec S (a1 + b1) (a2 + b2)).symm
      ((splitVec S a1 b1).symm (q1.1, q2.1), (splitVec S a2 b2).symm (q1.2, q2.2))
  map_add' v1 v2 := by
    apply (splitVec S (a1 + a2) (b1 + b2)).injective
    dsimp only; simp only [map_add, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · apply (splitVec S a1 a2).injective
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearEquiv.apply_symm_apply]; rfl
    · apply (splitVec S b1 b2).injective
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearEquiv.apply_symm_apply]; rfl
  map_smul' c v := by
    apply (splitVec S (a1 + a2) (b1 + b2)).injective
    dsimp only; simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · apply (splitVec S a1 a2).injective
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearEquiv.apply_symm_apply]; rfl
    · apply (splitVec S b1 b2).injective
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearEquiv.apply_symm_apply]; rfl
  left_inv v := by
    apply (splitVec S (a1 + b1) (a2 + b2)).injective
    dsimp only; simp only [LinearEquiv.apply_symm_apply]
    ext i
    · have h1 := (splitVec S a1 b1).symm_apply_apply (splitVec S (a1 + b1) (a2 + b2) v).1
      exact congr_fun h1 i
    · have h2 := (splitVec S a2 b2).symm_apply_apply (splitVec S (a1 + b1) (a2 + b2) v).2
      exact congr_fun h2 i
  right_inv w := by
    apply (splitVec S (a1 + a2) (b1 + b2)).injective
    dsimp only; simp only [LinearEquiv.apply_symm_apply]
    ext i
    · have h1 := (splitVec S a1 a2).symm_apply_apply (splitVec S (a1 + a2) (b1 + b2) w).1
      exact congr_fun h1 i
    · have h2 := (splitVec S b1 b2).symm_apply_apply (splitVec S (a1 + a2) (b1 + b2) w).2
      exact congr_fun h2 i

lemma detMod_shuffleVec [IsDomain R] (a1 a2 b1 b2 : ℕ) :
    detMod (R := R) (shuffleVec (FractionRing R) a1 a2 b1 b2) = 1 :=
  detMod_baseChange (shuffleVec R a1 a2 b1 b2) (shuffleVec (FractionRing R) a1 a2 b1 b2) <| fun v => by
    ext k
    simp only [shuffleVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, splitVec,
      LinearEquiv.coe_symm_mk]
    cases hk : finSumFinEquiv.symm k with
    | inl i =>
      simp only [Sum.elim_inl]
      cases hi : finSumFinEquiv.symm i with
      | inl t => rfl
      | inr t => rfl
    | inr j =>
      simp only [Sum.elim_inr]
      cases hj : finSumFinEquiv.symm j with
      | inl t => rfl
      | inr t => rfl

set_option maxHeartbeats 800000 in
lemma tau_mul_of_ses [IsDomain R] {C' C C'' : BoundedFreeComplex R}
    (hC' : IsExactOverF C') (hC : IsExactOverF C) (hC'' : IsExactOverF C'')
    (S : ShortExactSeq C' C C'') :
    tau C hC = tau C' hC' * tau C'' hC'' := by
  let F := FractionRing R
  -- Step 1: Split each 0 -> C'_n -> C_n -> C''_n -> 0 over R
  have hsec : ∀ (n : ℤ) (j : Fin (C''.rank n)), ∃ u : Fin (C.rank n) → R,
      S.p.f n u = Pi.single j 1 := fun n j => S.surj n (Pi.single j 1)
  choose σu hσu using fun n => hsec n
  let σ : ∀ n, (Fin (C''.rank n) → R) →ₗ[R] (Fin (C.rank n) → R) := fun n =>
    { toFun := fun y => ∑ j, y j • σu n j
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, mul_smul] }
  have hpσ : ∀ (n : ℤ) (y : Fin (C''.rank n) → R), S.p.f n (σ n y) = y := by
    intro n
    have hlin : (S.p.f n).comp (σ n) = LinearMap.id := by
      apply (Pi.basisFun R (Fin (C''.rank n))).ext; intro j
      rw [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply]
      change S.p.f n (∑ t, (Pi.single j (1 : R) : Fin (C''.rank n) → R) t • σu n t) = Pi.single j 1
      rw [Finset.sum_eq_single j]
      · simp [hσu n j]
      · intro t _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact LinearMap.congr_fun hlin
  let eSplitR : ∀ n, (Fin (C'.rank n + C''.rank n) → R) ≃ₗ[R] (Fin (C.rank n) → R) := fun n =>
    let f : (Fin (C'.rank n + C''.rank n) → R) →ₗ[R] (Fin (C.rank n) → R) :=
      { toFun := fun v =>
          let p := splitVec R (C'.rank n) (C''.rank n) v
          S.i.f n p.1 + σ n p.2
        map_add' := fun _ _ => by dsimp only; simp [map_add]; abel
        map_smul' := fun _ _ => by dsimp only; simp [map_smul, smul_add] }
    LinearEquiv.ofBijective f <| by
      constructor
      · intro v1 v2 h
        have hsub : f (v1 - v2) = 0 := by rw [map_sub, h, sub_self]
        set p := splitVec R (C'.rank n) (C''.rank n) (v1 - v2)
        have h0 : S.i.f n p.1 + σ n p.2 = 0 := hsub
        have hp0 := congr_arg (S.p.f n) h0
        have hpi : S.p.f n (S.i.f n p.1) = 0 := by
          have : S.i.f n p.1 ∈ LinearMap.ker (S.p.f n) := by rw [← S.exact n]; exact ⟨p.1, rfl⟩
          exact this
        rw [map_add, hpi, zero_add, hpσ, map_zero] at hp0
        rw [hp0, map_zero, add_zero] at h0
        have hp1 : p.1 = 0 := S.inj n (h0.trans (map_zero _).symm)
        exact sub_eq_zero.mp ((splitVec R (C'.rank n) (C''.rank n)).injective
          ((Prod.ext hp1 hp0).trans (map_zero _).symm))
      · intro w
        let y := S.p.f n w
        have hker : w - σ n y ∈ LinearMap.ker (S.p.f n) := by
          rw [LinearMap.mem_ker, map_sub, hpσ, sub_self]
        rw [← S.exact n] at hker
        obtain ⟨x, hx⟩ := hker
        refine ⟨(splitVec R (C'.rank n) (C''.rank n)).symm (x, y), ?_⟩
        change S.i.f n (splitVec R _ _ ((splitVec R _ _).symm (x, y))).1 +
          σ n (splitVec R _ _ ((splitVec R _ _).symm (x, y))).2 = w
        rw [LinearEquiv.apply_symm_apply, hx, sub_add_cancel]
  -- Step 2: Base change i, p, σ, eSplitR to F
  let iF : ∀ n, (Fin (C'.rank n) → F) →ₗ[F] (Fin (C.rank n) → F) := fun n =>
    Matrix.toLin' ((LinearMap.toMatrix' (S.i.f n)).map (algebraMap R F))
  let pF : ∀ n, (Fin (C.rank n) → F) →ₗ[F] (Fin (C''.rank n) → F) := fun n =>
    Matrix.toLin' ((LinearMap.toMatrix' (S.p.f n)).map (algebraMap R F))
  let σF : ∀ n, (Fin (C''.rank n) → F) →ₗ[F] (Fin (C.rank n) → F) := fun n =>
    Matrix.toLin' ((LinearMap.toMatrix' (σ n)).map (algebraMap R F))
  have hiF_alg : ∀ (n : ℤ) (v : Fin (C'.rank n) → R),
      iF n (fun t => algebraMap R F (v t)) = fun j => algebraMap R F (S.i.f n v j) := by
    intro n v; ext j
    change (((LinearMap.toMatrix' (S.i.f n)).map (algebraMap R F)).mulVec _) j = _
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∀ t, ((LinearMap.toMatrix' (S.i.f n)).map (algebraMap R F)) j t * algebraMap R F (v t) =
        algebraMap R F (LinearMap.toMatrix' (S.i.f n) j t * v t) := fun t => by simp [Matrix.map_apply, map_mul]
    simp_rw [h1, ← map_sum]; congr 1
    exact congr_fun (LinearMap.toMatrix'_mulVec (S.i.f n) v) j
  have hpF_alg : ∀ (n : ℤ) (v : Fin (C.rank n) → R),
      pF n (fun t => algebraMap R F (v t)) = fun j => algebraMap R F (S.p.f n v j) := by
    intro n v; ext j
    change (((LinearMap.toMatrix' (S.p.f n)).map (algebraMap R F)).mulVec _) j = _
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∀ t, ((LinearMap.toMatrix' (S.p.f n)).map (algebraMap R F)) j t * algebraMap R F (v t) =
        algebraMap R F (LinearMap.toMatrix' (S.p.f n) j t * v t) := fun t => by simp [Matrix.map_apply, map_mul]
    simp_rw [h1, ← map_sum]; congr 1
    exact congr_fun (LinearMap.toMatrix'_mulVec (S.p.f n) v) j
  have hσF_alg : ∀ (n : ℤ) (v : Fin (C''.rank n) → R),
      σF n (fun t => algebraMap R F (v t)) = fun j => algebraMap R F (σ n v j) := by
    intro n v; ext j
    change (((LinearMap.toMatrix' (σ n)).map (algebraMap R F)).mulVec _) j = _
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∀ t, ((LinearMap.toMatrix' (σ n)).map (algebraMap R F)) j t * algebraMap R F (v t) =
        algebraMap R F (LinearMap.toMatrix' (σ n) j t * v t) := fun t => by simp [Matrix.map_apply, map_mul]
    simp_rw [h1, ← map_sum]; congr 1
    exact congr_fun (LinearMap.toMatrix'_mulVec (σ n) v) j
  have hpFiF : ∀ (n : ℤ) (x : Fin (C'.rank n) → F), pF n (iF n x) = 0 := by
    intro n
    have hlin : (pF n).comp (iF n) = 0 := by
      apply (Pi.basisFun F (Fin (C'.rank n))).ext; intro k
      have h1 : (Pi.basisFun F (Fin (C'.rank n))) k =
          fun t => algebraMap R F ((Pi.single k (1 : R) : Fin (C'.rank n) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [LinearMap.comp_apply, LinearMap.zero_apply, h1, hiF_alg, hpF_alg]
      ext j
      have hker : S.i.f n (Pi.single k (1 : R)) ∈ LinearMap.ker (S.p.f n) := by
        rw [← S.exact n]; exact ⟨Pi.single k 1, rfl⟩
      rw [LinearMap.mem_ker] at hker; rw [hker]; simp
    exact LinearMap.congr_fun hlin
  have hpFσF : ∀ (n : ℤ) (y : Fin (C''.rank n) → F), pF n (σF n y) = y := by
    intro n
    have hlin : (pF n).comp (σF n) = LinearMap.id := by
      apply (Pi.basisFun F (Fin (C''.rank n))).ext; intro k
      have h1 : (Pi.basisFun F (Fin (C''.rank n))) k =
          fun t => algebraMap R F ((Pi.single k (1 : R) : Fin (C''.rank n) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [LinearMap.comp_apply, LinearMap.id_apply, h1, hσF_alg, hpF_alg, hpσ]
    exact LinearMap.congr_fun hlin
  let eSplitF : ∀ n, (Fin (C'.rank n + C''.rank n) → F) ≃ₗ[F] (Fin (C.rank n) → F) := fun n =>
    LinearEquiv.ofLinear
      (Matrix.toLin' ((LinearMap.toMatrix' (eSplitR n).toLinearMap).map (algebraMap R F)))
      (Matrix.toLin' ((LinearMap.toMatrix' (eSplitR n).symm.toLinearMap).map (algebraMap R F)))
      (by
        apply LinearMap.ext; intro v
        have hmat : ((LinearMap.toMatrix' (eSplitR n).toLinearMap).map (algebraMap R F)) *
            ((LinearMap.toMatrix' (eSplitR n).symm.toLinearMap).map (algebraMap R F)) = 1 := by
          rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
          have : (eSplitR n).toLinearMap.comp (eSplitR n).symm.toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro x; exact (eSplitR n).apply_symm_apply x
          rw [this, LinearMap.toMatrix'_id]
          ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        change (((LinearMap.toMatrix' (eSplitR n).toLinearMap).map (algebraMap R F)).mulVec
          (((LinearMap.toMatrix' (eSplitR n).symm.toLinearMap).map (algebraMap R F)).mulVec v)) = v
        rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec])
      (by
        apply LinearMap.ext; intro v
        have hmat : ((LinearMap.toMatrix' (eSplitR n).symm.toLinearMap).map (algebraMap R F)) *
            ((LinearMap.toMatrix' (eSplitR n).toLinearMap).map (algebraMap R F)) = 1 := by
          rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
          have : (eSplitR n).symm.toLinearMap.comp (eSplitR n).toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro x; exact (eSplitR n).symm_apply_apply x
          rw [this, LinearMap.toMatrix'_id]
          ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        change (((LinearMap.toMatrix' (eSplitR n).symm.toLinearMap).map (algebraMap R F)).mulVec
          (((LinearMap.toMatrix' (eSplitR n).toLinearMap).map (algebraMap R F)).mulVec v)) = v
        rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec])
  have heSplitF_alg : ∀ (n : ℤ) (v : Fin (C'.rank n + C''.rank n) → R),
      eSplitF n (fun t => algebraMap R F (v t)) = fun j => algebraMap R F (eSplitR n v j) := by
    intro n v; ext j
    change (((LinearMap.toMatrix' (eSplitR n).toLinearMap).map (algebraMap R F)).mulVec _) j = _
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∀ t, ((LinearMap.toMatrix' (eSplitR n).toLinearMap).map (algebraMap R F)) j t * algebraMap R F (v t) =
        algebraMap R F (LinearMap.toMatrix' (eSplitR n).toLinearMap j t * v t) := fun t => by simp [Matrix.map_apply, map_mul]
    simp_rw [h1, ← map_sum]; congr 1
    exact congr_fun (LinearMap.toMatrix'_mulVec (eSplitR n).toLinearMap v) j
  have heSplitF_eq : ∀ (n : ℤ) (v : Fin (C'.rank n + C''.rank n) → F),
      eSplitF n v = iF n (splitVec F (C'.rank n) (C''.rank n) v).1 +
        σF n (splitVec F (C'.rank n) (C''.rank n) v).2 := by
    intro n
    let rhs : (Fin (C'.rank n + C''.rank n) → F) →ₗ[F] (Fin (C.rank n) → F) :=
      { toFun := fun v => iF n (splitVec F (C'.rank n) (C''.rank n) v).1 +
          σF n (splitVec F (C'.rank n) (C''.rank n) v).2
        map_add' := fun _ _ => by simp [map_add]; abel
        map_smul' := fun _ _ => by simp [map_smul, smul_add] }
    have hlin : (eSplitF n).toLinearMap = rhs := by
      apply (Pi.basisFun F (Fin (C'.rank n + C''.rank n))).ext; intro j
      have h1 : (Pi.basisFun F (Fin (C'.rank n + C''.rank n))) j =
          fun t => algebraMap R F ((Pi.single j (1 : R) : Fin (C'.rank n + C''.rank n) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [h1]
      change eSplitF n (fun t => algebraMap R F ((Pi.single j (1 : R) : Fin (C'.rank n + C''.rank n) → R) t)) =
        iF n (fun t => algebraMap R F ((splitVec R _ _ (Pi.single j (1 : R))).1 t)) +
        σF n (fun t => algebraMap R F ((splitVec R _ _ (Pi.single j (1 : R))).2 t))
      rw [heSplitF_alg, hiF_alg, hσF_alg]
      ext i
      change algebraMap R F (S.i.f n (splitVec R _ _ (Pi.single j (1 : R))).1 i +
          σ n (splitVec R _ _ (Pi.single j (1 : R))).2 i) = _
      rw [map_add]; rfl
    exact LinearMap.congr_fun hlin
  have hiF_inj : ∀ n, Function.Injective (iF n) := by
    intro n x1 x2 h
    have h1 : eSplitF n ((splitVec F (C'.rank n) (C''.rank n)).symm (x1, 0)) =
        eSplitF n ((splitVec F (C'.rank n) (C''.rank n)).symm (x2, 0)) := by
      rw [heSplitF_eq, heSplitF_eq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h]
    have h2 := (splitVec F (C'.rank n) (C''.rank n)).symm.injective ((eSplitF n).injective h1)
    exact congr_arg Prod.fst h2
  have hker_pF : ∀ (n : ℤ) (w : Fin (C.rank n) → F), pF n w = 0 → ∃ x, iF n x = w := by
    intro n w hw
    let p := splitVec F (C'.rank n) (C''.rank n) ((eSplitF n).symm w)
    have heq : iF n p.1 + σF n p.2 = w := by
      have h1 := (eSplitF n).apply_symm_apply w
      rwa [heSplitF_eq] at h1
    have hp2 : p.2 = 0 := by
      have h1 := congr_arg (pF n) heq
      rw [map_add, hpFiF, zero_add, hpFσF, hw] at h1
      exact h1
    rw [hp2, map_zero, add_zero] at heq
    exact ⟨p.1, heq⟩
  have hcomm_iF : ∀ (n : ℤ) (x : Fin (C'.rank (n + 1)) → F),
      dF C n (iF (n + 1) x) = iF n (dF C' n x) := by
    intro n
    have hlin : (dF C n).comp (iF (n + 1)) = (iF n).comp (dF C' n) := by
      apply (Pi.basisFun F (Fin (C'.rank (n + 1)))).ext; intro k
      have h1 : (Pi.basisFun F (Fin (C'.rank (n + 1)))) k =
          fun t => algebraMap R F ((Pi.single k (1 : R) : Fin (C'.rank (n + 1)) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, hiF_alg, dF_comp_algebraMap, dF_comp_algebraMap, hiF_alg]
      ext j
      exact congr_arg (algebraMap R F) (congr_fun (LinearMap.congr_fun (S.i.comm n) (Pi.single k (1 : R))) j)
    exact LinearMap.congr_fun hlin
  have hcomm_pF : ∀ (n : ℤ) (v : Fin (C.rank (n + 1)) → F),
      dF C'' n (pF (n + 1) v) = pF n (dF C n v) := by
    intro n
    have hlin : (dF C'' n).comp (pF (n + 1)) = (pF n).comp (dF C n) := by
      apply (Pi.basisFun F (Fin (C.rank (n + 1)))).ext; intro k
      have h1 : (Pi.basisFun F (Fin (C.rank (n + 1)))) k =
          fun t => algebraMap R F ((Pi.single k (1 : R) : Fin (C.rank (n + 1)) → R) t) := by
        ext t; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, hpF_alg, dF_comp_algebraMap, dF_comp_algebraMap, hpF_alg]
      ext j
      exact congr_arg (algebraMap R F) (congr_fun (LinearMap.congr_fun (S.p.comm n) (Pi.single k (1 : R))) j)
    exact LinearMap.congr_fun hlin
  -- Step 3: Pick ExactChoices E' for C' and E'' for C'', lift ker (dF C'' n) to ker (dF C n)
  obtain ⟨E'⟩ := ExactChoice.exists hC'
  obtain ⟨E''⟩ := ExactChoice.exists hC''
  have hlift_ker : ∀ (n : ℤ) (j : Fin (E''.k n)),
      ∃ z : LinearMap.ker (dF C n), pF (n + 1) z.1 = (E''.B n (Pi.single j 1)).1 := by
    intro n j
    let z0 := σF (n + 1) (E''.B n (Pi.single j 1)).1
    have hpz0 : pF (n + 1) z0 = (E''.B n (Pi.single j 1)).1 := hpFσF (n + 1) _
    have hpdz0 : pF n (dF C n z0) = 0 := by
      rw [← hcomm_pF, hpz0]; exact (E''.B n (Pi.single j 1)).2
    obtain ⟨w', hw'⟩ := hker_pF n (dF C n z0) hpdz0
    -- w' ∈ ker (dF C' (n - 1)) = range (dF C' n)
    have hw'_mem : w' ∈ LinearMap.range (dF C' n) := by
      have hcast : ∀ (m : ℤ) (w : Fin (C'.rank (m + 1)) → F) (z : Fin (C.rank (m + 1 + 1)) → F),
          iF (m + 1) w = dF C (m + 1) z → w ∈ LinearMap.range (dF C' (m + 1)) := by
        intro m w z hiz
        have hker' : w ∈ LinearMap.ker (dF C' m) := by
          rw [LinearMap.mem_ker]
          apply hiF_inj m
          rw [← hcomm_iF m w, hiz, map_zero]
          exact LinearMap.congr_fun (dF_comp C m) z
        rwa [hC' m]
      have hmn : (n - 1) + 1 = n := by omega
      have htr : ∀ (a b : ℤ) (hab : a = b) (w : Fin (C'.rank b) → F) (z : Fin (C.rank (b + 1)) → F),
          iF b w = dF C b z →
          (∀ (w0 : Fin (C'.rank a) → F) (z0 : Fin (C.rank (a + 1)) → F),
            iF a w0 = dF C a z0 → w0 ∈ LinearMap.range (dF C' a)) →
          w ∈ LinearMap.range (dF C' b) := by
        rintro a _ rfl w z hiz h; exact h w z hiz
      exact htr (n - 1 + 1) n hmn w' z0 hw' (hcast (n - 1))
    obtain ⟨u', hu'⟩ := hw'_mem
    refine ⟨⟨z0 - iF (n + 1) u', ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hcomm_iF, hu', hw', sub_self]
    · rw [map_sub, hpz0, hpFiF, sub_zero]
  choose zker hzker using fun n => hlift_ker n
  let Blift : ∀ n, (Fin (E''.k n) → F) →ₗ[F] LinearMap.ker (dF C n) := fun n =>
    { toFun := fun y => ∑ j, y j • zker n j
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, mul_smul] }
  have hBlift : ∀ (n : ℤ) (y : Fin (E''.k n) → F), pF (n + 1) (Blift n y).1 = (E''.B n y).1 := by
    intro n
    have hlin : (pF (n + 1)).comp ((LinearMap.ker (dF C n)).subtype.comp (Blift n)) =
        (LinearMap.ker (dF C'' n)).subtype.comp (E''.B n).toLinearMap := by
      apply (Pi.basisFun F (Fin (E''.k n))).ext; intro j
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Pi.basisFun_apply]
      change pF (n + 1) (∑ t, (Pi.single j (1 : F) : Fin (E''.k n) → F) t • zker n t).1 = (E''.B n (Pi.single j 1)).1
      rw [Finset.sum_eq_single j]
      · simp [hzker n j]
      · intro t _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact LinearMap.congr_fun hlin
  -- Lift Blift n (Pi.single j 1) through dF C (n + 1)
  have hlift_s : ∀ (n : ℤ) (j : Fin (E''.k n)),
      ∃ u : Fin (C.rank (n + 1 + 1)) → F, dF C (n + 1) u = (Blift n (Pi.single j 1)).1 := by
    intro n j
    have hmem : ((Blift n (Pi.single j 1)).1 : Fin (C.rank (n + 1)) → F) ∈ LinearMap.range (dF C (n + 1)) := by
      rw [hC n]; exact (Blift n (Pi.single j 1)).2
    exact hmem
  choose us hus using fun n => hlift_s n
  let slift : ∀ n, (Fin (E''.k n) → F) →ₗ[F] (Fin (C.rank (n + 1 + 1)) → F) := fun n =>
    { toFun := fun y => ∑ j, y j • us n j
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, mul_smul] }
  have hslift : ∀ (n : ℤ) (y : Fin (E''.k n) → F), dF C (n + 1) (slift n y) = (Blift n y).1 := by
    intro n
    have hlin : (dF C (n + 1)).comp (slift n) = (LinearMap.ker (dF C n)).subtype.comp (Blift n) := by
      apply (Pi.basisFun F (Fin (E''.k n))).ext; intro j
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.basisFun_apply]
      change dF C (n + 1) (∑ t, (Pi.single j (1 : F) : Fin (E''.k n) → F) t • us n t) = (Blift n (Pi.single j 1)).1
      rw [Finset.sum_eq_single j]
      · simp [hus n j]
      · intro t _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact LinearMap.congr_fun hlin
  -- Step 4: Build ExactChoice E for C and E''2 for C'' (using pF ∘ slift)
  let E''2 : ExactChoice C'' :=
    { k := E''.k
      B := E''.B
      s := fun n => (pF (n + 1 + 1)).comp (slift n)
      hs := fun n y => by
        change dF C'' (n + 1) (pF (n + 1 + 1) (slift n y)) = (E''.B n y).1
        rw [hcomm_pF, hslift, hBlift] }
  let E : ExactChoice C :=
    { k := fun n => E'.k n + E''.k n
      B := fun n =>
        let f : (Fin (E'.k n + E''.k n) → F) →ₗ[F] LinearMap.ker (dF C n) :=
          { toFun := fun v =>
              let p := splitVec F (E'.k n) (E''.k n) v
              ⟨iF (n + 1) (E'.B n p.1).1 + (Blift n p.2).1, by
                rw [LinearMap.mem_ker, map_add, hcomm_iF, (E'.B n p.1).2, map_zero, zero_add]
                exact (Blift n p.2).2⟩
            map_add' := fun _ _ => Subtype.ext (by dsimp only; simp [map_add]; abel)
            map_smul' := fun _ _ => Subtype.ext (by dsimp only; simp [map_smul, smul_add]) }
        LinearEquiv.ofBijective f <| by
          constructor
          · intro v1 v2 h
            have hsub : f (v1 - v2) = 0 := by rw [map_sub, h, sub_self]
            set p := splitVec F (E'.k n) (E''.k n) (v1 - v2)
            have h0 : iF (n + 1) (E'.B n p.1).1 + (Blift n p.2).1 = 0 := congr_arg Subtype.val hsub
            have hp0 := congr_arg (pF (n + 1)) h0
            rw [map_add, hpFiF, zero_add, hBlift, map_zero] at hp0
            have hp2 : p.2 = 0 := (E''.B n).injective (by apply Subtype.ext; simpa using hp0)
            rw [hp2, map_zero, ZeroMemClass.coe_zero, add_zero] at h0
            have hp1 : p.1 = 0 := (E'.B n).injective (by apply Subtype.ext; simpa using hiF_inj (n + 1) (h0.trans (map_zero _).symm))
            exact sub_eq_zero.mp ((splitVec F (E'.k n) (E''.k n)).injective
              ((Prod.ext hp1 hp2).trans (map_zero _).symm))
          · rintro ⟨w, hw⟩
            have hpw : pF (n + 1) w ∈ LinearMap.ker (dF C'' n) := by
              rw [LinearMap.mem_ker, hcomm_pF, hw, map_zero]
            let y := (E''.B n).symm ⟨pF (n + 1) w, hpw⟩
            have hdiff_ker : pF (n + 1) (w - (Blift n y).1) = 0 := by
              rw [map_sub, hBlift]
              have hBy : (E''.B n y).1 = pF (n + 1) w :=
                congr_arg Subtype.val ((E''.B n).apply_symm_apply ⟨pF (n + 1) w, hpw⟩)
              rw [hBy, sub_self]
            obtain ⟨u', hu'⟩ := hker_pF (n + 1) (w - (Blift n y).1) hdiff_ker
            have hu'_ker : u' ∈ LinearMap.ker (dF C' n) := by
              rw [LinearMap.mem_ker]
              apply hiF_inj n
              rw [← hcomm_iF, hu', map_sub, hw, (Blift n y).2, sub_self, map_zero]
            let x := (E'.B n).symm ⟨u', hu'_ker⟩
            refine ⟨(splitVec F (E'.k n) (E''.k n)).symm (x, y), Subtype.ext ?_⟩
            change iF (n + 1) (E'.B n (splitVec F _ _ ((splitVec F _ _).symm (x, y))).1).1 +
              (Blift n (splitVec F _ _ ((splitVec F _ _).symm (x, y))).2).1 = w
            rw [LinearEquiv.apply_symm_apply]
            have hBx : (E'.B n x).1 = u' := congr_arg Subtype.val ((E'.B n).apply_symm_apply ⟨u', hu'_ker⟩)
            rw [hBx, hu', sub_add_cancel]
      s := fun n =>
        { toFun := fun v =>
            let p := splitVec F (E'.k n) (E''.k n) v
            iF (n + 1 + 1) (E'.s n p.1) + slift n p.2
          map_add' := fun _ _ => by dsimp only; simp [map_add]; abel
          map_smul' := fun _ _ => by dsimp only; simp [map_smul, smul_add] }
      hs := fun n v => by
        change dF C (n + 1) (iF (n + 1 + 1) (E'.s n (splitVec F _ _ v).1) + slift n (splitVec F _ _ v).2) =
          iF (n + 1) (E'.B n (splitVec F _ _ v).1).1 + (Blift n (splitVec F _ _ v).2).1
        rw [map_add, hcomm_iF, E'.hs n, hslift] }
  -- Step 5: For every n, detMod (E.L hC n) = detMod (E'.L hC' n) * detMod (E''2.L hC'' n)
  have hdet_step : ∀ n : ℤ,
      detMod (R := R) (E.L hC n) = detMod (R := R) (E'.L hC' n) * detMod (R := R) (E''2.L hC'' n) := by
    intro n
    let shuf := shuffleVec F (E'.k (n + 1)) (E''.k (n + 1)) (E'.k n) (E''.k n)
    let φ := shuf.trans ((E.L hC n).trans (eSplitF (n + 1 + 1)).symm)
    have hdetφ : detMod (R := R) φ = detMod (R := R) (E.L hC n) := by
      dsimp only [φ]
      rw [detMod_trans, detMod_trans, detMod_shuffleVec, detMod_symm,
        detMod_baseChange (eSplitR (n + 1 + 1)) (eSplitF (n + 1 + 1)) (heSplitF_alg (n + 1 + 1))]
      simp
    rw [← hdetφ]
    apply detMod_blockUpper φ (E'.L hC' n) (E''2.L hC'' n)
    · intro x
      apply (eSplitF (n + 1 + 1)).injective
      dsimp only [φ]
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      rw [heSplitF_eq, LinearEquiv.apply_symm_apply, map_zero, add_zero]
      have hsh : shuf ((splitVec F _ _).symm (x, 0)) =
          (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm
            ((splitVec F (E'.k (n + 1)) (E''.k (n + 1))).symm ((splitVec F (E'.k (n + 1)) (E'.k n) x).1, 0),
             (splitVec F (E'.k n) (E''.k n)).symm ((splitVec F (E'.k (n + 1)) (E'.k n) x).2, 0)) := by
        change (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm _ = _
        simp only [LinearEquiv.apply_symm_apply, map_zero]; rfl
      rw [hsh]
      change (iF (n + 1 + 1) (E'.B (n + 1) (splitVec F (E'.k (n + 1)) (E''.k (n + 1))
          (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)
            ((splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm
              ((splitVec F (E'.k (n + 1)) (E''.k (n + 1))).symm ((splitVec F (E'.k (n + 1)) (E'.k n) x).1, 0),
               (splitVec F (E'.k n) (E''.k n)).symm ((splitVec F (E'.k (n + 1)) (E'.k n) x).2, 0)))).1).1).1 +
        (Blift (n + 1) (splitVec F (E'.k (n + 1)) (E''.k (n + 1))
          (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)
            ((splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm
              ((splitVec F (E'.k (n + 1)) (E''.k (n + 1))).symm ((splitVec F (E'.k (n + 1)) (E'.k n) x).1, 0),
               (splitVec F (E'.k n) (E''.k n)).symm ((splitVec F (E'.k (n + 1)) (E'.k n) x).2, 0)))).1).2).1) +
        (iF (n + 1 + 1) (E'.s n (splitVec F (E'.k n) (E''.k n)
          (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)
            ((splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm
              ((splitVec F (E'.k (n + 1)) (E''.k (n + 1))).symm ((splitVec F (E'.k (n + 1)) (E'.k n) x).1, 0),
               (splitVec F (E'.k n) (E''.k n)).symm ((splitVec F (E'.k (n + 1)) (E'.k n) x).2, 0)))).2).1) +
         slift n (splitVec F (E'.k n) (E''.k n)
          (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)
            ((splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm
              ((splitVec F (E'.k (n + 1)) (E''.k (n + 1))).symm ((splitVec F (E'.k (n + 1)) (E'.k n) x).1, 0),
               (splitVec F (E'.k n) (E''.k n)).symm ((splitVec F (E'.k (n + 1)) (E'.k n) x).2, 0)))).2).2) = _
      simp only [LinearEquiv.apply_symm_apply, map_zero, ZeroMemClass.coe_zero, add_zero]
      rw [← map_add]; rfl
    · intro y
      set u := φ ((splitVec F (E'.k (n + 1) + E'.k n) (E''.k (n + 1) + E''.k n)).symm (0, y))
      have hu : eSplitF (n + 1 + 1) u =
          E.L hC n (shuf ((splitVec F (E'.k (n + 1) + E'.k n) (E''.k (n + 1) + E''.k n)).symm (0, y))) :=
        (eSplitF (n + 1 + 1)).apply_symm_apply _
      have hp := congr_arg (pF (n + 1 + 1)) hu
      rw [heSplitF_eq, map_add, hpFiF, zero_add, hpFσF] at hp
      rw [hp]
      have hsh : shuf ((splitVec F _ _).symm (0, y)) =
          (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm
            ((splitVec F (E'.k (n + 1)) (E''.k (n + 1))).symm (0, (splitVec F (E''.k (n + 1)) (E''.k n) y).1),
             (splitVec F (E'.k n) (E''.k n)).symm (0, (splitVec F (E''.k (n + 1)) (E''.k n) y).2)) := by
        change (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm _ = _
        simp only [LinearEquiv.apply_symm_apply, map_zero]; rfl
      rw [hsh]
      change pF (n + 1 + 1) ((iF (n + 1 + 1) (E'.B (n + 1) (splitVec F (E'.k (n + 1)) (E''.k (n + 1))
          (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)
            ((splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm
              ((splitVec F (E'.k (n + 1)) (E''.k (n + 1))).symm (0, (splitVec F (E''.k (n + 1)) (E''.k n) y).1),
               (splitVec F (E'.k n) (E''.k n)).symm (0, (splitVec F (E''.k (n + 1)) (E''.k n) y).2)))).1).1).1 +
        (Blift (n + 1) (splitVec F (E'.k (n + 1)) (E''.k (n + 1))
          (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)
            ((splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm
              ((splitVec F (E'.k (n + 1)) (E''.k (n + 1))).symm (0, (splitVec F (E''.k (n + 1)) (E''.k n) y).1),
               (splitVec F (E'.k n) (E''.k n)).symm (0, (splitVec F (E''.k (n + 1)) (E''.k n) y).2)))).1).2).1) +
        (iF (n + 1 + 1) (E'.s n (splitVec F (E'.k n) (E''.k n)
          (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)
            ((splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm
              ((splitVec F (E'.k (n + 1)) (E''.k (n + 1))).symm (0, (splitVec F (E''.k (n + 1)) (E''.k n) y).1),
               (splitVec F (E'.k n) (E''.k n)).symm (0, (splitVec F (E''.k (n + 1)) (E''.k n) y).2)))).2).1) +
         slift n (splitVec F (E'.k n) (E''.k n)
          (splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)
            ((splitVec F (E'.k (n + 1) + E''.k (n + 1)) (E'.k n + E''.k n)).symm
              ((splitVec F (E'.k (n + 1)) (E''.k (n + 1))).symm (0, (splitVec F (E''.k (n + 1)) (E''.k n) y).1),
               (splitVec F (E'.k n) (E''.k n)).symm (0, (splitVec F (E''.k (n + 1)) (E''.k n) y).2)))).2).2)) =
        (E''.B (n + 1) (splitVec F (E''.k (n + 1)) (E''.k n) y).1).1 +
        pF (n + 1 + 1) (slift n (splitVec F (E''.k (n + 1)) (E''.k n) y).2)
      simp only [LinearEquiv.apply_symm_apply, map_zero, ZeroMemClass.coe_zero, zero_add, map_add, hpFiF, hBlift]
  -- Step 6: Multiply over a common bound [a - 2, b]
  obtain ⟨a1, b1, hsup1⟩ := C'.bounded
  obtain ⟨a2, b2, hsup2⟩ := C.bounded
  obtain ⟨a3, b3, hsup3⟩ := C''.bounded
  let a := min (min a1 b1) (min (min a2 b2) (min a3 b3))
  let b := max (max a1 b1) (max (max a2 b2) (max a3 b3))
  have hsupC' : SupportIn C' a b := fun n hn => hsup1 n (by omega)
  have hsupC : SupportIn C a b := fun n hn => hsup2 n (by omega)
  have hsupC'' : SupportIn C'' a b := fun n hn => hsup3 n (by omega)
  rw [tau_eq_tauWith hC E hsupC (le_refl (a - 2)) (le_refl b) (by omega),
      tau_eq_tauWith hC' E' hsupC' (le_refl (a - 2)) (le_refl b) (by omega),
      tau_eq_tauWith hC'' E''2 hsupC'' (le_refl (a - 2)) (le_refl b) (by omega)]
  unfold tauWith
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro n _
  rw [hdet_step n]
  exact mul_zpow _ _ _

-- 5.8. Descend tau to Psi : K0m R ->+ Additive ((FractionRing R)^x / unitSubgroup R)
noncomputable def Psi0 [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) :
    FreeAbelianGroup (FinLenComplex R) →+ Additive ((FractionRing R)ˣ ⧸ unitSubgroup R) :=
  FreeAbelianGroup.lift fun C =>
    Additive.ofMul (tau C.1 (isExactOverF_of_hasFinLen hdim C.2))

noncomputable def Psi [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) :
    K0m R →+ Additive ((FractionRing R)ˣ ⧸ unitSubgroup R) :=
  QuotientAddGroup.lift (K0mRel R) (Psi0 hdim) <| by
    rw [K0mRel, AddSubgroup.closure_le]
    rintro y ((⟨C, D, hiso, rfl⟩ | ⟨C, hex, rfl⟩) | ⟨C', C, C'', ⟨S⟩, rfl⟩)
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub]
      simp only [Psi0, FreeAbelianGroup.lift_apply_of]
      rw [tau_eq_of_iso _ (isExactOverF_of_hasFinLen hdim D.2) hiso, sub_self]
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      simp only [Psi0, FreeAbelianGroup.lift_apply_of]
      rw [tau_eq_one_of_isExact _ hex]; rfl
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub]
      simp only [Psi0, FreeAbelianGroup.lift_apply_of]
      rw [tau_mul_of_ses (isExactOverF_of_hasFinLen hdim C'.2) _ (isExactOverF_of_hasFinLen hdim C''.2) S, ofMul_mul]
      abel

lemma Psi_Phi [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1)
    (x : Additive ((FractionRing R)ˣ ⧸ unitSubgroup R)) :
    Psi hdim (Phi hdim x) = x := by
  obtain ⟨u, hu⟩ : ∃ u : (FractionRing R)ˣ, x = Additive.ofMul (QuotientGroup.mk u) := by
    rcases QuotientGroup.mk_surjective (Additive.toMul x) with ⟨u, hu⟩
    exact ⟨u, by rw [hu]; rfl⟩
  subst hu
  obtain ⟨a, b, hb_nzd, hab⟩ := IsFractionRing.div_surjective (A := R) (u : FractionRing R)
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_nzd
  have ha : a ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hab; exact u.ne_zero hab.symm
  have hdiv : u = unitOfNonzero R a ha / unitOfNonzero R b hb := by
    ext; simp [unitOfNonzero, hab]
  have hPsi_class : ∀ C : FinLenComplex R,
      Psi hdim (classOf C) = Additive.ofMul (tau C.1 (isExactOverF_of_hasFinLen hdim C.2)) := fun C => by
    change Psi0 hdim (FreeAbelianGroup.of C) = _
    exact FreeAbelianGroup.lift_apply_of _ C
  rw [hdiv, Phi_apply_div hdim ha hb, map_sub, hPsi_class, hPsi_class,
    tau_mulComplex ha, tau_mulComplex hb, ← ofMul_div, QuotientGroup.mk_div]

lemma Phi_injective [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) : Function.Injective (Phi hdim) :=
  Function.LeftInverse.injective (Psi_Phi hdim)

end Section5

end OMA.P_mo_366676

theorem OMA.solution : type_of% @OMA.S_mo_366676.main := by
  intro R _ _ _ _ hdim
  refine ⟨fun a ha => OMA.P_mo_366676.mulComplex_hasFinLen hdim ha, ?_⟩
  refine ⟨AddEquiv.ofBijective (OMA.P_mo_366676.Phi hdim)
    ⟨OMA.P_mo_366676.Phi_injective hdim, OMA.P_mo_366676.Phi_surjective hdim⟩, ?_⟩
  intro a b ha hb hfa hfb
  exact OMA.P_mo_366676.Phi_apply_div hdim ha hb
