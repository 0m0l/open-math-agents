import OMAStatements.S_mo_477425
import Mathlib

open Polynomial DirectSum

universe u v

theorem OMA.no_graded_wedderburn : ¬ (type_of% @OMA.S_mo_477425.main.{u, v}) := by
  intro H
  set L := FractionRing (Polynomial (ULift.{v} (ZMod 2))) with hL
  set eL : L ≃+* RatFunc (ZMod 2) :=
    IsFractionRing.ringEquivOfRingEquiv (K := L) (L := RatFunc (ZMod 2))
      (Polynomial.mapEquiv (ULift.ringEquiv : ULift.{v} (ZMod 2) ≃+* ZMod 2)) with heL
  set t : L := eL.symm RatFunc.X with ht
  have nsq : ∀ b : L, b^2 ≠ t := by
    intro b h
    have h' : (eL b)^2 = RatFunc.X := by rw [← map_pow, h, ht, eL.apply_symm_apply]
    by_cases h0 : eL b = 0
    · rw [h0, zero_pow two_ne_zero] at h'
      exact RatFunc.X_ne_zero h'.symm
    have := congrArg RatFunc.intDegree h'
    rw [pow_two, RatFunc.intDegree_mul h0 h0, RatFunc.intDegree_X] at this
    omega
  set q : L[X] := X^2 - C t with hq
  have qirr : Irreducible q := X_pow_sub_C_irreducible_of_prime Nat.prime_two nsq
  have qm : q.Monic := monic_X_pow_sub_C t two_ne_zero
  have qd : q.natDegree = 2 := natDegree_X_pow_sub_C
  set f : L[X] := q^2 with hf
  have fm : f.Monic := qm.pow 2
  set B := AdjoinRoot f with hB
  set π : L[X] →+* B := AdjoinRoot.mk f with hπ
  have πsurj : Function.Surjective π := AdjoinRoot.mk_surjective
  set K := FractionRing (Polynomial (ULift.{u} (ZMod 2))) with hK
  set eK : K ≃+* RatFunc (ZMod 2) :=
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := RatFunc (ZMod 2))
      (Polynomial.mapEquiv (ULift.ringEquiv : ULift.{u} (ZMod 2) ≃+* ZMod 2)) with heK
  set e : K ≃+* L := eK.trans eL.symm with he
  letI algKB : Algebra K B := ((π.comp C).comp e.toRingHom).toAlgebra
  have amap : ∀ c : L, algebraMap K B (e.symm c) = π (C c) := by
    intro c
    show π (C (e (e.symm c))) = π (C c)
    rw [e.apply_symm_apply]
  have πzero : ∀ p, π p = 0 ↔ f ∣ p := fun p => AdjoinRoot.mk_eq_zero
  have fd : f.natDegree = 4 := by rw [hf, qm.natDegree_pow, qd]
  have : Module.Finite K B := by
    classical
    refine ⟨⟨(Finset.range 4).image (fun i => π (X^i)), ?_⟩⟩
    rw [eq_top_iff]
    intro a _
    obtain ⟨p, rfl⟩ := πsurj a
    have e1 : π p = π (p %ₘ f) := by
      conv_lhs => rw [← modByMonic_add_div p f]
      rw [map_add, map_mul, (πzero f).mpr dvd_rfl, zero_mul, add_zero]
    have f1 : f ≠ 1 := by
      intro h
      rw [h, natDegree_one] at fd
      omega
    have lt : (p %ₘ f).natDegree < 4 := fd ▸ natDegree_modByMonic_lt p fm f1
    rw [e1, (p %ₘ f).as_sum_range' 4 lt, map_sum]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    have : π (monomial i ((p %ₘ f).coeff i))
        = e.symm ((p %ₘ f).coeff i) • π (X^i) := by
      rw [Algebra.smul_def, amap, ← map_mul, C_mul_X_pow_eq_monomial]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
  set j : B := π q with hj
  have j2 : j * j = 0 := by
    rw [hj, ← map_mul, πzero, hf, pow_two]
  have jne : j ≠ 0 := by
    intro h
    rw [hj, πzero] at h
    have := natDegree_le_of_dvd h qm.ne_zero
    rw [hf, qm.natDegree_pow, qd] at this
    omega
  classical
  let g : ℤ → Submodule K B := fun i => if i = 0 then ⊤ else ⊥
  have g0 : g 0 = ⊤ := if_pos rfl
  have gne : ∀ i, i ≠ 0 → g i = ⊥ := fun i h => if_neg h
  have mem0 : ∀ a : B, a ∈ g 0 := fun a => by rw [g0]; trivial
  have gm : SetLike.GradedMonoid g :=
    { one_mem := mem0 1
      mul_mem := by
        intro i k a b ha hb
        by_cases hi : i = 0
        · by_cases hk : k = 0
          · subst hi hk
            exact mem0 _
          · rw [gne k hk, Submodule.mem_bot] at hb
            rw [hb, mul_zero]
            exact zero_mem _
        · rw [gne i hi, Submodule.mem_bot] at ha
          rw [ha, zero_mul]
          exact zero_mem _ }
  let dec : B →+ ⨁ i, g i :=
    AddMonoidHom.mk' (fun a => DirectSum.of (fun i => g i) 0 ⟨a, mem0 a⟩)
      (fun a b => by
        rw [← map_add]
        rfl)
  have D : DirectSum.Decomposition g :=
    { decompose' := dec
      left_inv := by
        intro a
        show DirectSum.coeAddMonoidHom g (DirectSum.of (fun i => g i) 0 ⟨a, mem0 a⟩) = a
        rw [DirectSum.coeAddMonoidHom_of]
      right_inv := by
        intro y
        show dec (DirectSum.coeAddMonoidHom g y) = y
        induction y using DirectSum.induction_on with
        | zero => simp
        | of i x =>
          rw [DirectSum.coeAddMonoidHom_of]
          by_cases hi : i = 0
          · subst hi
            rfl
          · have : x = 0 := by
              apply Subtype.ext
              have := x.2
              simp only [gne i hi, Submodule.mem_bot] at this
              exact this
            subst this
            simp
        | add a b ha hb => rw [map_add, map_add, ha, hb] }
  letI G : GradedAlgebra g := { D with toGradedMonoid := gm }
  have homog : ∀ I : Ideal B, Ideal.IsHomogeneous g I := by
    intro I i a ha
    by_cases hi : i = 0
    · subst hi
      have : (DirectSum.decompose g a) = DirectSum.of (fun i => g i) 0 ⟨a, mem0 a⟩ :=
        DirectSum.decompose_of_mem g (mem0 a)
      rw [this, DirectSum.of_eq_same]
      exact ha
    · have : ((DirectSum.decompose g a i : g i) : B) = 0 := by
        have h := (DirectSum.decompose g a i).2
        simp only [gne i hi, Submodule.mem_bot] at h
        exact h
      rw [this]
      exact zero_mem _
  obtain ⟨S, hS⟩ := H K B g (fun i => inferInstance)
  set J := OMA.S_mo_477425.gradedJacobsonRadical g with hJ
  have jJ : j ∈ J := by
    rw [hJ, OMA.S_mo_477425.gradedJacobsonRadical, Submodule.mem_sInf]
    rintro I ⟨-, hne, hmax⟩
    have : Ideal.IsMaximal I := Ideal.isMaximal_def.mpr ⟨hne, fun N hN => hmax N (homog N) hN⟩
    have hp := this.isPrime
    have : j * j ∈ I := by rw [j2]; exact zero_mem _
    exact (hp.mem_or_mem this).elim id id
  have Jj : J ≤ Ideal.span {j} := by
    refine sInf_le ⟨homog _, ?_, fun N _ hL => ?_⟩
    · intro h
      have h1 : (1:B) ∈ Ideal.span {j} := h ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
      apply jne
      calc j = (c * j) * j := by rw [hc, one_mul]
        _ = 0 := by rw [mul_assoc, j2, mul_zero]
    · have M : (Ideal.span {q}).IsMaximal :=
        by
        have : Fact (Irreducible q) := ⟨qirr⟩
        exact AdjoinRoot.span_maximal_of_irreducible
      have lt : Ideal.span {q} < N.comap π := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, ← hj]
          exact hL.le (Ideal.mem_span_singleton_self j)
        · intro h
          apply hL.ne
          refine le_antisymm hL.le (fun a ha => ?_)
          obtain ⟨p, rfl⟩ := πsurj a
          have : p ∈ Ideal.span {q} := by rw [h]; exact ha
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp this
          rw [map_mul, ← hj]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self j)
      have top := M.1.2 _ lt
      rw [Ideal.eq_top_iff_one, Ideal.mem_comap, map_one] at top
      exact (Ideal.eq_top_iff_one N).mpr top
  have two : (2 : B) = 0 := by
    have h2 : (2 : L) = 0 := by
      apply eL.injective
      rw [map_ofNat, map_zero]
      have : (2 : RatFunc (ZMod 2)) = algebraMap (ZMod 2) (RatFunc (ZMod 2)) 2 := by
        rw [map_ofNat]
      rw [this, show (2 : ZMod 2) = 0 from rfl, map_zero]
    have := congrArg (π.comp C) h2
    rwa [map_ofNat, map_zero] at this
  set x : B := π X with hx
  have jx : j = x^2 - π (C t) := by rw [hj, hq, map_sub, map_pow]
  have Ct : π (C t) = algebraMap K B (e.symm t) := (amap t).symm
  have xtop : x ∈ S.toSubmodule ⊔ (J : Submodule B B).restrictScalars K := by
    rw [hS.sup_eq_top]; trivial
  obtain ⟨s, hs, m, hm, es⟩ := Submodule.mem_sup.mp xtop
  have mJ : m ∈ J := hm
  have m2 : m^2 = 0 := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Jj mJ)
    rw [← hc]
    linear_combination (c * c) * j2
  have key : s^2 - algebraMap K B (e.symm t) = j := by
    have : s = x - m := by rw [← es]; abel
    rw [this, jx, Ct]
    linear_combination m2 - x * m * two
  have jS : j ∈ S.toSubmodule := by
    rw [← key]
    exact sub_mem (pow_mem (show s ∈ S from hs) 2) (S.algebraMap_mem (e.symm t))
  have : j ∈ S.toSubmodule ⊓ (J : Submodule B B).restrictScalars K := ⟨jS, jJ⟩
  rw [hS.inf_eq_bot, Submodule.mem_bot] at this
  exact jne this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477425.main) :=
  OMA.no_graded_wedderburn
