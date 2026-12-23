import OMAStatements.S_mo_198948
import Mathlib

namespace OMA.MO198948

open OMA.S_mo_198948

open OMA.S_mo_198948

open scoped TensorProduct
open OMA.S_mo_198948
theorem main' : 
    ∀ (k : Type u) [CommRing k] [Nontrivial k],
      (∀ (A : Type u) [Ring A] [Algebra k A],
        IsCofibrant (degZero k A) ↔ HasLLPAgainstSurj k A) ∧
      IsCofibrant (degZero k (Polynomial k)) ∧
      (∀ α : Type u, IsCofibrant (degZero k (FreeAlgebra k α))) ∧
      Nonempty (Polynomial k ⊗[k] Polynomial k ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
      ¬ HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) ∧
      ¬ IsCofibrant (degZero k (MvPolynomial (Fin 2) k)) ∧
      ¬ IsCofibrant (degZero k (Polynomial k ⊗[k] Polynomial k)) ∧
      HasCommLLPAgainstSurj k (MvPolynomial (Fin 2) k)
    := by
  intro k _ _
  have hDG : ∀ (R : Type u) [Ring R] [Algebra k R], ∃ dR : DGAlg k (TrivSqZeroExt R R),
      (∀ x, x ∈ dR.deg 0 ↔ x.snd = 0) ∧ (∀ x, x ∈ dR.deg 1 ↔ x.fst = 0) ∧
      (∀ n x, x ∈ dR.deg n → (n = 0 ∧ x.snd = 0) ∨ (n = 1 ∧ x.fst = 0) ∨ x = 0) ∧
      (∀ x, dR.d x = TrivSqZeroExt.inl x.snd) := by
    intro R _ _
    obtain ⟨D0, hD0⟩ : ∃ D0 : Submodule k (TrivSqZeroExt R R), ∀ x, x ∈ D0 ↔ x.snd = 0 :=
      ⟨{ carrier := {x | x.snd = 0}
         add_mem' := by
           intro a b ha hb
           show (a + b).snd = 0
           rw [TrivSqZeroExt.snd_add, show a.snd = 0 from ha, show b.snd = 0 from hb, add_zero]
         zero_mem' := by
           show (0 : TrivSqZeroExt R R).snd = 0
           simp
         smul_mem' := by
           intro c x hx
           show (c • x).snd = 0
           rw [TrivSqZeroExt.snd_smul, show x.snd = 0 from hx, smul_zero] }, fun x => Iff.rfl⟩
    obtain ⟨D1, hD1⟩ : ∃ D1 : Submodule k (TrivSqZeroExt R R), ∀ x, x ∈ D1 ↔ x.fst = 0 :=
      ⟨{ carrier := {x | x.fst = 0}
         add_mem' := by
           intro a b ha hb
           show (a + b).fst = 0
           rw [TrivSqZeroExt.fst_add, show a.fst = 0 from ha, show b.fst = 0 from hb, add_zero]
         zero_mem' := by
           show (0 : TrivSqZeroExt R R).fst = 0
           simp
         smul_mem' := by
           intro c x hx
           show (c • x).fst = 0
           rw [TrivSqZeroExt.fst_smul, show x.fst = 0 from hx, smul_zero] }, fun x => Iff.rfl⟩
    obtain ⟨dd, hdd⟩ : ∃ dd : TrivSqZeroExt R R →ₗ[k] TrivSqZeroExt R R,
        ∀ x, dd x = TrivSqZeroExt.inl x.snd :=
      ⟨{ toFun := fun x => TrivSqZeroExt.inl x.snd
         map_add' := by
           intro x y
           apply TrivSqZeroExt.ext <;> simp
         map_smul' := by
           intro c x
           apply TrivSqZeroExt.ext <;> simp }, fun x => rfl⟩
    obtain ⟨dg, hdg0, hdg1, hdgn⟩ : ∃ dg : ℤ → Submodule k (TrivSqZeroExt R R),
        dg 0 = D0 ∧ dg 1 = D1 ∧ ∀ n, n ≠ 0 → n ≠ 1 → dg n = ⊥ :=
      ⟨fun n => if n = 0 then D0 else if n = 1 then D1 else ⊥, if_pos rfl, by simp,
        fun n h0 h1 => by simp [h0, h1]⟩
    have hm0 : ∀ x, x ∈ dg 0 ↔ x.snd = 0 := fun x => by
      rw [hdg0]
      exact hD0 x
    have hm1 : ∀ x, x ∈ dg 1 ↔ x.fst = 0 := fun x => by
      rw [hdg1]
      exact hD1 x
    have hcase : ∀ n x, x ∈ dg n → (n = 0 ∧ x.snd = 0) ∨ (n = 1 ∧ x.fst = 0) ∨ x = 0 := by
      intro n x hx
      by_cases h0 : n = 0
      · subst h0
        exact Or.inl ⟨rfl, (hm0 x).1 hx⟩
      · by_cases h1 : n = 1
        · subst h1
          exact Or.inr (Or.inl ⟨rfl, (hm1 x).1 hx⟩)
        · rw [hdgn n h0 h1] at hx
          exact Or.inr (Or.inr ((Submodule.mem_bot k).1 hx))
    have hind : iSupIndep dg := by
      rw [iSupIndep_def]
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        have h : (⨆ (j : ℤ) (_ : j ≠ 0), dg j) ≤ D1 := iSup₂_le fun j hj => by
          by_cases hj1 : j = 1
          · exact le_of_eq (by rw [hj1, hdg1])
          · rw [hdgn j hj hj1]
            exact bot_le
        rw [hdg0]
        refine Disjoint.mono_right h ?_
        rw [Submodule.disjoint_def]
        intro x h0 h1
        exact TrivSqZeroExt.ext ((hD1 x).1 h1) ((hD0 x).1 h0)
      · by_cases hi1 : i = 1
        · subst hi1
          have h : (⨆ (j : ℤ) (_ : j ≠ 1), dg j) ≤ D0 := iSup₂_le fun j hj => by
            by_cases hj0 : j = 0
            · exact le_of_eq (by rw [hj0, hdg0])
            · rw [hdgn j hj0 hj]
              exact bot_le
          rw [hdg1]
          refine Disjoint.mono_right h ?_
          rw [Submodule.disjoint_def]
          intro x h1 h0
          exact TrivSqZeroExt.ext ((hD1 x).1 h1) ((hD0 x).1 h0)
        · rw [hdgn i hi0 hi1]
          exact disjoint_bot_left
    have hsup : iSup dg = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
      exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem (0 : ℤ) ((hm0 _).2 (by simp)))
        (Submodule.mem_iSup_of_mem (1 : ℤ) ((hm1 _).2 (by simp)))
    refine ⟨{ deg := dg
              isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup
              one_mem := (hm0 1).2 (by simp)
              mul_mem := ?_
              d := dd
              d_mem := ?_
              d_d := ?_
              leibniz := ?_ }, hm0, hm1, hcase, hdd⟩
    · intro m n a b ha hb
      rcases hcase m a ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl
      · rcases hcase n b hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | rfl
        · rw [zero_add]
          exact (hm0 _).2 (by simp [ha', hb'])
        · rw [zero_add]
          exact (hm1 _).2 (by simp [hb'])
        · rw [mul_zero]
          exact Submodule.zero_mem _
      · rcases hcase n b hb with ⟨rfl, -⟩ | ⟨rfl, hb'⟩ | rfl
        · rw [add_zero]
          exact (hm1 _).2 (by simp [ha'])
        · have h0 : a * b = 0 := TrivSqZeroExt.ext (by simp [ha']) (by simp [ha', hb'])
          rw [h0]
          exact Submodule.zero_mem _
        · rw [mul_zero]
          exact Submodule.zero_mem _
      · rw [zero_mul]
        exact Submodule.zero_mem _
    · intro n a ha
      rw [hdd]
      rcases hcase (n + 1) a ha with ⟨-, ha'⟩ | ⟨h, -⟩ | rfl
      · simp [ha']
      · have hn : n = 0 := by omega
        subst hn
        exact (hm0 _).2 (by simp)
      · simp
    · intro a
      rw [hdd, hdd]
      simp
    · intro n a ha b
      simp only [hdd]
      rcases hcase n a ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl
      · apply TrivSqZeroExt.ext <;> simp [ha']
      · apply TrivSqZeroExt.ext <;> simp [ha']
      · simp
  have hDf : ∀ (R S : Type u) [Ring R] [Algebra k R] [Ring S] [Algebra k S] (f : R →ₐ[k] S),
      ∃ F : TrivSqZeroExt R R →ₐ[k] TrivSqZeroExt S S,
        (∀ x, (F x).fst = f x.fst) ∧ (∀ x, (F x).snd = f x.snd) := by
    intro R S _ _ _ _ f
    refine ⟨{ toFun := fun x => TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd)
              map_one' := ?_
              map_mul' := ?_
              map_zero' := ?_
              map_add' := ?_
              commutes' := ?_ }, fun x => ?_, fun x => ?_⟩
    · apply TrivSqZeroExt.ext <;> simp
    · intro x y
      apply TrivSqZeroExt.ext <;> simp
    · apply TrivSqZeroExt.ext <;> simp
    · intro x y
      apply TrivSqZeroExt.ext <;> simp
    · intro c
      apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
    · show (TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd) :
        TrivSqZeroExt S S).fst = f x.fst
      simp
    · show (TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd) :
        TrivSqZeroExt S S).snd = f x.snd
      simp
  have hAF : ∀ (R S : Type u) [Ring R] [Algebra k R] [Ring S] [Algebra k S] (f : R →ₐ[k] S),
      Function.Surjective f → ∃ (dR : DGAlg k (TrivSqZeroExt R R))
        (dS : DGAlg k (TrivSqZeroExt S S))
        (F : TrivSqZeroExt R R →ₐ[k] TrivSqZeroExt S S), IsAcyclicFibration dR dS F ∧
        (∀ x, x ∈ dS.deg 0 ↔ x.snd = 0) ∧ (∀ x, dS.d x = TrivSqZeroExt.inl x.snd) ∧
        (∀ x, (F x).fst = f x.fst) := by
    intro R S _ _ _ _ f hf
    obtain ⟨dR, r0, r1, rc, rd⟩ := hDG R
    obtain ⟨dS, s0, s1, sc, sd⟩ := hDG S
    obtain ⟨F, hF1, hF2⟩ := hDf R S f
    refine ⟨dR, dS, F, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, s0, sd, hF1⟩
    · intro n a ha
      rcases rc n a ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
      · exact (s0 _).2 (by rw [hF2, h, map_zero])
      · exact (s1 _).2 (by rw [hF1, h, map_zero])
      · rw [map_zero]
        exact Submodule.zero_mem _
    · intro a
      rw [rd, sd]
      apply TrivSqZeroExt.ext <;> simp [hF1, hF2]
    · intro n s hs
      rcases sc n s hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
      · obtain ⟨r, hr⟩ := hf s.fst
        exact ⟨TrivSqZeroExt.inl r, (r0 _).2 (by simp),
          TrivSqZeroExt.ext (by simp [hF1, hr]) (by simp [hF2, h])⟩
      · obtain ⟨r, hr⟩ := hf s.snd
        exact ⟨TrivSqZeroExt.inr r, (r1 _).2 (by simp),
          TrivSqZeroExt.ext (by simp [hF1, h]) (by simp [hF2, hr])⟩
      · exact ⟨0, Submodule.zero_mem _, map_zero F⟩
    · intro n s hs hds
      refine ⟨0, Submodule.zero_mem _, map_zero _, ?_⟩
      rcases sc n s hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
      · refine ⟨TrivSqZeroExt.inr (-s.fst), ?_, ?_⟩
        · rw [zero_add]
          exact (s1 _).2 (by simp)
        · rw [map_zero, sd]
          apply TrivSqZeroExt.ext <;> simp [h]
      · have hs0 : s = 0 := by
          rw [sd] at hds
          have h2 : s.snd = 0 := by simpa using congrArg TrivSqZeroExt.fst hds
          exact TrivSqZeroExt.ext h h2
        exact ⟨0, Submodule.zero_mem _, by rw [hs0]; simp⟩
      · exact ⟨0, Submodule.zero_mem _, by simp⟩
    · intro n r hr hdr _
      rcases rc n r hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
      · refine ⟨TrivSqZeroExt.inr r.fst, ?_, ?_⟩
        · rw [zero_add]
          exact (r1 _).2 (by simp)
        · rw [rd]
          apply TrivSqZeroExt.ext <;> simp [h]
      · have hr0 : r = 0 := by
          rw [rd] at hdr
          have h2 : r.snd = 0 := by simpa using congrArg TrivSqZeroExt.fst hdr
          exact TrivSqZeroExt.ext h h2
        exact ⟨0, Submodule.zero_mem _, by rw [hr0]; simp⟩
      · exact ⟨0, Submodule.zero_mem _, by simp⟩
  have hZ : ∀ (T : Type u) [Ring T] [Algebra k T] (dT : DGAlg k T),
      ∃ Z : Subalgebra k T, ∀ x, x ∈ Z ↔ x ∈ dT.deg 0 ∧ dT.d x = 0 := by
    intro T _ _ dT
    have hmul : ∀ a b : T, a ∈ dT.deg 0 → dT.d a = 0 → b ∈ dT.deg 0 → dT.d b = 0 →
        a * b ∈ dT.deg 0 ∧ dT.d (a * b) = 0 := by
      intro a b ha hda hb hdb
      refine ⟨by simpa using dT.mul_mem ha hb, ?_⟩
      rw [dT.leibniz ha b, hda, hdb]
      simp
    have hd1 : dT.d 1 = 0 := by
      have h := dT.leibniz dT.one_mem (1 : T)
      simp at h
      exact h
    refine ⟨{ carrier := {x | x ∈ dT.deg 0 ∧ dT.d x = 0}
              mul_mem' := fun {a b} ha hb => hmul a b ha.1 ha.2 hb.1 hb.2
              one_mem' := ⟨dT.one_mem, hd1⟩
              add_mem' := fun {a b} ha hb =>
                ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
              zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
              algebraMap_mem' := fun c => ?_ }, fun x => Iff.rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨Submodule.smul_mem _ c dT.one_mem, by rw [map_smul, hd1, smul_zero]⟩
  have hA : ∀ (A : Type u) [Ring A] [Algebra k A],
      IsCofibrant (degZero k A) ↔ HasLLPAgainstSurj k A := by
    intro A _ _
    constructor
    · intro hcof R S _ _ _ _ f hf g
      obtain ⟨dR, dS, F, hF, s0, sd, hF1⟩ := hAF R S f hf
      have hG : IsDGHom (degZero k A) dS ((TrivSqZeroExt.inlAlgHom k S S).comp g) := by
        refine ⟨fun n a ha => ?_, fun a => ?_⟩
        · by_cases hn : n = 0
          · subst hn
            exact (s0 _).2 (by simp)
          · have ha0 : a = 0 := by simpa [degZero, hn] using ha
            rw [ha0, map_zero]
            exact Submodule.zero_mem _
        · rw [sd]
          simp [degZero]
      obtain ⟨H, -, hH⟩ := hcof dR dS F hF _ hG
      refine ⟨(TrivSqZeroExt.fstHom k R R).comp H, AlgHom.ext fun a => ?_⟩
      have h1 := congrArg TrivSqZeroExt.fst (DFunLike.congr_fun hH a)
      simpa [hF1] using h1
    · intro hLLP R S _ _ _ _ dR dS f hf g hg
      obtain ⟨⟨hfdeg, hfd⟩, hsurj, hcyc, -⟩ := hf
      obtain ⟨ZR, hZR⟩ := hZ R dR
      obtain ⟨ZS, hZS⟩ := hZ S dS
      have hfZ : ∀ x : ZR, (f.comp ZR.val) x ∈ ZS := fun x => by
        obtain ⟨h1, h2⟩ := (hZR x).1 x.2
        refine (hZS _).2 ⟨hfdeg 0 x h1, ?_⟩
        show dS.d (f x) = 0
        rw [← hfd, h2, map_zero]
      have hgZ : ∀ a : A, g a ∈ ZS := fun a => by
        refine (hZS _).2 ⟨hg.1 0 a (by simp [degZero]), ?_⟩
        rw [← hg.2]
        simp [degZero]
      have hsur : Function.Surjective ((f.comp ZR.val).codRestrict ZS hfZ) := by
        rintro ⟨s, hs⟩
        obtain ⟨hs0, hds⟩ := (hZS s).1 hs
        obtain ⟨r, hr0, hdr, t, ht, hrt⟩ := hcyc 0 s hs0 hds
        obtain ⟨u, hu, hfu⟩ := hsurj (0 + 1) t ht
        have hmem : r - dR.d u ∈ ZR := (hZR _).2
          ⟨Submodule.sub_mem _ hr0 (dR.d_mem hu), by rw [map_sub, hdr, dR.d_d, sub_zero]⟩
        refine ⟨⟨r - dR.d u, hmem⟩, Subtype.ext ?_⟩
        show f (r - dR.d u) = s
        rw [map_sub, hrt, hfd, hfu]
        exact add_sub_cancel_right _ _
      obtain ⟨h', hh'⟩ := hLLP ((f.comp ZR.val).codRestrict ZS hfZ) hsur (g.codRestrict ZS hgZ)
      refine ⟨ZR.val.comp h', ⟨fun n a ha => ?_, fun a => ?_⟩, AlgHom.ext fun a => ?_⟩
      · by_cases hn : n = 0
        · subst hn
          exact ((hZR _).1 (h' a).2).1
        · have ha0 : a = 0 := by simpa [degZero, hn] using ha
          rw [ha0, map_zero]
          exact Submodule.zero_mem _
      · have h2 := ((hZR _).1 (h' a).2).2
        have h3 : (degZero k A).d a = 0 := by simp [degZero]
        rw [h3, map_zero]
        exact h2.symm
      · exact congrArg Subtype.val (DFunLike.congr_fun hh' a)
  have hB : HasLLPAgainstSurj k (Polynomial k) := by
    intro R S _ _ _ _ f hf g
    obtain ⟨r, hr⟩ := hf (g Polynomial.X)
    exact ⟨Polynomial.aeval r, Polynomial.algHom_ext (by simp [hr])⟩
  have hC : ∀ α : Type u, HasLLPAgainstSurj k (FreeAlgebra k α) := by
    intro α R S _ _ _ _ f hf g
    choose r hr using fun i : α => hf (g (FreeAlgebra.ι k i))
    exact ⟨FreeAlgebra.lift k r, FreeAlgebra.hom_ext (funext fun i => by simp [hr])⟩
  have hH : HasCommLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
    intro R S _ _ _ _ f hf g
    choose r hr using fun i : Fin 2 => hf (g (MvPolynomial.X i))
    exact ⟨MvPolynomial.aeval r, MvPolynomial.algHom_ext fun i => by simp [hr]⟩
  have hD : Nonempty (Polynomial k ⊗[k] Polynomial k ≃ₐ[k] MvPolynomial (Fin 2) k) :=
    ⟨((polyEquivTensor k (Polynomial k)).symm).trans
      ((Polynomial.mapAlgEquiv ((MvPolynomial.finSuccEquiv k 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)))).symm).trans
        (MvPolynomial.finSuccEquiv k 1).symm)⟩
  have hE : ¬ HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
    intro hLLP
    obtain ⟨U, hU⟩ : ∃ U : Subalgebra k (Matrix (Fin 3) (Fin 3) k), ∀ M, M ∈ U ↔
        (M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0) := by
      refine ⟨{ carrier := {M | M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧
                  M 2 2 = M 0 0}
                mul_mem' := ?_
                one_mem' := ⟨Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide),
                  Matrix.one_apply_ne (by decide),
                  by rw [Matrix.one_apply_eq, Matrix.one_apply_eq],
                  by rw [Matrix.one_apply_eq, Matrix.one_apply_eq]⟩
                add_mem' := ?_
                zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
                algebraMap_mem' := ?_ }, fun M => Iff.rfl⟩
      · rintro a b ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
      · rintro a b ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
      · intro c
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.algebraMap_matrix_apply]
    obtain ⟨π, hπ1, hπ2⟩ : ∃ π : U →ₐ[k] TrivSqZeroExt k (k × k),
        (∀ M : U, (π M).fst = M.1 0 0) ∧ (∀ M : U, (π M).snd = (M.1 0 1, M.1 1 2)) := by
      refine ⟨{ toFun := fun M => TrivSqZeroExt.inl (M.1 0 0) +
                  TrivSqZeroExt.inr (M.1 0 1, M.1 1 2)
                map_one' := ?_
                map_mul' := ?_
                map_zero' := ?_
                map_add' := ?_
                commutes' := ?_ }, fun M => ?_, fun M => ?_⟩
      · apply TrivSqZeroExt.ext <;> simp
      · rintro ⟨a, ha⟩ ⟨b, hb⟩
        obtain ⟨a1, -, -, a4, -⟩ := (hU a).1 ha
        obtain ⟨b1, b2, b3, b4, b5⟩ := (hU b).1 hb
        apply TrivSqZeroExt.ext
        · simp [Matrix.mul_apply, Fin.sum_univ_three, b1, b2]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a4, b3, b4, b5]
      · apply TrivSqZeroExt.ext <;> simp
      · rintro ⟨a, ha⟩ ⟨b, hb⟩
        apply TrivSqZeroExt.ext <;> simp
      · intro c
        apply TrivSqZeroExt.ext <;>
          simp [Matrix.algebraMap_matrix_apply, TrivSqZeroExt.algebraMap_eq_inl]
      · show (TrivSqZeroExt.inl (M.1 0 0) + TrivSqZeroExt.inr (M.1 0 1, M.1 1 2) :
          TrivSqZeroExt k (k × k)).fst = M.1 0 0
        simp
      · show (TrivSqZeroExt.inl (M.1 0 0) + TrivSqZeroExt.inr (M.1 0 1, M.1 1 2) :
          TrivSqZeroExt k (k × k)).snd = (M.1 0 1, M.1 1 2)
        simp
    have hπs : Function.Surjective π := by
      intro s
      have hM : (!![s.fst, s.snd.1, 0; 0, s.fst, s.snd.2; 0, 0, s.fst] :
          Matrix (Fin 3) (Fin 3) k) ∈ U := (hU _).2 (by simp)
      refine ⟨⟨_, hM⟩, TrivSqZeroExt.ext ?_ ?_⟩
      · rw [hπ1]
        simp
      · rw [hπ2]
        simp
    obtain ⟨h, hh⟩ := hLLP π hπs (MvPolynomial.aeval (fun i : Fin 2 =>
      if i = 0 then (TrivSqZeroExt.inr ((1 : k), (0 : k)) : TrivSqZeroExt k (k × k))
      else TrivSqZeroExt.inr ((0 : k), (1 : k))))
    have hA0 : π (h (MvPolynomial.X 0)) = TrivSqZeroExt.inr ((1 : k), (0 : k)) := by
      have h1 := DFunLike.congr_fun hh (MvPolynomial.X 0)
      simpa using h1
    have hB0 : π (h (MvPolynomial.X 1)) = TrivSqZeroExt.inr ((0 : k), (1 : k)) := by
      have h1 := DFunLike.congr_fun hh (MvPolynomial.X 1)
      simpa using h1
    have hc : h (MvPolynomial.X 0) * h (MvPolynomial.X 1) =
        h (MvPolynomial.X 1) * h (MvPolynomial.X 0) := by
      rw [← map_mul, ← map_mul, mul_comm]
    generalize h (MvPolynomial.X 0) = P at hA0 hc
    generalize h (MvPolynomial.X 1) = Q at hB0 hc
    obtain ⟨-, -, -, -, p5⟩ := (hU _).1 P.2
    obtain ⟨-, -, -, -, q5⟩ := (hU _).1 Q.2
    have p00 : P.1 0 0 = 0 := by
      rw [← hπ1, hA0]
      simp
    have q00 : Q.1 0 0 = 0 := by
      rw [← hπ1, hB0]
      simp
    have hsP : (P.1 0 1, P.1 1 2) = ((1 : k), (0 : k)) := by
      rw [← hπ2, hA0]
      simp
    have hsQ : (Q.1 0 1, Q.1 1 2) = ((0 : k), (1 : k)) := by
      rw [← hπ2, hB0]
      simp
    obtain ⟨p01, -⟩ := Prod.mk.inj hsP
    obtain ⟨q01, q12⟩ := Prod.mk.inj hsQ
    have h02 : (P.1 * Q.1) 0 2 = (Q.1 * P.1) 0 2 :=
      congrArg (fun M : U => M.1 0 2) hc
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three,
      p00, p01, q12, q5, q00, q01, p5, p00] at h02
    simp at h02
  have hF : ¬ IsCofibrant (degZero k (MvPolynomial (Fin 2) k)) := fun h =>
    hE ((hA (MvPolynomial (Fin 2) k)).1 h)
  have hG : ¬ IsCofibrant (degZero k (Polynomial k ⊗[k] Polynomial k)) := by
    intro h
    obtain ⟨e⟩ := hD
    have hT : HasLLPAgainstSurj k (Polynomial k ⊗[k] Polynomial k) :=
      (hA (Polynomial k ⊗[k] Polynomial k)).1 h
    have hM : HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
      intro R S _ _ _ _ f hf g
      obtain ⟨h', hh'⟩ := hT f hf
        (g.comp (e : Polynomial k ⊗[k] Polynomial k →ₐ[k] MvPolynomial (Fin 2) k))
      refine ⟨h'.comp (e.symm : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k ⊗[k] Polynomial k),
        AlgHom.ext fun a => ?_⟩
      have h1 := DFunLike.congr_fun hh' (e.symm a)
      simpa using h1
    exact hE hM
  exact ⟨hA, (hA (Polynomial k)).2 hB, fun α => (hA (FreeAlgebra k α)).2 (hC α), hD, hE, hF,
    hG, hH⟩

end OMA.MO198948

theorem OMA.solution : type_of% @OMA.S_mo_198948.main := by
  exact OMA.MO198948.main'
