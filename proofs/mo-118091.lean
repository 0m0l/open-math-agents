import OMAStatements.S_mo_118091

open OMA.S_mo_118091 OMA.S_mo_118091.DepthPowers
open IsLocalRing RingTheory.Sequence CategoryTheory Abelian

namespace OMA.P_mo_118091

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

lemma vanishes_iff (I : Ideal R) (d : ℕ) :
    vanishes I d ↔ (d : ℕ∞) ≤ depth I := by
  classical
  by_cases hI : I = ⊤
  · subst I
    rw [depth, if_pos (show (⊤ : Ideal R) = ⊤ from rfl)]
    simp only [le_top, iff_true]
    intro N _ _ _ i _
    refine subsingleton_of_forall_eq 0 fun e => ?_
    have hz := ModuleCat.isZero_of_subsingleton (ModuleCat.of R (R ⧸ (⊤ : Ideal R)))
    have hid : 𝟙 (ModuleCat.of R (R ⧸ (⊤ : Ideal R))) = 0 := hz.eq_zero_of_src _
    rw [← Ext.comp_mk₀_id e, hid, Ext.mk₀_zero, Ext.comp_zero]
  · let M := ModuleCat.of R (R ⧸ I)
    letI : Nontrivial M := Ideal.Quotient.nontrivial_iff.mpr hI
    have hlt : maximalIdeal R • (⊤ : Submodule R M) < ⊤ := by
      rw [← ringJacobson_eq_maximalIdeal R]
      exact Submodule.jacobson_smul_lt_top ⊤
    have he := (ModuleCat.exists_isRegular_tfae (maximalIdeal R) d M hlt).out 0 3
    rw [depth, if_neg hI]
    constructor
    · intro h
      obtain ⟨xs, hlen, hm, hr⟩ := he.mp h
      exact le_iSup_of_le d (le_iSup_of_le ⟨xs, hlen, hm, hr⟩ le_rfl)
    · cases d with
      | zero => exact fun _ _ _ _ _ i hi => (Nat.not_lt_zero i hi).elim
      | succ d =>
        intro h
        have hd : (d : ℕ∞) < ⨆ (n : ℕ) (_ : ∃ xs : List R, xs.length = n ∧
            (∀ x ∈ xs, x ∈ maximalIdeal R) ∧ IsRegular (R ⧸ I) xs), (n : ℕ∞) :=
          ENat.natCast_add_one_le_iff.mp (by simpa only [Nat.cast_succ] using h)
        obtain ⟨n, hn⟩ := lt_iSup_iff.mp hd
        obtain ⟨⟨xs, hlen, hm, hr⟩, hdn⟩ := lt_iSup_iff.mp hn
        intro N _ hfin hs i hi
        letI : Module.Finite R N := hfin
        have hi' : i < xs.length := by
          rw [hlen]
          exact lt_of_lt_of_le hi (ENat.natCast_lt_natCast.mp hdn)
        exact ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal R)
          N hs M hlt xs hm hr i hi'

lemma depth_zero (I : Ideal R) (hI : I ≠ ⊤)
    (h : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular (R ⧸ I) x) : depth I = 0 := by
  classical
  rw [depth, if_neg hI]
  apply le_antisymm _ zero_le
  refine iSup_le fun n => iSup_le fun ⟨xs, hlen, hm, hr⟩ => ?_
  cases xs with
  | nil => simp_all
  | cons x xs =>
    exact (h x (hm x List.mem_cons_self) ((isRegular_cons_iff _ _ _).mp hr).1).elim

lemma depth_zero_of_socle (I : Ideal R) (s : R) (hs : s ∉ I)
    (hann : ∀ x ∈ maximalIdeal R, x * s = 0) : depth I = 0 := by
  refine depth_zero I (fun h => hs (h ▸ Submodule.mem_top)) fun x hx hr => ?_
  have hz : x • Ideal.Quotient.mk I s = x • (0 : R ⧸ I) := by
    rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, hann x hx, map_zero]
  exact hs (Ideal.Quotient.eq_zero_iff_mem.mp (hr hz))

lemma depth_zero_of_radical (I : Ideal R) (hI : I.radical = maximalIdeal R) : depth I = 0 := by
  have hne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    (hI ▸ Ideal.le_radical)
  refine depth_zero I hne fun x hx hr => ?_
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp (hI.symm ▸ hx)
  have hz : x ^ k • (1 : R ⧸ I) = x ^ k • (0 : R ⧸ I) := by
    rw [smul_zero, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hk
  exact (Ideal.Quotient.zero_ne_one_iff.mpr hne) ((hr.pow k) hz).symm

end OMA.P_mo_118091

open OMA.P_mo_118091

theorem OMA.solution : type_of% @OMA.S_mo_118091.main := by
  classical
  intro R _ _ _ I
  constructor
  · constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, fun n hn d => by rw [vanishes_iff, vanishes_iff, hb n hn]⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, fun n hn => ENat.eq_of_forall_natCast_le_iff fun d => by
        rw [← vanishes_iff, ← vanishes_iff]
        exact hb n hn d⟩
  constructor
  · rintro ⟨s, hs, hann⟩
    have hmax := (maximalIdeal.isMaximal R).ne_top
    have hex : ∃ k : ℕ, s ∉ maximalIdeal R ^ k := by
      by_contra! h
      have hmem := Ideal.mem_iInf.mpr h
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hmax] at hmem
      exact hs hmem
    obtain ⟨k, hk⟩ := hex
    have hfamily : ∀ J : Ideal R, J ≤ maximalIdeal R ^ k →
        returns J ∧ ∀ n : ℕ, 0 < n → depth (J ^ n) = 0 := by
      intro J hJ
      have hj := depth_zero_of_socle J s (fun h => hk (hJ h)) hann
      have hp (n : ℕ) (hn : 0 < n) : depth (J ^ n) = 0 :=
        depth_zero_of_socle _ s (fun h => hk (hJ (Ideal.pow_le_self hn.ne' h))) hann
      exact ⟨⟨1, fun n hn => (hp n hn).trans hj.symm⟩, hp⟩
    refine ⟨fun hI => ?_, ⟨k, hfamily⟩⟩
    have hhigh (n : ℕ) (hn : k ≤ n) : depth (I ^ n) = 0 := by
      apply depth_zero_of_socle _ s _ hann
      intro h
      apply hk
      exact Ideal.pow_le_pow_right hn (pow_le_pow_left' (le_maximalIdeal hI) n h)
    exact ⟨fun ⟨b, hb⟩ => (hb (max b k) (le_max_left _ _)).symm.trans
        (hhigh (max b k) (le_max_right _ _)),
      fun h => ⟨k, fun n hn => (hhigh n hn).trans h.symm⟩⟩
  · intro hI
    have hp (n : ℕ) (hn : 0 < n) : depth (I ^ n) = 0 :=
      depth_zero_of_radical _ ((Ideal.radical_pow I hn.ne').trans hI)
    exact ⟨⟨1, fun n hn => (hp n hn).trans (depth_zero_of_radical I hI).symm⟩, hp⟩
