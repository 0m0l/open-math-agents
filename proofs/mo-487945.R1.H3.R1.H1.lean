import OMAReductions.R_mo_487945_R1_H3_R1

/-!
Proof of `mo-487945.R1.H3.R1.H1`: K-side admissible kernel fiber count and
the three K-side bridges (decrement bound, quotient type sequence, and
socle dimension identity) for cyclic products over a DVR.
-/

namespace OMA.P_mo_487945_R1_H3_R1_H1

open scoped BigOperators

section Basic

variable {R : Type} [CommRing R]

private abbrev DQ (π : R) (m : ℕ) : Type :=
  R ⧸ Ideal.span ({π ^ m} : Set R)

private noncomputable abbrev CP (π : R) {k : ℕ} (e : Fin k → ℕ) : Type :=
  (i : Fin k) → DQ π (e i)

private noncomputable def sVec (π : R) {k : ℕ} (e : Fin k → ℕ) (i : Fin k) : CP π e :=
  Pi.single i (if _h : 0 < e i then π ^ (e i - 1) • (1 : DQ π (e i)) else 0)

private noncomputable def fG (π : R) {k : ℕ} (e : Fin k → ℕ) (s : ℕ) :
    Submodule R (CP π e) :=
  Submodule.span R {x : CP π e | ∃ i : Fin k, s < e i ∧ x = sVec π e i}

private noncomputable def fDim (π : R) {k : ℕ} (e : Fin k → ℕ)
    (K : Submodule R (CP π e)) (s : ℕ) : ℕ :=
  (Module.length R ↥(K ⊓ fG π e s)).toNat

private noncomputable def soc (π : R) (M : Type) [AddCommGroup M] [Module R M] :
    Submodule R M :=
  Submodule.torsionBy R M π

private lemma soc_isTorsionBy (π : R) (M : Type) [AddCommGroup M] [Module R M] :
    Module.IsTorsionBy R (soc π M) π := by
  intro x
  apply Subtype.ext
  exact (Submodule.mem_torsionBy_iff (R := R) (M := M) (a := π) x.1).mp x.2

private noncomputable instance socModule (π : R) (M : Type) [AddCommGroup M] [Module R M] :
    Module (R ⧸ Ideal.span ({π} : Set R)) (soc π M) :=
  (soc_isTorsionBy π M).module (R := R)

private noncomputable def toRes (π : R) (M : Type) [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    Submodule (R ⧸ Ideal.span ({π} : Set R)) (soc π M) :=
  (Submodule.submodule_torsionBy_orderIso (a := π) (M := M)).symm
    (N.comap (soc π M).subtype)

private noncomputable def lvlMax {k : ℕ} (e : Fin k → ℕ) : ℕ :=
  Finset.univ.sup e

private noncomputable def lMult {k : ℕ} (e : Fin k → ℕ) (i : Fin (lvlMax e)) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => e j = (i : ℕ) + 1)).card

private lemma killed_one_eq_soc (π : R) (M : Type) [AddCommGroup M] [Module R M] :
    LinearMap.ker ((π ^ 1) • (LinearMap.id : M →ₗ[R] M)) = soc π M := by
  ext x
  simp [soc, LinearMap.mem_ker, Submodule.mem_torsionBy_iff]

private lemma toRes_inf (π : R) (M : Type) [AddCommGroup M] [Module R M]
    (A B : Submodule R M) :
    toRes π M (A ⊓ B) = toRes π M A ⊓ toRes π M B := by
  ext x
  rfl

private lemma toRes_mono (π : R) (M : Type) [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (h : A ≤ B) :
    toRes π M A ≤ toRes π M B := by
  intro x hx
  exact h hx

private lemma toRes_fG_top (π : R) {k : ℕ} (e : Fin k → ℕ) :
    toRes π (CP π e) (fG π e (lvlMax e)) = ⊥ := by
  have hbot : fG π e (lvlMax e) = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    have hle : e i ≤ lvlMax e := Finset.le_sup (Finset.mem_univ i)
    omega
  ext x
  simp only [Submodule.mem_bot]
  change (x : CP π e) ∈ fG π e (lvlMax e) ↔ x = 0
  rw [hbot, Submodule.mem_bot]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end Basic

section DVRHelpers

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private lemma fG_le_soc (π : R) {k : ℕ} (e : Fin k → ℕ) (s : ℕ) :
    fG π e s ≤ soc π (CP π e) := by
  have h := H3KFormula.flagG_le_killed_one π (e := e) s
  rw [← killed_one_eq_soc π (CP π e)]
  exact h

private lemma toRes_fG_zero (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ) :
    toRes π (CP π e) (fG π e 0) = ⊤ := by
  have hG : fG π e 0 =
      LinearMap.ker ((π ^ 1) • (LinearMap.id : CP π e →ₗ[R] CP π e)) ⊓
      LinearMap.range ((π ^ 0) • (LinearMap.id : CP π e →ₗ[R] CP π e)) :=
    H3KFormula.flagG_eq_killed_inf_powImage π hπ e 0
  have htop : ∀ x : CP π e,
      x ∈ LinearMap.range ((π ^ 0) • (LinearMap.id : CP π e →ₗ[R] CP π e)) := by
    intro x
    exact ⟨x, by simp⟩
  ext x
  simp only [Submodule.mem_top, iff_true]
  change (x : CP π e) ∈ fG π e 0
  rw [hG]
  refine ⟨?_, htop x.1⟩
  rw [killed_one_eq_soc π (CP π e)]
  exact x.2

private lemma fDim_eq_finrank (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    [Finite (CP π e)] (K : Submodule R (CP π e)) (s : ℕ) :
    let : (Ideal.span ({π} : Set R)).IsMaximal := by rw [← hπ.maximalIdeal_eq]; infer_instance
    let : Field (R ⧸ Ideal.span ({π} : Set R)) := Ideal.Quotient.field _
    fDim π e K s =
      Module.finrank (R ⧸ Ideal.span ({π} : Set R))
        ↥(toRes π (CP π e) K ⊓ toRes π (CP π e) (fG π e s)) := by
  have hle : K ⊓ fG π e s ≤ soc π (CP π e) :=
    le_trans inf_le_right (fG_le_soc π e s)
  have h := H3Bridges.length_toNat_eq_finrank_subspace π hπ (K ⊓ fG π e s) hle
  have hinf : toRes π (CP π e) (K ⊓ fG π e s) =
      toRes π (CP π e) K ⊓ toRes π (CP π e) (fG π e s) :=
    toRes_inf π (CP π e) K (fG π e s)
  have h' : fDim π e K s =
      Module.finrank (R ⧸ Ideal.span ({π} : Set R)) ↥(toRes π (CP π e) (K ⊓ fG π e s)) := h
  rw [h', hinf]

private lemma fDim_anti (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (K : Submodule R (CP π e)) {s r : ℕ} (hsr : s ≤ r) :
    fDim π e K r ≤ fDim π e K s := by
  unfold fDim
  have hfin := H3KFormula.length_CyclicProd_ne_top π hπ e
  have hle : K ⊓ fG π e r ≤ K ⊓ fG π e s :=
    inf_le_inf_left K (H3KFormula.flagG_anti π e hsr)
  exact ENat.toNat_le_toNat
    (Module.length_le_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))
    (H3KFormula.length_submodule_ne_top hfin _)

private lemma finrank_toRes_fG (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (s : ℕ) :
    let : (Ideal.span ({π} : Set R)).IsMaximal := by rw [← hπ.maximalIdeal_eq]; infer_instance
    let : Field (R ⧸ Ideal.span ({π} : Set R)) := Ideal.Quotient.field _
    Module.finrank (R ⧸ Ideal.span ({π} : Set R)) ↥(toRes π (CP π e) (fG π e s)) =
      (Finset.univ.filter (fun j : Fin k => s < e j)).card := by
  classical
  let S := {j : Fin k // s < e j}
  let v : S → soc π (CP π e) := fun j =>
    ⟨sVec π e j.1, by
      rw [soc, Submodule.mem_torsionBy_iff]
      exact H3KFormula.pi_smul_socleVec_eq_zero π j.1⟩
  have hspan : toRes π (CP π e) (fG π e s) =
      Submodule.span (R ⧸ Ideal.span ({π} : Set R)) (Set.range v) := by
    apply le_antisymm
    · intro x hx
      have hxG : x.1 ∈ fG π e s := hx
      let W : Submodule R (CP π e) :=
        ((Submodule.submodule_torsionBy_orderIso (a := π) (M := CP π e))
          (Submodule.span (R ⧸ Ideal.span ({π} : Set R)) (Set.range v))).map
            (soc π (CP π e)).subtype
      have hG_le : fG π e s ≤ W := by
        apply Submodule.span_le.mpr
        rintro y ⟨j, hj, rfl⟩
        refine ⟨v ⟨j, hj⟩, ?_, rfl⟩
        exact @Submodule.subset_span (R ⧸ Ideal.span ({π} : Set R)) (soc π (CP π e)) _ _
          (socModule π (CP π e)) (Set.range v) (v ⟨j, hj⟩) ⟨⟨j, hj⟩, rfl⟩
      have hxW : x.1 ∈ W := hG_le hxG
      obtain ⟨y, hy, hyx⟩ := hxW
      have hxy : y = x := Subtype.ext hyx
      subst hxy
      exact hy
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.1, j.2, rfl⟩
  have hlin : @LinearIndependent S (R ⧸ Ideal.span ({π} : Set R)) (soc π (CP π e))
      v _ _ (socModule π (CP π e)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    have hval := congrArg (fun x : soc π (CP π e) => x.1 j₀.1) hc
    have hsum_val : (∑ j : S, c j • v j).1 j₀.1 =
        (c j₀ • v j₀).1 j₀.1 := by
      have hsub : (∑ j : S, c j • v j).1 = ∑ j : S, (c j • v j).1 :=
        AddSubmonoidClass.coe_finsetSum (fun j => c j • v j) Finset.univ
      rw [hsub, Finset.sum_apply]
      refine Finset.sum_eq_single j₀ ?_ (by simp)
      intro j _ hne
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (c j)
      have hsmul : (c j • v j).1 = r • (v j).1 := by
        rw [← hr]
        rfl
      rw [hsmul, Pi.smul_apply]
      have hne' : j₀.1 ≠ j.1 := fun h => hne (Subtype.ext h.symm)
      have hzero : (v j).1 j₀.1 = 0 := by
        dsimp [v, sVec]
        exact Pi.single_eq_of_ne hne' _
      rw [hzero, smul_zero]
    rw [hsum_val] at hval
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (c j₀)
    have hsmul : (c j₀ • v j₀).1 j₀.1 = r • (v j₀).1 j₀.1 := by
      have : (c j₀ • v j₀).1 = r • (v j₀).1 := by rw [← hr]; rfl
      exact congrFun this j₀.1
    rw [hsmul] at hval
    have hpos : 0 < e j₀.1 := by have := j₀.2; omega
    have hv0 : (v j₀).1 j₀.1 = π ^ (e j₀.1 - 1) • (1 : DQ π (e j₀.1)) := by
      dsimp [v, sVec]
      rw [Pi.single_eq_same, if_pos hpos]
    rw [hv0] at hval
    have hmk : (Submodule.Quotient.mk (r * π ^ (e j₀.1 - 1)) : DQ π (e j₀.1)) = 0 := by
      change (r • (π ^ (e j₀.1 - 1) • (Submodule.Quotient.mk (1 : R) : DQ π (e j₀.1)))) = 0 at hval
      rw [smul_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at hval
      exact hval
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hmk
    obtain ⟨t, ht⟩ := hmk
    have hpow : π ^ (e j₀.1) = π * π ^ (e j₀.1 - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hpos]
    rw [hpow, show π * π ^ (e j₀.1 - 1) * t = (π * t) * π ^ (e j₀.1 - 1) by ring] at ht
    have hne : π ^ (e j₀.1 - 1) ≠ 0 := pow_ne_zero _ hπ.ne_zero
    have hr_eq : r = π * t := mul_right_cancel₀ hne ht
    rw [← hr, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨t, hr_eq⟩
  have hmax : (Ideal.span ({π} : Set R)).IsMaximal := by
    rw [← hπ.maximalIdeal_eq]; infer_instance
  let : Field (R ⧸ Ideal.span ({π} : Set R)) := Ideal.Quotient.field _
  rw [hspan, finrank_span_eq_card hlin, Fintype.card_subtype]

private lemma suffix_a_iff_diff {L : ℕ} (d : ℕ → ℕ) (hdL : d L = 0)
    (hanti : ∀ s, d (s + 1) ≤ d s) (a : Fin L → ℕ) :
    (∀ i : Fin L, d (i : ℕ) - d ((i : ℕ) + 1) = a i) ↔
      (∀ s ≤ L, d s = ∑ i : Fin L, if s ≤ (i : ℕ) then a i else 0) := by
  constructor
  · intro hdiff s hs
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hs
    induction t generalizing s with
    | zero =>
      have hsL : s = L := by omega
      subst s
      rw [hdL]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hnot : ¬ L ≤ (i : ℕ) := by omega
      simp [hnot]
    | succ t ih =>
      have hsL : s < L := by omega
      have h1 := ih (s + 1) (by omega) (by omega)
      have hle := hanti s
      have hd := hdiff ⟨s, hsL⟩
      have hnext : d s = d (s + 1) + a ⟨s, hsL⟩ := by
        change d s - d (s + 1) = a ⟨s, hsL⟩ at hd
        omega
      rw [hnext, h1]
      have hstep := H3ModFlags.sum_suffix_step (L := L) a ⟨s, hsL⟩
      simpa using hstep.symm
  · intro hsuff i
    have h0 := hsuff (i : ℕ) (by omega)
    have h1 := hsuff ((i : ℕ) + 1) (by omega)
    have hstep := H3ModFlags.sum_suffix_step (L := L) a i
    rw [h0, h1, hstep]
    omega

private lemma card_gt_sub_gt_succ {k : ℕ} (e : Fin k → ℕ) (s : ℕ) :
    (Finset.univ.filter (fun j : Fin k => s < e j)).card -
      (Finset.univ.filter (fun j : Fin k => s + 1 < e j)).card =
      (Finset.univ.filter (fun j : Fin k => e j = s + 1)).card := by
  have hunion : Finset.univ.filter (fun j : Fin k => s < e j) =
      Finset.univ.filter (fun j : Fin k => e j = s + 1) ∪
      Finset.univ.filter (fun j : Fin k => s + 1 < e j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => e j = s + 1))
      (Finset.univ.filter (fun j : Fin k => s + 1 < e j)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  omega

private lemma sum_lMult_eq {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i) :
    ∑ i : Fin (lvlMax e), lMult e i = k := by
  classical
  let f : Fin k → Fin (lvlMax e) := fun j =>
    ⟨e j - 1, by
      have h1 := he j
      have h2 : e j ≤ lvlMax e := Finset.le_sup (Finset.mem_univ j)
      omega⟩
  have hsum : ∑ i : Fin (lvlMax e),
      (Finset.univ.filter (fun j : Fin k => f j = i)).card = (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ) (g := f) (fun _ _ => Finset.mem_univ _)]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  refine Eq.trans ?_ hsum
  apply Finset.sum_congr rfl
  intro i _
  unfold lMult
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff]
  have hj := he j
  omega

private lemma fDim_step_le_lMult (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    [Finite (CP π e)] (K : Submodule R (CP π e)) (i : Fin (lvlMax e)) :
    fDim π e K (i : ℕ) - fDim π e K ((i : ℕ) + 1) ≤ lMult e i := by
  classical
  have hmax : (Ideal.span ({π} : Set R)).IsMaximal := by
    rw [← hπ.maximalIdeal_eq]; infer_instance
  let : Field (R ⧸ Ideal.span ({π} : Set R)) := Ideal.Quotient.field _
  have : Finite (soc π (CP π e)) := Subtype.finite
  have : Module.Finite (R ⧸ Ideal.span ({π} : Set R)) (soc π (CP π e)) :=
    Module.Finite.of_finite
  let F' := R ⧸ Ideal.span ({π} : Set R)
  let W := toRes π (CP π e) K
  let G0 := toRes π (CP π e) (fG π e (i : ℕ))
  let G1 := toRes π (CP π e) (fG π e ((i : ℕ) + 1))
  have hG10 : G1 ≤ G0 := toRes_mono π (CP π e) (H3KFormula.flagG_anti π e (Nat.le_succ _))
  let A := W ⊓ G0
  have hinf : A ⊓ G1 = W ⊓ G1 := by
    dsimp [A]
    rw [inf_assoc, inf_eq_right.mpr hG10]
  have hsup : A ⊔ G1 ≤ G0 := sup_le inf_le_right hG10
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K := F') A G1
  have hsup_le : Module.finrank F' ↥(A ⊔ G1) ≤ Module.finrank F' ↥G0 :=
    Submodule.finrank_mono (R := F') hsup
  have hfd0 : fDim π e K (i : ℕ) = Module.finrank F' ↥A := fDim_eq_finrank π hπ e K (i : ℕ)
  have hfd1 : fDim π e K ((i : ℕ) + 1) = Module.finrank F' ↥(A ⊓ G1) := by
    rw [hinf]
    exact fDim_eq_finrank π hπ e K ((i : ℕ) + 1)
  have hG0card : Module.finrank F' ↥G0 =
      (Finset.univ.filter (fun j : Fin k => (i : ℕ) < e j)).card :=
    finrank_toRes_fG π hπ e (i : ℕ)
  have hG1card : Module.finrank F' ↥G1 =
      (Finset.univ.filter (fun j : Fin k => (i : ℕ) + 1 < e j)).card :=
    finrank_toRes_fG π hπ e ((i : ℕ) + 1)
  have hdiff := card_gt_sub_gt_succ e (i : ℕ)
  unfold lMult
  omega

private lemma typeSeq_quot_ge_sup (π : R) {k : ℕ} (e : Fin k → ℕ)
    (K : Submodule R (CP π e)) {t : ℕ} (ht : lvlMax e ≤ t) :
    (Module.length R (LinearMap.ker ((π ^ (t + 1)) • (LinearMap.id : (CP π e ⧸ K) →ₗ[R] (CP π e ⧸ K))))).toNat -
      (Module.length R (LinearMap.ker ((π ^ t) • (LinearMap.id : (CP π e ⧸ K) →ₗ[R] (CP π e ⧸ K))))).toNat = 0 := by
  have hkill : ∀ (s : ℕ), lvlMax e ≤ s →
      LinearMap.ker ((π ^ s) • (LinearMap.id : (CP π e ⧸ K) →ₗ[R] (CP π e ⧸ K))) = ⊤ := by
    intro s hs
    ext q
    simp only [Submodule.mem_top, iff_true, LinearMap.mem_ker, LinearMap.smul_apply,
      LinearMap.id_apply]
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [← Submodule.Quotient.mk_smul]
      have hx : π ^ s • x = 0 := by
        funext j
        have hle : e j ≤ s := le_trans (Finset.le_sup (Finset.mem_univ j)) hs
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [Pi.smul_apply, hd, pow_add, mul_comm (π ^ e j) (π ^ d), mul_smul]
        have hz : π ^ e j • x j = 0 := H3Class.pow_smul_DVRQuot_eq_zero π (e j) (x j)
        rw [hz, smul_zero]
        rfl
      rw [hx, Submodule.Quotient.mk_zero]
  rw [hkill (t + 1) (by omega), hkill t ht, Nat.sub_self]

end DVRHelpers

theorem solution : OMA.R_mo_487945_R1_H3_R1.H1 := by
  classical
  intro R _ _ _ π hπ _ _ k e he _ _
  have hmax : (Ideal.span ({π} : Set R)).IsMaximal := by
    rw [← hπ.maximalIdeal_eq]; infer_instance
  let : Field (R ⧸ Ideal.span ({π} : Set R)) := Ideal.Quotient.field _
  have hpow1 : Ideal.span ({π ^ 1} : Set R) = Ideal.span ({π} : Set R) := by rw [pow_one]
  have hfinF' : Finite (R ⧸ Ideal.span ({π} : Set R)) := by
    rw [← hpow1]
    infer_instance
  let : Fintype (R ⧸ Ideal.span ({π} : Set R)) := Fintype.ofFinite _
  have : Finite (soc π (CP π e)) := Subtype.finite
  have : Module.Finite (R ⧸ Ideal.span ({π} : Set R)) (soc π (CP π e)) :=
    Module.Finite.of_finite
  let F' := R ⧸ Ideal.span ({π} : Set R)
  let V := soc π (CP π e)
  let L := lvlMax e
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Conjunct 1: K-side fiber count
    intro w hw
    let a : Fin L → ℕ := fun i => lMult e i - w i
    have hcard_F' := H3ModFlags.card_subspaces_decreasingFlag_increment
      (F := F') (V := V) (L := L)
      (flag := fun s => toRes π (CP π e) (fG π e s))
      (m := lMult e) (a := a)
      (toRes_fG_zero π hπ e)
      (toRes_fG_top π e)
      (fun s _ => toRes_mono π (CP π e) (H3KFormula.flagG_anti π e (Nat.le_succ s)))
      (fun s hs => by
        rw [finrank_toRes_fG π hπ e s, finrank_toRes_fG π hπ e (s + 1)]
        exact card_gt_sub_gt_succ e s)
    have hq_eq : Nat.card F' = Nat.card (IsLocalRing.ResidueField R) := by
      have h := H3Field.card_quot_span_eq_residueField π hπ
      rw [hpow1] at h
      exact h
    have hhall_eq := H3Hall.hallSubmoduleTerm_eq_of_card_eq (F := F')
      (K := IsLocalRing.ResidueField R) hq_eq (lMult e) a
    refine Eq.trans ?_ (hcard_F'.trans hhall_eq)
    let pK : {K : Submodule R (CP π e) // K ≤ soc π (CP π e)} ≃ Submodule F' V :=
      { toFun := fun K => toRes π (CP π e) K.1
        invFun := fun W =>
          ⟨((Submodule.submodule_torsionBy_orderIso (a := π) (M := CP π e)) W).map
              (soc π (CP π e)).subtype,
            Submodule.map_subtype_le _ _⟩
        left_inv := by
          rintro ⟨K, hK⟩
          apply Subtype.ext
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact hy
          · intro hx
            exact ⟨⟨x, hK hx⟩, hx, rfl⟩
        right_inv := by
          intro W
          ext x
          constructor
          · rintro ⟨y, hy, hyx⟩
            have h : y = x := Subtype.ext hyx
            subst h
            exact hy
          · intro hx
            exact ⟨x, hx, rfl⟩ }
    have hprop : ∀ K : {K : Submodule R (CP π e) // K ≤ soc π (CP π e)},
        (∀ i : Fin L, lMult e i - (fDim π e K.1 (i : ℕ) - fDim π e K.1 ((i : ℕ) + 1)) = w i) ↔
        (∀ s ≤ L, Module.finrank F' ↥(pK K ⊓ toRes π (CP π e) (fG π e s)) =
          ∑ i : Fin L, if s ≤ (i : ℕ) then a i else 0) := by
      intro K
      have hiff1 : (∀ i : Fin L, lMult e i - (fDim π e K.1 (i : ℕ) - fDim π e K.1 ((i : ℕ) + 1)) = w i) ↔
          (∀ i : Fin L, fDim π e K.1 (i : ℕ) - fDim π e K.1 ((i : ℕ) + 1) = a i) := by
        constructor <;> intro h i
        · have hi := h i
          have hstep := fDim_step_le_lMult π hπ e K.1 i
          have hwi : w i ≤ lMult e i := hw i
          dsimp [a]
          omega
        · have hi := h i
          have hstep := fDim_step_le_lMult π hπ e K.1 i
          have hwi : w i ≤ lMult e i := hw i
          dsimp [a] at hi
          omega
      have hiff2 := suffix_a_iff_diff (L := L) (d := fDim π e K.1)
        (H3KFormula.flagDim_sup_eq_zero π e K.1)
        (fun s => fDim_anti π hπ e K.1 (Nat.le_succ s)) a
      rw [hiff1, hiff2]
      constructor <;> intro h s hs
      · exact (fDim_eq_finrank π hπ e K.1 s).symm.trans (h s hs)
      · exact (fDim_eq_finrank π hπ e K.1 s).trans (h s hs)
    exact Nat.card_congr (Equiv.subtypeEquiv pK hprop)
  · -- Conjunct 2: flagDim decrement <= layer multiplicity
    intro K _ i
    exact fDim_step_le_lMult π hπ e K i
  · -- Conjunct 3: typeSeq of quotient
    intro K hK t
    split_ifs with ht
    · have ht' : t < lvlMax e := ht
      have hK_kill : K ≤ LinearMap.ker ((π ^ 1) • (LinearMap.id : CP π e →ₗ[R] CP π e)) := by
        rw [killed_one_eq_soc]
        exact hK
      have hq := H3KFormula.typeSeq_quotient_eq_card_add_flagDim_sub π hπ e K hK_kill
        (t := t + 1) (by omega) (by change t + 1 ≤ lvlMax e; omega)
      have hlam := H3LeadIExtra.lambdaPrimeFromLayers_eq_card_ge e he (t + 2)
      have hmult := H3LeadI.h3LayerMult_eq_filter_card e ⟨t, ht'⟩
      have hstep := fDim_step_le_lMult π hπ e K ⟨t, ht'⟩
      have hanti := fDim_anti π hπ e K (Nat.le_succ t)
      have hpart : (Finset.univ.filter (fun j : Fin k => t + 1 ≤ e j)).card =
          (Finset.univ.filter (fun j : Fin k => t + 2 ≤ e j)).card +
          (Finset.univ.filter (fun j : Fin k => e j = t + 1)).card := by
        have hunion : Finset.univ.filter (fun j : Fin k => t + 1 ≤ e j) =
            Finset.univ.filter (fun j : Fin k => t + 2 ≤ e j) ∪
            Finset.univ.filter (fun j : Fin k => e j = t + 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          omega
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => t + 2 ≤ e j))
            (Finset.univ.filter (fun j : Fin k => e j = t + 1)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          omega
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      change _ = _ + (_ - (_ - _))
      rw [hlam, hmult]
      rw [Nat.add_sub_cancel] at hq
      change _ = (Finset.univ.filter (fun j : Fin k => t + 1 ≤ e j)).card +
        fDim π e K (t + 1) - fDim π e K t at hq
      rw [hq, hpart]
      change _ = _ + ((Finset.univ.filter (fun j : Fin k => e j = t + 1)).card -
        (fDim π e K t - fDim π e K (t + 1)))
      unfold lMult at hstep
      dsimp only at hstep
      rw [Nat.succ_eq_add_one] at hanti
      omega
    · have ht' : ¬ t < lvlMax e := ht
      exact typeSeq_quot_ge_sup π e K (by omega)
  · -- Conjunct 4: ellW = kernelDim
    intro K hK
    have hK_kill : K ≤ LinearMap.ker ((π ^ 1) • (LinearMap.id : CP π e →ₗ[R] CP π e)) := by
      rw [killed_one_eq_soc]
      exact hK
    have h0 := H3KFormula.flagDim_zero π hπ e K hK_kill
    have hL := H3KFormula.flagDim_sup_eq_zero π e K
    have htele := (suffix_a_iff_diff (L := L) (d := fDim π e K) hL
      (fun s => fDim_anti π hπ e K (Nat.le_succ s))
      (fun i => fDim π e K (i : ℕ) - fDim π e K ((i : ℕ) + 1))).mp (fun _ => rfl) 0 (Nat.zero_le L)
    have hsum_diff : ∑ i : Fin L, (fDim π e K (i : ℕ) - fDim π e K ((i : ℕ) + 1)) =
        (Module.length R K).toNat := by
      have hif : ∑ i : Fin L, (if 0 ≤ (i : ℕ) then fDim π e K (i : ℕ) - fDim π e K ((i : ℕ) + 1) else 0) =
          ∑ i : Fin L, (fDim π e K (i : ℕ) - fDim π e K ((i : ℕ) + 1)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      rw [hif] at htele
      rw [← htele]
      exact h0
    have hsum_k : ∑ i : Fin L, lMult e i = k := sum_lMult_eq e he
    have hsum_add : (∑ i : Fin L, (lMult e i - (fDim π e K (i : ℕ) - fDim π e K ((i : ℕ) + 1)))) +
        (∑ i : Fin L, (fDim π e K (i : ℕ) - fDim π e K ((i : ℕ) + 1))) =
        ∑ i : Fin L, lMult e i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel (fDim_step_le_lMult π hπ e K i)
    have htor : Module.IsTorsionBy R K π := H3Pair.isTorsionBy_of_le_torsionBy hK
    have : Finite K := Subtype.finite
    have hlen := H3Bridges.length_toNat_eq_finrank_isTorsionBy π hπ htor
    change k - (∑ i : Fin L, (lMult e i - (fDim π e K (i : ℕ) - fDim π e K ((i : ℕ) + 1)))) =
      @Module.finrank (R ⧸ Ideal.span {π}) K _ _ (htor.module (R := R))
    rw [← hlen, ← hsum_diff]
    omega

end OMA.P_mo_487945_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_487945_R1_H3_R1.H1 :=
  OMA.P_mo_487945_R1_H3_R1_H1.solution
