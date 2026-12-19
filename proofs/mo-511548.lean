import OMAStatements.S_mo_511548

namespace OMA.S_mo_511548

section Binomials

open Classical

private lemma one_lt_card_field (F : Type*) [Field F] [Fintype F] : 1 < Fintype.card F :=
  Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩

private lemma q_sub_ne_zero {q : ℕ} (hq : 1 < q) {a b : ℕ} (h : b < a) :
    (q : ℂ) ^ a - (q : ℂ) ^ b ≠ 0 := by
  intro heq
  have hpow : (q : ℝ) ^ a = (q : ℝ) ^ b := by
    have h1 : ((q : ℕ) : ℂ) ^ a = ((q : ℕ) : ℂ) ^ b := sub_eq_zero.mp heq
    exact_mod_cast h1
  have hlt : (q : ℝ) ^ b < (q : ℝ) ^ a := by
    gcongr
    exact_mod_cast hq
  exact hlt.ne' hpow

private lemma q_pow_ne_zero {q : ℕ} (_hq : 1 < q) (a : ℕ) : (q : ℂ) ^ a ≠ 0 := by
  apply pow_ne_zero
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma qBinom_denom_ne_zero {q : ℕ} (hq : 1 < q) (b : ℕ) :
    (∏ s ∈ Finset.range b, ((q : ℂ) ^ b - (q : ℂ) ^ s)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro s hs
  exact q_sub_ne_zero hq (Finset.mem_range.mp hs)

private lemma qBinom_zero (q a : ℕ) : qBinom q a 0 = 1 := by
  simp [qBinom]

private lemma qBinom_self {q : ℕ} (hq : 1 < q) (a : ℕ) : qBinom q a a = 1 := by
  unfold qBinom
  exact div_self (qBinom_denom_ne_zero hq a)

private lemma qBinom_eq_zero_of_lt {q : ℕ} (_hq : 1 < q) {a b : ℕ} (hab : a < b) :
    qBinom q a b = 0 := by
  unfold qBinom
  have hnum : (∏ s ∈ Finset.range b, ((q : ℂ) ^ a - (q : ℂ) ^ s)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hab)
    simp
  rw [hnum, zero_div]

private lemma qBinom_ne_zero {q : ℕ} (hq : 1 < q) {a b : ℕ} (hba : b ≤ a) :
    qBinom q a b ≠ 0 := by
  unfold qBinom
  apply div_ne_zero
  · rw [Finset.prod_ne_zero_iff]
    intro s hs
    exact q_sub_ne_zero hq (lt_of_lt_of_le (Finset.mem_range.mp hs) hba)
  · exact qBinom_denom_ne_zero hq b

private lemma qBinom_prod_shift {q : ℕ} (a s : ℕ) :
    (∏ t ∈ Finset.range (s + 1), ((q : ℂ) ^ (a + 1) - (q : ℂ) ^ t)) =
      ((q : ℂ) ^ (a + 1) - 1) * (q : ℂ) ^ s *
        (∏ u ∈ Finset.range s, ((q : ℂ) ^ a - (q : ℂ) ^ u)) := by
  rw [Finset.prod_range_succ']
  have hterm :
      (∏ u ∈ Finset.range s, ((q : ℂ) ^ (a + 1) - (q : ℂ) ^ (u + 1))) =
        (q : ℂ) ^ s * (∏ u ∈ Finset.range s, ((q : ℂ) ^ a - (q : ℂ) ^ u)) := by
    calc
      (∏ u ∈ Finset.range s, ((q : ℂ) ^ (a + 1) - (q : ℂ) ^ (u + 1)))
          = ∏ u ∈ Finset.range s, (q : ℂ) * ((q : ℂ) ^ a - (q : ℂ) ^ u) := by
              refine Finset.prod_congr rfl fun u _ => ?_
              rw [pow_succ', pow_succ', mul_sub]
      _ = (∏ _u ∈ Finset.range s, (q : ℂ)) *
            (∏ u ∈ Finset.range s, ((q : ℂ) ^ a - (q : ℂ) ^ u)) :=
          Finset.prod_mul_distrib
      _ = (q : ℂ) ^ s * (∏ u ∈ Finset.range s, ((q : ℂ) ^ a - (q : ℂ) ^ u)) := by
          simp
  rw [hterm]
  simp only [pow_zero]
  ring

private lemma qBinom_succ_step {q : ℕ} (hq : 1 < q) {a s : ℕ} (hsa : s ≤ a) :
    qBinom q a (s + 1) =
      qBinom q a s * ((q : ℂ) ^ (a - s) - 1) / ((q : ℂ) ^ (s + 1) - 1) := by
  unfold qBinom
  rw [Finset.prod_range_succ, qBinom_prod_shift s s]
  have hden0 : (∏ t ∈ Finset.range s, ((q : ℂ) ^ s - (q : ℂ) ^ t)) ≠ 0 :=
    qBinom_denom_ne_zero hq s
  have hqs0 : (q : ℂ) ^ s ≠ 0 := q_pow_ne_zero hq s
  have hs10 : (q : ℂ) ^ (s + 1) - 1 ≠ 0 := by
    simpa using q_sub_ne_zero hq (Nat.succ_pos s)
  have hpow : (q : ℂ) ^ a - (q : ℂ) ^ s = (q : ℂ) ^ s * ((q : ℂ) ^ (a - s) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hsa]
  rw [hpow]
  field_simp [hden0, hqs0, hs10]

private lemma qBinom_diag_shift_step {q : ℕ} (hq : 1 < q) (B s : ℕ) :
    qBinom q (B + s + 1) (s + 1) =
      qBinom q (B + s) s * ((q : ℂ) ^ (B + s + 1) - 1) / ((q : ℂ) ^ (s + 1) - 1) := by
  unfold qBinom
  rw [qBinom_prod_shift (B + s) s, qBinom_prod_shift s s]
  have hden0 : (∏ t ∈ Finset.range s, ((q : ℂ) ^ s - (q : ℂ) ^ t)) ≠ 0 :=
    qBinom_denom_ne_zero hq s
  have hqs0 : (q : ℂ) ^ s ≠ 0 := q_pow_ne_zero hq s
  have hs10 : (q : ℂ) ^ (s + 1) - 1 ≠ 0 := by
    simpa using q_sub_ne_zero hq (Nat.succ_pos s)
  field_simp [hden0, hqs0, hs10]

private lemma cCoeff_recurrence {q : ℕ} (hq : 1 < q) {n k j s : ℕ}
    (hjk : j ≤ k) (hkn : k ≤ n - k) (hsj : s < j) :
    cCoeff q n k j (s + 1) * ((q : ℂ) ^ (k - s) - 1) +
      cCoeff q n k j s * (q : ℂ) ^ (k - s) * ((q : ℂ) ^ (n - k - j + s + 1) - 1) = 0 := by
  have hsk : s < k := lt_of_lt_of_le hsj hjk
  have hjnk : j ≤ n - k := le_trans hjk hkn
  have hB : n - k - j + (s + 1) = (n - k - j) + s + 1 := by omega
  unfold cCoeff
  rw [hB, qBinom_diag_shift_step hq (n - k - j) s, qBinom_succ_step hq hsk.le]
  have hpowTri : (s + 1) * s / 2 = s * (s - 1) / 2 + s := by
    cases s with
    | zero => simp
    | succ s' =>
      have h1 : (s' + 2) * (s' + 1) = (s' + 1) * s' + 2 * (s' + 1) := by ring
      have h2 : (s' + 1) - 1 = s' := Nat.succ_sub_one s'
      rw [h1, h2, Nat.add_mul_div_left _ _ (by norm_num)]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqk0 : qBinom q k s ≠ 0 := qBinom_ne_zero hq hsk.le
  have hqks0 : (q : ℂ) ^ (k - s) - 1 ≠ 0 := by
    simpa using q_sub_ne_zero hq (Nat.sub_pos_of_lt hsk)
  have hqs10 : (q : ℂ) ^ (s + 1) - 1 ≠ 0 := by
    simpa using q_sub_ne_zero hq (Nat.succ_pos s)
  have hpowk : (q : ℂ) ^ ((s + 1) * k) = (q : ℂ) ^ (s * k) * (q : ℂ) ^ k := by
    rw [Nat.succ_mul, pow_add]
  have hpowk2 : (q : ℂ) ^ k = (q : ℂ) ^ (k - s) * (q : ℂ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hsk.le]
  have hpowt_ne : (q : ℂ) ^ (s * (s - 1) / 2) ≠ 0 := q_pow_ne_zero hq _
  have hqs_ne : (q : ℂ) ^ s ≠ 0 := q_pow_ne_zero hq s
  have hneg : (-1 : ℂ) ^ (s + 1) = -(-1 : ℂ) ^ s := by rw [pow_succ]; ring
  simp only [Nat.add_sub_cancel]
  rw [hneg, hpowTri, pow_add, hpowk, hpowk2]
  field_simp [hqk0, hqks0, hqs10, hpowt_ne, hqs_ne, hq0]
  ring

private lemma cCoeff_top_ne_zero {q : ℕ} (hq : 1 < q) {n k j : ℕ}
    (hjk : j ≤ k) (hkn : k ≤ n - k) :
    qBinom q k j * cCoeff q n k j j ≠ 0 := by
  unfold cCoeff
  have hjnk : j ≤ n - k := le_trans hjk hkn
  have h1 : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have h2 : (q : ℂ) ^ (j * k) ≠ 0 := q_pow_ne_zero hq _
  have h3 : (q : ℂ) ^ (j * (j - 1) / 2) ≠ 0 := q_pow_ne_zero hq _
  have h4 : qBinom q (n - k) j ≠ 0 := qBinom_ne_zero hq hjnk
  have h5 : qBinom q k j ≠ 0 := qBinom_ne_zero hq hjk
  rw [Nat.sub_add_cancel hjnk]
  simp [h1, h2, h3, h4, h5]

private noncomputable def coeffSeq (q : ℕ) (Φ : ℕ → ℂ) (s : ℕ) : ℂ :=
  Φ s - ∑ t : Fin s, coeffSeq q Φ t.1 * qBinom q s t.1
decreasing_by exact t.2

private lemma coeffSeq_eq {q : ℕ} (hq : 1 < q) (Φ : ℕ → ℂ) {j r : ℕ} (hr : r < j) :
    ∑ s ∈ Finset.range j, coeffSeq q Φ s * qBinom q r s = Φ r := by
  have hr_mem : r ∈ Finset.range j := Finset.mem_range.mpr hr
  rw [← Finset.sum_erase_add _ _ hr_mem]
  have hrest :
      (Finset.range j).erase r = Finset.range r ∪ ((Finset.range j).filter (r < ·)) := by
    ext s
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_filter]
    omega
  have hdisj : Disjoint (Finset.range r) ((Finset.range j).filter (r < ·)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Finset.mem_range] at hs1
    rw [Finset.mem_filter] at hs2
    omega
  rw [hrest, Finset.sum_union hdisj]
  have hzero :
      ∑ s ∈ (Finset.range j).filter (r < ·), coeffSeq q Φ s * qBinom q r s = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_filter] at hs
    rw [qBinom_eq_zero_of_lt hq hs.2, mul_zero]
  rw [hzero, add_zero, qBinom_self hq r, mul_one]
  have hdef : coeffSeq q Φ r = Φ r - ∑ t ∈ Finset.range r, coeffSeq q Φ t * qBinom q r t := by
    rw [coeffSeq, Fin.sum_univ_eq_sum_range (fun t => coeffSeq q Φ t * qBinom q r t)]
  rw [hdef]
  ring

end Binomials

section SubspaceCounting

open Classical

private lemma finrank_comap_subtype {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {A B : Submodule F E} (h : A ≤ B) :
    Module.finrank F ↥(A.comap B.subtype) = Module.finrank F A :=
  LinearEquiv.finrank_eq
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def subEquivGL {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {r : ℕ}
    (U : { U : Submodule F E // Module.finrank F U = r }) :
    { v : Fin r → E // LinearIndependent F v ∧ Submodule.span F (Set.range v) = U.1 } ≃
      Matrix.GeneralLinearGroup (Fin r) F :=
  let bU : Module.Basis (Fin r) F U.1 := Module.finBasisOfFinrankEq F U.1 U.2
  { toFun := fun v =>
      have hv_mem : ∀ i, v.1 i ∈ U.1 := fun i =>
        (congrArg (fun S : Submodule F E => v.1 i ∈ S) v.2.2).mp (Submodule.subset_span ⟨i, rfl⟩)
      let vU : Fin r → U.1 := fun i => ⟨v.1 i, hv_mem i⟩
      have hv_indep : LinearIndependent F vU :=
        LinearIndependent.of_comp U.1.subtype v.2.1
      have hv_span : ⊤ ≤ Submodule.span F (Set.range vU) := by
        intro x _
        have hx : x.1 ∈ Submodule.span F (Set.range v.1) := by
          rw [v.2.2]
          exact x.2
        have hx' : x.1 ∈ Submodule.map U.1.subtype (Submodule.span F (Set.range vU)) := by
          rw [Submodule.map_span, ← Set.range_comp]
          exact hx
        rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
        have hyx' : y = x := Subtype.ext hyx
        rwa [← hyx']
      let bv : Module.Basis (Fin r) F U.1 := Module.Basis.mk hv_indep hv_span
      let e : U.1 ≃ₗ[F] U.1 := bU.equiv bv (Equiv.refl (Fin r))
      (Matrix.GeneralLinearGroup.toLin' bU).symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
    invFun := fun g =>
      let e : U.1 ≃ₗ[F] U.1 := (Matrix.GeneralLinearGroup.toLin' bU g).toLinearEquiv
      let v : Fin r → E := fun i => (e (bU i)).1
      ⟨v, by
        have hind : LinearIndependent F (fun i => e (bU i)) :=
          bU.linearIndependent.map' e.toLinearMap e.ker
        have hind' : LinearIndependent F v :=
          hind.map' U.1.subtype (LinearMap.ker_eq_bot.mpr U.1.injective_subtype)
        refine ⟨hind', ?_⟩
        have hsp : Submodule.span F (Set.range fun i => e (bU i)) = ⊤ :=
          (bU.map e).span_eq
        calc
          Submodule.span F (Set.range v)
              = Submodule.map U.1.subtype (Submodule.span F (Set.range fun i => e (bU i))) := by
                  rw [Submodule.map_span, ← Set.range_comp]
                  rfl
          _ = Submodule.map U.1.subtype ⊤ := by rw [hsp]
          _ = U.1 := Submodule.map_subtype_top U.1⟩
    left_inv := fun v => by
      ext i
      simp
    right_inv := fun g => by
      apply (Matrix.GeneralLinearGroup.toLin' bU).injective
      apply Units.ext
      apply bU.ext
      intro i
      apply Subtype.ext
      simp [LinearMap.GeneralLinearGroup.ofLinearEquiv] }

private lemma card_submodules_eq {F E : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] {r : ℕ} (hr : r ≤ Module.finrank F E) :
    (Nat.card { U : Submodule F E // Module.finrank F U = r } : ℂ) =
      qBinom (Fintype.card F) (Module.finrank F E) r := by
  have : Finite E := by
    let b := Module.finBasis F E
    exact Finite.of_equiv _ b.equivFun.toEquiv.symm
  let S := { v : Fin r → E // LinearIndependent F v }
  let T := { U : Submodule F E // Module.finrank F U = r }
  let : Fintype T := Fintype.ofFinite T
  let : Fintype S := Fintype.ofFinite S
  let proj : S → T := fun v =>
    ⟨Submodule.span F (Set.range v.1), (finrank_span_eq_card v.2).trans (Fintype.card_fin r)⟩
  let splitEquiv : S ≃ Σ U : T, { v : S // proj v = U } := (Equiv.sigmaFiberEquiv proj).symm
  have hfib : ∀ U : T, { v : S // proj v = U } ≃ Matrix.GeneralLinearGroup (Fin r) F := fun U =>
    { toFun := fun v => subEquivGL U ⟨v.1.1, v.1.2, congrArg Subtype.val v.2⟩
      invFun := fun g =>
        let w := (subEquivGL U).symm g
        ⟨⟨w.1, w.2.1⟩, Subtype.ext w.2.2⟩
      left_inv := fun v => by
        ext i
        exact congrArg (fun x => x.1 i)
          ((subEquivGL U).left_inv ⟨v.1.1, v.1.2, congrArg Subtype.val v.2⟩)
      right_inv := fun g => (subEquivGL U).right_inv g }
  have hS : Nat.card S = Nat.card T * Nat.card (Matrix.GeneralLinearGroup (Fin r) F) := by
    rw [Nat.card_congr splitEquiv, Nat.card_sigma]
    have hconst : ∀ U : T, Nat.card { v : S // proj v = U } = Nat.card (Matrix.GeneralLinearGroup (Fin r) F) :=
      fun U => Nat.card_congr (hfib U)
    simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card, mul_comm]
  have hlin : Nat.card S = ∏ i : Fin r, (Fintype.card F ^ Module.finrank F E - Fintype.card F ^ i.val) :=
    card_linearIndependent hr
  have hgl : Nat.card (Matrix.GeneralLinearGroup (Fin r) F) =
      ∏ i : Fin r, (Fintype.card F ^ r - Fintype.card F ^ (i : ℕ)) :=
    Matrix.card_GL_field r
  have hcast :
      (Nat.card S : ℂ) = (Nat.card T : ℂ) * (Nat.card (Matrix.GeneralLinearGroup (Fin r) F) : ℂ) := by
    exact_mod_cast hS
  have hlinC :
      (Nat.card S : ℂ) = ∏ s ∈ Finset.range r, ((Fintype.card F : ℂ) ^ Module.finrank F E - (Fintype.card F : ℂ) ^ s) := by
    rw [hlin, Nat.cast_prod,
      Fin.prod_univ_eq_prod_range (fun s : ℕ => ((Fintype.card F ^ Module.finrank F E - Fintype.card F ^ s : ℕ) : ℂ))]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hle : Fintype.card F ^ s ≤ Fintype.card F ^ Module.finrank F E :=
      Nat.pow_le_pow_right Fintype.card_pos (le_trans (Finset.mem_range.mp hs).le hr)
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  have hglC :
      (Nat.card (Matrix.GeneralLinearGroup (Fin r) F) : ℂ) =
        ∏ s ∈ Finset.range r, ((Fintype.card F : ℂ) ^ r - (Fintype.card F : ℂ) ^ s) := by
    rw [hgl, Nat.cast_prod,
      Fin.prod_univ_eq_prod_range (fun s : ℕ => ((Fintype.card F ^ r - Fintype.card F ^ s : ℕ) : ℂ))]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hle : Fintype.card F ^ s ≤ Fintype.card F ^ r :=
      Nat.pow_le_pow_right Fintype.card_pos (Finset.mem_range.mp hs).le
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  have hq : 1 < Fintype.card F := one_lt_card_field F
  have hgl0 : (Nat.card (Matrix.GeneralLinearGroup (Fin r) F) : ℂ) ≠ 0 := by
    rw [hglC]
    exact qBinom_denom_ne_zero hq r
  unfold qBinom
  rw [← hlinC, ← hglC, hcast, mul_div_cancel_right₀ _ hgl0]

private lemma card_submodules_above_eq {F E : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] (S : Submodule F E) {j : ℕ}
    (hSj : Module.finrank F S ≤ j) (hjE : j ≤ Module.finrank F E) :
    (Nat.card { U : Submodule F E // Module.finrank F U = j ∧ S ≤ U } : ℂ) =
      qBinom (Fintype.card F) (Module.finrank F E - Module.finrank F S) (j - Module.finrank F S) := by
  have hquot_fin : Module.finrank F (E ⧸ S) = Module.finrank F E - Module.finrank F S := by
    have h := Submodule.finrank_quotient_add_finrank S
    omega
  let e :
      { U : Submodule F E // Module.finrank F U = j ∧ S ≤ U } ≃
        { U' : Submodule F (E ⧸ S) // Module.finrank F U' = j - Module.finrank F S } :=
    { toFun := fun U => ⟨U.1.map S.mkQ, by
        have h1 : Module.finrank F (U.1.map S.mkQ) + Module.finrank F S = Module.finrank F U.1 := by
          let f : U.1 →ₗ[F] (E ⧸ S) := S.mkQ.domRestrict U.1
          have hker : LinearMap.ker f = S.comap U.1.subtype := by
            ext x
            simp [f, Submodule.Quotient.mk_eq_zero]
          have hker_eq : Module.finrank F (LinearMap.ker f) = Module.finrank F S := by
            rw [hker]
            exact finrank_comap_subtype U.2.2
          have hrange : LinearMap.range f = U.1.map S.mkQ := by
            ext y
            simp [f]
          have hrk := LinearMap.finrank_range_add_finrank_ker f
          rw [hrange, hker_eq] at hrk
          exact hrk
        omega⟩
      invFun := fun U' => ⟨U'.1.comap S.mkQ, by
        have hle : S ≤ U'.1.comap S.mkQ := fun x hx => by
          change S.mkQ x ∈ U'.1
          have hx0 : (Submodule.Quotient.mk x : E ⧸ S) = 0 := by
            rw [Submodule.Quotient.mk_eq_zero]
            exact hx
          rw [Submodule.mkQ_apply, hx0]
          exact U'.1.zero_mem
        refine ⟨?_, hle⟩
        have hmap : (U'.1.comap S.mkQ).map S.mkQ = U'.1 :=
          Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr S.mkQ_surjective]; exact le_top)
        let f : (U'.1.comap S.mkQ) →ₗ[F] (E ⧸ S) := S.mkQ.domRestrict _
        have hker : LinearMap.ker f = S.comap (U'.1.comap S.mkQ).subtype := by
          ext x
          simp [f, Submodule.Quotient.mk_eq_zero]
        have hker_eq : Module.finrank F (LinearMap.ker f) = Module.finrank F S := by
          rw [hker]
          exact finrank_comap_subtype hle
        have hrange : LinearMap.range f = U'.1 := by
          calc
            LinearMap.range f = (U'.1.comap S.mkQ).map S.mkQ := by ext y; simp [f]
            _ = U'.1 := hmap
        have hrk := LinearMap.finrank_range_add_finrank_ker f
        rw [hrange, hker_eq, U'.2] at hrk
        omega⟩
      left_inv := fun U => by
        ext x
        simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.mkQ_apply]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hdiff : x - y ∈ S := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero, hyx]
          simpa using U.1.add_mem hy (U.2.2 hdiff)
        · intro hx
          exact ⟨x, hx, rfl⟩
      right_inv := fun U' => by
        ext y
        rcases S.mkQ_surjective y with ⟨x, rfl⟩
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.mkQ_apply]
        exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩ }
  rw [Nat.card_congr e, card_submodules_eq (by omega), hquot_fin]

private lemma card_submodules_inter_eq {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (A : Submodule F W) {j r : ℕ}
    (hrj : r ≤ j) (hrA : r ≤ Module.finrank F A)
    (hjrW : j - r ≤ Module.finrank F W - Module.finrank F A) :
    (Nat.card { U : Submodule F W // Module.finrank F U = j ∧ Module.finrank F ↥(U ⊓ A) = r } : ℂ) =
      (Fintype.card F : ℂ) ^ ((j - r) * (Module.finrank F A - r)) *
        qBinom (Fintype.card F) (Module.finrank F A) r *
        qBinom (Fintype.card F) (Module.finrank F W - Module.finrank F A) (j - r) := by
  have : Finite W := by
    let b := Module.finBasis F W
    exact Finite.of_equiv _ b.equivFun.toEquiv.symm
  let X := { U : Submodule F W // Module.finrank F U = j ∧ Module.finrank F ↥(U ⊓ A) = r }
  let SubA := { S : Submodule F W // S ≤ A ∧ Module.finrank F S = r }
  let : Fintype SubA := Fintype.ofFinite SubA
  let : Fintype X := Fintype.ofFinite X
  let toSubA : X → SubA := fun U => ⟨U.1 ⊓ A, inf_le_right, U.2.2⟩
  have hsplit : X ≃ Σ S : SubA, { U : X // toSubA U = S } := (Equiv.sigmaFiberEquiv toSubA).symm
  have hSubA : SubA ≃ { S : Submodule F A // Module.finrank F S = r } :=
    { toFun := fun S => ⟨S.1.comap A.subtype, (finrank_comap_subtype S.2.1).trans S.2.2⟩
      invFun := fun S => ⟨S.1.map A.subtype, Submodule.map_subtype_le A S.1, by
        rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective A.subtype A.injective_subtype S.1).symm]
        exact S.2⟩
      left_inv := fun S => by
        ext x
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, S.2.1 hx⟩, hx, rfl⟩⟩
      right_inv := fun S => by
        ext x
        simp }
  have hSubA_card : (Nat.card SubA : ℂ) = qBinom (Fintype.card F) (Module.finrank F A) r := by
    rw [Nat.card_congr hSubA]
    exact card_submodules_eq hrA
  have hfib : ∀ S : SubA,
      (Nat.card { U : X // toSubA U = S } : ℂ) =
        (Fintype.card F : ℂ) ^ ((j - r) * (Module.finrank F A - r)) *
          qBinom (Fintype.card F) (Module.finrank F W - Module.finrank F A) (j - r) := by
    intro S
    let Q := W ⧸ S.1
    let A' := A.map S.1.mkQ
    have hQ_fin : Module.finrank F Q = Module.finrank F W - r := by
      have h := Submodule.finrank_quotient_add_finrank S.1
      change Module.finrank F Q + Module.finrank F S.1 = Module.finrank F W at h
      rw [S.2.2] at h
      omega
    have hA'_fin : Module.finrank F A' = Module.finrank F A - r := by
      let f : A →ₗ[F] Q := S.1.mkQ.domRestrict A
      have hker : LinearMap.ker f = S.1.comap A.subtype := by
        ext x
        change S.1.mkQ x.1 = 0 ↔ x.1 ∈ S.1
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hker_eq : Module.finrank F (LinearMap.ker f) = r := by
        rw [hker, finrank_comap_subtype S.2.1, S.2.2]
      have hrange : LinearMap.range f = A' := by
        ext y
        simp [f, A']
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange, hker_eq] at hrk
      rw [← hrk, Nat.add_sub_cancel]
    have hQA'_fin : Module.finrank F (Q ⧸ A') = Module.finrank F W - Module.finrank F A := by
      have h := Submodule.finrank_quotient_add_finrank A'
      change Module.finrank F (Q ⧸ A') + Module.finrank F A' = Module.finrank F Q at h
      omega
    have : Finite Q := Finite.of_equiv _ (Module.finBasis F Q).equivFun.toEquiv.symm
    let Y := { U' : Submodule F Q // Module.finrank F U' = j - r ∧ U' ⊓ A' = ⊥ }
    let : Fintype Y := Fintype.ofFinite Y
    have heXY : { U : X // toSubA U = S } ≃ Y :=
      { toFun := fun U =>
          have hUA : U.1.1 ⊓ A = S.1 := congrArg Subtype.val U.2
          have hSU : S.1 ≤ U.1.1 := hUA ▸ inf_le_left
          ⟨U.1.1.map S.1.mkQ, by
            refine ⟨?_, ?_⟩
            · let f : U.1.1 →ₗ[F] Q := S.1.mkQ.domRestrict U.1.1
              have hker : LinearMap.ker f = S.1.comap U.1.1.subtype := by
                ext x
                change S.1.mkQ x.1 = 0 ↔ x.1 ∈ S.1
                rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              have hker_eq : Module.finrank F (LinearMap.ker f) = r := by
                rw [hker, finrank_comap_subtype hSU, S.2.2]
              have hrange : LinearMap.range f = U.1.1.map S.1.mkQ := by
                ext y
                simp [f]
              have hrk := LinearMap.finrank_range_add_finrank_ker f
              rw [hrange, hker_eq, U.1.2.1] at hrk
              omega
            · rw [eq_bot_iff]
              rintro y ⟨⟨u, hu, rfl⟩, ⟨a, ha, ha_eq⟩⟩
              have hua : u - a ∈ S.1 := by
                rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
                change S.1.mkQ u - S.1.mkQ a = 0
                rw [ha_eq, sub_self]
              have hu_mem : a ∈ U.1.1 := by
                have := U.1.1.sub_mem hu (hSU hua)
                simpa using this
              have ha_mem : a ∈ S.1 := hUA ▸ ⟨hu_mem, ha⟩
              rw [Submodule.mem_bot, ← ha_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              exact ha_mem⟩
        invFun := fun U' =>
          let U := U'.1.comap S.1.mkQ
          have hSU : S.1 ≤ U := fun x hx => by
            change S.1.mkQ x ∈ U'.1
            have hx0 : (Submodule.Quotient.mk x : W ⧸ S.1) = 0 := by
              rw [Submodule.Quotient.mk_eq_zero]
              exact hx
            rw [Submodule.mkQ_apply, hx0]
            exact U'.1.zero_mem
          have hUA : U ⊓ A = S.1 := by
            apply le_antisymm _ (le_inf hSU S.2.1)
            intro x ⟨hxU, hxA⟩
            have hmk : S.1.mkQ x ∈ U'.1 ⊓ A' := ⟨hxU, ⟨x, hxA, rfl⟩⟩
            rw [U'.2.2, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
            exact hmk
          have hfinU : Module.finrank F U = j := by
            let f : U →ₗ[F] Q := S.1.mkQ.domRestrict U
            have hker : LinearMap.ker f = S.1.comap U.subtype := by
              ext x
              change S.1.mkQ x.1 = 0 ↔ x.1 ∈ S.1
              rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            have hker_eq : Module.finrank F (LinearMap.ker f) = r := by
              rw [hker, finrank_comap_subtype hSU, S.2.2]
            have hrange : LinearMap.range f = U'.1 := by
              calc
                LinearMap.range f = U.map S.1.mkQ := by ext y; simp [f]
                _ = U'.1 := Submodule.map_comap_eq_self
                    (by rw [LinearMap.range_eq_top.mpr S.1.mkQ_surjective]; exact le_top)
            have hrk := LinearMap.finrank_range_add_finrank_ker f
            rw [hrange, hker_eq, U'.2.1] at hrk
            omega
          ⟨⟨U, hfinU, by rw [hUA, S.2.2]⟩, Subtype.ext hUA⟩
        left_inv := fun U => by
          have hUA : U.1.1 ⊓ A = S.1 := congrArg Subtype.val U.2
          have hSU : S.1 ≤ U.1.1 := hUA ▸ inf_le_left
          ext x
          simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.mkQ_apply]
          constructor
          · rintro ⟨y, hy, hyx⟩
            have hdiff : x - y ∈ S.1 := by
              rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero, hyx]
            simpa using U.1.1.add_mem hy (hSU hdiff)
          · intro hx
            exact ⟨x, hx, rfl⟩
        right_inv := fun U' => by
          ext y
          rcases S.1.mkQ_surjective y with ⟨x, rfl⟩
          simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.mkQ_apply]
          exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩ }
    have : Finite (Q ⧸ A') :=
      Finite.of_equiv _ (Module.finBasis F (Q ⧸ A')).equivFun.toEquiv.symm
    let Z := { V' : Submodule F (Q ⧸ A') // Module.finrank F V' = j - r }
    let : Fintype Z := Fintype.ofFinite Z
    let projZ : Y → Z := fun U' => ⟨U'.1.map A'.mkQ, by
      let f : U'.1 →ₗ[F] (Q ⧸ A') := A'.mkQ.domRestrict U'.1
      have hker : LinearMap.ker f = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hxA : (x : Q) ∈ A' := by
          change A'.mkQ x.1 = 0 at hx
          rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
        have hbot : (x : Q) ∈ U'.1 ⊓ A' := ⟨x.2, hxA⟩
        rw [U'.2.2, Submodule.mem_bot] at hbot
        exact Subtype.ext hbot
      have hrange : LinearMap.range f = U'.1.map A'.mkQ := by
        ext y
        simp [f]
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange, hker, finrank_bot, add_zero] at hrk
      rw [hrk, U'.2.1]⟩
    have hsplitY : Y ≃ Σ V' : Z, { U' : Y // projZ U' = V' } := (Equiv.sigmaFiberEquiv projZ).symm
    have hfibZ : ∀ V' : Z,
        Nat.card { U' : Y // projZ U' = V' } = Fintype.card F ^ ((j - r) * (Module.finrank F A - r)) := by
      intro V'
      let bV : Module.Basis (Fin (j - r)) F V'.1 := Module.finBasisOfFinrankEq F V'.1 V'.2
      let σ : V'.1 →ₗ[F] Q := bV.constr F fun i => Classical.choose (A'.mkQ_surjective (bV i).1)
      have hσ : ∀ v : V'.1, A'.mkQ (σ v) = v.1 := by
        have hsec : A'.mkQ.comp σ = V'.1.subtype := by
          apply bV.ext
          intro i
          simp only [LinearMap.comp_apply, σ, Module.Basis.constr_basis, Submodule.coe_subtype]
          exact Classical.choose_spec (A'.mkQ_surjective (bV i).1)
        exact fun v => congrArg (fun f => f v) hsec
      let resMap (U' : { U' : Y // projZ U' = V' }) : U'.1.1 →ₗ[F] V'.1 :=
        { toFun := fun x => ⟨A'.mkQ x.1, (congrArg Subtype.val U'.2) ▸ ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun x y => by ext; simp
          map_smul' := fun c x => by ext; simp }
      have hres_bij : ∀ U' : { U' : Y // projZ U' = V' }, Function.Bijective (resMap U') := by
        intro U'
        have hmap : U'.1.1.map A'.mkQ = V'.1 := congrArg Subtype.val U'.2
        constructor
        · intro x y hxy
          have hdiff : (x.1 - y.1) ∈ A' := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
            exact congrArg Subtype.val hxy
          have hbot : x.1 - y.1 ∈ U'.1.1 ⊓ A' := ⟨U'.1.1.sub_mem x.2 y.2, hdiff⟩
          rw [U'.1.2.2, Submodule.mem_bot, sub_eq_zero] at hbot
          exact Subtype.ext hbot
        · intro v
          have hv : v.1 ∈ U'.1.1.map A'.mkQ := hmap.symm ▸ v.2
          rcases Submodule.mem_map.mp hv with ⟨q, hq, hqv⟩
          exact ⟨⟨q, hq⟩, Subtype.ext hqv⟩
      let mkU' (φ : V'.1 →ₗ[F] A') : { U' : Y // projZ U' = V' } :=
        let liftMap : V'.1 →ₗ[F] Q :=
          { toFun := fun v => σ v + (φ v).1
            map_add' := fun x y => by simp; abel
            map_smul' := fun c x => by simp [smul_add] }
        have hlift_sec : ∀ v : V'.1, A'.mkQ (liftMap v) = v.1 := fun v => by
          change A'.mkQ (σ v + (φ v).1) = v.1
          have hphi0 : (Submodule.Quotient.mk (φ v).1 : Q ⧸ A') = 0 := by
            rw [Submodule.Quotient.mk_eq_zero]
            exact (φ v).2
          rw [map_add, hσ v, Submodule.mkQ_apply, hphi0, add_zero]
        have hlift_inj : Function.Injective liftMap := by
          intro x y hxy
          have hxy' := congrArg A'.mkQ hxy
          rw [hlift_sec x, hlift_sec y] at hxy'
          exact Subtype.ext hxy'
        let U' := LinearMap.range liftMap
        have hfinU' : Module.finrank F U' = j - r := by
          rw [LinearMap.finrank_range_of_inj hlift_inj]
          exact V'.2
        have hdisj : U' ⊓ A' = ⊥ := by
          rw [eq_bot_iff]
          rintro q ⟨⟨v, rfl⟩, hqA⟩
          have hv0 : v.1 = 0 := by
            rw [← hlift_sec v, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact hqA
          have hv : v = 0 := Subtype.ext hv0
          simp [hv]
        have hmap : U'.map A'.mkQ = V'.1 := by
          ext y
          constructor
          · rintro ⟨q, ⟨v, rfl⟩, rfl⟩
            rw [hlift_sec v]
            exact v.2
          · intro hy
            exact ⟨liftMap ⟨y, hy⟩, LinearMap.mem_range_self _ _, hlift_sec ⟨y, hy⟩⟩
        ⟨⟨U', hfinU', hdisj⟩, Subtype.ext hmap⟩
      let eLin : { U' : Y // projZ U' = V' } ≃ (V'.1 →ₗ[F] A') :=
        { toFun := fun U' =>
            let e : V'.1 ≃ₗ[F] U'.1.1 := (LinearEquiv.ofBijective (resMap U') (hres_bij U')).symm
            { toFun := fun v => ⟨(e v).1 - σ v, by
                rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
                  ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, hσ v]
                have hev : resMap U' (e v) = v :=
                  (LinearEquiv.ofBijective (resMap U') (hres_bij U')).apply_symm_apply v
                have hev' : A'.mkQ (e v).1 = v.1 := congrArg Subtype.val hev
                rw [hev', sub_self]⟩
              map_add' := fun x y => by ext; simp [map_add, sub_add_sub_comm]
              map_smul' := fun c x => by ext; simp [map_smul, smul_sub] }
          invFun := mkU'
          left_inv := fun U' => by
            ext q
            simp only [mkU', LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
            constructor
            · rintro ⟨v, hv⟩
              rw [← hv, add_sub_cancel]
              exact ((LinearEquiv.ofBijective (resMap U') (hres_bij U')).symm v).2
            · intro hq
              have hv : A'.mkQ q ∈ V'.1 := by
                rw [← congrArg Subtype.val U'.2]
                exact ⟨q, hq, rfl⟩
              refine ⟨⟨A'.mkQ q, hv⟩, ?_⟩
              have hev :
                  (LinearEquiv.ofBijective (resMap U') (hres_bij U')).symm ⟨A'.mkQ q, hv⟩ =
                    ⟨q, hq⟩ := by
                apply (hres_bij U').1
                ext
                exact congrArg Subtype.val
                  ((LinearEquiv.ofBijective (resMap U') (hres_bij U')).apply_symm_apply ⟨A'.mkQ q, hv⟩)
              rw [congrArg Subtype.val hev, add_sub_cancel]
          right_inv := fun φ => by
            ext v
            let U' := mkU' φ
            have hmem : σ v + (φ v).1 ∈ U'.1.1 := ⟨v, rfl⟩
            have hev :
                (LinearEquiv.ofBijective (resMap U') (hres_bij U')).symm v = ⟨σ v + (φ v).1, hmem⟩ := by
              apply (hres_bij U').1
              ext
              have h1 := congrArg Subtype.val
                ((LinearEquiv.ofBijective (resMap U') (hres_bij U')).apply_symm_apply v)
              change (resMap U' ((LinearEquiv.ofBijective (resMap U') (hres_bij U')).symm v)).1 = v.1 at h1
              rw [h1]
              change v.1 = A'.mkQ (σ v + (φ v).1)
              have hphi0 : (Submodule.Quotient.mk (φ v).1 : Q ⧸ A') = 0 := by
                rw [Submodule.Quotient.mk_eq_zero]
                exact (φ v).2
              rw [map_add, hσ v, Submodule.mkQ_apply, hphi0, add_zero]
            change ((LinearEquiv.ofBijective (resMap U') (hres_bij U')).symm v).1 - σ v = (φ v).1
            rw [hev, add_sub_cancel_left] }
      rw [Nat.card_congr eLin]
      let bA' : Module.Basis (Fin (Module.finrank F A - r)) F A' :=
        Module.finBasisOfFinrankEq F A' hA'_fin
      let eMat : (V'.1 →ₗ[F] A') ≃ (Fin (Module.finrank F A - r) × Fin (j - r) → F) :=
        (LinearMap.toMatrix bV bA').toEquiv.trans
          (Equiv.curry (Fin (Module.finrank F A - r)) (Fin (j - r)) F).symm
      rw [Nat.card_congr eMat, Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm,
        Nat.card_eq_fintype_card]
    rw [Nat.card_congr heXY, Nat.card_congr hsplitY, Nat.card_sigma]
    simp only [hfibZ, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    push_cast
    rw [card_submodules_eq (by omega), hQA'_fin]
    simp only [Nat.card_eq_fintype_card]
    ring
  rw [Nat.card_congr hsplit, Nat.card_sigma]
  have hfibC :
      (∑ S : SubA, Nat.card { U : X // toSubA U = S } : ℂ) =
        ∑ S : SubA, (Fintype.card F : ℂ) ^ ((j - r) * (Module.finrank F A - r)) *
          qBinom (Fintype.card F) (Module.finrank F W - Module.finrank F A) (j - r) :=
    Finset.sum_congr rfl fun S _ => hfib S
  rw [Nat.cast_sum, hfibC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, hSubA_card]
  ring

end SubspaceCounting

section TransitivityAndInvariants

open Classical

private lemma grAct_one' {F : Type*} [Field F] {n k : ℕ} (W : Gr F n k) :
    grAct (1 : Matrix.GeneralLinearGroup (Fin n) F) W = W := by
  ext x
  simp [grAct]

private lemma grAct_mul' {F : Type*} [Field F] {n k : ℕ}
    (a b : Matrix.GeneralLinearGroup (Fin n) F) (W : Gr F n k) :
    grAct (a * b) W = grAct a (grAct b W) := by
  ext x
  simp only [grAct, Matrix.GeneralLinearGroup.coe_mul, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Matrix.mulVecLin (↑b : Matrix (Fin n) (Fin n) F) y, ⟨y, hy, rfl⟩, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp [Matrix.mulVec_mulVec]

private lemma prodEquiv_symm_inl {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (A B : Submodule F E) (hAB : IsCompl A B) (a : A) :
    (Submodule.prodEquivOfIsCompl A B hAB).symm a.1 = (a, 0) := by
  apply (Submodule.prodEquivOfIsCompl A B hAB).injective
  rw [LinearEquiv.apply_symm_apply]
  change a.1 = a.1 + (0 : B).1
  simp

private lemma prodEquiv_symm_inr {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (A B : Submodule F E) (hAB : IsCompl A B) (b : B) :
    (Submodule.prodEquivOfIsCompl A B hAB).symm b.1 = (0, b) := by
  apply (Submodule.prodEquivOfIsCompl A B hAB).injective
  rw [LinearEquiv.apply_symm_apply]
  change b.1 = (0 : A).1 + b.1
  simp

private lemma prodEquiv_inl {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (A B : Submodule F E) (hAB : IsCompl A B) (a : A) :
    (Submodule.prodEquivOfIsCompl A B hAB) (a, 0) = a.1 := by
  change a.1 + (0 : B).1 = a.1
  simp

private noncomputable def prodEquivSub {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {A B V : Submodule F E} (hsup : A ⊔ B = V) (hinf : A ⊓ B = ⊥) :
    ↥V ≃ₗ[F] (↥A × ↥B) :=
  let A' := A.comap V.subtype
  let B' := B.comap V.subtype
  have hleA : A ≤ V := hsup ▸ le_sup_left
  have hleB : B ≤ V := hsup ▸ le_sup_right
  have hdisj : A' ⊓ B' = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxA, hxB⟩
    have hx : x.1 ∈ A ⊓ B := ⟨hxA, hxB⟩
    rw [hinf, Submodule.mem_bot] at hx
    exact Subtype.ext hx
  have hcod : A' ⊔ B' = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ A ⊔ B := hsup.symm ▸ x.2
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
    exact Submodule.mem_sup.mpr ⟨⟨a, hleA ha⟩, ha, ⟨b, hleB hb⟩, hb, Subtype.ext hab⟩
  have hc : IsCompl A' B' := ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr hcod⟩
  (Submodule.prodEquivOfIsCompl A' B' hc).symm.trans
    (LinearEquiv.prodCongr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hleA x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hleB x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

private lemma prodEquivSub_symm_apply {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {A B V : Submodule F E} (hsup : A ⊔ B = V) (hinf : A ⊓ B = ⊥) (a : A) (b : B) :
    ((prodEquivSub hsup hinf).symm (a, b)).1 = a.1 + b.1 := by
  simp only [prodEquivSub, LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply]
  rfl

private lemma prodEquivSub_apply_left {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {A B V : Submodule F E} (hsup : A ⊔ B = V) (hinf : A ⊓ B = ⊥) (a : A)
    (ha : a.1 ∈ V) :
    prodEquivSub hsup hinf ⟨a.1, ha⟩ = (a, 0) := by
  apply (prodEquivSub hsup hinf).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext
  rw [prodEquivSub_symm_apply]
  simp

private lemma prodEquivSub_apply_right {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {A B V : Submodule F E} (hsup : A ⊔ B = V) (hinf : A ⊓ B = ⊥) (b : B)
    (hb : b.1 ∈ V) :
    prodEquivSub hsup hinf ⟨b.1, hb⟩ = (0, b) := by
  apply (prodEquivSub hsup hinf).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext
  rw [prodEquivSub_symm_apply]
  simp

private lemma grAct_transitive {F : Type*} [Field F] {n k : ℕ}
    (W₁ W₂ : Gr F n k) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) F, grAct g W₁ = W₂ := by
  let eW : W₁.1 ≃ₗ[F] W₂.1 := LinearEquiv.ofFinrankEq W₁.1 W₂.1 (by rw [W₁.2, W₂.2])
  rcases Submodule.exists_isCompl W₁.1 with ⟨C₁, hC₁⟩
  rcases Submodule.exists_isCompl W₂.1 with ⟨C₂, hC₂⟩
  have hC_fin : Module.finrank F C₁ = Module.finrank F C₂ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hC₂
    rw [W₁.2] at h1
    rw [W₂.2] at h2
    omega
  let eC : C₁ ≃ₗ[F] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ hC_fin
  let e1 : (Fin n → F) ≃ₗ[F] (W₁.1 × C₁) := (Submodule.prodEquivOfIsCompl W₁.1 C₁ hC₁).symm
  let e2 : (Fin n → F) ≃ₗ[F] (W₂.1 × C₂) := (Submodule.prodEquivOfIsCompl W₂.1 C₂ hC₂).symm
  let eWC : (W₁.1 × C₁) ≃ₗ[F] (W₂.1 × C₂) := LinearEquiv.prodCongr eW eC
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := e1.trans (eWC.trans e2.symm)
  let g : Matrix.GeneralLinearGroup (Fin n) F :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  refine ⟨g, ?_⟩
  ext x
  have hg_apply : ∀ y : Fin n → F, Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F) y = e y := by
    intro y
    have h := congrArg (fun f : LinearMap.GeneralLinearGroup F (Fin n → F) =>
        (f : (Fin n → F) →ₗ[F] (Fin n → F)) y)
      (Matrix.GeneralLinearGroup.toLin.apply_symm_apply (LinearMap.GeneralLinearGroup.ofLinearEquiv e))
    rw [Matrix.GeneralLinearGroup.coe_toLin, LinearMap.GeneralLinearGroup.coe_ofLinearEquiv] at h
    exact h
  simp only [grAct, Submodule.mem_map, hg_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy_prod : e1 y = (⟨y, hy⟩, 0) := prodEquiv_symm_inl W₁.1 C₁ hC₁ ⟨y, hy⟩
    have h2 : e y = (eW ⟨y, hy⟩).1 := by
      simp only [e, LinearEquiv.trans_apply, hy_prod, eWC, LinearEquiv.prodCongr_apply,
        map_zero, e2, LinearEquiv.symm_symm]
      exact prodEquiv_inl W₂.1 C₂ hC₂ (eW ⟨y, hy⟩)
    rw [h2]
    exact (eW ⟨y, hy⟩).2
  · intro hx
    let y : W₁.1 := eW.symm ⟨x, hx⟩
    refine ⟨y.1, y.2, ?_⟩
    have hy_prod : e1 y.1 = (y, 0) := prodEquiv_symm_inl W₁.1 C₁ hC₁ y
    simp only [e, LinearEquiv.trans_apply, hy_prod, eWC, LinearEquiv.prodCongr_apply,
      map_zero, e2, LinearEquiv.symm_symm, y, LinearEquiv.apply_symm_apply]
    exact prodEquiv_inl W₂.1 C₂ hC₂ ⟨x, hx⟩

private lemma stabilizer_orbit_of_finrank_inf_eq {F : Type*} [Field F] {n k : ℕ}
    (W₀ W₁ W₂ : Gr F n k)
    (hinf : Module.finrank F ↥(W₁.1 ⊓ W₀.1) = Module.finrank F ↥(W₂.1 ⊓ W₀.1)) :
    ∃ g ∈ stabilizerSubgroup W₀, grAct g W₁ = W₂ := by
  let I₁ := W₁.1 ⊓ W₀.1
  let I₂ := W₂.1 ⊓ W₀.1
  let r := Module.finrank F I₁
  have hr₂ : Module.finrank F I₂ = r := hinf.symm
  rcases Submodule.exists_isCompl (I₁.comap W₀.1.subtype) with ⟨C₀₁', hC₀₁'⟩
  rcases Submodule.exists_isCompl (I₂.comap W₀.1.subtype) with ⟨C₀₂', hC₀₂'⟩
  rcases Submodule.exists_isCompl (I₁.comap W₁.1.subtype) with ⟨C₁', hC₁'⟩
  rcases Submodule.exists_isCompl (I₂.comap W₂.1.subtype) with ⟨C₂', hC₂'⟩
  let C₀₁ := C₀₁'.map W₀.1.subtype
  let C₀₂ := C₀₂'.map W₀.1.subtype
  let C₁ := C₁'.map W₁.1.subtype
  let C₂ := C₂'.map W₂.1.subtype
  have hC₀₁_fin : Module.finrank F C₀₁ = k - r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC₀₁'
    have hI : Module.finrank F ↥(I₁.comap W₀.1.subtype) = r := finrank_comap_subtype inf_le_right
    have hC : Module.finrank F C₀₁ = Module.finrank F C₀₁' :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W₀.1.subtype W₀.1.injective_subtype C₀₁').symm
    rw [hI, W₀.2] at h1
    omega
  have hC₀₂_fin : Module.finrank F C₀₂ = k - r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC₀₂'
    have hI : Module.finrank F ↥(I₂.comap W₀.1.subtype) = r :=
      (finrank_comap_subtype inf_le_right).trans hr₂
    have hC : Module.finrank F C₀₂ = Module.finrank F C₀₂' :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W₀.1.subtype W₀.1.injective_subtype C₀₂').symm
    rw [hI, W₀.2] at h1
    omega
  have hC₁_fin : Module.finrank F C₁ = k - r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC₁'
    have hI : Module.finrank F ↥(I₁.comap W₁.1.subtype) = r := finrank_comap_subtype inf_le_left
    have hC : Module.finrank F C₁ = Module.finrank F C₁' :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W₁.1.subtype W₁.1.injective_subtype C₁').symm
    rw [hI, W₁.2] at h1
    omega
  have hC₂_fin : Module.finrank F C₂ = k - r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC₂'
    have hI : Module.finrank F ↥(I₂.comap W₂.1.subtype) = r :=
      (finrank_comap_subtype inf_le_left).trans hr₂
    have hC : Module.finrank F C₂ = Module.finrank F C₂' :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W₂.1.subtype W₂.1.injective_subtype C₂').symm
    rw [hI, W₂.2] at h1
    omega
  have hsup1_eq : I₁ ⊔ C₀₁ = W₀.1 := by
    ext x
    constructor
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rcases Submodule.mem_map.mp hb with ⟨b', _, rfl⟩
      exact W₀.1.add_mem ha.2 b'.2
    · intro hx
      have htop : (⟨x, hx⟩ : W₀.1) ∈ (I₁.comap W₀.1.subtype) ⊔ C₀₁' := by
        rw [hC₀₁'.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, hab⟩
      refine Submodule.mem_sup.mpr ⟨a.1, ha, b.1, ⟨b, hb, rfl⟩, congrArg Subtype.val hab⟩
  have hsup2_eq : I₂ ⊔ C₀₂ = W₀.1 := by
    ext x
    constructor
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rcases Submodule.mem_map.mp hb with ⟨b', _, rfl⟩
      exact W₀.1.add_mem ha.2 b'.2
    · intro hx
      have htop : (⟨x, hx⟩ : W₀.1) ∈ (I₂.comap W₀.1.subtype) ⊔ C₀₂' := by
        rw [hC₀₂'.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, hab⟩
      refine Submodule.mem_sup.mpr ⟨a.1, ha, b.1, ⟨b, hb, rfl⟩, congrArg Subtype.val hab⟩
  have hsupW1_eq : I₁ ⊔ C₁ = W₁.1 := by
    ext x
    constructor
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rcases Submodule.mem_map.mp hb with ⟨b', _, rfl⟩
      exact W₁.1.add_mem ha.1 b'.2
    · intro hx
      have htop : (⟨x, hx⟩ : W₁.1) ∈ (I₁.comap W₁.1.subtype) ⊔ C₁' := by
        rw [hC₁'.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, hab⟩
      refine Submodule.mem_sup.mpr ⟨a.1, ha, b.1, ⟨b, hb, rfl⟩, congrArg Subtype.val hab⟩
  have hsupW2_eq : I₂ ⊔ C₂ = W₂.1 := by
    ext x
    constructor
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rcases Submodule.mem_map.mp hb with ⟨b', _, rfl⟩
      exact W₂.1.add_mem ha.1 b'.2
    · intro hx
      have htop : (⟨x, hx⟩ : W₂.1) ∈ (I₂.comap W₂.1.subtype) ⊔ C₂' := by
        rw [hC₂'.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, hab⟩
      refine Submodule.mem_sup.mpr ⟨a.1, ha, b.1, ⟨b, hb, rfl⟩, congrArg Subtype.val hab⟩
  rcases Submodule.exists_isCompl (W₀.1 ⊔ W₁.1) with ⟨D₁, hD₁⟩
  rcases Submodule.exists_isCompl (W₀.1 ⊔ W₂.1) with ⟨D₂, hD₂⟩
  have hD_fin : Module.finrank F D₁ = Module.finrank F D₂ := by
    have hs1 := Submodule.finrank_sup_add_finrank_inf_eq W₀.1 W₁.1
    have hs2 := Submodule.finrank_sup_add_finrank_inf_eq W₀.1 W₂.1
    rw [inf_comm W₀.1 W₁.1] at hs1
    rw [inf_comm W₀.1 W₂.1] at hs2
    rw [hinf] at hs1
    rw [W₁.2] at hs1
    rw [W₂.2] at hs2
    rw [W₀.2] at hs1 hs2
    have h1 := Submodule.finrank_add_eq_of_isCompl hD₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hD₂
    omega
  have hIC₀₁_disj : I₁ ⊓ C₀₁ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxI, ⟨c, hc, rfl⟩⟩
    have hmem : c ∈ (I₁.comap W₀.1.subtype) ⊓ C₀₁' := ⟨hxI, hc⟩
    rw [hC₀₁'.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]
  have hIC₀₂_disj : I₂ ⊓ C₀₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxI, ⟨c, hc, rfl⟩⟩
    have hmem : c ∈ (I₂.comap W₀.1.subtype) ⊓ C₀₂' := ⟨hxI, hc⟩
    rw [hC₀₂'.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]
  have hW₀C₁_disj : W₀.1 ⊓ C₁ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx₀, hxC₁⟩
    rcases Submodule.mem_map.mp hxC₁ with ⟨c, hc, rfl⟩
    have hxI : c.1 ∈ I₁ := ⟨c.2, hx₀⟩
    have hmem : c ∈ (I₁.comap W₁.1.subtype) ⊓ C₁' := ⟨hxI, hc⟩
    rw [hC₁'.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]
  have hW₀C₂_disj : W₀.1 ⊓ C₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx₀, hxC₂⟩
    rcases Submodule.mem_map.mp hxC₂ with ⟨c, hc, rfl⟩
    have hxI : c.1 ∈ I₂ := ⟨c.2, hx₀⟩
    have hmem : c ∈ (I₂.comap W₂.1.subtype) ⊓ C₂' := ⟨hxI, hc⟩
    rw [hC₂'.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]
  have hW₀C₁_sup : W₀.1 ⊔ C₁ = W₀.1 ⊔ W₁.1 := by
    have hWI : W₀.1 ⊔ I₁ = W₀.1 := sup_eq_left.mpr inf_le_right
    rw [← hsupW1_eq, ← sup_assoc, hWI]
  have hW₀C₂_sup : W₀.1 ⊔ C₂ = W₀.1 ⊔ W₂.1 := by
    have hWI : W₀.1 ⊔ I₂ = W₀.1 := sup_eq_left.mpr inf_le_right
    rw [← hsupW2_eq, ← sup_assoc, hWI]
  let e_I : I₁ ≃ₗ[F] I₂ := LinearEquiv.ofFinrankEq I₁ I₂ hinf
  let e_C0 : C₀₁ ≃ₗ[F] C₀₂ := LinearEquiv.ofFinrankEq C₀₁ C₀₂ (by rw [hC₀₁_fin, hC₀₂_fin])
  let e_C1 : C₁ ≃ₗ[F] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ (by rw [hC₁_fin, hC₂_fin])
  let e_D : D₁ ≃ₗ[F] D₂ := LinearEquiv.ofFinrankEq D₁ D₂ hD_fin
  let eqW0_1 : W₀.1 ≃ₗ[F] (I₁ × C₀₁) := prodEquivSub hsup1_eq hIC₀₁_disj
  let eqW0_2 : W₀.1 ≃ₗ[F] (I₂ × C₀₂) := prodEquivSub hsup2_eq hIC₀₂_disj
  let eq01_1 : (W₀.1 ⊔ W₁.1 : Submodule F (Fin n → F)) ≃ₗ[F] ((I₁ × C₀₁) × C₁) :=
    (prodEquivSub hW₀C₁_sup hW₀C₁_disj).trans (LinearEquiv.prodCongr eqW0_1 (LinearEquiv.refl F C₁))
  let eq01_2 : (W₀.1 ⊔ W₂.1 : Submodule F (Fin n → F)) ≃ₗ[F] ((I₂ × C₀₂) × C₂) :=
    (prodEquivSub hW₀C₂_sup hW₀C₂_disj).trans (LinearEquiv.prodCongr eqW0_2 (LinearEquiv.refl F C₂))
  let eqAll_1 : (Fin n → F) ≃ₗ[F] (((I₁ × C₀₁) × C₁) × D₁) :=
    ((Submodule.prodEquivOfIsCompl (W₀.1 ⊔ W₁.1) D₁ hD₁).symm).trans
      (LinearEquiv.prodCongr eq01_1 (LinearEquiv.refl F D₁))
  let eqAll_2 : (Fin n → F) ≃ₗ[F] (((I₂ × C₀₂) × C₂) × D₂) :=
    ((Submodule.prodEquivOfIsCompl (W₀.1 ⊔ W₂.1) D₂ hD₂).symm).trans
      (LinearEquiv.prodCongr eq01_2 (LinearEquiv.refl F D₂))
  let eMid : (((I₁ × C₀₁) × C₁) × D₁) ≃ₗ[F] (((I₂ × C₀₂) × C₂) × D₂) :=
    LinearEquiv.prodCongr (LinearEquiv.prodCongr (LinearEquiv.prodCongr e_I e_C0) e_C1) e_D
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := eqAll_1.trans (eMid.trans eqAll_2.symm)
  let g : Matrix.GeneralLinearGroup (Fin n) F :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hg_apply : ∀ y : Fin n → F, Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F) y = e y := by
    intro y
    have h := congrArg (fun f : LinearMap.GeneralLinearGroup F (Fin n → F) =>
        (f : (Fin n → F) →ₗ[F] (Fin n → F)) y)
      (Matrix.GeneralLinearGroup.toLin.apply_symm_apply (LinearMap.GeneralLinearGroup.ofLinearEquiv e))
    rw [Matrix.GeneralLinearGroup.coe_toLin, LinearMap.GeneralLinearGroup.coe_ofLinearEquiv] at h
    exact h
  have heqAll1_W01 : ∀ x : (W₀.1 ⊔ W₁.1 : Submodule F (Fin n → F)),
      eqAll_1 x.1 = (eq01_1 x, 0) := by
    intro x
    have h1 := prodEquiv_symm_inl (W₀.1 ⊔ W₁.1) D₁ hD₁ x
    simp only [eqAll_1, LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply]
  have heqAll2_W02 : ∀ x : (W₀.1 ⊔ W₂.1 : Submodule F (Fin n → F)),
      eqAll_2.symm (eq01_2 x, 0) = x.1 := by
    intro x
    simp only [eqAll_2, LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.refl_symm, LinearEquiv.prodCongr_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply]
    exact prodEquiv_inl (W₀.1 ⊔ W₂.1) D₂ hD₂ x
  have he_I : ∀ x : I₁, e x.1 = (e_I x).1 := by
    intro x
    have hW0_eq : eqW0_1 ⟨x.1, x.2.2⟩ = (x, 0) :=
      prodEquivSub_apply_left hsup1_eq hIC₀₁_disj x x.2.2
    have hx01 : eq01_1 ⟨x.1, Submodule.mem_sup_left x.2.2⟩ = ((x, 0), 0) := by
      simp only [eq01_1, LinearEquiv.trans_apply,
        prodEquivSub_apply_left hW₀C₁_sup hW₀C₁_disj ⟨x.1, x.2.2⟩ (Submodule.mem_sup_left x.2.2),
        LinearEquiv.prodCongr_apply, hW0_eq, LinearEquiv.refl_apply]
    have h2 : eqAll_1 x.1 = (((x, 0), 0), 0) := by
      simpa [hx01] using heqAll1_W01 ⟨x.1, Submodule.mem_sup_left x.2.2⟩
    have hW0_2_symm : ((eqW0_2.symm (e_I x, 0) : W₀.1) : Fin n → F) = (e_I x).1 := by
      have h := prodEquivSub_symm_apply hsup2_eq hIC₀₂_disj (e_I x) 0
      simpa [eqW0_2] using h
    have he2_01 : ((eq01_2.symm ((e_I x, 0), 0) : ↥(W₀.1 ⊔ W₂.1)) : Fin n → F) = (e_I x).1 := by
      simp only [eq01_2, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_symm, LinearEquiv.refl_symm, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply]
      rw [prodEquivSub_symm_apply, hW0_2_symm]
      simp
    simp only [e, LinearEquiv.trans_apply, h2, eMid, LinearEquiv.prodCongr_apply, map_zero]
    have h3 := heqAll2_W02 (eq01_2.symm ((e_I x, 0), 0))
    rw [eq01_2.apply_symm_apply] at h3
    exact h3.trans he2_01
  have he_C0 : ∀ x : C₀₁, e x.1 = (e_C0 x).1 := by
    intro x
    have hxW : x.1 ∈ W₀.1 := by
      rcases Submodule.mem_map.mp x.2 with ⟨c', _, hc'⟩
      exact hc' ▸ c'.2
    have hW0_eq : eqW0_1 ⟨x.1, hxW⟩ = (0, x) :=
      prodEquivSub_apply_right hsup1_eq hIC₀₁_disj x hxW
    have hx01 : eq01_1 ⟨x.1, Submodule.mem_sup_left hxW⟩ = ((0, x), 0) := by
      simp only [eq01_1, LinearEquiv.trans_apply,
        prodEquivSub_apply_left hW₀C₁_sup hW₀C₁_disj ⟨x.1, hxW⟩ (Submodule.mem_sup_left hxW),
        LinearEquiv.prodCongr_apply, hW0_eq, LinearEquiv.refl_apply]
    have h2 : eqAll_1 x.1 = (((0, x), 0), 0) := by
      simpa [hx01] using heqAll1_W01 ⟨x.1, Submodule.mem_sup_left hxW⟩
    have hW0_2_symm : ((eqW0_2.symm (0, e_C0 x) : W₀.1) : Fin n → F) = (e_C0 x).1 := by
      have h := prodEquivSub_symm_apply hsup2_eq hIC₀₂_disj 0 (e_C0 x)
      simpa [eqW0_2] using h
    have he2_01 : ((eq01_2.symm ((0, e_C0 x), 0) : ↥(W₀.1 ⊔ W₂.1)) : Fin n → F) = (e_C0 x).1 := by
      simp only [eq01_2, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_symm, LinearEquiv.refl_symm, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply]
      rw [prodEquivSub_symm_apply, hW0_2_symm]
      simp
    simp only [e, LinearEquiv.trans_apply, h2, eMid, LinearEquiv.prodCongr_apply, map_zero]
    have h3 := heqAll2_W02 (eq01_2.symm ((0, e_C0 x), 0))
    rw [eq01_2.apply_symm_apply] at h3
    exact h3.trans he2_01
  have he_C1 : ∀ x : C₁, e x.1 = (e_C1 x).1 := by
    intro x
    have hxW1 : x.1 ∈ W₁.1 := by
      rcases Submodule.mem_map.mp x.2 with ⟨c', _, hc'⟩
      exact hc' ▸ c'.2
    have hx01 : eq01_1 ⟨x.1, Submodule.mem_sup_right hxW1⟩ = ((0, 0), x) := by
      simp only [eq01_1, LinearEquiv.trans_apply,
        prodEquivSub_apply_right hW₀C₁_sup hW₀C₁_disj x (Submodule.mem_sup_right hxW1),
        LinearEquiv.prodCongr_apply, map_zero, LinearEquiv.refl_apply]
      rfl
    have h2 : eqAll_1 x.1 = (((0, 0), x), 0) := by
      simpa [hx01] using heqAll1_W01 ⟨x.1, Submodule.mem_sup_right hxW1⟩
    have he2_01 : ((eq01_2.symm ((0, 0), e_C1 x) : ↥(W₀.1 ⊔ W₂.1)) : Fin n → F) = (e_C1 x).1 := by
      simp only [eq01_2, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_symm, LinearEquiv.refl_symm, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply]
      rw [prodEquivSub_symm_apply]
      simp
    simp only [e, LinearEquiv.trans_apply, h2, eMid, LinearEquiv.prodCongr_apply, map_zero]
    have h3 := heqAll2_W02 (eq01_2.symm ((0, 0), e_C1 x))
    rw [eq01_2.apply_symm_apply] at h3
    exact h3.trans he2_01
  have hgW₀ : grAct g W₀ = W₀ := by
    ext x
    simp only [grAct, Submodule.mem_map, hg_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hsup1_eq] at hy
      rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
      rw [map_add, he_I ⟨a, ha⟩, he_C0 ⟨b, hb⟩]
      exact W₀.1.add_mem (e_I ⟨a, ha⟩).2.2
        (by
          rcases Submodule.mem_map.mp (e_C0 ⟨b, hb⟩).2 with ⟨c', _, hc'⟩
          exact hc' ▸ c'.2)
    · intro hx
      rw [← hsup2_eq] at hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      let a₁ := e_I.symm ⟨a, ha⟩
      let b₁ := e_C0.symm ⟨b, hb⟩
      refine ⟨a₁.1 + b₁.1, ?_, ?_⟩
      · rw [← hsup1_eq]
        exact Submodule.mem_sup.mpr ⟨a₁.1, a₁.2, b₁.1, b₁.2, rfl⟩
      · rw [map_add, he_I a₁, he_C0 b₁]
        simp [a₁, b₁]
  have hgW₁ : grAct g W₁ = W₂ := by
    ext x
    simp only [grAct, Submodule.mem_map, hg_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hsupW1_eq] at hy
      rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
      rw [map_add, he_I ⟨a, ha⟩, he_C1 ⟨b, hb⟩]
      exact W₂.1.add_mem (e_I ⟨a, ha⟩).2.1
        (by
          rcases Submodule.mem_map.mp (e_C1 ⟨b, hb⟩).2 with ⟨c', _, hc'⟩
          exact hc' ▸ c'.2)
    · intro hx
      rw [← hsupW2_eq] at hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      let a₁ := e_I.symm ⟨a, ha⟩
      let b₁ := e_C1.symm ⟨b, hb⟩
      refine ⟨a₁.1 + b₁.1, ?_, ?_⟩
      · rw [← hsupW1_eq]
        exact Submodule.mem_sup.mpr ⟨a₁.1, a₁.2, b₁.1, b₁.2, rfl⟩
      · rw [map_add, he_I a₁, he_C1 b₁]
        simp [a₁, b₁]
  exact ⟨g, hgW₀, hgW₁⟩

private lemma grAct_inj {F : Type*} [Field F] {n k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    Function.Injective (grAct g : Gr F n k → Gr F n k) := by
  intro W₁ W₂ h
  have h' := congrArg (grAct g⁻¹) h
  rwa [← grAct_mul', ← grAct_mul', inv_mul_cancel, grAct_one', grAct_one'] at h'

private lemma grAct_surj {F : Type*} [Field F] {n k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    Function.Surjective (grAct g : Gr F n k → Gr F n k) := by
  intro W
  refine ⟨grAct g⁻¹ W, ?_⟩
  rw [← grAct_mul', mul_inv_cancel, grAct_one']

private lemma grAct_bijective {F : Type*} [Field F] {n k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    Function.Bijective (grAct g : Gr F n k → Gr F n k) :=
  ⟨grAct_inj g, grAct_surj g⟩

private lemma grAct_le_iff {F : Type*} [Field F] {n a b : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (U : Gr F n a) (W : Gr F n b) :
    (grAct g U).1 ≤ (grAct g W).1 ↔ U.1 ≤ W.1 := by
  constructor
  · intro h x hx
    have hx' : Matrix.mulVecLin (↑g : Matrix (Fin n) (Fin n) F) x ∈ (grAct g W).1 :=
      h ⟨x, hx, rfl⟩
    rcases Submodule.mem_map.mp hx' with ⟨w, hw, hweq⟩
    have hinj : Function.Injective (Matrix.mulVecLin (↑g : Matrix (Fin n) (Fin n) F)) :=
      (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.injective
    rwa [← hinj hweq]
  · intro h x hx
    rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact ⟨u, h hu, rfl⟩

private lemma finrank_grAct_inf {F : Type*} [Field F] {n a b : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (U : Gr F n a) (W : Gr F n b) :
    Module.finrank F ↥((grAct g U).1 ⊓ (grAct g W).1) = Module.finrank F ↥(U.1 ⊓ W.1) := by
  let eGL : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  have heq : (grAct g U).1 ⊓ (grAct g W).1 = (U.1 ⊓ W.1).map (eGL : (Fin n → F) →ₗ[F] (Fin n → F)) := by
    ext x
    simp only [grAct, Submodule.mem_inf, Submodule.mem_map]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨w, hw, hwu⟩⟩
      have huw : u = w := eGL.injective hwu.symm
      exact ⟨u, ⟨hu, huw ▸ hw⟩, rfl⟩
    · rintro ⟨y, ⟨hyU, hyW⟩, rfl⟩
      exact ⟨⟨y, hyU, rfl⟩, ⟨y, hyW, rfl⟩⟩
  rw [heq]
  exact LinearEquiv.finrank_map_eq eGL (U.1 ⊓ W.1)

end TransitivityAndInvariants

section IncidenceOperators

open Classical

private noncomputable def innerProd (F : Type*) [Field F] [Fintype F] (n a : ℕ)
    (f g : Gr F n a → ℂ) : ℂ :=
  ∑ W : Gr F n a, star (f W) * g W

private lemma innerProd_add_right {F : Type*} [Field F] [Fintype F] {n a : ℕ}
    (f g h : Gr F n a → ℂ) :
    innerProd F n a f (g + h) = innerProd F n a f g + innerProd F n a f h := by
  simp [innerProd, mul_add, Finset.sum_add_distrib]

private lemma innerProd_smul_right {F : Type*} [Field F] [Fintype F] {n a : ℕ}
    (c : ℂ) (f g : Gr F n a → ℂ) :
    innerProd F n a f (c • g) = c * innerProd F n a f g := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ => by ring

private lemma innerProd_conj_symm {F : Type*} [Field F] [Fintype F] {n a : ℕ}
    (f g : Gr F n a → ℂ) :
    innerProd F n a f g = star (innerProd F n a g f) := by
  simp only [innerProd, star_sum, star_mul, star_star]

private lemma innerProd_self_eq_zero_iff {F : Type*} [Field F] [Fintype F] {n a : ℕ}
    (f : Gr F n a → ℂ) :
    innerProd F n a f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext W
    have hre : (innerProd F n a f f).re = 0 := by rw [h]; simp
    have hsum : (∑ U : Gr F n a, Complex.normSq (f U)) = 0 := by
      simpa [innerProd, Complex.normSq_apply, Complex.mul_re] using hre
    have hW : Complex.normSq (f W) = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun U _ => Complex.normSq_nonneg (f U)) |>.mp hsum W
        (Finset.mem_univ W)
    exact Complex.normSq_eq_zero.mp hW
  · rintro rfl
    simp [innerProd]

private lemma innerProd_rep {F : Type*} [Field F] [Fintype F] {n a : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (f₁ f₂ : Gr F n a → ℂ) :
    innerProd F n a (grassmannRep F n a g f₁) (grassmannRep F n a g f₂) = innerProd F n a f₁ f₂ := by
  unfold innerProd
  exact Fintype.sum_bijective (grAct g⁻¹) (grAct_bijective g⁻¹) _ _ fun W => rfl

private noncomputable def orthSub {F : Type*} [Field F] [Fintype F] {n a : ℕ}
    (M : Submodule ℂ (Gr F n a → ℂ)) : Submodule ℂ (Gr F n a → ℂ) where
  carrier := { f | ∀ g ∈ M, innerProd F n a g f = 0 }
  zero_mem' g _ := by simp [innerProd]
  add_mem' {f₁ f₂} h₁ h₂ g hg := by rw [innerProd_add_right, h₁ g hg, h₂ g hg, add_zero]
  smul_mem' c f hf g hg := by rw [innerProd_smul_right, hf g hg, mul_zero]

private lemma orthSub_disjoint {F : Type*} [Field F] [Fintype F] {n a : ℕ}
    (M : Submodule ℂ (Gr F n a → ℂ)) : M ⊓ orthSub M = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨hfM, hfO⟩
  rw [Submodule.mem_bot, ← innerProd_self_eq_zero_iff f]
  exact hfO f hfM

private lemma orthSub_sup_eq_top {F : Type*} [Field F] [Fintype F] {n a : ℕ}
    (M : Submodule ℂ (Gr F n a → ℂ)) : M ⊔ orthSub M = ⊤ := by
  let L : (Gr F n a → ℂ) →ₗ[ℂ] Module.Dual ℂ M :=
    { toFun := fun f =>
        { toFun := fun g => ∑ W : Gr F n a, f W * g.1 W
          map_add' := fun g₁ g₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c g => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun W _ => by ring }
      map_add' := fun f₁ f₂ => by
        ext g
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext g
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          Pi.smul_apply, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun W _ => by ring }
  let b := Module.finBasis ℂ (LinearMap.ker L)
  let v : Fin (Module.finrank ℂ (LinearMap.ker L)) → orthSub M := fun i =>
    ⟨fun W => star ((b i).1 W), fun g hg => by
      have hker : L (b i).1 = 0 := LinearMap.mem_ker.mp (b i).2
      have h0 := congrArg (fun φ : Module.Dual ℂ M => φ ⟨g, hg⟩) hker
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h0
      have hs : star (innerProd F n a g (fun W => star ((b i).1 W))) = 0 := by
        simpa [innerProd, mul_comm] using h0
      exact star_eq_zero.mp hs⟩
  have hv : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hc0 : ∀ W, ∑ j ∈ s, c j * star ((b j).1 W) = 0 := by
      intro W
      have hW := congrArg (fun f : orthSub M => f.1 W) hc
      simpa [v, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply] using hW
    have hcomb : ∑ j ∈ s, star (c j) • b j = 0 := by
      apply Subtype.ext
      ext W
      have hstar := congrArg star (hc0 W)
      simpa [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, mul_comm] using hstar
    have hb := linearIndependent_iff'.mp b.linearIndependent s (fun j => star (c j)) hcomb i hi
    exact star_eq_zero.mp hb
  have hker_le : Module.finrank ℂ (LinearMap.ker L) ≤ Module.finrank ℂ (orthSub M) := by
    simpa using hv.fintype_card_le_finrank
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hrange_le : Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ M := by
    have h := Submodule.finrank_le (LinearMap.range L)
    rwa [Subspace.dual_finrank_eq] at h
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq M (orthSub M)
  rw [orthSub_disjoint M, finrank_bot, add_zero] at hsum
  have hsup_le : Module.finrank ℂ ↥(M ⊔ orthSub M) ≤ Module.finrank ℂ (Gr F n a → ℂ) :=
    Submodule.finrank_le (M ⊔ orthSub M)
  have hsup_fin : Module.finrank ℂ ↥(M ⊔ orthSub M) = Module.finrank ℂ (Gr F n a → ℂ) := by
    omega
  exact Submodule.eq_top_of_finrank_eq hsup_fin

private noncomputable def orthSubRep {F : Type*} [Field F] [Fintype F] {n a : ℕ}
    (M : Subrepresentation (grassmannRep F n a)) :
    Subrepresentation (grassmannRep F n a) where
  toSubmodule := orthSub M.toSubmodule
  apply_mem_toSubmodule g {f} hf u hu := by
    have hgu : grassmannRep F n a g⁻¹ u ∈ M.toSubmodule := M.apply_mem_toSubmodule g⁻¹ hu
    have h1 := hf _ hgu
    have h3 : grassmannRep F n a g (grassmannRep F n a g⁻¹ u) = u := by
      change (grassmannRep F n a g * grassmannRep F n a g⁻¹) u = u
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have h5 := innerProd_rep g (grassmannRep F n a g⁻¹ u) f
    rw [h3] at h5
    exact h5.trans h1

private noncomputable def incOp (F : Type*) [Field F] [Fintype F] (n a b : ℕ) :
    (Gr F n a → ℂ) →ₗ[ℂ] (Gr F n b → ℂ) where
  toFun f W := ∑ U : Gr F n a, if U.1 ≤ W.1 then f U else 0
  map_add' f₁ f₂ := by
    ext W
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
  map_smul' c f := by
    ext W
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring

private noncomputable def incAdj (F : Type*) [Field F] [Fintype F] (n a b : ℕ) :
    (Gr F n b → ℂ) →ₗ[ℂ] (Gr F n a → ℂ) where
  toFun g U := ∑ W : Gr F n b, if U.1 ≤ W.1 then g W else 0
  map_add' g₁ g₂ := by
    ext U
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun W _ => by split_ifs <;> ring
  map_smul' c g := by
    ext U
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => by split_ifs <;> ring

private lemma innerProd_incOp {F : Type*} [Field F] [Fintype F] (n a b : ℕ)
    (f : Gr F n a → ℂ) (g : Gr F n b → ℂ) :
    innerProd F n b (incOp F n a b f) g = innerProd F n a f (incAdj F n a b g) := by
  simp only [innerProd, incOp, incAdj, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun W _ => ?_
  split_ifs <;> simp [mul_comm]

private lemma ker_incAdj_eq_orthSub_range {F : Type*} [Field F] [Fintype F] (n a b : ℕ) :
    LinearMap.ker (incAdj F n a b) = orthSub (LinearMap.range (incOp F n a b)) := by
  ext g
  simp only [LinearMap.mem_ker, orthSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro hg f
    rw [innerProd_incOp, hg]
    simp [innerProd]
  · intro h
    rw [← innerProd_self_eq_zero_iff (incAdj F n a b g)]
    exact (h (incAdj F n a b g)).symm.trans (innerProd_incOp n a b (incAdj F n a b g) g) |>.symm

private lemma incOp_equivariant {F : Type*} [Field F] [Fintype F] (n a b : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) F) (f : Gr F n a → ℂ) :
    incOp F n a b (grassmannRep F n a g f) = grassmannRep F n b g (incOp F n a b f) := by
  ext W
  simp only [incOp, grassmannRep, LinearMap.coe_mk, AddHom.coe_mk]
  exact Fintype.sum_equiv (Equiv.ofBijective (grAct g⁻¹) (grAct_bijective g⁻¹))
    (fun U => if U.1 ≤ W.1 then f (grAct g⁻¹ U) else 0)
    (fun V => if V.1 ≤ (grAct g⁻¹ W).1 then f V else 0)
    fun U => by simp [grAct_le_iff g⁻¹ U W]

private noncomputable def incRangeRep (F : Type*) [Field F] [Fintype F] (n j k : ℕ) :
    Subrepresentation (grassmannRep F n k) where
  toSubmodule := LinearMap.range (incOp F n j k)
  apply_mem_toSubmodule g := by
    rintro _ ⟨f, rfl⟩
    exact ⟨grassmannRep F n j g f, incOp_equivariant n j k g f⟩

private lemma incOp_comp {F : Type*} [Field F] [Fintype F] {n a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (_hcn : c ≤ n) :
    (incOp F n b c).comp (incOp F n a b) =
      qBinom (Fintype.card F) (c - a) (b - a) • incOp F n a c := by
  apply LinearMap.ext
  intro f
  ext W
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, incOp, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul]
  have hsum :
      (∑ V : Gr F n b, if V.1 ≤ W.1 then ∑ U : Gr F n a, if U.1 ≤ V.1 then f U else 0 else 0) =
        ∑ U : Gr F n a,
          (∑ V : Gr F n b, if U.1 ≤ V.1 ∧ V.1 ≤ W.1 then (1 : ℂ) else 0) * f U := by
    have h1 : ∀ V : Gr F n b,
        (if V.1 ≤ W.1 then ∑ U : Gr F n a, if U.1 ≤ V.1 then f U else 0 else 0) =
          ∑ U : Gr F n a, if U.1 ≤ V.1 ∧ V.1 ≤ W.1 then f U else 0 := by
      intro V
      by_cases hVW : V.1 ≤ W.1
      · simp [hVW]
      · simp [hVW]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun V _ => ?_
    split_ifs <;> simp
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  split_ifs with hUW
  · have he :
        { V : Submodule F W.1 // Module.finrank F V = b ∧ U.1.comap W.1.subtype ≤ V } ≃
          { V : Gr F n b // U.1 ≤ V.1 ∧ V.1 ≤ W.1 } :=
      { toFun := fun V => ⟨⟨V.1.map W.1.subtype, by
            rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.1.subtype W.1.injective_subtype V.1).symm]
            exact V.2.1⟩,
            fun u hu => ⟨⟨u, hUW hu⟩, V.2.2 hu, rfl⟩,
            Submodule.map_subtype_le W.1 V.1⟩
        invFun := fun V => ⟨V.1.1.comap W.1.subtype,
            (finrank_comap_subtype V.2.2).trans V.1.2,
            fun x hx => V.2.1 hx⟩
        left_inv := fun V => by ext x; simp
        right_inv := fun V => by
          ext x
          simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
          exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, V.2.2 hx⟩, hx, rfl⟩⟩ }
    have hcount :
        (∑ V : Gr F n b, if U.1 ≤ V.1 ∧ V.1 ≤ W.1 then (1 : ℂ) else 0) =
          qBinom (Fintype.card F) (c - a) (b - a) := by
      have h1 :
          (∑ V : Gr F n b, if U.1 ≤ V.1 ∧ V.1 ≤ W.1 then (1 : ℂ) else 0) =
            (Nat.card { V : Gr F n b // U.1 ≤ V.1 ∧ V.1 ≤ W.1 } : ℂ) := by
        simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [h1, ← Nat.card_congr he]
      have hU_fin : Module.finrank F ↥(U.1.comap W.1.subtype) = a :=
        (finrank_comap_subtype hUW).trans U.2
      have hcard := card_submodules_above_eq (U.1.comap W.1.subtype) (j := b)
        (by rw [hU_fin]; exact hab) (by rw [W.2]; exact hbc)
      rwa [W.2, hU_fin] at hcard
    rw [hcount]
  · have hzero :
        (∑ V : Gr F n b, if U.1 ≤ V.1 ∧ V.1 ≤ W.1 then (1 : ℂ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro V _
      split_ifs with h
      · exact False.elim (hUW (le_trans h.1 h.2))
      · rfl
    rw [hzero, zero_mul, mul_zero]

private lemma incAdj_comp {F : Type*} [Field F] [Fintype F] {n a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcn : c ≤ n) :
    (incAdj F n a b).comp (incAdj F n b c) =
      qBinom (Fintype.card F) (c - a) (b - a) • incAdj F n a c := by
  apply LinearMap.ext
  intro g
  ext U
  have h1 :
      innerProd F n a (Pi.single U 1) (((incAdj F n a b).comp (incAdj F n b c)) g) =
        (((incAdj F n a b).comp (incAdj F n b c)) g) U := by
    simp [innerProd, Pi.single_apply]
  have h2 :
      innerProd F n a (Pi.single U 1) ((qBinom (Fintype.card F) (c - a) (b - a) • incAdj F n a c) g) =
        (qBinom (Fintype.card F) (c - a) (b - a) • incAdj F n a c) g U := by
    simp [innerProd, Pi.single_apply]
  rw [← h1, ← h2]
  have hcomp := congrArg (fun T : (Gr F n a → ℂ) →ₗ[ℂ] (Gr F n c → ℂ) => T (Pi.single U 1))
    (incOp_comp hab hbc hcn)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp ⊢
  rw [← innerProd_incOp, ← innerProd_incOp, hcomp, innerProd_smul_right, ← innerProd_incOp]
  have hreal : star (qBinom (Fintype.card F) (c - a) (b - a)) =
      qBinom (Fintype.card F) (c - a) (b - a) := by
    unfold qBinom
    simp [star_div₀]
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, star_mul, hreal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ => by ring

private lemma incRangeRep_mono {F : Type*} [Field F] [Fintype F] {n a b k : ℕ}
    (hab : a ≤ b) (hbk : b ≤ k) (hkn : k ≤ n) :
    incRangeRep F n a k ≤ incRangeRep F n b k := by
  rintro _ ⟨f, rfl⟩
  have hcomp := congrArg (fun T : (Gr F n a → ℂ) →ₗ[ℂ] (Gr F n k → ℂ) => T f)
    (incOp_comp hab hbk hkn)
  have hq : 1 < Fintype.card F := one_lt_card_field F
  have hne : qBinom (Fintype.card F) (k - a) (b - a) ≠ 0 := qBinom_ne_zero hq (by omega)
  refine ⟨(qBinom (Fintype.card F) (k - a) (b - a))⁻¹ • incOp F n a b f, ?_⟩
  simp only [map_smul]
  have hcomp' : incOp F n b k (incOp F n a b f) =
      qBinom (Fintype.card F) (k - a) (b - a) • incOp F n a k f := hcomp
  rw [hcomp', smul_smul, inv_mul_cancel₀ hne, one_smul]

private lemma incOp_self {F : Type*} [Field F] [Fintype F] (n k : ℕ) :
    incOp F n k k = LinearMap.id := by
  apply LinearMap.ext
  intro f
  ext W
  simp only [incOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  have heq : ∀ U : Gr F n k, (U.1 ≤ W.1 ↔ U = W) := fun U =>
    ⟨fun h => Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (by rw [U.2, W.2])),
     fun h => h ▸ le_rfl⟩
  simp [heq]

private lemma incRangeRep_top {F : Type*} [Field F] [Fintype F] (n k : ℕ) :
    incRangeRep F n k k = ⊤ := by
  apply Subrepresentation.toSubmodule_injective
  ext f
  simp only [incRangeRep, LinearMap.mem_range, incOp_self, LinearMap.id_apply, exists_eq]
  change True ↔ f ∈ (⊤ : Submodule ℂ (Gr F n k → ℂ))
  simp

end IncidenceOperators

section SphericalVectors

open Classical

private noncomputable def testVec (F : Type*) [Field F] [Fintype F]
    (n k : ℕ) (W₀ : Gr F n k) (j : ℕ) : Gr F n j → ℂ :=
  fun U => cCoeff (Fintype.card F) n k j (Module.finrank F ↥(U.1 ⊓ W₀.1))

private lemma testVec_P_invariant {F : Type*} [Field F] [Fintype F]
    (n k : ℕ) (W₀ : Gr F n k) (j : ℕ) {g : Matrix.GeneralLinearGroup (Fin n) F}
    (hg : g ∈ stabilizerSubgroup W₀) :
    grassmannRep F n j g (testVec F n k W₀ j) = testVec F n k W₀ j := by
  ext U
  have hg_inv : grAct g⁻¹ W₀ = W₀ := (stabilizerSubgroup W₀).inv_mem hg
  change cCoeff (Fintype.card F) n k j (Module.finrank F ↥((grAct g⁻¹ U).1 ⊓ W₀.1)) = _
  conv_lhs => rw [← hg_inv, finrank_grAct_inf g⁻¹ U W₀]
  rfl

private lemma incAdj_step_testVec_eq_zero {F : Type*} [Field F] [Fintype F]
    {n k j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n - k) (hj1 : 1 ≤ j) (W₀ : Gr F n k) :
    incAdj F n (j - 1) j (testVec F n k W₀ j) = 0 := by
  ext Z
  simp only [incAdj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  let s := Module.finrank F ↥(Z.1 ⊓ W₀.1)
  have hsZ : s ≤ j - 1 := by
    have h1 := Submodule.finrank_le (Z.1 ⊓ W₀.1 |>.comap Z.1.subtype)
    have h2 : Module.finrank F ↥(Z.1 ⊓ W₀.1 |>.comap Z.1.subtype) = s :=
      finrank_comap_subtype inf_le_left
    have h3 : s ≤ Module.finrank F Z.1 := h2 ▸ h1
    omega
  have hs_lt_j : s < j := by omega
  have hsk : s < k := lt_of_lt_of_le hs_lt_j hjk
  have hj_le_n : j ≤ n := by omega
  have hpart : ∀ U : Gr F n j, Z.1 ≤ U.1 →
      Module.finrank F ↥(U.1 ⊓ W₀.1) = s + 1 ∨ Module.finrank F ↥(U.1 ⊓ W₀.1) = s := by
    intro U hZU
    have hle1 : s ≤ Module.finrank F ↥(U.1 ⊓ W₀.1) := by
      have hinc : Z.1 ⊓ W₀.1 ≤ U.1 ⊓ W₀.1 := inf_le_inf hZU le_rfl
      have heq : Module.finrank F ↥((Z.1 ⊓ W₀.1).comap (U.1 ⊓ W₀.1).subtype) = s :=
        finrank_comap_subtype hinc
      rw [← heq]
      exact Submodule.finrank_le _
    have hle2 : Module.finrank F ↥(U.1 ⊓ W₀.1) ≤ s + 1 := by
      let f : ↥(U.1 ⊓ W₀.1) →ₗ[F] ((Fin n → F) ⧸ Z.1) := Z.1.mkQ.domRestrict (U.1 ⊓ W₀.1)
      have hker : LinearMap.ker f = (Z.1 ⊓ W₀.1).comap (U.1 ⊓ W₀.1).subtype := by
        ext x
        simp [f, Submodule.Quotient.mk_eq_zero]
        exact fun _ => x.2.2
      have hker_eq : Module.finrank F (LinearMap.ker f) = s :=
        hker ▸ finrank_comap_subtype (inf_le_inf hZU le_rfl)
      have hrng_le : LinearMap.range f ≤ U.1.map Z.1.mkQ := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x.1, x.2.1, rfl⟩
      have hU_quot : Module.finrank F (U.1.map Z.1.mkQ) = 1 := by
        let g : U.1 →ₗ[F] ((Fin n → F) ⧸ Z.1) := Z.1.mkQ.domRestrict U.1
        have hker_g : LinearMap.ker g = Z.1.comap U.1.subtype := by
          ext x
          simp [g, Submodule.Quotient.mk_eq_zero]
        have hker_g_eq : Module.finrank F (LinearMap.ker g) = j - 1 := by
          rw [hker_g, finrank_comap_subtype hZU, Z.2]
        have hrng_g : LinearMap.range g = U.1.map Z.1.mkQ := by
          ext y; simp [g]
        have hrk := LinearMap.finrank_range_add_finrank_ker g
        rw [hrng_g, hker_g_eq, U.2] at hrk
        omega
      have hrng_fin : Module.finrank F (LinearMap.range f) ≤ 1 :=
        (Submodule.finrank_mono hrng_le).trans hU_quot.le
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      rw [hker_eq] at hrk
      omega
    omega
  have hsplit :
      (∑ U : Gr F n j, if Z.1 ≤ U.1 then testVec F n k W₀ j U else 0) =
        (Nat.card { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s + 1 } : ℂ) *
            cCoeff (Fintype.card F) n k j (s + 1) +
          (Nat.card { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s } : ℂ) *
            cCoeff (Fintype.card F) n k j s := by
    have h1 :
        (∑ U : Gr F n j, if Z.1 ≤ U.1 then testVec F n k W₀ j U else 0) =
          ∑ U : Gr F n j,
            ((if Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s + 1
                then cCoeff (Fintype.card F) n k j (s + 1) else 0) +
              (if Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s
                then cCoeff (Fintype.card F) n k j s else 0)) := by
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hZU : Z.1 ≤ U.1
      · rcases hpart U hZU with h | h
        · simp [testVec, hZU, h]
        · simp [testVec, hZU, h]
      · simp [hZU]
    rw [h1, Finset.sum_add_distrib]
    simp [Nat.card_eq_fintype_card, Finset.sum_ite, Fintype.card_subtype]
  have htot :
      (Nat.card { U : Gr F n j // Z.1 ≤ U.1 } : ℂ) =
        qBinom (Fintype.card F) (n - (j - 1)) 1 := by
    have he :
        { U : Submodule F (Fin n → F) // Module.finrank F U = j ∧ Z.1 ≤ U } ≃
          { U : Gr F n j // Z.1 ≤ U.1 } :=
      { toFun := fun U => ⟨⟨U.1, U.2.1⟩, U.2.2⟩
        invFun := fun U => ⟨U.1.1, U.1.2, U.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr he]
    have hcard := card_submodules_above_eq Z.1 (j := j) (by rw [Z.2]; omega)
      (by rw [Module.finrank_fin_fun]; exact hj_le_n)
    rw [Z.2, Module.finrank_fin_fun] at hcard
    have hsub : j - (j - 1) = 1 := by omega
    rwa [hsub] at hcard
  have hplus1 :
      (Nat.card { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s + 1 } : ℂ) =
        qBinom (Fintype.card F) (k - s) 1 := by
    have hWZ_fin : Module.finrank F ↥(W₀.1 ⊔ Z.1) = k + (j - 1) - s := by
      have hm := Submodule.finrank_sup_add_finrank_inf_eq W₀.1 Z.1
      rw [inf_comm W₀.1 Z.1, W₀.2, Z.2] at hm
      omega
    let Z' := Z.1.comap (W₀.1 ⊔ Z.1).subtype
    have hZ'_fin : Module.finrank F Z' = j - 1 :=
      (finrank_comap_subtype le_sup_right).trans Z.2
    have he :
        { U : Submodule F ↥(W₀.1 ⊔ Z.1) // Module.finrank F U = j ∧ Z' ≤ U } ≃
          { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s + 1 } :=
      { toFun := fun U =>
          let Uamb := U.1.map (W₀.1 ⊔ Z.1).subtype
          have hfin : Module.finrank F Uamb = j :=
            (LinearEquiv.finrank_eq
              (Submodule.equivMapOfInjective (W₀.1 ⊔ Z.1).subtype
                (W₀.1 ⊔ Z.1).injective_subtype U.1).symm).trans U.2.1
          have hZU : Z.1 ≤ Uamb := fun z hz => ⟨⟨z, Submodule.mem_sup_right hz⟩, U.2.2 hz, rfl⟩
          have hinf1 : Module.finrank F ↥(Uamb ⊓ W₀.1) = s + 1 := by
            have hUW : Uamb ⊔ W₀.1 = W₀.1 ⊔ Z.1 := by
              apply le_antisymm
              · exact sup_le (Submodule.map_subtype_le _ _) le_sup_left
              · exact sup_le le_sup_right (le_trans hZU le_sup_left)
            have hm := Submodule.finrank_sup_add_finrank_inf_eq Uamb W₀.1
            rw [hUW, hfin, W₀.2, hWZ_fin] at hm
            omega
          ⟨⟨Uamb, hfin⟩, hZU, hinf1⟩
        invFun := fun U =>
          have hUW_le : U.1.1 ≤ W₀.1 ⊔ Z.1 := by
            have hm := Submodule.finrank_sup_add_finrank_inf_eq U.1.1 W₀.1
            rw [U.1.2, W₀.2, U.2.2] at hm
            have hle_WZ : U.1.1 ⊔ W₀.1 ≤ W₀.1 ⊔ Z.1 → U.1.1 ≤ W₀.1 ⊔ Z.1 :=
              fun h => le_trans le_sup_left h
            have hsup_eq : Module.finrank F ↥(U.1.1 ⊔ W₀.1) = Module.finrank F ↥(W₀.1 ⊔ Z.1) := by
              omega
            --Wait: prove U ⊔ W₀ = W₀ ⊔ Z via (U ⊓ W₀) ⊔ Z ≤ U!
            --Wait: let's check directly: finrank ((U ⊓ W₀) ⊔ Z) = (s+1) + (j-1) - s = j = finrank U!
            have hinfZ_le : (U.1.1 ⊓ W₀.1) ⊔ Z.1 ≤ U.1.1 := sup_le inf_le_left U.2.1
            have hinfZ_fin : Module.finrank F ↥((U.1.1 ⊓ W₀.1) ⊔ Z.1) = j := by
              have hdisj : (U.1.1 ⊓ W₀.1) ⊓ Z.1 = Z.1 ⊓ W₀.1 := by
                ext x
                exact ⟨fun ⟨⟨_, hxW⟩, hxZ⟩ => ⟨hxZ, hxW⟩, fun ⟨hxZ, hxW⟩ => ⟨⟨U.2.1 hxZ, hxW⟩, hxZ⟩⟩
              have hm2 := Submodule.finrank_sup_add_finrank_inf_eq (U.1.1 ⊓ W₀.1) Z.1
              rw [hdisj, U.2.2, Z.2] at hm2
              omega
            have hU_eq : (U.1.1 ⊓ W₀.1) ⊔ Z.1 = U.1.1 :=
              Submodule.eq_of_le_of_finrank_eq hinfZ_le (by rw [hinfZ_fin, U.1.2])
            rw [← hU_eq]
            exact sup_le (le_trans inf_le_right le_sup_left) le_sup_right
          ⟨U.1.1.comap (W₀.1 ⊔ Z.1).subtype,
            (finrank_comap_subtype hUW_le).trans U.1.2,
            fun x hx => U.2.1 hx⟩
        left_inv := fun U => by ext x; simp
        right_inv := fun U => by
          have hUW_le : U.1.1 ≤ W₀.1 ⊔ Z.1 := by
            have hinfZ_le : (U.1.1 ⊓ W₀.1) ⊔ Z.1 ≤ U.1.1 := sup_le inf_le_left U.2.1
            have hdisj : (U.1.1 ⊓ W₀.1) ⊓ Z.1 = Z.1 ⊓ W₀.1 := by
              ext x
              exact ⟨fun ⟨⟨_, hxW⟩, hxZ⟩ => ⟨hxZ, hxW⟩, fun ⟨hxZ, hxW⟩ => ⟨⟨U.2.1 hxZ, hxW⟩, hxZ⟩⟩
            have hm2 := Submodule.finrank_sup_add_finrank_inf_eq (U.1.1 ⊓ W₀.1) Z.1
            rw [hdisj, U.2.2, Z.2] at hm2
            have hinfZ_fin : Module.finrank F ↥((U.1.1 ⊓ W₀.1) ⊔ Z.1) = j := by omega
            have hU_eq : (U.1.1 ⊓ W₀.1) ⊔ Z.1 = U.1.1 :=
              Submodule.eq_of_le_of_finrank_eq hinfZ_le (by rw [hinfZ_fin, U.1.2])
            rw [← hU_eq]
            exact sup_le (le_trans inf_le_right le_sup_left) le_sup_right
          ext x
          simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
          exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hUW_le hx⟩, hx, rfl⟩⟩ }
    rw [← Nat.card_congr he]
    have hcard := card_submodules_above_eq Z' (j := j) (by rw [hZ'_fin]; omega)
      (by rw [hWZ_fin]; omega)
    rw [hZ'_fin, hWZ_fin] at hcard
    have hsub1 : k + (j - 1) - s - (j - 1) = k - s := by omega
    have hsub2 : j - (j - 1) = 1 := by omega
    rwa [hsub1, hsub2] at hcard
  have hsum_card :
      Nat.card { U : Gr F n j // Z.1 ≤ U.1 } =
        Nat.card { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s + 1 } +
          Nat.card { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s } := by
    let eSum :
        { U : Gr F n j // Z.1 ≤ U.1 } ≃
          { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s + 1 } ⊕
            { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s } :=
      { toFun := fun U =>
          if h : Module.finrank F ↥(U.1.1 ⊓ W₀.1) = s + 1
          then Sum.inl ⟨U.1, U.2, h⟩
          else Sum.inr ⟨U.1, U.2, (hpart U.1 U.2).resolve_left h⟩
        invFun := Sum.elim (fun U => ⟨U.1, U.2.1⟩) (fun U => ⟨U.1, U.2.1⟩)
        left_inv := fun U => by by_cases h : Module.finrank F ↥(U.1.1 ⊓ W₀.1) = s + 1 <;> simp [h]
        right_inv := by
          rintro (U | U)
          · dsimp only [Sum.elim]
            rw [dif_pos U.2.2]
          · have hne : Module.finrank F ↥(U.1.1 ⊓ W₀.1) ≠ s + 1 := by
              rw [U.2.2]
              omega
            dsimp only [Sum.elim]
            rw [dif_neg hne] }
    rw [Nat.card_congr eSum, Nat.card_sum]
  have hplus0 :
      (Nat.card { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s } : ℂ) =
        qBinom (Fintype.card F) (n - (j - 1)) 1 - qBinom (Fintype.card F) (k - s) 1 := by
    have hcast : (Nat.card { U : Gr F n j // Z.1 ≤ U.1 } : ℂ) =
        (Nat.card { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s + 1 } : ℂ) +
          (Nat.card { U : Gr F n j // Z.1 ≤ U.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = s } : ℂ) := by
      exact_mod_cast hsum_card
    rw [htot, hplus1] at hcast
    exact eq_sub_of_add_eq' hcast.symm
  rw [hsplit, hplus1, hplus0]
  have hq : 1 < Fintype.card F := one_lt_card_field F
  have hqm1 : ((Fintype.card F : ℂ) - 1) ≠ 0 := by
    simpa using q_sub_ne_zero hq (Nat.succ_pos 0)
  have hq1_tot : qBinom (Fintype.card F) (n - (j - 1)) 1 =
      ((Fintype.card F : ℂ) ^ (n - (j - 1)) - 1) / ((Fintype.card F : ℂ) - 1) := by
    simp [qBinom]
  have hq1_k : qBinom (Fintype.card F) (k - s) 1 =
      ((Fintype.card F : ℂ) ^ (k - s) - 1) / ((Fintype.card F : ℂ) - 1) := by
    simp [qBinom]
  rw [hq1_tot, hq1_k]
  have hpow :
      (Fintype.card F : ℂ) ^ (n - (j - 1)) =
        (Fintype.card F : ℂ) ^ (k - s) * (Fintype.card F : ℂ) ^ (n - k - j + s + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hrec := cCoeff_recurrence hq hjk hkn hs_lt_j
  rw [hpow]
  have hdiff :
      (((Fintype.card F : ℂ) ^ (k - s) * (Fintype.card F : ℂ) ^ (n - k - j + s + 1) - 1) /
          ((Fintype.card F : ℂ) - 1) -
        ((Fintype.card F : ℂ) ^ (k - s) - 1) / ((Fintype.card F : ℂ) - 1)) =
        (Fintype.card F : ℂ) ^ (k - s) * ((Fintype.card F : ℂ) ^ (n - k - j + s + 1) - 1) /
          ((Fintype.card F : ℂ) - 1) := by
    field_simp [hqm1]
    ring
  rw [hdiff]
  calc
    ((Fintype.card F : ℂ) ^ (k - s) - 1) / ((Fintype.card F : ℂ) - 1) *
        cCoeff (Fintype.card F) n k j (s + 1) +
      (Fintype.card F : ℂ) ^ (k - s) * ((Fintype.card F : ℂ) ^ (n - k - j + s + 1) - 1) /
          ((Fintype.card F : ℂ) - 1) * cCoeff (Fintype.card F) n k j s
        = (cCoeff (Fintype.card F) n k j (s + 1) * ((Fintype.card F : ℂ) ^ (k - s) - 1) +
            cCoeff (Fintype.card F) n k j s * (Fintype.card F : ℂ) ^ (k - s) *
              ((Fintype.card F : ℂ) ^ (n - k - j + s + 1) - 1)) /
            ((Fintype.card F : ℂ) - 1) := by ring
    _ = 0 := by rw [hrec, zero_div]

private lemma incAdj_lt_testVec_eq_zero {F : Type*} [Field F] [Fintype F]
    {n k j s : ℕ} (hjk : j ≤ k) (hkn : k ≤ n - k) (hsj : s < j) (W₀ : Gr F n k) :
    incAdj F n s j (testVec F n k W₀ j) = 0 := by
  have h1 : 1 ≤ j := by omega
  have hq : 1 < Fintype.card F := one_lt_card_field F
  have hcomp := incAdj_comp (F := F) (n := n) (a := s) (b := j - 1) (c := j) (by omega)
    (Nat.sub_le j 1) (by omega : j ≤ n)
  have hcomp_app := congrArg (fun T : (Gr F n j → ℂ) →ₗ[ℂ] (Gr F n s → ℂ) =>
      T (testVec F n k W₀ j)) hcomp
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp_app
  rw [incAdj_step_testVec_eq_zero hjk hkn h1 W₀, map_zero] at hcomp_app
  have hne : qBinom (Fintype.card F) (j - s) (j - 1 - s) ≠ 0 :=
    qBinom_ne_zero hq (by omega)
  exact (smul_eq_zero.mp hcomp_app.symm).resolve_left hne

private lemma incAdj_incOp_testVec_eq_zero {F : Type*} [Field F] [Fintype F]
    {n k j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n - k) (hj1 : 1 ≤ j) (W₀ : Gr F n k) :
    incAdj F n (j - 1) k (incOp F n j k (testVec F n k W₀ j)) = 0 := by
  have hq : 1 < Fintype.card F := one_lt_card_field F
  ext Z
  simp only [incAdj, incOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hswap :
      (∑ W : Gr F n k, if Z.1 ≤ W.1 then ∑ U : Gr F n j, if U.1 ≤ W.1 then testVec F n k W₀ j U else 0 else 0) =
        ∑ U : Gr F n j,
          (Nat.card { W : Gr F n k // Z.1 ⊔ U.1 ≤ W.1 } : ℂ) * testVec F n k W₀ j U := by
    have hsplit_if : ∀ W : Gr F n k,
        (if Z.1 ≤ W.1 then ∑ U : Gr F n j, if U.1 ≤ W.1 then testVec F n k W₀ j U else 0 else 0) =
          ∑ U : Gr F n j, if Z.1 ⊔ U.1 ≤ W.1 then testVec F n k W₀ j U else 0 := by
      intro W
      by_cases hZW : Z.1 ≤ W.1
      · simp [hZW, sup_le_iff]
      · simp [hZW, sup_le_iff]
    simp_rw [hsplit_if]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    have hcount :
        (∑ W : Gr F n k, if Z.1 ⊔ U.1 ≤ W.1 then testVec F n k W₀ j U else 0) =
          (∑ W : Gr F n k, if Z.1 ⊔ U.1 ≤ W.1 then (1 : ℂ) else 0) * testVec F n k W₀ j U := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun W _ => ?_
      split_ifs <;> simp
    rw [hcount]
    congr 1
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hswap]
  let Φ : ℕ → ℂ := fun r =>
    if 2 * j - 1 - r ≤ k then qBinom (Fintype.card F) (n - (2 * j - 1 - r)) (k - (2 * j - 1 - r))
    else 0
  have hPhi : ∀ U : Gr F n j,
      (Nat.card { W : Gr F n k // Z.1 ⊔ U.1 ≤ W.1 } : ℂ) =
        Φ (Module.finrank F ↥(Z.1 ⊓ U.1)) := by
    intro U
    let r := Module.finrank F ↥(Z.1 ⊓ U.1)
    have hrZ : r ≤ j - 1 := by
      have h1 := Submodule.finrank_le ((Z.1 ⊓ U.1).comap Z.1.subtype)
      have h2 : Module.finrank F ↥((Z.1 ⊓ U.1).comap Z.1.subtype) = r :=
        finrank_comap_subtype inf_le_left
      omega
    have hZU_fin : Module.finrank F ↥(Z.1 ⊔ U.1) = 2 * j - 1 - r := by
      have hm := Submodule.finrank_sup_add_finrank_inf_eq Z.1 U.1
      rw [Z.2, U.2] at hm
      omega
    by_cases hkZU : 2 * j - 1 - r ≤ k
    · have he :
          { W : Submodule F (Fin n → F) // Module.finrank F W = k ∧ Z.1 ⊔ U.1 ≤ W } ≃
            { W : Gr F n k // Z.1 ⊔ U.1 ≤ W.1 } :=
        { toFun := fun W => ⟨⟨W.1, W.2.1⟩, W.2.2⟩
          invFun := fun W => ⟨W.1.1, W.1.2, W.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_congr he]
      have hcard := card_submodules_above_eq (Z.1 ⊔ U.1) (j := k) (by rw [hZU_fin]; exact hkZU)
        (by rw [Module.finrank_fin_fun]; omega)
      rw [hZU_fin, Module.finrank_fin_fun] at hcard
      dsimp only [Φ]
      rw [if_pos hkZU]
      exact hcard
    · have hempty : IsEmpty { W : Gr F n k // Z.1 ⊔ U.1 ≤ W.1 } := by
        refine ⟨fun W => ?_⟩
        have hle := Submodule.finrank_mono W.2
        rw [hZU_fin, W.1.2] at hle
        exact hkZU hle
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
      dsimp only [Φ]
      rw [if_neg hkZU]
  have hpoly : ∀ U : Gr F n j,
      (Nat.card { W : Gr F n k // Z.1 ⊔ U.1 ≤ W.1 } : ℂ) =
        ∑ s ∈ Finset.range j, coeffSeq (Fintype.card F) Φ s *
          (Nat.card { V : Gr F n s // V.1 ≤ Z.1 ∧ V.1 ≤ U.1 } : ℂ) := by
    intro U
    let r := Module.finrank F ↥(Z.1 ⊓ U.1)
    have hr_lt : r < j := by
      have h1 := Submodule.finrank_le ((Z.1 ⊓ U.1).comap Z.1.subtype)
      have h2 : Module.finrank F ↥((Z.1 ⊓ U.1).comap Z.1.subtype) = r :=
        finrank_comap_subtype inf_le_left
      omega
    rw [hPhi U, ← coeffSeq_eq hq Φ hr_lt]
    refine Finset.sum_congr rfl fun s hs => ?_
    congr 1
    by_cases hrs : s ≤ r
    · have he :
          { V : Submodule F ↥(Z.1 ⊓ U.1) // Module.finrank F V = s } ≃
            { V : Gr F n s // V.1 ≤ Z.1 ∧ V.1 ≤ U.1 } :=
        { toFun := fun V =>
            ⟨⟨V.1.map (Z.1 ⊓ U.1).subtype,
              (LinearEquiv.finrank_eq
                (Submodule.equivMapOfInjective (Z.1 ⊓ U.1).subtype
                  (Z.1 ⊓ U.1).injective_subtype V.1).symm).trans V.2⟩,
              fun x hx => (Submodule.map_subtype_le _ _ hx).1,
              fun x hx => (Submodule.map_subtype_le _ _ hx).2⟩
          invFun := fun V =>
            ⟨V.1.1.comap (Z.1 ⊓ U.1).subtype,
              (finrank_comap_subtype (le_inf V.2.1 V.2.2)).trans V.1.2⟩
          left_inv := fun V => by ext x; simp
          right_inv := fun V => by
            have hle : V.1.1 ≤ Z.1 ⊓ U.1 := le_inf V.2.1 V.2.2
            ext x
            simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
            exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hle hx⟩, hx, rfl⟩⟩ }
      rw [← Nat.card_congr he]
      exact (card_submodules_eq hrs).symm
    · have hrs' : r < s := Nat.lt_of_not_ge hrs
      have hempty : IsEmpty { V : Gr F n s // V.1 ≤ Z.1 ∧ V.1 ≤ U.1 } := by
        refine ⟨fun V => ?_⟩
        have hle : V.1.1 ≤ Z.1 ⊓ U.1 := le_inf V.2.1 V.2.2
        have hfin : Module.finrank F V.1.1 ≤ r := by
          have h3 := Submodule.finrank_le (V.1.1.comap (Z.1 ⊓ U.1).subtype)
          rwa [finrank_comap_subtype hle] at h3
        have hs_le : s ≤ r := by rw [← V.1.2]; exact hfin
        omega
      rw [Nat.card_of_isEmpty, Nat.cast_zero, qBinom_eq_zero_of_lt hq hrs']
  calc
    (∑ U : Gr F n j, (Nat.card { W : Gr F n k // Z.1 ⊔ U.1 ≤ W.1 } : ℂ) * testVec F n k W₀ j U)
        = ∑ U : Gr F n j, ∑ s ∈ Finset.range j,
            coeffSeq (Fintype.card F) Φ s *
              (∑ V : Gr F n s, if V.1 ≤ Z.1 ∧ V.1 ≤ U.1 then testVec F n k W₀ j U else 0) := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [hpoly U, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [mul_assoc]
            congr 1
            simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
              Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun V _ => ?_
            split_ifs <;> simp
    _ = ∑ s ∈ Finset.range j, coeffSeq (Fintype.card F) Φ s *
          ∑ V : Gr F n s, if V.1 ≤ Z.1 then incAdj F n s j (testVec F n k W₀ j) V else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun V _ => ?_
            simp only [incAdj, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases hVZ : V.1 ≤ Z.1
            · simp [hVZ]
            · simp [hVZ]
    _ = 0 := by
            apply Finset.sum_eq_zero
            intro s hs
            have hzero := incAdj_lt_testVec_eq_zero hjk hkn (Finset.mem_range.mp hs) W₀
            simp [hzero]

private lemma incOp_testVec_eq_mul_sphericalFun {F : Type*} [Field F] [Fintype F]
    {n k j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n - k) (W₀ : Gr F n k) :
    incOp F n j k (testVec F n k W₀ j) =
      (qBinom (Fintype.card F) k j * cCoeff (Fintype.card F) n k j j) •
        sphericalFun F n k W₀ j := by
  have hk0 : min k (n - k) = k := min_eq_left hkn
  have hq : 1 < Fintype.card F := one_lt_card_field F
  have hden : qBinom (Fintype.card F) k j * cCoeff (Fintype.card F) n k j j ≠ 0 :=
    cCoeff_top_ne_zero hq hjk hkn
  ext W
  simp only [incOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    sphericalFun, hk0]
  rw [mul_div_cancel₀ _ (by simpa [hk0] using hden)]
  let A := (W.1 ⊓ W₀.1).comap W.1.subtype
  let i₀ := Module.finrank F ↥(W.1 ⊓ W₀.1)
  have hA_fin : Module.finrank F A = i₀ := finrank_comap_subtype inf_le_left
  have hi₀_le : i₀ ≤ k := by
    rw [← W.2, ← hA_fin]
    exact Submodule.finrank_le A
  have ht_eq : k - (k - i₀) = i₀ := Nat.sub_sub_self hi₀_le
  change _ = ∑ r ∈ Finset.range (j + 1),
    if r ≤ k - (k - i₀) then
      cCoeff (Fintype.card F) n k j r *
        (Fintype.card F : ℂ) ^ ((j - r) * (k - (k - i₀) - r)) *
          qBinom (Fintype.card F) (k - (k - i₀)) r * qBinom (Fintype.card F) (k - i₀) (j - r)
    else 0
  rw [ht_eq]
  have hsplit :
      (∑ U : Gr F n j, if U.1 ≤ W.1 then testVec F n k W₀ j U else 0) =
        ∑ r ∈ Finset.range (j + 1),
          (Nat.card { U : Gr F n j // U.1 ≤ W.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = r } : ℂ) *
            cCoeff (Fintype.card F) n k j r := by
    have h1 : ∀ U : Gr F n j, U.1 ≤ W.1 → Module.finrank F ↥(U.1 ⊓ W₀.1) ∈ Finset.range (j + 1) := by
      intro U _
      rw [Finset.mem_range]
      have hle := Submodule.finrank_le ((U.1 ⊓ W₀.1).comap U.1.subtype)
      rw [finrank_comap_subtype inf_le_left] at hle
      omega
    calc
      (∑ U : Gr F n j, if U.1 ≤ W.1 then testVec F n k W₀ j U else 0)
          = ∑ U : Gr F n j, ∑ r ∈ Finset.range (j + 1),
              if U.1 ≤ W.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = r then
                cCoeff (Fintype.card F) n k j r
              else 0 := by
            refine Finset.sum_congr rfl fun U _ => ?_
            by_cases hUW : U.1 ≤ W.1
            · simp only [hUW, true_and, ↓reduceIte, eq_comm (a := Module.finrank F ↥(U.1 ⊓ W₀.1))]
              rw [Finset.sum_ite_eq']
              simp [h1 U hUW, testVec]
            · simp [hUW]
      _ = ∑ r ∈ Finset.range (j + 1), ∑ U : Gr F n j,
            if U.1 ≤ W.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = r then
              cCoeff (Fintype.card F) n k j r
            else 0 := Finset.sum_comm
      _ = ∑ r ∈ Finset.range (j + 1),
            (Nat.card { U : Gr F n j // U.1 ≤ W.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = r } : ℂ) *
              cCoeff (Fintype.card F) n k j r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_ite]
  rw [hsplit]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  by_cases hri : r ≤ i₀
  · simp only [hri, ↓reduceIte]
    have he :
        { U : Submodule F W.1 // Module.finrank F U = j ∧ Module.finrank F ↥(U ⊓ A) = r } ≃
          { U : Gr F n j // U.1 ≤ W.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = r } :=
      { toFun := fun U =>
          let Uamb := U.1.map W.1.subtype
          have hfin : Module.finrank F Uamb = j :=
            (LinearEquiv.finrank_eq
              (Submodule.equivMapOfInjective W.1.subtype W.1.injective_subtype U.1).symm).trans U.2.1
          have hinf_eq : Module.finrank F ↥(Uamb ⊓ W₀.1) = r := by
            rw [← U.2.2]
            exact LinearEquiv.finrank_eq
              { toFun := fun x =>
                  have hxW : x.1 ∈ W.1 := Submodule.map_subtype_le W.1 U.1 x.2.1
                  ⟨⟨x.1, hxW⟩,
                    ⟨by
                      rcases x.2.1 with ⟨y, hy, hyx⟩
                      exact (show y = ⟨x.1, hxW⟩ from Subtype.ext hyx) ▸ hy,
                     ⟨hxW, x.2.2⟩⟩⟩
                invFun := fun x => ⟨x.1.1, ⟨Submodule.mem_map.mpr ⟨x.1, x.2.1, rfl⟩, x.2.2.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
          ⟨⟨Uamb, hfin⟩, Submodule.map_subtype_le W.1 U.1, hinf_eq⟩
        invFun := fun U =>
          have hfin : Module.finrank F ↥(U.1.1.comap W.1.subtype) = j :=
            (finrank_comap_subtype U.2.1).trans U.1.2
          have hinf_eq : Module.finrank F ↥(U.1.1.comap W.1.subtype ⊓ A) = r := by
            have hfin_eq :
                Module.finrank F ↥(U.1.1.comap W.1.subtype ⊓ A) =
                  Module.finrank F ↥(U.1.1 ⊓ W₀.1) :=
              LinearEquiv.finrank_eq
                { toFun := fun x => ⟨x.1.1, x.2.1, x.2.2.2⟩
                  invFun := fun x => ⟨⟨x.1, U.2.1 x.2.1⟩, x.2.1, U.2.1 x.2.1, x.2.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
            exact hfin_eq.trans U.2.2
          ⟨U.1.1.comap W.1.subtype, hfin, hinf_eq⟩
        left_inv := fun U => by ext x; simp
        right_inv := fun U => by
          ext x
          simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
          exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, U.2.1 hx⟩, hx, rfl⟩⟩ }
    by_cases hjrk : j - r ≤ k - i₀
    · rw [← Nat.card_congr he]
      have hcard := card_submodules_inter_eq A hrj (by rw [hA_fin]; exact hri)
        (by rw [W.2, hA_fin]; exact hjrk)
      rw [W.2, hA_fin] at hcard
      rw [hcard]
      ring
    · have hempty : IsEmpty { U : Submodule F W.1 // Module.finrank F U = j ∧ Module.finrank F ↥(U ⊓ A) = r } := by
        refine ⟨fun U => ?_⟩
        have hm := Submodule.finrank_sup_add_finrank_inf_eq U.1 A
        have hle : Module.finrank F ↥(U.1 ⊔ A) ≤ k :=
          (Submodule.finrank_le (U.1 ⊔ A)).trans W.2.le
        rw [U.2.1, U.2.2, hA_fin] at hm
        omega
      have hempty' : IsEmpty { U : Gr F n j // U.1 ≤ W.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = r } :=
        ⟨fun x => hempty.false (he.symm x)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul,
        qBinom_eq_zero_of_lt hq (Nat.lt_of_not_ge hjrk)]
      ring
  · simp only [hri, ↓reduceIte]
    have hri' : i₀ < r := Nat.lt_of_not_ge hri
    have hempty : IsEmpty { U : Gr F n j // U.1 ≤ W.1 ∧ Module.finrank F ↥(U.1 ⊓ W₀.1) = r } := by
      refine ⟨fun U => ?_⟩
      have hinf_le : U.1.1 ⊓ W₀.1 ≤ W.1 ⊓ W₀.1 := inf_le_inf U.2.1 le_rfl
      have hf := Submodule.finrank_le ((U.1.1 ⊓ W₀.1).comap (W.1 ⊓ W₀.1).subtype)
      rw [finrank_comap_subtype hinf_le, U.2.2] at hf
      omega
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]

private lemma sphericalFun_self_eq_one {F : Type*} [Field F] [Fintype F]
    {n k j : ℕ} (hjk : j ≤ min k (n - k)) (W₀ : Gr F n k) :
    sphericalFun F n k W₀ j W₀ = 1 := by
  have hq : 1 < Fintype.card F := one_lt_card_field F
  unfold sphericalFun
  dsimp only
  rw [inf_idem W₀.1, W₀.2, Nat.sub_self, Nat.sub_zero]
  have hden : qBinom (Fintype.card F) (min k (n - k)) j *
      cCoeff (Fintype.card F) n (min k (n - k)) j j ≠ 0 := by
    by_cases hkn : k ≤ n - k
    · rw [min_eq_left hkn]
      exact cCoeff_top_ne_zero hq (le_trans hjk (min_le_left _ _)) hkn
    · have hnk : n - k ≤ k := Nat.le_of_not_ge hkn
      rw [min_eq_right hnk]
      exact cCoeff_top_ne_zero hq (le_trans hjk (min_le_right _ _)) (by omega)
  have hsum :
      (∑ r ∈ Finset.range (j + 1),
        if r ≤ min k (n - k) then
          cCoeff (Fintype.card F) n (min k (n - k)) j r *
            (Fintype.card F : ℂ) ^ ((j - r) * (min k (n - k) - r)) *
              qBinom (Fintype.card F) (min k (n - k)) r * qBinom (Fintype.card F) 0 (j - r)
        else 0) =
        qBinom (Fintype.card F) (min k (n - k)) j *
          cCoeff (Fintype.card F) n (min k (n - k)) j j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.lt_succ_self j))]
    have hzero :
        ∑ r ∈ (Finset.range (j + 1)).erase j,
          (if r ≤ min k (n - k) then
            cCoeff (Fintype.card F) n (min k (n - k)) j r *
              (Fintype.card F : ℂ) ^ ((j - r) * (min k (n - k) - r)) *
                qBinom (Fintype.card F) (min k (n - k)) r * qBinom (Fintype.card F) 0 (j - r)
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hrj : r < j := by
        rcases Finset.mem_erase.mp hr with ⟨hne, hr'⟩
        have := Finset.mem_range.mp hr'
        omega
      split_ifs
      · rw [qBinom_eq_zero_of_lt hq (by omega : 0 < j - r), mul_zero]
      · rfl
    rw [hzero, zero_add, if_pos hjk, Nat.sub_self, zero_mul, pow_zero, mul_one, qBinom_zero, mul_one]
    ring
  rw [hsum, div_self hden]

end SphericalVectors

section MultiplicityFree

open Classical

private noncomputable def pInvSub {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (W₀ : Gr F n k) : Submodule ℂ (Gr F n k → ℂ) where
  carrier := { f | ∀ g ∈ stabilizerSubgroup W₀, grassmannRep F n k g f = f }
  zero_mem' _ _ := map_zero _
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  smul_mem' c a ha g hg := by rw [map_smul, ha g hg]

private noncomputable def commutantToPInvariants {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (W₀ : Gr F n k) :
    (grassmannRep F n k).IntertwiningMap (grassmannRep F n k) →ₗ[ℂ] pInvSub W₀ where
  toFun T := ⟨T (Pi.single W₀ 1), fun g hg => by
    have hint := Representation.IntertwiningMap.isIntertwining _ _ T g (Pi.single W₀ (1 : ℂ))
    rw [← hint]
    congr 1
    ext W
    change (Pi.single W₀ (1 : ℂ) : Gr F n k → ℂ) (grAct g⁻¹ W) =
      (Pi.single W₀ (1 : ℂ) : Gr F n k → ℂ) W
    have hiff : grAct g⁻¹ W = W₀ ↔ W = W₀ := by
      constructor
      · intro h
        have h1 := congrArg (grAct g) h
        rwa [← grAct_mul', mul_inv_cancel, grAct_one', hg] at h1
      · intro hW
        rw [hW]
        exact (stabilizerSubgroup W₀).inv_mem hg
    simp only [Pi.single_apply, hiff]⟩
  map_add' T₁ T₂ := by ext W; simp
  map_smul' c T := by ext W; simp

private lemma commutantToPInvariants_inj {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (W₀ : Gr F n k) :
    Function.Injective (commutantToPInvariants W₀) := by
  intro T₁ T₂ h
  have h1 : T₁ (Pi.single W₀ 1) = T₂ (Pi.single W₀ 1) := congrArg Subtype.val h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  have hbasis : ∀ W : Gr F n k, T₁ (Pi.single W 1) = T₂ (Pi.single W 1) := by
    intro W
    rcases grAct_transitive W₀ W with ⟨g, rfl⟩
    have hg_single : grassmannRep F n k g (Pi.single W₀ (1 : ℂ)) = Pi.single (grAct g W₀) (1 : ℂ) := by
      ext U
      change (Pi.single W₀ (1 : ℂ) : Gr F n k → ℂ) (grAct g⁻¹ U) =
        (Pi.single (grAct g W₀) (1 : ℂ) : Gr F n k → ℂ) U
      have hiff : grAct g⁻¹ U = W₀ ↔ U = grAct g W₀ := by
        constructor
        · intro hx
          calc
            U = grAct g (grAct g⁻¹ U) := by rw [← grAct_mul', mul_inv_cancel, grAct_one']
            _ = grAct g W₀ := by rw [hx]
        · rintro rfl
          rw [← grAct_mul', inv_mul_cancel, grAct_one']
      simp only [Pi.single_apply, hiff]
    have h1T := Representation.IntertwiningMap.isIntertwining _ _ T₁ g (Pi.single W₀ (1 : ℂ))
    have h2T := Representation.IntertwiningMap.isIntertwining _ _ T₂ g (Pi.single W₀ (1 : ℂ))
    rw [← hg_single, h1T, h2T, h1]
  have hf_eq : f = ∑ W : Gr F n k, f W • Pi.single W (1 : ℂ) := by
    ext U
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hf_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  simp only [map_smul, Representation.IntertwiningMap.coe_toLinearMap, hbasis W]

private lemma finrank_pInvariants_le {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (W₀ : Gr F n k) :
    Module.finrank ℂ (pInvSub W₀) ≤ k + 1 := by
  let L : pInvSub W₀ →ₗ[ℂ] (Fin (k + 1) → ℂ) :=
    { toFun := fun f r =>
        if h : ∃ W : Gr F n k, Module.finrank F ↥(W.1 ⊓ W₀.1) = r.1
        then f.1 h.choose
        else 0
      map_add' := fun f₁ f₂ => by
        ext r
        change (if h : ∃ W : Gr F n k, Module.finrank F ↥(W.1 ⊓ W₀.1) = r.1
            then (f₁ + f₂).1 h.choose else 0) =
          (if h : ∃ W : Gr F n k, Module.finrank F ↥(W.1 ⊓ W₀.1) = r.1
            then f₁.1 h.choose else 0) +
          (if h : ∃ W : Gr F n k, Module.finrank F ↥(W.1 ⊓ W₀.1) = r.1
            then f₂.1 h.choose else 0)
        by_cases h : ∃ W : Gr F n k, Module.finrank F ↥(W.1 ⊓ W₀.1) = r.1
        · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
        · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
      map_smul' := fun c f => by
        ext r
        change (if h : ∃ W : Gr F n k, Module.finrank F ↥(W.1 ⊓ W₀.1) = r.1
            then (c • f).1 h.choose else 0) =
          c • if h : ∃ W : Gr F n k, Module.finrank F ↥(W.1 ⊓ W₀.1) = r.1
            then f.1 h.choose else 0
        by_cases h : ∃ W : Gr F n k, Module.finrank F ↥(W.1 ⊓ W₀.1) = r.1
        · rw [dif_pos h, dif_pos h]; rfl
        · rw [dif_neg h, dif_neg h, smul_zero] }
  have hL_inj : Function.Injective L := by
    intro f₁ f₂ h
    ext W
    let r := Module.finrank F ↥(W.1 ⊓ W₀.1)
    have hr : r < k + 1 := by
      have h1 := Submodule.finrank_le ((W.1 ⊓ W₀.1).comap W.1.subtype)
      rw [finrank_comap_subtype inf_le_left, W.2] at h1
      omega
    have hex : ∃ U : Gr F n k, Module.finrank F ↥(U.1 ⊓ W₀.1) = (⟨r, hr⟩ : Fin (k + 1)).1 :=
      ⟨W, rfl⟩
    let W' := hex.choose
    have hinf_eq : Module.finrank F ↥(W'.1 ⊓ W₀.1) = Module.finrank F ↥(W.1 ⊓ W₀.1) :=
      hex.choose_spec
    rcases stabilizer_orbit_of_finrank_inf_eq W₀ W W' hinf_eq.symm with ⟨g, hg, hgW⟩
    have hginv : grAct g⁻¹ W' = W := by
      rw [← hgW, ← grAct_mul', inv_mul_cancel, grAct_one']
    have hf₁ : f₁.1 W' = f₁.1 W := by
      have hh := congrFun (f₁.2 g hg) W'
      change f₁.1 (grAct g⁻¹ W') = f₁.1 W' at hh
      rw [hginv] at hh
      exact hh.symm
    have hf₂ : f₂.1 W' = f₂.1 W := by
      have hh := congrFun (f₂.2 g hg) W'
      change f₂.1 (grAct g⁻¹ W') = f₂.1 W' at hh
      rw [hginv] at hh
      exact hh.symm
    have hL_eq := congrFun h ⟨r, hr⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hex] at hL_eq
    change f₁.1 W' = f₂.1 W' at hL_eq
    rw [hf₁, hf₂] at hL_eq
    exact hL_eq
  calc
    Module.finrank ℂ (pInvSub W₀) ≤ Module.finrank ℂ (Fin (k + 1) → ℂ) :=
      LinearMap.finrank_le_finrank_of_injective hL_inj
    _ = k + 1 := Module.finrank_fin_fun ℂ

private lemma finrank_commutant_le {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (W₀ : Gr F n k) :
    Module.finrank ℂ ((grassmannRep F n k).IntertwiningMap (grassmannRep F n k)) ≤ k + 1 :=
  (LinearMap.finrank_le_finrank_of_injective (commutantToPInvariants_inj W₀)).trans
    (finrank_pInvariants_le W₀)

private lemma main_le_half {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hkn : k ≤ n - k) (W₀ : Gr F n k) :
    ∃ W_sub : Fin (k + 1) → Subrepresentation (grassmannRep F n k),
      (∀ j, (W_sub j).toRepresentation.IsIrreducible) ∧
      iSupIndep (fun j => (W_sub j).toSubmodule) ∧
      (⨆ j, (W_sub j).toSubmodule) = ⊤ ∧
      (∀ i j, i ≠ j → IsEmpty ((W_sub i).toRepresentation.Equiv (W_sub j).toRepresentation)) ∧
      (∀ j : Fin (k + 1), sphericalFun F n k W₀ j.1 ∈ W_sub j) ∧
      (∀ j : Fin (k + 1), sphericalFun F n k W₀ j.1 W₀ = 1) ∧
      (∀ j : Fin (k + 1), ∀ g ∈ stabilizerSubgroup W₀,
        grassmannRep F n k g (sphericalFun F n k W₀ j.1) = sphericalFun F n k W₀ j.1) ∧
      (∀ j : Fin (k + 1), ∀ f ∈ W_sub j,
        (∀ g ∈ stabilizerSubgroup W₀, grassmannRep F n k g f = f) →
        f = f W₀ • sphericalFun F n k W₀ j.1) := by
  have hk_le_n : k ≤ n := by omega
  have hq : 1 < Fintype.card F := one_lt_card_field F
  let W_sub : Fin (k + 1) → Subrepresentation (grassmannRep F n k) := fun j =>
    match j.1 with
    | 0 => incRangeRep F n 0 k
    | m + 1 => incRangeRep F n (m + 1) k ⊓ orthSubRep (incRangeRep F n m k)
  have hW_mem_sph : ∀ j : Fin (k + 1), sphericalFun F n k W₀ j.1 ∈ W_sub j := by
    intro ⟨j, hj⟩
    have hjn : j ≤ k := Nat.lt_succ_iff.mp hj
    have hcoeff_ne : qBinom (Fintype.card F) k j * cCoeff (Fintype.card F) n k j j ≠ 0 :=
      cCoeff_top_ne_zero hq hjn hkn
    have hrange : sphericalFun F n k W₀ j ∈ incRangeRep F n j k := by
      refine ⟨(qBinom (Fintype.card F) k j * cCoeff (Fintype.card F) n k j j)⁻¹ •
          testVec F n k W₀ j, ?_⟩
      rw [map_smul, incOp_testVec_eq_mul_sphericalFun hjn hkn W₀, smul_smul,
        inv_mul_cancel₀ hcoeff_ne, one_smul]
    cases j with
    | zero => exact hrange
    | succ m =>
      refine ⟨hrange, ?_⟩
      change sphericalFun F n k W₀ (m + 1) ∈ orthSub (LinearMap.range (incOp F n m k))
      rw [← ker_incAdj_eq_orthSub_range]
      rw [LinearMap.mem_ker]
      have hsph_eq : sphericalFun F n k W₀ (m + 1) =
          (qBinom (Fintype.card F) k (m + 1) * cCoeff (Fintype.card F) n k (m + 1) (m + 1))⁻¹ •
            incOp F n (m + 1) k (testVec F n k W₀ (m + 1)) := by
        rw [incOp_testVec_eq_mul_sphericalFun hjn hkn W₀, smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul]
      rw [hsph_eq, map_smul]
      have hzero := incAdj_incOp_testVec_eq_zero hjn hkn (Nat.succ_pos m) W₀
      rw [Nat.add_sub_cancel] at hzero
      rw [hzero, smul_zero]
  have hW_one : ∀ j : Fin (k + 1), sphericalFun F n k W₀ j.1 W₀ = 1 := by
    intro ⟨j, hj⟩
    apply sphericalFun_self_eq_one
    rw [min_eq_left hkn]
    exact Nat.lt_succ_iff.mp hj
  have hW_Pinv : ∀ j : Fin (k + 1), ∀ g ∈ stabilizerSubgroup W₀,
      grassmannRep F n k g (sphericalFun F n k W₀ j.1) = sphericalFun F n k W₀ j.1 := by
    intro ⟨j, hj⟩ g hg
    have hjn : j ≤ k := Nat.lt_succ_iff.mp hj
    have hcoeff_ne : qBinom (Fintype.card F) k j * cCoeff (Fintype.card F) n k j j ≠ 0 :=
      cCoeff_top_ne_zero hq hjn hkn
    have hsph_eq : sphericalFun F n k W₀ j =
        (qBinom (Fintype.card F) k j * cCoeff (Fintype.card F) n k j j)⁻¹ •
          incOp F n j k (testVec F n k W₀ j) := by
      rw [incOp_testVec_eq_mul_sphericalFun hjn hkn W₀, smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul]
    rw [hsph_eq, map_smul, ← incOp_equivariant, testVec_P_invariant n k W₀ j hg]
  have hW_orth : ∀ i j : Fin (k + 1), i < j →
      ∀ x ∈ W_sub i, ∀ y ∈ W_sub j, innerProd F n k x y = 0 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij x hx y hy
    have hij_nat : i < j := Fin.lt_def.mp hij
    obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    subst hm
    have him : i ≤ m := by omega
    have hmk : m + 1 ≤ k := Nat.lt_succ_iff.mp hj
    have hx_le : x ∈ incRangeRep F n m k := by
      have hle1 : (W_sub ⟨i, hi⟩).toSubmodule ≤ (incRangeRep F n i k).toSubmodule := by
        cases i with
        | zero => exact le_rfl
        | succ a => exact inf_le_left
      exact (incRangeRep_mono him (Nat.le_of_succ_le hmk) hk_le_n) (hle1 hx)
    have hy_orth : y ∈ orthSub (incRangeRep F n m k).toSubmodule := hy.2
    exact hy_orth x hx_le
  have hIndep : iSupIndep (fun j => (W_sub j).toSubmodule) := by
    intro i
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxi, hxsup⟩
    let K : Submodule ℂ (Gr F n k → ℂ) :=
      { carrier := { y | innerProd F n k x y = 0 }
        zero_mem' := by simp [innerProd]
        add_mem' := fun {a b} ha hb => by
          change innerProd F n k x (a + b) = 0
          rw [innerProd_add_right, ha, hb, add_zero]
        smul_mem' := fun c a ha => by
          change innerProd F n k x (c • a) = 0
          rw [innerProd_smul_right, ha, mul_zero] }
    have hleK : (⨆ j, ⨆ (_ : j ≠ i), (W_sub j).toSubmodule) ≤ K := by
      refine iSup_le fun j => iSup_le fun hij => fun y hy => ?_
      change innerProd F n k x y = 0
      rcases lt_or_gt_of_ne hij with hji | hij'
      · have h0 := hW_orth j i hji y hy x hxi
        rw [innerProd_conj_symm, h0, star_zero]
      · exact hW_orth i j hij' x hxi y hy
    have hxK : x ∈ K := hleK hxsup
    rw [Submodule.mem_bot]
    exact (innerProd_self_eq_zero_iff x).mp hxK
  have hSpan_aux : ∀ m (hm : m ≤ k),
      (⨆ j : Fin (k + 1), ⨆ (_ : j.1 ≤ m), (W_sub j).toSubmodule) =
        (incRangeRep F n m k).toSubmodule := by
    intro m hm
    induction m with
    | zero =>
      apply le_antisymm
      · refine iSup_le fun j => iSup_le fun hj0 => ?_
        have hj : j = ⟨0, Nat.succ_pos k⟩ := Fin.ext (Nat.le_zero.mp hj0)
        subst hj
        exact le_rfl
      · exact le_iSup_of_le ⟨0, Nat.succ_pos k⟩ (le_iSup_of_le le_rfl le_rfl)
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have ihm := ih hm_le
      have hWsucc : (W_sub ⟨m + 1, Nat.lt_succ_of_le hm⟩).toSubmodule =
          (incRangeRep F n (m + 1) k).toSubmodule ⊓ orthSub (incRangeRep F n m k).toSubmodule := rfl
      have hsplit :
          (⨆ j : Fin (k + 1), ⨆ (_ : j.1 ≤ m + 1), (W_sub j).toSubmodule) =
            (⨆ j : Fin (k + 1), ⨆ (_ : j.1 ≤ m), (W_sub j).toSubmodule) ⊔
              (W_sub ⟨m + 1, Nat.lt_succ_of_le hm⟩).toSubmodule := by
        apply le_antisymm
        · refine iSup_le fun j => iSup_le fun hj => ?_
          rcases Nat.lt_or_eq_of_le hj with hlt | heq
          · exact le_sup_of_le_left (le_iSup_of_le j (le_iSup_of_le (Nat.lt_succ_iff.mp hlt) le_rfl))
          · have hj' : j = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext heq
            subst hj'
            exact le_sup_right
        · refine sup_le ?_ ?_
          · refine iSup_le fun j => iSup_le fun hjm => ?_
            exact le_iSup_of_le j (le_iSup_of_le (Nat.le_succ_of_le hjm) le_rfl)
          · exact le_iSup_of_le ⟨m + 1, Nat.lt_succ_of_le hm⟩ (le_iSup_of_le le_rfl le_rfl)
      rw [hsplit, ihm, hWsucc]
      have hmono : (incRangeRep F n m k).toSubmodule ≤ (incRangeRep F n (m + 1) k).toSubmodule :=
        incRangeRep_mono (Nat.le_succ m) hm hk_le_n
      rw [inf_comm (incRangeRep F n (m + 1) k).toSubmodule (orthSub _),
        ← sup_inf_assoc_of_le _ hmono, orthSub_sup_eq_top, top_inf_eq]
  have hSpan : (⨆ j, (W_sub j).toSubmodule) = ⊤ := by
    have h := hSpan_aux k le_rfl
    have heq :
        (⨆ j : Fin (k + 1), ⨆ (_ : j.1 ≤ k), (W_sub j).toSubmodule) =
          ⨆ j, (W_sub j).toSubmodule := by
      refine iSup_congr fun j => ?_
      simp [Nat.lt_succ_iff.mp j.2]
    rw [heq, incRangeRep_top] at h
    exact h
  let E : (Π₀ j, (W_sub j).toSubmodule) ≃ₗ[ℂ] (Gr F n k → ℂ) := hIndep.linearEquiv hSpan
  let incl (j : Fin (k + 1)) :
      (W_sub j).toRepresentation.IntertwiningMap (grassmannRep F n k) :=
    { toLinearMap := (W_sub j).toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  let proj_lin (j : Fin (k + 1)) : (Gr F n k → ℂ) →ₗ[ℂ] (W_sub j).toSubmodule :=
    { toFun := fun v => E.symm v j
      map_add' := fun u v => by simp
      map_smul' := fun c v => by simp }
  have hE_sum : ∀ y : Π₀ j, (W_sub j).toSubmodule,
      E y = ∑ j : Fin (k + 1), (y j : Gr F n k → ℂ) := by
    intro y
    have hy : y = ∑ j : Fin (k + 1), DFinsupp.single j (y j) := by
      ext j
      simp [DFinsupp.finsetSum_apply, DFinsupp.single_apply]
    conv_lhs => rw [hy, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    apply E.symm.injective
    rw [E.symm_apply_apply]
    exact (hIndep.linearEquiv_symm_apply hSpan (y j).2).symm
  have hproj_int : ∀ j g v,
      proj_lin j (grassmannRep F n k g v) = (W_sub j).toRepresentation g (proj_lin j v) := by
    intro j g v
    have hv : v = ∑ i : Fin (k + 1), (E.symm v i : Gr F n k → ℂ) := by
      simpa [E.apply_symm_apply v] using hE_sum (E.symm v)
    have hgv : grassmannRep F n k g v =
        ∑ i : Fin (k + 1), ((W_sub i).toRepresentation g (E.symm v i) : Gr F n k → ℂ) := by
      conv_lhs => rw [hv, map_sum]
      rfl
    have hsymm : E.symm (grassmannRep F n k g v) =
        ∑ i : Fin (k + 1), DFinsupp.single i ((W_sub i).toRepresentation g (E.symm v i)) := by
      rw [hgv, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hIndep.linearEquiv_symm_apply hSpan ((W_sub i).toRepresentation g (E.symm v i)).2
    change (E.symm (grassmannRep F n k g v)) j = (W_sub j).toRepresentation g (E.symm v j)
    rw [hsymm, DFinsupp.finsetSum_apply]
    simp [DFinsupp.single_apply]
  let proj (j : Fin (k + 1)) :
      (grassmannRep F n k).IntertwiningMap (W_sub j).toRepresentation :=
    { toLinearMap := proj_lin j
      isIntertwining' := fun g => LinearMap.ext fun v => hproj_int j g v }
  let liftAll :
      (Π i j : Fin (k + 1), (W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) →ₗ[ℂ]
        (grassmannRep F n k).IntertwiningMap (grassmannRep F n k) :=
    { toFun := fun A =>
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (incl j).comp ((A i j).comp (proj i))
      map_add' := fun A B => by
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro v
        simp [Representation.IntertwiningMap.sum_apply, Representation.IntertwiningMap.comp_apply,
          Finset.sum_add_distrib]
      map_smul' := fun c A => by
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro v
        simp [Representation.IntertwiningMap.sum_apply, Representation.IntertwiningMap.comp_apply,
          Finset.smul_sum] }
  have hproj_incl : ∀ i j (w : (W_sub i).toSubmodule),
      proj j (incl i w) = if h : i = j then h ▸ w else 0 := by
    intro i j w
    change E.symm w.1 j = _
    rw [hIndep.linearEquiv_symm_apply hSpan w.2]
    by_cases h : i = j
    · subst h; simp
    · simp [h, DFinsupp.single_apply]
  have hliftAll_inj : Function.Injective liftAll := by
    intro A B hAB
    refine funext fun i => funext fun j => ?_
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    have hAB_app := congrArg (fun T : (grassmannRep F n k).IntertwiningMap (grassmannRep F n k) =>
        proj j (T (incl i w))) hAB
    have hcomp : ∀ C : Π i' j' : Fin (k + 1),
        (W_sub i').toRepresentation.IntertwiningMap (W_sub j').toRepresentation,
        proj j ((liftAll C) (incl i w)) = C i j w := by
      intro C
      simp only [liftAll, LinearMap.coe_mk, AddHom.coe_mk,
        Representation.IntertwiningMap.sum_apply, Representation.IntertwiningMap.comp_apply]
      rw [map_sum]
      have h1 : ∀ i' : Fin (k + 1),
          (proj j)
            (∑ j' : Fin (k + 1), incl j' (C i' j' (proj i' (incl i w)))) =
            C i' j (proj i' (incl i w)) := by
        intro i'
        rw [map_sum]
        have heq : ∀ j' : Fin (k + 1),
            (proj j) (incl j' (C i' j' (proj i' (incl i w)))) =
              if j' = j then C i' j (proj i' (incl i w)) else 0 := by
          intro j'
          rw [hproj_incl]
          split_ifs with hj'
          · subst hj'; rfl
          · rfl
        simp [heq]
      simp_rw [h1]
      have h2 : ∀ i' : Fin (k + 1),
          C i' j (proj i' (incl i w)) = if i' = i then C i j w else 0 := by
        intro i'
        rw [hproj_incl]
        by_cases h : i' = i
        · subst h
          simp
        · rw [dif_neg (Ne.symm h), if_neg h, map_zero]
      simp [h2]
    rw [hcomp A, hcomp B] at hAB_app
    exact hAB_app
  have hfin_le :
      (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation)) ≤
        k + 1 := by
    let bW (i : Fin (k + 1)) := Module.finBasis ℂ ↥(W_sub i).toSubmodule
    let evalVec (i j : Fin (k + 1)) :
        ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) →ₗ[ℂ]
          (Fin (Module.finrank ℂ ↥(W_sub i).toSubmodule) × Gr F n k → ℂ) :=
      { toFun := fun T p => (T (bW i p.1)).1 p.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heval_inj (i j : Fin (k + 1)) : Function.Injective (evalVec i j) := by
      intro T₁ T₂ h
      apply Representation.IntertwiningMap.ext
      apply (bW i).ext
      intro r
      apply Subtype.ext
      ext W
      exact congrFun h (r, W)
    let homRange (i j : Fin (k + 1)) := LinearMap.range (evalVec i j)
    let homEquiv (i j : Fin (k + 1)) :
        ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) ≃ₗ[ℂ]
          homRange i j :=
      LinearEquiv.ofInjective (evalVec i j) (heval_inj i j)
    let E_hom :
        (Π i j : Fin (k + 1),
          (W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) ≃ₗ[ℂ]
          (Π p : Fin (k + 1) × Fin (k + 1), homRange p.1 p.2) :=
      { toFun := fun A p => homEquiv p.1 p.2 (A p.1 p.2)
        invFun := fun B i j => (homEquiv i j).symm (B (i, j))
        left_inv := fun A => funext fun i => funext fun j => (homEquiv i j).symm_apply_apply (A i j)
        right_inv := fun B => funext fun p => (homEquiv p.1 p.2).apply_symm_apply (B p)
        map_add' := fun _ _ => funext fun _ => map_add _ _ _
        map_smul' := fun _ _ => funext fun _ => by
          simp only [Pi.smul_apply, LinearEquiv.map_smul, RingHom.id_apply] }
    have hpi :
        Module.finrank ℂ (Π i j : Fin (k + 1),
            (W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) =
          ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) := by
      have : ∀ p : Fin (k + 1) × Fin (k + 1), Module.Free ℂ ↥(homRange p.1 p.2) :=
        fun p => inferInstance
      have : ∀ p : Fin (k + 1) × Fin (k + 1), Module.Finite ℂ ↥(homRange p.1 p.2) :=
        fun p => inferInstance
      rw [LinearEquiv.finrank_eq E_hom, Module.finrank_pi_fintype ℂ, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact (LinearEquiv.finrank_eq (homEquiv i j)).symm
    rw [← hpi]
    exact (LinearMap.finrank_le_finrank_of_injective hliftAll_inj).trans (finrank_commutant_le W₀)
  have hdiag_ge1 : ∀ j : Fin (k + 1),
      1 ≤ Module.finrank ℂ ((W_sub j).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) := by
    intro j
    have : Module.Finite ℂ ((W_sub j).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) :=
      Module.Finite.of_injective
        ({ toFun := fun T => T.toLinearMap
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          (W_sub j).toRepresentation.IntertwiningMap (W_sub j).toRepresentation →ₗ[ℂ]
            ((W_sub j).toSubmodule →ₗ[ℂ] (W_sub j).toSubmodule))
        (fun _ _ h => Representation.IntertwiningMap.ext h)
    have hlin_id : LinearIndependent ℂ (fun _ : Unit =>
        Representation.IntertwiningMap.id (W_sub j).toRepresentation) := by
      rw [linearIndependent_iff'ₛ]
      intro s f g h u hu
      have hu0 : u = () := rfl
      subst hu0
      have hsing : ∀ v : Unit → ℂ,
          (∑ a ∈ s, v a • Representation.IntertwiningMap.id (W_sub j).toRepresentation) =
            v () • Representation.IntertwiningMap.id (W_sub j).toRepresentation := fun v =>
        Finset.sum_eq_single () (fun x _ hx => (hx rfl).elim) (fun h0 => (h0 hu).elim)
      rw [hsing f, hsing g] at h
      have happ := congrArg
        (fun T : (W_sub j).toRepresentation.IntertwiningMap (W_sub j).toRepresentation =>
          (T ⟨sphericalFun F n k W₀ j.1, hW_mem_sph j⟩).1 W₀) h
      simp only [Representation.IntertwiningMap.coe_smul, Pi.smul_apply,
        Representation.IntertwiningMap.id_apply, SetLike.val_smul, smul_eq_mul,
        hW_one j, mul_one] at happ
      exact happ
    simpa using hlin_id.fintype_card_le_finrank
  have hdiag_sum :
      (∑ i : Fin (k + 1),
        Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub i).toRepresentation)) ≤
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum
      (f := fun j => Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hk_sum : (∑ _i : Fin (k + 1), (1 : ℕ)) ≤
      ∑ i : Fin (k + 1),
        Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub i).toRepresentation) :=
    Finset.sum_le_sum fun i _ => hdiag_ge1 i
  have h1_val : (∑ _i : Fin (k + 1), (1 : ℕ)) = k + 1 := by simp
  have hdiag_eq : ∀ i : Fin (k + 1),
      Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub i).toRepresentation) = 1 := by
    have hsum_eq :
        (∑ i : Fin (k + 1),
          Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub i).toRepresentation)) =
          ∑ _i : Fin (k + 1), (1 : ℕ) := by
      omega
    intro i
    have hle := Finset.sum_eq_sum_iff_of_le (fun j _ => hdiag_ge1 j) |>.mp hsum_eq.symm i
      (Finset.mem_univ i)
    exact hle.symm
  have hoff_eq : ∀ i j : Fin (k + 1), i ≠ j →
      Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) = 0 := by
    have hsum_split :
        (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation)) =
          (∑ i : Fin (k + 1),
            Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub i).toRepresentation)) +
            (∑ i : Fin (k + 1), ∑ j ∈ Finset.univ.erase i,
              Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag_tot :
        (∑ i : Fin (k + 1),
          Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub i).toRepresentation)) =
          k + 1 := by
      simp [hdiag_eq]
    have hoff_sum :
        (∑ i : Fin (k + 1), ∑ j ∈ Finset.univ.erase i,
          Module.finrank ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation)) = 0 := by
      omega
    intro i j hij
    have hi0 := Finset.sum_eq_zero_iff.mp hoff_sum i (Finset.mem_univ i)
    exact Finset.sum_eq_zero_iff.mp hi0 j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  have hIrr : ∀ j, (W_sub j).toRepresentation.IsIrreducible := by
    intro j
    change IsSimpleOrder (Subrepresentation (W_sub j).toRepresentation)
    have : Nontrivial (Subrepresentation (W_sub j).toRepresentation) :=
      ⟨⟨⊥, ⊤, fun hbot => by
        have hmem : (⟨sphericalFun F n k W₀ j.1, hW_mem_sph j⟩ : (W_sub j).toSubmodule) ∈
            (⊤ : Subrepresentation (W_sub j).toRepresentation).toSubmodule := trivial
        have hmem2 : (⟨sphericalFun F n k W₀ j.1, hW_mem_sph j⟩ : (W_sub j).toSubmodule) ∈
            (⊥ : Subrepresentation (W_sub j).toRepresentation).toSubmodule := by
          rw [hbot]
          exact hmem
        have happ := congrArg (fun x : (W_sub j).toSubmodule => x.1 W₀)
          ((Submodule.mem_bot ℂ).mp hmem2)
        simp only [Submodule.coe_zero, Pi.zero_apply, hW_one j] at happ
        exact one_ne_zero happ⟩⟩
    refine ⟨?_⟩
    intro M
    rcases ComplementedLattice.exists_isCompl M with ⟨N, hMN⟩
    by_cases hM0 : M = ⊥
    · exact Or.inl hM0
    by_cases hM1 : M = ⊤
    · exact Or.inr hM1
    have hN0 : N ≠ ⊥ := by
      intro hN
      have htop : M = ⊤ := by
        have := hMN.sup_eq_top
        rwa [hN, sup_bot_eq] at this
      exact hM1 htop
    let compMN : IsCompl M.toSubmodule N.toSubmodule := by
      refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
      · have h := hMN.inf_eq_bot
        exact Subrepresentation.toSubmodule_inf M N ▸
          congrArg Subrepresentation.toSubmodule h
      · have h := hMN.sup_eq_top
        exact Subrepresentation.toSubmodule_sup M N ▸
          congrArg Subrepresentation.toSubmodule h
    let eqMN := (Submodule.prodEquivOfIsCompl M.toSubmodule N.toSubmodule compMN).symm
    let pLin : (W_sub j).toSubmodule →ₗ[ℂ] (W_sub j).toSubmodule :=
      M.toSubmodule.subtype.comp ((LinearMap.fst ℂ M.toSubmodule N.toSubmodule).comp eqMN.toLinearMap)
    have hp_left : ∀ m ∈ M.toSubmodule, pLin m = m := by
      intro m hm
      have h1 : eqMN m = (⟨m, hm⟩, 0) := prodEquiv_symm_inl M.toSubmodule N.toSubmodule compMN ⟨m, hm⟩
      simp [pLin, h1]
    have hp_right : ∀ n ∈ N.toSubmodule, pLin n = 0 := by
      intro n hn
      have h1 : eqMN n = (0, ⟨n, hn⟩) := prodEquiv_symm_inr M.toSubmodule N.toSubmodule compMN ⟨n, hn⟩
      simp [pLin, h1]
    have hpLin_int : ∀ g, pLin.comp ((W_sub j).toRepresentation g) =
        ((W_sub j).toRepresentation g).comp pLin := by
      intro g
      ext v
      have hdecomp : v ∈ M.toSubmodule ⊔ N.toSubmodule := by
        rw [compMN.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp hdecomp with ⟨m, hm, n, hn, rfl⟩
      have hm1 : pLin m = m := hp_left m hm
      have hn1 : pLin n = 0 := hp_right n hn
      have hgm : (W_sub j).toRepresentation g m ∈ M.toSubmodule := M.apply_mem_toSubmodule g hm
      have hgn : (W_sub j).toRepresentation g n ∈ N.toSubmodule := N.apply_mem_toSubmodule g hn
      have hgm1 : pLin ((W_sub j).toRepresentation g m) = (W_sub j).toRepresentation g m :=
        hp_left _ hgm
      have hgn1 : pLin ((W_sub j).toRepresentation g n) = 0 := hp_right _ hgn
      simp [map_add, hm1, hn1, hgm1, hgn1]
    let pM : (W_sub j).toRepresentation.IntertwiningMap (W_sub j).toRepresentation :=
      ⟨pLin, hpLin_int⟩
    let pN : (W_sub j).toRepresentation.IntertwiningMap (W_sub j).toRepresentation :=
      Representation.IntertwiningMap.id _ - pM
    have hlin_ind : LinearIndependent ℂ ![pM, pN] := by
      rw [linearIndependent_iff'ₛ]
      intro s f g h i hi
      obtain ⟨m, hmM, hm0⟩ : ∃ m : (W_sub j).toSubmodule, m ∈ M ∧ m ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hM0
        ext x
        exact ⟨fun hx => hall x hx, fun hx => hx ▸ M.toSubmodule.zero_mem⟩
      obtain ⟨n, hnN, hn0⟩ : ∃ n : (W_sub j).toSubmodule, n ∈ N ∧ n ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hN0
        ext x
        exact ⟨fun hx => hall x hx, fun hx => hx ▸ N.toSubmodule.zero_mem⟩
      have hm_left : pM m = m := hp_left m hmM
      have hn_right : pM n = 0 := hp_right n hnN
      have hpNm : pN m = 0 := by simp [pN, hm_left]
      have hpNn : pN n = n := by simp [pN, hn_right]
      have hsum : ∀ x : (W_sub j).toSubmodule,
          (∑ a ∈ s, f a • (![pM, pN] a) x) = ∑ a ∈ s, g a • (![pM, pN] a) x := by
        intro x
        have hx := congrArg
          (fun T : (W_sub j).toRepresentation.IntertwiningMap (W_sub j).toRepresentation => T x) h
        simpa [Representation.IntertwiningMap.sum_apply,
          Representation.IntertwiningMap.coe_smul, Pi.smul_apply] using hx
      fin_cases i
      · have h0 := hsum m
        have hsing : ∀ v : Fin 2 → ℂ, (∑ a ∈ s, v a • (![pM, pN] a) m) = v 0 • m := by
          intro v
          rw [Finset.sum_eq_single (0 : Fin 2)]
          · simp [hm_left]
          · intro a _ ha0
            fin_cases a
            · exact (ha0 rfl).elim
            · simp [hpNm]
          · intro h0s
            exact False.elim (h0s hi)
        rw [hsing f, hsing g] at h0
        have hm1 : m.1 ≠ 0 := fun hh => hm0 (Subtype.ext hh)
        rcases Function.ne_iff.mp hm1 with ⟨W, hW⟩
        have hW0 : f 0 * m.1 W = g 0 * m.1 W := by
          simpa [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] using
            congrFun (congrArg Subtype.val h0) W
        exact mul_right_cancel₀ hW hW0
      · have h1 := hsum n
        have hsing : ∀ v : Fin 2 → ℂ, (∑ a ∈ s, v a • (![pM, pN] a) n) = v 1 • n := by
          intro v
          rw [Finset.sum_eq_single (1 : Fin 2)]
          · simp [hpNn]
          · intro a _ ha1
            fin_cases a
            · simp [hn_right]
            · exact (ha1 rfl).elim
          · intro h1s
            exact False.elim (h1s hi)
        rw [hsing f, hsing g] at h1
        have hn1 : n.1 ≠ 0 := fun hh => hn0 (Subtype.ext hh)
        rcases Function.ne_iff.mp hn1 with ⟨W, hW⟩
        have hW1 : f 1 * n.1 W = g 1 * n.1 W := by
          simpa [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] using
            congrFun (congrArg Subtype.val h1) W
        exact mul_right_cancel₀ hW hW1
    have hle_fin := hlin_ind.fintype_card_le_finrank
    rw [Fintype.card_fin, hdiag_eq j] at hle_fin
    omega
  have hNonIso : ∀ i j, i ≠ j →
      IsEmpty ((W_sub i).toRepresentation.Equiv (W_sub j).toRepresentation) := by
    intro i j hij
    refine ⟨fun e => ?_⟩
    have hfin_hom : Module.Finite ℂ ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) :=
      Module.Finite.of_injective
        ({ toFun := fun T => T.toLinearMap
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          (W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation →ₗ[ℂ]
            ((W_sub i).toSubmodule →ₗ[ℂ] (W_sub j).toSubmodule))
        (fun _ _ h => Representation.IntertwiningMap.ext h)
    have hsub : Subsingleton ((W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation) :=
      Module.finrank_zero_iff.mp (hoff_eq i j hij)
    have he0 : e.toIntertwiningMap = 0 := Subsingleton.elim _ _
    have happ := congrArg
      (fun T : (W_sub i).toRepresentation.IntertwiningMap (W_sub j).toRepresentation =>
        (T ⟨sphericalFun F n k W₀ i.1, hW_mem_sph i⟩).1) he0
    have hinj : e.toLinearEquiv ⟨sphericalFun F n k W₀ i.1, hW_mem_sph i⟩ = 0 :=
      Subtype.ext happ
    have h0 := e.toLinearEquiv.injective (hinj.trans e.toLinearEquiv.map_zero.symm)
    have h0' := congrArg (fun x : (W_sub i).toSubmodule => x.1 W₀) h0
    simp only [Submodule.coe_zero, Pi.zero_apply, hW_one i] at h0'
    exact one_ne_zero h0'
  have hUniqueP : ∀ j : Fin (k + 1), ∀ f ∈ W_sub j,
      (∀ g ∈ stabilizerSubgroup W₀, grassmannRep F n k g f = f) →
      f = f W₀ • sphericalFun F n k W₀ j.1 := by
    intro j f hfW hfP
    let sphS : Fin (k + 1) → pInvSub W₀ := fun i => ⟨sphericalFun F n k W₀ i.1, hW_Pinv i⟩
    have hlin : LinearIndependent ℂ sphS := by
      have h_amb : LinearIndependent ℂ (fun i => (sphS i).1) :=
        hIndep.linearIndependent _ hW_mem_sph fun i h0 => by
          have := congrFun h0 W₀
          dsimp only [sphS] at this
          rw [hW_one i, Pi.zero_apply] at this
          exact one_ne_zero this
      exact LinearIndependent.of_comp (pInvSub W₀).subtype h_amb
    have hspan_SP : Submodule.span ℂ (Set.range sphS) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hge : k + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range sphS)) := by
        rw [finrank_span_eq_card hlin, Fintype.card_fin]
      have hle : Module.finrank ℂ (Submodule.span ℂ (Set.range sphS)) ≤
          Module.finrank ℂ (pInvSub W₀) := Submodule.finrank_le _
      have hle2 : Module.finrank ℂ (pInvSub W₀) ≤ k + 1 := finrank_pInvariants_le W₀
      omega
    have hfSP : (⟨f, hfP⟩ : pInvSub W₀) ∈ Submodule.span ℂ (Set.range sphS) := by
      rw [hspan_SP]; trivial
    rcases Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hfSP with ⟨c, hc⟩
    have hc_val : f = ∑ i : Fin (k + 1), c i • sphericalFun F n k W₀ i.1 := by
      have h1 := congrArg Subtype.val hc
      simpa using h1.symm
    have hdiff_in_Wj : f - c j • sphericalFun F n k W₀ j.1 ∈ (W_sub j).toSubmodule :=
      (W_sub j).toSubmodule.sub_mem hfW ((W_sub j).toSubmodule.smul_mem _ (hW_mem_sph j))
    have hdiff_eq : f - c j • sphericalFun F n k W₀ j.1 =
        ∑ i ∈ Finset.univ.erase j, c i • sphericalFun F n k W₀ i.1 := by
      rw [hc_val, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_sub_cancel_left]
    have hdiff_in_sup :
        f - c j • sphericalFun F n k W₀ j.1 ∈ ⨆ i, ⨆ (_ : i ≠ j), (W_sub i).toSubmodule := by
      rw [hdiff_eq]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hij
        ((W_sub i).toSubmodule.smul_mem _ (hW_mem_sph i)))
    have hdisj : Disjoint (W_sub j).toSubmodule (⨆ i, ⨆ (_ : i ≠ j), (W_sub i).toSubmodule) :=
      hIndep j
    have hinf_bot :
        f - c j • sphericalFun F n k W₀ j.1 ∈ (⊥ : Submodule ℂ (Gr F n k → ℂ)) :=
      (disjoint_iff.mp hdisj) ▸ (⟨hdiff_in_Wj, hdiff_in_sup⟩ :
        f - c j • sphericalFun F n k W₀ j.1 ∈
          (W_sub j).toSubmodule ⊓ ⨆ i, ⨆ (_ : i ≠ j), (W_sub i).toSubmodule)
    have hdiff0 : f - c j • sphericalFun F n k W₀ j.1 = 0 := by
      rwa [Submodule.mem_bot] at hinf_bot
    have hfc : f = c j • sphericalFun F n k W₀ j.1 := sub_eq_zero.mp hdiff0
    have hcj : f W₀ = c j := by
      rw [hfc, Pi.smul_apply, smul_eq_mul, hW_one j, mul_one]
    rw [hcj]
    exact hfc
  exact ⟨W_sub, hIrr, hIndep, hSpan, hNonIso, hW_mem_sph, hW_one, hW_Pinv, hUniqueP⟩

end MultiplicityFree

section Duality

open Classical

private def dotProd {F : Type*} [Field F] {n : ℕ} (x y : Fin n → F) : F :=
  ∑ i : Fin n, x i * y i

private lemma dotProd_comm {F : Type*} [Field F] {n : ℕ} (x y : Fin n → F) :
    dotProd x y = dotProd y x := by
  simp only [dotProd]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma dotProd_mulVec {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) :
    dotProd (Matrix.mulVecLin A x) y = dotProd x (Matrix.mulVecLin (Matrix.transpose A) y) := by
  simp only [dotProd, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private def orth {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := { y | ∀ x ∈ W, dotProd x y = 0 }
  zero_mem' x _ := by simp [dotProd]
  add_mem' {a b} ha hb x hx := by
    have ha' := ha x hx
    have hb' := hb x hx
    simp only [dotProd, Pi.add_apply, mul_add, Finset.sum_add_distrib] at ha' hb' ⊢
    rw [ha', hb', add_zero]
  smul_mem' c a ha x hx := by
    have ha' := ha x hx
    simp only [dotProd, Pi.smul_apply, smul_eq_mul] at ha' ⊢
    have h1 : (∑ i : Fin n, x i * (c * a i)) = c * ∑ i : Fin n, x i * a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ha', mul_zero]

private lemma finrank_orth {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    Module.finrank F (orth W) = n - Module.finrank F W := by
  let dotEval : (Fin n → F) ≃ₗ[F] Module.Dual F (Fin n → F) :=
    { toFun := fun y =>
        { toFun := fun x => dotProd x y
          map_add' := fun a b => by
            simp only [dotProd, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c a => by
            simp only [dotProd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      invFun := fun φ i => φ (Pi.single i 1)
      left_inv := fun y => by
        ext i
        simp [dotProd, Pi.single_apply]
      right_inv := fun φ => by
        ext i
        simp [dotProd, Pi.single_apply]
      map_add' := fun y₁ y₂ => by
        apply LinearMap.ext
        intro x
        simp [dotProd, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        apply LinearMap.ext
        intro x
        simp only [dotProd, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  let res : (Fin n → F) →ₗ[F] Module.Dual F W :=
    { toFun := fun y => (dotEval y).comp W.subtype
      map_add' := fun y₁ y₂ => by ext x; simp [map_add]
      map_smul' := fun c y => by ext x; simp [map_smul] }
  have hker : LinearMap.ker res = orth W := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, res, dotEval, orth, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype, Subtype.forall, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    rfl
  have hsurj : Function.Surjective res := by
    intro φ
    rcases Submodule.exists_isCompl W with ⟨C, hC⟩
    let π : (Fin n → F) →ₗ[F] W :=
      (LinearMap.fst F W C).comp (W.prodEquivOfIsCompl C hC).symm.toLinearMap
    let y := dotEval.symm (φ.comp π)
    refine ⟨y, ?_⟩
    ext x
    change (dotEval y).comp W.subtype x = φ x
    simp only [y, dotEval.apply_symm_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    have hpi : π x.1 = x := by
      have h1 := prodEquiv_symm_inl W C hC x
      change LinearMap.fst F W C ((W.prodEquivOfIsCompl C hC).symm x.1) = x
      rw [h1]
      rfl
    rw [hpi]
  have hrk := LinearMap.finrank_range_add_finrank_ker res
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    Module.finrank_fin_fun] at hrk
  omega

private lemma orth_orth {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    orth (orth W) = W := by
  have hle : W ≤ orth (orth W) := by
    intro x hx y hy
    rw [dotProd_comm]
    exact hy x hx
  have hfin : Module.finrank F (orth (orth W)) = Module.finrank F W := by
    rw [finrank_orth, finrank_orth]
    have hle_n : Module.finrank F W ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin.symm).symm

private lemma orth_inf_orth {F : Type*} [Field F] {n : ℕ}
    (W₁ W₂ : Submodule F (Fin n → F)) :
    orth W₁ ⊓ orth W₂ = orth (W₁ ⊔ W₂) := by
  ext y
  simp only [Submodule.mem_inf, orth, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    have h1' := h1 a ha
    have h2' := h2 b hb
    simp only [dotProd, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h1' h2' ⊢
    rw [h1', h2', add_zero]
  · intro h
    exact ⟨fun x hx => h x (Submodule.mem_sup_left hx), fun x hx => h x (Submodule.mem_sup_right hx)⟩

private def orthGr {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n) :
    Gr F n k ≃ Gr F n (n - k) where
  toFun W := ⟨orth W.1, by rw [finrank_orth, W.2]⟩
  invFun W' := ⟨orth W'.1, by rw [finrank_orth, W'.2]; omega⟩
  left_inv W := Subtype.ext (orth_orth W.1)
  right_inv W' := Subtype.ext (orth_orth W'.1)

private def dualGL {F : Type*} [Field F] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) F ≃* Matrix.GeneralLinearGroup (Fin n) F where
  toFun g :=
    ⟨Matrix.transpose (↑g⁻¹ : Matrix (Fin n) (Fin n) F),
      Matrix.transpose (↑g : Matrix (Fin n) (Fin n) F),
      by rw [← Matrix.transpose_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.transpose_one]⟩
  invFun g :=
    ⟨Matrix.transpose (↑g⁻¹ : Matrix (Fin n) (Fin n) F),
      Matrix.transpose (↑g : Matrix (Fin n) (Fin n) F),
      by rw [← Matrix.transpose_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.transpose_one]⟩
  left_inv g := by
    apply Units.ext
    change Matrix.transpose (↑(⟨Matrix.transpose (↑g⁻¹ : Matrix (Fin n) (Fin n) F), _, _, _⟩⁻¹ :
        Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) = ↑g
    simp [Matrix.transpose_transpose]
  right_inv g := by
    apply Units.ext
    change Matrix.transpose (↑(⟨Matrix.transpose (↑g⁻¹ : Matrix (Fin n) (Fin n) F), _, _, _⟩⁻¹ :
        Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) = ↑g
    simp [Matrix.transpose_transpose]
  map_mul' a b := by
    apply Units.ext
    simp only [Matrix.GeneralLinearGroup.coe_mul, mul_inv_rev, Matrix.transpose_mul]

private lemma orthGr_grAct {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (g : Matrix.GeneralLinearGroup (Fin n) F) (W : Gr F n k) :
    orthGr hk (grAct g W) = grAct (dualGL n g) (orthGr hk W) := by
  ext y
  change y ∈ orth (grAct g W).1 ↔ y ∈ (grAct (dualGL n g) (orthGr hk W)).1
  simp only [orth, grAct, orthGr, dualGL, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_map, Equiv.coe_fn_mk,
    MulEquiv.coe_mk]
  constructor
  · intro hy
    refine ⟨Matrix.mulVecLin (Matrix.transpose (↑g : Matrix (Fin n) (Fin n) F)) y, fun x hx => ?_, ?_⟩
    · rw [← dotProd_mulVec]
      exact hy _ ⟨x, hx, rfl⟩
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
        Matrix.transpose_one, Matrix.one_mulVec]
  · rintro ⟨z, hz, rfl⟩ w ⟨x, hx, rfl⟩
    rw [dotProd_mulVec]
    have hmul : Matrix.mulVecLin (Matrix.transpose (↑g : Matrix (Fin n) (Fin n) F))
        (Matrix.mulVecLin (Matrix.transpose (↑g⁻¹ : Matrix (Fin n) (Fin n) F)) z) = z := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.transpose_one, Matrix.one_mulVec]
    change dotProd x (Matrix.mulVecLin (Matrix.transpose (↑g : Matrix (Fin n) (Fin n) F))
        (Matrix.mulVecLin (Matrix.transpose (↑g⁻¹ : Matrix (Fin n) (Fin n) F)) z)) = 0
    rw [hmul]
    exact hz x hx

private lemma sphericalFun_orth {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hk : k ≤ n) (hgt : n - k < k) (W₀ W : Gr F n k) (j : ℕ) :
    sphericalFun F n k W₀ j W = sphericalFun F n (n - k) (orthGr hk W₀) j (orthGr hk W) := by
  let k' := n - k
  have hk' : k' ≤ n - k' := by omega
  have hmin1 : min k (n - k) = k' := min_eq_right hgt.le
  have hmin2 : min k' (n - k') = k' := min_eq_left hk'
  have hinf_le_k : Module.finrank F ↥(W.1 ⊓ W₀.1) ≤ k := by
    have h1 := Submodule.finrank_le ((W.1 ⊓ W₀.1).comap W.1.subtype)
    rwa [finrank_comap_subtype inf_le_left, W.2] at h1
  have hinf_orth :
      Module.finrank F ↥((orthGr hk W).1 ⊓ (orthGr hk W₀).1) =
        k' - (k - Module.finrank F ↥(W.1 ⊓ W₀.1)) := by
    have h1 : (orthGr hk W).1 ⊓ (orthGr hk W₀).1 = orth (W.1 ⊔ W₀.1) := orth_inf_orth W.1 W₀.1
    have h2 : Module.finrank F ↥(W.1 ⊔ W₀.1) + Module.finrank F ↥(W.1 ⊓ W₀.1) = 2 * k := by
      have hm := Submodule.finrank_sup_add_finrank_inf_eq W.1 W₀.1
      rw [W.2, W₀.2] at hm
      omega
    have h3 : Module.finrank F ↥(W.1 ⊔ W₀.1) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (W.1 ⊔ W₀.1)
    rw [h1, finrank_orth]
    omega
  have ht_le : k - Module.finrank F ↥(W.1 ⊓ W₀.1) ≤ k' := by
    have h2 : Module.finrank F ↥(W.1 ⊔ W₀.1) + Module.finrank F ↥(W.1 ⊓ W₀.1) = 2 * k := by
      have hm := Submodule.finrank_sup_add_finrank_inf_eq W.1 W₀.1
      rw [W.2, W₀.2] at hm
      omega
    have h3 : Module.finrank F ↥(W.1 ⊔ W₀.1) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (W.1 ⊔ W₀.1)
    omega
  have ht_eq : k' - Module.finrank F ↥((orthGr hk W).1 ⊓ (orthGr hk W₀).1) =
      k - Module.finrank F ↥(W.1 ⊓ W₀.1) := by
    rw [hinf_orth]
    exact Nat.sub_sub_self ht_le
  unfold sphericalFun
  dsimp only
  dsimp only [k'] at hmin1 hmin2 ht_eq
  rw [hmin1, hmin2, ht_eq]

end Duality

private theorem result : type_of% @OMA.S_mo_511548.main := by
  classical
  intro F _ _ n k hk W₀
  by_cases hkn : k ≤ n - k
  · rw [min_eq_left hkn]
    exact main_le_half hkn W₀
  · have hgt : n - k < k := Nat.lt_of_not_ge hkn
    let k' := n - k
    have hk' : k' ≤ n - k' := by omega
    have hmin1 : min k (n - k) = k' := min_eq_right hgt.le
    have hmin2 : min k' (n - k') = k' := min_eq_left hk'
    rcases main_le_half hk' (orthGr hk W₀) with
      ⟨W_sub', hIrr', hIndep', hSpan', hNonIso', hMem', hOne', hPinv', hUniq'⟩
    let Φ : (Gr F n k' → ℂ) ≃ₗ[ℂ] (Gr F n k → ℂ) :=
      { toFun := fun f' W => f' (orthGr hk W)
        invFun := fun f W' => f ((orthGr hk).symm W')
        left_inv := fun f' => by ext W'; simp
        right_inv := fun f => by ext W; simp
        map_add' := fun f₁ f₂ => rfl
        map_smul' := fun c f => rfl }
    have hΦ_rep : ∀ g (f' : Gr F n k' → ℂ),
        grassmannRep F n k g (Φ f') = Φ (grassmannRep F n k' (dualGL n g) f') := by
      intro g f'
      ext W
      change f' (orthGr hk (grAct g⁻¹ W)) = f' (grAct (dualGL n g)⁻¹ (orthGr hk W))
      rw [orthGr_grAct hk g⁻¹ W, map_inv]
    let W_sub : Fin (min k (n - k) + 1) → Subrepresentation (grassmannRep F n k) :=
      fun j =>
        let j' : Fin (k' + 1) := j.cast (by rw [hmin1])
        { toSubmodule := (W_sub' j').toSubmodule.map Φ.toLinearMap
          apply_mem_toSubmodule := fun g {f} hf => by
            rcases Submodule.mem_map.mp hf with ⟨f', hf', rfl⟩
            exact ⟨grassmannRep F n k' (dualGL n g) f',
              (W_sub' j').apply_mem_toSubmodule (dualGL n g) hf', (hΦ_rep g f').symm⟩ }
    let hsub_equiv : ∀ j : Fin (min k (n - k) + 1),
        (W_sub' (j.cast (by rw [hmin1]))).toSubmodule ≃ₗ[ℂ] (W_sub j).toSubmodule := fun j =>
      Submodule.equivMapOfInjective Φ.toLinearMap Φ.injective _
    have hIrr : ∀ j, (W_sub j).toRepresentation.IsIrreducible := by
      intro j
      let j' := j.cast (by rw [hmin1])
      have hsub_order :
          Subrepresentation (W_sub' j').toRepresentation ≃o
            Subrepresentation (W_sub j).toRepresentation :=
        { toFun := fun M' =>
            { toSubmodule := M'.toSubmodule.map (hsub_equiv j).toLinearMap
              apply_mem_toSubmodule := fun g {f} hf => by
                rcases Submodule.mem_map.mp hf with ⟨f', hf', rfl⟩
                refine ⟨(W_sub' j').toRepresentation (dualGL n g) f',
                  M'.apply_mem_toSubmodule (dualGL n g) hf', ?_⟩
                ext W
                dsimp only [hsub_equiv]
                exact (congrFun (hΦ_rep g f'.1) W).symm }
          invFun := fun M =>
            { toSubmodule := M.toSubmodule.comap (hsub_equiv j).toLinearMap
              apply_mem_toSubmodule := fun g' {f'} hf' => by
                let g := (dualGL n).symm g'
                have hg : dualGL n g = g' := (dualGL n).apply_symm_apply g'
                have hmem := M.apply_mem_toSubmodule g hf'
                have heq : hsub_equiv j ((W_sub' j').toRepresentation g' f') =
                    (W_sub j).toRepresentation g (hsub_equiv j f') := by
                  ext W
                  dsimp only [hsub_equiv]
                  have hval : grassmannRep F n k g (Φ f'.1) W =
                      Φ (grassmannRep F n k' (dualGL n g) f'.1) W :=
                    congrFun (hΦ_rep g f'.1) W
                  change Φ ((W_sub' j').toRepresentation g' f').1 W =
                    grassmannRep F n k g (Φ f'.1) W
                  rw [hval, hg]
                  rfl
                change hsub_equiv j ((W_sub' j').toRepresentation g' f') ∈ M.toSubmodule
                rwa [heq] }
          left_inv := fun M' => by
            ext x
            simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe,
              EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
          right_inv := fun M => by
            ext x
            simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
            exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy,
              fun hx => ⟨(hsub_equiv j).symm x, by simpa using hx, (hsub_equiv j).apply_symm_apply x⟩⟩
          map_rel_iff' := fun {M₁ M₂} => by
            change M₁.toSubmodule.map (hsub_equiv j).toLinearMap ≤
                M₂.toSubmodule.map (hsub_equiv j).toLinearMap ↔ M₁.toSubmodule ≤ M₂.toSubmodule
            exact Submodule.map_le_map_iff_of_injective (hsub_equiv j).injective _ _ }
      change IsSimpleOrder (Subrepresentation (W_sub j).toRepresentation)
      have hIrr_simp : IsSimpleOrder (Subrepresentation (W_sub' j').toRepresentation) := hIrr' j'
      have : Nontrivial (Subrepresentation (W_sub j).toRepresentation) :=
        ⟨⟨⊥, ⊤, fun hbot => by
          have h0 := congrArg hsub_order.symm hbot
          rw [OrderIso.map_bot, OrderIso.map_top] at h0
          exact IsSimpleOrder.bot_ne_top h0⟩⟩
      refine ⟨fun M => ?_⟩
      rcases hIrr_simp.eq_bot_or_eq_top (hsub_order.symm M) with h0 | h1
      · left
        simpa using congrArg hsub_order h0
      · right
        simpa using congrArg hsub_order h1
    have hIndep : iSupIndep (fun j => (W_sub j).toSubmodule) := by
      have hind1 : iSupIndep (fun j : Fin (min k (n - k) + 1) =>
          (W_sub' (j.cast (by rw [hmin1]))).toSubmodule) := by
        intro i
        have hi := hIndep' (i.cast (by rw [hmin1]))
        rw [disjoint_iff, eq_bot_iff] at hi ⊢
        rintro x ⟨hxi, hxsup⟩
        apply hi ⟨hxi, ?_⟩
        have hsub : (⨆ j : Fin (min k (n - k) + 1), ⨆ (_ : j ≠ i),
            (W_sub' (j.cast (by rw [hmin1]))).toSubmodule) ≤
            (⨆ j' : Fin (k' + 1), ⨆ (_ : j' ≠ i.cast (by rw [hmin1])),
            (W_sub' j').toSubmodule) := by
          refine iSup_le fun j => iSup_le fun hij => ?_
          have hne : j.cast (by rw [hmin1]) ≠ i.cast (by rw [hmin1]) := fun h =>
            hij (Fin.ext (by simpa using congrArg Fin.val h))
          exact le_iSup_of_le (j.cast (by rw [hmin1])) (le_iSup_of_le hne le_rfl)
        exact hsub hxsup
      exact LinearMap.iSupIndep_map Φ.toLinearMap Φ.injective hind1
    have hSpan : (⨆ j, (W_sub j).toSubmodule) = ⊤ := by
      have hsup1 : (⨆ j : Fin (min k (n - k) + 1), (W_sub' (j.cast (by rw [hmin1]))).toSubmodule) = ⊤ := by
        rw [← hSpan']
        apply le_antisymm
        · exact iSup_le fun j => le_iSup_of_le (j.cast (by rw [hmin1])) le_rfl
        · exact iSup_le fun j => le_iSup_of_le ⟨j.1, by rw [hmin1]; exact j.2⟩ le_rfl
      calc
        (⨆ j, (W_sub j).toSubmodule)
            = Submodule.map Φ.toLinearMap
                (⨆ j : Fin (min k (n - k) + 1), (W_sub' (j.cast (by rw [hmin1]))).toSubmodule) :=
                (Submodule.map_iSup Φ.toLinearMap _).symm
        _ = Submodule.map Φ.toLinearMap ⊤ := by rw [hsup1]
        _ = ⊤ := (Submodule.map_top Φ.toLinearMap).trans (LinearMap.range_eq_top.mpr Φ.surjective)
    have hNonIso : ∀ i j, i ≠ j →
        IsEmpty ((W_sub i).toRepresentation.Equiv (W_sub j).toRepresentation) := by
      intro i j hij
      let i' := i.cast (by rw [hmin1])
      let j' := j.cast (by rw [hmin1])
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
      refine ⟨fun e => (hNonIso' i' j' hij').false ?_⟩
      exact
        { toLinearEquiv := ((hsub_equiv i).trans e.toLinearEquiv).trans (hsub_equiv j).symm
          isIntertwining' := fun g' => by
            apply LinearMap.ext
            intro x
            let g := (dualGL n).symm g'
            have hg : dualGL n g = g' := (dualGL n).apply_symm_apply g'
            have hl : ∀ (m : Fin (min k (n - k) + 1)) (v : (W_sub' (m.cast (by rw [hmin1]))).toSubmodule),
                (hsub_equiv m) ((W_sub' (m.cast (by rw [hmin1]))).toRepresentation g' v) =
                  (W_sub m).toRepresentation g (hsub_equiv m v) := by
              intro m v
              ext W
              dsimp only [hsub_equiv]
              have hval : grassmannRep F n k g (Φ v.1) W =
                  Φ (grassmannRep F n k' (dualGL n g) v.1) W :=
                congrFun (hΦ_rep g v.1) W
              change Φ ((W_sub' (m.cast (by rw [hmin1]))).toRepresentation g' v).1 W =
                grassmannRep F n k g (Φ v.1) W
              rw [hval, hg]
              rfl
            have hr : ∀ (m : Fin (min k (n - k) + 1)) (v : (W_sub m).toSubmodule),
                (hsub_equiv m).symm ((W_sub m).toRepresentation g v) =
                  (W_sub' (m.cast (by rw [hmin1]))).toRepresentation g' ((hsub_equiv m).symm v) := by
              intro m v
              apply (hsub_equiv m).injective
              rw [(hsub_equiv m).apply_symm_apply, hl m _, (hsub_equiv m).apply_symm_apply]
            have hint := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g
              ((hsub_equiv i) x)
            change (hsub_equiv j).symm (e.toLinearEquiv (hsub_equiv i ((W_sub' i').toRepresentation g' x))) =
              (W_sub' j').toRepresentation g' ((hsub_equiv j).symm (e.toLinearEquiv (hsub_equiv i x)))
            rw [hl i x]
            change (hsub_equiv j).symm (e.toIntertwiningMap ((W_sub i).toRepresentation g (hsub_equiv i x))) = _
            rw [hint, hr j]
            rfl }
    have hSph_eq : ∀ j : Fin (min k (n - k) + 1),
        sphericalFun F n k W₀ j.1 = Φ (sphericalFun F n k' (orthGr hk W₀) j.1) := by
      intro j
      ext W
      exact sphericalFun_orth hk hgt W₀ W j.1
    have hMem : ∀ j : Fin (min k (n - k) + 1), sphericalFun F n k W₀ j.1 ∈ W_sub j := by
      intro j
      rw [hSph_eq j]
      exact ⟨sphericalFun F n k' (orthGr hk W₀) j.1, hMem' (j.cast (by rw [hmin1])), rfl⟩
    have hOne : ∀ j : Fin (min k (n - k) + 1), sphericalFun F n k W₀ j.1 W₀ = 1 := by
      intro j
      rw [hSph_eq j]
      exact hOne' (j.cast (by rw [hmin1]))
    have hPinv : ∀ j : Fin (min k (n - k) + 1), ∀ g ∈ stabilizerSubgroup W₀,
        grassmannRep F n k g (sphericalFun F n k W₀ j.1) = sphericalFun F n k W₀ j.1 := by
      intro j g hg
      have hg' : dualGL n g ∈ stabilizerSubgroup (orthGr hk W₀) := by
        change grAct (dualGL n g) (orthGr hk W₀) = orthGr hk W₀
        rw [← orthGr_grAct hk g W₀, hg]
      have hp : grassmannRep F n k' (dualGL n g) (sphericalFun F n k' (orthGr hk W₀) j.1) =
          sphericalFun F n k' (orthGr hk W₀) j.1 :=
        hPinv' (j.cast (by rw [hmin1])) (dualGL n g) hg'
      rw [hSph_eq j, hΦ_rep g, hp]
    have hUniq : ∀ j : Fin (min k (n - k) + 1), ∀ f ∈ W_sub j,
        (∀ g ∈ stabilizerSubgroup W₀, grassmannRep F n k g f = f) →
        f = f W₀ • sphericalFun F n k W₀ j.1 := by
      intro j f hfW hfP
      rcases Submodule.mem_map.mp hfW with ⟨f', hf'W, rfl⟩
      have hf'P : ∀ g' ∈ stabilizerSubgroup (orthGr hk W₀),
          grassmannRep F n k' g' f' = f' := by
        intro g' hg'
        let g := (dualGL n).symm g'
        have hg : dualGL n g = g' := (dualGL n).apply_symm_apply g'
        have hg_stab : g ∈ stabilizerSubgroup W₀ := by
          apply (orthGr hk).injective
          rw [orthGr_grAct hk g W₀, hg]
          exact hg'
        apply Φ.injective
        rw [← hg, ← hΦ_rep g f']
        exact hfP g hg_stab
      have huniq' := hUniq' (j.cast (by rw [hmin1])) f' hf'W hf'P
      have h_app : Φ f' = (Φ f') W₀ • Φ (sphericalFun F n k' (orthGr hk W₀) j.1) := by
        conv_lhs => rw [huniq']
        simp [Φ]
      simpa [← hSph_eq j] using h_app
    exact ⟨W_sub, hIrr, hIndep, hSpan, hNonIso, hMem, hOne, hPinv, hUniq⟩

end OMA.S_mo_511548

theorem OMA.solution : type_of% @OMA.S_mo_511548.main := OMA.S_mo_511548.result

