import OMAStatements.S_mo_490618

open OMA.S_mo_490618 Finset

namespace OMA.P_mo_490618

variable {n : ℕ} {K : Type*} [RCLike K]

def eps (K : Type*) [RCLike K] (i j : Fin n) : K := if j < i then -1 else 1

lemma sign_insert (i j : Fin n) {S : Finset (Fin n)} (hj : j ∉ S) :
    sign K i (insert j S) = eps K i j * sign K i S := prod_insert hj

lemma sign_erase (i : Fin n) {j : Fin n} {S : Finset (Fin n)} (hj : j ∈ S) :
    sign K i S = eps K i j * sign K i (S.erase j) := by
  conv_lhs => rw [← insert_erase hj]
  exact sign_insert i j (notMem_erase j S)

lemma sign_sq (i : Fin n) (S : Finset (Fin n)) : sign K i S * sign K i S = 1 := by
  unfold sign
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  split <;> simp_all

lemma sign_norm (i : Fin n) (S : Finset (Fin n)) : ‖sign K i S‖ = 1 := by
  rw [sign, norm_prod]
  apply prod_eq_one
  intro j _
  split <;> simp_all

lemma eps_flip {i j : Fin n} (h : i ≠ j) : eps K i j = -eps K j i := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [eps, h, not_lt_of_gt h]
  · simp [eps, h, not_lt_of_gt h]

lemma dd (ω : Series n K) : d (d ω) = 0 := by
  funext a S
  let f : Fin n → Fin n → K := fun i j =>
    if i = j then 0 else sign K i S * (a i : K) *
      (sign K j (S.erase i) * (a j : K) * ω a ((S.erase i).erase j))
  have expand (i : Fin n) :
      sign K i S * (a i : K) * d ω a (S.erase i) = ∑ j ∈ S, f i j := by
    rw [d, mul_sum]
    calc
      _ = ∑ j ∈ S.erase i, f i j := by
        apply sum_congr rfl
        intro j hj
        simp [f, (mem_erase.mp hj).1.symm]
      _ = _ := sum_subset (erase_subset _ _) (by
        intro j hj hji
        have : j = i := by by_contra h; exact hji (mem_erase.mpr ⟨h, hj⟩)
        simp [f, this])
  have flip (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) : f i j = -f j i := by
    by_cases he : i = j
    · simp [f, he]
    simp only [f, if_neg he, if_neg (Ne.symm he)]
    have heq : (S.erase i).erase j = (S.erase j).erase i := by
      ext k
      simp only [mem_erase]
      tauto
    rw [heq, sign_erase i hj, sign_erase j hi, eps_flip (K := K) he]
    ring
  change (∑ i ∈ S, _) = 0
  simp_rw [expand]
  have h : (∑ i ∈ S, ∑ j ∈ S, f i j) = -(∑ i ∈ S, ∑ j ∈ S, f i j) := by
    simp only [← sum_neg_distrib]
    rw [sum_comm (s := S) (t := S) (f := fun i j => -f i j)]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => flip i j hi hj
  linear_combination (1 / 2 : K) * h

lemma exists_coord {a : Index n} (ha : a ≠ 0) : ∃ i, a i ≠ 0 := by
  contrapose! ha
  exact funext ha

noncomputable def coord (a : Index n) (ha : a ≠ 0) : Fin n := Classical.choose (exists_coord ha)

lemma coord_ne (a : Index n) (ha : a ≠ 0) : (a (coord a ha) : K) ≠ 0 := by
  exact_mod_cast Classical.choose_spec (exists_coord ha)

noncomputable def contract (n : ℕ) (K : Type*) [RCLike K] :
    Series n K →ₗ[K] Series n K := by
  classical
  let F : Series n K → Series n K := fun ω a S =>
    if ha : a ≠ 0 then
      if coord a ha ∈ S then 0
      else (sign K (coord a ha) S / (a (coord a ha) : K)) * ω a (insert (coord a ha) S)
    else 0
  refine { toFun := F, map_add' := ?_, map_smul' := ?_ }
  · intro ω η
    funext a S
    by_cases ha : a ≠ 0
    · simp only [F, dif_pos ha, Pi.add_apply]
      split <;> simp [mul_add]
    · simp [F, not_ne_iff.mp ha]
  · intro c ω
    funext a S
    by_cases ha : a ≠ 0
    · simp only [F, dif_pos ha, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      split <;> simp [mul_left_comm]
    · simp [F, not_ne_iff.mp ha]

lemma dzero (ω : Series n K) (S : Finset (Fin n)) : d ω 0 S = 0 := by
  simp [d]

lemma resd (ω : Series n K) : residue (d ω) = 0 := by
  funext a S
  simp [residue, dzero]

lemma dres (ω : Series n K) : d (residue ω) = 0 := by
  funext a S
  by_cases ha : a = 0
  · subst a
    exact dzero _ _
  · simp [d, residue, ha]

lemma homotopy (ω : Series n K) : d (contract n K ω) + contract n K (d ω) =
    ω - residue ω := by
  classical
  funext a S
  by_cases ha : a = 0
  · subst a
    simp [dzero, contract, residue]
  have hn : a ≠ 0 := ha
  let j := coord a hn
  have hj : (a j : K) ≠ 0 := coord_ne a hn
  have hH (η : Series n K) (T : Finset (Fin n)) :
      contract n K η a T =
        if j ∈ T then 0 else (sign K j T / (a j : K)) * η a (insert j T) := by
    simp [contract, hn, j]
  change d (contract n K ω) a S + contract n K (d ω) a S = ω a S - residue ω a S
  rw [hH]
  simp only [residue, if_neg ha, sub_zero]
  by_cases h : j ∈ S
  · rw [if_pos h, add_zero, d, ← sum_erase_add _ _ h]
    have hz : (∑ i ∈ S.erase j, sign K i S * (a i : K) *
        contract n K ω a (S.erase i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [hH, if_pos (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, h⟩), mul_zero]
    rw [hz, zero_add, hH, if_neg (notMem_erase j S), insert_erase h, sign_erase j h]
    simp only [eps, lt_irrefl, if_false, one_mul]
    rw [show sign K j (S.erase j) * (a j : K) *
        (sign K j (S.erase j) / (a j : K) * ω a S) =
        (sign K j (S.erase j) * sign K j (S.erase j)) * ω a S by
      field_simp
      <;> ring, sign_sq, one_mul]
  · rw [if_neg h, d, d, sum_insert h, erase_insert h, mul_add, mul_sum,
      sign_insert j j h]
    simp only [eps, lt_irrefl, if_false, one_mul]
    rw [show sign K j S / (a j : K) * (sign K j S * (a j : K) * ω a S) =
        (sign K j S * sign K j S) * ω a S by field_simp <;> ring, sign_sq, one_mul]
    have hc : (∑ i ∈ S, sign K i S * (a i : K) * contract n K ω a (S.erase i)) =
        -(∑ i ∈ S, sign K j S / (a j : K) *
          (sign K i (insert j S) * (a i : K) * ω a ((insert j S).erase i))) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have hij : i ≠ j := fun e => h (e ▸ hi)
      rw [hH, if_neg (fun hh => h (mem_of_mem_erase hh)), erase_insert_of_ne (Ne.symm hij),
        sign_insert i j h, sign_erase j hi, eps_flip (K := K) hij]
      ring_nf
      rw [show eps K j i ^ 2 = 1 by unfold eps; split <;> simp]
      ring
    rw [hc]
    ring

lemma norm_cast_int (z : ℤ) : ‖(z : K)‖ = (z.natAbs : ℝ) := by
  rw [norm_intCast_eq_abs_mul_norm_one, norm_one, mul_one, Int.abs_eq_natAbs, Int.cast_natCast]

lemma contract_normal {r : ℝ} (hr : 1 ≤ r) {ω : Series n K} (hw : Normal r ω) :
    Normal r (contract n K ω) := by
  classical
  intro S
  apply (summable_sum (s := (univ : Finset (Fin n))) (f := fun j a =>
    ‖ω a (insert j S)‖ * r ^ weight a) (fun j _ => hw (insert j S))).of_nonneg_of_le
  · intro a
    positivity
  intro a
  change _ ≤ ∑ j : Fin n, ‖ω a (insert j S)‖ * r ^ weight a
  by_cases ha : a ≠ 0
  · simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, dif_pos ha]
    split
    · simp; positivity
    rename_i h
    let j := coord a ha
    have hj : 1 ≤ ‖(a j : K)‖ := by
      rw [norm_cast_int]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
        simpa [j, coord] using (Classical.choose_spec (exists_coord ha)))
    have hb : (1 : ℝ) / ‖(a j : K)‖ ≤ 1 :=
      (div_le_iff₀ (by linarith : 0 < ‖(a j : K)‖)).2 (by simpa using hj)
    simp only [norm_mul, norm_div, sign_norm]
    calc
      _ ≤ ‖ω a (insert j S)‖ * r ^ weight a := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hb (norm_nonneg (ω a (insert j S))))
          (pow_nonneg (by linarith : 0 ≤ r) (weight a))
      _ ≤ _ := single_le_sum (f := fun i => ‖ω a (insert i S)‖ * r ^ weight a)
        (fun i _ => by positivity) (mem_univ j)
  · simp [contract, not_ne_iff.mp ha] <;> positivity

lemma diff_analytic {U : Finset (Fin n)} {R : ℝ} {p : ℕ} {ω : Series n K}
    (hw : Analytic U R p ω) : Analytic U R (p+1) (d ω) := by
  classical
  constructor
  · intro a S hs
    obtain ⟨i, hi, h⟩ : ∃ i ∈ S, sign K i S * (a i : K) * ω a (S.erase i) ≠ 0 := by
      by_contra! hn
      exact hs (sum_eq_zero hn)
    obtain ⟨hc, hv⟩ := hw.1 _ _ (right_ne_zero_of_mul h)
    refine ⟨?_, fun j hj => ⟨(hv j hj).1, fun hjs => ?_⟩⟩
    · rw [card_erase_of_mem hi] at hc
      have := card_pos.mpr ⟨i, hi⟩
      omega
    · by_cases he : j = i
      · subst j
        intro hz
        simp [hz] at h
      · exact (hv j hj).2 (mem_erase.mpr ⟨he, hjs⟩)
  intro r hr hrR S
  let s := (r + R) / 2
  have hr0 : 0 < r := by linarith
  have hrs : r < s := by dsimp [s]; linarith
  have hq : 1 < s / r := (lt_div_iff₀ hr0).2 (by simpa using hrs)
  let c := s / r - 1
  have hc : 0 < c := sub_pos.mpr hq
  have bound (k : ℕ) : (k : ℝ) * r ^ k ≤ c⁻¹ * s ^ k := by
    have hb := one_add_mul_sub_le_pow (show -1 ≤ s / r by linarith) k
    have hm : (k : ℝ) * c ≤ (s / r) ^ k := by dsimp [c]; linarith
    have hh := mul_le_mul_of_nonneg_right hm (pow_nonneg hr0.le k)
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr0.ne')] at hh
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    convert hh using 1 <;> ring
  have hs := hw.2 s (by linarith) (by dsimp [s]; linarith)
  apply (summable_sum (s := S) (f := fun i a => c⁻¹ *
    (‖ω a (S.erase i)‖ * s ^ weight a)) (fun i _ => (hs (S.erase i)).mul_left _)).of_nonneg_of_le
  · intro a
    positivity
  intro a
  change ‖d ω a S‖ * r ^ weight a ≤ ∑ i ∈ S, _
  rw [d]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  simp only [norm_mul, sign_norm, one_mul, norm_cast_int]
  have hwgt : (a i).natAbs ≤ weight a :=
    single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  calc
    _ = ‖ω a (S.erase i)‖ * ((a i).natAbs * r ^ weight a) := by ring
    _ ≤ ‖ω a (S.erase i)‖ * ((weight a : ℝ) * r ^ weight a) := by gcongr
    _ ≤ ‖ω a (S.erase i)‖ * (c⁻¹ * s ^ weight a) :=
      mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)
    _ = _ := by ring

lemma contract_analytic {U : Finset (Fin n)} {R : ℝ} {p : ℕ} {ω : Series n K}
    (hw : Analytic U R p ω) : Analytic U R (p-1) (contract n K ω) := by
  classical
  refine ⟨?_, fun r hr hR => contract_normal hr (hw.2 r hr hR)⟩
  intro a S h
  by_cases ha : a ≠ 0
  · simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, dif_pos ha] at h
    split at h
    · exact (h rfl).elim
    rename_i hj
    obtain ⟨hcard, hv⟩ := hw.1 _ _ (right_ne_zero_of_mul h)
    rw [card_insert_of_notMem hj] at hcard
    exact ⟨by omega, fun i hi => ⟨(hv i hi).1, fun his => (hv i hi).2 (mem_insert_of_mem his)⟩⟩
  · simp [contract, ha] at h

lemma res_analytic {U : Finset (Fin n)} {R T : ℝ} {p : ℕ} {ω : Series n K}
    (hw : Analytic U R p ω) : Analytic U T p (residue ω) := by
  classical
  constructor
  · intro a S h
    by_cases ha : a = 0
    · subst a
      exact hw.1 _ _ (by simpa [residue] using h)
    · simp [residue, ha] at h
  · intro r _ _ S
    apply (hasSum_single (0 : Index n) (f := fun a => ‖residue ω a S‖ * r ^ weight a) ?_).summable
    intro a ha
    simp [residue, ha]

end OMA.P_mo_490618

open OMA.P_mo_490618

theorem OMA.solution : type_of% @OMA.S_mo_490618.main := by
  intro K _ n U
  refine ⟨?_, ?_, fun ω => ⟨dd ω, resd ω, dres ω⟩, contract n K, homotopy,
    fun _ _ hr hw => contract_normal hr hw, ?_⟩
  · intro ω η
    funext a S
    simp [d, mul_add, sum_add_distrib]
  · intro c ω
    funext a S
    simp [d, mul_sum, mul_left_comm, mul_comm, mul_assoc]
  intro R hR p ω
  have solve (h : d ω = 0) : d (contract n K ω) = ω - residue ω := by
    simpa [h] using homotopy ω
  refine ⟨fun hw => ⟨diff_analytic hw, contract_analytic hw,
    ⟨R+1, by linarith, res_analytic hw⟩, fun h => ⟨_, contract_analytic hw, solve h⟩⟩, ?_⟩
  rintro ⟨T, hT, hw⟩
  have shrink : ∀ {q : ℕ} {η : Series n K}, Analytic U T q η → Analytic U R q η :=
    fun h => ⟨h.1, fun r hr hrR => h.2 r hr (hrR.trans hT)⟩
  have hH : Dagger U R (p-1) (contract n K ω) := ⟨T, hT, contract_analytic hw⟩
  have exact_of (h : d ω = 0) (hr : residue ω = 0) : ExactIn (Dagger U R (p-1)) ω :=
    ⟨_, hH, by simpa [hr] using solve h⟩
  refine ⟨shrink hw, ⟨T, hT, diff_analytic hw⟩, hH, ⟨?_, ?_⟩, fun h => ⟨?_, exact_of h⟩⟩
  · rintro ⟨η, _, rfl⟩
    exact exact_of (dd η) (resd η)
  · rintro ⟨η, ⟨V, hV, hη⟩, he⟩
    exact ⟨η, ⟨hη.1, fun r hr hrR => hη.2 r hr (hrR.trans hV)⟩, he⟩
  · rintro ⟨η, _, rfl⟩
    exact resd η
