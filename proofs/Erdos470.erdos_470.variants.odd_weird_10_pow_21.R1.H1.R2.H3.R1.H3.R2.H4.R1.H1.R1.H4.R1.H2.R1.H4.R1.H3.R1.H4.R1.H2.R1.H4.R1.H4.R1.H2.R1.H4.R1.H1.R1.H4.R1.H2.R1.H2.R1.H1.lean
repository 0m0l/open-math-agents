import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1

open Finset

namespace Erdos470H1Proof

private def M_const : ℕ := 28773225

private def mBase : List ℕ := [1, 3, 5, 9, 13, 15, 25]

private def mRest : List ℕ :=
  [27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 975, 1053, 1093, 1755, 2025,
   2925, 3279, 5265, 5465, 8775, 9837, 14209, 16395, 26325, 27325, 29511, 42627, 49185, 71045,
   81975, 88533, 127881, 147555, 213135, 245925, 355225, 383643, 442665, 639405, 737775, 1065675,
   1150929, 1918215, 2213325, 3197025, 5754645, 9591075]

private def canMake : List ℕ → ℕ → Bool
  | [], x => x == 0
  | d :: ds, x => canMake ds x || (Nat.ble d x && canMake ds (x - d))

private lemma canMake_sound : ∀ (ds : List ℕ) {x : ℕ},
    ds.Nodup → canMake ds x = true → ∃ s ⊆ ds.toFinset, ∑ a ∈ s, a = x
  | [], x, _, h => by
    simp only [canMake, beq_iff_eq] at h
    subst h
    exact ⟨∅, empty_subset _, rfl⟩
  | d :: ds, x, hnd, h => by
    simp only [List.nodup_cons] at hnd
    simp only [canMake, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with h1 | ⟨hle, h2⟩
    · obtain ⟨s, hs, hsum⟩ := canMake_sound ds hnd.2 h1
      exact ⟨s, hs.trans (fun _ ha => List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp ha))), hsum⟩
    · obtain ⟨s, hs, hsum⟩ := canMake_sound ds hnd.2 h2
      have hds : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact List.mem_toFinset.mpr (List.mem_cons_self)
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hs ha)))
      · rw [sum_insert hds, hsum]
        omega

private lemma subsetSum_insert {A : Finset ℕ} {L U d : ℕ}
    (hcov : ∀ x, L ≤ x → x ≤ U → ∃ s ⊆ A, ∑ a ∈ s, a = x)
    (hdA : d ∉ A) (hd : L + d ≤ U + 1) :
    ∀ x, L ≤ x → x ≤ U + d → ∃ s ⊆ insert d A, ∑ a ∈ s, a = x := by
  intro x hxL hxU
  by_cases hle : x ≤ U
  · obtain ⟨s, hs, hsum⟩ := hcov x hxL hle
    exact ⟨s, hs.trans (subset_insert d A), hsum⟩
  · have hU : U + 1 ≤ x := Nat.lt_of_not_ge hle
    obtain ⟨s, hs, hsum⟩ := hcov (x - d) (by omega) (by omega)
    have hds : d ∉ s := fun hmem => hdA (hs hmem)
    refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
    rw [sum_insert hds, hsum]
    omega

private def listExtOk (L U : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => Nat.ble (L + d) (U + 1) && listExtOk L (U + d) ds

private lemma listExtOk_of_le_all : ∀ (ds : List ℕ) (L U : ℕ),
    (∀ d ∈ ds, L + d ≤ U + 1) → listExtOk L U ds = true
  | [], _, _, _ => rfl
  | d :: ds, L, U, hall => by
    have hd : L + d ≤ U + 1 := hall d List.mem_cons_self
    have hrest : listExtOk L (U + d) ds = true :=
      listExtOk_of_le_all ds L (U + d) fun y hy => by
        have := hall y (List.mem_cons_of_mem d hy)
        omega
    simp [listExtOk, hd, hrest]

private lemma subsetSum_append_list : ∀ (ds : List ℕ) (A : Finset ℕ) (L U : ℕ),
    (∀ x, L ≤ x → x ≤ U → ∃ s ⊆ A, ∑ a ∈ s, a = x) →
    ds.Nodup → Disjoint ds.toFinset A → listExtOk L U ds = true →
    ∀ x, L ≤ x → x ≤ U + ds.sum → ∃ s ⊆ A ∪ ds.toFinset, ∑ a ∈ s, a = x
  | [], A, L, U, hcov, _, _, _, x, hxL, hxU => by
    simp only [List.sum_nil, add_zero, List.toFinset_nil, union_empty] at hxU ⊢
    exact hcov x hxL hxU
  | d :: ds, A, L, U, hcov, hnd, hdisj, hok, x, hxL, hxU => by
    simp only [List.nodup_cons] at hnd
    simp only [List.toFinset_cons, disjoint_insert_left] at hdisj
    simp only [listExtOk, Bool.and_eq_true, Nat.ble_eq] at hok
    have hcov' := subsetSum_insert hcov hdisj.1 hok.1
    have hdisj' : Disjoint ds.toFinset (insert d A) := by
      rw [disjoint_insert_right]
      exact ⟨fun h => hnd.1 (List.mem_toFinset.mp h), hdisj.2⟩
    have hih := subsetSum_append_list ds (insert d A) L (U + d) hcov' hnd.2 hdisj' hok.2
      x hxL (by simpa [List.sum_cons, add_assoc] using hxU)
    obtain ⟨s, hs, hsum⟩ := hih
    refine ⟨s, hs.trans ?_, hsum⟩
    intro a ha
    simp only [List.toFinset_cons, mem_union, mem_insert, List.mem_toFinset] at ha ⊢
    tauto

private def nearBase (y : ℕ) : ℕ :=
  if y = 2 then 3 else if y = 7 then 8 else if y = 11 then 12 else y

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => Nat.blt a b && isStrictInc (b :: t)

private lemma pairwise_lt_of_isStrictInc : ∀ l : List ℕ, isStrictInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictInc, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := pairwise_lt_of_isStrictInc (b :: t) h.2
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp ih).1 x hx)

private lemma mAll_strictInc : isStrictInc (mBase ++ mRest) = true := rfl
private lemma mAll_pairwise : (mBase ++ mRest).Pairwise (· < ·) :=
  pairwise_lt_of_isStrictInc (mBase ++ mRest) mAll_strictInc
private lemma mAll_nodup : (mBase ++ mRest).Nodup :=
  mAll_pairwise.imp (fun h => h.ne)
private lemma mBase_nodup : mBase.Nodup :=
  (List.nodup_append.mp mAll_nodup).1
private lemma mRest_nodup : mRest.Nodup :=
  (List.nodup_append.mp mAll_nodup).2.1
private lemma mPropSet_exists :
    ∃ S : Finset ℕ, S = ⟨↑(mBase ++ mRest), Multiset.coe_nodup.mpr mAll_nodup⟩ :=
  ⟨_, rfl⟩
private noncomputable def mPropSet : Finset ℕ := Classical.choose mPropSet_exists
private lemma mPropSet_eq :
    mPropSet = ⟨↑(mBase ++ mRest), Multiset.coe_nodup.mpr mAll_nodup⟩ :=
  Classical.choose_spec mPropSet_exists
private lemma mBase_mRest_disjoint : Disjoint mRest.toFinset mBase.toFinset := by
  rw [disjoint_left]
  intro x hxR hxB
  exact (List.nodup_append.mp mAll_nodup).2.2 x (List.mem_toFinset.mp hxB) x (List.mem_toFinset.mp hxR) rfl
private lemma mAll_div : (mBase ++ mRest).all (fun d => (M_const % d == 0) && Nat.blt d M_const) = true := rfl
private lemma mBase_covers_aux : (List.range' 12 48).all (canMake mBase) = true := rfl
private lemma mBase_near_aux : (List.range' 1 11).all (fun y => canMake mBase (nearBase y)) = true := rfl
private lemma mRest_ext_ok : listExtOk 12 59 mRest = true := rfl
private lemma mRest_sum_eq : 59 + mRest.sum = 28677079 := rfl

private lemma mPropSet_mem_dvd {d : ℕ} (hd : d ∈ mPropSet) : d ∣ M_const ∧ d < M_const := by
  rw [mPropSet_eq] at hd
  have hd' : d ∈ mBase ++ mRest := Multiset.mem_coe.mp (show d ∈ (↑(mBase ++ mRest) : Multiset ℕ) from hd)
  have h := List.all_eq_true.mp mAll_div d hd'
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma mPropSet_covers : ∀ x, 12 ≤ x → x ≤ 28677079 → ∃ s ⊆ mPropSet, ∑ a ∈ s, a = x := by
  have hbase : ∀ x, 12 ≤ x → x ≤ 59 → ∃ s ⊆ mBase.toFinset, ∑ a ∈ s, a = x := by
    intro x hx1 hx2
    have hx : x ∈ List.range' 12 48 := List.mem_range'.mpr ⟨x - 12, by omega, by omega⟩
    exact canMake_sound mBase mBase_nodup (List.all_eq_true.mp mBase_covers_aux x hx)
  have h := subsetSum_append_list mRest mBase.toFinset 12 59 hbase mRest_nodup
    mBase_mRest_disjoint mRest_ext_ok
  rw [mRest_sum_eq] at h
  intro x hx1 hx2
  obtain ⟨s, hs, hsum⟩ := h x hx1 hx2
  refine ⟨s, hs.trans ?_, hsum⟩
  intro a ha
  simp only [mem_union, List.mem_toFinset] at ha
  rw [mPropSet_eq]
  change a ∈ (↑(mBase ++ mRest) : Multiset ℕ)
  exact Multiset.mem_coe.mpr (List.mem_append.mpr ha)

private lemma mPropSet_near : ∀ y, 1 ≤ y → y ≤ 28677079 →
    ∃ a, y ≤ a ∧ a ≤ min 28677079 (y + 1) ∧ ∃ s ⊆ mPropSet, ∑ d ∈ s, d = a := by
  intro y hy1 hy2
  by_cases h12 : 12 ≤ y
  · exact ⟨y, le_rfl, le_min hy2 (Nat.le_succ y), mPropSet_covers y h12 hy2⟩
  · have hy11 : y ≤ 11 := by omega
    have hy : y ∈ List.range' 1 11 := List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩
    have hcm := List.all_eq_true.mp mBase_near_aux y hy
    obtain ⟨s, hs, hsum⟩ := canMake_sound mBase mBase_nodup hcm
    refine ⟨nearBase y, ?_, ?_, s, hs.trans ?_, hsum⟩
    · simp only [nearBase]; split_ifs <;> omega
    · simp only [nearBase]; refine le_min ?_ ?_ <;> split_ifs <;> omega
    · intro a ha
      rw [mPropSet_eq]
      change a ∈ (↑(mBase ++ mRest) : Multiset ℕ)
      exact Multiset.mem_coe.mpr (List.mem_append_left mRest (List.mem_toFinset.mp ha))

private lemma coprime_mul_eq {M d₁ d₂ v₁ v₂ : ℕ} (hM : 0 < M)
    (hd₁ : d₁ ∣ M) (hd₂ : d₂ ∣ M) (hv₁ : M.Coprime v₁) (hv₂ : M.Coprime v₂)
    (heq : d₁ * v₁ = d₂ * v₂) : d₁ = d₂ ∧ v₁ = v₂ := by
  have h1 : d₁ ∣ d₂ := (hv₂.coprime_dvd_left hd₁).dvd_of_dvd_mul_right ⟨v₁, heq.symm⟩
  have h2 : d₂ ∣ d₁ := (hv₁.coprime_dvd_left hd₂).dvd_of_dvd_mul_right ⟨v₂, heq⟩
  have hd : d₁ = d₂ := Nat.dvd_antisymm h1 h2
  have hdpos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ hM
  exact ⟨hd, Nat.eq_of_mul_eq_mul_left hdpos (hd ▸ heq)⟩

private lemma phase1_step {B : Finset ℕ} {U v : ℕ}
    (hcov : ∀ x, 12 ≤ x → x ≤ U → ∃ s ⊆ B, ∑ a ∈ s, a = x)
    (hv : 0 < v) (hstep : 12 + 2 * v ≤ U + 1)
    (hdisj : Disjoint B (mPropSet.image (· * v))) :
    ∀ x, 12 ≤ x → x ≤ U + v * 28677079 →
      ∃ s ⊆ B ∪ mPropSet.image (· * v), ∑ a ∈ s, a = x := by
  intro x hxL hxU
  by_cases hle : x ≤ U
  · obtain ⟨s, hs, hsum⟩ := hcov x hxL hle
    exact ⟨s, hs.trans subset_union_left, hsum⟩
  · have hU : U + 1 ≤ x := Nat.lt_of_not_ge hle
    let q : ℕ := (x - U + v - 1) / v
    have hq1 : 1 ≤ q := by
      have h1 : v ≤ x - U + v - 1 := by omega
      calc 1 = v / v := (Nat.div_self hv).symm
        _ ≤ q := Nat.div_le_div_right h1
    have hq2 : q ≤ 28677079 := by
      have hdiff : x - U ≤ v * 28677079 := by omega
      have hmul : v * 28677079 + v = 28677080 * v := by ring
      have h1 : x - U + v - 1 < 28677080 * v := by omega
      have h2 : q < 28677080 := (Nat.div_lt_iff_lt_mul hv).mpr h1
      omega
    have hlo : x - U ≤ v * q := by
      have hlt := Nat.lt_mul_div_succ (x - U + v - 1) hv
      change x - U + v - 1 < v * (q + 1) at hlt
      rw [mul_add, mul_one] at hlt
      omega
    have hhi : v * q ≤ x - U + v - 1 := Nat.mul_div_le (x - U + v - 1) v
    obtain ⟨a, hqa, ha_ub, s2, hs2, hsum2⟩ := mPropSet_near q hq1 hq2
    have ha_q1 : a ≤ q + 1 := ha_ub.trans (min_le_right _ _)
    have hva_lo : x - U ≤ v * a := le_trans hlo (Nat.mul_le_mul_left v hqa)
    have hva_hi : v * a ≤ v * q + v := by
      calc v * a ≤ v * (q + 1) := Nat.mul_le_mul_left v ha_q1
        _ = v * q + v := by ring
    have hx_sub_L : 12 ≤ x - v * a := by omega
    have hx_sub_U : x - v * a ≤ U := by omega
    have hva_le_x : v * a ≤ x := by omega
    obtain ⟨s1, hs1, hsum1⟩ := hcov (x - v * a) hx_sub_L hx_sub_U
    have hdisj' : Disjoint s1 (s2.image (· * v)) :=
      hdisj.mono hs1 (image_subset_image hs2)
    refine ⟨s1 ∪ s2.image (· * v),
      union_subset (hs1.trans subset_union_left) ((image_subset_image hs2).trans subset_union_right),
      ?_⟩
    rw [sum_union hdisj', hsum1, sum_image (fun y₁ _ y₂ _ hy => Nat.eq_of_mul_eq_mul_right hv hy),
      ← sum_mul, hsum2, mul_comm a v]
    omega

private noncomputable def scaleSet (V : Finset ℕ) : Finset ℕ :=
  (mPropSet ×ˢ V).image (fun p => p.1 * p.2)

private lemma disjoint_scaleSet_image {V : Finset ℕ} {v : ℕ}
    (hV : ∀ w ∈ V, M_const.Coprime w) (hv : M_const.Coprime v) (hvV : v ∉ V) :
    Disjoint (scaleSet V) (mPropSet.image (· * v)) := by
  rw [disjoint_left]
  intro x hx1 hx2
  simp only [scaleSet, mem_image, mem_product] at hx1 hx2
  rcases hx1 with ⟨⟨d₁, w⟩, ⟨hd₁, hw⟩, rfl⟩
  rcases hx2 with ⟨d₂, hd₂, heq⟩
  have hM : 0 < M_const := by decide
  have h := (coprime_mul_eq hM (mPropSet_mem_dvd hd₁).1 (mPropSet_mem_dvd hd₂).1
    (hV w hw) hv heq.symm).2
  exact hvV (h ▸ hw)

private lemma scaleSet_insert {V : Finset ℕ} {v : ℕ} :
    scaleSet (insert v V) = scaleSet V ∪ mPropSet.image (· * v) := by
  ext x
  simp only [scaleSet, mem_union, mem_image, mem_product, mem_insert]
  constructor
  · rintro ⟨⟨d, w⟩, ⟨hd, rfl | hw⟩, rfl⟩
    · exact Or.inr ⟨d, hd, rfl⟩
    · exact Or.inl ⟨⟨d, w⟩, ⟨hd, hw⟩, rfl⟩
  · rintro (⟨⟨d, w⟩, ⟨hd, hw⟩, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact ⟨⟨d, w⟩, ⟨hd, Or.inr hw⟩, rfl⟩
    · exact ⟨⟨d, v⟩, ⟨hd, Or.inl rfl⟩, rfl⟩

private lemma phase1_batch : ∀ (ds : List ℕ) (V : Finset ℕ) (U : ℕ),
    (∀ x, 12 ≤ x → x ≤ U → ∃ s ⊆ scaleSet V, ∑ a ∈ s, a = x) →
    ds.Nodup → (∀ v ∈ ds, v ∉ V) → (∀ w ∈ V, M_const.Coprime w) →
    (∀ v ∈ ds, M_const.Coprime v) → (∀ v ∈ ds, 0 < v) →
    (∀ v ∈ ds, 12 + 2 * v ≤ U + 1) →
    ∀ x, 12 ≤ x → x ≤ U + ds.sum * 28677079 →
      ∃ s ⊆ scaleSet (V ∪ ds.toFinset), ∑ a ∈ s, a = x
  | [], V, U, hcov, _, _, _, _, _, _, x, hxL, hxU => by
    simp only [List.sum_nil, zero_mul, add_zero, List.toFinset_nil, union_empty] at hxU ⊢
    exact hcov x hxL hxU
  | v :: ds, V, U, hcov, hnd, hnotin, hV, hcop, hpos, hle, x, hxL, hxU => by
    simp only [List.nodup_cons] at hnd
    have hv_notin : v ∉ V := hnotin v List.mem_cons_self
    have hv_cop : M_const.Coprime v := hcop v List.mem_cons_self
    have hv_pos : 0 < v := hpos v List.mem_cons_self
    have hv_le : 12 + 2 * v ≤ U + 1 := hle v List.mem_cons_self
    have hdisj := disjoint_scaleSet_image hV hv_cop hv_notin
    have hcov' := phase1_step hcov hv_pos hv_le hdisj
    rw [← scaleSet_insert] at hcov'
    have hih := phase1_batch ds (insert v V) (U + v * 28677079) hcov' hnd.2
      (fun w hw => by
        rw [mem_insert]
        rintro (rfl | hwV)
        · exact hnd.1 hw
        · exact hnotin w (List.mem_cons_of_mem v hw) hwV)
      (fun w hw => by
        rcases mem_insert.mp hw with rfl | hwV
        · exact hv_cop
        · exact hV w hwV)
      (fun w hw => hcop w (List.mem_cons_of_mem v hw))
      (fun w hw => hpos w (List.mem_cons_of_mem v hw))
      (fun w hw => by
        have := hle w (List.mem_cons_of_mem v hw)
        omega)
      x hxL (by
        simp only [List.sum_cons, add_mul] at hxU
        omega)
    obtain ⟨s, hs, hsum⟩ := hih
    refine ⟨s, hs.trans ?_, hsum⟩
    have hsub : insert v V ∪ ds.toFinset = V ∪ (v :: ds).toFinset := by
      ext y
      simp only [mem_union, mem_insert, List.toFinset_cons]
      tauto
    rw [hsub]

private def maskVal (q₁ q₂ q₃ q₄ : ℕ) (b : Bool × Bool × Bool × Bool) : ℕ :=
  (if b.1 then q₁ else 1) * (if b.2.1 then q₂ else 1) *
    (if b.2.2.1 then q₃ else 1) * (if b.2.2.2 then q₄ else 1)

private def maskList : List (Bool × Bool × Bool × Bool) :=
  [ (false, false, false, false),
    (true, false, false, false),
    (false, true, false, false),
    (false, false, true, false),
    (false, false, false, true),
    (true, true, false, false),
    (true, false, true, false),
    (true, false, false, true),
    (false, true, true, false),
    (false, true, false, true),
    (false, false, true, true),
    (true, true, true, false),
    (true, true, false, true),
    (true, false, true, true),
    (false, true, true, true) ]

private lemma maskList_nodup : maskList.Nodup := by decide

private lemma prime_dvd_cond {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (b : Bool) :
    p ∣ (if b then q else 1) ↔ False := by
  cases b
  · simp [hp.ne_one]
  · simp only [↓reduceIte, iff_false]
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)

private lemma maskVal_dvd_q1 {q₁ q₂ q₃ q₄ : ℕ}
    (hp₁ : q₁.Prime) (hp₂ : q₂.Prime) (hp₃ : q₃.Prime) (hp₄ : q₄.Prime)
    (h₁₂ : q₁ < q₂) (h₂₃ : q₂ < q₃) (h₃₄ : q₃ < q₄)
    (b : Bool × Bool × Bool × Bool) :
    q₁ ∣ maskVal q₁ q₂ q₃ q₄ b ↔ b.1 = true := by
  unfold maskVal
  rw [hp₁.dvd_mul, hp₁.dvd_mul, hp₁.dvd_mul]
  rw [prime_dvd_cond hp₁ hp₂ h₁₂.ne, prime_dvd_cond hp₁ hp₃ (h₁₂.trans h₂₃).ne,
    prime_dvd_cond hp₁ hp₄ ((h₁₂.trans h₂₃).trans h₃₄).ne]
  cases b.1 <;> simp [hp₁.ne_one]

private lemma maskVal_dvd_q2 {q₁ q₂ q₃ q₄ : ℕ}
    (hp₁ : q₁.Prime) (hp₂ : q₂.Prime) (hp₃ : q₃.Prime) (hp₄ : q₄.Prime)
    (h₁₂ : q₁ < q₂) (h₂₃ : q₂ < q₃) (h₃₄ : q₃ < q₄)
    (b : Bool × Bool × Bool × Bool) :
    q₂ ∣ maskVal q₁ q₂ q₃ q₄ b ↔ b.2.1 = true := by
  unfold maskVal
  rw [hp₂.dvd_mul, hp₂.dvd_mul, hp₂.dvd_mul]
  rw [prime_dvd_cond hp₂ hp₁ h₁₂.ne.symm, prime_dvd_cond hp₂ hp₃ h₂₃.ne,
    prime_dvd_cond hp₂ hp₄ (h₂₃.trans h₃₄).ne]
  cases b.2.1 <;> simp [hp₂.ne_one]

private lemma maskVal_dvd_q3 {q₁ q₂ q₃ q₄ : ℕ}
    (hp₁ : q₁.Prime) (hp₂ : q₂.Prime) (hp₃ : q₃.Prime) (hp₄ : q₄.Prime)
    (h₁₂ : q₁ < q₂) (h₂₃ : q₂ < q₃) (h₃₄ : q₃ < q₄)
    (b : Bool × Bool × Bool × Bool) :
    q₃ ∣ maskVal q₁ q₂ q₃ q₄ b ↔ b.2.2.1 = true := by
  unfold maskVal
  rw [hp₃.dvd_mul, hp₃.dvd_mul, hp₃.dvd_mul]
  rw [prime_dvd_cond hp₃ hp₁ (h₁₂.trans h₂₃).ne.symm, prime_dvd_cond hp₃ hp₂ h₂₃.ne.symm,
    prime_dvd_cond hp₃ hp₄ h₃₄.ne]
  cases b.2.2.1 <;> simp [hp₃.ne_one]

private lemma maskVal_dvd_q4 {q₁ q₂ q₃ q₄ : ℕ}
    (hp₁ : q₁.Prime) (hp₂ : q₂.Prime) (hp₃ : q₃.Prime) (hp₄ : q₄.Prime)
    (h₁₂ : q₁ < q₂) (h₂₃ : q₂ < q₃) (h₃₄ : q₃ < q₄)
    (b : Bool × Bool × Bool × Bool) :
    q₄ ∣ maskVal q₁ q₂ q₃ q₄ b ↔ b.2.2.2 = true := by
  unfold maskVal
  rw [hp₄.dvd_mul, hp₄.dvd_mul, hp₄.dvd_mul]
  rw [prime_dvd_cond hp₄ hp₁ ((h₁₂.trans h₂₃).trans h₃₄).ne.symm,
    prime_dvd_cond hp₄ hp₂ (h₂₃.trans h₃₄).ne.symm, prime_dvd_cond hp₄ hp₃ h₃₄.ne.symm]
  cases b.2.2.2 <;> simp [hp₄.ne_one]

private lemma maskVal_inj {q₁ q₂ q₃ q₄ : ℕ}
    (hp₁ : q₁.Prime) (hp₂ : q₂.Prime) (hp₃ : q₃.Prime) (hp₄ : q₄.Prime)
    (h₁₂ : q₁ < q₂) (h₂₃ : q₂ < q₃) (h₃₄ : q₃ < q₄) :
    Function.Injective (maskVal q₁ q₂ q₃ q₄) := by
  intro b c hbc
  have hb1 : b.1 = c.1 := Bool.eq_iff_iff.mpr <| by
    rw [← maskVal_dvd_q1 hp₁ hp₂ hp₃ hp₄ h₁₂ h₂₃ h₃₄ b,
      ← maskVal_dvd_q1 hp₁ hp₂ hp₃ hp₄ h₁₂ h₂₃ h₃₄ c, hbc]
  have hb2 : b.2.1 = c.2.1 := Bool.eq_iff_iff.mpr <| by
    rw [← maskVal_dvd_q2 hp₁ hp₂ hp₃ hp₄ h₁₂ h₂₃ h₃₄ b,
      ← maskVal_dvd_q2 hp₁ hp₂ hp₃ hp₄ h₁₂ h₂₃ h₃₄ c, hbc]
  have hb3 : b.2.2.1 = c.2.2.1 := Bool.eq_iff_iff.mpr <| by
    rw [← maskVal_dvd_q3 hp₁ hp₂ hp₃ hp₄ h₁₂ h₂₃ h₃₄ b,
      ← maskVal_dvd_q3 hp₁ hp₂ hp₃ hp₄ h₁₂ h₂₃ h₃₄ c, hbc]
  have hb4 : b.2.2.2 = c.2.2.2 := Bool.eq_iff_iff.mpr <| by
    rw [← maskVal_dvd_q4 hp₁ hp₂ hp₃ hp₄ h₁₂ h₂₃ h₃₄ b,
      ← maskVal_dvd_q4 hp₁ hp₂ hp₃ hp₄ h₁₂ h₂₃ h₃₄ c, hbc]
  rcases b with ⟨b1, b2, b3, b4⟩
  rcases c with ⟨c1, c2, c3, c4⟩
  simp only at hb1 hb2 hb3 hb4
  subst hb1; subst hb2; subst hb3; subst hb4
  rfl

private lemma pseudoperfect_of_excess_subsetSum {n : ℕ} (hn : 0 < n) (hab : n.Abundant)
    (hs : ∃ s ⊆ n.properDivisors, ∑ d ∈ s, d = (∑ d ∈ n.properDivisors, d) - n) :
    n.Pseudoperfect := by
  obtain ⟨s, hsub, hsum⟩ := hs
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have hadd := sum_sdiff (f := fun d : ℕ => d) hsub
  have hab' : n < ∑ d ∈ n.properDivisors, d := hab
  omega

private lemma coprime_M_of_prime_gt {q : ℕ} (hq : q.Prime) (hgt : 1093 < q) : M_const.Coprime q := by
  have hM : M_const = 3 ^ 4 * 5 ^ 2 * 13 * 1093 := by norm_num [M_const]
  rw [hM]
  have h3 : Nat.Coprime (3 ^ 4) q :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (fun hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd
      omega)).pow_left 4
  have h5 : Nat.Coprime (5 ^ 2) q :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (fun hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd
      omega)).pow_left 2
  have h13 : Nat.Coprime 13 q :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (fun hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd
      omega)
  have h1093 : Nat.Coprime 1093 q :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (fun hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd
      omega)
  exact ((h3.mul_left h5).mul_left h13).mul_left h1093

private lemma sigma_M_const : ArithmeticFunction.sigma 1 M_const = 57450316 := by
  have hM : M_const = 3 ^ 4 * 5 ^ 2 * 13 * 1093 := by norm_num [M_const]
  rw [hM]
  have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have h1 : Nat.Coprime (3 ^ 4) (5 ^ 2) := by norm_num
  have h2 : Nat.Coprime (3 ^ 4 * 5 ^ 2) 13 := by norm_num
  have h3 : Nat.Coprime (3 ^ 4 * 5 ^ 2 * 13) 1093 := by norm_num
  rw [hmul.map_mul_of_coprime h3, hmul.map_mul_of_coprime h2, hmul.map_mul_of_coprime h1]
  have s3 : ArithmeticFunction.sigma 1 (3 ^ 4) = 121 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp [Finset.sum_range_succ]
  have s5 : ArithmeticFunction.sigma 1 (5 ^ 2) = 31 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp [Finset.sum_range_succ]
  have s13 : ArithmeticFunction.sigma 1 13 = 14 := by
    simpa [Finset.sum_range_succ] using
      ArithmeticFunction.sigma_one_apply_prime_pow (p := 13) (i := 1) (by norm_num)
  have s1093 : ArithmeticFunction.sigma 1 1093 = 1094 := by
    simpa [Finset.sum_range_succ] using
      ArithmeticFunction.sigma_one_apply_prime_pow (p := 1093) (i := 1) (by norm_num)
  rw [s3, s5, s13, s1093]
  norm_num

private lemma phase1_batch_V (ds : List ℕ) {V V' : Finset ℕ} {U : ℕ}
    (hcov : ∀ x, 12 ≤ x → x ≤ U → ∃ s ⊆ scaleSet V, ∑ a ∈ s, a = x)
    (hV : V ∪ ds.toFinset = V')
    (hnd : ds.Nodup) (hnotin : ∀ v ∈ ds, v ∉ V) (hVcop : ∀ w ∈ V, M_const.Coprime w)
    (hcop : ∀ v ∈ ds, M_const.Coprime v) (hpos : ∀ v ∈ ds, 0 < v)
    (hle : ∀ v ∈ ds, 12 + 2 * v ≤ U + 1) :
    ∀ x, 12 ≤ x → x ≤ U + ds.sum * 28677079 → ∃ s ⊆ scaleSet V', ∑ a ∈ s, a = x := by
  subst hV
  exact phase1_batch ds V U hcov hnd hnotin hVcop hcop hpos hle

private lemma weird_hvs_props {q1 q2 q3 q4 K : ℕ}
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hq1_1097 : 1097 ≤ q1) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (hK : K = q1 * q2 * q3 * q4)
    (hc1 : M_const.Coprime q1) (hc2 : M_const.Coprime q2)
    (hc3 : M_const.Coprime q3) (hc4 : M_const.Coprime q4) :
    ∀ v ∈ maskList.map (maskVal q1 q2 q3 q4), v ∣ K ∧ v < K ∧ M_const.Coprime v := by
  have hq1_pos : 0 < q1 := hq1_p.pos
  have hq2_pos : 0 < q2 := hq2_p.pos
  have hq3_pos : 0 < q3 := hq3_p.pos
  have hq4_pos : 0 < q4 := hq4_p.pos
  have hlt_q1 : 1 < q1 := by omega
  have hlt_q2 : 1 < q2 := by omega
  have hlt_q3 : 1 < q3 := by omega
  have hlt_q4 : 1 < q4 := by omega
  have h1m : ∀ {a b : ℕ}, 1 < a → 1 < b → 1 < a * b := fun {a b} ha hb =>
    calc 1 < a := ha
      _ = a * 1 := (mul_one a).symm
      _ ≤ a * b := Nat.mul_le_mul_left a (by omega)
  have h1K : 1 < K := by
    rw [hK]
    exact h1m (h1m (h1m hlt_q1 hlt_q2) hlt_q3) hlt_q4
  have hmul_lt : ∀ {a b : ℕ}, 0 < a → 1 < b → a < a * b := fun ha hb =>
    lt_mul_of_one_lt_right ha hb
  have hvs_eq : maskList.map (maskVal q1 q2 q3 q4) =
      [1, q1, q2, q3, q4, q1 * q2, q1 * q3, q1 * q4, q2 * q3, q2 * q4, q3 * q4,
       q1 * q2 * q3, q1 * q2 * q4, q1 * q3 * q4, q2 * q3 * q4] := by
    simp [maskList, maskVal, mul_assoc]
  intro v hv
  rw [hvs_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact ⟨one_dvd _, h1K, Nat.coprime_one_right _⟩
  · exact ⟨⟨q2 * q3 * q4, by rw [hK]; ring⟩,
      by rw [show K = q1 * (q2 * q3 * q4) by rw [hK]; ring];
         exact hmul_lt hq1_pos (h1m (h1m hlt_q2 hlt_q3) hlt_q4), hc1⟩
  · exact ⟨⟨q1 * q3 * q4, by rw [hK]; ring⟩,
      by rw [show K = q2 * (q1 * q3 * q4) by rw [hK]; ring];
         exact hmul_lt hq2_pos (h1m (h1m hlt_q1 hlt_q3) hlt_q4), hc2⟩
  · exact ⟨⟨q1 * q2 * q4, by rw [hK]; ring⟩,
      by rw [show K = q3 * (q1 * q2 * q4) by rw [hK]; ring];
         exact hmul_lt hq3_pos (h1m (h1m hlt_q1 hlt_q2) hlt_q4), hc3⟩
  · exact ⟨⟨q1 * q2 * q3, by rw [hK]; ring⟩,
      by rw [show K = q4 * (q1 * q2 * q3) by rw [hK]; ring];
         exact hmul_lt hq4_pos (h1m (h1m hlt_q1 hlt_q2) hlt_q3), hc4⟩
  · exact ⟨⟨q3 * q4, by rw [hK]; ring⟩,
      by rw [show K = (q1 * q2) * (q3 * q4) by rw [hK]; ring];
         exact hmul_lt (Nat.mul_pos hq1_pos hq2_pos) (h1m hlt_q3 hlt_q4), hc1.mul_right hc2⟩
  · exact ⟨⟨q2 * q4, by rw [hK]; ring⟩,
      by rw [show K = (q1 * q3) * (q2 * q4) by rw [hK]; ring];
         exact hmul_lt (Nat.mul_pos hq1_pos hq3_pos) (h1m hlt_q2 hlt_q4), hc1.mul_right hc3⟩
  · exact ⟨⟨q2 * q3, by rw [hK]; ring⟩,
      by rw [show K = (q1 * q4) * (q2 * q3) by rw [hK]; ring];
         exact hmul_lt (Nat.mul_pos hq1_pos hq4_pos) (h1m hlt_q2 hlt_q3), hc1.mul_right hc4⟩
  · exact ⟨⟨q1 * q4, by rw [hK]; ring⟩,
      by rw [show K = (q2 * q3) * (q1 * q4) by rw [hK]; ring];
         exact hmul_lt (Nat.mul_pos hq2_pos hq3_pos) (h1m hlt_q1 hlt_q4), hc2.mul_right hc3⟩
  · exact ⟨⟨q1 * q3, by rw [hK]; ring⟩,
      by rw [show K = (q2 * q4) * (q1 * q3) by rw [hK]; ring];
         exact hmul_lt (Nat.mul_pos hq2_pos hq4_pos) (h1m hlt_q1 hlt_q3), hc2.mul_right hc4⟩
  · exact ⟨⟨q1 * q2, by rw [hK]; ring⟩,
      by rw [show K = (q3 * q4) * (q1 * q2) by rw [hK]; ring];
         exact hmul_lt (Nat.mul_pos hq3_pos hq4_pos) (h1m hlt_q1 hlt_q2), hc3.mul_right hc4⟩
  · exact ⟨⟨q4, hK⟩,
      by rw [hK]; exact hmul_lt (Nat.mul_pos (Nat.mul_pos hq1_pos hq2_pos) hq3_pos) hlt_q4,
      (hc1.mul_right hc2).mul_right hc3⟩
  · exact ⟨⟨q3, by rw [hK]; ring⟩,
      by rw [show K = (q1 * q2 * q4) * q3 by rw [hK]; ring];
         exact hmul_lt (Nat.mul_pos (Nat.mul_pos hq1_pos hq2_pos) hq4_pos) hlt_q3,
      (hc1.mul_right hc2).mul_right hc4⟩
  · exact ⟨⟨q2, by rw [hK]; ring⟩,
      by rw [show K = (q1 * q3 * q4) * q2 by rw [hK]; ring];
         exact hmul_lt (Nat.mul_pos (Nat.mul_pos hq1_pos hq3_pos) hq4_pos) hlt_q2,
      (hc1.mul_right hc3).mul_right hc4⟩
  · exact ⟨⟨q1, by rw [hK]; ring⟩,
      by rw [show K = (q2 * q3 * q4) * q1 by rw [hK]; ring];
         exact hmul_lt (Nat.mul_pos (Nat.mul_pos hq2_pos hq3_pos) hq4_pos) hlt_q1,
      (hc2.mul_right hc3).mul_right hc4⟩

private lemma weird_phase1_cov {q1 q2 q3 q4 K : ℕ}
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hq1_1097 : 1097 ≤ q1) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (hq4_ub : q4 ≤ 26183)
    (hK : K = q1 * q2 * q3 * q4)
    (L1 L2 L3 : List ℕ)
    (hL1_eq : L1 = [q1, q2, q3, q4])
    (hL2_eq : L2 = [q1 * q2, q1 * q3, q1 * q4, q2 * q3, q2 * q4, q3 * q4])
    (hL3_eq : L3 = [q1 * q2 * q3, q1 * q2 * q4, q1 * q3 * q4, q2 * q3 * q4])
    (hnd : (([1] ++ L1 ++ L2) ++ L3).Nodup)
    (h1cop : ∀ v ∈ ([1] ++ L1 ++ L2) ++ L3, M_const.Coprime v)
    (h1dvd : ∀ v ∈ ([1] ++ L1 ++ L2) ++ L3, v ∣ K) :
    ∀ x, 12 ≤ x → x ≤ 28677079 + L1.sum * 28677079 + L2.sum * 28677079 + L3.sum * 28677079 →
      ∃ s ⊆ scaleSet (([1] ++ L1 ++ L2) ++ L3).toFinset, ∑ a ∈ s, a = x := by
  have hq1_pos : 0 < q1 := hq1_p.pos
  have hq2_pos : 0 < q2 := hq2_p.pos
  have hq3_pos : 0 < q3 := hq3_p.pos
  have hq4_pos : 0 < q4 := hq4_p.pos
  have hk_pos : 0 < K := by
    rw [hK]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1_pos hq2_pos) hq3_pos) hq4_pos
  have hstep_mul : ∀ w p, 1 ≤ w → p ≤ 26183 → 12 + 2 * (w * p) ≤ 28677079 * w + 1 := by
    intro w p hw hp
    have hwp : w * p ≤ 26183 * w := (Nat.mul_le_mul_left w hp).trans (le_of_eq (mul_comm w 26183))
    omega
  have hnd12_3 := List.nodup_append.mp hnd
  have hnd1_2 := List.nodup_append.mp hnd12_3.1
  have hnd01 := List.nodup_cons.mp hnd1_2.1
  have hL1_sub : ∀ v ∈ L1, v ∈ ([1] ++ L1 ++ L2) ++ L3 := fun v hv =>
    List.mem_append_left L3 (List.mem_append_left L2 (List.mem_append_right [1] hv))
  have h1L1_sub : ∀ w ∈ ([1] ++ L1).toFinset, w ∈ ([1] ++ L1 ++ L2) ++ L3 := fun w hw =>
    List.mem_append_left L3 (List.mem_append_left L2 (List.mem_toFinset.mp hw))
  have hL2_sub : ∀ v ∈ L2, v ∈ ([1] ++ L1 ++ L2) ++ L3 := fun v hv =>
    List.mem_append_left L3 (List.mem_append_right ([1] ++ L1) hv)
  have h1L12_sub : ∀ w ∈ ([1] ++ L1 ++ L2).toFinset, w ∈ ([1] ++ L1 ++ L2) ++ L3 := fun w hw =>
    List.mem_append_left L3 (List.mem_toFinset.mp hw)
  have hL3_sub : ∀ v ∈ L3, v ∈ ([1] ++ L1 ++ L2) ++ L3 := fun v hv =>
    List.mem_append_right ([1] ++ L1 ++ L2) hv
  have h0_cov : ∀ x, 12 ≤ x → x ≤ 28677079 →
      ∃ s ⊆ scaleSet ({1} : Finset ℕ), ∑ a ∈ s, a = x := by
    intro x hx1 hx2
    obtain ⟨s, hs, hsum⟩ := mPropSet_covers x hx1 hx2
    refine ⟨s, hs.trans ?_, hsum⟩
    intro a ha
    simp only [scaleSet, mem_image, mem_product, mem_singleton]
    exact ⟨⟨a, 1⟩, ⟨ha, rfl⟩, mul_one a⟩
  have h1_set : ({1} : Finset ℕ) ∪ L1.toFinset = ([1] ++ L1).toFinset := by
    simp
  have h1_cov := phase1_batch_V L1 h0_cov h1_set
    hnd01.2
    (fun v hv => by
      rw [mem_singleton]
      rintro rfl
      exact hnd01.1 hv)
    (fun w hw => by rw [mem_singleton.mp hw]; exact Nat.coprime_one_right _)
    (fun v hv => h1cop v (hL1_sub v hv))
    (fun v hv => Nat.pos_of_dvd_of_pos (h1dvd v (hL1_sub v hv)) hk_pos)
    (fun v hv => by
      rw [hL1_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h | h | h <;> rw [h] <;> omega)
  have h2_set : ([1] ++ L1).toFinset ∪ L2.toFinset = ([1] ++ L1 ++ L2).toFinset :=
    List.toFinset_append.symm
  have h2_cov := phase1_batch_V L2 h1_cov h2_set
    hnd1_2.2.1
    (fun v hv => by
      rw [List.mem_toFinset]
      intro hv1
      exact hnd1_2.2.2 v hv1 v hv rfl)
    (fun w hw => h1cop w (h1L1_sub w hw))
    (fun v hv => h1cop v (hL2_sub v hv))
    (fun v hv => Nat.pos_of_dvd_of_pos (h1dvd v (hL2_sub v hv)) hk_pos)
    (fun v hv => by
      have hL1 : L1.sum = q1 + q2 + q3 + q4 := by rw [hL1_eq]; simp [add_assoc]
      rw [hL1]
      simp only [add_mul]
      rw [hL2_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h | h | h | h | h <;> rw [h]
      · have := hstep_mul q1 q2 (by omega) (by omega); omega
      · have := hstep_mul q1 q3 (by omega) (by omega); omega
      · have := hstep_mul q1 q4 (by omega) (by omega); omega
      · have := hstep_mul q2 q3 (by omega) (by omega); omega
      · have := hstep_mul q2 q4 (by omega) (by omega); omega
      · have := hstep_mul q3 q4 (by omega) (by omega); omega)
  have h3_set : ([1] ++ L1 ++ L2).toFinset ∪ L3.toFinset = (([1] ++ L1 ++ L2) ++ L3).toFinset :=
    List.toFinset_append.symm
  have h3_cov := phase1_batch_V L3 h2_cov h3_set
    hnd12_3.2.1
    (fun v hv => by
      rw [List.mem_toFinset]
      intro hv12
      exact hnd12_3.2.2 v hv12 v hv rfl)
    (fun w hw => h1cop w (h1L12_sub w hw))
    (fun v hv => h1cop v (hL3_sub v hv))
    (fun v hv => Nat.pos_of_dvd_of_pos (h1dvd v (hL3_sub v hv)) hk_pos)
    (fun v hv => by
      have hL1 : L1.sum = q1 + q2 + q3 + q4 := by rw [hL1_eq]; simp [add_assoc]
      have hL2 : L2.sum = q1 * q2 + q1 * q3 + q1 * q4 + q2 * q3 + q2 * q4 + q3 * q4 := by
        rw [hL2_eq]; simp [add_assoc]
      rw [hL1, hL2]
      simp only [add_mul]
      rw [hL3_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h | h | h <;> rw [h]
      · have := hstep_mul (q1 * q2) q3 (Nat.mul_pos hq1_pos hq2_pos) (by omega); omega
      · have := hstep_mul (q1 * q2) q4 (Nat.mul_pos hq1_pos hq2_pos) (by omega); omega
      · have := hstep_mul (q1 * q3) q4 (Nat.mul_pos hq1_pos hq3_pos) (by omega); omega
      · have := hstep_mul (q2 * q3) q4 (Nat.mul_pos hq2_pos hq3_pos) (by omega); omega)
  exact h3_cov

private lemma list_sum_map_mul_left (c : ℕ) : ∀ l : List ℕ, (l.map (c * ·)).sum = c * l.sum
  | [] => (mul_zero c).symm
  | a :: t => by simp [List.map_cons, List.sum_cons, list_sum_map_mul_left c t, mul_add]

private lemma weird_ms_ok {q1 q2 q3 q4 : ℕ}
    (hq1_1097 : 1097 ≤ q1) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (hq4_ub : q4 ≤ 26183)
    {vs : List ℕ}
    (hvs_eq : vs = [1, q1, q2, q3, q4, q1 * q2, q1 * q3, q1 * q4, q2 * q3, q2 * q4, q3 * q4,
        q1 * q2 * q3, q1 * q2 * q4, q1 * q3 * q4, q2 * q3 * q4]) :
    listExtOk 12 (28677079 * vs.sum) (vs.map (M_const * ·)) = true := by
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hq4_pos : 0 < q4 := by omega
  apply listExtOk_of_le_all
  intro d hd
  simp only [List.mem_map] at hd
  rcases hd with ⟨v, hv, rfl⟩
  have hv_le : v ≤ q2 * q3 * q4 := by
    rw [hvs_eq] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact Nat.mul_pos (Nat.mul_pos hq2_pos hq3_pos) hq4_pos
    · rw [h]; calc q1 ≤ 1 * 1 * q4 := by omega
        _ ≤ q2 * q3 * q4 := Nat.mul_le_mul_right q4 (Nat.mul_le_mul hq2_pos hq3_pos)
    · rw [h]; calc q2 = q2 * 1 * 1 := by ring
        _ ≤ q2 * q3 * q4 := Nat.mul_le_mul (Nat.mul_le_mul_left q2 hq3_pos) hq4_pos
    · rw [h]; calc q3 = 1 * q3 * 1 := by ring
        _ ≤ q2 * q3 * q4 := Nat.mul_le_mul (Nat.mul_le_mul_right q3 hq2_pos) hq4_pos
    · rw [h]; calc q4 = 1 * 1 * q4 := by ring
        _ ≤ q2 * q3 * q4 := Nat.mul_le_mul_right q4 (Nat.mul_le_mul hq2_pos hq3_pos)
    · rw [h]; calc q1 * q2 ≤ q2 * q3 * 1 := by simpa using Nat.mul_le_mul h12.le h23.le
        _ ≤ q2 * q3 * q4 := Nat.mul_le_mul_left _ hq4_pos
    · rw [h]; calc q1 * q3 ≤ q2 * q3 * 1 := by simpa using Nat.mul_le_mul_right q3 h12.le
        _ ≤ q2 * q3 * q4 := Nat.mul_le_mul_left _ hq4_pos
    · rw [h]; calc q1 * q4 = q1 * 1 * q4 := by ring
        _ ≤ q2 * q3 * q4 := Nat.mul_le_mul_right q4 (Nat.mul_le_mul h12.le hq3_pos)
    · rw [h]; calc q2 * q3 = q2 * q3 * 1 := by ring
        _ ≤ q2 * q3 * q4 := Nat.mul_le_mul_left _ hq4_pos
    · rw [h]; calc q2 * q4 = q2 * 1 * q4 := by ring
        _ ≤ q2 * q3 * q4 := Nat.mul_le_mul_right q4 (Nat.mul_le_mul_left q2 hq3_pos)
    · rw [h]; calc q3 * q4 = 1 * q3 * q4 := by ring
        _ ≤ q2 * q3 * q4 := Nat.mul_le_mul_right q4 (Nat.mul_le_mul_right q3 hq2_pos)
    · rw [h]; exact Nat.mul_le_mul (Nat.mul_le_mul h12.le h23.le) h34.le
    · rw [h]; exact Nat.mul_le_mul_right q4 (Nat.mul_le_mul h12.le h23.le)
    · rw [h]; exact Nat.mul_le_mul_right q4 (Nat.mul_le_mul_right q3 h12.le)
    · rw [h]
  have hvs_ge : q1 * q3 * q4 + q2 * q3 * q4 ≤ vs.sum := by
    rw [hvs_eq]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  have hv_mul : 28773225 * v ≤ 28773225 * (q2 * q3 * q4) := Nat.mul_le_mul_left _ hv_le
  have hvs_mul : 28677079 * (q1 * q3 * q4 + q2 * q3 * q4) ≤ 28677079 * vs.sum :=
    Nat.mul_le_mul_left _ hvs_ge
  have hAB : 1097 * (q2 * q3 * q4) ≤ 26183 * (q1 * q3 * q4) := by
    calc 1097 * (q2 * q3 * q4) ≤ q1 * (q2 * q3 * q4) := Nat.mul_le_mul_right _ hq1_1097
      _ = q2 * (q1 * q3 * q4) := by ring
      _ ≤ 26183 * (q1 * q3 * q4) := Nat.mul_le_mul_right _ (by omega)
  have h_pos_B : 1 ≤ q2 * q3 * q4 := Nat.mul_pos (Nat.mul_pos hq2_pos hq3_pos) hq4_pos
  rw [mul_add] at hvs_mul
  change 12 + 28773225 * v ≤ 28677079 * vs.sum + 1
  linarith only [hv_mul, hvs_mul, hAB, h_pos_B]

private lemma weird_he_le {q1 q2 q3 q4 K n e : ℕ}
    (hq1_1097 : 1097 ≤ q1) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (hK : K = q1 * q2 * q3 * q4) (hn_val : n = M_const * K)
    {vs : List ℕ}
    (hvs_eq : vs = [1, q1, q2, q3, q4, q1 * q2, q1 * q3, q1 * q4, q2 * q3, q2 * q4, q3 * q4,
        q1 * q2 * q3, q1 * q2 * q4, q1 * q3 * q4, q2 * q3 * q4])
    (he_eq : e + 2 * n = 57450316 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) :
    e ≤ 57450304 * vs.sum := by
  have he_eq' : e + 2 * n = 57450316 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by
    rw [he_eq]; ring
  have h12_sum : (q1 + 1) * (q2 + 1) = 1 + q1 + q2 + q1 * q2 := by ring
  have h34_sum : (q3 + 1) * (q4 + 1) = 1 + q3 + q4 + q3 * q4 := by ring
  have hvs_sum : vs.sum + K = (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    rw [hvs_eq, hK, mul_assoc ((q1 + 1) * (q2 + 1)) (q3 + 1) (q4 + 1), h12_sum, h34_sum]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    ring
  have hn_M : n = 28773225 * K := by rw [hn_val, M_const]
  have hS_ub : (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) ≤ 16 * K := by
    have h1 : q1 + 1 ≤ 2 * q1 := by omega
    have h2 : q2 + 1 ≤ 2 * q2 := by omega
    have h3 : q3 + 1 ≤ 2 * q3 := by omega
    have h4 : q4 + 1 ≤ 2 * q4 := by omega
    calc (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)
        ≤ (2 * q1) * (2 * q2) * (2 * q3) * (2 * q4) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = 16 * K := by rw [hK]; ring
  linarith only [he_eq', hvs_sum, hn_M, hS_ub]

private lemma M_const_pos : 0 < M_const := by norm_num [M_const]

private lemma weird_subset_proper {K n : ℕ}
    (hk_pos : 0 < K) (hn_val : n = M_const * K)
    {vs : List ℕ}
    (hvs_props : ∀ v ∈ vs, v ∣ K ∧ v < K ∧ M_const.Coprime v) :
    scaleSet vs.toFinset ∪ (vs.map (M_const * ·)).toFinset ⊆ n.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors, hn_val]
  rcases mem_union.mp hx with hx1 | hx2
  · rcases mem_image.mp hx1 with ⟨p, hp, hpx⟩
    rcases mem_product.mp hp with ⟨hd, hv⟩
    have hd_dvd := (mPropSet_mem_dvd hd).1
    have hd_lt := (mPropSet_mem_dvd hd).2
    have hv_props := hvs_props p.2 (List.mem_toFinset.mp hv)
    have hv_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hv_props.1 hk_pos
    rw [← hpx]
    refine ⟨Nat.mul_dvd_mul hd_dvd hv_props.1, ?_⟩
    exact (Nat.mul_lt_mul_of_pos_right hd_lt hv_pos).trans
      (Nat.mul_lt_mul_of_pos_left hv_props.2.1 M_const_pos)
  · rcases List.mem_map.mp (List.mem_toFinset.mp hx2) with ⟨v, hv, hvx⟩
    have hv_props := hvs_props v hv
    rw [← hvx]
    exact ⟨Nat.mul_dvd_mul dvd_rfl hv_props.1,
      Nat.mul_lt_mul_of_pos_left hv_props.2.1 M_const_pos⟩

private lemma weird_contradiction_ge12 {q1 q2 q3 q4 K n e : ℕ}
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hq1_1097 : 1097 ≤ q1) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (hq4_ub : q4 ≤ 26183)
    (hK : K = q1 * q2 * q3 * q4) (hn_val : n = M_const * K)
    (hc1 : M_const.Coprime q1) (hc2 : M_const.Coprime q2)
    (hc3 : M_const.Coprime q3) (hc4 : M_const.Coprime q4)
    (he_ge12 : 12 ≤ e)
    (he_eq : e + 2 * n = 57450316 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) :
    ∃ s ⊆ n.properDivisors, ∑ d ∈ s, d = e := by
  have hk_pos : 0 < K := by
    rw [hK]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1_p.pos hq2_p.pos) hq3_p.pos) hq4_p.pos
  let vs : List ℕ := maskList.map (maskVal q1 q2 q3 q4)
  have hvs_nodup : vs.Nodup :=
    maskList_nodup.map (maskVal_inj hq1_p hq2_p hq3_p hq4_p h12 h23 h34)
  have hvs_eq : vs = [1, q1, q2, q3, q4, q1 * q2, q1 * q3, q1 * q4, q2 * q3, q2 * q4, q3 * q4,
      q1 * q2 * q3, q1 * q2 * q4, q1 * q3 * q4, q2 * q3 * q4] := by
    simp [vs, maskList, maskVal, mul_assoc]
  have hvs_props := weird_hvs_props hq1_p hq2_p hq3_p hq4_p hq1_1097 h12 h23 h34 hK hc1 hc2 hc3 hc4
  let L1 : List ℕ := [q1, q2, q3, q4]
  let L2 : List ℕ := [q1 * q2, q1 * q3, q1 * q4, q2 * q3, q2 * q4, q3 * q4]
  let L3 : List ℕ := [q1 * q2 * q3, q1 * q2 * q4, q1 * q3 * q4, q2 * q3 * q4]
  have hvs_split : vs = ([1] ++ L1 ++ L2) ++ L3 := by
    rw [hvs_eq]
    simp [L1, L2, L3]
  have hsplit_nodup : (([1] ++ L1 ++ L2) ++ L3).Nodup := by
    rw [← hvs_split]
    exact hvs_nodup
  have h1cop : ∀ v ∈ ([1] ++ L1 ++ L2) ++ L3, M_const.Coprime v := by
    intro v hv
    rw [← hvs_split] at hv
    exact (hvs_props v hv).2.2
  have h1dvd : ∀ v ∈ ([1] ++ L1 ++ L2) ++ L3, v ∣ K := by
    intro v hv
    rw [← hvs_split] at hv
    exact (hvs_props v hv).1
  have h3_cov := weird_phase1_cov hq1_p hq2_p hq3_p hq4_p hq1_1097 h12 h23 h34 hq4_ub hK
    L1 L2 L3 rfl rfl rfl hsplit_nodup h1cop h1dvd
  have h_u3 : 28677079 + L1.sum * 28677079 + L2.sum * 28677079 + L3.sum * 28677079 =
      28677079 * vs.sum := by
    rw [hvs_split, List.sum_append, List.sum_append, List.sum_append, List.sum_singleton]
    ring
  have h3_cov' : ∀ x, 12 ≤ x → x ≤ 28677079 * vs.sum →
      ∃ s ⊆ scaleSet vs.toFinset, ∑ a ∈ s, a = x := by
    intro x hx1 hx2
    rw [← h_u3] at hx2
    rw [hvs_split]
    exact h3_cov x hx1 hx2
  let ms : List ℕ := vs.map (M_const * ·)
  have hms_nodup : ms.Nodup :=
    hvs_nodup.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left M_const_pos h)
  have hms_disj : Disjoint ms.toFinset (scaleSet vs.toFinset) := by
    rw [disjoint_left]
    intro x hxm hxs
    rcases List.mem_map.mp (List.mem_toFinset.mp hxm) with ⟨v, hv, hvx⟩
    rcases mem_image.mp hxs with ⟨p, hp, hpx⟩
    rcases mem_product.mp hp with ⟨hd, hw⟩
    have heq : p.1 * p.2 = M_const * v := hpx.trans hvx.symm
    have hMd := (coprime_mul_eq M_const_pos dvd_rfl (mPropSet_mem_dvd hd).1
      (hvs_props v hv).2.2 (hvs_props p.2 (List.mem_toFinset.mp hw)).2.2 heq.symm).1
    have hlt := (mPropSet_mem_dvd hd).2
    omega
  have hms_ok : listExtOk 12 (28677079 * vs.sum) ms = true :=
    weird_ms_ok hq1_1097 h12 h23 h34 hq4_ub hvs_eq
  have h_all_cov := subsetSum_append_list ms (scaleSet vs.toFinset)
    12 (28677079 * vs.sum) h3_cov' hms_nodup hms_disj hms_ok
  have h_top : 28677079 * vs.sum + ms.sum = 57450304 * vs.sum := by
    have hms_sum : ms.sum = M_const * vs.sum := list_sum_map_mul_left M_const vs
    rw [hms_sum, M_const]
    ring
  have he_le : e ≤ 57450304 * vs.sum :=
    weird_he_le hq1_1097 h12 h23 h34 hK hn_val hvs_eq he_eq
  rw [h_top] at h_all_cov
  obtain ⟨s, hs, hsum⟩ := h_all_cov e he_ge12 he_le
  exact ⟨s, hs.trans (weird_subset_proper hk_pos hn_val hvs_props), hsum⟩

end Erdos470H1Proof

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hslots, hys_fold, hys_len⟩ ⟨hprimes, hpair⟩ n hbound hweird hdef
  clear hdef hprimes hpair
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p13, e13⟩, _ | ⟨⟨p0, e0⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
  · cases hslots
  · cases hslots with | cons _ hs1 => cases hs1
  · cases hslots with | cons _ hs1 => cases hs1 with | cons _ hs2 => cases hs2
  · cases hslots with | cons _ hs1 => cases hs1 with | cons _ hs2 => cases hs2 with | cons _ hs3 => cases hs3
  swap
  · cases hslots with | cons _ hs1 => cases hs1 with | cons _ hs2 => cases hs2 with | cons _ hs3 => cases hs3 with | cons _ hs4 => cases hs4
  · cases hslots with | cons h3 hs1 => cases hs1 with | cons h5 hs2 => cases hs2 with | cons h13 hs3 => cases hs3 with | cons h0 hs4 => cases hs4 with | nil =>
    rcases h3 with ⟨_, hp3, _, h3eq⟩
    rcases h5 with ⟨_, hp5, _, h5eq⟩
    rcases h13 with ⟨_, hp13, _, h13eq⟩
    rcases h0 with ⟨_, hp0, he0, _⟩
    dsimp only at hp3 hp5 hp13 hp0 h3eq h5eq h13eq he0
    have hp3' : p3 = 3 := hp3.symm
    have hp5' : p5 = 5 := hp5.symm
    have hp13' : p13 = 13 := hp13.symm
    have hp0' : p0 = 1093 := hp0.symm
    have he3 : e3 = 4 := (h3eq rfl).symm
    have he5 : e5 = 2 := (h5eq rfl).symm
    have he13 : e13 = 1 := (h13eq rfl).symm
    subst hp3'; subst hp5'; subst hp13'; subst hp0'; subst he3; subst he5; subst he13
    rcases ys with _ | ⟨⟨q1, a1⟩, _ | ⟨⟨q2, a2⟩, _ | ⟨⟨q3, a3⟩, _ | ⟨⟨q4, a4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil] at hys_len
    · omega
    · omega
    · omega
    · omega
    swap
    · omega
    simp only [List.foldr_cons, List.foldr_nil] at hys_fold
    rcases hys_fold with ⟨hq1_lo, _, hq1_p, hq1_odd, ha1_pos,
      hq2_lo, _, hq2_p, hq2_odd, ha2_pos,
      hq3_lo, _, hq3_p, hq3_odd, ha3_pos,
      hq4_lo, _, hq4_p, hq4_odd, ha4_pos, _⟩
    have hq1_1097 : 1097 ≤ q1 := by
      by_contra hlt
      have hle : q1 = 1095 ∨ q1 = 1096 := by omega
      rcases hle with rfl | rfl <;> exact absurd hq1_p (by norm_num)
    have h12 : q1 < q2 := by omega
    have h23 : q2 < q3 := by omega
    have h34 : q3 < q4 := by omega
    have hq2_1099 : 1099 ≤ q2 := by omega
    have hq3_1101 : 1101 ≤ q3 := by omega
    have hq4_1103 : 1103 ≤ q4 := by omega
    have hq1_pos : 0 < q1 := hq1_p.pos
    have hq2_pos : 0 < q2 := hq2_p.pos
    have hq3_pos : 0 < q3 := hq3_p.pos
    have hq4_pos : 0 < q4 := hq4_p.pos
    have hn_eq : (List.map (fun x => x.1 ^ x.2)
        ([(3, 4), (5, 2), (13, 1), (1093, e0)] ++ [(q1, a1), (q2, a2), (q3, a3), (q4, a4)])).prod =
        26325 * 1093 ^ e0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 := by
      simp
      ring
    dsimp only [n] at hbound
    change (List.map (fun x => x.1 ^ x.2)
        ([(3, 4), (5, 2), (13, 1), (1093, e0)] ++ [(q1, a1), (q2, a2), (q3, a3), (q4, a4)])).prod < 10 ^ 21 at hbound
    rw [hn_eq] at hbound
    have he0_eq : e0 = 1 := by
      by_contra hne
      have h1 : 1093 ^ 2 ≤ 1093 ^ e0 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 1097 ≤ q1 ^ a1 := le_trans hq1_1097 (Nat.le_self_pow (by omega) q1)
      have h3 : 1099 ≤ q2 ^ a2 := le_trans hq2_1099 (Nat.le_self_pow (by omega) q2)
      have h4 : 1101 ≤ q3 ^ a3 := le_trans hq3_1101 (Nat.le_self_pow (by omega) q3)
      have h5 : 1103 ≤ q4 ^ a4 := le_trans hq4_1103 (Nat.le_self_pow (by omega) q4)
      have hbase : 10 ^ 21 ≤ 26325 * 1093 ^ 2 * 1097 * 1099 * 1101 * 1103 := by norm_num
      have hle : 26325 * 1093 ^ 2 * 1097 * 1099 * 1101 * 1103 ≤
          26325 * 1093 ^ e0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 := by gcongr
      omega
    have ha1_eq : a1 = 1 := by
      by_contra hne
      have h1 : 1093 ≤ 1093 ^ e0 := Nat.le_self_pow (by omega) 1093
      have h2 : 1097 ^ 2 ≤ q1 ^ a1 :=
        (Nat.pow_le_pow_left hq1_1097 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h3 : 1099 ≤ q2 ^ a2 := le_trans hq2_1099 (Nat.le_self_pow (by omega) q2)
      have h4 : 1101 ≤ q3 ^ a3 := le_trans hq3_1101 (Nat.le_self_pow (by omega) q3)
      have h5 : 1103 ≤ q4 ^ a4 := le_trans hq4_1103 (Nat.le_self_pow (by omega) q4)
      have hbase : 10 ^ 21 ≤ 26325 * 1093 * 1097 ^ 2 * 1099 * 1101 * 1103 := by norm_num
      have hle : 26325 * 1093 * 1097 ^ 2 * 1099 * 1101 * 1103 ≤
          26325 * 1093 ^ e0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 := by gcongr
      omega
    have ha2_eq : a2 = 1 := by
      by_contra hne
      have h1 : 1093 ≤ 1093 ^ e0 := Nat.le_self_pow (by omega) 1093
      have h2 : 1097 ≤ q1 ^ a1 := le_trans hq1_1097 (Nat.le_self_pow (by omega) q1)
      have h3 : 1099 ^ 2 ≤ q2 ^ a2 :=
        (Nat.pow_le_pow_left hq2_1099 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h4 : 1101 ≤ q3 ^ a3 := le_trans hq3_1101 (Nat.le_self_pow (by omega) q3)
      have h5 : 1103 ≤ q4 ^ a4 := le_trans hq4_1103 (Nat.le_self_pow (by omega) q4)
      have hbase : 10 ^ 21 ≤ 26325 * 1093 * 1097 * 1099 ^ 2 * 1101 * 1103 := by norm_num
      have hle : 26325 * 1093 * 1097 * 1099 ^ 2 * 1101 * 1103 ≤
          26325 * 1093 ^ e0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 := by gcongr
      omega
    have ha3_eq : a3 = 1 := by
      by_contra hne
      have h1 : 1093 ≤ 1093 ^ e0 := Nat.le_self_pow (by omega) 1093
      have h2 : 1097 ≤ q1 ^ a1 := le_trans hq1_1097 (Nat.le_self_pow (by omega) q1)
      have h3 : 1099 ≤ q2 ^ a2 := le_trans hq2_1099 (Nat.le_self_pow (by omega) q2)
      have h4 : 1101 ^ 2 ≤ q3 ^ a3 :=
        (Nat.pow_le_pow_left hq3_1101 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h5 : 1103 ≤ q4 ^ a4 := le_trans hq4_1103 (Nat.le_self_pow (by omega) q4)
      have hbase : 10 ^ 21 ≤ 26325 * 1093 * 1097 * 1099 * 1101 ^ 2 * 1103 := by norm_num
      have hle : 26325 * 1093 * 1097 * 1099 * 1101 ^ 2 * 1103 ≤
          26325 * 1093 ^ e0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 := by gcongr
      omega
    have ha4_eq : a4 = 1 := by
      by_contra hne
      have h1 : 1093 ≤ 1093 ^ e0 := Nat.le_self_pow (by omega) 1093
      have h2 : 1097 ≤ q1 ^ a1 := le_trans hq1_1097 (Nat.le_self_pow (by omega) q1)
      have h3 : 1099 ≤ q2 ^ a2 := le_trans hq2_1099 (Nat.le_self_pow (by omega) q2)
      have h4 : 1101 ≤ q3 ^ a3 := le_trans hq3_1101 (Nat.le_self_pow (by omega) q3)
      have h5 : 1103 ^ 2 ≤ q4 ^ a4 :=
        (Nat.pow_le_pow_left hq4_1103 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hbase : 10 ^ 21 ≤ 26325 * 1093 * 1097 * 1099 * 1101 * 1103 ^ 2 := by norm_num
      have hle : 26325 * 1093 * 1097 * 1099 * 1101 * 1103 ^ 2 ≤
          26325 * 1093 ^ e0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 := by gcongr
      omega
    subst he0_eq; subst ha1_eq; subst ha2_eq; subst ha3_eq; subst ha4_eq
    simp only [pow_one] at hbound
    have hq4_ub : q4 ≤ 26183 := by
      by_contra hlt
      have hprod_ge : 28773225 * 1097 * 1099 * 1101 ≤ 26325 * 1093 * q1 * q2 * q3 := by
        calc 28773225 * 1097 * 1099 * 1101 = 26325 * 1093 * 1097 * 1099 * 1101 := by norm_num
          _ ≤ 26325 * 1093 * q1 * q2 * q3 := by gcongr
      have h26184 : 10 ^ 21 ≤ (28773225 * 1097 * 1099 * 1101) * 26184 := by norm_num
      have hmul_q4 : (28773225 * 1097 * 1099 * 1101) * 26184 ≤ 26325 * 1093 * q1 * q2 * q3 * q4 :=
        calc (28773225 * 1097 * 1099 * 1101) * 26184 ≤ (28773225 * 1097 * 1099 * 1101) * q4 :=
              Nat.mul_le_mul_left _ (by omega)
          _ ≤ (26325 * 1093 * q1 * q2 * q3) * q4 := Nat.mul_le_mul_right q4 hprod_ge
      omega
    set K : ℕ := q1 * q2 * q3 * q4
    have hK_pos : 0 < K := by positivity
    have hn_val : n = Erdos470H1Proof.M_const * K := by
      dsimp only [n]
      simp only [K, Erdos470H1Proof.M_const, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, pow_one]
      ring
    have hn_pos : 0 < n := by
      rw [hn_val]
      exact Nat.mul_pos (by norm_num [Erdos470H1Proof.M_const]) hK_pos
    have hc1 : Erdos470H1Proof.M_const.Coprime q1 :=
      Erdos470H1Proof.coprime_M_of_prime_gt hq1_p (by omega)
    have hc2 : Erdos470H1Proof.M_const.Coprime q2 :=
      Erdos470H1Proof.coprime_M_of_prime_gt hq2_p (by omega)
    have hc3 : Erdos470H1Proof.M_const.Coprime q3 :=
      Erdos470H1Proof.coprime_M_of_prime_gt hq3_p (by omega)
    have hc4 : Erdos470H1Proof.M_const.Coprime q4 :=
      Erdos470H1Proof.coprime_M_of_prime_gt hq4_p (by omega)
    have hcK : Erdos470H1Proof.M_const.Coprime K :=
      ((hc1.mul_right hc2).mul_right hc3).mul_right hc4
    have h12c : q1.Coprime q2 := (Nat.coprime_primes hq1_p hq2_p).mpr h12.ne
    have h13c : q1.Coprime q3 := (Nat.coprime_primes hq1_p hq3_p).mpr (h12.trans h23).ne
    have h14c : q1.Coprime q4 := (Nat.coprime_primes hq1_p hq4_p).mpr ((h12.trans h23).trans h34).ne
    have h23c : q2.Coprime q3 := (Nat.coprime_primes hq2_p hq3_p).mpr h23.ne
    have h24c : q2.Coprime q4 := (Nat.coprime_primes hq2_p hq4_p).mpr (h23.trans h34).ne
    have h34c : q3.Coprime q4 := (Nat.coprime_primes hq3_p hq4_p).mpr h34.ne
    have hσ_n : ∑ d ∈ n.divisors, d = 57450316 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      rw [← ArithmeticFunction.sigma_one_apply]
      have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1)
      have hK1 : K = q1 * (q2 * (q3 * q4)) := by simp only [K]; ring
      have hKσ : ArithmeticFunction.sigma 1 K = (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
        rw [hK1]
        rw [hmul.map_mul_of_coprime (h12c.mul_right (h13c.mul_right h14c))]
        rw [hmul.map_mul_of_coprime (h23c.mul_right h24c)]
        rw [hmul.map_mul_of_coprime h34c]
        have hs1 : ArithmeticFunction.sigma 1 q1 = q1 + 1 := by
          simpa using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hq1_p
        have hs2 : ArithmeticFunction.sigma 1 q2 = q2 + 1 := by
          simpa using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hq2_p
        have hs3 : ArithmeticFunction.sigma 1 q3 = q3 + 1 := by
          simpa using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hq3_p
        have hs4 : ArithmeticFunction.sigma 1 q4 = q4 + 1 := by
          simpa using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hq4_p
        rw [hs1, hs2, hs3, hs4]
        ring
      rw [hn_val, hmul.map_mul_of_coprime hcK,
        Erdos470H1Proof.sigma_M_const, hKσ]
      ring
    have hab : n.Abundant := hweird.1
    have hp_sum : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self.symm
    set e : ℕ := (∑ d ∈ n.properDivisors, d) - n
    have he_pos : 0 < e := by
      have : n < ∑ d ∈ n.properDivisors, d := hab
      omega
    have he_eq : e + 2 * n = 57450316 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      have : n < ∑ d ∈ n.properDivisors, d := hab
      omega
    have hn_odd : n % 2 = 1 := by
      have hM_odd : Odd Erdos470H1Proof.M_const := by norm_num [Erdos470H1Proof.M_const, Nat.odd_iff]
      have hK_odd : Odd K := ((hq1_odd.mul hq2_odd).mul hq3_odd).mul hq4_odd
      rw [hn_val]
      exact Nat.odd_iff.mp (hM_odd.mul hK_odd)
    have he_mod4 : e % 4 = 2 := by
      have hdiv4 : 4 ∣ e + 2 * n := by
        rw [he_eq]
        refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _) _) _
        norm_num
      obtain ⟨t, ht⟩ := hdiv4
      omega
    have he_ne2 : e ≠ 2 := by
      intro he2
      rw [he2] at he_eq
      have h3n : 3 ∣ n := by
        rw [hn_val]
        refine dvd_mul_of_dvd_left ?_ K
        norm_num [Erdos470H1Proof.M_const]
      have hq1_3 : q1 % 3 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq1_p).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      have hq2_3 : q2 % 3 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq2_p).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      have hq3_3 : q3 % 3 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq3_p).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      have hq4_3 : q4 % 3 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq4_p).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      obtain ⟨u, hu⟩ := h3n
      by_cases hmod : q1 % 3 = 2 ∨ q2 % 3 = 2 ∨ q3 % 3 = 2 ∨ q4 % 3 = 2
      · have h3σ : 3 ∣ 57450316 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
          rcases hmod with h | h | h | h
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right ⟨(q1 + 1) / 3, by omega⟩ _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right ⟨(q2 + 1) / 3, by omega⟩ _) _) _
          · exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right ⟨(q3 + 1) / 3, by omega⟩ _) _
          · exact dvd_mul_of_dvd_right ⟨(q4 + 1) / 3, by omega⟩ _
        have h3_lhs : 3 ∣ 2 + 2 * n := by
          rw [he_eq]
          exact h3σ
        obtain ⟨t, ht⟩ := h3_lhs
        rw [hu] at ht
        omega
      · have h1m : q1 % 3 = 1 := by omega
        have h2m : q2 % 3 = 1 := by omega
        have h3m : q3 % 3 = 1 := by omega
        have h4m : q4 % 3 = 1 := by omega
        have hm2 : ∀ x : ℕ, x % 3 = 1 → (x + 1) % 3 = 2 := fun x hx => by omega
        have hmod3 : (2 + 2 * n) % 3 = 1 := by
          rw [he_eq,
            Nat.mul_mod (57450316 * (q1 + 1) * (q2 + 1) * (q3 + 1)) (q4 + 1) 3,
            Nat.mul_mod (57450316 * (q1 + 1) * (q2 + 1)) (q3 + 1) 3,
            Nat.mul_mod (57450316 * (q1 + 1)) (q2 + 1) 3,
            Nat.mul_mod 57450316 (q1 + 1) 3,
            hm2 q1 h1m, hm2 q2 h2m, hm2 q3 h3m, hm2 q4 h4m]
        rw [hu] at hmod3
        omega
    apply hweird.2
    apply Erdos470H1Proof.pseudoperfect_of_excess_subsetSum hn_pos hab
    have hn_ge28M : 28773225 ≤ n := by
      rw [hn_val]
      change Erdos470H1Proof.M_const ≤ Erdos470H1Proof.M_const * K
      exact Nat.le_mul_of_pos_right _ hK_pos
    by_cases he12 : e < 12
    · have he610 : e = 6 ∨ e = 10 := by omega
      rcases he610 with he6 | he10
      · refine ⟨({1, 5} : Finset ℕ), ?_, by
          change ∑ d ∈ ({1, 5} : Finset ℕ), d = e
          rw [he6]
          simp⟩
        intro d hd
        simp only [mem_insert, mem_singleton] at hd
        rw [Nat.mem_properDivisors]
        rcases hd with rfl | rfl
        · exact ⟨one_dvd n, by omega⟩
        · rw [hn_val]
          exact ⟨dvd_mul_of_dvd_left (by norm_num [Erdos470H1Proof.M_const] : 5 ∣ Erdos470H1Proof.M_const) K, by
            rw [← hn_val]; omega⟩
      · refine ⟨({1, 9} : Finset ℕ), ?_, by
          change ∑ d ∈ ({1, 9} : Finset ℕ), d = e
          rw [he10]
          simp⟩
        intro d hd
        simp only [mem_insert, mem_singleton] at hd
        rw [Nat.mem_properDivisors]
        rcases hd with rfl | rfl
        · exact ⟨one_dvd n, by omega⟩
        · rw [hn_val]
          exact ⟨dvd_mul_of_dvd_left (by norm_num [Erdos470H1Proof.M_const] : 9 ∣ Erdos470H1Proof.M_const) K, by
            rw [← hn_val]; omega⟩
    · exact Erdos470H1Proof.weird_contradiction_ge12 hq1_p hq2_p hq3_p hq4_p hq1_1097 h12 h23 h34
        hq4_ub rfl hn_val hc1 hc2 hc3 hc4 (by omega) he_eq
