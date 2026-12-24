import OMAStatements.S_mo_263883
import Mathlib

open Polynomial HahnSeries Cardinal

namespace OMA_mo_263883_proof

section OrderHelpers

variable {K : Type*} [Field K] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

lemma orderTop_eq_coe_order {x : HahnSeries Γ K} (hx : x ≠ 0) :
    x.orderTop = x.order :=
  (order_eq_orderTop_of_ne_zero hx).symm

lemma coeff_order_ne_zero {x : HahnSeries Γ K} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 :=
  coeff_order_eq_zero.not.mpr hx

lemma orderTop_eq_coe_iff {x : HahnSeries Γ K} {g : Γ} :
    x.orderTop = g ↔ (∀ h < g, x.coeff h = 0) ∧ x.coeff g ≠ 0 := by
  constructor
  · intro hg
    refine ⟨fun h hh => coeff_eq_zero_of_lt_orderTop (hg ▸ WithTop.coe_lt_coe.mpr hh), ?_⟩
    have hx : x ≠ 0 := fun h0 => by simp [h0] at hg
    have ho : x.order = g := by
      have := orderTop_eq_coe_order hx
      rw [hg] at this
      exact WithTop.coe_injective this.symm
    rw [← ho]
    exact coeff_order_ne_zero hx
  · rintro ⟨hlt, hne⟩
    have hx : x ≠ 0 := fun h0 => hne (by simp [h0])
    have hle : x.order ≤ g := by
      have := orderTop_le_of_coeff_ne_zero hne
      rw [orderTop_eq_coe_order hx] at this
      exact WithTop.coe_le_coe.mp this
    have hge : g ≤ x.order := by
      by_contra hlt'
      push Not at hlt'
      exact coeff_order_ne_zero hx (hlt x.order hlt')
    rw [orderTop_eq_coe_order hx, le_antisymm hle hge]

lemma orderTop_pow_eq (x : HahnSeries Γ K) (n : ℕ) :
    (x ^ n).orderTop = n • x.orderTop := by
  induction n with
  | zero => simp [orderTop_one]
  | succ n ih =>
    rw [pow_succ, orderTop_mul, ih, succ_nsmul]

lemma orderTop_sum_ge {ι : Type*} (s : Finset ι) (f : ι → HahnSeries Γ K) (g : WithTop Γ)
    (h : ∀ i ∈ s, g ≤ (f i).orderTop) :
    g ≤ (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
      min_orderTop_le_orderTop_add

lemma orderTop_sum_eq_unique {ι : Type*} (s : Finset ι) (f : ι → HahnSeries Γ K) {a : ι}
    (ha : a ∈ s) (hfa : f a ≠ 0)
    (hmin : ∀ i ∈ s, i ≠ a → (f a).orderTop < (f i).orderTop) :
    (∑ i ∈ s, f i).orderTop = (f a).orderTop := by
  classical
  have hsplit : ∑ i ∈ s, f i = f a + ∑ i ∈ s.erase a, f i := (Finset.add_sum_erase s f ha).symm
  rw [hsplit]
  have hsum_gt : (f a).orderTop < (∑ i ∈ s.erase a, f i).orderTop := by
    by_cases he : (s.erase a).Nonempty
    · obtain ⟨m, hm, hmle⟩ := (s.erase a).exists_min_image (fun i => (f i).orderTop) he
      have hlt : (f a).orderTop < (f m).orderTop :=
        hmin m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)
      exact lt_of_lt_of_le hlt (orderTop_sum_ge (s.erase a) f (f m).orderTop hmle)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, orderTop_zero]
      exact lt_top_iff_ne_top.mpr (by rwa [ne_eq, orderTop_eq_top])
  exact orderTop_add_eq_left hsum_gt

lemma coeff_sum_eq {ι : Type*} (s : Finset ι) (f : ι → HahnSeries Γ K) (g : Γ) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

lemma single_pow_eq (g : Γ) (a : K) (n : ℕ) :
    (single g a : HahnSeries Γ K) ^ n = single (n • g) (a ^ n) := by
  induction n with
  | zero => simp [single_zero_one]
  | succ n ih =>
    rw [pow_succ, ih, single_mul_single, succ_nsmul, pow_succ]

lemma coeff_mul_single_eq (r : HahnSeries Γ K) (g γ : Γ) (a : K) :
    (r * single g a).coeff γ = r.coeff (γ - g) * a := by
  have h : (single g a * r).coeff ((γ - g) + g) = a * r.coeff (γ - g) := coeff_single_mul_add
  rw [sub_add_cancel] at h
  rw [mul_comm, h, mul_comm]

lemma nsmul_strict_mono {a b : Γ} {k : ℕ} (hk : 0 < k) (hab : a < b) :
    k • a < k • b := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using hab
    · rw [succ_nsmul, succ_nsmul]
      exact add_lt_add (ih hk') hab

lemma nsmul_cancel_order {a b : Γ} {k : ℕ} (hk : 0 < k) (h : k • a = k • b) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (ne_of_lt (nsmul_strict_mono hk hlt))
  · exact heq
  · exact absurd h.symm (ne_of_lt (nsmul_strict_mono hk hgt))

lemma eval_eq_sum_range (g : (HahnSeries Γ K)[X]) (y : HahnSeries Γ K) :
    g.eval y = ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * y ^ k := by
  rw [Polynomial.eval_eq_sum_range]

lemma taylor_coeff_natDegree (f : (HahnSeries Γ K)[X]) (x : HahnSeries Γ K) :
    (f.taylor x).coeff f.natDegree = f.leadingCoeff := by
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_natDegree_eq_C, Polynomial.eval_C]

lemma isWF_insert_gt {s : Set Γ} (hs : s.IsWF) {m : Γ} (hm : ∀ a ∈ s, a < m) :
    (insert m s).IsWF := by
  rw [Set.isWF_iff_no_descending_seq] at hs ⊢
  intro f hf_anti hf_mem
  have h1 : ∀ n, f (n + 1) ∈ s := by
    intro n
    rcases hf_mem (n + 1) with heq | hms
    · exfalso
      have hlt : m < f 0 := by
        rw [← heq]; exact hf_anti (Nat.zero_lt_succ n)
      rcases hf_mem 0 with h0 | h0
      · rw [h0] at hlt; exact lt_irrefl m hlt
      · exact not_lt_of_gt (hm _ h0) hlt
    · exact hms
  exact hs (fun n => f (n + 1)) (fun m' n' h => hf_anti (Nat.succ_lt_succ h)) h1

lemma isWF_range_strictMono {a : ℕ → Γ} (ha : StrictMono a) :
    (Set.range a).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf_anti hf_mem
  let idx (n : ℕ) : ℕ := (hf_mem n).choose
  have hidx : ∀ n, a (idx n) = f n := fun n => (hf_mem n).choose_spec
  have hdec : StrictAnti idx := fun m n hmn => by
    by_contra hge
    push Not at hge
    have hle : f m ≤ f n := by rw [← hidx m, ← hidx n]; exact ha.monotone hge
    exact not_lt_of_ge hle (hf_anti hmn)
  have hbound : ∀ n, idx n + n ≤ idx 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : idx (n + 1) < idx n := hdec (Nat.lt_succ_self n)
      omega
  have := hbound (idx 0 + 1)
  omega

end OrderHelpers

section AlgClosed

private def GoodSet {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (ord : HahnSeries Γ K → Γ) (S : Set (HahnSeries Γ K)) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ord x ≠ ord y) ∧
  (ord '' S).IsWF ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ord x < ord y → ord y < ord z →
    (y - x).orderTop < (z - y).orderTop)

private structure GoodWrap {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (ord : HahnSeries Γ K → Γ) where
  val : Set (HahnSeries Γ K)
  prop : GoodSet ord val

private def leGood {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (ord : HahnSeries Γ K → Γ) (S T : Set (HahnSeries Γ K)) : Prop :=
  S ⊆ T ∧ ∀ x ∈ S, ∀ y ∈ T, y ∉ S → ord x < ord y

private instance instPartialOrderGoodWrap {K Γ : Type*} [Field K] [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] (ord : HahnSeries Γ K → Γ) :
    PartialOrder (GoodWrap ord) where
  le S T := leGood ord S.val T.val
  le_refl _ := ⟨Set.Subset.refl _, fun _ _ _ hy hny => absurd hy hny⟩
  le_trans S T U hST hTU :=
    ⟨hST.1.trans hTU.1, fun x hx z hzU hzS => by
      by_cases hzT : z ∈ T.val
      · exact hST.2 x hx z hzT hzS
      · exact hTU.2 x (hST.1 hx) z hzU hzT⟩
  le_antisymm S T h1 h2 := by
    cases S; cases T
    have := Set.Subset.antisymm h1.1 h2.1
    subst this; rfl

theorem hahnSeries_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (hdiv : ∀ (n : ℤ) (α : Γ), n ≠ 0 → ∃ γ : Γ, n • γ = α) :
    IsAlgClosed (HahnSeries Γ K) := by
  classical
  have hdiv_nat : ∀ (n : ℕ), 0 < n → ∀ α : Γ, ∃ γ : Γ, n • γ = α := fun n hn α => by
    obtain ⟨γ, hγ⟩ := hdiv (n : ℤ) α (by omega)
    exact ⟨γ, by simpa using hγ⟩
  refine IsAlgClosed.of_exists_root _ fun f hmonic hdeg => ?_
  by_contra hnoroot
  push Not at hnoroot
  have hf_ne : ∀ x : HahnSeries Γ K, f.eval x ≠ 0 := hnoroot
  have hf_deg_pos : 0 < f.natDegree := by
    by_contra h0
    push Not at h0
    have hd : f.natDegree = 0 := Nat.le_zero.mp h0
    have h1 : f = 1 := by
      have := Polynomial.eq_C_of_natDegree_eq_zero hd
      rw [this, show f.coeff 0 = f.leadingCoeff from by rw [Polynomial.leadingCoeff, hd],
        hmonic.leadingCoeff, map_one]
    simp [h1] at hdeg
  let d : ℕ := f.natDegree
  let ord (x : HahnSeries Γ K) : Γ := (f.eval x).order
  have ord_eq : ∀ x, (f.eval x).orderTop = ord x := fun x => orderTop_eq_coe_order (hf_ne x)
  have hchain : ∀ C : Set (GoodWrap ord), IsChain (· ≤ ·) C →
      ∃ ub : GoodWrap ord, ∀ S ∈ C, S ≤ ub := by
    intro C hC
    let U : Set (HahnSeries Γ K) := ⋃ S ∈ C, S.val
    have hU_good : GoodSet ord U := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx y hy hne
        obtain ⟨S, hSC, hxS⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨T, hTC, hyT⟩ := Set.mem_iUnion₂.mp hy
        rcases hC.total hSC hTC with hST | hTS
        · exact T.prop.1 x (hST.1 hxS) y hyT hne
        · exact S.prop.1 x hxS y (hTS.1 hyT) hne
      · rw [Set.isWF_iff_no_descending_seq]
        intro seq hanti hmem
        obtain ⟨x₀, hx₀U, hx₀eq⟩ := hmem 0
        obtain ⟨S₀, hS₀C, hx₀S₀⟩ := Set.mem_iUnion₂.mp hx₀U
        have hsub_S₀ : ∀ n, seq n ∈ ord '' S₀.val := fun n => by
          obtain ⟨y, hyU, hyeq⟩ := hmem n
          by_cases hyS₀ : y ∈ S₀.val
          · exact ⟨y, hyS₀, hyeq⟩
          · obtain ⟨T, hTC, hyT⟩ := Set.mem_iUnion₂.mp hyU
            rcases hC.total hS₀C hTC with hST | hTS
            · have hlt : ord x₀ < ord y := hST.2 x₀ hx₀S₀ y hyT hyS₀
              rw [hx₀eq, hyeq] at hlt
              rcases Nat.eq_zero_or_pos n with rfl | hn
              · exact absurd hlt (lt_irrefl _)
              · exact absurd (hanti hn) (not_lt_of_gt hlt)
            · exact absurd (hTS.1 hyT) hyS₀
        exact (Set.isWF_iff_no_descending_seq.mp S₀.prop.2.1) seq hanti hsub_S₀
      · intro x hx y hy z hz hxy hyz
        obtain ⟨S, hSC, hxS⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨T, hTC, hyT⟩ := Set.mem_iUnion₂.mp hy
        obtain ⟨W, hWC, hzW⟩ := Set.mem_iUnion₂.mp hz
        rcases hC.total hSC hTC with hST | hTS
        · rcases hC.total hTC hWC with hTW | hWT
          · exact W.prop.2.2 x (hTW.1 (hST.1 hxS)) y (hTW.1 hyT) z hzW hxy hyz
          · exact T.prop.2.2 x (hST.1 hxS) y hyT z (hWT.1 hzW) hxy hyz
        · rcases hC.total hSC hWC with hSW | hWS
          · exact W.prop.2.2 x (hSW.1 hxS) y (hSW.1 (hTS.1 hyT)) z hzW hxy hyz
          · exact S.prop.2.2 x hxS y (hTS.1 hyT) z (hWS.1 hzW) hxy hyz
    refine ⟨⟨U, hU_good⟩, fun S hSC => ⟨fun x hx => Set.mem_iUnion₂.mpr ⟨S, hSC, hx⟩, ?_⟩⟩
    intro x hxS y hyU hyS
    obtain ⟨T, hTC, hyT⟩ := Set.mem_iUnion₂.mp hyU
    rcases hC.total hSC hTC with hST | hTS
    · exact hST.2 x hxS y hyT hyS
    · exact absurd (hTS.1 hyT) hyS
  obtain ⟨Mwrap, hM_max⟩ := zorn_le hchain
  let M : Set (HahnSeries Γ K) := Mwrap.val
  have hM : GoodSet ord M := Mwrap.prop
  -- M is nonempty because {0} strictly extends ∅
  have hM_ne : M.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0_good : GoodSet ord ({0} : Set (HahnSeries Γ K)) :=
      ⟨fun x hx y hy hne => by simp_all,
       by simpa using (Set.finite_singleton (ord 0)).isWF,
       fun x hx y hy _ _ hxy _ => by simp_all⟩
    have hle : Mwrap ≤ ⟨{0}, h0_good⟩ := by
      change leGood ord M {0}
      simp [hemp, leGood]
    have heq : Mwrap = ⟨{0}, h0_good⟩ := le_antisymm hle (hM_max hle)
    have h0M : (0 : HahnSeries Γ K) ∈ M := by
      change (0 : HahnSeries Γ K) ∈ Mwrap.val
      rw [heq]; exact Set.mem_singleton 0
    simp [hemp] at h0M
  -- Helper: strictly extend M by a single element x₁ with ord x < ord x₁ for all x ∈ M
  have hno_ext : ∀ x₁ : HahnSeries Γ K,
      (∀ x ∈ M, ord x < ord x₁) →
      (∀ x ∈ M, ∀ y ∈ M, ord x < ord y → (y - x).orderTop < (x₁ - y).orderTop) →
      False := by
    intro x₁ hgt hpc
    have hx₁_not : x₁ ∉ M := fun hmem => lt_irrefl _ (hgt x₁ hmem)
    have hgood' : GoodSet ord (insert x₁ M) := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx y hy hne
        rcases hx with rfl | hxM <;> rcases hy with rfl | hyM
        · exact absurd rfl hne
        · exact ne_of_gt (hgt y hyM)
        · exact ne_of_lt (hgt x hxM)
        · exact hM.1 x hxM y hyM hne
      · rw [Set.image_insert_eq]
        exact isWF_insert_gt hM.2.1 (by rintro _ ⟨x, hxM, rfl⟩; exact hgt x hxM)
      · intro x hx y hy z hz hxy hyz
        rcases hz with rfl | hzM
        · rcases hx with rfl | hxM
          · rcases hy with rfl | hyM
            · exact absurd hxy (lt_irrefl _)
            · exact absurd (lt_trans hxy (hgt y hyM)) (lt_irrefl _)
          · rcases hy with rfl | hyM
            · exact absurd hyz (lt_irrefl _)
            · exact hpc x hxM y hyM hxy
        · rcases hx with rfl | hxM
          · exact absurd (lt_trans hxy hyz) (not_lt_of_gt (hgt z hzM))
          · rcases hy with rfl | hyM
            · exact absurd hyz (not_lt_of_gt (hgt z hzM))
            · exact hM.2.2 x hxM y hyM z hzM hxy hyz
    have hle : Mwrap ≤ ⟨insert x₁ M, hgood'⟩ :=
      ⟨Set.subset_insert x₁ M, fun x hxM y hy hyM => by
        rcases hy with rfl | hy'
        · exact hgt x hxM
        · exact absurd hy' hyM⟩
    have heq := le_antisymm hle (hM_max hle)
    have hmem : x₁ ∈ M := by
      change x₁ ∈ Mwrap.val
      rw [heq]; exact Set.mem_insert x₁ M
    exact hx₁_not hmem
  -- Split on whether M has a maximum element under ord
  by_cases hhas_max : ∃ x₀ ∈ M, ∀ x ∈ M, ord x ≤ ord x₀
  · -- Case A: Newton step at maximum element x₀
    obtain ⟨x₀, hx₀M, hx₀max⟩ := hhas_max
    let g : (HahnSeries Γ K)[X] := f.taylor x₀
    let γ : Γ := ord x₀
    have hg0_ne : g.coeff 0 ≠ 0 := by
      rw [Polynomial.taylor_coeff_zero]; exact hf_ne x₀
    have hg0_ord : (g.coeff 0).orderTop = γ := by
      rw [Polynomial.taylor_coeff_zero]; exact ord_eq x₀
    have hgd : g.coeff d = 1 := by
      rw [taylor_coeff_natDegree, hmonic.leadingCoeff]
    have hg_deg : g.natDegree = d := Polynomial.natDegree_taylor f x₀
    let Kact : Finset ℕ := (Finset.Icc 1 d).filter (fun k => g.coeff k ≠ 0)
    have hd_mem : d ∈ Kact :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf_deg_pos, le_rfl⟩, by rw [hgd]; exact one_ne_zero⟩
    let μk (k : ℕ) : Γ :=
      if hk : 0 < k then (hdiv_nat k hk (γ - (g.coeff k).order)).choose else 0
    have hμk_spec : ∀ k : ℕ, 0 < k → k • μk k = γ - (g.coeff k).order := fun k hk => by
      simp only [μk, dif_pos hk]
      exact (hdiv_nat k hk (γ - (g.coeff k).order)).choose_spec
    obtain ⟨kstar, hkstar, hkstar_max⟩ := Kact.exists_max_image μk ⟨d, hd_mem⟩
    let μ : Γ := μk kstar
    have hμ_ge : ∀ k ∈ Kact, γ ≤ (g.coeff k).order + k • μ := fun k hk => by
      have hkpos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have h1 : k • μk k ≤ k • μ := by
        have hle := hkstar_max k hk
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact le_of_lt (nsmul_strict_mono hkpos hlt)
      rw [hμk_spec k hkpos] at h1
      calc γ = γ - (g.coeff k).order + (g.coeff k).order := (sub_add_cancel _ _).symm
        _ ≤ k • μ + (g.coeff k).order := add_le_add_left h1 _
        _ = (g.coeff k).order + k • μ := add_comm _ _
    have hμ_eq : (g.coeff kstar).order + kstar • μ = γ := by
      have hkpos : 0 < kstar := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkstar).1).1
      have := hμk_spec kstar hkpos
      change (g.coeff kstar).order + kstar • μk kstar = γ
      rw [this, add_sub_cancel]
    -- Residual polynomial h ∈ K[X]
    let h : K[X] := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C ((g.coeff k).coeff (γ - k • μ)) * Polynomial.X ^ k
    have hh_coeff : ∀ k ≤ d, h.coeff k = (g.coeff k).coeff (γ - k • μ) := fun k hk => by
      simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range, Nat.lt_succ_of_le hk]
    have hh0_ne : h.coeff 0 ≠ 0 := by
      rw [hh_coeff 0 (Nat.zero_le d), zero_nsmul, sub_zero]
      exact (orderTop_eq_coe_iff.mp hg0_ord).2
    have hhkstar_ne : h.coeff kstar ≠ 0 := by
      rw [hh_coeff kstar (Finset.mem_Icc.mp (Finset.mem_filter.mp hkstar).1).2]
      have heq : γ - kstar • μ = (g.coeff kstar).order := by
        rw [← hμ_eq, add_sub_cancel_right]
      rw [heq]
      exact coeff_order_ne_zero (Finset.mem_filter.mp hkstar).2
    have hh_deg : h.degree ≠ 0 := by
      have hkpos : 0 < kstar := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkstar).1).1
      have hnd : kstar ≤ h.natDegree := Polynomial.le_natDegree_of_ne_zero hhkstar_ne
      have hne0 : h ≠ 0 := fun h0 => hhkstar_ne (by simp [h0])
      rw [Polynomial.degree_eq_natDegree hne0]
      exact_mod_cast (show h.natDegree ≠ 0 by omega)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root h hh_deg
    have hα_ne : α ≠ 0 := fun h0 => by
      rw [h0] at hα
      have : h.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
      exact hh0_ne this
    let x₁ : HahnSeries Γ K := x₀ + single μ α
    have hx₁_sub : x₁ - x₀ = single μ α := by simp [x₁]
    have hx₁_sub_ord : (x₁ - x₀).orderTop = μ := by
      rw [hx₁_sub, orderTop_single hα_ne]
    have hf_x₁_eq : f.eval x₁ = ∑ k ∈ Finset.range (d + 1), g.coeff k * single (k • μ) (α ^ k) := by
      have : f.eval x₁ = g.eval (single μ α) := by
        have := Polynomial.taylor_eval x₀ f (single μ α)
        simpa [g, x₁, add_comm] using this.symm
      rw [this, eval_eq_sum_range, hg_deg]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [single_pow_eq]
    have hfx₁_ge : (γ : WithTop Γ) ≤ (f.eval x₁).orderTop := by
      rw [hf_x₁_eq]
      refine orderTop_sum_ge _ _ (γ : WithTop Γ) fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [single_zero_one, hg0_ord]
      · by_cases hck : g.coeff k = 0
        · simp [hck]
        · have hkmem : k ∈ Kact := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkpos, hkd⟩, hck⟩
          rw [orderTop_mul, orderTop_eq_coe_order hck, orderTop_single (pow_ne_zero k hα_ne)]
          exact_mod_cast hμ_ge k hkmem
    have hfx₁_coeff : (f.eval x₁).coeff γ = 0 := by
      rw [hf_x₁_eq, coeff_sum_eq]
      have : ∑ k ∈ Finset.range (d + 1), (g.coeff k * single (k • μ) (α ^ k)).coeff γ = h.eval α := by
        have hdeg_h : h.natDegree ≤ d :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
            simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              mul_ite, mul_one, mul_zero]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have : k ≠ j := by omega
            simp [this]
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_h)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [coeff_mul_single_eq, hh_coeff k hkd]
      rw [this, hα]
    have hfx₁_gt : ord x₀ < ord x₁ := by
      have hne_γ : (f.eval x₁).orderTop ≠ γ := fun heq =>
        (orderTop_eq_coe_iff.mp heq).2 hfx₁_coeff
      have hlt : (γ : WithTop Γ) < (f.eval x₁).orderTop := lt_of_le_of_ne hfx₁_ge hne_γ.symm
      rw [ord_eq x₁] at hlt
      exact WithTop.coe_lt_coe.mp hlt
    -- Show (x₀ - x).orderTop < μ for all x ∈ M with x ≠ x₀
    have hlt_μ : ∀ x ∈ M, ord x < ord x₀ → (x₀ - x).orderTop < μ := by
      intro x hxM hlt_x
      by_contra hge
      push Not at hge
      have hge_eval : (γ : WithTop Γ) ≤ (f.eval x).orderTop := by
        have hfx_eq : f.eval x = g.eval (x - x₀) := by
          have := Polynomial.taylor_eval x₀ f (x - x₀)
          simpa [g, sub_add_cancel] using this.symm
        rw [hfx_eq, eval_eq_sum_range, hg_deg]
        refine orderTop_sum_ge _ _ (γ : WithTop Γ) fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [hg0_ord]
        · by_cases hck : g.coeff k = 0
          · simp [hck]
          · have hkmem : k ∈ Kact := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkpos, hkd⟩, hck⟩
            have hpow : (k • μ : WithTop Γ) ≤ ((x - x₀) ^ k).orderTop := by
              rw [orderTop_pow_eq]
              have hswap : (x - x₀).orderTop = (x₀ - x).orderTop := by
                rw [show x - x₀ = -(x₀ - x) from (neg_sub _ _).symm, orderTop_neg]
              rw [hswap]
              exact nsmul_le_nsmul_right hge k
            rw [orderTop_mul, orderTop_eq_coe_order hck]
            calc (γ : WithTop Γ) ≤ ((g.coeff k).order + k • μ : Γ) :=
                  WithTop.coe_le_coe.mpr (hμ_ge k hkmem)
              _ = ((g.coeff k).order : WithTop Γ) + (k • μ : WithTop Γ) := by
                  simp [WithTop.coe_add, WithTop.coe_nsmul]
              _ ≤ ((g.coeff k).order : WithTop Γ) + ((x - x₀) ^ k).orderTop :=
                  add_le_add_right hpow _
      rw [ord_eq x] at hge_eval
      exact not_lt_of_ge (WithTop.coe_le_coe.mp hge_eval) hlt_x
    refine hno_ext x₁ (fun x hxM => lt_of_le_of_lt (hx₀max x hxM) hfx₁_gt) ?_
    intro x hxM y hyM hxy
    rcases eq_or_lt_of_le (hx₀max y hyM) with hy_eq | hy_lt
    · have : y = x₀ := by
        by_contra hne; exact hM.1 y hyM x₀ hx₀M hne hy_eq
      subst this
      rw [hx₁_sub_ord]
      exact hlt_μ x hxM hxy
    · have hy_μ : (x₀ - y).orderTop < (x₁ - x₀).orderTop := by
        rw [hx₁_sub_ord]; exact hlt_μ y hyM hy_lt
      have heq_y : (x₁ - y).orderTop = (x₀ - y).orderTop := by
        rw [show x₁ - y = (x₀ - y) + (x₁ - x₀) from by ring]
        exact orderTop_add_eq_left hy_μ
      rw [heq_y]
      exact hM.2.2 x hxM y hyM x₀ hx₀M hxy hy_lt
  · -- Case B: M has no maximum element; take a pseudo-limit x_lim
    push Not at hhas_max
    have hex_gt : ∀ x ∈ M, ∃ y ∈ M, ord x < ord y := fun x hx => hhas_max x hx
    let δ (x : HahnSeries Γ K) (hx : x ∈ M) : Γ := ((hex_gt x hx).choose - x).order
    have hδ_spec : ∀ (x : HahnSeries Γ K) (hx : x ∈ M) (y : HahnSeries Γ K),
        y ∈ M → ord x < ord y → (y - x).orderTop = δ x hx := by
      intro x hx y hy hxy
      let y₀ := (hex_gt x hx).choose
      have hy₀M : y₀ ∈ M := (hex_gt x hx).choose_spec.1
      have hxy₀ : ord x < ord y₀ := (hex_gt x hx).choose_spec.2
      have hne₀ : y₀ - x ≠ 0 := sub_ne_zero.mpr (fun heq => ne_of_lt hxy₀ (by simp [heq]))
      have hy₀_ord : (y₀ - x).orderTop = δ x hx := orderTop_eq_coe_order hne₀
      rw [← hy₀_ord]
      rcases lt_trichotomy (ord y) (ord y₀) with hlt | heq | hgt
      · have hpc := hM.2.2 x hx y hy y₀ hy₀M hxy hlt
        rw [show y₀ - x = (y - x) + (y₀ - y) from by ring]
        exact (orderTop_add_eq_left hpc).symm
      · have : y = y₀ := by by_contra hne; exact hM.1 y hy y₀ hy₀M hne heq
        rw [this]
      · have hpc := hM.2.2 x hx y₀ hy₀M y hy hxy₀ hgt
        rw [show y - x = (y₀ - x) + (y - y₀) from by ring]
        exact orderTop_add_eq_left hpc
    have hδ_mono : ∀ (x : HahnSeries Γ K) (hx : x ∈ M) (y : HahnSeries Γ K) (hy : y ∈ M),
        ord x < ord y → δ x hx < δ y hy := by
      intro x hx y hy hxy
      obtain ⟨z, hzM, hyz⟩ := hex_gt y hy
      have hpc := hM.2.2 x hx y hy z hzM hxy hyz
      rw [hδ_spec x hx y hy hxy, hδ_spec y hy z hzM hyz] at hpc
      exact WithTop.coe_lt_coe.mp hpc
    -- Construct the pseudo-limit x_lim
    let coeffLim (g : Γ) : K :=
      if h : ∃ (x : HahnSeries Γ K) (hx : x ∈ M), g < δ x hx then h.choose.coeff g else 0
    have hcoeffLim_eq : ∀ (x : HahnSeries Γ K) (hx : x ∈ M) (g : Γ),
        g < δ x hx → coeffLim g = x.coeff g := by
      intro x hx g hg
      have hex : ∃ (x' : HahnSeries Γ K) (hx' : x' ∈ M), g < δ x' hx' := ⟨x, hx, hg⟩
      simp only [coeffLim, dif_pos hex]
      have hx' : hex.choose ∈ M := hex.choose_spec.choose
      rcases lt_trichotomy (ord hex.choose) (ord x) with hlt | heq | hgt
      · have hord := hδ_spec hex.choose hx' x hx hlt
        have hg' : g < δ hex.choose hx' := hex.choose_spec.choose_spec
        have hcz : (x - hex.choose).coeff g = 0 :=
          coeff_eq_zero_of_lt_orderTop (hord ▸ WithTop.coe_lt_coe.mpr hg')
        rw [HahnSeries.coeff_sub] at hcz
        exact (sub_eq_zero.mp hcz).symm
      · have hxeq : hex.choose = x := by by_contra hne; exact hM.1 hex.choose hx' x hx hne heq
        rw [hxeq]
      · have hord := hδ_spec x hx hex.choose hx' hgt
        have hcz : (hex.choose - x).coeff g = 0 :=
          coeff_eq_zero_of_lt_orderTop (hord ▸ WithTop.coe_lt_coe.mpr hg)
        rw [HahnSeries.coeff_sub] at hcz
        exact sub_eq_zero.mp hcz
    have hsupp_wf : (Function.support coeffLim).IsPWO := by
      rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
      intro seq hanti hmem
      have hne0 : coeffLim (seq 0) ≠ 0 := hmem 0
      have hex : ∃ (x : HahnSeries Γ K) (hx : x ∈ M), seq 0 < δ x hx := by
        by_contra hno
        exact hne0 (by simp [coeffLim, dif_neg hno])
      obtain ⟨x, hxM, hg₀_lt⟩ := hex
      have hsub_x : ∀ n, seq n ∈ x.support := fun n => by
        have hle0 : seq n ≤ seq 0 := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · exact le_rfl
          · exact le_of_lt (hanti hn)
        change x.coeff (seq n) ≠ 0
        rw [← hcoeffLim_eq x hxM (seq n) (lt_of_le_of_lt hle0 hg₀_lt)]
        exact hmem n
      exact (Set.isWF_iff_no_descending_seq.mp x.isWF_support) seq hanti hsub_x
    let xLim : HahnSeries Γ K := ⟨coeffLim, hsupp_wf⟩
    have hxLim_ord : ∀ (x : HahnSeries Γ K) (hx : x ∈ M), (xLim - x).orderTop = δ x hx := by
      intro x hx
      rw [orderTop_eq_coe_iff]
      refine ⟨fun g hg => ?_, ?_⟩
      · change coeffLim g - x.coeff g = 0
        rw [hcoeffLim_eq x hx g hg, sub_self]
      · obtain ⟨y, hyM, hxy⟩ := hex_gt x hx
        have hlt_δ : δ x hx < δ y hyM := hδ_mono x hx y hyM hxy
        have hxy_ord : (y - x).orderTop = δ x hx := hδ_spec x hx y hyM hxy
        change coeffLim (δ x hx) - x.coeff (δ x hx) ≠ 0
        rw [hcoeffLim_eq y hyM (δ x hx) hlt_δ, ← HahnSeries.coeff_sub]
        exact (orderTop_eq_coe_iff.mp hxy_ord).2
    -- Prove ord x₀ < ord xLim for all x₀ ∈ M via crossing-point avoidance
    have hgt_lim : ∀ x₀ ∈ M, ord x₀ < ord xLim := by
      intro x₀ hx₀M
      by_contra hle
      push Not at hle
      let e (k : ℕ) : HahnSeries Γ K := (f.taylor xLim).coeff k
      let Kact : Finset ℕ := (Finset.Icc 1 d).filter (fun k => e k ≠ 0)
      have hd_act : d ∈ Kact :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf_deg_pos, le_rfl⟩, by
          show (f.taylor xLim).coeff f.natDegree ≠ 0
          rw [taylor_coeff_natDegree, hmonic.leadingCoeff]
          exact one_ne_zero⟩
      -- Each pair (k₁, k₂) with k₁ ≠ k₂ has at most one crossing δ
      let B : Set Γ := ⋃ k₁ ∈ Kact, ⋃ k₂ ∈ Kact,
        {γ : Γ | k₁ ≠ k₂ ∧ (e k₁).order + k₁ • γ = (e k₂).order + k₂ • γ}
      have hB_fin : B.Finite := by
        refine Kact.finite_toSet.biUnion fun k₁ _ => Kact.finite_toSet.biUnion fun k₂ _ => ?_
        by_cases hne : k₁ = k₂
        · simp [hne]
        · refine Set.Subsingleton.finite fun γ₁ h₁ γ₂ h₂ => ?_
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hk : 0 < k₂ - k₁ := Nat.sub_pos_of_lt hlt
            have h1' : (k₂ - k₁) • γ₁ + (e k₂).order = (e k₁).order := by
              have hsplit : k₂ • γ₁ = k₁ • γ₁ + (k₂ - k₁) • γ₁ := by
                rw [← add_nsmul, Nat.add_sub_cancel' (le_of_lt hlt)]
              have eq1' : (e k₁).order + k₁ • γ₁ = ((e k₂).order + (k₂ - k₁) • γ₁) + k₁ • γ₁ := by
                calc (e k₁).order + k₁ • γ₁ = (e k₂).order + (k₁ • γ₁ + (k₂ - k₁) • γ₁) := by
                        rw [← hsplit]; exact h₁.2
                  _ = ((e k₂).order + (k₂ - k₁) • γ₁) + k₁ • γ₁ := by abel
              rw [add_comm ((e k₂).order)] at eq1'
              exact (add_right_cancel eq1').symm
            have h2' : (k₂ - k₁) • γ₂ + (e k₂).order = (e k₁).order := by
              have hsplit : k₂ • γ₂ = k₁ • γ₂ + (k₂ - k₁) • γ₂ := by
                rw [← add_nsmul, Nat.add_sub_cancel' (le_of_lt hlt)]
              have eq2' : (e k₁).order + k₁ • γ₂ = ((e k₂).order + (k₂ - k₁) • γ₂) + k₁ • γ₂ := by
                calc (e k₁).order + k₁ • γ₂ = (e k₂).order + (k₁ • γ₂ + (k₂ - k₁) • γ₂) := by
                        rw [← hsplit]; exact h₂.2
                  _ = ((e k₂).order + (k₂ - k₁) • γ₂) + k₁ • γ₂ := by abel
              rw [add_comm ((e k₂).order)] at eq2'
              exact (add_right_cancel eq2').symm
            exact nsmul_cancel_order hk (add_right_cancel (h1'.trans h2'.symm))
          · have hk : 0 < k₁ - k₂ := Nat.sub_pos_of_lt hgt
            have h1' : (k₁ - k₂) • γ₁ + (e k₁).order = (e k₂).order := by
              have hsplit : k₁ • γ₁ = k₂ • γ₁ + (k₁ - k₂) • γ₁ := by
                rw [← add_nsmul, Nat.add_sub_cancel' (le_of_lt hgt)]
              have eq1' : ((e k₁).order + (k₁ - k₂) • γ₁) + k₂ • γ₁ = (e k₂).order + k₂ • γ₁ := by
                calc ((e k₁).order + (k₁ - k₂) • γ₁) + k₂ • γ₁
                    = (e k₁).order + (k₂ • γ₁ + (k₁ - k₂) • γ₁) := by abel
                  _ = (e k₂).order + k₂ • γ₁ := by rw [← hsplit]; exact h₁.2
              rw [add_comm ((e k₁).order)] at eq1'
              exact add_right_cancel eq1'
            have h2' : (k₁ - k₂) • γ₂ + (e k₁).order = (e k₂).order := by
              have hsplit : k₁ • γ₂ = k₂ • γ₂ + (k₁ - k₂) • γ₂ := by
                rw [← add_nsmul, Nat.add_sub_cancel' (le_of_lt hgt)]
              have eq2' : ((e k₁).order + (k₁ - k₂) • γ₂) + k₂ • γ₂ = (e k₂).order + k₂ • γ₂ := by
                calc ((e k₁).order + (k₁ - k₂) • γ₂) + k₂ • γ₂
                    = (e k₁).order + (k₂ • γ₂ + (k₁ - k₂) • γ₂) := by abel
                  _ = (e k₂).order + k₂ • γ₂ := by rw [← hsplit]; exact h₂.2
              rw [add_comm ((e k₁).order)] at eq2'
              exact add_right_cancel eq2'
            exact nsmul_cancel_order hk (add_right_cancel (h1'.trans h2'.symm))
      let Mbad : Set (HahnSeries Γ K) := {x ∈ M | ∃ hx : x ∈ M, δ x hx ∈ B}
      have hMbad_fin : Mbad.Finite := by
        let fδ : HahnSeries Γ K → Γ := fun x => if hx : x ∈ M then δ x hx else 0
        have hinj : Set.InjOn fδ Mbad := by
          intro x hxM' y hyM' heq
          have hx : x ∈ M := hxM'.1
          have hy : y ∈ M := hyM'.1
          simp only [fδ, dif_pos hx, dif_pos hy] at heq
          by_contra hne
          rcases lt_or_gt_of_ne (hM.1 x hx y hy hne) with hlt | hgt
          · exact ne_of_lt (hδ_mono x hx y hy hlt) heq
          · exact ne_of_gt (hδ_mono y hy x hx hgt) heq
        have himg_sub : fδ '' Mbad ⊆ B := by
          rintro _ ⟨x, ⟨hx, hx', hxB⟩, rfl⟩
          simpa [fδ, dif_pos hx] using hxB
        exact Set.Finite.of_finite_image (hB_fin.subset himg_sub) hinj
      -- Pick xstar ∈ M strictly above x₀ and all of Mbad
      let Sfin : Finset (HahnSeries Γ K) := insert x₀ hMbad_fin.toFinset
      have hSfin_sub : ∀ s ∈ Sfin, s ∈ M := fun s hs => by
        rcases Finset.mem_insert.mp hs with rfl | hmem
        · exact hx₀M
        · exact (hMbad_fin.mem_toFinset.mp hmem).1
      obtain ⟨smax, hsmax, hsmax_ge⟩ := Sfin.exists_max_image ord ⟨x₀, Finset.mem_insert_self _ _⟩
      obtain ⟨xstar, hxstarM, hxstar_gt⟩ := hex_gt smax (hSfin_sub smax hsmax)
      obtain ⟨ystar, hystarM, hystar_gt⟩ := hex_gt xstar hxstarM
      have hord_eval : ∀ (z : HahnSeries Γ K) (hz : z ∈ M),
          ord xLim < ord z → δ z hz ∉ B →
          ∃ k ∈ Kact, ord xLim = (e k).order + k • δ z hz ∧
            ∀ j ∈ Kact, (e k).order + k • δ z hz ≤ (e j).order + j • δ z hz := by
        intro z hz hlt_z hnotB
        have hdiff_ord : (f.eval z - f.eval xLim).orderTop = ord xLim := by
          rw [show f.eval z - f.eval xLim = -(f.eval xLim - f.eval z) from (neg_sub _ _).symm,
            orderTop_neg, show f.eval xLim - f.eval z = f.eval xLim + (-f.eval z) from sub_eq_add_neg _ _,
            orderTop_add_eq_left (by rw [orderTop_neg, ord_eq xLim, ord_eq z]; exact WithTop.coe_lt_coe.mpr hlt_z),
            ord_eq xLim]
        have hdiff_eq : f.eval z - f.eval xLim = ∑ k ∈ Kact, e k * (z - xLim) ^ k := by
          have ht : f.eval z = (f.taylor xLim).eval (z - xLim) := by
            have := Polynomial.taylor_eval xLim f (z - xLim)
            simpa [sub_add_cancel] using this.symm
          rw [ht, eval_eq_sum_range, Polynomial.natDegree_taylor]
          rw [show Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) from by
            ext k; simp [Finset.mem_range, Finset.mem_Icc]; omega]
          rw [Finset.sum_insert (by simp)]
          have he0 : e 0 = f.eval xLim := Polynomial.taylor_coeff_zero xLim f
          change e 0 * (z - xLim) ^ 0 + ∑ k ∈ Finset.Icc 1 d, e k * (z - xLim) ^ k - f.eval xLim = _
          rw [pow_zero, mul_one, he0, add_sub_cancel_left]
          exact (Finset.sum_filter_of_ne (p := fun k => e k ≠ 0)
            (fun k _ hne hek => hne (by simp [hek]))).symm
        have hterm_ord : ∀ k ∈ Kact,
            (e k * (z - xLim) ^ k).orderTop = ((e k).order + k • δ z hz : Γ) := fun k hk => by
          have hswap : (z - xLim).orderTop = δ z hz := by
            rw [show z - xLim = -(xLim - z) from (neg_sub _ _).symm, orderTop_neg, hxLim_ord z hz]
          rw [orderTop_mul, orderTop_eq_coe_order (Finset.mem_filter.mp hk).2,
            orderTop_pow_eq, hswap]
          simp [WithTop.coe_add, WithTop.coe_nsmul]
        obtain ⟨k, hk, hkmin⟩ := Kact.exists_min_image (fun j => (e j).order + j • δ z hz) ⟨d, hd_act⟩
        have huniq : ∀ j ∈ Kact, j ≠ k →
            (e k * (z - xLim) ^ k).orderTop < (e j * (z - xLim) ^ j).orderTop := fun j hj hjk => by
          rw [hterm_ord k hk, hterm_ord j hj]
          refine WithTop.coe_lt_coe.mpr (lt_of_le_of_ne (hkmin j hj) fun heq => hnotB ?_)
          exact Set.mem_iUnion₂.mpr ⟨k, hk, Set.mem_iUnion₂.mpr ⟨j, hj, ⟨hjk.symm, heq⟩⟩⟩
        have hk_ne0 : e k * (z - xLim) ^ k ≠ 0 := by
          intro h0
          have := hterm_ord k hk
          rw [h0, orderTop_zero] at this
          exact WithTop.top_ne_coe this
        have hsum_ord := orderTop_sum_eq_unique Kact (fun j => e j * (z - xLim) ^ j) hk hk_ne0 huniq
        rw [← hdiff_eq, hdiff_ord, hterm_ord k hk] at hsum_ord
        exact ⟨k, hk, WithTop.coe_injective hsum_ord, hkmin⟩
      have hxstar_notB : δ xstar hxstarM ∉ B := fun hB => by
        have hmem : xstar ∈ Sfin := Finset.mem_insert_of_mem
          (hMbad_fin.mem_toFinset.mpr ⟨hxstarM, hxstarM, hB⟩)
        exact not_lt_of_ge (hsmax_ge xstar hmem) hxstar_gt
      have hystar_notB : δ ystar hystarM ∉ B := fun hB => by
        have hmem : ystar ∈ Sfin := Finset.mem_insert_of_mem
          (hMbad_fin.mem_toFinset.mpr ⟨hystarM, hystarM, hB⟩)
        exact not_lt_of_ge (hsmax_ge ystar hmem) (lt_trans hxstar_gt hystar_gt)
      have hxstar_gt0 : ord xLim < ord xstar :=
        lt_of_le_of_lt hle (lt_of_le_of_lt (hsmax_ge x₀ (Finset.mem_insert_self _ _)) hxstar_gt)
      have hystar_gt0 : ord xLim < ord ystar := lt_trans hxstar_gt0 hystar_gt
      obtain ⟨k₁, hk₁, heq₁, hmin₁⟩ := hord_eval xstar hxstarM hxstar_gt0 hxstar_notB
      obtain ⟨k₂, hk₂, heq₂, _⟩ := hord_eval ystar hystarM hystar_gt0 hystar_notB
      have hδ_lt : δ xstar hxstarM < δ ystar hystarM := hδ_mono xstar hxstarM ystar hystarM hystar_gt
      have hk₂_pos : 0 < k₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).1
      have hstrict : (e k₁).order + k₁ • δ xstar hxstarM < (e k₂).order + k₂ • δ ystar hystarM :=
        lt_of_le_of_lt (hmin₁ k₂ hk₂)
          (add_lt_add_right (nsmul_strict_mono hk₂_pos hδ_lt) _)
      exact ne_of_lt hstrict (heq₁.symm.trans heq₂)
    refine hno_ext xLim hgt_lim ?_
    intro x hxM y hyM hxy
    rw [hxLim_ord y hyM, hδ_spec x hxM y hyM hxy]
    exact WithTop.coe_lt_coe.mpr (hδ_mono x hxM y hyM hxy)

end AlgClosed

section Universality

lemma aleph0_lt_card_hahnSeries {K : Type u} [Field K]
    {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Nontrivial Γ]
    (hdiv : ∀ (n : ℤ) (α : Γ), n ≠ 0 → ∃ γ : Γ, n • γ = α) :
    ℵ₀ < Cardinal.mk (HahnSeries Γ K) := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : Γ)
  have ⟨g, hgpos⟩ : ∃ g : Γ, 0 < g := by
    rcases lt_or_gt_of_ne hg₀ with hlt | hgt
    · exact ⟨-g₀, neg_pos.mpr hlt⟩
    · exact ⟨g₀, hgt⟩
  let half (x : Γ) : Γ := (hdiv 2 x (by norm_num)).choose
  have half_spec : ∀ x : Γ, (2 : ℕ) • half x = x := fun x => by
    have := (hdiv 2 x (by norm_num)).choose_spec
    show (2 : ℕ) • (hdiv 2 x (by norm_num)).choose = x
    rw [← natCast_zsmul]
    exact this
  have half_pos : ∀ x : Γ, 0 < x → 0 < half x := fun x hx => by
    by_contra hle
    push Not at hle
    have : (2 : ℕ) • half x ≤ 0 := by rw [two_nsmul]; exact add_nonpos hle hle
    rw [half_spec] at this
    exact not_lt_of_ge this hx
  let d : ℕ → Γ := Nat.rec g fun _ prev => half prev
  have hd_pos : ∀ n, 0 < d n := fun n => by
    induction n with
    | zero => exact hgpos
    | succ n ih => exact half_pos (d n) ih
  let a : ℕ → Γ := Nat.rec 0 fun n prev => prev + d (n + 1)
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    change a n < a n + d (n + 1)
    exact lt_add_of_pos_right _ (hd_pos (n + 1))
  let φ : (ℕ → Bool) → HahnSeries Γ K := fun b =>
    { coeff := fun x => @ite K (∃ n, a n = x ∧ b n = true) (Classical.propDecidable _) 1 0
      isPWO_support' := by
        rw [Set.isPWO_iff_isWF]
        refine (isWF_range_strictMono ha_mono).mono fun x hx => ?_
        rw [Function.mem_support] at hx
        by_contra hnr
        exact hx (if_neg fun ⟨n, hn, _⟩ => hnr ⟨n, hn⟩) }
  have hφ_inj : Function.Injective φ := fun b₁ b₂ h => by
    funext n
    have hc := congrArg (fun s : HahnSeries Γ K => s.coeff (a n)) h
    have hiff₁ : (∃ m, a m = a n ∧ b₁ m = true) ↔ b₁ n = true :=
      ⟨fun ⟨m, hm, hb⟩ => by rwa [ha_mono.injective hm] at hb, fun hb => ⟨n, rfl, hb⟩⟩
    have hiff₂ : (∃ m, a m = a n ∧ b₂ m = true) ↔ b₂ n = true :=
      ⟨fun ⟨m, hm, hb⟩ => by rwa [ha_mono.injective hm] at hb, fun hb => ⟨n, rfl, hb⟩⟩
    have hc' : (if ∃ m, a m = a n ∧ b₁ m = true then (1 : K) else 0) =
        (if ∃ m, a m = a n ∧ b₂ m = true then (1 : K) else 0) := by
      simpa [φ] using hc
    simp only [hiff₁, hiff₂] at hc'
    cases h1 : b₁ n <;> cases h2 : b₂ n <;> simp_all
  have h2pow : (2 : Cardinal.{u}) ^ ℵ₀ ≤ Cardinal.mk (HahnSeries Γ K) := by
    have hcard_fn : Cardinal.mk (ℕ → ULift.{u} Bool) = (2 : Cardinal.{u}) ^ ℵ₀ := by
      simp [Cardinal.mk_pi, Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.mk_nat]
    rw [← hcard_fn]
    refine Cardinal.mk_le_of_injective (f := fun b : ℕ → ULift.{u} Bool => φ (fun n => (b n).down)) ?_
    intro b₁ b₂ h
    funext n
    have := congrFun (hφ_inj h) n
    exact ULift.ext _ _ this
  exact lt_of_lt_of_le (Cardinal.cantor ℵ₀) h2pow

lemma card_algClosure_eq {F : Type u} [Field F] (hinf : Infinite F) :
    Cardinal.mk (AlgebraicClosure F) = Cardinal.mk F := by
  classical
  refine le_antisymm ?_ (Cardinal.mk_le_of_injective (algebraMap F (AlgebraicClosure F)).injective)
  let L := AlgebraicClosure F
  let P := {p : F[X] // p ≠ 0}
  let φ : L → Σ p : P, {x : L // x ∈ (p.1.map (algebraMap F L)).roots} := fun x =>
    let hx := Algebra.IsIntegral.isIntegral (R := F) x
    let p := hx.choose
    ⟨⟨p, hx.choose_spec.1.ne_zero⟩, ⟨x, by
      rw [Polynomial.mem_roots (hx.choose_spec.1.map _).ne_zero, Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      exact hx.choose_spec.2⟩⟩
  have hφ_inj : Function.Injective φ := fun x y h =>
    congrArg (fun t => t.2.1) h
  have hP_le : Cardinal.mk P ≤ Cardinal.mk F := by
    have h1 : Cardinal.mk P ≤ Cardinal.mk F[X] := Cardinal.mk_le_of_injective Subtype.val_injective
    have h2 : Cardinal.mk F[X] ≤ Cardinal.mk F := by
      rw [Polynomial.cardinalMk_eq_max]
      simp [Cardinal.aleph0_le_mk]
    exact h1.trans h2
  have hfiber_le : ∀ p : P, Cardinal.mk {x : L // x ∈ (p.1.map (algebraMap F L)).roots} ≤ ℵ₀ :=
    fun p => by
      have : Fintype {x : L // x ∈ (p.1.map (algebraMap F L)).roots} :=
        Fintype.ofFinset (p.1.map (algebraMap F L)).roots.toFinset fun x => Multiset.mem_toFinset
      exact le_of_lt (Cardinal.lt_aleph0_of_finite _)
  calc Cardinal.mk L
      ≤ Cardinal.mk (Σ p : P, {x : L // x ∈ (p.1.map (algebraMap F L)).roots}) :=
        Cardinal.mk_le_of_injective hφ_inj
    _ = Cardinal.sum (fun p : P => Cardinal.mk {x : L // x ∈ (p.1.map (algebraMap F L)).roots}) :=
        Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : P => (ℵ₀ : Cardinal.{u})) := Cardinal.sum_le_sum _ _ hfiber_le
    _ = Cardinal.mk P * ℵ₀ := by simp
    _ ≤ Cardinal.mk F * ℵ₀ := mul_le_mul' hP_le le_rfl
    _ = Cardinal.mk F :=
        Cardinal.mul_eq_left (Cardinal.aleph0_le_mk F) (Cardinal.aleph0_le_mk F)
          Cardinal.aleph0_ne_zero

theorem universality {K : Type u} [Field K] [IsAlgClosed K]
    {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Nontrivial Γ]
    (hdiv : ∀ (n : ℤ) (α : Γ), n ≠ 0 → ∃ γ : Γ, n • γ = α)
    (F' : Type u) [Field F'] (hchar : ringChar F' = ringChar K)
    (hcard : Cardinal.mk F' = Cardinal.mk (HahnSeries Γ K)) :
    Nonempty (F' →+* HahnSeries Γ K) := by
  letI : IsAlgClosed (HahnSeries Γ K) := hahnSeries_isAlgClosed hdiv
  have hK_uncount : ℵ₀ < Cardinal.mk (HahnSeries Γ K) := aleph0_lt_card_hahnSeries hdiv
  have hF'_inf : Infinite F' :=
    Cardinal.infinite_iff.mpr (hcard ▸ le_of_lt hK_uncount)
  let L := AlgebraicClosure F'
  have hcard_L : Cardinal.mk L = Cardinal.mk (HahnSeries Γ K) :=
    (card_algClosure_eq hF'_inf).trans hcard
  let p := ringChar K
  have : CharP K p := ringChar.charP K
  have : CharP F' p := by
    change CharP F' (ringChar K)
    rw [← hchar]
    exact ringChar.charP F'
  have : CharP (HahnSeries Γ K) p :=
    (RingHom.charP_iff_charP (HahnSeries.C : K →+* HahnSeries Γ K) p).mp inferInstance
  have : CharP L p :=
    (RingHom.charP_iff_charP (algebraMap F' L) p).mp inferInstance
  have hL_uncount : ℵ₀ < Cardinal.mk L := by rwa [hcard_L]
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_char_eq p hL_uncount (Cardinal.eq.mp hcard_L)
  exact ⟨e.toRingHom.comp (algebraMap F' L)⟩

end Universality

end OMA_mo_263883_proof

theorem OMA.solution : type_of% @OMA.S_mo_263883.main :=
  fun hdiv => ⟨OMA_mo_263883_proof.hahnSeries_isAlgClosed hdiv,
    OMA_mo_263883_proof.universality hdiv⟩
