import OMAStatements.S_mo_474586

open Filter Topology BoundedContinuousFunction

namespace OMAC

abbrev L := ℕ →ᵇ ℝ

lemma not_countable_bool_seq : ¬ (Set.univ : Set (ℕ → Bool)).Countable := by
  intro h
  haveI := Set.countable_univ_iff.1 h
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hs (fun n => !(s n n))
  have := congrFun hk k
  cases h' : s k k <;> simp [h'] at this

def c0 : Submodule ℝ L where
  carrier := {f | Tendsto (⇑f) cofinite (𝓝 0)}
  add_mem' := by
    intro a b ha hb
    show Tendsto (fun n => (a + b) n) _ _
    simpa using ha.add hb
  zero_mem' := by
    show Tendsto (fun n => (0 : L) n) _ _
    simp
  smul_mem' := by
    intro c f hf
    simpa using hf.const_mul c

lemma mem_c0 {f : L} : f ∈ c0 ↔ Tendsto (⇑f) cofinite (𝓝 0) := Iff.rfl

lemma c0_closed : IsClosed (c0 : Set L) := by
  have : (c0 : Set L) = Set.range (ZeroAtInftyContinuousMap.toBCF : ZeroAtInftyContinuousMap ℕ ℝ → L) := by
    ext f
    constructor
    · intro hf
      refine ⟨⟨f.toContinuousMap, ?_⟩, ?_⟩
      · rw [Filter.cocompact_eq_cofinite]; exact hf
      · ext n; rfl
    · rintro ⟨g, rfl⟩
      have := g.zero_at_infty'
      rw [Filter.cocompact_eq_cofinite] at this
      exact this
  rw [this]; exact ZeroAtInftyContinuousMap.isClosed_range_toBCF

lemma tail_bound (φ : L →L[ℝ] ℝ) (hφ : ∀ f ∈ c0, φ f = 0) (g : L) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ n, N ≤ n → |g n| ≤ B) : |φ g| ≤ ‖φ‖ * B := by
  let c : L := ofNormedAddCommGroupDiscrete (fun n => if n < N then g n else 0) ‖g‖ (by
    intro n; split_ifs
    · exact g.norm_coe_le_norm n
    · simp)
  have hc : c ∈ c0 := by
    rw [mem_c0]
    apply tendsto_const_nhds.congr'
    have : {n : ℕ | n < N}.Finite := Set.finite_lt_nat N
    filter_upwards [this.compl_mem_cofinite] with n hn
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hn
    simp [c, hn]
  have h1 : φ g = φ (g - c) := by rw [map_sub, hφ c hc, sub_zero]
  have h2 : ‖g - c‖ ≤ B := by
    refine (BoundedContinuousFunction.norm_le hB).2 ?_
    intro n
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, c,
      coe_ofNormedAddCommGroupDiscrete]
    split_ifs with h
    · simp [hB]
    · simpa [Real.norm_eq_abs] using hg n (not_lt.1 h)
  rw [h1, ← Real.norm_eq_abs]
  calc ‖φ (g - c)‖ ≤ ‖φ‖ * ‖g - c‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * B := by gcongr


def pre (x : ℕ → Bool) (k : ℕ) : List Bool := List.ofFn (fun i : Fin k => x i)

def A (x : ℕ → Bool) : Set ℕ := Set.range (fun k => Encodable.encode (pre x k))

lemma pre_eq {x y : ℕ → Bool} {k l : ℕ} (h : pre x k = pre y l) :
    k = l ∧ ∀ i < k, x i = y i := by
  have hl : k = l := by simpa [pre] using congrArg List.length h
  subst hl
  refine ⟨rfl, fun i hi => ?_⟩
  have := congrArg (fun L : List Bool => L[i]?) h
  simpa [pre, hi] using this

lemma A_infinite (x : ℕ → Bool) : (A x).Infinite := by
  apply Set.infinite_range_of_injective
  intro k l h
  exact (pre_eq (Encodable.encode_injective h)).1

lemma A_inter_finite {x y : ℕ → Bool} (hxy : x ≠ y) : (A x ∩ A y).Finite := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
  apply ((Finset.range (j+1)).finite_toSet.image (fun k => Encodable.encode (pre x k))).subset
  rintro n ⟨⟨k, rfl⟩, ⟨l, hl⟩⟩
  have h := pre_eq (Encodable.encode_injective hl)
  refine ⟨k, ?_, rfl⟩
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hk
  exact hj (h.2 j (by omega)).symm

open Classical in
noncomputable def u (x : ℕ → Bool) : L :=
  ofNormedAddCommGroupDiscrete (fun n => if n ∈ A x then (1:ℝ) else 0) 1 (by
    intro n; split_ifs <;> simp)

open Classical in
lemma u_apply (x : ℕ → Bool) (n : ℕ) : u x n = if n ∈ A x then (1:ℝ) else 0 := by
  simp [u]

lemma u_not_mem (x : ℕ → Bool) : u x ∉ c0 := by
  intro h
  rw [mem_c0] at h
  have := h (Metric.ball_mem_nhds (0:ℝ) one_pos)
  rw [Filter.mem_map, Filter.mem_cofinite] at this
  apply A_infinite x
  apply this.subset
  intro n hn
  simp [u_apply, hn]


lemma sum_bound (φ : L →L[ℝ] ℝ) (hφ : ∀ f ∈ c0, φ f = 0) (F : Finset (ℕ → Bool))
    (s : (ℕ → Bool) → ℝ) (hs : ∀ x, |s x| ≤ 1) :
    |φ (∑ x ∈ F, s x • u x)| ≤ ‖φ‖ := by
  have hfin : (⋃ p ∈ (F.offDiag : Set ((ℕ → Bool) × (ℕ → Bool))), A p.1 ∩ A p.2).Finite := by
    refine Set.Finite.biUnion F.offDiag.finite_toSet ?_
    intro p hp
    have hp' := Finset.mem_offDiag.1 hp
    exact A_inter_finite hp'.2.2
  obtain ⟨N0, hN0⟩ := hfin.bddAbove
  have := tail_bound φ hφ (∑ x ∈ F, s x • u x) (N0 + 1) 1 zero_le_one ?_
  · simpa using this
  intro n hn
  have hnot : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → n ∈ A x → n ∉ A y := by
    intro x hx y hy hxy h1 h2
    have : n ∈ (⋃ p ∈ (F.offDiag : Set ((ℕ → Bool) × (ℕ → Bool))), A p.1 ∩ A p.2) := by
      simp only [Set.mem_iUnion]
      exact ⟨(x, y), by simp [hx, hy, hxy], h1, h2⟩
    have := hN0 this
    omega
  have hg : (∑ x ∈ F, s x • u x) n = ∑ x ∈ F, s x * u x n := by
    simp [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  rw [hg]
  by_cases hex : ∃ x ∈ F, n ∈ A x
  · obtain ⟨x, hx, hxn⟩ := hex
    rw [Finset.sum_eq_single_of_mem x hx]
    · rw [u_apply, if_pos hxn, mul_one]; exact hs x
    · intro y hy hyx
      rw [u_apply, if_neg (hnot x hx y hy (Ne.symm hyx) hxn), mul_zero]
  · simp only [not_exists, not_and] at hex
    rw [Finset.sum_eq_zero]
    · simp
    · intro y hy
      rw [u_apply, if_neg (hex y hy), mul_zero]

lemma fin_level (φ : L →L[ℝ] ℝ) (hφ : ∀ f ∈ c0, φ f = 0) (m : ℕ) :
    {x | 1 / ((m:ℝ) + 1) < |φ (u x)|}.Finite := by
  by_contra hinf
  obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈((m:ℝ)+1) * ‖φ‖⌉₊ + 1)
  have hne : F.Nonempty := by
    rw [← Finset.card_pos, hcard]; omega
  let s : (ℕ → Bool) → ℝ := fun x => if 0 ≤ φ (u x) then 1 else -1
  have hs : ∀ x, |s x| ≤ 1 := by intro x; simp only [s]; split_ifs <;> simp
  have hb := sum_bound φ hφ F s hs
  have heq : φ (∑ x ∈ F, s x • u x) = ∑ x ∈ F, |φ (u x)| := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [s]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hlt : ∑ x ∈ F, 1 / ((m:ℝ) + 1) < ∑ x ∈ F, |φ (u x)| :=
    Finset.sum_lt_sum_of_nonempty hne fun x hx => hF hx
  rw [Finset.sum_const, hcard, nsmul_eq_mul, ← heq] at hlt
  have h3 := hlt.trans_le ((le_abs_self _).trans hb)
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have h4 : ((⌈((m:ℝ)+1) * ‖φ‖⌉₊ + 1 : ℕ) : ℝ) < ((m:ℝ)+1) * ‖φ‖ := by
    rw [mul_one_div, div_lt_iff₀ hm] at h3; linarith
  have h5 := Nat.le_ceil (((m:ℝ)+1) * ‖φ‖)
  push_cast at h4
  linarith

lemma count (φ : L →L[ℝ] ℝ) (hφ : ∀ f ∈ c0, φ f = 0) : {x | φ (u x) ≠ 0}.Countable := by
  refine Set.Countable.mono ?_ (Set.countable_iUnion fun m => (fin_level φ hφ m).countable)
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
  exact Set.mem_iUnion.2 ⟨m, hm⟩

lemma no_proj (P : L →L[ℝ] L) (h1 : ∀ f, P f ∈ c0) (h2 : ∀ f ∈ c0, P f = f) : False := by
  let φ : ℕ → L →L[ℝ] ℝ := fun n => (evalCLM ℝ n).comp (ContinuousLinearMap.id ℝ L - P)
  have hφ : ∀ n, ∀ f ∈ c0, φ n f = 0 := by
    intro n f hf
    simp [φ, h2 f hf]
  have hc : (⋃ n, {x | φ n (u x) ≠ 0}).Countable := Set.countable_iUnion fun n => count _ (hφ n)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ n, {x | φ n (u x) ≠ 0} := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact not_countable_bool_seq (hc.mono fun x _ => hall x)
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hx
  apply u_not_mem x
  have : u x = P (u x) := by
    ext n
    have := hx n
    simp [φ] at this
    linarith
  rw [this]; exact h1 _

lemma Y_not_cc (π : (L × c0) →L[ℝ] (c0.prod (⊤ : Submodule ℝ c0)))
    (hπ : ∀ x : c0.prod (⊤ : Submodule ℝ c0), π x = x) : False := by
  let P : L →L[ℝ] L := (ContinuousLinearMap.fst ℝ L c0).comp
    ((Submodule.subtypeL _).comp (π.comp (ContinuousLinearMap.inl ℝ L c0)))
  apply no_proj P
  · intro f; exact (π (f,0)).2.1
  · intro f hf
    have := hπ ⟨(f,0), by simp [Submodule.mem_prod, hf]⟩
    simp [P, this]

end OMAC

open OMAC in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474586.main) := by
  intro H
  haveI : CompleteSpace c0 := c0_closed.completeSpace_coe
  let Y : Submodule ℝ (L × c0) := c0.prod ⊤
  have hY : IsClosed (Y : Set (L × c0)) := by
    have : (Y : Set (L × c0)) = (c0 : Set L) ×ˢ Set.univ := by
      ext p; simp [Y]
    rw [this]; exact c0_closed.prod isClosed_univ
  let sw : Y → Y := fun y => ⟨(y.1.2.1, ⟨y.1.1, y.2.1⟩), by simp [Y, Submodule.mem_prod]⟩
  have hsw : Continuous sw := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    · exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  let e : Y ≃ₗ[ℝ] Y :=
    { toFun := sw
      invFun := sw
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl
      left_inv := fun a => rfl
      right_inv := fun a => rfl }
  let α : Y ≃L[ℝ] Y := { e with continuous_toFun := hsw, continuous_invFun := hsw }
  refine (fun hb => ?_) (H (L × c0) Y Y hY hY ?nf1 ?nf2 α (OrderIso.refl _) (fun M h => h))
  obtain ⟨β, hβ⟩ := hb
  let P : L →L[ℝ] L := c0.subtypeL.comp ((ContinuousLinearMap.snd ℝ L c0).comp
    ((β.symm : (L × c0) →L[ℝ] (L × c0)).comp (ContinuousLinearMap.inl ℝ L c0)))
  apply no_proj P
  · intro f; exact ((β.symm (f,0)).2).2
  · intro f hf
    have h : β ((0:L), ⟨f, hf⟩) = (f, 0) := hβ ⟨((0:L), ⟨f, hf⟩), by simp [Y, Submodule.mem_prod]⟩
    have h2 : β.symm (f, 0) = ((0:L), ⟨f, hf⟩) := by
      rw [ContinuousLinearEquiv.symm_apply_eq]; exact h.symm
    simp [P, h2]
  case nf1 => intro hfd; obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient (hq := hfd) hY; exact Y_not_cc π hπ
  case nf2 => intro hfd; obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient (hq := hfd) hY; exact Y_not_cc π hπ
