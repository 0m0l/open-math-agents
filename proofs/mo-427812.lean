import OMAStatements.S_mo_427812
import Mathlib
open OMA.S_mo_427812 MvPolynomial
namespace HilbertProof
noncomputable section
variable {r : ℕ} (w : Fin r → ℕ)

def exps (s : Finset (Fin r)) (n : ℕ) : Set (Fin r →₀ ℕ) :=
  {d | Finsupp.weight w d = n ∧ ∀ j ∈ s, d j = 0}

def countSeries (s : Finset (Fin r)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((exps w s n).ncard : ℚ)

lemma count_empty (hw : ∀ i, 0 < w i) :
    countSeries w ∅ = poincareSeries (weightedHomogeneousSubmodule ℚ w) := by
  ext n
  let t := {d : Fin r →₀ ℕ | Finsupp.weight w d = n}
  let : Fintype t := (Finsupp.finite_of_nat_weight_eq w (fun i => (hw i).ne') n).fintype
  have he : exps w ∅ n = t := by ext d; simp [exps, t]
  simp only [countSeries, poincareSeries, PowerSeries.coeff_mk, he]
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := ℚ) (S := ℚ) t).finrank_eq,
    Module.finrank_finsupp_self, Set.ncard_def, Set.encard_eq_coe_toFinset_card]
  simp
  rfl

lemma count_full : countSeries w Finset.univ = 1 := by
  ext n
  have he : exps w Finset.univ n = if n = 0 then {0} else ∅ := by
    ext d
    have hz : (∀ j, d j = 0) ↔ d = 0 := by simp [DFunLike.ext_iff]
    by_cases h : n = 0
    · simp [exps, h, hz]
      exact fun he => by simp [he]
    · simp [exps, h, hz]
      rintro hd rfl
      simp at hd
      exact h hd.symm
  simp only [countSeries, PowerSeries.coeff_mk, he, PowerSeries.coeff_one]
  split <;> simp

lemma count_step (hw : ∀ i, 0 < w i) (s : Finset (Fin r)) (i : Fin r) (hi : i ∉ s) :
    (1 - PowerSeries.X ^ w i) * countSeries w s = countSeries w (insert i s) := by
  classical
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [countSeries, PowerSeries.coeff_mk]
  let e : Fin r →₀ ℕ := Finsupp.single i 1
  have we : Finsupp.weight w e = w i := by simp [e, Finsupp.weight_single]
  have ei : e i = 1 := by simp [e]
  have es (j) (hj : j ∈ s) : e j = 0 :=
    Finsupp.single_eq_of_ne (by rintro rfl; contradiction)
  have cut (d : Fin r →₀ ℕ) (hd : d ∈ exps w s n) (hne : d i ≠ 0) :
      w i ≤ n ∧ d - e ∈ exps w s (n - w i) ∧ d - e + e = d := by
    have le : e ≤ d := by
      intro j
      by_cases h : i = j
      · subst j; rw [ei]; omega
      · simp [e, h]
    have eq := tsub_add_cancel_of_le le
    have h := congrArg (Finsupp.weight w) eq
    rw [map_add, we, hd.1] at h
    exact ⟨by omega, ⟨by omega, fun j hj => by simp [hd.2 j hj]⟩, eq⟩
  have fin (u m) : (exps w u m).Finite :=
    (Finsupp.finite_of_nat_weight_eq w (fun j => (hw j).ne') m).subset fun _ hd => hd.1
  by_cases hn : w i ≤ n
  · rw [if_pos hn]
    let f := fun d => d + e
    have h : exps w s n = exps w (insert i s) n ∪ f '' exps w s (n - w i) := by
      ext d
      constructor
      · intro hd
        by_cases h : d i = 0
        · exact Or.inl ⟨hd.1, by simpa using And.intro h hd.2⟩
        · exact Or.inr ⟨_, (cut d hd h).2.1, (cut d hd h).2.2⟩
      · rintro (hd | ⟨a, ha, rfl⟩)
        · exact ⟨hd.1, fun j hj => hd.2 j (Finset.mem_insert_of_mem hj)⟩
        · exact ⟨by simp [f, map_add, ha.1, we, Nat.sub_add_cancel hn],
            fun j hj => by simp [f, ha.2 j hj, es j hj]⟩
    have dis : Disjoint (exps w (insert i s) n) (f '' exps w s (n - w i)) := by
      rw [Set.disjoint_left]
      rintro _ hd ⟨a, _, rfl⟩
      have := hd.2 i (Finset.mem_insert_self ..)
      simp [f, ei] at this
    rw [h, Set.ncard_union_eq dis (fin _ _) ((fin _ _).image f),
      Set.ncard_image_of_injective _ (show Function.Injective f from fun _ _ h => add_right_cancel h)]
    simp
  · have h : exps w s n = exps w (insert i s) n := by
      ext d
      exact ⟨fun hd => ⟨hd.1, by
        have h : d i = 0 := by by_contra he; exact hn (cut d hd he).1
        simpa using And.intro h hd.2⟩,
        fun hd => ⟨hd.1, fun j hj => hd.2 j (Finset.mem_insert_of_mem hj)⟩⟩
    rw [if_neg hn, sub_zero, h]

lemma first (hw : ∀ i, 0 < w i) :
    ((∏ i, (1 - (Polynomial.X : Polynomial ℚ) ^ w i) : Polynomial ℚ) : PowerSeries ℚ) *
      poincareSeries (weightedHomogeneousSubmodule ℚ w) = 1 := by
  have aux (s : Finset (Fin r)) :
      ((∏ i ∈ s, (1 - (Polynomial.X : Polynomial ℚ) ^ w i) : Polynomial ℚ) : PowerSeries ℚ) *
        countSeries w ∅ = countSeries w s := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Polynomial.coe_mul, mul_assoc, ih, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, count_step w hw s i hi]
  rw [← count_empty w hw, aux, count_full]

abbrev P (r : ℕ) := MvPolynomial (Fin r) ℚ
abbrev Pieces (r : ℕ) := ℕ → Submodule ℚ (P r)

def Stable (A J : Pieces r) : Prop :=
  ∀ {m n} {a b : P r}, a ∈ A m → b ∈ J n → a * b ∈ J (m + n)

def hull (J : Pieces r) : Ideal (P r) :=
  Ideal.span {p | ∃ n, p ∈ J n}

section Group
variable {G : Type*} [Group G]
  (ρ : G →* ((Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)))

lemma mem_inv (n : ℕ) (p : P r) :
    p ∈ invariantHomog w ρ n ↔ IsWeightedHomogeneous w p n ∧
      ∀ g, linearPolyAction (ρ g) p = p := by
  simp [invariantHomog, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero,
    mem_weightedHomogeneousSubmodule]

lemma act_mul (g h : G) (p : P r) :
    linearPolyAction (ρ g) (linearPolyAction (ρ h) p) =
      linearPolyAction (ρ (g * h)) p := by
  have he : (linearPolyAction (ρ g)).comp (linearPolyAction (ρ h)) =
      linearPolyAction (ρ (g * h)) := by
    ext i : 1
    simp only [AlgHom.comp_apply, linearPolyAction, aeval_X, map_sum, map_smul,
      map_mul, LinearEquiv.mul_apply]
    let v := ρ h (Pi.single i 1)
    have hv : ∑ j, v j • Pi.single j (1 : ℚ) = v := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_smul]
    congr 1
    change (∑ j, v j * ρ g (Pi.single j 1) k) = ρ g v k
    conv => rhs; rw [← hv, map_sum, Finset.sum_apply]
    simp
  exact DFunLike.congr_fun he p

def Preserves : Prop :=
  ∀ (g : G) (i j : Fin r), w j ≠ w i → ρ g (Pi.single i 1) j = 0

lemma act_hom (hρ : Preserves w ρ) (g : G) {n : ℕ} {p : P r}
    (hp : IsWeightedHomogeneous w p n) :
    IsWeightedHomogeneous w (linearPolyAction (ρ g) p) n := by
  have hx (i) : IsWeightedHomogeneous w (linearPolyAction (ρ g) (X i)) (w i) := by
    rw [linearPolyAction, aeval_X, ← mem_weightedHomogeneousSubmodule]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : w j = w i
    · apply Submodule.smul_mem
      rw [← hj]
      exact isWeightedHomogeneous_X ℚ w j
    · rw [hρ g i j hj, zero_smul]
      exact Submodule.zero_mem _
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q _ _ ih ih' => rw [map_add]; exact ih.add ih'
  | monomial d a hd =>
    rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, ← hd,
      Finsupp.weight_apply, Finsupp.sum]
    apply IsWeightedHomogeneous.C_mul
    apply IsWeightedHomogeneous.prod
    intro i _
    rw [map_pow]
    exact (hx i).pow _

variable [Fintype G]

def avg (p : P r) : P r := ∑ g, linearPolyAction (ρ g) p

lemma avg_mem (hρ : Preserves w ρ) {n : ℕ} {p : P r}
    (hp : IsWeightedHomogeneous w p n) : avg ρ p ∈ invariantHomog w ρ n := by
  rw [mem_inv]
  refine ⟨IsWeightedHomogeneous.sum _ _ _ (fun g _ => act_hom w ρ hρ g hp), ?_⟩
  intro g
  simp only [avg, map_sum, act_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => linearPolyAction (ρ h) p)

lemma avg_add (x y : P r) : avg ρ (x + y) = avg ρ x + avg ρ y := by
  simp [avg, Finset.sum_add_distrib]

lemma recover (hρ : Preserves w ρ) (J : Pieces r) (hj : J ≤ invariantHomog w ρ)
    (hs : Stable (invariantHomog w ρ) J) (n : ℕ) (p : P r)
    (hp : p ∈ invariantHomog w ρ n) (h : p ∈ hull J) : p ∈ J n := by
  have aux (x : P r) (hx : x ∈ hull J) :
      ∀ a : P r, avg ρ (weightedHomogeneousComponent w n (a * x)) ∈ J n := by
    change x ∈ Submodule.span (P r) {q | ∃ m, q ∈ J m} at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨hxw, hxf⟩ := (mem_inv w ρ m x).mp (hj m hm)
      intro a
      induction a using MvPolynomial.induction_on' with
      | add a b ia ib =>
        rw [add_mul, map_add, avg_add]
        exact (J n).add_mem ia ib
      | monomial d c =>
        have hc := isWeightedHomogeneous_monomial w d c rfl
        have hmul := hc.mul hxw
        rw [weightedHomogeneousComponent_of_mem
          (show monomial d c * x ∈ weightedHomogeneousSubmodule ℚ w _ from hmul)]
        split
        · rename_i he
          subst n
          have eq : avg ρ (monomial d c * x) = avg ρ (monomial d c) * x := by
            simp [avg, map_mul, hxf, Finset.sum_mul]
          rw [eq]
          exact hs (avg_mem w ρ hρ hc) hm
        · simp [avg]
    | zero => simp [avg]
    | add x y _ _ ix iy =>
      intro a
      rw [mul_add, map_add, avg_add]
      exact (J n).add_mem (ix a) (iy a)
    | smul b x _ ix =>
      intro a
      rw [smul_eq_mul, ← mul_assoc]
      exact ix _
  obtain ⟨hpw, hpf⟩ := (mem_inv w ρ n p).mp hp
  have h' := aux p h 1
  rw [one_mul, weightedHomogeneousComponent_eq_self hpw, avg] at h'
  simp only [hpf, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ] at h'
  exact ((J n).smul_mem_iff (show (Fintype.card G : ℚ) ≠ 0 by positivity)).mp h'
end Group

lemma rat_add {S T : PowerSeries ℚ} (d : ℕ) (hS : IsRationalSeries S)
    (hT : IsRationalSeries T) :
    IsRationalSeries (S + PowerSeries.X ^ d * T) := by
  obtain ⟨p,q,hq,hs⟩ := hS
  obtain ⟨a,b,hb,ht⟩ := hT
  refine ⟨b * p + Polynomial.X ^ d * q * a, q * b, mul_ne_zero hq hb, ?_⟩
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X]
  rw [← hs, ← ht]
  ring

lemma rat_div {S : PowerSeries ℚ} {d : ℕ} (hd : 0 < d)
    (h : IsRationalSeries ((1 - PowerSeries.X ^ d) * S)) : IsRationalSeries S := by
  obtain ⟨p,q,hq,he⟩ := h
  have hn : (1 - Polynomial.X ^ d : Polynomial ℚ) ≠ 0 := by
    intro hz
    have := congrArg Polynomial.constantCoeff hz
    simp [Ne.symm hd.ne'] at this
  refine ⟨p, q * (1 - Polynomial.X ^ d), mul_ne_zero hq hn, ?_⟩
  rwa [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
    Polynomial.coe_X, mul_assoc]

section Recurrence
variable (A J : Pieces r) (d : ℕ) (x : P r)

def enlarge : Pieces r := fun n =>
  J n ⊔ if d ≤ n then (A (n - d)).map (LinearMap.mul ℚ (P r) x) else ⊥

def divide : Pieces r := fun n =>
  A n ⊓ (J (d + n)).comap (LinearMap.mul ℚ (P r) x)

lemma enlarge_le (ha : Stable A A) (hj : J ≤ A) (hx : x ∈ A d) :
    enlarge A J d x ≤ A := by
  intro n
  apply sup_le (hj n)
  split
  · rename_i h
    rintro _ ⟨y, hy, rfl⟩
    change x * y ∈ A n
    simpa [Nat.add_sub_of_le h] using ha hx hy
  · exact bot_le

lemma stable_enlarge (ha : Stable A A) (hs : Stable A J) :
    Stable A (enlarge A J d x) := by
  intro m n a b ha' hb
  unfold enlarge at *
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hb
  rw [mul_add]
  refine Submodule.mem_sup.mpr ⟨_, hs ha' hu, _, ?_, rfl⟩
  split at hv
  · rename_i h
    rw [if_pos (show d ≤ m + n by omega), Nat.add_sub_assoc h]
    obtain ⟨y, hy, rfl⟩ := hv
    exact ⟨a * y, ha ha' hy, show x * (a * y) = a * (x * y) by ring⟩
  · rw [show v = 0 from hv, mul_zero]
    exact Submodule.zero_mem _

lemma stable_divide (ha : Stable A A) (hs : Stable A J) :
    Stable A (divide A J d x) := by
  intro m n a b ha' hb
  refine ⟨ha ha' hb.1, ?_⟩
  change x * (a * b) ∈ J (d + (m + n))
  rw [mul_left_comm, add_left_comm]
  exact hs ha' (show x * b ∈ J (d + n) from hb.2)

def diff : PowerSeries ℚ := poincareSeries A - poincareSeries J

lemma recurrence (hf : ∀ n, Module.Finite ℚ (A n)) (hj : J ≤ A) (hx : x ≠ 0) :
    diff A J = diff A (enlarge A J d x) + PowerSeries.X ^ d * diff A (divide A J d x) := by
  ext n
  rw [map_add, PowerSeries.coeff_X_pow_mul']
  simp only [diff, poincareSeries, map_sub, PowerSeries.coeff_mk]
  by_cases hn : d ≤ n
  · rw [if_pos hn, enlarge, if_pos hn]
    let f := LinearMap.mul ℚ (P r) x
    have inj : Function.Injective f := fun _ _ he => mul_left_cancel₀ hx he
    have he : J n ⊓ (A (n-d)).map f = (divide A J d x (n-d)).map f := by
      ext p
      simp only [Submodule.mem_inf, Submodule.mem_map, divide, Submodule.mem_comap,
        Nat.add_sub_of_le hn]
      constructor
      · rintro ⟨hp, y, hy, rfl⟩
        exact ⟨_, ⟨hy, hp⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h⟩, rfl⟩
        exact ⟨h, _, hy, rfl⟩
    have : Module.Finite ℚ (J n) := Module.Finite.of_injective
      (Submodule.inclusion (hj n)) (Submodule.inclusion_injective _)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (J n) ((A (n-d)).map f)
    rw [he, ← (Submodule.equivMapOfInjective f inj _).finrank_eq,
      ← (Submodule.equivMapOfInjective f inj _).finrank_eq] at h
    unfold f at h
    have hq := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast at hq
    linarith only [hq]
  · rw [if_neg hn, enlarge, if_neg hn, sup_bot_eq, add_zero]
end Recurrence

lemma rational_diff (A : Pieces r) (ha : Stable A A) (ho : (1 : P r) ∈ A 0)
    (hf : ∀ n, Module.Finite ℚ (A n))
    (hr : ∀ J : Pieces r, J ≤ A → Stable A J →
      ∀ n, ∀ p ∈ A n, p ∈ hull J → p ∈ J n)
    (J : Pieces r) (hj : J ≤ A) (hs : Stable A J) : IsRationalSeries (diff A J) := by
  induction J using (InvImage.wf hull wellFounded_gt).induction with
  | h J ih =>
    have step (K : Pieces r) (hk : K ≤ A) (hsk : Stable A K) (hlt : J < K) :
        IsRationalSeries (diff A K) := by
      apply ih K _ hk hsk
      change hull J < hull K
      refine lt_of_le_not_ge (Ideal.span_mono ?_) ?_
      · rintro p ⟨n, hn⟩
        exact ⟨n, hlt.le n hn⟩
      · intro le
        apply hlt.not_ge
        intro n p hp
        exact hr J hj hs n p (hk n hp) (le (Ideal.subset_span ⟨n, hp⟩))
    by_cases h : ∃ d, 0 < d ∧ ∃ x ∈ A d, x ∉ J d
    · obtain ⟨d, hd, x, hx, hn⟩ := h
      have hne : x ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
      have hk : J < enlarge A J d x := by
        refine lt_of_le_not_ge (fun n => le_sup_left) ?_
        intro le
        apply hn
        apply le d
        rw [enlarge, if_pos le_rfl, Nat.sub_self]
        exact Submodule.mem_sup_right ⟨1, ho, show x * 1 = x from mul_one _⟩
      have he := step _ (enlarge_le A J d x ha hj hx) (stable_enlarge A J d x ha hs) hk
      have hl : J ≤ divide A J d x := fun n _ h => ⟨hj n h, hs hx h⟩
      have eq := recurrence A J d x hf hj hne
      rcases hl.eq_or_lt with heq | hlt
      · rw [← heq] at eq
        apply rat_div hd
        rw [sub_mul, one_mul, sub_eq_of_eq_add eq]
        exact he
      · rw [eq]
        exact rat_add d he (step _ (fun n => inf_le_left) (stable_divide A J d x ha hs) hlt)
    · refine ⟨Polynomial.C (PowerSeries.coeff 0 (diff A J)), 1, one_ne_zero, ?_⟩
      rw [Polynomial.coe_one, one_mul, Polynomial.coe_C]
      ext n
      by_cases hn : n = 0
      · subst n; simp
      · have he : J n = A n :=
          le_antisymm (hj n) fun x hx => by
            by_contra hx'
            exact h ⟨n, Nat.pos_of_ne_zero hn, x, hx, hx'⟩
        simp only [diff, poincareSeries, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C]
        rw [he, sub_self, if_neg hn, if_neg hn, sub_zero]

lemma second (hw : ∀ i, 0 < w i) {G : Type*} [Group G] [Fintype G]
    (ρ : G →* ((Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ))) (hρ : Preserves w ρ) :
    IsRationalSeries (poincareSeries (invariantHomog w ρ)) := by
  have ha : Stable (invariantHomog w ρ) (invariantHomog w ρ) := by
    intro m n a b ha hb
    obtain ⟨hwa, hfa⟩ := (mem_inv w ρ m a).mp ha
    obtain ⟨hwb, hfb⟩ := (mem_inv w ρ n b).mp hb
    exact (mem_inv w ρ _ _).mpr ⟨hwa.mul hwb, fun g => by rw [map_mul, hfa, hfb]⟩
  have ho : (1 : P r) ∈ invariantHomog w ρ 0 := by
    rw [mem_inv]
    exact ⟨isWeightedHomogeneous_one ℚ w, fun _ => map_one _⟩
  have hf (n) : Module.Finite ℚ (invariantHomog w ρ n) := by
    have : Module.Finite ℚ (weightedHomogeneousSubmodule ℚ w n) :=
      Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg ℚ w (fun i => (hw i).ne') n)
    have h : invariantHomog w ρ n ≤ weightedHomogeneousSubmodule ℚ w n := inf_le_left
    exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
  have hz : Stable (invariantHomog w ρ) ⊥ := by
    intro m n a b _ hb
    rw [show b = 0 from hb, mul_zero]
    exact Submodule.zero_mem _
  have h := rational_diff _ ha ho hf (recover w ρ hρ) ⊥ bot_le hz
  have he : poincareSeries (⊥ : Pieces r) = 0 := by
    ext n
    simp [poincareSeries]
  rwa [diff, he, sub_zero] at h

end
end HilbertProof

theorem OMA.solution : type_of% @OMA.S_mo_427812.main := by
  constructor
  · intro r w hw
    have h := HilbertProof.first w hw
    refine ⟨h, 1, ∏ i, (1 - (Polynomial.X : Polynomial ℚ) ^ w i), ?_, ?_⟩
    · intro he
      rw [he, Polynomial.coe_zero, zero_mul] at h
      exact zero_ne_one h
    · rwa [Polynomial.coe_one]
  · intro r w hw G _ _ ρ hρ
    exact HilbertProof.second w hw ρ hρ
