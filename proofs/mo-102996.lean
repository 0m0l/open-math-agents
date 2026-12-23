import OMAStatements.S_mo_102996

namespace OMA.S_mo_102996.Sol
open OMA.S_mo_102996

theorem quot_finrank {α : Type} (s t : Set α) (hst : IsCompl s t) [Finite t] :
    Module.finrank ℂ ((α →₀ ℂ) ⧸ Finsupp.supported ℂ ℂ s) = Nat.card t := by
  have h : IsCompl (Finsupp.supported ℂ ℂ s) (Finsupp.supported ℂ ℂ t) :=
    ⟨Finsupp.disjoint_supported_supported hst.disjoint,
     Finsupp.codisjoint_supported_supported hst.codisjoint⟩
  rw [(Submodule.quotientEquivOfIsCompl _ _ h).finrank_eq,
    (Finsupp.supportedEquivFinsupp t).finrank_eq]
  have := Fintype.ofFinite t
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

theorem finrank_top (m : ℕ) (d : ℤ) [Finite {a : Laurent m d | ∀ i, a.val i < 0}] :
    Module.finrank ℂ (TopCech m d) = Nat.card {a : Laurent m d | ∀ i, a.val i < 0} := by
  unfold TopCech coboundaries
  rw [← Finsupp.supported_iUnion]
  apply quot_finrank
  have : {a : Laurent m d | ∀ i, a.val i < 0} = (⋃ i, {a : Laurent m d | 0 ≤ a.val i})ᶜ := by
    ext a; simp
  rw [this]; exact isCompl_compl

theorem empty3 : {a : Laurent 3 0 | ∀ i, a.val i < 0} = ∅ := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
  by_contra h
  push Not at h
  have hs := a.2
  rw [Fin.sum_univ_three] at hs
  have := h 0; have := h 1; have := h 2
  omega

theorem rank3 : Module.finrank ℂ (TopCech 3 0) = 0 := by
  have : Finite {a : Laurent 3 0 | ∀ i, a.val i < 0} := by rw [empty3]; infer_instance
  rw [finrank_top]
  simp [empty3]

noncomputable def eqv4 (q : ℕ) (hq : 3 ≤ q) :
    {a : Laurent 4 (-((q:ℤ)+1)) | ∀ i, a.val i < 0} ≃
      ((Finset.univ : Finset (Fin 4)).finsuppAntidiag (q-3)) where
  toFun a := ⟨Finsupp.equivFunOnFinite.symm (fun i => (-a.1.1 i - 1).toNat), by
    have hs := a.1.2
    have h := a.2
    simp only [Set.mem_ofPred_eq] at h
    have := h 0; have := h 1; have := h 2; have := h 3
    rw [Fin.sum_univ_four] at hs
    simp only [Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
      Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_four]
    omega⟩
  invFun f := ⟨⟨fun i => -(f.1 i : ℤ) - 1, by
    have h := f.2
    simp only [Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true, Fin.sum_univ_four] at h
    rw [Fin.sum_univ_four]
    omega⟩, by
    intro i; simp only; omega⟩
  left_inv a := by
    apply Subtype.ext; apply Subtype.ext; funext i
    have h := a.2 i
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    omega
  right_inv f := by
    apply Subtype.ext; ext i
    simp

theorem rank4 (q : ℕ) (hq : 3 ≤ q) :
    Module.finrank ℂ (TopCech 4 (-((q:ℤ)+1))) = q.choose 3 := by
  have : Finite {a : Laurent 4 (-((q:ℤ)+1)) | ∀ i, a.val i < 0} :=
    Finite.of_equiv _ (eqv4 q hq).symm
  rw [finrank_top, Nat.card_congr (eqv4 q hq), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 4 + (q - 3) - 1 = q by omega, Nat.choose_symm hq]


theorem aux_dx {K : Type} [Field K] (q : ℕ) (hq : 2 ≤ q) (h : (q:K)^2 ≠ 1) (a x : K)
    (h1 : dx q a x = 0) (h2 : dx q x a = 0) : a = 0 ∧ x = 0 := by
  unfold dx at h1 h2
  have hq0 : q ≠ 0 := by omega
  have e1 : a^q*x + (q:K)*(a*x^q) = 0 := by
    rw [← pow_sub_one_mul hq0 x]; linear_combination x * h1
  have e2 : a*x^q + (q:K)*(a^q*x) = 0 := by
    rw [← pow_sub_one_mul hq0 a]; linear_combination a * h2
  have hw : (a*x^q) * (1 - (q:K)^2) = 0 := by linear_combination e2 - (q:K) * e1
  have h1q : (1 - (q:K)^2) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hw0 : a*x^q = 0 := (mul_eq_zero.mp hw).resolve_right h1q
  have hq1 : q - 1 ≠ 0 := by omega
  rcases mul_eq_zero.mp hw0 with ha | hx
  · subst ha
    simp [zero_pow hq1, hq0] at h2
    exact ⟨rfl, h2⟩
  · have hx' : x = 0 := pow_eq_zero_iff hq0 |>.mp hx
    subst hx'
    simp [zero_pow hq1, hq0] at h1
    exact ⟨h1, rfl⟩

theorem good (q : ℕ) (hq : 2 ≤ q) (K : Type) [Field K] (h : (q:K)^2 ≠ 1) :
    goodReduction q K := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b x y h1 h2 h3 h4
    obtain ⟨ha, hx⟩ := aux_dx q hq h a x h1 h2
    obtain ⟨hb, hy⟩ := aux_dx q hq h b y h3 h4
    exact ⟨ha, hb, hx, hy⟩
  · intro r hr
    have hq2 : q^2 - 1 ≠ 0 := by have : 4 ≤ q^2 := by nlinarith
                                 omega
    by_cases h0 : r = 0
    · subst h0; simp [zero_pow hq2]
    · have : r^(q^2-1) = 1 := by
        have h' := hr
        rw [← pow_sub_one_mul (by omega : q^2 ≠ 0)] at h'
        exact (mul_eq_right₀ h0).mp h'
      rw [this, mul_one]
      exact sub_ne_zero.mpr h
  · intro v hv
    have hq1 : q - 1 ≠ 0 := by omega
    have hv0 : v ≠ 0 := by
      rintro rfl; rw [zero_pow hq1] at hv; exact one_ne_zero (neg_eq_zero.mp hv.symm)
    refine mul_ne_zero ?_ (pow_ne_zero _ hv0)
    intro h0
    apply h
    rw [show (q:K) = 1 by linear_combination h0]; ring

def Lf {K : Type} [Field K] (q : ℕ) (z : K) : K := z + z^q

section
variable (p n : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem Ladd (a b : K) : Lf (p^n) (a + b) = Lf (p^n) a + Lf (p^n) b := by
  unfold Lf; rw [add_pow_char_pow a b p n]; ring

theorem Lsub (a b : K) : Lf (p^n) (a - b) = Lf (p^n) a - Lf (p^n) b := by
  unfold Lf; rw [sub_pow_char_pow a b n]; ring

noncomputable def shiftEqv (g : K → K) :
    {z : K × K // Lf (p^n) z.1 = Lf (p^n) (g z.2)} ≃ {w : K // Lf (p^n) w = 0} × K where
  toFun z := (⟨z.1.1 - g z.1.2, by rw [Lsub, z.2, sub_self]⟩, z.1.2)
  invFun w := ⟨(w.1.1 + g w.2, w.2), by
    show Lf (p^n) (w.1.1 + g w.2) = Lf (p^n) (g w.2)
    rw [Ladd, w.1.2, zero_add]⟩
  left_inv z := by
    apply Subtype.ext; simp
  right_inv w := by
    apply Prod.ext
    · apply Subtype.ext; simp
    · simp

theorem frob_surj [Finite K] : Function.Surjective (fun z : K => z^(p^n)) := by
  apply Finite.injective_iff_surjective.mp
  intro x y hxy
  simp only at hxy
  have : (x - y)^(p^n) = 0 := by rw [sub_pow_char_pow x y n, hxy, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero) |>.mp this)

theorem nonspecial [Finite K] (r : K) (hs : ¬ r^((p^n)^2) = r) :
    Nat.card {z : K × K // Lf (p^n) z.1 = r^(p^n) * z.2 + r * z.2^(p^n)} = Nat.card K := by
  set q := p^n with hqdef
  let Φ : K × K →+ K :=
    { toFun := fun z => Lf q z.1 - (r^q * z.2 + r * z.2^q)
      map_zero' := by
        have : q ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
        simp [Lf, zero_pow this]
      map_add' := by
        intro a b
        simp only [Prod.fst_add, Prod.snd_add]
        rw [Ladd, hqdef, add_pow_char_pow a.2 b.2 p n]; ring }
  have hsurj : Function.Surjective Φ := by
    intro y
    have hc : r - r^(q^2) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    obtain ⟨z, hz⟩ := frob_surj p n (K := K) (y / (r - r^(q^2)))
    simp only at hz
    refine ⟨(-(r^q*z), -z), ?_⟩
    show Lf q (-(r^q*z)) - (r^q * (-z) + r * (-z)^q) = y
    have hneg : ∀ w : K, (-w)^q = -w^q := by
      intro w; have := sub_pow_char_pow (0:K) w n; simpa [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)] using this
    have : y = (r - r^(q^2)) * z^q := by rw [hz]; field_simp
    rw [this]
    unfold Lf
    rw [hneg, hneg, mul_pow, ← pow_mul, ← sq]; ring
  have e : {z : K × K // Lf q z.1 = r^q * z.2 + r * z.2^q} ≃ Φ.ker :=
    Equiv.subtypeEquivRight (fun z => by
      rw [AddMonoidHom.mem_ker]; show _ ↔ Lf q z.1 - (r^q * z.2 + r * z.2^q) = 0
      rw [sub_eq_zero])
  rw [Nat.card_congr e]
  have h1 := AddSubgroup.card_mul_index Φ.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
    Nat.card_prod] at h1
  have hpos : 0 < Nat.card K := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos h1

theorem kerCard [Finite K] (q : ℕ) (hq : 2 ≤ q) :
    Nat.card {w : K // Lf q w = 0} = 1 + Nat.card {v : K // v^(q-1) = -1} := by
  have hq1 : q - 1 ≠ 0 := by omega
  have hset : {w : K | Lf q w = 0} = insert 0 {v : K | v^(q-1) = -1} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Lf]
    by_cases hw : w = 0
    · subst hw; simp [zero_pow (by omega : q ≠ 0)]
    · simp only [hw, false_or]
      rw [← pow_sub_one_mul (by omega : q ≠ 0)]
      constructor
      · intro h
        have : w * (1 + w^(q-1)) = 0 := by linear_combination h
        have := (mul_eq_zero.mp this).resolve_left hw
        linear_combination this
      · intro h; rw [h]; ring
  have hnot : (0:K) ∉ {v : K | v^(q-1) = -1} := by
    simp [zero_pow hq1]
  show Nat.card ({w : K | Lf q w = 0} : Set K) = 1 + Nat.card ({v : K | v^(q-1) = -1} : Set K)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hset,
    Set.ncard_insert_of_notMem hnot (Set.toFinite _), add_comm]

theorem cardLine [Finite K] (hq : 3 ≤ p^n) (d : Option K) :
    Nat.card {z : K × K // lineEquation (p^n) d z} = Nat.card (K ⊕ (Centers (p^n) d × K)) := by
  have hq0 : p^n ≠ 0 := by omega
  rw [Nat.card_sum, Nat.card_prod]
  have hspecial : ∀ (g : K → K) (hd : special (p^n) d),
      (∀ z : K × K, lineEquation (p^n) d z ↔ Lf (p^n) z.1 = Lf (p^n) (g z.2)) →
      Nat.card {z : K × K // lineEquation (p^n) d z} =
        Nat.card K + Nat.card (Centers (p^n) d) * Nat.card K := by
    intro g hd hiff
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_congr (shiftEqv p n g),
      Nat.card_prod, kerCard (p^n) (by omega),
      Nat.card_congr (Equiv.subtypeEquivRight (fun v => by
        show (special (p^n) d ∧ v^(p^n-1) = -1) ↔ v^(p^n-1) = -1
        simp [hd]) : Centers (p^n) d ≃ {v : K // v^(p^n-1) = -1})]
    ring
  cases d with
  | none =>
    apply hspecial (fun _ => 0) trivial
    intro z
    simp [lineEquation, phi, Lf, zero_pow hq0]
  | some r =>
    by_cases hs : r^((p^n)^2) = r
    · apply hspecial (fun z => r^(p^n) * z) hs
      intro z
      simp only [lineEquation, phi, Lf, one_pow, one_mul]
      rw [mul_pow, ← pow_mul, ← sq, hs]
    · have : IsEmpty (Centers (p^n) (some r)) := ⟨fun v => hs v.2.1⟩
      rw [@Nat.card_of_isEmpty (Centers (p^n) (some r)) this, zero_mul, add_zero, ← nonspecial p n r hs]
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro z
      simp [lineEquation, phi, Lf]

theorem pts [Finite K] (hq : 3 ≤ p^n) :
    Nonempty (Xpoints (p^n) K ≃ Ypoints (p^n) K) ∧
      Nat.card (Xpoints (p^n) K) = Nat.card (Ypoints (p^n) K) := by
  have e : ∀ d : Option K, {z : K × K // lineEquation (p^n) d z} ≃ (K ⊕ (Centers (p^n) d × K)) :=
    fun d => Classical.choice (Finite.card_eq.mp (cardLine p n hq d))
  let E : Xpoints (p^n) K ≃ Ypoints (p^n) K :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight e)
  exact ⟨⟨E⟩, Nat.card_congr E⟩

end

theorem choose_big (m : ℕ) : m + 1 ≤ (m+3).choose 3 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h : (k+4).choose 3 = (k+3).choose 2 + (k+3).choose 3 := Nat.choose_succ_succ' (k+3) 2
    rw [show k + 1 + 3 = k + 4 by ring]
    have := Nat.choose_pos (show 2 ≤ k + 3 by omega)
    omega

theorem example_ok (p : ℕ) [Fact p.Prime] (n : ℕ) (hq : 3 ≤ p^n) : exampleAt p (p^n) := by
  have hp : p.Prime := Fact.out
  have hn : n ≠ 0 := by rintro rfl; simp at hq
  refine ⟨hq, ?_, fun K _ h => good _ (by omega) K h, ?_, rank4 _ hq, rank3, ?_⟩
  · intro hd
    have h2 : p ∣ (p^n)^2 := dvd_pow (dvd_pow_self p hn) two_ne_zero
    have h3 : p ∣ (p^n)^2 - ((p^n)^2 - 1) := Nat.dvd_sub h2 hd
    rw [show (p^n)^2 - ((p^n)^2 - 1) = 1 by have : 1 ≤ (p^n)^2 := Nat.one_le_pow _ _ (by omega)
                                            omega] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · intro K _ _ _
    refine ⟨good _ (by omega) K ?_, pts p n hq⟩
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hn, zero_pow two_ne_zero]
    exact zero_ne_one
  · rw [rank3, rank4 _ hq]; exact Nat.choose_pos hq

end OMA.S_mo_102996.Sol

open OMA.S_mo_102996.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_102996.main := by
  intro p _
  have hp : p.Prime := Fact.out
  refine ⟨fun n hq => example_ok p n hq, ?_⟩
  intro B
  have hlt : B + 3 < p^(B+3) := Nat.lt_pow_self hp.one_lt
  refine ⟨B+3, example_ok p _ (by omega), ?_⟩
  rw [rank3, rank4 _ (by omega)]
  have h1 := choose_big B
  have h2 : (B+3).choose 3 ≤ (p^(B+3)).choose 3 := Nat.choose_le_choose 3 hlt.le
  omega

