import OMAStatements.S_mo_102996

/-!
Source: https://mathoverflow.net/questions/102996
Credit: @Cameron-Lyons (Codex)

After a shear, the affine equation becomes v+v^q = (r-r^(q²)) y^q.
Off the vanishing locus of this coefficient, apply inverse Frobenius.
On the vanishing locus, the nonzero possibilities for v are exactly the
additional blowup centers, each with one affine line of choices of y.
-/

namespace OMA.S_mo_102996
noncomputable section

variable {K : Type} [Field K]

variable {p q : ℕ}

def slope (q : ℕ) (d : Option K) : K :=
  d.elim 0 (fun r => r - r^(q^2))

def shear (q : ℕ) (d : Option K) : Equiv.Perm (K × K) where
  toFun z := (z.1 - (d.getD 0)^q * z.2, z.2)
  invFun z := (z.1 + (d.getD 0)^q * z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp

abbrev Row (q : ℕ) (d : Option K) :=
  {w : K × K // w.1 + w.1^q = slope q d * w.2^q}

variable [Fact p.Prime] [CharP K p]

/-- The triangular change of variables in the two affine charts. -/
lemma straighten (n : ℕ) (d : Option K) (z : K × K) :
    lineEquation (p^n) d z ↔
      (shear (p^n) d z).1 + (shear (p^n) d z).1^(p^n) =
        slope (p^n) d * (shear (p^n) d z).2^(p^n) := by
  have hn : 0 < p^n := pow_pos (Nat.Prime.pos Fact.out) _
  rcases z with ⟨x,y⟩
  cases d with
  | none => simp [shear, slope, lineEquation, phi, zero_pow hn.ne']
  | some r =>
    simp only [lineEquation, phi, one_pow, one_mul, shear, Equiv.coe_fn_mk,
      Option.getD_some, slope, Option.elim_some, sub_pow_char_pow, mul_pow,
      ← pow_mul, pow_two (p^n)]
    constructor <;> intro h <;> linear_combination h

lemma isSpecial (d : Option K) : special q d ↔ slope q d = 0 := by
  cases d <;> simp [special, slope, sub_eq_zero]; exact eq_comm

/-- The zero root gives the old line. Every nonzero root gives one extra line. -/
def onSpecial (d : Option K) (hq : 2 ≤ q) (hd : slope q d = 0) :
    Row q d ≃ K ⊕ (Centers q d × K) where
  toFun z := by
    classical
    exact if h : z.val.1 = 0 then Sum.inl z.val.2 else
      Sum.inr (⟨z.val.1, (isSpecial d).mpr hd, by
        have he := z.property
        simp only [hd,zero_mul] at he
        apply mul_left_cancel₀ h
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q), mul_neg_one]
        exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)⟩, z.val.2)
  invFun z := match z with
    | .inl y => ⟨(0,y), by simp [hd, zero_pow (show q ≠ 0 by omega)]⟩
    | .inr (v,y) => ⟨(v.val,y), by
        have h := v.property.2
        change v.val + v.val^q = slope q d * y^q
        have he : v.val^q = v.val * v.val^(q-1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
        rw [hd, zero_mul, he, h, mul_neg_one, add_neg_cancel]⟩
  left_inv z := by
    classical
    dsimp
    by_cases h : z.val.1 = 0
    · simp [h, Subtype.ext_iff, Prod.ext_iff]
    · simp [h]
  right_inv z := by
    classical
    rcases z with y | ⟨v,y⟩
    · simp
    · have hv : v.val ≠ 0 := by
        intro h
        have he := v.property.2
        rw [h] at he
        rw [zero_pow (by omega : q-1 ≠ 0)] at he
        exact one_ne_zero (neg_eq_zero.mp he.symm)
      simp [hv]

/-- With nonzero coefficient the free variable determines a unique point. -/
def offSpecial (d : Option K) (hd : slope q d ≠ 0)
    (e : K ≃+* K) (he : ∀ a : K, e a = a^q) :
    Row q d ≃ K ⊕ (Centers q d × K) where
  toFun z := Sum.inl z.val.1
  invFun z := match z with
    | .inl v => ⟨(v,e.symm ((v+v^q) / slope q d)), by
        dsimp
        rw [← he (e.symm _), e.apply_symm_apply, mul_div_cancel₀ _ hd]⟩
    | .inr (v,_) => (hd ((isSpecial d).mp v.property.1)).elim
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change e.symm ((z.val.1 + z.val.1^q) / slope q d) = z.val.2
      rw [z.property, mul_div_cancel_left₀ _ hd, ← he, e.symm_apply_apply]
  right_inv z := by
    rcases z with v|⟨v,y⟩
    · rfl
    · exact (hd ((isSpecial d).mp v.property.1)).elim

/-- No trace formulas or point-count estimates are needed. -/
def pointBijection [PerfectRing K p] (n : ℕ) (hn : 2 ≤ p^n) :
    Xpoints (p^n) K ≃ Ypoints (p^n) K := by
  classical
  refine Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun d => ?_)
  refine (Equiv.subtypeEquiv (q := fun w : K × K => w.1 + w.1^(p^n) = slope (p^n) d * w.2^(p^n)) (shear (p^n) d) (straighten n d)).trans ?_
  by_cases h : slope (p^n) d = 0
  · exact onSpecial d hn h
  · exact offSpecial d h (iterateFrobeniusEquiv K p n) (fun _ => rfl)

omit [Fact p.Prime] [CharP K p] in
lemma regularPair (hq : 3 ≤ q) (h : (q:K)^2 ≠ 1) (a x : K)
    (ha : dx q a x = 0) (hx : dx q x a = 0) : a = 0 ∧ x = 0 := by
  unfold dx at ha hx
  by_cases hax : a = 0
  · subst a
    simp [zero_pow (by omega : q-1 ≠ 0)] at hx
    exact ⟨rfl, hx.1⟩
  by_cases hxx : x = 0
  · subst x
    simp [zero_pow (by omega : q-1 ≠ 0)] at ha
    exact (hax (ha.1)).elim
  have ht (t : K) : t^q = t*t^(q-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
  rw [ht a] at ha
  rw [ht x] at hx
  have H1 : a^(q-1) + (q:K)*x^(q-1) = 0 := by
    apply mul_left_cancel₀ hax
    linear_combination ha
  have H2 : x^(q-1) + (q:K)*a^(q-1) = 0 := by
    apply mul_left_cancel₀ hxx
    linear_combination hx
  apply (h _).elim
  apply mul_right_cancel₀ (pow_ne_zero (q-1) hax)
  linear_combination (q:K) * H2 - H1

omit [Fact p.Prime] [CharP K p] in
lemma smooth (hq : 3 ≤ q) (h : (q:K)^2 ≠ 1) : goodReduction q K := by
  obtain ⟨h1,h2⟩ : (1:ℕ) < q ∧ 1 < q^2 := by
    constructor <;> nlinarith
  refine ⟨fun a b x y e₁ e₂ e₃ e₄ => ?_,fun r hr => ?_,fun v hv => ?_⟩
  · obtain ⟨aa,xx⟩ := regularPair hq h a x e₁ e₂
    obtain ⟨bb,yy⟩ := regularPair hq h b y e₃ e₄
    exact ⟨aa,bb,xx,yy⟩
  · by_cases hr0 : r = 0
    · simp [hr0,zero_pow (show q^2-1 ≠ 0 by omega)]
    have ht : r^(q^2-1) = 1 := by
      apply mul_right_cancel₀ hr0
      rw [← pow_succ, Nat.sub_add_cancel h2.le, hr, one_mul]
    rwa [ht,mul_one,sub_ne_zero]
  · have hv0 : v ≠ 0 := by
      intro hh
      rw [hh, zero_pow (by omega : q-1 ≠ 0)] at hv
      exact one_ne_zero (neg_eq_zero.mp hv.symm)
    exact mul_ne_zero (sub_ne_zero.mpr (fun ht => h (by rw [ht, one_pow])))
      (pow_ne_zero _ hv0)

def surviving (m : ℕ) (d : ℤ) : Set (Laurent m d) :=
  {a | ∀ i, a.val i < 0}

/-- Remove precisely the monomials coming from a coordinate omission. -/
def topBasis (m : ℕ) (d : ℤ) :
    TopCech m d ≃ₗ[ℂ] (↥(surviving m d) →₀ ℂ) := by
  refine (Submodule.quotientEquivOfIsCompl (coboundaries m d)
    (Finsupp.supported ℂ ℂ (surviving m d)) ?_).trans
      (Finsupp.supportedEquivFinsupp _)
  have h : (⋃ i : Fin m, {a : Laurent m d | 0 ≤ a.val i}) = (surviving m d)ᶜ := by
    ext a
    simp [surviving]
  unfold coboundaries
  rw [← Finsupp.supported_iUnion,h]
  exact ⟨Finsupp.disjoint_supported_supported disjoint_compl_left,
    Finsupp.codisjoint_supported_supported (by rw [codisjoint_iff]; simp)⟩

def degreeIndices (m n : ℕ) :=
  (Finset.univ : Finset (Fin m)).finsuppAntidiag n

/-- Subtract one from each absolute exponent to obtain a weak composition. -/
def toExponents (m n : ℕ) :
    ↥(degreeIndices m n) ≃ ↥(surviving m (-((m:ℤ)+n))) where
  toFun b := ⟨⟨fun i => -((b.val i : ℤ) + 1), by
    have h := (Finset.mem_finsuppAntidiag.mp b.property).1
    rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Nat.cast_sum,h]
    simp [add_comm]⟩,fun i => by dsimp; omega⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm fun i => (-a.val.val i - 1).toNat, by
    apply Finset.mem_finsuppAntidiag.mpr
    refine ⟨?_,Finset.subset_univ _⟩
    change (∑ i, (-(a.val.val i) - 1).toNat) = n
    apply Nat.cast_injective (R := ℤ)
    have h (i : Fin m) : ((-(a.val.val i) - 1).toNat : ℤ) = -a.val.val i - 1 := by
      have := a.property i
      omega
    rw [Nat.cast_sum]
    simp_rw [h]
    rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,a.val.property]
    simp
    ⟩
  left_inv b := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    change (- -((b.val i : ℤ) + 1) - 1).toNat = b.val i
    omega
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change -(((-a.val.val i - 1).toNat : ℤ) + 1) = a.val.val i
    have := a.property i
    omega

lemma top_dim (m n : ℕ) : Module.finrank ℂ (TopCech m (-((m:ℤ)+n))) =
    (m+n-1).choose n := by
  let e := (topBasis m (-((m:ℤ)+n))).trans
    (Finsupp.domLCongr (toExponents m n).symm)
  rw [e.finrank_eq,Module.finrank_finsupp_self,Fintype.card_coe]
  simp [degreeIndices,Finset.card_finsuppAntidiag_nat_eq_choose]

lemma plane_vanishing : Module.finrank ℂ (TopCech 3 0) = 0 := by
  let hi : IsEmpty (↥(surviving 3 0)) := ⟨by
    intro a
    have hn := a.val.property
    have ht := Finset.sum_neg (s := Finset.univ)
      (f := a.val.val) (fun i _ => a.property i) Finset.univ_nonempty
    exact (ne_of_lt ht) hn⟩
  let _ : Fintype (↥(surviving 3 0)) := Fintype.ofIsEmpty
  rw [(topBasis 3 0).finrank_eq, Module.finrank_finsupp_self, Fintype.card_eq_zero]

lemma hypersurface_dim (hq : 3 ≤ q) :
    Module.finrank ℂ (TopCech 4 (-((q:ℤ)+1))) = q.choose 3 := by
  rw [show (q:ℤ)+1 = ↑(4:ℕ) + ↑(q-3) by omega, top_dim,
    show 4 + (q-3) - 1 = q by omega, Nat.choose_symm hq]

lemma binomial_growth (q : ℕ) : q ≤ q.choose 3 + 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    by_cases h : 2 ≤ q
    · have := Nat.choose_pos h
      rw [Nat.choose_succ_succ]
      change q + 1 ≤ q.choose 2 + q.choose 3 + 2
      omega
    · omega

lemma large_power (p : ℕ) [Fact p.Prime] (n : ℕ) : n < p^n := by
  have hp := (Nat.Prime.two_le (Fact.out : Nat.Prime p))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    nlinarith

lemma matched (n : ℕ) (hp : 3 ≤ p^n) : exampleAt p (p^n) := by
  have hn : n ≠ 0 := by
    intro hn
    simp [hn] at hp
  have hbad (L : Type) [Field L] [CharP L p] : ((p^n:ℕ):L)^2 ≠ 1 := by
    simp [zero_pow hn]
  refine ⟨hp, ?_, fun _ _ => smooth hp, ?_, hypersurface_dim hp,plane_vanishing,?_⟩
  · rw [← CharP.cast_eq_zero_iff (ZMod p) p,
      Nat.cast_sub (by nlinarith : 1 ≤ (p^n)^2), Nat.cast_one, Nat.cast_pow,sub_eq_zero]
    exact hbad (ZMod p)
  · intro L iL fL cL
    let e : Xpoints (p^n) L ≃ Ypoints (p^n) L := pointBijection n (by omega)
    exact ⟨smooth hp (hbad L), ⟨e⟩,Nat.card_congr e⟩
  · rw [hypersurface_dim hp,plane_vanishing]
    exact Nat.choose_pos hp

end
end OMA.S_mo_102996

open OMA.S_mo_102996

theorem OMA.solution : type_of% @OMA.S_mo_102996.main := by
  intro p hp
  refine ⟨matched, fun b => ?_⟩
  have ht := large_power p (b+2)
  have h : 3 ≤ p^(b+2) := by omega
  refine ⟨b+2, matched _ h, ?_⟩
  rw [plane_vanishing, hypersurface_dim h]
  have := binomial_growth (p^(b+2))
  omega
