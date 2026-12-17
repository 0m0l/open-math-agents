import OMAStatements.S_mo_238809

/- References:
- Uri Bader, Is every Polish ring topology on C defined by an absolute value?, MathOverflow, 2016, https://mathoverflow.net/questions/238809
- Gerald Edgar, Answer to Bader's question (counterexample via rank-omega valued algebraically closed field completion), MathOverflow, 2021, https://mathoverflow.net/questions/238809
- Matthias Aschenbrenner, Lou van den Dries, and Joris van der Hoeven, Asymptotic Differential Algebra and Model Theory of Transseries, 2017, Section 3.2 and Corollary 3.2.22, https://www.texmacs.org/joris/mt/mt.pdf
-/

open scoped Classical Filter Topology

noncomputable section

namespace MO238809

/-- `ℕ →₀ ℤ` with the opposite of the colexicographic order:
`f < g` iff at the largest index `i` where `f i ≠ g i`, `g i < f i`. -/
structure RevLex where
  val : ℕ →₀ ℤ

namespace RevLex

instance : Zero RevLex := ⟨⟨0⟩⟩
instance : Add RevLex := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg RevLex := ⟨fun a => ⟨-a.val⟩⟩
instance : Sub RevLex := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : SMul ℕ RevLex := ⟨fun n a => ⟨n • a.val⟩⟩
instance : SMul ℤ RevLex := ⟨fun n a => ⟨n • a.val⟩⟩

lemma ext {a b : RevLex} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

lemma val_zero : (0 : RevLex).val = 0 := rfl
lemma val_add (a b : RevLex) : (a + b).val = a.val + b.val := rfl
lemma val_neg (a : RevLex) : (-a).val = -a.val := rfl
lemma val_sub (a b : RevLex) : (a - b).val = a.val - b.val := rfl

instance : AddCommGroup RevLex where
  add_assoc a b c := RevLex.ext (by ext i; exact add_assoc _ _ _)
  zero_add a := RevLex.ext (by ext i; exact zero_add _)
  add_zero a := RevLex.ext (by ext i; exact add_zero _)
  nsmul n a := n • a
  nsmul_zero a := RevLex.ext (by ext i; exact zero_nsmul _)
  nsmul_succ n a := RevLex.ext (by ext i; exact succ_nsmul _ _)
  zsmul n a := n • a
  zsmul_zero' a := RevLex.ext (by ext i; exact zero_zsmul _)
  zsmul_succ' n a := RevLex.ext (by
    ext i
    change ((n.succ : ℤ) • a.val) i = ((n : ℤ) • a.val) i + a.val i
    simp [add_zsmul])
  zsmul_neg' n a := RevLex.ext (by
    ext i
    change (Int.negSucc n • a.val) i = -(((n.succ : ℤ) • a.val) i)
    simp [Int.negSucc_eq]; ring)
  neg_add_cancel a := RevLex.ext (by ext i; exact neg_add_cancel _)
  add_comm a b := RevLex.ext (by ext i; exact add_comm _ _)
  sub_eq_add_neg a b := RevLex.ext (by ext i; exact sub_eq_add_neg _ _)

def lt (a b : RevLex) : Prop :=
  ∃ i : ℕ, b.val i < a.val i ∧ ∀ j, i < j → a.val j = b.val j

instance : LT RevLex := ⟨RevLex.lt⟩
instance : LE RevLex := ⟨fun a b => a = b ∨ a < b⟩

lemma lt_irrefl (a : RevLex) : ¬ a < a := by
  rintro ⟨i, hi, _⟩
  exact _root_.lt_irrefl _ hi

lemma lt_trans {a b c : RevLex} (hab : a < b) (hbc : b < c) : a < c := by
  rcases hab with ⟨i, hi, hia⟩
  rcases hbc with ⟨j, hj, hjb⟩
  rcases _root_.lt_trichotomy i j with hij | rfl | hji
  · refine ⟨j, ?_, fun k hk => ?_⟩
    · rw [hia j hij]; exact hj
    · rw [hia k (_root_.lt_trans hij hk), hjb k hk]
  · refine ⟨i, _root_.lt_trans hj hi, fun k hk => ?_⟩
    rw [hia k hk, hjb k hk]
  · refine ⟨i, ?_, fun k hk => ?_⟩
    · rw [← hjb i hji]; exact hi
    · rw [hia k hk, hjb k (_root_.lt_trans hji hk)]

lemma lt_trichotomy (a b : RevLex) : a < b ∨ a = b ∨ b < a := by
  by_cases h : a = b
  · exact Or.inr (Or.inl h)
  · have hne : (a.val - b.val).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      apply h
      apply RevLex.ext
      ext i
      have h0i : (a.val - b.val) i = 0 := congrArg (fun f => f i) h0
      rw [Finsupp.sub_apply, sub_eq_zero] at h0i
      exact h0i
    let m := (a.val - b.val).support.max' hne
    have hm_mem : m ∈ (a.val - b.val).support := Finset.max'_mem _ hne
    have hm_ne : a.val m ≠ b.val m := by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero] at hm_mem
      exact hm_mem
    have hm_max : ∀ j, m < j → a.val j = b.val j := by
      intro j hj
      by_contra hne'
      have hj_mem : j ∈ (a.val - b.val).support := by
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero]; exact hne'
      exact not_lt_of_ge (Finset.le_max' _ j hj_mem) hj
    rcases _root_.lt_trichotomy (b.val m) (a.val m) with hlt | heq | hgt
    · exact Or.inl ⟨m, hlt, hm_max⟩
    · exact (hm_ne heq.symm).elim
    · exact Or.inr (Or.inr ⟨m, hgt, fun j hj => (hm_max j hj).symm⟩)

instance : LinearOrder RevLex where
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (lt_trans hab hbc)
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inr hab, ?_⟩
      rintro (rfl | hba)
      · exact lt_irrefl _ hab
      · exact lt_irrefl _ (lt_trans hab hba)
    · rintro ⟨rfl | hab, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact hab
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact (lt_irrefl _ (lt_trans hab hba)).elim
  le_total a b := by
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  toDecidableLE := Classical.decRel _

instance : IsOrderedAddMonoid RevLex where
  add_le_add_left a b hab c := by
    rcases hab with rfl | ⟨i, hi, hia⟩
    · exact le_rfl
    · refine Or.inr ⟨i, ?_, fun j hj => ?_⟩
      · simp only [val_add, Finsupp.add_apply]; omega
      · simp only [val_add, Finsupp.add_apply, hia j hj]

def single (n : ℕ) : RevLex := ⟨Finsupp.single n 1⟩

lemma single_lt_zero (n : ℕ) : single n < 0 := by
  refine ⟨n, ?_, fun j hj => ?_⟩
  · simp [single, val_zero]
  · simp [single, val_zero, Finsupp.single_eq_of_ne (ne_of_gt hj)]

lemma nsmul_single_lt_of_support_lt {n k : ℕ} (hk : 0 < k) {f : RevLex}
    (hf : ∀ j, n ≤ j → f.val j = 0) : k • single n < f := by
  refine ⟨n, ?_, fun j hj => ?_⟩
  · have hfn : f.val n = 0 := hf n le_rfl
    change f.val n < (k • (Finsupp.single n (1 : ℤ))) n
    simp [hfn, hk]
  · have hfj : f.val j = 0 := hf j (le_of_lt hj)
    change (k • (Finsupp.single n (1 : ℤ))) j = f.val j
    simp [hfj, Finsupp.single_eq_of_ne (ne_of_gt hj)]

lemma single_lt_single {m n : ℕ} (h : m < n) : single n < single m := by
  have h1 := nsmul_single_lt_of_support_lt (n := n) (k := 1) one_pos (f := single m) (fun j hj => by
    change (Finsupp.single m (1 : ℤ)) j = 0
    exact Finsupp.single_eq_of_ne (by omega))
  simpa using h1

lemma exists_bound (f : RevLex) : ∃ n : ℕ, ∀ j, n ≤ j → f.val j = 0 := by
  by_cases h : f.val.support.Nonempty
  · refine ⟨f.val.support.max' h + 1, fun j hj => ?_⟩
    by_contra hne
    have hmem : j ∈ f.val.support := Finsupp.mem_support_iff.mpr hne
    have := Finset.le_max' _ j hmem
    omega
  · refine ⟨0, fun j _ => ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    simp [h]

def ofMonom (α : ℕ →₀ ℕ) : RevLex :=
  ⟨Finsupp.mapRange (fun n : ℕ => (n : ℤ)) rfl α⟩

lemma ofMonom_add (α β : ℕ →₀ ℕ) : ofMonom (α + β) = ofMonom α + ofMonom β :=
  RevLex.ext (by ext i; simp [ofMonom, val_add, Finsupp.mapRange_apply])

lemma ofMonom_zero : ofMonom 0 = 0 :=
  RevLex.ext (by ext i; simp [ofMonom, val_zero])

lemma ofMonom_injective : Function.Injective ofMonom := by
  intro α β h
  ext i
  have hi : (ofMonom α).val i = (ofMonom β).val i := congrArg (fun x => x.val i) h
  simp only [ofMonom, Finsupp.mapRange_apply] at hi
  exact Int.ofNat.inj hi

end RevLex

abbrev P0 := MvPolynomial ℕ ℚ
abbrev F0 := FractionRing P0
abbrev Γ0 := WithZero (Multiplicative RevLex)

def vPolyAux (p : P0) : Γ0 :=
  if hp : p = 0 then 0
  else
    let hne : p.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h; exact hp (MvPolynomial.support_eq_empty.mp h)
    ↑(Multiplicative.ofAdd (p.support.sup' hne RevLex.ofMonom))

lemma vPolyAux_zero : vPolyAux 0 = 0 := dif_pos rfl

lemma vPolyAux_ne_zero {p : P0} (hp : p ≠ 0) :
    vPolyAux p = ↑(Multiplicative.ofAdd (p.support.sup'
      (Finset.nonempty_iff_ne_empty.mpr (fun h => hp (MvPolynomial.support_eq_empty.mp h)))
      RevLex.ofMonom)) := dif_neg hp

lemma vPolyAux_one : vPolyAux 1 = 1 := by
  rw [vPolyAux_ne_zero one_ne_zero]
  have hs : (1 : P0).support = {0} := by
    ext α; simp
  have hsup : (1 : P0).support.sup'
      (Finset.nonempty_iff_ne_empty.mpr (fun h => one_ne_zero (MvPolynomial.support_eq_empty.mp h)))
      RevLex.ofMonom = 0 := by
    simp [hs, RevLex.ofMonom_zero]
  rw [hsup, ofAdd_zero]
  rfl

lemma vPolyAux_add_le (p q : P0) : vPolyAux (p + q) ≤ max (vPolyAux p) (vPolyAux q) := by
  by_cases hpq : p + q = 0
  · simp [hpq, vPolyAux_zero]
  · rw [vPolyAux_ne_zero hpq]
    have hnepq : (p + q).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun h => hpq (MvPolynomial.support_eq_empty.mp h))
    obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup' hnepq RevLex.ofMonom
    rw [hmax]
    have hmem : α ∈ p.support ∨ α ∈ q.support :=
      Finset.mem_union.mp (MvPolynomial.support_add hα)
    rcases hmem with hmem | hmem
    · have hp : p ≠ 0 := by intro h; simp [h] at hmem
      refine le_trans ?_ (le_max_left _ _)
      rw [vPolyAux_ne_zero hp]
      exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (Finset.le_sup' RevLex.ofMonom hmem))
    · have hq : q ≠ 0 := by intro h; simp [h] at hmem
      refine le_trans ?_ (le_max_right _ _)
      rw [vPolyAux_ne_zero hq]
      exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (Finset.le_sup' RevLex.ofMonom hmem))

lemma vPolyAux_mul (p q : P0) : vPolyAux (p * q) = vPolyAux p * vPolyAux q := by
  by_cases hp : p = 0
  · simp [hp, vPolyAux_zero]
  by_cases hq : q = 0
  · simp [hq, vPolyAux_zero]
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  rw [vPolyAux_ne_zero hpq, vPolyAux_ne_zero hp, vPolyAux_ne_zero hq]
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  have hnep : p.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun h => hp (MvPolynomial.support_eq_empty.mp h))
  have hneq : q.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun h => hq (MvPolynomial.support_eq_empty.mp h))
  obtain ⟨α₀, hα₀, hmaxp⟩ := Finset.exists_mem_eq_sup' hnep RevLex.ofMonom
  obtain ⟨β₀, hβ₀, hmaxq⟩ := Finset.exists_mem_eq_sup' hneq RevLex.ofMonom
  rw [hmaxp, hmaxq, ← RevLex.ofMonom_add]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro γ hγ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hγ
    obtain ⟨⟨α, β⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    have hα : α ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hβ : β ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    rw [← hmem, RevLex.ofMonom_add, RevLex.ofMonom_add]
    have h1 : RevLex.ofMonom α ≤ RevLex.ofMonom α₀ := hmaxp ▸ Finset.le_sup' RevLex.ofMonom hα
    have h2 : RevLex.ofMonom β ≤ RevLex.ofMonom β₀ := hmaxq ▸ Finset.le_sup' RevLex.ofMonom hβ
    exact add_le_add h1 h2
  · have hmem : α₀ + β₀ ∈ (p * q).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (α₀, β₀)]
      · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα₀) (MvPolynomial.mem_support_iff.mp hβ₀)
      · rintro ⟨α, β⟩ hmem hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
        by_contra hmul
        have hα : α ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul)
        have hβ : β ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul)
        have h1 : RevLex.ofMonom α ≤ RevLex.ofMonom α₀ := hmaxp ▸ Finset.le_sup' RevLex.ofMonom hα
        have h2 : RevLex.ofMonom β ≤ RevLex.ofMonom β₀ := hmaxq ▸ Finset.le_sup' RevLex.ofMonom hβ
        have hsum : RevLex.ofMonom α + RevLex.ofMonom β = RevLex.ofMonom α₀ + RevLex.ofMonom β₀ := by
          rw [← RevLex.ofMonom_add, hmem, RevLex.ofMonom_add]
        have h1eq : RevLex.ofMonom α = RevLex.ofMonom α₀ := by
          by_contra hne1
          have hlt1 : RevLex.ofMonom α < RevLex.ofMonom α₀ := lt_of_le_of_ne h1 hne1
          exact ne_of_lt (add_lt_add_of_lt_of_le hlt1 h2) hsum
        have h2eq : RevLex.ofMonom β = RevLex.ofMonom β₀ := by
          rw [h1eq] at hsum; exact add_left_cancel hsum
        exact hne (Prod.ext (RevLex.ofMonom_injective h1eq) (RevLex.ofMonom_injective h2eq))
      · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
    exact Finset.le_sup' RevLex.ofMonom hmem

def vPoly : Valuation P0 Γ0 where
  toFun := vPolyAux
  map_zero' := vPolyAux_zero
  map_one' := vPolyAux_one
  map_mul' := vPolyAux_mul
  map_add_le_max' := vPolyAux_add_le

lemma vPoly_eq_zero_iff (p : P0) : vPoly p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    change vPolyAux p = 0 at h
    rw [vPolyAux_ne_zero hp] at h
    exact WithZero.coe_ne_zero h
  · rintro rfl; exact vPoly.map_zero

lemma vPoly_X (n : ℕ) : vPoly (MvPolynomial.X n) = ↑(Multiplicative.ofAdd (RevLex.single n)) := by
  change vPolyAux (MvPolynomial.X n) = _
  have hne : (MvPolynomial.X n : P0) ≠ 0 := MvPolynomial.X_ne_zero n
  rw [vPolyAux_ne_zero hne]
  have hs : (MvPolynomial.X n : P0).support = {Finsupp.single n 1} := by
    rw [MvPolynomial.X, MvPolynomial.support_monomial, if_neg one_ne_zero]
  have hval : RevLex.ofMonom (Finsupp.single n 1) = RevLex.single n := by
    apply RevLex.ext
    ext i
    simp only [RevLex.ofMonom, RevLex.single, Finsupp.mapRange_apply]
    by_cases h : i = n
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne h]
  have hsup : (MvPolynomial.X n : P0).support.sup'
      (Finset.nonempty_iff_ne_empty.mpr (fun h => hne (MvPolynomial.support_eq_empty.mp h)))
      RevLex.ofMonom = RevLex.single n := by
    have h1 : ∀ α ∈ (MvPolynomial.X n : P0).support, RevLex.ofMonom α = RevLex.single n := by
      intro α hα
      rw [hs, Finset.mem_singleton] at hα
      rw [hα, hval]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro α hα; rw [h1 α hα]
    · rw [← hval]
      exact Finset.le_sup' RevLex.ofMonom (by rw [hs]; exact Finset.mem_singleton_self _)
  rw [hsup]

def vF0 : Valuation F0 Γ0 :=
  vPoly.extendToLocalization
    (fun p hp => by
      change vPoly p ≠ 0
      intro h0
      exact nonZeroDivisors.ne_zero hp ((vPoly_eq_zero_iff p).mp h0))
    F0

lemma vF0_algebraMap (p : P0) : vF0 (algebraMap P0 F0 p) = vPoly p := by
  unfold vF0
  exact Valuation.extendToLocalization_apply_map_apply vPoly _ F0 p

lemma vF0_eq_zero_iff (x : F0) : vF0 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have h1 : vF0 (x * x⁻¹) = 1 := by rw [mul_inv_cancel₀ hx, vF0.map_one]
    rw [vF0.map_mul, h, zero_mul] at h1
    exact zero_ne_one h1
  · rintro rfl; exact vF0.map_zero

def xF0 (n : ℕ) : F0 := algebraMap P0 F0 (MvPolynomial.X n)

lemma vF0_xF0 (n : ℕ) : vF0 (xF0 n) = ↑(Multiplicative.ofAdd (RevLex.single n)) := by
  rw [xF0, vF0_algebraMap, vPoly_X]

lemma vF0_xF0_pow_lt {a : F0} (ha : a ≠ 0) :
    ∃ n : ℕ, ∀ m k : ℕ, 0 < m → (vF0 (xF0 n)) ^ m < (vF0 a) ^ k := by
  have hva : vF0 a ≠ 0 := fun h => ha ((vF0_eq_zero_iff a).mp h)
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hva
  let f : RevLex := Multiplicative.toAdd g
  obtain ⟨n, hn⟩ := RevLex.exists_bound f
  refine ⟨n, fun m k hm => ?_⟩
  rw [vF0_xF0, ← hg]
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_lt_coe]
  have hpow1 : (Multiplicative.ofAdd (RevLex.single n)) ^ m = Multiplicative.ofAdd (m • RevLex.single n) :=
    (ofAdd_nsmul m (RevLex.single n)).symm
  have hpow2 : g ^ k = Multiplicative.ofAdd (k • f) := by
    have : g = Multiplicative.ofAdd f := (ofAdd_toAdd g).symm
    rw [this, ← ofAdd_nsmul]
  rw [hpow1, hpow2, Multiplicative.ofAdd_lt]
  apply RevLex.nsmul_single_lt_of_support_lt hm
  intro j hj
  change (k • f.val) j = 0
  simp [hn j hj]

abbrev F := AlgebraicClosure F0

def A0 : ValuationSubring F0 := vF0.valuationSubring

def A0_equiv_map : A0 ≃+* A0.toSubring.map (algebraMap F0 F) :=
  RingEquiv.ofBijective
    (RingHom.codRestrict ((algebraMap F0 F).comp A0.toSubring.subtype)
      (A0.toSubring.map (algebraMap F0 F)) (fun x => ⟨x.1, x.2, rfl⟩))
    ⟨fun x y h => by
      ext
      have h' : algebraMap F0 F x.1 = algebraMap F0 F y.1 := congrArg Subtype.val h
      exact (algebraMap F0 F).injective h',
     fun ⟨_, x, hx, hxz⟩ => ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩

def A0_in_F : LocalSubring F where
  toSubring := A0.toSubring.map (algebraMap F0 F)
  isLocalRing := A0_equiv_map.isLocalRing

lemma exists_ext_valSubring : ∃ B : ValuationSubring F, A0_in_F ≤ B.toLocalSubring :=
  A0_in_F.exists_le_valuationSubring

def B : ValuationSubring F := Classical.choose exists_ext_valSubring

lemma A0_le_B : A0_in_F ≤ B.toLocalSubring := Classical.choose_spec exists_ext_valSubring

abbrev ΓF := B.ValueGroup
def vF : Valuation F ΓF := B.valuation

lemma vF_lt_of_vF0_lt {x y : F0} (hy : y ≠ 0) (h : vF0 x < vF0 y) :
    vF (algebraMap F0 F x) < vF (algebraMap F0 F y) := by
  have hyF : algebraMap F0 F y ≠ 0 := fun h0 => hy ((algebraMap F0 F).injective (by simpa using h0))
  have hdiv_lt : vF0 (x / y) < 1 := by
    by_contra hge
    push Not at hge
    have hmul : vF0 y ≤ vF0 (x / y) * vF0 y := by
      have := mul_le_mul_left hge (vF0 y)
      simpa [mul_comm] using this
    rw [← map_mul, div_mul_cancel₀ _ hy] at hmul
    exact not_lt_of_ge hmul h
  have hmemA0 : x / y ∈ A0 := le_of_lt hdiv_lt
  have hmemA0F : algebraMap F0 F (x / y) ∈ A0_in_F.toSubring := ⟨x / y, hmemA0, rfl⟩
  obtain ⟨hle, _⟩ := LocalSubring.le_def.mp A0_le_B
  have hmemB : algebraMap F0 F (x / y) ∈ B := hle hmemA0F
  have hnotunitA0 : ¬ IsUnit (⟨x / y, hmemA0⟩ : A0) := by
    intro hu
    obtain ⟨u, hu'⟩ := hu
    have hmul1 : (↑u⁻¹ : A0).val * (x / y) = 1 := by
      have := congrArg Subtype.val u.inv_mul
      simpa [hu'] using this
    have hv1 : vF0 ((↑u⁻¹ : A0).val) * vF0 (x / y) = 1 := by
      rw [← map_mul, hmul1, map_one]
    have hle1 : vF0 ((↑u⁻¹ : A0).val) ≤ 1 := (↑u⁻¹ : A0).property
    have hlt1 : vF0 ((↑u⁻¹ : A0).val) * vF0 (x / y) < 1 := by
      calc vF0 ((↑u⁻¹ : A0).val) * vF0 (x / y) ≤ 1 * vF0 (x / y) :=
            mul_le_mul_left hle1 (vF0 (x / y))
        _ = vF0 (x / y) := one_mul _
        _ < 1 := hdiv_lt
    exact ne_of_lt hlt1 hv1
  have hnotunitA0F : ¬ IsUnit (⟨algebraMap F0 F (x / y), hmemA0F⟩ : A0_in_F.toSubring) := by
    intro hu
    have hu' : IsUnit (A0_equiv_map ⟨x / y, hmemA0⟩) := hu
    have hu'' : IsUnit (A0_equiv_map.symm (A0_equiv_map ⟨x / y, hmemA0⟩)) := hu'.map A0_equiv_map.symm
    rw [RingEquiv.symm_apply_apply] at hu''
    exact hnotunitA0 hu''
  have hnotunitB : ¬ IsUnit (⟨algebraMap F0 F (x / y), hmemB⟩ : B) := by
    intro hu
    exact hnotunitA0F (isUnit_of_map_unit (Subring.inclusion hle) ⟨algebraMap F0 F (x / y), hmemA0F⟩ hu)
  have hlt1 : vF (algebraMap F0 F (x / y)) < 1 :=
    (B.valuation_lt_one_iff ⟨algebraMap F0 F (x / y), hmemB⟩).mp
      ((IsLocalRing.mem_maximalIdeal _).mpr hnotunitB)
  have hvyF : vF (algebraMap F0 F y) ≠ 0 := fun h0 => hyF ((Valuation.zero_iff vF).mp h0)
  have hmul_lt : vF (algebraMap F0 F (x / y)) * vF (algebraMap F0 F y) <
      1 * vF (algebraMap F0 F y) := by
    have hle' : vF (algebraMap F0 F (x / y)) * vF (algebraMap F0 F y) ≤
        1 * vF (algebraMap F0 F y) := mul_le_mul_left (le_of_lt hlt1) _
    apply lt_of_le_of_ne hle'
    intro heq
    exact ne_of_lt hlt1 (mul_right_cancel₀ hvyF heq)
  rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hy, one_mul] at hmul_lt
  exact hmul_lt

lemma exists_pow_eq_vF0 {y : F} (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : F0), 0 < m ∧ a ≠ 0 ∧ (vF y) ^ m = vF (algebraMap F0 F a) := by
  have halg : IsIntegral F0 y := Algebra.IsIntegral.isIntegral y
  let p := minpoly F0 y
  have hp_root : Polynomial.aeval y p = 0 := minpoly.aeval F0 y
  have hcoeff0_ne : p.coeff 0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
    have hirr : Irreducible p := minpoly.irreducible halg
    obtain ⟨q, hq⟩ := hX
    have hunit := hirr.isUnit_or_isUnit hq
    rcases hunit with hXunit | hqunit
    · exact Polynomial.not_isUnit_X hXunit
    · have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqunit
      have hqne : q ≠ 0 := hqunit.ne_zero
      have heval : y * Polynomial.aeval y q = 0 := by
        have := congrArg (Polynomial.aeval y) hq
        simpa [hp_root] using this.symm
      rcases mul_eq_zero.mp heval with rfl | hq0
      · exact hy rfl
      · have hqeq := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
        rw [hqeq, Polynomial.aeval_C] at hq0
        have : q.coeff 0 = 0 := (algebraMap F0 F).injective (by simpa using hq0)
        rw [hqeq, this, map_zero] at hqne
        exact hqne rfl
  have hsupp_ne : p.support.Nonempty := ⟨0, Polynomial.mem_support_iff.mpr hcoeff0_ne⟩
  let f : ℕ → ΓF := fun i => vF (algebraMap F0 F (p.coeff i) * y ^ i)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hsupp_ne f
  have hex : ∃ j ∈ p.support, j ≠ i₀ ∧ f j = f i₀ := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ j ∈ p.support.erase i₀, f j < f i₀ := fun j hj =>
      lt_of_le_of_ne (hmax ▸ Finset.le_sup' f (Finset.mem_of_mem_erase hj))
        (hno j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have hsum0 : ∑ i ∈ p.support, algebraMap F0 F (p.coeff i) * y ^ i = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hp_root
    have hsplit : algebraMap F0 F (p.coeff i₀) * y ^ i₀ =
        -(∑ j ∈ p.support.erase i₀, algebraMap F0 F (p.coeff j) * y ^ j) := by
      have := Finset.add_sum_erase p.support (fun i => algebraMap F0 F (p.coeff i) * y ^ i) hi₀
      rw [hsum0] at this
      exact eq_neg_of_add_eq_zero_left this
    have hv_eq : f i₀ = vF (∑ j ∈ p.support.erase i₀, algebraMap F0 F (p.coeff j) * y ^ j) := by
      change vF (algebraMap F0 F (p.coeff i₀) * y ^ i₀) = _
      rw [hsplit, vF.map_neg]
    have hfne : f i₀ ≠ 0 := by
      intro h0
      have hmul0 := (Valuation.zero_iff vF).mp h0
      rcases mul_eq_zero.mp hmul0 with hc | hy0
      · exact Polynomial.mem_support_iff.mp hi₀ ((algebraMap F0 F).injective (by simpa using hc))
      · exact hy (eq_zero_of_pow_eq_zero hy0)
    have hv_lt : vF (∑ j ∈ p.support.erase i₀, algebraMap F0 F (p.coeff j) * y ^ j) < f i₀ :=
      Valuation.map_sum_lt vF hfne (fun j hj => hstrict j hj)
    exact ne_of_lt hv_lt hv_eq.symm
  obtain ⟨j, hj, hjne, hfeq⟩ := hex
  have hci : p.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
  have hcj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · refine ⟨i₀ - j, p.coeff j / p.coeff i₀, Nat.sub_pos_of_lt hlt, div_ne_zero hcj hci, ?_⟩
    have h1 : vF (algebraMap F0 F (p.coeff j)) * vF y ^ j =
        vF (algebraMap F0 F (p.coeff i₀)) * vF y ^ i₀ := by
      simpa [f, map_mul, map_pow] using hfeq
    have hpow : vF y ^ i₀ = vF y ^ j * vF y ^ (i₀ - j) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hvyj : vF y ^ j ≠ 0 := pow_ne_zero j (fun h0 => hy ((Valuation.zero_iff vF).mp h0))
    have h2 : vF (algebraMap F0 F (p.coeff j)) = vF (algebraMap F0 F (p.coeff i₀)) * vF y ^ (i₀ - j) := by
      apply mul_right_cancel₀ hvyj
      rw [h1, hpow]
      ac_rfl
    have hciF : vF (algebraMap F0 F (p.coeff i₀)) ≠ 0 := fun h0 =>
      hci ((algebraMap F0 F).injective (by simpa using (Valuation.zero_iff vF).mp h0))
    rw [map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ hciF]
  · refine ⟨j - i₀, p.coeff i₀ / p.coeff j, Nat.sub_pos_of_lt hgt, div_ne_zero hci hcj, ?_⟩
    have h1 : vF (algebraMap F0 F (p.coeff j)) * vF y ^ j =
        vF (algebraMap F0 F (p.coeff i₀)) * vF y ^ i₀ := by
      simpa [f, map_mul, map_pow] using hfeq
    have hpow : vF y ^ j = vF y ^ i₀ * vF y ^ (j - i₀) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
    have hvyi : vF y ^ i₀ ≠ 0 := pow_ne_zero i₀ (fun h0 => hy ((Valuation.zero_iff vF).mp h0))
    have h2 : vF (algebraMap F0 F (p.coeff j)) * vF y ^ (j - i₀) = vF (algebraMap F0 F (p.coeff i₀)) := by
      apply mul_right_cancel₀ hvyi
      rw [← h1, hpow]
      ac_rfl
    have hcjF : vF (algebraMap F0 F (p.coeff j)) ≠ 0 := fun h0 =>
      hcj ((algebraMap F0 F).injective (by simpa using (Valuation.zero_iff vF).mp h0))
    rw [map_div₀, map_div₀, ← h2, mul_div_cancel_left₀ _ hcjF]

def xF (n : ℕ) : F := algebraMap F0 F (xF0 n)

lemma xF_ne_zero (n : ℕ) : xF n ≠ 0 := by
  intro h
  have h0 : xF0 n = 0 := (algebraMap F0 F).injective (by simpa [xF] using h)
  have hv := vF0_xF0 n
  rw [h0, vF0.map_zero] at hv
  exact WithZero.coe_ne_zero hv.symm

def γF (n : ℕ) : ΓFˣ :=
  Units.mk0 (vF (xF n)) (fun h => xF_ne_zero n ((Valuation.zero_iff vF).mp h))

lemma γF_strictAnti : StrictAnti γF := by
  intro m n hmn
  change vF (xF n) < vF (xF m)
  apply vF_lt_of_vF0_lt
  · intro h0; have := vF0_xF0 m; rw [h0, vF0.map_zero] at this; exact WithZero.coe_ne_zero this.symm
  · rw [vF0_xF0, vF0_xF0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    exact RevLex.single_lt_single hmn

lemma γF_lt_one (n : ℕ) : (γF n : ΓF) < 1 := by
  change vF (xF n) < 1
  rw [← map_one vF, ← map_one (algebraMap F0 F)]
  apply vF_lt_of_vF0_lt one_ne_zero
  rw [vF0_xF0, vF0.map_one]
  exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (RevLex.single_lt_zero n))

lemma vF_no_nilpotent {y : F} (hy : y ≠ 0) :
    ∃ n : ℕ, ∀ k : ℕ, (γF n : ΓF) < vF (y ^ k) := by
  obtain ⟨m, a, hm, ha, heq⟩ := exists_pow_eq_vF0 hy
  obtain ⟨n, hn⟩ := vF0_xF0_pow_lt ha
  refine ⟨n, fun k => ?_⟩
  have hlt : vF (algebraMap F0 F (xF0 n ^ m)) < vF (algebraMap F0 F (a ^ k)) := by
    apply vF_lt_of_vF0_lt (pow_ne_zero k ha)
    rw [map_pow, map_pow]
    exact hn m k hm
  rw [map_pow, map_pow, map_pow, map_pow, ← heq, ← pow_mul, mul_comm m k, pow_mul] at hlt
  rw [map_pow]
  by_contra hle
  push Not at hle
  have := pow_le_pow_left' hle m
  exact not_lt_of_ge this hlt

lemma γF_coinitial (g : ΓFˣ) : ∃ n : ℕ, γF n < g := by
  obtain ⟨y, hy⟩ := B.valuation_surjective (g : ΓF)
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, map_zero] at hy; exact g.ne_zero hy.symm
  obtain ⟨n, hn⟩ := vF_no_nilpotent hy_ne
  refine ⟨n, ?_⟩
  have h1 := hn 1
  rw [pow_one] at h1
  change (γF n : ΓF) < (g : ΓF)
  rw [← hy]
  exact h1

lemma countable_F : Countable F := by
  have hP0 : Countable P0 := by
    refine Function.Injective.countable (f := fun p : P0 => Finsupp.onFinset p.support (fun α => p.coeff α)
      (fun α h => MvPolynomial.mem_support_iff.mpr h)) ?_
    intro p q h
    ext α
    have := congrArg (fun f : (ℕ →₀ ℕ) →₀ ℚ => f α) h
    simpa using this
  have hF0 : Countable F0 := by
    have hsurj : Function.Surjective (fun p : P0 × nonZeroDivisors P0 =>
        IsLocalization.mk' F0 p.1 p.2) := by
      intro x
      obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P0) x
      exact ⟨(a, b), rfl⟩
    exact hsurj.countable
  have hcard : Cardinal.mk F ≤ max (Cardinal.mk F0) Cardinal.aleph0 :=
    Algebra.IsAlgebraic.cardinalMk_le_max F0 F
  have hcardF0 : Cardinal.mk F0 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  exact Cardinal.mk_le_aleph0_iff.mp (hcard.trans (max_le hcardF0 le_rfl))

section CompletionProps

variable {E : Type} [Field E] [IsAlgClosed E] [Countable E]
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]
variable (xSeq : ℕ → E) (γ : ℕ → Γˣ)
  (hxSeq : ∀ n, Valued.v (xSeq n) = (γ n : Γ))
  (hγ_anti : StrictAnti γ) (hγ_lt1 : ∀ n, (γ n : Γ) < 1)
  (hγ_coinit : ∀ g : Γˣ, ∃ n, γ n < g)

lemma restrict_lt_iff_embedding {R : Type*} [Ring R] [Valued R Γ]
    (a : R) (g : (MonoidWithZeroHom.ofClass (Valued.v : Valuation R Γ)).ValueGroup₀) :
    Valued.v.restrict a < g ↔
      Valued.v a < MonoidWithZeroHom.ValueGroup₀.embedding g := by
  rw [← (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono).lt_iff_lt,
    Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]
  rfl

def embedUnit {R : Type*} [Ring R] [Valued R Γ]
    (g : (MonoidWithZeroHom.ofClass (Valued.v : Valuation R Γ)).ValueGroup₀ˣ) : Γˣ :=
  Units.mk0 (MonoidWithZeroHom.ValueGroup₀.embedding g.val) (by
    intro h0
    have hpos : (0 : _) < g.val := zero_lt_iff.mpr g.ne_zero
    have h1 := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono hpos
    rw [map_zero, h0] at h1
    exact lt_irrefl 0 h1)

omit [IsAlgClosed E] [Countable E] in
include hxSeq hγ_coinit in
lemma mem_nhds_of_v_lt (z : UniformSpace.Completion E) (ε : Γˣ) :
    {y : UniformSpace.Completion E | Valued.v (y - z) < (ε : Γ)} ∈ nhds z := by
  obtain ⟨n, hn⟩ := hγ_coinit ε
  rw [Valued.mem_nhds]
  have hne : Valued.v.restrict (xSeq n : UniformSpace.Completion E) ≠ 0 := by
    intro h0
    have h1 := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h0
    rw [Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀, map_zero] at h1
    change Valued.v (xSeq n : UniformSpace.Completion E) = 0 at h1
    rw [Valued.valuedCompletion_apply, hxSeq n] at h1
    exact (γ n).ne_zero h1
  refine ⟨Units.mk0 (Valued.v.restrict (xSeq n : UniformSpace.Completion E)) hne, fun y hy => ?_⟩
  change Valued.v (y - z) < (ε : Γ)
  change Valued.v.restrict (y - z) < Valued.v.restrict (xSeq n : UniformSpace.Completion E) at hy
  rw [Valuation.restrict_lt_iff, Valued.valuedCompletion_apply, hxSeq n] at hy
  exact lt_trans hy hn

omit [IsAlgClosed E] [Countable E] in
include hxSeq hγ_coinit in
lemma isCountablyGenerated_uniformity_completion :
    (uniformity (UniformSpace.Completion E)).IsCountablyGenerated := by
  have hbasis : (uniformity (UniformSpace.Completion E)).HasBasis
      (fun _ : ℕ => True) (fun n => {p : UniformSpace.Completion E × UniformSpace.Completion E |
        Valued.v (p.2 - p.1) < (γ n : Γ)}) := by
    rw [Filter.hasBasis_iff]
    intro U
    rw [(Valued.hasBasis_uniformity (UniformSpace.Completion E) Γ).mem_iff]
    constructor
    · rintro ⟨g, -, hg⟩
      obtain ⟨n, hn⟩ := hγ_coinit (embedUnit g)
      refine ⟨n, trivial, fun p hp => hg ?_⟩
      change Valued.v.restrict (p.2 - p.1) < g.val
      rw [restrict_lt_iff_embedding]
      exact lt_trans hp hn
    · rintro ⟨n, -, hn⟩
      have hne : Valued.v.restrict (xSeq n : UniformSpace.Completion E) ≠ 0 := by
        intro h0
        have h1 := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h0
        rw [Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀, map_zero] at h1
        change Valued.v (xSeq n : UniformSpace.Completion E) = 0 at h1
        rw [Valued.valuedCompletion_apply, hxSeq n] at h1
        exact (γ n).ne_zero h1
      refine ⟨Units.mk0 _ hne, trivial, fun p hp => hn ?_⟩
      change Valued.v (p.2 - p.1) < (γ n : Γ)
      change Valued.v.restrict (p.2 - p.1) < Valued.v.restrict (xSeq n : UniformSpace.Completion E) at hp
      rw [Valuation.restrict_lt_iff, Valued.valuedCompletion_apply, hxSeq n] at hp
      exact hp
  exact hbasis.isCountablyGenerated

lemma polish_of_metric {α : Type*} (M : MetricSpace α)
    (hcomp : @CompleteSpace α M.toUniformSpace)
    (hsep : @TopologicalSpace.SeparableSpace α M.toUniformSpace.toTopologicalSpace) :
    @PolishSpace α M.toUniformSpace.toTopologicalSpace :=
  inferInstance

omit [IsAlgClosed E] in
include hxSeq hγ_coinit in
lemma polishSpace_completion : PolishSpace (UniformSpace.Completion E) := by
  have : (uniformity (UniformSpace.Completion E)).IsCountablyGenerated :=
    isCountablyGenerated_uniformity_completion xSeq γ hxSeq hγ_coinit
  obtain ⟨I, hI⟩ := UniformSpace.metrizable_uniformity (UniformSpace.Completion E)
  have htop : I.toUniformSpace.toTopologicalSpace =
      (UniformSpace.Completion.uniformSpace E).toTopologicalSpace := by
    rw [hI]
  have hT0 : @T0Space (UniformSpace.Completion E) I.toUniformSpace.toTopologicalSpace := by
    rw [htop]; infer_instance
  let M : MetricSpace (UniformSpace.Completion E) :=
    @MetricSpace.ofT0PseudoMetricSpace (UniformSpace.Completion E) I hT0
  have hM_unif : M.toUniformSpace = UniformSpace.Completion.uniformSpace E := hI
  have hM_top : M.toUniformSpace.toTopologicalSpace =
      (UniformSpace.Completion.uniformSpace E).toTopologicalSpace := htop
  have hcomp : @CompleteSpace (UniformSpace.Completion E) M.toUniformSpace := by
    rw [hM_unif]; infer_instance
  have hsep : @TopologicalSpace.SeparableSpace (UniformSpace.Completion E) M.toUniformSpace.toTopologicalSpace := by
    rw [hM_top]
    exact ⟨Set.range ((↑) : E → UniformSpace.Completion E), Set.countable_range _,
      UniformSpace.Completion.denseRange_coe⟩
  have hpol : @PolishSpace (UniformSpace.Completion E) M.toUniformSpace.toTopologicalSpace :=
    polish_of_metric M hcomp hsep
  rw [← hM_top]
  exact hpol

omit [IsAlgClosed E] [Countable E] in
include hγ_coinit in
lemma cauchySeq_of_v_sub_le {u : ℕ → UniformSpace.Completion E}
    (hu : ∀ k m, k ≤ m → Valued.v (u m - u k) ≤ (γ k : Γ)) :
    CauchySeq u := by
  rw [cauchySeq_iff]
  intro U hU
  rw [(Valued.hasBasis_uniformity (UniformSpace.Completion E) Γ).mem_iff] at hU
  obtain ⟨g, -, hg⟩ := hU
  obtain ⟨N, hN⟩ := hγ_coinit (embedUnit g)
  refine ⟨N, fun m hm n hn => hg ?_⟩
  change Valued.v.restrict (u n - u m) < g.val
  rw [restrict_lt_iff_embedding]
  have hdiff : u n - u m = (u n - u N) - (u m - u N) := by abel
  rw [hdiff]
  calc Valued.v ((u n - u N) - (u m - u N))
      ≤ max (Valued.v (u n - u N)) (Valued.v (u m - u N)) := Valuation.map_sub _ _ _
    _ ≤ (γ N : Γ) := max_le (hu N n hn) (hu N m hm)
    _ < MonoidWithZeroHom.ValueGroup₀.embedding g.val := hN

lemma pow_le_pow_of_one_le {a : Γ} (ha : 1 ≤ a) {m n : ℕ} (hmn : m ≤ n) :
    a ^ m ≤ a ^ n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    calc a ^ m ≤ a ^ k := ih
      _ = a ^ k * 1 := (mul_one _).symm
      _ ≤ a ^ k * a := mul_le_mul_right ha _
      _ = a ^ (k + 1) := (pow_succ _ _).symm

lemma pow_le_self_of_le_one {a : Γ} (ha : a ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    a ^ n ≤ a := by
  induction hn with
  | refl => simp
  | @step k _ ih =>
    calc a ^ (k + 1) = a ^ k * a := pow_succ _ _
      _ ≤ a * 1 := mul_le_mul' ih ha
      _ = a := mul_one _

lemma root_v_le_of_monic {R : Type*} [Field R] [Valued R Γ]
    {q : Polynomial R} (hq : q.Monic) {M : Γˣ} (hM1 : (1 : Γ) ≤ M)
    (hMc : ∀ j < q.natDegree, Valued.v (q.coeff j) ≤ M)
    {r : R} (hr : q.eval r = 0) :
    Valued.v r ≤ M := by
  by_contra hgt
  push Not at hgt
  have h1lt : (1 : Γ) < Valued.v r := lt_of_le_of_lt hM1 hgt
  let d := q.natDegree
  have hsum : r ^ d + ∑ j ∈ Finset.range d, q.coeff j * r ^ j = 0 := by
    have he := Polynomial.eval_eq_sum_range (p := q) (x := r)
    rw [Finset.sum_range_succ, hq.coeff_natDegree, one_mul, add_comm] at he
    rw [← he, hr]
  have hterm : ∀ j ∈ Finset.range d, Valued.v (q.coeff j * r ^ j) < Valued.v (r ^ d) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [map_mul, map_pow, map_pow]
    have h1 : Valued.v (q.coeff j) * Valued.v r ^ j ≤ (M : Γ) * Valued.v r ^ j :=
      mul_le_mul_left (hMc j hj) _
    have hvr_pos : Valued.v r ^ j ≠ 0 := pow_ne_zero j (ne_of_gt (lt_trans zero_lt_one h1lt))
    have h2 : (M : Γ) * Valued.v r ^ j < Valued.v r * Valued.v r ^ j := by
      apply lt_of_le_of_ne (mul_le_mul_left (le_of_lt hgt) _)
      intro heq
      exact ne_of_lt hgt (mul_right_cancel₀ hvr_pos heq)
    have h3 : Valued.v r * Valued.v r ^ j = Valued.v r ^ (j + 1) := by rw [pow_succ']
    have h4 : Valued.v r ^ (j + 1) ≤ Valued.v r ^ d :=
      pow_le_pow_of_one_le (le_of_lt h1lt) hj
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (h3 ▸ h2) h4)
  have hrd_ne : Valued.v (r ^ d) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero d (ne_of_gt (lt_trans zero_lt_one h1lt))
  have hsum_lt : Valued.v (∑ j ∈ Finset.range d, q.coeff j * r ^ j) < Valued.v (r ^ d) :=
    Valuation.map_sum_lt Valued.v hrd_ne hterm
  have hneg : r ^ d = -(∑ j ∈ Finset.range d, q.coeff j * r ^ j) := eq_neg_of_add_eq_zero_left hsum
  have heq : Valued.v (r ^ d) = Valued.v (∑ j ∈ Finset.range d, q.coeff j * r ^ j) := by
    rw [hneg, Valuation.map_neg]
  exact ne_of_lt hsum_lt heq.symm

lemma multiset_pow_lt_prod {α : Type*} {s : Multiset α} (hs : s ≠ 0)
    {c : Γ} {f : α → Γ} (hf : ∀ a ∈ s, c < f a) :
    c ^ s.card < (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    have ha : c < f a := hf a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht; simpa using ha
    · have hih : c ^ t.card < (t.map f).prod :=
        ih ht (fun b hb => hf b (Multiset.mem_cons_of_mem hb))
      have hpos2 : (t.map f).prod ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hih)
      have h1 : c * c ^ t.card ≤ c * (t.map f).prod := mul_le_mul_right (le_of_lt hih) c
      have h2 : c * (t.map f).prod < f a * (t.map f).prod := by
        apply lt_of_le_of_ne (mul_le_mul_left (le_of_lt ha) _)
        intro heq
        exact ne_of_lt ha (mul_right_cancel₀ hpos2 heq)
      exact lt_of_le_of_lt h1 h2

omit [Countable E] in
include hxSeq hγ_anti hγ_lt1 hγ_coinit in
lemma isAlgClosed_completion : IsAlgClosed (UniformSpace.Completion E) := by
  apply IsAlgClosed.of_exists_root
  intro p hp_monic hp_irr
  have hd_pos : 0 < p.natDegree := hp_irr.natDegree_pos
  set d := p.natDegree
  have hM_ex : ∃ M : Γˣ, (1 : Γ) ≤ M ∧ ∀ j < d, Valued.v (p.coeff j) ≤ M := by
    let S : Finset Γ := insert 1 ((Finset.range d).image (fun j => Valued.v (p.coeff j)))
    have hSne : S.Nonempty := Finset.insert_nonempty _ _
    let m : Γ := S.max' hSne
    have h1m : (1 : Γ) ≤ m := Finset.le_max' S 1 (Finset.mem_insert_self _ _)
    have hm_ne : m ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one h1m)
    refine ⟨Units.mk0 m hm_ne, h1m, fun j hj => ?_⟩
    exact Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))
  obtain ⟨M, hM1, hMc⟩ := hM_ex
  let ε : ℕ → Γˣ := fun k =>
    if ((γ k) ^ d * M⁻¹ ^ d : Γˣ) ≤ 1 then (γ k) ^ d * M⁻¹ ^ d else 1
  have hε_le1 : ∀ k, (ε k : Γ) ≤ 1 := by
    intro k; dsimp only [ε]
    split_ifs with h
    · exact h
    · exact le_rfl
  have hε_le_pow : ∀ k, (ε k : Γ) * (M : Γ) ^ d ≤ (γ k : Γ) ^ d := by
    intro k; dsimp only [ε]
    split_ifs with h
    · push_cast
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ M.ne_zero, one_pow, mul_one]
    · push Not at h
      have h1 : (1 : Γ) ≤ ((γ k) ^ d * M⁻¹ ^ d : Γˣ) := le_of_lt h
      have h2 := mul_le_mul_left h1 ((M : Γ) ^ d)
      push_cast at h2
      rw [one_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ M.ne_zero, one_pow, mul_one] at h2
      simpa using h2
  have happrox : ∀ k : ℕ, ∃ c : ℕ → E, ∀ j < d,
      Valued.v ((c j : UniformSpace.Completion E) - p.coeff j) < (ε k : Γ) := by
    intro k
    have hcoeff : ∀ j : ℕ, ∃ y : E,
        Valued.v ((y : UniformSpace.Completion E) - p.coeff j) < (ε k : Γ) := by
      intro j
      have hnhds : {z : UniformSpace.Completion E | Valued.v (z - p.coeff j) < (ε k : Γ)} ∈
          nhds (p.coeff j) :=
        mem_nhds_of_v_lt xSeq γ hxSeq hγ_coinit (p.coeff j) (ε k)
      obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open
        isOpen_interior ⟨p.coeff j, mem_interior_iff_mem_nhds.mpr hnhds⟩
      have hy' : (y : UniformSpace.Completion E) ∈
          {z : UniformSpace.Completion E | Valued.v (z - p.coeff j) < (ε k : Γ)} :=
        interior_subset hy
      exact ⟨y, hy'⟩
    exact ⟨fun j => Classical.choose (hcoeff j), fun j _ => Classical.choose_spec (hcoeff j)⟩
  let c : ℕ → ℕ → E := fun k => Classical.choose (happrox k)
  have hc : ∀ k, ∀ j < d, Valued.v ((c k j : UniformSpace.Completion E) - p.coeff j) < (ε k : Γ) :=
    fun k => Classical.choose_spec (happrox k)
  let q : ℕ → Polynomial E := fun k =>
    Polynomial.X ^ d + ∑ j ∈ Finset.range d, Polynomial.C (c k j) * Polynomial.X ^ j
  have hq_coeff : ∀ k j, j < d → (q k).coeff j = c k j := by
    intro k j hj
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (ne_of_lt hj), zero_add,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hj)).elim
  have hq_deg_sum : ∀ k,
      (∑ j ∈ Finset.range d, Polynomial.C (c k j) * Polynomial.X ^ j).degree <
        (Polynomial.X ^ d : Polynomial E).degree := by
    intro k
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    have hlt : ∀ j ∈ Finset.range d,
        (Polynomial.C (c k j) * Polynomial.X ^ j).degree < (d : WithBot ℕ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      calc (Polynomial.C (c k j) * Polynomial.X ^ j).degree
          ≤ (Polynomial.C (c k j)).degree + (Polynomial.X ^ j).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (j : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
        _ = (j : WithBot ℕ) := zero_add _
        _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr hj
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr hlt
  have hq_monic : ∀ k, (q k).Monic := fun k =>
    (Polynomial.monic_X_pow d).add_of_left (hq_deg_sum k)
  have hq_natDegree : ∀ k, (q k).natDegree = d := by
    intro k
    have hdeg : (q k).degree = d := by
      dsimp only [q]
      rw [Polynomial.degree_add_eq_left_of_degree_lt (hq_deg_sum k), Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hq_root_le : ∀ k (r : E), (q k).eval r = 0 → Valued.v r ≤ M := by
    intro k r hr
    apply root_v_le_of_monic (hq_monic k) hM1 _ hr
    intro j hj
    rw [hq_natDegree k] at hj
    rw [hq_coeff k j hj]
    rw [← Valued.valuedCompletion_apply (c k j)]
    have hdiff : (c k j : UniformSpace.Completion E) =
        ((c k j : UniformSpace.Completion E) - p.coeff j) + p.coeff j := by abel
    rw [hdiff]
    calc Valued.v (((c k j : UniformSpace.Completion E) - p.coeff j) + p.coeff j)
        ≤ max (Valued.v ((c k j : UniformSpace.Completion E) - p.coeff j)) (Valued.v (p.coeff j)) :=
          Valuation.map_add _ _ _
      _ ≤ max (ε k : Γ) (M : Γ) := max_le_max (le_of_lt (hc k j hj)) (hMc j hj)
      _ ≤ (M : Γ) := max_le (le_trans (hε_le1 k) hM1) le_rfl
  let ι : E →+* UniformSpace.Completion E := UniformSpace.Completion.coeRingHom
  have hι_apply : ∀ a : E, ι a = (a : UniformSpace.Completion E) := fun _ => rfl
  have hval_p_sub_q : ∀ k (r : E), Valued.v r ≤ M →
      Valued.v (p.eval (ι r) - ι ((q k).eval r)) ≤ (γ k : Γ) ^ d := by
    intro k r hr
    have hdiff_eval : p.eval (ι r) - ι ((q k).eval r) =
        ∑ j ∈ Finset.range d, (p.coeff j - ι (c k j)) * (ι r) ^ j := by
      have hp_eq : p.eval (ι r) =
          (ι r) ^ d + ∑ j ∈ Finset.range d, p.coeff j * (ι r) ^ j := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp_monic.coeff_natDegree, one_mul, add_comm]
      have hq_eq : ι ((q k).eval r) =
          (ι r) ^ d + ∑ j ∈ Finset.range d, ι (c k j) * (ι r) ^ j := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          map_add, map_pow, map_sum, map_mul]
      rw [hp_eq, hq_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hdiff_eval]
    refine Valuation.map_sum_le Valued.v fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    have hvr : Valued.v (ι r) ≤ M := by
      rw [hι_apply, Valued.valuedCompletion_apply]; exact hr
    calc Valued.v (ι (c k j) - p.coeff j) * Valued.v (ι r) ^ j
        ≤ (ε k : Γ) * (M : Γ) ^ j :=
          mul_le_mul' (le_of_lt (hc k j hj)) (pow_le_pow_left' hvr j)
      _ ≤ (ε k : Γ) * (M : Γ) ^ d :=
          mul_le_mul_right (pow_le_pow_of_one_le hM1 (le_of_lt hj)) _
      _ ≤ (γ k : Γ) ^ d := hε_le_pow k
  have hval_next : ∀ k (r : E), (q k).eval r = 0 →
      Valued.v ((q (k + 1)).eval r) ≤ (γ k : Γ) ^ d := by
    intro k r hr
    have hrM : Valued.v r ≤ M := hq_root_le k r hr
    rw [← Valued.valuedCompletion_apply ((q (k + 1)).eval r)]
    change Valued.v (ι ((q (k + 1)).eval r)) ≤ (γ k : Γ) ^ d
    have hsplit : ι ((q (k + 1)).eval r) =
        (p.eval (ι r) - ι ((q k).eval r)) -
        (p.eval (ι r) - ι ((q (k + 1)).eval r)) := by
      rw [hr, map_zero, sub_zero]; abel
    rw [hsplit]
    calc Valued.v _ ≤ max
          (Valued.v (p.eval (ι r) - ι ((q k).eval r)))
          (Valued.v (p.eval (ι r) - ι ((q (k + 1)).eval r))) :=
          Valuation.map_sub _ _ _
      _ ≤ max ((γ k : Γ) ^ d) ((γ (k + 1) : Γ) ^ d) :=
          max_le_max (hval_p_sub_q k r hrM) (hval_p_sub_q (k + 1) r hrM)
      _ = (γ k : Γ) ^ d :=
          max_eq_left (pow_le_pow_left' (le_of_lt (hγ_anti (Nat.lt_succ_self k))) d)
  have hstep : ∀ k (r : E), (q k).eval r = 0 →
      ∃ r' : E, (q (k + 1)).eval r' = 0 ∧ Valued.v (r' - r) ≤ (γ k : Γ) := by
    intro k r hr
    have hsplit := IsAlgClosed.splits (q (k + 1))
    have hprod := hsplit.eq_prod_roots
    rw [(hq_monic (k + 1)).leadingCoeff, map_one, one_mul] at hprod
    have hcard : (q (k + 1)).roots.card = d := by
      rw [← hq_natDegree (k + 1)]
      exact hsplit.natDegree_eq_card_roots.symm
    have heval_prod : (q (k + 1)).eval r = ((q (k + 1)).roots.map (fun s => r - s)).prod := by
      conv_lhs => rw [hprod]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      ext s
      simp
    have hprod_le : ((q (k + 1)).roots.map (fun s => Valued.v (r - s))).prod ≤ (γ k : Γ) ^ d := by
      have h1 : Valued.v ((q (k + 1)).eval r) =
          ((q (k + 1)).roots.map (fun s => Valued.v (r - s))).prod := by
        rw [heval_prod, map_multiset_prod, Multiset.map_map]
        rfl
      rw [← h1]
      exact hval_next k r hr
    by_contra hno
    push Not at hno
    have hall : ∀ s ∈ (q (k + 1)).roots, (γ k : Γ) < Valued.v (r - s) := by
      intro s hs
      have hroot : (q (k + 1)).eval s = 0 := Polynomial.isRoot_of_mem_roots hs
      have hgt := hno s hroot
      rwa [Valuation.map_sub_swap] at hgt
    have hne : (q (k + 1)).roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    have hprod_gt := multiset_pow_lt_prod hne hall
    rw [hcard] at hprod_gt
    exact not_lt_of_ge hprod_le hprod_gt
  have hx0 : ∃ r : E, (q 0).eval r = 0 := by
    have hdeg0 : (q 0).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (hq_monic 0).ne_zero, hq_natDegree 0]
      intro h0
      have : d = 0 := WithBot.coe_injective h0
      omega
    exact IsAlgClosed.exists_root (q 0) hdeg0
  let build : (k : ℕ) → {r : E // (q k).eval r = 0} :=
    Nat.rec ⟨Classical.choose hx0, Classical.choose_spec hx0⟩
      (fun k prev =>
        ⟨Classical.choose (hstep k prev.1 prev.2), (Classical.choose_spec (hstep k prev.1 prev.2)).1⟩)
  let x : ℕ → E := fun k => (build k).1
  have hx_root : ∀ k, (q k).eval (x k) = 0 := fun k => (build k).2
  have hx_step : ∀ k, Valued.v (x (k + 1) - x k) ≤ (γ k : Γ) := fun k =>
    (Classical.choose_spec (hstep k (build k).1 (build k).2)).2
  have hx_diff : ∀ k m, k ≤ m →
      Valued.v (ι (x m) - ι (x k)) ≤ (γ k : Γ) := by
    intro k m hkm
    induction hkm with
    | refl => simp
    | @step m hkm ih =>
      have hsplit : ι (x (m + 1)) - ι (x k) =
          (ι (x (m + 1)) - ι (x m)) + (ι (x m) - ι (x k)) := by abel
      rw [hsplit]
      have h1 : Valued.v (ι (x (m + 1)) - ι (x m)) ≤ (γ k : Γ) := by
        rw [← map_sub, hι_apply, Valued.valuedCompletion_apply]
        exact le_trans (hx_step m) (hγ_anti.antitone hkm)
      exact le_trans (Valuation.map_add _ _ _) (max_le h1 ih)
  have hcauchy : CauchySeq (fun k => ι (x k)) :=
    cauchySeq_of_v_sub_le γ hγ_coinit hx_diff
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨a, ?_⟩
  have hcont : Continuous (fun z : UniformSpace.Completion E => p.eval z) := p.continuous
  have hlim1 : Filter.Tendsto (fun k => p.eval (ι (x k))) Filter.atTop (nhds (p.eval a)) :=
    (hcont.tendsto a).comp ha
  have hlim2 : Filter.Tendsto (fun k => p.eval (ι (x k))) Filter.atTop (nhds 0) := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    rw [Valued.mem_nhds] at hU
    obtain ⟨g, hg⟩ := hU
    obtain ⟨N, hN⟩ := hγ_coinit (embedUnit g)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk => hg ?_⟩
    change Valued.v.restrict (p.eval (ι (x k)) - 0) < g.val
    rw [sub_zero, restrict_lt_iff_embedding]
    have hle1 : Valued.v (p.eval (ι (x k))) ≤ (γ k : Γ) ^ d := by
      have h0 := hval_p_sub_q k (x k) (hq_root_le k (x k) (hx_root k))
      rwa [hx_root k, map_zero, sub_zero] at h0
    have hpow_le : (γ k : Γ) ^ d ≤ (γ k : Γ) :=
      pow_le_self_of_le_one (le_of_lt (hγ_lt1 k)) hd_pos
    exact lt_of_le_of_lt (le_trans hle1 (le_trans hpow_le (hγ_anti.antitone hk))) hN
  exact tendsto_nhds_unique hlim1 hlim2

omit [IsAlgClosed E] [Countable E] in
include hxSeq hγ_coinit in
lemma no_nilpotent_completion
    (hnoF : ∀ y : E, y ≠ 0 → ∃ n : ℕ, ∀ k : ℕ, (γ n : Γ) < Valued.v (y ^ k))
    {z : UniformSpace.Completion E} (hz : z ≠ 0) :
    ¬ Filter.Tendsto (fun k : ℕ => z ^ k) Filter.atTop (nhds 0) := by
  have hvz_ne : Valued.v z ≠ 0 := fun h0 => hz ((Valuation.zero_iff Valued.v).mp h0)
  let g0 : Γˣ := Units.mk0 (Valued.v z) hvz_ne
  have hnhds : {w : UniformSpace.Completion E | Valued.v (w - z) < (g0 : Γ)} ∈ nhds z :=
    mem_nhds_of_v_lt xSeq γ hxSeq hγ_coinit z g0
  obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open
    isOpen_interior ⟨z, mem_interior_iff_mem_nhds.mpr hnhds⟩
  have hyv : (y : UniformSpace.Completion E) ∈
      {w : UniformSpace.Completion E | Valued.v (w - z) < Valued.v z} := interior_subset hy
  have hv_eq : Valued.v y = Valued.v z := by
    rw [← Valued.valuedCompletion_apply y]
    have hsplit : (y : UniformSpace.Completion E) = z + ((y : UniformSpace.Completion E) - z) := by abel
    rw [hsplit]
    exact Valuation.map_add_eq_of_lt_left Valued.v hyv
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv_eq; exact hvz_ne hv_eq.symm
  obtain ⟨n, hn⟩ := hnoF y hy_ne
  intro htend
  have hU : {w : UniformSpace.Completion E | Valued.v (w - 0) < (γ n : Γ)} ∈
      nhds (0 : UniformSpace.Completion E) :=
    mem_nhds_of_v_lt xSeq γ hxSeq hγ_coinit 0 (γ n)
  have hev := Filter.eventually_atTop.mp ((Filter.tendsto_def.mp htend) _ hU)
  obtain ⟨N, hN⟩ := hev
  have hlt : Valued.v (z ^ N) < (γ n : Γ) := by
    have := hN N le_rfl
    simpa using this
  have hgt : (γ n : Γ) < Valued.v (z ^ N) := by
    have := hn N
    rwa [map_pow, hv_eq, ← map_pow] at this
  exact lt_asymm hlt hgt

omit [IsAlgClosed E] in
include hxSeq hγ_anti hγ_coinit in
lemma cardinal_completion :
    Cardinal.mk (UniformSpace.Completion E) = Cardinal.continuum := by
  apply le_antisymm
  · have hseq : ∀ z : UniformSpace.Completion E, ∃ u : ℕ → E,
        Filter.Tendsto (fun n => (u n : UniformSpace.Completion E)) Filter.atTop (nhds z) := by
      intro z
      have happrox : ∀ n : ℕ, ∃ y : E, Valued.v ((y : UniformSpace.Completion E) - z) < (γ n : Γ) := by
        intro n
        have hnhds := mem_nhds_of_v_lt xSeq γ hxSeq hγ_coinit z (γ n)
        obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open
          isOpen_interior ⟨z, mem_interior_iff_mem_nhds.mpr hnhds⟩
        have hy' : (y : UniformSpace.Completion E) ∈
            {w : UniformSpace.Completion E | Valued.v (w - z) < (γ n : Γ)} := interior_subset hy
        exact ⟨y, hy'⟩
      let u : ℕ → E := fun n => Classical.choose (happrox n)
      have hu : ∀ n, Valued.v ((u n : UniformSpace.Completion E) - z) < (γ n : Γ) :=
        fun n => Classical.choose_spec (happrox n)
      refine ⟨u, ?_⟩
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro U hU
      rw [Valued.mem_nhds] at hU
      obtain ⟨g, hg⟩ := hU
      obtain ⟨N, hN⟩ := hγ_coinit (embedUnit g)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => hg ?_⟩
      change Valued.v.restrict ((u n : UniformSpace.Completion E) - z) < g.val
      rw [restrict_lt_iff_embedding]
      exact lt_trans (lt_of_lt_of_le (hu n) (hγ_anti.antitone hn)) hN
    let f : UniformSpace.Completion E → (ℕ → E) := fun z => Classical.choose (hseq z)
    have hf_inj : Function.Injective f := by
      intro z1 z2 h
      have h1 := Classical.choose_spec (hseq z1)
      have h2 := Classical.choose_spec (hseq z2)
      change Filter.Tendsto (fun n => (f z1 n : UniformSpace.Completion E)) Filter.atTop (nhds z1) at h1
      change Filter.Tendsto (fun n => (f z2 n : UniformSpace.Completion E)) Filter.atTop (nhds z2) at h2
      rw [h] at h1
      exact tendsto_nhds_unique h1 h2
    calc Cardinal.mk (UniformSpace.Completion E)
        ≤ Cardinal.mk (ℕ → E) := Cardinal.mk_le_of_injective hf_inj
      _ = (Cardinal.mk E) ^ Cardinal.aleph0 := by
          simp [Cardinal.mk_pi, Cardinal.prod_const]
      _ ≤ Cardinal.aleph0 ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_right Cardinal.mk_le_aleph0
      _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0
  · let ι : E →+* UniformSpace.Completion E := UniformSpace.Completion.coeRingHom
    let partialSum : (ℕ → Bool) → ℕ → UniformSpace.Completion E :=
      fun b N => ∑ i ∈ Finset.range N, if b i then ι (xSeq i) else 0
    have hcauchy : ∀ b : ℕ → Bool, CauchySeq (partialSum b) := by
      intro b
      apply cauchySeq_of_v_sub_le γ hγ_coinit
      intro k m hkm
      have hdiff : partialSum b m - partialSum b k =
          ∑ i ∈ Finset.Ico k m, if b i then ι (xSeq i) else 0 := by
        dsimp only [partialSum]
        rw [← Finset.sum_range_add_sum_Ico _ hkm, add_sub_cancel_left]
      rw [hdiff]
      refine Valuation.map_sum_le Valued.v fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      split_ifs
      · change Valued.v (xSeq i : UniformSpace.Completion E) ≤ (γ k : Γ)
        rw [Valued.valuedCompletion_apply, hxSeq i]
        exact hγ_anti.antitone hi.1
      · simp
    let L : (ℕ → Bool) → UniformSpace.Completion E :=
      fun b => Classical.choose (cauchySeq_tendsto_of_complete (hcauchy b))
    have hL : ∀ b, Filter.Tendsto (partialSum b) Filter.atTop (nhds (L b)) :=
      fun b => Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy b))
    have hL_inj : Function.Injective L := by
      intro b1 b2 hEq
      by_contra hne
      have hex : ∃ i, b1 i ≠ b2 i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      let k := Nat.find hex
      have hk_ne : b1 k ≠ b2 k := Nat.find_spec hex
      have hk_min : ∀ i < k, b1 i = b2 i := fun i hi =>
        Classical.by_contradiction (fun h => Nat.find_min hex hi h)
      have hterm_val : ∀ N, k < N →
          Valued.v (partialSum b1 N - partialSum b2 N) = (γ k : Γ) := by
        intro N hN
        have hsplit : partialSum b1 N - partialSum b2 N =
            ((if b1 k then ι (xSeq k) else 0) - (if b2 k then ι (xSeq k) else 0)) +
            ∑ i ∈ Finset.Ico (k + 1) N,
              ((if b1 i then ι (xSeq i) else 0) - (if b2 i then ι (xSeq i) else 0)) := by
          dsimp only [partialSum]
          rw [← Finset.sum_sub_distrib]
          rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hN)]
          rw [Finset.sum_range_succ]
          have hzero : ∑ i ∈ Finset.range k,
              ((if b1 i then ι (xSeq i) else 0) - (if b2 i then ι (xSeq i) else 0)) = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [hk_min i (Finset.mem_range.mp hi), sub_self]
          rw [hzero, zero_add]
        rw [hsplit]
        have hmain : Valued.v ((if b1 k then ι (xSeq k) else 0) -
            (if b2 k then ι (xSeq k) else 0)) = (γ k : Γ) := by
          cases hb1 : b1 k <;> cases hb2 : b2 k
          · exact (hk_ne (hb1.trans hb2.symm)).elim
          · simp [Valuation.map_neg]; change Valued.v (xSeq k : UniformSpace.Completion E) = _
            rw [Valued.valuedCompletion_apply, hxSeq k]
          · simp; change Valued.v (xSeq k : UniformSpace.Completion E) = _
            rw [Valued.valuedCompletion_apply, hxSeq k]
          · exact (hk_ne (hb1.trans hb2.symm)).elim
        have htail : Valued.v (∑ i ∈ Finset.Ico (k + 1) N,
            ((if b1 i then ι (xSeq i) else 0) - (if b2 i then ι (xSeq i) else 0))) < (γ k : Γ) := by
          refine Valuation.map_sum_lt Valued.v (γ k).ne_zero fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          have h1 : Valued.v (if b1 i then ι (xSeq i) else 0) < (γ k : Γ) := by
            split_ifs
            · change Valued.v (xSeq i : UniformSpace.Completion E) < (γ k : Γ)
              rw [Valued.valuedCompletion_apply, hxSeq i]
              exact hγ_anti hi.1
            · rw [map_zero]; exact zero_lt_iff.mpr (γ k).ne_zero
          have h2 : Valued.v (if b2 i then ι (xSeq i) else 0) < (γ k : Γ) := by
            split_ifs
            · change Valued.v (xSeq i : UniformSpace.Completion E) < (γ k : Γ)
              rw [Valued.valuedCompletion_apply, hxSeq i]
              exact hγ_anti hi.1
            · rw [map_zero]; exact zero_lt_iff.mpr (γ k).ne_zero
          exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
        rw [Valuation.map_add_eq_of_lt_left Valued.v (hmain.symm ▸ htail), hmain]
      have htend0 : Filter.Tendsto (fun N => partialSum b1 N - partialSum b2 N)
          Filter.atTop (nhds 0) := by
        have := (hL b1).sub (hL b2)
        rwa [hEq, sub_self] at this
      have hU := mem_nhds_of_v_lt xSeq γ hxSeq hγ_coinit 0 (γ k)
      have hev := Filter.eventually_atTop.mp ((Filter.tendsto_def.mp htend0) _ hU)
      obtain ⟨N, hN⟩ := hev
      have hlt : Valued.v (partialSum b1 (max N (k + 1)) - partialSum b2 (max N (k + 1))) < (γ k : Γ) := by
        have := hN (max N (k + 1)) (le_max_left _ _)
        simpa using this
      rw [hterm_val (max N (k + 1)) (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))] at hlt
      exact lt_irrefl _ hlt
    calc Cardinal.continuum
        = Cardinal.mk (ℕ → Bool) := by
          rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat,
            Cardinal.lift_id, Cardinal.lift_id, Cardinal.two_power_aleph0]
      _ ≤ Cardinal.mk (UniformSpace.Completion E) := Cardinal.mk_le_of_injective hL_inj

end CompletionProps

lemma cardinal_mk_finsupp_le (α β : Type) [AddCommMonoid β] :
    Cardinal.mk (α →₀ β) ≤ max (Cardinal.mk α) (max (Cardinal.mk β) Cardinal.aleph0) := by
  let M := max (Cardinal.mk α) (max (Cardinal.mk β) Cardinal.aleph0)
  have hM_inf : Cardinal.aleph0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hαM : Cardinal.mk α ≤ M := le_max_left _ _
  have hβM : Cardinal.mk β ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hsurj : ∃ g : List (α × β) → (α →₀ β), Function.Surjective g := by
    let g : List (α × β) → (α →₀ β) :=
      fun l => l.foldr (fun p acc => acc + Finsupp.single p.1 p.2) 0
    refine ⟨g, fun f => ?_⟩
    have hex : ∀ s : Finset α, ∃ l : List (α × β),
        g l = ∑ a ∈ s, Finsupp.single a (f a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨[], rfl⟩
      | @insert a s ha ih =>
        obtain ⟨l, hl⟩ := ih
        refine ⟨(a, f a) :: l, ?_⟩
        rw [Finset.sum_insert ha]
        change g l + Finsupp.single a (f a) = Finsupp.single a (f a) + ∑ x ∈ s, Finsupp.single x (f x)
        rw [hl, add_comm]
    obtain ⟨l, hl⟩ := hex f.support
    refine ⟨l, ?_⟩
    rw [hl]
    exact Finsupp.sum_single f
  obtain ⟨g, hg⟩ := hsurj
  have hprod : Cardinal.mk (α × β) ≤ M := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    calc Cardinal.mk α * Cardinal.mk β ≤ M * M := mul_le_mul' hαM hβM
      _ = M := Cardinal.mul_eq_self hM_inf
  calc Cardinal.mk (α →₀ β)
      ≤ Cardinal.mk (List (α × β)) := Cardinal.mk_le_of_surjective hg
    _ ≤ max Cardinal.aleph0 (Cardinal.mk (α × β)) := Cardinal.mk_list_le_max (α × β)
    _ ≤ max Cardinal.aleph0 M := max_le_max le_rfl hprod
    _ = M := max_eq_right hM_inf

lemma cardinal_mk_mvPolynomial_le (ι : Type) :
    Cardinal.mk (MvPolynomial ι ℚ) ≤ max (Cardinal.mk ι) Cardinal.aleph0 := by
  let M := max (Cardinal.mk ι) Cardinal.aleph0
  have hM_inf : Cardinal.aleph0 ≤ M := le_max_right _ _
  have hmon : Cardinal.mk (ι →₀ ℕ) ≤ M := by
    calc Cardinal.mk (ι →₀ ℕ)
        ≤ max (Cardinal.mk ι) (max (Cardinal.mk ℕ) Cardinal.aleph0) := cardinal_mk_finsupp_le ι ℕ
      _ = max (Cardinal.mk ι) Cardinal.aleph0 := by simp
  have hfinj : Function.Injective (fun p : MvPolynomial ι ℚ =>
      Finsupp.onFinset p.support (fun α => p.coeff α)
        (fun α h => MvPolynomial.mem_support_iff.mpr h)) := by
    intro p q h
    ext α
    have := congrArg (fun f : (ι →₀ ℕ) →₀ ℚ => f α) h
    simpa using this
  have hQ : Cardinal.mk ℚ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  calc Cardinal.mk (MvPolynomial ι ℚ)
      ≤ Cardinal.mk ((ι →₀ ℕ) →₀ ℚ) := Cardinal.mk_le_of_injective hfinj
    _ ≤ max (Cardinal.mk (ι →₀ ℕ)) (max (Cardinal.mk ℚ) Cardinal.aleph0) :=
        cardinal_mk_finsupp_le (ι →₀ ℕ) ℚ
    _ ≤ max M (max Cardinal.aleph0 Cardinal.aleph0) :=
        max_le_max hmon (max_le_max hQ le_rfl)
    _ = M := by rw [max_self, max_eq_left hM_inf]

lemma transcendenceBasis_cardinal_eq_continuum (K : Type) [Field K] [CharZero K]
    (hcard : Cardinal.mk K = Cardinal.continuum)
    {s : Set K} (hs : IsTranscendenceBasis ℚ (Subtype.val : s → K)) :
    Cardinal.mk s = Cardinal.continuum := by
  apply le_antisymm
  · rw [← hcard]
    exact Cardinal.mk_subtype_le s
  · let A := Algebra.adjoin ℚ (Set.range (Subtype.val : s → K))
    have : Algebra.IsAlgebraic A K := hs.isAlgebraic
    have hK_le : Cardinal.mk K ≤ max (Cardinal.mk A) Cardinal.aleph0 :=
      Algebra.IsAlgebraic.cardinalMk_le_max A K
    have hA_eq : Cardinal.mk A = Cardinal.mk (MvPolynomial s ℚ) :=
      Cardinal.mk_congr hs.1.aevalEquiv.toEquiv.symm
    have hA_le : Cardinal.mk A ≤ max (Cardinal.mk s) Cardinal.aleph0 := by
      rw [hA_eq]
      exact cardinal_mk_mvPolynomial_le s
    have hcont_le : Cardinal.continuum ≤ max (Cardinal.mk s) Cardinal.aleph0 := by
      calc Cardinal.continuum = Cardinal.mk K := hcard.symm
        _ ≤ max (Cardinal.mk A) Cardinal.aleph0 := hK_le
        _ ≤ max (max (Cardinal.mk s) Cardinal.aleph0) Cardinal.aleph0 := max_le_max hA_le le_rfl
        _ = max (Cardinal.mk s) Cardinal.aleph0 := by rw [max_assoc, max_self]
    rcases le_max_iff.mp hcont_le with h | h
    · exact h
    · exfalso; exact not_lt_of_ge h Cardinal.aleph0_lt_continuum

lemma nonempty_ringEquiv_complex (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (hcard : Cardinal.mk K = Cardinal.continuum) :
    Nonempty (K ≃+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hs_card : Cardinal.mk s = Cardinal.continuum :=
    transcendenceBasis_cardinal_eq_continuum K hcard hs
  have ht_card : Cardinal.mk t = Cardinal.continuum :=
    transcendenceBasis_cardinal_eq_continuum ℂ Cardinal.mk_complex ht
  have heq : Cardinal.mk s = Cardinal.mk t := hs_card.trans ht_card.symm
  obtain ⟨e_st⟩ := Cardinal.eq.mp heq
  let A := Algebra.adjoin ℚ (Set.range (Subtype.val : s → K))
  let B := Algebra.adjoin ℚ (Set.range (Subtype.val : t → ℂ))
  let eAB : A ≃ₐ[ℚ] B :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv ℚ e_st).trans ht.1.aevalEquiv)
  let φ : A →+* ℂ := B.val.toRingHom.comp eAB.toRingHom
  have hφ_inj : Function.Injective φ :=
    Subtype.val_injective.comp eAB.injective
  let _ : Algebra A ℂ := RingHom.toAlgebra φ
  have : Algebra.IsAlgebraic A K := hs.isAlgebraic
  have : Module.IsTorsionFree A ℂ := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a z h
    change φ a * z = 0 at h
    rcases mul_eq_zero.mp h with ha | hz
    · left; exact hφ_inj (ha.trans (map_zero φ).symm)
    · right; exact hz
  let f : K →ₐ[A] ℂ := IsAlgClosed.lift
  have hf_inj : Function.Injective f := f.toRingHom.injective
  have hf_surj : Function.Surjective f := by
    intro z
    have hz_alg : IsAlgebraic B z := ht.isAlgebraic.isAlgebraic z
    obtain ⟨P, hP_ne, hP_root⟩ := hz_alg
    let Q : Polynomial A := P.map eAB.symm.toRingHom
    have hQ_ne : Q ≠ 0 := by
      intro h0
      apply hP_ne
      have : Q.map eAB.toRingHom = 0 := by rw [h0, Polynomial.map_zero]
      rwa [Polynomial.map_map, show eAB.toRingHom.comp eAB.symm.toRingHom = RingHom.id B by
        ext x; simp, Polynomial.map_id] at this
    let QK : Polynomial K := Q.map (algebraMap A K)
    have hQK_ne : QK ≠ 0 := by
      intro h0
      apply hQ_ne
      ext n
      have := congrArg (fun p : Polynomial K => p.coeff n) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      rw [Polynomial.coeff_zero]
      exact this
    have hsplit : QK.Splits := IsAlgClosed.splits QK
    have hprod := hsplit.eq_prod_roots
    have hmap_eq : QK.map f.toRingHom = P.map (algebraMap B ℂ) := by
      dsimp only [QK, Q]
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      ext b
      change f (algebraMap A K (eAB.symm b)) = (b : ℂ)
      rw [f.commutes]
      change B.val (eAB (eAB.symm b)) = (b : ℂ)
      simp
    have heval0 : (QK.map f.toRingHom).eval z = 0 := by
      rw [hmap_eq]
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hP_root
    have heval_prod : (QK.map f.toRingHom).eval z =
        f QK.leadingCoeff * (QK.roots.map (fun r => z - f r)).prod := by
      conv_lhs => rw [hprod]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map, Multiset.map_map]
      congr 2
      ext r
      simp
    rw [heval_prod] at heval0
    have hlc_ne : f QK.leadingCoeff ≠ 0 := by
      intro h0
      exact QK.leadingCoeff_ne_zero.mpr hQK_ne (hf_inj (by simpa using h0))
    rcases mul_eq_zero.mp heval0 with hlc | hprod0
    · exact (hlc_ne hlc).elim
    · rw [Multiset.prod_eq_zero_iff] at hprod0
      obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp hprod0
      exact ⟨r, (sub_eq_zero.mp hr).symm⟩
  exact ⟨RingEquiv.ofBijective f.toRingHom ⟨hf_inj, hf_surj⟩⟩

lemma disproof_of_field (K : Type) [Field K] [tK : TopologicalSpace K]
    [ContinuousAdd K] [ContinuousMul K] [PolishSpace K]
    (e : K ≃+* ℂ)
    (hno : ∀ z : K, z ≠ 0 → ¬ Filter.Tendsto (fun k : ℕ => z ^ k) Filter.atTop (nhds 0)) :
    ¬ (∀ t : TopologicalSpace ℂ,
      @ContinuousAdd ℂ t _ → @ContinuousMul ℂ t _ → @PolishSpace ℂ t →
      ∃ v : AbsoluteValue ℂ ℝ, OMA.S_mo_238809.IsDefinedBy t v) := by
  intro hmain
  let t : TopologicalSpace ℂ := TopologicalSpace.induced e.symm tK
  let _ : TopologicalSpace ℂ := t
  let eHomeo : K ≃ₜ ℂ :=
    { toEquiv := e.toEquiv
      continuous_toFun := by
        rw [continuous_induced_rng]
        have : (e.symm ∘ e.toFun : K → K) = id := funext e.symm_apply_apply
        rw [this]; exact continuous_id
      continuous_invFun := continuous_induced_dom }
  have hadd : @ContinuousAdd ℂ t _ := by
    refine ⟨?_⟩
    have hEq : (fun p : ℂ × ℂ => p.1 + p.2) =
        fun p : ℂ × ℂ => eHomeo (eHomeo.symm p.1 + eHomeo.symm p.2) := by
      ext ⟨x, y⟩
      change x + y = e (e.symm x + e.symm y)
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
    rw [hEq]
    exact eHomeo.continuous.comp
      ((eHomeo.symm.continuous.comp continuous_fst).add
        (eHomeo.symm.continuous.comp continuous_snd))
  have hmul : @ContinuousMul ℂ t _ := by
    refine ⟨?_⟩
    have hEq : (fun p : ℂ × ℂ => p.1 * p.2) =
        fun p : ℂ × ℂ => eHomeo (eHomeo.symm p.1 * eHomeo.symm p.2) := by
      ext ⟨x, y⟩
      change x * y = e (e.symm x * e.symm y)
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
    rw [hEq]
    exact eHomeo.continuous.comp
      ((eHomeo.symm.continuous.comp continuous_fst).mul
        (eHomeo.symm.continuous.comp continuous_snd))
  have hpol : @PolishSpace ℂ t := eHomeo.symm.isClosedEmbedding.polishSpace
  obtain ⟨v, hv⟩ := hmain t hadd hmul hpol
  have hnotopen : ¬ @IsOpen ℂ t {0} := by
    intro h0open
    have hsep : TopologicalSpace.SeparableSpace ℂ := inferInstance
    obtain ⟨D, hD_count, hD_dense⟩ := hsep
    have hsub : (Set.univ : Set ℂ) ⊆ D := by
      intro x _
      have hxopen : IsOpen ({x} : Set ℂ) := by
        have hpre : (fun y : ℂ => y + (-x)) ⁻¹' ({0} : Set ℂ) = {x} := by
          ext y; simp
        rw [← hpre]
        exact h0open.preimage (continuous_id.add continuous_const)
      obtain ⟨y, hyx, hyD⟩ := hD_dense.inter_open_nonempty {x} hxopen (Set.singleton_nonempty x)
      rw [Set.mem_singleton_iff] at hyx
      exact hyx ▸ hyD
    have hC_count : Countable ℂ := by
      have : Countable D := hD_count.to_subtype
      exact Function.Injective.countable (f := fun x : ℂ => (⟨x, hsub (Set.mem_univ x)⟩ : D))
        (fun a b h => congrArg Subtype.val h)
    have hle : Cardinal.mk ℂ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    rw [Cardinal.mk_complex] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  have hy_ex : ∃ y : ℂ, y ≠ 0 ∧ v y < 1 := by
    rw [hv {0}] at hnotopen
    push Not at hnotopen
    obtain ⟨x, hx, hnot⟩ := hnotopen
    rw [Set.mem_singleton_iff] at hx
    subst hx
    obtain ⟨y, hyv, hyne⟩ := hnot 1 one_pos
    rw [sub_zero] at hyv
    exact ⟨y, hyne, hyv⟩
  obtain ⟨y, hy_ne, hyv_lt1⟩ := hy_ex
  have htend_C : Filter.Tendsto (fun k : ℕ => y ^ k) Filter.atTop (@nhds ℂ t 0) := by
    rw [(nhds_basis_opens 0).tendsto_right_iff]
    intro U ⟨h0U, hUopen⟩
    obtain ⟨r, hr_pos, hr⟩ := (hv U).mp hUopen 0 h0U
    have hpow0 : Filter.Tendsto (fun k : ℕ => (v y) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg y) hyv_lt1
    have hev := Filter.eventually_atTop.mp
      ((Filter.tendsto_def.mp hpow0) (Set.Iio r) (Iio_mem_nhds hr_pos))
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun k hk => hr (y ^ k) ?_⟩
    rw [sub_zero, map_pow]
    exact hN k hk
  have hz_ne : e.symm y ≠ 0 := by
    intro h0; exact hy_ne (e.symm.injective (by simpa using h0))
  have htend_K : Filter.Tendsto (fun k : ℕ => (e.symm y) ^ k) Filter.atTop (nhds 0) := by
    have hcomp := (eHomeo.symm.continuous.tendsto 0).comp htend_C
    change Filter.Tendsto (fun k : ℕ => eHomeo.symm (y ^ k)) Filter.atTop (nhds (eHomeo.symm 0)) at hcomp
    have hfun : (fun k : ℕ => eHomeo.symm (y ^ k)) = fun k : ℕ => (e.symm y) ^ k := by
      ext k; exact map_pow e.symm y k
    have h0 : eHomeo.symm 0 = (0 : K) := map_zero e.symm
    rw [hfun, h0] at hcomp
    exact hcomp
  exact hno (e.symm y) hz_ne htend_K

instance instValuedF : Valued F ΓF := Valued.mk' vF

instance instCountableF : Countable F := countable_F

lemma counterexample :
    ¬ (∀ t : TopologicalSpace ℂ,
      @ContinuousAdd ℂ t _ → @ContinuousMul ℂ t _ → @PolishSpace ℂ t →
      ∃ v : AbsoluteValue ℂ ℝ, OMA.S_mo_238809.IsDefinedBy t v) := by
  let K := UniformSpace.Completion F
  have hchar : CharZero K := ⟨fun a b h =>
    Nat.cast_injective ((UniformSpace.Completion.coeRingHom : F →+* K).injective
      (by simpa [map_natCast] using h))⟩
  have hpol : PolishSpace K := polishSpace_completion xF γF (fun _ => rfl) γF_coinitial
  have halg : IsAlgClosed K :=
    isAlgClosed_completion xF γF (fun _ => rfl) γF_strictAnti γF_lt_one γF_coinitial
  have hcard : Cardinal.mk K = Cardinal.continuum :=
    cardinal_completion xF γF (fun _ => rfl) γF_strictAnti γF_coinitial
  obtain ⟨e⟩ := nonempty_ringEquiv_complex K hcard
  have hno : ∀ z : K, z ≠ 0 → ¬ Filter.Tendsto (fun k : ℕ => z ^ k) Filter.atTop (nhds 0) :=
    fun _ hz => no_nilpotent_completion xF γF (fun _ => rfl) γF_coinitial
      (fun _ hy => vF_no_nilpotent hy) hz
  exact disproof_of_field K e hno

end MO238809

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238809.main) :=
  MO238809.counterexample
