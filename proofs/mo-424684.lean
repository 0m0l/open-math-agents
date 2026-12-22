import OMAStatements.S_mo_424684

open OMA.S_mo_424684

namespace OMA.P_mo_424684

section Combinators

lemma rePred_of_exists_computable {α W : Type*} [Primcodable α] [Primcodable W]
    {P : α → Prop} (R : α → W → Bool) (hR : Computable₂ R)
    (hP : ∀ a, P a ↔ ∃ w : W, R a w = true) : REPred P := by
  have hc : Computable₂ (fun a (n : ℕ) =>
      Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := W) n) false (R a)) :=
    (Computable.option_casesOn (Computable.decode.comp Computable.snd)
      (Computable.const false)
      (hR.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).to₂
  have hdom : REPred fun a => (Nat.rfind fun n =>
      Part.some (Option.casesOn (motive := fun _ => Bool)
        (Encodable.decode (α := W) n) false (R a))).Dom :=
    (Partrec.rfind hc.partrec₂).dom_re
  refine hdom.of_eq fun a => ?_
  rw [hP a, Nat.rfind_dom (p := fun n => Part.some (Option.casesOn (motive := fun _ => Bool)
    (Encodable.decode (α := W) n) false (R a)))]
  constructor
  · rintro ⟨n, hn, -⟩
    cases hd : Encodable.decode (α := W) n with
    | none => simp [hd] at hn
    | some w => exact ⟨w, by simpa [hd] using hn⟩
  · rintro ⟨w, hw⟩
    refine ⟨Encodable.encode w, ?_, fun _ => Part.some_dom _⟩
    simp [Encodable.encodek, hw]

def natAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => natAll f n && f n

lemma natAll_eq_true {f : ℕ → Bool} {n : ℕ} :
    natAll f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [natAll]
  | succ n ih =>
    simp only [natAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

lemma computable_natAll {α : Type*} [Primcodable α] {f : α → ℕ → Bool} {n : α → ℕ}
    (hf : Computable₂ f) (hn : Computable n) :
    Computable (fun a => natAll (f a) (n a)) := by
  have h := Computable.nat_rec hn (Computable.const true)
    (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => simp [natAll, ih]

def natAny (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => natAny f n || f n

lemma natAny_eq_true {f : ℕ → Bool} {n : ℕ} :
    natAny f n = true ↔ ∃ i < n, f i = true := by
  induction n with
  | zero => simp [natAny]
  | succ n ih =>
    simp only [natAny, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · exact ⟨n, Nat.lt_succ_self n, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, h⟩
      · exact Or.inr h

lemma computable_natAny {α : Type*} [Primcodable α] {f : α → ℕ → Bool} {n : α → ℕ}
    (hf : Computable₂ f) (hn : Computable n) :
    Computable (fun a => natAny (f a) (n a)) := by
  have h := Computable.nat_rec hn (Computable.const false)
    (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => simp [natAny, ih]

noncomputable def natSum {K : Subfield ℂ} (f : ℕ → K) : ℕ → K
  | 0 => 0
  | n + 1 => natSum f n + f n

lemma natSum_eq_fin_sum {K : Subfield ℂ} (f : ℕ → K) (n : ℕ) :
    natSum f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    rw [natSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma computable_natSum {K : Subfield ℂ} [Primcodable K]
    (hadd : Computable₂ (fun a b : K => a + b))
    {α : Type*} [Primcodable α] {f : α → ℕ → K} {n : α → ℕ}
    (hf : Computable₂ f) (hn : Computable n) :
    Computable (fun a => natSum (f a) (n a)) := by
  have h := Computable.nat_rec hn (Computable.const (0 : K))
    (hadd.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => simp [natSum, ih]

lemma computable_eq_bool {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a = g a)) :=
  (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred.decide.comp (hf.pair hg)

lemma computable_le_bool {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a ≤ g a)) :=
  (Primrec.nat_le.comp Primrec.fst Primrec.snd).computablePred.decide.comp (hf.pair hg)

lemma computable_lt_bool {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a < g a)) :=
  (Primrec.nat_lt.comp Primrec.fst Primrec.snd).computablePred.decide.comp (hf.pair hg)

lemma computable_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {i : α → ℕ} {d : α → β}
    (hl : Computable l) (hi : Computable i) (hd : Computable d) :
    Computable (fun a => (l a).getD (i a) (d a)) := by
  have h := Computable.option_getD (Computable.list_getElem?.comp hl hi) hd
  refine h.of_eq fun a => ?_
  simp [List.getD]

lemma computable_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hP : Computable (fun a => decide (P a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if P a then f a else g a) :=
  (Computable.cond hP hf hg).of_eq fun a => by by_cases h : P a <;> simp [h]

lemma computable_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a && g a) :=
  Primrec.and.to_comp.comp hf hg

lemma computable_or {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a || g a) :=
  Primrec.or.to_comp.comp hf hg

lemma computable_not {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) :
    Computable (fun a => !f a) :=
  Primrec.not.to_comp.comp hf

end Combinators

section FiniteAlgebra

structure AlgData (K : Type*) [Field K] (d : ℕ) where
  m : Fin d → Fin d → Fin d → K
  u : Fin d → K
  hcomm : ∀ i j k, m i j k = m j i k
  hassoc : ∀ i j k l, ∑ r, m i j r * m r k l = ∑ r, m j k r * m i r l
  hone : ∀ j k, ∑ i, u i * m i j k = if j = k then 1 else 0

structure AlgVec {K : Type*} [Field K] {d : ℕ} (D : AlgData K d) where
  val : Fin d → K

lemma AlgVec.ext {K : Type*} [Field K] {d : ℕ} {D : AlgData K d} {a b : AlgVec D}
    (h : ∀ k, a.val k = b.val k) : a = b := by
  cases a; cases b; congr; exact funext h

instance {K : Type*} [Field K] {d : ℕ} (D : AlgData K d) : Zero (AlgVec D) := ⟨⟨0⟩⟩
instance {K : Type*} [Field K] {d : ℕ} (D : AlgData K d) : Add (AlgVec D) :=
  ⟨fun a b => ⟨a.val + b.val⟩⟩
instance {K : Type*} [Field K] {d : ℕ} (D : AlgData K d) : Neg (AlgVec D) :=
  ⟨fun a => ⟨-a.val⟩⟩
instance {K : Type*} [Field K] {d : ℕ} (D : AlgData K d) : Sub (AlgVec D) :=
  ⟨fun a b => ⟨a.val - b.val⟩⟩
instance {K : Type*} [Field K] {d : ℕ} (D : AlgData K d) : One (AlgVec D) := ⟨⟨D.u⟩⟩
noncomputable instance {K : Type*} [Field K] {d : ℕ} (D : AlgData K d) : Mul (AlgVec D) :=
  ⟨fun a b => ⟨fun k => ∑ i, ∑ j, a.val i * b.val j * D.m i j k⟩⟩

noncomputable instance {K : Type*} [Field K] {d : ℕ} (D : AlgData K d) : CommRing (AlgVec D) where
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast n := ⟨fun k => (n : K) * D.u k⟩
  intCast z := ⟨fun k => (z : K) * D.u k⟩
  add_assoc a b c := AlgVec.ext fun k => add_assoc _ _ _
  zero_add a := AlgVec.ext fun k => zero_add _
  add_zero a := AlgVec.ext fun k => add_zero _
  nsmul_zero a := AlgVec.ext fun k => zero_nsmul _
  nsmul_succ n a := AlgVec.ext fun k => succ_nsmul _ _
  zsmul_zero' a := AlgVec.ext fun k => zero_zsmul _
  zsmul_succ' n a := AlgVec.ext fun k => SubNegMonoid.zsmul_succ' n (a.val k)
  zsmul_neg' n a := AlgVec.ext fun k => SubNegMonoid.zsmul_neg' n (a.val k)
  neg_add_cancel a := AlgVec.ext fun k => neg_add_cancel _
  sub_eq_add_neg a b := AlgVec.ext fun k => sub_eq_add_neg _ _
  add_comm a b := AlgVec.ext fun k => add_comm _ _
  left_distrib a b c := AlgVec.ext fun k => by
    change ∑ i, ∑ j, a.val i * (b.val j + c.val j) * D.m i j k =
      (∑ i, ∑ j, a.val i * b.val j * D.m i j k) + (∑ i, ∑ j, a.val i * c.val j * D.m i j k)
    trans ∑ i, ∑ j, (a.val i * b.val j * D.m i j k + a.val i * c.val j * D.m i j k)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    · simp only [Finset.sum_add_distrib]
  right_distrib a b c := AlgVec.ext fun k => by
    change ∑ i, ∑ j, (a.val i + b.val i) * c.val j * D.m i j k =
      (∑ i, ∑ j, a.val i * c.val j * D.m i j k) + (∑ i, ∑ j, b.val i * c.val j * D.m i j k)
    trans ∑ i, ∑ j, (a.val i * c.val j * D.m i j k + b.val i * c.val j * D.m i j k)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    · simp only [Finset.sum_add_distrib]
  zero_mul a := AlgVec.ext fun k => by
    change ∑ i, ∑ j, (0 : K) * a.val j * D.m i j k = 0
    simp
  mul_zero a := AlgVec.ext fun k => by
    change ∑ i, ∑ j, a.val i * (0 : K) * D.m i j k = 0
    simp
  mul_comm a b := AlgVec.ext fun k => by
    change ∑ i, ∑ j, a.val i * b.val j * D.m i j k = ∑ i, ∑ j, b.val i * a.val j * D.m i j k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [D.hcomm j i k]; ring
  one_mul a := AlgVec.ext fun k => by
    change ∑ i, ∑ j, D.u i * a.val j * D.m i j k = a.val k
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ i, D.u i * a.val j * D.m i j k = a.val j * ∑ i, D.u i * D.m i j k := fun j => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [h1, D.hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  mul_one a := AlgVec.ext fun k => by
    change ∑ i, ∑ j, a.val i * D.u j * D.m i j k = a.val k
    have h1 : ∀ i, ∑ j, a.val i * D.u j * D.m i j k = a.val i * ∑ j, D.u j * D.m j i k := fun i => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [D.hcomm i j k]; ring
    simp only [h1, D.hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  mul_assoc a b c := AlgVec.ext fun l => by
    change ∑ r, ∑ k, (∑ i, ∑ j, a.val i * b.val j * D.m i j r) * c.val k * D.m r k l =
      ∑ i, ∑ r, a.val i * (∑ j, ∑ k, b.val j * c.val k * D.m j k r) * D.m i r l
    have lhs : ∑ r, ∑ k, (∑ i, ∑ j, a.val i * b.val j * D.m i j r) * c.val k * D.m r k l =
        ∑ i, ∑ j, ∑ k, a.val i * b.val j * c.val k * ∑ r, D.m i j r * D.m r k l := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ k, ∑ r, ∑ i, ∑ j, a.val i * b.val j * D.m i j r * c.val k * D.m r k l
      · rfl
      · rw [Finset.sum_comm]
        trans ∑ r, ∑ i, ∑ j, ∑ k, a.val i * b.val j * D.m i j r * c.val k * D.m r k l
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
    have rhs : ∑ i, ∑ r, a.val i * (∑ j, ∑ k, b.val j * c.val k * D.m j k r) * D.m i r l =
        ∑ i, ∑ j, ∑ k, a.val i * b.val j * c.val k * ∑ r, D.m j k r * D.m i r l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [lhs, rhs]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [D.hassoc]
  natCast_zero := AlgVec.ext fun k => by
    change ((0 : ℕ) : K) * D.u k = (0 : Fin d → K) k
    simp
  natCast_succ n := AlgVec.ext fun k => by
    change ((n + 1 : ℕ) : K) * D.u k = (n : K) * D.u k + D.u k
    simp [add_mul]
  intCast_ofNat n := AlgVec.ext fun k => by
    change ((n : ℤ) : K) * D.u k = (n : K) * D.u k
    simp
  intCast_negSucc n := AlgVec.ext fun k => by
    change ((Int.negSucc n : ℤ) : K) * D.u k = -(((n + 1 : ℕ) : K) * D.u k)
    simp [Int.negSucc_eq, add_mul, neg_mul]

noncomputable instance {K : Type*} [Field K] {d : ℕ} (D : AlgData K d) : Algebra K (AlgVec D) :=
  RingHom.toAlgebra
    { toFun := fun c => ⟨fun k => c * D.u k⟩
      map_one' := AlgVec.ext fun k => one_mul _
      map_mul' := fun c₁ c₂ => AlgVec.ext fun k => by
        show (c₁ * c₂) * D.u k = ∑ i, ∑ j, (c₁ * D.u i) * (c₂ * D.u j) * D.m i j k
        rw [Finset.sum_comm]
        have h1 : ∀ j, ∑ i, c₁ * D.u i * (c₂ * D.u j) * D.m i j k =
            c₁ * c₂ * D.u j * ∑ i, D.u i * D.m i j k := fun j => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        simp only [h1, D.hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      map_zero' := AlgVec.ext fun k => zero_mul _
      map_add' := fun c₁ c₂ => AlgVec.ext fun k => add_mul _ _ _ }

lemma algVec_zero_val {K : Type*} [Field K] {d : ℕ} {D : AlgData K d} (k : Fin d) :
    (0 : AlgVec D).val k = 0 := rfl

lemma algVec_add_val {K : Type*} [Field K] {d : ℕ} {D : AlgData K d} (a b : AlgVec D) (k : Fin d) :
    (a + b).val k = a.val k + b.val k := rfl

lemma algVec_mul_val {K : Type*} [Field K] {d : ℕ} {D : AlgData K d} (a b : AlgVec D) (k : Fin d) :
    (a * b).val k = ∑ i, ∑ j, a.val i * b.val j * D.m i j k := rfl

lemma algVec_algebraMap_val {K : Type*} [Field K] {d : ℕ} {D : AlgData K d} (c : K) (k : Fin d) :
    (algebraMap K (AlgVec D) c).val k = c * D.u k := rfl

lemma algVec_smul_val {K : Type*} [Field K] {d : ℕ} {D : AlgData K d}
    (c : K) (a : AlgVec D) (k : Fin d) :
    (c • a).val k = c * a.val k := by
  rw [Algebra.smul_def]
  change ∑ i, ∑ j, (c * D.u i) * a.val j * D.m i j k = c * a.val k
  rw [Finset.sum_comm]
  have h1 : ∀ j, ∑ i, c * D.u i * a.val j * D.m i j k =
      c * a.val j * ∑ i, D.u i * D.m i j k := fun j => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [h1, D.hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

lemma exists_algHom_of_algVec {K : Subfield ℂ} {d : ℕ} (D : AlgData K d)
    (hu : ∃ k, D.u k ≠ 0) : Nonempty (AlgVec D →ₐ[K] ℂ) := by
  haveI : Nontrivial (AlgVec D) := by
    obtain ⟨k, hk⟩ := hu
    refine ⟨⟨1, 0, fun h => hk ?_⟩⟩
    exact congr_fun (congr_arg AlgVec.val h) k
  haveI : Module.Finite K (AlgVec D) := by
    let e : (Fin d → K) ≃ₗ[K] AlgVec D :=
      { toFun := AlgVec.mk
        invFun := AlgVec.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun c a => AlgVec.ext fun k => (algVec_smul_val c ⟨a⟩ k).symm }
    exact Module.Finite.equiv e
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (AlgVec D)
  haveI : M.IsMaximal := hM
  letI : Field (AlgVec D ⧸ M) := Ideal.Quotient.field M
  haveI : Module.Finite K (AlgVec D ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K M).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Algebra.IsAlgebraic K (AlgVec D ⧸ M) := Algebra.IsAlgebraic.of_finite K _
  let φ : (AlgVec D ⧸ M) →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨φ.comp (Ideal.Quotient.mkₐ K M)⟩

end FiniteAlgebra

section Nullstellensatz

noncomputable def eqPoly {K : Subfield ℂ} (n : ℕ) (e : List (List K) × K) :
    MvPolynomial (Fin n) K :=
  (∑ i : Fin n, ∑ j : Fin n,
    if i ≤ j then MvPolynomial.C (coeffOf e.1 i j) * (MvPolynomial.X i * MvPolynomial.X j) else 0)
  - MvPolynomial.C e.2

lemma aeval_eqPoly {K : Subfield ℂ} (n : ℕ) (e : List (List K) × K) (x : Fin n → ℂ) :
    MvPolynomial.aeval x (eqPoly n e) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i ≤ j then ((coeffOf e.1 i j : K) : ℂ) * (x i * x j) else 0) - ((e.2 : K) : ℂ) := by
  simp only [eqPoly, map_sub, map_sum, MvPolynomial.aeval_C]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rfl
  · simp [hij]

lemma exists_algHom_of_finite_field {K : Subfield ℂ} (L : Type*) [Field L] [Algebra K L]
    [Module.Finite K L] : Nonempty (L →ₐ[K] ℂ) := by
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  exact ⟨IsAlgClosed.lift⟩

lemma not_hasSolution_iff_one_mem_ideal (K : Subfield ℂ) (p : ℕ × List (List (List K) × K)) :
    ¬ HasSolution K p ↔
      (1 : MvPolynomial (Fin p.1) K) ∈
        Ideal.span (Set.range fun k : Fin p.2.length => eqPoly p.1 (p.2.getD k ([], 0))) := by
  set I := Ideal.span (Set.range fun k : Fin p.2.length => eqPoly p.1 (p.2.getD k ([], 0)))
  constructor
  · intro hno
    by_contra h1
    have hI : I ≠ ⊤ := fun htop => h1 (htop.symm ▸ Submodule.mem_top)
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    letI : M.IsMaximal := hM
    letI : Field (MvPolynomial (Fin p.1) K ⧸ M) := Ideal.Quotient.field M
    haveI : Module.Finite K (MvPolynomial (Fin p.1) K ⧸ M) :=
      finite_of_finite_type_of_isJacobsonRing K _
    obtain ⟨φ⟩ := exists_algHom_of_finite_field (K := K) (MvPolynomial (Fin p.1) K ⧸ M)
    let ψ : MvPolynomial (Fin p.1) K →ₐ[K] ℂ := φ.comp (Ideal.Quotient.mkₐ K M)
    apply hno
    refine ⟨fun i => ψ (MvPolynomial.X i), fun e he => ?_⟩
    obtain ⟨k, hklt, hk⟩ := List.mem_iff_getElem.mp he
    have hget : p.2.getD k ([], 0) = e := by
      simp [List.getD, List.getElem?_eq_getElem hklt, hk]
    have hfM : eqPoly p.1 e ∈ M := by
      rw [← hget]
      exact hIM (Ideal.subset_span ⟨⟨k, hklt⟩, rfl⟩)
    have hψ : ψ (eqPoly p.1 e) = 0 := by
      change φ (Ideal.Quotient.mk M (eqPoly p.1 e)) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hfM, map_zero]
    have haeval : ψ = MvPolynomial.aeval (fun i => ψ (MvPolynomial.X i)) := by
      ext i; simp
    rw [haeval, aeval_eqPoly, sub_eq_zero] at hψ
    exact hψ
  · intro h1 ⟨x, hx⟩
    let ev : MvPolynomial (Fin p.1) K →ₐ[K] ℂ := MvPolynomial.aeval x
    have hIker : I ≤ RingHom.ker ev.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, ev, aeval_eqPoly, sub_eq_zero]
      have hmem : p.2.getD k ([], 0) ∈ p.2 := by
        simp [List.getD, List.getElem?_eq_getElem k.isLt]
      exact hx _ hmem
    have h0 := hIker h1
    simp [ev] at h0

end Nullstellensatz

section Half1_RE_HasSolution

abbrev AlgWitness (K : Type*) := ℕ × List (List (List K)) × List K × List (List K)

noncomputable def mVal {K : Subfield ℂ} (mul : List (List (List K))) (i j k : ℕ) : K :=
  ((mul.getD i []).getD j []).getD k 0

noncomputable def uVal {K : Subfield ℂ} (one : List K) (k : ℕ) : K :=
  one.getD k 0

noncomputable def xVal {K : Subfield ℂ} (xs : List (List K)) (i k : ℕ) : K :=
  (xs.getD i []).getD k 0

noncomputable def algMulVal {K : Subfield ℂ} (d : ℕ) (mul : List (List (List K)))
    (xs : List (List K)) (i j k : ℕ) : K :=
  natSum (fun r => natSum (fun s => xVal xs i r * xVal xs j s * mVal mul r s k) d) d

noncomputable def checkAlg {K : Subfield ℂ}
    (p : ℕ × List (List (List K) × K)) (w : AlgWitness K) : Bool :=
  letI := Classical.decEq K
  decide (0 < w.1)
  && natAny (fun k => !decide (uVal w.2.2.1 k = 0)) w.1
  && natAll (fun i => natAll (fun j => natAll (fun k =>
      decide (mVal w.2.1 i j k = mVal w.2.1 j i k)) w.1) w.1) w.1
  && natAll (fun i => natAll (fun j => natAll (fun k => natAll (fun l =>
      decide (natSum (fun r => mVal w.2.1 i j r * mVal w.2.1 r k l) w.1 =
              natSum (fun r => mVal w.2.1 j k r * mVal w.2.1 i r l) w.1)) w.1) w.1) w.1) w.1
  && natAll (fun j => natAll (fun k =>
      decide (natSum (fun i => uVal w.2.2.1 i * mVal w.2.1 i j k) w.1 =
              if j = k then (1 : K) else 0)) w.1) w.1
  && natAll (fun idx =>
      natAll (fun k =>
        decide (natSum (fun i => natSum (fun j =>
          if i ≤ j then coeffOf (p.2.getD idx ([], 0)).1 i j * algMulVal w.1 w.2.1 w.2.2.2 i j k
          else 0) p.1) p.1 =
          (p.2.getD idx ([], 0)).2 * uVal w.2.2.1 k)) w.1) p.2.length

lemma computable_coeffOf {K : Subfield ℂ} [Primcodable K]
    {α : Type*} [Primcodable α]
    {a : α → List (List K)} {i j : α → ℕ}
    (ha : Computable a) (hi : Computable i) (hj : Computable j) :
    Computable (fun x => coeffOf (a x) (i x) (j x)) :=
  computable_getD (computable_getD ha hi (Computable.const [])) hj (Computable.const 0)

lemma computable_mVal {K : Subfield ℂ} [Primcodable K]
    {α : Type*} [Primcodable α]
    {mul : α → List (List (List K))} {i j k : α → ℕ}
    (hmul : Computable mul) (hi : Computable i) (hj : Computable j) (hk : Computable k) :
    Computable (fun x => mVal (mul x) (i x) (j x) (k x)) :=
  computable_getD
    (computable_getD (computable_getD hmul hi (Computable.const [])) hj (Computable.const []))
    hk (Computable.const 0)

lemma computable_uVal {K : Subfield ℂ} [Primcodable K]
    {α : Type*} [Primcodable α]
    {one : α → List K} {k : α → ℕ}
    (hone : Computable one) (hk : Computable k) :
    Computable (fun x => uVal (one x) (k x)) :=
  computable_getD hone hk (Computable.const 0)

lemma computable_xVal {K : Subfield ℂ} [Primcodable K]
    {α : Type*} [Primcodable α]
    {xs : α → List (List K)} {i k : α → ℕ}
    (hxs : Computable xs) (hi : Computable i) (hk : Computable k) :
    Computable (fun x => xVal (xs x) (i x) (k x)) :=
  computable_getD (computable_getD hxs hi (Computable.const [])) hk (Computable.const 0)

lemma computable_algMulVal {K : Subfield ℂ} [Primcodable K]
    (hadd : Computable₂ (fun a b : K => a + b))
    (hmul : Computable₂ (fun a b : K => a * b))
    {α : Type*} [Primcodable α]
    {d : α → ℕ} {mul : α → List (List (List K))} {xs : α → List (List K)}
    {i j k : α → ℕ}
    (hd : Computable d) (hmt : Computable mul) (hxs : Computable xs)
    (hi : Computable i) (hj : Computable j) (hk : Computable k) :
    Computable (fun x => algMulVal (d x) (mul x) (xs x) (i x) (j x) (k x)) := by
  unfold algMulVal
  refine computable_natSum hadd ?_ hd
  have h1 : Computable (fun y : α × ℕ =>
      natSum (fun s => xVal (xs y.1) (i y.1) y.2 * xVal (xs y.1) (j y.1) s *
        mVal (mul y.1) y.2 s (k y.1)) (d y.1)) := by
    refine computable_natSum hadd ?_ (hd.comp Computable.fst)
    have fA : Computable (fun z : (α × ℕ) × ℕ => z.1.1) := Computable.fst.comp Computable.fst
    have h2 : Computable (fun z : (α × ℕ) × ℕ =>
        xVal (xs z.1.1) (i z.1.1) z.1.2 * xVal (xs z.1.1) (j z.1.1) z.2 *
        mVal (mul z.1.1) z.1.2 z.2 (k z.1.1)) :=
      hmul.comp
        (hmul.comp
          (computable_xVal (hxs.comp fA) (hi.comp fA) (Computable.snd.comp Computable.fst))
          (computable_xVal (hxs.comp fA) (hj.comp fA) Computable.snd))
        (computable_mVal (hmt.comp fA) (Computable.snd.comp Computable.fst) Computable.snd
          (hk.comp fA))
    exact h2.to₂
  exact h1.to₂

lemma computable_checkAlg {K : Subfield ℂ} [Primcodable K]
    (hadd : Computable₂ (fun a b : K => a + b))
    (hmul : Computable₂ (fun a b : K => a * b)) :
    Computable₂ (checkAlg (K := K)) := by
  letI := Classical.decEq K
  unfold Computable₂ checkAlg
  let α := (ℕ × List (List (List K) × K)) × AlgWitness K
  have hp1 : Computable (fun a : α => a.1.1) := Computable.fst.comp Computable.fst
  have hp2 : Computable (fun a : α => a.1.2) := Computable.snd.comp Computable.fst
  have hd : Computable (fun a : α => a.2.1) := Computable.fst.comp Computable.snd
  have hmt : Computable (fun a : α => a.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hone : Computable (fun a : α => a.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hxs : Computable (fun a : α => a.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hc1 : Computable (fun a : α => decide (0 < a.2.1)) :=
    computable_lt_bool (Computable.const 0) hd
  have hc2 : Computable (fun a : α => natAny (fun k => !decide (uVal a.2.2.2.1 k = 0)) a.2.1) := by
    refine computable_natAny ?_ hd
    have h1 : Computable (fun x : α × ℕ => !decide (uVal x.1.2.2.2.1 x.2 = 0)) :=
      computable_not (computable_eq_bool (computable_uVal (hone.comp Computable.fst) Computable.snd)
        (Computable.const 0))
    exact h1.to₂
  have hc3 : Computable (fun a : α =>
      natAll (fun i => natAll (fun j => natAll (fun k =>
        decide (mVal a.2.2.1 i j k = mVal a.2.2.1 j i k)) a.2.1) a.2.1) a.2.1) := by
    refine computable_natAll ?_ hd
    have h1 : Computable (fun x : α × ℕ =>
        natAll (fun j => natAll (fun k =>
          decide (mVal x.1.2.2.1 x.2 j k = mVal x.1.2.2.1 j x.2 k)) x.1.2.1) x.1.2.1) := by
      refine computable_natAll ?_ (hd.comp Computable.fst)
      have h2 : Computable (fun y : (α × ℕ) × ℕ =>
          natAll (fun k =>
            decide (mVal y.1.1.2.2.1 y.1.2 y.2 k = mVal y.1.1.2.2.1 y.2 y.1.2 k)) y.1.1.2.1) := by
        refine computable_natAll ?_ (hd.comp (Computable.fst.comp Computable.fst))
        have fA : Computable (fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.1) :=
          Computable.fst.comp (Computable.fst.comp Computable.fst)
        have fI : Computable (fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.2) :=
          Computable.snd.comp (Computable.fst.comp Computable.fst)
        have fJ : Computable (fun z : ((α × ℕ) × ℕ) × ℕ => z.1.2) :=
          Computable.snd.comp Computable.fst
        have h3 : Computable (fun z : ((α × ℕ) × ℕ) × ℕ =>
            decide (mVal z.1.1.1.2.2.1 z.1.1.2 z.1.2 z.2 =
                    mVal z.1.1.1.2.2.1 z.1.2 z.1.1.2 z.2)) :=
          computable_eq_bool
            (computable_mVal (hmt.comp fA) fI fJ Computable.snd)
            (computable_mVal (hmt.comp fA) fJ fI Computable.snd)
        exact h3.to₂
      exact h2.to₂
    exact h1.to₂
  have hc4 : Computable (fun a : α =>
      natAll (fun i => natAll (fun j => natAll (fun k => natAll (fun l =>
        decide (natSum (fun r => mVal a.2.2.1 i j r * mVal a.2.2.1 r k l) a.2.1 =
                natSum (fun r => mVal a.2.2.1 j k r * mVal a.2.2.1 i r l) a.2.1))
        a.2.1) a.2.1) a.2.1) a.2.1) := by
    refine computable_natAll ?_ hd
    have h1 : Computable (fun x : α × ℕ =>
        natAll (fun j => natAll (fun k => natAll (fun l =>
          decide (natSum (fun r => mVal x.1.2.2.1 x.2 j r * mVal x.1.2.2.1 r k l) x.1.2.1 =
                  natSum (fun r => mVal x.1.2.2.1 j k r * mVal x.1.2.2.1 x.2 r l) x.1.2.1))
          x.1.2.1) x.1.2.1) x.1.2.1) := by
      refine computable_natAll ?_ (hd.comp Computable.fst)
      have h2 : Computable (fun y : (α × ℕ) × ℕ =>
          natAll (fun k => natAll (fun l =>
            decide (natSum (fun r => mVal y.1.1.2.2.1 y.1.2 y.2 r * mVal y.1.1.2.2.1 r k l) y.1.1.2.1 =
                    natSum (fun r => mVal y.1.1.2.2.1 y.2 k r * mVal y.1.1.2.2.1 y.1.2 r l) y.1.1.2.1))
            y.1.1.2.1) y.1.1.2.1) := by
        refine computable_natAll ?_ (hd.comp (Computable.fst.comp Computable.fst))
        have h3 : Computable (fun z : ((α × ℕ) × ℕ) × ℕ =>
            natAll (fun l =>
              decide (natSum (fun r => mVal z.1.1.1.2.2.1 z.1.1.2 z.1.2 r * mVal z.1.1.1.2.2.1 r z.2 l) z.1.1.1.2.1 =
                      natSum (fun r => mVal z.1.1.1.2.2.1 z.1.2 z.2 r * mVal z.1.1.1.2.2.1 z.1.1.2 r l) z.1.1.1.2.1))
              z.1.1.1.2.1) := by
          refine computable_natAll ?_ (hd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          have fA : Computable (fun w : (((α × ℕ) × ℕ) × ℕ) × ℕ => w.1.1.1.1) :=
            Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
          have fI : Computable (fun w : (((α × ℕ) × ℕ) × ℕ) × ℕ => w.1.1.1.2) :=
            Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
          have fJ : Computable (fun w : (((α × ℕ) × ℕ) × ℕ) × ℕ => w.1.1.2) :=
            Computable.snd.comp (Computable.fst.comp Computable.fst)
          have fK : Computable (fun w : (((α × ℕ) × ℕ) × ℕ) × ℕ => w.1.2) :=
            Computable.snd.comp Computable.fst
          have fL : Computable (fun w : (((α × ℕ) × ℕ) × ℕ) × ℕ => w.2) :=
            Computable.snd
          have hL : Computable (fun w : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
              natSum (fun r => mVal w.1.1.1.1.2.2.1 w.1.1.1.2 w.1.1.2 r *
                mVal w.1.1.1.1.2.2.1 r w.1.2 w.2) w.1.1.1.1.2.1) := by
            refine computable_natSum hadd ?_ (hd.comp fA)
            have hr : Computable (fun u : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
                mVal u.1.1.1.1.1.2.2.1 u.1.1.1.1.2 u.1.1.1.2 u.2 *
                mVal u.1.1.1.1.1.2.2.1 u.2 u.1.1.2 u.1.2) :=
              hmul.comp
                (computable_mVal (hmt.comp (fA.comp Computable.fst))
                  (fI.comp Computable.fst) (fJ.comp Computable.fst) Computable.snd)
                (computable_mVal (hmt.comp (fA.comp Computable.fst))
                  Computable.snd (fK.comp Computable.fst) (fL.comp Computable.fst))
            exact hr.to₂
          have hR : Computable (fun w : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
              natSum (fun r => mVal w.1.1.1.1.2.2.1 w.1.1.2 w.1.2 r *
                mVal w.1.1.1.1.2.2.1 w.1.1.1.2 r w.2) w.1.1.1.1.2.1) := by
            refine computable_natSum hadd ?_ (hd.comp fA)
            have hr : Computable (fun u : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
                mVal u.1.1.1.1.1.2.2.1 u.1.1.1.2 u.1.1.2 u.2 *
                mVal u.1.1.1.1.1.2.2.1 u.1.1.1.1.2 u.2 u.1.2) :=
              hmul.comp
                (computable_mVal (hmt.comp (fA.comp Computable.fst))
                  (fJ.comp Computable.fst) (fK.comp Computable.fst) Computable.snd)
                (computable_mVal (hmt.comp (fA.comp Computable.fst))
                  (fI.comp Computable.fst) Computable.snd (fL.comp Computable.fst))
            exact hr.to₂
          exact (computable_eq_bool hL hR).to₂
        exact h3.to₂
      exact h2.to₂
    exact h1.to₂
  have hc5 : Computable (fun a : α =>
      natAll (fun j => natAll (fun k =>
        decide (natSum (fun i => uVal a.2.2.2.1 i * mVal a.2.2.1 i j k) a.2.1 =
                if j = k then (1 : K) else 0)) a.2.1) a.2.1) := by
    refine computable_natAll ?_ hd
    have h1 : Computable (fun x : α × ℕ =>
        natAll (fun k =>
          decide (natSum (fun i => uVal x.1.2.2.2.1 i * mVal x.1.2.2.1 i x.2 k) x.1.2.1 =
                  if x.2 = k then (1 : K) else 0)) x.1.2.1) := by
      refine computable_natAll ?_ (hd.comp Computable.fst)
      have fA : Computable (fun y : (α × ℕ) × ℕ => y.1.1) := Computable.fst.comp Computable.fst
      have fJ : Computable (fun y : (α × ℕ) × ℕ => y.1.2) := Computable.snd.comp Computable.fst
      have fK : Computable (fun y : (α × ℕ) × ℕ => y.2) := Computable.snd
      have hL : Computable (fun y : (α × ℕ) × ℕ =>
          natSum (fun i => uVal y.1.1.2.2.2.1 i * mVal y.1.1.2.2.1 i y.1.2 y.2) y.1.1.2.1) := by
        refine computable_natSum hadd ?_ (hd.comp fA)
        have hi : Computable (fun z : ((α × ℕ) × ℕ) × ℕ =>
            uVal z.1.1.1.2.2.2.1 z.2 * mVal z.1.1.1.2.2.1 z.2 z.1.1.2 z.1.2) :=
          hmul.comp
            (computable_uVal (hone.comp (fA.comp Computable.fst)) Computable.snd)
            (computable_mVal (hmt.comp (fA.comp Computable.fst))
              Computable.snd (fJ.comp Computable.fst) (fK.comp Computable.fst))
        exact hi.to₂
      have hR : Computable (fun y : (α × ℕ) × ℕ => if y.1.2 = y.2 then (1 : K) else 0) :=
        computable_ite (computable_eq_bool fJ fK) (Computable.const (1 : K)) (Computable.const 0)
      exact (computable_eq_bool hL hR).to₂
    exact h1.to₂
  have hc6 : Computable (fun a : α =>
      natAll (fun idx =>
        natAll (fun k =>
          decide (natSum (fun i => natSum (fun j =>
            if i ≤ j then coeffOf (a.1.2.getD idx ([], 0)).1 i j *
              algMulVal a.2.1 a.2.2.1 a.2.2.2.2 i j k
            else 0) a.1.1) a.1.1 =
            (a.1.2.getD idx ([], 0)).2 * uVal a.2.2.2.1 k)) a.2.1) a.1.2.length) := by
    refine computable_natAll ?_ (Computable.list_length.comp hp2)
    have h1 : Computable (fun x : α × ℕ =>
        natAll (fun k =>
          decide (natSum (fun i => natSum (fun j =>
            if i ≤ j then coeffOf (x.1.1.2.getD x.2 ([], 0)).1 i j *
              algMulVal x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 i j k
            else 0) x.1.1.1) x.1.1.1 =
            (x.1.1.2.getD x.2 ([], 0)).2 * uVal x.1.2.2.2.1 k)) x.1.2.1) := by
      refine computable_natAll ?_ (hd.comp Computable.fst)
      have fA : Computable (fun y : (α × ℕ) × ℕ => y.1.1) := Computable.fst.comp Computable.fst
      have fIdx : Computable (fun y : (α × ℕ) × ℕ => y.1.2) := Computable.snd.comp Computable.fst
      have fK : Computable (fun y : (α × ℕ) × ℕ => y.2) := Computable.snd
      have fE : Computable (fun y : (α × ℕ) × ℕ => y.1.1.1.2.getD y.1.2 ([], 0)) :=
        computable_getD (hp2.comp fA) fIdx (Computable.const ([], (0 : K)))
      have hL : Computable (fun y : (α × ℕ) × ℕ =>
          natSum (fun i => natSum (fun j =>
            if i ≤ j then coeffOf (y.1.1.1.2.getD y.1.2 ([], 0)).1 i j *
              algMulVal y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.2 i j y.2
            else 0) y.1.1.1.1) y.1.1.1.1) := by
        refine computable_natSum hadd ?_ (hp1.comp fA)
        have hi : Computable (fun z : ((α × ℕ) × ℕ) × ℕ =>
            natSum (fun j =>
              if z.2 ≤ j then coeffOf (z.1.1.1.1.2.getD z.1.1.2 ([], 0)).1 z.2 j *
                algMulVal z.1.1.1.2.1 z.1.1.1.2.2.1 z.1.1.1.2.2.2.2 z.2 j z.1.2
              else 0) z.1.1.1.1.1) := by
          refine computable_natSum hadd ?_ (hp1.comp (fA.comp Computable.fst))
          have fY : Computable (fun u : (((α × ℕ) × ℕ) × ℕ) × ℕ => u.1.1) :=
            Computable.fst.comp Computable.fst
          have hj : Computable (fun u : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
              if u.1.2 ≤ u.2 then coeffOf (u.1.1.1.1.1.2.getD u.1.1.1.2 ([], 0)).1 u.1.2 u.2 *
                algMulVal u.1.1.1.1.2.1 u.1.1.1.1.2.2.1 u.1.1.1.1.2.2.2.2 u.1.2 u.2 u.1.1.2
              else 0) :=
            computable_ite
              (computable_le_bool (Computable.snd.comp Computable.fst) Computable.snd)
              (hmul.comp
                (computable_coeffOf (Computable.fst.comp (fE.comp fY))
                  (Computable.snd.comp Computable.fst) Computable.snd)
                (computable_algMulVal hadd hmul
                  (hd.comp (fA.comp fY)) (hmt.comp (fA.comp fY)) (hxs.comp (fA.comp fY))
                  (Computable.snd.comp Computable.fst) Computable.snd (fK.comp fY)))
              (Computable.const 0)
          exact hj.to₂
        exact hi.to₂
      have hR : Computable (fun y : (α × ℕ) × ℕ =>
          (y.1.1.1.2.getD y.1.2 ([], 0)).2 * uVal y.1.1.2.2.2.1 y.2) :=
        hmul.comp (Computable.snd.comp fE) (computable_uVal (hone.comp fA) fK)
      exact (computable_eq_bool hL hR).to₂
    exact h1.to₂
  exact computable_and (computable_and (computable_and (computable_and (computable_and hc1 hc2) hc3) hc4) hc5) hc6

lemma checkAlg_of_alg_solution {K : Subfield ℂ} {L : Type*} [Field L] [Algebra K L]
    [Module.Finite K L] (p : ℕ × List (List (List K) × K)) (x : Fin p.1 → L)
    (hx : ∀ e ∈ p.2,
      (∑ i : Fin p.1, ∑ j : Fin p.1,
        if i ≤ j then (coeffOf e.1 i j) • (x i * x j) else 0) = e.2 • (1 : L)) :
    ∃ w : AlgWitness K, checkAlg p w = true := by
  letI := Classical.decEq K
  let d := Module.finrank K L
  have hd : 0 < d := Module.finrank_pos
  let b : Module.Basis (Fin d) K L := Module.finBasis K L
  let mul : List (List (List K)) :=
    List.ofFn fun i : Fin d =>
      List.ofFn fun j : Fin d =>
        List.ofFn fun k : Fin d => b.repr (b i * b j) k
  let one : List K := List.ofFn fun k : Fin d => b.repr 1 k
  let xs : List (List K) :=
    List.ofFn fun i : Fin p.1 =>
      List.ofFn fun k : Fin d => b.repr (x i) k
  have hmVal : ∀ (i j k : Fin d), mVal mul i j k = b.repr (b i * b j) k := by
    intro i j k
    simp [mVal, mul, List.getD, List.getElem?_eq_getElem]
  have huVal : ∀ (k : Fin d), uVal one k = b.repr 1 k := by
    intro k
    simp [uVal, one, List.getD, List.getElem?_eq_getElem]
  have hxVal : ∀ (i : Fin p.1) (k : Fin d), xVal xs i k = b.repr (x i) k := by
    intro i k
    simp [xVal, xs, List.getD, List.getElem?_eq_getElem]
  refine ⟨(d, mul, one, xs), ?_⟩
  simp only [checkAlg, Bool.and_eq_true, decide_eq_true_eq, natAll_eq_true, natAny_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨hd, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_contra hall
    push_neg at hall
    have hzero : b.repr (1 : L) = 0 := by
      apply Finsupp.ext
      intro k
      rw [← huVal k]
      exact hall k.1 k.2
    have h10 : (1 : L) = 0 := b.repr.injective (by simpa using hzero)
    exact one_ne_zero h10
  · intro i hi j hj k hk
    rw [hmVal ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩, hmVal ⟨j, hj⟩ ⟨i, hi⟩ ⟨k, hk⟩, mul_comm]
  · intro i hi j hj k hk l hl
    rw [natSum_eq_fin_sum, natSum_eq_fin_sum]
    have hlhs : ∑ r : Fin d, mVal mul i j r * mVal mul r k l =
        b.repr ((b ⟨i, hi⟩ * b ⟨j, hj⟩) * b ⟨k, hk⟩) ⟨l, hl⟩ := by
      conv_rhs => rw [← b.sum_repr (b ⟨i, hi⟩ * b ⟨j, hj⟩)]
      rw [Finset.sum_mul, map_sum]
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, smul_mul_assoc, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hmVal ⟨i, hi⟩ ⟨j, hj⟩ r, hmVal r ⟨k, hk⟩ ⟨l, hl⟩]
    have hrhs : ∑ r : Fin d, mVal mul j k r * mVal mul i r l =
        b.repr (b ⟨i, hi⟩ * (b ⟨j, hj⟩ * b ⟨k, hk⟩)) ⟨l, hl⟩ := by
      conv_rhs => rw [← b.sum_repr (b ⟨j, hj⟩ * b ⟨k, hk⟩)]
      rw [Finset.mul_sum, map_sum]
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, mul_smul_comm, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hmVal ⟨j, hj⟩ ⟨k, hk⟩ r, hmVal ⟨i, hi⟩ r ⟨l, hl⟩]
    rw [hlhs, hrhs, mul_assoc]
  · intro j hj k hk
    rw [natSum_eq_fin_sum]
    have hlhs : ∑ i : Fin d, uVal one i * mVal mul i j k =
        b.repr (1 * b ⟨j, hj⟩) ⟨k, hk⟩ := by
      conv_rhs => rw [← b.sum_repr (1 : L)]
      rw [Finset.sum_mul, map_sum]
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, smul_mul_assoc, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [huVal i, hmVal i ⟨j, hj⟩ ⟨k, hk⟩]
    rw [hlhs, one_mul, b.repr_self, Finsupp.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (⟨j, hj⟩ : Fin d) ≠ ⟨k, hk⟩ := fun h => hjk (congr_arg Fin.val h)
      simp [hjk, hne]
  · intro idx hidx k hk
    rw [natSum_eq_fin_sum]
    have halg : ∀ (i j : Fin p.1),
        algMulVal d mul xs i j k = b.repr (x i * x j) ⟨k, hk⟩ := by
      intro i j
      simp only [algMulVal, natSum_eq_fin_sum]
      have hprod : x i * x j = ∑ r : Fin d, ∑ s : Fin d,
          (b.repr (x i) r * b.repr (x j) s) • (b r * b s) := by
        conv_lhs => rw [← b.sum_repr (x i), ← b.sum_repr (x j)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hprod, map_sum]
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum]
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hxVal i r, hxVal j s, hmVal r s ⟨k, hk⟩]
    set e := p.2.getD idx ([], 0)
    have hmem : e ∈ p.2 := by
      simp [e, List.getD, List.getElem?_eq_getElem hidx]
    have heq := hx e hmem
    have hrepr := congr_arg (fun z : L => b.repr z ⟨k, hk⟩) heq
    simp only [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hrepr
    rw [huVal ⟨k, hk⟩, ← hrepr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [natSum_eq_fin_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : (i : ℕ) ≤ j
    · have hij' : i ≤ j := hij
      simp only [hij, hij', ↓reduceIte, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [halg i j]
    · have hij' : ¬ i ≤ j := hij
      simp [hij, hij']

lemma hasSolution_iff_exists_checkAlg (K : Subfield ℂ) (p : ℕ × List (List (List K) × K)) :
    HasSolution K p ↔ ∃ w : AlgWitness K, checkAlg p w = true := by
  letI := Classical.decEq K
  constructor
  · intro hsol
    have h1 : (1 : MvPolynomial (Fin p.1) K) ∉
        Ideal.span (Set.range fun k : Fin p.2.length => eqPoly p.1 (p.2.getD k ([], 0))) := by
      rw [← not_hasSolution_iff_one_mem_ideal]; exact not_not.mpr hsol
    set I := Ideal.span (Set.range fun k : Fin p.2.length => eqPoly p.1 (p.2.getD k ([], 0)))
    have hI : I ≠ ⊤ := fun htop => h1 (htop.symm ▸ Submodule.mem_top)
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    letI : M.IsMaximal := hM
    letI : Field (MvPolynomial (Fin p.1) K ⧸ M) := Ideal.Quotient.field M
    haveI : Module.Finite K (MvPolynomial (Fin p.1) K ⧸ M) :=
      finite_of_finite_type_of_isJacobsonRing K _
    refine checkAlg_of_alg_solution (L := MvPolynomial (Fin p.1) K ⧸ M) p
      (fun i => Ideal.Quotient.mk M (MvPolynomial.X i)) (fun e he => ?_)
    obtain ⟨idx, hidxlt, hidx⟩ := List.mem_iff_getElem.mp he
    have hget : p.2.getD idx ([], 0) = e := by
      simp [List.getD, List.getElem?_eq_getElem hidxlt, hidx]
    have hmk : Ideal.Quotient.mk M (eqPoly p.1 e) = 0 := by
      rw [← hget]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hIM (Ideal.subset_span ⟨⟨idx, hidxlt⟩, rfl⟩))
    rw [eqPoly, map_sub, sub_eq_zero] at hmk
    have hsmul : ∀ (c : K) (z : MvPolynomial (Fin p.1) K ⧸ M),
        c • z = Ideal.Quotient.mk M (MvPolynomial.C c) * z := fun c z => by
      rw [Algebra.smul_def]; rfl
    rw [hsmul, mul_one, ← hmk]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hsmul, map_mul]
  · rintro ⟨⟨d, mul, one, xs⟩, hchk⟩
    simp only [checkAlg, Bool.and_eq_true, decide_eq_true_eq, natAll_eq_true, natAny_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hd, hu⟩, hcomm⟩, hassoc⟩, hone⟩, heqs⟩
    let m : Fin d → Fin d → Fin d → K := fun i j k => mVal mul i j k
    let u : Fin d → K := fun k => uVal one k
    have hcomm' : ∀ i j k, m i j k = m j i k := fun i j k => hcomm i i.2 j j.2 k k.2
    have hassoc' : ∀ i j k l, ∑ r, m i j r * m r k l = ∑ r, m j k r * m i r l := by
      intro i j k l
      have h := hassoc i i.2 j j.2 k k.2 l l.2
      rwa [natSum_eq_fin_sum, natSum_eq_fin_sum] at h
    have hone' : ∀ j k, ∑ i, u i * m i j k = if j = k then 1 else 0 := by
      intro j k
      have h := hone j j.2 k k.2
      rw [natSum_eq_fin_sum] at h
      by_cases hjk : j = k
      · subst hjk; simpa using h
      · have hne : (j : ℕ) ≠ k := fun hc => hjk (Fin.ext hc)
        simpa [hjk, hne] using h
    have hu' : ∃ k : Fin d, u k ≠ 0 := by
      obtain ⟨k, hk, hne⟩ := hu
      exact ⟨⟨k, hk⟩, hne⟩
    let D : AlgData K d := ⟨m, u, hcomm', hassoc', hone'⟩
    obtain ⟨ψ⟩ := exists_algHom_of_algVec D hu'
    let xv : Fin p.1 → AlgVec D := fun i => ⟨fun k => xVal xs i k⟩
    refine ⟨fun i => ψ (xv i), fun e he => ?_⟩
    obtain ⟨idx, hidxlt, hidx⟩ := List.mem_iff_getElem.mp he
    have hget : p.2.getD idx ([], 0) = e := by
      simp [List.getD, List.getElem?_eq_getElem hidxlt, hidx]
    have hvec : (∑ i : Fin p.1, ∑ j : Fin p.1,
        if i ≤ j then (coeffOf e.1 i j) • (xv i * xv j) else 0) = algebraMap K (AlgVec D) e.2 := by
      refine AlgVec.ext fun k => ?_
      have hk := heqs idx hidxlt k k.2
      rw [hget] at hk
      rw [natSum_eq_fin_sum] at hk
      have hval_sum : ∀ (S : Finset (Fin p.1)) (f : Fin p.1 → AlgVec D),
          (∑ x ∈ S, f x).val k = ∑ x ∈ S, (f x).val k := by
        intro S f
        induction S using Finset.cons_induction with
        | empty => exact algVec_zero_val k
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, algVec_add_val]
          exact congr_arg ((f a).val k + ·) ih
      rw [hval_sum, algVec_algebraMap_val]
      trans ∑ i : Fin p.1, ∑ j : Fin p.1,
        (if i ≤ j then coeffOf e.1 i j * algMulVal d mul xs i j k else 0)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hval_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i ≤ j
        · simp only [hij, ↓reduceIte]
          rw [algVec_smul_val, algVec_mul_val]
          simp only [algMulVal, natSum_eq_fin_sum, xv, D, m]
        · simp only [hij, ↓reduceIte]
          exact algVec_zero_val k
      · refine Eq.trans ?_ hk
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [natSum_eq_fin_sum]
        rfl
    have hψ := congr_arg ψ hvec
    simp only [map_sum, AlgHom.commutes] at hψ
    refine Eq.trans ?_ hψ
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte, map_smul, map_mul, Algebra.smul_def, AlgHom.commutes]
      rfl
    · simp [hij]

lemma rePred_hasSolution (K : Subfield ℂ) [Primcodable K]
    (hadd : Computable₂ (fun a b : K => a + b))
    (hmul : Computable₂ (fun a b : K => a * b)) :
    REPred (HasSolution K) :=
  rePred_of_exists_computable (checkAlg (K := K))
    (computable_checkAlg hadd hmul)
    (hasSolution_iff_exists_checkAlg K)

end Half1_RE_HasSolution

section Half2_RE_NotHasSolution

abbrev NullWitness (K : Type*) := List (List (List ℕ × K))

def monomEq (n : ℕ) (m₁ m₂ : List ℕ) : Bool :=
  natAll (fun r => decide (m₁.getD r 0 = m₂.getD r 0)) n

def monomAddEq (n : ℕ) (m : List ℕ) (i j : ℕ) (μ : List ℕ) : Bool :=
  natAll (fun r =>
    decide (m.getD r 0 + (if r = i then 1 else 0) + (if r = j then 1 else 0) = μ.getD r 0)) n

def bump2 : ℕ → List ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | n + 1, m, i, j =>
      bump2 n m i j ++ [m.getD n 0 + (if n = i then 1 else 0) + (if n = j then 1 else 0)]

lemma bump2_length (n : ℕ) (m : List ℕ) (i j : ℕ) :
    (bump2 n m i j).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bump2, ih]

lemma bump2_getD (n : ℕ) (m : List ℕ) (i j r : ℕ) (hr : r < n) :
    (bump2 n m i j).getD r 0 =
      m.getD r 0 + (if r = i then 1 else 0) + (if r = j then 1 else 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bump2]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · have hlen : (bump2 n m i j).length = n := bump2_length n m i j
      rw [List.getD, List.getElem?_append_left (by omega), ← List.getD]
      exact ih hlt
    · have hlen : (bump2 r m i j).length = r := bump2_length r m i j
      rw [List.getD, List.getElem?_append_right (by omega)]
      simp [hlen]

noncomputable def toMonom (n : ℕ) (m : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun r : Fin n => m.getD r 0

lemma toMonom_apply (n : ℕ) (m : List ℕ) (r : Fin n) :
    toMonom n m r = m.getD r 0 := rfl

lemma toMonom_nil (n : ℕ) : toMonom n [] = 0 := by
  ext r; simp [toMonom_apply]

lemma monomEq_iff (n : ℕ) (m₁ m₂ : List ℕ) :
    monomEq n m₁ m₂ = true ↔ toMonom n m₁ = toMonom n m₂ := by
  simp only [monomEq, natAll_eq_true, decide_eq_true_eq, Finsupp.ext_iff, toMonom_apply]
  exact ⟨fun h r => h r r.2, fun h r hr => h ⟨r, hr⟩⟩

lemma monomAddEq_iff (n : ℕ) (m : List ℕ) (i j : Fin n) (μ : List ℕ) :
    monomAddEq n m i j μ = true ↔
      toMonom n m + Finsupp.single i 1 + Finsupp.single j 1 = toMonom n μ := by
  simp only [monomAddEq, natAll_eq_true, decide_eq_true_eq, Finsupp.ext_iff,
    Finsupp.add_apply, toMonom_apply, Finsupp.single_apply]
  constructor
  · intro h r
    have hr := h r r.2
    have hi : (i = r) ↔ ((r : ℕ) = i) := by
      constructor
      · rintro rfl; rfl
      · intro hc; exact Fin.ext hc.symm
    have hj : (j = r) ↔ ((r : ℕ) = j) := by
      constructor
      · rintro rfl; rfl
      · intro hc; exact Fin.ext hc.symm
    simpa [hi, hj] using hr
  · intro h r hr
    have h' := h ⟨r, hr⟩
    have hi : (i = ⟨r, hr⟩) ↔ (r = i) := by
      constructor
      · rintro rfl; rfl
      · intro hc; exact Fin.ext hc.symm
    have hj : (j = ⟨r, hr⟩) ↔ (r = j) := by
      constructor
      · rintro rfl; rfl
      · intro hc; exact Fin.ext hc.symm
    simpa [hi, hj] using h'

lemma toMonom_bump2 (n : ℕ) (m : List ℕ) (i j : Fin n) :
    toMonom n (bump2 n m i j) = toMonom n m + Finsupp.single i 1 + Finsupp.single j 1 := by
  symm
  rw [← monomAddEq_iff]
  simp only [monomAddEq, natAll_eq_true, decide_eq_true_eq]
  intro r hr
  exact (bump2_getD n m i j r hr).symm

noncomputable def toMvPoly {K : Subfield ℂ} (n : ℕ) (g : List (List ℕ × K)) :
    MvPolynomial (Fin n) K :=
  ∑ t : Fin g.length, MvPolynomial.monomial (toMonom n (g.getD t ([], 0)).1) (g.getD t ([], 0)).2

lemma exists_toMvPoly {K : Subfield ℂ} (n : ℕ) (q : MvPolynomial (Fin n) K) :
    ∃ g : List (List ℕ × K), toMvPoly n g = q := by
  let l := q.support.toList
  let g : List (List ℕ × K) := l.map fun s => (List.ofFn fun i : Fin n => s i, q.coeff s)
  refine ⟨g, ?_⟩
  have hlen : g.length = l.length := List.length_map _
  unfold toMvPoly
  have h1 : ∑ t : Fin g.length,
      MvPolynomial.monomial (toMonom n (g.getD t ([], 0)).1) (g.getD t ([], 0)).2 =
      ∑ t : Fin l.length, MvPolynomial.monomial l[t] (q.coeff l[t]) := by
    refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun t => ?_
    have hgt : g.getD t ([], 0) = (List.ofFn fun i : Fin n => l[t.1] i, q.coeff l[t.1]) := by
      simp [g, List.getD, List.getElem?_eq_getElem t.2]
    rw [hgt]
    have hm : toMonom n (List.ofFn fun i : Fin n => l[t.1] i) = l[t.1] := by
      ext i
      simp [toMonom_apply, List.getD, List.getElem?_ofFn]
    rw [hm]
    rfl
  rw [h1]
  have hsum : ∑ t : Fin l.length, MvPolynomial.monomial l[t] (q.coeff l[t]) =
      (l.map fun s => MvPolynomial.monomial s (q.coeff s)).sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [hsum]
  change ((l : Multiset (Fin n →₀ ℕ)).map fun s => MvPolynomial.monomial s (q.coeff s)).sum = q
  rw [Finset.coe_toList, ← Finset.sum_eq_multiset_sum, ← MvPolynomial.as_sum]

noncomputable def coeffTerm {K : Subfield ℂ} (n : ℕ)
    (e : List (List K) × K) (term : List ℕ × K) (μ : List ℕ) : K :=
  natSum (fun i => natSum (fun j =>
    if i ≤ j then
      if monomAddEq n term.1 i j μ = true then term.2 * coeffOf e.1 i j else 0
    else 0) n) n
  + if monomEq n term.1 μ = true then term.2 * (-e.2) else 0

noncomputable def coeffSum {K : Subfield ℂ} (n : ℕ)
    (eqs : List (List (List K) × K)) (gs : NullWitness K) (μ : List ℕ) : K :=
  natSum (fun k =>
    natSum (fun t =>
      coeffTerm n (eqs.getD k ([], 0)) ((gs.getD k []).getD t ([], 0)) μ)
      (gs.getD k []).length) eqs.length

lemma coeff_monomial_mul_C_X_X {K : Subfield ℂ} {n : ℕ}
    (s ν : Fin n →₀ ℕ) (c a : K) (i j : Fin n) :
    (MvPolynomial.monomial s c * (MvPolynomial.C a * (MvPolynomial.X i * MvPolynomial.X j))).coeff ν =
      if s + Finsupp.single i 1 + Finsupp.single j 1 = ν then c * a else 0 := by
  have h1 : MvPolynomial.C a * (MvPolynomial.X i * MvPolynomial.X j) =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) a := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul, zero_add, mul_one]
  rw [h1, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, ← add_assoc]

lemma coeffSum_eq_coeff {K : Subfield ℂ} (n : ℕ)
    (eqs : List (List (List K) × K)) (gs : NullWitness K) (μ : List ℕ) :
    coeffSum n eqs gs μ =
      (∑ k : Fin eqs.length,
        toMvPoly n (gs.getD k []) * eqPoly n (eqs.getD k ([], 0))).coeff (toMonom n μ) := by
  rw [MvPolynomial.coeff_sum]
  unfold coeffSum
  rw [natSum_eq_fin_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toMvPoly, Finset.sum_mul, MvPolynomial.coeff_sum, natSum_eq_fin_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  set e := eqs.getD k ([], 0)
  set term := (gs.getD k []).getD t ([], 0)
  unfold coeffTerm
  rw [eqPoly, mul_sub, MvPolynomial.coeff_sub, sub_eq_add_neg, Finset.mul_sum,
    MvPolynomial.coeff_sum, natSum_eq_fin_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, MvPolynomial.coeff_sum, natSum_eq_fin_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : (i : ℕ) ≤ j
    · have hij' : i ≤ j := hij
      simp only [hij, hij', ↓reduceIte, coeff_monomial_mul_C_X_X, monomAddEq_iff]
    · have hij' : ¬ i ≤ j := hij
      simp [hij, hij']
  · rw [← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul, add_zero,
      MvPolynomial.coeff_monomial]
    simp only [monomEq_iff]
    split_ifs <;> ring

noncomputable def checkNullTerm {K : Subfield ℂ}
    (p : ℕ × List (List (List K) × K)) (gs : NullWitness K) (m : List ℕ) : Bool :=
  letI := Classical.decEq K
  (monomEq p.1 m [] || decide (coeffSum p.1 p.2 gs m = 0))
  && natAll (fun i => natAll (fun j =>
      !decide (i ≤ j) || decide (coeffSum p.1 p.2 gs (bump2 p.1 m i j) = 0)) p.1) p.1

noncomputable def checkNull {K : Subfield ℂ}
    (p : ℕ × List (List (List K) × K)) (gs : NullWitness K) : Bool :=
  letI := Classical.decEq K
  decide (coeffSum p.1 p.2 gs [] = 1)
  && natAll (fun k =>
      natAll (fun t =>
        checkNullTerm p gs ((gs.getD k []).getD t ([], 0)).1)
        (gs.getD k []).length) p.2.length

lemma computable_monomEq {α : Type*} [Primcodable α]
    {n : α → ℕ} {m₁ m₂ : α → List ℕ}
    (hn : Computable n) (hm₁ : Computable m₁) (hm₂ : Computable m₂) :
    Computable (fun a => monomEq (n a) (m₁ a) (m₂ a)) :=
  computable_natAll
    (computable_eq_bool
      (computable_getD (hm₁.comp Computable.fst) Computable.snd (Computable.const 0))
      (computable_getD (hm₂.comp Computable.fst) Computable.snd (Computable.const 0))).to₂
    hn

lemma computable_monomAddEq {α : Type*} [Primcodable α]
    {n : α → ℕ} {m : α → List ℕ} {i j : α → ℕ} {μ : α → List ℕ}
    (hn : Computable n) (hm : Computable m) (hi : Computable i) (hj : Computable j)
    (hμ : Computable μ) :
    Computable (fun a => monomAddEq (n a) (m a) (i a) (j a) (μ a)) :=
  computable_natAll
    (computable_eq_bool
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (computable_getD (hm.comp Computable.fst) Computable.snd (Computable.const 0))
          (computable_ite (computable_eq_bool Computable.snd (hi.comp Computable.fst))
            (Computable.const 1) (Computable.const 0)))
        (computable_ite (computable_eq_bool Computable.snd (hj.comp Computable.fst))
          (Computable.const 1) (Computable.const 0)))
      (computable_getD (hμ.comp Computable.fst) Computable.snd (Computable.const 0))).to₂
    hn

lemma computable_bump2 {α : Type*} [Primcodable α]
    {n : α → ℕ} {m : α → List ℕ} {i j : α → ℕ}
    (hn : Computable n) (hm : Computable m) (hi : Computable i) (hj : Computable j) :
    Computable (fun a => bump2 (n a) (m a) (i a) (j a)) := by
  have h := Computable.nat_rec hn (Computable.const ([] : List ℕ))
    (Computable.list_concat.comp
      (Computable.snd.comp Computable.snd)
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (computable_getD (hm.comp Computable.fst)
            (Computable.fst.comp Computable.snd) (Computable.const 0))
          (computable_ite
            (computable_eq_bool (Computable.fst.comp Computable.snd) (hi.comp Computable.fst))
            (Computable.const 1) (Computable.const 0)))
        (computable_ite
          (computable_eq_bool (Computable.fst.comp Computable.snd) (hj.comp Computable.fst))
          (Computable.const 1) (Computable.const 0)))).to₂
  refine h.of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ r ih =>
    dsimp only at ih ⊢
    rw [bump2, ← ih]

lemma computable_coeffTerm {K : Subfield ℂ} [Primcodable K]
    (hadd : Computable₂ (fun a b : K => a + b))
    (hmul : Computable₂ (fun a b : K => a * b))
    (hneg : Computable (fun a : K => -a))
    {α : Type*} [Primcodable α]
    {n : α → ℕ} {e : α → List (List K) × K} {term : α → List ℕ × K} {μ : α → List ℕ}
    (hn : Computable n) (he : Computable e) (hterm : Computable term) (hμ : Computable μ) :
    Computable (fun a => coeffTerm (n a) (e a) (term a) (μ a)) := by
  unfold coeffTerm
  refine hadd.comp ?_ ?_
  · refine computable_natSum hadd ?_ hn
    have h1 : Computable (fun x : α × ℕ =>
        natSum (fun j =>
          if x.2 ≤ j then
            if monomAddEq (n x.1) (term x.1).1 x.2 j (μ x.1) = true then
              (term x.1).2 * coeffOf (e x.1).1 x.2 j
            else 0
          else 0) (n x.1)) := by
      refine computable_natSum hadd ?_ (hn.comp Computable.fst)
      have fA : Computable (fun y : (α × ℕ) × ℕ => y.1.1) := Computable.fst.comp Computable.fst
      have h2 : Computable (fun y : (α × ℕ) × ℕ =>
          if y.1.2 ≤ y.2 then
            if monomAddEq (n y.1.1) (term y.1.1).1 y.1.2 y.2 (μ y.1.1) = true then
              (term y.1.1).2 * coeffOf (e y.1.1).1 y.1.2 y.2
            else 0
          else 0) :=
        computable_ite
          (computable_le_bool (Computable.snd.comp Computable.fst) Computable.snd)
          (computable_ite
            (computable_eq_bool
              (computable_monomAddEq (hn.comp fA) (Computable.fst.comp (hterm.comp fA))
                (Computable.snd.comp Computable.fst) Computable.snd (hμ.comp fA))
              (Computable.const true))
            (hmul.comp (Computable.snd.comp (hterm.comp fA))
              (computable_coeffOf (Computable.fst.comp (he.comp fA))
                (Computable.snd.comp Computable.fst) Computable.snd))
            (Computable.const 0))
          (Computable.const 0)
      exact h2.to₂
    exact h1.to₂
  · exact computable_ite
      (computable_eq_bool (computable_monomEq hn (Computable.fst.comp hterm) hμ)
        (Computable.const true))
      (hmul.comp (Computable.snd.comp hterm) (hneg.comp (Computable.snd.comp he)))
      (Computable.const 0)

lemma computable_coeffSum {K : Subfield ℂ} [Primcodable K]
    (hadd : Computable₂ (fun a b : K => a + b))
    (hmul : Computable₂ (fun a b : K => a * b))
    (hneg : Computable (fun a : K => -a))
    {α : Type*} [Primcodable α]
    {n : α → ℕ} {eqs : α → List (List (List K) × K)} {gs : α → NullWitness K} {μ : α → List ℕ}
    (hn : Computable n) (heqs : Computable eqs) (hgs : Computable gs) (hμ : Computable μ) :
    Computable (fun a => coeffSum (n a) (eqs a) (gs a) (μ a)) := by
  unfold coeffSum
  refine computable_natSum hadd ?_ (Computable.list_length.comp heqs)
  have fG : Computable (fun x : α × ℕ => (gs x.1).getD x.2 []) :=
    computable_getD (hgs.comp Computable.fst) Computable.snd (Computable.const [])
  have h1 : Computable (fun x : α × ℕ =>
      natSum (fun t =>
        coeffTerm (n x.1) ((eqs x.1).getD x.2 ([], 0))
          (((gs x.1).getD x.2 []).getD t ([], 0)) (μ x.1))
        ((gs x.1).getD x.2 []).length) := by
    refine computable_natSum hadd ?_ (Computable.list_length.comp fG)
    have fA : Computable (fun y : (α × ℕ) × ℕ => y.1.1) := Computable.fst.comp Computable.fst
    have h2 : Computable (fun y : (α × ℕ) × ℕ =>
        coeffTerm (n y.1.1) ((eqs y.1.1).getD y.1.2 ([], 0))
          (((gs y.1.1).getD y.1.2 []).getD y.2 ([], 0)) (μ y.1.1)) :=
      computable_coeffTerm hadd hmul hneg
        (hn.comp fA)
        (computable_getD (heqs.comp fA) (Computable.snd.comp Computable.fst)
          (Computable.const ([], (0 : K))))
        (computable_getD (fG.comp Computable.fst) Computable.snd (Computable.const ([], (0 : K))))
        (hμ.comp fA)
    exact h2.to₂
  exact h1.to₂

lemma computable_checkNullTerm {K : Subfield ℂ} [Primcodable K]
    (hadd : Computable₂ (fun a b : K => a + b))
    (hmul : Computable₂ (fun a b : K => a * b))
    (hneg : Computable (fun a : K => -a))
    {α : Type*} [Primcodable α]
    {p : α → ℕ × List (List (List K) × K)} {gs : α → NullWitness K} {m : α → List ℕ}
    (hp : Computable p) (hgs : Computable gs) (hm : Computable m) :
    Computable (fun a => checkNullTerm (p a) (gs a) (m a)) := by
  letI := Classical.decEq K
  unfold checkNullTerm
  have hp1 : Computable (fun a : α => (p a).1) := Computable.fst.comp hp
  have hp2 : Computable (fun a : α => (p a).2) := Computable.snd.comp hp
  refine computable_and ?_ ?_
  · exact computable_or
      (computable_monomEq hp1 hm (Computable.const []))
      (computable_eq_bool (computable_coeffSum hadd hmul hneg hp1 hp2 hgs hm) (Computable.const 0))
  · refine computable_natAll ?_ hp1
    have h1 : Computable (fun x : α × ℕ =>
        natAll (fun j =>
          !decide (x.2 ≤ j) ||
          decide (coeffSum (p x.1).1 (p x.1).2 (gs x.1)
            (bump2 (p x.1).1 (m x.1) x.2 j) = 0)) (p x.1).1) := by
      refine computable_natAll ?_ (hp1.comp Computable.fst)
      have fA : Computable (fun y : (α × ℕ) × ℕ => y.1.1) := Computable.fst.comp Computable.fst
      have h2 : Computable (fun y : (α × ℕ) × ℕ =>
          !decide (y.1.2 ≤ y.2) ||
          decide (coeffSum (p y.1.1).1 (p y.1.1).2 (gs y.1.1)
            (bump2 (p y.1.1).1 (m y.1.1) y.1.2 y.2) = 0)) :=
        computable_or
          (computable_not (computable_le_bool (Computable.snd.comp Computable.fst) Computable.snd))
          (computable_eq_bool
            (computable_coeffSum hadd hmul hneg (hp1.comp fA) (hp2.comp fA) (hgs.comp fA)
              (computable_bump2 (hp1.comp fA) (hm.comp fA)
                (Computable.snd.comp Computable.fst) Computable.snd))
            (Computable.const 0))
      exact h2.to₂
    exact h1.to₂

lemma computable_checkNull {K : Subfield ℂ} [Primcodable K]
    (hadd : Computable₂ (fun a b : K => a + b))
    (hmul : Computable₂ (fun a b : K => a * b))
    (hneg : Computable (fun a : K => -a)) :
    Computable₂ (checkNull (K := K)) := by
  letI := Classical.decEq K
  unfold Computable₂ checkNull
  have hp1 : Computable (fun a : (ℕ × List (List (List K) × K)) × NullWitness K => a.1.1) :=
    Computable.fst.comp Computable.fst
  have hp2 : Computable (fun a : (ℕ × List (List (List K) × K)) × NullWitness K => a.1.2) :=
    Computable.snd.comp Computable.fst
  have hgs : Computable (fun a : (ℕ × List (List (List K) × K)) × NullWitness K => a.2) :=
    Computable.snd
  refine computable_and
    (computable_eq_bool (computable_coeffSum hadd hmul hneg hp1 hp2 hgs (Computable.const []))
      (Computable.const 1)) ?_
  refine computable_natAll ?_ (Computable.list_length.comp hp2)
  have fG : Computable (fun x : ((ℕ × List (List (List K) × K)) × NullWitness K) × ℕ =>
      x.1.2.getD x.2 []) :=
    computable_getD (hgs.comp Computable.fst) Computable.snd (Computable.const [])
  have h1 : Computable (fun x : ((ℕ × List (List (List K) × K)) × NullWitness K) × ℕ =>
      natAll (fun t =>
        checkNullTerm x.1.1 x.1.2 ((x.1.2.getD x.2 []).getD t ([], 0)).1)
        (x.1.2.getD x.2 []).length) := by
    refine computable_natAll ?_ (Computable.list_length.comp fG)
    have fA : Computable (fun y : (((ℕ × List (List (List K) × K)) × NullWitness K) × ℕ) × ℕ =>
        y.1.1) := Computable.fst.comp Computable.fst
    have h2 : Computable (fun y : (((ℕ × List (List (List K) × K)) × NullWitness K) × ℕ) × ℕ =>
        checkNullTerm y.1.1.1 y.1.1.2 ((y.1.1.2.getD y.1.2 []).getD y.2 ([], 0)).1) :=
      computable_checkNullTerm hadd hmul hneg
        (Computable.fst.comp fA)
        (Computable.snd.comp fA)
        (Computable.fst.comp
          (computable_getD (fG.comp Computable.fst) Computable.snd
            (Computable.const ([], (0 : K)))))
    exact h2.to₂
  exact h1.to₂

lemma checkNull_iff_sum_eq_one (K : Subfield ℂ)
    (p : ℕ × List (List (List K) × K)) (gs : NullWitness K) :
    checkNull p gs = true ↔
      (∑ k : Fin p.2.length,
        toMvPoly p.1 (gs.getD k []) * eqPoly p.1 (p.2.getD k ([], 0))) = 1 := by
  letI := Classical.decEq K
  simp only [checkNull, checkNullTerm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, natAll_eq_true]
  constructor
  · rintro ⟨h0, hall⟩
    apply MvPolynomial.ext
    intro ν
    by_cases hν : ν = 0
    · subst hν
      rw [MvPolynomial.coeff_one, if_pos rfl, ← toMonom_nil p.1, ← coeffSum_eq_coeff, h0]
    · rw [MvPolynomial.coeff_one, if_neg (Ne.symm hν)]
      by_contra hne
      have hsum : (∑ k : Fin p.2.length,
            toMvPoly p.1 (gs.getD k []) * eqPoly p.1 (p.2.getD k ([], 0))).coeff ν =
          ∑ k : Fin p.2.length, ∑ t : Fin (gs.getD k []).length,
            ((∑ i : Fin p.1, ∑ j : Fin p.1,
                if i ≤ j then
                  if toMonom p.1 ((gs.getD k []).getD t ([], 0)).1 +
                      Finsupp.single i 1 + Finsupp.single j 1 = ν
                  then ((gs.getD k []).getD t ([], 0)).2 * coeffOf (p.2.getD k ([], 0)).1 i j
                  else 0
                else 0)
            + if toMonom p.1 ((gs.getD k []).getD t ([], 0)).1 = ν
              then ((gs.getD k []).getD t ([], 0)).2 * -(p.2.getD k ([], 0)).2 else 0) := by
        simp only [MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [toMvPoly, Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [eqPoly, mul_sub, MvPolynomial.coeff_sub, sub_eq_add_neg, Finset.mul_sum,
          MvPolynomial.coeff_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≤ j
          · simp only [hij, ↓reduceIte]
            exact coeff_monomial_mul_C_X_X _ _ _ _ _ _
          · simp [hij]
        · rw [← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul, add_zero,
            MvPolynomial.coeff_monomial]
          split_ifs <;> ring
      have hne' : (∑ k : Fin p.2.length, ∑ t : Fin (gs.getD k []).length,
            ((∑ i : Fin p.1, ∑ j : Fin p.1,
                if i ≤ j then
                  if toMonom p.1 ((gs.getD k []).getD t ([], 0)).1 +
                      Finsupp.single i 1 + Finsupp.single j 1 = ν
                  then ((gs.getD k []).getD t ([], 0)).2 * coeffOf (p.2.getD k ([], 0)).1 i j
                  else 0
                else 0)
            + if toMonom p.1 ((gs.getD k []).getD t ([], 0)).1 = ν
              then ((gs.getD k []).getD t ([], 0)).2 * -(p.2.getD k ([], 0)).2 else 0)) ≠ 0 := by
        rwa [← hsum]
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      set m := ((gs.getD k []).getD t ([], 0)).1
      have hkt := hall k k.2 t t.2
      by_cases hm : toMonom p.1 m = ν
      · rcases hkt.1 with hm0 | hmzero
        · rw [monomEq_iff, toMonom_nil] at hm0
          exact hν (hm.symm.trans hm0)
        · rw [coeffSum_eq_coeff, hm] at hmzero
          exact hne hmzero
      · simp only [hm, ↓reduceIte, add_zero] at ht
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
        obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
        by_cases hij : i ≤ j
        · simp only [hij, ↓reduceIte] at hj
          by_cases hadd : toMonom p.1 m + Finsupp.single i 1 + Finsupp.single j 1 = ν
          · have hb := hkt.2 i i.2 j j.2
            rcases hb with hnotle | hbzero
            · exact hnotle hij
            · rw [coeffSum_eq_coeff, toMonom_bump2, hadd] at hbzero
              exact hne hbzero
          · simp [hadd] at hj
        · simp [hij] at hj
  · intro hP
    refine ⟨?_, ?_⟩
    · rw [coeffSum_eq_coeff, hP, toMonom_nil, MvPolynomial.coeff_one]
      simp
    · intro k hk t ht
      set m := ((gs.getD k []).getD t ([], 0)).1
      refine ⟨?_, ?_⟩
      · by_cases hm : monomEq p.1 m [] = true
        · exact Or.inl hm
        · refine Or.inr ?_
          rw [coeffSum_eq_coeff, hP, MvPolynomial.coeff_one]
          have hne : (0 : Fin p.1 →₀ ℕ) ≠ toMonom p.1 m := by
            intro heq
            apply hm
            rw [monomEq_iff, toMonom_nil]
            exact heq.symm
          simp [hne]
      · intro i hi j hj
        refine Or.inr ?_
        rw [coeffSum_eq_coeff, hP, toMonom_bump2 p.1 m ⟨i, hi⟩ ⟨j, hj⟩, MvPolynomial.coeff_one]
        have hne : (0 : Fin p.1 →₀ ℕ) ≠
            toMonom p.1 m + Finsupp.single ⟨i, hi⟩ 1 + Finsupp.single ⟨j, hj⟩ 1 := by
          intro heq
          have hval := congr_fun (congr_arg DFunLike.coe heq) ⟨i, hi⟩
          simp at hval
          omega
        simp [hne]

lemma not_hasSolution_iff_exists_checkNull (K : Subfield ℂ) (p : ℕ × List (List (List K) × K)) :
    ¬ HasSolution K p ↔ ∃ gs : NullWitness K, checkNull p gs = true := by
  rw [not_hasSolution_iff_one_mem_ideal, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨f, hf⟩
    have hex : ∀ k : Fin p.2.length, ∃ g : List (List ℕ × K), toMvPoly p.1 g = f k :=
      fun k => exists_toMvPoly p.1 (f k)
    choose g hg using hex
    refine ⟨List.ofFn g, ?_⟩
    rw [checkNull_iff_sum_eq_one]
    convert hf using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hget : (List.ofFn g).getD k [] = g k := by
      simp [List.getD, List.getElem?_eq_getElem k.2]
    rw [hget, hg k]
  · rintro ⟨gs, hgs⟩
    rw [checkNull_iff_sum_eq_one] at hgs
    refine ⟨fun k => toMvPoly p.1 (gs.getD k []), hgs⟩

lemma rePred_not_hasSolution (K : Subfield ℂ) [Primcodable K]
    (hadd : Computable₂ (fun a b : K => a + b))
    (hmul : Computable₂ (fun a b : K => a * b))
    (hneg : Computable (fun a : K => -a)) :
    REPred (fun p => ¬ HasSolution K p) :=
  rePred_of_exists_computable (checkNull (K := K))
    (computable_checkNull hadd hmul hneg)
    (not_hasSolution_iff_exists_checkNull K)

end Half2_RE_NotHasSolution

end OMA.P_mo_424684

theorem OMA.solution : type_of% @OMA.S_mo_424684.main := by
  intro K _ hadd hmul hneg _
  letI := Classical.decPred (HasSolution K)
  exact ComputablePred.computable_iff_re_compl_re.mpr
    ⟨OMA.P_mo_424684.rePred_hasSolution K hadd hmul,
     OMA.P_mo_424684.rePred_not_hasSolution K hadd hmul hneg⟩
