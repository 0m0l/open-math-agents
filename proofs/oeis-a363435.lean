import OMAStatements.S_oeis_a363435
import Mathlib

namespace ParityBlocks
open Finset

variable {α : Type*} [DecidableEq α] {s B : Finset α}

def q0 (P : Finpartition s) (hB : B ∈ P.parts) : Finpartition (s \ B) := by
  apply P.ofSubset (parts := P.parts.erase B) (erase_subset _ _)
  ext x
  simp only [Finset.mem_sup, id_eq, mem_erase, mem_sdiff]
  constructor
  · rintro ⟨U, ⟨hne,hU⟩, hx⟩
    exact ⟨P.subset hU hx, fun hb => hne (P.eq_of_mem_parts hU hB hx hb)⟩
  · rintro ⟨hx, hnot⟩
    obtain ⟨U,hU,hu⟩ := P.exists_mem hx
    exact ⟨U, ⟨fun h => hnot (h ▸ hu), hU⟩, hu⟩

def q1 (Q : Finpartition (s \ B)) (hne : B.Nonempty) (hsub : B ⊆ s) :
    Finpartition s :=
  Q.extend hne.ne_empty disjoint_sdiff_self_left (sdiff_sup_cancel hsub)

theorem q2 (Q : Finpartition (s \ B)) (hne : B.Nonempty) : B ∉ Q.parts := by
  intro hmem
  obtain ⟨x,hx⟩ := hne
  exact (mem_sdiff.mp (Q.subset hmem hx)).2 hx

/-- Specifying a block leaves an unrestricted partition of its complement. -/
def q3 (hne : B.Nonempty) (hsub : B ⊆ s) :
    Finpartition (s \ B) ≃ {P : Finpartition s // B ∈ P.parts} where
  toFun Q := ⟨q1 Q hne hsub, by simp [q1]⟩
  invFun P := q0 P.val P.property
  left_inv Q := by
    apply Finpartition.ext
    change (insert B Q.parts).erase B = Q.parts
    exact erase_insert (q2 Q hne)
  right_inv P := by
    apply Subtype.ext
    apply Finpartition.ext
    exact insert_erase P.property

/-- The q45-block count satisfies the distinguished-block recurrence. -/
theorem q4 (Q : Finpartition (s \ B)) (hne : B.Nonempty)
    (hsub : B ⊆ s) (pred : Finset α → Prop) [DecidablePred pred] :
    ((q1 Q hne hsub).parts.filter pred).card =
      (Q.parts.filter pred).card + if pred B then 1 else 0 := by
  change ((insert B Q.parts).filter pred).card = _
  have hn := q2 Q hne
  by_cases h : pred B <;> simp [filter_insert, h, hn]

end ParityBlocks

namespace ParityBlocks
open Finset

variable {α : Type*} [DecidableEq α] {s : Finset α} {u : α}

abbrev q5 (s : Finset α) (u : α) := {B : Finset α // B ⊆ s ∧ u ∈ B}

/-- Split off the unique block that contains a specified label. -/
noncomputable def q6 (hu : u ∈ s) :
    (Σ b : q5 s u, Finpartition (s \ b.val)) ≃ Finpartition s where
  toFun x := q1 x.2 ⟨u,x.1.property.2⟩ x.1.property.1
  invFun P := ⟨⟨P.part u, P.part_subset u, P.mem_part_self.mpr hu⟩,
    q0 P (P.part_mem.mpr hu)⟩
  right_inv P := by
    apply Finpartition.ext
    exact insert_erase (P.part_mem.mpr hu)
  left_inv := by
    rintro ⟨⟨B,hBs,huB⟩,Q⟩
    let P := q1 Q ⟨u,huB⟩ hBs
    have hBP : B ∈ P.parts := by simp [P,q1]
    have he : P.part u = B := P.part_eq_of_mem hBP huB
    apply Sigma.ext
    · exact Subtype.ext he
    · change HEq (q0 P (P.part_mem.mpr hu)) Q
      have recove : q0 P hBP = Q := (q3 ⟨u,huB⟩ hBs).left_inv Q
      have same {A B' : Finset α} (a : A ∈ P.parts) (b : B' ∈ P.parts) (h : A = B') :
          HEq (q0 P a) (q0 P b) := by cases h; rfl
      exact (same _ _ he).trans (heq_of_eq recove)


end ParityBlocks

namespace ParityBlocks
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The exact finite recurrence, with the same q45-block counting convention as A363435. -/
theorem q7 {s : Finset α} {u : α} (hu : u ∈ s)
    (pred : Finset α → Prop) [DecidablePred pred] (k : ℕ) :
    Nat.card {P : Finpartition s // (P.parts.filter pred).card = k} =
    ∑ B : q5 s u, ∑ Q : Finpartition (s \ B.val),
      if (Q.parts.filter pred).card + (if pred B.val then 1 else 0) = k then 1 else 0 := by
  classical
  calc
    _ = ∑ P : Finpartition s, if (P.parts.filter pred).card = k then (1:ℕ) else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
      norm_cast
    _ = ∑ x : (Σ b : q5 s u, Finpartition (s \ b.val)),
        if (((q6 hu) x).parts.filter pred).card = k then 1 else 0 :=
      ((q6 hu).sum_comp (fun P => if (P.parts.filter pred).card = k then (1:ℕ) else 0)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro Q _
      exact congrArg (fun c : ℕ => if c = k then (1:ℕ) else 0)
        (q4 Q ⟨u,B.property.2⟩ B.property.1 pred)

end ParityBlocks

namespace ParityBlocks
open Finset

variable {α : Type*} [DecidableEq α]

/-- With one q19 label fixed, the rest of its block is an arbitrary subset of
the remaining q19 labels together with an arbitrary subset of the q20 ones. -/
def q8 (R B : Finset α) {u : α} (huR : u ∉ R) (huB : u ∉ B) (hd : Disjoint R B) :
    q5 (insert u (R ∪ B)) u ≃ {r : Finset α // r ⊆ R} × {b : Finset α // b ⊆ B} where
  toFun U := (⟨U.val ∩ R, inter_subset_right⟩, ⟨U.val ∩ B, inter_subset_right⟩)
  invFun v := ⟨insert u (v.1.val ∪ v.2.val),
    insert_subset_insert _ (union_subset_union v.1.property v.2.property), mem_insert_self ..⟩
  left_inv U := by
    apply Subtype.ext
    ext t
    have hU := U.property
    simp only [mem_insert, mem_union, mem_inter]
    constructor
    · rintro (rfl | ⟨ht,_⟩ | ⟨ht,_⟩)
      · exact hU.2
      · exact ht
      · exact ht
    · intro ht
      have := hU.1 ht
      simp only [mem_insert,mem_union] at this
      tauto
  right_inv v := by
    have hs := Finset.disjoint_left.mp hd
    apply Prod.ext <;> apply Subtype.ext <;> ext t <;>
      simp only [mem_inter, mem_insert, mem_union]
    · constructor
      · rintro ⟨h,ht⟩
        rcases h with rfl|hr|hb
        · exact (huR ht).elim
        · exact hr
        · exact (hs ht (v.2.property hb)).elim
      · intro h
        exact ⟨Or.inr (Or.inl h),v.1.property h⟩
    · constructor
      · rintro ⟨h,ht⟩
        rcases h with rfl|hr|hb
        · exact (huB ht).elim
        · exact (hs (v.1.property hr) ht).elim
        · exact hb
      · intro h
        exact ⟨Or.inr (Or.inr h),v.2.property h⟩

end ParityBlocks

namespace ParityBlocks
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

variable {K : Type*} [Semiring K]

theorem q9 (R : Finset α) (f : ℕ → K) :
    (∑ S : {T : Finset α // T ⊆ R}, f S.val.card) =
      ∑ i ∈ range (R.card+1), (R.card.choose i : K) * f i := by
  classical
  calc
    _ = ∑ t ∈ R.powerset, f t.card := (sum_subtype R.powerset (fun _ => mem_powerset) _).symm
    _ = _ := by simpa [nsmul_eq_mul] using (sum_powerset_apply_card f (x:=R))

theorem q10 (R B : Finset α) {u : α} (huR : u ∉ R) (huB : u ∉ B)
    (hd : Disjoint R B) (f : ℕ → ℕ → K) :
    (∑ U : q5 (insert u (R ∪ B)) u, f (U.val ∩ R).card (U.val ∩ B).card) =
      ∑ i ∈ range (R.card+1), ∑ j ∈ range (B.card+1),
        ((R.card.choose i : K) * (B.card.choose j : K)) * f i j := by
  classical
  let e := q8 R B huR huB hd
  calc
    _ = ∑ p : {r : Finset α // r ⊆ R} × {b : Finset α // b ⊆ B},
        f p.1.val.card p.2.val.card :=
      e.sum_comp (fun p => f p.1.val.card p.2.val.card)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [q9 B]
      rw [q9 R (fun i => ∑ j ∈ range (B.card+1), (B.card.choose j : K) * f i j)]
      simp_rw [Finset.mul_sum, mul_assoc]

end ParityBlocks

namespace ParityBlocks
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- One indeterminate records the number of selected blocks. -/
noncomputable def q11 (s : Finset α) (pred : Finset α → Prop) [DecidablePred pred] :
    Polynomial ℕ := ∑ P : Finpartition s, Polynomial.X ^ ((P.parts.filter pred).card)

omit [Fintype α] in
theorem q12 (s : Finset α) (pred : Finset α → Prop) [DecidablePred pred] (k : ℕ) :
    (q11 s pred).coeff k = Nat.card {P : Finpartition s // (P.parts.filter pred).card = k} := by
  classical
  simp only [q11, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [eq_comm]

theorem q13 {s : Finset α} {u : α} (hu : u ∈ s)
    (pred : Finset α → Prop) [DecidablePred pred] :
    q11 s pred = ∑ B : q5 s u,
      (if pred B.val then Polynomial.X else 1) * q11 (s \ B.val) pred := by
  classical
  unfold q11
  rw [← (q6 hu).sum_comp (fun P => Polynomial.X ^ ((P.parts.filter pred).card)), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro B _
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  have hc := q4 Q ⟨u,B.property.2⟩ B.property.1 pred
  change Polynomial.X ^ ((q1 Q ⟨u,B.property.2⟩ B.property.1).parts.filter pred).card = _
  rw [hc,pow_add]
  by_cases h : pred B.val <;> simp [h,mul_comm]

end ParityBlocks

namespace ParityBlocks
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

def q14 (c : α → Prop) (U : Finset α) : Prop :=
  (∀ x ∈ U, c x) ∨ (∀ x ∈ U, ¬ c x)

instance (c : α → Prop) [DecidablePred c] : DecidablePred (q14 c) := by
  intro U
  unfold q14
  infer_instance

omit [Fintype α] in
private theorem q15 (c : α → Prop) (R B : Finset α) {u : α}
    (hu : c u) (hr : ∀ x ∈ R, c x) (hb : ∀ x ∈ B, ¬ c x)
    (U : q5 (insert u (R ∪ B)) u) :
    q14 c U.val ↔ (U.val ∩ B).card=0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro (all|none) x hx
    · obtain ⟨hxU,hxB⟩ := mem_inter.mp hx
      exact hb x hxB (all x hxU)
    · exact none u U.property.2 hu
  · intro hempty
    left
    intro x hx
    have h := U.property.1 hx
    simp only [mem_insert,mem_union] at h
    rcases h with rfl|hR|hB
    · exact hu
    · exact hr _ hR
    · exact (hempty _ (mem_inter.mpr ⟨hx,hB⟩)).elim

/-- The recurrence from differentiating the two-colour exponential generating function
holds for the partition count as soon as its smaller values agree. -/
theorem q16 (c : α → Prop) [DecidablePred c] (R B : Finset α) {u : α}
    (hu : c u) (huR : u ∉ R) (huB : u ∉ B) (hd : Disjoint R B)
    (hr : ∀ x ∈ R, c x) (hb : ∀ x ∈ B, ¬ c x) (g : ℕ → ℕ → Polynomial ℕ)
    (smaller : ∀ U : q5 (insert u (R ∪ B)) u,
      q11 ((R \ U.val) ∪ (B \ U.val)) (q14 c) =
        g (R \ U.val).card (B \ U.val).card) :
    q11 (insert u (R ∪ B)) (q14 c) =
      ∑ i ∈ range (R.card+1), ∑ j ∈ range (B.card+1),
        ((R.card.choose i : Polynomial ℕ) * (B.card.choose j : Polynomial ℕ)) *
        ((if j=0 then Polynomial.X else 1) * g (R.card-i) (B.card-j)) := by
  classical
  rw [q13 (mem_insert_self u (R ∪ B))]
  rw [← q10 R B huR huB hd (fun i j =>
      (if j=0 then Polynomial.X else 1) * g (R.card-i) (B.card-j))]
  apply Finset.sum_congr rfl
  intro U _
  have hset : insert u (R ∪ B) \ U.val = (R \ U.val) ∪ (B \ U.val) := by
    ext x
    have this := U.property.2
    simp only [mem_sdiff,mem_union,mem_insert]
    grind
  simp only [q15 c R B hu hr hb U, hset, smaller U, Finset.card_sdiff, Finset.inter_comm U.val]

end ParityBlocks


namespace ParitySeries
open PowerSeries
noncomputable section
abbrev q17 := PowerSeries ℚ
abbrev q18 := PowerSeries q17

def q19 : q18 := exp q17
def q20 : q18 := C (exp ℚ - 1)
def q21 : q18 := q19 - 1 + q20
def q22 : q18 := (q19 - 1) * q20
def q23 : q18 := (exp q17).subst q22

/-- The exponential generating function for exactly k unordered single-colour blocks. -/
def q24 (k : ℕ) : q18 := algebraMap ℚ q18 ((k.factorial : ℚ)⁻¹) * q21^k * q23

theorem q25 : derivative q17 q19 = q19 := derivative_exp _
theorem q26 : derivative q17 q20 = 0 := derivative_C
theorem q27 : derivative q17 q21 = q19 := by
  simp [q21,q25,q26]
theorem q28 : derivative q17 q22 = q19 * q20 := by
  simp [q22,Derivation.leibniz,q25,q26,smul_eq_mul,mul_comm]
theorem q29 : constantCoeff q22 = 0 := by simp [q22, q19]
theorem q30 : derivative q17 q23 = q23 * (q19 * q20) := by
  unfold q23
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' q29),derivative_exp,q28]

theorem q31 : derivative q17 (q24 0) = q19 * q20 * q24 0 := by
  simp [q24,q30,mul_comm]
theorem q32 (k : ℕ) :
    derivative q17 (q24 (k+1)) = q19 * (q24 k + q20 * q24 (k+1)) := by
  have hx : derivative q17 (algebraMap ℚ q18 ((↑(k+1).factorial : ℚ)⁻¹)) = 0 := by
    have eq : algebraMap ℚ q18 = (C : q17 →+* q18).comp (C : ℚ →+* q17) := Subsingleton.elim _ _
    rw [eq]
    exact derivative_C
  have hk : algebraMap ℚ q18 ((↑(k+1).factorial : ℚ)⁻¹) * (k+1) =
      algebraMap ℚ q18 ((k.factorial : ℚ)⁻¹) := by
    have hq : ((↑(k+1).factorial : ℚ)⁻¹) * (k+1) = (k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
    simpa using congrArg (algebraMap ℚ q18) hq
  unfold q24
  simp only [Derivation.leibniz, hx, Derivation.leibniz_pow,
    Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, q27, q30, Nat.cast_add,
    Nat.cast_one]
  linear_combination (norm := ring_nf) q19*q21^k*q23*hk

end
end ParitySeries


namespace ParitySeries
open PowerSeries Finset
noncomputable section
variable {R : Type*} [CommRing R]
/-- Factorial-normalized formal coefficient as a linear form. -/
def q33 (n : ℕ) : PowerSeries R →ₗ[R] R := (n.factorial : R) • coeff n

theorem q34 (n : ℕ) (f : PowerSeries R) :
    q33 n f = n.factorial * coeff n f := rfl

theorem q35 (n : ℕ) (f g : PowerSeries R) :
    q33 n (f*g) = ∑ i ∈ range (n+1), n.choose i * q33 i f * q33 (n-i) g := by
  simp only [q34, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a f * coeff b g), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hf := congrArg (fun m : ℕ => (m : R))
    (Nat.choose_mul_factorial_mul_factorial (show i ≤ n by simpa using hi))
  push_cast at hf
  rw [←hf]
  ring

theorem q36 (n : ℕ) (f : PowerSeries R) :
    q33 n (derivative R f) = q33 (n+1) f := by
  simp [q34, coeff_derivative,Nat.factorial_succ]
  ring

theorem q37 [Algebra ℚ R] (n : ℕ) : q33 n (exp R) = 1 := by
  rw [q34,coeff_exp]
  have h : (n.factorial : ℚ) * (1/(n.factorial:ℚ)) = 1 := by field_simp
  simpa using congrArg (algebraMap ℚ R) h

end
end ParitySeries

namespace ParitySeries
open PowerSeries Finset
noncomputable section

def q38 (f : q18) (r b : ℕ) : ℚ := q33 b (q33 r f)

private theorem q39 (f : q18) (r : ℕ) :
    q33 r (q19*f) = ∑ i ∈ range (r+1), r.choose i • q33 (r-i) f := by
  simp [q35,q19,q37,nsmul_eq_mul]

private theorem q40 {R : Type*} [CommRing R] (f : PowerSeries R) (a : R) (n : ℕ) :
    q33 n (C a*f) = a*q33 n f := by
  simp [q34,coeff_C_mul,mul_left_comm]

private theorem q41 (f : q17) (b : ℕ) :
    q33 b ((exp ℚ-1)*f) = ∑ j ∈ range (b+1),
      if j=0 then 0 else b.choose j * q33 (b-j) f := by
  rw [q35]
  apply sum_congr rfl
  intro j _
  rw [map_sub,q37]
  by_cases h : j=0
  · subst j
    simp [q34]
  · simp [h,q34,coeff_one]

theorem q42 (f g : q18) (r b : ℕ) :
    q38 (q19*(f+q20*g)) r b =
      ∑ i ∈ range (r+1), (r.choose i : ℚ) *
        ∑ j ∈ range (b+1), (b.choose j : ℚ) *
          (if j=0 then q38 f (r-i) (b-j) else q38 g (r-i) (b-j)) := by
  unfold q38
  rw [q39,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_nsmul, nsmul_eq_mul, map_add, q20, q40, map_add,q41]
  congr 1
  simp only [mul_ite]
  rw [sum_ite, sum_ite]
  simp

theorem q43 (k r b : ℕ) :
    q38 (q24 (k+1)) (r+1) b =
      ∑ i ∈ range (r+1), (r.choose i : ℚ) *
        ∑ j ∈ range (b+1), (b.choose j : ℚ) *
          (if j=0 then q38 (q24 k) (r-i) (b-j) else q38 (q24 (k+1)) (r-i) (b-j)) := by
  rw [← q42, ← q32]
  simp [q38,q36]

end
end ParitySeries

namespace ParitySeries
open PowerSeries Finset
noncomputable section

def q44 (v : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => v k

/-- Contribution of an anchor block with j labels of the opposite colour. -/
def q45 (j k : ℕ) (v : ℕ → ℚ) : ℚ := if j=0 then q44 v k else v k

theorem q46 (k r b : ℕ) :
    q38 (q24 k) (r+1) b = ∑ i ∈ range (r+1), ∑ j ∈ range (b+1),
      ((r.choose i : ℚ) * (b.choose j : ℚ)) *
        q45 j k (fun l => q38 (q24 l) (r-i) (b-j)) := by
  cases k with
  | succ k => simp only [q43, q45,q44,mul_sum,mul_assoc]
  | zero =>
    have h : derivative q17 (q24 0) = q19 * (0+q20*q24 0) := by rw [q31]; ring
    have eq := q42 0 (q24 0) r b
    rw [← h] at eq
    simpa only [q38,q36,map_zero,q45,q44,mul_sum,mul_assoc] using eq

private theorem q47 : constantCoeff q23 = 1 := by
  have hz := constantCoeff_subst_eq_zero (S:=q17) q29 (exp q17 - 1) (by simp)
  rw [subst_sub (HasSubst.of_constantCoeff_zero' q29),
    ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' q29),map_one,
    map_sub, map_one,sub_eq_zero] at hz
  simpa only [q23,PowerSeries.constantCoeff.eq_def, ←coe_substAlgHom (HasSubst.of_constantCoeff_zero' q29)] using hz

private theorem q48 (k : ℕ) :
    q33 0 (q24 k) = algebraMap ℚ q17 ((k.factorial : ℚ)⁻¹) * (exp ℚ - 1)^k := by
  have h : (constantCoeff : q18 →+* q17).comp (algebraMap ℚ q18) = algebraMap ℚ q17 := Subsingleton.elim _ _
  have h' := DFunLike.congr_fun h ((k.factorial : ℚ)⁻¹)
  simp only [RingHom.comp_apply] at h'
  simp [q34,coeff_zero_eq_constantCoeff_apply,q24,q21,q19,q20,q47,h']

/-- With no q19 labels, each q20 anchor block is q45. -/
theorem q49 (k b : ℕ) :
    q38 (q24 k) 0 (b+1) = ∑ j ∈ range (b+1), (b.choose j : ℚ) *
      q44 (fun l => q38 (q24 l) 0 (b-j)) k := by
  cases k with
  | zero =>
    simp only [q38,q48,q44]
    simp [q34]
  | succ k =>
    let f (i : ℕ) : q17 := C ((i.factorial : ℚ)⁻¹) * (exp ℚ - 1)^i
    have hq : (↑(k+1).factorial : ℚ)⁻¹ * (k+1) = (k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp
    have hm := congrArg (C : ℚ →+* q17) hq
    simp only [map_mul,map_add,map_natCast,map_one] at hm
    have hd : derivative ℚ (f (k+1)) = exp ℚ * f k := by
      simp only [f,Derivation.leibniz,derivative_C,Derivation.leibniz_pow,
        map_sub,derivative_exp,Derivation.map_one_eq_zero,sub_zero,smul_eq_mul,
        nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      linear_combination (norm := ring_nf) (exp ℚ-1)^k * exp ℚ * hm
    have he : (algebraMap ℚ q17) = C := Subsingleton.elim _ _
    simp only [q38,q48,he,q44]
    change q33 (b+1) (f (k+1)) = ∑ j ∈ range (b+1), _ * q33 (b-j) (f k)
    rw [← q36,hd,q35]
    simp [q37]

theorem q50 (k : ℕ) : q38 (q24 k) 0 0 = (if k=0 then 1 else 0) := by
  simp only [q38,q48]
  have he : (algebraMap ℚ q17) = C := Subsingleton.elim _ _
  cases k <;> simp [q34, he]

end
end ParitySeries

namespace ParityBlocks
open Finset ParitySeries
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem q51 (p : Polynomial ℕ) (j k : ℕ) :
    ((((if j=0 then Polynomial.X else 1) * p).coeff k : ℕ) : ℚ) =
      q45 j k (fun l => (p.coeff l : ℚ)) := by
  by_cases h : j=0
  · cases k <;> simp [h,q45,q44,Polynomial.coeff_X_mul]
  · simp [h,q45]

/-- Scalar form of the anchored partition recurrence. Only smaller coefficients
are required and the candidate array may have rational coefficients. -/
theorem q52 (c : α → Prop) [DecidablePred c] (R B : Finset α) {u : α}
    (hu : c u) (huR : u ∉ R) (huB : u ∉ B) (hd : Disjoint R B)
    (hr : ∀ x ∈ R, c x) (hb : ∀ x ∈ B, ¬c x) (g : ℕ → ℕ → ℕ → ℚ)
    (smaller : ∀ U : q5 (insert u (R ∪ B)) u, ∀ l,
      (((q11 ((R \ U.val) ∪ (B \ U.val)) (q14 c)).coeff l : ℕ) : ℚ) =
        g (R \ U.val).card (B \ U.val).card l) (k : ℕ) :
    (((q11 (insert u (R ∪ B)) (q14 c)).coeff k : ℕ) : ℚ) =
      ∑ i ∈ range (R.card+1), ∑ j ∈ range (B.card+1),
        ((R.card.choose i : ℚ) * (B.card.choose j : ℚ)) *
        q45 j k (g (R.card-i) (B.card-j)) := by
  classical
  rw [q13 (mem_insert_self u (R ∪ B))]
  simp only [Polynomial.finsetSum_coeff,Nat.cast_sum]
  rw [← q10 R B huR huB hd (fun i j => q45 j k (g (R.card-i) (B.card-j)))]
  apply sum_congr rfl
  intro U _
  have hset : insert u (R ∪ B) \ U.val = (R \ U.val) ∪ (B \ U.val) := by
    ext x
    have := U.property.2
    simp only [mem_sdiff,mem_union,mem_insert]
    grind
  simp only [q15 c R B hu hr hb U,hset,q51,smaller U,card_sdiff,inter_comm U.val]

end ParityBlocks

namespace ParityBlocks
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem q53 (s : Finset α) (c : α → Prop) [DecidablePred c] :
    q11 s (q14 fun x => ¬ c x) = q11 s (q14 c) := by
  classical
  unfold q11
  apply sum_congr rfl
  intro P _
  congr 2
  ext x
  simp [q14, or_comm]

end ParityBlocks

namespace ParityBlocks
open Finset ParitySeries
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem q54 (s : Finset α) (c : α → Prop) [DecidablePred c] (k : ℕ) :
    (((q11 s (q14 c)).coeff k : ℕ) : ℚ) =
      q38 (q24 k) (s.filter c).card (s.filter fun x => ¬c x).card := by
  classical
  induction s using Finset.strongInduction generalizing k with
  | H s ih =>
    have step (u : α) (hus : u ∈ s) (d : α → Prop) [DecidablePred d] (hud : d u)
        (g : ℕ → ℕ → ℕ → ℚ)
        (sm : ∀ t ⊂ s, ∀ l, (((q11 t (q14 d)).coeff l : ℕ) : ℚ) =
          g (t.filter d).card (t.filter fun x => ¬ d x).card l)
        (rec : ∀ r b, b ≤ (s.filter fun x => ¬d x).card →
          g (r+1) b k = ∑ i ∈ range (r+1), ∑ j ∈ range (b+1),
            ((r.choose i : ℚ)*(b.choose j : ℚ))*q45 j k (g (r-i) (b-j))) :
        (((q11 s (q14 d)).coeff k : ℕ) : ℚ) =
          g (s.filter d).card (s.filter fun x => ¬d x).card k := by
      let R := (s.erase u).filter d
      let B := (s.erase u).filter fun x => ¬d x
      have heq : R ∪ B = s.erase u := by ext x; simp [R,B]; tauto
      have hs : insert u (R ∪ B) = s := by rw [heq,insert_erase hus]
      have hr : ∀ x ∈ R, d x := fun x h => (mem_filter.mp h).2
      have hb : ∀ x ∈ B, ¬d x := fun x h => (mem_filter.mp h).2
      have hd : Disjoint R B := disjoint_left.mpr fun _ hx hy => hb _ hy (hr _ hx)
      have hur : u ∉ R := by simp [R]
      have hub : u ∉ B := by simp [B]
      have hr' : s.filter d = insert u R := by ext x; simp [R]; grind
      have hb' : (s.filter fun x => ¬d x) = B := by ext x; simp [B]; grind
      rw [hr',hb',card_insert_of_notMem hur,rec _ _ (by rw [hb']),←hs]
      apply q52 d R B hud hur hub hd hr hb g
      intro U l
      let t := (R \ U.val) ∪ (B \ U.val)
      have ht : t ⊆ s.erase u := by rw [← heq]; exact Finset.union_subset_union sdiff_subset sdiff_subset
      have h₁ : t.filter d = R \ U.val := by ext x; simp [t]; grind
      have h₂ : (t.filter fun x => ¬d x) = B \ U.val := by ext x; simp [t]; grind
      simpa only [h₁,h₂] using sm t (lt_of_le_of_lt ht (erase_ssubset hus)) l
    by_cases ex : ∃ u ∈ s, c u
    · obtain ⟨u,hu,hd⟩ := ex
      exact step u hu c hd (fun r b l => q38 (q24 l) r b) ih (fun r b _ => q46 k r b)
    · have empty_red (t : Finset α) (ht : t ⊆ s) : t.filter c = ∅ := by
        ext x
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun ⟨hx,hc⟩ => ex ⟨x,ht hx,hc⟩
      rcases s.eq_empty_or_nonempty with rfl|⟨u,hu⟩
      · have h : q11 (∅ : Finset α) (q14 c) = 1 := by
          simp [q11,Finpartition.parts_eq_empty_iff.mpr (rfl : (∅ : Finset α) = ⊥)]
          exact @Fintype.card_unique (Finpartition (⊥ : Finset α)) _ _
        simp [h,q50,Polynomial.coeff_one]
      · have hu' : ¬ c u := fun hc => ex ⟨u,hu,hc⟩
        have ans := step u hu (fun x => ¬ c x) hu' (fun r _ l => q38 (q24 l) 0 r)
          (by
            intro t ht l
            rw [q53]
            simpa [empty_red t ht.le] using ih t ht l)
          (by
            intro r b hb
            simp [empty_red s (Subset.rfl)] at hb
            subst b
            simpa [q45] using q49 k r)
        simpa [q53,empty_red s (Subset.rfl)] using ans

end ParityBlocks


namespace OMA.S_oeis_a363435
open Finset ParityBlocks

private theorem q55 (n : ℕ) :
    ((univ : Finset (Fin (2*n))).filter fun x => x.val % 2 = 0).card = n := by
  calc
    _ = (univ : Finset (Fin n)).card := by
      apply Finset.card_bij (fun x _ => (⟨x.val / 2, by omega⟩ : Fin n))
      · simp
      · intro a ha b hb h
        simp at ha hb
        apply Fin.ext
        have h' := congrArg Fin.val h
        dsimp at h'
        omega
      · intro b _
        refine ⟨⟨2*b.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp
    _ = n := by simp

private theorem q56 (n : ℕ) :
    ((univ : Finset (Fin (2*n))).filter fun x => ¬x.val % 2 = 0).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2*n))))
    (fun x => x.val % 2 = 0)
  simp only [q55, card_univ, Fintype.card_fin] at h
  omega


open ParityBlocks ParitySeries

theorem q57 (n : ℕ) :
  (a n : ℚ) / n.factorial =
    PowerSeries.coeff n (PowerSeries.coeff n (ParitySeries.q21^n * ParitySeries.q23)) := by
  classical
  have h := q54 (Finset.univ : Finset (Fin (2*n))) (fun x => x.val % 2 = 0) n
  rw [q55,q56] at h
  have hpred : @sameParity n = q14 (fun x : Fin (2*n) => x.val % 2 = 0) := by
    funext U
    apply propext
    have h' (x : Fin (2*n)) : (x.val % 2 = 1) ↔ ¬ x.val % 2 = 0 := by omega
    simp only [sameParity,q14,h']
  have count : (a n : ℚ) = q38 (q24 n) n n := by
    rw [←h,q12]
    unfold a
    congr 1
    congr! 3
    simp only [hpred]
  have ratC : algebraMap ℚ q18 = (PowerSeries.C : q17 →+* q18).comp (PowerSeries.C : ℚ →+* q17) :=
    Subsingleton.elim _ _
  rw [count]
  simp only [q38,q24,ratC,RingHom.comp_apply,mul_assoc,q34,PowerSeries.coeff_C_mul]
  rw [show (n.factorial : q17) = PowerSeries.C (n.factorial : ℚ) by simp]
  rw [←mul_assoc,←map_mul,PowerSeries.coeff_C_mul]
  field_simp
end OMA.S_oeis_a363435

namespace ParitySeries
open PowerSeries Finset
noncomputable section

def q58 (f : q18) (i j : ℕ) := coeff j (coeff i f)
def q59 (f : q18) := ∀ i j, 0 ≤ q58 f i j

theorem q60 (f g : q18) (r b : ℕ) :
    q58 (f*g) r b = ∑ i ∈ range (r+1), ∑ j ∈ range (b+1),
      q58 f i j * q58 g (r-i) (b-j) := by
  simp only [q58,coeff_mul r, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g),map_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x (coeff i f) * coeff y (coeff (r-i) g))]

theorem q61 {f g : q18} (hf : q59 f) (hg : q59 g) :
    q59 (f*g) := by
  intro i j
  rw [q60]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hf _ _) (hg _ _)

theorem q62 : q59 1 := by
  intro i j
  simp [q58,coeff_one]
  split_ifs <;> simp [coeff_one]; positivity

theorem q63 {f : q18} (hf : q59 f) (n : ℕ) : q59 (f^n) := by
  induction n with
  | zero => simpa using q62
  | succ n ih => rw [pow_succ]; exact q61 ih hf

theorem q64 {f g : q18} (hf : q59 f) (hg : q59 g)
    (r b i j : ℕ) :
    q58 f i j * q58 g r b ≤ q58 (f*g) (r+i) (b+j) := by
  rw [q60]
  calc
    _ ≤ ∑ y ∈ range (b+j+1), q58 f i y * q58 g (r+i-i) (b+j-y) := by
      have a := single_le_sum (s:=range (b+j+1))
        (f:=fun y => q58 f i y * q58 g (r+i-i) (b+j-y))
        (fun y _ => mul_nonneg (hf _ _) (hg _ _)) (show j ∈ range (b+j+1) by simp)
      simpa using a
    _ ≤ _ := single_le_sum (s:=range (r+i+1)) (f:=fun x => ∑ y ∈ range (b+j+1), q58 f x y * q58 g (r+i-x) (b+j-y)) (fun x _ => sum_nonneg fun y _ => mul_nonneg (hf _ _) (hg _ _))
      (show i ∈ range (r+i+1) by simp)

theorem q65 (i j : ℕ) :
    q58 q21 i j = (if j=0 ∧ i≠0 then (i.factorial : ℚ)⁻¹ else 0) +
      (if i=0 ∧ j≠0 then (j.factorial : ℚ)⁻¹ else 0) := by
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp_all [q58,q21,q19,q20,coeff_exp,coeff_C,coeff_one]

theorem q66 : q59 q21 := by
  intro i j
  rw [q65]
  split_ifs <;> positivity

theorem q67 : q59 q22 := by
  apply q61
  · intro i j
    by_cases hi : i=0 <;> by_cases hj : j=0 <;>
      simp_all [q58,q19,coeff_exp,coeff_C,coeff_one]
  · intro i j
    by_cases hi : i=0 <;> by_cases hj : j=0 <;>
      simp_all [q58,q20,coeff_exp,coeff_C,coeff_one]

end
end ParitySeries

namespace ParitySeries
open PowerSeries Finset
noncomputable section

theorem q68 (i j : ℕ) :
    q58 q23 i j = ∑ k ∈ range (i+1), (k.factorial : ℚ)⁻¹ * q58 (q22^k) i j := by
  have hz (d : ℕ) (hd : i < d) : coeff i (q22^d) = 0 :=
    coeff_of_lt_order _ ((show (i : ℕ∞) < d by exact_mod_cast hd).trans_le
      (le_order_pow_of_constantCoeff_eq_zero d q29))
  have H : algebraMap ℚ q17 = C := Subsingleton.elim _ _
  unfold q58 q23
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' q29)]
  rw [finsum_eq_sum_of_support_subset (s:=range (i+1))]
  · rw [map_sum]
    apply sum_congr rfl
    intro k _
    simp [coeff_exp,smul_eq_mul,H,coeff_C_mul]
  · intro d hd
    by_contra he
    exact hd (by simp [hz d (by simpa using he)])

theorem q69 : q59 q23 := by
  intro i j
  rw [q68]
  exact sum_nonneg fun k _ => mul_nonneg (by positivity) (q63 q67 k _ _)

theorem q70 : q58 q23 0 0 = 1 := by
  rw [q68]
  simp [q58]

theorem q71 (n : ℕ) :
    q58 (q21^n) n n ≤ q58 (q21^n*q23) n n := by
  have h := q64 q69 (q63 q66 n) n n 0 0
  simpa [q70,mul_comm] using h

end
end ParitySeries

namespace ParitySeries
open PowerSeries Finset
noncomputable section

def q72 (f : q18) (t : ℝ) (i j : ℕ) := (q58 f i j : ℝ) * t^i * t^j

def q73 (f : q18) (t M : ℝ) := ∀ i j,
    ∑ a ∈ range (i+1), ∑ b ∈ range (j+1), q72 f t a b ≤ M

def q74 (f : q18) (t M : ℝ) := ∀ i j, q72 f t i j ≤ M

theorem q75 {f : q18} (hf : q59 f) {t : ℝ} (ht : 0 ≤ t) (i j : ℕ) :
    0 ≤ q72 f t i j := mul_nonneg (mul_nonneg (by exact_mod_cast hf i j) (pow_nonneg ht _))
      (pow_nonneg ht _)

theorem q76 (f g : q18) (t : ℝ) (i j : ℕ) :
    q72 (f*g) t i j = ∑ a ∈ range (i+1), ∑ b ∈ range (j+1),
      q72 f t a b * q72 g t (i-a) (j-b) := by
  simp only [q72,q60,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have hi : t^a*t^(i-a)=t^i := by rw [←pow_add,Nat.add_sub_of_le (by simpa using ha)]
  have hj : t^b*t^(j-b)=t^j := by rw [←pow_add,Nat.add_sub_of_le (by simpa using hb)]
  rw [←hi,←hj]
  ring

theorem q77 {f g : q18} {t M N : ℝ} (ht : 0 ≤ t) (hf : q59 f)
    (hM : q73 f t M) (hN : q74 g t N) (h₀ : 0 ≤ N) :
    q74 (f*g) t (M*N) := by
  intro i j
  rw [q76]
  calc
    _ ≤ ∑ a ∈ range (i+1), ∑ b ∈ range (j+1), q72 f t a b*N := by
      exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hN _ _) (q75 hf ht _ _)
    _ = _ := by simp only [←Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM i j) h₀

theorem q78 (t : ℝ) : q74 1 t 1 := by
  intro i j
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [q72,q58,coeff_one,hi,hj]

theorem q79 {f : q18} {t M : ℝ} (ht : 0 ≤ t) (hf : q59 f)
    (hM : q73 f t M) (h₀ : 0 ≤ M) (n : ℕ) : q74 (f^n) t (M^n) := by
  induction n with
  | zero => simpa using q78 t
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact q77 ht hf hM ih (pow_nonneg h₀ _)

end
end ParitySeries

namespace ParitySeries
open Finset PowerSeries
noncomputable section

def q80 (t : ℝ) (i : ℕ) := if i=0 then 0 else t^i/i.factorial

theorem q81 {t : ℝ} (h : 0 ≤ t) (i : ℕ) : 0 ≤ q80 t i := by
  unfold q80
  split_ifs <;> positivity

theorem q82 {t : ℝ} (h : 0 ≤ t) (n : ℕ) :
    ∑ i ∈ range (n+1), q80 t i ≤ Real.exp t - 1 := by
  have a := Real.sum_le_exp_of_nonneg h (n+1)
  rw [Finset.sum_range_succ' (fun i => t^i/(i.factorial:ℝ))] at a
  rw [Finset.sum_range_succ' (q80 t)]
  simp [q80] at a ⊢
  linarith

theorem q83 (t : ℝ) (i j : ℕ) :
    q72 q21 t i j = (if j=0 then q80 t i else 0) + (if i=0 then q80 t j else 0) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [q72,q65,q80,hi,hj,div_eq_inv_mul]

theorem q84 (t : ℝ) (i j : ℕ) :
    q72 q22 t i j = q80 t i * q80 t j := by
  unfold q72 q58 q22 q20 q19
  rw [coeff_mul_C,map_sub,coeff_exp]
  have H : algebraMap ℚ q17 = C := Subsingleton.elim _ _
  rw [H]
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp [q80,hi,hj,coeff_one,coeff_C_mul,coeff_exp,div_eq_inv_mul]; ring

theorem q85 {t : ℝ} (ht : 0 ≤ t) : q73 q21 t (2*(Real.exp t-1)) := by
  intro i j
  simp only [q83,sum_add_distrib,sum_ite_irrel,Finset.sum_const_zero]
  simp
  linarith [q82 ht i,q82 ht j]

theorem q86 {t : ℝ} (ht : 0 ≤ t) : q73 q22 t ((Real.exp t-1)^2) := by
  intro i j
  simp only [q84, ←Finset.mul_sum, ←Finset.sum_mul, pow_two]
  exact mul_le_mul (q82 ht i) (q82 ht j) (sum_nonneg fun b _ => q81 ht b)
    (by linarith [Real.add_one_le_exp t])

theorem q87 {t : ℝ} (ht : 0 ≤ t) :
    q74 q23 t (Real.exp ((Real.exp t-1)^2)) := by
  intro i j
  simp only [q72,q68,Rat.cast_sum,Finset.sum_mul,Rat.cast_mul,Rat.cast_inv,
    Rat.cast_natCast]
  refine le_trans (sum_le_sum (g:=fun k => ((Real.exp t-1)^2)^k/k.factorial) ?_)
    (Real.sum_le_exp_of_nonneg (sq_nonneg _) _)
  intro k _
  have h := q79 ht q67 (q86 ht) (sq_nonneg _) k i j
  simp only [q72] at h
  rw [div_eq_inv_mul]
  calc
    _ = ((k.factorial : ℝ)⁻¹) * ((q58 (q22^k) i j : ℝ)*t^i*t^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem q88 {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    q74 (q21^n*q23) t ((2*(Real.exp t-1))^n * Real.exp ((Real.exp t-1)^2)) := by
  induction n with
  | zero => simpa using q87 ht
  | succ n ih =>
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    apply q77 ht q66 (q85 ht) ih
    exact mul_nonneg (pow_nonneg (by linarith [Real.add_one_le_exp t]) _) (Real.exp_pos _).le

end
end ParitySeries

namespace OMA.S_oeis_a363435
open ParitySeries
open scoped Topology

theorem q89 (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (q58 (q21^n) n n : ℝ) ≤ (a n : ℝ) / n.factorial ∧
      (a n : ℝ) / n.factorial ≤
        Real.exp ((Real.exp t-1)^2) * (2*(Real.exp t-1)/t^2)^n := by
  have hq : (a n : ℚ)/n.factorial = q58 (q21^n*q23) n n := q57 n
  have hr : (a n : ℝ)/n.factorial = (q58 (q21^n*q23) n n : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) hq
  rw [hr]
  refine ⟨by exact_mod_cast q71 n, ?_⟩
  have b := q88 ht.le n n n
  unfold q72 at b
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity : 0 < (t^2)^n)]
  rw [pow_right_comm,pow_two]
  linarith only [b]

theorem q90 {t : ℝ} (ht : 0 < t) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ((a n : ℝ)/n.factorial)^(1/(n:ℝ)) < 2*(Real.exp t-1)/t^2 + ε := by
  intro ε hε
  let C := 2*(Real.exp t-1)/t^2
  let M := Real.exp ((Real.exp t-1)^2)
  have hC : 0 < C := by dsimp [C]; positivity [Real.one_lt_exp_iff.mpr ht]
  have hM : 0 < M := Real.exp_pos _
  have hroot : Filter.Tendsto (fun n : ℕ => M^(1/(n:ℝ))) Filter.atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow (b:=0) hM.ne').tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have hlim := hroot.mul_const C
  rw [one_mul] at hlim
  filter_upwards [hlim.eventually_lt_const (show C<C+ε by linarith),
    Filter.eventually_gt_atTop (0:ℕ)] with n hn hpos
  refine lt_of_le_of_lt ?_ hn
  calc
    _ ≤ (M*C^n)^(1/(n:ℝ)) := Real.rpow_le_rpow (by positivity) (q89 n ht).2 (by positivity)
    _ = _ := by
      have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [Real.mul_rpow hM.le (pow_nonneg hC.le _),←Real.rpow_natCast_mul hC.le]
      simp [hn₀]

end OMA.S_oeis_a363435

namespace ParityBlocks

/-- Fill a prescribed total using a fixed number of parts from one to three. -/
theorem q91 (slots total : ℕ) (lo : slots ≤ total) (hi : total ≤ 3 * slots) :
    ∃ parts : List ℕ, parts.length = slots ∧ parts.sum = total ∧
      ∀ t ∈ parts, 1 ≤ t ∧ t ≤ 3 := by
  let excess := total - slots
  let threes := excess / 2
  let twos := excess % 2
  let ones := slots - threes - twos
  refine ⟨List.replicate ones 1 ++ List.replicate twos 2 ++ List.replicate threes 3, ?_, ?_, ?_⟩
  · simp [ones, twos, threes, excess]
    omega
  · simp [ones, twos, threes, excess]
    omega
  · intro t ht
    simp only [List.mem_append, List.mem_replicate] at ht
    rcases ht with (h|h)|h <;> obtain ⟨_, rfl⟩ := h <;> decide

/-- Fill both coordinate deficits by appending exactly the available number of blocks. -/
theorem q92 (a b x y : ℕ) (hx₀ : a ≤ x) (hx₁ : x ≤ 3*a)
    (hy₀ : b ≤ y) (hy₁ : y ≤ 3*b) :
    ∃ steps : List (ℕ × ℕ), steps.length = a+b ∧
      (steps.map Prod.fst).sum = x ∧ (steps.map Prod.snd).sum = y ∧
      ∀ v ∈ steps, (v.2 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ 3) ∨
        (v.1 = 0 ∧ 1 ≤ v.2 ∧ v.2 ≤ 3) := by
  obtain ⟨p, hp, sx, hpx⟩ := q91 a x hx₀ hx₁
  obtain ⟨q, hq, sy, hqy⟩ := q91 b y hy₀ hy₁
  refine ⟨p.map (fun i => (i,0)) ++ q.map (fun i => (0,i)), ?_, ?_, ?_, ?_⟩
  · simp [hp,hq]
  · simpa [List.map_append, List.map_map, Function.comp_def] using sx
  · simpa [List.map_append, List.map_map, Function.comp_def] using sy
  · intro v hv
    rcases List.mem_append.mp hv with h|h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨rfl,hpx t ht⟩
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨rfl,hqy t ht⟩

end ParityBlocks

namespace ParityBlocks

def q93 (v : ℕ × ℕ) : Prop :=
  (v.2 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ 3) ∨ (v.1 = 0 ∧ 1 ≤ v.2 ∧ v.2 ≤ 3)

/-- A positive lower bound for each q93 step gives a lower bound for a prescribed extension. -/
theorem q94 {A : ℕ → ℕ → ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hs : ∀ m x y v, q93 v → p*A m x y ≤ A (m+1) (x+v.1) (y+v.2))
    (steps : List (ℕ × ℕ)) (hsteps : ∀ v ∈ steps, q93 v) (m x y : ℕ) :
    p^steps.length * A m x y ≤
      A (m+steps.length) (x+(steps.map Prod.fst).sum) (y+(steps.map Prod.snd).sum) := by
  induction steps generalizing m x y with
  | nil => simp
  | cons a tail ih =>
    have first := hs m x y a (hsteps a (by simp))
    have rest := ih (fun v hv => hsteps v (by simp [hv])) (m+1) (x+a.1) (y+a.2)
    have combined := (mul_le_mul_of_nonneg_left first (pow_nonneg hp tail.length)).trans rest
    simpa only [List.length_cons, List.map_cons, List.sum_cons, pow_succ,
      mul_assoc, Nat.add_assoc, Nat.add_comm 1 tail.length] using combined

/-- A near-central coefficient cannot be exponentially lost when corrected to the diagonal. -/
theorem q95 {A : ℕ → ℕ → ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hs : ∀ m x y v, q93 v → p*A m x y ≤ A (m+1) (x+v.1) (y+v.2))
    (n m h x y : ℕ) (hlen : m+(h+h)=n)
    (hx : x+h ≤ n) (hx' : n ≤ x+3*h) (hy : y+h ≤ n) (hy' : n ≤ y+3*h) :
    p^(h+h) * A m x y ≤ A n n n := by
  obtain ⟨s,hlen',hsx,hsy,good⟩ := q92 h h (n-x) (n-y)
    (by omega) (by omega) (by omega) (by omega)
  have h := q94 hp hs s good m x y
  simpa only [hlen',hsx,hsy,hlen,Nat.add_sub_of_le (by omega : x≤n),
    Nat.add_sub_of_le (by omega : y≤n)] using h

end ParityBlocks

namespace ParitySeries
open Finset
noncomputable section

def q96 (t D : ℝ) (m i j : ℕ) := q72 (q21^m) t i j / D^m

theorem q97 {t : ℝ} (ht : 1 ≤ t) {v : ℕ × ℕ} (hv : ParityBlocks.q93 v) :
    1/6 ≤ q72 q21 t v.1 v.2 := by
  obtain ⟨x,y⟩ := v
  rcases hv with ⟨rfl,hx,hx'⟩|⟨rfl,hy,hy'⟩ <;>
    first | interval_cases x | interval_cases y
  all_goals norm_num [q72,q65,Nat.factorial]
  all_goals nlinarith [sq_nonneg (t-1),mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ t+2 by linarith)]

theorem q98 {t D : ℝ} (ht : 1 ≤ t) (hD : 0 < D) (m i j : ℕ) (v : ℕ × ℕ)
    (hv : ParityBlocks.q93 v) :
    (1/(6*D))*q96 t D m i j ≤ q96 t D (m+1) (i+v.1) (j+v.2) := by
  have ht' : 0 ≤ t := by linarith
  have H := q64 q66 (q63 q66 m) i j v.1 v.2
  have HR : ((q58 q21 v.1 v.2 : ℝ) * (q58 (q21^m) i j : ℝ)) ≤
      (q58 (q21*(q21^m)) (i+v.1) (j+v.2) : ℝ) := by exact_mod_cast H
  have hw : q72 q21 t v.1 v.2 * q72 (q21^m) t i j ≤
      q72 (q21^(m+1)) t (i+v.1) (j+v.2) := by
    unfold q72
    rw [pow_succ' q21, pow_add t i v.1, pow_add t j v.2]
    calc
      _ = ((q58 q21 v.1 v.2 : ℝ)*(q58 (q21^m) i j : ℝ)) *
        (t^i*t^v.1*(t^j*t^v.2)) := by ring
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right HR (show 0 ≤ t^i*t^v.1*(t^j*t^v.2) by positivity)
        linarith only [this]
  have HL := (mul_le_mul_of_nonneg_right (q97 ht hv)
    (q75 (q63 q66 m) ht' i j)).trans hw
  unfold q96
  calc
    _ = (1/6*q72 (q21^m) t i j) / D^(m+1) := by rw [pow_succ]; ring
    _ ≤ _ := div_le_div_of_nonneg_right HL (pow_nonneg hD.le _)

theorem q99 {t D : ℝ} (ht : 1 ≤ t) (hD : 0 < D)
    (n m h i j : ℕ) (hlen : m+(h+h)=n)
    (hi : i+h ≤ n) (hi' : n ≤ i+3*h) (hj : j+h ≤ n) (hj' : n ≤ j+3*h) :
    (1/(6*D))^(h+h) * q96 t D m i j ≤ q96 t D n n n :=
  ParityBlocks.q95 (by positivity) (q98 ht hD) n m h i j hlen hi hi' hj hj'

end
end ParitySeries

namespace ParityMoment
open Finset
abbrev q100 := ℕ → ℕ → ℝ

/-- The iterated sum, retaining the individual q24 sums. -/
def q101 (f : q100) (total : ℝ) : Prop :=
  ∃ g : ℕ → ℝ, (∀ i, HasSum (f i) (g i)) ∧ HasSum g total

def q102 (f g : q100) (i j : ℕ) := ∑ a ∈ range (i+1), ∑ b ∈ range (j+1),
    f a b * g (i-a) (j-b)

theorem q103 {f g : q100} {F G : ℝ} (hf : q101 f F) (hg : q101 g G) :
    q101 (fun i j => f i j + g i j) (F+G) := by
  obtain ⟨u,hu,hU⟩ := hf
  obtain ⟨v,hv,hV⟩ := hg
  exact ⟨fun i => u i+v i,fun i => (hu i).add (hv i),hU.add hV⟩

theorem q104 {f : q100} {F : ℝ} (hf : q101 f F) (t : ℝ) :
    q101 (fun i j => t*f i j) (t*F) := by
  obtain ⟨u,hu,hU⟩ := hf
  exact ⟨fun i => t*u i,fun i => (hu i).mul_left t,hU.mul_left t⟩

private theorem q105 {f g : ℕ → ℝ} {F G : ℝ} (hf : HasSum f F) (hg : HasSum g G) :
    HasSum (fun n => ∑ i ∈ range (n+1), f i*g (n-i)) (F*G) := by
  rw [←hf.tsum_eq,←hg.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm

theorem q106 {f g : q100} {F G : ℝ} (hf : q101 f F) (hg : q101 g G) :
    q101 (q102 f g) (F*G) := by
  obtain ⟨u,hu,hU⟩ := hf
  obtain ⟨v,hv,hV⟩ := hg
  refine ⟨fun i => ∑ a ∈ range (i+1), u a*v (i-a),?_,q105 hU hV⟩
  intro i
  apply hasSum_sum
  intro a _
  exact q105 (hu a) (hv (i-a))

def q107 (q19 : Bool) (i j : ℕ) : ℝ := if q19 then i else j

def q108 (q19 : Bool) (m : ℕ) (f : q100) (i j : ℕ) : ℝ :=
  (q107 q19 i j - m) * f i j

theorem q109 (q19 : Bool) (m n : ℕ) (f g : q100) :
    q108 q19 (m+n) (q102 f g) =
      fun i j => q102 (q108 q19 m f) g i j + q102 f (q108 q19 n g) i j := by
  funext i j
  unfold q108 q102
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have he : q107 q19 i j = q107 q19 a b + q107 q19 (i-a) (j-b) := by
    cases q19 <;> simp [q107,Nat.cast_sub (show a ≤ i by simpa using ha),
      Nat.cast_sub (show b ≤ j by simpa using hb)]
  push_cast
  rw [he]
  ring

def q110 (q19 : Bool) (m : ℕ) (f : q100) := q108 q19 m (q108 q19 m f)

structure Moments (q19 : Bool) (m : ℕ) (f : q100) (V : ℝ) : Prop where
  mass : q101 f 1
  mean : q101 (q108 q19 m f) 0
  variance : q101 (q110 q19 m f) V

theorem q111 {q19 : Bool} {m n : ℕ} {f g : q100} {V W : ℝ}
    (hf : Moments q19 m f V) (hg : Moments q19 n g W) :
    Moments q19 (m+n) (q102 f g) (V+W) := by
  refine ⟨by simpa using q106 hf.mass hg.mass, ?_, ?_⟩
  · rw [q109]
    simpa using q103 (q106 hf.mean hg.mass) (q106 hf.mass hg.mean)
  · have hadd (a b : q100) : q108 q19 (m+n) (fun i j => a i j + b i j) =
        fun i j => q108 q19 (m+n) a i j + q108 q19 (m+n) b i j := by
      funext i j; simp [q108,mul_add]
    rw [q110,q109,hadd,q109,q109]
    simpa [q110] using q103
      (q103 (q106 hf.variance hg.mass) (q106 hf.mean hg.mean))
      (q103 (q106 hf.mean hg.mean) (q106 hf.mass hg.variance))

end ParityMoment

namespace ParityMoment
open Finset

noncomputable def q112 (t : ℝ) (i : ℕ) := if i=0 then 0 else t^i/i.factorial

theorem q113 (t : ℝ) : HasSum (q112 t) (Real.exp t-1) := by
  have h : HasSum (fun i : ℕ => t^i / i.factorial) (Real.exp t) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t
  have one : HasSum (fun i : ℕ => if i=0 then (1:ℝ) else 0) 1 := hasSum_ite_eq 0 1
  apply (h.sub one).congr_fun
  intro i
  by_cases hi : i=0 <;> simp [q112,hi]

theorem q114 (t : ℝ) :
    HasSum (fun i : ℕ => i * q112 t i) (t*Real.exp t) := by
  have h : HasSum (fun i : ℕ => t^i / i.factorial) (Real.exp t) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t
  rw [←hasSum_nat_add_iff' 1]
  simpa only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero] using
    (h.mul_left t).congr_fun (fun i => by
      simp [q112,Nat.factorial_succ,pow_succ]
      field_simp)

theorem q115 (t : ℝ) :
    HasSum (fun i : ℕ => (i:ℝ)*((i:ℝ)-1)*q112 t i) (t^2*Real.exp t) := by
  have h : HasSum (fun i : ℕ => t^i / i.factorial) (Real.exp t) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t
  rw [←hasSum_nat_add_iff' 2]
  have hz : ∑ i ∈ range 2, (i:ℝ)*((i:ℝ)-1)*q112 t i = 0 := by norm_num [sum_range_succ]
  rw [hz,sub_zero]
  apply (h.mul_left (t^2)).congr_fun
  intro i
  simp [q112,Nat.factorial_succ,pow_succ]
  field_simp
  ring

end ParityMoment

namespace ParityMoment
open Finset
noncomputable section

def q116 (f g : ℕ → ℝ) : q100 := fun i j => (if j=0 then f i else 0) + (if i=0 then g j else 0)

theorem q117 {f g : ℕ → ℝ} {F G : ℝ} (hf : HasSum f F) (hg : HasSum g G) :
    q101 (q116 f g) (F+G) := by
  apply q103
  · exact ⟨f,fun i => hasSum_ite_eq 0 (f i),hf⟩
  · refine ⟨fun i => if i=0 then G else 0,?_,hasSum_ite_eq 0 G⟩
    intro i
    by_cases h : i=0 <;> simp [h,hg,hasSum_zero]

theorem q118 (q19 : Bool) (u f : ℕ → ℝ) :
    (fun i j => u (if q19 then i else j) * q116 f f i j) =
      if q19 then q116 (fun i => u i * f i) (fun j => u 0 * f j)
      else q116 (fun i => u 0 * f i) (fun j => u j * f j) := by
  funext i j
  cases q19 <;> by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [q116,hi,hj,mul_add]

theorem q119 (q19 : Bool) (u f : ℕ → ℝ) {U F : ℝ}
    (hU : HasSum (fun i => u i * f i) U) (hF : HasSum f F) :
    q101 (fun i j => u (if q19 then i else j) * q116 f f i j) (U+u 0*F) := by
  rw [q118]
  cases q19
  · simpa [add_comm] using q117 (hF.mul_left (u 0)) hU
  · simpa using q117 hU (hF.mul_left (u 0))

def kernel (t : ℝ) : q100 := fun i j => (2*(Real.exp t-1))⁻¹ * q116 (q112 t) (q112 t) i j

theorem q120 {t : ℝ} (ht : 0 < t) (he : t*Real.exp t=2*(Real.exp t-1)) (q19 : Bool) :
    Moments q19 1 (kernel t) t := by
  let a := Real.exp t-1
  have ha : 0<a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hmass : HasSum (q112 t) a := q113 t
  have hf := q114 t
  have h₂ := q115 t
  have hmean : HasSum (fun i : ℕ => ((i:ℝ)-1)*q112 t i) (t*Real.exp t-a) := by
    apply (hf.sub hmass).congr_fun
    intro i
    ring
  have hvar : HasSum (fun i : ℕ => ((i:ℝ)-1)^2*q112 t i) (t^2*Real.exp t-t*Real.exp t+a) := by
    apply ((h₂.sub hf).add hmass).congr_fun
    intro i
    ring
  refine ⟨?_,?_,?_⟩
  · have h := q104 (q117 hmass hmass) ((2*a)⁻¹)
    rw [show (2*a)⁻¹*(a+a)=1 by field_simp; ring] at h
    exact h
  · have h := q104 (q119 q19 (fun i => (i:ℝ)-1) _ hmean hmass) ((2*a)⁻¹)
    have hc : t*Real.exp t=2*a := he
    convert h using 1
    · funext i j
      cases q19 <;> simp [q108,kernel,q107,a] <;> ring
    · norm_num; rw [hc]; ring_nf; simp
  · have h := q104 (q119 q19 (fun i => ((i:ℝ)-1)^2) _ hvar hmass) ((2*a)⁻¹)
    have hc : t*Real.exp t=2*a := he
    convert h using 1
    · funext i j
      cases q19 <;> simp [q110,q108,kernel,q107,a] <;> ring
    · norm_num
      field_simp
      nlinarith only [hc,congrArg (t*·) hc]

end
end ParityMoment

namespace ParitySeries
open ParityMoment Finset PowerSeries
noncomputable section
private theorem q121 (t : ℝ) (i j : ℕ) :
    q72 q21 t i j / (2*(Real.exp t-1)) = kernel t i j := by
  rw [q83]
  simp [kernel,q116,q80,ParityMoment.q112,div_eq_inv_mul]

theorem q122 (t : ℝ) (m : ℕ) :
    q96 t (2*(Real.exp t-1)) (m+1) = q102 (kernel t) (q96 t (2*(Real.exp t-1)) m) := by
  funext i j
  simp only [q96,pow_succ' q21,q76,Finset.sum_div,q102]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [←q121,pow_succ' (2*(Real.exp t-1))]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem q123 (t D : ℝ) (i j : ℕ) :
    q96 t D 0 i j = if i=0 ∧ j=0 then 1 else 0 := by
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [q96,q72,q58,coeff_one,hi,hj]

theorem q124 {t : ℝ} (ht : 0 < t) (he : t*Real.exp t=2*(Real.exp t-1))
    (q19 : Bool) (m : ℕ) : Moments q19 m (q96 t (2*(Real.exp t-1)) m) (m*t) := by
  induction m with
  | zero =>
    let D := 2*(Real.exp t-1)
    have H : q101 (q96 t D 0) 1 := by
      refine ⟨fun i => if i=0 then 1 else 0,?_,hasSum_ite_eq 0 1⟩
      intro i
      change HasSum (fun j => q96 t D 0 i j) _
      by_cases hi : i=0
      · simpa [hi,q123] using hasSum_ite_eq (0:ℕ) (1:ℝ)
      · simp [hi,q123]
    have hZ : q101 (fun _ _ => 0) 0 := ⟨fun _ => 0,fun _ => hasSum_zero,hasSum_zero⟩
    have hz : q108 q19 0 (q96 t D 0) = fun _ _ => 0 := by
      funext i j
      cases q19 <;> by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [q108,q107,q123,hi,hj]
    refine ⟨H,?_,?_⟩
    · exact hz ▸ hZ
    · change q101 (q108 q19 0 (q108 q19 0 (q96 t D 0))) _
      rw [hz]
      change q101 (fun i j => (q107 q19 i j - (0:ℕ))*0) _
      simpa using hZ
  | succ m ih =>
    rw [q122]
    have h := q111 (q120 ht he q19) ih
    convert h using 1 <;> push_cast <;> ring

end
end ParitySeries

namespace ParityConcentration
open Finset

/-- A finite piece of a distribution carrying mass at least three quarters and
small q108 second moment contains a point of polynomially large mass in
the prescribed central q110. -/
theorem q125 (S : Finset (ℕ × ℕ)) (A : ℕ × ℕ → ℝ)
    (hA : ∀ x, 0 ≤ A x) (m h : ℕ) (hh : 0 < h)
    (hmass : 3/4 ≤ ∑ x ∈ S, A x)
    (hvar : ∑ x ∈ S, (((x.1:ℝ)-m)^2 + ((x.2:ℝ)-m)^2) * A x ≤ (h:ℝ)^2/4) :
    ∃ x, x.1 ≤ m+h ∧ m ≤ x.1+h ∧ x.2 ≤ m+h ∧ m ≤ x.2+h ∧
      1 / (2*((m+h+1:ℕ):ℝ)^2) ≤ A x := by
  classical
  let good := fun x : ℕ × ℕ => x.1 ≤ m+h ∧ m ≤ x.1+h ∧ x.2 ≤ m+h ∧ m ≤ x.2+h
  let T := S.filter good
  let bad := S.filter (fun x => ¬good x)
  let V := fun x : ℕ × ℕ => ((x.1:ℝ)-m)^2 + ((x.2:ℝ)-m)^2
  have cost x (hx : ¬good x) : (h:ℝ)^2 ≤ V x := by
    dsimp [good] at hx
    push Not at hx
    dsimp [V]
    by_cases hc : m+h < x.1
    · have h₁ : (m:ℝ)+h ≤ x.1 := by exact_mod_cast hc.le
      nlinarith [sq_nonneg ((x.2:ℝ)-m), mul_nonneg (by linarith : 0 ≤ (x.1:ℝ)-m-h) (by linarith : 0 ≤ (x.1:ℝ)-m+h)]
    · by_cases hd : x.1+h < m
      · have h₁ : (x.1:ℝ)+h ≤ m := by exact_mod_cast hd.le
        nlinarith [sq_nonneg ((x.2:ℝ)-m), mul_nonneg (by linarith : 0 ≤ (m:ℝ)-x.1-h) (by linarith : 0 ≤ (m:ℝ)-x.1+h)]
      · by_cases he : m+h < x.2
        · have h₁ : (m:ℝ)+h ≤ x.2 := by exact_mod_cast he.le
          nlinarith [sq_nonneg ((x.1:ℝ)-m), mul_nonneg (by linarith : 0 ≤ (x.2:ℝ)-m-h) (by linarith : 0 ≤ (x.2:ℝ)-m+h)]
        · have hf : x.2+h < m := by omega
          have h₁ : (x.2:ℝ)+h ≤ m := by exact_mod_cast hf.le
          nlinarith [sq_nonneg ((x.1:ℝ)-m), mul_nonneg (by linarith : 0 ≤ (m:ℝ)-x.2-h) (by linarith : 0 ≤ (m:ℝ)-x.2+h)]
  have hB : (h:ℝ)^2 * ∑ x ∈ bad, A x ≤ (h:ℝ)^2/4 := calc
    _ = ∑ x ∈ bad, (h:ℝ)^2*A x := Finset.mul_sum ..
    _ ≤ ∑ x ∈ bad, V x*A x := sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (cost x (mem_filter.mp hx).2) (hA x)
    _ ≤ ∑ x ∈ S, V x*A x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hA x)
    _ ≤ _ := hvar
  have hbc : ∑ x ∈ bad, A x ≤ 1/4 := by
    apply (le_of_mul_le_mul_left ?_ (sq_pos_of_pos (by exact_mod_cast hh : 0 < (h:ℝ))))
    linarith only [hB]
  have split : ∑ x ∈ T, A x + ∑ x ∈ bad, A x = ∑ x ∈ S, A x := sum_filter_add_sum_filter_not ..
  have hT : 1/2 ≤ ∑ x ∈ T, A x := by linarith
  have hex : T.Nonempty := by by_contra! e; simp [e] at hT; norm_num at hT
  obtain ⟨x,hx,hmax⟩ := exists_max_image T A hex
  have hc : T.card ≤ (m+h+1)^2 := by
    have hs : T ⊆ (range (m+h+1)) ×ˢ (range (m+h+1)) := by
      intro y hy
      have hy' : good y := (mem_filter.mp hy).2
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp [good] at hy'; omega),mem_range.mpr (by dsimp [good] at hy'; omega)⟩
    simpa [pow_two] using card_le_card hs
  have hsum : ∑ y ∈ T, A y ≤ (T.card:ℝ)*A x := by
    simpa [nsmul_eq_mul] using sum_le_sum (fun y hy => hmax y hy)
  have hbound := hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (T.card:ℝ) ≤ ((m+h+1:ℕ):ℝ)^2) (hA x))
  have hg : good x := (mem_filter.mp hx).2
  refine ⟨x,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hT,hbound]

end ParityConcentration

namespace ParityMoment
open Filter Finset
open scoped Topology

theorem q126 {f : q100} (h : q101 f 1) :
    ∃ i j, 3/4 ≤ ∑ a ∈ range i, ∑ b ∈ range j, f a b := by
  obtain ⟨u,hu,hU⟩ := h
  obtain ⟨i,hi⟩ := (hU.tendsto_sum_nat.eventually_const_lt (show (7:ℝ)/8 < 1 by norm_num)).exists
  have lim : Tendsto (fun j => ∑ a ∈ range i, ∑ b ∈ range j, f a b) atTop
      (𝓝 (∑ a ∈ range i, u a)) := tendsto_finsetSum _ fun a _ => (hu a).tendsto_sum_nat
  obtain ⟨j,hj⟩ := (lim.eventually_const_lt (show (3:ℝ)/4 < ∑ a ∈ range i, u a by linarith)).exists
  exact ⟨i,j,hj.le⟩

theorem q127 {f : q100} {F : ℝ} (h : q101 f F) (hn : ∀ a b, 0 ≤ f a b)
    (i j : ℕ) : ∑ a ∈ range i, ∑ b ∈ range j, f a b ≤ F := by
  obtain ⟨u,hu,hU⟩ := h
  calc
    _ ≤ ∑ a ∈ range i, u a := sum_le_sum fun a _ => (hu a).tsum_eq ▸ (hu a).summable.sum_le_tsum (range j) (fun b _ => hn a b)
    _ ≤ _ := hU.tsum_eq ▸ hU.summable.sum_le_tsum (range i) (fun a _ => (hu a).nonneg (hn a))

theorem q128 {f : q100} {m h : ℕ} {V W : ℝ}
    (hred : Moments true m f V) (hblue : Moments false m f W)
    (hn : ∀ a b, 0 ≤ f a b) (hh : 0 < h) (hv : V+W ≤ (h:ℝ)^2/4) :
    ∃ x : ℕ × ℕ, x.1 ≤ m+h ∧ m ≤ x.1+h ∧ x.2 ≤ m+h ∧ m ≤ x.2+h ∧
      1/(2*((m+h+1:ℕ):ℝ)^2) ≤ f x.1 x.2 := by
  obtain ⟨i,j,hMass⟩ := q126 hred.mass
  apply ParityConcentration.q125 ((range i) ×ˢ (range j)) _ (fun x => hn x.1 x.2) m h hh
  · simpa only [sum_product] using hMass
  · rw [sum_product]
    have H : q101 (fun a b => (((a:ℝ)-m)^2 + ((b:ℝ)-m)^2)*f a b) (V+W) := by
      convert q103 hred.variance hblue.variance using 1
      funext a b
      simp only [q110,q108,q107,Bool.false_eq_true,if_false,if_true]
      ring
    exact (q127 H (fun a b => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hn a b)) i j).trans hv

end ParityMoment

namespace ParityRadius
open Real Filter
open scoped Topology

noncomputable def q129 (n : ℕ) := ⌈4 * Real.sqrt (n:ℝ)⌉₊ + 1

theorem q130 (n : ℕ) : 0 < q129 n := Nat.succ_pos _

theorem q131 (n : ℕ) : 4*(n:ℝ) ≤ (q129 n : ℝ)^2/4 := by
  have h := Nat.le_ceil (4*sqrt (n:ℝ))
  have ht : 4*sqrt (n:ℝ) ≤ (q129 n : ℝ) := by
    unfold q129
    push_cast
    linarith
  nlinarith [sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (q129 n : ℝ)+4*sqrt (n:ℝ) by positivity)]

theorem q132 : Tendsto (fun n => (q129 n : ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hzero := (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  have hu : Tendsto (fun n : ℕ => 4/sqrt (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul (4:ℝ)
  have h := hu.add hzero
  simp only [zero_add] at h
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs' := Real.sqrt_pos.mpr hp
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4*sqrt (n:ℝ) by positivity)
  have hR : (q129 n : ℝ) ≤ 4*sqrt (n:ℝ)+2 := by
    unfold q129
    push_cast
    linarith
  change (q129 n : ℝ)/n ≤ 4/sqrt n+2/n
  calc
    _ ≤ (4*sqrt (n:ℝ)+2)/n := div_le_div_of_nonneg_right hR hp.le
    _ = _ := by field_simp; nlinarith [Real.sq_sqrt hp.le]
end ParityRadius

namespace ParityRadius
open Real Filter
open scoped Topology
theorem q133 : Tendsto (fun n : ℕ => ((n:ℝ)+1)^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 := h0.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 1
    have h3 := h1.mul h2
    simp only [zero_mul] at h3
    apply h3.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change log ((n:ℝ)+1) / (n+1) * (1+1/n) = _
    field_simp
  have he := Real.continuous_exp.continuousAt.tendsto.comp h
  rw [exp_zero] at he
  apply he.congr
  intro n
  simp [Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ)+1), div_eq_mul_inv]


end ParityRadius

namespace ParityRadius
open Real Filter
open scoped Topology

noncomputable def q134 (p : ℝ) (n : ℕ) : ℝ :=
    p^(q129 n+q129 n)/(2*((n:ℝ)+1)^2)

theorem q135 {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (q134 p n)^(1/(n:ℝ))) atTop (𝓝 1) := by
  have h := q132.add q132
  have he : Tendsto (fun n : ℕ => ((q129 n+q129 n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_add,add_div] using h
  have hnum : Tendsto (fun n : ℕ => p^(((q129 n+q129 n:ℕ):ℝ)/(n:ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow (b:=0) hp.ne').tendsto.comp he
  have htwo : Tendsto (fun n : ℕ => (2:ℝ)^(1/(n:ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow (b:=0) (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have hden := htwo.mul (q133.pow 2)
  simp only [one_pow,one_mul] at hden
  have ht := hnum.div hden (one_ne_zero)
  simp only [div_one] at ht
  apply ht.congr
  intro n
  change p^(((q129 n+q129 n:ℕ):ℝ)/(n:ℝ)) /
    ((2:ℝ)^(1/(n:ℝ))*(((n:ℝ)+1)^((n:ℝ)⁻¹))^2) = _
  unfold q134
  rw [Real.div_rpow (pow_nonneg hp.le _) (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _),
    ←Real.rpow_natCast_mul hp.le,
    ←Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ)+1),
    ←Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)+1)]
  simp [div_eq_mul_inv,mul_comm]

end ParityRadius

namespace ParitySeries
open ParityMoment ParityRadius Finset Filter
open scoped Topology

theorem q136 {t : ℝ} (ht : 1 < t) (ht₂ : t < 2)
    (he : t*Real.exp t=2*(Real.exp t-1)) :
    ∀ᶠ n : ℕ in atTop, q134 (1/(6*(2*(Real.exp t-1)))) n ≤
      q96 t (2*(Real.exp t-1)) n n n := by
  let D := 2*(Real.exp t-1)
  have ht₀ : 0 < t := by linarith
  have hD : 0 < D := mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht₀))
  filter_upwards [q132.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    eventually_gt_atTop (0:ℕ)] with n hsmall hn
  let h := q129 n
  let m := n - (h+h)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : h+h ≤ n := by
    apply Nat.le_of_lt
    have h' := (div_lt_iff₀ hn₀).mp hsmall
    exact_mod_cast (show ((h:ℝ)+(h:ℝ)) < n by change (h:ℝ) < _ at h'; linarith)
  have hlen : m+(h+h)=n := Nat.sub_add_cancel hl
  have hm : (m:ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (h+h)
  have hv : (m:ℝ)*t + (m:ℝ)*t ≤ (h:ℝ)^2/4 := by
    have := q131 n
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (le_of_lt (sub_pos.mpr ht₂))]
  have hnon (i j : ℕ) : 0 ≤ q96 t D m i j :=
    div_nonneg (q75 (q63 q66 m) ht₀.le _ _) (pow_nonneg hD.le _)
  obtain ⟨⟨i,j⟩,hi,hi',hj,hj',hxy⟩ := q128
    (q124 ht₀ he true m) (q124 ht₀ he false m) hnon (q130 n) hv
  dsimp only at hi hi' hj hj' hxy
  have hc := q99 ht.le hD n m h i j hlen (by omega) (by omega) (by omega) (by omega)
  have hpoly : 1/(2*((n:ℝ)+1)^2) ≤ 1/(2*((m+h+1:ℕ):ℝ)^2) := by
    gcongr
    exact_mod_cast (show m+h+1 ≤ n+1 by omega)
  calc
    _ = (1/(6*D))^(h+h) * (1/(2*((n:ℝ)+1)^2)) := by simp [q134,h,D,div_eq_mul_inv]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hpoly.trans hxy) (pow_nonneg (by positivity) _)).trans hc

end ParitySeries

namespace ParityBlocks
open Real Set

/-- The real saddle gives the Lambert-W characterization used in the upstream statement. -/
theorem q137 : ∃ r w : ℝ, 1 < r ∧ r < 2 ∧ -1 < w ∧ w < 0 ∧
    w * exp w = -2 * exp (-2) ∧ r * exp r = 2*(exp r - 1) ∧
    2*(exp r - 1)/r^2 = -2/(w*(2+w)) := by
  let f := fun x : ℝ => x*exp x - 2*(exp x-1)
  have h₁ : f 1 < 0 := by dsimp [f]; linarith [exp_one_gt_two]
  have h₂ : 0 < f 2 := by dsimp [f]; ring_nf; norm_num
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    (show ContinuousOn f (Icc 1 2) by fun_prop)
    (show 0 ∈ Icc (f 1) (f 2) from ⟨h₁.le,h₂.le⟩)
  have hr₁ : 1 < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  have hr₂ : r < 2 := lt_of_le_of_ne hr.2 (by rintro rfl; linarith)
  change r*exp r - 2*(exp r-1) = 0 at hz
  have he : (r-2)*exp r = -2 := by linarith only [hz] 
  refine ⟨r,r-2,hr₁,hr₂,by linarith,by linarith,?_,by linarith,?_⟩
  · rw [sub_eq_add_neg,exp_add,← mul_assoc]
    exact congrArg (· * exp (-2)) he
  · have hn : r-2 ≠ 0 := by linarith
    have hr₀ : r ≠ 0 := by linarith
    rw [show 2+(r-2)=r by ring, ←he, mul_div_mul_left _ _ hn]
    rw [show 2*(exp r-1)=r*exp r by linarith]
    field_simp [hr₀]
end ParityBlocks

namespace OMA.S_oeis_a363435
open ParitySeries ParityRadius Filter Real
open scoped Topology

theorem q138 {t : ℝ} (ht : 1 < t) (ht₂ : t < 2)
    (he : t*Real.exp t=2*(Real.exp t-1)) :
    ∀ᶠ n : ℕ in atTop, q134 (1/(6*(2*(Real.exp t-1)))) n *
      (2*(Real.exp t-1)/t^2)^n ≤ (a n : ℝ)/n.factorial := by
  let D := 2*(Real.exp t-1)
  have ht₀ : 0 < t := by linarith
  have hD : 0 < D := mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht₀))
  filter_upwards [q136 ht ht₂ he] with n h
  apply le_trans _ (q89 n ht₀).1
  have hn : (0:ℝ) < t^n := pow_pos ht₀ n
  have h' : q134 (1/(6*D)) n * D^n ≤ (q58 (q21^n) n n : ℝ)*t^n*t^n :=
    (le_div_iff₀ (pow_pos hD n)).mp h
  change q134 _ n * (D/t^2)^n ≤ _
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity : 0 < (t^2)^n),pow_right_comm,pow_two]
  linarith only [h']

theorem q139 : ∃ w : ℝ, -1 < w ∧ w < 0 ∧ w * Real.exp w = -2 * Real.exp (-2) ∧
      Tendsto (fun n : ℕ => ((a n : ℝ)/n.factorial)^(1/(n:ℝ))) atTop (𝓝 (-2/(w*(2+w)))) := by
  obtain ⟨t,w,ht,ht₂,hw,hw',hew,hs,hC⟩ := ParityBlocks.q137
  refine ⟨w,hw,hw',hew,?_⟩
  rw [←hC]
  let D := 2*(Real.exp t-1)
  let C := D/t^2
  let p := 1/(6*D)
  have ht₀ : 0 < t := by linarith
  have hD : 0 < D := mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht₀))
  have hC' : 0 < C := div_pos hD (sq_pos_of_pos ht₀)
  have hp : 0 < p := by dsimp [p]; positivity
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hh := (q135 hp).mul_const C
    rw [one_mul] at hh
    filter_upwards [hh.eventually_const_lt hl,q138 ht ht₂ hs,eventually_gt_atTop (0:ℕ)]
      with n h₁ h₂ hn
    have hL : 0 ≤ q134 p n := by unfold q134; positivity
    have hr := Real.rpow_le_rpow (mul_nonneg hL (pow_nonneg hC'.le n)) h₂
      (by positivity : 0 ≤ 1/(n:ℝ))
    rw [Real.mul_rpow hL (pow_nonneg hC'.le _),one_div,Real.pow_rpow_inv_natCast hC'.le hn.ne'] at hr
    exact h₁.trans_le (by simpa only [one_div] using hr)
  · intro l hl
    have hε : 0 < l-C := sub_pos.mpr hl
    simpa [C,D] using q90 ht₀ (l-C) hε

end OMA.S_oeis_a363435

theorem OMA.solution : type_of% @OMA.S_oeis_a363435.main := OMA.S_oeis_a363435.q139
