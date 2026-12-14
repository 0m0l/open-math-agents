import OMAStatements.S_mo_301197

open scoped TensorProduct

namespace OMA.P_mo_301197

noncomputable section

abbrev gl4 := Matrix (Fin 4) (Fin 4) ℂ

local instance : LieRing gl4 := LieRing.ofAssociativeRing
local instance : LieAlgebra ℂ gl4 := LieAlgebra.ofAssociativeAlgebra

abbrev E (i j : Fin 4) : gl4 := Matrix.single i j (1 : ℂ)

lemma E_mul (a b c d : Fin 4) :
    E a b * E c d = if b = c then E a d else 0 := by
  ext i j
  simp only [E, Matrix.mul_apply, Matrix.single]
  by_cases hbc : b = c
  · subst hbc
    rw [if_pos rfl, Finset.sum_eq_single b]
    · by_cases hi : a = i <;> by_cases hj : d = j <;> simp [hi, hj]
    · intro k _ hkb; simp [hkb.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [if_neg hbc, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hbk : b = k
    · subst hbk; simp [Ne.symm hbc]
    · simp [hbk]

lemma E_bracket (a b c d : Fin 4) :
    ⁅E a b, E c d⁆ = (if b = c then E a d else 0) - (if d = a then E c b else 0) := by
  change E a b * E c d - E c d * E a b = _
  rw [E_mul, E_mul]

lemma matrix_eq_sum_E (A : gl4) :
    A = ∑ a : Fin 4, ∑ b : Fin 4, A a b • E a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.single]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    exact Finset.sum_eq_zero fun b _ => by simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

abbrev VAll := (Fin 4 → ℤ) →₀ ℂ

def shift (a b : Fin 4) (m : Fin 4 → ℤ) : Fin 4 → ℤ :=
  m + Pi.single a 1 - Pi.single b 1

lemma shift_comm (a b c d : Fin 4) (m : Fin 4 → ℤ) :
    shift a b (shift c d m) = shift c d (shift a b m) := by
  ext k; simp only [shift, Pi.add_apply, Pi.sub_apply]; ring

lemma shift_cancel_left (a b d : Fin 4) (m : Fin 4 → ℤ) :
    shift a b (shift b d m) = shift a d m := by
  ext k; simp only [shift, Pi.add_apply, Pi.sub_apply]; ring

lemma shift_cancel_right (a b c : Fin 4) (m : Fin 4 → ℤ) :
    shift a b (shift c a m) = shift c b m := by
  ext k; simp only [shift, Pi.add_apply, Pi.sub_apply]; ring

lemma shift_self (a : Fin 4) (m : Fin 4 → ℤ) : shift a a m = m := by
  ext k; simp [shift]

lemma shift_inj (a b : Fin 4) {m n : Fin 4 → ℤ} (h : shift a b m = shift a b n) : m = n := by
  ext k
  have hk := congrFun h k
  simp only [shift, Pi.add_apply, Pi.sub_apply] at hk
  linarith

def eOp (a b : Fin 4) : VAll →ₗ[ℂ] VAll :=
  Finsupp.lsum ℂ fun m => (m b : ℂ) • Finsupp.lsingle (shift a b m)

lemma eOp_single (a b : Fin 4) (m : Fin 4 → ℤ) (c : ℂ) :
    eOp a b (Finsupp.single m c) = (c * (m b : ℂ)) • Finsupp.single (shift a b m) 1 := by
  simp only [eOp, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
    Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm]

lemma eOp_comm (a b c d : Fin 4) (v : VAll) :
    eOp a b (eOp c d v) - eOp c d (eOp a b v) =
      (if b = c then eOp a d v else 0) - (if d = a then eOp c b v else 0) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    have h1 : (if b = c then eOp a d x + eOp a d y else (0 : VAll)) =
        (if b = c then eOp a d x else 0) + (if b = c then eOp a d y else 0) := by
      split_ifs <;> simp
    have h2 : (if d = a then eOp c b x + eOp c b y else (0 : VAll)) =
        (if d = a then eOp c b x else 0) + (if d = a then eOp c b y else 0) := by
      split_ifs <;> simp
    rw [h1, h2]
    have h := congrArg₂ HAdd.hAdd hx hy
    abel_nf at h ⊢
    exact h
  | single m r =>
    have hsh1 : shift c d m b = m b + (if b = c then 1 else 0) - (if b = d then 1 else 0) := by
      simp [shift, Pi.single_apply]
    have hsh2 : shift a b m d = m d + (if d = a then 1 else 0) - (if d = b then 1 else 0) := by
      simp [shift, Pi.single_apply]
    have hkill : (m d : ℂ) * (if b = d then (1 : ℂ) else 0) =
        (m b : ℂ) * (if d = b then (1 : ℂ) else 0) := by
      by_cases hbd : b = d
      · subst hbd; simp
      · simp [hbd, Ne.symm hbd]
    have hlhs : eOp a b (eOp c d (Finsupp.single m r)) - eOp c d (eOp a b (Finsupp.single m r)) =
        (r * ((m d : ℂ) * (if b = c then (1 : ℂ) else 0) -
          (m b : ℂ) * (if d = a then (1 : ℂ) else 0))) •
          Finsupp.single (shift c d (shift a b m)) 1 := by
      simp only [eOp_single, map_smul, one_mul, smul_smul, shift_comm a b c d m, ← sub_smul]
      congr 1
      rw [hsh1, hsh2]
      push_cast
      linear_combination -r * hkill
    have h1 : (if b = c then eOp a d (Finsupp.single m r) else 0) =
        (r * ((m d : ℂ) * (if b = c then (1 : ℂ) else 0))) •
          Finsupp.single (shift c d (shift a b m)) 1 := by
      by_cases hbc : b = c
      · subst hbc
        rw [if_pos rfl, if_pos rfl, eOp_single, mul_one, ← shift_comm a b b d m,
          shift_cancel_left a b d m]
      · simp [hbc]
    have h2 : (if d = a then eOp c b (Finsupp.single m r) else 0) =
        (r * ((m b : ℂ) * (if d = a then (1 : ℂ) else 0))) •
          Finsupp.single (shift c d (shift a b m)) 1 := by
      by_cases hda : d = a
      · rw [if_pos hda, if_pos hda, eOp_single, mul_one, hda, shift_cancel_left c a b m]
      · simp [hda]
    rw [hlhs, h1, h2, ← sub_smul, mul_sub]

def actAll (A : gl4) : VAll →ₗ[ℂ] VAll :=
  ∑ a : Fin 4, ∑ b : Fin 4, A a b • eOp a b

lemma actAll_E (a b : Fin 4) (v : VAll) : actAll (E a b) v = eOp a b v := by
  simp only [actAll, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [E]
    · intro j _ hjb; simp [E, Matrix.single, Ne.symm hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    exact Finset.sum_eq_zero fun j _ => by simp [E, Matrix.single, Ne.symm hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma actAll_add (A B : gl4) (v : VAll) : actAll (A + B) v = actAll A v + actAll B v := by
  simp only [actAll, Matrix.add_apply, add_smul, Finset.sum_add_distrib, LinearMap.add_apply]

lemma actAll_smul (c : ℂ) (A : gl4) (v : VAll) : actAll (c • A) v = c • actAll A v := by
  simp only [actAll, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    LinearMap.smul_apply]

lemma finset_sum_lie {ι L M : Type*} [LieRing L] [AddCommGroup M] [LieRingModule L M]
    (s : Finset ι) (f : ι → L) (m : M) :
    ⁅∑ i ∈ s, f i, m⁆ = ∑ i ∈ s, ⁅f i, m⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_lie, ih]

lemma finset_lie_sum {ι L M : Type*} [LieRing L] [AddCommGroup M] [LieRingModule L M]
    (s : Finset ι) (x : L) (f : ι → M) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lie_add, ih]

lemma actAll_lie (A B : gl4) (v : VAll) :
    actAll ⁅A, B⁆ v = actAll A (actAll B v) - actAll B (actAll A v) := by
  have hsum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → gl4) (w : VAll),
      actAll (∑ i ∈ s, f i) w = ∑ i ∈ s, actAll (f i) w := by
    intro s f w
    induction s using Finset.cons_induction with
    | empty => simp [actAll]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, actAll_add, ih]
  have hAB : ⁅A, B⁆ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (A a b * B c d) • ⁅E a b, E c d⁆ := by
    conv_lhs => rw [matrix_eq_sum_E A, matrix_eq_sum_E B]
    simp only [finset_sum_lie, finset_lie_sum, smul_lie, lie_smul, Finset.smul_sum, smul_smul]
    calc ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, (B c d * A a b) • ⁅E a b, E c d⁆
        = ∑ c : Fin 4, ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, (B c d * A a b) • ⁅E a b, E c d⁆ := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, (B c d * A a b) • ⁅E a b, E c d⁆ :=
          Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, (B c d * A a b) • ⁅E a b, E c d⁆ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (B c d * A a b) • ⁅E a b, E c d⁆ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (A a b * B c d) • ⁅E a b, E c d⁆ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
  have hA : actAll A (actAll B v) = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (A a b * B c d) • eOp a b (eOp c d v) := by
    conv_lhs => rw [matrix_eq_sum_E A, matrix_eq_sum_E B]
    simp only [hsum, actAll_smul, actAll_E, map_sum, map_smul, smul_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [mul_comm]
  have hB : actAll B (actAll A v) = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (A a b * B c d) • eOp c d (eOp a b v) := by
    conv_lhs => rw [matrix_eq_sum_E A, matrix_eq_sum_E B]
    simp only [hsum, actAll_smul, actAll_E, map_sum, map_smul, smul_smul]
    calc ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, (A a b * B c d) • eOp c d (eOp a b v)
        = ∑ c : Fin 4, ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, (A a b * B c d) • eOp c d (eOp a b v) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, (A a b * B c d) • eOp c d (eOp a b v) :=
          Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, (A a b * B c d) • eOp c d (eOp a b v) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (A a b * B c d) • eOp c d (eOp a b v) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hAB, hA, hB]
  simp only [hsum, actAll_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [E_bracket]
  have hsub : actAll ((if b = c then E a d else 0) - (if d = a then E c b else 0)) v =
      (if b = c then eOp a d v else 0) - (if d = a then eOp c b v else 0) := by
    rw [sub_eq_add_neg, actAll_add, ← neg_one_smul ℂ, actAll_smul]
    have h1 : actAll (if b = c then E a d else 0) v = if b = c then eOp a d v else 0 := by
      split_ifs
      · exact actAll_E a d v
      · simp [actAll]
    have h2 : actAll (if d = a then E c b else 0) v = if d = a then eOp c b v else 0 := by
      split_ifs
      · exact actAll_E c b v
      · simp [actAll]
    rw [h1, h2, neg_one_smul, sub_eq_add_neg]
  rw [hsub, ← eOp_comm]

instance : Bracket gl4 VAll := ⟨fun A v => actAll A v⟩

instance : LieRingModule gl4 VAll where
  add_lie A B v := actAll_add A B v
  lie_add A v w := (actAll A).map_add v w
  leibniz_lie A B v := by
    change actAll A (actAll B v) = actAll ⁅A, B⁆ v + actAll B (actAll A v)
    rw [actAll_lie]; abel

instance : LieModule ℂ gl4 VAll where
  smul_lie c A v := actAll_smul c A v
  lie_smul c A v := (actAll A).map_smul c v

def InSV (m : Fin 4 → ℤ) : Prop :=
  m 0 + m 1 + m 2 + m 3 = -1 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2 ∧ 0 ≤ m 3

lemma InSV_eOp {m : Fin 4 → ℤ} (hm : InSV m) (a b : Fin 4) (hmb : m b ≠ 0) :
    InSV (shift a b m) := by
  rcases hm with ⟨hsum, h1, h2, h3⟩
  have hval : ∀ k : Fin 4, shift a b m k =
      m k + (if k = a then 1 else 0) - (if k = b then 1 else 0) := fun k => by
    simp [shift, Pi.single_apply, eq_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hval]; fin_cases a <;> fin_cases b <;> simp <;> omega
  · rw [hval 1]; fin_cases a <;> fin_cases b <;> simp at hmb ⊢ <;> omega
  · rw [hval 2]; fin_cases a <;> fin_cases b <;> simp at hmb ⊢ <;> omega
  · rw [hval 3]; fin_cases a <;> fin_cases b <;> simp at hmb ⊢ <;> omega

lemma support_finset_sum {ι : Type*} (s : Finset ι) (f : ι → VAll) (P : (Fin 4 → ℤ) → Prop)
    (hf : ∀ i ∈ s, ∀ m ∈ (f i).support, P m) :
    ∀ m ∈ (∑ i ∈ s, f i).support, P m := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp at hm
  | insert a s ha ih =>
    intro m hm
    rw [Finset.sum_insert ha] at hm
    rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
    · exact hf a (Finset.mem_insert_self a s) m h
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) m h

def VSub : LieSubmodule ℂ gl4 VAll where
  carrier := { v : VAll | ∀ m ∈ v.support, InSV m }
  add_mem' {x y} hx hy m hm := by
    rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
    · exact hx m h
    · exact hy m h
  zero_mem' m hm := by simp at hm
  smul_mem' c {x} hx m hm := hx m (Finsupp.support_smul hm)
  lie_mem {A v} hv := by
    change ∀ m ∈ (actAll A v).support, InSV m
    simp only [actAll, LinearMap.sum_apply, LinearMap.smul_apply]
    refine support_finset_sum _ _ _ fun a _ =>
      support_finset_sum _ _ _ fun b _ m hm => ?_
    have hm' := Finsupp.support_smul hm
    rw [← Finsupp.sum_single v, Finsupp.sum, map_sum] at hm'
    refine support_finset_sum v.support (fun k => eOp a b (Finsupp.single k (v k))) _ (fun k hk => ?_) m hm'
    intro m' hm''
    rw [eOp_single] at hm''
    have hk0 : k b ≠ 0 := by
      intro hkb; simp [hkb] at hm''
    have hmeq : m' = shift a b k :=
      Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hm''))
    subst hmeq
    exact InSV_eOp (hv k hk) a b hk0

abbrev VMod := ↥VSub

def vBas (m : Fin 4 → ℤ) (hm : InSV m) : VMod :=
  ⟨Finsupp.single m 1, fun k hk => by
    have hk' := Finset.mem_singleton.1 (Finsupp.support_single_subset hk)
    subst hk'; exact hm⟩

lemma E_act_vBas (a b : Fin 4) {m : Fin 4 → ℤ} (hm : InSV m) (hmb : m b ≠ 0) :
    ⁅E a b, vBas m hm⁆ = (m b : ℂ) • vBas (shift a b m) (InSV_eOp hm a b hmb) := by
  apply Subtype.ext
  change actAll (E a b) (Finsupp.single m 1) = (m b : ℂ) • Finsupp.single (shift a b m) 1
  rw [actAll_E, eOp_single, one_mul]

lemma E_act_vBas_zero (a b : Fin 4) {m : Fin 4 → ℤ} (hm : InSV m) (hmb : m b = 0) :
    ⁅E a b, vBas m hm⁆ = 0 := by
  apply Subtype.ext
  change actAll (E a b) (Finsupp.single m 1) = 0
  rw [actAll_E, eOp_single, hmb]; simp

lemma E_diag_vBas (a : Fin 4) {m : Fin 4 → ℤ} (hm : InSV m) :
    ⁅E a a, vBas m hm⁆ = (m a : ℂ) • vBas m hm := by
  apply Subtype.ext
  change actAll (E a a) (Finsupp.single m 1) = (m a : ℂ) • Finsupp.single m 1
  rw [actAll_E, eOp_single, one_mul, shift_self]

def e0 : Fin 4 → ℤ := ![-1, 0, 0, 0]
def e1 : Fin 4 → ℤ := ![-2, 1, 0, 0]
def e2 : Fin 4 → ℤ := ![-2, 0, 1, 0]
def e3 : Fin 4 → ℤ := ![-2, 0, 0, 1]

lemma he0 : InSV e0 := by simp [InSV, e0]
lemma he1 : InSV e1 := by simp [InSV, e1]
lemma he2 : InSV e2 := by simp [InSV, e2]
lemma he3 : InSV e3 := by simp [InSV, e3]

def v0 : VMod := vBas e0 he0

def deg (m : Fin 4 → ℤ) : ℕ := (m 1 + m 2 + m 3).toNat

lemma deg_eq_zero_iff {m : Fin 4 → ℤ} (hm : InSV m) : deg m = 0 ↔ m = e0 := by
  rcases hm with ⟨hsum, h1, h2, h3⟩
  constructor
  · intro hd
    have h0 : m 1 + m 2 + m 3 = 0 := by unfold deg at hd; omega
    ext k; fin_cases k <;> simp [e0] <;> omega
  · rintro rfl; simp [deg, e0]

lemma m0_ne_zero {m : Fin 4 → ℤ} (hm : InSV m) : m 0 ≠ 0 := by
  rcases hm with ⟨hsum, h1, h2, h3⟩; omega

lemma VMod_span_of_v0 (M : LieSubmodule ℂ gl4 VMod) (hv0 : v0 ∈ M) : M = ⊤ := by
  have hbas : ∀ d : ℕ, ∀ (m : Fin 4 → ℤ) (hm : InSV m), deg m = d → vBas m hm ∈ M := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have hmeq : m = e0 := (deg_eq_zero_iff hm).1 hd
      subst hmeq; exact hv0
    | succ d ih =>
      intro m hm hd
      rcases hm with ⟨hsum, h1, h2, h3⟩
      have hpos : 0 < m 1 + m 2 + m 3 := by unfold deg at hd; omega
      have hstep : ∀ i : Fin 4, i ≠ 0 → 0 < m i → vBas m ⟨hsum, h1, h2, h3⟩ ∈ M := by
        intro i hi hmi
        let m' := shift 0 i m
        have hm' : InSV m' := InSV_eOp ⟨hsum, h1, h2, h3⟩ 0 i (by omega)
        have hd' : deg m' = d := by
          unfold deg at hd
          unfold deg m' shift
          fin_cases i
          · exact absurd rfl hi
          · simp; omega
          · simp; omega
          · simp; omega
        have hmem' : vBas m' hm' ∈ M := ih m' hm' hd'
        have hm'0 : m' 0 ≠ 0 := m0_ne_zero hm'
        have hact := E_act_vBas i 0 hm' hm'0
        have hsh : shift i 0 m' = m := by
          ext k; simp only [m', shift, Pi.add_apply, Pi.sub_apply]; ring
        have hmem_act : ⁅E i 0, vBas m' hm'⁆ ∈ M := M.lie_mem hmem'
        rw [hact] at hmem_act
        have hne : (m' 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm'0
        have hsmul := M.smul_mem ((m' 0 : ℂ)⁻¹) hmem_act
        rw [inv_smul_smul₀ hne] at hsmul
        have hveq : vBas m ⟨hsum, h1, h2, h3⟩ = vBas (shift i 0 m') (InSV_eOp hm' i 0 hm'0) := by
          apply Subtype.ext; change Finsupp.single m 1 = Finsupp.single (shift i 0 m') 1
          rw [hsh]
        exact hveq.symm ▸ hsmul
      by_cases h1p : 0 < m 1
      · exact hstep 1 (by decide) h1p
      · by_cases h2p : 0 < m 2
        · exact hstep 2 (by decide) h2p
        · exact hstep 3 (by decide) (by omega)
  ext v
  simp only [LieSubmodule.mem_top, iff_true]
  have hv_eq : v = ∑ m ∈ v.1.support.attach, (v.1 m.1) • vBas m.1 (v.2 m.1 m.2) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul]
    change v.1 = ∑ m ∈ v.1.support.attach, (v.1 m.1) • Finsupp.single m.1 (1 : ℂ)
    rw [Finset.sum_attach (s := v.1.support) (f := fun m => (v.1 m) • Finsupp.single m (1 : ℂ))]
    conv_lhs => rw [← Finsupp.sum_single v.1, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Finsupp.smul_single]
  rw [hv_eq]
  exact M.toSubmodule.sum_mem fun m _ => M.smul_mem _ (hbas _ m.1 (v.2 m.1 m.2) rfl)

lemma eOp_eval_shift (a b : Fin 4) (v : VAll) (m : Fin 4 → ℤ) :
    (eOp a b v) (shift a b m) = v m * (m b : ℂ) := by
  conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single m]
  · rw [eOp_single, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro k _ hkm
    rw [eOp_single, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (fun h => hkm (shift_inj a b h).symm), smul_zero]
  · intro hm
    have hvm : v m = 0 := Finsupp.notMem_support_iff.1 hm
    rw [hvm, eOp_single]; simp

lemma VMod_irred : OMA.S_mo_301197.IsIrreducibleRep 4 VMod := by
  refine ⟨⟨v0, 0, fun h => ?_⟩, fun M => ?_⟩
  · have := congrArg (fun x : VMod => x.1 e0) h
    simp [v0, vBas] at this
  · by_cases hbot : M = ⊥
    · left; exact hbot
    · right
      have hex : ∃ v : VMod, v ∈ M ∧ v ≠ 0 := by
        by_contra h; push Not at h
        apply hbot; ext v; simp only [LieSubmodule.mem_bot]
        exact ⟨fun hv => h v hv, fun hv => hv ▸ M.zero_mem⟩
      obtain ⟨v, hvM, hv0⟩ := hex
      have hdesc : ∀ d : ℕ, ∀ w : VMod, w ∈ M → w ≠ 0 →
          (∀ m ∈ w.1.support, deg m ≤ d) → v0 ∈ M := by
        intro d
        induction d with
        | zero =>
          intro w hwM hw0 hdeg
          have hsupp : w.1.support = {e0} := by
            apply Finset.Subset.antisymm
            · intro m hm
              exact Finset.mem_singleton.2 ((deg_eq_zero_iff (w.2 m hm)).1 (Nat.eq_zero_of_le_zero (hdeg m hm)))
            · intro m hm
              rw [Finset.mem_singleton.1 hm]
              by_contra hne
              apply hw0; apply Subtype.ext; ext k
              by_cases hke : k = e0
              · subst hke; exact Finsupp.notMem_support_iff.1 hne
              · by_contra hk0
                have hkm : k ∈ w.1.support := Finsupp.mem_support_iff.2 hk0
                exact hke ((deg_eq_zero_iff (w.2 k hkm)).1 (Nat.eq_zero_of_le_zero (hdeg k hkm)))
          have hw_e0 : w.1 e0 ≠ 0 := Finsupp.mem_support_iff.1 (by rw [hsupp]; exact Finset.mem_singleton_self e0)
          have hweq : w = (w.1 e0) • v0 := by
            apply Subtype.ext; ext k
            by_cases hke : k = e0
            · subst hke; simp [v0, vBas]
            · have hk0 : k ∉ w.1.support := by rw [hsupp]; simp [hke]
              simp [Finsupp.notMem_support_iff.1 hk0, v0, vBas, Ne.symm hke]
          have hsmul : (w.1 e0)⁻¹ • (w.1 e0 • v0) ∈ M := hweq ▸ M.smul_mem (w.1 e0)⁻¹ hwM
          rwa [inv_smul_smul₀ hw_e0] at hsmul
        | succ d ih =>
          intro w hwM hw0 hdeg
          by_cases hall : ∀ m ∈ w.1.support, deg m ≤ d
          · exact ih w hwM hw0 hall
          · push Not at hall
            obtain ⟨m, hm_supp, hm_gt⟩ := hall
            have hm_deg : deg m = d + 1 := le_antisymm (hdeg m hm_supp) hm_gt
            have hm_sv := w.2 m hm_supp
            have hstep : ∀ j : Fin 4, j ≠ 0 → 0 < m j → v0 ∈ M := by
              intro j hj hmj
              let w' : VMod := ⁅E 0 j, w⁆
              have hw'M : w' ∈ M := M.lie_mem hwM
              have hw'0 : w' ≠ 0 := by
                intro hz
                have heval := congrArg (fun x : VMod => x.1 (shift 0 j m)) hz
                change (actAll (E 0 j) w.1) (shift 0 j m) = 0 at heval
                rw [actAll_E, eOp_eval_shift] at heval
                have h1 : w.1 m ≠ 0 := Finsupp.mem_support_iff.1 hm_supp
                have h2 : (m j : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
                exact mul_ne_zero h1 h2 heval
              have hw'deg : ∀ k ∈ w'.1.support, deg k ≤ d := by
                intro k hk
                change k ∈ (actAll (E 0 j) w.1).support at hk
                rw [actAll_E, ← Finsupp.sum_single w.1, Finsupp.sum, map_sum] at hk
                refine support_finset_sum w.1.support (fun r => eOp 0 j (Finsupp.single r (w.1 r)))
                  (fun t => deg t ≤ d) (fun r hr => ?_) k hk
                intro t ht
                rw [eOp_single] at ht
                have hrj : r j ≠ 0 := fun hz => by simp [hz] at ht
                have hteq : t = shift 0 j r :=
                  Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul ht))
                subst hteq
                have hr_sv := w.2 r hr
                have hr_le := hdeg r hr
                rcases hr_sv with ⟨_, h1, h2, h3⟩
                unfold deg at hr_le
                unfold deg shift
                fin_cases j
                · exact absurd rfl hj
                · simp at hrj ⊢; omega
                · simp at hrj ⊢; omega
                · simp at hrj ⊢; omega
              exact ih w' hw'M hw'0 hw'deg
            rcases hm_sv with ⟨hsum, h1, h2, h3⟩
            have hpos : 0 < m 1 + m 2 + m 3 := by unfold deg at hm_deg; omega
            by_cases h1p : 0 < m 1
            · exact hstep 1 (by decide) h1p
            · by_cases h2p : 0 < m 2
              · exact hstep 2 (by decide) h2p
              · exact hstep 3 (by decide) (by omega)
      have hv0M : v0 ∈ M := hdesc (v.1.support.sup deg) v hvM hv0 (fun m hm => Finset.le_sup (f := deg) hm)
      exact VMod_span_of_v0 M hv0M

def lamV : Fin 4 → ℂ := fun j => if j = 0 then -1 else 0
def lamW : Fin 4 → ℂ := fun j => if j = 3 then 0 else -1

lemma lamV_antiDom : OMA.S_mo_301197.IsAntiDominantWeight 4 lamV := by
  refine ⟨fun i => if i = 1 then 1 else 0, fun j => ?_⟩
  fin_cases j <;> simp [lamV, Fin.sum_univ_four]

lemma lamW_antiDom : OMA.S_mo_301197.IsAntiDominantWeight 4 lamW := by
  refine ⟨fun i => if i = 3 then 1 else 0, fun j => ?_⟩
  fin_cases j <;> simp [lamW, Fin.sum_univ_four]

lemma VMod_hw : OMA.S_mo_301197.IsHighestWeightVector 4 VMod lamV v0 := by
  refine ⟨fun h => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
  · have := congrArg (fun x : VMod => x.1 e0) h; simp [v0, vBas] at this
  · rw [v0, E_diag_vBas]; fin_cases i <;> simp [e0, lamV]
  · rw [v0, E_act_vBas_zero i j he0]
    fin_cases i <;> fin_cases j <;> simp_all [e0]
  · exact VMod_span_of_v0 _ (LieSubmodule.subset_lieSpan (Set.mem_singleton v0))

def sigma (A : gl4) : gl4 := fun i j => - A j.rev i.rev

lemma sigma_add (A B : gl4) : sigma (A + B) = sigma A + sigma B := by
  ext i j; simp [sigma]; ring

lemma sigma_smul (c : ℂ) (A : gl4) : sigma (c • A) = c • sigma A := by
  ext i j; simp [sigma]

lemma sigma_sigma (A : gl4) : sigma (sigma A) = A := by
  ext i j; simp [sigma]

lemma sigma_mul (A B : gl4) : sigma (A * B) = -(sigma B * sigma A) := by
  ext i j
  simp only [sigma, Matrix.neg_apply, Matrix.mul_apply, neg_neg, mul_neg, neg_mul]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun k => by simp [mul_comm]

lemma sigma_bracket (A B : gl4) : sigma ⁅A, B⁆ = ⁅sigma A, sigma B⁆ := by
  change sigma (A * B - B * A) = sigma A * sigma B - sigma B * sigma A
  rw [sub_eq_add_neg, sigma_add, ← neg_one_smul ℂ (B * A), sigma_smul, sigma_mul, sigma_mul]
  ext i j; simp; ring

lemma sigma_E (a b : Fin 4) : sigma (E a b) = - E b.rev a.rev := by
  ext i j
  simp only [sigma, Matrix.neg_apply, E, Matrix.single]
  have h1 : (a = j.rev) ↔ (a.rev = j) :=
    ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [← h, Fin.rev_rev]⟩
  have h2 : (b = i.rev) ↔ (b.rev = i) :=
    ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [← h, Fin.rev_rev]⟩
  by_cases ha : a.rev = j <;> by_cases hb : b.rev = i
  · simp [h1.2 ha, h2.2 hb]
  · simp [h1.2 ha, mt h2.1 hb, hb]
  · simp [mt h1.1 ha, h2.2 hb, ha]
  · simp [mt h1.1 ha, mt h2.1 hb, ha, hb]

lemma sigma_trace (A : gl4) : (sigma A).trace = - A.trace := by
  simp only [Matrix.trace, Matrix.diag, sigma, Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp Fin.revPerm (fun i => A i i)

lemma trace_bracket (A B : gl4) : (⁅A, B⁆ : gl4).trace = 0 := by
  change (A * B - B * A).trace = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

structure WMod where
  toV : VMod

lemma WMod.ext {x y : WMod} (h : x.toV = y.toV) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup WMod where
  zero := ⟨0⟩
  add x y := ⟨x.toV + y.toV⟩
  neg x := ⟨-x.toV⟩
  sub x y := ⟨x.toV - y.toV⟩
  add_assoc a b c := WMod.ext (add_assoc a.toV b.toV c.toV)
  zero_add a := WMod.ext (zero_add a.toV)
  add_zero a := WMod.ext (add_zero a.toV)
  nsmul n x := ⟨n • x.toV⟩
  nsmul_zero x := WMod.ext (zero_nsmul x.toV)
  nsmul_succ n x := WMod.ext (succ_nsmul x.toV n)
  zsmul n x := ⟨n • x.toV⟩
  zsmul_zero' x := WMod.ext (zero_zsmul x.toV)
  zsmul_succ' n x := WMod.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.toV = (n : ℤ) • x.toV + x.toV
    push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := WMod.ext (by
    change (Int.negSucc n) • x.toV = -(((n + 1 : ℕ) : ℤ) • x.toV)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
  neg_add_cancel a := WMod.ext (neg_add_cancel a.toV)
  add_comm a b := WMod.ext (add_comm a.toV b.toV)
  sub_eq_add_neg a b := WMod.ext (sub_eq_add_neg a.toV b.toV)

instance : Module ℂ WMod where
  smul c x := ⟨c • x.toV⟩
  one_smul x := WMod.ext (one_smul ℂ x.toV)
  mul_smul c d x := WMod.ext (mul_smul c d x.toV)
  smul_zero c := WMod.ext (smul_zero c)
  smul_add c x y := WMod.ext (smul_add c x.toV y.toV)
  add_smul c d x := WMod.ext (add_smul c d x.toV)
  zero_smul x := WMod.ext (zero_smul ℂ x.toV)

instance : Bracket gl4 WMod :=
  ⟨fun A w => ⟨⁅sigma A, w.toV⁆ - A.trace • w.toV⟩⟩

instance : LieRingModule gl4 WMod where
  add_lie A B w := WMod.ext (by
    change ⁅sigma (A + B), w.toV⁆ - (A + B).trace • w.toV =
      (⁅sigma A, w.toV⁆ - A.trace • w.toV) + (⁅sigma B, w.toV⁆ - B.trace • w.toV)
    rw [sigma_add, add_lie, Matrix.trace_add, add_smul]; abel)
  lie_add A x y := WMod.ext (by
    change ⁅sigma A, x.toV + y.toV⁆ - A.trace • (x.toV + y.toV) =
      (⁅sigma A, x.toV⁆ - A.trace • x.toV) + (⁅sigma A, y.toV⁆ - A.trace • y.toV)
    rw [lie_add, smul_add]; abel)
  leibniz_lie A B w := WMod.ext (by
    change ⁅sigma A, ⁅sigma B, w.toV⁆ - B.trace • w.toV⁆ -
        A.trace • (⁅sigma B, w.toV⁆ - B.trace • w.toV) =
      (⁅sigma ⁅A, B⁆, w.toV⁆ - (⁅A, B⁆ : gl4).trace • w.toV) +
        (⁅sigma B, ⁅sigma A, w.toV⁆ - A.trace • w.toV⁆ -
          B.trace • (⁅sigma A, w.toV⁆ - A.trace • w.toV))
    rw [sigma_bracket, trace_bracket, zero_smul ℂ w.toV, sub_zero,
      lie_sub, lie_sub, lie_smul, lie_smul, smul_sub, smul_sub, smul_smul, smul_smul,
      mul_comm A.trace B.trace, leibniz_lie (sigma A) (sigma B) w.toV]
    abel)

instance : LieModule ℂ gl4 WMod where
  smul_lie c A w := WMod.ext (by
    change ⁅sigma (c • A), w.toV⁆ - (c • A).trace • w.toV =
      c • (⁅sigma A, w.toV⁆ - A.trace • w.toV)
    rw [sigma_smul, smul_lie, Matrix.trace_smul, smul_eq_mul, mul_smul, smul_sub])
  lie_smul c A w := WMod.ext (by
    change ⁅sigma A, c • w.toV⁆ - A.trace • (c • w.toV) =
      c • (⁅sigma A, w.toV⁆ - A.trace • w.toV)
    rw [lie_smul, smul_comm, smul_sub])

def wBas (m : Fin 4 → ℤ) (hm : InSV m) : WMod := ⟨vBas m hm⟩
def w0 : WMod := wBas e0 he0

lemma E_act_wBas_ne {a b : Fin 4} (hab : a ≠ b) {m : Fin 4 → ℤ} (hm : InSV m) :
    ⁅E a b, wBas m hm⁆ = ⟨- ⁅E b.rev a.rev, vBas m hm⁆⟩ := by
  apply WMod.ext
  change ⁅sigma (E a b), vBas m hm⁆ - (E a b).trace • vBas m hm = - ⁅E b.rev a.rev, vBas m hm⁆
  have htr : (E a b).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, E, Matrix.single]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hak : a = k
      · subst hak; simp [Ne.symm hab]
      · simp [hak]
  rw [sigma_E, htr, zero_smul ℂ (vBas m hm), sub_zero, neg_lie]

lemma E_diag_wBas (a : Fin 4) {m : Fin 4 → ℤ} (hm : InSV m) :
    ⁅E a a, wBas m hm⁆ = (- (m a.rev : ℂ) - 1) • wBas m hm := by
  apply WMod.ext
  change ⁅sigma (E a a), vBas m hm⁆ - (E a a).trace • vBas m hm = (- (m a.rev : ℂ) - 1) • vBas m hm
  have htr : (E a a).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, E, Matrix.single]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [sigma_E, htr, one_smul, neg_lie, E_diag_vBas, sub_smul, neg_smul, one_smul]

lemma WMod_irred : OMA.S_mo_301197.IsIrreducibleRep 4 WMod := by
  refine ⟨⟨w0, 0, fun h => ?_⟩, fun M => ?_⟩
  · have h1 := congrArg (fun x : WMod => x.toV.1 e0) h
    have h0 : (0 : WMod).toV = 0 := rfl
    rw [h0] at h1; simp [w0, wBas, vBas] at h1
  · let M' : LieSubmodule ℂ gl4 VMod :=
      { carrier := { v : VMod | (⟨v⟩ : WMod) ∈ M }
        add_mem' := fun hx hy => M.add_mem hx hy
        zero_mem' := M.zero_mem
        smul_mem' := fun c _ hx => M.smul_mem c hx
        lie_mem := fun {A v} hv => by
          have h1 : ⁅sigma A, (⟨v⟩ : WMod)⁆ ∈ M := M.lie_mem hv
          have h2 : A.trace • (⟨v⟩ : WMod) ∈ M := M.smul_mem A.trace hv
          have h3 : ⁅sigma A, (⟨v⟩ : WMod)⁆ - A.trace • (⟨v⟩ : WMod) ∈ M := M.sub_mem h1 h2
          have heq : ⁅sigma A, (⟨v⟩ : WMod)⁆ - A.trace • (⟨v⟩ : WMod) = ⟨⁅A, v⁆⟩ := by
            apply WMod.ext
            change (⁅sigma (sigma A), v⁆ - (sigma A).trace • v) - A.trace • v = ⁅A, v⁆
            rw [sigma_sigma, sigma_trace, neg_smul, sub_neg_eq_add, add_sub_cancel_right]
          change (⟨⁅A, v⁆⟩ : WMod) ∈ M
          exact heq ▸ h3 }
    rcases VMod_irred.2 M' with hbot | htop
    · left; ext ⟨v⟩
      change v ∈ M' ↔ _
      rw [hbot, LieSubmodule.mem_bot, LieSubmodule.mem_bot]
      exact ⟨fun hv => WMod.ext hv, fun hv => congrArg WMod.toV hv⟩
    · right; ext ⟨v⟩
      change v ∈ M' ↔ _
      rw [htop]; simp

lemma WMod_hw : OMA.S_mo_301197.IsHighestWeightVector 4 WMod lamW w0 := by
  refine ⟨fun h => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
  · have h1 := congrArg (fun x : WMod => x.toV.1 e0) h
    have h0 : (0 : WMod).toV = 0 := rfl
    rw [h0] at h1; simp [w0, wBas, vBas] at h1
  · rw [w0, E_diag_wBas]; fin_cases i <;> simp [e0, lamW, Fin.rev]
  · rw [w0, E_act_wBas_ne hij.ne he0]
    apply WMod.ext
    change - ⁅E j.rev i.rev, vBas e0 he0⁆ = 0
    rw [E_act_vBas_zero j.rev i.rev he0, neg_zero]
    fin_cases i <;> fin_cases j <;> simp_all [e0, Fin.rev]
  · rcases WMod_irred.2 (LieSubmodule.lieSpan ℂ gl4 ({w0} : Set WMod)) with hbot | htop
    · exfalso
      have hmem : w0 ∈ (⊥ : LieSubmodule ℂ gl4 WMod) :=
        hbot ▸ LieSubmodule.subset_lieSpan (Set.mem_singleton w0)
      have h1 := congrArg (fun x : WMod => x.toV.1 e0) ((LieSubmodule.mem_bot w0).1 hmem)
      have h0 : (0 : WMod).toV = 0 := rfl
      rw [h0] at h1; simp [w0, wBas, vBas] at h1
    · exact htop

abbrev TW := VMod ⊗[ℂ] WMod

lemma lie_tmul (A : gl4) (v : VMod) (w : WMod) :
    ⁅A, v ⊗ₜ[ℂ] w⁆ = ⁅A, v⁆ ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] ⁅A, w⁆ := rfl

lemma tw_lie_add (A : gl4) (x y : TW) : ⁅A, x + y⁆ = ⁅A, x⁆ + ⁅A, y⁆ :=
  (LieModule.toEnd ℂ gl4 TW A).map_add x y

lemma tw_lie_smul (A : gl4) (c : ℂ) (x : TW) : ⁅A, c • x⁆ = c • ⁅A, x⁆ :=
  (LieModule.toEnd ℂ gl4 TW A).map_smul c x

lemma tw_lie_zero (A : gl4) : ⁅A, (0 : TW)⁆ = 0 :=
  (LieModule.toEnd ℂ gl4 TW A).map_zero

lemma tw_neg_eq (x : TW) : -x = (-1 : ℂ) • x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero]; abel
  | tmul v w => rw [← TensorProduct.neg_tmul, ← neg_one_smul ℂ v, TensorProduct.smul_tmul']
  | add x y hx hy =>
    have h : -(x + y) = -x + -y := by abel
    rw [h, hx, hy, ← smul_add]

lemma tw_lie_neg (A : gl4) (x : TW) : ⁅A, -x⁆ = -⁅A, x⁆ := by
  rw [tw_neg_eq, tw_lie_smul, ← tw_neg_eq]

lemma tw_add_lie (A B : gl4) (x : TW) : ⁅A + B, x⁆ = ⁅A, x⁆ + ⁅B, x⁆ := by
  induction x using TensorProduct.induction_on with
  | zero => rw [tw_lie_zero, tw_lie_zero, tw_lie_zero, add_zero]
  | tmul v w =>
    rw [lie_tmul, lie_tmul, lie_tmul, add_lie, add_lie,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  | add x y hx hy => rw [tw_lie_add, tw_lie_add, tw_lie_add, hx, hy]; abel

lemma tw_smul_lie (c : ℂ) (A : gl4) (x : TW) : ⁅c • A, x⁆ = c • ⁅A, x⁆ := by
  induction x using TensorProduct.induction_on with
  | zero => rw [tw_lie_zero, tw_lie_zero, smul_zero]
  | tmul v w =>
    rw [lie_tmul, lie_tmul, smul_lie, smul_lie,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
  | add x y hx hy => rw [tw_lie_add, tw_lie_add, hx, hy, smul_add]

lemma tw_zero_lie (x : TW) : ⁅(0 : gl4), x⁆ = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact tw_lie_zero 0
  | tmul v w => rw [lie_tmul, zero_lie, zero_lie, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  | add x y hx hy => rw [tw_lie_add, hx, hy, add_zero]

lemma tw_leibniz (A B : gl4) (x : TW) : ⁅A, ⁅B, x⁆⁆ = ⁅⁅A, B⁆, x⁆ + ⁅B, ⁅A, x⁆⁆ := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [tw_lie_zero, add_zero]
  | tmul v w =>
    rw [lie_tmul, tw_lie_add, lie_tmul, lie_tmul, lie_tmul, lie_tmul, tw_lie_add, lie_tmul, lie_tmul,
      leibniz_lie A B v, leibniz_lie A B w, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  | add x y hx hy =>
    rw [tw_lie_add, tw_lie_add, tw_lie_add, tw_lie_add, tw_lie_add, hx, hy]
    abel

lemma E_e0_10 : ⁅E 1 0, vBas e0 he0⁆ = - vBas e1 he1 := by
  rw [E_act_vBas 1 0 he0 (by decide : e0 0 ≠ 0)]
  apply Subtype.ext
  change ((-1 : ℤ) : ℂ) • Finsupp.single (shift 1 0 e0) 1 = - Finsupp.single e1 1
  have hsh : shift 1 0 e0 = e1 := by ext k; fin_cases k <;> decide
  rw [hsh]; simp

lemma E_e1_21 : ⁅E 2 1, vBas e1 he1⁆ = vBas e2 he2 := by
  rw [E_act_vBas 2 1 he1 (by decide : e1 1 ≠ 0)]
  apply Subtype.ext
  change ((1 : ℤ) : ℂ) • Finsupp.single (shift 2 1 e1) 1 = Finsupp.single e2 1
  have hsh : shift 2 1 e1 = e2 := by ext k; fin_cases k <;> decide
  rw [hsh]; simp

lemma E_e2_32 : ⁅E 3 2, vBas e2 he2⁆ = vBas e3 he3 := by
  rw [E_act_vBas 3 2 he2 (by decide : e2 2 ≠ 0)]
  apply Subtype.ext
  change ((1 : ℤ) : ℂ) • Finsupp.single (shift 3 2 e2) 1 = Finsupp.single e3 1
  have hsh : shift 3 2 e2 = e3 := by ext k; fin_cases k <;> decide
  rw [hsh]; simp

lemma E_v_shift (a b : Fin 4) {m m' : Fin 4 → ℤ} (hm : InSV m) (hm' : InSV m')
    (hmb : m b = 1) (hsh : shift a b m = m') : ⁅E a b, vBas m hm⁆ = vBas m' hm' := by
  rw [E_act_vBas a b hm (by omega : m b ≠ 0)]
  apply Subtype.ext
  change (m b : ℂ) • Finsupp.single (shift a b m) 1 = Finsupp.single m' 1
  rw [hmb, hsh]; simp

lemma E_v_up (i j : Fin 4) (hij : i < j) :
    (⁅E i j, vBas e0 he0⁆ = 0) ∧
    (⁅E i j, vBas e1 he1⁆ = if j = 1 then vBas e0 he0 else 0) ∧
    (⁅E i j, vBas e2 he2⁆ = if j = 2 then (if i = 0 then vBas e0 he0 else vBas e1 he1) else 0) ∧
    (⁅E i j, vBas e3 he3⁆ = if j = 3 then
      (if i = 0 then vBas e0 he0 else if i = 1 then vBas e1 he1 else vBas e2 he2) else 0) := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
    | exact E_act_vBas_zero _ _ _ (by decide)
    | exact E_v_shift _ _ _ _ (by decide) (by ext k; fin_cases k <;> decide)

def sVec : TW :=
  ⁅E 3 2, ⁅E 2 1, ⁅E 1 0, v0 ⊗ₜ[ℂ] w0⁆⁆⁆ - ⁅E 1 0, ⁅E 2 1, ⁅E 3 2, v0 ⊗ₜ[ℂ] w0⁆⁆⁆

lemma sVec_eq : sVec =
    -(vBas e3 he3 ⊗ₜ[ℂ] wBas e0 he0 + vBas e2 he2 ⊗ₜ[ℂ] wBas e1 he1 +
      vBas e1 he1 ⊗ₜ[ℂ] wBas e2 he2 + vBas e0 he0 ⊗ₜ[ℂ] wBas e3 he3) := by
  have hw10_0 : ⁅E 1 0, wBas e0 he0⁆ = 0 := by
    rw [E_act_wBas_ne (by decide) he0]; apply WMod.ext
    change - ⁅E 3 2, vBas e0 he0⁆ = 0; rw [E_act_vBas_zero 3 2 he0 (by decide), neg_zero]
  have hw21_0 : ⁅E 2 1, wBas e0 he0⁆ = 0 := by
    rw [E_act_wBas_ne (by decide) he0]; apply WMod.ext
    change - ⁅E 2 1, vBas e0 he0⁆ = 0; rw [E_act_vBas_zero 2 1 he0 (by decide), neg_zero]
  have hw32_0 : ⁅E 3 2, wBas e0 he0⁆ = wBas e1 he1 := by
    rw [E_act_wBas_ne (by decide) he0]; apply WMod.ext
    change - ⁅E 1 0, vBas e0 he0⁆ = vBas e1 he1; rw [E_e0_10, neg_neg]
  have hw21_1 : ⁅E 2 1, wBas e1 he1⁆ = - wBas e2 he2 := by
    rw [E_act_wBas_ne (by decide) he1]; apply WMod.ext
    change - ⁅E 2 1, vBas e1 he1⁆ = - vBas e2 he2; rw [E_e1_21]
  have hw10_2 : ⁅E 1 0, wBas e2 he2⁆ = - wBas e3 he3 := by
    rw [E_act_wBas_ne (by decide) he2]; apply WMod.ext
    change - ⁅E 3 2, vBas e2 he2⁆ = - vBas e3 he3; rw [E_e2_32]
  have hv32_0 : ⁅E 3 2, vBas e0 he0⁆ = 0 := E_act_vBas_zero 3 2 he0 (by decide)
  have hv21_0 : ⁅E 2 1, vBas e0 he0⁆ = 0 := E_act_vBas_zero 2 1 he0 (by decide)
  unfold sVec v0 w0
  simp only [lie_tmul, E_e0_10, E_e1_21, E_e2_32, hw10_0, hw21_0, hw32_0, hw21_1, hw10_2,
    hv32_0, hv21_0, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, tw_lie_neg]
  abel

def coeff30 : TW →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun v w => v.1 e3 * w.toV.1 e0)
    (fun v1 v2 w => by change (v1.1 + v2.1) e3 * _ = _; simp [add_mul])
    (fun c v w => by change (c • v.1) e3 * _ = _; simp [mul_assoc])
    (fun v w1 w2 => by change _ * (w1.toV.1 + w2.toV.1) e0 = _; simp [mul_add])
    (fun c v w => by change _ * (c • w.toV.1) e0 = _; simp [mul_left_comm]))

lemma sVec_ne_zero : sVec ≠ 0 := by
  intro hz
  have h := congrArg coeff30 hz
  rw [map_zero, sVec_eq, tw_neg_eq, map_smul, map_add, map_add, map_add] at h
  unfold coeff30 at h
  simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, vBas, wBas, Finsupp.single_apply] at h
  have h03 : e0 ≠ e3 := by decide
  have h13 : e1 ≠ e3 := by decide
  have h23 : e2 ≠ e3 := by decide
  simp [h03, h13, h23] at h

lemma sVec_upper (i j : Fin 4) (hij : i < j) : ⁅E i j, sVec⁆ = 0 := by
  have hrev : j.rev < i.rev := Fin.rev_lt_rev.2 hij
  have hv := E_v_up i j hij
  have hw := E_v_up j.rev i.rev hrev
  rw [sVec_eq, tw_lie_neg, tw_lie_add, tw_lie_add, tw_lie_add]
  simp only [lie_tmul, E_act_wBas_ne hij.ne]
  have hneg : ∀ (x : VMod), (⟨-x⟩ : WMod) = -⟨x⟩ := fun _ => rfl
  have hzero : (⟨0⟩ : WMod) = 0 := rfl
  simp only [hneg, TensorProduct.tmul_neg]
  change -(⁅E i j, vBas e3 he3⁆ ⊗ₜ[ℂ] wBas e0 he0 + -(vBas e3 he3 ⊗ₜ[ℂ] ⟨⁅E j.rev i.rev, vBas e0 he0⁆⟩) +
    (⁅E i j, vBas e2 he2⁆ ⊗ₜ[ℂ] wBas e1 he1 + -(vBas e2 he2 ⊗ₜ[ℂ] ⟨⁅E j.rev i.rev, vBas e1 he1⁆⟩)) +
    (⁅E i j, vBas e1 he1⁆ ⊗ₜ[ℂ] wBas e2 he2 + -(vBas e1 he1 ⊗ₜ[ℂ] ⟨⁅E j.rev i.rev, vBas e2 he2⁆⟩)) +
    (⁅E i j, vBas e0 he0⁆ ⊗ₜ[ℂ] wBas e3 he3 + -(vBas e0 he0 ⊗ₜ[ℂ] ⟨⁅E j.rev i.rev, vBas e3 he3⁆⟩))) = 0
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    simp [wBas, hzero] <;> abel

lemma sVec_diag (i : Fin 4) : ∃ c : ℂ, ⁅E i i, sVec⁆ = c • sVec := by
  rw [sVec_eq]
  have hterm : ∀ m hm n hn, ⁅E i i, vBas m hm ⊗ₜ[ℂ] wBas n hn⁆ =
      ((m i : ℂ) - (n i.rev : ℂ) - 1) • (vBas m hm ⊗ₜ[ℂ] wBas n hn) := fun m hm n hn => by
    rw [lie_tmul, E_diag_vBas, E_diag_wBas, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      ← add_smul]
    congr 1; ring
  have hcoeff : ∃ c : ℂ,
      ((e3 i : ℂ) - (e0 i.rev : ℂ) - 1 = c) ∧
      ((e2 i : ℂ) - (e1 i.rev : ℂ) - 1 = c) ∧
      ((e1 i : ℂ) - (e2 i.rev : ℂ) - 1 = c) ∧
      ((e0 i : ℂ) - (e3 i.rev : ℂ) - 1 = c) := by
    fin_cases i
    · exact ⟨-3, by norm_num [e0, e1, e2, e3, Fin.rev], by norm_num [e0, e1, e2, e3, Fin.rev],
        by norm_num [e0, e1, e2, e3, Fin.rev], by norm_num [e0, e1, e2, e3, Fin.rev]⟩
    · exact ⟨-1, by norm_num [e0, e1, e2, e3, Fin.rev], by norm_num [e0, e1, e2, e3, Fin.rev],
        by norm_num [e0, e1, e2, e3, Fin.rev], by norm_num [e0, e1, e2, e3, Fin.rev]⟩
    · exact ⟨-1, by norm_num [e0, e1, e2, e3, Fin.rev], by norm_num [e0, e1, e2, e3, Fin.rev],
        by norm_num [e0, e1, e2, e3, Fin.rev], by norm_num [e0, e1, e2, e3, Fin.rev]⟩
    · exact ⟨1, by norm_num [e0, e1, e2, e3, Fin.rev], by norm_num [e0, e1, e2, e3, Fin.rev],
        by norm_num [e0, e1, e2, e3, Fin.rev], by norm_num [e0, e1, e2, e3, Fin.rev]⟩
  obtain ⟨c, h1, h2, h3, h4⟩ := hcoeff
  refine ⟨c, ?_⟩
  rw [tw_lie_neg, tw_lie_add, tw_lie_add, tw_lie_add, hterm, hterm, hterm, hterm,
    h1, h2, h3, h4, ← smul_add, ← smul_add, ← smul_add, tw_neg_eq, tw_neg_eq,
    smul_comm c (-1 : ℂ)]

def lowWord : List { p : Fin 4 × Fin 4 // p.2 < p.1 } → TW
  | [] => sVec
  | p :: l => ⁅E p.1.1 p.1.2, lowWord l⁆

def KSpan : Submodule ℂ TW := Submodule.span ℂ (Set.range lowWord)

lemma mem_KSpan_lower {a b : Fin 4} (hba : b < a) {v : TW} (hv : v ∈ KSpan) :
    ⁅E a b, v⁆ ∈ KSpan := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨⟨(a, b), hba⟩ :: l, rfl⟩
  · rw [tw_lie_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [tw_lie_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [tw_lie_smul]; exact Submodule.smul_mem _ r hx

lemma lowWord_upper_diag : ∀ (l : List { p : Fin 4 × Fin 4 // p.2 < p.1 }) (c d : Fin 4),
    c ≤ d → ⁅E c d, lowWord l⁆ ∈ KSpan := by
  intro l
  induction l with
  | nil =>
    intro c d hcd
    rcases lt_or_eq_of_le hcd with hlt | rfl
    · rw [lowWord, sVec_upper c d hlt]; exact Submodule.zero_mem _
    · obtain ⟨μ, hμ⟩ := sVec_diag c
      rw [lowWord, hμ]
      exact Submodule.smul_mem KSpan μ (Submodule.subset_span ⟨[], rfl⟩)
  | cons p l ih =>
    intro c d hcd
    rcases p with ⟨⟨a, b⟩, hba⟩
    change ⁅E c d, ⁅E a b, lowWord l⁆⁆ ∈ KSpan
    have hact : ∀ (p q : Fin 4), ⁅E p q, lowWord l⁆ ∈ KSpan := fun p q => by
      rcases le_or_gt p q with hpq | hqp
      · exact ih p q hpq
      · exact Submodule.subset_span ⟨⟨(p, q), hqp⟩ :: l, rfl⟩
    rw [tw_leibniz, E_bracket, sub_eq_add_neg, tw_add_lie,
      ← neg_one_smul ℂ (if b = c then E a d else 0), tw_smul_lie]
    refine Submodule.add_mem KSpan
      (Submodule.add_mem KSpan ?_ (Submodule.smul_mem KSpan (-1) ?_))
      (mem_KSpan_lower hba (ih c d hcd))
    · split_ifs
      · exact hact c b
      · rw [tw_zero_lie]; exact Submodule.zero_mem _
    · split_ifs
      · exact hact a d
      · rw [tw_zero_lie]; exact Submodule.zero_mem _

lemma mem_KSpan_E (a b : Fin 4) {v : TW} (hv : v ∈ KSpan) : ⁅E a b, v⁆ ∈ KSpan := by
  rcases le_or_gt a b with hab | hba
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨l, rfl⟩; exact lowWord_upper_diag l a b hab
    · rw [tw_lie_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [tw_lie_add]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [tw_lie_smul]; exact Submodule.smul_mem _ r hx
  · exact mem_KSpan_lower hba hv

def KSub : LieSubmodule ℂ gl4 TW where
  carrier := KSpan
  add_mem' hx hy := Submodule.add_mem KSpan hx hy
  zero_mem' := Submodule.zero_mem KSpan
  smul_mem' c _ hx := Submodule.smul_mem KSpan c hx
  lie_mem {A v} hv := by
    rw [matrix_eq_sum_E A, finset_sum_lie]
    refine Submodule.sum_mem KSpan fun a _ => ?_
    rw [finset_sum_lie]
    refine Submodule.sum_mem KSpan fun b _ => ?_
    rw [tw_smul_lie]
    exact Submodule.smul_mem KSpan _ (mem_KSpan_E a b hv)

def USub : LieSubmodule ℂ gl4 TW :=
  LieSubmodule.lieSpan ℂ gl4 ({v0 ⊗ₜ[ℂ] w0} : Set TW)

lemma sVec_mem_USub : sVec ∈ USub := by
  have h0 : v0 ⊗ₜ[ℂ] w0 ∈ USub := LieSubmodule.subset_lieSpan (Set.mem_singleton _)
  have h1 : ⁅E 3 2, ⁅E 2 1, ⁅E 1 0, v0 ⊗ₜ[ℂ] w0⁆⁆⁆ ∈ USub :=
    USub.lie_mem (USub.lie_mem (USub.lie_mem h0))
  have h2 : ⁅E 1 0, ⁅E 2 1, ⁅E 3 2, v0 ⊗ₜ[ℂ] w0⁆⁆⁆ ∈ USub :=
    USub.lie_mem (USub.lie_mem (USub.lie_mem h0))
  rw [sVec, sub_eq_add_neg, tw_neg_eq]
  exact USub.add_mem h1 (USub.smul_mem (-1) h2)

lemma KSub_le_USub : KSub ≤ USub := by
  change KSpan ≤ USub.toSubmodule
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact sVec_mem_USub
  | cons p l ih => exact USub.lie_mem ih

def gr (m : Fin 4 → ℤ) : ℕ := (m 1 + 2 * m 2 + 3 * m 3).toNat

lemma gr_shift_lower {m : Fin 4 → ℤ} (hm : InSV m) {a b : Fin 4} (hba : b < a) (hmb : m b ≠ 0) :
    gr m < gr (shift a b m) := by
  rcases hm with ⟨_, h1, h2, h3⟩
  unfold gr shift
  fin_cases a <;> fin_cases b <;> simp at hba hmb ⊢ <;> omega

def Ge3 : Submodule ℂ TW :=
  Submodule.span ℂ { t : TW | ∃ (m : Fin 4 → ℤ) (hm : InSV m) (n : Fin 4 → ℤ) (hn : InSV n),
    3 ≤ gr m + gr n ∧ t = vBas m hm ⊗ₜ[ℂ] wBas n hn }

lemma E_lower_Ge3 {a b : Fin 4} (hba : b < a) {t : TW} (ht : t ∈ Ge3) : ⁅E a b, t⁆ ∈ Ge3 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨m, hm, n, hn, hgr, rfl⟩
    rw [lie_tmul]
    refine Submodule.add_mem _ ?_ ?_
    · by_cases hmb : m b = 0
      · rw [E_act_vBas_zero a b hm hmb, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
      · rw [E_act_vBas a b hm hmb, ← TensorProduct.smul_tmul']
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨shift a b m, InSV_eOp hm a b hmb, n, hn, by have := gr_shift_lower hm hba hmb; omega, rfl⟩
    · rw [E_act_wBas_ne hba.ne' hn]
      have hrev : a.rev < b.rev := Fin.rev_lt_rev.2 hba
      by_cases hna : n a.rev = 0
      · have h0 : ⁅E b.rev a.rev, vBas n hn⁆ = 0 := E_act_vBas_zero b.rev a.rev hn hna
        have h1 : (⟨- ⁅E b.rev a.rev, vBas n hn⁆⟩ : WMod) = 0 := by
          apply WMod.ext; change - ⁅E b.rev a.rev, vBas n hn⁆ = 0; simp [h0]
        rw [h1, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      · have hact := E_act_vBas b.rev a.rev hn hna
        have h1 : (⟨- ⁅E b.rev a.rev, vBas n hn⁆⟩ : WMod) =
            (-(n a.rev : ℂ)) • wBas (shift b.rev a.rev n) (InSV_eOp hn b.rev a.rev hna) := by
          apply WMod.ext; change - ⁅E b.rev a.rev, vBas n hn⁆ = _; rw [hact, neg_smul]; rfl
        rw [h1, TensorProduct.tmul_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨m, hm, shift b.rev a.rev n, InSV_eOp hn b.rev a.rev hna,
          by have := gr_shift_lower hn hrev hna; omega, rfl⟩
  · rw [tw_lie_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [tw_lie_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [tw_lie_smul]; exact Submodule.smul_mem _ r hx

lemma KSub_le_Ge3 : KSub.toSubmodule ≤ Ge3 := by
  change KSpan ≤ Ge3
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil =>
    have hg0 : gr e0 = 0 := by decide
    have hg1 : gr e1 = 1 := by decide
    have hg2 : gr e2 = 2 := by decide
    have hg3 : gr e3 = 3 := by decide
    rw [lowWord, sVec_eq, tw_neg_eq]
    refine Submodule.smul_mem Ge3 (-1) (Submodule.add_mem Ge3 (Submodule.add_mem Ge3 (Submodule.add_mem Ge3 ?_ ?_) ?_) ?_)
    · exact Submodule.subset_span ⟨e3, he3, e0, he0, by rw [hg3, hg0], rfl⟩
    · exact Submodule.subset_span ⟨e2, he2, e1, he1, by rw [hg2, hg1], rfl⟩
    · exact Submodule.subset_span ⟨e1, he1, e2, he2, by rw [hg1, hg2], rfl⟩
    · exact Submodule.subset_span ⟨e0, he0, e3, he3, by rw [hg0, hg3], rfl⟩
  | cons p l ih => exact E_lower_Ge3 p.2 ih

def Hmat : gl4 := (3 : ℂ) • E 0 0 + (2 : ℂ) • E 1 1 + E 2 2

lemma H_act_bas {m : Fin 4 → ℤ} (hm : InSV m) {n : Fin 4 → ℤ} (hn : InSV n) :
    ⁅Hmat, vBas m hm ⊗ₜ[ℂ] wBas n hn⁆ =
      (-((9 + gr m + gr n : ℕ) : ℂ)) • (vBas m hm ⊗ₜ[ℂ] wBas n hn) := by
  unfold Hmat
  simp only [add_lie, smul_lie, lie_tmul, E_diag_vBas, E_diag_wBas,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, smul_smul]
  congr 1
  have ⟨hms, hm1, hm2, hm3⟩ := hm
  have ⟨hns, hn1, hn2, hn3⟩ := hn
  have hgm : ((gr m : ℕ) : ℂ) = (m 1 : ℂ) + 2 * (m 2 : ℂ) + 3 * (m 3 : ℂ) := by
    unfold gr
    have hnn : 0 ≤ m 1 + 2 * m 2 + 3 * m 3 := by omega
    have hcoe : ((m 1 + 2 * m 2 + 3 * m 3).toNat : ℤ) = m 1 + 2 * m 2 + 3 * m 3 :=
      Int.toNat_of_nonneg hnn
    exact_mod_cast hcoe
  have hgn : ((gr n : ℕ) : ℂ) = (n 1 : ℂ) + 2 * (n 2 : ℂ) + 3 * (n 3 : ℂ) := by
    unfold gr
    have hnn : 0 ≤ n 1 + 2 * n 2 + 3 * n 3 := by omega
    have hcoe : ((n 1 + 2 * n 2 + 3 * n 3).toNat : ℤ) = n 1 + 2 * n 2 + 3 * n 3 :=
      Int.toNat_of_nonneg hnn
    exact_mod_cast hcoe
  have hm0 : (m 0 : ℂ) = -1 - (m 1 : ℂ) - (m 2 : ℂ) - (m 3 : ℂ) := by
    have : m 0 = -1 - m 1 - m 2 - m 3 := by omega
    exact_mod_cast this
  push_cast
  rw [hgm, hgn, hm0]
  ring

def polyH : ℕ → TW →ₗ[ℂ] TW
  | 0 => LinearMap.id
  | d + 1 => (LieModule.toEnd ℂ gl4 TW Hmat + ((9 + d + 1 : ℕ) : ℂ) • LinearMap.id).comp (polyH d)

lemma polyH_mem (N : LieSubmodule ℂ gl4 TW) : ∀ d : ℕ, ∀ {t : TW}, t ∈ N → polyH d t ∈ N := by
  intro d
  induction d with
  | zero => intro t ht; exact ht
  | succ d ih =>
    intro t ht
    change ⁅Hmat, polyH d t⁆ + ((9 + d + 1 : ℕ) : ℂ) • polyH d t ∈ N
    exact N.add_mem (N.lie_mem (ih ht)) (N.smul_mem _ (ih ht))

lemma polyH_zero_of_le {d1 d2 : ℕ} (hle : d1 ≤ d2) {t : TW} (h : polyH d1 t = 0) :
    polyH d2 t = 0 := by
  induction hle with
  | refl => exact h
  | step _ ih =>
    change (LieModule.toEnd ℂ gl4 TW Hmat + _) (polyH _ t) = 0
    rw [ih, map_zero]

lemma polyH_bas_zero {m : Fin 4 → ℤ} (hm : InSV m) {n : Fin 4 → ℤ} (hn : InSV n)
    {d : ℕ} (h1 : 1 ≤ gr m + gr n) (h2 : gr m + gr n ≤ d) :
    polyH d (vBas m hm ⊗ₜ[ℂ] wBas n hn) = 0 := by
  suffices hstep : ∀ k : ℕ, ∃ c : ℂ,
      polyH k (vBas m hm ⊗ₜ[ℂ] wBas n hn) = c • (vBas m hm ⊗ₜ[ℂ] wBas n hn) ∧
      (gr m + gr n ≤ k → c = 0) by
    obtain ⟨c, heq, hc⟩ := hstep d
    rw [heq, hc h2, zero_smul]
  intro k
  induction k with
  | zero => exact ⟨1, by simp [polyH], fun h => by omega⟩
  | succ k ih =>
    obtain ⟨c, heq, hc⟩ := ih
    refine ⟨c * ((((9 + k + 1 : ℕ) : ℂ) - ((9 + gr m + gr n : ℕ) : ℂ))), ?_, ?_⟩
    · change ⁅Hmat, polyH k (vBas m hm ⊗ₜ[ℂ] wBas n hn)⁆ +
        ((9 + k + 1 : ℕ) : ℂ) • polyH k (vBas m hm ⊗ₜ[ℂ] wBas n hn) = _
      rw [heq, tw_lie_smul, H_act_bas hm hn, smul_smul, smul_smul, ← add_smul]
      congr 1; ring
    · intro hle
      by_cases hk : gr m + gr n ≤ k
      · rw [hc hk, zero_mul]
      · have heqk : gr m + gr n = k + 1 := by omega
        have h9 : 9 + k + 1 = 9 + gr m + gr n := by omega
        rw [h9, sub_self, mul_zero]

lemma exists_polyH_zero_of_mem_Ge3 {t : TW} (ht : t ∈ Ge3) : ∃ d : ℕ, polyH d t = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨m, hm, n, hn, hgr, rfl⟩
    exact ⟨gr m + gr n, polyH_bas_zero hm hn (by omega) le_rfl⟩
  · exact ⟨0, by simp [polyH]⟩
  · intro x y _ _ ⟨d1, hx⟩ ⟨d2, hy⟩
    refine ⟨max d1 d2, ?_⟩
    rw [map_add, polyH_zero_of_le (le_max_left d1 d2) hx,
      polyH_zero_of_le (le_max_right d1 d2) hy, add_zero]
  · intro c x _ ⟨d, hx⟩
    exact ⟨d, by rw [map_smul, hx, smul_zero]⟩

lemma polyH_v0w0 (d : ℕ) : polyH d (v0 ⊗ₜ[ℂ] w0) = (Nat.factorial d : ℂ) • (v0 ⊗ₜ[ℂ] w0) := by
  induction d with
  | zero => simp [polyH]
  | succ d ih =>
    change ⁅Hmat, polyH d (v0 ⊗ₜ[ℂ] w0)⁆ + ((9 + d + 1 : ℕ) : ℂ) • polyH d (v0 ⊗ₜ[ℂ] w0) = _
    rw [ih, tw_lie_smul, v0, w0, H_act_bas he0 he0, smul_smul, smul_smul, ← add_smul]
    have hgr0 : gr e0 = 0 := by decide
    rw [hgr0, Nat.factorial_succ]
    congr 1
    push_cast
    ring

lemma v0w0_ne_zero : (v0 ⊗ₜ[ℂ] w0 : TW) ≠ 0 := by
  let f : TW →ₗ[ℂ] ℂ :=
    TensorProduct.lift (LinearMap.mk₂ ℂ (fun v w => v.1 e0 * w.toV.1 e0)
      (fun v1 v2 w => by change (v1.1 + v2.1) e0 * _ = _; simp [add_mul])
      (fun c v w => by change (c • v.1) e0 * _ = _; simp [mul_assoc])
      (fun v w1 w2 => by change _ * (w1.toV.1 + w2.toV.1) e0 = _; simp [mul_add])
      (fun c v w => by change _ * (c • w.toV.1) e0 = _; simp [mul_left_comm]))
  intro hz
  have h := congrArg f hz
  simp [f, v0, w0, vBas, wBas] at h

end

end OMA.P_mo_301197

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301197.main) := by
  intro hmain
  open OMA.P_mo_301197 in
  let _ : LieRing (Matrix (Fin 4) (Fin 4) ℂ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) := LieAlgebra.ofAssociativeAlgebra
  have hres := hmain 4 (by omega) VMod WMod lamV lamW v0 w0
    lamV_antiDom lamW_antiDom VMod_irred WMod_irred VMod_hw WMod_hw
  rcases hres with hss | hirr
  · obtain ⟨N, hsup, hinf⟩ := hss KSub
    have hmem : (v0 ⊗ₜ[ℂ] w0 : TW) ∈ KSub ⊔ N := by rw [hsup]; trivial
    rcases Submodule.mem_sup.1 hmem with ⟨k, hk, u, hu, hku⟩
    obtain ⟨d, hd⟩ := exists_polyH_zero_of_mem_Ge3 (KSub_le_Ge3 hk)
    have hpu : polyH d u ∈ N := polyH_mem N d hu
    have hpu_eq : polyH d u = (Nat.factorial d : ℂ) • (v0 ⊗ₜ[ℂ] w0) := by
      have h1 := congrArg (polyH d) hku
      rw [map_add, hd, zero_add, polyH_v0w0] at h1
      exact h1
    rw [hpu_eq] at hpu
    have hfac_ne : (Nat.factorial d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
    have hv0w0_N : (v0 ⊗ₜ[ℂ] w0 : TW) ∈ N := by
      have := N.smul_mem (Nat.factorial d : ℂ)⁻¹ hpu
      rwa [inv_smul_smul₀ hfac_ne] at this
    have hU_le_N : USub ≤ N := LieSubmodule.lieSpan_le.2 (Set.singleton_subset_iff.2 hv0w0_N)
    have hs_K : sVec ∈ KSub := Submodule.subset_span ⟨[], rfl⟩
    have hs_N : sVec ∈ N := hU_le_N sVec_mem_USub
    have hs_bot : sVec ∈ (⊥ : LieSubmodule ℂ gl4 TW) := hinf ▸ ⟨hs_K, hs_N⟩
    exact sVec_ne_zero ((LieSubmodule.mem_bot sVec).1 hs_bot)
  · rcases hirr.2 KSub KSub_le_USub with hbot | htop
    · have hs_K : sVec ∈ KSub := Submodule.subset_span ⟨[], rfl⟩
      rw [hbot] at hs_K
      exact sVec_ne_zero ((LieSubmodule.mem_bot sVec).1 hs_K)
    · have hv0w0_K : (v0 ⊗ₜ[ℂ] w0 : TW) ∈ KSub :=
        htop.symm ▸ LieSubmodule.subset_lieSpan (Set.mem_singleton _)
      obtain ⟨d, hd⟩ := exists_polyH_zero_of_mem_Ge3 (KSub_le_Ge3 hv0w0_K)
      rw [polyH_v0w0] at hd
      have hfac_ne : (Nat.factorial d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
      exact v0w0_ne_zero ((smul_eq_zero.1 hd).resolve_left hfac_ne)

