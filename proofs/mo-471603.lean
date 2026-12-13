import OMAStatements.S_mo_471603

open OMA.S_mo_471603
open Matrix Subgroup
open scoped commutatorElement

namespace OMA.P_mo_471603

abbrev M := Matrix (Fin 2) (Fin 2) ℤ
abbrev V := Multiplicative (Fin 2 → ℤ)
abbrev Z := Multiplicative ℤ
abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev act (A : SL) := zpowersHom (MulAut V) (autOf A)

lemma ch (B : M) (hd : B.det = 1) : B ^ 2 = B.trace • B - 1 := by
  rw [Matrix.det_fin_two] at hd
  ext i j
  change (B^2) i j = B.trace * B i j - (1 : M) i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.one_apply] <;> nlinarith

lemma trace_sq (B : M) (hd : B.det = 1) : (B ^ 2).trace = B.trace ^ 2 - 2 := by
  rw [ch B hd, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  simp [pow_two]

lemma grow (B : M) (hd : B.det = 1) (ht : 2 < B.trace) (n : ℕ) :
    2 ≤ (B ^ n).trace ∧ (B ^ n).trace < (B ^ (n+1)).trace := by
  induction n with
  | zero => simpa [Matrix.trace_one] using ht
  | succ n ih =>
    have e : B ^ (n+1+1) = B.trace • B ^ (n+1) - B ^ n := by
      rw [show n+1+1 = n+2 by omega, pow_add, ch B hd, mul_sub, mul_smul_comm,
        ← pow_succ, mul_one]
    rw [e, Matrix.trace_sub, Matrix.trace_smul]
    constructor
    · linarith [ih.1, ih.2]
    · change (B^(n+1)).trace < B.trace * (B^(n+1)).trace - (B^n).trace
      nlinarith [ih.1, ih.2]

lemma det_sub_one (B : M) (hd : B.det = 1) : (1-B).det = 2-B.trace := by
  rw [Matrix.det_fin_two] at hd
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_apply]
  nlinarith

lemma hyper (A : SL) (ht : 2 < |(A : M).trace|) (n : ℕ) (hn : 0 < n) :
    (1 - (A : M) ^ (2*n)).det ≠ 0 := by
  have hd := Matrix.SpecialLinearGroup.det_coe A
  have hs : 2 < ((A : M)^2).trace := by
    rw [trace_sq _ hd]
    rcases (lt_abs.mp ht) with h | h <;> nlinarith
  rw [pow_mul]
  have hb : ((A : M)^2).det = 1 := by simp [Matrix.det_pow, hd]
  rw [det_sub_one _ (by simp [Matrix.det_pow, hb])]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h := grow _ hb hs k
  change 2 - (((A : M)^2)^(k+1)).trace ≠ 0
  omega

lemma small (A : SL) (ht : |(A : M).trace| ≤ 2) :
    ∃ n : ℕ, 0 < n ∧ ((A : M)^n).trace = 2 := by
  let B : M := (A : M)^2
  have hd : B.det = 1 := by simp [B, Matrix.det_pow]
  have hs : B.trace = (A : M).trace ^ 2 - 2 := trace_sq _ (Matrix.SpecialLinearGroup.det_coe A)
  have hh := abs_le.mp ht
  have h : B.trace = -2 ∨ B.trace = -1 ∨ B.trace = 2 := by
    have hcases : (A : M).trace = -2 ∨ (A : M).trace = -1 ∨ (A : M).trace = 0 ∨
        (A : M).trace = 1 ∨ (A : M).trace = 2 := by omega
    rcases hcases with h|h|h|h|h <;> simp [h] at hs <;> omega
  rcases h with h|h|h
  · refine ⟨4, by decide, ?_⟩
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    change (B^2).trace = 2
    rw [trace_sq _ hd, h]
    norm_num
  · refine ⟨6, by decide, ?_⟩
    rw [show (6:ℕ) = 2*3 by decide, pow_mul]
    change (B^3).trace = 2
    have e := ch B hd
    rw [h, neg_one_smul] at e
    have e3 : B^3 = 1 := by
      rw [pow_succ, e, sub_mul, neg_mul, one_mul, ← pow_two, e]
      abel
    rw [e3, Matrix.trace_one]
    decide
  · exact ⟨2, by decide, h⟩

lemma action_pow (A : SL) (n : ℕ) (v : V) :
    ((autOf A ^ n) v).toAdd = ((A : M) ^ n).mulVec v.toAdd := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change (A : M).mulVec (((autOf A ^ n) v).toAdd) = _
    rw [ih, Matrix.mulVec_mulVec]

lemma forward (A : SL) (H : Subgroup (TorusBundleGroup A)) (hi : H.FiniteIndex)
    (hn : Group.IsNilpotent H) : |(A : M).trace| ≤ 2 := by
  by_contra! ht
  let t : TorusBundleGroup A := SemidirectProduct.inr (Multiplicative.ofAdd 2)
  obtain ⟨n,nh,_,nt⟩ := H.exists_pow_mem_of_index_ne_zero hi.index_ne_zero t
  let e : V := Multiplicative.ofAdd (fun _ => 1)
  obtain ⟨m,mh,_,me⟩ := H.exists_pow_mem_of_index_ne_zero hi.index_ne_zero
    (SemidirectProduct.inl e)
  rw [← map_pow] at me
  let B : M := 1 - (A : M)^(2*n)
  have Binj : Function.Injective B.mulVec := Matrix.mulVec_injective_of_det_ne_zero (hyper A ht n nh)
  have step (v : V) :
      ⁅(SemidirectProduct.inl v : TorusBundleGroup A), t^n⁆ =
        SemidirectProduct.inl (Multiplicative.ofAdd (B.mulVec v.toAdd)) := by
    unfold t
    rw [← map_pow]
    apply SemidirectProduct.ext
    · simp only [commutatorElement_def, SemidirectProduct.mul_left,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
        SemidirectProduct.mul_right, map_one, MulAut.one_apply, mul_one, one_mul,
        inv_one, map_inv, map_mul, map_inv, map_one]
      apply Multiplicative.toAdd.injective
      change v.toAdd - ((act A ((Multiplicative.ofAdd 2 : Z)^n)) v).toAdd = _
      rw [show (act A ((Multiplicative.ofAdd 2 : Z)^n)) = autOf A ^ (2*n) by
        rw [← zpow_natCast (autOf A) (2*n)]
        change autOf A ^ ((n : ℤ) * 2) = autOf A ^ ((2*n : ℕ) : ℤ)
        congr 1
        push_cast
        ring]
      rw [action_pow, Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    · simp [commutatorElement_def]
  have iter (k : ℕ) : ∃ v : V, v ≠ 1 ∧ SemidirectProduct.inl v ∈ H.lowerCentralSeries k := by
    induction k with
    | zero =>
      refine ⟨e^m, ?_, me⟩
      intro he
      have h := congrArg (fun w : V => w.toAdd 0) he
      change (m : ℤ) * 1 = 0 at h
      omega
    | succ k ih =>
      obtain ⟨v,hv,hm⟩ := ih
      refine ⟨Multiplicative.ofAdd (B.mulVec v.toAdd), ?_, ?_⟩
      · intro h
        apply hv
        apply Multiplicative.toAdd.injective
        apply Binj
        change B.mulVec v.toAdd = B.mulVec 0
        rw [Matrix.mulVec_zero]
        exact congrArg Multiplicative.toAdd h
      · rw [← step, Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hm nt
  obtain ⟨k,hk⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries H).mp hn
  obtain ⟨v,hv,hm⟩ := iter k
  rw [hk, Subgroup.mem_bot] at hm
  exact hv (SemidirectProduct.inl_injective (by simpa using hm))

lemma backward (A : SL) (ht : |(A : M).trace| ≤ 2) :
    ∃ H : Subgroup (TorusBundleGroup A), H.FiniteIndex ∧ Group.IsNilpotent H := by
  obtain ⟨n,hn,htn⟩ := small A ht
  let B : M := (A : M)^n
  let b : MulAut V := autOf A ^ n
  have hd : B.det = 1 := by simp [B, Matrix.det_pow]
  have hsq : (B-1)^2 = 0 := by
    have h := ch B hd
    change B.trace = 2 at htn
    rw [htn, two_smul] at h
    rw [pow_two, sub_mul, mul_sub, one_mul, mul_one, ← pow_two, h]
    abel
  have hb (v : V) : b (b v / v) = b v / v := by
    apply Multiplicative.toAdd.injective
    change (b (b v / v)).toAdd = (b v).toAdd - v.toAdd
    have h := congrArg (fun (D : M) => D.mulVec v.toAdd) hsq
    simp only [pow_two, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec] at h
    simp only [b, action_pow]
    rw [show (b v / v).toAdd = B.mulVec v.toAdd - v.toAdd by
      change (b v).toAdd - v.toAdd = _
      rw [show (b v).toAdd = B.mulVec v.toAdd from action_pow A n v]]
    change B.mulVec (B.mulVec v.toAdd - v.toAdd) = B.mulVec v.toAdd - v.toAdd
    exact sub_eq_zero.mp h
  let K : Subgroup V := {
    carrier := {v | b v = v}
    one_mem' := by simp
    mul_mem' := by intro x y hx hy; change b x = x at hx; change b y = y at hy; simp [hx,hy]
    inv_mem' := by intro x hx; change b x = x at hx; simp [hx] }
  let q := QuotientGroup.mk' K
  have bq (x : V) : q (b x) = q x := by
    have h : b x / x ∈ K := hb x
    have he : q (b x / x) = 1 := (QuotientGroup.eq_one_iff _).2 h
    rw [map_div, div_eq_one] at he
    exact he
  let D : Subgroup Z := Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ))
  let H : Subgroup (TorusBundleGroup A) := D.comap SemidirectProduct.rightHom
  have actH (x : H) : ∃ k : ℤ, act A x.1.right = b^k := by
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
    refine ⟨k,?_⟩
    change (Multiplicative.ofAdd (n : ℤ) : Z)^k = x.1.right at hk
    rw [← hk, map_zpow]
    congr 1
  have fq (x : H) (v : V) : q (act A x.1.right v) = q v := by
    obtain ⟨k,hk⟩ := actH x
    rw [hk]
    apply zpow_induction_left (P := fun a : MulAut V => q (a v) = q v)
    · simp
    · intro a ha
      rw [MulAut.mul_apply, bq, ha]
    · intro a ha
      rw [MulAut.mul_apply, ← bq (b⁻¹ (a v)), MulAut.apply_inv_self, ha]
  have fk (x : H) (v : V) (hv : v ∈ K) : act A x.1.right v = v := by
    obtain ⟨k,hk⟩ := actH x
    rw [hk]
    change b v = v at hv
    apply zpow_induction_left (P := fun a : MulAut V => a v = v)
    · simp
    · intro a ha
      rw [MulAut.mul_apply, ha, hv]
    · intro a ha
      rw [MulAut.mul_apply, ha]
      apply b.injective
      simpa using hv.symm
  let f : H →* (V ⧸ K) × Z := {
    toFun := fun x => (q x.1.left, x.1.right)
    map_one' := by simp
    map_mul' := by
      intro x y
      apply Prod.ext
      · change q (x.1.left * act A x.1.right y.1.left) = q x.1.left * q y.1.left
        rw [map_mul, fq]
      · rfl }
  refine ⟨H, ?_, Subgroup.isNilpotent_of_ker_le_center f ?_⟩
  · apply Subgroup.finiteIndex_iff.mpr
    rw [Subgroup.index_comap_of_surjective _ SemidirectProduct.rightHom_surjective]
    change (AddSubgroup.zmultiples (n : ℤ)).index ≠ 0
    rw [Int.index_zmultiples]
    simpa using hn.ne'
  · intro x hx
    have hv : x.1.left ∈ K := (QuotientGroup.eq_one_iff _).1 (congrArg Prod.fst hx)
    have hz : x.1.right = 1 := congrArg Prod.snd hx
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    apply SemidirectProduct.ext
    · change y.1.left * act A y.1.right x.1.left =
        x.1.left * act A x.1.right y.1.left
      rw [fk y _ hv, hz, map_one, MulAut.one_apply, mul_comm]
    · simp [hz]

end OMA.P_mo_471603

open OMA.P_mo_471603

theorem OMA.solution : type_of% @OMA.S_mo_471603.main := by
  intro A
  refine ⟨Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
    (le_of_eq SemidirectProduct.range_inl_eq_ker_rightHom.symm), ?_⟩
  exact ⟨fun ⟨H,hi,hn⟩ => forward A H hi hn, backward A⟩
