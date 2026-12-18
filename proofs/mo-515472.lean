import OMAStatements.S_mo_515472

open Matrix
namespace PascalGeneration

variable {n p : ℕ}

def pascal (n p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => (Nat.choose i j : ZMod p)

def generated (n p : ℕ) := Submonoid.closure
  ({pascal n p, (pascal n p)ᵀ} : Set (Matrix (Fin n) (Fin n) (ZMod p)))

lemma pascal_mem : pascal n p ∈ generated n p :=
  Submonoid.subset_closure (Set.mem_insert _ _)

lemma det_pascal : (pascal n p).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [pascal]
  · intro i j h
    change i.val < j.val at h
    simp [pascal, Nat.choose_eq_zero_of_lt h]

lemma det_of_mem {A : Matrix (Fin n) (Fin n) (ZMod p)} (h : A ∈ generated n p) :
    A.det = 1 := by
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact det_pascal
    · rw [Set.mem_singleton_iff.mp h, det_transpose, det_pascal]
  | one => exact det_one
  | mul x y _ _ hx hy => rw [det_mul, hx, hy, one_mul]

lemma transpose_mem {A : Matrix (Fin n) (Fin n) (ZMod p)} (h : A ∈ generated n p) :
    Aᵀ ∈ generated n p := by
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact Submonoid.subset_closure (Set.mem_insert_of_mem _ rfl)
    · rw [Set.mem_singleton_iff.mp h, transpose_transpose]
      exact pascal_mem
  | one => rw [transpose_one]; exact (generated n p).one_mem
  | mul x y _ _ hx hy => rw [transpose_mul]; exact (generated n p).mul_mem hy hx

variable [Fact p.Prime]

lemma inv_power {A : Matrix (Fin n) (Fin n) (ZMod p)} (h : A ∈ generated n p) :
    ∃ l : ℕ, A ^ l = A⁻¹ := by
  have hd : IsUnit A.det := (det_of_mem h).symm ▸ isUnit_one
  let u := (A.isUnit_iff_isUnit_det.mpr hd).unit
  obtain ⟨k, hk, he⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he' : A ^ (l + 1) = 1 := by
    simpa [u] using congrArg Units.val he
  have eq : A ^ l = A⁻¹ := by
    rw [← Matrix.mul_nonsing_inv_cancel_right A (A ^ l) hd, ← pow_succ, he', one_mul]
  exact ⟨l, eq⟩

lemma inv_mem {A : Matrix (Fin n) (Fin n) (ZMod p)} (h : A ∈ generated n p) :
    A⁻¹ ∈ generated n p := by
  obtain ⟨l, eq⟩ := inv_power h
  rw [← eq]
  exact (generated n p).pow_mem h l

section Elementary

variable {ι K : Type} [DecidableEq ι] [Fintype ι] [Field K]
variable {S : Submonoid (Matrix ι ι K)}
variable (ht : ∀ i j : ι, i ≠ j → ∀ a : K, transvection i j a ∈ S)
lemma pair_mem (i j : ι)
    (hij : i ≠ j) (hij' : ∀ a : K, transvection i j a ∈ S)
    (hji' : ∀ a : K, transvection j i a ∈ S) (a : K) (ha : a ≠ 0) :
    diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) ∈ S := by
  let B := transvection i j (a - 1) * transvection j i 1 *
    transvection i j (a⁻¹ - 1) * transvection j i (-a)
  have hB : B ∈ S := S.mul_mem (S.mul_mem (S.mul_mem (hij' _) (hji' _))
    (hij' _)) (hji' _)
  suffices B = diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) by
    exact this ▸ hB
  ext x y
  dsimp [B]
  by_cases hy : y = i
  · subst y
    rw [mul_transvection_apply_same, mul_transvection_apply_of_ne _ _ _ _ hij,
      mul_transvection_apply_same, mul_transvection_apply_same,
      mul_transvection_apply_of_ne _ _ _ _ hij.symm, mul_transvection_apply_same]
    by_cases hx : x = i <;> by_cases h : x = j <;>
      simp [transvection, single_apply, one_apply, hx, h, hij, hij.symm, ha] <;>
      try split_ifs <;> grind
    all_goals
      field_simp; ring
  by_cases hy' : y = j
  · subst y
    rw [mul_transvection_apply_of_ne _ _ _ _ hy, mul_transvection_apply_same,
      mul_transvection_apply_of_ne _ _ _ _ hy, mul_transvection_apply_same]
    by_cases hx : x = i <;> by_cases h : x = j <;>
      simp [transvection, single_apply, one_apply, hx, h, hij, hij.symm] <;>
      try split_ifs <;> grind
    all_goals
      field_simp; ring
  rw [mul_transvection_apply_of_ne _ _ _ _ hy, mul_transvection_apply_of_ne _ _ _ _ hy',
    mul_transvection_apply_of_ne _ _ _ _ hy]
  simp [transvection, one_apply, diagonal_apply, Ne.symm hy']
  split_ifs <;> grind

include ht

lemma diag_mem (j : ι) (d : ι → K) (hd : ∏ i, d i = 1) : diagonal d ∈ S := by
  suffices ∀ s : Finset ι, ∀ f : ι → K, (∏ i, f i) = 1 →
      (∀ i, i ≠ j → i ∉ s → f i = 1) → diagonal f ∈ S by
    exact this Finset.univ d hd (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf hs
    have hj : f j = 1 := by
      rwa [Finset.prod_eq_single j (fun i _ hi => hs i hi (by simp)) (by simp)] at hf
    have h : f = fun _ => 1 := funext fun i => by
      by_cases h : i = j
      · exact h.symm ▸ hj
      exact hs i h (by simp)
    rw [h, diagonal_one]
    exact S.one_mem
  | @insert i s hi ih =>
    intro f hf hs
    by_cases hij : i = j
    · apply ih f hf
      exact fun k hk h => hs k hk (by simp [hij, hk, h])
    have hfi : f i ≠ 0 := by
      intro h
      have := Finset.prod_eq_zero (Finset.mem_univ i) h
      exact one_ne_zero (hf.symm.trans this)
    let e := fun k => if k = i then f i else if k = j then (f i)⁻¹ else 1
    have he : diagonal e ∈ S := pair_mem i j hij (ht i j hij) (ht j i (Ne.symm hij)) _ hfi
    have he1 : ∏ k, e k = 1 := by
      rw [← Finset.mul_prod_erase _ e (Finset.mem_univ i),
        Finset.prod_eq_single j]
      · simp [e, Ne.symm hij, hfi]
      · intro k hk h
        simp [e, h, (Finset.mem_erase.mp hk).1]
      · simp [Ne.symm hij]
    have hen : ∀ k, e k ≠ 0 := by
      intro k
      simp only [e]
      split_ifs <;> simp [hfi]
    have hg := ih (fun k => f k / e k) (by rw [Finset.prod_div_distrib, hf, he1, div_one])
      (by
        intro k hkj hks
        by_cases h : k = i
        · simp [h, e, hfi]
        simp [hs k hkj (by simp [h, hks]), e, h, hkj])
    have hm := S.mul_mem hg he
    rw [diagonal_mul_diagonal] at hm
    simpa [div_mul_cancel₀ _ (hen _)] using hm

lemma of_transvections (j : ι) (A : Matrix ι ι K) (hA : A.det = 1) : A ∈ S := by
  refine diagonal_transvection_induction (· ∈ S) A (fun d hd => ?_) ?_
    (fun _ _ => S.mul_mem)
  · apply diag_mem ht j
    rwa [det_diagonal, hA] at hd
  · rintro ⟨i, k, hik, a⟩
    exact ht i k hik a

end Elementary

variable [NeZero n]

def column (v : Fin n → ZMod p) :=
  (1 : Matrix (Fin n) (Fin n) (ZMod p)) + vecMulVec v (Pi.single 0 1)

lemma column_mul (v w : Fin n → ZMod p) (hw : w 0 = 0) :
    column v * column w = column (v + w) := by
  simp [column, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec,
    single_dotProduct, hw, add_vecMulVec, add_assoc]

lemma column_single (i : Fin n) (a : ZMod p) :
    column (Pi.single i a) = transvection i 0 a := by
  unfold column transvection
  congr 1
  ext x y
  by_cases hx : x = i <;> by_cases hy : y = 0 <;>
    simp [hx, hy, vecMulVec_apply, single_apply] <;> grind

def good (v : Fin n → ZMod p) := v 0 = 0 ∧ column v ∈ generated n p

lemma good_zero : good (0 : Fin n → ZMod p) := by
  simp [good, column]

lemma good_add {v w : Fin n → ZMod p} (hv : good v) (hw : good w) : good (v + w) :=
  ⟨by simp [hv.1, hw.1], by rw [← column_mul v w hw.1]; exact (generated n p).mul_mem hv.2 hw.2⟩

lemma good_scale {v : Fin n → ZMod p} (hv : good v) (c : ZMod p) : good (c • v) := by
  have aux : ∀ k : ℕ, good ((k : ZMod p) • v) := by
    intro k
    induction k with
    | zero => simpa using (good_zero (n := n) (p := p))
    | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact good_add ih hv
  simpa using aux c.val

lemma good_sub {v w : Fin n → ZMod p} (hv : good v) (hw : good w) : good (v - w) := by
  simpa [sub_eq_add_neg] using good_add hv (good_scale hw (-1))

lemma row_fixed : (pascal n p).row 0 = Pi.single 0 1 := by
  ext j
  by_cases hj : j = 0
  · simp [hj, pascal]
  have hj' : 0 < j.val := Nat.pos_of_ne_zero (fun he => hj (Fin.ext he))
  simp [pascal, hj, Nat.choose_eq_zero_of_lt hj']

lemma good_step {v : Fin n → ZMod p} (hv : good v) : good ((pascal n p - 1) *ᵥ v) := by
  rw [sub_mulVec, one_mulVec]
  refine good_sub ⟨?_, ?_⟩ hv
  · change (pascal n p).row 0 ⬝ᵥ v = 0
    rw [row_fixed, single_dotProduct, hv.1, mul_zero]
  have h : pascal n p * column v = column (pascal n p *ᵥ v) * pascal n p := by
    simp only [column, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      mul_vecMulVec, vecMulVec_mul, single_one_vecMul, row_fixed]
  have hm := (generated n p).mul_mem ((generated n p).mul_mem pascal_mem hv.2)
    (inv_mem pascal_mem)
  rw [h, Matrix.mul_nonsing_inv_cancel_right _ _ (by rw [det_pascal]; exact isUnit_one)] at hm
  exact hm

omit [NeZero n] in
lemma step_entry {v : Fin n → ZMod p} {k : Fin n} (hz : ∀ i, i < k → v i = 0)
    (i : Fin n) (hi : i.val ≤ k.val + 1) :
    ((pascal n p - 1) *ᵥ v) i = (pascal n p - 1) i k * v k := by
  change (∑ j, (pascal n p - 1) i j * v j) = _
  refine Finset.sum_eq_single k ?_ (by simp)
  intro j _ hj
  rcases lt_or_gt_of_ne hj with h | h
  · rw [hz j h, mul_zero]
  have hij : i ≤ j := by omega
  rcases hij.eq_or_lt with rfl | hlt
  · simp [pascal]
  simp [pascal, one_apply, hlt.ne, Nat.choose_eq_zero_of_lt (Fin.lt_def.mp hlt)]

lemma exists_pivot (hnp : n < p) {v : Fin n → ZMod p} (hv : good v)
    (a : Fin n) (ha : 0 < a.val) (hva : v a ≠ 0) (hvz : ∀ i, i < a → v i = 0)
    (k : Fin n) (hk : a.val ≤ k.val) :
    ∃ w : Fin n → ZMod p, good w ∧ w k ≠ 0 ∧ ∀ i, i < k → w i = 0 := by
  obtain ⟨m, hm⟩ := k
  change a.val ≤ m at hk
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m + 1 = a.val
    · have he : (⟨m+1, hm⟩ : Fin n) = a := Fin.ext h
      rw [he]
      exact ⟨v, hv, hva, hvz⟩
    let j : Fin n := ⟨m, by omega⟩
    let k : Fin n := ⟨m+1, hm⟩
    obtain ⟨w, hw, hwj, hz⟩ := ih j.isLt (by omega)
    change ∀ i, i < j → w i = 0 at hz
    refine ⟨_, good_step hw, ?_, ?_⟩
    · rw [step_entry hz k (by simp [k, j])]
      have hkj : k ≠ j := by simp [j, k]
      have hc : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      apply mul_ne_zero _ hwj
      rw [Matrix.sub_apply, one_apply, if_neg hkj, sub_zero]
      change ((m + 1).choose m : ZMod p) ≠ 0
      rwa [Nat.choose_succ_self_right]
    · intro i hi
      change i < k at hi
      have hij : i ≤ j := by change i.val ≤ m; change i.val < m+1 at hi; omega
      rw [step_entry hz i (Nat.le_succ_of_le hij)]
      rcases hij.eq_or_lt with rfl | hlt
      · simp [pascal]
      simp [pascal, one_apply, hlt.ne, Nat.choose_eq_zero_of_lt (Fin.lt_def.mp hlt)]


lemma good_tail (hnp : n < p) {v : Fin n → ZMod p} (hv : good v)
    (a : Fin n) (ha : 0 < a.val) (hva : v a ≠ 0) (hvz : ∀ i, i < a → v i = 0)
    (w : Fin n → ZMod p) (hw : ∀ i, i < a → w i = 0) : good w := by
  suffices ∀ k : ℕ, ∀ u : Fin n → ZMod p, (∀ i, i < a → u i = 0) →
      (∀ i : Fin n, i.val < n - k → u i = 0) → good u by
    exact this n w hw (by simp)
  intro k
  induction k with
  | zero =>
    intro u _ hz
    have : u = 0 := funext fun i => hz i (by simp)
    rw [this]
    exact good_zero
  | succ k ih =>
    intro u hu hz
    by_cases hk : a.val ≤ n - (k + 1)
    · let j : Fin n := ⟨n - (k + 1), by omega⟩
      obtain ⟨b, hb, hbj, hbz⟩ := exists_pivot hnp hv a ha hva hvz j hk
      let c := u j / b j
      have hc := good_scale hb c
      have ht : good (u - c • b) := by
        refine ih _ ?_ ?_
        · intro i hi
          simp [hu i hi, hbz i (lt_of_lt_of_le hi (show a ≤ j from hk))]
        intro i hi
        have hij : i ≤ j := by change i.val ≤ n - (k+1); omega
        rcases hij.eq_or_lt with h | h
        · simp [h, c, div_mul_cancel₀ _ hbj]
        simp [hz i h, hbz i h]
      simpa using good_add ht hc
    apply ih u hu
    intro i hi
    exact hu i (by omega)

omit [NeZero n] in
lemma commutator {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (c : ZMod p) :
    transvection i j c * transvection j k 1 * transvection i j (-c) *
      transvection j k (-1) = transvection i k c := by
  have h : transvection i j c * transvection j k 1 =
      transvection i k c * transvection j k 1 * transvection i j c := by
    simp [transvection, Matrix.mul_add, Matrix.add_mul, hjk.symm, hik.symm]
    abel
  rw [h, Matrix.mul_assoc _ (transvection i j c), transvection_mul_transvection_same _ _ hij,
    add_neg_cancel, transvection_zero, Matrix.mul_one, Matrix.mul_assoc,
    transvection_mul_transvection_same _ _ hjk, add_neg_cancel, transvection_zero, Matrix.mul_one]

theorem generation_of_good (hnp : n < p) {v : Fin n → ZMod p} (hv : good v)
    (a : Fin n) (ha : a.val = 1) (hva : v a ≠ 0)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (hA : A.det = 1) : A ∈ generated n p := by
  have low (i : Fin n) (hi : i ≠ 0) (c : ZMod p) : transvection i 0 c ∈ generated n p := by
    rw [← column_single]
    have hz (u : Fin n → ZMod p) (hu : u 0 = 0) : ∀ k, k < a → u k = 0 := by
      intro k hk
      have : k = 0 := Fin.ext (by change k.val = 0; omega)
      rwa [this]
    exact (good_tail hnp hv a (by omega) hva (hz v hv.1) _ (hz _ (by simp [hi.symm]))).2
  have up (i : Fin n) (hi : i ≠ 0) (c : ZMod p) : transvection 0 i c ∈ generated n p := by
    simpa [transvection] using transpose_mem (low i hi c)
  refine of_transvections ?_ 0 A hA
  intro i j hij c
  by_cases hi : i = 0
  · subst i
    exact up j hij.symm c
  by_cases hj : j = 0
  · subst j
    exact low i hi c
  rw [← commutator hi (Ne.symm hj) hij c]
  exact (generated n p).mul_mem ((generated n p).mul_mem
    ((generated n p).mul_mem (low i hi _) (up j hj _)) (low i hi _)) (up j hj _)

lemma generation_of_first (hnp : n < p) (a : Fin n) (ha : a.val = 1)
    (h : transvection a 0 (1 : ZMod p) ∈ generated n p)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) : A.det = 1 ↔ A ∈ generated n p := by
  have hne : a ≠ 0 := by intro he; simp [he] at ha
  have hv : good (Pi.single a (1 : ZMod p)) :=
    ⟨by simp [hne.symm], by rw [column_single]; exact h⟩
  exact ⟨generation_of_good hnp hv a ha (by simp) A, det_of_mem⟩

theorem generation_two (hp : 2 < p) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    A.det = 1 ↔ A ∈ generated 2 p := by
  apply generation_of_first hp (1 : Fin 2) rfl
  have he : transvection (1 : Fin 2) 0 (1 : ZMod p) = pascal 2 p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [transvection, pascal, one_apply, single_apply, Nat.choose]
  rw [he]
  exact pascal_mem



def shift (n : ℕ) (t : ZMod p) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => (Nat.choose i j : ZMod p) * t ^ (i.val - j.val)

omit [NeZero n] in
lemma shift_zero : shift n (0 : ZMod p) = 1 := by
  ext i j
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [shift, one_apply, Nat.choose_eq_zero_of_lt h, (Fin.lt_def.mpr h).ne]
  · have := Fin.ext h
    subst j
    simp [shift]
  simp [shift, one_apply, (Fin.lt_def.mpr h).ne', zero_pow (Nat.sub_pos_of_lt h).ne']

omit [NeZero n] in
lemma shift_mul (s t : ZMod p) : shift n s * shift n t = shift n (s + t) := by
  ext i j
  let f := fun k : ℕ => (i.val.choose k : ZMod p) * s ^ (i.val - k) *
    ((k.choose j.val : ZMod p) * t ^ (k - j.val))
  rw [Matrix.mul_apply]
  change (∑ k : Fin n, f k.val) = (i.val.choose j.val : ZMod p) * (s+t)^(i.val-j.val)
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h : i.val < j.val
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : i.val < k
    · simp [f, Nat.choose_eq_zero_of_lt hk]
    simp [f, Nat.choose_eq_zero_of_lt (show k < j.val by omega)]
  have he : (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range (i.val+1), f k := by
    symm
    apply Finset.sum_subset (Finset.range_mono (show i.val + 1 ≤ n by omega))
    intro k _ hk
    simp only [Finset.mem_range] at hk
    simp [f, Nat.choose_eq_zero_of_lt (show i.val < k by omega)]
  rw [he, show i.val + 1 = j.val + (i.val - j.val + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range j.val) (f := f) (fun k hk => by
      simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]), zero_add,
    add_comm s t, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [f]
  rw [Nat.add_sub_cancel_left, ← Nat.sub_sub]
  have hh := congrArg (fun u : ℕ => (u : ZMod p)) (Nat.choose_mul (n := i.val)
    (Nat.le_add_right j.val k))
  simp only [Nat.cast_mul, Nat.add_sub_cancel_left] at hh
  linear_combination (s ^ (i.val-j.val-k) * t ^ k) * hh

omit [NeZero n] in
lemma shift_mem (t : ZMod p) : shift n t ∈ generated n p := by
  have aux : ∀ k : ℕ, shift n (k : ZMod p) ∈ generated n p := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero, shift_zero]; exact (generated n p).one_mem
    | succ k ih =>
      have he : shift n (1 : ZMod p) = pascal n p := by ext; simp [shift, pascal]
      rw [Nat.cast_succ, ← shift_mul, he]
      exact (generated n p).mul_mem ih pascal_mem
  simpa using aux t.val

def bridge (l : Fin n) (v w : Fin n → ZMod p) :=
  (1 : Matrix (Fin n) (Fin n) (ZMod p)) + vecMulVec v (Pi.single 0 1) +
    vecMulVec (Pi.single l 1) w

def linked (l : Fin n) (v w : Fin n → ZMod p) :=
  v 0 = 0 ∧ w l = 0 ∧ ∃ c, bridge l v w + single l 0 c ∈ generated n p

variable {l : Fin n} {v w x y : Fin n → ZMod p}

lemma bridge_apply (i j : Fin n) :
    bridge l v w i j = (if i = j then 1 else 0) +
      (if j = 0 then v i else 0) + (if i = l then w j else 0) := by
  simp [bridge, vecMulVec_apply, Pi.single_apply, one_apply]

lemma corner_vec (c : ZMod p) :
    single l (0 : Fin n) c = vecMulVec (Pi.single l c) (Pi.single 0 1) := by
  have he := column_single l c
  exact (add_left_cancel he).symm

lemma linked_zero (l : Fin n) : linked l (0 : Fin n → ZMod p) 0 := by
  exact ⟨rfl, rfl, 0, by simp [bridge]⟩

lemma linked_add (hl : l ≠ 0) (h : linked l v w) (g : linked l x y) :
    linked l (v + x) (w + y) := by
  obtain ⟨hv, hw, a, ha⟩ := h
  obtain ⟨hx, hy, b, hb⟩ := g
  refine ⟨by simp [hv, hx], by simp [hw, hy], a+b+w ⬝ᵥ x, ?_⟩
  have hm := (generated n p).mul_mem ha hb
  suffices (bridge l v w + single l 0 a) * (bridge l x y + single l 0 b) =
      bridge l (v+x) (w+y) + single l 0 (a+b+w ⬝ᵥ x) by rwa [← this]
  have he : vecMulVec (Pi.single l (1 : ZMod p)) ((w ⬝ᵥ x) • (Pi.single 0 1 : Fin n → ZMod p)) =
      single l 0 (w ⬝ᵥ x) := by
    rw [corner_vec, vecMulVec_smul, ← smul_vecMulVec]
    congr 1
    ext i
    simp [Pi.single_apply]
  simp only [bridge, single_add, corner_vec, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, vecMulVec_mul_vecMulVec, single_dotProduct, dotProduct_single,
    Pi.single_eq_of_ne hl, hx, hw, zero_mul, mul_zero, zero_smul, vecMulVec_zero,
    add_vecMulVec, vecMulVec_add]
  rw [he, corner_vec]
  abel

lemma linked_scale (hl : l ≠ 0) (h : linked l v w) (c : ZMod p) :
    linked l (c • v) (c • w) := by
  have aux : ∀ k : ℕ, linked l ((k : ZMod p) • v) ((k : ZMod p) • w) := by
    intro k
    induction k with
    | zero => simpa using (linked_zero (p := p) l)
    | succ k ih => simp only [Nat.cast_succ, add_smul, one_smul]; exact linked_add hl ih h
  simpa using aux c.val



lemma linked_sum (hl : l ≠ 0) {α : Type} (s : Finset α) (u z : α → Fin n → ZMod p)
    (h : ∀ i, linked l (u i) (z i)) : linked l (∑ i ∈ s, u i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact linked_zero _
  | @insert a s hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs]; exact linked_add hl (h a) ih

lemma bridge_mem (hl : l ≠ 0) (hc : ∀ a : ZMod p, transvection l 0 a ∈ generated n p)
    (h : linked l v w) : bridge l v w ∈ generated n p := by
  obtain ⟨_, hw, c, ha⟩ := h
  have hm := (generated n p).mul_mem ha (hc (-c))
  suffices (bridge l v w + single l 0 c) * transvection l 0 (-c) = bridge l v w by
    rwa [← this]
  ext i j
  by_cases hj : j = 0
  · subst j
    rw [mul_transvection_apply_same]
    simp [bridge_apply, single_apply, hl.symm, hw]
    split_ifs <;> grind
  rw [mul_transvection_apply_of_ne _ _ _ _ hj]
  simp [Ne.symm hj]

def flipEnds (l : Fin n) (p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  diagonal fun i => if i = l then -1 else if i = 0 then -1 else 1

lemma flip_eq (hl : l ≠ 0) :
    flipEnds l p = 1 + (-2 : ZMod p) • vecMulVec (Pi.single 0 1) (Pi.single 0 1) +
      (-2 : ZMod p) • vecMulVec (Pi.single l 1) (Pi.single l 1) := by
  ext i j
  simp only [flipEnds, diagonal_apply, Matrix.add_apply, one_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> grind

lemma linked_curve (hl : l ≠ 0) (hlast : l.val + 1 = n)
    (hc : ∀ a : ZMod p, transvection l 0 a ∈ generated n p) (t : ZMod p) :
    linked l ((2 : ZMod p) • ((shift n t).col 0 - Pi.single 0 1))
      ((-2 : ZMod p) • ((shift n (-t)).row l - Pi.single l 1)) := by
  have hd : flipEnds l p ∈ generated n p := by
    have ht (a : ZMod p) : transvection 0 l a ∈ generated n p := by
      simpa [transvection] using transpose_mem (hc a)
    simpa [flipEnds] using pair_mem l 0 hl hc ht (-1) (by simp)
  let A := shift n t
  let B := shift n (-t)
  have hlc : A.col l = Pi.single l 1 := by
    ext i
    by_cases hi : i = l
    · simp [hi, A, shift]
    have hlt : i.val < l.val := by omega
    simp [A, shift, hi, Nat.choose_eq_zero_of_lt hlt]
  have hzr : B.row 0 = Pi.single 0 1 := by
    ext j
    by_cases hj : j = 0
    · simp [hj, B, shift]
    have hlt : 0 < j.val := Nat.pos_of_ne_zero (fun e => hj (Fin.ext e))
    simp [B, shift, hj, Nat.choose_eq_zero_of_lt hlt]
  have hab : A * B = 1 := by simp [A, B, shift_mul, shift_zero]
  have he : A * flipEnds l p * B =
      1 + (-2 : ZMod p) • vecMulVec (A.col 0) (Pi.single 0 1) +
        (-2 : ZMod p) • vecMulVec (Pi.single l 1) (B.row l) := by
    rw [flip_eq hl]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      mul_vecMulVec, mulVec_single_one, hlc, vecMulVec_mul, single_one_vecMul, hzr, hab]
  have ha : A 0 0 = 1 := by simp [A, shift]
  have hb : B l l = 1 := by simp [B, shift]
  refine ⟨by simp [shift], by simp [shift], 4 * B l 0, ?_⟩
  have hm := (generated n p).mul_mem ((generated n p).mul_mem
    ((generated n p).mul_mem (shift_mem t) hd) (shift_mem (-t))) hd
  suffices A * flipEnds l p * B * flipEnds l p =
      bridge l ((2 : ZMod p) • (A.col 0 - Pi.single 0 1))
        ((-2 : ZMod p) • (B.row l - Pi.single l 1)) + single l 0 (4 * B l 0) by
    rw [← this]
    exact hm
  rw [he]
  ext i j
  simp only [flipEnds, mul_diagonal, Matrix.add_apply, one_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.single_apply, smul_eq_mul, bridge_apply, Pi.smul_apply, Pi.sub_apply,
    single_apply, col_apply, row_apply]
  by_cases h : j = 0
  · subst j
    simp only [hl.symm, ↓reduceIte]
    split_ifs <;> grind
  by_cases h' : j = l
  · subst j
    simp [hl, hl.symm, hb]
    split_ifs <;> grind
  simp [h, h', Ne.symm h]



def weight (p d : ℕ) (t : (ZMod p)ˣ) : ZMod p := -(t : ZMod p) ^ (p - 1 - d)

lemma moment (d i : ℕ) (hd : d < p - 1) (hi : i < p - 1) :
    (∑ t : (ZMod p)ˣ, weight p d t * (t : ZMod p)^i) = if i = d then 1 else 0 := by
  simp only [weight, neg_mul, ← pow_add, Finset.sum_neg_distrib, FiniteField.sum_pow_units,
    ZMod.card]
  have he : p - 1 ∣ p - 1 - d + i ↔ i = d := by
    constructor
    · rintro ⟨k, hk⟩
      by_cases h : 2 ≤ k
      · have := Nat.mul_le_mul_left (p-1) h
        omega
      have : k = 1 := by
        by_contra h'
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      rw [this, mul_one] at hk
      omega
    · rintro rfl
      rw [Nat.sub_add_cancel (by omega)]
  simp [he]; split <;> simp

lemma moment_sub (d i : ℕ) (hd : d < p - 1) (hi : i < p - 1) (hd0 : d ≠ 0)
    (b c : ZMod p) :
    (∑ t : (ZMod p)ˣ, weight p d t * (b * (t : ZMod p) ^ i - c)) =
      if i = d then b else 0 := by
  have hz := moment (p := p) d 0 hd (by omega)
  simp [Ne.symm hd0] at hz
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  simp_rw [mul_left_comm (weight p d _) b, ← Finset.mul_sum, moment d i hd hi, mul_ite,
    mul_one, mul_zero]

def coeff (p : ℕ) (l j : Fin n) : ZMod p :=
  -(l.val.choose j.val : ZMod p) * (-1) ^ (l.val - j.val)

lemma linked_coeff (hl : l ≠ 0) (hlast : l.val + 1 = n) (hnp : n < p)
    (hc : ∀ a : ZMod p, transvection l 0 a ∈ generated n p)
    (i j : Fin n) (hij : i.val + j.val = l.val) (hi : i ≠ 0) :
    linked l (Pi.single i (1 : ZMod p)) (Pi.single j (coeff p l j)) := by
  have hd : i.val < p - 1 := by omega
  have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simpa using this
  let u := fun t : (ZMod p)ˣ => (shift n (t : ZMod p)).col 0 - Pi.single 0 1
  let z := fun t : (ZMod p)ˣ => (shift n (-(t : ZMod p))).row l - Pi.single l 1
  have h (t : (ZMod p)ˣ) : linked l (weight p i.val t • u t) (weight p i.val t • (-z t)) := by
    have hh := linked_scale hl (linked_curve hl hlast hc t) (2 : ZMod p)⁻¹
    rw [inv_smul_smul₀ h2, neg_smul, smul_neg, inv_smul_smul₀ h2] at hh
    exact linked_scale hl hh _
  have H := linked_sum hl Finset.univ _ _ h
  convert H using 1
  · ext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, u, Pi.sub_apply, col_apply, shift, of_apply,
      Fin.val_zero, Nat.sub_zero]
    rw [moment_sub i.val k.val hd (by omega) hi']
    simp [Pi.single_apply, Fin.ext_iff]
  · ext k
    rw [Finset.sum_apply]
    have hz (t : (ZMod p)ˣ) : (-z t) k =
        coeff p l k * (t : ZMod p) ^ (l.val-k.val) - (-((Pi.single l 1 : Fin n → ZMod p) k)) := by
      simp only [z, Pi.neg_apply, Pi.sub_apply, row_apply, shift, of_apply, coeff]
      rw [neg_pow]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, hz]
    have he : l.val - k.val = i.val ↔ k = j := by omega
    rw [moment_sub i.val (l.val-k.val) hd (by omega) hi']
    simp only [he, Pi.single_apply]
    split <;> grind



lemma bridge_sparse (l i j : Fin n) (a b : ZMod p) :
    bridge l (Pi.single i a) (Pi.single j b) = 1 + single i 0 a + single l j b := by
  unfold bridge
  have he : vecMulVec (Pi.single l 1) (Pi.single j b) = single l j b := by
    ext r s
    simp only [vecMulVec_apply, Pi.single_apply, single_apply]
    split_ifs <;> grind
  rw [he]
  exact congrArg (· + single l j b) (column_single i a)

lemma reflect_link (hl : l ≠ 0) (hc : ∀ a : ZMod p, transvection l 0 a ∈ generated n p)
    {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) (hil : i ≠ l) (hjl : j ≠ l)
    {a b : ZMod p} (h : linked l (Pi.single i a) (Pi.single j b)) :
    linked l (Pi.single j (-b)) (Pi.single i a) := by
  let W := transvection l 0 (1 : ZMod p) * transvection 0 l (-1) * transvection l 0 1
  have ht : transvection 0 l (-1 : ZMod p) ∈ generated n p := by
    simpa [transvection] using transpose_mem (hc (-1))
  have hw : W ∈ generated n p := (generated n p).mul_mem ((generated n p).mul_mem (hc _) ht) (hc _)
  have hh := (generated n p).mul_mem ((generated n p).mul_mem hw
    (transpose_mem (bridge_mem hl hc h))) (inv_mem hw)
  have he : W * (bridge l (Pi.single i a) (Pi.single j b))ᵀ =
      bridge l (Pi.single j (-b)) (Pi.single i a) * W := by
    rw [bridge_sparse, bridge_sparse]
    simp only [transpose_add, transpose_one, transpose_single, Matrix.mul_add, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_one]
    have h1 : W * single 0 i a = single l i a := by
      dsimp [W]
      simp [transvection, Matrix.mul_add, Matrix.add_mul, hl, hl.symm, ← Matrix.single_neg]
    have h2 : W * single j l b = single j l b := by
      simp [W, transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hj.symm, hjl.symm]
    have h3 : single j 0 (-b) * W = single j l b := by
      simp [W, transvection, Matrix.mul_add, Matrix.add_mul, hl.symm, ← Matrix.single_neg]
    have h4 : single l i a * W = single l i a := by
      simp [W, transvection, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hi, hil]
    rw [h1, h2, h3, h4, add_right_comm]
  rw [he, Matrix.mul_nonsing_inv_cancel_right _ _ (by rw [det_of_mem hw]; exact isUnit_one)] at hh
  exact ⟨by simp [hj.symm], by simp [hil.symm], 0, by simpa using hh⟩

omit [NeZero n] in
lemma single_scale (i : Fin n) (c a : ZMod p) :
    c • (Pi.single i a : Fin n → ZMod p) = Pi.single i (c*a) := by
  ext k
  simp [Pi.single_apply]

lemma split_link (hl : l ≠ 0) (hc : ∀ a : ZMod p, transvection l 0 a ∈ generated n p)
    {i j : Fin n} {a b : ZMod p}
    (h : linked l (Pi.single i 1) (Pi.single j a))
    (g : linked l (Pi.single i (-b)) (Pi.single j 1))
    (hne : 1 + a*b ≠ 0) : good (Pi.single i (1 : ZMod p)) := by
  have hh := linked_add hl h (linked_scale hl g (-a))
  rw [single_scale, single_scale, ← Pi.single_add, ← Pi.single_add, neg_mul_neg,
    mul_one, add_neg_cancel, Pi.single_zero] at hh
  have hh' := linked_scale hl hh (1+a*b)⁻¹
  rw [single_scale, inv_mul_cancel₀ hne, smul_zero] at hh'
  exact ⟨hh'.1, by simpa [bridge, column] using bridge_mem hl hc hh'⟩



def obstruction (p m d : ℕ) : ZMod p :=
  1 + (m.choose d : ZMod p)^2 * (-1)^m

lemma good_unobstructed (hl : l ≠ 0) (hlast : l.val + 1 = n) (hnp : n < p)
    (hc : ∀ a : ZMod p, transvection l 0 a ∈ generated n p)
    (i j : Fin n) (hij : i.val + j.val = l.val) (hi : i ≠ 0) (hj : j ≠ 0)
    (h : obstruction p l.val i.val ≠ 0) : good (Pi.single i (1 : ZMod p)) := by
  have hii : i.val ≠ 0 := fun H => hi (Fin.ext H)
  have hjj : j.val ≠ 0 := fun H => hj (Fin.ext H)
  have h1 := linked_coeff hl hlast hnp hc i j hij hi
  have h2 := linked_coeff hl hlast hnp hc j i (by omega) hj
  refine split_link hl hc h1 (reflect_link hl hc hj hi (by omega) (by omega) h2) ?_
  have he : coeff p l j * coeff p l i =
      (l.val.choose i.val : ZMod p)^2 * (-1)^l.val := by
    unfold coeff
    rw [← Nat.choose_symm_of_eq_add hij.symm, show l.val-j.val = i.val by omega,
      show l.val-i.val = j.val by omega]
    conv_rhs => rhs; rw [← hij, pow_add]
    ring
  rw [he]
  exact h

lemma obs_two (m : ℕ) (hm : 3 ≤ m) (hp : m+1 < p)
    (h : obstruction p m 1 = 0) : obstruction p m 2 ≠ 0 := by
  intro h'
  have cast_ne (k : ℕ) (h₀ : 0 < k) (h₁ : k < p) : (k : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt h₀ h₁
  by_cases hm3 : m = 3
  · subst m
    norm_num [obstruction, Nat.choose] at h
    have h8 : (8 : ZMod p) ≠ 0 := by
      have h2 : (2 : ZMod p) ≠ 0 := by simpa using cast_ne 2 (by omega) (by omega)
      rw [show (8 : ZMod p) = 2^3 by norm_num]
      exact pow_ne_zero _ h2
    exact h8 h
  have hprod := Nat.choose_mul (n := m) (k := 2) (s := 1) (by omega)
  simp only [show (2 : ℕ) - 1 = 1 by rfl, Nat.choose_one_right] at hprod
  have he := congrArg (fun r : ℕ => (r : ZMod p)) hprod
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] at he
  have ht : (m : ZMod p) - 3 ≠ 0 := by
    simpa [Nat.cast_sub (show 3 ≤ m from hm)] using cast_ne (m-3) (by omega) (by omega)
  have hs : (m : ZMod p) + 1 ≠ 0 := by simpa using cast_ne (m+1) (by omega) hp
  apply mul_ne_zero ht hs
  simp only [obstruction, Nat.choose_one_right] at h h'
  linear_combination
    ((m : ZMod p) - 1)^2 * h - 4 * h' +
    ((m.choose 2 : ZMod p) * 2 + (m : ZMod p) * ((m : ZMod p) - 1)) * (-1 : ZMod p)^m * he

lemma exceptional_generation (A : Matrix (Fin 3) (Fin 3) (ZMod 5)) :
    A.det = 1 ↔ A ∈ generated 3 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let X := pascal 3 5
  let Y := Xᵀ
  have hx : X ∈ generated 3 5 := pascal_mem
  have hy : Y ∈ generated 3 5 := transpose_mem hx
  apply generation_of_first (by decide) (1 : Fin 3) rfl
  have he : X * Y * X * X * Y * X * Y * Y * X * Y * X * X * Y * X =
      transvection (1 : Fin 3) 0 (1 : ZMod 5) := by
    unfold Y X
    decide +kernel
  rw [← he]
  repeat' first | apply (generated 3 5).mul_mem | exact hx | exact hy



lemma corner_coefficients (hl : l ≠ 0) (hc : transvection l 0 (1 : ZMod p) ∈ generated n p)
    (c : ZMod p) : transvection l 0 c ∈ generated n p := by
  have h : good (Pi.single l (1 : ZMod p)) :=
    ⟨by simp [hl.symm], by rw [column_single]; exact hc⟩
  have hg := (good_scale h c).2
  rwa [single_scale, mul_one, column_single] at hg

theorem generation_of_corner (hn : 2 ≤ n) (hnp : n < p)
    (hlast : l.val + 1 = n) (hc : transvection l 0 (1 : ZMod p) ∈ generated n p)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) : A.det = 1 ↔ A ∈ generated n p := by
  by_cases hn2 : n = 2
  · subst n
    exact generation_two hnp A
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨l.val - 1, by omega⟩
  have ha : a.val = 1 := rfl
  have hb : b.val = l.val-1 := rfl
  have hz : (0 : Fin n).val = 0 := rfl
  have hl : l ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hh := corner_coefficients hl hc
  by_cases ho : obstruction p l.val 1 = 0
  · by_cases hm : l.val = 2
    · have h5 : ((5 : ℕ) : ZMod p) = 0 := by
        rw [hm] at ho
        norm_num [obstruction, Nat.choose] at ho
        norm_num
        linear_combination ho
      have hp5 : p = 5 := by
        rw [CharP.cast_eq_zero_iff (ZMod p) p] at h5
        exact ((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd p h5).resolve_left
          (by omega)
      have hn3 : n = 3 := by omega
      subst n p
      exact exceptional_generation A
    have hobs := obs_two l.val (by omega) (by omega : l.val + 1 < p) ho
    let i : Fin n := ⟨2, by omega⟩
    let j : Fin n := ⟨l.val-2, by omega⟩
    have hi : i.val = 2 := rfl
    have hj : j.val = l.val-2 := rfl
    have hg := good_unobstructed hl hlast hnp hh i j (by omega) (by omega) (by omega) hobs
    have hgb : good (Pi.single b (1 : ZMod p)) := by
      refine good_tail hnp hg i (by omega) (by simp) ?_ _ ?_
      · intro k hk
        simp [hk.ne]
      intro k hk
      have : k ≠ b := by omega
      simp [this]
    have hb' : linked l (Pi.single b (1 : ZMod p)) (Pi.single a 0) :=
      ⟨hgb.1, by simp, 0, by simpa [bridge, column] using hgb.2⟩
    have hab := linked_coeff hl hlast hnp hh a b (by omega) ha0
    have hg' := split_link hl hh hab
      (reflect_link hl hh hb0 ha0 (by omega) (by omega) hb') (by simp)
    exact ⟨generation_of_good hnp hg' a ha (by simp) A, det_of_mem⟩
  have hg := good_unobstructed hl hlast hnp hh a b (by omega) ha0 hb0 ho
  exact ⟨generation_of_good hnp hg a ha (by simp) A, det_of_mem⟩



end PascalGeneration

namespace PascalGeneration

variable {n p k r : ℕ} [Fact p.Prime]
variable {A B : Matrix (Fin n) (Fin n) (ZMod p)}

def gap (r : ℕ) (X : Matrix (Fin n) (Fin n) (ZMod p)) :=
  ∀ i j, i.val < j.val + r → X i j = 0

lemma gap.weaken (h : gap k A) (hr : r ≤ k) : gap r A :=
  fun i j hi => h i j (by omega)

lemma gap.add (h : gap k A) (g : gap k B) : gap k (A+B) := by
  intro i j hij
  rw [Matrix.add_apply, h i j hij, g i j hij, zero_add]

lemma gap.sub (h : gap k A) (g : gap k B) : gap k (A-B) := by
  intro i j hij
  rw [Matrix.sub_apply, h i j hij, g i j hij, sub_zero]

lemma gap.mul (h : gap k A) (g : gap r B) : gap (k+r) (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hi : i.val < t.val + k
  · rw [h i t hi, zero_mul]
  rw [g t j (by omega), mul_zero]

lemma gap.leading (h : gap k A) (g : gap r B) (i t j : Fin n)
    (hi : i.val = t.val + k) (hj : t.val = j.val + r) :
    (A * B) i j = A i t * B t j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single t ?_ (by simp)
  intro l _ hl
  rcases lt_or_gt_of_ne hl with ht | ht
  · rw [g l j (by omega), mul_zero]
  rw [h i l (by omega), zero_mul]

lemma gap_one : gap 0 (1 : Matrix (Fin n) (Fin n) (ZMod p)) := by
  intro i j hij
  exact Matrix.one_apply_ne (by omega)

lemma gap.lower (h : gap k (A-1)) : gap 0 A := by
  simpa using (h.weaken (Nat.zero_le k)).add gap_one

lemma gap.inv (h : gap 0 A) (ha : A ∈ generated n p) : gap 0 A⁻¹ := by
  obtain ⟨m, hm⟩ := inv_power ha
  rw [← hm]
  clear hm
  induction m with
  | zero => rw [pow_zero]; exact gap_one
  | succ m ih => rw [pow_succ]; exact ih.mul h

lemma gap_pascal : gap 1 (pascal n p - 1) := by
  intro i j hij
  by_cases h : i = j
  · simp [h, pascal]
  simp [pascal, one_apply, h, Nat.choose_eq_zero_of_lt (show i.val < j.val by omega)]

structure Deepest (n p k : ℕ) [Fact p.Prime] : Prop where
  pos : 0 < k
  lt : k < n
  witness : ∃ A ∈ generated n p, A ≠ 1 ∧ gap k (A-1)
  stop : ∀ B ∈ generated n p, gap (k+1) (B-1) → B = 1

lemma deepest_exists (hn : 2 ≤ n) (p : ℕ) [Fact p.Prime] : ∃ k, Deepest n p k := by
  classical
  let F := fun k => ∃ A ∈ generated n p, A ≠ 1 ∧ gap k (A-1)
  have hf : F 1 := by
    refine ⟨pascal n p, pascal_mem, ?_, gap_pascal⟩
    let i : Fin n := ⟨1, by omega⟩
    let j : Fin n := ⟨0, by omega⟩
    intro h
    have := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod p) => A i j) h
    simp [pascal, one_apply, i, j] at this
  let m := Nat.findGreatest F n
  have hw : F m := Nat.findGreatest_spec (by omega : 1 ≤ n) hf
  have hlt : m < n := by
    obtain ⟨X, _, hx, hg⟩ := hw
    by_contra H
    apply hx
    apply sub_eq_zero.mp
    ext i j
    exact hg i j (by omega)
  refine ⟨m, Nat.le_findGreatest (by omega : 1 ≤ n) hf, hlt, hw, ?_⟩
  intro X hx hg
  by_contra he
  exact Nat.findGreatest_is_greatest (P := F) (n := n) (Nat.lt_succ_self m)
    (by omega) ⟨X, hx, he, hg⟩

lemma Deepest.equal (d : Deepest n p k) (ha : A ∈ generated n p)
    (hb : B ∈ generated n p) (gb : gap 0 B) (h : gap (k+1) (A-B)) : A = B := by
  have he := d.stop _ ((generated n p).mul_mem ha (inv_mem hb))
  have hd : IsUnit B.det := by rw [det_of_mem hb]; exact isUnit_one
  have hg := h.mul (gb.inv hb)
  rw [Matrix.sub_mul, Matrix.mul_nonsing_inv B hd] at hg
  have := congrArg (· * B) (he hg)
  rwa [Matrix.nonsing_inv_mul_cancel_right _ _ hd, one_mul] at this

lemma Deepest.commutes (d : Deepest n p k) (ha : A ∈ generated n p)
    (ga : gap k (A-1)) (hb : B ∈ generated n p) (gb : gap 1 (B-1)) : A*B = B*A := by
  apply d.equal ((generated n p).mul_mem ha hb) ((generated n p).mul_mem hb ha)
    (gb.lower.mul ga.lower)
  have he : A * B - B * A = (A-1) * (B-1) - (B-1) * (A-1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [he]
  exact (ga.mul gb).sub ((gb.mul ga).weaken (by omega))

variable [NeZero n]

lemma Deepest.first (d : Deepest n p k) (hnp : n < p) (ha : A ∈ generated n p)
    (ga : gap k (A-1)) (a : Fin n) (hak : a.val = k)
    (h : (A-1) a 0 = 0) : A = 1 := by
  have he : (A-1) * (pascal n p-1) = (pascal n p-1) * (A-1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      d.commutes ha ga pascal_mem gap_pascal]
    abel
  have hlead (j : Fin n) : ∀ i : Fin n, i.val = j.val + k → (A-1) i j = 0 := by
    obtain ⟨m, hm⟩ := j
    induction m with
    | zero =>
      intro i hi
      change i.val = 0 + k at hi
      have hia : i = a := Fin.ext (by omega)
      rw [hia]
      exact h
    | succ m ih =>
      intro i hi
      change i.val = m+1+k at hi
      let u : Fin n := ⟨m, by omega⟩
      let t : Fin n := ⟨m+k, by omega⟩
      let j : Fin n := ⟨m+1, hm⟩
      have he' := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod p) => M i u) he
      change ((A-1)*(pascal n p-1)) i u = ((pascal n p-1)*(A-1)) i u at he'
      rw [ga.leading gap_pascal i j u hi rfl,
        gap_pascal.leading ga i t u (by change i.val = m+k+1; omega) rfl,
        ih u.isLt t rfl, mul_zero] at he'
      apply (mul_eq_zero.mp he').resolve_right
      rw [Matrix.sub_apply, one_apply, if_neg (show j ≠ u by simp [j, u]), sub_zero]
      change ((m+1).choose m : ZMod p) ≠ 0
      rw [Nat.choose_succ_self_right, Ne, CharP.cast_eq_zero_iff (ZMod p) p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply d.stop A ha
  intro i j hij
  rcases lt_or_eq_of_le (show i.val ≤ j.val + k by omega) with hlt | heq
  · exact ga i j hlt
  exact hlead j i heq



lemma Deepest.product (d : Deepest n p k) (ga : gap k (A-1)) (gb : gap k (B-1))
    (a : Fin n) (hak : a.val = k) :
    gap k (A*B-1) ∧ (A*B-1) a 0 = (A-1) a 0 + (B-1) a 0 := by
  have h : gap (k+k) ((A-1)*(B-1)) := ga.mul gb
  have he : A*B-1 = (A-1)*(B-1) + ((A-1)+(B-1)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [he]
  refine ⟨(h.weaken (by omega)).add (ga.add gb), ?_⟩
  have := d.pos
  rw [Matrix.add_apply, h a 0 (by omega), zero_add, Matrix.add_apply]

lemma Deepest.unique (d : Deepest n p k) (hnp : n < p) (ha : A ∈ generated n p)
    (hb : B ∈ generated n p) (ga : gap k (A-1)) (gb : gap k (B-1))
    (a : Fin n) (hak : a.val = k) (h : (A-1) a 0 = (B-1) a 0) : A = B := by
  have hd : IsUnit B.det := by rw [det_of_mem hb]; exact isUnit_one
  have gi : gap k (B⁻¹-1) := by
    have he : B⁻¹-1 = (1-B)*B⁻¹ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_nonsing_inv B hd]
    rw [he, ← neg_sub]
    have hg : gap k (-(B-1)) := by
      intro i j hij
      rw [Matrix.neg_apply, gb i j hij, neg_zero]
    exact hg.mul (gb.lower.inv hb)
  have hh := (d.product ga gi a hak)
  have he := (d.product gb gi a hak).2
  rw [Matrix.mul_nonsing_inv B hd, sub_self, Matrix.zero_apply] at he
  have hu := d.first hnp ((generated n p).mul_mem ha (inv_mem hb)) hh.1 a hak
    (hh.2.trans (by rw [h, ← he]))
  have := congrArg (· * B) hu
  rwa [Matrix.nonsing_inv_mul_cancel_right _ _ hd, one_mul] at this

lemma Deepest.parameter (d : Deepest n p k) (hnp : n < p)
    (a : Fin n) (hak : a.val = k) (t : ZMod p) :
    ∃! A : Matrix (Fin n) (Fin n) (ZMod p),
      A ∈ generated n p ∧ gap k (A-1) ∧ (A-1) a 0 = t := by
  obtain ⟨M, hm, hne, hg⟩ := d.witness
  have hn : (M-1) a 0 ≠ 0 := fun h => hne (d.first hnp hm hg a hak h)
  let s := t / (M-1) a 0
  have hp (m : ℕ) : gap k (M^m-1) ∧ (M^m-1) a 0 = (m : ZMod p) * (M-1) a 0 := by
    induction m with
    | zero => simp [gap]
    | succ m ih =>
      rw [pow_succ]
      have h := d.product ih.1 hg a hak
      exact ⟨h.1, by rw [h.2, ih.2, Nat.cast_succ, add_mul, one_mul]⟩
  have he : (M^s.val-1) a 0 = t := by
    rw [(hp s.val).2, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hn]
  have hmem := (generated n p).pow_mem hm s.val
  refine ⟨_, ⟨hmem, (hp s.val).1, he⟩, ?_⟩
  rintro X ⟨hx, gx, ex⟩
  exact d.unique hnp hx hmem gx (hp s.val).1 a hak (ex.trans he.symm)

lemma Deepest.corner (d : Deepest n p k) (hnp : n < p) (hk : k+1 = n)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    A.det = 1 ↔ A ∈ generated n p := by
  let a : Fin n := ⟨k, d.lt⟩
  have ha : a.val = k := rfl
  have := d.pos
  apply generation_of_corner (by omega) hnp (l := a) hk
  obtain ⟨M, ⟨hm, hg, he⟩, _⟩ := d.parameter hnp a ha 1
  have heq : M - 1 = single a 0 1 := by
    ext i j
    by_cases h : i = a ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := h
      simpa using he
    rw [single_apply, if_neg (show ¬(a = i ∧ 0 = j) by grind)]
    have h0 : (0 : Fin n).val = 0 := rfl
    exact hg i j (by omega)
  rw [transvection, add_comm, ← sub_eq_iff_eq_add.mp heq]
  exact hm



end PascalGeneration

namespace PascalGeneration

variable {n p k : ℕ} [Fact p.Prime]

/-- Product of the two adjacent raising and lowering coefficients on a chain. -/
def chainWeight (n k i : ℕ) := (i / k + 1) * ((n-1-i) / k)

def MatchesChains (n p k : ℕ) : Prop :=
  ∀ i : ℕ, i+k+1 < n →
    (chainWeight n k (i+1) : ZMod p) * ((i : ZMod p)+1)^2 =
      (chainWeight n k i : ZMod p) * ((i : ZMod p)+k+1)^2

lemma cast_nonzero {m : ℕ} (h : 0 < m) (hp : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
  exact Nat.not_dvd_of_pos_of_lt h hp

lemma mismatch (hk : 2 ≤ k) (hn : k+1 < n) (hp : n < p) :
    ¬ MatchesChains n p k := by
  intro h
  have hk0 : 0 < k := by omega
  have hkp := cast_nonzero hk0 (show k < p by omega)
  have hq (m : ℕ) (hm : k ≤ m) (hm' : m < p) : (↑(m / k) : ZMod p) ≠ 0 :=
    cast_nonzero (by exact (Nat.le_div_iff_mul_le hk0).mpr (by simpa)) (by
      exact lt_of_le_of_lt (Nat.div_le_self m k) hm')
  have he : (n-1)/k ≠ (n-2)/k := by
    intro he
    have hh := h 0 (by omega)
    have h1 : 1 / k = 0 := Nat.div_eq_of_lt hk
    simp only [chainWeight, Nat.zero_div, h1, Nat.sub_zero,
      show n-1-1 = n-2 by omega, ← he, one_mul, Nat.cast_zero, zero_add, one_pow, mul_one] at hh
    have h2 : (k : ZMod p)+2 ≠ 0 := by
      simpa using cast_nonzero (show 0 < k+2 by omega) (show k+2 < p by omega)
    apply mul_ne_zero (hq (n-1) (by omega) (by omega)) (mul_ne_zero hkp h2)
    linear_combination -hh
  have hd : (n-1)/k * k = n-1 := by
    have hlo := Nat.div_mul_le_self (n-1) k
    by_contra hne
    have hle : (n-1)/k ≤ (n-2)/k := (Nat.le_div_iff_mul_le hk0).mpr (by omega)
    exact he (le_antisymm hle (Nat.div_le_div_right (by omega)))
  have hbig : 2*k ≤ n-1 := by
    have hlt : (n-1)/k ≥ 2 := by
      by_contra hh
      have hle := Nat.mul_le_mul_right k (show (n-1)/k ≤ 1 by omega)
      omega
    exact (Nat.le_div_iff_mul_le hk0).mp hlt
  have hdiv : (n-3)/k = (n-2)/k := by
    have h1 := Nat.div_mul_le_self (n-2) k
    have h2 := Nat.div_le_div_right (c := k) (show n-2 ≤ n-1 by omega)
    have h3 := Nat.mul_le_mul_right k (show (n-2)/k + 1 ≤ (n-1)/k by omega)
    rw [Nat.add_mul, one_mul, hd] at h3
    exact le_antisymm (Nat.div_le_div_right (by omega)) ((Nat.le_div_iff_mul_le hk0).mpr (by omega))
  have haux := h 1 (by omega)
  have h1 : 1 / k = 0 := Nat.div_eq_of_lt hk
  simp only [chainWeight, h1, show (1:ℕ)+1 = 2 by rfl, show n-1-1=n-2 by omega,
    show n-1-2=n-3 by omega, hdiv, Nat.zero_add, one_mul, Nat.cast_one] at haux
  have hnz := hq (n-2) (by omega) (by omega)
  by_cases h2 : k = 2
  · have hd2 : 2 / k = 1 := by subst k; decide
    rw [hd2] at haux
    have hh : (8 : ZMod p) ≠ 0 := by
      have ht : (2 : ZMod p) ≠ 0 := by simpa [h2] using hkp
      rw [show (8 : ZMod p) = 2^3 by norm_num]
      exact pow_ne_zero _ ht
    rw [h2] at haux hnz
    push_cast at haux
    apply mul_ne_zero hnz hh
    linear_combination -haux
  rw [Nat.div_eq_of_lt (show 2 < k by omega), Nat.zero_add, one_mul] at haux
  have h4 : (k : ZMod p)+4 ≠ 0 := by
    simpa using cast_nonzero (show 0 < k+4 by omega) (show k+4 < p by omega)
  apply mul_ne_zero hnz (mul_ne_zero hkp h4)
  linear_combination -haux



section Transfer
variable {α ι : Type} [Fintype α]

/-- An invariant scalar function sums to its value at the unique fixed point. -/
lemma orbit_sum (σ : α → α) (a : α) (hp : σ^[p] = id)
    (ha : σ a = a) (hf : ∀ x, σ x = x → x = a)
    (f : α → ZMod p) (h : ∀ x, f (σ x) = f x) :
    ∑ x, f x = f a := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ f (fun y => y)]
  let s := fun y => Finset.univ.filter (fun x => f x = y)
  have aux (y : ZMod p) :
      ((s y).card : ZMod p) = if y = f a then 1 else 0 := by
    let g : Function.End ↥(s y) := fun x => ⟨σ x, by
      obtain ⟨_, hx⟩ := Finset.mem_filter.mp x.property
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h x).trans hx⟩⟩
    have hs : Function.Semiconj (Subtype.val : ↥(s y) → α) g σ := fun x => rfl
    have hg : g ^ (p^1) = 1 := by
      rw [pow_one]
      funext x
      apply Subtype.ext
      exact (hs.iterate_right p x).trans (by rw [hp]; rfl)
    have hd := Equiv.Perm.card_fixedPoints_modEq hg
    rw [← ZMod.natCast_eq_natCast_iff, Fintype.card_coe] at hd
    rw [hd]
    have hu (x : Function.fixedPoints g) : (x.val : α) = a :=
      hf x.val (congrArg Subtype.val x.property)
    split
    next hy =>
      have hx : a ∈ s y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.symm⟩
      let b : Function.fixedPoints g := ⟨⟨a, hx⟩, Subtype.ext ha⟩
      let : Unique (Function.fixedPoints g) :=
        ⟨⟨b⟩, fun x => Subtype.ext (Subtype.ext (hu x))⟩
      simp
    next hy =>
      have : IsEmpty (Function.fixedPoints g) := ⟨fun x => hy (by
        rw [← hu x]
        exact (Finset.mem_filter.mp x.val.property).2.symm)⟩
      simp
  change ∑ y, ∑ _x ∈ s y, y = f a
  simp_rw [Finset.sum_const, nsmul_eq_mul, aux]
  simp

variable [Fintype ι] [DecidableEq ι]

/-- The sum of conjugates of a rank-three projection cannot be scalar
in dimension $n^2 - 1$ when $2 < n \le p-3$ and only one conjugate is fixed. -/
lemma projection_obstruction (hn : 3 ≤ n) (hnp : n + 3 ≤ p)
    (hd : Fintype.card ι = n^2-1)
    (σ : α → α) (a : α) (hp : σ^[p] = id) (ha : σ a = a)
    (hf : ∀ x, σ x = x → x = a)
    (T : α → Matrix ι ι (ZMod p))
    (hr : ∀ x, (T x).trace = 3)
    (he : T a * T a = T a)
    (ht : ∀ x, (T (σ x) * T a).trace = (T x * T a).trace)
    (c : ZMod p) (hc : ∑ x, T x = c • 1) : False := by
  have h1 := orbit_sum σ a hp ha hf (fun x => (T x).trace) (fun x => by rw [hr, hr])
  have h2 := orbit_sum σ a hp ha hf (fun x => (T x * T a).trace) ht
  rw [← Matrix.trace_sum, hc, trace_smul, trace_one, hr, hd] at h1
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hc, Matrix.smul_mul, Matrix.one_mul, trace_smul,
    he, hr, smul_eq_mul] at h2
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using cast_nonzero (show 0 < 3 by omega) (show 3 < p by omega)
  have hce : c = 1 := mul_right_cancel₀ h3 (by rw [h2, one_mul])
  rw [hce, one_smul, Nat.cast_sub (by nlinarith : 1 ≤ n^2), Nat.cast_pow, Nat.cast_one] at h1
  have hl : (n : ZMod p)-2 ≠ 0 := by
    simpa [Nat.cast_sub (show 2 ≤ n by omega)] using
      cast_nonzero (show 0 < n-2 by omega) (show n-2 < p by omega)
  have hu : (n : ZMod p)+2 ≠ 0 := by
    simpa using cast_nonzero (show 0 < n+2 by omega) (show n+2 < p by omega)
  apply mul_ne_zero hl hu
  linear_combination h1

end Transfer



/-- The nontrivial orbits contribute zero for functions of degree below $p-1$
in the translation parameter. -/
lemma polynomial_orbit_sum {α : Type} [Fintype α] [AddAction (ZMod p) α]
    (a : α) (ha : ∀ t : ZMod p, t +ᵥ a = a)
    (hfree : ∀ x : α, x ≠ a → Function.Injective (fun t : ZMod p => t +ᵥ x))
    (f : α → ZMod p)
    (hpoly : ∀ x : α, x ≠ a → ∃ c : ℕ → ZMod p, ∀ t : ZMod p,
      f (t +ᵥ x) = ∑ i ∈ Finset.range (p-1), c i * t ^ i) :
    ∑ x, f x = f a := by
  classical
  have aux (s : Finset α) (hs : a ∈ s)
      (hstab : ∀ x ∈ s, ∀ t : ZMod p, t +ᵥ x ∈ s) : ∑ x ∈ s, f x = f a := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases h : ∀ x ∈ s, x = a
      · rw [show s = {a} by ext x; simp; exact ⟨h x, by rintro rfl; exact hs⟩,
          Finset.sum_singleton]
      push Not at h
      obtain ⟨x, hx, hxa⟩ := h
      let O := Finset.univ.image (fun t : ZMod p => t +ᵥ x)
      have hsub : O ⊆ s := by
        intro y hy
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
        exact hstab x hx t
      have ha' : a ∉ O := by
        intro h
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
        apply hxa
        rw [← neg_vadd_vadd t x, ht, ha]
      have hx' : x ∈ O := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, zero_vadd _ x⟩
      have hss : s \ O ⊂ s :=
        ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hx)).2 hx'⟩
      have hstab' : ∀ y ∈ s \ O, ∀ t : ZMod p, t +ᵥ y ∈ s \ O := by
        intro y hy t
        obtain ⟨hys, hyo⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨hstab y hys t, ?_⟩
        intro h
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
        apply hyo
        exact Finset.mem_image.mpr ⟨-t+u, Finset.mem_univ _, by
          rw [add_vadd, hu, neg_vadd_vadd]⟩
      rw [← Finset.sum_sdiff hsub, ih _ hss (Finset.mem_sdiff.mpr ⟨hs,ha'⟩) hstab']
      suffices ∑ y ∈ O, f y = 0 by rw [this, add_zero]
      obtain ⟨c,hc⟩ := hpoly x hxa
      dsimp [O]
      rw [Finset.sum_image (hfree x hxa).injOn]
      simp_rw [hc]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i hi
      rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one _ i
        (by rw [ZMod.card]; exact Finset.mem_range.mp hi), mul_zero]
  exact aux Finset.univ (Finset.mem_univ _) (by simp)



/-- A first gap would force the whole lower unitriangular part to consist of shifts. -/
lemma only_shifts [NeZero n] (hnp : n < p) (d : Deepest n p 1)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (ha : A ∈ generated n p)
    (ga : gap 1 (A-1)) : ∃ t, A = shift n t := by
  let i : Fin n := ⟨1, d.lt⟩
  let t := (A-1) i 0
  have gi : gap 1 (shift n t - 1) := by
    intro u v huv
    by_cases h : u = v
    · simp [h, shift]
    simp [shift, one_apply, h, Nat.choose_eq_zero_of_lt (show u.val < v.val by omega)]
  refine ⟨t, d.unique hnp ha (shift_mem t) ga gi i rfl ?_⟩
  have hi : i ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [i] at this
  change t = _
  rw [Matrix.sub_apply, one_apply, if_neg hi, sub_zero]
  simp [shift, i]

def OnlyShifts (n p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A ∈ generated n p, gap 1 (A-1) → ∃ t, A = shift n t

/-- Data sufficient for the transfer obstruction on the trace-zero matrices. -/
def ProjectionFamily (n p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (α : Type) (_ : Fintype α) (σ : α → α) (a : α)
    (T : α → Matrix (Fin (n^2-1)) (Fin (n^2-1)) (ZMod p)) (c : ZMod p),
    σ^[p] = id ∧ σ a = a ∧ (∀ x, σ x = x → x = a) ∧
    (∀ x, (T x).trace = 3) ∧ T a * T a = T a ∧
    (∀ x, (T (σ x) * T a).trace = (T x * T a).trace) ∧ ∑ x, T x = c • 1

/-- The three remaining implications in the maximal-gap approach. -/
theorem reduction
    (near : ∀ (n p : ℕ) [Fact p.Prime], 3 ≤ n → n < p → p ≤ n+2 → ¬ OnlyShifts n p)
    (first : ∀ (n p : ℕ) [Fact p.Prime], 3 ≤ n → n+3 ≤ p →
      OnlyShifts n p → ProjectionFamily n p)
    (higher : ∀ (n p k : ℕ) [Fact p.Prime], n < p → 2 ≤ k → k+1 < n →
      Deepest n p k → MatchesChains n p k) :
    type_of% @OMA.S_mo_515472.main := by
  intro n p hn hnp hp A
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero n := ⟨by omega⟩
  by_cases hn2 : n = 2
  · subst n
    exact generation_two hnp A
  obtain ⟨k,d⟩ := deepest_exists hn p
  have hk := d.pos
  have hkn := d.lt
  by_cases hlast : k + 1 = n
  · exact d.corner hnp hlast A
  exfalso
  by_cases hk1 : k = 1
  · subst k
    have ho : OnlyShifts n p := only_shifts hnp d
    by_cases hnear : p ≤ n+2
    · exact near n p (by omega) hnp hnear ho
    obtain ⟨α, hα, σ, a, T, c, hs, ha, hf, hr, he, ht, hc⟩ :=
      first n p (by omega) (by omega) ho
    exact projection_obstruction (n := n) (by omega) (by omega) (Fintype.card_fin _)
      σ a hs ha hf T hr he ht c hc
  exact mismatch (by omega : 2 ≤ k) (by omega : k+1 < n) hnp
    (higher n p k hnp (by omega) (by omega) d)

end PascalGeneration

open Matrix Finset
namespace PascalGeneration

lemma convolution (n i j : ℕ) (hj : j < n) :
    (∑ k ∈ range n, i.choose k * j.choose k) = (i+j).choose j := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  calc
    _ = ∑ k ∈ range (j+1), i.choose k * j.choose k := by
      refine sum_congr rfl fun k hk => ?_
      rw [Nat.choose_symm (mem_range_succ_iff.mp hk)]
    _ = _ := by
      apply sum_subset (range_mono hj)
      intro k _ hk
      simp only [mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (show j < k by omega), mul_zero]

lemma hockey (n i j : ℕ) :
    (∑ k ∈ range n, (i+k).choose k * k.choose j) =
      (i+j).choose j * (i+n).choose (i+j+1) := by
  induction n with
  | zero => simp [Nat.choose_eq_zero_of_lt (show i < i+j+1 by omega)]
  | succ n ih =>
    rw [sum_range_succ, ih, ← Nat.add_assoc, Nat.choose_succ_succ, Nat.mul_add, add_comm]
    congr 1
    have e := Nat.choose_mul (Nat.le_add_right i j) (n := i+n)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.choose_symm_of_eq_add
      (show i+n = i+n from rfl), Nat.choose_symm_of_eq_add (show i+j = i+j from rfl)] at e
    exact e.symm.trans (Nat.mul_comm _ _)

lemma triple {n p : ℕ} (P : Matrix (Fin n) (Fin n) (ZMod p))
    (h : ∀ i j, P i j = (i.val.choose j.val : ZMod p)) (i j : Fin n) :
    (P * Pᵀ * P) i j =
      ((i.val+j.val).choose j.val : ZMod p) * ((i.val+n).choose (i.val+j.val+1) : ZMod p) := by
  have he (k : Fin n) : (P * Pᵀ) i k = ((i.val+k.val).choose k.val : ZMod p) := by
    rw [Matrix.mul_apply, ← convolution n i.val k.val k.isLt]
    simp only [transpose_apply, h, Nat.cast_sum, Nat.cast_mul]
    rw [← Fin.sum_univ_eq_sum_range]
  rw [Matrix.mul_apply, ← Nat.cast_mul, ← hockey]
  simp only [he, h, Nat.cast_sum, Nat.cast_mul]
  rw [← Fin.sum_univ_eq_sum_range]

end PascalGeneration

namespace PascalGeneration
open Finset Matrix
variable {n p : ℕ} [Fact p.Prime]

lemma lucZero {a b : ℕ} (ha : p ≤ a) (ha' : a < p+p) (hb : b < p) (hab : a < p+b) :
    (a.choose b : ZMod p) = 0 := by
  have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a) (k := b)
  rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (show a-p < p by omega), Nat.mod_eq_of_lt hb,
    Nat.choose_eq_zero_of_lt (show a-p < b by omega), zero_mul] at e
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr e

lemma topSign (a : ℕ) (ha : a < p) :
    ((p-1).choose a : ZMod p) = (-1)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e := congrArg (fun i : ℕ => (i : ZMod p)) (Nat.choose_succ_right_eq (p-1) a)
    simp only [Nat.cast_mul, Nat.cast_sub (show a ≤ p-1 by omega),
      Nat.cast_sub (show 1 ≤ p by omega), ZMod.natCast_self, Nat.cast_one, ih (by omega)] at e
    apply mul_right_cancel₀ (cast_nonzero (by omega : 0 < a+1) ha)
    rw [e, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

def wordW (n p : ℕ) := pascal n p * (pascal n p)ᵀ * pascal n p

omit [Fact p.Prime] in
lemma wmem : wordW n p ∈ generated n p :=
  (generated n p).mul_mem ((generated n p).mul_mem pascal_mem (transpose_mem pascal_mem)) pascal_mem

lemma wentry (i j : Fin n) : wordW n p i j =
    ((i.val+j.val).choose j.val : ZMod p) * ((i.val+n).choose (i.val+j.val+1) : ZMod p) :=
  triple _ (fun _ _ => rfl) i j

lemma wtail (hp : n < p) (i j : Fin n) (hi : p ≤ i.val+n) :
    wordW n p i j = if i.val+j.val+1 = p then (-1)^j.val else 0 := by
  rw [wentry]
  split
  next h =>
    rw [show i.val+j.val = p-1 by omega, topSign _ (by omega), show p-1+1 = p by omega]
    have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := i.val+n) (k := p)
    rw [Nat.div_eq_of_lt_le (k := 1) (by simpa) (by omega), Nat.mod_self,
      Nat.div_self (by omega)] at e
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
    simp only [Nat.choose_self, Nat.choose_zero_right, mul_one, Nat.cast_one] at h'
    rw [h', mul_one]
  next h =>
    rcases lt_or_gt_of_ne h with hl | hl
    · rw [lucZero hi (by omega) hl (by omega), mul_zero]
    rw [lucZero (by omega : p ≤ i.val+j.val) (by omega) (by omega) (by omega), zero_mul]

def squareW (n p : ℕ) := wordW n p * wordW n p

lemma stail (hn : 3 ≤ n) (hp : n < p) (i j : Fin n) (hi : p ≤ i.val+n) :
    squareW n p i j = (1 : Matrix _ _ _) i j := by
  let a : Fin n := ⟨p-1-i.val,by omega⟩
  have ha : a.val = p-1-i.val := rfl
  rw [squareW, Matrix.mul_apply, sum_eq_single a, wtail hp i a hi,
    if_pos (by omega), wtail hp a j (by omega), one_apply]
  · by_cases h : i = j
    · subst j
      rw [if_pos (by omega), if_pos rfl, ← pow_add, show a.val+i.val = p-1 by omega]
      obtain ⟨m, hm⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
      rw [show p-1 = m+m by omega, ← two_mul, pow_mul, neg_sq, one_pow, one_pow]
    rw [if_neg (by omega), mul_zero, if_neg h]
  · intro b _ hb
    rw [wtail hp i b hi, if_neg (by omega), zero_mul]
  simp

end PascalGeneration
namespace PascalGeneration
open Matrix Finset
variable {n p : ℕ} [NeZero n] [Fact p.Prime]
variable {A B : Matrix (Fin n) (Fin n) (ZMod p)} {u : Fin n} {a b c d e f g h : ZMod p}

def front (u : Fin n) (A : Matrix (Fin n) (Fin n) (ZMod p)) (a b c d : ZMod p) :=
  A 0 0 = a ∧ A 0 u = b ∧ A u 0 = c ∧ A u u = d

def lowId (A : Matrix (Fin n) (Fin n) (ZMod p)) := ∀ i j : Fin n, 2 ≤ i.val → A i j = (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j

def box (u : Fin n) (a b c d : ZMod p) :=
  ∃ A ∈ generated n p, lowId A ∧ front u A a b c d

lemma front.prod (hu : u.val = 1) (ha : front u A a b c d) (hb : front u B e f g h)
    (hz : ∀ i : Fin n, 2 ≤ i.val → B i 0 = 0 ∧ B i u = 0) :
    front u (A*B) (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  have h0 : (0 : Fin n).val = 0 := rfl
  have hu0 : u ≠ 0 := by intro q; simp [q] at hu
  have he (i j : Fin n) (hj : j = 0 ∨ j = u) :
      (A*B) i j = A i 0 * B 0 j + A i u * B u j := by
    rw [Matrix.mul_apply, ← sum_subset (subset_univ ({0,u} : Finset (Fin n))),
      sum_pair hu0.symm]
    intro l _ hl
    simp only [mem_insert,mem_singleton] at hl
    have := hz l (by omega)
    rcases hj with rfl | rfl <;> simp [this]
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hb
  exact ⟨he _ _ (.inl rfl),he _ _ (.inr rfl),he _ _ (.inl rfl),he _ _ (.inr rfl)⟩

omit [NeZero n] in
lemma lowId.row (ha : lowId A) (B : Matrix (Fin n) (Fin n) (ZMod p)) (i j : Fin n) (hi : 2 ≤ i.val) :
    (A*B) i j = B i j := by
  rw [Matrix.mul_apply]
  simp_rw [fun k => ha i k hi, ← Matrix.mul_apply, one_mul]

lemma lowId.z (ha : lowId A) (hu : u.val = 1) (i : Fin n) (hi : 2 ≤ i.val) :
    A i 0 = 0 ∧ A i u = 0 := by
  have h0 : (0 : Fin n).val = 0 := rfl
  rw [ha _ _ hi, ha _ _ hi, one_apply_ne (by omega : i ≠ 0), one_apply_ne (by omega : i ≠ u)]
  exact ⟨rfl,rfl⟩

lemma box.prod (hu : u.val = 1) (ha : box u a b c d) (hb : box u e f g h) :
    box u (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  obtain ⟨A,ma,la,fa⟩ := ha
  obtain ⟨B,mb,lb,fb⟩ := hb
  exact ⟨_,(generated n p).mul_mem ma mb,fun i j hi => (la.row B i j hi).trans (lb i j hi),
    fa.prod hu fb (lb.z hu)⟩

lemma box.twist (hu : u.val = 1) (ha : box u a b c d) (s : ZMod p) :
    box u (a+s*c) (b+s*d-(a+s*c)*s) c (d-c*s) := by
  obtain ⟨A,ma,la,fa⟩ := ha
  let T := fun t : ZMod p => (shift n t)ᵀ
  have ft (t) : front u (T t) 1 t 0 1 := by simp [front,T,shift,hu]
  have zt (t) (i : Fin n) (hi : 2 ≤ i.val) : T t i 0 = 0 ∧ T t i u = 0 := by
    simp [T,shift,hu,Nat.choose_eq_zero_of_lt (show 1 < i.val by omega),
      Nat.choose_eq_zero_of_lt (show 0 < i.val by omega)]
  refine ⟨T s*A*T (-s),(generated n p).mul_mem ((generated n p).mul_mem
    (transpose_mem (shift_mem _)) ma) (transpose_mem (shift_mem _)), ?_, ?_⟩
  · intro i j hi
    have eq (l : Fin n) : (T s*A) i l = T s i l := by
      conv_rhs => rw [← Matrix.mul_one (T s)]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : 2 ≤ k.val
      · rw [la _ _ h]
      simp [T,shift,Nat.choose_eq_zero_of_lt (show k.val < i.val by omega)]
    rw [Matrix.mul_apply]
    simp_rw [eq, ← Matrix.mul_apply, T, ← transpose_mul, shift_mul, neg_add_cancel,
      shift_zero, transpose_one]
  simpa [sub_eq_add_neg,add_comm] using
    (((ft s).prod hu fa (la.z hu)).prod hu (ft (-s)) (zt (-s)))

lemma box.inverse (hu : u.val = 1) (ha : box u a b c d) (he : a*d-b*c = 1) :
    box u d (-b) (-c) a := by
  obtain ⟨A,ma,la,fa⟩ := ha
  have hi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (by rw [det_of_mem ma]; exact isUnit_one)
  have li : lowId A⁻¹ := fun i j h => by rw [← la.row A⁻¹ i j h, hi]
  refine ⟨_,inv_mem ma,li,?_⟩
  have f : front u A⁻¹ (A⁻¹ 0 0) (A⁻¹ 0 u) (A⁻¹ u 0) (A⁻¹ u u) := ⟨rfl,rfl,rfl,rfl⟩
  have q := fa.prod hu f (li.z hu)
  have h0 : u ≠ 0 := by intro hu'; simp [hu'] at hu
  simp only [hi,front,one_apply_eq,one_apply_ne h0,one_apply_ne h0.symm] at q
  obtain ⟨x,y,z,w⟩ := q
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -d*x + b*z - A⁻¹ 0 0*he
  · linear_combination -d*y + b*w - A⁻¹ 0 u*he
  · linear_combination c*x - a*z - A⁻¹ u 0*he
  · linear_combination c*y - a*w - A⁻¹ u u*he

end PascalGeneration

namespace PascalGeneration
open Matrix Finset
variable {n p : ℕ} [NeZero n] [Fact p.Prime] {u : Fin n}

lemma badBox (hn : 3 ≤ n) (hp : n < p) (hu : u.val = 1)
    {t : ZMod p} (ht : t ≠ 0) {A : Matrix (Fin n) (Fin n) (ZMod p)} (ma : A ∈ generated n p)
    (la : lowId A) (hb : front u A 1 t 0 1) (hz : ∀ j : Fin n, 2 ≤ j.val → A u j = 0) : ¬ OnlyShifts n p := by
  rintro ho
  have h0 : (0 : Fin n).val = 0 := rfl
  obtain ⟨x,y,z,w⟩ := hb
  have ga : gap 1 (Aᵀ-1) := by
    intro i j hij
    rw [Matrix.sub_apply, transpose_apply, sub_eq_zero, one_apply]
    by_cases h : 2 ≤ j.val
    · rw [la _ _ h, one_apply]; split_ifs <;> grind
    have hj : j = 0 ∨ j = u := by omega
    have hi : i = 0 ∨ i = u := by omega
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | omega | simp [x,z,w] <;> omega
  obtain ⟨s,hs⟩ := ho _ (transpose_mem ma) ga
  have hh (i j : Fin n) : A j i = shift n s i j := congrArg (fun B => B i j) hs
  let v : Fin n := ⟨2,by omega⟩
  have hv : v.val = 2 := rfl
  have he := hh v u
  rw [hz _ (by omega)] at he
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using cast_nonzero (by decide : 0 < 2) (by omega : 2 < p)
  simp [shift,hv,hu,h2] at he
  have := hh u 0
  simp [y,shift,hu,he,ht] at this

lemma badMinus (hn : 3 ≤ n) (hp : n < p) (hu : u.val = 1)
    (hb : box u (-1 : ZMod p) (3/2) 0 (-1)) : ¬ OnlyShifts n p := by
  obtain ⟨A,ma,la,fa⟩ := hb
  have f : front u (A*A) 1 (-3) 0 1 := by
    have h2 : (2 : ZMod p) ≠ 0 := by simpa using cast_nonzero (by decide : 0 < 2) (by omega : 2 < p)
    convert fa.prod hu fa (la.z hu) using 1 <;> field_simp <;> ring
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using cast_nonzero (by decide : 0 < 3) (by omega : 3 < p)
  apply badBox hn hp hu (neg_ne_zero.mpr h3) ((generated n p).mul_mem ma ma)
    (fun i j h => (la.row A i j h).trans (la i j h)) f
  intro j hj
  rw [Matrix.mul_apply, ← sum_subset (subset_univ ({u,j} : Finset (Fin n))),
    sum_pair (by omega : u ≠ j), fa.2.2.2, la j j hj, one_apply_eq]
  · ring
  intro l _ hl
  simp only [mem_insert,mem_singleton] at hl
  have h0 : (0 : Fin n).val = 0 := rfl
  by_cases h : l = 0
  · rw [h, fa.2.2.1,zero_mul]
  rw [la l j (by omega),one_apply_ne (by omega),mul_zero]

set_option maxHeartbeats 1000000 in
lemma closeTwo (hn : 3 ≤ n) (hp : p = n+2) (hu : u.val = 1) : ¬ OnlyShifts n p := by
  have h0 : (0 : Fin n).val = 0 := rfl
  have ht : (2 : ZMod p) ≠ 0 := by simpa using cast_nonzero (by decide : 0 < 2) (by omega : 2 < p)
  have hf : front u (wordW n p) (-2) 3 1 (-2) := by
    have hv : (n : ZMod p) = -2 := by
      have h : ((n+2 : ℕ) : ZMod p) = 0 := by rw [← hp,ZMod.natCast_self]
      push_cast at h
      linear_combination h
    have hc : (n.choose 2 : ZMod p) = 3 := by
      have e := congrArg (fun i : ℕ => (i : ZMod p)) (Nat.choose_succ_right_eq n 1)
      rw [Nat.choose_one_right] at e
      simp only [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),hv,Nat.cast_one] at e
      norm_num at e
      apply mul_right_cancel₀ ht
      linear_combination e
    have h2 := topSign (p := p) 2 (by omega)
    have h3 := topSign (p := p) 3 (by omega)
    rw [show p-1 = 1+n by omega] at h2 h3
    norm_num [front,wentry,hu,hc,h2,h3,hv]
  have hs : box u (7 : ZMod p) (-12) (-4) 7 := by
    refine ⟨squareW n p,(generated n p).mul_mem wmem wmem,
      fun i j hi => stail hn (by omega) i j (by omega),?_⟩
    have hz (i : Fin n) (hi : 2 ≤ i.val) : wordW n p i 0 = 0 ∧ wordW n p i u = 0 := by
      rw [wtail (by omega) i 0 (by omega), wtail (by omega) i u (by omega),
        if_neg (by omega),if_neg (by omega)]
      exact ⟨rfl,rfl⟩
    convert hf.prod hu hf hz using 1 <;> norm_num [squareW]
  have hr : box u (15 : ZMod p) 17 (-8) (-9) := by
    convert hs.prod hu ((hs.inverse hu (by norm_num)).twist hu (1/2)) using 1 <;> field_simp <;> ring
  apply badMinus hn (by omega) hu
  convert hr.prod hu (hr.twist hu (3/2/2)) using 1 <;> field_simp <;> ring

lemma closeOne (hn : 3 ≤ n) (hp : p = n+1) (hu : u.val = 1) : ¬ OnlyShifts n p := by
  have h0 : (0 : Fin n).val = 0 := rfl
  have ht : (2 : ZMod p) ≠ 0 := by simpa using cast_nonzero (by decide : 0 < 2) (by omega : 2 < p)
  have tail (i j : Fin n) (hi : 1 ≤ i.val) :
      squareW n p i j = (1 : Matrix _ _ _) i j := stail hn (by omega) i j (by omega)
  apply badBox (A := squareW n p) hn (by omega) hu (neg_ne_zero.mpr ht)
    ((generated n p).mul_mem wmem wmem) (show lowId (squareW n p) from fun i j h => tail i j (by omega))
  · have hz (j : Fin n) : wordW n p 0 j = (-1 : ZMod p)^(j.val+1) := by
      simpa [wentry,show p-1=n by omega] using topSign (p := p) (j.val+1) (by omega)
    refine ⟨?_,?_,by rw [tail _ _ hu.ge,one_apply_ne (by omega)],by rw [tail _ _ hu.ge,one_apply_eq]⟩
    · rw [squareW,Matrix.mul_apply,sum_eq_single 0,hz]
      · simp
      · intro l _ hl
        rw [wtail (by omega) l 0 (by omega),if_neg (by omega),mul_zero]
      simp
    let v : Fin n := ⟨n-1,by omega⟩
    have hv : v.val = n-1 := rfl
    have he : (-1 : ZMod p)^(v.val+1) = 1 := by
      obtain ⟨m,hm⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
      rw [show v.val+1 = m+m by omega, ← two_mul, pow_mul, neg_sq, one_pow, one_pow]
    rw [squareW,Matrix.mul_apply,← sum_subset (subset_univ ({0,v} : Finset (Fin n))),
      sum_pair (by omega : (0 : Fin n) ≠ v),hz,hz,hz v,wtail (by omega) v u (by omega),
      if_pos (by omega),he,h0,hu]
    · norm_num
    intro l _ hl
    simp only [mem_insert, mem_singleton] at hl
    rw [wtail (by omega) l u (by omega),if_neg (by omega),mul_zero]
  intro j hj
  rw [tail _ _ hu.ge,one_apply_ne (by omega)]

theorem near (n p : ℕ) [Fact p.Prime] (hn : 3 ≤ n) (hp : n < p) (hl : p ≤ n+2) :
    ¬ OnlyShifts n p := by
  let : NeZero n := ⟨by omega⟩
  let i : Fin n := ⟨1,by omega⟩
  by_cases h : p = n+1
  · exact closeOne hn h (u := i) rfl
  exact closeTwo hn (by omega) (u := i) rfl

end PascalGeneration

namespace PascalGeneration
open Matrix Finset
abbrev Mat (n p : ℕ) := Matrix (Fin n) (Fin n) (ZMod p)
variable {n p k : ℕ} [Fact p.Prime]

lemma separate {a b : ℕ} (ha : a < p-1) (hb : b < p-1) (h : a ≠ b)
    {v : ZMod p} (e : ∀ s : (ZMod p)ˣ, (s : ZMod p)^a * v = (s : ZMod p)^b * v) : v = 0 := by
  have he := sum_congr (s₁ := univ) rfl (fun s _ => congrArg (weight p a s * ·) (e s))
  simpa only [← mul_assoc, ← sum_mul, moment a a ha ha, moment a b ha hb, if_true, if_neg h.symm, one_mul, zero_mul] using he

def scaleM (w : Fin n → (ZMod p)ˣ) (A : Mat n p) : Mat n p :=
  Matrix.of fun i j => (w i : ZMod p) * A i j * (↑(w j) : ZMod p)⁻¹

lemma scaleM_mul (w : Fin n → (ZMod p)ˣ) (A B : Mat n p) :
    scaleM w (A*B) = scaleM w A * scaleM w B := by
  ext i j
  simp only [scaleM,of_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun l _ => ?_
  field_simp

lemma scaleM_one (w : Fin n → (ZMod p)ˣ) : scaleM w 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [-ZMod.inv_coe_unit,scaleM,one_apply,h]

def tor (n : ℕ) (s : (ZMod p)ˣ) := fun i : Fin n => s^i.val

lemma scaleM_mem (s : (ZMod p)ˣ) {A : Mat n p} (h : A ∈ generated n p) :
    scaleM (tor n s) A ∈ generated n p := by
  induction h using Submonoid.closure_induction with
  | one => rw [scaleM_one]; exact (generated n p).one_mem
  | mul x y _ _ hx hy => rw [scaleM_mul]; exact (generated n p).mul_mem hx hy
  | mem x hx =>
    have aux (t : (ZMod p)ˣ) : scaleM (tor n t) (pascal n p) = shift n (t : ZMod p) := by
      ext i j
      by_cases hl : i.val < j.val
      · simp [-ZMod.inv_coe_unit,scaleM,pascal,shift,Nat.choose_eq_zero_of_lt hl]
      simp only [scaleM,pascal,shift,tor,of_apply,Units.val_pow_eq_pow_val,
        pow_sub₀ _ t.ne_zero (le_of_not_gt hl)]
      ring
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · rw [aux]; exact shift_mem _
    rw [Set.mem_singleton_iff.mp h]
    convert transpose_mem (shift_mem (n := n) (↑s⁻¹ : ZMod p)) using 1
    rw [← aux]
    ext i j
    simp [-ZMod.inv_coe_unit,scaleM,tor]
    ring

lemma additive_field (f : ZMod p → ZMod p) (h : ∀ t s, f (t+s) = f t + f s)
    (t : ZMod p) : f t = t * f 1 := by
  have hz : f 0 = 0 := by simpa using h 0 0
  have aux (m : ℕ) : f m = m * f 1 := by
    induction m with
    | zero => simp [hz]
    | succ m ih => rw [Nat.cast_succ,h,ih,add_mul,one_mul]
  simpa using aux t.val

structure Param (n p k : ℕ) [Fact p.Prime] where
  d : Deepest n p k
  hp : n < p
  U : ZMod p → Mat n p
  mem : ∀ t, U t ∈ generated n p
  low : ∀ t, gap k (U t-1)
  add : ∀ s t, U (s+t) = U s * U t
  zero : U 0 = 1
  atK : ∀ i j : Fin n, i.val = k → j.val = 0 → U 1 i j = 1
  torus : ∀ (s : (ZMod p)ˣ) t, U ((s : ZMod p)^k*t) = scaleM (tor n s) (U t)
  full : ∀ A ∈ generated n p, gap k (A-1) → ∃ t, A = U t

lemma param_exists (d : Deepest n p k) (hp : n < p) : Nonempty (Param n p k) := by
  have hk := d.pos
  let : NeZero n := ⟨by have := d.lt; omega⟩
  let a : Fin n := ⟨k,d.lt⟩
  have ha : a.val = k := rfl
  have h0 : (0 : Fin n).val = 0 := rfl
  choose U hU using fun t => (d.parameter hp a ha t).exists
  have m (t) := (hU t).1
  have g (t) := (hU t).2.1
  have e (t) := (hU t).2.2
  have hne : a ≠ 0 := by omega
  have et (t) : U t a 0 = t := by simpa [one_apply,hne] using e t
  refine ⟨d,hp,U,m,g,?_,d.first hp (m 0) (g 0) a ha (e 0),?_,?_,?_⟩
  · intro s t
    have f := d.product (g s) (g t) a ha
    exact d.unique hp (m _) ((generated n p).mul_mem (m s) (m t)) (g _) f.1 a ha
      (by rw [e,f.2,e,e])
  · intro i j hi hj
    rw [show i = a by omega, show j = 0 by omega, et]
  · intro s t
    apply d.unique hp (m _) (scaleM_mem s (m t)) (g _) _ a ha
    · simp [e,scaleM,tor,ha,hne,et]
    intro i j hij
    have hh := sub_eq_zero.mp (show U t i j - (1 : Mat n p) i j = 0 from g t i j hij)
    rw [Matrix.sub_apply,scaleM,of_apply,hh]
    by_cases h : i = j <;> simp [-ZMod.inv_coe_unit,one_apply,h]
  · intro A ma ga
    exact ⟨_,d.unique hp ma (m _) ga (g _) a ha (e _).symm⟩

namespace Param
variable (q : Param n p k)
lemma diag (t : ZMod p) (i : Fin n) : q.U t i i = 1 := by
  have := q.d.pos
  simpa [sub_eq_zero] using q.low t i i (by omega)

lemma below (t : ZMod p) (i j : Fin n) (h : i.val < j.val+k) (h' : i ≠ j) : q.U t i j = 0 := by
  simpa [one_apply,h'] using q.low t i j h

lemma raw (s : (ZMod p)ˣ) (t : ZMod p) (i j : Fin n) (h : j.val ≤ i.val) :
    q.U ((s : ZMod p)^k*t) i j = (s : ZMod p)^(i.val-j.val) * q.U t i j := by
  rw [q.torus,pow_sub₀ _ s.ne_zero h]
  simp only [scaleM,tor,of_apply,Units.val_pow_eq_pow_val]
  ring

lemma leading (i j : Fin n) (h : i.val = j.val+k) (t : ZMod p) :
    q.U t i j = t * q.U 1 i j := by
  have hk := q.d.pos
  apply additive_field (fun s => q.U s i j)
  intro s u
  have eq : q.U (s+u)-1 = (q.U s-1)*(q.U u-1)+(q.U s-1)+(q.U u-1) := by
    rw [q.add]; noncomm_ring
  have z := congrArg (fun A : Mat n p => A i j) eq
  simpa only [Matrix.add_apply, ((q.low s).mul (q.low u)) i j (by omega), zero_add,
    Matrix.sub_apply, one_apply_ne (show i ≠ j by omega),sub_zero] using z

lemma scaled (w : Fin n → (ZMod p)ˣ) (c : ZMod p)
    (h : ∀ i j : Fin n, i.val = j.val + k → (w i : ZMod p) = c * w j) (t : ZMod p) :
    q.U (c*t) = scaleM w (q.U t) := by
  let V := fun s => scaleM w (q.U s)
  have vadd (s u) : V (s+u) = V s * V u := by simp only [V,q.add,scaleM_mul]
  have vl (s) : gap k (V s - 1) := by
    intro i j hij
    by_cases e : i = j
    · subst j; simp [-ZMod.inv_coe_unit,V,scaleM,q.diag]
    simp [-ZMod.inv_coe_unit,V,scaleM,q.below s i j hij e,one_apply,e]
  have hk := q.d.pos
  have hp := q.hp
  have aux (m : ℕ) (hm : k < m) (s) : gap m (q.U (c*s) - V s) := by
    induction m, hm using Nat.le_induction generalizing s with
    | base =>
      intro i j hij
      rw [Matrix.sub_apply,sub_eq_zero]
      by_cases e : i.val = j.val+k
      · simp only [V,scaleM,of_apply,h i j e]
        rw [q.leading i j e (c*s),q.leading i j e s]
        field_simp
      have hi := q.low (c*s) i j (by omega)
      have hj := vl s i j (by omega)
      rw [Matrix.sub_apply,sub_eq_zero] at hi hj
      exact hi.trans hj.symm
    | succ m hm ih =>
      intro i j hij
      by_cases hl : i.val < j.val + m
      · exact ih s i j hl
      let f := fun u => (q.U (c*u) - V u) i j
      have hf (u v) : f (u+v) = f u + f v := by
        have e : q.U (c*(u+v))-V (u+v) = (q.U (c*u)-V u)*(q.U (c*v)-1) +
            (V u-1)*(q.U (c*v)-V v) + (q.U (c*u)-V u) + (q.U (c*v)-V v) := by
          rw [mul_add,q.add,vadd]; noncomm_ring
        dsimp only [f]
        rw [e,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,
          ((ih u).mul (q.low _)) i j (by omega), ((vl u).mul (ih v)) i j (by omega),
          zero_add,zero_add]
      change f s = 0
      apply separate (a := k) (b := m) (by omega) (by omega) (by omega)
      intro r
      have e : f ((r : ZMod p)^k*s) = (r : ZMod p)^m * f s := by
        simp only [f,V,Matrix.sub_apply,scaleM,of_apply, mul_left_comm c ((r : ZMod p)^k),
          q.raw r _ i j (by omega),show i.val-j.val=m by omega]
        ring
      rw [← e,additive_field f hf (_*s),additive_field f hf s,mul_assoc]
  ext i j
  exact sub_eq_zero.mp (aux n q.d.lt t i j (by omega))

end Param

def block (k : ℕ) (A : Mat n p) : Prop := ∀ i j, A i j ≠ 0 → i.val % k = j.val % k

lemma block.mul {A B : Mat n p} (a : block k A) (b : block k B) : block k (A*B) := by
  intro i j h
  by_contra e
  apply h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro l _
  by_cases hl : A i l = 0
  · rw [hl,zero_mul]
  rw [show B l j = 0 from by_contra fun hh => e ((a i l hl).trans (b l j hh)),mul_zero]

lemma divStrict {i j : ℕ} (h : i % k = j % k) (hl : i < j) : i/k < j/k := by
  have hi := Nat.mod_add_div i k
  have hj := Nat.mod_add_div j k
  by_contra e
  have := Nat.mul_le_mul_left k (le_of_not_gt e)
  omega

namespace Param
variable (q : Param n p k)

lemma blockU (t : ZMod p) : block k (q.U t) := by
  intro i j e
  by_contra h
  have hp := q.hp
  apply e
  apply separate (a := i.val%k) (b := j.val%k)
    (by have := Nat.mod_le i.val k; omega) (by have := Nat.mod_le j.val k; omega) h
  intro r
  have f := q.scaled (fun l => r^(l.val%k)) 1
    (by intro x y he; rw [he,Nat.add_mod_right,one_mul]) t
  rw [one_mul] at f
  have g := congrArg (fun A : Mat n p => A i j) f
  simp only [scaleM,of_apply,Units.val_pow_eq_pow_val] at g
  rw [mul_comm ((r : ZMod p)^(j.val%k)),eq_comm]
  exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ r.ne_zero)).mp g

lemma scaleU (s : (ZMod p)ˣ) (t : ZMod p) :
    q.U ((s : ZMod p)*t) = scaleM (fun i => s^(i.val/k)) (q.U t) := by
  apply q.scaled
  intro i j h
  rw [h,Nat.add_div_right _ q.d.pos,pow_succ',Units.val_mul]

lemma entry (i j : Fin n) (t : ZMod p) :
    q.U t i j = q.U 1 i j * t^(i.val/k-j.val/k) := by
  have hk := q.d.pos
  by_cases h : i.val < j.val
  · rw [q.below _ _ _ (by omega) (by omega),q.below _ _ _ (by omega) (by omega),zero_mul]
  by_cases he : t = 0
  · subst t; rw [q.zero]
    by_cases e : i = j
    · subst i; rw [one_apply_eq,q.diag,one_mul,Nat.sub_self,pow_zero]
    rw [one_apply_ne e]
    by_cases g : q.U 1 i j = 0
    · rw [g,zero_mul]
    rw [zero_pow (Nat.sub_pos_of_lt (divStrict (q.blockU 1 i j g).symm (by omega))).ne', mul_zero]
  let s := Units.mk0 t he
  have f := q.scaleU s 1
  rw [mul_one] at f
  rw [show t = (s : ZMod p) from rfl,f,scaleM,of_apply,Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val,pow_sub₀ _ s.ne_zero (Nat.div_le_div_right (le_of_not_gt h))]
  ring

def X : Mat n p := Matrix.of fun i j => if i.val = j.val+k then q.U 1 i j else 0

lemma step (j i : Fin n) (hi : i.val = j.val+k) : q.X i j = q.U 1 i j := by
  simp [X,hi]

lemma stepRel (a b i j : Fin n) (ha : a.val = b.val+k) (hi : i.val = a.val+1)
    (hj : j.val = b.val+1) : q.X i j * (j.val : ZMod p) = (i.val : ZMod p) * q.X a b := by
  have hk := q.d.pos
  have ga := q.low 1
  have he := q.d.commutes (q.mem 1) ga pascal_mem gap_pascal
  have e : (q.U 1-1)*(pascal n p-1) = (pascal n p-1)*(q.U 1-1) := by
    noncomm_ring [he]
  have h := congrArg (fun A : Mat n p => A i b) e
  simp only [ga.leading gap_pascal i j b (by omega) hj,
    gap_pascal.leading ga i a b hi ha,Matrix.sub_apply,one_apply_ne (by omega : i ≠ j),
    one_apply_ne (by omega : j ≠ b),one_apply_ne (by omega : i ≠ a),
    one_apply_ne (by omega : a ≠ b),sub_zero] at h
  rw [q.step j i (by omega),q.step b a ha]
  simpa [pascal,hj,hi,Nat.choose_succ_self_right] using h

lemma nz (i j : Fin n) (hi : i.val = j.val+k) : q.X i j ≠ 0 := by
  have hp := q.hp
  obtain ⟨m,hm⟩ := j
  induction m generalizing i with
  | zero =>
    rw [q.step _ _ hi,q.atK _ _ (by simpa using hi) rfl]
    exact one_ne_zero
  | succ m ih =>
    change i.val = m+1+k at hi
    let b : Fin n := ⟨m,by omega⟩
    let a : Fin n := ⟨m+k,by omega⟩
    have h := q.stepRel a b i ⟨m+1,hm⟩ rfl (by change i.val=m+k+1; omega) rfl
    intro e
    rw [e,zero_mul] at h
    exact mul_ne_zero (cast_nonzero (by omega) (by omega : i.val < p))
      (ih a b.isLt rfl) h.symm
end Param
end PascalGeneration

open Matrix Finset
namespace PascalGeneration
variable {n p k : ℕ} [Fact p.Prime]
namespace Param
variable (q : Param n p k)

def height (n k p i : ℕ) : ZMod p := (↑(i/k) : ZMod p) - ↑((n-1-i)/k)
def H (n k p : ℕ) : Mat n p := diagonal fun i => height n k p i.val

def F : Mat n p := Matrix.of fun i j =>
  if j.val = i.val+k then (chainWeight n k i.val : ZMod p) / q.X j i else 0

include q in
lemma hstep (i j : Fin n) (e : i.val = j.val+k) :
    height n k p i.val = height n k p j.val + 2 := by
  have h := q.d.pos
  have hh : n-1-j.val = n-1-i.val+k := by omega
  unfold height
  rw [hh,e,Nat.add_div_right _ h,Nat.add_div_right _ h]
  push_cast
  ring

lemma xf (i j : Fin n) :
    (q.X*q.F) i j = if i = j then
      (↑(i.val/k) : ZMod p) * (↑((n-1-i.val)/k)+1) else 0 := by
  rw [Matrix.mul_apply]
  have hk := q.d.pos
  by_cases e : k ≤ i.val
  · let l : Fin n := ⟨i.val-k,by omega⟩
    have hl : i.val = l.val+k := by simp [l,Nat.sub_add_cancel e]
    rw [sum_eq_single l]
    · by_cases he : i = j
      · subst j
        have g : n-1-l.val = n-1-i.val+k := by omega
        have hj : i.val/k = l.val/k+1 := by rw [hl,Nat.add_div_right _ hk]
        rw [F,of_apply,if_pos hl,mul_div_cancel₀ _ (q.nz i l hl),if_pos rfl,chainWeight,
          g,Nat.add_div_right _ hk,hj,Nat.cast_mul]; push_cast; rfl
      simp [F,show j.val ≠ l.val+k by omega,he]
    · intro b _ hb
      simp [X,show i.val ≠ b.val+k by omega]
    simp
  rw [Nat.div_eq_of_lt (by omega : i.val < k),Nat.cast_zero,zero_mul,ite_self]
  exact sum_eq_zero fun b _ => by simp [X,show i.val ≠ b.val+k by omega]

lemma fx (i j : Fin n) :
    (q.F*q.X) i j = if i = j then (chainWeight n k i.val : ZMod p) else 0 := by
  rw [Matrix.mul_apply]
  by_cases e : i.val+k < n
  · let l : Fin n := ⟨i.val+k,e⟩
    have hl : l.val = i.val+k := rfl
    rw [sum_eq_single l]
    · by_cases he : i = j
      · subst j
        rw [F,of_apply,if_pos hl,div_mul_cancel₀ _ (q.nz l i hl),if_pos rfl]
      simp [X,show l.val ≠ j.val+k by omega,he]
    · intro b _ hb
      simp [F,show b.val ≠ i.val+k by omega]
    simp
  rw [chainWeight,Nat.div_eq_of_lt (by omega : n-1-i.val < k),mul_zero,Nat.cast_zero,ite_self]
  exact sum_eq_zero fun b _ => by simp [F,show b.val ≠ i.val+k by omega]

lemma bracket : q.X*q.F-q.F*q.X = H n k p := by
  ext i j
  rw [Matrix.sub_apply,q.xf,q.fx,H,diagonal_apply]
  split <;> simp [chainWeight,height]; ring

lemma Xcomm (t : ZMod p) : q.U t*q.X = q.X*q.U t := by
  have eq : q.X = ∑ s : (ZMod p)ˣ, weight p k s • q.U ((s : ZMod p)^k*1) := by
    have hp := q.hp
    have hk := q.d.lt
    ext i j
    rw [X,of_apply,Matrix.sum_apply]
    by_cases h : j.val ≤ i.val
    · simp only [Matrix.smul_apply,smul_eq_mul,q.raw _ _ _ _ h, ← mul_assoc, ← sum_mul,
        moment k _ (by omega) (by omega : i.val-j.val < p-1)]
      split_ifs <;> first | omega | simp
    have := q.d.pos
    simp [q.below _ i j (by omega) (by omega),show i.val ≠ j.val+k by omega]
  rw [eq,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,← q.add,← q.add,add_comm]

lemma cocycle (L : ZMod p → Mat n p) (b : ℕ) (hb : b < p-1)
    (h : ∀ s t, L (s+t) = L s*q.U t + q.U s*L t)
    (lo : ∀ t, gap (b+1) (L t))
    (sc : ∀ (s : (ZMod p)ˣ) t i j, (s : ZMod p)^b * L ((s : ZMod p)^k*t) i j =
      (s : ZMod p)^(i.val-j.val) * (s : ZMod p)^k * L t i j) :
    ∀ t, L t = 0 := by
  have hk := q.d.pos
  have hp := q.hp
  have aux (m : ℕ) (hm : b < m) (t) : gap m (L t) := by
    induction m,hm using Nat.le_induction generalizing t with
    | base => exact lo t
    | succ m hm ih =>
      intro i j hij
      by_cases hi : i.val < j.val + m
      · exact ih t i j hi
      let f := fun t => L t i j
      have e (s u) : f (s+u) = f s + f u := by
        have he : L (s+u) = L s*(q.U u-1) + (q.U s-1)*L u + L s + L u := by
          rw [h]; noncomm_ring
        dsimp only [f]
        rw [he,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,
          ((ih s).mul (q.low u)) i j (by omega),((q.low s).mul (ih u)) i j (by omega),
          zero_add,zero_add]
      apply separate (a := b) (b := m) hb (by omega) (by omega)
      intro s
      have hh := sc s t i j
      change _ * f _ = _ * _ * f _ at hh
      rw [show i.val-j.val=m by omega,additive_field f e (_*t),mul_assoc _ t,
        ← additive_field f e t] at hh
      apply mul_left_cancel₀ (pow_ne_zero k s.ne_zero)
      change _ * (_ * f t) = _ * (_ * f t)
      linear_combination hh
  intro t
  by_cases hh : b < n
  · ext i j; exact aux n hh t i j (by omega)
  ext i j; exact lo t i j (by omega)

lemma Xlow : gap k q.X := by intro i j h; simp [X, h.ne]


lemma xscale (s : (ZMod p)ˣ) (t : ZMod p) (i j : Fin n) :
    (s : ZMod p)^k * (q.X*q.U ((s : ZMod p)^k*t)) i j =
    (s : ZMod p)^(i.val-j.val) * (q.X*q.U t) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases e : i.val = l.val+k
  · by_cases h : j.val ≤ l.val
    · rw [q.raw s t l j h,show i.val-j.val = k+(l.val-j.val) by omega,pow_add]
      ring
    have := q.d.pos
    rw [q.below _ l j (by omega) (by omega),q.below t l j (by omega) (by omega)]
    ring
  simp [X,e]

lemma transportH (t : ZMod p) :
    q.U t * H n k p = (H n k p - (2*t) • q.X)*q.U t := by
  let D := H n k p
  let L := fun u => q.U u*D - D*q.U u + (2*u) • (q.X*q.U u)
  have hk := q.d.lt
  have hp := q.hp
  have pos := q.d.pos
  have lw (u) : gap (k+1) (L u) := by
    intro i j h
    simp only [L,D,H,Matrix.add_apply,Matrix.sub_apply,mul_diagonal,diagonal_mul,
      Matrix.smul_apply,smul_eq_mul]
    have hh := q.Xlow.mul (q.low u)
    have he := hh i j (by omega)
    rw [Matrix.mul_sub,mul_one,Matrix.sub_apply,sub_eq_zero] at he
    rw [he]
    by_cases e : i.val = j.val+k
    · rw [q.hstep i j e,q.leading _ _ e,q.step _ _ e]; ring
    by_cases h' : i = j
    · subst j; simp [X,pos.ne']; ring
    simp [q.below u i j (by omega) h',X,e]
  have hz : L t = 0 := by
    apply q.cocycle L k (by omega) _ lw _ t
    · intro s u
      dsimp only [L]
      rw [q.add]
      simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,
        Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,q.Xcomm,mul_add,add_smul]
      abel
    intro s u i j
    by_cases h : i.val < j.val + (k+1)
    · rw [lw _ i j h,lw _ i j h,mul_zero,mul_zero]
    simp only [L,D,H,Matrix.add_apply,Matrix.sub_apply,mul_diagonal,diagonal_mul,
      Matrix.smul_apply,smul_eq_mul,q.raw s u i j (by omega)]
    linear_combination 2 * u * (s : ZMod p)^k * q.xscale s u i j
  dsimp only [L,D] at hz
  rw [Matrix.sub_mul,Matrix.smul_mul]
  apply sub_eq_zero.mp; convert hz using 1; abel

lemma fscale (s : (ZMod p)ˣ) (t : ZMod p) (i j : Fin n) (h : j.val ≤ i.val) :
    (q.U ((s : ZMod p)^k*t)*q.F - q.F*q.U ((s : ZMod p)^k*t)) i j =
    (s : ZMod p)^(i.val-j.val) * (s : ZMod p)^k * (q.U t*q.F - q.F*q.U t) i j := by
  simp only [Matrix.sub_apply,Matrix.mul_apply,mul_sub,Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro l _
    by_cases e : j.val = l.val+k
    · rw [q.raw s t i l (by omega),show i.val-l.val=i.val-j.val+k by omega,pow_add,mul_assoc]
    simp [F,e]
  apply sum_congr rfl
  intro l _
  by_cases e : l.val = i.val+k
  · rw [q.raw s t l j (by omega),show l.val-j.val=i.val-j.val+k by omega,pow_add]
    ring
  simp [F,e]

lemma linearTerm (t : ZMod p) : gap (k+1) (q.U t-1-t • q.X) := by
  intro i j h
  have hk := q.d.pos
  by_cases e : i.val = j.val+k
  · rw [Matrix.sub_apply,Matrix.sub_apply,one_apply_ne (by omega),sub_zero,Matrix.smul_apply,
      smul_eq_mul,q.step j i e,q.leading i j e,sub_self]
  rw [Matrix.sub_apply,q.low t i j (by omega)]
  simp [X,e]

set_option maxHeartbeats 800000 in
lemma transportF (t : ZMod p) :
    q.U t * q.F = (q.F + t • H n k p - (t^2) • q.X)*q.U t := by
  let D := H n k p
  let L := fun u => q.U u*q.F - q.F*q.U u - u • (D*q.U u) + (u^2) • (q.X*q.U u)
  have hp := q.hp
  have hk := q.d.pos
  have hn := q.d.lt
  have lw (u) : gap 1 (L u) := by
    let A := q.U u-1-u • q.X
    have ga := q.linearTerm u
    have e : L u = A*q.F - q.F*A - u • (D*(q.U u-1)) + (u^2) • (q.X*q.U u) := by
      dsimp only [L,A,D]
      simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.one_mul,Matrix.mul_one,smul_sub,← q.bracket]
      abel
    intro i j h
    have b : (A*q.F) i j = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro l _
      by_cases hl : j.val = l.val+k
      · rw [show A i l = 0 from ga i l (by omega),zero_mul]
      simp [F,hl]
    have c : (q.F*A) i j = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro l _
      by_cases hl : l.val = i.val+k
      · rw [show A l j = 0 from ga l j (by omega),mul_zero]
      simp [F,hl]
    simp only [e,D,H,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      diagonal_mul,b,c, (q.Xlow.mul (q.low u).lower) i j (by omega)]
    rw [show q.U u i j - (1 : Mat n p) i j = 0 from q.low u i j (by omega)]
    ring
  have hz : L t = 0 := by
    apply q.cocycle L 0 (by omega) _ lw _ t
    · intro s u
      dsimp only [L,D]
      rw [q.add]
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
        Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,q.Xcomm,q.transportH,
        add_sq,add_smul,smul_sub,smul_smul]
      rw [show u*(2*s) = 2*s*u by ring]
      abel
    intro s u i j
    by_cases h : i.val < j.val + 1
    · rw [lw _ i j h,lw _ i j h,mul_zero,mul_zero]
    dsimp only [L,D]
    rw [pow_zero,one_mul,Matrix.add_apply,Matrix.sub_apply,q.fscale s u i j (by omega),
      Matrix.add_apply,Matrix.sub_apply]
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,H,diagonal_mul,q.raw s u i j (by omega)]
    linear_combination u^2 * (s : ZMod p)^k * q.xscale s u i j
  dsimp only [L,D] at hz
  rw [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul]
  apply sub_eq_zero.mp; convert hz using 1; abel

end Param
end PascalGeneration

namespace PascalGeneration
open Matrix Finset
variable {n p k : ℕ} [Fact p.Prime]
abbrev UM (n p : ℕ) := (Mat n p)ˣ

def act {R : Type} [Monoid R] (g : Rˣ) (A : R) := (g : R) * A * ↑g⁻¹

lemma act_mul {R : Type} [Monoid R] (g h : Rˣ) (A : R) :
    act (g*h) A = act g (act h A) := by simp [act,mul_assoc]

lemma act_one {R : Type} [Monoid R] (A : R) : act 1 A = A := by simp [act]

lemma act_eq {R : Type} [Monoid R] (g : Rˣ) (A B : R) :
    act g A = B ↔ (g : R)*A = B*g := by
  constructor
  · rintro rfl; simp [act,mul_assoc]
  intro h; simp [act,h,mul_assoc]

lemma block.one (n p k : ℕ) [Fact p.Prime] : block k (1 : Mat n p) := by
  intro i j h
  by_cases e : i = j
  · rw [e]
  exact False.elim (h (one_apply_ne e))

lemma block.inv {g : UM n p} (h : block k (g : Mat n p)) : block k (↑g⁻¹ : Mat n p) := by
  obtain ⟨m,hm,e⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have eq : g⁻¹ = g^l := by rw [inv_eq_iff_mul_eq_one,← pow_succ',e]
  rw [eq,Units.val_pow_eq_pow_val]
  clear e eq hm
  induction l with
  | zero => rw [pow_zero]; exact block.one _ _ _
  | succ l ih => rw [pow_succ]; exact ih.mul h

def rot (n : ℕ) (r : (ZMod p)ˣ) : UM n p where
  val := diagonal fun i => (r : ZMod p)^i.val
  inv := diagonal fun i => ((r : ZMod p)^i.val)⁻¹
  val_inv := by rw [diagonal_mul_diagonal]; simp [-ZMod.inv_coe_unit,r.ne_zero]
  inv_val := by rw [diagonal_mul_diagonal]; simp [-ZMod.inv_coe_unit,r.ne_zero]

lemma rotAct (r : (ZMod p)ˣ) (A : Mat n p) :
    act (rot n r) A = scaleM (tor n r) A := by
  ext i j
  change (diagonal (fun l : Fin n => (r : ZMod p)^l.val)*A*diagonal (fun l : Fin n => ((r : ZMod p)^l.val)⁻¹)) i j = _
  rw [mul_diagonal,diagonal_mul]; rfl

lemma rotMul (r s : (ZMod p)ˣ) : rot n (r*s) = rot n r * rot n s := by
  apply Units.ext
  simp [rot,diagonal_mul_diagonal,mul_pow]

lemma rotOne : rot n (1 : (ZMod p)ˣ) = 1 := by apply Units.ext; simp [rot]
lemma rotInv (r : (ZMod p)ˣ) : (rot n r)⁻¹ = rot n r⁻¹ := by
  rw [inv_eq_iff_mul_eq_one,← rotMul,mul_inv_cancel,rotOne]

def gang (n p k : ℕ) [Fact p.Prime] : Subgroup (UM n p) where
  carrier := {g : UM n p | block k g.val ∧ ∃ r : (ZMod p)ˣ, (g*rot n r).val ∈ generated n p}
  one_mem' := ⟨block.one _ _ _,1,by rw [one_mul,rotOne]; exact (generated _ _).one_mem⟩
  mul_mem' := by
    rintro g h ⟨bg,r,mg⟩ ⟨bh,s,mh⟩
    refine ⟨bg.mul bh,r*s,?_⟩
    have he := scaleM_mem r⁻¹ mh
    rw [← rotAct,← rotInv,act] at he
    have ht := (generated n p).mul_mem mg he
    simp only [Units.val_mul, inv_inv, mul_assoc, Units.mul_inv_cancel_left] at ht
    rw [mul_comm r s,rotMul]; simpa only [Units.val_mul,mul_assoc] using ht
  inv_mem' := by
    rintro g ⟨bg,r,mg⟩
    refine ⟨bg.inv,r⁻¹,?_⟩
    have hi : (↑(g * rot n r)⁻¹ : Mat n p) ∈ generated n p := by
      have e : (↑(g * rot n r)⁻¹ : Mat n p) = (↑(g * rot n r) : Mat n p)⁻¹ :=
        Matrix.inv_eq_left_inv (Units.inv_mul _ ) |>.symm
      rw [e]; exact inv_mem mg
    have h := scaleM_mem r hi
    rw [← rotAct,act, _root_.mul_inv_rev] at h; rw [← rotInv]
    simpa only [Units.val_mul, mul_assoc,Units.mul_inv_cancel_left] using h

lemma gangGen {g : UM n p} (b : block k (g : Mat n p)) (m : (g : Mat n p) ∈ generated n p) :
    g ∈ gang n p k := ⟨b,1,by rw [rotOne,mul_one];exact m⟩

lemma gangRot (r : (ZMod p)ˣ) : rot n r ∈ gang n p k := by
  refine ⟨?_,r⁻¹,?_⟩
  · intro i j h
    by_cases e : i = j
    · rw [e]
    exact False.elim (h (diagonal_apply_ne _ e))
  rw [←rotMul,mul_inv_cancel,rotOne]; exact (generated _ _).one_mem

lemma act_mem {g : UM n p} (hg : g ∈ gang n p k) {A : Mat n p} (ma : A ∈ generated n p) :
    act g A ∈ generated n p := by
  obtain ⟨_,r,m⟩ := hg
  have hi : (↑(g*rot n r)⁻¹ : Mat n p) ∈ generated n p := by
    rw [← Matrix.inv_eq_left_inv (Units.inv_mul (g*rot n r))]
    exact inv_mem m
  rw [← mul_inv_cancel_right g (rot n r), act_mul,rotInv,rotAct]
  exact (generated n p).mul_mem ((generated n p).mul_mem m (scaleM_mem _ ma)) hi

namespace Param
variable (q : Param n p k)

def u (t : ZMod p) : UM n p where
  val := q.U t
  inv := q.U (-t)
  val_inv := by rw [← q.add,add_neg_cancel,q.zero]
  inv_val := by rw [← q.add,neg_add_cancel,q.zero]

lemma uadd (s t) : q.u (s+t) = q.u s*q.u t := Units.ext (q.add s t)
lemma uzero : q.u 0 = 1 := Units.ext q.zero
lemma upow (t) (m : ℕ) : q.u t ^ m = q.u (m*t) := by
  induction m with
  | zero => simp [q.uzero]
  | succ m ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,q.uadd]
lemma up (t) : q.u t ^ p = 1 := by rw [q.upow,ZMod.natCast_self,zero_mul,q.uzero]
lemma umem (t) : q.u t ∈ gang n p k := gangGen (q.blockU t) (q.mem t)

def v (t : ZMod p) : UM n p where
  val := (q.U t)ᵀ
  inv := (q.U (-t))ᵀ
  val_inv := by rw [← transpose_mul,← q.add,neg_add_cancel,q.zero,transpose_one]
  inv_val := by rw [← transpose_mul,← q.add,add_neg_cancel,q.zero,transpose_one]

lemma vmem (t) : q.v t ∈ gang n p k :=
  gangGen (fun i j h => (q.blockU t j i h).symm) (transpose_mem (q.mem t))

end Param
end PascalGeneration

open Matrix Finset
namespace PascalGeneration
variable {n p k : ℕ} [Fact p.Prime]

lemma sameLevel {i j : ℕ} (e : i % k = j % k) (h : i < j+k) (h' : j ≤ i) : i = j := by
  by_contra he
  have h1 := Nat.mul_le_mul_left k (show j/k+1 ≤ i/k from divStrict e.symm (by omega))
  rw [Nat.mul_add,mul_one] at h1
  have := Nat.mod_add_div i k
  have := Nat.mod_add_div j k
  omega

lemma block.gapped {A : Mat n p} (b : block k A) (ga : gap 0 A)
    (d : ∀ i, A i i = 1) : gap k (A-1) := by
  intro i j h
  by_cases e : i = j
  · subst j; simp [d]
  rw [Matrix.sub_apply,one_apply_ne e,sub_zero]
  by_contra he
  exact e (Fin.ext (sameLevel (b i j he) h (le_of_not_gt fun hh => he (ga i j hh))))

lemma gap.powDiag {A : Mat n p} (a : gap 0 A) (i : Fin n) (m : ℕ) :
    gap 0 (A^m) ∧ (A^m) i i = (A i i)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact ⟨gap_one,one_apply_eq _⟩
  | succ m ih => rw [pow_succ,pow_succ,ih.1.leading a i i i rfl rfl,ih.2]; exact ⟨ih.1.mul a,rfl⟩

namespace Param
variable (q : Param n p k)

lemma Uinj : Function.Injective q.U := by
  let a : Fin n := ⟨k,q.d.lt⟩
  let b : Fin n := ⟨0,lt_trans q.d.pos q.d.lt⟩
  have e (t) : q.U t a b = t := by
    rw [q.leading a b (show k=0+k by omega),q.atK a b rfl rfl,mul_one]
  intro s t h
  rw [← e s,h,e]

lemma actU {g : UM n p} {c : ZMod p} (e : act g (q.U 1) = q.U c) (t) :
    act g (q.U t) = q.U (c*t) := by
  have eq (m : ℕ) : act g (q.U m) = q.U (c*m) := by
    induction m with
    | zero => simp [q.zero,act]
    | succ m ih =>
      rw [Nat.cast_succ,mul_add,mul_one,q.add,q.add,← ih,← e]
      simp only [act,mul_assoc,Units.inv_mul_cancel_left]
  simpa using eq t.val

lemma actX {g : UM n p} {c : ZMod p} (e : act g (q.U 1) = q.U c) :
    g.val*q.X = (c • q.X)*g.val := by
  have hp := q.hp
  have hk := q.d.lt
  have eq (a : ZMod p) : (∑ s : (ZMod p)ˣ, weight p k s • q.U ((s : ZMod p)^k*a)) = a • q.X := by
    ext i j
    rw [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases h : j.val ≤ i.val
    · simp only [Matrix.smul_apply,smul_eq_mul,q.raw _ _ _ _ h, ← mul_assoc, ← sum_mul,
        moment k _ (by omega) (by omega : i.val-j.val < p-1),X,of_apply]
      by_cases he : i.val = j.val+k
      · rw [if_pos he,if_pos (by omega),one_mul,q.leading _ _ he]
      rw [if_neg he,if_neg (by omega),zero_mul,mul_zero]
    have := q.d.pos
    simp [X,q.below _ i j (by omega) (by omega),show i.val ≠ j.val+k by omega]
  have e1 := eq 1
  rw [one_smul] at e1
  rw [← eq c,← e1, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,mul_one,mul_comm _ c,
    (act_eq _ _ _).mp (q.actU e _)]

lemma lower {g : UM n p} (bg : block k g.val) {c : ZMod p}
    (e : act g (q.U 1) = q.U c) : gap 0 g.val := by
  have he := q.actX e
  have hk := q.d.pos
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro j hij
    by_contra hne
    have hj : k ≤ j.val := by
      by_contra h
      have := bg i j hne
      rw [Nat.mod_eq_of_lt (by omega : i.val < k),Nat.mod_eq_of_lt (by omega : j.val < k)] at this
      omega
    let l : Fin n := ⟨j.val-k,by omega⟩
    have hl : j.val = l.val+k := by simp [l,Nat.sub_add_cancel hj]
    apply mul_ne_zero hne (q.nz j l hl)
    have hh : (g.val*q.X) i l = g.val i j * q.X j l := by
      rw [Matrix.mul_apply,sum_eq_single j]
      · intro b _ hb
        simp [X,show b.val ≠ l.val+k by omega]
      simp
    rw [← hh,he,Matrix.smul_mul,Matrix.smul_apply,Matrix.mul_apply]
    suffices ∑ b, q.X i b * g.val b l = 0 by rw [this,smul_zero]
    apply sum_eq_zero
    intro b _
    by_cases h : i.val = b.val+k
    · rw [ih b (by omega) l (by omega),mul_zero]
    simp [X,h]

lemma central {g : UM n p} (bg : block k g.val) (mg : g.val ∈ generated n p)
    (ep : g^p = 1) {c : ZMod p} (e : act g (q.U 1) = q.U c) : ∃ t, g.val = q.U t := by
  have l := q.lower bg e
  apply q.full _ mg (bg.gapped l _)
  intro i
  have h := (l.powDiag i p).2
  rw [← Units.val_pow_eq_pow_val,ep,Units.val_one,one_apply_eq,ZMod.pow_card] at h
  exact h.symm

include q in
lemma diagonalize [NeZero n] {g : UM n p} (hg : g ∈ gang n p k) (l : gap 0 g.val)
    (a : Fin n) (ha : a.val = k) (az : g.val a 0 = 0) :
    ∀ i j, i ≠ j → g.val i j = 0 := by
  obtain ⟨bg,s,ms⟩ := hg
  let A := (g*rot n s).val
  have ap (i j : Fin n) : A i j = g.val i j * (s : ZMod p)^j.val := by
    dsimp only [A,Units.val_mul,rot]
    rw [mul_diagonal]
  have ga : gap 0 A := fun i j h => by rw [ap,l i j h,zero_mul]
  have hk := q.d.pos
  have hp := q.hp
  have hs (r : (ZMod p)ˣ) : scaleM (tor n r) A = A := by
    let B := scaleM (tor n r) A
    have gb : gap k (B-A) := by
      intro i j h
      by_cases e : i = j
      · subst j; simp [B,scaleM,tor,-ZMod.inv_coe_unit, mul_right_comm _ (A i i),r.ne_zero]
      have hz : g.val i j = 0 := by
        by_contra he
        exact e (Fin.ext (sameLevel (bg i j he) h (le_of_not_gt fun hh => he (l i j hh))))
      simp [-ZMod.inv_coe_unit,B,scaleM,ap,hz]
    have gz : (B-A) a 0 = 0 := by simp [-ZMod.inv_coe_unit,B,scaleM,ap,az]
    have hd : IsUnit A.det := by rw [det_of_mem ms]; exact isUnit_one
    have h := gb.mul (ga.inv ms)
    have e := gb.leading (ga.inv ms) a 0 0 (by simpa) rfl
    rw [gz,zero_mul] at e
    rw [Matrix.sub_mul,Matrix.mul_nonsing_inv A hd] at h e
    have hu := q.d.first hp ((generated _ _).mul_mem (scaleM_mem r ms) (inv_mem ms)) h a ha e
    have hz := congrArg (· * A) hu
    rwa [Matrix.nonsing_inv_mul_cancel_right _ _ hd,one_mul] at hz
  intro i j he
  have hz : A i j = 0 := by
    apply separate (a := i.val) (b := j.val) (by omega) (by omega) (by omega)
    intro r
    have h := congrArg (fun C : Mat n p => C i j) (hs r)
    simp only [scaleM,tor,of_apply,Units.val_pow_eq_pow_val] at h
    rw [mul_comm ((r : ZMod p)^j.val)]
    exact ((eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ r.ne_zero)).mp h.symm).symm
  rw [ap] at hz
  exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ s.ne_zero)

lemma normal {g : UM n p} (hg : g ∈ gang n p k) {c : ZMod p}
    (e : act g (q.U 1) = q.U c) :
    ∃ t : ZMod p, (∀ i j, i ≠ j → (q.u t * g).val i j = 0) ∧
      (q.u t * g).val*q.X = (c • q.X)*(q.u t * g).val := by
  have hk := q.d.pos
  have hkn := q.d.lt
  let : NeZero n := ⟨by omega⟩
  let a : Fin n := ⟨k,hkn⟩
  have ha : a.val = k := rfl
  have h0 : (0 : Fin n).val = 0 := rfl
  have l := q.lower hg.1 e
  have h : g.val 0 0 ≠ 0 := by
    intro hz
    have h1 : (g.val * ↑g⁻¹) 0 0 = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro j _
      by_cases hj : j = 0
      · rw [hj,hz,zero_mul]
      rw [l _ _ (by omega),zero_mul]
    rw [Units.mul_inv,one_apply_eq] at h1
    exact one_ne_zero h1
  let t := -g.val a 0 / g.val 0 0
  have eg : act (q.u t*g) (q.U 1) = q.U c := by
    rw [act_mul,e,act_eq]
    change q.U t*q.U c = q.U c*q.U t
    rw [← q.add,← q.add,add_comm]
  refine ⟨t,q.diagonalize ((gang _ _ _).mul_mem (q.umem t) hg) ((q.low t).lower.mul l) a ha ?_,
    q.actX eg⟩
  have eq := (q.low t).leading l a 0 0 (by omega) rfl
  rw [Matrix.sub_mul,one_mul,Matrix.sub_apply,Matrix.sub_apply,one_apply_ne (by omega),
    sub_zero,q.leading a 0 (by omega),q.atK _ _ ha h0,mul_one,div_mul_cancel₀ _ h] at eq
  change (q.U t*g.val) a 0 = 0
  linear_combination eq
end Param
end PascalGeneration

namespace PascalGeneration
open Matrix Finset
open scoped Kronecker
variable {n p k : ℕ} [Fact p.Prime]
abbrev Idx (n : ℕ) := Fin n × Fin n
abbrev Sq (n p : ℕ) := Matrix (Idx n) (Idx n) (ZMod p)

def both (g : UM n p) : (Sq n p)ˣ where
  val := g.val ⊗ₖ g.val
  inv := g.inv ⊗ₖ g.inv
  val_inv := by rw [← mul_kronecker_mul,g.val_inv,one_kronecker_one]
  inv_val := by rw [← mul_kronecker_mul,g.inv_val,one_kronecker_one]

lemma bothMul (g h : UM n p) : both (g*h) = both g*both h := by
  apply Units.ext
  simp only [both,Units.val_mul,mul_kronecker_mul]

lemma bothOne : both (1 : UM n p) = 1 := by
  apply Units.ext
  simp [both]

def cas (X F H : Mat n p) := X ⊗ₖ F + X ⊗ₖ F + F ⊗ₖ X + F ⊗ₖ X + H ⊗ₖ H

lemma casAct (g : UM n p) (X F H : Mat n p) :
    act (both g) (cas X F H) = cas (act g X) (act g F) (act g H) := by
  change (g.val ⊗ₖ g.val)*cas X F H*(g.inv ⊗ₖ g.inv) = _
  simp only [cas,Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul]
  rfl

namespace Param
variable (q : Param n p k)

def Q := cas q.X q.F (H n k p)

lemma Qfix (t) : act (both (q.u t)) q.Q = q.Q := by
  have hx : act (q.u t) q.X = q.X := (act_eq _ _ _).mpr (q.Xcomm t)
  have hh : act (q.u t) (H n k p) = H n k p - (2*t) • q.X :=
    (act_eq _ _ _).mpr (q.transportH t)
  have hf : act (q.u t) q.F = q.F + t • H n k p - t^2 • q.X :=
    (act_eq _ _ _).mpr (q.transportF t)
  rw [Q,casAct,hx,hh,hf]
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [cas,Matrix.add_apply,kronecker_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma Qdiag {g : UM n p} (d : ∀ i j, i ≠ j → g.val i j = 0)
    {c : ZMod p} (hc : c ≠ 0) (h : g.val*q.X = (c • q.X)*g.val) :
    act (both g) q.Q = q.Q := by
  have eq : g.val = diagonal (fun i => g.val i i) := by
    ext i j; by_cases e : i = j
    · subst j; rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ e,d i j e]
  have hh : act g (H n k p) = H n k p := by
    rw [act_eq,H]
    change g.val * _ = _ * g.val
    rw [eq,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm]
  have hf : act g q.F = c⁻¹ • q.F := by
    rw [act_eq]
    change g.val * _ = _ * g.val
    rw [eq]
    ext i j
    rw [diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
    by_cases e : j.val = i.val+k
    · have he := h
      rw [eq] at he
      have he' := congrArg (fun A : Mat n p => A j i) he
      simp only [diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul] at he'
      have hji : g.val j j = c * g.val i i := by
        apply mul_right_cancel₀ (q.nz j i e)
        linear_combination he'
      rw [hji]
      field_simp
    simp [F,e]
  rw [Q,casAct,hh,hf,(act_eq _ _ _).mpr h]
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [cas,Matrix.add_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp

end Param
end PascalGeneration

open Matrix Finset
open scoped Kronecker
namespace PascalGeneration
variable {n p k : ℕ} [Fact p.Prime]

def pushPair (g : UM n p) (x : Set (Mat n p) × Sq n p) :=
  (act g '' x.1, act (both g) x.2)

lemma push_mul (g h : UM n p) (x : Set (Mat n p) × Sq n p) :
    pushPair (g*h) x = pushPair g (pushPair h x) := by
  simp only [pushPair,bothMul,act_mul,Set.image_image]

lemma push_one (x : Set (Mat n p) × Sq n p) : pushPair 1 x = x := by
  simp [pushPair,bothOne,act_one]

namespace Param
variable (q : Param n p k)

def seed := (Set.range q.U,q.Q)

lemma stable {g : UM n p} (hg : g ∈ gang n p k) {c : ZMod p}
    (e : act g (q.U 1) = q.U c) : pushPair g q.seed = q.seed := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [q.zero,act_eq,one_mul] at e
    apply one_ne_zero (α := ZMod p)
    apply q.Uinj
    rw [q.zero]
    exact g.isUnit.mul_left_cancel (by rw [e,mul_one])
  obtain ⟨t,d,h⟩ := q.normal hg e
  have hh := q.Qdiag d hc h
  rw [bothMul,act_mul] at hh
  apply Prod.ext
  · change act g '' Set.range q.U = Set.range q.U
    ext x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨_,(q.actU e a).symm⟩
    rintro ⟨a,rfl⟩
    exact ⟨_,⟨a/c,rfl⟩,by rw [q.actU e,mul_div_cancel₀ _ hc]⟩
  change act (both g) q.Q = q.Q
  apply_fun act (both (q.u t))⁻¹ at hh
  rw [← act_mul,inv_mul_cancel,act_one] at hh
  rw [hh,← q.Qfix t,← act_mul,inv_mul_cancel,act_one]
  exact (q.Qfix t).symm

lemma seedFix (t) : pushPair (q.u t) q.seed = q.seed := by
  apply q.stable (q.umem t) (c := 1)
  rw [act_eq]
  change q.U t*q.U 1 = q.U 1*q.U t
  rw [← q.add, ← q.add,add_comm]

def Space := {x : Set (Mat n p) × Sq n p // ∃ g ∈ gang n p k, x = pushPair g q.seed}

noncomputable instance finiteSpace : Fintype q.Space := by
  classical
  unfold Space
  exact Fintype.ofFinite _

def origin : q.Space := ⟨q.seed,1,(gang _ _ _).one_mem,(push_one _).symm⟩

def move (g : UM n p) (hg : g ∈ gang n p k) (x : q.Space) : q.Space :=
  ⟨pushPair g x.val,by
    obtain ⟨h,hh,he⟩ := x.property
    exact ⟨g*h,(gang _ _ _).mul_mem hg hh,by rw [he,push_mul]⟩⟩

def perm (g : UM n p) (hg : g ∈ gang n p k) : Equiv.Perm q.Space where
  toFun := q.move g hg
  invFun := q.move g⁻¹ ((gang _ _ _).inv_mem hg)
  left_inv x := Subtype.ext (show pushPair g⁻¹ (pushPair g x.val) = x.val by
    rw [← push_mul,inv_mul_cancel,push_one])
  right_inv x := Subtype.ext (show pushPair g (pushPair g⁻¹ x.val) = x.val by
    rw [← push_mul,mul_inv_cancel,push_one])

instance action : AddAction (ZMod p) q.Space where
  vadd t := q.move (q.u t) (q.umem t)
  zero_vadd x := Subtype.ext (show pushPair (q.u 0) x.val = x.val by rw [q.uzero,push_one])
  add_vadd s t x := Subtype.ext (show pushPair (q.u (s+t)) x.val =
    pushPair (q.u s) (pushPair (q.u t) x.val) by rw [q.uadd,push_mul])

lemma originFix (t : ZMod p) : t +ᵥ q.origin = q.origin := Subtype.ext (q.seedFix t)

lemma uniqueFix (x : q.Space) (e : (1 : ZMod p) +ᵥ x = x) : x = q.origin := by
  obtain ⟨g,hg,hx⟩ := x.property
  have he : pushPair (q.u 1) x.val = x.val := congrArg Subtype.val e
  let z := g⁻¹*q.u 1*g
  have hgi := (gang _ _ _).inv_mem hg
  have hz : z ∈ gang n p k := (gang _ _ _).mul_mem ((gang _ _ _).mul_mem hgi (q.umem 1)) hg
  have hzs : pushPair z q.seed = q.seed := by
    dsimp only [z]
    rw [push_mul,push_mul,← hx,he,hx,←push_mul,inv_mul_cancel,push_one]
  have eq : act z '' Set.range q.U = Set.range q.U := congrArg Prod.fst hzs
  have hmem : act z (q.U 1) ∈ Set.range q.U := by
    rw [← eq]; exact ⟨_,⟨1,rfl⟩,rfl⟩
  obtain ⟨c,hc⟩ := hmem
  have mz : z.val ∈ generated n p := by
    have m := act_mem hgi (q.mem 1)
    rw [act,inv_inv] at m
    exact m
  have hp : z^p = 1 := by
    dsimp only [z]
    have h : g⁻¹*q.u 1*g = g⁻¹*q.u 1*(g⁻¹)⁻¹ := by rw [inv_inv]
    rw [h,conj_pow,q.up,mul_one,mul_inv_cancel]
  obtain ⟨t,ht⟩ := q.central hz.1 mz hp hc.symm
  have eq' : act g⁻¹ (q.U 1) = q.U t := by rw [act,inv_inv]; exact ht
  have f := q.stable hgi eq'
  apply Subtype.ext
  change x.val = q.seed
  rw [hx,← f,← push_mul,mul_inv_cancel,push_one]
  exact f.symm

lemma free (x : q.Space) (h : x ≠ q.origin) : Function.Injective (fun t : ZMod p => t +ᵥ x) := by
  intro a b e
  change a +ᵥ x = b +ᵥ x at e
  by_contra hn
  have hf (m : ℕ) : ((m : ZMod p)*(a-b)) +ᵥ x = x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm,add_vadd,ih,sub_eq_neg_add,add_vadd,e,neg_vadd_vadd]
  apply h
  apply q.uniqueFix
  simpa [sub_ne_zero.mpr hn] using hf ((a-b)⁻¹).val

def T (x : q.Space) := x.val.2

lemma Tmove (g : UM n p) (hg : g ∈ gang n p k) (x : q.Space) :
    q.T (q.perm g hg x) = act (both g) (q.T x) := rfl

lemma Tadd (t : ZMod p) (x : q.Space) :
    q.T (t +ᵥ x) = act (both (q.u t)) (q.T x) := rfl

noncomputable def total := ∑ x : q.Space, q.T x

lemma invariant (g : UM n p) (hg : g ∈ gang n p k) :
    (g.val ⊗ₖ g.val)*q.total = q.total*(g.val ⊗ₖ g.val) := by
  apply (act_eq (both g) q.total q.total).mp
  rw [total,act,Finset.mul_sum,Finset.sum_mul]
  exact Equiv.sum_comp (q.perm g hg) q.T
end Param
end PascalGeneration
open Matrix Finset
open scoped Kronecker
namespace PascalGeneration
variable {n p k : ℕ} [Fact p.Prime]

def deg {n : ℕ} (i : Idx n) := i.1.val+i.2.val
def liftM (A : Mat n p) : Sq n p := A ⊗ₖ (1 : Mat n p) + (1 : Mat n p) ⊗ₖ A

lemma liftEntry (A : Mat n p) (i j : Idx n) :
    liftM A i j = A i.1 j.1 * (1 : Mat n p) i.2 j.2 + (1 : Mat n p) i.1 j.1 * A i.2 j.2 := by
  rcases i with ⟨_,_⟩; rcases j with ⟨_,_⟩
  rw [liftM,Matrix.add_apply,kronecker_apply,kronecker_apply]

lemma polySum {ι : Type} [Fintype ι] {f : ι → ZMod p → ZMod p}
    (h : ∀ i, ∃ c : ℕ → ZMod p, ∀ t, f i t = ∑ d ∈ range (p-1), c d * t^d) :
    ∃ c : ℕ → ZMod p, ∀ t, (∑ i, f i t) = ∑ d ∈ range (p-1), c d*t^d := by
  choose c hc using h
  refine ⟨fun d => ∑ i, c i d,fun t => ?_⟩
  simp only [hc,Finset.sum_mul]
  rw [sum_comm]

lemma polyMono (a : ZMod p) (d : ℕ) (h : a ≠ 0 → d < p-1) :
    ∃ c : ℕ → ZMod p, ∀ t, a*t^d = ∑ j ∈ range (p-1), c j * t^j := by
  by_cases ha : a = 0
  · exact ⟨fun _ => 0,by simp [ha]⟩
  refine ⟨fun j => if j = d then a else 0,fun t => ?_⟩
  simp [ite_mul,h ha]

namespace Param
variable (q : Param n p k)

def depth (k : ℕ) (i j : Idx n) :=
  (i.1.val/k-j.1.val/k)+(i.2.val/k-j.2.val/k)

def pairU (t) := q.U t ⊗ₖ q.U t

lemma pairEntry (t) (i j : Idx n) : q.pairU t i j = q.pairU 1 i j * t^depth k i j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  rw [pairU,pairU,kronecker_apply,kronecker_apply,depth,pow_add,q.entry a c t,q.entry b d t]
  dsimp; ring

lemma sizeStep {i j : Fin n} (h : q.U 1 i j ≠ 0) :
    i.val = j.val + (i.val/k-j.val/k)*k := by
  have hk := q.d.pos
  have hl : j.val ≤ i.val := le_of_not_gt fun e => h (q.below _ _ _ (by omega) (by omega))
  have he := q.blockU _ i j h
  have h1 := Nat.mod_add_div i.val k
  have h2 := Nat.mod_add_div j.val k
  rw [Nat.mul_comm _ k,Nat.mul_sub]
  omega

lemma sizePair {i j : Idx n} (h : q.pairU 1 i j ≠ 0) :
    deg i = deg j + depth k i j * k := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  rw [pairU, kronecker_apply] at h
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp h
  have := q.sizeStep u
  have := q.sizeStep v
  simp only [deg,depth,Nat.add_mul]
  omega

lemma same (hk : 2 ≤ k) (i j : Idx n) (e : deg i = deg j) :
    q.total i j = q.Q i j := by
  have hp := q.hp
  rw [total,Matrix.sum_apply]
  apply polynomial_orbit_sum q.origin q.originFix q.free (fun x => q.T x i j)
  intro x _
  have he (t : ZMod p) : q.T (t +ᵥ x) = q.pairU t * q.T x * q.pairU (-t) := q.Tadd _ _
  simp only [he,Matrix.mul_apply,Finset.sum_mul]
  apply polySum
  intro b
  apply polySum
  intro a
  let d := depth k i a
  let f := depth k b j
  let v := q.pairU 1 i a * q.T x a b * q.pairU 1 b j * (-1)^f
  have hv : v ≠ 0 → d+f < p-1 := by
    intro hv
    have ha : q.pairU 1 i a ≠ 0 := fun hh => hv (by simp [v,hh])
    have hb : q.pairU 1 b j ≠ 0 := fun hh => hv (by simp [v,hh])
    have h1 : deg i = deg a+d*k := q.sizePair ha
    have h2 : deg b = deg j+f*k := q.sizePair hb
    have h3 := Nat.mul_le_mul_left (d+f) hk
    rw [Nat.add_mul _ _ k] at h3
    have h4 : deg b < n+n-1 := by unfold deg; omega
    omega
  obtain ⟨c,hc⟩ := polyMono v _ hv
  refine ⟨c,fun t => ?_⟩
  rw [← hc,q.pairEntry t,q.pairEntry (-t),pow_add,neg_eq_neg_one_mul t,mul_pow]
  dsimp only [v,d,f]
  ring

lemma liftSupport (i j : Idx n) (h : liftM q.X i j ≠ 0) : deg i = deg j + k := by
  rw [liftEntry] at h
  by_contra e
  unfold deg at e
  apply h
  simp only [X,of_apply,one_apply]
  split_ifs <;> first | omega | simp

lemma liftAt (i j : Idx n) (h : deg i = deg j + k) :
    liftM q.X i j = q.pairU 1 i j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  simp only [deg] at h
  rw [liftEntry,pairU,kronecker_apply]
  dsimp only
  have hk := q.d.pos
  by_cases e : a = c
  · subst c
    rw [q.step d b (by omega),one_apply_eq,q.diag,one_mul,
      one_apply_ne (by omega : b ≠ d),mul_zero,zero_add]
  by_cases f : b = d
  · subst d
    rw [q.step c a (by omega),one_apply_eq,q.diag,mul_one,one_apply_ne e,
      zero_mul,add_zero]
  rw [one_apply_ne e,one_apply_ne f,mul_zero,zero_mul,add_zero]
  by_cases g : a.val < c.val+k
  · rw [q.below _ a c g e,zero_mul]
  rw [q.below _ b d (by omega) f,mul_zero]

lemma liftCoeff (hk : 2 ≤ k) :
    (∑ s : (ZMod p)ˣ, weight p 1 s • q.pairU s) = liftM q.X := by
  have hp := q.hp
  have hn := q.d.lt
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul]
  conv_lhs => enter [2,s]; rw [q.pairEntry s i j]
  by_cases h : q.pairU 1 i j = 0
  · simp only [h,zero_mul,mul_zero,sum_const_zero]
    by_contra e
    exact e ((q.liftAt i j (q.liftSupport i j (Ne.symm e))).trans h).symm
  have he := q.sizePair h
  have hd : depth k i j < p-1 := by
    have := Nat.mul_le_mul_left (depth k i j) hk
    unfold deg at he
    omega
  simp_rw [mul_left_comm (weight p 1 _) (q.pairU 1 i j), ← Finset.mul_sum,
    moment 1 _ (by omega) hd]
  split
  next e =>
    rw [e,one_mul] at he
    rw [mul_one,q.liftAt _ _ he]
  next e =>
    rw [mul_zero]
    by_contra h'
    have h1 := q.liftSupport i j (Ne.symm h')
    apply e
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < k)
    omega

lemma transposeComm (hk : 2 ≤ k) :
    (liftM q.X)ᵀ * q.total = q.total * (liftM q.X)ᵀ := by
  rw [← q.liftCoeff hk,Matrix.transpose_sum,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg (fun A => (weight p 1 s) • A) (q.invariant (q.v s) (q.vmem s))

lemma partComm (hk : 2 ≤ k) (i j : Idx n) (h : deg j = deg i+k) :
    ((liftM q.X)ᵀ*q.Q) i j = (q.Q*(liftM q.X)ᵀ) i j := by
  have l : ((liftM q.X)ᵀ*q.Q) i j = ((liftM q.X)ᵀ*q.total) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [transpose_apply]
    by_cases he : liftM q.X a i = 0
    · rw [he,zero_mul,zero_mul]
    rw [q.same hk a j ((q.liftSupport a i he).trans h.symm)]
  rw [l,q.transposeComm hk,Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [transpose_apply]
  by_cases he : liftM q.X j a = 0
  · rw [he,mul_zero,mul_zero]
  have := q.liftSupport j a he
  rw [q.same hk i a (by omega)]

lemma liftT (A : Mat n p) : (liftM A)ᵀ = liftM Aᵀ := by
  ext i j
  rw [transpose_apply,liftEntry,liftEntry,transpose_apply,transpose_apply,
    one_apply,one_apply,one_apply,one_apply]
  split_ifs <;> grind

lemma matchEq (hk : 2 ≤ k) (i j : Fin n) (h : j.val = i.val+k) :
    (chainWeight n k i.val : ZMod p) = (↑((n-1)/k) : ZMod p) * q.X j i ^ 2 := by
  have hp := q.hp
  have hn := q.d.lt
  let o : Fin n := ⟨0,by omega⟩
  let a : Fin n := ⟨k,hn⟩
  have ho : o.val = 0 := rfl
  have ha : a.val = k := rfl
  have hx : q.X a o = 1 := by rw [q.step _ _ (by omega),q.atK a o ha ho]
  have hz (l : Fin n) : q.X l l = 0 := q.Xlow l l (by omega)
  have hzz (l : Fin n) : q.F l l = 0 := by simp [F,show k ≠ 0 by omega]
  have h1 : (q.Xᵀ*q.X) o o = 1 := by
    rw [Matrix.mul_apply,sum_eq_single a,transpose_apply,hx,one_mul]
    · intro b _ hb
      simp [X,show b.val ≠ o.val+k by omega]
    simp
  have h2 : (q.X*q.Xᵀ) o o = 0 := by
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun l _ => by rw [q.Xlow o l (by omega),zero_mul]
  have he := q.partComm hk (i,o) (j,o) (by simp [deg,ho,h])
  rw [liftT] at he
  simp only [liftM,Q,cas,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_one,Matrix.add_apply,kronecker_apply,hz o,hzz o,h1,h2,H,diagonal_mul,
    mul_diagonal,diagonal_apply_ne _ (by omega : i ≠ j),diagonal_apply_eq,
    transpose_apply,q.hstep j i h] at he
  have h0 : height n k p o.val = -(↑((n-1)/k) : ZMod p) := by simp [height,ho]
  rw [h0,q.Xlow i j (by omega)] at he
  have ht : (2 : ZMod p) ≠ 0 := by simpa using cast_nonzero (by omega : 0 < 2) (by omega : 2 < p)
  have hf : q.F i j * q.X j i = (chainWeight n k i.val : ZMod p) := by
    rw [F,of_apply,if_pos h,div_mul_cancel₀ _ (q.nz _ _ h)]
  rw [← hf]
  apply mul_left_cancel₀ ht
  linear_combination q.X j i * he

include q in
lemma forceMatch (hk : 2 ≤ k) : MatchesChains n p k := by
  intro l hl
  let a : Fin n := ⟨l+k,by omega⟩
  let b : Fin n := ⟨l,by omega⟩
  let i : Fin n := ⟨l+k+1,hl⟩
  let j : Fin n := ⟨l+1,by omega⟩
  have h := q.stepRel a b i j rfl rfl rfl
  have e := q.matchEq hk b a rfl
  have f := q.matchEq hk j i (by simp [i,j]; omega)
  dsimp only [a,b,i,j] at h e f
  push_cast at h
  rw [e,f]
  linear_combination (↑((n-1)/k) : ZMod p) *
    (q.X i j * (l+1) + ((l : ZMod p)+k+1)*q.X a b) * h

end Param

theorem higher (n p k : ℕ) [Fact p.Prime] (hp : n < p) (hk : 2 ≤ k) (_ : k+1 < n)
    (d : Deepest n p k) : MatchesChains n p k := by
  obtain ⟨q⟩ := param_exists d hp
  exact q.forceMatch hk

end PascalGeneration

open Matrix Finset
open scoped Kronecker
namespace PascalGeneration
variable {n p : ℕ} [Fact p.Prime]

def Graded (C : Sq n p) := ∀ i j, deg i ≠ deg j → C i j = 0
def Modular (C : Sq n p) := ∀ i j, deg i < deg j → deg j ≠ deg i + (p-1) → C i j = 0

namespace Param
variable (q : Param n p 1)

lemma totalWeight (r : (ZMod p)ˣ) (i j : Idx n) :
    (r : ZMod p)^deg i * q.total i j = (r : ZMod p)^deg j * q.total i j := by
  have h := q.invariant (rot n r) (gangRot r)
  simp only [rot,diagonal_kronecker_diagonal] at h
  have he := congrArg (fun A : Sq n p => A i j) h
  simp only [diagonal_mul,mul_diagonal] at he
  rw [deg,deg,pow_add,pow_add,mul_comm ((r : ZMod p)^j.1.val * _) (q.total i j)]; exact he

lemma modularOf (C : Sq n p) (hw : ∀ r : (ZMod p)ˣ, ∀ i j,
    (r : ZMod p)^deg i * C i j = (r : ZMod p)^deg j * C i j) (hp : n < p) : Modular C := by
  intro i j h e
  let d := deg j-deg i
  have hd : d < p-1+(p-1) := by unfold d deg; omega
  have f (r : (ZMod p)ˣ) : (r : ZMod p)^0 * C i j = (r : ZMod p)^d * C i j := by
    apply mul_left_cancel₀ (pow_ne_zero (deg i) r.ne_zero)
    rw [pow_zero,one_mul,← mul_assoc,← pow_add,show deg i+d=deg j by omega,hw]
  by_cases g : d < p-1
  · exact separate (by omega) g (by omega) f
  apply separate (a := 0) (b := d-(p-1)) (by omega) (by omega) (by omega)
  intro r
  rw [f,pow_sub₀ _ r.ne_zero (by omega : p-1 ≤ d),ZMod.pow_card_sub_one_eq_one r.ne_zero,
    inv_one,mul_one]

lemma pairLow (i j : Idx n) (h : q.pairU 1 i j ≠ 0) :
    j.1.val ≤ i.1.val ∧ j.2.val ≤ i.2.val := by
  rcases i with ⟨a,b⟩; rcases j with ⟨c,d⟩
  rw [pairU,kronecker_apply] at h
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
  change c.val ≤ a.val ∧ d.val ≤ b.val
  exact ⟨le_of_not_gt fun e => h1 (q.below 1 a c (by omega) (by omega)),
    le_of_not_gt fun e => h2 (q.below 1 b d (by omega) (by omega))⟩

set_option maxHeartbeats 900000 in
lemma noWrap (C : Sq n p) (hw : Modular C) (hc : q.pairU 1*C = C*q.pairU 1)
    (i j : Idx n) (h : deg i < deg j) : C i j = 0 := by
  have hp := q.hp
  generalize he : 2*n-deg j+i.2.val = m
  induction m using Nat.strong_induction_on generalizing i j with
  | h m ih =>
    by_cases e : deg j = deg i + (p-1)
    swap
    · exact hw i j h e
    have hi : i.1.val+1 < n := by unfold deg at *; omega
    let a : Fin n := ⟨i.1.val+1,hi⟩
    let l : Idx n := (a,i.2)
    have ha : a.val = i.1.val+1 := rfl
    have hl : deg l = deg i+1 := by simp [l,deg,ha]; omega
    have hz : C l j = 0 := hw l j (by omega) (by omega)
    have hr : (C*q.pairU 1) l j = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro b _
      by_cases hb : q.pairU 1 b j = 0
      · rw [hb,mul_zero]
      have hh := q.pairLow b j hb
      by_cases g : b = j
      · rw [g,hz,zero_mul]
      have h' : deg j < deg b := by
        have : b.1 ≠ j.1 ∨ b.2 ≠ j.2 := by grind
        unfold deg; omega
      rw [ih (2*n-deg b+l.2.val) (by dsimp [l]; unfold deg at *; omega)
        l b (by omega) rfl,zero_mul]
    have hn : q.pairU 1 l i ≠ 0 := by
      change (q.U 1 a i.1 * q.U 1 i.2 i.2) ≠ 0
      rw [q.diag,mul_one,← q.step _ _ ha]
      exact q.nz a i.1 ha
    rw [← hc,Matrix.mul_apply,sum_eq_single i] at hr
    · exact (mul_eq_zero.mp hr).resolve_left hn
    · intro b _ hb
      by_cases g : q.pairU 1 l b = 0
      · rw [g,zero_mul]
      have hle := q.pairLow l b g
      by_cases h' : b = l
      · rw [h',hz,mul_zero]
      have hl' : deg b ≤ deg i := by
        have : b.1 ≠ l.1 ∨ b.2 ≠ l.2 := by grind
        unfold deg at *; omega
      by_cases hh : deg b < deg i
      · rw [hw b j (by omega) (by omega),mul_zero]
      have hs : b.2.val < i.2.val := by
        have : b.1 ≠ i.1 ∨ b.2 ≠ i.2 := by grind
        change _ ∧ b.2.val ≤ i.2.val at hle
        unfold deg at *; omega
      rw [ih (2*n-deg j+b.2.val) (by omega) b j (by omega) rfl,mul_zero]
    simp

lemma graded : Graded q.total := by
  have hp := q.hp
  intro i j h
  rcases lt_or_gt_of_ne h with hl | hl
  · exact q.noWrap _ (modularOf _ q.totalWeight hp) (q.invariant _ (q.umem 1)) i j hl
  have hw : Modular q.totalᵀ := modularOf _ (fun r a b => (q.totalWeight r b a).symm) hp
  have he := congrArg Matrix.transpose (q.invariant _ (q.vmem 1))
  rw [transpose_mul,transpose_mul] at he
  exact q.noWrap _ hw he.symm j i hl
end Param
end PascalGeneration

namespace PascalGeneration
open Matrix Finset
open scoped Kronecker
variable {n p : ℕ} [Fact p.Prime]
namespace Param
variable (q : Param n p 1)

lemma lifted (C : Sq n p) (hg : Graded C) (hc : q.pairU 1 * C = C * q.pairU 1) :
    liftM q.X * C = C * liftM q.X := by
  ext i j
  let a := if deg i = deg j + 1 then (1 : ZMod p) else 0
  have l : (liftM q.X*C) i j = a * (q.pairU 1*C) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases e : deg b = deg j
    · by_cases h : deg i = deg j + 1
      · rw [q.liftAt _ _ (by omega),show a = 1 by simp [a,h],one_mul]
      have hz : liftM q.X i b = 0 := by
        by_contra hh
        have := q.liftSupport i b hh
        omega
      rw [hz,show a = 0 by simp [a,h],zero_mul,zero_mul]
    rw [hg _ _ e,mul_zero,mul_zero,mul_zero]
  rw [l,hc,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases e : deg i = deg b
  · by_cases h : deg i = deg j + 1
    · rw [q.liftAt _ _ (by omega),show a = 1 by simp [a,h],one_mul]
    have hz : liftM q.X b j = 0 := by
      by_contra hh
      have := q.liftSupport b j hh
      omega
    rw [hz,show a = 0 by simp [a,h],mul_zero,zero_mul]
  rw [hg _ _ e,zero_mul,zero_mul,mul_zero]

lemma liftBoth :
    liftM q.X * q.total = q.total * liftM q.X ∧ liftM q.Xᵀ * q.total = q.total * liftM q.Xᵀ := by
  refine ⟨q.lifted _ q.graded (q.invariant _ (q.umem 1)),?_⟩
  have h := congrArg Matrix.transpose (q.invariant _ (q.vmem 1))
  rw [transpose_mul,transpose_mul] at h
  have e := congrArg Matrix.transpose
    (q.lifted q.totalᵀ (fun i j h => q.graded j i (Ne.symm h)) h.symm)
  rw [transpose_mul,transpose_mul,transpose_transpose,liftT] at e
  exact e.symm

end Param

def centralLift (C : Sq n p) (A : Mat n p) := liftM A*C = C*liftM A

namespace centralLift
variable {A B : Mat n p} {C : Sq n p}

lemma add (ha : centralLift C A) (hb : centralLift C B) : centralLift C (A+B) := by
  have h : liftM (A+B) = liftM A + liftM B := by
    rw [liftM,liftM,liftM,add_kronecker,kronecker_add]; abel
  rw [centralLift,h,Matrix.add_mul,Matrix.mul_add,ha,hb]

lemma smul (ha : centralLift C A) (a : ZMod p) : centralLift C (a • A) := by
  have h : liftM (a • A) = a • liftM A := by
    rw [liftM,liftM,smul_kronecker,kronecker_smul,smul_add]
  rw [centralLift,h,Matrix.smul_mul,Matrix.mul_smul,ha]

lemma sub (ha : centralLift C A) (hb : centralLift C B) : centralLift C (A-B) := by
  simpa [sub_eq_add_neg] using ha.add (hb.smul (-1))

lemma cancel {a : ZMod p} (ha : centralLift C (a • A)) (h : a ≠ 0) : centralLift C A := by
  simpa [smul_smul,h] using ha.smul a⁻¹

lemma bracket (ha : centralLift C A) (hb : centralLift C B) : centralLift C (A*B-B*A) := by
  have h : liftM (A*B-B*A) = liftM A * liftM B - liftM B * liftM A := by
    simp only [liftM,Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul,one_mul,mul_one]
    ext ⟨i,j⟩ ⟨a,b⟩
    simp only [Matrix.sub_apply,Matrix.add_apply,kronecker_apply]
    ring
  rw [centralLift,h,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc, hb,← Matrix.mul_assoc,ha,
    Matrix.mul_assoc C,Matrix.mul_assoc (liftM B),ha,← Matrix.mul_assoc (liftM B),hb,Matrix.mul_assoc C]

end centralLift
end PascalGeneration

namespace PascalGeneration
open Matrix Finset
open scoped Kronecker
variable {n p m : ℕ} [Fact p.Prime]

def ladder (n p m : ℕ) : Mat n p := Matrix.of fun i j =>
  if i.val = j.val+1 ∧ i.val < m then (i.val : ZMod p) else 0

lemma Param.isLadder (q : Param n p 1) : q.X = ladder n p n := by
  have hn := q.d.lt
  let a : Fin n := ⟨1,hn⟩
  let b : Fin n := ⟨0,by omega⟩
  obtain ⟨t,ht⟩ := q.full _ pascal_mem gap_pascal
  have h := congrArg (fun A : Mat n p => A a b) ht
  change (Nat.choose 1 0 : ZMod p) = q.U t a b at h
  rw [q.leading a b rfl,q.atK a b rfl rfl,mul_one,Nat.choose_zero_right,Nat.cast_one] at h
  rw [← h] at ht
  ext i j
  rw [X,of_apply,← ht,ladder,of_apply]
  by_cases e : i.val = j.val+1
  · rw [if_pos e,if_pos ⟨e,i.isLt⟩,pascal,of_apply,e,Nat.choose_succ_self_right]
  rw [if_neg e,if_neg (by tauto)]

def gradVal (m p i : ℕ) : ZMod p :=
  (if i < m then (i : ZMod p)^2 else 0) -
  (if i+1 < m then ((i : ZMod p)+1)^2 else 0)

lemma ladderGram (hm : m ≤ n) :
    ladder n p m * (ladder n p m)ᵀ - (ladder n p m)ᵀ * ladder n p m =
    diagonal (fun i => gradVal m p i.val) := by
  let A := ladder n p m
  have e (i j : Fin n) :
      (A*Aᵀ) i j = if i = j ∧ i.val < m then (i.val : ZMod p)^2 else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : i = j ∧ i.val < m ∧ i.val ≠ 0
    · obtain ⟨rfl,hi,hi'⟩ := h
      let l : Fin n := ⟨i.val-1,by omega⟩
      have hl : i.val = l.val+1 := by dsimp [l]; omega
      rw [sum_eq_single l,transpose_apply,if_pos ⟨rfl,hi⟩,sq]
      · simp only [A,ladder,of_apply,if_pos (And.intro hl hi)]
      · intro b _ hb; simp [A,ladder,show i.val ≠ b.val+1 by omega]
      simp
    rw [sum_eq_zero]
    · split_ifs with he
      · simp [show i.val = 0 by omega]
      rfl
    intro l _
    simp only [A,ladder,of_apply,transpose_apply]
    split_ifs <;> first | omega | simp
  have f (i j : Fin n) :
      (Aᵀ*A) i j = if i = j ∧ i.val+1 < m then ((i.val : ZMod p)+1)^2 else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : i = j ∧ i.val+1 < m
    · obtain ⟨rfl,hi⟩ := h
      let l : Fin n := ⟨i.val+1,by omega⟩
      have hl : l.val = i.val+1 := rfl
      rw [sum_eq_single l,transpose_apply,if_pos ⟨rfl,hi⟩,sq]
      · simp [A,ladder,hl,hi]
      · intro b _ hb; simp [A,ladder,show b.val ≠ i.val+1 by omega]
      simp
    rw [if_neg h]
    apply sum_eq_zero
    intro l _
    simp only [A,ladder,of_apply,transpose_apply]
    split_ifs <;> first | omega | simp
  ext i j
  rw [Matrix.sub_apply,e i j,f i j,diagonal_apply,gradVal]
  split_ifs <;> first | omega | simp

lemma ladderStep (hm : m+1 ≤ n) :
    let A := ladder n p (m+1)
    let D := A*Aᵀ-Aᵀ*A
    D*A-A*D + (2 : ZMod p) • A = ((m : ZMod p)+1)^2 • (A-ladder n p m) := by
  dsimp only
  rw [ladderGram hm]
  ext i j
  rw [Matrix.add_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,
    Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,smul_eq_mul]
  by_cases e : i.val = j.val+1 ∧ i.val < m+1
  · have he : (i.val : ZMod p) = (j.val : ZMod p)+1 := by rw [e.1]; push_cast; rfl
    simp only [ladder,of_apply,gradVal,if_pos e,if_pos e.2,
      if_pos (show j.val < m+1 by omega),if_pos (show j.val+1 < m+1 by omega)]
    by_cases h : i.val < m
    · rw [if_pos (by omega : i.val+1 < m+1),if_pos ⟨e.1,h⟩,he]
      ring
    rw [if_neg (by omega : ¬i.val+1 < m+1),if_neg (by omega : ¬(i.val=j.val+1 ∧ i.val < m)),
      ← show i.val = m by omega,he]
    ring
  simp only [ladder,of_apply,if_neg e,if_neg (show ¬(i.val=j.val+1 ∧ i.val < m) by omega)]; ring

lemma ladderDiff (i j : Fin n) (h : i.val = j.val+1) :
    ladder n p (i.val+1) - ladder n p i.val = (i.val : ZMod p) • single i j 1 := by
  ext a b
  simp only [Matrix.sub_apply,ladder,of_apply,Matrix.smul_apply,smul_eq_mul,single_apply]
  split_ifs <;> first | omega | (try rw [show a = i by omega]); simp

namespace centralLift
variable {C : Sq n p}

lemma lastEdge (hm : m+1 ≤ n) (hp : n < p)
    (h : centralLift C (ladder n p (m+1))) (ht : centralLift C (ladder n p (m+1))ᵀ) :
    centralLift C (ladder n p (m+1)-ladder n p m) ∧
    centralLift C (ladder n p (m+1)-ladder n p m)ᵀ := by
  have h1 : (m : ZMod p) + 1 ≠ 0 := by
    simpa using cast_nonzero (by omega : 0 < m+1) (by omega : m+1 < p)
  have h2 := pow_ne_zero 2 h1
  have e := ladderStep (p := p) hm
  dsimp only at e
  refine ⟨cancel ?_ h2,cancel ?_ h2⟩
  · rw [← e]
    exact ((h.bracket ht).bracket h).add (h.smul _)
  have f := congrArg Matrix.transpose e
  simp only [transpose_add,transpose_sub,transpose_mul,transpose_transpose,transpose_smul] at f
  rw [transpose_sub,← f]
  exact (ht.bracket (h.bracket ht)).add (ht.smul _)

lemma allLadders (hp : n < p)
    (h : centralLift C (ladder n p n)) (ht : centralLift C (ladder n p n)ᵀ) (hm : m ≤ n) :
    centralLift C (ladder n p m) ∧ centralLift C (ladder n p m)ᵀ := by
  induction hm using Nat.decreasingInduction with
  | self => exact ⟨h,ht⟩
  | of_succ m hm ih =>
    obtain ⟨a,b⟩ := lastEdge hm hp ih.1 ih.2
    rw [transpose_sub] at b
    exact ⟨by simpa using ih.1.sub a,by simpa using ih.2.sub b⟩

lemma adjacent (hp : n < p) (h : centralLift C (ladder n p n))
    (ht : centralLift C (ladder n p n)ᵀ) (i j : Fin n) (hi : i.val = j.val+1) :
    centralLift C (single i j 1) ∧ centralLift C (single j i 1) := by
  obtain ⟨a,b⟩ := allLadders hp h ht (show i.val+1 ≤ n by omega)
  obtain ⟨x,y⟩ := lastEdge i.isLt hp a b
  rw [ladderDiff i j hi] at x y
  rw [transpose_smul,transpose_single] at y
  have he := cast_nonzero (by omega : 0 < i.val) (by omega : i.val < p)
  exact ⟨cancel x he,cancel y he⟩

lemma off (hp : n < p) (h : centralLift C (ladder n p n))
    (ht : centralLift C (ladder n p n)ᵀ) (i j : Fin n) (hi : j.val < i.val) :
    centralLift C (single i j 1) ∧ centralLift C (single j i 1) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases g : i.val = j.val+1
    · exact adjacent hp h ht i j g
    let l : Fin n := ⟨i.val-1,by omega⟩
    have hl : i.val = l.val+1 := by dsimp [l]; omega
    obtain ⟨a,b⟩ := adjacent hp h ht i l hl
    obtain ⟨c,d⟩ := ih l (by omega) (by omega)
    have hij : i ≠ j := by omega
    exact ⟨by simpa [hij.symm] using a.bracket c,by simpa [hij] using d.bracket b⟩

lemma all (hp : n < p) (h : centralLift C (ladder n p n))
    (ht : centralLift C (ladder n p n)ᵀ) (i j : Fin n) : centralLift C (single i j 1) := by
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact (off hp h ht j i hij).2
  · have aux (l : Fin n) : centralLift C (single i i 1 - single l l 1) := by
      rcases lt_trichotomy i l with e|rfl|e
      · obtain ⟨a,b⟩ := off hp h ht l i e
        simpa using b.bracket a
      · simp [centralLift,liftM]
      obtain ⟨a,b⟩ := off hp h ht i l e
      simpa using a.bracket b
    have sm (s : Finset (Fin n)) : centralLift C (∑ l ∈ s, (single i i 1 - single l l 1)) := by
      induction s using Finset.induction_on with
      | empty => simp [centralLift,liftM]
      | insert l s e ih => rw [sum_insert e]; exact (aux l).add ih
    have one : centralLift C 1 := by simp [centralLift,liftM,Matrix.add_mul,Matrix.mul_add]
    have hs := (sm univ).add one
    rw [sum_sub_distrib,sum_single_one,sub_add_cancel,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul (ZMod p)] at hs
    exact cancel hs (cast_nonzero (Nat.zero_lt_of_lt i.isLt) hp)
  exact (off hp h ht i j hij).1

lemma tensor {A B : Mat n p} (ha : centralLift C A) (hb : centralLift C B)
    (hab : centralLift C (A*B)) : (A ⊗ₖ B + B ⊗ₖ A)*C = C*(A ⊗ₖ B + B ⊗ₖ A) := by
  have eq : A ⊗ₖ B + B ⊗ₖ A = liftM A * liftM B - liftM (A*B) := by
    simp only [liftM,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,one_mul,mul_one]
    abel
  rw [eq,Matrix.sub_mul,Matrix.mul_sub,hab,Matrix.mul_assoc,hb,← Matrix.mul_assoc,ha,
    Matrix.mul_assoc]

end centralLift

def flipSq (n p : ℕ) : Sq n p := Matrix.of fun i j => if i = j.swap then 1 else 0

lemma twoTerms {C : Sq n p} (h : ∀ i j, centralLift C (single i j 1))
    (x y : Fin n) (hxy : x ≠ y) :
    ∃ a b : ZMod p, C = a • (1 : Sq n p) + b • flipSq n p := by
  refine ⟨C (x,y) (x,y),C (y,x) (x,y),?_⟩
  ext l ⟨i,j⟩
  have hm : centralLift C (single i x 1 * single j y 1) := by
    by_cases e : x = j
    · subst j; simpa using h i y
    simp [e,centralLift,liftM]
  have f := (h i x).tensor (h j y) hm
  rw [single_kronecker_single,single_kronecker_single,one_mul,Matrix.mul_add,Matrix.add_mul] at f
  have eq := congrArg (fun A : Sq n p => A l (x,y)) f
  have he : (x,y) ≠ (y,x) := by simp [hxy]
  simp only [Matrix.add_apply,mul_single_apply_same,mul_single_apply_of_ne _ _ _ _ _ he,
    mul_one,add_zero] at eq
  rw [← eq,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    flipSq,of_apply,one_apply,Prod.swap_prod_mk]
  have entry (r s : Idx n) :
      ((single r s 1 : Sq n p)*C) l (x,y) = C s (x,y) * (if l = r then 1 else 0) := by
    by_cases e : l = r
    · subst l; simp
    rw [single_mul_apply_of_ne _ _ _ _ _ e,if_neg e,mul_zero]
  rw [entry,entry]
end PascalGeneration

namespace PascalGeneration
open Matrix Finset
open scoped Kronecker
variable {n p : ℕ} [Fact p.Prime]

lemma flipRight (C : Sq n p) (i j : Idx n) : (C*flipSq n p) i j = C i j.swap := by
  simp [Matrix.mul_apply,flipSq]

lemma flipLeft (C : Sq n p) (i j : Idx n) : (flipSq n p*C) i j = C i.swap j := by
  rw [Matrix.mul_apply,sum_eq_single i.swap]
  · simp [flipSq]
  · intro l _ hl
    have h : i ≠ l.swap := by rintro rfl; simp at hl
    simp [flipSq,h]
  simp

lemma flipTwice : flipSq n p * flipSq n p = 1 := by
  ext i j
  rw [flipRight,flipSq,of_apply,Prod.swap_swap,one_apply]

lemma flipTr : (flipSq n p).trace = n := by
  rw [trace,Fintype.sum_prod_type]
  have he (x y : Fin n) : (flipSq n p).diag (x,y) = if x=y then 1 else 0 := by
    by_cases h : x = y <;> simp [flipSq,h]
  simp_rw [he]
  simp

lemma tensorTr (A B : Mat n p) :
    ((A ⊗ₖ B)*flipSq n p).trace = (A*B).trace := by
  rw [trace,Fintype.sum_prod_type,trace]
  simp only [Matrix.diag_apply,flipRight,Prod.swap_prod_mk,kronecker_apply]
  simp only [Matrix.mul_apply]

lemma flipComm (A : Mat n p) :
    (A ⊗ₖ A)*flipSq n p = flipSq n p*(A ⊗ₖ A) := by
  ext ⟨a,b⟩ ⟨i,j⟩
  rw [flipRight,flipLeft,Prod.swap_prod_mk,Prod.swap_prod_mk,kronecker_apply,kronecker_apply,mul_comm]

namespace Param
variable (q : Param n p 1)

lemma totalTrace (B : Sq n p) (h : q.pairU 1 * B = B * q.pairU 1) :
    (q.total*B).trace = (q.Q*B).trace := by
  let σ := fun x : q.Space => (1 : ZMod p) +ᵥ x
  have hp : σ^[p] = id := by
    have he (l : ℕ) (x : q.Space) : σ^[l] x = (l : ZMod p) +ᵥ x := by
      induction l generalizing x with
      | zero => simp
      | succ l ih => rw [Function.iterate_succ_apply,ih,Nat.cast_succ,add_vadd]
    funext x
    rw [he,ZMod.natCast_self,zero_vadd]; rfl
  rw [total,Finset.sum_mul,Matrix.trace_sum]
  apply orbit_sum σ q.origin hp (q.originFix 1) q.uniqueFix (fun x => (q.T x*B).trace)
  intro x
  change (q.T ((1 : ZMod p) +ᵥ x)*B).trace = _
  rw [q.Tadd,act]
  let g := both (q.u 1)
  change (g.val * q.T x * g.inv * B).trace = _
  change g.val * B = B * g.val at h
  rw [Matrix.mul_assoc g.val,Matrix.mul_assoc g.val,Matrix.trace_mul_comm,
    Matrix.mul_assoc,← h,← Matrix.mul_assoc,Matrix.mul_assoc (q.T x),g.inv_val,mul_one]

lemma normNonzero (hp : n+3 ≤ p) : (q.X*q.F).trace ≠ 0 := by
  have hn := q.d.lt
  have hsum (m : ℕ) :
      6 * ∑ i ∈ range m, ((i : ZMod p)+1) * ((n : ZMod p)-1-i) =
      (m : ZMod p)*(m+1)*(3*n-2*m-1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,Nat.cast_succ,mul_add,ih]; ring
  have hh : 6 * (q.X*q.F).trace = (n : ZMod p)*(n+1)*(n-1) := by
    rw [Matrix.trace_mul_comm,trace]
    have he (i : Fin n) : (q.F*q.X) i i = ((i.val : ZMod p)+1) * ((n : ZMod p)-1-i.val) := by
      rw [q.fx,if_pos rfl,chainWeight,Nat.div_one,Nat.div_one,Nat.cast_mul,Nat.cast_add,
        Nat.cast_one,Nat.cast_sub (by omega : i.val ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one]
    simp only [Matrix.diag_apply,he]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ZMod p)+1) * ((n : ZMod p)-1-i)),hsum]
    ring
  have h1 : (n : ZMod p)+1 ≠ 0 := by
    simpa using cast_nonzero (by omega : 0 < n+1) (by omega : n+1 < p)
  have h2 : (n : ZMod p)-1 ≠ 0 := by
    simpa [Nat.cast_sub (by omega : 1 ≤ n)] using
      cast_nonzero (by omega : 0 < n-1) (by omega : n-1 < p)
  intro hz
  rw [hz,mul_zero] at hh
  exact mul_ne_zero (mul_ne_zero (cast_nonzero (by omega) q.hp) h1) h2 hh.symm

lemma hTrace : (H n 1 p*H n 1 p).trace = 2 * (q.X*q.F).trace := by
  have h : H n 1 p*q.X-q.X*H n 1 p = (2 : ZMod p) • q.X := by
    ext i j
    rw [Matrix.sub_apply,H,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
    by_cases e : i.val = j.val+1
    · rw [q.hstep i j e]; ring
    simp [X,e]
  have he := congrArg (fun A : Mat n p => (A*q.F).trace) h
  simp only [Matrix.sub_mul,Matrix.trace_sub,Matrix.smul_mul,trace_smul,smul_eq_mul] at he
  nth_rw 1 [← q.bracket]
  rw [Matrix.sub_mul,Matrix.trace_sub,← he]
  rw [Matrix.trace_mul_cycle q.X q.F,Matrix.trace_mul_cycle q.X (H n 1 p)]

lemma trQ : q.Q.trace = 0 := by
  have h : (H n 1 p).trace = 0 := by
    rw [← q.bracket,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]
  have x : q.X.trace = 0 := by
    rw [trace]; exact sum_eq_zero fun i _ => q.Xlow i i (by omega)
  simp [Q,cas,trace_kronecker,h,x]

lemma trFlipQ : (q.Q*flipSq n p).trace = 6 * (q.X*q.F).trace := by
  simp only [Q,cas,Matrix.add_mul,Matrix.trace_add,tensorTr,q.hTrace,Matrix.trace_mul_comm q.F q.X]
  ring

set_option maxHeartbeats 700000 in
lemma trQQ : (q.Q*q.Q).trace = 12 * (q.X*q.F).trace^2 := by
  have xx : (q.X*q.X).trace = 0 := by
    rw [trace]; exact sum_eq_zero fun i _ => (q.Xlow.mul q.Xlow) i i (by omega)
  have xh : (q.X*H n 1 p).trace = 0 := by
    rw [trace]
    refine sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply,H,mul_diagonal,q.Xlow i i (by omega),zero_mul]
  have hx : (H n 1 p*q.X).trace = 0 := (Matrix.trace_mul_comm _ _).trans xh
  simp only [Q,cas,Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul,Matrix.trace_add,
    trace_kronecker,q.hTrace,xx,xh,hx,Matrix.trace_mul_comm q.F q.X,zero_mul,mul_zero]
  ring
end Param
end PascalGeneration

namespace PascalGeneration
open Matrix
variable {n p : ℕ} [Fact p.Prime]

lemma obstructionTrace (hn : 3 ≤ n) (hp : n+3 ≤ p) (a b z : ZMod p) (hz : z ≠ 0)
    (e : a * ((n : ZMod p)*n) + b*n = 0)
    (f : a * n + b * ((n : ZMod p)*n) = 6*z)
    (g : a * 0 + b * (6*z) = 12*z^2) : False := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using cast_nonzero (by omega : 0 < 2) (by omega : 2 < p)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using cast_nonzero (by omega : 0 < 3) (by omega : 3 < p)
  have h6 : (6 : ZMod p) ≠ 0 := by rw [show (6 : ZMod p)=2*3 by norm_num]; exact mul_ne_zero h2 h3
  have ea : a*n+b = 0 := by
    apply mul_right_cancel₀ (cast_nonzero (by omega : 0 < n) (by omega : n < p))
    linear_combination e
  have eb : b = 2*z := by
    apply mul_right_cancel₀ (mul_ne_zero h6 hz)
    linear_combination g
  have hl : (n : ZMod p)-2 ≠ 0 := by
    simpa [Nat.cast_sub (by omega : 2 ≤ n)] using cast_nonzero (by omega : 0 < n-2)
      (by omega : n-2 < p)
  have hu : (n : ZMod p)+2 ≠ 0 := by
    simpa using cast_nonzero (by omega : 0 < n+2) (by omega : n+2 < p)
  apply mul_ne_zero (mul_ne_zero h2 hz) (mul_ne_zero hl hu)
  linear_combination f - ea - ((n : ZMod p)^2-1)*eb

lemma firstImpossible (q : Param n p 1) (hn : 3 ≤ n) (hp : n+3 ≤ p) : False := by
  obtain ⟨l,r⟩ := q.liftBoth
  rw [q.isLadder] at l r
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  obtain ⟨a,b,e⟩ := twoTerms (centralLift.all q.hp l r) x y (by simp [x,y])
  have f := q.totalTrace 1 (by rw [mul_one,one_mul])
  have g := q.totalTrace (flipSq n p) (flipComm _)
  have h := q.totalTrace q.Q ((act_eq _ _ _).mp (q.Qfix 1))
  rw [mul_one,mul_one,q.trQ,e,Matrix.trace_add,trace_smul,trace_smul,flipTr,trace_one] at f
  rw [e,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,flipTwice,
    Matrix.trace_add,trace_smul,trace_smul,flipTr,trace_one,q.trFlipQ] at g
  rw [e,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,
    Matrix.trace_add,trace_smul,trace_smul,q.trQ,Matrix.trace_mul_comm (flipSq n p),
    q.trFlipQ,q.trQQ] at h
  simp only [Idx,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,smul_eq_mul] at f g
  exact obstructionTrace hn hp a b _ (q.normNonzero hp) f g h

theorem first (n p : ℕ) [Fact p.Prime] (hn : 3 ≤ n) (hp : n+3 ≤ p)
    (ho : OnlyShifts n p) : ProjectionFamily n p := by
  let a : Fin n := ⟨1,by omega⟩
  let b : Fin n := ⟨0,by omega⟩
  have h : a ≠ b := by simp [a,b]
  have d : Deepest n p 1 := by
    refine ⟨by omega,by omega,⟨pascal n p,pascal_mem,?_,gap_pascal⟩,?_⟩
    · intro e
      have hh := congrArg (fun A : Mat n p => A a b) e
      simp [pascal,one_apply,a,b] at hh
    intro A ma ga
    obtain ⟨t,rfl⟩ := ho _ ma (ga.weaken (by omega))
    have hh := ga a b (by simp [a,b])
    rw [Matrix.sub_apply,one_apply_ne h,sub_zero] at hh
    simp [shift,a,b] at hh
    rw [hh,shift_zero]
  obtain ⟨q⟩ := param_exists d (by omega)
  exact (firstImpossible q hn hp).elim

end PascalGeneration

theorem OMA.solution : type_of% @OMA.S_mo_515472.main :=
  PascalGeneration.reduction PascalGeneration.near PascalGeneration.first PascalGeneration.higher
