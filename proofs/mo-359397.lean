import OMAStatements.S_mo_359397
import Mathlib

open OMA.S_mo_359397

namespace OMA.Mo359397Proof

lemma floor_add_diff (x t : ℝ) :
    Int.floor (x + t) - Int.floor x = Int.floor t ∨
      Int.floor (x + t) - Int.floor x = Int.floor t + 1 := by
  have hlo : Int.floor x + Int.floor t ≤ Int.floor (x + t) := by
    apply Int.le_floor.mpr
    rw [Int.cast_add]
    exact add_le_add (Int.floor_le x) (Int.floor_le t)
  have hhi : Int.floor (x + t) ≤ Int.floor x + Int.floor t + 1 := by
    apply Int.floor_le_iff.mpr
    simp only [Int.cast_add, Int.cast_one]
    linarith only [Int.lt_floor_add_one x, Int.lt_floor_add_one t]
  omega

set_option maxHeartbeats 1000000 in
lemma bounded_colors {a : ℝ} (ha : Irrational a) (b : ℤ) (d : ℕ) (hd : 0 < d) :
    ∃ N : ℕ, ∀ n : ℕ, ∃ j < N, Int.floor (((n + j * d : ℕ) : ℝ) * a) % 2 ≠ b := by
  classical
  let F : ℕ → ℤ := fun n => Int.floor ((n : ℝ) * a)
  let t : ℝ := (d : ℝ) * a
  let q : ℤ := Int.floor t
  let k : ℤ := if q % 2 = 0 then q else q + 1
  have ht : Irrational t := ha.natCast_mul (Nat.ne_of_gt hd)
  have hqt : (q : ℝ) < t :=
    lt_of_le_of_ne (Int.floor_le t) (ht.ne_int q).symm
  have htq : t < (q : ℝ) + 1 := Int.lt_floor_add_one t
  obtain ⟨M, hM⟩ := exists_nat_gt
    (max (1 / (t - (q : ℝ))) (1 / ((q : ℝ) + 1 - t)))
  have hgapL : 1 < (M : ℝ) * (t - (q : ℝ)) :=
    (div_lt_iff₀ (sub_pos.mpr hqt)).mp (lt_of_le_of_lt (le_max_left _ _) hM)
  have hgapU : 1 < (M : ℝ) * ((q : ℝ) + 1 - t) :=
    (div_lt_iff₀ (sub_pos.mpr htq)).mp (lt_of_le_of_lt (le_max_right _ _) hM)
  refine ⟨M + 1, ?_⟩
  intro n
  change ∃ j < M + 1, F (n + j * d) % 2 ≠ b
  by_contra hb
  have hcolor (j : ℕ) (hj : j ≤ M) : F (n + j * d) % 2 = b := by
    by_contra hn
    exact hb ⟨j, by omega, hn⟩
  have hstep (i : ℕ) (hi : i < M) :
      F (n + (i + 1) * d) = F (n + i * d) + k := by
    let u : ℝ := ((n + i * d : ℕ) : ℝ) * a
    have he : F (n + (i + 1) * d) = Int.floor (u + t) := by
      apply congrArg (Int.floor : ℝ → ℤ)
      dsimp only [u, t]
      push_cast
      ring
    have hdiff := floor_add_diff u t
    change Int.floor (u + t) - F (n + i * d) = q ∨
      Int.floor (u + t) - F (n + i * d) = q + 1 at hdiff
    rw [← he] at hdiff
    have hmod : (F (n + (i + 1) * d) - F (n + i * d)) % 2 = 0 := by
      rw [Int.sub_emod, hcolor (i + 1) (by omega), hcolor i (by omega),
        sub_self, Int.zero_emod]
    dsimp only [k]
    rcases hdiff with h | h
    · have hq : q % 2 = 0 := by simpa only [h] using hmod
      rw [if_pos hq]
      omega
    · have hq : q % 2 ≠ 0 := by
        intro hz
        rw [h, Int.add_emod, hz] at hmod
        norm_num at hmod
      rw [if_neg hq]
      omega
  have hiter : ∀ i : ℕ, i ≤ M → F (n + i * d) = F n + (i : ℤ) * k := by
    intro i
    induction i with
    | zero =>
        intro _
        simp
    | succ i ih =>
        intro hi
        rw [hstep i (by omega), ih (by omega)]
        push_cast
        ring
  have harg : ((n + M * d : ℕ) : ℝ) * a = (n : ℝ) * a + (M : ℝ) * t := by
    dsimp only [t]
    push_cast
    ring
  have hcast : (F (n + M * d) : ℝ) = (F n : ℝ) + (M : ℝ) * (k : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (hiter M le_rfl)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h
  have hstartL : (F n : ℝ) ≤ (n : ℝ) * a := Int.floor_le _
  have hstartU : (n : ℝ) * a < (F n : ℝ) + 1 := Int.lt_floor_add_one _
  have hendL : (F (n + M * d) : ℝ) ≤ ((n + M * d : ℕ) : ℝ) * a :=
    Int.floor_le _
  have hendU : ((n + M * d : ℕ) : ℝ) * a < (F (n + M * d) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  rw [harg, hcast] at hendL hendU
  by_cases hk : q % 2 = 0
  · have he : k = q := if_pos hk
    rw [he] at hendU
    nlinarith only [hgapL, hstartL, hendU]
  · have he : k = q + 1 := if_neg hk
    rw [he, Int.cast_add, Int.cast_one] at hendL
    nlinarith only [hgapU, hstartU, hendL]

abbrev Sequences := ℕ → ℤ
abbrev Endomorphisms := Module.End ℤ Sequences

def shift (d : ℕ) (w : Sequences) : Endomorphisms where
  toFun f n := w n * f (n + d)
  map_add' f g := by
    funext n
    change w n * (f (n + d) + g (n + d)) =
      w n * f (n + d) + w n * g (n + d)
    exact mul_add _ _ _
  map_smul' r f := by
    funext n
    change w n * (r • f (n + d)) = r • (w n * f (n + d))
    simp only [Int.zsmul_eq_mul]
    ring

lemma shift_mul (i j : ℕ) (w v : Sequences) :
    shift i w * shift j v = shift (i + j) (fun n => w n * v (n + i)) := by
  apply LinearMap.ext
  intro f
  funext n
  change w n * (v (n + i) * f (n + i + j)) =
    (w n * v (n + i)) * f (n + (i + j))
  rw [Nat.add_assoc, mul_assoc]

def shiftAdd (d : ℕ) : Sequences →+ Endomorphisms where
  toFun := shift d
  map_zero' := by
    apply LinearMap.ext
    intro f
    funext n
    change (0 : ℤ) * f (n + d) = 0
    exact zero_mul _
  map_add' w v := by
    apply LinearMap.ext
    intro f
    funext n
    change (w n + v n) * f (n + d) = w n * f (n + d) + v n * f (n + d)
    exact add_mul _ _ _

abbrev shiftGroup (d : ℕ) : AddSubgroup Endomorphisms := (shiftAdd d).range
abbrev Term (d : ℕ) := ↥(shiftGroup d)

instance : SetLike.GradedMonoid shiftGroup where
  one_mem := by
    refine AddMonoidHom.mem_range.mpr ⟨fun _ => 1, ?_⟩
    change shift 0 (fun _ => 1) = 1
    apply LinearMap.ext
    intro f
    funext n
    change (1 : ℤ) * f (n + 0) = f n
    simp
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.mp hx
    obtain ⟨v, hv⟩ := AddMonoidHom.mem_range.mp hy
    change shift i w = x at hw
    change shift j v = y at hv
    refine AddMonoidHom.mem_range.mpr ⟨fun n => w n * v (n + i), ?_⟩
    change shift (i + j) (fun n => w n * v (n + i)) = x * y
    rw [← hw, ← hv, shift_mul]

instance : DirectSum.GRing Term := SetLike.gring shiftGroup

abbrev ShiftRing := DirectSum ℕ Term

abbrev single (i : ℕ) : Term i →+ ShiftRing := DirectSum.of Term i

abbrev grades (i : ℕ) : AddSubgroup ShiftRing := (single i).range

instance : SetLike.GradedMonoid grades where
  one_mem := AddMonoidHom.mem_range.mpr ⟨_, (DirectSum.one_def Term).symm⟩
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨u, rfl⟩ := AddMonoidHom.mem_range.mp hx
    obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp hy
    exact AddMonoidHom.mem_range.mpr ⟨_, (DirectSum.of_mul_of u v).symm⟩

def splitGrades : ShiftRing →+ DirectSum ℕ (fun i => ↥(grades i)) :=
  DirectSum.toAddMonoid fun i =>
    (DirectSum.of (fun j => ↥(grades j)) i).comp (single i).rangeRestrict

lemma split_single (i : ℕ) (u : Term i) :
    splitGrades (single i u) =
      DirectSum.of (fun j => ↥(grades j)) i ((single i).rangeRestrict u) :=
  DirectSum.toAddMonoid_of _ _ _

set_option maxHeartbeats 1000000 in
instance : GradedRing grades where
  toGradedMonoid := inferInstance
  toDecomposition := DirectSum.Decomposition.ofAddHom grades splitGrades
    (by
      apply DirectSum.addHom_ext
      intro i u
      change DirectSum.coeAddMonoidHom grades (splitGrades (single i u)) = single i u
      rw [split_single, DirectSum.coeAddMonoidHom_of] <;> rfl)
    (by
      apply DirectSum.addHom_ext
      intro i u
      change splitGrades (DirectSum.coeAddMonoidHom grades
        (DirectSum.of (fun j => ↥(grades j)) i u)) =
          DirectSum.of (fun j => ↥(grades j)) i u
      obtain ⟨v, hv⟩ := AddMonoidHom.mem_range.mp u.property
      rw [DirectSum.coeAddMonoidHom_of, ← hv, split_single]
      exact congrArg (DirectSum.of (fun j => ↥(grades j)) i) (Subtype.ext hv))

def evaluate : ShiftRing →+* Endomorphisms := DirectSum.coeRingHom shiftGroup

lemma evaluate_single (d : ℕ) (v : Term d) :
    evaluate (single d v) = (v : Endomorphisms) :=
  DirectSum.coeRingHom_of shiftGroup d v

lemma evaluate_homogeneous {x : ShiftRing} {d : ℕ} (hx : x ∈ grades d) :
    ∃ w : Sequences, evaluate x = shift d w := by
  obtain ⟨v, hv⟩ := AddMonoidHom.mem_range.mp hx
  obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.mp v.property
  refine ⟨w, ?_⟩
  rw [← hv, evaluate_single]
  exact hw.symm

lemma homogeneous_eq_zero {x : ShiftRing} {d : ℕ} (hx : x ∈ grades d)
    (he : evaluate x = 0) : x = 0 := by
  obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp hx
  rw [evaluate_single] at he
  have hv : v = 0 := Subtype.ext he
  rw [hv, map_zero]

def mask (c : Sequences) (b : ℤ) : Sequences :=
  fun n => if c n = b then 1 else 0

def generator (c : Sequences) (b : ℤ) : ShiftRing :=
  single 1 ((shiftAdd 1).rangeRestrict (mask c b))

lemma generator_grade (c : Sequences) (b : ℤ) : generator c b ∈ grades 1 :=
  AddMonoidHom.mem_range.mpr ⟨_, rfl⟩

lemma evaluate_generator (c : Sequences) (b : ℤ) :
    evaluate (generator c b) = shift 1 (mask c b) := by
  rw [generator, evaluate_single] <;> rfl

abbrev cutIdeal (c : Sequences) (b : ℤ) : Ideal ShiftRing :=
  Ideal.span {generator c b}

lemma cutIdeal_homogeneous (c : Sequences) (b : ℤ) :
    (cutIdeal c b).IsHomogeneous grades := by
  apply Ideal.homogeneous_span
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact ⟨1, generator_grade c b⟩

lemma shift_pow_zero_at (d : ℕ) (w : Sequences) (N n : ℕ) (f : Sequences)
    (h : ∃ j < N, w (n + j * d) = 0) :
    ((shift d w) ^ N) f n = 0 := by
  induction N generalizing n with
  | zero =>
      obtain ⟨j, hj, _⟩ := h
      omega
  | succ N ih =>
      rw [pow_succ']
      change w n * (((shift d w) ^ N) f (n + d)) = 0
      obtain ⟨j, hj, hz⟩ := h
      cases j with
      | zero =>
          have hn : w n = 0 := by simpa using hz
          rw [hn, zero_mul]
      | succ j =>
          have he : n + d + j * d = n + (j + 1) * d := by
            rw [Nat.add_mul, one_mul]
            ac_rfl
          have hh : ∃ l < N, w ((n + d) + l * d) = 0 := by
            refine ⟨j, by omega, ?_⟩
            rw [he]
            exact hz
          rw [ih (n + d) hh, mul_zero]

set_option maxHeartbeats 1000000 in
lemma cutIdeal_nil (c : Sequences) (b : ℤ)
    (bound : ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ n : ℕ, ∃ j < N, c (n + j * d) ≠ b)
    (x : ShiftRing) (hx : x ∈ cutIdeal c b) (hhom : SetLike.IsHomogeneousElem grades x) :
    IsNilpotent x := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
  obtain ⟨d, hd⟩ := hhom
  cases d with
  | zero =>
      have he := DirectSum.coe_decompose_mul_of_right_mem_of_not_le
        grades (a := r) (n := 0) (generator_grade c b) (by omega)
      rw [hr, DirectSum.decompose_of_mem_same grades hd] at he
      exact ⟨1, (pow_one x).trans he⟩
  | succ m =>
      have he := DirectSum.coe_decompose_mul_of_right_mem_of_le
        grades (a := r) (n := m + 1) (generator_grade c b) (by omega)
      have hs : m + 1 - 1 = m := by omega
      rw [hr, DirectSum.decompose_of_mem_same grades hd, hs] at he
      let y : ShiftRing := ((DirectSum.decompose grades r) m : ↥(grades m))
      have hy : y ∈ grades m := ((DirectSum.decompose grades r) m).property
      have hxy : x = y * generator c b := he
      obtain ⟨w, hw⟩ := evaluate_homogeneous hy
      let v : Sequences := fun n => w n * mask c b (n + m)
      have heval : evaluate x = shift (m + 1) v := by
        rw [hxy, map_mul, hw, evaluate_generator, shift_mul] <;> rfl
      obtain ⟨N, hN⟩ := bound (m + 1) (by omega)
      refine ⟨N, homogeneous_eq_zero (SetLike.pow_mem_graded N hd) ?_⟩
      rw [map_pow, heval]
      apply LinearMap.ext
      intro f
      funext n
      change ((shift (m + 1) v) ^ N) f n = 0
      apply shift_pow_zero_at
      obtain ⟨j, hj, hz⟩ := hN (n + m)
      refine ⟨j, hj, ?_⟩
      have heq : n + j * (m + 1) + m = n + m + j * (m + 1) := by ac_rfl
      change w (n + j * (m + 1)) * mask c b (n + j * (m + 1) + m) = 0
      rw [heq]
      simp [mask, hz]

lemma pure_shift_pow (N : ℕ) :
    ((shift 1 (fun _ => 1)) ^ N) (fun _ => 1) = (fun _ => 1) := by
  induction N with
  | zero =>
      rw [pow_zero]
      rfl
  | succ N ih =>
      rw [pow_succ']
      change shift 1 (fun _ => 1) (((shift 1 (fun _ => 1)) ^ N) (fun _ => 1)) = _
      rw [ih]
      funext n
      change (1 : ℤ) * 1 = 1
      exact one_mul _

lemma generator_sum_not_nilpotent (c : Sequences) (hc : ∀ n, c n = 0 ∨ c n = 1) :
    ¬ IsNilpotent (generator c 0 + generator c 1) := by
  have hsum : evaluate (generator c 0 + generator c 1) = shift 1 (fun _ => 1) := by
    simp only [map_add, evaluate_generator]
    apply LinearMap.ext
    intro f
    funext n
    change mask c 0 n * f (n + 1) + mask c 1 n * f (n + 1) = 1 * f (n + 1)
    rcases hc n with hn | hn <;> simp [mask, hn]
  rintro ⟨N, hN⟩
  have hz := congrArg (fun x : ShiftRing => evaluate x) hN
  rw [map_pow, hsum, map_zero] at hz
  have hone := pure_shift_pow N
  rw [hz] at hone
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (congrFun hone 0)

end OMA.Mo359397Proof

open OMA.Mo359397Proof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_359397.main := by
  intro h
  let c : Sequences := fun n => Int.floor ((n : ℝ) * Real.sqrt 2) % 2
  have hc (n : ℕ) : c n = 0 ∨ c n = 1 := by
    have hlo : 0 ≤ c n := Int.emod_nonneg _ (by norm_num)
    have hhi : c n < 2 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  have hleft : cutIdeal c 0 ≤ cutIdeal c 0 ⊔ cutIdeal c 1 := le_sup_left
  have hright : cutIdeal c 1 ≤ cutIdeal c 0 ⊔ cutIdeal c 1 := le_sup_right
  have hmem : generator c 0 + generator c 1 ∈ cutIdeal c 0 ⊔ cutIdeal c 1 :=
    (cutIdeal c 0 ⊔ cutIdeal c 1).add_mem
      (hleft (Ideal.mem_span_singleton_self _)) (hright (Ideal.mem_span_singleton_self _))
  have hhom : SetLike.IsHomogeneousElem grades (generator c 0 + generator c 1) :=
    ⟨1, (grades 1).add_mem (generator_grade c 0) (generator_grade c 1)⟩
  exact generator_sum_not_nilpotent c hc
    (@h ShiftRing inferInstance grades inferInstance (cutIdeal c 0) (cutIdeal c 1)
      (cutIdeal_homogeneous c 0) (cutIdeal_homogeneous c 1)
      (cutIdeal_nil c 0 (bounded_colors irrational_sqrt_two 0))
      (cutIdeal_nil c 1 (bounded_colors irrational_sqrt_two 1))
      (generator c 0 + generator c 1) hmem hhom)
