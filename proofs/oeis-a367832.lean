import OMAStatements.S_oeis_a367832
import Mathlib.NumberTheory.Rayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# OEIS A367832

The two shifted complementary Beatty partitions identify the q39 destinations
and determine the lexicographically earliest sequence. A second partition tracks
the mex recurrence of the companion triples.
-/

namespace OMA.A367832

/-- The positive-index ceiling Beatty sequence, shifted to zero-based indices. -/
noncomputable def q0 (r : ℝ) (k : ℕ) : ℕ := ⌈((k + 1 : ℕ) : ℝ) * r⌉₊

/-- The one-shifted floor Beatty sequence, including its zero index. -/
noncomputable def q1 (r : ℝ) (k : ℕ) : ℕ := ⌊(k : ℝ) * r⌋₊ + 1

private theorem q2 {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (q0 r k : ℤ) = ⌈((k + 1 : ℕ) : ℝ) * r⌉ := by
  exact Int.natCast_ceil_eq_ceil (by positivity)

private theorem q3 {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (q1 r k : ℤ) - 1 = ⌊(k : ℝ) * r⌋ := by
  unfold q1
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Int.natCast_floor_eq_floor (by positivity)]

private theorem q4 {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    n ∈ Set.range (q0 r) ↔
      (n : ℤ)-1 ∈ {beattySeq' r j | j > 0} := by
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨(k : ℤ)+1,by omega,?_⟩
    rw [q2 hr, beattySeq']
    push_cast; rfl
  · rintro ⟨j,hj,h⟩
    let k := j.toNat-1
    have hk : k+1=j.toNat := Nat.sub_add_cancel (by omega)
    have hjc : ((j.toNat:ℕ):ℤ)=j := Int.toNat_of_nonneg hj.le
    refine ⟨k,?_⟩
    have hcast : ((k+1:ℕ):ℝ)=(j:ℝ) := by rw [hk]; exact_mod_cast hjc
    have he : (q0 r k : ℤ)=n := by
      rw [q2 hr,hcast]
      simp only [beattySeq'] at h
      omega
    exact_mod_cast he

private theorem q5 {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 < n) :
    n ∈ Set.range (q1 r) ↔
      (n : ℤ)-1 ∈ {beattySeq r j | j > 0} := by
  constructor
  · rintro ⟨k,rfl⟩
    have hk : 0 < k := by
      by_contra h
      have he : k=0 := by omega
      simp [he,q1] at hn
    refine ⟨(k:ℤ),by exact_mod_cast hk,?_⟩
    simpa [beattySeq] using (q3 hr k).symm
  · rintro ⟨j,hj,h⟩
    have hjc : ((j.toNat:ℕ):ℤ)=j := Int.toNat_of_nonneg hj.le
    have hcast : (j.toNat:ℝ)=(j:ℝ) := by exact_mod_cast hjc
    refine ⟨j.toNat,?_⟩
    have he := q3 hr j.toNat
    rw [hcast] at he
    simp only [beattySeq] at h
    have he' : (q1 r j.toNat : ℤ)=n := by omega
    exact_mod_cast he'

/-- Shifted ceiling and floor Beatty sequences for conjugate slopes partition the positive naturals. -/
theorem q6 {r q10 : ℝ} (h : r.HolderConjugate q10) (n : ℕ) :
    n ∈ Set.range (q1 q10) ↔ 0 < n ∧ n ∉ Set.range (q0 r) := by
  rcases n with _ | n
  · have hn : 0 ∉ Set.range (q1 q10) := by
      rintro ⟨k,hk⟩
      unfold q1 at hk
      omega
    simp [hn]
  rcases n with _ | n
  · have hmem : 1 ∈ Set.range (q1 q10) := ⟨0,by simp [q1]⟩
    have hnot : 1 ∉ Set.range (q0 r) := by
      rintro ⟨k,hk⟩
      have hc : (1 : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hge : (1 : ℝ) < ((k+1 : ℕ) : ℝ)*r :=
        one_lt_mul_of_le_of_lt hc h.lt
      exact ((Nat.lt_ceil.mpr (by simpa using hge : (↑(1 : ℕ) : ℝ) < ((k+1 : ℕ) : ℝ)*r)).ne' hk).elim
    simp [hmem,hnot]
  · let n' := n+2
    have hn : 1 < n' := by dsimp [n']; omega
    have he := Set.ext_iff.mp (beattySeq'_symmDiff_beattySeq_pos h) ((n':ℤ)-1)
    have hpos : (n':ℤ)-1 ∈ {j : ℤ | 0 < j} := by change 0 < (n':ℤ)-1; omega
    have hp := he.mpr hpos
    rw [Set.mem_symmDiff,← q4 h.nonneg,← q5 h.symm.nonneg hn] at hp
    change n' ∈ Set.range (q1 q10) ↔ 0 < n' ∧ n' ∉ Set.range (q0 r)
    have hn' : 0 < n' := by omega
    tauto

theorem q7 {r : ℝ} (hr : 1 < r) : StrictMono (q0 r) := by
  intro i j hij
  have hgap : (((i+1 : ℕ) : ℝ) + 1) ≤ ((j+1 : ℕ) : ℝ) := by
    exact_mod_cast (show (i+1)+1 ≤ j+1 by omega)
  have hm := mul_le_mul_of_nonneg_right hgap (by linarith : 0 ≤ r)
  rw [add_mul,one_mul] at hm
  have hstep : ((i+1 : ℕ) : ℝ)*r+1 ≤ ((j+1 : ℕ) : ℝ)*r := by linarith
  have hn : 0 ≤ ((i+1 : ℕ) : ℝ)*r := by positivity
  have he := Nat.ceil_mono hstep
  rw [Nat.ceil_add_one hn] at he
  exact he

theorem q8 {r : ℝ} (hr : 1 < r) : StrictMono (q1 r) := by
  intro i j hij
  have hgap : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
  have hm := mul_le_mul_of_nonneg_right hgap (by linarith : 0 ≤ r)
  rw [add_mul,one_mul] at hm
  have hstep : (i:ℝ)*r+1 ≤ (j:ℝ)*r := by linarith
  have hn : 0 ≤ (i:ℝ)*r := by positivity
  have he := Nat.floor_mono hstep
  rw [Nat.floor_add_one hn] at he
  unfold q1
  omega

theorem q9 {r : ℝ} (hr : 1 < r) (h₂ : r < 2) (i : ℕ) :
    q1 r (i+1) ≤ q1 r i+2 := by
  have hx : (((i+1 : ℕ) : ℝ)*r) ≤ (i:ℝ)*r+2 := by push_cast; linarith
  have hn : 0 ≤ (i:ℝ)*r := by positivity
  have he := Nat.floor_mono hx
  have hfloor : ⌊(i:ℝ)*r+2⌋₊=⌊(i:ℝ)*r⌋₊+2 := by
    simpa using (Nat.floor_add_natCast (n := 2) hn)
  rw [hfloor] at he
  unfold q1
  omega

end OMA.A367832

namespace OMA.A367832

private noncomputable abbrev q10 := Real.sqrt 2

private theorem q11 : q10^2 = 2 := Real.sq_sqrt (by positivity)
private theorem q12 : 1 < q10 := by
  have h := Real.sqrt_nonneg (2 : ℝ)
  nlinarith [q11]
private theorem q13 : q10 < 2 := by
  have h := Real.sqrt_nonneg (2 : ℝ)
  nlinarith [q11]

private theorem q14 : q10.HolderConjugate (2+q10) := by
  apply (Real.holderConjugate_iff_eq_conjExponent q12).2
  have hpos : 0 < q10-1 := sub_pos.mpr q12
  apply (eq_div_iff hpos.ne').mpr
  nlinarith [q11]

private theorem q15 : (1+q10).HolderConjugate (1+q10/2) := by
  apply (Real.holderConjugate_iff_eq_conjExponent (show 1 < 1+q10 by linarith [q12])).2
  have hpos : 0 < (1+q10)-1 := by linarith [q12]
  apply (eq_div_iff hpos.ne').mpr
  nlinarith [q11]

/-- The indices which are reached by a positive q39 from an earlier index. -/
noncomputable def q16 (m : ℕ) : ℕ := q0 q10 m

/-- The earlier unreached indices, in increasing order. -/
noncomputable def q17 (j : ℕ) : ℕ := q1 (2+q10) j

/-- A reached index's destination when its q39 length is its one-based q16 rank. -/
noncomputable def q18 (m : ℕ) : ℕ := q16 m+(m+1)

/-- The destination paired with the j-th unreached index. -/
noncomputable def q19 (j : ℕ) : ℕ := q1 (1+q10/2) (2*j+1)

theorem q20 (m : ℕ) : 0 < q16 m := by
  change 1 ≤ ⌈((m+1:ℕ):ℝ)*q10⌉₊
  apply Nat.one_le_ceil_iff.mpr
  exact mul_pos (by positivity) (zero_lt_one.trans q12)

theorem q21 (j : ℕ) : 0 < q17 j := by unfold q17 q1; omega

theorem q22 (n : ℕ) :
    n ∈ Set.range q17 ↔ 0 < n ∧ n ∉ Set.range q16 :=
  q6 q14 n

theorem q23 : StrictMono q16 := q7 q12

theorem q24 : StrictMono q17 :=
  q8 (by linarith [q12])

theorem q25 : StrictMono q18 := by
  intro m n h
  have he := q23 h
  unfold q18
  omega

private theorem q26 (m : ℕ) : q18 m = q0 (1+q10) m := by
  unfold q18 q16 q0
  have hnon : 0 ≤ ((m+1:ℕ):ℝ)*q10 := mul_nonneg (Nat.cast_nonneg _) (by linarith [q12])
  have he : ((m+1:ℕ):ℝ)*(1+q10) = ((m+1:ℕ):ℝ)*q10 + ((m+1:ℕ):ℝ) := by ring
  rw [he,Nat.ceil_add_natCast hnon]

private theorem q27 (j : ℕ) : q1 (1+q10/2) (2*j) = q17 j := by
  have he : ((2*j:ℕ):ℝ)*(1+q10/2) = (j:ℝ)*(2+q10) := by push_cast; ring
  unfold q17 q1
  rw [he]

theorem q28 : StrictMono q19 := by
  intro i j h
  exact q8 (by linarith [q12] : 1 < 1+q10/2) (by omega : 2*i+1<2*j+1)

theorem q29 (j : ℕ) : q17 j < q19 j := by
  rw [← q27]
  exact q8 (by linarith [q12] : 1 < 1+q10/2) (Nat.lt_succ_self _)

private theorem q30 (j : ℕ) : q19 j ≤ q17 j+2 := by
  rw [← q27]
  exact q9 (by linarith [q12]) (by linarith [q13]) _

private theorem q31 (n : ℕ) :
    n ∈ Set.range (q1 (1+q10/2)) ↔ 0 < n ∧ n ∉ Set.range q18 := by
  have he : q18 = q0 (1+q10) := funext q26
  rw [he]
  exact q6 q15 n

theorem q32 (j : ℕ) : q19 j ∉ Set.range q18 :=
  ((q31 _).1 ⟨2*j+1,rfl⟩).2

theorem q33 (j : ℕ) : q19 j ∈ Set.range q16 := by
  have hn : 0 < q19 j := (q21 j).trans (q29 j)
  by_contra h
  obtain ⟨k,hk⟩ := (q22 _).2 ⟨hn,h⟩
  rw [← q27] at hk
  have hEq : 2*k=2*j+1 := (q8 (by linarith [q12])).injective hk
  omega

theorem q34 (m : ℕ) : q18 m ∈ Set.range q16 := by
  by_contra h
  have hn : 0 < q18 m := by unfold q18; omega
  obtain ⟨k,hk⟩ := (q22 _).2 ⟨hn,h⟩
  have hlow : q18 m ∈ Set.range (q1 (1+q10/2)) :=
    ⟨2*k,(q27 k).trans hk⟩
  exact ((q31 _).1 hlow).2 ⟨m,rfl⟩

theorem q35 {n : ℕ} (hn : n ∈ Set.range q16) :
    n ∈ Set.range q18 ∨ n ∈ Set.range q19 := by
  by_cases hd : n ∈ Set.range q18
  · exact Or.inl hd
  obtain ⟨m,hm⟩ := hn
  have hpos : 0 < n := hm ▸ q20 m
  obtain ⟨k,hk⟩ := (q31 _).2 ⟨hpos,hd⟩
  have hcases : k=2*(k/2) ∨ k=2*(k/2)+1 := by omega
  rcases hcases with he | he
  · rw [he,q27] at hk
    exact False.elim (((q22 _).1 ⟨_,hk⟩).2 ⟨m,hm⟩)
  · rw [he] at hk
    exact Or.inr ⟨k/2,hk⟩

/-- Any site between a q17 and its q19 is already reached by an earlier q16. -/
theorem q36 {j x : ℕ} (hlo : q17 j < x) (hhi : x < q19 j) :
    ∃ m, q18 m=x ∧ q16 m < q17 j := by
  have hmono := q8 (by linarith [q12] : 1 < 1+q10/2)
  have hxChild : x ∈ Set.range q18 := by
    by_contra h
    obtain ⟨k,hk⟩ := (q31 _).2 ⟨(q21 j).trans hlo,h⟩
    have hki : 2*j < k := hmono.lt_iff_lt.mp (by rwa [q27,hk])
    have hkj : k < 2*j+1 := hmono.lt_iff_lt.mp (by rw [hk]; exact hhi)
    omega
  obtain ⟨m,hm⟩ := hxChild
  have hcap := q30 j
  have ht : q16 m ≤ q17 j := by unfold q18 at hm; omega
  have htne : q16 m ≠ q17 j := by
    intro he
    exact ((q22 _).1 ⟨j,rfl⟩).2 ⟨m,he⟩
  exact ⟨m,hm,lt_of_le_of_ne ht htne⟩

theorem q37 (j : ℕ) :
    q19 j = ⌊((j+1:ℕ):ℝ)*(1+q10)-q10/2⌋₊+(j+1) := by
  let z := ((j+1:ℕ):ℝ)*(1+q10)-q10/2
  have hn : 0 ≤ z := by
    have hu : (1:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos j
    have htmp := mul_le_mul_of_nonneg_right hu (by linarith [q12] : 0 ≤ 1+q10)
    dsimp [z]
    linarith [q12]
  have he : ((2*j+1:ℕ):ℝ)*(1+q10/2) = z+(j:ℝ) := by
    dsimp [z]
    push_cast
    ring
  unfold q19 q1
  rw [he,Nat.floor_add_natCast hn]
  change ⌊z⌋₊+j+1=⌊z⌋₊+(j+1)
  omega

/-- The q16 rank of the q19 is the first entry of the companion triple. -/
theorem q38 (j : ℕ) :
    ∃ m, q16 m = q19 j ∧ m+1 = ⌊((j+1:ℕ):ℝ)*(1+q10)-q10/2⌋₊ := by
  let u := ((j+1:ℕ):ℝ)
  let z := u*(1+q10)-q10/2
  let A := ⌊z⌋₊
  have hu : 1 ≤ u := by
    dsimp [u]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
  have hz : 1 ≤ z := by
    have hm := mul_le_mul_of_nonneg_right hu (by linarith [q12] : 0 ≤ 1+q10)
    dsimp [z]
    linarith [q12]
  have hA : 1 ≤ A := Nat.le_floor (by simpa only [Nat.cast_one] using hz)
  have hAc : (A:ℝ) ≤ z := Nat.floor_le (by linarith)
  have hAs : z < (A:ℝ)+1 := Nat.lt_floor_add_one _
  have hM : (q19 j : ℝ)=(A:ℝ)+u := by rw [q37,Nat.cast_add]
  have hmul : (q10-1)*z=u-(1-q10/2) := by
    have he : (q10-1)*(1+q10)=1 := by nlinarith [q11]
    calc
      _ = u*((q10-1)*(1+q10)) - (q10-1)*q10/2 := by dsimp [z]; ring
      _ = _ := by rw [he]; nlinarith [q11]
  have hp : 0 < q10-1 := sub_pos.mpr q12
  have haHi := mul_le_mul_of_nonneg_left hAc hp.le
  have haLo := mul_lt_mul_of_pos_left hAs hp
  rw [hmul] at haHi haLo
  have hupper : (A:ℝ)*q10 ≤ (q19 j : ℝ) := by rw [hM]; nlinarith [q13]
  have hlower : (q19 j : ℝ)-1 < (A:ℝ)*q10 := by rw [hM]; nlinarith [q13]
  refine ⟨A-1,?_,Nat.sub_add_cancel hA⟩
  unfold q16 q0
  rw [Nat.sub_add_cancel hA]
  have hm : 1 ≤ q19 j := (q21 j).trans (q29 j)
  refine (Nat.ceil_eq_iff (by omega : q19 j ≠ 0)).mpr ⟨?_,hupper⟩
  rw [Nat.cast_sub hm,Nat.cast_one]
  exact hlower

end OMA.A367832

namespace OMA.A367832

open OMA.S_oeis_a367832

/-- The destination of a q39 is a q18 for a q16 and a q19 for a q17. -/
noncomputable def q39 (n : ℕ) : ℕ := by
  classical
  exact if h : n ∈ Set.range q16 then q18 (Classical.choose h)
    else if h : n ∈ Set.range q17 then q19 (Classical.choose h) else 0

theorem q40 (m : ℕ) : q39 (q16 m) = q18 m := by
  classical
  unfold q39
  rw [dif_pos (show q16 m ∈ Set.range q16 from ⟨m,rfl⟩)]
  congr 1
  exact q23.injective (Classical.choose_spec
    (show q16 m ∈ Set.range q16 from ⟨m,rfl⟩))

theorem q41 (j : ℕ) : q39 (q17 j) = q19 j := by
  classical
  have hnot := ((q22 _).1 ⟨j,rfl⟩).2
  unfold q39
  rw [dif_neg hnot, dif_pos (show q17 j ∈ Set.range q17 from ⟨j,rfl⟩)]
  congr 1
  exact q24.injective (Classical.choose_spec
    (show q17 j ∈ Set.range q17 from ⟨j,rfl⟩))

private theorem q42 {n : ℕ} (hn : 0 < n) :
    n ∈ Set.range q16 ∨ n ∈ Set.range q17 := by
  by_cases ht : n ∈ Set.range q16
  · exact Or.inl ht
  · exact Or.inr ((q22 n).2 ⟨hn,ht⟩)

theorem q43 {n : ℕ} (hn : 0 < n) : n < q39 n := by
  rcases q42 hn with ⟨m,rfl⟩ | ⟨j,rfl⟩
  · rw [q40,q18]
    omega
  · rw [q41]
    exact q29 j

theorem q44 {n : ℕ} (hn : 0 < n) : q39 n ∈ Set.range q16 := by
  rcases q42 hn with ⟨m,rfl⟩ | ⟨j,rfl⟩
  · rw [q40]
    exact q34 m
  · rw [q41]
    exact q33 j

theorem q45 {n : ℕ} (hn : n ∈ Set.range q16) :
    ∃ i, 0 < i ∧ q39 i=n := by
  rcases q35 hn with ⟨m,hm⟩ | ⟨j,hj⟩
  · exact ⟨q16 m,q20 m,(q40 m).trans hm⟩
  · exact ⟨q17 j,q21 j,(q41 j).trans hj⟩

private theorem q46 {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (he : q39 i=q39 j) : i=j := by
  rcases q42 hi with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · rcases q42 hj with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · rw [q40,q40] at he
      rw [q25.injective he]
    · rw [q40,q41] at he
      exact (q32 v ⟨u,he⟩).elim
  · rcases q42 hj with ⟨v,rfl⟩ |⟨v,rfl⟩
    · rw [q41,q40] at he
      exact (q32 u ⟨v,he.symm⟩).elim
    · rw [q41,q41] at he
      rw [q28.injective he]

noncomputable def q47 (n : ℕ) : ℕ := q39 n-n

theorem q48 {n : ℕ} (hn : 0 < n) : n+q47 n=q39 n := by
  have h := q43 hn
  unfold q47
  omega

theorem q49 (m : ℕ) : q47 (q16 m)=m+1 := by
  rw [q47,q40,q18]
  omega

private theorem q50 : Valid q47 := by
  constructor
  · intro n hn
    have := q43 hn
    unfold q47
    omega
  · intro i j hi hj he
    rw [q48 hi,q48 hj] at he
    obtain ⟨u,hu⟩ := q44 hi
    obtain ⟨v,hv⟩ := q44 hj
    rw [← hu,← hv,q49,q49] at he
    have huv : u=v := by omega
    exact q46 hi hj (hu.symm.trans (huv.symm ▸ hv))

/-- The q47 positive sequence is the least valid continuation at each index. -/
private theorem q51 {n : ℕ} (hn : 1 ≤ n) {b : ℕ → ℕ} (hb : Valid b)
    (hp : ∀ i, 1 ≤ i → i < n → b i=q47 i) : q47 n ≤ b n := by
  rcases q42 hn with ⟨m,rfl⟩ | ⟨j,rfl⟩
  · rw [q49]
    by_contra hneg
    have hPos := hb.1 (q16 m) (q20 m)
    let k := b (q16 m)-1
    have hk : k+1=b (q16 m) := Nat.sub_add_cancel hPos
    have hkm : Nat.lt k m := by
      change k+1 ≤ m
      rw [hk]
      exact Nat.le_of_lt_succ (lt_of_not_ge hneg)
    have hlt := q23 hkm
    obtain ⟨i,his,hi⟩ := q45 (show q16 m ∈ Set.range q16 from ⟨m,rfl⟩)
    obtain ⟨j,hjs,hj⟩ := q45 (show q16 k ∈ Set.range q16 from ⟨k,rfl⟩)
    have hiBefore : i < q16 m := hi ▸ q43 his
    have hjBefore : j < q16 k := hj ▸ q43 hjs
    have hiDest : i+b i=q16 m := by rw [hp i his hiBefore,q48 his,hi]
    have hjDest : j+b j=q16 k := by rw [hp j hjs (hjBefore.trans hlt),q48 hjs,hj]
    have hkval : b (q16 k)=k+1 := (hp _ (q20 k) hlt).trans (q49 k)
    have he : i=j := hb.2 i j his hjs (by rw [hiDest,hjDest,hkval,hk])
    rw [he,hjDest] at hiDest
    exact hlt.ne hiDest
  · by_contra hneg
    have hPos := hb.1 (q17 j) (q21 j)
    have hsum : q17 j+q47 (q17 j)=q19 j :=
      (q48 (q21 j)).trans (q41 j)
    let x := q17 j+b (q17 j)
    have hlo : q17 j < x := by dsimp [x]; omega
    have hhi : x < q19 j := by dsimp [x]; omega
    obtain ⟨m,hm,hprev⟩ := q36 hlo hhi
    have he : q16 m+b (q16 m)=x := by
      rw [hp _ (q20 m) hprev,q48 (q20 m),q40,hm]
    have hbad := hb.2 (q16 m) (q17 j) (q20 m) (q21 j)
      (congrArg b he)
    exact hprev.ne hbad

theorem q52 {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) (hn : 1 ≤ n) :
    a n=q47 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hmin : IsLeast {v : ℕ | ∃ f, Valid f ∧
        (∀ i, 1 ≤ i → i < n → f i=a i) ∧ f n=v} (q47 n) := by
      refine ⟨⟨q47,q50,fun i hi hlt => (ih i hlt hi).symm,rfl⟩,?_⟩
      rintro v ⟨f,hf,hpref,he⟩
      rw [← he]
      exact q51 hn hf (fun i hi hlt => (hpref i hi hlt).trans (ih i hlt hi))
    rw [ha n hn]
    exact (isLeast_csInf ⟨q47 n,hmin.1⟩).unique hmin

private theorem q53 {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) :
    Nat.nth (fun x => x ∈ Set.range f) k=f k := by
  let p := fun x => x ∈ Set.range f
  have hinf : (Set.ofPred p).Infinite := Set.infinite_range_of_injective hf.injective
  have hAll (n : ℕ) : n ∈ {n : ℕ | ∀ h : (Set.ofPred p).Finite, n < h.toFinset.card} :=
    fun h => (hinf h).elim
  have he := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := p) f
    (fun x hx => by obtain ⟨i,hi⟩ := hx; exact ⟨i,hAll i,hi⟩)
    (fun i _ => ⟨i,rfl⟩) (hf.strictMonoOn _)
  exact (he (hAll k)).symm

theorem q54 {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    col1 a n=q17 (n-1) := by
  have hp : (fun x : ℕ => 1 ≤ x ∧ ∀ m, 1 ≤ m → a m+m≠x) =
      (fun x : ℕ => x ∈ Set.range q17) := by
    funext x
    apply propext
    rw [q22]
    constructor
    · rintro ⟨hx,hu⟩
      refine ⟨hx,?_⟩
      intro ht
      obtain ⟨i,hi,he⟩ := q45 ht
      have e : a i+i=x := by rw [q52 ha i hi,add_comm,q48 hi,he]
      exact hu i hi e
    · rintro ⟨hx,ht⟩
      refine ⟨hx,?_⟩
      intro i hi he
      rw [q52 ha i hi,add_comm,q48 hi] at he
      exact ht (he ▸ q44 hi)
  rw [col1,hp,q53 q24]

end OMA.A367832

namespace OMA.A367832

open OMA.S_oeis_a367832

private noncomputable def q55 (j : ℕ) : ℝ :=
  ((j + 1 : ℕ) : ℝ) * (1 + Real.sqrt 2) - Real.sqrt 2 / 2

noncomputable def q56 (j : ℕ) : ℕ :=
  ⌊((j + 1 : ℕ) : ℝ) * (1 + Real.sqrt 2) - Real.sqrt 2 / 2⌋₊

private noncomputable def q57 (j : ℕ) : ℕ := 2 * q56 j + j + 1

private theorem q58 : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs := Real.sqrt_nonneg (2 : ℝ)
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hs]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hs]

private theorem q59 (j : ℕ) : 0 ≤ q55 j := by
  obtain ⟨hlo, hhi⟩ := q58
  have hj : 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos j)
  have hp := mul_le_mul_of_nonneg_right hj (show 0 ≤ 1 + Real.sqrt 2 by linarith)
  unfold q55
  linarith

private theorem q60 (j : ℕ) : Irrational (q55 j) := by
  let q : ℚ := ((j + 1 : ℕ) : ℚ) - 1 / 2
  have hq : q ≠ 0 := by
    have hj : 1 ≤ ((j + 1 : ℕ) : ℚ) := by exact_mod_cast (Nat.succ_pos j)
    dsimp [q]
    linarith
  have h := (irrational_sqrt_two.ratCast_mul hq).natCast_add (j + 1)
  convert h using 1
  norm_num [q55, q]
  ring

private theorem q61 (j : ℕ) :
    (q56 j : ℝ) < q55 j ∧ q55 j < (q56 j : ℝ) + 1 := by
  change (⌊q55 j⌋₊ : ℝ) < q55 j ∧ q55 j < (⌊q55 j⌋₊ : ℝ) + 1
  exact ⟨lt_of_le_of_ne (Nat.floor_le (q59 j))
    ((q60 j).ne_nat _).symm, Nat.lt_floor_add_one _⟩

private theorem q62 (j : ℕ) :
    q55 (j + 1) = q55 j + 1 + Real.sqrt 2 := by
  simp only [q55, Nat.cast_add, Nat.cast_one]
  ring

private theorem q63 : q56 0 = 1 := by
  obtain ⟨hlo, hhi⟩ := q58
  change ⌊q55 0⌋₊ = 1
  apply (Nat.floor_eq_iff (q59 0)).2
  norm_num [q55]
  constructor <;> linarith

private theorem q64 (j : ℕ) :
    q56 j + 2 ≤ q56 (j + 1) ∧ q56 (j + 1) ≤ q56 j + 3 := by
  obtain ⟨hslo, hshi⟩ := q58
  obtain ⟨hl, hu⟩ := q61 j
  obtain ⟨hl', hu'⟩ := q61 (j + 1)
  rw [q62] at hl' hu'
  have h1 : (q56 j : ℝ) + 1 < (q56 (j + 1) : ℝ) := by linarith
  have h2 : (q56 (j + 1) : ℝ) < (q56 j : ℝ) + 4 := by linarith
  have h1' : q56 j + 1 < q56 (j + 1) := by exact_mod_cast h1
  have h2' : q56 (j + 1) < q56 j + 4 := by exact_mod_cast h2
  omega

private theorem q65 (j : ℕ) : 2 * j + 1 ≤ q56 j := by
  induction j with
  | zero => simp [q63]
  | succ j ih => have h := (q64 j).1; omega

private theorem q66 : StrictMono q56 :=
  strictMono_nat_of_lt_succ fun j => by have h := (q64 j).1; omega

/-- The third entry occupies the one gap between two consecutive pairs. -/
private theorem q67 (j : ℕ) :
    q56 (q56 j - 1) + 2 = q57 j ∧
      q56 (q56 j - 1 + 1) = q57 j + 1 := by
  let v := q56 j
  let i := v - 1
  let t := q55 j - (v : ℝ)
  have hv : 0 < v := by have h := q65 j; dsimp [v]; omega
  have hi : i + 1 = v := by dsimp [i]; omega
  have hi' : ((i + 1 : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast hi
  obtain ⟨hlo, hhi⟩ := q61 j
  have ht0 : 0 < t := by dsimp [t, v]; linarith
  have ht1 : t < 1 := by dsimp [t, v]; linarith
  have hc : 2 ≤ q57 j := by dsimp [q57, v] at *; omega
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨hslo, hshi⟩ := q58
  have hraw : q55 i = (q57 j : ℝ) - 1 - (Real.sqrt 2 - 1) * t := by
    unfold q55
    rw [hi']
    dsimp [q57, t, q55, v]
    push_cast
    linear_combination ((j : ℝ) + 1 / 2) * hsq
  have hd : 0 < Real.sqrt 2 - 1 := by linarith
  have hprod0 : 0 < (Real.sqrt 2 - 1) * t := mul_pos hd ht0
  have hprod1 : (Real.sqrt 2 - 1) * t < Real.sqrt 2 - 1 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht1 hd
  have ha : q56 i = q57 j - 2 := by
    change ⌊q55 i⌋₊ = q57 j - 2
    apply (Nat.floor_eq_iff (q59 i)).2
    rw [Nat.cast_sub hc, hraw]
    push_cast
    constructor <;> linarith
  have hb : q56 (i + 1) = q57 j + 1 := by
    change ⌊q55 (i + 1)⌋₊ = q57 j + 1
    apply (Nat.floor_eq_iff (q59 (i + 1))).2
    rw [q62, hraw]
    push_cast
    constructor <;> linarith
  exact ⟨by change q56 i + 2 = q57 j; omega, hb⟩

private theorem q68 (i : ℕ) :
    (1 + Real.sqrt 2) * (q55 i - 2 * ((i + 1 : ℕ) : ℝ) + 1) =
      ((i + 1 : ℕ) : ℝ) + Real.sqrt 2 / 2 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold q55
  linear_combination (((i + 1 : ℕ) : ℝ) - 1 / 2) * hsq

/-- Every pair gap of size three comes from one of the third entries. -/
private theorem q69 {i : ℕ} (hgap : q56 (i + 1) = q56 i + 3) :
    ∃ j, q56 j = i + 1 := by
  let j := q56 i + 1 - 2 * (i + 1)
  have hsub : 2 * (i + 1) ≤ q56 i + 1 := by have h := q65 i; omega
  have hj : ((j + 1 : ℕ) : ℝ) = (q56 i : ℝ) - 2 * ((i + 1 : ℕ) : ℝ) + 2 := by
    dsimp only [j]
    rw [Nat.cast_add, Nat.cast_sub hsub]
    push_cast
    ring
  obtain ⟨hl, hu⟩ := q61 i
  obtain ⟨hl', hu'⟩ := q61 (i + 1)
  have hcast : (q56 (i + 1) : ℝ) = (q56 i : ℝ) + 3 := by exact_mod_cast hgap
  have hv : ((i + 1 + 1 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h1 : q55 i - 2 * ((i + 1 : ℕ) : ℝ) + 1 < ((j + 1 : ℕ) : ℝ) := by
    rw [hj]
    linarith
  have h2 : ((j + 1 : ℕ) : ℝ) < q55 (i + 1) - 2 * ((i + 1 + 1 : ℕ) : ℝ) + 1 := by
    rw [hj, hv]
    rw [hcast] at hl'
    linarith
  have hs := Real.sqrt_nonneg (2 : ℝ)
  have hpos : 0 < 1 + Real.sqrt 2 := by linarith
  have hm1 := mul_lt_mul_of_pos_left h1 hpos
  have hm2 := mul_lt_mul_of_pos_left h2 hpos
  rw [q68] at hm1
  rw [q68, hv] at hm2
  refine ⟨j, ?_⟩
  change ⌊q55 j⌋₊ = i + 1
  apply (Nat.floor_eq_iff (q59 j)).2
  unfold q55
  constructor <;> linarith

private def q70 (j x : ℕ) : Prop :=
  x = q56 j ∨ x = q56 j + 1 ∨ x = q57 j

private theorem q71 {j x : ℕ} (h : q70 j x) :
    q56 j ≤ x := by
  rcases h with h | h | h
  · omega
  · omega
  · unfold q57 at h
    omega

private theorem q72 (x : ℕ) (hx : 0 < x) :
    ∃ j, q70 j x := by
  classical
  have hex : ∃ q, x < q56 q := ⟨x, by have h := q65 x; omega⟩
  have hfind := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    have hz : Nat.find hex = 0 := by omega
    rw [hz, q63] at hfind
    omega
  let i := Nat.find hex - 1
  have hi : i + 1 = Nat.find hex := by dsimp [i]; omega
  have hl : q56 i ≤ x := by
    exact le_of_not_gt (Nat.find_min hex (show i < Nat.find hex by omega))
  have hu : x < q56 (i + 1) := by rwa [hi]
  by_cases ha : x = q56 i
  · exact ⟨i, Or.inl ha⟩
  by_cases hb : x = q56 i + 1
  · exact ⟨i, Or.inr (Or.inl hb)⟩
  have hgap := (q64 i).2
  obtain ⟨j, hj⟩ := q69 (show q56 (i + 1) = q56 i + 3 by omega)
  have hh := (q67 j).1
  have he : q56 j - 1 = i := by omega
  rw [he] at hh
  exact ⟨j, Or.inr (Or.inr (by omega))⟩

private theorem q73 (i j : ℕ) : q56 i ≠ q56 j + 1 := by
  rcases lt_or_ge j i with h | h
  · have h1 := q66.monotone (show j + 1 ≤ i by omega)
    have h2 := (q64 j).1
    omega
  · have h1 := q66.monotone h
    omega

private theorem q74 (i j : ℕ) :
    q57 i ≠ q56 j ∧ q57 i ≠ q56 j + 1 := by
  set k := q56 i - 1
  have hk := q67 i
  change q56 k + 2 = q57 i ∧ q56 (k + 1) = q57 i + 1 at hk
  rcases le_or_gt j k with h | h
  · have h' := q66.monotone h
    omega
  · have h' := q66.monotone (show k + 1 ≤ j by omega)
    omega

private theorem q75 {n i : ℕ} (hi : i < n) :
    ¬ q70 i (q56 n) ∧ ¬ q70 i (q56 n + 1) := by
  have hm := q66 hi
  constructor
  · rintro (h | h | h)
    · omega
    · exact q73 n i h
    · exact (q74 i n).1 h.symm
  · rintro (h | h | h)
    · exact q73 i n h.symm
    · omega
    · exact (q74 i n).2 h.symm

private noncomputable def q76 (j : ℕ) : ℕ × ℕ × ℕ :=
  (q56 j, q56 j + 1, q57 j)

private noncomputable def q77 (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).reverse.map q76

private theorem q78 (n : ℕ) :
    q77 (n + 1) = q76 n :: q77 n := by
  simp [q77, List.range_succ, List.reverse_append]

private theorem q79 {n x : ℕ} :
    x ∈ (q77 n).flatMap (fun t => [t.1, t.2.1, t.2.2]) ↔
      ∃ i < n, q70 i x := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hx⟩
    change t ∈ ((List.range n).reverse.map q76) at ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    exact ⟨i, by simpa using hi, by simpa [q76, q70] using hx⟩
  · rintro ⟨i, hi, hx⟩
    refine ⟨q76 i, ?_, ?_⟩
    · change q76 i ∈ ((List.range n).reverse.map q76)
      exact List.mem_map.mpr ⟨i, by simpa using hi, rfl⟩
    · simpa [q76, q70] using hx

private theorem q80 {L : List ℕ} {x : ℕ}
    (hx : 0 < x) (hxL : x ∉ L) (hprev : ∀ y, 0 < y → y < x → y ∈ L) : mex L = x := by
  let q10 : Set ℕ := {y | 0 < y ∧ y ∉ L}
  have hx' : x ∈ q10 := ⟨hx, hxL⟩
  change sInf q10 = x
  refine le_antisymm (Nat.sInf_le hx') (le_of_not_gt ?_)
  intro h
  have hmem : sInf q10 ∈ q10 := Nat.sInf_mem ⟨x, hx'⟩
  exact hmem.2 (hprev _ hmem.1 h)

private theorem q81 (n : ℕ) :
    let L := (q77 n).flatMap (fun t => [t.1, t.2.1, t.2.2])
    mex L = q56 n ∧ mex (q56 n :: L) = q56 n + 1 := by
  dsimp only
  have ha := q65 n
  have hbelow (x : ℕ) (hx : 0 < x) (hxn : x < q56 n) :
      ∃ i < n, q70 i x := by
    obtain ⟨i, hi⟩ := q72 x hx
    exact ⟨i, q66.lt_iff_lt.mp ((q71 hi).trans_lt hxn), hi⟩
  constructor
  · apply q80 (by omega)
    · intro h
      obtain ⟨i, hi, hx⟩ := q79.mp h
      exact (q75 hi).1 hx
    · intro x hx hxn
      exact q79.mpr (hbelow x hx hxn)
  · apply q80 (by omega)
    · intro h
      rcases List.mem_cons.mp h with h | h
      · omega
      obtain ⟨i, hi, hx⟩ := q79.mp h
      exact (q75 hi).2 hx
    · intro x hx hxn
      by_cases h : x = q56 n
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (q79.mpr (hbelow x hx (by omega))))

private theorem q82 (n : ℕ) : trip n = q77 (n + 1) := by
  induction n with
  | zero =>
    simp [trip, q77, q76, q57, q63]
  | succ n ih =>
    rw [trip, ih, q78 (n + 1)]
    obtain ⟨ha, hb⟩ := q81 (n + 1)
    rw [ha, hb]
    have hthird : n + 1 + q56 (n + 1) + (q56 (n + 1) + 1) =
        q57 (n + 1) := by
      unfold q57
      omega
    simp only [q76, hthird]

theorem q83 (j : ℕ) : C j = 2 * q56 j + j + 1 := by
  rw [C, q82, q78]
  rfl

end OMA.A367832

namespace OMA.A367832

open OMA.S_oeis_a367832

theorem q84 {a : ℕ → ℕ} (ha : IsLexEarliest a) (j : ℕ) :
    a (a (q17 j)+q17 j)+(a (q17 j)+q17 j)=C j := by
  have hfirst : a (q17 j)+q17 j=q19 j := by
    calc
      a (q17 j)+q17 j = q17 j+q47 (q17 j) := by
        rw [q52 ha _ (q21 j), Nat.add_comm]
      _ = q39 (q17 j) := q48 (q21 j)
      _ = q19 j := q41 j
  obtain ⟨m,hm,hr⟩ := q38 j
  have hmpos : 0 < q19 j := hm ▸ q20 m
  have hh : m+1=q56 j := hr
  have hclosed : q19 j=q56 j+(j+1) := q37 j
  rw [hfirst,q83]
  calc
    a (q19 j)+q19 j = q19 j+q47 (q19 j) := by
      rw [q52 ha _ hmpos, Nat.add_comm]
    _ = q39 (q19 j) := q48 hmpos
    _ = q18 m := by rw [← hm,q40]
    _ = 2*q56 j+j+1 := by unfold q18; omega

end OMA.A367832

open OMA.S_oeis_a367832 OMA.A367832 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367832.main := by
  intro a ha n hn
  change a (a (col1 a n)+col1 a n)+(a (col1 a n)+col1 a n)=C (n-1)
  rw [q54 ha n]
  exact q84 ha (n-1)
