import OMAStatements.S_oeis_a097399

/-!
A097399: the maximum determinant for all n >= 0.
Original proof: @arcstone09; prior shortening: @wezn (#65871).
Symmetry reduction and unpacked certificate: @follperson with OpenAI Codex.
Source: https://oeis.org/A097399
Related positive-entry result: Brother U. Alfred, Note on Third Order
Determinants, Fibonacci Quarterly 3(1) (1965), 59-60.
https://www.fq.math.ca/Scanned/3-1/alfred2.pdf
The kernel checks one representative of each orbit under row/column cycles,
transpose and simultaneous interchange of the last two rows and columns.
The latter two symmetries make the upper off-diagonal entry the least of
the four off-axis entries, reducing the exhaustive certificate by a factor of four.
-/

-- Numeric
namespace A097399Numeric

def det (n : ℤ) (l : List ℤ) : ℤ :=
  let a := n + l.getD 0 0
  let b := n + l.getD 1 0
  let c := n + l.getD 2 0
  let d := n + l.getD 3 0
  let e := n + l.getD 4 0
  let f := n + l.getD 5 0
  let g := n + l.getD 6 0
  let h := n + l.getD 7 0
  let i := n + l.getD 8 0
  a * (e*i-f*h) - b * (d*i-f*g) + c * (d*h-e*g)

def fastSlope (l : List ℤ) : ℤ :=
  let da := l.getD 3 0 - l.getD 0 0
  let eb := l.getD 4 0 - l.getD 1 0
  let fc := l.getD 5 0 - l.getD 2 0
  let ga := l.getD 6 0 - l.getD 0 0
  let hb := l.getD 7 0 - l.getD 1 0
  let ic := l.getD 8 0 - l.getD 2 0
  (eb-da)*(ic-ga)-(fc-da)*(hb-ga)

def bounds (l : List ℤ) : Bool :=
  let b := det 0 l
  let s := fastSlope l
  decide (b ≤ 86 ∧ s+b ≤ 104 ∧ 2*s+b ≤ 172 ∧ 12*s+b ≤ 972 ∧ s ≤ 81)

end A097399Numeric

-- Core
namespace A097399Research

def offsets : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]

def matrix (n : ℤ) (l : List ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => n + l.getD (3 * i.val + j.val) 0

def det (n : ℤ) (l : List ℤ) : ℤ :=
  let a := n + l.getD 0 0
  let b := n + l.getD 1 0
  let c := n + l.getD 2 0
  let d := n + l.getD 3 0
  let e := n + l.getD 4 0
  let f := n + l.getD 5 0
  let g := n + l.getD 6 0
  let h := n + l.getD 7 0
  let i := n + l.getD 8 0
  a * (e*i-f*h) - b * (d*i-f*g) + c * (d*h-e*g)

theorem det_eq_matrix (n : ℤ) (l : List ℤ) : det n l = (matrix n l).det := by
  simp [det, matrix, Matrix.det_fin_three]
  ring

def slope (l : List ℤ) : ℤ := det 1 l - det 0 l

theorem affine (n : ℤ) (l : List ℤ) : det n l = n * slope l + det 0 l := by
  simp only [slope, det]
  ring

def bounds (l : List ℤ) : Bool :=
  let b := det 0 l
  let s := slope l
  decide (b ≤ 86 ∧ s+b ≤ 104 ∧ 2*s+b ≤ 172 ∧ 12*s+b ≤ 972 ∧ s ≤ 81)

def Certificate : Prop := offsets.permutations.all bounds = true

def answer (n : ℕ) : ℤ :=
  if n = 0 then 86 else if n = 1 then 104 else if n ≤ 12 then 80*n+12 else 81*n

theorem upper_from_certificate (hc : Certificate) (n : ℕ) (l : List ℤ)
    (hl : l.Perm offsets) : det n l ≤ answer n := by
  have hb : bounds l = true := List.all_eq_true.mp hc l (List.mem_permutations.mpr hl)
  have h : det 0 l ≤ 86 ∧ slope l + det 0 l ≤ 104 ∧
      2*slope l + det 0 l ≤ 172 ∧ 12*slope l + det 0 l ≤ 972 ∧ slope l ≤ 81 := by
    simpa only [bounds, decide_eq_true_eq] using hb
  rw [affine]
  unfold answer
  split_ifs with h0 h1 h12
  · subst n; norm_num; exact h.1
  · subst n; norm_num; exact h.2.1
  · have hn2 : (2 : ℤ) ≤ n := by omega
    have hn12 : (n : ℤ) ≤ 12 := by omega
    have hleft := mul_nonneg (sub_nonneg.mpr hn2) (sub_nonneg.mpr h.2.2.2.1)
    have hright := mul_nonneg (sub_nonneg.mpr hn12) (sub_nonneg.mpr h.2.2.1)
    nlinarith
  · have hn12 : (12 : ℤ) ≤ n := by omega
    have hm := mul_nonneg (sub_nonneg.mpr hn12) (sub_nonneg.mpr h.2.2.2.2)
    nlinarith [h.2.2.2.1]

def w0 : List ℤ := [-4,-3,0,1,-1,4,-2,3,2]
def w1 : List ℤ := [-4,-3,1,2,-1,3,-2,4,0]
def w2 : List ℤ := [-4,-1,3,2,-3,1,0,4,-2]
def w3 : List ℤ := [-4,-1,2,3,-3,0,1,4,-2]

theorem w0_perm : w0.Perm offsets := by decide
theorem w1_perm : w1.Perm offsets := by decide
theorem w2_perm : w2.Perm offsets := by decide
theorem w3_perm : w3.Perm offsets := by decide

theorem w0_det (n : ℤ) : det n w0 = 4*n+86 := by
  simp [det, w0]; ring
theorem w1_det (n : ℤ) : det n w1 = 32*n+72 := by
  simp [det, w1]; ring
theorem w2_det (n : ℤ) : det n w2 = 80*n+12 := by
  simp [det, w2]; ring
theorem w3_det (n : ℤ) : det n w3 = 81*n := by
  simp [det, w3]; ring

theorem attained (n : ℕ) : ∃ l, l.Perm offsets ∧ det n l = answer n := by
  unfold answer
  split_ifs with h0 h1 h12
  · subst n; exact ⟨w0, w0_perm, by simpa using w0_det 0⟩
  · subst n; exact ⟨w1, w1_perm, by simpa using w1_det 1⟩
  · exact ⟨w2, w2_perm, w2_det n⟩
  · exact ⟨w3, w3_perm, w3_det n⟩

def arrangements : Finset (List ℤ) := offsets.permutations.toFinset

theorem arrangements_nonempty : arrangements.Nonempty := by
  refine ⟨offsets, ?_⟩
  simp only [arrangements, List.mem_toFinset, List.mem_permutations]
  exact List.Perm.refl _

def a (n : ℕ) : ℤ :=
  arrangements.sup' arrangements_nonempty (fun l => (matrix n l).det)

theorem formula_from_certificate (hc : Certificate) (n : ℕ) : a n = answer n := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro l hl
    rw [← det_eq_matrix]
    exact upper_from_certificate hc n l (List.mem_permutations.mp (List.mem_toFinset.mp hl))
  · obtain ⟨l, hl, hd⟩ := attained n
    have hm : l ∈ arrangements := List.mem_toFinset.mpr (List.mem_permutations.mpr hl)
    have hh := Finset.le_sup' (fun l => (matrix (n : ℤ) l).det) hm
    change (matrix (n : ℤ) l).det ≤ a n at hh
    rw [← det_eq_matrix, hd] at hh
    exact hh

-- Coefficient of (86-68X+50X²+12X³+X¹³)/(1-X)².
end A097399Research

-- Symmetry
namespace A097399Research

theorem fastSlope_eq (l : List ℤ) : A097399Numeric.fastSlope l = slope l := by
  simp only [A097399Numeric.fastSlope, slope, det]
  ring

theorem numeric_bounds_eq (l : List ℤ) : A097399Numeric.bounds l = bounds l := by
  simp only [A097399Numeric.bounds, bounds, fastSlope_eq]
  rfl

def indices (r c : Fin 3) : List ℕ :=
  (List.range 9).map fun k => 3*((k/3+r.val)%3)+(k%3+c.val)%3

def rotate (r c : Fin 3) (l : List ℤ) : List ℤ :=
  (indices r c).map (fun k => l.getD k 0)

lemma reconstruct (l : List ℤ) (hl : l.length = 9) :
    (List.range 9).map (fun k => l.getD k 0) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem l 0 hi'

lemma rotate_perm (r c : Fin 3) (l : List ℤ) (hl : l.length = 9) :
    (rotate r c l).Perm l := by
  have hp : (indices r c).Perm (List.range 9) := by
    fin_cases r <;> fin_cases c <;> decide
  simpa only [rotate, reconstruct l hl] using hp.map (fun k => l.getD k 0)

lemma rotate_det (r c : Fin 3) (n : ℤ) (l : List ℤ) :
    det n (rotate r c l) = det n l := by
  fin_cases r <;> fin_cases c <;> simp [rotate, indices, det] <;> ring

lemma bounds_of_det_eq (l k : List ℤ)
    (h0 : det 0 l = det 0 k) (h1 : det 1 l = det 1 k) : bounds l = bounds k := by
  apply Bool.eq_iff_iff.mpr
  simp [bounds, slope, h0, h1]

lemma normalize (l : List ℤ) (hp : l.Perm offsets) :
    ∃ tail, tail.Perm [-3,-2,-1,0,1,2,3,4] ∧ bounds l = bounds (-4 :: tail) := by
  have hl : l.length = 9 := by simpa [offsets] using hp.length_eq
  have hm : (-4 : ℤ) ∈ l := hp.mem_iff.mpr (by simp [offsets])
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hm
  have hkl : k < 9 := by omega
  let r : Fin 3 := ⟨k/3, by omega⟩
  let c : Fin 3 := ⟨k%3, by omega⟩
  have hh : (rotate r c l).head? = some (-4) := by
    rw [rotate, indices, show List.range 9 = [0,1,2,3,4,5,6,7,8] by decide]
    simp only [List.map_cons, List.head?_cons, Nat.zero_div, Nat.zero_mod, zero_add]
    have hi : 3*(r.val%3)+c.val%3 = k := by dsimp [r,c]; omega
    rw [hi, List.getD_eq_getElem l 0 hk, he]
  have hr := (rotate_perm r c l hl).trans hp
  cases hrot : rotate r c l with
  | nil => simp [hrot] at hh
  | cons x tail =>
    have hx : x = -4 := by simpa [hrot] using hh
    subst x
    refine ⟨tail, ?_, ?_⟩
    · simpa only [offsets, hrot, List.erase_cons_head] using hr.erase (-4)
    · exact bounds_of_det_eq _ _ (by rw [← hrot, rotate_det]) (by rw [← hrot, rotate_det])

end A097399Research



namespace A097399Research

def Canonical (l : List ℤ) : Prop :=
  l.getD 1 0 ≤ l.getD 2 0 ∧ l.getD 1 0 ≤ l.getD 3 0 ∧ l.getD 1 0 ≤ l.getD 6 0

def symmetryIndices : Fin 4 → List ℕ
  | 0 => [0,1,2,3,4,5,6,7,8]
  | 1 => [0,3,6,1,4,7,2,5,8]
  | 2 => [0,2,1,6,8,7,3,5,4]
  | _ => [0,6,3,2,8,5,1,7,4]

def symmetry (t : Fin 4) (l : List ℤ) : List ℤ :=
  (symmetryIndices t).map (fun k => l.getD k 0)

lemma symmetry_perm (t : Fin 4) (l : List ℤ) (hl : l.length = 9) :
    (symmetry t l).Perm l := by
  have hp : (symmetryIndices t).Perm (List.range 9) := by fin_cases t <;> decide
  simpa only [symmetry, reconstruct l hl] using hp.map (fun k => l.getD k 0)

lemma symmetry_det (t : Fin 4) (n : ℤ) (l : List ℤ) :
    det n (symmetry t l) = det n l := by
  fin_cases t <;> simp [symmetry, symmetryIndices, det] <;> ring

lemma canonical_exists (l : List ℤ) : ∃ t, Canonical (symmetry t l) := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [Canonical, symmetry, symmetryIndices, List.getD_eq_getElem?_getD] at h0 h1 h2 h3
  omega

lemma normalize_canonical (l : List ℤ) (hp : l.Perm offsets) :
    ∃ tail, tail.Perm [-3,-2,-1,0,1,2,3,4] ∧
      bounds l = bounds (-4 :: tail) ∧ Canonical (-4 :: tail) := by
  obtain ⟨tail, ht, he⟩ := normalize l hp
  obtain ⟨t, hc⟩ := canonical_exists (-4 :: tail)
  have hl : (-4 :: tail).length = 9 := by have := ht.length_eq; simp_all
  have hs := symmetry_perm t (-4 :: tail) hl
  have hh : (symmetry t (-4 :: tail)).head? = some (-4) := by
    fin_cases t <;> rfl
  cases hz : symmetry t (-4 :: tail) with
  | nil => simp [hz] at hh
  | cons x xs =>
    have hx : x = -4 := by simpa [hz] using hh
    subst x
    refine ⟨xs, ?_, ?_, by simpa [hz] using hc⟩
    · have hp' := hs.trans (List.Perm.cons (-4) ht)
      simpa only [hz, List.erase_cons_head] using hp'.erase (-4)
    · rw [he]
      exact bounds_of_det_eq _ _ (by rw [← hz, symmetry_det]) (by rw [← hz, symmetry_det])

end A097399Research

namespace A097399Numeric

def branchOK (l : List ℤ) : Bool :=
  if l.length = 3 then decide (l.getD 1 0 ≤ l.getD 2 0)
  else if l.length = 4 then decide (l.getD 1 0 ≤ l.getD 3 0)
  else if l.length = 7 then decide (l.getD 1 0 ≤ l.getD 6 0)
  else true

def leaf : List ℤ → Bool
  | [a,b,c,d,e,f,g,h,i] =>
    let B := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    let S := ((e-b)-(d-a))*((i-c)-(g-a))-((f-c)-(d-a))*((h-b)-(g-a))
    decide (B ≤ 86 ∧ S+B ≤ 104 ∧ 2*S+B ≤ 172 ∧ 12*S+B ≤ 972 ∧ S ≤ 81)
  | _ => false

lemma leaf_eq (l : List ℤ) (hl : l.length = 9) : leaf l = bounds l := by
  have hh : l = [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0,
      l.getD 5 0, l.getD 6 0, l.getD 7 0, l.getD 8 0] := by
    calc l = (List.range 9).map (fun k => l.getD k 0) := (A097399Research.reconstruct l hl).symm
         _ = _ := by rfl
  rw [hh]
  simp [leaf, bounds, det, fastSlope]

def checkCanonical : ℕ → List ℤ → List ℤ → Bool
  | 0, acc, _ => leaf acc
  | k+1, acc, rest => rest.all fun x =>
      if branchOK (acc ++ [x]) then checkCanonical k (acc ++ [x]) (rest.erase x) else true

lemma branchOK_of_canonical (l suffix : List ℤ)
    (hc : A097399Research.Canonical (l ++ suffix)) : branchOK l = true := by
  unfold branchOK
  split_ifs with h3 h4 h7
  · simpa only [decide_eq_true_eq, List.getD_append l suffix 0 1 (by omega),
      List.getD_append l suffix 0 2 (by omega)] using hc.1
  · simpa only [decide_eq_true_eq, List.getD_append l suffix 0 1 (by omega),
      List.getD_append l suffix 0 3 (by omega)] using hc.2.1
  · simpa only [decide_eq_true_eq, List.getD_append l suffix 0 1 (by omega),
      List.getD_append l suffix 0 6 (by omega)] using hc.2.2
  · rfl

lemma checkCanonical_sound (k : ℕ) (acc rest suffix : List ℤ)
    (hp : suffix.Perm rest) (hl : suffix.length = k) (htotal : acc.length + k = 9)
    (hcanon : A097399Research.Canonical (acc ++ suffix))
    (hc : checkCanonical k acc rest = true) : bounds (acc ++ suffix) = true := by
  induction k generalizing acc rest suffix with
  | zero =>
    have hs : suffix = [] := List.length_eq_zero_iff.mp hl
    subst suffix
    simpa only [checkCanonical, leaf_eq acc (by simpa using htotal), List.append_nil] using hc
  | succ k ih =>
    cases suffix with
    | nil => simp at hl
    | cons x xs =>
      have hx : x ∈ rest := hp.mem_iff.mp (by simp)
      have hp' : xs.Perm (rest.erase x) := by simpa only [List.erase_cons_head] using hp.erase x
      have hcan : A097399Research.Canonical ((acc ++ [x]) ++ xs) := by
        simpa only [List.append_assoc, List.singleton_append] using hcanon
      have hg := branchOK_of_canonical (acc ++ [x]) xs hcan
      have hh := List.all_eq_true.mp hc x hx
      simp only [hg, if_true] at hh
      simpa only [List.append_assoc, List.singleton_append] using
        ih (acc ++ [x]) (rest.erase x) xs hp' (by simpa using hl) (by simp only [List.length_append, List.length_singleton]; omega) hcan hh

end A097399Numeric


namespace A097399Numeric

def rootChunk (x : ℤ) := checkCanonical 7 [-4,x] ([-3,-2,-1,0,1,2,3,4].erase x)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem chunk0 : rootChunk (-3) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem chunk1 : rootChunk (-2) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem chunk2 : rootChunk (-1) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem chunk3 : rootChunk (0) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem chunk4 : rootChunk (1) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem chunk5 : rootChunk (2) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem chunk6 : rootChunk (3) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem chunk7 : rootChunk (4) = true := by decide +kernel

theorem checked : checkCanonical 8 [-4] [-3,-2,-1,0,1,2,3,4] = true := by
  apply List.all_eq_true.mpr
  intro x hx
  change rootChunk x = true
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7

end A097399Numeric

-- Certified
namespace A097399Research

theorem normalized_bounds (tail : List ℤ)
    (ht : tail.Perm [-3,-2,-1,0,1,2,3,4])
    (hcanon : Canonical (-4 :: tail)) : bounds (-4 :: tail) = true := by
  have hl : tail.length = 8 := by simpa using ht.length_eq
  have hc := A097399Numeric.checkCanonical_sound 8 [-4] [-3,-2,-1,0,1,2,3,4] tail ht hl
    (by rfl) hcanon A097399Numeric.checked
  rw [numeric_bounds_eq] at hc
  exact hc

theorem finite_certificate : Certificate := by
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨tail, ht, heq, hcanon⟩ := normalize_canonical l (List.mem_permutations.mp hl)
  rw [heq]
  exact normalized_bounds tail ht hcanon

theorem formula (n : ℕ) : a n = answer n :=
  formula_from_certificate finite_certificate n

end A097399Research

-- Series
namespace A097399Series

def answer (n : ℕ) : ℤ :=
  if n = 0 then 86 else if n = 1 then 104 else if n ≤ 12 then 80*n+12 else 81*n

set_option maxHeartbeats 2000000 in
theorem answer_series :
    PowerSeries.mk answer * (1 - PowerSeries.X)^2 =
      PowerSeries.X^13 + 12*PowerSeries.X^3 + 50*PowerSeries.X^2 -
        68*PowerSeries.X + (86 : PowerSeries ℤ) := by
  have expand (f : PowerSeries ℤ) :
      f * (1 - PowerSeries.X)^2 =
        f - (f*PowerSeries.X + f*PowerSeries.X) + (f*PowerSeries.X)*PowerSeries.X := by ring
  rw [expand]
  have c12 : (12 : PowerSeries ℤ) = PowerSeries.C 12 := by simp
  have c50 : (50 : PowerSeries ℤ) = PowerSeries.C 50 := by simp
  have c68 : (68 : PowerSeries ℤ) = PowerSeries.C 68 := by simp
  have c86 : (86 : PowerSeries ℤ) = PowerSeries.C 86 := by simp
  rw [c12, c50, c68, c86]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_C,
      PowerSeries.coeff_zero_mul_X]
    norm_num [answer]
  | succ n =>
    cases n with
    | zero =>
      simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_C,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X]
      norm_num [answer]
    | succ n =>
      simp only [map_add, map_sub,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_C]
      unfold answer
      split_ifs <;> norm_num only [Nat.cast_add, Nat.cast_one] <;> first | contradiction | omega

end A097399Series

-- Bridge
namespace A097399Research

theorem generating_function :
    PowerSeries.mk a * (1 - PowerSeries.X)^2 =
      PowerSeries.X^13 + 12*PowerSeries.X^3 + 50*PowerSeries.X^2 -
        68*PowerSeries.X + (86 : PowerSeries ℤ) := by
  have h : a = A097399Series.answer := by
    funext n
    exact formula n
  rw [h]
  exact A097399Series.answer_series

end A097399Research

-- RegistrationProof
namespace OMA.S_oeis_a097399

theorem model_eq (n : ℕ) : a n = A097399Research.a n := rfl

theorem verified_main :
    PowerSeries.mk a * (1 - PowerSeries.X) ^ 2 =
      PowerSeries.X ^ 13 + 12 * PowerSeries.X ^ 3 +
        50 * PowerSeries.X ^ 2 - 68 * PowerSeries.X + (86 : PowerSeries ℤ) := by
  have h : a = A097399Research.a := funext model_eq
  rw [h]
  exact A097399Research.generating_function

end OMA.S_oeis_a097399

theorem OMA.solution : type_of% @OMA.S_oeis_a097399.main :=
  OMA.S_oeis_a097399.verified_main
