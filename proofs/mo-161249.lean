import OMAStatements.S_mo_161249
import Mathlib

open OMA.S_mo_161249

namespace OMA.P_mo_161249

/-! 1. Block sequence B_n -/

def B : ℕ → List Bool
  | 0 => [false]
  | n + 1 =>
    let w := B n
    let l := w.length
    (List.replicate (l + 1) w).flatten ++ (List.replicate l (true :: w)).flatten

lemma B_zero : B 0 = [false] := rfl

lemma length_flatten_replicate (k : ℕ) (w : List Bool) :
    (List.replicate k w).flatten.length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

lemma len_succ (n : ℕ) : (B (n + 1)).length = 2 * (B n).length * ((B n).length + 1) := by
  simp only [B, List.length_append, length_flatten_replicate, List.length_cons]
  ring

lemma len_pos (n : ℕ) : 0 < (B n).length := by
  induction n with
  | zero => simp [B]
  | succ n ih =>
    rw [len_succ]
    positivity

lemma len_ge_succ (n : ℕ) : n + 1 ≤ (B n).length := by
  induction n with
  | zero => simp [B]
  | succ n ih =>
    rw [len_succ]
    have h1 : 1 ≤ (B n).length := len_pos n
    nlinarith

lemma four_mul_len_le_succ (n : ℕ) : 4 * (B n).length ≤ (B (n + 1)).length := by
  rw [len_succ]
  have h1 : 1 ≤ (B n).length := len_pos n
  nlinarith

lemma B_prefix_succ (n : ℕ) : B n <+: B (n + 1) := by
  change B n <+: (List.replicate ((B n).length + 1) (B n)).flatten ++
    (List.replicate (B n).length (true :: B n)).flatten
  rw [List.replicate_succ, List.flatten_cons, List.append_assoc]
  exact List.prefix_append (B n) _

lemma B_prefix_of_le {r n : ℕ} (h : r ≤ n) : B r <+: B n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (B_prefix_succ _)

lemma B_append_B_prefix_succ (n : ℕ) : B n ++ B n <+: B (n + 1) := by
  have hpos : 0 < (B n).length := len_pos n
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  change B n ++ B n <+: (List.replicate ((B n).length + 1) (B n)).flatten ++
    (List.replicate (B n).length (true :: B n)).flatten
  rw [hk, List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
    ← List.append_assoc, List.append_assoc (B n ++ B n)]
  exact List.prefix_append (B n ++ B n) _

lemma suffix_flatten_replicate_cons (w : List Bool) (k : ℕ) :
    w <:+ (List.replicate (k + 1) (true :: w)).flatten := by
  have h : (List.replicate (k + 1) (true :: w)).flatten =
      (List.replicate k (true :: w)).flatten ++ (true :: w) := by
    rw [List.replicate_succ']
    simp
  rw [h]
  exact (List.suffix_cons true w).trans (List.suffix_append _ _)

lemma B_suffix_succ (n : ℕ) : B n <:+ B (n + 1) := by
  have hpos : 0 < (B n).length := len_pos n
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have h : B (n + 1) = (List.replicate ((B n).length + 1) (B n)).flatten ++
      (List.replicate (B n).length (true :: B n)).flatten := rfl
  rw [h]
  refine List.IsSuffix.trans ?_ (List.suffix_append _ _)
  have h2 : B n <:+ (List.replicate (k + 1) (true :: B n)).flatten :=
    suffix_flatten_replicate_cons (B n) k
  rw [hk]
  exact h2

lemma B_suffix_of_le {r n : ℕ} (h : r ≤ n) : B r <:+ B n := by
  induction h with
  | refl => exact List.suffix_rfl
  | step _ ih => exact ih.trans (B_suffix_succ _)

lemma B_one : B 1 = [false, false, true, false] := by
  decide

/-! 2. Block occurrences and separated concatenations -/

def HasBlockAt (w u : List Bool) (pos : ℕ) : Prop :=
  ∃ s t, w = s ++ u ++ t ∧ s.length = pos

lemma HasBlockAt.le {w u : List Bool} {pos : ℕ} (h : HasBlockAt w u pos) :
    pos + u.length ≤ w.length := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  simp only [List.length_append]
  omega

lemma HasBlockAt.get {w u : List Bool} {pos : ℕ} (h : HasBlockAt w u pos) (j : ℕ)
    (hj : j < u.length) : w[pos + j]'(by have := h.le; omega) = u[j] := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp

lemma HasBlockAt.trans {w v u : List Bool} {p q : ℕ}
    (hp : HasBlockAt w v p) (hq : HasBlockAt v u q) : HasBlockAt w u (p + q) := by
  obtain ⟨s, t, rfl, rfl⟩ := hp
  obtain ⟨s', t', rfl, rfl⟩ := hq
  exact ⟨s ++ s', t' ++ t, by simp [List.append_assoc], by simp⟩

lemma HasBlockAt.of_prefix {u v : List Bool} (h : u <+: v) : HasBlockAt v u 0 := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨[], t, by simp, rfl⟩

lemma HasBlockAt.of_suffix {u v : List Bool} (h : u <:+ v) :
    HasBlockAt v u (v.length - u.length) := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s, [], by simp, by simp⟩

lemma HasBlockAt.isInfix {w u : List Bool} {pos : ℕ} (h : HasBlockAt w u pos) : u <:+: w := by
  obtain ⟨s, t, rfl, _⟩ := h
  exact ⟨s, t, rfl⟩

lemma infix_iff_exists_hasBlockAt {w u : List Bool} :
    u <:+: w ↔ ∃ pos, HasBlockAt w u pos := by
  constructor
  · rintro ⟨s, t, rfl⟩
    exact ⟨s.length, s, t, rfl, rfl⟩
  · rintro ⟨pos, h⟩
    exact h.isInfix

lemma HasBlockAt.append_left {w₁ w₂ u : List Bool} {pos : ℕ} (h : HasBlockAt w₁ u pos) :
    HasBlockAt (w₁ ++ w₂) u pos := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  exact ⟨s, t ++ w₂, by simp [List.append_assoc], rfl⟩

lemma HasBlockAt.append_right {w₁ w₂ u : List Bool} {pos : ℕ} (h : HasBlockAt w₂ u pos) :
    HasBlockAt (w₁ ++ w₂) u (w₁.length + pos) := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  exact ⟨w₁ ++ s, t, by simp [List.append_assoc], by simp⟩

lemma infix_of_getElem {w u : List Bool} {pos : ℕ} (h1 : pos + u.length ≤ w.length)
    (h2 : ∀ j (hj : j < u.length), w[pos + j]'(by omega) = u[j]) : u <:+: w := by
  have hu : u = (w.drop pos).take u.length := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop]
      omega
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_drop]
      exact (h2 i hi1).symm
  rw [hu]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix


inductive IsSepConcat (u : List Bool) : List Bool → Prop
  | single : IsSepConcat u u
  | append_direct {w₁ w₂} : IsSepConcat u w₁ → IsSepConcat u w₂ → IsSepConcat u (w₁ ++ w₂)
  | append_sep {w₁ w₂} : IsSepConcat u w₁ → IsSepConcat u w₂ → IsSepConcat u (w₁ ++ [true] ++ w₂)

lemma IsSepConcat.isPrefix {u w : List Bool} (h : IsSepConcat u w) : u <+: w := by
  induction h with
  | single => exact List.prefix_rfl
  | append_direct _ _ ih₁ _ => exact ih₁.trans (List.prefix_append _ _)
  | append_sep _ _ ih₁ _ =>
    exact ih₁.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))

lemma IsSepConcat.isSuffix {u w : List Bool} (h : IsSepConcat u w) : u <:+ w := by
  induction h with
  | single => exact List.suffix_rfl
  | append_direct _ _ _ ih₂ => exact ih₂.trans (List.suffix_append _ _)
  | append_sep _ _ _ ih₂ => exact ih₂.trans (List.suffix_append _ _)

lemma IsSepConcat.length_ge {u w : List Bool} (h : IsSepConcat u w) : u.length ≤ w.length :=
  h.isPrefix.length_le

lemma isSepConcat_flatten_replicate {u w : List Bool} (hw : IsSepConcat u w) (k : ℕ) :
    IsSepConcat u (List.replicate (k + 1) w).flatten := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact IsSepConcat.append_direct hw ih

lemma isSepConcat_append_sep_replicate {u w₁ w : List Bool}
    (h₁ : IsSepConcat u w₁) (hw : IsSepConcat u w) (k : ℕ) :
    IsSepConcat u (w₁ ++ (List.replicate k (true :: w)).flatten) := by
  induction k with
  | zero => simpa using h₁
  | succ k ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    have h1 : true :: w = [true] ++ w := rfl
    rw [h1, ← List.append_assoc, ← List.append_assoc]
    exact IsSepConcat.append_sep ih hw

lemma isSepConcat_B {r n : ℕ} (h : r ≤ n) : IsSepConcat (B r) (B n) := by
  induction h with
  | refl => exact IsSepConcat.single
  | step _ ih =>
    change IsSepConcat (B r)
      ((List.replicate ((B _).length + 1) (B _)).flatten ++
        (List.replicate (B _).length (true :: B _)).flatten)
    exact isSepConcat_append_sep_replicate (isSepConcat_flatten_replicate ih _) ih _

lemma IsSepConcat.window_hasBlock {u w : List Bool} (h : IsSepConcat u w) (hu : 0 < u.length)
    (s : ℕ) (hs : s + 2 * u.length + 1 ≤ w.length) :
    ∃ t, s ≤ t ∧ t ≤ s + u.length + 1 ∧ HasBlockAt w u t := by
  induction h generalizing s with
  | single => omega
  | append_direct h₁ h₂ ih₁ ih₂ =>
    rename_i w₁ w₂
    simp only [List.length_append] at hs
    by_cases c1 : s + 2 * u.length + 1 ≤ w₁.length
    · obtain ⟨t, ht1, ht2, hb⟩ := ih₁ s c1
      exact ⟨t, ht1, ht2, hb.append_left⟩
    · by_cases c2 : w₁.length ≤ s
      · obtain ⟨t, ht1, ht2, hb⟩ := ih₂ (s - w₁.length) (by omega)
        refine ⟨w₁.length + t, by omega, by omega, hb.append_right⟩
      · by_cases c3 : w₁.length ≤ s + u.length + 1
        · refine ⟨w₁.length, by omega, c3, ?_⟩
          have hb := (HasBlockAt.of_prefix h₂.isPrefix).append_right (w₁ := w₁)
          simpa using hb
        · refine ⟨w₁.length - u.length, by omega, by omega, ?_⟩
          exact (HasBlockAt.of_suffix h₁.isSuffix).append_left
  | append_sep h₁ h₂ ih₁ ih₂ =>
    rename_i w₁ w₂
    simp only [List.length_append, List.length_singleton] at hs
    by_cases c1 : s + 2 * u.length + 1 ≤ w₁.length
    · obtain ⟨t, ht1, ht2, hb⟩ := ih₁ s c1
      exact ⟨t, ht1, ht2, (hb.append_left (w₂ := [true])).append_left⟩
    · by_cases c2 : w₁.length + 1 ≤ s
      · obtain ⟨t, ht1, ht2, hb⟩ := ih₂ (s - (w₁.length + 1)) (by omega)
        have hb' := hb.append_right (w₁ := w₁ ++ [true])
        simp only [List.length_append, List.length_singleton] at hb'
        exact ⟨w₁.length + 1 + t, by omega, by omega, hb'⟩
      · by_cases c3 : w₁.length + 1 ≤ s + u.length + 1
        · refine ⟨w₁.length + 1, by omega, c3, ?_⟩
          have hb := (HasBlockAt.of_prefix h₂.isPrefix).append_right (w₁ := w₁ ++ [true])
          simpa [List.length_append] using hb
        · refine ⟨w₁.length - u.length, by omega, by omega, ?_⟩
          exact ((HasBlockAt.of_suffix h₁.isSuffix).append_left (w₂ := [true])).append_left

lemma hasBlockAt_flatten_replicate (k : ℕ) (w : List Bool) (u : ℕ) (hu : u < k) :
    HasBlockAt (List.replicate k w).flatten w (u * w.length) := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    cases u with
    | zero =>
      simpa using (HasBlockAt.of_prefix (List.prefix_append w _))
    | succ u =>
      have hb := (ih u (by omega)).append_right (w₁ := w)
      have heq : w.length + u * w.length = (u + 1) * w.length := by ring
      simpa [heq] using hb

lemma hasBlockAt_flatten_replicate_cons (k : ℕ) (w : List Bool) (v : ℕ) (hv : v < k) :
    HasBlockAt (List.replicate k (true :: w)).flatten w (v * (w.length + 1) + 1) := by
  have hb := hasBlockAt_flatten_replicate k (true :: w) v hv
  have hcons : HasBlockAt (true :: w) w 1 := ⟨[true], [], by simp, rfl⟩
  have htr := hb.trans hcons
  simpa [List.length_cons] using htr

lemma B_succ_has_distance (n d : ℕ)
    (hd1 : (B n).length * (B n).length + 1 ≤ d)
    (hd2 : d ≤ ((B n).length + 2) * (B n).length) :
    ∃ i j, HasBlockAt (B (n + 1)) (B n) i ∧ HasBlockAt (B (n + 1)) (B n) j ∧ j = i + d := by
  set l := (B n).length
  have hl : 0 < l := len_pos n
  set d' := d - 1
  set m := d' / l
  set v := d' % l
  have hv : v < l := Nat.mod_lt d' hl
  have hdm : l * m + v = d' := Nat.div_add_mod d' l
  have hm1 : l ≤ m := by
    by_contra hlt
    have : m + 1 ≤ l := by omega
    have : l * m + v < l * l := by nlinarith
    omega
  have hm2 : m ≤ l + 1 := by
    by_contra hgt
    have : l + 2 ≤ m := by omega
    have : (l + 2) * l ≤ l * m + v := by nlinarith
    omega
  set u := l + 1 + v - m
  have hu : u < l + 1 := by omega
  have hB1 : HasBlockAt (B (n + 1)) (B n) (u * l) := by
    exact (hasBlockAt_flatten_replicate (l + 1) (B n) u hu).append_left
  have hB2 : HasBlockAt (B (n + 1)) (B n) ((l + 1) * l + (v * (l + 1) + 1)) := by
    have h := (hasBlockAt_flatten_replicate_cons l (B n) v hv).append_right
      (w₁ := (List.replicate (l + 1) (B n)).flatten)
    rw [length_flatten_replicate] at h
    exact h
  refine ⟨u * l, (l + 1) * l + (v * (l + 1) + 1), hB1, hB2, ?_⟩
  have hu_add : u + m = l + 1 + v := by omega
  have hd'def : d' = d - 1 := rfl
  have hd : d = l * m + v + 1 := by omega
  have e1 : u * l + l * m = l * (l + 1 + v) := by rw [← hu_add]; ring
  have e2 : (l + 1) * l + (v * (l + 1) + 1) = l * (l + 1 + v) + v + 1 := by ring
  rw [hd]
  linarith [e1, e2]

/-! 3. The subshift X and shift homeomorphism T -/

def slice (x : ℤ → Bool) (a : ℤ) (k : ℕ) : List Bool :=
  List.ofFn fun i : Fin k => x (a + (i : ℕ))

lemma slice_length (x : ℤ → Bool) (a : ℤ) (k : ℕ) : (slice x a k).length = k := by
  simp [slice]

lemma slice_getElem (x : ℤ → Bool) (a : ℤ) (k : ℕ) (i : ℕ) (hi : i < k) :
    (slice x a k)[i]'(by simpa [slice_length] using hi) = x (a + i) := by
  simp [slice]

def IsAllowed (w : List Bool) : Prop :=
  ∃ n : ℕ, w <:+: B n

def SubshiftSet : Set (ℤ → Bool) :=
  { x | ∀ (a : ℤ) (k : ℕ), IsAllowed (slice x a k) }

lemma isClosed_subshiftSet : IsClosed SubshiftSet := by
  rw [← closure_subset_iff_isClosed]
  intro x hx a k
  have hopen : IsOpen { y : ℤ → Bool | ∀ i : Fin k, y (a + (i : ℕ)) = x (a + (i : ℕ)) } := by
    have : { y : ℤ → Bool | ∀ i : Fin k, y (a + (i : ℕ)) = x (a + (i : ℕ)) } =
        ⋂ i : Fin k, { y : ℤ → Bool | y (a + (i : ℕ)) = x (a + (i : ℕ)) } := by
      ext y; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    have hc : Continuous (fun y : ℤ → Bool => y (a + ((i : ℕ) : ℤ))) := continuous_apply _
    exact (isOpen_discrete ({x (a + (i : ℕ))} : Set Bool)).preimage hc
  have hmem : x ∈ { y : ℤ → Bool | ∀ i : Fin k, y (a + (i : ℕ)) = x (a + (i : ℕ)) } := fun _ => rfl
  obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp hx _ hopen hmem
  have hslice : slice x a k = slice y a k := by
    apply List.ext_getElem
    · simp [slice_length]
    · intro i hi1 _
      have hi : i < k := by simpa [slice_length] using hi1
      rw [slice_getElem _ _ _ _ hi, slice_getElem _ _ _ _ hi]
      exact (hyU ⟨i, hi⟩).symm
  rw [hslice]
  exact hyS a k

def x0 (k : ℤ) : Bool :=
  if 0 ≤ k then (B k.toNat).getD k.toNat false
  else (B (-k).toNat).getD ((B (-k).toNat).length - (-k).toNat) false

lemma B_getElem_of_le {r n i : ℕ} (hrn : r ≤ n) (hi : i < (B r).length) :
    (B n)[i]'(lt_of_lt_of_le hi (B_prefix_of_le hrn).length_le) = (B r)[i] := by
  have hb := HasBlockAt.of_prefix (B_prefix_of_le hrn)
  simpa using hb.get i hi

lemma B_getElem_suffix_of_le {r n m : ℕ} (hrn : r ≤ n) (hm1 : 0 < m) (hm2 : m ≤ (B r).length) :
    (B n)[(B n).length - m]'(by have := (B_suffix_of_le hrn).length_le; omega) =
    (B r)[(B r).length - m]'(by omega) := by
  have hb := HasBlockAt.of_suffix (B_suffix_of_le hrn)
  have h := hb.get ((B r).length - m) (by omega)
  have heq : (B n).length - (B r).length + ((B r).length - m) = (B n).length - m := by
    have := (B_suffix_of_le hrn).length_le
    omega
  simp only [heq] at h
  exact h

lemma x0_nonneg {n : ℕ} {k : ℕ} (hk : k < (B n).length) :
    x0 (k : ℤ) = (B n)[k] := by
  have hk' : k < (B k).length := by have := len_ge_succ k; omega
  have e : x0 (k : ℤ) = (B k)[k] := by
    unfold x0
    rw [if_pos (by omega : (0 : ℤ) ≤ (k : ℤ)), Int.toNat_natCast, List.getD_eq_getElem _ _ hk']
  rw [e]
  have h1 := B_getElem_of_le (le_max_left k n) hk'
  have h2 := B_getElem_of_le (le_max_right k n) hk
  exact h1.symm.trans h2

lemma x0_neg {n : ℕ} {m : ℕ} (hm1 : 0 < m) (hm2 : m ≤ (B n).length) :
    x0 (-(m : ℤ)) = (B n)[(B n).length - m]'(by omega) := by
  have hneg : ¬ (0 ≤ -(m : ℤ)) := by omega
  have hm' : m ≤ (B m).length := by have := len_ge_succ m; omega
  have e : x0 (-(m : ℤ)) = (B m)[(B m).length - m]'(by omega) := by
    unfold x0
    rw [if_neg hneg, neg_neg, Int.toNat_natCast, List.getD_eq_getElem _ _ (by omega)]
  rw [e]
  have h1 := B_getElem_suffix_of_le (le_max_left m n) hm1 hm'
  have h2 := B_getElem_suffix_of_le (le_max_right m n) hm1 hm2
  exact h1.symm.trans h2

lemma x0_mem : x0 ∈ SubshiftSet := by
  intro a k
  obtain ⟨n, hn⟩ : ∃ n, n = (-a).toNat + (a + k).toNat + 1 := ⟨_, rfl⟩
  have hln : (-a).toNat + (a + k).toNat + 1 ≤ (B n).length := by
    have := len_ge_succ n
    omega
  have ha1 : -((B n).length : ℤ) ≤ a := by omega
  have ha2 : a + k ≤ (B n).length := by omega
  have hpos : slice x0 a k <:+: B n ++ B n := by
    refine infix_of_getElem (pos := (a + (B n).length).toNat)
      (by simp only [slice_length, List.length_append]; omega) (fun j hj => ?_)
    have hjk : j < k := by simpa [slice_length] using hj
    rw [slice_getElem _ _ _ _ hjk]
    by_cases hlt : a + j < 0
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -(a + j) := ⟨(-(a + j)).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hm1 : 0 < m := by omega
      have hm2 : m ≤ (B n).length := by omega
      have hidx : (a + (B n).length).toNat + j = (B n).length - m := by omega
      rw [List.getElem_append_left (by omega)]
      have heq : a + (j : ℤ) = -(m : ℤ) := by omega
      rw [heq, x0_neg hm1 hm2]
      simp only [hidx]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = a + j := ⟨(a + j).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hm' : m < (B n).length := by omega
      have hidx : (a + (B n).length).toNat + j - (B n).length = m := by omega
      rw [List.getElem_append_right (by omega)]
      have heq : a + (j : ℤ) = (m : ℤ) := by omega
      rw [heq, x0_nonneg hm']
      simp only [hidx]
  exact ⟨n + 1, hpos.trans (B_append_B_prefix_succ n).isInfix⟩


abbrev X : Type := SubshiftSet

def shiftFun (x : ℤ → Bool) : ℤ → Bool := fun k => x (k + 1)

def shiftInvFun (x : ℤ → Bool) : ℤ → Bool := fun k => x (k - 1)

lemma shiftFun_mem {x : ℤ → Bool} (hx : x ∈ SubshiftSet) : shiftFun x ∈ SubshiftSet := by
  intro a k
  have h : slice (shiftFun x) a k = slice x (a + 1) k := by
    apply List.ext_getElem
    · simp [slice_length]
    · intro i hi1 _
      have hi : i < k := by simpa [slice_length] using hi1
      rw [slice_getElem _ _ _ _ hi, slice_getElem _ _ _ _ hi]
      show x (a + (i : ℤ) + 1) = x (a + 1 + (i : ℤ))
      congr 1; ring
  rw [h]
  exact hx (a + 1) k

lemma shiftInvFun_mem {x : ℤ → Bool} (hx : x ∈ SubshiftSet) : shiftInvFun x ∈ SubshiftSet := by
  intro a k
  have h : slice (shiftInvFun x) a k = slice x (a - 1) k := by
    apply List.ext_getElem
    · simp [slice_length]
    · intro i hi1 _
      have hi : i < k := by simpa [slice_length] using hi1
      rw [slice_getElem _ _ _ _ hi, slice_getElem _ _ _ _ hi]
      show x (a + (i : ℤ) - 1) = x (a - 1 + (i : ℤ))
      congr 1; ring
  rw [h]
  exact hx (a - 1) k

def shiftHomeo : X ≃ₜ X where
  toFun x := ⟨shiftFun x.1, shiftFun_mem x.2⟩
  invFun x := ⟨shiftInvFun x.1, shiftInvFun_mem x.2⟩
  left_inv x := by
    ext k
    simp [shiftFun, shiftInvFun]
  right_inv x := by
    ext k
    simp [shiftFun, shiftInvFun]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun k => ?_
    exact (continuous_apply (k + 1)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun k => ?_
    exact (continuous_apply (k - 1)).comp continuous_subtype_val

lemma iterate_shiftHomeo_val (n : ℕ) (x : X) (k : ℤ) :
    (shiftHomeo^[n] x).1 k = x.1 (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shiftHomeo^[n] x).1 (k + 1) = x.1 (k + (n + 1 : ℕ))
    rw [ih]
    congr 1
    push_cast
    ring

lemma iterate_shiftHomeo_symm_val (n : ℕ) (x : X) (k : ℤ) :
    (shiftHomeo.symm^[n] x).1 k = x.1 (k - n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shiftHomeo.symm^[n] x).1 (k - 1) = x.1 (k - (n + 1 : ℕ))
    rw [ih]
    congr 1
    push_cast
    ring

lemma iterateZ_shiftHomeo_val (m : ℤ) (x : X) (k : ℤ) :
    (iterateZ shiftHomeo m x).1 k = x.1 (k + m) := by
  cases m with
  | ofNat n =>
    exact iterate_shiftHomeo_val n x k
  | negSucc n =>
    change (shiftHomeo.symm^[n + 1] x).1 k = x.1 (k + Int.negSucc n)
    rw [iterate_shiftHomeo_symm_val]
    congr 1 <;> omega

lemma iterateZ_shiftHomeo_continuous (m : ℤ) : Continuous (iterateZ shiftHomeo m) := by
  cases m with
  | ofNat n => exact shiftHomeo.continuous.iterate n
  | negSucc n => exact shiftHomeo.symm.continuous.iterate (n + 1)

lemma iterateZ_shiftHomeo_add (m₁ m₂ : ℤ) (x : X) :
    iterateZ shiftHomeo (m₁ + m₂) x = iterateZ shiftHomeo m₁ (iterateZ shiftHomeo m₂ x) := by
  ext k
  simp [iterateZ_shiftHomeo_val, add_assoc]

lemma iterateZ_shiftHomeo_zero (x : X) : iterateZ shiftHomeo 0 x = x := by
  ext k
  simp [iterateZ_shiftHomeo_val]

lemma iterateZ_shiftHomeo_injective (m : ℤ) : Function.Injective (iterateZ shiftHomeo m) := by
  intro x y h
  have := congrArg (iterateZ shiftHomeo (-m)) h
  simpa [← iterateZ_shiftHomeo_add, iterateZ_shiftHomeo_zero] using this

/-! 4. Topology and minimality -/

def cyl (z : X) (K : ℕ) : Set X :=
  { y | ∀ i : ℤ, -(K : ℤ) ≤ i → i ≤ K → y.1 i = z.1 i }

lemma exists_cyl_subset {U : Set X} (hU : IsOpen U) {z : X} (hz : z ∈ U) :
    ∃ K : ℕ, cyl z K ⊆ U := by
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  rw [isOpen_pi_iff] at hV
  obtain ⟨I, u, hu, hIU⟩ := hV z.1 hz
  refine ⟨I.sup Int.natAbs, fun y hy => hIU ?_⟩
  intro i hi
  have h1 : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) (Finset.mem_coe.mp hi)
  rw [hy i (by omega) (by omega)]
  exact (hu i hi).2

lemma isMinimal_shiftHomeo : IsMinimal shiftHomeo := by
  intro x
  rw [dense_iff_inter_open]
  intro U hU ⟨z, hz⟩
  obtain ⟨K, hK⟩ := exists_cyl_subset hU hz
  obtain ⟨r, hr⟩ := z.2 (-(K : ℤ)) (2 * K + 1)
  obtain ⟨a, ha⟩ := infix_iff_exists_hasBlockAt.mp hr
  obtain ⟨N, hN⟩ := x.2 0 (2 * (B r).length + 1)
  have hN' : slice x.1 0 (2 * (B r).length + 1) <:+: B (max N r) :=
    hN.trans (B_prefix_of_le (le_max_left N r)).isInfix
  obtain ⟨p, hp⟩ := infix_iff_exists_hasBlockAt.mp hN'
  have hsep : IsSepConcat (B r) (B (max N r)) := isSepConcat_B (le_max_right N r)
  have hple := hp.le
  have hale := ha.le
  rw [slice_length] at hple hale
  obtain ⟨t, ht1, ht2, hbt⟩ := hsep.window_hasBlock (len_pos r) p (by omega)
  have htle := hbt.le
  refine ⟨iterateZ shiftHomeo (((t - p + a : ℕ) : ℤ) + (K : ℤ)) x, hK ?_, ⟨_, rfl⟩⟩
  intro i hi1 hi2
  rw [iterateZ_shiftHomeo_val]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = i + K := ⟨(i + K).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hj' : j < 2 * K + 1 := by omega
  have e1 := ha.get j (by rw [slice_length]; exact hj')
  have e2 := hbt.get (a + j) (by omega)
  have e3 := hp.get (t - p + (a + j)) (by rw [slice_length]; omega)
  rw [slice_getElem _ _ _ _ hj'] at e1
  rw [slice_getElem _ _ _ _ (by omega)] at e3
  have heq : p + (t - p + (a + j)) = t + (a + j) := by omega
  simp only [heq] at e3
  have e4 : z.1 i = z.1 (-(K : ℤ) + (j : ℕ)) := congrArg z.1 (by omega)
  have e5 : x.1 (i + (((t - p + a : ℕ) : ℤ) + (K : ℤ))) =
      x.1 (0 + ((t - p + (a + j) : ℕ) : ℤ)) := congrArg x.1 (by omega)
  rw [e4, e5]
  exact e3.symm.trans (e2.trans e1)

/-! 5. Metric space and non-point-distality -/

lemma metrizable_X : TopologicalSpace.MetrizableSpace X := inferInstance

noncomputable def mX : MetricSpace X :=
  @TopologicalSpace.metrizableSpaceMetric X _ metrizable_X

lemma compactSpace_X : CompactSpace X :=
  isCompact_iff_compactSpace.mp isClosed_subshiftSet.isCompact

lemma continuous_dist_mX : Continuous (fun p : X × X => @dist X mX.toDist p.1 p.2) :=
  @continuous_dist X mX.toPseudoMetricSpace

lemma exists_radius_of_pos {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ x y : X, (∀ i : ℤ, -(M : ℤ) ≤ i → i ≤ M → x.1 i = y.1 i) →
      @dist X mX.toDist x y < ε := by
  haveI : CompactSpace X := compactSpace_X
  have hK : IsCompact { p : X × X | ε ≤ @dist X mX.toDist p.1 p.2 } :=
    (isClosed_le continuous_const continuous_dist_mX).isCompact
  let U : ℕ → Set (X × X) := fun M =>
    ⋃ i : ℤ, ⋃ (_ : -(M : ℤ) ≤ i ∧ i ≤ M), { p : X × X | p.1.1 i ≠ p.2.1 i }
  have hU_open : ∀ M, IsOpen (U M) := by
    intro M
    refine isOpen_iUnion fun i => isOpen_iUnion fun _ => ?_
    have hc1 : Continuous (fun p : X × X => p.1.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    have hc2 : Continuous (fun p : X × X => p.2.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    exact isOpen_ne_fun hc1 hc2
  have hcov : { p : X × X | ε ≤ @dist X mX.toDist p.1 p.2 } ⊆ ⋃ M, U M := by
    intro p hp
    have hp' : ε ≤ @dist X mX.toDist p.1 p.2 := hp
    have hne : p.1 ≠ p.2 := by
      intro heq
      have h0 : @dist X mX.toDist p.1 p.2 = 0 := by
        rw [heq]
        exact @dist_self X mX.toPseudoMetricSpace p.2
      linarith
    have hne' : p.1.1 ≠ p.2.1 := fun h => hne (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne'
    exact Set.mem_iUnion.mpr ⟨i.natAbs, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
      ⟨⟨by omega, by omega⟩, hi⟩⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hcov
  refine ⟨s.sup id, fun x y hxy => ?_⟩
  by_contra hge
  push_neg at hge
  have hmem : (x, y) ∈ ⋃ M ∈ s, U M := hs hge
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨M, hMs, hxyU⟩ := hmem
  have hxyU' : (x, y) ∈ ⋃ i : ℤ, ⋃ (_ : -(M : ℤ) ≤ i ∧ i ≤ M),
      { p : X × X | p.1.1 i ≠ p.2.1 i } := hxyU
  simp only [Set.mem_iUnion] at hxyU'
  obtain ⟨i, ⟨hi1, hi2⟩, hine⟩ := hxyU'
  have h1 : M ≤ s.sup id := Finset.le_sup (f := id) hMs
  exact hine (hxy i (by omega) (by omega))

lemma dense_U_prox (x : X) (k : ℕ) :
    Dense (⋃ m : ℤ, { y : X | @dist X mX.toDist (iterateZ shiftHomeo m x)
      (iterateZ shiftHomeo m y) < 1 / ((k : ℝ) + 1) }) := by
  have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨M, hM⟩ := exists_radius_of_pos hε
  rw [dense_iff_inter_open]
  intro V hV ⟨z, hz⟩
  obtain ⟨K, hK⟩ := exists_cyl_subset hV hz
  obtain ⟨r0, hr0⟩ := z.2 (-(K : ℤ)) (2 * K + 1)
  obtain ⟨r, hr_def⟩ : ∃ r, r = max r0 (2 * M + 1) := ⟨_, rfl⟩
  have hr0r : r0 ≤ r := by omega
  have hMr : 2 * M + 1 ≤ r := by omega
  have hr : slice z.1 (-(K : ℤ)) (2 * K + 1) <:+: B r :=
    hr0.trans (B_prefix_of_le hr0r).isInfix
  obtain ⟨a, ha⟩ := infix_iff_exists_hasBlockAt.mp hr
  have hale := ha.le
  rw [slice_length] at hale
  obtain ⟨L, hL⟩ : ∃ L, L = (B r).length := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (B (r + 1)).length := ⟨_, rfl⟩
  have hlr : 2 * M + 1 ≤ L := by have := len_ge_succ r; omega
  have hl_ge : 4 * L ≤ l := by rw [hL, hl]; exact four_mul_len_le_succ r
  have hLpos : 0 < L := by rw [hL]; exact len_pos r
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = l * l + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := x.2 (-(K : ℤ) - a + (d0 : ℕ)) (2 * L + 1)
  have hN' : slice x.1 (-(K : ℤ) - a + (d0 : ℕ)) (2 * L + 1) <:+: B (max N r) :=
    hN.trans (B_prefix_of_le (le_max_left N r)).isInfix
  obtain ⟨px, hpx⟩ := infix_iff_exists_hasBlockAt.mp hN'
  have hpxle := hpx.le
  rw [slice_length] at hpxle
  have hsep : IsSepConcat (B r) (B (max N r)) := isSepConcat_B (le_max_right N r)
  obtain ⟨t, ht1, ht2, hbt⟩ := hsep.window_hasBlock (len_pos r) px (by omega)
  have htle := hbt.le
  obtain ⟨dt, hdt⟩ : ∃ dt, dt = t - px := ⟨_, rfl⟩
  have hdt_le : dt ≤ L + 1 := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = d0 + dt := ⟨_, rfl⟩
  have hd1 : l * l + 1 ≤ d := by omega
  have hd2 : d ≤ (l + 2) * l := by
    have e : (l + 2) * l = l * l + 2 * l := by ring
    rw [e]
    omega
  obtain ⟨i, j, hBi, hBj, hji⟩ := B_succ_has_distance (r + 1) d
    (by rw [← hl]; exact hd1) (by rw [← hl]; exact hd2)
  have hBr_i : HasBlockAt (B (r + 1 + 1)) (B r) i := by
    have h := hBi.trans (HasBlockAt.of_prefix (B_prefix_of_le (Nat.le_succ r)))
    rwa [Nat.add_zero] at h
  have hBr_j : HasBlockAt (B (r + 1 + 1)) (B r) j := by
    have h := hBj.trans (HasBlockAt.of_prefix (B_prefix_of_le (Nat.le_succ r)))
    rwa [Nat.add_zero] at h
  have hile := hBr_i.le
  have hjle := hBr_j.le
  refine ⟨iterateZ shiftHomeo ((i : ℤ) + K + a) ⟨x0, x0_mem⟩, hK ?_,
    Set.mem_iUnion.mpr ⟨-(K : ℤ) - a + (d : ℕ) + M, ?_⟩⟩
  · intro s hs1 hs2
    rw [iterateZ_shiftHomeo_val]
    obtain ⟨idx, hidx⟩ : ∃ idx : ℕ, (idx : ℤ) = s + K :=
      ⟨(s + K).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hidx' : idx < 2 * K + 1 := by omega
    have e1 := ha.get idx (by rw [slice_length]; exact hidx')
    rw [slice_getElem _ _ _ _ hidx'] at e1
    have e2 := hBr_i.get (a + idx) (by omega)
    have e3 : x0 (((i + (a + idx) : ℕ) : ℤ)) = (B (r + 1 + 1))[i + (a + idx)]'(by omega) :=
      x0_nonneg (by omega)
    have e4 : x0 (s + ((i : ℤ) + K + a)) = x0 (((i + (a + idx) : ℕ) : ℤ)) :=
      congrArg x0 (by omega)
    have e5 : z.1 s = z.1 (-(K : ℤ) + (idx : ℕ)) := congrArg z.1 (by omega)
    show x0 (s + ((i : ℤ) + K + a)) = z.1 s
    exact e4.trans (e3.trans (e2.trans (e1.trans e5.symm)))
  · apply hM
    intro s hs1 hs2
    simp only [iterateZ_shiftHomeo_val]
    show x.1 (s + (-(K : ℤ) - a + (d : ℕ) + M)) =
      x0 (s + (-(K : ℤ) - a + (d : ℕ) + M) + ((i : ℤ) + K + a))
    obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = s + M := ⟨(s + M).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hu' : u < L := by omega
    have f1 := hpx.get (dt + u) (by rw [slice_length]; omega)
    rw [slice_getElem _ _ _ _ (by omega)] at f1
    have f2 := hbt.get u (by omega)
    have heq : px + (dt + u) = t + u := by omega
    simp only [heq] at f1
    have g1 := hBr_j.get u (by omega)
    have g2 : x0 (((j + u : ℕ) : ℤ)) = (B (r + 1 + 1))[j + u]'(by omega) :=
      x0_nonneg (by omega)
    have g3 : x0 (s + (-(K : ℤ) - a + (d : ℕ) + M) + ((i : ℤ) + K + a)) =
        x0 (((j + u : ℕ) : ℤ)) := congrArg x0 (by omega)
    have f3 : x.1 (s + (-(K : ℤ) - a + (d : ℕ) + M)) =
        x.1 (-(K : ℤ) - a + (d0 : ℕ) + ((dt + u : ℕ) : ℤ)) := congrArg x.1 (by omega)
    exact f3.trans (f1.symm.trans (f2.trans (g1.symm.trans (g2.symm.trans g3.symm))))

lemma nontrivial_X : Nontrivial X := by
  refine ⟨⟨x0, x0_mem⟩, iterateZ shiftHomeo 2 ⟨x0, x0_mem⟩, ?_⟩
  intro h
  have h0 := congrArg (fun p : X => p.1 0) h
  simp only [iterateZ_shiftHomeo_val, zero_add] at h0
  have hx0 : x0 0 = false := by
    have := x0_nonneg (n := 1) (k := 0) (by rw [B_one]; decide)
    simpa [B_one] using this
  have hx2 : x0 2 = true := by
    have := x0_nonneg (n := 1) (k := 2) (by rw [B_one]; decide)
    simpa [B_one] using this
  rw [hx0, hx2] at h0
  exact Bool.false_ne_true h0

lemma dense_ne (x : X) : Dense { y : X | y ≠ x } := by
  by_contra hnd
  have hx_open : IsOpen ({x} : Set X) := by
    by_contra h
    exact hnd (dense_compl_singleton_iff_not_open.mpr h)
  have hdisc : DiscreteTopology X := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro w
    obtain ⟨v, hw, m, hm⟩ := dense_iff_inter_open.mp (isMinimal_shiftHomeo w) {x} hx_open ⟨x, rfl⟩
    have hvx : v = x := Set.mem_singleton_iff.mp hw
    have hmw : iterateZ shiftHomeo m w = x := hm.trans hvx
    have hpre : {w} = (iterateZ shiftHomeo m) ⁻¹' {x} := by
      ext u
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl; exact hmw
      · intro hu
        exact iterateZ_shiftHomeo_injective m (hu.trans hmw.symm)
    rw [hpre]
    exact hx_open.preimage (iterateZ_shiftHomeo_continuous m)
  haveI : CompactSpace X := compactSpace_X
  haveI : Finite X := finite_of_compact_of_discrete
  haveI : Nontrivial X := nontrivial_X
  obtain ⟨z, hzx⟩ := exists_ne x
  haveI : Nonempty {p : X × X // p.1 ≠ p.2} := ⟨⟨(z, x), hzx⟩⟩
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min
    (fun p : {p : X × X // p.1 ≠ p.2} => @dist X mX.toDist p.1.1 p.1.2)
  have hδ : 0 < @dist X mX.toDist p₀.1.1 p₀.1.2 :=
    (@dist_pos X mX p₀.1.1 p₀.1.2).mpr p₀.2
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hz_open : IsOpen ({z} : Set X) := isOpen_discrete {z}
  obtain ⟨y, hyz, hym⟩ := dense_iff_inter_open.mp (dense_U_prox x k) {z} hz_open ⟨z, rfl⟩
  have hyz' : y = z := Set.mem_singleton_iff.mp hyz
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hym
  have hm' : @dist X mX.toDist (iterateZ shiftHomeo m x) (iterateZ shiftHomeo m y) <
      1 / ((k : ℝ) + 1) := hm
  have hne_m : iterateZ shiftHomeo m x ≠ iterateZ shiftHomeo m y := by
    intro h
    exact hzx ((iterateZ_shiftHomeo_injective m h).trans hyz').symm
  have hle := hp₀ ⟨(iterateZ shiftHomeo m x, iterateZ shiftHomeo m y), hne_m⟩
  have hle' : @dist X mX.toDist p₀.1.1 p₀.1.2 ≤
      @dist X mX.toDist (iterateZ shiftHomeo m x) (iterateZ shiftHomeo m y) := hle
  linarith

lemma exists_proximal_ne (x : X) :
    ∃ y : X, y ≠ x ∧ ∀ k : ℕ, ∃ m : ℤ,
      @dist X mX.toDist (iterateZ shiftHomeo m x) (iterateZ shiftHomeo m y) <
        1 / ((k : ℝ) + 1) := by
  haveI : CompactSpace X := compactSpace_X
  haveI : Nonempty X := ⟨⟨x0, x0_mem⟩⟩
  let f : ℕ → Set X := fun n =>
    Nat.casesOn n { y | y ≠ x } (fun k => ⋃ m : ℤ, { y : X |
      @dist X mX.toDist (iterateZ shiftHomeo m x) (iterateZ shiftHomeo m y) <
        1 / ((k : ℝ) + 1) })
  have hf_open : ∀ n, IsOpen (f n) := by
    intro n
    cases n with
    | zero => exact isOpen_ne
    | succ k =>
      refine isOpen_iUnion fun m => ?_
      have hc : Continuous (fun y : X => @dist X mX.toDist (iterateZ shiftHomeo m x)
          (iterateZ shiftHomeo m y)) :=
        continuous_dist_mX.comp (continuous_const.prodMk (iterateZ_shiftHomeo_continuous m))
      exact isOpen_lt hc continuous_const
  have hf_dense : ∀ n, Dense (f n) := by
    intro n
    cases n with
    | zero => exact dense_ne x
    | succ k => exact dense_U_prox x k
  have hInter : Dense (⋂ n, f n) := dense_iInter_of_isOpen_nat hf_open hf_dense
  obtain ⟨y, hy⟩ := hInter.nonempty
  have hy' : ∀ n, y ∈ f n := Set.mem_iInter.mp hy
  refine ⟨y, hy' 0, fun k => ?_⟩
  have h' : y ∈ ⋃ m : ℤ, { y : X |
      @dist X mX.toDist (iterateZ shiftHomeo m x) (iterateZ shiftHomeo m y) <
        1 / ((k : ℝ) + 1) } := hy' (k + 1)
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h'
  exact ⟨m, hm⟩

end OMA.P_mo_161249

theorem OMA.solution : type_of% @OMA.S_mo_161249.main := by
  refine ⟨OMA.P_mo_161249.X, OMA.P_mo_161249.mX, OMA.P_mo_161249.compactSpace_X,
    ⟨⟨OMA.P_mo_161249.x0, OMA.P_mo_161249.x0_mem⟩⟩,
    (inferInstance : TotallyDisconnectedSpace OMA.P_mo_161249.X),
    OMA.P_mo_161249.shiftHomeo, OMA.P_mo_161249.isMinimal_shiftHomeo, ?_⟩
  rintro ⟨x, hdistal, _⟩
  obtain ⟨y, hy_ne, hy⟩ := OMA.P_mo_161249.exists_proximal_ne x
  refine hy_ne (hdistal y ?_)
  unfold IsProximal
  apply le_antisymm
  · by_contra hgt
    push_neg at hgt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgt
    obtain ⟨m, hm⟩ := hy k
    have hbdd : BddBelow (Set.range fun n : ℤ =>
        @dist OMA.P_mo_161249.X OMA.P_mo_161249.mX.toDist
          (iterateZ OMA.P_mo_161249.shiftHomeo n x)
          (iterateZ OMA.P_mo_161249.shiftHomeo n y)) :=
      ⟨0, by
        rintro _ ⟨n, rfl⟩
        exact @dist_nonneg OMA.P_mo_161249.X OMA.P_mo_161249.mX.toPseudoMetricSpace _ _⟩
    exact lt_irrefl _ (lt_of_le_of_lt (ciInf_le hbdd m) (hm.trans hk))
  · exact le_ciInf fun n => @dist_nonneg OMA.P_mo_161249.X
      OMA.P_mo_161249.mX.toPseudoMetricSpace _ _
