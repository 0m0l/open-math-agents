import OMAStatements.S_oeis_a324480
import Mathlib

namespace OMA.Aux324480
open OMA.S_oeis_a324480

lemma moves_succ (R : ℕ) : moves (R+1) = moves R ++ List.replicate (R/2+1) (dir R) := by
  simp [moves, List.range_succ, List.flatMap_append]

lemma moves_prefix (R n : ℕ) : moves R <+: moves (R+n) := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih => rw [← add_assoc, moves_succ]; exact ih.trans (List.prefix_append _ _)

lemma moves_length_ge (R : ℕ) : R ≤ (moves R).length := by
  induction R with
  | zero => simp
  | succ R ih => rw [moves_succ, List.length_append, List.length_replicate]; omega

lemma take_eq_of_prefix {l1 l2 : List (ℤ×ℤ)} (h : l1 <+: l2) {k : ℕ} (hk : k ≤ l1.length) :
    l1.take k = l2.take k := by
  rw [List.prefix_iff_eq_take] at h
  conv_lhs => rw [h]
  rw [List.take_take]; congr 1; omega

lemma pos_eq (k R : ℕ) (hk : k ≤ (moves R).length) : pos k = ((moves R).take k).sum := by
  unfold pos
  rcases le_total (2*k+2) R with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [take_eq_of_prefix (moves_prefix _ n) (by have := moves_length_ge (2*k+2); omega)]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    rw [hn, take_eq_of_prefix (moves_prefix R n) hk]

def blk (j : ℕ) : List (ℤ×ℤ) :=
  List.replicate (2*j+1) (1,0) ++ List.replicate (2*j+1) (0,1) ++
    List.replicate (2*j+2) (-1,0) ++ List.replicate (2*j+2) (0,-1)

lemma moves_four (j : ℕ) : moves (4*j+4) = moves (4*j) ++ blk j := by
  have h1 := moves_succ (4*j); have h2 := moves_succ (4*j+1)
  have h3 := moves_succ (4*j+2); have h4 := moves_succ (4*j+3)
  have d0 : dir (4*j) = (1,0) := by simp [dir]
  have d1 : dir (4*j+1) = (0,1) := by simp [dir]
  have d2 : dir (4*j+2) = (-1,0) := by simp [dir]
  have d3 : dir (4*j+3) = (0,-1) := by simp [dir]
  rw [d0, show 4*j/2+1 = 2*j+1 by omega] at h1
  rw [d1, show (4*j+1)/2+1 = 2*j+1 by omega] at h2
  rw [d2, show (4*j+2)/2+1 = 2*j+2 by omega] at h3
  rw [d3, show (4*j+3)/2+1 = 2*j+2 by omega] at h4
  rw [show 4*j+4 = 4*j+3+1 from rfl, h4, h3, h2, h1]
  simp [blk, List.append_assoc]

lemma blk_length (j : ℕ) : (blk j).length = 8*j+6 := by simp [blk]; omega

lemma moves_len (j : ℕ) : (moves (4*j)).length = 4*j^2+2*j := by
  induction j with
  | zero => simp [moves]
  | succ j ih =>
    rw [show 4*(j+1) = 4*j+4 by ring, moves_four, List.length_append, ih, blk_length]; ring

lemma moves_sum (j : ℕ) : (moves (4*j)).sum = (-(j:ℤ), -(j:ℤ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 4*(j+1) = 4*j+4 by ring, moves_four, List.sum_append, ih]
    refine Prod.ext ?_ ?_ <;> simp [blk, List.sum_replicate] <;> ring

lemma take_rep_sum (i n : ℕ) (v : ℤ×ℤ) :
    ((List.replicate n v).take i).sum = ((min i n : ℕ) : ℤ) • v := by
  rw [List.take_replicate, List.sum_replicate, natCast_zsmul]

lemma blk_take (j i : ℕ) : ((blk j).take i).sum =
    (((min i (2*j+1) : ℕ):ℤ) - ((min (i - (2*j+1) - (2*j+1)) (2*j+2) : ℕ):ℤ),
     ((min (i - (2*j+1)) (2*j+1) : ℕ):ℤ) - ((min (i - (2*j+1) - (2*j+1) - (2*j+2)) (2*j+2) : ℕ):ℤ)) := by
  simp only [blk, List.take_append, List.sum_append, take_rep_sum, List.length_append,
    List.length_replicate]
  ext <;> simp <;> omega

lemma pos_block (j i : ℕ) (hi : i ≤ 8*j+6) : pos (4*j^2+2*j+i) =
    (-(j:ℤ) + (((min i (2*j+1) : ℕ):ℤ) - ((min (i - (2*j+1) - (2*j+1)) (2*j+2) : ℕ):ℤ)),
     -(j:ℤ) + (((min (i - (2*j+1)) (2*j+1) : ℕ):ℤ) - ((min (i - (2*j+1) - (2*j+1) - (2*j+2)) (2*j+2) : ℕ):ℤ))) := by
  have hl : 4*j^2+2*j+i ≤ (moves (4*j+4)).length := by
    rw [moves_four, List.length_append, moves_len, blk_length]; omega
  rw [pos_eq _ _ hl, moves_four, List.take_append, List.sum_append, moves_len,
    List.take_of_length_le (by rw [moves_len]; omega), moves_sum,
    show 4*j^2+2*j+i - (4*j^2+2*j) = i by omega, blk_take]
  rfl

end OMA.Aux324480

namespace OMA.Aux324480
open OMA.S_oeis_a324480

lemma posA (j i : ℕ) (hi : i ≤ 2*j+1) : pos (4*j^2+2*j+i) = (-(j:ℤ) + i, -(j:ℤ)) := by
  rw [pos_block j i (by omega)]; ext <;> simp <;> omega
lemma posB (j i : ℕ) (hi : 2*j+1 ≤ i) (hi' : i ≤ 4*j+2) :
    pos (4*j^2+2*j+i) = ((j:ℤ) + 1, (i:ℤ) - 3*j - 1) := by
  rw [pos_block j i (by omega)]; ext <;> simp <;> omega
lemma posC (j i : ℕ) (hi : 4*j+2 ≤ i) (hi' : i ≤ 6*j+4) :
    pos (4*j^2+2*j+i) = (5*(j:ℤ) + 3 - i, (j:ℤ) + 1) := by
  rw [pos_block j i (by omega)]; ext <;> simp <;> omega
lemma posD (j i : ℕ) (hi : 6*j+4 ≤ i) (hi' : i ≤ 8*j+6) :
    pos (4*j^2+2*j+i) = (-(j:ℤ) - 1, 7*(j:ℤ) + 5 - i) := by
  rw [pos_block j i (by omega)]; ext <;> simp <;> omega

lemma exists_block (k : ℕ) : ∃ j i : ℕ, i < 8*j+6 ∧ k = 4*j^2+2*j+i := by
  induction k with
  | zero => exact ⟨0, 0, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨j, i, hi, rfl⟩ := ih
    by_cases h : i + 1 < 8*j+6
    · exact ⟨j, i+1, h, by ring⟩
    · exact ⟨j+1, 0, by omega, by have : i = 8*j+5 := by omega
                                  subst this; ring⟩

def rg (p : ℤ×ℤ) : ℤ := max |p.1| |p.2|
def off (p : ℤ×ℤ) : ℤ :=
  if p.1 = rg p ∧ -rg p < p.2 then p.2 + rg p - 1
  else if p.2 = rg p then 3*rg p - 1 - p.1
  else if p.1 = -rg p then 5*rg p - 1 - p.2 else 7*rg p - 1 + p.1
def idx (p : ℤ×ℤ) : ℤ := if rg p = 0 then 0 else (2*rg p - 1)^2 + off p

lemma idx_pos (k : ℕ) : idx (pos k) = k := by
  obtain ⟨j, i, hi, rfl⟩ := exists_block k
  by_cases h1 : i ≤ 2*j
  · rw [posA j i (by omega)]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have : i = 0 := by omega
      subst this; simp [idx, rg]
    have hc : rg (-(j:ℤ) + i, -(j:ℤ)) = j := by simp only [rg, abs_eq_max_neg]; omega
    simp only [idx, off, hc]
    split_ifs <;> (try simp only [true_and, and_true, not_true, not_false_eq_true] at *) <;> first | omega | (push_cast; linarith)
  by_cases h2 : i ≤ 4*j+2
  · rw [posB j i (by omega) h2]
    have hc : rg ((j:ℤ) + 1, (i:ℤ) - 3*j - 1) = j + 1 := by simp only [rg, abs_eq_max_neg]; omega
    simp only [idx, off, hc]
    split_ifs <;> (try simp only [true_and, and_true, not_true, not_false_eq_true] at *) <;> first | omega | (push_cast; linarith)
  by_cases h3 : i ≤ 6*j+4
  · rw [posC j i (by omega) h3]
    have hc : rg (5*(j:ℤ) + 3 - i, (j:ℤ) + 1) = j + 1 := by simp only [rg, abs_eq_max_neg]; omega
    simp only [idx, off, hc]
    split_ifs <;> (try simp only [true_and, and_true, not_true, not_false_eq_true] at *) <;> first | omega | (push_cast; linarith)
  · rw [posD j i (by omega) (by omega)]
    have hc : rg (-(j:ℤ) - 1, 7*(j:ℤ) + 5 - i) = j + 1 := by simp only [rg, abs_eq_max_neg]; omega
    simp only [idx, off, hc]
    split_ifs <;> (try simp only [true_and, and_true, not_true, not_false_eq_true] at *) <;> first | omega | (push_cast; linarith)

lemma off_bounds (p : ℤ×ℤ) (h : rg p ≠ 0) : 0 ≤ off p ∧ off p < 8 * rg p := by
  obtain ⟨x, y⟩ := p
  simp only [off, rg, abs_eq_max_neg] at h ⊢
  split_ifs <;> omega

lemma rg_nonneg (p : ℤ×ℤ) : 0 ≤ rg p := by simp only [rg, abs_eq_max_neg]; omega

lemma idx_lt_of_rg_lt {p q : ℤ×ℤ} (h : rg p < rg q) : idx p < idx q := by
  have hp := rg_nonneg p
  have hq : rg q ≠ 0 := by omega
  have bq := off_bounds q hq
  unfold idx; rw [if_neg hq]
  by_cases hp0 : rg p = 0
  · rw [if_pos hp0]; nlinarith
  · rw [if_neg hp0]
    have bp := off_bounds p hp0
    nlinarith

def Cov (a b t : ℤ) : Prop :=
  (0 < a ∧ 0 < b ∧ t = a + b) ∨ (a < 0 ∧ b < 0 ∧ t = a + b) ∨ (0 < a ∧ b < 0 ∧ t = a - b) ∨
  (a < 0 ∧ 0 < b ∧ t = a - b) ∨ (0 < a ∧ -a < b ∧ b < 0 ∧ t = a) ∨
  (a < 0 ∧ 0 < b ∧ b ≤ -a ∧ t = a) ∨ (a = 0 ∧ 0 < b ∧ t = -b)

lemma cov_pos (a b t M : ℤ) (hb : b ≠ 0) (ht : 0 < t) (hl : a = t ∨ a - b = t ∨ a + b = t)
    (m1 : a ≤ M) (m2 : -a ≤ M) (m3 : b ≤ M) (m4 : -b ≤ M) (hM : M = a ∨ M = -a ∨ M = b ∨ M = -b)
    (hT : M ≤ t) (h3 : M = t → (if a = t ∧ -t < b then b + t - 1 else if b = t then 3*t-1-a
      else if a = -t then 5*t-1-b else 7*t-1+a) < t - 1) : Cov a b t := by
  unfold Cov
  by_cases he : M = t
  · have h5 := h3 he
    split_ifs at h5 <;> (rcases hl with hl|hl|hl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))); exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)); exact Or.inl ⟨by omega, by omega, by omega⟩)
  · (rcases hl with hl|hl|hl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))); exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)); exact Or.inl ⟨by omega, by omega, by omega⟩)

lemma cov_neg (a b t M : ℤ) (hb : b ≠ 0) (ht : t < 0) (hl : a = t ∨ a - b = t ∨ a + b = t)
    (m1 : a ≤ M) (m2 : -a ≤ M) (m3 : b ≤ M) (m4 : -b ≤ M) (hM : M = a ∨ M = -a ∨ M = b ∨ M = -b)
    (hT : M ≤ -t) (h3 : M = -t → (if a = -t ∧ -(-t) < b then b + -t - 1 else if b = -t then 3*(-t)-1-a
      else if a = -(-t) then 5*(-t)-1-b else 7*(-t)-1+a) < -5*t - 1) : Cov a b t := by
  unfold Cov
  by_cases he : M = -t
  · have h5 := h3 he
    split_ifs at h5 <;> (rcases hl with hl|hl|hl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))); (by_cases ha0 : a = 0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))))); exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))); exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  · (rcases hl with hl|hl|hl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))); (by_cases ha0 : a = 0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))))); exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))); exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))

lemma max_facts (a b : ℤ) : a ≤ max |a| |b| ∧ -a ≤ max |a| |b| ∧ b ≤ max |a| |b| ∧ -b ≤ max |a| |b| ∧
    (max |a| |b| = a ∨ max |a| |b| = -a ∨ max |a| |b| = b ∨ max |a| |b| = -b) := by
  simp only [abs_eq_max_neg]; omega

lemma cover (a b t : ℤ) (hb : b ≠ 0) (ht : t ≠ 0) (hl : a = t ∨ a - b = t ∨ a + b = t)
    (hlt : idx (a,b) < idx (t,0)) : Cov a b t := by
  have h1 : rg (a,b) ≤ rg (t,0) := by
    by_contra h
    exact absurd (idx_lt_of_rg_lt (not_le.1 h)) (not_lt.2 hlt.le)
  have ht0 : rg (t,0) ≠ 0 := by simp only [rg, abs_eq_max_neg]; omega
  have h3 : rg (a,b) = rg (t,0) → off (a,b) < off (t,0) := by
    intro he
    have hab : rg (a,b) ≠ 0 := by rw [he]; exact ht0
    unfold idx at hlt; rw [if_neg ht0, if_neg hab, he] at hlt; linarith
  have hrt : rg (t,0) = |t| := by simp [rg]
  have hot : off (t,0) = if 0 < t then t - 1 else -5*t - 1 := by
    simp only [off, hrt]
    rcases lt_or_gt_of_ne ht with h | h
    · rw [abs_of_neg h, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      ring
    · rw [abs_of_pos h, if_pos ⟨rfl, by omega⟩, if_pos h]; ring
  have hoa : rg (a,b) = |t| → off (a,b) = (if a = |t| ∧ -|t| < b then b + |t| - 1
      else if b = |t| then 3*|t| - 1 - a else if a = -|t| then 5*|t| - 1 - b else 7*|t| - 1 + a) := by
    intro he; simp only [off, he]
  rw [hot, hrt] at h3; rw [hrt] at h1
  have hra : rg (a,b) = max |a| |b| := rfl
  rw [hra] at h1 h3 hoa
  obtain ⟨m1, m2, m3, m4, hM⟩ := max_facts a b
  rcases lt_or_gt_of_ne ht with htn | htp
  · rw [abs_of_neg htn] at h1 h3 hoa
    simp only [if_neg (show ¬ (0:ℤ) < t by omega)] at h3
    exact cov_neg a b t _ hb htn hl m1 m2 m3 m4 hM h1 (fun he => (hoa he) ▸ h3 he)
  · rw [abs_of_pos htp] at h1 h3 hoa
    simp only [if_pos htp] at h3
    exact cov_pos a b t _ hb htp hl m1 m2 m3 m4 hM h1 (fun he => (hoa he) ▸ h3 he)

end OMA.Aux324480

namespace OMA.Aux324480
open OMA.S_oeis_a324480

lemma tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma tab_getD (n j : ℕ) (h : j < n) : (tab n).getD j 0 = val j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · rw [tab, List.getD_append _ _ _ _ (by rw [tab_length]; exact h'), ih h']
    · rfl

lemma val_eq (k : ℕ) : val k = next (tab k) := by
  unfold val
  rw [tab, List.getD_append_right _ _ _ _ (by rw [tab_length]), tab_length]
  simp

lemma next_mem (L : List ℕ) :
    next L ∈ {m : ℕ | ∀ j < L.length, SameLine (pos j) (pos L.length) → L.getD j 0 ≠ m} := by
  apply Nat.sInf_mem
  obtain ⟨m0, hm0⟩ := Infinite.exists_notMem_finset L.toFinset
  refine ⟨m0, fun j hj _ he => hm0 ?_⟩
  rw [List.mem_toFinset, ← he, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

lemma greedy (j k : ℕ) (h : j < k) (hs : SameLine (pos j) (pos k)) : val j ≠ val k := by
  have hm := next_mem (tab k)
  simp only [Set.mem_setOf_eq, tab_length] at hm
  rw [val_eq k, ← tab_getD k j h]
  exact hm j h hs

lemma blocked (k m : ℕ) (h : m < val k) : ∃ j < k, SameLine (pos j) (pos k) ∧ val j = m := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  have hm : m ∈ {m : ℕ | ∀ j < (tab k).length, SameLine (pos j) (pos (tab k).length) → (tab k).getD j 0 ≠ m} := by
    intro j hj hs
    rw [tab_length] at hj hs
    rw [tab_getD k j hj]
    exact hc j hj hs
  have := Nat.sInf_le hm
  rw [val_eq] at h
  unfold next at h
  omega

lemma sameLine_symm {p q : ℤ×ℤ} (h : SameLine p q) : SameLine q p := by
  unfold SameLine at *; omega

lemma axis_exists (t : ℤ) : ∃ k, pos k = (t, 0) := by
  rcases lt_trichotomy t 0 with h | h | h
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, t = -(j:ℤ) - 1 := ⟨(-t-1).toNat, by omega⟩
    refine ⟨4*j^2+2*j+(7*j+5), ?_⟩
    rw [posD j _ (by omega) (by omega), hj]; ext <;> simp
  · exact ⟨0, by subst h; rfl⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, t = (j:ℤ) + 1 := ⟨(t-1).toNat, by omega⟩
    refine ⟨4*j^2+2*j+(3*j+1), ?_⟩
    rw [posB j _ (by omega) (by omega), hj]; ext <;> simp

noncomputable def kt (t : ℤ) : ℕ := Classical.choose (axis_exists t)
lemma hkt (t : ℤ) : pos (kt t) = (t, 0) := Classical.choose_spec (axis_exists t)

noncomputable def w (t : ℤ) : ℝ := 1 / |(t:ℝ)|
lemma w_nonneg (t : ℤ) : 0 ≤ w t := by unfold w; positivity
lemma w_le_one (t : ℤ) : w t ≤ 1 := by
  unfold w
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · have : (1:ℝ) ≤ |(t:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    exact div_le_one_of_le₀ this (abs_nonneg _)

noncomputable def S (N : ℕ) : ℝ := ∑ t ∈ Finset.Icc (-(N:ℤ)) N, w t

lemma S_succ (N : ℕ) : S (N+1) = S N + 2 / ((N:ℝ)+1) := by
  unfold S
  have he : Finset.Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) =
      insert ((N:ℤ)+1) (insert (-(N:ℤ)-1) (Finset.Icc (-(N:ℤ)) N)) := by
    ext x; simp; omega
  rw [he, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have h1 : w ((N:ℤ)+1) = 1 / ((N:ℝ)+1) := by
    unfold w; push_cast; rw [abs_of_pos (by positivity)]
  have h2 : w (-(N:ℤ)-1) = 1 / ((N:ℝ)+1) := by
    unfold w; push_cast; rw [abs_of_neg (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])]; ring_nf
  rw [h1, h2]; ring

lemma S_eq (N : ℕ) : S N = 2 * (harmonic N : ℝ) := by
  induction N with
  | zero => simp [S, w]
  | succ N ih =>
    rw [S_succ, ih, harmonic_succ]; push_cast; ring

lemma S_lower (N : ℕ) : 2 * Real.log ((N:ℝ)+1) ≤ S N := by
  rw [S_eq]; have := log_add_one_le_harmonic N; push_cast at this; linarith

lemma S_double (N : ℕ) (h : 1 ≤ N) : S (2*N) ≤ S N + 4 := by
  rw [S_eq, S_eq]
  have h1 := harmonic_le_one_add_log (2*N)
  have h2 := log_add_one_le_harmonic N
  have hN : (1:ℝ) ≤ N := by exact_mod_cast h
  have h3 : Real.log (((2*N : ℕ)) : ℝ) = Real.log 2 + Real.log N := by
    push_cast; rw [Real.log_mul (by norm_num) (by positivity)]
  have h4 : Real.log N ≤ Real.log ((N:ℝ)+1) := Real.log_le_log (by positivity) (by linarith)
  have h5 := Real.log_two_lt_d9
  push_cast at h1 h2 h3
  linarith

lemma S1 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    1/(x+y) ≤ 1/2 * (1/y) + 1/32 * (1/x) + 3/8 * (1/(x+y)) := by
  field_simp
  nlinarith [mul_pos hx hy, sq_nonneg (4*x-y)]
lemma S2 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : y < x) :
    1/(x+y) + 1/x ≤ 1/2 * (1/y) + 1/32 * (1/x) + 3/8 * (1/(x-y)) := by
  have h : 0 < x - y := by linarith
  field_simp
  nlinarith [mul_pos hx hy, mul_pos (mul_pos hx hy) hx, mul_pos (mul_pos hx hy) hy, mul_pos h hx, mul_pos h hy,
    mul_pos (mul_pos h hx) hy, mul_pos (mul_pos h hx) hx, mul_pos (mul_pos h hy) hy, sq_nonneg (x - 2*y),
    mul_nonneg h.le (sq_nonneg (x-2*y)), mul_nonneg hx.le (sq_nonneg (x-2*y)), mul_nonneg hy.le (sq_nonneg (x-2*y))]
lemma S3 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x < y) :
    1/(x+y) ≤ 1/2 * (1/y) + 1/32 * (1/x) + 3/8 * (1/(y-x)) := by
  have h : 0 < y - x := by linarith
  field_simp
  nlinarith [mul_pos hx hy, mul_pos (mul_pos hx hy) hx, mul_pos (mul_pos hx hy) hy, mul_pos h hx, mul_pos h hy,
    mul_pos (mul_pos h hx) hy, mul_pos (mul_pos h hx) hx, mul_pos (mul_pos h hy) hy]

lemma ite_nn (p : Prop) [Decidable p] (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (if p then x else 0) := by
  split_ifs <;> linarith
lemma ite_le1 (p : Prop) [Decidable p] (t : ℤ) : (if p then w t else 0) ≤ 1 := by
  split_ifs
  · exact w_le_one t
  · norm_num

lemma rbound (a b : ℤ) (hb : b ≠ 0) :
    (if (0<a∧0<b)∨(a<0∧b<0) then w (a+b) else 0) + (if (0<a∧b<0)∨(a<0∧0<b) then w (a-b) else 0)
    + (if (0<a ∧ -a<b ∧ b<0) ∨ (a<0 ∧ 0<b ∧ b ≤ -a) then w a else 0) + (if a = 0 ∧ 0 < b then w (-b) else 0)
    ≤ 1/2 * w b + 1/32 * w a + 3/8 * w (a+b) + 4 * (if a = 0 ∨ a + b = 0 then 1 else 0) := by
  by_cases hE : a = 0 ∨ a + b = 0
  · rw [if_pos hE]
    have := ite_le1 ((0<a∧0<b)∨(a<0∧b<0)) (a+b)
    have := ite_le1 ((0<a∧b<0)∨(a<0∧0<b)) (a-b)
    have := ite_le1 ((0<a ∧ -a<b ∧ b<0) ∨ (a<0 ∧ 0<b ∧ b ≤ -a)) a
    have := ite_le1 (a = 0 ∧ 0 < b) (-b)
    have := w_nonneg a; have := w_nonneg b; have := w_nonneg (a+b)
    linarith
  · rw [if_neg hE]
    rw [not_or] at hE
    obtain ⟨ha0, hab⟩ := hE
    have hx : 0 < |(a:ℝ)| := by positivity
    have hy : 0 < |(b:ℝ)| := by positivity
    have wa : w a = 1 / |(a:ℝ)| := rfl
    have wb : w b = 1 / |(b:ℝ)| := rfl
    rcases lt_or_gt_of_ne ha0 with ha | ha <;> rcases lt_or_gt_of_ne hb with hb' | hb'
    · have ha' : (a:ℝ) < 0 := by exact_mod_cast ha
      have hb'' : (b:ℝ) < 0 := by exact_mod_cast hb'
      rw [if_pos (Or.inr ⟨ha, hb'⟩), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have e : w (a+b) = 1 / (|(a:ℝ)| + |(b:ℝ)|) := by
        unfold w; push_cast; rw [abs_of_neg (show (a:ℝ) + b < 0 by linarith), abs_of_neg ha', abs_of_neg hb'']; ring_nf
      have := S1 _ _ hx hy
      rw [e, wa, wb]; linarith
    · have ha' : (a:ℝ) < 0 := by exact_mod_cast ha
      have hb'' : (0:ℝ) < b := by exact_mod_cast hb'
      have e : w (a-b) = 1 / (|(a:ℝ)| + |(b:ℝ)|) := by
        unfold w; push_cast; rw [abs_of_neg (show (a:ℝ) - b < 0 by linarith), abs_of_neg ha', abs_of_pos hb'']; ring_nf
      rcases lt_or_gt_of_ne hab with hs | hs
      · have hs' : (a:ℝ) + b < 0 := by exact_mod_cast hs
        rw [if_neg (by omega), if_pos (Or.inr ⟨ha, hb'⟩), if_pos (Or.inr ⟨ha, hb', by omega⟩), if_neg (by omega)]
        have e2 : w (a+b) = 1 / (|(a:ℝ)| - |(b:ℝ)|) := by
          unfold w; push_cast; rw [abs_of_neg hs', abs_of_neg ha', abs_of_pos hb'']; ring_nf
        have := S2 _ _ hx hy (by rw [abs_of_neg ha', abs_of_pos hb'']; linarith)
        rw [e, e2, wa, wb]; linarith
      · have hs' : (0:ℝ) < (a:ℝ) + b := by exact_mod_cast hs
        rw [if_neg (by omega), if_pos (Or.inr ⟨ha, hb'⟩), if_neg (by omega), if_neg (by omega)]
        have e2 : w (a+b) = 1 / (|(b:ℝ)| - |(a:ℝ)|) := by
          unfold w; push_cast; rw [abs_of_pos hs', abs_of_neg ha', abs_of_pos hb'']; ring_nf
        have := S3 _ _ hx hy (by rw [abs_of_neg ha', abs_of_pos hb'']; linarith)
        rw [e, e2, wa, wb]; linarith
    · have ha' : (0:ℝ) < a := by exact_mod_cast ha
      have hb'' : (b:ℝ) < 0 := by exact_mod_cast hb'
      have e : w (a-b) = 1 / (|(a:ℝ)| + |(b:ℝ)|) := by
        unfold w; push_cast; rw [abs_of_pos (show (0:ℝ) < a - b by linarith), abs_of_pos ha', abs_of_neg hb'']; ring_nf
      rcases lt_or_gt_of_ne hab with hs | hs
      · have hs' : (a:ℝ) + b < 0 := by exact_mod_cast hs
        rw [if_neg (by omega), if_pos (Or.inl ⟨ha, hb'⟩), if_neg (by omega), if_neg (by omega)]
        have e2 : w (a+b) = 1 / (|(b:ℝ)| - |(a:ℝ)|) := by
          unfold w; push_cast; rw [abs_of_neg hs', abs_of_pos ha', abs_of_neg hb'']; ring_nf
        have := S3 _ _ hx hy (by rw [abs_of_pos ha', abs_of_neg hb'']; linarith)
        rw [e, e2, wa, wb]; linarith
      · have hs' : (0:ℝ) < (a:ℝ) + b := by exact_mod_cast hs
        rw [if_neg (by omega), if_pos (Or.inl ⟨ha, hb'⟩), if_pos (Or.inl ⟨ha, by omega, hb'⟩), if_neg (by omega)]
        have e2 : w (a+b) = 1 / (|(a:ℝ)| - |(b:ℝ)|) := by
          unfold w; push_cast; rw [abs_of_pos hs', abs_of_pos ha', abs_of_neg hb'']; ring_nf
        have := S2 _ _ hx hy (by rw [abs_of_pos ha', abs_of_neg hb'']; linarith)
        rw [e, e2, wa, wb]; linarith
    · have ha' : (0:ℝ) < a := by exact_mod_cast ha
      have hb'' : (0:ℝ) < b := by exact_mod_cast hb'
      rw [if_pos (Or.inl ⟨ha, hb'⟩), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have e : w (a+b) = 1 / (|(a:ℝ)| + |(b:ℝ)|) := by
        unfold w; push_cast; rw [abs_of_pos (show (0:ℝ) < a + b by linarith), abs_of_pos ha', abs_of_pos hb'']
      have := S1 _ _ hx hy
      rw [e, wa, wb]; linarith

end OMA.Aux324480

namespace OMA.Aux324480
open OMA.S_oeis_a324480

noncomputable instance (a b t : ℤ) : Decidable (Cov a b t) := by unfold Cov; infer_instance

noncomputable def R1 (a b : ℤ) : ℝ := if (0<a∧0<b)∨(a<0∧b<0) then w (a+b) else 0
noncomputable def R2 (a b : ℤ) : ℝ := if (0<a∧b<0)∨(a<0∧0<b) then w (a-b) else 0
noncomputable def R3 (a b : ℤ) : ℝ := if (0<a ∧ -a<b ∧ b<0) ∨ (a<0 ∧ 0<b ∧ b ≤ -a) then w a else 0
noncomputable def R4 (a b : ℤ) : ℝ := if a = 0 ∧ 0 < b then w (-b) else 0

lemma qbound (a b : ℤ) (s : Finset ℤ) :
    ∑ t ∈ s, (if Cov a b t then w t else 0) ≤ R1 a b + R2 a b + R3 a b + R4 a b := by
  have n1 : 0 ≤ R1 a b := ite_nn _ _ (w_nonneg _)
  have n2 : 0 ≤ R2 a b := ite_nn _ _ (w_nonneg _)
  have n3 : 0 ≤ R3 a b := ite_nn _ _ (w_nonneg _)
  have n4 : 0 ≤ R4 a b := ite_nn _ _ (w_nonneg _)
  calc ∑ t ∈ s, (if Cov a b t then w t else 0)
      ≤ ∑ t ∈ s, ((if t = a+b then R1 a b else 0) + (if t = a-b then R2 a b else 0) +
          (if t = a then R3 a b else 0) + (if t = -b then R4 a b else 0)) := by
        apply Finset.sum_le_sum
        intro t _
        have m1 := ite_nn (t = a+b) _ n1
        have m2 := ite_nn (t = a-b) _ n2
        have m3 := ite_nn (t = a) _ n3
        have m4 := ite_nn (t = -b) _ n4
        by_cases hc : Cov a b t
        · rw [if_pos hc]
          rcases hc with ⟨h1, h2, ht⟩ | ⟨h1, h2, ht⟩ | ⟨h1, h2, ht⟩ | ⟨h1, h2, ht⟩ | ⟨h1, h2, h3, ht⟩ |
              ⟨h1, h2, h3, ht⟩ | ⟨h1, h2, ht⟩
          · have e : (if t = a+b then R1 a b else 0) = w t := by
              rw [if_pos ht, R1, if_pos (Or.inl ⟨h1, h2⟩), ht]
            linarith
          · have e : (if t = a+b then R1 a b else 0) = w t := by
              rw [if_pos ht, R1, if_pos (Or.inr ⟨h1, h2⟩), ht]
            linarith
          · have e : (if t = a-b then R2 a b else 0) = w t := by
              rw [if_pos ht, R2, if_pos (Or.inl ⟨h1, h2⟩), ht]
            linarith
          · have e : (if t = a-b then R2 a b else 0) = w t := by
              rw [if_pos ht, R2, if_pos (Or.inr ⟨h1, h2⟩), ht]
            linarith
          · have e : (if t = a then R3 a b else 0) = w t := by
              rw [if_pos ht, R3, if_pos (Or.inl ⟨h1, h2, h3⟩), ht]
            linarith
          · have e : (if t = a then R3 a b else 0) = w t := by
              rw [if_pos ht, R3, if_pos (Or.inr ⟨h1, h2, h3⟩), ht]
            linarith
          · have e : (if t = -b then R4 a b else 0) = w t := by
              rw [if_pos ht, R4, if_pos ⟨h1, h2⟩, ht]
            linarith
        · rw [if_neg hc]; linarith
    _ = (∑ t ∈ s, if t = a+b then R1 a b else 0) + (∑ t ∈ s, if t = a-b then R2 a b else 0) +
          (∑ t ∈ s, if t = a then R3 a b else 0) + (∑ t ∈ s, if t = -b then R4 a b else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ R1 a b + R2 a b + R3 a b + R4 a b := by
        simp only [Finset.sum_ite_eq']
        have k1 : (if a + b ∈ s then R1 a b else 0) ≤ R1 a b := by split_ifs <;> linarith
        have k2 : (if a - b ∈ s then R2 a b else 0) ≤ R2 a b := by split_ifs <;> linarith
        have k3 : (if a ∈ s then R3 a b else 0) ≤ R3 a b := by split_ifs <;> linarith
        have k4 : (if -b ∈ s then R4 a b else 0) ≤ R4 a b := by split_ifs <;> linarith
        linarith

lemma ite_or_le (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∨ Q then (1:ℝ) else 0) ≤ (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem key (m : ℕ) (hno : ∀ k x, pos k = (x,0) → val k ≠ m) (T : ℕ) :
    S T ≤ m + 17/32 * S T + 3/8 * S (2*T) + 8 := by
  classical
  set I := Finset.Icc (-(T:ℤ)) T with hI
  set QT := (I ×ˢ I).filter (fun p => ∃ j, pos j = p ∧ val j = m) with hQ
  have qinj : ∀ p ∈ QT, ∀ p' ∈ QT, p ≠ p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2 ∧ p.1 + p.2 ≠ p'.1 + p'.2 := by
    intro p hp p' hp' hne
    obtain ⟨j, hj, hjm⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨j', hj', hjm'⟩ := (Finset.mem_filter.1 hp').2
    have hjj : j ≠ j' := by rintro rfl; exact hne (hj.symm.trans hj')
    have hns : ¬ SameLine p p' := by
      intro hs
      rcases lt_or_gt_of_ne hjj with h | h
      · exact greedy j j' h (by rw [hj, hj']; exact hs) (hjm.trans hjm'.symm)
      · exact greedy j' j h (by rw [hj, hj']; exact sameLine_symm hs) (hjm'.trans hjm.symm)
    unfold SameLine at hns
    omega
  have hpt : ∀ t ∈ I, w t ≤ (if val (kt t) < m then (1:ℝ) else 0) +
      ∑ q ∈ QT, (if Cov q.1 q.2 t then w t else 0) := by
    intro t ht
    have hsum : 0 ≤ ∑ q ∈ QT, (if Cov q.1 q.2 t then w t else 0) :=
      Finset.sum_nonneg (fun q _ => ite_nn _ _ (w_nonneg t))
    have hite : 0 ≤ (if val (kt t) < m then (1:ℝ) else 0) := ite_nn _ _ zero_le_one
    by_cases h0 : t = 0
    · subst h0
      have hw0 : w 0 = 0 := by simp [w]
      linarith
    by_cases hb : val (kt t) < m
    · rw [if_pos hb]; linarith [w_le_one t]
    have hgt : m < val (kt t) := lt_of_le_of_ne (not_lt.1 hb) (fun h => hno _ _ (hkt t) h.symm)
    obtain ⟨j, hj, hs, hjm⟩ := blocked _ _ hgt
    rw [hkt t] at hs
    rcases hpj : pos j with ⟨a, b⟩
    rw [hpj] at hs
    have hb0 : b ≠ 0 := by rintro rfl; exact hno j a hpj hjm
    have hl : a = t ∨ a - b = t ∨ a + b = t := by unfold SameLine at hs; simp only at hs; omega
    have hidx : idx (a,b) < idx (t,0) := by
      rw [← hpj, ← hkt t, idx_pos, idx_pos]; exact_mod_cast hj
    have hc := cover a b t hb0 h0 hl hidx
    have htI := Finset.mem_Icc.1 ht
    have hmem : (a,b) ∈ QT := by
      rw [hQ, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩, j, hpj, hjm⟩ <;> (unfold Cov at hc; omega)
    have h1 := Finset.single_le_sum (f := fun q : ℤ×ℤ => if Cov q.1 q.2 t then w t else 0)
      (fun q _ => ite_nn _ _ (w_nonneg t)) hmem
    have h2 : (fun q : ℤ×ℤ => if Cov q.1 q.2 t then w t else 0) (a,b) = w t := by
      simp only; rw [if_pos hc]
    rw [if_neg hb]; linarith
  have hbad : ∑ t ∈ I, (if val (kt t) < m then (1:ℝ) else 0) ≤ m := by
    rw [Finset.sum_boole]
    have : (I.filter (fun t => val (kt t) < m)).card ≤ (Finset.range m).card := by
      apply Finset.card_le_card_of_injOn (fun t => val (kt t))
      · intro t ht
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at ht
        simp [ht.2]
      · intro t _ t' _ he
        simp only at he
        by_contra hne
        have hkk : kt t ≠ kt t' := by
          intro h; apply hne; have := hkt t; rw [h, hkt t'] at this; exact (Prod.mk.inj this).1.symm
        have hs : SameLine (pos (kt t)) (pos (kt t')) := by
          rw [hkt, hkt]; unfold SameLine; simp
        rcases lt_or_gt_of_ne hkk with h | h
        · exact greedy _ _ h hs he
        · exact greedy _ _ h (sameLine_symm hs) he.symm
    simp only [Finset.card_range] at this
    exact_mod_cast this
  have hq : ∀ q ∈ QT, ∑ t ∈ I, (if Cov q.1 q.2 t then w t else 0) ≤
      1/2 * w q.2 + 1/32 * w q.1 + 3/8 * w (q.1+q.2) + 4 * (if q.1 = 0 ∨ q.1 + q.2 = 0 then 1 else 0) := by
    intro q hq'
    obtain ⟨j, hj, hjm⟩ := (Finset.mem_filter.1 hq').2
    have hb0 : q.2 ≠ 0 := by
      intro h; apply hno j q.1 _ hjm; rw [hj, ← h]
    exact (qbound q.1 q.2 I).trans (rbound q.1 q.2 hb0)
  have hmemI : ∀ q ∈ QT, q.1 ∈ I ∧ q.2 ∈ I := fun q hq =>
    Finset.mem_product.1 (Finset.mem_filter.1 hq).1
  have hrow : ∑ q ∈ QT, w q.2 ≤ S T := by
    rw [← Finset.sum_image (g := Prod.snd) (f := w)
      (fun p hp p' hp' he => by_contra (fun hne => (qinj p hp p' hp' hne).2.1 he))]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
      exact (hmemI q hq).2
    · intro _ _ _; exact w_nonneg _
  have hcol : ∑ q ∈ QT, w q.1 ≤ S T := by
    rw [← Finset.sum_image (g := Prod.fst) (f := w)
      (fun p hp p' hp' he => by_contra (fun hne => (qinj p hp p' hp' hne).1 he))]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
      exact (hmemI q hq).1
    · intro _ _ _; exact w_nonneg _
  have hdiag : ∑ q ∈ QT, w (q.1 + q.2) ≤ S (2*T) := by
    rw [← Finset.sum_image (g := fun q : ℤ×ℤ => q.1 + q.2) (f := w)
      (fun p hp p' hp' he => by_contra (fun hne => (qinj p hp p' hp' hne).2.2 he))]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
      have h1 := Finset.mem_Icc.1 (hmemI q hq).1
      have h2 := Finset.mem_Icc.1 (hmemI q hq).2
      rw [Finset.mem_Icc]; push_cast; omega
    · intro _ _ _; exact w_nonneg _
  have hE : ∑ q ∈ QT, (if q.1 = 0 ∨ q.1 + q.2 = 0 then (1:ℝ) else 0) ≤ 2 := by
    have hle : ∀ q ∈ QT, (if q.1 = 0 ∨ q.1 + q.2 = 0 then (1:ℝ) else 0) ≤
        (if q.1 = 0 then 1 else 0) + (if q.1 + q.2 = 0 then 1 else 0) := by
      intro q _; exact ite_or_le _ _
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    have c1 : (QT.filter (fun q : ℤ×ℤ => q.1 = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp p' hp'
      by_contra hne
      rw [Finset.mem_filter] at hp hp'
      exact (qinj p hp.1 p' hp'.1 hne).1 (hp.2.trans hp'.2.symm)
    have c2 : (QT.filter (fun q : ℤ×ℤ => q.1 + q.2 = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp p' hp'
      by_contra hne
      rw [Finset.mem_filter] at hp hp'
      exact (qinj p hp.1 p' hp'.1 hne).2.2 (hp.2.trans hp'.2.symm)
    have c1' : ((QT.filter (fun q : ℤ×ℤ => q.1 = 0)).card : ℝ) ≤ 1 := by exact_mod_cast c1
    have c2' : ((QT.filter (fun q : ℤ×ℤ => q.1 + q.2 = 0)).card : ℝ) ≤ 1 := by exact_mod_cast c2
    linarith
  have hST : S T = ∑ t ∈ I, w t := rfl
  have hS0 : 0 ≤ S T := Finset.sum_nonneg (fun t _ => w_nonneg t)
  have main_ineq : S T ≤ m + (1/2 * ∑ q ∈ QT, w q.2 + 1/32 * ∑ q ∈ QT, w q.1 +
      3/8 * ∑ q ∈ QT, w (q.1 + q.2) + 4 * ∑ q ∈ QT, (if q.1 = 0 ∨ q.1 + q.2 = 0 then (1:ℝ) else 0)) := by
    calc S T ≤ ∑ t ∈ I, ((if val (kt t) < m then (1:ℝ) else 0) +
          ∑ q ∈ QT, (if Cov q.1 q.2 t then w t else 0)) := by rw [hST]; exact Finset.sum_le_sum hpt
      _ = ∑ t ∈ I, (if val (kt t) < m then (1:ℝ) else 0) +
          ∑ q ∈ QT, ∑ t ∈ I, (if Cov q.1 q.2 t then w t else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ m + ∑ q ∈ QT, (1/2 * w q.2 + 1/32 * w q.1 + 3/8 * w (q.1+q.2) +
          4 * (if q.1 = 0 ∨ q.1 + q.2 = 0 then (1:ℝ) else 0)) := add_le_add hbad (Finset.sum_le_sum hq)
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

theorem no_block (m : ℕ) (hno : ∀ k x, pos k = (x,0) → val k ≠ m) : False := by
  set X : ℝ := 16 * ((m:ℝ) + 10) / 3 + 1 with hX
  set T : ℕ := ⌈Real.exp X⌉₊ with hTdef
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.2 (by
    rw [hTdef]; exact (Nat.ceil_pos.2 (Real.exp_pos X)).ne')
  have hlog : X ≤ Real.log ((T:ℝ)+1) := by
    rw [← Real.log_exp X]
    apply Real.log_le_log (Real.exp_pos _)
    have := Nat.le_ceil (Real.exp X); linarith
  have k := key m hno T
  have d := S_double T hT1
  have l := S_lower T
  linarith

theorem sol : ∀ m : ℕ, ∃! x : ℤ, ∃ k : ℕ, pos k = (x, 0) ∧ val k = m := by
  intro m
  have ex : ∃ x : ℤ, ∃ k, pos k = (x,0) ∧ val k = m := by
    by_contra hne
    exact no_block m (fun k x h hv => hne ⟨x, k, h, hv⟩)
  obtain ⟨x, k, hk, hv⟩ := ex
  refine ⟨x, ⟨k, hk, hv⟩, ?_⟩
  rintro y ⟨k', hk', hv'⟩
  by_contra hxy
  have hkk : k ≠ k' := by
    rintro rfl; rw [hk] at hk'; exact hxy (Prod.mk.inj hk').1.symm
  have hs : SameLine (pos k) (pos k') := by rw [hk, hk']; unfold SameLine; simp
  rcases lt_or_gt_of_ne hkk with h | h
  · exact greedy k k' h hs (hv.trans hv'.symm)
  · exact greedy k' k h (sameLine_symm hs) (hv'.trans hv.symm)

end OMA.Aux324480

theorem OMA.solution : type_of% @OMA.S_oeis_a324480.main := OMA.Aux324480.sol
