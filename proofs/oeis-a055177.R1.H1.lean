import OMAReductions.R_oeis_a055177_R1
import Mathlib

namespace R9A055177
open OMA.S_oeis_a055177

theorem nodup_ed : ∀ (l : List Nat), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_ed _⟩
    intro h
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
  termination_by l => l.length
  decreasing_by
    simp only [List.length_cons]
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem count_seg (E : List Nat) (g : Nat → Nat) (y : Nat) :
    (E.flatMap (fun x => [x, g x])).count y = E.count y + (E.filter (fun x => g x == y)).length := by
  induction E with
  | nil => simp
  | cons a E ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.count_cons, List.filter_cons]
    simp only [List.count_cons, List.count_nil]
    split <;> simp_all <;> omega

theorem count_next (l : List Nat) (y : Nat) :
    (nextSegment l).count y =
      (if y ∈ l then 1 else 0) + ((l.eraseDups).filter (fun x => l.count x == y)).length := by
  unfold nextSegment
  rw [count_seg, (nodup_ed l).count]
  simp only [List.mem_eraseDups]

theorem count_stage_succ (n y : Nat) :
    (stage (n + 1)).count y = (stage n).count y + (if y ∈ stage n then 1 else 0) +
      (((stage n).eraseDups).filter (fun x => (stage n).count x == y)).length := by
  show (stage n ++ nextSegment (stage n)).count y = _
  rw [List.count_append, count_next]
  omega

theorem bnd (l : List Nat) (B y : Nat) (hB : ∀ x ∈ l, x < B) :
    ((l.eraseDups).filter (fun x => l.count x == y)).length =
      ((List.range B).filter (fun x => 0 < l.count x && l.count x == y)).length := by
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup ((nodup_ed l).filter _) (List.nodup_range.filter _)]
  intro x
  simp only [List.mem_filter, List.mem_eraseDups, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨hB x hx, List.count_pos_iff.mpr hx, hc⟩
  · rintro ⟨_, hp, hc⟩
    exact ⟨List.count_pos_iff.mp hp, hc⟩

end R9A055177

namespace R9A055177
open OMA.S_oeis_a055177

def fld (a y : Nat) : Nat := a / 2 ^ (16 * y) % 65536

theorem pow16_split (y d : Nat) :
    2 ^ (16 * (y + 1 + d)) = 2 ^ (16 * y) * (65536 * 2 ^ (16 * d)) := by
  rw [show 16 * (y + 1 + d) = 16 * y + 16 + 16 * d by omega, Nat.pow_add, Nat.pow_add]
  rw [Nat.mul_assoc]

theorem fld_add_pow (a v y : Nat) (h : fld a v + 1 < 65536) :
    fld (a + 2 ^ (16 * v)) y = fld a y + (if y = v then 1 else 0) := by
  unfold fld at *
  have hP := Nat.two_pow_pos (16 * v)
  rcases Nat.lt_trichotomy y v with hyv | hyv | hyv
  · rw [if_neg (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, v = y + 1 + d := ⟨v - y - 1, by omega⟩
    rw [pow16_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (16 * y)),
      Nat.add_mul_mod_self_left]
    omega
  · subst hyv
    rw [if_pos rfl, Nat.add_div_right _ hP]
    omega
  · rw [if_neg (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, y = v + 1 + d := ⟨y - v - 1, by omega⟩
    rw [pow16_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ hP]
    have : (a / 2 ^ (16 * v) + 1) / 65536 = a / 2 ^ (16 * v) / 65536 := by omega
    rw [this, Nat.add_zero]

theorem fld_big (a y : Nat) (h : a < 2 ^ (16 * 300)) (hy : 300 ≤ y) : fld a y = 0 := by
  unfold fld
  have : a < 2 ^ (16 * y) :=
    Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.div_eq_of_lt this]

def accS (C : Nat) (k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) C
    (fun x a => a + (if 0 < fld C x then 2 ^ (16 * x) + 2 ^ (16 * fld C x) else 0)) k

def contrib (C k y : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun x s => s + (if 0 < fld C x then
      (if y = x then 1 else 0) + (if y = fld C x then 1 else 0) else 0)) k

theorem contrib_le (C y : Nat) : ∀ k, contrib C k y ≤ 2 * k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := contrib_le C y k
    show contrib C k y + _ ≤ _
    split
    · split <;> split <;> omega
    · omega

theorem accS_fld (C : Nat) (hb : ∀ y, fld C y < 30000) :
    ∀ k, k ≤ 300 → ∀ y, fld (accS C k) y = fld C y + contrib C k y
  | 0, _, y => by
    show fld C y = fld C y + 0
    omega
  | k + 1, hk, y => by
    have ih := accS_fld C hb k (by omega)
    show fld (accS C k + _) y = fld C y + (contrib C k y + _)
    by_cases hc : 0 < fld C k
    · rw [if_pos hc, if_pos hc, ← Nat.add_assoc]
      have h1 : fld (accS C k) k + 1 < 65536 := by
        rw [ih]; have := hb k; have := contrib_le C k k; omega
      have h2 : fld (accS C k + 2 ^ (16 * k)) (fld C k) + 1 < 65536 := by
        rw [fld_add_pow _ _ _ h1, ih]
        have := hb (fld C k); have := contrib_le C (fld C k) k
        split <;> omega
      rw [fld_add_pow _ _ _ h2, fld_add_pow _ _ _ h1, ih]
      omega
    · rw [if_neg hc, if_neg hc, Nat.add_zero, Nat.add_zero, ih]

def c1 (C k y : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun x s => s + (if 0 < fld C x then (if y = x then 1 else 0) else 0)) k

def c2 (C k y : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun x s => s + (if 0 < fld C x then (if y = fld C x then 1 else 0) else 0)) k

theorem contrib_split (C y : Nat) : ∀ k, contrib C k y = c1 C k y + c2 C k y
  | 0 => rfl
  | k + 1 => by
    have ih := contrib_split C y k
    show contrib C k y + _ = (c1 C k y + _) + (c2 C k y + _)
    rw [ih]
    split <;> omega

theorem c1_eq (C y : Nat) : ∀ k, c1 C k y = if y < k ∧ 0 < fld C y then 1 else 0
  | 0 => by
    show 0 = _
    rw [if_neg (by omega)]
  | k + 1 => by
    have ih := c1_eq C y k
    show c1 C k y + _ = _
    rw [ih]
    by_cases hyk : y = k
    · subst hyk
      by_cases hc : 0 < fld C y
      · rw [if_pos hc, if_pos rfl, if_neg (by omega), if_pos ⟨by omega, hc⟩]
      · rw [if_neg hc, if_neg (by omega), if_neg (by omega)]
    · by_cases hc : 0 < fld C k
      · rw [if_pos hc, if_neg hyk]
        by_cases h2 : y < k ∧ 0 < fld C y
        · rw [if_pos h2, if_pos ⟨by omega, h2.2⟩]
        · rw [if_neg h2, if_neg (by omega)]
      · rw [if_neg hc]
        by_cases h2 : y < k ∧ 0 < fld C y
        · rw [if_pos h2, if_pos ⟨by omega, h2.2⟩]
        · rw [if_neg h2, if_neg (by omega)]

theorem c2_eq (C y : Nat) : ∀ k, c2 C k y =
    ((List.range k).filter (fun x => 0 < fld C x && fld C x == y)).length
  | 0 => rfl
  | k + 1 => by
    have ih := c2_eq C y k
    show c2 C k y + _ = _
    rw [ih, List.range_succ, List.filter_append, List.length_append]
    congr 1
    by_cases hc : 0 < fld C k
    · rw [if_pos hc]
      by_cases hy : y = fld C k
      · rw [if_pos hy]
        simp [hc, hy]
      · rw [if_neg hy]
        have : fld C k ≠ y := fun h => hy h.symm
        simp [hc, this]
    · rw [if_neg hc]
      simp [hc]

end R9A055177

namespace R9A055177
open OMA.S_oeis_a055177

def okFields (C : Nat) (k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun y b => b && decide (fld C y < 30000) && (fld C y == 0 || decide (fld C y < 300))) k

def okC (C : Nat) : Bool := decide (C < 2 ^ (16 * 300)) && okFields C 300

def hits (C : Nat) (k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun m b => b && decide (0 < fld C (m + 1))) k

def run (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun C => hits C 186)
    (fun _ r C => okC C && r (accS C 300)) n

theorem okFields_spec (C : Nat) : ∀ k, okFields C k = true →
    ∀ y < k, fld C y < 30000 ∧ (fld C y = 0 ∨ fld C y < 300)
  | 0, _, y, hy => absurd hy (Nat.not_lt_zero _)
  | k + 1, h, y, hy => by
    have h' : (okFields C k && decide (fld C k < 30000) &&
        (fld C k == 0 || decide (fld C k < 300))) = true := h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    by_cases hyk : y = k
    · subst hyk; exact ⟨h2, h3⟩
    · exact okFields_spec C k h1 y (by omega)

theorem hits_spec (C : Nat) : ∀ k, hits C k = true → ∀ m < k, 0 < fld C (m + 1)
  | 0, _, m, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, h, m, hm => by
    have h' : (hits C k && decide (0 < fld C (k + 1))) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    by_cases hmk : m = k
    · subst hmk; exact h'.2
    · exact hits_spec C k h'.1 m (by omega)

def Inv (n C : Nat) : Prop :=
  (∀ x ∈ stage n, x < 300) ∧ ∀ y < 300, fld C y = (stage n).count y

theorem inv_step (n C : Nat) (hI : Inv n C) (hok : okC C = true) : Inv (n + 1) (accS C 300) := by
  obtain ⟨hmem, hfld⟩ := hI
  have hok' := hok
  unfold okC at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨hlt, hfs⟩ := hok'
  have hF := okFields_spec C 300 hfs
  have hb : ∀ y, fld C y < 30000 := by
    intro y
    by_cases hy : y < 300
    · exact (hF y hy).1
    · rw [fld_big C y hlt (by omega)]; decide
  constructor
  · intro x hx
    have hx' : x ∈ stage n ++ nextSegment (stage n) := hx
    rcases List.mem_append.mp hx' with h | h
    · exact hmem x h
    · unfold nextSegment at h
      rw [List.mem_flatMap] at h
      obtain ⟨z, hz, hxz⟩ := h
      rw [List.mem_eraseDups] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxz
      rcases hxz with rfl | rfl
      · exact hmem _ hz
      · have hz3 := hmem z hz
        rw [← hfld z hz3]
        have hpos : 0 < fld C z := by
          rw [hfld z hz3]; exact List.count_pos_iff.mpr hz
        rcases (hF z hz3).2 with h0 | h0
        · omega
        · exact h0
  · intro y hy
    rw [accS_fld C hb 300 (Nat.le_refl _) y, contrib_split, c1_eq, c2_eq, count_stage_succ,
      bnd (stage n) 300 y hmem, hfld y hy]
    have hcongr : (List.range 300).filter (fun x => 0 < fld C x && fld C x == y) =
        (List.range 300).filter (fun x => 0 < (stage n).count x && (stage n).count x == y) := by
      apply List.filter_congr
      intro x hx
      rw [hfld x (List.mem_range.mp hx)]
    rw [hcongr]
    have hiff : (y ∈ stage n) ↔ 0 < (stage n).count y := List.count_pos_iff.symm
    by_cases hm : y ∈ stage n
    · rw [if_pos hm, if_pos ⟨hy, hiff.mp hm⟩]
      omega
    · rw [if_neg hm, if_neg (fun h => hm (hiff.mpr h.2))]
      omega

theorem run_zero (C : Nat) : run 0 C = hits C 186 := rfl

theorem run_succ (k C : Nat) : run (k + 1) C = (okC C && run k (accS C 300)) := rfl

theorem run_spec : ∀ (k n C : Nat), Inv n C → run k C = true →
    ∀ m, 0 < m → m ≤ 186 → m ∈ stage (n + k) := by
  intro k
  induction k with
  | zero =>
    intro n C hI hr m hm0 hm
    rw [run_zero] at hr
    have h1 := hits_spec C 186 hr (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega, hI.2 m (by omega)] at h1
    exact List.count_pos_iff.mp h1
  | succ k ih =>
    intro n C hI hr m hm0 hm
    rw [run_succ] at hr
    simp only [Bool.and_eq_true] at hr
    have h1 := ih (n + 1) (accS C 300) (inv_step n C hI hr.1) hr.2 m hm0 hm
    rwa [show n + 1 + k = n + (k + 1) by omega] at h1

theorem run_ok : run 63 (2 ^ (16 * 3)) = true := by decide +kernel

theorem inv0 : Inv 0 (2 ^ (16 * 3)) := by
  constructor
  · intro x hx
    have : x ∈ [3] := hx
    simp at this
    omega
  · intro y _
    have h := fld_add_pow 0 3 y (by decide)
    rw [Nat.zero_add] at h
    rw [h]
    show 0 / 2 ^ (16 * y) % 65536 + _ = [3].count y
    rw [Nat.zero_div, List.count_singleton]
    by_cases hy : y = 3
    · subst hy; simp
    · rw [if_neg hy]
      have : ¬ ((3 : Nat) == y) = true := by simp; omega
      simp [this]

end R9A055177

theorem OMA.solution : OMA.R_oeis_a055177_R1.H1 := by
  intro m hm0 hm
  exact ⟨63, by simpa using R9A055177.run_spec 63 0 _ R9A055177.inv0 R9A055177.run_ok m hm0 hm⟩
