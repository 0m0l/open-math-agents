import OMAReductions.R_oeis_a394083_R1
import Mathlib

/-!
Use cyclic offsets to describe each vertex rotation by its successive turns.
A pair of ladder columns contributes four ordered triples of currents.
The boundary tables complete the triples and connect the paths through the
ladder into one cyclic ordering at each vertex.
-/

open OMA.S_oeis_a394083

namespace OMA.R_oeis_a394083_R1

private def wrap (n a : ℤ) : ℤ :=
  if a < 0 then a + n else if n ≤ a then a - n else a

private theorem wrap_range {n a : ℤ} (ha : -n ≤ a) (hb : a < 2 * n) :
    0 ≤ wrap n a ∧ wrap n a < n := by
  unfold wrap
  split <;> (try split) <;> omega

private theorem wrap_eq_emod {n a : ℤ} (ha : -n ≤ a) (hb : a < 2 * n) :
    wrap n a = a % n := by
  obtain ⟨hl, hh⟩ := wrap_range ha hb
  calc
    wrap n a = wrap n a % n := (Int.emod_eq_of_lt hl hh).symm
    _ = a % n := by
      unfold wrap
      split
      · exact Int.add_emod_right a n
      · split
        · exact Int.sub_emod_right a n
        · rfl

private def legal (n a : ℤ) : Prop := 2 ≤ a ∧ a ≤ n - 2

private def offset {n : ℕ} (d : Dart n) : ℤ :=
  wrap n ((d.val.2.val : ℤ) - d.val.1.val)

private theorem nextVal {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have h : i + 1 = n := by omega
    rw [h, Nat.mod_self]

private theorem offset_legal {n : ℕ} (d : Dart n) : legal n (offset d) := by
  rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
  have hi := i.isLt
  have hj := j.isLt
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  change (i.val + 1) % n ≠ j.val at hij
  change (j.val + 1) % n ≠ i.val at hji
  rw [nextVal hi] at hij
  rw [nextVal hj] at hji
  simp only [offset, legal, wrap]
  split at hij <;> split at hji <;> split <;> (try split) <;> omega

private def dartFrom {n : ℕ} (i : Fin n) (a : ℤ) (ha : legal n a) : Dart n := by
  have hi := i.isLt
  have h := wrap_range (n := (n : ℤ)) (a := (i.val : ℤ) + a)
    (by unfold legal at ha; omega) (by unfold legal at ha; omega)
  let j : Fin n := ⟨(wrap n ((i.val : ℤ) + a)).toNat, by omega⟩
  have hj : (j.val : ℤ) = wrap n ((i.val : ℤ) + a) := Int.toNat_of_nonneg h.1
  refine ⟨(i, j), ?_, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun k : Fin n => (k.val : ℤ)) he
    change (i.val : ℤ) = j.val at hh
    rw [hj] at hh
    simp only [wrap, legal] at hh ha
    split at hh <;> (try split at hh) <;> omega
  · change (i.val + 1) % n ≠ j.val
    rw [nextVal hi]
    have hji := j.isLt
    simp only [wrap, legal] at hj ha
    split at hj <;> (try split at hj) <;> split <;> omega
  · change (j.val + 1) % n ≠ i.val
    rw [nextVal j.isLt]
    have hji := j.isLt
    simp only [wrap, legal] at hj ha
    split at hj <;> (try split at hj) <;> split <;> omega

private theorem dartFrom_head {n : ℕ} (i : Fin n) (a : ℤ) (ha : legal n a) :
    ((dartFrom i a ha).val.2.val : ℤ) = wrap n ((i.val : ℤ) + a) := by
  unfold dartFrom
  apply Int.toNat_of_nonneg
  exact (wrap_range (by have := i.isLt; unfold legal at ha; omega)
    (by have := i.isLt; unfold legal at ha; omega)).1

private theorem offset_rev {n : ℕ} (d : Dart n) :
    offset (reverseDart d) = (n : ℤ) - offset d := by
  have hi := d.val.1.isLt
  have hj := d.val.2.isLt
  have hh := offset_legal d
  simp only [offset, reverseDart, wrap, legal] at hh ⊢
  split at hh <;> (try split at hh) <;> split <;> omega

private theorem offset_dartFrom {n : ℕ} (i : Fin n) (a : ℤ) (ha : legal n a) :
    offset (dartFrom i a ha) = a := by
  have hi := i.isLt
  have hj := (dartFrom i a ha).val.2.isLt
  unfold offset
  have he : (dartFrom i a ha).val.1 = i := rfl
  rw [he, dartFrom_head]
  unfold legal at ha
  have h₀ : ¬ (i.val : ℤ) + a < 0 := by omega
  by_cases h₁ : (n : ℤ) ≤ (i.val : ℤ) + a
  · have h₂ : (i.val : ℤ) + a - n - i.val < 0 := by omega
    simp only [wrap, if_neg h₀, if_pos h₁, if_pos h₂]
    omega
  · have h₂ : ¬ (i.val : ℤ) + a - i.val < 0 := by omega
    have h₃ : ¬ (n : ℤ) ≤ (i.val : ℤ) + a - i.val := by omega
    simp only [wrap, if_neg h₀, if_neg h₁, if_neg h₂, if_neg h₃]
    omega

private theorem dartFrom_offset {n : ℕ} (d : Dart n) :
    dartFrom d.val.1 (offset d) (offset_legal d) = d := by
  apply Subtype.ext
  refine Prod.ext (show (dartFrom d.val.1 (offset d) (offset_legal d)).val.1 = d.val.1 from rfl) ?_
  apply Fin.ext
  have hi := d.val.1.isLt
  have hj := d.val.2.isLt
  have he := dartFrom_head d.val.1 (offset d) (offset_legal d)
  apply Int.ofNat_inj.mp
  rw [he]
  unfold offset
  have h₀ : ¬ (n : ℤ) ≤ (d.val.2.val : ℤ) - d.val.1.val := by omega
  by_cases h₁ : (d.val.2.val : ℤ) - d.val.1.val < 0
  · rw [show wrap n ((d.val.2.val : ℤ) - d.val.1.val) =
        (d.val.2.val : ℤ) - d.val.1.val + n by simp only [wrap, if_pos h₁]]
    unfold wrap
    split <;> (try split) <;> omega
  · rw [show wrap n ((d.val.2.val : ℤ) - d.val.1.val) =
        (d.val.2.val : ℤ) - d.val.1.val by simp only [wrap, if_neg h₁, if_neg h₀]]
    unfold wrap
    split <;> (try split) <;> omega

private theorem dart_eq_of_offset {n : ℕ} (d e : Dart n)
    (ht : d.val.1 = e.val.1) (hd : offset d = offset e) : d = e := by
  rw [← dartFrom_offset d, ← dartFrom_offset e]
  congr 1

private theorem wrap_mod {n m x : ℤ} (hm : m ∣ n) :
    wrap n x % m = x % m := by
  rcases hm with ⟨k, hk⟩
  subst n
  unfold wrap
  split
  · rw [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
  · split
    · rw [Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]
    · rfl

private theorem wrap_triangle {n i a b : ℤ} (hi : 0 ≤ i) (hi' : i < n)
    (ha : legal n a) (hb : legal n b) :
    wrap n (wrap n (i + b) + wrap n (a - b)) = wrap n (i + a) := by
  unfold legal at ha hb
  have h₁ := wrap_range (n := n) (a := i + b) (by omega) (by omega)
  have h₂ := wrap_range (n := n) (a := a - b) (by omega) (by omega)
  rw [wrap_eq_emod (by omega) (by omega),
    wrap_eq_emod (by omega : -n ≤ i + a) (by omega),
    wrap_eq_emod (by omega : -n ≤ i + b) (by omega),
    wrap_eq_emod (by omega : -n ≤ a - b) (by omega), ← Int.add_emod]
  congr 1
  omega

/-- The arithmetic conditions on cyclic orders of offsets and on consecutive turns. -/
private structure RotationData (n m : ℤ) where
  next : ℤ → ℤ → ℤ
  closed : ∀ i a, 0 ≤ i → i < m → legal n a → legal n (next i a)
  triangle : ∀ i a, 0 ≤ i → i < m → legal n a →
    let b := next i a
    next ((i + b) % m) (n - b) = wrap n (a - b)
  orbit : ∀ i (P : ℤ → Prop), 0 ≤ i → i < m →
    (∀ a, legal n a → (P a ↔ P (next i a))) →
    ∀ a b, legal n a → legal n b → (P a ↔ P b)

private theorem rotation_of_data {n : ℕ} {m : ℤ}
    (hm : 0 < m) (hmn : m ∣ (n : ℤ)) (data : RotationData n m) :
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧
      ∀ d, ((r * reversal n) ^ (3 : ℕ)) d = d := by
  classical
  let color (i : Fin n) : ℤ := (i.val : ℤ) % m
  have cl (i : Fin n) : 0 ≤ color i := Int.emod_nonneg _ (ne_of_gt hm)
  have ch (i : Fin n) : color i < m := Int.emod_lt_of_pos _ hm
  let turn (d : Dart n) : Dart n :=
    dartFrom d.val.1 (data.next (color d.val.1) (offset d))
      (data.closed _ _ (cl _) (ch _) (offset_legal d))
  have turn_tail (d : Dart n) : (turn d).val.1 = d.val.1 := rfl
  have turn_offset (d : Dart n) :
      offset (turn d) = data.next (color d.val.1) (offset d) :=
    offset_dartFrom _ _ _
  let f (d : Dart n) : Dart n := turn (reverseDart d)
  have f_tail (d : Dart n) : (f d).val.1 = d.val.2 := rfl
  have f2_head (d : Dart n) : (f (f d)).val.2 = d.val.1 := by
    let e := reverseDart d
    let i := e.val.1
    let a := offset e
    let b := offset (turn e)
    have hcolor : color (turn e).val.2 = (color i + b) % m := by
      change ((turn e).val.2.val : ℤ) % m = ((i.val : ℤ) % m + b) % m
      have hB := dartFrom_head i b (offset_legal (turn e))
      have hte : dartFrom i b (offset_legal (turn e)) = turn e := dartFrom_offset (turn e)
      rw [hte] at hB
      rw [hB, wrap_mod hmn, Int.add_emod ((i.val : ℤ) % m), Int.emod_emod,
        ← Int.add_emod]
    have he : offset (f (f d)) = wrap n (a - b) := by
      change offset (turn (reverseDart (turn e))) = _
      rw [turn_offset, offset_rev]
      change data.next (color (turn e).val.2) ((n : ℤ) - b) = _
      rw [hcolor]
      simpa only [a, b, turn_offset] using data.triangle (color i) (offset e)
        (cl i) (ch i) (offset_legal e)
    have hrev : (f (f d)).val.1 = (turn e).val.2 := rfl
    have hA := dartFrom_head i a (offset_legal e)
    have hB := dartFrom_head i b (offset_legal (turn e))
    rw [show dartFrom i a (offset_legal e) = e from dartFrom_offset e] at hA
    rw [show dartFrom i b (offset_legal (turn e)) = turn e from dartFrom_offset (turn e)] at hB
    have hC := dartFrom_head (f (f d)).val.1 (offset (f (f d))) (offset_legal (f (f d)))
    rw [dartFrom_offset, hrev, hB, he,
      wrap_triangle (by omega) (by have := i.isLt; omega) (offset_legal e)
        (offset_legal (turn e)), ← hA] at hC
    apply Fin.ext
    change (f (f d)).val.2.val = e.val.2.val
    exact Int.ofNat_inj.mp hC
  have f3 (d : Dart n) : f (f (f d)) = d := by
    apply Subtype.ext
    apply Prod.ext
    · exact f2_head d
    · exact f2_head (f d)
  let face : Equiv.Perm (Dart n) :=
    ⟨f, fun d => f (f d), f3, f3⟩
  let r := face * reversal n
  have hr (d : Dart n) : r d = turn d := rfl
  refine ⟨r, ⟨fun d => turn_tail d, ?_⟩, ?_⟩
  · intro d e hde
    let i := d.val.1
    let P (a : ℤ) : Prop := ∃ ha : legal n a, r.SameCycle d (dartFrom i a ha)
    have hP (a : ℤ) (ha : legal n a) : P a ↔ r.SameCycle d (dartFrom i a ha) :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨ha, h⟩⟩
    have hstep (a : ℤ) (ha : legal n a) : P a ↔ P (data.next (color i) a) := by
      rw [hP a ha, hP _ (data.closed _ _ (cl i) (ch i) ha)]
      have ht : r (dartFrom i a ha) =
          dartFrom i (data.next (color i) a) (data.closed _ _ (cl i) (ch i) ha) := by
        rw [hr]
        apply dart_eq_of_offset
        · rfl
        · rw [turn_offset, offset_dartFrom, offset_dartFrom]
          rfl
      rw [← ht, Equiv.Perm.sameCycle_apply_right]
    have hd : P (offset d) :=
      (hP _ (offset_legal d)).2 (by rw [dartFrom_offset])
    have he := (data.orbit (color i) P (cl i) (ch i) hstep _ _
      (offset_legal d) (offset_legal e)).mp hd
    have hs := (hP _ (offset_legal e)).mp he
    have he' : dartFrom i (offset e) (offset_legal e) = e := by
      change dartFrom d.val.1 _ _ = e
      rw [hde, dartFrom_offset]
    rwa [he'] at hs
  · intro d
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hr]
    exact f3 d

/-- The two rails and alternating rungs of a Jungerman ladder, as described
in Section 3 of Sun (arXiv:1911.05214). A current is represented by its
nonnegative residue in the cyclic group. -/
private structure Ladder where
  top : ℤ
  bottom : ℤ
  rung : ℤ
  length : ℕ

private def Ladder.topEnd (l : Ladder) : ℤ := l.top - 3 * l.length
private def Ladder.bottomEnd (l : Ladder) : ℤ := l.bottom + 3 * l.length

private def Ladder.current (l : Ladder) (n t : ℤ) (j : Fin 12) : ℤ :=
  ![n - (l.top - 3 * t), l.top + l.rung + 3 * t, n - (l.rung + 6 * t),
    n - (l.bottom + 3 * t), l.bottom - l.rung - 3 * t, l.rung + 6 * t,
    n - (l.top + l.rung + 3 * t), l.top - 3 * t - 3, l.rung + 6 * t + 3,
    n - (l.bottom - l.rung - 3 * t), l.bottom + 3 * t + 3, n - (l.rung + 6 * t + 3)] j

private def ladderCycle (j : Fin 12) : Fin 12 :=
  ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9] j

private theorem Ladder.sum (l : Ladder) (n t : ℤ) (j : Fin 12) :
    let a := l.current n t j
    let b := l.current n t (ladderCycle j)
    let c := l.current n t (ladderCycle (ladderCycle j))
    a + b + c = n ∨ a + b + c = 2 * n := by
  fin_cases j <;> simp [Ladder.current, ladderCycle] <;> omega

private theorem along_track {L : ℕ} (P : ℤ → Prop) (x : ℕ → ℤ)
    (h : ∀ t : ℕ, t < L → (P (x t) ↔ P (x (t + 1)))) :
    ∀ t : ℕ, t ≤ L → (P (x t) ↔ P (x 0)) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    exact (h t (by omega)).symm.trans (ih (by omega))

private def Ladder.bridges (l : Ladder) (n : ℤ) (P : ℤ → Prop) : Prop :=
  (P l.top ↔ P l.topEnd) ∧ (P l.bottom ↔ P l.bottomEnd) ∧
  (P (n - l.topEnd) ↔ P (n - l.top)) ∧ (P (n - l.bottomEnd) ↔ P (n - l.bottom))

private def Ladder.ends (l : Ladder) (n a : ℤ) : Prop :=
  a = l.topEnd ∨ a = l.bottomEnd ∨ a = n - l.top ∨ a = n - l.bottom

/-- Each paired column is traversed by two forward paths and two reverse paths. -/
private theorem Ladder.paths (l : Ladder) (n : ℤ) (P : ℤ → Prop)
    (h : ∀ (t : Fin l.length) (j : Fin 12),
      P (n - l.current n t.val j) ↔ P (l.current n t.val (ladderCycle j))) :
    l.bridges n P ∧ ∀ (t : Fin l.length) (j : Fin 12),
      ∃ e, l.ends n e ∧ (P (n - l.current n t.val j) ↔ P e) := by
  let A (t : ℕ) : ℤ := l.top - 3 * t
  let B (t : ℕ) : ℤ := l.bottom + 3 * t
  let U (t : ℕ) : ℤ := l.top + l.rung + 3 * t
  let V (t : ℕ) : ℤ := l.bottom - l.rung - 3 * t
  let p (t : ℕ) : ℤ := l.rung + 6 * t
  let q (t : ℕ) : ℤ := l.rung + 6 * t + 3
  have turns (t : ℕ) (ht : t < l.length) :
      (P (A t) ↔ P (U t)) ∧ (P (U t) ↔ P (A (t + 1))) ∧
      (P (B t) ↔ P (V t)) ∧ (P (V t) ↔ P (B (t + 1))) ∧
      (P (n - A (t + 1)) ↔ P (q t)) ∧ (P (q t) ↔ P (n - V t)) ∧
      (P (n - V t) ↔ P (p t)) ∧ (P (p t) ↔ P (n - A t)) ∧
      (P (n - B (t + 1)) ↔ P (n - q t)) ∧ (P (n - q t) ↔ P (n - U t)) ∧
      (P (n - U t) ↔ P (n - p t)) ∧ (P (n - p t) ↔ P (n - B t)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Ladder.current, ladderCycle, A, U] using h ⟨t, ht⟩ 0
    · have hA' : A (t + 1) = l.top - 3 * (t : ℤ) - 3 := by dsimp [A]; ring
      rw [hA']
      simpa [Ladder.current, ladderCycle, U] using h ⟨t, ht⟩ 6
    · simpa [Ladder.current, ladderCycle, B, V] using h ⟨t, ht⟩ 3
    · simpa [Ladder.current, ladderCycle, B, V, Int.mul_add, add_assoc] using h ⟨t, ht⟩ 9
    · simpa [Ladder.current, ladderCycle, A, q, Int.mul_add, sub_add_eq_sub_sub] using h ⟨t, ht⟩ 7
    · simpa [Ladder.current, ladderCycle, q, V] using h ⟨t, ht⟩ 11
    · simpa [Ladder.current, ladderCycle, V, p] using h ⟨t, ht⟩ 4
    · simpa [Ladder.current, ladderCycle, p, A] using h ⟨t, ht⟩ 2
    · simpa [Ladder.current, ladderCycle, B, q, Int.mul_add, add_assoc] using h ⟨t, ht⟩ 10
    · simpa [Ladder.current, ladderCycle, q, U] using h ⟨t, ht⟩ 8
    · simpa [Ladder.current, ladderCycle, U, p] using h ⟨t, ht⟩ 1
    · simpa [Ladder.current, ladderCycle, p, B] using h ⟨t, ht⟩ 5
  have four (t : ℕ) (ht : t < l.length) :
      (P (A t) ↔ P (A (t + 1))) ∧ (P (B t) ↔ P (B (t + 1))) ∧
      (P (n - A t) ↔ P (n - A (t + 1))) ∧ (P (n - B t) ↔ P (n - B (t + 1))) := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := turns t ht
    exact ⟨h0.trans h1, h2.trans h3, (h4.trans (h5.trans (h6.trans h7))).symm,
      (h8.trans (h9.trans (h10.trans h11))).symm⟩
  have tA := along_track P A (fun t ht => (four t ht).1)
  have tB := along_track P B (fun t ht => (four t ht).2.1)
  have tNA := along_track P (fun t => n - A t) (fun t ht => (four t ht).2.2.1)
  have tNB := along_track P (fun t => n - B t) (fun t ht => (four t ht).2.2.2)
  have hA (t : ℕ) (ht : t ≤ l.length) : P (A t) ↔ P l.topEnd :=
    (tA t ht).trans (tA l.length le_rfl).symm
  have hB (t : ℕ) (ht : t ≤ l.length) : P (B t) ↔ P l.bottomEnd :=
    (tB t ht).trans (tB l.length le_rfl).symm
  have hNA (t : ℕ) (ht : t ≤ l.length) : P (n - A t) ↔ P (n - l.top) := by
    simpa [A] using tNA t ht
  have hNB (t : ℕ) (ht : t ≤ l.length) : P (n - B t) ↔ P (n - l.bottom) := by
    simpa [B] using tNB t ht
  refine ⟨⟨?_, ?_, hNA l.length le_rfl, hNB l.length le_rfl⟩, ?_⟩
  · simpa [A] using hA 0 (Nat.zero_le _)
  · simpa [B] using hB 0 (Nat.zero_le _)
  intro t j
  have ht := t.isLt
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := turns t.val ht
  have ha := hA t.val ht.le
  have hb := hB t.val ht.le
  have hna := hNA t.val ht.le
  have hnb := hNB t.val ht.le
  clear h tA tB tNA tNB four turns
  fin_cases j
  · exact ⟨_, Or.inl rfl, by simpa [Ladder.current, A] using ha⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by
      simpa [Ladder.current, U] using h10.trans (h11.trans hnb)⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by
      simpa [Ladder.current, p] using h7.trans hna⟩
  · exact ⟨_, Or.inr (Or.inl rfl), by simpa [Ladder.current, B] using hb⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by
      simpa [Ladder.current, V] using h6.trans (h7.trans hna)⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by
      simpa [Ladder.current, p] using h11.trans hnb⟩
  · exact ⟨_, Or.inl rfl, by simpa [Ladder.current, U] using h0.symm.trans ha⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by
      simpa [Ladder.current, A, Int.mul_add, sub_add_eq_sub_sub] using
        h4.trans (h5.trans (h6.trans (h7.trans hna)))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by
      simpa [Ladder.current, q] using h9.trans (h10.trans (h11.trans hnb))⟩
  · exact ⟨_, Or.inr (Or.inl rfl), by simpa [Ladder.current, V] using h2.symm.trans hb⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by
      simpa [Ladder.current, B, Int.mul_add, add_assoc] using
        h8.trans (h9.trans (h10.trans (h11.trans hnb)))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by
      simpa [Ladder.current, q] using h5.trans (h6.trans (h7.trans hna))⟩

private theorem legal_reverse {n a : ℤ} (ha : legal n a) : legal n (n - a) := by
  unfold legal at *
  omega

private theorem triangle_of_sum {n a b c : ℤ} (ha : legal n a) (hb : legal n b)
    (hc : legal n c) (hs : a + b + c = n ∨ a + b + c = 2 * n) :
    c = wrap n (n - a - b) := by
  unfold legal at *
  unfold wrap
  split <;> (try split) <;> omega

private theorem covers_offsets {X : Type} [Fintype X] {n : ℤ} {val : X → ℤ}
    (hv : ∀ j, legal n (val j)) (hinj : Function.Injective val)
    (hsize : (Fintype.card X : ℤ) = n - 3) :
    ∀ a : ℤ, legal n a → ∃ j, val j = a := by
  let f (j : X) : Fin (Fintype.card X) :=
    ⟨(val j - 2).toNat, by have := hv j; unfold legal at this; omega⟩
  have hf : Function.Injective f := by
    intro i j h
    apply hinj
    have hh := congrArg Fin.val h
    have hi := hv i
    have hj := hv j
    change (val i - 2).toNat = (val j - 2).toNat at hh
    unfold legal at hi hj
    omega
  have hs := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2
  intro a ha
  have h := ha
  unfold legal at h
  obtain ⟨j, hj⟩ := hs ⟨(a - 2).toNat, by omega⟩
  have he := congrArg Fin.val hj
  change (val j - 2).toNat = (a - 2).toNat at he
  have hh := hv j
  unfold legal at hh
  exact ⟨j, by omega⟩

private def Ladder.fullCurrent (l : Ladder) (n : ℤ) {k : ℕ} (core : Fin k → ℤ) :
    (Fin l.length × Fin 12) ⊕ Fin k → ℤ
  | Sum.inl (t, j) => l.current n t.val j
  | Sum.inr j => core j

private def Ladder.fullStep (l : Ladder) {k : ℕ} (coreStep : ℤ → Fin k → Fin k)
    (i : ℤ) : (Fin l.length × Fin 12) ⊕ Fin k → (Fin l.length × Fin 12) ⊕ Fin k
  | Sum.inl (t, j) => Sum.inl (t, ladderCycle j)
  | Sum.inr j => Sum.inr (coreStep i j)

private def Ladder.bridgePair (l : Ladder) (n a b : ℤ) : Prop :=
  a = b ∨ (a = l.top ∧ b = l.topEnd) ∨ (a = l.bottom ∧ b = l.bottomEnd) ∨
    (a = n - l.topEnd ∧ b = n - l.top) ∨ (a = n - l.bottomEnd ∧ b = n - l.bottom)

private theorem Ladder.bridgePair_iff {l : Ladder} {n a b : ℤ} {P : ℤ → Prop}
    (h : l.bridges n P) (hh : l.bridgePair n a b) : P a ↔ P b := by
  rcases hh with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- Contract the four paths of the ladder to check cyclicity using just the
boundary table. The current sums yield the triangle condition before
contraction. -/
private theorem Ladder.toRotationData {n m : ℤ} {k : ℕ} {l : Ladder}
    (core : Fin k → ℤ) (step : ℤ → Fin k → Fin k) (bridge : Fin k → Fin k) (root : Fin k)
    (hsize : n = 12 * (l.length : ℤ) + (k : ℤ) + 3)
    (hvalid : ∀ j, legal n (l.fullCurrent n core j))
    (huniq : Function.Injective (l.fullCurrent n core))
    (htri : ∀ i j, 0 ≤ i → i < m →
      let b := step i j
      let c := step ((i + core b) % m) b
      core j + core b + core c = n ∨ core j + core b + core c = 2 * n)
    (hbridge : ∀ j, l.bridgePair n (core j) (n - core (bridge j)))
    (hends : ∀ e, l.ends n e → ∃ j, e = n - core j)
    (horbit : ∀ i j, 0 ≤ i → i < m →
      ∃ t : ℕ, ((bridge ∘ step i)^[t]) j = root) :
    Nonempty (RotationData n m) := by
  classical
  let v := l.fullCurrent n core
  let s := l.fullStep step
  have hcard : (Fintype.card ((Fin l.length × Fin 12) ⊕ Fin k) : ℤ) = n - 3 := by
    simp [Fintype.card_sum, Fintype.card_prod, hsize, mul_comm]
  choose idx hidx using covers_offsets hvalid huniq hcard
  let next (i a : ℤ) : ℤ :=
    if h : legal n (n - a) then v (s i (idx (n - a) h)) else 0
  have next_eq (i : ℤ) (j : (Fin l.length × Fin 12) ⊕ Fin k) :
      next i (n - v j) = v (s i j) := by
    have he : n - (n - v j) = v j := by omega
    have hh : legal n (n - (n - v j)) := by rw [he]; exact hvalid j
    rw [show next i (n - v j) = v (s i (idx (n - (n - v j)) hh)) from dif_pos hh]
    rw [show idx (n - (n - v j)) hh = j from huniq ((hidx _ hh).trans he)]
  have prep (a : ℤ) (ha : legal n a) : ∃ j, a = n - v j := by
    let j := idx (n - a) (legal_reverse ha)
    have hj : v j = n - a := hidx _ (legal_reverse ha)
    exact ⟨j, by omega⟩
  refine ⟨⟨next, ?_, ?_, ?_⟩⟩
  · intro i a _ _ ha
    obtain ⟨j, rfl⟩ := prep a ha
    rw [next_eq]
    exact hvalid _
  · intro i a hi hi' ha
    obtain ⟨j, rfl⟩ := prep a ha
    dsimp only
    rw [next_eq, next_eq]
    apply triangle_of_sum (hvalid j) (hvalid _) (hvalid _)
    rcases j with ⟨t, j⟩ | j
    · exact l.sum n t.val j
    · exact htri i j hi hi'
  · intro i P hi hi' h a b ha hb
    have hrow (j : (Fin l.length × Fin 12) ⊕ Fin k) :
        P (n - v j) ↔ P (v (s i j)) := by
      rw [← next_eq]
      exact h _ (legal_reverse (hvalid j))
    obtain ⟨hpaths, hl⟩ := l.paths n P (fun t j => hrow (Sum.inl (t, j)))
    have hc (j : Fin k) : P (n - core j) ↔ P (n - core ((bridge ∘ step i) j)) :=
      (hrow (Sum.inr j)).trans (Ladder.bridgePair_iff hpaths (hbridge (step i j)))
    have hcIter (j : Fin k) (t : ℕ) :
        P (n - core j) ↔ P (n - core (((bridge ∘ step i)^[t]) j)) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (hc _)
    have hcRoot (j : Fin k) : P (n - core j) ↔ P (n - core root) := by
      obtain ⟨t, ht⟩ := horbit i j hi hi'
      simpa only [ht] using hcIter j t
    have hall (j : (Fin l.length × Fin 12) ⊕ Fin k) :
        P (n - v j) ↔ P (n - core root) := by
      rcases j with ⟨t, j⟩ | j
      · obtain ⟨e, he, hh⟩ := hl t j
        obtain ⟨w, rfl⟩ := hends e he
        exact hh.trans (hcRoot w)
      · exact hcRoot j
    obtain ⟨j, rfl⟩ := prep a ha
    obtain ⟨j', rfl⟩ := prep b hb
    exact (hall j).trans (hall j').symm

private theorem Ladder.fullCurrent_injective {l : Ladder} {n : ℤ} {k : ℕ}
    {core : Fin k → ℤ}
    (hL : Function.Injective (fun p : Fin l.length × Fin 12 => l.current n p.1.val p.2))
    (hC : Function.Injective core)
    (hLC : ∀ (t : Fin l.length) j w, l.current n t.val j ≠ core w) :
    Function.Injective (l.fullCurrent n core) := by
  rintro (⟨t, j⟩ | w) (⟨t', j'⟩ | w') h
  · exact congrArg Sum.inl (hL h)
  · exact False.elim (hLC t j w' h)
  · exact False.elim (hLC t' j' w h.symm)
  · exact congrArg Sum.inr (hC h)

/-- The odd order ladder is closed at both ends by trivalent vertices. -/
private def oddLadder (l : ℕ) : Ladder := ⟨3 * (l : ℤ) + 4, 3 * (l : ℤ) + 2, 3, l⟩

private def oddCore (l : ℤ) (j : Fin 6) : ℤ :=
  ![3 * l + 4, 3 * l + 2, 6 * l + 3, 12 * l + 5, 6 * l + 7, 6 * l + 6] j

private def oddStep (j : Fin 6) : Fin 6 := ![1, 2, 0, 4, 5, 3] j
private def oddBridge (j : Fin 6) : Fin 6 := ![3, 4, 5, 0, 1, 2] j

private theorem odd_legal (l : ℕ) (j : (Fin l × Fin 12) ⊕ Fin 6) :
    legal (12 * (l : ℤ) + 9) ((oddLadder l).fullCurrent (12 * (l : ℤ) + 9) (oddCore l) j) := by
  rcases j with ⟨t, j⟩ | j
  · have ht := t.isLt
    fin_cases j <;> simp [Ladder.fullCurrent, Ladder.current, oddLadder, legal] <;> omega
  · fin_cases j <;> simp [Ladder.fullCurrent, oddCore, legal] <;> omega

set_option maxHeartbeats 0 in
private theorem odd_ladder_injective (l : ℕ) :
    Function.Injective (fun p : Fin l × Fin 12 =>
      (oddLadder l).current (12 * (l : ℤ) + 9) p.1.val p.2) := by
  rintro ⟨t, j⟩ ⟨t', j'⟩ h
  have ht := t.isLt
  have ht' := t'.isLt
  fin_cases j <;> fin_cases j' <;>
    simp [Ladder.current, oddLadder] at h <;>
    first
    | exact False.elim (by omega)
    | have hfin : t = t' := Fin.ext (by omega)
      subst t'
      rfl

set_option maxHeartbeats 0 in
private theorem odd_ladder_disjoint (l : ℕ) (t : Fin l) (j : Fin 12) (w : Fin 6) :
    (oddLadder l).current (12 * (l : ℤ) + 9) t.val j ≠ oddCore l w := by
  have ht := t.isLt
  fin_cases j <;> fin_cases w <;> simp [Ladder.current, oddLadder, oddCore] <;> omega

private theorem odd_core_injective (l : ℕ) : Function.Injective (oddCore l) := by
  intro j j' h
  fin_cases j <;> fin_cases j' <;> simp [oddCore] at h <;> first | rfl | omega

private theorem odd_triangles (l : ℕ) (j : Fin 6) :
    let a := oddCore l j
    let b := oddCore l (oddStep j)
    let c := oddCore l (oddStep (oddStep j))
    a + b + c = 12 * (l : ℤ) + 9 ∨ a + b + c = 2 * (12 * (l : ℤ) + 9) := by
  fin_cases j <;> simp [oddCore, oddStep] <;> omega

private theorem odd_bridges (l : ℕ) (j : Fin 6) :
    (oddLadder l).bridgePair (12 * (l : ℤ) + 9) (oddCore l j)
      (12 * (l : ℤ) + 9 - oddCore l (oddBridge j)) := by
  fin_cases j <;>
    simp [Ladder.bridgePair, Ladder.topEnd, Ladder.bottomEnd, oddLadder, oddCore, oddBridge] <;>
    omega

private theorem odd_ends (l : ℕ) (e : ℤ)
    (he : (oddLadder l).ends (12 * (l : ℤ) + 9) e) :
    ∃ j, e = 12 * (l : ℤ) + 9 - oddCore l j := by
  rcases he with rfl | rfl | rfl | rfl
  · use 3
    simp [Ladder.topEnd, oddLadder, oddCore]
  · use 4
    simp [Ladder.bottomEnd, oddLadder, oddCore]
    omega
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private theorem odd_orbit : ∀ j : Fin 6, ∃ t : Fin 6, ((oddBridge ∘ oddStep)^[t.val]) j = 0 := by
  decide

private theorem odd_rotation (l : ℕ) :
    ∃ r : Equiv.Perm (Dart (12 * l + 9)), IsRotation r ∧
      ∀ d, ((r * reversal (12 * l + 9)) ^ (3 : ℕ)) d = d := by
  have hc : Nonempty (RotationData (12 * (l : ℤ) + 9) 1) :=
    Ladder.toRotationData (l := oddLadder l) (oddCore l) (fun _ => oddStep) oddBridge 0
      rfl (odd_legal l)
      (Ladder.fullCurrent_injective (odd_ladder_injective l) (odd_core_injective l)
        (odd_ladder_disjoint l))
      (fun _ j _ _ => odd_triangles l j) (odd_bridges l) (odd_ends l)
      (fun _ j _ _ => let ⟨t, ht⟩ := odd_orbit j; ⟨t.val, ht⟩)
  obtain ⟨data⟩ : Nonempty (RotationData (↑(12 * l + 9 : ℕ)) 1) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc
  exact rotation_of_data (by decide) (one_dvd _) data

/-- For even order, the two rotation tables are selected by vertex parity.
Only the turns outside the ladder depend on that parity. -/
private def evenLadder (l : ℕ) : Ladder := ⟨3 * (l : ℤ) + 4, 3 * (l : ℤ) + 8, 6, l⟩

private def evenCoeffs (j : Fin 21) : ℤ × ℤ :=
  ![(0, 2), (0, 3), (3, 5), (3, 7), (6, 6), (6, 9), (6, 10), (6, 11),
    (12, 22), (12, 21), (9, 19), (9, 17), (6, 18), (6, 15), (6, 14), (6, 13),
    (6, 12), (3, 4), (3, 8), (12, 20), (6, 16)] j

private def evenCore (l : ℤ) (j : Fin 21) : ℤ :=
  (evenCoeffs j).1 * l + (evenCoeffs j).2

private def bit (v : ℤ) : Fin 2 :=
  ⟨(v % 2).toNat, by
    have := Int.emod_nonneg v (by decide : (2 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 2)
    omega⟩

private theorem bit_val (v : ℤ) : ((bit v).val : ℤ) = v % 2 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

/-- The index `p` is the parity of the number of paired columns, and `i` is
the parity of the vertex. The entry at `j` is the successor of the offset
`n - evenCore l j` in the rotation. -/
private def evenTable (p i : Fin 2) (j : Fin 21) : Fin 21 :=
  if p = 0 then
    if i = 0 then
      ![4, 6, 13, 8, 20, 16, 7, 2, 10, 12, 18, 14, 5, 19, 11, 17, 1, 3, 9, 15, 0] j
    else
      ![4, 5, 18, 15, 20, 9, 12, 1, 14, 10, 3, 11, 19, 17, 16, 13, 8, 2, 7, 6, 0] j
  else
    if i = 0 then
      ![4, 16, 17, 10, 20, 18, 12, 13, 3, 14, 8, 1, 19, 2, 15, 9, 5, 11, 7, 6, 0] j
    else
      ![4, 17, 18, 5, 20, 1, 12, 2, 7, 14, 11, 16, 19, 8, 15, 9, 10, 13, 3, 6, 0] j

private def evenStep (l i : ℤ) : Fin 21 → Fin 21 := evenTable (bit l) (bit i)

private def evenBridge (j : Fin 21) : Fin 21 :=
  ![8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 16, 19, 20, 17, 18] j

private theorem even_legal (l : ℕ) (j : (Fin l × Fin 12) ⊕ Fin 21) :
    legal (12 * (l : ℤ) + 24) ((evenLadder l).fullCurrent (12 * (l : ℤ) + 24) (evenCore l) j) := by
  rcases j with ⟨t, j⟩ | j
  · have ht := t.isLt
    fin_cases j <;> simp [Ladder.fullCurrent, Ladder.current, evenLadder, legal] <;> omega
  · fin_cases j <;> simp [Ladder.fullCurrent, evenCore, evenCoeffs, legal] <;> omega

set_option maxHeartbeats 0 in
private theorem even_ladder_injective (l : ℕ) :
    Function.Injective (fun p : Fin l × Fin 12 =>
      (evenLadder l).current (12 * (l : ℤ) + 24) p.1.val p.2) := by
  rintro ⟨t, j⟩ ⟨t', j'⟩ h
  have ht := t.isLt
  have ht' := t'.isLt
  fin_cases j <;> fin_cases j' <;>
    simp [Ladder.current, evenLadder] at h <;>
    first
    | exact False.elim (by omega)
    | have hfin : t = t' := Fin.ext (by omega)
      subst t'
      rfl

set_option maxHeartbeats 0 in
private theorem even_ladder_disjoint (l : ℕ) (t : Fin l) (j : Fin 12) (w : Fin 21) :
    (evenLadder l).current (12 * (l : ℤ) + 24) t.val j ≠ evenCore l w := by
  have ht := t.isLt
  fin_cases j <;> fin_cases w <;> simp [Ladder.current, evenLadder, evenCore, evenCoeffs] <;> omega

private theorem coreOrder_certificate :
    ∀ j k : Fin 21, j ≠ k →
      ((evenCoeffs j).1 ≤ (evenCoeffs k).1 ∧ evenCore 1 j < evenCore 1 k) ∨
      ((evenCoeffs k).1 ≤ (evenCoeffs j).1 ∧ evenCore 1 k < evenCore 1 j) := by
  decide

private theorem even_core_injective (l : ℕ) : Function.Injective (evenCore l) := by
  rcases l with _ | l
  · have hc : ∀ j k : Fin 21, evenCore 0 j = evenCore 0 k → j = k := by decide
    exact hc
  intro j k h
  by_contra hn
  have hl : (0 : ℤ) ≤ (l : ℤ) := by omega
  rcases coreOrder_certificate j k hn with ⟨hjk, hv⟩ | ⟨hkj, hv⟩
  · have hh := mul_nonneg (sub_nonneg.mpr hjk) hl
    simp only [evenCore, mul_one, Nat.cast_succ] at h hv
    nlinarith
  · have hh := mul_nonneg (sub_nonneg.mpr hkj) hl
    simp only [evenCore, mul_one, Nat.cast_succ] at h hv
    nlinarith

private theorem evenSum_certificate : ∀ (p i : Fin 2) (j : Fin 21),
    let b := evenTable p i j
    let cb := evenCoeffs b
    let c := evenTable p (bit ((i.val : ℤ) + (cb.1 * (p.val : ℤ) + cb.2))) b
    let x := evenCoeffs j
    let y := evenCoeffs c
    let aSum := x.1 + cb.1 + y.1
    let bSum := x.2 + cb.2 + y.2
    (aSum = 12 ∧ bSum = 24) ∨ (aSum = 24 ∧ bSum = 48) := by
  decide

private theorem even_color_shift (l : ℕ) (i : ℤ) (hi : 0 ≤ i) (hi' : i < 2)
    (j : Fin 21) :
    bit ((i + evenCore l j) % 2) =
      bit (((bit i).val : ℤ) +
        ((evenCoeffs j).1 *((bit (l : ℤ)).val : ℤ) + (evenCoeffs j).2)) := by
  have hiEq : ((bit i).val : ℤ) = i := (bit_val i).trans (Int.emod_eq_of_lt hi hi')
  apply Fin.ext
  change (((i + evenCore l j) % 2) % 2).toNat =
    ((↑(bit i).val + ((evenCoeffs j).1 * ↑(bit (l : ℤ)).val + (evenCoeffs j).2)) % 2).toNat
  rw [Int.emod_emod, hiEq, bit_val]
  congr 1
  change (i + ((evenCoeffs j).1 * (l : ℤ) + (evenCoeffs j).2)) ≡
    (i + ((evenCoeffs j).1 * ((l : ℤ) % 2) + (evenCoeffs j).2)) [ZMOD 2]
  exact ((((Int.mod_modEq (l : ℤ) 2).symm.mul_left (evenCoeffs j).1).add_right
    (evenCoeffs j).2).add_left i)

private theorem even_triangles (l : ℕ) (i : ℤ) (j : Fin 21) (hi : 0 ≤ i) (hi' : i < 2) :
    let b := evenStep l i j
    let c := evenStep l ((i + evenCore l b) % 2) b
    evenCore l j + evenCore l b + evenCore l c = 12 * (l : ℤ) + 24 ∨
      evenCore l j + evenCore l b + evenCore l c = 2 * (12 * (l : ℤ) + 24) := by
  let p := bit (l : ℤ)
  let d := bit i
  let b := evenTable p d j
  let c := evenTable p (bit ((d.val : ℤ) +
    ((evenCoeffs b).1 * (p.val : ℤ) + (evenCoeffs b).2))) b
  have hc : evenStep l ((i + evenCore l b) % 2) b = c := by
    unfold evenStep
    rw [even_color_shift l i hi hi']
  change evenCore l j + evenCore l b + evenCore l (evenStep l ((i + evenCore l b) % 2) b) = _ ∨
    evenCore l j + evenCore l b + evenCore l (evenStep l ((i + evenCore l b) % 2) b) = _
  rw [hc]
  have h := evenSum_certificate p d j
  change ((evenCoeffs j).1 + (evenCoeffs b).1 + (evenCoeffs c).1=12 ∧
    (evenCoeffs j).2 + (evenCoeffs b).2 + (evenCoeffs c).2=24) ∨
    ((evenCoeffs j).1 + (evenCoeffs b).1 + (evenCoeffs c).1=24 ∧
    (evenCoeffs j).2 + (evenCoeffs b).2 + (evenCoeffs c).2=48) at h
  have hsum : evenCore l j + evenCore l b + evenCore l c =
      ((evenCoeffs j).1 + (evenCoeffs b).1 + (evenCoeffs c).1) * (l : ℤ) +
      ((evenCoeffs j).2 + (evenCoeffs b).2 + (evenCoeffs c).2) := by
    simp only [evenCore, add_mul]
    ring
  rw [hsum]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (by rw [h₁, h₂])
  · exact Or.inr (by rw [h₁, h₂]; ring)

private theorem even_bridges (l : ℕ) (j : Fin 21) :
    (evenLadder l).bridgePair (12 * (l : ℤ) + 24) (evenCore l j)
      (12 * (l : ℤ) + 24 - evenCore l (evenBridge j)) := by
  fin_cases j <;>
    simp [Ladder.bridgePair, Ladder.topEnd, Ladder.bottomEnd,
      evenLadder, evenCore, evenCoeffs, evenBridge] <;> omega

private theorem even_ends (l : ℕ) (e : ℤ)
    (he : (evenLadder l).ends (12 * (l : ℤ) + 24) e) :
    ∃ j, e = 12 * (l : ℤ) + 24 - evenCore l j := by
  rcases he with rfl | rfl | rfl | rfl
  · use 19
    simp [Ladder.topEnd, evenLadder, evenCore, evenCoeffs]
  · use 20
    simp [Ladder.bottomEnd, evenLadder, evenCore, evenCoeffs]
    omega
  · use 17
    simp [evenLadder, evenCore, evenCoeffs]
  · use 18
    simp [evenLadder, evenCore, evenCoeffs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem even_orbit : ∀ (p i : Fin 2) (j : Fin 21),
    ∃ t : Fin 21, ((evenBridge ∘ evenTable p i)^[t.val]) j = 0 := by
  decide

private theorem even_rotation (l : ℕ) :
    ∃ r : Equiv.Perm (Dart (12 * l + 24)), IsRotation r ∧
      ∀ d, ((r * reversal (12 * l + 24)) ^ (3 : ℕ)) d = d := by
  have hc : Nonempty (RotationData (12 * (l : ℤ) + 24) 2) :=
    Ladder.toRotationData (l := evenLadder l) (evenCore l) (evenStep l) evenBridge 0
      (by simp [evenLadder]; omega) (even_legal l)
      (Ladder.fullCurrent_injective (even_ladder_injective l) (even_core_injective l)
        (even_ladder_disjoint l))
      (even_triangles l) (even_bridges l) (even_ends l)
      (fun i j _ _ => let ⟨t, ht⟩ := even_orbit (bit (l : ℤ)) (bit i) j; ⟨t.val, ht⟩)
  obtain ⟨data⟩ : Nonempty (RotationData (↑(12 * l + 24 : ℕ)) 2) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc
  exact rotation_of_data (by decide) ⟨6 * (l : ℤ) + 12, by push_cast; ring⟩ data

/-- The order-twelve rotations from Appendix A of Sun's
*Jungerman ladders and index 2 constructions for genus embeddings of dense
regular graphs* (arXiv:1911.05214), written in offset coordinates. -/
private def smallTable (i : Fin 4) (j : Fin 9) : Fin 9 :=
  ![![6, 2, 3, 8, 1, 7, 0, 5, 4],
    ![4, 3, 0, 1, 2, 8, 5, 6, 7],
    ![0, 4, 1, 2, 6, 5, 8, 3, 7],
    ![4, 1, 0, 8, 2, 6, 7, 3, 5]] i j

private def smallIndex (i : ℤ) : Fin 4 :=
  ⟨(i % 4).toNat, by
    have := Int.emod_nonneg i (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos i (by decide : (0 : ℤ) < 4)
    omega⟩

private def smallCore (j : Fin 9) : ℤ := (j.val : ℤ) + 2
private def smallStep (i : ℤ) : Fin 9 → Fin 9 := smallTable (smallIndex i)
private def smallBridge (j : Fin 9) : Fin 9 := ![8, 7, 6, 5, 4, 3, 2, 1, 0] j
private def smallLadder : Ladder := ⟨2, 3, 3, 0⟩

private theorem small_triangles : ∀ (i : Fin 4) (j : Fin 9),
    let b := smallStep i.val j
    let c := smallStep (((i.val : ℤ) + smallCore b) % 4) b
    smallCore j + smallCore b + smallCore c = 12 ∨
      smallCore j + smallCore b + smallCore c = 24 := by
  decide

private theorem small_orbits : ∀ (i : Fin 4) (j : Fin 9),
    ∃ t : Fin 9, ((smallBridge ∘ smallTable i)^[t.val]) j = 0 := by
  decide

private theorem small_rotation :
    ∃ r : Equiv.Perm (Dart 12), IsRotation r ∧
      ∀ d, ((r * reversal 12) ^ (3 : ℕ)) d = d := by
  obtain ⟨data⟩ : Nonempty (RotationData 12 4) :=
    Ladder.toRotationData (l := smallLadder) smallCore smallStep smallBridge 0 rfl
      (by
        rintro (⟨t, j⟩ | j)
        · exact Fin.elim0 t
        · change legal 12 (smallCore j)
          have := j.isLt
          unfold legal smallCore
          omega)
      (by
        rintro (⟨t, j⟩ | j) (⟨u, k⟩ | k) h
        · exact Fin.elim0 t
        · exact Fin.elim0 t
        · exact Fin.elim0 u
        · exact congrArg Sum.inr
            ((show ∀ j k : Fin 9, smallCore j = smallCore k → j = k by decide) j k h))
      (by
        intro i j hi hi'
        have hcolor : ((smallIndex i).val : ℤ) = i := by
          change (((i % 4).toNat : ℕ) : ℤ) = i
          rw [Int.emod_eq_of_lt hi hi', Int.toNat_of_nonneg hi]
        simpa only [hcolor, show (2 : ℤ) * 12 = 24 by decide] using
          small_triangles (smallIndex i) j)
      (fun j => Or.inl ((show ∀ j : Fin 9, smallCore j = 12 - smallCore (smallBridge j) by
        decide) j))
      (by
        intro e he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨8, by decide⟩
        · exact ⟨7, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩)
      (fun i j _ _ => let ⟨t, ht⟩ := small_orbits (smallIndex i) j; ⟨t.val, ht⟩)
  exact rotation_of_data (by decide) ⟨3, by decide⟩ data

end OMA.R_oeis_a394083_R1

open OMA.R_oeis_a394083_R1

theorem OMA.solution : OMA.R_oeis_a394083_R1.H2 := by
  intro n hn hmod
  rcases hmod with h0 | h9
  · by_cases h : n = 12
    · subst n
      exact small_rotation
    · have he : n = 12 * (n / 12 - 2) + 24 := by omega
      rw [he]
      exact even_rotation _
  · have he : n = 12 * (n / 12) + 9 := by omega
    rw [he]
    exact odd_rotation _
