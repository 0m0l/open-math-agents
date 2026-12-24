import OMAReductions.R_oeis_a394083_R1
import Mathlib

/-!
# Rotation systems on the complements of the eight- and ten-cycles

The explicit rotations give genera one and three. On ten vertices a
genus-two rotation would have one quadrilateral and twenty-two triangles.
The quadrilateral cases are excluded by completing their triangular faces.
-/

namespace OMA.OeisA394083SmallCases

open OMA.S_oeis_a394083 Function

private abbrev Adj {n : ℕ} (a b : Fin n) : Prop :=
  a ≠ b ∧ (a.val + 1) % n ≠ b.val ∧ (b.val + 1) % n ≠ a.val

private def tableMap {n : ℕ} (t : Fin n → Fin n → Fin n)
    (h : ∀ a b, Adj a b → Adj a (t a b)) (d : Dart n) : Dart n :=
  ⟨(d.val.1, t d.val.1 d.val.2), h _ _ d.property⟩

private noncomputable def tablePerm {n : ℕ} (f : Dart n → Dart n)
    (hi : Function.Injective f) : Equiv.Perm (Dart n) :=
  Equiv.ofBijective f ⟨hi, Finite.injective_iff_surjective.mp hi⟩

private theorem table_isRotation {n : ℕ} (f : Dart n → Dart n) (hi : Function.Injective f)
    (htail : ∀ d, (f d).val.1 = d.val.1)
    (hreach : ∀ d e : Dart n, d.val.1 = e.val.1 → ∃ k : Fin n, f^[k.val] d = e) :
    IsRotation (tablePerm f hi) := by
  refine ⟨htail, ?_⟩
  intro d e h
  obtain ⟨k, hk⟩ := hreach d e h
  have : ((tablePerm f hi) ^ k.val) d = e := by
    rw [Equiv.Perm.coe_pow]
    exact hk
  rw [← this]
  exact (Equiv.Perm.SameCycle.refl _ _).pow_right

/-- A list of orbit representatives can be checked using bounded walks. -/
private theorem faces_of_representatives {n m b : ℕ} (r : Equiv.Perm (Dart n))
    (rep : Fin m → Dart n)
    (hreturn : ∀ i, ∃ k : Fin (b + 1), 0 < k.val ∧
      ((r * reversal n : Equiv.Perm (Dart n)) : Dart n → Dart n)^[k.val] (rep i) = rep i)
    (hseparate : ∀ i j (k : Fin b),
      ((r * reversal n : Equiv.Perm (Dart n)) : Dart n → Dart n)^[k.val] (rep i) = rep j → i = j)
    (hcover : ∀ d, ∃ (i : Fin m) (k : Fin b),
      ((r * reversal n : Equiv.Perm (Dart n)) : Dart n → Dart n)^[k.val] (rep i) = d) :
    faces r = m := by
  let ψ := r * reversal n
  let cls : Dart n → Quotient (Equiv.Perm.SameCycle.setoid ψ) := Quotient.mk _
  let labels : Fin m → Quotient (Equiv.Perm.SameCycle.setoid ψ) := cls ∘ rep
  have hinj : Function.Injective labels := by
    intro i j h
    have hc : ψ.SameCycle (rep i) (rep j) := Quotient.exact h
    obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    obtain ⟨l, hlpos, hl⟩ := hreturn i
    have hper : IsPeriodicPt (ψ : Dart n → Dart n) l.val (rep i) := hl
    have hmod : k % l.val < b := (Nat.mod_lt _ hlpos).trans_le (Nat.le_of_lt_succ l.isLt)
    exact hseparate i j ⟨k % l.val, hmod⟩ ((hper.iterate_mod_apply k).trans hk)
  have hsurj : Function.Surjective labels := by
    intro q
    obtain ⟨i, k, hk⟩ := hcover q.out
    have heq : (ψ ^ k.val) (rep i) = q.out := by
      rw [Equiv.Perm.coe_pow]
      exact hk
    refine ⟨i, (Quotient.sound ?_).trans q.out_eq⟩
    change ψ.SameCycle (rep i) q.out
    rw [← heq]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right
  exact (Nat.card_congr (Equiv.ofBijective labels ⟨hinj, hsurj⟩)).symm.trans (Nat.card_fin m)

private def table8 : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 0, 6, 5, 3, 2, 4, 0],
    ![0, 0, 0, 6, 7, 3, 4, 5],
    ![5, 0, 0, 0, 6, 7, 0, 4],
    ![7, 5, 0, 0, 0, 0, 1, 6],
    ![1, 6, 7, 0, 0, 0, 2, 0],
    ![3, 7, 0, 1, 0, 0, 0, 2],
    ![2, 3, 4, 0, 1, 0, 0, 0],
    ![0, 3, 5, 4, 2, 1, 0, 0]]

private def table10 : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 0, 6, 8, 7, 2, 4, 3, 5, 0],
    ![0, 0, 0, 6, 8, 7, 9, 4, 3, 5],
    ![4, 0, 0, 0, 9, 8, 0, 5, 6, 7],
    ![7, 8, 0, 0, 0, 9, 1, 5, 0, 6],
    ![6, 7, 8, 0, 0, 0, 9, 0, 1, 2],
    ![8, 9, 7, 0, 0, 0, 0, 1, 2, 3],
    ![2, 3, 8, 9, 0, 0, 0, 0, 1, 4],
    ![4, 5, 9, 0, 1, 2, 0, 0, 0, 3],
    ![3, 4, 5, 1, 6, 0, 2, 0, 0, 0],
    ![0, 7, 4, 5, 6, 1, 3, 2, 0, 0]]

private def reps8 : Fin 12 → Fin 8 × Fin 8 :=
  ![(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3),
    (1, 4), (1, 5), (1, 6), (2, 4), (2, 6), (2, 7)]

private def reps10 : Fin 21 → Fin 10 × Fin 10 :=
  ![(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8),
    (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8),
    (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 9)]

private def rotation8 := tableMap table8 (by decide)
private def rotation10 := tableMap table10 (by decide)

private def representative8 (i : Fin 12) : Dart 8 :=
  ⟨reps8 i, (show ∀ j, Adj (reps8 j).1 (reps8 j).2 by decide) i⟩

private def representative10 (i : Fin 21) : Dart 10 :=
  ⟨reps10 i, (show ∀ j, Adj (reps10 j).1 (reps10 j).2 by decide) i⟩

set_option maxHeartbeats 0 in
private theorem embedding8 : HasEmbeddingGenus 8 1 := by
  have hi : Function.Injective rotation8 := by
    intro d e h
    exact (show ∀ d e, rotation8 d = rotation8 e → d = e by decide +kernel) d e h
  refine ⟨tablePerm rotation8 hi, table_isRotation rotation8 hi (fun _ => rfl) ?_, ?_⟩
  · decide +kernel
  · have hf := faces_of_representatives (tablePerm rotation8 hi) (b := 6) representative8
      (by change ∀ i, ∃ k : Fin 7, 0 < k.val ∧
            (rotation8 ∘ reverseDart)^[k.val] (representative8 i) = representative8 i
          decide +kernel)
      (by change ∀ i j (k : Fin 6),
            (rotation8 ∘ reverseDart)^[k.val] (representative8 i) = representative8 j → i = j
          decide +kernel)
      (by change ∀ d, ∃ (i : Fin 12) (k : Fin 6),
            (rotation8 ∘ reverseDart)^[k.val] (representative8 i) = d
          decide +kernel)
    rw [hf]
    decide

set_option maxHeartbeats 0 in
private theorem embedding10 : HasEmbeddingGenus 10 3 := by
  have hi : Function.Injective rotation10 := by
    intro d e h
    exact (show ∀ d e, rotation10 d = rotation10 e → d = e by decide +kernel) d e h
  refine ⟨tablePerm rotation10 hi, table_isRotation rotation10 hi (fun _ => rfl) ?_, ?_⟩
  · decide +kernel
  · have hf := faces_of_representatives (tablePerm rotation10 hi) (b := 10) representative10
      (by change ∀ i, ∃ k : Fin 11, 0 < k.val ∧
            (rotation10 ∘ reverseDart)^[k.val] (representative10 i) = representative10 i
          decide +kernel)
      (by change ∀ i j (k : Fin 10),
            (rotation10 ∘ reverseDart)^[k.val] (representative10 i) = representative10 j → i = j
          decide +kernel)
      (by change ∀ d, ∃ (i : Fin 21) (k : Fin 10),
            (rotation10 ∘ reverseDart)^[k.val] (representative10 i) = d
          decide +kernel)
    rw [hf]
    decide

section OrbitLengths

private abbrev Orbit {α : Type*} (p : Equiv.Perm α) :=
  Quotient (Equiv.Perm.SameCycle.setoid p)

private theorem period_eq_of_sameCycle {α : Type*} [Finite α] {p : Equiv.Perm α}
    {x y : α} (h : p.SameCycle x y) :
    minimalPeriod (p : α → α) x = minimalPeriod (p : α → α) y := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hk
  rw [← hk, minimalPeriod_apply_iterate (p.injective.mem_periodicPts x)]

private noncomputable def orbitIndex {α : Type*} [Finite α] (p : Equiv.Perm α) (x : α) :
    Fin (minimalPeriod (p : α → α) x) ≃ {y // p.SameCycle x y} := by
  let f : Fin (minimalPeriod (p : α → α) x) → {y // p.SameCycle x y} :=
    fun k => ⟨(p ^ k.val) x, (Equiv.Perm.SameCycle.refl p x).pow_right⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j k h
    have he := congrArg Subtype.val h
    change (p ^ j.val) x = (p ^ k.val) x at he
    simp only [Equiv.Perm.coe_pow] at he
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod j.isLt k.isLt).mp he)
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := hy.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    have hp := minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts x)
    refine ⟨⟨k % _, Nat.mod_lt _ hp⟩, Subtype.ext ?_⟩
    change (p ^ (k % minimalPeriod (p : α → α) x)) x = y
    rw [Equiv.Perm.coe_pow, iterate_mod_minimalPeriod_eq]
    exact hk

private theorem sum_orbit_lengths {α : Type*} [Fintype α] (p : Equiv.Perm α)
    [Fintype (Orbit p)] :
    ∑ q : Orbit p, minimalPeriod (p : α → α) q.out = Fintype.card α := by
  let cls : α → Orbit p := Quotient.mk _
  let fiberEquiv (q : Orbit p) :
      Fin (minimalPeriod (p : α → α) q.out) ≃ {x // cls x = q} :=
    (orbitIndex p q.out).trans <| Equiv.subtypeEquivRight fun x =>
      ⟨fun h => (Quotient.sound h).symm.trans q.out_eq,
        fun h => Quotient.exact (q.out_eq.trans h.symm)⟩
  let e := (Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv cls)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr e

private theorem rotation_period10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r) (d : Dart 10) :
    minimalPeriod (r : Dart 10 → Dart 10) d = 7 := by
  have htail (k : ℕ) : ((r : Dart 10 → Dart 10)^[k] d).val.1 = d.val.1 := by
    induction k with
    | zero => rfl
    | succ k hk => rw [iterate_succ_apply', hr.1, hk]
  let e : Fin (minimalPeriod (r : Dart 10 → Dart 10) d) ≃
      {x : Dart 10 // x.val.1 = d.val.1} :=
    (orbitIndex r d).trans <| Equiv.subtypeEquivRight fun x =>
      ⟨fun h => by
          obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
          rw [Equiv.Perm.coe_pow] at hk
          rw [← hk, htail],
        fun h => hr.2 d x h.symm⟩
  have hcard : ∀ v : Fin 10, Fintype.card {x : Dart 10 // x.val.1 = v} = 7 := by decide
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr e).trans (hcard d.val.1))

private theorem no_short_rotation10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    (d : Dart 10) {k : ℕ} (h₁ : 0 < k) (h₂ : k < 7) :
    (r : Dart 10 → Dart 10)^[k] d ≠ d := by
  intro h
  have hp := IsPeriodicPt.minimalPeriod_le h₁ (show IsPeriodicPt (↑r) k d from h)
  rw [rotation_period10 hr] at hp
  omega

private abbrev facePerm {n : ℕ} (r : Equiv.Perm (Dart n)) := r * reversal n

private theorem face_tail {n : ℕ} {r : Equiv.Perm (Dart n)} (hr : IsRotation r) (d : Dart n) :
    (facePerm r d).val.1 = d.val.2 :=
  hr.1 (reverseDart d)

private theorem no_backtrack10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r) (d : Dart 10) :
    (facePerm r d).val.2 ≠ d.val.1 := by
  intro h
  have he : facePerm r d = reverseDart d := Subtype.ext (Prod.ext (face_tail hr d) h)
  exact no_short_rotation10 hr (reverseDart d) (k := 1) (by decide) (by decide) he

private theorem face_period_lower10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r) (d : Dart 10) :
    3 ≤ minimalPeriod (facePerm r : Dart 10 → Dart 10) d := by
  let p := facePerm r
  have hp := minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts d)
  by_contra! h
  change minimalPeriod (p : Dart 10 → Dart 10) d < 3 at h
  have he := iterate_minimalPeriod (f := (p : Dart 10 → Dart 10)) (x := d)
  rcases (show minimalPeriod (p : Dart 10 → Dart 10) d = 1 ∨
      minimalPeriod (p : Dart 10 → Dart 10) d = 2 from by omega) with h₁ | h₂
  · rw [h₁] at he
    have ht : (p d).val.1 = d.val.1 := congrArg (fun x : Dart 10 => x.val.1) he
    exact d.property.1 (ht.symm.trans (face_tail hr d))
  · rw [h₂] at he
    have ht : (p (p d)).val.1 = d.val.1 := congrArg (fun x : Dart 10 => x.val.1) he
    exact no_backtrack10 hr d ((face_tail hr (p d)).symm.trans ht)

private theorem face_bound10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r) :
    3 * faces r ≤ 70 := by
  let p := facePerm r
  let : Fintype (Orbit p) := Fintype.ofFinite _
  have hc : Fintype.card (Orbit p) = faces r := Nat.card_eq_fintype_card.symm
  have hsum : (∑ q : Orbit p, minimalPeriod (p : Dart 10 → Dart 10) q.out) = 70 :=
    (sum_orbit_lengths p).trans (by decide)
  calc
    3 * faces r = ∑ _ : Orbit p, 3 := by simp [← hc, Nat.mul_comm]
    _ ≤ ∑ q : Orbit p, minimalPeriod (p : Dart 10 → Dart 10) q.out :=
      Finset.sum_le_sum fun q _ => face_period_lower10 hr q.out
    _ = 70 := hsum

private theorem unique_length_four10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    (hf : faces r = 23) :
    ∃ d : Dart 10, minimalPeriod (facePerm r : Dart 10 → Dart 10) d = 4 ∧
      ∀ e : Dart 10, ¬ (facePerm r).SameCycle d e →
        minimalPeriod (facePerm r : Dart 10 → Dart 10) e = 3 := by
  classical
  let p := facePerm r
  let : Fintype (Orbit p) := Fintype.ofFinite _
  let len (q : Orbit p) := minimalPeriod (p : Dart 10 → Dart 10) q.out
  have hlen (q : Orbit p) : 3 ≤ len q := face_period_lower10 hr q.out
  have hc : Fintype.card (Orbit p) = faces r := Nat.card_eq_fintype_card.symm
  have hsum : (∑ q : Orbit p, len q) = 70 := (sum_orbit_lengths p).trans (by decide)
  have hexcess : (∑ q : Orbit p, (len q - 3)) = 1 := by
    have hs : (∑ q : Orbit p, ((len q - 3) + 3)) = 70 := by
      simpa only [Nat.sub_add_cancel (hlen _)] using hsum
    simpa [Finset.sum_add_distrib, hc, hf] using hs
  obtain ⟨q, hq⟩ : ∃ q : Orbit p, 0 < len q - 3 := by
    by_contra! h
    have hz : (∑ q : Orbit p, (len q - 3)) = 0 :=
      Finset.sum_eq_zero fun q _ => Nat.eq_zero_of_le_zero (h q)
    omega
  have hqle : len q - 3 ≤ 1 := hexcess ▸ Finset.single_le_sum
    (f := fun q => len q - 3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have hq4 : len q = 4 := by omega
  have hrest : (∑ a ∈ Finset.univ.erase q, (len a - 3)) = 0 := by
    have hs := Finset.sum_erase_add (f := fun a => len a - 3) _ (Finset.mem_univ q)
    omega
  have hother (a : Orbit p) (ha : a ≠ q) : len a = 3 := by
    have hs : len a - 3 ≤ ∑ a ∈ Finset.univ.erase q, (len a - 3) :=
      Finset.single_le_sum (f := fun a => len a - 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
    have := hlen a
    omega
  refine ⟨q.out, hq4, fun e he => ?_⟩
  let a : Orbit p := Quotient.mk _ e
  have ha : a ≠ q := by
    intro h
    exact he (Quotient.exact (q.out_eq.trans h.symm))
  have he' : p.SameCycle a.out e := Quotient.exact a.out_eq
  exact (period_eq_of_sameCycle he').symm.trans (hother a ha)

end OrbitLengths

section TriangleSearch

private abbrev D := Dart 10
private abbrev Row := List (D × D)

private def mkDart (a b : Fin 10) : Option D :=
  if h : Adj a b then some ⟨(a, b), h⟩ else none

private theorem mkDart_eq (d : D) : mkDart d.val.1 d.val.2 = some d := by
  rcases d with ⟨⟨a, b⟩, h⟩
  change Adj a b at h
  exact dif_pos h

private def lookup : Row → D → Option D
  | [], _ => none
  | (d, e) :: rest, x => if x = d then some e else lookup rest x

private theorem lookup_none_iff (s : Row) (d : D) :
    lookup s d = none ↔ d ∉ s.map Prod.fst := by
  induction s with
  | nil => simp [lookup]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    by_cases h : d = a <;> simp [lookup, h, ih]

private theorem lookup_append_none (row s : Row) (d : D) :
    lookup (row ++ s) d = none ↔ d ∉ row.map Prod.fst ∧ lookup s d = none := by
  simp only [lookup_none_iff, List.map_append, List.mem_append, not_or]

private theorem eq_of_lookup {p : Equiv.Perm D} {s : Row}
    (hs : ∀ x ∈ s, p x.1 = x.2) {d e : D} (h : lookup s d = some e) : p d = e := by
  induction s with
  | nil => simp [lookup] at h
  | cons x rest ih =>
    rcases x with ⟨a, b⟩
    by_cases ha : d = a
    · subst a
      have he : b = e := by simpa [lookup] using h
      exact (hs _ (List.mem_cons_self ..)).trans he
    · exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (by simpa [lookup, ha] using h)

/-- The two vertex labels give a dart index. The partial successor table
stores one seven-bit digit per index, with zero denoting an empty entry. -/
private def dartIndex (d : D) : Fin 100 := finProdFinEquiv d.val

private theorem dartIndex_injective : Function.Injective dartIndex :=
  fun _ _ h => Subtype.ext (finProdFinEquiv.injective h)

private def digit (s : ℕ) (i : Fin 100) : ℕ := (s >>> (7 * i.val)) % (2 ^ 7)

private def setDigit (s : ℕ) (i : Fin 100) (v : ℕ) : ℕ :=
  let k := 7 * i.val
  (s % (2 ^ k)) ||| (v <<< k) ||| ((s >>> (k + 7)) <<< (k + 7))

private theorem digit_set (s v : ℕ) (i j : Fin 100) (hv : v < 2 ^ 7) :
    digit (setDigit s i v) j = if i = j then v else digit s j := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 7
  · simp only [digit, Nat.testBit_mod_two_pow, hb, Nat.testBit_shiftRight]
    by_cases hij : i = j
    · subst j
      simp [setDigit, Nat.testBit_or, Nat.testBit_mod_two_pow,
        show ¬ (7 * i.val + b < 7 * i.val) by omega,
        show 7 * i.val ≤ 7 * i.val + b by omega,
        show ¬ (7 * i.val + 7 ≤ 7 * i.val + b) by omega]
    · simp only [if_neg hij, Nat.testBit_mod_two_pow, hb, Nat.testBit_shiftRight]
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hzero : v.testBit (7 * j.val + b - 7 * i.val) = false :=
          Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [setDigit, Nat.testBit_or, Nat.testBit_mod_two_pow, hzero,
          show ¬ (7 * j.val + b < 7 * i.val) by omega,
          show 7 * i.val + 7 ≤ 7 * j.val + b by omega,
          show 7 * i.val + 7 + (7 * j.val + b - (7 * i.val + 7)) = 7 * j.val + b by omega]
      · simp [setDigit, Nat.testBit_or, Nat.testBit_mod_two_pow,
          show 7 * j.val + b < 7 * i.val by omega,
          show ¬ (7 * i.val ≤ 7 * j.val + b) by omega,
          show ¬ (7 * i.val + 7 ≤ 7 * j.val + b) by omega]
  · by_cases hij : i = j
    · have hzero : v.testBit b = false := Nat.testBit_lt_two_pow
        (hv.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb)))
      rw [if_pos hij, hzero]
      simp only [digit, Nat.testBit_mod_two_pow, hb, decide_false, Bool.false_and]
    · simp only [if_neg hij, digit, Nat.testBit_mod_two_pow, hb, decide_false, Bool.false_and]

private def decode (v : ℕ) : Option D :=
  if h : 0 < v ∧ v ≤ 100 then
    let i : Fin 100 := ⟨v - 1, by omega⟩
    let pair := (finProdFinEquiv (m := 10) (n := 10)).symm i
    mkDart pair.1 pair.2
  else none

private theorem decode_index (d : D) : decode ((dartIndex d).val + 1) = some d := by
  have h : 0 < (dartIndex d).val + 1 ∧ (dartIndex d).val + 1 ≤ 100 :=
    ⟨Nat.zero_lt_succ _, (dartIndex d).isLt⟩
  rw [decode, dif_pos h]
  have hi : (⟨(dartIndex d).val + 1 - 1, by omega⟩ : Fin 100) = dartIndex d := by
    apply Fin.ext
    change (dartIndex d).val + 1 - 1 = (dartIndex d).val
    simp
  change mkDart ((finProdFinEquiv (m := 10) (n := 10)).symm
    ⟨(dartIndex d).val + 1 - 1, _⟩).1 ((finProdFinEquiv (m := 10) (n := 10)).symm
    ⟨(dartIndex d).val + 1 - 1, _⟩).2 = some d
  rw [hi]
  simpa only [dartIndex, Equiv.symm_apply_apply] using mkDart_eq d

private def readPacked (s : ℕ) (d : D) : Option D := decode (digit s (dartIndex d))

private def putPacked (x : D × D) (s : ℕ) : ℕ :=
  setDigit s (dartIndex x.1) ((dartIndex x.2).val + 1)

private def packRow (row : Row) (s : ℕ) : ℕ := row.foldr putPacked s

private theorem readPacked_put (s : ℕ) (x : D × D) (d : D) :
    readPacked (putPacked x s) d = if d = x.1 then some x.2 else readPacked s d := by
  have hval := (dartIndex x.2).isLt
  rw [readPacked, putPacked, digit_set _ _ _ _ (by omega)]
  by_cases he : d = x.1
  · subst d
    rw [if_pos rfl, if_pos rfl]
    exact decode_index x.2
  · have hne : dartIndex x.1 ≠ dartIndex d := fun h => he (dartIndex_injective h.symm)
    rw [if_neg hne, if_neg he]
    rfl

private theorem readPacked_zero (d : D) : readPacked 0 d = lookup [] d := by
  simp [readPacked, digit, decode, lookup]

private theorem packRow_lookup {s : Row} {packed : ℕ}
    (h : ∀ d, readPacked packed d = lookup s d) (row : Row) :
    ∀ d, readPacked (packRow row packed) d = lookup (row ++ s) d := by
  induction row with
  | nil => exact h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro d
    change readPacked (putPacked (a, b) (packRow rest packed)) d =
      lookup ((a, b) :: (rest ++ s)) d
    rw [readPacked_put, lookup, ih]

private def noShortReturn (s : ℕ) (start : D) : ℕ → D → Bool
  | 0, _ => true
  | k + 1, d =>
    if d == start then false
    else match readPacked s (reverseDart d) with
      | none => true
      | some e => noShortReturn s start k e

private theorem noShortReturn_of_rotation {r : Equiv.Perm D} (hr : IsRotation r) {s : Row}
    {packed : ℕ} (hpack : ∀ d, readPacked packed d = lookup s d)
    (hs : ∀ x ∈ s, facePerm r x.1 = x.2) (d : D) (k j : ℕ)
    (hj : 0 < j) (hbound : j + k ≤ 7) :
    noShortReturn packed d k ((r : D → D)^[j] d) = true := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have hne := no_short_rotation10 hr d hj (by omega : j < 7)
    simp only [noShortReturn, beq_iff_eq, hne, if_false, hpack]
    cases h : lookup s (reverseDart ((r : D → D)^[j] d)) with
    | none => rfl
    | some e =>
      have he : r ((r : D → D)^[j] d) = e := eq_of_lookup hs h
      have hnext := iterate_succ_apply' (r : D → D) j d
      rw [← he, ← hnext]
      exact ih (j + 1) (by omega) (by omega)

/-- Reject a proposed face if a dart is already assigned or if a corner
would close a vertex rotation in fewer than seven steps. -/
private def viable (s : ℕ) (row : Row) : Bool :=
  row.all fun (d, e) => (readPacked s d).isNone && noShortReturn s (reverseDart d) 6 e

private theorem viable_of_agreement {r : Equiv.Perm D} (hr : IsRotation r) {s row : Row}
    {packed : ℕ} (hpack : ∀ d, readPacked packed d = lookup s d)
    (hs : ∀ x ∈ s, facePerm r x.1 = x.2)
    (hrow : ∀ x ∈ row, facePerm r x.1 = x.2)
    (hclear : ∀ x ∈ row, lookup s x.1 = none) : viable packed row = true := by
  apply List.all_eq_true.mpr
  intro x hx
  rcases x with ⟨d, e⟩
  have he : r (reverseDart d) = e := hrow _ hx
  simp only [hpack, hclear _ hx, Option.isNone_none, Bool.true_and]
  rw [← he]
  exact noShortReturn_of_rotation hr hpack hs (reverseDart d) 6 1 (by decide) (by decide)

private def triangle (d e f : D) : Row := [(d, e), (e, f), (f, d)]

private def trianglesAt (d : D) : List Row :=
  (List.finRange 10).filterMap fun c => do
    let e ← mkDart d.val.2 c
    let f ← mkDart c d.val.1
    pure (triangle d e f)

private theorem triangle_mem {r : Equiv.Perm D} (hr : IsRotation r) (d : D)
    (h : facePerm r (facePerm r (facePerm r d)) = d) :
    triangle d (facePerm r d) (facePerm r (facePerm r d)) ∈ trianglesAt d := by
  let e := facePerm r d
  let f := facePerm r e
  have he : mkDart d.val.2 e.val.2 = some e := by
    rw [← face_tail hr d]
    exact mkDart_eq e
  have hf : mkDart e.val.2 d.val.1 = some f := by
    rw [← face_tail hr e, ← h, face_tail hr f]
    exact mkDart_eq f
  change triangle d e f ∈ trianglesAt d
  apply List.mem_filterMap.mpr
  exact ⟨e.val.2, List.mem_finRange _, by simp [he, hf]⟩

/-- A completion agrees with every stored successor, and the unassigned
darts are a union of triangular faces. -/
private structure Completion (r : Equiv.Perm D) (s : Row) : Prop where
  agrees : ∀ x ∈ s, facePerm r x.1 = x.2
  triangular : ∀ d, lookup s d = none → facePerm r (facePerm r (facePerm r d)) = d
  closed : ∀ d, lookup s d = none → lookup s (facePerm r d) = none

private theorem actual_triangle {r : Equiv.Perm D} (hr : IsRotation r) {s : Row}
    {packed : ℕ} (hpack : ∀ d, readPacked packed d = lookup s d)
    (hs : Completion r s) (d : D) (hd : lookup s d = none) :
    ∃ row ∈ (trianglesAt d).filter (viable packed), Completion r (row ++ s) := by
  let p := facePerm r
  let row := triangle d (p d) (p (p d))
  have htri : p (p (p d)) = d := hs.triangular d hd
  have he := hs.closed d hd
  have hf := hs.closed _ he
  have hrow : ∀ x ∈ row, p x.1 = x.2 := by
    intro x hx
    simp only [row, triangle, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rfl
    · rfl
    · exact htri
  have hclear : ∀ x ∈ row, lookup s x.1 = none := by
    intro x hx
    simp only [row, triangle, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hd
    · exact he
    · exact hf
  refine ⟨row, List.mem_filter.mpr ⟨triangle_mem hr d htri,
    viable_of_agreement hr hpack hs.agrees hrow hclear⟩, ?_⟩
  refine ⟨?_, fun x hx => hs.triangular x ((lookup_append_none _ _ _).mp hx).2, ?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (hrow x) (hs.agrees x)
  · intro x hx
    obtain ⟨hnot, hold⟩ := (lookup_append_none _ _ _).mp hx
    refine (lookup_append_none _ _ _).mpr ⟨?_, hs.closed x hold⟩
    intro hy
    apply hnot
    simp only [row, triangle, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy ⊢
    rcases hy with hy | hy | hy
    · exact Or.inr (Or.inr (p.injective (hy.trans htri.symm)))
    · exact Or.inl (p.injective hy)
    · exact Or.inr (Or.inl (p.injective hy))

/-- Each search node names one unassigned dart. For every viable triangle
through that dart the certificate must provide a refutation of the child. -/
private def refute : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | k + 1, s, script => do
    let a := Fin.ofNat 10 (script % 100 / 10)
    let b := Fin.ofNat 10 (script % 10)
    let d ← mkDart a b
    if (readPacked s d).isSome then none
    else
      ((trianglesAt d).filter (viable s)).foldlM
        (fun rest row => refute k (packRow row s) rest) (script / 100)

private theorem foldlM_none_of_mem {α β : Type*} {f : α → β → Option α} {l : List β}
    {b : β} (hm : b ∈ l) (hn : ∀ a, f a b = none) (a : α) : l.foldlM f a = none := by
  induction l generalizing a with
  | nil => simp at hm
  | cons c rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [List.foldlM_cons, hn]
    · cases h : f a c <;> simp [List.foldlM_cons, h, ih hm]

private theorem refute_none_of_completion {r : Equiv.Perm D} (hr : IsRotation r)
    (k : ℕ) (s : Row) (packed script : ℕ)
    (hpack : ∀ d, readPacked packed d = lookup s d) (hs : Completion r s) :
    refute k packed script = none := by
  induction k generalizing s packed script with
  | zero => rfl
  | succ k ih =>
    simp only [refute]
    cases hd : mkDart (Fin.ofNat 10 (script % 100 / 10)) (Fin.ofNat 10 (script % 10)) with
    | none => simp
    | some d =>
      cases hlookup : lookup s d with
      | some e => simp [hpack, hlookup]
      | none =>
        obtain ⟨row, hrow, hcompletion⟩ := actual_triangle hr hpack hs d hlookup
        simpa [hpack, hlookup] using foldlM_none_of_mem hrow
          (fun rest => ih (row ++ s) (packRow row packed) rest
            (packRow_lookup hpack row) hcompletion) (script / 100)

private def quadrangle (d e f g : D) : Row := [(d, e), (e, f), (f, g), (g, d)]

private def quadAt (b c z : Fin 10) : Option Row := do
  let d ← mkDart 0 b
  let e ← mkDart b c
  let f ← mkDart c z
  let g ← mkDart z 0
  pure (quadrangle d e f g)

private def checkQuad (b c z : Fin 10) (script : ℕ) : Bool :=
  match quadAt b c z with
  | none => false
  | some row => refute 23 (packRow row 0) script == some 0

private theorem quad_keys {p : Equiv.Perm D} {d x : D} (h₄ : (p : D → D)^[4] d = d)
    (hx : p.SameCycle d x) :
    x ∈ (quadrangle d (p d) (p (p d)) (p (p (p d)))).map Prod.fst := by
  obtain ⟨k, hk⟩ := hx.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hk
  have hper : IsPeriodicPt (p : D → D) 4 d := h₄
  have he := (hper.iterate_mod_apply k).trans hk
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with
    h | h | h | h <;> rw [h] at he <;> rw [← he] <;> simp [quadrangle]

private theorem quad_completion {r : Equiv.Perm D} (d : D)
    (h₄ : (facePerm r : D → D)^[4] d = d)
    (htri : ∀ x, ¬ (facePerm r).SameCycle d x → (facePerm r : D → D)^[3] x = x) :
    Completion r (quadrangle d (facePerm r d) (facePerm r (facePerm r d))
      (facePerm r (facePerm r (facePerm r d)))) := by
  let p := facePerm r
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [quadrangle, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact h₄
  · intro x hx
    exact htri x (fun h => (lookup_none_iff _ _).mp hx (quad_keys h₄ h))
  · intro x hx
    rw [lookup_none_iff] at hx ⊢
    intro hy
    apply hx
    change p x ∈ (quadrangle d (p d) (p (p d)) (p (p (p d)))).map Prod.fst at hy
    simp only [quadrangle, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy ⊢
    rcases hy with hy | hy | hy | hy
    · exact Or.inr (Or.inr (Or.inr (p.injective (hy.trans h₄.symm))))
    · exact Or.inl (p.injective hy)
    · exact Or.inr (Or.inl (p.injective hy))
    · exact Or.inr (Or.inr (Or.inl (p.injective hy)))

private def gap (d : D) : ℕ := (d.val.2 - d.val.1).val

private abbrev NormalizedQuad (b c z : Fin 10) : Prop :=
  Adj 0 b ∧ Adj b c ∧ Adj c z ∧ Adj z 0 ∧ c ≠ 0 ∧ z ≠ b ∧
    b.val ≤ (c - b).val ∧ b.val ≤ (z - c).val ∧ b.val ≤ (0 - z).val

private structure QuadCertificate where
  b : Fin 10
  c : Fin 10
  z : Fin 10
  script : ℕ
  verified : checkQuad b c z script = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- A base-100 digit gives the two endpoints of a branching dart.
The digits are read from the least significant end in depth-first order.
Children are ordered by the third vertex of the proposed triangle. -/
private def quadCertificates : List QuadCertificate :=
  [
    ⟨2, 4, 6,
      19171514161838292826252708052625080503400618151714163629272526280705062827262507061815171416362928252726070605034004,
      by decide +kernel⟩,
    ⟨2, 4, 7,
      2725260807181713151618131517161429282625270807056040281813191716152526270705061615182625272806050703484004,
      by decide +kernel⟩,
    ⟨2, 4, 8,
      1715141638292725262808071816462927252628080705280807050340280805062726252806050803844004,
      by decide +kernel⟩,
    ⟨2, 5, 3,
      272426280806282426270806042724260804060350171413162636185828060407282624275207061814161715382924282726070604035005,
      by decide +kernel⟩,
    ⟨2, 5, 7,
      2624270807272426280807062824262708060704502806040350471737270705,
      by decide +kernel⟩,
    ⟨2, 5, 8,
      171515131816142624275228080717131627241916131715381848822808070628080607045028060408035005,
      by decide +kernel⟩,
    ⟨2, 6, 3,
      171516141838292824252708052724250805034060252427280705292428272507050328242527050307046006,
      by decide +kernel⟩,
    ⟨2, 6, 4,
      241917151307052419171513070503582818383616466260062725240807171615171516145818284838080705600503070604,
      by decide +kernel⟩,
    ⟨2, 6, 8,
      1817131516384828080725242728080705280705080460282508070516141715382825242707050803626006,
      by decide +kernel⟩,
    ⟨2, 7, 3,
      25241868482808060516151439292825242608061918141715163729262524280806050370282425260804262425080403171516482624255228080426242882080403067007,
      by decide +kernel⟩,
    ⟨2, 7, 4,
      1714163629252426280805030728262507050860240628262425720703082013161517472928262524050308070604,
      by decide +kernel⟩,
    ⟨2, 7, 5,
      19161814171535292426080626080604072408060770035225262524281868380806262425080604700705,
      by decide +kernel⟩,
    ⟨2, 8, 3,
      171416151836262408060427255250151316181747292624252708040607052724262508070527252426080705041714182615163805040708062426152508060770252419141617153806040807058503,
      by decide +kernel⟩,
    ⟨2, 8, 4,
      272624202726252408030629272526241915171614183808030605072725202464624804,
      by decide +kernel⟩,
    ⟨2, 8, 5,
      161417181535080306262029077252252726242535040306082418080603161417717052513525075805,
      by decide +kernel⟩,
    ⟨2, 8, 6,
      17161508051716150805034741492520290442622627252426050426242527050403402515131817070525171513180705036249414846042636680806,
      by decide +kernel⟩,
    ⟨2, 9, 3,
      272524260807242625080703262524270803070425282608070408040703062620252772282526240604035027072725080704262428250807040327242625040308070605,
      by decide +kernel⟩,
    ⟨2, 9, 4,
      2816272625070528251918131517162627070503476260171614181538272625280705086024061918161506030520241449173727181716141537282726240803061614183828242627080306050772080307202506162648846204,
      by decide +kernel⟩,
    ⟨2, 9, 5,
      17141615392604030608280772141304030806163907173559055226241918161308040639351517472707181438272624080607700324040306082707055225,
      by decide +kernel⟩,
    ⟨2, 9, 6,
      19181713151649272505030420083818163608062862271917131516142425080524141608050384400606030525202724046226,
      by decide +kernel⟩,
    ⟨2, 9, 7,
      2617080607375703042528060403500705721513140805075183618460401613151817472824260705061817161514372824260605070340047227,
      by decide +kernel⟩,
    ⟨3, 1, 4,
      28191517180848633615131707050818044626361619181613151704020883241918131516262517040208052719131716241525281808020528242619161318151727080205040708040537363529191316251517242628180805181317162615250805040224271913161715180802052619131817161525050208040706,
      by decide +kernel⟩,
    ⟨3, 1, 5,
      0208062825353019141718140604020818071713040206082838181683372717040224292535172775077353353717472572701614080206493727177271700705,
      by decide +kernel⟩,
    ⟨3, 1, 6,
      080207040646353039171513618107040206191417350528688381186305020428083861462617151413180705022808280702081715131426240802070504066336,
      by decide +kernel⟩,
    ⟨3, 1, 7,
      19141638513904020838292718161307261808020406131649270705715951157306020407141618383015350806040225270705937337,
      by decide +kernel⟩,
    ⟨3, 6, 2,
      2824262708072827252608070226242807020805602725242607051713151618482927262428070502046006,
      by decide +kernel⟩,
    ⟨3, 6, 4,
      1817131516384828080725242728080705280705080460171514163829282524070504272405040702266006,
      by decide +kernel⟩,
    ⟨3, 7, 2,
      181417153529282408060227252724252608062427252808060205701615141838292826242708020617141615382927262425080616151417382928262427080602047007,
      by decide +kernel⟩,
    ⟨3, 7, 4,
      191618141715352924260806260806045225262524281868380806262425080604057028080602042425277007,
      by decide +kernel⟩,
    ⟨3, 7, 5,
      1316151747292826252404020827250402080730180804061619351517472572700705,
      by decide +kernel⟩,
    ⟨3, 8, 2,
      16141815352928272425080207282426270802070608020706051517164829282724260702082826252708020706161315171848280806020705161315251807020558480805020848680604,
      by decide +kernel⟩,
    ⟨3, 8, 4,
      272426250805280805023028270802062808020605071817161415352928262425080728242625080705280705080226250502070806280502070828262425080205070604,
      by decide +kernel⟩,
    ⟨3, 8, 5,
      282627190802041416071735251583301713141626180402080706835805,
      by decide +kernel⟩,
    ⟨3, 8, 6,
      2615250705044884171513141618282426250504070225180705022848461636260826252418070502280828070208272624080207050406,
      by decide +kernel⟩,
    ⟨3, 9, 2,
      27252408020727080207060802070605272524080724260807022725080207062808020624252707052724070205082826250702082508020705690604,
      by decide +kernel⟩,
    ⟨3, 9, 4,
      08070528480446260502040818151438173718141715252418141708040207053515131996160705020416261828088363362824262508042725242808040227242625040208052827252419141715161836380802052624282708020504070804052624191716141525183538080529282426250805040217161415182838370802052625050208040706,
      by decide +kernel⟩,
    ⟨3, 9, 5,
      18151716143629242808060272705218141617303815352506040836373515255227152508062713182415252808060402241608060402271525520773282624180804061613191517574772257024272625080628080602700705,
      by decide +kernel⟩,
    ⟨3, 9, 6,
      1407040205151906081813386319151817140705020804424946260502040818462606050208282608070502282606171507050224260806048118166336,
      by decide +kernel⟩,
    ⟨3, 9, 7,
      35150602041816131519294927070571732824272507020604053019141638511717141617072705935951157337,
      by decide +kernel⟩,
    ⟨4, 1, 5,
      271918131614241708072824270807061914131618170806070225161314171808060770052807060205084885582926241614131817252708060516131418172725246228080624141318171629282708060502711914171316362927282418080628261914131617271808060225262518130802061619174757050716143827242625520807292427263938253519181614371708070628272625191413181617080607021613172824141808065859724717142824252608062914242808060574077003,
      by decide +kernel⟩,
    ⟨4, 1, 6,
      2826251407050208486136361714192924261815352528080705131714242646280705080263062527191718131458080706151317193629262427250807060524264628080738361826462808070638362924272628080607051808070538362646171514131836292725262808050706021715142725242648080727242619131727242619131715483858856808070629191413282625151727180806070236292819181715252624143808072514242946280807061715143818080607057003,
      by decide +kernel⟩,
    ⟨4, 2, 6,
      02204028272407030580822824250805272408050237191715181416363829282524050208034006,
      by decide +kernel⟩,
    ⟨4, 8, 2,
      0502086884604029242625272507030506080228,
      by decide +kernel⟩,
    ⟨4, 8, 3,
      2524272808072726241828080702282725260802070626250602080705282426270807282625270807022624250702080527262425070205080629141828262524080605701715141816362927252426050206080703,
      by decide +kernel⟩,
    ⟨4, 8, 5,
      2625191714240705061636635818022816141815352928272425070506600817141535292725242606020807260806022924252707052619171418151606020705583817161415382925242607050228800803,
      by decide +kernel⟩,
    ⟨4, 8, 6,
      2419161413171525180705022807020503070302052826366808161418153805030802824006,
      by decide +kernel⟩,
    ⟨4, 9, 3,
      2725240807272624280807020802070314181537292624282508032827252608030217151426163618382824030208070629242826270802062724262508062824262708060203191617151814362924272528080328262527080302181715161437292724252608032827252408030206072803020828242625030208072625030208070605,
      by decide +kernel⟩,
    ⟨4, 9, 5,
      361937472824070615181416362924282625070605191716141815353629272825260705060227252408073617161914181535292427255208070670601817131538361646292426272508060536181614191715352927252428080618141636392524292827080605021614191815352726080624282925272518131608020614241719294757050735191816141715392926252408060752272625080607021716131519182926252408062618171619131525240806055247292819181315161424252608061913151418162624282508060574077003,
      by decide +kernel⟩,
    ⟨4, 9, 6,
      27150702050883693618141715130807020583696306292725242608070638351915181714163629262427250807060517151916143629272624280807191517181416363929272624280807063835191815171416362924272628080607051715131626070605081838486202191713151816181715361614272625522408073836181614191517372925272426080706191714181516363729282625270806070217151916143829282526240807181517141636392926252428080706281918171415252416263638080607057003,
      by decide +kernel⟩,
    ⟨6, 4, 2,
      282526240803051308030515171649292427288202402725262407051813151716462927242628070502604004,
      by decide +kernel⟩,
    ⟨7, 4, 2,
      17161508051613151708050346292825271424080305028440262524050318161315171813151716142927242628050302064004,
      by decide +kernel⟩,
    ⟨7, 5, 2,
      240806030426282725288206042827252606040227242625040206035005,
      by decide +kernel⟩,
    ⟨7, 5, 3,
      17131627251913171614681828485808020406052806040850181315171618171614292428262506042928262527060402500503,
      by decide +kernel⟩]

private def hasQuadKey (b c z : Fin 10) : Bool :=
  quadCertificates.any fun q => (b, c, z) == (q.b, q.c, q.z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem quad_certificates_cover :
    ∀ b c z : Fin 10, NormalizedQuad b c z → hasQuadKey b c z = true := by
  decide +kernel

private theorem normalized_quads_rejected (b c z : Fin 10) (h : NormalizedQuad b c z) :
    ∃ script : ℕ, checkQuad b c z script = true := by
  obtain ⟨⟨b', c', z', script, hcheck⟩, _, hb⟩ :=
    List.any_eq_true.mp (quad_certificates_cover b c z h)
  have he : (b, c, z) = (b', c', z') := beq_iff_eq.mp hb
  cases he
  exact ⟨script, hcheck⟩

private theorem no_normalized_quad {r : Equiv.Perm D} (hr : IsRotation r) (d : D)
    (hroot : d.val.1 = 0) (h₄ : (facePerm r : D → D)^[4] d = d)
    (hmin : ∀ x, (facePerm r).SameCycle d x → gap d ≤ gap x)
    (htri : ∀ x, ¬ (facePerm r).SameCycle d x → (facePerm r : D → D)^[3] x = x) : False := by
  let p := facePerm r
  let e := p d
  let f := p e
  let g := p f
  let b := d.val.2
  let c := e.val.2
  let z := f.val.2
  have he : e.val.1 = b := face_tail hr d
  have hf : f.val.1 = c := face_tail hr e
  have hg : g.val.1 = z := face_tail hr f
  have hclose : p g = d := h₄
  have hend : g.val.2 = 0 := (face_tail hr g).symm.trans
    ((congrArg (fun x : D => x.val.1) hclose).trans hroot)
  have hdb : Adj 0 b := hroot ▸ d.property
  have hec : Adj b c := he ▸ e.property
  have hfz : Adj c z := hf ▸ f.property
  have hg0 : Adj z 0 := hg ▸ hend ▸ g.property
  have hc : c ≠ 0 := hroot ▸ no_backtrack10 hr d
  have hz : z ≠ b := he ▸ no_backtrack10 hr e
  have hde : p.SameCycle d e := (Equiv.Perm.SameCycle.refl p d).apply_right
  have hdf : p.SameCycle d f := hde.apply_right
  have hdg : p.SameCycle d g := hdf.apply_right
  have hgap : gap d = b.val := by simp [gap, hroot, b]
  have hmin' (x : D) (hx : p.SameCycle d x) : b.val ≤ gap x := hgap ▸ hmin x hx
  obtain ⟨script, hscript⟩ := normalized_quads_rejected b c z
    ⟨hdb, hec, hfz, hg0, hc, hz,
      by simpa only [gap, he, c] using hmin' e hde,
      by simpa only [gap, hf, z] using hmin' f hdf,
      by simpa only [gap, hg, hend] using hmin' g hdg⟩
  have hd' : mkDart 0 b = some d := hroot ▸ mkDart_eq d
  have he' : mkDart b c = some e := he ▸ mkDart_eq e
  have hf' : mkDart c z = some f := hf ▸ mkDart_eq f
  have hg' : mkDart z 0 = some g := hg ▸ hend ▸ mkDart_eq g
  have hq : quadAt b c z = some (quadrangle d e f g) := by
    rw [quadAt, hd', he', hf', hg', pure]
    rfl
  have hpack (x : D) : readPacked (packRow (quadrangle d e f g) 0) x =
      lookup (quadrangle d e f g) x := by
    simpa only [List.append_nil] using packRow_lookup readPacked_zero (quadrangle d e f g) x
  have hn := refute_none_of_completion hr 23 (quadrangle d e f g) _ script hpack
    (quad_completion d h₄ htri)
  simp [checkQuad, hq, hn] at hscript

end TriangleSearch

section Normalization

private def shiftDart (k : Fin 10) (d : D) : D :=
  ⟨(k + d.val.1, k + d.val.2),
    (show ∀ k a b : Fin 10, Adj a b → Adj (k + a) (k + b) by decide) _ _ _ d.property⟩

private def shiftEquiv (k : Fin 10) : Equiv.Perm D where
  toFun := shiftDart k
  invFun := shiftDart (-k)
  left_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · change -k + (k + d.val.1) = d.val.1
      simp
    · change -k + (k + d.val.2) = d.val.2
      simp
  right_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · change k + (-k + d.val.1) = d.val.1
      simp
    · change k + (-k + d.val.2) = d.val.2
      simp

private theorem gap_shift (k : Fin 10) (d : D) : gap (shiftEquiv k d) = gap d := by
  change ((k + d.val.2) - (k + d.val.1)).val = (d.val.2 - d.val.1).val
  simp

private theorem semiconj_cycle_iff {p q : Equiv.Perm D} (f : Equiv.Perm D)
    (h : Semiconj (f : D → D) (p : D → D) (q : D → D)) (d e : D) :
    q.SameCycle (f d) (f e) ↔ p.SameCycle d e := by
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    have he : (p ^ k) d = e := by
      rw [Equiv.Perm.coe_pow]
      exact f.injective ((h.iterate_right k d).trans hk)
    rw [← he]
    exact (Equiv.Perm.SameCycle.refl p d).pow_right
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    have he : (q ^ k) (f d) = f e := by
      rw [Equiv.Perm.coe_pow, ← h.iterate_right k d, hk]
    rw [← he]
    exact (Equiv.Perm.SameCycle.refl q (f d)).pow_right

private theorem shift_semiconj (k : Fin 10) (r : Equiv.Perm D) :
    Semiconj (shiftEquiv k : D → D) (r : D → D) ((shiftEquiv k).permCongr r : D → D) := by
  intro d
  simp

private theorem shift_isRotation (k : Fin 10) {r : Equiv.Perm D} (hr : IsRotation r) :
    IsRotation ((shiftEquiv k).permCongr r) := by
  constructor
  · intro x
    obtain ⟨d, rfl⟩ := (shiftEquiv k).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    change k + (r d).val.1 = k + d.val.1
    rw [hr.1]
  · intro x y h
    obtain ⟨d, rfl⟩ := (shiftEquiv k).surjective x
    obtain ⟨e, rfl⟩ := (shiftEquiv k).surjective y
    change k + d.val.1 = k + e.val.1 at h
    exact (semiconj_cycle_iff _ (shift_semiconj k r) _ _).mpr (hr.2 d e (add_left_cancel h))

private theorem shift_face_semiconj (k : Fin 10) (r : Equiv.Perm D) :
    Semiconj (shiftEquiv k : D → D) (facePerm r : D → D)
      (facePerm ((shiftEquiv k).permCongr r) : D → D) := by
  intro d
  have hrev : reverseDart (shiftEquiv k d) = shiftEquiv k (reverseDart d) := rfl
  change shiftEquiv k (r (reverseDart d)) =
    (shiftEquiv k).permCongr r (reverseDart (shiftEquiv k d))
  rw [hrev, Equiv.permCongr_apply, Equiv.symm_apply_apply]

private theorem min_gap_in_orbit (p : Equiv.Perm D) (x : D) :
    ∃ d, p.SameCycle x d ∧ ∀ e, p.SameCycle d e → gap d ≤ gap e := by
  classical
  let s := Finset.univ.filter (p.SameCycle x)
  have hxs : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl p x⟩
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image s gap ⟨x, hxs⟩
  have hx : p.SameCycle x d := (Finset.mem_filter.mp hd).2
  exact ⟨d, hx, fun e he => hmin e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.trans he⟩)⟩

private theorem no_twentyThree_faces {r : Equiv.Perm D} (hr : IsRotation r) :
    faces r ≠ 23 := by
  intro hf
  let p := facePerm r
  obtain ⟨x, hx, htri⟩ := unique_length_four10 hr hf
  obtain ⟨d, hxd, hmin⟩ := min_gap_in_orbit p x
  have hp4 : minimalPeriod (p : D → D) d = 4 := (period_eq_of_sameCycle hxd).symm.trans hx
  have hd4 : (p : D → D)^[4] d = d := hp4 ▸ iterate_minimalPeriod
  let k := -d.val.1
  let s := shiftEquiv k
  let r' := s.permCongr r
  let q := facePerm r'
  have hsemi : Semiconj (s : D → D) (p : D → D) (q : D → D) := shift_face_semiconj k r
  have hroot : (s d).val.1 = 0 := by
    change -d.val.1 + d.val.1 = 0
    simp
  have hq4 : (q : D → D)^[4] (s d) = s d := (hsemi.iterate_right 4 d).symm.trans (congrArg s hd4)
  refine no_normalized_quad (shift_isRotation k hr) (s d) hroot hq4 ?_ ?_
  · intro y hy
    obtain ⟨e, rfl⟩ := s.surjective y
    exact (gap_shift k d).trans_le ((hmin e
      ((semiconj_cycle_iff s hsemi d e).mp hy)).trans_eq (gap_shift k e).symm)
  · intro y hy
    obtain ⟨e, rfl⟩ := s.surjective y
    have hxe : ¬ p.SameCycle x e :=
      fun h => hy ((semiconj_cycle_iff s hsemi d e).mpr (hxd.symm.trans h))
    have he3 : (p : D → D)^[3] e = e := (htri e hxe) ▸ iterate_minimalPeriod
    exact (hsemi.iterate_right 3 e).symm.trans (congrArg s he3)

private theorem genus10_lower (g : ℕ) (hg : HasEmbeddingGenus 10 g) : 3 ≤ g := by
  obtain ⟨r, hr, hEuler⟩ := hg
  have hb := face_bound10 hr
  have hn := no_twentyThree_faces hr
  change (2 : ℤ) - 2 * (g : ℤ) = 10 - 35 + (faces r : ℤ) at hEuler
  omega

end Normalization

end OMA.OeisA394083SmallCases

theorem OMA.solution : OMA.R_oeis_a394083_R1.H1 := by
  open OMA.OeisA394083SmallCases in
  refine ⟨embedding8, embedding10, ?_⟩
  intro g hg
  exact OMA.OeisA394083SmallCases.genus10_lower g hg
