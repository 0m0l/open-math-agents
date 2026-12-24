import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R1

/-!
Proof of general local three-slice augmented tangent surjectivity on `a × b × 3`
tensors with `m` marked points and `r - m` exterior rank-one updates whenever
`3 ≤ m ≤ min a (min b r)` and `3 * (a * b - r) ≤ m * (a + b - 2)`.

Method:
1. By `(a, b)` symmetry, assume `a ≤ b` so `d := a - m ≤ b - m =: e`.
2. Place `m` marked diagonal points with distinct third vectors `(1, t, t^2)`.
3. Kill the `d × e` bottom-right block with `d * e` exterior points.
4. Decompose the off-diagonal `m × m` core into transitive triples (using explicit
   tables for `m ≤ 8` and an idempotent Latin square Bose-style construction for
   `m ≥ 9`), leaving no core entries when `m % 3 ≠ 2` and a fixed 5-edge cycle `R5`
   on `{0, 1, 2, 3, 4}` when `m % 3 = 2`.
5. Schedule the `m * (e + d)` arm Vandermonde slots in consecutive triples of
   distinct labels (2 exterior points per 3 slots via `two_slot_sample`), coupling
   `R5` with the first two row slots in the exact mod-3 tight case `m % 3 = 2`,
   `(e + d) % 3 = 1` using 3 exterior points, and killing `R5` directly with 2
   pure core points otherwise.
6. Conclude by Vandermonde interpolation and `HigherPencil.augmented_span_of_annihilator`.
-/

namespace TriadGeneralLocal

section IdempotentLatin

private def oddLatin (q : ℕ) (x y : Fin q) : Fin q :=
  ⟨((q + 1) / 2 * (x.val + y.val)) % q, Nat.mod_lt _ (Fin.pos x)⟩

private lemma oddLatin_diag {q : ℕ} (_hq : 0 < q) (hodd : q % 2 = 1) (x : Fin q) :
    oddLatin q x x = x := by
  ext
  change ((q + 1) / 2 * (x.val + x.val)) % q = x.val
  have h2 : (q + 1) / 2 * (x.val + x.val) = x.val + q * x.val := by
    have : 2 * ((q + 1) / 2) = q + 1 := by omega
    nlinarith
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

private lemma oddLatin_row_surj {q : ℕ} (hq : 0 < q) (hodd : q % 2 = 1) (x z : Fin q) :
    ∃ y : Fin q, oddLatin q x y = z := by
  refine ⟨⟨(2 * z.val + q - x.val) % q, Nat.mod_lt _ hq⟩, ?_⟩
  ext
  change ((q + 1) / 2 * (x.val + (2 * z.val + q - x.val) % q)) % q = z.val
  have hmod : (x.val + (2 * z.val + q - x.val) % q) % q = (2 * z.val) % q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hle : x.val ≤ 2 * z.val + q := by omega
    rw [show x.val + (2 * z.val + q - x.val) = 2 * z.val + q by omega, Nat.add_mod_right]
  rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  have h2 : (q + 1) / 2 * (2 * z.val) = z.val + q * z.val := by
    have : 2 * ((q + 1) / 2) = q + 1 := by omega
    nlinarith
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.isLt]

private lemma oddLatin_comm (q : ℕ) (x y : Fin q) : oddLatin q x y = oddLatin q y x := by
  ext
  change ((q + 1) / 2 * (x.val + y.val)) % q = ((q + 1) / 2 * (y.val + x.val)) % q
  rw [add_comm x.val y.val]

private def evenLatinVal (q : ℕ) (x y : ℕ) : ℕ :=
  let p := q - 1
  let half := (p + 1) / 2
  if x = p then
    if y = p then p else (half * (2 * y + p - 1)) % p
  else if y = p then
    (half * (2 * x + 1)) % p
  else if y = (x + 1) % p then
    p
  else
    (half * (x + y)) % p

private lemma evenLatinVal_lt {q : ℕ} (hq : 4 ≤ q) (x y : ℕ) : evenLatinVal q x y < q := by
  unfold evenLatinVal
  dsimp only
  have hp : 0 < q - 1 := by omega
  split_ifs
  · omega
  · exact lt_trans (Nat.mod_lt _ hp) (by omega)
  · exact lt_trans (Nat.mod_lt _ hp) (by omega)
  · omega
  · exact lt_trans (Nat.mod_lt _ hp) (by omega)

private def evenLatin (q : ℕ) (hq : 4 ≤ q) (x y : Fin q) : Fin q :=
  ⟨evenLatinVal q x.val y.val, evenLatinVal_lt hq x.val y.val⟩

private lemma evenLatin_diag {q : ℕ} (hq : 4 ≤ q) (heven : q % 2 = 0) (x : Fin q) :
    evenLatin q hq x x = x := by
  ext
  change evenLatinVal q x.val x.val = x.val
  unfold evenLatinVal
  set p := q - 1
  have hp3 : 3 ≤ p := by omega
  have hodd : p % 2 = 1 := by omega
  have hx : x.val ≤ p := by omega
  by_cases hxp : x.val = p
  · simp [hxp]
  · have hlt : x.val < p := by omega
    have hne : x.val ≠ (x.val + 1) % p := by
      by_cases hlast : x.val + 1 < p
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · rw [show x.val + 1 = p by omega, Nat.mod_self]; omega
    simp only [hxp, ite_false, hne]
    have h2 : (p + 1) / 2 * (x.val + x.val) = x.val + p * x.val := by
      have : 2 * ((p + 1) / 2) = p + 1 := by omega
      nlinarith
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma evenLatin_row_surj {q : ℕ} (hq : 4 ≤ q) (heven : q % 2 = 0) (x z : Fin q) :
    ∃ y : Fin q, evenLatin q hq x y = z := by
  set p := q - 1
  have hp0 : 0 < p := by omega
  have hp3 : 3 ≤ p := by omega
  have hodd : p % 2 = 1 := by omega
  have hhalf : 2 * ((p + 1) / 2) = p + 1 := by omega
  by_cases hxp : x.val = p
  · by_cases hzp : z.val = p
    · refine ⟨⟨p, by omega⟩, ?_⟩
      ext
      change evenLatinVal q x.val p = z.val
      simp [evenLatinVal, p, hxp, hzp]
    · have hzlt : z.val < p := by omega
      let yv := (z.val + (p + 1) / 2) % p
      have hyv : yv < p := Nat.mod_lt _ hp0
      refine ⟨⟨yv, by omega⟩, ?_⟩
      ext
      change evenLatinVal q x.val yv = z.val
      have hyne : yv ≠ p := by omega
      simp only [evenLatinVal, p, hxp, ite_true, hyne, ite_false]
      have h1 : (2 * yv + p - 1) % p = (2 * z.val) % p := by
        have hstep : (2 * yv + p - 1) % p = (2 * (z.val + (p + 1) / 2) + p - 1) % p := by
          have : 2 * yv + p - 1 = 2 * ((z.val + (p + 1) / 2) % p) + (p - 1) := by omega
          rw [this, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          congr 1; omega
        rw [hstep]
        have : 2 * (z.val + (p + 1) / 2) + p - 1 = 2 * z.val + 2 * p := by omega
        rw [this, show 2 * z.val + 2 * p = 2 * z.val + p * 2 by ring, Nat.add_mul_mod_self_left]
      rw [Nat.mul_mod, h1, ← Nat.mul_mod]
      have h2 : (p + 1) / 2 * (2 * z.val) = z.val + p * z.val := by nlinarith
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzlt]
  · have hxlt : x.val < p := by omega
    by_cases hzp : z.val = p
    · let yv := (x.val + 1) % p
      have hyv : yv < p := Nat.mod_lt _ hp0
      refine ⟨⟨yv, by omega⟩, ?_⟩
      ext
      change evenLatinVal q x.val yv = z.val
      have hyne : yv ≠ p := by omega
      simp [evenLatinVal, p, hxp, hyne, yv, hzp]
    · have hzlt : z.val < p := by omega
      by_cases hhit : z.val = ((p + 1) / 2 * (2 * x.val + 1)) % p
      · refine ⟨⟨p, by omega⟩, ?_⟩
        ext
        change evenLatinVal q x.val p = z.val
        simp [evenLatinVal, p, hxp, hhit]
      · let yv := (2 * z.val + p - x.val) % p
        have hyv : yv < p := Nat.mod_lt _ hp0
        have hyne : yv ≠ p := by omega
        have hcalc : ((p + 1) / 2 * (x.val + yv)) % p = z.val := by
          have hmod : (x.val + yv) % p = (2 * z.val) % p := by
            dsimp only [yv]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [show x.val + (2 * z.val + p - x.val) = 2 * z.val + p by omega, Nat.add_mod_right]
          rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
          have h2 : (p + 1) / 2 * (2 * z.val) = z.val + p * z.val := by nlinarith
          rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzlt]
        have hne1 : yv ≠ (x.val + 1) % p := by
          intro heq
          apply hhit
          rw [← hcalc, heq]
          have hm : (x.val + (x.val + 1) % p) % p = (2 * x.val + 1) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [Nat.mul_mod, hm, ← Nat.mul_mod]
        refine ⟨⟨yv, by omega⟩, ?_⟩
        ext
        change evenLatinVal q x.val yv = z.val
        simp [evenLatinVal, p, hxp, hyne, hne1, hcalc]

private lemma evenLatin_col_surj {q : ℕ} (hq : 4 ≤ q) (heven : q % 2 = 0) (y z : Fin q) :
    ∃ x : Fin q, evenLatin q hq x y = z := by
  set p := q - 1
  have hp0 : 0 < p := by omega
  have hp3 : 3 ≤ p := by omega
  have hodd : p % 2 = 1 := by omega
  have hhalf : 2 * ((p + 1) / 2) = p + 1 := by omega
  by_cases hyp : y.val = p
  · by_cases hzp : z.val = p
    · refine ⟨⟨p, by omega⟩, ?_⟩
      ext
      change evenLatinVal q p y.val = z.val
      simp [evenLatinVal, p, hyp, hzp]
    · have hzlt : z.val < p := by omega
      let xv := (z.val + p - (p + 1) / 2) % p
      have hxv : xv < p := Nat.mod_lt _ hp0
      have hxne : xv ≠ p := by omega
      refine ⟨⟨xv, by omega⟩, ?_⟩
      ext
      change evenLatinVal q xv y.val = z.val
      simp only [evenLatinVal, p, hxne, hyp, ite_false, ite_true]
      have h1 : (2 * xv + 1) % p = (2 * z.val) % p := by
        have hstep : (2 * xv + 1) % p = (2 * (z.val + p - (p + 1) / 2) + 1) % p := by
          dsimp only [xv]
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [hstep]
        have : 2 * (z.val + p - (p + 1) / 2) + 1 = 2 * z.val + p := by omega
        rw [this, Nat.add_mod_right]
      rw [Nat.mul_mod, h1, ← Nat.mul_mod]
      have h2 : (p + 1) / 2 * (2 * z.val) = z.val + p * z.val := by nlinarith
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzlt]
  · have hylt : y.val < p := by omega
    by_cases hzp : z.val = p
    · let xv := (y.val + p - 1) % p
      have hxv : xv < p := Nat.mod_lt _ hp0
      have hxne : xv ≠ p := by omega
      have hnext : y.val = (xv + 1) % p := by
        dsimp only [xv]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [show y.val + p - 1 + 1 = y.val + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]
      refine ⟨⟨xv, by omega⟩, ?_⟩
      ext
      change evenLatinVal q xv y.val = z.val
      simp only [evenLatinVal, p, hxne, hyp, ite_false]
      rw [if_pos hnext, hzp]
    · have hzlt : z.val < p := by omega
      by_cases hhit : z.val = ((p + 1) / 2 * (2 * y.val + p - 1)) % p
      · refine ⟨⟨p, by omega⟩, ?_⟩
        ext
        change evenLatinVal q p y.val = z.val
        simp [evenLatinVal, p, hyp, hhit]
      · let xv := (2 * z.val + p - y.val) % p
        have hxv : xv < p := Nat.mod_lt _ hp0
        have hxne : xv ≠ p := by omega
        have hcalc : ((p + 1) / 2 * (xv + y.val)) % p = z.val := by
          have hmod : (xv + y.val) % p = (2 * z.val) % p := by
            dsimp only [xv]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [show 2 * z.val + p - y.val + y.val = 2 * z.val + p by omega, Nat.add_mod_right]
          rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
          have h2 : (p + 1) / 2 * (2 * z.val) = z.val + p * z.val := by nlinarith
          rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzlt]
        have hne1 : y.val ≠ (xv + 1) % p := by
          intro heq
          apply hhit
          rw [← hcalc]
          have hprev : xv = (y.val + p - 1) % p := by
            have h1 : (xv + 1 + (p - 1)) % p = (y.val + (p - 1)) % p := by
              rw [Nat.add_mod (xv + 1), ← heq, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
            rw [show xv + 1 + (p - 1) = xv + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hxv] at h1
            simpa [show y.val + (p - 1) = y.val + p - 1 by omega] using h1
          have hm : (xv + y.val) % p = (2 * y.val + p - 1) % p := by
            rw [hprev, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [Nat.mul_mod, hm, ← Nat.mul_mod]
        refine ⟨⟨xv, by omega⟩, ?_⟩
        ext
        change evenLatinVal q xv y.val = z.val
        simp [evenLatinVal, p, hxne, hyp, hne1, hcalc]

private lemma exists_idempotent_latin {q : ℕ} (hq : 3 ≤ q) :
    ∃ f : Fin q → Fin q → Fin q,
      (∀ x, f x x = x) ∧ (∀ x z, ∃ y, f x y = z) ∧ (∀ y z, ∃ x, f x y = z) := by
  by_cases hodd : q % 2 = 1
  · refine ⟨oddLatin q, oddLatin_diag (by omega) hodd, oddLatin_row_surj (by omega) hodd, ?_⟩
    intro y z
    obtain ⟨x, hx⟩ := oddLatin_row_surj (by omega) hodd y z
    exact ⟨x, (oddLatin_comm q x y).trans hx⟩
  · have heven : q % 2 = 0 := by omega
    have hq4 : 4 ≤ q := by omega
    exact ⟨evenLatin q hq4, evenLatin_diag hq4 heven, evenLatin_row_surj hq4 heven,
      evenLatin_col_surj hq4 heven⟩

end IdempotentLatin

section CoreDecomposition

private abbrev isR5 (u v : ℕ) : Prop :=
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 0)

private abbrev validTriple {α : Type*} (t : α × α × α) : Prop :=
  t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2

private abbrev coversEdge {α : Type*} (t : α × α × α) (u v : α) : Prop :=
  (u = t.1 ∧ v = t.2.1) ∨ (u = t.2.1 ∧ v = t.2.2) ∨ (u = t.1 ∧ v = t.2.2)

private def k3List : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (2, 1, 0)]

private def k4List : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2), (1, 0, 3), (2, 3, 1), (3, 2, 0)]

private def k5R5List : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 3), (4, 3, 2), (1, 2, 0), (2, 4, 1), (3, 0, 4)]

private def k5K2List : List (Fin 5 × Fin 5 × Fin 5) :=
  [(2, 0, 3), (3, 0, 4), (4, 0, 2), (3, 1, 2), (4, 1, 3), (2, 1, 4)]

private def k6List : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2), (0, 3, 4), (1, 0, 5), (1, 4, 3), (2, 4, 0),
   (5, 4, 1), (2, 3, 1), (3, 2, 5), (4, 5, 2), (5, 3, 0)]

private def k7List : List (Fin 7 × Fin 7 × Fin 7) :=
  [(1, 4, 0), (0, 1, 6), (1, 2, 3), (2, 1, 5), (2, 0, 4), (3, 2, 6), (0, 5, 2),
   (4, 6, 2), (5, 0, 3), (6, 3, 0), (4, 3, 1), (3, 4, 5), (5, 6, 4), (6, 5, 1)]

private def k8R5List : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 4, 3), (0, 1, 5), (0, 6, 7), (1, 2, 0), (3, 7, 0), (5, 6, 0),
   (1, 7, 3), (2, 1, 6), (5, 3, 2), (6, 3, 4), (3, 6, 5), (4, 6, 2),
   (7, 6, 1), (4, 5, 1), (2, 4, 7), (5, 7, 4), (7, 2, 5)]

private lemma k3_ok :
    (∀ k : Fin 2, validTriple (k3List.get (k.cast rfl))) ∧
    (∀ u v : Fin 3, u ≠ v → ∃ k : Fin 2, coversEdge (k3List.get (k.cast rfl)) u v) := by
  decide +kernel

private lemma k4_ok :
    (∀ k : Fin 4, validTriple (k4List.get (k.cast rfl))) ∧
    (∀ u v : Fin 4, u ≠ v → ∃ k : Fin 4, coversEdge (k4List.get (k.cast rfl)) u v) := by
  decide +kernel

private lemma k5R5_ok :
    (∀ k : Fin 5, validTriple (k5R5List.get (k.cast rfl))) ∧
    (∀ u v : Fin 5, u ≠ v → ¬ isR5 u.val v.val →
      ∃ k : Fin 5, coversEdge (k5R5List.get (k.cast rfl)) u v) := by
  decide +kernel

private lemma k5K2_ok :
    (∀ k : Fin 6, validTriple (k5K2List.get (k.cast rfl))) ∧
    (∀ u v : Fin 5, u ≠ v → ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) →
      ∃ k : Fin 6, coversEdge (k5K2List.get (k.cast rfl)) u v) := by
  decide +kernel

private lemma k6_ok :
    (∀ k : Fin 10, validTriple (k6List.get (k.cast rfl))) ∧
    (∀ u v : Fin 6, u ≠ v → ∃ k : Fin 10, coversEdge (k6List.get (k.cast rfl)) u v) := by
  decide +kernel

private lemma k7_ok :
    (∀ k : Fin 14, validTriple (k7List.get (k.cast rfl))) ∧
    (∀ u v : Fin 7, u ≠ v → ∃ k : Fin 14, coversEdge (k7List.get (k.cast rfl)) u v) := by
  decide +kernel

private lemma k8R5_ok :
    (∀ k : Fin 17, validTriple (k8R5List.get (k.cast rfl))) ∧
    (∀ u v : Fin 8, u ≠ v → ¬ isR5 u.val v.val →
      ∃ k : Fin 17, coversEdge (k8R5List.get (k.cast rfl)) u v) := by
  decide +kernel

private lemma fin3_cases_step (i j : Fin 3) :
    j = i ∨ j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fin3_ne_add_one (i : Fin 3) : i ≠ i + 1 := by
  fin_cases i <;> decide

private def crossTriples {q : ℕ} (f : Fin q → Fin q → Fin q) :
    Fin (3 * q * (q - 1)) → (Fin q × Fin 3) × (Fin q × Fin 3) × (Fin q × Fin 3) := by
  intro idx
  let i : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩
  let pair := idx.val / 3
  have h1 : pair < q * (q - 1) := by
    have hlt : idx.val < 3 * (q * (q - 1)) := by simpa only [mul_assoc] using idx.isLt
    dsimp only [pair]; omega
  have hq1 : 0 < q - 1 := by
    by_contra h
    have : q - 1 = 0 := by omega
    rw [this, mul_zero] at h1
    omega
  let x : Fin q := ⟨pair / (q - 1), (Nat.div_lt_iff_lt_mul hq1).mpr (by simpa [mul_comm] using h1)⟩
  let r := pair % (q - 1)
  let yv := if r < x.val then r else r + 1
  let y : Fin q := ⟨yv, by
    have hr : r < q - 1 := Nat.mod_lt _ hq1
    dsimp only [yv]; split_ifs <;> omega⟩
  exact ((x, i), (f x y, i + 1), (y, i))

private lemma crossTriples_valid {q : ℕ} (hq : 2 ≤ q) (f : Fin q → Fin q → Fin q)
    (idx : Fin (3 * q * (q - 1))) :
    validTriple (crossTriples f idx) := by
  unfold crossTriples validTriple
  dsimp only
  have h1 : idx.val / 3 < q * (q - 1) := by
    have hlt : idx.val < 3 * (q * (q - 1)) := by simpa only [mul_assoc] using idx.isLt
    omega
  have hq1 : 0 < q - 1 := by omega
  have hr : (idx.val / 3) % (q - 1) < q - 1 := Nat.mod_lt _ hq1
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    exact fin3_ne_add_one _ (congrArg Prod.snd heq)
  · intro heq
    exact (fin3_ne_add_one _ (congrArg Prod.snd heq).symm)
  · intro heq
    have hx := congrArg (fun p => p.1.val) heq
    dsimp only at hx
    split_ifs at hx <;> omega

private lemma crossTriples_hit {q : ℕ} (hq : 2 ≤ q) (f : Fin q → Fin q → Fin q)
    (x y : Fin q) (hxy : x ≠ y) (i : Fin 3) :
    ∃ idx : Fin (3 * q * (q - 1)),
      crossTriples f idx = ((x, i), (f x y, i + 1), (y, i)) := by
  have hq1 : 0 < q - 1 := by omega
  let r := if y.val < x.val then y.val else y.val - 1
  have hr : r < q - 1 := by
    have := x.isLt; have := y.isLt
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    dsimp only [r]; split_ifs <;> omega
  let pair := x.val * (q - 1) + r
  have hpair : pair < q * (q - 1) := by
    have hx : x.val + 1 ≤ q := x.isLt
    calc pair < x.val * (q - 1) + (q - 1) := by omega
      _ = (x.val + 1) * (q - 1) := by ring
      _ ≤ q * (q - 1) := Nat.mul_le_mul_right _ hx
  let idx : Fin (3 * q * (q - 1)) := ⟨3 * pair + i.val, by
    rw [mul_assoc]; have := i.isLt; omega⟩
  refine ⟨idx, ?_⟩
  unfold crossTriples
  have hi : idx.val % 3 = i.val := by
    change (3 * pair + i.val) % 3 = i.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hp : idx.val / 3 = pair := by
    change (3 * pair + i.val) / 3 = pair
    have := i.isLt; omega
  have hdiv : pair / (q - 1) = x.val := by
    dsimp only [pair]
    rw [mul_comm x.val (q - 1), Nat.mul_add_div hq1, Nat.div_eq_of_lt hr, add_zero]
  have hmod : pair % (q - 1) = r := by
    dsimp only [pair]
    rw [mul_comm x.val (q - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hyval : (if r < x.val then r else r + 1) = y.val := by
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    dsimp only [r]
    split_ifs <;> omega
  have hxi : (crossTriples f idx).1.1 = x := by
    apply Fin.ext; change idx.val / 3 / (q - 1) = x.val; rw [hp, hdiv]
  have hii : (crossTriples f idx).1.2 = i := Fin.ext hi
  have hyi : (crossTriples f idx).2.2.1 = y := by
    apply Fin.ext
    change (if (idx.val / 3) % (q - 1) < idx.val / 3 / (q - 1)
      then (idx.val / 3) % (q - 1) else (idx.val / 3) % (q - 1) + 1) = y.val
    rw [hp, hdiv, hmod]
    exact hyval
  have hmid : (crossTriples f idx).2.1 = (f x y, i + 1) := by
    apply Prod.ext
    · change f (crossTriples f idx).1.1 (crossTriples f idx).2.2.1 = f x y
      rw [hxi, hyi]
    · change (crossTriples f idx).1.2 + 1 = i + 1
      rw [hii]
  exact Prod.ext (Prod.ext hxi hii) (Prod.ext hmid (Prod.ext hyi hii))

private lemma crossTriples_covers {q : ℕ} (hq : 2 ≤ q) (f : Fin q → Fin q → Fin q)
    (hdiag : ∀ x, f x x = x) (hrow : ∀ x z, ∃ y, f x y = z) (hcol : ∀ y z, ∃ x, f x y = z)
    (u v : Fin q × Fin 3) (hne : u.1 ≠ v.1) :
    ∃ idx : Fin (3 * q * (q - 1)), coversEdge (crossTriples f idx) u v := by
  rcases u with ⟨x, i⟩
  rcases v with ⟨y, j⟩
  dsimp only at hne
  rcases fin3_cases_step i j with h | h | h
  · rw [h]
    obtain ⟨idx, hidx⟩ := crossTriples_hit hq f x y hne i
    exact ⟨idx, by rw [hidx]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · rw [h]
    obtain ⟨y', hy'⟩ := hrow x y
    have hxy' : x ≠ y' := by
      intro h0; rw [← h0] at hy'; exact hne ((hdiag x).symm.trans hy')
    obtain ⟨idx, hidx⟩ := crossTriples_hit hq f x y' hxy' i
    exact ⟨idx, by rw [hidx, hy']; exact Or.inl ⟨rfl, rfl⟩⟩
  · rw [h]
    obtain ⟨x', hx'⟩ := hcol y x
    have hx'y : x' ≠ y := by
      intro h0; rw [h0] at hx'; exact hne (hx'.symm.trans (hdiag y))
    obtain ⟨idx, hidx⟩ := crossTriples_hit hq f x' y hx'y j
    exact ⟨idx, by rw [hidx, hx']; exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private lemma core_triples_zero_one {m : ℕ} (hm : 3 ≤ m) (hmod : m % 3 = 0 ∨ m % 3 = 1) :
    ∃ T : Fin (m * (m - 1) / 3) → Fin m × Fin m × Fin m,
      (∀ k, validTriple (T k)) ∧ (∀ u v : Fin m, u ≠ v → ∃ k, coversEdge (T k) u v) := by
  by_cases hlt : m < 9
  · interval_cases m
    · exact ⟨fun k => k3List.get (k.cast rfl), k3_ok.1, k3_ok.2⟩
    · exact ⟨fun k => k4List.get (k.cast rfl), k4_ok.1, k4_ok.2⟩
    · omega
    · exact ⟨fun k => k6List.get (k.cast rfl), k6_ok.1, k6_ok.2⟩
    · exact ⟨fun k => k7List.get (k.cast rfl), k7_ok.1, k7_ok.2⟩
    · omega
  · set q := m / 3
    have hq3 : 3 ≤ q := by omega
    obtain ⟨f, hdiag, hrow, hcol⟩ := exists_idempotent_latin hq3
    rcases hmod with hm0 | hm1
    · have hmq : m = 3 * q := by omega
      have hcnt : 3 * q * (q - 1) + q * 2 = m * (m - 1) / 3 := by
        have h1 : m * (m - 1) = 3 * (3 * q * (q - 1) + q * 2) := by
          rw [hmq]
          zify [show 1 ≤ q by omega, show 1 ≤ 3 * q by omega]
          ring
        omega
      let enc : Fin q × Fin 3 → Fin m := fun p => ⟨3 * p.1.val + p.2.val, by
        have := p.1.isLt; have := p.2.isLt; omega⟩
      have henc : Function.Injective enc := by
        rintro ⟨x1, i1⟩ ⟨x2, i2⟩ h
        have hv : 3 * x1.val + i1.val = 3 * x2.val + i2.val := congrArg Fin.val h
        have := i1.isLt; have := i2.isLt
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      let dec (u : Fin m) : Fin q × Fin 3 :=
        (⟨u.val / 3, by have := u.isLt; omega⟩, ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩)
      have hdec : ∀ u : Fin m, enc (dec u) = u := by
        intro u; ext; simp only [enc, dec]; omega
      let mapT (t : (Fin q × Fin 3) × (Fin q × Fin 3) × (Fin q × Fin 3)) :
          Fin m × Fin m × Fin m := (enc t.1, enc t.2.1, enc t.2.2)
      let eIdx : Fin (3 * q * (q - 1)) ⊕ (Fin q × Fin 2) ≃ Fin (m * (m - 1) / 3) :=
        ((Equiv.refl _).sumCongr finProdFinEquiv).trans (finSumFinEquiv.trans (finCongr hcnt))
      let T0 : Fin (3 * q * (q - 1)) ⊕ (Fin q × Fin 2) → Fin m × Fin m × Fin m
        | .inl idx => mapT (crossTriples f idx)
        | .inr (x, k) =>
            let t := k3List.get (k.cast rfl)
            (enc (x, t.1), enc (x, t.2.1), enc (x, t.2.2))
      refine ⟨fun k => T0 (eIdx.symm k), ?_, ?_⟩
      · intro k
        dsimp only
        generalize eIdx.symm k = z
        rcases z with idx | ⟨x, j⟩
        · have hv := crossTriples_valid (by omega) f idx
          exact ⟨fun h => hv.1 (henc h), fun h => hv.2.1 (henc h), fun h => hv.2.2 (henc h)⟩
        · have hv := k3_ok.1 j
          exact ⟨fun h => hv.1 (congrArg Prod.snd (henc h)),
            fun h => hv.2.1 (congrArg Prod.snd (henc h)),
            fun h => hv.2.2 (congrArg Prod.snd (henc h))⟩
      · intro u v huv
        by_cases hsame : (dec u).1 = (dec v).1
        · have hne3 : (dec u).2 ≠ (dec v).2 := by
            intro h
            apply huv
            rw [← hdec u, ← hdec v]
            congr 1
            exact Prod.ext hsame h
          obtain ⟨j, hj⟩ := k3_ok.2 (dec u).2 (dec v).2 hne3
          refine ⟨eIdx (.inr ((dec u).1, j)), ?_⟩
          simp only [Equiv.symm_apply_apply, T0, coversEdge]
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by rw [← h1]; exact (hdec u).symm, by rw [hsame, ← h2]; exact (hdec v).symm⟩
          · right; left; exact ⟨by rw [← h1]; exact (hdec u).symm, by rw [hsame, ← h2]; exact (hdec v).symm⟩
          · right; right; exact ⟨by rw [← h1]; exact (hdec u).symm, by rw [hsame, ← h2]; exact (hdec v).symm⟩
        · obtain ⟨idx, hidx⟩ := crossTriples_covers (by omega) f hdiag hrow hcol
            (dec u) (dec v) hsame
          refine ⟨eIdx (.inl idx), ?_⟩
          simp only [Equiv.symm_apply_apply, T0, mapT, coversEdge]
          rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by rw [← h1]; exact (hdec u).symm, by rw [← h2]; exact (hdec v).symm⟩
          · right; left; exact ⟨by rw [← h1]; exact (hdec u).symm, by rw [← h2]; exact (hdec v).symm⟩
          · right; right; exact ⟨by rw [← h1]; exact (hdec u).symm, by rw [← h2]; exact (hdec v).symm⟩
    · have hmq : m = 3 * q + 1 := by omega
      have hcnt : 3 * q * (q - 1) + q * 4 = m * (m - 1) / 3 := by
        have h1 : m * (m - 1) = 3 * (3 * q * (q - 1) + q * 4) := by
          rw [hmq]
          zify [show 1 ≤ q by omega, show 1 ≤ 3 * q + 1 by omega]
          ring
        omega
      let enc : Fin q × Fin 3 → Fin m := fun p => ⟨3 * p.1.val + p.2.val, by
        have := p.1.isLt; have := p.2.isLt; omega⟩
      let infPt : Fin m := ⟨3 * q, by omega⟩
      let enc4 (x : Fin q) (c : Fin 4) : Fin m :=
        if h : c.val < 3 then enc (x, ⟨c.val, h⟩) else infPt
      have henc : Function.Injective enc := by
        rintro ⟨x1, i1⟩ ⟨x2, i2⟩ h
        have hv : 3 * x1.val + i1.val = 3 * x2.val + i2.val := congrArg Fin.val h
        have := i1.isLt; have := i2.isLt
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      have henc4 (x : Fin q) : Function.Injective (enc4 x) := by
        intro a b h
        have hv := congrArg Fin.val h
        have := x.isLt; have := a.isLt; have := b.isLt
        by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
        · simp only [enc4, dif_pos ha, dif_pos hb, enc] at hv; exact Fin.ext (by omega)
        · simp only [enc4, dif_pos ha, dif_neg hb, enc, infPt] at hv; omega
        · simp only [enc4, dif_neg ha, dif_pos hb, enc, infPt] at hv; omega
        · exact Fin.ext (by omega)
      let eIdx : Fin (3 * q * (q - 1)) ⊕ (Fin q × Fin 4) ≃ Fin (m * (m - 1) / 3) :=
        ((Equiv.refl _).sumCongr finProdFinEquiv).trans (finSumFinEquiv.trans (finCongr hcnt))
      let T0 : Fin (3 * q * (q - 1)) ⊕ (Fin q × Fin 4) → Fin m × Fin m × Fin m
        | .inl idx =>
            let t := crossTriples f idx
            (enc t.1, enc t.2.1, enc t.2.2)
        | .inr (x, k) =>
            let t := k4List.get (k.cast rfl)
            (enc4 x t.1, enc4 x t.2.1, enc4 x t.2.2)
      refine ⟨fun k => T0 (eIdx.symm k), ?_, ?_⟩
      · intro k
        dsimp only
        generalize eIdx.symm k = z
        rcases z with idx | ⟨x, j⟩
        · have hv := crossTriples_valid (by omega) f idx
          exact ⟨fun h => hv.1 (henc h), fun h => hv.2.1 (henc h), fun h => hv.2.2 (henc h)⟩
        · have hv := k4_ok.1 j
          exact ⟨fun h => hv.1 (henc4 x h), fun h => hv.2.1 (henc4 x h), fun h => hv.2.2 (henc4 x h)⟩
      · intro u v huv
        by_cases hu : u.val = 3 * q
        · have hvlt : v.val < 3 * q := by
            have := v.isLt; have hne : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
          let x : Fin q := ⟨v.val / 3, by omega⟩
          let j : Fin 4 := ⟨v.val % 3, by omega⟩
          have hj3 : (3 : Fin 4) ≠ j := by
            intro h; have := congrArg Fin.val h; dsimp only [j] at this; omega
          obtain ⟨k, hk⟩ := k4_ok.2 3 j hj3
          refine ⟨eIdx (.inr (x, k)), ?_⟩
          have hu4 : enc4 x 3 = u := Fin.ext (by simp [enc4, infPt, hu])
          have hv4 : enc4 x j = v := Fin.ext (by
            have hlt3 : j.val < 3 := by dsimp only [j]; omega
            simp only [enc4, dif_pos hlt3, enc, x, j]
            omega)
          simp only [Equiv.symm_apply_apply, T0, coversEdge]
          rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by rw [← hu4, h1], by rw [← hv4, h2]⟩
          · right; left; exact ⟨by rw [← hu4, h1], by rw [← hv4, h2]⟩
          · right; right; exact ⟨by rw [← hu4, h1], by rw [← hv4, h2]⟩
        · by_cases hv : v.val = 3 * q
          · have hult : u.val < 3 * q := by have := u.isLt; omega
            let x : Fin q := ⟨u.val / 3, by omega⟩
            let i : Fin 4 := ⟨u.val % 3, by omega⟩
            have hi3 : i ≠ 3 := by
              intro h; have := congrArg Fin.val h; dsimp only [i] at this; omega
            obtain ⟨k, hk⟩ := k4_ok.2 i 3 hi3
            refine ⟨eIdx (.inr (x, k)), ?_⟩
            have hu4 : enc4 x i = u := Fin.ext (by
              have hlt3 : i.val < 3 := by dsimp only [i]; omega
              simp only [enc4, dif_pos hlt3, enc, x, i]
              omega)
            have hv4 : enc4 x 3 = v := Fin.ext (by simp [enc4, infPt, hv])
            simp only [Equiv.symm_apply_apply, T0, coversEdge]
            rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨by rw [← hu4, h1], by rw [← hv4, h2]⟩
            · right; left; exact ⟨by rw [← hu4, h1], by rw [← hv4, h2]⟩
            · right; right; exact ⟨by rw [← hu4, h1], by rw [← hv4, h2]⟩
          · have hult : u.val < 3 * q := by have := u.isLt; omega
            have hvlt : v.val < 3 * q := by have := v.isLt; omega
            let pu : Fin q × Fin 3 := (⟨u.val / 3, by omega⟩, ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩)
            let pv : Fin q × Fin 3 := (⟨v.val / 3, by omega⟩, ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩)
            have hpu : enc pu = u := Fin.ext (by dsimp only [enc, pu]; omega)
            have hpv : enc pv = v := Fin.ext (by dsimp only [enc, pv]; omega)
            by_cases hsame : pu.1 = pv.1
            · let i : Fin 4 := ⟨pu.2.val, by have := pu.2.isLt; omega⟩
              let j : Fin 4 := ⟨pv.2.val, by have := pv.2.isLt; omega⟩
              have hij : i ≠ j := by
                intro h
                apply huv
                rw [← hpu, ← hpv]
                congr 1
                exact Prod.ext hsame (Fin.ext (by simpa [i, j] using congrArg Fin.val h))
              obtain ⟨k, hk⟩ := k4_ok.2 i j hij
              refine ⟨eIdx (.inr (pu.1, k)), ?_⟩
              have hu4 : enc4 pu.1 i = u := by
                rw [← hpu]; ext; simp [enc4, enc, i, pu.2.isLt]
              have hv4 : enc4 pu.1 j = v := by
                rw [← hpv]; ext; simp [enc4, enc, j, pv.2.isLt, hsame]
              simp only [Equiv.symm_apply_apply, T0, coversEdge]
              rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨by rw [← hu4, h1], by rw [← hv4, h2]⟩
              · right; left; exact ⟨by rw [← hu4, h1], by rw [← hv4, h2]⟩
              · right; right; exact ⟨by rw [← hu4, h1], by rw [← hv4, h2]⟩
            · obtain ⟨idx, hidx⟩ := crossTriples_covers (by omega) f hdiag hrow hcol pu pv hsame
              refine ⟨eIdx (.inl idx), ?_⟩
              simp only [Equiv.symm_apply_apply, T0, coversEdge]
              rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨by rw [← hpu, h1], by rw [← hpv, h2]⟩
              · right; left; exact ⟨by rw [← hpu, h1], by rw [← hpv, h2]⟩
              · right; right; exact ⟨by rw [← hpu, h1], by rw [← hpv, h2]⟩

private lemma core_triples_two {m : ℕ} (hm : 5 ≤ m) (hmod : m % 3 = 2) :
    ∃ T : Fin (m * (m - 1) / 3 - 1) → Fin m × Fin m × Fin m,
      (∀ k, validTriple (T k)) ∧
      (∀ u v : Fin m, u ≠ v → ¬ isR5 u.val v.val → ∃ k, coversEdge (T k) u v) := by
  by_cases hlt : m < 9
  · interval_cases m
    · exact ⟨fun k => k5R5List.get (k.cast rfl), k5R5_ok.1, k5R5_ok.2⟩
    · omega
    · omega
    · exact ⟨fun k => k8R5List.get (k.cast rfl), k8R5_ok.1, k8R5_ok.2⟩
  · set q := m / 3
    have hq3 : 3 ≤ q := by omega
    have hmq : m = 3 * q + 2 := by omega
    obtain ⟨f, hdiag, hrow, hcol⟩ := exists_idempotent_latin hq3
    have hcnt : 3 * q * (q - 1) + ((q - 1) * 6 + 5) = m * (m - 1) / 3 - 1 := by
      have h1 : m * (m - 1) = 3 * (3 * q * (q - 1) + ((q - 1) * 6 + 5) + 1) + 2 := by
        rw [hmq]
        zify [show 1 ≤ q by omega, show 1 ≤ 3 * q + 2 by omega]
        ring
      omega
    let enc : Fin q × Fin 3 → Fin m := fun p => ⟨2 + 3 * p.1.val + p.2.val, by
      have := p.1.isLt; have := p.2.isLt; omega⟩
    let enc5 (x : Fin q) (c : Fin 5) : Fin m :=
      if h : c.val < 2 then ⟨c.val, by omega⟩
      else enc (x, ⟨c.val - 2, by have := c.isLt; omega⟩)
    have henc : Function.Injective enc := by
      rintro ⟨x1, i1⟩ ⟨x2, i2⟩ h
      have hv : 2 + 3 * x1.val + i1.val = 2 + 3 * x2.val + i2.val := congrArg Fin.val h
      have := i1.isLt; have := i2.isLt
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    have henc5 (x : Fin q) : Function.Injective (enc5 x) := by
      intro a b h
      have hv := congrArg Fin.val h
      have := a.isLt; have := b.isLt
      by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2
      · simp only [enc5, dif_pos ha, dif_pos hb] at hv; exact Fin.ext hv
      · simp only [enc5, dif_pos ha, dif_neg hb, enc] at hv; omega
      · simp only [enc5, dif_neg ha, dif_pos hb, enc] at hv; omega
      · simp only [enc5, dif_neg ha, dif_neg hb, enc] at hv; exact Fin.ext (by omega)
    let eIdx : Fin (3 * q * (q - 1)) ⊕ ((Fin (q - 1) × Fin 6) ⊕ Fin 5) ≃
        Fin (m * (m - 1) / 3 - 1) :=
      ((Equiv.refl _).sumCongr ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv)).trans
        (finSumFinEquiv.trans (finCongr hcnt))
    let T0 : Fin (3 * q * (q - 1)) ⊕ ((Fin (q - 1) × Fin 6) ⊕ Fin 5) → Fin m × Fin m × Fin m
      | .inl idx =>
          let t := crossTriples f idx
          (enc t.1, enc t.2.1, enc t.2.2)
      | .inr (.inl (x', k)) =>
          let x : Fin q := ⟨x'.val + 1, by have := x'.isLt; omega⟩
          let t := k5K2List.get (k.cast rfl)
          (enc5 x t.1, enc5 x t.2.1, enc5 x t.2.2)
      | .inr (.inr k) =>
          let x0 : Fin q := ⟨0, by omega⟩
          let t := k5R5List.get (k.cast rfl)
          (enc5 x0 t.1, enc5 x0 t.2.1, enc5 x0 t.2.2)
    refine ⟨fun k => T0 (eIdx.symm k), ?_, ?_⟩
    · intro k
      dsimp only
      generalize eIdx.symm k = z
      rcases z with idx | ⟨x', j⟩ | j
      · have hv := crossTriples_valid (by omega) f idx
        exact ⟨fun h => hv.1 (henc h), fun h => hv.2.1 (henc h), fun h => hv.2.2 (henc h)⟩
      · have hv := k5K2_ok.1 j
        let x : Fin q := ⟨x'.val + 1, by have := x'.isLt; omega⟩
        exact ⟨fun h => hv.1 (henc5 x h), fun h => hv.2.1 (henc5 x h), fun h => hv.2.2 (henc5 x h)⟩
      · have hv := k5R5_ok.1 j
        let x0 : Fin q := ⟨0, by omega⟩
        exact ⟨fun h => hv.1 (henc5 x0 h), fun h => hv.2.1 (henc5 x0 h), fun h => hv.2.2 (henc5 x0 h)⟩
    · intro u v huv hnotR5
      let x0 : Fin q := ⟨0, by omega⟩
      have henc5_zero (c : Fin 5) : (enc5 x0 c).val = c.val := by
        by_cases hc : c.val < 2
        · simp only [enc5, dif_pos hc]
        · simp only [enc5, dif_neg hc, enc, x0]; omega
      by_cases hboth5 : u.val < 5 ∧ v.val < 5
      · let c1 : Fin 5 := ⟨u.val, hboth5.1⟩
        let c2 : Fin 5 := ⟨v.val, hboth5.2⟩
        have hcne : c1 ≠ c2 := fun h => huv (Fin.ext (by simpa [c1, c2] using congrArg Fin.val h))
        obtain ⟨k, hk⟩ := k5R5_ok.2 c1 c2 hcne hnotR5
        refine ⟨eIdx (.inr (.inr k)), ?_⟩
        have hu5 : enc5 x0 c1 = u := Fin.ext (by rw [henc5_zero])
        have hv5 : enc5 x0 c2 = v := Fin.ext (by rw [henc5_zero])
        simp only [Equiv.symm_apply_apply, T0, coversEdge]
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
        · right; left; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
        · right; right; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
      · by_cases hu2 : u.val < 2
        · have hv5 : 5 ≤ v.val := by omega
          let x : Fin q := ⟨(v.val - 2) / 3, by have := v.isLt; omega⟩
          have hxpos : 1 ≤ x.val := by dsimp only [x]; omega
          let x' : Fin (q - 1) := ⟨x.val - 1, by have := x.isLt; omega⟩
          have hx_eq : (⟨x'.val + 1, by have := x'.isLt; omega⟩ : Fin q) = x :=
            Fin.ext (by dsimp only [x']; omega)
          let c1 : Fin 5 := ⟨u.val, by omega⟩
          let c2 : Fin 5 := ⟨2 + (v.val - 2) % 3, by omega⟩
          have hcne : c1 ≠ c2 := by intro h; have := congrArg Fin.val h; dsimp only [c1, c2] at this; omega
          have hnot01 : ¬ ((c1 = 0 ∧ c2 = 1) ∨ (c1 = 1 ∧ c2 = 0)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩) <;> { have := congrArg Fin.val h; dsimp only [c2] at this; omega }
          obtain ⟨k, hk⟩ := k5K2_ok.2 c1 c2 hcne hnot01
          refine ⟨eIdx (.inr (.inl (x', k))), ?_⟩
          have hu5 : enc5 x c1 = u := Fin.ext (by simp only [enc5, c1, dif_pos hu2])
          have hv5 : enc5 x c2 = v := Fin.ext (by
            have hge2 : ¬ c2.val < 2 := by dsimp only [c2]; omega
            simp only [enc5, dif_neg hge2, enc, x, c2]
            omega)
          simp only [Equiv.symm_apply_apply, T0, hx_eq, coversEdge]
          rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
          · right; left; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
          · right; right; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
        · by_cases hv2 : v.val < 2
          · have hu5 : 5 ≤ u.val := by omega
            let x : Fin q := ⟨(u.val - 2) / 3, by have := u.isLt; omega⟩
            have hxpos : 1 ≤ x.val := by dsimp only [x]; omega
            let x' : Fin (q - 1) := ⟨x.val - 1, by have := x.isLt; omega⟩
            have hx_eq : (⟨x'.val + 1, by have := x'.isLt; omega⟩ : Fin q) = x :=
              Fin.ext (by dsimp only [x']; omega)
            let c1 : Fin 5 := ⟨2 + (u.val - 2) % 3, by omega⟩
            let c2 : Fin 5 := ⟨v.val, by omega⟩
            have hcne : c1 ≠ c2 := by intro h; have := congrArg Fin.val h; dsimp only [c1, c2] at this; omega
            have hnot01 : ¬ ((c1 = 0 ∧ c2 = 1) ∨ (c1 = 1 ∧ c2 = 0)) := by
              rintro (⟨h, _⟩ | ⟨h, _⟩) <;> { have := congrArg Fin.val h; dsimp only [c1] at this; omega }
            obtain ⟨k, hk⟩ := k5K2_ok.2 c1 c2 hcne hnot01
            refine ⟨eIdx (.inr (.inl (x', k))), ?_⟩
            have hu5 : enc5 x c1 = u := Fin.ext (by
              have hge2 : ¬ c1.val < 2 := by dsimp only [c1]; omega
              simp only [enc5, dif_neg hge2, enc, x, c1]
              omega)
            have hv5 : enc5 x c2 = v := Fin.ext (by simp only [enc5, c2, dif_pos hv2])
            simp only [Equiv.symm_apply_apply, T0, hx_eq, coversEdge]
            rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
            · right; left; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
            · right; right; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
          · let pu : Fin q × Fin 3 :=
              (⟨(u.val - 2) / 3, by have := u.isLt; omega⟩, ⟨(u.val - 2) % 3, Nat.mod_lt _ (by decide)⟩)
            let pv : Fin q × Fin 3 :=
              (⟨(v.val - 2) / 3, by have := v.isLt; omega⟩, ⟨(v.val - 2) % 3, Nat.mod_lt _ (by decide)⟩)
            have hpu : enc pu = u := Fin.ext (by dsimp only [enc, pu]; omega)
            have hpv : enc pv = v := Fin.ext (by dsimp only [enc, pv]; omega)
            by_cases hsame : pu.1 = pv.1
            · have hxpos : 1 ≤ pu.1.val := by
                by_contra h0
                have hpu0 : pu.1.val = 0 := by omega
                have hpv0 : pv.1.val = 0 := by rw [← hsame]; exact hpu0
                apply hboth5
                have : u.val < 5 := by dsimp only [pu] at hpu0; omega
                have : v.val < 5 := by dsimp only [pv] at hpv0; omega
                exact ⟨‹_›, ‹_›⟩
              let x' : Fin (q - 1) := ⟨pu.1.val - 1, by have := pu.1.isLt; omega⟩
              have hx_eq : (⟨x'.val + 1, by have := x'.isLt; omega⟩ : Fin q) = pu.1 :=
                Fin.ext (by dsimp only [x']; omega)
              let c1 : Fin 5 := ⟨2 + pu.2.val, by have := pu.2.isLt; omega⟩
              let c2 : Fin 5 := ⟨2 + pv.2.val, by have := pv.2.isLt; omega⟩
              have hcne : c1 ≠ c2 := by
                intro h
                apply huv
                rw [← hpu, ← hpv]
                congr 1
                have hv := congrArg Fin.val h
                dsimp only [c1, c2] at hv
                exact Prod.ext hsame (Fin.ext (by omega))
              have hnot01 : ¬ ((c1 = 0 ∧ c2 = 1) ∨ (c1 = 1 ∧ c2 = 0)) := by
                rintro (⟨h, _⟩ | ⟨h, _⟩) <;> { have := congrArg Fin.val h; dsimp only [c1] at this; omega }
              obtain ⟨k, hk⟩ := k5K2_ok.2 c1 c2 hcne hnot01
              refine ⟨eIdx (.inr (.inl (x', k))), ?_⟩
              have hu5 : enc5 pu.1 c1 = u := by
                rw [← hpu]; ext
                have hge2 : ¬ c1.val < 2 := by dsimp only [c1]; omega
                simp only [enc5, dif_neg hge2, enc, c1]
                omega
              have hv5 : enc5 pu.1 c2 = v := by
                rw [← hpv]; ext
                have hge2 : ¬ c2.val < 2 := by dsimp only [c2]; omega
                simp only [enc5, dif_neg hge2, enc, c2, hsame]
                omega
              simp only [Equiv.symm_apply_apply, T0, hx_eq, coversEdge]
              rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
              · right; left; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
              · right; right; exact ⟨by rw [← hu5, h1], by rw [← hv5, h2]⟩
            · obtain ⟨idx, hidx⟩ := crossTriples_covers (by omega) f hdiag hrow hcol pu pv hsame
              refine ⟨eIdx (.inl idx), ?_⟩
              simp only [Equiv.symm_apply_apply, T0, coversEdge]
              rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨by rw [← hpu, h1], by rw [← hpv, h2]⟩
              · right; left; exact ⟨by rw [← hpu, h1], by rw [← hpv, h2]⟩
              · right; right; exact ⟨by rw [← hpu, h1], by rw [← hpv, h2]⟩

end CoreDecomposition

section ThreeSliceElimination

private lemma core_normal_form {m d e : ℕ}
    (U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (hdiag : ∀ s : Fin m, U (.inl s) (.inl s) = 0 ∧ V (.inl s) (.inl s) = 0 ∧ W (.inl s) (.inl s) = 0)
    (hrow : ∀ (s : Fin m) (j : Fin m ⊕ Fin e),
      U (.inl s) j + (s.val : ℂ) * V (.inl s) j + (s.val : ℂ) ^ 2 * W (.inl s) j = 0)
    (hcol : ∀ (t : Fin m) (i : Fin m ⊕ Fin d),
      U i (.inl t) + (t.val : ℂ) * V i (.inl t) + (t.val : ℂ) ^ 2 * W i (.inl t) = 0) :
    let E (s t : Fin m) := W (.inl s) (.inl t)
    (∀ s, E s s = 0) ∧
    (∀ s t, U (.inl s) (.inl t) = (s.val : ℂ) * (t.val : ℂ) * E s t ∧
            V (.inl s) (.inl t) = -((s.val : ℂ) + (t.val : ℂ)) * E s t ∧
            W (.inl s) (.inl t) = E s t) := by
  intro E
  refine ⟨fun s => (hdiag s).2.2, fun s t => ?_⟩
  by_cases hst : s = t
  · subst hst
    simp [E, (hdiag s).1, (hdiag s).2.1, (hdiag s).2.2]
  · have hne : (s.val : ℂ) - (t.val : ℂ) ≠ 0 := by
      intro h
      apply hst
      apply Fin.ext
      exact Nat.cast_injective (sub_eq_zero.mp h)
    have hr := hrow s (.inl t)
    have hc := hcol t (.inl s)
    have hdiff : ((s.val : ℂ) - (t.val : ℂ)) *
        (V (.inl s) (.inl t) + ((s.val : ℂ) + (t.val : ℂ)) * E s t) = 0 := by
      dsimp only [E]
      linear_combination hr - hc
    have hV : V (.inl s) (.inl t) = -((s.val : ℂ) + (t.val : ℂ)) * E s t := by
      have h0 := (mul_eq_zero.mp hdiff).resolve_left hne
      linear_combination h0
    have hU : U (.inl s) (.inl t) = (s.val : ℂ) * (t.val : ℂ) * E s t := by
      dsimp only [E] at hV ⊢
      linear_combination hr - (s.val : ℂ) * hV
    exact ⟨hU, hV, rfl⟩

private def pureCoreX {m d : ℕ} (f : Fin m → ℂ) : Fin m ⊕ Fin d → ℂ := Sum.elim f 0
private def pureCoreY {m e : ℕ} (g : Fin m → ℂ) : Fin m ⊕ Fin e → ℂ := Sum.elim g 0

private lemma pureCore_sum {m d e : ℕ} (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (f g : Fin m → ℂ) :
    (∑ i, ∑ j, pureCoreX (d := d) f i * pureCoreY (e := e) g j * M i j) =
      ∑ s : Fin m, ∑ t : Fin m, f s * g t * M (.inl s) (.inl t) := by
  classical
  simp [pureCoreX, pureCoreY, Fintype.sum_sum_type]

private def tripleX {m d : ℕ} (t : Fin m × Fin m × Fin m) : Fin m ⊕ Fin d → ℂ :=
  pureCoreX (fun i => if i = t.1 ∨ i = t.2.1 then 1 else 0)

private def tripleY {m e : ℕ} (t : Fin m × Fin m × Fin m) : Fin m ⊕ Fin e → ℂ :=
  pureCoreY (fun j => if j = t.2.1 ∨ j = t.2.2 then 1 else 0)

private lemma triple_kills {m d e : ℕ}
    (U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (E : Fin m → Fin m → ℂ)
    (hEdiag : ∀ s, E s s = 0)
    (hE : ∀ s t, U (.inl s) (.inl t) = (s.val : ℂ) * (t.val : ℂ) * E s t ∧
                 V (.inl s) (.inl t) = -((s.val : ℂ) + (t.val : ℂ)) * E s t ∧
                 W (.inl s) (.inl t) = E s t)
    (t : Fin m × Fin m × Fin m) (ht : validTriple t)
    (hU : (∑ i, ∑ j, tripleX (d := d) t i * tripleY (e := e) t j * U i j) = 0)
    (hV : (∑ i, ∑ j, tripleX (d := d) t i * tripleY (e := e) t j * V i j) = 0)
    (hW : (∑ i, ∑ j, tripleX (d := d) t i * tripleY (e := e) t j * W i j) = 0) :
    E t.1 t.2.1 = 0 ∧ E t.2.1 t.2.2 = 0 ∧ E t.1 t.2.2 = 0 := by
  classical
  rcases t with ⟨a, b, c⟩
  obtain ⟨hab, hbc, hac⟩ := ht
  have evalM (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ) (hbb : M (.inl b) (.inl b) = 0) :
      (∑ i, ∑ j, tripleX (d := d) (a, b, c) i * tripleY (e := e) (a, b, c) j * M i j) =
        M (.inl a) (.inl b) + M (.inl a) (.inl c) + M (.inl b) (.inl c) := by
    rw [tripleX, tripleY, pureCore_sum]
    have hrow_eval (s : Fin m) :
        (∑ t : Fin m, (if s = a ∨ s = b then (1 : ℂ) else 0) *
          (if t = b ∨ t = c then 1 else 0) * M (.inl s) (.inl t)) =
          (if s = a ∨ s = b then (1 : ℂ) else 0) * (M (.inl s) (.inl b) + M (.inl s) (.inl c)) := by
      have hbc' : ∀ t : Fin m, (if t = b ∨ t = c then (1 : ℂ) else 0) =
          (if t = b then 1 else 0) + (if t = c then 1 else 0) := by
        intro t
        by_cases h1 : t = b
        · subst h1; simp [hbc]
        · by_cases h2 : t = c
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [mul_assoc, ← Finset.mul_sum, hbc', add_mul, Finset.sum_add_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp_rw [hrow_eval]
    have hab' : ∀ s : Fin m, (if s = a ∨ s = b then (1 : ℂ) else 0) =
        (if s = a then 1 else 0) + (if s = b then 1 else 0) := by
      intro s
      by_cases h1 : s = a
      · subst h1; simp [hab]
      · by_cases h2 : s = b
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hab', add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hbb, zero_add]
  have eU : (a.val : ℂ) * (b.val : ℂ) * E a b + (a.val : ℂ) * (c.val : ℂ) * E a c +
      (b.val : ℂ) * (c.val : ℂ) * E b c = 0 := by
    rw [evalM U (by rw [(hE b b).1, hEdiag b, mul_zero])] at hU
    simpa only [(hE a b).1, (hE a c).1, (hE b c).1] using hU
  have eV : -((a.val : ℂ) + (b.val : ℂ)) * E a b + -((a.val : ℂ) + (c.val : ℂ)) * E a c +
      -((b.val : ℂ) + (c.val : ℂ)) * E b c = 0 := by
    rw [evalM V (by rw [(hE b b).2.1, hEdiag b, mul_zero])] at hV
    simpa only [(hE a b).2.1, (hE a c).2.1, (hE b c).2.1] using hV
  have eW : E a b + E a c + E b c = 0 := by
    rw [evalM W (by rw [(hE b b).2.2, hEdiag b])] at hW
    simpa only [(hE a b).2.2, (hE a c).2.2, (hE b c).2.2] using hW
  have neC (x y : Fin m) (h : x ≠ y) : (x.val : ℂ) - (y.val : ℂ) ≠ 0 :=
    fun hz => h (Fin.ext (Nat.cast_injective (sub_eq_zero.mp hz)))
  have h1 : ((a.val : ℂ) - (c.val : ℂ)) * ((b.val : ℂ) - (c.val : ℂ)) * E a b = 0 := by
    linear_combination eU + (c.val : ℂ) * eV + (c.val : ℂ) ^ 2 * eW
  have h2 : ((a.val : ℂ) - (b.val : ℂ)) * ((c.val : ℂ) - (b.val : ℂ)) * E a c = 0 := by
    linear_combination eU + (b.val : ℂ) * eV + (b.val : ℂ) ^ 2 * eW
  have h3 : ((b.val : ℂ) - (a.val : ℂ)) * ((c.val : ℂ) - (a.val : ℂ)) * E b c = 0 := by
    linear_combination eU + (a.val : ℂ) * eV + (a.val : ℂ) ^ 2 * eW
  refine ⟨(mul_eq_zero.mp h1).resolve_left (mul_ne_zero (neC a c hac) (neC b c hbc)),
    (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (neC b a hab.symm) (neC c a hac.symm)),
    (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (neC a b hab) (neC c b hbc.symm))⟩

private def r5Pt0X {m d : ℕ} : Fin m ⊕ Fin d → ℂ :=
  pureCoreX (fun s => if s.val = 2 ∨ s.val = 3 ∨ s.val = 4 then 1 else 0)

private def r5Pt0Y {m e : ℕ} : Fin m ⊕ Fin e → ℂ :=
  pureCoreY (fun t => if t.val = 0 ∨ t.val = 1 ∨ t.val = 3 then 1 else 0)

private lemma r5_sum_pt0 {m d e : ℕ} (hm : 5 ≤ m)
    (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (houtside : ∀ s t : Fin m, ¬ isR5 s.val t.val → M (.inl s) (.inl t) = 0) :
    (∑ i, ∑ j, r5Pt0X (d := d) i * r5Pt0Y (e := e) j * M i j) =
      M (.inl ⟨2, by omega⟩) (.inl ⟨3, by omega⟩) +
      M (.inl ⟨3, by omega⟩) (.inl ⟨1, by omega⟩) +
      M (.inl ⟨4, by omega⟩) (.inl ⟨0, by omega⟩) := by
  classical
  rw [r5Pt0X, r5Pt0Y, pureCore_sum]
  let p2 : Fin m := ⟨2, by omega⟩
  let p3 : Fin m := ⟨3, by omega⟩
  let p4 : Fin m := ⟨4, by omega⟩
  let p0 : Fin m := ⟨0, by omega⟩
  let p1 : Fin m := ⟨1, by omega⟩
  have hterm (s t : Fin m) :
      (if s.val = 2 ∨ s.val = 3 ∨ s.val = 4 then (1 : ℂ) else 0) *
      (if t.val = 0 ∨ t.val = 1 ∨ t.val = 3 then 1 else 0) * M (.inl s) (.inl t) =
      (if s = p2 then (if t = p3 then M (.inl p2) (.inl p3) else 0) else 0) +
      (if s = p3 then (if t = p1 then M (.inl p3) (.inl p1) else 0) else 0) +
      (if s = p4 then (if t = p0 then M (.inl p4) (.inl p0) else 0) else 0) := by
    by_cases h1 : s = p2 ∧ t = p3
    · rcases h1 with ⟨rfl, rfl⟩; simp [p2, p3, p4]
    · by_cases h2 : s = p3 ∧ t = p1
      · rcases h2 with ⟨rfl, rfl⟩; simp [p2, p3, p4, p1]
      · by_cases h3 : s = p4 ∧ t = p0
        · rcases h3 with ⟨rfl, rfl⟩; simp [p2, p3, p4, p0]
        · have h1' : (if s = p2 then (if t = p3 then M (.inl p2) (.inl p3) else 0) else 0) = 0 := by
            split_ifs with ha hb
            · exact (h1 ⟨ha, hb⟩).elim
            · rfl
            · rfl
          have h2' : (if s = p3 then (if t = p1 then M (.inl p3) (.inl p1) else 0) else 0) = 0 := by
            split_ifs with ha hb
            · exact (h2 ⟨ha, hb⟩).elim
            · rfl
            · rfl
          have h3' : (if s = p4 then (if t = p0 then M (.inl p4) (.inl p0) else 0) else 0) = 0 := by
            split_ifs with ha hb
            · exact (h3 ⟨ha, hb⟩).elim
            · rfl
            · rfl
          rw [h1', h2', h3', add_zero, add_zero]
          by_cases hr : isR5 s.val t.val
          · rcases hr with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
            · simp [hs]
            · exfalso; exact h1 ⟨Fin.ext hs, Fin.ext ht⟩
            · exfalso; exact h2 ⟨Fin.ext hs, Fin.ext ht⟩
            · simp [hs]
            · exfalso; exact h3 ⟨Fin.ext hs, Fin.ext ht⟩
          · rw [houtside s t hr, mul_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']
  rfl

private lemma r5_pt0_kills {m d e : ℕ} (hm : 5 ≤ m)
    (U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (E : Fin m → Fin m → ℂ)
    (hE : ∀ s t, U (.inl s) (.inl t) = (s.val : ℂ) * (t.val : ℂ) * E s t ∧
                 V (.inl s) (.inl t) = -((s.val : ℂ) + (t.val : ℂ)) * E s t ∧
                 W (.inl s) (.inl t) = E s t)
    (houtside : ∀ s t : Fin m, ¬ isR5 s.val t.val → E s t = 0)
    (hU : (∑ i, ∑ j, r5Pt0X (d := d) i * r5Pt0Y (e := e) j * U i j) = 0)
    (hV : (∑ i, ∑ j, r5Pt0X (d := d) i * r5Pt0Y (e := e) j * V i j) = 0)
    (hW : (∑ i, ∑ j, r5Pt0X (d := d) i * r5Pt0Y (e := e) j * W i j) = 0) :
    E ⟨2, by omega⟩ ⟨3, by omega⟩ = 0 ∧
    E ⟨3, by omega⟩ ⟨1, by omega⟩ = 0 ∧
    E ⟨4, by omega⟩ ⟨0, by omega⟩ = 0 := by
  have hUout (s t : Fin m) (h : ¬ isR5 s.val t.val) : U (.inl s) (.inl t) = 0 := by
    rw [(hE s t).1, houtside s t h, mul_zero]
  have hVout (s t : Fin m) (h : ¬ isR5 s.val t.val) : V (.inl s) (.inl t) = 0 := by
    rw [(hE s t).2.1, houtside s t h, mul_zero]
  have hWout (s t : Fin m) (h : ¬ isR5 s.val t.val) : W (.inl s) (.inl t) = 0 := by
    rw [(hE s t).2.2, houtside s t h]
  rw [r5_sum_pt0 hm U hUout] at hU
  rw [r5_sum_pt0 hm V hVout] at hV
  rw [r5_sum_pt0 hm W hWout] at hW
  set e23 := E ⟨2, by omega⟩ ⟨3, by omega⟩
  set e31 := E ⟨3, by omega⟩ ⟨1, by omega⟩
  set e40 := E ⟨4, by omega⟩ ⟨0, by omega⟩
  have eU : 6 * e23 + 3 * e31 = 0 := by
    rw [(hE _ _).1, (hE _ _).1, (hE _ _).1] at hU
    push_cast at hU
    linear_combination hU
  have eV : -5 * e23 - 4 * e31 - 4 * e40 = 0 := by
    rw [(hE _ _).2.1, (hE _ _).2.1, (hE _ _).2.1] at hV
    push_cast at hV
    linear_combination hV
  have eW : e23 + e31 + e40 = 0 := by
    rw [(hE _ _).2.2, (hE _ _).2.2, (hE _ _).2.2] at hW
    exact hW
  have h23 : e23 = 0 := by linear_combination -eV - 4 * eW
  have h31 : e31 = 0 := by linear_combination (eU - 6 * h23) / 3
  have h40 : e40 = 0 := by linear_combination eW - h23 - h31
  exact ⟨h23, h31, h40⟩

private def r5CoupledX {m d : ℕ} (a b : ℂ) : Fin m ⊕ Fin d → ℂ :=
  Sum.elim (fun s => if s.val = 0 then a else if s.val = 1 then b else 0) 0

private def r5CoupledY {m e : ℕ} (c1 c2 dy z : ℂ) : Fin m ⊕ Fin e → ℂ :=
  Sum.elim (fun t => if t.val = 2 then c1 else if t.val = 4 then c2 else 0)
    (fun j => dy * z ^ j.val)

private lemma r5_sum_coupled {m d e : ℕ} (hm : 5 ≤ m)
    (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (hcore : ∀ s t : Fin m, ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4)) →
      M (.inl s) (.inl t) = 0)
    (a b c1 c2 dy z : ℂ) :
    (∑ i, ∑ j, r5CoupledX (d := d) a b i * r5CoupledY (e := e) c1 c2 dy z j * M i j) =
      a * c1 * M (.inl ⟨0, by omega⟩) (.inl ⟨2, by omega⟩) +
      b * c2 * M (.inl ⟨1, by omega⟩) (.inl ⟨4, by omega⟩) +
      a * dy * (∑ j : Fin e, z ^ j.val * M (.inl ⟨0, by omega⟩) (.inr j)) +
      b * dy * (∑ j : Fin e, z ^ j.val * M (.inl ⟨1, by omega⟩) (.inr j)) := by
  classical
  let p0 : Fin m := ⟨0, by omega⟩
  let p1 : Fin m := ⟨1, by omega⟩
  let p2 : Fin m := ⟨2, by omega⟩
  let p4 : Fin m := ⟨4, by omega⟩
  rw [Fintype.sum_sum_type]
  simp only [r5CoupledX, r5CoupledY, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  simp_rw [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ s : Fin m, ∑ t : Fin m,
      (if s.val = 0 then a else if s.val = 1 then b else 0) *
      (if t.val = 2 then c1 else if t.val = 4 then c2 else 0) * M (.inl s) (.inl t)) =
      a * c1 * M (.inl p0) (.inl p2) + b * c2 * M (.inl p1) (.inl p4) := by
    have hterm (s t : Fin m) :
        (if s.val = 0 then a else if s.val = 1 then b else 0) *
        (if t.val = 2 then c1 else if t.val = 4 then c2 else 0) * M (.inl s) (.inl t) =
        (if s = p0 then (if t = p2 then a * c1 * M (.inl p0) (.inl p2) else 0) else 0) +
        (if s = p1 then (if t = p4 then b * c2 * M (.inl p1) (.inl p4) else 0) else 0) := by
      by_cases h02 : s = p0 ∧ t = p2
      · rcases h02 with ⟨rfl, rfl⟩; simp [p0, p1, p2]
      · by_cases h14 : s = p1 ∧ t = p4
        · rcases h14 with ⟨rfl, rfl⟩; simp [p0, p1, p4]
        · have h02' : (if s = p0 then (if t = p2 then a * c1 * M (.inl p0) (.inl p2) else 0) else 0) = 0 := by
            split_ifs with ha hb
            · exact (h02 ⟨ha, hb⟩).elim
            · rfl
            · rfl
          have h14' : (if s = p1 then (if t = p4 then b * c2 * M (.inl p1) (.inl p4) else 0) else 0) = 0 := by
            split_ifs with ha hb
            · exact (h14 ⟨ha, hb⟩).elim
            · rfl
            · rfl
          rw [h02', h14', add_zero]
          have hnot : ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4)) := by
            rintro (⟨hs, ht⟩ | ⟨hs, ht⟩)
            · exact h02 ⟨Fin.ext hs, Fin.ext ht⟩
            · exact h14 ⟨Fin.ext hs, Fin.ext ht⟩
          rw [hcore s t hnot, mul_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have h2 : (∑ s : Fin m, ∑ j : Fin e,
      (if s.val = 0 then a else if s.val = 1 then b else 0) *
      (dy * z ^ j.val) * M (.inl s) (.inr j)) =
      a * dy * (∑ j : Fin e, z ^ j.val * M (.inl p0) (.inr j)) +
      b * dy * (∑ j : Fin e, z ^ j.val * M (.inl p1) (.inr j)) := by
    have hrow (s : Fin m) :
        (∑ j : Fin e, (if s.val = 0 then a else if s.val = 1 then b else 0) *
          (dy * z ^ j.val) * M (.inl s) (.inr j)) =
        (if s = p0 then a * dy * (∑ j : Fin e, z ^ j.val * M (.inl p0) (.inr j)) else 0) +
        (if s = p1 then b * dy * (∑ j : Fin e, z ^ j.val * M (.inl p1) (.inr j)) else 0) := by
      by_cases hs0 : s = p0
      · subst hs0
        simp only [p0, p1, ite_true, Fin.mk.injEq, zero_ne_one, ite_false, add_zero, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      · by_cases hs1 : s = p1
        · subst hs1
          simp only [p0, p1, Fin.mk.injEq, one_ne_zero, ite_false, ite_true, zero_add, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        · have hs0' : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
          have hs1' : s.val ≠ 1 := fun h => hs1 (Fin.ext h)
          simp [hs0, hs1, hs0', hs1']
    simp_rw [hrow, Finset.sum_add_distrib]
    simp
  rw [h1, h2]
  ring

private lemma r5_pure_pt1_kills {m d e : ℕ} (hm : 5 ≤ m)
    (U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (E : Fin m → Fin m → ℂ)
    (hE : ∀ s t, U (.inl s) (.inl t) = (s.val : ℂ) * (t.val : ℂ) * E s t ∧
                 V (.inl s) (.inl t) = -((s.val : ℂ) + (t.val : ℂ)) * E s t ∧
                 W (.inl s) (.inl t) = E s t)
    (hcore : ∀ s t : Fin m, ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4)) → E s t = 0)
    (hU : (∑ i, ∑ j, r5CoupledX (d := d) 1 1 i * r5CoupledY (e := e) 1 1 0 0 j * U i j) = 0)
    (hW : (∑ i, ∑ j, r5CoupledX (d := d) 1 1 i * r5CoupledY (e := e) 1 1 0 0 j * W i j) = 0) :
    E ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 ∧ E ⟨1, by omega⟩ ⟨4, by omega⟩ = 0 := by
  have hUc (s t : Fin m) (h : ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4))) :
      U (.inl s) (.inl t) = 0 := by rw [(hE s t).1, hcore s t h, mul_zero]
  have hWc (s t : Fin m) (h : ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4))) :
      W (.inl s) (.inl t) = 0 := by rw [(hE s t).2.2, hcore s t h]
  rw [r5_sum_coupled hm U hUc] at hU
  rw [r5_sum_coupled hm W hWc] at hW
  set e02 := E ⟨0, by omega⟩ ⟨2, by omega⟩
  set e14 := E ⟨1, by omega⟩ ⟨4, by omega⟩
  have eU : 4 * e14 = 0 := by
    rw [(hE _ _).1, (hE _ _).1] at hU
    push_cast at hU
    linear_combination hU
  have eW : e02 + e14 = 0 := by
    rw [(hE _ _).2.2, (hE _ _).2.2] at hW
    linear_combination hW
  have h14 : e14 = 0 := by linear_combination eU / 4
  have h02 : e02 = 0 := by linear_combination eW - h14
  exact ⟨h02, h14⟩

private lemma r5_coupled_pts_kill {m d e : ℕ} (hm : 5 ≤ m) (z : ℂ)
    (U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (E : Fin m → Fin m → ℂ)
    (hE : ∀ s t, U (.inl s) (.inl t) = (s.val : ℂ) * (t.val : ℂ) * E s t ∧
                 V (.inl s) (.inl t) = -((s.val : ℂ) + (t.val : ℂ)) * E s t ∧
                 W (.inl s) (.inl t) = E s t)
    (hrow : ∀ (s : Fin m) (j : Fin e),
      U (.inl s) (.inr j) + (s.val : ℂ) * V (.inl s) (.inr j) +
        (s.val : ℂ) ^ 2 * W (.inl s) (.inr j) = 0)
    (hcore : ∀ s t : Fin m, ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4)) → E s t = 0)
    (hU1 : (∑ i, ∑ j, r5CoupledX (d := d) 1 1 i * r5CoupledY (e := e) 1 1 1 z j * U i j) = 0)
    (hV1 : (∑ i, ∑ j, r5CoupledX (d := d) 1 1 i * r5CoupledY (e := e) 1 1 1 z j * V i j) = 0)
    (hW1 : (∑ i, ∑ j, r5CoupledX (d := d) 1 1 i * r5CoupledY (e := e) 1 1 1 z j * W i j) = 0)
    (hU2 : (∑ i, ∑ j, r5CoupledX (d := d) 1 2 i * r5CoupledY (e := e) 2 3 1 z j * U i j) = 0)
    (hV2 : (∑ i, ∑ j, r5CoupledX (d := d) 1 2 i * r5CoupledY (e := e) 2 3 1 z j * V i j) = 0)
    (hW2 : (∑ i, ∑ j, r5CoupledX (d := d) 1 2 i * r5CoupledY (e := e) 2 3 1 z j * W i j) = 0) :
    E ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 ∧ E ⟨1, by omega⟩ ⟨4, by omega⟩ = 0 ∧
    (∑ j : Fin e, z ^ j.val * V (.inl ⟨0, by omega⟩) (.inr j)) = 0 ∧
    (∑ j : Fin e, z ^ j.val * W (.inl ⟨0, by omega⟩) (.inr j)) = 0 ∧
    (∑ j : Fin e, z ^ j.val * V (.inl ⟨1, by omega⟩) (.inr j)) = 0 ∧
    (∑ j : Fin e, z ^ j.val * W (.inl ⟨1, by omega⟩) (.inr j)) = 0 := by
  have hUc (s t : Fin m) (h : ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4))) :
      U (.inl s) (.inl t) = 0 := by rw [(hE s t).1, hcore s t h, mul_zero]
  have hVc (s t : Fin m) (h : ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4))) :
      V (.inl s) (.inl t) = 0 := by rw [(hE s t).2.1, hcore s t h, mul_zero]
  have hWc (s t : Fin m) (h : ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4))) :
      W (.inl s) (.inl t) = 0 := by rw [(hE s t).2.2, hcore s t h]
  rw [r5_sum_coupled hm U hUc] at hU1 hU2
  rw [r5_sum_coupled hm V hVc] at hV1 hV2
  rw [r5_sum_coupled hm W hWc] at hW1 hW2
  let p0 : Fin m := ⟨0, by omega⟩
  let p1 : Fin m := ⟨1, by omega⟩
  set e02 := E p0 ⟨2, by omega⟩
  set e14 := E p1 ⟨4, by omega⟩
  set v0 := ∑ j : Fin e, z ^ j.val * V (.inl p0) (.inr j)
  set w0 := ∑ j : Fin e, z ^ j.val * W (.inl p0) (.inr j)
  set v1 := ∑ j : Fin e, z ^ j.val * V (.inl p1) (.inr j)
  set w1 := ∑ j : Fin e, z ^ j.val * W (.inl p1) (.inr j)
  have hu0 : (∑ j : Fin e, z ^ j.val * U (.inl p0) (.inr j)) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    have h := hrow p0 j
    have : U (.inl p0) (.inr j) = 0 := by simp [p0] at h; exact h
    rw [this, mul_zero]
  have hu1 : (∑ j : Fin e, z ^ j.val * U (.inl p1) (.inr j)) = -(v1 + w1) := by
    have hterm (j : Fin e) : z ^ j.val * U (.inl p1) (.inr j) =
        -(z ^ j.val * V (.inl p1) (.inr j) + z ^ j.val * W (.inl p1) (.inr j)) := by
      have h := hrow p1 j
      simp [p1] at h
      linear_combination z ^ j.val * h
    simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rfl
  have eqU1 : 4 * e14 - v1 - w1 = 0 := by
    rw [(hE _ _).1, (hE _ _).1, hu0, hu1] at hU1
    push_cast at hU1
    linear_combination hU1
  have eqU2 : 24 * e14 - 2 * v1 - 2 * w1 = 0 := by
    rw [(hE _ _).1, (hE _ _).1, hu0, hu1] at hU2
    push_cast at hU2
    linear_combination hU2
  have eqV1 : -2 * e02 - 5 * e14 + v0 + v1 = 0 := by
    rw [(hE _ _).2.1, (hE _ _).2.1] at hV1
    push_cast at hV1
    linear_combination hV1
  have eqV2 : -4 * e02 - 30 * e14 + v0 + 2 * v1 = 0 := by
    rw [(hE _ _).2.1, (hE _ _).2.1] at hV2
    push_cast at hV2
    linear_combination hV2
  have eqW1 : e02 + e14 + w0 + w1 = 0 := by
    rw [(hE _ _).2.2, (hE _ _).2.2] at hW1
    linear_combination hW1
  have eqW2 : 2 * e02 + 6 * e14 + w0 + 2 * w1 = 0 := by
    rw [(hE _ _).2.2, (hE _ _).2.2] at hW2
    linear_combination hW2
  have he14 : e14 = 0 := by linear_combination (eqU2 - 2 * eqU1) / 16
  have hvw1 : v1 + w1 = 0 := by linear_combination -eqU1 + 4 * he14
  have he02 : e02 = 0 := by linear_combination -(eqV2 - eqV1) - (eqW2 - eqW1) + hvw1 - 20 * he14
  have hv1 : v1 = 0 := by linear_combination (eqV2 - eqV1) + 2 * he02 + 25 * he14
  have hw1 : w1 = 0 := by linear_combination hvw1 - hv1
  have hv0 : v0 = 0 := by linear_combination eqV1 + 2 * he02 + 5 * he14 - hv1
  have hw0 : w0 = 0 := by linear_combination eqW1 - he02 - he14 - hw1
  exact ⟨he02, he14, hv0, hw0, hv1, hw1⟩

private def slotEval {m d e : ℕ} (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (z : ℂ) (q : (Fin e ⊕ Fin d) × Fin m) : ℂ :=
  q.1.elim
    (fun _ => ∑ j : Fin e, z ^ j.val * M (.inl q.2) (.inr j))
    (fun _ => ∑ i : Fin d, z ^ i.val * M (.inr i) (.inl q.2))

private lemma slotEval_U_rel {m d e : ℕ}
    (U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (hrow : ∀ (s : Fin m) (j : Fin e),
      U (.inl s) (.inr j) + (s.val : ℂ) * V (.inl s) (.inr j) +
        (s.val : ℂ) ^ 2 * W (.inl s) (.inr j) = 0)
    (hcol : ∀ (t : Fin m) (i : Fin d),
      U (.inr i) (.inl t) + (t.val : ℂ) * V (.inr i) (.inl t) +
        (t.val : ℂ) ^ 2 * W (.inr i) (.inl t) = 0)
    (z : ℂ) (q : (Fin e ⊕ Fin d) × Fin m) :
    slotEval U z q = -((q.2.val : ℂ) * slotEval V z q + (q.2.val : ℂ) ^ 2 * slotEval W z q) := by
  rcases q with ⟨j | i, s⟩
  · simp only [slotEval, Sum.elim_inl, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    linear_combination z ^ k.val * hrow s k
  · simp only [slotEval, Sum.elim_inr, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    linear_combination z ^ k.val * hcol s k

private lemma one_slot_sample {m d e : ℕ} (z : ℂ) (q : (Fin e ⊕ Fin d) × Fin m) :
    ∃ x : Fin m ⊕ Fin d → ℂ, ∃ y : Fin m ⊕ Fin e → ℂ,
      ∀ M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ,
        (∀ i j, M (.inl i) (.inl j) = 0) → (∀ i j, M (.inr i) (.inr j) = 0) →
        (∑ i, ∑ j, x i * y j * M i j) = slotEval M z q := by
  classical
  rcases q with ⟨_ | _, s⟩
  · refine ⟨Sum.elim (fun i => if i = s then 1 else 0) 0,
      Sum.elim 0 (fun j => z ^ j.val), ?_⟩
    intro M hcore hbot
    rw [CriticalLastSlice.HigherPencil.sample_off_diagonal M hcore hbot]
    simp [slotEval]
  · refine ⟨Sum.elim 0 (fun i => z ^ i.val),
      Sum.elim (fun j => if j = s then 1 else 0) 0, ?_⟩
    intro M hcore hbot
    rw [CriticalLastSlice.HigherPencil.sample_off_diagonal M hcore hbot]
    simp [slotEval]

private lemma three_slot_kill {m d e : ℕ} (z : ℂ)
    (q1 q2 q3 : (Fin e ⊕ Fin d) × Fin m)
    (h12 : q1.2 ≠ q2.2) (h13 : q1.2 ≠ q3.2) (h23 : q2.2 ≠ q3.2) :
    ∃ x : Fin 2 → Fin m ⊕ Fin d → ℂ, ∃ y : Fin 2 → Fin m ⊕ Fin e → ℂ,
      ∀ U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ,
        (∀ i j, U (.inl i) (.inl j) = 0 ∧ V (.inl i) (.inl j) = 0 ∧ W (.inl i) (.inl j) = 0) →
        (∀ i j, U (.inr i) (.inr j) = 0 ∧ V (.inr i) (.inr j) = 0 ∧ W (.inr i) (.inr j) = 0) →
        (∀ (s : Fin m) (j : Fin e),
          U (.inl s) (.inr j) + (s.val : ℂ) * V (.inl s) (.inr j) +
            (s.val : ℂ) ^ 2 * W (.inl s) (.inr j) = 0) →
        (∀ (t : Fin m) (i : Fin d),
          U (.inr i) (.inl t) + (t.val : ℂ) * V (.inr i) (.inl t) +
            (t.val : ℂ) ^ 2 * W (.inr i) (.inl t) = 0) →
        (∀ k : Fin 2, (∑ i, ∑ j, x k i * y k j * U i j) = 0) →
        (∀ k : Fin 2, (∑ i, ∑ j, x k i * y k j * V i j) = 0) →
        (∀ k : Fin 2, (∑ i, ∑ j, x k i * y k j * W i j) = 0) →
        slotEval V z q1 = 0 ∧ slotEval W z q1 = 0 ∧
        slotEval V z q2 = 0 ∧ slotEval W z q2 = 0 ∧
        slotEval V z q3 = 0 ∧ slotEval W z q3 = 0 := by
  obtain ⟨x0, y0, h0⟩ := CriticalLastSlice.HigherPencil.two_slot_sample (m := m) (d := d) (e := e) z q1 q2
  obtain ⟨x1, y1, h1⟩ := CriticalLastSlice.HigherPencil.two_slot_sample (m := m) (d := d) (e := e) z q1 q3
  refine ⟨![x0, x1], ![y0, y1], ?_⟩
  intro U V W hcore hbot hrow hcol hU hV hW
  have u12 : slotEval U z q1 + slotEval U z q2 = 0 :=
    (h0 U (fun i j => (hcore i j).1) (fun i j => (hbot i j).1)).symm.trans (hU 0)
  have v12 : slotEval V z q1 + slotEval V z q2 = 0 :=
    (h0 V (fun i j => (hcore i j).2.1) (fun i j => (hbot i j).2.1)).symm.trans (hV 0)
  have w12 : slotEval W z q1 + slotEval W z q2 = 0 :=
    (h0 W (fun i j => (hcore i j).2.2) (fun i j => (hbot i j).2.2)).symm.trans (hW 0)
  have u13 : slotEval U z q1 + slotEval U z q3 = 0 :=
    (h1 U (fun i j => (hcore i j).1) (fun i j => (hbot i j).1)).symm.trans (hU 1)
  have v13 : slotEval V z q1 + slotEval V z q3 = 0 :=
    (h1 V (fun i j => (hcore i j).2.1) (fun i j => (hbot i j).2.1)).symm.trans (hV 1)
  have w13 : slotEval W z q1 + slotEval W z q3 = 0 :=
    (h1 W (fun i j => (hcore i j).2.2) (fun i j => (hbot i j).2.2)).symm.trans (hW 1)
  rw [slotEval_U_rel U V W hrow hcol z q1, slotEval_U_rel U V W hrow hcol z q2] at u12
  rw [slotEval_U_rel U V W hrow hcol z q1, slotEval_U_rel U V W hrow hcol z q3] at u13
  have neC (a b : Fin m) (h : a ≠ b) : (a.val : ℂ) - (b.val : ℂ) ≠ 0 :=
    fun hz => h (Fin.ext (Nat.cast_injective (sub_eq_zero.mp hz)))
  set l1 : ℂ := (q1.2.val : ℂ)
  set l2 : ℂ := (q2.2.val : ℂ)
  set l3 : ℂ := (q3.2.val : ℂ)
  have rel12 : (l2 - l1) * (slotEval V z q1 + (l1 + l2) * slotEval W z q1) = 0 := by
    linear_combination u12 + l2 * v12 + l2 ^ 2 * w12
  have rel13 : (l3 - l1) * (slotEval V z q1 + (l1 + l3) * slotEval W z q1) = 0 := by
    linear_combination u13 + l3 * v13 + l3 ^ 2 * w13
  have eq12 := (mul_eq_zero.mp rel12).resolve_left (neC q2.2 q1.2 h12.symm)
  have eq13 := (mul_eq_zero.mp rel13).resolve_left (neC q3.2 q1.2 h13.symm)
  have hdiff : (l2 - l3) * slotEval W z q1 = 0 := by linear_combination eq12 - eq13
  have hw1 : slotEval W z q1 = 0 := (mul_eq_zero.mp hdiff).resolve_left (neC q2.2 q3.2 h23)
  have hv1 : slotEval V z q1 = 0 := by linear_combination eq12 - (l1 + l2) * hw1
  have hv2 : slotEval V z q2 = 0 := by linear_combination v12 - hv1
  have hw2 : slotEval W z q2 = 0 := by linear_combination w12 - hw1
  have hv3 : slotEval V z q3 = 0 := by linear_combination v13 - hv1
  have hw3 : slotEval W z q3 = 0 := by linear_combination w13 - hw1
  exact ⟨hv1, hw1, hv2, hw2, hv3, hw3⟩

private lemma arms_zero_of_slots {m d e : ℕ}
    (U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
    (hrow : ∀ (s : Fin m) (j : Fin e),
      U (.inl s) (.inr j) + (s.val : ℂ) * V (.inl s) (.inr j) +
        (s.val : ℂ) ^ 2 * W (.inl s) (.inr j) = 0)
    (hcol : ∀ (t : Fin m) (i : Fin d),
      U (.inr i) (.inl t) + (t.val : ℂ) * V (.inr i) (.inl t) +
        (t.val : ℂ) ^ 2 * W (.inr i) (.inl t) = 0)
    (node : Fin m → Fin e ⊕ Fin d → ℂ)
    (hinj : ∀ s : Fin m, Function.Injective (node s))
    (hV : ∀ (s : Fin m) (q : Fin e ⊕ Fin d), slotEval V (node s q) (q, s) = 0)
    (hW : ∀ (s : Fin m) (q : Fin e ⊕ Fin d), slotEval W (node s q) (q, s) = 0) :
    (∀ (s : Fin m) (j : Fin e),
      U (.inl s) (.inr j) = 0 ∧ V (.inl s) (.inr j) = 0 ∧ W (.inl s) (.inr j) = 0) ∧
    (∀ (i : Fin d) (t : Fin m),
      U (.inr i) (.inl t) = 0 ∧ V (.inr i) (.inl t) = 0 ∧ W (.inr i) (.inl t) = 0) := by
  have hVrow (s : Fin m) : (fun j : Fin e => V (.inl s) (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun j : Fin e => node s (.inl j))
    · intro j1 j2 eq; exact Sum.inl.inj (hinj s eq)
    · exact fun j => hV s (.inl j)
  have hWrow (s : Fin m) : (fun j : Fin e => W (.inl s) (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun j : Fin e => node s (.inl j))
    · intro j1 j2 eq; exact Sum.inl.inj (hinj s eq)
    · exact fun j => hW s (.inl j)
  have hVcol (t : Fin m) : (fun i : Fin d => V (.inr i) (.inl t)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun i : Fin d => node t (.inr i))
    · intro i1 i2 eq; exact Sum.inr.inj (hinj t eq)
    · exact fun i => hV t (.inr i)
  have hWcol (t : Fin m) : (fun i : Fin d => W (.inr i) (.inl t)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun i : Fin d => node t (.inr i))
    · intro i1 i2 eq; exact Sum.inr.inj (hinj t eq)
    · exact fun i => hW t (.inr i)
  constructor
  · intro s j
    have hv : V (.inl s) (.inr j) = 0 := congrFun (hVrow s) j
    have hw : W (.inl s) (.inr j) = 0 := congrFun (hWrow s) j
    have hu : U (.inl s) (.inr j) = 0 := by
      have h := hrow s j; rw [hv, hw] at h; simpa using h
    exact ⟨hu, hv, hw⟩
  · intro i t
    have hv : V (.inr i) (.inl t) = 0 := congrFun (hVcol t) i
    have hw : W (.inr i) (.inl t) = 0 := congrFun (hWcol t) i
    have hu : U (.inr i) (.inl t) = 0 := by
      have h := hcol t i; rw [hv, hw] at h; simpa using h
    exact ⟨hu, hv, hw⟩

private lemma mod_three_distinct {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    k % m ≠ (k + 1) % m ∧ k % m ≠ (k + 2) % m ∧ (k + 1) % m ≠ (k + 2) % m := by
  have hlt1 : 1 < m := by omega
  have hlt2 : 2 < m := by omega
  have rlt := Nat.mod_lt k (by omega : 0 < m)
  have h1 : (k + 1) % m = if k % m + 1 < m then k % m + 1 else 0 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hlt1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show k % m + 1 = m by omega, Nat.mod_self]
  have h2 : (k + 2) % m = if k % m + 2 < m then k % m + 2 else k % m + 2 - m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hlt2]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hsub : k % m + 2 = (k % m + 2 - m) + m := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  split_ifs <;> omega

private lemma standard_arm_samples {m d e : ℕ} (hm : 3 ≤ m) :
    let N := e + d
    let t := m * N / 3
    let rem := m * N % 3
    ∃ x : (Fin t × Fin 2) ⊕ Fin rem → Fin m ⊕ Fin d → ℂ,
    ∃ y : (Fin t × Fin 2) ⊕ Fin rem → Fin m ⊕ Fin e → ℂ,
      ∀ U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ,
        (∀ i j, U (.inl i) (.inl j) = 0 ∧ V (.inl i) (.inl j) = 0 ∧ W (.inl i) (.inl j) = 0) →
        (∀ i j, U (.inr i) (.inr j) = 0 ∧ V (.inr i) (.inr j) = 0 ∧ W (.inr i) (.inr j) = 0) →
        (∀ (s : Fin m) (j : Fin e),
          U (.inl s) (.inr j) + (s.val : ℂ) * V (.inl s) (.inr j) +
            (s.val : ℂ) ^ 2 * W (.inl s) (.inr j) = 0) →
        (∀ (t' : Fin m) (i : Fin d),
          U (.inr i) (.inl t') + (t'.val : ℂ) * V (.inr i) (.inl t') +
            (t'.val : ℂ) ^ 2 * W (.inr i) (.inl t') = 0) →
        (∀ p, (∑ i, ∑ j, x p i * y p j * U i j) = 0) →
        (∀ p, (∑ i, ∑ j, x p i * y p j * V i j) = 0) →
        (∀ p, (∑ i, ∑ j, x p i * y p j * W i j) = 0) →
        U = 0 ∧ V = 0 ∧ W = 0 := by
  classical
  intro N t rem
  let slotOf (pos : Fin (N * m)) : (Fin e ⊕ Fin d) × Fin m :=
    let p := finProdFinEquiv.symm pos
    (finSumFinEquiv.symm p.1, p.2)
  have hslot_snd (pos : Fin (N * m)) : (slotOf pos).2.val = pos.val % m := by
    simp [slotOf, finProdFinEquiv]
  let posOf (s : Fin m) (q : Fin e ⊕ Fin d) : Fin (N * m) :=
    finProdFinEquiv (finSumFinEquiv q, s)
  have hslot_pos (s : Fin m) (q : Fin e ⊕ Fin d) : slotOf (posOf s q) = (q, s) := by
    dsimp only [slotOf, posOf]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hpos_val (s : Fin m) (q : Fin e ⊕ Fin d) :
      (posOf s q).val = s.val + m * (finSumFinEquiv q).val := by
    simp [posOf, finProdFinEquiv]
  let gPos (g : Fin t) (r : Fin 3) : Fin (N * m) := ⟨3 * g.val + r.val, by
    have := g.isLt; have := r.isLt; have hcm : N * m = m * N := mul_comm N m; omega⟩
  have hgroup_dist (g : Fin t) :
      (slotOf (gPos g 0)).2 ≠ (slotOf (gPos g 1)).2 ∧
      (slotOf (gPos g 0)).2 ≠ (slotOf (gPos g 2)).2 ∧
      (slotOf (gPos g 1)).2 ≠ (slotOf (gPos g 2)).2 := by
    have hd := mod_three_distinct hm (3 * g.val)
    refine ⟨fun h => hd.1 ?_, fun h => hd.2.1 ?_, fun h => hd.2.2 ?_⟩
    · have := congrArg Fin.val h; rw [hslot_snd, hslot_snd] at this; simpa [gPos] using this
    · have := congrArg Fin.val h; rw [hslot_snd, hslot_snd] at this; simpa [gPos] using this
    · have := congrArg Fin.val h; rw [hslot_snd, hslot_snd] at this; simpa [gPos] using this
  choose gx gy gkill using fun g : Fin t =>
    three_slot_kill (m := m) (d := d) (e := e) (g.val : ℂ)
      (slotOf (gPos g 0)) (slotOf (gPos g 1)) (slotOf (gPos g 2))
      (hgroup_dist g).1 (hgroup_dist g).2.1 (hgroup_dist g).2.2
  let rPos (r : Fin rem) : Fin (N * m) := ⟨3 * t + r.val, by
    have := r.isLt; have hcm : N * m = m * N := mul_comm N m; omega⟩
  choose rx ry rread using fun r : Fin rem =>
    one_slot_sample (m := m) (d := d) (e := e) ((t + r.val : ℕ) : ℂ) (slotOf (rPos r))
  refine ⟨Sum.elim (fun p => gx p.1 p.2) rx, Sum.elim (fun p => gy p.1 p.2) ry, ?_⟩
  intro U V W hcore hbot hrow hcol hU hV hW
  let nodeIdx (s : Fin m) (q : Fin e ⊕ Fin d) : ℕ :=
    let p := (posOf s q).val
    if p < 3 * t then p / 3 else t + (p - 3 * t)
  have hnode_inj (s : Fin m) : Function.Injective (fun q => (nodeIdx s q : ℂ)) := by
    intro q1 q2 heq
    have hnat : nodeIdx s q1 = nodeIdx s q2 := Nat.cast_injective heq
    apply finSumFinEquiv.injective
    apply Fin.ext
    have hp1 := hpos_val s q1
    have hp2 := hpos_val s q2
    set a1 := (finSumFinEquiv q1).val
    set a2 := (finSumFinEquiv q2).val
    dsimp only [nodeIdx] at hnat
    rw [hp1, hp2] at hnat
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hgap : s.val + m * a1 + 3 ≤ s.val + m * a2 := by
        have : m * a1 + m ≤ m * a2 := by
          calc m * a1 + m = m * (a1 + 1) := by ring
            _ ≤ m * a2 := Nat.mul_le_mul_left m hlt
        omega
      split_ifs at hnat <;> omega
    · have hgap : s.val + m * a2 + 3 ≤ s.val + m * a1 := by
        have : m * a2 + m ≤ m * a1 := by
          calc m * a2 + m = m * (a2 + 1) := by ring
            _ ≤ m * a1 := Nat.mul_le_mul_left m hlt
        omega
      split_ifs at hnat <;> omega
  have hslot_zero (s : Fin m) (q : Fin e ⊕ Fin d) :
      slotEval V (nodeIdx s q : ℂ) (q, s) = 0 ∧ slotEval W (nodeIdx s q : ℂ) (q, s) = 0 := by
    let p := posOf s q
    have hp_eq : posOf s q = p := rfl
    by_cases hp : p.val < 3 * t
    · let g : Fin t := ⟨p.val / 3, by omega⟩
      have hgk := gkill g U V W hcore hbot hrow hcol
        (fun k => hU (.inl (g, k))) (fun k => hV (.inl (g, k))) (fun k => hW (.inl (g, k)))
      have hni : nodeIdx s q = g.val := by dsimp only [nodeIdx]; rw [if_pos hp]
      rw [hni]
      have hmod3 : p.val % 3 = 0 ∨ p.val % 3 = 1 ∨ p.val % 3 = 2 := by omega
      rcases hmod3 with h0 | h1 | h2
      · have heq : gPos g 0 = p := Fin.ext (by simp [gPos, g]; omega)
        rw [← hslot_pos s q, hp_eq, ← heq]; exact ⟨hgk.1, hgk.2.1⟩
      · have heq : gPos g 1 = p := Fin.ext (by simp [gPos, g]; omega)
        rw [← hslot_pos s q, hp_eq, ← heq]; exact ⟨hgk.2.2.1, hgk.2.2.2.1⟩
      · have heq : gPos g 2 = p := Fin.ext (by simp [gPos, g]; omega)
        rw [← hslot_pos s q, hp_eq, ← heq]; exact ⟨hgk.2.2.2.2.1, hgk.2.2.2.2.2⟩
    · let r : Fin rem := ⟨p.val - 3 * t, by
        have := p.isLt; have hcm : N * m = m * N := mul_comm N m; omega⟩
      have hni : nodeIdx s q = t + r.val := by dsimp only [nodeIdx]; rw [if_neg hp]
      have heq : rPos r = p := Fin.ext (by simp [rPos, r]; omega)
      rw [hni, ← hslot_pos s q, hp_eq, ← heq]
      exact ⟨(rread r V (fun i j => (hcore i j).2.1) (fun i j => (hbot i j).2.1)).symm.trans (hV (.inr r)),
        (rread r W (fun i j => (hcore i j).2.2) (fun i j => (hbot i j).2.2)).symm.trans (hW (.inr r))⟩
  obtain ⟨hrows0, hcols0⟩ := arms_zero_of_slots U V W hrow hcol
    (fun s q => (nodeIdx s q : ℂ)) hnode_inj
    (fun s q => (hslot_zero s q).1) (fun s q => (hslot_zero s q).2)
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    rcases i with i | i <;> rcases j with j | j
    · exact (hcore i j).1
    · exact (hrows0 i j).1
    · exact (hcols0 i j).1
    · exact (hbot i j).1
  · funext i j
    rcases i with i | i <;> rcases j with j | j
    · exact (hcore i j).2.1
    · exact (hrows0 i j).2.1
    · exact (hcols0 i j).2.1
    · exact (hbot i j).2.1
  · funext i j
    rcases i with i | i <;> rcases j with j | j
    · exact (hcore i j).2.2
    · exact (hrows0 i j).2.2
    · exact (hcols0 i j).2.2
    · exact (hbot i j).2.2

private lemma shifted_arm_samples {m d e : ℕ} (hm : 5 ≤ m) (he : 1 ≤ e)
    (hmodm : m % 3 = 2) (hmodN : (e + d) % 3 = 1) :
    let N := e + d
    let t := m * N / 3
    ∃ x : Fin t × Fin 2 → Fin m ⊕ Fin d → ℂ,
    ∃ y : Fin t × Fin 2 → Fin m ⊕ Fin e → ℂ,
      ∀ U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ,
        (∀ i j, U (.inl i) (.inl j) = 0 ∧ V (.inl i) (.inl j) = 0 ∧ W (.inl i) (.inl j) = 0) →
        (∀ i j, U (.inr i) (.inr j) = 0 ∧ V (.inr i) (.inr j) = 0 ∧ W (.inr i) (.inr j) = 0) →
        (∀ (s : Fin m) (j : Fin e),
          U (.inl s) (.inr j) + (s.val : ℂ) * V (.inl s) (.inr j) +
            (s.val : ℂ) ^ 2 * W (.inl s) (.inr j) = 0) →
        (∀ (t' : Fin m) (i : Fin d),
          U (.inr i) (.inl t') + (t'.val : ℂ) * V (.inr i) (.inl t') +
            (t'.val : ℂ) ^ 2 * W (.inr i) (.inl t') = 0) →
        (∑ j : Fin e, (t : ℂ) ^ j.val * V (.inl ⟨0, by omega⟩) (.inr j)) = 0 →
        (∑ j : Fin e, (t : ℂ) ^ j.val * W (.inl ⟨0, by omega⟩) (.inr j)) = 0 →
        (∑ j : Fin e, (t : ℂ) ^ j.val * V (.inl ⟨1, by omega⟩) (.inr j)) = 0 →
        (∑ j : Fin e, (t : ℂ) ^ j.val * W (.inl ⟨1, by omega⟩) (.inr j)) = 0 →
        (∀ p, (∑ i, ∑ j, x p i * y p j * U i j) = 0) →
        (∀ p, (∑ i, ∑ j, x p i * y p j * V i j) = 0) →
        (∀ p, (∑ i, ∑ j, x p i * y p j * W i j) = 0) →
        U = 0 ∧ V = 0 ∧ W = 0 := by
  classical
  intro N t
  have hrem : m * N = 3 * t + 2 := by
    have : (m * N) % 3 = 2 := by rw [Nat.mul_mod, hmodm, hmodN]
    omega
  let slotOf (pos : Fin (N * m)) : (Fin e ⊕ Fin d) × Fin m :=
    let p := finProdFinEquiv.symm pos
    (finSumFinEquiv.symm p.1, p.2)
  have hslot_snd (pos : Fin (N * m)) : (slotOf pos).2.val = pos.val % m := by
    simp [slotOf, finProdFinEquiv]
  let posOf (s : Fin m) (q : Fin e ⊕ Fin d) : Fin (N * m) :=
    finProdFinEquiv (finSumFinEquiv q, s)
  have hslot_pos (s : Fin m) (q : Fin e ⊕ Fin d) : slotOf (posOf s q) = (q, s) := by
    dsimp only [slotOf, posOf]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hpos_val (s : Fin m) (q : Fin e ⊕ Fin d) :
      (posOf s q).val = s.val + m * (finSumFinEquiv q).val := by
    simp [posOf, finProdFinEquiv]
  let gPos (g : Fin t) (r : Fin 3) : Fin (N * m) := ⟨2 + 3 * g.val + r.val, by
    have := g.isLt; have := r.isLt; have hcm : N * m = m * N := mul_comm N m; omega⟩
  have hgroup_dist (g : Fin t) :
      (slotOf (gPos g 0)).2 ≠ (slotOf (gPos g 1)).2 ∧
      (slotOf (gPos g 0)).2 ≠ (slotOf (gPos g 2)).2 ∧
      (slotOf (gPos g 1)).2 ≠ (slotOf (gPos g 2)).2 := by
    have hd := mod_three_distinct (m := m) (by omega) (2 + 3 * g.val)
    refine ⟨fun h => hd.1 ?_, fun h => hd.2.1 ?_, fun h => hd.2.2 ?_⟩
    · have := congrArg Fin.val h; rw [hslot_snd, hslot_snd] at this; simpa [gPos] using this
    · have := congrArg Fin.val h; rw [hslot_snd, hslot_snd] at this; simpa [gPos] using this
    · have := congrArg Fin.val h; rw [hslot_snd, hslot_snd] at this; simpa [gPos] using this
  choose gx gy gkill using fun g : Fin t =>
    three_slot_kill (m := m) (d := d) (e := e) (g.val : ℂ)
      (slotOf (gPos g 0)) (slotOf (gPos g 1)) (slotOf (gPos g 2))
      (hgroup_dist g).1 (hgroup_dist g).2.1 (hgroup_dist g).2.2
  refine ⟨fun p => gx p.1 p.2, fun p => gy p.1 p.2, ?_⟩
  intro U V W hcore hbot hrow hcol hv0 hw0 hv1 hw1 hU hV hW
  let nodeIdx (s : Fin m) (q : Fin e ⊕ Fin d) : ℕ :=
    let p := (posOf s q).val
    if p < 2 then t else (p - 2) / 3
  have hnode_inj (s : Fin m) : Function.Injective (fun q => (nodeIdx s q : ℂ)) := by
    intro q1 q2 heq
    have hnat : nodeIdx s q1 = nodeIdx s q2 := Nat.cast_injective heq
    apply finSumFinEquiv.injective
    apply Fin.ext
    have hp1 := hpos_val s q1
    have hp2 := hpos_val s q2
    have hcm : N * m = m * N := mul_comm N m
    have hlt1 : s.val + m * (finSumFinEquiv q1).val < 3 * t + 2 := by
      have := (posOf s q1).isLt; rw [hp1, hcm, hrem] at this; exact this
    have hlt2 : s.val + m * (finSumFinEquiv q2).val < 3 * t + 2 := by
      have := (posOf s q2).isLt; rw [hp2, hcm, hrem] at this; exact this
    set a1 := (finSumFinEquiv q1).val
    set a2 := (finSumFinEquiv q2).val
    dsimp only [nodeIdx] at hnat
    rw [hp1, hp2] at hnat
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hgap : s.val + m * a1 + 5 ≤ s.val + m * a2 := by
        have : m * a1 + m ≤ m * a2 := by
          calc m * a1 + m = m * (a1 + 1) := by ring
            _ ≤ m * a2 := Nat.mul_le_mul_left m hlt
        omega
      split_ifs at hnat <;> omega
    · have hgap : s.val + m * a2 + 5 ≤ s.val + m * a1 := by
        have : m * a2 + m ≤ m * a1 := by
          calc m * a2 + m = m * (a2 + 1) := by ring
            _ ≤ m * a1 := Nat.mul_le_mul_left m hlt
        omega
      split_ifs at hnat <;> omega
  have hslot_zero (s : Fin m) (q : Fin e ⊕ Fin d) :
      slotEval V (nodeIdx s q : ℂ) (q, s) = 0 ∧ slotEval W (nodeIdx s q : ℂ) (q, s) = 0 := by
    let p := posOf s q
    have hp_eq : posOf s q = p := rfl
    by_cases hp : p.val < 2
    · have hni : nodeIdx s q = t := by dsimp only [nodeIdx]; rw [if_pos hp]
      rw [hni]
      have hq0 : (finSumFinEquiv q).val = 0 := by
        have := hpos_val s q
        by_contra hnz
        have : 1 ≤ (finSumFinEquiv q).val := by omega
        have : m ≤ m * (finSumFinEquiv q).val := by nlinarith
        omega
      have hqinl : q = .inl ⟨0, he⟩ := by
        apply finSumFinEquiv.injective
        apply Fin.ext
        simpa [finSumFinEquiv] using hq0
      have hs2 : s.val = 0 ∨ s.val = 1 := by
        have := hpos_val s q; rw [hq0] at this; omega
      rw [hqinl]
      rcases hs2 with hs0 | hs1
      · have hs : s = ⟨0, by omega⟩ := Fin.ext hs0
        rw [hs]; exact ⟨hv0, hw0⟩
      · have hs : s = ⟨1, by omega⟩ := Fin.ext hs1
        rw [hs]; exact ⟨hv1, hw1⟩
    · let g : Fin t := ⟨(p.val - 2) / 3, by
        have := p.isLt; have hcm : N * m = m * N := mul_comm N m; omega⟩
      have hgk := gkill g U V W hcore hbot hrow hcol
        (fun k => hU (g, k)) (fun k => hV (g, k)) (fun k => hW (g, k))
      have hni : nodeIdx s q = g.val := by dsimp only [nodeIdx]; rw [if_neg hp]
      rw [hni]
      have hmod3 : (p.val - 2) % 3 = 0 ∨ (p.val - 2) % 3 = 1 ∨ (p.val - 2) % 3 = 2 := by omega
      rcases hmod3 with h0 | h1 | h2
      · have heq : gPos g 0 = p := Fin.ext (by simp [gPos, g]; omega)
        rw [← hslot_pos s q, hp_eq, ← heq]; exact ⟨hgk.1, hgk.2.1⟩
      · have heq : gPos g 1 = p := Fin.ext (by simp [gPos, g]; omega)
        rw [← hslot_pos s q, hp_eq, ← heq]; exact ⟨hgk.2.2.1, hgk.2.2.2.1⟩
      · have heq : gPos g 2 = p := Fin.ext (by simp [gPos, g]; omega)
        rw [← hslot_pos s q, hp_eq, ← heq]; exact ⟨hgk.2.2.2.2.1, hgk.2.2.2.2.2⟩
  obtain ⟨hrows0, hcols0⟩ := arms_zero_of_slots U V W hrow hcol
    (fun s q => (nodeIdx s q : ℂ)) hnode_inj
    (fun s q => (hslot_zero s q).1) (fun s q => (hslot_zero s q).2)
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    rcases i with i | i <;> rcases j with j | j
    · exact (hcore i j).1
    · exact (hrows0 i j).1
    · exact (hcols0 i j).1
    · exact (hbot i j).1
  · funext i j
    rcases i with i | i <;> rcases j with j | j
    · exact (hcore i j).2.1
    · exact (hrows0 i j).2.1
    · exact (hcols0 i j).2.1
    · exact (hbot i j).2.1
  · funext i j
    rcases i with i | i <;> rcases j with j | j
    · exact (hcore i j).2.2
    · exact (hrows0 i j).2.2
    · exact (hcols0 i j).2.2
    · exact (hbot i j).2.2

end ThreeSliceElimination

section Assembly

private lemma local_triad_budget {a b m r : ℕ} (ha : m ≤ a) (hb : m ≤ b) (hr : m ≤ r)
    (hbud : 3 * (a * b - r) ≤ m * (a + b - 2)) :
    let d := a - m
    let e := b - m
    d * e + (m * (m - 1) + 2 * m * (e + d) + 2) / 3 ≤ r - m := by
  intro d e
  have h1 : 3 * (a * b) = 3 * (d * e) + m * (m - 1) + 2 * m * (e + d) + m * (a + b - 2) + 3 * m := by
    have sa : a = m + d := by dsimp only [d]; omega
    have sb : b = m + e := by dsimp only [e]; omega
    have hm1 : m = 0 ∨ 1 ≤ m := by omega
    rcases hm1 with rfl | hm1
    · simp [sa, sb]
    · have hab2 : 2 ≤ a + b := by omega
      zify [hm1, hab2]
      rw [sa, sb]
      push_cast
      ring
  omega

private lemma triad_product_samples {m d e : ℕ} (hm : 3 ≤ m) (hde : d ≤ e) :
    let qMin := d * e + (m * (m - 1) + 2 * m * (e + d) + 2) / 3
    ∃ x : Fin qMin → Fin m ⊕ Fin d → ℂ,
    ∃ y : Fin qMin → Fin m ⊕ Fin e → ℂ,
      ∀ U V W : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ,
        (∀ s : Fin m, U (.inl s) (.inl s) = 0 ∧ V (.inl s) (.inl s) = 0 ∧ W (.inl s) (.inl s) = 0) →
        (∀ (s : Fin m) (j : Fin m ⊕ Fin e),
          U (.inl s) j + (s.val : ℂ) * V (.inl s) j + (s.val : ℂ) ^ 2 * W (.inl s) j = 0) →
        (∀ (t : Fin m) (i : Fin m ⊕ Fin d),
          U i (.inl t) + (t.val : ℂ) * V i (.inl t) + (t.val : ℂ) ^ 2 * W i (.inl t) = 0) →
        (∀ p, (∑ i, ∑ j, x p i * y p j * U i j) = 0) →
        (∀ p, (∑ i, ∑ j, x p i * y p j * V i j) = 0) →
        (∀ p, (∑ i, ∑ j, x p i * y p j * W i j) = 0) →
        U = 0 ∧ V = 0 ∧ W = 0 := by
  classical
  intro qMin
  set N := e + d
  set t := m * N / 3
  set rem := m * N % 3
  let botX (p : Fin d × Fin e) : Fin m ⊕ Fin d → ℂ := fun i => if i = .inr p.1 then 1 else 0
  let botY (p : Fin d × Fin e) : Fin m ⊕ Fin e → ℂ := fun j => if j = .inr p.2 then 1 else 0
  have bot_kills (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin e) ℂ)
      (h : ∀ p : Fin d × Fin e, (∑ i, ∑ j, botX p i * botY p j * M i j) = 0)
      (i : Fin d) (j : Fin e) : M (.inr i) (.inr j) = 0 := by
    simpa [botX, botY, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_irrel] using h (i, j)
  by_cases hm2 : m % 3 = 2
  · have hm5 : 5 ≤ m := by omega
    have hcore_mod : m * (m - 1) % 3 = 2 := by
      have : (m - 1) % 3 = 1 := by omega
      rw [Nat.mul_mod, hm2, this]
    obtain ⟨T, hTvalid, hTcov⟩ := core_triples_two hm5 hm2
    by_cases hN1 : N % 3 = 1
    · have he1 : 1 ≤ e := by omega
      obtain ⟨ax, ay, hakill⟩ := shifted_arm_samples (d := d) (e := e) hm5 he1 hm2 hN1
      let P := ((Fin d × Fin e) ⊕ Fin (m * (m - 1) / 3 - 1)) ⊕ (Fin 3 ⊕ (Fin t × Fin 2))
      have hcard : Fintype.card P = qMin := by
        simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        have hrem2 : m * N % 3 = 2 := by rw [Nat.mul_mod, hm2, hN1]
        have hkpos : 1 ≤ m * (m - 1) / 3 := by
          have : 20 ≤ m * (m - 1) := Nat.mul_le_mul hm5 (by omega : 4 ≤ m - 1)
          omega
        have hmul : 2 * m * (e + d) = 2 * (m * N) := by dsimp only [N]; ring
        dsimp only [qMin, t]
        rw [hmul]
        omega
      let eP : P ≃ Fin qMin := Fintype.equivFinOfCardEq hcard
      let cX : Fin 3 → Fin m ⊕ Fin d → ℂ
        | 0 => r5Pt0X
        | 1 => r5CoupledX 1 1
        | 2 => r5CoupledX 1 2
      let cY : Fin 3 → Fin m ⊕ Fin e → ℂ
        | 0 => r5Pt0Y
        | 1 => r5CoupledY 1 1 1 (t : ℂ)
        | 2 => r5CoupledY 2 3 1 (t : ℂ)
      let x0 : P → Fin m ⊕ Fin d → ℂ :=
        Sum.elim (Sum.elim botX (fun k => tripleX (T k))) (Sum.elim cX ax)
      let y0 : P → Fin m ⊕ Fin e → ℂ :=
        Sum.elim (Sum.elim botY (fun k => tripleY (T k))) (Sum.elim cY ay)
      refine ⟨fun p => x0 (eP.symm p), fun p => y0 (eP.symm p), ?_⟩
      intro U V W hdiag hrow hcol hU hV hW
      have hU' (p : P) : (∑ i, ∑ j, x0 p i * y0 p j * U i j) = 0 := by
        simpa only [Equiv.symm_apply_apply] using hU (eP p)
      have hV' (p : P) : (∑ i, ∑ j, x0 p i * y0 p j * V i j) = 0 := by
        simpa only [Equiv.symm_apply_apply] using hV (eP p)
      have hW' (p : P) : (∑ i, ∑ j, x0 p i * y0 p j * W i j) = 0 := by
        simpa only [Equiv.symm_apply_apply] using hW (eP p)
      have hbot : ∀ i j, U (.inr i) (.inr j) = 0 ∧ V (.inr i) (.inr j) = 0 ∧ W (.inr i) (.inr j) = 0 :=
        fun i j => ⟨bot_kills U (fun p => hU' (.inl (.inl p))) i j,
          bot_kills V (fun p => hV' (.inl (.inl p))) i j,
          bot_kills W (fun p => hW' (.inl (.inl p))) i j⟩
      obtain ⟨hEdiag, hE⟩ := core_normal_form U V W hdiag hrow hcol
      dsimp only at hEdiag hE
      let E (s t : Fin m) := W (.inl s) (.inl t)
      have hEout : ∀ s t : Fin m, ¬ isR5 s.val t.val → E s t = 0 := by
        intro s t hnot
        by_cases hst : s = t
        · subst hst; exact hEdiag s
        · obtain ⟨k, hk⟩ := hTcov s t hst hnot
          have htk := triple_kills U V W E hEdiag hE (T k) (hTvalid k)
            (hU' (.inl (.inr k))) (hV' (.inl (.inr k))) (hW' (.inl (.inr k)))
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact htk.1
          · exact htk.2.1
          · exact htk.2.2
      have h0k := r5_pt0_kills hm5 U V W E hE hEout
        (hU' (.inr (.inl 0))) (hV' (.inr (.inl 0))) (hW' (.inr (.inl 0)))
      have hE2 : ∀ s t : Fin m, ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4)) → E s t = 0 := by
        intro s t hnot
        by_cases hr : isR5 s.val t.val
        · rcases hr with h02 | ⟨hs, ht⟩ | ⟨hs, ht⟩ | h14 | ⟨hs, ht⟩
          · exact (hnot (Or.inl h02)).elim
          · have hs' : s = ⟨2, by omega⟩ := Fin.ext hs
            have ht' : t = ⟨3, by omega⟩ := Fin.ext ht
            rw [hs', ht']; exact h0k.1
          · have hs' : s = ⟨3, by omega⟩ := Fin.ext hs
            have ht' : t = ⟨1, by omega⟩ := Fin.ext ht
            rw [hs', ht']; exact h0k.2.1
          · exact (hnot (Or.inr h14)).elim
          · have hs' : s = ⟨4, by omega⟩ := Fin.ext hs
            have ht' : t = ⟨0, by omega⟩ := Fin.ext ht
            rw [hs', ht']; exact h0k.2.2
        · exact hEout s t hr
      obtain ⟨he02, he14, hv0, hw0, hv1, hw1⟩ := r5_coupled_pts_kill hm5 (t : ℂ) U V W E hE
        (fun s j => hrow s (.inr j)) hE2
        (hU' (.inr (.inl 1))) (hV' (.inr (.inl 1))) (hW' (.inr (.inl 1)))
        (hU' (.inr (.inl 2))) (hV' (.inr (.inl 2))) (hW' (.inr (.inl 2)))
      have hcore0 : ∀ i j, U (.inl i) (.inl j) = 0 ∧ V (.inl i) (.inl j) = 0 ∧ W (.inl i) (.inl j) = 0 := by
        intro s t
        have hEst : W (.inl s) (.inl t) = 0 := by
          by_cases h : (s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4)
          · rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · have hs' : s = ⟨0, by omega⟩ := Fin.ext hs
              have ht' : t = ⟨2, by omega⟩ := Fin.ext ht
              rw [hs', ht']; exact he02
            · have hs' : s = ⟨1, by omega⟩ := Fin.ext hs
              have ht' : t = ⟨4, by omega⟩ := Fin.ext ht
              rw [hs', ht']; exact he14
          · exact hE2 s t h
        exact ⟨by rw [(hE s t).1, hEst, mul_zero],
          by rw [(hE s t).2.1, hEst, mul_zero],
          hEst⟩
      exact hakill U V W hcore0 hbot (fun s j => hrow s (.inr j)) (fun t' i => hcol t' (.inr i))
        hv0 hw0 hv1 hw1 (fun p => hU' (.inr (.inr p))) (fun p => hV' (.inr (.inr p)))
        (fun p => hW' (.inr (.inr p)))
    · obtain ⟨ax, ay, hakill⟩ := standard_arm_samples (d := d) (e := e) hm
      let P := ((Fin d × Fin e) ⊕ Fin (m * (m - 1) / 3 - 1)) ⊕ (Fin 2 ⊕ ((Fin t × Fin 2) ⊕ Fin rem))
      have hcard : Fintype.card P = qMin := by
        simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        have hrem_ne2 : rem ≠ 2 := by
          dsimp only [rem]
          have : N % 3 = 0 ∨ N % 3 = 2 := by omega
          rcases this with h0 | h2
          · rw [Nat.mul_mod, hm2, h0]; decide
          · rw [Nat.mul_mod, hm2, h2]; decide
        have hkpos : 1 ≤ m * (m - 1) / 3 := by
          have : 20 ≤ m * (m - 1) := Nat.mul_le_mul hm5 (by omega : 4 ≤ m - 1)
          omega
        have hmul : 2 * m * (e + d) = 2 * (m * N) := by dsimp only [N]; ring
        dsimp only [qMin, t, rem] at hrem_ne2 ⊢
        rw [hmul]
        omega
      let eP : P ≃ Fin qMin := Fintype.equivFinOfCardEq hcard
      let cX : Fin 2 → Fin m ⊕ Fin d → ℂ
        | 0 => r5Pt0X
        | 1 => r5CoupledX 1 1
      let cY : Fin 2 → Fin m ⊕ Fin e → ℂ
        | 0 => r5Pt0Y
        | 1 => r5CoupledY 1 1 0 0
      let x0 : P → Fin m ⊕ Fin d → ℂ :=
        Sum.elim (Sum.elim botX (fun k => tripleX (T k))) (Sum.elim cX ax)
      let y0 : P → Fin m ⊕ Fin e → ℂ :=
        Sum.elim (Sum.elim botY (fun k => tripleY (T k))) (Sum.elim cY ay)
      refine ⟨fun p => x0 (eP.symm p), fun p => y0 (eP.symm p), ?_⟩
      intro U V W hdiag hrow hcol hU hV hW
      have hU' (p : P) : (∑ i, ∑ j, x0 p i * y0 p j * U i j) = 0 := by
        simpa only [Equiv.symm_apply_apply] using hU (eP p)
      have hV' (p : P) : (∑ i, ∑ j, x0 p i * y0 p j * V i j) = 0 := by
        simpa only [Equiv.symm_apply_apply] using hV (eP p)
      have hW' (p : P) : (∑ i, ∑ j, x0 p i * y0 p j * W i j) = 0 := by
        simpa only [Equiv.symm_apply_apply] using hW (eP p)
      have hbot : ∀ i j, U (.inr i) (.inr j) = 0 ∧ V (.inr i) (.inr j) = 0 ∧ W (.inr i) (.inr j) = 0 :=
        fun i j => ⟨bot_kills U (fun p => hU' (.inl (.inl p))) i j,
          bot_kills V (fun p => hV' (.inl (.inl p))) i j,
          bot_kills W (fun p => hW' (.inl (.inl p))) i j⟩
      obtain ⟨hEdiag, hE⟩ := core_normal_form U V W hdiag hrow hcol
      dsimp only at hEdiag hE
      let E (s t : Fin m) := W (.inl s) (.inl t)
      have hEout : ∀ s t : Fin m, ¬ isR5 s.val t.val → E s t = 0 := by
        intro s t hnot
        by_cases hst : s = t
        · subst hst; exact hEdiag s
        · obtain ⟨k, hk⟩ := hTcov s t hst hnot
          have htk := triple_kills U V W E hEdiag hE (T k) (hTvalid k)
            (hU' (.inl (.inr k))) (hV' (.inl (.inr k))) (hW' (.inl (.inr k)))
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact htk.1
          · exact htk.2.1
          · exact htk.2.2
      have h0k := r5_pt0_kills hm5 U V W E hE hEout
        (hU' (.inr (.inl 0))) (hV' (.inr (.inl 0))) (hW' (.inr (.inl 0)))
      have hE2 : ∀ s t : Fin m, ¬ ((s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4)) → E s t = 0 := by
        intro s t hnot
        by_cases hr : isR5 s.val t.val
        · rcases hr with h02 | ⟨hs, ht⟩ | ⟨hs, ht⟩ | h14 | ⟨hs, ht⟩
          · exact (hnot (Or.inl h02)).elim
          · have hs' : s = ⟨2, by omega⟩ := Fin.ext hs
            have ht' : t = ⟨3, by omega⟩ := Fin.ext ht
            rw [hs', ht']; exact h0k.1
          · have hs' : s = ⟨3, by omega⟩ := Fin.ext hs
            have ht' : t = ⟨1, by omega⟩ := Fin.ext ht
            rw [hs', ht']; exact h0k.2.1
          · exact (hnot (Or.inr h14)).elim
          · have hs' : s = ⟨4, by omega⟩ := Fin.ext hs
            have ht' : t = ⟨0, by omega⟩ := Fin.ext ht
            rw [hs', ht']; exact h0k.2.2
        · exact hEout s t hr
      obtain ⟨he02, he14⟩ := r5_pure_pt1_kills hm5 U V W E hE hE2
        (hU' (.inr (.inl 1))) (hW' (.inr (.inl 1)))
      have hcore0 : ∀ i j, U (.inl i) (.inl j) = 0 ∧ V (.inl i) (.inl j) = 0 ∧ W (.inl i) (.inl j) = 0 := by
        intro s t
        have hEst : W (.inl s) (.inl t) = 0 := by
          by_cases h : (s.val = 0 ∧ t.val = 2) ∨ (s.val = 1 ∧ t.val = 4)
          · rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · have hs' : s = ⟨0, by omega⟩ := Fin.ext hs
              have ht' : t = ⟨2, by omega⟩ := Fin.ext ht
              rw [hs', ht']; exact he02
            · have hs' : s = ⟨1, by omega⟩ := Fin.ext hs
              have ht' : t = ⟨4, by omega⟩ := Fin.ext ht
              rw [hs', ht']; exact he14
          · exact hE2 s t h
        exact ⟨by rw [(hE s t).1, hEst, mul_zero],
          by rw [(hE s t).2.1, hEst, mul_zero],
          hEst⟩
      exact hakill U V W hcore0 hbot (fun s j => hrow s (.inr j)) (fun t' i => hcol t' (.inr i))
        (fun p => hU' (.inr (.inr p))) (fun p => hV' (.inr (.inr p))) (fun p => hW' (.inr (.inr p)))
  · have hm01 : m % 3 = 0 ∨ m % 3 = 1 := by omega
    have hcore_mod : m * (m - 1) % 3 = 0 := by
      rcases hm01 with h0 | h1
      · rw [Nat.mul_mod, h0]; simp
      · have : (m - 1) % 3 = 0 := by omega
        rw [Nat.mul_mod, this]; simp
    obtain ⟨T, hTvalid, hTcov⟩ := core_triples_zero_one hm hm01
    obtain ⟨ax, ay, hakill⟩ := standard_arm_samples (d := d) (e := e) hm
    let P := ((Fin d × Fin e) ⊕ Fin (m * (m - 1) / 3)) ⊕ ((Fin t × Fin 2) ⊕ Fin rem)
    have hcard : Fintype.card P = qMin := by
      simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have hmul : 2 * m * (e + d) = 2 * (m * N) := by dsimp only [N]; ring
      dsimp only [qMin, t, rem]
      rw [hmul]
      omega
    let eP : P ≃ Fin qMin := Fintype.equivFinOfCardEq hcard
    let x0 : P → Fin m ⊕ Fin d → ℂ :=
      Sum.elim (Sum.elim botX (fun k => tripleX (T k))) ax
    let y0 : P → Fin m ⊕ Fin e → ℂ :=
      Sum.elim (Sum.elim botY (fun k => tripleY (T k))) ay
    refine ⟨fun p => x0 (eP.symm p), fun p => y0 (eP.symm p), ?_⟩
    intro U V W hdiag hrow hcol hU hV hW
    have hU' (p : P) : (∑ i, ∑ j, x0 p i * y0 p j * U i j) = 0 := by
      simpa only [Equiv.symm_apply_apply] using hU (eP p)
    have hV' (p : P) : (∑ i, ∑ j, x0 p i * y0 p j * V i j) = 0 := by
      simpa only [Equiv.symm_apply_apply] using hV (eP p)
    have hW' (p : P) : (∑ i, ∑ j, x0 p i * y0 p j * W i j) = 0 := by
      simpa only [Equiv.symm_apply_apply] using hW (eP p)
    have hbot : ∀ i j, U (.inr i) (.inr j) = 0 ∧ V (.inr i) (.inr j) = 0 ∧ W (.inr i) (.inr j) = 0 :=
      fun i j => ⟨bot_kills U (fun p => hU' (.inl (.inl p))) i j,
        bot_kills V (fun p => hV' (.inl (.inl p))) i j,
        bot_kills W (fun p => hW' (.inl (.inl p))) i j⟩
    obtain ⟨hEdiag, hE⟩ := core_normal_form U V W hdiag hrow hcol
    dsimp only at hEdiag hE
    let E (s t : Fin m) := W (.inl s) (.inl t)
    have hcore0 : ∀ i j, U (.inl i) (.inl j) = 0 ∧ V (.inl i) (.inl j) = 0 ∧ W (.inl i) (.inl j) = 0 := by
      intro s t
      have hEst : W (.inl s) (.inl t) = 0 := by
        by_cases hst : s = t
        · subst hst; exact hEdiag s
        · obtain ⟨k, hk⟩ := hTcov s t hst
          have htk := triple_kills U V W E hEdiag hE (T k) (hTvalid k)
            (hU' (.inl (.inr k))) (hV' (.inl (.inr k))) (hW' (.inl (.inr k)))
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact htk.1
          · exact htk.2.1
          · exact htk.2.2
      exact ⟨by rw [(hE s t).1, hEst, mul_zero],
        by rw [(hE s t).2.1, hEst, mul_zero],
        hEst⟩
    exact hakill U V W hcore0 hbot (fun s j => hrow s (.inr j)) (fun t' i => hcol t' (.inr i))
      (fun p => hU' (.inr p)) (fun p => hV' (.inr p)) (fun p => hW' (.inr p))

private lemma local_triad_blocks_le {m d e q : ℕ} (hm : 3 ≤ m) (hde : d ≤ e)
    (room : d * e + (m * (m - 1) + 2 * m * (e + d) + 2) / 3 ≤ q) :
    let A := Fin m ⊕ Fin d
    let B := Fin m ⊕ Fin e
    ∃ x : Fin m → A → ℂ, ∃ y : Fin m → B → ℂ, ∃ z : Fin m → Fin 3 → ℂ,
    ∃ x' : Fin q → A → ℂ, ∃ y' : Fin q → B → ℂ,
    ∀ T : A → B → Fin 3 → ℂ,
      ∃ u : Fin m → A → ℂ, ∃ v : Fin m → B → ℂ,
      ∃ w : Fin m → Fin 3 → ℂ, ∃ w' : Fin q → Fin 3 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
          x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k) := by
  classical
  intro A B
  set qMin := d * e + (m * (m - 1) + 2 * m * (e + d) + 2) / 3
  obtain ⟨X, Y, read⟩ := triad_product_samples (m := m) (d := d) (e := e) hm hde
  let put : Fin qMin ⊕ Fin (q - qMin) ≃ Fin q := Fintype.equivOfCardEq (by simp; omega)
  let xp (t : Fin q) : A → ℂ := (put.symm t).elim X 0
  let yp (t : Fin q) : B → ℂ := (put.symm t).elim Y 0
  let x (t : Fin m) (i : A) : ℂ := if Sum.inl t = i then 1 else 0
  let y (t : Fin m) (j : B) : ℂ := if Sum.inl t = j then 1 else 0
  let z (t : Fin m) : Fin 3 → ℂ := ![1, (t.val : ℂ), (t.val : ℂ) ^ 2]
  refine ⟨x, y, z, xp, yp, HigherPencil.augmented_span_of_annihilator x y z xp yp ?_⟩
  intro H xvar yvar zvar exterior
  let U : Matrix A B ℂ := fun i j => H i j 0
  let V : Matrix A B ℂ := fun i j => H i j 1
  let W : Matrix A B ℂ := fun i j => H i j 2
  have diag (t : Fin m) : U (.inl t) (.inl t) = 0 ∧ V (.inl t) (.inl t) = 0 ∧ W (.inl t) (.inl t) = 0 :=
    ⟨by simpa [A, B, x, y, U, mul_ite, ite_mul] using zvar t 0,
     by simpa [A, B, x, y, V, mul_ite, ite_mul] using zvar t 1,
     by simpa [A, B, x, y, W, mul_ite, ite_mul] using zvar t 2⟩
  have row (t : Fin m) (j : B) :
      U (.inl t) j + (t.val : ℂ) * V (.inl t) j + (t.val : ℂ) ^ 2 * W (.inl t) j = 0 := by
    have h := yvar t j
    simp only [A, x, z, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    simpa only [U, V, W, add_assoc] using h
  have col (t : Fin m) (i : A) :
      U i (.inl t) + (t.val : ℂ) * V i (.inl t) + (t.val : ℂ) ^ 2 * W i (.inl t) = 0 := by
    have h := xvar t i
    simp only [B, y, z, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    simpa only [U, V, W, add_assoc] using h
  have sampled (p : Fin qMin) (k : Fin 3) : (∑ i, ∑ j, X p i * Y p j * H i j k) = 0 := by
    simpa only [xp, yp, Equiv.symm_apply_apply, Sum.elim_inl] using exterior (put (.inl p)) k
  obtain ⟨hu, hv, hw⟩ := read U V W diag row col
    (fun p => sampled p 0) (fun p => sampled p 1) (fun p => sampled p 2)
  funext i j k
  fin_cases k
  · exact congrFun (congrFun hu i) j
  · exact congrFun (congrFun hv i) j
  · exact congrFun (congrFun hw i) j

private lemma local_triad_fin_le {a b m r : ℕ} (hm : 3 ≤ m) (ha : m ≤ a) (hb : m ≤ b)
    (hr : m ≤ r) (hab : a ≤ b) (hbud : 3 * (a * b - r) ≤ m * (a + b - 2)) :
    ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin 3 → ℂ,
    ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin b → ℂ,
    ∀ T : Fin a → Fin b → Fin 3 → ℂ,
      ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin b → ℂ,
      ∃ w : Fin m → Fin 3 → ℂ, ∃ w' : Fin (r - m) → Fin 3 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
          x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k) := by
  let ea : Fin m ⊕ Fin (a - m) ≃ Fin a := finSumFinEquiv.trans (finCongr (by omega))
  let eb : Fin m ⊕ Fin (b - m) ≃ Fin b := finSumFinEquiv.trans (finCongr (by omega))
  have room := local_triad_budget ha hb hr hbud
  obtain ⟨x, y, z, x', y', span⟩ := local_triad_blocks_le (d := a - m) (e := b - m) hm (by omega) room
  refine ⟨fun t i => x t (ea.symm i), fun t j => y t (eb.symm j), z,
    fun t i => x' t (ea.symm i), fun t j => y' t (eb.symm j), ?_⟩
  intro T
  obtain ⟨u, v, w, w', hit⟩ := span (fun i j k => T (ea i) (eb j) k)
  refine ⟨fun t i => u t (ea.symm i), fun t j => v t (eb.symm j), w, w', ?_⟩
  intro i j k
  simpa only [Equiv.apply_symm_apply] using hit (ea.symm i) (eb.symm j) k

end Assembly

end TriadGeneralLocal

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R1.H1 := by
  intro a b m r hm ha hb hr hbud
  by_cases hab : a ≤ b
  · exact TriadGeneralLocal.local_triad_fin_le hm ha hb hr hab hbud
  · have hba : b ≤ a := by omega
    have hbud' : 3 * (b * a - r) ≤ m * (b + a - 2) := by
      simpa only [mul_comm, add_comm] using hbud
    obtain ⟨y, x, z, y', x', span⟩ := TriadGeneralLocal.local_triad_fin_le hm hb ha hr hba hbud'
    refine ⟨x, y, z, x', y', ?_⟩
    intro T
    obtain ⟨v, u, w, w', hit⟩ := span (fun j i k => T i j k)
    refine ⟨u, v, w, w', ?_⟩
    intro i j k
    have h := hit j i k
    rw [h]
    congr 1
    · apply Finset.sum_congr rfl; intro t _; ring
    · apply Finset.sum_congr rfl; intro t _; ring
