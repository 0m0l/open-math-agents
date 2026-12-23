import OMAReductions.R_arxiv_1906_02538_R1

-- Step arxiv-1906.02538.R1.H2: hypothesis H2 of reduction arxiv-1906.02538.R1
-- Credit: @ordinarybob

namespace OMA.P_arxiv_1906_02538_R1_H2

open OMA.S_arxiv_1906_02538

private def hasRep2 (A B n : ℕ) : Bool :=
  (List.range (Nat.sqrt (n / A) + 1)).any fun u =>
    let rem := n - A * u * u
    rem % B == 0 &&
      let q := rem / B
      let v := Nat.sqrt q
      v * v == q

private def hasRep3 (A B C n : ℕ) : Bool :=
  (List.range (Nat.sqrt (n / C) + 1)).any fun w =>
    hasRep2 B A (n - C * w * w)

private def isPermB (a b c d e f : ℕ) : Bool :=
  (a == d && b == e && c == f) ||
  (a == d && b == f && c == e) ||
  (a == e && b == d && c == f) ||
  (a == e && b == f && c == d) ||
  (a == f && b == d && c == e) ||
  (a == f && b == e && c == d)

private def isListedB (p l A B C : ℕ) : Bool :=
  table.any fun row =>
    row.1 == p && row.2.1 == l && isPermB A B C row.2.2.1 row.2.2.2.1 row.2.2.2.2

private def checkCert
    (entry : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let ((p, l, a, b, c), xa, xb, xc, bads) := entry
  let R := Nat.sqrt ((p * xa + l) / a)
  let S := Nat.sqrt ((p * xb + l) / b)
  let T := Nat.sqrt ((p * xc + l) / c)
  decide (0 < a) && decide (0 < b) && decide (0 < c) &&
  !hasRep2 b c (p * xa + l) &&
  !hasRep2 a c (p * xb + l) &&
  !hasRep2 a b (p * xc + l) &&
  (bads.all fun (r', s', t', x) =>
    decide (0 < r') && decide (0 < s') && decide (0 < t') &&
    !hasRep3 (a * r' ^ 2) (b * s' ^ 2) (c * t' ^ 2) (p * x + l)) &&
  ((List.range R).all fun r0 =>
    let r := r0 + 1
    (List.range S).all fun s0 =>
      let s := s0 + 1
      (List.range T).all fun t0 =>
        let t := t0 + 1
        isListedB p l (a * r ^ 2) (b * s ^ 2) (c * t ^ 2) ||
        bads.any fun (r', s', t', _) =>
          (r' == 1 || r' == r) && (s' == 1 || s' == s) && (t' == 1 || t' == t))

private def certs : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
  [ ((2, 1, 1, 1, 2), 2, 2, 1, [(2, 2, 1, 0)]),
    ((2, 1, 1, 2, 3), 0, 2, 2, []),
    ((2, 1, 1, 2, 4), 0, 1, 2, []),
    ((3, 1, 1, 1, 3), 3, 3, 2, [(1, 2, 1, 3), (2, 1, 1, 3), (3, 3, 1, 0)]),
    ((3, 1, 1, 1, 6), 4, 4, 2, [(1, 2, 1, 11), (2, 1, 1, 11), (3, 3, 1, 0)]),
    ((3, 1, 1, 3, 3), 0, 3, 3, []),
    ((3, 1, 1, 3, 9), 0, 2, 3, []),
    ((3, 1, 1, 6, 9), 0, 2, 4, []),
    ((3, 2, 1, 1, 3), 0, 0, 3, []),
    ((3, 2, 1, 1, 6), 0, 0, 3, []),
    ((3, 2, 2, 3, 3), 0, 5, 5, [(1, 1, 2, 12), (1, 2, 1, 12)]),
    ((5, 1, 1, 2, 5), 0, 2, 4, [(1, 1, 2, 9), (1, 2, 1, 2)]),
    ((5, 1, 1, 5, 10), 0, 1, 2, []),
    ((5, 2, 1, 2, 5), 2, 0, 1, [(2, 1, 1, 12), (3, 1, 1, 2)]),
    ((5, 3, 1, 2, 5), 0, 0, 2, []),
    ((5, 4, 1, 2, 5), 0, 3, 2, [(1, 2, 1, 3), (1, 3, 1, 8), (2, 1, 1, 2)]),
    ((5, 4, 1, 5, 10), 0, 4, 3, [(1, 2, 1, 10), (2, 1, 1, 5)]),
    ((7, 1, 1, 2, 7), 0, 2, 2, [(1, 2, 1, 3)]),
    ((7, 1, 1, 7, 14), 0, 1, 2, []),
    ((7, 2, 1, 2, 7), 2, 0, 3, [(2, 1, 1, 5), (3, 1, 1, 3), (4, 1, 1, 5)]),
    ((7, 3, 1, 2, 7), 0, 0, 1, []),
    ((101, 98, 1, 2, 101), 2, 0, 1,
      [(1, 2, 1, 0), (1, 3, 1, 0), (1, 4, 1, 0), (1, 5, 1, 0), (1, 6, 1, 0), (1, 7, 1, 2),
       (2, 1, 1, 12), (3, 1, 1, 2), (4, 1, 1, 2), (5, 1, 1, 7), (6, 1, 1, 2),
       (7, 1, 1, 2), (8, 1, 1, 2), (9, 1, 1, 2), (10, 1, 1, 5), (11, 1, 1, 2),
       (12, 1, 1, 2), (13, 1, 1, 2), (14, 1, 1, 2), (15, 1, 1, 2), (16, 1, 1, 2),
       (17, 1, 1, 2)]) ]

private lemma certs_fst_eq_table : certs.map Prod.fst = table := by decide

private lemma certs_all_ok : certs.all checkCert = true := by decide +kernel

private lemma nat_rep_of_int {A B C n : ℕ} {u v w : ℤ}
    (h : (A : ℤ) * u ^ 2 + (B : ℤ) * v ^ 2 + (C : ℤ) * w ^ 2 = (n : ℤ)) :
    A * u.natAbs ^ 2 + B * v.natAbs ^ 2 + C * w.natAbs ^ 2 = n := by
  have hz : ((A * u.natAbs ^ 2 + B * v.natAbs ^ 2 + C * w.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
    push_cast
    rw [sq_abs, sq_abs, sq_abs]
    exact h
  exact Nat.cast_injective hz

private lemma not_rep2_of_false {A B n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h : hasRep2 A B n = false) (u v : ℕ) :
    A * u ^ 2 + B * v ^ 2 ≠ n := by
  intro heq
  have hAu : A * u * u ≤ n := by nlinarith
  have hu_le : u * u ≤ n / A := (Nat.le_div_iff_mul_le hA).mpr (by nlinarith)
  have hu_mem : u ∈ List.range (Nat.sqrt (n / A) + 1) := by
    rw [List.mem_range]
    have := Nat.le_sqrt.mpr hu_le
    omega
  have hrem : n - A * u * u = B * (v * v) := by
    have : A * u * u + B * (v * v) = n := by nlinarith
    omega
  have htrue : hasRep2 A B n = true := by
    unfold hasRep2
    rw [List.any_eq_true]
    refine ⟨u, hu_mem, ?_⟩
    simp only [hrem, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hB, Nat.sqrt_eq,
      beq_self_eq_true, Bool.and_self]
  rw [h] at htrue
  exact Bool.false_ne_true htrue

private lemma not_rep3_of_false {A B C n : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : hasRep3 A B C n = false) (u v w : ℕ) :
    A * u ^ 2 + B * v ^ 2 + C * w ^ 2 ≠ n := by
  intro heq
  have hCw : C * w * w ≤ n := by nlinarith
  have hw_le : w * w ≤ n / C := (Nat.le_div_iff_mul_le hC).mpr (by nlinarith)
  have hw_mem : w ∈ List.range (Nat.sqrt (n / C) + 1) := by
    rw [List.mem_range]
    have := Nat.le_sqrt.mpr hw_le
    omega
  unfold hasRep3 at h
  rw [List.any_eq_false] at h
  have h2 := h w hw_mem
  have h2f : hasRep2 B A (n - C * w * w) = false := by
    cases hb : hasRep2 B A (n - C * w * w)
    · rfl
    · exact absurd hb h2
  have hrem : B * v ^ 2 + A * u ^ 2 = n - C * w * w := by
    have : A * u ^ 2 + B * v ^ 2 + C * w * w = n := by nlinarith
    omega
  exact not_rep2_of_false hB hA h2f v u hrem

private lemma not_univ_of_hasRep3_false {p l A B C x : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : hasRep3 A B C (p * x + l) = false) :
    ¬ IsUniversal p l A B C := by
  intro hu
  obtain ⟨u, v, w, heq⟩ := hu x
  have heq' : (A : ℤ) * u ^ 2 + (B : ℤ) * v ^ 2 + (C : ℤ) * w ^ 2 = ((p * x + l : ℕ) : ℤ) := by
    push_cast
    exact heq
  exact not_rep3_of_false hA hB hC h u.natAbs v.natAbs w.natAbs (nat_rep_of_int heq')

private lemma bound_r_of_hasRep2_false {p l a b c r s t x : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : hasRep2 b c (p * x + l) = false)
    (hu : IsUniversal p l (a * r ^ 2) (b * s ^ 2) (c * t ^ 2)) :
    r ≤ Nat.sqrt ((p * x + l) / a) := by
  obtain ⟨u, v, w, heq⟩ := hu x
  have heq' : ((a * r ^ 2 : ℕ) : ℤ) * u ^ 2 + ((b * s ^ 2 : ℕ) : ℤ) * v ^ 2 +
      ((c * t ^ 2 : ℕ) : ℤ) * w ^ 2 = ((p * x + l : ℕ) : ℤ) := by
    push_cast
    exact heq
  have hnat := nat_rep_of_int heq'
  have hu_pos : 0 < u.natAbs := by
    by_contra h0
    have hu0 : u.natAbs = 0 := by omega
    rw [hu0] at hnat
    have h2 : b * (s * v.natAbs) ^ 2 + c * (t * w.natAbs) ^ 2 = p * x + l := by nlinarith
    exact not_rep2_of_false hb hc h (s * v.natAbs) (t * w.natAbs) h2
  have hrr : r * r ≤ (p * x + l) / a := by
    refine (Nat.le_div_iff_mul_le ha).mpr ?_
    have hu1 : 1 ≤ u.natAbs ^ 2 := by nlinarith
    calc r * r * a = a * r ^ 2 * 1 := by ring
      _ ≤ a * r ^ 2 * u.natAbs ^ 2 := Nat.mul_le_mul_left _ hu1
      _ ≤ p * x + l := by omega
  exact Nat.le_sqrt.mpr hrr

private lemma swap12 {p l A B C : ℕ} (hu : IsUniversal p l A B C) : IsUniversal p l B A C := by
  intro x
  obtain ⟨u, v, w, h⟩ := hu x
  exact ⟨v, u, w, by linarith⟩

private lemma rot3 {p l A B C : ℕ} (hu : IsUniversal p l A B C) : IsUniversal p l C A B := by
  intro x
  obtain ⟨u, v, w, h⟩ := hu x
  exact ⟨w, u, v, by linarith⟩

private lemma univ_drop {p l a b c r s t r' s' t' : ℕ}
    (hr' : r' = 1 ∨ r' = r) (hs' : s' = 1 ∨ s' = s) (ht' : t' = 1 ∨ t' = t)
    (hu : IsUniversal p l (a * r ^ 2) (b * s ^ 2) (c * t ^ 2)) :
    IsUniversal p l (a * r' ^ 2) (b * s' ^ 2) (c * t' ^ 2) := by
  intro x
  obtain ⟨u, v, w, heq⟩ := hu x
  rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
  · exact ⟨(r : ℤ) * u, (s : ℤ) * v, (t : ℤ) * w, by push_cast at heq ⊢; linear_combination heq⟩
  · exact ⟨(r : ℤ) * u, (s : ℤ) * v, w, by push_cast at heq ⊢; linear_combination heq⟩
  · exact ⟨(r : ℤ) * u, v, (t : ℤ) * w, by push_cast at heq ⊢; linear_combination heq⟩
  · exact ⟨(r : ℤ) * u, v, w, by push_cast at heq ⊢; linear_combination heq⟩
  · exact ⟨u, (s : ℤ) * v, (t : ℤ) * w, by push_cast at heq ⊢; linear_combination heq⟩
  · exact ⟨u, (s : ℤ) * v, w, by push_cast at heq ⊢; linear_combination heq⟩
  · exact ⟨u, v, (t : ℤ) * w, by push_cast at heq ⊢; linear_combination heq⟩
  · exact ⟨u, v, w, heq⟩

private lemma exists_perm_of_isListedB {p l A B C : ℕ}
    (h : isListedB p l A B C = true) :
    ∃ d e f : ℕ, (p, l, d, e, f) ∈ table ∧
      ((A, B, C) = (d, e, f) ∨ (A, B, C) = (d, f, e) ∨ (A, B, C) = (e, d, f) ∨
       (A, B, C) = (e, f, d) ∨ (A, B, C) = (f, d, e) ∨ (A, B, C) = (f, e, d)) := by
  unfold isListedB at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨p', l', d, e, f⟩, hmem, hcond⟩ := h
  simp only [isPermB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
  obtain ⟨⟨rfl, rfl⟩, hperm⟩ := hcond
  refine ⟨d, e, f, hmem, ?_⟩
  rcases hperm with (((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) <;> simp

private lemma row_of_checkCert
    {p l a b c xa xb xc : ℕ} {bads : List (ℕ × ℕ × ℕ × ℕ)}
    (hcert : checkCert ((p, l, a, b, c), xa, xb, xc, bads) = true)
    {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal p l (a * r ^ 2) (b * s ^ 2) (c * t ^ 2)) :
    isListedB p l (a * r ^ 2) (b * s ^ 2) (c * t ^ 2) = true := by
  unfold checkCert at hcert
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hxa⟩, hxb⟩, hxc⟩, hbads⟩, hgrid⟩ := hcert
  have hr_le : r ≤ Nat.sqrt ((p * xa + l) / a) :=
    bound_r_of_hasRep2_false ha hb hc hxa hu
  have hs_le : s ≤ Nat.sqrt ((p * xb + l) / b) :=
    bound_r_of_hasRep2_false hb ha hc hxb (swap12 hu)
  have ht_le : t ≤ Nat.sqrt ((p * xc + l) / c) :=
    bound_r_of_hasRep2_false hc ha hb hxc (rot3 hu)
  have hr_mem : r - 1 ∈ List.range (Nat.sqrt ((p * xa + l) / a)) :=
    List.mem_range.mpr (by omega)
  have hs_mem : s - 1 ∈ List.range (Nat.sqrt ((p * xb + l) / b)) :=
    List.mem_range.mpr (by omega)
  have ht_mem : t - 1 ∈ List.range (Nat.sqrt ((p * xc + l) / c)) :=
    List.mem_range.mpr (by omega)
  have hcell := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hgrid
    (r - 1) hr_mem) (s - 1) hs_mem) (t - 1) ht_mem
  have hr1 : r - 1 + 1 = r := by omega
  have hs1 : s - 1 + 1 = s := by omega
  have ht1 : t - 1 + 1 = t := by omega
  rw [hr1, hs1, ht1, Bool.or_eq_true] at hcell
  rcases hcell with hlisted | hbad
  · exact hlisted
  · exfalso
    rw [List.any_eq_true] at hbad
    obtain ⟨⟨r', s', t', x⟩, hmem_bad, hdiv⟩ := hbad
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hdiv
    obtain ⟨⟨hr', hs'⟩, ht'⟩ := hdiv
    have hbad_ok := List.all_eq_true.mp hbads (r', s', t', x) hmem_bad
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbad_ok
    obtain ⟨⟨⟨hr'_pos, hs'_pos⟩, ht'_pos⟩, hrep3⟩ := hbad_ok
    have hu' := univ_drop hr' hs' ht' hu
    have hA : 0 < a * r' ^ 2 := by positivity
    have hB : 0 < b * s' ^ 2 := by positivity
    have hC : 0 < c * t' ^ 2 := by positivity
    exact not_univ_of_hasRep3_false hA hB hC hrep3 hu'

end OMA.P_arxiv_1906_02538_R1_H2

theorem OMA.solution : OMA.R_arxiv_1906_02538_R1.H2 := by
  intro p l a b c r s t hrow hr hs ht hu
  rw [← OMA.P_arxiv_1906_02538_R1_H2.certs_fst_eq_table, List.mem_map] at hrow
  obtain ⟨⟨⟨p', l', a', b', c'⟩, xa, xb, xc, bads⟩, hmem, heq⟩ := hrow
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
  have hcert := List.all_eq_true.mp OMA.P_arxiv_1906_02538_R1_H2.certs_all_ok _ hmem
  have hlisted := OMA.P_arxiv_1906_02538_R1_H2.row_of_checkCert hcert hr hs ht hu
  obtain ⟨d, e, f, htable, hperm⟩ := OMA.P_arxiv_1906_02538_R1_H2.exists_perm_of_isListedB hlisted
  refine ⟨d, e, f, htable, ?_⟩
  rcases hperm with h | h | h | h | h | h
  · rw [h]; exact List.Mem.head _
  · rw [h]; exact List.Mem.tail _ (List.Mem.head _)
  · rw [h]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · rw [h]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  · rw [h]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  · rw [h]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
