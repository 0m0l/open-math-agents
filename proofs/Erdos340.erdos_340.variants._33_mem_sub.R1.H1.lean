import OMAReductions.R_Erdos340_erdos_340_variants__33_mem_sub_R1

/-! The first 22 greedy Sidon terms realize every positive difference up to 32. -/

section

open Finset

-- These are the first 22 values in OEIS A005282. The checks below
-- certify them from the greedy definition.
private def terms : List ℕ :=
  [1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, 123, 148, 182, 204, 252, 290, 361,
   401, 475, 565, 593]

private def term (n : ℕ) : ℕ := terms.getD n 0

private def termSet (n : ℕ) : Finset ℕ := (terms.take (n + 1)).toFinset

private def noCollision (s : Finset ℕ) (x : ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, x + a ≠ b + c

private lemma noCollision_iff (s : Finset ℕ) (hs : IsSidon (s : Set ℕ)) {a x : ℕ}
    (hmax : ∀ y ∈ s, y ≤ a) (hx : a < x) :
    noCollision s x ↔ IsSidon ((s ∪ {x} : Finset ℕ) : Set ℕ) := by
  rw [Finset.coe_union, Finset.coe_singleton, Set.IsSidon.insert hs]
  constructor
  · intro h
    right
    intro u hu v hv
    have hu' := hmax u hu
    have hv' := hmax v hv
    exact ⟨by omega, fun w hw => h u hu v hv w hw⟩
  · rintro (hxs | h)
    · exact False.elim ((not_le_of_gt hx) (hmax x hxs))
    · exact fun u hu v hv w hw => (h u hu v hv).2 w hw

private lemma go_eq (s : Finset ℕ) (hs : IsSidon (s : Set ℕ)) (hne : s.Nonempty)
    (a b : ℕ) (hmax : ∀ y ∈ s, y ≤ a) (hlt : a < b)
    (hgood : noCollision s b) (hbad : ∀ x ∈ Finset.Ioo a b, ¬ noCollision s x) :
    (greedySidon.go s hs (a + 1)).1 = b := by
  simp only [greedySidon.go, dif_pos hne]
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨by omega, ?_, (noCollision_iff s hs hmax hlt).mp hgood⟩, ?_⟩
  · exact fun hb => (not_le_of_gt hlt) (hmax b hb)
  · intro x hxb hx
    have hax : a < x := hx.1
    exact hbad x (Finset.mem_Ioo.mpr ⟨hax, hxb⟩) ((noCollision_iff s hs hmax hax).mpr hx.2.2)

private def bits (xs : List ℕ) : ℕ :=
  xs.foldr (fun x mask => 2 ^ x ||| mask) 0

private lemma bits_spec (xs : List ℕ) (v : ℕ) : (bits xs).testBit v = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    change (2 ^ x ||| bits xs).testBit v = true ↔ v ∈ x :: xs
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

-- Bit k of pairSums records whether two old terms sum to k.
private def pairSums (xs : List ℕ) : ℕ :=
  bits (xs.flatMap fun a => xs.map fun b => a + b)

private lemma pairSums_spec (xs : List ℕ) (v : ℕ) :
    (pairSums xs).testBit v = true ↔ ∃ a ∈ xs, ∃ b ∈ xs, a + b = v := by
  simp only [pairSums, bits_spec, List.mem_flatMap, List.mem_map]

private def canAppend (n x : ℕ) : Bool :=
  let xs := terms.take (n + 1)
  let mask := pairSums xs
  xs.all fun a => !(mask.testBit (x + a))

private lemma canAppend_spec (n x : ℕ) :
    canAppend n x = true ↔ noCollision (termSet n) x := by
  unfold canAppend noCollision termSet
  simp only [List.all_eq_true, List.mem_toFinset]
  constructor
  · intro h a ha b hb c hc he
    have hbit := (pairSums_spec _ _).mpr ⟨b, hb, c, hc, he.symm⟩
    have hnot := h a ha
    simp only [hbit, Bool.not_true, Bool.false_eq_true] at hnot
  · intro h a ha
    cases hbit : (pairSums (terms.take (n + 1))).testBit (x + a)
    · rfl
    · obtain ⟨b, hb, c, hc, he⟩ := (pairSums_spec _ _).mp hbit
      exact False.elim (h a ha b hb c hc he.symm)

private def nextCertificate (n : ℕ) : Prop :=
  let s := termSet n
  let a := term n
  let b := term (n + 1)
  termSet (n + 1) = s ∪ {b} ∧ a ∈ s ∧
    (∀ y ∈ s, y ≤ a) ∧ a < b ∧ canAppend n b = true ∧
    (∀ x ∈ Finset.Ioo a b, canAppend n x = false)

private instance (n : ℕ) : Decidable (nextCertificate n) := by
  unfold nextCertificate
  infer_instance

private lemma checked : ∀ i : Fin 21, nextCertificate i := by
  decide +kernel

private lemma certifiedTerms (n : ℕ) (hn : n ≤ 21) :
    (greedySidon.aux n).1.1 = termSet n ∧ greedySidon n = term n := by
  induction n with
  | zero => exact ⟨by decide +kernel, rfl⟩
  | succ n ih =>
    obtain ⟨hprev, -⟩ := ih (by omega)
    obtain ⟨hunion, hmem, hmax, hlt, hgood, hbad⟩ := checked ⟨n, by omega⟩
    let s := (greedySidon.aux n).1.1
    have hset : s = termSet n := hprev
    have hmem' : term n ∈ s := hset.symm ▸ hmem
    have hne : s.Nonempty := ⟨term n, hmem'⟩
    have hmax' : ∀ y ∈ s, y ≤ term n := hset.symm ▸ hmax
    have hm : s.max' hne = term n :=
      le_antisymm (Finset.max'_le _ _ _ hmax') (Finset.le_max' s _ hmem')
    have hgood' : noCollision (termSet n) (term (n + 1)) := (canAppend_spec n _).mp hgood
    have hbad' : ∀ x ∈ Finset.Ioo (term n) (term (n + 1)), ¬ noCollision (termSet n) x := by
      intro x hx h
      exact Bool.false_ne_true ((hbad x hx).symm.trans ((canAppend_spec n x).mpr h))
    have hvalue : greedySidon (n + 1) = term (n + 1) := by
      change (greedySidon.go s (greedySidon.aux n).1.2 (if h : s.Nonempty then
        s.max' h + 1 else (greedySidon.aux n).2)).1 = _
      rw [dif_pos hne, hm]
      exact go_eq s (greedySidon.aux n).1.2 hne _ _ hmax' hlt
        (hset.symm ▸ hgood') (hset.symm ▸ hbad')
    refine ⟨?_, hvalue⟩
    change (greedySidon.aux n).1.1 ∪ {greedySidon (n + 1)} = termSet (n + 1)
    rw [hprev, hvalue, hunion]

private lemma gaps : ∀ d : Fin 33, 0 < d.val → ∃ i < 22, ∃ j < 22, term j = term i + d.val := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R1.H1 := by
  intro d hd hd'
  obtain ⟨i, hi, j, hj, h⟩ := gaps ⟨d, hd'⟩ hd
  exact ⟨i, j, by omega, by rw [(certifiedTerms i (by omega)).2, (certifiedTerms j (by omega)).2]; exact h⟩

end
