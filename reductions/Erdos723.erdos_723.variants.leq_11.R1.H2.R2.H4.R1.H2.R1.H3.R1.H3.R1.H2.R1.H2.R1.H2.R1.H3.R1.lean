import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @denstu473

/-!
Pack the exterior support of the fifth 3-secant within classes of interchangeable columns.
Classify the two 3-secants through the pairs of interior points (2, 7) and (5, 6).
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private abbrev T (M : Model) (b : Fin 37) := M (.inr (.inl b))

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private abbrev ext0 (q : Fin 92) : Prop := 36 ≤ q.val ∧ q.val < 44
private abbrev ext1 (q : Fin 92) : Prop := q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50)
private abbrev ext2 (q : Fin 92) : Prop := q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56)
private abbrev ext3 (q : Fin 92) : Prop := q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62)

private def bucket (q : Fin 92) : Nat := if q.val < 36 then q.val / 6 else 6

private def Same (q r : Fin 92) : Prop :=
  bucket q = bucket r ∧ (ext0 q ↔ ext0 r) ∧ (ext1 q ↔ ext1 r) ∧
  (ext2 q ↔ ext2 r) ∧ (ext3 q ↔ ext3 r) ∧
  (q = 0 ↔ r = 0) ∧ (q = 19 ↔ r = 19) ∧ (q = 39 ↔ r = 39)

private theorem same_refl (q : Fin 92) : Same q q :=
  ⟨rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

private theorem same_symm {q r : Fin 92} : Same q r → Same r q := by
  rintro ⟨b, f0, f1, f2, f3, a0, a19, a39⟩
  exact ⟨b.symm, f0.symm, f1.symm, f2.symm, f3.symm, a0.symm, a19.symm, a39.symm⟩

private theorem same_trans {q r s : Fin 92} : Same q r → Same r s → Same q s := by
  rintro ⟨b, f0, f1, f2, f3, a0, a19, a39⟩ ⟨c, g0, g1, g2, g3, b0, b19, b39⟩
  exact ⟨b.trans c, f0.trans g0, f1.trans g1, f2.trans g2, f3.trans g3,
    a0.trans b0, a19.trans b19, a39.trans b39⟩

private theorem same_band {q r : Fin 92} (h : Same q r) : q.val < 36 ↔ r.val < 36 := by
  have eq := h.1
  unfold bucket at eq
  split_ifs at eq <;> omega

private theorem same_heavy {q r : Fin 92} (h : Same q r) (a : Fin 6) :
    (q.val < 36 ∧ q.val / 6 = a.val) ↔ (r.val < 36 ∧ r.val / 6 = a.val) := by
  have eq := h.1
  unfold bucket at eq
  split_ifs at eq <;> omega

private def Base (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) ∧
  (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T M b (.inl p) = true).card + 2*(D p).card = 9) ∧
  (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T M b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
  (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
  (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
  (∀ p, T M 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
  (∀ p, T M 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
  (∀ p, T M 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
  (∀ p, T M 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
  (∀ q, T M 0 (.inr q) = decide (ext0 q)) ∧
  (∀ q, T M 1 (.inr q) = decide (ext1 q)) ∧
  (∀ q, T M 2 (.inr q) = decide (ext2 q)) ∧
  (∀ q, T M 3 (.inr q) = decide (ext3 q))

private abbrev relabel (M : Model) (e : Equiv.Perm (Fin 92)) : Model :=
  fun l p => M l (Equiv.sumCongr (Equiv.refl _) e p)

private theorem base_relabel {M : Model} (base : Base M) (e : Equiv.Perm (Fin 92))
    (pres : ∀ q, Same (e q) q) : Base (relabel M e) := by
  rcases base with ⟨rows, cols, meet, join, three, inside, outside, heavy, ext, short,
    t0, t1, t2, t3, q0, q1, q2, q3⟩
  let c : Equiv.Perm Points := Equiv.sumCongr (Equiv.refl _) e
  refine ⟨?_, fun p => cols (c p), ?_, ?_, three, inside, ?_, heavy, ?_, short,
    t0, t1, t2, t3, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.card_filter_relabel c (fun p => M l p = true)).trans (rows l)
  · intro l m ne
    obtain ⟨p, hp, only⟩ := meet l m ne
    refine ⟨c.symm p, ?_, ?_⟩
    · change M l (c (c.symm p)) = true ∧ M m (c (c.symm p)) = true
      simpa only [Equiv.apply_symm_apply] using hp
    · intro q hq
      apply c.injective
      simpa only [Equiv.apply_symm_apply] using only (c q) hq
  · intro p q ne
    exact join (c p) (c q) (fun h => ne (c.injective h))
  · intro q
    change (univ.filter fun b : Fin 37 => T M b (.inr (e q)) = true).card = _
    rw [outside]
    simp only [same_band (pres q)]
  · intro a q
    change M (.inl a) (.inr (e q)) = _
    rw [ext]
    exact decide_eq_decide.mpr (same_heavy (pres q) a)
  · intro q
    change T M 0 (.inr (e q)) = _
    rw [q0]
    exact decide_eq_decide.mpr (pres q).2.1
  · intro q
    change T M 1 (.inr (e q)) = _
    rw [q1]
    exact decide_eq_decide.mpr (pres q).2.2.1
  · intro q
    change T M 2 (.inr (e q)) = _
    rw [q2]
    exact decide_eq_decide.mpr (pres q).2.2.2.1
  · intro q
    change T M 3 (.inr (e q)) = _
    rw [q3]
    exact decide_eq_decide.mpr (pres q).2.2.2.2.1

private def Packed (M : Model) : Prop :=
  ∀ q r : Fin 92, Same q r → q < r → T M 4 (.inr r) = true → T M 4 (.inr q) = true

private def support (M : Model) : Finset (Fin 92) :=
  univ.filter fun q => T M 4 (.inr q) = true

private def score (M : Model) : Nat := ∑ q ∈ support M, q.val

private theorem exists_packed (M : Model) :
    ∃ e : Equiv.Perm (Fin 92), (∀ q, Same (e q) q) ∧ Packed (relabel M e) := by
  let P (n : Nat) := ∃ e : Equiv.Perm (Fin 92), (∀ q, Same (e q) q) ∧
    score (relabel M e) = n
  have existsScore : ∃ n, P n := ⟨_, Equiv.refl _, same_refl, rfl⟩
  obtain ⟨e, he, heMin⟩ := Nat.find_spec existsScore
  refine ⟨e, he, ?_⟩
  intro q r hclass hlt hit
  by_contra miss
  let swap := Equiv.swap q r
  let e' := swap.trans e
  have ne : q ≠ r := ne_of_lt hlt
  have hs : ∀ t, Same (swap t) t := by
    intro t
    by_cases tq : t = q
    · subst t
      simpa [swap] using same_symm hclass
    by_cases tr : t = r
    · subst t
      simpa [swap] using hclass
    rw [Equiv.swap_apply_of_ne_of_ne tq tr]
    exact same_refl t
  have hpres : ∀ t, Same (e' t) t := fun t => same_trans (he (swap t)) (hs t)
  have oldR : r ∈ support (relabel M e) := mem_filter.mpr ⟨mem_univ _, hit⟩
  have oldQ : q ∉ support (relabel M e) := fun h => miss (mem_filter.mp h).2
  have changeSupport : support (relabel M e') = insert q ((support (relabel M e)).erase r) := by
    ext t
    simp only [support, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
    change (T M 4 (.inr (e (swap t))) = true) ↔
      (t = q ∨ t ≠ r ∧ T M 4 (.inr (e t)) = true)
    by_cases tq : t = q
    · subst t
      have eq : swap q = r := by simp [swap]
      rw [eq]
      exact iff_of_true hit (Or.inl rfl)
    by_cases tr : t = r
    · subst t
      have eq : swap r = q := by simp [swap]
      rw [eq]
      exact iff_of_false miss (by simp [tq])
    rw [Equiv.swap_apply_of_ne_of_ne tq tr]
    simp [tq, tr]
  have smaller : score (relabel M e') < score (relabel M e) := by
    have splitOld := sum_erase_add (f := fun t : Fin 92 => t.val) _ oldR
    rw [score, changeSupport, sum_insert (fun h => oldQ (mem_of_mem_erase h))]
    unfold score
    have : q.val < r.val := hlt
    omega
  have minimal := Nat.find_min' existsScore (show P (score (relabel M e')) from ⟨e', hpres, rfl⟩)
  omega

private def Leaf (M : Model) : Prop :=
  (∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 15)) ∧
  T M 4 (.inr 0) = true ∧
  (T M 4 (.inr 36) = true ∨ T M 4 (.inr 38) = true ∨ T M 4 (.inr 39) = true) ∧
  (∀ b p u v, 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
    T M b (.inl p) = true → T M b (.inl u) = true → T M b (.inl v) = false)

private instance (q r : Fin 92) : Decidable (Same q r) := by
  unfold Same ext0 ext1 ext2 ext3
  infer_instance

private theorem singleton0 : ∀ r : Fin 92, Same r 0 → r = 0 := by
  decide

private theorem singleton36 : ∀ r : Fin 92, Same r 36 → r = 36 := by
  decide

private theorem singleton38 : ∀ r : Fin 92, Same r 38 → r = 38 := by
  decide

private theorem singleton39 : ∀ r : Fin 92, Same r 39 → r = 39 := by
  decide

private theorem leaf_relabel {M : Model} (leaf : Leaf M) (e : Equiv.Perm (Fin 92))
    (pres : ∀ q, Same (e q) q) : Leaf (relabel M e) := by
  have fixed (q : Fin 92) (unique : ∀ r, Same r q → r = q) :
      T (relabel M e) 4 (.inr q) = T M 4 (.inr q) := by
    change T M 4 (.inr (e q)) = _
    rw [unique (e q) (pres q)]
  obtain ⟨inner, h0, hmeet, no⟩ := leaf
  refine ⟨inner, ?_, ?_, no⟩
  · rwa [fixed 0 singleton0]
  · rwa [fixed 36 singleton36, fixed 38 singleton38, fixed 39 singleton39]

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private theorem join_eq {M : Model} (base : Base M) {p q : Points} (ne : p ≠ q)
    {l m : Rows} (lp : M l p = true) (lq : M l q = true) (mp : M m p = true)
    (mq : M m q = true) : l = m := by
  obtain ⟨_, _, only⟩ := base.2.2.2.1 p q ne
  exact (only l ⟨lp, lq⟩).trans (only m ⟨mp, mq⟩).symm

private theorem third_point {M : Model} (base : Base M) {p q : Fin 19}
    (ne : p ≠ q) (disj : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧ Disjoint (D r) (D q) ∧
      Triple M p q r := by
  obtain ⟨l, ⟨hp, hq⟩, _⟩ := base.2.2.2.1 (.inl p) (.inl q) (fun h => ne (Sum.inl.inj h))
  have heavy := base.2.2.2.2.2.2.2.1
  have short := base.2.2.2.2.2.2.2.2.2.1
  rcases l with a | (b | c)
  · rw [heavy, decide_eq_true_eq] at hp hq
    exact (disjoint_left.mp disj hp hq).elim
  · let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
    have size : S.card = 3 := base.2.2.2.2.1 b
    have extra : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
      by_contra! h
      have sub : S ⊆ {p, q} := by
        intro r hr
        by_cases rp : r = p
        · simp [rp]
        · simp [h r hr rp]
      have le := card_le_card sub
      simp [size, ne] at le
    obtain ⟨r, hr, rp, rq⟩ := extra
    have hit := (mem_filter.mp hr).2
    have apart (s : Fin 19) (rs : r ≠ s) (hs : T M b (.inl s) = true) :
        Disjoint (D r) (D s) := by
      apply disjoint_left.mpr
      intro a ar as'
      have eq := join_eq base (fun h => rs (Sum.inl.inj h)) hit hs
        ((heavy a r).trans (decide_eq_true ar)) ((heavy a s).trans (decide_eq_true as'))
      cases eq
    exact ⟨r, rp, rq, apart p rp hp, apart q rq hq, b, hp, hq, hit⟩
  · rw [short, decide_eq_true_eq] at hp hq
    exact (ne (hp.symm.trans hq)).elim

private theorem choice27 (r : Fin 19) :
    r ≠ 2 → r ≠ 7 → Disjoint (D r) (D 2) → Disjoint (D r) (D 7) →
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 13 ∨ r = 14 := by
  revert r
  decide

private theorem choice56 (r : Fin 19) :
    r ≠ 5 → r ≠ 6 → Disjoint (D r) (D 5) → Disjoint (D r) (D 6) →
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by
  revert r
  decide

private theorem pair27 {M : Model} (base : Base M) (leaf : Leaf M) :
    (Triple M 2 7 13 ∨ Triple M 2 7 14) := by
  obtain ⟨r, rp, rq, drp, drq, hit⟩ := third_point base (p := 2) (q := 7) (by decide) (by decide)
  rcases choice27 r rp rq drp drq with h | h | h | h | h
  · subst r
    obtain ⟨b, bp, bq, br⟩ := hit
    have off := leaf.2.2.2 b 8 2 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) br bp
    rw [off] at bq
    contradiction
  · subst r
    obtain ⟨b, bp, bq, br⟩ := hit
    have off := leaf.2.2.2 b 9 2 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) br bp
    rw [off] at bq
    contradiction
  · subst r
    obtain ⟨b, bp, bq, br⟩ := hit
    have off := leaf.2.2.2 b 10 2 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) br bp
    rw [off] at bq
    contradiction
  · exact Or.inl (h ▸ hit)
  · exact Or.inr (h ▸ hit)

private theorem pair56 {M : Model} (base : Base M) (leaf : Leaf M) :
    (Triple M 5 6 11 ∨ Triple M 5 6 12) := by
  obtain ⟨r, rp, rq, drp, drq, hit⟩ := third_point base (p := 5) (q := 6) (by decide) (by decide)
  rcases choice56 r rp rq drp drq with h | h | h | h | h
  · subst r
    obtain ⟨b, bp, bq, br⟩ := hit
    have off := leaf.2.2.2 b 8 5 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) br bp
    rw [off] at bq
    contradiction
  · subst r
    obtain ⟨b, bp, bq, br⟩ := hit
    have off := leaf.2.2.2 b 9 5 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) br bp
    rw [off] at bq
    contradiction
  · subst r
    obtain ⟨b, bp, bq, br⟩ := hit
    have off := leaf.2.2.2 b 10 5 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) br bp
    rw [off] at bq
    contradiction
  · exact Or.inl (h ▸ hit)
  · exact Or.inr (h ▸ hit)

def H1 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 13 ∧ Triple M 5 6 11

def H2 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 13 ∧ Triple M 5 6 12

def H3 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 14 ∧ Triple M 5 6 11

def H4 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 14 ∧ Triple M 5 6 12

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  change ¬ ∃ M : Model, _
  intro witness
  obtain ⟨M, rows, cols, meet, join, three, inside, outside, heavy, ext, short,
    t0, t1, t2, t3, q0, q1, q2, q3, rest⟩ := witness
  have base : Base M := ⟨rows, cols, meet, join, three, inside, outside, heavy, ext, short,
    t0, t1, t2, t3, q0, q1, q2, q3⟩
  have leaf : Leaf M := rest
  obtain ⟨e, preserve, packed⟩ := exists_packed M
  have base' := base_relabel base e preserve
  have leaf' := leaf_relabel leaf e preserve
  rcases pair27 base' leaf' with u | u <;> rcases pair56 base' leaf' with v | v
  · exact h1 ⟨_, base', leaf', packed, u, v⟩
  · exact h2 ⟨_, base', leaf', packed, u, v⟩
  · exact h3 ⟨_, base', leaf', packed, u, v⟩
  · exact h4 ⟨_, base', leaf', packed, u, v⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
