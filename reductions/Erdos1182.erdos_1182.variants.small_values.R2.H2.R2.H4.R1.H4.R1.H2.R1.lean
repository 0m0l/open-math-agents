import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1
import Mathlib

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

section
namespace M3A9DagSound

/- #### Numbers as sets of facts. Position `n * x + y` (with `x, y < n`) determines `x` and `y`. -/

lemma idx {n x y a b : ℕ} (hy : y < n) (hb : b < n) (h : n * x + y = n * a + b) : x = a ∧ y = b := by
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  have hn : 0 < n := by omega
  simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hb, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hb] at h1 h2
  exact ⟨by omega, h2⟩

lemma idx_lt {n x y m : ℕ} (hx : x < m) (hy : y < n) : n * x + y < n * m := by
  have := Nat.mul_le_mul_left n (show x + 1 ≤ m from hx)
  rw [Nat.mul_add, Nat.mul_one] at this; omega

lemma lor_bit {a b i : ℕ} : (a ||| b).testBit i = true ↔ a.testBit i = true ∨ b.testBit i = true := by
  rw [Nat.testBit_lor, Bool.or_eq_true]

lemma no_bit {n : ℕ} {no : ℕ → ℕ → ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a)) {a b i : ℕ} :
    (no a b).testBit i = true ↔ i = n * a + b ∨ i = n * b + a := by
  rw [hno, lor_bit, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, eq_comm, @eq_comm _ (n * b + a)]

lemma shl_bit {J a i : ℕ} : (J <<< a).testBit i = true ↔ ∃ j, i = a + j ∧ J.testBit j = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨i - a, by omega, h.2⟩, fun ⟨j, e, h⟩ => ⟨by omega, by rwa [e, Nat.add_sub_cancel_left]⟩⟩

lemma ed_bit {n q : ℕ} {no ed : ℕ → ℕ → ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (hed : ∀ a b, ed a b = no a b <<< q) {a b i : ℕ} :
    (ed a b).testBit i = true ↔ i = q + (n * a + b) ∨ i = q + (n * b + a) := by
  rw [hed, shl_bit]
  constructor
  · rintro ⟨j, rfl, h⟩
    rcases (no_bit hno).mp h with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨_, rfl, (no_bit hno).mpr (Or.inl rfl)⟩
    · exact ⟨_, rfl, (no_bit hno).mpr (Or.inr rfl)⟩

lemma clr_bit {clr : ℕ → ℕ → ℕ} (hclr : ∀ J d, clr J d = J ^^^ (J &&& d)) {J d i : ℕ}
    (h : J.testBit i = true) (hd : ¬ d.testBit i = true) : (clr J d).testBit i = true := by
  rw [Bool.not_eq_true] at hd
  rw [hclr, Nat.testBit_xor, Nat.testBit_and, h, hd]; rfl

lemma clr_sub {clr : ℕ → ℕ → ℕ} (hclr : ∀ J d, clr J d = J ^^^ (J &&& d)) {J d i : ℕ}
    (h : (clr J d).testBit i = true) : J.testBit i = true := by
  rw [hclr, Nat.testBit_xor, Nat.testBit_and] at h
  cases hJ : J.testBit i
  · rw [hJ] at h; cases h
  · rfl

/- #### The rules. `X` is a set of worlds (ways to label the graph by `0, …, n - 1`); `L f i` says that fact number `i`
holds in the world `f`. A state `J` is impossible, `Imp J`, if in every world one of its facts fails. -/

lemma res_imp {X : Type} {L : X → ℕ → Prop} {n q : ℕ}
    (hN : ∀ f, ∀ x < n, ∀ y < n, (L f (n * x + y) ↔ ¬ L f (q + (n * x + y))))
    (hY : ∀ f, ∀ x < n, ∀ y < n, L f (q + (n * x + y)) → L f (q + (n * y + x)))
    {Imp : ℕ → Prop} (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i)
    {no ed clr : ℕ → ℕ → ℕ} {res : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (hed : ∀ a b, ed a b = no a b <<< q) (hclr : ∀ J d, clr J d = J ^^^ (J &&& d))
    (hres : ∀ t u a b, res t u a b = clr t (no a b) ||| clr u (ed a b))
    {t u a b : ℕ} (ht : Imp t) (hu : Imp u) (ha : a < n) (hb : b < n) : Imp (res t u a b) := by
  refine (hI _).mpr fun f => ?_
  by_contra hc
  push Not at hc
  rw [hres] at hc
  obtain ⟨i, hi, hin⟩ := (hI t).mp ht f
  obtain ⟨j, hj, hjn⟩ := (hI u).mp hu f
  have h1 : (no a b).testBit i = true := by
    by_contra h; exact hin (hc i (lor_bit.mpr (Or.inl (clr_bit hclr hi h))))
  have h2 : (ed a b).testBit j = true := by
    by_contra h; exact hjn (hc j (lor_bit.mpr (Or.inr (clr_bit hclr hj h))))
  have h3 : L f (q + (n * a + b)) := by
    rcases (no_bit hno).mp h1 with rfl | rfl
    · rwa [hN f a ha b hb, not_not] at hin
    · rw [hN f b hb a ha, not_not] at hin; exact hY f b hb a ha hin
  rcases (ed_bit hno hed).mp h2 with rfl | rfl
  · exact hjn h3
  · exact hjn (hY f a ha b hb h3)

lemma conv_imp {X : Type} {L : X → ℕ → Prop} {n q : ℕ}
    (hN : ∀ f, ∀ x < n, ∀ y < n, (L f (n * x + y) ↔ ¬ L f (q + (n * x + y))))
    (hT : ∀ f, ∀ x < n, ∀ y < n, ∀ z < n,
      L f (q + (n * x + y)) → L f (q + (n * x + z)) → ¬ L f (q + (n * y + z)))
    {Imp : ℕ → Prop} (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i)
    {no ed clr : ℕ → ℕ → ℕ} {conv : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (hed : ∀ a b, ed a b = no a b <<< q) (hclr : ∀ J d, clr J d = J ^^^ (J &&& d))
    (hconv : ∀ J x y z, conv J x y z = clr J (no y z) ||| ed x y ||| ed x z)
    {J x y z : ℕ} (hJ : Imp J) (hx : x < n) (hy : y < n) (hz : z < n) : Imp (conv J x y z) := by
  refine (hI _).mpr fun f => ?_
  by_contra hc
  push Not at hc
  rw [hconv] at hc
  have hxy : L f (q + (n * x + y)) := hc _ (lor_bit.mpr (Or.inl (lor_bit.mpr (Or.inr
    ((ed_bit hno hed).mpr (Or.inl rfl))))))
  have hxz : L f (q + (n * x + z)) := hc _ (lor_bit.mpr (Or.inr ((ed_bit hno hed).mpr (Or.inl rfl))))
  obtain ⟨i, hi, hin⟩ := (hI J).mp hJ f
  have h1 : (no y z).testBit i = true := by
    by_contra h; exact hin (hc i (lor_bit.mpr (Or.inl (lor_bit.mpr (Or.inl (clr_bit hclr hi h))))))
  rcases (no_bit hno).mp h1 with rfl | rfl
  · exact hin ((hN f y hy z hz).mpr (hT f x hx y hy z hz hxy hxz))
  · exact hin ((hN f z hz y hy).mpr (hT f x hx z hz y hy hxz hxy))

lemma auto_imp {X : Type} {L : X → ℕ → Prop} {n q w : ℕ} (hq : q = n * n) (hw : w = 2 ^ n)
    (hN : ∀ f, ∀ x < n, ∀ y < n, (L f (n * x + y) ↔ ¬ L f (q + (n * x + y))))
    (hY : ∀ f, ∀ x < n, ∀ y < n, L f (q + (n * x + y)) → L f (q + (n * y + x)))
    (hT : ∀ f, ∀ x < n, ∀ y < n, ∀ z < n,
      L f (q + (n * x + y)) → L f (q + (n * x + z)) → ¬ L f (q + (n * y + z)))
    {Imp : ℕ → Prop} (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i)
    {no ed clr : ℕ → ℕ → ℕ} {auto : ℕ → ℕ → ℕ → ℕ} {colE : ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (hed : ∀ a b, ed a b = no a b <<< q) (hclr : ∀ J d, clr J d = J ^^^ (J &&& d))
    (hcolE : ∀ i, colE.testBit i = true → ∃ z < n, i = n * z)
    (hauto : ∀ x y J, auto x y J =
      clr J ((((J >>> (q + n * x)) &&& (J >>> (n * y))) % w) <<< (n * y) |||
        ((J >>> (q + x)) &&& (J >>> y) &&& colE) <<< y) ||| ed x y)
    {J x y : ℕ} (hJ : Imp J) (hx : x < n) (hy : y < n) : Imp (auto x y J) := by
  refine (hI _).mpr fun f => ?_
  by_contra hc
  push Not at hc
  rw [hauto] at hc
  have hxy : L f (q + (n * x + y)) := hc _ (lor_bit.mpr (Or.inr ((ed_bit hno hed).mpr (Or.inl rfl))))
  -- the facts that are removed
  have hr : ∀ i, ((((J >>> (q + n * x)) &&& (J >>> (n * y))) % w) <<< (n * y) |||
        ((J >>> (q + x)) &&& (J >>> y) &&& colE) <<< y).testBit i = true →
      ∃ z < n, (i = n * y + z ∧ J.testBit (q + (n * x + z)) = true) ∨
        (i = n * z + y ∧ J.testBit (q + (n * z + x)) = true) := by
    intro i h1
    rcases lor_bit.mp h1 with h1 | h1
    · obtain ⟨z, rfl, h⟩ := shl_bit.mp h1
      rw [hw, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and,
        Bool.and_eq_true, Nat.testBit_shiftRight, Nat.add_assoc] at h
      exact ⟨z, h.1, Or.inl ⟨rfl, h.2.1⟩⟩
    · obtain ⟨j, rfl, h⟩ := shl_bit.mp h1
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
        Nat.testBit_shiftRight] at h
      obtain ⟨z, hz, rfl⟩ := hcolE j h.2
      exact ⟨z, hz, Or.inr ⟨Nat.add_comm _ _, by rw [Nat.add_comm (n * z), ← Nat.add_assoc]; exact h.1.1⟩⟩
  -- edges of `J` are kept
  have he : ∀ a b, J.testBit (q + (n * a + b)) = true → L f (q + (n * a + b)) := by
    intro a b h
    refine hc _ (lor_bit.mpr (Or.inl (clr_bit hclr h fun h' => ?_)))
    obtain ⟨z, hz, ⟨e, -⟩ | ⟨e, -⟩⟩ := hr _ h'
    · have := idx_lt hy hz; omega
    · have := idx_lt hz hy; omega
  obtain ⟨i, hi, hin⟩ := (hI J).mp hJ f
  by_cases h1 : ((((J >>> (q + n * x)) &&& (J >>> (n * y))) % w) <<< (n * y) |||
        ((J >>> (q + x)) &&& (J >>> y) &&& colE) <<< y).testBit i = true
  · obtain ⟨z, hz, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := hr _ h1
    · exact hin ((hN f y hy z hz).mpr (hT f x hx y hy z hz hxy (he x z h)))
    · exact hin ((hN f z hz y hy).mpr (hT f x hx z hz y hy (hY f z hz x hx (he z x h)) hxy))
  · exact hin (hc i (lor_bit.mpr (Or.inl (clr_bit hclr hi h1))))

/- #### Relabelling -/

lemma dsw_bit {dsw : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hdsw : ∀ m a b J, dsw m a b J = J ^^^
      ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< a ^^^ (((J >>> a) ^^^ (J >>> b)) &&& m) <<< b))
    {m a b J : ℕ} (hd : ∀ i j, m.testBit i = true → m.testBit j = true → a + i ≠ b + j) :
    (∀ j, m.testBit j = true → (dsw m a b J).testBit (a + j) = J.testBit (b + j) ∧
      (dsw m a b J).testBit (b + j) = J.testBit (a + j)) ∧
    ∀ i, (∀ j, m.testBit j = true → i ≠ a + j ∧ i ≠ b + j) → (dsw m a b J).testBit i = J.testBit i := by
  have gen : ∀ D c i : ℕ, (D <<< c).testBit i = (decide (c ≤ i) && D.testBit (i - c)) := fun D c i => by
    rw [Nat.testBit_shiftLeft]
  have off : ∀ c i, (∀ j, m.testBit j = true → i ≠ c + j) →
      ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< c).testBit i = false := by
    intro c i h
    by_contra hne
    obtain ⟨j, e, hj⟩ := shl_bit.mp (Bool.not_eq_false _ ▸ hne)
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact h j hj.2 e
  have on : ∀ c j, m.testBit j = true → ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< c).testBit (c + j) =
      (J.testBit (a + j) ^^ J.testBit (b + j)) := by
    intro c j hj
    rw [gen, Nat.add_sub_cancel_left, Nat.testBit_and, hj, Nat.testBit_xor, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight]; simp
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [hdsw, Nat.testBit_xor, Nat.testBit_xor, on a j hj, off b _ fun k hk => hd j k hj hk]
    cases J.testBit (a + j) <;> cases J.testBit (b + j) <;> rfl
  · rw [hdsw, Nat.testBit_xor, Nat.testBit_xor, on b j hj, off a _ fun k hk => (hd k j hk hj).symm]
    cases J.testBit (a + j) <;> cases J.testBit (b + j) <;> rfl
  · rw [hdsw, Nat.testBit_xor, Nat.testBit_xor, off a _ fun k hk => (hi k hk).1,
      off b _ fun k hk => (hi k hk).2]; simp

lemma swap_lt {n a b x : ℕ} (ha : a < n) (hb : b < n) (hx : x < n) : Equiv.swap a b x < n := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

/-- Every fact number is a non-edge, an edge, a colour or a side condition. -/
lemma kinds {n q r : ℕ} (hq : q = n * n) (i : ℕ) : (∃ x < n, ∃ y < n, i = n * x + y) ∨
    (∃ x < n, ∃ y < n, i = q + (n * x + y)) ∨ (∃ p < r, ∃ y < n, i = 2 * q + (n * p + y)) ∨
      ∃ p, i = 2 * q + n * r + p := by
  have key : ∀ m j, j < n * m → ∃ x < m, ∃ y < n, j = n * x + y := by
    intro m j h
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    exact ⟨j / n, Nat.div_lt_of_lt_mul h, j % n, Nat.mod_lt _ hn, (Nat.div_add_mod j n).symm⟩
  by_cases h1 : i < q
  · exact Or.inl (key n i (hq ▸ h1))
  by_cases h2 : i < 2 * q
  · obtain ⟨x, hx, y, hy, e⟩ := key n (i - q) (by omega)
    exact Or.inr (Or.inl ⟨x, hx, y, hy, by omega⟩)
  by_cases h3 : i < 2 * q + n * r
  · obtain ⟨x, hx, y, hy, e⟩ := key r (i - 2 * q) (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i - (2 * q + n * r), by omega⟩))

lemma swp_bit {n q r rowM colM : ℕ} (hq : q = n * n)
    (hrowM : ∀ i, rowM.testBit i = true ↔ i < n ∨ (q ≤ i ∧ i < q + n))
    (hcolM : ∀ i, colM.testBit i = true ↔ ∃ R < 2 * n + r, i = n * R)
    {dsw : ℕ → ℕ → ℕ → ℕ → ℕ} {swp : ℕ → ℕ → ℕ → ℕ}
    (hdsw : ∀ m a b J, dsw m a b J = J ^^^
      ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< a ^^^ (((J >>> a) ^^^ (J >>> b)) &&& m) <<< b))
    (hswp : ∀ a b J, swp a b J =
      bif Nat.beq a b then J else dsw colM a b (dsw rowM (n * a) (n * b) J))
    {a b : ℕ} (ha : a < n) (hb : b < n) (J : ℕ) :
    (∀ x < n, ∀ y < n, (swp a b J).testBit (n * Equiv.swap a b x + Equiv.swap a b y) =
      J.testBit (n * x + y)) ∧
    (∀ x < n, ∀ y < n, (swp a b J).testBit (q + (n * Equiv.swap a b x + Equiv.swap a b y)) =
      J.testBit (q + (n * x + y))) ∧
    (∀ p < r, ∀ y < n, (swp a b J).testBit (2 * q + (n * p + Equiv.swap a b y)) =
      J.testBit (2 * q + (n * p + y))) ∧
    ∀ p, (swp a b J).testBit (2 * q + n * r + p) = J.testBit (2 * q + n * r + p) := by
  by_cases hab : a = b
  · subst hab; simp [hswp]
  have hbeq : Nat.beq a b = false := by
    rw [Bool.eq_false_iff]; exact fun e => hab (Nat.beq_eq.mp e)
  -- columns
  have col := dsw_bit hdsw (m := colM) (a := a) (b := b) (J := dsw rowM (n * a) (n * b) J) (by
    intro i j hi hj e
    obtain ⟨R, -, rfl⟩ := (hcolM i).mp hi
    obtain ⟨R', -, rfl⟩ := (hcolM j).mp hj
    exact hab (idx ha hb (x := R) (a := R') (by omega)).2)
  have c1 : ∀ R < 2 * n + r, ∀ y < n, (swp a b J).testBit (n * R + Equiv.swap a b y) =
      (dsw rowM (n * a) (n * b) J).testBit (n * R + y) := by
    intro R hR y hy
    rw [hswp, hbeq, cond_false]
    have hm := (hcolM (n * R)).mpr ⟨R, hR, rfl⟩
    by_cases h1 : y = a
    · subst h1; rw [Equiv.swap_apply_left, Nat.add_comm _ b, Nat.add_comm _ y]; exact (col.1 _ hm).2
    by_cases h2 : y = b
    · subst h2; rw [Equiv.swap_apply_right, Nat.add_comm _ a, Nat.add_comm _ y]; exact (col.1 _ hm).1
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine col.2 _ fun j hj => ?_
    obtain ⟨R', -, rfl⟩ := (hcolM j).mp hj
    exact ⟨fun e => h1 (idx hy ha (x := R) (a := R') (by omega)).2,
      fun e => h2 (idx hy hb (x := R) (a := R') (by omega)).2⟩
  -- rows
  have la : ∀ {c y : ℕ}, c < n → y < n → n * c + y < q := fun hc hy => hq ▸ idx_lt hc hy
  have row := dsw_bit hdsw (m := rowM) (a := n * a) (b := n * b) (J := J) (by
    intro i j hi hj e
    rcases (hrowM i).mp hi with hi | hi <;> rcases (hrowM j).mp hj with hj | hj
    · exact hab (idx hi hj e).1
    · have := la ha hi; omega
    · have := la hb hj; omega
    · exact hab (idx (x := a) (y := i - q) (a := b) (b := j - q) (n := n) (by omega) (by omega)
        (by omega)).1)
  have r1 : ∀ h, h = 0 ∨ h = q → ∀ x < n, ∀ y < n,
      (dsw rowM (n * a) (n * b) J).testBit (h + (n * Equiv.swap a b x + y)) =
        J.testBit (h + (n * x + y)) := by
    intro h hh x hx y hy
    have hm : rowM.testBit (h + y) = true := (hrowM _).mpr (by omega)
    by_cases h1 : x = a
    · subst h1; rw [Equiv.swap_apply_left, Nat.add_left_comm, Nat.add_left_comm h]; exact (row.1 _ hm).2
    by_cases h2 : x = b
    · subst h2; rw [Equiv.swap_apply_right, Nat.add_left_comm, Nat.add_left_comm h]; exact (row.1 _ hm).1
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine row.2 _ fun j hj => ?_
    have hxy := la hx hy
    have key : ∀ c < n, x ≠ c → h + (n * x + y) ≠ n * c + j := by
      intro c hc hne e
      rcases (hrowM j).mp hj with hj | hj
      · have := la hc hj
        exact hne (idx (x := x) (a := c) hy hj (by omega)).1
      · have := la hc (show j - q < n by omega)
        exact hne (idx (x := x) (y := y) (a := c) (b := j - q) (n := n) hy (by omega) (by omega)).1
    exact ⟨key a ha h1, key b hb h2⟩
  have r2 : ∀ i, 2 * q ≤ i → (dsw rowM (n * a) (n * b) J).testBit i = J.testBit i := by
    intro i hi
    refine row.2 _ fun j hj => ?_
    have key : ∀ c < n, n * c + j < 2 * q := by
      intro c hc
      rcases (hrowM j).mp hj with hj | hj
      · have := la hc hj; omega
      · have := la hc (show j - q < n by omega); omega
    exact ⟨by have := key a ha; omega, by have := key b hb; omega⟩
  have hr : n * (2 * n + r) = 2 * q + n * r := by rw [hq]; ring
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun p hp y hy => ?_, fun p => ?_⟩
  · rw [c1 _ (by have := swap_lt ha hb hx; omega) y hy]
    simpa using r1 0 (Or.inl rfl) x hx y hy
  · have e : ∀ x y, q + (n * x + y) = n * (n + x) + y := fun x y => by rw [hq]; ring
    rw [e, c1 _ (by have := swap_lt ha hb hx; omega) y hy, ← e]
    exact r1 q (Or.inr rfl) x hx y hy
  · have e : ∀ x y, 2 * q + (n * x + y) = n * (2 * n + x) + y := fun x y => by rw [hq]; ring
    rw [e, c1 _ (by omega) y hy, ← e]
    exact r2 _ (by omega)
  · rw [hswp, hbeq, cond_false, col.2, r2 _ (by omega)]
    intro j hj
    obtain ⟨R, hR, rfl⟩ := (hcolM j).mp hj
    have := idx_lt hR ha; have := idx_lt hR hb
    omega

lemma swp_imp {X : Type} {L : X → ℕ → Prop} {n q r rowM colM : ℕ} (hq : q = n * n)
    (hW : ∀ f, ∀ a < n, ∀ b < n, ∃ g,
      (∀ x < n, ∀ y < n, L f (n * Equiv.swap a b x + Equiv.swap a b y) → L g (n * x + y)) ∧
      (∀ x < n, ∀ y < n, L f (q + (n * Equiv.swap a b x + Equiv.swap a b y)) → L g (q + (n * x + y))) ∧
      (∀ p < r, ∀ y < n, L f (2 * q + (n * p + Equiv.swap a b y)) → L g (2 * q + (n * p + y))) ∧
      ∀ p, L f (2 * q + n * r + p) → L g (2 * q + n * r + p))
    {Imp : ℕ → Prop} (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i)
    (hrowM : ∀ i, rowM.testBit i = true ↔ i < n ∨ (q ≤ i ∧ i < q + n))
    (hcolM : ∀ i, colM.testBit i = true ↔ ∃ R < 2 * n + r, i = n * R)
    {dsw : ℕ → ℕ → ℕ → ℕ → ℕ} {swp : ℕ → ℕ → ℕ → ℕ}
    (hdsw : ∀ m a b J, dsw m a b J = J ^^^
      ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< a ^^^ (((J >>> a) ^^^ (J >>> b)) &&& m) <<< b))
    (hswp : ∀ a b J, swp a b J =
      bif Nat.beq a b then J else dsw colM a b (dsw rowM (n * a) (n * b) J))
    {J a b : ℕ} (hJ : Imp J) (ha : a < n) (hb : b < n) : Imp (swp a b J) := by
  refine (hI _).mpr fun f => ?_
  obtain ⟨g, g1, g2, g3, g4⟩ := hW f a ha b hb
  obtain ⟨b1, b2, b3, b4⟩ := swp_bit hq hrowM hcolM hdsw hswp ha hb J
  obtain ⟨i, hi, hin⟩ := (hI J).mp hJ g
  rcases kinds (r := r) hq i with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩ | ⟨p, hp, y, hy, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, (b1 x hx y hy).trans hi, fun h => hin (g1 x hx y hy h)⟩
  · exact ⟨_, (b2 x hx y hy).trans hi, fun h => hin (g2 x hx y hy h)⟩
  · exact ⟨_, (b3 p hp y hy).trans hi, fun h => hin (g3 p hp y hy h)⟩
  · exact ⟨_, (b4 p).trans hi, fun h => hin (g4 p h)⟩

/- #### The common-neighbour rule -/

lemma clean_spec {n q r rowM colM : ℕ} (hq : q = n * n)
    (hrowM : ∀ i, rowM.testBit i = true ↔ i < n ∨ (q ≤ i ∧ i < q + n))
    (hcolM : ∀ i, colM.testBit i = true ↔ ∃ R < 2 * n + r, i = n * R) {clean : ℕ → ℕ → Bool}
    (hclean : ∀ J z, clean J z =
      (Nat.beq ((J >>> (n * z)) &&& rowM) 0 && Nat.beq ((J >>> z) &&& colM) 0))
    {J z : ℕ} (h : clean J z = true) :
    (∀ x < n, ∀ y < n, J.testBit (n * x + y) = true → x ≠ z ∧ y ≠ z) ∧
    (∀ x < n, ∀ y < n, J.testBit (q + (n * x + y)) = true → x ≠ z ∧ y ≠ z) ∧
    ∀ p < r, ∀ y < n, J.testBit (2 * q + (n * p + y)) = true → y ≠ z := by
  rw [hclean, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  have hr : ∀ j, rowM.testBit j = true → J.testBit (n * z + j) = true → False := by
    intro j h1 h2
    have := congrArg (Nat.testBit · j) h.1
    simp [Nat.testBit_and, Nat.testBit_shiftRight, h1, h2] at this
  have hc : ∀ R < 2 * n + r, J.testBit (n * R + z) = true → False := by
    intro R hR h2
    have h1 := (hcolM (n * R)).mpr ⟨R, hR, rfl⟩
    rw [Nat.add_comm] at h2
    have := congrArg (Nat.testBit · (n * R)) h.2
    simp [Nat.testBit_and, Nat.testBit_shiftRight, h1, h2] at this
  refine ⟨fun x hx y hy hb => ⟨?_, ?_⟩, fun x hx y hy hb => ⟨?_, ?_⟩, fun p hp y hy hb => ?_⟩
  · rintro rfl; exact hr y ((hrowM _).mpr (Or.inl hy)) hb
  · rintro rfl; exact hc x (by omega) hb
  · rintro rfl
    exact hr (q + y) ((hrowM _).mpr (Or.inr (by omega))) (by rw [Nat.add_left_comm]; exact hb)
  · rintro rfl; exact hc (n + x) (by omega) (by rw [show n * (n + x) + y = q + (n * x + y) by rw [hq]; ring]; exact hb)
  · rintro rfl
    exact hc (2 * n + p) (by omega) (by rw [show n * (2 * n + p) + y = 2 * q + (n * p + y) by rw [hq]; ring]; exact hb)

/-- `u` refutes the edges `a w`, `b w`, and says nothing else about `w`. If `R` contains the rest `J` of `u` and the
non-edge `a b`, and makes every vertex other than `a`, `b` a non-neighbour of `a` or `b` or unknown to `J`, then `R` is
impossible: otherwise relabel by exchanging `w` with a common neighbour of `a` and `b`. -/
lemma common_imp {X : Type} {L : X → ℕ → Prop} {n q r rowM colM : ℕ} (hq : q = n * n)
    (hN : ∀ f, ∀ x < n, ∀ y < n, (L f (n * x + y) ↔ ¬ L f (q + (n * x + y))))
    (hY : ∀ f, ∀ x < n, ∀ y < n, L f (q + (n * x + y)) → L f (q + (n * y + x)))
    (hT : ∀ f, ∀ x < n, ∀ y < n, ∀ z < n,
      L f (q + (n * x + y)) → L f (q + (n * x + z)) → ¬ L f (q + (n * y + z)))
    (hM : ∀ f, ∀ a < n, ∀ b < n, a ≠ b → ¬ L f (q + (n * a + b)) →
      ∃ w < n, L f (q + (n * a + w)) ∧ L f (q + (n * b + w)))
    (hW : ∀ f, ∀ a < n, ∀ b < n, ∃ g,
      (∀ x < n, ∀ y < n, L f (n * Equiv.swap a b x + Equiv.swap a b y) → L g (n * x + y)) ∧
      (∀ x < n, ∀ y < n, L f (q + (n * Equiv.swap a b x + Equiv.swap a b y)) → L g (q + (n * x + y))) ∧
      (∀ p < r, ∀ y < n, L f (2 * q + (n * p + Equiv.swap a b y)) → L g (2 * q + (n * p + y))) ∧
      ∀ p, L f (2 * q + n * r + p) → L g (2 * q + n * r + p))
    {Imp : ℕ → Prop} (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i)
    (hrowM : ∀ i, rowM.testBit i = true ↔ i < n ∨ (q ≤ i ∧ i < q + n))
    (hcolM : ∀ i, colM.testBit i = true ↔ ∃ R < 2 * n + r, i = n * R) {clean : ℕ → ℕ → Bool}
    (hclean : ∀ J z, clean J z =
      (Nat.beq ((J >>> (n * z)) &&& rowM) 0 && Nat.beq ((J >>> z) &&& colM) 0))
    {no ed clr : ℕ → ℕ → ℕ} (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (hed : ∀ a b, ed a b = no a b <<< q) (hclr : ∀ J d, clr J d = J ^^^ (J &&& d))
    {u a b w R : ℕ} (hu : Imp u) (ha : a < n) (hb : b < n) (hw : w < n)
    (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
    (hcw : clean (clr (clr u (ed a w)) (ed b w)) w = true)
    (h1 : ∀ i, (clr (clr u (ed a w)) (ed b w) ||| no a b).testBit i = true → R.testBit i = true)
    (h2 : ∀ z < n, R.testBit (n * a + z) = true ∨ R.testBit (n * b + z) = true ∨
      clean (clr (clr u (ed a w)) (ed b w)) z = true ∨ z = a ∨ z = b) : Imp R := by
  refine (hI _).mpr fun f => ?_
  by_contra hc
  push Not at hc
  have irr : ∀ x < n, ¬ L f (q + (n * x + x)) := fun x hx h => hT f x hx x hx x hx h h h
  have hnab := (hN f a ha b hb).mp (hc _ (h1 _ (lor_bit.mpr (Or.inr ((no_bit hno).mpr (Or.inl rfl))))))
  obtain ⟨w', hw', e1, e2⟩ := hM f a ha b hb hab hnab
  have haw' : a ≠ w' := by rintro rfl; exact irr a ha e1
  have hbw' : b ≠ w' := by rintro rfl; exact irr b hb e2
  have hcw' : clean (clr (clr u (ed a w)) (ed b w)) w' = true := by
    rcases h2 w' hw' with h | h | h | h | h
    · exact absurd e1 ((hN f a ha w' hw').mp (hc _ h))
    · exact absurd e2 ((hN f b hb w' hw').mp (hc _ h))
    · exact h
    · exact absurd h.symm haw'
    · exact absurd h.symm hbw'
  have s1 := clean_spec hq hrowM hcolM hclean hcw
  have s2 := clean_spec hq hrowM hcolM hclean hcw'
  have ta : Equiv.swap w w' a = a := Equiv.swap_apply_of_ne_of_ne haw haw'
  have tb : Equiv.swap w w' b = b := Equiv.swap_apply_of_ne_of_ne hbw hbw'
  have tw : Equiv.swap w w' w = w' := Equiv.swap_apply_left _ _
  obtain ⟨g, g1, g2, g3, g4⟩ := hW f w hw w' hw'
  obtain ⟨i, hi, hin⟩ := (hI u).mp hu g
  by_cases k1 : (ed a w).testBit i = true
  · rcases (ed_bit hno hed).mp k1 with rfl | rfl
    · exact hin (g2 a ha w hw (by rw [ta, tw]; exact e1))
    · exact hin (g2 w hw a ha (by rw [ta, tw]; exact hY f a ha w' hw' e1))
  by_cases k2 : (ed b w).testBit i = true
  · rcases (ed_bit hno hed).mp k2 with rfl | rfl
    · exact hin (g2 b hb w hw (by rw [tb, tw]; exact e2))
    · exact hin (g2 w hw b hb (by rw [tb, tw]; exact hY f b hb w' hw' e2))
  have hJ := clr_bit hclr (clr_bit hclr hi k1) k2
  have hL := hc _ (h1 _ (lor_bit.mpr (Or.inl hJ)))
  have fx : ∀ {x}, x ≠ w → x ≠ w' → Equiv.swap w w' x = x := Equiv.swap_apply_of_ne_of_ne
  rcases kinds (r := r) hq i with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩ | ⟨p, hp, y, hy, rfl⟩ | ⟨p, rfl⟩
  · have c1 := s1.1 x hx y hy hJ; have c2 := s2.1 x hx y hy hJ
    exact hin (g1 x hx y hy (by rwa [fx c1.1 c2.1, fx c1.2 c2.2]))
  · have c1 := s1.2.1 x hx y hy hJ; have c2 := s2.2.1 x hx y hy hJ
    exact hin (g2 x hx y hy (by rwa [fx c1.1 c2.1, fx c1.2 c2.2]))
  · have c1 := s1.2.2 p hp y hy hJ; have c2 := s2.2.2 p hp y hy hJ
    exact hin (g3 p hp y hy (by rwa [fx c1 c2]))
  · exact hin (g4 p hL)

/- #### The interpreter. Each function passes its result to a continuation `k`; `G` is any statement that follows once a
continuation accepts, provided it was given impossible states only. -/

lemma force_spec {force : ℕ → (ℕ → Bool) → Bool} (h0 : ∀ k, force 0 k = k 0)
    (h1 : ∀ m k, force (m + 1) k = k (m + 1)) : ∀ N k, force N k = k N
  | 0, k => h0 k
  | m + 1, k => h1 m k

lemma relab_ok {n : ℕ} {Imp : ℕ → Prop} {G : Prop} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b)) {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {swp : ℕ → ℕ → ℕ → ℕ}
    (hswp : ∀ {J a b}, Imp J → a < n → b < n → Imp (swp a b J))
    {relab : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (h0 : ∀ r c J k, relab r 0 c J k = k c J)
    (h1 : ∀ r i c J k, relab r (i + 1) c J k = read r c fun g c => bif Nat.beq g 0 then
      read (n - i) c fun d c => force (swp i (i + d) J) fun J => relab r i c J k else relab r i c J k)
    (r : ℕ) {k : ℕ → ℕ → Bool} (hk : ∀ c J, Imp J → k c J = true → G) :
    ∀ m ≤ n, ∀ c J, Imp J → relab r m c J k = true → G := by
  intro m
  induction m with
  | zero => intro _ c J hJ h; rw [h0] at h; exact hk c J hJ h
  | succ i ih =>
    intro hm c J hJ h
    rw [h1, hread] at h
    cases hg : Nat.beq (c % r) 0 <;> rw [hg] at h
    · exact ih (by omega) _ _ hJ h
    · rw [cond_true, hread, hforce] at h
      have := Nat.mod_lt (c / r) (show 0 < n - i by omega)
      exact ih (by omega) _ _ (hswp hJ (by omega) (by omega)) h

lemma get_ok {Imp : ℕ → Prop} {G : Prop} {get : BinaryTree ℕ → ℕ → (ℕ → Bool) → Bool}
    {Ok : BinaryTree ℕ → Prop} (hOk : ∀ s a b, Ok (.node s a b) → Imp s ∧ Ok a ∧ Ok b)
    (h0 : ∀ i k, get .nil i k = false)
    (h1 : ∀ s a b i k, get (.node s a b) i k = bif Nat.beq i 0 then k s else
      bif Nat.beq (i % 2) 0 then get b (i / 2 - 1) k else get a (i / 2) k)
    {k : ℕ → Bool} (hk : ∀ J, Imp J → k J = true → G) :
    ∀ t, Ok t → ∀ i, get t i k = true → G := by
  intro t
  induction t with
  | nil => intro _ i h; rw [h0] at h; cases h
  | node s a b iha ihb =>
    intro ht i h
    obtain ⟨hs, ha, hb⟩ := hOk s a b ht
    rw [h1] at h
    cases c1 : Nat.beq i 0 <;> rw [c1] at h
    · cases c2 : Nat.beq (i % 2) 0 <;> rw [c2] at h
      · exact iha ha _ h
      · exact ihb hb _ h
    · exact hk s hs h

lemma put_ok {Imp : ℕ → Prop} {G : Prop}
    {put : ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → Bool) → Bool} {Ok : BinaryTree ℕ → Prop}
    (hnil : Ok .nil) (hOk : ∀ s a b, Ok (.node s a b) ↔ Imp s ∧ Ok a ∧ Ok b)
    (h0 : ∀ J i k, put J .nil i k = k (.node J .nil .nil))
    (h1 : ∀ J s a b i k, put J (.node s a b) i k = bif Nat.beq i 0 then k (.node J a b) else
      bif Nat.beq (i % 2) 0 then put J b (i / 2 - 1) fun b => k (.node s a b)
      else put J a (i / 2) fun a => k (.node s a b)) {J : ℕ} (hJ : Imp J) :
    ∀ t, Ok t → ∀ i (k : BinaryTree ℕ → Bool), (∀ t, Ok t → k t = true → G) → put J t i k = true → G := by
  intro t
  induction t with
  | nil => intro _ i k hk h; rw [h0] at h; exact hk _ ((hOk _ _ _).mpr ⟨hJ, hnil, hnil⟩) h
  | node s a b iha ihb =>
    intro ht i k hk h
    obtain ⟨hs, ha, hb⟩ := (hOk s a b).mp ht
    rw [h1] at h
    cases c1 : Nat.beq i 0 <;> rw [c1] at h
    · cases c2 : Nat.beq (i % 2) 0 <;> rw [c2] at h
      · exact iha ha _ _ (fun t ht h => hk _ ((hOk _ _ _).mpr ⟨hs, ht, hb⟩) h) h
      · exact ihb hb _ _ (fun t ht h => hk _ ((hOk _ _ _).mpr ⟨hs, ha, ht⟩) h) h
    · exact hk _ ((hOk _ _ _).mpr ⟨hJ, ha, hb⟩) h

lemma pop_ok {Imp : ℕ → Prop} {G : Prop} {pop : List ℕ → (ℕ → List ℕ → Bool) → Bool}
    (h0 : ∀ k, pop [] k = false) (h1 : ∀ J st k, pop (J :: st) k = k J st) {st : List ℕ}
    (hst : ∀ J ∈ st, Imp J) {k : ℕ → List ℕ → Bool}
    (hk : ∀ J st, Imp J → (∀ J ∈ st, Imp J) → k J st = true → G) (h : pop st k = true) : G := by
  cases st with
  | nil => rw [h0] at h; cases h
  | cons J st =>
    rw [h1] at h
    exact hk J st (hst J (by simp)) (fun J hJ => hst J (by simp [hJ])) h

lemma expl_ok {n : ℕ} {Imp : ℕ → Prop} {G : Prop} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b)) {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {conv : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hconv : ∀ {J x y z}, Imp J → x < n → y < n → z < n → Imp (conv J x y z))
    {expl : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (h0 : ∀ x y c J k, expl x y 0 c J k = k c J)
    (h1 : ∀ x y f c J k, expl x y (f + 1) c J k =
      read n c fun z c => force (conv J x y z) fun J => expl x y f c J k)
    {x y : ℕ} (hx : x < n) (hy : y < n) {k : ℕ → ℕ → Bool} (hk : ∀ c J, Imp J → k c J = true → G) :
    ∀ f c J, Imp J → expl x y f c J k = true → G := by
  intro f
  induction f with
  | zero => intro c J hJ h; rw [h0] at h; exact hk c J hJ h
  | succ f ih =>
    intro c J hJ h
    rw [h1, hread, hforce] at h
    exact ih _ _ (hconv hJ hx hy (Nat.mod_lt _ (by omega))) h

lemma pre_ok {n : ℕ} {Imp : ℕ → Prop} {G : Prop} {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {auto : ℕ → ℕ → ℕ → ℕ}
    (hauto : ∀ {J x y}, Imp J → x < n → y < n → Imp (auto x y J))
    {pre : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (hpre : ∀ x y J k, pre x y J k = force (auto x y J) fun J => force (auto y x J) k)
    {x y J : ℕ} (hJ : Imp J) (hx : x < n) (hy : y < n) {k : ℕ → Bool}
    (hk : ∀ J, Imp J → k J = true → G) (h : pre x y J k = true) : G := by
  rw [hpre, hforce, hforce] at h
  exact hk _ (hauto (hauto hJ hx hy) hy hx) h

lemma cnt_ok {G : Prop} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b))
    {cnt : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hcnt : ∀ e b f c k, cnt e b f c k = bif Nat.beq f e then read b c k else k f c)
    {e b f c : ℕ} {k : ℕ → ℕ → Bool} (hk : ∀ f c, k f c = true → G) (h : cnt e b f c k = true) : G := by
  rw [hcnt] at h
  cases c1 : Nat.beq f e <;> rw [c1] at h
  · exact hk _ _ h
  · rw [cond_true, hread] at h; exact hk _ _ h

lemma targ_ok {n q : ℕ} {Imp : ℕ → Prop} {G : Prop} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b)) {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {swp : ℕ → ℕ → ℕ → ℕ}
    (hswp : ∀ {J a b}, Imp J → a < n → b < n → Imp (swp a b J)) {res : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hres : ∀ {t u a b}, Imp t → Imp u → a < n → b < n → Imp (res t u a b))
    {copy : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (hcopy : ∀ u x y a b t k, copy u x y a b t k = force (swp x a u) fun v =>
      force (swp (bif Nat.beq y a then x else y) b v) fun v => force (res t v a b) k)
    {targ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (h0 : ∀ u x y c t k, targ u x y 0 c t k = k c t)
    (h1 : ∀ u x y f c t k, targ u x y (f + 1) c t k = read q c fun d c =>
      bif Nat.blt d n then copy u x y d y t fun t => targ u x y f c t k else
      bif Nat.blt d (2 * n) then copy u x y x (d - n) t fun t => targ u x y f c t k else
      read n c fun a c => read n c fun b c => copy u x y a b t fun t => targ u x y f c t k)
    {u x y : ℕ} (hu : Imp u) (hx : x < n) (hy : y < n) {k : ℕ → ℕ → Bool}
    (hk : ∀ c J, Imp J → k c J = true → G) :
    ∀ f c t, Imp t → targ u x y f c t k = true → G := by
  have md : ∀ m, m % n < n := fun m => Nat.mod_lt _ (by omega)
  have cp : ∀ {a b t : ℕ} {k : ℕ → Bool}, a < n → b < n → Imp t →
      copy u x y a b t k = true → ∃ t', Imp t' ∧ k t' = true := by
    intro a b t k ha hb ht h
    rw [hcopy, hforce, hforce, hforce] at h
    refine ⟨_, hres ht (hswp (hswp hu hx ha) ?_ hb) ha hb, h⟩
    cases Nat.beq y a
    · exact hy
    · exact hx
  intro f
  induction f with
  | zero => intro c t ht h; rw [h0] at h; exact hk c t ht h
  | succ f ih =>
    intro c t ht h
    rw [h1, hread] at h
    cases c1 : Nat.blt (c % q) n <;> rw [c1] at h
    · cases c2 : Nat.blt (c % q) (2 * n) <;> rw [c2] at h
      · rw [cond_false, cond_false, hread, hread] at h
        obtain ⟨t', ht', h⟩ := cp (md _) (md _) ht h
        exact ih _ _ ht' h
      · rw [Nat.blt_eq] at c2
        obtain ⟨t', ht', h⟩ := cp hx (by omega) ht h
        exact ih _ _ ht' h
    · rw [Nat.blt_eq] at c1
      obtain ⟨t', ht', h⟩ := cp c1 hy ht h
      exact ih _ _ ht' h

lemma top_ok {force : ℕ → (ℕ → Bool) → Bool} (hforce : ∀ N k, force N k = k N)
    {top : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool} (h0 : ∀ J d k, top 0 J d k = k d)
    (h1 : ∀ i J d k, top (i + 1) J d k = force (J >>> (1 <<< i)) fun H =>
      bif Nat.beq H 0 then top i J d k else force (d + 1 <<< i) fun d => top i H d k) :
    ∀ i J d k, ∃ d', top i J d k = k d' := by
  intro i
  induction i with
  | zero => exact fun J d k => ⟨d, h0 J d k⟩
  | succ i ih =>
    intro J d k
    rw [h1, hforce]
    cases Nat.beq (J >>> (1 <<< i)) 0
    · rw [cond_false, hforce]; exact ih _ _ _
    · exact ih _ _ _

lemma pair_ok {n q half : ℕ} (hn : 0 < n) {G : Prop} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b)) {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {top : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (htop : ∀ i J d k, ∃ d', top i J d k = k d') {s : ℕ}
    {pair : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool}
    (hpair : ∀ g c u t k, pair g c u t k = bif Nat.beq g 1 then
      force ((u >>> q) &&& (t % half)) fun J => top s J 0 fun d =>
        read n d fun y d => read n d fun x _ => k x y c
      else read n c fun x c => read n c fun y c => k x y c)
    {g c u t : ℕ} {k : ℕ → ℕ → ℕ → Bool} (hk : ∀ x y c, x < n → y < n → k x y c = true → G)
    (h : pair g c u t k = true) : G := by
  rw [hpair] at h
  cases c1 : Nat.beq g 1 <;> rw [c1] at h
  · rw [cond_false, hread, hread] at h
    exact hk _ _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
  · rw [cond_true, hforce] at h
    obtain ⟨d, e⟩ := htop s ((u >>> q) &&& (t % half)) 0 fun d =>
      read n d fun y d => read n d fun x _ => k x y c
    rw [e, hread, hread] at h
    exact hk _ _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h

lemma cover_ok {n : ℕ} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b)) {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {no : ℕ → ℕ → ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    {clean : ℕ → ℕ → Bool}
    {cover : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (h0 : ∀ a b J c R k, cover a b J 0 c R k = k c R)
    (h1 : ∀ a b J z c R k, cover a b J (z + 1) c R k = read 4 c fun d c =>
      bif Nat.beq d 0 then force (R ||| no a z) fun R => cover a b J z c R k else
      bif Nat.beq d 1 then force (R ||| no b z) fun R => cover a b J z c R k else
      bif Nat.beq d 2 then bif clean J z then cover a b J z c R k else false else
      bif Nat.beq z a || Nat.beq z b then cover a b J z c R k else false)
    {a b J : ℕ} {k : ℕ → ℕ → Bool} : ∀ i c R, cover a b J i c R k = true →
      ∃ c' R', k c' R' = true ∧ (∀ j, R.testBit j = true → R'.testBit j = true) ∧
        ∀ z < i, R'.testBit (n * a + z) = true ∨ R'.testBit (n * b + z) = true ∨
          clean J z = true ∨ z = a ∨ z = b := by
  intro i
  induction i with
  | zero => intro c R h; rw [h0] at h; exact ⟨c, R, h, fun _ h => h, fun z hz => by omega⟩
  | succ i ih =>
    intro c R h
    rw [h1, hread] at h
    have last : ∀ {R1 : ℕ}, (∀ j, R.testBit j = true → R1.testBit j = true) →
        (∀ R' : ℕ, (∀ j, R1.testBit j = true → R'.testBit j = true) →
          R'.testBit (n * a + i) = true ∨ R'.testBit (n * b + i) = true ∨
          clean J i = true ∨ i = a ∨ i = b) → cover a b J i (c / 4) R1 k = true →
        ∃ c' R', k c' R' = true ∧ (∀ j, R.testBit j = true → R'.testBit j = true) ∧
          ∀ z < i + 1, R'.testBit (n * a + z) = true ∨ R'.testBit (n * b + z) = true ∨
            clean J z = true ∨ z = a ∨ z = b := by
      intro R1 e1 e2 e3
      obtain ⟨c', R', f1, f2, f3⟩ := ih _ _ e3
      refine ⟨c', R', f1, fun j hj => f2 j (e1 j hj), fun z hz => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hz | rfl
      · exact f3 z hz
      · exact e2 R' f2
    have bt : ∀ x, (R ||| no x i).testBit (n * x + i) = true := fun x =>
      lor_bit.mpr (Or.inr ((no_bit hno).mpr (Or.inl rfl)))
    cases c1 : Nat.beq (c % 4) 0 <;> rw [c1] at h
    · cases c2 : Nat.beq (c % 4) 1 <;> rw [c2] at h
      · cases c3 : Nat.beq (c % 4) 2 <;> rw [c3] at h
        · cases c4 : (Nat.beq i a || Nat.beq i b) <;> rw [c4] at h
          · cases h
          · rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at c4
            exact last (fun j hj => hj) (fun _ _ => Or.inr (Or.inr (Or.inr c4))) h
        · cases c4 : clean J i <;> rw [c4] at h
          · cases h
          · exact last (fun j hj => hj) (fun _ _ => Or.inr (Or.inr (Or.inl c4))) h
      · rw [cond_true, cond_false, hforce] at h
        exact last (fun j hj => lor_bit.mpr (Or.inl hj)) (fun R' h' => Or.inr (Or.inl (h' _ (bt b)))) h
    · rw [cond_true, hforce] at h
      exact last (fun j hj => lor_bit.mpr (Or.inl hj)) (fun R' h' => Or.inl (h' _ (bt a))) h

lemma place_ok {n : ℕ} {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop}
    {get : BinaryTree ℕ → ℕ → (ℕ → Bool) → Bool}
    (hget : ∀ {k : ℕ → Bool} (_ : ∀ J, Imp J → k J = true → G) t (_ : Ok t) i, get t i k = true → G)
    {relab : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hrelab : ∀ r {k : ℕ → ℕ → Bool} (_ : ∀ c J, Imp J → k c J = true → G) m (_ : m ≤ n) c J (_ : Imp J),
      relab r m c J k = true → G)
    {place : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hplace : ∀ r m i c st tr ix k, place r m i c st tr ix k =
      get tr i fun J => relab r m c J fun c J => k c (J :: st) tr ix)
    {r m i c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ} (hm : m ≤ n) (hst : ∀ J ∈ st, Imp J) (htr : Ok tr)
    {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
    (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
    (h : place r m i c st tr ix k = true) : G := by
  rw [hplace] at h
  refine hget (fun J hJ h => ?_) tr htr i h
  refine hrelab r (fun c J hJ h => ?_) m hm c J hJ h
  exact hk _ _ _ _ (List.forall_mem_cons.mpr ⟨hJ, hst⟩) htr h

lemma opC_ok {q v : ℕ} {n : ℕ} {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop}
    {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (hread : ∀ b c k, read b c k = k (c % b) (c / b))
    {force : ℕ → (ℕ → Bool) → Bool} (hforce : ∀ N k, force N k = k N)
    {pop : List ℕ → (ℕ → List ℕ → Bool) → Bool}
    (hpop : ∀ {st : List ℕ} (_ : ∀ J ∈ st, Imp J) {k : ℕ → List ℕ → Bool}
      (_ : ∀ J st, Imp J → (∀ J ∈ st, Imp J) → k J st = true → G), pop st k = true → G)
    {pair : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool}
    (hpair : ∀ {g c u t} {k : ℕ → ℕ → ℕ → Bool} (_ : ∀ x y c, x < n → y < n → k x y c = true → G),
      pair g c u t k = true → G)
    {pre : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (hpre : ∀ {x y J} (_ : Imp J) (_ : x < n) (_ : y < n) {k : ℕ → Bool}
      (_ : ∀ J, Imp J → k J = true → G), pre x y J k = true → G)
    {cnt : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hcnt : ∀ {e b f c} {k : ℕ → ℕ → Bool} (_ : ∀ f c, k f c = true → G), cnt e b f c k = true → G)
    {expl : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hexpl : ∀ {x y} (_ : x < n) (_ : y < n) {k : ℕ → ℕ → Bool}
      (_ : ∀ c J, Imp J → k c J = true → G) f c J (_ : Imp J), expl x y f c J k = true → G)
    {res : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hres : ∀ {t u a b}, Imp t → Imp u → a < n → b < n → Imp (res t u a b))
    {targ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (htarg : ∀ {u x y} (_ : Imp u) (_ : x < n) (_ : y < n) {k : ℕ → ℕ → Bool}
      (_ : ∀ c J, Imp J → k c J = true → G) f c t (_ : Imp t), targ u x y f c t k = true → G)
    {opC : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hopC : ∀ c st tr ix k, opC c st tr ix k = pop st fun u st => pop st fun t st =>
      read v c fun h c => pair (h / 4 % 2) c u t fun x y c => pre x y u fun u =>
      cnt 1 n (h % 2) c fun f c => expl x y f c u fun c u =>
      cnt 1 n (h / 2 % 2) c fun f c => expl y x f c u fun c u =>
      force (res t u x y) fun t => cnt 6 q (h / 8) c fun f c =>
      targ u x y f c t fun c t => k c (t :: st) tr ix)
    {c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ} (hst : ∀ J ∈ st, Imp J) (htr : Ok tr)
    {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
    (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
    (h : opC c st tr ix k = true) : G := by
  rw [hopC] at h
  refine hpop hst (fun u st hu hst h => ?_) h
  refine hpop hst (fun t st ht hst h => ?_) h
  rw [hread] at h
  refine hpair (fun x y c hx hy h => ?_) h
  refine hpre hu hx hy (fun u hu h => ?_) h
  refine hcnt (fun f c h => ?_) h
  refine hexpl hx hy (fun c u hu h => ?_) f c u hu h
  refine hcnt (fun f c h => ?_) h
  refine hexpl hy hx (fun c u hu h => ?_) f c u hu h
  rw [hforce] at h
  refine hcnt (fun f c h => ?_) h
  refine htarg hu hx hy (fun c t ht h => ?_) f c _ (hres ht hu hx hy) h
  exact hk _ _ _ _ (List.forall_mem_cons.mpr ⟨ht, hst⟩) htr h

lemma opM_ok {n : ℕ} (hn : 0 < n) {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop}
    {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (hread : ∀ b c k, read b c k = k (c % b) (c / b))
    {force : ℕ → (ℕ → Bool) → Bool} (hforce : ∀ N k, force N k = k N)
    {pop : List ℕ → (ℕ → List ℕ → Bool) → Bool}
    (hpop : ∀ {st : List ℕ} (_ : ∀ J ∈ st, Imp J) {k : ℕ → List ℕ → Bool}
      (_ : ∀ J st, Imp J → (∀ J ∈ st, Imp J) → k J st = true → G), pop st k = true → G)
    {pre : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (hpre : ∀ {x y J} (_ : Imp J) (_ : x < n) (_ : y < n) {k : ℕ → Bool}
      (_ : ∀ J, Imp J → k J = true → G), pre x y J k = true → G)
    {expl : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hexpl : ∀ {x y} (_ : x < n) (_ : y < n) {k : ℕ → ℕ → Bool}
      (_ : ∀ c J, Imp J → k c J = true → G) f c J (_ : Imp J), expl x y f c J k = true → G)
    {no ed clr : ℕ → ℕ → ℕ} {clean : ℕ → ℕ → Bool}
    {cover : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hcover : ∀ {u a b w c : ℕ} {k : ℕ → ℕ → Bool}, Imp u → a < n → b < n → w < n → a ≠ b → a ≠ w → b ≠ w →
      clean (clr (clr u (ed a w)) (ed b w)) w = true →
      cover a b (clr (clr u (ed a w)) (ed b w)) n c
        (clr (clr u (ed a w)) (ed b w) ||| no a b) k = true → ∃ c' R, Imp R ∧ k c' R = true)
    {opM : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hopM : ∀ c st tr ix k, opM c st tr ix k = pop st fun u st =>
      read n c fun a c => read n c fun b c => read n c fun w c => pre a w u fun u => pre b w u fun u =>
      read n c fun f c => expl a w f c u fun c u => read n c fun f c => expl b w f c u fun c u =>
      force (clr (clr u (ed a w)) (ed b w)) fun J =>
      bif clean J w && (!Nat.beq a b && (!Nat.beq a w && !Nat.beq b w)) then
        cover a b J n c (J ||| no a b) fun c R => k c (R :: st) tr ix else false)
    {c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ} (hst : ∀ J ∈ st, Imp J) (htr : Ok tr)
    {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
    (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
    (h : opM c st tr ix k = true) : G := by
  rw [hopM] at h
  refine hpop hst (fun u st hu hst h => ?_) h
  rw [hread, hread, hread] at h
  have ha := Nat.mod_lt c hn
  have hb := Nat.mod_lt (c / n) hn
  have hw := Nat.mod_lt (c / n / n) hn
  revert h
  generalize c % n = a at ha ⊢
  generalize c / n % n = b at hb ⊢
  generalize c / n / n % n = w at hw ⊢
  intro h
  refine hpre hu ha hw (fun u hu h => ?_) h
  refine hpre hu hb hw (fun u hu h => ?_) h
  rw [hread] at h
  refine hexpl ha hw (fun c u hu h => ?_) _ _ u hu h
  rw [hread] at h
  refine hexpl hb hw (fun c u hu h => ?_) _ _ u hu h
  rw [hforce] at h
  cases hc : (clean (clr (clr u (ed a w)) (ed b w)) w &&
      (!Nat.beq a b && (!Nat.beq a w && !Nat.beq b w))) <;> rw [hc] at h
  · cases h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    have ne : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by
      rw [e, Nat.beq_refl] at h; cases h
    obtain ⟨c', R, hR, h⟩ := hcover hu ha hb hw (ne hc.2.1) (ne hc.2.2.1) (ne hc.2.2.2) hc.1 h
    exact hk _ _ _ _ (List.forall_mem_cons.mpr ⟨hR, hst⟩) htr h

lemma step_ok {n : ℕ} (hn : 0 < n) {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop}
    {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (hread : ∀ b c k, read b c k = k (c % b) (c / b))
    {force : ℕ → (ℕ → Bool) → Bool} (hforce : ∀ N k, force N k = k N)
    {pop : List ℕ → (ℕ → List ℕ → Bool) → Bool}
    (hpop : ∀ {st : List ℕ} (_ : ∀ J ∈ st, Imp J) {k : ℕ → List ℕ → Bool}
      (_ : ∀ J st, Imp J → (∀ J ∈ st, Imp J) → k J st = true → G), pop st k = true → G)
    {put : ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → Bool) → Bool}
    (hput : ∀ {J} (_ : Imp J) t (_ : Ok t) i (k : BinaryTree ℕ → Bool) (_ : ∀ t, Ok t → k t = true → G),
      put J t i k = true → G)
    {conv : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hconv : ∀ {J x y z}, Imp J → x < n → y < n → z < n → Imp (conv J x y z))
    {place : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    {opC opM opX : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hopX : ∀ c st tr ix k, opX c st tr ix k = read 4 c fun o c =>
      bif Nat.beq o 0 then
        pop st fun J _ => put J tr ix fun tr => force (ix + 1) fun ix => k c st tr ix else
      bif Nat.beq o 1 then pop st fun J st => read n c fun x c => read n c fun y c => read n c fun z c =>
        force (conv J x y z) fun J => k c (J :: st) tr ix else
      bif Nat.beq o 2 then opM c st tr ix k else pop st fun _ st => k c st tr ix)
    {P m l : ℕ} {step : ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hstep : ∀ c st tr ix k, step P m c st tr ix k = read 4 c fun o c =>
      bif Nat.beq o 0 then read P c fun i c => place 1 m i c st tr ix k else
      bif Nat.beq o 1 then opC c st tr ix k else
      bif Nat.beq o 2 then read ix c fun i c => place 2 l i c st tr ix k else opX c st tr ix k)
    {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
    (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
    {c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ} (hst : ∀ J ∈ st, Imp J) (htr : Ok tr)
    (hplace1 : ∀ i c, place 1 m i c st tr ix k = true → G)
    (hplace2 : ∀ i c, place 2 l i c st tr ix k = true → G)
    (hopC : ∀ c, opC c st tr ix k = true → G) (hopM : ∀ c, opM c st tr ix k = true → G)
    (h : step P m c st tr ix k = true) : G := by
  have md : ∀ m, m % n < n := fun m => Nat.mod_lt _ hn
  rw [hstep, hread] at h
  cases c1 : Nat.beq (c % 4) 0 <;> rw [c1] at h
  swap
  · rw [cond_true, hread] at h; exact hplace1 _ _ h
  cases c2 : Nat.beq (c % 4) 1 <;> rw [c2] at h
  swap
  · exact hopC _ h
  cases c3 : Nat.beq (c % 4) 2 <;> rw [c3] at h
  swap
  · rw [cond_false, cond_false, cond_true, hread] at h; exact hplace2 _ _ h
  rw [cond_false, cond_false, cond_false, hopX, hread] at h
  generalize c / 4 % 4 = o at h
  generalize c / 4 / 4 = c at h
  cases c1 : Nat.beq o 0 <;> rw [c1] at h
  swap
  · refine hpop hst (fun J _ hJ _ h => ?_) h
    refine hput hJ tr htr ix _ (fun t ht h => ?_) h
    rw [hforce] at h
    exact hk _ _ _ _ hst ht h
  cases c2 : Nat.beq o 1 <;> rw [c2] at h
  swap
  · refine hpop hst (fun J st hJ hst h => ?_) h
    rw [hread, hread, hread, hforce] at h
    exact hk _ _ _ _ (List.forall_mem_cons.mpr ⟨hconv hJ (md _) (md _) (md _), hst⟩) htr h
  cases c3 : Nat.beq o 2 <;> rw [c3] at h
  · exact hpop hst (fun _ st _ hst h => hk _ _ _ _ hst htr h) h
  · exact hopM _ h

lemma run_ok {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop} {P m : ℕ}
    {step : ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hstep : ∀ {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (_ : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
      {c ix st tr}, (∀ J ∈ st, Imp J) → Ok tr → step P m c st tr ix k = true → G)
    {run : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (h0 : ∀ c st tr ix k, run P m 0 c st tr ix k = false)
    (h1 : ∀ f c st tr ix k, run P m (f + 1) c st tr ix k = bif Nat.beq c 1 then k c st tr ix else
      step P m c st tr ix fun c st tr ix => run P m f c st tr ix k)
    {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
    (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G) :
    ∀ f c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → run P m f c st tr ix k = true → G := by
  intro f
  induction f with
  | zero => intro c st tr ix _ _ h; rw [h0] at h; cases h
  | succ f ih =>
    intro c st tr ix hst htr h
    rw [h1] at h
    cases c1 : Nat.beq c 1 <;> rw [c1] at h
    · exact hstep (fun c st tr ix hst htr h => ih c st tr ix hst htr h) hst htr h
    · exact hk _ _ _ _ hst htr h

lemma runs_ok {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop} {P m l : ℕ}
    {run : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hrun : ∀ {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (_ : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
      f c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → run P m f c st tr ix k = true → G)
    {runs : ℕ → ℕ → List ℕ → List ℕ → BinaryTree ℕ → ℕ → (List ℕ → Bool) → Bool}
    (h0 : ∀ st tr ix k, runs P m [] st tr ix k = k st)
    (h1 : ∀ c cs st tr ix k, runs P m (c :: cs) st tr ix k =
      run P m l c st tr ix fun _ st tr ix => runs P m cs st tr ix k)
    {k : List ℕ → Bool} (hk : ∀ st, (∀ J ∈ st, Imp J) → k st = true → G) :
    ∀ cs st tr ix, (∀ J ∈ st, Imp J) → Ok tr → runs P m cs st tr ix k = true → G := by
  intro cs
  induction cs with
  | nil => intro st tr ix hst _ h; rw [h0] at h; exact hk st hst h
  | cons c cs ih =>
    intro st tr ix hst htr h
    rw [h1] at h
    exact hrun (fun _ st tr ix hst htr h => ih st tr ix hst htr h) _ _ _ _ _ hst htr h

lemma load_ok {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop}
    {force : ℕ → (ℕ → Bool) → Bool} (hforce : ∀ N k, force N k = k N)
    {put : ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → Bool) → Bool}
    (hput : ∀ {J} (_ : Imp J) t (_ : Ok t) i (k : BinaryTree ℕ → Bool) (_ : ∀ t, Ok t → k t = true → G),
      put J t i k = true → G)
    {load : List ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → ℕ → Bool) → Bool}
    (h0 : ∀ tr ix k, load [] tr ix k = k tr ix)
    (h1 : ∀ J l tr ix k, load (J :: l) tr ix k =
      force J fun J => put J tr ix fun tr => force (ix + 1) fun ix => load l tr ix k)
    {k : BinaryTree ℕ → ℕ → Bool} (hk : ∀ tr ix, Ok tr → k tr ix = true → G) :
    ∀ l tr ix, (∀ J ∈ l, Imp J) → Ok tr → load l tr ix k = true → G := by
  intro l
  induction l with
  | nil => intro tr ix _ htr h; rw [h0] at h; exact hk _ _ htr h
  | cons J l ih =>
    intro tr ix hl htr h
    rw [h1, hforce] at h
    refine hput (hl J (by simp)) tr htr ix _ (fun t ht h => ?_) h
    rw [hforce] at h
    exact ih _ _ (fun J hJ => hl J (by simp [hJ])) ht h

/-- A state that contains an impossible state is impossible. -/
lemma sub_imp {X : Type} {L : X → ℕ → Prop} {Imp : ℕ → Prop}
    (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i) {s r : ℕ}
    (h : Nat.beq (s ||| r) r = true) (hs : Imp s) : Imp r := by
  rw [Nat.beq_eq] at h
  refine (hI r).mpr fun f => ?_
  obtain ⟨i, hi, hin⟩ := (hI s).mp hs f
  exact ⟨i, by rw [← h]; exact lor_bit.mpr (Or.inl hi), hin⟩

lemma eqv_ok {Imp : ℕ → Prop} {e : ℕ → ℕ → Bool} (he : ∀ s r, e s r = true → Imp s → Imp r) :
    ∀ st rs : List ℕ, (∀ J ∈ st, Imp J) → List.isEqv st rs e = true → ∀ J ∈ rs, Imp J
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | s :: st, r :: rs, hs, h => by
    rw [List.isEqv, Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨he s r h.1 (hs s (by simp)),
      eqv_ok he st rs (fun J hJ => hs J (by simp [hJ])) h.2⟩

/- #### The main theorem -/

/-- **Soundness.** `C` is a triangle-free graph on `n` vertices in which any ed non-adjacent vertices have a common
neighbour; `U p` (for `p < r`) are sets of vertices (colours) and `F p` are statements (side conditions).
A state `J` lists non-edges, edges, colours and side conditions; `Imp J` says that `J` is impossible: no labelling of the
vertices by `0, …, n - 1` makes everything in `J` true. If the states `S` are impossible (forbidden patterns, or states
refuted elsewhere) and the checker accepts the certificate `cs` with the final states `rs`, then all states `rs` are
impossible. The other hypotheses are the defining equations of the functions in `Defs.lean`. -/
theorem sound {V : Type} {n q r w half : ℕ} (hn : 0 < n) (hq : q = n * n) (hw : w = 2 ^ n)
    -- the graph and the meaning of a state
    (C : SimpleGraph V) (hC : C.CliqueFree 3)
    (hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w)
    (U : ℕ → V → Prop) (F : ℕ → Prop) (Imp : ℕ → Prop)
    (hImp : ∀ J, Imp J ↔ ¬ ∃ f : Fin n ≃ V,
      (∀ x y : Fin n, J.testBit (n * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin n, J.testBit (q + (n * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < r, ∀ y : Fin n, J.testBit (2 * q + (n * p + y)) = true → U p (f y)) ∧
      ∀ p, J.testBit (2 * q + n * r + p) = true → F p)
    -- the masks
    {rowM colE colM : ℕ} (hrowM : rowM < 2 ^ (2 * q) ∧ ∀ i < 2 * q, rowM.testBit i =
      (Nat.blt i n || (Nat.ble q i && Nat.blt i (q + n))))
    (hcolE : colE < 2 ^ q ∧ ∀ i < q, colE.testBit i = Nat.beq (i % n) 0)
    (hcolM : colM < 2 ^ (2 * q + n * r) ∧ ∀ i < 2 * q + n * r, colM.testBit i = Nat.beq (i % n) 0)
    -- the functions
    {force : ℕ → (ℕ → Bool) → Bool} (force0 : ∀ k, force 0 k = k 0)
    (force1 : ∀ m k, force (m + 1) k = k (m + 1))
    {cas : {α : Type} → Bool → α → α → α} (cas0 : ∀ {α : Type} (x y : α), cas false x y = y)
    (cas1 : ∀ {α : Type} (x y : α), cas true x y = x)
    {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (read1 : ∀ b c k, read b c k = force (c % b) fun d => force (c / b) fun c => k d c)
    {no ed clr : ℕ → ℕ → ℕ} (no1 : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (ed1 : ∀ a b, ed a b = no a b <<< q) (clr1 : ∀ J d, clr J d = J ^^^ (J &&& d))
    {res conv : ℕ → ℕ → ℕ → ℕ → ℕ} (res1 : ∀ t u a b, res t u a b = clr t (no a b) ||| clr u (ed a b))
    (conv1 : ∀ J x y z, conv J x y z = clr J (no y z) ||| ed x y ||| ed x z)
    {auto : ℕ → ℕ → ℕ → ℕ} (auto1 : ∀ x y J, auto x y J =
      clr J ((((J >>> (q + n * x)) &&& (J >>> (n * y))) % w) <<< (n * y) |||
        ((J >>> (q + x)) &&& (J >>> y) &&& colE) <<< y) ||| ed x y)
    {dsw : ℕ → ℕ → ℕ → ℕ → ℕ} (dsw1 : ∀ m a b J, dsw m a b J = J ^^^
      ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< a ^^^ (((J >>> a) ^^^ (J >>> b)) &&& m) <<< b))
    {swp : ℕ → ℕ → ℕ → ℕ} (swp1 : ∀ a b J, swp a b J =
      cas (Nat.beq a b) J (dsw colM a b (dsw rowM (n * a) (n * b) J)))
    {relab : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (relab0 : ∀ r c J k, relab r 0 c J k = k c J)
    (relab1 : ∀ r i c J k, relab r (i + 1) c J k = read r c fun g c => cas (Nat.beq g 0)
      (read (n - i) c fun d c => force (swp i (i + d) J) fun J => relab r i c J k) (relab r i c J k))
    {get : BinaryTree ℕ → ℕ → (ℕ → Bool) → Bool} (get0 : ∀ i k, get .nil i k = false)
    (get1 : ∀ s a b i k, get (.node s a b) i k = cas (Nat.beq i 0) (k s)
      (cas (Nat.beq (i % 2) 0) (get b (i / 2 - 1) k) (get a (i / 2) k)))
    {put : ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → Bool) → Bool}
    (put0 : ∀ J i k, put J .nil i k = k (.node J .nil .nil))
    (put1 : ∀ J s a b i k, put J (.node s a b) i k = cas (Nat.beq i 0) (k (.node J a b))
      (cas (Nat.beq (i % 2) 0) (put J b (i / 2 - 1) fun b => k (.node s a b)) <|
      put J a (i / 2) fun a => k (.node s a b)))
    {pop : List ℕ → (ℕ → List ℕ → Bool) → Bool} (pop0 : ∀ k, pop [] k = false)
    (pop1 : ∀ J st k, pop (J :: st) k = k J st)
    {expl : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (expl0 : ∀ x y c J k, expl x y 0 c J k = k c J)
    (expl1 : ∀ x y f c J k, expl x y (f + 1) c J k =
      read n c fun z c => force (conv J x y z) fun J => expl x y f c J k)
    {pre : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (pre1 : ∀ x y J k, pre x y J k = force (auto x y J) fun J => force (auto y x J) k)
    {cnt : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (cnt1 : ∀ e b f c k, cnt e b f c k = cas (Nat.beq f e) (read b c k) (k f c))
    {copy : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (copy1 : ∀ u x y a b t k, copy u x y a b t k = force (swp x a u) fun v =>
      force (swp (cas (Nat.beq y a) x y) b v) fun v => force (res t v a b) k)
    {targ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (targ0 : ∀ u x y c t k, targ u x y 0 c t k = k c t)
    {v : ℕ} (targ1 : ∀ u x y f c t k, targ u x y (f + 1) c t k = read v c fun d c =>
      cas (Nat.blt d n) (copy u x y d y t fun t => targ u x y f c t k) <|
      cas (Nat.blt d (2 * n)) (copy u x y x (d - n) t fun t => targ u x y f c t k) <|
      read n c fun a c => read n c fun b c => copy u x y a b t fun t => targ u x y f c t k)
    {top : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool} (top0 : ∀ J d k, top 0 J d k = k d)
    (top1 : ∀ i J d k, top (i + 1) J d k = force (J >>> (1 <<< i)) fun H =>
      cas (Nat.beq H 0) (top i J d k) <|
      force (d + 1 <<< i) fun d => top i H d k)
    {s : ℕ} {pair : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool}
    (pair1 : ∀ g c u t k, pair g c u t k = cas (Nat.beq g 1)
      (force ((u >>> q) &&& (t % half)) fun J => top s J 0 fun d =>
        read n d fun y d => read n d fun x _ => k x y c) (read n c fun x c => read n c fun y c => k x y c))
    {clean : ℕ → ℕ → Bool} (clean1 : ∀ J z, clean J z =
      (Nat.beq ((J >>> (n * z)) &&& rowM) 0 && Nat.beq ((J >>> z) &&& colM) 0))
    {cover : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (cover0 : ∀ a b J c R k, cover a b J 0 c R k = k c R)
    (cover1 : ∀ a b J z c R k, cover a b J (z + 1) c R k = read 4 c fun d c =>
      cas (Nat.beq d 0) (force (R ||| no a z) fun R => cover a b J z c R k) <|
      cas (Nat.beq d 1) (force (R ||| no b z) fun R => cover a b J z c R k) <|
      cas (Nat.beq d 2) (cas (clean J z) (cover a b J z c R k) false) <|
      cas (Nat.beq z a || Nat.beq z b) (cover a b J z c R k) false)
    {place : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (place1 : ∀ r m i c st tr ix k, place r m i c st tr ix k =
      get tr i fun J => relab r m c J fun c J => k c (J :: st) tr ix)
    {opC opM opX : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    {h₀ : ℕ} (opC1 : ∀ c st tr ix k, opC c st tr ix k = pop st fun u st => pop st fun t st =>
      read h₀ c fun h c => pair (h / 4 % 2) c u t fun x y c => pre x y u fun u =>
      cnt 1 n (h % 2) c fun f c => expl x y f c u fun c u =>
      cnt 1 n (h / 2 % 2) c fun f c => expl y x f c u fun c u =>
      force (res t u x y) fun t => cnt 6 q (h / 8) c fun f c =>
      targ u x y f c t fun c t => k c (t :: st) tr ix)
    (opM1 : ∀ c st tr ix k, opM c st tr ix k = pop st fun u st =>
      read n c fun a c => read n c fun b c => read n c fun w c => pre a w u fun u => pre b w u fun u =>
      read n c fun f c => expl a w f c u fun c u => read n c fun f c => expl b w f c u fun c u =>
      force (clr (clr u (ed a w)) (ed b w)) fun J =>
      cas (clean J w && (!Nat.beq a b && (!Nat.beq a w && !Nat.beq b w)))
        (cover a b J n c (J ||| no a b) fun c R => k c (R :: st) tr ix) false)
    (opX1 : ∀ c st tr ix k, opX c st tr ix k = read 4 c fun o c =>
      cas (Nat.beq o 0) (pop st fun J _ => put J tr ix fun tr => force (ix + 1) fun ix => k c st tr ix) <|
      cas (Nat.beq o 1) (pop st fun J st => read n c fun x c => read n c fun y c => read n c fun z c =>
        force (conv J x y z) fun J => k c (J :: st) tr ix) <|
      cas (Nat.beq o 2) (opM c st tr ix k) <|
      pop st fun _ st => k c st tr ix)
    {l : ℕ} (hl : l ≤ n) {step : ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (step1 : ∀ P m c st tr ix k, step P m c st tr ix k = read 4 c fun o c =>
      cas (Nat.beq o 0) (read P c fun i c => place 1 m i c st tr ix k) <|
      cas (Nat.beq o 1) (opC c st tr ix k) <|
      cas (Nat.beq o 2) (read ix c fun i c => place 2 l i c st tr ix k) (opX c st tr ix k))
    {run : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (run0 : ∀ P m c st tr ix k, run P m 0 c st tr ix k = false)
    (run1 : ∀ P m f c st tr ix k, run P m (f + 1) c st tr ix k = cas (Nat.beq c 1) (k c st tr ix)
      (step P m c st tr ix fun c st tr ix => run P m f c st tr ix k))
    {fuel : ℕ} {runs : ℕ → ℕ → List ℕ → List ℕ → BinaryTree ℕ → ℕ → (List ℕ → Bool) → Bool}
    (runs0 : ∀ P m st tr ix k, runs P m [] st tr ix k = k st)
    (runs1 : ∀ P m c cs st tr ix k, runs P m (c :: cs) st tr ix k =
      run P m fuel c st tr ix fun _ st tr ix => runs P m cs st tr ix k)
    {load : List ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → ℕ → Bool) → Bool}
    (load0 : ∀ tr ix k, load [] tr ix k = k tr ix)
    (load1 : ∀ J l tr ix k, load (J :: l) tr ix k =
      force J fun J => put J tr ix fun tr => force (ix + 1) fun ix => load l tr ix k)
    {check : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool}
    (check1 : ∀ P m S cs rs, check P m S cs rs = load S .nil 0 fun tr ix => runs P m cs [] tr ix fun st =>
      List.isEqv st rs fun s r => Nat.beq (s ||| r) r)
    -- the conclusion
    {P m : ℕ} (hm : m ≤ n) {S cs rs : List ℕ} (hS : ∀ J ∈ S, Imp J) (h : check P m S cs rs = true) :
    ∀ J ∈ rs, Imp J := by
  obtain rfl : @cas = @cond := by
    funext α b x y; cases b
    · exact cas0 x y
    · exact cas1 x y
  -- the meaning of fact number `i` under the labelling `f`
  obtain ⟨L, hL⟩ : ∃ L : (Fin n ≃ V) → ℕ → Prop, ∀ f i, L f i ↔
      (∀ x y : Fin n, i = n * x + y → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin n, i = q + (n * x + y) → C.Adj (f x) (f y)) ∧
      (∀ p < r, ∀ y : Fin n, i = 2 * q + (n * p + y) → U p (f y)) ∧
      ∀ p, i = 2 * q + n * r + p → F p := ⟨_, fun _ _ => Iff.rfl⟩
  have lq : ∀ {x y : ℕ}, x < n → y < n → n * x + y < q := fun hx hy => hq ▸ idx_lt hx hy
  have L1 : ∀ f (x y : Fin n), L f (n * x + y) ↔ ¬ C.Adj (f x) (f y) := by
    intro f x y
    have h0 := lq x.isLt y.isLt
    rw [hL]
    refine ⟨fun h => h.1 x y rfl, fun h => ⟨fun x' y' e => ?_, fun x' y' e => by omega,
      fun p _ y' e => by omega, fun p e => by omega⟩⟩
    obtain ⟨e1, e2⟩ := idx y.isLt y'.isLt e
    rw [← Fin.ext e1, ← Fin.ext e2]; exact h
  have L2 : ∀ f (x y : Fin n), L f (q + (n * x + y)) ↔ C.Adj (f x) (f y) := by
    intro f x y
    have h0 := lq x.isLt y.isLt
    rw [hL]
    refine ⟨fun h => h.2.1 x y rfl, fun h => ⟨fun x' y' e => ?_, fun x' y' e => ?_,
      fun p _ y' e => by omega, fun p e => by omega⟩⟩
    · have := lq x'.isLt y'.isLt; omega
    · obtain ⟨e1, e2⟩ := idx y.isLt y'.isLt (by omega : n * x.val + y = n * x' + y')
      rw [← Fin.ext e1, ← Fin.ext e2]; exact h
  have L3 : ∀ f, ∀ p < r, ∀ y : Fin n, L f (2 * q + (n * p + y)) ↔ U p (f y) := by
    intro f p hp y
    have h0 := idx_lt hp y.isLt
    rw [hL]
    refine ⟨fun h => h.2.2.1 p hp y rfl, fun h => ⟨fun x' y' e => ?_, fun x' y' e => ?_,
      fun p' _ y' e => ?_, fun p e => by omega⟩⟩
    · have := lq x'.isLt y'.isLt; omega
    · have := lq x'.isLt y'.isLt; omega
    · obtain ⟨e1, e2⟩ := idx y.isLt y'.isLt (by omega : n * p + y.val = n * p' + y')
      rw [← e1, ← Fin.ext e2]; exact h
  have L4 : ∀ f p, L f (2 * q + n * r + p) ↔ F p := by
    intro f p
    rw [hL]
    refine ⟨fun h => h.2.2.2 p rfl, fun h => ⟨fun x' y' e => ?_, fun x' y' e => ?_,
      fun p' hp' y' e => ?_, fun p' e => ?_⟩⟩
    · have := lq x'.isLt y'.isLt; omega
    · have := lq x'.isLt y'.isLt; omega
    · have := idx_lt hp' y'.isLt; omega
    · rw [← show p = p' by omega]; exact h
  have hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i := by
    intro J
    rw [hImp, not_exists]
    refine forall_congr' fun f => ?_
    rw [← not_iff_not, not_not]
    push Not
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ i hi
      rw [hL]
      exact ⟨fun x y e => h1 x y (e ▸ hi), fun x y e => h2 x y (e ▸ hi),
        fun p hp y e => h3 p hp y (e ▸ hi), fun p e => h4 p (e ▸ hi)⟩
    · exact fun h => ⟨fun x y hb => (L1 f x y).mp (h _ hb), fun x y hb => (L2 f x y).mp (h _ hb),
        fun p hp y hb => (L3 f p hp y).mp (h _ hb), fun p hb => (L4 f p).mp (h _ hb)⟩
  -- the facts about labelled graphs that the rules use
  have hN : ∀ f, ∀ x < n, ∀ y < n, (L f (n * x + y) ↔ ¬ L f (q + (n * x + y))) :=
    fun f x hx y hy => (L1 f ⟨x, hx⟩ ⟨y, hy⟩).trans (not_congr (L2 f ⟨x, hx⟩ ⟨y, hy⟩).symm)
  have hY : ∀ f, ∀ x < n, ∀ y < n, L f (q + (n * x + y)) → L f (q + (n * y + x)) :=
    fun f x hx y hy h => (L2 f ⟨y, hy⟩ ⟨x, hx⟩).mpr ((L2 f ⟨x, hx⟩ ⟨y, hy⟩).mp h).symm
  have hT : ∀ f, ∀ x < n, ∀ y < n, ∀ z < n,
      L f (q + (n * x + y)) → L f (q + (n * x + z)) → ¬ L f (q + (n * y + z)) := by
    classical
    exact fun f x hx y hy z hz h1 h2 h3 => hC _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(L2 f ⟨x, hx⟩ ⟨y, hy⟩).mp h1, (L2 f ⟨x, hx⟩ ⟨z, hz⟩).mp h2, (L2 f ⟨y, hy⟩ ⟨z, hz⟩).mp h3⟩)
  have hM' : ∀ f, ∀ a < n, ∀ b < n, a ≠ b → ¬ L f (q + (n * a + b)) →
      ∃ w < n, L f (q + (n * a + w)) ∧ L f (q + (n * b + w)) := by
    intro f a ha b hb hab h
    obtain ⟨z, h1, h2⟩ := hM (f ⟨a, ha⟩) (f ⟨b, hb⟩) (fun e => hab (Fin.mk.inj (f.injective e)))
      fun h' => h ((L2 f ⟨a, ha⟩ ⟨b, hb⟩).mpr h')
    refine ⟨f.symm z, (f.symm z).isLt, (L2 f ⟨a, ha⟩ _).mpr ?_, (L2 f ⟨b, hb⟩ _).mpr ?_⟩ <;>
      rwa [Equiv.apply_symm_apply]
  have hW : ∀ f, ∀ a < n, ∀ b < n, ∃ g,
      (∀ x < n, ∀ y < n, L f (n * Equiv.swap a b x + Equiv.swap a b y) → L g (n * x + y)) ∧
      (∀ x < n, ∀ y < n, L f (q + (n * Equiv.swap a b x + Equiv.swap a b y)) → L g (q + (n * x + y))) ∧
      (∀ p < r, ∀ y < n, L f (2 * q + (n * p + Equiv.swap a b y)) → L g (2 * q + (n * p + y))) ∧
      ∀ p, L f (2 * q + n * r + p) → L g (2 * q + n * r + p) := by
    intro f a ha b hb
    have e : ∀ x (hx : x < n), (Equiv.swap (⟨a, ha⟩ : Fin n) ⟨b, hb⟩ ⟨x, hx⟩).val = Equiv.swap a b x := by
      intro x hx
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      simp only [Fin.mk.injEq]
      split_ifs <;> rfl
    refine ⟨(Equiv.swap (⟨a, ha⟩ : Fin n) ⟨b, hb⟩).trans f, fun x hx y hy h => ?_, fun x hx y hy h => ?_,
      fun p hp y hy h => ?_, fun p h => (L4 _ p).mpr ((L4 f p).mp h)⟩
    · rw [← e x hx, ← e y hy] at h; exact (L1 _ ⟨x, hx⟩ ⟨y, hy⟩).mpr ((L1 f _ _).mp h)
    · rw [← e x hx, ← e y hy] at h; exact (L2 _ ⟨x, hx⟩ ⟨y, hy⟩).mpr ((L2 f _ _).mp h)
    · rw [← e y hy] at h; exact (L3 _ p hp ⟨y, hy⟩).mpr ((L3 f p hp _).mp h)
  -- the masks
  have below : ∀ {M b i : ℕ}, M < 2 ^ b → M.testBit i = true → i < b := by
    intro M b i hM hi
    by_contra hlt
    rw [Nat.testBit_lt_two_pow (hM.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hlt)))] at hi
    cases hi
  have hnq : n ≤ q := hq ▸ Nat.le_mul_self n
  have mrow : ∀ i, rowM.testBit i = true ↔ i < n ∨ (q ≤ i ∧ i < q + n) := by
    intro i
    by_cases hi : i < 2 * q
    · rw [hrowM.2 i hi, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.ble_eq]
    · exact iff_of_false (fun h => hi (below hrowM.1 h)) (by omega)
  have mcolE : ∀ i, colE.testBit i = true → ∃ z < n, i = n * z := by
    intro i h
    have hi := below hcolE.1 h
    rw [hcolE.2 i hi, Nat.beq_eq] at h
    exact ⟨i / n, Nat.div_lt_of_lt_mul (hq ▸ hi), (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm⟩
  have hB : n * (2 * n + r) = 2 * q + n * r := by rw [hq]; ring
  have mcolM : ∀ i, colM.testBit i = true ↔ ∃ R < 2 * n + r, i = n * R := by
    intro i
    constructor
    · intro h
      have hi := below hcolM.1 h
      rw [hcolM.2 i hi, Nat.beq_eq] at h
      exact ⟨i / n, Nat.div_lt_of_lt_mul (hB ▸ hi), (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm⟩
    · rintro ⟨R, hR, rfl⟩
      have := idx_lt hR hn
      rw [hcolM.2 _ (by omega), Nat.beq_eq, Nat.mul_mod_right]
  -- the rules
  have hforce := force_spec force0 force1
  have hread : ∀ b c k, read b c k = k (c % b) (c / b) := fun b c k => by rw [read1, hforce, hforce]
  have hres : ∀ {t u a b}, Imp t → Imp u → a < n → b < n → Imp (res t u a b) :=
    res_imp hN hY hI no1 ed1 clr1 res1
  have hconv : ∀ {J x y z}, Imp J → x < n → y < n → z < n → Imp (conv J x y z) :=
    conv_imp hN hT hI no1 ed1 clr1 conv1
  have hauto : ∀ {J x y}, Imp J → x < n → y < n → Imp (auto x y J) :=
    auto_imp hq hw hN hY hT hI no1 ed1 clr1 mcolE auto1
  have hswp : ∀ {J a b}, Imp J → a < n → b < n → Imp (swp a b J) :=
    swp_imp hq hW hI mrow mcolM dsw1 swp1
  -- the interpreter
  obtain ⟨Ok, ok0, ok1⟩ : ∃ Ok : BinaryTree ℕ → Prop, Ok .nil ∧
      ∀ s a b, Ok (.node s a b) ↔ Imp s ∧ Ok a ∧ Ok b :=
    ⟨fun t => BinaryTree.rec True (fun s _ _ a b => Imp s ∧ a ∧ b) t, trivial, fun _ _ _ => Iff.rfl⟩
  have hpop {G : Prop} {st : List ℕ} (h1 : ∀ J ∈ st, Imp J) {k : ℕ → List ℕ → Bool}
      (h2 : ∀ J st, Imp J → (∀ J ∈ st, Imp J) → k J st = true → G) : pop st k = true → G :=
    pop_ok pop0 pop1 h1 h2
  have hput {G : Prop} {J : ℕ} (hJ : Imp J) := put_ok (G := G) ok0 ok1 put0 put1 hJ
  have hexpl {G : Prop} {x y : ℕ} (hx : x < n) (hy : y < n) {k : ℕ → ℕ → Bool}
      (h2 : ∀ c J, Imp J → k c J = true → G) := expl_ok hread hforce hconv expl0 expl1 hx hy h2
  have hpre {G : Prop} {x y J : ℕ} (hJ : Imp J) (hx : x < n) (hy : y < n) {k : ℕ → Bool}
      (h2 : ∀ J, Imp J → k J = true → G) : pre x y J k = true → G :=
    pre_ok hforce hauto pre1 hJ hx hy h2
  have hplace {G : Prop} (r : ℕ) {m i c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ} (hm : m ≤ n)
      (hst : ∀ J ∈ st, Imp J) (htr : Ok tr) {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G) :
      place r m i c st tr ix k = true → G :=
    place_ok (get := get) (fun h => get_ok (fun s a b => (ok1 s a b).mp) get0 get1 h)
      (fun r _ h => relab_ok hread hforce hswp relab0 relab1 r h) place1 hm hst htr hk
  have hpair {G : Prop} {g c u t : ℕ} {k : ℕ → ℕ → ℕ → Bool}
      (hk : ∀ x y c, x < n → y < n → k x y c = true → G) : pair g c u t k = true → G :=
    pair_ok hn hread hforce (top_ok hforce top0 top1) pair1 hk
  have hcnt {G : Prop} {e b f c : ℕ} {k : ℕ → ℕ → Bool} (hk : ∀ f c, k f c = true → G) :
      cnt e b f c k = true → G := cnt_ok hread cnt1 hk
  have hopC {G : Prop} {c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ}
      (hst : ∀ J ∈ st, Imp J) (htr : Ok tr) {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G) :
      opC c st tr ix k = true → G :=
    opC_ok (pair := pair) (cnt := cnt) hread hforce hpop hpair hpre hcnt hexpl hres
      (targ_ok hread hforce hswp hres copy1 targ0 targ1)
      opC1 hst htr hk
  have hopM {G : Prop} {c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ}
      (hst : ∀ J ∈ st, Imp J) (htr : Ok tr) {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G) :
      opM c st tr ix k = true → G := by
    refine opM_ok hn hread hforce hpop hpre hexpl ?_ opM1 hst htr hk
    intro u a b w c k hu ha hb hw hab haw hbw hcw h
    obtain ⟨c', R, h1, h2, h3⟩ := cover_ok hread hforce no1 cover0 cover1 n c _ h
    exact ⟨c', R, common_imp hq hN hY hT hM' hW hI mrow mcolM clean1 no1 ed1 clr1 hu ha hb hw hab haw hbw
      hcw h2 h3, h1⟩
  have hstep {G : Prop} {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G) {c ix : ℕ}
      {st : List ℕ} {tr : BinaryTree ℕ} (hst : ∀ J ∈ st, Imp J) (htr : Ok tr) :
      step P m c st tr ix k = true → G :=
    step_ok hn hread hforce hpop hput hconv opX1 (step1 P m) hk hst htr
      (fun _ _ => hplace 1 hm hst htr hk) (fun _ _ => hplace 2 hl hst htr hk)
      (fun _ => hopC hst htr hk) fun _ => hopM hst htr hk
  rw [check1] at h
  refine load_ok hforce hput load0 load1 (fun tr ix htr h => ?_) S .nil 0 hS ok0 h
  refine runs_ok (fun hk => run_ok hstep (run0 P m) (run1 P m) hk) (runs0 P m) (runs1 P m)
    (fun st hst h => ?_) cs [] tr ix (by simp) htr h
  exact eqv_ok (fun s r h1 h2 => sub_imp hI h1 h2) st rs hst h

/- #### How a graph property becomes an impossible state -/

/-- A pattern on the labels `0, …, k - 1` that `C` does not contain (with the given edges, non-edges, colours and side
conditions) is an impossible state. The state may contain further facts. -/
lemma pattern_imp {V : Type} {n q r k : ℕ} (hk : k ≤ n) {C : SimpleGraph V} {U : ℕ → V → Prop}
    {F : ℕ → Prop} {Imp : ℕ → Prop}
    (hImp : ∀ J, Imp J ↔ ¬ ∃ f : Fin n ≃ V,
      (∀ x y : Fin n, J.testBit (n * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin n, J.testBit (q + (n * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < r, ∀ y : Fin n, J.testBit (2 * q + (n * p + y)) = true → U p (f y)) ∧
      ∀ p, J.testBit (2 * q + n * r + p) = true → F p)
    {J : ℕ} (h : ¬ ∃ g : Fin k ↪ V,
      (∀ x y : Fin k, J.testBit (n * x + y) = true → ¬ C.Adj (g x) (g y)) ∧
      (∀ x y : Fin k, J.testBit (q + (n * x + y)) = true → C.Adj (g x) (g y)) ∧
      (∀ p < r, ∀ y : Fin k, J.testBit (2 * q + (n * p + y)) = true → U p (g y)) ∧
      ∀ p, J.testBit (2 * q + n * r + p) = true → F p) : Imp J :=
  (hImp J).mpr fun ⟨f, h1, h2, h3, h4⟩ => h ⟨(Fin.castLEEmb hk).trans f.toEmbedding,
    fun x y => h1 (Fin.castLE hk x) (Fin.castLE hk y), fun x y => h2 (Fin.castLE hk x) (Fin.castLE hk y),
    fun p hp y => h3 p hp (Fin.castLE hk y), h4⟩

/-- Template embedding: if no `k` vertices of `C` span only edges listed in `T`, then the state with all other pairs as
non-edges is impossible. -/
lemma template_imp {V : Type} {n q r k : ℕ} (hk : k ≤ n) {C : SimpleGraph V} {U : ℕ → V → Prop}
    {F : ℕ → Prop} {Imp : ℕ → Prop}
    (hImp : ∀ J, Imp J ↔ ¬ ∃ f : Fin n ≃ V,
      (∀ x y : Fin n, J.testBit (n * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin n, J.testBit (q + (n * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < r, ∀ y : Fin n, J.testBit (2 * q + (n * p + y)) = true → U p (f y)) ∧
      ∀ p, J.testBit (2 * q + n * r + p) = true → F p)
    {T : List (ℕ × ℕ)}
    (hE : ¬ ∃ g : Fin k ↪ V, ∀ i j, i < j → C.Adj (g i) (g j) → (i.val, j.val) ∈ T) {J : ℕ}
    (hJ : ∀ i j : Fin k, i < j → (i.val, j.val) ∉ T → J.testBit (n * i + j) = true) : Imp J :=
  pattern_imp hk hImp fun ⟨g, h2, _⟩ => hE ⟨g, fun i j hij ha => by
    by_contra hT; exact h2 i j (hJ i j hij hT) ha⟩

/-- No independent `k`-set: the state in which the first `k` labels are pairwise non-adjacent is impossible. -/
lemma indep_imp {V : Type} {n q r k : ℕ} (hk : k ≤ n) {C : SimpleGraph V} {U : ℕ → V → Prop}
    {F : ℕ → Prop} {Imp : ℕ → Prop}
    (hImp : ∀ J, Imp J ↔ ¬ ∃ f : Fin n ≃ V,
      (∀ x y : Fin n, J.testBit (n * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin n, J.testBit (q + (n * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < r, ∀ y : Fin n, J.testBit (2 * q + (n * p + y)) = true → U p (f y)) ∧
      ∀ p, J.testBit (2 * q + n * r + p) = true → F p)
    (hI : ∀ I : Finset V, C.IsIndepSet (I : Set V) → I.card < k) {J : ℕ}
    (hJ : ∀ i j : Fin k, i < j → J.testBit (n * i + j) = true) : Imp J := by
  refine template_imp hk hImp (T := []) (fun ⟨g, hg⟩ => ?_) fun i j hij _ => hJ i j hij
  have hno : ∀ i j, i < j → ¬ C.Adj (g i) (g j) := fun i j hij h => by simpa using hg i j hij h
  have := hI (Finset.univ.map g) (by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    rcases lt_trichotomy i j with h | rfl | h
    · exact hno i j h
    · exact absurd rfl hab
    · exact fun h' => hno j i h h'.symm)
  simp at this

/- #### Two general lemmas that the leaves use -/

/-- An independent set `J` outside a largest independent set `I` sees at least `J.card` vertices of `I`. -/
lemma hall {V : Type} [DecidableEq V] {C : SimpleGraph V} [DecidableRel C.Adj] {I J : Finset V}
    (hi : C.IsIndepSet (I : Set V))
    (hm : ∀ J : Finset V, C.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (hJ : C.IsIndepSet (J : Set V)) (hd : Disjoint I J) :
    J.card ≤ (I.filter fun z => ∃ x ∈ J, C.Adj x z).card := by
  have h2 := hm (I.filter (fun z => ¬ ∃ x ∈ J, C.Adj x z) ∪ J) (by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_filter, not_exists,
      not_and] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hi hx.1 hy.1 hxy
    · exact fun h => hx.2 y hy h.symm
    · exact hy.2 x hx
    · exact hJ hx hy hxy)
  rw [Finset.card_union_of_disjoint (hd.mono_left (Finset.filter_subset _ _))] at h2
  have h3 := Finset.card_filter_add_card_filter_not (s := I) (fun z => ∃ x ∈ J, C.Adj x z)
  omega

lemma getD_mid {V : Type} [Zero V] {l1 l2 l3 : List V} {i : ℕ} (h : l1.length ≤ i)
    (h2 : i < l1.length + l2.length) : (l1 ++ (l2 ++ l3)).getD i 0 ∈ l2 := by
  rw [← List.append_assoc, List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
    List.getElem_append_left (by simpa using h2), List.getElem_append_right h]
  exact List.getElem_mem _

end M3A9DagSound


namespace M3A9Size

open SimpleGraph
open scoped Classical

private lemma no_common {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3) {x y z : Fin 23}
    (hx : C.Adj x z) (hy : C.Adj y z) : ¬ C.Adj x y := fun h =>
  hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h, hx, hy⟩)

private lemma high_indep {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3) (I : Finset (Fin 23)) :
    C.IsIndepSet ((Finset.univ.filter fun x => I.card < 2 * (I.filter (C.Adj x)).card : Finset (Fin 23)) :
      Set (Fin 23)) := by
  intro x hx y hy _ hadj
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  have hne : ((I.filter (C.Adj x)) ∩ (I.filter (C.Adj y))).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
    have h2 : ((I.filter (C.Adj x)) ∪ (I.filter (C.Adj y))).card ≤ I.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  obtain ⟨z, hz⟩ := hne
  simp only [Finset.mem_inter, Finset.mem_filter] at hz
  exact no_common hC hz.1.2 hz.2.2 hadj

private lemma many_low {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3) {I : Finset (Fin 23)}
    (hI : I.card = 9) (hmax : ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) :
    5 ≤ (Finset.univ.filter fun x => x ∉ I ∧ 2 * (I.filter (C.Adj x)).card ≤ 9).card := by
  have h1 := hmax _ (high_indep hC I)
  have h2 : (Finset.univ : Finset (Fin 23)) ⊆
      (I ∪ (Finset.univ.filter fun x => I.card < 2 * (I.filter (C.Adj x)).card)) ∪
        (Finset.univ.filter fun x => x ∉ I ∧ 2 * (I.filter (C.Adj x)).card ≤ 9) := by
    intro x _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x ∈ I
    · simp [hx]
    · by_cases h : I.card < 2 * (I.filter (C.Adj x)).card
      · simp [h]
      · right; exact ⟨hx, by omega⟩
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_union_le (I ∪ (Finset.univ.filter fun x => I.card < 2 * (I.filter (C.Adj x)).card))
    (Finset.univ.filter fun x => x ∉ I ∧ 2 * (I.filter (C.Adj x)).card ≤ 9)
  have h5 := Finset.card_union_le I (Finset.univ.filter fun x => I.card < 2 * (I.filter (C.Adj x)).card)
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  omega

private lemma exists_indep2 {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3)
    (S : Finset (Fin 23)) (hS : 3 ≤ S.card) :
    ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬ C.Adj x y := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  by_cases hd : 2 ≤ (S.filter (C.Adj v)).card
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (C.Adj v)).card)
    simp only [Finset.mem_filter] at hx hy
    exact ⟨x, y, hx.1, hy.1, hxy, no_common hC hx.2.symm hy.2.symm⟩
  · have h1 := Finset.card_filter_add_card_filter_not (s := S) (C.Adj v)
    have hvm : v ∈ S.filter (fun w => ¬ C.Adj v w) := by simp [hv]
    have h2 := Finset.card_erase_of_mem hvm
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((S.filter (fun w => ¬ C.Adj v w)).erase v).card)
    obtain ⟨hwv, hws⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwS, hnvw⟩ := Finset.mem_filter.mp hws
    exact ⟨v, w, hv, hwS, hwv.symm, hnvw⟩

theorem deg8_of_no_univ_1 {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3)
    (hno : ¬ ∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧
      U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) :
    ∀ v : Fin 23, C.degree v ≤ 8 := by
  intro v
  by_contra h
  have hge : 9 ≤ (C.neighborFinset v).card := by rw [C.card_neighborFinset_eq_degree]; omega
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hge
  refine hno ⟨I, {v}, hIcard, ?_, by simp, ?_⟩
  · intro x hx y hy _ hadj
    have hx' := (C.mem_neighborFinset v x).mp (hIsub (Finset.mem_coe.mp hx))
    have hy' := (C.mem_neighborFinset v y).mp (hIsub (Finset.mem_coe.mp hy))
    exact no_common hC hx'.symm hy'.symm hadj
  · intro u hu x hx
    rw [Finset.mem_singleton.mp hu]
    exact (C.mem_neighborFinset v x).mp (hIsub hx)

theorem no_univ_7 {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3)
    (hmax : ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) :
    ¬ ∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧
      U.card = 7 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v := by
  rintro ⟨I, U, hIc, hIi, hUc, hUI⟩
  have hdisj : Disjoint I U := Finset.disjoint_left.mpr fun v hvI hvU => C.irrefl (hUI v hvU v hvI)
  have hUind : C.IsIndepSet (U : Set (Fin 23)) := by
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    intro u1 hu1 u2 hu2 _
    exact no_common hC (hUI u1 (Finset.mem_coe.mp hu1) v0 hv0) (hUI u2 (Finset.mem_coe.mp hu2) v0 hv0)
  let W : Finset (Fin 23) := Finset.univ \ (I ∪ U)
  have hWcard : W.card = 7 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, hIc, hUc]
  have hWdisj : ∀ w ∈ W, w ∉ I ∧ w ∉ U := fun w hw => by
    have := (Finset.mem_sdiff.mp hw).2; simpa [Finset.mem_union] using this
  have hUW_nadj : ∀ u ∈ U, ∀ w ∈ W, ¬ C.Adj u w := by
    intro u hu w hw hadj
    have hwI : ∀ v ∈ I, ¬ C.Adj w v := fun v hv => no_common hC hadj.symm (hUI u hu v hv).symm
    have h10 : C.IsIndepSet ((insert w I : Finset (Fin 23)) : Set (Fin 23)) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
      · exact absurd rfl hab
      · exact hwI b hb'
      · exact fun h => hwI a ha' h.symm
      · exact hIi (Finset.mem_coe.mp ha') (Finset.mem_coe.mp hb') hab
    have hle := hmax _ h10
    rw [Finset.card_insert_of_notMem (hWdisj w hw).1, hIc] at hle
    omega
  have hW_alpha : ∀ S ⊆ W, C.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 2 := by
    intro S hSW hSi
    have hdSU : Disjoint U S := Finset.disjoint_left.mpr fun x hxU hxS => (hWdisj x (hSW hxS)).2 hxU
    have hUSi : C.IsIndepSet ((U ∪ S : Finset (Fin 23)) : Set (Fin 23)) := by
      intro a ha b hb hab
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with haU | haS <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hbU | hbS
      · exact hUind (Finset.mem_coe.mpr haU) (Finset.mem_coe.mpr hbU) hab
      · exact hUW_nadj a haU b (hSW hbS)
      · exact fun h => hUW_nadj b hbU a (hSW haS) h.symm
      · exact hSi (Finset.mem_coe.mpr haS) (Finset.mem_coe.mpr hbS) hab
    have hle := hmax _ hUSi
    rw [Finset.card_union_of_disjoint hdSU, hUc] at hle
    omega
  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  have hN_le : (W.filter (C.Adj w0)).card ≤ 2 := by
    refine hW_alpha _ (Finset.filter_subset _ _) ?_
    intro a ha b hb _
    exact no_common hC (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.symm
      (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.symm
  let M0 : Finset (Fin 23) := (W.filter (fun w => ¬ C.Adj w0 w)).erase w0
  have hM0_card : 4 ≤ M0.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := W) (C.Adj w0)
    have hwm : w0 ∈ W.filter (fun w => ¬ C.Adj w0 w) := Finset.mem_filter.mpr ⟨hw0, C.irrefl⟩
    have h2 : M0.card = (W.filter (fun w => ¬ C.Adj w0 w)).card - 1 := Finset.card_erase_of_mem hwm
    omega
  have hM0_clq : ∀ a ∈ M0, ∀ b ∈ M0, a ≠ b → C.Adj a b := by
    intro a ha b hb hab
    by_contra hn
    have ha' := Finset.mem_erase.mp ha; have hb' := Finset.mem_erase.mp hb
    have haW := Finset.mem_filter.mp ha'.2; have hbW := Finset.mem_filter.mp hb'.2
    have h3i : C.IsIndepSet (({w0, a, b} : Finset (Fin 23)) : Set (Fin 23)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact haW.2
      · exact hbW.2
      · exact fun h => haW.2 h.symm
      · exact absurd rfl hxy
      · exact hn
      · exact fun h => hbW.2 h.symm
      · exact fun h => hn h.symm
      · exact absurd rfl hxy
    have h3sub : ({w0, a, b} : Finset (Fin 23)) ⊆ W := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hw0
      · exact haW.1
      · exact hbW.1
    have h3c : ({w0, a, b} : Finset (Fin 23)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha'.1.symm, hb'.1.symm]), Finset.card_pair hab]
    have := hW_alpha _ h3sub h3i
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M0.card)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
    have h1 := Finset.card_erase_of_mem ha
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
    omega : 0 < ((M0.erase a).erase b).card)
  have hcb := (Finset.mem_erase.mp hc).1
  have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcM := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  exact hC {a, b, c} (is3Clique_triple_iff.mpr ⟨hM0_clq a ha b hb hab,
    hM0_clq a ha c hcM hca.symm, hM0_clq b hb c hcM hcb.symm⟩)

theorem exists_min_pair_t {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3) {t : ℕ}
    (hmax : ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9)
    (h0 : ∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧
      U.card = t ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) :
    ∃ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧
      U.card = t ∧ (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) ∧
      x ∉ I ∧ y ∉ I ∧ x ≠ y ∧ ¬ C.Adj x y ∧
      (I.filter (C.Adj x)).card ≤ (I.filter (C.Adj y)).card ∧ (I.filter (C.Adj y)).card ≤ 4 ∧
      (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
        J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
        V.card = t → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
        u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
        (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
        1000 * (((I.filter (C.Adj x)).card) + ((I.filter (C.Adj y)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) * (max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) + 1)) / 2 + min ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card)) * 5 + ((I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) 0 ≤
        1000 * (((J.filter (C.Adj u)).card) + ((J.filter (C.Adj v)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) * (max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) + 1)) / 2 + min ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card)) * 5 + ((J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card)) 0) := by
  let φ : Finset (Fin 23) → Fin 23 → Fin 23 → ℕ := fun I x y =>
    1000 * (((I.filter (C.Adj x)).card) + ((I.filter (C.Adj y)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) * (max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) + 1)) / 2 + min ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card)) * 5 + ((I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) 0
  have hex : ∃ n : ℕ, ∃ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧
      U.card = t ∧ (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) ∧
      x ∉ I ∧ y ∉ I ∧ x ≠ y ∧ ¬ C.Adj x y ∧
      (I.filter (C.Adj x)).card ≤ 4 ∧ (I.filter (C.Adj y)).card ≤ 4 ∧ φ I x y = n := by
    obtain ⟨I0, U0, hIc, hIi, hUc, hUI⟩ := h0
    have hlow := many_low hC hIc hmax
    obtain ⟨x, y, hx, hy, hxy, hnxy⟩ := exists_indep2 hC
      (Finset.univ.filter fun x => x ∉ I0 ∧ 2 * (I0.filter (C.Adj x)).card ≤ 9) (by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact ⟨φ I0 x y, I0, U0, x, y, hIc, hIi, hUc, hUI, hx.1, hy.1, hxy, hnxy, by omega, by omega, rfl⟩
  obtain ⟨I, U, x, y, hIc, hIi, hUc, hUI, ox, oy, oxy, nxy, hx4, hy4, hφ⟩ := Nat.find_spec hex
  have hmin' : ∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = t → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      φ I x y ≤ φ J u v := fun J V u v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    rw [hφ]
    exact Nat.find_min' hex ⟨J, V, u, v, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl⟩
  rcases le_total (I.filter (C.Adj x)).card (I.filter (C.Adj y)).card with hle | hle
  · exact ⟨I, U, x, y, hIc, hIi, hUc, hUI, ox, oy, oxy, nxy, hle, hy4, hmin'⟩
  · refine ⟨I, U, y, x, hIc, hIi, hUc, hUI, oy, ox, oxy.symm, fun h => nxy h.symm, hle, hx4, ?_⟩
    intro J V u v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have h := hmin' J V u v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    dsimp only [φ] at h
    rw [Finset.inter_comm (I.filter (C.Adj y)), max_comm, min_comm, add_comm (I.filter (C.Adj y)).card]
    exact h

private lemma key_imp_t {C : SimpleGraph (Fin 23)} {t K : ℕ}
    (hmin : ∀ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
      U.card = t → (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
      x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
      (I.filter (C.Adj x)).card ≤ 4 → (I.filter (C.Adj y)).card ≤ 4 →
      K ≤ 1000 * (((I.filter (C.Adj x)).card) + ((I.filter (C.Adj y)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) * (max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) + 1)) / 2 + min ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card)) * 5 + ((I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) 0)
    {p q c : ℕ} (hp : p ≤ 4) (hq : q ≤ 4) (hpq : p ≤ q) (hcp : c ≤ p) (hc : c ≤ q)
    (hk : 1000 * ((p) + (q)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (p) (q) * (max (p) (q) + 1)) / 2 + min (p) (q)) * 5 + (c)) 0 < K)
    {g : Fin 11 ↪ Fin 23} {U : Finset (Fin 23)}
    (hUc : U.card = t) (hUadj : ∀ u ∈ U, ∀ a : Fin 9, C.Adj u (g ⟨a.val, by omega⟩))
    (hno : ∀ i j : Fin 11, i < j →
      ¬ ((j.val = 9 ∧ i.val < p) ∨ (j.val = 10 ∧ (i.val < c ∨ (p ≤ i.val ∧ i.val < p + q - c)))) →
      ¬ C.Adj (g i) (g j)) : False := by
  let v : Fin 9 ↪ Fin 23 := ⟨fun a => g ⟨a.val, by omega⟩, fun a b e =>
    Fin.ext (by have := congrArg Fin.val (g.injective e); simpa using this)⟩
  let I : Finset (Fin 23) := Finset.univ.map v
  have hI : I.card = 9 := by simp [I]
  have hmem : ∀ z ∈ I, ∃ a : Fin 9, v a = z := fun z hz => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hz; exact ⟨a, rfl⟩
  have hind : C.IsIndepSet (I : Set (Fin 23)) := by
    intro x hx y hy hxy
    obtain ⟨a, rfl⟩ := hmem x (Finset.mem_coe.mp hx)
    obtain ⟨b, rfl⟩ := hmem y (Finset.mem_coe.mp hy)
    have hab : a ≠ b := fun e => hxy (congrArg v e)
    rcases lt_or_gt_of_ne hab with h | h
    · exact hno ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.lt_def.mpr (by show a.val < b.val; omega))
        (by show ¬ ((b.val = 9 ∧ _) ∨ (b.val = 10 ∧ _)); omega)
    · exact fun ha => hno ⟨b.val, by omega⟩ ⟨a.val, by omega⟩ (Fin.lt_def.mpr (by show b.val < a.val; omega))
        (by show ¬ ((a.val = 9 ∧ _) ∨ (a.val = 10 ∧ _)); omega) ha.symm
  have hUI : ∀ u ∈ U, ∀ z ∈ I, C.Adj u z := fun u hu z hz => by
    obtain ⟨a, rfl⟩ := hmem z hz; exact hUadj u hu a
  have hout : ∀ s : Fin 11, 9 ≤ s.val → g s ∉ I := by
    intro s hs h
    obtain ⟨a, e⟩ := hmem _ h
    have := congrArg Fin.val (g.injective e)
    simp only at this; omega
  have card : ∀ (S : Finset (Fin 23)) (T : Finset ℕ), (∀ z ∈ S, ∃ a : Fin 9, v a = z ∧ a.val ∈ T) → S.card ≤ T.card := by
    intro S T hS
    refine (Finset.card_le_card (t := T.image fun a => if h : a < 9 then v ⟨a, h⟩ else 0) fun z hz => ?_).trans
      Finset.card_image_le
    obtain ⟨a, rfl, ha⟩ := hS z hz
    exact Finset.mem_image.mpr ⟨a, ha, by simp [a.isLt]⟩
  have h9 : ∀ a : Fin 9, C.Adj (g 9) (v a) → a.val < p := by
    intro a ha; by_contra h
    exact hno ⟨a.val, by omega⟩ 9 (Fin.lt_def.mpr (by show a.val < 9; omega))
      (by show ¬ ((9 = 9 ∧ a.val < p) ∨ (9 = 10 ∧ _)); omega) ha.symm
  have h10 : ∀ a : Fin 9, C.Adj (g 10) (v a) → a.val < c ∨ (p ≤ a.val ∧ a.val < p + q - c) := by
    intro a ha; by_contra h
    exact hno ⟨a.val, by omega⟩ 10 (Fin.lt_def.mpr (by show a.val < 10; omega))
      (by show ¬ ((10 = 9 ∧ a.val < p) ∨ (10 = 10 ∧ (a.val < c ∨ (p ≤ a.val ∧ a.val < p + q - c)))); omega) ha.symm
  have c1 := card (I.filter (C.Adj (g 9))) (Finset.range p) fun z hz => by
    obtain ⟨hz, ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨a, rfl⟩ := hmem z hz; exact ⟨a, rfl, Finset.mem_range.mpr (h9 a ha)⟩
  have c2 := card (I.filter (C.Adj (g 10))) (Finset.range c ∪ Finset.Ico p (p + q - c)) fun z hz => by
    obtain ⟨hz, ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨a, rfl⟩ := hmem z hz
    exact ⟨a, rfl, by rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; exact h10 a ha⟩
  have c3 := card (I.filter (C.Adj (g 9)) ∩ I.filter (C.Adj (g 10))) (Finset.range c) fun z hz => by
    obtain ⟨hz, hz'⟩ := Finset.mem_inter.mp hz
    obtain ⟨hz, ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨a, rfl⟩ := hmem z hz
    have e1 := h9 a ha
    have e2 := h10 a (Finset.mem_filter.mp hz').2
    exact ⟨a, rfl, Finset.mem_range.mpr (by omega)⟩
  have c4 := Finset.card_union_le (Finset.range c) (Finset.Ico p (p + q - c))
  rw [Finset.card_range] at c1 c3
  rw [Finset.card_range, Nat.card_Ico] at c4
  replace c2 : (I.filter (C.Adj (g 10))).card ≤ q := by omega
  have h := hmin I U (g 9) (g 10) hI hind hUc hUI (hout 9 (by decide)) (hout 10 (by decide))
    (fun e => by simpa using g.injective e) (hno 9 10 (by decide)
      (by show ¬ ((10 = 9 ∧ 9 < p) ∨ (10 = 10 ∧ (9 < c ∨ (p ≤ 9 ∧ 9 < p + q - c)))); omega))
    (c1.trans hp) (c2.trans hq)
  have htbl_lt : ∀ idx : ℕ, ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD idx 0 < 50 := by
    intro idx
    by_cases hidx : idx < 75
    · have hfin : ∀ j : Fin 75, ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD j.val 0 < 50 := by decide
      exact hfin ⟨idx, hidx⟩
    · rw [List.getD_eq_default _ _ (by simp; omega)]; norm_num
  by_cases hsum : (I.filter (C.Adj (g 9))).card + (I.filter (C.Adj (g 10))).card < p + q
  · have hlt50 := htbl_lt (((max (I.filter (C.Adj (g 9))).card (I.filter (C.Adj (g 10))).card *
        (max (I.filter (C.Adj (g 9))).card (I.filter (C.Adj (g 10))).card + 1)) / 2 +
        min (I.filter (C.Adj (g 9))).card (I.filter (C.Adj (g 10))).card) * 5 +
        (I.filter (C.Adj (g 9)) ∩ I.filter (C.Adj (g 10))).card)
    omega
  · have heqp : (I.filter (C.Adj (g 9))).card = p := by omega
    have heqq : (I.filter (C.Adj (g 10))).card = q := by omega
    let Sp : Finset (Fin 9) := Finset.univ.filter fun a => a.val < p
    let Sq : Finset (Fin 9) := Finset.univ.filter fun a => a.val < c ∨ (p ≤ a.val ∧ a.val < p + q - c)
    have hSp_card : Sp.card = p := by
      have hf : ∀ k : Fin 5, (Finset.univ.filter (fun a : Fin 9 => a.val < k.val)).card = k.val := by decide
      exact hf ⟨p, by omega⟩
    have hSq_card : Sq.card = q := by
      have hf : ∀ (a b d : Fin 5), a.val ≤ b.val → d.val ≤ a.val →
          (Finset.univ.filter (fun z : Fin 9 => z.val < d.val ∨ (a.val ≤ z.val ∧ z.val < a.val + b.val - d.val))).card = b.val := by decide
      exact hf ⟨p, by omega⟩ ⟨q, by omega⟩ ⟨c, by omega⟩ hpq hcp
    have hSp_sub : I.filter (C.Adj (g 9)) ⊆ Sp.map v := by
      intro z hz
      obtain ⟨hzI, hadj⟩ := Finset.mem_filter.mp hz
      obtain ⟨a, rfl⟩ := hmem z hzI
      exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h9 a hadj⟩, rfl⟩
    have hSq_sub : I.filter (C.Adj (g 10)) ⊆ Sq.map v := by
      intro z hz
      obtain ⟨hzI, hadj⟩ := Finset.mem_filter.mp hz
      obtain ⟨a, rfl⟩ := hmem z hzI
      exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h10 a hadj⟩, rfl⟩
    have hA_eq : I.filter (C.Adj (g 9)) = Sp.map v :=
      Finset.eq_of_subset_of_card_le hSp_sub (by rw [Finset.card_map, hSp_card, heqp])
    have hB_eq : I.filter (C.Adj (g 10)) = Sq.map v :=
      Finset.eq_of_subset_of_card_le hSq_sub (by rw [Finset.card_map, hSq_card, heqq])
    have heqc : (I.filter (C.Adj (g 9)) ∩ I.filter (C.Adj (g 10))).card = c := by
      rw [hA_eq, hB_eq, ← Finset.map_inter, Finset.card_map]
      have hf : ∀ (a b d : Fin 5), a.val ≤ b.val → d.val ≤ a.val →
          ((Finset.univ.filter (fun z : Fin 9 => z.val < a.val)) ∩
           (Finset.univ.filter (fun z : Fin 9 => z.val < d.val ∨ (a.val ≤ z.val ∧ z.val < a.val + b.val - d.val)))).card = d.val := by decide
      exact hf ⟨p, by omega⟩ ⟨q, by omega⟩ ⟨c, by omega⟩ hpq hcp
    rw [heqp, heqq, heqc] at h
    omega

theorem exists_labelling_t {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3)
    {t : ℕ} (ht : t ≤ 6) {I U : Finset (Fin 23)} (hI : I.card = 9)
    (hi : C.IsIndepSet (I : Set (Fin 23)))
    (hUc : U.card = t) (hUI : ∀ u ∈ U, ∀ v ∈ I, C.Adj u v)
    {x y : Fin 23} (ox : x ∉ I) (oy : y ∉ I) (oxy : x ≠ y) (nxy : ¬ C.Adj x y)
    {p q c : ℕ} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hq4 : q ≤ 4) (hpq : p ≤ q)
    (hp : (I.filter (C.Adj x)).card = p) (hq : (I.filter (C.Adj y)).card = q)
    (hc : (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = c) :
    ∃ f : Fin 23 ≃ Fin 23, ∀ i j : Fin 23, i < j → j.val < 11 + t → (C.Adj (f i) (f j) ↔
      (j.val = 9 ∧ i.val < p) ∨
      (j.val = 10 ∧ (i.val < c ∨ (p ≤ i.val ∧ i.val < p + q - c))) ∨
      (11 ≤ j.val ∧ i.val < 9)) := by
  have hsub : ∀ z, I.filter (C.Adj z) ⊆ I := fun z => Finset.filter_subset _ _
  have hnb : ∀ z, ∀ w ∈ I, (C.Adj z w ↔ w ∈ I.filter (C.Adj z)) := fun z w hw => by simp [hw]
  have hIi : ∀ a ∈ I, ∀ b ∈ I, ¬ C.Adj a b := fun a ha b hb h =>
    hi (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h.ne h
  have hUdisjI : Disjoint U I := Finset.disjoint_left.mpr fun u huU huI => C.irrefl (hUI u huU u huI)
  have hxnotU : x ∉ U := fun hxU => by
    have : I.filter (C.Adj x) = I := Finset.filter_true_of_mem fun v hv => hUI x hxU v hv
    rw [this, hI] at hp; omega
  have hynotU : y ∉ U := fun hyU => by
    have : I.filter (C.Adj y) = I := Finset.filter_true_of_mem fun v hv => hUI y hyU v hv
    rw [this, hI] at hq; omega
  have hUind : ∀ u1 ∈ U, ∀ u2 ∈ U, ¬ C.Adj u1 u2 := by
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    exact fun u1 hu1 u2 hu2 => no_common hC (hUI u1 hu1 v0 hv0) (hUI u2 hu2 v0 hv0)
  have hUx : ∀ u ∈ U, ¬ C.Adj x u := by
    intro u hu
    obtain ⟨vx, hvx⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter (C.Adj x)).card)
    obtain ⟨hvxI, hvxA⟩ := Finset.mem_filter.mp hvx
    exact no_common hC hvxA (hUI u hu vx hvxI)
  have hUy : ∀ u ∈ U, ¬ C.Adj y u := by
    intro u hu
    obtain ⟨vy, hvy⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter (C.Adj y)).card)
    obtain ⟨hvyI, hvyA⟩ := Finset.mem_filter.mp hvy
    exact no_common hC hvyA (hUI u hu vy hvyI)
  have hx := hnb x; have hy := hnb y; have sP := hsub x; have sQ := hsub y
  generalize I.filter (C.Adj x) = P at *
  generalize I.filter (C.Adj y) = Q at *
  have b1 : (P \ Q).card = p - c := by have := Finset.card_sdiff_add_card_inter P Q; omega
  have b2 : (Q \ P).card = q - c := by
    have := Finset.card_sdiff_add_card_inter Q P; rw [Finset.inter_comm] at this; omega
  have hcp : c ≤ p := hc ▸ hp ▸ Finset.card_le_card Finset.inter_subset_left
  have hcq : c ≤ q := hc ▸ hq ▸ Finset.card_le_card Finset.inter_subset_right
  have hUc_PQ : (P ∪ Q).card = p + (q - c) := by have := Finset.card_union_add_card_inter P Q; omega
  have hUI_PQ : P ∪ Q ⊆ I := Finset.union_subset sP sQ
  have hU9 : p + (q - c) ≤ 9 := by rw [← hUc_PQ, ← hI]; exact Finset.card_le_card hUI_PQ
  obtain ⟨F, hF⟩ : ∃ F, F = I \ (P ∪ Q) := ⟨_, rfl⟩
  have hFc : F.card = 9 - (p + (q - c)) := by rw [hF, Finset.card_sdiff_of_subset hUI_PQ, hUc_PQ, hI]
  obtain ⟨R, hR⟩ : ∃ R, R = ((Finset.univ \ I) \ {x, y}) \ U := ⟨_, rfl⟩
  have hUsub : U ⊆ (Finset.univ \ I) \ {x, y} := fun u hu => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Finset.disjoint_left.mp hUdisjI hu, fun e => hxnotU (e ▸ hu), fun e => hynotU (e ▸ hu)⟩
  have hRc : R.card = 12 - t := by
    rw [hR, Finset.card_sdiff_of_subset hUsub,
      Finset.card_sdiff_of_subset (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [ox, oy]),
      Finset.card_sdiff_of_subset (by simp), hI, Finset.card_pair oxy, hUc]; simp
  obtain ⟨L, hL⟩ : ∃ L, L = (P ∩ Q).toList ++ ((P \ Q).toList ++ ((Q \ P).toList ++
    (F.toList ++ ([x, y] ++ (U.toList ++ R.toList))))) := ⟨_, rfl⟩
  have hlen : L.length = 23 := by
    simp only [hL, List.length_append, Finset.length_toList, List.length_cons, List.length_nil,
      hRc, hUc, hFc, b1, b2, hc]
    omega
  have hall : ∀ z, z ∈ L := by
    intro z
    simp only [hL, hF, hR, List.mem_append, Finset.mem_toList, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_univ, List.mem_cons, Finset.mem_insert, Finset.mem_singleton,
      List.not_mem_nil, or_false, true_and]
    tauto
  have hnod : L.Nodup := by
    have h1 : L.toFinset = Finset.univ := Finset.eq_univ_of_forall fun z => by simp [hall z]
    have h2 : L.toFinset.card = L.length := by rw [h1, hlen]; simp
    exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp h2)
  have hinj : Function.Injective fun i : Fin 23 => L.getD i 0 := by
    intro i j h
    simp only at h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp h)
  have lA : (P ∩ Q).toList.length = c := by rw [Finset.length_toList, hc]
  have lB : (P \ Q).toList.length = p - c := by rw [Finset.length_toList, b1]
  have lD : (Q \ P).toList.length = q - c := by rw [Finset.length_toList, b2]
  have lF : F.toList.length = 9 - (p + (q - c)) := by rw [Finset.length_toList, hFc]
  have lU : U.toList.length = t := by rw [Finset.length_toList, hUc]
  have hmem : ∀ i < 9, L.getD i 0 ∈ I ∧ (L.getD i 0 ∈ P ↔ i < p) ∧
      (L.getD i 0 ∈ Q ↔ (i < c ∨ (p ≤ i ∧ i < p + q - c))) := by
    intro i hi
    by_cases i1 : i < c
    · have h := Finset.mem_inter.mp (Finset.mem_toList.mp (hL ▸ M3A9DagSound.getD_mid (l1 := []) (i := i) (by simp)
        (by rw [lA]; simpa using i1) : L.getD i 0 ∈ (P ∩ Q).toList))
      exact ⟨sP h.1, iff_of_true h.1 (by omega), iff_of_true h.2 (Or.inl i1)⟩
    by_cases i2 : i < p
    · have h := Finset.mem_sdiff.mp (Finset.mem_toList.mp (hL ▸ M3A9DagSound.getD_mid (i := i) (by omega) (by omega) :
        L.getD i 0 ∈ (P \ Q).toList))
      exact ⟨sP h.1, iff_of_true h.1 i2, iff_of_false h.2 (by omega)⟩
    rw [← List.append_assoc] at hL
    have lAB : ((P ∩ Q).toList ++ (P \ Q).toList).length = p := by rw [List.length_append]; omega
    by_cases i3 : i < p + (q - c)
    · have h := Finset.mem_sdiff.mp (Finset.mem_toList.mp (hL ▸ M3A9DagSound.getD_mid (i := i) (by omega) (by omega) :
        L.getD i 0 ∈ (Q \ P).toList))
      exact ⟨sQ h.1, iff_of_false h.2 i2, iff_of_true h.1 (by omega)⟩
    · rw [← List.append_assoc] at hL
      have h := Finset.mem_toList.mp (hL ▸ M3A9DagSound.getD_mid (i := i) (by rw [List.length_append]; omega)
        (by rw [List.length_append]; omega) : L.getD i 0 ∈ F.toList)
      rw [hF, Finset.mem_sdiff, Finset.mem_union, not_or] at h
      exact ⟨h.1, iff_of_false h.2.1 i2, iff_of_false h.2.2 (by omega)⟩
  have hsp : ∀ k, L.getD (9 + k) 0 = (x :: y :: (U.toList ++ R.toList)).getD k 0 := fun k => by
    rw [show L = ((P ∩ Q).toList ++ (P \ Q).toList ++ (Q \ P).toList ++ F.toList) ++
        (x :: y :: (U.toList ++ R.toList)) by simp [hL],
      List.getD_append_right _ _ _ _ (by simp only [List.length_append]; omega)]
    congr 1; simp only [List.length_append]; omega
  have v9 : L.getD 9 0 = x := hsp 0
  have v10 : L.getD 10 0 = y := hsp 1
  have hmemU : ∀ j, 11 ≤ j → j < 11 + t → L.getD j 0 ∈ U := by
    intro j hj1 hj2
    have h1 := hsp (j - 9)
    rw [show 9 + (j - 9) = j by omega] at h1
    rw [h1, show j - 9 = (j - 11) + 2 by omega]
    simp only [List.getD_cons_succ]
    rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have tab : ∀ j < 11 + t, ∀ i < j, (C.Adj (L.getD i 0) (L.getD j 0) ↔
      (j = 9 ∧ i < p) ∨ (j = 10 ∧ (i < c ∨ (p ≤ i ∧ i < p + q - c))) ∨ (11 ≤ j ∧ i < 9)) := by
    intro j hj i hij
    by_cases hj9 : j < 9
    · exact iff_of_false (hIi _ (hmem i (by omega)).1 _ (hmem j hj9).1) (by omega)
    by_cases hj11 : 11 ≤ j
    · have hjU := hmemU j hj11 hj
      by_cases hi9 : i < 9
      · exact iff_of_true (hUI _ hjU _ (hmem i hi9).1).symm (by omega)
      · by_cases hi9e : i = 9
        · rw [hi9e, v9]; exact iff_of_false (hUx _ hjU) (by omega)
        · by_cases hi10e : i = 10
          · rw [hi10e, v10]; exact iff_of_false (hUy _ hjU) (by omega)
          · exact iff_of_false (hUind _ (hmemU i (by omega) (by omega)) _ hjU) (by omega)
    · have : j = 9 ∨ (j = 10 ∧ i < 9) ∨ (j = 10 ∧ i = 9) := by omega
      rcases this with rfl | ⟨rfl, hi9⟩ | ⟨rfl, rfl⟩
      · obtain ⟨k0, k1, -⟩ := hmem i hij
        rw [SimpleGraph.adj_comm, v9, hx _ k0, k1]; omega
      · obtain ⟨k0, -, k2⟩ := hmem i hi9
        rw [SimpleGraph.adj_comm, v10, hy _ k0, k2]; omega
      · rw [v9, v10]; exact iff_of_false nxy (by omega)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun i j hij hj => tab j hj i hij⟩

theorem solve_t {t : ℕ} (ht : t ≤ 6) {rng : ℕ → Prop} {n T N Kst : ℕ}
    {P : ℕ → ℕ} {R : ℕ × ℕ × ℕ → ℕ} {key : ℕ → ℕ × ℕ × ℕ}
    {grp : List (ℕ × ℕ × ℕ)} {Imp : SimpleGraph (Fin 23) → (ℕ → Prop) → ℕ → Prop}
    (hImp : ∀ C F J, Imp C F J ↔ ¬ ∃ f : Fin 23 ≃ Fin 23,
      (∀ x y : Fin 23, J.testBit (23 * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin 23, J.testBit (529 + (23 * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < 0, ∀ y : Fin 23, J.testBit (2 * 529 + (23 * p + y)) = true → True) ∧
      ∀ p, J.testBit (2 * 529 + 23 * 0 + p) = true → F p)
    (hT : ∀ i j : Fin 12, i < j → (i.val, j.val) ∉ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 4), (3, 11), (4, 5), (4, 6), (6, 7), (6, 8), (6, 10), (8, 9)] : List (ℕ × ℕ)) → T.testBit (23 * i + j) = true)
    (hN : ∀ i j : Fin 10, i < j → N.testBit (23 * i + j) = true)
    (hP : ∀ i < n, ((key i).1 ≤ 4 ∧ (key i).2.1 ≤ 4 ∧ (key i).1 ≤ (key i).2.1 ∧ (key i).2.2 ≤ (key i).1 ∧ (key i).2.2 ≤ (key i).2.1) ∧
      (P i).testBit (2 * 529 + 23 * 0 + i) = true ∧
      (∀ a b : Fin 11, a < b →
        ¬ ((b.val = 9 ∧ a.val < (key i).1) ∨ (b.val = 10 ∧ (a.val < (key i).2.2 ∨
          ((key i).1 ≤ a.val ∧ a.val < (key i).1 + (key i).2.1 - (key i).2.2)))) →
        (P i).testBit (23 * a + b) = true) ∧
      (∀ (u : Fin t) (v : Fin 9), (P i).testBit (529 + (23 * v.val + (11 + u.val))) = true))
    (uc : Fin (t + 1) ↪ Fin 23) (vc : Fin 9 ↪ Fin 23)
    (hKst : ∀ (a : Fin (t + 1)) (b : Fin 9), Kst.testBit (529 + (23 * (vc b).val + (uc a).val)) = true)
    (hgrp : ∀ p q c : Fin 5, (1 ≤ p.val ∧ p.val ≤ q.val ∧ c.val ≤ p.val ∧ 2 + c.val ≤ p.val + q.val) ∧
      rng (1000 * ((p.val) + (q.val)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (p.val) (q.val) * (max (p.val) (q.val) + 1)) / 2 + min (p.val) (q.val)) * 5 + (c.val)) 0) → (p.val, q.val, c.val) ∈ grp)
    (hR0 : ∀ kt ∈ grp, R kt < 2 ^ 1122 ∧ ∀ i : Fin 64, (R kt).testBit (2 * 529 + 23 * 0 + i) = true →
      1000 * (((key i).1) + ((key i).2.1)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((key i).1) ((key i).2.1) * (max ((key i).1) ((key i).2.1) + 1)) / 2 + min ((key i).1) ((key i).2.1)) * 5 + ((key i).2.2)) 0 < 1000 * ((kt.1) + (kt.2.1)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (kt.1) (kt.2.1) * (max (kt.1) (kt.2.1) + 1)) / 2 + min (kt.1) (kt.2.1)) * 5 + (kt.2.2)) 0)
    (hR1 : ∀ kt ∈ grp, ∀ a b : Fin 23, (R kt).testBit (23 * a + b) = true → a ≠ b ∧ max a.val b.val < 11 + t ∧
      ¬ ((max a.val b.val = 9 ∧ min a.val b.val < kt.1) ∨
        (max a.val b.val = 10 ∧ (min a.val b.val < kt.2.2 ∨ (kt.1 ≤ min a.val b.val ∧ min a.val b.val < kt.1 + kt.2.1 - kt.2.2))) ∨
        (11 ≤ max a.val b.val ∧ min a.val b.val < 9)))
    (hR2 : ∀ kt ∈ grp, ∀ a b : Fin 23, (R kt).testBit (529 + (23 * a + b)) = true → a ≠ b ∧ max a.val b.val < 11 + t ∧
      ((max a.val b.val = 9 ∧ min a.val b.val < kt.1) ∨
        (max a.val b.val = 10 ∧ (min a.val b.val < kt.2.2 ∨ (kt.1 ≤ min a.val b.val ∧ min a.val b.val < kt.1 + kt.2.1 - kt.2.2))) ∨
        (11 ≤ max a.val b.val ∧ min a.val b.val < 9)))
    (hrun : ∀ (C : SimpleGraph (Fin 23)) (F : ℕ → Prop), C.CliqueFree 3 →
      (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
      (∀ J ∈ T :: N :: ((List.range n).map P ++ [Kst]), Imp C F J) → ∀ kt ∈ grp, Imp C F (R kt))
    (C : SimpleGraph (Fin 23)) (hC : C.CliqueFree 3)
    (hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w)
    (hmax : ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9)
    (hno : ¬ ∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧
      U.card = t + 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v)
    (I U : Finset (Fin 23)) (x y : Fin 23) (hI : I.card = 9) (hi : C.IsIndepSet (I : Set (Fin 23)))
    (hUc : U.card = t) (hUI : ∀ u ∈ U, ∀ v ∈ I, C.Adj u v)
    (ox : x ∉ I) (oy : y ∉ I) (oxy : x ≠ y) (nxy : ¬ C.Adj x y)
    (hle : (I.filter (C.Adj x)).card ≤ (I.filter (C.Adj y)).card) (h4 : (I.filter (C.Adj y)).card ≤ 4)
    (hmin : ∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = t → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      1000 * (((I.filter (C.Adj x)).card) + ((I.filter (C.Adj y)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) * (max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) + 1)) / 2 + min ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card)) * 5 + ((I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) 0 ≤ 1000 * (((J.filter (C.Adj u)).card) + ((J.filter (C.Adj v)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) * (max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) + 1)) / 2 + min ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card)) * 5 + ((J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card)) 0)
    (hrng : rng (1000 * (((I.filter (C.Adj x)).card) + ((I.filter (C.Adj y)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) * (max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) + 1)) / 2 + min ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card)) * 5 + ((I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) 0)) :
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  have hmask_iff : ∀ i j : Fin 12, i < j →
      ((40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false ↔ (i.val, j.val) ∉ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 4), (3, 11), (4, 5), (4, 6), (6, 7), (6, 8), (6, 10), (8, 9)] : List (ℕ × ℕ))) := by decide
  suffices htmpl : ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 4), (3, 11), (4, 5), (4, 6), (6, 7), (6, 8), (6, 10), (8, 9)] : List (ℕ × ℕ)) by
    obtain ⟨f, hf⟩ := htmpl
    exact ⟨f, fun i j hij hb hadj => (hmask_iff i j hij).mp hb (hf i j hij hadj)⟩
  by_contra hE
  have hm' : ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ I.card := hI ▸ hmax
  have h1 : 1 ≤ (I.filter (C.Adj x)).card := by
    simpa using M3A9DagSound.hall (J := {x}) hi hm' (by simp [SimpleGraph.IsIndepSet]) (by simpa using ox)
  have h2 := M3A9DagSound.hall (J := {x, y}) hi hm' (by
    simpa [SimpleGraph.IsIndepSet, Set.pairwise_insert, C.adj_comm y x] using fun _ => nxy) (by simp [ox, oy])
  rw [Finset.card_pair oxy] at h2
  replace h2 := h2.trans (Finset.card_le_card (t := I.filter (C.Adj x) ∪ I.filter (C.Adj y)) fun z hz => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left] at hz ⊢; tauto)
  have h3 := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
  have h5 := Finset.card_le_card (Finset.inter_subset_left (s₁ := I.filter (C.Adj x)) (s₂ := I.filter (C.Adj y)))
  obtain ⟨f, hf⟩ := exists_labelling_t hC ht hI hi hUc hUI ox oy oxy nxy h1 (by omega) h4 hle rfl rfl rfl
  have ht_mem := hgrp ⟨(I.filter (C.Adj x)).card, by omega⟩ ⟨(I.filter (C.Adj y)).card, by omega⟩
    ⟨(I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card, by omega⟩ ⟨⟨h1, hle, h5, by dsimp only; omega⟩, hrng⟩
  dsimp only at ht_mem
  generalize (I.filter (C.Adj x)).card = p at *
  generalize (I.filter (C.Adj y)).card = q at *
  generalize (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = c at *
  have hf' : ∀ a b : Fin 23, a ≠ b → max a.val b.val < 11 + t → (C.Adj (f a) (f b) ↔
      ((max a.val b.val = 9 ∧ min a.val b.val < p) ∨
        (max a.val b.val = 10 ∧ (min a.val b.val < c ∨ (p ≤ min a.val b.val ∧ min a.val b.val < p + q - c))) ∨
        (11 ≤ max a.val b.val ∧ min a.val b.val < 9))) := by
    intro a b hab h
    rcases lt_or_gt_of_ne hab with h' | h'
    · have e : a.val ≤ b.val := h'.le
      rw [max_eq_right e] at h ⊢; rw [min_eq_left e]; exact hf a b h' h
    · have e : b.val ≤ a.val := h'.le
      rw [max_eq_left e] at h ⊢; rw [min_eq_right e, C.adj_comm]; exact hf b a h' h
  let Fpred : ℕ → Prop := fun i => 1000 * (((key i).1) + ((key i).2.1)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((key i).1) ((key i).2.1) * (max ((key i).1) ((key i).2.1) + 1)) / 2 + min ((key i).1) ((key i).2.1)) * 5 + ((key i).2.2)) 0 < 1000 * ((p) + (q)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (p) (q) * (max (p) (q) + 1)) / 2 + min (p) (q)) * 5 + (c)) 0
  refine (hImp C Fpred _).mp (hrun C Fpred hC hM ?_ _ ht_mem) ⟨f, fun a b h => ?_, fun a b h => ?_,
    fun _ h => absurd h (Nat.not_lt_zero _), fun i h => ?_⟩
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, fun J hJ => ?_⟩⟩
    · exact M3A9DagSound.template_imp (n := 23) (q := 529) (r := 0) (C := C) (U := fun _ _ => True) (by norm_num)
        (hImp C _) hE hT
    · exact M3A9DagSound.indep_imp (n := 23) (q := 529) (r := 0) (C := C) (U := fun _ _ => True) (by norm_num)
        (hImp C _) (fun J hJ => Nat.lt_succ_of_le (hmax J hJ)) hN
    · rcases List.mem_append.mp hJ with hJp | hJk
      · obtain ⟨i, hin, rfl⟩ := List.mem_map.mp hJp
        obtain ⟨⟨k1, k2, k12, k31, k3⟩, hside, hPN, hPE⟩ := hP i (List.mem_range.mp hin)
        rw [hImp C Fpred (P i)]
        rintro ⟨f0, hf0N, hf0E, -, hf0F⟩
        let g0 : Fin 11 ↪ Fin 23 := ⟨fun a => f0 ⟨a.val, by omega⟩, fun a b e =>
          Fin.ext (by have := congrArg Fin.val (f0.injective e); simpa using this)⟩
        let U0 : Finset (Fin 23) := Finset.univ.map ⟨fun u : Fin t => f0 ⟨11 + u.val, by omega⟩,
          fun a b e => Fin.ext (by have := congrArg Fin.val (f0.injective e); simp at this; omega)⟩
        refine key_imp_t hmin k1 k2 k12 k31 k3 (hf0F i hside) (g := g0) (U := U0) (by simp [U0]) ?_ ?_
        · intro u hu a
          obtain ⟨u0, -, rfl⟩ := Finset.mem_map.mp hu
          exact (hf0E ⟨a.val, by omega⟩ ⟨11 + u0.val, by omega⟩ (hPE u0 a)).symm
        · intro a b hab hna
          exact hf0N ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (hPN a b hab hna)
      · rw [List.mem_singleton.mp hJk, hImp C Fpred Kst]
        rintro ⟨f0, -, hf0E, -, -⟩
        refine hno ⟨Finset.univ.map (vc.trans f0.toEmbedding), Finset.univ.map (uc.trans f0.toEmbedding),
          by simp, ?_, by simp, ?_⟩
        · intro a ha b hb _ hadj
          obtain ⟨b1, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
          obtain ⟨b2, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
          exact no_common hC (hf0E (vc b1) (uc 0) (hKst 0 b1)) (hf0E (vc b2) (uc 0) (hKst 0 b2)) hadj
        · intro u hu v hv
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hv
          exact (hf0E (vc b) (uc a) (hKst a b)).symm
  · obtain ⟨e1, e2, e3⟩ := hR1 _ ht_mem a b h
    exact fun ha => e3 ((hf' a b e1 e2).mp ha)
  · obtain ⟨e1, e2, e3⟩ := hR2 _ ht_mem a b h
    exact (hf' a b e1 e2).mpr e3
  · by_cases hk : i < 64
    · exact (hR0 _ ht_mem).2 ⟨i, hk⟩ h
    · rw [Nat.testBit_lt_two_pow ((hR0 _ ht_mem).1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
      cases h

/-- Permute a contiguous block `[lo, hi)` of `Fin 23` so elements satisfying `P` come first,
fixing all indices outside `[lo, hi)`. -/
theorem perm_split (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ 23) (P : Fin 23 → Prop) :
    ∃ (π : Fin 23 ≃ Fin 23) (k : ℕ), k ≤ hi - lo ∧
      (∀ i : Fin 23, i.val < lo ∨ hi ≤ i.val → π i = i) ∧
      (∀ i : Fin 23, lo ≤ i.val → i.val < hi → lo ≤ (π i).val ∧ (π i).val < hi) ∧
      (∀ i : Fin 23, lo ≤ i.val → i.val < hi → (P (π i) ↔ i.val < lo + k)) := by
  let B : Finset (Fin 23) := Finset.univ.filter fun i => lo ≤ i.val ∧ i.val < hi
  let B1 : Finset (Fin 23) := B.filter P
  let B0 : Finset (Fin 23) := B.filter fun i => ¬ P i
  let k : ℕ := B1.card
  have hBcard : B.card = hi - lo := by
    have hbij : B = (Finset.Ico lo hi).attach.image fun j => ⟨j.val, by
        have := (Finset.mem_Ico.mp j.property).2; omega⟩ := by
      ext i; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro h; exact ⟨i.val, h, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ico]
  have hdisj : Disjoint B1 B0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : B1 ∪ B0 = B := Finset.filter_union_filter_not_eq P B
  have hsum : B1.card + B0.card = hi - lo := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hBcard]
  have hk : k ≤ hi - lo := by dsimp [k]; omega
  let e1 : Fin B1.card ≃ B1 := (B1.equivFin).symm
  let e0 : Fin B0.card ≃ B0 := (B0.equivFin).symm
  let g : Fin 23 → Fin 23 := fun i =>
    if h1 : lo ≤ i.val ∧ i.val < lo + k then (e1 ⟨i.val - lo, by dsimp [k] at h1; omega⟩).val
    else if h2 : lo + k ≤ i.val ∧ i.val < hi then (e0 ⟨i.val - (lo + k), by dsimp [k] at h2; omega⟩).val
    else i
  have hg_B1 : ∀ i : Fin 23, lo ≤ i.val → i.val < lo + k → g i ∈ B1 := by
    intro i h1 h2; dsimp [g]; rw [dif_pos ⟨h1, h2⟩]; exact (e1 _).property
  have hg_B0 : ∀ i : Fin 23, lo + k ≤ i.val → i.val < hi → g i ∈ B0 := by
    intro i h1 h2; dsimp [g]; rw [dif_neg (by omega), dif_pos ⟨h1, h2⟩]; exact (e0 _).property
  have hg_out : ∀ i : Fin 23, i.val < lo ∨ hi ≤ i.val → g i = i := by
    intro i ho; dsimp [g]; rw [dif_neg (by omega), dif_neg (by omega)]
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha1 : lo ≤ a.val ∧ a.val < lo + k
    · by_cases hb1 : lo ≤ b.val ∧ b.val < lo + k
      · dsimp [g] at hab; rw [dif_pos ha1, dif_pos hb1] at hab
        have := e1.injective (Subtype.ext hab)
        have hval := congrArg Fin.val this; simp only at hval; exact Fin.ext (by omega)
      · by_cases hb2 : lo + k ≤ b.val ∧ b.val < hi
        · exact False.elim (Finset.disjoint_left.mp hdisj (hg_B1 a ha1.1 ha1.2) (hab ▸ hg_B0 b hb2.1 hb2.2))
        · have hmb := (Finset.mem_filter.mp (Finset.mem_filter.mp (hg_B1 a ha1.1 ha1.2)).1).2
          rw [hab, hg_out b (by omega)] at hmb; omega
    · by_cases ha2 : lo + k ≤ a.val ∧ a.val < hi
      · by_cases hb1 : lo ≤ b.val ∧ b.val < lo + k
        · exact False.elim (Finset.disjoint_left.mp hdisj (hg_B1 b hb1.1 hb1.2) (hab.symm ▸ hg_B0 a ha2.1 ha2.2))
        · by_cases hb2 : lo + k ≤ b.val ∧ b.val < hi
          · dsimp [g] at hab; rw [dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_pos hb2] at hab
            have := e0.injective (Subtype.ext hab)
            have hval := congrArg Fin.val this; simp only at hval; exact Fin.ext (by omega)
          · have hmb := (Finset.mem_filter.mp (Finset.mem_filter.mp (hg_B0 a ha2.1 ha2.2)).1).2
            rw [hab, hg_out b (by omega)] at hmb; omega
      · by_cases hb1 : lo ≤ b.val ∧ b.val < lo + k
        · have hmb := (Finset.mem_filter.mp (Finset.mem_filter.mp (hg_B1 b hb1.1 hb1.2)).1).2
          rw [← hab, hg_out a (by omega)] at hmb; omega
        · by_cases hb2 : lo + k ≤ b.val ∧ b.val < hi
          · have hmb := (Finset.mem_filter.mp (Finset.mem_filter.mp (hg_B0 b hb2.1 hb2.2)).1).2
            rw [← hab, hg_out a (by omega)] at hmb; omega
          · rw [hg_out a (by omega), hg_out b (by omega)] at hab; exact hab
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), k, hk, hg_out, ?_, ?_⟩
  · intro i h1 h2
    by_cases hlt : i.val < lo + k
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hg_B1 i h1 hlt)).1).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hg_B0 i (by omega) h2)).1).2
  · intro i h1 h2
    constructor
    · intro hP; by_contra hge
      exact (Finset.mem_filter.mp (hg_B0 i (by omega) h2)).2 hP
    · intro hlt; exact (Finset.mem_filter.mp (hg_B1 i h1 hlt)).2

/-- Generic raw runner: given a target state `R_tgt` realized by an equivalence `f : Fin 23 ≃ Fin 23`
with `side` bits strictly below `(p, q, c)`, derive the template embedding from `hrun`. -/
theorem solve_t_raw {t : ℕ} (ht : t ≤ 6) {n T N Kst R_tgt p q c : ℕ}
    {P : ℕ → ℕ} {key : ℕ → ℕ × ℕ × ℕ}
    {Imp : SimpleGraph (Fin 23) → (ℕ → Prop) → ℕ → Prop}
    (hImp : ∀ C F J, Imp C F J ↔ ¬ ∃ f : Fin 23 ≃ Fin 23,
      (∀ x y : Fin 23, J.testBit (23 * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin 23, J.testBit (529 + (23 * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < 0, ∀ y : Fin 23, J.testBit (2 * 529 + (23 * p + y)) = true → True) ∧
      ∀ p, J.testBit (2 * 529 + 23 * 0 + p) = true → F p)
    (hT : ∀ i j : Fin 12, i < j → (i.val, j.val) ∉ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 4), (3, 11), (4, 5), (4, 6), (6, 7), (6, 8), (6, 10), (8, 9)] : List (ℕ × ℕ)) → T.testBit (23 * i + j) = true)
    (hN : ∀ i j : Fin 10, i < j → N.testBit (23 * i + j) = true)
    (hP : ∀ i < n, ((key i).1 ≤ 4 ∧ (key i).2.1 ≤ 4 ∧ (key i).1 ≤ (key i).2.1 ∧ (key i).2.2 ≤ (key i).1 ∧ (key i).2.2 ≤ (key i).2.1) ∧
      (P i).testBit (2 * 529 + 23 * 0 + i) = true ∧
      (∀ a b : Fin 11, a < b →
        ¬ ((b.val = 9 ∧ a.val < (key i).1) ∨ (b.val = 10 ∧ (a.val < (key i).2.2 ∨
          ((key i).1 ≤ a.val ∧ a.val < (key i).1 + (key i).2.1 - (key i).2.2)))) →
        (P i).testBit (23 * a + b) = true) ∧
      (∀ (u : Fin t) (v : Fin 9), (P i).testBit (529 + (23 * v.val + (11 + u.val))) = true))
    (uc : Fin (t + 1) ↪ Fin 23) (vc : Fin 9 ↪ Fin 23)
    (hKst : ∀ (a : Fin (t + 1)) (b : Fin 9), Kst.testBit (529 + (23 * (vc b).val + (uc a).val)) = true)
    (hR0 : R_tgt < 2 ^ 1122 ∧ ∀ i : Fin 64, R_tgt.testBit (2 * 529 + 23 * 0 + i) = true →
      1000 * (((key i).1) + ((key i).2.1)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((key i).1) ((key i).2.1) * (max ((key i).1) ((key i).2.1) + 1)) / 2 + min ((key i).1) ((key i).2.1)) * 5 + ((key i).2.2)) 0 < 1000 * ((p) + (q)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (p) (q) * (max (p) (q) + 1)) / 2 + min (p) (q)) * 5 + (c)) 0)
    (hrun : ∀ (C : SimpleGraph (Fin 23)) (F : ℕ → Prop), C.CliqueFree 3 →
      (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
      (∀ J ∈ T :: N :: ((List.range n).map P ++ [Kst]), Imp C F J) → Imp C F R_tgt)
    (C : SimpleGraph (Fin 23)) (hC : C.CliqueFree 3)
    (hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w)
    (hmax : ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9)
    (hno : ¬ ∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧
      U.card = t + 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v)
    (hmin : ∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = t → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      1000 * ((p) + (q)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (p) (q) * (max (p) (q) + 1)) / 2 + min (p) (q)) * 5 + (c)) 0 ≤ 1000 * (((J.filter (C.Adj u)).card) + ((J.filter (C.Adj v)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) * (max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) + 1)) / 2 + min ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card)) * 5 + ((J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card)) 0)
    (f : Fin 23 ≃ Fin 23)
    (hfN : ∀ a b : Fin 23, R_tgt.testBit (23 * a + b) = true → ¬ C.Adj (f a) (f b))
    (hfE : ∀ a b : Fin 23, R_tgt.testBit (529 + (23 * a + b)) = true → C.Adj (f a) (f b)) :
    ∃ g : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (g i) (g j) := by
  have hmask_iff : ∀ i j : Fin 12, i < j →
      ((40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false ↔ (i.val, j.val) ∉ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 4), (3, 11), (4, 5), (4, 6), (6, 7), (6, 8), (6, 10), (8, 9)] : List (ℕ × ℕ))) := by decide
  suffices htmpl : ∃ g : Fin 12 ↪ Fin 23, ∀ i j, i < j → C.Adj (g i) (g j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 4), (3, 11), (4, 5), (4, 6), (6, 7), (6, 8), (6, 10), (8, 9)] : List (ℕ × ℕ)) by
    obtain ⟨g, hg⟩ := htmpl
    exact ⟨g, fun i j hij hb hadj => (hmask_iff i j hij).mp hb (hg i j hij hadj)⟩
  by_contra hE
  let Fpred : ℕ → Prop := fun i => 1000 * (((key i).1) + ((key i).2.1)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((key i).1) ((key i).2.1) * (max ((key i).1) ((key i).2.1) + 1)) / 2 + min ((key i).1) ((key i).2.1)) * 5 + ((key i).2.2)) 0 < 1000 * ((p) + (q)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (p) (q) * (max (p) (q) + 1)) / 2 + min (p) (q)) * 5 + (c)) 0
  refine (hImp C Fpred R_tgt).mp (hrun C Fpred hC hM ?_) ⟨f, hfN, hfE,
    fun _ h => absurd h (Nat.not_lt_zero _), fun i h => ?_⟩
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, fun J hJ => ?_⟩⟩
    · exact M3A9DagSound.template_imp (n := 23) (q := 529) (r := 0) (C := C) (U := fun _ _ => True) (by norm_num)
        (hImp C _) hE hT
    · exact M3A9DagSound.indep_imp (n := 23) (q := 529) (r := 0) (C := C) (U := fun _ _ => True) (by norm_num)
        (hImp C _) (fun J hJ => Nat.lt_succ_of_le (hmax J hJ)) hN
    · rcases List.mem_append.mp hJ with hJp | hJk
      · obtain ⟨i, hin, rfl⟩ := List.mem_map.mp hJp
        obtain ⟨⟨k1, k2, k12, k31, k3⟩, hside, hPN, hPE⟩ := hP i (List.mem_range.mp hin)
        rw [hImp C Fpred (P i)]
        rintro ⟨f0, hf0N, hf0E, -, hf0F⟩
        let g0 : Fin 11 ↪ Fin 23 := ⟨fun a => f0 ⟨a.val, by omega⟩, fun a b e =>
          Fin.ext (by have := congrArg Fin.val (f0.injective e); simpa using this)⟩
        let U0 : Finset (Fin 23) := Finset.univ.map ⟨fun u : Fin t => f0 ⟨11 + u.val, by omega⟩,
          fun a b e => Fin.ext (by have := congrArg Fin.val (f0.injective e); simp at this; omega)⟩
        refine key_imp_t hmin k1 k2 k12 k31 k3 (hf0F i hside) (g := g0) (U := U0) (by simp [U0]) ?_ ?_
        · intro u hu a
          obtain ⟨u0, -, rfl⟩ := Finset.mem_map.mp hu
          exact (hf0E ⟨a.val, by omega⟩ ⟨11 + u0.val, by omega⟩ (hPE u0 a)).symm
        · intro a b hab hna
          exact hf0N ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (hPN a b hab hna)
      · rw [List.mem_singleton.mp hJk, hImp C Fpred Kst]
        rintro ⟨f0, -, hf0E, -, -⟩
        refine hno ⟨Finset.univ.map (vc.trans f0.toEmbedding), Finset.univ.map (uc.trans f0.toEmbedding),
          by simp, ?_, by simp, ?_⟩
        · intro a ha b hb _ hadj
          obtain ⟨b1, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
          obtain ⟨b2, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
          exact no_common hC (hf0E (vc b1) (uc 0) (hKst 0 b1)) (hf0E (vc b2) (uc 0) (hKst 0 b2)) hadj
        · intro u hu v hv
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hv
          exact (hf0E (vc b) (uc a) (hKst a b)).symm
  · by_cases hk : i < 64
    · exact hR0.2 ⟨i, hk⟩ h
    · rw [Nat.testBit_lt_two_pow (hR0.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
      cases h

/-- Extend an L0 labelling `f : Fin 23 ≃ Fin 23` (valid on `< 11 + t`) to Level-1 (`< 12 + t`),
placing a common neighbor `w1` of `f p` and `f 9` at index `11 + t`. -/
theorem extend_l1 {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3)
    (hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w)
    {t p q c : ℕ} (ht : t ≤ 6) (hcp : c ≤ p) (hcq : c < q) (hb : p + q - c ≤ 9)
    (f : Fin 23 ≃ Fin 23)
    (hf : ∀ i j : Fin 23, i < j → j.val < 11 + t → (C.Adj (f i) (f j) ↔
      (j.val = 9 ∧ i.val < p) ∨
      (j.val = 10 ∧ (i.val < c ∨ (p ≤ i.val ∧ i.val < p + q - c))) ∨
      (11 ≤ j.val ∧ i.val < 9))) :
    ∃ (f1 : Fin 23 ≃ Fin 23) (k1 k2 : ℕ), k1 ≤ q - c - 1 ∧ k2 ≤ 9 - (p + q - c) ∧
      (∀ i j : Fin 23, i < j → j.val < 11 + t → (C.Adj (f1 i) (f1 j) ↔
        (j.val = 9 ∧ i.val < p) ∨
        (j.val = 10 ∧ (i.val < c ∨ (p ≤ i.val ∧ i.val < p + q - c))) ∨
        (11 ≤ j.val ∧ i.val < 9))) ∧
      (∀ i : Fin 23, i.val < 11 + t → (C.Adj (f1 i) (f1 ⟨11 + t, by omega⟩) ↔
        i.val = 9 ∨ i.val = p ∨ (p + 1 ≤ i.val ∧ i.val < p + 1 + k1) ∨
        (p + q - c ≤ i.val ∧ i.val < p + q - c + k2))) := by
  have hpx : ¬ C.Adj (f ⟨p, by omega⟩) (f ⟨9, by omega⟩) := by
    rw [hf ⟨p, by omega⟩ ⟨9, by omega⟩ (Fin.lt_def.mpr (by show p < 9; omega)) (by show 9 < 11 + t; omega)]
    simp only; omega
  have hne_px : f ⟨p, by omega⟩ ≠ f ⟨9, by omega⟩ := fun e => by
    have := congrArg Fin.val (f.injective e); simp at this; omega
  obtain ⟨w, hwp, hwx⟩ := hM _ _ hne_px hpx
  let wi : Fin 23 := f.symm w
  have hfwi : f wi = w := f.apply_symm_apply w
  have hwi_ge : 11 + t ≤ wi.val := by
    by_contra hlt; push Not at hlt
    by_cases h1 : wi.val < 9
    · by_cases h2 : wi.val = p
      · have heq : (⟨p, by omega⟩ : Fin 23) = wi := Fin.ext h2.symm
        exact C.irrefl ((congrArg f heq |>.trans hfwi) ▸ hwp)
      · rcases lt_or_gt_of_ne h2 with hlt' | hgt'
        · have h0 := (hf wi ⟨p, by omega⟩ (Fin.lt_def.mpr hlt') (by show p < 11 + t; omega)).mp (hfwi.symm ▸ hwp.symm)
          simp only at h0; omega
        · have h0 := (hf ⟨p, by omega⟩ wi (Fin.lt_def.mpr hgt') (by omega)).mp (hfwi.symm ▸ hwp)
          simp only at h0; omega
    · by_cases h9 : wi.val = 9
      · have heq : (⟨9, by omega⟩ : Fin 23) = wi := Fin.ext h9.symm
        exact C.irrefl ((congrArg f heq |>.trans hfwi) ▸ hwx)
      · have hgt9 : (⟨9, by omega⟩ : Fin 23) < wi := Fin.lt_def.mpr (by show 9 < wi.val; omega)
        have h0 := (hf ⟨9, by omega⟩ wi hgt9 hlt).mp (hfwi.symm ▸ hwx)
        simp only at h0; omega
  obtain ⟨π1, k1, hk1, h1out, h1in, h1P⟩ := perm_split (p + 1) (p + q - c) (by omega) (by omega) (fun u => C.Adj (f u) w)
  obtain ⟨π2, k2, hk2, h2out, h2in, h2P⟩ := perm_split (p + q - c) 9 (by omega) (by omega) (fun u => C.Adj (f u) w)
  let π3 : Fin 23 ≃ Fin 23 := Equiv.swap ⟨11 + t, by omega⟩ wi
  let π : Fin 23 ≃ Fin 23 := π1.trans (π2.trans π3)
  have h3fix : ∀ u : Fin 23, u.val < 11 + t → π3 u = u := fun u hu =>
    Equiv.swap_apply_of_ne_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; omega)
  have hπ_lt : ∀ u : Fin 23, u.val < 11 + t → (π u).val < 11 + t := by
    intro u hu
    by_cases hA : p + 1 ≤ u.val ∧ u.val < p + q - c
    · have u1 := h1in u hA.1 hA.2; dsimp [π]; rw [h2out _ (Or.inl (by omega)), h3fix _ (by omega)]; omega
    · by_cases hB : p + q - c ≤ u.val ∧ u.val < 9
      · have u2 := h2in u hB.1 hB.2; dsimp [π]; rw [h1out _ (Or.inr (by omega)), h3fix _ (by omega)]; omega
      · dsimp [π]; rw [h1out _ (by omega), h2out _ (by omega), h3fix _ hu]; exact hu
  have hπ_c : ∀ u : Fin 23, u.val < 11 + t → ((π u).val < c ↔ u.val < c) := by
    intro u hu
    by_cases hA : p + 1 ≤ u.val ∧ u.val < p + q - c
    · have u1 := h1in u hA.1 hA.2; dsimp [π]; rw [h2out _ (Or.inl (by omega)), h3fix _ (by omega)]; omega
    · by_cases hB : p + q - c ≤ u.val ∧ u.val < 9
      · have u2 := h2in u hB.1 hB.2; dsimp [π]; rw [h1out _ (Or.inr (by omega)), h3fix _ (by omega)]; omega
      · dsimp [π]; rw [h1out _ (by omega), h2out _ (by omega), h3fix _ hu]
  have hπ_p : ∀ u : Fin 23, u.val < 11 + t → ((π u).val < p ↔ u.val < p) := by
    intro u hu
    by_cases hA : p + 1 ≤ u.val ∧ u.val < p + q - c
    · have u1 := h1in u hA.1 hA.2; dsimp [π]; rw [h2out _ (Or.inl (by omega)), h3fix _ (by omega)]; omega
    · by_cases hB : p + q - c ≤ u.val ∧ u.val < 9
      · have u2 := h2in u hB.1 hB.2; dsimp [π]; rw [h1out _ (Or.inr (by omega)), h3fix _ (by omega)]; omega
      · dsimp [π]; rw [h1out _ (by omega), h2out _ (by omega), h3fix _ hu]
  have hπ_B : ∀ u : Fin 23, u.val < 11 + t → ((p ≤ (π u).val ∧ (π u).val < p + q - c) ↔ (p ≤ u.val ∧ u.val < p + q - c)) := by
    intro u hu
    by_cases hA : p + 1 ≤ u.val ∧ u.val < p + q - c
    · have u1 := h1in u hA.1 hA.2; dsimp [π]; rw [h2out _ (Or.inl (by omega)), h3fix _ (by omega)]; omega
    · by_cases hB : p + q - c ≤ u.val ∧ u.val < 9
      · have u2 := h2in u hB.1 hB.2; dsimp [π]; rw [h1out _ (Or.inr (by omega)), h3fix _ (by omega)]; omega
      · dsimp [π]; rw [h1out _ (by omega), h2out _ (by omega), h3fix _ hu]
  have hπ_9 : ∀ u : Fin 23, u.val < 11 + t → ((π u).val < 9 ↔ u.val < 9) := by
    intro u hu
    by_cases hA : p + 1 ≤ u.val ∧ u.val < p + q - c
    · have u1 := h1in u hA.1 hA.2; dsimp [π]; rw [h2out _ (Or.inl (by omega)), h3fix _ (by omega)]; omega
    · by_cases hB : p + q - c ≤ u.val ∧ u.val < 9
      · have u2 := h2in u hB.1 hB.2; dsimp [π]; rw [h1out _ (Or.inr (by omega)), h3fix _ (by omega)]; omega
      · dsimp [π]; rw [h1out _ (by omega), h2out _ (by omega), h3fix _ hu]
  have hπ_fix : ∀ u : Fin 23, (u.val ≤ p ∨ (9 ≤ u.val ∧ u.val < 11 + t)) → π u = u := fun u hu => by
    dsimp [π]; rw [h1out _ (by omega), h2out _ (by omega), h3fix _ (by omega)]
  have hπ_eq9 : ∀ u : Fin 23, u.val < 11 + t → ((π u).val = 9 ↔ u.val = 9) := fun u hu => by
    by_cases h : u.val < 9
    · have := (hπ_9 u hu).mpr h; omega
    · rw [hπ_fix u (by omega)]
  have hπ_eq10 : ∀ u : Fin 23, u.val < 11 + t → ((π u).val = 10 ↔ u.val = 10) := fun u hu => by
    by_cases h : u.val < 9
    · have := (hπ_9 u hu).mpr h; omega
    · rw [hπ_fix u (by omega)]
  have hπ_ge11 : ∀ u : Fin 23, u.val < 11 + t → (11 ≤ (π u).val ↔ 11 ≤ u.val) := fun u hu => by
    by_cases h : u.val < 9
    · have := (hπ_9 u hu).mpr h; omega
    · rw [hπ_fix u (by omega)]
  have hfw1 : (π.trans f) ⟨11 + t, by omega⟩ = w := by
    have : π ⟨11 + t, by omega⟩ = wi := by
      dsimp [π]; rw [h1out _ (Or.inr (by simp; omega)), h2out _ (Or.inr (by simp; omega))]; exact Equiv.swap_apply_left _ _
    simp only [Equiv.trans_apply, this]; exact hfwi
  refine ⟨π.trans f, k1, k2, by omega, by omega, ?_, ?_⟩
  · intro i j hij hj
    have hi : i.val < 11 + t := by omega
    have hne : π i ≠ π j := fun e => (ne_of_lt hij) (π.injective e)
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · simp only [Equiv.trans_apply]
      rw [hf (π i) (π j) hlt' (hπ_lt j hj), hπ_eq9 j hj, hπ_p i hi, hπ_eq10 j hj, hπ_c i hi, hπ_B i hi, hπ_ge11 j hj, hπ_9 i hi]
    · simp only [Equiv.trans_apply]
      rw [C.adj_comm, hf (π j) (π i) hgt' (hπ_lt i hi), hπ_eq9 i hi, hπ_p j hj, hπ_eq10 i hi, hπ_c j hj, hπ_B j hj, hπ_ge11 i hi, hπ_9 j hj]
      have hijv : i.val < j.val := hij
      have : j.val < 9 := by
        by_contra hge
        have hej : π j = j := hπ_fix j (by omega)
        have : i.val < 9 := by
          by_contra hgei
          have hei : π i = i := hπ_fix i (by omega)
          rw [hei, hej] at hgt'; exact absurd hgt' (not_lt.mpr hij.le)
        have hpi9 := (hπ_9 i hi).mpr this
        rw [hej] at hgt'; have : j.val < (π i).val := hgt'; omega
      constructor <;> intro h <;> omega
  · intro i hi
    rw [hfw1]
    by_cases hA : p + 1 ≤ i.val ∧ i.val < p + q - c
    · have eπ : π i = π1 i := by
        have u1 := h1in i hA.1 hA.2
        dsimp [π]; rw [h2out _ (Or.inl (by omega)), h3fix _ (by omega)]
      simp only [Equiv.trans_apply, eπ]; rw [h1P i hA.1 hA.2]; constructor <;> intro h <;> omega
    · by_cases hB : p + q - c ≤ i.val ∧ i.val < 9
      · have eπ : π i = π2 i := by
          have u2 := h2in i hB.1 hB.2
          dsimp [π]; rw [h1out _ (Or.inr (by omega)), h3fix _ (by omega)]
        simp only [Equiv.trans_apply, eπ]; rw [h2P i hB.1 hB.2]; constructor <;> intro h <;> omega
      · have eπ : π i = i := hπ_fix i (by omega)
        simp only [Equiv.trans_apply, eπ]
        by_cases hi9 : i.val = 9
        · have : i = ⟨9, by omega⟩ := Fin.ext hi9; rw [this]; exact iff_of_true hwx (by simp)
        · by_cases hip : i.val = p
          · have : i = ⟨p, by omega⟩ := Fin.ext hip; rw [this]; exact iff_of_true hwp (by simp)
          · apply iff_of_false _ (by omega)
            intro hadj
            by_cases hip' : i.val < p
            · have e1 := (hf i ⟨9, by omega⟩ (Fin.lt_def.mpr (by show i.val < 9; omega)) (by show 9 < 11 + t; omega)).mpr (by simp [hip'])
              exact no_common hC e1 hwx.symm hadj
            · by_cases hi10 : i.val = 10
              · have : i = ⟨10, by omega⟩ := Fin.ext hi10; rw [this] at hadj
                have e1 := (hf ⟨p, by omega⟩ ⟨10, by omega⟩ (Fin.lt_def.mpr (by show p < 10; omega)) (by show 10 < 11 + t; omega)).mpr (by simp; omega)
                exact no_common hC e1.symm hwp.symm hadj
              · have e1 := (hf ⟨p, by omega⟩ i (Fin.lt_def.mpr (by show p < i.val; omega)) hi).mpr (by simp; omega)
                exact no_common hC e1.symm hwp.symm hadj

/-- Extend an L1 labelling `f1 : Fin 23 ≃ Fin 23` (valid on `< 12 + t`) to Level-2 (`< 13 + t`),
placing a common neighbor `w2` of `f1 c` and `f1 10` at index `12 + t`. -/
theorem extend_l2 {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3)
    (hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w)
    {t p q c k1 k2 : ℕ} (ht : t ≤ 6) (hcp : c < p) (hcq : c < q) (hb : p + q - c ≤ 9)
    (hk1 : k1 ≤ q - c - 1) (hk2 : k2 ≤ 9 - (p + q - c))
    (f1 : Fin 23 ≃ Fin 23)
    (hf1 : ∀ i j : Fin 23, i < j → j.val < 11 + t → (C.Adj (f1 i) (f1 j) ↔
      (j.val = 9 ∧ i.val < p) ∨
      (j.val = 10 ∧ (i.val < c ∨ (p ≤ i.val ∧ i.val < p + q - c))) ∨
      (11 ≤ j.val ∧ i.val < 9)))
    (hw1 : ∀ i : Fin 23, i.val < 11 + t → (C.Adj (f1 i) (f1 ⟨11 + t, by omega⟩) ↔
      i.val = 9 ∨ i.val = p ∨ (p + 1 ≤ i.val ∧ i.val < p + 1 + k1) ∨
      (p + q - c ≤ i.val ∧ i.val < p + q - c + k2))) :
    ∃ (f2 : Fin 23 ≃ Fin 23) (e12 m1 m2 m3 : ℕ),
      e12 ≤ 1 ∧ m1 ≤ p - c - 1 ∧ m2 ≤ (if e12 = 1 then 0 else k2) ∧ m3 ≤ 9 - (p + q - c + k2) ∧
      (∀ i j : Fin 23, i < j → j.val < 11 + t → (C.Adj (f2 i) (f2 j) ↔
        (j.val = 9 ∧ i.val < p) ∨
        (j.val = 10 ∧ (i.val < c ∨ (p ≤ i.val ∧ i.val < p + q - c))) ∨
        (11 ≤ j.val ∧ i.val < 9))) ∧
      (∀ i : Fin 23, i.val < 11 + t → (C.Adj (f2 i) (f2 ⟨11 + t, by omega⟩) ↔
        i.val = 9 ∨ i.val = p ∨ (p + 1 ≤ i.val ∧ i.val < p + 1 + k1) ∨
        (p + q - c ≤ i.val ∧ i.val < p + q - c + k2))) ∧
      (∀ i : Fin 23, i.val < 12 + t → (C.Adj (f2 i) (f2 ⟨12 + t, by omega⟩) ↔
        i.val = 10 ∨ i.val = c ∨ (e12 = 1 ∧ i.val = 11 + t) ∨
        (c + 1 ≤ i.val ∧ i.val < c + 1 + m1) ∨
        (e12 = 0 ∧ p + q - c ≤ i.val ∧ i.val < p + q - c + m2) ∨
        (p + q - c + k2 ≤ i.val ∧ i.val < p + q - c + k2 + m3))) := by
  have hcy : ¬ C.Adj (f1 ⟨c, by omega⟩) (f1 ⟨10, by omega⟩) := by
    rw [hf1 ⟨c, by omega⟩ ⟨10, by omega⟩ (Fin.lt_def.mpr (by show c < 10; omega)) (by show 10 < 11 + t; omega)]
    simp only; omega
  have hne_cy : f1 ⟨c, by omega⟩ ≠ f1 ⟨10, by omega⟩ := fun e => by
    have := congrArg Fin.val (f1.injective e); simp at this; omega
  obtain ⟨w, hwc, hwy⟩ := hM _ _ hne_cy hcy
  let wi : Fin 23 := f1.symm w
  have hfwi : f1 wi = w := f1.apply_symm_apply w
  have hwi_ge : 12 + t ≤ wi.val := by
    by_contra hlt; push Not at hlt
    by_cases h1 : wi.val < 9
    · by_cases h2 : wi.val = c
      · have heq : (⟨c, by omega⟩ : Fin 23) = wi := Fin.ext h2.symm
        exact C.irrefl ((congrArg f1 heq |>.trans hfwi) ▸ hwc)
      · rcases lt_or_gt_of_ne h2 with hlt' | hgt'
        · have h0 := (hf1 wi ⟨c, by omega⟩ (Fin.lt_def.mpr hlt') (by show c < 11 + t; omega)).mp (hfwi.symm ▸ hwc.symm)
          simp only at h0; omega
        · have h0 := (hf1 ⟨c, by omega⟩ wi (Fin.lt_def.mpr hgt') (by omega)).mp (hfwi.symm ▸ hwc)
          simp only at h0; omega
    · by_cases h9 : wi.val = 9
      · have heq : (⟨9, by omega⟩ : Fin 23) = wi := Fin.ext h9.symm
        have : f1 ⟨9, by omega⟩ = w := (congrArg f1 heq).trans hfwi
        have h0 := (hf1 ⟨9, by omega⟩ ⟨10, by omega⟩ (Fin.lt_def.mpr (by norm_num)) (by show 10 < 11 + t; omega)).mp (this.symm ▸ hwy.symm)
        simp only at h0; omega
      · by_cases h10 : wi.val = 10
        · have heq : (⟨10, by omega⟩ : Fin 23) = wi := Fin.ext h10.symm
          exact C.irrefl ((congrArg f1 heq |>.trans hfwi) ▸ hwy)
        · by_cases hw1i : wi.val = 11 + t
          · have heq : (⟨11 + t, by omega⟩ : Fin 23) = wi := Fin.ext hw1i.symm
            have : f1 ⟨11 + t, by omega⟩ = w := (congrArg f1 heq).trans hfwi
            have h0 := (hw1 ⟨10, by omega⟩ (by show 10 < 11 + t; omega)).mp (this.symm ▸ hwy)
            simp only at h0; omega
          · have h0 := (hf1 ⟨10, by omega⟩ wi (Fin.lt_def.mpr (by show 10 < wi.val; omega)) (by omega)).mp (hfwi.symm ▸ hwy)
            simp only at h0; omega
  let b_end := p + q - c
  obtain ⟨π1, m1, hm1, h1out, h1in, h1P⟩ := perm_split (c + 1) p (by omega) (by omega) (fun u => C.Adj (f1 u) w)
  obtain ⟨π2, m2_raw, hm2_raw, h2out, h2in, h2P⟩ := perm_split b_end (b_end + k2) (by omega) (by omega) (fun u => C.Adj (f1 u) w)
  obtain ⟨π3, m3, hm3, h3out, h3in, h3P⟩ := perm_split (b_end + k2) 9 (by omega) (by omega) (fun u => C.Adj (f1 u) w)
  let π4 : Fin 23 ≃ Fin 23 := Equiv.swap ⟨12 + t, by omega⟩ wi
  let π : Fin 23 ≃ Fin 23 := π1.trans (π2.trans (π3.trans π4))
  have h4fix : ∀ u : Fin 23, u.val < 12 + t → π4 u = u := fun u hu =>
    Equiv.swap_apply_of_ne_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; omega)
  have hπ_fix : ∀ u : Fin 23, (u.val ≤ c ∨ (p ≤ u.val ∧ u.val < b_end) ∨ (9 ≤ u.val ∧ u.val < 12 + t)) → π u = u := fun u hu => by
    dsimp [π]; rw [h1out _ (by omega), h2out _ (by omega), h3out _ (by omega), h4fix _ (by omega)]
  have hπ_blk : ∀ u : Fin 23, u.val < 12 + t →
      (c + 1 ≤ u.val ∧ u.val < p → c + 1 ≤ (π u).val ∧ (π u).val < p) ∧
      (b_end ≤ u.val ∧ u.val < b_end + k2 → b_end ≤ (π u).val ∧ (π u).val < b_end + k2) ∧
      (b_end + k2 ≤ u.val ∧ u.val < 9 → b_end + k2 ≤ (π u).val ∧ (π u).val < 9) := by
    intro u hu; refine ⟨fun hA => ?_, fun hB => ?_, fun hC0 => ?_⟩
    · have u1 := h1in u hA.1 hA.2; dsimp [π]; rw [h2out _ (Or.inl (by omega)), h3out _ (Or.inl (by omega)), h4fix _ (by omega)]; exact u1
    · have u2 := h2in u hB.1 hB.2; dsimp [π]; rw [h1out _ (Or.inr (by omega)), h3out _ (Or.inl (by omega)), h4fix _ (by omega)]; exact u2
    · have u3 := h3in u hC0.1 hC0.2; dsimp [π]; rw [h1out _ (Or.inr (by omega)), h2out _ (Or.inr (by omega)), h4fix _ (by omega)]; exact u3
  have hπ_lt11 : ∀ u : Fin 23, u.val < 11 + t → (π u).val < 11 + t := by
    intro u hu; have hb' := hπ_blk u (by omega)
    by_cases hA : c + 1 ≤ u.val ∧ u.val < p; · have := hb'.1 hA; omega
    by_cases hB : b_end ≤ u.val ∧ u.val < b_end + k2; · have := hb'.2.1 hB; omega
    by_cases hC0 : b_end + k2 ≤ u.val ∧ u.val < 9; · have := hb'.2.2 hC0; omega
    rw [hπ_fix u (by omega)]; exact hu
  have hπ_p : ∀ u : Fin 23, u.val < 11 + t → ((π u).val < p ↔ u.val < p) := by
    intro u hu; have hb' := hπ_blk u (by omega)
    by_cases hA : c + 1 ≤ u.val ∧ u.val < p; · have := hb'.1 hA; omega
    by_cases hB : b_end ≤ u.val ∧ u.val < b_end + k2; · have := hb'.2.1 hB; omega
    by_cases hC0 : b_end + k2 ≤ u.val ∧ u.val < 9; · have := hb'.2.2 hC0; omega
    rw [hπ_fix u (by omega)]
  have hπ_c : ∀ u : Fin 23, u.val < 11 + t → ((π u).val < c ↔ u.val < c) := by
    intro u hu; have hb' := hπ_blk u (by omega)
    by_cases hA : c + 1 ≤ u.val ∧ u.val < p; · have := hb'.1 hA; omega
    by_cases hB : b_end ≤ u.val ∧ u.val < b_end + k2; · have := hb'.2.1 hB; omega
    by_cases hC0 : b_end + k2 ≤ u.val ∧ u.val < 9; · have := hb'.2.2 hC0; omega
    rw [hπ_fix u (by omega)]
  have hπ_B : ∀ u : Fin 23, u.val < 11 + t → ((p ≤ (π u).val ∧ (π u).val < b_end) ↔ (p ≤ u.val ∧ u.val < b_end)) := by
    intro u hu; have hb' := hπ_blk u (by omega)
    by_cases hA : c + 1 ≤ u.val ∧ u.val < p; · have := hb'.1 hA; omega
    by_cases hB : b_end ≤ u.val ∧ u.val < b_end + k2; · have := hb'.2.1 hB; omega
    by_cases hC0 : b_end + k2 ≤ u.val ∧ u.val < 9; · have := hb'.2.2 hC0; omega
    rw [hπ_fix u (by omega)]
  have hπ_B1 : ∀ u : Fin 23, u.val < 11 + t → ((p + 1 ≤ (π u).val ∧ (π u).val < p + 1 + k1) ↔ (p + 1 ≤ u.val ∧ u.val < p + 1 + k1)) := by
    intro u hu; have hb' := hπ_blk u (by omega)
    by_cases hA : c + 1 ≤ u.val ∧ u.val < p; · have := hb'.1 hA; omega
    by_cases hB : b_end ≤ u.val ∧ u.val < b_end + k2; · have := hb'.2.1 hB; omega
    by_cases hC0 : b_end + k2 ≤ u.val ∧ u.val < 9; · have := hb'.2.2 hC0; omega
    rw [hπ_fix u (by omega)]
  have hπ_F1 : ∀ u : Fin 23, u.val < 11 + t → ((b_end ≤ (π u).val ∧ (π u).val < b_end + k2) ↔ (b_end ≤ u.val ∧ u.val < b_end + k2)) := by
    intro u hu; have hb' := hπ_blk u (by omega)
    by_cases hA : c + 1 ≤ u.val ∧ u.val < p; · have := hb'.1 hA; omega
    by_cases hB : b_end ≤ u.val ∧ u.val < b_end + k2; · have := hb'.2.1 hB; omega
    by_cases hC0 : b_end + k2 ≤ u.val ∧ u.val < 9; · have := hb'.2.2 hC0; omega
    rw [hπ_fix u (by omega)]
  have hπ_eqp : ∀ u : Fin 23, u.val < 11 + t → ((π u).val = p ↔ u.val = p) := by
    intro u hu; have hb' := hπ_blk u (by omega)
    by_cases hA : c + 1 ≤ u.val ∧ u.val < p; · have := hb'.1 hA; omega
    by_cases hB : b_end ≤ u.val ∧ u.val < b_end + k2; · have := hb'.2.1 hB; omega
    by_cases hC0 : b_end + k2 ≤ u.val ∧ u.val < 9; · have := hb'.2.2 hC0; omega
    rw [hπ_fix u (by omega)]
  have hπ_9 : ∀ u : Fin 23, u.val < 11 + t → ((π u).val < 9 ↔ u.val < 9) := by
    intro u hu; have hb' := hπ_blk u (by omega)
    by_cases hA : c + 1 ≤ u.val ∧ u.val < p; · have := hb'.1 hA; omega
    by_cases hB : b_end ≤ u.val ∧ u.val < b_end + k2; · have := hb'.2.1 hB; omega
    by_cases hC0 : b_end + k2 ≤ u.val ∧ u.val < 9; · have := hb'.2.2 hC0; omega
    rw [hπ_fix u (by omega)]
  have hπ_eq9 : ∀ u : Fin 23, u.val < 11 + t → ((π u).val = 9 ↔ u.val = 9) := fun u hu => by
    by_cases h : u.val < 9; · have := (hπ_9 u hu).mpr h; omega
    · rw [hπ_fix u (by omega)]
  have hπ_eq10 : ∀ u : Fin 23, u.val < 11 + t → ((π u).val = 10 ↔ u.val = 10) := fun u hu => by
    by_cases h : u.val < 9; · have := (hπ_9 u hu).mpr h; omega
    · rw [hπ_fix u (by omega)]
  have hπ_ge11 : ∀ u : Fin 23, u.val < 11 + t → (11 ≤ (π u).val ↔ 11 ≤ u.val) := fun u hu => by
    by_cases h : u.val < 9; · have := (hπ_9 u hu).mpr h; omega
    · rw [hπ_fix u (by omega)]
  have hfw2 : (π.trans f1) ⟨12 + t, by omega⟩ = w := by
    have : π ⟨12 + t, by omega⟩ = wi := by
      dsimp [π]; rw [h1out _ (Or.inr (by simp; omega)), h2out _ (Or.inr (by simp; omega)), h3out _ (Or.inr (by simp; omega))]
      exact Equiv.swap_apply_left _ _
    simp only [Equiv.trans_apply, this]; exact hfwi
  let vw1 : Fin 23 := ⟨11 + t, by omega⟩
  let e12 : ℕ := if C.Adj (f1 vw1) w then 1 else 0
  have he12 : e12 ≤ 1 := by dsimp [e12]; split_ifs <;> omega
  have hm2_zero : C.Adj (f1 vw1) w → m2_raw = 0 := by
    intro h12; by_contra hne
    have h1 := (h2P ⟨b_end, by omega⟩ (by simp) (by simp; omega)).mpr (by simp; omega)
    have u2 := h2in ⟨b_end, by omega⟩ (by simp) (by simp; omega)
    have ew1 := (hw1 (π2 ⟨b_end, by omega⟩) (by omega)).mpr (by omega)
    exact no_common hC ew1 h12.symm h1
  let m2 : ℕ := if e12 = 1 then 0 else m2_raw
  have hm2_eq : m2 = m2_raw := by
    dsimp [m2, e12]; by_cases h12 : C.Adj (f1 vw1) w
    · simp only [h12, ↓reduceIte]; exact (hm2_zero h12).symm
    · simp only [h12, ↓reduceIte, zero_ne_one]
  refine ⟨π.trans f1, e12, m1, m2, m3, he12, by omega, by dsimp [m2]; split_ifs <;> omega, by omega, ?_, ?_, ?_⟩
  · intro i j hij hj
    have hi : i.val < 11 + t := by omega
    have hne : π i ≠ π j := fun e => (ne_of_lt hij) (π.injective e)
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · simp only [Equiv.trans_apply]
      rw [hf1 (π i) (π j) hlt' (hπ_lt11 j hj), hπ_eq9 j hj, hπ_p i hi, hπ_eq10 j hj, hπ_c i hi, hπ_B i hi, hπ_ge11 j hj, hπ_9 i hi]
    · simp only [Equiv.trans_apply]
      rw [C.adj_comm, hf1 (π j) (π i) hgt' (hπ_lt11 i hi), hπ_eq9 i hi, hπ_p j hj, hπ_eq10 i hi, hπ_c j hj, hπ_B j hj, hπ_ge11 i hi, hπ_9 j hj]
      have hijv : i.val < j.val := hij
      have : j.val < 9 := by
        by_contra hge
        have hej : π j = j := hπ_fix j (by omega)
        have : i.val < 9 := by
          by_contra hgei
          have hei : π i = i := hπ_fix i (by omega)
          rw [hei, hej] at hgt'; exact absurd hgt' (not_lt.mpr hij.le)
        have hpi9 := (hπ_9 i hi).mpr this
        rw [hej] at hgt'; have : j.val < (π i).val := hgt'; omega
      constructor <;> intro h <;> omega
  · intro i hi
    have hpw1 : π vw1 = vw1 := hπ_fix vw1 (by simp [vw1]; omega)
    simp only [Equiv.trans_apply, show (⟨11 + t, by omega⟩ : Fin 23) = vw1 from rfl, hpw1]
    rw [hw1 (π i) (hπ_lt11 i hi), hπ_eq9 i hi, hπ_eqp i hi, hπ_B1 i hi, hπ_F1 i hi]
  · intro i hi
    rw [hfw2]
    by_cases hA : c + 1 ≤ i.val ∧ i.val < p
    · have eπ : π i = π1 i := by
        have u1 := h1in i hA.1 hA.2
        dsimp [π]; rw [h2out _ (Or.inl (by omega)), h3out _ (Or.inl (by omega)), h4fix _ (by omega)]
      simp only [Equiv.trans_apply, eπ]; rw [h1P i hA.1 hA.2]; constructor <;> intro h <;> omega
    · by_cases hB : b_end ≤ i.val ∧ i.val < b_end + k2
      · have eπ : π i = π2 i := by
          have u2 := h2in i hB.1 hB.2
          dsimp [π]; rw [h1out _ (Or.inr (by omega)), h3out _ (Or.inl (by omega)), h4fix _ (by omega)]
        simp only [Equiv.trans_apply, eπ]; rw [h2P i hB.1 hB.2]
        by_cases he : e12 = 1
        · have : m2_raw = 0 := by rw [← hm2_eq]; dsimp [m2]; rw [if_pos he]
          constructor <;> intro h <;> omega
        · rw [← hm2_eq]; constructor <;> intro h <;> omega
      · by_cases hC0 : b_end + k2 ≤ i.val ∧ i.val < 9
        · have eπ : π i = π3 i := by
            have u3 := h3in i hC0.1 hC0.2
            dsimp [π]; rw [h1out _ (Or.inr (by omega)), h2out _ (Or.inr (by omega)), h4fix _ (by omega)]
          simp only [Equiv.trans_apply, eπ]; rw [h3P i hC0.1 hC0.2]; constructor <;> intro h <;> omega
        · have eπ : π i = i := hπ_fix i (by omega)
          simp only [Equiv.trans_apply, eπ]
          by_cases hi10 : i.val = 10
          · have : i = ⟨10, by omega⟩ := Fin.ext hi10; rw [this]; exact iff_of_true hwy (by simp)
          · by_cases hic : i.val = c
            · have : i = ⟨c, by omega⟩ := Fin.ext hic; rw [this]; exact iff_of_true hwc (by simp)
            · by_cases hiw1 : i.val = 11 + t
              · have : i = vw1 := Fin.ext hiw1; rw [this]
                dsimp [e12]; by_cases h12 : C.Adj (f1 vw1) w
                · simp only [h12, ↓reduceIte]; exact iff_of_true trivial (by simp [vw1])
                · simp only [h12, ↓reduceIte]; exact iff_of_false not_false (by simp [vw1]; omega)
              · apply iff_of_false _ (by omega)
                intro hadj
                by_cases hi9 : i.val = 9
                · have : i = ⟨9, by omega⟩ := Fin.ext hi9; rw [this] at hadj
                  have e1 := (hf1 ⟨c, by omega⟩ ⟨9, by omega⟩ (Fin.lt_def.mpr (by show c < 9; omega)) (by show 9 < 11 + t; omega)).mpr (by simp [hcp])
                  exact no_common hC e1.symm hwc.symm hadj
                · by_cases hic' : i.val < c ∨ (p ≤ i.val ∧ i.val < b_end)
                  · have e1 := (hf1 i ⟨10, by omega⟩ (Fin.lt_def.mpr (by show i.val < 10; omega)) (by show 10 < 11 + t; omega)).mpr (by simp; omega)
                    exact no_common hC e1 hwy.symm hadj
                  · have e1 := (hf1 ⟨c, by omega⟩ i (Fin.lt_def.mpr (by show c < i.val; omega)) (by omega)).mpr (by simp; omega)
                    exact no_common hC e1.symm hwc.symm hadj

end M3A9Size

end

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1

/-- Universal-vertex count t = 0 (max degree at most 8) for m3 with alpha = 9. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 0 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Universal-vertex count t = 1 for m3 with alpha = 9. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 2 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Universal-vertex count t = 2 for m3 with alpha = 9. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 2 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 3 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Universal-vertex count at least 3 for m3 with alpha = 9. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 3 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 C hC hM _ I hIc hIi hmax
  by_cases hu1 : (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v)
  · by_cases hu2 : (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 2 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v)
    · by_cases hu3 : (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 3 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v)
      · exact h4 C hC hM hmax hu3
      · exact h3 C hC hM hmax hu2 hu3
    · exact h2 C hC hM hmax hu1 hu2
  · exact h1 C hC hM hmax ⟨I, ∅, hIc, hIi, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩ hu1

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1
