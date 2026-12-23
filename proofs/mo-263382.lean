import OMAStatements.S_mo_263382

open OMA.S_mo_263382

namespace OMA.P_mo_263382

/-! ### Section 1: Wreath product with `ZMod m` -/

structure Wreath (G : Type*) (m : ℕ) where
  fn : ZMod m → G
  shift : ZMod m

namespace Wreath

variable {G : Type*} {m : ℕ}

lemma ext {x y : Wreath G m} (h1 : x.fn = y.fn) (h2 : x.shift = y.shift) : x = y := by
  cases x; cases y; simp_all

instance [Group G] : Group (Wreath G m) where
  mul x y := ⟨fun i => x.fn i * y.fn (i + x.shift), x.shift + y.shift⟩
  one := ⟨fun _ => 1, 0⟩
  inv x := ⟨fun i => (x.fn (i - x.shift))⁻¹, -x.shift⟩
  mul_assoc x y z := by
    apply ext
    · funext i
      show (x.fn i * y.fn (i + x.shift)) * z.fn (i + (x.shift + y.shift)) =
        x.fn i * (y.fn (i + x.shift) * z.fn (i + x.shift + y.shift))
      rw [mul_assoc, add_assoc]
    · exact add_assoc _ _ _
  one_mul x := by
    apply ext
    · funext i
      show (1 : G) * x.fn (i + 0) = x.fn i
      rw [one_mul, add_zero]
    · exact zero_add _
  mul_one x := by
    apply ext
    · funext i
      show x.fn i * (1 : G) = x.fn i
      rw [mul_one]
    · exact add_zero _
  inv_mul_cancel x := by
    apply ext
    · funext i
      show (x.fn (i - x.shift))⁻¹ * x.fn (i + -x.shift) = 1
      rw [← sub_eq_add_neg, inv_mul_cancel]
    · exact neg_add_cancel _

@[simp] lemma mul_fn [Group G] (x y : Wreath G m) (i : ZMod m) :
    (x * y).fn i = x.fn i * y.fn (i + x.shift) := rfl

@[simp] lemma mul_shift [Group G] (x y : Wreath G m) :
    (x * y).shift = x.shift + y.shift := rfl

@[simp] lemma one_fn [Group G] (i : ZMod m) : (1 : Wreath G m).fn i = 1 := rfl

@[simp] lemma one_shift [Group G] : (1 : Wreath G m).shift = 0 := rfl

@[simp] lemma inv_fn [Group G] (x : Wreath G m) (i : ZMod m) :
    (x⁻¹).fn i = (x.fn (i - x.shift))⁻¹ := rfl

@[simp] lemma inv_shift [Group G] (x : Wreath G m) : (x⁻¹).shift = -x.shift := rfl

def shiftHom [Group G] : Wreath G m →* Multiplicative (ZMod m) where
  toFun x := Multiplicative.ofAdd x.shift
  map_one' := rfl
  map_mul' _ _ := rfl

end Wreath

/-! ### Section 2: Free group cancellation and Baumslag's theorem for `S2` -/

abbrev F2 := FreeGroup (Fin 2)
abbrev S2 := SurfaceGroup 2

def fa : F2 := FreeGroup.of 0
def fb : F2 := FreeGroup.of 1
def fw : F2 := fa * fb * fa⁻¹ * fb⁻¹

def LwPos : List (Fin 2 × Bool) := [(0, true), (1, true), (0, false), (1, false)]
def LwNeg : List (Fin 2 × Bool) := [(1, true), (0, true), (1, false), (0, false)]

def Lw (ε : Bool) : List (Fin 2 × Bool) := if ε then LwPos else LwNeg

def Wword (ε : Bool) (n : ℕ) : List (Fin 2 × Bool) := (List.replicate n (Lw ε)).flatten

lemma Lw_length (ε : Bool) : (Lw ε).length = 4 := by
  cases ε <;> rfl

lemma Wword_length (ε : Bool) (n : ℕ) : (Wword ε n).length = 4 * n := by
  simp [Wword, Lw_length, Nat.mul_comm]

lemma invRev_Lw (ε : Bool) : FreeGroup.invRev (Lw ε) = Lw (!ε) := by
  cases ε <;> rfl

lemma invRev_Wword (ε : Bool) (n : ℕ) : FreeGroup.invRev (Wword ε n) = Wword (!ε) n := by
  induction n with
  | zero => simp [Wword, FreeGroup.invRev]
  | succ n ih =>
    rw [Wword, List.replicate_succ, List.flatten_cons, FreeGroup.invRev_append, invRev_Lw]
    change FreeGroup.invRev (Wword ε n) ++ Lw (!ε) = Wword (!ε) (n + 1)
    rw [ih]
    unfold Wword
    rw [List.replicate_succ', List.flatten_concat]

lemma isCyclicallyReduced_Lw (ε : Bool) : FreeGroup.IsCyclicallyReduced (Lw ε) := by
  cases ε <;> simp [Lw, LwPos, LwNeg, FreeGroup.IsCyclicallyReduced, FreeGroup.IsReduced]

lemma isCyclicallyReduced_Wword (ε : Bool) (n : ℕ) :
    FreeGroup.IsCyclicallyReduced (Wword ε n) :=
  (isCyclicallyReduced_Lw ε).flatten_replicate n

lemma isReduced_Wword (ε : Bool) (n : ℕ) : FreeGroup.IsReduced (Wword ε n) :=
  (isCyclicallyReduced_Wword ε n).isReduced

lemma mk_Lw (ε : Bool) : FreeGroup.mk (Lw ε) = if ε then fw else fw⁻¹ := by
  cases ε
  · simp only [Lw, Bool.false_eq_true, ↓reduceIte, LwNeg, fw, fa, fb]
    apply FreeGroup.toWord_injective
    decide
  · simp only [Lw, ↓reduceIte, LwPos, fw, fa, fb]
    apply FreeGroup.toWord_injective
    decide

lemma mk_Wword (ε : Bool) (n : ℕ) :
    FreeGroup.mk (Wword ε n) = (if ε then fw else fw⁻¹) ^ n := by
  induction n with
  | zero => simp [Wword]; rfl
  | succ n ih =>
    rw [Wword, List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, mk_Lw]
    change (if ε then fw else fw⁻¹) * FreeGroup.mk (Wword ε n) = _
    rw [ih, pow_succ']

lemma toWord_mk_Wword (ε : Bool) (n : ℕ) :
    (FreeGroup.mk (Wword ε n)).toWord = Wword ε n := by
  rw [FreeGroup.toWord_mk, (isReduced_Wword ε n).reduce_eq]

lemma mk_Wword_mem_zpowers (ε : Bool) (n : ℕ) :
    FreeGroup.mk (Wword ε n) ∈ Subgroup.zpowers fw := by
  rw [mk_Wword]
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨-(n : ℤ), by simp⟩
  · simp only [↓reduceIte]
    exact ⟨(n : ℤ), by simp⟩

lemma head?_Wword (ε : Bool) {n : ℕ} (hn : n ≠ 0) :
    (Wword ε n).head? = (Lw ε).head? := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  cases ε <;> simp [Wword, List.replicate_succ, Lw, LwPos, LwNeg]

lemma getLast?_Wword (ε : Bool) {n : ℕ} (hn : n ≠ 0) :
    (Wword ε n).getLast? = (Lw ε).getLast? := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  cases ε <;> simp [Wword, List.replicate_succ', Lw, LwPos, LwNeg]

lemma reduce_append_of_isReduced {α : Type*} [DecidableEq α]
    {A B : List (α × Bool)} (hA : FreeGroup.IsReduced A) (hB : FreeGroup.IsReduced B) :
    ∃ A' B' C : List (α × Bool),
      A = A' ++ C ∧ B = FreeGroup.invRev C ++ B' ∧
      FreeGroup.reduce (A ++ B) = A' ++ B' ∧ FreeGroup.IsReduced (A' ++ B') := by
  induction A using List.reverseRecOn generalizing B with
  | nil =>
    exact ⟨[], B, [], rfl, rfl, by simpa using hB.reduce_eq, hB⟩
  | append_singleton A₁ a ih =>
    have hA₁ : FreeGroup.IsReduced A₁ := (List.isChain_append.mp hA).1
    cases B with
    | nil =>
      exact ⟨A₁ ++ [a], [], [], by simp, by simp [FreeGroup.invRev],
        by simpa using hA.reduce_eq, by simpa using hA⟩
    | cons b B₁ =>
      have hB₁ : FreeGroup.IsReduced B₁ := hB.tail
      by_cases hcancel : a.1 = b.1 ∧ a.2 = !b.2
      · have hstep : FreeGroup.Red.Step ((A₁ ++ [a]) ++ (b :: B₁)) (A₁ ++ B₁) := by
          have : (A₁ ++ [a]) ++ (b :: B₁) = A₁ ++ (b.1, !b.2) :: (b.1, b.2) :: B₁ := by
            cases a; cases b; simp_all
          rw [this]
          exact FreeGroup.Red.Step.not_rev
        have hred : FreeGroup.reduce ((A₁ ++ [a]) ++ (b :: B₁)) = FreeGroup.reduce (A₁ ++ B₁) :=
          FreeGroup.reduce.Step.eq hstep
        obtain ⟨A', B', C, h1, h2, h3, h4⟩ := ih hA₁ hB₁
        refine ⟨A', B', C ++ [a], ?_, ?_, hred.trans h3, h4⟩
        · rw [h1, List.append_assoc]
        · rw [FreeGroup.invRev_append, List.append_assoc, ← h2]
          have : FreeGroup.invRev [a] = [b] := by
            cases a; cases b; simp_all [FreeGroup.invRev]
          rw [this]; rfl
      · have hAB : FreeGroup.IsReduced ((A₁ ++ [a]) ++ (b :: B₁)) := by
          rw [FreeGroup.IsReduced, List.isChain_append]
          refine ⟨hA, hB, fun x hx y hy => ?_⟩
          have hx' : x = a := (by simpa using hx : a = x).symm
          have hy' : y = b := (by simpa using hy : b = y).symm
          subst hx' hy'
          intro h1
          by_contra h2
          exact hcancel ⟨h1, by cases x.2 <;> cases y.2 <;> simp_all⟩
        exact ⟨A₁ ++ [a], b :: B₁, [], by simp, by simp [FreeGroup.invRev],
          hAB.reduce_eq, hAB⟩

lemma Wword_getElem (ε : Bool) (n : ℕ) (i : ℕ) (hi : i < (Wword ε n).length) :
    (Wword ε n)[i] = (Lw ε)[i % 4]'(by rw [Lw_length]; exact Nat.mod_lt _ (by omega)) := by
  induction n generalizing i with
  | zero => simp [Wword] at hi
  | succ n ih =>
    have hunf : Wword ε (n + 1) = Lw ε ++ Wword ε n := by
      simp [Wword, List.replicate_succ]
    simp only [hunf]
    by_cases h4 : i < 4
    · rw [List.getElem_append_left (by rw [Lw_length]; exact h4)]
      simp [Nat.mod_eq_of_lt h4]
    · rw [List.getElem_append_right (by rw [Lw_length]; omega)]
      simp only [Lw_length]
      have hsub : i - 4 < (Wword ε n).length := by
        rw [Wword_length] at hi ⊢; omega
      rw [ih (i - 4) hsub]
      congr 1
      omega

lemma Wword_drop_mul4 (ε : Bool) (n d : ℕ) (hd : d ≤ n) :
    (Wword ε n).drop (4 * d) = Wword ε (n - d) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hunf : Wword ε (n + 1) = Lw ε ++ Wword ε n := by
        simp [Wword, List.replicate_succ]
      rw [hunf]
      have h4 : 4 * (d + 1) = (Lw ε).length + 4 * d := by rw [Lw_length]; omega
      rw [h4, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, Nat.succ_sub_succ_eq_sub]
      exact ih n (by omega)

lemma Lw_no_inv_pair (ε : Bool) (r1 r2 : ℕ) (hr1 : r1 < 4) (hr2 : r2 < 4)
    (hx : (Lw ε)[(r2 + 1) % 4]'(by rw [Lw_length]; exact Nat.mod_lt _ (by omega)) =
      (((Lw ε)[r1]'(by rw [Lw_length]; exact hr1)).1, !((Lw ε)[r1]'(by rw [Lw_length]; exact hr1)).2))
    (hy : (Lw ε)[r2]'(by rw [Lw_length]; exact hr2) =
      (((Lw ε)[(r1 + 1) % 4]'(by rw [Lw_length]; exact Nat.mod_lt _ (by omega))).1,
        !((Lw ε)[(r1 + 1) % 4]'(by rw [Lw_length]; exact Nat.mod_lt _ (by omega))).2)) : False := by
  cases ε <;> (interval_cases r1 <;> interval_cases r2 <;> simp [Lw, LwPos, LwNeg] at hx hy)

lemma Wword_no_inv_pair (ε : Bool) (n₁ n₂ : ℕ) (x y : Fin 2 × Bool)
    (h1 : [x, y] <:+: Wword ε n₁) (h2 : FreeGroup.invRev [x, y] <:+: Wword ε n₂) : False := by
  obtain ⟨p1, s1, hp1⟩ := h1
  obtain ⟨p2, s2, hp2⟩ := h2
  have hW1 : Wword ε n₁ = p1 ++ x :: y :: s1 := by rw [← hp1]; simp
  have hx1 : (Wword ε n₁)[p1.length]'(by rw [hW1]; simp) = x := by
    simp [hW1]
  have hy1 : (Wword ε n₁)[p1.length + 1]'(by rw [hW1]; simp) = y := by
    simp [hW1, List.getElem_append_right]
  have hinv : FreeGroup.invRev [x, y] = [(y.1, !y.2), (x.1, !x.2)] := by
    simp [FreeGroup.invRev]
  rw [hinv] at hp2
  have hW2 : Wword ε n₂ = p2 ++ (y.1, !y.2) :: (x.1, !x.2) :: s2 := by rw [← hp2]; simp
  have hy2 : (Wword ε n₂)[p2.length]'(by rw [hW2]; simp) = (y.1, !y.2) := by
    simp [hW2]
  have hx2 : (Wword ε n₂)[p2.length + 1]'(by rw [hW2]; simp) = (x.1, !x.2) := by
    simp [hW2, List.getElem_append_right]
  rw [Wword_getElem] at hx1 hy1 hy2 hx2
  have h1' : (p1.length + 1) % 4 = (p1.length % 4 + 1) % 4 := by omega
  have h2' : (p2.length + 1) % 4 = (p2.length % 4 + 1) % 4 := by omega
  simp only [h1', h2'] at hy1 hx2
  rw [← hx1] at hx2
  rw [← hy1] at hy2
  exact Lw_no_inv_pair ε (p1.length % 4) (p2.length % 4)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hx2 hy2

lemma Lw_cancel_iff (ε : Bool) (i j : ℕ) (hi : i < 4) (hj : j < 4) :
    ((Lw ε)[i]'(by rw [Lw_length]; exact hi)).1 =
      ((Lw (!ε))[j]'(by rw [Lw_length]; exact hj)).1 ∧
    ((Lw ε)[i]'(by rw [Lw_length]; exact hi)).2 =
      !((Lw (!ε))[j]'(by rw [Lw_length]; exact hj)).2 ↔
    i + j = 3 := by
  cases ε <;> (interval_cases i <;> interval_cases j <;> simp [Lw, LwPos, LwNeg])

lemma one_sided_left (x : F2) (ε : Bool) (n : ℕ) (hn : x.toWord.length < 4 * n) :
    (x * FreeGroup.mk (Wword ε n)).toWord ≠ [] ∧
    (x * FreeGroup.mk (Wword ε n)).toWord.getLast? = (Lw ε).getLast? := by
  have hn0 : n ≠ 0 := by omega
  rw [FreeGroup.toWord_mul, toWord_mk_Wword]
  obtain ⟨A', B', C, hA, hB, hred, _⟩ :=
    reduce_append_of_isReduced FreeGroup.isReduced_toWord (isReduced_Wword ε n)
  rw [hred]
  have hClen : C.length ≤ x.toWord.length := by
    have := congr_arg List.length hA; simp at this; omega
  have hBne : B' ≠ [] := by
    intro h
    have := congr_arg List.length hB
    rw [Wword_length, h, List.append_nil, FreeGroup.invRev_length] at this
    omega
  constructor
  · intro h; simp_all
  · rw [List.getLast?_append_of_ne_nil _ hBne]
    have hB' : (Wword ε n).getLast? = B'.getLast? := by
      rw [hB, List.getLast?_append_of_ne_nil _ hBne]
    rw [← hB', getLast?_Wword ε hn0]

lemma one_sided_right (x : F2) (ε : Bool) (n : ℕ) (hn : x.toWord.length < 4 * n) :
    (FreeGroup.mk (Wword ε n) * x).toWord ≠ [] ∧
    (FreeGroup.mk (Wword ε n) * x).toWord.head? = (Lw ε).head? := by
  have hn0 : n ≠ 0 := by omega
  rw [FreeGroup.toWord_mul, toWord_mk_Wword]
  obtain ⟨A', B', C, hA, hB, hred, _⟩ :=
    reduce_append_of_isReduced (isReduced_Wword ε n) FreeGroup.isReduced_toWord
  rw [hred]
  have hClen : C.length ≤ x.toWord.length := by
    have := congr_arg List.length hB
    rw [List.length_append, FreeGroup.invRev_length] at this; omega
  have hAne : A' ≠ [] := by
    intro h
    have := congr_arg List.length hA
    rw [Wword_length, h, List.nil_append] at this
    omega
  constructor
  · intro h; simp_all
  · rw [List.head?_append_of_ne_nil _ hAne]
    have hA' : (Wword ε n).head? = A'.head? := by
      rw [hA, List.head?_append_of_ne_nil _ hAne]
    rw [← hA', head?_Wword ε hn0]

lemma two_sided_block (u : F2) (hu : u ∉ Subgroup.zpowers fw)
    (ε δ : Bool) (n₁ n₂ : ℕ)
    (hn₁ : u.toWord.length + 2 < 4 * n₁) (hn₂ : u.toWord.length + 2 < 4 * n₂) :
    (FreeGroup.mk (Wword ε n₁) * u * FreeGroup.mk (Wword δ n₂)).toWord ≠ [] ∧
    (FreeGroup.mk (Wword ε n₁) * u * FreeGroup.mk (Wword δ n₂)).toWord.head? = (Lw ε).head? ∧
    (FreeGroup.mk (Wword ε n₁) * u * FreeGroup.mk (Wword δ n₂)).toWord.getLast? = (Lw δ).getLast? := by
  have hn1_0 : n₁ ≠ 0 := by omega
  have hn2_0 : n₂ ≠ 0 := by omega
  have hstep1 : (FreeGroup.mk (Wword ε n₁) * u).toWord =
      FreeGroup.reduce (Wword ε n₁ ++ u.toWord) := by
    rw [FreeGroup.toWord_mul, toWord_mk_Wword]
  obtain ⟨P₁, U₁, C₁, hW₁, hu_eq, hred1, hred1_is⟩ :=
    reduce_append_of_isReduced (isReduced_Wword ε n₁) FreeGroup.isReduced_toWord
  have hstep2 : (FreeGroup.mk (Wword ε n₁) * u * FreeGroup.mk (Wword δ n₂)).toWord =
      FreeGroup.reduce ((P₁ ++ U₁) ++ Wword δ n₂) := by
    rw [FreeGroup.toWord_mul, hstep1, hred1, toWord_mk_Wword]
  obtain ⟨Q, S₂, C₂, hPU, hW₂, hred2, _⟩ :=
    reduce_append_of_isReduced hred1_is (isReduced_Wword δ n₂)
  rw [hstep2, hred2]
  have hL1_le : C₁.length ≤ u.toWord.length := by
    have := congr_arg List.length hu_eq
    rw [List.length_append, FreeGroup.invRev_length] at this; omega
  have hU1_le : U₁.length ≤ u.toWord.length := by
    have := congr_arg List.length hu_eq
    rw [List.length_append, FreeGroup.invRev_length] at this; omega
  have hP1_len : P₁.length = 4 * n₁ - C₁.length := by
    have := congr_arg List.length hW₁; rw [Wword_length, List.length_append] at this; omega
  by_cases hcase : C₂.length ≤ U₁.length
  · -- Case 1: P₁ is a prefix of Q and S₂ is nonempty
    have hP1_ne : P₁ ≠ [] := by intro h; rw [h] at hP1_len; simp at hP1_len; omega
    have hS2_ne : S₂ ≠ [] := by
      intro h
      have := congr_arg List.length hW₂
      rw [Wword_length, h, List.append_nil, FreeGroup.invRev_length] at this; omega
    have hQ_pref : ∃ R, Q = P₁ ++ R := by
      have hlen : P₁.length ≤ Q.length := by
        have := congr_arg List.length hPU; simp at this; omega
      refine ⟨Q.drop P₁.length, ?_⟩
      have htake : Q.take P₁.length = P₁ := by
        have := congr_arg (List.take P₁.length) hPU
        rw [List.take_left, List.take_append_of_le_length hlen] at this
        exact this.symm
      have htd := List.take_append_drop P₁.length Q
      rw [htake] at htd
      exact htd.symm
    obtain ⟨R, rfl⟩ := hQ_pref
    refine ⟨by intro h; simp_all, ?_, ?_⟩
    · rw [List.append_assoc, List.head?_append_of_ne_nil _ hP1_ne]
      have : (Wword ε n₁).head? = P₁.head? := by rw [hW₁, List.head?_append_of_ne_nil _ hP1_ne]
      rw [← this, head?_Wword ε hn1_0]
    · rw [List.getLast?_append_of_ne_nil _ hS2_ne]
      have : (Wword δ n₂).getLast? = S₂.getLast? := by rw [hW₂, List.getLast?_append_of_ne_nil _ hS2_ne]
      rw [← this, getLast?_Wword δ hn2_0]
  · -- Case 2: C₂.length > U₁.length
    push_neg at hcase
    -- Split C₂ = D ++ U₁ with D ≠ [] and P₁ = Q ++ D
    have hQ_le : Q.length < P₁.length := by
      have := congr_arg List.length hPU; simp at this; omega
    set D := P₁.drop Q.length
    have hP1_eq : P₁ = Q ++ D := by
      have htake : P₁.take Q.length = Q := by
        have := congr_arg (List.take Q.length) hPU
        rw [List.take_left, List.take_append_of_le_length (le_of_lt hQ_le)] at this
        exact this
      rw [← htake, List.take_append_drop]
    have hC2_eq : C₂ = D ++ U₁ := by
      have h1 : Q ++ (D ++ U₁) = Q ++ C₂ := by
        rw [← List.append_assoc, ← hP1_eq, hPU]
      exact (List.append_right_inj Q).mp h1 |>.symm
    have hD_ne : D ≠ [] := by
      intro h; rw [h, List.nil_append] at hC2_eq; rw [hC2_eq] at hcase; omega
    have hW2_eq : Wword δ n₂ = FreeGroup.invRev U₁ ++ FreeGroup.invRev D ++ S₂ := by
      rw [hW₂, hC2_eq, FreeGroup.invRev_append, List.append_assoc]
    by_cases hεδ : ε = δ
    · -- Subcase 2a: ε = δ, so D.length ≤ 1
      subst hεδ
      have hD_len : D.length ≤ 1 := by
        by_contra hgt
        push_neg at hgt
        -- Extract last two elements of D
        have hD_split : ∃ D₀ x y, D = D₀ ++ [x, y] := by
          have : D.length ≥ 2 := hgt
          refine ⟨D.take (D.length - 2), D[D.length - 2]'(by omega), D[D.length - 1]'(by omega), ?_⟩
          have h1 := List.take_append_drop (D.length - 2) D
          have hdrop : D.drop (D.length - 2) = [D[D.length - 2]'(by omega), D[D.length - 1]'(by omega)] := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              rcases i with _ | _ | i
              · simp
              · simp; congr 1; omega
              · simp at hi2
          rw [← hdrop, h1]
        obtain ⟨D₀, x, y, hD_xy⟩ := hD_split
        have hin1 : [x, y] <:+: Wword ε n₁ := by
          refine ⟨Q ++ D₀, C₁, ?_⟩
          rw [hW₁, hP1_eq, hD_xy]; simp [List.append_assoc]
        have hin2 : FreeGroup.invRev [x, y] <:+: Wword ε n₂ := by
          refine ⟨FreeGroup.invRev U₁, FreeGroup.invRev D₀ ++ S₂, ?_⟩
          rw [hW2_eq, hD_xy, FreeGroup.invRev_append]; simp [List.append_assoc]
        exact Wword_no_inv_pair ε n₁ n₂ x y hin1 hin2
      have hQ_ne : Q ≠ [] := by
        intro h
        have := congr_arg List.length hP1_eq
        rw [h, List.nil_append] at this; omega
      have hS2_ne : S₂ ≠ [] := by
        intro h
        have := congr_arg List.length hW2_eq
        rw [Wword_length, h, List.append_nil, List.length_append,
          FreeGroup.invRev_length, FreeGroup.invRev_length] at this
        omega
      refine ⟨by intro h; simp_all, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hQ_ne]
        have : (Wword ε n₁).head? = Q.head? := by
          rw [hW₁, hP1_eq, List.append_assoc, List.head?_append_of_ne_nil _ hQ_ne]
        rw [← this, head?_Wword ε hn1_0]
      · rw [List.getLast?_append_of_ne_nil _ hS2_ne]
        have : (Wword ε n₂).getLast? = S₂.getLast? := by
          rw [hW₂, List.getLast?_append_of_ne_nil _ hS2_ne]
        rw [← this, getLast?_Wword ε hn2_0]
    · -- Subcase 2b: ε ≠ δ, so δ = !ε; we derive a contradiction!
      exfalso
      have hδ : δ = !ε := by cases ε <;> cases δ <;> simp_all
      subst hδ
      -- Last letter of D = last letter of P₁ = (Wword ε n₁)[P₁.length - 1]
      -- First letter of invRev D = (Wword (!ε) n₂)[U₁.length]
      have hP1_pos : 0 < P₁.length := by omega
      have hidx1 : P₁.length - 1 < (Wword ε n₁).length := by rw [Wword_length]; omega
      have hidx2 : U₁.length < (Wword (!ε) n₂).length := by rw [Wword_length]; omega
      set y := D.getLast hD_ne
      have hy1 : (Wword ε n₁)[P₁.length - 1]'hidx1 = y := by
        have hDlast : D[D.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hD_ne) (by omega)) = y := by
          simp [y, List.getLast_eq_getElem]
        have hlen : P₁.length - 1 = Q.length + (D.length - 1) := by
          have := congr_arg List.length hP1_eq
          have hDp : 0 < D.length := List.length_pos_of_ne_nil hD_ne
          rw [List.length_append] at this; omega
        have hW1' : Wword ε n₁ = Q ++ (D ++ C₁) := by rw [hW₁, hP1_eq, List.append_assoc]
        simp only [hW1', hlen]
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem_append_left (Nat.sub_lt (List.length_pos_of_ne_nil hD_ne) (by omega))]
        exact hDlast
      have hy2 : (Wword (!ε) n₂)[U₁.length]'hidx2 = (y.1, !y.2) := by
        have hDsplit : D = D.dropLast ++ [y] := (List.dropLast_append_getLast hD_ne).symm
        have hinvD : FreeGroup.invRev D = (y.1, !y.2) :: FreeGroup.invRev D.dropLast := by
          conv_lhs => rw [hDsplit]
          rw [FreeGroup.invRev_append]
          rfl
        have hW2' : Wword (!ε) n₂ = FreeGroup.invRev U₁ ++ ((y.1, !y.2) :: FreeGroup.invRev D.dropLast ++ S₂) := by
          rw [hW2_eq, hinvD, List.append_assoc]
        have hlenU : (FreeGroup.invRev U₁).length = U₁.length := FreeGroup.invRev_length
        simp only [hW2']
        rw [List.getElem_append_right (by omega)]
        simp [hlenU]
      rw [Wword_getElem] at hy1 hy2
      have hcancel :
          ((Lw ε)[(P₁.length - 1) % 4]'(by rw [Lw_length]; exact Nat.mod_lt _ (by omega))).1 =
            ((Lw (!ε))[U₁.length % 4]'(by rw [Lw_length]; exact Nat.mod_lt _ (by omega))).1 ∧
          ((Lw ε)[(P₁.length - 1) % 4]'(by rw [Lw_length]; exact Nat.mod_lt _ (by omega))).2 =
            !((Lw (!ε))[U₁.length % 4]'(by rw [Lw_length]; exact Nat.mod_lt _ (by omega))).2 := by
        rw [hy1, hy2]; simp
      have hsum3 := (Lw_cancel_iff ε ((P₁.length - 1) % 4) (U₁.length % 4)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))).mp hcancel
      have hmod_eq : C₁.length % 4 = U₁.length % 4 := by omega
      -- Now split on whether C₁ = [] or U₁ = [] or both nonempty
      by_cases hC1_empty : C₁ = []
      · -- C₁ = [], so 4 ∣ U₁.length, and U₁ is a suffix of Wword ε n₂
        have hU1_mod : U₁.length % 4 = 0 := by rw [hC1_empty] at hmod_eq; simpa using hmod_eq.symm
        have hU1_eq_W : U₁ = Wword ε (U₁.length / 4) := by
          -- invRev U₁ is a prefix of Wword (!ε) n₂, so U₁ is a suffix of Wword ε n₂
          have hinv_eq : Wword ε n₂ = FreeGroup.invRev S₂ ++ D ++ U₁ := by
            have := congr_arg FreeGroup.invRev hW2_eq
            rw [invRev_Wword, Bool.not_not, FreeGroup.invRev_append, FreeGroup.invRev_append,
              FreeGroup.invRev_invRev, FreeGroup.invRev_invRev, ← List.append_assoc] at this
            exact this
          have hdrop := congr_arg (List.drop (4 * (n₂ - U₁.length / 4))) hinv_eq
          have hlen_pref : (FreeGroup.invRev S₂ ++ D).length = 4 * (n₂ - U₁.length / 4) := by
            have := congr_arg List.length hinv_eq
            rw [Wword_length, List.length_append] at this
            omega
          rw [Wword_drop_mul4 ε n₂ (n₂ - U₁.length / 4) (by omega),
            Nat.sub_sub_self (by omega), ← hlen_pref, List.drop_left] at hdrop
          exact hdrop.symm
        have hu_mem : u ∈ Subgroup.zpowers fw := by
          rw [← FreeGroup.mk_toWord (x := u), hu_eq, hC1_empty]
          have hnil : FreeGroup.invRev ([] : List (Fin 2 × Bool)) = [] := rfl
          rw [hnil, List.nil_append, hU1_eq_W]
          exact mk_Wword_mem_zpowers ε (U₁.length / 4)
        exact hu hu_mem
      · by_cases hU1_empty : U₁ = []
        · -- U₁ = [], so 4 ∣ C₁.length, and C₁ is a suffix of Wword ε n₁
          have hC1_mod : C₁.length % 4 = 0 := by rw [hU1_empty] at hmod_eq; simpa using hmod_eq
          have hC1_eq_W : C₁ = Wword ε (C₁.length / 4) := by
            have hdrop := congr_arg (List.drop (4 * (n₁ - C₁.length / 4))) hW₁
            have hlen_pref : P₁.length = 4 * (n₁ - C₁.length / 4) := by omega
            rw [Wword_drop_mul4 ε n₁ (n₁ - C₁.length / 4) (by omega),
              Nat.sub_sub_self (by omega), ← hlen_pref, List.drop_left] at hdrop
            exact hdrop.symm
          have hu_mem : u ∈ Subgroup.zpowers fw := by
            rw [← FreeGroup.mk_toWord (x := u), hu_eq, hU1_empty, List.append_nil,
              hC1_eq_W, invRev_Wword]
            exact mk_Wword_mem_zpowers (!ε) (C₁.length / 4)
          exact hu hu_mem
        · -- Both C₁ ≠ [] and U₁ ≠ []: contradicts IsReduced u.toWord!
          have hC1_pos : 0 < C₁.length := List.length_pos_of_ne_nil hC1_empty
          have hU1_pos : 0 < U₁.length := List.length_pos_of_ne_nil hU1_empty
          -- First letter of C₁ is (Wword ε n₁)[P₁.length]
          have hC1_head : C₁[0]'hC1_pos =
              (Lw ε)[P₁.length % 4]'(by rw [Lw_length]; exact Nat.mod_lt _ (by omega)) := by
            have h1 : (Wword ε n₁)[P₁.length]'(by rw [Wword_length]; omega) = C₁[0]'hC1_pos := by
              simp only [hW₁, List.getElem_append_right (le_refl _), Nat.sub_self]
            rw [← h1, Wword_getElem]
          -- First letter of U₁ is (Wword ε n₂)[4 * n₂ - U₁.length]
          have hinv_eq : Wword ε n₂ = (FreeGroup.invRev S₂ ++ D) ++ U₁ := by
            have := congr_arg FreeGroup.invRev hW2_eq
            rw [invRev_Wword, Bool.not_not, FreeGroup.invRev_append, FreeGroup.invRev_append,
              FreeGroup.invRev_invRev, FreeGroup.invRev_invRev, ← List.append_assoc] at this
            exact this
          have hpref_len : (FreeGroup.invRev S₂ ++ D).length = 4 * n₂ - U₁.length := by
            have := congr_arg List.length hinv_eq
            rw [Wword_length, List.length_append] at this; omega
          have hU1_head : U₁[0]'hU1_pos =
              (Lw ε)[(4 * n₂ - U₁.length) % 4]'(by rw [Lw_length]; exact Nat.mod_lt _ (by omega)) := by
            have h1 : (Wword ε n₂)[4 * n₂ - U₁.length]'(by rw [Wword_length]; omega) = U₁[0]'hU1_pos := by
              simp only [hinv_eq, ← hpref_len, List.getElem_append_right (le_refl _), Nat.sub_self]
            rw [← h1, Wword_getElem]
          have hsame_mod : P₁.length % 4 = (4 * n₂ - U₁.length) % 4 := by omega
          have hhead_eq : C₁[0]'hC1_pos = U₁[0]'hU1_pos := by
            rw [hC1_head, hU1_head]; congr 1
          -- Last letter of invRev C₁ is the inverse of C₁[0], which cancels U₁[0]!
          obtain ⟨c₀, cs, hc_eq⟩ : ∃ c₀ cs, C₁ = c₀ :: cs := List.exists_cons_of_ne_nil hC1_empty
          obtain ⟨u₀, us, hu_cons⟩ : ∃ u₀ us, U₁ = u₀ :: us := List.exists_cons_of_ne_nil hU1_empty
          have hc0u0 : c₀ = u₀ := by simpa [hc_eq, hu_cons] using hhead_eq
          subst hc0u0
          have hred_u : FreeGroup.IsReduced (FreeGroup.invRev (c₀ :: cs) ++ c₀ :: us) := by
            rw [← hc_eq, ← hu_cons, ← hu_eq]
            exact FreeGroup.isReduced_toWord
          have hinv_cons : FreeGroup.invRev (c₀ :: cs) = FreeGroup.invRev cs ++ [(c₀.1, !c₀.2)] := by
            show FreeGroup.invRev ([c₀] ++ cs) = _
            rw [FreeGroup.invRev_append]
            rfl
          rw [hinv_cons, List.append_assoc, List.singleton_append] at hred_u
          have hpair : FreeGroup.IsReduced ((c₀.1, !c₀.2) :: c₀ :: us) :=
            (List.isChain_append.mp hred_u).2.1
          have hbad := (List.isChain_cons_cons.mp hpair).1
          simp at hbad

/-- Concatenation of nonempty reduced words whose adjacent boundaries do not cancel is reduced. -/
lemma isReduced_flatten_of_chain {α : Type*}
    (L : List (List (α × Bool)))
    (hred : ∀ w ∈ L, FreeGroup.IsReduced w)
    (hne : ∀ w ∈ L, w ≠ [])
    (hchain : L.IsChain fun w₁ w₂ =>
      ∀ a ∈ w₁.getLast?, ∀ b ∈ w₂.head?, a.1 = b.1 → a.2 = b.2) :
    FreeGroup.IsReduced L.flatten := by
  induction L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons w rest ih =>
    cases rest with
    | nil =>
      simpa using hred w (by simp)
    | cons w₂ rest' =>
      have hw : FreeGroup.IsReduced w := hred w (by simp)
      have hrest : FreeGroup.IsReduced (w₂ :: rest').flatten :=
        ih (fun x hx => hred x (by simp [hx])) (fun x hx => hne x (by simp [hx]))
          (List.isChain_cons_cons.mp hchain).2
      have hbd := (List.isChain_cons_cons.mp hchain).1
      rw [List.flatten_cons, FreeGroup.IsReduced, List.isChain_append]
      refine ⟨hw, hrest, fun a ha b hb => ?_⟩
      have hb' : b ∈ w₂.head? := by
        rw [List.flatten_cons, List.head?_append_of_ne_nil _ (hne w₂ (by simp))] at hb
        exact hb
      exact hbd a ha b hb'

def evalBlocks (k : ℕ) (x₀ : F2) (ps : List (Bool × F2)) : F2 :=
  x₀ * (ps.map fun p => FreeGroup.mk (Wword p.1 k) * p.2).prod

def mkBlocks (k₁ k₂ : ℕ) : Bool → F2 → List (Bool × F2) → List (List (Fin 2 × Bool))
  | ε, x, [] => [(FreeGroup.mk (Wword ε k₂) * x).toWord]
  | ε, x, (ε', x') :: tl =>
      (FreeGroup.mk (Wword ε k₂) * x * FreeGroup.mk (Wword ε' k₁)).toWord :: mkBlocks k₁ k₂ ε' x' tl

def listMax : List ℕ → ℕ
  | [] => 0
  | a :: l => max a (listMax l)

lemma le_listMax {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ listMax l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_max_left _ _
    · exact le_trans (ih ha) (le_max_right _ _)

lemma evalBlocks_ne_one (x₀ : F2) (ps : List (Bool × F2)) (hps : ps ≠ [])
    (hmid : ∀ i (hi : i + 1 < ps.length), (ps[i]'(by omega)).2 ∉ Subgroup.zpowers fw) :
    ∃ K : ℕ, ∀ k ≥ K, evalBlocks k x₀ ps ≠ 1 := by
  -- Bound the lengths of x₀ and all elements in ps
  let M : ℕ := max x₀.toWord.length (listMax (ps.map (fun p => p.2.toWord.length)))
  refine ⟨2 * (M + 3), fun k hk => ?_⟩
  set k₁ := k / 2
  set k₂ := k - k / 2
  have hk12 : k₁ + k₂ = k := Nat.div_add_mod' k 2 |>.symm ▸ by omega
  have h4k1 : M + 2 < 4 * k₁ := by omega
  have h4k2 : M + 2 < 4 * k₂ := by omega
  have hx0_lt : x₀.toWord.length < 4 * k₁ := by
    have : x₀.toWord.length ≤ M := le_max_left _ _
    omega
  have hps_le : ∀ p ∈ ps, p.2.toWord.length ≤ M := by
    intro p hp
    exact le_trans (le_listMax (List.mem_map_of_mem (f := fun p : Bool × F2 => p.2.toWord.length) hp))
      (le_max_right _ _)
  -- Helper: Wword ε k splits as Wword ε k₁ * Wword ε k₂
  have hW_split : ∀ ε : Bool, FreeGroup.mk (Wword ε k) =
      FreeGroup.mk (Wword ε k₁) * FreeGroup.mk (Wword ε k₂) := by
    intro ε
    rw [mk_Wword, mk_Wword, mk_Wword, ← pow_add, hk12]
  obtain ⟨⟨ε₁, x₁⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hps
  let B₀ := (x₀ * FreeGroup.mk (Wword ε₁ k₁)).toWord
  let Bs := B₀ :: mkBlocks k₁ k₂ ε₁ x₁ rest
  have hprod_aux : ∀ (ε : Bool) (x : F2) (tl : List (Bool × F2)),
      FreeGroup.mk (mkBlocks k₁ k₂ ε x tl).flatten =
        FreeGroup.mk (Wword ε k₂) * x * (tl.map fun p => FreeGroup.mk (Wword p.1 k) * p.2).prod := by
    intro ε x tl
    induction tl generalizing ε x with
    | nil =>
      simp [mkBlocks, FreeGroup.mk_toWord]
    | cons p tl ih =>
      rcases p with ⟨ε', x'⟩
      simp only [mkBlocks, List.flatten_cons, ← FreeGroup.mul_mk, FreeGroup.mk_toWord,
        List.map_cons, List.prod_cons, ih]
      rw [hW_split ε']
      group
  have hmk_eq : FreeGroup.mk Bs.flatten = evalBlocks k x₀ ((ε₁, x₁) :: rest) := by
    simp only [Bs, B₀, List.flatten_cons, ← FreeGroup.mul_mk, FreeGroup.mk_toWord,
      hprod_aux, evalBlocks, List.map_cons, List.prod_cons, hW_split ε₁]
    group
  have hblocks_ok : ∀ (ε : Bool) (x : F2) (tl : List (Bool × F2)),
      x.toWord.length ≤ M →
      (∀ p ∈ tl, p.2.toWord.length ≤ M) →
      (tl ≠ [] → x ∉ Subgroup.zpowers fw) →
      (∀ i (hi : i + 1 < tl.length), (tl[i]'(by omega)).2 ∉ Subgroup.zpowers fw) →
      (∀ w ∈ mkBlocks k₁ k₂ ε x tl, FreeGroup.IsReduced w) ∧
      (∀ w ∈ mkBlocks k₁ k₂ ε x tl, w ≠ []) ∧
      (mkBlocks k₁ k₂ ε x tl).IsChain (fun w₁ w₂ =>
        ∀ a ∈ w₁.getLast?, ∀ b ∈ w₂.head?, a.1 = b.1 → a.2 = b.2) ∧
      (∀ w ∈ (mkBlocks k₁ k₂ ε x tl).head?, w.head? = (Lw ε).head?) := by
    intro ε x tl hxM htlM hx_nmem htl_nmem
    induction tl generalizing ε x with
    | nil =>
      have h1 := one_sided_right x ε k₂ (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [mkBlocks, FreeGroup.isReduced_toWord]
      · simp [mkBlocks, h1.1]
      · simp [mkBlocks]
      · simp [mkBlocks, h1.2]
    | cons p tl ih =>
      rcases p with ⟨ε', x'⟩
      have hx_not : x ∉ Subgroup.zpowers fw := hx_nmem (by simp)
      have hx'_M : x'.toWord.length ≤ M := htlM (ε', x') (by simp)
      have htl_M' : ∀ q ∈ tl, q.2.toWord.length ≤ M := fun q hq => htlM q (by simp [hq])
      have hx'_not : tl ≠ [] → x' ∉ Subgroup.zpowers fw := by
        intro hne
        have hlen : 0 + 1 < ((ε', x') :: tl).length := by
          simp; exact List.length_pos_of_ne_nil hne
        exact htl_nmem 0 hlen
      have htl_not' : ∀ i (hi : i + 1 < tl.length), (tl[i]'(by omega)).2 ∉ Subgroup.zpowers fw := by
        intro i hi
        have hlen : (i + 1) + 1 < ((ε', x') :: tl).length := by simp; omega
        exact htl_nmem (i + 1) hlen
      obtain ⟨hih_red, hih_ne, hih_ch, hih_hd⟩ := ih ε' x' hx'_M htl_M' hx'_not htl_not'
      have h2 := two_sided_block x hx_not ε ε' k₂ k₁ (by omega) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw
        simp only [mkBlocks, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact FreeGroup.isReduced_toWord
        · exact hih_red w hw
      · intro w hw
        simp only [mkBlocks, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact h2.1
        · exact hih_ne w hw
      · simp only [mkBlocks]
        cases hmb : mkBlocks k₁ k₂ ε' x' tl with
        | nil => simp
        | cons w₂ ws =>
          rw [List.isChain_cons_cons]
          refine ⟨?_, hmb ▸ hih_ch⟩
          intro a ha b hb
          rw [h2.2.2] at ha
          have hw2_hd : w₂.head? = (Lw ε').head? := hih_hd w₂ (by simp [hmb])
          rw [hw2_hd] at hb
          exact (isCyclicallyReduced_Lw ε').2 a ha b hb
      · simp [mkBlocks, h2.2.1]
  have hB0 := one_sided_left x₀ ε₁ k₁ hx0_lt
  obtain ⟨hmb_red, hmb_ne, hmb_ch, hmb_hd⟩ := hblocks_ok ε₁ x₁ rest
    (hps_le (ε₁, x₁) (by simp))
    (fun p hp => hps_le p (by simp [hp]))
    (fun hne => hmid 0 (by simp; exact List.length_pos_of_ne_nil hne))
    (fun i hi => hmid (i + 1) (by simp; omega))
  have hBs_red : FreeGroup.IsReduced Bs.flatten := by
    apply isReduced_flatten_of_chain
    · intro w hw
      simp only [Bs, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact FreeGroup.isReduced_toWord
      · exact hmb_red w hw
    · intro w hw
      simp only [Bs, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hB0.1
      · exact hmb_ne w hw
    · simp only [Bs]
      cases hmb : mkBlocks k₁ k₂ ε₁ x₁ rest with
      | nil => simp
      | cons w₂ ws =>
        rw [List.isChain_cons_cons]
        refine ⟨?_, hmb ▸ hmb_ch⟩
        intro a ha b hb
        rw [hB0.2] at ha
        have hw2_hd : w₂.head? = (Lw ε₁).head? := hmb_hd w₂ (by simp [hmb])
        rw [hw2_hd] at hb
        exact (isCyclicallyReduced_Lw ε₁).2 a ha b hb
  have hBs_ne : Bs.flatten ≠ [] := by
    simp only [Bs, List.flatten_cons]
    intro h
    exact hB0.1 (List.append_eq_nil_iff.mp h).1
  intro heq
  rw [← hmk_eq] at heq
  have := congr_arg FreeGroup.toWord heq
  rw [FreeGroup.toWord_mk, hBs_red.reduce_eq, FreeGroup.toWord_one] at this
  exact hBs_ne this

/-! ### Section 3: Baumslag homomorphisms `φ_k : S2 →* F2` -/

def sa : S2 := PresentedGroup.of (Sum.inl (0 : Fin 2))
def sb : S2 := PresentedGroup.of (Sum.inr (0 : Fin 2))
def sc : S2 := PresentedGroup.of (Sum.inl (1 : Fin 2))
def sd : S2 := PresentedGroup.of (Sum.inr (1 : Fin 2))

lemma S2_rel : sa * sb * sa⁻¹ * sb⁻¹ * (sc * sd * sc⁻¹ * sd⁻¹) = 1 := by
  have hmem : (List.ofFn fun i : Fin 2 =>
      FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
        (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹).prod ∈ surfaceRelator 2 := rfl
  have hq : PresentedGroup.mk (surfaceRelator 2)
      (List.ofFn fun i : Fin 2 =>
        FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
          (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹).prod = 1 :=
    PresentedGroup.one_of_mem hmem
  simpa [sa, sb, sc, sd, List.ofFn_succ, PresentedGroup.of, mul_assoc] using hq

def phi2 (k : ℕ) : S2 →* F2 :=
  PresentedGroup.toGroup (rels := surfaceRelator 2)
    (f := fun s => match s with
      | Sum.inl 0 => fa
      | Sum.inr 0 => fb
      | Sum.inl 1 => fw ^ k * fb * (fw ^ k)⁻¹
      | Sum.inr 1 => fw ^ k * fa * (fw ^ k)⁻¹)
    (by
      intro r hr
      simp only [surfaceRelator, Set.mem_singleton_iff] at hr
      subst hr
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        map_mul, map_inv, FreeGroup.lift_apply_of, Fin.succ_zero_eq_one]
      have hcomm : (fw ^ k * fb * (fw ^ k)⁻¹) * (fw ^ k * fa * (fw ^ k)⁻¹) *
          (fw ^ k * fb * (fw ^ k)⁻¹)⁻¹ * (fw ^ k * fa * (fw ^ k)⁻¹)⁻¹ =
          fw ^ k * fw⁻¹ * (fw ^ k)⁻¹ := by
        simp only [fw]; group
      rw [hcomm]
      have h1 : fa * fb * fa⁻¹ * fb⁻¹ = fw := rfl
      rw [h1]
      group)

@[simp] lemma phi2_sa (k : ℕ) : phi2 k sa = fa := by simp [phi2, sa]
@[simp] lemma phi2_sb (k : ℕ) : phi2 k sb = fb := by simp [phi2, sb]
@[simp] lemma phi2_sc (k : ℕ) : phi2 k sc = fw ^ k * fb * (fw ^ k)⁻¹ := by simp [phi2, sc]
@[simp] lemma phi2_sd (k : ℕ) : phi2 k sd = fw ^ k * fa * (fw ^ k)⁻¹ := by simp [phi2, sd]

def iota1 : F2 →* S2 :=
  FreeGroup.lift fun i : Fin 2 => match i with | 0 => sa | 1 => sb

def iota2 : F2 →* S2 :=
  FreeGroup.lift fun i : Fin 2 => match i with | 0 => sd | 1 => sc

lemma iota1_fw : iota1 fw = sa * sb * sa⁻¹ * sb⁻¹ := by
  simp [iota1, fw, fa, fb]

lemma iota2_fw : iota2 fw = sd * sc * sd⁻¹ * sc⁻¹ := by
  simp [iota2, fw, fa, fb]

lemma iota1_eq_iota2_fw : iota1 fw = iota2 fw := by
  rw [iota1_fw, iota2_fw]
  have h := S2_rel
  calc sa * sb * sa⁻¹ * sb⁻¹
      = (sa * sb * sa⁻¹ * sb⁻¹ * (sc * sd * sc⁻¹ * sd⁻¹)) * (sd * sc * sd⁻¹ * sc⁻¹) := by group
    _ = 1 * (sd * sc * sd⁻¹ * sc⁻¹) := by rw [h]
    _ = sd * sc * sd⁻¹ * sc⁻¹ := one_mul _

lemma iota1_eq_iota2_of_mem_zpowers {u : F2} (hu : u ∈ Subgroup.zpowers fw) :
    iota1 u = iota2 u := by
  obtain ⟨m, rfl⟩ := hu
  simp [map_zpow, iota1_eq_iota2_fw]

lemma phi2_iota1 (k : ℕ) (u : F2) : phi2 k (iota1 u) = u := by
  have h : (phi2 k).comp iota1 = MonoidHom.id F2 := by
    apply FreeGroup.ext_hom
    intro i; fin_cases i <;> simp [iota1, fa, fb]
  exact DFunLike.congr_fun h u

lemma phi2_iota2 (k : ℕ) (u : F2) : phi2 k (iota2 u) = fw ^ k * u * (fw ^ k)⁻¹ := by
  let conj : F2 →* F2 :=
    { toFun := fun u => fw ^ k * u * (fw ^ k)⁻¹
      map_one' := by group
      map_mul' := fun x y => by group }
  have h : (phi2 k).comp iota2 = conj := by
    apply FreeGroup.ext_hom
    intro i; fin_cases i <;> simp [iota2, conj, fa, fb]
  exact DFunLike.congr_fun h u

def evalAlt (L : List (Bool × F2)) : S2 :=
  (L.map fun p => if p.1 then iota2 p.2 else iota1 p.2).prod

lemma exists_evalAlt (s : S2) : ∃ L : List (Bool × F2), evalAlt L = s := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (surfaceRelator 2) s
  have hgen : ∀ g : Fin 2 ⊕ Fin 2, ∃ L : List (Bool × F2), evalAlt L = PresentedGroup.of g := by
    intro g
    rcases g with i | i <;> fin_cases i
    · exact ⟨[(false, fa)], by simp [evalAlt, iota1, fa, sa, PresentedGroup.of]⟩
    · exact ⟨[(true, fb)], by simp [evalAlt, iota2, fb, sc, PresentedGroup.of]⟩
    · exact ⟨[(false, fb)], by simp [evalAlt, iota1, fb, sb, PresentedGroup.of]⟩
    · exact ⟨[(true, fa)], by simp [evalAlt, iota2, fa, sd, PresentedGroup.of]⟩
  have hinv : ∀ M : List (Bool × F2),
      evalAlt (M.reverse.map fun p => (p.1, p.2⁻¹)) = (evalAlt M)⁻¹ := by
    intro M
    induction M with
    | nil => simp [evalAlt]
    | cons p M ih =>
      simp only [evalAlt, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
      rw [ih]
      cases p.1 <;> simp [mul_inv_rev]
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · exact ⟨[], by simp [evalAlt]⟩
  · intro g; exact hgen g
  · intro g _
    obtain ⟨L, hL⟩ := hgen g
    exact ⟨L.reverse.map fun p => (p.1, p.2⁻¹), by rw [hinv, hL, map_inv]; rfl⟩
  · rintro g₁ g₂ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
    exact ⟨L₁ ++ L₂, by rw [map_mul, ← hL₁, ← hL₂]; simp [evalAlt]⟩

lemma reduce_alt (L : List (Bool × F2)) :
    (∃ u : F2, evalAlt L = iota1 u) ∨
    (∃ v : F2, evalAlt L = iota2 v) ∨
    (∃ L' : List (Bool × F2), evalAlt L' = evalAlt L ∧ 2 ≤ L'.length ∧
      L'.IsChain (fun p q => p.1 ≠ q.1) ∧ ∀ p ∈ L', p.2 ∉ Subgroup.zpowers fw) := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    match L with
    | [] => exact Or.inl ⟨1, by simp [evalAlt]⟩
    | [(false, u)] => exact Or.inl ⟨u, by simp [evalAlt]⟩
    | [(true, v)] => exact Or.inr (Or.inl ⟨v, by simp [evalAlt]⟩)
    | p :: q :: rest =>
      by_cases hmem : ∃ r ∈ p :: q :: rest, r.2 ∈ Subgroup.zpowers fw
      · -- Split at an element in zpowers fw and merge it with a neighbor
        obtain ⟨r, hr_mem, hr_zp⟩ := hmem
        obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hr_mem
        cases pre with
        | nil =>
          -- r is the first element; suf must be nonempty since length ≥ 2
          cases suf with
          | nil => simp at hsplit
          | cons s suf' =>
            let L₁ := (s.1, r.2 * s.2) :: suf'
            have heval : evalAlt L₁ = evalAlt (p :: q :: rest) := by
              rw [hsplit]
              simp only [L₁, evalAlt, List.nil_append, List.map_cons, List.prod_cons]
              cases r.1 <;> cases s.1 <;>
                simp [map_mul, iota1_eq_iota2_of_mem_zpowers hr_zp, mul_assoc]
            have hlen : L₁.length < n := by
              have := congr_arg List.length hsplit
              simp [L₁, hn] at this ⊢; omega
            rcases ih L₁.length hlen L₁ rfl with h1 | h2 | ⟨L', h1, h2, h3, h4⟩
            · exact Or.inl (heval ▸ h1)
            · exact Or.inr (Or.inl (heval ▸ h2))
            · exact Or.inr (Or.inr ⟨L', h1.trans heval, h2, h3, h4⟩)
        | cons a pre' =>
          -- r has a predecessor (last element of a :: pre')
          let b := (a :: pre').getLast (by simp)
          let init := (a :: pre').dropLast
          have hpre : a :: pre' = init ++ [b] := (List.dropLast_append_getLast (by simp)).symm
          let L₁ := init ++ (b.1, b.2 * r.2) :: suf
          have heval : evalAlt L₁ = evalAlt (p :: q :: rest) := by
            rw [hsplit, hpre]
            simp only [L₁, evalAlt, List.map_append, List.map_cons, List.map_nil,
              List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
            congr 1
            cases b.1 <;> cases r.1 <;>
              simp [map_mul, iota1_eq_iota2_of_mem_zpowers hr_zp, mul_assoc]
          have hlen : L₁.length < n := by
            have h1 := congr_arg List.length hsplit
            have h2 := congr_arg List.length hpre
            simp [L₁, hn] at h1 h2 ⊢; omega
          rcases ih L₁.length hlen L₁ rfl with h1 | h2 | ⟨L', h1, h2, h3, h4⟩
          · exact Or.inl (heval ▸ h1)
          · exact Or.inr (Or.inl (heval ▸ h2))
          · exact Or.inr (Or.inr ⟨L', h1.trans heval, h2, h3, h4⟩)
      · push_neg at hmem
        by_cases hch : (p :: q :: rest).IsChain (fun x y => x.1 ≠ y.1)
        · exact Or.inr (Or.inr ⟨p :: q :: rest, rfl, by simp, hch, hmem⟩)
        · -- Not alternating: find two adjacent elements with same Bool and merge them
          have hpair : ∃ pre x y suf, p :: q :: rest = pre ++ x :: y :: suf ∧ x.1 = y.1 := by
            rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hch
            push_neg at hch
            obtain ⟨x, y, pre, suf, heq, hxy⟩ := hch
            exact ⟨pre, x, y, suf, heq, hxy⟩
          obtain ⟨pre, x, y, suf, hsplit, hxy⟩ := hpair
          let L₁ := pre ++ (x.1, x.2 * y.2) :: suf
          have heval : evalAlt L₁ = evalAlt (p :: q :: rest) := by
            rw [hsplit]
            simp only [L₁, evalAlt, List.map_append, List.map_cons, List.prod_append,
              List.prod_cons]
            congr 1
            rw [← hxy]
            cases x.1 <;> simp [map_mul, mul_assoc]
          have hlen : L₁.length < n := by
            have := congr_arg List.length hsplit
            simp [L₁, hn] at this ⊢; omega
          rcases ih L₁.length hlen L₁ rfl with h1 | h2 | ⟨L', h1, h2, h3, h4⟩
          · exact Or.inl (heval ▸ h1)
          · exact Or.inr (Or.inl (heval ▸ h2))
          · exact Or.inr (Or.inr ⟨L', h1.trans heval, h2, h3, h4⟩)

def altToBlocks : List (Bool × F2) → F2 × List (Bool × F2)
  | [] => (1, [])
  | [(false, u)] => (u, [])
  | [(true, u)] => (1, [(true, u), (false, 1)])
  | (false, u) :: (true, v) :: rest =>
      let (x₀, ps) := altToBlocks rest
      (u, (true, v) :: (false, x₀) :: ps)
  | (true, u) :: rest =>
      let (x₀, ps) := altToBlocks rest
      (1, (true, u) :: (false, x₀) :: ps)
  | (false, u) :: (false, v) :: rest =>
      let (x₀, ps) := altToBlocks ((false, v) :: rest)
      (u * x₀, ps)

lemma phi2_evalAlt_eq_evalBlocks (k : ℕ) (L : List (Bool × F2))
    (hch : L.IsChain (fun p q => p.1 ≠ q.1)) :
    phi2 k (evalAlt L) = evalBlocks k (altToBlocks L).1 (altToBlocks L).2 := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    match L with
    | [] => simp [evalAlt, altToBlocks, evalBlocks]
    | [(false, u)] => simp [evalAlt, altToBlocks, evalBlocks, phi2_iota1]
    | [(true, u)] =>
      simp [evalAlt, altToBlocks, evalBlocks, phi2_iota2, mk_Wword, mul_assoc]
    | (false, u) :: (false, v) :: rest =>
      exfalso; exact (List.isChain_cons_cons.mp hch).1 rfl
    | (false, u) :: (true, v) :: rest =>
      have hch' : rest.IsChain (fun p q => p.1 ≠ q.1) := hch.tail.tail
      have hih := ih rest.length (by simp [← hn]) rest hch' rfl
      simp only [evalAlt, List.map_cons, List.prod_cons, map_mul, Bool.false_eq_true, ↓reduceIte,
        phi2_iota1, phi2_iota2] at hih ⊢
      rw [hih]
      simp only [altToBlocks, evalBlocks, List.map_cons, List.prod_cons, mk_Wword,
        ↓reduceIte, Bool.false_eq_true, inv_pow, mul_assoc]
    | (true, u) :: (false, v) :: rest =>
      have hch' : ((false, v) :: rest).IsChain (fun p q => p.1 ≠ q.1) := hch.tail
      have hih := ih ((false, v) :: rest).length (by simp [← hn]) ((false, v) :: rest) hch' rfl
      simp only [evalAlt, List.map_cons, List.prod_cons, map_mul, Bool.false_eq_true, ↓reduceIte,
        phi2_iota2] at hih ⊢
      rw [hih]
      simp only [altToBlocks, evalBlocks, List.map_cons, List.prod_cons, mk_Wword,
        ↓reduceIte, Bool.false_eq_true, inv_pow, one_mul, mul_assoc]
    | (true, u) :: (true, v) :: rest =>
      exfalso; exact (List.isChain_cons_cons.mp hch).1 rfl

lemma altToBlocks_props (L : List (Bool × F2))
    (hch : L.IsChain (fun p q => p.1 ≠ q.1))
    (hmem : ∀ p ∈ L, p.2 ∉ Subgroup.zpowers fw) :
    (2 ≤ L.length → (altToBlocks L).2 ≠ []) ∧
    (L ≠ [] → L.head?.map Prod.fst = some false → (altToBlocks L).1 ∉ Subgroup.zpowers fw) ∧
    (∀ i (hi : i + 1 < (altToBlocks L).2.length),
      ((altToBlocks L).2[i]'(by omega)).2 ∉ Subgroup.zpowers fw) := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    match L with
    | [] => simp [← hn, altToBlocks]
    | [(false, u)] =>
      refine ⟨by simp [← hn], fun _ _ => hmem (false, u) (by simp), by simp [altToBlocks]⟩
    | [(true, u)] =>
      refine ⟨by simp [← hn], by simp, ?_⟩
      intro i hi
      simp only [altToBlocks, List.length_cons, List.length_nil] at hi ⊢
      have hi0 : i = 0 := by omega
      subst hi0
      exact hmem (true, u) (by simp)
    | (false, u) :: (false, v) :: rest =>
      exfalso; exact (List.isChain_cons_cons.mp hch).1 rfl
    | (true, u) :: (true, v) :: rest =>
      exfalso; exact (List.isChain_cons_cons.mp hch).1 rfl
    | (false, u) :: (true, v) :: rest =>
      have hch' : rest.IsChain (fun p q => p.1 ≠ q.1) := hch.tail.tail
      have hmem' : ∀ p ∈ rest, p.2 ∉ Subgroup.zpowers fw := fun p hp => hmem p (by simp [hp])
      obtain ⟨_, hih_hd, hih_mid⟩ := ih rest.length (by simp [← hn]) rest hch' hmem' rfl
      refine ⟨by simp [altToBlocks], fun _ _ => hmem (false, u) (by simp), ?_⟩
      intro i hi
      simp only [altToBlocks] at hi ⊢
      rcases i with _ | _ | i
      · exact hmem (true, v) (by simp)
      · -- index 1 is (false, x₀) where x₀ = (altToBlocks rest).1
        -- Since i + 1 < length, ps = (altToBlocks rest).2 is nonempty, so rest ≠ []!
        have hrest_ne : rest ≠ [] := by
          intro h; subst h; simp [altToBlocks] at hi
        have hrest_hd : rest.head?.map Prod.fst = some false := by
          obtain ⟨⟨b, w⟩, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
          have hne := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
          cases b
          · rfl
          · exfalso; exact hne rfl
        exact hih_hd hrest_ne hrest_hd
      · exact hih_mid i (by simp at hi; omega)
    | (true, u) :: (false, v) :: rest =>
      have hch' : ((false, v) :: rest).IsChain (fun p q => p.1 ≠ q.1) :=
        (List.isChain_cons_cons.mp hch).2
      have hmem' : ∀ p ∈ (false, v) :: rest, p.2 ∉ Subgroup.zpowers fw :=
        fun p hp => hmem p (by simp [hp])
      obtain ⟨_, hih_hd, hih_mid⟩ :=
        ih ((false, v) :: rest).length (by simp [← hn]) ((false, v) :: rest) hch' hmem' rfl
      refine ⟨by simp [altToBlocks], by simp, ?_⟩
      intro i hi
      simp only [altToBlocks] at hi ⊢
      rcases i with _ | _ | i
      · exact hmem (true, u) (by simp)
      · exact hih_hd (by simp) rfl
      · exact hih_mid i (by simp at hi; omega)

lemma baumslag_S2_single (s : S2) (hs : s ≠ 1) : ∃ K : ℕ, ∀ k ≥ K, phi2 k s ≠ 1 := by
  obtain ⟨L, rfl⟩ := exists_evalAlt s
  rcases reduce_alt L with ⟨u, heq⟩ | ⟨v, heq⟩ | ⟨L', heq, hlen, hch, hmem⟩
  · refine ⟨0, fun k _ => ?_⟩
    rw [heq, phi2_iota1]
    intro hu; subst hu; exact hs (by simp [heq])
  · refine ⟨0, fun k _ => ?_⟩
    rw [heq, phi2_iota2]
    intro hv
    have hv1 : v = 1 := by
      have := congr_arg (fun x => (fw ^ k)⁻¹ * x * fw ^ k) hv
      simpa [mul_assoc] using this
    subst hv1; exact hs (by simp [heq])
  · rw [← heq]
    obtain ⟨hne, _, hmid⟩ := altToBlocks_props L' hch hmem
    obtain ⟨K, hK⟩ := evalBlocks_ne_one (altToBlocks L').1 (altToBlocks L').2 (hne hlen) hmid
    refine ⟨K, fun k hk => ?_⟩
    rw [phi2_evalAlt_eq_evalBlocks k L' hch]
    exact hK k hk

lemma baumslag_S2 (Y : Finset S2) : ∃ k : ℕ, ∀ y ∈ Y, y ≠ 1 → phi2 k y ≠ 1 := by
  classical
  have h : ∀ y : S2, ∃ K : ℕ, y ≠ 1 → ∀ k ≥ K, phi2 k y ≠ 1 := by
    intro y
    by_cases hy : y = 1
    · exact ⟨0, fun h => absurd hy h⟩
    · obtain ⟨K, hK⟩ := baumslag_S2_single y hy
      exact ⟨K, fun _ => hK⟩
  choose K hK using h
  refine ⟨Y.sup K, fun y hy hne => hK y hne _ (Finset.le_sup hy)⟩

/-! ### Section 4: Explicit isomorphism `ker ρ ≃* FreeGroup (Fin g)` -/

section KerIso

variable (m : ℕ) [NeZero m]

def rho : F2 →* Multiplicative (ZMod m) :=
  FreeGroup.lift fun i : Fin 2 =>
    match i with
    | 0 => Multiplicative.ofAdd (1 : ZMod m)
    | 1 => 1

@[simp] lemma rho_fa : rho m fa = Multiplicative.ofAdd (1 : ZMod m) := by simp [rho, fa]
@[simp] lemma rho_fb : rho m fb = 1 := by simp [rho, fb]
@[simp] lemma rho_fw : rho m fw = 1 := by simp [fw]

def alphaF : FreeGroup (Fin (m + 1)) →* F2 :=
  FreeGroup.lift fun j : Fin (m + 1) =>
    if j.val = 0 then fa ^ m
    else fa ^ (j.val - 1) * fb * (fa ^ (j.val - 1))⁻¹

lemma rho_alphaF (z : FreeGroup (Fin (m + 1))) : rho m (alphaF m z) = 1 := by
  have h : (rho m).comp (alphaF m) = 1 := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply, alphaF, FreeGroup.lift_apply_of, MonoidHom.one_apply]
    split_ifs
    · rw [map_pow, rho_fa]
      change Multiplicative.ofAdd ((m : ℕ) • (1 : ZMod m)) = 1
      simp
    · simp
  exact DFunLike.congr_fun h z

def phiF : F2 →* Wreath (FreeGroup (Fin (m + 1))) m :=
  FreeGroup.lift fun i : Fin 2 =>
    match i with
    | 0 => ⟨fun j => if j.val = m - 1 then FreeGroup.of ⟨0, Nat.zero_lt_succ m⟩ else 1, 1⟩
    | 1 => ⟨fun j => FreeGroup.of ⟨j.val + 1, Nat.succ_lt_succ (ZMod.val_lt j)⟩, 0⟩

lemma phiF_shift (y : F2) :
    Multiplicative.ofAdd (phiF m y).shift = rho m y := by
  have h : (Wreath.shiftHom).comp (phiF m) = rho m := by
    apply FreeGroup.ext_hom
    intro i; fin_cases i <;> rfl
  exact DFunLike.congr_fun h y

lemma val_add_one_zmod (j : ZMod m) :
    (j + 1).val = if j.val = m - 1 then 0 else j.val + 1 := by
  have hm : 0 < m := NeZero.pos m
  have hj : j.val < m := ZMod.val_lt j
  have h1 : (j + 1).val = (j.val + (1 : ZMod m).val) % m := ZMod.val_add j 1
  by_cases hm1 : m = 1
  · subst hm1
    have hj0 : j.val = 0 := Nat.lt_one_iff.mp hj
    have hj1 : (j + 1).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt _)
    simp [hj0, hj1]
  · haveI : Fact (1 < m) := ⟨by omega⟩
    have h1v : (1 : ZMod m).val = 1 := ZMod.val_one m
    rw [h1v] at h1
    split_ifs with hlast
    · rw [h1, hlast, Nat.sub_add_cancel hm, Nat.mod_self]
    · rw [h1, Nat.mod_eq_of_lt (by omega)]

lemma alphaF_phiF_invariant (y : F2) :
    ∀ j : ZMod m,
      alphaF m ((phiF m y).fn j) =
        fa ^ j.val * y * (fa ^ (j + (phiF m y).shift).val)⁻¹ := by
  have hgen : ∀ i : Fin 2, ∀ j : ZMod m,
      alphaF m ((phiF m (FreeGroup.of i)).fn j) =
        fa ^ j.val * FreeGroup.of i * (fa ^ (j + (phiF m (FreeGroup.of i)).shift).val)⁻¹ := by
    intro i j
    fin_cases i
    · dsimp only
      change alphaF m ((phiF m fa).fn j) = fa ^ j.val * fa * (fa ^ (j + (phiF m fa).shift).val)⁻¹
      simp only [phiF, fa, FreeGroup.lift_apply_of]
      rw [val_add_one_zmod]
      split_ifs with hlast
      · simp only [alphaF, FreeGroup.lift_apply_of, ↓reduceIte, pow_zero, inv_one, mul_one]
        rw [← pow_succ, hlast, Nat.sub_add_cancel (NeZero.pos m)]
        rfl
      · simp only [map_one, pow_succ]
        group
    · dsimp only
      change alphaF m ((phiF m fb).fn j) = fa ^ j.val * fb * (fa ^ (j + (phiF m fb).shift).val)⁻¹
      simp [phiF, fb, alphaF]
  refine FreeGroup.induction_on y ?_ hgen ?_ ?_
  · intro j; simp [map_one]
  · intro i _ j
    rw [map_inv, Wreath.inv_fn, map_inv, hgen i (j - (phiF m (FreeGroup.of i)).shift),
      Wreath.inv_shift]
    have hsub : j - (phiF m (FreeGroup.of i)).shift + (phiF m (FreeGroup.of i)).shift = j :=
      sub_add_cancel _ _
    rw [hsub, ← sub_eq_add_neg]
    group
  · intro g₁ g₂ ih₁ ih₂ j
    rw [map_mul, Wreath.mul_fn, map_mul, ih₁ j, ih₂ (j + (phiF m g₁).shift),
      Wreath.mul_shift, ← add_assoc]
    group

def betaF : (rho m).ker →* FreeGroup (Fin (m + 1)) where
  toFun y := (phiF m y.1).fn 0
  map_one' := by simp
  map_mul' x y := by
    have hx : (phiF m x.1).shift = 0 := by
      have := phiF_shift m x.1
      rw [x.2] at this
      exact Multiplicative.ofAdd.injective this
    simp [hx]

lemma alphaF_betaF (y : (rho m).ker) : alphaF m (betaF m y) = y.1 := by
  have hy : (phiF m y.1).shift = 0 := by
    have := phiF_shift m y.1
    rw [y.2] at this
    exact Multiplicative.ofAdd.injective this
  have h := alphaF_phiF_invariant m y.1 0
  simp [betaF, hy] at h
  exact h

lemma betaF_injective : Function.Injective (betaF m) := by
  intro x y h
  ext
  rw [← alphaF_betaF m x, ← alphaF_betaF m y, h]

lemma phiF_fa_pow (r : ℕ) (hr : r < m) :
    (phiF m (fa ^ r)).fn 0 = 1 ∧ (phiF m (fa ^ r)).shift = (r : ZMod m) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [pow_succ, map_mul, Wreath.mul_fn, Wreath.mul_shift, h1, h2, one_mul, zero_add]
    have hrval : (r : ZMod m).val = r := ZMod.val_natCast_of_lt (by omega)
    constructor
    · simp only [phiF, fa, FreeGroup.lift_apply_of, hrval]
      rw [if_neg (by omega)]
    · simp [phiF, fa]

lemma betaF_alphaF (z : FreeGroup (Fin (m + 1))) :
    betaF m ⟨alphaF m z, rho_alphaF m z⟩ = z := by
  let α' : FreeGroup (Fin (m + 1)) →* (rho m).ker :=
    (alphaF m).codRestrict (rho m).ker (rho_alphaF m)
  have h : (betaF m).comp α' = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    change (phiF m (alphaF m (FreeGroup.of j))).fn 0 = FreeGroup.of j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
      subst hj_eq
      simp only [alphaF, FreeGroup.lift_apply_of, ↓reduceIte]
      have hpow : fa ^ m = fa ^ (m - 1) * fa := by
        rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos m)]
      rw [hpow, map_mul, Wreath.mul_fn]
      obtain ⟨h1, h2⟩ := phiF_fa_pow m (m - 1) (Nat.sub_lt (NeZero.pos m) (by omega))
      rw [h1, h2, one_mul, zero_add]
      have hval : ((m - 1 : ℕ) : ZMod m).val = m - 1 :=
        ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos m) (by omega))
      simp [phiF, fa, hval]
    · simp only [alphaF, FreeGroup.lift_apply_of, hj0, ↓reduceIte]
      set r := j.val - 1
      have hr : r < m := by omega
      obtain ⟨h1, h2⟩ := phiF_fa_pow m r hr
      have hval : (r : ZMod m).val = r := ZMod.val_natCast_of_lt hr
      rw [map_mul, map_mul, map_inv, Wreath.mul_fn, Wreath.mul_fn, Wreath.mul_shift,
        Wreath.inv_fn, h1, h2, one_mul, zero_add]
      have hfb_shift : (phiF m fb).shift = 0 := by simp [phiF, fb]
      rw [hfb_shift, add_zero, zero_add, sub_self, h1, inv_one, mul_one]
      simp only [phiF, fb, FreeGroup.lift_apply_of, hval]
      congr 1; apply Fin.ext; simp [r]; omega
  exact DFunLike.congr_fun h z

end KerIso

/-! ### Section 5: Embedding `SurfaceGroup (m + 1) →* S2` -/

lemma presentedGroup_ext_hom {α G : Type*} [Group G] {rels : Set (FreeGroup α)}
    {f g : PresentedGroup rels →* G}
    (h : ∀ x, f (PresentedGroup.of x) = g (PresentedGroup.of x)) : f = g := by
  have hcomp : f.comp (PresentedGroup.mk rels) = g.comp (PresentedGroup.mk rels) :=
    FreeGroup.ext_hom _ _ h
  apply MonoidHom.ext
  intro y
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels y
  exact DFunLike.congr_fun hcomp w

lemma list_ofFn_prod_last {G : Type*} [Monoid G] (f : ℕ → G) (m : ℕ) (hm : 0 < m) :
    (List.ofFn fun k : Fin m => f k.val).prod =
      (List.ofFn fun k : Fin (m - 1) => f k.val).prod * f (m - 1) := by
  cases m with
  | zero => omega
  | succ m' =>
    rw [List.ofFn_succ', List.prod_concat]
    simp

section SurfaceEmbed

variable (m : ℕ) [NeZero m]

def sC (i : ZMod m) : S2 := sa ^ i.val * sc * (sa ^ i.val)⁻¹
def sD (i : ZMod m) : S2 := sa ^ i.val * sd * (sa ^ (i + 1).val)⁻¹
def sB (i : ZMod m) : S2 := sa ^ i.val * sb * (sa ^ i.val)⁻¹
def sA : S2 := sa ^ m

lemma S2_rel_conj (i : ZMod m) :
    (if i.val = m - 1 then sA m * sB m 0 * (sA m)⁻¹ else sB m (i + 1)) *
      (sB m i)⁻¹ * (sC m i * sD m i * (sC m (i + 1))⁻¹ * (sD m i)⁻¹) = 1 := by
  have hconj : sa ^ i.val * (sa * sb * sa⁻¹ * sb⁻¹ * (sc * sd * sc⁻¹ * sd⁻¹)) * (sa ^ i.val)⁻¹ = 1 := by
    rw [S2_rel]; group
  have h1 : sa ^ i.val * (sa * sb * sa⁻¹) * (sa ^ i.val)⁻¹ =
      if i.val = m - 1 then sA m * sB m 0 * (sA m)⁻¹ else sB m (i + 1) := by
    split_ifs with hlast
    · simp only [sA, sB, ZMod.val_zero, pow_zero, one_mul, inv_one, mul_one]
      have hm : i.val + 1 = m := by have := NeZero.pos m; omega
      have hpow : sa ^ m = sa ^ i.val * sa := by rw [← pow_succ, hm]
      rw [hpow]; group
    · simp only [sB, val_add_one_zmod, hlast, ↓reduceIte, pow_succ]
      group
  have h2 : sa ^ i.val * sb⁻¹ * (sa ^ i.val)⁻¹ = (sB m i)⁻¹ := by
    simp [sB]; group
  have h3 : sa ^ i.val * (sc * sd * sc⁻¹ * sd⁻¹) * (sa ^ i.val)⁻¹ =
      sC m i * sD m i * (sC m (i + 1))⁻¹ * (sD m i)⁻¹ := by
    simp only [sC, sD]; group
  calc (if i.val = m - 1 then sA m * sB m 0 * (sA m)⁻¹ else sB m (i + 1)) *
        (sB m i)⁻¹ * (sC m i * sD m i * (sC m (i + 1))⁻¹ * (sD m i)⁻¹)
      = (sa ^ i.val * (sa * sb * sa⁻¹) * (sa ^ i.val)⁻¹) *
        (sa ^ i.val * sb⁻¹ * (sa ^ i.val)⁻¹) *
        (sa ^ i.val * (sc * sd * sc⁻¹ * sd⁻¹) * (sa ^ i.val)⁻¹) := by rw [h1, h2, h3]
    _ = sa ^ i.val * (sa * sb * sa⁻¹ * sb⁻¹ * (sc * sd * sc⁻¹ * sd⁻¹)) * (sa ^ i.val)⁻¹ := by group
    _ = 1 := hconj

lemma s_block_eq_of_lt (r : ℕ) (hr : r + 1 < m) :
    sC m (r : ZMod m) * sD m (r : ZMod m) * (sC m ((r + 1 : ℕ) : ZMod m))⁻¹ *
      (sD m (r : ZMod m))⁻¹ = sB m (r : ZMod m) * (sB m ((r + 1 : ℕ) : ZMod m))⁻¹ := by
  have h := S2_rel_conj m (r : ZMod m)
  have hval : ((r : ℕ) : ZMod m).val = r := ZMod.val_natCast_of_lt (by omega)
  rw [if_neg (by omega), show ((r : ZMod m) + 1) = ((r + 1 : ℕ) : ZMod m) by simp] at h
  calc sC m (r : ZMod m) * sD m (r : ZMod m) * (sC m ((r + 1 : ℕ) : ZMod m))⁻¹ *
        (sD m (r : ZMod m))⁻¹
      = (sB m (r : ZMod m) * (sB m ((r + 1 : ℕ) : ZMod m))⁻¹) *
        (sB m ((r + 1 : ℕ) : ZMod m) * (sB m (r : ZMod m))⁻¹ *
          (sC m (r : ZMod m) * sD m (r : ZMod m) * (sC m ((r + 1 : ℕ) : ZMod m))⁻¹ *
            (sD m (r : ZMod m))⁻¹)) := by group
    _ = sB m (r : ZMod m) * (sB m ((r + 1 : ℕ) : ZMod m))⁻¹ * 1 := by rw [h]
    _ = sB m (r : ZMod m) * (sB m ((r + 1 : ℕ) : ZMod m))⁻¹ := mul_one _

lemma s_block_last :
    sC m ((m - 1 : ℕ) : ZMod m) * sD m ((m - 1 : ℕ) : ZMod m) * (sC m 0)⁻¹ *
      (sD m ((m - 1 : ℕ) : ZMod m))⁻¹ =
    sB m ((m - 1 : ℕ) : ZMod m) * sA m * (sB m 0)⁻¹ * (sA m)⁻¹ := by
  have h := S2_rel_conj m ((m - 1 : ℕ) : ZMod m)
  have hval : ((m - 1 : ℕ) : ZMod m).val = m - 1 :=
    ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos m) (by omega))
  have hadd : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
    rw [show ((m - 1 : ℕ) : ZMod m) + 1 = ((m - 1 + 1 : ℕ) : ZMod m) by simp,
      Nat.sub_add_cancel (NeZero.pos m), ZMod.natCast_self]
  rw [if_pos hval, hadd] at h
  calc sC m ((m - 1 : ℕ) : ZMod m) * sD m ((m - 1 : ℕ) : ZMod m) * (sC m 0)⁻¹ *
        (sD m ((m - 1 : ℕ) : ZMod m))⁻¹
      = (sB m ((m - 1 : ℕ) : ZMod m) * sA m * (sB m 0)⁻¹ * (sA m)⁻¹) *
        (sA m * sB m 0 * (sA m)⁻¹ * (sB m ((m - 1 : ℕ) : ZMod m))⁻¹ *
          (sC m ((m - 1 : ℕ) : ZMod m) * sD m ((m - 1 : ℕ) : ZMod m) * (sC m 0)⁻¹ *
            (sD m ((m - 1 : ℕ) : ZMod m))⁻¹)) := by group
    _ = sB m ((m - 1 : ℕ) : ZMod m) * sA m * (sB m 0)⁻¹ * (sA m)⁻¹ * 1 := by rw [h]
    _ = sB m ((m - 1 : ℕ) : ZMod m) * sA m * (sB m 0)⁻¹ * (sA m)⁻¹ := mul_one _

lemma prod_comm_telescope {G : Type*} [Group G] (c d : ℕ → G) (n : ℕ) :
    c 0 * (List.ofFn fun k : Fin n =>
      d k.val * (c (k.val + 1))⁻¹ * (d k.val)⁻¹ * c (k.val + 1)).prod * (c n)⁻¹ =
    (List.ofFn fun k : Fin n =>
      c k.val * d k.val * (c (k.val + 1))⁻¹ * (d k.val)⁻¹).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat]
    simp only [Fin.coe_castSucc, Fin.val_last]
    calc c 0 * ((List.ofFn fun k : Fin n =>
            d k.val * (c (k.val + 1))⁻¹ * (d k.val)⁻¹ * c (k.val + 1)).prod *
            (d n * (c (n + 1))⁻¹ * (d n)⁻¹ * c (n + 1))) * (c (n + 1))⁻¹
        = (c 0 * (List.ofFn fun k : Fin n =>
            d k.val * (c (k.val + 1))⁻¹ * (d k.val)⁻¹ * c (k.val + 1)).prod * (c n)⁻¹) *
            (c n * d n * (c (n + 1))⁻¹ * (d n)⁻¹) := by group
      _ = (List.ofFn fun k : Fin n =>
            c k.val * d k.val * (c (k.val + 1))⁻¹ * (d k.val)⁻¹).prod *
            (c n * d n * (c (n + 1))⁻¹ * (d n)⁻¹) := by rw [ih]

def embedS : SurfaceGroup (m + 1) →* S2 :=
  PresentedGroup.toGroup (rels := surfaceRelator (m + 1))
    (f := fun s => match s with
      | Sum.inl j =>
          if j.val = 0 then (sC m 0)⁻¹ * sA m * sC m 0
          else sD m ((j.val - 1 : ℕ) : ZMod m)
      | Sum.inr j =>
          if j.val = 0 then (sC m 0)⁻¹ * sB m 0 * sC m 0
          else (sC m ((j.val : ℕ) : ZMod m))⁻¹)
    (by
      intro r hr
      simp only [surfaceRelator, Set.mem_singleton_iff] at hr
      subst hr
      rw [List.ofFn_succ, List.prod_cons, map_mul]
      simp only [Fin.val_zero, ↓reduceIte, map_mul, map_inv, FreeGroup.lift_apply_of]
      have h0 : ((sC m 0)⁻¹ * sA m * sC m 0) * ((sC m 0)⁻¹ * sB m 0 * sC m 0) *
          ((sC m 0)⁻¹ * sA m * sC m 0)⁻¹ * ((sC m 0)⁻¹ * sB m 0 * sC m 0)⁻¹ =
          (sC m 0)⁻¹ * (sA m * sB m 0 * (sA m)⁻¹ * (sB m 0)⁻¹) * sC m 0 := by group
      rw [h0]
      -- Simplify the tail product over Fin m
      have htail : FreeGroup.lift (fun s => match s with
            | Sum.inl j =>
                if j.val = 0 then (sC m 0)⁻¹ * sA m * sC m 0
                else sD m ((j.val - 1 : ℕ) : ZMod m)
            | Sum.inr j =>
                if j.val = 0 then (sC m 0)⁻¹ * sB m 0 * sC m 0
                else (sC m ((j.val : ℕ) : ZMod m))⁻¹)
          (List.ofFn fun k : Fin m =>
            FreeGroup.of (Sum.inl k.succ) * FreeGroup.of (Sum.inr k.succ) *
              (FreeGroup.of (Sum.inl k.succ))⁻¹ * (FreeGroup.of (Sum.inr k.succ))⁻¹).prod =
          (List.ofFn fun k : Fin m =>
            sD m (k.val : ZMod m) * (sC m ((k.val + 1 : ℕ) : ZMod m))⁻¹ *
              (sD m (k.val : ZMod m))⁻¹ * sC m ((k.val + 1 : ℕ) : ZMod m)).prod := by
        rw [map_list_prod, List.map_ofFn]
        congr 1
        ext k
        simp [Fin.val_succ]
      rw [htail]
      -- Apply prod_comm_telescope with c k = sC m (k : ZMod m), d k = sD m (k : ZMod m)
      have htele := prod_comm_telescope (fun k => sC m (k : ZMod m)) (fun k => sD m (k : ZMod m)) m
      have hcm : sC m (m : ZMod m) = sC m 0 := by simp
      rw [hcm] at htele
      -- Compute the RHS of htele
      have hrhs : (List.ofFn fun k : Fin m =>
          sC m (k.val : ZMod m) * sD m (k.val : ZMod m) *
            (sC m ((k.val + 1 : ℕ) : ZMod m))⁻¹ * (sD m (k.val : ZMod m))⁻¹).prod =
          sB m 0 * sA m * (sB m 0)⁻¹ * (sA m)⁻¹ := by
        -- Prove prefix product for r ≤ m - 1 equals sB m 0 * (sB m r)⁻¹
        have hpref : ∀ r : ℕ, r < m →
            (List.ofFn fun k : Fin r =>
              sC m (k.val : ZMod m) * sD m (k.val : ZMod m) *
                (sC m ((k.val + 1 : ℕ) : ZMod m))⁻¹ * (sD m (k.val : ZMod m))⁻¹).prod =
            sB m 0 * (sB m (r : ZMod m))⁻¹ := by
          intro r hr
          induction r with
          | zero => simp
          | succ r ih =>
            rw [List.ofFn_succ', List.prod_concat]
            simp only [Fin.coe_castSucc, Fin.val_last]
            rw [ih (by omega), s_block_eq_of_lt m r hr]
            group
        have hsplit := list_ofFn_prod_last (fun k =>
            sC m (k : ZMod m) * sD m (k : ZMod m) *
              (sC m ((k + 1 : ℕ) : ZMod m))⁻¹ * (sD m (k : ZMod m))⁻¹) m (NeZero.pos m)
        rw [hsplit, hpref (m - 1) (Nat.sub_lt (NeZero.pos m) (by omega))]
        rw [show (((m - 1) + 1 : ℕ) : ZMod m) = 0 by
          rw [Nat.sub_add_cancel (NeZero.pos m), ZMod.natCast_self]]
        rw [s_block_last m]
        group
      have htail2 : (List.ofFn fun k : Fin m =>
          sD m (k.val : ZMod m) * (sC m ((k.val + 1 : ℕ) : ZMod m))⁻¹ *
            (sD m (k.val : ZMod m))⁻¹ * sC m ((k.val + 1 : ℕ) : ZMod m)).prod =
          (sC m 0)⁻¹ * (sB m 0 * sA m * (sB m 0)⁻¹ * (sA m)⁻¹) * sC m 0 := by
        rw [← hrhs, ← htele]; simp only [Nat.cast_zero]; group
      rw [htail2]
      group)

-- Generators of SurfaceGroup (m + 1)
def gy (j : Fin (m + 1)) : SurfaceGroup (m + 1) := PresentedGroup.of (Sum.inl j)
def gz (j : Fin (m + 1)) : SurfaceGroup (m + 1) := PresentedGroup.of (Sum.inr j)

lemma Sg_rel :
    (List.ofFn fun j : Fin (m + 1) =>
      gy m j * gz m j * (gy m j)⁻¹ * (gz m j)⁻¹).prod = 1 := by
  have hmem : (List.ofFn fun i : Fin (m + 1) =>
      FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
        (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹).prod ∈
      surfaceRelator (m + 1) := rfl
  have hq : PresentedGroup.mk (surfaceRelator (m + 1))
      (List.ofFn fun i : Fin (m + 1) =>
        FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
          (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹).prod = 1 :=
    PresentedGroup.one_of_mem hmem
  rw [map_list_prod, List.map_ofFn] at hq
  simpa [gy, gz, PresentedGroup.of] using hq

-- Wreath product representation S2 →* Wreath (SurfaceGroup (m + 1)) m
def gC (i : ZMod m) : SurfaceGroup (m + 1) :=
  if i.val = 0 then (gz m ⟨m, Nat.lt_succ_self m⟩)⁻¹
  else (gz m ⟨i.val, Nat.lt_succ_of_lt (ZMod.val_lt i)⟩)⁻¹

def gD (i : ZMod m) : SurfaceGroup (m + 1) :=
  gy m ⟨i.val + 1, Nat.succ_lt_succ (ZMod.val_lt i)⟩

def gA : SurfaceGroup (m + 1) := gC m 0 * gy m ⟨0, Nat.zero_lt_succ m⟩ * (gC m 0)⁻¹
def gB0 : SurfaceGroup (m + 1) := gC m 0 * gz m ⟨0, Nat.zero_lt_succ m⟩ * (gC m 0)⁻¹

def gBnat : ℕ → SurfaceGroup (m + 1)
  | 0 => gB0 m
  | r + 1 => (gC m (r : ZMod m) * gD m (r : ZMod m) *
      (gC m ((r + 1 : ℕ) : ZMod m))⁻¹ * (gD m (r : ZMod m))⁻¹)⁻¹ * gBnat r

def gB (i : ZMod m) : SurfaceGroup (m + 1) := gBnat m i.val

lemma gBnat_inv (r : ℕ) :
    (gBnat m r)⁻¹ = (gB0 m)⁻¹ * (List.ofFn fun k : Fin r =>
      gC m (k.val : ZMod m) * gD m (k.val : ZMod m) *
        (gC m ((k.val + 1 : ℕ) : ZMod m))⁻¹ * (gD m (k.val : ZMod m))⁻¹).prod := by
  induction r with
  | zero => simp [gBnat]
  | succ r ih =>
    rw [gBnat, mul_inv_rev, inv_inv, ih, List.ofFn_succ', List.prod_concat, mul_assoc]
    simp

lemma gC_nat_succ (k : Fin m) :
    gC m ((k.val + 1 : ℕ) : ZMod m) = (gz m k.succ)⁻¹ := by
  by_cases hlast : k.val + 1 = m
  · have h0 : ((k.val + 1 : ℕ) : ZMod m) = 0 := by rw [hlast, ZMod.natCast_self]
    rw [h0]
    simp only [gC, ZMod.val_zero, ↓reduceIte]
    congr 2; apply Fin.ext; simp [hlast]
  · have hlt : k.val + 1 < m := by omega
    have hval : ((k.val + 1 : ℕ) : ZMod m).val = k.val + 1 := ZMod.val_natCast_of_lt hlt
    simp only [gC, hval, Nat.succ_ne_zero, ↓reduceIte]
    rfl

lemma gD_nat (k : Fin m) : gD m (k.val : ZMod m) = gy m k.succ := by
  have hval : (k.val : ZMod m).val = k.val := ZMod.val_natCast_of_lt k.isLt
  simp only [gD, hval]; rfl

def phiS : S2 →* Wreath (SurfaceGroup (m + 1)) m :=
  PresentedGroup.toGroup (rels := surfaceRelator 2)
    (f := fun s => match s with
      | Sum.inl 0 => ⟨fun i => if i.val = m - 1 then gA m else 1, 1⟩
      | Sum.inr 0 => ⟨fun i => gB m i, 0⟩
      | Sum.inl 1 => ⟨fun i => gC m i, 0⟩
      | Sum.inr 1 => ⟨fun i => gD m i, 1⟩)
    (by
      intro r hr
      simp only [surfaceRelator, Set.mem_singleton_iff] at hr
      subst hr
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        map_mul, map_inv, FreeGroup.lift_apply_of, Fin.succ_zero_eq_one]
      apply Wreath.ext
      · funext i
        simp only [Wreath.mul_fn, Wreath.mul_shift, Wreath.inv_fn, Wreath.inv_shift,
          Wreath.one_fn, add_zero, zero_add, add_neg_cancel_right, sub_zero, add_sub_cancel_right,
          sub_self, add_neg_cancel]
        by_cases hlast : i.val = m - 1
        · have hi1 : i + 1 = 0 := by
            have := val_add_one_zmod m i
            rw [if_pos hlast] at this
            exact (ZMod.val_eq_zero _).mp this
          rw [if_pos hlast, hi1]
          simp only [gB, ZMod.val_zero, gBnat, hlast]
          rw [gBnat_inv m (m - 1)]
          -- Combine with last term
          have hi_eq : i = ((m - 1 : ℕ) : ZMod m) := by
            have := ZMod.natCast_zmod_val i
            rw [hlast] at this; exact this.symm
          have hlast_term : gC m i * gD m i * (gC m 0)⁻¹ * (gD m i)⁻¹ =
              gC m ((m - 1 : ℕ) : ZMod m) * gD m ((m - 1 : ℕ) : ZMod m) *
                (gC m (((m - 1) + 1 : ℕ) : ZMod m))⁻¹ * (gD m ((m - 1 : ℕ) : ZMod m))⁻¹ := by
            rw [hi_eq, Nat.sub_add_cancel (NeZero.pos m), ZMod.natCast_self]
          rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
          have hprod_m : (List.ofFn fun k : Fin (m - 1) =>
                gC m (k.val : ZMod m) * gD m (k.val : ZMod m) *
                  (gC m ((k.val + 1 : ℕ) : ZMod m))⁻¹ * (gD m (k.val : ZMod m))⁻¹).prod *
              (gC m i * gD m i * (gC m 0)⁻¹ * (gD m i)⁻¹) =
              (List.ofFn fun k : Fin m =>
                gC m (k.val : ZMod m) * gD m (k.val : ZMod m) *
                  (gC m ((k.val + 1 : ℕ) : ZMod m))⁻¹ * (gD m (k.val : ZMod m))⁻¹).prod := by
            rw [hlast_term]
            exact (list_ofFn_prod_last (fun k =>
              gC m (k : ZMod m) * gD m (k : ZMod m) *
                (gC m ((k + 1 : ℕ) : ZMod m))⁻¹ * (gD m (k : ZMod m))⁻¹) m (NeZero.pos m)).symm
          have htele := prod_comm_telescope
            (fun k => gC m (k : ZMod m)) (fun k => gD m (k : ZMod m)) m
          rw [ZMod.natCast_self, Nat.cast_zero] at htele
          have htail : (List.ofFn fun k : Fin m =>
              gD m (k.val : ZMod m) * (gC m ((k.val + 1 : ℕ) : ZMod m))⁻¹ *
                (gD m (k.val : ZMod m))⁻¹ * gC m ((k.val + 1 : ℕ) : ZMod m)).prod =
              (List.ofFn fun k : Fin m =>
                gy m k.succ * gz m k.succ * (gy m k.succ)⁻¹ * (gz m k.succ)⁻¹).prod := by
            congr 1; congr 1; ext k
            rw [gD_nat, gC_nat_succ, inv_inv]
          have hrel := Sg_rel m
          rw [List.ofFn_succ, List.prod_cons] at hrel
          have hAB : gA m * gB0 m * (gA m)⁻¹ * (gB0 m)⁻¹ =
              gC m 0 * (gy m 0 * gz m 0 * (gy m 0)⁻¹ * (gz m 0)⁻¹) * (gC m 0)⁻¹ := by
            simp only [gA, gB0, Fin.mk_zero]; group
          calc _ = (gA m * gB0 m * (gA m)⁻¹ * (gB0 m)⁻¹) *
                ((List.ofFn fun k : Fin (m - 1) =>
                  gC m (k.val : ZMod m) * gD m (k.val : ZMod m) *
                    (gC m ((k.val + 1 : ℕ) : ZMod m))⁻¹ * (gD m (k.val : ZMod m))⁻¹).prod *
                (gC m i * gD m i * (gC m 0)⁻¹ * (gD m i)⁻¹)) := by group
            _ = (gC m 0 * (gy m 0 * gz m 0 * (gy m 0)⁻¹ * (gz m 0)⁻¹) * (gC m 0)⁻¹) *
                (gC m 0 * (List.ofFn fun k : Fin m =>
                  gy m k.succ * gz m k.succ * (gy m k.succ)⁻¹ * (gz m k.succ)⁻¹).prod * (gC m 0)⁻¹) := by
                rw [hAB, hprod_m, ← htele, htail]
            _ = gC m 0 * ((gy m 0 * gz m 0 * (gy m 0)⁻¹ * (gz m 0)⁻¹) *
                (List.ofFn fun k : Fin m =>
                  gy m k.succ * gz m k.succ * (gy m k.succ)⁻¹ * (gz m k.succ)⁻¹).prod) *
                (gC m 0)⁻¹ := by group
            _ = gC m 0 * 1 * (gC m 0)⁻¹ := by rw [hrel]
            _ = 1 := by group
        · rw [if_neg hlast]
          have hi1 : (i + 1).val = i.val + 1 := by rw [val_add_one_zmod, if_neg hlast]
          simp only [gB, hi1, gBnat, ZMod.natCast_zmod_val, one_mul, inv_one, mul_one]
          have hcast : ((i.val + 1 : ℕ) : ZMod m) = i + 1 := by simp
          rw [hcast]
          group
      · simp)

@[simp] lemma phiS_sa : phiS m sa = ⟨fun i => if i.val = m - 1 then gA m else 1, 1⟩ := by
  simp [phiS, sa]
@[simp] lemma phiS_sb : phiS m sb = ⟨fun i => gB m i, 0⟩ := by simp [phiS, sb]
@[simp] lemma phiS_sc : phiS m sc = ⟨fun i => gC m i, 0⟩ := by simp [phiS, sc]
@[simp] lemma phiS_sd : phiS m sd = ⟨fun i => gD m i, 1⟩ := by simp [phiS, sd]

lemma phiS_sa_pow (r : ℕ) (hr : r < m) :
    (phiS m (sa ^ r)).fn 0 = 1 ∧ (phiS m (sa ^ r)).shift = (r : ZMod m) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [pow_succ, map_mul, Wreath.mul_fn, Wreath.mul_shift, h1, h2, one_mul, phiS_sa]
    have hval : (r : ZMod m).val = r := ZMod.val_natCast_of_lt (by omega)
    exact ⟨by simp [hval, show r ≠ m - 1 by omega], by simp⟩

lemma phiS_sA : (phiS m (sA m)).fn 0 = gA m ∧ (phiS m (sA m)).shift = 0 := by
  have hpow : sa ^ m = sa ^ (m - 1) * sa := by rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos m)]
  unfold sA
  rw [hpow, map_mul, Wreath.mul_fn, Wreath.mul_shift]
  obtain ⟨h1, h2⟩ := phiS_sa_pow m (m - 1) (Nat.sub_lt (NeZero.pos m) (by omega))
  rw [h1, h2, one_mul, zero_add, phiS_sa]
  have hval : ((m - 1 : ℕ) : ZMod m).val = m - 1 :=
    ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos m) (by omega))
  refine ⟨by simp [hval], ?_⟩
  rw [show ((m - 1 : ℕ) : ZMod m) + 1 = ((m - 1 + 1 : ℕ) : ZMod m) by simp,
    Nat.sub_add_cancel (NeZero.pos m), ZMod.natCast_self]

lemma phiS_sC (i : ZMod m) : (phiS m (sC m i)).fn 0 = gC m i ∧ (phiS m (sC m i)).shift = 0 := by
  unfold sC
  obtain ⟨h1, h2⟩ := phiS_sa_pow m i.val (ZMod.val_lt i)
  rw [ZMod.natCast_zmod_val] at h2
  rw [map_mul, map_mul, map_inv, Wreath.mul_fn, Wreath.mul_fn, Wreath.mul_shift,
    Wreath.mul_shift, Wreath.mul_shift, Wreath.inv_fn, Wreath.inv_shift,
    h1, h2, phiS_sc]
  simp only [zero_add, add_zero, sub_self, h1, inv_one, one_mul, mul_one, add_neg_cancel, and_self]

lemma phiS_sB (i : ZMod m) : (phiS m (sB m i)).fn 0 = gB m i ∧ (phiS m (sB m i)).shift = 0 := by
  unfold sB
  obtain ⟨h1, h2⟩ := phiS_sa_pow m i.val (ZMod.val_lt i)
  rw [ZMod.natCast_zmod_val] at h2
  rw [map_mul, map_mul, map_inv, Wreath.mul_fn, Wreath.mul_fn, Wreath.mul_shift,
    Wreath.mul_shift, Wreath.mul_shift, Wreath.inv_fn, Wreath.inv_shift,
    h1, h2, phiS_sb]
  simp only [zero_add, add_zero, sub_self, h1, inv_one, one_mul, mul_one, add_neg_cancel, and_self]

lemma phiS_sD (i : ZMod m) : (phiS m (sD m i)).fn 0 = gD m i ∧ (phiS m (sD m i)).shift = 0 := by
  unfold sD
  obtain ⟨h1, h2⟩ := phiS_sa_pow m i.val (ZMod.val_lt i)
  obtain ⟨h3, h4⟩ := phiS_sa_pow m (i + 1).val (ZMod.val_lt (i + 1))
  rw [ZMod.natCast_zmod_val] at h2 h4
  rw [map_mul, map_mul, map_inv, Wreath.mul_fn, Wreath.mul_fn, Wreath.mul_shift,
    Wreath.mul_shift, Wreath.mul_shift, Wreath.inv_fn, Wreath.inv_shift,
    h1, h2, h4, phiS_sd]
  simp only [zero_add, sub_self, h3, inv_one, one_mul, mul_one, add_neg_cancel, and_self]

lemma phiS_embedS_shift (x : SurfaceGroup (m + 1)) : (phiS m (embedS m x)).shift = 0 := by
  have h : (Wreath.shiftHom.comp (phiS m)).comp (embedS m) = 1 := by
    apply presentedGroup_ext_hom
    intro s
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, Wreath.shiftHom, MonoidHom.coe_mk,
      OneHom.coe_mk, embedS, PresentedGroup.toGroup.of]
    rcases s with j | j
    · dsimp only
      split_ifs
      · simp [(phiS_sC m 0).2, (phiS_sA m).2]
      · simp [(phiS_sD m _).2]
    · dsimp only
      split_ifs
      · simp [(phiS_sC m 0).2, (phiS_sB m 0).2]
      · simp [(phiS_sC m _).2]
  have hx := DFunLike.congr_fun h x
  exact Multiplicative.ofAdd.injective hx

lemma phiS_embedS_fn0 (x : SurfaceGroup (m + 1)) : (phiS m (embedS m x)).fn 0 = x := by
  let ret : SurfaceGroup (m + 1) →* SurfaceGroup (m + 1) :=
    { toFun := fun x => (phiS m (embedS m x)).fn 0
      map_one' := by simp
      map_mul' := fun x y => by simp [phiS_embedS_shift m x] }
  have h : ret = MonoidHom.id _ := by
    apply presentedGroup_ext_hom
    intro s
    simp only [ret, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.id_apply, embedS,
      PresentedGroup.toGroup.of]
    rcases s with j | j
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
        subst hj_eq
        simp only [↓reduceIte, map_mul, map_inv, Wreath.mul_fn, Wreath.mul_shift,
          Wreath.inv_fn, Wreath.inv_shift, (phiS_sC m 0).1, (phiS_sC m 0).2,
          (phiS_sA m).1, (phiS_sA m).2, sub_zero, add_zero, zero_add, neg_zero]
        simp only [gA, gy]; group
      · simp only [hj0, ↓reduceIte, (phiS_sD m _).1, gD, gy]
        have hval : ((j.val - 1 : ℕ) : ZMod m).val = j.val - 1 :=
          ZMod.val_natCast_of_lt (by omega)
        congr 2; apply Fin.ext; simp [hval]; omega
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
        subst hj_eq
        simp only [↓reduceIte, map_mul, map_inv, Wreath.mul_fn, Wreath.mul_shift,
          Wreath.inv_fn, Wreath.inv_shift, (phiS_sC m 0).1, (phiS_sC m 0).2,
          (phiS_sB m 0).1, (phiS_sB m 0).2, sub_zero, add_zero, zero_add, neg_zero]
        simp only [gB, ZMod.val_zero, gBnat, gB0, gz]; group
      · simp only [hj0, ↓reduceIte, map_inv, Wreath.inv_fn, (phiS_sC m _).1, (phiS_sC m _).2,
          sub_zero]
        by_cases hjm : j.val = m
        · have h0 : (j.val : ZMod m) = 0 := by rw [hjm, ZMod.natCast_self]
          rw [h0]; simp only [gC, ZMod.val_zero, ↓reduceIte, inv_inv, gz]
          congr 2; apply Fin.ext; simp [hjm]
        · have hval : (j.val : ZMod m).val = j.val := ZMod.val_natCast_of_lt (by omega)
          simp only [gC, hval, hj0, ↓reduceIte, inv_inv, gz]
  exact DFunLike.congr_fun h x

lemma embedS_injective : Function.Injective (embedS m) := by
  intro x y h
  rw [← phiS_embedS_fn0 m x, ← phiS_embedS_fn0 m y, h]

lemma embedS_gC (i : ZMod m) : embedS m (gC m i) = sC m i := by
  unfold gC
  split_ifs with h0
  · have hi0 : i = 0 := (ZMod.val_eq_zero i).mp h0
    subst hi0
    simp [gz, embedS, NeZero.ne m]
  · simp only [gz, map_inv, embedS, PresentedGroup.toGroup.of, h0, ↓reduceIte, inv_inv,
      ZMod.natCast_zmod_val]

lemma embedS_gD (i : ZMod m) : embedS m (gD m i) = sD m i := by
  simp [gD, gy, embedS, ZMod.natCast_zmod_val]

lemma embedS_gA : embedS m (gA m) = sA m := by
  rw [gA, map_mul, map_mul, map_inv, embedS_gC]
  simp only [gy, embedS, PresentedGroup.toGroup.of, Fin.val_zero, ↓reduceIte]
  group

lemma embedS_gB0 : embedS m (gB0 m) = sB m 0 := by
  rw [gB0, map_mul, map_mul, map_inv, embedS_gC]
  simp only [gz, embedS, PresentedGroup.toGroup.of, Fin.val_zero, ↓reduceIte]
  group

lemma embedS_gBnat (r : ℕ) (hr : r < m) : embedS m (gBnat m r) = sB m (r : ZMod m) := by
  induction r with
  | zero => simp [gBnat, embedS_gB0]
  | succ r ih =>
    rw [gBnat, map_mul, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv,
      embedS_gC, embedS_gD, embedS_gC, ih (by omega), s_block_eq_of_lt m r hr]
    group

lemma rho_phi2_embedS (k : ℕ) (x : SurfaceGroup (m + 1)) :
    rho m (phi2 k (embedS m x)) = 1 := by
  have h : ((rho m).comp (phi2 k)).comp (embedS m) = 1 := by
    apply presentedGroup_ext_hom
    intro s
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, embedS, PresentedGroup.toGroup.of]
    rcases s with j | j
    · dsimp only
      split_ifs
      · simp [sC, sA]
        change Multiplicative.ofAdd ((m : ℕ) • (1 : ZMod m)) = 1
        simp
      · simp only [sD, map_mul, map_inv, map_pow, phi2_sa, phi2_sd, rho_fa, rho_fw,
          one_pow, one_mul, inv_one, mul_one]
        change Multiplicative.ofAdd ((_ : ZMod m).val • (1 : ZMod m) + 1 +
          -(((_ : ZMod m) + 1).val • (1 : ZMod m))) = 1
        simp
    · dsimp only
      split_ifs
      · simp [sC, sB]
      · simp [sC]
  exact DFunLike.congr_fun h x

lemma phi2_embedS_surj_ker (k : ℕ) :
    Function.Surjective (((phi2 k).comp (embedS m)).codRestrict (rho m).ker (rho_phi2_embedS m k)) := by
  intro y
  suffices hmem : y.1 ∈ ((phi2 k).comp (embedS m)).range by
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, Subtype.ext hx⟩
  rw [← alphaF_betaF m y]
  have hsub : (alphaF m).range ≤ ((phi2 k).comp (embedS m)).range := by
    apply FreeGroup.range_lift_le
    rintro _ ⟨j, rfl⟩
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte]
      exact ⟨gA m, by simp [embedS_gA, sA]⟩
    · simp only [hj0, ↓reduceIte]
      set r := j.val - 1
      have hr : r < m := by omega
      have hval : (r : ZMod m).val = r := ZMod.val_natCast_of_lt hr
      refine ⟨gBnat m r, ?_⟩
      simp [embedS_gBnat m r hr, sB, hval]
  exact hsub ⟨betaF m y, rfl⟩

end SurfaceEmbed

end OMA.P_mo_263382

theorem OMA.solution : type_of% @OMA.S_mo_263382.main := by
  classical
  intro g hg X
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, g = m + 1 := ⟨g - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  let Y : Finset OMA.P_mo_263382.S2 := X.image (OMA.P_mo_263382.embedS m)
  obtain ⟨k, hk⟩ := OMA.P_mo_263382.baumslag_S2 Y
  let f : SurfaceGroup (m + 1) →* (OMA.P_mo_263382.rho m).ker :=
    ((OMA.P_mo_263382.phi2 k).comp (OMA.P_mo_263382.embedS m)).codRestrict
      (OMA.P_mo_263382.rho m).ker (OMA.P_mo_263382.rho_phi2_embedS m k)
  let φ : SurfaceGroup (m + 1) →* FreeGroup (Fin (m + 1)) :=
    (OMA.P_mo_263382.betaF m).comp f
  refine ⟨m + 1, hg, φ, ?_, ?_⟩
  · have hβ_surj : Function.Surjective (OMA.P_mo_263382.betaF m) := fun z =>
      ⟨⟨OMA.P_mo_263382.alphaF m z, OMA.P_mo_263382.rho_alphaF m z⟩,
        OMA.P_mo_263382.betaF_alphaF m z⟩
    exact hβ_surj.comp (OMA.P_mo_263382.phi2_embedS_surj_ker m k)
  · intro x hx hx1
    have h1 : OMA.P_mo_263382.embedS m x ≠ 1 := by
      intro heq
      exact hx1 (OMA.P_mo_263382.embedS_injective m (heq.trans (map_one _).symm))
    have h2 : OMA.P_mo_263382.phi2 k (OMA.P_mo_263382.embedS m x) ≠ 1 :=
      hk (OMA.P_mo_263382.embedS m x) (Finset.mem_image_of_mem _ hx) h1
    intro h3
    have h4 : f x = 1 :=
      OMA.P_mo_263382.betaF_injective m (h3.trans (map_one _).symm)
    exact h2 (congr_arg Subtype.val h4)
