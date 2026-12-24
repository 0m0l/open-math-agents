import OMAStatements.S_mo_227900
import Mathlib

open OMA.S_mo_227900

namespace OMA.P_mo_227900

def toQ (a : QNonneg) : ℚ := (a.num : ℚ) / (a.den : ℚ)

lemma den_pos' (a : QNonneg) : (0 : ℚ) < (a.den : ℚ) := by
  exact_mod_cast a.den_pos

lemma qEq_iff (a b : QNonneg) : qEq a b ↔ toQ a = toQ b := by
  unfold qEq toQ
  rw [div_eq_div_iff (den_pos' a).ne' (den_pos' b).ne']
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma qLe_iff (a b : QNonneg) : qLe a b ↔ toQ a ≤ toQ b := by
  unfold qLe toQ
  rw [div_le_div_iff₀ (den_pos' a) (den_pos' b)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma toQ_zero : toQ qZero = 0 := by simp [toQ, qZero]

lemma toQ_one : toQ qOne = 1 := by simp [toQ, qOne]

lemma toQ_nonneg (a : QNonneg) : 0 ≤ toQ a := by
  unfold toQ; positivity

lemma toQ_add (a b : QNonneg) : toQ (qAdd a b) = toQ a + toQ b := by
  have ha := (den_pos' a).ne'
  have hb := (den_pos' b).ne'
  unfold toQ qAdd
  push_cast
  field_simp

lemma toQ_sumQ (g : Nat → QNonneg) (n : Nat) :
    toQ (sumQ n (fun i => g i.val)) = ∑ i ∈ Finset.range n, toQ (g i) := by
  induction n with
  | zero => simp [sumQ, toQ_zero]
  | succ n ih =>
    show toQ (qAdd (sumQ n (fun i => g i.val)) (g n)) = _
    rw [toQ_add, ih, Finset.sum_range_succ]

lemma toQ_powHalf (N : Nat) : toQ (qPowHalf N) = 1 / (2 : ℚ) ^ N := by
  simp [toQ, qPowHalf]

lemma rigid (E : BinStruct) (hwf : WellFoundedStruct E) (hext : Extensional E)
    (f : StructIso E E) (x : Nat) : f.toFun x = x := by
  have hwf' : WellFounded (fun m n : Nat => E m n = true) := hwf
  refine hwf'.induction (C := fun x => f.toFun x = x) x ?_
  intro x ih
  have key : ∀ z, E z (f.toFun x) = E (f.invFun z) x := by
    intro z
    have := f.map_rel (f.invFun z) x
    rw [f.right_inv] at this
    exact this.symm
  apply hext (f.toFun x) x
  intro z
  rw [key]
  cases h : E z x with
  | true =>
    have hz : f.toFun z = z := ih z h
    have h2 := f.left_inv z
    rw [hz] at h2
    rw [h2, h]
  | false =>
    cases h2 : E (f.invFun z) x with
    | false => rfl
    | true =>
      exfalso
      have h3 : f.toFun (f.invFun z) = f.invFun z := ih (f.invFun z) h2
      rw [f.right_inv] at h3
      rw [← h3] at h2
      rw [h] at h2
      exact Bool.false_ne_true h2

lemma empty_perm (E : BinStruct) (g : PermNat) (a : Nat) :
    (∀ y, E (g.invFun y) a = false) ↔ (∀ y, E y a = false) := by
  constructor
  · intro h y
    have := h (g.toFun y)
    rw [g.left_inv] at this
    exact this
  · intro h y; exact h _

lemma swap_lemma (k : Nat) (E : BinStruct) :
    emptySetEvent 0 (logicAct (permSwap 0 k) E) ↔ emptySetEvent k E := by
  have h0 : (permSwap 0 k).invFun 0 = k := by simp [permSwap]
  unfold emptySetEvent logicAct
  rw [h0]
  exact empty_perm E (permSwap 0 k) k

lemma swap_fun (k : Nat) :
    (fun E => emptySetEvent 0 (logicAct (permSwap 0 k) E)) = emptySetEvent k :=
  funext fun E => propext (swap_lemma k E)

lemma wf_irrefl (E : BinStruct) (hwf : WellFoundedStruct E) (i : Nat) : E i i = false := by
  have hwf' : WellFounded (fun m n : Nat => E m n = true) := hwf
  have : ¬ E i i = true :=
    hwf'.induction (C := fun x => ¬ E x x = true) i (fun x ih hx => ih x hx hx)
  cases h : E i i with
  | false => rfl
  | true => exact absurd h this

lemma ack_ctm : IsCTMCode ackermannStruct := by
  refine ⟨?_, ?_, ?_⟩
  · show WellFounded (fun m n : Nat => Nat.testBit n m = true)
    refine Subrelation.wf (r := (· < ·)) ?_ wellFounded_lt
    intro a b h
    have h1 := Nat.ge_two_pow_of_testBit h
    have h2 : a < 2 ^ a := Nat.lt_two_pow_self
    omega
  · intro x y h
    exact Nat.eq_of_testBit_eq h
  · exact ⟨0, fun y => Nat.zero_testBit y⟩

lemma ctm_inv (g : PermNat) (E : BinStruct) (hE : IsCTMCode E) :
    IsCTMCode (logicAct g E) := by
  obtain ⟨hwf, hext, e, he⟩ := hE
  refine ⟨?_, ?_, ?_⟩
  · have hwf' : WellFounded (fun m n : Nat => E m n = true) := hwf
    exact InvImage.wf g.invFun hwf'
  · intro x y h
    have h1 : g.invFun x = g.invFun y := by
      apply hext
      intro z
      have := h (g.toFun z)
      unfold logicAct at this
      rw [g.left_inv] at this
      exact this
    have := congrArg g.toFun h1
    rw [g.right_inv, g.right_inv] at this
    exact this
  · refine ⟨g.toFun e, fun y => ?_⟩
    unfold logicAct
    rw [g.left_inv]
    exact he _

end OMA.P_mo_227900

open OMA.P_mo_227900

theorem OMA.solution : type_of% @OMA.S_mo_227900.main := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨ack_ctm, ctm_inv⟩, ?_, ?_, ?_⟩
  · intro E; rfl
  · intro g h E; rfl
  · intro E₁ E₂
    constructor
    · rintro ⟨g, rfl⟩
      have hmr : ∀ m n, E₁ m n = logicAct g E₁ (g.toFun m) (g.toFun n) := by
        intro m n
        show E₁ m n = E₁ (g.invFun (g.toFun m)) (g.invFun (g.toFun n))
        rw [g.left_inv, g.left_inv]
      exact ⟨{ toPermNat := g, map_rel := hmr }⟩
    · rintro ⟨f⟩
      refine ⟨f.toPermNat, ?_⟩
      funext m n
      show E₁ (f.invFun m) (f.invFun n) = E₂ m n
      rw [f.map_rel, f.right_inv, f.right_inv]
  · exact rigid
  · intro E₁ E₂ hwf1 hext1 _ _ f₁ f₂ x
    let h : StructIso E₁ E₁ :=
      { toFun := fun n => f₂.invFun (f₁.toFun n)
        invFun := fun n => f₁.invFun (f₂.toFun n)
        left_inv := fun n => by
          show f₁.invFun (f₂.toFun (f₂.invFun (f₁.toFun n))) = n
          rw [f₂.right_inv, f₁.left_inv]
        right_inv := fun n => by
          show f₂.invFun (f₁.toFun (f₁.invFun (f₂.toFun n))) = n
          rw [f₁.right_inv, f₂.left_inv]
        map_rel := fun m n => by
          show E₁ m n = E₁ (f₂.invFun (f₁.toFun m)) (f₂.invFun (f₁.toFun n))
          rw [f₂.map_rel (f₂.invFun (f₁.toFun m)) (f₂.invFun (f₁.toFun n)), f₂.right_inv,
            f₂.right_inv, f₁.map_rel] }
    have hx : f₂.invFun (f₁.toFun x) = x := rigid E₁ hwf1 hext1 h x
    have := congrArg f₂.toFun hx
    rw [f₂.right_inv] at this
    exact this
  · -- Part 3
    intro X hX _hinv
    have huniq : ∀ j k E, X E → emptySetEvent j E → emptySetEvent k E → j = k :=
      fun j k E hE hj hk => (hX E hE).2.1 j k (fun z => by rw [hj z, hk z])
    have hex : ∀ E, X E → ∃ k, emptySetEvent k E := fun E hE => (hX E hE).2.2
    refine ⟨huniq, hex, swap_lemma, ?_⟩
    intro μ hμ
    have hc : ∀ k, toQ (μ.val (emptySetEvent k)) = toQ (μ.val (emptySetEvent 0)) := by
      intro k
      have h := (qEq_iff _ _).1 (hμ (permSwap 0 k) (emptySetEvent 0))
      rw [swap_fun k] at h
      exact h
    have hX1 : toQ (μ.val X) = 1 := by rw [← toQ_one]; exact (qEq_iff _ _).1 μ.val_X
    rcases (toQ_nonneg (μ.val (emptySetEvent 0))).eq_or_lt with h0 | hpos
    · have := μ.countable_zero emptySetEvent hex (fun k => by
        rw [qEq_iff, toQ_zero, hc k]; exact h0.symm)
      rw [qEq_iff, toQ_zero, hX1] at this
      exact one_ne_zero this
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / toQ (μ.val (emptySetEvent 0)))
      have hd := μ.disjoint_fin_sum N emptySetEvent
        (fun j k E _ _ hE hj hk => huniq j k E hE hj hk)
      have hm : qLe (μ.val (fun E => ∃ k, k < N ∧ emptySetEvent k E)) (μ.val X) :=
        μ.mono (fun E hE _ => hE)
      rw [qLe_iff, hX1] at hm
      have hs : toQ (sumQ N (fun i => μ.val (emptySetEvent i.val))) =
          ∑ i ∈ Finset.range N, toQ (μ.val (emptySetEvent i)) :=
        toQ_sumQ (fun k => μ.val (emptySetEvent k)) N
      rw [qEq_iff, hs, Finset.sum_congr rfl (fun k _ => hc k), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hd
      rw [hd] at hm
      rw [div_lt_iff₀ hpos] at hN
      linarith
  · -- Part 4
    intro μ hb
    have hle : ∀ N, toQ (μ.val IsCTMCode) ≤ 1 / (2 : ℚ) ^ N := by
      intro N
      have h1 : qLe (μ.val IsCTMCode) (μ.val (noSelfLoopUpTo N)) :=
        μ.mono (fun E _ hE i _ => wf_irrefl E hE.1 i)
      rw [qLe_iff] at h1
      have h2 := (qLe_iff _ _).1 (hb N)
      rw [toQ_powHalf] at h2
      linarith
    rw [qEq_iff, toQ_zero]
    by_contra hne
    have hpos : 0 < toQ (μ.val IsCTMCode) :=
      lt_of_le_of_ne (toQ_nonneg _) (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / toQ (μ.val IsCTMCode))
    have h2 : (N : ℚ) < (2 : ℚ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self : N < 2 ^ N)
    have h1 := hle N
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ hpos] at hN
    nlinarith
  · -- Part 5
    have h0 : emptySetEvent 0 ackermannStruct := fun y => Nat.zero_testBit y
    have h1 : ¬ emptySetEvent 1 ackermannStruct := by
      intro h
      have := h 0
      revert this
      decide
    refine ⟨{ val := fun A => if A ackermannStruct then qOne else qZero,
              val_X := ?_, mono := ?_, disjoint_fin_sum := ?_, countable_zero := ?_ },
            ?_, ?_, ?_⟩
    · try dsimp only
      rw [if_pos ack_ctm]
      simp [qEq, qOne]
    · intro A B hAB
      try dsimp only
      by_cases hA : A ackermannStruct
      · rw [if_pos hA, if_pos (hAB _ ack_ctm hA)]
        simp [qLe, qOne]
      · rw [if_neg hA]
        simp [qLe, qZero]
    · intro N A hd
      try dsimp only
      have hs : toQ (sumQ N (fun i => if A i.val ackermannStruct then qOne else qZero)) =
          ∑ i ∈ Finset.range N, toQ (if A i ackermannStruct then qOne else qZero) :=
        toQ_sumQ (fun k => if A k ackermannStruct then qOne else qZero) N
      rw [qEq_iff, hs]
      by_cases h : ∃ k, k < N ∧ A k ackermannStruct
      · obtain ⟨k, hk, hAk⟩ := h
        rw [if_pos ⟨k, hk, hAk⟩]
        have hsum : ∑ i ∈ Finset.range N, toQ (if A i ackermannStruct then qOne else qZero) =
            toQ (if A k ackermannStruct then qOne else qZero) := by
          apply Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)
          intro j hj hjk
          rw [if_neg, toQ_zero]
          intro hAj
          exact hjk (hd j k _ (Finset.mem_range.1 hj) hk ack_ctm hAj hAk)
        rw [hsum, if_pos hAk]
      · rw [if_neg h, toQ_zero]
        symm
        apply Finset.sum_eq_zero
        intro i hi
        rw [if_neg (fun hAi => h ⟨i, Finset.mem_range.1 hi, hAi⟩), toQ_zero]
    · intro A hcov hz
      exfalso
      obtain ⟨k, hk⟩ := hcov _ ack_ctm
      have := hz k
      try dsimp only at this
      rw [if_pos hk] at this
      simp [qEq, qOne, qZero] at this
    · dsimp only
      rw [if_pos h0]
      simp [qEq, qOne]
    · dsimp only
      rw [if_neg h1]
      simp [qEq, qZero]
    · intro hinv
      have := hinv (permSwap 0 1) (emptySetEvent 0)
      rw [swap_fun 1] at this
      try dsimp only at this
      rw [if_neg h1, if_pos h0] at this
      simp [qEq, qOne, qZero] at this
