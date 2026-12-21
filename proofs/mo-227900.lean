import OMAStatements.S_mo_227900

namespace OMA.S_mo_227900

open Classical

/-! ### Part 1: Logic Action, Orbit-Isomorphism, and Mostowski Rigidity -/

private theorem part1_id (E : BinStruct) : logicAct permId E = E := rfl

private theorem part1_comp (g h : PermNat) (E : BinStruct) :
    logicAct (permComp g h) E = logicAct g (logicAct h E) := rfl

private theorem part1_orbit_iso (E₁ E₂ : BinStruct) :
    (∃ g : PermNat, logicAct g E₁ = E₂) ↔ Nonempty (StructIso E₁ E₂) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨{
      toPermNat := g
      map_rel := fun m n => by
        dsimp only [logicAct]
        rw [g.left_inv, g.left_inv] }⟩
  · rintro ⟨f⟩
    refine ⟨f.toPermNat, ?_⟩
    funext m n
    dsimp only [logicAct]
    rw [f.map_rel, f.right_inv, f.right_inv]

private theorem part1_rigid (E : BinStruct) (hwf : WellFoundedStruct E) (hext : Extensional E)
    (f : StructIso E E) (x : Nat) : f.toFun x = x := by
  induction x using hwf.induction with
  | h y ih =>
  apply hext
  intro z
  have h1 : E z (f.toFun y) = E (f.invFun z) y := by
    rw [f.map_rel (f.invFun z) y, f.right_inv]
  rw [h1]
  cases h : E (f.invFun z) y
  · cases h2 : E z y
    · rfl
    · have hf : f.toFun z = z := ih z h2
      have h3 := f.map_rel z y
      rw [h2, hf] at h3
      have h4 : E (f.invFun z) y = E z (f.toFun y) := h1.symm
      rw [h] at h4
      rw [← h4] at h3
      exact Bool.noConfusion h3
  · have hf : f.toFun (f.invFun z) = f.invFun z := ih (f.invFun z) h
    rw [f.right_inv] at hf
    rw [hf]
    exact h.symm

private theorem part1_unique_iso (E₁ E₂ : BinStruct)
    (hwf₁ : WellFoundedStruct E₁) (hext₁ : Extensional E₁)
    (_hwf₂ : WellFoundedStruct E₂) (_hext₂ : Extensional E₂)
    (f₁ f₂ : StructIso E₁ E₂) (x : Nat) : f₁.toFun x = f₂.toFun x := by
  let g : StructIso E₁ E₁ :=
    { toFun := fun n => f₂.invFun (f₁.toFun n)
      invFun := fun n => f₁.invFun (f₂.toFun n)
      left_inv := fun n => by rw [f₂.right_inv, f₁.left_inv]
      right_inv := fun n => by rw [f₁.right_inv, f₂.left_inv]
      map_rel := fun m n => by
        rw [f₁.map_rel m n, f₂.map_rel (f₂.invFun (f₁.toFun m)) (f₂.invFun (f₁.toFun n)),
          f₂.right_inv, f₂.right_inv] }
  have hfix : f₂.invFun (f₁.toFun x) = x := part1_rigid E₁ hwf₁ hext₁ g x
  have h := congrArg f₂.toFun hfix
  rwa [f₂.right_inv] at h

/-! ### Part 2: Ackermann's `(V_ω, ∈)` and `S_∞`-Invariance -/

private theorem ackermann_lt_of_testBit {m n : Nat} (h : Nat.testBit n m = true) : m < n := by
  have h1 : 2 ^ m ≤ n := Classical.byContradiction fun hlt => by
    have hlt' : n < 2 ^ m := Nat.lt_of_not_le hlt
    have hdiv : n / 2 ^ m = 0 := Nat.div_eq_of_lt hlt'
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
  have h2 : m < 2 ^ m := Nat.lt_two_pow_self
  exact Nat.lt_of_lt_of_le h2 h1

private theorem part2_ackermann : IsCTMCode ackermannStruct := by
  refine ⟨?_, ?_, ?_⟩
  · exact Subrelation.wf (fun {m n} h => ackermann_lt_of_testBit h) Nat.lt_wfRel.wf
  · intro x y hxy
    exact Nat.eq_of_testBit_eq hxy
  · exact ⟨0, fun y => Nat.zero_testBit y⟩

private theorem part2_inv (g : PermNat) (E : BinStruct) (hE : IsCTMCode E) :
    IsCTMCode (logicAct g E) := by
  rcases hE with ⟨hwf, hext, ⟨e, he⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · exact InvImage.wf g.invFun hwf
  · intro x y hxy
    have h1 : ∀ z, E z (g.invFun x) = E z (g.invFun y) := by
      intro z
      have hz := hxy (g.toFun z)
      dsimp only [logicAct] at hz
      rwa [g.left_inv] at hz
    have h2 : g.invFun x = g.invFun y := hext _ _ h1
    have h3 := congrArg g.toFun h2
    rwa [g.right_inv, g.right_inv] at h3
  · refine ⟨g.toFun e, fun y => ?_⟩
    dsimp only [logicAct]
    rw [g.left_inv]
    exact he (g.invFun y)

/-! ### Part 3: Impossibility of `S_∞`-Invariant Probability Measure on CTM Codes -/

private theorem qEq_refl (a : QNonneg) : qEq a a := rfl

private theorem qEq_symm {a b : QNonneg} (h : qEq a b) : qEq b a := h.symm

private theorem qEq_trans {a b c : QNonneg} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  unfold qEq at *
  have h : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.den_pos h

private theorem qLe_of_qEq_left {a b c : QNonneg} (hab : qEq a b) (hbc : qLe b c) : qLe a c := by
  unfold qEq qLe at *
  have h : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h b.den_pos

private theorem qLe_of_qEq_right {a b c : QNonneg} (hab : qLe a b) (hbc : qEq b c) : qLe a c := by
  unfold qEq qLe at *
  have h : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h b.den_pos

private theorem qLe_trans {a b c : QNonneg} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  unfold qLe at *
  have h : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h b.den_pos

private theorem qAdd_congr {a₁ a₂ b₁ b₂ : QNonneg} (ha : qEq a₁ a₂) (hb : qEq b₁ b₂) :
    qEq (qAdd a₁ b₁) (qAdd a₂ b₂) := by
  unfold qEq qAdd at *
  dsimp only
  calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
        rw [Nat.add_mul]
        congr 1
        · ac_rfl
        · ac_rfl
    _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
        rw [ha, hb]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        rw [Nat.add_mul]
        congr 1
        · ac_rfl
        · ac_rfl

private theorem sumQ_const (N : Nat) (q : QNonneg) (f : Fin N → QNonneg)
    (hf : ∀ i, qEq (f i) q) :
    qEq (sumQ N f) ⟨N * q.num, q.den, q.den_pos⟩ := by
  induction N with
  | zero =>
    unfold qEq sumQ qZero
    simp
  | succ k ih =>
    dsimp only [sumQ]
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)
    have h2 := qAdd_congr h1 (hf ⟨k, Nat.lt_succ_self k⟩)
    refine qEq_trans h2 ?_
    unfold qEq qAdd
    dsimp only
    rw [Nat.succ_mul]
    rw [Nat.add_mul, Nat.add_mul]
    congr 1
    · rw [Nat.mul_assoc]
    · rw [Nat.mul_assoc]

private theorem part3 (X : BinStruct → Prop)
    (hX : ∀ E, X E → IsCTMCode E)
    (_hXinv : ∀ (g : PermNat) (E : BinStruct), X E → X (logicAct g E)) :
    (∀ j k E, X E → emptySetEvent j E → emptySetEvent k E → j = k) ∧
    (∀ E, X E → ∃ k, emptySetEvent k E) ∧
    (∀ k E, emptySetEvent 0 (logicAct (permSwap 0 k) E) ↔ emptySetEvent k E) ∧
    (∀ μ : ProbMeasure X, ¬ IsPermInvariant μ) := by
  have hdisj : ∀ j k E, X E → emptySetEvent j E → emptySetEvent k E → j = k := by
    intro j k E hXE hj hk
    exact (hX E hXE).2.1 j k (fun z => by rw [hj z, hk z])
  have hcov : ∀ E, X E → ∃ k, emptySetEvent k E := fun E hXE => (hX E hXE).2.2
  have hswap : ∀ k E, emptySetEvent 0 (logicAct (permSwap 0 k) E) ↔ emptySetEvent k E := by
    intro k E
    constructor
    · intro h y
      have hy := h ((permSwap 0 k).toFun y)
      dsimp only [logicAct] at hy
      rw [(permSwap 0 k).left_inv] at hy
      have h0 : (permSwap 0 k).invFun 0 = k := by simp [permSwap]
      rwa [h0] at hy
    · intro h y
      dsimp only [logicAct]
      have h0 : (permSwap 0 k).invFun 0 = k := by simp [permSwap]
      rw [h0]
      exact h ((permSwap 0 k).invFun y)
  refine ⟨hdisj, hcov, hswap, fun μ hinv => ?_⟩
  have hval_eq : ∀ k : Nat, qEq (μ.val (emptySetEvent k)) (μ.val (emptySetEvent 0)) := by
    intro k
    have h1 := hinv (permSwap 0 k) (emptySetEvent 0)
    have h2 : (fun E => emptySetEvent 0 (logicAct (permSwap 0 k) E)) = emptySetEvent k := by
      funext E; exact propext (hswap k E)
    rw [h2] at h1
    exact h1
  have hzero : qEq (μ.val (emptySetEvent 0)) qZero := by
    let q := μ.val (emptySetEvent 0)
    exact Classical.byContradiction fun hne => by
      unfold qEq qZero at hne
      have hpos : 0 < q.num := by
        cases hq : q.num with
        | zero => exact absurd (by simp [q, hq]) hne
        | succ _ => exact Nat.zero_lt_succ _
      let N := q.den + 1
      have hsum := μ.disjoint_fin_sum N emptySetEvent (fun j k E _ _ hXE hj hk => hdisj j k E hXE hj hk)
      have hconst := sumQ_const N q (fun i => μ.val (emptySetEvent i.val)) (fun i => hval_eq i.val)
      have hle1 : qLe (μ.val (fun E => ∃ k, k < N ∧ emptySetEvent k E)) (μ.val X) :=
        μ.mono (fun E hXE _ => hXE)
      have hle2 : qLe (μ.val (fun E => ∃ k, k < N ∧ emptySetEvent k E)) qOne :=
        qLe_of_qEq_right hle1 μ.val_X
      have hle3 : qLe ⟨N * q.num, q.den, q.den_pos⟩ qOne :=
        qLe_of_qEq_left (qEq_symm (qEq_trans hsum hconst)) hle2
      unfold qLe qOne at hle3
      dsimp only at hle3
      have hN : N * 1 ≤ N * q.num := Nat.mul_le_mul_left N hpos
      omega
  have hall_zero : ∀ k, qEq (μ.val (emptySetEvent k)) qZero :=
    fun k => qEq_trans (hval_eq k) hzero
  have hXzero : qEq (μ.val X) qZero := μ.countable_zero emptySetEvent hcov hall_zero
  have h10 : qEq qOne qZero := qEq_trans (qEq_symm μ.val_X) hXzero
  unfold qEq qOne qZero at h10
  simp at h10

/-! ### Part 4: Vanishing Under Bernoulli / Product-Bound Measures -/

private theorem wf_irrefl {E : BinStruct} (hwf : WellFoundedStruct E) (i : Nat) :
    E i i = false := by
  cases h : E i i
  · rfl
  · exfalso
    have hacc := hwf.apply i
    induction hacc with
    | intro x _ ih =>
      exact ih x h h

private theorem part4 (μ : ProbMeasure (fun _ : BinStruct => True))
    (hbound : ∀ N : Nat, qLe (μ.val (noSelfLoopUpTo N)) (qPowHalf N)) :
    qEq (μ.val IsCTMCode) qZero := by
  let q := μ.val IsCTMCode
  unfold qEq qZero
  have hle : ∀ N : Nat, q.num * 2 ^ N ≤ q.den := by
    intro N
    have h1 : qLe q (μ.val (noSelfLoopUpTo N)) :=
      μ.mono (fun E _ hE i _ => wf_irrefl hE.1 i)
    have h2 : qLe q (qPowHalf N) := qLe_trans h1 (hbound N)
    unfold qLe qPowHalf at h2
    dsimp only at h2
    simpa [Nat.one_mul] using h2
  cases hq : q.num with
  | zero => simp
  | succ m =>
    exfalso
    have hN := hle (q.den + 1)
    rw [hq] at hN
    have h1 : q.den + 1 < 2 ^ (q.den + 1) := Nat.lt_two_pow_self
    have h2 : 1 * 2 ^ (q.den + 1) ≤ (m + 1) * 2 ^ (q.den + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le m))
    omega

/-! ### Part 5: Non-Invariant Probability Measure on `IsCTMCode` -/

private noncomputable def diracAckermann : ProbMeasure IsCTMCode where
  val A := if A ackermannStruct then qOne else qZero
  val_X := by simp [part2_ackermann, qEq]
  mono {A B} hAB := by
    by_cases hA : A ackermannStruct
    · have hB : B ackermannStruct := hAB ackermannStruct part2_ackermann hA
      simp [hA, hB, qLe]
    · simp [hA, qLe, qZero]
  disjoint_fin_sum N A hdisj := by
    induction N with
    | zero => simp [sumQ, qEq]
    | succ k ih =>
      have hdisj' : ∀ j l E, j < k → l < k → IsCTMCode E → A j E → A l E → j = l :=
        fun j l E hj hl => hdisj j l E (Nat.lt_succ_of_lt hj) (Nat.lt_succ_of_lt hl)
      have ih' := ih hdisj'
      dsimp only [sumQ]
      by_cases hk : A k ackermannStruct
      · have hnone : ¬ (∃ j, j < k ∧ A j ackermannStruct) := by
          rintro ⟨j, hjk, hj⟩
          have heq := hdisj j k ackermannStruct (Nat.lt_succ_of_lt hjk) (Nat.lt_succ_self k)
            part2_ackermann hj hk
          omega
        have hex : ∃ j, j < k + 1 ∧ A j ackermannStruct := ⟨k, Nat.lt_succ_self k, hk⟩
        rw [if_neg hnone] at ih'
        rw [if_pos hex, if_pos hk]
        have hsum : qEq (qAdd (sumQ k (fun i => if A i.val ackermannStruct then qOne else qZero)) qOne)
            (qAdd qZero qOne) := qAdd_congr (qEq_symm ih') (qEq_refl qOne)
        exact qEq_symm (qEq_trans hsum (by unfold qEq qAdd qZero qOne; simp))
      · have heq_ex : (∃ j, j < k + 1 ∧ A j ackermannStruct) ↔ (∃ j, j < k ∧ A j ackermannStruct) := by
          constructor
          · rintro ⟨j, hjk, hj⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
            · exact ⟨j, hlt, hj⟩
            · exact absurd hj hk
          · rintro ⟨j, hjk, hj⟩
            exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
        rw [if_neg hk]
        by_cases hex : ∃ j, j < k ∧ A j ackermannStruct
        · have hex' : ∃ j, j < k + 1 ∧ A j ackermannStruct := heq_ex.mpr hex
          rw [if_pos hex] at ih'
          rw [if_pos hex']
          have hsum : qEq (qAdd (sumQ k (fun i => if A i.val ackermannStruct then qOne else qZero)) qZero)
              (qAdd qOne qZero) := qAdd_congr (qEq_symm ih') (qEq_refl qZero)
          exact qEq_symm (qEq_trans hsum (by unfold qEq qAdd qZero qOne; simp))
        · have hex' : ¬ (∃ j, j < k + 1 ∧ A j ackermannStruct) := fun h => hex (heq_ex.mp h)
          rw [if_neg hex] at ih'
          rw [if_neg hex']
          have hsum : qEq (qAdd (sumQ k (fun i => if A i.val ackermannStruct then qOne else qZero)) qZero)
              (qAdd qZero qZero) := qAdd_congr (qEq_symm ih') (qEq_refl qZero)
          exact qEq_symm (qEq_trans hsum (by unfold qEq qAdd qZero; simp))
  countable_zero A hcov hzero := by
    obtain ⟨k, hk⟩ := hcov ackermannStruct part2_ackermann
    have hz := hzero k
    rw [if_pos hk] at hz
    unfold qEq qOne qZero at hz
    simp at hz

private theorem part5 :
    ∃ μ : ProbMeasure IsCTMCode,
      qEq (μ.val (emptySetEvent 0)) qOne ∧
      qEq (μ.val (emptySetEvent 1)) qZero ∧
      ¬ IsPermInvariant μ := by
  refine ⟨diracAckermann, ?_, ?_, ?_⟩
  · have h0 : emptySetEvent 0 ackermannStruct := fun y => Nat.zero_testBit y
    dsimp only [diracAckermann]
    rw [if_pos h0]; exact qEq_refl qOne
  · have h1 : ¬ emptySetEvent 1 ackermannStruct := by
      intro h
      have h0 := h 0
      dsimp only [ackermannStruct] at h0
      exact Bool.noConfusion h0
    dsimp only [diracAckermann]
    rw [if_neg h1]; exact qEq_refl qZero
  · intro hinv
    have h := hinv (permSwap 0 1) (emptySetEvent 0)
    have h0 : emptySetEvent 0 ackermannStruct := fun y => Nat.zero_testBit y
    have h1 : ¬ emptySetEvent 0 (logicAct (permSwap 0 1) ackermannStruct) := by
      intro h'
      have h'' := h' 1
      dsimp only [logicAct, permSwap, ackermannStruct] at h''
      simp at h''
    dsimp only [diracAckermann] at h
    rw [if_pos h0, if_neg h1] at h
    unfold qEq qOne qZero at h
    simp at h

end OMA.S_mo_227900

theorem OMA.solution : type_of% @OMA.S_mo_227900.main :=
  ⟨⟨OMA.S_mo_227900.part1_id,
    OMA.S_mo_227900.part1_comp,
    OMA.S_mo_227900.part1_orbit_iso,
    OMA.S_mo_227900.part1_rigid,
    OMA.S_mo_227900.part1_unique_iso⟩,
   ⟨OMA.S_mo_227900.part2_ackermann,
    OMA.S_mo_227900.part2_inv⟩,
   OMA.S_mo_227900.part3,
   OMA.S_mo_227900.part4,
   OMA.S_mo_227900.part5⟩
