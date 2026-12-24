import OMAStatements.S_mo_61977

namespace OMA.S_mo_61977

/-! ### Section 1: Commutative Ring and R-Module Algebra -/

private theorem cr_add_zero {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (x : R) : add x z = x := by
  rw [hR.2.1, hR.2.2.1]

private theorem cr_add_neg {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (x : R) : add x (neg x) = z := by
  rw [hR.2.1, hR.2.2.2.1]

private theorem cr_add_left_cancel {R : Type} {z o : R} {add : R → R → R} {neg : R → R}
    {mul : R → R → R} (hR : IsCommRing R z o add neg mul) {a b c : R}
    (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← hR.1, ← hR.1, hR.2.2.2.1, hR.2.2.1, hR.2.2.1] at h1
  exact h1

private theorem cr_neg_zero {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) : neg z = z := by
  apply cr_add_left_cancel hR (a := z)
  rw [cr_add_neg hR, hR.2.2.1]

private theorem cr_neg_neg {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (x : R) : neg (neg x) = x := by
  apply cr_add_left_cancel hR (a := neg x)
  rw [cr_add_neg hR, hR.2.2.2.1]

private theorem cr_neg_add {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (x y : R) : neg (add x y) = add (neg x) (neg y) := by
  apply cr_add_left_cancel hR (a := add x y)
  rw [cr_add_neg hR, hR.1, ← hR.1 y, hR.2.1 y (neg x), hR.1 (neg x),
      ← hR.1 x, cr_add_neg hR, hR.2.2.1, cr_add_neg hR]

private theorem cr_add4 {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [hR.1 a, ← hR.1 b, hR.2.1 b c, hR.1 c, ← hR.1 a]

private theorem cr_mul_one {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (x : R) : mul x o = x := by
  rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1]

private theorem cr_mul_zero {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (x : R) : mul x z = z := by
  have h : add (mul x z) (mul x z) = add (mul x z) z := by
    rw [← hR.2.2.2.2.2.2.2, hR.2.2.1, cr_add_zero hR]
  exact cr_add_left_cancel hR h

private theorem cr_zero_mul {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (x : R) : mul z x = z := by
  rw [hR.2.2.2.2.2.1, cr_mul_zero hR]

private theorem cr_add_mul {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (x y w : R) :
    mul (add x y) w = add (mul x w) (mul y w) := by
  rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.1 w x, hR.2.2.2.2.2.1 w y]

private theorem cr_mul_neg {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (x y : R) : mul x (neg y) = neg (mul x y) := by
  apply cr_add_left_cancel hR (a := mul x y)
  rw [← hR.2.2.2.2.2.2.2, cr_add_neg hR, cr_mul_zero hR, cr_add_neg hR]

private theorem cr_neg_mul {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (x y : R) : mul (neg x) y = neg (mul x y) := by
  rw [hR.2.2.2.2.2.1, cr_mul_neg hR, hR.2.2.2.2.2.1]

private theorem cr_mul_left_comm {R : Type} {z o : R} {add : R → R → R} {neg : R → R}
    {mul : R → R → R} (hR : IsCommRing R z o add neg mul) (x y w : R) :
    mul x (mul y w) = mul y (mul x w) := by
  rw [← hR.2.2.2.2.1, hR.2.2.2.2.2.1 x y, hR.2.2.2.2.1]

private theorem cr_eq_of_sub_eq_zero {R : Type} {z o : R} {add : R → R → R} {neg : R → R}
    {mul : R → R → R} (hR : IsCommRing R z o add neg mul) {x y : R}
    (h : add x (neg y) = z) : x = y := by
  have h1 := congrArg (fun t => add t y) h
  rw [hR.1, hR.2.2.2.1, cr_add_zero hR, hR.2.2.1] at h1
  exact h1

private theorem rpow_ne_zero {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hDom : IsIntegralDomain R z o add neg mul) {x : R} (hx : x ≠ z) (n : Nat) :
    rpow o mul x n ≠ z := by
  induction n with
  | zero => exact hDom.2.1
  | succ k ih =>
    intro h0
    rcases hDom.2.2 _ _ h0 with h1 | h2
    · exact ih h1
    · exact hx h2

private theorem rm_add_zero {R V : Type} {o : R} {addR mulR : R → R → R}
    {zV : V} {addV : V → V → V} {negV : V → V} {smul : R → V → V}
    (hV : IsRModule R o addR mulR V zV addV negV smul) (v : V) : addV v zV = v := by
  rw [hV.2.1, hV.2.2.1]

private theorem rm_add_neg {R V : Type} {o : R} {addR mulR : R → R → R}
    {zV : V} {addV : V → V → V} {negV : V → V} {smul : R → V → V}
    (hV : IsRModule R o addR mulR V zV addV negV smul) (v : V) : addV v (negV v) = zV := by
  rw [hV.2.1, hV.2.2.2.1]

private theorem rm_add_left_cancel {R V : Type} {o : R} {addR mulR : R → R → R}
    {zV : V} {addV : V → V → V} {negV : V → V} {smul : R → V → V}
    (hV : IsRModule R o addR mulR V zV addV negV smul) {u v w : V}
    (h : addV u v = addV u w) : v = w := by
  have h1 := congrArg (addV (negV u)) h
  rw [← hV.1, ← hV.1, hV.2.2.2.1, hV.2.2.1, hV.2.2.1] at h1
  exact h1

private theorem rm_neg_zero {R V : Type} {o : R} {addR mulR : R → R → R}
    {zV : V} {addV : V → V → V} {negV : V → V} {smul : R → V → V}
    (hV : IsRModule R o addR mulR V zV addV negV smul) : negV zV = zV := by
  apply rm_add_left_cancel hV (u := zV)
  rw [rm_add_neg hV, hV.2.2.1]

private theorem rm_neg_add {R V : Type} {o : R} {addR mulR : R → R → R}
    {zV : V} {addV : V → V → V} {negV : V → V} {smul : R → V → V}
    (hV : IsRModule R o addR mulR V zV addV negV smul) (u v : V) :
    negV (addV u v) = addV (negV u) (negV v) := by
  apply rm_add_left_cancel hV (u := addV u v)
  rw [rm_add_neg hV, hV.1, ← hV.1 v, hV.2.1 v (negV u), hV.1 (negV u),
      ← hV.1 u, rm_add_neg hV, hV.2.2.1, rm_add_neg hV]

private theorem rm_add4 {R V : Type} {o : R} {addR mulR : R → R → R}
    {zV : V} {addV : V → V → V} {negV : V → V} {smul : R → V → V}
    (hV : IsRModule R o addR mulR V zV addV negV smul) (a b c d : V) :
    addV (addV a b) (addV c d) = addV (addV a c) (addV b d) := by
  rw [hV.1 a, ← hV.1 b, hV.2.1 b c, hV.1 c, ← hV.1 a]

private theorem rm_zero_smul {R V : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zV : V} {addV : V → V → V} {negV : V → V} {smul : R → V → V}
    (hR : IsCommRing R z o addR negR mulR)
    (hV : IsRModule R o addR mulR V zV addV negV smul) (v : V) : smul z v = zV := by
  have h : addV (smul z v) (smul z v) = addV (smul z v) zV := by
    rw [← hV.2.2.2.2.2.1, hR.2.2.1, rm_add_zero hV]
  exact rm_add_left_cancel hV h

private theorem rm_smul_zero {R V : Type} {o : R} {addR mulR : R → R → R}
    {zV : V} {addV : V → V → V} {negV : V → V} {smul : R → V → V}
    (hV : IsRModule R o addR mulR V zV addV negV smul) (a : R) : smul a zV = zV := by
  have h : addV (smul a zV) (smul a zV) = addV (smul a zV) zV := by
    rw [← hV.2.2.2.2.1, hV.2.2.1, rm_add_zero hV]
  exact rm_add_left_cancel hV h

private theorem rm_neg_smul {R V : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zV : V} {addV : V → V → V} {negV : V → V} {smul : R → V → V}
    (hR : IsCommRing R z o addR negR mulR)
    (hV : IsRModule R o addR mulR V zV addV negV smul) (a : R) (v : V) :
    smul (negR a) v = negV (smul a v) := by
  apply rm_add_left_cancel hV (u := smul a v)
  rw [← hV.2.2.2.2.2.1, cr_add_neg hR, rm_zero_smul hR hV, rm_add_neg hV]

private theorem act_zero {R g M : Type} {o : R} {addR mulR : R → R → R}
    {addg : g → g → g} {smulg : R → g → g} {br : g → g → g}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M} {act : g → M → M}
    (hM : IsLieModule o addR mulR addg smulg br zM addM negM smulM act) (x : g) :
    act x zM = zM := by
  have h : addM (act x zM) (act x zM) = addM (act x zM) zM := by
    rw [← hM.2.2.2.1, hM.1.2.2.1, rm_add_zero hM.1]
  exact rm_add_left_cancel hM.1 h

private theorem act_neg {R g M : Type} {o : R} {addR mulR : R → R → R}
    {addg : g → g → g} {smulg : R → g → g} {br : g → g → g}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M} {act : g → M → M}
    (hM : IsLieModule o addR mulR addg smulg br zM addM negM smulM act) (x : g) (v : M) :
    act x (negM v) = negM (act x v) := by
  apply rm_add_left_cancel hM.1 (u := act x v)
  rw [← hM.2.2.2.1, rm_add_neg hM.1, act_zero hM, rm_add_neg hM.1]

/-! ### Section 2: Part 1 — General Lie-Algebraic qDS / Whittaker Reduction -/

private theorem part1_qds_general :
    ∀ (R g M : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
      (addg : g → g → g) (smulg : R → g → g) (br : g → g → g)
      (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
      (act : g → M → M) (m : g → Prop) (chi : g → R),
      IsCommRing R z o addR negR mulR →
      IsLieModule o addR mulR addg smulg br zM addM negM smulM act →
      IsWhittakerVec smulM act m chi zM ∧
      (∀ u v, IsWhittakerVec smulM act m chi u → IsWhittakerVec smulM act m chi v →
              IsWhittakerVec smulM act m chi (addM u v)) ∧
      (∀ a u, IsWhittakerVec smulM act m chi u →
              IsWhittakerVec smulM act m chi (smulM a u)) ∧
      (∀ (N : Type) (addN : N → N → N) (smulN : R → N → N) (actN : g → N → N) (phi : M → N),
         IsLieModuleHom addM smulM act addN smulN actN phi →
         ∀ v, IsWhittakerVec smulM act m chi v → IsWhittakerVec smulN actN m chi (phi v)) ∧
      (∀ (C : M → M), IsLieModuleHom addM smulM act addM smulM act C →
         ∀ v, IsWhittakerVec smulM act m chi v → IsWhittakerVec smulM act m chi (C v)) ∧
      (∀ (v : M), IsWhittakerVec smulM act m chi v →
         ∀ (x : g), m x → ∀ (n : Nat), iterOp (act x) n v = smulM (rpow o mulR (chi x) n) v) ∧
      (IsIntegralDomain R z o addR negR mulR →
       (∀ (c : R) (w : M), smulM c w = zM → c = z ∨ w = zM) →
       (∀ (v : M) (x : g) (n : Nat),
          m x → chi x ≠ z → IsWhittakerVec smulM act m chi v →
          iterOp (act x) n v = zM → v = zM) ∧
       (∀ (eta : g → R) (x : g) (v : M),
          m x → chi x ≠ eta x →
          IsWhittakerVec smulM act m chi v →
          IsWhittakerVec smulM act m eta v → v = zM)) := by
  intro R g M z o addR negR mulR addg smulg br zM addM negM smulM act m chi hR hM
  have hIter : ∀ (v : M), IsWhittakerVec smulM act m chi v →
      ∀ (x : g), m x → ∀ (n : Nat), iterOp (act x) n v = smulM (rpow o mulR (chi x) n) v := by
    intro v hv x hx n
    induction n with
    | zero => simp only [iterOp, rpow, hM.1.2.2.2.2.2.2.2]
    | succ k ih =>
      simp only [iterOp, ih, hM.2.2.2.2.1, hv x hx, ← hM.1.2.2.2.2.2.2.1, rpow]
  have hFunc : ∀ (N : Type) (addN : N → N → N) (smulN : R → N → N) (actN : g → N → N) (phi : M → N),
      IsLieModuleHom addM smulM act addN smulN actN phi →
      ∀ v, IsWhittakerVec smulM act m chi v → IsWhittakerVec smulN actN m chi (phi v) := by
    intro N addN smulN actN phi hphi v hv x hx
    rw [← hphi.2, hv x hx, hphi.1.2]
  refine ⟨?_, ?_, ?_, hFunc, hFunc M addM smulM act, hIter, ?_⟩
  · intro x _
    rw [act_zero hM, rm_smul_zero hM.1]
  · intro u v hu hv x hx
    rw [hM.2.2.2.1, hu x hx, hv x hx, hM.1.2.2.2.2.1]
  · intro a u hu x hx
    rw [hM.2.2.2.2.1, hu x hx, ← hM.1.2.2.2.2.2.2.1, hR.2.2.2.2.2.1 a (chi x), hM.1.2.2.2.2.2.2.1]
  · intro hDom hTF
    constructor
    · intro v x n hx hne hv hnil
      rw [hIter v hv x hx n] at hnil
      rcases hTF _ _ hnil with hpow | hv0
      · exact absurd hpow (rpow_ne_zero hDom hne n)
      · exact hv0
    · intro eta x v hx hne hv1 hv2
      have heq : smulM (chi x) v = smulM (eta x) v := by rw [← hv1 x hx, hv2 x hx]
      have hsub : smulM (addR (chi x) (negR (eta x))) v = zM := by
        rw [hM.1.2.2.2.2.2.1, rm_neg_smul hR hM.1, heq, rm_add_neg hM.1]
      rcases hTF _ _ hsub with hdiff | hv0
      · exact absurd (cr_eq_of_sub_eq_zero hR hdiff) hne
      · exact hv0

/-! ### Section 3: Part 2 — First-Principles sl_2(R) Lie Algebra & Casimir Centrality -/

private theorem sl2_isRModule {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) :
    IsRModule R o addR mulR (Sl2 R) (sl2Zero z) (sl2Add addR) (sl2Neg negR) (sl2Smul mulR) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩; exact Prod.ext (hR.1 _ _ _) (Prod.ext (hR.1 _ _ _) (hR.1 _ _ _))
  · intro ⟨_, _, _⟩ ⟨_, _, _⟩; exact Prod.ext (hR.2.1 _ _) (Prod.ext (hR.2.1 _ _) (hR.2.1 _ _))
  · intro ⟨_, _, _⟩; exact Prod.ext (hR.2.2.1 _) (Prod.ext (hR.2.2.1 _) (hR.2.2.1 _))
  · intro ⟨_, _, _⟩; exact Prod.ext (hR.2.2.2.1 _) (Prod.ext (hR.2.2.2.1 _) (hR.2.2.2.1 _))
  · intro a ⟨_, _, _⟩ ⟨_, _, _⟩
    exact Prod.ext (hR.2.2.2.2.2.2.2 _ _ _) (Prod.ext (hR.2.2.2.2.2.2.2 _ _ _) (hR.2.2.2.2.2.2.2 _ _ _))
  · intro a b ⟨_, _, _⟩
    exact Prod.ext (cr_add_mul hR _ _ _) (Prod.ext (cr_add_mul hR _ _ _) (cr_add_mul hR _ _ _))
  · intro a b ⟨_, _, _⟩
    exact Prod.ext (hR.2.2.2.2.1 _ _ _) (Prod.ext (hR.2.2.2.2.1 _ _ _) (hR.2.2.2.2.1 _ _ _))
  · intro ⟨_, _, _⟩
    exact Prod.ext (hR.2.2.2.2.2.2.1 _) (Prod.ext (hR.2.2.2.2.2.2.1 _) (hR.2.2.2.2.2.2.1 _))

private theorem sl2_expand {R : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    (hR : IsCommRing R z o addR negR mulR) (x : Sl2 R) :
    x = sl2Add addR (sl2Smul mulR x.1 (sl2E z o))
          (sl2Add addR (sl2Smul mulR x.2.1 (sl2H z o)) (sl2Smul mulR x.2.2 (sl2F z o))) := by
  rcases x with ⟨a, b, c⟩
  simp only [sl2Add, sl2Smul, sl2E, sl2H, sl2F, cr_mul_one hR, cr_mul_zero hR,
             hR.2.2.1, cr_add_zero hR]
  rfl

private theorem sl2_bracket_HE {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) :
    sl2Bracket addR negR mulR (sl2H z o) (sl2E z o) = sl2Add addR (sl2E z o) (sl2E z o) := by
  simp only [sl2Bracket, sl2H, sl2E, sl2Add, cr_mul_one hR, cr_mul_zero hR,
             cr_neg_zero hR, hR.2.2.1, cr_add_zero hR]
  rfl

private theorem sl2_bracket_HF {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) :
    sl2Bracket addR negR mulR (sl2H z o) (sl2F z o) =
    sl2Neg negR (sl2Add addR (sl2F z o) (sl2F z o)) := by
  simp only [sl2Bracket, sl2H, sl2F, sl2Add, sl2Neg, cr_mul_one hR, cr_mul_zero hR,
             cr_neg_zero hR, hR.2.2.1, cr_neg_add hR]
  rfl

private theorem sl2_bracket_EF {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) :
    sl2Bracket addR negR mulR (sl2E z o) (sl2F z o) = sl2H z o := by
  simp only [sl2Bracket, sl2E, sl2F, sl2H, cr_mul_one hR, cr_mul_zero hR,
             cr_neg_zero hR, hR.2.2.1, cr_add_zero hR]
  rfl

private theorem sl2_isLieAlgebra {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) :
    IsLieAlgebra R o addR mulR (Sl2 R)
      (sl2Zero z) (sl2Add addR) (sl2Neg negR) (sl2Smul mulR) (sl2Bracket addR negR mulR) := by
  have hMod := sl2_isRModule hR
  have hAddL : ∀ x y w : Sl2 R,
      sl2Bracket addR negR mulR (sl2Add addR x y) w =
      sl2Add addR (sl2Bracket addR negR mulR x w) (sl2Bracket addR negR mulR y w) := by
    intro ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ ⟨w1, w2, w3⟩
    simp only [sl2Bracket, sl2Add, cr_add_mul hR, cr_neg_add hR]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [cr_add4 hR (mulR x2 w1) (mulR y2 w1)]; exact cr_add4 hR _ _ _ _
    · exact cr_add4 hR _ _ _ _
    · rw [cr_add4 hR (mulR x3 w2) (mulR y3 w2)]; exact cr_add4 hR _ _ _ _
  have hSmulL : ∀ (a : R) (x y : Sl2 R),
      sl2Bracket addR negR mulR (sl2Smul mulR a x) y =
      sl2Smul mulR a (sl2Bracket addR negR mulR x y) := by
    intro a ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
    simp only [sl2Bracket, sl2Smul, hR.2.2.2.2.2.2.2, hR.2.2.2.2.1, cr_mul_neg hR]
    rfl
  have hAddR : ∀ x y w : Sl2 R,
      sl2Bracket addR negR mulR x (sl2Add addR y w) =
      sl2Add addR (sl2Bracket addR negR mulR x y) (sl2Bracket addR negR mulR x w) := by
    intro ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ ⟨w1, w2, w3⟩
    simp only [sl2Bracket, sl2Add, hR.2.2.2.2.2.2.2, cr_neg_add hR]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [cr_add4 hR (mulR x2 y1) (mulR x2 w1)]; exact cr_add4 hR _ _ _ _
    · exact cr_add4 hR _ _ _ _
    · rw [cr_add4 hR (mulR x3 y2) (mulR x3 w2)]; exact cr_add4 hR _ _ _ _
  have hSmulR : ∀ (a : R) (x y : Sl2 R),
      sl2Bracket addR negR mulR x (sl2Smul mulR a y) =
      sl2Smul mulR a (sl2Bracket addR negR mulR x y) := by
    intro a ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
    simp only [sl2Bracket, sl2Smul, hR.2.2.2.2.2.2.2, cr_mul_neg hR, cr_mul_left_comm hR _ a]
    rfl
  have hAlt : ∀ x : Sl2 R, sl2Bracket addR negR mulR x x = sl2Zero z := by
    intro ⟨x1, x2, x3⟩
    simp only [sl2Bracket, sl2Zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [hR.2.2.2.2.2.1 x2 x1, cr_add_neg hR, hR.2.2.1]
    · rw [hR.2.2.2.2.2.1 x3 x1, cr_add_neg hR]
    · rw [hR.2.2.2.2.2.1 x3 x2, cr_add_neg hR, hR.2.2.1]
  have hSkew : ∀ x y : Sl2 R,
      sl2Bracket addR negR mulR x y = sl2Neg negR (sl2Bracket addR negR mulR y x) := by
    intro x y
    have h0 := hAlt (sl2Add addR x y)
    rw [hAddL, hAddR, hAddR, hAlt, hAlt, hMod.2.2.1, rm_add_zero hMod] at h0
    apply rm_add_left_cancel hMod (u := sl2Bracket addR negR mulR y x)
    rw [hMod.2.1, h0, rm_add_neg hMod]
  -- Prove Jacobi via trilinearity + basis check on (e, h, f)
  let J : Sl2 R → Sl2 R → Sl2 R → Sl2 R := fun x y w =>
    sl2Add addR (sl2Bracket addR negR mulR x (sl2Bracket addR negR mulR y w))
      (sl2Add addR (sl2Bracket addR negR mulR y (sl2Bracket addR negR mulR w x))
                   (sl2Bracket addR negR mulR w (sl2Bracket addR negR mulR x y)))
  have hJ_cyc : ∀ x y w, J x y w = J y w x := by
    intro x y w
    simp only [J]
    rw [hMod.2.1 (sl2Bracket addR negR mulR x _), hMod.1]
  have hJ_dup12 : ∀ x w, J x x w = sl2Zero z := by
    intro x w
    simp only [J]
    rw [hAlt x, hSkew w x]
    have hbr_neg : ∀ u v, sl2Bracket addR negR mulR u (sl2Neg negR v) =
        sl2Neg negR (sl2Bracket addR negR mulR u v) := by
      intro u v
      apply rm_add_left_cancel hMod (u := sl2Bracket addR negR mulR u v)
      rw [← hAddR, rm_add_neg hMod, rm_add_neg hMod]
      have hbrz : sl2Bracket addR negR mulR u (sl2Zero z) = sl2Zero z := by
        have h := hSmulR z u (sl2Zero z)
        rw [rm_zero_smul hR hMod, rm_zero_smul hR hMod] at h; exact h
      exact hbrz
    have hbrz : sl2Bracket addR negR mulR w (sl2Zero z) = sl2Zero z := by
      have h := hSmulR z w (sl2Zero z)
      rw [rm_zero_smul hR hMod, rm_zero_smul hR hMod] at h; exact h
    rw [hbr_neg, hbrz, rm_add_zero hMod, rm_add_neg hMod]
  have hJ_dup23 : ∀ x y, J x y y = sl2Zero z := fun x y => by rw [hJ_cyc, hJ_dup12]
  have hJ_dup13 : ∀ x y, J x y x = sl2Zero z := fun x y => by rw [hJ_cyc, hJ_cyc, hJ_dup12]
  have hJ_swap12 : ∀ x y w, J y x w = sl2Neg negR (J x y w) := by
    intro x y w
    have hbr_negL : ∀ u v, sl2Bracket addR negR mulR (sl2Neg negR u) v =
        sl2Neg negR (sl2Bracket addR negR mulR u v) := by
      intro u v
      apply rm_add_left_cancel hMod (u := sl2Bracket addR negR mulR u v)
      rw [← hAddL, rm_add_neg hMod, rm_add_neg hMod]
      have h := hSmulL z (sl2Zero z) v
      rw [rm_zero_smul hR hMod, rm_zero_smul hR hMod] at h; exact h
    have hbr_negR : ∀ u v, sl2Bracket addR negR mulR u (sl2Neg negR v) =
        sl2Neg negR (sl2Bracket addR negR mulR u v) := by
      intro u v
      apply rm_add_left_cancel hMod (u := sl2Bracket addR negR mulR u v)
      rw [← hAddR, rm_add_neg hMod, rm_add_neg hMod]
      have h := hSmulR z u (sl2Zero z)
      rw [rm_zero_smul hR hMod, rm_zero_smul hR hMod] at h; exact h
    simp only [J]
    rw [hSkew x w, hbr_negR, hSkew w y, hbr_negR, hSkew y x, hbr_negR,
        rm_neg_add hMod, rm_neg_add hMod, hMod.2.1 (sl2Neg negR (sl2Bracket addR negR mulR y _)),
        hMod.1, hMod.2.1 (sl2Neg negR (sl2Bracket addR negR mulR w _)), ← hMod.1]
  have hJ_ehf : J (sl2E z o) (sl2H z o) (sl2F z o) = sl2Zero z := by
    simp only [J]
    rw [sl2_bracket_HF hR, hSkew (sl2F z o) (sl2E z o), sl2_bracket_EF hR,
        hSkew (sl2E z o) (sl2H z o), sl2_bracket_HE hR]
    simp only [sl2Bracket, sl2E, sl2H, sl2F, sl2Add, sl2Neg, sl2Zero,
               cr_mul_zero hR, cr_zero_mul hR, cr_neg_zero hR,
               cr_neg_add hR, hR.2.2.1, cr_add_zero hR, cr_add_neg hR]
    rfl
  have hJ_basis : ∀ x y w,
      (x = sl2E z o ∨ x = sl2H z o ∨ x = sl2F z o) →
      (y = sl2E z o ∨ y = sl2H z o ∨ y = sl2F z o) →
      (w = sl2E z o ∨ w = sl2H z o ∨ w = sl2F z o) → J x y w = sl2Zero z := by
    intro x y w hx hy hw
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact hJ_dup12 _ _
    · exact hJ_dup12 _ _
    · exact hJ_dup12 _ _
    · exact hJ_dup13 _ _
    · exact hJ_dup23 _ _
    · exact hJ_ehf
    · exact hJ_dup13 _ _
    · rw [hJ_swap12, hJ_cyc, hJ_ehf, rm_neg_zero hMod]
    · exact hJ_dup23 _ _
    · exact hJ_dup23 _ _
    · exact hJ_dup13 _ _
    · rw [hJ_swap12, hJ_ehf, rm_neg_zero hMod]
    · exact hJ_dup12 _ _
    · exact hJ_dup12 _ _
    · exact hJ_dup12 _ _
    · rw [hJ_cyc, hJ_cyc, hJ_ehf]
    · exact hJ_dup13 _ _
    · exact hJ_dup23 _ _
    · exact hJ_dup23 _ _
    · rw [hJ_cyc, hJ_ehf]
    · exact hJ_dup13 _ _
    · rw [hJ_swap12, hJ_cyc, hJ_cyc, hJ_ehf, rm_neg_zero hMod]
    · exact hJ_dup23 _ _
    · exact hJ_dup13 _ _
    · exact hJ_dup12 _ _
    · exact hJ_dup12 _ _
    · exact hJ_dup12 _ _
  have hJ_add1 : ∀ x1 x2 y w, J (sl2Add addR x1 x2) y w = sl2Add addR (J x1 y w) (J x2 y w) := by
    intro x1 x2 y w
    simp only [J, hAddL, hAddR]
    rw [rm_add4 hMod (sl2Bracket addR negR mulR y (sl2Bracket addR negR mulR w x1))]
    exact rm_add4 hMod _ _ _ _
  have hJ_smul1 : ∀ a x y w, J (sl2Smul mulR a x) y w = sl2Smul mulR a (J x y w) := by
    intro a x y w
    simp only [J, hSmulL, hSmulR, hMod.2.2.2.2.1]
  have hJ_all : ∀ x y w, J x y w = sl2Zero z := by
    have h1 : ∀ x y w,
        (y = sl2E z o ∨ y = sl2H z o ∨ y = sl2F z o) →
        (w = sl2E z o ∨ w = sl2H z o ∨ w = sl2F z o) → J x y w = sl2Zero z := by
      intro x y w hy hw
      rw [sl2_expand hR x, hJ_add1, hJ_add1, hJ_smul1, hJ_smul1, hJ_smul1,
          hJ_basis _ _ _ (Or.inl rfl) hy hw,
          hJ_basis _ _ _ (Or.inr (Or.inl rfl)) hy hw,
          hJ_basis _ _ _ (Or.inr (Or.inr rfl)) hy hw,
          rm_smul_zero hMod, rm_smul_zero hMod, rm_smul_zero hMod, hMod.2.2.1, hMod.2.2.1]
    have h2 : ∀ x y w, (w = sl2E z o ∨ w = sl2H z o ∨ w = sl2F z o) → J x y w = sl2Zero z := by
      intro x y w hw
      rw [hJ_cyc, sl2_expand hR y, hJ_add1, hJ_add1, hJ_smul1, hJ_smul1, hJ_smul1]
      have hb : ∀ u, (u = sl2E z o ∨ u = sl2H z o ∨ u = sl2F z o) → J u w x = sl2Zero z := by
        intro u hu; rw [hJ_cyc, hJ_cyc]; exact h1 x u w hu hw
      rw [hb _ (Or.inl rfl), hb _ (Or.inr (Or.inl rfl)), hb _ (Or.inr (Or.inr rfl)),
          rm_smul_zero hMod, rm_smul_zero hMod, rm_smul_zero hMod, hMod.2.2.1, hMod.2.2.1]
    intro x y w
    rw [hJ_cyc, hJ_cyc, sl2_expand hR w, hJ_add1, hJ_add1, hJ_smul1, hJ_smul1, hJ_smul1]
    have hc : ∀ u, (u = sl2E z o ∨ u = sl2H z o ∨ u = sl2F z o) → J u x y = sl2Zero z := by
      intro u hu; rw [hJ_cyc]; exact h2 x y u hu
    rw [hc _ (Or.inl rfl), hc _ (Or.inr (Or.inl rfl)), hc _ (Or.inr (Or.inr rfl)),
        rm_smul_zero hMod, rm_smul_zero hMod, rm_smul_zero hMod, hMod.2.2.1, hMod.2.2.1]
  exact ⟨hMod, hAddL, hSmulL, hAddR, hSmulR, hAlt, hJ_all⟩

private theorem part2_sl2_casimir :
    ∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R),
      IsCommRing R z o addR negR mulR →
      IsLieAlgebra R o addR mulR (Sl2 R)
        (sl2Zero z) (sl2Add addR) (sl2Neg negR) (sl2Smul mulR) (sl2Bracket addR negR mulR) ∧
      sl2Bracket addR negR mulR (sl2H z o) (sl2E z o) =
        sl2Add addR (sl2E z o) (sl2E z o) ∧
      sl2Bracket addR negR mulR (sl2H z o) (sl2F z o) =
        sl2Neg negR (sl2Add addR (sl2F z o) (sl2F z o)) ∧
      sl2Bracket addR negR mulR (sl2E z o) (sl2F z o) = sl2H z o ∧
      (∀ (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
         (act : Sl2 R → M → M),
         IsLieModule o addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
           zM addM negM smulM act →
         (∀ v, sl2Casimir z o addM act v = sl2CasimirAlt z o addM negM act v) ∧
         IsLieModuleHom addM smulM act addM smulM act (sl2Casimir z o addM act) ∧
         (∀ (m : Sl2 R → Prop) (chi : Sl2 R → R) (v : M),
           IsWhittakerVec smulM act m chi v →
           IsWhittakerVec smulM act m chi (sl2Casimir z o addM act v))) := by
  intro R z o addR negR mulR hR
  refine ⟨sl2_isLieAlgebra hR, sl2_bracket_HE hR, sl2_bracket_HF hR, sl2_bracket_EF hR, ?_⟩
  intro M zM addM negM smulM act hM
  have hV := hM.1
  let e := sl2E z o
  let h := sl2H z o
  let f := sl2F z o
  have h_ef : ∀ v, act e (act f v) = addM (act f (act e v)) (act h v) := by
    intro v
    have h1 := hM.2.2.2.2.2 e f v
    rw [sl2_bracket_EF hR] at h1
    have h2 := congrArg (fun t => addM t (act f (act e v))) h1
    rw [hV.1, hV.2.2.2.1, rm_add_zero hV, hV.2.1 (act h v)] at h2
    exact h2.symm
  have h_he : ∀ v, act h (act e v) = addM (act e (act h v)) (addM (act e v) (act e v)) := by
    intro v
    have h1 := hM.2.2.2.2.2 h e v
    rw [sl2_bracket_HE hR, hM.2.1] at h1
    have h2 := congrArg (fun t => addM t (act e (act h v))) h1
    rw [hV.1 (act h (act e v)), hV.2.2.2.1, rm_add_zero hV, hV.2.1 _ (act e (act h v))] at h2
    exact h2.symm
  have h_hf : ∀ v, act h (act f v) = addM (act f (act h v)) (negM (addM (act f v) (act f v))) := by
    intro v
    have h1 := hM.2.2.2.2.2 h f v
    have hneg_act : ∀ x w, act (sl2Neg negR x) w = negM (act x w) := by
      intro x w
      apply rm_add_left_cancel hV (u := act x w)
      rw [← hM.2.1, rm_add_neg (sl2_isRModule hR), rm_add_neg hV]
      have h0 := hM.2.2.1 z (sl2Zero z) w
      rw [rm_zero_smul hR (sl2_isRModule hR), rm_zero_smul hR hV] at h0; exact h0
    rw [sl2_bracket_HF hR, hneg_act, hM.2.1] at h1
    have h2 := congrArg (fun t => addM t (act f (act h v))) h1
    rw [hV.1, hV.2.2.2.1, rm_add_zero hV, hV.2.1 _ (act f (act h v))] at h2
    exact h2.symm
  have hCasAlt : ∀ v, sl2Casimir z o addM act v = sl2CasimirAlt z o addM negM act v := by
    intro v
    simp only [sl2Casimir, sl2CasimirAlt]
    change addM (addM (addM (act f (act e v)) (act f (act e v)))
                      (addM (act f (act e v)) (act f (act e v))))
                (addM (act h (act h v)) (addM (act h v) (act h v))) =
           addM (addM (addM (act e (act f v)) (act e (act f v)))
                      (addM (act e (act f v)) (act e (act f v))))
                (addM (act h (act h v)) (negM (addM (act h v) (act h v))))
    rw [h_ef v]
    let fe := act f (act e v)
    let hv := act h v
    let h2v := act h (act h v)
    change addM (addM (addM fe fe) (addM fe fe)) (addM h2v (addM hv hv)) =
           addM (addM (addM (addM fe hv) (addM fe hv)) (addM (addM fe hv) (addM fe hv)))
                (addM h2v (negM (addM hv hv)))
    rw [rm_add4 hV fe hv fe hv, rm_add4 hV (addM fe fe) (addM hv hv) (addM fe fe) (addM hv hv),
        hV.1 (addM (addM fe fe) (addM fe fe)),
        hV.2.1 h2v (negM (addM hv hv)),
        ← hV.1 (addM (addM hv hv) (addM hv hv)) (negM (addM hv hv)) h2v,
        hV.1 (addM hv hv) (addM hv hv) (negM (addM hv hv)),
        rm_add_neg hV, rm_add_zero hV, hV.2.1 (addM hv hv) h2v]
  have hCasLin : IsRLinear addM smulM addM smulM (sl2Casimir z o addM act) := by
    refine ⟨?_, ?_⟩
    · intro u v
      simp only [sl2Casimir, hM.2.2.2.1]
      rw [rm_add4 hV (act (sl2F z o) (act (sl2E z o) u)) (act (sl2F z o) (act (sl2E z o) v))
                     (act (sl2F z o) (act (sl2E z o) u)) (act (sl2F z o) (act (sl2E z o) v)),
          rm_add4 hV (addM (act (sl2F z o) (act (sl2E z o) u)) (act (sl2F z o) (act (sl2E z o) u)))
                     (addM (act (sl2F z o) (act (sl2E z o) v)) (act (sl2F z o) (act (sl2E z o) v)))
                     (addM (act (sl2F z o) (act (sl2E z o) u)) (act (sl2F z o) (act (sl2E z o) u)))
                     (addM (act (sl2F z o) (act (sl2E z o) v)) (act (sl2F z o) (act (sl2E z o) v))),
          rm_add4 hV (act (sl2H z o) u) (act (sl2H z o) v) (act (sl2H z o) u) (act (sl2H z o) v),
          rm_add4 hV (act (sl2H z o) (act (sl2H z o) u)) (act (sl2H z o) (act (sl2H z o) v))
                     (addM (act (sl2H z o) u) (act (sl2H z o) u)) (addM (act (sl2H z o) v) (act (sl2H z o) v))]
      exact rm_add4 hV _ _ _ _
    · intro a u
      simp only [sl2Casimir, hM.2.2.2.2.1, hV.2.2.2.2.1]
  have hCommH : ∀ v, sl2Casimir z o addM act (act h v) = act h (sl2Casimir z o addM act v) := by
    intro v
    have h_hfe : act h (act f (act e v)) = act f (act e (act h v)) := by
      rw [h_hf, h_he, hM.2.2.2.1, hM.2.2.2.1, hV.1, rm_add_neg hV, rm_add_zero hV]
    simp only [sl2Casimir, hM.2.2.2.1]
    change addM (addM (addM (act f (act e (act h v))) (act f (act e (act h v))))
                      (addM (act f (act e (act h v))) (act f (act e (act h v)))))
                (addM (act h (act h (act h v))) (addM (act h (act h v)) (act h (act h v)))) =
           addM (addM (addM (act h (act f (act e v))) (act h (act f (act e v))))
                      (addM (act h (act f (act e v))) (act h (act f (act e v)))))
                (addM (act h (act h (act h v))) (addM (act h (act h v)) (act h (act h v))))
    rw [h_hfe]
  have hCommE : ∀ v, sl2Casimir z o addM act (act e v) = act e (sl2Casimir z o addM act v) := by
    intro v
    rw [hCasAlt (act e v)]
    simp only [sl2CasimirAlt, sl2Casimir, hM.2.2.2.1]
    change addM (addM (addM (act e (act f (act e v))) (act e (act f (act e v))))
                      (addM (act e (act f (act e v))) (act e (act f (act e v)))))
                (addM (act h (act h (act e v))) (negM (addM (act h (act e v)) (act h (act e v))))) =
           addM (addM (addM (act e (act f (act e v))) (act e (act f (act e v))))
                      (addM (act e (act f (act e v))) (act e (act f (act e v)))))
                (addM (act e (act h (act h v))) (addM (act e (act h v)) (act e (act h v))))
    congr 1
    rw [h_he v, hM.2.2.2.1, h_he (act h v), hM.2.2.2.1, h_he v]
    let eh2 := act e (act h (act h v))
    let eh := act e (act h v)
    let ev := act e v
    let eh2x := addM eh eh
    let ev2x := addM ev ev
    change addM (addM (addM eh2 eh2x) (addM (addM eh ev2x) (addM eh ev2x)))
                (negM (addM (addM eh ev2x) (addM eh ev2x))) =
           addM eh2 eh2x
    rw [hV.1 (addM eh2 eh2x), rm_add_neg hV, rm_add_zero hV]
  have hCommF : ∀ v, sl2Casimir z o addM act (act f v) = act f (sl2Casimir z o addM act v) := by
    intro v
    rw [hCasAlt v]
    simp only [sl2Casimir, sl2CasimirAlt, hM.2.2.2.1, act_neg hM]
    change addM (addM (addM (act f (act e (act f v))) (act f (act e (act f v))))
                      (addM (act f (act e (act f v))) (act f (act e (act f v)))))
                (addM (act h (act h (act f v))) (addM (act h (act f v)) (act h (act f v)))) =
           addM (addM (addM (act f (act e (act f v))) (act f (act e (act f v))))
                      (addM (act f (act e (act f v))) (act f (act e (act f v)))))
                (addM (act f (act h (act h v))) (negM (addM (act f (act h v)) (act f (act h v)))))
    congr 1
    rw [h_hf v, hM.2.2.2.1, h_hf (act h v), act_neg hM, hM.2.2.2.1, h_hf v]
    let fh2 := act f (act h (act h v))
    let fh := act f (act h v)
    let fv := act f v
    let fh2x := addM fh fh
    let fv2x := addM fv fv
    change addM (addM (addM fh2 (negM fh2x)) (negM (addM (addM fh (negM fv2x)) (addM fh (negM fv2x)))))
                (addM (addM fh (negM fv2x)) (addM fh (negM fv2x))) =
           addM fh2 (negM fh2x)
    rw [hV.1 (addM fh2 (negM fh2x)), hV.2.2.2.1, rm_add_zero hV]
  have hCasHom : IsLieModuleHom addM smulM act addM smulM act (sl2Casimir z o addM act) := by
    refine ⟨hCasLin, ?_⟩
    intro x v
    rw [sl2_expand hR x]
    simp only [hM.2.1, hM.2.2.1, hCasLin.1, hCasLin.2]
    rw [hCommE, hCommH, hCommF]
  refine ⟨hCasAlt, hCasHom, ?_⟩
  intro m chi v hv
  exact (part1_qds_general R (Sl2 R) M z o addR negR mulR (sl2Add addR) (sl2Smul mulR)
          (sl2Bracket addR negR mulR) zM addM negM smulM act m chi hR hM).2.2.2.2.1
          (sl2Casimir z o addM act) hCasHom v hv

/-! ### Section 4: Part 3 — Exact Kostant-Skryabin qDS Reduction on M_{chi, omega} -/

private theorem polyCoeff_add {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (p q : List R) (n : Nat) :
    polyCoeff z (polyAddList addR p q) n = addR (polyCoeff z p n) (polyCoeff z q n) := by
  induction p generalizing q n with
  | nil => simp only [polyAddList, polyCoeff, hR.2.2.1]
  | cons a p' ih =>
    cases q with
    | nil => simp only [polyAddList, polyCoeff, cr_add_zero hR]
    | cons b q' =>
      cases n with
      | zero => rfl
      | succ k => exact ih q' k

private theorem polyCoeff_neg {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (p : List R) (n : Nat) :
    polyCoeff z (polyNegList negR p) n = negR (polyCoeff z p n) := by
  induction p generalizing n with
  | nil => simp only [polyNegList, polyCoeff, cr_neg_zero hR]
  | cons a p' ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

private theorem polyCoeff_smul {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (c : R) (p : List R) (n : Nat) :
    polyCoeff z (polySmulList mulR c p) n = mulR c (polyCoeff z p n) := by
  induction p generalizing n with
  | nil => simp only [polySmulList, polyCoeff, cr_mul_zero hR]
  | cons a p' ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

private theorem polyShift_zero_rel {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (t : R) (p : List R)
    (hp : PolyRel z p []) : PolyRel z (polyShiftList z addR mulR t p) [] := by
  induction p with
  | nil => intro _; rfl
  | cons a p' ih =>
    have ha : a = z := hp 0
    have hp' : PolyRel z p' [] := fun n => hp (n + 1)
    have hq := ih hp'
    intro n
    simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR]
    cases n with
    | zero => simp only [polyCoeff, ha, hq 0, cr_mul_zero hR, hR.2.2.1]
    | succ k => simp only [polyCoeff, hq (k + 1), hq k, cr_mul_zero hR, hR.2.2.1]

private theorem polyShift_respects {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (t : R) {p q : List R}
    (h : PolyRel z p q) :
    PolyRel z (polyShiftList z addR mulR t p) (polyShiftList z addR mulR t q) := by
  induction p generalizing q with
  | nil =>
    have hq : PolyRel z q [] := fun n => (h n).symm
    intro n; exact (polyShift_zero_rel hR t q hq n).symm
  | cons a p' ih =>
    cases q with
    | nil => exact polyShift_zero_rel hR t (a :: p') h
    | cons b q' =>
      have hab : a = b := h 0
      have hpq : PolyRel z p' q' := fun n => h (n + 1)
      have hsh := ih hpq
      intro n
      simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR]
      cases n with
      | zero => simp only [polyCoeff, hab, hsh 0]
      | succ k => simp only [polyCoeff, hsh (k + 1), hsh k]

private theorem polyShift_add_poly {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (t : R) (p q : List R) :
    PolyRel z (polyShiftList z addR mulR t (polyAddList addR p q))
              (polyAddList addR (polyShiftList z addR mulR t p) (polyShiftList z addR mulR t q)) := by
  induction p generalizing q with
  | nil => intro _; rfl
  | cons a p' ih =>
    cases q with
    | nil => intro n; simp only [polyAddList, polyShiftList, polyCoeff_add hR, polyCoeff, cr_add_zero hR]
    | cons b q' =>
      have hsh := ih q'
      intro n
      simp only [polyAddList, polyShiftList, polyCoeff_add hR, polyCoeff_smul hR]
      cases n with
      | zero =>
        simp only [polyCoeff, hsh 0, polyCoeff_add hR, hR.2.2.2.2.2.2.2, cr_add_zero hR]
        exact cr_add4 hR _ _ _ _
      | succ k =>
        simp only [polyCoeff, hsh (k + 1), hsh k, polyCoeff_add hR, hR.2.2.2.2.2.2.2, hR.2.2.1]
        exact cr_add4 hR _ _ _ _

private theorem polyShift_smul {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (t c : R) (p : List R) :
    PolyRel z (polyShiftList z addR mulR t (polySmulList mulR c p))
              (polySmulList mulR c (polyShiftList z addR mulR t p)) := by
  induction p with
  | nil => intro _; rfl
  | cons a p' ih =>
    intro n
    simp only [polySmulList, polyShiftList, polyCoeff_add hR, polyCoeff_smul hR]
    cases n with
    | zero =>
      simp only [polyCoeff, ih 0, polyCoeff_smul hR, hR.2.2.2.2.2.2.2,
                 cr_add_zero hR, cr_mul_left_comm hR t c]
    | succ k =>
      simp only [polyCoeff, ih (k + 1), ih k, polyCoeff_smul hR, hR.2.2.2.2.2.2.2,
                 hR.2.2.1, cr_mul_left_comm hR t c]

private theorem polyShift_mulX {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (t : R) (p : List R) :
    PolyRel z (polyShiftList z addR mulR t (z :: p))
              (polyAddList addR (polySmulList mulR t (polyShiftList z addR mulR t p))
                                (z :: polyShiftList z addR mulR t p)) := by
  intro n
  simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR]
  cases n with
  | zero => simp only [polyCoeff, hR.2.2.1]
  | succ k => simp only [polyCoeff, hR.2.2.1]

private theorem polyShift_comp {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (s t : R) (p : List R) :
    PolyRel z (polyShiftList z addR mulR s (polyShiftList z addR mulR t p))
              (polyShiftList z addR mulR (addR s t) p) := by
  induction p with
  | nil => intro _; rfl
  | cons a p' ih =>
    intro n
    have h1 := polyShift_add_poly hR s [a]
      (polyAddList addR (polySmulList mulR t (polyShiftList z addR mulR t p'))
                        (z :: polyShiftList z addR mulR t p')) n
    have h2 := polyShift_add_poly hR s
      (polySmulList mulR t (polyShiftList z addR mulR t p'))
      (z :: polyShiftList z addR mulR t p') n
    have h3 := polyShift_smul hR s t (polyShiftList z addR mulR t p') n
    have h4 := polyShift_mulX hR s (polyShiftList z addR mulR t p') n
    have h5 : polyCoeff z (polyShiftList z addR mulR s [a]) n = polyCoeff z [a] n := by
      simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR]
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR, cr_add_zero hR]
      | succ k => simp only [polyCoeff, cr_mul_zero hR, cr_add_zero hR]
    change polyCoeff z (polyShiftList z addR mulR s
      (polyAddList addR [a] (polyAddList addR (polySmulList mulR t (polyShiftList z addR mulR t p'))
        (z :: polyShiftList z addR mulR t p')))) n =
      polyCoeff z (polyAddList addR [a]
        (polyAddList addR (polySmulList mulR (addR s t) (polyShiftList z addR mulR (addR s t) p'))
          (z :: polyShiftList z addR mulR (addR s t) p'))) n
    rw [h1, polyCoeff_add hR, h5, h2, polyCoeff_add hR, h3, h4,
        polyCoeff_add hR, polyCoeff_add hR, polyCoeff_add hR,
        polyCoeff_smul hR, polyCoeff_smul hR, polyCoeff_smul hR,
        ih n, cr_add_mul hR s t]
    cases n with
    | zero =>
      simp only [polyCoeff, cr_add_zero hR, hR.2.1 (mulR t _) (mulR s _)]
    | succ k =>
      simp only [polyCoeff, ih k, hR.2.2.1, ← hR.1, hR.2.1 (mulR t _) (mulR s _)]

private theorem polyShift_zero {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (p : List R) :
    PolyRel z (polyShiftList z addR mulR z p) p := by
  induction p with
  | nil => intro _; rfl
  | cons a p' ih =>
    intro n
    simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, cr_zero_mul hR]
    cases n with
    | zero => simp only [polyCoeff, hR.2.2.1, cr_add_zero hR]
    | succ k => simp only [polyCoeff, hR.2.2.1, ih k]

/-- Key degree-coefficient lemma for Horner shift p(x) -> p(x + t):
    preserves degree <= d, preserves leading coeff at d, and shifts coeff at d-1 by d * t * a_d. -/
private theorem polyShift_deg_coeffs {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (t : R) (p : List R) :
    ∀ (d : Nat), (∀ n, d < n → polyCoeff z p n = z) →
      (∀ n, d < n → polyCoeff z (polyShiftList z addR mulR t p) n = z) ∧
      polyCoeff z (polyShiftList z addR mulR t p) d = polyCoeff z p d ∧
      (∀ m, d = m + 1 →
        polyCoeff z (polyShiftList z addR mulR t p) m =
        addR (polyCoeff z p m)
             (mulR (mulR (natMul z addR (m + 1) o) t) (polyCoeff z p (m + 1)))) := by
  induction p with
  | nil =>
    intro d _
    refine ⟨fun _ _ => rfl, rfl, fun m _ => ?_⟩
    simp only [polyShiftList, polyCoeff, cr_mul_zero hR, hR.2.2.1]
  | cons a q ih =>
    intro d hd
    cases d with
    | zero =>
      have hq0 : PolyRel z q [] := fun n => hd (n + 1) (Nat.zero_lt_succ n)
      have hsh0 := polyShift_zero_rel hR t q hq0
      refine ⟨?_, ?_, fun m hm => absurd hm (Nat.succ_ne_zero m).symm⟩
      · intro n hn
        cases n with
        | zero => exact absurd hn (Nat.lt_irrefl 0)
        | succ k =>
          simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff,
                     hsh0 (k + 1), hsh0 k, cr_mul_zero hR, hR.2.2.1]
      · simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff,
                   hsh0 0, cr_mul_zero hR, cr_add_zero hR]
    | succ d' =>
      have hqd' : ∀ n, d' < n → polyCoeff z q n = z := fun n hn => hd (n + 1) (Nat.succ_lt_succ hn)
      rcases ih d' hqd' with ⟨hgt, htop, hsub⟩
      refine ⟨?_, ?_, ?_⟩
      · intro n hn
        cases n with
        | zero => exact absurd hn (Nat.not_lt_zero _)
        | succ k =>
          have hkd : d' < k := Nat.lt_of_succ_lt_succ hn
          simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff,
                     hgt (k + 1) (Nat.lt_succ_of_lt hkd), hgt k hkd, cr_mul_zero hR, hR.2.2.1]
      · simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff,
                   hgt (d' + 1) (Nat.lt_succ_self d'), htop, cr_mul_zero hR, hR.2.2.1]
      · intro m hm
        have hmd : m = d' := Nat.succ.inj hm.symm
        subst hmd
        cases m with
        | zero =>
          simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff,
                     htop, natMul, hR.2.2.1, cr_add_zero hR, hR.2.2.2.2.2.2.1]
        | succ r =>
          simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff,
                     htop, hsub r rfl, natMul, hR.2.2.1, cr_add_mul hR,
                     hR.2.2.2.2.2.2.1]
          rw [hR.2.1 (mulR t (polyCoeff z q (r + 1))), hR.1]

private theorem poly_const_of_shift_eq {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hDom : IsIntegralDomain R z o addR negR mulR)
    (hChar0 : ∀ n : Nat, 0 < n → natMul z addR n o ≠ z)
    {t : R} (ht : t ≠ z) (p : List R)
    (hEq : PolyRel z (polyShiftList z addR mulR t p) p) :
    PolyRel z p [polyCoeff z p 0] := by
  have hR := hDom.1
  have hDeg : ∀ k : Nat, (∀ n, k < n → polyCoeff z p n = z) →
      ∀ n, 0 < n → polyCoeff z p n = z := by
    intro k
    induction k with
    | zero => intro h0; exact h0
    | succ m ih =>
      intro hm
      have hsub := (polyShift_deg_coeffs hR t p (m + 1) hm).2.2 m rfl
      rw [hEq m] at hsub
      have h0 : addR (polyCoeff z p m) z =
          addR (polyCoeff z p m)
               (mulR (mulR (natMul z addR (m + 1) o) t) (polyCoeff z p (m + 1))) := by
        rw [cr_add_zero hR]; exact hsub
      have hprod : mulR (mulR (natMul z addR (m + 1) o) t) (polyCoeff z p (m + 1)) = z :=
        (cr_add_left_cancel hR h0).symm
      have hcoef : mulR (natMul z addR (m + 1) o) t ≠ z := by
        intro hc
        rcases hDom.2.2 _ _ hc with h1 | h2
        · exact hChar0 (m + 1) (Nat.zero_lt_succ m) h1
        · exact ht h2
      have htop0 : polyCoeff z p (m + 1) = z := by
        rcases hDom.2.2 _ _ hprod with hc | hp0
        · exact absurd hc hcoef
        · exact hp0
      apply ih
      intro n hn
      if hne : n = m + 1 then
        subst hne; exact htop0
      else
        exact hm n (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hn) (fun h => hne h.symm))
  have hLen : ∀ n, p.length < n → polyCoeff z p n = z := by
    have haux : ∀ (l : List R) (n : Nat), l.length ≤ n → polyCoeff z l n = z := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons _ l' ih =>
        intro n hn
        cases n with
        | zero => exact absurd hn (Nat.not_le_of_gt (Nat.zero_lt_succ _))
        | succ k => exact ih k (Nat.le_of_succ_le_succ hn)
    intro n hn; exact haux p n (Nat.le_of_lt hn)
  have hAll := hDeg p.length hLen
  intro n
  cases n with
  | zero => rfl
  | succ k => exact hAll (k + 1) (Nat.zero_lt_succ k)

private theorem poly_zero_of_shift_scale {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hDom : IsIntegralDomain R z o addR negR mulR)
    (t chi eta : R) (hne : eta ≠ chi) (p : List R)
    (hEq : PolyRel z (polySmulList mulR chi (polyShiftList z addR mulR t p))
                     (polySmulList mulR eta p)) :
    PolyRel z p [] := by
  have hR := hDom.1
  have hDeg : ∀ k : Nat, (∀ n, k ≤ n → polyCoeff z p n = z) → PolyRel z p [] := by
    intro k
    induction k with
    | zero => intro h0 n; exact h0 n (Nat.zero_le n)
    | succ m ih =>
      intro hm
      have hgt : ∀ n, m < n → polyCoeff z p n = z := fun n hn => hm n (Nat.succ_le_of_lt hn)
      have htop := (polyShift_deg_coeffs hR t p m hgt).2.1
      have hmEq := hEq m
      rw [polyCoeff_smul hR, polyCoeff_smul hR, htop] at hmEq
      have hsub : mulR (addR chi (negR eta)) (polyCoeff z p m) = z := by
        rw [cr_add_mul hR, cr_neg_mul hR, hmEq, cr_add_neg hR]
      have hpm0 : polyCoeff z p m = z := by
        rcases hDom.2.2 _ _ hsub with hc | hp0
        · exact absurd (cr_eq_of_sub_eq_zero hR hc).symm hne
        · exact hp0
      apply ih
      intro n hn
      if hnm : n = m then
        subst hnm; exact hpm0
      else
        exact hm n (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hn (fun h => hnm h.symm)))
  have hLen : ∀ n, p.length ≤ n → polyCoeff z p n = z := by
    have haux : ∀ (l : List R) (n : Nat), l.length ≤ n → polyCoeff z l n = z := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons _ l' ih =>
        intro n hn
        cases n with
        | zero => exact absurd hn (Nat.not_le_of_gt (Nat.zero_lt_succ _))
        | succ k => exact ih k (Nat.le_of_succ_le_succ hn)
    exact haux p
  exact hDeg p.length hLen

private theorem part3_kostant_whittaker :
    ∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
      (chi omega inv4chi : R),
      IsIntegralDomain R z o addR negR mulR →
      (∀ n : Nat, 0 < n → natMul z addR n o ≠ z) →
      mulR (addR (addR o o) (addR o o)) (mulR chi inv4chi) = o →
      ∃ (zP : Poly R z) (addP : Poly R z → Poly R z → Poly R z) (negP : Poly R z → Poly R z)
        (smulP : R → Poly R z → Poly R z) (actP : Sl2 R → Poly R z → Poly R z),
        (zP = Quot.mk (PolyRel z) []) ∧
        (∀ p q, addP (Quot.mk (PolyRel z) p) (Quot.mk (PolyRel z) q) =
                Quot.mk (PolyRel z) (polyAddList addR p q)) ∧
        (∀ a p, smulP a (Quot.mk (PolyRel z) p) =
                Quot.mk (PolyRel z) (polySmulList mulR a p)) ∧
        (∀ x p, actP x (Quot.mk (PolyRel z) p) =
                Quot.mk (PolyRel z) (whitActList z o addR negR mulR chi omega inv4chi x p)) ∧
        IsLieModule o addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
          zP addP negP smulP actP ∧
        (∀ p, sl2Casimir z o addP actP p = smulP omega p) ∧
        (∀ (chiMap : Sl2 R → R),
           chiMap (sl2E z o) = chi →
           IsLieChar z addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
             (fun x => x.2.1 = z ∧ x.2.2 = z) chiMap →
           (∀ p, IsWhittakerVec smulP actP (fun x => x.2.1 = z ∧ x.2.2 = z) chiMap p ↔
                 ∃ a : R, p = Quot.mk (PolyRel z) [a])) ∧
        (∀ (etaMap : Sl2 R → R),
           etaMap (sl2E z o) ≠ chi →
           IsLieChar z addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
             (fun x => x.2.1 = z ∧ x.2.2 = z) etaMap →
           (∀ p, IsWhittakerVec smulP actP (fun x => x.2.1 = z ∧ x.2.2 = z) etaMap p →
                 p = zP)) := by
  intro R z o addR negR mulR chi omega inv4chi hDom hChar0 h4chi
  have hR := hDom.1
  let zP : Poly R z := Quot.mk (PolyRel z) []
  let addP : Poly R z → Poly R z → Poly R z :=
    Quot.lift (fun p => Quot.lift (fun q => Quot.mk (PolyRel z) (polyAddList addR p q))
      (fun q1 q2 hq => Quot.sound (fun n => by rw [polyCoeff_add hR, polyCoeff_add hR, hq n])))
      (fun p1 p2 hp => by
        funext y
        induction y using Quot.ind with | _ q =>
        exact Quot.sound (fun n => by rw [polyCoeff_add hR, polyCoeff_add hR, hp n]))
  let negP : Poly R z → Poly R z :=
    Quot.lift (fun p => Quot.mk (PolyRel z) (polyNegList negR p))
      (fun p1 p2 hp => Quot.sound (fun n => by rw [polyCoeff_neg hR, polyCoeff_neg hR, hp n]))
  let smulP : R → Poly R z → Poly R z := fun a =>
    Quot.lift (fun p => Quot.mk (PolyRel z) (polySmulList mulR a p))
      (fun p1 p2 hp => Quot.sound (fun n => by rw [polyCoeff_smul hR, polyCoeff_smul hR, hp n]))
  have hWhitResp : ∀ (x : Sl2 R) (p1 p2 : List R), PolyRel z p1 p2 →
      PolyRel z (whitActList z o addR negR mulR chi omega inv4chi x p1)
                (whitActList z o addR negR mulR chi omega inv4chi x p2) := by
    intro x p1 p2 hp n
    have hE := polyShift_respects hR (negR (addR o o)) hp
    have hF := polyShift_respects hR (addR o o) hp
    simp only [whitActList, whitEList, whitHList, whitFList,
               polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_neg hR]
    cases n with
    | zero => simp only [polyCoeff, hE 0, hF 0]
    | succ k =>
      cases k with
      | zero => simp only [polyCoeff, hp 0, hE 1, hF 1, hF 0]
      | succ k' => simp only [polyCoeff, hp (k' + 1), hE (k' + 2), hF (k' + 2), hF (k' + 1), hF k']
  let actP : Sl2 R → Poly R z → Poly R z := fun x =>
    Quot.lift (fun p => Quot.mk (PolyRel z) (whitActList z o addR negR mulR chi omega inv4chi x p))
      (fun p1 p2 hp => Quot.sound (hWhitResp x p1 p2 hp))
  have hPMod : IsRModule R o addR mulR (Poly R z) zP addP negP smulP := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v w
      induction u using Quot.ind with | _ p =>
      induction v using Quot.ind with | _ q =>
      induction w using Quot.ind with | _ r =>
      apply Quot.sound; intro n
      simp only [polyCoeff_add hR, hR.1]
    · intro u v
      induction u using Quot.ind with | _ p =>
      induction v using Quot.ind with | _ q =>
      apply Quot.sound; intro n
      simp only [polyCoeff_add hR, hR.2.1]
    · intro u
      induction u using Quot.ind with | _ p =>
      apply Quot.sound; intro n
      simp only [polyCoeff_add hR, polyCoeff, hR.2.2.1]
    · intro u
      induction u using Quot.ind with | _ p =>
      apply Quot.sound; intro n
      simp only [polyCoeff_add hR, polyCoeff_neg hR, polyCoeff, hR.2.2.2.1]
    · intro a u v
      induction u using Quot.ind with | _ p =>
      induction v using Quot.ind with | _ q =>
      apply Quot.sound; intro n
      simp only [polyCoeff_smul hR, polyCoeff_add hR, hR.2.2.2.2.2.2.2]
    · intro a b u
      induction u using Quot.ind with | _ p =>
      apply Quot.sound; intro n
      simp only [polyCoeff_smul hR, polyCoeff_add hR, cr_add_mul hR]
    · intro a b u
      induction u using Quot.ind with | _ p =>
      apply Quot.sound; intro n
      simp only [polyCoeff_smul hR, hR.2.2.2.2.1]
    · intro u
      induction u using Quot.ind with | _ p =>
      apply Quot.sound; intro n
      simp only [polyCoeff_smul hR, hR.2.2.2.2.2.2.1]
  -- Action of E, H, F on Quot.mk (PolyRel z) p
  have hActE : ∀ p, actP (sl2E z o) (Quot.mk (PolyRel z) p) =
      Quot.mk (PolyRel z) (whitEList z addR negR mulR o chi p) := by
    intro p; apply Quot.sound; intro n
    simp only [whitActList, sl2E, polyCoeff_add hR, polyCoeff_smul hR,
               hR.2.2.2.2.2.2.1, cr_zero_mul hR, hR.2.2.1, cr_add_zero hR]
  have hActH : ∀ p, actP (sl2H z o) (Quot.mk (PolyRel z) p) =
      Quot.mk (PolyRel z) (whitHList z p) := by
    intro p; apply Quot.sound; intro n
    simp only [whitActList, sl2H, polyCoeff_add hR, polyCoeff_smul hR,
               hR.2.2.2.2.2.2.1, cr_zero_mul hR, hR.2.2.1, cr_add_zero hR]
  have hActF : ∀ p, actP (sl2F z o) (Quot.mk (PolyRel z) p) =
      Quot.mk (PolyRel z) (whitFList z o addR negR mulR omega inv4chi p) := by
    intro p; apply Quot.sound; intro n
    simp only [whitActList, sl2F, polyCoeff_add hR, polyCoeff_smul hR,
               hR.2.2.2.2.2.2.1, cr_zero_mul hR, hR.2.2.1]
  have hActAddX : ∀ x y v, actP (sl2Add addR x y) v = addP (actP x v) (actP y v) := by
    intro ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ v
    induction v using Quot.ind with | _ p =>
    apply Quot.sound; intro n
    simp only [whitActList, sl2Add, polyCoeff_add hR, polyCoeff_smul hR, cr_add_mul hR]
    rw [cr_add4 hR (mulR x2 (polyCoeff z (whitHList z p) n)) (mulR y2 (polyCoeff z (whitHList z p) n))
                 (mulR x3 (polyCoeff z (whitFList z o addR negR mulR omega inv4chi p) n))
                 (mulR y3 (polyCoeff z (whitFList z o addR negR mulR omega inv4chi p) n))]
    exact cr_add4 hR _ _ _ _
  have hActSmulX : ∀ a x v, actP (sl2Smul mulR a x) v = smulP a (actP x v) := by
    intro a ⟨x1, x2, x3⟩ v
    induction v using Quot.ind with | _ p =>
    apply Quot.sound; intro n
    simp only [whitActList, sl2Smul, polyCoeff_add hR, polyCoeff_smul hR,
             hR.2.2.2.2.2.2.2, hR.2.2.2.2.1]
  have hActAddV : ∀ x u v, actP x (addP u v) = addP (actP x u) (actP x v) := by
    intro ⟨x1, x2, x3⟩ u v
    induction u using Quot.ind with | _ p =>
    induction v using Quot.ind with | _ q =>
    apply Quot.sound; intro n
    have hE := polyShift_add_poly hR (negR (addR o o)) p q
    have hF := polyShift_add_poly hR (addR o o) p q
    simp only [whitActList, whitEList, whitHList, whitFList,
               polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_neg hR]
    have hE_eq : polyCoeff z (polyShiftList z addR mulR (negR (addR o o)) (polyAddList addR p q)) n =
        addR (polyCoeff z (polyShiftList z addR mulR (negR (addR o o)) p) n)
             (polyCoeff z (polyShiftList z addR mulR (negR (addR o o)) q) n) := by
      rw [hE n, polyCoeff_add hR]
    rw [hE_eq, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.2.2]
    have hH_eq : polyCoeff z (z :: polyAddList addR p q) n =
        addR (polyCoeff z (z :: p) n) (polyCoeff z (z :: q) n) := by
      cases n with
      | zero => simp only [polyCoeff, hR.2.2.1]
      | succ k => simp only [polyCoeff, polyCoeff_add hR]
    rw [hH_eq, hR.2.2.2.2.2.2.2]
    have hF0 : polyCoeff z (polyShiftList z addR mulR (addR o o) (polyAddList addR p q)) n =
        addR (polyCoeff z (polyShiftList z addR mulR (addR o o) p) n)
             (polyCoeff z (polyShiftList z addR mulR (addR o o) q) n) := by
      rw [hF n, polyCoeff_add hR]
    have hF1 : polyCoeff z (z :: polyShiftList z addR mulR (addR o o) (polyAddList addR p q)) n =
        addR (polyCoeff z (z :: polyShiftList z addR mulR (addR o o) p) n)
             (polyCoeff z (z :: polyShiftList z addR mulR (addR o o) q) n) := by
      cases n with
      | zero => simp only [polyCoeff, hR.2.2.1]
      | succ k => simp only [polyCoeff, hF k, polyCoeff_add hR]
    have hF2 : polyCoeff z (z :: z :: polyShiftList z addR mulR (addR o o) (polyAddList addR p q)) n =
        addR (polyCoeff z (z :: z :: polyShiftList z addR mulR (addR o o) p) n)
             (polyCoeff z (z :: z :: polyShiftList z addR mulR (addR o o) q) n) := by
      cases n with
      | zero => simp only [polyCoeff, hR.2.2.1]
      | succ k =>
        cases k with
        | zero => simp only [polyCoeff, hR.2.2.1]
        | succ k' => simp only [polyCoeff, hF k', polyCoeff_add hR]
    have hF_add : mulR x3 (mulR inv4chi (addR (mulR omega (polyCoeff z (polyShiftList z addR mulR (addR o o) (polyAddList addR p q)) n))
        (negR (addR (polyCoeff z (z :: z :: polyShiftList z addR mulR (addR o o) (polyAddList addR p q)) n)
          (mulR (addR o o) (polyCoeff z (z :: polyShiftList z addR mulR (addR o o) (polyAddList addR p q)) n)))))) =
      addR (mulR x3 (mulR inv4chi (addR (mulR omega (polyCoeff z (polyShiftList z addR mulR (addR o o) p) n))
        (negR (addR (polyCoeff z (z :: z :: polyShiftList z addR mulR (addR o o) p) n)
          (mulR (addR o o) (polyCoeff z (z :: polyShiftList z addR mulR (addR o o) p) n)))))))
        (mulR x3 (mulR inv4chi (addR (mulR omega (polyCoeff z (polyShiftList z addR mulR (addR o o) q) n))
        (negR (addR (polyCoeff z (z :: z :: polyShiftList z addR mulR (addR o o) q) n)
          (mulR (addR o o) (polyCoeff z (z :: polyShiftList z addR mulR (addR o o) q) n))))))) := by
      rw [hF0, hF1, hF2, hR.2.2.2.2.2.2.2 omega, hR.2.2.2.2.2.2.2 (addR o o),
          cr_add4 hR (polyCoeff z (z :: z :: polyShiftList z addR mulR (addR o o) p) n),
          cr_neg_add hR,
          cr_add4 hR (mulR omega (polyCoeff z (polyShiftList z addR mulR (addR o o) p) n)),
          hR.2.2.2.2.2.2.2 inv4chi, hR.2.2.2.2.2.2.2 x3]
    rw [hF_add]
    rw [cr_add4 hR (mulR x2 (polyCoeff z (z :: p) n)) (mulR x2 (polyCoeff z (z :: q) n))]
    exact cr_add4 hR _ _ _ _
  have hActSmulV : ∀ a x v, actP x (smulP a v) = smulP a (actP x v) := by
    intro a ⟨x1, x2, x3⟩ v
    induction v using Quot.ind with | _ p =>
    apply Quot.sound; intro n
    have hE := polyShift_smul hR (negR (addR o o)) a p
    have hF := polyShift_smul hR (addR o o) a p
    simp only [whitActList, whitEList, whitHList, whitFList,
               polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_neg hR]
    have hE_eq : polyCoeff z (polyShiftList z addR mulR (negR (addR o o)) (polySmulList mulR a p)) n =
        mulR a (polyCoeff z (polyShiftList z addR mulR (negR (addR o o)) p) n) := by
      rw [hE n, polyCoeff_smul hR]
    have hH_eq : polyCoeff z (z :: polySmulList mulR a p) n =
        mulR a (polyCoeff z (z :: p) n) := by
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR]
      | succ k => simp only [polyCoeff, polyCoeff_smul hR]
    have hF0 : polyCoeff z (polyShiftList z addR mulR (addR o o) (polySmulList mulR a p)) n =
        mulR a (polyCoeff z (polyShiftList z addR mulR (addR o o) p) n) := by
      rw [hF n, polyCoeff_smul hR]
    have hF1 : polyCoeff z (z :: polyShiftList z addR mulR (addR o o) (polySmulList mulR a p)) n =
        mulR a (polyCoeff z (z :: polyShiftList z addR mulR (addR o o) p) n) := by
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR]
      | succ k => simp only [polyCoeff, hF k, polyCoeff_smul hR]
    have hF2 : polyCoeff z (z :: z :: polyShiftList z addR mulR (addR o o) (polySmulList mulR a p)) n =
        mulR a (polyCoeff z (z :: z :: polyShiftList z addR mulR (addR o o) p) n) := by
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR]
      | succ k =>
        cases k with
        | zero => simp only [polyCoeff, cr_mul_zero hR]
        | succ k' => simp only [polyCoeff, hF k', polyCoeff_smul hR]
    rw [hE_eq, hH_eq, hF0, hF1, hF2,
        cr_mul_left_comm hR omega a, cr_mul_left_comm hR (addR o o) a,
        ← hR.2.2.2.2.2.2.2 a, ← cr_mul_neg hR a, ← hR.2.2.2.2.2.2.2 a,
        cr_mul_left_comm hR inv4chi a, cr_mul_left_comm hR x3 a,
        cr_mul_left_comm hR chi a, cr_mul_left_comm hR x1 a, cr_mul_left_comm hR x2 a,
        ← hR.2.2.2.2.2.2.2 a, ← hR.2.2.2.2.2.2.2 a]
  -- Compute F(E p) and E(F p) cleanly
  let two := addR o o
  let negTwo := negR two
  have hFE_eval : ∀ p : List R,
      actP (sl2F z o) (actP (sl2E z o) (Quot.mk (PolyRel z) p)) =
      Quot.mk (PolyRel z) (polySmulList mulR (mulR inv4chi chi)
        (polyAddList addR (polySmulList mulR omega p)
          (polyNegList negR (polyAddList addR (z :: z :: p) (polySmulList mulR two (z :: p)))))) := by
    intro p
    rw [hActE, hActF]
    apply Quot.sound
    have hsh : PolyRel z (polyShiftList z addR mulR two (whitEList z addR negR mulR o chi p))
                         (polySmulList mulR chi p) := by
      intro n
      have h1 := polyShift_smul hR two chi (polyShiftList z addR mulR negTwo p) n
      have h2 := polyShift_comp hR two negTwo p n
      have h3 : addR two negTwo = z := cr_add_neg hR two
      have h4 := polyShift_zero hR p n
      simp only [whitEList]
      rw [h1, polyCoeff_smul hR, h2, h3, h4, polyCoeff_smul hR]
    intro n
    simp only [whitFList, polyCoeff_smul hR, polyCoeff_add hR, polyCoeff_neg hR]
    have h0 : polyCoeff z (polyShiftList z addR mulR two (whitEList z addR negR mulR o chi p)) n =
        mulR chi (polyCoeff z p n) := by rw [hsh n, polyCoeff_smul hR]
    have h1 : polyCoeff z (z :: polyShiftList z addR mulR two (whitEList z addR negR mulR o chi p)) n =
        mulR chi (polyCoeff z (z :: p) n) := by
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR]
      | succ k => simp only [polyCoeff, hsh k, polyCoeff_smul hR]
    have h2 : polyCoeff z (z :: z :: polyShiftList z addR mulR two (whitEList z addR negR mulR o chi p)) n =
        mulR chi (polyCoeff z (z :: z :: p) n) := by
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR]
      | succ k =>
        cases k with
        | zero => simp only [polyCoeff, cr_mul_zero hR]
        | succ k' => simp only [polyCoeff, hsh k', polyCoeff_smul hR]
    rw [h0, h1, h2, cr_mul_left_comm hR omega chi, cr_mul_left_comm hR two chi,
        ← hR.2.2.2.2.2.2.2 chi, ← cr_mul_neg hR chi, ← hR.2.2.2.2.2.2.2 chi,
        ← hR.2.2.2.2.1 inv4chi chi]
  have hEF_eval : ∀ p : List R,
      actP (sl2E z o) (actP (sl2F z o) (Quot.mk (PolyRel z) p)) =
      Quot.mk (PolyRel z) (polySmulList mulR (mulR inv4chi chi)
        (polyAddList addR (polySmulList mulR omega p)
          (polyAddList addR (polyNegList negR (z :: z :: p)) (polySmulList mulR two (z :: p))))) := by
    intro p
    rw [hActF, hActE]
    apply Quot.sound
    -- Compute shift(-2) of (omega*q - (x^2*q + 2*x*q)) where q = shift(2) p
    -- Note: shift(-2) q = p, shift(-2)(x*q) = (x-2)*p, shift(-2)(x^2*q) = (x-2)^2*p = x^2*p - 4*x*p + 4*p
    -- Wait: (x-2)^2 + 2(x-2) = x^2 - 4x + 4 + 2x - 4 = x^2 - 2x!
    let q := polyShiftList z addR mulR two p
    have hq_sh : PolyRel z (polyShiftList z addR mulR negTwo q) p := by
      intro n
      rw [polyShift_comp hR negTwo two p n, hR.2.2.2.1, polyShift_zero hR p n]
    have hxq_sh : PolyRel z (polyShiftList z addR mulR negTwo (z :: q))
                            (polyAddList addR (polySmulList mulR negTwo p) (z :: p)) := by
      intro n
      rw [polyShift_mulX hR negTwo q n, polyCoeff_add hR, polyCoeff_add hR,
          polyCoeff_smul hR, polyCoeff_smul hR, hq_sh n]
      congr 1
      cases n with
      | zero => rfl
      | succ k => exact hq_sh k
    have hx2q_sh : PolyRel z (polyShiftList z addR mulR negTwo (z :: z :: q))
                             (polyAddList addR
                               (polySmulList mulR negTwo (polyAddList addR (polySmulList mulR negTwo p) (z :: p)))
                               (z :: polyAddList addR (polySmulList mulR negTwo p) (z :: p))) := by
      intro n
      rw [polyShift_mulX hR negTwo (z :: q) n, polyCoeff_add hR, polyCoeff_add hR,
          polyCoeff_smul hR, polyCoeff_smul hR, hxq_sh n]
      congr 1
      cases n with
      | zero => rfl
      | succ k => exact hxq_sh k
    intro n
    simp only [whitEList, whitFList]
    rw [polyCoeff_smul hR, polyShift_smul hR negTwo inv4chi _ n, polyCoeff_smul hR,
        polyShift_add_poly hR negTwo _ _ n, polyCoeff_add hR,
        polyShift_smul hR negTwo omega q n, polyCoeff_smul hR, hq_sh n]
    have hneg_sh : ∀ r, PolyRel z (polyShiftList z addR mulR negTwo (polyNegList negR r))
                                  (polyNegList negR (polyShiftList z addR mulR negTwo r)) := by
      intro r
      have hr : PolyRel z (polyNegList negR r) (polySmulList mulR (negR o) r) := by
        intro k; rw [polyCoeff_neg hR, polyCoeff_smul hR, cr_neg_mul hR, hR.2.2.2.2.2.2.1]
      intro k
      rw [polyShift_respects hR negTwo hr k, polyShift_smul hR negTwo (negR o) r k,
          polyCoeff_smul hR, cr_neg_mul hR, hR.2.2.2.2.2.2.1, polyCoeff_neg hR]
    rw [hneg_sh _ n, polyCoeff_neg hR, polyShift_add_poly hR negTwo _ _ n, polyCoeff_add hR,
        polyShift_smul hR negTwo two (z :: q) n, polyCoeff_smul hR, hx2q_sh n, hxq_sh n]
    simp only [polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_neg hR]
    rw [← hR.2.2.2.2.1 chi inv4chi, hR.2.2.2.2.2.1 chi inv4chi]
    congr 1; congr 1
    -- Show -((-2)*((-2)*p + x*p) + x*((-2)*p + x*p) + 2*((-2)*p + x*p)) = -(x^2*p) + 2*x*p
    -- Notice (-2)*u + 2*u = 0!
    let u := addR (mulR negTwo (polyCoeff z p n)) (polyCoeff z (z :: p) n)
    have hcancel : addR (mulR negTwo u) (mulR two u) = z := by
      rw [← cr_add_mul hR, hR.2.2.2.1, cr_zero_mul hR]
    have hxu : polyCoeff z (z :: polyAddList addR (polySmulList mulR negTwo p) (z :: p)) n =
        addR (mulR negTwo (polyCoeff z (z :: p) n)) (polyCoeff z (z :: z :: p) n) := by
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR, hR.2.2.1]
      | succ k => simp only [polyCoeff, polyCoeff_add hR, polyCoeff_smul hR]
    rw [hxu]
    change negR (addR (addR (mulR negTwo u) (addR (mulR negTwo (polyCoeff z (z :: p) n)) (polyCoeff z (z :: z :: p) n)))
                      (mulR two u)) =
           addR (negR (polyCoeff z (z :: z :: p) n)) (mulR two (polyCoeff z (z :: p) n))
    rw [hR.2.1 (mulR negTwo u), hR.1 _ (mulR negTwo u) (mulR two u), hcancel, cr_add_zero hR,
        cr_neg_add hR, hR.2.1, cr_neg_mul hR, cr_neg_neg hR]
  -- Verify the 3 sl_2 bracket relations on generators (H, E), (H, F), (E, F)
  have hBrHE : ∀ p, actP (sl2Bracket addR negR mulR (sl2H z o) (sl2E z o)) (Quot.mk (PolyRel z) p) =
      addP (actP (sl2H z o) (actP (sl2E z o) (Quot.mk (PolyRel z) p)))
           (negP (actP (sl2E z o) (actP (sl2H z o) (Quot.mk (PolyRel z) p)))) := by
    intro p
    rw [sl2_bracket_HE hR]
    refine (hActAddX (sl2E z o) (sl2E z o) (Quot.mk (PolyRel z) p)).trans ?_
    rw [hActE p, hActH (whitEList z addR negR mulR o chi p), hActH p, hActE (whitHList z p)]
    apply Quot.sound; intro n
    have h1 := polyShift_mulX hR negTwo p n
    simp only [whitEList, whitHList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_neg hR]
    let q := polyShiftList z addR mulR negTwo p
    have hq_x : polyCoeff z (z :: polySmulList mulR chi q) n = mulR chi (polyCoeff z (z :: q) n) := by
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR]
      | succ k => simp only [polyCoeff, polyCoeff_smul hR]
    change addR (mulR chi (polyCoeff z q n)) (mulR chi (polyCoeff z q n)) =
      addR (polyCoeff z (z :: polySmulList mulR chi q) n)
           (negR (mulR chi (polyCoeff z (polyShiftList z addR mulR negTwo (z :: p)) n)))
    rw [hq_x, h1, polyCoeff_add hR, polyCoeff_smul hR, hR.2.2.2.2.2.2.2 chi,
        cr_neg_add hR (mulR chi (mulR negTwo (polyCoeff z q n))) (mulR chi (polyCoeff z (z :: q) n)),
        hR.2.1 (negR (mulR chi (mulR negTwo (polyCoeff z q n)))),
        ← hR.1, cr_add_neg hR, hR.2.2.1]
    change addR (mulR chi (polyCoeff z q n)) (mulR chi (polyCoeff z q n)) =
      negR (mulR chi (mulR (negR two) (polyCoeff z q n)))
    rw [cr_neg_mul hR, cr_mul_neg hR, cr_neg_neg hR,
        cr_mul_left_comm hR chi two]
    change addR (mulR chi (polyCoeff z q n)) (mulR chi (polyCoeff z q n)) =
      mulR (addR o o) (mulR chi (polyCoeff z q n))
    rw [cr_add_mul hR o o, hR.2.2.2.2.2.2.1]
  have hBrHF : ∀ p, actP (sl2Bracket addR negR mulR (sl2H z o) (sl2F z o)) (Quot.mk (PolyRel z) p) =
      addP (actP (sl2H z o) (actP (sl2F z o) (Quot.mk (PolyRel z) p)))
           (negP (actP (sl2F z o) (actP (sl2H z o) (Quot.mk (PolyRel z) p)))) := by
    intro p
    have hneg_act : ∀ x w, actP (sl2Neg negR x) w = negP (actP x w) := by
      intro x w
      apply rm_add_left_cancel hPMod (u := actP x w)
      rw [← hActAddX, rm_add_neg (sl2_isRModule hR), rm_add_neg hPMod]
      have h0 := hActSmulX z (sl2Zero z) w
      rw [rm_zero_smul hR (sl2_isRModule hR), rm_zero_smul hR hPMod] at h0; exact h0
    rw [sl2_bracket_HF hR]
    refine (hneg_act (sl2Add addR (sl2F z o) (sl2F z o)) (Quot.mk (PolyRel z) p)).trans ?_
    refine (congrArg negP (hActAddX (sl2F z o) (sl2F z o) (Quot.mk (PolyRel z) p))).trans ?_
    rw [hActF p, hActH (whitFList z o addR negR mulR omega inv4chi p), hActH p, hActF (whitHList z p)]
    apply Quot.sound; intro n
    have h1 := polyShift_mulX hR two p
    simp only [whitFList, whitHList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_neg hR]
    let q := polyShiftList z addR mulR two p
    have hq0 : polyCoeff z (polyShiftList z addR mulR two (z :: p)) n =
        addR (mulR two (polyCoeff z q n)) (polyCoeff z (z :: q) n) := by
      rw [h1 n, polyCoeff_add hR, polyCoeff_smul hR]
    have hq1 : polyCoeff z (z :: polyShiftList z addR mulR two (z :: p)) n =
        addR (mulR two (polyCoeff z (z :: q) n)) (polyCoeff z (z :: z :: q) n) := by
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR, hR.2.2.1]
      | succ k => simp only [polyCoeff, h1 k, polyCoeff_add hR, polyCoeff_smul hR]; rfl
    have hq2 : polyCoeff z (z :: z :: polyShiftList z addR mulR two (z :: p)) n =
        addR (mulR two (polyCoeff z (z :: z :: q) n)) (polyCoeff z (z :: z :: z :: q) n) := by
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR, hR.2.2.1]
      | succ k =>
        cases k with
        | zero => simp only [polyCoeff, cr_mul_zero hR, hR.2.2.1]
        | succ k' => simp only [polyCoeff, h1 k', polyCoeff_add hR, polyCoeff_smul hR]; rfl
    have hLHS_x : polyCoeff z (z :: polySmulList mulR inv4chi
        (polyAddList addR (polySmulList mulR omega q)
          (polyNegList negR (polyAddList addR (z :: z :: q) (polySmulList mulR two (z :: q)))))) n =
        mulR inv4chi (addR (mulR omega (polyCoeff z (z :: q) n))
          (negR (addR (polyCoeff z (z :: z :: z :: q) n) (mulR two (polyCoeff z (z :: z :: q) n))))) := by
      cases n with
      | zero =>
        simp only [polyCoeff, cr_mul_zero hR, cr_neg_zero hR, hR.2.2.1]
      | succ k =>
        simp only [polyCoeff, polyCoeff_smul hR, polyCoeff_add hR, polyCoeff_neg hR]
    rw [hLHS_x, hq0, hq1, hq2]
    let A := addR (mulR omega (polyCoeff z q n))
               (negR (addR (polyCoeff z (z :: z :: q) n) (mulR two (polyCoeff z (z :: q) n))))
    let B := addR (mulR omega (polyCoeff z (z :: q) n))
               (negR (addR (polyCoeff z (z :: z :: z :: q) n) (mulR two (polyCoeff z (z :: z :: q) n))))
    have hRHS_eq : addR (mulR omega (addR (mulR two (polyCoeff z q n)) (polyCoeff z (z :: q) n)))
        (negR (addR (addR (mulR two (polyCoeff z (z :: z :: q) n)) (polyCoeff z (z :: z :: z :: q) n))
                    (mulR two (addR (mulR two (polyCoeff z (z :: q) n)) (polyCoeff z (z :: z :: q) n))))) =
        addR (mulR two A) B := by
      simp only [A, B, hR.2.2.2.2.2.2.2, cr_mul_neg hR, cr_add4 hR, cr_neg_add hR,
                 cr_mul_left_comm hR omega two]
    rw [hRHS_eq]
    change negR (addR (mulR inv4chi A) (mulR inv4chi A)) =
      addR (mulR inv4chi B) (negR (mulR inv4chi (addR (mulR two A) B)))
    rw [hR.2.2.2.2.2.2.2 inv4chi (mulR two A) B,
        cr_neg_add hR (mulR inv4chi (mulR two A)) (mulR inv4chi B),
        hR.2.1 (negR (mulR inv4chi (mulR two A))), ← hR.1, cr_add_neg hR, hR.2.2.1,
        cr_mul_left_comm hR inv4chi two]
    change negR (addR (mulR inv4chi A) (mulR inv4chi A)) =
      negR (mulR (addR o o) (mulR inv4chi A))
    rw [cr_add_mul hR o o, hR.2.2.2.2.2.2.1]
  have hBrEF : ∀ p, actP (sl2Bracket addR negR mulR (sl2E z o) (sl2F z o)) (Quot.mk (PolyRel z) p) =
      addP (actP (sl2E z o) (actP (sl2F z o) (Quot.mk (PolyRel z) p)))
           (negP (actP (sl2F z o) (actP (sl2E z o) (Quot.mk (PolyRel z) p)))) := by
    intro p
    rw [sl2_bracket_EF hR, hActH, hEF_eval, hFE_eval]
    apply Quot.sound; intro n
    simp only [whitHList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_neg hR]
    rw [← cr_mul_neg hR, ← hR.2.2.2.2.2.2.2, cr_neg_add hR, cr_neg_neg hR,
        cr_add4 hR, cr_add_neg hR, hR.2.2.1, cr_add4 hR,
        hR.2.2.2.1, hR.2.2.1, ← cr_add_mul hR two two, ← hR.2.2.2.2.1,
        hR.2.2.2.2.2.1 (mulR inv4chi chi), hR.2.2.2.2.2.1 inv4chi chi, h4chi,
        hR.2.2.2.2.2.2.1]
  have hLieMod : IsLieModule o addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
      zP addP negP smulP actP := by
    refine ⟨hPMod, hActAddX, hActSmulX, hActAddV, hActSmulV, ?_⟩
    -- Prove bracket relation by bilinearity on the 3 basis elements
    let D : Sl2 R → Sl2 R → Poly R z → Poly R z := fun x y v =>
      addP (actP (sl2Bracket addR negR mulR x y) v)
           (negP (addP (actP x (actP y v)) (negP (actP y (actP x v)))))
    have hLie := sl2_isLieAlgebra hR
    have hD_zero_iff : ∀ x y v, D x y v = zP →
        actP (sl2Bracket addR negR mulR x y) v = addP (actP x (actP y v)) (negP (actP y (actP x v))) := by
      intro x y v h0
      have h1 := congrArg (fun t => addP t (addP (actP x (actP y v)) (negP (actP y (actP x v))))) h0
      rw [hPMod.1, hPMod.2.2.2.1, rm_add_zero hPMod, hPMod.2.2.1] at h1
      exact h1
    have hD_self : ∀ x v, D x x v = zP := by
      intro x v; simp only [D, hLie.2.2.2.2.2.1]
      have h0 : actP (sl2Zero z) v = zP := by
        have h := hActSmulX z (sl2Zero z) v
        rw [rm_zero_smul hR (sl2_isRModule hR), rm_zero_smul hR hPMod] at h; exact h
      rw [h0, rm_add_neg hPMod, rm_neg_zero hPMod]; rfl
    have hD_skew : ∀ x y v, D x y v = zP → D y x v = zP := by
      intro x y v hxy
      have heq := hD_zero_iff x y v hxy
      have hSkew : sl2Bracket addR negR mulR y x = sl2Neg negR (sl2Bracket addR negR mulR x y) := by
        have h0 := hLie.2.2.2.2.2.1 (sl2Add addR x y)
        rw [hLie.2.1, hLie.2.2.2.1, hLie.2.2.2.1, hLie.2.2.2.2.2.1, hLie.2.2.2.2.2.1,
            hLie.1.2.2.1, rm_add_zero hLie.1] at h0
        apply rm_add_left_cancel hLie.1 (u := sl2Bracket addR negR mulR x y)
        rw [h0, rm_add_neg hLie.1]
      have hneg_act : ∀ u w, actP (sl2Neg negR u) w = negP (actP u w) := by
        intro u w
        apply rm_add_left_cancel hPMod (u := actP u w)
        rw [← hActAddX, rm_add_neg hLie.1, rm_add_neg hPMod]
        have h0 := hActSmulX z (sl2Zero z) w
        rw [rm_zero_smul hR hLie.1, rm_zero_smul hR hPMod] at h0; exact h0
      have hnn : ∀ w : Poly R z, negP (negP w) = w := fun w =>
        rm_add_left_cancel hPMod (u := negP w) (by rw [rm_add_neg hPMod, hPMod.2.2.2.1])
      simp only [D]
      rw [hSkew, hneg_act, heq, rm_neg_add hPMod, rm_neg_add hPMod, hnn, hnn,
          hPMod.2.1 (negP (actP y (actP x v))) (actP x (actP y v)),
          rm_add4 hPMod, hPMod.2.2.2.1, rm_add_neg hPMod]
      rfl
    have hD_basis : ∀ x y v,
        (x = sl2E z o ∨ x = sl2H z o ∨ x = sl2F z o) →
        (y = sl2E z o ∨ y = sl2H z o ∨ y = sl2F z o) → D x y v = zP := by
      intro x y v hx hy
      induction v using Quot.ind with
      | _ p =>
      have hmk : ∀ a b, actP (sl2Bracket addR negR mulR a b) (Quot.mk (PolyRel z) p) =
          addP (actP a (actP b (Quot.mk (PolyRel z) p)))
               (negP (actP b (actP a (Quot.mk (PolyRel z) p)))) →
          D a b (Quot.mk (PolyRel z) p) = zP := by
        intro a b h; simp only [D, h, rm_add_neg hPMod]
      let vp : Poly R z := Quot.mk (PolyRel z) p
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hD_self _ vp
      · exact hD_skew _ _ vp (hmk _ _ (hBrHE p))
      · exact hmk _ _ (hBrEF p)
      · exact hmk _ _ (hBrHE p)
      · exact hD_self _ vp
      · exact hmk _ _ (hBrHF p)
      · exact hD_skew _ _ vp (hmk _ _ (hBrEF p))
      · exact hD_skew _ _ vp (hmk _ _ (hBrHF p))
      · exact hD_self _ vp
    have hD_addL : ∀ x1 x2 y v, D (sl2Add addR x1 x2) y v = addP (D x1 y v) (D x2 y v) := by
      intro x1 x2 y v
      simp only [D, hLie.2.1, hActAddX, hActAddV, rm_neg_add hPMod]
      rw [rm_add4 hPMod (negP (actP x1 (actP y v))) (negP (actP x2 (actP y v)))
                        (negP (negP (actP y (actP x1 v)))) (negP (negP (actP y (actP x2 v))))]
      exact rm_add4 hPMod _ _ _ _
    have hD_smulL : ∀ a x y v, D (sl2Smul mulR a x) y v = smulP a (D x y v) := by
      intro a x y v
      have hsmul_neg : ∀ c w, smulP c (negP w) = negP (smulP c w) := fun c w =>
        rm_add_left_cancel hPMod (u := smulP c w)
          (by rw [← hPMod.2.2.2.2.1, rm_add_neg hPMod, rm_smul_zero hPMod, rm_add_neg hPMod])
      simp only [D, hLie.2.2.1, hActSmulX, hActSmulV, hPMod.2.2.2.2.1, hsmul_neg]
    have hD_all : ∀ x y v, D x y v = zP := by
      have h1 : ∀ x y v, (y = sl2E z o ∨ y = sl2H z o ∨ y = sl2F z o) → D x y v = zP := by
        intro x y v hy
        rw [sl2_expand hR x, hD_addL, hD_addL, hD_smulL, hD_smulL, hD_smulL,
            hD_basis _ _ _ (Or.inl rfl) hy, hD_basis _ _ _ (Or.inr (Or.inl rfl)) hy,
            hD_basis _ _ _ (Or.inr (Or.inr rfl)) hy,
            rm_smul_zero hPMod, rm_smul_zero hPMod, rm_smul_zero hPMod]
        rfl
      intro x y v
      apply hD_skew y x v
      rw [sl2_expand hR y, hD_addL, hD_addL, hD_smulL, hD_smulL, hD_smulL,
          hD_skew _ _ _ (h1 x _ v (Or.inl rfl)),
          hD_skew _ _ _ (h1 x _ v (Or.inr (Or.inl rfl))),
          hD_skew _ _ _ (h1 x _ v (Or.inr (Or.inr rfl))),
          rm_smul_zero hPMod, rm_smul_zero hPMod, rm_smul_zero hPMod]
      rfl
    intro x y v
    exact hD_zero_iff x y v (hD_all x y v)
  -- Casimir = omega * id
  have hCasOmega : ∀ p, sl2Casimir z o addP actP p = smulP omega p := by
    intro u
    induction u using Quot.ind with
    | _ p =>
    simp only [sl2Casimir]
    rw [hFE_eval p, hActH p, hActH (whitHList z p)]
    apply Quot.sound; intro n
    simp only [whitHList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_neg hR]
    let t := addR (mulR omega (polyCoeff z p n))
               (negR (addR (polyCoeff z (z :: z :: p) n) (mulR two (polyCoeff z (z :: p) n))))
    have h4 : addR (addR (mulR (mulR inv4chi chi) t) (mulR (mulR inv4chi chi) t))
                   (addR (mulR (mulR inv4chi chi) t) (mulR (mulR inv4chi chi) t)) = t := by
      rw [← cr_add_mul hR _ _ t, ← cr_add_mul hR _ _ t]
      have hcoef : addR (addR (mulR inv4chi chi) (mulR inv4chi chi))
                        (addR (mulR inv4chi chi) (mulR inv4chi chi)) = o := by
        rw [← hR.2.2.2.2.2.2.1 (mulR inv4chi chi), ← cr_add_mul hR o o, ← cr_add_mul hR (addR o o),
            hR.2.2.2.2.2.1 inv4chi chi, h4chi]
      rw [hcoef, hR.2.2.2.2.2.2.1]
    change addR (addR (addR (mulR (mulR inv4chi chi) t) (mulR (mulR inv4chi chi) t))
                      (addR (mulR (mulR inv4chi chi) t) (mulR (mulR inv4chi chi) t)))
                (addR (polyCoeff z (z :: z :: p) n) (addR (polyCoeff z (z :: p) n) (polyCoeff z (z :: p) n))) =
           mulR omega (polyCoeff z p n)
    rw [h4]
    have htwo : addR (polyCoeff z (z :: p) n) (polyCoeff z (z :: p) n) =
        mulR two (polyCoeff z (z :: p) n) := by
      simp only [two, cr_add_mul hR, hR.2.2.2.2.2.2.1]
    rw [htwo]
    simp only [t]
    rw [hR.1, hR.2.2.2.1, cr_add_zero hR]
  -- Helper: chi != z and negTwo != z
  have hChiNe : chi ≠ z := by
    intro hc
    rw [hc, cr_zero_mul hR, cr_mul_zero hR] at h4chi
    exact hDom.2.1 h4chi.symm
  have hNegTwoNe : negTwo ≠ z := by
    intro hnt
    have h2z : two = z := by
      have h := congrArg negR hnt
      rw [cr_neg_neg hR, cr_neg_zero hR] at h; exact h
    have h2nat : natMul z addR 2 o = two := by simp only [natMul, two, hR.2.2.1]
    exact hChar0 2 (Nat.zero_lt_succ 1) (by rw [h2nat]; exact h2z)
  -- Quot.exact for PolyRel (equivalence relation)
  have hQuotEq : ∀ (p q : List R), Quot.mk (PolyRel z) p = Quot.mk (PolyRel z) q → PolyRel z p q := by
    intro p q h
    let eval : Nat → Poly R z → R := fun n =>
      Quot.lift (fun r => polyCoeff z r n) (fun _ _ hr => hr n)
    intro n
    exact congrArg (eval n) h
  refine ⟨zP, addP, negP, smulP, actP, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          hLieMod, hCasOmega, ?_, ?_⟩
  · -- Matching character: Wh_chi <-> constant polynomial
    intro chiMap hchiE hchiChar u
    induction u using Quot.ind with
    | _ p =>
    constructor
    · intro hv
      have hE := hv (sl2E z o) ⟨rfl, rfl⟩
      rw [hchiE, hActE] at hE
      have hRel := hQuotEq _ _ hE
      have hShiftEq : PolyRel z (polyShiftList z addR mulR negTwo p) p := by
        intro n
        have hn := hRel n
        simp only [whitEList, polyCoeff_smul hR] at hn
        have hsub : mulR chi (addR (polyCoeff z (polyShiftList z addR mulR negTwo p) n)
                                   (negR (polyCoeff z p n))) = z := by
          rw [hR.2.2.2.2.2.2.2, cr_mul_neg hR, hn, cr_add_neg hR]
        rcases hDom.2.2 _ _ hsub with hc | hd
        · exact absurd hc hChiNe
        · exact cr_eq_of_sub_eq_zero hR hd
      exact ⟨polyCoeff z p 0, Quot.sound (poly_const_of_shift_eq hDom hChar0 hNegTwoNe p hShiftEq)⟩
    · rintro ⟨a, ha⟩
      rw [ha]
      rintro ⟨x1, x2, x3⟩ ⟨hx2, hx3⟩
      dsimp only at hx2 hx3
      have hxEq : (⟨x1, x2, x3⟩ : Sl2 R) = sl2Smul mulR x1 (sl2E z o) := by
        change (x1, x2, x3) = (mulR x1 o, mulR x1 z, mulR x1 z)
        rw [cr_mul_one hR, cr_mul_zero hR, hx2, hx3]
      have hchiX : chiMap (x1, x2, x3) = mulR x1 chi := by
        rw [hxEq, hchiChar.2.1 x1 (sl2E z o) ⟨rfl, rfl⟩, hchiE]
      rw [hchiX, hxEq]
      refine (hActSmulX x1 (sl2E z o) (Quot.mk (PolyRel z) [a])).trans ?_
      refine (congrArg (smulP x1) (hActE [a])).trans ?_
      apply Quot.sound; intro n
      simp only [whitEList, polyShiftList, polyCoeff_smul hR, polyCoeff_add hR]
      cases n with
      | zero => simp only [polyCoeff, cr_mul_zero hR, cr_add_zero hR, hR.2.2.2.2.1]
      | succ k => simp only [polyCoeff, cr_mul_zero hR, cr_add_zero hR]
  · -- Mismatched character: Wh_eta = {0}
    intro etaMap hetaNe _ u hv
    induction u using Quot.ind with
    | _ p =>
    have hE := hv (sl2E z o) ⟨rfl, rfl⟩
    rw [hActE] at hE
    have hRel := hQuotEq _ _ hE
    exact Quot.sound (poly_zero_of_shift_scale hDom negTwo chi (etaMap (sl2E z o)) hetaNe p hRel)

end OMA.S_mo_61977

theorem OMA.solution : type_of% @OMA.S_mo_61977.main :=
  ⟨OMA.S_mo_61977.part1_qds_general, OMA.S_mo_61977.part2_sl2_casimir,
   OMA.S_mo_61977.part3_kostant_whittaker⟩
