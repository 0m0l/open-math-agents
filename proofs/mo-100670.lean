import OMAStatements.S_mo_100670

namespace OMA.P_mo_100670

open OMA.S_mo_100670

/-! ## Section 1: Abelian Group & Mixed Complex Helpers + Connes' SBI Exactness -/

private theorem ab_add_zero (A : AbGrp) (x : A.G) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_neg_add_cancel (A : AbGrp) (x : A.G) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg_cancel]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  calc A.neg A.zero = A.add A.zero (A.neg A.zero) := (A.zero_add _).symm
    _ = A.zero := A.add_neg_cancel A.zero

private theorem ab_neg_neg (A : AbGrp) (x : A.G) : A.neg (A.neg x) = x := by
  calc A.neg (A.neg x)
      = A.add (A.neg (A.neg x)) A.zero := (ab_add_zero A _).symm
    _ = A.add (A.neg (A.neg x)) (A.add (A.neg x) x) := by rw [ab_neg_add_cancel]
    _ = A.add (A.add (A.neg (A.neg x)) (A.neg x)) x := (A.add_assoc _ _ _).symm
    _ = A.add A.zero x := by rw [ab_neg_add_cancel]
    _ = x := A.zero_add x

private theorem ab_neg_add (A : AbGrp) (x y : A.G) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have hsum : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    calc A.add (A.add x y) (A.add (A.neg x) (A.neg y))
        = A.add (A.add (A.add x y) (A.neg x)) (A.neg y) := (A.add_assoc _ _ _).symm
      _ = A.add (A.add x (A.add y (A.neg x))) (A.neg y) := by rw [A.add_assoc x y (A.neg x)]
      _ = A.add (A.add x (A.add (A.neg x) y)) (A.neg y) := by rw [A.add_comm y (A.neg x)]
      _ = A.add (A.add (A.add x (A.neg x)) y) (A.neg y) := by rw [← A.add_assoc x (A.neg x) y]
      _ = A.add (A.add A.zero y) (A.neg y) := by rw [A.add_neg_cancel]
      _ = A.add y (A.neg y) := by rw [A.zero_add]
      _ = A.zero := A.add_neg_cancel y
  calc A.neg (A.add x y)
      = A.add (A.neg (A.add x y)) A.zero := (ab_add_zero A _).symm
    _ = A.add (A.neg (A.add x y)) (A.add (A.add x y) (A.add (A.neg x) (A.neg y))) := by rw [hsum]
    _ = A.add (A.add (A.neg (A.add x y)) (A.add x y)) (A.add (A.neg x) (A.neg y)) := (A.add_assoc _ _ _).symm
    _ = A.add A.zero (A.add (A.neg x) (A.neg y)) := by rw [ab_neg_add_cancel]
    _ = A.add (A.neg x) (A.neg y) := A.zero_add _

private theorem ab_eq_neg_of_add_eq_zero (A : AbGrp) {x y : A.G} (h : A.add x y = A.zero) :
    x = A.neg y := by
  calc x = A.add x A.zero := (ab_add_zero A x).symm
    _ = A.add x (A.add y (A.neg y)) := by rw [A.add_neg_cancel]
    _ = A.add (A.add x y) (A.neg y) := (A.add_assoc _ _ _).symm
    _ = A.add A.zero (A.neg y) := by rw [h]
    _ = A.neg y := A.zero_add _

private theorem ab_eq_of_sub_eq_zero (A : AbGrp) {x y : A.G} (h : A.add x (A.neg y) = A.zero) :
    x = y := by
  rw [ab_eq_neg_of_add_eq_zero A h, ab_neg_neg]

private theorem ab_add4 (A : AbGrp) (a b c d : A.G) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  calc A.add (A.add a b) (A.add c d)
      = A.add a (A.add b (A.add c d)) := A.add_assoc _ _ _
    _ = A.add a (A.add (A.add b c) d) := by rw [A.add_assoc]
    _ = A.add a (A.add (A.add c b) d) := by rw [A.add_comm b c]
    _ = A.add a (A.add c (A.add b d)) := by rw [A.add_assoc]
    _ = A.add (A.add a c) (A.add b d) := (A.add_assoc _ _ _).symm

private theorem hom_zero {A B : AbGrp} (f : A.G → B.G)
    (hadd : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have h1 : f A.zero = B.add (f A.zero) (f A.zero) := by
    calc f A.zero = f (A.add A.zero A.zero) := by rw [A.zero_add]
      _ = B.add (f A.zero) (f A.zero) := hadd _ _
  calc f A.zero = B.add (f A.zero) B.zero := (ab_add_zero B _).symm
    _ = B.add (f A.zero) (B.add (f A.zero) (B.neg (f A.zero))) := by rw [B.add_neg_cancel]
    _ = B.add (B.add (f A.zero) (f A.zero)) (B.neg (f A.zero)) := (B.add_assoc _ _ _).symm
    _ = B.add (f A.zero) (B.neg (f A.zero)) := by rw [← h1]
    _ = B.zero := B.add_neg_cancel _

private theorem hom_neg {A B : AbGrp} (f : A.G → B.G)
    (hadd : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x : A.G) :
    f (A.neg x) = B.neg (f x) := by
  apply ab_eq_neg_of_add_eq_zero B
  rw [← hadd, ab_neg_add_cancel, hom_zero f hadd]

private theorem b_zero (M : MixedComplex) (n : Nat) : M.b n (M.deg (n + 1)).zero = (M.deg n).zero :=
  hom_zero (M.b n) (M.b_add n)

private theorem b_neg (M : MixedComplex) (n : Nat) (x : (M.deg (n + 1)).G) :
    M.b n ((M.deg (n + 1)).neg x) = (M.deg n).neg (M.b n x) :=
  hom_neg (M.b n) (M.b_add n) x

private theorem B_neg (M : MixedComplex) (n : Nat) (x : (M.deg n).G) :
    M.B n ((M.deg n).neg x) = (M.deg (n + 1)).neg (M.B n x) :=
  hom_neg (M.B n) (M.B_add n) x

private theorem ccHead_add (M : MixedComplex) : ∀ (n : Nat) (x y : (ccAbGrp M n).G),
    ccHead M n ((ccAbGrp M n).add x y) = (M.deg n).add (ccHead M n x) (ccHead M n y)
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, _, _ => rfl

private theorem ccDiff_add (M : MixedComplex) : ∀ (n : Nat) (x y : (ccAbGrp M (n + 1)).G),
    ccDiff M n ((ccAbGrp M (n + 1)).add x y) = (ccAbGrp M n).add (ccDiff M n x) (ccDiff M n y)
  | 0, x, y => M.b_add 0 x y
  | 1, ⟨p1, p2⟩, ⟨q1, q2⟩ => by
    let p2' : (M.deg 0).G := p2
    let q2' : (M.deg 0).G := q2
    change (M.deg 1).add (M.b 1 ((M.deg 2).add p1 q1)) (M.B 0 ((M.deg 0).add p2' q2')) =
           (M.deg 1).add ((M.deg 1).add (M.b 1 p1) (M.B 0 p2'))
                         ((M.deg 1).add (M.b 1 q1) (M.B 0 q2'))
    rw [M.b_add 1, M.B_add 0]
    exact ab_add4 (M.deg 1) _ _ _ _
  | n + 2, ⟨p1, p2⟩, ⟨q1, q2⟩ => by
    apply Prod.ext
    · change (M.deg (n + 2)).add (M.b (n + 2) ((M.deg (n + 3)).add p1 q1))
               (M.B (n + 1) (ccHead M (n + 1) ((ccAbGrp M (n + 1)).add p2 q2))) =
             (M.deg (n + 2)).add ((M.deg (n + 2)).add (M.b (n + 2) p1) (M.B (n + 1) (ccHead M (n + 1) p2)))
               ((M.deg (n + 2)).add (M.b (n + 2) q1) (M.B (n + 1) (ccHead M (n + 1) q2)))
      rw [M.b_add (n + 2), ccHead_add M (n + 1), M.B_add (n + 1)]
      exact ab_add4 (M.deg (n + 2)) _ _ _ _
    · exact ccDiff_add M n p2 q2

private theorem ccDiff_zero (M : MixedComplex) (n : Nat) :
    ccDiff M n (ccAbGrp M (n + 1)).zero = (ccAbGrp M n).zero :=
  hom_zero (ccDiff M n) (ccDiff_add M n)

private theorem ccDiff_neg (M : MixedComplex) (n : Nat) (x : (ccAbGrp M (n + 1)).G) :
    ccDiff M n ((ccAbGrp M (n + 1)).neg x) = (ccAbGrp M n).neg (ccDiff M n x) :=
  hom_neg (ccDiff M n) (ccDiff_add M n) x

private theorem hhMk_eq_zero_iff (M : MixedComplex) (n : Nat) (x : HHCycle M n) :
    hhMk M n x = hhZero M n ↔ ∃ z : (M.deg (n + 1)).G, hhVal M n x = M.b n z := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨z, hz⟩
    have h0 : hhVal M n (hhCycleZero M n) = (M.deg n).zero := by cases n <;> rfl
    rw [h0, ab_neg_zero, ab_add_zero] at hz
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    apply Quotient.sound
    refine ⟨z, ?_⟩
    have h0 : hhVal M n (hhCycleZero M n) = (M.deg n).zero := by cases n <;> rfl
    rw [h0, ab_neg_zero, ab_add_zero]
    exact hz

private theorem hcMk_eq_zero_iff (M : MixedComplex) (n : Nat) (c : HCCycle M n) :
    hcMk M n c = hcZero M n ↔ ∃ z : (ccAbGrp M (n + 1)).G, hcVal M n c = ccDiff M n z := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨z, hz⟩
    have h0 : hcVal M n (hcCycleZero M n) = (ccAbGrp M n).zero := by cases n <;> rfl
    rw [h0, ab_neg_zero, ab_add_zero] at hz
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    apply Quotient.sound
    refine ⟨z, ?_⟩
    have h0 : hcVal M n (hcCycleZero M n) = (ccAbGrp M n).zero := by cases n <;> rfl
    rw [h0, ab_neg_zero, ab_add_zero]
    exact hz

private theorem sbiI_zero_bijective (M : MixedComplex) :
    Function.Injective (sbiI M 0) ∧ Function.Surjective (sbiI M 0) := by
  constructor
  · intro x y h
    exact Quotient.inductionOn₂ x y (fun a b hab => Quotient.sound (Quotient.exact hab)) h
  · intro y
    exact Quotient.inductionOn y (fun a => ⟨hhMk M 0 a, rfl⟩)

private theorem sbi_exact_HC_succ2 (M : MixedComplex) (n : Nat) (x : HC M (n + 2)) :
    sbiS M n x = hcZero M n ↔ ∃ y : HH M (n + 2), sbiI M (n + 2) y = x := by
  constructor
  · refine Quotient.inductionOn x fun c hc => ?_
    rcases c with ⟨⟨a, r⟩, hcr⟩
    cases n with
    | zero =>
      have hr : ∃ w : (M.deg 1).G, r = M.b 0 w := (hcMk_eq_zero_iff M 0 r).mp hc
      rcases hr with ⟨w, hw⟩
      have hcycle : M.b 1 ((M.deg 2).add a ((M.deg 2).neg (M.B 1 w))) = (M.deg 1).zero := by
        rw [M.b_add 1, b_neg M 1]
        have hanti := M.bB_anticomm 0 w
        have hnegb : (M.deg 1).neg (M.b 1 (M.B 1 w)) = M.B 0 (M.b 0 w) := by
          have h1 := ab_eq_neg_of_add_eq_zero (M.deg 1) hanti
          rw [h1, ab_neg_neg]
        rw [hnegb, ← hw]
        exact hcr
      refine ⟨hhMk M 2 ⟨(M.deg 2).add a ((M.deg 2).neg (M.B 1 w)), hcycle⟩, ?_⟩
      apply Quotient.sound
      refine ⟨((M.deg 3).zero, (M.deg 1).neg w), ?_⟩
      apply Prod.ext
      · change (M.deg 2).add ((M.deg 2).add a ((M.deg 2).neg (M.B 1 w))) ((M.deg 2).neg a) =
               (M.deg 2).add (M.b 2 (M.deg 3).zero) (M.B 1 ((M.deg 1).neg w))
        rw [b_zero M 2, (M.deg 2).zero_add, B_neg M 1]
        rw [(M.deg 2).add_comm a, (M.deg 2).add_assoc, (M.deg 2).add_neg_cancel, ab_add_zero]
      · change (M.deg 0).add (M.deg 0).zero ((M.deg 0).neg r) = M.b 0 ((M.deg 1).neg w)
        rw [(M.deg 0).zero_add, b_neg M 0, hw]
    | succ m =>
      have hr : ∃ w : (ccAbGrp M (m + 2)).G, r = ccDiff M (m + 1) w :=
        (hcMk_eq_zero_iff M (m + 1) ⟨r, congrArg Prod.snd hcr⟩).mp hc
      rcases hr with ⟨w, hw⟩
      have hBhead : M.B (m + 1) (ccHead M (m + 1) r) = M.B (m + 1) (M.b (m + 1) (ccHead M (m + 2) w)) := by
        rw [hw]
        cases m with
        | zero =>
          rcases w with ⟨w1, w2⟩
          let w2' : (M.deg 0).G := w2
          change M.B 1 ((M.deg 1).add (M.b 1 w1) (M.B 0 w2')) = M.B 1 (M.b 1 w1)
          rw [M.B_add 1, M.B_sq 0, ab_add_zero]
        | succ k =>
          rcases w with ⟨w1, w2⟩
          change M.B (k + 2) ((M.deg (k + 2)).add (M.b (k + 2) w1) (M.B (k + 1) (ccHead M (k + 1) w2))) =
                 M.B (k + 2) (M.b (k + 2) w1)
          rw [M.B_add (k + 2), M.B_sq (k + 1), ab_add_zero]
      have hcycle : M.b (m + 2) ((M.deg (m + 3)).add a ((M.deg (m + 3)).neg (M.B (m + 2) (ccHead M (m + 2) w)))) =
          (M.deg (m + 2)).zero := by
        rw [M.b_add (m + 2), b_neg M (m + 2)]
        have hanti := M.bB_anticomm (m + 1) (ccHead M (m + 2) w)
        have hnegb : (M.deg (m + 2)).neg (M.b (m + 2) (M.B (m + 2) (ccHead M (m + 2) w))) =
            M.B (m + 1) (M.b (m + 1) (ccHead M (m + 2) w)) := by
          have h1 := ab_eq_neg_of_add_eq_zero (M.deg (m + 2)) hanti
          rw [h1, ab_neg_neg]
        rw [hnegb, ← hBhead]
        exact congrArg Prod.fst hcr
      refine ⟨hhMk M (m + 3) ⟨(M.deg (m + 3)).add a ((M.deg (m + 3)).neg (M.B (m + 2) (ccHead M (m + 2) w))), hcycle⟩, ?_⟩
      apply Quotient.sound
      refine ⟨((M.deg (m + 4)).zero, (ccAbGrp M (m + 2)).neg w), ?_⟩
      apply Prod.ext
      · change (M.deg (m + 3)).add ((M.deg (m + 3)).add a ((M.deg (m + 3)).neg (M.B (m + 2) (ccHead M (m + 2) w))))
                 ((M.deg (m + 3)).neg a) =
               (M.deg (m + 3)).add (M.b (m + 3) (M.deg (m + 4)).zero)
                 (M.B (m + 2) (ccHead M (m + 2) ((ccAbGrp M (m + 2)).neg w)))
        have hhn : ccHead M (m + 2) ((ccAbGrp M (m + 2)).neg w) =
            (M.deg (m + 2)).neg (ccHead M (m + 2) w) :=
          hom_neg (ccHead M (m + 2)) (ccHead_add M (m + 2)) w
        rw [b_zero M (m + 3), (M.deg (m + 3)).zero_add, hhn, B_neg M (m + 2)]
        rw [(M.deg (m + 3)).add_comm a, (M.deg (m + 3)).add_assoc, (M.deg (m + 3)).add_neg_cancel, ab_add_zero]
      · change (ccAbGrp M (m + 1)).add (ccAbGrp M (m + 1)).zero ((ccAbGrp M (m + 1)).neg r) =
               ccDiff M (m + 1) ((ccAbGrp M (m + 2)).neg w)
        rw [(ccAbGrp M (m + 1)).zero_add, ccDiff_neg M (m + 1), hw]
  · rintro ⟨y, rfl⟩
    refine Quotient.inductionOn y fun a => ?_
    cases n with
    | zero => rfl
    | succ m =>
      apply Quotient.sound
      refine ⟨(ccAbGrp M (m + 2)).zero, ?_⟩
      change (ccAbGrp M (m + 1)).add (ccAbGrp M (m + 1)).zero ((ccAbGrp M (m + 1)).neg (ccAbGrp M (m + 1)).zero) =
             ccDiff M (m + 1) (ccAbGrp M (m + 2)).zero
      rw [(ccAbGrp M (m + 1)).add_neg_cancel, ccDiff_zero]

private theorem sbi_exact_HC (M : MixedComplex) (n : Nat) (x : HC M n) :
    sbiB M n x = hhZero M (n + 1) ↔ ∃ y : HC M (n + 2), sbiS M n y = x := by
  constructor
  · refine Quotient.inductionOn x fun c hc => ?_
    have hB : ∃ a : (M.deg (n + 2)).G, M.B n (ccHead M n (hcVal M n c)) = M.b (n + 1) a :=
      (hhMk_eq_zero_iff M (n + 1) _).mp hc
    rcases hB with ⟨a, ha⟩
    have hcycle : ccDiff M (n + 1) ((M.deg (n + 2)).neg a, hcVal M n c) = (ccAbGrp M (n + 1)).zero := by
      cases n with
      | zero =>
        let c' : (M.deg 0).G := c
        have ha' : M.B 0 c' = M.b 1 a := ha
        change (M.deg 1).add (M.b 1 ((M.deg 2).neg a)) (M.B 0 c') = (M.deg 1).zero
        rw [b_neg M 1, ha', ab_neg_add_cancel]
      | succ m =>
        apply Prod.ext
        · let v : (ccAbGrp M (m + 1)).G := hcVal M (m + 1) c
          have ha' : M.B (m + 1) (ccHead M (m + 1) v) = M.b (m + 2) a := ha
          change (M.deg (m + 2)).add (M.b (m + 2) ((M.deg (m + 3)).neg a))
                   (M.B (m + 1) (ccHead M (m + 1) v)) = (M.deg (m + 2)).zero
          rw [b_neg M (m + 2), ha', ab_neg_add_cancel]
        · exact c.property
    refine ⟨hcMk M (n + 2) ⟨((M.deg (n + 2)).neg a, hcVal M n c), hcycle⟩, ?_⟩
    cases n with
    | zero => rfl
    | succ m => rfl
  · rintro ⟨y, rfl⟩
    refine Quotient.inductionOn y fun c => ?_
    rcases c with ⟨⟨a, r⟩, hcr⟩
    have hhead : (M.deg (n + 1)).add (M.b (n + 1) a) (M.B n (ccHead M n r)) = (M.deg (n + 1)).zero := by
      cases n with
      | zero => exact hcr
      | succ m => exact congrArg Prod.fst hcr
    have h1 : M.B n (ccHead M n r) = (M.deg (n + 1)).neg (M.b (n + 1) a) := by
      rw [(M.deg (n + 1)).add_comm] at hhead
      exact ab_eq_neg_of_add_eq_zero (M.deg (n + 1)) hhead
    cases n with
    | zero =>
      apply (hhMk_eq_zero_iff M 1 _).mpr
      refine ⟨(M.deg 2).neg a, ?_⟩
      change M.B 0 (ccHead M 0 r) = M.b 1 ((M.deg 2).neg a)
      rw [b_neg M 1, h1]
    | succ m =>
      apply (hhMk_eq_zero_iff M (m + 2) _).mpr
      refine ⟨(M.deg (m + 3)).neg a, ?_⟩
      change M.B (m + 1) (ccHead M (m + 1) r) = M.b (m + 2) ((M.deg (m + 3)).neg a)
      rw [b_neg M (m + 2), h1]

private theorem sbi_exact_HH (M : MixedComplex) (n : Nat) (x : HH M (n + 1)) :
    sbiI M (n + 1) x = hcZero M (n + 1) ↔ ∃ y : HC M n, sbiB M n y = x := by
  constructor
  · refine Quotient.inductionOn x fun a ha => ?_
    cases n with
    | zero =>
      rcases (hcMk_eq_zero_iff M 1 ⟨a.val, a.property⟩).mp ha with ⟨⟨u, r⟩, hur⟩
      refine ⟨hcMk M 0 r, ?_⟩
      apply Quotient.sound
      refine ⟨(M.deg 2).neg u, ?_⟩
      let r' : (M.deg 0).G := r
      have h1 : a.val = (M.deg 1).add (M.b 1 u) (M.B 0 r') := hur
      change (M.deg 1).add (M.B 0 r') ((M.deg 1).neg a.val) = M.b 1 ((M.deg 2).neg u)
      rw [b_neg M 1, h1, ab_neg_add (M.deg 1),
          (M.deg 1).add_comm ((M.deg 1).neg (M.b 1 u)), ← (M.deg 1).add_assoc,
          (M.deg 1).add_neg_cancel, (M.deg 1).zero_add]
    | succ m =>
      rcases (hcMk_eq_zero_iff M (m + 2) _).mp ha with ⟨⟨u, r⟩, hur⟩
      have hrcyc : ccDiff M m r = (ccAbGrp M m).zero := by
        have h2 := congrArg Prod.snd hur
        exact h2.symm
      refine ⟨hcMk M (m + 1) ⟨r, hrcyc⟩, ?_⟩
      apply Quotient.sound
      refine ⟨(M.deg (m + 3)).neg u, ?_⟩
      have h1 : a.val = (M.deg (m + 2)).add (M.b (m + 2) u) (M.B (m + 1) (ccHead M (m + 1) r)) :=
        congrArg Prod.fst hur
      change (M.deg (m + 2)).add (M.B (m + 1) (ccHead M (m + 1) r)) ((M.deg (m + 2)).neg a.val) =
             M.b (m + 2) ((M.deg (m + 3)).neg u)
      rw [b_neg M (m + 2), h1, ab_neg_add (M.deg (m + 2)),
          (M.deg (m + 2)).add_comm ((M.deg (m + 2)).neg (M.b (m + 2) u)),
          ← (M.deg (m + 2)).add_assoc, (M.deg (m + 2)).add_neg_cancel, (M.deg (m + 2)).zero_add]
  · rintro ⟨y, rfl⟩
    refine Quotient.inductionOn y fun c => ?_
    cases n with
    | zero =>
      apply (hcMk_eq_zero_iff M 1 _).mpr
      refine ⟨((M.deg 2).zero, c), ?_⟩
      change M.B 0 c = (M.deg 1).add (M.b 1 (M.deg 2).zero) (M.B 0 c)
      rw [b_zero M 1, (M.deg 1).zero_add]
    | succ m =>
      apply (hcMk_eq_zero_iff M (m + 2) _).mpr
      refine ⟨((M.deg (m + 3)).zero, c.val), ?_⟩
      apply Prod.ext
      · change M.B (m + 1) (ccHead M (m + 1) c.val) =
               (M.deg (m + 2)).add (M.b (m + 2) (M.deg (m + 3)).zero) (M.B (m + 1) (ccHead M (m + 1) c.val))
        rw [b_zero M (m + 2), (M.deg (m + 2)).zero_add]
      · exact c.property.symm

/-! ## Section 2: Goodwillie Vanishing, Augmented Non-Vanishing, and Formal `b = 0` -/

private def ccHomotopy {M : MixedComplex} (H : MixedHomotopy M) :
    ∀ n : Nat, (ccAbGrp M (n + 1)).G → (ccAbGrp M n).G
  | 0, x => H.h 0 x
  | 1, p => H.h 1 p.1
  | n + 2, p => (H.h (n + 2) p.1, ccHomotopy H n p.2)

private theorem ccHomotopy_head {M : MixedComplex} (H : MixedHomotopy M) :
    ∀ (n : Nat) (x : (ccAbGrp M (n + 1)).G),
      ccHead M n (ccHomotopy H n x) = H.h n (ccHead M (n + 1) x)
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, _ => rfl

private theorem ccHomotopy_zero {M : MixedComplex} (H : MixedHomotopy M) :
    ∀ (n : Nat), ccHomotopy H n (ccAbGrp M (n + 1)).zero = (ccAbGrp M n).zero
  | 0 => hom_zero (H.h 0) (H.h_add 0)
  | 1 => hom_zero (H.h 1) (H.h_add 1)
  | n + 2 => Prod.ext (hom_zero (H.h (n + 2)) (H.h_add (n + 2))) (ccHomotopy_zero H n)

private theorem ccHomotopy_eq_S {M : MixedComplex} (H : MixedHomotopy M) :
    ∀ (n : Nat) (c : (ccAbGrp M (n + 2)).G),
      (ccAbGrp M n).add (ccDiff M n (ccHomotopy H (n + 1) c))
        (ccHomotopy H n (ccDiff M (n + 1) c)) = c.2
  | 0, ⟨x2, x0⟩ => by
    let x0' : (M.deg 0).G := x0
    change (M.deg 0).add (M.b 0 (H.h 1 x2)) (H.h 0 ((M.deg 1).add (M.b 1 x2) (M.B 0 x0'))) = x0'
    rw [H.h_add 0, ← (M.deg 0).add_assoc, H.bh_hb 0 x2, (M.deg 0).zero_add, H.hB_zero x0']
  | 1, ⟨x3, x1⟩ => by
    let x1' : (M.deg 1).G := x1
    change (M.deg 1).add ((M.deg 1).add (M.b 1 (H.h 2 x3)) (M.B 0 (H.h 0 x1')))
             (H.h 1 ((M.deg 2).add (M.b 2 x3) (M.B 1 x1'))) = x1'
    rw [H.h_add 1, ab_add4 (M.deg 1), H.bh_hb 1 x3, (M.deg 1).zero_add, H.Bh_hB 0 x1']
  | n + 2, ⟨x, rest⟩ => by
    apply Prod.ext
    · change (M.deg (n + 2)).add
               ((M.deg (n + 2)).add (M.b (n + 2) (H.h (n + 3) x))
                 (M.B (n + 1) (ccHead M (n + 1) (ccHomotopy H (n + 1) rest))))
               (H.h (n + 2) ((M.deg (n + 3)).add (M.b (n + 3) x) (M.B (n + 2) (ccHead M (n + 2) rest)))) =
             ccHead M (n + 2) rest
      rw [ccHomotopy_head H (n + 1), H.h_add (n + 2), ab_add4 (M.deg (n + 2)),
          H.bh_hb (n + 2) x, (M.deg (n + 2)).zero_add, H.Bh_hB (n + 1)]
    · exact ccHomotopy_eq_S H n rest

private theorem goodwillie_S_zero (M : MixedComplex) (hH : Nonempty (MixedHomotopy M))
    (n : Nat) (x : HC M (n + 2)) : sbiS M n x = hcZero M n := by
  rcases hH with ⟨H⟩
  refine Quotient.inductionOn x fun c => ?_
  have hS := ccHomotopy_eq_S H n c.val
  rw [c.property, ccHomotopy_zero H n, ab_add_zero] at hS
  cases n with
  | zero =>
    exact (hcMk_eq_zero_iff M 0 c.val.2).mpr ⟨ccHomotopy H 1 c.val, hS.symm⟩
  | succ m =>
    exact (hcMk_eq_zero_iff M (m + 1) ⟨c.val.2, congrArg Prod.snd c.property⟩).mpr
      ⟨ccHomotopy H (m + 2) c.val, hS.symm⟩

private def ccMorph {M N : MixedComplex} (φ : MixedMorph M N) :
    ∀ n : Nat, (ccAbGrp M n).G → (ccAbGrp N n).G
  | 0, x => φ.f 0 x
  | 1, x => φ.f 1 x
  | n + 2, p => (φ.f (n + 2) p.1, ccMorph φ n p.2)

private theorem ccMorph_head {M N : MixedComplex} (φ : MixedMorph M N) :
    ∀ (n : Nat) (x : (ccAbGrp M n).G), φ.f n (ccHead M n x) = ccHead N n (ccMorph φ n x)
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, _ => rfl

private theorem ccMorph_add {M N : MixedComplex} (φ : MixedMorph M N) :
    ∀ (n : Nat) (x y : (ccAbGrp M n).G),
      ccMorph φ n ((ccAbGrp M n).add x y) = (ccAbGrp N n).add (ccMorph φ n x) (ccMorph φ n y)
  | 0, x, y => φ.f_add 0 x y
  | 1, x, y => φ.f_add 1 x y
  | n + 2, p, q => Prod.ext (φ.f_add (n + 2) p.1 q.1) (ccMorph_add φ n p.2 q.2)

private theorem ccMorph_zero {M N : MixedComplex} (φ : MixedMorph M N) (n : Nat) :
    ccMorph φ n (ccAbGrp M n).zero = (ccAbGrp N n).zero :=
  hom_zero (ccMorph φ n) (ccMorph_add φ n)

private theorem ccMorph_neg {M N : MixedComplex} (φ : MixedMorph M N) (n : Nat) (x : (ccAbGrp M n).G) :
    ccMorph φ n ((ccAbGrp M n).neg x) = (ccAbGrp N n).neg (ccMorph φ n x) :=
  hom_neg (ccMorph φ n) (ccMorph_add φ n) x

private theorem ccMorph_diff {M N : MixedComplex} (φ : MixedMorph M N) :
    ∀ (n : Nat) (x : (ccAbGrp M (n + 1)).G),
      ccMorph φ n (ccDiff M n x) = ccDiff N n (ccMorph φ (n + 1) x)
  | 0, x => φ.f_b 0 x
  | 1, ⟨p1, p2⟩ => by
    let p2' : (M.deg 0).G := p2
    change φ.f 1 ((M.deg 1).add (M.b 1 p1) (M.B 0 p2')) =
           (N.deg 1).add (N.b 1 (φ.f 2 p1)) (N.B 0 (φ.f 0 p2'))
    rw [φ.f_add 1, φ.f_b 1, φ.f_B 0]
  | n + 2, ⟨p1, p2⟩ => by
    apply Prod.ext
    · change φ.f (n + 2) ((M.deg (n + 2)).add (M.b (n + 2) p1) (M.B (n + 1) (ccHead M (n + 1) p2))) =
             (N.deg (n + 2)).add (N.b (n + 2) (φ.f (n + 3) p1))
               (N.B (n + 1) (ccHead N (n + 1) (ccMorph φ (n + 1) p2)))
      rw [φ.f_add (n + 2), φ.f_b (n + 2), φ.f_B (n + 1), ccMorph_head φ (n + 1)]
    · exact ccMorph_diff φ n p2

private def hcMap {M N : MixedComplex} (φ : MixedMorph M N) : ∀ n : Nat, HC M n → HC N n
  | 0 => Quotient.lift
      (fun x => hcMk N 0 (φ.f 0 x))
      (fun x y ⟨z, hz⟩ => Quotient.sound ⟨φ.f 1 z, by
        let x' : (M.deg 0).G := x
        let y' : (M.deg 0).G := y
        let z' : (M.deg 1).G := z
        have h1 : φ.f 0 ((M.deg 0).add x' ((M.deg 0).neg y')) = φ.f 0 (M.b 0 z') :=
          congrArg (φ.f 0) hz
        rw [φ.f_add 0, hom_neg (φ.f 0) (φ.f_add 0), φ.f_b 0] at h1
        exact h1⟩)
  | n + 1 => Quotient.lift
      (fun c => hcMk N (n + 1) ⟨ccMorph φ (n + 1) c.val, by
        rw [← ccMorph_diff φ n, c.property, ccMorph_zero φ n]⟩)
      (fun x y ⟨z, hz⟩ => Quotient.sound ⟨ccMorph φ (n + 2) z, by
        have h1 := congrArg (ccMorph φ (n + 1)) hz
        rw [ccMorph_add φ (n + 1), ccMorph_neg φ (n + 1), ccMorph_diff φ (n + 1)] at h1
        exact h1⟩)

private theorem ccMorph_comp_id {M N : MixedComplex} (η : MixedMorph M N) (ε : MixedMorph N M)
    (h : ∀ n x, ε.f n (η.f n x) = x) :
    ∀ (n : Nat) (x : (ccAbGrp M n).G), ccMorph ε n (ccMorph η n x) = x
  | 0, x => h 0 x
  | 1, x => h 1 x
  | n + 2, ⟨x1, x2⟩ => Prod.ext (h (n + 2) x1) (ccMorph_comp_id η ε h n x2)

private theorem hcMap_zero {M N : MixedComplex} (φ : MixedMorph M N) (n : Nat) :
    hcMap φ n (hcZero M n) = hcZero N n := by
  cases n with
  | zero => exact congrArg (hcMk N 0) (hom_zero (φ.f 0) (φ.f_add 0))
  | succ m =>
    apply Quotient.sound
    refine ⟨(ccAbGrp N (m + 2)).zero, ?_⟩
    change (ccAbGrp N (m + 1)).add (ccMorph φ (m + 1) (ccAbGrp M (m + 1)).zero)
             ((ccAbGrp N (m + 1)).neg (ccAbGrp N (m + 1)).zero) =
           ccDiff N (m + 1) (ccAbGrp N (m + 2)).zero
    rw [ccMorph_zero φ (m + 1), ab_neg_zero, ab_add_zero, ccDiff_zero]

private theorem hcMap_comp_id {M N : MixedComplex} (η : MixedMorph M N) (ε : MixedMorph N M)
    (h : ∀ n x, ε.f n (η.f n x) = x) (n : Nat) (c : HC M n) :
    hcMap ε n (hcMap η n c) = c := by
  refine Quotient.inductionOn c fun x => ?_
  cases n with
  | zero => exact congrArg (hcMk M 0) (h 0 x)
  | succ m =>
    apply congrArg (hcMk M (m + 1))
    exact Subtype.ext (ccMorph_comp_id η ε h (m + 1) x.val)

private theorem sbiS_natural {M N : MixedComplex} (φ : MixedMorph M N) (n : Nat)
    (c : HC M (n + 2)) :
    hcMap φ n (sbiS M n c) = sbiS N n (hcMap φ (n + 2) c) := by
  refine Quotient.inductionOn c fun x => ?_
  cases n <;> rfl

private def groundChain (K : AbGrp) : ∀ m : Nat, K.G → (ccAbGrp (groundMixed K) (2 * m)).G
  | 0, k => k
  | m + 1, k => ((), groundChain K m k)

private theorem groundChain_diff_zero (K : AbGrp) (m : Nat) (k : K.G) :
    ccDiff (groundMixed K) (2 * m + 1) (groundChain K (m + 1) k) =
      (ccAbGrp (groundMixed K) (2 * m + 1)).zero := by
  induction m with
  | zero => rfl
  | succ m ih => exact Prod.ext rfl ih

private def groundCycle (K : AbGrp) : ∀ m : Nat, K.G → HCCycle (groundMixed K) (2 * m)
  | 0, k => k
  | m + 1, k => ⟨groundChain K (m + 1) k, groundChain_diff_zero K m k⟩

private theorem ground_sbiS (K : AbGrp) (m : Nat) (k : K.G) :
    sbiS (groundMixed K) (2 * m) (hcMk (groundMixed K) (2 * (m + 1)) (groundCycle K (m + 1) k)) =
      hcMk (groundMixed K) (2 * m) (groundCycle K m k) := by
  cases m <;> rfl

private theorem groundCycle_ne_zero (K : AbGrp) {k : K.G} (hk : k ≠ K.zero) :
    ∀ m : Nat, hcMk (groundMixed K) (2 * m) (groundCycle K m k) ≠ hcZero (groundMixed K) (2 * m)
  | 0 => by
    intro h
    rcases (hcMk_eq_zero_iff (groundMixed K) 0 k).mp h with ⟨_, hz⟩
    exact hk hz
  | m + 1 => by
    intro h
    have h1 : sbiS (groundMixed K) (2 * m)
        (hcMk (groundMixed K) (2 * (m + 1)) (groundCycle K (m + 1) k)) =
        sbiS (groundMixed K) (2 * m) (hcZero (groundMixed K) (2 * (m + 1))) :=
      congrArg (sbiS (groundMixed K) (2 * m)) h
    rw [ground_sbiS K m k] at h1
    have hsz : sbiS (groundMixed K) (2 * m) (hcZero (groundMixed K) (2 * (m + 1))) =
        hcZero (groundMixed K) (2 * m) := by
      cases m <;> rfl
    rw [hsz] at h1
    exact groundCycle_ne_zero K hk m h1

private theorem augmented_nonvanishing (M : MixedComplex) (K : AbGrp)
    (η : MixedMorph (groundMixed K) M) (ε : MixedMorph M (groundMixed K))
    (hret : ∀ n x, ε.f n (η.f n x) = x) (hk0 : ∃ k : K.G, k ≠ K.zero) (m : Nat) :
    (∃ c : HC M (2 * m), c ≠ hcZero M (2 * m)) ∧
    (∃ c : HC M (2 * m + 2), sbiS M (2 * m) c ≠ hcZero M (2 * m)) := by
  rcases hk0 with ⟨k, hk⟩
  constructor
  · refine ⟨hcMap η (2 * m) (hcMk (groundMixed K) (2 * m) (groundCycle K m k)), ?_⟩
    intro h
    have h1 := congrArg (hcMap ε (2 * m)) h
    rw [hcMap_comp_id η ε hret, hcMap_zero ε] at h1
    exact groundCycle_ne_zero K hk m h1
  · refine ⟨hcMap η (2 * m + 2) (hcMk (groundMixed K) (2 * (m + 1)) (groundCycle K (m + 1) k)), ?_⟩
    intro h
    have h1 := congrArg (hcMap ε (2 * m)) h
    rw [sbiS_natural ε (2 * m), hcMap_comp_id η ε hret, ground_sbiS K m k, hcMap_zero ε] at h1
    exact groundCycle_ne_zero K hk m h1

private theorem formal_S0_image (M : MixedComplex)
    (hb : ∀ n x, M.b n x = (M.deg n).zero) (f : (M.deg 0).G) :
    (∃ c : HC M 2, sbiS M 0 c = hcMk M 0 f) ↔ M.B 0 f = (M.deg 1).zero := by
  constructor
  · rintro ⟨c, hc⟩
    refine Quotient.inductionOn c (fun x hx => ?_) hc
    rcases x with ⟨⟨a, g⟩, hcyc⟩
    have hg : g = f := by
      rcases Quotient.exact hx with ⟨z, hz⟩
      change (M.deg 0).add g ((M.deg 0).neg f) = M.b 0 z at hz
      rw [hb 0 z] at hz
      exact ab_eq_of_sub_eq_zero (M.deg 0) hz
    have hB : M.B 0 g = (M.deg 1).zero := by
      change (M.deg 1).add (M.b 1 a) (M.B 0 g) = (M.deg 1).zero at hcyc
      rw [hb 1 a, (M.deg 1).zero_add] at hcyc
      exact hcyc
    rw [← hg]; exact hB
  · intro hB
    refine ⟨hcMk M 2 ⟨((M.deg 2).zero, f), ?_⟩, rfl⟩
    change (M.deg 1).add (M.b 1 (M.deg 2).zero) (M.B 0 f) = (M.deg 1).zero
    rw [hb 1, hB, (M.deg 1).zero_add]

/-! ## Section 3: Ginzburg 3-CY DG Algebra `Gamma(Q_3, W_3)` -/

private theorem rat_sub_self (r : Rat) : r + -r = 0 := Rat.add_neg_cancel r

private theorem rat_add4 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d) = a + (b + (c + d)) := Rat.add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [Rat.add_assoc]
    _ = a + ((c + b) + d) := by rw [Rat.add_comm b c]
    _ = a + (c + (b + d)) := by rw [Rat.add_assoc]
    _ = (a + c) + (b + d) := (Rat.add_assoc _ _ _).symm

private theorem rat_neg_add (a b : Rat) : -(a + b) = -a + -b :=
  ab_neg_add ratAbGrp a b

private theorem rat_neg_one_mul (a : Rat) : (-1 : Rat) * a = -a := by
  rw [Rat.neg_mul, Rat.one_mul]

private theorem rat_neg_neg (r : Rat) : -(-r) = r := ab_neg_neg ratAbGrp r

private theorem gCoeff_nil (w : List GGen) : gCoeff [] w = 0 := rfl

private theorem gCoeff_append (a b : GFree) (w : List GGen) :
    gCoeff (a ++ b) w = gCoeff a w + gCoeff b w := by
  induction a with
  | nil => simp [gCoeff, Rat.zero_add]
  | cons p rest ih =>
    rcases p with ⟨c, u⟩
    change (if u == w then c else 0) + gCoeff (rest ++ b) w =
           ((if u == w then c else 0) + gCoeff rest w) + gCoeff b w
    rw [ih, Rat.add_assoc]

private theorem gCoeff_add (a b : GFree) (w : List GGen) :
    gCoeff (gAdd a b) w = gCoeff a w + gCoeff b w := gCoeff_append a b w



private theorem gCoeff_scale (r : Rat) (a : GFree) (w : List GGen) :
    gCoeff (gScale r a) w = r * gCoeff a w := by
  induction a with
  | nil => simp [gScale, gCoeff, Rat.mul_zero]
  | cons p rest ih =>
    rcases p with ⟨c, u⟩
    change (if u == w then r * c else 0) + gCoeff (gScale r rest) w =
           r * ((if u == w then c else 0) + gCoeff rest w)
    rw [ih, Rat.mul_add]
    by_cases h : (u == w) = true
    · simp [h]
    · simp [h, Rat.mul_zero]

private theorem gEquiv_symm {a b : GFree} (h : gEquiv a b) : gEquiv b a := fun w => (h w).symm

private theorem gEquiv_trans {a b c : GFree} (h1 : gEquiv a b) (h2 : gEquiv b c) : gEquiv a c :=
  fun w => (h1 w).trans (h2 w)

private theorem gCoeff_mul_single_right (c1 : Rat) (u : List GGen) (rest : GFree) (c : Rat) (v w : List GGen) :
    gCoeff (gMul ((c1, u) :: rest) [(c, v)]) w =
      (if u ++ v == w then c1 * c else 0) + gCoeff (gMul rest [(c, v)]) w := rfl

private theorem gCoeff_mul_right_add (a b1 b2 : GFree) (w : List GGen) :
    gCoeff (gMul a (gAdd b1 b2)) w = gCoeff (gMul a b1) w + gCoeff (gMul a b2) w := by
  induction a with
  | nil => simp [gMul, gCoeff, Rat.zero_add]
  | cons p rest ih =>
    rcases p with ⟨c1, u1⟩
    change gCoeff ((gAdd b1 b2).map (fun q => (c1 * q.1, u1 ++ q.2)) ++ gMul rest (gAdd b1 b2)) w =
           gCoeff (b1.map (fun q => (c1 * q.1, u1 ++ q.2)) ++ gMul rest b1) w +
           gCoeff (b2.map (fun q => (c1 * q.1, u1 ++ q.2)) ++ gMul rest b2) w
    have hmap : (gAdd b1 b2).map (fun q => (c1 * q.1, u1 ++ q.2)) =
        b1.map (fun q => (c1 * q.1, u1 ++ q.2)) ++ b2.map (fun q => (c1 * q.1, u1 ++ q.2)) :=
      List.map_append
    rw [hmap, gCoeff_append, gCoeff_append, gCoeff_append, gCoeff_append, ih]
    exact rat_add4 _ _ _ _

private theorem gCoeff_mul_left_add (a1 a2 b : GFree) (w : List GGen) :
    gCoeff (gMul (gAdd a1 a2) b) w = gCoeff (gMul a1 b) w + gCoeff (gMul a2 b) w := by
  unfold gMul gAdd
  rw [List.flatMap_append, gCoeff_append]

private theorem gCoeff_mul_left_scale (r : Rat) (a b : GFree) (w : List GGen) :
    gCoeff (gMul (gScale r a) b) w = r * gCoeff (gMul a b) w := by
  induction a with
  | nil => simp [gMul, gScale, gCoeff, Rat.mul_zero]
  | cons p rest ih =>
    rcases p with ⟨c1, u1⟩
    have hmap : ∀ l : GFree,
        gCoeff (l.map (fun q => (r * c1 * q.1, u1 ++ q.2))) w =
        r * gCoeff (l.map (fun q => (c1 * q.1, u1 ++ q.2))) w := by
      intro l
      induction l with
      | nil => simp [gCoeff, Rat.mul_zero]
      | cons q lrest ihl =>
        rcases q with ⟨c2, u2⟩
        change (if u1 ++ u2 == w then r * c1 * c2 else 0) +
                 gCoeff (lrest.map (fun q => (r * c1 * q.1, u1 ++ q.2))) w =
               r * ((if u1 ++ u2 == w then c1 * c2 else 0) +
                 gCoeff (lrest.map (fun q => (c1 * q.1, u1 ++ q.2))) w)
        rw [ihl, Rat.mul_add]
        by_cases h : (u1 ++ u2 == w) = true
        · simp [h, Rat.mul_assoc]
        · simp [h, Rat.mul_zero]
    change gCoeff (b.map (fun q => (r * c1 * q.1, u1 ++ q.2)) ++ gMul (gScale r rest) b) w =
           r * gCoeff (b.map (fun q => (c1 * q.1, u1 ++ q.2)) ++ gMul rest b) w
    rw [gCoeff_append, gCoeff_append, hmap b, ih, Rat.mul_add]

private theorem gCoeff_mul_right_scale (r : Rat) (a b : GFree) (w : List GGen) :
    gCoeff (gMul a (gScale r b)) w = r * gCoeff (gMul a b) w := by
  induction a with
  | nil => simp [gMul, gScale, gCoeff, Rat.mul_zero]
  | cons p rest ih =>
    rcases p with ⟨c1, u1⟩
    have hmap : ∀ l : GFree,
        gCoeff ((gScale r l).map (fun q => (c1 * q.1, u1 ++ q.2))) w =
        r * gCoeff (l.map (fun q => (c1 * q.1, u1 ++ q.2))) w := by
      intro l
      induction l with
      | nil => simp [gScale, gCoeff, Rat.mul_zero]
      | cons q lrest ihl =>
        rcases q with ⟨c2, u2⟩
        change (if u1 ++ u2 == w then c1 * (r * c2) else 0) +
                 gCoeff ((gScale r lrest).map (fun q => (c1 * q.1, u1 ++ q.2))) w =
               r * ((if u1 ++ u2 == w then c1 * c2 else 0) +
                 gCoeff (lrest.map (fun q => (c1 * q.1, u1 ++ q.2))) w)
        rw [ihl, Rat.mul_add]
        by_cases h : (u1 ++ u2 == w) = true
        · simp only [h, ↓reduceIte]
          rw [← Rat.mul_assoc, Rat.mul_comm c1 r, Rat.mul_assoc]
        · simp [h, Rat.mul_zero]
    change gCoeff ((gScale r b).map (fun q => (c1 * q.1, u1 ++ q.2)) ++ gMul rest (gScale r b)) w =
           r * gCoeff (b.map (fun q => (c1 * q.1, u1 ++ q.2)) ++ gMul rest b) w
    rw [gCoeff_append, gCoeff_append, hmap b, ih, Rat.mul_add]

private theorem gEquiv_mul_assoc (a b c : GFree) :
    gEquiv (gMul (gMul a b) c) (gMul a (gMul b c)) := by
  intro w
  induction a with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c1, u1⟩
    have hsingle : ∀ l : GFree,
        gCoeff (gMul (l.map (fun q => (c1 * q.1, u1 ++ q.2))) c) w =
        gCoeff ((gMul l c).map (fun q => (c1 * q.1, u1 ++ q.2))) w := by
      intro l
      induction l with
      | nil => rfl
      | cons q lrest ihl =>
        rcases q with ⟨c2, u2⟩
        have h1 : ∀ l2 : GFree,
            gCoeff (l2.map (fun r => ((c1 * c2) * r.1, (u1 ++ u2) ++ r.2))) w =
            gCoeff ((l2.map (fun r => (c2 * r.1, u2 ++ r.2))).map (fun s => (c1 * s.1, u1 ++ s.2))) w := by
          intro l2
          induction l2 with
          | nil => rfl
          | cons r l2r ihl2 =>
            rcases r with ⟨c3, u3⟩
            change (if (u1 ++ u2) ++ u3 == w then c1 * c2 * c3 else 0) + _ =
                   (if u1 ++ (u2 ++ u3) == w then c1 * (c2 * c3) else 0) + _
            rw [List.append_assoc, Rat.mul_assoc, ihl2]
        change gCoeff (c.map (fun r => (c1 * c2 * r.1, u1 ++ u2 ++ r.2)) ++
                 gMul (lrest.map (fun q => (c1 * q.1, u1 ++ q.2))) c) w =
               gCoeff ((c.map (fun r => (c2 * r.1, u2 ++ r.2)) ++ gMul lrest c).map
                 (fun s => (c1 * s.1, u1 ++ s.2))) w
        rw [List.map_append, gCoeff_append, gCoeff_append, h1 c, ihl]
    change gCoeff (gMul (gAdd (b.map (fun q => (c1 * q.1, u1 ++ q.2))) (gMul rest b)) c) w =
           gCoeff ((gMul b c).map (fun q => (c1 * q.1, u1 ++ q.2)) ++ gMul rest (gMul b c)) w
    rw [gCoeff_mul_left_add, gCoeff_append, hsingle b, ih]

private theorem gEquiv_mul_left {a1 a2 : GFree} (b : GFree) (h : gEquiv a1 a2) :
    gEquiv (gMul a1 b) (gMul a2 b) := by
  intro w
  induction b with
  | nil =>
    have hz : ∀ a : GFree, gCoeff (gMul a []) w = 0 := by
      intro a; induction a with
      | nil => rfl
      | cons _ r ihr => exact ihr
    rw [hz a1, hz a2]
  | cons q rest ih =>
    rcases q with ⟨c2, u2⟩
    have hcons : ∀ a : GFree, gMul a ((c2, u2) :: rest) =
        gMul a (gAdd [(c2, u2)] rest) := fun _ => rfl
    rw [hcons a1, hcons a2, gCoeff_mul_right_add, gCoeff_mul_right_add, ih]
    have hsingle : ∀ a : GFree,
        gCoeff (gMul a [(c2, u2)]) w =
          match List.splitAt (w.length - u2.length) w with
          | (pref, suff) => if suff == u2 then gCoeff a pref * c2 else 0 := by
      intro a
      induction a with
      | nil =>
        cases List.splitAt (w.length - u2.length) w with
        | mk pref suff =>
          by_cases hs : (suff == u2) = true
          · simp [hs, gMul, gCoeff, Rat.zero_mul]
          · simp [hs, gMul, gCoeff]
      | cons p arest iha =>
        rcases p with ⟨c1, u1⟩
        rw [gCoeff_mul_single_right, iha]
        cases hsp : List.splitAt (w.length - u2.length) w with
        | mk pref suff =>
          have hps : pref ++ suff = w := by
            have := List.take_append_drop (w.length - u2.length) w
            rw [List.splitAt_eq] at hsp
            cases hsp
            exact this
          have hlen_suff : suff.length = if u2.length ≤ w.length then u2.length else w.length := by
            rw [List.splitAt_eq] at hsp
            cases hsp
            simp only [List.length_drop]
            split <;> omega
          by_cases hs : (suff == u2) = true
          · have hsu : suff = u2 := eq_of_beq hs
            subst hsu
            simp only [hs, ↓reduceIte]
            have hiff : (u1 ++ suff == w) = (u1 == pref) := by
              rw [← hps]
              by_cases hu : u1 = pref
              · subst hu; simp
              · have hne1 : (u1 == pref) = false := beq_false_of_ne hu
                have hne2 : (u1 ++ suff == pref ++ suff) = false :=
                  beq_false_of_ne (fun heq => hu (List.append_cancel_right heq))
                rw [hne1, hne2]
            rw [hiff]
            change (if u1 == pref then c1 * c2 else 0) + gCoeff arest pref * c2 =
                   ((if u1 == pref then c1 else 0) + gCoeff arest pref) * c2
            rw [Rat.add_mul]
            by_cases hu : (u1 == pref) = true
            · simp [hu]
            · simp [hu, Rat.zero_mul]
          · simp only [hs]
            have hne : (u1 ++ u2 == w) = false := by
              apply beq_false_of_ne
              intro heq
              have hlen : u2.length ≤ w.length := by
                have := congrArg List.length heq
                simp at this; omega
              have hls : suff.length = u2.length := by simp [hlen] at hlen_suff; exact hlen_suff
              have hlp : pref.length = u1.length := by
                have := congrArg List.length (hps.trans heq.symm)
                simp at this; omega
              have hsu : suff = u2 := by
                have h3 : pref ++ suff = u1 ++ u2 := hps.trans heq.symm
                have h4 := List.append_inj h3 hlp
                exact h4.2
              exact hs (beq_iff_eq.mpr hsu)
            simp [hne, Rat.zero_add]
    rw [hsingle a1, hsingle a2]
    cases List.splitAt (w.length - u2.length) w with
    | mk pref suff =>
      by_cases hs : (suff == u2) = true
      · simp [hs, h pref]
      · simp [hs]

private theorem gEquiv_mul_right (a : GFree) {b1 b2 : GFree} (h : gEquiv b1 b2) :
    gEquiv (gMul a b1) (gMul a b2) := by
  intro w
  induction a with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c1, u1⟩
    have hcons : ∀ b : GFree, gMul ((c1, u1) :: rest) b = gAdd (gMul [(c1, u1)] b) (gMul rest b) :=
      fun _ => by unfold gMul gAdd; simp [List.flatMap]
    rw [hcons b1, hcons b2, gCoeff_add, gCoeff_add, ih]
    have hsingle : ∀ b : GFree,
        gCoeff (gMul [(c1, u1)] b) w =
          match List.splitAt u1.length w with
          | (pref, suff) => if pref == u1 then c1 * gCoeff b suff else 0 := by
      intro b
      induction b with
      | nil =>
        cases List.splitAt u1.length w with
        | mk pref suff =>
          by_cases hp : (pref == u1) = true
          · simp [hp, gMul, gCoeff, Rat.mul_zero]
          · simp [hp, gMul, gCoeff]
      | cons q brest ihb =>
        rcases q with ⟨c2, u2⟩
        have hstep : gCoeff (gMul [(c1, u1)] ((c2, u2) :: brest)) w =
            (if u1 ++ u2 == w then c1 * c2 else 0) + gCoeff (gMul [(c1, u1)] brest) w := by
          unfold gMul; simp [gCoeff]
        rw [hstep, ihb]
        cases hsp : List.splitAt u1.length w with
        | mk pref suff =>
          have hps : pref ++ suff = w := by
            have := List.take_append_drop u1.length w
            rw [List.splitAt_eq] at hsp
            cases hsp
            exact this
          by_cases hp : (pref == u1) = true
          · have hpu : pref = u1 := eq_of_beq hp
            subst hpu
            simp only [hp, ↓reduceIte]
            have hiff : (pref ++ u2 == w) = (u2 == suff) := by
              rw [← hps]
              by_cases hu : u2 = suff
              · subst hu; simp
              · have hne1 : (u2 == suff) = false := beq_false_of_ne hu
                have hne2 : (pref ++ u2 == pref ++ suff) = false :=
                  beq_false_of_ne (fun heq => hu (List.append_cancel_left heq))
                rw [hne1, hne2]
            rw [hiff]
            change (if u2 == suff then c1 * c2 else 0) + c1 * gCoeff brest suff =
                   c1 * ((if u2 == suff then c2 else 0) + gCoeff brest suff)
            rw [Rat.mul_add]
            by_cases hu : (u2 == suff) = true
            · simp [hu]
            · simp [hu, Rat.mul_zero]
          · simp only [hp]
            have hne : (u1 ++ u2 == w) = false := by
              apply beq_false_of_ne
              intro heq
              have hlen : u1.length ≤ w.length := by
                have := congrArg List.length heq
                simp at this; omega
              have hlp : pref.length = u1.length := by
                rw [List.splitAt_eq] at hsp; cases hsp; simp [List.length_take, hlen]
              have h3 : pref ++ suff = u1 ++ u2 := hps.trans heq.symm
              have hpu : pref = u1 := (List.append_inj h3 hlp).1
              exact hp (beq_iff_eq.mpr hpu)
            simp [hne, Rat.zero_add]
    rw [hsingle b1, hsingle b2]
    cases List.splitAt u1.length w with
    | mk pref suff =>
      by_cases hp : (pref == u1) = true
      · simp [hp, h suff]
      · simp [hp]

private theorem ginzDiff_add (a b : GFree) :
    gEquiv (ginzDiff (gAdd a b)) (gAdd (ginzDiff a) (ginzDiff b)) := fun w => by
  unfold ginzDiff gAdd
  rw [List.flatMap_append, gCoeff_append]

private theorem ginzDiff_scale (r : Rat) (a : GFree) :
    gEquiv (ginzDiff (gScale r a)) (gScale r (ginzDiff a)) := by
  intro w
  induction a with
  | nil => simp [ginzDiff, gScale, gCoeff]
  | cons p rest ih =>
    rcases p with ⟨c, u⟩
    rw [gCoeff_scale]
    change gCoeff (gAdd (gScale (r * c) (ginzDiffWord u)) (ginzDiff (gScale r rest))) w =
           r * gCoeff (gAdd (gScale c (ginzDiffWord u)) (ginzDiff rest)) w
    rw [gCoeff_add, gCoeff_add, gCoeff_scale, gCoeff_scale, ih, gCoeff_scale, Rat.mul_add, Rat.mul_assoc]

private theorem ginzDiff_word_singleton (g : GGen) :
    gEquiv (ginzDiffWord [g]) (ginzDiffGen g) := by
  intro w
  change gCoeff (gAdd (gMul (ginzDiffGen g) [(1, [])])
           (gScale (if genDeg g % 2 = 0 then 1 else -1) (gMul [(1, [g])] []))) w =
         gCoeff (ginzDiffGen g) w
  have hm0 : gMul [(1, [g])] [] = [] := rfl
  rw [hm0, gCoeff_add, gCoeff_scale, gCoeff_nil, Rat.mul_zero, Rat.add_zero]
  have hm1 : ∀ a : GFree, gCoeff (gMul a [(1, [])]) w = gCoeff a w := by
    intro a
    induction a with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨c, u⟩
      rw [gCoeff_mul_single_right, List.append_nil, Rat.mul_one, ih]
      rfl
  exact hm1 (ginzDiffGen g)

private theorem ginzDiff_leibniz_word (u v : List GGen) :
    gEquiv (ginzDiffWord (u ++ v))
      (gAdd (gMul (ginzDiffWord u) [(1, v)])
            (gScale (if wordDeg u % 2 = 0 then 1 else -1) (gMul [(1, u)] (ginzDiffWord v)))) := by
  induction u with
  | nil =>
    intro w
    change gCoeff (ginzDiffWord v) w =
           gCoeff (gAdd [] (gScale 1 (gMul [(1, [])] (ginzDiffWord v)))) w
    rw [gCoeff_add, gCoeff_nil, Rat.zero_add, gCoeff_scale, Rat.one_mul]
    have hl1 : ∀ a : GFree, gCoeff (gMul [(1, [])] a) w = gCoeff a w := by
      intro a
      induction a with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨c, x⟩
        change (if x == w then 1 * c else 0) + gCoeff (gMul [(1, [])] rest) w =
               (if x == w then c else 0) + gCoeff rest w
        rw [Rat.one_mul, ih]
    exact (hl1 (ginzDiffWord v)).symm
  | cons g rest ih =>
    have hmul_cons : ∀ a : GFree, gEquiv (gMul [(1, g :: rest)] a) (gMul [(1, [g])] (gMul [(1, rest)] a)) := by
      intro a
      have h1 : gEquiv [(1, g :: rest)] (gMul [(1, [g])] [(1, rest)]) := by
        intro w; unfold gMul; simp [gCoeff]
      exact gEquiv_trans (gEquiv_mul_left a h1) (gEquiv_mul_assoc _ _ _)
    have hsign : (if (genDeg g + wordDeg rest) % 2 = 0 then (1 : Rat) else -1) =
        (if genDeg g % 2 = 0 then (1 : Rat) else -1) *
        (if wordDeg rest % 2 = 0 then (1 : Rat) else -1) := by
      by_cases hg : genDeg g % 2 = 0 <;> by_cases hr : wordDeg rest % 2 = 0
      · have hsum : (genDeg g + wordDeg rest) % 2 = 0 := by omega
        simp [hg, hr, hsum]
      · have hsum : (genDeg g + wordDeg rest) % 2 ≠ 0 := by omega
        simp [hg, hr, hsum, Rat.one_mul]
      · have hsum : (genDeg g + wordDeg rest) % 2 ≠ 0 := by omega
        simp [hg, hr, hsum, Rat.mul_one]
      · have hsum : (genDeg g + wordDeg rest) % 2 = 0 := by omega
        simp only [hg, hr, hsum, ↓reduceIte]
        rw [Rat.neg_mul, Rat.one_mul]
        exact (rat_neg_neg 1).symm
    intro w
    change gCoeff (gAdd (gMul (ginzDiffGen g) [(1, rest ++ v)])
             (gScale (if genDeg g % 2 = 0 then 1 else -1) (gMul [(1, [g])] (ginzDiffWord (rest ++ v))))) w = _
    have hpart1 : gEquiv (gMul (ginzDiffGen g) [(1, rest ++ v)])
        (gMul (gMul (ginzDiffGen g) [(1, rest)]) [(1, v)]) := by
      have h1 : gEquiv [(1, rest ++ v)] (gMul [(1, rest)] [(1, v)]) := by
        intro u0; unfold gMul; simp [gCoeff]
      exact gEquiv_trans (gEquiv_mul_right _ h1) (gEquiv_symm (gEquiv_mul_assoc _ _ _))
    rw [gCoeff_add, hpart1 w, gCoeff_scale, (gEquiv_mul_right [(1, [g])] ih) w,
        gCoeff_mul_right_add, gCoeff_mul_right_scale, Rat.mul_add]
    have hmul_v : gEquiv (gMul (gAdd (gMul (ginzDiffGen g) [(1, rest)])
        (gScale (if genDeg g % 2 = 0 then 1 else -1) (gMul [(1, [g])] (ginzDiffWord rest)))) [(1, v)])
        (gAdd (gMul (gMul (ginzDiffGen g) [(1, rest)]) [(1, v)])
              (gScale (if genDeg g % 2 = 0 then 1 else -1)
                (gMul [(1, [g])] (gMul (ginzDiffWord rest) [(1, v)])))) := by
      intro u0
      rw [gCoeff_mul_left_add, gCoeff_add, gCoeff_mul_left_scale, gCoeff_scale,
          (gEquiv_mul_assoc [(1, [g])] (ginzDiffWord rest) [(1, v)]) u0]
    change _ = gCoeff (gAdd (gMul (gAdd (gMul (ginzDiffGen g) [(1, rest)])
                  (gScale (if genDeg g % 2 = 0 then 1 else -1) (gMul [(1, [g])] (ginzDiffWord rest)))) [(1, v)])
                (gScale (if (genDeg g + wordDeg rest) % 2 = 0 then 1 else -1)
                  (gMul [(1, g :: rest)] (ginzDiffWord v)))) w
    rw [gCoeff_add, hmul_v w, gCoeff_add, gCoeff_scale, gCoeff_scale,
        (hmul_cons (ginzDiffWord v)) w, hsign, Rat.mul_assoc, Rat.add_assoc]

private theorem ginzDiff_mul_homog (d : Nat) (a b : GFree) (ha : gHomog d a) :
    gEquiv (ginzDiff (gMul a b))
      (gAdd (gMul (ginzDiff a) b)
            (gScale (if d % 2 = 0 then 1 else -1) (gMul a (ginzDiff b)))) := by
  induction a with
  | nil =>
    intro w; simp [gMul, ginzDiff, gAdd, gScale, gCoeff]
  | cons p rest ih =>
    rcases p with ⟨c1, u1⟩
    have hu1 : wordDeg u1 = d := ha (c1, u1) (List.Mem.head _)
    have hrest : gHomog d rest := fun q hq => ha q (List.Mem.tail _ hq)
    have hsingle : ∀ l : GFree,
        gEquiv (ginzDiff (gMul [(c1, u1)] l))
          (gAdd (gMul (gScale c1 (ginzDiffWord u1)) l)
                (gScale (if d % 2 = 0 then 1 else -1) (gMul [(c1, u1)] (ginzDiff l)))) := by
      intro l
      induction l with
      | nil =>
        intro w
        have hm0 : ∀ x : GFree, gCoeff (gMul x []) w = 0 := by
          intro x; induction x with | nil => rfl | cons _ r ihr => exact ihr
        rw [gCoeff_add, hm0, gCoeff_scale]
        have h1 : gMul [(c1, u1)] (ginzDiff []) = [] := rfl
        have h2 : ginzDiff (gMul [(c1, u1)] []) = [] := rfl
        rw [h1, h2, gCoeff_nil, Rat.mul_zero, Rat.add_zero]
      | cons q lrest ihl =>
        rcases q with ⟨c2, u2⟩
        intro w
        have hstepL : gEquiv (ginzDiff (gMul [(c1, u1)] ((c2, u2) :: lrest)))
            (gAdd (gScale (c1 * c2) (ginzDiffWord (u1 ++ u2))) (ginzDiff (gMul [(c1, u1)] lrest))) := by
          intro x; unfold gMul ginzDiff gAdd; simp
        rw [hstepL w, gCoeff_add, ihl w, gCoeff_scale, (ginzDiff_leibniz_word u1 u2) w,
            hu1, gCoeff_add, gCoeff_scale, Rat.mul_add]
        have hterm1 : gCoeff (gMul (gScale c1 (ginzDiffWord u1)) ((c2, u2) :: lrest)) w =
            c1 * c2 * gCoeff (gMul (ginzDiffWord u1) [(1, u2)]) w +
            gCoeff (gMul (gScale c1 (ginzDiffWord u1)) lrest) w := by
          have h1 : gMul (gScale c1 (ginzDiffWord u1)) ((c2, u2) :: lrest) =
              gMul (gScale c1 (ginzDiffWord u1)) (gAdd [(c2, u2)] lrest) := rfl
          rw [h1, gCoeff_mul_right_add, gCoeff_mul_left_scale]
          have h2 : [(c2, u2)] = gScale c2 [(1, u2)] := by
            unfold gScale; simp [Rat.mul_one]
          rw [h2, gCoeff_mul_right_scale, Rat.mul_assoc]
        have hterm2 : gCoeff (gMul [(c1, u1)] (ginzDiff ((c2, u2) :: lrest))) w =
            c1 * c2 * gCoeff (gMul [(1, u1)] (ginzDiffWord u2)) w +
            gCoeff (gMul [(c1, u1)] (ginzDiff lrest)) w := by
          have h1 : ginzDiff ((c2, u2) :: lrest) =
              gAdd (gScale c2 (ginzDiffWord u2)) (ginzDiff lrest) := rfl
          rw [h1, gCoeff_mul_right_add, gCoeff_mul_right_scale]
          have h2 : [(c1, u1)] = gScale c1 [(1, u1)] := by
            unfold gScale; simp [Rat.mul_one]
          rw [h2, gCoeff_mul_left_scale, ← Rat.mul_assoc, Rat.mul_comm c2 c1]
        rw [gCoeff_add (gMul (gScale c1 (ginzDiffWord u1)) ((c2, u2) :: lrest)),
            hterm1, gCoeff_scale, hterm2, Rat.mul_add,
            gCoeff_add (gMul (gScale c1 (ginzDiffWord u1)) lrest), gCoeff_scale]
        have hcomm : c1 * c2 * ((if d % 2 = 0 then (1 : Rat) else -1) *
            gCoeff (gMul [(1, u1)] (ginzDiffWord u2)) w) =
            (if d % 2 = 0 then (1 : Rat) else -1) *
            (c1 * c2 * gCoeff (gMul [(1, u1)] (ginzDiffWord u2)) w) := by
          rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm (c1 * c2)]
        rw [hcomm]
        exact rat_add4 _ _ _ _
    intro w
    have hsplit : gMul ((c1, u1) :: rest) b = gAdd (gMul [(c1, u1)] b) (gMul rest b) := by
      unfold gMul gAdd; simp [List.flatMap]
    have hdsplit : ginzDiff ((c1, u1) :: rest) = gAdd (gScale c1 (ginzDiffWord u1)) (ginzDiff rest) := rfl
    have hsplit2 : gMul ((c1, u1) :: rest) (ginzDiff b) =
        gAdd (gMul [(c1, u1)] (ginzDiff b)) (gMul rest (ginzDiff b)) := by
      unfold gMul gAdd; simp [List.flatMap]
    rw [hsplit, (ginzDiff_add _ _) w, gCoeff_add, (hsingle b) w, (ih hrest) w,
        gCoeff_add, gCoeff_add, gCoeff_scale, gCoeff_scale,
        gCoeff_add (gMul (ginzDiff ((c1, u1) :: rest)) b), hdsplit,
        gCoeff_mul_left_add, gCoeff_scale, hsplit2, gCoeff_add, Rat.mul_add]
    exact rat_add4 _ _ _ _

private theorem ginzDiffGen_homog (g : GGen) :
    ∀ p ∈ ginzDiffGen g, wordDeg p.2 + 1 = genDeg g := by
  cases g <;> simp [ginzDiffGen, wordDeg, genDeg]

private theorem ginzDiff_gen_sq (g : GGen) : gEquiv (ginzDiff (ginzDiffGen g)) [] := by
  cases g with
  | gx => intro _; rfl
  | gy => intro _; rfl
  | gz => intro _; rfl
  | gxs =>
    intro w
    change gCoeff (gAdd (gScale 1 (ginzDiffWord [.gy, .gz]))
             (gAdd (gScale (-1) (ginzDiffWord [.gz, .gy])) [])) w = 0
    simp [ginzDiffWord, ginzDiffGen, gMul, gAdd, gScale, gCoeff]
  | gys =>
    intro w
    change gCoeff (gAdd (gScale 1 (ginzDiffWord [.gz, .gx]))
             (gAdd (gScale (-1) (ginzDiffWord [.gx, .gz])) [])) w = 0
    simp [ginzDiffWord, ginzDiffGen, gMul, gAdd, gScale, gCoeff]
  | gzs =>
    intro w
    change gCoeff (gAdd (gScale 1 (ginzDiffWord [.gx, .gy]))
             (gAdd (gScale (-1) (ginzDiffWord [.gy, .gx])) [])) w = 0
    simp [ginzDiffWord, ginzDiffGen, gMul, gAdd, gScale, gCoeff]
  | gt =>
    intro w
    -- d(d(t)) = [x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0 (Jacobi identity)
    unfold ginzDiffGen ginzDiff
    simp only [ginzDiffWord, ginzDiffGen, gAdd, gMul, gScale,
               genDeg, List.flatMap, List.flatten, List.map, List.append_eq,
               List.cons_append, List.nil_append, List.append_nil,
               Nat.zero_mod, Nat.one_mod, ↓reduceIte,
               Rat.one_mul, Rat.mul_one, Rat.neg_mul, rat_neg_neg,
               gCoeff, Rat.add_zero]
    have hite_neg : ∀ b : Bool, (if b = true then (-1 : Rat) else 0) = -(if b = true then (1 : Rat) else 0) := by
      intro b; cases b <;> simp [Rat.neg_zero]
    rw [hite_neg, hite_neg, hite_neg, hite_neg, hite_neg, hite_neg]
    generalize (if ([GGen.gx, GGen.gy, GGen.gz] == w) = true then (1 : Rat) else 0) = a
    generalize (if ([GGen.gx, GGen.gz, GGen.gy] == w) = true then (1 : Rat) else 0) = b
    generalize (if ([GGen.gy, GGen.gz, GGen.gx] == w) = true then (1 : Rat) else 0) = c
    generalize (if ([GGen.gz, GGen.gy, GGen.gx] == w) = true then (1 : Rat) else 0) = d
    generalize (if ([GGen.gy, GGen.gx, GGen.gz] == w) = true then (1 : Rat) else 0) = e
    generalize (if ([GGen.gz, GGen.gx, GGen.gy] == w) = true then (1 : Rat) else 0) = f
    -- Goal is `a + (-b + (-c + (d + (c + (-e + (-f + (b + (f + (-d + (-a + e)))))))))) = 0`
    have hstep1 : a + (-b + (-c + (d + (c + (-e + (-f + (b + (f + (-d + (-a + e)))))))))) =
        ((a + -a) + (b + -b)) + (((c + -c) + (d + -d)) + ((e + -e) + (f + -f))) := by
      -- Rearrange purely with Rat.add_assoc / Rat.add_comm
      have hcomm : ∀ x y z : Rat, x + (y + z) = y + (x + z) := fun x y z => by
        rw [← Rat.add_assoc, Rat.add_comm x y, Rat.add_assoc]
      calc a + (-b + (-c + (d + (c + (-e + (-f + (b + (f + (-d + (-a + e))))))))))
          = a + (-b + ((-c + c) + (d + (-e + (-f + (b + (f + (-d + (-a + e))))))))) := by
              rw [hcomm d c, ← Rat.add_assoc (-c) c]
        _ = a + (-b + (d + (-e + (-f + (b + (f + (-d + (-a + e)))))))) := by
              rw [Rat.neg_add_cancel, Rat.zero_add]
        _ = a + (-b + (d + (-e + ((-f + f) + (b + (-d + (-a + e))))))) := by
              rw [hcomm b f, ← Rat.add_assoc (-f) f]
        _ = a + (-b + (d + (-e + (b + (-d + (-a + e)))))) := by
              rw [Rat.neg_add_cancel, Rat.zero_add]
        _ = a + ((-b + b) + (d + (-e + (-d + (-a + e))))) := by
              rw [hcomm (-e) b, hcomm d b, ← Rat.add_assoc (-b) b]
        _ = a + (d + (-e + (-d + (-a + e)))) := by
              rw [Rat.neg_add_cancel, Rat.zero_add]
        _ = a + ((d + -d) + (-e + (-a + e))) := by
              rw [hcomm (-e) (-d), ← Rat.add_assoc d (-d)]
        _ = a + (-e + (-a + e)) := by
              rw [Rat.add_neg_cancel, Rat.zero_add]
        _ = (a + -a) + (-e + e) := by
              rw [hcomm (-e) (-a), ← Rat.add_assoc a (-a)]
        _ = ((a + -a) + (b + -b)) + (((c + -c) + (d + -d)) + ((e + -e) + (f + -f))) := by
              simp only [Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.zero_add]
    rw [hstep1]
    simp only [Rat.add_neg_cancel, Rat.zero_add]

private theorem ginzDiff_word_sq (u : List GGen) : gEquiv (ginzDiff (ginzDiffWord u)) [] := by
  induction u with
  | nil => intro _; rfl
  | cons g rest ih =>
    intro w
    change gCoeff (ginzDiff (gAdd (gMul (ginzDiffGen g) [(1, rest)])
             (gScale (if genDeg g % 2 = 0 then 1 else -1) (gMul [(1, [g])] (ginzDiffWord rest))))) w = 0
    rw [(ginzDiff_add _ _) w, gCoeff_add, (ginzDiff_scale _ _) w, gCoeff_scale]
    have hdeg_g : gHomog (genDeg g) [(1, [g])] := by
      intro p hp; simp at hp; rcases hp with ⟨rfl, rfl⟩; simp [wordDeg]
    have hpart2 := (ginzDiff_mul_homog (genDeg g) [(1, [g])] (ginzDiffWord rest) hdeg_g) w
    rw [hpart2, gCoeff_add, gCoeff_scale]
    have hdg1 : gEquiv (ginzDiff [(1, [g])]) (ginzDiffGen g) := by
      intro x
      change gCoeff (gAdd (gScale 1 (ginzDiffWord [g])) []) x = gCoeff (ginzDiffGen g) x
      rw [gCoeff_add, gCoeff_nil, Rat.add_zero, gCoeff_scale, Rat.one_mul, ginzDiff_word_singleton g x]
    rw [(gEquiv_mul_left (ginzDiffWord rest) hdg1) w, (gEquiv_mul_right [(1, [g])] ih) w]
    have hm0 : gCoeff (gMul [(1, [g])] []) w = 0 := rfl
    rw [hm0, Rat.mul_zero, Rat.add_zero]
    cases hg : genDeg g with
    | zero =>
      have hd0 : ginzDiffGen g = [] := by cases g <;> simp [genDeg] at hg <;> rfl
      rw [hd0]
      change gCoeff (ginzDiff []) w + (if 0 % 2 = 0 then (1 : Rat) else -1) * gCoeff [] w = 0
      simp [ginzDiff, gCoeff, Rat.mul_zero, Rat.add_zero]
    | succ d' =>
      have hhom : gHomog d' (ginzDiffGen g) := by
        intro p hp
        have := ginzDiffGen_homog g p hp
        omega
      rw [(ginzDiff_mul_homog d' (ginzDiffGen g) [(1, rest)] hhom) w, gCoeff_add, gCoeff_scale,
          (gEquiv_mul_left [(1, rest)] (ginzDiff_gen_sq g)) w]
      have hzL : gCoeff (gMul [] [(1, rest)]) w = 0 := rfl
      rw [hzL, Rat.zero_add]
      have hdrest : gEquiv (ginzDiff [(1, rest)]) (ginzDiffWord rest) := by
        intro x
        change gCoeff (gAdd (gScale 1 (ginzDiffWord rest)) []) x = gCoeff (ginzDiffWord rest) x
        rw [gCoeff_add, gCoeff_nil, Rat.add_zero, gCoeff_scale, Rat.one_mul]
      rw [(gEquiv_mul_right (ginzDiffGen g) hdrest) w]
      by_cases hpar : d' % 2 = 0
      · have hpar1 : (d' + 1) % 2 ≠ 0 := by omega
        simp only [hpar, hpar1, ↓reduceIte, Rat.one_mul, rat_neg_one_mul]
        exact Rat.add_neg_cancel _
      · have hpar1 : (d' + 1) % 2 = 0 := by omega
        simp only [hpar, hpar1, ↓reduceIte, Rat.one_mul, rat_neg_one_mul]
        exact Rat.neg_add_cancel _

private theorem ginzDiff_sq (a : GFree) : gEquiv (ginzDiff (ginzDiff a)) [] := by
  induction a with
  | nil => intro _; rfl
  | cons p rest ih =>
    rcases p with ⟨c, u⟩
    intro w
    change gCoeff (ginzDiff (gAdd (gScale c (ginzDiffWord u)) (ginzDiff rest))) w = 0
    rw [(ginzDiff_add _ _) w, gCoeff_add, (ginzDiff_scale _ _) w, gCoeff_scale,
        ginzDiff_word_sq u w, ih w, gCoeff_nil, Rat.mul_zero, Rat.zero_add]

/-! ### `H_0(Gamma(Q_3, W_3)) ≃ Q[x, y, z]` -/

private def canonWord (a b c : Nat) : List GGen :=
  List.replicate a GGen.gx ++ List.replicate b GGen.gy ++ List.replicate c GGen.gz

private theorem countGen_append (g : GGen) (u v : List GGen) :
    countGen g (u ++ v) = countGen g u + countGen g v := by
  induction u with
  | nil => simp [countGen]
  | cons x xs ih => simp [countGen, ih, Nat.add_assoc]

private theorem countGen_replicate (g h : GGen) (n : Nat) :
    countGen g (List.replicate n h) = if h == g then n else 0 := by
  induction n with
  | zero => simp [countGen]
  | succ n ih =>
    simp only [List.replicate_succ, countGen, ih]
    by_cases heq : (h == g) = true
    · simp [heq]; omega
    · simp [heq]

private theorem countGen_canon (a b c : Nat) :
    countGen .gx (canonWord a b c) = a ∧
    countGen .gy (canonWord a b c) = b ∧
    countGen .gz (canonWord a b c) = c := by
  unfold canonWord
  simp [countGen_append, countGen_replicate]

private theorem wordDeg_append (u v : List GGen) : wordDeg (u ++ v) = wordDeg u + wordDeg v := by
  induction u with
  | nil => simp [wordDeg]
  | cons x xs ih => simp [wordDeg, ih, Nat.add_assoc]

private theorem wordDeg_replicate_zero (g : GGen) (hg : genDeg g = 0) (n : Nat) :
    wordDeg (List.replicate n g) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, wordDeg, hg, ih]

private theorem wordDeg_canon (a b c : Nat) : wordDeg (canonWord a b c) = 0 := by
  unfold canonWord
  rw [wordDeg_append, wordDeg_append,
      wordDeg_replicate_zero .gx rfl a,
      wordDeg_replicate_zero .gy rfl b,
      wordDeg_replicate_zero .gz rfl c]

private theorem abelMap_add (x y : GFree) : abelMap (gAdd x y) = pAdd (abelMap x) (abelMap y) := by
  induction x with
  | nil => exact (poly3AbGrp.zero_add _).symm
  | cons p rest ih =>
    rcases p with ⟨c, w⟩
    change pAdd (pMon c (countGen .gx w) (countGen .gy w) (countGen .gz w)) (abelMap (gAdd rest y)) =
           pAdd (pAdd (pMon c (countGen .gx w) (countGen .gy w) (countGen .gz w)) (abelMap rest)) (abelMap y)
    rw [ih]
    exact Subtype.ext (funext fun a => funext fun b => funext fun c => (Rat.add_assoc _ _ _).symm)

private theorem abelMap_scale (r : Rat) (x : GFree) :
    ∀ a b c : Nat, (abelMap (gScale r x)).val a b c = r * (abelMap x).val a b c := by
  induction x with
  | nil => intro _ _ _; exact (Rat.mul_zero r).symm
  | cons p rest ih =>
    rcases p with ⟨c0, w⟩
    intro a b c
    change (if a = countGen .gx w ∧ b = countGen .gy w ∧ c = countGen .gz w then r * c0 else 0) +
             (abelMap (gScale r rest)).val a b c =
           r * ((if a = countGen .gx w ∧ b = countGen .gy w ∧ c = countGen .gz w then c0 else 0) +
             (abelMap rest).val a b c)
    rw [ih a b c, Rat.mul_add]
    by_cases h : a = countGen .gx w ∧ b = countGen .gy w ∧ c = countGen .gz w
    · simp [h]
    · simp [h, Rat.mul_zero]

private def buildK (P : Poly3) (i j : Nat) : Nat → GFree
  | 0 => [(P.val i j 0, canonWord i j 0)]
  | k + 1 => (P.val i j (k + 1), canonWord i j (k + 1)) :: buildK P i j k

private def buildJK (P : Poly3) (N i : Nat) : Nat → GFree
  | 0 => buildK P i 0 N
  | j + 1 => gAdd (buildK P i (j + 1) N) (buildJK P N i j)

private def buildIJK (P : Poly3) (N : Nat) : Nat → GFree
  | 0 => buildJK P N 0 N
  | i + 1 => gAdd (buildJK P N (i + 1) N) (buildIJK P N i)

private theorem abelMap_canon_list (P : Poly3) (N : Nat) :
    ∃ a : GFree, gHomog 0 a ∧
      (∀ i j k : Nat, (abelMap a).val i j k = if i ≤ N ∧ j ≤ N ∧ k ≤ N then P.val i j k else 0) := by
  have hK_homog : ∀ i j k, gHomog 0 (buildK P i j k) := by
    intro i j k; induction k with
    | zero => intro p hp; simp [buildK] at hp; rcases hp with ⟨rfl, rfl⟩; exact wordDeg_canon i j 0
    | succ k ih =>
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact wordDeg_canon i j (k + 1)
      · exact ih p hp'
  have hK_val : ∀ i j k a b c,
      (abelMap (buildK P i j k)).val a b c =
        if a = i ∧ b = j ∧ c ≤ k then P.val i j c else 0 := by
    intro i j k a b c; induction k with
    | zero =>
      change (if a = countGen .gx (canonWord i j 0) ∧ b = countGen .gy (canonWord i j 0) ∧
                 c = countGen .gz (canonWord i j 0) then P.val i j 0 else 0) + 0 = _
      rw [Rat.add_zero, (countGen_canon i j 0).1, (countGen_canon i j 0).2.1, (countGen_canon i j 0).2.2]
      by_cases h : a = i ∧ b = j ∧ c = 0
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · simp [h]
    | succ k ih =>
      change (if a = countGen .gx (canonWord i j (k + 1)) ∧ b = countGen .gy (canonWord i j (k + 1)) ∧
                 c = countGen .gz (canonWord i j (k + 1)) then P.val i j (k + 1) else 0) +
             (abelMap (buildK P i j k)).val a b c = _
      rw [ih, (countGen_canon i j (k + 1)).1, (countGen_canon i j (k + 1)).2.1, (countGen_canon i j (k + 1)).2.2]
      by_cases h1 : a = i ∧ b = j ∧ c = k + 1
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        have hnot : ¬ (k + 1 ≤ k) := by omega
        simp [hnot, Rat.add_zero]
      · by_cases h2 : a = i ∧ b = j ∧ c ≤ k
        · have hle : a = i ∧ b = j ∧ c ≤ k + 1 := ⟨h2.1, h2.2.1, Nat.le_succ_of_le h2.2.2⟩
          rw [if_neg h1, if_pos h2, if_pos hle, Rat.zero_add]
        · have hnot : ¬ (a = i ∧ b = j ∧ c ≤ k + 1) := by omega
          rw [if_neg h1, if_neg h2, if_neg hnot, Rat.zero_add]
  have hJK_homog : ∀ i j, gHomog 0 (buildJK P N i j) := by
    intro i j; induction j with
    | zero => exact hK_homog i 0 N
    | succ j ih =>
      intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hK_homog i (j + 1) N p hp1
      · exact ih p hp2
  have hJK_val : ∀ i j a b c,
      (abelMap (buildJK P N i j)).val a b c =
        if a = i ∧ b ≤ j ∧ c ≤ N then P.val i b c else 0 := by
    intro i j a b c; induction j with
    | zero =>
      rw [buildJK, hK_val]
      by_cases h : a = i ∧ b = 0 ∧ c ≤ N
      · rcases h with ⟨rfl, rfl, hc⟩; simp [hc]
      · simp [h]
    | succ j ih =>
      change (abelMap (gAdd (buildK P i (j + 1) N) (buildJK P N i j))).val a b c = _
      rw [abelMap_add]
      change (abelMap (buildK P i (j + 1) N)).val a b c + (abelMap (buildJK P N i j)).val a b c = _
      rw [hK_val, ih]
      by_cases h1 : a = i ∧ b = j + 1 ∧ c ≤ N
      · rcases h1 with ⟨rfl, rfl, hc⟩
        have hnot : ¬ (j + 1 ≤ j) := by omega
        simp [hnot, hc, Rat.add_zero]
      · by_cases h2 : a = i ∧ b ≤ j ∧ c ≤ N
        · have hle : a = i ∧ b ≤ j + 1 ∧ c ≤ N := ⟨h2.1, Nat.le_succ_of_le h2.2.1, h2.2.2⟩
          rw [if_neg h1, if_pos h2, if_pos hle, Rat.zero_add]
        · have hnot : ¬ (a = i ∧ b ≤ j + 1 ∧ c ≤ N) := by omega
          rw [if_neg h1, if_neg h2, if_neg hnot, Rat.zero_add]
  have hIJK_homog : ∀ i, gHomog 0 (buildIJK P N i) := by
    intro i; induction i with
    | zero => exact hJK_homog 0 N
    | succ i ih =>
      intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hJK_homog (i + 1) N p hp1
      · exact ih p hp2
  have hIJK_val : ∀ i a b c,
      (abelMap (buildIJK P N i)).val a b c =
        if a ≤ i ∧ b ≤ N ∧ c ≤ N then P.val a b c else 0 := by
    intro i a b c; induction i with
    | zero =>
      rw [buildIJK, hJK_val]
      by_cases h : a = 0 ∧ b ≤ N ∧ c ≤ N
      · rcases h with ⟨rfl, hb, hc⟩; simp [hb, hc]
      · simp [h]
    | succ i ih =>
      change (abelMap (gAdd (buildJK P N (i + 1) N) (buildIJK P N i))).val a b c = _
      rw [abelMap_add]
      change (abelMap (buildJK P N (i + 1) N)).val a b c + (abelMap (buildIJK P N i)).val a b c = _
      rw [hJK_val, ih]
      by_cases h1 : a = i + 1 ∧ b ≤ N ∧ c ≤ N
      · rcases h1 with ⟨rfl, hb, hc⟩
        have hnot : ¬ (i + 1 ≤ i) := by omega
        simp [hnot, hb, hc, Rat.add_zero]
      · by_cases h2 : a ≤ i ∧ b ≤ N ∧ c ≤ N
        · have hle : a ≤ i + 1 ∧ b ≤ N ∧ c ≤ N := ⟨Nat.le_succ_of_le h2.1, h2.2.1, h2.2.2⟩
          rw [if_neg h1, if_pos h2, if_pos hle, Rat.zero_add]
        · have hnot : ¬ (a ≤ i + 1 ∧ b ≤ N ∧ c ≤ N) := by omega
          rw [if_neg h1, if_neg h2, if_neg hnot, Rat.zero_add]
  exact ⟨buildIJK P N N, hIJK_homog N, hIJK_val N⟩

private theorem abelMap_surj (P : Poly3) : ∃ a : GFree, gHomog 0 a ∧ abelMap a = P := by
  rcases P.property with ⟨N, hN⟩
  rcases abelMap_canon_list P N with ⟨a, ha, hval⟩
  refine ⟨a, ha, Subtype.ext (funext fun i => funext fun j => funext fun k => ?_)⟩
  rw [hval i j k]
  by_cases hle : i ≤ N ∧ j ≤ N ∧ k ≤ N
  · simp [hle]
  · have hgt : N < i + j + k := by omega
    simp [hle, hN i j k hgt]

private theorem abelMap_mul_single (u v : List GGen) (x : GFree) :
    ∀ a b c : Nat,
      (abelMap (gMul [(1, u)] (gMul x [(1, v)]))).val a b c =
        if countGen .gx u + countGen .gx v ≤ a ∧
           countGen .gy u + countGen .gy v ≤ b ∧
           countGen .gz u + countGen .gz v ≤ c then
          (abelMap x).val (a - countGen .gx u - countGen .gx v)
                          (b - countGen .gy u - countGen .gy v)
                          (c - countGen .gz u - countGen .gz v)
        else 0 := by
  induction x with
  | nil =>
    intro a b c
    change (0 : Rat) = _
    by_cases h : countGen .gx u + countGen .gx v ≤ a ∧
                 countGen .gy u + countGen .gy v ≤ b ∧
                 countGen .gz u + countGen .gz v ≤ c
    · simp [h]; rfl
    · simp [h]
  | cons p rest ih =>
    rcases p with ⟨r, w⟩
    intro a b c
    have hstep : gMul [(1, u)] (gMul ((r, w) :: rest) [(1, v)]) =
        (1 * (r * 1), u ++ (w ++ v)) :: gMul [(1, u)] (gMul rest [(1, v)]) := by
      unfold gMul; simp
    rw [hstep]
    change (if a = countGen .gx (u ++ (w ++ v)) ∧
               b = countGen .gy (u ++ (w ++ v)) ∧
               c = countGen .gz (u ++ (w ++ v)) then 1 * (r * 1) else 0) +
           (abelMap (gMul [(1, u)] (gMul rest [(1, v)]))).val a b c = _
    rw [ih a b c, Rat.one_mul, Rat.mul_one,
        countGen_append, countGen_append, countGen_append,
        countGen_append, countGen_append, countGen_append]
    by_cases hle : countGen .gx u + countGen .gx v ≤ a ∧
                   countGen .gy u + countGen .gy v ≤ b ∧
                   countGen .gz u + countGen .gz v ≤ c
    · simp only [hle]
      have hiff : (a = countGen .gx u + (countGen .gx w + countGen .gx v) ∧
                   b = countGen .gy u + (countGen .gy w + countGen .gy v) ∧
                   c = countGen .gz u + (countGen .gz w + countGen .gz v)) ↔
                  (a - countGen .gx u - countGen .gx v = countGen .gx w ∧
                   b - countGen .gy u - countGen .gy v = countGen .gy w ∧
                   c - countGen .gz u - countGen .gz v = countGen .gz w) := by omega
      change _ = (if a - countGen .gx u - countGen .gx v = countGen .gx w ∧
                     b - countGen .gy u - countGen .gy v = countGen .gy w ∧
                     c - countGen .gz u - countGen .gz v = countGen .gz w then r else 0) +
                 (abelMap rest).val (a - countGen .gx u - countGen .gx v)
                                    (b - countGen .gy u - countGen .gy v)
                                    (c - countGen .gz u - countGen .gz v)
      by_cases heq : a - countGen .gx u - countGen .gx v = countGen .gx w ∧
                     b - countGen .gy u - countGen .gy v = countGen .gy w ∧
                     c - countGen .gz u - countGen .gz v = countGen .gz w
      · have heq2 := hiff.mpr heq
        simp [heq2]
      · have heq2 : ¬ (a = countGen .gx u + (countGen .gx w + countGen .gx v) ∧
                       b = countGen .gy u + (countGen .gy w + countGen .gy v) ∧
                       c = countGen .gz u + (countGen .gz w + countGen .gz v)) :=
          fun h => heq (hiff.mp h)
        simp [heq, heq2]
    · simp only [hle, ↓reduceIte]
      have hne : ¬ (a = countGen .gx u + (countGen .gx w + countGen .gx v) ∧
                    b = countGen .gy u + (countGen .gy w + countGen .gy v) ∧
                    c = countGen .gz u + (countGen .gz w + countGen .gz v)) := by omega
      simp [hne, Rat.zero_add]

private theorem abelMap_ginzDiffWord_deg1 (w : List GGen) (hw : wordDeg w = 1) :
    abelMap (ginzDiffWord w) = pZero := by
  induction w with
  | nil => simp [wordDeg] at hw
  | cons g rest ih =>
    simp only [wordDeg] at hw
    cases hg : genDeg g with
    | zero =>
      have hd0 : ginzDiffGen g = [] := by cases g <;> simp [genDeg] at hg <;> rfl
      have hrest : wordDeg rest = 1 := by omega
      have hstep : ginzDiffWord (g :: rest) =
          gScale 1 (gMul [(1, [g])] (ginzDiffWord rest)) := by
        rw [ginzDiffWord, hd0, hg]
        rfl
      rw [hstep]
      apply Subtype.ext; funext a; funext b; funext c
      rw [abelMap_scale, Rat.one_mul]
      have hmul : gMul [(1, [g])] (ginzDiffWord rest) =
          gMul [(1, [g])] (gMul (ginzDiffWord rest) [(1, [])]) := by
        -- avoid extra lemma: compute directly by induction on ginzDiffWord rest
        clear hstep
        induction ginzDiffWord rest with
        | nil => rfl
        | cons p l ihl =>
          rcases p with ⟨r, u⟩
          unfold gMul at ihl ⊢
          simp [Rat.mul_one, List.append_nil] at ihl ⊢
      rw [hmul, abelMap_mul_single [g] [] (ginzDiffWord rest) a b c, ih hrest]
      by_cases h : countGen .gx [g] + countGen .gx [] ≤ a ∧
                   countGen .gy [g] + countGen .gy [] ≤ b ∧
                   countGen .gz [g] + countGen .gz [] ≤ c
      · rw [if_pos h]; rfl
      · rw [if_neg h]; rfl
    | succ d' =>
      have hd' : d' = 0 := by omega
      subst hd'
      have hrest0 : wordDeg rest = 0 := by omega
      have hdrest : ginzDiffWord rest = [] := by
        clear ih hw
        induction rest with
        | nil => rfl
        | cons h hs ihs =>
          simp only [wordDeg] at hrest0
          have hh : genDeg h = 0 := by omega
          have hhs : wordDeg hs = 0 := by omega
          have hdh : ginzDiffGen h = [] := by cases h <;> simp [genDeg] at hh <;> rfl
          unfold ginzDiffWord; rw [hdh, ihs hhs]; rfl
      have hstep : ginzDiffWord (g :: rest) = gMul (ginzDiffGen g) [(1, rest)] := by
        unfold ginzDiffWord; rw [hdrest]; simp [gMul, gScale, gAdd]
      rw [hstep]
      have hcomm_zero : ∀ g1 g2 : GGen,
          abelMap (gMul [(1, [g1, g2]), (-1, [g2, g1])] [(1, rest)]) = pZero := by
        intro g1 g2
        apply Subtype.ext; funext a; funext b; funext c
        unfold gMul abelMap
        simp only [List.flatMap, List.map, Rat.mul_one]
        change (if a = countGen .gx (g1 :: g2 :: rest) ∧ b = countGen .gy (g1 :: g2 :: rest) ∧
                   c = countGen .gz (g1 :: g2 :: rest) then (1 : Rat) else 0) +
               ((if a = countGen .gx (g2 :: g1 :: rest) ∧ b = countGen .gy (g2 :: g1 :: rest) ∧
                    c = countGen .gz (g2 :: g1 :: rest) then (-1 : Rat) else 0) + 0) = 0
        rw [Rat.add_zero]
        have hcnt : ∀ x : GGen, countGen x (g1 :: g2 :: rest) = countGen x (g2 :: g1 :: rest) := by
          intro x; simp [countGen]; omega
        rw [hcnt .gx, hcnt .gy, hcnt .gz]
        by_cases h : a = countGen .gx (g2 :: g1 :: rest) ∧
                     b = countGen .gy (g2 :: g1 :: rest) ∧
                     c = countGen .gz (g2 :: g1 :: rest)
        · simp [h, Rat.add_neg_cancel]
        · simp [h, Rat.zero_add]
      cases g with
      | gx => simp [genDeg] at hg
      | gy => simp [genDeg] at hg
      | gz => simp [genDeg] at hg
      | gxs => exact hcomm_zero .gy .gz
      | gys => exact hcomm_zero .gz .gx
      | gzs => exact hcomm_zero .gx .gy
      | gt => simp [genDeg] at hg

private theorem abelMap_ginzDiff_zero (b : GFree) (hb : gHomog 1 b) :
    abelMap (ginzDiff b) = pZero := by
  induction b with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, w⟩
    have hw : wordDeg w = 1 := hb (c, w) (List.Mem.head _)
    have hrest : gHomog 1 rest := fun q hq => hb q (List.Mem.tail _ hq)
    change abelMap (gAdd (gScale c (ginzDiffWord w)) (ginzDiff rest)) = pZero
    rw [abelMap_add, ih hrest]
    apply Subtype.ext; funext i; funext j; funext k
    change (abelMap (gScale c (ginzDiffWord w))).val i j k + 0 = 0
    rw [Rat.add_zero, abelMap_scale, abelMap_ginzDiffWord_deg1 w hw]
    exact Rat.mul_zero c

private theorem abelMap_congr {a1 a2 : GFree} (h : gEquiv a1 a2) : abelMap a1 = abelMap a2 := by
  -- Use induction on the combined word list: both sides sum `gCoeff _ w` over distinct words
  -- Simpler: prove `abelMap a = pZero` from `gEquiv a []`!
  -- Wait: we only need `abelMap_congr` for `gEquiv a (ginzDiff b)` -> `abelMap a = abelMap (ginzDiff b)`!
  -- Let's prove `∀ a b, gEquiv a b → abelMap a = abelMap b` by induction on `a.length + b.length`?
  -- Even simpler: prove `abelMap_of_equiv_zero : gEquiv x [] → abelMap x = pZero` by induction on `x.length`!
  have hzero : ∀ (n : Nat) (x : GFree), x.length ≤ n → gEquiv x [] → abelMap x = pZero := by
    intro n
    induction n with
    | zero =>
      intro x hx _
      cases x with
      | nil => rfl
      | cons _ _ => simp at hx
    | succ n ih =>
      intro x hx h0
      cases x with
      | nil => rfl
      | cons p rest =>
        rcases p with ⟨c, w⟩
        -- Partition `rest` into terms with word `w` and terms with word `≠ w`
        let rest' := rest.filter (fun q => !(q.2 == w))
        let coeffSum : GFree → Rat := fun l =>
          l.foldl (fun acc q => if q.2 == w then acc + q.1 else acc) 0
        have hsplit : ∀ l : GFree,
            (∀ u : List GGen, gCoeff l u =
              (if w == u then coeffSum l else 0) + gCoeff (l.filter (fun q => !(q.2 == w))) u) ∧
            (∀ i j k : Nat, (abelMap l).val i j k =
              (pMon (coeffSum l) (countGen .gx w) (countGen .gy w) (countGen .gz w)).val i j k +
              (abelMap (l.filter (fun q => !(q.2 == w)))).val i j k) := by
          have hfold : ∀ (init : Rat) (l : GFree),
              l.foldl (fun acc q => if q.2 == w then acc + q.1 else acc) init =
              init + coeffSum l := by
            intro init l
            induction l generalizing init with
            | nil => simp [coeffSum, Rat.add_zero]
            | cons q lr ihl =>
              simp only [coeffSum, List.foldl_cons]
              cases hqw : (q.2 == w)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [ihl init, ihl 0, Rat.zero_add]
              · simp only [↓reduceIte]
                rw [ihl (init + q.1), ihl (0 + q.1), Rat.zero_add, Rat.add_assoc]
          intro l
          induction l with
          | nil =>
            refine ⟨fun _ => ?_, fun _ _ _ => ?_⟩
            · simp [coeffSum, gCoeff, Rat.zero_add]
            · simp [coeffSum, abelMap, pMon, pZero, Rat.zero_add]
          | cons q lr ihl =>
            rcases q with ⟨c1, u1⟩
            have hcf : coeffSum ((c1, u1) :: lr) = (if u1 == w then c1 else 0) + coeffSum lr := by
              change lr.foldl (fun acc q => if q.2 == w then acc + q.1 else acc)
                       (if u1 == w then 0 + c1 else 0) = _
              rw [hfold]
              by_cases hu : (u1 == w) = true
              · simp [hu, Rat.zero_add]
              · simp [hu]
            constructor
            · intro u
              rw [hcf]
              by_cases hu : (u1 == w) = true
              · have huw : u1 = w := eq_of_beq hu
                subst huw
                have hfl : ((c1, u1) :: lr).filter (fun q => !(q.2 == u1)) =
                    lr.filter (fun q => !(q.2 == u1)) := by simp [List.filter]
                rw [hfl]
                simp only [beq_self_eq_true, ↓reduceIte]
                change (if u1 == u then c1 else 0) + gCoeff lr u =
                       (if u1 == u then c1 + coeffSum lr else 0) +
                       gCoeff (lr.filter (fun q => !(q.2 == u1))) u
                rw [ihl.1 u]
                by_cases hwu : (u1 == u) = true
                · simp [hwu, Rat.add_assoc]
                · simp [hwu, Rat.zero_add]
              · have hfl : ((c1, u1) :: lr).filter (fun q => !(q.2 == w)) =
                    (c1, u1) :: lr.filter (fun q => !(q.2 == w)) := by simp [List.filter, hu]
                rw [hfl]
                simp only [hu]
                change (if u1 == u then c1 else 0) + gCoeff lr u =
                       (if w == u then 0 + coeffSum lr else 0) +
                       ((if u1 == u then c1 else 0) + gCoeff (lr.filter (fun q => !(q.2 == w))) u)
                rw [ihl.1 u, Rat.zero_add, ← Rat.add_assoc, Rat.add_comm (if u1 == u then c1 else 0),
                    Rat.add_assoc]
            · intro i j k
              rw [hcf]
              by_cases hu : (u1 == w) = true
              · have huw : u1 = w := eq_of_beq hu
                subst huw
                have hfl : ((c1, u1) :: lr).filter (fun q => !(q.2 == u1)) =
                    lr.filter (fun q => !(q.2 == u1)) := by simp [List.filter]
                rw [hfl]
                simp only [beq_self_eq_true, ↓reduceIte]
                change (if i = countGen .gx u1 ∧ j = countGen .gy u1 ∧ k = countGen .gz u1 then c1 else 0) +
                       (abelMap lr).val i j k =
                       (if i = countGen .gx u1 ∧ j = countGen .gy u1 ∧ k = countGen .gz u1
                        then c1 + coeffSum lr else 0) +
                       (abelMap (lr.filter (fun q => !(q.2 == u1)))).val i j k
                rw [ihl.2 i j k]
                change _ + ((if i = countGen .gx u1 ∧ j = countGen .gy u1 ∧ k = countGen .gz u1
                             then coeffSum lr else 0) + _) = _
                by_cases hm : i = countGen .gx u1 ∧ j = countGen .gy u1 ∧ k = countGen .gz u1
                · simp [hm, Rat.add_assoc]
                · simp [hm, Rat.zero_add]
              · have hfl : ((c1, u1) :: lr).filter (fun q => !(q.2 == w)) =
                    (c1, u1) :: lr.filter (fun q => !(q.2 == w)) := by simp [List.filter, hu]
                rw [hfl]
                simp only [hu]
                change (if i = countGen .gx u1 ∧ j = countGen .gy u1 ∧ k = countGen .gz u1 then c1 else 0) +
                       (abelMap lr).val i j k =
                       (if i = countGen .gx w ∧ j = countGen .gy w ∧ k = countGen .gz w
                        then 0 + coeffSum lr else 0) +
                       ((if i = countGen .gx u1 ∧ j = countGen .gy u1 ∧ k = countGen .gz u1 then c1 else 0) +
                        (abelMap (lr.filter (fun q => !(q.2 == w)))).val i j k)
                rw [ihl.2 i j k, Rat.zero_add]
                change _ + ((if i = countGen .gx w ∧ j = countGen .gy w ∧ k = countGen .gz w
                             then coeffSum lr else 0) + _) = _
                rw [← Rat.add_assoc, Rat.add_comm (if i = countGen .gx u1 ∧ j = countGen .gy u1 ∧ k = countGen .gz u1 then c1 else 0),
                    Rat.add_assoc]
        have hcw0 : c + coeffSum rest = 0 := by
          have h1 := h0 w
          change (if w == w then c else 0) + gCoeff rest w = 0 at h1
          have hrf : gCoeff rest' w = 0 := by
            have hgen : ∀ l : GFree, gCoeff (l.filter (fun q => !(q.2 == w))) w = 0 := by
              intro l; induction l with
              | nil => rfl
              | cons q lr ihl =>
                cases hqw : (q.2 == w)
                · simp only [List.filter, hqw, Bool.not_false, gCoeff, ihl, Rat.add_zero]
                  simp
                · simp [List.filter, hqw, ihl]
            exact hgen rest
          rw [(hsplit rest).1 w, hrf, Rat.add_zero] at h1
          simp only [beq_self_eq_true, ↓reduceIte] at h1
          exact h1
        have hrest0 : gEquiv rest' [] := by
          intro u
          cases huw : (w == u)
          · have h1 := h0 u
            change (if w == u then c else 0) + gCoeff rest u = 0 at h1
            rw [(hsplit rest).1 u] at h1
            simp only [huw, Bool.false_eq_true, ↓reduceIte, Rat.zero_add] at h1
            exact h1
          · have heq : w = u := eq_of_beq huw
            subst heq
            have hgen : ∀ l : GFree, gCoeff (l.filter (fun q => !(q.2 == w))) w = 0 := by
              intro l; induction l with
              | nil => rfl
              | cons q lr ihl =>
                cases hqw : (q.2 == w)
                · simp only [List.filter, hqw, Bool.not_false, gCoeff, ihl, Rat.add_zero]
                  simp
                · simp [List.filter, hqw, ihl]
            exact hgen rest
        have hlen : rest'.length ≤ n := by
          dsimp only [rest']
          have h1 := List.length_filter_le (fun q : Rat × List GGen => !(q.2 == w)) rest
          simp at hx; omega
        have hab_rest' : abelMap rest' = pZero := ih rest' hlen hrest0
        apply Subtype.ext; funext i; funext j; funext k
        change (if i = countGen .gx w ∧ j = countGen .gy w ∧ k = countGen .gz w then c else 0) +
               (abelMap rest).val i j k = 0
        rw [(hsplit rest).2 i j k, hab_rest']
        change _ + ((if i = countGen .gx w ∧ j = countGen .gy w ∧ k = countGen .gz w then coeffSum rest else 0) + 0) = 0
        rw [Rat.add_zero]
        by_cases hm : i = countGen .gx w ∧ j = countGen .gy w ∧ k = countGen .gz w
        · simp [hm, hcw0]
        · simp [hm, Rat.zero_add]
  have hdiff0 : gEquiv (gAdd a1 (gScale (-1) a2)) [] := fun w => by
    rw [gCoeff_add, gCoeff_scale, h w, rat_neg_one_mul, rat_sub_self]; rfl
  have hab0 := hzero (gAdd a1 (gScale (-1) a2)).length _ (Nat.le_refl _) hdiff0
  apply Subtype.ext; funext i; funext j; funext k
  have h1 := congrArg (fun P : Poly3 => P.val i j k) hab0
  rw [abelMap_add] at h1
  change (abelMap a1).val i j k + (abelMap (gScale (-1) a2)).val i j k = 0 at h1
  rw [abelMap_scale, rat_neg_one_mul] at h1
  exact ab_eq_of_sub_eq_zero ratAbGrp h1

private theorem gHomog_add {d : Nat} {a b : GFree} (ha : gHomog d a) (hb : gHomog d b) :
    gHomog d (gAdd a b) := fun p hp => by
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact ha p hp1
  · exact hb p hp2

private theorem gHomog_scale {d : Nat} (r : Rat) {a : GFree} (ha : gHomog d a) :
    gHomog d (gScale r a) := fun p hp => by
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  exact ha q hq

private theorem gHomog_mul {d1 d2 : Nat} {a b : GFree} (ha : gHomog d1 a) (hb : gHomog d2 b) :
    gHomog (d1 + d2) (gMul a b) := fun p hp => by
  rcases List.mem_flatMap.mp hp with ⟨q, hq, hqm⟩
  rcases List.mem_map.mp hqm with ⟨r, hr, rfl⟩
  dsimp only
  rw [wordDeg_append, ha q hq, hb r hr]

private theorem swap_boundary (u v : List GGen) (hu : wordDeg u = 0) (hv : wordDeg v = 0)
    (g1 g2 : GGen) (hg1 : genDeg g1 = 0) (hg2 : genDeg g2 = 0) :
    ∃ b : GFree, gHomog 1 b ∧
      gEquiv (gAdd [(1, u ++ g1 :: g2 :: v)] [(-1, u ++ g2 :: g1 :: v)]) (ginzDiff b) := by
  have hstep : ∀ (gs : GGen) (r : Rat), genDeg gs = 1 →
      gEquiv (ginzDiffGen gs) (gScale r (gAdd [(1, [g1, g2])] [(-1, [g2, g1])])) →
      r ≠ 0 →
      ∃ b : GFree, gHomog 1 b ∧
        gEquiv (gAdd [(1, u ++ g1 :: g2 :: v)] [(-1, u ++ g2 :: g1 :: v)]) (ginzDiff b) := by
    intro gs r hgs hdiff hr
    let b := gScale r⁻¹ (gMul [(1, u)] (gMul [(1, [gs])] [(1, v)]))
    have hb1 : gHomog 1 b := by
      have h0u : gHomog 0 [(1, u)] := fun p hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; exact hu
      have h1s : gHomog 1 [(1, [gs])] := fun p hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; simp [wordDeg, hgs]
      have h0v : gHomog 0 [(1, v)] := fun p hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; exact hv
      exact gHomog_scale r⁻¹ (by simpa using gHomog_mul h0u (gHomog_mul h1s h0v))
    refine ⟨b, hb1, ?_⟩
    have hdu : ginzDiff [(1, u)] = [] := by
      have : ∀ x : List GGen, wordDeg x = 0 → ginzDiffWord x = [] := by
        intro x; induction x with
        | nil => intro _; rfl
        | cons y ys ih =>
          intro hdeg; simp only [wordDeg] at hdeg
          have hy : genDeg y = 0 := by omega
          have hys : wordDeg ys = 0 := by omega
          have hdy : ginzDiffGen y = [] := by cases y <;> simp [genDeg] at hy <;> rfl
          unfold ginzDiffWord; rw [hdy, ih hys]; rfl
      unfold ginzDiff; simp [this u hu, gScale]
    have hdv : ginzDiff [(1, v)] = [] := by
      have : ∀ x : List GGen, wordDeg x = 0 → ginzDiffWord x = [] := by
        intro x; induction x with
        | nil => intro _; rfl
        | cons y ys ih =>
          intro hdeg; simp only [wordDeg] at hdeg
          have hy : genDeg y = 0 := by omega
          have hys : wordDeg ys = 0 := by omega
          have hdy : ginzDiffGen y = [] := by cases y <;> simp [genDeg] at hy <;> rfl
          unfold ginzDiffWord; rw [hdy, ih hys]; rfl
      unfold ginzDiff; simp [this v hv, gScale]
    have h0u : gHomog 0 [(1, u)] := fun p hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; exact hu
    have h1s : gHomog 1 [(1, [gs])] := fun p hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; simp [wordDeg, hgs]
    intro w
    change gCoeff (gAdd [(1, u ++ g1 :: g2 :: v)] [(-1, u ++ g2 :: g1 :: v)]) w =
           gCoeff (ginzDiff (gScale r⁻¹ (gMul [(1, u)] (gMul [(1, [gs])] [(1, v)])))) w
    rw [(ginzDiff_scale _ _) w, gCoeff_scale,
        (ginzDiff_mul_homog 0 [(1, u)] _ h0u) w,
        gCoeff_add (gMul (ginzDiff [(1, u)]) _), hdu,
        (show gCoeff (gMul [] _) w = 0 from rfl), Rat.zero_add, gCoeff_scale,
        (show (if 0 % 2 = 0 then (1 : Rat) else -1) = 1 from rfl), Rat.one_mul,
        (gEquiv_mul_right [(1, u)] (ginzDiff_mul_homog 1 [(1, [gs])] [(1, v)] h1s)) w,
        gCoeff_mul_right_add, hdv,
        (show gCoeff (gMul [(1, u)] (gScale (if 1 % 2 = 0 then 1 else -1) (gMul [(1, [gs])] []))) w = 0 by
          rw [gCoeff_mul_right_scale]; simp [gMul, gCoeff, Rat.mul_zero]),
        Rat.add_zero]
    have hds : gEquiv (ginzDiff [(1, [gs])]) (gScale r (gAdd [(1, [g1, g2])] [(-1, [g2, g1])])) := by
      intro x
      change gCoeff (gAdd (gScale 1 (ginzDiffWord [gs])) []) x = _
      rw [gCoeff_add, gCoeff_nil, Rat.add_zero, gCoeff_scale, Rat.one_mul,
          ginzDiff_word_singleton gs x, hdiff x]
    have hsc : gEquiv (gMul (gScale r (gAdd [(1, [g1, g2])] [(-1, [g2, g1])])) [(1, v)])
        (gScale r (gMul (gAdd [(1, [g1, g2])] [(-1, [g2, g1])]) [(1, v)])) := fun x =>
      (gCoeff_mul_left_scale r _ _ x).trans (gCoeff_scale r _ x).symm
    rw [(gEquiv_mul_right [(1, u)] (gEquiv_mul_left [(1, v)] hds)) w,
        (gEquiv_mul_right [(1, u)] hsc) w, gCoeff_mul_right_scale, ← Rat.mul_assoc,
        Rat.inv_mul_cancel r hr, Rat.one_mul]
    unfold gMul gAdd
    simp only [List.flatMap, List.flatten, List.map, List.append_eq,
               List.cons_append, List.nil_append,
               Rat.one_mul, Rat.mul_one, gCoeff, Rat.add_zero]
  have hself : ∀ g : GGen, ∃ b : GFree, gHomog 1 b ∧
      gEquiv (gAdd [(1, u ++ g :: g :: v)] [(-1, u ++ g :: g :: v)]) (ginzDiff b) := fun g =>
    ⟨[], (fun _ h => nomatch h), fun w => by
      change (if u ++ g :: g :: v == w then (1 : Rat) else 0) +
             ((if u ++ g :: g :: v == w then (-1 : Rat) else 0) + 0) = 0
      rw [Rat.add_zero]
      by_cases h : (u ++ g :: g :: v == w) = true <;> simp [h, Rat.add_neg_cancel, Rat.zero_add]⟩
  have hneg1 : ∀ a b : GGen, gEquiv [(1, [a, b]), (-1, [b, a])]
      (gScale (-1) (gAdd [(1, [b, a])] [(-1, [a, b])])) := fun a b w => by
    change (if [a, b] == w then (1 : Rat) else 0) + ((if [b, a] == w then (-1 : Rat) else 0) + 0) =
           (if [b, a] == w then (-1 : Rat) * 1 else 0) + ((if [a, b] == w then (-1 : Rat) * (-1) else 0) + 0)
    rw [Rat.mul_one, Rat.neg_mul, Rat.one_mul, rat_neg_neg 1, Rat.add_zero, Rat.add_zero, Rat.add_comm]
  have hpos1 : ∀ a b : GGen, gEquiv [(1, [a, b]), (-1, [b, a])]
      (gScale 1 (gAdd [(1, [a, b])] [(-1, [b, a])])) := fun a b w => by
    change (if [a, b] == w then (1 : Rat) else 0) + ((if [b, a] == w then (-1 : Rat) else 0) + 0) =
           (if [a, b] == w then (1 : Rat) * 1 else 0) + ((if [b, a] == w then (1 : Rat) * (-1) else 0) + 0)
    rw [Rat.one_mul, Rat.one_mul]
  cases g1 <;> cases g2 <;> simp [genDeg] at hg1 hg2
  · exact hself .gx
  · exact hstep .gzs 1 rfl (hpos1 .gx .gy) (by decide)
  · exact hstep .gys (-1) rfl (hneg1 .gz .gx) (by decide)
  · exact hstep .gzs (-1) rfl (hneg1 .gx .gy) (by decide)
  · exact hself .gy
  · exact hstep .gxs 1 rfl (hpos1 .gy .gz) (by decide)
  · exact hstep .gys 1 rfl (hpos1 .gz .gx) (by decide)
  · exact hstep .gxs (-1) rfl (hneg1 .gy .gz) (by decide)
  · exact hself .gz

private theorem word_to_canon_boundary (w : List GGen) (hw : wordDeg w = 0) :
    ∃ b : GFree, gHomog 1 b ∧
      gEquiv (gAdd [(1, w)] [(-1, canonWord (countGen .gx w) (countGen .gy w) (countGen .gz w))])
             (ginzDiff b) := by
  -- Bubble-insert each head element `g` into canonical order `(a, b, c)`.
  have hpush_y : ∀ (a : Nat) (v : List GGen), wordDeg v = 0 →
      ∃ b : GFree, gHomog 1 b ∧
        gEquiv (gAdd [(1, GGen.gy :: (List.replicate a GGen.gx ++ v))]
                     [(-1, List.replicate a GGen.gx ++ GGen.gy :: v)]) (ginzDiff b) := by
    intro a
    induction a with
    | zero =>
      intro v _
      exact ⟨[], (fun _ h => nomatch h), fun u => by
        change (if GGen.gy :: v == u then (1 : Rat) else 0) +
               ((if GGen.gy :: v == u then (-1 : Rat) else 0) + 0) = 0
        rw [Rat.add_zero]
        by_cases h : (GGen.gy :: v == u) = true <;> simp [h, Rat.add_neg_cancel, Rat.zero_add]⟩
    | succ a ih =>
      intro v hv
      have hvx : wordDeg (List.replicate a GGen.gx ++ v) = 0 := by
        rw [wordDeg_append, wordDeg_replicate_zero .gx rfl a, hv]
      rcases swap_boundary [] (List.replicate a GGen.gx ++ v) rfl hvx .gy .gx rfl rfl with ⟨b1, hb1, h1⟩
      rcases ih v hv with ⟨b2, hb2, h2⟩
      have hxb2 : gHomog 1 (gMul [(1, [.gx])] b2) :=
        gHomog_mul (fun p hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; rfl) hb2
      refine ⟨gAdd b1 (gMul [(1, [.gx])] b2), gHomog_add hb1 hxb2, fun u => ?_⟩
      rw [(ginzDiff_add _ _) u, gCoeff_add (ginzDiff b1), ← h1 u]
      have h0x : gHomog 0 [(1, [.gx])] := fun p hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; rfl
      rw [(ginzDiff_mul_homog 0 [(1, [.gx])] b2 h0x) u, gCoeff_add (gMul (ginzDiff [(1, [.gx])]) b2)]
      have hdx : ginzDiff [(1, [.gx])] = [] := by
        unfold ginzDiff ginzDiffWord ginzDiffGen gMul gScale gAdd; rfl
      rw [hdx, (show gCoeff (gMul [] b2) u = 0 from rfl), Rat.zero_add, gCoeff_scale,
          (show (if 0 % 2 = 0 then (1 : Rat) else -1) = 1 from rfl), Rat.one_mul,
          ← (gEquiv_mul_right [(1, [.gx])] h2) u]
      unfold gAdd gMul
      simp only [List.flatMap, List.flatten, List.map, List.append, List.nil_append, List.replicate_succ,
                 List.cons_append, Rat.one_mul, gCoeff, Rat.add_zero]
      rw [Rat.add_assoc, ← Rat.add_assoc (if GGen.gx :: GGen.gy :: (List.replicate a GGen.gx ++ v) == u then (-1 : Rat) else 0)]
      have hcancel : (if GGen.gx :: GGen.gy :: (List.replicate a GGen.gx ++ v) == u then (-1 : Rat) else 0) +
          (if GGen.gx :: GGen.gy :: (List.replicate a GGen.gx ++ v) == u then (1 : Rat) else 0) = 0 := by
        by_cases hm : (GGen.gx :: GGen.gy :: (List.replicate a GGen.gx ++ v) == u) = true
        · simp [hm, Rat.neg_add_cancel]
        · simp [hm, Rat.zero_add]
      rw [hcancel, Rat.zero_add]
  have hpush_z : ∀ (u : List GGen) (v : List GGen), wordDeg u = 0 → wordDeg v = 0 →
      ∃ b : GFree, gHomog 1 b ∧
        gEquiv (gAdd [(1, GGen.gz :: (u ++ v))] [(-1, u ++ GGen.gz :: v)]) (ginzDiff b) := by
    intro u
    induction u with
    | nil =>
      intro v _ _
      exact ⟨[], (fun _ h => nomatch h), fun x => by
        change (if GGen.gz :: v == x then (1 : Rat) else 0) +
               ((if GGen.gz :: v == x then (-1 : Rat) else 0) + 0) = 0
        rw [Rat.add_zero]
        by_cases h : (GGen.gz :: v == x) = true <;> simp [h, Rat.add_neg_cancel, Rat.zero_add]⟩
    | cons h hs ih =>
      intro v hu hv
      simp only [wordDeg] at hu
      have hh : genDeg h = 0 := by omega
      have hhs : wordDeg hs = 0 := by omega
      have hhv : wordDeg (hs ++ v) = 0 := by rw [wordDeg_append, hhs, hv]
      rcases swap_boundary [] (hs ++ v) rfl hhv .gz h rfl hh with ⟨b1, hb1, h1⟩
      rcases ih v hhs hv with ⟨b2, hb2, h2⟩
      have hhb2 : gHomog 1 (gMul [(1, [h])] b2) :=
        gHomog_mul (fun p hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; simp [wordDeg, hh]) hb2
      refine ⟨gAdd b1 (gMul [(1, [h])] b2), gHomog_add hb1 hhb2, fun x => ?_⟩
      rw [(ginzDiff_add _ _) x, gCoeff_add (ginzDiff b1), ← h1 x]
      have h0h : gHomog 0 [(1, [h])] := fun p hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; simp [wordDeg, hh]
      rw [(ginzDiff_mul_homog 0 [(1, [h])] b2 h0h) x, gCoeff_add (gMul (ginzDiff [(1, [h])]) b2)]
      have hdh : ginzDiff [(1, [h])] = [] := by
        have hdg : ginzDiffGen h = [] := by cases h <;> simp [genDeg] at hh <;> rfl
        change gAdd (gScale 1 (ginzDiffWord [h])) [] = []
        rw [ginzDiffWord, hdg]
        simp [gMul, gScale, gAdd, List.flatMap, ginzDiffWord]
      rw [hdh, (show gCoeff (gMul [] b2) x = 0 from rfl), Rat.zero_add, gCoeff_scale,
          (show (if 0 % 2 = 0 then (1 : Rat) else -1) = 1 from rfl), Rat.one_mul,
          ← (gEquiv_mul_right [(1, [h])] h2) x]
      unfold gAdd gMul
      simp only [List.flatMap, List.flatten, List.map, List.append, List.nil_append,
                 List.cons_append, Rat.one_mul, gCoeff, Rat.add_zero]
      rw [Rat.add_assoc, ← Rat.add_assoc (if h :: GGen.gz :: (hs ++ v) == x then (-1 : Rat) else 0)]
      have hcancel : (if h :: GGen.gz :: (hs ++ v) == x then (-1 : Rat) else 0) +
          (if h :: GGen.gz :: (hs ++ v) == x then (1 : Rat) else 0) = 0 := by
        by_cases hm : (h :: GGen.gz :: (hs ++ v) == x) = true
        · simp [hm, Rat.neg_add_cancel]
        · simp [hm, Rat.zero_add]
      rw [hcancel, Rat.zero_add]
  induction w with
  | nil =>
    exact ⟨[], (fun _ h => nomatch h), fun u => by
      change (if [] == u then (1 : Rat) else 0) + ((if [] == u then (-1 : Rat) else 0) + 0) = 0
      rw [Rat.add_zero]
      by_cases h : ([] == u) = true <;> simp [h, Rat.add_neg_cancel, Rat.zero_add]⟩
  | cons g rest ih =>
    simp only [wordDeg] at hw
    have hg : genDeg g = 0 := by omega
    have hrest : wordDeg rest = 0 := by omega
    rcases ih hrest with ⟨b1, hb1, h1⟩
    let a := countGen .gx rest
    let b := countGen .gy rest
    let c := countGen .gz rest
    have h0g : gHomog 0 [(1, [g])] := fun p hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; simp [wordDeg, hg]
    have hgb1 : gHomog 1 (gMul [(1, [g])] b1) := gHomog_mul h0g hb1
    have hdg : ginzDiff [(1, [g])] = [] := by
      have hdgen : ginzDiffGen g = [] := by cases g <;> simp [genDeg] at hg <;> rfl
      change gAdd (gScale 1 (ginzDiffWord [g])) [] = []
      rw [ginzDiffWord, hdgen]
      simp [gMul, gScale, gAdd, List.flatMap, ginzDiffWord]
    have hlift : gEquiv (gAdd [(1, g :: rest)] [(-1, g :: canonWord a b c)])
        (ginzDiff (gMul [(1, [g])] b1)) := fun x => by
      rw [(ginzDiff_mul_homog 0 [(1, [g])] b1 h0g) x, gCoeff_add (gMul (ginzDiff [(1, [g])]) b1), hdg,
          (show gCoeff (gMul [] b1) x = 0 from rfl), Rat.zero_add, gCoeff_scale,
          (show (if 0 % 2 = 0 then (1 : Rat) else -1) = 1 from rfl), Rat.one_mul,
          ← (gEquiv_mul_right [(1, [g])] h1) x]
      unfold gAdd gMul
      simp only [List.flatMap, List.flatten, List.map, List.append_eq,
                 List.cons_append, List.nil_append,
                 Rat.one_mul, gCoeff, Rat.add_zero]
      rfl
    cases g with
    | gx =>
      have hcan : GGen.gx :: canonWord a b c = canonWord (countGen .gx (GGen.gx :: rest))
          (countGen .gy (GGen.gx :: rest)) (countGen .gz (GGen.gx :: rest)) := by
        have hx : countGen .gx (GGen.gx :: rest) = a + 1 := by simp [countGen, a]; omega
        have hy : countGen .gy (GGen.gx :: rest) = b := by simp [countGen, b]
        have hz : countGen .gz (GGen.gx :: rest) = c := by simp [countGen, c]
        rw [hx, hy, hz]; simp [canonWord, List.replicate_succ]
      rw [← hcan]
      exact ⟨gMul [(1, [.gx])] b1, hgb1, hlift⟩
    | gy =>
      have hvw : wordDeg (List.replicate b GGen.gy ++ List.replicate c GGen.gz) = 0 := by
        rw [wordDeg_append, wordDeg_replicate_zero .gy rfl b, wordDeg_replicate_zero .gz rfl c]
      rcases hpush_y a (List.replicate b GGen.gy ++ List.replicate c GGen.gz) hvw with ⟨b2, hb2, h2⟩
      have hcan : List.replicate a GGen.gx ++ GGen.gy :: (List.replicate b GGen.gy ++ List.replicate c GGen.gz) =
          canonWord (countGen .gx (GGen.gy :: rest)) (countGen .gy (GGen.gy :: rest))
            (countGen .gz (GGen.gy :: rest)) := by
        have hx : countGen .gx (GGen.gy :: rest) = a := by simp [countGen, a]
        have hy : countGen .gy (GGen.gy :: rest) = b + 1 := by simp [countGen, b]; omega
        have hz : countGen .gz (GGen.gy :: rest) = c := by simp [countGen, c]
        rw [hx, hy, hz]; simp [canonWord, List.replicate_succ, List.append_assoc]
      have hcan0 : GGen.gy :: canonWord a b c =
          GGen.gy :: (List.replicate a GGen.gx ++ (List.replicate b GGen.gy ++ List.replicate c GGen.gz)) := by
        simp [canonWord, List.append_assoc]
      refine ⟨gAdd (gMul [(1, [.gy])] b1) b2, gHomog_add hgb1 hb2, fun x => ?_⟩
      rw [(ginzDiff_add _ _) x, gCoeff_add (ginzDiff (gMul [(1, [.gy])] b1)), ← hlift x, ← h2 x, ← hcan, hcan0]
      simp only [gAdd, List.cons_append, List.nil_append, gCoeff, Rat.add_zero]
      rw [Rat.add_assoc, ← Rat.add_assoc (if GGen.gy :: (List.replicate a GGen.gx ++ (List.replicate b GGen.gy ++ List.replicate c GGen.gz)) == x then (-1 : Rat) else 0)]
      have hcancel : (if GGen.gy :: (List.replicate a GGen.gx ++ (List.replicate b GGen.gy ++ List.replicate c GGen.gz)) == x
                      then (-1 : Rat) else 0) +
          (if GGen.gy :: (List.replicate a GGen.gx ++ (List.replicate b GGen.gy ++ List.replicate c GGen.gz)) == x
           then (1 : Rat) else 0) = 0 := by
        by_cases hm : (GGen.gy :: (List.replicate a GGen.gx ++ (List.replicate b GGen.gy ++ List.replicate c GGen.gz)) == x) = true
        · simp [hm, Rat.neg_add_cancel]
        · simp [hm, Rat.zero_add]
      rw [hcancel, Rat.zero_add]
    | gz =>
      have huw : wordDeg (List.replicate a GGen.gx ++ List.replicate b GGen.gy) = 0 := by
        rw [wordDeg_append, wordDeg_replicate_zero .gx rfl a, wordDeg_replicate_zero .gy rfl b]
      have hvw : wordDeg (List.replicate c GGen.gz) = 0 := wordDeg_replicate_zero .gz rfl c
      rcases hpush_z (List.replicate a GGen.gx ++ List.replicate b GGen.gy) (List.replicate c GGen.gz) huw hvw with
        ⟨b2, hb2, h2⟩
      have hcan : (List.replicate a GGen.gx ++ List.replicate b GGen.gy) ++ GGen.gz :: List.replicate c GGen.gz =
          canonWord (countGen .gx (GGen.gz :: rest)) (countGen .gy (GGen.gz :: rest))
            (countGen .gz (GGen.gz :: rest)) := by
        have hx : countGen .gx (GGen.gz :: rest) = a := by simp [countGen, a]
        have hy : countGen .gy (GGen.gz :: rest) = b := by simp [countGen, b]
        have hz : countGen .gz (GGen.gz :: rest) = c + 1 := by simp [countGen, c]; omega
        rw [hx, hy, hz]; simp [canonWord, List.replicate_succ]
      refine ⟨gAdd (gMul [(1, [.gz])] b1) b2, gHomog_add hgb1 hb2, fun x => ?_⟩
      rw [(ginzDiff_add _ _) x, gCoeff_add (ginzDiff (gMul [(1, [.gz])] b1)), ← hlift x, ← h2 x, ← hcan]
      simp only [canonWord, gAdd, List.cons_append, List.nil_append, gCoeff, Rat.add_zero]
      rw [Rat.add_assoc, ← Rat.add_assoc (if GGen.gz :: (List.replicate a GGen.gx ++ List.replicate b GGen.gy ++ List.replicate c GGen.gz) == x then (-1 : Rat) else 0)]
      have hcancel : (if GGen.gz :: (List.replicate a GGen.gx ++ List.replicate b GGen.gy ++ List.replicate c GGen.gz) == x
                      then (-1 : Rat) else 0) +
          (if GGen.gz :: (List.replicate a GGen.gx ++ List.replicate b GGen.gy ++ List.replicate c GGen.gz) == x
           then (1 : Rat) else 0) = 0 := by
        by_cases hm : (GGen.gz :: (List.replicate a GGen.gx ++ List.replicate b GGen.gy ++ List.replicate c GGen.gz) == x) = true
        · rw [if_pos hm, if_pos hm, Rat.neg_add_cancel]
        · rw [if_neg hm, if_neg hm, Rat.zero_add]
      rw [hcancel, Rat.zero_add]
    | gxs => simp [genDeg] at hg
    | gys => simp [genDeg] at hg
    | gzs => simp [genDeg] at hg
    | gt => simp [genDeg] at hg

private theorem ginz_H0_kernel (a : GFree) (ha : gHomog 0 a) :
    abelMap a = pZero ↔ ∃ b : GFree, gHomog 1 b ∧ gEquiv a (ginzDiff b) := by
  constructor
  · intro hab
    -- First show `a` is homologous to its canonicalized form `canonize a`
    let canonize : GFree → GFree := fun l =>
      l.map (fun p => (p.1, canonWord (countGen .gx p.2) (countGen .gy p.2) (countGen .gz p.2)))
    have hcanon_hom : ∀ l : GFree, gHomog 0 l →
        ∃ b : GFree, gHomog 1 b ∧ gEquiv (gAdd l (gScale (-1) (canonize l))) (ginzDiff b) := by
      intro l
      induction l with
      | nil =>
        intro _
        exact ⟨[], (fun _ h => nomatch h), fun _ => rfl⟩
      | cons p rest ih =>
        rcases p with ⟨r, w⟩
        intro hl
        have hw : wordDeg w = 0 := hl (r, w) (List.Mem.head _)
        have hrest : gHomog 0 rest := fun q hq => hl q (List.Mem.tail _ hq)
        rcases word_to_canon_boundary w hw with ⟨bw, hbw, hbw_eq⟩
        rcases ih hrest with ⟨br, hbr, hbr_eq⟩
        refine ⟨gAdd (gScale r bw) br, gHomog_add (gHomog_scale r hbw) hbr, fun u => ?_⟩
        rw [(ginzDiff_add _ _) u, gCoeff_add (ginzDiff (gScale r bw)), (ginzDiff_scale r bw) u, gCoeff_scale,
            ← hbw_eq u, ← hbr_eq u]
        rw [gCoeff_add, gCoeff_add, gCoeff_add, gCoeff_scale, gCoeff_scale]
        change ((if w == u then r else 0) + gCoeff rest u) +
               (-1 : Rat) * ((if canonWord (countGen .gx w) (countGen .gy w) (countGen .gz w) == u then r else 0) +
                 gCoeff (canonize rest) u) =
               r * (((if w == u then (1 : Rat) else 0) + 0) +
                    ((if canonWord (countGen .gx w) (countGen .gy w) (countGen .gz w) == u then (-1 : Rat) else 0) + 0)) +
               (gCoeff rest u + (-1 : Rat) * gCoeff (canonize rest) u)
        rw [Rat.add_zero, Rat.add_zero, Rat.mul_add, Rat.mul_add, rat_add4]
        congr 1; congr 1
        · by_cases h1 : (w == u) = true
          · simp [h1, Rat.mul_one]
          · simp [h1, Rat.mul_zero]
        · by_cases h2 : (canonWord (countGen .gx w) (countGen .gy w) (countGen .gz w) == u) = true
          · simp [h2, Rat.neg_mul, Rat.mul_neg, Rat.one_mul, Rat.mul_one]
          · simp [h2, Rat.mul_zero]
    rcases hcanon_hom a ha with ⟨b, hb, hbeq⟩
    -- Now show `gEquiv (canonize a) []` since `abelMap a = pZero`!
    have hcan_zero : gEquiv (canonize a) [] := by
      intro u
      have hcoeff_abel : ∀ l : GFree,
          gCoeff (canonize l) u =
            if u = canonWord (countGen .gx u) (countGen .gy u) (countGen .gz u) then
              (abelMap l).val (countGen .gx u) (countGen .gy u) (countGen .gz u)
            else 0 := by
        intro l
        induction l with
        | nil =>
          by_cases hu : u = canonWord (countGen .gx u) (countGen .gy u) (countGen .gz u)
          · rw [if_pos hu]; rfl
          · rw [if_neg hu]; rfl
        | cons p rest ih =>
          rcases p with ⟨r, w⟩
          change (if canonWord (countGen .gx w) (countGen .gy w) (countGen .gz w) == u then r else 0) +
                 gCoeff (canonize rest) u = _
          rw [ih]
          by_cases hu : u = canonWord (countGen .gx u) (countGen .gy u) (countGen .gz u)
          · rw [if_pos hu, if_pos hu]
            have hiff : (canonWord (countGen .gx w) (countGen .gy w) (countGen .gz w) == u) = true ↔
                (countGen .gx u = countGen .gx w ∧ countGen .gy u = countGen .gy w ∧ countGen .gz u = countGen .gz w) := by
              constructor
              · intro heq
                have h1 := eq_of_beq heq
                have hx := congrArg (countGen .gx) h1
                have hy := congrArg (countGen .gy) h1
                have hz := congrArg (countGen .gz) h1
                rw [(countGen_canon _ _ _).1] at hx
                rw [(countGen_canon _ _ _).2.1] at hy
                rw [(countGen_canon _ _ _).2.2] at hz
                exact ⟨hx.symm, hy.symm, hz.symm⟩
              · rintro ⟨hx, hy, hz⟩
                rw [beq_iff_eq, ← hx, ← hy, ← hz]
                exact hu.symm
            change _ = (if countGen .gx u = countGen .gx w ∧ countGen .gy u = countGen .gy w ∧
                           countGen .gz u = countGen .gz w then r else 0) + _
            by_cases hm : countGen .gx u = countGen .gx w ∧ countGen .gy u = countGen .gy w ∧
                          countGen .gz u = countGen .gz w
            · simp [hm, hiff.mpr hm]
            · have hne : (canonWord (countGen .gx w) (countGen .gy w) (countGen .gz w) == u) = false := by
                cases hc : (canonWord (countGen .gx w) (countGen .gy w) (countGen .gz w) == u)
                · rfl
                · exact absurd (hiff.mp hc) hm
              simp [hm, hne]
          · rw [if_neg hu, if_neg hu]
            have hne : (canonWord (countGen .gx w) (countGen .gy w) (countGen .gz w) == u) = false := by
              apply beq_false_of_ne
              intro h1
              have hx := congrArg (countGen .gx) h1
              have hy := congrArg (countGen .gy) h1
              have hz := congrArg (countGen .gz) h1
              rw [(countGen_canon _ _ _).1] at hx
              rw [(countGen_canon _ _ _).2.1] at hy
              rw [(countGen_canon _ _ _).2.2] at hz
              rw [hx, hy, hz] at h1
              exact hu h1.symm
            simp [hne, Rat.zero_add]
      rw [hcoeff_abel a, hab]
      by_cases hu : u = canonWord (countGen .gx u) (countGen .gy u) (countGen .gz u)
      · rw [if_pos hu]; rfl
      · rw [if_neg hu]; rfl
    refine ⟨b, hb, fun u => ?_⟩
    have h1 := hbeq u
    rw [gCoeff_add, gCoeff_scale, hcan_zero u, gCoeff_nil, Rat.mul_zero, Rat.add_zero] at h1
    exact h1
  · rintro ⟨b, hb, hbeq⟩
    rw [abelMap_congr hbeq, abelMap_ginzDiff_zero b hb]

/-! ## Section 4: Euler Contracting Homotopy & Resolution for `deRhamMixed` and `a1GinzMixed` -/

private def pMulX (f : Poly3) : Poly3 :=
  ⟨fun a b c => match (generalizing := false) a with | 0 => 0 | a' + 1 => f.val a' b c, by
    rcases f.property with ⟨N, hN⟩
    exact ⟨N + 1, fun a b c h => by
      cases a with
      | zero => rfl
      | succ a' =>
        dsimp only
        have h1 : N < a' + b + c := by omega
        exact hN a' b c h1⟩⟩

private def pMulY (f : Poly3) : Poly3 :=
  ⟨fun a b c => match (generalizing := false) b with | 0 => 0 | b' + 1 => f.val a b' c, by
    rcases f.property with ⟨N, hN⟩
    exact ⟨N + 1, fun a b c h => by
      cases b with
      | zero => rfl
      | succ b' =>
        dsimp only
        have h1 : N < a + b' + c := by omega
        exact hN a b' c h1⟩⟩

private def pMulZ (f : Poly3) : Poly3 :=
  ⟨fun a b c => match (generalizing := false) c with | 0 => 0 | c' + 1 => f.val a b c', by
    rcases f.property with ⟨N, hN⟩
    exact ⟨N + 1, fun a b c h => by
      cases c with
      | zero => rfl
      | succ c' =>
        dsimp only
        have h1 : N < a + b + c' := by omega
        exact hN a b c' h1⟩⟩

private def pEulerDiv (w : Nat) (f : Poly3) : Poly3 :=
  ⟨fun a b c => if a + b + c + w = 0 then 0 else (((a + b + c + w : Nat) : Rat))⁻¹ * f.val a b c, by
    rcases f.property with ⟨N, hN⟩
    exact ⟨N, fun a b c h => by
      dsimp only
      by_cases hz : a + b + c + w = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte, hN a b c h, Rat.mul_zero]⟩⟩

private theorem rat_nat_ne_zero {n : Nat} (hn : n ≠ 0) : ((n : Nat) : Rat) ≠ 0 := by
  intro h
  have h1 : (n : Int) = 0 := by
    have hnum := congrArg Rat.num h
    exact hnum
  have h2 : n = 0 := Int.ofNat.inj h1
  exact hn h2

private theorem rat_nat_add (m n : Nat) : ((m + n : Nat) : Rat) = ((m : Nat) : Rat) + ((n : Nat) : Rat) := by
  change Rat.ofInt (Int.ofNat (m + n)) = Rat.ofInt (Int.ofNat m) + Rat.ofInt (Int.ofNat n)
  rw [Rat.add_def]
  simp [Rat.ofInt, Rat.normalize, Int.natCast_add]

private theorem pMulX_add (f g : Poly3) : pMulX (pAdd f g) = pAdd (pMulX f) (pMulX g) := by
  apply Subtype.ext; funext a; funext b; funext c
  cases a with
  | zero => exact (Rat.zero_add 0).symm
  | succ _ => rfl

private theorem pMulY_add (f g : Poly3) : pMulY (pAdd f g) = pAdd (pMulY f) (pMulY g) := by
  apply Subtype.ext; funext a; funext b; funext c
  cases b with
  | zero => exact (Rat.zero_add 0).symm
  | succ _ => rfl

private theorem pMulZ_add (f g : Poly3) : pMulZ (pAdd f g) = pAdd (pMulZ f) (pMulZ g) := by
  apply Subtype.ext; funext a; funext b; funext c
  cases c with
  | zero => exact (Rat.zero_add 0).symm
  | succ _ => rfl

private theorem pEulerDiv_add (w : Nat) (f g : Poly3) :
    pEulerDiv w (pAdd f g) = pAdd (pEulerDiv w f) (pEulerDiv w g) := by
  apply Subtype.ext; funext a; funext b; funext c
  change (if a + b + c + w = 0 then 0 else (((a + b + c + w : Nat) : Rat))⁻¹ * (f.val a b c + g.val a b c)) =
         (if a + b + c + w = 0 then 0 else (((a + b + c + w : Nat) : Rat))⁻¹ * f.val a b c) +
         (if a + b + c + w = 0 then 0 else (((a + b + c + w : Nat) : Rat))⁻¹ * g.val a b c)
  by_cases hz : a + b + c + w = 0
  · simp only [hz, ↓reduceIte]; exact (Rat.zero_add 0).symm
  · simp only [hz, ↓reduceIte]; exact Rat.mul_add _ _ _

private theorem pSub_add_dist (p1 p2 q1 q2 : Poly3) :
    pSub (pAdd p1 p2) (pAdd q1 q2) = pAdd (pSub p1 q1) (pSub p2 q2) := by
  apply Subtype.ext; funext a; funext b; funext c
  change (p1.val a b c + p2.val a b c) + -(q1.val a b c + q2.val a b c) =
         (p1.val a b c + -q1.val a b c) + (p2.val a b c + -q2.val a b c)
  rw [rat_neg_add]
  exact rat_add4 _ _ _ _

private def eulerH0 (ω : Poly3 × Poly3 × Poly3) : { f : Poly3 // f.val 0 0 0 = 0 } :=
  ⟨pEulerDiv 0 (pAdd (pAdd (pMulX ω.1) (pMulY ω.2.1)) (pMulZ ω.2.2)), rfl⟩

private def eulerH1 (η : Poly3 × Poly3 × Poly3) : Poly3 × Poly3 × Poly3 :=
  (pEulerDiv 1 (pSub (pMulZ η.2.1) (pMulY η.2.2)),
   pEulerDiv 1 (pSub (pMulX η.2.2) (pMulZ η.1)),
   pEulerDiv 1 (pSub (pMulY η.1) (pMulX η.2.1)))

private def eulerH2 (F : Poly3) : Poly3 × Poly3 × Poly3 :=
  (pEulerDiv 2 (pMulX F), pEulerDiv 2 (pMulY F), pEulerDiv 2 (pMulZ F))

private theorem euler_d0_h0_h1_d1 (ω : Poly3 × Poly3 × Poly3) :
    poly3TripleAbGrp.add (drD0 (eulerH0 ω).val) (eulerH1 (drD1 ω)) = ω := by
  rcases ω with ⟨P, Q, R⟩
  -- Helper: compute each coordinate at `(a, b, c)`
  have hx : ∀ a b c : Nat,
      (pDx (eulerH0 (P, Q, R)).val).val a b c +
      (pEulerDiv 1 (pSub (pMulZ (pSub (pDz P) (pDx R))) (pMulY (pSub (pDx Q) (pDy P))))).val a b c =
      P.val a b c := by
    intro a b c
    change ((a + 1 : Nat) : Rat) *
             (if (a + 1) + b + c + 0 = 0 then 0 else (((a + 1) + b + c + 0 : Nat) : Rat)⁻¹ *
               ((P.val a b c + (match (generalizing := false) b with | 0 => 0 | b' + 1 => Q.val (a + 1) b' c)) +
                (match (generalizing := false) c with | 0 => 0 | c' + 1 => R.val (a + 1) b c'))) +
           (if a + b + c + 1 = 0 then 0 else ((a + b + c + 1 : Nat) : Rat)⁻¹ *
             ((match (generalizing := false) c with | 0 => 0 | c' + 1 => ((c' + 1 : Nat) : Rat) * P.val a b (c' + 1) +
                                                 -(((a + 1 : Nat) : Rat) * R.val (a + 1) b c')) +
              -(match (generalizing := false) b with | 0 => 0 | b' + 1 => ((a + 1 : Nat) : Rat) * Q.val (a + 1) b' c +
                                                  -(((b' + 1 : Nat) : Rat) * P.val a (b' + 1) c)))) =
           P.val a b c
    have hne : a + b + c + 1 ≠ 0 := by omega
    have heq_w : (a + 1) + b + c + 0 = a + b + c + 1 := by omega
    simp only [hne, ↓reduceIte, heq_w]
    rw [← Rat.mul_assoc, Rat.mul_comm ((a + 1 : Nat) : Rat), Rat.mul_assoc, ← Rat.mul_add]
    have hnum : ((a + 1 : Nat) : Rat) *
          ((P.val a b c + (match (generalizing := false) b with | 0 => 0 | b' + 1 => Q.val (a + 1) b' c)) +
           (match (generalizing := false) c with | 0 => 0 | c' + 1 => R.val (a + 1) b c')) +
        ((match (generalizing := false) c with | 0 => 0 | c' + 1 => ((c' + 1 : Nat) : Rat) * P.val a b (c' + 1) +
                                            -(((a + 1 : Nat) : Rat) * R.val (a + 1) b c')) +
         -(match (generalizing := false) b with | 0 => 0 | b' + 1 => ((a + 1 : Nat) : Rat) * Q.val (a + 1) b' c +
                                             -(((b' + 1 : Nat) : Rat) * P.val a (b' + 1) c))) =
        ((a + b + c + 1 : Nat) : Rat) * P.val a b c := by
      have hb_term : ((a + 1 : Nat) : Rat) * (match (generalizing := false) b with | 0 => 0 | b' + 1 => Q.val (a + 1) b' c) +
          -(match (generalizing := false) b with | 0 => 0 | b' + 1 => ((a + 1 : Nat) : Rat) * Q.val (a + 1) b' c +
                                              -(((b' + 1 : Nat) : Rat) * P.val a (b' + 1) c)) =
          ((b : Nat) : Rat) * P.val a b c := by
        cases b with
        | zero => simp [Rat.mul_zero, Rat.zero_mul, Rat.zero_add, Rat.neg_zero]
        | succ b' =>
          rw [rat_neg_add, rat_neg_neg, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      have hc_term : ((a + 1 : Nat) : Rat) * (match (generalizing := false) c with | 0 => 0 | c' + 1 => R.val (a + 1) b c') +
          (match (generalizing := false) c with | 0 => 0 | c' + 1 => ((c' + 1 : Nat) : Rat) * P.val a b (c' + 1) +
                                             -(((a + 1 : Nat) : Rat) * R.val (a + 1) b c')) =
          ((c : Nat) : Rat) * P.val a b c := by
        cases c with
        | zero => simp [Rat.mul_zero, Rat.zero_mul, Rat.zero_add]
        | succ c' =>
          dsimp only
          rw [Rat.add_comm (((c' + 1 : Nat) : Rat) * P.val a b (c' + 1)), ← Rat.add_assoc,
              Rat.add_neg_cancel, Rat.zero_add]
      rw [Rat.mul_add, Rat.mul_add]
      calc (((a + 1 : Nat) : Rat) * P.val a b c +
            ((a + 1 : Nat) : Rat) * (match (generalizing := false) b with | 0 => 0 | b' + 1 => Q.val (a + 1) b' c) +
            ((a + 1 : Nat) : Rat) * (match (generalizing := false) c with | 0 => 0 | c' + 1 => R.val (a + 1) b c')) +
           ((match (generalizing := false) c with | 0 => 0 | c' + 1 => ((c' + 1 : Nat) : Rat) * P.val a b (c' + 1) +
                                               -(((a + 1 : Nat) : Rat) * R.val (a + 1) b c')) +
            -(match (generalizing := false) b with | 0 => 0 | b' + 1 => ((a + 1 : Nat) : Rat) * Q.val (a + 1) b' c +
                                                -(((b' + 1 : Nat) : Rat) * P.val a (b' + 1) c)))
          = (((a + 1 : Nat) : Rat) * P.val a b c +
             (((a + 1 : Nat) : Rat) * (match (generalizing := false) b with | 0 => 0 | b' + 1 => Q.val (a + 1) b' c) +
              -(match (generalizing := false) b with | 0 => 0 | b' + 1 => ((a + 1 : Nat) : Rat) * Q.val (a + 1) b' c +
                                                  -(((b' + 1 : Nat) : Rat) * P.val a (b' + 1) c)))) +
            (((a + 1 : Nat) : Rat) * (match (generalizing := false) c with | 0 => 0 | c' + 1 => R.val (a + 1) b c') +
             (match (generalizing := false) c with | 0 => 0 | c' + 1 => ((c' + 1 : Nat) : Rat) * P.val a b (c' + 1) +
                                                -(((a + 1 : Nat) : Rat) * R.val (a + 1) b c'))) := by
              rw [Rat.add_comm (match (generalizing := false) c with | 0 => 0 | c' + 1 => _)]
              rw [rat_add4, Rat.add_assoc (((a + 1 : Nat) : Rat) * P.val a b c)]
        _ = (((a + 1 : Nat) : Rat) * P.val a b c + ((b : Nat) : Rat) * P.val a b c) +
            ((c : Nat) : Rat) * P.val a b c := by rw [hb_term, hc_term]
        _ = (((a + 1 : Nat) : Rat) + ((b : Nat) : Rat) + ((c : Nat) : Rat)) * P.val a b c := by
              rw [← Rat.add_mul, ← Rat.add_mul]
        _ = ((a + b + c + 1 : Nat) : Rat) * P.val a b c := by
              have hsum : (a + 1) + b + c = a + b + c + 1 := by omega
              rw [← rat_nat_add, ← rat_nat_add, hsum]
    rw [hnum, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_nat_ne_zero hne), Rat.one_mul]
  have hy : ∀ a b c : Nat,
      (pDy (eulerH0 (P, Q, R)).val).val a b c +
      (pEulerDiv 1 (pSub (pMulX (pSub (pDx Q) (pDy P))) (pMulZ (pSub (pDy R) (pDz Q))))).val a b c =
      Q.val a b c := by
    intro a b c
    change ((b + 1 : Nat) : Rat) *
             (if a + (b + 1) + c + 0 = 0 then 0 else ((a + (b + 1) + c + 0 : Nat) : Rat)⁻¹ *
               (((match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' (b + 1) c) + Q.val a b c) +
                (match (generalizing := false) c with | 0 => 0 | c' + 1 => R.val a (b + 1) c'))) +
           (if a + b + c + 1 = 0 then 0 else ((a + b + c + 1 : Nat) : Rat)⁻¹ *
             ((match (generalizing := false) a with | 0 => 0 | a' + 1 => ((a' + 1 : Nat) : Rat) * Q.val (a' + 1) b c +
                                                 -(((b + 1 : Nat) : Rat) * P.val a' (b + 1) c)) +
              -(match (generalizing := false) c with | 0 => 0 | c' + 1 => ((b + 1 : Nat) : Rat) * R.val a (b + 1) c' +
                                                  -(((c' + 1 : Nat) : Rat) * Q.val a b (c' + 1))))) =
           Q.val a b c
    have hne : a + b + c + 1 ≠ 0 := by omega
    have heq_w : a + (b + 1) + c + 0 = a + b + c + 1 := by omega
    simp only [hne, ↓reduceIte, heq_w]
    rw [← Rat.mul_assoc, Rat.mul_comm ((b + 1 : Nat) : Rat), Rat.mul_assoc, ← Rat.mul_add]
    have hnum : ((b + 1 : Nat) : Rat) *
          (((match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' (b + 1) c) + Q.val a b c) +
           (match (generalizing := false) c with | 0 => 0 | c' + 1 => R.val a (b + 1) c')) +
        ((match (generalizing := false) a with | 0 => 0 | a' + 1 => ((a' + 1 : Nat) : Rat) * Q.val (a' + 1) b c +
                                            -(((b + 1 : Nat) : Rat) * P.val a' (b + 1) c)) +
         -(match (generalizing := false) c with | 0 => 0 | c' + 1 => ((b + 1 : Nat) : Rat) * R.val a (b + 1) c' +
                                             -(((c' + 1 : Nat) : Rat) * Q.val a b (c' + 1)))) =
        ((a + b + c + 1 : Nat) : Rat) * Q.val a b c := by
      have ha_term : ((b + 1 : Nat) : Rat) * (match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' (b + 1) c) +
          (match (generalizing := false) a with | 0 => 0 | a' + 1 => ((a' + 1 : Nat) : Rat) * Q.val (a' + 1) b c +
                                             -(((b + 1 : Nat) : Rat) * P.val a' (b + 1) c)) =
          ((a : Nat) : Rat) * Q.val a b c := by
        cases a with
        | zero => simp [Rat.mul_zero, Rat.zero_mul, Rat.zero_add]
        | succ a' =>
          dsimp only
          rw [Rat.add_comm (((a' + 1 : Nat) : Rat) * Q.val (a' + 1) b c), ← Rat.add_assoc,
              Rat.add_neg_cancel, Rat.zero_add]
      have hc_term : ((b + 1 : Nat) : Rat) * (match (generalizing := false) c with | 0 => 0 | c' + 1 => R.val a (b + 1) c') +
          -(match (generalizing := false) c with | 0 => 0 | c' + 1 => ((b + 1 : Nat) : Rat) * R.val a (b + 1) c' +
                                              -(((c' + 1 : Nat) : Rat) * Q.val a b (c' + 1))) =
          ((c : Nat) : Rat) * Q.val a b c := by
        cases c with
        | zero => simp [Rat.mul_zero, Rat.zero_mul, Rat.zero_add, Rat.neg_zero]
        | succ c' =>
          rw [rat_neg_add, rat_neg_neg, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [Rat.mul_add, Rat.mul_add]
      calc (((b + 1 : Nat) : Rat) * (match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' (b + 1) c) +
            ((b + 1 : Nat) : Rat) * Q.val a b c +
            ((b + 1 : Nat) : Rat) * (match (generalizing := false) c with | 0 => 0 | c' + 1 => R.val a (b + 1) c')) +
           ((match (generalizing := false) a with | 0 => 0 | a' + 1 => ((a' + 1 : Nat) : Rat) * Q.val (a' + 1) b c +
                                               -(((b + 1 : Nat) : Rat) * P.val a' (b + 1) c)) +
            -(match (generalizing := false) c with | 0 => 0 | c' + 1 => ((b + 1 : Nat) : Rat) * R.val a (b + 1) c' +
                                                -(((c' + 1 : Nat) : Rat) * Q.val a b (c' + 1))))
          = (((b + 1 : Nat) : Rat) * Q.val a b c +
             (((b + 1 : Nat) : Rat) * (match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' (b + 1) c) +
              (match (generalizing := false) a with | 0 => 0 | a' + 1 => ((a' + 1 : Nat) : Rat) * Q.val (a' + 1) b c +
                                                 -(((b + 1 : Nat) : Rat) * P.val a' (b + 1) c)))) +
            (((b + 1 : Nat) : Rat) * (match (generalizing := false) c with | 0 => 0 | c' + 1 => R.val a (b + 1) c') +
             -(match (generalizing := false) c with | 0 => 0 | c' + 1 => ((b + 1 : Nat) : Rat) * R.val a (b + 1) c' +
                                                 -(((c' + 1 : Nat) : Rat) * Q.val a b (c' + 1)))) := by
              rw [Rat.add_comm (((b + 1 : Nat) : Rat) * (match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' (b + 1) c)),
                  rat_add4, Rat.add_assoc (((b + 1 : Nat) : Rat) * Q.val a b c)]
        _ = (((b + 1 : Nat) : Rat) * Q.val a b c + ((a : Nat) : Rat) * Q.val a b c) +
            ((c : Nat) : Rat) * Q.val a b c := by rw [ha_term, hc_term]
        _ = (((b + 1 : Nat) : Rat) + ((a : Nat) : Rat) + ((c : Nat) : Rat)) * Q.val a b c := by
              rw [← Rat.add_mul, ← Rat.add_mul]
        _ = ((a + b + c + 1 : Nat) : Rat) * Q.val a b c := by
              have hsum : (b + 1) + a + c = a + b + c + 1 := by omega
              rw [← rat_nat_add, ← rat_nat_add, hsum]
    rw [hnum, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_nat_ne_zero hne), Rat.one_mul]
  have hz : ∀ a b c : Nat,
      (pDz (eulerH0 (P, Q, R)).val).val a b c +
      (pEulerDiv 1 (pSub (pMulY (pSub (pDy R) (pDz Q))) (pMulX (pSub (pDz P) (pDx R))))).val a b c =
      R.val a b c := by
    intro a b c
    change ((c + 1 : Nat) : Rat) *
             (if a + b + (c + 1) + 0 = 0 then 0 else ((a + b + (c + 1) + 0 : Nat) : Rat)⁻¹ *
               (((match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' b (c + 1)) +
                 (match (generalizing := false) b with | 0 => 0 | b' + 1 => Q.val a b' (c + 1))) + R.val a b c)) +
           (if a + b + c + 1 = 0 then 0 else ((a + b + c + 1 : Nat) : Rat)⁻¹ *
             ((match (generalizing := false) b with | 0 => 0 | b' + 1 => ((b' + 1 : Nat) : Rat) * R.val a (b' + 1) c +
                                                 -(((c + 1 : Nat) : Rat) * Q.val a b' (c + 1))) +
              -(match (generalizing := false) a with | 0 => 0 | a' + 1 => ((c + 1 : Nat) : Rat) * P.val a' b (c + 1) +
                                                  -(((a' + 1 : Nat) : Rat) * R.val (a' + 1) b c)))) =
           R.val a b c
    have hne : a + b + c + 1 ≠ 0 := by omega
    have heq_w : a + b + (c + 1) + 0 = a + b + c + 1 := by omega
    simp only [hne, ↓reduceIte, heq_w]
    rw [← Rat.mul_assoc, Rat.mul_comm ((c + 1 : Nat) : Rat), Rat.mul_assoc, ← Rat.mul_add]
    have hnum : ((c + 1 : Nat) : Rat) *
          (((match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' b (c + 1)) +
            (match (generalizing := false) b with | 0 => 0 | b' + 1 => Q.val a b' (c + 1))) + R.val a b c) +
        ((match (generalizing := false) b with | 0 => 0 | b' + 1 => ((b' + 1 : Nat) : Rat) * R.val a (b' + 1) c +
                                            -(((c + 1 : Nat) : Rat) * Q.val a b' (c + 1))) +
         -(match (generalizing := false) a with | 0 => 0 | a' + 1 => ((c + 1 : Nat) : Rat) * P.val a' b (c + 1) +
                                             -(((a' + 1 : Nat) : Rat) * R.val (a' + 1) b c))) =
        ((a + b + c + 1 : Nat) : Rat) * R.val a b c := by
      have ha_term : ((c + 1 : Nat) : Rat) * (match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' b (c + 1)) +
          -(match (generalizing := false) a with | 0 => 0 | a' + 1 => ((c + 1 : Nat) : Rat) * P.val a' b (c + 1) +
                                              -(((a' + 1 : Nat) : Rat) * R.val (a' + 1) b c)) =
          ((a : Nat) : Rat) * R.val a b c := by
        cases a with
        | zero => simp [Rat.mul_zero, Rat.zero_mul, Rat.zero_add, Rat.neg_zero]
        | succ a' =>
          rw [rat_neg_add, rat_neg_neg, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      have hb_term : ((c + 1 : Nat) : Rat) * (match (generalizing := false) b with | 0 => 0 | b' + 1 => Q.val a b' (c + 1)) +
          (match (generalizing := false) b with | 0 => 0 | b' + 1 => ((b' + 1 : Nat) : Rat) * R.val a (b' + 1) c +
                                             -(((c + 1 : Nat) : Rat) * Q.val a b' (c + 1))) =
          ((b : Nat) : Rat) * R.val a b c := by
        cases b with
        | zero => simp [Rat.mul_zero, Rat.zero_mul, Rat.zero_add]
        | succ b' =>
          dsimp only
          rw [Rat.add_comm (((b' + 1 : Nat) : Rat) * R.val a (b' + 1) c), ← Rat.add_assoc,
              Rat.add_neg_cancel, Rat.zero_add]
      rw [Rat.mul_add, Rat.mul_add]
      calc (((c + 1 : Nat) : Rat) * (match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' b (c + 1)) +
            ((c + 1 : Nat) : Rat) * (match (generalizing := false) b with | 0 => 0 | b' + 1 => Q.val a b' (c + 1)) +
            ((c + 1 : Nat) : Rat) * R.val a b c) +
           ((match (generalizing := false) b with | 0 => 0 | b' + 1 => ((b' + 1 : Nat) : Rat) * R.val a (b' + 1) c +
                                               -(((c + 1 : Nat) : Rat) * Q.val a b' (c + 1))) +
            -(match (generalizing := false) a with | 0 => 0 | a' + 1 => ((c + 1 : Nat) : Rat) * P.val a' b (c + 1) +
                                                -(((a' + 1 : Nat) : Rat) * R.val (a' + 1) b c)))
          = ((((c + 1 : Nat) : Rat) * (match (generalizing := false) a with | 0 => 0 | a' + 1 => P.val a' b (c + 1)) +
              -(match (generalizing := false) a with | 0 => 0 | a' + 1 => ((c + 1 : Nat) : Rat) * P.val a' b (c + 1) +
                                                  -(((a' + 1 : Nat) : Rat) * R.val (a' + 1) b c))) +
             (((c + 1 : Nat) : Rat) * (match (generalizing := false) b with | 0 => 0 | b' + 1 => Q.val a b' (c + 1)) +
              (match (generalizing := false) b with | 0 => 0 | b' + 1 => ((b' + 1 : Nat) : Rat) * R.val a (b' + 1) c +
                                                 -(((c + 1 : Nat) : Rat) * Q.val a b' (c + 1))))) +
            ((c + 1 : Nat) : Rat) * R.val a b c := by
              rw [Rat.add_comm (match (generalizing := false) b with | 0 => 0 | b' + 1 => _)]
              rw [Rat.add_assoc (((c + 1 : Nat) : Rat) * _ + _),
                  Rat.add_comm (((c + 1 : Nat) : Rat) * R.val a b c),
                  ← Rat.add_assoc, rat_add4]
        _ = (((a : Nat) : Rat) * R.val a b c + ((b : Nat) : Rat) * R.val a b c) +
            ((c + 1 : Nat) : Rat) * R.val a b c := by rw [ha_term, hb_term]
        _ = (((a : Nat) : Rat) + ((b : Nat) : Rat) + ((c + 1 : Nat) : Rat)) * R.val a b c := by
              rw [← Rat.add_mul, ← Rat.add_mul]
        _ = ((a + b + c + 1 : Nat) : Rat) * R.val a b c := by
              have hsum : a + b + (c + 1) = a + b + c + 1 := by omega
              rw [← rat_nat_add, ← rat_nat_add, hsum]
    rw [hnum, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_nat_ne_zero hne), Rat.one_mul]
  exact Prod.ext (Subtype.ext (funext fun a => funext fun b => funext fun c => hx a b c))
    (Prod.ext (Subtype.ext (funext fun a => funext fun b => funext fun c => hy a b c))
              (Subtype.ext (funext fun a => funext fun b => funext fun c => hz a b c)))

private theorem euler_d1_h1_h2_d2 (η : Poly3 × Poly3 × Poly3) :
    poly3TripleAbGrp.add (drD1 (eulerH1 η)) (eulerH2 (drD2 η)) = η := by
  rcases η with ⟨U, V, W⟩
  have h1 : ∀ a b c : Nat,
      (pSub (pDy (pEulerDiv 1 (pSub (pMulY U) (pMulX V))))
            (pDz (pEulerDiv 1 (pSub (pMulX W) (pMulZ U))))).val a b c +
      (pEulerDiv 2 (pMulX (pAdd (pAdd (pDx U) (pDy V)) (pDz W)))).val a b c = U.val a b c := by
    intro a b c
    change (((b + 1 : Nat) : Rat) *
              (if a + (b + 1) + c + 1 = 0 then 0 else ((a + (b + 1) + c + 1 : Nat) : Rat)⁻¹ *
                (U.val a b c + -(match (generalizing := false) a with | 0 => 0 | a' + 1 => V.val a' (b + 1) c))) +
            -(((c + 1 : Nat) : Rat) *
              (if a + b + (c + 1) + 1 = 0 then 0 else ((a + b + (c + 1) + 1 : Nat) : Rat)⁻¹ *
                ((match (generalizing := false) a with | 0 => 0 | a' + 1 => W.val a' b (c + 1)) + -U.val a b c)))) +
           (if a + b + c + 2 = 0 then 0 else ((a + b + c + 2 : Nat) : Rat)⁻¹ *
             (match (generalizing := false) a with
              | 0 => 0
              | a' + 1 =>
                (((a' + 1 : Nat) : Rat) * U.val (a' + 1) b c + ((b + 1 : Nat) : Rat) * V.val a' (b + 1) c) +
                ((c + 1 : Nat) : Rat) * W.val a' b (c + 1))) = U.val a b c
    have hne : a + b + c + 2 ≠ 0 := by omega
    have heq_b : a + (b + 1) + c + 1 = a + b + c + 2 := by omega
    have heq_c : a + b + (c + 1) + 1 = a + b + c + 2 := by omega
    simp only [hne, ↓reduceIte, heq_b, heq_c]
    have hpull1 : ((b + 1 : Nat) : Rat) * (((a + b + c + 2 : Nat) : Rat)⁻¹ *
        (U.val a b c + -(match (generalizing := false) a with | 0 => 0 | a' + 1 => V.val a' (b + 1) c))) =
        ((a + b + c + 2 : Nat) : Rat)⁻¹ * (((b + 1 : Nat) : Rat) *
        (U.val a b c + -(match (generalizing := false) a with | 0 => 0 | a' + 1 => V.val a' (b + 1) c))) := by
      rw [← Rat.mul_assoc, Rat.mul_comm ((b + 1 : Nat) : Rat), Rat.mul_assoc]
    have hpull2 : -(((c + 1 : Nat) : Rat) * (((a + b + c + 2 : Nat) : Rat)⁻¹ *
        ((match (generalizing := false) a with | 0 => 0 | a' + 1 => W.val a' b (c + 1)) + -U.val a b c))) =
        ((a + b + c + 2 : Nat) : Rat)⁻¹ * (-(((c + 1 : Nat) : Rat) *
        ((match (generalizing := false) a with | 0 => 0 | a' + 1 => W.val a' b (c + 1)) + -U.val a b c))) := by
      rw [← Rat.mul_assoc, Rat.mul_comm ((c + 1 : Nat) : Rat), Rat.mul_assoc, Rat.mul_neg]
    rw [hpull1, hpull2, ← Rat.mul_add, ← Rat.mul_add]
    have hnum :
        (((b + 1 : Nat) : Rat) * (U.val a b c + -(match (generalizing := false) a with | 0 => 0 | a' + 1 => V.val a' (b + 1) c)) +
         -(((c + 1 : Nat) : Rat) * ((match (generalizing := false) a with | 0 => 0 | a' + 1 => W.val a' b (c + 1)) + -U.val a b c))) +
        (match (generalizing := false) a with
         | 0 => 0
         | a' + 1 =>
           (((a' + 1 : Nat) : Rat) * U.val (a' + 1) b c + ((b + 1 : Nat) : Rat) * V.val a' (b + 1) c) +
           ((c + 1 : Nat) : Rat) * W.val a' b (c + 1)) =
        ((a + b + c + 2 : Nat) : Rat) * U.val a b c := by
      rw [Rat.mul_add, Rat.mul_neg, Rat.mul_add, Rat.mul_neg, rat_neg_add, rat_neg_neg]
      cases a with
      | zero =>
        simp only [Rat.mul_zero, Rat.neg_zero, Rat.add_zero, Rat.zero_add]
        rw [← Rat.add_mul, ← rat_nat_add]
        have hsum : (b + 1) + (c + 1) = 0 + b + c + 2 := by omega
        rw [hsum]
      | succ a' =>
        dsimp only
        have hcancelV : -(((b + 1 : Nat) : Rat) * V.val a' (b + 1) c) +
            ((b + 1 : Nat) : Rat) * V.val a' (b + 1) c = 0 := Rat.neg_add_cancel _
        have hcancelW : -(((c + 1 : Nat) : Rat) * W.val a' b (c + 1)) +
            ((c + 1 : Nat) : Rat) * W.val a' b (c + 1) = 0 := Rat.neg_add_cancel _
        generalize huB : ((b + 1 : Nat) : Rat) * U.val (a' + 1) b c = uB
        generalize huC : ((c + 1 : Nat) : Rat) * U.val (a' + 1) b c = uC
        generalize huA : ((a' + 1 : Nat) : Rat) * U.val (a' + 1) b c = uA
        generalize ((b + 1 : Nat) : Rat) * V.val a' (b + 1) c = vB at hcancelV ⊢
        generalize ((c + 1 : Nat) : Rat) * W.val a' b (c + 1) = wC at hcancelW ⊢
        have hrearr : ((uB + -vB) + (-wC + uC)) + ((uA + vB) + wC) = (uA + uB) + uC := by
          calc ((uB + -vB) + (-wC + uC)) + ((uA + vB) + wC)
              = ((uB + uC) + (-vB + -wC)) + ((uA + vB) + wC) := by
                  rw [Rat.add_comm (-wC) uC, rat_add4 uB (-vB) uC (-wC)]
            _ = ((uB + uC) + uA) + ((-vB + -wC) + (vB + wC)) := by
                  rw [Rat.add_assoc uA vB wC, rat_add4 (uB + uC) (-vB + -wC) uA (vB + wC)]
            _ = (uA + uB) + uC := by
                  rw [rat_add4 (-vB) (-wC) vB wC, hcancelV, hcancelW, Rat.zero_add, Rat.add_zero,
                      Rat.add_comm (uB + uC) uA, ← Rat.add_assoc]
        rw [hrearr, ← huA, ← huB, ← huC]
        rw [← Rat.add_mul, ← Rat.add_mul, ← rat_nat_add, ← rat_nat_add]
        have hsum : (a' + 1) + (b + 1) + (c + 1) = (a' + 1) + b + c + 2 := by omega
        rw [hsum]
    rw [hnum, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_nat_ne_zero hne), Rat.one_mul]
  have h2 : ∀ a b c : Nat,
      (pSub (pDz (pEulerDiv 1 (pSub (pMulZ V) (pMulY W))))
            (pDx (pEulerDiv 1 (pSub (pMulY U) (pMulX V))))).val a b c +
      (pEulerDiv 2 (pMulY (pAdd (pAdd (pDx U) (pDy V)) (pDz W)))).val a b c = V.val a b c := by
    intro a b c
    change (((c + 1 : Nat) : Rat) *
              (if a + b + (c + 1) + 1 = 0 then 0 else ((a + b + (c + 1) + 1 : Nat) : Rat)⁻¹ *
                (V.val a b c + -(match (generalizing := false) b with | 0 => 0 | b' + 1 => W.val a b' (c + 1)))) +
            -(((a + 1 : Nat) : Rat) *
              (if (a + 1) + b + c + 1 = 0 then 0 else (((a + 1) + b + c + 1 : Nat) : Rat)⁻¹ *
                ((match (generalizing := false) b with | 0 => 0 | b' + 1 => U.val (a + 1) b' c) + -V.val a b c)))) +
           (if a + b + c + 2 = 0 then 0 else ((a + b + c + 2 : Nat) : Rat)⁻¹ *
             (match (generalizing := false) b with
              | 0 => 0
              | b' + 1 =>
                (((a + 1 : Nat) : Rat) * U.val (a + 1) b' c + ((b' + 1 : Nat) : Rat) * V.val a (b' + 1) c) +
                ((c + 1 : Nat) : Rat) * W.val a b' (c + 1))) = V.val a b c
    have hne : a + b + c + 2 ≠ 0 := by omega
    have heq_c : a + b + (c + 1) + 1 = a + b + c + 2 := by omega
    have heq_a : (a + 1) + b + c + 1 = a + b + c + 2 := by omega
    simp only [hne, ↓reduceIte, heq_c, heq_a]
    have hpull1 : ((c + 1 : Nat) : Rat) * (((a + b + c + 2 : Nat) : Rat)⁻¹ *
        (V.val a b c + -(match (generalizing := false) b with | 0 => 0 | b' + 1 => W.val a b' (c + 1)))) =
        ((a + b + c + 2 : Nat) : Rat)⁻¹ * (((c + 1 : Nat) : Rat) *
        (V.val a b c + -(match (generalizing := false) b with | 0 => 0 | b' + 1 => W.val a b' (c + 1)))) := by
      rw [← Rat.mul_assoc, Rat.mul_comm ((c + 1 : Nat) : Rat), Rat.mul_assoc]
    have hpull2 : -(((a + 1 : Nat) : Rat) * (((a + b + c + 2 : Nat) : Rat)⁻¹ *
        ((match (generalizing := false) b with | 0 => 0 | b' + 1 => U.val (a + 1) b' c) + -V.val a b c))) =
        ((a + b + c + 2 : Nat) : Rat)⁻¹ * (-(((a + 1 : Nat) : Rat) *
        ((match (generalizing := false) b with | 0 => 0 | b' + 1 => U.val (a + 1) b' c) + -V.val a b c))) := by
      rw [← Rat.mul_assoc, Rat.mul_comm ((a + 1 : Nat) : Rat), Rat.mul_assoc, Rat.mul_neg]
    rw [hpull1, hpull2, ← Rat.mul_add, ← Rat.mul_add]
    have hnum :
        (((c + 1 : Nat) : Rat) * (V.val a b c + -(match (generalizing := false) b with | 0 => 0 | b' + 1 => W.val a b' (c + 1))) +
         -(((a + 1 : Nat) : Rat) * ((match (generalizing := false) b with | 0 => 0 | b' + 1 => U.val (a + 1) b' c) + -V.val a b c))) +
        (match (generalizing := false) b with
         | 0 => 0
         | b' + 1 =>
           (((a + 1 : Nat) : Rat) * U.val (a + 1) b' c + ((b' + 1 : Nat) : Rat) * V.val a (b' + 1) c) +
           ((c + 1 : Nat) : Rat) * W.val a b' (c + 1)) =
        ((a + b + c + 2 : Nat) : Rat) * V.val a b c := by
      rw [Rat.mul_add, Rat.mul_neg, Rat.mul_add, Rat.mul_neg, rat_neg_add, rat_neg_neg]
      cases b with
      | zero =>
        simp only [Rat.mul_zero, Rat.neg_zero, Rat.add_zero, Rat.zero_add]
        rw [← Rat.add_mul, ← rat_nat_add]
        have hsum : (c + 1) + (a + 1) = a + 0 + c + 2 := by omega
        rw [hsum]
      | succ b' =>
        dsimp only
        have hcancelU : -(((a + 1 : Nat) : Rat) * U.val (a + 1) b' c) +
            ((a + 1 : Nat) : Rat) * U.val (a + 1) b' c = 0 := Rat.neg_add_cancel _
        have hcancelW : -(((c + 1 : Nat) : Rat) * W.val a b' (c + 1)) +
            ((c + 1 : Nat) : Rat) * W.val a b' (c + 1) = 0 := Rat.neg_add_cancel _
        generalize hvC : ((c + 1 : Nat) : Rat) * V.val a (b' + 1) c = vC
        generalize hvA : ((a + 1 : Nat) : Rat) * V.val a (b' + 1) c = vA
        generalize hvB : ((b' + 1 : Nat) : Rat) * V.val a (b' + 1) c = vB
        generalize ((a + 1 : Nat) : Rat) * U.val (a + 1) b' c = uA at hcancelU ⊢
        generalize ((c + 1 : Nat) : Rat) * W.val a b' (c + 1) = wC at hcancelW ⊢
        have hrearr : ((vC + -wC) + (-uA + vA)) + ((uA + vB) + wC) = (vA + vB) + vC := by
          calc ((vC + -wC) + (-uA + vA)) + ((uA + vB) + wC)
              = ((vC + vA) + (-wC + -uA)) + (vB + (wC + uA)) := by
                  rw [Rat.add_comm (-uA) vA, rat_add4 vC (-wC) vA (-uA), Rat.add_comm uA vB,
                      Rat.add_assoc vB uA wC, Rat.add_comm uA wC]
            _ = ((vC + vA) + vB) + ((-wC + -uA) + (wC + uA)) := by
                  rw [rat_add4 (vC + vA) (-wC + -uA) vB (wC + uA)]
            _ = (vA + vB) + vC := by
                  rw [rat_add4 (-wC) (-uA) wC uA, hcancelW, hcancelU, Rat.zero_add, Rat.add_zero,
                      Rat.add_comm vC vA, Rat.add_assoc, Rat.add_comm vC vB, ← Rat.add_assoc]
        rw [hrearr, ← hvA, ← hvB, ← hvC]
        rw [← Rat.add_mul, ← Rat.add_mul, ← rat_nat_add, ← rat_nat_add]
        have hsum : (a + 1) + (b' + 1) + (c + 1) = a + (b' + 1) + c + 2 := by omega
        rw [hsum]
    rw [hnum, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_nat_ne_zero hne), Rat.one_mul]
  have h3 : ∀ a b c : Nat,
      (pSub (pDx (pEulerDiv 1 (pSub (pMulX W) (pMulZ U))))
            (pDy (pEulerDiv 1 (pSub (pMulZ V) (pMulY W))))).val a b c +
      (pEulerDiv 2 (pMulZ (pAdd (pAdd (pDx U) (pDy V)) (pDz W)))).val a b c = W.val a b c := by
    intro a b c
    change (((a + 1 : Nat) : Rat) *
              (if (a + 1) + b + c + 1 = 0 then 0 else (((a + 1) + b + c + 1 : Nat) : Rat)⁻¹ *
                (W.val a b c + -(match (generalizing := false) c with | 0 => 0 | c' + 1 => U.val (a + 1) b c'))) +
            -(((b + 1 : Nat) : Rat) *
              (if a + (b + 1) + c + 1 = 0 then 0 else ((a + (b + 1) + c + 1 : Nat) : Rat)⁻¹ *
                ((match (generalizing := false) c with | 0 => 0 | c' + 1 => V.val a (b + 1) c') + -W.val a b c)))) +
           (if a + b + c + 2 = 0 then 0 else ((a + b + c + 2 : Nat) : Rat)⁻¹ *
             (match (generalizing := false) c with
              | 0 => 0
              | c' + 1 =>
                (((a + 1 : Nat) : Rat) * U.val (a + 1) b c' + ((b + 1 : Nat) : Rat) * V.val a (b + 1) c') +
                ((c' + 1 : Nat) : Rat) * W.val a b (c' + 1))) = W.val a b c
    have hne : a + b + c + 2 ≠ 0 := by omega
    have heq_a : (a + 1) + b + c + 1 = a + b + c + 2 := by omega
    have heq_b : a + (b + 1) + c + 1 = a + b + c + 2 := by omega
    simp only [hne, ↓reduceIte, heq_a, heq_b]
    have hpull1 : ((a + 1 : Nat) : Rat) * (((a + b + c + 2 : Nat) : Rat)⁻¹ *
        (W.val a b c + -(match (generalizing := false) c with | 0 => 0 | c' + 1 => U.val (a + 1) b c'))) =
        ((a + b + c + 2 : Nat) : Rat)⁻¹ * (((a + 1 : Nat) : Rat) *
        (W.val a b c + -(match (generalizing := false) c with | 0 => 0 | c' + 1 => U.val (a + 1) b c'))) := by
      rw [← Rat.mul_assoc, Rat.mul_comm ((a + 1 : Nat) : Rat), Rat.mul_assoc]
    have hpull2 : -(((b + 1 : Nat) : Rat) * (((a + b + c + 2 : Nat) : Rat)⁻¹ *
        ((match (generalizing := false) c with | 0 => 0 | c' + 1 => V.val a (b + 1) c') + -W.val a b c))) =
        ((a + b + c + 2 : Nat) : Rat)⁻¹ * (-(((b + 1 : Nat) : Rat) *
        ((match (generalizing := false) c with | 0 => 0 | c' + 1 => V.val a (b + 1) c') + -W.val a b c))) := by
      rw [← Rat.mul_assoc, Rat.mul_comm ((b + 1 : Nat) : Rat), Rat.mul_assoc, Rat.mul_neg]
    rw [hpull1, hpull2, ← Rat.mul_add, ← Rat.mul_add]
    have hnum :
        (((a + 1 : Nat) : Rat) * (W.val a b c + -(match (generalizing := false) c with | 0 => 0 | c' + 1 => U.val (a + 1) b c')) +
         -(((b + 1 : Nat) : Rat) * ((match (generalizing := false) c with | 0 => 0 | c' + 1 => V.val a (b + 1) c') + -W.val a b c))) +
        (match (generalizing := false) c with
         | 0 => 0
         | c' + 1 =>
           (((a + 1 : Nat) : Rat) * U.val (a + 1) b c' + ((b + 1 : Nat) : Rat) * V.val a (b + 1) c') +
           ((c' + 1 : Nat) : Rat) * W.val a b (c' + 1)) =
        ((a + b + c + 2 : Nat) : Rat) * W.val a b c := by
      rw [Rat.mul_add, Rat.mul_neg, Rat.mul_add, Rat.mul_neg, rat_neg_add, rat_neg_neg]
      cases c with
      | zero =>
        simp only [Rat.mul_zero, Rat.neg_zero, Rat.add_zero, Rat.zero_add]
        rw [← Rat.add_mul, ← rat_nat_add]
        have hsum : (a + 1) + (b + 1) = a + b + 0 + 2 := by omega
        rw [hsum]
      | succ c' =>
        dsimp only
        have hcancelU : -(((a + 1 : Nat) : Rat) * U.val (a + 1) b c') +
            ((a + 1 : Nat) : Rat) * U.val (a + 1) b c' = 0 := Rat.neg_add_cancel _
        have hcancelV : -(((b + 1 : Nat) : Rat) * V.val a (b + 1) c') +
            ((b + 1 : Nat) : Rat) * V.val a (b + 1) c' = 0 := Rat.neg_add_cancel _
        generalize hwA : ((a + 1 : Nat) : Rat) * W.val a b (c' + 1) = wA
        generalize hwB : ((b + 1 : Nat) : Rat) * W.val a b (c' + 1) = wB
        generalize hwC : ((c' + 1 : Nat) : Rat) * W.val a b (c' + 1) = wC
        generalize ((a + 1 : Nat) : Rat) * U.val (a + 1) b c' = uA at hcancelU ⊢
        generalize ((b + 1 : Nat) : Rat) * V.val a (b + 1) c' = vB at hcancelV ⊢
        have hrearr : ((wA + -uA) + (-vB + wB)) + ((uA + vB) + wC) = (wA + wB) + wC := by
          calc ((wA + -uA) + (-vB + wB)) + ((uA + vB) + wC)
              = ((wA + wB) + (-uA + -vB)) + (wC + (uA + vB)) := by
                  rw [Rat.add_comm (-vB) wB, rat_add4 wA (-uA) wB (-vB), Rat.add_comm (uA + vB) wC]
            _ = ((wA + wB) + wC) + ((-uA + -vB) + (uA + vB)) := by
                  rw [rat_add4 (wA + wB) (-uA + -vB) wC (uA + vB)]
            _ = (wA + wB) + wC := by
                  rw [rat_add4 (-uA) (-vB) uA vB, hcancelU, hcancelV, Rat.zero_add, Rat.add_zero]
        rw [hrearr, ← hwA, ← hwB, ← hwC]
        rw [← Rat.add_mul, ← Rat.add_mul, ← rat_nat_add, ← rat_nat_add]
        have hsum : (a + 1) + (b + 1) + (c' + 1) = a + b + (c' + 1) + 2 := by omega
        rw [hsum]
    rw [hnum, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_nat_ne_zero hne), Rat.one_mul]
  exact Prod.ext (Subtype.ext (funext fun a => funext fun b => funext fun c => h1 a b c))
    (Prod.ext (Subtype.ext (funext fun a => funext fun b => funext fun c => h2 a b c))
              (Subtype.ext (funext fun a => funext fun b => funext fun c => h3 a b c)))

private theorem euler_d2_h2 (F : Poly3) : drD2 (eulerH2 F) = F := by
  apply Subtype.ext; funext a; funext b; funext c
  have hne : a + b + c + 3 ≠ 0 := by omega
  have heq_a : (a + 1) + b + c + 2 = a + b + c + 3 := by omega
  have heq_b : a + (b + 1) + c + 2 = a + b + c + 3 := by omega
  have heq_c : a + b + (c + 1) + 2 = a + b + c + 3 := by omega
  change (((a + 1 : Nat) : Rat) *
            (if (a + 1) + b + c + 2 = 0 then 0 else (((a + 1) + b + c + 2 : Nat) : Rat)⁻¹ * F.val a b c) +
          ((b + 1 : Nat) : Rat) *
            (if a + (b + 1) + c + 2 = 0 then 0 else ((a + (b + 1) + c + 2 : Nat) : Rat)⁻¹ * F.val a b c)) +
         ((c + 1 : Nat) : Rat) *
            (if a + b + (c + 1) + 2 = 0 then 0 else ((a + b + (c + 1) + 2 : Nat) : Rat)⁻¹ * F.val a b c) =
         F.val a b c
  simp only [heq_a, heq_b, heq_c]
  rw [← Rat.add_mul, ← Rat.add_mul, ← rat_nat_add, ← rat_nat_add]
  have hsum : (a + 1) + (b + 1) + (c + 1) = a + b + c + 3 := by omega
  rw [hsum]
  simp only [hne, ↓reduceIte]
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_nat_ne_zero hne), Rat.one_mul]

private def deRhamRedHomotopy : MixedHomotopy deRhamRedMixed where
  h n := match n with
    | 0 => eulerH0
    | 1 => eulerH1
    | 2 => eulerH2
    | 3 => fun _ => pZero
    | _ + 4 => fun _ => ()
  h_add n x y := by
    match n with
    | 0 =>
      apply Subtype.ext
      show pEulerDiv 0 (pAdd (pAdd (pMulX (pAdd x.1 y.1)) (pMulY (pAdd x.2.1 y.2.1))) (pMulZ (pAdd x.2.2 y.2.2))) =
           pAdd (pEulerDiv 0 (pAdd (pAdd (pMulX x.1) (pMulY x.2.1)) (pMulZ x.2.2)))
                (pEulerDiv 0 (pAdd (pAdd (pMulX y.1) (pMulY y.2.1)) (pMulZ y.2.2)))
      rw [pMulX_add, pMulY_add, pMulZ_add, ← pEulerDiv_add]
      congr 1
      apply Subtype.ext; funext a; funext b; funext c
      change ((pMulX x.1).val a b c + (pMulX y.1).val a b c + ((pMulY x.2.1).val a b c + (pMulY y.2.1).val a b c)) +
             ((pMulZ x.2.2).val a b c + (pMulZ y.2.2).val a b c) =
             ((pMulX x.1).val a b c + (pMulY x.2.1).val a b c + (pMulZ x.2.2).val a b c) +
             ((pMulX y.1).val a b c + (pMulY y.2.1).val a b c + (pMulZ y.2.2).val a b c)
      rw [rat_add4 ((pMulX x.1).val a b c) ((pMulX y.1).val a b c) ((pMulY x.2.1).val a b c) ((pMulY y.2.1).val a b c),
          rat_add4]
    | 1 =>
      apply Prod.ext
      · show pEulerDiv 1 (pSub (pMulZ (pAdd x.2.1 y.2.1)) (pMulY (pAdd x.2.2 y.2.2))) =
             pAdd (pEulerDiv 1 (pSub (pMulZ x.2.1) (pMulY x.2.2))) (pEulerDiv 1 (pSub (pMulZ y.2.1) (pMulY y.2.2)))
        rw [pMulZ_add, pMulY_add, pSub_add_dist, pEulerDiv_add]
      · apply Prod.ext
        · show pEulerDiv 1 (pSub (pMulX (pAdd x.2.2 y.2.2)) (pMulZ (pAdd x.1 y.1))) =
               pAdd (pEulerDiv 1 (pSub (pMulX x.2.2) (pMulZ x.1))) (pEulerDiv 1 (pSub (pMulX y.2.2) (pMulZ y.1)))
          rw [pMulX_add, pMulZ_add, pSub_add_dist, pEulerDiv_add]
        · show pEulerDiv 1 (pSub (pMulY (pAdd x.1 y.1)) (pMulX (pAdd x.2.1 y.2.1))) =
               pAdd (pEulerDiv 1 (pSub (pMulY x.1) (pMulX x.2.1))) (pEulerDiv 1 (pSub (pMulY y.1) (pMulX y.2.1)))
          rw [pMulY_add, pMulX_add, pSub_add_dist, pEulerDiv_add]
    | 2 =>
      let x' : Poly3 := x
      let y' : Poly3 := y
      apply Prod.ext
      · show pEulerDiv 2 (pMulX (pAdd x' y')) = pAdd (pEulerDiv 2 (pMulX x')) (pEulerDiv 2 (pMulX y'))
        rw [pMulX_add, pEulerDiv_add]
      · apply Prod.ext
        · show pEulerDiv 2 (pMulY (pAdd x' y')) = pAdd (pEulerDiv 2 (pMulY x')) (pEulerDiv 2 (pMulY y'))
          rw [pMulY_add, pEulerDiv_add]
        · show pEulerDiv 2 (pMulZ (pAdd x' y')) = pAdd (pEulerDiv 2 (pMulZ x')) (pEulerDiv 2 (pMulZ y'))
          rw [pMulZ_add, pEulerDiv_add]
    | 3 => exact (poly3AbGrp.zero_add pZero).symm
    | _ + 4 => rfl
  bh_hb n x := by
    match n with
    | 0 =>
      apply Subtype.ext
      have hz : pAdd pZero (eulerH0 poly3TripleAbGrp.zero).val = (eulerH0 poly3TripleAbGrp.zero).val :=
        poly3AbGrp.zero_add (eulerH0 poly3TripleAbGrp.zero).val
      change pAdd pZero (eulerH0 poly3TripleAbGrp.zero).val = pZero
      rw [hz]
      apply Subtype.ext; funext a; funext b; funext c
      change (if a + b + c + 0 = 0 then 0 else ((a + b + c + 0 : Nat) : Rat)⁻¹ *
        (((match (generalizing := false) a with | 0 => 0 | _ + 1 => 0) + (match (generalizing := false) b with | 0 => 0 | _ + 1 => 0)) +
         (match (generalizing := false) c with | 0 => 0 | _ + 1 => 0))) = 0
      by_cases hz : a + b + c + 0 = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte]
        have ha : (match (generalizing := false) a with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases a <;> rfl
        have hb : (match (generalizing := false) b with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases b <;> rfl
        have hc : (match (generalizing := false) c with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases c <;> rfl
        rw [ha, hb, hc, Rat.zero_add, Rat.zero_add, Rat.mul_zero]
    | 1 =>
      have h0 : eulerH1 poly3TripleAbGrp.zero = poly3TripleAbGrp.zero := by
        apply Prod.ext
        · apply Subtype.ext; funext a; funext b; funext c
          change (if a + b + c + 1 = 0 then 0 else ((a + b + c + 1 : Nat) : Rat)⁻¹ *
            ((match (generalizing := false) c with | 0 => 0 | _ + 1 => 0) + -(match (generalizing := false) b with | 0 => 0 | _ + 1 => 0))) = 0
          have hne : a + b + c + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          have hc : (match (generalizing := false) c with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases c <;> rfl
          have hb : (match (generalizing := false) b with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases b <;> rfl
          rw [hc, hb, Rat.neg_zero, Rat.zero_add, Rat.mul_zero]
        · apply Prod.ext
          · apply Subtype.ext; funext a; funext b; funext c
            change (if a + b + c + 1 = 0 then 0 else ((a + b + c + 1 : Nat) : Rat)⁻¹ *
              ((match (generalizing := false) a with | 0 => 0 | _ + 1 => 0) + -(match (generalizing := false) c with | 0 => 0 | _ + 1 => 0))) = 0
            have hne : a + b + c + 1 ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            have ha : (match (generalizing := false) a with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases a <;> rfl
            have hc : (match (generalizing := false) c with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases c <;> rfl
            rw [ha, hc, Rat.neg_zero, Rat.zero_add, Rat.mul_zero]
          · apply Subtype.ext; funext a; funext b; funext c
            change (if a + b + c + 1 = 0 then 0 else ((a + b + c + 1 : Nat) : Rat)⁻¹ *
              ((match (generalizing := false) b with | 0 => 0 | _ + 1 => 0) + -(match (generalizing := false) a with | 0 => 0 | _ + 1 => 0))) = 0
            have hne : a + b + c + 1 ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            have hb : (match (generalizing := false) b with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases b <;> rfl
            have ha : (match (generalizing := false) a with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases a <;> rfl
            rw [hb, ha, Rat.neg_zero, Rat.zero_add, Rat.mul_zero]
      change poly3TripleAbGrp.add poly3TripleAbGrp.zero (eulerH1 poly3TripleAbGrp.zero) = poly3TripleAbGrp.zero
      rw [h0]; exact poly3TripleAbGrp.zero_add _
    | 2 =>
      have h0 : eulerH2 pZero = poly3TripleAbGrp.zero := by
        apply Prod.ext
        · apply Subtype.ext; funext a; funext b; funext c
          change (if a + b + c + 2 = 0 then 0 else ((a + b + c + 2 : Nat) : Rat)⁻¹ *
            (match (generalizing := false) a with | 0 => 0 | _ + 1 => 0)) = 0
          have hne : a + b + c + 2 ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          have ha : (match (generalizing := false) a with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases a <;> rfl
          rw [ha, Rat.mul_zero]
        · apply Prod.ext
          · apply Subtype.ext; funext a; funext b; funext c
            change (if a + b + c + 2 = 0 then 0 else ((a + b + c + 2 : Nat) : Rat)⁻¹ *
              (match (generalizing := false) b with | 0 => 0 | _ + 1 => 0)) = 0
            have hne : a + b + c + 2 ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            have hb : (match (generalizing := false) b with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases b <;> rfl
            rw [hb, Rat.mul_zero]
          · apply Subtype.ext; funext a; funext b; funext c
            change (if a + b + c + 2 = 0 then 0 else ((a + b + c + 2 : Nat) : Rat)⁻¹ *
              (match (generalizing := false) c with | 0 => 0 | _ + 1 => 0)) = 0
            have hne : a + b + c + 2 ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            have hc : (match (generalizing := false) c with | 0 => (0 : Rat) | _ + 1 => 0) = 0 := by cases c <;> rfl
            rw [hc, Rat.mul_zero]
      change poly3TripleAbGrp.add poly3TripleAbGrp.zero (eulerH2 pZero) = poly3TripleAbGrp.zero
      rw [h0]; exact poly3TripleAbGrp.zero_add _
    | 3 => exact poly3AbGrp.zero_add pZero
    | _ + 4 => rfl
  hB_zero f := by
    apply Subtype.ext; apply Subtype.ext; funext a; funext b; funext c
    change (if a + b + c + 0 = 0 then 0 else ((a + b + c + 0 : Nat) : Rat)⁻¹ *
      (((match (generalizing := false) a with | 0 => 0 | a' + 1 => ((a' + 1 : Nat) : Rat) * f.val.val (a' + 1) b c) +
        (match (generalizing := false) b with | 0 => 0 | b' + 1 => ((b' + 1 : Nat) : Rat) * f.val.val a (b' + 1) c)) +
       (match (generalizing := false) c with | 0 => 0 | c' + 1 => ((c' + 1 : Nat) : Rat) * f.val.val a b (c' + 1)))) =
      f.val.val a b c
    by_cases hz : a + b + c + 0 = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha; subst hb; subst hc
      simp only [hz, ↓reduceIte]
      exact f.property.symm
    · simp only [hz, ↓reduceIte]
      have ha : (match (generalizing := false) a with | 0 => (0 : Rat) | a' + 1 => ((a' + 1 : Nat) : Rat) * f.val.val (a' + 1) b c) =
          ((a : Nat) : Rat) * f.val.val a b c := by
        cases a with | zero => exact (Rat.zero_mul _).symm | succ _ => rfl
      have hb : (match (generalizing := false) b with | 0 => (0 : Rat) | b' + 1 => ((b' + 1 : Nat) : Rat) * f.val.val a (b' + 1) c) =
          ((b : Nat) : Rat) * f.val.val a b c := by
        cases b with | zero => exact (Rat.zero_mul _).symm | succ _ => rfl
      have hc : (match (generalizing := false) c with | 0 => (0 : Rat) | c' + 1 => ((c' + 1 : Nat) : Rat) * f.val.val a b (c' + 1)) =
          ((c : Nat) : Rat) * f.val.val a b c := by
        cases c with | zero => exact (Rat.zero_mul _).symm | succ _ => rfl
      rw [ha, hb, hc, ← Rat.add_mul, ← Rat.add_mul, ← rat_nat_add, ← rat_nat_add]
      have hsum : a + b + c = a + b + c + 0 := (Nat.add_zero _).symm
      rw [hsum, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_nat_ne_zero hz), Rat.one_mul]
  Bh_hB n x := by
    match n with
    | 0 => exact euler_d0_h0_h1_d1 x
    | 1 => exact euler_d1_h1_h2_d2 x
    | 2 =>
      let x' : Poly3 := x
      change pAdd (drD2 (eulerH2 x')) pZero = x'
      rw [euler_d2_h2 x']
      exact ab_add_zero poly3AbGrp x'
    | _ + 3 => rfl

private theorem deRham_HH_ge4 (n : Nat) (hn : 4 ≤ n) (x : HH deRhamMixed n) :
    x = hhZero deRhamMixed n := by
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | m + 4 =>
    refine Quotient.inductionOn x fun a => ?_
    apply congrArg (hhMk deRhamMixed (m + 4))
    exact Subtype.ext rfl

private theorem poly3Triple_zero_add (x : Poly3 × Poly3 × Poly3) :
    poly3TripleAbGrp.add poly3TripleAbGrp.zero x = x := poly3TripleAbGrp.zero_add x

private theorem deRhamRed_HC_ge3 (n : Nat) (hn : 3 ≤ n) (x : HC deRhamRedMixed n) :
    x = hcZero deRhamRedMixed n := by
  have hS0 := goodwillie_S_zero deRhamRedMixed ⟨deRhamRedHomotopy⟩
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 =>
    have hS : sbiS deRhamRedMixed 1 x = hcZero deRhamRedMixed 1 := hS0 1 x
    rcases (sbi_exact_HC_succ2 deRhamRedMixed 1 x).mp hS with ⟨y, rfl⟩
    -- Now `y : HH deRhamRedMixed 3`. Show `sbiI 3 y = 0` via `eulerH2`!
    refine Quotient.inductionOn y fun a => ?_
    have hI0 : sbiI deRhamRedMixed 3 (hhMk deRhamRedMixed 3 a) = hcZero deRhamRedMixed 3 := by
      apply (sbi_exact_HH deRhamRedMixed 2 _).mpr
      -- Need `c : HC deRhamRedMixed 2` with `sbiB 2 c = [a]`. Take `c = [(eulerH2 a.val, 0)]`!
      refine ⟨hcMk deRhamRedMixed 2 ⟨(eulerH2 a.val, ⟨pZero, rfl⟩), ?_⟩, ?_⟩
      · change poly3TripleAbGrp.add poly3TripleAbGrp.zero (drD0 pZero) = poly3TripleAbGrp.zero
        rw [poly3Triple_zero_add]
        exact hom_zero (A := poly3AbGrp) (B := poly3TripleAbGrp) drD0 (deRhamMixed.B_add 0)
      · apply congrArg (hhMk deRhamRedMixed 3)
        exact Subtype.ext (euler_d2_h2 a.val)
    exact hI0
  | m + 4 =>
    have hS : sbiS deRhamRedMixed (m + 2) x = hcZero deRhamRedMixed (m + 2) := hS0 (m + 2) x
    rcases (sbi_exact_HC_succ2 deRhamRedMixed (m + 2) x).mp hS with ⟨y, rfl⟩
    have hy0 : y = hhZero deRhamRedMixed (m + 4) := by
      refine Quotient.inductionOn y fun a => ?_
      apply congrArg (hhMk deRhamRedMixed (m + 4))
      exact Subtype.ext rfl
    rw [hy0]
    exact (sbi_exact_HH deRhamRedMixed (m + 3) (hhZero deRhamRedMixed (m + 4))).mpr
      ⟨hcZero deRhamRedMixed (m + 3), by
        apply congrArg (hhMk deRhamRedMixed (m + 4))
        exact Subtype.ext rfl⟩

private theorem deRhamRed_B2_bijective :
    Function.Injective (sbiB deRhamRedMixed 2) ∧ Function.Surjective (sbiB deRhamRedMixed 2) := by
  have hS0 := goodwillie_S_zero deRhamRedMixed ⟨deRhamRedHomotopy⟩
  constructor
  · -- Injective: if `sbiB 2 x = sbiB 2 y`, work on representatives directly (since `b = 0`)
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun a b hab => ?_) hxy
    rcases a with ⟨⟨η1, f1⟩, ha⟩
    rcases b with ⟨⟨η2, f2⟩, hb⟩
    -- Since `deRhamRedMixed.b = 0`, `f1 = 0` and `f2 = 0` because `drD0 f = 0` and `f(0,0,0) = 0`!
    have hf1 : f1 = ⟨pZero, rfl⟩ := by
      have hd : drD0 f1.val = poly3TripleAbGrp.zero := by
        change poly3TripleAbGrp.add poly3TripleAbGrp.zero (drD0 f1.val) = poly3TripleAbGrp.zero at ha
        rw [poly3Triple_zero_add] at ha; exact ha
      have h1 := deRhamRedHomotopy.hB_zero f1
      change eulerH0 (drD0 f1.val) = f1 at h1
      rw [hd] at h1
      have h0 : eulerH0 poly3TripleAbGrp.zero = ⟨pZero, rfl⟩ :=
        hom_zero (A := poly3TripleAbGrp) (B := poly3RedAbGrp) eulerH0 (deRhamRedHomotopy.h_add 0)
      rw [h0] at h1
      exact h1.symm
    have hf2 : f2 = ⟨pZero, rfl⟩ := by
      have hd : drD0 f2.val = poly3TripleAbGrp.zero := by
        change poly3TripleAbGrp.add poly3TripleAbGrp.zero (drD0 f2.val) = poly3TripleAbGrp.zero at hb
        rw [poly3Triple_zero_add] at hb; exact hb
      have h1 := deRhamRedHomotopy.hB_zero f2
      change eulerH0 (drD0 f2.val) = f2 at h1
      rw [hd] at h1
      have h0 : eulerH0 poly3TripleAbGrp.zero = ⟨pZero, rfl⟩ :=
        hom_zero (A := poly3TripleAbGrp) (B := poly3RedAbGrp) eulerH0 (deRhamRedHomotopy.h_add 0)
      rw [h0] at h1
      exact h1.symm
    have hd2 : drD2 η1 = drD2 η2 := by
      rcases Quotient.exact hab with ⟨_, hz⟩
      exact ab_eq_of_sub_eq_zero poly3AbGrp hz
    let η1' : Poly3 × Poly3 × Poly3 := η1
    let η2' : Poly3 × Poly3 × Poly3 := η2
    have hdrD2_add : ∀ u v : Poly3 × Poly3 × Poly3,
        drD2 (poly3TripleAbGrp.add u v) = poly3AbGrp.add (drD2 u) (drD2 v) :=
      deRhamMixed.B_add 2
    have hd2_sub : drD2 (poly3TripleAbGrp.add η1' (poly3TripleAbGrp.neg η2')) = pZero := by
      rw [hdrD2_add η1' (poly3TripleAbGrp.neg η2'),
          hom_neg (A := poly3TripleAbGrp) (B := poly3AbGrp) drD2 hdrD2_add η2', hd2]
      exact poly3AbGrp.add_neg_cancel _
    have hη : poly3TripleAbGrp.add η1' (poly3TripleAbGrp.neg η2') =
        drD1 (eulerH1 (poly3TripleAbGrp.add η1' (poly3TripleAbGrp.neg η2'))) := by
      have he := euler_d1_h1_h2_d2 (poly3TripleAbGrp.add η1' (poly3TripleAbGrp.neg η2'))
      have he2z : eulerH2 pZero = poly3TripleAbGrp.zero :=
        hom_zero (A := poly3AbGrp) (B := poly3TripleAbGrp) eulerH2 (deRhamRedHomotopy.h_add 2)
      rw [hd2_sub, he2z] at he
      have haz : poly3TripleAbGrp.add (drD1 (eulerH1 (poly3TripleAbGrp.add η1' (poly3TripleAbGrp.neg η2'))))
          poly3TripleAbGrp.zero = drD1 (eulerH1 (poly3TripleAbGrp.add η1' (poly3TripleAbGrp.neg η2'))) :=
        ab_add_zero poly3TripleAbGrp _
      rw [haz] at he
      exact he.symm
    apply Quotient.sound
    refine ⟨(pZero, eulerH1 (poly3TripleAbGrp.add η1 (poly3TripleAbGrp.neg η2))), ?_⟩
    apply Prod.ext
    · change poly3TripleAbGrp.add η1 (poly3TripleAbGrp.neg η2) =
             poly3TripleAbGrp.add poly3TripleAbGrp.zero
               (drD1 (eulerH1 (poly3TripleAbGrp.add η1 (poly3TripleAbGrp.neg η2))))
      rw [poly3Triple_zero_add]
      exact hη
    · change poly3RedAbGrp.add f1 (poly3RedAbGrp.neg f2) = poly3RedAbGrp.zero
      rw [hf1, hf2]
      exact poly3RedAbGrp.add_neg_cancel _
  · -- Surjective: for any `[F] ∈ HH_3`, take `c = [(eulerH2 F, 0)] ∈ HC_2`!
    intro y
    refine Quotient.inductionOn y fun a => ?_
    refine ⟨hcMk deRhamRedMixed 2 ⟨(eulerH2 a.val, ⟨pZero, rfl⟩), ?_⟩, ?_⟩
    · change poly3TripleAbGrp.add poly3TripleAbGrp.zero (drD0 pZero) = poly3TripleAbGrp.zero
      rw [poly3Triple_zero_add]
      exact hom_zero (A := poly3AbGrp) (B := poly3TripleAbGrp) drD0 (deRhamMixed.B_add 0)
    · apply congrArg (hhMk deRhamRedMixed 3)
      exact Subtype.ext (euler_d2_h2 a.val)

private def deRhamAugEta : MixedMorph (groundMixed ratAbGrp) deRhamMixed where
  f n := match n with
    | 0 => fun r => pMon r 0 0 0
    | 1 => fun _ => poly3TripleAbGrp.zero
    | 2 => fun _ => poly3TripleAbGrp.zero
    | 3 => fun _ => pZero
    | _ + 4 => fun _ => ()
  f_add n x y := by
    match n with
    | 0 =>
      let x' : Rat := x
      let y' : Rat := y
      apply Subtype.ext; funext a; funext b; funext c
      change (if a = 0 ∧ b = 0 ∧ c = 0 then x' + y' else 0) =
             (if a = 0 ∧ b = 0 ∧ c = 0 then x' else 0) + (if a = 0 ∧ b = 0 ∧ c = 0 then y' else 0)
      by_cases h : a = 0 ∧ b = 0 ∧ c = 0
      · simp [h]
      · simp only [h, ↓reduceIte]; exact (Rat.zero_add 0).symm
    | 1 => exact (poly3TripleAbGrp.zero_add _).symm
    | 2 => exact (poly3TripleAbGrp.zero_add _).symm
    | 3 => exact (poly3AbGrp.zero_add _).symm
    | _ + 4 => rfl
  f_b n x := by
    match n with
    | 0 =>
      apply Subtype.ext; funext a; funext b; funext c
      change (if a = 0 ∧ b = 0 ∧ c = 0 then (0 : Rat) else 0) = 0
      by_cases h : a = 0 ∧ b = 0 ∧ c = 0 <;> simp [h]
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => rfl
  f_B n x := by
    match n with
    | 0 =>
      let x' : Rat := x
      apply Prod.ext
      · apply Subtype.ext; funext a; funext b; funext c
        change (0 : Rat) = ((a + 1 : Nat) : Rat) * (if a + 1 = 0 ∧ b = 0 ∧ c = 0 then x' else 0)
        have hne : ¬ (a + 1 = 0 ∧ b = 0 ∧ c = 0) := by omega
        simp only [hne, ↓reduceIte, Rat.mul_zero]
      · apply Prod.ext
        · apply Subtype.ext; funext a; funext b; funext c
          change (0 : Rat) = ((b + 1 : Nat) : Rat) * (if a = 0 ∧ b + 1 = 0 ∧ c = 0 then x' else 0)
          have hne : ¬ (a = 0 ∧ b + 1 = 0 ∧ c = 0) := by omega
          simp only [hne, ↓reduceIte, Rat.mul_zero]
        · apply Subtype.ext; funext a; funext b; funext c
          change (0 : Rat) = ((c + 1 : Nat) : Rat) * (if a = 0 ∧ b = 0 ∧ c + 1 = 0 then x' else 0)
          have hne : ¬ (a = 0 ∧ b = 0 ∧ c + 1 = 0) := by omega
          simp only [hne, ↓reduceIte, Rat.mul_zero]
    | 1 => exact (hom_zero (A := poly3TripleAbGrp) (B := poly3TripleAbGrp) drD1 (deRhamMixed.B_add 1)).symm
    | 2 => exact (hom_zero (A := poly3TripleAbGrp) (B := poly3AbGrp) drD2 (deRhamMixed.B_add 2)).symm
    | _ + 3 => rfl

private def deRhamAugEps : MixedMorph deRhamMixed (groundMixed ratAbGrp) where
  f n := match n with
    | 0 => fun P => P.val 0 0 0
    | _ + 1 => fun _ => ()
  f_add n x y := by cases n <;> rfl
  f_b n x := by cases n <;> rfl
  f_B n x := by cases n <;> rfl

private theorem deRham_pillar3 :
    (∀ n : Nat, 4 ≤ n → ∀ x : HH deRhamMixed n, x = hhZero deRhamMixed n) ∧
    (∀ n : Nat, 3 ≤ n → ∀ x : HC deRhamRedMixed n, x = hcZero deRhamRedMixed n) ∧
    (Function.Injective (sbiB deRhamRedMixed 2) ∧ Function.Surjective (sbiB deRhamRedMixed 2)) ∧
    (∀ n : Nat, ∀ x : HC deRhamRedMixed (n + 2), sbiS deRhamRedMixed n x = hcZero deRhamRedMixed n) ∧
    (∀ m : Nat, ∃ c : HC deRhamMixed (2 * m), c ≠ hcZero deRhamMixed (2 * m)) ∧
    (∃ c : HC deRhamMixed 2, sbiS deRhamMixed 0 c ≠ hcZero deRhamMixed 0) ∧
    (¬ Function.Injective (sbiS deRhamMixed 0)) ∧
    (¬ Function.Surjective (sbiS deRhamMixed 0)) := by
  have haug := augmented_nonvanishing deRhamMixed ratAbGrp deRhamAugEta deRhamAugEps
    (fun n x => by
      cases n with
      | zero =>
        let x' : Rat := x
        change (if (0 : Nat) = 0 ∧ (0 : Nat) = 0 ∧ (0 : Nat) = 0 then x' else 0) = x'
        simp
      | succ _ => rfl)
    ⟨(1 : Rat), by change (1 : Rat) ≠ 0; decide⟩
  refine ⟨deRham_HH_ge4, deRhamRed_HC_ge3, deRhamRed_B2_bijective,
          goodwillie_S_zero deRhamRedMixed ⟨deRhamRedHomotopy⟩,
          fun m => (haug m).1, (haug 0).2, ?_, ?_⟩
  · -- `sbiS deRhamMixed 0` is NOT injective: `[(x dy^dz, 0)] ≠ 0` yet maps to `0`!
    intro hinj
    let η : Poly3 × Poly3 × Poly3 := (pMon 1 1 0 0, pZero, pZero)
    have hcyc : ccDiff deRhamMixed 1 (η, pZero) = (ccAbGrp deRhamMixed 1).zero := by
      change poly3TripleAbGrp.add poly3TripleAbGrp.zero (drD0 pZero) = poly3TripleAbGrp.zero
      rw [poly3Triple_zero_add]
      exact hom_zero (A := poly3AbGrp) (B := poly3TripleAbGrp) drD0 (deRhamMixed.B_add 0)
    have heqS : sbiS deRhamMixed 0 (hcMk deRhamMixed 2 ⟨(η, pZero), hcyc⟩) =
        sbiS deRhamMixed 0 (hcZero deRhamMixed 2) := rfl
    have heq := hinj heqS
    rcases (hcMk_eq_zero_iff deRhamMixed 2 ⟨(η, pZero), hcyc⟩).mp heq with ⟨⟨_, ω⟩, hω⟩
    have hη : η = drD1 ω := by
      have h1 := congrArg Prod.fst hω
      change η = poly3TripleAbGrp.add poly3TripleAbGrp.zero (drD1 ω) at h1
      rw [poly3Triple_zero_add] at h1
      exact h1
    have hd2 : drD2 η = pZero := by
      rw [hη]
      exact deRhamMixed.B_sq 1 ω
    have hval := congrArg (fun P : Poly3 => P.val 0 0 0) hd2
    change (((1 : Nat) : Rat) * (if (1 : Nat) = 1 ∧ (0 : Nat) = 0 ∧ (0 : Nat) = 0 then (1 : Rat) else 0) +
            ((1 : Nat) : Rat) * (0 : Rat)) + ((1 : Nat) : Rat) * (0 : Rat) = 0 at hval
    simp only [and_self, ↓reduceIte, Rat.mul_zero, Rat.add_zero] at hval
    have h10 : (1 : Rat) ≠ 0 := by decide
    have h1eq : ((1 : Nat) : Rat) * (1 : Rat) = 1 := Rat.mul_one 1
    rw [h1eq] at hval
    exact h10 hval
  · -- `sbiS deRhamMixed 0` is NOT surjective: `[x]` is not in `im(S_0)` because `d_0(x) = (1, 0, 0) ≠ 0`!
    intro hsurj
    rcases hsurj (hcMk deRhamMixed 0 (pMon 1 1 0 0)) with ⟨c, hc⟩
    have hB0 : drD0 (pMon 1 1 0 0) = poly3TripleAbGrp.zero :=
      (formal_S0_image deRhamMixed (fun _ _ => rfl) (pMon 1 1 0 0)).mp ⟨c, hc⟩
    have hval := congrArg (fun t : Poly3 × Poly3 × Poly3 => t.1.val 0 0 0) hB0
    change ((1 : Nat) : Rat) * (if (1 : Nat) = 1 ∧ (0 : Nat) = 0 ∧ (0 : Nat) = 0 then (1 : Rat) else 0) = 0 at hval
    simp only [and_self, ↓reduceIte] at hval
    have h1eq : ((1 : Nat) : Rat) * (1 : Rat) = 1 := Rat.mul_one 1
    rw [h1eq] at hval
    exact (by decide : (1 : Rat) ≠ 0) hval

/-! ### Pillar 4: Minimal Ginzburg 3-CY DG Algebra `Gamma(A_1, 0) = Q[t]` (`|t| = 2`) -/

private def a1RedHomotopy : MixedHomotopy a1GinzRedMixed where
  h n := match n with
    | 0 => fun _ => ()
    | 1 => fun _ => ()
    | k + 2 => fun (c : Rat) => if (k + 2) % 2 = 0 then (((k + 2) / 2 : Nat) : Rat)⁻¹ * c else (0 : Rat)
  h_add n x y := by
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      dsimp only
      by_cases h : (k + 2) % 2 = 0
      · simp only [h, ↓reduceIte]; exact Rat.mul_add _ _ _
      · simp only [h, ↓reduceIte]; exact (Rat.zero_add 0).symm
  bh_hb n _ := by
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      dsimp only
      by_cases h : (k + 2) % 2 = 0
      · simp only [h, ↓reduceIte]
        change (0 : Rat) + (((k + 2) / 2 : Nat) : Rat)⁻¹ * (0 : Rat) = 0
        rw [Rat.mul_zero]; exact Rat.zero_add 0
      · simp only [h, ↓reduceIte]; exact Rat.zero_add 0
  hB_zero _ := rfl
  Bh_hB n x := by
    match n with
    | 0 => rfl
    | 1 =>
      let x' : Rat := x
      change (0 : Rat) + (if (2 : Nat) % 2 = 0 then ((2 / 2 : Nat) : Rat)⁻¹ *
               (if (2 : Nat) % 2 = 0 then ((2 / 2 : Nat) : Rat) * x' else 0) else 0) = x'
      simp only [Nat.mod_self, ↓reduceIte, Rat.zero_add]
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by decide), Rat.one_mul]
    | k + 2 =>
      let x' : Rat := x
      dsimp only
      by_cases h : (k + 2) % 2 = 0
      · have hne : (k + 3) % 2 ≠ 0 := by omega
        have hpos : (k + 2) / 2 ≠ 0 := by omega
        change (if (k + 2) % 2 = 0 then (((k + 2) / 2 : Nat) : Rat) *
                 (if (k + 2) % 2 = 0 then (((k + 2) / 2 : Nat) : Rat)⁻¹ * x' else 0) else 0) +
               (if (k + 3) % 2 = 0 then (((k + 3) / 2 : Nat) : Rat)⁻¹ *
                 (if (k + 3) % 2 = 0 then (((k + 3) / 2 : Nat) : Rat) * x' else 0) else 0) = x'
        simp only [h, hne, ↓reduceIte, Rat.add_zero]
        rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_nat_ne_zero hpos), Rat.one_mul]
      · have hev : (k + 3) % 2 = 0 := by omega
        have hpos : (k + 3) / 2 ≠ 0 := by omega
        change (if (k + 2) % 2 = 0 then (((k + 2) / 2 : Nat) : Rat) *
                 (if (k + 2) % 2 = 0 then (((k + 2) / 2 : Nat) : Rat)⁻¹ * x' else 0) else 0) +
               (if (k + 3) % 2 = 0 then (((k + 3) / 2 : Nat) : Rat)⁻¹ *
                 (if (k + 3) % 2 = 0 then (((k + 3) / 2 : Nat) : Rat) * x' else 0) else 0) = x'
        simp only [h, hev, ↓reduceIte, Rat.zero_add]
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_nat_ne_zero hpos), Rat.one_mul]

private theorem a1_pillar4 :
    (∀ n : Nat, 2 ≤ n → ∃ x : HH a1GinzMixed n, x ≠ hhZero a1GinzMixed n) ∧
    (∀ n : Nat, ∀ x : HC a1GinzRedMixed (n + 2), sbiS a1GinzRedMixed n x = hcZero a1GinzRedMixed n) ∧
    (∃ c : HC a1GinzMixed 2, sbiS a1GinzMixed 0 c ≠ hcZero a1GinzMixed 0) ∧
    (Function.Surjective (sbiS a1GinzMixed 0)) ∧
    (¬ Function.Injective (sbiS a1GinzMixed 0)) := by
  refine ⟨?_, goodwillie_S_zero a1GinzRedMixed ⟨a1RedHomotopy⟩, ?_, ?_, ?_⟩
  · intro n hn
    match n with
    | 0 => omega
    | 1 => omega
    | k + 2 =>
      refine ⟨hhMk a1GinzMixed (k + 2) ⟨(1 : Rat), rfl⟩, ?_⟩
      intro h
      rcases (hhMk_eq_zero_iff a1GinzMixed (k + 2) ⟨(1 : Rat), rfl⟩).mp h with ⟨_, hz⟩
      exact (by decide : (1 : Rat) ≠ 0) hz
  · refine ⟨hcMk a1GinzMixed 2 ⟨((0 : Rat), (1 : Rat)), rfl⟩, ?_⟩
    intro h
    rcases (hcMk_eq_zero_iff a1GinzMixed 0 (1 : Rat)).mp h with ⟨_, hz⟩
    exact (by decide : (1 : Rat) ≠ 0) hz
  · intro y
    refine Quotient.inductionOn y fun r => ?_
    exact ⟨hcMk a1GinzMixed 2 ⟨((0 : Rat), r), rfl⟩, rfl⟩
  · intro hinj
    have heqS : sbiS a1GinzMixed 0 (hcMk a1GinzMixed 2 ⟨((1 : Rat), (0 : Rat)), rfl⟩) =
        sbiS a1GinzMixed 0 (hcZero a1GinzMixed 2) := rfl
    have heq := hinj heqS
    rcases (hcMk_eq_zero_iff a1GinzMixed 2 ⟨((1 : Rat), (0 : Rat)), rfl⟩).mp heq with ⟨⟨_, _⟩, hz⟩
    have h1 := congrArg Prod.fst hz
    change (1 : Rat) = (0 : Rat) + (0 : Rat) at h1
    rw [Rat.zero_add] at h1
    exact (by decide : (1 : Rat) ≠ 0) h1

/-! ## Section 5: Final Assembly -/

private theorem main_proof :
    (∀ M : MixedComplex,
      (Function.Injective (sbiI M 0) ∧ Function.Surjective (sbiI M 0)) ∧
      (∀ n : Nat, ∀ x : HC M (n + 2), sbiS M n x = hcZero M n ↔ ∃ y : HH M (n + 2), sbiI M (n + 2) y = x) ∧
      (∀ n : Nat, ∀ x : HC M n, sbiB M n x = hhZero M (n + 1) ↔ ∃ y : HC M (n + 2), sbiS M n y = x) ∧
      (∀ n : Nat, ∀ x : HH M (n + 1), sbiI M (n + 1) x = hcZero M (n + 1) ↔ ∃ y : HC M n, sbiB M n y = x)) ∧
    (∀ (M : MixedComplex), Nonempty (MixedHomotopy M) →
      ∀ n : Nat, ∀ x : HC M (n + 2), sbiS M n x = hcZero M n) ∧
    (∀ (M : MixedComplex) (K : AbGrp) (η : MixedMorph (groundMixed K) M)
       (ε : MixedMorph M (groundMixed K)),
      (∀ n x, ε.f n (η.f n x) = x) →
      (∃ k : K.G, k ≠ K.zero) →
      ∀ m : Nat,
        (∃ c : HC M (2 * m), c ≠ hcZero M (2 * m)) ∧
        (∃ c : HC M (2 * m + 2), sbiS M (2 * m) c ≠ hcZero M (2 * m))) ∧
    (∀ M : MixedComplex,
      (∀ n x, M.b n x = (M.deg n).zero) →
      ∀ f : (M.deg 0).G,
        (∃ c : HC M 2, sbiS M 0 c = hcMk M 0 f) ↔ M.B 0 f = (M.deg 1).zero) ∧
    ((∀ a : GFree, gEquiv (ginzDiff (ginzDiff a)) []) ∧
     (∀ P : Poly3, ∃ a : GFree, gHomog 0 a ∧ abelMap a = P) ∧
     (∀ a : GFree, gHomog 0 a →
       (abelMap a = pZero ↔ ∃ b : GFree, gHomog 1 b ∧ gEquiv a (ginzDiff b)))) ∧
    ((∀ n : Nat, 4 ≤ n → ∀ x : HH deRhamMixed n, x = hhZero deRhamMixed n) ∧
     (∀ n : Nat, 3 ≤ n → ∀ x : HC deRhamRedMixed n, x = hcZero deRhamRedMixed n) ∧
     (Function.Injective (sbiB deRhamRedMixed 2) ∧ Function.Surjective (sbiB deRhamRedMixed 2)) ∧
     (∀ n : Nat, ∀ x : HC deRhamRedMixed (n + 2), sbiS deRhamRedMixed n x = hcZero deRhamRedMixed n) ∧
     (∀ m : Nat, ∃ c : HC deRhamMixed (2 * m), c ≠ hcZero deRhamMixed (2 * m)) ∧
     (∃ c : HC deRhamMixed 2, sbiS deRhamMixed 0 c ≠ hcZero deRhamMixed 0) ∧
     (¬ Function.Injective (sbiS deRhamMixed 0)) ∧
     (¬ Function.Surjective (sbiS deRhamMixed 0))) ∧
    ((∀ n : Nat, 2 ≤ n → ∃ x : HH a1GinzMixed n, x ≠ hhZero a1GinzMixed n) ∧
     (∀ n : Nat, ∀ x : HC a1GinzRedMixed (n + 2), sbiS a1GinzRedMixed n x = hcZero a1GinzRedMixed n) ∧
     (∃ c : HC a1GinzMixed 2, sbiS a1GinzMixed 0 c ≠ hcZero a1GinzMixed 0) ∧
     (Function.Surjective (sbiS a1GinzMixed 0)) ∧
     (¬ Function.Injective (sbiS a1GinzMixed 0))) :=
  ⟨fun M => ⟨sbiI_zero_bijective M, sbi_exact_HC_succ2 M, sbi_exact_HC M, sbi_exact_HH M⟩,
   goodwillie_S_zero,
   augmented_nonvanishing,
   formal_S0_image,
   ⟨ginzDiff_sq, abelMap_surj, ginz_H0_kernel⟩,
   deRham_pillar3,
   a1_pillar4⟩

end OMA.P_mo_100670

theorem OMA.solution : type_of% @OMA.S_mo_100670.main := OMA.P_mo_100670.main_proof
