import OMAStatements.S_mo_137438

namespace OMA.S_mo_137438

/-!
# Proof of `mo-137438` (Coarse Moduli Spaces of Quotient Stacks)

Purely constructive proof (zero `Classical.choice`, `[propext, Quot.sound]` only) of all four parts:
1. Universal coarse moduli space `CoarseModuli A` (Keel-Mori categorical quotient) & stabilizer conjugation.
2. `G`-linearization 1-cocycles, character twists, ratio cocycles, and invariant-section coboundaries.
3. GIT orbit-separation iff injectivity of the induced moduli morphism.
4. Separated Deligne-Mumford quotient stack `[𝔸¹ / μ₂]` and its coarse moduli map `x ↦ x²`.
-/

private theorem grp_mul_right_inv {G V : Type} (A : GroupAction G V) (g : G) :
    A.mul g (A.inv g) = A.one := by
  have h1 : A.mul (A.inv g) (A.mul g (A.inv g)) = A.inv g := by
    rw [← A.mul_assoc, A.mul_left_inv, A.one_mul]
  calc
    A.mul g (A.inv g)
        = A.mul A.one (A.mul g (A.inv g)) := (A.one_mul _).symm
    _ = A.mul (A.mul (A.inv (A.inv g)) (A.inv g)) (A.mul g (A.inv g)) := by
          rw [A.mul_left_inv]
    _ = A.mul (A.inv (A.inv g)) (A.mul (A.inv g) (A.mul g (A.inv g))) :=
          A.mul_assoc _ _ _
    _ = A.mul (A.inv (A.inv g)) (A.inv g) := by rw [h1]
    _ = A.one := A.mul_left_inv _

private theorem coarseProj_categorical {G V : Type} (A : GroupAction G V) :
    isCategoricalQuotient A (coarseProj A) := by
  refine ⟨?_, ?_⟩
  · intro g x
    exact Quotient.sound ⟨A.inv g, by rw [← A.act_mul, A.mul_left_inv, A.act_one]⟩
  · intro Z f hf
    let fbar : CoarseModuli A → Z :=
      fun m => Quotient.liftOn m f (fun x y ⟨g, hg⟩ => by rw [← hg, hf g x])
    refine ⟨fbar, fun _ => rfl, ?_⟩
    intro g hg
    funext m
    exact Quotient.inductionOn m (fun x => hg x)

private theorem part1 (G V : Type) (A : GroupAction G V) :
    (∀ x, stab A x A.one) ∧
    (∀ x g h, stab A x g → stab A x h → stab A x (A.mul g h)) ∧
    (∀ x g, stab A x g → stab A x (A.inv g)) ∧
    (∀ x y h g, A.act h x = y →
      (stab A y g ↔ stab A x (A.mul (A.inv h) (A.mul g h)))) ∧
    (∀ x y, coarseProj A x = coarseProj A y ↔ orbitRel A x y) ∧
    isCategoricalQuotient A (coarseProj A) ∧
    (∀ (M : Type) (π : V → M), isCategoricalQuotient A π →
      ∃ φ : CoarseModuli A → M,
        ((∀ x, φ (coarseProj A x) = π x) ∧
         (∀ m1 m2, φ m1 = φ m2 → m1 = m2) ∧
         (∀ y, ∃ m, φ m = y)) ∧
        ∀ φ' : CoarseModuli A → M, (∀ x, φ' (coarseProj A x) = π x) → φ' = φ) := by
  have hcat := coarseProj_categorical A
  refine ⟨?_, ?_, ?_, ?_, ?_, hcat, ?_⟩
  · intro x
    exact A.act_one x
  · intro x g h hg hh
    unfold stab at hg hh ⊢
    rw [A.act_mul, hh, hg]
  · intro x g hg
    unfold stab at hg ⊢
    calc
      A.act (A.inv g) x = A.act (A.inv g) (A.act g x) := congrArg (A.act (A.inv g)) hg.symm
      _ = A.act (A.mul (A.inv g) g) x := (A.act_mul _ _ _).symm
      _ = A.act A.one x := by rw [A.mul_left_inv]
      _ = x := A.act_one x
  · intro x y h g hxy
    unfold stab
    constructor
    · intro hgy
      rw [A.act_mul, A.act_mul, hxy, hgy, ← hxy, ← A.act_mul, A.mul_left_inv, A.act_one]
    · intro hconj
      calc
        A.act g y = A.act g (A.act h x) := congrArg (A.act g) hxy.symm
        _ = A.act A.one (A.act g (A.act h x)) := (A.act_one _).symm
        _ = A.act (A.mul h (A.inv h)) (A.act g (A.act h x)) := by rw [grp_mul_right_inv A h]
        _ = A.act h (A.act (A.inv h) (A.act g (A.act h x))) := A.act_mul _ _ _
        _ = A.act h (A.act (A.mul (A.inv h) (A.mul g h)) x) := by
              rw [A.act_mul, A.act_mul]
        _ = A.act h x := congrArg (A.act h) hconj
        _ = y := hxy
  · intro x y
    constructor
    · intro heq
      exact Quotient.exact heq
    · intro hrel
      exact Quotient.sound hrel
  · intro M π hM
    rcases hcat.2 M π hM.1 with ⟨φ, hφ_comm, hφ_uniq⟩
    rcases hM.2 (CoarseModuli A) (coarseProj A) hcat.1 with ⟨ψ, hψ_comm, hψ_uniq⟩
    have hψφ : ∀ m : CoarseModuli A, ψ (φ m) = m := by
      have hcomp_eq : (fun m => ψ (φ m)) = id := by
        rcases hcat.2 (CoarseModuli A) (coarseProj A) hcat.1 with ⟨u, _, hu_uniq⟩
        have h1 : (fun m => ψ (φ m)) = u := hu_uniq _ (fun x => by rw [hφ_comm x, hψ_comm x])
        have h2 : id = u := hu_uniq id (fun _ => rfl)
        exact h1.trans h2.symm
      intro m
      exact congrFun hcomp_eq m
    have hφψ : ∀ y : M, φ (ψ y) = y := by
      have hcomp_eq : (fun y => φ (ψ y)) = id := by
        rcases hM.2 M π hM.1 with ⟨u, _, hu_uniq⟩
        have h1 : (fun y => φ (ψ y)) = u := hu_uniq _ (fun x => by rw [hψ_comm x, hφ_comm x])
        have h2 : id = u := hu_uniq id (fun _ => rfl)
        exact h1.trans h2.symm
      intro y
      exact congrFun hcomp_eq y
    refine ⟨φ, ⟨hφ_comm, ?_, ?_⟩, ?_⟩
    · intro m1 m2 heq
      calc
        m1 = ψ (φ m1) := (hψφ m1).symm
        _ = ψ (φ m2) := congrArg ψ heq
        _ = m2 := hψφ m2
    · intro y
      exact ⟨ψ y, hφψ y⟩
    · intro φ' hφ'
      exact hφ_uniq φ' hφ'

private theorem ug_mul_one {U : Type} (UG : AbelianUnitGroup U) (a : U) :
    UG.mul a UG.one = a := by
  rw [UG.mul_comm, UG.one_mul]

private theorem ug_mul_right_inv {U : Type} (UG : AbelianUnitGroup U) (a : U) :
    UG.mul a (UG.inv a) = UG.one := by
  rw [UG.mul_comm, UG.mul_left_inv]

private theorem ug_inv_one {U : Type} (UG : AbelianUnitGroup U) :
    UG.inv UG.one = UG.one := by
  calc
    UG.inv UG.one = UG.mul (UG.inv UG.one) UG.one := (ug_mul_one UG _).symm
    _ = UG.one := UG.mul_left_inv UG.one

private theorem ug_inv_mul {U : Type} (UG : AbelianUnitGroup U) (a b : U) :
    UG.inv (UG.mul a b) = UG.mul (UG.inv a) (UG.inv b) := by
  have hprod : UG.mul (UG.mul (UG.inv a) (UG.inv b)) (UG.mul a b) = UG.one := by
    rw [UG.mul_assoc (UG.inv a) (UG.inv b), ← UG.mul_assoc (UG.inv b) a b]
    rw [UG.mul_comm (UG.inv b) a, UG.mul_assoc a (UG.inv b) b, UG.mul_left_inv, ug_mul_one UG]
    exact UG.mul_left_inv a
  calc
    UG.inv (UG.mul a b)
        = UG.mul UG.one (UG.inv (UG.mul a b)) := (UG.one_mul _).symm
    _ = UG.mul (UG.mul (UG.mul (UG.inv a) (UG.inv b)) (UG.mul a b)) (UG.inv (UG.mul a b)) := by
          rw [hprod]
    _ = UG.mul (UG.mul (UG.inv a) (UG.inv b)) (UG.mul (UG.mul a b) (UG.inv (UG.mul a b))) :=
          UG.mul_assoc _ _ _
    _ = UG.mul (UG.mul (UG.inv a) (UG.inv b)) UG.one := by rw [ug_mul_right_inv UG]
    _ = UG.mul (UG.inv a) (UG.inv b) := ug_mul_one UG _

private theorem ug_four_rearr {U : Type} (UG : AbelianUnitGroup U) (a b c d : U) :
    UG.mul (UG.mul a b) (UG.mul c d) = UG.mul (UG.mul a c) (UG.mul b d) := by
  rw [UG.mul_assoc a b, ← UG.mul_assoc b c d, UG.mul_comm b c, UG.mul_assoc c b d, ← UG.mul_assoc a c]

private theorem part2 (G V U : Type) (A : GroupAction G V) (UG : AbelianUnitGroup U) :
    (∀ lam chi, isLinearization A UG lam → isCharacter A UG chi →
      isLinearization A UG (twistLin UG lam chi)) ∧
    (∀ lam1 lam2, isLinearization A UG lam1 → isLinearization A UG lam2 →
      isLinearization A UG (ratioLin UG lam1 lam2)) ∧
    (∀ lam1 lam2 (x0 : V), isLinearization A UG lam1 → isLinearization A UG lam2 →
      (∀ g x y, ratioLin UG lam1 lam2 g x = ratioLin UG lam1 lam2 g y) →
      isCharacter A UG (fun g => ratioLin UG lam1 lam2 g x0)) ∧
    (∀ s, isLinearization A UG (coboundaryLin A UG s)) ∧
    (∀ (lam : G → V → U) (s : V → U), (∀ g x, UG.mul (lam g x) (s x) = s (A.act g x)) ↔
      ∀ g x, lam g x = coboundaryLin A UG s g x) := by
  have hratio : ∀ lam1 lam2, isLinearization A UG lam1 → isLinearization A UG lam2 →
      isLinearization A UG (ratioLin UG lam1 lam2) := by
    intro lam1 lam2 h1 h2
    refine ⟨?_, ?_⟩
    · intro x
      unfold ratioLin
      rw [h1.1 x, h2.1 x, ug_inv_one UG, UG.one_mul]
    · intro g h x
      unfold ratioLin
      rw [h1.2 g h x, h2.2 g h x, ug_inv_mul UG]
      exact ug_four_rearr UG _ _ _ _
  refine ⟨?_, hratio, ?_, ?_, ?_⟩
  · intro lam chi hlam hchi
    refine ⟨?_, ?_⟩
    · intro x
      unfold twistLin
      rw [hchi.1, hlam.1 x, UG.one_mul]
    · intro g h x
      unfold twistLin
      rw [hchi.2 g h, hlam.2 g h x]
      exact ug_four_rearr UG _ _ _ _
  · intro lam1 lam2 x0 h1 h2 hconst
    have hlin := hratio lam1 lam2 h1 h2
    refine ⟨hlin.1 x0, ?_⟩
    intro g h
    dsimp only; rw [hlin.2 g h x0, hconst g (A.act h x0) x0]
  · intro s
    refine ⟨?_, ?_⟩
    · intro x
      unfold coboundaryLin
      rw [A.act_one, ug_mul_right_inv UG]
    · intro g h x
      unfold coboundaryLin
      rw [A.act_mul]
      rw [UG.mul_assoc (s (A.act g (A.act h x))), ← UG.mul_assoc (UG.inv (s (A.act h x)))]
      rw [UG.mul_left_inv, UG.one_mul]
  · intro lam s
    constructor
    · intro hinv g x
      unfold coboundaryLin
      calc
        lam g x = UG.mul (lam g x) UG.one := (ug_mul_one UG _).symm
        _ = UG.mul (lam g x) (UG.mul (s x) (UG.inv (s x))) := by rw [ug_mul_right_inv UG]
        _ = UG.mul (UG.mul (lam g x) (s x)) (UG.inv (s x)) := (UG.mul_assoc _ _ _).symm
        _ = UG.mul (s (A.act g x)) (UG.inv (s x)) := by rw [hinv g x]
    · intro hcob g x
      rw [hcob g x]
      unfold coboundaryLin
      rw [UG.mul_assoc, UG.mul_left_inv, ug_mul_one UG]

private theorem part3 (G V I Z : Type) (A : GroupAction G V) (F : I → V → Z)
    (hF : ∀ i, isGInvariant A (F i)) :
    separatesOrbits A F ↔
      ∀ m1 m2 : CoarseModuli A,
        inducedModuliMap A F hF m1 = inducedModuliMap A F hF m2 → m1 = m2 := by
  constructor
  · intro hsep m1 m2
    refine Quotient.inductionOn m1 (fun x => ?_)
    refine Quotient.inductionOn m2 (fun y => ?_)
    intro heq'
    apply Quotient.sound
    apply hsep x y
    intro i
    exact congrFun heq' i
  · intro hinj x y hxy
    have heq : inducedModuliMap A F hF (coarseProj A x) = inducedModuliMap A F hF (coarseProj A y) := by
      funext i
      exact hxy i
    exact Quotient.exact (hinj (coarseProj A x) (coarseProj A y) heq)

private theorem int_sq_eq_sq_iff (x y : Int) (h : x * x = y * y) : y = x ∨ y = -x := by
  have hprod : (x - y) * (x + y) = 0 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, h]
    rw [Int.mul_comm y x, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc (y * y), ← Int.add_assoc (x * y) (-(x * y)), Int.add_right_neg, Int.zero_add]
    exact Int.add_right_neg (y * y)
  cases Int.mul_eq_zero.mp hprod with
  | inl hsub =>
    left
    exact (Int.sub_eq_zero.mp hsub).symm
  | inr hadd =>
    right
    calc
      y = 0 + y := (Int.zero_add y).symm
      _ = (-x + x) + y := by rw [Int.add_left_neg]
      _ = -x + (x + y) := Int.add_assoc _ _ _
      _ = -x + 0 := by rw [hadd]
      _ = -x := Int.add_zero _

private theorem part4 :
    (stab signAction 0 false ∧ stab signAction 0 true) ∧
    (∀ x : Int, x ≠ 0 → ∀ g : Bool, stab signAction x g ↔ g = false) ∧
    isGInvariant signAction (fun x => x * x) ∧
    separatesOrbits signAction (fun (_ : Unit) (x : Int) => x * x) ∧
    (∀ (hF : ∀ _ : Unit, isGInvariant signAction (fun x => x * x))
        (m1 m2 : CoarseModuli signAction),
      inducedModuliMap signAction (fun _ x => x * x) hF m1 =
        inducedModuliMap signAction (fun _ x => x * x) hF m2 → m1 = m2) := by
  have hinv : isGInvariant signAction (fun x => x * x) := by
    intro g x
    cases g with
    | false => rfl
    | true => exact Int.neg_mul_neg x x
  have hsep : separatesOrbits signAction (fun (_ : Unit) (x : Int) => x * x) := by
    intro x y hxy
    have hsq : x * x = y * y := hxy ()
    cases int_sq_eq_sq_iff x y hsq with
    | inl h1 => exact ⟨false, h1.symm⟩
    | inr h2 => exact ⟨true, h2.symm⟩
  refine ⟨⟨rfl, rfl⟩, ?_, hinv, hsep, ?_⟩
  · intro x hx g
    cases g with
    | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | true =>
      constructor
      · intro hst
        have h2x : x + x = 0 := by
          have h1 : -x = x := hst
          calc
            x + x = -x + x := congrArg (· + x) h1.symm
            _ = 0 := Int.add_left_neg x
        have hmul : (2 : Int) * x = 0 := by
          calc
            (2 : Int) * x = (1 + 1) * x := rfl
            _ = 1 * x + 1 * x := Int.add_mul 1 1 x
            _ = x + x := by rw [Int.one_mul]
            _ = 0 := h2x
        cases Int.mul_eq_zero.mp hmul with
        | inl h2 => exact False.elim ((by decide : (2 : Int) ≠ 0) h2)
        | inr hx0 => exact False.elim (hx hx0)
      · intro htf
        exact False.elim (Bool.noConfusion htf)
  · intro hF
    exact (part3 Bool Int Unit Int signAction (fun _ x => x * x) hF).mp hsep

end OMA.S_mo_137438

theorem OMA.solution : type_of% @OMA.S_mo_137438.main :=
  ⟨OMA.S_mo_137438.part1, OMA.S_mo_137438.part2, OMA.S_mo_137438.part3, OMA.S_mo_137438.part4⟩
