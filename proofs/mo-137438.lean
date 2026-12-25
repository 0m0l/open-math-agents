import OMAStatements.S_mo_137438
import Mathlib.Tactic.Ring

namespace OMA.S_mo_137438_Proof

open OMA.S_mo_137438

private lemma part1 (G V : Type) (A : GroupAction G V) :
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
  have hproj_eq : ∀ x y, coarseProj A x = coarseProj A y ↔ orbitRel A x y :=
    fun x y => Quotient.eq (r := orbitSetoid A)
  have hcat : isCategoricalQuotient A (coarseProj A) := by
    refine ⟨fun g x => Quotient.sound (s := orbitSetoid A) ⟨A.inv g, by
      rw [← A.act_mul, A.mul_left_inv, A.act_one]⟩, fun Z f hf => ?_⟩
    refine ⟨fun m => Quotient.liftOn m f (fun _ _ ⟨g, hg⟩ => by rw [← hg, hf g _]),
      fun _ => rfl, fun g hg => ?_⟩
    funext m
    refine Quotient.inductionOn m (fun x => hg x)
  refine ⟨fun x => A.act_one x,
          fun x g h hg hh => by simp only [stab] at hg hh ⊢; rw [A.act_mul, hh, hg],
          fun x g hg => by
            simp only [stab] at hg ⊢
            calc A.act (A.inv g) x = A.act (A.inv g) (A.act g x) := by rw [hg]
              _ = A.act (A.mul (A.inv g) g) x := (A.act_mul _ _ _).symm
              _ = x := by rw [A.mul_left_inv, A.act_one],
          fun x y h g hh => ?_,
          hproj_eq,
          hcat,
          fun M π hπ => ?_⟩
  · subst hh
    constructor
    · intro hg
      simp only [stab] at hg ⊢
      rw [A.act_mul, A.act_mul, hg, ← A.act_mul, A.mul_left_inv, A.act_one]
    · intro hg
      simp only [stab] at hg ⊢
      calc A.act g (A.act h x) = A.act (A.mul (A.mul h (A.inv h)) (A.mul g h)) x := by
            have hmul_inv : A.mul h (A.inv h) = A.one := by
              have h1 : A.mul (A.inv (A.inv h)) (A.mul (A.inv h) (A.mul h (A.inv h))) =
                  A.mul (A.inv (A.inv h)) (A.inv h) := by
                rw [← A.mul_assoc (A.inv h) h (A.inv h), A.mul_left_inv, A.one_mul]
              rw [← A.mul_assoc, A.mul_left_inv, A.one_mul] at h1
              exact h1
            rw [hmul_inv, A.one_mul, A.act_mul]
        _ = A.act h (A.act (A.mul (A.inv h) (A.mul g h)) x) := by
            rw [A.mul_assoc, A.act_mul]
        _ = A.act h x := by rw [hg]
  · rcases hcat.2 M π hπ.1 with ⟨φ, hφ, hφ_uniq⟩
    rcases hπ.2 (CoarseModuli A) (coarseProj A) hcat.1 with ⟨ψ, hψ, _⟩
    have hψφ : ∀ m, ψ (φ m) = m := by
      have hcomp : (fun m => ψ (φ m)) = id := by
        rcases hcat.2 (CoarseModuli A) (coarseProj A) hcat.1 with ⟨_, _, hid⟩
        have h1 := hid (fun m => ψ (φ m)) (fun x => by rw [hφ x, hψ x])
        have h2 := hid id (fun _ => rfl)
        exact h1.trans h2.symm
      intro m
      exact congrFun hcomp m
    have hφψ : ∀ y, φ (ψ y) = y := by
      have hcomp : (fun y => φ (ψ y)) = id := by
        rcases hπ.2 M π hπ.1 with ⟨_, _, hid⟩
        have h1 := hid (fun y => φ (ψ y)) (fun x => by rw [hψ x, hφ x])
        have h2 := hid id (fun _ => rfl)
        exact h1.trans h2.symm
      intro y
      exact congrFun hcomp y
    refine ⟨φ, ⟨hφ, fun m1 m2 heq => by rw [← hψφ m1, ← hψφ m2, heq],
      fun y => ⟨ψ y, hφψ y⟩⟩, hφ_uniq⟩

private lemma ug_mul_one {U : Type} (UG : AbelianUnitGroup U) (a : U) :
    UG.mul a UG.one = a := by
  rw [UG.mul_comm, UG.one_mul]

private lemma ug_mul_right_inv {U : Type} (UG : AbelianUnitGroup U) (a : U) :
    UG.mul a (UG.inv a) = UG.one := by
  rw [UG.mul_comm, UG.mul_left_inv]

private lemma ug_inv_one {U : Type} (UG : AbelianUnitGroup U) :
    UG.inv UG.one = UG.one := by
  calc UG.inv UG.one = UG.mul (UG.inv UG.one) UG.one := (ug_mul_one UG _).symm
    _ = UG.one := UG.mul_left_inv UG.one

private lemma ug_inv_mul {U : Type} (UG : AbelianUnitGroup U) (a b : U) :
    UG.inv (UG.mul a b) = UG.mul (UG.inv a) (UG.inv b) := by
  have h1 : UG.mul (UG.mul (UG.inv a) (UG.inv b)) (UG.mul a b) = UG.one := by
    rw [UG.mul_assoc (UG.inv a), ← UG.mul_assoc (UG.inv b) a b,
        UG.mul_comm (UG.inv b) a, UG.mul_assoc a (UG.inv b) b,
        UG.mul_left_inv, ug_mul_one, UG.mul_left_inv]
  calc UG.inv (UG.mul a b)
      = UG.mul UG.one (UG.inv (UG.mul a b)) := (UG.one_mul _).symm
    _ = UG.mul (UG.mul (UG.mul (UG.inv a) (UG.inv b)) (UG.mul a b)) (UG.inv (UG.mul a b)) := by
        rw [h1]
    _ = UG.mul (UG.mul (UG.inv a) (UG.inv b)) (UG.mul (UG.mul a b) (UG.inv (UG.mul a b))) :=
        UG.mul_assoc _ _ _
    _ = UG.mul (UG.inv a) (UG.inv b) := by rw [ug_mul_right_inv, ug_mul_one]

private lemma part2 (G V U : Type) (A : GroupAction G V) (UG : AbelianUnitGroup U) :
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
    intro lam1 lam2 ⟨h1_one, h1_mul⟩ ⟨h2_one, h2_mul⟩
    refine ⟨fun x => by simp only [ratioLin, h1_one, h2_one, ug_inv_one, UG.one_mul],
      fun g h x => ?_⟩
    simp only [ratioLin, h1_mul, h2_mul, ug_inv_mul]
    rw [UG.mul_assoc, ← UG.mul_assoc (lam1 h x) (UG.inv (lam2 g (A.act h x))),
        UG.mul_comm (lam1 h x) (UG.inv (lam2 g (A.act h x))),
        UG.mul_assoc (UG.inv (lam2 g (A.act h x))), ← UG.mul_assoc]
  refine ⟨?_, hratio, ?_, ?_, ?_⟩
  · intro lam chi ⟨hl_one, hl_mul⟩ ⟨hc_one, hc_mul⟩
    refine ⟨fun x => by simp only [twistLin, hc_one, hl_one, UG.one_mul], fun g h x => ?_⟩
    simp only [twistLin, hc_mul, hl_mul]
    rw [UG.mul_assoc, ← UG.mul_assoc (chi h) (lam g (A.act h x)),
        UG.mul_comm (chi h) (lam g (A.act h x)),
        UG.mul_assoc (lam g (A.act h x)), ← UG.mul_assoc]
  · intro lam1 lam2 x0 h1 h2 hconst
    rcases hratio lam1 lam2 h1 h2 with ⟨hr_one, hr_mul⟩
    refine ⟨hr_one x0, fun g h => ?_⟩
    dsimp only
    rw [hr_mul g h x0, hconst g (A.act h x0) x0]
  · intro s
    refine ⟨fun x => by simp only [coboundaryLin, A.act_one, ug_mul_right_inv], fun g h x => ?_⟩
    simp only [coboundaryLin, A.act_mul]
    rw [UG.mul_assoc, ← UG.mul_assoc (UG.inv (s (A.act h x))) (s (A.act h x)),
        UG.mul_left_inv, UG.one_mul]
  · intro lam s
    constructor
    · intro h g x
      calc lam g x = UG.mul (lam g x) UG.one := (ug_mul_one UG _).symm
        _ = UG.mul (lam g x) (UG.mul (s x) (UG.inv (s x))) := by rw [ug_mul_right_inv]
        _ = UG.mul (UG.mul (lam g x) (s x)) (UG.inv (s x)) := (UG.mul_assoc _ _ _).symm
        _ = coboundaryLin A UG s g x := by rw [h g x]; rfl
    · intro h g x
      rw [h g x]
      simp only [coboundaryLin]
      rw [UG.mul_assoc, UG.mul_left_inv, ug_mul_one]

private lemma part3 (G V I Z : Type) (A : GroupAction G V) (F : I → V → Z)
    (hF : ∀ i, isGInvariant A (F i)) :
    separatesOrbits A F ↔
      ∀ m1 m2 : CoarseModuli A,
        inducedModuliMap A F hF m1 = inducedModuliMap A F hF m2 → m1 = m2 := by
  constructor
  · intro hsep m1 m2 heq
    refine Quotient.inductionOn₂ m1 m2 (fun x y h => ?_) heq
    apply Quotient.sound (s := orbitSetoid A)
    apply hsep x y
    intro i
    exact congrFun h i
  · intro hinj x y hxy
    have heq : inducedModuliMap A F hF (coarseProj A x) =
        inducedModuliMap A F hF (coarseProj A y) := by
      funext i
      exact hxy i
    exact (Quotient.eq (r := orbitSetoid A)).1 (hinj _ _ heq)

private lemma part4 :
    (stab signAction 0 false ∧ stab signAction 0 true) ∧
    (∀ x : Int, x ≠ 0 → ∀ g : Bool, stab signAction x g ↔ g = false) ∧
    isGInvariant signAction (fun x => x * x) ∧
    separatesOrbits signAction (fun (_ : Unit) (x : Int) => x * x) ∧
    (∀ (hF : ∀ _ : Unit, isGInvariant signAction (fun x => x * x))
        (m1 m2 : CoarseModuli signAction),
      inducedModuliMap signAction (fun _ x => x * x) hF m1 =
        inducedModuliMap signAction (fun _ x => x * x) hF m2 → m1 = m2) := by
  have hsep : separatesOrbits signAction (fun (_ : Unit) (x : Int) => x * x) := by
    intro x y h
    have hsq : x * x = y * y := h ()
    have hfac : (x - y) * (x + y) = 0 := by
      have : (x - y) * (x + y) = x * x - y * y := by ring
      omega
    rcases Int.mul_eq_zero.mp hfac with h1 | h2
    · exact ⟨false, by dsimp [signAction]; omega⟩
    · exact ⟨true, by dsimp [signAction]; omega⟩
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, hsep, ?_⟩
  · intro x hx g
    cases g
    · simp [stab, signAction]
    · simp [stab, signAction]; omega
  · intro g x
    cases g <;> simp [signAction]
  · intro hF
    exact (part3 Bool Int Unit Int signAction (fun _ x => x * x) hF).1 hsep

end OMA.S_mo_137438_Proof

theorem OMA.solution : type_of% @OMA.S_mo_137438.main :=
  ⟨OMA.S_mo_137438_Proof.part1,
   OMA.S_mo_137438_Proof.part2,
   OMA.S_mo_137438_Proof.part3,
   OMA.S_mo_137438_Proof.part4⟩
