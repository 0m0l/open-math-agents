import OMAStatements.S_mo_324983

namespace Mo324983Proof

open OMA.S_mo_324983

/-! ### Basic Abelian Group Helpers -/

theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem ab_add_right_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

theorem ab_add_left_cancel (A : AbGrp) {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  calc
    b = A.add A.zero b := (A.zero_add b).symm
    _ = A.add (A.add (A.neg a) a) b := by rw [A.add_left_neg]
    _ = A.add (A.neg a) (A.add a b) := A.add_assoc _ _ _
    _ = A.add (A.neg a) (A.add a c) := by rw [h]
    _ = A.add (A.add (A.neg a) a) c := (A.add_assoc _ _ _).symm
    _ = A.add A.zero c := by rw [A.add_left_neg]
    _ = c := A.zero_add c

theorem ab_add_right_cancel (A : AbGrp) {a b c : A.Carrier} (h : A.add a c = A.add b c) : a = b := by
  rw [A.add_comm a c, A.add_comm b c] at h
  exact ab_add_left_cancel A h

theorem ab_add_neg_cancel_right (A : AbGrp) (a b : A.Carrier) :
    A.add (A.add a b) (A.neg b) = a := by
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero]

theorem ab_neg_add_cancel_right (A : AbGrp) (a b : A.Carrier) :
    A.add (A.add a (A.neg b)) b = a := by
  rw [A.add_assoc, A.add_left_neg, ab_add_zero]

theorem ab_eq_of_sub_eq_zero (A : AbGrp) {a b : A.Carrier} (h : A.add a (A.neg b) = A.zero) :
    a = b := by
  have h1 : A.add (A.add a (A.neg b)) b = A.add A.zero b := congrArg (fun u => A.add u b) h
  rw [ab_neg_add_cancel_right, A.zero_add] at h1
  exact h1

theorem ab_sub_eq_iff (A : AbGrp) (a b c : A.Carrier) :
    A.add (A.add a (A.neg b)) c = A.add (A.add a c) (A.neg b) := by
  rw [A.add_assoc, A.add_comm (A.neg b) c, ← A.add_assoc]

theorem ab_neg_add (A : AbGrp) (u v : A.Carrier) :
    A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
  apply ab_add_left_cancel A (a := A.add u v)
  rw [ab_add_right_neg]
  calc
    A.zero = A.add A.zero A.zero := (A.zero_add A.zero).symm
    _ = A.add (A.add u (A.neg u)) (A.add v (A.neg v)) := by rw [ab_add_right_neg, ab_add_right_neg]
    _ = A.add u (A.add (A.neg u) (A.add v (A.neg v))) := A.add_assoc _ _ _
    _ = A.add u (A.add (A.add (A.neg u) v) (A.neg v)) := by rw [A.add_assoc]
    _ = A.add u (A.add (A.add v (A.neg u)) (A.neg v)) := by rw [A.add_comm (A.neg u) v]
    _ = A.add u (A.add v (A.add (A.neg u) (A.neg v))) := by rw [A.add_assoc]
    _ = A.add (A.add u v) (A.add (A.neg u) (A.neg v)) := (A.add_assoc _ _ _).symm

theorem ab_rearr4 (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  calc
    A.add (A.add a b) (A.add c d)
        = A.add a (A.add b (A.add c d)) := A.add_assoc _ _ _
    _ = A.add a (A.add (A.add b c) d) := by rw [A.add_assoc]
    _ = A.add a (A.add (A.add c b) d) := by rw [A.add_comm b c]
    _ = A.add a (A.add c (A.add b d)) := by rw [A.add_assoc]
    _ = A.add (A.add a c) (A.add b d) := (A.add_assoc _ _ _).symm

/-! ### Part 1: Schreier–Eilenberg–MacLane Classification -/

theorem part1 (H : Grp) (A : AbGrp) (c₁ c₂ : NormCocycle2 H A) :
    ExtIso H A c₁ c₂ ↔ Cohomologous H A c₁ c₂ := by
  constructor
  · rintro ⟨Φ, Ψ, _, _, hmul, hone, hsnd⟩
    let f : H.Carrier → A.Carrier := fun h => (Φ (A.zero, h)).1
    refine ⟨f, ?_, ?_⟩
    · dsimp only [f]; rw [hone]
    · have hphi : ∀ a h, Φ (a, h) = (A.add a (f h), h) := by
        intro a h
        have hdecomp : (a, h) = extMul c₁ (a, H.one) (A.zero, h) := by
          dsimp only [extMul]
          rw [ab_add_zero, c₁.one_left, ab_add_zero, H.one_mul]
        rw [hdecomp, hmul, hone]
        dsimp only [extMul]
        have h2 : (Φ (A.zero, h)).2 = h := hsnd (A.zero, h)
        rw [h2, c₂.one_left, ab_add_zero, H.one_mul]
      intro x y
      have hxy := congrArg Prod.fst (hmul (A.zero, x) (A.zero, y))
      dsimp only [extMul] at hxy
      rw [A.zero_add, A.zero_add] at hxy
      rw [hphi (c₁.val x y) (H.mul x y), hphi A.zero x, hphi A.zero y] at hxy
      dsimp only at hxy
      rw [A.zero_add, A.zero_add] at hxy
      rw [hxy, A.add_comm (A.add (f x) (f y)) (c₂.val x y)]
  · rintro ⟨f, hf1, hcoh⟩
    let Φ : A.Carrier × H.Carrier → A.Carrier × H.Carrier := fun p => (A.add p.1 (f p.2), p.2)
    let Ψ : A.Carrier × H.Carrier → A.Carrier × H.Carrier := fun p => (A.add p.1 (A.neg (f p.2)), p.2)
    refine ⟨Φ, Ψ, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨a, h⟩; dsimp only [Φ, Ψ]; rw [ab_add_neg_cancel_right]
    · intro ⟨a, h⟩; dsimp only [Φ, Ψ]; rw [ab_neg_add_cancel_right]
    · intro ⟨a, x⟩ ⟨b, y⟩
      dsimp only [Φ, extMul]
      refine Prod.ext ?_ rfl
      calc
        A.add (A.add (A.add a b) (c₁.val x y)) (f (H.mul x y))
            = A.add (A.add a b) (A.add (c₁.val x y) (f (H.mul x y))) := A.add_assoc _ _ _
        _ = A.add (A.add a b) (A.add (c₂.val x y) (A.add (f x) (f y))) := by rw [hcoh x y]
        _ = A.add (A.add a b) (A.add (A.add (f x) (f y)) (c₂.val x y)) := by rw [A.add_comm (c₂.val x y)]
        _ = A.add (A.add (A.add a b) (A.add (f x) (f y))) (c₂.val x y) := (A.add_assoc _ _ _).symm
        _ = A.add (A.add (A.add a (f x)) (A.add b (f y))) (c₂.val x y) := by rw [ab_rearr4]
    · intro a; dsimp only [Φ]; rw [hf1, ab_add_zero]
    · intro _; rfl

/-! ### Part 2: Exact Kernel Criterion for the Forgetful Functor -/

theorem part2 (H : Grp) (A : AbGrp) (T : AdmissibleClass H A) :
    ForgetfulInjective T ↔
      ∀ c : NormCocycle2 H A, T.adm2 c → IsCoboundary2 H A c →
        AdmCohomologous T c (zeroCocycle H A) := by
  constructor
  · intro hinj c hc ⟨f, hf1, hcb⟩
    apply hinj c (zeroCocycle H A) hc T.adm2_zero
    refine ⟨f, hf1, fun x y => ?_⟩
    dsimp only [zeroCocycle]
    rw [A.zero_add]
    exact hcb x y
  · intro hker c₁ c₂ hc1 hc2 ⟨f, hf1, hcoh⟩
    have hsub_adm : T.adm2 (subCocycle H A c₁ c₂) := T.adm2_sub c₁ c₂ hc1 hc2
    have hsub_cb : IsCoboundary2 H A (subCocycle H A c₁ c₂) := by
      refine ⟨f, hf1, fun x y => ?_⟩
      dsimp only [subCocycle]
      rw [ab_sub_eq_iff, hcoh x y, A.add_comm (c₂.val x y), ab_add_neg_cancel_right]
    rcases hker (subCocycle H A c₁ c₂) hsub_adm hsub_cb with ⟨g, hga, hg1, hgcoh⟩
    refine ⟨g, hga, hg1, fun x y => ?_⟩
    have hxy := hgcoh x y
    dsimp only [subCocycle, zeroCocycle] at hxy
    rw [A.zero_add, ab_sub_eq_iff] at hxy
    have hxy2 := congrArg (fun u => A.add u (c₂.val x y)) hxy
    rw [ab_neg_add_cancel_right, A.add_comm (A.add (g x) (g y)) (c₂.val x y)] at hxy2
    exact hxy2

/-! ### Part 3: Milnor Degree-1 Rigidity & Splitting Uniqueness -/

theorem grpHom_map_one {H : Grp} {A : AbGrp} (φ : GrpHom H A) : φ.map H.one = A.zero := by
  have h := φ.map_mul H.one H.one
  rw [H.one_mul] at h
  have h2 : A.add (φ.map H.one) A.zero = A.add (φ.map H.one) (φ.map H.one) := by
    rw [ab_add_zero]; exact h
  exact (ab_add_left_cancel A h2).symm

theorem grpHom_map_pow {H : Grp} {A : AbGrp} (φ : GrpHom H A) (x : H.Carrier) :
    ∀ n : Nat, φ.map (grpPow H x n) = abNsmul A n (φ.map x)
  | 0 => grpHom_map_one φ
  | n + 1 => by
      dsimp only [grpPow, abNsmul]
      rw [φ.map_mul, grpHom_map_pow φ x n]

theorem part3a (H : Grp) (A : AbGrp) (n : Nat)
    (hdiv : IsDivisible H n) (htor : IsTorsion A n)
    (φ : GrpHom H A) (h : H.Carrier) : φ.map h = A.zero := by
  rcases hdiv h with ⟨x, rfl⟩
  rw [grpHom_map_pow, htor]

theorem part3b (H : Grp) (A : AbGrp) (n : Nat)
    (hdiv : IsDivisible H n) (htor : IsTorsion A n)
    (f₁ f₂ : H.Carrier → A.Carrier)
    (_hf₁ : f₁ H.one = A.zero) (_hf₂ : f₂ H.one = A.zero)
    (heq : ∀ x y, A.add (f₁ x) (A.add (f₁ y) (A.neg (f₁ (H.mul x y)))) =
                  A.add (f₂ x) (A.add (f₂ y) (A.neg (f₂ (H.mul x y)))))
    (x : H.Carrier) : f₁ x = f₂ x := by
  let φ : GrpHom H A :=
    { map := fun z => A.add (f₁ z) (A.neg (f₂ z))
      map_mul := fun u v => by
        have huv := heq u v
        have h1 : A.add (A.add (f₁ u) (f₁ v)) (A.neg (f₁ (H.mul u v))) =
                  A.add (A.add (f₂ u) (f₂ v)) (A.neg (f₂ (H.mul u v))) := by
          rw [A.add_assoc, A.add_assoc]; exact huv
        have h2 : A.add (A.add (f₁ u) (f₁ v)) (f₂ (H.mul u v)) =
                  A.add (A.add (f₂ u) (f₂ v)) (f₁ (H.mul u v)) := by
          have := congrArg (fun w => A.add (A.add w (f₁ (H.mul u v))) (f₂ (H.mul u v))) h1
          rw [ab_neg_add_cancel_right] at this
          rw [A.add_assoc (A.add (A.add (f₂ u) (f₂ v)) (A.neg (f₂ (H.mul u v)))),
              A.add_comm (f₁ (H.mul u v)) (f₂ (H.mul u v)), ← A.add_assoc,
              ab_neg_add_cancel_right] at this
          exact this
        apply ab_add_right_cancel A (c := f₂ (H.mul u v))
        rw [ab_neg_add_cancel_right]
        apply ab_add_right_cancel A (c := A.add (f₂ u) (f₂ v))
        calc
          A.add (f₁ (H.mul u v)) (A.add (f₂ u) (f₂ v))
              = A.add (A.add (f₂ u) (f₂ v)) (f₁ (H.mul u v)) := A.add_comm _ _
          _ = A.add (A.add (f₁ u) (f₁ v)) (f₂ (H.mul u v)) := h2.symm
          _ = A.add (A.add (A.add (f₁ u) (f₁ v)) (A.neg (A.add (f₂ u) (f₂ v))))
                    (A.add (f₂ (H.mul u v)) (A.add (f₂ u) (f₂ v))) := by
                rw [ab_rearr4, A.add_comm (A.neg _) (A.add (f₂ u) (f₂ v)),
                    ab_add_right_neg, ab_add_zero]
          _ = A.add (A.add (A.add (f₁ u) (A.neg (f₂ u))) (A.add (f₁ v) (A.neg (f₂ v))))
                    (A.add (f₂ (H.mul u v)) (A.add (f₂ u) (f₂ v))) := by
                rw [ab_neg_add, ab_rearr4 A (f₁ u) (f₁ v) (A.neg (f₂ u)) (A.neg (f₂ v))]
          _ = A.add (A.add (A.add (A.add (f₁ u) (A.neg (f₂ u))) (A.add (f₁ v) (A.neg (f₂ v))))
                    (f₂ (H.mul u v))) (A.add (f₂ u) (f₂ v)) := (A.add_assoc _ _ _).symm }
  have hz := part3a H A n hdiv htor φ x
  exact ab_eq_of_sub_eq_zero A hz

theorem part3c :
    IsDivisible z3Grp 2 ∧ IsTorsion z2AbGrp 2 ∧
    (⟨1, by omega⟩ : z3Grp.Carrier) ≠ z3Grp.one ∧ (true : z2AbGrp.Carrier) ≠ z2AbGrp.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨a, ha⟩
    match a, ha with
    | 0, _ => exact ⟨⟨0, by omega⟩, Fin.ext rfl⟩
    | 1, _ => exact ⟨⟨2, by omega⟩, Fin.ext (by dsimp [grpPow, z3Grp])⟩
    | 2, _ => exact ⟨⟨1, by omega⟩, Fin.ext rfl⟩
  · intro a; cases a <;> rfl
  · intro h; cases h
  · intro h; cases h

/-! ### Part 4: Non-Split Central Extension Witness -/

theorem part4a : ¬ IsCoboundary2 z2Grp z2AbGrp carryCocycle := by
  rintro ⟨f, hf0, hcb⟩
  have h : (true ^^ f false) = (f true ^^ f true) := hcb true true
  have hf0' : f false = false := hf0
  rw [hf0'] at h
  cases hft : f true <;> rw [hft] at h <;> cases h

theorem part4b : ¬ ExtIso z2Grp z2AbGrp carryCocycle (zeroCocycle z2Grp z2AbGrp) := by
  intro hiso
  rcases (part1 z2Grp z2AbGrp carryCocycle (zeroCocycle z2Grp z2AbGrp)).mp hiso with ⟨f, hf0, hcoh⟩
  apply part4a
  refine ⟨f, hf0, fun x y => ?_⟩
  have h := hcoh x y
  dsimp only [zeroCocycle, z2AbGrp] at h
  rw [Bool.false_xor] at h
  exact h

/-! ### Part 5: Failure of Forgetful Injectivity over `ℤ` -/

theorem part5a : evenClass.adm2 doubleCarryCocycle := by
  intro x y
  cases x <;> cases y
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

theorem part5b : IsCoboundary2 z2Grp intAbGrp doubleCarryCocycle := by
  refine ⟨fun (b : Bool) => if b then (1 : Int) else (0 : Int), rfl, fun x y => ?_⟩
  cases x <;> cases y <;> rfl

theorem part5c : ¬ AdmCohomologous evenClass doubleCarryCocycle (zeroCocycle z2Grp intAbGrp) := by
  rintro ⟨f, heven, hf0, hcoh⟩
  rcases heven true with ⟨k, hk⟩
  let f' : Bool → Int := f
  have h : (2 : Int) + f' false = (0 : Int) + (f' true + f' true) := hcoh true true
  have hf0' : f' false = (0 : Int) := hf0
  have hk' : f' true = 2 * k := hk
  rw [hf0', hk'] at h
  omega

theorem part5d : ¬ ForgetfulInjective evenClass := by
  intro hinj
  exact part5c ((part2 z2Grp intAbGrp evenClass).mp hinj doubleCarryCocycle part5a part5b)

end Mo324983Proof

theorem OMA.solution : type_of% @OMA.S_mo_324983.main :=
  ⟨Mo324983Proof.part1,
   Mo324983Proof.part2,
   ⟨Mo324983Proof.part3a, Mo324983Proof.part3b, Mo324983Proof.part3c⟩,
   ⟨Mo324983Proof.part4a, Mo324983Proof.part4b⟩,
   ⟨Mo324983Proof.part5a, Mo324983Proof.part5b, Mo324983Proof.part5c, Mo324983Proof.part5d⟩⟩
