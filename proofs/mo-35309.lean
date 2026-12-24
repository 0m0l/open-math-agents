import OMAStatements.S_mo_35309

namespace OMA.P_mo_35309

open OMA.S_mo_35309

private lemma hom_zero {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : IsAddHom f) : f 0 = 0 := by
  have h1 : f 0 + f 0 = f 0 := by
    rw [← hf 0 0, add_zero]
  calc
    f 0 = 0 + f 0 := (zero_add (f 0)).symm
    _ = (-f 0 + f 0) + f 0 := by rw [neg_add_cancel]
    _ = -f 0 + (f 0 + f 0) := add_assoc (-f 0) (f 0) (f 0)
    _ = -f 0 + f 0 := by rw [h1]
    _ = 0 := neg_add_cancel (f 0)

private lemma hom_neg {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : IsAddHom f) (x : M) : f (-x) = -f x := by
  have h1 : f x + f (-x) = 0 := by
    rw [← hf x (-x), add_neg_cancel, hom_zero hf]
  calc
    f (-x) = 0 + f (-x) := (zero_add (f (-x))).symm
    _ = (-f x + f x) + f (-x) := by rw [neg_add_cancel]
    _ = -f x + (f x + f (-x)) := add_assoc (-f x) (f x) (f (-x))
    _ = -f x + 0 := by rw [h1]
    _ = -f x := add_zero (-f x)

private lemma neg_add_comm_eq {M : Type} [AddCommGroup M] (x y : M) :
    -(x + y) = -x + -y := by
  have h1 : (x + y) + (-x + -y) = 0 := by
    calc
      (x + y) + (-x + -y) = (x + -x) + (y + -y) := by
        rw [add_assoc, ← add_assoc y (-x) (-y), add_comm y (-x), add_assoc (-x) y (-y), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc
    -(x + y) = -(x + y) + 0 := (add_zero (-(x + y))).symm
    _ = -(x + y) + ((x + y) + (-x + -y)) := by rw [h1]
    _ = (-(x + y) + (x + y)) + (-x + -y) := (add_assoc (-(x + y)) (x + y) (-x + -y)).symm
    _ = 0 + (-x + -y) := by rw [neg_add_cancel]
    _ = -x + -y := zero_add (-x + -y)

private lemma isAddHom_comp {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B → C} (hf : IsAddHom f) (hg : IsAddHom g) :
    IsAddHom (fun a => g (f a)) := by
  intro x y
  dsimp only
  rw [hf, hg]

private lemma isAddHom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : IsAddHom f) : IsAddHom (fun a => -f a) := by
  intro x y
  dsimp only
  rw [hf, neg_add_comm_eq]

private lemma isAddHom_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f g : A → B} (hf : IsAddHom f) (hg : IsAddHom g) :
    IsAddHom (fun a => f a + g a) := by
  intro x y
  dsimp only
  rw [hf, hg]
  rw [add_assoc, ← add_assoc (f y) (g x) (g y), add_comm (f y) (g x),
    add_assoc (g x) (f y) (g y), ← add_assoc]

private lemma isAddHom_zero (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    IsAddHom (fun _ : A => (0 : B)) := by
  intro _ _
  exact (add_zero (0 : B)).symm

private abbrev endRing (M : Type) [AddCommGroup M] : Ring { f : M → M // IsAddHom f } where
  add f g := ⟨fun m => f.1 m + g.1 m, isAddHom_add f.2 g.2⟩
  add_assoc f g h := Subtype.ext (funext fun m => add_assoc (f.1 m) (g.1 m) (h.1 m))
  zero := ⟨fun _ => 0, isAddHom_zero M M⟩
  zero_add f := Subtype.ext (funext fun m => zero_add (f.1 m))
  add_zero f := Subtype.ext (funext fun m => add_zero (f.1 m))
  nsmul := @nsmulRec _
    ⟨⟨fun _ => 0, isAddHom_zero M M⟩⟩
    ⟨fun f g => ⟨fun m => f.1 m + g.1 m, isAddHom_add f.2 g.2⟩⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg f := ⟨fun m => -f.1 m, isAddHom_neg f.2⟩
  zsmul := @zsmulRec _
    ⟨⟨fun _ => 0, isAddHom_zero M M⟩⟩
    ⟨fun f g => ⟨fun m => f.1 m + g.1 m, isAddHom_add f.2 g.2⟩⟩
    ⟨fun f => ⟨fun m => -f.1 m, isAddHom_neg f.2⟩⟩
    (@nsmulRec _
      ⟨⟨fun _ => 0, isAddHom_zero M M⟩⟩
      ⟨fun f g => ⟨fun m => f.1 m + g.1 m, isAddHom_add f.2 g.2⟩⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel f := Subtype.ext (funext fun m => neg_add_cancel (f.1 m))
  add_comm f g := Subtype.ext (funext fun m => add_comm (f.1 m) (g.1 m))
  mul f g := ⟨fun m => f.1 (g.1 m), isAddHom_comp g.2 f.2⟩
  left_distrib f g h := Subtype.ext (funext fun m => f.2 (g.1 m) (h.1 m))
  right_distrib f g h := Subtype.ext (funext fun _ => rfl)
  zero_mul f := Subtype.ext (funext fun _ => rfl)
  mul_zero f := Subtype.ext (funext fun _ => hom_zero f.2)
  mul_assoc f g h := Subtype.ext (funext fun _ => rfl)
  one := ⟨fun m => m, fun _ _ => rfl⟩
  one_mul f := Subtype.ext (funext fun _ => rfl)
  mul_one f := Subtype.ext (funext fun _ => rfl)

private abbrev pairEndRing {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : IsAddHom f) :
    Ring { p : (M → M) × (N → N) // IsAddHom p.1 ∧ IsAddHom p.2 ∧ ∀ m, f (p.1 m) = p.2 (f m) } where
  add p q :=
    ⟨(fun m => p.1.1 m + q.1.1 m, fun n => p.1.2 n + q.1.2 n),
      isAddHom_add p.2.1 q.2.1,
      isAddHom_add p.2.2.1 q.2.2.1,
      fun m => by rw [hf, p.2.2.2 m, q.2.2.2 m]⟩
  add_assoc p q r := Subtype.ext (Prod.ext
    (funext fun m => add_assoc (p.1.1 m) (q.1.1 m) (r.1.1 m))
    (funext fun n => add_assoc (p.1.2 n) (q.1.2 n) (r.1.2 n)))
  zero :=
    ⟨(fun _ => 0, fun _ => 0),
      isAddHom_zero M M, isAddHom_zero N N, fun _ => hom_zero hf⟩
  zero_add p := Subtype.ext (Prod.ext
    (funext fun m => zero_add (p.1.1 m))
    (funext fun n => zero_add (p.1.2 n)))
  add_zero p := Subtype.ext (Prod.ext
    (funext fun m => add_zero (p.1.1 m))
    (funext fun n => add_zero (p.1.2 n)))
  nsmul := @nsmulRec _
    ⟨⟨(fun _ => 0, fun _ => 0), isAddHom_zero M M, isAddHom_zero N N, fun _ => hom_zero hf⟩⟩
    ⟨fun p q => ⟨(fun m => p.1.1 m + q.1.1 m, fun n => p.1.2 n + q.1.2 n),
      isAddHom_add p.2.1 q.2.1, isAddHom_add p.2.2.1 q.2.2.1,
      fun m => by rw [hf, p.2.2.2 m, q.2.2.2 m]⟩⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg p :=
    ⟨(fun m => -p.1.1 m, fun n => -p.1.2 n),
      isAddHom_neg p.2.1,
      isAddHom_neg p.2.2.1,
      fun m => by rw [hom_neg hf, p.2.2.2 m]⟩
  zsmul := @zsmulRec _
    ⟨⟨(fun _ => 0, fun _ => 0), isAddHom_zero M M, isAddHom_zero N N, fun _ => hom_zero hf⟩⟩
    ⟨fun p q => ⟨(fun m => p.1.1 m + q.1.1 m, fun n => p.1.2 n + q.1.2 n),
      isAddHom_add p.2.1 q.2.1, isAddHom_add p.2.2.1 q.2.2.1,
      fun m => by rw [hf, p.2.2.2 m, q.2.2.2 m]⟩⟩
    ⟨fun p => ⟨(fun m => -p.1.1 m, fun n => -p.1.2 n),
      isAddHom_neg p.2.1, isAddHom_neg p.2.2.1,
      fun m => by rw [hom_neg hf, p.2.2.2 m]⟩⟩
    (@nsmulRec _
      ⟨⟨(fun _ => 0, fun _ => 0), isAddHom_zero M M, isAddHom_zero N N, fun _ => hom_zero hf⟩⟩
      ⟨fun p q => ⟨(fun m => p.1.1 m + q.1.1 m, fun n => p.1.2 n + q.1.2 n),
        isAddHom_add p.2.1 q.2.1, isAddHom_add p.2.2.1 q.2.2.1,
        fun m => by rw [hf, p.2.2.2 m, q.2.2.2 m]⟩⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel p := Subtype.ext (Prod.ext
    (funext fun m => neg_add_cancel (p.1.1 m))
    (funext fun n => neg_add_cancel (p.1.2 n)))
  add_comm p q := Subtype.ext (Prod.ext
    (funext fun m => add_comm (p.1.1 m) (q.1.1 m))
    (funext fun n => add_comm (p.1.2 n) (q.1.2 n)))
  mul p q :=
    ⟨(fun m => p.1.1 (q.1.1 m), fun n => p.1.2 (q.1.2 n)),
      isAddHom_comp (f := q.1.1) (g := p.1.1) q.2.1 p.2.1,
      isAddHom_comp (f := q.1.2) (g := p.1.2) q.2.2.1 p.2.2.1,
      fun m => by rw [p.2.2.2 (q.1.1 m), q.2.2.2 m]⟩
  left_distrib p q r := Subtype.ext (Prod.ext
    (funext fun m => p.2.1 (q.1.1 m) (r.1.1 m))
    (funext fun n => p.2.2.1 (q.1.2 n) (r.1.2 n)))
  right_distrib p q r := Subtype.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
  zero_mul p := Subtype.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
  mul_zero p := Subtype.ext (Prod.ext
    (funext fun _ => hom_zero p.2.1)
    (funext fun _ => hom_zero p.2.2.1))
  mul_assoc p q r := Subtype.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
  one := ⟨(fun m => m, fun n => n), fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  one_mul p := Subtype.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
  mul_one p := Subtype.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))


private lemma pairEnd_one_fst {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : IsAddHom f) (m : M) :
    (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (pairEndRing hf).toOne)).1.1 m = m := rfl

private lemma pairEnd_one_snd {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : IsAddHom f) (n : N) :
    (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (pairEndRing hf).toOne)).1.2 n = n := rfl

private lemma pairEnd_add_fst {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : IsAddHom f)
    (p q : { p : (M → M) × (N → N) // IsAddHom p.1 ∧ IsAddHom p.2 ∧ ∀ m, f (p.1 m) = p.2 (f m) })
    (m : M) :
    (@HAdd.hAdd _ _ _ (@instHAdd _ (pairEndRing hf).toAdd) p q).1.1 m = p.1.1 m + q.1.1 m := rfl

private lemma pairEnd_add_snd {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : IsAddHom f)
    (p q : { p : (M → M) × (N → N) // IsAddHom p.1 ∧ IsAddHom p.2 ∧ ∀ m, f (p.1 m) = p.2 (f m) })
    (n : N) :
    (@HAdd.hAdd _ _ _ (@instHAdd _ (pairEndRing hf).toAdd) p q).1.2 n = p.1.2 n + q.1.2 n := rfl

private lemma pairEnd_mul_fst {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : IsAddHom f)
    (p q : { p : (M → M) × (N → N) // IsAddHom p.1 ∧ IsAddHom p.2 ∧ ∀ m, f (p.1 m) = p.2 (f m) })
    (m : M) :
    (@HMul.hMul _ _ _ (@instHMul _ (pairEndRing hf).toMul) p q).1.1 m = p.1.1 (q.1.1 m) := rfl

private lemma pairEnd_mul_snd {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : IsAddHom f)
    (p q : { p : (M → M) × (N → N) // IsAddHom p.1 ∧ IsAddHom p.2 ∧ ∀ m, f (p.1 m) = p.2 (f m) })
    (n : N) :
    (@HMul.hMul _ _ _ (@instHMul _ (pairEndRing hf).toMul) p q).1.2 n = p.1.2 (q.1.2 n) := rfl

private lemma ringHom_of_action {R M : Type} [Ring R] [AddCommGroup M]
    {smul : R → M → M} (hsmul : IsModuleAction smul) :
    @IsRingHom R { f : M → M // IsAddHom f } _ (endRing M)
      (fun r => ⟨smul r, hsmul.2.2.2 r⟩) := by
  let _ : Ring { f : M → M // IsAddHom f } := endRing M
  refine ⟨?_, ?_, ?_⟩
  · exact Subtype.ext (funext hsmul.1)
  · intro r s
    exact Subtype.ext (funext (hsmul.2.2.1 r s))
  · intro r s
    exact Subtype.ext (funext (hsmul.2.1 r s))

private lemma action_of_ringHom {R M : Type} [Ring R] [AddCommGroup M]
    {u : R → { f : M → M // IsAddHom f }}
    (hu : @IsRingHom R { f : M → M // IsAddHom f } _ (endRing M) u) :
    IsModuleAction (fun r m => (u r).1 m) := by
  let _ : Ring { f : M → M // IsAddHom f } := endRing M
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    exact congrFun (congrArg Subtype.val hu.1) m
  · intro r s m
    exact congrFun (congrArg Subtype.val (hu.2.2 r s)) m
  · intro r s m
    exact congrFun (congrArg Subtype.val (hu.2.1 r s)) m
  · intro r m1 m2
    exact (u r).2 m1 m2

private lemma restrict_action {R S M : Type} [Ring R] [Ring S] [AddCommGroup M]
    {φ : R → S} {smulS : S → M → M} (hφ : IsRingHom φ) (hS : IsModuleAction smulS) :
    IsModuleAction (fun r m => smulS (φ r) m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    dsimp only; rw [hφ.1, hS.1]
  · intro r s m
    dsimp only; rw [hφ.2.2, hS.2.1]
  · intro r s m
    dsimp only; rw [hφ.2.1, hS.2.2.1]
  · intro r m1 m2
    exact hS.2.2.2 (φ r) m1 m2

private lemma tensor_ext {R M N T K : Type} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup T] [AddCommGroup K]
    {smulM : R → M → M} {smulN : R → N → N} {tmul : M → N → T}
    (hT : IsRTensorProduct smulM smulN tmul)
    {h1 h2 : T → K} (hh1 : IsAddHom h1) (hh2 : IsAddHom h2)
    (heq : ∀ m n, h1 (tmul m n) = h2 (tmul m n)) :
    ∀ t : T, h1 t = h2 t := by
  have hbil : IsRBilinear smulM smulN (fun m n => h1 (tmul m n)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro m1 m2 n
      dsimp only; rw [hT.1.1, hh1]
    · intro m n1 n2
      dsimp only; rw [hT.1.2.1, hh1]
    · intro r m n
      dsimp only; rw [hT.1.2.2]
  rcases hT.2 K (fun m n => h1 (tmul m n)) hbil with ⟨h, _, hunique⟩
  intro t
  rw [hunique h1 hh1 (fun _ _ => rfl) t, hunique h2 hh2 (fun m n => (heq m n).symm) t]

private lemma tmul_zero_left {R M N T : Type} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    {smulM : R → M → M} {smulN : R → N → N} {tmul : M → N → T}
    (hT : IsRBilinear smulM smulN tmul) (n : N) :
    tmul 0 n = 0 :=
  hom_zero (f := fun m => tmul m n) (fun m1 m2 => hT.1 m1 m2 n)

private lemma tmul_zero_right {R M N T : Type} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    {smulM : R → M → M} {smulN : R → N → N} {tmul : M → N → T}
    (hT : IsRBilinear smulM smulN tmul) (m : M) :
    tmul m 0 = 0 :=
  hom_zero (f := fun n => tmul m n) (fun n1 n2 => hT.2.1 m n1 n2)

private lemma tmul_neg_left {R M N T : Type} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    {smulM : R → M → M} {smulN : R → N → N} {tmul : M → N → T}
    (hT : IsRBilinear smulM smulN tmul) (m : M) (n : N) :
    tmul (-m) n = -tmul m n :=
  hom_neg (f := fun x => tmul x n) (fun m1 m2 => hT.1 m1 m2 n) m

private lemma tmul_neg_right {R M N T : Type} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    {smulM : R → M → M} {smulN : R → N → N} {tmul : M → N → T}
    (hT : IsRBilinear smulM smulN tmul) (m : M) (n : N) :
    tmul m (-n) = -tmul m n :=
  hom_neg (f := fun y => tmul m y) (fun n1 n2 => hT.2.1 m n1 n2) n

private lemma main_proof :
    ∀ (R A B P : Type) [CommRing R] [CommRing A] [CommRing B] [CommRing P]
      (ιA : R → A) (ιB : R → B) (inA : A → P) (inB : B → P),
      IsRingPushout ιA ιB inA inB →
      ((∀ (M : Type) [AddCommGroup M] (smulA : A → M → M) (smulB : B → M → M),
          IsModuleAction smulA → IsModuleAction smulB →
          (∀ r m, smulA (ιA r) m = smulB (ιB r) m) →
          (∀ a b m, smulA a (smulB b m) = smulB b (smulA a m)) →
          ∃ smulP : P → M → M,
            (IsModuleAction smulP ∧
              (∀ a m, smulP (inA a) m = smulA a m) ∧
              (∀ b m, smulP (inB b) m = smulB b m)) ∧
            (∀ smulP' : P → M → M, IsModuleAction smulP' →
              (∀ a m, smulP' (inA a) m = smulA a m) →
              (∀ b m, smulP' (inB b) m = smulB b m) →
              ∀ p m, smulP' p m = smulP p m)) ∧
       (∀ (M : Type) [AddCommGroup M] (smulP : P → M → M),
          IsModuleAction smulP →
          IsModuleAction (fun a m => smulP (inA a) m) ∧
          IsModuleAction (fun b m => smulP (inB b) m) ∧
          (∀ r m, smulP (inA (ιA r)) m = smulP (inB (ιB r)) m) ∧
          (∀ a b m, smulP (inA a) (smulP (inB b) m) = smulP (inB b) (smulP (inA a) m)))) ∧
      (∀ (M N : Type) [AddCommGroup M] [AddCommGroup N]
          (smulPM : P → M → M) (smulPN : P → N → N) (f : M → N),
          IsModuleAction smulPM → IsModuleAction smulPN →
          (IsLinearMap smulPM smulPN f ↔
            IsLinearMap (fun a m => smulPM (inA a) m) (fun a n => smulPN (inA a) n) f ∧
            IsLinearMap (fun b m => smulPM (inB b) m) (fun b n => smulPN (inB b) n) f)) ∧
      (∀ (M N T : Type) [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
          (smulA : A → M → M) (smulB : B → N → N) (tmul : M → N → T),
          IsModuleAction smulA → IsModuleAction smulB →
          IsRTensorProduct (fun r m => smulA (ιA r) m) (fun r n => smulB (ιB r) n) tmul →
          ∃ smulPT : P → T → T,
            (IsModuleAction smulPT ∧
              (∀ a m n, smulPT (inA a) (tmul m n) = tmul (smulA a m) n) ∧
              (∀ b m n, smulPT (inB b) (tmul m n) = tmul m (smulB b n))) ∧
            (∀ smulPT' : P → T → T, IsModuleAction smulPT' →
              (∀ a m n, smulPT' (inA a) (tmul m n) = tmul (smulA a m) n) →
              (∀ b m n, smulPT' (inB b) (tmul m n) = tmul m (smulB b n)) →
              ∀ p t, smulPT' p t = smulPT p t) ∧
            (∀ (K : Type) [AddCommGroup K] (smulPK : P → K → K),
              IsModuleAction smulPK →
              (∀ h : T → K, IsLinearMap smulPT smulPK h →
                (∀ m, IsLinearMap smulB (fun b k => smulPK (inB b) k) (fun n => h (tmul m n))) ∧
                (∀ m1 m2 n, h (tmul (m1 + m2) n) = h (tmul m1 n) + h (tmul m2 n)) ∧
                (∀ a m n, h (tmul (smulA a m) n) = smulPK (inA a) (h (tmul m n)))) ∧
              (∀ ψ : M → N → K,
                (∀ m, IsLinearMap smulB (fun b k => smulPK (inB b) k) (ψ m)) →
                (∀ m1 m2 n, ψ (m1 + m2) n = ψ m1 n + ψ m2 n) →
                (∀ a m n, ψ (smulA a m) n = smulPK (inA a) (ψ m n)) →
                ∃ h : T → K,
                  (IsLinearMap smulPT smulPK h ∧ ∀ m n, h (tmul m n) = ψ m n) ∧
                  (∀ h' : T → K, IsLinearMap smulPT smulPK h' →
                    (∀ m n, h' (tmul m n) = ψ m n) → ∀ t, h' t = h t))) ∧
            (∀ (dM εM : M → M) (dN εN : N → N),
              IsDGModule smulA dM εM → IsDGModule smulB dN εN →
              ∃ (dT εT : T → T),
                IsDGModule smulPT dT εT ∧
                (∀ m n, dT (tmul m n) = tmul (dM m) n + tmul (εM m) (dN n)) ∧
                (∀ m n, εT (tmul m n) = tmul (εM m) (εN n)) ∧
                (∀ dT' εT' : T → T,
                  IsAddHom dT' → IsAddHom εT' →
                  (∀ m n, dT' (tmul m n) = tmul (dM m) n + tmul (εM m) (dN n)) →
                  (∀ m n, εT' (tmul m n) = tmul (εM m) (εN n)) →
                  (∀ t, dT' t = dT t) ∧ (∀ t, εT' t = εT t)))) := by
  intro R A B P _ _ _ _ ιA ιB inA inB hPush
  rcases hPush with ⟨_, _, hinA, hinB, hbalP, hPush_up⟩
  -- Part 1a: Build P-module action from R-balanced commuting (A, B)-actions.
  have hPart1a :
      ∀ (M : Type) [AddCommGroup M] (smulA : A → M → M) (smulB : B → M → M),
        IsModuleAction smulA → IsModuleAction smulB →
        (∀ r m, smulA (ιA r) m = smulB (ιB r) m) →
        (∀ a b m, smulA a (smulB b m) = smulB b (smulA a m)) →
        ∃ smulP : P → M → M,
          (IsModuleAction smulP ∧
            (∀ a m, smulP (inA a) m = smulA a m) ∧
            (∀ b m, smulP (inB b) m = smulB b m)) ∧
          (∀ smulP' : P → M → M, IsModuleAction smulP' →
            (∀ a m, smulP' (inA a) m = smulA a m) →
            (∀ b m, smulP' (inB b) m = smulB b m) →
            ∀ p m, smulP' p m = smulP p m) := by
    intro M _ smulA smulB hA hB hAB_bal hAB_comm
    let _ : Ring { f : M → M // IsAddHom f } := endRing M
    let fA : A → { f : M → M // IsAddHom f } := fun a => ⟨smulA a, hA.2.2.2 a⟩
    let fB : B → { f : M → M // IsAddHom f } := fun b => ⟨smulB b, hB.2.2.2 b⟩
    have hfA : IsRingHom fA := ringHom_of_action hA
    have hfB : IsRingHom fB := ringHom_of_action hB
    have hbal : ∀ r : R, fA (ιA r) = fB (ιB r) := fun r => Subtype.ext (funext (hAB_bal r))
    have hcomm : ∀ a b, fA a * fB b = fB b * fA a := fun a b => Subtype.ext (funext (hAB_comm a b))
    rcases hPush_up { f : M → M // IsAddHom f } fA fB hfA hfB hbal hcomm with
      ⟨u, ⟨hu_hom, huA, huB⟩, hu_uniq⟩
    refine ⟨fun p m => (u p).1 m, ⟨action_of_ringHom hu_hom, ?_, ?_⟩, ?_⟩
    · intro a m
      exact congrFun (congrArg Subtype.val (huA a)) m
    · intro b m
      exact congrFun (congrArg Subtype.val (huB b)) m
    · intro smulP' hP' hP'A hP'B p m
      let u' : P → { f : M → M // IsAddHom f } := fun q => ⟨smulP' q, hP'.2.2.2 q⟩
      have hu'_hom : IsRingHom u' := ringHom_of_action hP'
      have hu'_eq : u' p = u p :=
        hu_uniq u' hu'_hom
          (fun a => Subtype.ext (funext (hP'A a)))
          (fun b => Subtype.ext (funext (hP'B b))) p
      exact congrFun (congrArg Subtype.val hu'_eq) m
  -- Part 1b: Restrict P-module action to R-balanced commuting (A, B)-actions.
  have hPart1b :
      ∀ (M : Type) [AddCommGroup M] (smulP : P → M → M),
        IsModuleAction smulP →
        IsModuleAction (fun a m => smulP (inA a) m) ∧
        IsModuleAction (fun b m => smulP (inB b) m) ∧
        (∀ r m, smulP (inA (ιA r)) m = smulP (inB (ιB r)) m) ∧
        (∀ a b m, smulP (inA a) (smulP (inB b) m) = smulP (inB b) (smulP (inA a) m)) := by
    intro M _ smulP hP
    refine ⟨restrict_action hinA hP, restrict_action hinB hP, ?_, ?_⟩
    · intro r m
      rw [hbalP r]
    · intro a b m
      rw [← hP.2.1, ← hP.2.1, mul_comm (inA a) (inB b)]
  -- Part 2: Morphism equivalence via the commuting-pair endomorphism ring.
  have hPart2 :
      ∀ (M N : Type) [AddCommGroup M] [AddCommGroup N]
        (smulPM : P → M → M) (smulPN : P → N → N) (f : M → N),
        IsModuleAction smulPM → IsModuleAction smulPN →
        (IsLinearMap smulPM smulPN f ↔
          IsLinearMap (fun a m => smulPM (inA a) m) (fun a n => smulPN (inA a) n) f ∧
          IsLinearMap (fun b m => smulPM (inB b) m) (fun b n => smulPN (inB b) n) f) := by
    intro M N _ _ smulPM smulPN f hPM hPN
    constructor
    · intro hf
      exact ⟨⟨hf.1, fun a m => hf.2 (inA a) m⟩, ⟨hf.1, fun b m => hf.2 (inB b) m⟩⟩
    · rintro ⟨⟨hf_add, hfA_lin⟩, ⟨_, hfB_lin⟩⟩
      refine ⟨hf_add, ?_⟩
      let gA : A → { p : (M → M) × (N → N) //
          IsAddHom p.1 ∧ IsAddHom p.2 ∧ ∀ m, f (p.1 m) = p.2 (f m) } :=
        fun a => ⟨(smulPM (inA a), smulPN (inA a)),
          hPM.2.2.2 (inA a), hPN.2.2.2 (inA a), hfA_lin a⟩
      let gB : B → { p : (M → M) × (N → N) //
          IsAddHom p.1 ∧ IsAddHom p.2 ∧ ∀ m, f (p.1 m) = p.2 (f m) } :=
        fun b => ⟨(smulPM (inB b), smulPN (inB b)),
          hPM.2.2.2 (inB b), hPN.2.2.2 (inB b), hfB_lin b⟩
      have hgA : @IsRingHom A _ _ (pairEndRing hf_add) gA := by
        refine ⟨?_, ?_, ?_⟩
        · exact Subtype.ext (Prod.ext
            (funext fun m => by rw [pairEnd_one_fst]; dsimp only [gA]; rw [hinA.1, hPM.1])
            (funext fun n => by rw [pairEnd_one_snd]; dsimp only [gA]; rw [hinA.1, hPN.1]))
        · intro a1 a2
          exact Subtype.ext (Prod.ext
            (funext fun m => by rw [pairEnd_add_fst]; dsimp only [gA]; rw [hinA.2.1, hPM.2.2.1])
            (funext fun n => by rw [pairEnd_add_snd]; dsimp only [gA]; rw [hinA.2.1, hPN.2.2.1]))
        · intro a1 a2
          exact Subtype.ext (Prod.ext
            (funext fun m => by rw [pairEnd_mul_fst]; dsimp only [gA]; rw [hinA.2.2, hPM.2.1])
            (funext fun n => by rw [pairEnd_mul_snd]; dsimp only [gA]; rw [hinA.2.2, hPN.2.1]))
      have hgB : @IsRingHom B _ _ (pairEndRing hf_add) gB := by
        refine ⟨?_, ?_, ?_⟩
        · exact Subtype.ext (Prod.ext
            (funext fun m => by rw [pairEnd_one_fst]; dsimp only [gB]; rw [hinB.1, hPM.1])
            (funext fun n => by rw [pairEnd_one_snd]; dsimp only [gB]; rw [hinB.1, hPN.1]))
        · intro b1 b2
          exact Subtype.ext (Prod.ext
            (funext fun m => by rw [pairEnd_add_fst]; dsimp only [gB]; rw [hinB.2.1, hPM.2.2.1])
            (funext fun n => by rw [pairEnd_add_snd]; dsimp only [gB]; rw [hinB.2.1, hPN.2.2.1]))
        · intro b1 b2
          exact Subtype.ext (Prod.ext
            (funext fun m => by rw [pairEnd_mul_fst]; dsimp only [gB]; rw [hinB.2.2, hPM.2.1])
            (funext fun n => by rw [pairEnd_mul_snd]; dsimp only [gB]; rw [hinB.2.2, hPN.2.1]))
      have hbal_g : ∀ r : R, gA (ιA r) = gB (ιB r) := fun r =>
        Subtype.ext (Prod.ext
          (funext fun m => by dsimp only [gA, gB]; rw [hbalP r])
          (funext fun n => by dsimp only [gA, gB]; rw [hbalP r]))
      have hcomm_g : ∀ a b, @HMul.hMul _ _ _ (@instHMul _ (pairEndRing hf_add).toMul) (gA a) (gB b) =
          @HMul.hMul _ _ _ (@instHMul _ (pairEndRing hf_add).toMul) (gB b) (gA a) := fun a b =>
        Subtype.ext (Prod.ext
          (funext fun m => by
            rw [pairEnd_mul_fst, pairEnd_mul_fst]
            dsimp only [gA, gB]
            rw [← hPM.2.1, ← hPM.2.1, mul_comm (inA a) (inB b)])
          (funext fun n => by
            rw [pairEnd_mul_snd, pairEnd_mul_snd]
            dsimp only [gA, gB]
            rw [← hPN.2.1, ← hPN.2.1, mul_comm (inA a) (inB b)]))
      rcases @hPush_up _ (pairEndRing hf_add) gA gB hgA hgB hbal_g hcomm_g with ⟨u, ⟨hu_hom, huA, huB⟩, _⟩
      have hact1 : IsModuleAction (fun p m => (u p).1.1 m) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro m
          have h := congrFun (congrArg (fun x => x.1.1) hu_hom.1) m
          rwa [pairEnd_one_fst] at h
        · intro p q m
          have h := congrFun (congrArg (fun x => x.1.1) (hu_hom.2.2 p q)) m
          rwa [pairEnd_mul_fst] at h
        · intro p q m
          have h := congrFun (congrArg (fun x => x.1.1) (hu_hom.2.1 p q)) m
          rwa [pairEnd_add_fst] at h
        · intro p m1 m2; exact (u p).2.1 m1 m2
      have hact2 : IsModuleAction (fun p n => (u p).1.2 n) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro n
          have h := congrFun (congrArg (fun x => x.1.2) hu_hom.1) n
          rwa [pairEnd_one_snd] at h
        · intro p q n
          have h := congrFun (congrArg (fun x => x.1.2) (hu_hom.2.2 p q)) n
          rwa [pairEnd_mul_snd] at h
        · intro p q n
          have h := congrFun (congrArg (fun x => x.1.2) (hu_hom.2.1 p q)) n
          rwa [pairEnd_add_snd] at h
        · intro p n1 n2; exact (u p).2.2.1 n1 n2
      rcases hPart1b M smulPM hPM with ⟨hPM_A, hPM_B, hPM_bal, hPM_comm⟩
      rcases hPart1a M (fun a m => smulPM (inA a) m) (fun b m => smulPM (inB b) m)
          hPM_A hPM_B hPM_bal hPM_comm with ⟨_, _, huniqM⟩
      rcases hPart1b N smulPN hPN with ⟨hPN_A, hPN_B, hPN_bal, hPN_comm⟩
      rcases hPart1a N (fun a n => smulPN (inA a) n) (fun b n => smulPN (inB b) n)
          hPN_A hPN_B hPN_bal hPN_comm with ⟨_, _, huniqN⟩
      have heqM : ∀ p m, (u p).1.1 m = smulPM p m := by
        intro p m
        have h1 := huniqM (fun q x => (u q).1.1 x) hact1
          (fun a x => congrFun (congrArg (fun y => y.1.1) (huA a)) x)
          (fun b x => congrFun (congrArg (fun y => y.1.1) (huB b)) x) p m
        have h2 := huniqM smulPM hPM (fun _ _ => rfl) (fun _ _ => rfl) p m
        rw [h1, h2]
      have heqN : ∀ p n, (u p).1.2 n = smulPN p n := by
        intro p n
        have h1 := huniqN (fun q x => (u q).1.2 x) hact2
          (fun a x => congrFun (congrArg (fun y => y.1.2) (huA a)) x)
          (fun b x => congrFun (congrArg (fun y => y.1.2) (huB b)) x) p n
        have h2 := huniqN smulPN hPN (fun _ _ => rfl) (fun _ _ => rfl) p n
        rw [h1, h2]
      intro p m
      rw [← heqM p m, ← heqN p (f m)]
      exact (u p).2.2.2 m
  -- Parts 3 & 4: External Künneth tensor product, Hom-tensor adjunction, and DG-module compatibility.
  have hPart34 :
      ∀ (M N T : Type) [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
        (smulA : A → M → M) (smulB : B → N → N) (tmul : M → N → T),
        IsModuleAction smulA → IsModuleAction smulB →
        IsRTensorProduct (fun r m => smulA (ιA r) m) (fun r n => smulB (ιB r) n) tmul →
        ∃ smulPT : P → T → T,
          (IsModuleAction smulPT ∧
            (∀ a m n, smulPT (inA a) (tmul m n) = tmul (smulA a m) n) ∧
            (∀ b m n, smulPT (inB b) (tmul m n) = tmul m (smulB b n))) ∧
          (∀ smulPT' : P → T → T, IsModuleAction smulPT' →
            (∀ a m n, smulPT' (inA a) (tmul m n) = tmul (smulA a m) n) →
            (∀ b m n, smulPT' (inB b) (tmul m n) = tmul m (smulB b n)) →
            ∀ p t, smulPT' p t = smulPT p t) ∧
          (∀ (K : Type) [AddCommGroup K] (smulPK : P → K → K),
            IsModuleAction smulPK →
            (∀ h : T → K, IsLinearMap smulPT smulPK h →
              (∀ m, IsLinearMap smulB (fun b k => smulPK (inB b) k) (fun n => h (tmul m n))) ∧
              (∀ m1 m2 n, h (tmul (m1 + m2) n) = h (tmul m1 n) + h (tmul m2 n)) ∧
              (∀ a m n, h (tmul (smulA a m) n) = smulPK (inA a) (h (tmul m n)))) ∧
            (∀ ψ : M → N → K,
              (∀ m, IsLinearMap smulB (fun b k => smulPK (inB b) k) (ψ m)) →
              (∀ m1 m2 n, ψ (m1 + m2) n = ψ m1 n + ψ m2 n) →
              (∀ a m n, ψ (smulA a m) n = smulPK (inA a) (ψ m n)) →
              ∃ h : T → K,
                (IsLinearMap smulPT smulPK h ∧ ∀ m n, h (tmul m n) = ψ m n) ∧
                (∀ h' : T → K, IsLinearMap smulPT smulPK h' →
                  (∀ m n, h' (tmul m n) = ψ m n) → ∀ t, h' t = h t))) ∧
          (∀ (dM εM : M → M) (dN εN : N → N),
            IsDGModule smulA dM εM → IsDGModule smulB dN εN →
            ∃ (dT εT : T → T),
              IsDGModule smulPT dT εT ∧
              (∀ m n, dT (tmul m n) = tmul (dM m) n + tmul (εM m) (dN n)) ∧
              (∀ m n, εT (tmul m n) = tmul (εM m) (εN n)) ∧
              (∀ dT' εT' : T → T,
                IsAddHom dT' → IsAddHom εT' →
                (∀ m n, dT' (tmul m n) = tmul (dM m) n + tmul (εM m) (dN n)) →
                (∀ m n, εT' (tmul m n) = tmul (εM m) (εN n)) →
                (∀ t, dT' t = dT t) ∧ (∀ t, εT' t = εT t))) := by
    intro M N T _ _ _ smulA smulB tmul hA hB hT
    -- Construct commuting A- and B-actions on T using IsRTensorProduct.
    have hactA_ex : ∀ a : A, ∃ lA : T → T, IsAddHom lA ∧ ∀ m n, lA (tmul m n) = tmul (smulA a m) n := by
      intro a
      have hbil : IsRBilinear (fun r m => smulA (ιA r) m) (fun r n => smulB (ιB r) n)
          (fun m n => tmul (smulA a m) n) := by
        refine ⟨?_, ?_, ?_⟩
        · intro m1 m2 n; dsimp only; rw [hA.2.2.2, hT.1.1]
        · intro m n1 n2; exact hT.1.2.1 (smulA a m) n1 n2
        · intro r m n
          dsimp only
          have hcommA : smulA a (smulA (ιA r) m) = smulA (ιA r) (smulA a m) := by
            rw [← hA.2.1, ← hA.2.1, mul_comm a (ιA r)]
          rw [hcommA]
          exact hT.1.2.2 r (smulA a m) n
      rcases hT.2 T (fun m n => tmul (smulA a m) n) hbil with ⟨lA, hlA, _⟩
      exact ⟨lA, hlA⟩
    have hactB_ex : ∀ b : B, ∃ lB : T → T, IsAddHom lB ∧ ∀ m n, lB (tmul m n) = tmul m (smulB b n) := by
      intro b
      have hbil : IsRBilinear (fun r m => smulA (ιA r) m) (fun r n => smulB (ιB r) n)
          (fun m n => tmul m (smulB b n)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro m1 m2 n; exact hT.1.1 m1 m2 (smulB b n)
        · intro m n1 n2; dsimp only; rw [hB.2.2.2, hT.1.2.1]
        · intro r m n
          dsimp only
          have hcommB : smulB b (smulB (ιB r) n) = smulB (ιB r) (smulB b n) := by
            rw [← hB.2.1, ← hB.2.1, mul_comm b (ιB r)]
          rw [hcommB]
          exact hT.1.2.2 r m (smulB b n)
      rcases hT.2 T (fun m n => tmul m (smulB b n)) hbil with ⟨lB, hlB, _⟩
      exact ⟨lB, hlB⟩
    let smulAT : A → T → T := fun a => Classical.choose (hactA_ex a)
    have hAT_add : ∀ a, IsAddHom (smulAT a) := fun a => (Classical.choose_spec (hactA_ex a)).1
    have hAT_eq : ∀ a m n, smulAT a (tmul m n) = tmul (smulA a m) n :=
      fun a => (Classical.choose_spec (hactA_ex a)).2
    let smulBT : B → T → T := fun b => Classical.choose (hactB_ex b)
    have hBT_add : ∀ b, IsAddHom (smulBT b) := fun b => (Classical.choose_spec (hactB_ex b)).1
    have hBT_eq : ∀ b m n, smulBT b (tmul m n) = tmul m (smulB b n) :=
      fun b => (Classical.choose_spec (hactB_ex b)).2
    have hAT_act : IsModuleAction smulAT := by
      refine ⟨?_, ?_, ?_, hAT_add⟩
      · intro t
        exact tensor_ext hT (h2 := fun x : T => x) (hAT_add 1) (fun _ _ => rfl)
          (fun m n => by rw [hAT_eq, hA.1]) t
      · intro a1 a2 t
        exact tensor_ext hT (hAT_add (a1 * a2)) (isAddHom_comp (hAT_add a2) (hAT_add a1))
          (fun m n => by rw [hAT_eq, hAT_eq, hAT_eq, hA.2.1]) t
      · intro a1 a2 t
        exact tensor_ext hT (hAT_add (a1 + a2)) (isAddHom_add (hAT_add a1) (hAT_add a2))
          (fun m n => by rw [hAT_eq, hAT_eq, hAT_eq, hA.2.2.1, hT.1.1]) t
    have hBT_act : IsModuleAction smulBT := by
      refine ⟨?_, ?_, ?_, hBT_add⟩
      · intro t
        exact tensor_ext hT (h2 := fun x : T => x) (hBT_add 1) (fun _ _ => rfl)
          (fun m n => by rw [hBT_eq, hB.1]) t
      · intro b1 b2 t
        exact tensor_ext hT (hBT_add (b1 * b2)) (isAddHom_comp (hBT_add b2) (hBT_add b1))
          (fun m n => by rw [hBT_eq, hBT_eq, hBT_eq, hB.2.1]) t
      · intro b1 b2 t
        exact tensor_ext hT (hBT_add (b1 + b2)) (isAddHom_add (hBT_add b1) (hBT_add b2))
          (fun m n => by rw [hBT_eq, hBT_eq, hBT_eq, hB.2.2.1, hT.1.2.1]) t
    have hABT_bal : ∀ r t, smulAT (ιA r) t = smulBT (ιB r) t := by
      intro r t
      exact tensor_ext hT (hAT_add (ιA r)) (hBT_add (ιB r))
        (fun m n => by rw [hAT_eq, hBT_eq, hT.1.2.2]) t
    have hABT_comm : ∀ a b t, smulAT a (smulBT b t) = smulBT b (smulAT a t) := by
      intro a b t
      exact tensor_ext hT (isAddHom_comp (hBT_add b) (hAT_add a))
        (isAddHom_comp (hAT_add a) (hBT_add b))
        (fun m n => by rw [hBT_eq, hAT_eq, hAT_eq, hBT_eq]) t
    rcases hPart1a T smulAT smulBT hAT_act hBT_act hABT_bal hABT_comm with
      ⟨smulPT, ⟨hPT_act, hPTA, hPTB⟩, hPT_uniq⟩
    refine ⟨smulPT, ⟨hPT_act, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a m n; rw [hPTA, hAT_eq]
    · intro b m n; rw [hPTB, hBT_eq]
    · intro smulPT' hPT' hPT'A hPT'B p t
      apply hPT_uniq smulPT' hPT'
      · intro a x
        exact tensor_ext hT (hPT'.2.2.2 (inA a)) (hAT_add a)
          (fun m n => by rw [hPT'A, hAT_eq]) x
      · intro b x
        exact tensor_ext hT (hPT'.2.2.2 (inB b)) (hBT_add b)
          (fun m n => by rw [hPT'B, hBT_eq]) x
    · -- Part 3b: Künneth Hom-tensor adjunction.
      intro K _ smulPK hPK
      refine ⟨?_, ?_⟩
      · intro h hh
        refine ⟨?_, ?_, ?_⟩
        · intro m
          refine ⟨fun n1 n2 => by dsimp only; rw [hT.1.2.1, hh.1], fun b n => ?_⟩
          dsimp only; rw [← hBT_eq, ← hPTB, hh.2]
        · intro m1 m2 n
          rw [hT.1.1, hh.1]
        · intro a m n
          rw [← hAT_eq, ← hPTA, hh.2]
      · intro ψ hψB hψ_addL hψA
        have hψ_bil : IsRBilinear (fun r m => smulA (ιA r) m) (fun r n => smulB (ιB r) n) ψ := by
          refine ⟨hψ_addL, fun m n1 n2 => (hψB m).1 n1 n2, ?_⟩
          intro r m n
          dsimp only; rw [hψA (ιA r) m n, hbalP r]; exact ((hψB m).2 (ιB r) n).symm
        rcases hT.2 K ψ hψ_bil with ⟨h, ⟨hh_add, hh_eq⟩, hh_uniq⟩
        have hh_lin : IsLinearMap smulPT smulPK h := by
          rw [hPart2 T K smulPT smulPK h hPT_act hPK]
          refine ⟨⟨hh_add, ?_⟩, ⟨hh_add, ?_⟩⟩
          · intro a t
            exact tensor_ext hT
              (isAddHom_comp (hPT_act.2.2.2 (inA a)) hh_add)
              (isAddHom_comp hh_add (hPK.2.2.2 (inA a)))
              (fun m n => by rw [hPTA, hAT_eq, hh_eq, hh_eq, hψA]) t
          · intro b t
            exact tensor_ext hT
              (isAddHom_comp (hPT_act.2.2.2 (inB b)) hh_add)
              (isAddHom_comp hh_add (hPK.2.2.2 (inB b)))
              (fun m n => by rw [hPTB, hBT_eq, hh_eq, hh_eq]; exact (hψB m).2 b n) t
        refine ⟨h, ⟨hh_lin, hh_eq⟩, ?_⟩
        intro h' hh' hh'_eq t
        exact hh_uniq h' hh'.1 hh'_eq t
    · -- Part 4: DG-module Künneth tensor product.
      intro dM εM dN εN hDGM hDGN
      rcases hDGM with ⟨_, hdM_lin, hεM_lin, hdM2, hεM2, hantiM⟩
      rcases hDGN with ⟨_, hdN_lin, hεN_lin, hdN2, hεN2, hantiN⟩
      have hd_bil : IsRBilinear (fun r m => smulA (ιA r) m) (fun r n => smulB (ιB r) n)
          (fun m n => tmul (dM m) n + tmul (εM m) (dN n)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro m1 m2 n
          dsimp only
          rw [hdM_lin.1, hεM_lin.1, hT.1.1, hT.1.1]
          rw [add_assoc, ← add_assoc (tmul (dM m2) n) (tmul (εM m1) (dN n)) (tmul (εM m2) (dN n)),
            add_comm (tmul (dM m2) n) (tmul (εM m1) (dN n)),
            add_assoc (tmul (εM m1) (dN n)) (tmul (dM m2) n) (tmul (εM m2) (dN n)), ← add_assoc]
        · intro m n1 n2
          dsimp only
          rw [hdN_lin.1, hT.1.2.1, hT.1.2.1]
          rw [add_assoc, ← add_assoc (tmul (dM m) n2) (tmul (εM m) (dN n1)) (tmul (εM m) (dN n2)),
            add_comm (tmul (dM m) n2) (tmul (εM m) (dN n1)),
            add_assoc (tmul (εM m) (dN n1)) (tmul (dM m) n2) (tmul (εM m) (dN n2)), ← add_assoc]
        · intro r m n
          dsimp only
          rw [hdM_lin.2, hεM_lin.2, hT.1.2.2, hT.1.2.2]; dsimp only; rw [← hdN_lin.2]
      have hε_bil : IsRBilinear (fun r m => smulA (ιA r) m) (fun r n => smulB (ιB r) n)
          (fun m n => tmul (εM m) (εN n)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro m1 m2 n; dsimp only; rw [hεM_lin.1, hT.1.1]
        · intro m n1 n2; dsimp only; rw [hεN_lin.1, hT.1.2.1]
        · intro r m n; dsimp only; rw [hεM_lin.2, hT.1.2.2]; dsimp only; rw [← hεN_lin.2]
      rcases hT.2 T _ hd_bil with ⟨dT, ⟨hdT_add, hdT_eq⟩, hdT_uniq⟩
      rcases hT.2 T _ hε_bil with ⟨εT, ⟨hεT_add, hεT_eq⟩, hεT_uniq⟩
      have hdT_lin : IsLinearMap smulPT smulPT dT := by
        rw [hPart2 T T smulPT smulPT dT hPT_act hPT_act]
        refine ⟨⟨hdT_add, ?_⟩, ⟨hdT_add, ?_⟩⟩
        · intro a t
          exact tensor_ext hT
            (isAddHom_comp (hPT_act.2.2.2 (inA a)) hdT_add)
            (isAddHom_comp hdT_add (hPT_act.2.2.2 (inA a)))
            (fun m n => by
              rw [hPTA, hAT_eq, hdT_eq, hdT_eq, hdM_lin.2, hεM_lin.2,
                hPT_act.2.2.2, hPTA, hPTA, hAT_eq, hAT_eq]) t
        · intro b t
          exact tensor_ext hT
            (isAddHom_comp (hPT_act.2.2.2 (inB b)) hdT_add)
            (isAddHom_comp hdT_add (hPT_act.2.2.2 (inB b)))
            (fun m n => by
              rw [hPTB, hBT_eq, hdT_eq, hdT_eq, hdN_lin.2,
                hPT_act.2.2.2, hPTB, hPTB, hBT_eq, hBT_eq]) t
      have hεT_lin : IsLinearMap smulPT smulPT εT := by
        rw [hPart2 T T smulPT smulPT εT hPT_act hPT_act]
        refine ⟨⟨hεT_add, ?_⟩, ⟨hεT_add, ?_⟩⟩
        · intro a t
          exact tensor_ext hT
            (isAddHom_comp (hPT_act.2.2.2 (inA a)) hεT_add)
            (isAddHom_comp hεT_add (hPT_act.2.2.2 (inA a)))
            (fun m n => by
              rw [hPTA, hAT_eq, hεT_eq, hεT_eq, hεM_lin.2, hPTA, hAT_eq]) t
        · intro b t
          exact tensor_ext hT
            (isAddHom_comp (hPT_act.2.2.2 (inB b)) hεT_add)
            (isAddHom_comp hεT_add (hPT_act.2.2.2 (inB b)))
            (fun m n => by
              rw [hPTB, hBT_eq, hεT_eq, hεT_eq, hεN_lin.2, hPTB, hBT_eq]) t
      have hdT2 : ∀ t : T, dT (dT t) = 0 := by
        intro t
        exact tensor_ext hT (isAddHom_comp hdT_add hdT_add) (isAddHom_zero T T)
          (fun m n => by
            rw [hdT_eq, hdT_add, hdT_eq, hdT_eq, hdM2, hantiM, hεM2, hdN2,
              tmul_zero_left hT.1, tmul_zero_right hT.1, zero_add, add_zero,
              tmul_neg_left hT.1, add_neg_cancel]) t
      have hεT2 : ∀ t : T, εT (εT t) = t := by
        intro t
        exact tensor_ext hT (h2 := fun x : T => x)
          (isAddHom_comp hεT_add hεT_add) (fun _ _ => rfl)
          (fun m n => by rw [hεT_eq, hεT_eq, hεM2, hεN2]) t
      have hantiT : ∀ t : T, dT (εT t) = -εT (dT t) := by
        intro t
        exact tensor_ext hT (isAddHom_comp hεT_add hdT_add)
          (isAddHom_neg (isAddHom_comp hdT_add hεT_add))
          (fun m n => by
            rw [hεT_eq, hdT_eq, hdT_eq, hεT_add, hεT_eq, hεT_eq,
              hantiM, hantiN, tmul_neg_left hT.1, tmul_neg_right hT.1, neg_add_comm_eq]) t
      refine ⟨dT, εT, ⟨hPT_act, hdT_lin, hεT_lin, hdT2, hεT2, hantiT⟩, hdT_eq, hεT_eq, ?_⟩
      intro dT' εT' hdT'_add hεT'_add hdT'_eq hεT'_eq
      exact ⟨fun t => hdT_uniq dT' hdT'_add hdT'_eq t, fun t => hεT_uniq εT' hεT'_add hεT'_eq t⟩
  exact ⟨⟨hPart1a, hPart1b⟩, hPart2, hPart34⟩

end OMA.P_mo_35309

theorem OMA.solution : type_of% @OMA.S_mo_35309.main :=
  OMA.P_mo_35309.main_proof
