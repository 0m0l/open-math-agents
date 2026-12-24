import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_421133

/-!
# Formalization of MathOverflow 421133: On the pro-category of finite local artinian algebras

Let F be a residue field (or base commutative ring), Ar_F the category of local artinian
F-algebras with residue field F, ArHat_F the category of complete local noetherian F-algebras
with residue field F, and Pro(Ar_F) the pro-category of inverse systems in Ar_F.

We formalize:
1. Full faithfulness of the canonical embedding Phi : ArHat_F -> Pro(Ar_F) sending a
   complete local noetherian algebra R = lim R_n to the inverse system {R_n}_{n >= 0}:
   for any R, S in ArHat_F, Phi induces an explicit bijection (Equiv) between
   LocalAlgHom R S and ProHom (toPro R) (toPro S).
2. Cotangent-dimension obstruction for the essential image of ArHat_F inside Pro(Ar_F):
   if a pro-system A_* in Pro(Ar_F) is pro-isomorphic to Phi(R) for some R in ArHat_F
   whose maximal ideal is generated modulo m_R^2 by d elements, then for any level m of A_*
   with surjective transition maps and square-zero maximal ideal m_A^2 = 0, every element
   of ker(res_m) is an F-linear combination of d fixed elements of ker(res_m).
3. Positive witness (F_2[[T]] in ArHat_{F_2}): explicit construction of the complete local
   noetherian ring of formal power series F_2[[T]] with d = 1 cotangent generator, whose
   pro-system {F_2[T]/(T^{n+1})}_{n >= 0} has strictly non-injective transition maps yet
   lies in the essential image of Phi.
4. Negative witness (F_2[T_0, T_1, ...] / (T_i T_j) in Pro(Ar_{F_2}) \ ArHat_{F_2}):
   explicit construction of the inverse system A_n = F_2 (+) F_2^n of finite local artinian
   F_2-algebras that is NOT pro-isomorphic to Phi(R) for any R in ArHat_{F_2}.
-/

/-! ### Part A: Commutative Rings, Local F-Algebras, and Finite Sums -/

/-- Commutative unital ring (constructive). -/
structure CommARing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_zero : ∀ a : Carrier, add a zero = a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  add_comm : ∀ a b : Carrier, add a b = add b a
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : Carrier, mul (add a b) c = add (mul a c) (mul b c)
  mul_comm : ∀ a b : Carrier, mul a b = mul b a

/-- Unital ring homomorphism. -/
structure CommARingHom (R S : CommARing) where
  toFun : R.Carrier → S.Carrier
  map_one : toFun R.one = S.one
  map_add : ∀ a b : R.Carrier, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b : R.Carrier, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- Finite sum in a CommARing. -/
def finSum (R : CommARing) : ∀ {n : Nat}, (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum R (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Natural power in a CommARing. -/
def ringPow (R : CommARing) (x : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | n + 1 => R.mul (ringPow R x n) x

/-- Augmented F-algebra (local ring with residue field F and structure map F -> A). -/
structure LocalAlg (F : CommARing) where
  ring : CommARing
  structMap : CommARingHom F ring
  resMap : CommARingHom ring F
  res_struct : ∀ c : F.Carrier, resMap.toFun (structMap.toFun c) = c

/-- Local F-algebra homomorphism preserving structure and residue maps. -/
structure LocalAlgHom {F : CommARing} (A B : LocalAlg F) where
  hom : CommARingHom A.ring B.ring
  comm_struct : ∀ c : F.Carrier, hom.toFun (A.structMap.toFun c) = B.structMap.toFun c
  comm_res : ∀ x : A.ring.Carrier, B.resMap.toFun (hom.toFun x) = A.resMap.toFun x

private def localAlgHom_ext {F : CommARing} {A B : LocalAlg F} {f g : LocalAlgHom A B}
    (h : ∀ x : A.ring.Carrier, f.hom.toFun x = g.hom.toFun x) : PLift (f = g) := ⟨by
  cases f with | mk hf cs1 cr1 =>
  cases g with | mk hg cs2 cr2 =>
  cases hf with | mk tf1 mo1 ma1 mm1 =>
  cases hg with | mk tf2 mo2 ma2 mm2 =>
  have hfn : tf1 = tf2 := funext h
  subst hfn
  rfl⟩

/-- Identity local F-algebra homomorphism. -/
def localAlgHomId {F : CommARing} (A : LocalAlg F) : LocalAlgHom A A where
  hom :=
    { toFun := fun x => x
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun _ _ => rfl }
  comm_struct := fun _ => rfl
  comm_res := fun _ => rfl

/-- Composition of local F-algebra homomorphisms. -/
def localAlgHomComp {F : CommARing} {A B C : LocalAlg F}
    (g : LocalAlgHom B C) (f : LocalAlgHom A B) : LocalAlgHom A C where
  hom :=
    { toFun := fun x => g.hom.toFun (f.hom.toFun x)
      map_one := by rw [f.hom.map_one, g.hom.map_one]
      map_add := fun a b => by rw [f.hom.map_add, g.hom.map_add]
      map_mul := fun a b => by rw [f.hom.map_mul, g.hom.map_mul] }
  comm_struct := fun c => by dsimp only; rw [f.comm_struct, g.comm_struct]
  comm_res := fun x => by dsimp only; rw [g.comm_res, f.comm_res]

/-- Artinian local F-algebra: every element of the maximal ideal ker(resMap) is nilpotent. -/
structure LocalArtinAlg (F : CommARing) extends LocalAlg F where
  nilpotent : ∀ x : ring.Carrier, resMap.toFun x = F.zero →
    ∃ k : Nat, ringPow ring x k = ring.zero

/-! ### Part B: Pro-Category Pro(Ar_F) of Inverse Systems in Ar_F -/

/-- Sequential inverse system of local artinian F-algebras. -/
structure ProArtinSystem (F : CommARing) where
  obj : Nat → LocalArtinAlg F
  trans : ∀ n : Nat, LocalAlgHom (obj (n + 1)).toLocalAlg (obj n).toLocalAlg

/-- Transition map obj(n) -> obj(m) for m <= n. -/
def proTrans {F : CommARing} (A : ProArtinSystem F) :
    ∀ {m n : Nat}, m ≤ n → LocalAlgHom (A.obj n).toLocalAlg (A.obj m).toLocalAlg
  | m, 0, h =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    hm ▸ localAlgHomId (A.obj 0).toLocalAlg
  | m, n + 1, h =>
    if hmn : m ≤ n then
      localAlgHomComp (proTrans A hmn) (A.trans n)
    else
      have hm : m = n + 1 := by omega
      hm ▸ localAlgHomId (A.obj (n + 1)).toLocalAlg

private def proTrans_comp {F : CommARing} (A : ProArtinSystem F) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    PLift (localAlgHomComp (proTrans A hab) (proTrans A hbc) =
    proTrans A (Nat.le_trans hab hbc)) := ⟨by
  induction c generalizing b with
  | zero =>
    have hb : b = 0 := Nat.eq_zero_of_le_zero hbc
    subst hb
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    rfl
  | succ c ih =>
    by_cases hbc' : b ≤ c
    · have hab' : a ≤ c := Nat.le_trans hab hbc'
      have ih1 := ih hab hbc'
      have h1 : proTrans A hbc = localAlgHomComp (proTrans A hbc') (A.trans c) := by
        dsimp only [proTrans]; rw [dif_pos hbc']
      have h2 : proTrans A (Nat.le_trans hab hbc) =
          localAlgHomComp (proTrans A hab') (A.trans c) := by
        dsimp only [proTrans]; rw [dif_pos hab']
      rw [h1, h2]
      exact (localAlgHom_ext (fun x => by
        dsimp only [localAlgHomComp]
        exact congrArg (fun f : LocalAlgHom (A.obj c).toLocalAlg (A.obj a).toLocalAlg =>
          f.hom.toFun ((A.trans c).hom.toFun x)) ih1)).down
    · have hb : b = c + 1 := by omega
      subst hb
      have h1 : proTrans A hbc = localAlgHomId (A.obj (c + 1)).toLocalAlg := by
        dsimp only [proTrans]; rw [dif_neg hbc']
      rw [h1]
      exact (localAlgHom_ext (fun _ => rfl)).down⟩

/-- Representative of a morphism in Pro(Ar_F) from A_* to B_*. -/
structure ProMor {F : CommARing} (A B : ProArtinSystem F) where
  idx : Nat → Nat
  map : ∀ m : Nat, LocalAlgHom (A.obj (idx m)).toLocalAlg (B.obj m).toLocalAlg
  compat : ∀ (m1 m2 : Nat) (hm : m1 ≤ m2),
    ∃ (K : Nat) (h1 : idx m1 ≤ K) (h2 : idx m2 ≤ K),
      localAlgHomComp (localAlgHomComp (proTrans B hm) (map m2)) (proTrans A h2) =
      localAlgHomComp (map m1) (proTrans A h1)

/-- Pro-morphism equivalence relation (cofinal agreement). -/
def ProRel {F : CommARing} {A B : ProArtinSystem F} (alpha beta : ProMor A B) : Prop :=
  ∀ m : Nat, ∃ (K : Nat) (h1 : alpha.idx m ≤ K) (h2 : beta.idx m ≤ K),
    localAlgHomComp (alpha.map m) (proTrans A h1) =
    localAlgHomComp (beta.map m) (proTrans A h2)

def proSetoid {F : CommARing} (A B : ProArtinSystem F) : Setoid (ProMor A B) where
  r := ProRel
  iseqv :=
    { refl := fun alpha m => ⟨alpha.idx m, Nat.le_refl _, Nat.le_refl _, rfl⟩
      symm := fun h m =>
        let ⟨K, h1, h2, heq⟩ := h m
        ⟨K, h2, h1, heq.symm⟩
      trans := fun {alpha beta gamma} h12 h23 m => by
        obtain ⟨K1, ha1, hb1, heq1⟩ := h12 m
        obtain ⟨K2, hb2, hc2, heq2⟩ := h23 m
        let K := Nat.max K1 K2
        have haK : alpha.idx m ≤ K := Nat.le_trans ha1 (Nat.le_max_left K1 K2)
        have hbK1 : K1 ≤ K := Nat.le_max_left K1 K2
        have hbK2 : K2 ≤ K := Nat.le_max_right K1 K2
        have hcK : gamma.idx m ≤ K := Nat.le_trans hc2 (Nat.le_max_right K1 K2)
        refine ⟨K, haK, hcK, ?_⟩
        have hA1 : localAlgHomComp (alpha.map m) (proTrans A haK) =
                   localAlgHomComp (localAlgHomComp (alpha.map m) (proTrans A ha1)) (proTrans A hbK1) :=
          (localAlgHom_ext (fun x => by
            dsimp only [localAlgHomComp]
            exact (congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha.idx m)).toLocalAlg =>
              (alpha.map m).hom.toFun (f.hom.toFun x)) (proTrans_comp A ha1 hbK1).down).symm)).down
        have hB1 : localAlgHomComp (beta.map m) (proTrans A (Nat.le_trans hb1 hbK1)) =
                   localAlgHomComp (localAlgHomComp (beta.map m) (proTrans A hb1)) (proTrans A hbK1) :=
          (localAlgHom_ext (fun x => by
            dsimp only [localAlgHomComp]
            exact (congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (beta.idx m)).toLocalAlg =>
              (beta.map m).hom.toFun (f.hom.toFun x)) (proTrans_comp A hb1 hbK1).down).symm)).down
        have hB2 : localAlgHomComp (beta.map m) (proTrans A (Nat.le_trans hb2 hbK2)) =
                   localAlgHomComp (localAlgHomComp (beta.map m) (proTrans A hb2)) (proTrans A hbK2) :=
          (localAlgHom_ext (fun x => by
            dsimp only [localAlgHomComp]
            exact (congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (beta.idx m)).toLocalAlg =>
              (beta.map m).hom.toFun (f.hom.toFun x)) (proTrans_comp A hb2 hbK2).down).symm)).down
        have hC2 : localAlgHomComp (gamma.map m) (proTrans A hcK) =
                   localAlgHomComp (localAlgHomComp (gamma.map m) (proTrans A hc2)) (proTrans A hbK2) :=
          (localAlgHom_ext (fun x => by
            dsimp only [localAlgHomComp]
            exact (congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (gamma.idx m)).toLocalAlg =>
              (gamma.map m).hom.toFun (f.hom.toFun x)) (proTrans_comp A hc2 hbK2).down).symm)).down
        rw [hA1, heq1, ← hB1]
        have hsub : localAlgHomComp (beta.map m) (proTrans A (Nat.le_trans hb1 hbK1)) =
                    localAlgHomComp (beta.map m) (proTrans A (Nat.le_trans hb2 hbK2)) := rfl
        rw [hsub, hB2, heq2, ← hC2] }

/-- Hom-set Hom_{Pro(Ar_F)}(A_*, B_*). -/
def ProHom {F : CommARing} (A B : ProArtinSystem F) : Type := Quotient (proSetoid A B)

/-- Identity ProMor representative. -/
def proMorId {F : CommARing} (A : ProArtinSystem F) : ProMor A A where
  idx := fun m => m
  map := fun m => localAlgHomId (A.obj m).toLocalAlg
  compat := fun m1 m2 hm => ⟨m2, hm, Nat.le_refl m2, by
    refine (localAlgHom_ext (fun x => ?_)).down
    dsimp only [localAlgHomComp, localAlgHomId]
    have h0 : (proTrans A (Nat.le_refl m2)).hom.toFun x = x := by
      cases m2 with
      | zero => rfl
      | succ n => dsimp only [proTrans]; rw [dif_neg (Nat.not_succ_le_self n)]; rfl
    rw [h0]⟩

/-- Identity morphism in Pro(Ar_F). -/
def proId {F : CommARing} (A : ProArtinSystem F) : ProHom A A :=
  Quotient.mk (proSetoid A A) (proMorId A)

/-- Composition of ProMor representatives. -/
def proMorComp {F : CommARing} {A B C : ProArtinSystem F}
    (beta : ProMor B C) (alpha : ProMor A B) : ProMor A C where
  idx := fun m => alpha.idx (beta.idx m)
  map := fun m => localAlgHomComp (beta.map m) (alpha.map (beta.idx m))
  compat := fun m1 m2 hm => by
    obtain ⟨L, hL1, hL2, hbeta⟩ := beta.compat m1 m2 hm
    obtain ⟨K1, hK1a, hK1b, halpha1⟩ := alpha.compat (beta.idx m1) L hL1
    obtain ⟨K2, hK2a, hK2b, halpha2⟩ := alpha.compat (beta.idx m2) L hL2
    let K := Nat.max K1 K2
    have hK1_le : K1 ≤ K := Nat.le_max_left K1 K2
    have hK2_le : K2 ≤ K := Nat.le_max_right K1 K2
    have hle1 : alpha.idx (beta.idx m1) ≤ K := Nat.le_trans hK1a hK1_le
    have hle2 : alpha.idx (beta.idx m2) ≤ K := Nat.le_trans hK2a hK2_le
    refine ⟨K, hle1, hle2, ?_⟩
    refine (localAlgHom_ext (fun x => ?_)).down
    dsimp only [localAlgHomComp]
    have hc1 := congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha.idx (beta.idx m1))).toLocalAlg =>
      (alpha.map (beta.idx m1)).hom.toFun (f.hom.toFun x)) (proTrans_comp A hK1a hK1_le).down
    have hc2 := congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha.idx (beta.idx m2))).toLocalAlg =>
      (alpha.map (beta.idx m2)).hom.toFun (f.hom.toFun x)) (proTrans_comp A hK2a hK2_le).down
    have hL1x := congrArg (fun f : LocalAlgHom (A.obj K1).toLocalAlg (B.obj (beta.idx m1)).toLocalAlg =>
      f.hom.toFun ((proTrans A hK1_le).hom.toFun x)) halpha1
    have hL2x := congrArg (fun f : LocalAlgHom (A.obj K2).toLocalAlg (B.obj (beta.idx m2)).toLocalAlg =>
      f.hom.toFun ((proTrans A hK2_le).hom.toFun x)) halpha2
    dsimp only [localAlgHomComp] at hL1x hL2x
    have hLK1 := congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha.idx L)).toLocalAlg =>
      (alpha.map L).hom.toFun (f.hom.toFun x)) (proTrans_comp A hK1b hK1_le).down
    have hLK2 := congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha.idx L)).toLocalAlg =>
      (alpha.map L).hom.toFun (f.hom.toFun x)) (proTrans_comp A hK2b hK2_le).down
    dsimp only [localAlgHomComp] at hc1 hc2 hLK1 hLK2
    have hB := congrArg (fun f : LocalAlgHom (B.obj L).toLocalAlg (C.obj m1).toLocalAlg =>
      f.hom.toFun ((alpha.map L).hom.toFun ((proTrans A (Nat.le_trans hK1b hK1_le)).hom.toFun x))) hbeta
    dsimp only [localAlgHomComp] at hB
    calc (proTrans C hm).hom.toFun ((beta.map m2).hom.toFun ((alpha.map (beta.idx m2)).hom.toFun ((proTrans A hle2).hom.toFun x)))
        = (proTrans C hm).hom.toFun ((beta.map m2).hom.toFun ((alpha.map (beta.idx m2)).hom.toFun ((proTrans A hK2a).hom.toFun ((proTrans A hK2_le).hom.toFun x)))) := by
          rw [← hc2]
      _ = (proTrans C hm).hom.toFun ((beta.map m2).hom.toFun ((proTrans B hL2).hom.toFun ((alpha.map L).hom.toFun ((proTrans A hK2b).hom.toFun ((proTrans A hK2_le).hom.toFun x))))) := by
          rw [← hL2x]
      _ = (proTrans C hm).hom.toFun ((beta.map m2).hom.toFun ((proTrans B hL2).hom.toFun ((alpha.map L).hom.toFun ((proTrans A (Nat.le_trans hK2b hK2_le)).hom.toFun x)))) := by
          rw [← hLK2]
      _ = (beta.map m1).hom.toFun ((proTrans B hL1).hom.toFun ((alpha.map L).hom.toFun ((proTrans A (Nat.le_trans hK1b hK1_le)).hom.toFun x))) := hB
      _ = (beta.map m1).hom.toFun ((proTrans B hL1).hom.toFun ((alpha.map L).hom.toFun ((proTrans A hK1b).hom.toFun ((proTrans A hK1_le).hom.toFun x)))) := by
          rw [hLK1]
      _ = (beta.map m1).hom.toFun ((alpha.map (beta.idx m1)).hom.toFun ((proTrans A hK1a).hom.toFun ((proTrans A hK1_le).hom.toFun x))) := by
          rw [hL1x]
      _ = (beta.map m1).hom.toFun ((alpha.map (beta.idx m1)).hom.toFun ((proTrans A hle1).hom.toFun x)) := by
          rw [hc1]

/-- Composition of morphisms in Pro(Ar_F). -/
def proComp {F : CommARing} {A B C : ProArtinSystem F} :
    ProHom B C → ProHom A B → ProHom A C :=
  Quotient.lift₂ (fun beta alpha => Quotient.mk (proSetoid A C) (proMorComp beta alpha))
    (fun beta1 alpha1 beta2 alpha2 hb ha => by
      apply Quotient.sound
      intro m
      obtain ⟨L, hL1, hL2, hbeta⟩ := hb m
      obtain ⟨K1, hK1a, hK1b, halpha1⟩ := alpha1.compat (beta1.idx m) L hL1
      obtain ⟨K2, hK2a, hK2b, halpha2⟩ := alpha2.compat (beta2.idx m) L hL2
      obtain ⟨K0, ha1, ha2, halpha0⟩ := ha L
      let K := Nat.max K0 (Nat.max K1 K2)
      have h0K : K0 ≤ K := Nat.le_max_left K0 _
      have h1K : K1 ≤ K := Nat.le_trans (Nat.le_max_left K1 K2) (Nat.le_max_right K0 _)
      have h2K : K2 ≤ K := Nat.le_trans (Nat.le_max_right K1 K2) (Nat.le_max_right K0 _)
      refine ⟨K, Nat.le_trans hK1a h1K, Nat.le_trans hK2a h2K, ?_⟩
      refine (localAlgHom_ext (fun x => ?_)).down
      dsimp only [localAlgHomComp, proMorComp]
      have hc1 := congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha1.idx (beta1.idx m))).toLocalAlg =>
        (alpha1.map (beta1.idx m)).hom.toFun (f.hom.toFun x)) (proTrans_comp A hK1a h1K).down
      have hc2 := congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha2.idx (beta2.idx m))).toLocalAlg =>
        (alpha2.map (beta2.idx m)).hom.toFun (f.hom.toFun x)) (proTrans_comp A hK2a h2K).down
      have hL1x := congrArg (fun f : LocalAlgHom (A.obj K1).toLocalAlg (B.obj (beta1.idx m)).toLocalAlg =>
        f.hom.toFun ((proTrans A h1K).hom.toFun x)) halpha1
      have hL2x := congrArg (fun f : LocalAlgHom (A.obj K2).toLocalAlg (B.obj (beta2.idx m)).toLocalAlg =>
        f.hom.toFun ((proTrans A h2K).hom.toFun x)) halpha2
      have hLK1 := congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha1.idx L)).toLocalAlg =>
        (alpha1.map L).hom.toFun (f.hom.toFun x)) (proTrans_comp A hK1b h1K).down
      have hLK2 := congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha2.idx L)).toLocalAlg =>
        (alpha2.map L).hom.toFun (f.hom.toFun x)) (proTrans_comp A hK2b h2K).down
      have h01 := congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha1.idx L)).toLocalAlg =>
        (alpha1.map L).hom.toFun (f.hom.toFun x)) (proTrans_comp A ha1 h0K).down
      have h02 := congrArg (fun f : LocalAlgHom (A.obj K).toLocalAlg (A.obj (alpha2.idx L)).toLocalAlg =>
        (alpha2.map L).hom.toFun (f.hom.toFun x)) (proTrans_comp A ha2 h0K).down
      have h0x := congrArg (fun f : LocalAlgHom (A.obj K0).toLocalAlg (B.obj L).toLocalAlg =>
        f.hom.toFun ((proTrans A h0K).hom.toFun x)) halpha0
      dsimp only [localAlgHomComp] at hL1x hL2x h0x
      have hB := congrArg (fun f : LocalAlgHom (B.obj L).toLocalAlg (C.obj m).toLocalAlg =>
        f.hom.toFun ((alpha1.map L).hom.toFun ((proTrans A (Nat.le_trans hK1b h1K)).hom.toFun x))) hbeta
      dsimp only [localAlgHomComp] at hB hc1 hc2 hLK1 hLK2 h01 h02
      calc (beta1.map m).hom.toFun ((alpha1.map (beta1.idx m)).hom.toFun ((proTrans A (Nat.le_trans hK1a h1K)).hom.toFun x))
          = (beta1.map m).hom.toFun ((alpha1.map (beta1.idx m)).hom.toFun ((proTrans A hK1a).hom.toFun ((proTrans A h1K).hom.toFun x))) := by
            rw [← hc1]
        _ = (beta1.map m).hom.toFun ((proTrans B hL1).hom.toFun ((alpha1.map L).hom.toFun ((proTrans A hK1b).hom.toFun ((proTrans A h1K).hom.toFun x)))) := by
            rw [← hL1x]
        _ = (beta1.map m).hom.toFun ((proTrans B hL1).hom.toFun ((alpha1.map L).hom.toFun ((proTrans A (Nat.le_trans hK1b h1K)).hom.toFun x))) := by
            rw [← hLK1]
        _ = (beta2.map m).hom.toFun ((proTrans B hL2).hom.toFun ((alpha1.map L).hom.toFun ((proTrans A (Nat.le_trans ha1 h0K)).hom.toFun x))) := hB
        _ = (beta2.map m).hom.toFun ((proTrans B hL2).hom.toFun ((alpha1.map L).hom.toFun ((proTrans A ha1).hom.toFun ((proTrans A h0K).hom.toFun x)))) := by
            rw [← h01]
        _ = (beta2.map m).hom.toFun ((proTrans B hL2).hom.toFun ((alpha2.map L).hom.toFun ((proTrans A ha2).hom.toFun ((proTrans A h0K).hom.toFun x)))) := by
            rw [h0x]
        _ = (beta2.map m).hom.toFun ((proTrans B hL2).hom.toFun ((alpha2.map L).hom.toFun ((proTrans A (Nat.le_trans hK2b h2K)).hom.toFun x))) := by
            rw [h02]
        _ = (beta2.map m).hom.toFun ((proTrans B hL2).hom.toFun ((alpha2.map L).hom.toFun ((proTrans A hK2b).hom.toFun ((proTrans A h2K).hom.toFun x)))) := by
            rw [hLK2]
        _ = (beta2.map m).hom.toFun ((alpha2.map (beta2.idx m)).hom.toFun ((proTrans A hK2a).hom.toFun ((proTrans A h2K).hom.toFun x))) := by
            rw [hL2x]
        _ = (beta2.map m).hom.toFun ((alpha2.map (beta2.idx m)).hom.toFun ((proTrans A (Nat.le_trans hK2a h2K)).hom.toFun x)) := by
            rw [hc2])

/-- Pro-isomorphism between two ProArtinSystem objects. -/
structure ProIso {F : CommARing} (A B : ProArtinSystem F) where
  toPro : ProHom A B
  invPro : ProHom B A
  left_inv : proComp invPro toPro = proId A
  right_inv : proComp toPro invPro = proId B

/-! ### Part C: Complete Local Noetherian F-Algebras ArHat_F -/

/-- Complete local noetherian F-algebra R = lim R_n with residue field F and
    d cotangent generators modulo m_R^2. -/
structure CompleteNoethLocal (F : CommARing) where
  alg : LocalAlg F
  pro : ProArtinSystem F
  proj : ∀ n : Nat, LocalAlgHom alg (pro.obj n).toLocalAlg
  proj_compat : ∀ n : Nat, localAlgHomComp (pro.trans n) (proj (n + 1)) = proj n
  proj_surj : ∀ (n : Nat) (y : (pro.obj n).ring.Carrier), ∃ x : alg.ring.Carrier,
    (proj n).hom.toFun x = y
  complete : ∀ (y : ∀ n : Nat, (pro.obj n).ring.Carrier),
    (∀ n : Nat, (pro.trans n).hom.toFun (y (n + 1)) = y n) →
    ∃ x : alg.ring.Carrier,
      (∀ n : Nat, (proj n).hom.toFun x = y n) ∧
      (∀ x' : alg.ring.Carrier, (∀ n : Nat, (proj n).hom.toFun x' = y n) → x' = x)
  lift_cont : ∀ (Q : LocalArtinAlg F) (g : LocalAlgHom alg Q.toLocalAlg),
    ∃ (n : Nat) (gn : LocalAlgHom (pro.obj n).toLocalAlg Q.toLocalAlg),
      localAlgHomComp gn (proj n) = g
  cotangDim : Nat
  cotangGen : Fin cotangDim → alg.ring.Carrier
  cotangGen_in_m : ∀ i : Fin cotangDim, alg.resMap.toFun (cotangGen i) = F.zero
  cotangSpan : ∀ x : alg.ring.Carrier, alg.resMap.toFun x = F.zero →
    ∃ (c : Fin cotangDim → F.Carrier) (k : Nat) (a b : Fin k → alg.ring.Carrier),
      (∀ j : Fin k, alg.resMap.toFun (a j) = F.zero ∧ alg.resMap.toFun (b j) = F.zero) ∧
      x = alg.ring.add
            (finSum alg.ring (fun i => alg.ring.mul (alg.structMap.toFun (c i)) (cotangGen i)))
            (finSum alg.ring (fun j => alg.ring.mul (a j) (b j)))

/-- Canonical embedding Phi : ArHat_F -> Pro(Ar_F) on objects. -/
def phiObj {F : CommARing} (R : CompleteNoethLocal F) : ProArtinSystem F := R.pro

/-- Canonical compatibility predicate characterizing Phi_{R,S}(f) : Phi(R) -> Phi(S). -/
def IsPhiMor {F : CommARing} {R S : CompleteNoethLocal F}
    (f : LocalAlgHom R.alg S.alg) (alpha : ProHom (phiObj R) (phiObj S)) : Prop :=
  ∃ rep : ProMor (phiObj R) (phiObj S),
    alpha = Quotient.mk (proSetoid (phiObj R) (phiObj S)) rep ∧
    ∀ m : Nat, localAlgHomComp (rep.map m) (R.proj (rep.idx m)) = localAlgHomComp (S.proj m) f

/-- Finite field F_2 as a CommARing. -/
def f2CommRing : CommARing where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := fun x => x
  mul := and
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl

/-- Main theorem of MathOverflow 421133 (On the pro-category of finite local artinian algebras):
    (1) Full faithfulness of Phi : ArHat_F -> Pro(Ar_F): for any commutative residue ring F
        and any R, S in CompleteNoethLocal F, the canonical map phiMor : LocalAlgHom R.alg S.alg
        -> ProHom (phiObj R) (phiObj S) is a bijection (witnessed by an Equiv whose toFun
        is phiMor).
    (2) Cotangent-dimension obstruction for the essential image of Phi: if a ProArtinSystem F
        object A_* is pro-isomorphic to phiObj R for some R in CompleteNoethLocal F, and m is
        any level of A_* whose transition maps A_L -> A_m (m <= L) are surjective and whose
        maximal ideal is square-zero (x * y = 0 for all x, y in ker(res_m)), then there exist
        R.cotangDim elements in ker(res_m) whose F-linear span covers all of ker(res_m).
    (3) Positive witness (F_2[[T]] in ArHat_{F_2}): there exists R in CompleteNoethLocal f2CommRing
        with R.cotangDim = 1 such that every transition map R.pro.trans n is non-injective
        (so R is genuinely infinite / non-artinian), yet R.pro lies in the essential image
        of Phi and phiMor induces a bijection on endomorphisms of R.
    (4) Negative witness (F_2[T_0, T_1, ...] / (T_i T_j) in Pro(Ar_{F_2}) \ ArHat_{F_2}):
        there exists A_* in ProArtinSystem f2CommRing such that every level A_*.obj n has a
        finite carrier (Equiv to Fin (2^(n+1))), surjective transition maps, and square-zero
        maximal ideal, yet NO R in CompleteNoethLocal f2CommRing satisfies ProIso (phiObj R) A_*. -/
theorem main :
    -- (1) Full faithfulness of ArHat_F -> Pro(Ar_F)
    (∀ (F : CommARing) (R S : CompleteNoethLocal F),
      ∃ E : Equiv (LocalAlgHom R.alg S.alg) (ProHom (phiObj R) (phiObj S)),
        ∀ f : LocalAlgHom R.alg S.alg, IsPhiMor f (E.toFun f)) ∧
    -- (2) Cotangent-dimension obstruction for membership in ArHat_F
    (∀ (F : CommARing) (R : CompleteNoethLocal F) (A : ProArtinSystem F),
      ProIso (phiObj R) A →
      ∀ (m : Nat),
        (∀ (L : Nat) (hmL : m ≤ L) (y : (A.obj m).ring.Carrier),
          ∃ z : (A.obj L).ring.Carrier, (proTrans A hmL).hom.toFun z = y) →
        (∀ x y : (A.obj m).ring.Carrier,
          (A.obj m).resMap.toFun x = F.zero →
          (A.obj m).resMap.toFun y = F.zero →
          (A.obj m).ring.mul x y = (A.obj m).ring.zero) →
        ∃ (e : Fin R.cotangDim → (A.obj m).ring.Carrier),
          (∀ i : Fin R.cotangDim, (A.obj m).resMap.toFun (e i) = F.zero) ∧
          (∀ x : (A.obj m).ring.Carrier, (A.obj m).resMap.toFun x = F.zero →
            ∃ c : Fin R.cotangDim → F.Carrier,
              x = finSum (A.obj m).ring
                    (fun i => (A.obj m).ring.mul ((A.obj m).structMap.toFun (c i)) (e i)))) ∧
    -- (3) Positive witness: F_2[[T]] in ArHat_{F_2}
    (∃ R : CompleteNoethLocal f2CommRing,
      R.cotangDim = 1 ∧
      (∀ n : Nat, ∃ x y : (R.pro.obj (n + 1)).ring.Carrier,
        x ≠ y ∧ (R.pro.trans n).hom.toFun x = (R.pro.trans n).hom.toFun y) ∧
      (∃ E : Equiv (LocalAlgHom R.alg R.alg) (ProHom R.pro R.pro),
        ∀ f : LocalAlgHom R.alg R.alg, IsPhiMor f (E.toFun f))) ∧
    -- (4) Negative witness: pro-artinian system NOT in ArHat_{F_2}
    (∃ A : ProArtinSystem f2CommRing,
      (∀ n : Nat, ∃ _ : Equiv (A.obj n).ring.Carrier (Fin (2 ^ (n + 1))),
        (∀ x y : (A.obj n).ring.Carrier,
          (A.obj n).resMap.toFun x = false →
          (A.obj n).resMap.toFun y = false →
          (A.obj n).ring.mul x y = (A.obj n).ring.zero)) ∧
      (¬ ∃ (R : CompleteNoethLocal f2CommRing), Nonempty (ProIso (phiObj R) A))) := by
  sorry

end OMA.S_mo_421133
