import OMAStatements.S_mo_341439
import Mathlib.Data.Fintype.Basic

namespace OMA.S_mo_341439.Proof

private lemma addZero {R : CRing} (A : RAlg R) (a : A.carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma addCancel {R : CRing} (A : RAlg R) {a b c : A.carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h' := congrArg (A.add (A.neg a)) h
  simpa only [← A.add_assoc, A.add_left_neg, A.zero_add] using h'

private lemma mapZero {R S : CRing} {A : RAlg R} {B : RAlg S}
    (f : A.carrier → B.carrier) (hf : ∀ a b, f (A.add a b) = B.add (f a) (f b)) :
    f A.zero = B.zero := by
  apply addCancel B (a := f A.zero)
  rw [addZero, ← hf, A.zero_add]

private lemma mapNeg {R S : CRing} {A : RAlg R} {B : RAlg S}
    (f : A.carrier → B.carrier) (hf : ∀ a b, f (A.add a b) = B.add (f a) (f b))
    (a : A.carrier) : f (A.neg a) = B.neg (f a) := by
  apply addCancel B (a := f a)
  rw [B.add_comm (f a) (f (A.neg a)), ← hf, A.add_left_neg, mapZero f hf,
    B.add_comm (f a), B.add_left_neg]

private lemma mulZero {R : CRing} (A : RAlg R) (a : A.carrier) :
    A.mul a A.zero = A.zero :=
  mapZero (A.mul a) (A.left_distrib a)

private lemma zeroMul {R : CRing} (A : RAlg R) (a : A.carrier) :
    A.mul A.zero a = A.zero := by
  rw [A.mul_comm, mulZero]

private lemma mulOne {R : CRing} (A : RAlg R) (a : A.carrier) :
    A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

private lemma zeroSmul {R : CRing} (A : RAlg R) (a : A.carrier) :
    A.smul R.zero a = A.zero := by
  apply addCancel A (a := A.smul R.zero a)
  rw [addZero, ← A.add_smul, R.zero_add]

private lemma mapSums {R S : CRing} {A : RAlg R} {B : RAlg S}
    (f : A.carrier → B.carrier) (hf : ∀ a b, f (A.add a b) = B.add (f a) (f b))
    (L : List A.carrier) : f (algListSum A L) = algListSum B (L.map f) := by
  induction L with
  | nil => exact mapZero f hf
  | cons a L ih => simp only [algListSum, List.map_cons, hf, ih]

private lemma sumOff {R : CRing} {A : RAlg R} {ι : Type} (L : List ι)
    (f : ι → A.carrier) (h : ∀ i ∈ L, f i = A.zero) :
    algListSum A (L.map f) = A.zero := by
  induction L with
  | nil => rfl
  | cons i L ih =>
      rw [List.map_cons, algListSum, h i (by simp), A.zero_add]
      exact ih (fun j hj => h j (by simp [hj]))

private lemma sumAt {R : CRing} {A : RAlg R} {ι : Type} (L : List ι)
    (hL : NoDup L) (i : ι) (hi : i ∈ L) (f : ι → A.carrier)
    (h : ∀ j ∈ L, j ≠ i → f j = A.zero) : algListSum A (L.map f) = f i := by
  induction hL with
  | nil => cases hi
  | @cons j L hj hL ih =>
      rw [List.map_cons, algListSum]
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [sumOff L f (fun k hk => h k (List.mem_cons_of_mem _ hk)
            (fun he => hj (he ▸ hk))), addZero]
      · rw [h j (by simp) (fun he => hj (he.symm ▸ hi)), A.zero_add]
        exact ih hi (fun k hk => h k (List.mem_cons_of_mem _ hk))

private lemma eigenAt {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A}
    {i : M.carrier} {a : A.carrier} (h : IsEigen C i a) : C.coeff a i = a := by
  have he := h i
  split at he
  · exact he
  · contradiction

private lemma eigenOff {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A}
    {i j : M.carrier} {a : A.carrier} (h : IsEigen C i a) (hne : j ≠ i) :
    C.coeff a j = A.zero := by
  have he := h j
  split at he
  · contradiction
  · exact he

private lemma eigenIntro {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A}
    {i : M.carrier} {a : A.carrier} (hi : C.coeff a i = a)
    (ho : ∀ j, j ≠ i → C.coeff a j = A.zero) : IsEigen C i a := by
  intro j
  split
  · subst j
    exact hi
  · exact ho j (by assumption)

private lemma eigenSum {R : CRing} {M : AbGrp} {A B : RAlg R} {C : DiagCoaction M A}
    {i : M.carrier} {a : A.carrier} (ha : IsEigen C i a)
    (f : M.carrier → A.carrier → B.carrier) (hf : ∀ j, f j A.zero = B.zero) :
    algListSum B ((C.supp a).map (fun j => f j (C.coeff a j))) = f i a := by
  by_cases hm : i ∈ C.supp a
  · rw [sumAt (C.supp a) (C.supp_nodup a) i hm
      (fun j => f j (C.coeff a j)) (fun j _ hj => by rw [eigenOff ha hj, hf]), eigenAt ha]
  · have hz : a = A.zero := (eigenAt ha).symm.trans (C.supp_spec a i hm)
    rw [sumOff (C.supp a) (fun j => f j (C.coeff a j))
      (fun j hj => by rw [eigenOff ha (fun h => hm (h ▸ hj)), hf])]
    rw [hz, hf]

private lemma subEq {M : AbGrp} {i j k : M.carrier} :
    M.add k (M.neg i) = j ↔ k = M.add i j := by
  constructor
  · intro h
    calc
      k = M.add k M.zero := by rw [M.add_comm, M.zero_add]
      _ = M.add (M.add k (M.neg i)) i := by rw [M.add_assoc, M.add_left_neg]
      _ = M.add i j := by rw [h, M.add_comm]
  · rintro rfl
    rw [M.add_comm i j, M.add_assoc, M.add_comm i (M.neg i), M.add_left_neg,
      M.add_comm, M.zero_add]

private lemma eigenMul {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A}
    {i j : M.carrier} {a b : A.carrier} (ha : IsEigen C i a) (hb : IsEigen C j b) :
    IsEigen C (M.add i j) (A.mul a b) := by
  have h (k : M.carrier) :
      C.coeff (A.mul a b) k = A.mul a (C.coeff b (M.add k (M.neg i))) :=
    (C.coeff_mul a b k).trans (eigenSum ha (fun η x => A.mul x (C.coeff b (M.add k (M.neg η))))
      (fun _ => zeroMul A _))
  apply eigenIntro
  · rw [h, show M.add (M.add i j) (M.neg i) = j from subEq.mpr rfl, eigenAt hb]
  · intro k hk
    rw [h, eigenOff hb (fun he => hk (subEq.mp he)), mulZero]

private lemma eigenAdd {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A}
    {i : M.carrier} {a b : A.carrier} (ha : IsEigen C i a) (hb : IsEigen C i b) :
    IsEigen C i (A.add a b) := by
  apply eigenIntro
  · rw [C.coeff_add, eigenAt ha, eigenAt hb]
  · intro j hj
    rw [C.coeff_add, eigenOff ha hj, eigenOff hb hj, A.zero_add]

private lemma eigenNeg {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A}
    {i : M.carrier} {a : A.carrier} (ha : IsEigen C i a) :
    IsEigen C i (A.neg a) := by
  have h (j : M.carrier) := mapNeg (fun b => C.coeff b j) (fun x y => C.coeff_add x y j) a
  apply eigenIntro
  · rw [h, eigenAt ha]
  · intro j hj
    rw [h, eigenOff ha hj, ← addZero A (A.neg A.zero), A.add_left_neg]

private lemma eigenSmul {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A}
    {i : M.carrier} {a : A.carrier} (r : R.carrier) (ha : IsEigen C i a) :
    IsEigen C i (A.smul r a) := by
  apply eigenIntro
  · rw [C.coeff_smul, eigenAt ha]
  · intro j hj
    rw [C.coeff_smul, eigenOff ha hj]
    exact mapZero (A.smul r) (A.smul_add r)

private lemma eigenZero {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    (i : M.carrier) : IsEigen C i A.zero := by
  have h (j : M.carrier) := mapZero (fun a => C.coeff a j) (fun a b => C.coeff_add a b j)
  exact eigenIntro (h i) (fun j _ => h j)

private lemma eigenMap {R : CRing} {M N : AbGrp} {A B : RAlg R}
    {C : DiagCoaction M A} {D : DiagCoaction N B} {φ : AbHom M N} {π : RAlgHom A B}
    (he : IsEquivariantHom C D φ π) {i : M.carrier} {a : A.carrier} (ha : IsEigen C i a) :
    IsEigen D (φ.fn i) (π.fn a) := by
  have h (j : N.carrier) :
      D.coeff (π.fn a) j =
        match N.decEq (φ.fn i) j with
        | isTrue _ => π.fn a
        | isFalse _ => B.zero := by
    let g (k : M.carrier) (b : A.carrier) : B.carrier :=
      match N.decEq (φ.fn k) j with
      | isTrue _ => π.fn b
      | isFalse _ => B.zero
    have hg (k : M.carrier) : g k A.zero = B.zero := by
      unfold g
      split
      · exact mapZero π.fn π.map_add
      · rfl
    rw [he a j]
    calc
      _ = algListSum B ((C.supp a).map (fun k => g k (C.coeff a k))) := by
        apply congrArg (algListSum B)
        apply List.map_congr_left
        intro k _
        unfold g
        cases N.decEq (φ.fn k) j <;> rfl
      _ = g i a := eigenSum ha g hg
      _ = _ := by
        unfold g
        cases N.decEq (φ.fn i) j <;> rfl
  apply eigenIntro
  · rw [h]
    split <;> first | rfl | contradiction
  · intro j hj
    rw [h]
    split
    · exact False.elim (hj (Eq.symm (by assumption)))
    · rfl

private lemma torsorMap {R : CRing} {M N : AbGrp} {A B : RAlg R}
    {C : DiagCoaction M A} {D : DiagCoaction N B} {φ : AbHom M N} {π : RAlgHom A B}
    (he : IsEquivariantHom C D φ π) (hA : IsTorsor C) (hB : IsTorsor D) (i : M.carrier) :
    (∀ a, IsEigen C i a → IsEigen D (φ.fn i) (π.fn a)) ∧
    (∀ a₁ a₂, IsEigen C i a₁ → IsEigen C i a₂ → π.fn a₁ = π.fn a₂ → a₁ = a₂) ∧
    (∀ b, IsEigen D (φ.fn i) b → ∃ a, IsEigen C i a ∧ π.fn a = b) := by
  have hi : M.add i (M.neg i) = M.zero := by rw [M.add_comm, M.add_left_neg]
  have hφ : N.add (φ.fn i) (φ.fn (M.neg i)) = N.zero := by
    rw [← φ.map_add, hi, φ.map_zero]
  obtain ⟨L, hL, hsum⟩ := hA.2.2 i
  refine ⟨fun _ h => eigenMap he h, ?_, ?_⟩
  · intro a₁ a₂ ha₁ ha₂ hπ
    let a := A.add a₁ (A.neg a₂)
    have ha : IsEigen C i a := eigenAdd ha₁ (eigenNeg ha₂)
    have hz : π.fn a = B.zero := by
      dsimp [a]
      rw [π.map_add, mapNeg π.fn π.map_add, hπ, B.add_comm, B.add_left_neg]
    have hprod (p : A.carrier × A.carrier) (hp : p ∈ L) : A.mul a p.2 = A.zero := by
      have hh := eigenMul ha (hL p hp).2
      rw [hi] at hh
      obtain ⟨r, hr⟩ := hA.2.1 _ hh
      have hrz : B.smul r B.one = B.zero := by
        rw [← π.map_one, ← π.map_smul, ← hr, π.map_mul, hz, zeroMul]
      rw [hr, hB.1 r hrz, zeroSmul]
    have hza : a = A.zero := by
      calc
        a = A.mul a A.one := (mulOne A a).symm
        _ = A.mul a (algListSum A (L.map (fun p => A.mul p.1 p.2))) := by rw [hsum]
        _ = algListSum A (L.map (fun p => A.mul a (A.mul p.1 p.2))) := by
          rw [mapSums (A.mul a) (A.left_distrib a), List.map_map]
          rfl
        _ = A.zero := by
          apply sumOff
          intro p hp
          rw [A.mul_comm p.1 p.2, ← A.mul_assoc, hprod p hp, zeroMul]
    apply addCancel A (a := A.neg a₂)
    rw [← A.add_comm a₁ (A.neg a₂), A.add_left_neg]
    exact hza
  · intro b hb
    have lift (K : List (A.carrier × A.carrier))
        (hK : ∀ p ∈ K, IsEigen C i p.1 ∧ IsEigen C (M.neg i) p.2) :
        ∃ a, IsEigen C i a ∧
          π.fn a = B.mul b (π.fn (algListSum A (K.map (fun p => A.mul p.1 p.2)))) := by
      induction K with
      | nil =>
          refine ⟨A.zero, eigenZero C i, ?_⟩
          rw [List.map_nil, algListSum, mapZero π.fn π.map_add, mulZero]
      | cons p K ih =>
          obtain ⟨a, ha, hea⟩ := ih (fun q hq => hK q (by simp [hq]))
          have hp := hK p (by simp)
          have hh := eigenMul hb (eigenMap he hp.2)
          rw [hφ] at hh
          obtain ⟨r, hr⟩ := hB.2.1 _ hh
          have hr' : B.smul r (π.fn p.1) = B.mul b (B.mul (π.fn p.1) (π.fn p.2)) := by
            calc
              B.smul r (π.fn p.1) = B.mul (B.smul r B.one) (π.fn p.1) := by
                rw [B.smul_mul_left, B.one_mul]
              _ = B.mul b (B.mul (π.fn p.1) (π.fn p.2)) := by
                rw [← hr, B.mul_assoc, B.mul_comm (π.fn p.2) (π.fn p.1)]
          refine ⟨A.add (A.smul r p.1) a, eigenAdd (eigenSmul r hp.1) ha, ?_⟩
          simp only [List.map_cons, algListSum, π.map_add, π.map_smul, π.map_mul,
            B.left_distrib, hea, hr']
    obtain ⟨a, ha, h⟩ := lift L hL
    exact ⟨a, ha, by rw [h, hsum, π.map_one, mulOne]⟩

private def f3SqAlg : RAlg f3Ring where
  carrier := Fin 3 × Fin 3
  zero := (f3Ring.zero, f3Ring.zero)
  one := (f3Ring.one, f3Ring.zero)
  add p q := (f3Ring.add p.1 q.1, f3Ring.add p.2 q.2)
  neg p := (f3Ring.neg p.1, f3Ring.neg p.2)
  mul p q := (f3Ring.add (f3Ring.mul p.1 q.1) (f3Ring.mul p.2 q.2),
              f3Ring.add (f3Ring.mul p.1 q.2) (f3Ring.mul p.2 q.1))
  smul r p := (f3Ring.mul r p.1, f3Ring.mul r p.2)
  add_assoc := fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by revert a b c d e f; dsimp only [f3Ring]; decide
  add_comm := fun ⟨a, b⟩ ⟨c, d⟩ => by revert a b c d; dsimp only [f3Ring]; decide
  zero_add := fun ⟨a, b⟩ => by revert a b; dsimp only [f3Ring]; decide
  add_left_neg := fun ⟨a, b⟩ => by revert a b; dsimp only [f3Ring]; decide
  mul_assoc := fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by revert a b c d e f; dsimp only [f3Ring]; decide
  mul_comm := fun ⟨a, b⟩ ⟨c, d⟩ => by revert a b c d; dsimp only [f3Ring]; decide
  one_mul := fun ⟨a, b⟩ => by revert a b; dsimp only [f3Ring]; decide
  left_distrib := fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by revert a b c d e f; dsimp only [f3Ring]; decide
  one_smul := fun ⟨a, b⟩ => by revert a b; dsimp only [f3Ring]; decide
  mul_smul := fun r s ⟨a, b⟩ => by revert r s a b; dsimp only [f3Ring]; decide
  smul_add := fun r ⟨a, b⟩ ⟨c, d⟩ => by revert r a b c d; dsimp only [f3Ring]; decide
  add_smul := fun r s ⟨a, b⟩ => by revert r s a b; dsimp only [f3Ring]; decide
  smul_mul_left := fun r ⟨a, b⟩ ⟨c, d⟩ => by revert r a b c d; dsimp only [f3Ring]; decide

private def f3SqCoaction : DiagCoaction z2AbGrp f3SqAlg where
  coeff p i := if i.val = 0 then (p.1, f3Ring.zero) else (f3Ring.zero, p.2)
  supp _ := [(0 : Fin 2), (1 : Fin 2)]
  supp_nodup _ := NoDup.cons (by decide : (0 : Fin 2) ∉ [1])
    (NoDup.cons (by decide : (1 : Fin 2) ∉ []) NoDup.nil)
  supp_spec _ i h := by
    have hall : ∀ j : Fin 2, j ∉ [0, 1] → False := by decide
    exact (hall i h).elim
  counit := fun ⟨a, b⟩ => by revert a b; dsimp only [z2AbGrp, f3SqAlg, f3Ring]; decide
  coassoc := fun ⟨a, b⟩ i j => by revert a b i j; dsimp only [z2AbGrp, f3SqAlg, f3Ring]; decide
  coeff_add := fun ⟨a, b⟩ ⟨c, d⟩ i => by revert a b c d i; dsimp only [z2AbGrp, f3SqAlg, f3Ring]; decide
  coeff_smul := fun r ⟨a, b⟩ i => by revert r a b i; dsimp only [z2AbGrp, f3SqAlg, f3Ring]; decide
  coeff_one := fun i => by revert i; dsimp only [z2AbGrp, f3SqAlg, f3Ring]; decide
  coeff_mul := fun ⟨a, b⟩ ⟨c, d⟩ i => by revert a b c d i; dsimp only [z2AbGrp, f3SqAlg, f3Ring]; decide

private def t : f3SqAlg.carrier := (f3Ring.zero, f3Ring.one)

private def basis (i : Fin 2) : f3SqAlg.carrier :=
  if i.val = 0 then f3SqAlg.one else t

private lemma basisEigen (i : Fin 2) : IsEigen f3SqCoaction i (basis i) := by
  intro j
  revert i j
  dsimp only [f3SqCoaction, f3SqAlg, f3Ring, z2AbGrp, basis, t]
  decide

private lemma basisSq : ∀ i : Fin 2, f3SqAlg.mul (basis i) (basis i) = f3SqAlg.one := by
  dsimp only [f3SqAlg, f3Ring, basis, t]
  decide

private lemma muTwo :
    ∃ (A : RAlg f3Ring) (C : DiagCoaction z2AbGrp A), IsTorsor C ∧
      ∃ s : A.carrier, IsEigen C ⟨1, by decide⟩ s ∧ s ≠ A.zero ∧ A.mul s s = A.one := by
  refine ⟨f3SqAlg, f3SqCoaction, ⟨?_, ?_, ?_⟩, t, basisEigen 1, ?_, basisSq 1⟩
  · intro r hr
    have h := congrArg (fun p : f3SqAlg.carrier => p.1) hr
    change f3Ring.mul r f3Ring.one = f3Ring.zero at h
    rwa [f3Ring.mul_comm, f3Ring.one_mul] at h
  · intro ⟨a, b⟩ ha
    have hn : (1 : Fin 2) ≠ z2AbGrp.zero := by
      change (1 : Fin 2) ≠ 0
      decide
    have h := eigenOff (C := f3SqCoaction) ha hn
    have hb : b = f3Ring.zero := congrArg (fun p : f3SqAlg.carrier => p.2) h
    refine ⟨a, Prod.ext ?_ ?_⟩
    · exact (f3Ring.one_mul a).symm.trans (f3Ring.mul_comm f3Ring.one a)
    · exact hb.trans (by rfl)
  · intro i
    refine ⟨[(basis i, basis i)], ?_, ?_⟩
    · intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨basisEigen i, basisEigen i⟩
    · change f3SqAlg.add (f3SqAlg.mul (basis i) (basis i)) f3SqAlg.zero = f3SqAlg.one
      exact (congrArg (fun z => f3SqAlg.add z f3SqAlg.zero) (basisSq i)).trans
        (addZero f3SqAlg _)
  · change (f3Ring.zero, f3Ring.one) ≠ (f3Ring.zero, f3Ring.zero)
    intro h
    exact (by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.snd h)

private lemma groupLikeVanish (f : PolyF3) (hf : IsGaGroupLike f)
    (k : Nat) (hk : 0 < k) : f.coeff k = f3Ring.zero := by
  have hs : ∀ x : Fin 3, (x.val * x.val) % 3 = 0 → x = f3Ring.zero := by
    change ∀ x : Fin 3, (x.val * x.val) % 3 = 0 → x = 0
    decide
  have h (d : Nat) : ∀ j, f.bound - d < j → 0 < j → f.coeff j = f3Ring.zero := by
    induction d with
    | zero => exact fun j hj _ => f.vanish j hj
    | succ d ih =>
        intro j hj hjpos
        have hjj : f.bound - d < j + j := by omega
        have hz := hf j j
        rw [ih (j + j) hjj (by omega)] at hz
        exact hs (f.coeff j) hz.symm
  exact h f.bound k (by omega) hk

private lemma groupLikeSum (L : List (Fin 3 × PolyF3))
    (hL : ∀ p ∈ L, IsGaGroupLike p.2) : polyLinCombCoeff L 1 = f3Ring.zero := by
  induction L with
  | nil => rfl
  | cons p L ih =>
      rcases p with ⟨c, f⟩
      change f3Ring.add (f3Ring.mul c (f.coeff 1)) (polyLinCombCoeff L 1) = f3Ring.zero
      rw [groupLikeVanish f (hL (c, f) (by simp)) 1 (by decide),
        ih (fun q hq => hL q (by simp [hq]))]
      rfl

end OMA.S_mo_341439.Proof

open OMA.S_mo_341439 OMA.S_mo_341439.Proof

theorem OMA.solution : type_of% @OMA.S_mo_341439.main := by
  refine ⟨?_, ?_, ?_, muTwo, groupLikeVanish, ?_⟩
  · intro R M A C
    refine ⟨?_, ?_, ?_, fun _ _ _ _ => eigenMul⟩
    · intro a i j
      have h := C.coassoc a j i
      cases hd : M.decEq j i <;> simpa only [hd] using h
    · intro L f hL hf
      have h (i : M.carrier) :
          C.coeff (algListSum A (L.map f)) i = algListSum A (L.map (fun j => C.coeff (f j) i)) := by
        rw [mapSums (fun a => C.coeff a i) (fun a b => C.coeff_add a b i), List.map_map]
        rfl
      constructor
      · intro i hi
        rw [h, sumAt L hL i hi (fun j => C.coeff (f j) i)
          (fun j hj hji => eigenOff (hf j hj) (fun hij => hji hij.symm)), eigenAt (hf i hi)]
      · intro i hi
        rw [h]
        exact sumOff L _ (fun j hj => eigenOff (hf j hj) (fun he => hi (he.symm ▸ hj)))
    · intro j
      have h := C.coeff_one j
      cases hd : M.decEq j M.zero <;> simpa only [hd] using h
  · intro R M AT AS CT CS χ₀ π he hT hS n
    exact torsorMap he hT hS n
  · intro R M A B C lam α i s hs
    exact eigenSum hs (fun j z => B.mul (lam.val j) (α.fn z))
      (fun j => by rw [mapZero α.fn α.map_add, mulZero])
  · intro L hL h
    have hx := h 1
    rw [groupLikeSum L hL] at hx
    exact (by decide : (0 : Fin 3) ≠ 1) hx
