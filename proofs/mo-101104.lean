import OMAStatements.S_mo_101104
import Mathlib

-- Problem: mo-101104
-- Upstream: https://mathoverflow.net/questions/101104
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_101104
namespace OMA.Aux_mo_101104

theorem az (L : Lattice) (x) : L.add x L.zero = x := by
  rw [L.add_comm, L.zero_add]

theorem lc (L : Lattice) (x y z) : L.add x (L.add y z) = L.add y (L.add x z) := by
  rw [← L.add_assoc, L.add_comm x y, L.add_assoc]

theorem assoc (D : CrystData) (x y z : CrystElem D) :
    crystMul D (crystMul D x y) z = crystMul D x (crystMul D y z) := by
  simp only [crystMul, D.G.mul_assoc, D.act_add, D.act_mul, D.L.add_assoc, D.cocycle_id]
  simp only [D.L.add_comm, lc]

theorem leftInv (D : CrystData) (x : CrystElem D) :
    crystMul D (crystInv D x) x = crystOne D := by
  simp only [crystMul, crystInv, crystOne, D.G.inv_mul]
  rw [D.L.add_assoc, lc D.L, D.L.add_assoc (D.L.neg _), ← D.L.add_assoc,
    D.L.add_neg, D.L.zero_add, D.L.add_comm, D.L.add_neg]

theorem uniqueInv (G : FinGroup) (x y) (h : G.mul y x = G.one) : G.inv x = y := by
  rw [← G.one_mul (G.inv x), ← h, G.mul_assoc, G.mul_inv, G.mul_one]

theorem rev (G : FinGroup) (x y) : G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  apply uniqueInv
  rw [G.mul_assoc, ← G.mul_assoc (G.inv x), G.inv_mul, G.one_mul, G.inv_mul]

variable (R : CommRing1) {A B : Type}

theorem rz (x) : R.add x R.zero = x := by rw [R.add_comm, R.zero_add]

theorem mz (x) : R.mul x R.zero = R.zero := by
  have h := R.left_distrib x R.zero R.zero
  rw [R.zero_add] at h
  have k := congrArg (fun y => R.add y (R.neg (R.mul x R.zero))) h
  rw [R.add_neg, R.add_assoc, R.add_neg, rz] at k
  exact k.symm

theorem sc (a : A) (l : List A) (f : A → R.Carrier) :
    sumList R (a :: l) f = R.add (f a) (sumList R l f) := by
  have aux (b : R.Carrier) (s : List A) :
      s.foldl (fun c i => R.add c (f i)) b = R.add b (sumList R s f) := by
    induction s generalizing b with
    | nil => exact (rz R b).symm
    | cons i s ih =>
      unfold sumList
      rw [List.foldl_cons, List.foldl_cons, R.zero_add, ih, ih (f i), R.add_assoc]
  unfold sumList
  rw [List.foldl_cons, R.zero_add]
  exact aux _ _

theorem sz (l : List A) (f : A → R.Carrier) (h : ∀ i ∈ l, f i = R.zero) :
    sumList R l f = R.zero := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sc, h i (by simp), R.zero_add]
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem single (l : List A) (f : A → R.Carrier) (a : A)
    (hn : l.Nodup) (ha : a ∈ l) (h : ∀ i, i ≠ a → f i = R.zero) :
    sumList R l f = f a := by
  induction l with
  | nil => cases ha
  | cons i l ih =>
    rw [List.nodup_cons] at hn
    rw [sc]
    by_cases e : i = a
    · subst i
      rw [sz R l f (fun j hj => h j (fun eq => hn.1 (eq ▸ hj))), rz]
    · rw [h i e, R.zero_add]
      exact ih hn.2 ((List.mem_cons.mp ha).resolve_left (Ne.symm e))

theorem dist (l : List A) (f : A → R.Carrier) (x) :
    R.mul x (sumList R l f) = sumList R l (fun i => R.mul x (f i)) := by
  induction l with
  | nil => exact mz R x
  | cons i l ih => rw [sc, R.left_distrib, ih, sc]

theorem plus (l : List A) (f g : A → R.Carrier) :
    sumList R l (fun i => R.add (f i) (g i)) = R.add (sumList R l f) (sumList R l g) := by
  induction l with
  | nil => exact (R.zero_add _).symm
  | cons i l ih =>
    rw [sc, ih, sc, sc, R.add_assoc, R.add_assoc, ← R.add_assoc (g i),
      R.add_comm (g i), R.add_assoc]

theorem swap (l : List A) (s : List B) (f : A → B → R.Carrier) :
    sumList R l (fun i => sumList R s (f i)) =
    sumList R s (fun j => sumList R l (fun i => f i j)) := by
  induction l with
  | nil => exact (sz R s _ (fun _ _ => rfl)).symm
  | cons i l ih => simp only [sc, ih, plus]

theorem flat (l : List A) (s : List B) (p : A → B → A) (f : A → R.Carrier) :
    sumList R (l.flatMap fun i => s.map (p i)) f =
    sumList R l (fun i => sumList R s (fun j => f (p i j))) := by
  have aux (t : List B) (u : List A) (q : B → A) :
      sumList R (t.map q ++ u) f = R.add (sumList R t (fun j => f (q j))) (sumList R u f) := by
    induction t with
    | nil => exact (R.zero_add _).symm
    | cons i t ih => rw [List.map_cons, List.cons_append, sc, ih, sc, R.add_assoc]
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, aux, ih, sc]

theorem rep (D : CrystData) (χ : LatChar D.L R) (x y : CrystElem D) (i j) :
    inducedMat D R χ (crystMul D x y) i j =
    matMul D R (inducedMat D R χ x) (inducedMat D R χ y) i j := by
  unfold matMul
  rw [single R _ _ (D.G.mul y.2 j) D.G.nodup (D.G.complete _)]
  · unfold crystMul
    simp only [inducedMat, if_true]
    by_cases h : i = D.G.mul x.2 (D.G.mul y.2 j)
    · rw [if_pos (h.trans (D.G.mul_assoc _ _ _).symm), if_pos h, ← χ.val_add]
      have e : D.G.mul (D.G.inv i) x.2 = D.G.inv (D.G.mul y.2 j) := by
        rw [h, rev, D.G.mul_assoc, D.G.inv_mul, D.G.mul_one]
      have t := congrArg Prod.fst (assoc D x y (D.L.zero, j))
      simp only [crystMul, D.act_zero, az] at t
      rw [t, ← e, D.act_mul, ← D.act_add]
      simp only [D.L.add_assoc, D.L.add_comm]
    · rw [if_neg (show i ≠ D.G.mul (D.G.mul x.2 y.2) j from fun e => h (e.trans (D.G.mul_assoc _ _ _))), if_neg h, R.mul_comm, mz]
  · intro k hk
    simp only [inducedMat, if_neg hk, mz]

theorem dr (l : List A) (f : A → R.Carrier) (x) :
    R.mul (sumList R l f) x = sumList R l (fun i => R.mul (f i) x) := by
  rw [R.mul_comm, dist]
  exact congrArg (sumList R l) (funext fun i => R.mul_comm _ _)

theorem conv (D : CrystData) (χ : LatChar D.L R) (l s : GroupAlg D R) (i j) :
    fourierTransform D R χ (convAlg D R l s) i j =
    matMul D R (fourierTransform D R χ l) (fourierTransform D R χ s) i j := by
  unfold fourierTransform convAlg matMul
  rw [flat R l s (fun a b => (R.mul a.1 b.1, crystMul D a.2 b.2))]
  simp only [rep, matMul, dr]
  simp only [dist]
  rw [swap R D.G.elems l]
  apply congrArg (sumList R l)
  funext a
  rw [swap R D.G.elems s]
  apply congrArg (sumList R s)
  funext b
  apply congrArg (sumList R D.G.elems)
  funext k
  rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc b.1, R.mul_comm b.1, R.mul_assoc]

end OMA.Aux_mo_101104
open OMA.Aux_mo_101104

theorem OMA.solution : type_of% @OMA.S_mo_101104.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D
    have unit (x : CrystElem D) :
        crystMul D (crystOne D) x = x ∧ crystMul D x (crystOne D) = x := by
      simp only [crystMul, crystOne, D.act_one, D.act_zero, D.cocycle_one_left,
        D.cocycle_one_right, D.L.zero_add, az, D.G.one_mul, D.G.mul_one, and_self]
    have right (x : CrystElem D) : crystMul D x (crystInv D x) = crystOne D := by
      calc
        _ = crystMul D (crystOne D) (crystMul D x (crystInv D x)) := (unit _).1.symm
        _ = _ := by
          rw [← leftInv D (crystInv D x), assoc, ← assoc D (crystInv D x), leftInv,
            (unit _).1, leftInv]
    refine ⟨assoc D, unit, fun x => ⟨leftInv D x, right x⟩, ?_, ?_, ?_⟩
    · intro u v
      simp only [crystEmbed, crystMul, D.act_one, D.cocycle_one_left, az, D.G.one_mul]
    · intro x u
      have h : crystMul D x (crystEmbed D u) = crystMul D (crystEmbed D (D.act x.2 u)) x := by
        simp only [crystMul, crystEmbed, D.act_one, D.cocycle_one_left,
          D.cocycle_one_right, D.G.one_mul, D.G.mul_one, D.L.add_comm]
      rw [h, assoc, right, (unit _).2]
    · intro x
      exact ⟨fun h => ⟨x.1, Prod.ext rfl h⟩, fun ⟨_, h⟩ => congrArg Prod.snd h⟩
  · intro D R χ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intros
      simp only [charActVal, D.act_add, χ.val_add]
    · intros
      simp only [charActVal, rev, D.act_mul]
    · intro v
      rw [charActVal, uniqueInv D.G _ _ (D.G.one_mul D.G.one), D.act_one]
    · intro g
      simp only [mackeyCocycle, D.cocycle_one_left, D.cocycle_one_right, χ.val_zero, and_self]
    · intro a b c h
      simp only [charActVal, uniqueInv D.G (D.G.inv a) a (D.G.mul_inv a)] at h
      unfold mackeyCocycle
      rw [← h (D.cocycle b c), ← χ.val_add, D.cocycle_id, χ.val_add]
  · intro D R χ
    refine ⟨?_, rep R D χ, conv R D χ, ?_⟩
    · intro i j
      unfold crystOne
      simp only [inducedMat, matId, D.G.one_mul, D.cocycle_one_left,
        D.L.zero_add, D.act_zero, χ.val_zero]
      by_cases h : i = j
      · rw [if_pos (h.trans (D.G.one_mul j).symm), if_pos h]
      · rw [if_neg (show i ≠ D.G.mul D.G.one j from fun e => h (e.trans (D.G.one_mul j))), if_neg h]
    · intro f
      unfold matTrace fourierTransform
      apply congrArg (sumList R D.G.elems)
      funext g
      apply congrArg (sumList R f)
      funext t
      by_cases h : t.2.2 = D.G.one
      · simp only [inducedMat, h, D.G.one_mul, D.cocycle_one_left, az, charActVal, if_true]
      · have hn : g ≠ D.G.mul t.2.2 g := by
          intro e
          apply h
          have k := congrArg (fun z => D.G.mul z (D.G.inv g)) e
          simp only [D.G.mul_assoc, D.G.mul_inv, D.G.mul_one] at k
          exact k.symm
        simp only [inducedMat, if_neg hn, if_neg h, mz]
  · refine ⟨?_, ?_, rfl⟩
    · rintro ⟨s, p, m⟩
      have k (g : Bool) := congrArg (fun x : CrystElem crystPG => x.1.1) (m g g)
      have a := k false
      have b := k true
      change ∀ g, (s g).2 = g at p
      simp only [crystMul, p] at a b
      change (s false).1.1 = (s false).1.1 + (s false).1.1 + (0 : Int) at a
      change (s false).1.1 = (s true).1.1 + (s true).1.1 + (1 : Int) at b
      omega
    · intro g v
      cases g <;> rfl
