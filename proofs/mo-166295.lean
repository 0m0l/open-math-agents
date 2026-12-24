import OMAStatements.S_mo_166295
import Mathlib

open OMA.S_mo_166295
open scoped BigOperators

namespace OMA.P_mo_166295

variable {G : GroupData} {g : Nat} {b : Bool}
local instance : DecidableEq G.Carrier := G.decEq

def C (p : G.Carrier) (i : Fin g) (t : Int × G.Carrier × Fin g) : Int :=
  if t.2.1 = p ∧ t.2.2 = i then t.1 else 0

lemma foldAdd {A : Type} (f : A → Int) (x : List A) (n : Int) :
    x.foldl (fun a t => a + f t) n = n + (x.map f).sum := by
  induction x generalizing n with
  | nil => simp
  | cons t x ih => simp [List.foldl_cons, ih, add_assoc]

lemma coordSum (x : FreePi2 G g) (p : G.Carrier) (i : Fin g) :
    evalCoord x p i = (x.map (C p i)).sum := by
  unfold evalCoord
  simpa [C, add_ite] using foldAdd (C p i) x 0

lemma augSum (x : FreePi2 G g) : totalAug x = (x.map Prod.fst).sum := by
  simpa [totalAug] using foldAdd Prod.fst x 0

@[simp] lemma ec (t : Int × G.Carrier × Fin g) (x : FreePi2 G g) (p : G.Carrier) (i : Fin g) :
    evalCoord (t :: x) p i = C p i t + evalCoord x p i := by simp [coordSum]
@[simp] lemma en (p : G.Carrier) (i : Fin g) : evalCoord ([] : FreePi2 G g) p i = 0 := rfl
@[simp] lemma ea (x y : FreePi2 G g) (p : G.Carrier) (i : Fin g) :
    evalCoord (x ++ y) p i = evalCoord x p i + evalCoord y p i := by simp [coordSum]
@[simp] lemma eg (x : FreePi2 G g) (p : G.Carrier) (i : Fin g) :
    evalCoord (freeNeg x) p i = -evalCoord x p i := by
  induction x with
  | nil => simp [freeNeg]
  | cons t x ih =>
    change evalCoord ((-t.1, t.2.1, t.2.2) :: freeNeg x) p i = _
    simp [ih, C, neg_add, apply_ite Neg.neg, add_comm]
@[simp] lemma es (x y : FreePi2 G g) (p : G.Carrier) (i : Fin g) :
    evalCoord (freeSub x y) p i = evalCoord x p i - evalCoord y p i := by simp [freeSub, sub_eq_add_neg]
@[simp] lemma ac (t : Int × G.Carrier × Fin g) (x : FreePi2 G g) :
    totalAug (t :: x) = t.1 + totalAug x := by simp [augSum]
@[simp] lemma an : totalAug ([] : FreePi2 G g) = 0 := rfl
@[simp] lemma aa (x y : FreePi2 G g) : totalAug (x ++ y) = totalAug x + totalAug y := by simp [augSum]
@[simp] lemma ag (x : FreePi2 G g) : totalAug (freeNeg x) = -totalAug x := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    change totalAug ((-t.1, t.2.1, t.2.2) :: freeNeg x) = _
    simp [ih, neg_add, add_comm]
@[simp] lemma asub (x y : FreePi2 G g) : totalAug (freeSub x y) = totalAug x - totalAug y := by
  simp [freeSub, sub_eq_add_neg]

lemma eqInv {A : Type} {f k : A → A} (h : Function.LeftInverse k f)
    (h' : Function.RightInverse k f) (a p : A) : f a = p ↔ a = k p :=
  ⟨fun e => by rw [← e, h], fun e => by rw [e, h']⟩

lemma rightInv (p : G.Carrier) : G.mul p (G.inv p) = G.one := by
  have h := G.mul_assoc (G.inv (G.inv p)) (G.inv p) p
  rw [G.mul_left_inv, G.mul_left_inv, G.one_mul, G.mul_one] at h
  exact congrArg (fun a => G.mul a (G.inv p)) h |>.trans (G.mul_left_inv (G.inv p))

lemma shift (φ : GroupAut G) (r p a : G.Carrier) :
    G.mul (φ.toFun a) r = p ↔ a = φ.invFun (G.mul p (G.inv r)) := by
  apply eqInv (f := fun a => G.mul (φ.toFun a) r) (k := fun p => φ.invFun (G.mul p (G.inv r)))
  · intro a
    simp only [G.mul_assoc, rightInv, G.mul_one, φ.left_inv]
  · intro a
    simp only [φ.right_inv, G.mul_assoc, G.mul_left_inv, G.mul_one]

lemma permCoord (s : FinPerm g) (φ : GroupAut G) (x : FreePi2 G g) (p : G.Carrier) (i : Fin g) :
    evalCoord (permAct s φ x) p i = evalCoord x (φ.invFun p) (s.invFun i) := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    change evalCoord ((t.1, φ.toFun t.2.1, s.toFun t.2.2) :: permAct s φ x) p i = _
    simp [C, ih, eqInv φ.left_inv φ.right_inv, eqInv s.left_inv s.right_inv]

lemma slideCoord (i j : Fin g) (h : i ≠ j) (r p : G.Carrier) (φ : GroupAut G)
    (x : FreePi2 G g) (k : Fin g) :
    evalCoord (slideAct i j r φ x) p k =
      if k = i then evalCoord x (φ.invFun (G.mul p (G.inv r))) i +
        evalCoord x (φ.invFun p) j - evalCoord x (φ.invFun (G.mul p (G.inv r))) j
      else evalCoord x (φ.invFun p) k := by
  induction x with
  | nil => simp [slideAct]
  | cons t x ih =>
    change evalCoord ((if t.2.2 = i then [(t.1, G.mul (φ.toFun t.2.1) r, i)]
      else if t.2.2 = j then [(t.1, φ.toFun t.2.1, j), (t.1, φ.toFun t.2.1, i),
        (-t.1, G.mul (φ.toFun t.2.1) r, i)]
      else [(t.1, φ.toFun t.2.1, t.2.2)]) ++ slideAct i j r φ x) p k = _
    have hk' : i = k ↔ k = i := eq_comm
    by_cases ti : t.2.2 = i
    · by_cases hk : k = i
      · subst k
        simp [ti, h, ih, C, shift]
        <;> omega
      · simp [ti, hk, hk', ih, C]
        <;> omega
    · by_cases tj : t.2.2 = j
      · simp only [if_neg ti, if_pos tj]
        by_cases hk : k = i
        · subst k
          by_cases ha : t.2.1 = φ.invFun (G.mul p (G.inv r)) <;>
            simp [ha, ti, tj, h, Ne.symm h, ih, C, shift, eqInv φ.left_inv φ.right_inv]
            <;> omega
        · simp [ti, tj, hk, hk', ih, C, eqInv φ.left_inv φ.right_inv]
      · by_cases hk : k = i
        · subst k
          simp [ti, tj, ih, C]
        · simp [ti, tj, hk, ih, C, eqInv φ.left_inv φ.right_inv]

def idAut (G : GroupData) : GroupAut G := ⟨id, id, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
def idPerm (g : Nat) : FinPerm g := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

lemma revNeg (φ : GroupAut G) (x : FreePi2 G g) :
    orientRevAct φ x = freeNeg (permAct (idPerm g) φ x) := by
  simp [orientRevAct, freeNeg, permAct, List.map_map, Function.comp_def, idPerm]

lemma wellDefined (x y : FreePi2 G g) (e : Pi2Eq x y) :
    (∀ s φ, Pi2Eq (permAct s φ x) (permAct s φ y)) ∧
    (∀ i j, i ≠ j → ∀ r φ, Pi2Eq (slideAct i j r φ x) (slideAct i j r φ y)) ∧
    (∀ φ, Pi2Eq (summandAct φ x) (summandAct φ y)) ∧
    (∀ φ, Pi2Eq (orientRevAct φ x) (orientRevAct φ y)) := by
  have per (s : FinPerm g) (φ : GroupAut G) : Pi2Eq (permAct s φ x) (permAct s φ y) := by
    intro p i j
    simpa only [permCoord] using e (φ.invFun p) (s.invFun i) (s.invFun j)
  refine ⟨per, ?_, fun φ => per (idPerm g) φ, ?_⟩
  · intro i j h r φ p k l
    simp only [slideCoord i j h]
    have a := e (φ.invFun (G.mul p (G.inv r))) i j
    have c := e (φ.invFun p) j k
    have d := e (φ.invFun p) j l
    split <;> split <;> omega
  · intro φ p i j
    have u := per (idPerm g) φ p i j
    simp only [revNeg, eg]
    omega

lemma augSlide (i j : Fin g) (r : G.Carrier) (φ : GroupAut G) (x : FreePi2 G g) :
    totalAug (slideAct i j r φ x) = totalAug x := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    simp only [slideAct, List.flatMap_cons, aa, ac] at *
    all_goals (split <;> try split) <;> simp only [ac, an, ih] <;> omega

lemma augMap (x : FreePi2 G g) (s : FinPerm g) (φ : GroupAut G) :
    totalAug (permAct s φ x) = totalAug x := by simp [augSum, permAct, List.map_map, Function.comp_def]

lemma augCoords (x : FreePi2 G g) (S : Finset G.Carrier) (h : ∀ t ∈ x, t.2.1 ∈ S) :
    totalAug x = ∑ p ∈ S, ∑ i : Fin g, evalCoord x p i := by
  classical
  induction x with
  | nil => simp
  | cons t x ih =>
    rw [ac, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    simp only [ec, Finset.sum_add_distrib, C]
    simp [ite_and, h t (by simp), Finset.sum_ite_eq]

lemma augNull (s : Fin g) (x : FreePi2 G g) (h : Pi2Eq x []) : (g : Int) ∣ totalAug x := by
  let S := (x.map fun t => t.2.1).toFinset
  rw [augCoords x S (by intro t ht; exact List.mem_toFinset.mpr (List.mem_map_of_mem ht))]
  have h' (p : G.Carrier) (i : Fin g) := h p i s
  simp only [en, sub_zero] at h'
  simp_rw [h']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  exact dvd_mul_right _ _

lemma sameCoord {x y : FreePi2 G g} (h : ∀ p i, evalCoord x p i = evalCoord y p i)
    (hx : InCoinvSubgroup G g b x) : InCoinvSubgroup G g b y :=
  .of_pi2_eq (fun p i j => by rw [h p i, h p j]; simp) hx

lemma sound (s : Fin g) (d : Int) (hg : d ∣ (g : Int)) (hb : b = true → d ∣ 2)
    {x : FreePi2 G g} (hx : InCoinvSubgroup G g b x) : d ∣ totalAug x := by
  induction hx with
  | of_pi2_zero x h => exact hg.trans (augNull s x h)
  | of_pi2_eq h _ ih =>
    have z := hg.trans (augNull s _ (show Pi2Eq (freeSub _ _) [] from
      fun p i j => by simpa using h p i j))
    rw [asub] at z
    simpa only [sub_sub_cancel] using dvd_sub ih z
  | of_perm σ φ a => simp [augMap]
  | of_slide i j h r φ a => simp [augSlide]
  | of_summand φ a =>
    change d ∣ totalAug (freeSub a (permAct (idPerm g) φ a))
    simp [augMap]
  | of_orientRev h φ a =>
    rw [revNeg, asub, ag, augMap]
    obtain ⟨k, hk⟩ := hb h
    refine ⟨k * totalAug a, ?_⟩
    rw [← mul_assoc, ← hk]
    ring
  | add _ _ ih₁ ih₂ => simpa using dvd_add ih₁ ih₂
  | neg _ ih => simpa using dvd_neg.mpr ih

lemma transport (s j : Fin g) (h : s ≠ j) (r : G.Carrier) (k : Int) :
    InCoinvSubgroup G g b (freeSub [(k, r, s)] (sphereGen G k s)) := by
  apply sameCoord _ (InCoinvSubgroup.neg (.of_slide s j h r (idAut G) (sphereGen G k s)))
  intro p i
  simp [sphereGen, slideAct, idAut, G.one_mul]

lemma move (s : Fin g) (h : ∃ j, s ≠ j) (t : Int × G.Carrier × Fin g) :
    InCoinvSubgroup G g b (freeSub [t] (sphereGen G t.1 s)) := by
  obtain ⟨j, hj⟩ := h
  let σ := Equiv.swap t.2.2 s
  let p : FinPerm g := ⟨σ, σ.symm, σ.left_inv, σ.right_inv⟩
  have hp : p.toFun t.2.2 = s := Equiv.swap_apply_left _ _
  apply sameCoord _ ((InCoinvSubgroup.of_perm p (idAut G) [t]).add (transport s j hj t.2.1 t.1))
  intro r i
  simp [permAct, hp, idAut]

lemma normalize (s : Fin g) (h : ∃ j, s ≠ j) (x : FreePi2 G g) :
    InCoinvSubgroup G g b (freeSub x (sphereGen G (totalAug x) s)) := by
  induction x with
  | nil =>
    apply InCoinvSubgroup.of_pi2_zero
    simp [Pi2Eq, sphereGen, C]
  | cons t x ih =>
    apply sameCoord _ ((move s h t).add ih)
    intro p i
    by_cases hp : G.one = p ∧ s = i <;> simp [sphereGen, C, hp] <;> omega

lemma sphereAdd (s : Fin g) {u v : Int}
    (hu : InCoinvSubgroup G g b (sphereGen G u s)) (hv : InCoinvSubgroup G g b (sphereGen G v s)) :
    InCoinvSubgroup G g b (sphereGen G (u + v) s) := by
  apply sameCoord _ (hu.add hv)
  intro p i
  by_cases h : G.one = p ∧ s = i <;> simp [sphereGen, C, h]

lemma multiple (s : Fin g) (h : ∃ j, s ≠ j) (k : Int) :
    InCoinvSubgroup G g b (sphereGen G ((g : Int) * k) s) := by
  let x : FreePi2 G g := List.ofFn (fun i : Fin g => (k, G.one, i))
  have hx : Pi2Eq x [] := by
    intro p i j
    simp [x, coordSum, List.map_ofFn, List.sum_ofFn, C, ite_and, Finset.sum_ite_eq']
  have ha : totalAug x = (g : Int) * k := by
    simp [x, augSum, List.map_ofFn, List.sum_ofFn, nsmul_eq_mul]
  rw [← ha]
  apply sameCoord _ ((InCoinvSubgroup.of_pi2_zero x hx).add (normalize s h x).neg)
  intro p i
  simp

lemma twice (s : Fin g) (k : Int) : InCoinvSubgroup G g true (sphereGen G (2 * k) s) := by
  apply sameCoord _ (InCoinvSubgroup.of_orientRev rfl (idAut G) (sphereGen G k s))
  intro p i
  by_cases h : G.one = p ∧ s = i <;> simp [orientRevAct, idAut, sphereGen, C, h] <;> omega

lemma complete (s : Fin g) (h : ∃ j, s ≠ j) (x : FreePi2 G g)
    (hs : InCoinvSubgroup G g b (sphereGen G (totalAug x) s)) : InCoinvSubgroup G g b x := by
  apply sameCoord _ ((normalize s h x).add hs)
  intro p i
  simp

lemma chiral (s : Fin g) (h : ∃ j, s ≠ j) (x : FreePi2 G g) :
    InCoinvSubgroup G g false x ↔ (g : Int) ∣ totalAug x := by
  refine ⟨sound s _ (dvd_refl _) (by simp), ?_⟩
  rintro ⟨k, hk⟩
  exact complete s h x (hk ▸ multiple s h k)

lemma full (s : Fin g) (h : ∃ j, s ≠ j) (x : FreePi2 G g) :
    InCoinvSubgroup G g true x ↔ (Nat.gcd g 2 : Int) ∣ totalAug x := by
  refine ⟨sound s _ (by exact_mod_cast Nat.gcd_dvd_left g 2)
    (fun _ => by exact_mod_cast Nat.gcd_dvd_right g 2), ?_⟩
  rintro ⟨k, hk⟩
  apply complete s h x
  rw [hk, Nat.gcd_eq_gcd_ab, add_mul, mul_assoc, mul_assoc]
  exact sphereAdd s (multiple s h _) (twice s _)

lemma different (hg : 2 ≤ g) : ∀ s : Fin g, ∃ j, s ≠ j := by
  intro s
  let z : Fin g := ⟨0, by omega⟩
  let o : Fin g := ⟨1, by omega⟩
  by_cases h : s = z
  · exact ⟨o, by rw [h]; intro q; have qv := congrArg Fin.val q; change (0 : Nat) = 1 at qv; omega⟩
  · exact ⟨z, h⟩

lemma orderChiral (s : Fin g) (h : ∃ j, s ≠ j) (k : Int) :
    CoinvEq G g false (sphereGen G k s) [] ↔ (g : Int) ∣ k := by
  simp [CoinvEq, chiral s h, sphereGen]

lemma orderFull (s : Fin g) (h : ∃ j, s ≠ j) (k : Int) :
    CoinvEq G g true (sphereGen G k s) [] ↔ (Nat.gcd g 2 : Int) ∣ k := by
  simp [CoinvEq, full s h, sphereGen]

end OMA.P_mo_166295

open OMA.P_mo_166295

theorem OMA.solution : type_of% @OMA.S_mo_166295.main := by
  refine ⟨fun _ _ => wellDefined, ?_, ?_, ?_⟩
  · intro G g hg s
    exact ⟨chiral s (different hg s), normalize s (different hg s), orderChiral s (different hg s)⟩
  · intro G g hg s
    have h := different hg s
    refine ⟨full s h, ?_, ?_⟩
    · intro e k
      rw [orderFull s h, Nat.gcd_comm g 2, Nat.gcd_rec, e, Nat.gcd_zero_left]
      rfl
    · intro e x
      rw [full s h, Nat.gcd_comm g 2, Nat.gcd_rec, e]
      exact one_dvd _
  · have ch3 (s : Fin 3) := orderChiral (G := z3Group) s (different (by decide) s)
    have ch4 (s : Fin 4) := orderChiral (G := z3Group) s (different (by decide) s)
    have f3 (s : Fin 3) := orderFull (G := z3Group) s (different (by decide) s)
    have f4 (s : Fin 4) := orderFull (G := z3Group) s (different (by decide) s)
    simp only [ch3, ch4, f3, f4]
    decide
