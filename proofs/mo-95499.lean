import OMAStatements.S_mo_95499
import Mathlib

-- Problem: mo-95499
-- Upstream: https://mathoverflow.net/questions/95499
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_95499
open OMA.S_mo_95499
variable {n : ℕ}

abbrev V (n : ℕ) := Fin n → Bool

def s (b : Bool) : ℤ := if b then -1 else 1

lemma sx (a b : Bool) : s (xor a b) = s a * s b := by
  cases a <;> cases b <;> decide

lemma ch (A x : V n) : signChar A x = ∏ i, s (A i && x i) := by
  have aux (k : ℕ) (h : k ≤ n) : signCharAux k n h A x =
      ∏ i : Fin k, s (A (Fin.castLE h i) && x (Fin.castLE h i)) := by
    induction k with
    | zero => simp [signCharAux]
    | succ k ih =>
      rw [signCharAux, ih, Fin.prod_univ_castSucc]
      congr 1
      change (if A ⟨k,h⟩ then _ else _) = s (A ⟨k,h⟩ && x ⟨k,h⟩)
      cases A ⟨k,h⟩ <;> simp [s]
  exact aux n le_rfl

lemma par (x : V n) : s (signParity x) = ∏ i, s (x i) := by
  have aux (k : ℕ) (h : k ≤ n) : s (signParityAux k n h x) =
      ∏ i : Fin k, s (x (Fin.castLE h i)) := by
    induction k with
    | zero => simp [signParityAux, s]
    | succ k ih =>
      rw [signParityAux, sx, ih, Fin.prod_univ_castSucc]
      rfl
  exact aux n le_rfl

lemma sinj : Function.Injective s := by
  intro a b
  cases a <;> cases b <;> decide

lemma sn (b : Bool) (x : V n) (i : Fin n) : signSnoc b x i.castSucc = x i := by
  simp [signSnoc, i.isLt]

lemma last (b : Bool) (x : V n) : signSnoc b x (Fin.last n) = b := by
  simp [signSnoc]

lemma nd (n : ℕ) (p : Bool) : (signVecsWithParity n p).Nodup := by
  induction n generalizing p with
  | zero => cases p <;> simp [signVecsWithParity]
  | succ n ih =>
    have inj (b : Bool) : Function.Injective (@signSnoc n b) := by
      intro x y h
      funext i
      simpa only [sn] using congrFun h i.castSucc
    rw [signVecsWithParity, List.nodup_append]
    refine ⟨(ih _).map (inj _), (ih _).map (inj _), ?_⟩
    intro a ha b hb h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    simpa only [last, Bool.false_eq_true] using congrFun h (Fin.last n)

lemma mem (x : V n) (p : Bool) : x ∈ signVecsWithParity n p ↔ signParity x = p := by
  induction n generalizing p with
  | zero =>
    have e : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    cases p <;> simp [signVecsWithParity, e, signParity, signParityAux]
  | succ n ih =>
    let y : V n := fun i => x i.castSucc
    have eq (b : Bool) (z : V n) : signSnoc b z = x ↔ z = y ∧ b = x (Fin.last n) := by
      constructor
      · intro h
        exact ⟨funext fun i => (sn b z i).symm.trans (congrFun h _),
          (last b z).symm.trans (congrFun h _)⟩
      · rintro ⟨rfl, rfl⟩
        funext i
        refine Fin.lastCases (last _ _) (fun j => sn _ _ j) i
    have hp : signParity x = xor (signParity y) (x (Fin.last n)) := by
      apply sinj
      rw [par, sx, par, Fin.prod_univ_castSucc]
    simp only [signVecsWithParity, List.mem_append, List.mem_map, eq, ih, hp]
    simp only [← and_assoc, exists_and_right, exists_eq_right]
    cases signParity y <;> cases x (Fin.last n) <;> cases p <;> decide

def E (n : ℕ) := (signVecsWithParity n false).toFinset

lemma me (x : V n) : x ∈ E n ↔ signParity x = false := by
  simp [E, mem]

lemma fold (f : V n → ℤ) :
    (signVecsWithParity n false).foldr (fun x a => f x + a) 0 = ∑ x ∈ E n, f x := by
  unfold E
  rw [List.sum_toFinset f (nd _ _)]
  generalize signVecsWithParity n false = l
  induction l <;> simp_all

lemma condAdd (b : Prop) [Decidable b] (x a : ℤ) :
    (if b then x + a else a) = (if b then x else 0) + a := by
  by_cases h : b <;> simp [h]

lemma fe {α : Type} (b : α → α → Bool) (hb : ∀ a c, b a c = true ↔ a = c)
    (x y : Fin n → α) : finEqAux b n n le_rfl x y = true ↔ x = y := by
  have aux (k : ℕ) (h : k ≤ n) : finEqAux b k n h x y = true ↔
      ∀ i : Fin n, i.val < k → x i = y i := by
    induction k with
    | zero => simp [finEqAux]
    | succ k ih =>
      rw [finEqAux, Bool.and_eq_true, ih, hb]
      constructor
      · rintro ⟨u,v⟩ ⟨i,hi⟩ hi'
        simp only at hi'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with h'|rfl
        · exact u _ h'
        · exact v
      · intro u
        exact ⟨fun i hi => u i (by omega), u _ (Nat.lt_succ_self _)⟩
  rw [aux]
  exact ⟨fun h => funext fun i => h i i.isLt, by rintro rfl i _; rfl⟩

lemma fold' (f : V n → ℤ) :
    (signVecsWithParity n false).foldr (fun x a => a + f x) 0 = ∑ x ∈ E n, f x := by
  simp_rw [add_comm _ (f _)]
  exact fold f

lemma fb (x y : V n) : finEqAux (fun a b => a == b) n n le_rfl x y = true ↔ x = y :=
  fe _ (by simp) _ _

lemma ff (x y : Fin n → Fin n) :
    finEqAux (fun a b => decide (a.val = b.val)) n n le_rfl x y = true ↔ x = y :=
  fe _ (by simp [Fin.ext_iff]) _ _

lemma coeff (A : V n) (g : WDn n) : evenSignCoeff A g =
    if (fun i => i) = g.perm.toFun then signChar A g.sign else 0 := by
  simp only [evenSignCoeff, condAdd, fold, Bool.and_eq_true, ff, fb]
  by_cases h : (fun i => i) = g.perm.toFun <;> simp [h, me, g.even]

lemma px (x y : V n) : s (signParity (signXor x y)) = s (signParity x) * s (signParity y) := by
  simp only [par, signXor, sx, Finset.prod_mul_distrib]

lemma mx {x y : V n} (hx : x ∈ E n) (hy : y ∈ E n) : signXor x y ∈ E n := by
  apply (me _).mpr
  apply sinj
  rw [px, (me _).mp hx, (me _).mp hy]
  decide

lemma cx (A x y : V n) : signChar A (signXor x y) = signChar A x * signChar A y := by
  rw [ch, ch, ch, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold signXor
  cases A i <;> simp [sx, show s false = 1 from rfl]

lemma xx (x y : V n) : signXor x (signXor x y) = y := by
  funext i
  simp [signXor]

lemma xe (x y z : V n) : signXor x y = z ↔ y = signXor x z := by
  constructor
  · rintro rfl
    exact (xx _ _).symm
  · rintro rfl
    exact xx _ _

lemma conv (A B : V n) (g : WDn n) : mulEvenSignEvenSign A B g =
    (∑ x ∈ E n, signChar A x * signChar B x) * evenSignCoeff B g := by
  simp only [mulEvenSignEvenSign, Bool.and_eq_true, ff, fb, condAdd, fold, fold',
    coeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hm := mx hx ((me _).mpr g.even)
  by_cases h : (fun i => i) = g.perm.toFun <;> simp [h, xe, hm, cx, mul_assoc]

lemma comp (A x : V n) (h : signParity x = false) :
    signChar (fun i => !(A i)) x = signChar A x := by
  have e : signChar (fun i => !(A i)) x = signChar A x * s (signParity x) := by
    rw [ch, ch, par, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases A i <;> cases x i <;> decide
  rw [e, h, show s false = 1 from rfl, mul_one]

def bit (i : Fin n) : V n := fun j => decide (j = i)

lemma cb (A : V n) (i : Fin n) : signChar A (bit i) = s (A i) := by
  rw [ch, Finset.prod_eq_single i]
  · simp [bit]
  · intro j _ h
    simp [bit, h, show s false = 1 from rfl]
  · simp

lemma pb (i : Fin n) : s (signParity (bit i)) = -1 := by
  simpa [ch, par, show s true = -1 from rfl] using cb (fun _ => true) i

lemma orth (A B : V n) (i j : Fin n) (hi : A i ≠ B i) (hj : A j = B j) :
    (∑ x ∈ E n, signChar A x * signChar B x) = 0 := by
  let t := signXor (bit i) (bit j)
  have ht : t ∈ E n := by
    apply (me _).mpr
    apply sinj
    unfold t
    rw [px, pb, pb]
    decide
  have neg : signChar A t * signChar B t = -1 := by
    simp only [t, cx, cb, hj]
    revert hi
    cases A i <;> cases B i <;> cases B j <;> decide
  let f := fun x => signChar A x * signChar B x
  have e : (∑ x ∈ E n, f x) = ∑ x ∈ E n, -f x := by
    refine Finset.sum_bij (fun x _ => signXor t x) (fun _ hx => mx ht hx) ?_ ?_ ?_
    · intro a _ b _ h
      simpa only [xx] using congrArg (signXor t) h
    · exact fun b hb => ⟨_, mx ht hb, xx _ _⟩
    · intro x _
      simp only [f, cx]
      linear_combination signChar A x * signChar B x * neg
  rw [Finset.sum_neg_distrib] at e
  change (∑ x ∈ E n, f x) = 0
  omega

def pull (σ : Perm n) (x : V n) : V n := fun i => x (σ.toFun i)

def equivP (σ : Perm n) : Equiv.Perm (Fin n) :=
  ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩

lemma pm (σ : Perm n) (x : V n) (hx : x ∈ E n) : pull σ x ∈ E n := by
  apply (me _).mpr
  rw [← (me _).mp hx]
  apply sinj
  rw [par, par]
  exact Equiv.prod_comp (equivP σ) (fun i => s (x i))

lemma zl (x : V n) : signXor (fun _ => false) x = x := by funext i; simp [signXor]
lemma zr (x : V n) : signXor x (fun _ => false) = x := by funext i; simp [signXor]

lemma commute (A : V n) (σ : Perm n)
    (h : (∀ i, A (σ.toFun i) = A i) ∨ (∀ i, A (σ.toFun i) = !(A i)))
    (g : WDn n) : mulRightEvenSign (permElem σ) A g = mulLeftEvenSign A (permElem σ) g := by
  have inv (x : V n) (hx : x ∈ E n) : signChar A (pull σ x) = signChar A x := by
    have e : signChar (pull σ A) (pull σ x) = signChar A x := by
      rw [ch, ch]
      exact Equiv.prod_comp (equivP σ) (fun i => s (A i && x i))
    rcases h with h|h
    · rwa [show pull σ A = A from funext h] at e
    · rwa [show pull σ A = fun i => !(A i) from funext h,
        comp _ _ ((me _).mp (pm σ x hx))] at e
  simp only [mulRightEvenSign, mulLeftEvenSign, permElem, List.foldr_cons, List.foldr_nil,
    wdnOfPerm, zl, zr, zero_add, one_mul, mul_one,
    add_zero, condAdd, fold, fold']
  symm
  refine Finset.sum_bij (fun x _ => pull σ x) (pm σ) ?_ ?_ ?_
  · intro x _ y _ e
    funext i
    simpa [pull, σ.right_inv] using congrFun e (σ.invFun i)
  · intro y hy
    refine ⟨_, pm ⟨σ.invFun, σ.toFun, σ.right_inv, σ.left_inv⟩ y hy, ?_⟩
    funext i
    simp [pull, σ.left_inv]
  · intro x hx
    rw [inv x hx]
    rfl

lemma square (A x : V n) : signChar A x * signChar A x = 1 := by
  rw [← cx, show signXor x x = fun _ => false by funext i; simp [signXor], ch]
  simp [show s false = 1 from rfl]

lemma negIf (p : Prop) [Decidable p] (x : ℤ) : (if p then -x else 0) = -(if p then x else 0) := by
  by_cases h : p <;> simp [h]

end OMA.Aux_mo_95499

open OMA.S_mo_95499 OMA.Aux_mo_95499

theorem OMA.solution : type_of% @OMA.S_mo_95499.main := by
  refine ⟨?_, ?_, ?_, @commute, ?_⟩
  · intro n A g
    rw [conv]
    simp [square, E, List.toFinset_card_of_nodup (nd _ _)]
  · intro n A g
    rw [coeff, coeff, comp _ _ g.even]
  · intro n A B i j hi hj g
    rw [conv, orth A B i j hi hj, zero_mul]
  · intro n A w hw ha
    have hc := commute A w (.inr ha)
    have hd := commute A (permId n) (.inl (fun _ => rfl))
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g
      specialize hc g
      specialize hd g
      simp [mulRightEvenSign, mulLeftEvenSign, algAdd, permElem, wdnOfPerm, zl, zr,
        condAdd, fold, fold', Finset.sum_add_distrib] at hc hd ⊢
      omega
    · intro g
      specialize hc g
      specialize hd g
      simp [mulRightEvenSign, mulLeftEvenSign, algAdd, algScale, permElem, wdnOfPerm, zl, zr,
        condAdd, fold, fold', Finset.sum_add_distrib, negIf, Finset.sum_neg_distrib] at hc hd ⊢
      omega
    · intro g
      simp [mulRightEvenSign, evenSignCoeff, algAdd, algScale, permElem, permId,
        wdnOfPerm, zl, condAdd, fold, negIf, Finset.sum_neg_distrib]
      ring
    · intro g
      simp [algMulCoeff, algAdd, algScale, permElem, permId, wdnOfPerm, zl, hw, condAdd,
        negIf]
