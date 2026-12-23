import OMAStatements.S_mo_80758
import Mathlib

-- Problem: mo-80758
-- Upstream: https://mathoverflow.net/questions/80758
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_80758
open OMA.S_mo_80758

lemma triangular {A : Type} [Inhabited A] {n : Nat}
    (F : (Fin n → A) → Fin n → A) (b : Fin n → A)
    (step : ∀ k (q : Fin n → A), ∃ x, ∀ r : Fin n → A,
      (∀ j, j < k → r j = q j) → (F r k = b k ↔ r k = x)) :
    ∃ q, F q = b ∧ ∀ r, F r = b → r = q := by
  have aux : ∀ t, t ≤ n → ∃ q : Fin n → A,
      ∀ r : Fin n → A, (∀ j : Fin n, j.val < t → F r j = b j) ↔
        (∀ j : Fin n, j.val < t → r j = q j) := by
    intro t ht
    induction t with
    | zero => exact ⟨default, by simp⟩
    | succ t ih =>
      obtain ⟨q,hq⟩ := ih (by omega)
      let k : Fin n := ⟨t,ht⟩
      obtain ⟨x,hx⟩ := step k q
      refine ⟨Function.update q k x, fun r => ?_⟩
      have splitAt (P : Fin n → Prop) :
          (∀ j : Fin n, j.val < t + 1 → P j) ↔
          (∀ j : Fin n, j.val < t → P j) ∧ P k := by
        constructor
        · exact fun h => ⟨fun j hj => h j (by omega), h k (Nat.lt_succ_self _)⟩
        · rintro ⟨h,hk⟩ j hj
          by_cases e : j = k
          · exact e.symm ▸ hk
          · exact h j (by have : j.val ≠ t := fun a => e (Fin.ext a); omega)
      rw [splitAt, splitAt, hq, Function.update_self]
      have prev (j : Fin n) (hj : j.val < t) :
          Function.update q k x j = q j :=
        Function.update_of_ne (ne_of_lt (show j < k from hj)) _ _
      constructor
      · rintro ⟨a,c⟩
        exact ⟨fun j hj => (a j hj).trans (prev j hj).symm, (hx r a).mp c⟩
      · rintro ⟨a,c⟩
        have u := fun j hj => (a j hj).trans (prev j hj)
        exact ⟨u, (hx r u).mpr c⟩
  obtain ⟨q,h⟩ := aux n le_rfl
  exact ⟨q, funext fun j => (h q).mpr (fun _ _ => rfl) j j.isLt,
    fun r hr => funext fun j => (h r).mp (fun i _ => congrFun hr i) j j.isLt⟩

lemma tailInt (n : Nat) (f : Fin (n+1) → Int) :
    ∃ c, ∀ g : Fin (n+1) → Int, (∀ i : Fin (n+1), 0 < i.val → g i = f i) →
      sumInt (n+1) g = (g 0) + (c) := by
  induction n with
  | zero =>
    refine ⟨0, fun g _ => ?_⟩
    change 0 + g 0 = _
    simp
  | succ n ih =>
    obtain ⟨c,h⟩ := ih (fun i => f i.castSucc)
    refine ⟨(c) + (f (Fin.last (n+1))), fun g hg => ?_⟩
    change (sumInt (n+1) (fun i => g i.castSucc)) + (g (Fin.last (n+1))) = _
    rw [h _ (fun i hi => hg i.castSucc hi), hg (Fin.last (n+1)) (Nat.succ_pos n), Int.add_assoc]
    rfl

lemma invInt (d : Nat) (p : TruncPolyInt d) (hp : p ⟨0, Nat.zero_lt_succ d⟩ = 1) :
    ∃ q : TruncPolyInt d, truncPolyIntMul p q = truncPolyIntOne d ∧
      ∀ r : TruncPolyInt d, truncPolyIntMul p r = truncPolyIntOne d → r = q := by
  apply triangular
  intro k q
  let term (r : TruncPolyInt d) (i : Fin (k.val+1)) :=
    p ⟨i.val, by omega⟩ * r ⟨k.val - i.val, by omega⟩
  obtain ⟨c,h⟩ := tailInt k.val (term q)
  refine ⟨truncPolyIntOne d k - c, fun r hr => ?_⟩
  have eq : term r 0 = r k := by
    change p ⟨0, _⟩ * r k = _
    rw [hp, Int.one_mul]
  change sumInt (k.val+1) (term r) = _ ↔ _
  rw [h (term r) (by
    intro i hi
    unfold term
    rw [hr _ (show k.val - i.val < k.val by omega)]), eq]
  omega

lemma tailBool (n : Nat) (f : Fin (n+1) → Bool) :
    ∃ c, ∀ g : Fin (n+1) → Bool, (∀ i : Fin (n+1), 0 < i.val → g i = f i) →
      sumBool (n+1) g = xor (g 0) (c) := by
  induction n with
  | zero =>
    refine ⟨false, fun g _ => ?_⟩
    change xor false (g 0) = _
    simp
  | succ n ih =>
    obtain ⟨c,h⟩ := ih (fun i => f i.castSucc)
    refine ⟨xor (c) (f (Fin.last (n+1))), fun g hg => ?_⟩
    change xor (sumBool (n+1) (fun i => g i.castSucc)) (g (Fin.last (n+1))) = _
    rw [h _ (fun i hi => hg i.castSucc hi), hg (Fin.last (n+1)) (Nat.succ_pos n), Bool.xor_assoc]
    rfl

lemma invBool (d : Nat) (p : TruncPolyZ2 d) (hp : p ⟨0, Nat.zero_lt_succ d⟩ = true) :
    ∃ q : TruncPolyZ2 d, truncPolyZ2Mul p q = truncPolyZ2One d ∧
      ∀ r : TruncPolyZ2 d, truncPolyZ2Mul p r = truncPolyZ2One d → r = q := by
  apply triangular
  intro k q
  let term (r : TruncPolyZ2 d) (i : Fin (k.val+1)) :=
    p ⟨i.val, by omega⟩ && r ⟨k.val - i.val, by omega⟩
  obtain ⟨c,h⟩ := tailBool k.val (term q)
  refine ⟨xor (truncPolyZ2One d k) c, fun r hr => ?_⟩
  have eq : term r 0 = r k := by
    change (p ⟨0, _⟩ && r k) = _
    rw [hp, Bool.true_and]
  change sumBool (k.val+1) (term r) = _ ↔ _
  rw [h (term r) (by
    intro i hi
    unfold term
    rw [hr _ (show k.val - i.val < k.val by omega)]), eq]
  cases c <;> cases r k <;> cases truncPolyZ2One d k <;> decide

lemma firstClass (ν : PontryaginBundle cp2CohomRing)
    (h : WhitneyPontryaginDual cp2TangentBundle ν) : ν.p 1 = (-3 : Int) := by
  have e := h 1 le_rfl
  have calcInt (x y : Int) (hy : y = 1) (hx : 0 + 1 * x + 3 * y = 0) : x = -3 := by
    omega
  exact calcInt (ν.p 1) (ν.p 0) ν.p_zero e

lemma impossibleSquare (x : Int) (h : x * x = -3) : False := by
  nlinarith [sq_nonneg x]

end OMA.Aux_mo_80758

open OMA.S_mo_80758 OMA.Aux_mo_80758

theorem OMA.solution : type_of% @OMA.S_mo_80758.main := by
  refine ⟨⟨invInt, invBool⟩, ⟨?_, ?_⟩, ?_, ⟨rfl, ?_⟩, ?_⟩
  · intro ν h
    refine ⟨firstClass ν h, ?_⟩
    rintro ⟨_,η,e,_,he,hs⟩
    exact impossibleSquare e (hs.symm.trans ((he 1).symm.trans (firstClass ν h)))
  · intro H f ν h
    rintro ⟨_,η,e,_,he,hs⟩
    have eq : ν.p 1 = H.cup e e := (he 1).trans hs
    have a := firstClass _ h
    change f.toFun 4 (ν.p 1) = (-3 : Int) at a
    rw [eq] at a
    exact impossibleSquare (f.toFun 2 e) ((f.map_cup e e).symm.trans a)
  · let w : TruncPolyZ2 2 := fun i => decide (i.val < 2)
    have hw : truncPolyZ2Mul cp2StiefelWhitney w = truncPolyZ2One 2 := by
      funext i
      fin_cases i <;> rfl
    obtain ⟨q,_,u⟩ := invBool 2 cp2StiefelWhitney rfl
    exact ⟨w, hw, rfl, rfl, rfl, fun r hr => (u r hr).trans (u w hw).symm⟩
  · intro dat
    have h := dat.whitney_cong
    change (dat.eulerNum - 2 * 1) % 4 = 0 at h
    omega
  · intro T
    refine ⟨?_, ?_, fun n hn => ⟨n-2, by omega⟩, fun n hn => ⟨n-3, by omega⟩⟩
    · intro m n h
      have a := T.valid_dims _ _ _ h
      have b : n - m ≠ 1 := fun e => T.no_codim1 _ _ _ e h
      have c : ¬ m < n - m := fun e => T.no_high_codim _ _ _ e h
      omega
    · intro m n h
      have a := T.valid_dims _ _ _ h
      have b : n - m ≠ 1 := fun e => T.no_codim1 _ _ _ e h
      have c : ¬ m < n - m := fun e => T.no_high_codim _ _ _ e h
      have d : n - m ≠ 2 := fun e => T.no_orientable_codim2 _ _ e h
      have f : n - m ≠ m := fun e => T.no_orientable_middle _ _ e h
      omega
