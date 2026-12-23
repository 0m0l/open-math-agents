import OMAStatements.S_mo_219313
import Mathlib

-- Problem: mo-219313
-- Upstream: https://mathoverflow.net/questions/219313
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_219313
open OMA.S_mo_219313

lemma period {G : Type} [Group G] [Fintype G] (u : ℕ → G)
    (step : ∀ i j, u (i+j) = u i * u j) : u (Fintype.card G) = u 0 := by
  have z : u 0 = 1 := by
    apply mul_left_cancel (a := u 0)
    rw [← step, mul_one]
  have power (k : ℕ) : u k = u 1 ^ k := by
    induction k with
    | zero => rw [pow_zero, z]
    | succ k ih => rw [step, pow_succ, ih]
  rw [power, z, pow_card_eq_one]

lemma lens (p : ℕ) (hp : 2 ≤ p) (m : ℕ) (A : FinAbGroup m) :
    ¬ IsDoubleIso (zmodGroup p (by omega)) A := by
  rintro ⟨f,g,l,r,h⟩
  have card := Fintype.card_congr (Equiv.mk f g l r)
  simp only [Fintype.card_fin, Fintype.card_prod] at card
  have hm : 2 ≤ m := by
    by_contra! h'
    interval_cases m <;> norm_num at card <;> omega
  let inst : Group (Fin m) := {
    one := A.one
    mul := A.mul
    inv := A.inv
    div := fun a b => A.mul a (A.inv b)
    mul_assoc := A.mul_assoc
    one_mul := A.one_mul
    mul_one := fun x => (A.mul_comm _ _).trans (A.one_mul x)
    inv_mul_cancel := A.mul_left_inv }
  let t (k : ℕ) : Fin p := ⟨k % p, Nat.mod_lt _ (by omega)⟩
  have step (i j : ℕ) : f (t (i+j)) =
      (A.mul (f (t i)).1 (f (t j)).1, A.mul (f (t i)).2 (f (t j)).2) := by
    rw [← h]
    congr 1
    apply Fin.ext
    simp [t, zmodGroup, Nat.mod_add_mod, Nat.add_mod_mod]
  have eq : f (t m) = f (t 0) := by
    apply Prod.ext
    · simpa only [Fintype.card_fin] using period (G := Fin m) (fun i => (f (t i)).1)
        (fun i j => congrArg Prod.fst (step i j))
    · simpa only [Fintype.card_fin] using period (G := Fin m) (fun i => (f (t i)).2)
        (fun i j => congrArg Prod.snd (step i j))
  have e := congrArg Fin.val (Function.LeftInverse.injective (show Function.LeftInverse g f from l) eq)
  change m % p = 0 % p at e
  rw [Nat.mod_eq_of_lt (by nlinarith : m < p), Nat.zero_mod] at e
  omega

variable {n : ℕ} (hn : 0 < n)

lemma mulF (a b : Fin (2*n)) (c : Bool) :
    dicMul n hn ⟨a,false⟩ ⟨b,c⟩ = ⟨a+b,c⟩ := rfl

lemma mulT (a b : Fin (2*n)) :
    dicMul n hn ⟨a,true⟩ ⟨b,false⟩ = ⟨a + -b,true⟩ := by
  simp [dicMul, Fin.add_def, Fin.neg_def, Nat.add_mod_mod]

def mid (h : 0 < n) : Fin (2*n) := ⟨n, by rw [two_mul]; exact Nat.lt_add_of_pos_right h⟩

lemma mulTT (a b : Fin (2*n)) :
    dicMul n hn ⟨a,true⟩ ⟨b,true⟩ = ⟨a + -b + (mid hn),false⟩ := by
  simp [dicMul, Fin.add_def, Fin.neg_def, mid, Nat.mod_add_mod, Nat.add_mod_mod]

lemma assoc (x y z : Dic n) :
    dicMul n hn (dicMul n hn x y) z = dicMul n hn x (dicMul n hn y z) := by
  let _ : NeZero (2*n) := ⟨by omega⟩
  have neg : -(mid hn) = mid hn := by
    apply Fin.ext
    simp only [Fin.neg_def, mid]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rcases x with ⟨a,_|_⟩ <;> rcases y with ⟨b,_|_⟩ <;> rcases z with ⟨c,_|_⟩ <;>
    simp only [mulF, mulT, mulTT, Dic.mk.injEq, and_true, neg_add, neg_neg, neg] <;> abel

lemma leftInv (x : Dic n) : dicMul n hn (dicInv n hn x) x = dicOne n hn := by
  let _ : NeZero (2*n) := ⟨by omega⟩
  rcases x with ⟨a,_|_⟩
  · change dicMul n hn ⟨-a,false⟩ ⟨a,false⟩ = _
    rw [mulF, neg_add_cancel]
    rfl
  · change dicMul n hn ⟨a + mid hn,true⟩ ⟨a,true⟩ = _
    rw [mulTT, add_comm a, add_assoc (mid hn) a, add_neg_cancel, add_zero]
    have e : mid hn + mid hn = 0 := by
      apply Fin.ext
      simp only [Fin.add_def, mid, Fin.val_zero, ← two_mul, Nat.mod_self]
    rw [e]
    rfl

lemma kill {m : ℕ} (G : FinAbGroup m) (f : Dic n → Fin m)
    (hf : IsDicHom hn G f) (x : Dic n) (hx : inDicComm x) : f x = G.one := by
  let _ : NeZero (2*n) := ⟨by omega⟩
  rcases x with ⟨r,b⟩
  obtain ⟨hb,hr⟩ := hx
  change b = false at hb
  subst b
  change r.val % 2 = 0 at hr
  let a : Fin (2*n) := ⟨r.val / 2, by omega⟩
  have ha : r = a + a := by
    apply Fin.ext
    simp only [Fin.add_def, a]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  let y : Dic n := ⟨a,false⟩
  let z : Dic n := ⟨0,true⟩
  have e : dicMul n hn ⟨r,false⟩ (dicMul n hn z y) = dicMul n hn y z := by
    dsimp only [y,z]
    rw [mulT, mulF, mulF, ha, zero_add, add_zero, add_assoc, add_neg_cancel, add_zero]
  let w := f (dicMul n hn z y)
  have hw : G.mul (f ⟨r,false⟩) w = w := by
    unfold w
    rw [← hf, e, hf, hf, G.mul_comm]
  calc
    _ = G.mul G.one (f ⟨r,false⟩) := (G.one_mul _).symm
    _ = G.one := by
      rw [← G.mul_left_inv w, G.mul_assoc, G.mul_comm w, hw]

def pair (n : ℕ) : Dic n ≃ Fin (2*n) × Bool where
  toFun x := (x.r,x.b)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end OMA.Aux_mo_219313

open OMA.S_mo_219313 OMA.Aux_mo_219313

theorem OMA.solution : type_of% @OMA.S_mo_219313.main := by
  refine ⟨lens, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨assoc hn, ?_, leftInv hn⟩
    rintro ⟨a,b⟩
    let _ : NeZero (2*n) := ⟨by omega⟩
    change dicMul n hn ⟨0,false⟩ ⟨a,b⟩ = _
    rw [mulF, zero_add]
  · rintro n m _ _ h ⟨f,g,l,r⟩
    have e := Fintype.card_congr (((pair n).symm.trans (Equiv.mk f g l r)).trans (pair m))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at e
    omega
  · refine ⟨⟨2,false⟩, ⟨1,false⟩, ⟨0,true⟩, ⟨1,true⟩, ?_⟩
    refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
    · intro h
      have := congrArg (fun x : Dic 2 => x.r.val) h
      contradiction
    · rintro ⟨a,_|_⟩ <;> fin_cases a <;> simp [dicOne, dicMul, Fin.ext_iff]
  · intro n hn m G f
    exact kill hn G f
  · intro n hn he
    let φ (x : Dic n) : Fin 2 × Fin 2 :=
      (⟨x.r.val % 2, by omega⟩, if x.b then 1 else 0)
    refine ⟨φ, ?_, ?_, ?_⟩
    · rintro ⟨a,_|_⟩ ⟨b,_|_⟩ <;>
        simp [φ, dicMul, zmodGroup, Fin.ext_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)] <;>
        omega
    · rintro ⟨i,j⟩
      refine ⟨⟨⟨i.val, by omega⟩, decide (j.val = 1)⟩, ?_⟩
      fin_cases i <;> fin_cases j <;> rfl
    · rintro ⟨a,_|_⟩ <;> simp [φ, zmodGroup, inDicComm, Fin.ext_iff]
  · intro n hn ho
    let ψ (x : Dic n) : Fin 4 :=
      ⟨2 * (x.r.val % 2) + (if x.b then 1 else 0), by split <;> omega⟩
    refine ⟨ψ, ?_, ?_, ?_⟩
    · rintro ⟨a,_|_⟩ ⟨b,_|_⟩ <;>
        simp [ψ, dicMul, zmodGroup, Fin.ext_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)] <;>
        omega
    · intro i
      refine ⟨⟨⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1)⟩, ?_⟩
      fin_cases i <;> rfl
    · rintro ⟨a,_|_⟩ <;> simp [ψ, zmodGroup, inDicComm, Fin.ext_iff]
