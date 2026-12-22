import OMAStatements.S_mo_320599
import Mathlib
-- Credit: @pankajarm

namespace P320599
open OMA.S_mo_320599

section Gen
variable {G : Type} {R : Word G → Word G → Prop}

lemma wr_inv_self (u : Word G) : WordRel R (invWord u ++ u) [] := by
  induction u with
  | nil => exact WordRel.refl _
  | cons a u ih =>
    have h1 : invWord (a :: u) = invWord u ++ [(a.1, !a.2)] := by simp [invWord]
    rw [h1]
    have h2 : invWord u ++ [(a.1, !a.2)] ++ a :: u = invWord u ++ ([(a.1, !a.2), a] ++ u) := by
      simp
    rw [h2]
    have h3 : WordRel R [(a.1, !a.2), a] [] := by
      obtain ⟨g, b⟩ := a
      cases b
      · exact WordRel.cancelPos g
      · exact WordRel.cancelNeg g
    have h4 : WordRel R ([(a.1, !a.2), a] ++ u) ([] ++ u) := WordRel.congr h3 (WordRel.refl u)
    exact WordRel.trans (WordRel.congr (WordRel.refl _) h4) ih

instance presGroupInst : Group (PresGroup G R) where
  mul := PresGroup.mul
  one := PresGroup.one
  inv := PresGroup.inv
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (Quot.mk _) (List.append_assoc a b c)
  one_mul := by rintro ⟨a⟩; rfl
  mul_one := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (List.append_nil a)
  inv_mul_cancel := by
    rintro ⟨a⟩
    exact Quot.sound (wr_inv_self a)

lemma mul_def (x y : PresGroup G R) : PresGroup.mul x y = x * y := rfl
lemma inv_def (x : PresGroup G R) : PresGroup.inv x = x⁻¹ := rfl
lemma one_def : (PresGroup.one : PresGroup G R) = 1 := rfl
def mkW (w : Word G) : PresGroup G R := Quot.mk _ w

lemma mk_append (u v : Word G) :
    (mkW (u ++ v) : PresGroup G R) = mkW u * mkW v := rfl

def evalW {H : Type} [Group H] (f : G → H) (w : Word G) : H :=
  (w.map fun p => if p.2 then f p.1 else (f p.1)⁻¹).prod

lemma evalW_append {H : Type} [Group H] (f : G → H) (u v : Word G) :
    evalW f (u ++ v) = evalW f u * evalW f v := by
  simp [evalW]

lemma evalW_inv {H : Type} [Group H] (f : G → H) (u : Word G) :
    evalW f (invWord u) = (evalW f u)⁻¹ := by
  induction u with
  | nil => simp [evalW, invWord]
  | cons a u ih =>
    have h1 : invWord (a :: u) = invWord u ++ [(a.1, !a.2)] := by simp [invWord]
    rw [h1, evalW_append, ih]
    obtain ⟨g, b⟩ := a
    cases b <;> simp [evalW]

lemma evalW_rel {H : Type} [Group H] (f : G → H)
    (hR : ∀ u v, R u v → evalW f u = evalW f v) {u v : Word G} (h : WordRel R u v) :
    evalW f u = evalW f v := by
  induction h with
  | refl w => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr _ _ ih1 ih2 => rw [evalW_append, evalW_append, ih1, ih2]
  | inv _ ih => rw [evalW_inv, evalW_inv, ih]
  | cancelPos g => simp [evalW]
  | cancelNeg g => simp [evalW]
  | rel h => exact hR _ _ h

def liftP {H : Type} [Group H] (f : G → H) (hR : ∀ u v, R u v → evalW f u = evalW f v) :
    PresGroup G R →* H where
  toFun := Quot.lift (evalW f) (fun _ _ h => evalW_rel f hR h)
  map_one' := rfl
  map_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    exact evalW_append f x y

lemma liftP_gen {H : Type} [Group H] (f : G → H) (hR : ∀ u v, R u v → evalW f u = evalW f v)
    (g : G) : liftP f hR (PresGroup.gen g) = f g := by
  show evalW f [(g, true)] = f g
  simp [evalW]

lemma rel_eq {u v : Word G} (h : R u v) :
    (mkW u : PresGroup G R) = mkW v := Quot.sound (WordRel.rel h)

lemma step {u v : Word G} (p s : Word G) (h : R u v) :
    (mkW (p ++ u ++ s) : PresGroup G R) = mkW (p ++ v ++ s) := by
  rw [mk_append, mk_append, mk_append, mk_append, rel_eq h]

lemma stepB {u v : Word G} (p s : Word G) (h : R v u) :
    (mkW (p ++ u ++ s) : PresGroup G R) = mkW (p ++ v ++ s) :=
  (step p s h).symm

lemma ind {P : PresGroup G R → Prop} (h1 : P 1) (hg : ∀ g x, P x → P (PresGroup.gen g * x))
    (hi : ∀ g x, P x → P ((PresGroup.gen g)⁻¹ * x)) : ∀ x, P x := by
  rintro ⟨w⟩
  induction w with
  | nil => exact h1
  | cons a w ih =>
    obtain ⟨g, b⟩ := a
    cases b
    · exact hi g _ ih
    · exact hg g _ ih

def toMH {G₁ G₂ : Type} {R₁ : Word G₁ → Word G₁ → Prop} {R₂ : Word G₂ → Word G₂ → Prop}
    (f : PresHom (R₁ := R₁) (R₂ := R₂)) : PresGroup G₁ R₁ →* PresGroup G₂ R₂ where
  toFun := f.toFun
  map_one' := f.map_one
  map_mul' := f.map_mul

def ofMH {G₁ G₂ : Type} {R₁ : Word G₁ → Word G₁ → Prop} {R₂ : Word G₂ → Word G₂ → Prop}
    (f : PresGroup G₁ R₁ →* PresGroup G₂ R₂) : PresHom (R₁ := R₁) (R₂ := R₂) where
  toFun := f
  map_one := f.map_one
  map_mul := f.map_mul

end Gen

abbrev bg (n : Nat) (k : Nat) (hk : k + 1 < n) : BraidGen n × Bool := (⟨k, hk⟩, true)
abbrev tg (n : Nat) (k : Nat) (hk : k + 2 < n) : TBraidGen n × Bool := (⟨k, hk⟩, true)

def psiGens (n : Nat) (i : TBraidGen n) : BraidGroup n :=
  braidGen (i.1 + 1) i.2 * braidGen i.1 (by have := i.2; omega)

lemma psi_rel (n : Nat) : ∀ u v, TBraidRel n u v → evalW (psiGens n) u = evalW (psiGens n) v := by
  intro u v h
  cases h with
  | tbraid i h =>
    show (mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega)] : BraidGroup n) =
      mkW [bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega)]
    have e0 : (mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega)] : BraidGroup n) = mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega)] := step [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] [bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega)] (BraidRel.comm (i + 1) (i + 3) (by omega) (by omega) (by omega))
    have e1 : (mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega)] : BraidGroup n) = mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega)] := step [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega)] [bg n (i) (by omega)] (BraidRel.braid (i + 1) (by omega))
    have e2 : (mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega)] : BraidGroup n) = mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] := stepB [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega)] [] (BraidRel.comm (i) (i + 2) (by omega) (by omega) (by omega))
    have e3 : (mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] : BraidGroup n) = mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] := step [bg n (i + 1) (by omega), bg n (i) (by omega)] [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] (BraidRel.braid (i + 2) (by omega))
    have e4 : (mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] : BraidGroup n) = mkW [bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] := step [bg n (i + 1) (by omega)] [bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] (BraidRel.comm (i) (i + 3) (by omega) (by omega) (by omega))
    have e5 : (mkW [bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] : BraidGroup n) = mkW [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] := step [] [bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] (BraidRel.comm (i + 1) (i + 3) (by omega) (by omega) (by omega))
    have e6 : (mkW [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] : BraidGroup n) = mkW [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] := step [bg n (i + 3) (by omega), bg n (i + 1) (by omega)] [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] (BraidRel.comm (i) (i + 2) (by omega) (by omega) (by omega))
    have e7 : (mkW [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega), bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] : BraidGroup n) = mkW [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] := stepB [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega)] [bg n (i) (by omega), bg n (i + 2) (by omega)] (BraidRel.comm (i + 1) (i + 3) (by omega) (by omega) (by omega))
    have e8 : (mkW [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega)] : BraidGroup n) = mkW [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega)] := stepB [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega), bg n (i + 1) (by omega)] [bg n (i + 2) (by omega)] (BraidRel.comm (i) (i + 3) (by omega) (by omega) (by omega))
    have e9 : (mkW [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega)] : BraidGroup n) = mkW [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega)] := step [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega)] [bg n (i + 3) (by omega), bg n (i + 2) (by omega)] (BraidRel.braid (i) (by omega))
    have e10 : (mkW [bg n (i + 3) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega)] : BraidGroup n) = mkW [bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega)] := step [bg n (i + 3) (by omega)] [bg n (i) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega)] (BraidRel.braid (i + 1) (by omega))
    have e11 : (mkW [bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i + 2) (by omega), bg n (i) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega)] : BraidGroup n) = mkW [bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega)] := stepB [bg n (i + 3) (by omega), bg n (i + 2) (by omega), bg n (i + 1) (by omega)] [bg n (i + 1) (by omega), bg n (i + 3) (by omega), bg n (i + 2) (by omega)] (BraidRel.comm (i) (i + 2) (by omega) (by omega) (by omega))
    exact (((((((((((e0).trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11
  | comm i j hi hj hsep =>
    show (mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (j + 1) (by omega), bg n (j) (by omega)] : BraidGroup n) =
      mkW [bg n (j + 1) (by omega), bg n (j) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega)]
    have e0 : (mkW [bg n (i + 1) (by omega), bg n (i) (by omega), bg n (j + 1) (by omega), bg n (j) (by omega)] : BraidGroup n) = mkW [bg n (i + 1) (by omega), bg n (j + 1) (by omega), bg n (i) (by omega), bg n (j) (by omega)] := step [bg n (i + 1) (by omega)] [bg n (j) (by omega)] (BraidRel.comm (i) (j + 1) (by omega) (by omega) (by omega))
    have e1 : (mkW [bg n (i + 1) (by omega), bg n (j + 1) (by omega), bg n (i) (by omega), bg n (j) (by omega)] : BraidGroup n) = mkW [bg n (j + 1) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (j) (by omega)] := step [] [bg n (i) (by omega), bg n (j) (by omega)] (BraidRel.comm (i + 1) (j + 1) (by omega) (by omega) (by omega))
    have e2 : (mkW [bg n (j + 1) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega), bg n (j) (by omega)] : BraidGroup n) = mkW [bg n (j + 1) (by omega), bg n (i + 1) (by omega), bg n (j) (by omega), bg n (i) (by omega)] := step [bg n (j + 1) (by omega), bg n (i + 1) (by omega)] [] (BraidRel.comm (i) (j) (by omega) (by omega) (by omega))
    have e3 : (mkW [bg n (j + 1) (by omega), bg n (i + 1) (by omega), bg n (j) (by omega), bg n (i) (by omega)] : BraidGroup n) = mkW [bg n (j + 1) (by omega), bg n (j) (by omega), bg n (i + 1) (by omega), bg n (i) (by omega)] := step [bg n (j + 1) (by omega)] [bg n (i) (by omega)] (BraidRel.comm (i + 1) (j) (by omega) (by omega) (by omega))
    exact (((e0).trans e1).trans e2).trans e3

def psiHom (n : Nat) : TernaryBraidGroup n →* BraidGroup n := liftP (psiGens n) (psi_rel n)

def phiGens (n : Nat) (i : BraidGen n) : TernaryBraidGroup (2 * n) :=
  tbraidGen (2 * i.1) (by have := i.2; omega) * tbraidGen (2 * i.1 + 1) (by have := i.2; omega)

lemma phi_rel (n : Nat) : ∀ u v, BraidRel n u v → evalW (phiGens n) u = evalW (phiGens n) v := by
  intro u v h
  cases h with
  | braid i h =>
    show (mkW [tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega)] : TernaryBraidGroup (2 * n)) =
      mkW [tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega)]
    have e0 : (mkW [tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega)] : TernaryBraidGroup (2 * n)) = mkW [tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i + 1) (by omega)] := stepB [tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega)] [tg (2 * n) (2 * i + 1) (by omega)] (TBraidRel.comm (2 * i) (2 * i + 3) (by omega) (by omega) (by omega))
    have e1 : (mkW [tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i + 1) (by omega)] : TernaryBraidGroup (2 * n)) = mkW [tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i + 1) (by omega)] := step [] [tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i + 1) (by omega)] (TBraidRel.tbraid (2 * i) (by omega))
    have e2 : (mkW [tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i + 1) (by omega)] : TernaryBraidGroup (2 * n)) = mkW [tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega)] := step [tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i) (by omega)] [] (TBraidRel.tbraid (2 * i + 1) (by omega))
    have e3 : (mkW [tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega)] : TernaryBraidGroup (2 * n)) = mkW [tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega)] := step [tg (2 * n) (2 * i + 2) (by omega)] [tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * i + 2) (by omega), tg (2 * n) (2 * i + 3) (by omega)] (TBraidRel.comm (2 * i) (2 * i + 3) (by omega) (by omega) (by omega))
    exact (((e0).trans e1).trans e2).trans e3
  | comm i j hi hj hsep =>
    show (mkW [tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * j + 1) (by omega)] : TernaryBraidGroup (2 * n)) =
      mkW [tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * j + 1) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega)]
    have e0 : (mkW [tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * j + 1) (by omega)] : TernaryBraidGroup (2 * n)) = mkW [tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * j + 1) (by omega)] := step [tg (2 * n) (2 * i) (by omega)] [tg (2 * n) (2 * j + 1) (by omega)] (TBraidRel.comm (2 * i + 1) (2 * j) (by omega) (by omega) (by omega))
    have e1 : (mkW [tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * j + 1) (by omega)] : TernaryBraidGroup (2 * n)) = mkW [tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * j + 1) (by omega)] := step [] [tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * j + 1) (by omega)] (TBraidRel.comm (2 * i) (2 * j) (by omega) (by omega) (by omega))
    have e2 : (mkW [tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega), tg (2 * n) (2 * j + 1) (by omega)] : TernaryBraidGroup (2 * n)) = mkW [tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * j + 1) (by omega), tg (2 * n) (2 * i + 1) (by omega)] := step [tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * i) (by omega)] [] (TBraidRel.comm (2 * i + 1) (2 * j + 1) (by omega) (by omega) (by omega))
    have e3 : (mkW [tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * j + 1) (by omega), tg (2 * n) (2 * i + 1) (by omega)] : TernaryBraidGroup (2 * n)) = mkW [tg (2 * n) (2 * j) (by omega), tg (2 * n) (2 * j + 1) (by omega), tg (2 * n) (2 * i) (by omega), tg (2 * n) (2 * i + 1) (by omega)] := step [tg (2 * n) (2 * j) (by omega)] [tg (2 * n) (2 * i + 1) (by omega)] (TBraidRel.comm (2 * i) (2 * j + 1) (by omega) (by omega) (by omega))
    exact (((e0).trans e1).trans e2).trans e3


def phiHom (n : Nat) : BraidGroup n →* TernaryBraidGroup (2 * n) := liftP (phiGens n) (phi_rel n)


/-! ## Permutation representation -/

lemma adjTransp_invol {m : Nat} (i : Nat) (h : i + 1 < m) (k : Fin m) :
    adjTransp i h (adjTransp i h k) = k := by
  unfold adjTransp
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

def adjPerm {m : Nat} (i : Nat) (h : i + 1 < m) : Equiv.Perm (Fin m) where
  toFun := adjTransp i h
  invFun := adjTransp i h
  left_inv := adjTransp_invol i h
  right_inv := adjTransp_invol i h

def permGens (m : Nat) (i : BraidGen m) : Equiv.Perm (Fin m) := adjPerm i.1 i.2

lemma perm_rel (m : Nat) : ∀ u v, BraidRel m u v → evalW (permGens m) u = evalW (permGens m) v := by
  intro u v h
  cases h with
  | braid i h =>
    ext k
    simp only [evalW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Equiv.Perm.mul_apply, if_true, permGens, adjPerm, Equiv.coe_fn_mk]
    unfold adjTransp
    split_ifs <;> simp only at * <;> first | omega | simp at *
  | comm i j hi hj hsep =>
    ext k
    simp only [evalW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Equiv.Perm.mul_apply, if_true, permGens, adjPerm, Equiv.coe_fn_mk]
    unfold adjTransp
    split_ifs <;> simp only at * <;> first | omega | simp at *

def permHom (m : Nat) : BraidGroup m →* Equiv.Perm (Fin m) := liftP (permGens m) (perm_rel m)

/-! ## Exponent sums -/

def epsVal (k : Nat) : Int × Int := if k % 2 = 0 then (1, 0) else (0, 1)

def epsGens (n : Nat) (i : TBraidGen n) : Multiplicative (Int × Int) :=
  Multiplicative.ofAdd (epsVal i.1)

lemma eps_rel (n : Nat) : ∀ u v, TBraidRel n u v → evalW (epsGens n) u = evalW (epsGens n) v := by
  intro u v h
  cases h with
  | tbraid i h =>
    simp only [evalW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      if_true, epsGens]
    have : epsVal (i + 2) = epsVal i := by simp [epsVal, Nat.add_mod_right]
    rw [this]
    simp only [mul_comm, mul_left_comm]
  | comm i j hi hj hsep =>
    simp only [evalW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      if_true, epsGens]
    rw [mul_comm]

def epsHom (n : Nat) : TernaryBraidGroup n →* Multiplicative (Int × Int) :=
  liftP (epsGens n) (eps_rel n)

/-! ## Shift on TB_infinity -/

def shGens (i : Nat) : InfTernaryBraidGroup := infTBraidGen (i + 1)

lemma sh_rel : ∀ u v, InfTBraidRel u v → evalW shGens u = evalW shGens v := by
  intro u v h
  cases h with
  | tbraid i =>
    show (mkW [(i + 1, true), (i + 1 + 1, true), (i + 2 + 1, true), (i + 1, true)] :
      InfTernaryBraidGroup) = mkW [(i + 2 + 1, true), (i + 1, true), (i + 1 + 1, true), (i + 2 + 1, true)]
    exact rel_eq (InfTBraidRel.tbraid (i + 1))
  | comm i j hsep =>
    show (mkW [(i + 1, true), (j + 1, true)] : InfTernaryBraidGroup) = mkW [(j + 1, true), (i + 1, true)]
    exact rel_eq (InfTBraidRel.comm (i + 1) (j + 1) (by omega))

def shHom : InfTernaryBraidGroup →* InfTernaryBraidGroup := liftP shGens sh_rel

lemma sh_gen (i : Nat) : shHom (infTBraidGen i) = infTBraidGen (i + 1) := liftP_gen _ _ _

lemma t0_comm (x : InfTernaryBraidGroup) : Commute (infTBraidGen 0) (shHom (shHom (shHom x))) := by
  induction x using ind with
  | h1 => simp
  | hg g x ih =>
    rw [map_mul, map_mul, map_mul]
    refine Commute.mul_right ?_ ih
    show Commute (infTBraidGen 0) (shHom (shHom (shHom (infTBraidGen g))))
    rw [sh_gen, sh_gen, sh_gen]
    exact rel_eq (InfTBraidRel.comm 0 (g + 1 + 1 + 1) (by omega))
  | hi g x ih =>
    rw [map_mul, map_mul, map_mul]
    refine Commute.mul_right ?_ ih
    rw [map_inv, map_inv, map_inv]
    refine Commute.inv_right ?_
    show Commute (infTBraidGen 0) (shHom (shHom (shHom (infTBraidGen g))))
    rw [sh_gen, sh_gen, sh_gen]
    exact rel_eq (InfTBraidRel.comm 0 (g + 1 + 1 + 1) (by omega))

lemma core {H : Type} [Group H] (P P1 P3 C2 C3 D3 D4 E4 t0 t1 t2 : H)
    (c1 : Commute t0 P3) (c2 : Commute t0 D3) (c3 : Commute t1 E4) (c4 : Commute t0 E4)
    (c5 : Commute t1 D4) (c6 : Commute t0 D4) (c7 : Commute t0 C3)
    (hr : t0 * t1 * t2 * t0 = t2 * t0 * t1 * t2) :
    P * C2 * D3 * E4 * t2 * D4⁻¹ * C3⁻¹ * t0 * P1⁻¹ =
      P * C2 * t0 * D3 * t1 * E4 * t2 * P3⁻¹ * t0 * P3 * t2⁻¹ * D4⁻¹ * t1⁻¹ * C3⁻¹ * P1⁻¹ := by
  have kA : ∀ X, P3⁻¹ * (t0 * (P3 * X)) = t0 * X := fun X => by
    rw [← mul_assoc t0, c1.eq]; group
  have kB1 : ∀ X, t0 * (D3 * X) = D3 * (t0 * X) := fun X => by rw [← mul_assoc, c2.eq, mul_assoc]
  have kB2 : ∀ X, t1 * (E4 * X) = E4 * (t1 * X) := fun X => by rw [← mul_assoc, c3.eq, mul_assoc]
  have kB3 : ∀ X, t0 * (E4 * X) = E4 * (t0 * X) := fun X => by rw [← mul_assoc, c4.eq, mul_assoc]
  have kC : ∀ X, t0 * (t1 * (t2 * (t0 * X))) = t2 * (t0 * (t1 * (t2 * X))) := fun X => by
    simp only [← mul_assoc]; rw [hr]
  have kD : ∀ X, t1 * (D4⁻¹ * X) = D4⁻¹ * (t1 * X) := fun X => by
    rw [← mul_assoc, c5.inv_right.eq, mul_assoc]
  have kE1 : ∀ X, t0 * (D4⁻¹ * X) = D4⁻¹ * (t0 * X) := fun X => by
    rw [← mul_assoc, c6.inv_right.eq, mul_assoc]
  have kE2 : t0 * (C3⁻¹ * P1⁻¹) = C3⁻¹ * (t0 * P1⁻¹) := by
    rw [← mul_assoc, c7.inv_right.eq, mul_assoc]
  simp only [mul_assoc]
  rw [kA, kB1, kB2, kB3, kC, mul_inv_cancel_left, kD, mul_inv_cancel_left, kE1, kE2]

lemma lsd_abs {H : Type} [Group H] (s : H →* H) (t0 t1 t2 : H) (h1 : s t0 = t1) (h2 : s t1 = t2)
    (hc : ∀ x, Commute t0 (s (s (s x)))) (hr : t0 * t1 * t2 * t0 = t2 * t0 * t1 * t2)
    (a b c d e : H) :
    let op : H → H → H → H := fun a b c => a * s b * s (s c) * (t0 * ((s (s b))⁻¹ * (s a)⁻¹))
    op a b (op c d e) = op (op a b c) (op a b d) (op a b e) := by
  intro op
  have hc1 : ∀ x, Commute t1 (s (s (s (s x)))) := fun x => by
    have := (hc x).map s
    rwa [h1] at this
  have cP : Commute t0 (s (s (s a)) * s (s (s (s b)))) := by
    have := hc (a * s b); simpa only [map_mul] using this
  calc op a b (op c d e)
      = (a * s b) * s (s c) * s (s (s d)) * s (s (s (s e))) * t2 * (s (s (s (s d))))⁻¹ *
          (s (s (s c)))⁻¹ * t0 * (s a * s (s b))⁻¹ := by
        simp only [op, map_mul, map_inv, h1, h2]; group
    _ = (a * s b) * s (s c) * t0 * s (s (s d)) * t1 * s (s (s (s e))) * t2 *
          (s (s (s a)) * s (s (s (s b))))⁻¹ * t0 * (s (s (s a)) * s (s (s (s b)))) * t2⁻¹ *
          (s (s (s (s d))))⁻¹ * t1⁻¹ * (s (s (s c)))⁻¹ * (s a * s (s b))⁻¹ :=
        core _ _ _ _ _ _ _ _ t0 t1 t2 cP (hc d) (hc1 e) (hc (s e)) (hc1 d) (hc (s d)) (hc c) hr
    _ = op (op a b c) (op a b d) (op a b e) := by
        simp only [op, map_mul, map_inv, h1, h2]; group

/-! ## Ternary rack action -/

section Rack
variable {X : Type} (R : TernaryRack X)

def rackInvStep {n : Nat} (i : Nat) (h : i + 2 < n) (w : Fin n → X) : Fin n → X :=
  fun k =>
    if k.val = i then R.invOp (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩) (w ⟨i + 2, h⟩)
    else if k.val = i + 1 then w ⟨i, by omega⟩
    else if k.val = i + 2 then w ⟨i + 1, by omega⟩
    else w k

lemma rack_li {n : Nat} (i : Nat) (h : i + 2 < n) (v : Fin n → X) :
    rackInvStep R i h (ternaryRackStep R i h v) = v := by
  funext k
  rcases k with ⟨k, hk⟩
  by_cases h0 : k = i
  · subst h0; simp [rackInvStep, ternaryRackStep, R.invOp_op]
  by_cases h1 : k = i + 1
  · subst h1; simp [rackInvStep, ternaryRackStep]
  by_cases h2 : k = i + 2
  · subst h2; simp [rackInvStep, ternaryRackStep]
  simp [rackInvStep, ternaryRackStep, h0, h1, h2]

lemma rack_ri {n : Nat} (i : Nat) (h : i + 2 < n) (v : Fin n → X) :
    ternaryRackStep R i h (rackInvStep R i h v) = v := by
  funext k
  rcases k with ⟨k, hk⟩
  by_cases h0 : k = i
  · subst h0; simp [rackInvStep, ternaryRackStep]
  by_cases h1 : k = i + 1
  · subst h1; simp [rackInvStep, ternaryRackStep]
  by_cases h2 : k = i + 2
  · subst h2; simp [rackInvStep, ternaryRackStep, R.op_invOp]
  simp [rackInvStep, ternaryRackStep, h0, h1, h2]

def rackGens (n : Nat) (i : TBraidGen n) : Equiv.Perm (Fin n → X) where
  toFun := ternaryRackStep R i.1 i.2
  invFun := rackInvStep R i.1 i.2
  left_inv := rack_li R i.1 i.2
  right_inv := rack_ri R i.1 i.2

lemma rack_rel (n : Nat) : ∀ u v, TBraidRel n u v → evalW (rackGens R n) u = evalW (rackGens R n) v := by
  intro u v h
  cases h with
  | tbraid i h =>
    ext w k
    simp only [evalW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Equiv.Perm.mul_apply, if_true, rackGens, Equiv.coe_fn_mk]
    rcases k with ⟨k, hk⟩
    by_cases h0 : k = i
    · subst h0; simp +arith [ternaryRackStep]
    by_cases h1 : k = i + 1
    · subst h1; simp +arith [ternaryRackStep]
    by_cases h2 : k = i + 2
    · subst h2; simp +arith [ternaryRackStep]
    by_cases h3 : k = i + 3
    · subst h3; simp +arith [ternaryRackStep]
    by_cases h4 : k = i + 4
    · subst h4; simp +arith [ternaryRackStep]; exact R.left_sd _ _ _ _ _
    have e1 : k ≠ i + 1 := h1
    simp +arith [ternaryRackStep, h0, h1, h2, h3, h4]
  | comm i j hi hj hsep =>
    ext w k
    simp only [evalW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Equiv.Perm.mul_apply, if_true, rackGens, Equiv.coe_fn_mk]
    rcases k with ⟨k, hk⟩
    have hF : True := trivial
    by_cases g0 : k = i
    · simp +arith [ternaryRackStep, g0, show ¬ (i = j) by omega, show ¬ (j = i) by omega, show ¬ (i = j + 1) by omega, show ¬ (j + 1 = i) by omega, show ¬ (i = j + 2) by omega, show ¬ (j + 2 = i) by omega, show ¬ (i + 1 = j) by omega, show ¬ (j = i + 1) by omega, show ¬ (i + 1 = j + 1) by omega, show ¬ (j + 1 = i + 1) by omega, show ¬ (i + 1 = j + 2) by omega, show ¬ (j + 2 = i + 1) by omega, show ¬ (i + 2 = j) by omega, show ¬ (j = i + 2) by omega, show ¬ (i + 2 = j + 1) by omega, show ¬ (j + 1 = i + 2) by omega, show ¬ (i + 2 = j + 2) by omega, show ¬ (j + 2 = i + 2) by omega]
    by_cases g1 : k = i + 1
    · simp +arith [ternaryRackStep, g1, show ¬ (i = j) by omega, show ¬ (j = i) by omega, show ¬ (i = j + 1) by omega, show ¬ (j + 1 = i) by omega, show ¬ (i = j + 2) by omega, show ¬ (j + 2 = i) by omega, show ¬ (i + 1 = j) by omega, show ¬ (j = i + 1) by omega, show ¬ (i + 1 = j + 1) by omega, show ¬ (j + 1 = i + 1) by omega, show ¬ (i + 1 = j + 2) by omega, show ¬ (j + 2 = i + 1) by omega, show ¬ (i + 2 = j) by omega, show ¬ (j = i + 2) by omega, show ¬ (i + 2 = j + 1) by omega, show ¬ (j + 1 = i + 2) by omega, show ¬ (i + 2 = j + 2) by omega, show ¬ (j + 2 = i + 2) by omega]
    by_cases g2 : k = i + 2
    · simp +arith [ternaryRackStep, g2, show ¬ (i = j) by omega, show ¬ (j = i) by omega, show ¬ (i = j + 1) by omega, show ¬ (j + 1 = i) by omega, show ¬ (i = j + 2) by omega, show ¬ (j + 2 = i) by omega, show ¬ (i + 1 = j) by omega, show ¬ (j = i + 1) by omega, show ¬ (i + 1 = j + 1) by omega, show ¬ (j + 1 = i + 1) by omega, show ¬ (i + 1 = j + 2) by omega, show ¬ (j + 2 = i + 1) by omega, show ¬ (i + 2 = j) by omega, show ¬ (j = i + 2) by omega, show ¬ (i + 2 = j + 1) by omega, show ¬ (j + 1 = i + 2) by omega, show ¬ (i + 2 = j + 2) by omega, show ¬ (j + 2 = i + 2) by omega]
    by_cases g3 : k = j
    · simp +arith [ternaryRackStep, g3, show ¬ (i = j) by omega, show ¬ (j = i) by omega, show ¬ (i = j + 1) by omega, show ¬ (j + 1 = i) by omega, show ¬ (i = j + 2) by omega, show ¬ (j + 2 = i) by omega, show ¬ (i + 1 = j) by omega, show ¬ (j = i + 1) by omega, show ¬ (i + 1 = j + 1) by omega, show ¬ (j + 1 = i + 1) by omega, show ¬ (i + 1 = j + 2) by omega, show ¬ (j + 2 = i + 1) by omega, show ¬ (i + 2 = j) by omega, show ¬ (j = i + 2) by omega, show ¬ (i + 2 = j + 1) by omega, show ¬ (j + 1 = i + 2) by omega, show ¬ (i + 2 = j + 2) by omega, show ¬ (j + 2 = i + 2) by omega]
    by_cases g4 : k = j + 1
    · simp +arith [ternaryRackStep, g4, show ¬ (i = j) by omega, show ¬ (j = i) by omega, show ¬ (i = j + 1) by omega, show ¬ (j + 1 = i) by omega, show ¬ (i = j + 2) by omega, show ¬ (j + 2 = i) by omega, show ¬ (i + 1 = j) by omega, show ¬ (j = i + 1) by omega, show ¬ (i + 1 = j + 1) by omega, show ¬ (j + 1 = i + 1) by omega, show ¬ (i + 1 = j + 2) by omega, show ¬ (j + 2 = i + 1) by omega, show ¬ (i + 2 = j) by omega, show ¬ (j = i + 2) by omega, show ¬ (i + 2 = j + 1) by omega, show ¬ (j + 1 = i + 2) by omega, show ¬ (i + 2 = j + 2) by omega, show ¬ (j + 2 = i + 2) by omega]
    by_cases g5 : k = j + 2
    · simp +arith [ternaryRackStep, g5, show ¬ (i = j) by omega, show ¬ (j = i) by omega, show ¬ (i = j + 1) by omega, show ¬ (j + 1 = i) by omega, show ¬ (i = j + 2) by omega, show ¬ (j + 2 = i) by omega, show ¬ (i + 1 = j) by omega, show ¬ (j = i + 1) by omega, show ¬ (i + 1 = j + 1) by omega, show ¬ (j + 1 = i + 1) by omega, show ¬ (i + 1 = j + 2) by omega, show ¬ (j + 2 = i + 1) by omega, show ¬ (i + 2 = j) by omega, show ¬ (j = i + 2) by omega, show ¬ (i + 2 = j + 1) by omega, show ¬ (j + 1 = i + 2) by omega, show ¬ (i + 2 = j + 2) by omega, show ¬ (j + 2 = i + 2) by omega]
    simp +arith [ternaryRackStep, g0, g1, g2, g3, g4, g5]

def rackHom (n : Nat) : TernaryBraidGroup n →* Equiv.Perm (Fin n → X) :=
  liftP (rackGens R n) (rack_rel R n)

end Rack


lemma part1 (n : Nat) :
      ∃ (φ : PresHom (R₁ := BraidRel n) (R₂ := TBraidRel (2 * n)))
        (ψ : PresHom (R₁ := TBraidRel n) (R₂ := BraidRel n))
        (ψ₂ : PresHom (R₁ := TBraidRel (2 * n)) (R₂ := BraidRel (2 * n)))
        (π : BraidGroup (2 * n) → Fin (2 * n) → Fin (2 * n)),
        (∀ i (h : i + 1 < n),
          φ.toFun (braidGen i h) =
            PresGroup.mul (tbraidGen (2 * i) (by omega)) (tbraidGen (2 * i + 1) (by omega))) ∧
        (∀ i (h : i + 2 < n),
          ψ.toFun (tbraidGen i h) =
            PresGroup.mul (braidGen (i + 1) h) (braidGen i (by omega))) ∧
        (∀ i (h : i + 1 < n),
          ψ₂.toFun (φ.toFun (braidGen i h)) =
            PresGroup.mul
              (PresGroup.mul (braidGen (2 * i + 1) (by omega)) (braidGen (2 * i) (by omega)))
              (PresGroup.mul (braidGen (2 * i + 2) (by omega)) (braidGen (2 * i + 1) (by omega)))) ∧
        (∀ x y k, π (PresGroup.mul x y) k = π x (π y k)) ∧
        (∀ k, π PresGroup.one k = k) ∧
        (∀ i (h : i + 1 < 2 * n) k, π (braidGen i h) k = adjTransp i h k) ∧
        (∀ i (h : i + 1 < n) k,
          π (ψ₂.toFun (φ.toFun (braidGen i h))) k = pairBlockSwap i h k) := by
  refine ⟨ofMH (phiHom n), ofMH (psiHom n), ofMH (psiHom (2 * n)), fun x k => permHom (2 * n) x k,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    exact liftP_gen _ _ _
  · intro i h
    exact liftP_gen _ _ _
  · intro i h
    show psiHom (2 * n) (phiHom n (PresGroup.gen ⟨i, h⟩)) = _
    rw [phiHom, liftP_gen]
    show psiHom (2 * n) (tbraidGen (2 * i) _ * tbraidGen (2 * i + 1) _) = _
    rw [map_mul, tbraidGen, tbraidGen, psiHom, liftP_gen, liftP_gen]
    rfl
  · intro x y k
    show permHom (2 * n) (x * y) k = _
    rw [map_mul]
    rfl
  · intro k
    show permHom (2 * n) 1 k = k
    rw [map_one]
    rfl
  · intro i h k
    show permHom (2 * n) (PresGroup.gen ⟨i, h⟩) k = _
    rw [permHom, liftP_gen]
    rfl
  · intro i h k
    show permHom (2 * n) (psiHom (2 * n) (phiHom n (PresGroup.gen ⟨i, h⟩))) k = _
    rw [phiHom, liftP_gen]
    show permHom (2 * n) (psiHom (2 * n) (tbraidGen (2 * i) _ * tbraidGen (2 * i + 1) _)) k = _
    rw [map_mul, tbraidGen, tbraidGen, psiHom, liftP_gen, liftP_gen]
    simp only [psiGens, map_mul, braidGen, permHom, liftP_gen, Equiv.Perm.mul_apply, permGens,
      adjPerm, Equiv.coe_fn_mk]
    apply Fin.ext
    unfold adjTransp pairBlockSwap
    split_ifs <;> simp only at * <;> first | omega | simp at *

lemma eps_gen (n : Nat) (i : Nat) (h : i + 2 < n) :
    Multiplicative.toAdd (epsHom n (tbraidGen i h)) = epsVal i := by
  rw [tbraidGen, epsHom, liftP_gen]
  rfl

lemma part2 (n : Nat) (hn : 4 ≤ n) :
      (∃ ε : TernaryBraidGroup n → Int × Int,
        ε PresGroup.one = (0, 0) ∧
        (∀ x y, ε (PresGroup.mul x y) = ((ε x).1 + (ε y).1, (ε x).2 + (ε y).2)) ∧
        (∀ a b : Int, ∃ x : TernaryBraidGroup n, ε x = (a, b))) ∧
      (∀ m : Nat, ∀ f : PresHom (R₁ := BraidRel m) (R₂ := TBraidRel n),
        ¬ (∀ y : TernaryBraidGroup n, ∃ x : BraidGroup m, f.toFun x = y)) := by
  have e0 : Multiplicative.toAdd (epsHom n (tbraidGen 0 (by omega))) = (1, 0) := by
    rw [eps_gen]; rfl
  have e1 : Multiplicative.toAdd (epsHom n (tbraidGen 1 (by omega))) = (0, 1) := by
    rw [eps_gen]; rfl
  refine ⟨⟨fun x => Multiplicative.toAdd (epsHom n x), ?_, ?_, ?_⟩, ?_⟩
  · show Multiplicative.toAdd (epsHom n 1) = (0, 0)
    rw [map_one]; rfl
  · intro x y
    show Multiplicative.toAdd (epsHom n (x * y)) = _
    rw [map_mul, toAdd_mul]
    rfl
  · intro a b
    refine ⟨tbraidGen 0 (by omega) ^ a * tbraidGen 1 (by omega) ^ b, ?_⟩
    show Multiplicative.toAdd (epsHom n (tbraidGen 0 _ ^ a * tbraidGen 1 _ ^ b)) = _
    rw [map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow, e0, e1]
    ext <;> simp
  · intro m f hsurj
    let E : BraidGroup m →* Multiplicative (Int × Int) := (epsHom n).comp (toMH f)
    let v : Int × Int := if h : 1 < m then Multiplicative.toAdd (E (braidGen 0 h)) else 0
    have hv : ∀ i (hi : i + 1 < m), Multiplicative.toAdd (E (braidGen i hi)) = v := by
      intro i
      induction i with
      | zero => intro hi; simp only [v, dif_pos hi]
      | succ i ih =>
        intro hi
        rw [← ih (by omega)]
        have hrel : (mkW [bg m i (by omega), bg m (i + 1) hi, bg m i (by omega)] : BraidGroup m) =
            mkW [bg m (i + 1) hi, bg m i (by omega), bg m (i + 1) hi] :=
          rel_eq (BraidRel.braid i (by omega))
        have h2 := congrArg (fun z => Multiplicative.toAdd (E z)) hrel
        change Multiplicative.toAdd (E (braidGen i _ * (braidGen (i + 1) hi * braidGen i _))) =
          Multiplicative.toAdd (E (braidGen (i + 1) hi * (braidGen i _ * braidGen (i + 1) hi))) at h2
        simp only [map_mul, toAdd_mul] at h2
        linear_combination (-1 : Int × Int) • h2
    have hall : ∀ x : BraidGroup m, ∃ k : Int, Multiplicative.toAdd (E x) = k • v := by
      intro x
      induction x using ind with
      | h1 => exact ⟨0, by simp⟩
      | hg g x ih =>
        obtain ⟨k, hk⟩ := ih
        refine ⟨k + 1, ?_⟩
        rw [map_mul, toAdd_mul, hk]
        have := hv g.1 g.2
        rw [show (PresGroup.gen g : BraidGroup m) = braidGen g.1 g.2 from rfl, this]
        rw [add_smul, one_smul, add_comm]
      | hi g x ih =>
        obtain ⟨k, hk⟩ := ih
        refine ⟨k - 1, ?_⟩
        rw [map_mul, toAdd_mul, hk, map_inv, toAdd_inv]
        have := hv g.1 g.2
        rw [show (PresGroup.gen g : BraidGroup m) = braidGen g.1 g.2 from rfl, this]
        rw [sub_smul, one_smul]
        abel
    obtain ⟨x, hx⟩ := hsurj (tbraidGen 0 (by omega))
    obtain ⟨y, hy⟩ := hsurj (tbraidGen 1 (by omega))
    obtain ⟨k, hk⟩ := hall x
    obtain ⟨l, hl⟩ := hall y
    have hx' : Multiplicative.toAdd (E x) = (1, 0) := by
      show Multiplicative.toAdd (epsHom n (f.toFun x)) = _
      rw [hx, e0]
    have hy' : Multiplicative.toAdd (E y) = (0, 1) := by
      show Multiplicative.toAdd (epsHom n (f.toFun y)) = _
      rw [hy, e1]
    rw [hx'] at hk
    rw [hy'] at hl
    have k1 := congrArg Prod.fst hk
    have k2 := congrArg Prod.snd hk
    have l2 := congrArg Prod.snd hl
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at k1 k2 l2
    rcases mul_eq_zero.mp k2.symm with h | h
    · rw [h] at k1; simp at k1
    · rw [h] at l2; simp at l2

lemma part3 : ∃ sh : PresHom (R₁ := InfTBraidRel) (R₂ := InfTBraidRel),
      (∀ i : Nat, sh.toFun (infTBraidGen i) = infTBraidGen (i + 1)) ∧
      let op : InfTernaryBraidGroup → InfTernaryBraidGroup →
               InfTernaryBraidGroup → InfTernaryBraidGroup :=
        fun a b c =>
          PresGroup.mul
            (PresGroup.mul
              (PresGroup.mul a (sh.toFun b))
              (sh.toFun (sh.toFun c)))
            (PresGroup.mul
              (infTBraidGen 0)
              (PresGroup.mul
                (PresGroup.inv (sh.toFun (sh.toFun b)))
                (PresGroup.inv (sh.toFun a))))
      ∀ a b c d e : InfTernaryBraidGroup,
        op a b (op c d e) = op (op a b c) (op a b d) (op a b e) := by
  refine ⟨ofMH shHom, sh_gen, ?_⟩
  intro op a b c d e
  have hr : infTBraidGen 0 * infTBraidGen 1 * infTBraidGen 2 * infTBraidGen 0 =
      infTBraidGen 2 * infTBraidGen 0 * infTBraidGen 1 * infTBraidGen 2 :=
    rel_eq (InfTBraidRel.tbraid 0)
  exact lsd_abs shHom (infTBraidGen 0) (infTBraidGen 1) (infTBraidGen 2) (sh_gen 0) (sh_gen 1)
    t0_comm hr a b c d e

lemma part4 (X : Type) (R : TernaryRack X) (n : Nat) :
      ∃ act : TernaryBraidGroup n → (Fin n → X) → (Fin n → X),
        (∀ v, act PresGroup.one v = v) ∧
        (∀ x y v, act (PresGroup.mul x y) v = act x (act y v)) ∧
        (∀ i (h : i + 2 < n) v, act (tbraidGen i h) v = ternaryRackStep R i h v) := by
  refine ⟨fun x v => rackHom R n x v, ?_, ?_, ?_⟩
  · intro v
    show rackHom R n 1 v = v
    rw [map_one]; rfl
  · intro x y v
    show rackHom R n (x * y) v = _
    rw [map_mul]; rfl
  · intro i h v
    show rackHom R n (PresGroup.gen ⟨i, h⟩) v = _
    rw [rackHom, liftP_gen]
    rfl

end P320599

theorem OMA.solution : type_of% @OMA.S_mo_320599.main :=
  ⟨P320599.part1, fun n hn => P320599.part2 n hn, P320599.part3, P320599.part4⟩
