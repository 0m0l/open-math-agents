import OMAStatements.S_mo_279800
import Mathlib

open OMA.S_mo_279800
namespace Helpers
variable {L : Type} [Lattice L] {n : ℕ}

def Tests (r s p z : L) := p ≤ s ∨ r ≤ z ∧ s ≤ z

lemma test (v : Fin n → L) (u : Fin n → Bool) (p z : L)
    (hu : ∀ i, if u i then p ≤ v i else v i ≤ z)
    (t : LTerm n) : if t.eval u then p ≤ t.eval v else t.eval v ≤ z := by
  induction t with
  | var i => exact hu i
  | sup s t ih jh =>
    simp only [LTerm.eval]
    by_cases hs : s.eval u = true <;> by_cases ht : t.eval u = true <;>
      simp [hs, ht] at ih jh ⊢
    all_goals first | exact ⟨ih,jh⟩ | exact ih.trans le_sup_left | exact jh.trans le_sup_right
  | inf s t ih jh =>
    simp only [LTerm.eval]
    by_cases hs : s.eval u = true <;> by_cases ht : t.eval u = true <;>
      simp [hs, ht] at ih jh ⊢
    all_goals first | exact ⟨ih,jh⟩ | exact inf_le_left.trans ih | exact inf_le_right.trans jh

lemma tests {t s : LTerm n} (h : ∀ u : Fin n → Bool, t.eval u = s.eval u)
    (v : Fin n → L) (u : Fin n → Bool) (p z : L)
    (hu : ∀ i, if u i then p ≤ v i else v i ≤ z) :
    Tests (t.eval v) (s.eval v) p z := by
  have ht := test v u p z hu t
  have hs := test v u p z hu s
  rw [h u] at ht
  cases e : s.eval u <;> simp [e] at ht hs
  · exact .inr ⟨ht,hs⟩
  · exact .inl hs

lemma strip [IsModularLattice L] {r s p z : L} (ht : Tests r s p z)
    (hb : p ⊓ z ≤ s) (h : r ⊔ p ≤ s ⊔ p) : r ≤ s := by
  rcases ht with hp | ⟨hr,hs⟩
  · exact le_sup_left.trans (h.trans (sup_le le_rfl hp))
  have g := le_inf (le_sup_left.trans h) hr
  rwa [sup_inf_assoc_of_le p hs, sup_eq_left.mpr hb] at g

lemma Tests.add {r s p z q : L} (ht : Tests r s p z) (hq : q ≤ z) :
    Tests (r ⊔ q) (s ⊔ q) p z :=
  ht.imp (fun h => h.trans le_sup_left) (fun h => ⟨sup_le h.1 hq, sup_le h.2 hq⟩)

def base (x y z : L) := x ⊓ y ⊔ x ⊓ z ⊔ y ⊓ z

lemma strip3 [IsModularLattice L] {r s x y z : L}
    (a : Tests r s (x ⊓ y) z) (b : Tests r s (x ⊓ z) y)
    (c : Tests r s (y ⊓ z) x) (hb : x ⊓ y ⊓ z ≤ s)
    (h : r ⊔ base x y z ≤ s ⊔ base x y z) : r ≤ s := by
  apply strip a hb
  apply strip (b.add (show x ⊓ y ≤ y from inf_le_right))
  · exact (show x ⊓ z ⊓ y = x ⊓ y ⊓ z by ac_rfl).le.trans (hb.trans le_sup_left)
  apply strip ((c.add (show x ⊓ y ≤ x from inf_le_left)).add
    (show x ⊓ z ≤ x from inf_le_left))
  · exact (show y ⊓ z ⊓ x = x ⊓ y ⊓ z by ac_rfl).le.trans
      (hb.trans (le_sup_left.trans le_sup_left))
  simpa only [base, sup_assoc] using h

lemma down [IsModularLattice L] {t s : LTerm 3}
    (h : ∀ u : Fin 3 → Bool, t.eval u = s.eval u)
    (v : Fin 3 → L) (w : L) (hw : base (v 0) (v 1) (v 2) ≤ w)
    (g : t.eval v ⊓ w ⊔ base (v 0) (v 1) (v 2) ≤ s.eval v ⊓ w ⊔ base (v 0) (v 1) (v 2)) :
    t.eval v ⊓ w ≤ s.eval v ⊓ w := by
  simp only [base, sup_le_iff] at hw
  have aux : ∀ (u : Fin 3 → Bool) (p z : L), p ≤ w →
      (∀ i, if u i then p ≤ v i else v i ≤ z) →
      Tests (t.eval v ⊓ w) (s.eval v ⊓ w) p z := by
    intro u p z hp hu
    exact (tests h v u p z hu).imp (fun a => le_inf a hp)
      (fun a => ⟨inf_le_left.trans a.1, inf_le_left.trans a.2⟩)
  apply strip3 (x := v 0) (y := v 1) (z := v 2) _ _ _ _ g
  · apply aux ![true,true,false] _ _ hw.1.1
    intro i
    fin_cases i <;> simp
  · apply aux ![true,false,true] _ _ hw.1.2
    intro i
    fin_cases i <;> simp
  · apply aux ![false,true,true] _ _ hw.2
    intro i
    fin_cases i <;> simp
  · refine le_inf ?_ (inf_le_left.trans hw.1.1)
    clear h g aux
    induction s with
    | var i => fin_cases i <;> simp [LTerm.eval] <;> exact inf_le_left.trans (by simp)
    | sup a b ih jh => exact ih.trans le_sup_left
    | inf a b ih jh => exact le_inf ih jh

section
variable [IsModularLattice L]
open DiamondM3

def mid (x y z : L) := (x ⊔ y) ⊓ (x ⊔ z) ⊓ (y ⊔ z)
def arm (x y z : L) := x ⊓ (y ⊔ z)

lemma combine (x y z : L) : mid x y z ≤ arm x y z ⊔ arm y x z := by
  unfold mid arm
  rw [sup_inf_assoc_of_le y le_sup_left, sup_comm x (y ⊓ _),
    sup_inf_assoc_of_le x (inf_le_left.trans le_sup_left), sup_comm]

omit [IsModularLattice L] in
lemma arms (x y z : L) : arm x y z ≤ mid x y z :=
  le_inf (le_inf (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_left)) inf_le_right

def bound (x y z t : L) : DiamondM3 → Prop
  | bot => True
  | a => arm x y z ≤ t
  | b => arm y x z ≤ t
  | c => arm z x y ≤ t
  | top => mid x y z ≤ t

lemma lower (v : Fin 3 → L) (t : LTerm 3) :
    bound (v 0) (v 1) (v 2) (t.eval v) (t.eval ![a,b,c]) := by
  generalize hx : v 0 = x
  generalize hy : v 1 = y
  generalize hz : v 2 = z
  have ha := arms x y z
  have hb : arm y x z ≤ mid x y z := by
    convert arms y x z using 1
    unfold mid
    ac_rfl
  have hc : arm z x y ≤ mid x y z := by
    convert arms z x y using 1
    unfold mid
    ac_rfl
  have hab := combine x y z
  have hac : mid x y z ≤ arm x y z ⊔ arm z x y := by
    convert combine x z y using 1 <;> simp only [mid, arm] <;> ac_rfl
  have hbc : mid x y z ≤ arm y x z ⊔ arm z x y := by
    convert combine y z x using 1 <;> simp only [mid, arm] <;> ac_rfl
  induction t with
  | var i =>
    fin_cases i <;> simp [LTerm.eval, bound, arm, hx, hy, hz]
  | sup s t ih jh =>
    simp only [LTerm.eval]
    generalize s.eval ![a,b,c] = i at *
    generalize t.eval ![a,b,c] = j at *
    cases i <;> cases j <;>
      simp only [bound] at ih jh
    all_goals first | exact True.intro | exact ih.trans le_sup_left | exact jh.trans le_sup_right |
      exact hab.trans (sup_le_sup ih jh) | exact hac.trans (sup_le_sup ih jh) |
      exact hbc.trans (sup_le_sup ih jh) |
      exact hab.trans (sup_le (jh.trans le_sup_right) (ih.trans le_sup_left)) |
      exact hac.trans (sup_le (jh.trans le_sup_right) (ih.trans le_sup_left)) |
      exact hbc.trans (sup_le (jh.trans le_sup_right) (ih.trans le_sup_left))
  | inf s t ih jh =>
    simp only [LTerm.eval]
    generalize s.eval ![a,b,c] = i at *
    generalize t.eval ![a,b,c] = j at *
    cases i <;> cases j <;> simp only [bound] at ih jh
    all_goals first | exact True.intro | exact le_inf ih jh |
      exact le_inf (ha.trans ih) jh | exact le_inf (hb.trans ih) jh |
      exact le_inf (hc.trans ih) jh | exact le_inf ih (ha.trans jh) |
      exact le_inf ih (hb.trans jh) | exact le_inf ih (hc.trans jh)
end

lemma revEval {K : Type} [Lattice K] (f : L → K)
    (a : ∀ x y, f (x ⊔ y) = f x ⊓ f y) (b : ∀ x y, f (x ⊓ y) = f x ⊔ f y)
    (v : Fin n → L) (t : LTerm n) :
    t.dual.eval (f ∘ v) = f (t.eval v) := by
  induction t <;> simp [LTerm.eval, LTerm.dual, *]

lemma dualBool {t s : LTerm n} (h : ∀ u : Fin n → Bool, t.eval u = s.eval u) :
    ∀ u : Fin n → Bool, t.dual.eval u = s.dual.eval u := by
  intro u
  have g := revEval Bool.not (by decide) (by decide) (Bool.not ∘ u)
  simpa [Function.comp_def] using (g t).trans ((congrArg Bool.not (h _)).trans (g s).symm)

open DiamondM3

def flipM : DiamondM3 → DiamondM3
  | bot => top
  | top => bot
  | i => i

lemma upper [IsModularLattice L] (v : Fin 3 → L) (t : LTerm 3) :
    @bound Lᵒᵈ (inferInstance : Lattice Lᵒᵈ) (v 0) (v 1) (v 2)
      (OrderDual.toDual (t.eval v)) (flipM (t.eval ![a,b,c])) := by
  have h := lower (L := Lᵒᵈ) (OrderDual.toDual ∘ v) t.dual
  rw [revEval OrderDual.toDual (fun _ _ => rfl) (fun _ _ => rfl)] at h
  have g := revEval flipM (fun x y => by cases x <;> cases y <;> rfl)
    (fun x y => by cases x <;> cases y <;> rfl) ![a,b,c] t
  have e : flipM ∘ ![a,b,c] = ![a,b,c] := by funext i; fin_cases i <;> rfl
  rw [e] at g
  rw [g] at h
  exact h

section
variable [IsModularLattice L]

lemma center {x y z r s : L} (hr : r ≤ x ⊔ y ⊓ z) (hs : arm x y z ≤ s) :
    (r ⊔ base x y z) ⊓ mid x y z ≤ s ⊔ base x y z := by
  have hb : base x y z ≤ x ⊔ y ⊓ z :=
    sup_le (sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_left)) le_sup_right
  apply (inf_le_inf (sup_le hr hb) (show mid x y z ≤ y ⊔ z from inf_le_right)).trans
  rw [sup_comm, sup_inf_assoc_of_le x (inf_le_left.trans le_sup_left)]
  exact sup_le (le_sup_right.trans le_sup_right) (hs.trans le_sup_left)

lemma three {t s : LTerm 3} (h : ∀ u : Fin 3 → Bool, t.eval u = s.eval u)
    (g : t.eval ![a,b,c] = s.eval ![a,b,c]) (v : Fin 3 → L) : t.eval v ≤ s.eval v := by
  let d := base (v 0) (v 1) (v 2)
  let w := t.eval v ⊔ s.eval v ⊔ d
  suffices t.eval v ⊓ w ≤ s.eval v ⊓ w by
    exact (le_inf le_rfl (le_sup_left.trans le_sup_left)).trans (this.trans inf_le_left)
  apply down h v w le_sup_right
  rw [inf_eq_left.mpr (show t.eval v ≤ w from le_sup_left.trans le_sup_left),
    inf_eq_left.mpr (show s.eval v ≤ w from le_sup_right.trans le_sup_left)]
  have du := dualBool h
  have dt := revEval (K := Lᵒᵈ) OrderDual.toDual (fun _ _ => rfl) (fun _ _ => rfl) v
  have dm : d ≤ mid (v 0) (v 1) (v 2) := by
    unfold d base mid
    simp only [sup_le_iff, le_inf_iff]
    repeat' constructor
    all_goals first | exact inf_le_left.trans le_sup_left | exact inf_le_left.trans le_sup_right |
      exact inf_le_right.trans le_sup_left | exact inf_le_right.trans le_sup_right
  have step := down (L := Lᵒᵈ) (t := s.dual) (s := t.dual) (fun u => (du u).symm)
    (OrderDual.toDual ∘ v) d dm
  rw [dt t, dt s] at step
  apply step
  change (t.eval v ⊔ d) ⊓ mid (v 0) (v 1) (v 2) ≤ (s.eval v ⊔ d) ⊓ mid (v 0) (v 1) (v 2)
  refine le_inf ?_ inf_le_right
  have hr := upper v t
  have hs := lower v s
  rw [g] at hr
  unfold d
  generalize v 0 = x, v 1 = y, v 2 = z at hr hs ⊢
  generalize e : s.eval ![a,b,c] = i at hr hs
  cases i
  · exact inf_le_left.trans (sup_le (show t.eval v ≤ base x y z from hr) le_rfl) |>.trans le_sup_right
  · exact center hr hs
  · convert center (x := y) (y := x) (z := z) (r := t.eval v) (s := s.eval v) hr hs using 1 <;>
      simp only [base, mid] <;> ac_rfl
  · convert center (x := z) (y := x) (z := y) (r := t.eval v) (s := s.eval v) hr hs using 1 <;>
      simp only [base, mid] <;> ac_rfl
  · exact inf_le_right.trans ((show mid x y z ≤ s.eval v from hs).trans le_sup_left)
end

lemma monoEval (t : LTerm n) {v w : Fin n → L} (h : ∀ i, v i ≤ w i) :
    t.eval v ≤ t.eval w := by
  induction t with
  | var i => exact h i
  | sup _ _ a b => exact sup_le_sup a b
  | inf _ _ a b => exact inf_le_inf a b

section
variable {D : Type} [DistribLattice D] [DecidableLE D]

def bits (v : Fin n → D) (q : D) (i : Fin n) := decide (q ≤ v i)

lemma detect (v : Fin n → D) (t : LTerm n) (p b : D)
    (h : ∀ q ≤ p, t.eval (bits v q) = true → q ≤ b) : p ⊓ t.eval v ≤ b := by
  induction t generalizing p with
  | var i => exact h _ inf_le_left (by simp [LTerm.eval, bits])
  | sup s t ih jh =>
    rw [LTerm.eval, inf_sup_left]
    apply sup_le
    · exact ih p fun q hq e => h q hq (by simp [LTerm.eval,e])
    · exact jh p fun q hq e => h q hq (by simp [LTerm.eval,e])
  | inf s t ih jh =>
    rw [LTerm.eval, ← inf_assoc]
    apply jh
    intro q hq eq
    suffices q ⊓ s.eval v ≤ b from (inf_eq_left.mpr (hq.trans inf_le_right)) ▸ this
    apply ih
    intro r hr er
    have et : t.eval (bits v q) ≤ t.eval (bits v r) :=
      monoEval t fun i => by simp [bits]; intro a; exact decide_eq_true (hr.trans (of_decide_eq_true a))
    rw [eq] at et
    exact h r (hr.trans (hq.trans inf_le_left)) (by simp_all [LTerm.eval])
end

lemma distLe {D : Type} [DistribLattice D] {t s : LTerm n}
    (h : ∀ u : Fin n → Bool, t.eval u = s.eval u) (v : Fin n → D) :
    t.eval v ≤ s.eval v := by
  classical
  conv_lhs => rw [← inf_idem (t.eval v)]
  apply detect
  intro q _ e
  rw [h] at e
  have g : ∀ a : LTerm n, a.eval (bits v q) = true → q ≤ a.eval v := by
    intro a
    induction a with
    | var i => simp [LTerm.eval,bits]
    | sup a b ih jh =>
      simp [LTerm.eval]
      exact fun he => he.elim (fun f => (ih f).trans le_sup_left) (fun f => (jh f).trans le_sup_right)
    | inf a b ih jh => simp [LTerm.eval]; grind
  exact g s e

lemma two {t s : LTerm 2} (h : ∀ u : Fin 2 → Bool, t.eval u = s.eval u)
    (v : Fin 2 → L) : t.eval v ≤ s.eval v := by
  have hi : ∀ a : LTerm 2, a.eval v ≤ v 0 ⊔ v 1 := by
    intro a
    induction a with
    | var i => fin_cases i <;> simp [LTerm.eval]
    | sup _ _ i j => exact sup_le i j
    | inf _ _ i j => exact inf_le_left.trans i
  have lo : ∀ a : LTerm 2, v 0 ⊓ v 1 ≤ a.eval v := by
    intro a
    induction a with
    | var i => fin_cases i <;> simp [LTerm.eval]
    | sup _ _ i j => exact i.trans le_sup_left
    | inf _ _ i j => exact le_inf i j
  rcases tests h v ![true,false] (v 0) (v 1) (by intro i; fin_cases i <;> simp) with a|a <;>
    rcases tests h v ![false,true] (v 1) (v 0) (by intro i; fin_cases i <;> simp) with b|b
  · exact (hi t).trans (sup_le a b)
  · exact b.1.trans a
  · exact a.1.trans b
  · exact (le_inf b.1 a.1).trans (lo s)

inductive P | o | l | m | r | i
  deriving DecidableEq
open P

instance : Lattice P where
  le x y := x = o ∨ y = i ∨ x = y ∨ x = l ∧ y = m
  le_refl _ := by simp
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup x y := match x,y with
    | o,y => y
    | x,o => x
    | l,l => l
    | l,m | m,l | m,m => m
    | r,r => r
    | _,_ => i
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf x y := match x,y with
    | i,y => y
    | x,i => x
    | l,l | l,m | m,l => l
    | m,m => m
    | r,r => r
    | _,_ => o
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

lemma substEval {k : ℕ} (σ : Fin n → LTerm k) (v : Fin k → L) (t : LTerm n) :
    (t.subst σ).eval v = t.eval (fun i => (σ i).eval v) := by
  induction t <;> simp [LTerm.eval,LTerm.subst, *]

lemma mapEval {K : Type} [Lattice K] (f : LatticeHom L K) (v : Fin n → L) (t : LTerm n) :
    f (t.eval v) = t.eval (f ∘ v) := by
  induction t <;> simp [LTerm.eval, *]

lemma piEval {ι : Type} {F : ι → Type} [∀ j, Lattice (F j)]
    (v : Fin n → ∀ j, F j) (t : LTerm n) (j : ι) :
    t.eval v j = t.eval (fun k => v k j) := by
  induction t <;> simp [LTerm.eval, *]

lemma lm (e : LTerm n × LTerm n) (h : LatEq e) : OMA.S_mo_279800.ModEq e :=
  fun K _ _ => h K

lemma mf (e : LTerm n × LTerm n) (h : OMA.S_mo_279800.ModEq e) : FinModEq e :=
  fun K _ _ _ => h K

lemma fd (e : LTerm n × LTerm n) (h : FinModEq e) : DistEq e :=
  fun _ _ v => le_antisymm (distLe (h Bool) v) (distLe (fun u => (h Bool u).symm) v)

lemma collapse (e : LTerm 3 × LTerm 3) (h : Satisfies Bool e ∧ Satisfies DiamondM3 e) :
    OMA.S_mo_279800.ModEq e :=
  fun _ _ _ v => le_antisymm (three h.1 (h.2 _) v)
    (three (fun u => (h.1 u).symm) (h.2 _).symm v)

lemma small (e : LTerm 2 × LTerm 2) (h : Satisfies Bool e) : LatEq e :=
  fun _ _ v => le_antisymm (two h v) (two (fun u => (h u).symm) v)

end Helpers

open Helpers

theorem OMA.solution : type_of% @OMA.S_mo_279800.main := by
  refine ⟨⟨lm, mf, fd, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n e h L _ _ _ v
    have d := revEval (L := Lᵒᵈ) (K := L) OrderDual.ofDual (fun _ _ => rfl)
      (fun _ _ => rfl) (OrderDual.toDual ∘ v)
    exact (d e.1).trans ((congrArg OrderDual.ofDual (h Lᵒᵈ _)).trans (d e.2).symm)
  · intro n k e σ h L _ _ _ v
    exact (substEval σ v e.1).trans ((h L _).trans (substEval σ v e.2).symm)
  · intro n e h ι F _ _ _ Q _ f hf S _ g hg v
    choose w hw using fun k => hf (g (v k))
    have he : e.1.eval w = e.2.eval w := by
      funext j
      rw [piEval, piEval]
      exact h (F j) _
    apply hg
    rw [mapEval, mapEval, show g ∘ v = f ∘ w from funext fun k => (hw k).symm,
      ← mapEval, ← mapEval, he]
  · intro L _ _ v
    exact (sup_inf_assoc_of_le (v 1) (show v 0 ⊓ v 2 ≤ v 2 from inf_le_right)).symm
  · intro h
    exact (show P.l ≠ P.m by decide) (h P ![P.l,P.r,P.m])
  · intro L _ v
    exact inf_sup_left (v 0) (v 1) (v 2)
  · intro h
    exact (show DiamondM3.a ≠ DiamondM3.bot by decide) (h DiamondM3 ![.a,.b,.c])
  · intro e
    exact ⟨⟨fun h => collapse e ⟨h Bool,h DiamondM3⟩, mf e⟩,
      ⟨fun h => ⟨h Bool,h DiamondM3⟩, collapse e⟩⟩
  · intro e
    exact ⟨⟨lm e, fun h => small e (h Bool)⟩,
      ⟨mf e, fun h => lm e (small e (h Bool))⟩,
      ⟨fd e, fun h => mf e (lm e (small e (h Bool)))⟩,
      ⟨fun h => h Bool, fun h => fd e (mf e (lm e (small e h)))⟩⟩
