import OMAStatements.S_mo_408126
import Mathlib

open OMA.S_mo_408126
namespace Proof
variable {M N A : Type*} [AddCommGroup M] [AddCommGroup N] [Ring A]

lemma sf (n : ℕ) (f : Fin n → M) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc f]

def alt {n : ℕ} (f : Fin n → M) := ∑ i, altSign i.val (f i)

lemma amap {n : ℕ} (g : M → N) (hg : ∀ x y, g (x+y) = g x + g y)
    (f : Fin n → M) : g (alt f) = alt (fun i => g (f i)) := by
  let G := AddMonoidHom.mk' g hg
  change G _ = alt (fun i => G (f i))
  simp [alt, map_sum, altSign, apply_ite G]

def flipP {n : ℕ} (x : Fin (n+1) × Fin n) : Fin (n+1) × Fin n :=
  if h : x.1.val ≤ x.2.val then (x.2.succ, ⟨x.1, by omega⟩)
  else (x.2.castSucc, ⟨x.1.val-1, by omega⟩)

lemma square {n : ℕ} (t : Fin (n+1) → Fin n → M)
    (h : ∀ i j : Fin n, i.val ≤ j.val → t i.castSucc j = t j.succ i) :
    alt (fun i => alt (t i)) = 0 := by
  have s (k : ℕ) (x y : M) : altSign k (x+y) = altSign k x + altSign k y := by
    unfold altSign
    split <;> simp [add_comm]
  simp only [alt, show ∀ k (f : Fin n → M), altSign k (∑ j, f j) = ∑ j, altSign k (f j) from
    fun k f => map_sum (AddMonoidHom.mk' _ (s k)) f Finset.univ]
  rw [← Fintype.sum_prod_type (fun x : Fin (n+1) × Fin n =>
    altSign x.1.val (altSign x.2.val (t x.1 x.2)))]
  refine Finset.sum_involution (fun x _ => flipP x) ?_ ?_ (by simp) ?_
  · rintro ⟨i,j⟩ _
    dsimp [flipP]
    split
    · next e =>
        let k : Fin n := ⟨i, by omega⟩
        have E : t i j = t j.succ k := h k j e
        rw [E]
        simp only [altSign, Fin.val_succ, k]
        split_ifs <;> first | omega | simp
    · next e =>
        let k : Fin n := ⟨i.val-1, by omega⟩
        have eq : i = k.succ := Fin.ext (by simp [k]; omega)
        have E : t i j = t j.castSucc k := by rw [eq, h j k (by simp [k]; omega)]
        rw [E]
        simp only [altSign, Fin.val_castSucc, k]
        split_ifs <;> first | omega | simp
  · rintro ⟨i,j⟩ _ _
    simp [flipP]
    split <;> simp [Fin.ext_iff] <;> omega
  · rintro ⟨i,j⟩ _
    simp only [flipP]
    split <;> simp [Fin.ext_iff] <;> first | omega | split <;> simp [Fin.ext_iff] <;> omega

variable {q : ℕ} (B : Bimodule A M)

def face (f : Cochain A M q) (a : Fin (q+1) → A) : ℕ → M
  | 0 => B.lsmul (a 0) (f (tailTuple a))
  | i+1 => if h : i < q then f (mulFace a ⟨i,h⟩)
    else B.rsmul (f (initTuple a)) (a (Fin.last q))

lemma hh (f : Cochain A M q) (a : Fin (q+1) → A) :
    hochschildDiff B f a = alt (fun i : Fin (q+2) => face B f a i.val) := by
  unfold alt hochschildDiff
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, sf]
  simp [face, Fin.val_last, show ∀ i : Fin q, i.val < q from Fin.isLt, altSign]

lemma mf (a : Fin (q+2) → A) (i j : Fin q) (e : i.val ≤ j.val) :
    mulFace (mulFace a i.castSucc) j = mulFace (mulFace a j.succ) i := by
  funext k
  simp only [mulFace, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | rfl | simp [mul_assoc]
  all_goals grind [Fin.ext_iff, mul_assoc]

lemma ff (f : Cochain A M q) (a : Fin (q+2) → A) (i j : ℕ)
    (e : i ≤ j) (b : j < q+2) :
    face B (fun v => face B f v j) a i =
    face B (fun v => face B f v i) a (j+1) := by
  cases i with
  | zero =>
    cases j with
    | zero => simp [face, mulFace, B.mul_lsmul]; rfl
    | succ j =>
      by_cases hj : j < q
      · simp only [face, dif_pos hj, dif_pos (Nat.succ_lt_succ hj)]
        have z : mulFace a (⟨j+1, by omega⟩ : Fin (q+1)) 0 = a 0 := by
          simp [mulFace]
        rw [z]
        congr 2
        funext k
        simp [tailTuple, mulFace]
      · simp only [face, dif_neg hj, dif_neg (show ¬j+1 < q+1 by omega), B.bimod_assoc]
        rfl
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      by_cases hj : j < q
      · simp only [face, dif_pos hj, dif_pos (show i < q+1 by omega),
          dif_pos (show i < q by omega), dif_pos (Nat.succ_lt_succ hj)]
        exact congrArg f (mf a ⟨i, by omega⟩ ⟨j,hj⟩ (by simp; omega))
      · have ej : j = q := by omega
        subst j
        by_cases hi : i < q
        · simp only [face, dif_pos hi, dif_pos (show i < q+1 by omega),
            dif_neg (lt_irrefl _)]
          have z : mulFace a (⟨i, by omega⟩ : Fin (q+1)) (Fin.last q) = a (Fin.last (q+1)) := by
            simp [mulFace, Fin.val_last, show ¬q < i by omega, show q ≠ i by omega]
          rw [z]
          congr 2
        · have ei : i = q := by omega
          subst i
          simp [face, mulFace, Fin.val_last, B.mul_rsmul]
          congr 3
          funext k
          simp [initTuple, mulFace, k.isLt]

lemma hs (f : Cochain A M q) (a : Fin (q+2) → A) :
    hochschildDiff B (hochschildDiff B f) a = 0 := by
  rw [hh]
  let t := fun (i : Fin (q+3)) (j : Fin (q+2)) =>
    face B (fun v => face B f v j.val) a i.val
  have E (i : Fin (q+3)) : face B (hochschildDiff B f) a i.val = alt (t i) := by
    unfold t
    cases i.val with
    | zero => simp only [face, hh, amap _ (B.lsmul_add _)]
    | succ i =>
      simp only [face]
      split
      · exact hh B f _
      · rw [hh]
        exact amap (fun m => B.rsmul m _) (fun x y => B.rsmul_add x y _) _
  simp_rw [E]
  exact square t (fun i j e => ff B f a i j e j.isLt)

variable {P : Type*} {O : Poset P} (F : PresheafAlgBimod O) {p : ℕ}

local instance mg (G : PresheafAlgBimod O) (U : P) : AddCommGroup (G.mod U) := G.modGroup U
local instance ar (G : PresheafAlgBimod O) (U : P) : Ring (G.alg U) := G.algRing U

lemma ce {c d : Chain O p} (h : ∀ i, c.obj i = d.obj i) : c = d := by
  cases c
  cases d
  congr
  exact funext h

lemma dd (c : Chain O (p+2)) (i j : Fin (p+2)) (e : i.val ≤ j.val) :
    delChain (delChain c i.castSucc) j = delChain (delChain c j.succ) i := by
  apply ce
  intro k
  apply congrArg c.obj
  apply Fin.ext
  simp only [skipIdx, Fin.val_castSucc, Fin.val_succ]
  by_cases u : k.val < j.val <;> by_cases v : k.val < i.val <;>
    simp only [u,v,↓reduceIte,Fin.val_castSucc,Fin.val_succ] <;> split_ifs
  all_goals simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

lemma sd (f : GSCochain F p q) (c : Chain O (p+1)) (a : Fin q → F.alg (chainHead c)) :
    gsSimpDiff F f c a = alt (fun i => gsFaceTerm F f c i a) := sf _ _

lemma trEq (f : GSCochain F p q) {U V : P} (a : Fin q → F.alg U)
    {c d : Chain O p} (e : c = d)
    (h : O.le (chainHead c) U) (l : O.le V (chainLast c))
    (h' : O.le (chainHead d) U) (l' : O.le V (chainLast d)) :
    F.resMod l (f c (fun i => F.resAlg h (a i))) =
    F.resMod l' (f d (fun i => F.resAlg h' (a i))) := by subst d; rfl

lemma ra {U V : P} (h : O.le V U) {n : ℕ} (f : Fin n → F.mod U) :
    F.resMod h (alt f) = alt (fun i => F.resMod h (f i)) :=
  amap _ (F.resMod_add h) f

lemma ss (f : GSCochain F p q) (c : Chain O (p+2)) (a : Fin q → F.alg (chainHead c)) :
    gsSimpDiff F (gsSimpDiff F f) c a = 0 := by
  rw [sd]
  unfold gsFaceTerm
  simp only [sd]
  conv_lhs => arg 1; ext i; erw [ra]
  apply square
  intro i j e
  unfold gsFaceTerm
  erw [F.resMod_comp, F.resMod_comp]
  have C {U V W : P} (h : O.le V U) (l : O.le W V) (v : Fin q → F.alg U) :
      (fun j => F.resAlg l (F.resAlg h (v j))) = (fun j => F.resAlg (O.le_trans l h) (v j)) :=
    funext fun _ => F.resAlg_comp _ _ _
  erw [C _ _ a, C _ _ a]
  exact trEq F f a (dd c i j e) _ _ _ _

lemma linearHH {n : ℕ} (f : Fin n → Cochain A M q) (a : Fin (q+1) → A) :
    hochschildDiff B (fun v => alt (fun i => f i v)) a =
      alt (fun i => hochschildDiff B (f i) a) := by
  let G : ((Fin q → A) → M) →+ M := AddMonoidHom.mk' (fun g => hochschildDiff B g a) (by
    intro x y
    simp only [hochschildDiff, Pi.add_apply, B.lsmul_add, B.rsmul_add, sf]
    have s (k : ℕ) (u v : M) : altSign k (u+v) = altSign k u + altSign k v := by
      unfold altSign
      split <;> simp [add_comm]
    simp only [s, Finset.sum_add_distrib]
    abel)
  have E : (fun v => alt (fun i => f i v)) = alt (M := (Fin q → A) → M) f := by
    funext v
    exact (amap (fun g : (Fin q → A) → M => g v) (fun _ _ => rfl) f).symm
  rw [E]
  exact amap G (map_add G) f

lemma natHH {U V X Y : P} (h : O.le X U) (l : O.le V Y)
    (b : O.le Y X) (d : O.le V U) (f : Cochain (F.alg X) (F.mod Y) q)
    (a : Fin (q+1) → F.alg U) :
    F.resMod l (hochschildDiff (restrictBimod F b) f (fun i => F.resAlg h (a i))) =
      hochschildDiff (restrictBimod F d) (fun v => F.resMod l (f (fun i => F.resAlg h (v i)))) a := by
  erw [hh, hh]
  erw [ra]
  apply congrArg alt
  funext i
  cases i.val with
  | zero =>
    simp [face, restrictBimod, F.resMod_lsmul, F.resAlg_comp, tailTuple]
    rfl
  | succ i =>
    simp only [face]
    split
    · congr 2
      funext k
      simp only [mulFace]
      split_ifs <;> first | rfl | exact (F.resAlg_mul _ _ _).symm
    · simp [restrictBimod, F.resMod_rsmul, F.resAlg_comp, initTuple]
      rfl

lemma comm (f : GSCochain F p q) (c : Chain O (p+1)) (a : Fin (q+1) → F.alg (chainHead c)) :
    gsSimpDiff F (gsHochDiff F f) c a = gsHochDiff F (gsSimpDiff F f) c a := by
  rw [sd]
  unfold gsHochDiff
  have E : gsSimpDiff F f c = fun v => alt (fun i => gsFaceTerm F f c i v) :=
    funext (sd F f c)
  rw [E]
  erw [linearHH _ (fun i v => gsFaceTerm F f c i v)]
  apply congrArg alt
  funext i
  exact natHH F _ _ _ _ _ _

lemma h0 (f : Cochain A M 0) (a : Fin 1 → A) :
    hochschildDiff B f a = B.lsmul (a 0) (f Fin.elim0) - B.rsmul (f Fin.elim0) (a 0) := by
  have E (v : Fin 0 → A) : v = Fin.elim0 := funext fun i => i.elim0
  unfold hochschildDiff
  rw [E (tailTuple a), E (initTuple a)]
  simp [sumFin, altSign, sub_eq_add_neg]

lemma h1 (f : Cochain A M 1) (a : Fin 2 → A) :
    hochschildDiff B f a = 0 ↔
      f (fun _ => a 0 * a 1) = B.lsmul (a 0) (f (fun _ => a 1)) + B.rsmul (f (fun _ => a 0)) (a 1) := by
  have E (v : Fin 1 → A) : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim _ _)
  unfold hochschildDiff
  simp only [sumFin, zero_add]
  rw [E (tailTuple a), E (initTuple a), E (mulFace a _)]
  change _ + -f (fun _ => a 0 * a 1) + _ = 0 ↔ _
  rw [add_right_comm, ← sub_eq_add_neg, sub_eq_zero, eq_comm]
  rfl

lemma z0 (f : Cochain A M 0) : (∀ a, hochschildDiff B f a = 0) ↔
    ∀ x, B.lsmul x (f Fin.elim0) = B.rsmul (f Fin.elim0) x := by
  simp only [h0, sub_eq_zero]
  exact ⟨fun h x => h (fun _ => x), fun h a => h _⟩

lemma z1 (f : Cochain A M 1) : (∀ a, hochschildDiff B f a = 0) ↔
    ∀ x y, f (fun _ => x*y) = B.lsmul x (f (fun _ => y)) + B.rsmul (f (fun _ => x)) y := by
  simp only [h1]
  exact ⟨fun h x y => h ![x,y], fun h a => h _ _⟩

lemma vertices (R : Chain O 0 → Prop) :
    (∀ c, R c) ↔ ∀ U, R (singletonChain O U) := by
  refine ⟨fun h _ => h _, fun h c => ?_⟩
  have e : c = singletonChain O (chainHead c) :=
    ce fun i => congrArg c.obj (Fin.ext (by simp))
  rw [e]
  apply h

lemma edges (R : Chain O 1 → Prop) :
    (∀ c, R c) ↔ ∀ {U V} (h : O.le V U), R (edgeChain O h) := by
  refine ⟨fun g _ _ _ => g _, fun g c => ?_⟩
  have e : c = edgeChain O (c.antitone 0 1 (by decide)) := by
    apply ce
    intro i
    fin_cases i <;> rfl
  rw [e]
  apply g

lemma vert (f : GSCochain F 0 q) (U : P) :
    gsHochDiff F f (singletonChain O U) = hochschildDiff (F.bimod U) (f (singletonChain O U)) := by
  have E : restrictBimod F (O.le_refl U) = F.bimod U := by
    unfold restrictBimod
    simp only [F.resAlg_refl]
  exact congrArg (fun B => hochschildDiff B (f (singletonChain O U))) E

lemma edge (f : GSCochain F 0 q) {U V} (h : O.le V U) (a : Fin q → F.alg U) :
    gsSimpDiff F f (edgeChain O h) a =
    f (singletonChain O V) (fun i => F.resAlg h (a i)) -
      F.resMod h (f (singletonChain O U) a) := by
  have E : gsFaceTerm F f (edgeChain O h) 0 a =
      F.resMod (O.le_refl V) (f (singletonChain O V) (fun i => F.resAlg h (a i))) := by
    unfold gsFaceTerm
    refine trEq F f a (c := delChain (edgeChain O h) 0) (d := singletonChain O V) ?_ h (O.le_refl V) h (O.le_refl V)
    apply ce
    intro i
    fin_cases i
    rfl
  have D : gsFaceTerm F f (edgeChain O h) 1 a =
      F.resMod h (f (singletonChain O U) (fun i => F.resAlg (O.le_refl U) (a i))) := by
    unfold gsFaceTerm
    refine trEq F f a (c := delChain (edgeChain O h) 1) (d := singletonChain O U) ?_ (O.le_refl U) h (O.le_refl U) h
    apply ce
    intro i
    fin_cases i
    rfl
  erw [F.resMod_refl] at E
  simp only [F.resAlg_refl] at D
  change 0 + gsFaceTerm F f (edgeChain O h) 0 a + -gsFaceTerm F f (edgeChain O h) 1 a = _
  erw [E,D]
  simp [sub_eq_add_neg]

lemma s0 (m : GSCochain F 0 0) :
    (∀ c a, gsSimpDiff F m c a = 0) ↔
    ∀ {U V} (h : O.le V U), F.resMod h (m (singletonChain O U) Fin.elim0) =
      m (singletonChain O V) Fin.elim0 := by
  rw [edges]
  apply forall_congr'
  intro U
  apply forall_congr'
  intro V
  apply forall_congr'
  intro h
  have E (a : Fin 0 → F.alg U) : gsSimpDiff F m (edgeChain O h) a = 0 ↔
      F.resMod h (m (singletonChain O U) Fin.elim0) = m (singletonChain O V) Fin.elim0 := by
    erw [edge F m h a]
    have K {W : P} (v : Fin 0 → F.alg W) : v = Fin.elim0 := funext fun i => i.elim0
    erw [K (fun i => F.resAlg h (a i)), K a, sub_eq_zero, eq_comm]
  exact ⟨fun g => (E Fin.elim0).mp (g _), fun g a => (E a).mpr g⟩

lemma mix (m : GSCochain F 1 0) (d : GSCochain F 0 1) {U V} (h : O.le V U)
    (a : Fin 1 → F.alg U) :
    gsSimpDiff F d (edgeChain O h) a - gsHochDiff F m (edgeChain O h) a = 0 ↔
    d (singletonChain O V) (fun _ => F.resAlg h (a 0)) -
      F.resMod h (d (singletonChain O U) (fun _ => a 0)) =
    (F.bimod V).lsmul (F.resAlg h (a 0)) (m (edgeChain O h) Fin.elim0) -
    (F.bimod V).rsmul (m (edgeChain O h) Fin.elim0) (F.resAlg h (a 0)) := by
  have E : a = fun _ => a 0 := funext fun i => congrArg a (Subsingleton.elim _ _)
  unfold gsHochDiff
  erw [sub_eq_zero, edge F d h a, h0, E]
  rfl

lemma vv (f : GSCochain F p q) (c : Chain O p) (a : Fin (q+2) → F.alg (chainHead c)) :
    gsHochDiff F (gsHochDiff F f) c a = 0 :=
  hs (restrictBimod F (c.antitone 0 (Fin.last p) (Nat.zero_le _))) (f c) a

lemma v0 (m : GSCochain F 0 0) :
    (∀ c a, gsHochDiff F m c a = 0) ↔
    ∀ U x, (F.bimod U).lsmul x (m (singletonChain O U) Fin.elim0) =
      (F.bimod U).rsmul (m (singletonChain O U) Fin.elim0) x := by
  rw [vertices]
  apply forall_congr'
  intro U
  rw [vert]
  exact z0 _ _

def unitSec : GSCochain t2Presheaf 0 0 := fun c _ =>
  (show ∀ b, t2Presheaf.mod b from fun b => by
    cases b
    · exact (1 : ℤ)
    · exact (1 : T2Z)) (chainLast c)

def sec : GSCochain t2Presheaf 0 0 := fun c _ =>
  (show ∀ b, t2Presheaf.mod b from fun b => by
    cases b
    · exact (1 : ℤ)
    · exact (⟨0,0,1⟩ : T2Z)) (chainLast c)

end Proof
open Proof

theorem OMA.solution : type_of% @OMA.S_mo_408126.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ M _ B
    exact ⟨fun _ => hs B, z0 B, z1 B⟩
  · intro P O F
    constructor
    · intro U
      letI := F.algRing U
      letI := F.modGroup U
      let B := F.bimod U
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> unfold envAct
      · rw [B.rsmul_one, B.one_lsmul]
      · rw [B.mul_lsmul, B.mul_rsmul, B.bimod_assoc]
      · rw [B.add_lsmul]
      · rw [B.add_rsmul, B.lsmul_add]
      · rw [B.rsmul_add, B.lsmul_add]
    · intro U V h a b m
      unfold envAct
      rw [F.resMod_lsmul, F.resMod_rsmul]
  · intro P O F
    refine ⟨fun _ _ => ss F, fun _ _ => vv F, fun _ _ => Proof.comm F, ?_, ?_, ?_⟩
    · intro p q f c a
      rw [Proof.comm]
      unfold altSign
      split_ifs <;> first | omega | simp
    · intro m
      exact and_congr (s0 F m) (v0 F m)
    · intro m d
      apply and_congr Iff.rfl
      apply and_congr
      · rw [edges]
        exact ⟨fun g U V h x => (mix F m d h (fun _ => x)).mp (g h _),
          fun g U V h a => (mix F m d h a).mpr (g h _)⟩
      · rw [vertices]
        apply forall_congr'
        intro U
        rw [vert]
        letI := F.algRing U
        letI := F.modGroup U
        exact z1 (F.bimod U) (d (singletonChain O U))
  · refine ⟨by decide, ⟨unitSec, rfl, ?_, ?_⟩, ?_, ⟨gsSimpDiff _ sec, gsHochDiff _ sec,
      ?_, ?_, ss _ sec, ?_, vv _ sec⟩⟩
    · apply (s0 _ _).mpr
      intro U V h
      cases U <;> cases V <;> try rfl
      cases h <;> contradiction
    · apply (v0 _ _).mpr
      intro U x
      cases U
      · change ℤ at x
        exact (mul_one x).trans (one_mul x).symm
      · change T2Z at x
        exact (mul_one x).trans (one_mul x).symm
    · rintro ⟨m, hm, h⟩
      have E := (v0 _ m).mp h true (⟨0,1,0⟩ : T2Z)
      rw [hm] at E
      exact (by decide : (⟨0,1,0⟩ : T2Z) * ⟨1,0,0⟩ ≠ (⟨1,0,0⟩ : T2Z) * ⟨0,1,0⟩) E
    · rfl
    · rfl
    · intro c a
      letI := t2Presheaf.modGroup (chainLast c)
      rw [Proof.comm, sub_self]
