import OMAStatements.S_mo_346300
import Mathlib

-- Problem: mo-346300
-- Upstream: https://mathoverflow.net/questions/346300
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_346300
open OMA.S_mo_346300
variable {W : WeightMonoid} {R : Type} [CommRing R] [DecidableEq W.Λ]
variable (A : WeightDecompAlg W R) (q : R)
lemma sz (M : RMod R) (r : R) : M.smul r M.zero = M.zero := by
  calc
    _ = M.smul r (M.smul 0 M.zero) := by rw [M.zero_smul]
    _ = _ := by rw [← M.mul_smul, mul_zero, M.zero_smul]

lemma app {V : W.Λ → RMod R} (w : W.Λ) (x y : HomSum W V) :
    evalAt w (x ++ y) = (V w).add (evalAt w x) (evalAt w y) := by
  unfold evalAt
  induction x with
  | nil => simp [RMod.zero_add]
  | cons t l ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    split <;> simp [RMod.add_assoc]

def wt (n : Nat) (t : Σ i, (A.V i).carrier) : Σ i, (A.V i).carrier :=
  ⟨t.1, (A.V t.1).smul (q ^ (n - W.chi t.1)) t.2⟩

lemma ev (n : Nat) (w : W.Λ) (x : HomSum W A.V) :
    evalAt w (x.map (wt A q n)) =
      (A.V w).smul (q ^ (n - W.chi w)) (evalAt w x) := by
  unfold evalAt
  induction x with
  | nil => simp [sz]
  | cons t l ih =>
    obtain ⟨i,v⟩ := t
    by_cases h : i = w
    · subst i
      simp only [List.map_cons, List.foldr_cons, ih, wt, dite_true, RMod.smul_add]
    · simp only [List.map_cons, List.foldr_cons, ih, wt, dif_neg h]

lemma homComm (i j w : W.Λ) (f : (A.V i).carrier) (g : (A.V j).carrier) :
    evalAt w (mulHom A q i j f g) = evalAt w (mulHom A q j i g f) := by
  have h := congrArg (A.V w |>.smul (q ^ (W.chi i + W.chi j - W.chi w)))
    (A.mul_comm_hom i j w f g)
  rw [← ev, Nat.add_comm (W.chi i), ← ev] at h
  simpa only [List.map_map, Function.comp_def, wt, Nat.add_comm, mulHom] using h


lemma fc {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  simp only [List.flatMap_def, List.map_congr_left h]

lemma ha (i j k w : W.Λ) (f : (A.V i).carrier) (g : (A.V j).carrier)
    (z : (A.V k).carrier) :
    evalAt w (mulSum A q (mulHom A q i j f g) [⟨k,z⟩]) =
    evalAt w (mulSum A q [⟨i,f⟩] (mulHom A q j k g z)) := by
  have h := congrArg ((A.V w).smul (q ^ (W.chi i + W.chi j + W.chi k - W.chi w)))
    (A.mul_assoc_hom i j k w f g z)
  rw [← ev, ← ev] at h
  simp only [List.map_flatMap, List.map_map, Function.comp_def, wt] at h
  simp only [mulSum, mulHom, List.flatMap_singleton, List.flatMap_map]
  refine Eq.trans ?_ (h.trans ?_)
  · apply congrArg (evalAt w)
    apply fc
    intro a ha'
    apply List.map_congr_left
    intro b hb
    have := A.chi_le i j a ha'
    have hb' := A.chi_le a k b hb
    rw [A.proj_smul_left, ← RMod.mul_smul, ← pow_add,
      show W.chi a + W.chi k - W.chi b + (W.chi i + W.chi j - W.chi a) =
        W.chi i + W.chi j + W.chi k - W.chi b by omega]
  · apply congrArg (evalAt w)
    apply fc
    intro a ha'
    apply List.map_congr_left
    intro b hb
    have := A.chi_le j k a ha'
    have hb' := A.chi_le i a b hb
    rw [A.proj_smul_right, ← RMod.mul_smul, ← pow_add,
      show W.chi i + W.chi a - W.chi b + (W.chi j + W.chi k - W.chi a) =
        W.chi i + W.chi j + W.chi k - W.chi b by omega]


lemma li {α : Type} {motive : List α → Prop} (x : List α)
    (nil : motive []) (single : ∀ a, motive [a])
    (join : ∀ a b, motive a → motive b → motive (a ++ b)) : motive x := by
  induction x with
  | nil => exact nil
  | cons a b ih => exact join [a] b (single a) ih

variable (x y z : HomSum W A.V) (w : W.Λ)
lemma left : mulSum A q (x ++ y) z = mulSum A q x z ++ mulSum A q y z := by
  simp [mulSum]
lemma right : evalAt w (mulSum A q x (y ++ z)) =
    (A.V w).add (evalAt w (mulSum A q x y)) (evalAt w (mulSum A q x z)) := by
  induction x with
  | nil => exact ((A.V w).zero_add _).symm
  | cons a l ih =>
    unfold mulSum at *
    simp only [List.flatMap_append] at ih
    simp only [List.flatMap_cons, List.flatMap_append, app, ih, RMod.add_assoc]
    have sw (a b c : (A.V w).carrier) :
        (A.V w).add a ((A.V w).add b c) = (A.V w).add b ((A.V w).add a c) := by
      rw [← RMod.add_assoc, RMod.add_comm _ a, RMod.add_assoc]
    exact congrArg ((A.V w).add _) (sw _ _ _)

lemma emptyMap {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] :=
  List.flatMap_eq_nil_iff.mpr (by simp)

lemma comm : evalAt w (mulSum A q x y) = evalAt w (mulSum A q y x) := by
  induction x using li with
  | nil => simp [mulSum, emptyMap]
  | join a b h k => rw [left, app, right, h, k]
  | single a =>
    induction y using li with
    | nil => simp [mulSum]
    | join b c h k => rw [left, app, right, h, k]
    | single b => simpa only [mulSum, List.flatMap_singleton] using homComm A q a.1 b.1 w a.2 b.2

lemma assoc : evalAt w (mulSum A q (mulSum A q x y) z) =
    evalAt w (mulSum A q x (mulSum A q y z)) := by
  induction x using li with
  | nil => simp [mulSum]
  | join a b h k => rw [left, left, left, app, app, h, k]
  | single a =>
    induction y using li with
    | nil => simp [mulSum]
    | join d e h k =>
      have t : mulSum A q [a] (d ++ e) = mulSum A q [a] d ++ mulSum A q [a] e := by
        simp [mulSum]
      rw [t, left, left, app, right, h, k]
    | single b =>
      induction z using li with
      | nil => simp [mulSum, emptyMap]
      | join d e h k =>
        have t : mulSum A q [b] (d ++ e) = mulSum A q [b] d ++ mulSum A q [b] e := by
          simp [mulSum]
        rw [t, right, right, h, k]
      | single c =>
        simpa only [mulSum, List.flatMap_singleton] using ha A q a.1 b.1 c.1 w a.2 b.2 c.2

lemma unitEq : mulSum A q (oneSum A) x = x := by
  induction x with
  | nil => simp [mulSum]
  | cons a l ih =>
    simp only [oneSum, mulSum, List.flatMap_cons, List.flatMap_nil, List.append_nil] at *
    rw [ih]
    simp [mulHom, A.decomp_zero_left, A.proj_one_left, W.chi_zero, RMod.one_smul]

lemma scaling : scaleSum A q (mulSum A q x y) =
    mulSum A 1 (scaleSum A q x) (scaleSum A q y) := by
  simp only [scaleSum, mulSum, List.map_flatMap, List.flatMap_map]
  apply fc
  intro a _
  apply fc
  intro b _
  simp only [mulHom, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro c hc
  rw [one_pow, RMod.one_smul, A.proj_smul_left, A.proj_smul_right,
    ← RMod.mul_smul, ← RMod.mul_smul, ← pow_add, ← pow_add,
    Nat.add_sub_of_le (A.chi_le _ _ _ hc)]

lemma invEq (u : R) (h : q * u = 1) :
    scaleSum A q (scaleSum A u x) = x := by
  simp [scaleSum, List.map_map, Function.comp_def, ← RMod.mul_smul, ← mul_pow, h,
    RMod.one_smul]


lemma top (i j : W.Λ) (f : (A.V i).carrier) (g : (A.V j).carrier)
    (l : List W.Λ) (hl : l.count w ≤ 1) :
    evalAt w (l.map (fun v => (⟨v,A.proj i j v f g⟩ : Σ v, (A.V v).carrier))) =
      if w ∈ l then A.proj i j w f g else (A.V w).zero := by
  unfold evalAt
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = w
    · subst a
      simp at hl
      rw [List.map_cons, List.foldr_cons, ih (by simp [hl])]
      have hn : w ∉ l := fun h => (List.count_pos_iff.mpr h).ne' hl
      simp [hn, RMod.add_zero]
    · simp [h] at hl
      simp [h, Ne.symm h, ih hl]

lemma lim (i j : W.Λ) (f : (A.V i).carrier) (g : (A.V j).carrier) :
    evalAt w (mulHom A 0 i j f g) =
      if w = W.add i j then A.proj i j w f g else (A.V w).zero := by
  have t := ev A 0 (W.chi i + W.chi j) w
    ((A.decomp i j).map (fun v => ⟨v,A.proj i j v f g⟩))
  simp only [List.map_map, Function.comp_def, wt] at t
  unfold mulHom
  rw [t]
  split
  · subst w
    have hc := A.top_count i j
    have hm : W.add i j ∈ A.decomp i j := List.count_pos_iff.mp (by omega)
    rw [top A _ i j f g _ hc.le, if_pos hm, W.chi_add, Nat.sub_self, pow_zero, RMod.one_smul]
  · rename_i hn
    by_cases hm : w ∈ A.decomp i j
    · have h := A.chi_le i j w hm
      have ne := mt (A.top_unique i j w hm) hn
      rw [zero_pow (by omega), RMod.zero_smul]
    · rw [top A _ i j f g _ (by have hc := mt List.count_pos_iff.mp hm; omega), if_neg hm, sz]


lemma tri (n : Nat) (F : Nat → Nat → SL2Basis) :
    2 * ((List.range n).flatMap (fun i => (List.range (n-i)).map (F i))).length =
      n * (n+1) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, Nat.sub_zero, List.flatMap_map]
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [Nat.mul_add, ih (fun i => F i.succ)]
    ring

lemma basis (n : Nat) : (sl2BasisOfDeg n).length = (n+1)*(n+1) ∧
    ∀ b ∈ sl2BasisOfDeg n, b.deg = n := by
  cases n with
  | zero => simp [sl2BasisOfDeg, List.range_succ, SL2Basis.deg]
  | succ m =>
    constructor
    · unfold sl2BasisOfDeg
      dsimp only
      rw [List.length_append]
      have h := tri (m+1+1) (fun j k => SL2Basis.dSide j k (m+1-j-k))
      have g := tri (m+1) (fun i j => SL2Basis.aSide i j (m-i-j))
      have e : (m+1+1)*(m+1+1+1)+(m+1)*(m+1+1) = 2*((m+1+1)*(m+1+1)) := by ring
      omega
    · intro b hb
      simp only [sl2BasisOfDeg, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range] at hb
      rcases hb with ⟨i,hi,j,hj,rfl⟩ | ⟨i,hi,j,hj,rfl⟩ <;> simp only [SL2Basis.deg] <;> omega

lemma coeffApp (u v : SL2Lin R) (b : SL2Basis) :
    sl2Coeff (u ++ v) b = sl2Coeff u b + sl2Coeff v b := by
  unfold sl2Coeff
  induction u with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    split <;> simp [add_assoc]

lemma coeffZero (u : SL2Lin R) (b : SL2Basis) :
    sl2Coeff (u.map (fun t => ((0:R)*0*t.1,t.2))) b = 0 := by
  unfold sl2Coeff
  induction u <;> simp_all

def normal (a j k d : Nat) :=
  if d < a then SL2Basis.aSide (a-d-1) (j+d) (k+d)
  else SL2Basis.dSide (j+a) (k+a) (d-a)

lemma red (a j k d : Nat) (b : SL2Basis) :
    sl2Coeff (reduceSL2 (0:R) a j k d) b = if normal a j k d = b then 1 else 0 := by
  induction a generalizing j k d with
  | zero => simp [reduceSL2, normal, sl2Coeff]
  | succ a ih =>
    cases d with
    | zero => simp [reduceSL2, normal, sl2Coeff]
    | succ d =>
      rw [reduceSL2, coeffApp, coeffZero, add_zero, ih]
      have e : normal a (j+1) (k+1) d = normal (a+1) j k (d+1) := by
        unfold normal
        split <;> split <;> first | omega | congr 1 <;> omega
      rw [e]


def back (m : SegreMon) : SL2Basis :=
  if m.f2 < m.e1 then .aSide (m.e1-m.f2-1) m.f2 m.e2
  else .dSide m.e1 m.f1 (m.f2-m.e1)

lemma backLeft (b : SL2Basis) : back (sl2ToSegre b) = b := by
  cases b <;> simp [back, sl2ToSegre]

lemma eqSeg (m n : SegreMon) (a : m.e1 = n.e1) (b : m.e2 = n.e2)
    (c : m.f1 = n.f1) (d : m.f2 = n.f2) : m = n := by
  cases m
  cases n
  simp_all

lemma backRight (m : SegreMon) : sl2ToSegre (back m) = m := by
  have := m.bal
  unfold back
  split <;> apply eqSeg <;> simp only [sl2ToSegre] <;> omega

lemma segMul (b c : SL2Basis) :
    sl2ToSegre (mulSL2Limit b c) = (sl2ToSegre b).mul (sl2ToSegre c) := by
  cases b <;> cases c <;> simp only [mulSL2Limit] <;> split <;>
    apply eqSeg <;> simp only [sl2ToSegre, SegreMon.mul] <;> omega

lemma rel (b : SL2Basis) :
    sl2Coeff (mulSL2 q (genA R) (genD R)) b - sl2Coeff (mulSL2 q (genB R) (genC R)) b =
      q * q * sl2Coeff (genOne R) b := by
  simp [genA, genB, genC, genD, genOne, mulSL2, mulSL2Basis, reduceSL2, sl2Coeff]
  split_ifs <;> ring

end OMA.Aux_mo_346300

open OMA.S_mo_346300 OMA.Aux_mo_346300

theorem OMA.solution : type_of% @OMA.S_mo_346300.main := by
  refine ⟨?_, ?_, ?_, basis, ?_, ?_, ⟨back, backLeft, backRight, segMul⟩, ?_⟩
  · intro W R _ _ A q
    refine ⟨assoc A q, OMA.Aux_mo_346300.comm A q, ?_⟩
    intro x w
    rw [OMA.Aux_mo_346300.comm A q x, unitEq]
    exact ⟨rfl,rfl⟩
  · intro W R _ _ A u v h
    constructor
    · intro x y w
      rw [scaling]
    · intro x w
      rw [invEq A v x u ((mul_comm v u).trans h), invEq A u x v h]
      exact ⟨rfl,rfl⟩
  · intro W R _ _ A i j f g
    constructor
    · rw [lim, if_pos rfl]
    · intro w hw
      rw [lim, if_neg hw]
  · intro R _ q b
    exact rel q b
  · intro R _ a c b
    cases a <;> cases c <;> exact red _ _ _ _ b
  · intro R _
    constructor
    · simp [sl2Eq, sl2Grad]
    · intro hn a b c d h hg
      simp [sl2Grad] at hg
      rcases hg with ⟨rfl,rfl,rfl,rfl⟩
      simp [sl2Eq, hn] at h

