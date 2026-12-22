import OMAStatements.S_mo_501698
import Mathlib

-- Problem: mo-501698
-- Upstream: https://mathoverflow.net/questions/501698
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_501698
open OMA.S_mo_501698
deriving instance Countable for ArithTerm, ArithForm

lemma reflA (x : Cantor) : ArithLe x x := ⟨.oracle (.var 0), fun _ _ => Iff.rfl⟩

def liftT : ArithTerm → ArithTerm
  | .var i => .var (i+1)
  | .zero => .zero
  | .succ t => .succ (liftT t)
  | .add a b => .add (liftT a) (liftT b)
  | .mul a b => .mul (liftT a) (liftT b)
  | .pow2 t => .pow2 (liftT t)

lemma liftE (e v t) : evalTerm (extendEnv e v) (liftT t) = evalTerm e t := by
  induction t <;> simp_all [liftT, evalTerm, extendEnv]

def substO (p : ArithForm) : ArithForm → ArithForm
  | .oracle t => .ex (.and (.eq (.var 0) (liftT t)) p)
  | .eq a b => .eq a b
  | .and a b => .and (substO p a) (substO p b)
  | .or a b => .or (substO p a) (substO p b)
  | .neg a => .neg (substO p a)
  | .ex a => .ex (substO p a)

lemma tr (x y z : Cantor) (h : ArithLe x y) (k : ArithLe y z) : ArithLe x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  have H (p e) : evalForm y e p ↔ evalForm z e (substO b p) := by
    induction p generalizing e with
    | oracle t =>
      simp only [substO, evalForm, evalTerm, liftE, ← hb]
      change _ ↔ ∃ v, v = evalTerm e t ∧ _
      simp
    | _ => simp_all only [substO, evalForm]
  exact ⟨_, fun n e => (ha n e).trans (H a _)⟩

lemma leftJ (x y) : ArithLe x (arithJoin x y) := by
  refine ⟨.oracle (.add (.var 0) (.var 0)), fun n e => ?_⟩
  change _ ↔ arithJoin x y (n+n) = true
  simp [arithJoin, show (n+n)%2 = 0 by omega, show (n+n)/2 = n by omega]

lemma rightJ (x y) : ArithLe y (arithJoin x y) := by
  refine ⟨.oracle (.succ (.add (.var 0) (.var 0))), fun n e => ?_⟩
  change _ ↔ arithJoin x y (n+n+1) = true
  simp [arithJoin, show (n+n+1)%2 ≠ 0 by omega, show (n+n+1)/2 = n by omega]

lemma lub (x y z) (hx : ArithLe x z) (hy : ArithLe y z) : ArithLe (arithJoin x y) z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let d : ArithTerm := .add (.var 0) (.var 0)
  refine ⟨.ex (.or (.and (.eq (.var 1) d) a) (.and (.eq (.var 1) (.succ d)) b)), fun n e => ?_⟩
  simp only [evalForm, ← ha, ← hb]
  change _ ↔ ∃ k, (n = k+k ∧ x k = true) ∨ (n = k+k+1 ∧ y k = true)
  unfold arithJoin
  constructor
  · intro h
    use n/2
    split at h
    · exact .inl ⟨by omega,h⟩
    · exact .inr ⟨by omega,h⟩
  · rintro ⟨k,⟨rfl,h⟩|⟨rfl,h⟩⟩
    · rwa [if_pos (by omega), show (k+k)/2 = k by omega]
    · rwa [if_neg (by omega), show (k+k+1)/2 = k by omega]

lemma plen (x n) : (prefixOf x n).length = n := by
  induction n <;> simp_all [prefixOf]

lemma pget (x n i) (h : i < (prefixOf x n).length) : (prefixOf x n)[i] = x i := by
  induction n with
  | zero => simp [prefixOf] at h
  | succ n ih =>
    simp only [prefixOf]
    by_cases hi : i < (prefixOf x n).length
    · rw [List.getElem_append_left hi, ih hi]
    · rw [List.getElem_append_right (by omega)]
      rw [plen] at hi h
      have : i = n := by omega
      subst i
      simp [plen]

lemma down (T : PerfectTree) (a b : List Bool) (h : T.mem (a ++ b) = true) :
    T.mem a = true := by
  induction b using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton b v ih =>
    rw [← List.append_assoc] at h
    exact ih (T.prefix_closed _ _ h)

lemma diag (T : PerfectTree) (g : Nat → Cantor) :
    ∃ x, IsBranch T x ∧ ∀ n, x ≠ g n := by
  let N := {s : List Bool // T.mem s = true}
  have step (n : Nat) (s : N) : ∃ t : N, s.val <+: t.val ∧ s.val.length < t.val.length ∧
      ∃ i, ∃ h : i < t.val.length, t.val[i] ≠ g n i := by
    obtain ⟨u,hf,ht⟩ := T.perfect _ s.property
    let a := s.val ++ u
    let b := !(g n a.length)
    have hb : T.mem (a ++ [b]) = true := by
      cases b
      · exact hf
      · exact ht
    refine ⟨⟨a ++ [b],hb⟩,(List.prefix_append _ u).trans (List.prefix_append _ _),
      by simp [a], a.length, by simp, ?_⟩
    change (a ++ [b])[a.length]'(by simp) ≠ _
    simp [b]
  choose nextN hn using step
  let nodes : Nat → N := Nat.rec ⟨[],T.nonempty⟩ nextN
  let s (n : Nat) := (nodes n).val
  have inc (n) : s n <+: s (n+1) := (hn n (nodes n)).1
  have monoS {i j : Nat} (h : i ≤ j) : s i <+: s j := by
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (inc _)
  have len (n) : n ≤ (s n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hn n (nodes n)).2.1)
  let x : Cantor := fun i => (s (i+1))[i]'(len (i+1))
  have agree (j i) (hi : i < (s j).length) : (s j)[i] = x i := by
    rcases le_total j (i+1) with h|h
    · exact (monoS h).getElem hi
    · exact ((monoS h).getElem (show i < (s (i+1)).length from len _)).symm
  refine ⟨x, fun n => ?_, fun n he => ?_⟩
  · have eq : prefixOf x n = (s n).take n := by
      apply List.ext_getElem
      · simp [plen, Nat.min_eq_left (len n)]
      · intro i hi _
        rw [pget, List.getElem_take, agree]
    rw [eq]
    apply down T _ ((s n).drop n)
    rw [List.take_append_drop]
    exact (nodes n).property
  · obtain ⟨i,hi,ne⟩ := (hn n (nodes n)).2.2
    exact ne ((agree (n+1) i hi).trans (congrFun he i))

lemma escape (T : PerfectTree) (c : Cantor) : ∃ x, IsBranch T x ∧ ¬ ArithLe x c := by
  classical
  let : Nonempty ArithForm := ⟨.oracle .zero⟩
  obtain ⟨p,hp⟩ := exists_surjective_nat ArithForm
  obtain ⟨x,hx,ne⟩ := diag T (fun i n => decide (evalForm c (extendEnv (fun _ => 0) n) (p i)))
  refine ⟨x,hx,?_⟩
  rintro ⟨a,ha⟩
  obtain ⟨i,rfl⟩ := hp a
  apply ne i
  funext n
  simp [← ha]

lemma fixed (c x) (h : IsBranch (codingTree c) x) (k : Nat) : x (k+k) = c k := by
  have H : codingTreeMem c (prefixOf x (k+k+1)) = true := h _
  unfold codingTreeMem at H
  rw [List.all_eq_true] at H
  let i : Fin (prefixOf x (k+k+1)).length := ⟨k+k, by simp [plen]⟩
  have hi := H i (List.mem_finRange i)
  simpa [i, List.get_eq_getElem, pget, show (k+k)%2 = 0 by omega,
    show (k+k)/2 = k by omega] using hi

lemma base (c x) (h : IsBranch (codingTree c) x) : ArithLe c x := by
  refine ⟨.oracle (.add (.var 0) (.var 0)), fun n e => ?_⟩
  change _ ↔ x (n+n) = true
  rw [fixed c x h]

lemma decBit (m i : Nat) : (decodeBinAux m)[i]? =
    if 1 < m / 2^i then some (m / 2^i % 2 == 1) else none := by
  induction i generalizing m with
  | zero =>
    rw [decodeBinAux]
    split <;> simp_all [Nat.not_lt_of_ge, Nat.lt_of_not_ge]
  | succ i ih =>
    rw [decodeBinAux]
    split
    · rename_i h
      have hh := Nat.div_le_self m (2^(i+1))
      rw [if_neg (by omega)]
      rfl
    · rw [List.getElem?_cons_succ, ih, Nat.div_div_eq_div_mul, pow_succ']

lemma codeIff (c n) : codeTree (codingTree c) n = true ↔
    ∀ k : Nat, 1 < (n+1) / 2^(k+k) →
      ((n+1) / 2^(k+k) % 2 == 1) = c k := by
  change codingTreeMem c (decodeBinAux (n+1)) = true ↔ _
  unfold codingTreeMem
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    have H := decBit (n+1) (k+k)
    rw [if_pos hk, List.getElem?_eq_some_iff] at H
    obtain ⟨hi,he⟩ := H
    have hh := h ⟨k+k,hi⟩ (List.mem_finRange _)
    simpa [List.get_eq_getElem, he, show (k+k)%2 = 0 by omega,
      show (k+k)/2 = k by omega] using hh
  · rintro h ⟨i,hi⟩ _
    dsimp only
    split
    · rename_i he
      obtain ⟨k,rfl⟩ : ∃ k, i = k+k := ⟨i/2, by omega⟩
      have H := decBit (n+1) (k+k)
      rw [List.getElem?_eq_getElem hi] at H
      split at H
      · rename_i hk
        simp [List.get_eq_getElem, Option.some.inj H, h k hk, show (k+k)/2 = k by omega]
      · contradiction
    · rfl

def less (a b : ArithTerm) : ArithForm :=
  .ex (.eq (.add (liftT a) (.succ (.var 0))) (liftT b))

lemma lessE (x e a b) : evalForm x e (less a b) ↔ evalTerm e a < evalTerm e b := by
  simp only [less, evalForm, evalTerm, liftE]
  change (∃ v : Nat, evalTerm e a + (v+1) = evalTerm e b) ↔ _
  exact ⟨by rintro ⟨v,h⟩; omega, fun _ => ⟨evalTerm e b - evalTerm e a - 1, by omega⟩⟩

def oddF : ArithForm := .ex (.eq (.var 1) (.succ (.add (.var 0) (.var 0))))

lemma oddE (x e) : evalForm x e oddF ↔ e 0 % 2 = 1 := by
  change (∃ v : Nat, e 0 = v+v+1) ↔ _
  exact ⟨by rintro ⟨v,h⟩; omega, fun _ => ⟨e 0 / 2, by omega⟩⟩

def matchF : ArithForm :=
  .or (.and oddF (.oracle (.var 1))) (.and (.neg oddF) (.neg (.oracle (.var 1))))

lemma matchE (x e) : evalForm x e matchF ↔ (e 0 % 2 == 1) = x (e 1) := by
  rw [Bool.eq_iff_iff]
  simp only [matchF, evalForm, oddE, evalTerm, beq_iff_eq]
  tauto

lemma coded (c) : ArithLe (codeTree (codingTree c)) c := by
  let d : ArithTerm := .pow2 (.add (.var 1) (.var 1))
  let m : ArithTerm := .succ (.var 2)
  let q : ArithTerm := .var 0
  refine ⟨.neg (.ex (.ex (.and (.neg (less m (.mul q d)))
    (.and (less m (.mul (.succ q) d)) (.and (less (.succ .zero) q) (.neg matchF)))))),
    fun n e => ?_⟩
  rw [codeIff]
  simp only [evalForm, lessE, matchE, m, d, q, evalTerm, extendEnv]
  constructor
  · rintro h ⟨k,v,lo,hi,hv,ne⟩
    have eq := Nat.div_eq_of_lt_le (le_of_not_gt lo) hi
    apply ne
    simpa only [eq] using h k (by rwa [eq])
  · intro h k hk
    by_contra ne
    refine h ⟨k, (n+1)/2^(k+k), not_lt_of_ge (Nat.div_mul_le_self _ _), ?_, hk, ne⟩
    rw [Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add (by positivity)

lemma pointed (c) : IsArithPointed (codingTree c) :=
  fun x hx => tr _ _ _ (coded c) (base c x hx)

lemma strictA (c) : ∃ y, ArithLe c y ∧ ¬ ArithLe y c := by
  obtain ⟨x,hx,hn⟩ := escape (codingTree c) c
  exact ⟨x,base c x hx,hn⟩

lemma shiftE (x) : ArithEquiv (cantorShift x) x := by
  refine ⟨⟨.oracle (.succ (.var 0)),fun _ _ => Iff.rfl⟩,?_⟩
  let a : ArithForm := .eq (.var 0) .zero
  let b : ArithForm := .ex (.and (.eq (.var 1) (.succ (.var 0))) (.oracle (.var 0)))
  have hb (n e) : evalForm (cantorShift x) (extendEnv e n) b ↔
      ∃ k, n = k+1 ∧ x (k+1) = true := Iff.rfl
  by_cases h : x 0 = true
  · refine ⟨.or a b, fun n e => ?_⟩
    rw [evalForm, hb]
    change _ ↔ n = 0 ∨ _
    cases n <;> simp [h]
  · refine ⟨b, fun n e => ?_⟩
    rw [hb]
    cases n <;> simp [h]

lemma shiftInv : IsArithInvariant cantorShift := by
  have H (x y) (h : ArithLe x y) : ArithLe (cantorShift x) (cantorShift y) :=
    tr _ _ _ (shiftE x).1 (tr _ _ _ h (shiftE y).2)
  exact fun x y h => ⟨H x y h.1,H y x h.2⟩

lemma shiftD : HasArithPointedDichotomy cantorShift := by
  refine ⟨_,pointed arithZero,.inr ?_⟩
  intro x y hx hy he
  funext i
  cases i with
  | zero => exact (fixed _ _ hx 0).trans (fixed _ _ hy 0).symm
  | succ i => exact congrFun he i

lemma different : arithZero ≠ arithOne := fun h => Bool.false_ne_true (congrFun h 0)

lemma zeroB : IsBranch (codingTree arithZero) arithZero := by
  intro n
  change codingTreeMem arithZero (prefixOf arithZero n) = true
  unfold codingTreeMem
  rw [List.all_eq_true]
  intro i _
  simp [List.get_eq_getElem, pget, arithZero]

lemma noConst (f : Cantor → Cantor) (h : ∀ x, ArithLe x (f x)) (T : PerfectTree) :
    ¬ ∀ x y, IsBranch T x → IsBranch T y → f x = f y := by
  intro eq
  obtain ⟨x,hx,_⟩ := escape T arithZero
  obtain ⟨y,hy,ne⟩ := escape T (f x)
  apply ne
  rw [eq x y hx hy]
  exact h y

end OMA.Aux_mo_501698

open OMA.S_mo_501698 OMA.Aux_mo_501698

theorem OMA.solution : type_of% @OMA.S_mo_501698.main := by
  classical
  refine ⟨⟨reflA,tr,fun _ _ h => h.symm,fun x y => ⟨leftJ x y,rightJ x y,lub x y⟩,strictA⟩,
    ⟨diag,escape,fun c => ⟨pointed c,base c⟩,?_⟩,
    ⟨?_,fun _ _ h inj x y hx hy ne eq => ne (inj x y hx hy (h x y eq))⟩,
    ⟨shiftInv,shiftE,?_,?_,shiftD⟩,?_⟩
  · intro f c h
    refine ⟨_,pointed c,?_⟩
    exact h.imp (fun hc x y hx hy => hc x y (base c x hx) (base c y hy))
      (fun hi x y hx hy => hi x y (base c x hx) (base c y hy))
  · intro f h
    refine ⟨noConst f h,?_⟩
    rintro ⟨T,ht,hd⟩
    exact ⟨T,ht,hd.resolve_left (noConst f h T)⟩
  · exact fun h => different (h arithZero arithOne)
  · intro h
    have eq := h arithZero (fun n => n == 0) (by funext n; simp [cantorShift, arithZero])
    exact Bool.false_ne_true (congrFun eq 0)
  · let f : Cantor → Cantor := fun x => if ArithLe x arithZero then arithZero else arithOne
    have hi (x) (h : ¬ ArithLe x arithZero) : f x = arithOne := if_neg h
    refine ⟨f,fun x => ⟨fun h => if_pos h,hi x⟩,?_,?_,?_,?_⟩
    · intro x y he
      have iffA : ArithLe x arithZero ↔ ArithLe y arithZero :=
        ⟨tr _ _ _ he.2,tr _ _ _ he.1⟩
      have eq : f x = f y := by simp only [f,iffA]
      rw [eq]
      exact ⟨reflA _,reflA _⟩
    · intro h
      obtain ⟨x,hx,ne⟩ := escape (codingTree arithZero) arithZero
      have eq := h _ _ zeroB hx
      rw [hi x ne, show f arithZero = arithZero from if_pos (reflA _)] at eq
      exact different eq
    · intro T inj
      obtain ⟨x,hx,_⟩ := escape T arithZero
      obtain ⟨y,hy,ny⟩ := diag T (fun _ => x)
      obtain ⟨z,hz,nz⟩ := diag T (fun n => if n = 0 then x else y)
      have zx : z ≠ x := nz 0
      have zy : z ≠ y := nz 1
      have a : f y ≠ f x := fun e => ny 0 (inj _ _ hy hx e)
      have b : f z ≠ f x := fun e => zx (inj _ _ hz hx e)
      have d : f z ≠ f y := fun e => zy (inj _ _ hz hy e)
      unfold f at a b d
      split_ifs at a b d <;> contradiction
    · obtain ⟨c,_,nc⟩ := strictA arithZero
      refine ⟨_,pointed c,.inl ?_⟩
      intro x y hx hy
      rw [hi x (fun h => nc (tr _ _ _ (base c x hx) h)),
        hi y (fun h => nc (tr _ _ _ (base c y hy) h))]
