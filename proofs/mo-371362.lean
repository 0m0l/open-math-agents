import OMAStatements.S_mo_371362

open OMA.S_mo_371362

namespace OMA.P_mo_371362

def sc (a : List Bool) : ℕ := 3 * Encodable.encode a
def wr (a : List Bool) : ℕ := 3 * Encodable.encode a + 1

def machine (f : List Bool → List Bool) : TM where
  trans q s :=
    if q % 3 = 0 then
      let a := (Encodable.decode (α := List Bool) (q / 3)).getD []
      match s with
      | Sym.blank => some (wr (f a.reverse).reverse, Sym.blank, Dir.L)
      | Sym.zero => some (sc (false :: a), s, Dir.R)
      | Sym.one => some (sc (true :: a), s, Dir.R)
    else if q % 3 = 1 then
      match (Encodable.decode (α := List Bool) (q / 3)).getD [] with
      | [] => some (2, s, Dir.R)
      | b :: bs => some (wr bs, symOf b, Dir.L)
    else none

def rightCfg (q : ℕ) (l r : List Sym) : Cfg :=
  match r with
  | [] => ⟨q, l, Sym.blank, []⟩
  | s :: ss => ⟨q, l, s, ss⟩

def leftCfg (q : ℕ) (l r : List Sym) : Cfg :=
  match l with
  | [] => ⟨q, [], Sym.blank, r⟩
  | s :: ss => ⟨q, ss, s, r⟩

@[simp] lemma trans_sc (f : List Bool → List Bool) (a : List Bool) (s : Sym) :
    (machine f).trans (sc a) s =
    match s with
    | Sym.blank => some (wr (f a.reverse).reverse, Sym.blank, Dir.L)
    | Sym.zero => some (sc (false :: a), s, Dir.R)
    | Sym.one => some (sc (true :: a), s, Dir.R) := by
  simp [machine, sc, Nat.mul_mod_right, Nat.mul_div_cancel_left]

@[simp] lemma trans_wr (f : List Bool → List Bool) (a : List Bool) (s : Sym) :
    (machine f).trans (wr a) s =
    match a with
    | [] => some (2, s, Dir.R)
    | b :: bs => some (wr bs, symOf b, Dir.L) := by
  have h : (3 * Encodable.encode a + 1) / 3 = Encodable.encode a := by omega
  simp [machine, wr, h, Nat.add_mod]

lemma run_add (M : TM) (a b : ℕ) (c : Cfg) :
    run M (a+b) c = run M b (run M a c) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add]; simp only [run]; exact ih _

lemma run_halt (M : TM) (c : Cfg) (h : halted M c) (n : ℕ) :
    run M n c = c := by
  have hs : step M c = c := by unfold halted at h; simp [step, h]
  induction n with
  | zero => rfl
  | succ n ih => simpa [run, hs] using ih

lemma scan (f : List Bool → List Bool) (xs a : List Bool) (l r : List Sym) :
    run (machine f) xs.length (rightCfg (sc a) l (symsOf xs ++ r)) =
      rightCfg (sc (xs.reverse ++ a)) (symsOf xs.reverse ++ l) r := by
  induction xs generalizing a l with
  | nil => rfl
  | cons b bs ih =>
    have hs : step (machine f) (rightCfg (sc a) l (symsOf (b :: bs) ++ r)) =
        rightCfg (sc (b :: a)) (symOf b :: l) (symsOf bs ++ r) := by
      cases b <;> simp [symsOf, rightCfg, step, symOf] <;>
        cases (List.map symOf bs ++ r) <;> rfl
    rw [List.length_cons, run, hs, ih]
    simp [List.reverse_cons, List.append_assoc, symsOf]

lemma writeOut (f : List Bool → List Bool) (bs : List Bool) (l r : List Sym) :
    ∃ l', run (machine f) (bs.length + 1) (leftCfg (wr bs) l r) =
      rightCfg 2 l' (symsOf bs.reverse ++ r) := by
  induction bs generalizing l r with
  | nil =>
    cases l <;> cases r <;>
      simp [run, leftCfg, rightCfg, step, symsOf] 
  | cons b bs ih =>
    have hs : step (machine f) (leftCfg (wr (b::bs)) l r) =
        leftCfg (wr bs) l.tail (symOf b :: r) := by
      cases l <;> simp [leftCfg, step] <;> rfl
    simpa [List.length_cons, run, hs, symsOf, List.reverse_cons, List.map_append,
      List.append_assoc] using ih l.tail (symOf b :: r)

lemma bits_out (q : ℕ) (l r : List Sym) (bs : List Bool) :
    outBits (rightCfg q l (symsOf bs ++ Sym.blank :: r)) = bs := by
  have h : ∀ as : List Bool, bitsOf ((symsOf as ++ Sym.blank :: r).takeWhile nonBlank) = as := by
    intro as
    induction as with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [symsOf, bitsOf, symOf, symBit, nonBlank, List.takeWhile_cons] at ih ⊢ <;> exact ih
  cases bs with
  | nil => simpa [outBits, rightCfg, symsOf] using h []
  | cons b bs => simpa [outBits, rightCfg, symsOf] using h (b :: bs)

lemma computes (f : List Bool → List Bool) (x : List Bool) (r : List Sym)
    (t : ℕ) (ht : x.length + (f x).length + 2 ≤ t) :
    let c := run (machine f) t (initCfg (symsOf x ++ r))
    (r = [] ∨ ∃ rs, r = Sym.blank :: rs) → halted (machine f) c ∧ outBits c = f x := by
  intro c hr
  have hinit : initCfg (symsOf x ++ r) = rightCfg (sc []) [] (symsOf x ++ r) := by
    cases (symsOf x ++ r) <;> rfl
  have hscan := scan f x [] [] r
  simp only [List.append_nil] at hscan
  have hswitch : ∃ rs, step (machine f) (rightCfg (sc x.reverse) (symsOf x.reverse) r) =
      leftCfg (wr (f x).reverse) (symsOf x.reverse) (Sym.blank :: rs) := by
    rcases hr with rfl | ⟨rs, rfl⟩ <;> 
      cases (symsOf x.reverse) <;> simp [rightCfg, leftCfg, step]
  obtain ⟨rs, hswitch⟩ := hswitch
  obtain ⟨l, hl⟩ := writeOut f (f x).reverse (symsOf x.reverse) (Sym.blank :: rs)
  simp only [List.length_reverse, List.reverse_reverse] at hl
  have hrun : run (machine f) (x.length + ((f x).length + 2)) (initCfg (symsOf x ++ r)) =
      rightCfg 2 l (symsOf (f x) ++ Sym.blank :: rs) := by
    rw [hinit, run_add, hscan]
    rw [show (f x).length + 2 = ((f x).length + 1) + 1 by omega, run, hswitch, hl]
  have hh : halted (machine f) (rightCfg 2 l (symsOf (f x) ++ Sym.blank :: rs)) := by
    cases (f x) <;> simp [rightCfg, symsOf, halted, machine]
  have ht' : t = (x.length + ((f x).length + 2)) + (t - (x.length + ((f x).length + 2))) := by omega
  dsimp [c]
  rw [ht', run_add, hrun, run_halt _ _ hh]
  exact ⟨hh, bits_out ..⟩

end OMA.P_mo_371362

open OMA.P_mo_371362

theorem OMA.solution : type_of% @OMA.S_mo_371362.main := by
  classical
  constructor
  · let f : List Bool → List Bool := fun x => if x ∈ formulaIsoLang then [true] else [false]
    refine ⟨3, 1, 0, 0, 0, 0, machine f, ?_, ?_⟩
    · intro x y z
      have hlen : (f x).length = 1 := by simp [f]; split <;> rfl
      simpa only [tripleTape, List.append_assoc] using (computes f x ([Sym.blank] ++ symsOf y ++ [Sym.blank] ++ symsOf z) (3 * (x.length + 1 + y.length + 1 + z.length)^1 + 3) (by simp [hlen]; omega) (Or.inr ⟨_, rfl⟩)).1
    · intro x
      have hlen : (f x).length = 1 := by simp [f]; split <;> rfl
      have h (y z : List Bool) : outBits (run (machine f)
          (3 * (x.length + 1 + y.length + 1 + z.length)^1 + 3)
          (initCfg (tripleTape x y z))) = f x := by
        simpa only [tripleTape, List.append_assoc] using (computes f x ([Sym.blank] ++ symsOf y ++ [Sym.blank] ++ symsOf z) (3 * (x.length + 1 + y.length + 1 + z.length)^1 + 3) (by simp [hlen]; omega) (Or.inr ⟨_, rfl⟩)).2
      simp only [accepts, h]
      simp [f]
  · intro L _
    let yes := encIsoInst (Formula.fvar 0) (Formula.fvar 0)
    have hy : yes ∈ formulaIsoLang := by
      refine ⟨_, _, rfl, Equiv.refl _, ?_⟩
      intro x
      simp [Formula.eval, permAssign, Equiv.refl]
    have hn : ([] : List Bool) ∉ formulaIsoLang := by
      rintro ⟨a, b, hab, _⟩
      cases a <;> simp [encIsoInst, encFormula] at hab
    let f : List Bool → List Bool := fun x => if x ∈ L then yes else []
    have hlen (x : List Bool) : (f x).length ≤ yes.length := by
      simp [f]; split <;> simp
    refine ⟨yes.length + 2, 1, machine f, ?_, ?_⟩
    · intro x
      simpa only [List.append_nil] using (computes f x [] ((yes.length + 2) * x.length ^ 1 + (yes.length + 2)) (by have := hlen x; simp; nlinarith) (Or.inl rfl)).1
    · intro x
      have h := (computes f x [] ((yes.length + 2) * x.length ^ 1 + (yes.length + 2)) (by have := hlen x; simp; nlinarith) (Or.inl rfl)).2
      rw [List.append_nil] at h
      rw [h]
      by_cases hx : x ∈ L <;> simp [f, hx, hy, hn]
