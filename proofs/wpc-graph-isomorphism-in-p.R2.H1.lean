import OMAReductions.R_wpc_graph_isomorphism_in_p_R2

-- Credit: @dywsy21
/-!
## A Boolean stack transducer for the replicated complement matrix

We use finite stack programs, with polynomial costs for bounded iteration.
The compiler and closure lemmas below are specialized to Bool from our
H-factor constructions in PRs 268758 and 269105.
The time parameter in a register context can be any size measure.

The input promises square matrices. After stripping the length fields,
their dimensions can be recovered by bounded search on the word lengths.
For each output position we compute the side, copy and within-copy index
in the order of the given equivalences. Word access is implemented by
bounded stack operations. Only the final header needs binary arithmetic.
-/

namespace GIWords
open Turing

abbrev W := List Bool
abbrev Mem := ℕ → W
abbrev put (s : Mem) (i : ℕ) (w : W) : Mem := Function.update s i w

/-- A structured program on word stacks. A push may read a stack top. -/
inductive Cmd where
  | skip
  | pop (i : ℕ)
  | push (i j : ℕ) (f : Option Bool → Bool)
  | seq (a b : Cmd)
  | test (i : ℕ) (p : Option Bool → Bool) (a b : Cmd)
  | loop (i : ℕ) (p : Option Bool → Bool) (body : Cmd)

/-- Big-step semantics with an upper bound on execution time. -/
inductive Run : Cmd → Mem → Mem → ℕ → Prop where
  | skip {s} : Run .skip s s 1
  | pop {s : Mem} {i} : Run (.pop i) s (put s i (s i).tail) 1
  | push {s : Mem} {i j} {f : Option Bool → Bool} :
      Run (.push i j f) s (put s i (f (s j).head? :: s i)) 1
  | seq {s t u a b n m} : Run a s t n → Run b t u m → Run (.seq a b) s u (n + m)
  | yes {i} {p : Option Bool → Bool} {a b} {s t : Mem} {n} :
      p (s i).head? = true → Run a s t n → Run (.test i p a b) s t (n + 1)
  | no {i} {p : Option Bool → Bool} {a b} {s t : Mem} {n} :
      p (s i).head? = false → Run b s t n → Run (.test i p a b) s t (n + 1)
  | stop {i} {p : Option Bool → Bool} {a} {s : Mem} :
      p (s i).head? = false → Run (.loop i p a) s s 1
  | more {i} {p : Option Bool → Bool} {a} {s t u : Mem} {n m} :
      p (s i).head? = true → Run a s t n → Run (.loop i p a) t u m →
        Run (.loop i p a) s u (n + 1 + m)
  | mono {a s t n m} : Run a s t n → n ≤ m → Run a s t m

abbrev single (w : W) : Mem := put (fun _ => []) 0 w

end GIWords

namespace GIWords
open Turing

namespace StackCompiler

/-- The pending commands at each program point, including the continuation.
    A loop reuses its own entry point at the end of the body. -/
def sites : Cmd → List Cmd → List (List Cmd)
  | .seq a b, k => (.seq a b :: k) :: (sites a (b :: k) ++ sites b k)
  | .test i p a b, k => (.test i p a b :: k) :: (sites a k ++ sites b k)
  | .loop i p a, k => (.loop i p a :: k) :: sites a (.loop i p a :: k)
  | c, k => [c :: k]

/-- The largest stack index in the program. -/
def width : Cmd → ℕ
  | .skip => 0
  | .pop i => i
  | .push i j _ => max i j
  | .seq a b => max (width a) (width b)
  | .test i _ a b => max i (max (width a) (width b))
  | .loop i _ a => max i (width a)

variable (r : Cmd)

def addresses : List (List Cmd) := [] :: sites r []

abbrev Label := {k // k ∈ addresses r}
abbrev Reg := Fin (width r + 1)
abbrev Instr := TM2.Stmt (fun _ : Reg r => Bool) (Label r) (Option Bool)
abbrev Config := TM2.Cfg (fun _ : Reg r => Bool) (Label r) (Option Bool)

def reg (i : ℕ) : Reg r := ⟨i % (width r + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
def storeAt (s : Mem) (i : Reg r) : W := s i.val

lemma reg_val {i : ℕ} (hi : i ≤ width r) : (reg r i).val = i :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)

lemma storeAt_reg (s : Mem) {i : ℕ} (hi : i ≤ width r) : storeAt r s (reg r i) = s i := by
  unfold storeAt
  rw [reg_val r hi]

lemma storeAt_put (s : Mem) {i : ℕ} (hi : i ≤ width r) (w : W) :
    Function.update (storeAt r s) (reg r i) w = storeAt r (put s i w) := by
  funext j
  simp only [Function.update_apply, Fin.ext_iff, reg_val r hi, storeAt, put]

/-- A strict step bound leaves one step for exiting the program. -/
def Within {A : Type} (f : A → Option A) (a b : A) (n : ℕ) : Prop :=
  ∃ j : ℕ, j < n ∧ (flip bind f)^[j] (some a) = some b

section Paths
variable {A : Type} {f : A → Option A} {a b c d : A} {n m : ℕ}

lemma Within.one (h : f a = some b) : Within f a b 2 := ⟨1, by decide, h⟩

lemma Within.mono (h : Within f a b n) (hn : n ≤ m) : Within f a b m := by
  obtain ⟨j,hj,e⟩ := h
  exact ⟨j, hj.trans_le hn, e⟩

lemma Within.before (h : f a = some b) (h₁ : Within f b c n) :
    Within f a c (n+1) := by
  obtain ⟨j,hj,e⟩ := h₁
  refine ⟨j+1, Nat.succ_lt_succ hj, ?_⟩
  rw [Function.iterate_succ_apply, show flip bind f (some a) = some b from h, e]

lemma Within.two (h : f a = some b) (h₁ : Within f b c n) (h₂ : Within f c d m) :
    Within f a d (n+m) := by
  obtain ⟨j,hj,ej⟩ := h₁
  obtain ⟨k,hk,ek⟩ := h₂
  refine ⟨k+j+1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, show flip bind f (some a) = some b from h,
    Function.iterate_add_apply, ej, ek]

end Paths

variable [DecidableEq Cmd]

def dest (k : List Cmd) : Label r :=
  if h : k ∈ addresses r then ⟨k,h⟩ else ⟨[], List.mem_cons_self⟩

lemma dest_val {k : List Cmd} (hk : k ∈ addresses r) : (dest r k).val = k := by
  simp [dest, hk]

def jump (k : List Cmd) : Instr r := .load (fun _ => none) (.goto fun _ => dest r k)

def code : List Cmd → Instr r
  | [] => .halt
  | .skip :: k => jump r k
  | .pop i :: k => .pop (reg r i) (fun _ _ => none) (jump r k)
  | .push i j f :: k => .peek (reg r j) (fun _ a => a) (.push (reg r i) f (jump r k))
  | .seq a b :: k => jump r (a :: b :: k)
  | .test i p a b :: k => .peek (reg r i) (fun _ x => x)
      (.branch p (jump r (a :: k)) (jump r (b :: k)))
  | .loop i p a :: k => .peek (reg r i) (fun _ x => x)
      (.branch p (jump r (a :: .loop i p a :: k)) (jump r k))

def program (l : Label r) : Instr r := code r l.val
def cfg (k : List Cmd) (s : Mem) : Config r := ⟨some (dest r k), none, storeAt r s⟩

lemma fetch {k : List Cmd} (hk : k ∈ addresses r) (s : Mem) :
    TM2.step (program r) (cfg r k s) = some (TM2.stepAux (code r k) none (storeAt r s)) := by
  change some (TM2.stepAux (code r (dest r k).val) none (storeAt r s)) = _
  rw [dest_val r hk]

/-- Every command costs one TM2 step except for sequence, where the extra
    dispatch step is paid for by the strict bounds of the two subprograms. -/
lemma simulate {a : Cmd} {s t : Mem} {n : ℕ} (h : Run a s t n)
    (hw : width a ≤ width r) (k : List Cmd) (hs : sites a k ⊆ addresses r) :
    Within (TM2.step (program r)) (cfg r (a :: k) s) (cfg r k t) (n+n) := by
  induction h generalizing k with
  | skip =>
    apply Within.one
    rw [fetch r (hs List.mem_cons_self)]
    rfl
  | @pop s i =>
    change i ≤ width r at hw
    apply Within.one
    rw [fetch r (hs List.mem_cons_self)]
    change some (⟨some (dest r k), none, Function.update (storeAt r s) (reg r i)
      (storeAt r s (reg r i)).tail⟩ : Config r) = _
    rw [storeAt_reg r s hw, storeAt_put r s hw]
    rfl
  | @push s i j f =>
    simp only [width, max_le_iff] at hw
    apply Within.one
    rw [fetch r (hs List.mem_cons_self)]
    change some (⟨some (dest r k), none, Function.update (storeAt r s) (reg r i)
      (f (storeAt r s (reg r j)).head? :: storeAt r s (reg r i))⟩ : Config r) = _
    rw [storeAt_reg r s hw.1, storeAt_reg r s hw.2, storeAt_put r s hw.1]
    rfl
  | @seq s t u a b n m _ _ ih₁ ih₂ =>
    simp only [width, max_le_iff] at hw
    simp only [sites, List.cons_subset, List.append_subset] at hs
    have h₁ := ih₁ hw.1 (b :: k) hs.2.1
    have h₂ := ih₂ hw.2 k hs.2.2
    refine (Within.two ?_ h₁ h₂).mono (by omega)
    rw [fetch r hs.1]
    rfl
  | @yes i p a b s t n he _ ih =>
    simp only [width, max_le_iff] at hw
    simp only [sites, List.cons_subset, List.append_subset] at hs
    refine (Within.before ?_ (ih hw.2.1 k hs.2.1)).mono (by omega)
    rw [fetch r hs.1]
    simp only [code, TM2.stepAux, storeAt_reg r s hw.1, he, cond_true]
    rfl
  | @no i p a b s t n he _ ih =>
    simp only [width, max_le_iff] at hw
    simp only [sites, List.cons_subset, List.append_subset] at hs
    refine (Within.before ?_ (ih hw.2.2 k hs.2.2)).mono (by omega)
    rw [fetch r hs.1]
    simp only [code, TM2.stepAux, storeAt_reg r s hw.1, he, cond_false]
    rfl
  | @stop i p a s he =>
    simp only [width, max_le_iff] at hw
    apply Within.one
    rw [fetch r (hs List.mem_cons_self)]
    simp only [code, TM2.stepAux, storeAt_reg r s hw.1, he, cond_false]
    rfl
  | @more i p a s t u n m he _ _ ih₁ ih₂ =>
    have h₂ := ih₂ hw k hs
    simp only [width, max_le_iff] at hw
    simp only [sites, List.cons_subset] at hs
    have h₁ := ih₁ hw.2 (.loop i p a :: k) hs.2
    refine (Within.two ?_ h₁ h₂).mono (by omega)
    rw [fetch r hs.1]
    simp only [code, TM2.stepAux, storeAt_reg r s hw.1, he, cond_true]
    rfl
  | mono _ hn ih => exact (ih hw k hs).mono (Nat.add_le_add hn hn)

variable [Fintype (Label r)]

def machine : FinTM2 where
  K := Reg r
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Label r
  main := dest r [r]
  σ := Option Bool
  initialState := none
  m := program r

lemma stack_init (w : W) :
    (initList (machine r) w : Config r).stk = storeAt r (single w) := by
  refine funext (fun j : Reg r => ?_)
  by_cases hj : j = 0
  · subst j
    simp [initList, machine, storeAt, single, put]
    rfl
  · have hv : j.val ≠ 0 := fun e => hj (Fin.ext e)
    simp [initList, machine, storeAt, single, put, hj, hv]

lemma initial (w : W) :
    (initList (machine r) w : Config r) = cfg r [r] (single w) :=
  congrArg (fun s => (⟨some (dest r [r]), none, s⟩ : Config r)) (stack_init r w)

lemma final_step (w : W) :
    TM2.step (program r) (cfg r [] (single w)) = some (haltList (machine r) w) := by
  rw [fetch r (k := []) List.mem_cons_self]
  exact congrArg (fun s => some (⟨none, none, s⟩ : Config r)) (stack_init r w).symm

lemma outputs {w v : W} {n : ℕ} (h : Run r (single w) (single v) n) :
    Nonempty (TM2OutputsInTime (machine r) w (some v) (n+n)) := by
  obtain ⟨j,hj,he⟩ := simulate r h le_rfl [] (List.subset_cons_self _ _)
  refine ⟨{ steps := j+1, steps_le_m := hj, evals_in_steps := ?_ }⟩
  change (flip bind (TM2.step (program r)))^[j+1] (some (initList (machine r) w : Config r)) =
    some (haltList (machine r) v)
  rw [Function.iterate_succ_apply', initial, he]
  exact final_step r v

end StackCompiler

end GIWords

namespace GIWords
open Function

/-- No command can increase a particular stack's height by more than its cost. -/
lemma Run.height {a s t n} (h : Run a s t n) (k : ℕ) :
    (t k).length ≤ (s k).length + n := by
  induction h with
  | skip | stop => omega
  | @pop s i =>
    by_cases hk : k = i
    · subst k
      simp [put]
      omega
    · simp [put, update_of_ne hk]
  | @push s i j f =>
    by_cases hk : k = i
    · subst k
      simp [put]
    · simp [put, update_of_ne hk]
  | seq | yes | no | more | mono => omega

def clear (i : ℕ) : Cmd := .loop i Option.isSome (.pop i)

def pour (i j : ℕ) (f : Bool → Bool := id) : Cmd :=
  .loop i Option.isSome (.seq (.push j i (fun a => f (a.getD false))) (.pop i))

def splitTo (i j k : ℕ) : Cmd :=
  .loop i Option.isSome (.seq (.push j i (fun a => a.getD false))
    (.seq (.push k i (fun a => a.getD false)) (.pop i)))

lemma run_clear (s : Mem) (i : ℕ) : Run (clear i) s (put s i []) (2 * (s i).length + 1) := by
  generalize he : s i = x
  induction x generalizing s with
  | nil =>
    rw [show put s i [] = s by rw [← he]; exact update_eq_self i s]
    exact .stop (by simp [he])
  | cons c l ih =>
    have h : Run (.pop i) s (put s i l) 1 := by
      simpa [he] using (Run.pop (s := s) (i := i))
    have h' := ih (put s i l) (by simp [put])
    rw [show put (put s i l) i [] = put s i [] from update_idem _ _ _] at h'
    exact (Run.more (by simp [he]) h h').mono (by simp; omega)

lemma run_pour (s : Mem) {i j : ℕ} (hij : i ≠ j) (f : Bool → Bool := id) :
    Run (pour i j f) s (put (put s j ((List.map f (s i)).reverse ++ s j)) i [])
      (3 * (s i).length + 1) := by
  generalize he : s i = x
  induction x generalizing s with
  | nil =>
    simpa [pour, put, show update s i [] = s by rw [← he]; exact update_eq_self i s] using (Run.stop (i := i) (s := s) (p := Option.isSome)
      (a := Cmd.seq (.push j i (fun a => f (a.getD false))) (.pop i)) (by simp [he]))
  | cons c l ih =>
    let t := put s j (f c :: s j)
    have h₁ : Run (.push j i (fun a => f (a.getD false))) s t 1 := by
      simpa [he, t] using (Run.push (s := s) (i := j) (j := i)
        (f := fun a => f (a.getD false)))
    have h₂ : Run (.pop i) t (put t i l) 1 := by
      simpa [t, put, update_of_ne hij, he] using (Run.pop (s := t) (i := i))
    have h₃ := ih (put t i l) (by simp [put])
    have h₄ := Run.more (by simp [he]) (h₁.seq h₂) h₃
    simpa [pour, put, t, update_of_ne hij.symm, update_comm hij,
      Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h₄

lemma run_split (s : Mem) {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Run (splitTo i j k) s
      (put (put (put s j ((s i).reverse ++ s j)) k ((s i).reverse ++ s k)) i [])
      (4 * (s i).length + 1) := by
  generalize he : s i = x
  induction x generalizing s with
  | nil =>
    simpa [splitTo, put, show update s i [] = s by rw [← he]; exact update_eq_self i s] using (Run.stop (i := i) (s := s) (p := Option.isSome)
      (a := Cmd.seq (.push j i (fun a => a.getD false))
        (.seq (.push k i (fun a => a.getD false)) (.pop i))) (by simp [he]))
  | cons c l ih =>
    let t := put s j (c :: s j)
    let u := put t k (c :: s k)
    have h₁ : Run (.push j i (fun a => a.getD false)) s t 1 := by
      simpa [he, t] using (Run.push (s := s) (i := j) (j := i)
        (f := fun a => a.getD false))
    have h₂ : Run (.push k i (fun a => a.getD false)) t u 1 := by
      simpa [u, t, put, update_of_ne hij, update_of_ne hjk.symm, he]
        using (Run.push (s := t) (i := k) (j := i) (f := fun a => a.getD false))
    have h₃ : Run (.pop i) u (put u i l) 1 := by
      simpa [u, t, put, update_of_ne hik, update_of_ne hij, he] using (Run.pop (s := u) (i := i))
    have h₄ := ih (put u i l) (by simp [put])
    have h₅ := Run.more (by simp [he]) (h₁.seq (h₂.seq h₃)) h₄
    simpa [splitTo, put, u, t, update_of_ne hij.symm, update_of_ne hik.symm, update_of_ne hjk,
      update_of_ne hjk.symm, update_comm hij, update_comm hik, update_comm hjk.symm,
      Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h₅

end GIWords

namespace GIWords
open Function Polynomial

/-- The index type records semantic inputs and any invariants on them.
Only the registers below depth are readable as variables. -/
structure Ctx (A : Type) where
  size : A → ℕ
  depth : ℕ
  regs : A → Mem

variable {A D E : Type} {c : Ctx A} {d : Ctx D} {e : Ctx E}

def Fits (c : Ctx A) (x : A) (s : Mem) := ∀ i, i < c.depth → s i = c.regs x i

def Fresh (s : Mem) (k : ℕ) := ∀ i, k ≤ i → s i = []

lemma Fits.put {x : A} {s : Mem} {k : ℕ} (h : Fits c x s) (hk : c.depth ≤ k) (w : W) :
    Fits c x (GIWords.put s k w) := by
  intro i hi
  rw [GIWords.put, update_of_ne (by omega : i ≠ k)]
  exact h i hi

lemma Fresh.put {s : Mem} {k : ℕ} (h : Fresh s k) (w : W) :
    Fresh (GIWords.put s k w) (k+1) := by
  intro i hi
  rw [GIWords.put, update_of_ne (by omega : i ≠ k)]
  exact h i (by omega)

/-- A projection from a larger register context, with no change to the size parameter. -/
structure Extends (c : Ctx A) (d : Ctx D) (π : D → A) : Prop where
  size : ∀ y, d.size y = c.size (π y)
  depth : c.depth ≤ d.depth
  regs : ∀ y i, i < c.depth → d.regs y i = c.regs (π y) i

lemma Extends.trans {π : D → A} {ρ : E → D} (h : Extends c d π) (g : Extends d e ρ) :
    Extends c e (fun z => π (ρ z)) :=
  ⟨fun z => (g.size z).trans (h.size _), h.depth.trans g.depth,
    fun z i hi => (g.regs z i (hi.trans_le h.depth)).trans (h.regs _ _ hi)⟩

lemma Extends.fits {π : D → A} (h : Extends c d π) {y s} (hs : Fits d y s) :
    Fits c (π y) s :=
  fun i hi => (hs i (hi.trans_le h.depth)).trans (h.regs y i hi)

/-- Polynomial-time computation into a fresh register. Everything else is restored.
The output address may be chosen after any number of other local variables. -/
def P (c : Ctx A) (f : A → W) : Prop :=
  ∀ k, c.depth ≤ k → ∃ (a : Cmd) (p : Polynomial ℕ),
    ∀ x s, Fits c x s → Fresh s k →
      Run a s (put s k (f x)) (p.eval (c.size x))

def Bdd (c : Ctx A) (n : A → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, n x ≤ p.eval (c.size x)

variable {f g : A → W} {m n : A → ℕ}

lemma P.pull {π : D → A} (h : P c f) (u : Extends c d π) : P d (fun y => f (π y)) := by
  intro k hk
  obtain ⟨a,p,hp⟩ := h k (u.depth.trans hk)
  exact ⟨a,p,fun y s hs ht => by rw [u.size]; exact hp _ s (u.fits hs) ht⟩

lemma P.congr (h : P c f) (he : ∀ x, f x = g x) : P c g := (funext he : f = g) ▸ h

lemma P.bound (h : P c f) : Bdd c (fun x => (f x).length) := by
  obtain ⟨a,p,hp⟩ := h c.depth le_rfl
  refine ⟨p, fun x => ?_⟩
  let s := fun i => if i < c.depth then c.regs x i else []
  have hf : Fits c x s := fun i hi => if_pos hi
  have he : Fresh s c.depth := fun i hi => if_neg (not_lt.mpr hi)
  simpa [put, he c.depth le_rfl] using (hp x s hf he).height c.depth

lemma P.read (i : ℕ) (hi : i < c.depth)
    (hb : Bdd c (fun x => (c.regs x i).length)) :
    P c (fun x => c.regs x i) := by
  obtain ⟨p,hp⟩ := hb
  intro k hk
  have hik : i ≠ k := by omega
  have hit : i ≠ k+1 := by omega
  have htk : k+1 ≠ k := by omega
  refine ⟨.seq (pour i (k+1)) (splitTo (k+1) i k), C 7 * p + C 2, fun x s hs ht => ?_⟩
  have hi' := hs i hi
  have hk' := ht k le_rfl
  have ht' := ht (k+1) (by omega)
  let t := put (put s (k+1) (s i).reverse) i []
  have h₁ : Run (pour i (k+1)) s t (3 * (s i).length + 1) := by
    simpa [t, ht'] using run_pour s hit
  have h₂ : Run (splitTo (k+1) i k) t (put s k (s i)) (4 * (s i).length + 1) := by
    have h := run_split t hit.symm htk hik
    have hti : t i = [] := by simp [t, put]
    have htt : t (k+1) = (s i).reverse := by simp [t, put, update_of_ne hit.symm]
    have htk' : t k = [] := by
      simp [t, put, update_of_ne hik.symm, hk']
    simp only [hti, htt, htk', List.reverse_reverse, List.append_nil, List.length_reverse] at h
    have hr : put (put (put t i (s i)) k (s i)) (k+1) [] = put s k (s i) := by
      funext j
      by_cases hj : j = k + 1
      · subst j
        simp [put, ht']
      by_cases hl : j = k
      · subst j
        simp [put]
      by_cases hm : j = i
      · subst j
        simp [put, update_of_ne hik, update_of_ne hit]
      simp [t, put, update_of_ne hj, update_of_ne hl, update_of_ne hm]
    rwa [hr] at h
  dsimp only
  rw [← hi']
  apply (h₁.seq h₂).mono
  simp only [eval_add, eval_mul, eval_C]
  rw [hi']
  have := hp x
  dsimp only at this
  omega

lemma P.nil : P c (fun _ => []) := by
  intro k hk
  refine ⟨.skip, 1, fun x s hs ht => ?_⟩
  rw [eval_one, show put s k [] = s by rw [← ht k le_rfl]; exact update_eq_self k s]
  exact .skip

lemma P.cons (h : P c f) (b : Bool) : P c (fun x => b :: f x) := by
  intro k hk
  obtain ⟨a,p,ha⟩ := h k hk
  refine ⟨.seq a (.push k k (fun _ => b)), p+1, fun x s hs ht => ?_⟩
  rw [eval_add, eval_one]
  simpa [put] using (ha x s hs ht).seq (Run.push (i := k) (j := k) (f := fun _ => b))

lemma P.const (w : W) : P c (fun _ => w) := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact ih.cons a

lemma P.tail (h : P c f) : P c (fun x => (f x).tail) := by
  intro k hk
  obtain ⟨a,p,ha⟩ := h k hk
  refine ⟨.seq a (.pop k), p+1, fun x s hs ht => ?_⟩
  rw [eval_add, eval_one]
  simpa [put] using (ha x s hs ht).seq (Run.pop (i := k))

end GIWords

namespace GIWords
open Function Polynomial

variable {A : Type} {c : Ctx A} {f g u : A → W}

lemma reset {s : Mem} {i : ℕ} (h : s i = []) : update s i [] = s := by
  rw [← h]
  exact update_eq_self i s

lemma P.revApp (hf : P c f) (hg : P c g) (r : Bool → Bool) :
    P c (fun x => ((f x).map r).reverse ++ g x) := by
  intro k hk
  obtain ⟨a,p,ha⟩ := hg k hk
  obtain ⟨b,q,hb⟩ := hf (k+1) (by omega)
  obtain ⟨z,hz⟩ := hf.bound
  refine ⟨.seq a (.seq b (pour (k+1) k r)), p + (q + (C 3 * z + 1)), fun x s hs ht => ?_⟩
  have h₁ := ha x s hs ht
  have h₂ := hb x (put s k (g x)) (hs.put hk _) (ht.put _)
  have hd : k+1 ≠ k := by omega
  have h₃ := run_pour (put (put s k (g x)) (k+1) (f x)) hd r
  simp only [put, update_self, update_of_ne hd.symm] at h₃
  rw [update_comm hd _ _ (update s k (g x)), update_idem, update_idem,
    reset (ht.put (((f x).map r).reverse ++ g x) (k+1) le_rfl)] at h₃
  exact (h₁.seq (h₂.seq h₃)).mono (by
    simp only [eval_add, eval_mul, eval_C, eval_one]
    have := hz x
    dsimp only at this
    omega)

lemma P.revMap (hf : P c f) (r : Bool → Bool) :
    P c (fun x => ((f x).map r).reverse) :=
  (hf.revApp P.nil r).congr fun _ => List.append_nil _

lemma P.reverse (hf : P c f) : P c (fun x => (f x).reverse) :=
  (hf.revMap id).congr fun x => by rw [List.map_id]

lemma P.append (hf : P c f) (hg : P c g) : P c (fun x => f x ++ g x) :=
  (hf.reverse.revApp hg id).congr fun x => by simp

lemma P.choose (hu : P c u) (r : Option Bool → Bool) (hf : P c f) (hg : P c g) :
    P c (fun x => if r (u x).head? then f x else g x) := by
  intro k hk
  obtain ⟨a,p,ha⟩ := hu k hk
  obtain ⟨b,q,hb⟩ := hf k hk
  obtain ⟨d,t,hd⟩ := hg k hk
  obtain ⟨z,hz⟩ := hu.bound
  refine ⟨.seq a (.test k r (.seq (clear k) b) (.seq (clear k) d)),
    p + (C 2*z + 1 + q + t + 1), fun x s hs ht => ?_⟩
  have h₁ := ha x s hs ht
  have h₂ := run_clear (put s k (u x)) k
  simp only [put, update_self, update_idem, reset (ht k le_rfl)] at h₂
  have hh : (put s k (u x)) k = u x := update_self ..
  have hlen := hz x
  dsimp only at hlen
  simp only [eval_add, eval_mul, eval_C, eval_one]
  cases he : r (u x).head? with
  | false =>
    rw [if_neg (by decide : ¬false = true)]
    exact (h₁.seq (.no (by rw [hh]; exact he) (h₂.seq (hd x s hs ht)))).mono (by omega)
  | true =>
    rw [if_pos rfl]
    exact (h₁.seq (.yes (by rw [hh]; exact he) (h₂.seq (hb x s hs ht)))).mono (by omega)

def trim (i : ℕ) (r : Bool → Bool) : Cmd :=
  .loop i (fun a => a.any r) (.pop i)

lemma run_trim (s : Mem) (i : ℕ) (r : Bool → Bool) :
    Run (trim i r) s (put s i ((s i).dropWhile r)) (2*(s i).length+1) := by
  generalize he : s i = x
  induction x generalizing s with
  | nil =>
    rw [List.dropWhile_nil, put, reset he]
    exact .stop (by simp [he])
  | cons c l ih =>
    cases h : r c with
    | false =>
      rw [List.dropWhile_cons_of_neg (by simp [h])]
      rw [show put s i (c::l) = s by rw [← he]; exact update_eq_self i s]
      exact (Run.stop (by simp [he, h])).mono (by omega)
    | true =>
      rw [List.dropWhile_cons_of_pos h]
      have h₁ : Run (.pop i) s (put s i l) 1 := by
        simpa [he] using (Run.pop (s := s) (i := i))
      have h₂ := ih (put s i l) (by simp [put])
      rw [put, put, update_idem] at h₂
      exact (Run.more (by simp [he, h]) h₁ h₂).mono (by simp; omega)

lemma P.dropWhile (hf : P c f) (r : Bool → Bool) :
    P c (fun x => (f x).dropWhile r) := by
  intro k hk
  obtain ⟨a,p,ha⟩ := hf k hk
  obtain ⟨z,hz⟩ := hf.bound
  refine ⟨.seq a (trim k r), p+(C 2*z+1), fun x s hs ht => ?_⟩
  have h := run_trim (put s k (f x)) k r
  simp only [put, update_self, update_idem] at h
  exact ((ha x s hs ht).seq h).mono (by
    simp only [eval_add, eval_mul, eval_C, eval_one]
    have := hz x
    dsimp only at this
    omega)

end GIWords

namespace GIWords
open Function Polynomial

def unary (n : ℕ) : W := List.replicate n false

@[simp] lemma unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

lemma unary_succ (n : ℕ) : unary (n+1) = false :: unary n := List.replicate_succ

def NumP {A : Type} (c : Ctx A) (n : A → ℕ) := P c (fun x => unary (n x))
def BitP {A : Type} (c : Ctx A) (b : A → Bool) := P c (fun x => [b x])

variable {A D : Type} {c : Ctx A} {d : Ctx D} {π : D → A}
    {n m : A → ℕ} {b : A → Bool} {f g : A → W}

lemma NumP.pull (h : NumP c n) (u : Extends c d π) : NumP d (fun y => n (π y)) :=
  P.pull (f := fun x => unary (n x)) h u

lemma BitP.pull (h : BitP c b) (u : Extends c d π) : BitP d (fun y => b (π y)) :=
  P.pull h u

lemma NumP.bound (h : NumP c n) : Bdd c n := by
  simpa only [unary_length] using P.bound h

lemma NumP.const (k : ℕ) : NumP c (fun _ => k) := P.const _

lemma BitP.const (b : Bool) : BitP c (fun _ => b) := P.const _

lemma NumP.succ (h : NumP c n) : NumP c (fun x => n x + 1) :=
  (P.cons h false).congr fun _ => (unary_succ _).symm

lemma NumP.add (hn : NumP c n) (hm : NumP c m) : NumP c (fun x => n x + m x) :=
  (P.append hn hm).congr fun _ => (List.replicate_add ..).symm

lemma P.replicate (hf : P c f) (v : Bool) : P c (fun x => List.replicate (f x).length v) :=
  (hf.revMap fun _ => v).congr fun x => by simp [List.map_const']

lemma P.len (hf : P c f) : NumP c (fun x => (f x).length) := hf.replicate false

lemma P.readAs (i : ℕ) (hi : i < c.depth) (he : ∀ x, c.regs x i = f x)
    (hb : Bdd c (fun x => (f x).length)) : P c f := by
  have h : (fun x => c.regs x i) = f := funext he
  rw [← h] at hb ⊢
  exact P.read i hi hb

/-- Replace stack i with the reversed contents of a fresh result stack j. -/
def replaceAt (i j : ℕ) : Cmd := .seq (clear i) (pour j i)

lemma run_replace (s : Mem) {i j : ℕ} (h : i ≠ j) (hj : s j = []) (w : W) :
    Run (replaceAt i j) (put s j w.reverse) (put s i w)
      (2 * (s i).length + 1 + (3 * w.length + 1)) := by
  have a := run_clear (put s j w.reverse) i
  have d := run_pour (put (put s j w.reverse) i []) h.symm
  simp only [put, update_of_ne h, update_of_ne h.symm, update_self, update_idem, List.map_id,
    List.reverse_reverse, List.append_nil, List.length_reverse] at a d
  rw [update_comm h _ _ (update s j w.reverse), update_idem, reset hj] at d
  exact a.seq d

lemma run_counted (i n b : ℕ) (body : Cmd) (u : ℕ → Mem)
    (hc : ∀ j, j ≤ n → u j i = unary (n-j))
    (hs : ∀ j, j < n → Run body (u j) (u (j+1)) b) :
    Run (.loop i Option.isSome body) (u 0) (u n) (n * (b+1) + 1) := by
  suffices ∀ l j, j + l = n →
      Run (.loop i Option.isSome body) (u j) (u n) (l * (b+1) + 1) from
    this n 0 (by omega)
  intro l
  induction l with
  | zero =>
    intro j hj
    rw [show j = n by omega, zero_mul, zero_add]
    exact .stop (by rw [hc n le_rfl, Nat.sub_self]; rfl)
  | succ l ih =>
    intro j hj
    have h : (u j i).head?.isSome = true := by
      rw [hc j (by omega), show n - j = l+1 by omega, unary_succ]
      rfl
    exact (Run.more h (hs j (by omega)) (ih (j+1) (by omega))).mono
      (by rw [Nat.succ_mul]; omega)

/-- One iteration has access to a word accumulator, a countdown and its index. -/
def frame (s : Mem) (k t j : ℕ) (w : W) : Mem :=
  put (put (put s k w) (k+1) (unary (t-j))) (k+2) (unary j)

lemma frame_val (s : Mem) (k t j : ℕ) (w : W) : frame s k t j w k = w := by
  simp [frame, put]

lemma frame_count (s : Mem) (k t j : ℕ) (w : W) :
    frame s k t j w (k+1) = unary (t-j) := by
  simp [frame, put]

lemma frame_index (s : Mem) (k t j : ℕ) (w : W) :
    frame s k t j w (k+2) = unary j := by
  simp [frame, put]

lemma frame_fresh {s : Mem} {k : ℕ} (h : Fresh s k) (t j : ℕ) (w : W) :
    Fresh (frame s k t j w) (k+3) :=
  ((h.put w).put _).put _

lemma frame_start {s : Mem} {k : ℕ} (h : Fresh s k) (t : ℕ) (w : W) :
    frame s k t 0 w = put (put s k w) (k+1) (unary t) := by
  apply reset
  simp [put, h (k+2) (by omega)]

lemma frame_end {s : Mem} {k : ℕ} (h : Fresh s k) (t : ℕ) (w : W) :
    Run (clear (k+2)) (frame s k t t w) (put s k w) (2*t+1) := by
  have hc := run_clear (frame s k t t w) (k+2)
  rw [frame_index, unary_length, frame, Nat.sub_self, show unary 0 = [] from rfl] at hc
  have h₁ : (put s k w) (k+1) = [] := h.put w _ le_rfl
  have h₂ : (put s k w) (k+2) = [] := h.put w _ (by omega)
  simp only [put, update_idem, reset h₁, reset h₂] at hc
  simpa only [frame, Nat.sub_self, show unary 0 = [] from rfl, put, reset h₁] using hc

def advance (k : ℕ) : Cmd :=
  .seq (.pop (k+1)) (.push (k+2) (k+2) (fun _ => false))

lemma run_advance (s : Mem) (k t j : ℕ) (hj : j < t) (w v : W) :
    Run (advance k) (put (frame s k t j w) k v) (frame s k t (j+1) v) 2 := by
  have a := Run.pop (s := put (frame s k t j w) k v) (i := k+1)
  have hh : (put (frame s k t j w) k v) (k+1) = unary (t-j) := by
    rw [put, update_of_ne (by omega : k+1 ≠ k), frame_count]
  rw [hh, show t-j = t-(j+1)+1 by omega, unary_succ, List.tail_cons] at a
  have b := a.seq (Run.push (i := k+2) (j := k+2) (f := fun _ => false))
  have hh' : put (put (frame s k t j w) k v) (k+1) (unary (t-(j+1))) (k+2) = unary j := by
    simp [put, frame]
  rw [hh', ← unary_succ] at b
  have e : put (put (put (frame s k t j w) k v) (k+1) (unary (t-(j+1)))) (k+2)
      (unary (j+1)) = frame s k t (j+1) v := by
    funext i
    by_cases h₀ : i = k
    · subst i; simp [frame, put]
    by_cases h₁ : i = k+1
    · subst i; simp [frame, put]
    by_cases h₂ : i = k+2
    · subst i; simp [frame, put]
    simp [frame, put, update_of_ne h₀, update_of_ne h₁, update_of_ne h₂]
  rw [e] at b
  exact b

end GIWords

namespace GIWords
open Function Polynomial

variable {A : Type} {c : Ctx A} {n : A → ℕ}

/-- Use exactly the reachable loop contexts as the parameter space for the body. -/
abbrev Stage (c : Ctx A) (k : ℕ) (n : A → ℕ) :=
  Σ x : A, Fin (n x) × {s : Mem // Fits c x s ∧ Fresh s k}

def stageCtx (c : Ctx A) (k : ℕ) (n : A → ℕ) (F : A → ℕ → W) : Ctx (Stage c k n) where
  depth := k+3
  size y := c.size y.1
  regs y := frame y.2.2.val k (n y.1) y.2.1.val (F y.1 y.2.1.val)

lemma stageExt (k : ℕ) (hk : c.depth ≤ k) (n : A → ℕ) (F : A → ℕ → W) :
    Extends c (stageCtx c k n F) (fun y => y.1) := by
  refine ⟨fun _ => rfl, hk.trans (Nat.le_add_right _ _), fun y i hi => ?_⟩
  exact (((y.2.2.property.1.put hk _).put (show c.depth ≤ k+1 by omega) _).put
    (show c.depth ≤ k+2 by omega) _) i hi

/-- Bounded iteration. The state may depend on the input in an arbitrary
way, provided it has polynomial length and the update is computable on
every valid iteration. The body can also read the original context. -/
lemma P.iterate (hn : NumP c n) (F : A → ℕ → W)
    (init : P c (fun x => F x 0))
    (hb : ∃ z : Polynomial ℕ, ∀ x j, j < n x → (F x j).length ≤ z.eval (c.size x))
    (step : ∀ {D : Type} {d : Ctx D} {π : D → A}, Extends c d π →
      ∀ i : D → ℕ, (∀ y, i y < n (π y)) → NumP d i → P d (fun y => F (π y) (i y)) →
      P d (fun y => F (π y) (i y+1))) :
    P c (fun x => F x (n x)) := by
  intro k hk
  obtain ⟨z,hz⟩ := hb
  obtain ⟨l,hl⟩ := hn.bound
  let d := stageCtx c k n F
  let i : Stage c k n → ℕ := fun y => y.2.1.val
  have hi : NumP d i := by
    refine P.readAs (k+2) (Nat.lt_succ_self _) (fun y => frame_index ..) ⟨l, fun y => ?_⟩
    simp only [unary_length]
    exact y.2.1.isLt.le.trans (hl y.1)
  have hprev : P d (fun y => F y.1 (i y)) := by
    refine P.readAs k (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (fun y => frame_val ..)
      ⟨z, fun y => hz _ _ y.2.1.isLt⟩
  have next := step (stageExt k hk n F) i (fun y => y.2.1.isLt) hi hprev
  obtain ⟨body,q,hq⟩ := next.reverse (k+3) le_rfl
  obtain ⟨a,p,ha⟩ := init k hk
  obtain ⟨b,r,hr⟩ := hn (k+1) (by omega)
  let updateBody := Cmd.seq body (.seq (replaceAt k (k+3)) (advance k))
  let cost : Polynomial ℕ := q + (C 2*z + 1 + (C 3*q + 1) + C 2)
  refine ⟨.seq a (.seq b (.seq (.loop (k+1) Option.isSome updateBody) (clear (k+2)))),
    p + (r + (l * (cost+1) + 1 + (C 2*l + 1))), fun x s hs ht => ?_⟩
  let u := fun j => frame s k (n x) j (F x j)
  have hu (j : ℕ) (hj : j < n x) :
      Run updateBody (u j) (u (j+1)) (cost.eval (c.size x)) := by
    let y : Stage c k n := ⟨x, ⟨j, hj⟩, ⟨s, hs, ht⟩⟩
    have h₁ : Run body (u j) (put (u j) (k+3) (F x (j+1)).reverse) (q.eval (c.size x)) :=
      hq y (u j) (fun _ _ => rfl) (frame_fresh ht _ _ _)
    have hlen := h₁.height (k+3)
    have hnil : u j (k+3) = [] := frame_fresh ht _ _ _ _ le_rfl
    simp only [put, update_self, List.length_reverse, hnil, List.length_nil, zero_add] at hlen
    have h₂ := run_replace (u j) (by omega : k ≠ k+3) hnil (F x (j+1))
    have h₃ := run_advance s k (n x) j hj (F x j) (F x (j+1))
    have huv : u j k = F x j := frame_val ..
    rw [huv] at h₂
    exact (h₁.seq (h₂.seq h₃)).mono (by
      simp only [cost, eval_add, eval_mul, eval_one, eval_C]
      have := hz x j hj
      omega)
  have hloop := run_counted (k+1) (n x) (cost.eval (c.size x)) updateBody u
    (fun _ _ => frame_count ..) hu
  have h₁ := ha x s hs ht
  have h₂ := hr x (put s k (F x 0)) (hs.put hk _) (ht.put _)
  have h₃ := frame_end ht (n x) (F x (n x))
  rw [← frame_start ht] at h₂
  apply (h₁.seq (h₂.seq (hloop.seq h₃))).mono
  simp only [eval_add, eval_mul, eval_one, eval_C]
  have hmul := Nat.mul_le_mul_right ((cost.eval (c.size x))+1) (hl x)
  have := hl x
  omega

end GIWords

namespace GIWords
open Function Polynomial

variable {A D : Type} {c : Ctx A} {d : Ctx D} {π : D → A}
    {n m : A → ℕ} {f g : A → W}

lemma P.drop (hf : P c f) (hn : NumP c n) :
    P c (fun x => (f x).drop (n x)) := by
  obtain ⟨p,hp⟩ := hf.bound
  refine P.iterate hn (fun x i => (f x).drop i)
    (hf.congr fun x => List.drop_zero.symm) ⟨p, ?_⟩ ?_
  · intro x j _
    rw [List.length_drop]
    exact (Nat.sub_le ..).trans (hp x)
  · intro D d π u i hi hnum h
    exact h.tail.congr fun _ => List.tail_drop

lemma NumP.sub (hn : NumP c n) (hm : NumP c m) : NumP c (fun x => n x - m x) :=
  (P.drop hn hm).congr fun _ => List.drop_replicate

lemma P.takeWhile (hf : P c f) (p : Bool → Bool) :
    P c (fun x => (f x).takeWhile p) := by
  refine (hf.reverse.drop (hf.dropWhile p).len).reverse.congr fun x => ?_
  have h := List.takeWhile_append_dropWhile (p := p) (l := f x)
  conv => lhs; arg 1; arg 2; rw [← h, List.reverse_append]
  rw [List.drop_left' List.length_reverse, List.reverse_reverse]

lemma flat_length_bound {E : Type} (l : List E) (f : E → W) (b : ℕ)
    (h : ∀ e, (f e).length ≤ b) : (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add ih (h x)

/-- Giving the index of an element its own input stack provides a uniform
polynomial bound, even when the list is empty on some inputs. -/
def indexCtx (c : Ctx A) (n : A → ℕ) : Ctx (Σ x : A, Fin (n x)) where
  size y := c.size y.1
  depth := c.depth + 1
  regs y := put (c.regs y.1) c.depth (unary y.2.val)

lemma index_ext (c : Ctx A) (n : A → ℕ) :
    Extends c (indexCtx c n) (fun y => y.1) :=
  ⟨fun _ => rfl, Nat.le_succ _, fun _ _ h => update_of_ne h.ne _ _⟩

lemma index_known (hn : NumP c n) :
    NumP (indexCtx c n) (fun y => y.2.val) := by
  obtain ⟨p,hp⟩ := hn.bound
  refine P.readAs c.depth (Nat.lt_succ_self _) (fun _ => update_self ..) ⟨p, fun y => ?_⟩
  simp only [unary_length]
  exact y.2.isLt.le.trans (hp y.1)

/-- Concatenate a polynomial-time family of words, in increasing index order. -/
lemma P.flatFin (hn : NumP c n) (v : ∀ x, Fin (n x) → W)
    (hv : ∀ {E : Type} {e : Ctx E} {ρ : E → A}, Extends c e ρ →
      ∀ i : ∀ y, Fin (n (ρ y)), NumP e (fun y => (i y).val) →
      P e (fun y => v (ρ y) (i y))) :
    P c (fun x => (List.finRange (n x)).flatMap (v x)) := by
  obtain ⟨p,hp⟩ := hn.bound
  obtain ⟨q,hq⟩ := (hv (index_ext c n) (fun y => y.2) (index_known hn)).bound
  let F := fun x j => ((List.finRange (n x)).take j).flatMap (v x)
  have h : P c (fun x => F x (n x)) := by
    refine P.iterate hn F (P.nil.congr fun x => by simp [F]) ⟨p*q, ?_⟩ ?_
    · intro x j hj
      rw [eval_mul]
      apply (flat_length_bound _ _ (q.eval (c.size x)) (fun i => hq ⟨x,i⟩)).trans
      apply Nat.mul_le_mul_right
      rw [List.length_take]
      exact (min_le_left ..).trans (hj.le.trans (hp x))
    · intro E e ρ u i hi hi' hpre
      refine (hpre.append (hv u (fun y => ⟨i y, hi y⟩) hi')).congr fun y => ?_
      have hlt : i y < (List.finRange (n (ρ y))).length := by simpa using hi y
      unfold F
      rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_singleton]
      simp
  refine h.congr fun x => ?_
  unfold F
  rw [List.take_of_length_le (by simp)]

end GIWords

namespace GIWords

variable {A : Type} {c : Ctx A} {f g : A → W} {b t u : A → Bool} {n m : A → ℕ}

lemma BitP.congr (h : BitP c b) (he : ∀ x, b x = t x) : BitP c t := (funext he : b = t) ▸ h

lemma NumP.congr (h : NumP c n) (he : ∀ x, n x = m x) : NumP c m := (funext he : n = m) ▸ h

lemma P.test (hf : P c f) (r : Option Bool → Bool) :
    BitP c (fun x => r (f x).head?) := by
  refine (hf.choose r (P.const [true]) (P.const [false])).congr fun x => ?_
  dsimp only
  cases r (f x).head? <;> rfl

lemma BitP.choose (hb : BitP c b) (hf : P c f) (hg : P c g) :
    P c (fun x => if b x then f x else g x) := by
  refine (P.choose hb (fun a => a == some true) hf hg).congr fun x => ?_
  cases b x <;> rfl

lemma BitP.branch (hb : BitP c b) (ht : BitP c t) (hu : BitP c u) :
    BitP c (fun x => if b x then t x else u x) := by
  refine (hb.choose ht hu).congr fun x => ?_
  dsimp only
  cases b x <;> rfl

lemma BitP.select (hb : BitP c b) (hn : NumP c n) (hm : NumP c m) :
    NumP c (fun x => if b x then n x else m x) := by
  refine (hb.choose hn hm).congr fun x => ?_
  dsimp only
  cases b x <;> rfl

lemma BitP.and (hb : BitP c b) (ht : BitP c t) : BitP c (fun x => b x && t x) :=
  (hb.branch ht (.const false)).congr fun x => by cases b x <;> rfl

lemma BitP.not (hb : BitP c b) : BitP c (fun x => !(b x)) :=
  (hb.branch (.const false) (.const true)).congr fun x => by cases b x <;> rfl

lemma P.empty (hf : P c f) : BitP c (fun x => (f x).isEmpty) :=
  (hf.test Option.isNone).congr fun x => by cases f x <;> rfl

lemma NumP.le (hn : NumP c n) (hm : NumP c m) : BitP c (fun x => decide (n x ≤ m x)) := by
  refine (P.empty (hn.sub hm)).congr fun x => ?_
  rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, unary_length, decide_eq_true_eq]
  exact Nat.sub_eq_zero_iff_le

lemma NumP.lt (hn : NumP c n) (hm : NumP c m) : BitP c (fun x => decide (n x < m x)) :=
  hn.succ.le hm

lemma NumP.eq (hn : NumP c n) (hm : NumP c m) : BitP c (fun x => n x == m x) := by
  refine ((hn.le hm).and (hm.le hn)).congr fun x => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq]
  omega

end GIWords

namespace GIWords

abbrev bits := Computability.encodeNat

abbrev oneBit : Bool → Bool := id

/-- The binary digits are least significant first. A carry runs through the
initial ones, turning each to zero, then replaces the next digit by one. -/
lemma bits_succ (n : ℕ) : bits (n+1) =
    List.replicate ((bits n).takeWhile oneBit).length false ++
    [true] ++ ((bits n).dropWhile oneBit).tail := by
  unfold bits Computability.encodeNat
  rw [Nat.cast_add_one, Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos p =>
    induction p with
    | one => rfl
    | bit0 p _ => rfl
    | bit1 p ih => exact congrArg (List.cons false) ih

lemma bits_length (n : ℕ) : (bits n).length ≤ n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    have hl := congrArg List.length
      (List.takeWhile_append_dropWhile (p := oneBit) (l := bits n))
    rw [List.length_append] at hl
    rw [bits_succ, List.length_append, List.length_append, List.length_replicate,
      List.length_singleton, List.length_tail]
    omega

end GIWords

namespace GIWords
open Polynomial

variable {A : Type} {c : Ctx A} {n : A → ℕ}

/-- Generate the binary expansion by repeated carries. The encoding of zero is empty. -/
lemma NumP.digits (hn : NumP c n) : P c (fun x => bits (n x)) := by
  obtain ⟨z,hz⟩ := hn.bound
  refine P.iterate hn (fun _ j => bits j) P.nil
    ⟨z, fun x j hj => (bits_length j).trans (hj.le.trans (hz x))⟩ ?_
  intro D d π e i hi hi' h
  refine (((h.takeWhile oneBit).replicate false |>.append
    (P.const [true])).append (h.dropWhile oneBit).tail).congr fun y => ?_
  exact (bits_succ (i y)).symm

end GIWords

namespace GIWords
open OMA.S_wpc_graph_isomorphism_in_p

variable {A : Type} {c : Ctx A} {m n : A → ℕ} {f g : A → W}

/-- Count up to a hidden value, stopping when the test becomes false.
Only values at or below the hidden value are ever tested. -/
lemma NumP.search (hm : NumP c m) (hbound : ∀ x, n x ≤ m x)
    (test : ∀ {D : Type} {d : Ctx D} {π : D → A}, Extends c d π →
      ∀ i : D → ℕ, (∀ y, i y ≤ n (π y)) → NumP d i →
        BitP d (fun y => decide (i y < n (π y)))) : NumP c n := by
  obtain ⟨p,hp⟩ := hm.bound
  let F := fun x j => unary (min j (n x))
  have a : P c (fun x => F x (m x)) := by
    refine P.iterate hm F (P.nil.congr fun x => by simp [F, unary]) ⟨p, ?_⟩ ?_
    · intro x j hj
      rw [show F x j = unary (min j (n x)) from rfl, unary_length]
      exact (min_le_left ..).trans (hj.le.trans (hp x))
    · intro D d π e i _ _ prev
      have hv : NumP d (fun y => min (i y) (n (π y))) := prev
      have he := test e _ (fun _ => min_le_right ..) hv
      refine (he.select hv.succ hv).congr fun y => ?_
      simp only [decide_eq_true_eq]
      split <;> omega
  exact a.congr fun x => by simp [F, min_eq_right (hbound x)]

lemma NumP.mul (hn : NumP c n) (hm : NumP c m) : NumP c (fun x => n x * m x) := by
  have h := P.flatFin hn (fun x _ => unary (m x)) (fun e _ _ => hm.pull e)
  refine h.congr fun x => ?_
  rw [List.flatMap_def, List.map_const', List.length_finRange]
  exact List.flatten_replicate_replicate

lemma NumP.pow (hn : NumP c n) (d : ℕ) : NumP c (fun x => n x ^ d) := by
  induction d with
  | zero => simpa using (NumP.const (c := c) 1)
  | succ d ih => exact (ih.mul hn).congr fun x => (pow_succ _ d).symm

lemma NumP.div (hn : NumP c n) (hm : NumP c m) (pos : ∀ x, 0 < m x) :
    NumP c (fun x => n x / m x) := by
  refine NumP.search hn (fun x => Nat.div_le_self ..) ?_
  intro D d π e i _ hi
  refine ((hi.succ.mul (hm.pull e)).le (hn.pull e)).congr fun y => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact (Nat.le_div_iff_mul_le (pos (π y))).symm

lemma NumP.mod (hn : NumP c n) (hm : NumP c m) (pos : ∀ x, 0 < m x) :
    NumP c (fun x => n x % m x) :=
  (hn.sub (hm.mul (hn.div hm pos))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

/-- Reading a word position is a sequence of pops on a private copy. -/
def readBit (w : W) (i : ℕ) : Bool := w[i]?.getD false

lemma P.lookup (hf : P c f) (hn : NumP c n) :
    BitP c (fun x => readBit (f x) (n x)) :=
  ((hf.drop hn).test (fun b => b.getD false)).congr fun _ => by rw [List.head?_drop]; rfl

lemma P.mapFin (hn : NumP c n) (v : ∀ x, Fin (n x) → Bool)
    (hv : ∀ {D : Type} {d : Ctx D} {π : D → A}, Extends c d π →
      ∀ i : ∀ y, Fin (n (π y)), NumP d (fun y => (i y).val) →
      BitP d (fun y => v (π y) (i y))) :
    P c (fun x => (List.finRange (n x)).map (v x)) :=
  (P.flatFin hn (fun x j => [v x j]) hv).congr fun _ => List.map_eq_flatMap.symm

lemma delimit_length (u : W) : (delimit u).length = u.length + u.length + 1 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [delimit, List.length_cons, ih]; omega

lemma delimit_flat (u : W) :
    delimit u = u.flatMap (fun b => [true,b]) ++ [false] := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [delimit, ih]; rfl

lemma P.delim (hf : P c f) : P c (fun x => delimit (f x)) := by
  have h : P c (fun x => (List.finRange (f x).length).flatMap
      (fun i => [true, (f x).get i])) := by
    refine P.flatFin hf.len (fun x i => [true, (f x).get i]) ?_
    intro D d π e i hi
    have hb : BitP d (fun y => (f (π y)).get (i y)) := by
      refine ((hf.pull e).lookup hi).congr fun y => ?_
      rw [readBit, List.getElem?_eq_getElem (i y).isLt]
      rfl
    exact P.cons hb true
  refine (h.append (.const [false])).congr fun x => ?_
  rw [delimit_flat, ← List.flatMap_map (f x).get (fun b => [true,b]), List.map_get_finRange]

/-- After i pairs the next symbol is a marker, even when i is exactly
the length of the framed word. The suffix is never inspected as data. -/
lemma cursor (u v : W) (i : ℕ) (hi : i ≤ u.length) :
    (delimit u ++ v).drop (i+i) = delimit (u.drop i) ++ v := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    cases u with
    | nil => simp at hi
    | cons b u =>
      rw [show i.succ + i.succ = i+i+2 by omega]
      exact ih u (Nat.le_of_succ_le_succ hi)

lemma marker (u v : W) (i : ℕ) (hi : i ≤ u.length) :
    readBit (delimit u ++ v) (i+i) = decide (i < u.length) := by
  rw [readBit, ← List.head?_drop, cursor u v i hi]
  by_cases h : i < u.length
  · rw [List.drop_eq_getElem_cons h, decide_eq_true h]
    rfl
  · rw [List.drop_of_length_le (by omega), decide_eq_false h]
    rfl

lemma payload (u v : W) (i : Fin u.length) :
    readBit (delimit u ++ v) (i.val + i.val + 1) = u.get i := by
  rw [readBit, ← List.head?_drop, ← List.drop_drop, cursor u v i.val i.isLt.le,
    List.drop_eq_getElem_cons i.isLt]
  rfl

lemma P.split (h : P c (fun x => delimit (f x) ++ g x)) : P c f ∧ P c g := by
  have hl : NumP c (fun x => (f x).length) := by
    refine NumP.search h.len (fun x => ?_) ?_
    · rw [List.length_append, delimit_length]
      omega
    · intro D d π e i hi hi'
      exact ((h.pull e).lookup (hi'.add hi')).congr fun y => marker _ _ _ (hi y)
  constructor
  · have a := P.mapFin hl (fun x => (f x).get)
      (fun e i hi => ((h.pull e).lookup (hi.add hi).succ).congr fun y => payload _ _ (i y))
    exact a.congr fun x => List.map_get_finRange _
  · exact (h.drop (hl.add hl).succ).congr fun x => List.drop_left' (delimit_length _)

end GIWords

namespace GIWords
open OMA.S_wpc_graph_isomorphism_in_p

abbrev Square (n : ℕ) := Fin n → Fin n → Bool

def matrix {n : ℕ} (D : Square n) : W :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (D i)

def pack (n : ℕ) (D : Square n) : W := delimit (bits n) ++ matrix D

lemma rows_length {n : ℕ} (D : Square n) (u : List (Fin n)) :
    (u.flatMap fun i => (List.finRange n).map (D i)).length = u.length * n := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
      List.length_cons, Nat.succ_mul, add_comm]

lemma matrix_length {n : ℕ} (D : Square n) : (matrix D).length = n * n := by
  rw [matrix, rows_length, List.length_finRange]

lemma matrix_lookup {n : ℕ} (D : Square n) (i j : Fin n) :
    readBit (matrix D) (i.val * n + j.val) = D i j := by
  let u := List.finRange n
  let row := fun k => (List.finRange n).map (D k)
  have hi : i.val < u.length := by simp [u]
  have hj : j.val < (row i).length := by simp [row]
  have hl : ((u.take i.val).flatMap row).length = i.val * n := by
    rw [rows_length, List.length_take, min_eq_left hi.le]
  have e := (List.take_append_drop i.val u).symm
  rw [List.drop_eq_getElem_cons hi, show u[i.val] = i by simp [u]] at e
  change readBit (u.flatMap row) _ = _
  rw [readBit, e, List.flatMap_append, List.flatMap_cons, ← List.head?_drop,
    ← List.drop_drop, List.drop_left' hl, List.head?_drop, List.getElem?_append_left hj,
    List.getElem?_eq_getElem hj]
  simp [row]

section
variable {A : Type} {c : Ctx A} {n : A → ℕ} {D : ∀ x, Square (n x)}

/-- The promise of a square matrix lets us read its dimension even if
its binary field is empty. No decoding of unbounded integers is needed. -/
lemma unpack (h : P c (fun x => pack (n x) (D x))) :
    NumP c n ∧ P c (fun x => matrix (D x)) := by
  have hmat : P c (fun x => matrix (D x)) := (P.split (f := fun x => bits (n x)) h).2
  have hl : NumP c (fun x => n x * n x) := hmat.len.congr fun x => matrix_length _
  refine ⟨NumP.search hl (fun x => Nat.le_mul_self _) ?_, hmat⟩
  intro E e π u i _ hi
  refine ((hi.mul hi).lt (hl.pull u)).congr fun y => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← not_le, ← not_le,
    Nat.mul_self_le_mul_self_iff]

/-- Traverse both dimensions in row-major order, writing one bit per pair. -/
lemma writeSquare (hn : NumP c n) (M : ∀ x, Square (n x))
    (cell : ∀ {E : Type} {e : Ctx E} {π : E → A}, Extends c e π →
      ∀ i j : ∀ y, Fin (n (π y)), NumP e (fun y => (i y).val) →
        NumP e (fun y => (j y).val) → BitP e (fun y => M (π y) (i y) (j y))) :
    P c (fun x => pack (n x) (M x)) := by
  apply hn.digits.delim.append
  refine P.flatFin hn (fun x i => (List.finRange (n x)).map (M x i)) ?_
  intro E e π u i hi
  refine P.mapFin (hn.pull u) (fun y => M (π y) (i y)) ?_
  intro F f ρ v j hj
  exact cell (u.trans v) (fun z => i (ρ z)) j (hi.pull v) hj

end

/-- Inside a copy the last row and column are zero, as is the diagonal.
All other bits are complemented. -/
def inside (s : ℕ) (w : W) (i j : ℕ) : Bool :=
  decide (i < s) && decide (j < s) && !(i == j) && !(readBit w (i*s+j))

def tile (s : ℕ) (w : W) (x y : ℕ) : Bool :=
  if x / (s+1) == y / (s+1) then inside s w (x % (s+1)) (y % (s+1))
  else true

def cell (l n m : ℕ) (a b : W) (x y : ℕ) : Bool :=
  if decide (x < l) then
    if decide (y < l) then tile n a x y else true
  else
    if decide (y < l) then true else tile m b (x-l) (y-l)

section
variable {A : Type} {c : Ctx A} {l n m x y : A → ℕ} {a b : A → W}

lemma inside_poly (hn : NumP c n) (ha : P c a) (hx : NumP c x) (hy : NumP c y) :
    BitP c (fun z => inside (n z) (a z) (x z) (y z)) :=
  (((hx.lt hn).and (hy.lt hn)).and (hx.eq hy).not).and
    (ha.lookup ((hx.mul hn).add hy)).not

lemma tile_poly (hn : NumP c n) (ha : P c a) (hx : NumP c x) (hy : NumP c y) :
    BitP c (fun z => tile (n z) (a z) (x z) (y z)) := by
  have pos : ∀ z, 0 < n z + 1 := fun _ => Nat.succ_pos _
  exact ((hx.div hn.succ pos).eq (hy.div hn.succ pos)).branch
    (inside_poly hn ha (hx.mod hn.succ pos) (hy.mod hn.succ pos)) (.const true)

lemma cell_poly (hl : NumP c l) (hn : NumP c n) (hm : NumP c m) (ha : P c a) (hb : P c b)
    (hx : NumP c x) (hy : NumP c y) :
    BitP c (fun z => cell (l z) (n z) (m z) (a z) (b z) (x z) (y z)) :=
  (hx.lt hl).branch ((hy.lt hl).branch (tile_poly hn ha hx hy) (.const true))
    ((hy.lt hl).branch (.const true) (tile_poly hm hb (hx.sub hl) (hy.sub hl)))

end
end GIWords

namespace GIWords

/-! Relating the arithmetic positions to the specified finite equivalences. -/

def border (s : ℕ) : Fin (s+1) ≃ Fin s ⊕ Unit :=
  finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)

def side (r s : ℕ) : Fin (r*(s+1)) ≃ Fin r × (Fin s ⊕ Unit) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (border s))

def block {s r : ℕ} (D : Square s) (x y : Fin r × (Fin s ⊕ Unit)) : Bool :=
  if x.1 = y.1 then
    Sum.elim (fun i => Sum.elim (fun j => decide (i ≠ j) && !(D i j))
      (fun _ => false) y.2) (fun _ => false) x.2
  else true

def result {n m : ℕ} (r : ℕ) (A : Square n) (B : Square m) :
    Square (r*(n+1)+r*(m+1)) :=
  let ix := finSumFinEquiv.symm.trans (Equiv.sumCongr (side r n) (side r m))
  fun x y => Sum.elim (fun u => Sum.elim (block A u) (fun _ => true) (ix y))
    (fun u => Sum.elim (fun _ => true) (block B u) (ix y)) (ix x)

lemma border_last (s : ℕ) : border s (Fin.last s) = Sum.inr () := by
  rw [border, Equiv.trans_apply, finSuccEquivLast_last]
  rfl

lemma border_val {s : ℕ} (i : Fin s) : border s i.castSucc = Sum.inl i := by
  rw [border, Equiv.trans_apply, finSuccEquivLast_castSucc]
  rfl

lemma inside_eq {s : ℕ} (D : Square s) (x y : Fin (s+1)) :
    inside s (matrix D) x.val y.val =
      Sum.elim (fun i => Sum.elim (fun j => decide (i ≠ j) && !(D i j))
        (fun _ => false) (border s y)) (fun _ => false) (border s x) := by
  induction x using Fin.lastCases with
  | last => simp [inside, border_last]
  | cast i =>
    induction y using Fin.lastCases with
    | last => simp [inside, border_last, border_val]
    | cast j =>
      simp only [inside, border_val, Sum.elim_inl, Fin.val_castSucc, matrix_lookup,
        decide_eq_true i.isLt, decide_eq_true j.isLt, Bool.true_and]
      by_cases e : i = j
      · simp [e]
      · simp [e, show i.val ≠ j.val from fun h => e (Fin.ext h)]

lemma tile_eq {s r : ℕ} (D : Square s) (x y : Fin (r*(s+1))) :
    tile s (matrix D) x.val y.val = block D (side r s x) (side r s y) := by
  change (if x.divNat.val == y.divNat.val then
    inside s (matrix D) x.modNat.val y.modNat.val else true) =
      block D (x.divNat, border s x.modNat) (y.divNat, border s y.modNat)
  rw [inside_eq, block]
  simp only [beq_iff_eq, Fin.val_inj]

lemma cell_eq {n m r : ℕ} (A : Square n) (B : Square m) (x y : Fin (r*(n+1)+r*(m+1))) :
    cell (r*(n+1)) n m (matrix A) (matrix B) x.val y.val = result r A B x y := by
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp [cell, result, tile_eq]

end GIWords

namespace GIWords
open OMA.S_wpc_graph_isomorphism_in_p
open Turing Polynomial StackCompiler

/-- Use stack zero for both input and output. After computing the reversed
answer on stack one, empty stack zero and reverse the answer back onto it.
The final configuration thus has no extraneous data on any stack. -/
lemma compile {A : Type} (size : A → ℕ) (src dst : A → W)
    (bound : ∃ p : Polynomial ℕ, ∀ x, (src x).length ≤ p.eval (size x))
    (work : ∀ {c : Ctx A}, P c src → P c dst) :
    ∃ (M : TM2ComputableAux Bool Bool) (q : Polynomial ℕ), ∀ x,
      Nonempty (TM2OutputsInTime M.tm ((src x).map M.inputAlphabet.invFun)
        (some ((dst x).map M.outputAlphabet.invFun)) (q.eval (size x))) := by
  obtain ⟨z,hz⟩ := bound
  let c : Ctx A := ⟨size,1,fun x => single (src x)⟩
  have h : P c src := P.readAs 0 Nat.zero_lt_one (fun _ => by simp [c, single, put]) ⟨z,hz⟩
  have hout := work h
  obtain ⟨a,p,ha⟩ := hout.reverse 1 le_rfl
  obtain ⟨q,hq⟩ := hout.bound
  let prog := a.seq (replaceAt 0 1)
  let time : Polynomial ℕ := p + (C 2*z + 1 + (C 3*q + 1))
  have hprog (x : A) : Run prog (single (src x)) (single (dst x)) (time.eval (size x)) := by
    have hs : Fresh (single (src x)) 1 := by
      intro i hi
      simp [single, put, Function.update_of_ne (by omega : i ≠ 0)]
    have h₁ := ha x (single (src x)) (fun _ _ => rfl) hs
    have h₂ := run_replace (single (src x)) (by decide : 0 ≠ 1) (hs _ le_rfl) (dst x)
    rw [show single (src x) 0 = src x from Function.update_self ..,
      show put (single (src x)) 0 (dst x) = single (dst x) from Function.update_idem ..] at h₂
    apply (h₁.seq h₂).mono
    have hsrc := hz x
    have hdst : (dst x).length ≤ q.eval (size x) := hq x
    simp only [c, time, eval_add, eval_mul, eval_C, eval_one]
    omega
  classical
  let : Fintype (Label prog) := (addresses prog).finite_toSet.fintype
  let M : TM2ComputableAux Bool Bool := ⟨machine prog, Equiv.refl _, Equiv.refl _⟩
  refine ⟨M, time+time, fun x => ?_⟩
  change Nonempty (TM2OutputsInTime (machine prog) (@List.map Bool Bool id (src x))
    (some (@List.map Bool Bool id (dst x))) ((time+time).eval (size x)))
  rw [List.map_id, List.map_id, eval_add]
  exact outputs prog (hprog x)

structure Pair where
  n : ℕ
  m : ℕ
  a : Square n
  b : Square m

def copies (d : ℕ) (x : Pair) := 2 * (x.n + x.m + 2)^d

def dimension (d : ℕ) (x : Pair) := copies d x * (x.n+1) + copies d x * (x.m+1)

def source (x : Pair) := delimit (pack x.n x.a) ++ pack x.m x.b

def answer (d : ℕ) (x : Pair) := pack (dimension d x) (result (copies d x) x.a x.b)

/-- The input has at most quadratic length in the dimension of the result.
The argument also covers exponent zero and two empty matrices. -/
lemma source_bound (d : ℕ) :
    ∃ p : Polynomial ℕ, ∀ x, (source x).length ≤ p.eval (dimension d x) := by
  refine ⟨C 3 * (X*X + C 2*X + 1) + 1, fun x => ?_⟩
  have hr : 0 < copies d x := by unfold copies; positivity
  have hn : x.n ≤ dimension d x :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hr).trans (Nat.le_add_right _ _))
  have hm : x.m ≤ dimension d x :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hr).trans (Nat.le_add_left _ _))
  have hn₂ := Nat.mul_le_mul hn hn
  have hm₂ := Nat.mul_le_mul hm hm
  have h₁ := bits_length x.n
  have h₂ := bits_length x.m
  simp only [source, pack, List.length_append, delimit_length, matrix_length,
    eval_add, eval_mul, eval_X, eval_C, eval_one]
  omega

lemma transduce (d : ℕ) {c : Ctx Pair} (h : P c source) : P c (answer d) := by
  unfold source at h
  obtain ⟨h₁,h₂⟩ := h.split
  obtain ⟨hn,ha⟩ := unpack (n := Pair.n) (D := Pair.a) h₁
  obtain ⟨hm,hb⟩ := unpack (n := Pair.m) (D := Pair.b) h₂
  have hr : NumP c (copies d) := (NumP.const 2).mul ((hn.add hm).succ.succ.pow d)
  have hl := hr.mul hn.succ
  have hN : NumP c (dimension d) := hl.add (hr.mul hm.succ)
  refine writeSquare hN (fun x => result (copies d x) x.a x.b) ?_
  intro E e π u i j hi hj
  exact (cell_poly (hl.pull u) (hn.pull u) (hm.pull u) (ha.pull u) (hb.pull u) hi hj).congr
    fun y => cell_eq (π y).a (π y).b (i y) (j y)

end GIWords

open GIWords

theorem OMA.solution : OMA.R_wpc_graph_isomorphism_in_p_R2.H1 := by
  refine fun d => ?_
  obtain ⟨M,q,h⟩ := GIWords.compile (dimension d) source (answer d) (source_bound d) (transduce d)
  exact ⟨M,q,fun n m A B => h ⟨n,m,A,B⟩⟩
