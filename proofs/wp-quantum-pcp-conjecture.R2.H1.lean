import OMAReductions.R_wp_quantum_pcp_conjecture_R2

-- Step wp-quantum-pcp-conjecture.R2.H1 of Quantum PCP conjecture
-- Credit: @res6idue

/-! # Verified polynomial-time binary arithmetic on multi-stack machines

* `Prog`, `Ev`: a small structured language of stack programs with an exact step count, and
  `exists_machine`, its verified compiler to machines in the `Compiler s l q` format.
* `Dat`, `PolyFn`: data held in registers and polynomial-time functions between such types,
  closed under composition, pairing, case distinction (`caseL`, `ite`) and size-bounded folds
  (`fold₀`, `foldl`). `polyComputes_of_polyFn` turns a `PolyFn` into a `PolyComputes` fact.
* Arithmetic on `ℕ`, `ℤ` and unreduced fractions `ℤ × ℕ`, with parsers and encoders; the
  resulting machines are the theorems `polyComputes_*`.

To build further routines, prove a `PolyFn` fact by composing the lemmas in the namespace `PolyFn`
and apply `polyComputes_of_polyFn` once at the end. -/

namespace OMA.TMArith

open OMA.S_wp_quantum_pcp_conjecture Turing

/-- A stack machine in the fixed `Compiler` format maps `f x` to `g x` within a polynomial
time bound in the length of `f x`, for every `x` with `P x`. -/
def PolyComputes {X : Type} (P : X → Prop) (f g : X → List Bool) : Prop :=
  ∃ (s l q b d : ℕ) (M : Compiler s l q), 0 < b ∧ ∀ x, P x →
    ∃ t ≤ b * ((f x).length + 1) ^ d,
      (compile M (f x) t).l = none ∧ (compile M (f x) t).stk 0 = g x

/-! ## Structured stack programs -/

/-- Contents of the stacks (registers), numbered by `ℕ`; a program uses finitely many. -/
abbrev St := ℕ → List Bool

/-- Structured stack programs. `pop k n f t` pops stack `k` and runs `n`, `f` or `t` according to
whether the stack was empty, had `false` on top, or had `true` on top. `loop k f t` repeats this
(running `f` or `t`) until stack `k` is empty. -/
inductive Prog where
  | skip
  | push (k : ℕ) (b : Bool)
  | seq (p q : Prog)
  | pop (k : ℕ) (n f t : Prog)
  | loop (k : ℕ) (f t : Prog)

/-- `Ev p S n T`: started on the stacks `S`, `p` stops after exactly `n` machine steps, with
stacks `T`. -/
inductive Ev : Prog → St → ℕ → St → Prop
  | skip (S : St) : Ev .skip S 1 S
  | push (k : ℕ) (b : Bool) (S : St) : Ev (.push k b) S 1 (Function.update S k (b :: S k))
  | seq {p q : Prog} {S T U : St} {n m : ℕ} (h₁ : Ev p S n T) (h₂ : Ev q T m U) :
      Ev (.seq p q) S (n + m) U
  | popN {k : ℕ} {p f t : Prog} {S T : St} {n : ℕ} (h : S k = []) (h₁ : Ev p S n T) :
      Ev (.pop k p f t) S (n + 1) T
  | popF {k : ℕ} {p f t : Prog} {S T : St} {l : List Bool} {n : ℕ} (h : S k = false :: l)
      (h₁ : Ev f (Function.update S k l) n T) : Ev (.pop k p f t) S (n + 1) T
  | popT {k : ℕ} {p f t : Prog} {S T : St} {l : List Bool} {n : ℕ} (h : S k = true :: l)
      (h₁ : Ev t (Function.update S k l) n T) : Ev (.pop k p f t) S (n + 1) T
  | loopN {k : ℕ} {f t : Prog} {S : St} (h : S k = []) : Ev (.loop k f t) S 1 S
  | loopF {k : ℕ} {f t : Prog} {S T U : St} {l : List Bool} {n m : ℕ} (h : S k = false :: l)
      (h₁ : Ev f (Function.update S k l) n T) (h₂ : Ev (.loop k f t) T m U) :
      Ev (.loop k f t) S (n + m + 1) U
  | loopT {k : ℕ} {f t : Prog} {S T U : St} {l : List Bool} {n m : ℕ} (h : S k = true :: l)
      (h₁ : Ev t (Function.update S k l) n T) (h₂ : Ev (.loop k f t) T m U) :
      Ev (.loop k f t) S (n + m + 1) U

/-! ## The compiler from structured programs to `Compiler s l q` machines -/

/-- Control points of a program. -/
def Lab : Prog → Type
  | .skip => Unit
  | .push _ _ => Unit
  | .seq p q => Lab p ⊕ Lab q
  | .pop _ n f t => Option (Lab n ⊕ (Lab f ⊕ Lab t))
  | .loop _ f t => Option (Lab f ⊕ Lab t)

instance Lab.fintype : (p : Prog) → Fintype (Lab p)
  | .skip => inferInstanceAs (Fintype Unit)
  | .push _ _ => inferInstanceAs (Fintype Unit)
  | .seq p q =>
    have := Lab.fintype p; have := Lab.fintype q
    inferInstanceAs (Fintype (Lab p ⊕ Lab q))
  | .pop _ n f t =>
    have := Lab.fintype n; have := Lab.fintype f; have := Lab.fintype t
    inferInstanceAs (Fintype (Option (Lab n ⊕ (Lab f ⊕ Lab t))))
  | .loop _ f t =>
    have := Lab.fintype f; have := Lab.fintype t
    inferInstanceAs (Fintype (Option (Lab f ⊕ Lab t)))

def start : (p : Prog) → Lab p
  | .skip => ()
  | .push _ _ => ()
  | .seq p _ => .inl (start p)
  | .pop _ _ _ _ => none
  | .loop _ _ _ => none

abbrev Sm (s l : ℕ) := TM2.Stmt (Alphabet s) (Fin (l + 1)) (Fin (2 + 1))

def reg (s k : ℕ) : Fin (s + 1) := ⟨min k s, by omega⟩

def go {s l : ℕ} (i : Fin (l + 1)) : Sm s l := .load (fun _ => 0) (.goto fun _ => i)

def popCode : Option Bool → Fin (2 + 1)
  | none => 0
  | some false => 1
  | some true => 2

def popc {s l : ℕ} (k : ℕ) (n f t : Fin (l + 1)) : Sm s l :=
  .pop (reg s k) (fun _ o => popCode o)
    (.branch (fun v => decide (v = 0)) (go n) (.branch (fun v => decide (v = 1)) (go f) (go t)))

/-- Statement at each control point; `e` embeds the control points into the labels of the final
machine, `nx` is the label to continue with. -/
def code (s l : ℕ) : (p : Prog) → (Lab p → Fin (l + 1)) → Fin (l + 1) → Lab p → Sm s l
  | .skip, _, nx, _ => go nx
  | .push k b, _, nx, _ => .push (reg s k) (fun _ => b) (go nx)
  | .seq p q, e, nx, x => match x with
    | .inl a => code s l p (fun a => e (.inl a)) (e (.inr (start q))) a
    | .inr a => code s l q (fun a => e (.inr a)) nx a
  | .pop k n f t, e, nx, x => match x with
    | none => popc k (e (some (.inl (start n)))) (e (some (.inr (.inl (start f)))))
        (e (some (.inr (.inr (start t)))))
    | some (.inl a) => code s l n (fun a => e (some (.inl a))) nx a
    | some (.inr (.inl a)) => code s l f (fun a => e (some (.inr (.inl a)))) nx a
    | some (.inr (.inr a)) => code s l t (fun a => e (some (.inr (.inr a)))) nx a
  | .loop k f t, e, nx, x => match x with
    | none => popc k nx (e (some (.inl (start f)))) (e (some (.inr (start t))))
    | some (.inl a) => code s l f (fun a => e (some (.inl a))) (e none) a
    | some (.inr a) => code s l t (fun a => e (some (.inr a))) (e none) a

/-- All stacks used by the program are at most `s`. -/
def Prog.Le (s : ℕ) : Prog → Prop
  | .skip => True
  | .push k _ => k ≤ s
  | .seq p q => p.Le s ∧ q.Le s
  | .pop k n f t => k ≤ s ∧ n.Le s ∧ f.Le s ∧ t.Le s
  | .loop k f t => k ≤ s ∧ f.Le s ∧ t.Le s

theorem Prog.Le.mono {s s' : ℕ} (h : s ≤ s') : {p : Prog} → p.Le s → p.Le s'
  | .skip, _ => trivial
  | .push _ _, h' => le_trans h' h
  | .seq _ _, h' => ⟨Le.mono h h'.1, Le.mono h h'.2⟩
  | .pop _ _ _ _, h' =>
    ⟨le_trans h'.1 h, Le.mono h h'.2.1, Le.mono h h'.2.2.1, Le.mono h h'.2.2.2⟩
  | .loop _ _ _, h' => ⟨le_trans h'.1 h, Le.mono h h'.2.1, Le.mono h h'.2.2⟩

theorem Prog.exists_le (p : Prog) : ∃ s, p.Le s := by
  induction p with
  | skip => exact ⟨0, trivial⟩
  | push k b => exact ⟨k, le_rfl⟩
  | seq p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, ha.mono (by omega), hb.mono (by omega)⟩
  | pop k n f t hn hf ht =>
    obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hf; obtain ⟨c, hc⟩ := ht
    exact ⟨k + a + b + c, by omega, ha.mono (by omega), hb.mono (by omega), hc.mono (by omega)⟩
  | loop k f t hf ht =>
    obtain ⟨b, hb⟩ := hf; obtain ⟨c, hc⟩ := ht
    exact ⟨k + b + c, by omega, hb.mono (by omega), hc.mono (by omega)⟩

section Sim

variable {s L : ℕ}

abbrev Cf (s L : ℕ) := TM2.Cfg (Alphabet s) (Fin (L + 1)) (Fin (2 + 1))

def cf (l : Option (Fin (L + 1))) (S : St) : Cf s L := ⟨l, 0, fun i => S i.1⟩

/-- The total step function of a machine. -/
def stp (M : Compiler s L 2) (c : Cf s L) : Cf s L := (TM2.step M c).getD c

theorem reg_val {k : ℕ} (hk : k ≤ s) : (reg s k).1 = k := by simp [reg, hk]

theorem update_reg {k : ℕ} (hk : k ≤ s) (S : St) (x : List Bool) :
    Function.update (fun i : Fin (s + 1) => S i.1) (reg s k) x
      = fun i : Fin (s + 1) => Function.update S k x i.1 := by
  funext i
  by_cases h : i = reg s k
  · subst h; simp [reg_val hk]
  · have : i.1 ≠ k := fun h' => h (Fin.ext (h'.trans (reg_val hk).symm))
    simp [Function.update_of_ne h, Function.update_of_ne this]

theorem stp_go (M : Compiler s L 2) (i j : Fin (L + 1)) (S : St) (h : M i = go j) :
    stp M (cf (some i) S) = cf (some j) S := by
  simp [stp, cf, TM2.step, h, go, TM2.stepAux]

theorem stp_push (M : Compiler s L 2) (i j : Fin (L + 1)) (S : St) {k : ℕ} (hk : k ≤ s) (b : Bool)
    (h : M i = .push (reg s k) (fun _ => b) (go j)) :
    stp M (cf (some i) S) = cf (some j) (Function.update S k (b :: S k)) := by
  simp only [stp, cf, TM2.step, h, go, TM2.stepAux, Option.getD_some]
  have := update_reg hk S (b :: S k)
  rw [reg_val hk]
  exact congrArg _ this

theorem stp_popc (M : Compiler s L 2) (i n f t : Fin (L + 1)) (S : St) {k : ℕ} (hk : k ≤ s)
    (h : M i = popc k n f t) : stp M (cf (some i) S) = match S k with
      | [] => cf (some n) S
      | false :: l => cf (some f) (Function.update S k l)
      | true :: l => cf (some t) (Function.update S k l) := by
  have e := update_reg hk S (S k).tail
  simp only [stp, cf, TM2.step, h, popc, go, TM2.stepAux, Option.getD_some, reg_val hk]
  rcases hS : S k with _ | ⟨_ | _, l⟩
  · rw [hS] at e
    have : Function.update S k [] = S := by rw [← hS]; simp
    simp only [List.tail_nil, this] at e
    simp [popCode, e]
  · rw [hS] at e; simp only [List.tail_cons] at e; simp [popCode, e]
  · rw [hS] at e; simp only [List.tail_cons] at e; simp [popCode, e]

/-- Correctness of the compiler. -/
theorem sim {p : Prog} {S T : St} {n : ℕ} (h : Ev p S n T) : p.Le s →
    ∀ (M : Compiler s L 2) (e : Lab p → Fin (L + 1)) (nx : Fin (L + 1)),
      (∀ x, M (e x) = code s L p e nx x) →
        (stp M)^[n] (cf (some (e (start p))) S) = cf (some nx) T := by
  induction h with
  | skip S => intro _ M e nx hM; exact stp_go M _ _ S (hM ())
  | push k b S => intro hp M e nx hM; exact stp_push M _ _ S hp b (hM ())
  | @seq p q S T U n m h₁ h₂ ih₁ ih₂ =>
    intro hp M e nx hM
    have r₁ := ih₁ hp.1 M (fun a => e (.inl a)) (e (.inr (start q))) (fun x => hM (.inl x))
    have r₂ := ih₂ hp.2 M (fun a => e (.inr a)) nx (fun x => hM (.inr x))
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact (congrArg _ r₁).trans r₂
  | @popN k p f t S T n h _ ih =>
    intro hp M e nx hM
    have r₀ := stp_popc M _ _ _ _ S hp.1 (hM none)
    rw [h] at r₀
    rw [Function.iterate_succ_apply]
    exact (congrArg _ r₀).trans
      (ih hp.2.1 M (fun a => e (some (.inl a))) nx (fun x => hM (some (.inl x))))
  | @popF k p f t S T l n h _ ih =>
    intro hp M e nx hM
    have r₀ := stp_popc M _ _ _ _ S hp.1 (hM none)
    rw [h] at r₀
    rw [Function.iterate_succ_apply]
    exact (congrArg _ r₀).trans
      (ih hp.2.2.1 M (fun a => e (some (.inr (.inl a)))) nx (fun x => hM (some (.inr (.inl x)))))
  | @popT k p f t S T l n h _ ih =>
    intro hp M e nx hM
    have r₀ := stp_popc M _ _ _ _ S hp.1 (hM none)
    rw [h] at r₀
    rw [Function.iterate_succ_apply]
    exact (congrArg _ r₀).trans
      (ih hp.2.2.2 M (fun a => e (some (.inr (.inr a)))) nx (fun x => hM (some (.inr (.inr x)))))
  | @loopN k f t S h =>
    intro hp M e nx hM
    have r₀ := stp_popc M _ _ _ _ S hp.1 (hM none)
    rw [h] at r₀
    exact r₀
  | @loopF k f t S T U l n m h _ _ ih₁ ih₂ =>
    intro hp M e nx hM
    have r₀ := stp_popc M _ _ _ _ S hp.1 (hM none)
    rw [h] at r₀
    have r₁ := ih₁ hp.2.1 M (fun a => e (some (.inl a))) (e none) (fun x => hM (some (.inl x)))
    rw [Function.iterate_succ_apply, Nat.add_comm, Function.iterate_add_apply]
    exact (congrArg _ ((congrArg _ r₀).trans r₁)).trans (ih₂ hp M e nx hM)
  | @loopT k f t S T U l n m h _ _ ih₁ ih₂ =>
    intro hp M e nx hM
    have r₀ := stp_popc M _ _ _ _ S hp.1 (hM none)
    rw [h] at r₀
    have r₁ := ih₁ hp.2.2 M (fun a => e (some (.inr a))) (e none) (fun x => hM (some (.inr x)))
    rw [Function.iterate_succ_apply, Nat.add_comm, Function.iterate_add_apply]
    exact (congrArg _ ((congrArg _ r₀).trans r₁)).trans (ih₂ hp M e nx hM)

end Sim

/-- Stacks holding only an input string on stack `0`. -/
def one (w : List Bool) : St := fun k => if k = 0 then w else []

/-- Every structured program is realised by a machine in the `Compiler` format, with the same
running time up to one additional step. -/
theorem exists_machine (p : Prog) : ∃ (s l : ℕ) (M : Compiler s l 2), ∀ w n T,
    Ev p (one w) n T → (compile M w (n + 1)).l = none ∧ (compile M w (n + 1)).stk 0 = T 0 := by
  classical
  obtain ⟨s, hs⟩ := p.exists_le
  obtain ⟨l, hl⟩ : ∃ l, Fintype.card (Option (Lab p)) = l + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e₀ : Option (Lab p) ≃ Fin (l + 1) := Fintype.equivFinOfCardEq hl
  let e : Option (Lab p) ≃ Fin (l + 1) := e₀.trans (Equiv.swap (e₀ (some (start p))) 0)
  have he : e (some (start p)) = 0 := by simp [e]
  let M : Compiler s l 2 := fun i => match e.symm i with
    | none => .halt
    | some x => code s l p (fun a => e (some a)) (e none) x
  refine ⟨s, l, M, fun w n T h => ?_⟩
  have h₁ := sim h hs M (fun a => e (some a)) (e none) (fun x => by simp [M])
  have h₀ : (TM2.init 0 w : Cf s l) = cf (some (e (some (start p)))) (one w) := by
    rw [he]
    have : (TM2.init 0 w : Cf s l) = ⟨some 0, 0, Function.update (fun _ => []) 0 w⟩ := rfl
    rw [this, cf]
    congr 1
    funext k
    by_cases hk : k = 0
    · subst hk; simp [one]
    · have : k.1 ≠ 0 := fun h => hk (Fin.ext h)
      simp [one, Function.update_of_ne hk, this]
  have h₂ : compile M w (n + 1) = cf none T := by
    change (stp M)^[n + 1] (TM2.init 0 w) = _
    rw [Function.iterate_succ_apply', h₀, h₁]
    have : M (e none) = .halt := by simp [M]
    simp [stp, cf, TM2.step, this, TM2.stepAux]
  rw [h₂]
  exact ⟨rfl, rfl⟩

/-! ## Basic facts about runs -/

/-- `p` runs from `S` to `T` within `n` steps. -/
def Evb (p : Prog) (S : St) (n : ℕ) (T : St) : Prop := ∃ m ≤ n, Ev p S m T

theorem Ev.b {p S n T} (h : Ev p S n T) : Evb p S n T := ⟨n, le_rfl, h⟩

theorem Evb.mono {p S n m T} (h : Evb p S n T) (hn : n ≤ m) : Evb p S m T := by
  obtain ⟨k, hk, h⟩ := h; exact ⟨k, hk.trans hn, h⟩

theorem Evb.seq {p q S T U n m} (h₁ : Evb p S n T) (h₂ : Evb q T m U) :
    Evb (.seq p q) S (n + m) U := by
  obtain ⟨a, ha, h₁⟩ := h₁; obtain ⟨b, hb, h₂⟩ := h₂; exact ⟨a + b, by omega, h₁.seq h₂⟩

theorem Ev.length {p S n T} (h : Ev p S n T) (j : ℕ) : (T j).length ≤ (S j).length + n := by
  have aux : ∀ (S : St) (k : ℕ) (b : Bool) (l : List Bool), S k = b :: l →
      (Function.update S k l j).length ≤ (S j).length := by
    intro S k b l h
    by_cases hj : j = k
    · subst hj; simp [h]
    · simp [Function.update_of_ne hj]
  induction h with
  | skip S => omega
  | push k b S =>
    by_cases hj : j = k
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  | seq _ _ ih₁ ih₂ => omega
  | popN h _ ih => omega
  | popF h _ ih => have := aux _ _ _ _ h; omega
  | popT h _ ih => have := aux _ _ _ _ h; omega
  | loopN h => omega
  | loopF h _ _ ih₁ ih₂ => have := aux _ _ _ _ h; omega
  | loopT h _ _ ih₁ ih₂ => have := aux _ _ _ _ h; omega

/-- Renaming of stacks. -/
def ren (ρ : ℕ → ℕ) : Prog → Prog
  | .skip => .skip
  | .push k b => .push (ρ k) b
  | .seq p q => .seq (ren ρ p) (ren ρ q)
  | .pop k n f t => .pop (ρ k) (ren ρ n) (ren ρ f) (ren ρ t)
  | .loop k f t => .loop (ρ k) (ren ρ f) (ren ρ t)

theorem Ev.ren {p S n S'} (h : Ev p S n S') {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) :
    ∀ T : St, (∀ k, T (ρ k) = S k) → ∃ T' : St, Ev (ren ρ p) T n T' ∧ (∀ k, T' (ρ k) = S' k) ∧
      ∀ j, (∀ k, ρ k ≠ j) → T' j = T j := by
  have aux : ∀ (S T : St) (k : ℕ) (l : List Bool), (∀ k, T (ρ k) = S k) →
      (∀ i, Function.update T (ρ k) l (ρ i) = Function.update S k l i) := by
    intro S T k l h i
    by_cases hi : i = k
    · subst hi; simp
    · rw [Function.update_of_ne hi, Function.update_of_ne (fun h => hi (hρ h)), h]
  have aux' : ∀ (T : St) (k : ℕ) (l : List Bool) (j : ℕ), (∀ k, ρ k ≠ j) →
      Function.update T (ρ k) l j = T j := by
    intro T k l j hj; rw [Function.update_of_ne (hj k).symm]
  induction h with
  | skip S => intro T h; exact ⟨T, .skip T, h, fun _ _ => rfl⟩
  | push k b S =>
    intro T h
    refine ⟨_, .push (ρ k) b T, ?_, fun j hj => aux' _ _ _ _ hj⟩
    rw [h k]; exact aux _ _ _ _ h
  | seq _ _ ih₁ ih₂ =>
    intro T h
    obtain ⟨T₁, a₁, b₁, c₁⟩ := ih₁ T h
    obtain ⟨T₂, a₂, b₂, c₂⟩ := ih₂ T₁ b₁
    exact ⟨T₂, a₁.seq a₂, b₂, fun j hj => (c₂ j hj).trans (c₁ j hj)⟩
  | popN hk _ ih =>
    intro T h
    obtain ⟨T₁, a₁, b₁, c₁⟩ := ih T h
    exact ⟨T₁, .popN ((h _).trans hk) a₁, b₁, c₁⟩
  | popF hk _ ih =>
    intro T h
    obtain ⟨T₁, a₁, b₁, c₁⟩ := ih _ (aux _ _ _ _ h)
    exact ⟨T₁, .popF ((h _).trans hk) a₁, b₁, fun j hj => (c₁ j hj).trans (aux' _ _ _ _ hj)⟩
  | popT hk _ ih =>
    intro T h
    obtain ⟨T₁, a₁, b₁, c₁⟩ := ih _ (aux _ _ _ _ h)
    exact ⟨T₁, .popT ((h _).trans hk) a₁, b₁, fun j hj => (c₁ j hj).trans (aux' _ _ _ _ hj)⟩
  | loopN hk => intro T h; exact ⟨T, .loopN ((h _).trans hk), h, fun _ _ => rfl⟩
  | loopF hk _ _ ih₁ ih₂ =>
    intro T h
    obtain ⟨T₁, a₁, b₁, c₁⟩ := ih₁ _ (aux _ _ _ _ h)
    obtain ⟨T₂, a₂, b₂, c₂⟩ := ih₂ T₁ b₁
    exact ⟨T₂, .loopF ((h _).trans hk) a₁ a₂, b₂,
      fun j hj => (c₂ j hj).trans ((c₁ j hj).trans (aux' _ _ _ _ hj))⟩
  | loopT hk _ _ ih₁ ih₂ =>
    intro T h
    obtain ⟨T₁, a₁, b₁, c₁⟩ := ih₁ _ (aux _ _ _ _ h)
    obtain ⟨T₂, a₂, b₂, c₂⟩ := ih₂ T₁ b₁
    exact ⟨T₂, .loopT ((h _).trans hk) a₁ a₂, b₂,
      fun j hj => (c₂ j hj).trans ((c₁ j hj).trans (aux' _ _ _ _ hj))⟩

end OMA.TMArith

namespace OMA.TMArith

open OMA.S_wp_quantum_pcp_conjecture Turing

/-! ## Polynomial bounds -/

/-- `t` is bounded by a polynomial in `u`. -/
def Pb {α : Type} (u t : α → ℕ) : Prop := ∃ b d, ∀ a, t a ≤ b * (u a + 1) ^ d

namespace Pb

variable {α β : Type} {u v t t' : α → ℕ}

theorem mono (h : Pb u t) (h' : ∀ a, t' a ≤ t a) : Pb u t' := by
  obtain ⟨b, d, h⟩ := h; exact ⟨b, d, fun a => (h' a).trans (h a)⟩

theorem const (c : ℕ) : Pb u (fun _ => c) := ⟨c, 0, fun a => by simp⟩

theorem self : Pb u u := ⟨1, 1, fun a => by simp⟩

theorem add (h : Pb u t) (h' : Pb u t') : Pb u (fun a => t a + t' a) := by
  obtain ⟨b, d, h⟩ := h; obtain ⟨b', d', h'⟩ := h'
  refine ⟨b + b', d + d', fun a => ?_⟩
  have e1 : (u a + 1) ^ d ≤ (u a + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (u a + 1) ^ d' ≤ (u a + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul_left b e1
  have := Nat.mul_le_mul_left b' e2
  have := h a
  have := h' a
  change t a + t' a ≤ _
  rw [Nat.add_mul]; omega

theorem mul (h : Pb u t) (h' : Pb u t') : Pb u (fun a => t a * t' a) := by
  obtain ⟨b, d, h⟩ := h; obtain ⟨b', d', h'⟩ := h'
  refine ⟨b * b', d + d', fun a => ?_⟩
  calc t a * t' a ≤ (b * (u a + 1) ^ d) * (b' * (u a + 1) ^ d') := Nat.mul_le_mul (h a) (h' a)
    _ = _ := by rw [pow_add]; ring

theorem pow (h : Pb u t) (n : ℕ) : Pb u (fun a => t a ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem trans {w : α → ℕ} (h : Pb v w) (h' : Pb u v) : Pb u w := by
  obtain ⟨b, d, h⟩ := h
  exact ((const b).mul ((h'.add (const 1)).pow d)).mono h

theorem comp {w : β → ℕ} {z : β → ℕ} (f : α → β) (h : Pb z w) (h' : Pb u (fun a => z (f a))) :
    Pb u (fun a => w (f a)) := by
  obtain ⟨b, d, h⟩ := h
  exact ((const b).mul ((h'.add (const 1)).pow d)).mono fun a => h (f a)

end Pb

/-! ## Data stored in registers -/

/-- A type whose elements are stored in finitely many registers. -/
class Dat (α : Type) where
  N : ℕ
  enc : α → St
  supp : ∀ a k, N ≤ k → enc a k = []

open Dat (enc)

/-- Total length of the registers. -/
def size {α : Type} [Dat α] (a : α) : ℕ := ∑ k ∈ Finset.range (Dat.N α), (enc a k).length

section Dat

variable {α β γ δ : Type} [Dat α] [Dat β] [Dat γ] [Dat δ]

theorem len_le_size (a : α) (k : ℕ) : (enc a k).length ≤ size a := by
  by_cases hk : k < Dat.N α
  · exact Finset.single_le_sum (f := fun k => (enc a k).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hk)
  · rw [Dat.supp a k (by omega)]; simp

theorem size_le (a : α) (B : ℕ) (h : ∀ k, (enc a k).length ≤ B) : size a ≤ Dat.N α * B := by
  have := Finset.sum_le_card_nsmul (Finset.range (Dat.N α)) (fun k => (enc a k).length) B
    (fun k _ => h k)
  simpa [size] using this

theorem size_eq (a : α) (M : ℕ) (h : Dat.N α ≤ M) :
    size a = ∑ k ∈ Finset.range M, (enc a k).length := by
  refine Finset.sum_subset (Finset.range_subset_range.2 h) fun k _ hk => ?_
  rw [Dat.supp a k (by simpa using hk)]; rfl

instance : Dat (List Bool) where
  N := 1
  enc := one
  supp a k h := by have : k ≠ 0 := by omega
                   simp [one, this]

instance : Dat Bool where
  N := 1
  enc b := one [b]
  supp a k h := by have : k ≠ 0 := by omega
                   simp [one, this]

instance : Dat Unit where
  N := 0
  enc _ := fun _ => []
  supp _ _ _ := rfl

/-- Pairs are interleaved: even registers for the first, odd ones for the second component. -/
def ilv (S T : St) : St := fun k => if k % 2 = 0 then S (k / 2) else T (k / 2)

theorem ilv_even (S T : St) (k : ℕ) : ilv S T (2 * k) = S k := by simp [ilv]
theorem ilv_odd (S T : St) (k : ℕ) : ilv S T (2 * k + 1) = T k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [ilv, h1, h2]

theorem eq_ilv {S T U : St} (h1 : ∀ k, U (2 * k) = S k) (h2 : ∀ k, U (2 * k + 1) = T k) :
    U = ilv S T := by
  funext k
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [h1, ilv_even]
  · rw [h2, ilv_odd]

instance : Dat (α × β) where
  N := 2 * (Dat.N α + Dat.N β)
  enc x := ilv (enc x.1) (enc x.2)
  supp x k h := by
    unfold ilv
    split_ifs
    · exact Dat.supp _ _ (by omega)
    · exact Dat.supp _ _ (by omega)

theorem enc_pair (a : α) (b : β) : enc (a, b) = ilv (enc a) (enc b) := rfl

theorem size_pair (a : α) (b : β) : size (a, b) = size a + size b := by
  have h : ∀ M, ∑ k ∈ Finset.range (2 * M), (enc (a, b) k).length
      = ∑ k ∈ Finset.range M, (enc a k).length + ∑ k ∈ Finset.range M, (enc b k).length := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, Finset.sum_range_succ, enc_pair, ilv_even, ilv_odd]
      omega
  rw [size_eq a (Dat.N α + Dat.N β) (by omega), size_eq b (Dat.N α + Dat.N β) (by omega)]
  exact h _

@[simp] theorem size_list (l : List Bool) : size l = l.length := by
  simp [size, Dat.N, enc, one]

@[simp] theorem size_bool (b : Bool) : size b = 1 := by
  simp [size, Dat.N, enc, one]

/-! ## Polynomial-time functions between data types -/

/-- `f` is computed by a structured program in time polynomial in the size of the argument.
The program starts with the argument in its registers and all others empty, and stops with the
value in its registers and all others empty. -/
def PolyFn (f : α → β) : Prop :=
  ∃ (p : Prog) (t : α → ℕ), Pb size t ∧ ∀ a, Evb p (enc a) (t a) (enc (f a))

theorem PolyFn.of_eq {f g : α → β} (h : PolyFn f) (e : ∀ a, f a = g a) : PolyFn g :=
  (funext e : f = g) ▸ h

theorem PolyFn.size_pb {f : α → β} (h : PolyFn f) : Pb size (fun a => size (f a)) := by
  obtain ⟨p, t, ht, h⟩ := h
  refine ((Pb.const (Dat.N β)).mul (Pb.self.add ht)).mono fun a => size_le _ _ fun k => ?_
  obtain ⟨m, hm, e⟩ := h a
  have := e.length k
  have := len_le_size a k
  omega

theorem PolyFn.id : PolyFn (fun a : α => a) :=
  ⟨.skip, fun _ => 1, Pb.const 1, fun _ => (Ev.skip _).b⟩

theorem PolyFn.comp {f : β → γ} {g : α → β} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun a => f (g a)) := by
  have hs := hg.size_pb
  obtain ⟨p, t, ht, h⟩ := hf
  obtain ⟨p', t', ht', h'⟩ := hg
  exact ⟨.seq p' p, fun a => t' a + t (g a), ht'.add (Pb.comp g ht hs),
    fun a => (h' a).seq (h (g a))⟩

/-! ### Rearranging registers -/

/-- Moves stack `k` onto stack `j`, reversing it. -/
def mv (k j : ℕ) : Prog := .loop k (.push j false) (.push j true)

theorem ev_mv {k j : ℕ} (hkj : k ≠ j) (l : List Bool) : ∀ S : St, S k = l →
    Ev (mv k j) S (2 * l.length + 1)
      (Function.update (Function.update S k []) j (l.reverse ++ S j)) := by
  induction l with
  | nil =>
    intro S h
    have h0 : Function.update S k [] = S := by rw [← h]; exact Function.update_eq_self k S
    have : Function.update (Function.update S k []) j ([].reverse ++ S j) = S := by
      rw [h0]; simp
    rw [this]; exact .loopN h
  | cons b l ih =>
    intro S h
    have e1 : (Function.update S k l) j = S j := by simp [Function.update_of_ne hkj.symm]
    have hS : (Function.update (Function.update S k l) j (b :: S j)) k = l := by
      simp [Function.update_of_ne hkj]
    have h2 := ih _ hS
    have h1 := Ev.push j b (Function.update S k l)
    rw [e1] at h1
    have e : Function.update (Function.update (Function.update (Function.update S k l) j
        (b :: S j)) k []) j (l.reverse ++ (Function.update (Function.update S k l) j
          (b :: S j)) j) = Function.update (Function.update S k []) j
            ((b :: l).reverse ++ S j) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · by_cases hi' : i = k
        · subst hi'; simp [Function.update_of_ne hi]
        · simp [Function.update_of_ne hi, Function.update_of_ne hi']
    rw [e] at h2
    have hn : 2 * (b :: l).length + 1 = 1 + (2 * l.length + 1) + 1 := by
      simp only [List.length_cons]; ring
    rw [hn]
    cases b
    · exact .loopF h h1 h2
    · exact .loopT h h1 h2

/-- Moves stack `k` onto both stacks `i` and `j`, reversing it. -/
def mv2 (k i j : ℕ) : Prog :=
  .loop k (.seq (.push i false) (.push j false)) (.seq (.push i true) (.push j true))

theorem ev_mv2 {k i j : ℕ} (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) (l : List Bool) :
    ∀ S : St, S k = l → Ev (mv2 k i j) S (3 * l.length + 1)
      (Function.update (Function.update (Function.update S k []) i (l.reverse ++ S i)) j
        (l.reverse ++ S j)) := by
  induction l with
  | nil =>
    intro S h
    have : Function.update (Function.update (Function.update S k []) i ([].reverse ++ S i)) j
        ([].reverse ++ S j) = S := by
      have h0 : Function.update S k [] = S := by rw [← h]; exact Function.update_eq_self k S
      rw [h0]; simp
    rw [this]; exact .loopN h
  | cons b l ih =>
    intro S h
    let S' : St := Function.update (Function.update (Function.update S k l) i (b :: S i)) j
      (b :: S j)
    have h1 : Ev (.seq (.push i b) (.push j b)) (Function.update S k l) (1 + 1) S' := by
      have a1 := Ev.push i b (Function.update S k l)
      have a2 := Ev.push j b (Function.update (Function.update S k l) i
        (b :: Function.update S k l i))
      have a3 := a1.seq a2
      simpa [S', Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm,
        Function.update_of_ne hij.symm] using a3
    have hS : S' k = l := by simp [S', Function.update_of_ne hki, Function.update_of_ne hkj]
    have h2 := ih _ hS
    have e : Function.update (Function.update (Function.update S' k []) i (l.reverse ++ S' i)) j
        (l.reverse ++ S' j) = Function.update (Function.update (Function.update S k []) i
          ((b :: l).reverse ++ S i)) j ((b :: l).reverse ++ S j) := by
      funext r
      by_cases c1 : r = j
      · subst c1; simp [S']
      · by_cases c2 : r = i
        · subst c2; simp [S', Function.update_of_ne hij]
        · by_cases c3 : r = k
          · subst c3; simp [Function.update_of_ne c1, Function.update_of_ne c2]
          · simp [S', Function.update_of_ne c1, Function.update_of_ne c2, Function.update_of_ne c3]
    rw [e] at h2
    have hn : 3 * (b :: l).length + 1 = (1 + 1) + (3 * l.length + 1) + 1 := by
      simp only [List.length_cons]; ring
    rw [hn]
    cases b
    · exact .loopF h h1 h2
    · exact .loopT h h1 h2

/-- Empties stack `k`. -/
def clr (k : ℕ) : Prog := .loop k .skip .skip

theorem ev_clr (k : ℕ) (l : List Bool) : ∀ S : St, S k = l →
    Ev (clr k) S (2 * l.length + 1) (Function.update S k []) := by
  induction l with
  | nil =>
    intro S h
    have h0 : Function.update S k [] = S := by rw [← h]; exact Function.update_eq_self k S
    rw [h0]; exact .loopN h
  | cons b l ih =>
    intro S h
    have h2 := ih (Function.update S k l) (by simp)
    rw [Function.update_idem] at h2
    have hn : 2 * (b :: l).length + 1 = 1 + (2 * l.length + 1) + 1 := by
      simp only [List.length_cons]; ring
    rw [hn]
    cases b
    · exact .loopF h (.skip _) h2
    · exact .loopT h (.skip _) h2

def forN (p : ℕ → Prog) : ℕ → Prog
  | 0 => .skip
  | n + 1 => .seq (forN p n) (p n)

theorem evb_forN (p : ℕ → Prog) (I : ℕ → St) (c n : ℕ)
    (h : ∀ i < n, Evb (p i) (I i) c (I (i + 1))) : Evb (forN p n) (I 0) (n * c + 1) (I n) := by
  induction n with
  | zero => exact ⟨1, by omega, .skip _⟩
  | succ n ih =>
    exact ((ih fun i hi => h i (by omega)).seq (h n (by omega))).mono (by rw [Nat.succ_mul]; omega)

/-- Any fixed rearrangement (copying, dropping, permuting) of registers. -/
theorem PolyFn.rewire {f : α → β} (g : ℕ → ℕ) (hg : ∀ a j, enc (f a) j = enc a (g j)) :
    PolyFn f := by
  let M := Dat.N β
  let W := Dat.N α + ∑ j ∈ Finset.range M, (g j + 1)
  have hW : ∀ j < M, g j < W := by
    intro j hj
    have := Finset.single_le_sum (f := fun j => g j + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
    omega
  let H := M + W
  let T := H + W
  let P1 : St → ℕ → St := fun S i r => if r < i then [] else if r < W then S r else
    if H ≤ r ∧ r < H + i then (S (r - H)).reverse else []
  let P2 : St → ℕ → St := fun S j r => if r < j then S (g r) else
    if H ≤ r ∧ r < H + W then (S (r - H)).reverse else []
  let P3 : St → ℕ → St := fun S i r => if r < M then S (g r) else
    if H + i ≤ r ∧ r < H + W then (S (r - H)).reverse else []
  let cp : ℕ → Prog := fun j => .seq (mv2 (H + g j) j T) (mv T (H + g j))
  refine ⟨.seq (.seq (forN (fun i => mv i (H + i)) W) (forN cp M)) (forN (fun i => clr (H + i)) W),
    fun a => (W * (2 * size a + 1) + 1 + (M * (5 * size a + 2) + 1)) + (W * (2 * size a + 1) + 1),
    ?_, fun a => ?_⟩
  · have hs : Pb (size : α → ℕ) size := Pb.self
    exact ((((Pb.const W).mul (((Pb.const 2).mul hs).add (.const 1))).add (.const 1)).add
      (((Pb.const M).mul (((Pb.const 5).mul hs).add (.const 2))).add (.const 1))).add
      (((Pb.const W).mul (((Pb.const 2).mul hs).add (.const 1))).add (.const 1))
  · change Evb _ _ ((W * (2 * size a + 1) + 1 + (M * (5 * size a + 2) + 1)) +
      (W * (2 * size a + 1) + 1)) _
    have hl := len_le_size a
    generalize size a = z at hl
    have hS : ∀ r, W ≤ r → enc a r = [] := fun r hr => Dat.supp a r (by omega)
    have hf : enc (f a) = P3 (enc a) W := by
      funext r
      by_cases hr : r < M
      · simp [P3, hr, hg]
      · have h1 : enc (f a) r = [] := Dat.supp _ _ (by omega)
        have h2 : ¬ (H + W ≤ r ∧ r < H + W) := by omega
        simp only [P3, hr, h1, h2, if_false]
    generalize enc a = S at hl hS hf
    have h1 : Evb (forN (fun i => mv i (H + i)) W) S (W * (2 * z + 1) + 1) (P2 S 0) := by
      have := evb_forN (fun i => mv i (H + i)) (P1 S) (2 * z + 1) W (by
        intro i hi
        have e1 : P1 S i i = S i := by simp [P1, hi]
        have e2 : P1 S i (H + i) = [] := by
          have h1 : ¬ (H + i < i) := by omega
          have h2 : ¬ (H + i < W) := by omega
          simp [P1, h1, h2]
        have hev := ev_mv (k := i) (j := H + i) (by omega) (S i) (P1 S i) e1
        have he : Function.update (Function.update (P1 S i) i []) (H + i)
            ((S i).reverse ++ P1 S i (H + i)) = P1 S (i + 1) := by
          funext r
          rw [e2]
          by_cases c1 : r = H + i
          · subst c1
            have h1 : ¬ (H + i < i + 1) := by omega
            have h2 : ¬ (H + i < W) := by omega
            simp [P1, h1, h2]
          · by_cases c2 : r = i
            · subst c2; simp [P1, Function.update_of_ne c1]
            · rw [Function.update_of_ne c1, Function.update_of_ne c2]
              have h1 : (r < i + 1) = (r < i) := by apply propext; omega
              have h2 : (H ≤ r ∧ r < H + (i + 1)) = (H ≤ r ∧ r < H + i) := by
                apply propext; omega
              simp only [P1, h1, h2]
        rw [he] at hev
        exact hev.b.mono (by have := hl i; omega))
      have e0 : P1 S 0 = S := by
        funext r
        by_cases hr : r < W
        · simp [P1, hr]
        · have h2 : ¬ (H ≤ r ∧ r < H + 0) := by omega
          simp only [P1, hr, h2, if_false, Nat.not_lt_zero]
          exact (hS r (by omega)).symm
      have e1 : P1 S W = P2 S 0 := by
        funext r
        by_cases hr : r < W
        · have h2 : ¬ (H ≤ r ∧ r < H + W) := by omega
          simp only [P1, P2, hr, h2, if_true, if_false, Nat.not_lt_zero]
        · simp only [P1, P2, hr, if_false, Nat.not_lt_zero]
      rwa [e0, e1] at this
    have h2 : Evb (forN cp M) (P2 S 0) (M * (5 * z + 2) + 1) (P3 S 0) := by
      have := evb_forN cp (P2 S) (5 * z + 2) M (by
        intro j hj
        have hgj := hW j hj
        have hT : ¬ (T < j) := by omega
        have a1 : P2 S j (H + g j) = (S (g j)).reverse := by
          have h1 : ¬ (H + g j < j) := by omega
          have h2 : H ≤ H + g j ∧ H + g j < H + W := by omega
          simp only [P2, h1, h2, if_false]; simp
        have a2 : P2 S j j = [] := by
          have h2 : ¬ (H ≤ j ∧ j < H + W) := by omega
          simp [P2, h2]
        have a3 : P2 S j T = [] := by
          have h2 : ¬ (H ≤ T ∧ T < H + W) := by omega
          simp only [P2, hT, h2, if_false]
        have b1 := ev_mv2 (k := H + g j) (i := j) (j := T) (by omega) (by omega) (by omega)
          _ (P2 S j) a1
        rw [a2, a3] at b1
        have b2 := ev_mv (k := T) (j := H + g j) (by omega) (S (g j)) _
          (by simp : (Function.update (Function.update (Function.update (P2 S j) (H + g j) []) j
            ((S (g j)).reverse.reverse ++ [])) T ((S (g j)).reverse.reverse ++ [])) T = S (g j))
        have b3 := b1.seq b2
        have he : ∀ U, U = P2 S (j + 1) → Ev (cp j) (P2 S j) (3 * (S (g j)).reverse.length + 1 +
            (2 * (S (g j)).length + 1)) U → Evb (cp j) (P2 S j) (5 * z + 2) (P2 S (j + 1)) := by
          intro U hU h
          rw [← hU]
          exact h.b.mono (by have := hl (g j); rw [List.length_reverse]; omega)
        refine he _ ?_ b3
        · funext r
          have n1 : H + g j ≠ T := by omega
          have n2 : H + g j ≠ j := by omega
          have n3 : j ≠ T := by omega
          by_cases c1 : r = H + g j
          · subst c1
            have h1 : ¬ (H + g j < j + 1) := by omega
            have h2 : H ≤ H + g j ∧ H + g j < H + W := by omega
            simp only [P2, h1, h2, if_false]
            simp [Function.update_of_ne n1, Function.update_of_ne n2]
          · by_cases c2 : r = T
            · subst c2
              have h1 : ¬ (T < j + 1) := by omega
              have h2 : ¬ (H ≤ T ∧ T < H + W) := by omega
              simp only [P2, h1, h2, if_false]
              simp [Function.update_of_ne c1]
            · by_cases c3 : r = j
              · subst c3
                simp [P2, Function.update_of_ne c1, Function.update_of_ne c2]
              · rw [Function.update_of_ne c1, Function.update_of_ne c2, Function.update_of_ne c2,
                  Function.update_of_ne c3, Function.update_of_ne c1]
                have h1 : (r < j + 1) = (r < j) := by apply propext; omega
                simp only [P2, h1]
        )
      have e : P2 S M = P3 S 0 := by funext r; simp [P2, P3]
      rwa [e] at this
    have h3 : Evb (forN (fun i => clr (H + i)) W) (P3 S 0) (W * (2 * z + 1) + 1) (P3 S W) :=
      evb_forN (fun i => clr (H + i)) (P3 S) (2 * z + 1) W (by
        intro i hi
        have a1 : P3 S i (H + i) = (S i).reverse := by
          have h1 : ¬ (H + i < M) := by omega
          have h2 : H + i ≤ H + i ∧ H + i < H + W := by omega
          simp only [P3, h1, h2, if_false]; simp
        have hev := ev_clr (H + i) _ (P3 S i) a1
        have he : Function.update (P3 S i) (H + i) [] = P3 S (i + 1) := by
          funext r
          by_cases c1 : r = H + i
          · subst c1
            have h1 : ¬ (H + i < M) := by omega
            have h2 : ¬ (H + (i + 1) ≤ H + i ∧ H + i < H + W) := by omega
            simp only [P3, h1, h2, if_false]; simp
          · rw [Function.update_of_ne c1]
            have h1 : (H + (i + 1) ≤ r ∧ r < H + W) = (H + i ≤ r ∧ r < H + W) := by
              apply propext; omega
            simp only [P3, h1]
        rw [he] at hev
        exact hev.b.mono (by have := hl i; rw [List.length_reverse]; omega))
    rw [hf]
    exact (h1.seq h2).seq h3

theorem PolyFn.fst : PolyFn (fun x : α × β => x.1) :=
  .rewire (fun j => 2 * j) fun x j => (ilv_even (enc x.1) (enc x.2) j).symm

theorem PolyFn.snd : PolyFn (fun x : α × β => x.2) :=
  .rewire (fun j => 2 * j + 1) fun x j => (ilv_odd (enc x.1) (enc x.2) j).symm

theorem dbl_inj : Function.Injective (fun k => 2 * k) := fun a b h => by simp only at h; omega
theorem dbl1_inj : Function.Injective (fun k => 2 * k + 1) := fun a b h => by simp only at h; omega

theorem evb_even {p : Prog} {S S' T : St} {n : ℕ} (h : Evb p S n S') :
    Evb (ren (fun k => 2 * k) p) (ilv S T) n (ilv S' T) := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨U, h1, h2, h3⟩ := h.ren dbl_inj (ilv S T) (fun k => ilv_even S T k)
  refine ⟨m, hm, ?_⟩
  rwa [← eq_ilv (U := U) h2 fun k => (h3 (2 * k + 1) (fun j => by omega)).trans (ilv_odd ..)]

theorem evb_odd {p : Prog} {S T T' : St} {n : ℕ} (h : Evb p T n T') :
    Evb (ren (fun k => 2 * k + 1) p) (ilv S T) n (ilv S T') := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨U, h1, h2, h3⟩ := h.ren dbl1_inj (ilv S T) (fun k => ilv_odd S T k)
  refine ⟨m, hm, ?_⟩
  rwa [← eq_ilv (U := U) (fun k => (h3 (2 * k) (fun j => by omega)).trans (ilv_even ..)) h2]

theorem PolyFn.pair {f : α → β} {g : α → γ} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun a => (f a, g a)) := by
  have hd : PolyFn (fun a : α => (a, a)) := .rewire (fun j => j / 2) fun a j => by
    change ilv (enc a) (enc a) j = _
    simp [ilv]
  obtain ⟨p, t, ht, h⟩ := hf
  obtain ⟨q, u, hu, h'⟩ := hg
  obtain ⟨r, v, hv, hr⟩ := hd
  exact ⟨.seq (.seq r (ren (fun k => 2 * k) p)) (ren (fun k => 2 * k + 1) q),
    fun a => v a + t a + u a, (hv.add ht).add hu,
    fun a => ((hr a).seq (evb_even (h a))).seq (evb_odd (h' a))⟩

/-! ### Case distinction and folds over a bit string -/

theorem ilv_update_zero (l l' : List Bool) (T : St) :
    Function.update (ilv (enc l) T) 0 l' = ilv (enc l') T := by
  refine eq_ilv (fun k => ?_) (fun k => ?_)
  · by_cases hk : k = 0
    · subst hk; simp [enc, one]
    · rw [Function.update_of_ne (by omega), ilv_even]; simp [enc, one, hk]
  · rw [Function.update_of_ne (by omega), ilv_odd]

theorem ilv_zero (l : List Bool) (T : St) : ilv (enc l) T 0 = l := by simp [ilv, enc, one]

theorem PolyFn.casesList {n f t : List Bool × β → γ} (hn : PolyFn n) (hf : PolyFn f)
    (ht : PolyFn t) : PolyFn (fun x : List Bool × β => match x.1 with
      | [] => n x
      | false :: l => f (l, x.2)
      | true :: l => t (l, x.2)) := by
  obtain ⟨p, a, ha, h₁⟩ := hn
  obtain ⟨q, b, hb, h₂⟩ := hf
  obtain ⟨r, c, hc, h₃⟩ := ht
  have hs : Pb (size : List Bool × β → ℕ) (fun x => size (x.1.tail, x.2)) :=
    Pb.self.mono fun x => by
      obtain ⟨l, y⟩ := x
      simp only [size_pair, size_list, List.length_tail]; omega
  refine ⟨.pop 0 p q r, fun x => a x + b (x.1.tail, x.2) + c (x.1.tail, x.2) + 1,
    ((ha.add (hb.comp _ hs)).add (hc.comp _ hs)).add (.const 1), fun x => ?_⟩
  obtain ⟨l, y⟩ := x
  rcases l with _ | ⟨_ | _, l⟩
  · obtain ⟨m, hm, h⟩ := h₁ ([], y)
    exact ⟨m + 1, by dsimp only; omega, .popN (ilv_zero _ _) h⟩
  · obtain ⟨m, hm, h⟩ := h₂ (l, y)
    refine ⟨m + 1, by simp only [List.tail_cons]; omega, .popF (ilv_zero _ _) ?_⟩
    simp only [enc_pair]; rw [ilv_update_zero]; exact h
  · obtain ⟨m, hm, h⟩ := h₃ (l, y)
    refine ⟨m + 1, by simp only [List.tail_cons]; omega, .popT (ilv_zero _ _) ?_⟩
    simp only [enc_pair]; rw [ilv_update_zero]; exact h

/-- Primitive fold: iterate `g b` for the bits `b` of a string. The sizes of the intermediate
states must be polynomially bounded. -/
theorem PolyFn.fold₀ {l : α → List Bool} {i : α → β} {g : Bool → β → β} (hl : PolyFn l)
    (hi : PolyFn i) (hg : ∀ b, PolyFn (g b)) {c : α → ℕ} (hc : Pb size c)
    (hb : ∀ a l', l' <+: l a → size (l'.foldl (fun s b => g b s) (i a)) ≤ c a) :
    PolyFn (fun a => (l a).foldl (fun s b => g b s) (i a)) := by
  obtain ⟨p, t, ⟨b₀, d₀, ht⟩, h₀⟩ := hg false
  obtain ⟨q, u, ⟨b₁, d₁, hu⟩, h₁⟩ := hg true
  let τ : ℕ → ℕ := fun z => b₀ * (z + 1) ^ d₀ + b₁ * (z + 1) ^ d₁ + 1
  have key : ∀ (z : ℕ) (w : List Bool) (s : β),
      (∀ l', l' <+: w → size (l'.foldl (fun s b => g b s) s) ≤ z) →
      Evb (.loop 0 (ren (fun k => 2 * k + 1) p) (ren (fun k => 2 * k + 1) q))
        (enc (w, s)) (w.length * τ z + 1) (enc (([] : List Bool), w.foldl (fun s b => g b s) s)) := by
    intro z w
    induction w with
    | nil => intro s _; exact ⟨1, by simp, .loopN (ilv_zero _ _)⟩
    | cons b w ih =>
      intro s hs
      have hz : size s ≤ z := hs [] (List.nil_prefix)
      have hw := ih (g b s) fun l' hl' => hs (b :: l') (by simpa using hl')
      obtain ⟨m, hm, e⟩ := hw
      have e1 : b₀ * (size s + 1) ^ d₀ ≤ b₀ * (z + 1) ^ d₀ := by gcongr
      have e2 : b₁ * (size s + 1) ^ d₁ ≤ b₁ * (z + 1) ^ d₁ := by gcongr
      have hτ : τ z = b₀ * (z + 1) ^ d₀ + b₁ * (z + 1) ^ d₁ + 1 := rfl
      cases b
      · obtain ⟨m', hm', e'⟩ := evb_odd (S := enc w) (h₀ s)
        refine ⟨m' + m + 1, ?_, .loopF (ilv_zero _ _) ?_ e⟩
        · have := ht s
          rw [List.length_cons, Nat.succ_mul]; omega
        · simp only [enc_pair]; rw [ilv_update_zero]; exact e'
      · obtain ⟨m', hm', e'⟩ := evb_odd (S := enc w) (h₁ s)
        refine ⟨m' + m + 1, ?_, .loopT (ilv_zero _ _) ?_ e⟩
        · have := hu s
          rw [List.length_cons, Nat.succ_mul]; omega
        · simp only [enc_pair]; rw [ilv_update_zero]; exact e'
  have hlen : Pb size (fun a => (l a).length) := hl.size_pb.mono fun a => by simp
  obtain ⟨r, v, hv, hr⟩ := hl.pair hi
  have hmain : PolyFn (fun a => (([] : List Bool), (l a).foldl (fun s b => g b s) (i a))) := by
    refine ⟨.seq r _, fun a => v a + ((l a).length * τ (c a) + 1), ?_,
      fun a => (hr a).seq (key (c a) (l a) (i a) (hb a))⟩
    have hc1 := hc.add (.const 1)
    exact hv.add ((hlen.mul ((((Pb.const b₀).mul (hc1.pow d₀)).add
      ((Pb.const b₁).mul (hc1.pow d₁))).add (.const 1))).add (.const 1))
  exact PolyFn.snd.comp hmain

theorem PolyFn.cons (b : Bool) : PolyFn (fun l : List Bool => b :: l) := by
  refine ⟨.push 0 b, fun _ => 1, .const 1, fun l => ⟨1, le_rfl, ?_⟩⟩
  have h := Ev.push 0 b (enc l)
  convert h using 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [enc, one]
  · simp [enc, one, hk]

end Dat

end OMA.TMArith

namespace OMA.TMArith

open OMA.S_wp_quantum_pcp_conjecture Turing

open Dat (enc)

/-- The bridge: polynomial-time string functions in the sense of `PolyFn` are computed by
`Compiler` machines in polynomial time. -/
theorem polyComputes_of_polyFn {X : Type} {P : X → Prop} {f g : X → List Bool}
    {F : List Bool → List Bool} (hF : PolyFn F) (h : ∀ x, P x → F (f x) = g x) :
    PolyComputes P f g := by
  obtain ⟨p, t, ⟨b, d, ht⟩, hp⟩ := hF
  obtain ⟨s, l, M, hM⟩ := exists_machine p
  refine ⟨s, l, 2, b + 1, d, M, by omega, fun x hx => ?_⟩
  obtain ⟨m, hm, e⟩ := hp (f x)
  have h1 := ht (f x)
  rw [size_list] at h1
  have h2 : 1 ≤ ((f x).length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  obtain ⟨u, v⟩ := hM (f x) m _ e
  refine ⟨m + 1, by rw [Nat.succ_mul]; omega, u, v.trans ?_⟩
  rw [h x hx]; rfl

namespace PolyFn

variable {α β γ δ : Type} [Dat α] [Dat β] [Dat γ] [Dat δ]

/-! ### Derived closure rules -/

/-- Reading the value at another type with the same register contents costs nothing. -/
theorem ofEnc {f : α → β} {g : α → γ} (hf : PolyFn f) (h : ∀ a, enc (g a) = enc (f a)) :
    PolyFn g := by
  obtain ⟨p, t, ht, hp⟩ := hf
  exact ⟨p, t, ht, fun a => (h a).symm ▸ hp a⟩

theorem nil : PolyFn (fun _ : α => ([] : List Bool)) :=
  .rewire (fun j => Dat.N α + j) fun a j => by
    rw [Dat.supp a _ (by omega)]; simp [enc, one]

theorem str (w : List Bool) : PolyFn (fun _ : α => w) := by
  induction w with
  | nil => exact nil
  | cons b w ih => exact (PolyFn.cons b).comp ih

theorem bool (b : Bool) : PolyFn (fun _ : α => b) := (str [b]).ofEnc fun _ => rfl

theorem caseL {l : α → List Bool} {n : α → γ} {c : Bool → List Bool × α → γ} (hl : PolyFn l)
    (hn : PolyFn n) (hc : ∀ b, PolyFn (c b)) :
    PolyFn (fun a => match l a with
      | [] => n a
      | b :: t => c b (t, a)) := by
  refine ((casesList (hn.comp .snd) (hc false) (hc true)).comp (hl.pair .id)).of_eq fun a => ?_
  dsimp only
  rcases l a with _ | ⟨_ | _, t⟩ <;> rfl

theorem ite {c : α → Bool} {f g : α → β} (hc : PolyFn c) (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun a => if c a = true then f a else g a) := by
  have hc' : PolyFn (fun a => [c a]) := hc.ofEnc fun _ => rfl
  refine (caseL (n := g) (c := fun b x => if b = true then f x.2 else g x.2) hc' hg
    fun b => ?_).of_eq fun a => rfl
  cases b
  · exact hg.comp .snd
  · exact hf.comp .snd

theorem consB {b : α → Bool} {l : α → List Bool} (hb : PolyFn b) (hl : PolyFn l) :
    PolyFn (fun a => b a :: l a) :=
  (hb.ite ((PolyFn.cons true).comp hl) ((PolyFn.cons false).comp hl)).of_eq fun a => by
    cases b a <;> rfl

theorem bool1 (g : Bool → Bool) {u : α → Bool} (hu : PolyFn u) : PolyFn (fun a => g (u a)) :=
  (hu.ite (bool (g true)) (bool (g false))).of_eq fun a => by cases u a <;> rfl

theorem bool2 (g : Bool → Bool → Bool) {u v : α → Bool} (hu : PolyFn u) (hv : PolyFn v) :
    PolyFn (fun a => g (u a) (v a)) :=
  (hu.ite (hv.bool1 (g true)) (hv.bool1 (g false))).of_eq fun a => by cases u a <;> rfl

theorem bool3 (g : Bool → Bool → Bool → Bool) {u v w : α → Bool} (hu : PolyFn u) (hv : PolyFn v)
    (hw : PolyFn w) : PolyFn (fun a => g (u a) (v a) (w a)) :=
  (hu.ite (hv.bool2 (g true) hw) (hv.bool2 (g false) hw)).of_eq fun a => by cases u a <;> rfl

/-- Fold with parameters: each step may increase the size of the state by an amount polynomial in
the size of the parameters. -/
theorem foldl {l : α → List Bool} {i : α → β} {f : Bool → α × β → β} (hl : PolyFn l)
    (hi : PolyFn i) (hf : ∀ b, PolyFn (f b)) {c : α → ℕ} (hc : Pb size c)
    (hg : ∀ b a s, size (f b (a, s)) ≤ size s + c a) :
    PolyFn (fun a => (l a).foldl (fun s b => f b (a, s)) (i a)) := by
  have e : ∀ a w s, List.foldl (fun (x : α × β) b => (x.1, f b x)) (a, s) w
      = (a, w.foldl (fun s b => f b (a, s)) s) := by
    intro a w
    induction w with
    | nil => intro s; rfl
    | cons b w ih => intro s; exact ih _
  have hb : ∀ (a : α) (w : List Bool) (s : β), size (w.foldl (fun s b => f b (a, s)) s) ≤ size s + w.length * c a := by
    intro a w
    induction w with
    | nil => intro s; simp
    | cons b w ih =>
      intro s
      have h1 := ih (f b (a, s))
      have h2 := hg b a s
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]; omega
  have hlen : Pb size (fun a => (l a).length) := hl.size_pb.mono fun a => by simp
  have := fold₀ (β := α × β) (g := fun b x => (x.1, f b x)) hl (PolyFn.id.pair hi)
    (fun b => PolyFn.fst.pair (hf b))
    (c := fun a => size a + (size (i a) + (l a).length * c a))
    (Pb.self.add (hi.size_pb.add (hlen.mul hc))) (fun a w hw => by
      rw [e, size_pair]
      have h1 := hb a w (i a)
      have h2 : w.length * c a ≤ (l a).length * c a := Nat.mul_le_mul_right _ hw.length_le
      omega)
  exact (PolyFn.snd.comp this).of_eq fun a => by rw [e]

theorem reverse {l : α → List Bool} (hl : PolyFn l) : PolyFn (fun a => (l a).reverse) := by
  have h := foldl (f := fun b (x : α × List Bool) => b :: x.2) hl nil
    (fun b => (PolyFn.cons b).comp .snd) (.const 1) (fun b a s => by simp)
  refine h.of_eq fun a => ?_
  have : ∀ w s : List Bool, w.foldl (fun s b => b :: s) s = w.reverse ++ s := by
    intro w; induction w with
    | nil => intro s; rfl
    | cons b w ih => intro s; simp [ih]
  simp [this (l a) []]

theorem append {l m : α → List Bool} (hl : PolyFn l) (hm : PolyFn m) :
    PolyFn (fun a => l a ++ m a) := by
  have h := foldl (f := fun b (x : α × List Bool) => b :: x.2) hl.reverse hm
    (fun b => (PolyFn.cons b).comp .snd) (.const 1) (fun b a s => by simp)
  refine h.of_eq fun a => ?_
  have : ∀ w s : List Bool, w.foldl (fun s b => b :: s) s = w.reverse ++ s := by
    intro w; induction w with
    | nil => intro s; rfl
    | cons b w ih => intro s; simp [ih]
  simp [this (l a).reverse (m a)]

end PolyFn

/-! ## Natural numbers: little-endian binary, no leading zeros -/

instance : Dat ℕ where
  N := 1
  enc n := one n.bits
  supp a k h := by have : k ≠ 0 := by omega
                   simp [one, this]

theorem size_nat (n : ℕ) : size n = n.size := by
  rw [← Nat.size_eq_bits_len]; exact size_list n.bits

theorem size_nat_le {n k : ℕ} : size n ≤ k ↔ n < 2 ^ k := by rw [size_nat, Nat.size_le]

theorem lt_two_pow_size (n : ℕ) : n < 2 ^ size n := size_nat_le.1 le_rfl

/-- Value of a bit string, most significant bit first. -/
def mval (l : List Bool) : ℕ := l.foldl (fun n b => Nat.bit b n) 0

theorem foldl_bit (l : List Bool) : ∀ m, l.foldl (fun n b => Nat.bit b n) m
    = m * 2 ^ l.length + mval l := by
  induction l with
  | nil => intro m; simp [mval]
  | cons b l ih =>
    intro m
    have h1 := ih (Nat.bit b m)
    have h2 := ih (Nat.bit b 0)
    simp only [mval, List.foldl_cons, List.length_cons] at h1 h2 ⊢
    rw [h1, h2]
    simp only [Nat.bit_val, pow_succ]; ring

theorem mval_cons (b : Bool) (l : List Bool) : mval (b :: l) = b.toNat * 2 ^ l.length + mval l := by
  have := foldl_bit l (Nat.bit b 0)
  simpa [mval, Nat.bit_val] using this

theorem mval_lt (l : List Bool) : mval l < 2 ^ l.length := by
  induction l with
  | nil => simp [mval]
  | cons b l ih =>
    rw [mval_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem mval_append (l : List Bool) (b : Bool) : mval (l ++ [b]) = Nat.bit b (mval l) := by
  simp [mval]

theorem mval_bits (n : ℕ) : mval n.bits.reverse = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [mval]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.reverse_cons, mval_append, ih]

namespace PolyFn

variable {α β γ δ : Type} [Dat α] [Dat β] [Dat γ] [Dat δ]

theorem bits {f : α → ℕ} (hf : PolyFn f) : PolyFn (fun a => (f a).bits) := hf.ofEnc fun _ => rfl

theorem ofBits {f : α → ℕ} (hf : PolyFn (fun a => (f a).bits)) : PolyFn f := hf.ofEnc fun _ => rfl

theorem zero : PolyFn (fun _ : α => 0) := ofBits (nil.of_eq fun _ => by simp)

theorem div2 {f : α → ℕ} (hf : PolyFn f) : PolyFn (fun a => (f a).div2) := by
  refine ofBits ((caseL (c := fun _ x => x.1) hf.bits nil fun _ => .fst).of_eq fun a => ?_)
  rw [Nat.div2_bits_eq_tail]
  cases (f a).bits <;> rfl

theorem bodd {f : α → ℕ} (hf : PolyFn f) : PolyFn (fun a => (f a).bodd) := by
  refine (caseL (c := fun b _ => b) hf.bits (bool false) fun b => bool b).of_eq fun a => ?_
  rw [Nat.bodd_eq_bits_head]
  cases (f a).bits <;> rfl

theorem isZero {f : α → ℕ} (hf : PolyFn f) : PolyFn (fun a => decide (f a = 0)) := by
  refine (caseL (c := fun _ _ => false) hf.bits (bool true) fun b => bool false).of_eq fun a => ?_
  generalize f a = n
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h _ =>
    rw [Nat.bits_append_bit n b h]
    have : Nat.bit b n ≠ 0 := by
      rw [Ne, Nat.bit_eq_zero_iff]; rintro ⟨h1, h2⟩; have := h h1; rw [h2] at this; simp at this
    simp [this]

theorem bit {b : α → Bool} {f : α → ℕ} (hb : PolyFn b) (hf : PolyFn f) :
    PolyFn (fun a => Nat.bit (b a) (f a)) := by
  have hz : PolyFn (fun a => !(b a) && decide (f a = 0)) :=
    hb.bool2 (fun x y => !x && y) hf.isZero
  refine ofBits ((hz.ite nil (hb.consB hf.bits)).of_eq fun a => ?_)
  generalize b a = b; generalize f a = n
  by_cases h : n = 0 → b = true
  · rw [Nat.bits_append_bit n b h]
    have : (!b && decide (n = 0)) = false := by
      by_cases hn : n = 0
      · simp [h hn]
      · simp [hn]
    rw [this]; rfl
  · push Not at h
    obtain ⟨rfl, h⟩ := h
    have : b = false := by simpa using h
    subst this; simp

theorem size_bit_le (b : Bool) (n : ℕ) : size (Nat.bit b n) ≤ size n + 1 := by
  rw [size_nat_le, pow_succ, Nat.bit_val]
  have := lt_two_pow_size n
  cases b <;> simp <;> omega

theorem mval {l : α → List Bool} (hl : PolyFn l) : PolyFn (fun a => mval (l a)) :=
  foldl (f := fun b (x : α × ℕ) => Nat.bit b x.2) hl zero (fun b => (bool b).bit .snd) (.const 1)
    (fun b _ s => size_bit_le b s)

end PolyFn

/-! ### Ripple-carry addition and subtraction -/

/-- One step of a bitwise automaton with carry reading `x` and `y` from the low end.
The state is `(x, y, carry, output)`, the output being most significant bit first. -/
def ripStep (dg cy : Bool → Bool → Bool → Bool) (s : ℕ × ℕ × Bool × List Bool) :
    ℕ × ℕ × Bool × List Bool :=
  (s.1.div2, s.2.1.div2, cy s.1.bodd s.2.1.bodd s.2.2.1,
    dg s.1.bodd s.2.1.bodd s.2.2.1 :: s.2.2.2)

def rip (dg cy : Bool → Bool → Bool → Bool) (l : List Bool) (s : ℕ × ℕ × Bool × List Bool) :
    ℕ × ℕ × Bool × List Bool :=
  l.foldl (fun s _ => ripStep dg cy s) s

theorem size_div2_le (n : ℕ) : size n.div2 ≤ size n := by
  rw [size_nat_le, Nat.div2_val]
  have := lt_two_pow_size n
  omega

theorem PolyFn.rip {α : Type} [Dat α] (dg cy : Bool → Bool → Bool → Bool) {x y : α → ℕ}
    (hx : PolyFn x) (hy : PolyFn y) : PolyFn (fun a =>
      rip dg cy ((x a).bits ++ (y a).bits) (x a, y a, false, [])) := by
  have h1 : PolyFn (fun p : α × (ℕ × ℕ × Bool × List Bool) => p.2.1) := PolyFn.fst.comp .snd
  have h2 : PolyFn (fun p : α × (ℕ × ℕ × Bool × List Bool) => p.2.2.1) :=
    PolyFn.fst.comp (PolyFn.snd.comp .snd)
  have h3 : PolyFn (fun p : α × (ℕ × ℕ × Bool × List Bool) => p.2.2.2.1) :=
    PolyFn.fst.comp (PolyFn.snd.comp (PolyFn.snd.comp .snd))
  have h4 : PolyFn (fun p : α × (ℕ × ℕ × Bool × List Bool) => p.2.2.2.2) :=
    PolyFn.snd.comp (PolyFn.snd.comp (PolyFn.snd.comp .snd))
  refine foldl (f := fun _ (p : α × (ℕ × ℕ × Bool × List Bool)) => ripStep dg cy p.2)
    (hx.bits.append hy.bits) (hx.pair (hy.pair ((bool false).pair nil)))
    (fun _ => h1.div2.pair (h2.div2.pair ((bool3 cy h1.bodd h2.bodd h3).pair
      ((bool3 dg h1.bodd h2.bodd h3).consB h4)))) (.const 1) (fun _ _ s => ?_)
  obtain ⟨x, y, c, o⟩ := s
  have := size_div2_le x
  have := size_div2_le y
  simp only [ripStep, size_pair, size_bool, size_list, List.length_cons]; omega

theorem rip_zero (dg cy) (l : List Bool) : ∀ s, s.1 < 2 ^ l.length → s.2.1 < 2 ^ l.length →
    (rip dg cy l s).1 = 0 ∧ (rip dg cy l s).2.1 = 0 := by
  induction l with
  | nil => intro s h1 h2; simp at h1 h2; exact ⟨h1, h2⟩
  | cons b l ih =>
    intro s h1 h2
    rw [List.length_cons, pow_succ] at h1 h2
    exact ih (ripStep dg cy s) (by simp only [ripStep, Nat.div2_val]; omega)
      (by simp only [ripStep, Nat.div2_val]; omega)

theorem rip_zero' (dg cy) (x y : ℕ) (c : Bool) (o : List Bool) :
    (rip dg cy (x.bits ++ y.bits) (x, y, c, o)).1 = 0 ∧
      (rip dg cy (x.bits ++ y.bits) (x, y, c, o)).2.1 = 0 := by
  have hx : x.bits.length = size x := (size_list x.bits).symm
  have hy : y.bits.length = size y := (size_list y.bits).symm
  apply rip_zero
  · rw [List.length_append, hx]
    exact (lt_two_pow_size x).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [List.length_append, hy]
    exact (lt_two_pow_size y).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem bodd_div2 (n : ℕ) : n = 2 * n.div2 + n.bodd.toNat := by
  have := Nat.bodd_add_div2 n; omega

def xor3 (a b c : Bool) : Bool := (a ^^ b) ^^ c
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def bor (a b c : Bool) : Bool := (!a && (b || c)) || (b && c)

theorem add_inv (l : List Bool) : ∀ s : ℕ × ℕ × Bool × List Bool,
    mval (rip xor3 maj l s).2.2.2 + 2 ^ (rip xor3 maj l s).2.2.2.length *
      ((rip xor3 maj l s).1 + (rip xor3 maj l s).2.1 + (rip xor3 maj l s).2.2.1.toNat)
    = mval s.2.2.2 + 2 ^ s.2.2.2.length * (s.1 + s.2.1 + s.2.2.1.toNat) := by
  induction l with
  | nil => intro s; rfl
  | cons b l ih =>
    intro s
    refine (ih (ripStep xor3 maj s)).trans ?_
    obtain ⟨x, y, c, o⟩ := s
    have hx := bodd_div2 x
    have hy := bodd_div2 y
    simp only [ripStep, mval_cons, List.length_cons, pow_succ]
    generalize x.div2 = x' at *
    generalize y.div2 = y' at *
    generalize x.bodd = p at *
    generalize y.bodd = q at *
    subst hx hy
    cases p <;> cases q <;> cases c <;> simp [xor3, maj] <;> ring

theorem sub_inv (l : List Bool) : ∀ s : ℕ × ℕ × Bool × List Bool,
    (mval (rip xor3 bor l s).2.2.2 : ℤ) + 2 ^ (rip xor3 bor l s).2.2.2.length *
      ((rip xor3 bor l s).1 - (rip xor3 bor l s).2.1 - (rip xor3 bor l s).2.2.1.toNat)
    = mval s.2.2.2 + 2 ^ s.2.2.2.length * ((s.1 : ℤ) - s.2.1 - s.2.2.1.toNat) := by
  induction l with
  | nil => intro s; rfl
  | cons b l ih =>
    intro s
    refine (ih (ripStep xor3 bor s)).trans ?_
    obtain ⟨x, y, c, o⟩ := s
    have hx := bodd_div2 x
    have hy := bodd_div2 y
    simp only [ripStep, mval_cons, List.length_cons, pow_succ]
    generalize x.div2 = x' at *
    generalize y.div2 = y' at *
    generalize x.bodd = p at *
    generalize y.bodd = q at *
    subst hx hy
    cases p <;> cases q <;> cases c <;> simp [xor3, bor] <;> ring

theorem add_eq (x y : ℕ) :
    mval ((rip xor3 maj (x.bits ++ y.bits) (x, y, false, [])).2.2.1 ::
      (rip xor3 maj (x.bits ++ y.bits) (x, y, false, [])).2.2.2) = x + y := by
  have h := add_inv (x.bits ++ y.bits) (x, y, false, [])
  obtain ⟨h1, h2⟩ := rip_zero' xor3 maj x y false []
  rw [h1, h2] at h
  rw [mval_cons]
  simp [mval] at h
  simp only [mval]
  linarith

theorem sub_eq (x y : ℕ) :
    (rip xor3 bor (x.bits ++ y.bits) (x, y, false, [])).2.2.1 = decide (x < y) ∧
    (y ≤ x → mval (rip xor3 bor (x.bits ++ y.bits) (x, y, false, [])).2.2.2 = x - y) := by
  have h := sub_inv (x.bits ++ y.bits) (x, y, false, [])
  obtain ⟨h1, h2⟩ := rip_zero' xor3 bor x y false []
  rw [h1, h2] at h
  generalize rip xor3 bor (x.bits ++ y.bits) (x, y, false, []) = r at h ⊢
  obtain ⟨x', y', c, o⟩ := r
  have hlt := mval_lt o
  have hlt' : (mval o : ℤ) < 2 ^ o.length := by exact_mod_cast hlt
  have h0 : mval [] = 0 := rfl
  simp only [h0, List.length_nil] at h ⊢
  cases c
  · simp at h
    have : y ≤ x := by omega
    refine ⟨by simp [this], fun _ => by omega⟩
  · simp at h
    have : x < y := by omega
    refine ⟨by simp [this], fun h' => by omega⟩

namespace PolyFn

variable {α β γ δ : Type} [Dat α] [Dat β] [Dat γ] [Dat δ]

theorem add {x y : α → ℕ} (hx : PolyFn x) (hy : PolyFn y) : PolyFn (fun a => x a + y a) := by
  have h := PolyFn.rip xor3 maj hx hy
  have h1 := PolyFn.snd.comp (PolyFn.snd.comp h)
  exact ((PolyFn.fst.comp h1).consB (PolyFn.snd.comp h1)).mval.of_eq fun a => add_eq _ _

theorem lt {x y : α → ℕ} (hx : PolyFn x) (hy : PolyFn y) :
    PolyFn (fun a => decide (x a < y a)) := by
  have h1 := PolyFn.snd.comp (PolyFn.snd.comp (PolyFn.rip xor3 bor hx hy))
  exact (PolyFn.fst.comp h1).of_eq fun a => (sub_eq _ _).1

theorem le {x y : α → ℕ} (hx : PolyFn x) (hy : PolyFn y) :
    PolyFn (fun a => decide (x a ≤ y a)) :=
  ((hy.lt hx).bool1 Bool.not).of_eq fun a => by
    rw [← decide_not]; exact decide_eq_decide.2 not_lt

theorem sub {x y : α → ℕ} (hx : PolyFn x) (hy : PolyFn y) : PolyFn (fun a => x a - y a) := by
  have h1 := PolyFn.snd.comp (PolyFn.snd.comp (PolyFn.rip xor3 bor hx hy))
  refine ((hx.lt hy).ite zero (PolyFn.snd.comp h1).mval).of_eq fun a => ?_
  by_cases h : x a < y a
  · simp [h]; omega
  · simp only [h, decide_false]
    exact (sub_eq _ _).2 (by omega)

/-! ### Multiplication (Horner scheme) -/

theorem mul {x y : α → ℕ} (hx : PolyFn x) (hy : PolyFn y) : PolyFn (fun a => x a * y a) := by
  have hs : PolyFn (fun p : (α × ℕ) => Nat.bit false p.2) := (bool false).bit .snd
  refine (foldl (f := fun b (p : α × ℕ) => if b = true then Nat.bit false p.2 + x p.1
      else Nat.bit false p.2) hy.bits.reverse zero (fun b => ?_)
    (c := fun a => size (x a) + 2) (hx.size_pb.add (.const 2)) (fun b a s => ?_)).of_eq fun a => ?_
  · cases b
    · exact hs
    · exact hs.add (hx.comp .fst)
  · have h1 := lt_two_pow_size s
    have h2 := lt_two_pow_size (x a)
    have e : (2 : ℕ) ^ (size s + (size (x a) + 2)) = 4 * (2 ^ size s * 2 ^ size (x a)) := by
      rw [pow_add, pow_add]; ring
    have hle : Nat.bit false s + x a < 2 ^ (size s + (size (x a) + 2)) := by
      rw [e, Nat.bit_val]
      simp only [Bool.toNat_false]
      nlinarith
    rw [size_nat_le]
    cases b
    · simp only [Bool.false_eq_true, if_false]; omega
    · simpa using hle
  · have : ∀ (l : List Bool) (m : ℕ), l.foldl (fun s b => if b = true then Nat.bit false s + x a
        else Nat.bit false s) (x a * m) = x a * l.foldl (fun n b => Nat.bit b n) m := by
      intro l
      induction l with
      | nil => intro m; rfl
      | cons b l ih =>
        intro m
        rw [List.foldl_cons, List.foldl_cons, ← ih]
        congr 1
        cases b <;> simp [Nat.bit_val] <;> ring
    have h := this (y a).bits.reverse 0
    rw [Nat.mul_zero] at h
    exact h.trans (congrArg _ (mval_bits (y a)))

end PolyFn

/-! ### Encoding and parsing of natural numbers -/

theorem encodeNat_eq (n : ℕ) :
    encodeNat n = n.bits.flatMap (fun b => [true, b]) ++ [false] := by
  rw [encodeNat, Nat.digits_two_eq_bits, List.flatMap_map]
  congr 2
  funext b; cases b <;> rfl

theorem PolyFn.encodeNat {α : Type} [Dat α] {f : α → ℕ} (hf : PolyFn f) :
    PolyFn (fun a => encodeNat (f a)) := by
  refine (foldl (f := fun b (p : α × List Bool) => true :: b :: p.2) hf.bits.reverse
    (str [false]) (fun b => (PolyFn.cons true).comp ((PolyFn.cons b).comp .snd)) (.const 2)
    (fun b a s => by simp)).of_eq fun a => ?_
  rw [encodeNat_eq]
  have : ∀ l s : List Bool, l.reverse.foldl (fun s b => true :: b :: s) s
      = l.flatMap (fun b => [true, b]) ++ s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons b l ih => intro s; simp [List.foldl_append, ih]
  exact this _ _

/-- One step of the parser. State: remaining input, bits read so far (last one first), finished. -/
def parseStep (s : List Bool × List Bool × Bool) : List Bool × List Bool × Bool :=
  if s.2.2 = true then s else match s.1 with
    | [] => ([], s.2.1, true)
    | b :: r => if b = true then (match r with
        | [] => ([], s.2.1, true)
        | d :: r => (r, d :: s.2.1, false)) else (r, s.2.1, true)

def parseRun (l : List Bool) (s : List Bool × List Bool × Bool) : List Bool × List Bool × Bool :=
  l.foldl (fun s _ => parseStep s) s

/-- Split off a leading `encodeNat` code. Malformed input gives a junk value. -/
def parseNat (w : List Bool) : ℕ × List Bool :=
  (mval (parseRun w (w, [], false)).2.1, (parseRun w (w, [], false)).1)

theorem parseRun_done (l : List Bool) (r o : List Bool) :
    parseRun l (r, o, true) = (r, o, true) := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih

theorem parseRun_eq (bs rest : List Bool) : ∀ (l o : List Bool), bs.length < l.length →
    parseRun l (bs.flatMap (fun b => [true, b]) ++ [false] ++ rest, o, false)
      = (rest, bs.reverse ++ o, true) := by
  induction bs with
  | nil =>
    intro l o h
    cases l with
    | nil => simp at h
    | cons c l => exact parseRun_done l rest o
  | cons b bs ih =>
    intro l o h
    cases l with
    | nil => simp at h
    | cons c l =>
      have := ih l (b :: o) (by simpa using h)
      rw [List.reverse_cons, List.append_assoc bs.reverse]
      exact this

theorem parseNat_encodeNat (n : ℕ) (rest : List Bool) :
    parseNat (encodeNat n ++ rest) = (n, rest) := by
  have hl : ∀ l : List Bool, l.length ≤ (l.flatMap (fun b => [true, b])).length := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil]; omega
  have h := parseRun_eq n.bits rest (encodeNat n ++ rest) [] (by
    rw [encodeNat_eq]
    have := hl n.bits
    simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  rw [← encodeNat_eq] at h
  rw [parseNat, h, List.append_nil, mval_bits]

namespace PolyFn

variable {α : Type} [Dat α]

theorem parseStep : PolyFn parseStep := by
  have h1 : PolyFn (fun s : List Bool × List Bool × Bool => s.1) := .fst
  have h2 : PolyFn (fun s : List Bool × List Bool × Bool => s.2.1) := PolyFn.fst.comp .snd
  have h3 : PolyFn (fun s : List Bool × List Bool × Bool => s.2.2) := PolyFn.snd.comp .snd
  have hE : PolyFn (fun s : List Bool × List Bool × Bool => (([] : List Bool), s.2.1, true)) :=
    nil.pair (h2.pair (bool true))
  refine (h3.ite .id (caseL (c := fun b (x : List Bool × (List Bool × List Bool × Bool)) =>
    if b = true then (match x.1 with
        | [] => ([], x.2.2.1, true)
        | d :: r => (r, d :: x.2.2.1, false)) else (x.1, x.2.2.1, true)) h1 hE
      fun b => ?_)).of_eq fun s => ?_
  · cases b
    · exact PolyFn.fst.pair ((h2.comp .snd).pair (bool true))
    · exact caseL (c := fun d (y : List Bool × (List Bool × (List Bool × List Bool × Bool))) =>
        (y.1, d :: y.2.2.2.1, false)) .fst (hE.comp .snd) fun d =>
          PolyFn.fst.pair (((PolyFn.cons d).comp (h2.comp (PolyFn.snd.comp .snd))).pair
            (bool false))
  · obtain ⟨r, o, d⟩ := s
    cases d
    · rcases r with _ | ⟨_ | _, _ | ⟨_, _⟩⟩ <;> rfl
    · rfl

theorem parseNat {w : α → List Bool} (hw : PolyFn w) : PolyFn (fun a => parseNat (w a)) := by
  have h : PolyFn (fun a => parseRun (w a) (w a, [], false)) := by
    refine foldl (f := fun _ (p : α × (List Bool × List Bool × Bool)) => OMA.TMArith.parseStep p.2)
      hw (hw.pair (nil.pair (bool false))) (fun _ => parseStep.comp .snd) (.const 0)
      (fun _ a s => ?_)
    obtain ⟨r, o, d⟩ := s
    cases d
    · rcases r with _ | ⟨_ | _, _ | ⟨_, _⟩⟩ <;>
        (simp [OMA.TMArith.parseStep, size_pair]; try omega)
    · simp [OMA.TMArith.parseStep]
  exact (PolyFn.fst.comp (PolyFn.snd.comp h)).mval.pair (PolyFn.fst.comp h)

end PolyFn

end OMA.TMArith

namespace OMA.TMArith

open OMA.S_wp_quantum_pcp_conjecture Turing

open Dat (enc)

/-! ## Integers: a sign and an absolute value -/

instance : Dat ℤ where
  N := Dat.N (Bool × ℕ)
  enc z := enc (decide (z < 0), z.natAbs)
  supp z := Dat.supp (decide (z < 0), z.natAbs)

/-- The integer with sign bit `s` (`true` for negative) and absolute value `n`. -/
def ofSign (s : Bool) (n : ℕ) : ℤ := if s = true then -(n : ℤ) else n

theorem ofSign_eq (z : ℤ) : ofSign (decide (z < 0)) z.natAbs = z := by
  unfold ofSign
  by_cases h : z < 0
  · simp only [h, decide_true, if_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

namespace PolyFn

variable {α : Type} [Dat α]

theorem neg? {f : α → ℤ} (hf : PolyFn f) : PolyFn (fun a => decide (f a < 0)) :=
  PolyFn.fst.comp (hf.ofEnc (g := fun a => (decide (f a < 0), (f a).natAbs)) fun _ => rfl)

theorem natAbs {f : α → ℤ} (hf : PolyFn f) : PolyFn (fun a => (f a).natAbs) :=
  PolyFn.snd.comp (hf.ofEnc (g := fun a => (decide (f a < 0), (f a).natAbs)) fun _ => rfl)

theorem ofSign {s : α → Bool} {n : α → ℕ} (hs : PolyFn s) (hn : PolyFn n) :
    PolyFn (fun a => ofSign (s a) (n a)) := by
  refine ((hs.bool2 (fun x y => x && !y) hn.isZero).pair hn).ofEnc fun a => ?_
  change enc (decide (OMA.TMArith.ofSign (s a) (n a) < 0),
    (OMA.TMArith.ofSign (s a) (n a)).natAbs) = _
  congr 2
  · unfold OMA.TMArith.ofSign
    cases s a
    · simp
    · by_cases h : n a = 0
      · simp [h]
      · simp [h]; omega
  · unfold OMA.TMArith.ofSign
    cases s a <;> simp

theorem intNeg {f : α → ℤ} (hf : PolyFn f) : PolyFn (fun a => -f a) :=
  ((hf.neg?.bool1 Bool.not).ofSign hf.natAbs).of_eq fun a => by
    conv_rhs => rw [← ofSign_eq (f a)]
    cases decide (f a < 0) <;> simp [OMA.TMArith.ofSign]

theorem intCast {f : α → ℕ} (hf : PolyFn f) : PolyFn (fun a => (f a : ℤ)) :=
  ((bool false).ofSign hf).of_eq fun _ => rfl

theorem intMul {f g : α → ℤ} (hf : PolyFn f) (hg : PolyFn g) : PolyFn (fun a => f a * g a) :=
  ((hf.neg?.bool2 Bool.xor hg.neg?).ofSign (hf.natAbs.mul hg.natAbs)).of_eq fun a => by
    conv_rhs => rw [← ofSign_eq (f a), ← ofSign_eq (g a)]
    cases decide (f a < 0) <;> cases decide (g a < 0) <;> simp [OMA.TMArith.ofSign]

theorem intAdd {f g : α → ℤ} (hf : PolyFn f) (hg : PolyFn g) : PolyFn (fun a => f a + g a) :=
  ((hf.neg?.bool2 Bool.xor hg.neg?).ite
    ((hg.natAbs.le hf.natAbs).ite (hf.neg?.ofSign (hf.natAbs.sub hg.natAbs))
      (hg.neg?.ofSign (hg.natAbs.sub hf.natAbs)))
    (hf.neg?.ofSign (hf.natAbs.add hg.natAbs))).of_eq fun a => by
    conv_rhs => rw [← ofSign_eq (f a), ← ofSign_eq (g a)]
    generalize (f a).natAbs = m
    generalize (g a).natAbs = n
    by_cases h : n ≤ m
    · cases decide (f a < 0) <;> cases decide (g a < 0) <;>
        simp [OMA.TMArith.ofSign, h] <;> omega
    · cases decide (f a < 0) <;> cases decide (g a < 0) <;>
        simp [OMA.TMArith.ofSign, h] <;> omega

theorem intSub {f g : α → ℤ} (hf : PolyFn f) (hg : PolyFn g) : PolyFn (fun a => f a - g a) :=
  (hf.intAdd hg.intNeg).of_eq fun _ => (sub_eq_add_neg _ _).symm

theorem intLe {f g : α → ℤ} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun a => decide (f a ≤ g a)) :=
  ((hg.intSub hf).neg?.bool1 Bool.not).of_eq fun a => by
    rw [← decide_not]; exact decide_eq_decide.2 (by omega)

theorem encodeInt {f : α → ℤ} (hf : PolyFn f) : PolyFn (fun a => encodeInt (f a)) :=
  hf.neg?.consB hf.natAbs.encodeNat

end PolyFn

/-- Split off a leading `encodeInt` code. Malformed input gives a junk value. -/
def parseInt (w : List Bool) : ℤ × List Bool :=
  match w with
  | [] => (0, [])
  | b :: t => (ofSign b (parseNat t).1, (parseNat t).2)

theorem parseInt_encodeInt (z : ℤ) (rest : List Bool) :
    parseInt (encodeInt z ++ rest) = (z, rest) := by
  change (ofSign (decide (z < 0)) (parseNat (encodeNat z.natAbs ++ rest)).1,
    (parseNat (encodeNat z.natAbs ++ rest)).2) = _
  rw [parseNat_encodeNat, ofSign_eq]

theorem PolyFn.parseInt {α : Type} [Dat α] {w : α → List Bool} (hw : PolyFn w) :
    PolyFn (fun a => parseInt (w a)) := by
  have hp : PolyFn (fun x : List Bool × α => OMA.TMArith.parseNat x.1) := PolyFn.fst.parseNat
  refine (caseL (c := fun b (x : List Bool × α) =>
    (OMA.TMArith.ofSign b (OMA.TMArith.parseNat x.1).1, (OMA.TMArith.parseNat x.1).2)) hw
      (zero.intCast.pair nil) fun b =>
        ((bool b).ofSign (PolyFn.fst.comp hp)).pair (PolyFn.snd.comp hp)).of_eq fun a => ?_
  cases w a <;> rfl

/-! ## Fractions: numerator / denominator pairs, not necessarily in lowest terms -/

/-- The code of the pair `(n, d)`, laid out exactly as in `encodeRat`. -/
def encodeFrac (q : ℤ × ℕ) : List Bool := encodeInt q.1 ++ encodeNat q.2

/-- The rational number represented by `(n, d)`. -/
def fracVal (q : ℤ × ℕ) : ℚ := (q.1 : ℚ) / (q.2 : ℚ)

/-- The reduced pair of a rational number. -/
def ratPair (v : ℚ) : ℤ × ℕ := (v.num, v.den)

theorem encodeRat_eq (v : ℚ) : encodeRat v = encodeFrac (ratPair v) := rfl

theorem fracVal_ratPair (v : ℚ) : fracVal (ratPair v) = v := Rat.num_div_den v

theorem ratPair_den_pos (v : ℚ) : 0 < (ratPair v).2 := v.den_pos

/-- `n/d + n'/d' = (n d' + n' d)/(d d')`, not reduced. -/
def fracAdd (p q : ℤ × ℕ) : ℤ × ℕ := (p.1 * q.2 + q.1 * p.2, p.2 * q.2)

/-- `n/d * n'/d' = (n n')/(d d')`, not reduced. -/
def fracMul (p q : ℤ × ℕ) : ℤ × ℕ := (p.1 * q.1, p.2 * q.2)

/-- Comparison by cross multiplication. -/
def fracLe (p q : ℤ × ℕ) : Bool := decide (p.1 * q.2 ≤ q.1 * p.2)

theorem fracAdd_den_pos {p q : ℤ × ℕ} (hp : 0 < p.2) (hq : 0 < q.2) : 0 < (fracAdd p q).2 :=
  Nat.mul_pos hp hq

theorem fracMul_den_pos {p q : ℤ × ℕ} (hp : 0 < p.2) (hq : 0 < q.2) : 0 < (fracMul p q).2 :=
  Nat.mul_pos hp hq

theorem fracVal_add {p q : ℤ × ℕ} (hp : 0 < p.2) (hq : 0 < q.2) :
    fracVal (fracAdd p q) = fracVal p + fracVal q := by
  have h1 : (p.2 : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : (q.2 : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold fracVal fracAdd
  push_cast
  rw [div_add_div _ _ h1 h2]
  ring

theorem fracVal_mul (p q : ℤ × ℕ) : fracVal (fracMul p q) = fracVal p * fracVal q := by
  unfold fracVal fracMul
  push_cast
  rw [div_mul_div_comm]

theorem fracLe_eq {p q : ℤ × ℕ} (hp : 0 < p.2) (hq : 0 < q.2) :
    fracLe p q = decide (fracVal p ≤ fracVal q) := by
  have h1 : (0 : ℚ) < p.2 := by exact_mod_cast hp
  have h2 : (0 : ℚ) < q.2 := by exact_mod_cast hq
  unfold fracLe fracVal
  apply decide_eq_decide.2
  rw [div_le_div_iff₀ h1 h2]
  exact_mod_cast Iff.rfl

/-- Split off a leading `encodeFrac` (or `encodeRat`) code. -/
def parseFrac (w : List Bool) : (ℤ × ℕ) × List Bool :=
  (((parseInt w).1, (parseNat (parseInt w).2).1), (parseNat (parseInt w).2).2)

theorem parseFrac_encodeFrac (q : ℤ × ℕ) (rest : List Bool) :
    parseFrac (encodeFrac q ++ rest) = (q, rest) := by
  unfold parseFrac encodeFrac
  rw [List.append_assoc, parseInt_encodeInt]
  dsimp only
  rw [parseNat_encodeNat]

theorem parseFrac_encodeRat (v : ℚ) (rest : List Bool) :
    parseFrac (encodeRat v ++ rest) = (ratPair v, rest) := by
  rw [encodeRat_eq, parseFrac_encodeFrac]

namespace PolyFn

variable {α : Type} [Dat α]

theorem parseFrac {w : α → List Bool} (hw : PolyFn w) : PolyFn (fun a => parseFrac (w a)) := by
  have h := hw.parseInt
  have h' := (PolyFn.snd.comp h).parseNat
  exact ((PolyFn.fst.comp h).pair (PolyFn.fst.comp h')).pair (PolyFn.snd.comp h')

theorem encodeFrac {f : α → ℤ × ℕ} (hf : PolyFn f) : PolyFn (fun a => encodeFrac (f a)) :=
  (PolyFn.fst.comp hf).encodeInt.append (PolyFn.snd.comp hf).encodeNat

theorem fracAdd {f g : α → ℤ × ℕ} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun a => fracAdd (f a) (g a)) :=
  (((PolyFn.fst.comp hf).intMul (PolyFn.snd.comp hg).intCast).intAdd
    ((PolyFn.fst.comp hg).intMul (PolyFn.snd.comp hf).intCast)).pair
      ((PolyFn.snd.comp hf).mul (PolyFn.snd.comp hg))

theorem fracMul {f g : α → ℤ × ℕ} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun a => fracMul (f a) (g a)) :=
  ((PolyFn.fst.comp hf).intMul (PolyFn.fst.comp hg)).pair
    ((PolyFn.snd.comp hf).mul (PolyFn.snd.comp hg))

theorem fracLe {f g : α → ℤ × ℕ} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun a => fracLe (f a) (g a)) :=
  ((PolyFn.fst.comp hf).intMul (PolyFn.snd.comp hg).intCast).intLe
    ((PolyFn.fst.comp hg).intMul (PolyFn.snd.comp hf).intCast)

theorem single {b : α → Bool} (hb : PolyFn b) : PolyFn (fun a => [b a]) := hb.consB nil

/-- Parse two consecutive items and apply a binary function. -/
theorem parse₂ {β : Type} [Dat β] {parse : List Bool → β × List Bool} (h : PolyFn parse)
    {op : β × β → List Bool} (hop : PolyFn op) :
    PolyFn (fun w => op ((parse w).1, (parse (parse w).2).1)) :=
  hop.comp ((PolyFn.fst.comp h).pair (PolyFn.fst.comp (h.comp (PolyFn.snd.comp h))))

end PolyFn

/-! ## The machines -/

/-- Generic binary operation on codes of a parsable type. -/
theorem polyComputes_binary {β : Type} [Dat β] {parse : List Bool → β × List Bool}
    {code : β → List Bool} (h : PolyFn parse) (hc : ∀ b w, parse (code b ++ w) = (b, w))
    {op : β × β → List Bool} (hop : PolyFn op) :
    PolyComputes (fun _ : β × β => True) (fun x => code x.1 ++ code x.2) op :=
  polyComputes_of_polyFn (PolyFn.parse₂ h hop) fun x _ => by
    have h2 := hc x.2 []
    rw [List.append_nil] at h2
    simp only [hc, h2]

theorem polyComputes_natAdd : PolyComputes (fun _ : ℕ × ℕ => True)
    (fun x => encodeNat x.1 ++ encodeNat x.2) (fun x => encodeNat (x.1 + x.2)) :=
  polyComputes_binary PolyFn.id.parseNat parseNat_encodeNat (PolyFn.fst.add .snd).encodeNat

theorem polyComputes_natMul : PolyComputes (fun _ : ℕ × ℕ => True)
    (fun x => encodeNat x.1 ++ encodeNat x.2) (fun x => encodeNat (x.1 * x.2)) :=
  polyComputes_binary PolyFn.id.parseNat parseNat_encodeNat (PolyFn.fst.mul .snd).encodeNat

theorem polyComputes_natLe : PolyComputes (fun _ : ℕ × ℕ => True)
    (fun x => encodeNat x.1 ++ encodeNat x.2) (fun x => [decide (x.1 ≤ x.2)]) :=
  polyComputes_binary PolyFn.id.parseNat parseNat_encodeNat (PolyFn.fst.le .snd).single

/-- Truncated subtraction. -/
theorem polyComputes_natSub : PolyComputes (fun _ : ℕ × ℕ => True)
    (fun x => encodeNat x.1 ++ encodeNat x.2) (fun x => encodeNat (x.1 - x.2)) :=
  polyComputes_binary PolyFn.id.parseNat parseNat_encodeNat (PolyFn.fst.sub .snd).encodeNat

theorem polyComputes_intAdd : PolyComputes (fun _ : ℤ × ℤ => True)
    (fun x => encodeInt x.1 ++ encodeInt x.2) (fun x => encodeInt (x.1 + x.2)) :=
  polyComputes_binary PolyFn.id.parseInt parseInt_encodeInt (PolyFn.fst.intAdd .snd).encodeInt

theorem polyComputes_intSub : PolyComputes (fun _ : ℤ × ℤ => True)
    (fun x => encodeInt x.1 ++ encodeInt x.2) (fun x => encodeInt (x.1 - x.2)) :=
  polyComputes_binary PolyFn.id.parseInt parseInt_encodeInt (PolyFn.fst.intSub .snd).encodeInt

theorem polyComputes_intMul : PolyComputes (fun _ : ℤ × ℤ => True)
    (fun x => encodeInt x.1 ++ encodeInt x.2) (fun x => encodeInt (x.1 * x.2)) :=
  polyComputes_binary PolyFn.id.parseInt parseInt_encodeInt (PolyFn.fst.intMul .snd).encodeInt

theorem polyComputes_intLe : PolyComputes (fun _ : ℤ × ℤ => True)
    (fun x => encodeInt x.1 ++ encodeInt x.2) (fun x => [decide (x.1 ≤ x.2)]) :=
  polyComputes_binary PolyFn.id.parseInt parseInt_encodeInt (PolyFn.fst.intLe .snd).single

/-! Fractions as arbitrary pairs `(numerator, denominator)`; the output is the stated,
unreduced pair. No condition on the denominators is needed for these identities of codes. -/

theorem polyComputes_fracAdd : PolyComputes (fun _ : (ℤ × ℕ) × (ℤ × ℕ) => True)
    (fun x => encodeFrac x.1 ++ encodeFrac x.2) (fun x => encodeFrac (fracAdd x.1 x.2)) :=
  polyComputes_binary PolyFn.id.parseFrac parseFrac_encodeFrac (PolyFn.fst.fracAdd .snd).encodeFrac

theorem polyComputes_fracMul : PolyComputes (fun _ : (ℤ × ℕ) × (ℤ × ℕ) => True)
    (fun x => encodeFrac x.1 ++ encodeFrac x.2) (fun x => encodeFrac (fracMul x.1 x.2)) :=
  polyComputes_binary PolyFn.id.parseFrac parseFrac_encodeFrac (PolyFn.fst.fracMul .snd).encodeFrac

theorem polyComputes_fracLe : PolyComputes (fun _ : (ℤ × ℕ) × (ℤ × ℕ) => True)
    (fun x => encodeFrac x.1 ++ encodeFrac x.2) (fun x => [fracLe x.1 x.2]) :=
  polyComputes_binary PolyFn.id.parseFrac parseFrac_encodeFrac (PolyFn.fst.fracLe .snd).single

/-- Precomposition with a map of the index type. -/
theorem PolyComputes.pull {X Y : Type} {f g : X → List Bool}
    (h : PolyComputes (fun _ : X => True) f g) (r : Y → X) :
    PolyComputes (fun _ : Y => True) (fun y => f (r y)) (fun y => g (r y)) := by
  obtain ⟨s, l, q, b, d, M, hb, H⟩ := h
  exact ⟨s, l, q, b, d, M, hb, fun y _ => H (r y) trivial⟩

/-- Addition of rationals given by `encodeRat`: the output codes the unreduced pair
`fracAdd (ratPair v) (ratPair w)`, whose value is `v + w` (`fracVal_ratAdd`). -/
theorem polyComputes_ratAdd : PolyComputes (fun _ : ℚ × ℚ => True)
    (fun x => encodeRat x.1 ++ encodeRat x.2)
    (fun x => encodeFrac (fracAdd (ratPair x.1) (ratPair x.2))) :=
  polyComputes_fracAdd.pull fun x : ℚ × ℚ => (ratPair x.1, ratPair x.2)

theorem fracVal_ratAdd (v w : ℚ) : 0 < (fracAdd (ratPair v) (ratPair w)).2 ∧
    fracVal (fracAdd (ratPair v) (ratPair w)) = v + w :=
  ⟨fracAdd_den_pos (ratPair_den_pos v) (ratPair_den_pos w), by
    rw [fracVal_add (ratPair_den_pos v) (ratPair_den_pos w), fracVal_ratPair, fracVal_ratPair]⟩

/-- Multiplication of rationals given by `encodeRat`: the output codes the unreduced pair
`fracMul (ratPair v) (ratPair w)`, whose value is `v * w` (`fracVal_ratMul`). -/
theorem polyComputes_ratMul : PolyComputes (fun _ : ℚ × ℚ => True)
    (fun x => encodeRat x.1 ++ encodeRat x.2)
    (fun x => encodeFrac (fracMul (ratPair x.1) (ratPair x.2))) :=
  polyComputes_fracMul.pull fun x : ℚ × ℚ => (ratPair x.1, ratPair x.2)

theorem fracVal_ratMul (v w : ℚ) : 0 < (fracMul (ratPair v) (ratPair w)).2 ∧
    fracVal (fracMul (ratPair v) (ratPair w)) = v * w :=
  ⟨fracMul_den_pos (ratPair_den_pos v) (ratPair_den_pos w), by
    rw [fracVal_mul, fracVal_ratPair, fracVal_ratPair]⟩

/-- Comparison of rationals given by `encodeRat`, as one output bit. -/
theorem polyComputes_ratLe : PolyComputes (fun _ : ℚ × ℚ => True)
    (fun x => encodeRat x.1 ++ encodeRat x.2) (fun x => [decide (x.1 ≤ x.2)]) := by
  have h := polyComputes_fracLe.pull fun x : ℚ × ℚ => (ratPair x.1, ratPair x.2)
  have e : (fun x : ℚ × ℚ => [fracLe (ratPair x.1) (ratPair x.2)])
      = fun x => [decide (x.1 ≤ x.2)] := by
    funext x
    rw [fracLe_eq (ratPair_den_pos _) (ratPair_den_pos _), fracVal_ratPair, fracVal_ratPair]
  rw [e] at h
  exact h

/-! ### Splitting off a leading code -/

/-- Generic splitting: apply `op` to the parsed item and the rest of the input. -/
theorem polyComputes_split {β : Type} [Dat β] {parse : List Bool → β × List Bool}
    {code : β → List Bool} (h : PolyFn parse) (hc : ∀ b w, parse (code b ++ w) = (b, w))
    {op : β × List Bool → List Bool} (hop : PolyFn op) :
    PolyComputes (fun _ : β × List Bool => True) (fun x => code x.1 ++ x.2) op :=
  polyComputes_of_polyFn (hop.comp h) fun x _ => by rw [hc]

theorem polyComputes_natHead : PolyComputes (fun _ : ℕ × List Bool => True)
    (fun x => encodeNat x.1 ++ x.2) (fun x => encodeNat x.1) :=
  polyComputes_split PolyFn.id.parseNat parseNat_encodeNat PolyFn.fst.encodeNat

theorem polyComputes_natRest : PolyComputes (fun _ : ℕ × List Bool => True)
    (fun x => encodeNat x.1 ++ x.2) (fun x => x.2) :=
  polyComputes_split PolyFn.id.parseNat parseNat_encodeNat .snd

theorem polyComputes_intHead : PolyComputes (fun _ : ℤ × List Bool => True)
    (fun x => encodeInt x.1 ++ x.2) (fun x => encodeInt x.1) :=
  polyComputes_split PolyFn.id.parseInt parseInt_encodeInt PolyFn.fst.encodeInt

theorem polyComputes_intRest : PolyComputes (fun _ : ℤ × List Bool => True)
    (fun x => encodeInt x.1 ++ x.2) (fun x => x.2) :=
  polyComputes_split PolyFn.id.parseInt parseInt_encodeInt .snd

theorem polyComputes_fracHead : PolyComputes (fun _ : (ℤ × ℕ) × List Bool => True)
    (fun x => encodeFrac x.1 ++ x.2) (fun x => encodeFrac x.1) :=
  polyComputes_split PolyFn.id.parseFrac parseFrac_encodeFrac PolyFn.fst.encodeFrac

theorem polyComputes_fracRest : PolyComputes (fun _ : (ℤ × ℕ) × List Bool => True)
    (fun x => encodeFrac x.1 ++ x.2) (fun x => x.2) :=
  polyComputes_split PolyFn.id.parseFrac parseFrac_encodeFrac .snd

theorem polyComputes_ratHead : PolyComputes (fun _ : ℚ × List Bool => True)
    (fun x => encodeRat x.1 ++ x.2) (fun x => encodeRat x.1) :=
  polyComputes_fracHead.pull fun x : ℚ × List Bool => (ratPair x.1, x.2)

theorem polyComputes_ratRest : PolyComputes (fun _ : ℚ × List Bool => True)
    (fun x => encodeRat x.1 ++ x.2) (fun x => x.2) :=
  polyComputes_fracRest.pull fun x : ℚ × List Bool => (ratPair x.1, x.2)

end OMA.TMArith

namespace OMA.TMArith.PolyFn
variable {α : Type} [Dat α]

theorem numeral (k : ℕ) : PolyFn (fun _ : α => k) := ofBits (str k.bits)

theorem length {w : α → List Bool} (hw : PolyFn w) :
    PolyFn (fun a => (w a).length) := by
  have h := foldl (f := fun _ (p : α × ℕ) => p.2 + 1) hw zero
    (fun _ => PolyFn.snd.add (numeral 1)) (.const 1) (fun _ _ n => by
      apply size_nat_le.mpr
      rw [pow_succ]
      have := lt_two_pow_size n
      omega)
  refine h.of_eq fun a => ?_
  have e (l : List Bool) (n : ℕ) :
      l.foldl (fun s _ => s + 1) n = n + l.length := by
    induction l generalizing n with
    | nil => simp
    | cons b l ih => simp only [List.foldl_cons, ih, List.length_cons]; omega
  simp [e]

theorem flatRange {w : α → List Bool} {f : α × ℕ → List Bool}
    (hw : PolyFn w) (hf : PolyFn f) :
    PolyFn (fun a => (List.range (w a).length).flatMap fun i => f (a, i)) := by
  let step := fun (_ : Bool) (p : (α × List Bool) × List Bool) =>
    ((p.1.1, true :: p.1.2), p.2 ++ f (p.1.1, p.1.2.length))
  have hs : ∀ b, PolyFn (step b) := by
    intro b
    have hx : PolyFn (fun p : (α × List Bool) × List Bool => p.1.1) := PolyFn.fst.comp .fst
    have hi : PolyFn (fun p : (α × List Bool) × List Bool => p.1.2) := PolyFn.snd.comp .fst
    exact (hx.pair ((PolyFn.cons true).comp hi)).pair
      (PolyFn.snd.append (hf.comp (hx.pair hi.length)))
  let run := fun (a : α) (l : List Bool) =>
    l.foldl (fun s b => step b s) ((a, []), [])
  have eq (a : α) (l : List Bool) : run a l =
      ((a, List.replicate l.length true), (List.range l.length).flatMap fun i => f (a, i)) := by
    induction l using List.reverseRecOn with
    | nil => simp [run]
    | append_singleton l b ih =>
      unfold run at *
      rw [List.foldl_append, ih]
      simp [step, List.range_succ, List.replicate_succ]
  obtain ⟨b,d,h⟩ := hf.size_pb
  let bound := fun a => b * (size a + (w a).length + 1) ^ d
  have hw' : Pb size (fun a => (w a).length) := hw.size_pb.mono fun a => by simp
  have hb : Pb size bound :=
    (Pb.const b).mul (((Pb.self.add hw').add (.const 1)).pow d)
  have len (a : α) (n : ℕ) (hn : n ≤ (w a).length) :
      ((List.range n).flatMap fun i => f (a, i)).length ≤ n * bound a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hi := h (a,n)
      simp only [size_pair, size_list] at hi
      have hn' : size n ≤ (w a).length := size_nat_le.mpr
        (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
      have he : (f (a,n)).length ≤ bound a := hi.trans (by unfold bound; gcongr)
      rw [List.range_succ, List.flatMap_append, List.length_append, Nat.succ_mul]
      simpa using Nat.add_le_add (ih (by omega)) he
  have hr := fold₀ (g := step) hw ((PolyFn.id.pair nil).pair nil) hs
    ((Pb.self.add hw').add (hw'.mul hb)) (by
      intro a l hl
      change size (run a l) ≤ _
      rw [eq, size_pair, size_pair, size_list, size_list, List.length_replicate]
      exact Nat.add_le_add (Nat.add_le_add_left hl.length_le _)
        ((len a _ hl.length_le).trans (Nat.mul_le_mul_right _ hl.length_le)))
  refine (PolyFn.snd.comp hr).of_eq fun a => ?_
  change (run a (w a)).2 = _
  rw [eq]

end OMA.TMArith.PolyFn

namespace OMA.TMArith
variable {α β γ X : Type} [Dat α] [Dat β] [Dat γ]

def Tracks (src : X → α) (f : X → β) : Prop :=
  ∃ g : α → β, PolyFn g ∧ ∀ x, g (src x) = f x

namespace Tracks
variable {src : X → α} {f : X → β} {g : X → γ}

theorem map {u : β → γ} (hf : Tracks src f) (hu : PolyFn u) :
    Tracks src (fun x => u (f x)) := by
  obtain ⟨p,hp,e⟩ := hf
  exact ⟨_, hu.comp hp, fun x => by rw [e]⟩

theorem pair (hf : Tracks src f) (hg : Tracks src g) :
    Tracks src (fun x => (f x, g x)) := by
  obtain ⟨p,hp,e⟩ := hf
  obtain ⟨q,hq,d⟩ := hg
  exact ⟨_, hp.pair hq, fun x => by rw [e,d]⟩

theorem append {s t : X → List Bool} (hs : Tracks src s) (ht : Tracks src t) :
    Tracks src (fun x => s x ++ t x) :=
  (hs.pair ht).map (PolyFn.fst.append .snd)

theorem flatRange {w : X → List Bool} {f : X → ℕ → List Bool}
    (hw : Tracks src w)
    (hf : Tracks (fun p : X × ℕ => (src p.1, p.2)) (fun p => f p.1 p.2)) :
    Tracks src (fun x => (List.range (w x).length).flatMap (f x)) := by
  obtain ⟨p,hp,e⟩ := hw
  obtain ⟨q,hq,d⟩ := hf
  refine ⟨_,hp.flatRange hq,fun x => ?_⟩
  rw [e]
  exact congrArg (fun u => (List.range (w x).length).flatMap u)
    (funext fun i => d (x,i))

end Tracks
end OMA.TMArith

namespace OMA.TMArith.PolyFn
variable {α : Type} [Dat α]

theorem clockMul {w v : α → List Bool} (hw : PolyFn w) (hv : PolyFn v) :
    PolyFn (fun a => List.replicate ((w a).length * (v a).length) true) := by
  have h := hw.flatRange (f := fun p => List.replicate (v p.1).length true)
    ((hv.comp (PolyFn.fst (β := ℕ))).flatRange (str [true]) |>.of_eq fun p => by
      generalize (v p.1).length = n
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, ih, List.replicate_succ']
    )
  refine h.of_eq fun a => ?_
  generalize (w a).length = n
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ih, Nat.succ_mul, List.replicate_add]

theorem clock (b d : ℕ) :
    PolyFn (fun s : List Bool => List.replicate (b * (s.length + 1) ^ d) true) := by
  induction d with
  | zero => simpa using (str (α := List Bool) (List.replicate b true))
  | succ d ih =>
    exact (ih.clockMul (cons true)).of_eq fun s => by simp [pow_succ, mul_assoc]

end OMA.TMArith.PolyFn

namespace OMA.TMArith
variable {X : Type} {src : X → List Bool} {n : X → ℕ}

theorem Tracks.unary (hn : Tracks src n) (hp : Pb (fun x => (src x).length) n) :
    Tracks src (fun x => List.replicate (n x) true) := by
  obtain ⟨p,hp',e⟩ := hn
  obtain ⟨b,d,h⟩ := hp
  have hs : PolyFn (fun z : List Bool × ℕ => if decide (z.2 < p z.1) then [true] else []) :=
    (PolyFn.snd.lt (hp'.comp .fst)).ite (.str [true]) .nil
  refine ⟨_, (PolyFn.clock b d).flatRange hs, fun x => ?_⟩
  simp only [List.length_replicate, e, decide_eq_true_eq]
  have key (m : ℕ) : ((List.range m).flatMap fun i =>
      if i < n x then [true] else []) = List.replicate (min m (n x)) true := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
      by_cases hm : m < n x
      · rw [if_pos hm, min_eq_left hm.le, min_eq_left hm, List.replicate_succ']
      · rw [if_neg hm, min_eq_right (by omega), min_eq_right (by omega), List.append_nil]
  rw [key, min_eq_right (h x)]

theorem Tracks.emit {f : X → ℕ → List Bool}
    (hn : Tracks src n) (hp : Pb (fun x => (src x).length) n)
    (hf : Tracks (fun p : X × ℕ => (src p.1, p.2)) (fun p => f p.1 p.2)) :
    Tracks src (fun x => (List.range (n x)).flatMap (f x)) := by
  simpa only [List.length_replicate] using (hn.unary hp).flatRange (f := f) hf

end OMA.TMArith
namespace OMA.TMArith
open OMA.S_wp_quantum_pcp_conjecture
def peel : List Bool → List Bool
  | true :: t => t
  | l => l

def skipUnary (s : List Bool) := (s.foldl (fun t _ => peel t) s).tail

lemma skipUnary_spec (n : ℕ) (s : List Bool) :
    skipUnary (List.replicate n true ++ false :: s) = s := by
  have h (l : List Bool) (k : ℕ) (hk : k ≤ l.length) :
      l.foldl (fun t _ => peel t) (List.replicate k true ++ false :: s) = false :: s := by
    induction l generalizing k with
    | nil => have : k = 0 := by simpa using hk
             simp [this]
    | cons b l ih =>
      cases k with
      | zero => exact ih 0 (Nat.zero_le _)
      | succ k => exact ih k (by simpa using hk)
  unfold skipUnary
  rw [h _ n (by simp)]
  rfl

theorem PolyFn.skipUnary : PolyFn skipUnary := by
  have hp : PolyFn peel := by
    refine (PolyFn.caseL (c := fun b p => if b then p.1 else p.2)
      PolyFn.id .nil (fun b => ?_)).of_eq fun l => ?_
    · cases b
      · exact .snd
      · exact .fst
    · rcases l with _ | ⟨_ | _, _⟩ <;> rfl
  have h := PolyFn.foldl (f := fun _ (p : List Bool × List Bool) => peel p.2)
    .id .id (fun _ => hp.comp .snd) (.const 0) (by
      intro b a s
      rcases s with _ | ⟨_ | _, _⟩ <;> simp [peel])
  have ht : PolyFn (fun l : List Bool => l.tail) := by
    refine (PolyFn.caseL (c := fun _ p => p.1) PolyFn.id .nil
      (fun _ => .fst)).of_eq fun l => ?_
    cases l <;> rfl
  exact ht.comp h

theorem PolyFn.twoSize {α : Type} [Dat α] {f : α → ℕ} (hf : PolyFn f) :
    PolyFn (fun a => 2 ^ (f a).size) := by
  have h := hf.bits.flatRange (f := fun _ => [false]) (.str [false])
  refine ((PolyFn.cons true).comp h).mval.of_eq fun a => ?_
  rw [mval_cons, ← Nat.size_eq_bits_len]
  generalize (f a).bits.length = n
  have e : OMA.TMArith.mval ((List.range n).flatMap fun _ => [false]) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, mval_append, ih]
      rfl
  simp [e]

end OMA.TMArith


namespace OMA.H1Work

open OMA.S_wp_quantum_pcp_conjecture




namespace Verify

noncomputable section
open Finset

def mass {α : Type} [Fintype α] (x : α → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

def initialized (v : Circuit) (x : State v.qubits) : Prop :=
  ∀ i : Basis v.qubits, 2 ^ v.outputBits ≤ i.val → x i = 0

def accept (v : Circuit) (x : State v.qubits) : ℝ :=
  ∑ i : Basis v.qubits, if i.val.testBit 0 then
    ‖(v.gates.foldl (fun y g => g.apply y) x) i‖ ^ 2 else (0 : ℝ)

/-- The residual register includes the measured witness and the random label. -/
structure Trial (n : ℕ) where
  Y : Type
  finite : Fintype Y
  run : State n → Bool → Y → ℂ
  scale : ∀ (z : ℂ) x b y, run (z • x) b y = z * run x b y
  iso : ∀ x, (∑ b, ∑ y, ‖run x b y‖ ^ 2) = mass x

instance Trial.instFintypeY {n : ℕ} (T : Trial n) : Fintype T.Y := T.finite

def Trial.prob {n : ℕ} (T : Trial n) (x : State n) := mass (T.run x true)

abbrev Blocks (n r : ℕ) := (Fin r → Basis n) → ℂ

/-- After observing a full branch of the first trial, keep the unnormalised
amplitudes on all remaining blocks. This also describes entangled inputs. -/
def Trial.branch {n r : ℕ} (T : Trial n) (x : Blocks n (r + 1)) (b : Bool) (y : T.Y) :
    Blocks n r := fun t => T.run (fun i => x (Fin.cons i t)) b y

def Trial.repeatMass {n : ℕ} (T : Trial n) (cut : ℝ) : (r k : ℕ) → Blocks n r → ℝ
  | 0, k, x => if cut ≤ k then mass x else 0
  | r+1, k, x => ∑ b, ∑ y, T.repeatMass cut r (k + b.toNat) (T.branch x b y)

def Realizes {n : ℕ} (v : Circuit) (T : Trial n) (r : ℕ) (cut : ℝ) : Prop :=
  v.Valid ∧ 0 < v.qubits ∧
  (∀ w : Blocks n r, ∃ x, initialized v x ∧ mass x = mass w ∧
    accept v x = T.repeatMass cut r 0 w) ∧
  ∀ x, initialized v x → ∃ w : Blocks n r, mass x = mass w ∧
    accept v x = T.repeatMass cut r 0 w

def slots (I : Instance) : ℕ := 2 ^ (I.terms.length.size + 10)

def invGap (a : ℕ) (I : Instance) : ℕ := (I.encode.length + 1) ^ a

def reps (a : ℕ) (δ : ℚ) (I : Instance) : ℕ :=
  16 * (16 + δ.den) * (slots I * invGap a I) ^ 2

def margin (a : ℕ) (I : Instance) : ℝ := 1 / (8 * slots I * invGap a I)

def threshold (I : Instance) : ℚ :=
  (1 - (I.lower + I.upper) / (2 * slots I)) / 2

def accuracy (a : ℕ) (I : Instance) (T : Trial I.qubits) : Prop :=
  ∀ x, mass x = 1 →
    |T.prob x - (1 - I.energy x / slots I) / 2| ≤ margin a I

def Compiles (V : Instance → Circuit) : Prop :=
  ∃ (s l q b d : ℕ) (M : Compiler s l q), 0 < b ∧ ∀ I : Instance, I.Valid 5 →
    ∃ t ≤ b * (I.encode.length + 1)^d,
      (compile M I.encode t).l = none ∧ (compile M I.encode t).stk 0 = (V I).encode

lemma slots_pos (I : Instance) : 0 < slots I := by unfold slots; positivity

lemma invGap_pos (a : ℕ) (I : Instance) : 0 < invGap a I := by unfold invGap; positivity

theorem parameters (a : ℕ) (δ : ℚ) (hδ : 0 < δ) (I : Instance) :
    0 < reps a δ I ∧ 0 < margin a I ∧
    1 / (4 * reps a δ I * margin a I ^ 2) ≤ min (δ : ℝ) (1/16) := by
  have hK : (0 : ℝ) < slots I := by exact_mod_cast slots_pos I
  have hG : (0 : ℝ) < invGap a I := by exact_mod_cast invGap_pos a I
  have hd : (0 : ℝ) < δ.den := by exact_mod_cast δ.den_pos
  have hR : 0 < reps a δ I := by
    have := slots_pos I
    have := invGap_pos a I
    unfold reps
    positivity
  refine ⟨hR, by unfold margin; positivity, ?_⟩
  have e : 4 * (reps a δ I : ℝ) * margin a I ^ 2 = 16 + δ.den := by
    unfold reps margin
    push_cast
    field_simp
    <;> ring
  rw [e]
  refine le_min ?_ (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hn : (1 : ℝ) ≤ δ.num := by exact_mod_cast (show 1 ≤ δ.num by have := Rat.num_pos.mpr hδ; omega)
  have hq := congrArg (fun r : ℚ => (r : ℝ)) (Rat.num_div_den δ)
  push_cast at hq
  exact (one_div_le_one_div_of_le hd (by linarith : (δ.den : ℝ) ≤ 16 + δ.den)).trans
    ((div_le_div_of_nonneg_right hn hd.le).trans_eq hq)

theorem separation {a : ℕ} {I : Instance} {T : Trial I.qubits}
    (ha : accuracy a I T) (hg : 1 / ((I.encode.length + 1 : ℕ) : ℚ) ^ a ≤ I.upper - I.lower) :
    (I.Yes → ∃ x, mass x = 1 ∧ (threshold I : ℝ) + margin a I ≤ T.prob x) ∧
    (I.No → ∀ x, mass x = 1 → T.prob x ≤ (threshold I : ℝ) - margin a I) := by
  have hK : (0 : ℝ) < slots I := by exact_mod_cast slots_pos I
  have hG : (0 : ℝ) < invGap a I := by exact_mod_cast invGap_pos a I
  have g : (1 : ℝ) / invGap a I ≤ (I.upper : ℝ) - I.lower := by
    unfold invGap
    have hh := (Rat.cast_le (K := ℝ)).mpr hg
    push_cast at hh ⊢
    exact hh
  have e : 2 * margin a I = 1 / invGap a I / (4 * slots I) := by
    unfold margin
    field_simp
    <;> ring
  have sep := e.trans_le (div_le_div_of_nonneg_right g (by positivity))
  have et : (threshold I : ℝ) =
      (1 - ((I.lower : ℝ) + I.upper) / (2 * slots I)) / 2 := by
    unfold threshold
    push_cast
    rfl
  constructor
  · rintro ⟨x, hu, hx⟩
    refine ⟨x, hu, ?_⟩
    have low := (abs_le.mp (ha x hu)).1
    have upper := div_le_div_of_nonneg_right hx hK.le
    rw [et]
    simp only [div_eq_mul_inv, mul_inv_rev] at sep upper low ⊢
    linarith only [sep, low, upper]
  · intro hno x hu
    have high := (abs_le.mp (ha x hu)).2
    have lower := div_le_div_of_nonneg_right (hno x hu) hK.le
    rw [et]
    simp only [div_eq_mul_inv, mul_inv_rev] at sep lower high ⊢
    linarith only [sep, high, lower]

/- Finite Bernoulli estimates from Scratch/BernTail.lean. -/
namespace BernTail

open Finset

/-- Product weight of the bit string `s` under bit means `p`. -/
def wt {r : ℕ} (p : Fin r → ℝ) (s : Fin r → Bool) : ℝ :=
  ∏ i, (if s i then p i else 1 - p i)

/-- Number of ones in the bit string `s`. -/
def ones {r : ℕ} (s : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i => s i = true)).card

lemma wt_nonneg {r : ℕ} {p : Fin r → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (s : Fin r → Bool) : 0 ≤ wt p s := by
  unfold wt
  refine Finset.prod_nonneg fun i _ => ?_
  split
  · exact h0 i
  · linarith [h1 i]

lemma wt_cons {r : ℕ} (p : Fin (r + 1) → ℝ) (b : Bool) (s : Fin r → Bool) :
    wt p (Fin.cons b s : Fin (r + 1) → Bool) =
      (if b then p 0 else 1 - p 0) * wt (Fin.tail p) s := by
  unfold wt
  rw [Fin.prod_univ_succ]
  simp [Fin.tail]

lemma ones_eq_sum {r : ℕ} (s : Fin r → Bool) :
    (ones s : ℝ) = ∑ i, (if s i then (1 : ℝ) else 0) := by
  unfold ones
  rw [Finset.card_filter]
  push_cast
  rfl

lemma ones_cons {r : ℕ} (b : Bool) (s : Fin r → Bool) :
    (ones (Fin.cons b s : Fin (r + 1) → Bool) : ℝ) = (if b then 1 else 0) + (ones s : ℝ) := by
  rw [ones_eq_sum, ones_eq_sum, Fin.sum_univ_succ]
  simp

/-- Splitting a sum over strings of length `r + 1` at the first coordinate. -/
lemma sum_cons {r : ℕ} (F : (Fin (r + 1) → Bool) → ℝ) :
    ∑ s, F s = ∑ t : Fin r → Bool, F (Fin.cons true t) + ∑ t : Fin r → Bool, F (Fin.cons false t) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Bool)) F,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- 1. The weights sum to one. -/
theorem sum_wt {r : ℕ} (p : Fin r → ℝ) : ∑ s, wt p s = 1 := by
  have h := Fintype.prod_sum (fun (i : Fin r) (b : Bool) => if b then p i else 1 - p i)
  unfold wt
  rw [← h]
  simp

/-- 2. The mean of the number of ones. -/
theorem mean_ones {r : ℕ} (p : Fin r → ℝ) :
    ∑ s, wt p s * (ones s : ℝ) = ∑ i, p i := by
  induction r with
  | zero => simp [ones]
  | succ r ih =>
    have key : ∀ b : Bool, ∑ t : Fin r → Bool,
        wt p (Fin.cons b t : Fin (r + 1) → Bool) * (ones (Fin.cons b t : Fin (r + 1) → Bool) : ℝ)
        = (if b then p 0 else 1 - p 0) *
          ((if b then 1 else 0) + ∑ i, Fin.tail p i) := by
      intro b
      calc ∑ t : Fin r → Bool,
            wt p (Fin.cons b t : Fin (r + 1) → Bool) * (ones (Fin.cons b t : Fin (r + 1) → Bool) : ℝ)
          = ∑ t : Fin r → Bool, ((if b then p 0 else 1 - p 0) * (if b then 1 else 0) * wt (Fin.tail p) t
              + (if b then p 0 else 1 - p 0) * (wt (Fin.tail p) t * (ones t : ℝ))) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [wt_cons, ones_cons]; ring
        _ = (if b then p 0 else 1 - p 0) * ((if b then 1 else 0) + ∑ i, Fin.tail p i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_wt, ih]; ring
    rw [sum_cons, key true, key false, Fin.sum_univ_succ p]
    simp only [Fin.tail, if_true, Bool.false_eq_true, if_false]
    ring

/-- 3a. The variance of the number of ones. -/
theorem variance_ones {r : ℕ} (p : Fin r → ℝ) :
    ∑ s, wt p s * ((ones s : ℝ) - ∑ i, p i) ^ 2 = ∑ i, p i * (1 - p i) := by
  induction r with
  | zero => simp [ones]
  | succ r ih =>
    have key : ∀ b : Bool, ∑ t : Fin r → Bool,
        wt p (Fin.cons b t : Fin (r + 1) → Bool) *
          ((ones (Fin.cons b t : Fin (r + 1) → Bool) : ℝ) - ∑ i, p i) ^ 2
        = (if b then p 0 else 1 - p 0) *
          (((if b then 1 else 0) - p 0) ^ 2 + ∑ i, Fin.tail p i * (1 - Fin.tail p i)) := by
      intro b
      have hsum : ∑ i, p i = p 0 + ∑ i, Fin.tail p i := by
        rw [Fin.sum_univ_succ]; rfl
      set c : ℝ := (if b then 1 else 0) - p 0 with hc
      set w : ℝ := (if b then p 0 else 1 - p 0) with hw
      set μ : ℝ := ∑ i, Fin.tail p i with hμ
      have hmean : ∑ t : Fin r → Bool, wt (Fin.tail p) t * ((ones t : ℝ) - μ) = 0 := by
        simp only [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mean_ones, sum_wt, ← hμ]
        ring
      calc ∑ t : Fin r → Bool,
            wt p (Fin.cons b t : Fin (r + 1) → Bool) *
              ((ones (Fin.cons b t : Fin (r + 1) → Bool) : ℝ) - ∑ i, p i) ^ 2
          = ∑ t : Fin r → Bool, (w * c ^ 2 * wt (Fin.tail p) t
              + 2 * w * c * (wt (Fin.tail p) t * ((ones t : ℝ) - μ))
              + w * (wt (Fin.tail p) t * ((ones t : ℝ) - μ) ^ 2)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [wt_cons, ones_cons, hsum, ← hw, hc]; ring
        _ = w * (c ^ 2 + ∑ i, Fin.tail p i * (1 - Fin.tail p i)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, ← Finset.mul_sum, sum_wt, hmean, hμ, ih]
            ring
    rw [sum_cons, key true, key false, Fin.sum_univ_succ (fun i => p i * (1 - p i))]
    simp only [Fin.tail, if_true, Bool.false_eq_true, if_false]
    ring

/-- 3b. The variance is at most `r / 4`. -/
theorem sum_mul_one_sub_le {r : ℕ} (p : Fin r → ℝ) :
    ∑ i, p i * (1 - p i) ≤ (r : ℝ) / 4 := by
  have h : ∑ i, p i * (1 - p i) ≤ ∑ _i : Fin r, (1 / 4 : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (p i - 1 / 2)]
  refine h.trans_eq ?_
  simp [div_eq_mul_inv]

theorem variance_ones_le {r : ℕ} (p : Fin r → ℝ) :
    ∑ s, wt p s * ((ones s : ℝ) - ∑ i, p i) ^ 2 ≤ (r : ℝ) / 4 := by
  rw [variance_ones]; exact sum_mul_one_sub_le p

/-- Chebyshev's inequality for any event on which `|ones s - ∑ p i| ≥ r η`. -/
lemma chebyshev_aux {r : ℕ} (p : Fin r → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hr : 0 < r) {η : ℝ} (hη : 0 < η) (A : Finset (Fin r → Bool))
    (hA : ∀ s ∈ A, ((r : ℝ) * η) ^ 2 ≤ ((ones s : ℝ) - ∑ i, p i) ^ 2) :
    ∑ s ∈ A, wt p s ≤ 1 / (4 * r * η ^ 2) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < ((r : ℝ) * η) ^ 2 := by positivity
  have hmain : (∑ s ∈ A, wt p s) * ((r : ℝ) * η) ^ 2 ≤ (r : ℝ) / 4 := by
    calc (∑ s ∈ A, wt p s) * ((r : ℝ) * η) ^ 2
        = ∑ s ∈ A, wt p s * ((r : ℝ) * η) ^ 2 := by rw [Finset.sum_mul]
      _ ≤ ∑ s ∈ A, wt p s * ((ones s : ℝ) - ∑ i, p i) ^ 2 :=
          Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hA s hs) (wt_nonneg h0 h1 s)
      _ ≤ ∑ s, wt p s * ((ones s : ℝ) - ∑ i, p i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            fun s _ _ => mul_nonneg (wt_nonneg h0 h1 s) (sq_nonneg _)
      _ ≤ (r : ℝ) / 4 := variance_ones_le p
  have h2 : (r : ℝ) / 4 = 1 / (4 * r * η ^ 2) * ((r : ℝ) * η) ^ 2 := by
    field_simp
  rw [h2] at hmain
  exact le_of_mul_le_mul_right hmain hpos

/-- 4. Upper tail bound. -/
theorem upper_tail {r : ℕ} (p : Fin r → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hr : 0 < r) (θ η : ℝ) (hη : 0 < η) (hp : ∀ i, p i ≤ θ - η) :
    ∑ s ∈ univ.filter (fun s : Fin r → Bool => θ * r ≤ (ones s : ℝ)), wt p s
      ≤ 1 / (4 * r * η ^ 2) := by
  refine chebyshev_aux p h0 h1 hr hη _ fun s hs => ?_
  have hs' : θ * r ≤ (ones s : ℝ) := (Finset.mem_filter.1 hs).2
  have hsum : ∑ i, p i ≤ (r : ℝ) * (θ - η) := by
    calc ∑ i, p i ≤ ∑ _i : Fin r, (θ - η) := Finset.sum_le_sum fun i _ => hp i
      _ = (r : ℝ) * (θ - η) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrη : (0 : ℝ) ≤ (r : ℝ) * η := mul_nonneg (Nat.cast_nonneg r) hη.le
  exact pow_le_pow_left₀ hrη (by linarith) 2

/-- 5. Lower tail bound. -/
theorem lower_tail {r : ℕ} (p : Fin r → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hr : 0 < r) (θ η : ℝ) (hη : 0 < η) (hp : ∀ i, θ + η ≤ p i) :
    ∑ s ∈ univ.filter (fun s : Fin r → Bool => (ones s : ℝ) < θ * r), wt p s
      ≤ 1 / (4 * r * η ^ 2) := by
  refine chebyshev_aux p h0 h1 hr hη _ fun s hs => ?_
  have hs' : (ones s : ℝ) < θ * r := (Finset.mem_filter.1 hs).2
  have hsum : (r : ℝ) * (θ + η) ≤ ∑ i, p i := by
    calc (r : ℝ) * (θ + η) = ∑ _i : Fin r, (θ + η) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => hp i
  have hrη : (0 : ℝ) ≤ (r : ℝ) * η := mul_nonneg (Nat.cast_nonneg r) hη.le
  have h := pow_le_pow_left₀ hrη (show (r : ℝ) * η ≤ (∑ i, p i) - (ones s : ℝ) by linarith) 2
  calc ((r : ℝ) * η) ^ 2 ≤ ((∑ i, p i) - (ones s : ℝ)) ^ 2 := h
    _ = ((ones s : ℝ) - ∑ i, p i) ^ 2 := by ring

end BernTail

open BernTail

def tail (p cut : ℝ) (r k : ℕ) : ℝ :=
  ∑ s : Fin r → Bool, wt (fun _ => p) s * if cut ≤ (k : ℝ) + ones s then 1 else 0

lemma tail_zero (p cut : ℝ) (k : ℕ) :
    tail p cut 0 k = if cut ≤ (k : ℝ) then 1 else 0 := by
  simp [tail, ones, wt]

lemma tail_succ (p cut : ℝ) (r k : ℕ) :
    tail p cut (r+1) k =
    p * tail p cut r (k+1) + (1-p) * tail p cut r k := by
  unfold tail
  rw [sum_cons, mul_sum, mul_sum]
  simp only [wt_cons, ones_cons, Fin.tail, if_true, Bool.false_eq_true, if_false,
    Nat.cast_add, Nat.cast_one, zero_add, add_assoc, mul_assoc]
  rfl

lemma tail_mono {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (cut : ℝ) (r k : ℕ) :
    tail p cut r k ≤ tail p cut r (k+1) := by
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg (fun _ => hp) (fun _ => hu) s)
  push_cast
  split_ifs <;> norm_num <;> linarith

lemma tail_eq (p θ : ℝ) (r : ℕ) :
    tail p (θ * r) r 0 =
    ∑ s ∈ univ.filter (fun s : Fin r → Bool => θ * r ≤ (ones s : ℝ)),
      wt (fun _ => p) s := by
  simp [tail, sum_filter]

lemma tail_compl (p θ : ℝ) (r : ℕ) :
    1 - tail p (θ * r) r 0 =
    ∑ s ∈ univ.filter (fun s : Fin r → Bool => (ones s : ℝ) < θ * r),
      wt (fun _ => p) s := by
  rw [tail_eq, sub_eq_iff_eq_add', ← sum_wt (r := r) (fun _ => p)]
  simpa only [not_le] using (sum_filter_add_sum_filter_not univ
    (fun s : Fin r → Bool => θ * r ≤ (ones s : ℝ)) (wt (fun _ => p))).symm

lemma mass_nonneg {α : Type} [Fintype α] (x : α → ℂ) : 0 ≤ mass x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma mass_smul {α : Type} [Fintype α] (c : ℂ) (x : α → ℂ) :
    mass (c • x) = ‖c‖ ^ 2 * mass x := by
  simp [mass, mul_pow, mul_sum]

lemma mass_eq_zero {α : Type} [Fintype α] (x : α → ℂ) (h : mass x = 0) : x = 0 := by
  funext i
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖x j‖)).mp h i (mem_univ _)
  simpa using he

lemma mass_cons {n r : ℕ} (x : Blocks n (r+1)) :
    mass x = ∑ t : Fin r → Basis n, mass (fun i => x (Fin.cons i t)) := by
  unfold mass
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => Basis n)),
    Fintype.sum_prod_type_right]
  rfl

namespace Trial
variable {n : ℕ} (T : Trial n)

lemma prob_add (x : State n) : T.prob x + mass (T.run x false) = mass x := by
  have h := T.iso x
  rw [Fintype.sum_bool] at h
  exact h

lemma prob_le (x : State n) : T.prob x ≤ mass x :=
  (le_add_of_nonneg_right (mass_nonneg _)).trans_eq (T.prob_add x)

lemma prob_smul (c : ℂ) (x : State n) :
    T.prob (c • x) = ‖c‖ ^ 2 * T.prob x := by
  simp [prob, mass, T.scale, mul_pow, mul_sum]

lemma prob_bound {p : ℝ} (hp : ∀ x, mass x = 1 → T.prob x ≤ p) (x : State n) :
    T.prob x ≤ p * mass x := by
  rcases (mass_nonneg x).eq_or_lt with h | h
  · exact (T.prob_le x).trans (by rw [← h, mul_zero])
  let c : ℂ := ((Real.sqrt (mass x) : ℝ) : ℂ)⁻¹
  have hc : ‖c‖ ^ 2 = (mass x)⁻¹ := by simp [c, inv_pow, Real.sq_sqrt h.le]
  have hu : mass (c • x) = 1 := by rw [mass_smul, hc, inv_mul_cancel₀ h.ne']
  have hh := hp _ hu
  rwa [T.prob_smul, hc, inv_mul_le_iff₀ h, mul_comm (mass x)] at hh

lemma branch_mass {r : ℕ} (x : Blocks n (r+1)) (b : Bool) :
    ∑ y, mass (T.branch x b y) =
      ∑ t : Fin r → Basis n, mass (T.run (fun i => x (Fin.cons i t)) b) := by
  unfold mass branch
  rw [sum_comm]

lemma branch_total {r : ℕ} (x : Blocks n (r+1)) :
    (∑ y, mass (T.branch x true y)) + (∑ y, mass (T.branch x false y)) = mass x := by
  rw [T.branch_mass, T.branch_mass, ← sum_add_distrib, mass_cons x]
  exact sum_congr rfl fun _ _ => T.prob_add _

lemma branch_bound {p : ℝ} (hp : ∀ x, mass x = 1 → T.prob x ≤ p) {r : ℕ}
    (x : Blocks n (r+1)) : (∑ y, mass (T.branch x true y)) ≤ p * mass x := by
  rw [T.branch_mass, mass_cons x, mul_sum]
  exact sum_le_sum fun _ _ => T.prob_bound hp _

/-- A one-block bound also holds conditionally on every full previous outcome. -/
lemma upper {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hb : ∀ x, mass x = 1 → T.prob x ≤ p)
    (cut : ℝ) (r k : ℕ) (x : Blocks n r) :
    T.repeatMass cut r k x ≤ tail p cut r k * mass x := by
  induction r generalizing k with
  | zero =>
    rw [repeatMass, tail_zero]
    split <;> simp
  | succ r ih =>
    rw [repeatMass, Fintype.sum_bool, tail_succ]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero]
    apply le_trans (add_le_add
      (sum_le_sum (fun y _ => ih (k+1) (T.branch x true y)))
      (sum_le_sum (fun y _ => ih k (T.branch x false y))))
    rw [← mul_sum, ← mul_sum]
    have h := mul_le_mul_of_nonneg_left (T.branch_bound hb x)
      (sub_nonneg.mpr (tail_mono hp hu cut r k))
    linear_combination h + tail p cut r k * T.branch_total x

lemma repeatMass_smul (cut : ℝ) (r k : ℕ) (x : Blocks n r) (z : ℂ) :
    T.repeatMass cut r k (z • x) = ‖z‖ ^ 2 * T.repeatMass cut r k x := by
  induction r generalizing k z with
  | zero =>
    rw [repeatMass, repeatMass, mass_smul]
    split <;> simp
  | succ r ih =>
    rw [repeatMass, repeatMass, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hb : T.branch (z • x) b y = z • T.branch x b y := by
      funext t
      exact T.scale z (fun i => x (Fin.cons i t)) b y
    rw [hb, ih]

def copies (x : State n) (r : ℕ) : Blocks n r := fun t => ∏ i, x (t i)

lemma copies_mass (x : State n) (r : ℕ) : mass (copies x r) = mass x ^ r := by
  unfold mass copies
  simp only [norm_prod, ← prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin r) i => ‖x i‖ ^ 2)]
  simp

lemma copies_branch (x : State n) (r : ℕ) (b : Bool) (y : T.Y) :
    T.branch (copies x (r+1)) b y = T.run x b y • copies x r := by
  funext t
  have e : (fun i => copies x (r+1) (Fin.cons i t)) = copies x r t • x := by
    funext i
    simp [copies, Fin.prod_univ_succ, mul_comm]
  unfold branch
  rw [e, T.scale, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma copies_law (x : State n) (hx : mass x = 1) (cut : ℝ) (r k : ℕ) :
    T.repeatMass cut r k (copies x r) = tail (T.prob x) cut r k := by
  induction r generalizing k with
  | zero => simp [repeatMass, copies_mass, tail_zero]
  | succ r ih =>
    have hf : mass (T.run x false) = 1 - T.prob x := by linarith [T.prob_add x]
    rw [repeatMass, Fintype.sum_bool, tail_succ]
    simp only [T.copies_branch, T.repeatMass_smul, ih, Bool.toNat_true,
      Bool.toNat_false, Nat.add_zero, ← sum_mul]
    rw [← hf]
    rfl


end Trial

theorem amplification {n r : ℕ} (T : Trial n) {θ η ε : ℝ} (hr : 0 < r) (hη : 0 < η)
    (he : 1 / (4 * r * η ^ 2) ≤ min ε (1/16)) :
    ((∃ x, mass x = 1 ∧ θ + η ≤ T.prob x) →
      ∃ w : Blocks n r, mass w = 1 ∧ 1 - ε ≤ T.repeatMass (θ * r) r 0 w) ∧
    ((∀ x, mass x = 1 → T.prob x ≤ θ - η) →
      ∀ w : Blocks n r, T.repeatMass (θ * r) r 0 w ≤ mass w / 16) := by
  constructor
  · rintro ⟨x, hx, hp⟩
    refine ⟨Trial.copies x r, by rw [Trial.copies_mass, hx, one_pow], ?_⟩
    rw [T.copies_law x hx]
    have ht := lower_tail (r := r) (fun _ => T.prob x)
      (fun _ => mass_nonneg _) (fun _ => (T.prob_le x).trans_eq hx)
      hr θ η hη (fun _ => hp)
    rw [← tail_compl] at ht
    linarith only [ht, (le_min_iff.mp he).1]
  · intro h w
    let p := min 1 (θ - η)
    have hb : ∀ x, mass x = 1 → T.prob x ≤ p :=
      fun x hx => le_min ((T.prob_le x).trans_eq hx) (h x hx)
    have hp : 0 ≤ p := by
      let x : State n := fun i => if i = basisIndex n 0 then 1 else 0
      have hx : mass x = 1 := by simp [mass, x, apply_ite (‖·‖), ite_pow]
      exact (mass_nonneg _).trans (hb x hx)
    have hu : p ≤ 1 := min_le_left _ _
    apply (T.upper hp hu hb _ _ _ w).trans
    have ht := upper_tail (r := r) (fun _ => p) (fun _ => hp) (fun _ => hu)
      hr θ η hη (fun _ => min_le_right _ _)
    rw [← tail_eq] at ht
    have hm := mul_le_mul_of_nonneg_right (ht.trans (le_min_iff.mp he).2) (mass_nonneg w)
    linarith only [hm]

/- Pauli expansion and coefficient estimate from Scratch/MatBasis.lean. -/
section
open Matrix Complex

namespace MatBasis

/-- The four standard Hermitian `2 × 2` matrices. -/
def σ : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

/-- Bit `b` of `i` (bit `0` is the least significant one). -/
def bits {k : ℕ} (i : Fin (2 ^ k)) (b : Fin k) : Fin 2 :=
  if Nat.testBit i.val b.val then 1 else 0

/-- The `k`-fold Kronecker product of the `σ (w b)`, by its entries. -/
def S {k : ℕ} (w : Fin k → Fin 4) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  fun i j => ∏ b, σ (w b) (bits i b) (bits j b)

/-- The coefficient of `M` along `S w`. -/
noncomputable def c {k : ℕ} (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (w : Fin k → Fin 4) : ℂ :=
  trace (S w * M) / 2 ^ k

/-! ### Bits -/

theorem bits_injective (k : ℕ) : Function.Injective (bits (k := k)) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < k
  · have := congrFun h ⟨b, hb⟩
    simp only [bits] at this
    cases h1 : Nat.testBit i.val b <;> cases h2 : Nat.testBit j.val b <;> simp_all
  · have hk : 2 ^ k ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hb)
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hk), Nat.testBit_lt_two_pow (j.isLt.trans_le hk)]

theorem bits_bijective (k : ℕ) : Function.Bijective (bits (k := k)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨bits_injective k, by simp⟩

theorem sum_bits {k : ℕ} (f : Fin k → Fin 2 → ℂ) :
    ∑ j : Fin (2 ^ k), ∏ b, f b (bits j b) = ∏ b, ∑ x, f b x := by
  rw [Fintype.prod_sum]
  exact (bits_bijective k).sum_comp (fun g : Fin k → Fin 2 => ∏ b, f b (g b))

theorem prod_ite_bits {k : ℕ} (i j : Fin (2 ^ k)) :
    (∏ b, if bits i b = bits j b then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
  rw [Finset.prod_ite_zero]
  have h : (∀ b ∈ univ, bits i b = bits j b) ↔ i = j :=
    ⟨fun h => bits_injective k (funext fun b => h b (mem_univ b)), fun h _ _ => by rw [h]⟩
  simp only [h, prod_const_one]

/-! ### The `2 × 2` facts -/

theorem σ_star (a : Fin 4) (x y : Fin 2) : star (σ a y x) = σ a x y := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [σ]

theorem σ_sq (a : Fin 4) (x y : Fin 2) :
    ∑ z, σ a x z * σ a z y = if x = y then 1 else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [σ]

theorem σ_trace (a a' : Fin 4) :
    ∑ x, ∑ z, σ a x z * σ a' z x = if a = a' then 2 else 0 := by
  fin_cases a <;> fin_cases a' <;> simp [σ] <;> norm_num

theorem σ_complete (x y l m : Fin 2) :
    ∑ a, σ a l m * σ a x y = 2 * ((if x = m then 1 else 0) * (if y = l then 1 else 0)) := by
  fin_cases x <;> fin_cases y <;> fin_cases l <;> fin_cases m <;>
    simp [σ, Fin.sum_univ_four] <;> norm_num

/-! ### 1. Hermitian, involutive, trace-orthogonal -/

theorem S_isHermitian {k : ℕ} (w : Fin k → Fin 4) : (S w).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, S, star_prod, σ_star]

theorem S_mul_apply {k : ℕ} (w w' : Fin k → Fin 4) (i j : Fin (2 ^ k)) :
    (S w * S w') i j = ∏ b, ∑ z, σ (w b) (bits i b) z * σ (w' b) z (bits j b) := by
  rw [← sum_bits]
  simp only [mul_apply, S, prod_mul_distrib]

theorem S_mul_self {k : ℕ} (w : Fin k → Fin 4) : S w * S w = 1 := by
  ext i j
  rw [S_mul_apply]
  simp only [σ_sq, prod_ite_bits, one_apply]

theorem trace_S_mul_S {k : ℕ} (w w' : Fin k → Fin 4) :
    trace (S w * S w') = if w = w' then 2 ^ k else 0 := by
  simp only [trace, diag_apply, S_mul_apply]
  rw [sum_bits (fun b x => ∑ z, σ (w b) x z * σ (w' b) z x)]
  simp only [σ_trace]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

/-! ### 2. Expansion -/

theorem S_complete {k : ℕ} (i j l m : Fin (2 ^ k)) :
    ∑ w : Fin k → Fin 4, S w l m * S w i j =
      2 ^ k * ((if i = m then 1 else 0) * (if j = l then 1 else 0)) := by
  simp only [S, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun b a => σ a (bits l b) (bits m b) * σ a (bits i b) (bits j b))]
  simp only [σ_complete, prod_mul_distrib, prod_ite_bits]
  simp

theorem expansion {k : ℕ} (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    M = ∑ w : Fin k → Fin 4, c M w • S w := by
  ext i j
  have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have key : ∑ w : Fin k → Fin 4, trace (S w * M) * S w i j = 2 ^ k * M i j := by
    calc ∑ w : Fin k → Fin 4, trace (S w * M) * S w i j
        = ∑ w : Fin k → Fin 4, ∑ l, ∑ m, M m l * (S w l m * S w i j) := by
          refine sum_congr rfl fun w _ => ?_
          simp only [trace, diag_apply, mul_apply, sum_mul]
          exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
      _ = ∑ l, ∑ m, M m l * ∑ w : Fin k → Fin 4, S w l m * S w i j := by
          rw [sum_comm]
          refine sum_congr rfl fun l _ => ?_
          rw [sum_comm]
          simp only [mul_sum]
      _ = 2 ^ k * M i j := by
          simp only [S_complete]
          rw [sum_eq_single j, sum_eq_single i]
          · simp [mul_comm]
          · intro m _ hm; simp [hm.symm]
          · simp
          · intro l _ hl; simp [hl.symm]
          · simp
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, c, div_mul_eq_mul_div]
  rw [← sum_div, key, mul_div_cancel_left₀ _ h2]

theorem c_star {k : ℕ} {M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} (hM : M.IsHermitian)
    (w : Fin k → Fin 4) : star (c M w) = c M w := by
  have h : star (trace (S w * M)) = trace (S w * M) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hM.eq, (S_isHermitian w).eq, trace_mul_comm]
  simp [c, star_div₀, h]

theorem c_real {k : ℕ} {M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} (hM : M.IsHermitian)
    (w : Fin k → Fin 4) : ∃ r : ℝ, c M w = r :=
  Complex.conj_eq_iff_real.mp (c_star hM w)

/-! ### 4. The bound -/

theorem trace_sandwich {n : Type*} [Fintype n] (A M : Matrix n n ℂ) :
    trace (Aᴴ * M * A) = ∑ i, star (A.col i) ⬝ᵥ M *ᵥ (A.col i) := by
  simp only [trace, diag_apply, Matrix.mul_assoc]
  rfl

theorem abs_trace_sandwich_le {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hb : ∀ v : n → ℂ, |(star v ⬝ᵥ M *ᵥ v).re| ≤ (star v ⬝ᵥ v).re) (A : Matrix n n ℂ) :
    |(trace (Aᴴ * M * A)).re| ≤ (trace (Aᴴ * A)).re := by
  have h := trace_sandwich A 1
  rw [Matrix.mul_one] at h
  rw [trace_sandwich, h, re_sum, re_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [one_mulVec]
  exact hb _

theorem norm_c_le_one {k : ℕ} {M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} (hM : M.IsHermitian)
    (hb : ∀ v : Fin (2 ^ k) → ℂ, |(star v ⬝ᵥ M *ᵥ v).re| ≤ (star v ⬝ᵥ v).re)
    (w : Fin k → Fin 4) : ‖c M w‖ ≤ 1 := by
  have hS := S_isHermitian w
  have hSS := S_mul_self w
  have hp := abs_trace_sandwich_le hb (1 + S w)
  have hm := abs_trace_sandwich_le hb (1 - S w)
  have e1 : (1 + S w)ᴴ = 1 + S w := by simp [hS.eq]
  have e2 : (1 - S w)ᴴ = 1 - S w := by simp [hS.eq]
  rw [e1] at hp
  rw [e2] at hm
  have hdiff : trace ((1 + S w) * M * (1 + S w)) - trace ((1 - S w) * M * (1 - S w))
      = 4 * trace (S w * M) := by
    have : (1 + S w) * M * (1 + S w) - (1 - S w) * M * (1 - S w)
        = (2 : ℂ) • (S w * M) + (2 : ℂ) • (M * S w) := by
      simp only [two_smul]; noncomm_ring
    rw [← trace_sub, this, trace_add, trace_smul, trace_smul, trace_mul_comm M]
    simp only [smul_eq_mul]; ring
  have hsum : trace ((1 + S w) * (1 + S w)) + trace ((1 - S w) * (1 - S w))
      = ((4 * 2 ^ k : ℝ) : ℂ) := by
    have : (1 + S w) * (1 + S w) + (1 - S w) * (1 - S w)
        = (2 : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) + (2 : ℂ) • (S w * S w) := by
      simp only [two_smul]; noncomm_ring
    rw [← trace_add, this, hSS, trace_add, trace_smul, trace_one]
    simp only [smul_eq_mul, Fintype.card_fin]; push_cast; ring
  have hd := congrArg Complex.re hdiff
  have hs := congrArg Complex.re hsum
  rw [ofReal_re, add_re] at hs
  rw [sub_re, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, re_ofReal_mul] at hd
  have hT : |(trace (S w * M)).re| ≤ 2 ^ k := by
    rw [abs_le] at hp hm ⊢
    constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
  obtain ⟨r, hr⟩ := c_real hM w
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hre : r = (trace (S w * M)).re / 2 ^ k := by
    have h := congrArg Complex.re hr
    rw [ofReal_re, c, show ((2 : ℂ) ^ k) = ((2 ^ k : ℝ) : ℂ) by push_cast; rfl,
      div_ofReal_re] at h
    exact h.symm
  rw [hr, norm_real, Real.norm_eq_abs, hre, abs_div, abs_of_pos h2, div_le_one h2]
  exact hT

end MatBasis
end

open Matrix MatBasis

abbrev Op (n : ℕ) := Matrix (Basis n) (Basis n) ℂ
abbrev Word := ℕ → Fin 4

def pauli (n : ℕ) (w : Word) : Op n := S (fun i : Fin n => w i)

lemma star_self {n : ℕ} (x : State n) : star x ⬝ᵥ x = (mass x : ℂ) := by
  unfold mass dotProduct
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rfl

lemma expectation_dot {n : ℕ} (M : Op n) (x : State n) :
    expectation M x = (star x ⬝ᵥ M *ᵥ x).re := by
  simp only [expectation, mulVec, dotProduct, Pi.star_apply, mul_sum, mul_assoc]

lemma pauli_mass {n : ℕ} (w : Word) (x : State n) :
    mass (pauli n w *ᵥ x) = mass x := by
  apply Complex.ofReal_injective
  rw [← star_self, ← star_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  unfold pauli
  rw [(S_isHermitian _).eq, S_mul_self, one_mulVec]

lemma expect_smul {n : ℕ} (M : Op n) (x : State n) (z : ℂ) :
    expectation M (z • x) = ‖z‖ ^ 2 * expectation M x := by
  rw [expectation_dot, expectation_dot, mulVec_smul, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.sq_norm,
    ← Complex.re_ofReal_mul, Complex.normSq_eq_conj_mul_self]
  rfl

lemma expect_homogeneous {n : ℕ} (M : Op n)
    (h : ∀ x, mass x = 1 → |expectation M x| ≤ 1) (x : State n) :
    |(star x ⬝ᵥ M *ᵥ x).re| ≤ (star x ⬝ᵥ x).re := by
  rw [← expectation_dot, star_self, Complex.ofReal_re]
  rcases (mass_nonneg x).eq_or_lt with hx | hx
  · rw [mass_eq_zero x hx.symm, expectation_dot]
    simp [mass]
  let z : ℂ := ((Real.sqrt (mass x) : ℝ) : ℂ)⁻¹
  have hz : ‖z‖ ^ 2 = (mass x)⁻¹ := by simp [z, inv_pow, Real.sq_sqrt hx.le]
  have hu : mass (z • x) = 1 := by rw [mass_smul, hz, inv_mul_cancel₀ hx.ne']
  have e := h _ hu
  rwa [expect_smul, abs_mul, abs_of_nonneg (sq_nonneg _), hz, inv_mul_le_iff₀ hx, mul_one] at e

lemma local_hermitian {n : ℕ} {T : LocalTerm} (hv : T.Valid n 5) :
    (show Op T.sites.length from T.matrix).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => (hv.2.2.2.1 i j).symm

lemma local_bound {n : ℕ} {T : LocalTerm} (hv : T.Valid n 5) (w : Fin T.sites.length → Fin 4) :
    |(c T.matrix w).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans
    (norm_c_le_one (local_hermitian hv) (expect_homogeneous T.matrix hv.2.2.2.2) w)

/-- Index b in the Pauli word corresponds to entry b of the reversed site list. -/
def site (T : LocalTerm) (b : Fin T.sites.length) : ℕ :=
  T.sites.reverse.get (Fin.cast (List.length_reverse.symm) b)

lemma site_mem (T : LocalTerm) (b : Fin T.sites.length) : site T b ∈ T.sites :=
  List.mem_reverse.mp (List.get_mem _ _)

lemma mem_site {T : LocalTerm} {j : ℕ} (h : j ∈ T.sites) : ∃ b, site T b = j := by
  obtain ⟨b, rfl⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr h)
  exact ⟨Fin.cast List.length_reverse b, rfl⟩

lemma site_inj {T : LocalTerm} (h : T.sites.Nodup) : Function.Injective (site T) := by
  intro i j hij
  have := (List.nodup_reverse.mpr h).get_inj_iff.mp hij
  exact Fin.ext (congrArg (fun b : Fin T.sites.reverse.length => b.val) this)

lemma fold_bits (l : List ℕ) (i b : ℕ) (h : b < l.length) :
    (l.foldr (fun j a => Nat.bit (i.testBit j) a) 0).testBit b = i.testBit l[b] := by
  induction l generalizing b with
  | nil => simp at h
  | cons j l ih =>
    cases b with
    | zero => simp [Nat.testBit_bit_zero]
    | succ b =>
      rw [List.foldr_cons, Nat.testBit_bit_succ, List.getElem_cons_succ]
      exact ih b (by simpa using h)

lemma restrict_bit (T : LocalTerm) (i : ℕ) (b : Fin T.sites.length) :
    (T.restrictIndex i).val.testBit b.val = i.testBit (site T b) := by
  have he : T.sites.foldl (fun a j => 2*a + if i.testBit j then 1 else 0) 0 =
      T.sites.reverse.foldr (fun j a => Nat.bit (i.testBit j) a) 0 := by
    rw [← List.foldl_reverse (f := fun a j => Nat.bit (i.testBit j) a), List.reverse_reverse]
    have : (fun a j => 2*a + if i.testBit j then 1 else 0) =
        (fun a j => Nat.bit (i.testBit j) a) := by
      funext a j
      rw [Nat.bit_val]
      cases i.testBit j <;> rfl
    rw [this]
  unfold LocalTerm.restrictIndex basisIndex
  rw [he, Nat.testBit_mod_two_pow, decide_eq_true b.isLt, Bool.true_and]
  exact fold_bits T.sites.reverse i b.val (by simp)

def extendWord (T : LocalTerm) (w : Fin T.sites.length → Fin 4) : Word :=
  fun j => ∑ b, if site T b = j then w b else 0

lemma extend_site {T : LocalTerm} (hd : T.sites.Nodup) (w : Fin T.sites.length → Fin 4)
    (b : Fin T.sites.length) : extendWord T w (site T b) = w b := by
  simp [extendWord, (site_inj hd).eq_iff]

lemma extend_out {T : LocalTerm} {j : ℕ} (hj : j ∉ T.sites) (w : Fin T.sites.length → Fin 4) :
    extendWord T w j = 0 := by
  unfold extendWord
  apply sum_eq_zero
  intro b _
  exact if_neg (fun he : site T b = j => hj (he ▸ site_mem T b))

lemma sigma_identity (x y : Fin 2) : σ 0 x y = if x = y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> simp [σ]

lemma pauli_lift {n : ℕ} {T : LocalTerm} (hv : T.Valid n 5)
    (w : Fin T.sites.length → Fin 4) (i j : Basis n) :
    pauli n (extendWord T w) i j =
      if ∀ b : Fin n, b.val ∉ T.sites → i.val.testBit b.val = j.val.testBit b.val then
        S w (T.restrictIndex i.val) (T.restrictIndex j.val)
      else 0 := by
  unfold pauli S
  split
  · rename_i he
    let e : Fin T.sites.length → Fin n := fun b =>
      ⟨site T b, hv.2.2.1 _ (site_mem T b)⟩
    have hin : Function.Injective e := fun _ _ h => site_inj hv.1 (congrArg Fin.val h)
    symm
    refine Fintype.prod_of_injective e hin _ _ ?_ ?_
    · intro b hb
      have hout : b.val ∉ T.sites := by
        intro h
        obtain ⟨k, hk⟩ := mem_site h
        exact hb ⟨k, Fin.ext hk⟩
      simp only [extend_out hout, sigma_identity, bits, he b hout, if_true]
    · intro b
      simp only [e, extend_site hv.1, bits, restrict_bit]
  · rename_i he
    push Not at he
    obtain ⟨b, hout, hdiff⟩ := he
    refine prod_eq_zero (mem_univ b) ?_
    simp only [extend_out hout, sigma_identity]
    have hn : bits i b ≠ bits j b := by
      unfold bits
      cases hi : i.val.testBit b.val <;> cases hj : j.val.testBit b.val <;> simp_all
    exact if_neg hn

lemma lifted_expansion {n : ℕ} {T : LocalTerm} (hv : T.Valid n 5) :
    (show Op n from T.lifted) =
      ∑ w, c T.matrix w • pauli n (extendWord T w) := by
  ext i j
  have h := congrFun (congrFun (expansion T.matrix) (T.restrictIndex i.val)) (T.restrictIndex j.val)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [LocalTerm.lifted, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    pauli_lift hv]
  split <;> simp_all

lemma term_energy {n : ℕ} {T : LocalTerm} (hv : T.Valid n 5) (x : State n) :
    expectation T.lifted x =
      ∑ w, (c T.matrix w).re * expectation (pauli n (extendWord T w)) x := by
  rw [expectation_dot (n := n) T.lifted x]
  refine (congrArg (fun M : Op n => (star x ⬝ᵥ M *ᵥ x).re) (lifted_expansion hv)).trans ?_
  simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine sum_congr rfl fun w _ => ?_
  obtain ⟨r, hr⟩ := c_real (local_hermitian hv) w
  rw [hr, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.ofReal_re, expectation_dot]

/-- Explicit base-four numbering of Pauli words. -/
def numbering (k : ℕ) : (Fin k → Fin 4) ≃ Fin (4 ^ k) := finFunctionFinEquiv

abbrev Entry := ℝ × Word

def blank : Entry := (0, fun _ => 0)

def row (T : LocalTerm) (j : ℕ) : Entry :=
  if h : j < 4 ^ T.sites.length then
    let w := (numbering T.sites.length).symm ⟨j, h⟩
    ((c T.matrix w).re, extendWord T w)
  else blank

def cell (I : Instance) (i j : ℕ) : Entry :=
  if h : i < I.terms.length then row I.terms[i] j else blank

def contrib {n : ℕ} (x : State n) (e : Entry) : ℝ :=
  e.1 * expectation (pauli n e.2) x

lemma cell_bound {I : Instance} (hv : I.Valid 5) (i j : ℕ) : |(cell I i j).1| ≤ 1 := by
  unfold cell row
  split
  · rename_i h
    split
    · exact local_bound (hv.2.2 _ (List.getElem_mem h)) _
    · simp [blank]
  · simp [blank]

lemma row_energy {n : ℕ} {T : LocalTerm} (hv : T.Valid n 5) (x : State n) :
    expectation T.lifted x = ∑ j : Basis 10, contrib x (row T j.val) := by
  have hs : 4 ^ T.sites.length ≤ 2 ^ 10 := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 4) hv.2.1).trans (by decide)
  let e := fun w => Fin.castLE hs (numbering T.sites.length w)
  have hin : Function.Injective e := by
    intro i j h
    apply (numbering _).injective
    exact Fin.ext (congrArg (fun x : Basis 10 => x.val) h)
  rw [term_energy hv]
  refine Fintype.sum_of_injective e hin _ _ ?_ ?_
  · intro j hj
    have hn : ¬j.val < 4 ^ T.sites.length := by
      intro h
      refine hj ⟨(numbering T.sites.length).symm ⟨j.val, h⟩, ?_⟩
      apply Fin.ext
      simp [e]
    simp [row, hn, contrib, blank]
  · intro w
    simp [e, row, contrib]

abbrev RowIndex (I : Instance) := Basis I.terms.length.size
abbrev Slot (I : Instance) := RowIndex I × Basis 10

def lookup (I : Instance) (s : Slot I) := cell I s.1.val s.2.val

lemma card_slot (I : Instance) : Fintype.card (Slot I) = slots I := by
  simp [Slot, RowIndex, Basis, slots, pow_add]

lemma table_energy {I : Instance} (hv : I.Valid 5) (x : State I.qubits) :
    I.energy x = ∑ s : Slot I, contrib x (lookup I s) := by
  have hs : I.terms.length ≤ 2 ^ I.terms.length.size := (Nat.size_le.mp le_rfl).le
  let e : Fin I.terms.length → RowIndex I := Fin.castLE hs
  have hin : Function.Injective e := fun _ _ h =>
    Fin.ext (congrArg (fun i : RowIndex I => i.val) h)
  have hlist : I.energy x =
      ∑ i : Fin I.terms.length, expectation (I.terms.get i).lifted x := by
    rw [← List.sum_ofFn]
    have h := List.map_ofFn (f := I.terms.get) (g := fun T => expectation T.lifted x)
    rw [List.ofFn_get] at h
    exact congrArg List.sum h
  rw [hlist, Fintype.sum_prod_type]
  refine Fintype.sum_of_injective e hin _ _ ?_ ?_
  · intro i hi
    have hn : ¬i.val < I.terms.length := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [lookup, cell, hn, contrib, blank]
  · intro i
    rw [row_energy (hv.2.2 _ (List.get_mem _ i))]
    simp [lookup, cell, e]

def roundBits (a : ℕ) (I : Instance) : ℕ :=
  (8 * slots I * invGap a I).size

def grid (a : ℕ) (I : Instance) : ℕ := 2 ^ roundBits a I

lemma grid_pos (a : ℕ) (I : Instance) : 0 < grid a I := by unfold grid; positivity

lemma grid_error (a : ℕ) (I : Instance) : (1 : ℝ) / grid a I ≤ margin a I := by
  have hk := slots_pos I
  have hg := invGap_pos a I
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (Nat.size_le.mp le_rfl : 8 * slots I * invGap a I < grid a I).le

def plusAt (d : ℕ) (c : ℝ) (j : ℕ) : Bool :=
  decide ((j : ℝ) + 1 ≤ d * (1 + c) / 2)

def polarity (b : Bool) : ℝ := if b then 1 else -1

def approx (d : ℕ) (c : ℝ) : ℝ :=
  (∑ j : Fin d, polarity (plusAt d c j.val)) / d

lemma sign_count {d : ℕ} {c : ℝ} (hc : |c| ≤ 1) :
    (∑ j : Fin d, polarity (plusAt d c j.val)) =
    2 * (⌊(d : ℝ) * (1 + c) / 2⌋₊ : ℝ) - d := by
  let t := (d : ℝ) * (1 + c) / 2
  obtain ⟨hm, hp⟩ := abs_le.mp hc
  have h0 : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by norm_num)
  have hu : ⌊t⌋₊ ≤ d := Nat.floor_le_of_le (by
    dsimp [t]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr hp)])
  have eq : ∀ j : ℕ, polarity (plusAt d c j) =
      2 * (if j < ⌊t⌋₊ then (1 : ℝ) else 0) - 1 := by
    intro j
    have h : (j < ⌊t⌋₊) ↔ (j : ℝ) + 1 ≤ t := by
      rw [← Nat.succ_le_iff, Nat.le_floor_iff h0, Nat.cast_succ]
    simp only [polarity, plusAt, decide_eq_true_eq, h, t]
    split <;> norm_num
  have hr : (range d).filter (fun i => i < ⌊t⌋₊) = range ⌊t⌋₊ := by
    ext i
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le hu
  rw [Fin.sum_univ_eq_sum_range (fun j => polarity (plusAt d c j))]
  simp only [eq, sum_sub_distrib, ← mul_sum, sum_boole, hr, card_range, sum_const,
    nsmul_eq_mul, mul_one]
  rfl

lemma approx_error {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : |c| ≤ 1) :
    |approx d c - c| ≤ 2 / d := by
  have h : 0 < (d : ℝ) := by exact_mod_cast hd
  have ht : 0 ≤ (d : ℝ) * (1+c) / 2 :=
    div_nonneg (mul_nonneg h.le (by linarith [(abs_le.mp hc).1])) (by norm_num)
  rw [approx, sign_count hc, div_sub' h.ne', abs_div, abs_of_pos h,
    div_le_div_iff_of_pos_right h, abs_le]
  have h1 := Nat.floor_le ht
  have h2 := Nat.lt_floor_add_one ((d : ℝ) * (1+c) / 2)
  constructor <;> nlinarith

/-! ## The one-trial measurement

A label `ℓ < 2 ^ labelBits a I` encodes a slot (row in the low bits, then ten bits of Pauli word)
and a dyadic index `j < grid a I` in the high bits. -/

def labelBits (a : ℕ) (I : Instance) : ℕ := I.terms.length.size + 10 + roundBits a I

abbrev Label (a : ℕ) (I : Instance) := Basis (labelBits a I)

def labelSlot (I : Instance) (ℓ : ℕ) : Slot I :=
  (basisIndex _ ℓ, basisIndex 10 (ℓ / 2 ^ I.terms.length.size))

def labelIdx (I : Instance) (ℓ : ℕ) : ℕ := ℓ / 2 ^ (I.terms.length.size + 10)

/-- The sign of the measured Pauli operator for label `ℓ`. -/
def labelSign (a : ℕ) (I : Instance) (ℓ : ℕ) : ℝ :=
  polarity (plusAt (grid a I) (lookup I (labelSlot I ℓ)).1 (labelIdx I ℓ))

def labelWord (I : Instance) (ℓ : ℕ) : Word := (lookup I (labelSlot I ℓ)).2

/-- Unnormalised projection onto the eigenspace of `σ P` for the eigenvalue `-polarity b`. -/
def proj {n : ℕ} (σ : ℝ) (P : Op n) (b : Bool) (x : State n) : State n :=
  fun u => (x u - ((polarity b * σ : ℝ) : ℂ) * (P *ᵥ x) u) / 2

lemma proj_smul {n : ℕ} (σ : ℝ) (P : Op n) (b : Bool) (z : ℂ) (x : State n) (u : Basis n) :
    proj σ P b (z • x) u = z * proj σ P b x u := by
  simp only [proj, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma polarity_sq (b : Bool) : polarity b * polarity b = 1 := by
  cases b <;> simp [polarity]

lemma polarity_true : polarity true = 1 := by simp [polarity]

lemma polarity_false : polarity false = -1 := by simp [polarity]

lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma expectation_re_im {n : ℕ} (M : Op n) (x : State n) :
    expectation M x = ∑ u, ((x u).re * ((M *ᵥ x) u).re + (x u).im * ((M *ᵥ x) u).im) := by
  rw [expectation_dot, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma proj_mass {n : ℕ} {σ : ℝ} (hσ : σ * σ = 1) {P : Op n}
    (hP : ∀ x, mass (P *ᵥ x) = mass x) (b : Bool) (x : State n) :
    mass (proj σ P b x) = (mass x - polarity b * σ * expectation P x) / 2 := by
  have key : ∀ u, ‖proj σ P b x u‖ ^ 2 =
      (‖x u‖ ^ 2 + (polarity b * σ) ^ 2 * ‖(P *ᵥ x) u‖ ^ 2
        - 2 * (polarity b * σ) * ((x u).re * ((P *ᵥ x) u).re + (x u).im * ((P *ᵥ x) u).im)) / 4 := by
    intro u
    simp only [proj, norm_sq_re_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hm := hP x
  have hs := polarity_sq b
  unfold mass at hm ⊢
  have h1 : ∑ u, ‖proj σ P b x u‖ ^ 2 =
      ((∑ u, ‖x u‖ ^ 2) + (polarity b * σ) ^ 2 * (∑ u, ‖(P *ᵥ x) u‖ ^ 2)
        - 2 * (polarity b * σ) *
          ∑ u, ((x u).re * ((P *ᵥ x) u).re + (x u).im * ((P *ᵥ x) u).im)) / 4 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun u _ => key u
  rw [h1, hm, expectation_re_im]
  linear_combination (∑ u, ‖x u‖ ^ 2) / 4 * (polarity b * polarity b) * hσ
    + (∑ u, ‖x u‖ ^ 2) / 4 * hs

def trialScale (a : ℕ) (I : Instance) : ℂ :=
  ((Real.sqrt (2 ^ labelBits a I) : ℝ) : ℂ)⁻¹

lemma trialScale_sq (a : ℕ) (I : Instance) : ‖trialScale a I‖ ^ 2 = 1 / 2 ^ labelBits a I := by
  have h : (0 : ℝ) ≤ 2 ^ labelBits a I := by positivity
  simp [trialScale, inv_pow, Real.sq_sqrt h]

lemma labelSign_sq (a : ℕ) (I : Instance) (ℓ : ℕ) : labelSign a I ℓ * labelSign a I ℓ = 1 :=
  polarity_sq _

lemma run_mass (a : ℕ) (I : Instance) (b : Bool) (x : State I.qubits) :
    ∑ y : Label a I × Basis I.qubits, ‖trialScale a I *
      proj (labelSign a I y.1.val) (pauli I.qubits (labelWord I y.1.val)) b x y.2‖ ^ 2 =
    ∑ ℓ : Label a I, (mass x - polarity b * labelSign a I ℓ.val *
      expectation (pauli I.qubits (labelWord I ℓ.val)) x) / 2 / 2 ^ labelBits a I := by
  have e : ∀ ℓ : Label a I, ∑ u, ‖trialScale a I *
        proj (labelSign a I ℓ.val) (pauli I.qubits (labelWord I ℓ.val)) b x u‖ ^ 2 =
      (mass x - polarity b * labelSign a I ℓ.val *
        expectation (pauli I.qubits (labelWord I ℓ.val)) x) / 2 / 2 ^ labelBits a I := by
    intro ℓ
    have h : ∑ u, ‖trialScale a I *
          proj (labelSign a I ℓ.val) (pauli I.qubits (labelWord I ℓ.val)) b x u‖ ^ 2 =
        ‖trialScale a I‖ ^ 2 *
          mass (proj (labelSign a I ℓ.val) (pauli I.qubits (labelWord I ℓ.val)) b x) := by
      simp only [norm_mul, mul_pow, mass, mul_sum]
    rw [h, proj_mass (labelSign_sq a I ℓ.val) (pauli_mass (n := I.qubits) (labelWord I ℓ.val)) b x,
      trialScale_sq]
    ring
  exact (Fintype.sum_prod_type _).trans (sum_congr rfl fun ℓ _ => e ℓ)

lemma card_label (a : ℕ) (I : Instance) :
    (Fintype.card (Label a I) : ℝ) = 2 ^ labelBits a I := by
  simp [Label, Basis]

lemma run_total (a : ℕ) (I : Instance) (x : State I.qubits) :
    ∑ b, ∑ y : Label a I × Basis I.qubits, ‖trialScale a I *
      proj (labelSign a I y.1.val) (pauli I.qubits (labelWord I y.1.val)) b x y.2‖ ^ 2 =
    mass x := by
  rw [Fintype.sum_bool, run_mass, run_mass, ← sum_add_distrib]
  have h : ∀ ℓ : Label a I,
      (mass x - polarity true * labelSign a I ℓ.val *
        expectation (pauli I.qubits (labelWord I ℓ.val)) x) / 2 / 2 ^ labelBits a I +
      (mass x - polarity false * labelSign a I ℓ.val *
        expectation (pauli I.qubits (labelWord I ℓ.val)) x) / 2 / 2 ^ labelBits a I =
      mass x / 2 ^ labelBits a I := by
    intro ℓ
    rw [polarity_true, polarity_false]
    ring
  simp only [h]
  rw [sum_const, card_univ, nsmul_eq_mul, card_label]
  have h2 : (2 : ℝ) ^ labelBits a I ≠ 0 := by positivity
  field_simp

def trial (a : ℕ) (I : Instance) : Trial I.qubits where
  Y := Label a I × Basis I.qubits
  finite := inferInstance
  run x b (y : Label a I × Basis I.qubits) := trialScale a I *
    proj (labelSign a I y.1.val) (pauli I.qubits (labelWord I y.1.val)) b x y.2
  scale z x b y := by
    simp only [proj_smul]
    ring
  iso x := run_total a I x

lemma add_mul_lt_mul' {a b m n : ℕ} (ha : a < m) (hb : b < n) : a + m * b < m * n :=
  calc a + m * b < m + m * b := Nat.add_lt_add_right ha _
    _ = m * (b + 1) := by ring
    _ ≤ m * n := Nat.mul_le_mul_left _ hb

lemma mod_div_aux {m a c : ℕ} (ha : a < m) : (a + m * c) % m = a ∧ (a + m * c) / m = c :=
  ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
   by rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt ha), Nat.div_eq_of_lt ha, zero_add]⟩

/-- Reindexing a sum over labels by (slot, dyadic index). -/
lemma sum_digits (r g : ℕ) (F : Basis r × Basis 10 → ℕ → ℝ) :
    ∑ ℓ : Basis (r + 10 + g),
        F (basisIndex r ℓ.val, basisIndex 10 (ℓ.val / 2 ^ r)) (ℓ.val / 2 ^ (r + 10)) =
      ∑ s : Basis r × Basis 10, ∑ j : Basis g, F s j.val := by
  have hL : 2 ^ r * (2 ^ 10 * 2 ^ g) = 2 ^ (r + 10 + g) := by ring
  let e : (Basis r × Basis 10) × Basis g → Basis (r + 10 + g) := fun p =>
    ⟨p.1.1.val + 2 ^ r * (p.1.2.val + 2 ^ 10 * p.2.val),
      lt_of_lt_of_eq (add_mul_lt_mul' p.1.1.isLt (add_mul_lt_mul' p.1.2.isLt p.2.isLt)) hL⟩
  have dec : ∀ p, (basisIndex r (e p).val, basisIndex 10 ((e p).val / 2 ^ r)) = p.1 ∧
      (e p).val / 2 ^ (r + 10) = p.2.val := by
    rintro ⟨⟨i, k⟩, j⟩
    obtain ⟨h1, h2⟩ := mod_div_aux (c := k.val + 2 ^ 10 * j.val) i.isLt
    obtain ⟨h3, h4⟩ := mod_div_aux (c := j.val) k.isLt
    refine ⟨Prod.ext (Fin.ext h1) (Fin.ext ?_), ?_⟩
    · show (i.val + 2 ^ r * (k.val + 2 ^ 10 * j.val)) / 2 ^ r % 2 ^ 10 = k.val
      rw [h2, h3]
    · show (i.val + 2 ^ r * (k.val + 2 ^ 10 * j.val)) / 2 ^ (r + 10) = j.val
      rw [pow_add, ← Nat.div_div_eq_div_mul, h2, h4]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective e ?_ _ _ fun p => ?_
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q h => ?_, by simp [Fintype.card_prod, Basis, pow_add]⟩
    have hp := dec p
    have hq := dec q
    rw [h] at hp
    exact Prod.ext (hp.1.symm.trans hq.1) (Fin.ext (hp.2.symm.trans hq.2))
  · show F p.1 p.2.val = F (basisIndex r (e p).val, basisIndex 10 ((e p).val / 2 ^ r))
      ((e p).val / 2 ^ (r + 10))
    rw [(dec p).1, (dec p).2]

lemma pauli_expect_le {n : ℕ} (w : Word) (x : State n) :
    |expectation (pauli n w) x| ≤ mass x := by
  have h1 := proj_mass (σ := 1) (by norm_num) (pauli_mass (n := n) w) true x
  have h2 := proj_mass (σ := 1) (by norm_num) (pauli_mass (n := n) w) false x
  have p1 := mass_nonneg (proj 1 (pauli n w) true x)
  have p2 := mass_nonneg (proj 1 (pauli n w) false x)
  rw [polarity_true] at h1
  rw [polarity_false] at h2
  rw [abs_le]
  constructor <;> linarith

lemma prob_formula (a : ℕ) (I : Instance) (x : State I.qubits) (hx : mass x = 1) :
    (trial a I).prob x = (slots I - ∑ s : Slot I, approx (grid a I) (lookup I s).1 *
      expectation (pauli I.qubits (lookup I s).2) x) / (2 * slots I) := by
  have hrun : (trial a I).prob x = ∑ ℓ : Label a I, (mass x - polarity true *
      labelSign a I ℓ.val * expectation (pauli I.qubits (labelWord I ℓ.val)) x) / 2 /
        2 ^ labelBits a I :=
    run_mass a I true x
  have hsum : ∑ ℓ : Label a I, labelSign a I ℓ.val *
        expectation (pauli I.qubits (labelWord I ℓ.val)) x =
      ∑ s : Slot I, ∑ j : Fin (grid a I), polarity (plusAt (grid a I) (lookup I s).1 j.val) *
        expectation (pauli I.qubits (lookup I s).2) x :=
    sum_digits I.terms.length.size (roundBits a I) (fun s j =>
      polarity (plusAt (grid a I) (lookup I s).1 j) * expectation (pauli I.qubits (lookup I s).2) x)
  have hD : (grid a I : ℝ) ≠ 0 := by exact_mod_cast (grid_pos a I).ne'
  have hK : (slots I : ℝ) ≠ 0 := by exact_mod_cast (slots_pos I).ne'
  have hA : ∀ s : Slot I, ∑ j : Fin (grid a I), polarity (plusAt (grid a I) (lookup I s).1 j.val) *
        expectation (pauli I.qubits (lookup I s).2) x =
      grid a I * (approx (grid a I) (lookup I s).1 * expectation (pauli I.qubits (lookup I s).2) x) := by
    intro s
    rw [← sum_mul, approx]
    field_simp
  have hL : (2 : ℝ) ^ labelBits a I = slots I * grid a I := by
    unfold labelBits grid slots
    push_cast
    ring
  rw [hrun, hx, polarity_true]
  simp only [one_mul]
  rw [← sum_div, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_label, hsum]
  simp only [hA]
  rw [← mul_sum, hL]
  field_simp

/-- (a) The trial with the dyadically rounded sign table is accurate within `margin`. -/
theorem trial_accuracy (a : ℕ) (I : Instance) (hv : I.Valid 5) :
    accuracy a I (trial a I) := by
  intro x hx
  have hK : (0 : ℝ) < slots I := by exact_mod_cast slots_pos I
  have hK' : (slots I : ℝ) ≠ 0 := hK.ne'
  have hD : (0 : ℝ) < grid a I := by exact_mod_cast grid_pos a I
  have key : (trial a I).prob x - (1 - I.energy x / slots I) / 2 =
      (∑ s : Slot I, ((lookup I s).1 - approx (grid a I) (lookup I s).1) *
        expectation (pauli I.qubits (lookup I s).2) x) / (2 * slots I) := by
    rw [prob_formula a I x hx, table_energy hv x]
    simp only [contrib, sub_mul, sum_sub_distrib]
    field_simp
    ring
  have hE : ∀ s : Slot I, |expectation (pauli I.qubits (lookup I s).2) x| ≤ 1 := fun s =>
    (pauli_expect_le _ x).trans_eq hx
  have hC : ∀ s : Slot I, |approx (grid a I) (lookup I s).1 - (lookup I s).1| ≤ 2 / grid a I :=
    fun s => approx_error (grid_pos a I) (cell_bound hv _ _)
  have hb : |∑ s : Slot I, ((lookup I s).1 - approx (grid a I) (lookup I s).1) *
        expectation (pauli I.qubits (lookup I s).2) x| ≤ slots I * (2 / grid a I) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hc : ∑ _s : Slot I, (2 / grid a I : ℝ) = slots I * (2 / grid a I) := by
      rw [sum_const, card_univ, card_slot, nsmul_eq_mul]
    refine (sum_le_sum fun s _ => ?_).trans_eq hc
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul (hC s) (hE s) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  rw [key, abs_div, abs_of_pos (mul_pos two_pos hK), div_le_iff₀ (mul_pos two_pos hK)]
  calc _ ≤ (slots I : ℝ) * (2 / grid a I) := hb
    _ = 2 * slots I * (1 / grid a I) := by ring
    _ ≤ 2 * slots I * margin a I := mul_le_mul_of_nonneg_left (grid_error a I) (by positivity)
    _ = margin a I * (2 * slots I) := by ring

/-! ## The physical circuit in the gate language -/

def gX (q : ℕ) : List Gate := [.h q, .t q, .t q, .t q, .t q, .h q]
def gZ (q : ℕ) : List Gate := List.replicate 4 (.t q)
def gS (q : ℕ) : List Gate := List.replicate 2 (.t q)
def gSdg (q : ℕ) : List Gate := List.replicate 6 (.t q)
def gTdg (q : ℕ) : List Gate := List.replicate 7 (.t q)

/-- Doubly controlled phase flip as a phase polynomial with seven `T` rotations. -/
def gCCZ (a b c : ℕ) : List Gate :=
  [.t a, .t b, .t c, .cnot a b] ++ gTdg b ++ [.cnot b c, .t c, .cnot a b, .cnot b c] ++
    gTdg c ++ [.cnot a c, .cnot b c] ++ gTdg c ++ [.cnot b c]

def gCCX (a b c : ℕ) : List Gate := [.h c] ++ gCCZ a b c ++ [.h c]
def gCZ (c t : ℕ) : List Gate := [.h t, .cnot c t, .h t]
def gCY (c t : ℕ) : List Gate := gSdg t ++ [.cnot c t] ++ gS t

/-- Controlled single-qubit Pauli (`0` identity, `1` X, `2` Y, `3` Z). -/
def gCP (c t : ℕ) (k : Fin 4) : List Gate :=
  if k = 1 then [.cnot c t] else if k = 2 then gCY c t else if k = 3 then gCZ c t else []

/-- Controlled swap of `x` and `y`. -/
def gCSwap (c x y : ℕ) : List Gate := [.cnot y x] ++ gCCX c x y ++ [.cnot y x]

/-- Qubit layout: `n` witness qubits per block, `r` blocks, `w` label bits per block. -/
structure Lay where
  n : ℕ
  r : ℕ
  w : ℕ

/-- Measurement data of each label: Pauli type on each witness qubit, negative sign. -/
structure Table where
  word : ℕ → ℕ → Fin 4
  neg : ℕ → Bool

namespace Lay
variable (L : Lay) (D : Table)

def wit (k q : ℕ) : ℕ := k * L.n + q
def lab (k p : ℕ) : ℕ := L.r * L.n + k * L.w + p
def out (k : ℕ) : ℕ := L.r * L.n + L.r * L.w + k
def cnt (p : ℕ) : ℕ := L.r * L.n + L.r * L.w + L.r + p
def res : ℕ := L.r * L.n + L.r * L.w + L.r + (L.r + 1)
def scr (p : ℕ) : ℕ := L.res + 1 + p
def size : ℕ := L.res + 1 + L.w

def flips (k ℓ : ℕ) : List Gate :=
  (List.range L.w).flatMap fun p => if ℓ.testBit p then [] else gX (L.lab k p)

def chainStep (k p : ℕ) : List Gate :=
  if p = 0 then gCCX (L.out k) (L.lab k 0) (L.scr 0)
  else gCCX (L.scr (p - 1)) (L.lab k p) (L.scr p)

def chain (k : ℕ) : List Gate := (List.range L.w).flatMap (L.chainStep k)
def unchain (k : ℕ) : List Gate := (List.range L.w).reverse.flatMap (L.chainStep k)

def body (k ℓ : ℕ) : List Gate :=
  (List.range L.n).flatMap (fun q => gCP (L.scr (L.w - 1)) (L.wit k q) (D.word ℓ q)) ++
    if D.neg ℓ then gZ (L.scr (L.w - 1)) else []

def gadget (k ℓ : ℕ) : List Gate :=
  L.flips k ℓ ++ L.chain k ++ L.body D k ℓ ++ L.unchain k ++ L.flips k ℓ

def increment (k : ℕ) : List Gate :=
  (List.range L.r).reverse.flatMap fun p => gCSwap (L.out k) (L.cnt (p + 1)) (L.cnt p)

def block (k : ℕ) : List Gate :=
  (List.range L.w).map (fun p => Gate.h (L.lab k p)) ++ [Gate.h (L.out k)] ++
    (List.range (2 ^ L.w)).flatMap (L.gadget D k) ++ [Gate.h (L.out k)] ++ L.increment k

def finals (cut : ℚ) : List Gate :=
  ((List.range (L.r + 1)).filter fun (p : ℕ) => decide (cut ≤ (p : ℚ))).map
    fun p => Gate.cnot (L.cnt p) L.res

def swap0 : List Gate := [.cnot 0 L.res, .cnot L.res 0, .cnot 0 L.res]

def gates (cut : ℚ) : List Gate :=
  gX (L.cnt 0) ++ (List.range L.r).flatMap (L.block D) ++ L.finals cut ++ L.swap0

def circuit (cut : ℚ) : Circuit where
  qubits := L.size
  gates := L.gates D cut
  outputBits := L.r * L.n

end Lay

def layout (a : ℕ) (δ : ℚ) (I : Instance) : Lay := ⟨I.qubits, reps a δ I, labelBits a I⟩

def table (a : ℕ) (I : Instance) : Table where
  word ℓ q := labelWord I ℓ q
  neg ℓ := decide (labelSign a I ℓ < 0)

def cutQ (a : ℕ) (δ : ℚ) (I : Instance) : ℚ := threshold I * reps a δ I

def verifier (a : ℕ) (δ : ℚ) (I : Instance) : Circuit :=
  (layout a δ I).circuit (table a I) (cutQ a δ I)

private def GatesValid (N : ℕ) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.Valid N

private theorem gatesValid_append (N : ℕ) (xs ys : List Gate) :
    GatesValid N (xs ++ ys) ↔ GatesValid N xs ∧ GatesValid N ys := by
  simp [GatesValid, List.mem_append, or_imp, forall_and]

private theorem gatesValid_flatMap {α : Type} (N : ℕ) (xs : List α) (f : α → List Gate) :
    GatesValid N (xs.flatMap f) ↔ ∀ x ∈ xs, GatesValid N (f x) := by
  simp [GatesValid, List.mem_flatMap, forall_exists_index, and_imp]
  aesop

private theorem gatesValid_map {α : Type} (N : ℕ) (xs : List α) (f : α → Gate) :
    GatesValid N (xs.map f) ↔ ∀ x ∈ xs, (f x).Valid N := by
  simp [GatesValid]

private theorem gCCX_valid {N a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : GatesValid N (gCCX a b c) := by
  simp [gCCX, gCCZ, gTdg, GatesValid, Gate.Valid, ha, hb, hc, hab, hac, hbc]

private theorem gCP_valid {N c t : ℕ} (hc : c < N) (ht : t < N)
    (hct : c ≠ t) (k : Fin 4) : GatesValid N (gCP c t k) := by
  unfold gCP
  split_ifs <;> simp [gCY, gCZ, gSdg, gS, GatesValid, Gate.Valid, hc, ht, hct]

private theorem Lay.circuit_valid (L : Lay) (D : Table) (cut : ℚ) (hw : 0 < L.w) :
    (L.circuit D cut).Valid ∧ 0 < (L.circuit D cut).qubits := by
  have hsize : 0 < L.size := by
    dsimp [Lay.size]
    omega
  have hout {k : ℕ} (hk : k < L.r) : L.out k < L.cnt 0 := by
    dsimp [Lay.out, Lay.cnt]
    omega
  have hcnt {p : ℕ} (hp : p ≤ L.r) : L.cnt p < L.res := by
    dsimp [Lay.cnt, Lay.res]
    omega
  have hres : L.res < L.size := by
    dsimp [Lay.size]
    omega
  have hscr {p : ℕ} (hp : p < L.w) : L.scr p < L.size := by
    dsimp [Lay.scr, Lay.size]
    omega
  have hscr_lo (p : ℕ) : L.res < L.scr p := by
    dsimp [Lay.scr]
    omega
  have hlab {k p : ℕ} (hk : k < L.r) (hp : p < L.w) :
      L.lab k p < L.out 0 := by
    have h := Nat.mul_le_mul_right L.w (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at h
    dsimp [Lay.lab, Lay.out]
    omega
  have hwit {k q : ℕ} (hk : k < L.r) (hq : q < L.n) :
      L.wit k q < L.r * L.n := by
    have h := Nat.mul_le_mul_right L.n (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at h
    dsimp [Lay.wit]
    omega
  have hbase : L.r * L.n ≤ L.out 0 := by simp [Lay.out]
  have houts {k : ℕ} (hk : k < L.r) : L.out k < L.res :=
    (hout hk).trans (hcnt (Nat.zero_le _))
  have hlabs {k p : ℕ} (hk : k < L.r) (hp : p < L.w) : L.lab k p < L.res :=
    (hlab hk hp).trans (houts (Nat.zero_lt_of_lt hk))
  have hstep {k p : ℕ} (hk : k < L.r) (hp : p < L.w) :
      GatesValid L.size (L.chainStep k p) := by
    unfold Lay.chainStep
    split
    · apply gCCX_valid ((houts hk).trans hres) ((hlabs hk hw).trans hres) (hscr hw)
      · have h := hlab hk hw
        dsimp [Lay.out] at h ⊢
        omega
      · exact ne_of_lt ((houts hk).trans (hscr_lo _))
      · exact ne_of_lt ((hlabs hk hw).trans (hscr_lo _))
    · rename_i hp0
      apply gCCX_valid (hscr (by omega)) ((hlabs hk hp).trans hres) (hscr hp)
      · exact ne_of_gt ((hlabs hk hp).trans (hscr_lo _))
      · dsimp [Lay.scr]
        omega
      · exact ne_of_lt ((hlabs hk hp).trans (hscr_lo _))
  have hgadget {k : ℕ} (hk : k < L.r) (ℓ : ℕ) :
      GatesValid L.size (L.gadget D k ℓ) := by
    have hflip : GatesValid L.size (L.flips k ℓ) := by
      rw [Lay.flips, gatesValid_flatMap]
      intro p hp
      have h := (hlabs hk (List.mem_range.mp hp)).trans hres
      split <;> simp [gX, GatesValid, Gate.Valid, h]
    have hchain : GatesValid L.size (L.chain k) := by
      rw [Lay.chain, gatesValid_flatMap]
      exact fun p hp => hstep hk (List.mem_range.mp hp)
    have hunchain : GatesValid L.size (L.unchain k) := by
      rw [Lay.unchain, gatesValid_flatMap]
      exact fun p hp => hstep hk (List.mem_range.mp (List.mem_reverse.mp hp))
    have hs : L.scr (L.w - 1) < L.size := hscr (by omega)
    have hbody : GatesValid L.size (L.body D k ℓ) := by
      rw [Lay.body, gatesValid_append, gatesValid_flatMap]
      constructor
      · intro q hq
        have h := ((hwit hk (List.mem_range.mp hq)).trans_le hbase).trans
          ((houts (Nat.zero_lt_of_lt hk)).trans (hscr_lo (L.w - 1)))
        exact gCP_valid hs (h.trans hs) (ne_of_gt h) _
      · split <;> simp [gZ, GatesValid, Gate.Valid, hs]
    simp only [Lay.gadget, List.append_assoc, gatesValid_append]
    exact ⟨hflip, hchain, hbody, hunchain, hflip⟩
  have hblock {k : ℕ} (hk : k < L.r) : GatesValid L.size (L.block D k) := by
    have ho := (houts hk).trans hres
    simp only [Lay.block, List.append_assoc, gatesValid_append, gatesValid_map, gatesValid_flatMap]
    refine ⟨fun p hp => (hlabs hk (List.mem_range.mp hp)).trans hres,
      ?_, fun ℓ _ => hgadget hk ℓ, ?_, ?_⟩
    · simpa [GatesValid, Gate.Valid] using ho
    · simpa [GatesValid, Gate.Valid] using ho
    · rw [Lay.increment, gatesValid_flatMap]
      intro p hp
      have hp := List.mem_range.mp (List.mem_reverse.mp hp)
      have h₁ := (hcnt hp.le).trans hres
      have h₂ := (hcnt (Nat.succ_le_of_lt hp)).trans hres
      have h₁₂ : L.cnt p < L.cnt (p + 1) := by
        dsimp [Lay.cnt]
        omega
      have h₀₁ : L.out k < L.cnt p := by
        have h := hout hk
        dsimp [Lay.cnt] at h ⊢
        omega
      have hswap : GatesValid L.size [Gate.cnot (L.cnt p) (L.cnt (p + 1))] := by
        simpa [GatesValid, Gate.Valid] using And.intro h₁ (And.intro h₂ h₁₂.ne)
      simp only [gCSwap, List.append_assoc, gatesValid_append]
      exact ⟨hswap, gCCX_valid ho h₂ h₁ (h₀₁.trans h₁₂).ne h₀₁.ne h₁₂.ne.symm, hswap⟩
  refine ⟨⟨hbase.trans (Nat.le_trans ?_ hres.le), ?_⟩, hsize⟩
  · dsimp [Lay.out, Lay.res]
    omega
  change GatesValid L.size (L.gates D cut)
  simp only [Lay.gates, List.append_assoc, gatesValid_append, gatesValid_flatMap]
  refine ⟨?_, fun k hk => hblock (List.mem_range.mp hk), ?_, ?_⟩
  · have h := (hcnt (Nat.zero_le _)).trans hres
    simp [gX, GatesValid, Gate.Valid, h]
  · rw [Lay.finals, gatesValid_map]
    intro p hp
    have h := hcnt (Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hp).1))
    exact ⟨h.trans hres, hres, h.ne⟩
  · have hr : 0 < L.res := by
      dsimp [Lay.res]
      omega
    simp [Lay.swap0, GatesValid, Gate.Valid, hsize, hres, hr.ne, hr.ne']

/-- (b1) Gate validity. -/
theorem verifier_valid (a : ℕ) (δ : ℚ) (I : Instance) :
    (verifier a δ I).Valid ∧ 0 < (verifier a δ I).qubits := by
  apply Lay.circuit_valid
  change 0 < labelBits a I
  unfold labelBits
  omega

/-- Block amplitudes placed on the low `r * n` qubits, block `k` on qubits `k * n + q`. -/
def embed (n r N : ℕ) (w : Blocks n r) : State N := fun i =>
  if h : i.val < (2 ^ n) ^ r then w (finFunctionFinEquiv.symm ⟨i.val, h⟩) else 0

private theorem verifier_embed_bound (a : ℕ) (δ : ℚ) (I : Instance) :
    (2 ^ I.qubits) ^ reps a δ I ≤ 2 ^ (verifier a δ I).qubits := by
  rw [← pow_mul, Nat.mul_comm I.qubits]
  exact Nat.pow_le_pow_right (by decide) (verifier_valid a δ I).1.1

/-- (b2) Initialized-register correspondence. -/
theorem embed_spec (a : ℕ) (δ : ℚ) (I : Instance) (w : Blocks I.qubits (reps a δ I)) :
    initialized (verifier a δ I) (embed _ _ _ w) ∧ mass (embed _ _ (verifier a δ I).qubits w) = mass w := by
  constructor
  · intro i hi
    change 2 ^ (reps a δ I * I.qubits) ≤ i.val at hi
    rw [Nat.mul_comm, pow_mul] at hi
    simp [embed, not_lt.mpr hi]
  · let E : (Fin (reps a δ I) → Basis I.qubits) ≃ Fin ((2 ^ I.qubits) ^ reps a δ I) :=
      finFunctionFinEquiv
    let e : (Fin (reps a δ I) → Basis I.qubits) → Basis (verifier a δ I).qubits :=
      fun t => ⟨(E t).val, (E t).isLt.trans_le (verifier_embed_bound a δ I)⟩
    have he : Function.Injective e := by
      intro t u h
      apply E.injective
      exact Fin.ext (congrArg (fun i : Basis (verifier a δ I).qubits => i.val) h)
    unfold mass
    symm
    refine Fintype.sum_of_injective e he _ _ ?_ ?_
    · intro i hi
      have hn : ¬i.val < (2 ^ I.qubits) ^ reps a δ I := by
        intro h
        apply hi
        refine ⟨E.symm ⟨i.val, h⟩, Fin.ext ?_⟩
        change (E (E.symm ⟨i.val, h⟩)).val = i.val
        rw [Equiv.apply_symm_apply]
      simp [embed, hn]
    · intro t
      change ‖w t‖ ^ 2 =
        ‖(if h : (E t).val < (2 ^ I.qubits) ^ reps a δ I then
          w (E.symm ⟨(E t).val, h⟩) else 0)‖ ^ 2
      rw [dif_pos (E t).isLt]
      change ‖w t‖ ^ 2 = ‖w (E.symm (E t))‖ ^ 2
      rw [Equiv.symm_apply_apply]

theorem embed_surj (a : ℕ) (δ : ℚ) (I : Instance) (x : State (verifier a δ I).qubits)
    (hx : initialized (verifier a δ I) x) : ∃ w : Blocks I.qubits (reps a δ I), embed _ _ _ w = x := by
  let E : (Fin (reps a δ I) → Basis I.qubits) ≃ Fin ((2 ^ I.qubits) ^ reps a δ I) :=
    finFunctionFinEquiv
  refine ⟨fun t => x ⟨(E t).val, (E t).isLt.trans_le (verifier_embed_bound a δ I)⟩, ?_⟩
  funext i
  unfold embed
  split
  · rename_i h
    apply congrArg x
    apply Fin.ext
    change (E (E.symm ⟨i.val, h⟩)).val = i.val
    rw [Equiv.apply_symm_apply]
  · rename_i h
    symm
    apply hx
    change 2 ^ (reps a δ I * I.qubits) ≤ i.val
    rw [Nat.mul_comm, pow_mul]
    exact Nat.le_of_not_gt h

/-! ## Proof of verifier_accept: semantics of the verifier circuit -/

/-! ## Semantics of the verifier circuit

### Bits of basis indices -/

def bit {N : ℕ} (i : Basis N) (b : ℕ) : Bool := i.val.testBit b

lemma bit_ge {N : ℕ} (i : Basis N) {b : ℕ} (h : N ≤ b) : bit i b = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) h))

lemma ext_bit {N : ℕ} {i j : Basis N} (h : ∀ b < N, bit i b = bit j b) : i = j := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < N
  · exact h b hb
  · exact (bit_ge i (not_lt.mp hb)).trans (bit_ge j (not_lt.mp hb)).symm

lemma flip_val' {N b : ℕ} (hb : b < N) (i : Basis N) : (flip b i).val = i.val ^^^ 2 ^ b := by
  change (i.val ^^^ 2 ^ b) % 2 ^ N = _
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow i.2 (Nat.pow_lt_pow_right (by norm_num) hb))

lemma bit_flip {N c : ℕ} (hc : c < N) (i : Basis N) (b : ℕ) :
    bit (flip c i) b = (bit i b ^^ decide (c = b)) := by
  unfold bit
  rw [flip_val' hc, Nat.testBit_xor, Nat.testBit_two_pow]

lemma bit_flip_self {N c : ℕ} (hc : c < N) (i : Basis N) : bit (flip c i) c = !bit i c := by
  rw [bit_flip hc]; simp

lemma bit_flip_ne {N c b : ℕ} (hc : c < N) (h : c ≠ b) (i : Basis N) :
    bit (flip c i) b = bit i b := by
  rw [bit_flip hc]; simp [h]

lemma flip_flip' {N c : ℕ} (hc : c < N) (i : Basis N) : flip c (flip c i) = i :=
  ext_bit fun b _ => by rw [bit_flip hc, bit_flip hc, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma flip_comm {N c d : ℕ} (hc : c < N) (hd : d < N) (i : Basis N) :
    flip c (flip d i) = flip d (flip c i) :=
  ext_bit fun b _ => by
    rw [bit_flip hc, bit_flip hd, bit_flip hd, bit_flip hc, Bool.xor_assoc, Bool.xor_comm (decide (d = b)),
      ← Bool.xor_assoc]

/-! ### Gates, pointwise -/

/-- Running a gate list. -/
def run {N : ℕ} (gs : List Gate) (ψ : State N) : State N := gs.foldl (fun y g => g.apply y) ψ

lemma run_append {N : ℕ} (g₁ g₂ : List Gate) (ψ : State N) :
    run (g₁ ++ g₂) ψ = run g₂ (run g₁ ψ) := List.foldl_append

lemma run_cons {N : ℕ} (g : Gate) (gs : List Gate) (ψ : State N) :
    run (g :: gs) ψ = run gs (g.apply ψ) := rfl

lemma run_nil {N : ℕ} (ψ : State N) : run [] ψ = ψ := rfl

lemma run_flatMap_cons {N : ℕ} {α : Type} (f : α → List Gate) (a : α) (l : List α) (ψ : State N) :
    run ((a :: l).flatMap f) ψ = run (l.flatMap f) (run (f a) ψ) := by
  rw [List.flatMap_cons, run_append]

def omg : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) / 4)

lemma omg_pow4 : omg ^ 4 = -1 := by
  rw [omg, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

lemma omg_pow2 : omg ^ 2 = Complex.I := by
  rw [omg, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (Complex.I * (Real.pi : ℂ) / 4) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma omg_pow8 : omg ^ 8 = 1 := by
  rw [show 8 = 4 * 2 by rfl, pow_mul, omg_pow4]; norm_num

lemma sqrt2_mul' : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma sqrt2_ne' : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := sqrt2_mul'
  rw [h] at this
  norm_num at this

lemma h_at {N q : ℕ} (ψ : State N) (i : Basis N) :
    (Gate.h q).apply ψ i =
      ((if bit i q then -ψ i else ψ i) + ψ (flip q i)) / ((Real.sqrt 2 : ℝ) : ℂ) := rfl

lemma t_at {N q : ℕ} (ψ : State N) (i : Basis N) :
    (Gate.t q).apply ψ i = (if bit i q then omg else 1) * ψ i := by
  show (if i.val.testBit q then omg * ψ i else ψ i) = (if i.val.testBit q then omg else 1) * ψ i
  split <;> simp

lemma cnot_at {N c t : ℕ} (ψ : State N) (i : Basis N) :
    (Gate.cnot c t).apply ψ i = ψ (if bit i c then flip t i else i) := rfl

lemma run_tpow {N q : ℕ} (k : ℕ) (ψ : State N) :
    run (List.replicate k (Gate.t q)) ψ = fun i => (if bit i q then omg ^ k else 1) * ψ i := by
  induction k generalizing ψ with
  | zero => funext i; simp [run_nil]
  | succ k ih =>
    funext i
    simp only [List.replicate_succ, run_cons, ih, t_at]
    split_ifs <;> ring

lemma run_gZ {N q : ℕ} (ψ : State N) :
    run (gZ q) ψ = fun i => (if bit i q then -1 else 1) * ψ i := by
  rw [gZ, run_tpow, omg_pow4]

lemma run_gS {N q : ℕ} (ψ : State N) :
    run (gS q) ψ = fun i => (if bit i q then Complex.I else 1) * ψ i := by
  rw [gS, run_tpow, omg_pow2]

lemma run_gSdg {N q : ℕ} (ψ : State N) :
    run (gSdg q) ψ = fun i => (if bit i q then -Complex.I else 1) * ψ i := by
  rw [gSdg, run_tpow, show 6 = 4 + 2 by rfl, pow_add, omg_pow4, omg_pow2]
  simp

lemma run_gX {N q : ℕ} (hq : q < N) (ψ : State N) : run (gX q) ψ = fun i => ψ (flip q i) := by
  funext i
  have h2 := sqrt2_mul'
  have h0 := sqrt2_ne'
  have hw := omg_pow4
  simp only [gX, run_cons, run_nil, h_at, t_at, bit_flip_self hq, flip_flip' hq]
  generalize ((Real.sqrt 2 : ℝ) : ℂ) = r at h2 h0 ⊢
  generalize omg = z at hw ⊢
  have hz : ∀ x : ℂ, z * (z * (z * (z * x))) = -x := fun x => by
    linear_combination x * hw
  cases bit i q <;> simp [hz] <;> field_simp <;> linear_combination (-ψ (flip q i)) * h2

lemma t_at' {N q : ℕ} (ψ : State N) (i : Basis N) :
    (Gate.t q).apply ψ i = omg ^ (bit i q).toNat * ψ i := by
  rw [t_at]; cases bit i q <;> simp

lemma run_tpow' {N q : ℕ} (k : ℕ) (ψ : State N) :
    run (List.replicate k (Gate.t q)) ψ = fun i => omg ^ (k * (bit i q).toNat) * ψ i := by
  rw [run_tpow]; funext i; cases bit i q <;> simp

lemma flip4 {N b c : ℕ} (hb : b < N) (hc : c < N) (i : Basis N) :
    flip b (flip c (flip b (flip c i))) = i := by
  rw [flip_comm hc hb (flip c i), flip_flip' hb, flip_flip' hc]

lemma omg_pow_mod (n : ℕ) : omg ^ n = omg ^ (n % 8) := by
  conv_lhs => rw [← Nat.div_add_mod n 8, pow_add, pow_mul, omg_pow8, one_pow, one_mul]

lemma run_gCCZ {N a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ψ : State N) :
    run (gCCZ a b c) ψ = fun i => (if bit i a && bit i b && bit i c then -1 else 1) * ψ i := by
  funext i
  simp only [gCCZ, gTdg, run_append, run_cons, run_nil, run_tpow', t_at', cnot_at]
  cases hA : bit i a <;> cases hB : bit i b <;> cases hC : bit i c <;>
    simp [hA, hB, hC, bit_flip, ha, hb, hc, hab, hac, hbc, hab.symm, hac.symm, hbc.symm,
      flip_flip', flip4 ha hb, flip4 ha hc, flip4 hb ha, flip4 hb hc, flip4 hc ha, flip4 hc hb,
      ← mul_assoc, ← pow_add] <;>
    (ring_nf; rw [omg_pow_mod]; norm_num [omg_pow4])

lemma run_gCCX {N a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ψ : State N) :
    run (gCCX a b c) ψ = fun i => ψ (if bit i a && bit i b then flip c i else i) := by
  funext i
  have h2 := sqrt2_mul'
  have h0 := sqrt2_ne'
  simp only [gCCX, run_append, run_cons, run_nil, h_at, run_gCCZ ha hb hc hab hac hbc,
    bit_flip_self hc, bit_flip_ne hc hac.symm, bit_flip_ne hc hbc.symm, flip_flip' hc]
  generalize ((Real.sqrt 2 : ℝ) : ℂ) = r at h2 h0 ⊢
  cases hA : bit i a <;> cases hB : bit i b <;> cases hC : bit i c <;> simp <;>
    field_simp <;>
    first
    | linear_combination (-ψ i) * h2
    | linear_combination (ψ i) * h2
    | linear_combination (-ψ (flip c i)) * h2
    | linear_combination (ψ (flip c i)) * h2

lemma run_gCZ {N c t : ℕ} (hc : c < N) (ht : t < N) (hct : c ≠ t) (ψ : State N) :
    run (gCZ c t) ψ = fun i => (if bit i c && bit i t then -1 else 1) * ψ i := by
  funext i
  have h2 := sqrt2_mul'
  have h0 := sqrt2_ne'
  simp only [gCZ, run_cons, run_nil, h_at, cnot_at, bit_flip_self ht, bit_flip_ne ht hct.symm,
    flip_flip' ht]
  generalize ((Real.sqrt 2 : ℝ) : ℂ) = r at h2 h0 ⊢
  cases hC : bit i c <;> cases hT : bit i t <;>
    simp [hC, hT, bit_flip_self ht, bit_flip_ne ht hct.symm, flip_flip' ht] <;>
    field_simp <;>
    first
    | linear_combination (-ψ i) * h2
    | linear_combination (ψ i) * h2
    | linear_combination (-ψ (flip t i)) * h2
    | linear_combination (ψ (flip t i)) * h2

lemma run_gCY {N c t : ℕ} (hc : c < N) (ht : t < N) (hct : c ≠ t) (ψ : State N) :
    run (gCY c t) ψ = fun i =>
      if bit i c then (if bit i t then Complex.I else -Complex.I) * ψ (flip t i) else ψ i := by
  funext i
  simp only [gCY, run_append, run_cons, run_nil, run_gS, run_gSdg, cnot_at]
  cases hC : bit i c <;> cases hT : bit i t <;>
    simp [hC, hT, bit_flip_self ht, bit_flip_ne ht hct.symm] <;> ring_nf <;> simp [Complex.I_sq]

/-- Phase of the controlled Pauli `k` on target bit `x`. -/
def cpPhase (k : Fin 4) (x : Bool) : ℂ :=
  if k = 2 then (if x then Complex.I else -Complex.I) else if k = 3 then (if x then -1 else 1) else 1

/-- Whether the Pauli `k` flips its target bit. -/
def cpFlips (k : Fin 4) : Bool := decide (k = 1 ∨ k = 2)

lemma run_gCP {N c t : ℕ} (hc : c < N) (ht : t < N) (hct : c ≠ t) (k : Fin 4) (ψ : State N) :
    run (gCP c t k) ψ = fun i =>
      if bit i c then cpPhase k (bit i t) * ψ (if cpFlips k then flip t i else i) else ψ i := by
  funext i
  unfold gCP cpPhase cpFlips
  by_cases h1 : k = 1
  · subst h1
    cases h : bit i c <;> simp [run_cons, run_nil, cnot_at, h]
  · by_cases h2 : k = 2
    · subst h2
      cases h : bit i c <;> cases h' : bit i t <;> simp [run_gCY hc ht hct, h, h']
    · by_cases h3 : k = 3
      · subst h3
        cases h : bit i c <;> cases h' : bit i t <;> simp [run_gCZ hc ht hct, h, h']
      · cases h : bit i c <;> simp [h1, h2, h3, run_nil, h]

/-- Index map of the controlled swap. -/
def cswapIdx {N : ℕ} (c x y : ℕ) (i : Basis N) : Basis N :=
  if bit i c && (bit i x != bit i y) then flip x (flip y i) else i

lemma run_gCSwap {N c x y : ℕ} (hc : c < N) (hx : x < N) (hy : y < N) (hcx : c ≠ x) (hcy : c ≠ y)
    (hxy : x ≠ y) (ψ : State N) :
    run (gCSwap c x y) ψ = fun i => ψ (cswapIdx c x y i) := by
  funext i
  simp only [gCSwap, run_append, run_cons, run_nil, cnot_at, run_gCCX hc hx hy hcx hcy hxy, cswapIdx]
  congr 1
  cases hC : bit i c <;> cases hX : bit i x <;> cases hY : bit i y <;>
    simp [hC, hX, hY, bit_flip, hx, hy, hcx, hcy, hxy, hcx.symm, hcy.symm, hxy.symm, flip_flip', flip_comm hx hy]

/-! ### Indices from bits -/

lemma sum_bits_lt (f : ℕ → Bool) (N : ℕ) : ∑ b ∈ range N, (f b).toNat * 2 ^ b < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    have h : (f N).toNat ≤ 1 := Bool.toNat_le (f N)
    have : (f N).toNat * 2 ^ N ≤ 2 ^ N := by
      calc (f N).toNat * 2 ^ N ≤ 1 * 2 ^ N := Nat.mul_le_mul_right _ h
        _ = 2 ^ N := one_mul _
    omega

lemma testBit_toNat (x : Bool) (j : ℕ) : (x.toNat).testBit j = (x && decide (j = 0)) := by
  cases x
  · simp
  · rw [Bool.toNat_true, show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
    simp [eq_comm]

lemma testBit_sum_bits (f : ℕ → Bool) (N b : ℕ) :
    (∑ c ∈ range N, (f c).toNat * 2 ^ c).testBit b = (decide (b < N) && f b) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ (sum_bits_lt f N)]
    split_ifs with h
    · rw [ih]; simp [h, Nat.lt_succ_of_lt h]
    · rw [testBit_toNat]
      rcases Nat.lt_or_ge N b with h' | h'
      · simp [show b - N ≠ 0 by omega, show ¬ b < N + 1 by omega]
      · have : b = N := by omega
        subst this
        simp

/-- The index whose bits below `N` are given by `f`. -/
def ofBits (N : ℕ) (f : ℕ → Bool) : Basis N :=
  ⟨∑ b ∈ range N, (f b).toNat * 2 ^ b, sum_bits_lt f N⟩

lemma bit_ofBits (N : ℕ) (f : ℕ → Bool) (b : ℕ) : bit (ofBits N f) b = (decide (b < N) && f b) :=
  testBit_sum_bits f N b

/-- Flip the bits selected by a mask. -/
def xorIdx {N : ℕ} (M : ℕ → Bool) (i : Basis N) : Basis N := ofBits N fun b => bit i b ^^ M b

lemma bit_xorIdx {N : ℕ} (M : ℕ → Bool) (i : Basis N) (b : ℕ) :
    bit (xorIdx M i) b = (decide (b < N) && (bit i b ^^ M b)) := bit_ofBits _ _ _

lemma bit_xorIdx_lt {N : ℕ} (M : ℕ → Bool) (i : Basis N) {b : ℕ} (hb : b < N) :
    bit (xorIdx M i) b = (bit i b ^^ M b) := by
  rw [bit_xorIdx]; simp [hb]

lemma xorIdx_xorIdx {N : ℕ} (M M' : ℕ → Bool) (i : Basis N) :
    xorIdx M (xorIdx M' i) = xorIdx (fun b => M' b ^^ M b) i :=
  ext_bit fun b hb => by
    rw [bit_xorIdx_lt _ _ hb, bit_xorIdx_lt _ _ hb, bit_xorIdx_lt _ _ hb, Bool.xor_assoc]

lemma xorIdx_self {N : ℕ} (M : ℕ → Bool) (i : Basis N) : xorIdx M (xorIdx M i) = i :=
  ext_bit fun b hb => by
    rw [bit_xorIdx_lt _ _ hb, bit_xorIdx_lt _ _ hb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma flip_eq_xorIdx {N c : ℕ} (hc : c < N) (i : Basis N) :
    flip c i = xorIdx (fun b => decide (c = b)) i :=
  ext_bit fun b hb => by rw [bit_flip hc, bit_xorIdx_lt _ _ hb]

lemma xorIdx_congr {N : ℕ} {M M' : ℕ → Bool} (h : ∀ b < N, M b = M' b) (i : Basis N) :
    xorIdx M i = xorIdx M' i :=
  ext_bit fun b hb => by rw [bit_xorIdx_lt _ _ hb, bit_xorIdx_lt _ _ hb, h b hb]

lemma xorIdx_zero {N : ℕ} {M : ℕ → Bool} (h : ∀ b < N, M b = false) (i : Basis N) :
    xorIdx M i = i :=
  ext_bit fun b hb => by rw [bit_xorIdx_lt _ _ hb, h b hb, Bool.xor_false]

lemma all_range_congr {f g : ℕ → Bool} {m : ℕ} (h : ∀ p < m, f p = g p) :
    (List.range m).all f = (List.range m).all g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.all_append, List.all_append, ih (fun p hp => h p (by omega))]
    simp [h m (by omega)]

/-! ### Layout arithmetic -/

namespace Lay
variable (L : Lay) (D : Table)

lemma blk_le {k : ℕ} (hk : k < L.r) (m : ℕ) : k * m + m ≤ L.r * m := by
  have h := Nat.mul_le_mul_right m (show k + 1 ≤ L.r from hk)
  rwa [add_one_mul] at h

lemma size_eq : L.size = L.r * L.n + L.r * L.w + L.r + (L.r + 1) + 1 + L.w := rfl

/-! ### The label flips -/

/-- Label bits of block `k` inverted by the flips (prefix of length `m`). -/
def labMask (k ℓ m : ℕ) (b : ℕ) : Bool :=
  decide (L.r * L.n + k * L.w ≤ b ∧ b < L.r * L.n + k * L.w + m) &&
    !ℓ.testBit (b - (L.r * L.n + k * L.w))

lemma labMask_succ (k ℓ m b : ℕ) : L.labMask k ℓ (m + 1) b =
    (L.labMask k ℓ m b ^^ (decide (b = L.lab k m) && !ℓ.testBit m)) := by
  simp only [labMask, lab]
  by_cases h1 : b = L.r * L.n + k * L.w + m
  · subst h1
    simp
  · by_cases h2 : L.r * L.n + k * L.w ≤ b ∧ b < L.r * L.n + k * L.w + m
    · simp [h1, h2, show b < L.r * L.n + k * L.w + (m + 1) by omega]
    · have h3 : ¬ (L.r * L.n + k * L.w ≤ b ∧ b < L.r * L.n + k * L.w + (m + 1)) := by omega
      simp [h1, h2, h3]

lemma run_flipsAux {N : ℕ} (k ℓ m : ℕ) (hm : L.r * L.n + k * L.w + m ≤ N) (ψ : State N) :
    run ((List.range m).flatMap fun p => if ℓ.testBit p then [] else gX (L.lab k p)) ψ =
      fun i => ψ (xorIdx (L.labMask k ℓ m) i) := by
  induction m with
  | zero =>
    funext i
    rw [List.range_zero, List.flatMap_nil, run_nil, xorIdx_zero]
    intro b _
    simp [labMask]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, run_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hq : L.lab k m < N := by unfold lab; omega
    split_ifs with h
    · rw [run_nil]
      funext i
      congr 1
      apply xorIdx_congr
      intro b _
      rw [labMask_succ]
      simp [h]
    · rw [run_gX hq]
      funext i
      congr 1
      rw [flip_eq_xorIdx hq, xorIdx_xorIdx]
      apply xorIdx_congr
      intro b _
      rw [labMask_succ]
      simp only [h, Bool.not_false, Bool.and_true, Bool.false_eq_true, not_false_eq_true]
      rw [Bool.xor_comm]
      simp [eq_comm]

lemma run_flips {k : ℕ} (hk : k < L.r) (ℓ : ℕ) (ψ : State L.size) :
    run (L.flips k ℓ) ψ = fun i => ψ (xorIdx (L.labMask k ℓ L.w) i) := by
  have := L.blk_le hk L.w
  exact L.run_flipsAux k ℓ L.w (by rw [size_eq]; omega) ψ

/-! ### The AND chain -/

/-- Control of step `p` of the chain. -/
def ctl (k p : ℕ) : ℕ := if p = 0 then L.out k else L.scr (p - 1)

lemma chainStep_eq (k p : ℕ) : L.chainStep k p = gCCX (L.ctl k p) (L.lab k p) (L.scr p) := by
  unfold chainStep ctl
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Index map of one Toffoli step of the chain. -/
def stepIdx {N : ℕ} (k p : ℕ) (i : Basis N) : Basis N :=
  if bit i (L.ctl k p) && bit i (L.lab k p) then flip (L.scr p) i else i

structure StepOk (k p : ℕ) : Prop where
  ctl_lt : L.ctl k p < L.size
  lab_lt : L.lab k p < L.size
  scr_lt : L.scr p < L.size
  ctl_lab : L.ctl k p ≠ L.lab k p
  ctl_scr : L.ctl k p ≠ L.scr p
  lab_scr : L.lab k p ≠ L.scr p

lemma stepOk {k p : ℕ} (hk : k < L.r) (hp : p < L.w) : L.StepOk k p := by
  have h1 := L.blk_le hk L.w
  have h2 := L.blk_le hk L.n
  constructor <;> simp only [ctl, size, res, out, lab, scr] <;> (try split_ifs) <;> omega

lemma run_chainStep {k p : ℕ} (h : L.StepOk k p) (ψ : State L.size) :
    run (L.chainStep k p) ψ = fun i => ψ (L.stepIdx k p i) := by
  rw [chainStep_eq, run_gCCX h.ctl_lt h.lab_lt h.scr_lt h.ctl_lab h.ctl_scr h.lab_scr]
  rfl

lemma stepIdx_stepIdx {k p : ℕ} (h : L.StepOk k p) (i : Basis L.size) :
    L.stepIdx k p (L.stepIdx k p i) = i := by
  unfold stepIdx
  by_cases hc : (bit i (L.ctl k p) && bit i (L.lab k p)) = true
  · rw [if_pos hc, bit_flip_ne h.scr_lt h.ctl_scr.symm, bit_flip_ne h.scr_lt h.lab_scr.symm,
      if_pos hc, flip_flip' h.scr_lt]
  · rw [if_neg hc, if_neg hc]

/-- Forward run of the first `m` steps (the uncomputation reads indices this way). -/
def fwd {N : ℕ} (k : ℕ) : ℕ → Basis N → Basis N
  | 0, i => i
  | m + 1, i => L.stepIdx k m (fwd k m i)

/-- Backward run of the first `m` steps. -/
def bwd {N : ℕ} (k : ℕ) : ℕ → Basis N → Basis N
  | 0, i => i
  | m + 1, i => bwd k m (L.stepIdx k m i)

lemma fwd_succ {N : ℕ} (k m : ℕ) (i : Basis N) : L.fwd k (m + 1) i = L.stepIdx k m (L.fwd k m i) :=
  rfl

lemma bwd_succ {N : ℕ} (k m : ℕ) (i : Basis N) : L.bwd k (m + 1) i = L.bwd k m (L.stepIdx k m i) :=
  rfl

lemma run_chainAux {k : ℕ} (hk : k < L.r) (m : ℕ) (hm : m ≤ L.w) (ψ : State L.size) :
    run ((List.range m).flatMap (L.chainStep k)) ψ = fun i => ψ (L.bwd k m i) := by
  induction m with
  | zero => funext i; rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, run_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [L.run_chainStep (L.stepOk hk (by omega))]
    try rfl

lemma run_unchainAux {k : ℕ} (hk : k < L.r) (m : ℕ) (hm : m ≤ L.w) (ψ : State L.size) :
    run ((List.range m).reverse.flatMap (L.chainStep k)) ψ = fun i => ψ (L.fwd k m i) := by
  induction m generalizing ψ with
  | zero => funext i; rfl
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, run_append, ih (by omega), L.run_chainStep (L.stepOk hk (by omega))]
    funext i
    rw [fwd_succ]

lemma bwd_fwd {k : ℕ} (hk : k < L.r) (m : ℕ) (hm : m ≤ L.w) (i : Basis L.size) :
    L.bwd k m (L.fwd k m i) = i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [fwd_succ, bwd_succ, L.stepIdx_stepIdx (L.stepOk hk (by omega)), ih (by omega)]

/-- Masks avoiding the positions used by the chain commute with it. -/
lemma stepIdx_xorIdx {k p : ℕ} (h : L.StepOk k p) {M : ℕ → Bool}
    (h1 : M (L.ctl k p) = false) (h2 : M (L.lab k p) = false) (h3 : M (L.scr p) = false)
    (i : Basis L.size) : L.stepIdx k p (xorIdx M i) = xorIdx M (L.stepIdx k p i) := by
  unfold stepIdx
  rw [bit_xorIdx_lt _ _ h.ctl_lt, bit_xorIdx_lt _ _ h.lab_lt, h1, h2, Bool.xor_false,
    Bool.xor_false]
  split_ifs
  · rw [flip_eq_xorIdx h.scr_lt, flip_eq_xorIdx h.scr_lt, xorIdx_xorIdx, xorIdx_xorIdx]
    apply xorIdx_congr
    intro b _
    rw [Bool.xor_comm]
  · rfl

lemma bwd_xorIdx {k : ℕ} (hk : k < L.r) (m : ℕ) (hm : m ≤ L.w) {M : ℕ → Bool}
    (hM : ∀ p < m, M (L.ctl k p) = false ∧ M (L.lab k p) = false ∧ M (L.scr p) = false)
    (i : Basis L.size) : L.bwd k m (xorIdx M i) = xorIdx M (L.bwd k m i) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := hM m (by omega)
    rw [bwd_succ, bwd_succ, L.stepIdx_xorIdx (L.stepOk hk (by omega)) h1 h2 h3,
      ih (by omega) (fun p hp => hM p (by omega))]

end Lay

namespace Lay
variable (L : Lay) (D : Table)

/-- The label bits `0..p` of block `k` are all set. -/
def pre {N : ℕ} (k : ℕ) (x : Basis N) (p : ℕ) : Bool :=
  (List.range (p + 1)).all fun p' => bit x (L.lab k p')

lemma pre_zero {N : ℕ} (k : ℕ) (x : Basis N) : L.pre k x 0 = bit x (L.lab k 0) := by
  simp [pre]

lemma pre_succ {N : ℕ} (k : ℕ) (x : Basis N) (p : ℕ) :
    L.pre k x (p + 1) = (L.pre k x p && bit x (L.lab k (p + 1))) := by
  simp only [pre]
  rw [@List.range_succ (p + 1), List.all_append]
  simp

def scrZero {N : ℕ} (i : Basis N) : Prop := ∀ p < L.w, bit i (L.scr p) = false

/-- The forward chain started with clean scratch computes the prefix conjunctions. -/
lemma fwd_bits {k : ℕ} (hk : k < L.r) (x : Basis L.size) (hx : L.scrZero x) (m : ℕ)
    (hm : m ≤ L.w) :
    (∀ p < L.w, bit (L.fwd k m x) (L.scr p) =
      (decide (p < m) && bit x (L.out k) && L.pre k x p)) ∧
    (∀ b, (∀ p < L.w, b ≠ L.scr p) → bit (L.fwd k m x) b = bit x b) := by
  induction m with
  | zero =>
    refine ⟨fun p hp => ?_, fun b _ => rfl⟩
    simp [fwd, hx p hp]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hok := L.stepOk hk (show m < L.w by omega)
    have h1 := L.blk_le hk L.w
    have hlab : ∀ p < L.w, L.lab k m ≠ L.scr p := fun p hp => by
      simp only [lab, scr, res]; omega
    have hout : ∀ p < L.w, L.out k ≠ L.scr p := fun p hp => by
      simp only [out, scr, res]; omega
    -- the condition of step m
    have hcond : (bit (L.fwd k m x) (L.ctl k m) && bit (L.fwd k m x) (L.lab k m)) =
        (bit x (L.out k) && L.pre k x m) := by
      rw [ih2 _ (hlab)]
      unfold ctl
      split_ifs with h0
      · subst h0
        rw [ih2 _ hout, pre_zero]
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [show m' + 1 - 1 = m' by omega, ih1 m' (by omega), pre_succ]
        simp only [show m' < m' + 1 by omega, decide_true, Bool.true_and]
        cases bit x (L.out k) <;> simp
    refine ⟨fun p hp => ?_, fun b hb => ?_⟩
    · rw [fwd_succ]
      unfold stepIdx
      rw [hcond]
      by_cases hpm : p = m
      · subst hpm
        split_ifs with hc
        · rw [bit_flip_self hok.scr_lt, ih1 p hp]
          simp only [lt_self_iff_false, decide_false, Bool.false_and, Bool.not_false]
          simp only [decide_true, Bool.true_and, show p < p + 1 by omega]
          exact hc.symm
        · rw [ih1 p hp]
          simp only [lt_self_iff_false, decide_false, Bool.false_and, show p < p + 1 by omega,
            decide_true, Bool.true_and]
          simpa using hc
      · have hne : L.scr m ≠ L.scr p := by simp only [scr]; omega
        split_ifs
        · rw [bit_flip_ne hok.scr_lt hne, ih1 p hp]
          by_cases hp' : p < m
          · simp [hp', show p < m + 1 by omega]
          · simp [hp', show ¬ p < m + 1 by omega]
        · rw [ih1 p hp]
          by_cases hp' : p < m
          · simp [hp', show p < m + 1 by omega]
          · simp [hp', show ¬ p < m + 1 by omega]
    · rw [fwd_succ]
      unfold stepIdx
      split_ifs
      · rw [bit_flip_ne hok.scr_lt (fun h => hb m (by omega) h.symm), ih2 b hb]
      · exact ih2 b hb

/-! ### The controlled Pauli word -/

/-- Witness bits of block `k` flipped by the Pauli word (prefix of length `m`). -/
def wMask (k : ℕ) (wd : ℕ → Fin 4) (m : ℕ) (b : ℕ) : Bool :=
  decide (k * L.n ≤ b ∧ b < k * L.n + m) && cpFlips (wd (b - k * L.n))

def wPhase {N : ℕ} (k : ℕ) (wd : ℕ → Fin 4) (m : ℕ) (i : Basis N) : ℂ :=
  ∏ q ∈ range m, cpPhase (wd q) (bit i (L.wit k q))

lemma wMask_succ (k : ℕ) (wd : ℕ → Fin 4) (m b : ℕ) : L.wMask k wd (m + 1) b =
    (L.wMask k wd m b ^^ (decide (b = L.wit k m) && cpFlips (wd m))) := by
  simp only [wMask, wit]
  by_cases h1 : b = k * L.n + m
  · subst h1
    simp
  · by_cases h2 : k * L.n ≤ b ∧ b < k * L.n + m
    · simp [h1, h2, show b < k * L.n + (m + 1) by omega]
    · have h3 : ¬ (k * L.n ≤ b ∧ b < k * L.n + (m + 1)) := by omega
      simp [h1, h2, h3]

lemma wPhase_congr {N : ℕ} (k : ℕ) (wd : ℕ → Fin 4) (m : ℕ) {i j : Basis N}
    (h : ∀ q < m, bit i (L.wit k q) = bit j (L.wit k q)) : L.wPhase k wd m i = L.wPhase k wd m j :=
  prod_congr rfl fun q hq => by rw [h q (mem_range.mp hq)]

lemma run_bodyAux {k : ℕ} (hk : k < L.r) {c : ℕ} (hc : c < L.size)
    (hcw : ∀ q < L.n, c ≠ L.wit k q) (wd : ℕ → Fin 4) (m : ℕ) (hm : m ≤ L.n)
    (ψ : State L.size) :
    run ((List.range m).flatMap fun q => gCP c (L.wit k q) (wd q)) ψ = fun i =>
      if bit i c then L.wPhase k wd m i * ψ (xorIdx (L.wMask k wd m) i) else ψ i := by
  have h1 := L.blk_le hk L.n
  induction m with
  | zero =>
    funext i
    rw [List.range_zero, List.flatMap_nil, run_nil, xorIdx_zero (fun b _ => by simp [wMask])]
    simp [wPhase]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, run_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ht : L.wit k m < L.size := by simp only [wit, size, res]; omega
    rw [run_gCP hc ht (hcw m (by omega))]
    funext i
    by_cases hci : bit i c = true
    · have hcj : ∀ j : Basis L.size, j = (if cpFlips (wd m) then flip (L.wit k m) i else i) →
          bit j c = true := by
        intro j hj
        subst hj
        split_ifs
        · rw [bit_flip_ne ht (hcw m (by omega)).symm]; exact hci
        · exact hci
      rw [if_pos hci, if_pos (hcj _ rfl), if_pos hci]
      have hph : L.wPhase k wd m (if cpFlips (wd m) then flip (L.wit k m) i else i) =
          L.wPhase k wd m i := by
        apply L.wPhase_congr
        intro q hq
        split_ifs
        · rw [bit_flip_ne ht (by simp only [wit]; omega)]
        · rfl
      rw [hph]
      have hx : xorIdx (L.wMask k wd m) (if cpFlips (wd m) then flip (L.wit k m) i else i) =
          xorIdx (L.wMask k wd (m + 1)) i := by
        split_ifs with hf
        · rw [flip_eq_xorIdx ht, xorIdx_xorIdx]
          apply xorIdx_congr
          intro b _
          rw [wMask_succ, hf, Bool.xor_comm]
          simp [eq_comm]
        · apply xorIdx_congr
          intro b _
          rw [wMask_succ]
          simp [hf]
      rw [hx, wPhase, wPhase, prod_range_succ]
      ring
    · rw [if_neg hci, if_neg hci, if_neg hci]

lemma run_body {k : ℕ} (hk : k < L.r) (hw : 0 < L.w) (ℓ : ℕ) (ψ : State L.size) :
    run (L.body D k ℓ) ψ = fun i =>
      if bit i (L.scr (L.w - 1)) then
        ((if D.neg ℓ then -1 else 1) * L.wPhase k (D.word ℓ) L.n i) *
          ψ (xorIdx (L.wMask k (D.word ℓ) L.n) i)
      else ψ i := by
  have h1 := L.blk_le hk L.n
  have hc : L.scr (L.w - 1) < L.size := by simp only [scr, size, res]; omega
  have hcw : ∀ q < L.n, L.scr (L.w - 1) ≠ L.wit k q := fun q hq => by
    simp only [scr, wit, res]; omega
  rw [body, run_append, L.run_bodyAux hk hc hcw _ L.n le_rfl]
  funext i
  cases hneg : D.neg ℓ <;> cases hb : bit i (L.scr (L.w - 1)) <;> simp [run_nil, run_gZ, hb]

end Lay

namespace Lay
variable (L : Lay) (D : Table)

lemma fwd_other {k : ℕ} (hk : k < L.r) (m : ℕ) (hm : m ≤ L.w) (y : Basis L.size) (b : ℕ)
    (hb : ∀ p < L.w, b ≠ L.scr p) : bit (L.fwd k m y) b = bit y b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fwd_succ]
    unfold stepIdx
    split_ifs
    · rw [bit_flip_ne (L.stepOk hk (by omega)).scr_lt (fun h => hb m (by omega) h.symm),
        ih (by omega)]
    · exact ih (by omega)

def gPhase {N : ℕ} (k ℓ : ℕ) (i : Basis N) : ℂ :=
  (if D.neg ℓ then -1 else 1) * L.wPhase k (D.word ℓ) L.n i

/-- Gadget flag: the last scratch bit computed by the chain. -/
def flag (k ℓ : ℕ) (i : Basis L.size) : Bool :=
  bit (L.fwd k L.w (xorIdx (L.labMask k ℓ L.w) i)) (L.scr (L.w - 1))

/-- The label of block `k` equals `ℓ` bit by bit. -/
def labEq {N : ℕ} (k ℓ : ℕ) (i : Basis N) : Bool :=
  (List.range L.w).all fun p => bit i (L.lab k p) == ℓ.testBit p

lemma wMask_off {k : ℕ} (hk : k < L.r) (wd : ℕ → Fin 4) {b : ℕ} (hb : L.r * L.n ≤ b) :
    L.wMask k wd L.n b = false := by
  have h1 := L.blk_le hk L.n
  simp only [wMask]
  rw [decide_eq_false (by omega)]
  rfl

lemma labMask_off (k ℓ : ℕ) {b : ℕ} (hb : b < L.r * L.n) : L.labMask k ℓ L.w b = false := by
  simp only [labMask]
  rw [decide_eq_false (by omega)]
  rfl

lemma labMask_off' {k : ℕ} (hk : k < L.r) (ℓ : ℕ) {b : ℕ} (hb : L.r * L.n + L.r * L.w ≤ b) :
    L.labMask k ℓ L.w b = false := by
  have h2 := L.blk_le hk L.w
  simp only [labMask]
  rw [decide_eq_false (by omega)]
  rfl

lemma labMask_lab (k ℓ : ℕ) {p : ℕ} (hp : p < L.w) :
    L.labMask k ℓ L.w (L.lab k p) = !ℓ.testBit p := by
  have h1 : L.r * L.n + k * L.w ≤ L.lab k p ∧ L.lab k p < L.r * L.n + k * L.w + L.w := by
    unfold lab; omega
  have h2 : L.lab k p - (L.r * L.n + k * L.w) = p := by unfold lab; omega
  simp only [labMask, decide_eq_true h1, h2, Bool.true_and]

theorem run_gadget {k : ℕ} (hk : k < L.r) (hw : 0 < L.w) (ℓ : ℕ) (ψ : State L.size) :
    run (L.gadget D k ℓ) ψ = fun i =>
      if L.flag k ℓ i then L.gPhase D k ℓ i * ψ (xorIdx (L.wMask k (D.word ℓ) L.n) i)
      else ψ i := by
  have h1 := L.blk_le hk L.n
  have h2 := L.blk_le hk L.w
  simp only [gadget, run_append]
  rw [L.run_flips hk, chain, L.run_chainAux hk L.w le_rfl, L.run_body D hk hw, unchain,
    L.run_unchainAux hk L.w le_rfl, L.run_flips hk]
  funext i
  simp only [flag, gPhase]
  have hWM : ∀ p < L.w, L.wMask k (D.word ℓ) L.n (L.ctl k p) = false ∧
      L.wMask k (D.word ℓ) L.n (L.lab k p) = false ∧ L.wMask k (D.word ℓ) L.n (L.scr p) = false := by
    intro p hp
    refine ⟨L.wMask_off hk _ ?_, L.wMask_off hk _ ?_, L.wMask_off hk _ ?_⟩
    · unfold ctl; split_ifs <;> simp only [out, scr, res] <;> omega
    · simp only [lab]; omega
    · simp only [scr, res]; omega
  rw [L.bwd_xorIdx hk L.w le_rfl hWM, L.bwd_fwd hk L.w le_rfl, xorIdx_self]
  have hx : xorIdx (L.labMask k ℓ L.w) (xorIdx (L.wMask k (D.word ℓ) L.n)
      (xorIdx (L.labMask k ℓ L.w) i)) = xorIdx (L.wMask k (D.word ℓ) L.n) i := by
    rw [xorIdx_xorIdx, xorIdx_xorIdx]
    apply xorIdx_congr
    intro b _
    cases L.labMask k ℓ L.w b <;> cases L.wMask k (D.word ℓ) L.n b <;> rfl
  rw [hx]
  have hph : L.wPhase k (D.word ℓ) L.n (L.fwd k L.w (xorIdx (L.labMask k ℓ L.w) i)) =
      L.wPhase k (D.word ℓ) L.n i := by
    apply L.wPhase_congr
    intro q hq
    have hwq : L.wit k q < L.r * L.n := by simp only [wit]; omega
    rw [L.fwd_other hk L.w le_rfl _ _ (fun p _ => by simp only [scr, res]; omega),
      bit_xorIdx_lt _ _ (by rw [size_eq]; omega), L.labMask_off k ℓ hwq, Bool.xor_false]
  rw [hph]
  rfl

theorem flag_eq {k : ℕ} (hk : k < L.r) (hw : 0 < L.w) (ℓ : ℕ) (i : Basis L.size)
    (hi : L.scrZero i) : L.flag k ℓ i = (bit i (L.out k) && L.labEq k ℓ i) := by
  have h1 := L.blk_le hk L.n
  have h2 := L.blk_le hk L.w
  have hx : L.scrZero (xorIdx (L.labMask k ℓ L.w) i) := by
    intro p hp
    have : L.scr p < L.size := by simp only [scr, size, res]; omega
    rw [bit_xorIdx_lt _ _ this, hi p hp,
      L.labMask_off' hk ℓ (by simp only [scr, res]; omega)]
    rfl
  obtain ⟨hb, -⟩ := L.fwd_bits hk _ hx L.w le_rfl
  rw [flag, hb (L.w - 1) (by omega)]
  have hout : L.out k < L.size := by simp only [out, size, res]; omega
  rw [bit_xorIdx_lt _ _ hout, L.labMask_off' hk ℓ (by simp only [out]; omega), Bool.xor_false]
  simp only [show L.w - 1 < L.w by omega, decide_true, Bool.true_and]
  congr 1
  simp only [pre, labEq, show L.w - 1 + 1 = L.w by omega]
  apply all_range_congr
  intro p hp'
  have hl : L.lab k p < L.size := by simp only [lab, size, res]; omega
  rw [bit_xorIdx_lt _ _ hl, L.labMask_lab k ℓ hp']
  cases bit i (L.lab k p) <;> cases ℓ.testBit p <;> rfl

end Lay

namespace Lay
variable (L : Lay) (D : Table)

/-! ### Sweeping all labels -/

def scrZ {N : ℕ} (i : Basis N) : Bool := (List.range L.w).all fun p => !bit i (L.scr p)

lemma scrZ_iff {N : ℕ} (i : Basis N) : L.scrZ i = true ↔ L.scrZero i := by
  simp [scrZ, scrZero, List.all_eq_true]

def labVal {N : ℕ} (k : ℕ) (i : Basis N) : ℕ := ∑ p ∈ range L.w, (bit i (L.lab k p)).toNat * 2 ^ p

lemma labVal_lt {N : ℕ} (k : ℕ) (i : Basis N) : L.labVal k i < 2 ^ L.w := sum_bits_lt _ _

lemma labEq_iff {N : ℕ} (k ℓ : ℕ) (hℓ : ℓ < 2 ^ L.w) (i : Basis N) :
    L.labEq k ℓ i = true ↔ L.labVal k i = ℓ := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro p
    rw [labVal, testBit_sum_bits]
    by_cases hp : p < L.w
    · simp only [labEq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
      simp [hp, h p hp]
    · simp only [hp, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (hℓ.trans_le (Nat.pow_le_pow_right (by norm_num)
        (not_lt.mp hp)))).symm
  · intro h
    simp only [labEq, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro p hp
    rw [← h, labVal, testBit_sum_bits]
    simp [hp]

lemma scrZ_xorIdx {N : ℕ} {M : ℕ → Bool} (hM : ∀ p < L.w, M (L.scr p) = false) (i : Basis N) :
    L.scrZ (xorIdx M i) = L.scrZ i := by
  simp only [scrZ]
  apply all_range_congr
  intro p hp
  rw [bit_xorIdx, hM p hp, Bool.xor_false]
  by_cases h : L.scr p < N
  · simp [h]
  · simp [h, bit_ge i (not_lt.mp h)]

lemma labVal_xorIdx {N : ℕ} (k : ℕ) {M : ℕ → Bool} (hM : ∀ p < L.w, M (L.lab k p) = false)
    (i : Basis N) : L.labVal k (xorIdx M i) = L.labVal k i := by
  simp only [labVal]
  refine sum_congr rfl fun p hp => ?_
  rw [bit_xorIdx, hM p (mem_range.mp hp), Bool.xor_false]
  by_cases h : L.lab k p < N
  · simp [h]
  · simp [h, bit_ge i (not_lt.mp h)]

theorem run_sweep {k : ℕ} (hk : k < L.r) (hw : 0 < L.w) (M : ℕ) (hM : M ≤ 2 ^ L.w)
    (ψ : State L.size) (hψ : ∀ i, L.scrZ i = false → ψ i = 0) :
    run ((List.range M).flatMap (L.gadget D k)) ψ = fun i =>
      if L.scrZ i then
        (if bit i (L.out k) && decide (L.labVal k i < M) then
          L.gPhase D k (L.labVal k i) i * ψ (xorIdx (L.wMask k (D.word (L.labVal k i)) L.n) i)
        else ψ i)
      else 0 := by
  have h1 := L.blk_le hk L.n
  have h2 := L.blk_le hk L.w
  have hWs : ∀ ℓ, ∀ p < L.w, L.wMask k (D.word ℓ) L.n (L.scr p) = false := fun ℓ p hp =>
    L.wMask_off hk _ (by simp only [scr, res]; omega)
  have hWl : ∀ ℓ, ∀ p < L.w, L.wMask k (D.word ℓ) L.n (L.lab k p) = false := fun ℓ p hp =>
    L.wMask_off hk _ (by simp only [lab]; omega)
  have hWo : ∀ ℓ, L.wMask k (D.word ℓ) L.n (L.out k) = false := fun ℓ =>
    L.wMask_off hk _ (by simp only [out]; omega)
  have hout : L.out k < L.size := by simp only [out, size, res]; omega
  induction M with
  | zero =>
    funext i
    rw [List.range_zero, List.flatMap_nil, run_nil]
    cases h : L.scrZ i
    · simp [hψ i h]
    · simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, run_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [L.run_gadget D hk hw]
    funext i
    have hsx := L.scrZ_xorIdx (hWs M) i
    have hlx := L.labVal_xorIdx k (hWl M) i
    have hox : bit (xorIdx (L.wMask k (D.word M) L.n) i) (L.out k) = bit i (L.out k) := by
      rw [bit_xorIdx_lt _ _ hout, hWo, Bool.xor_false]
    cases hz : L.scrZ i
    · simp [hsx, hz]
    · have hzero : L.scrZero i := (L.scrZ_iff i).mp hz
      rw [L.flag_eq hk hw M i hzero]
      simp only [hsx, hz, hlx, hox, if_true]
      by_cases hl : L.labVal k i = M
      · have he : L.labEq k M i = true := (L.labEq_iff k M (by omega) i).mpr hl
        rw [he, hl]
        cases bit i (L.out k) <;> simp
      · have he : L.labEq k M i = false := by
          cases h : L.labEq k M i
          · rfl
          · exact absurd ((L.labEq_iff k M (by omega) i).mp h) hl
        have hlt : decide (L.labVal k i < M + 1) = decide (L.labVal k i < M) := by
          apply decide_eq_decide.mpr; omega
        rw [he, hlt]
        simp

end Lay

/-! ### Clearing bits, Hadamards on clean qubits -/

/-- Clear the bits selected by a mask. -/
def clrIdx {N : ℕ} (M : ℕ → Bool) (i : Basis N) : Basis N := ofBits N fun b => bit i b && !M b

lemma bit_clrIdx {N : ℕ} (M : ℕ → Bool) (i : Basis N) (b : ℕ) :
    bit (clrIdx M i) b = (bit i b && !M b) := by
  rw [clrIdx, bit_ofBits]
  by_cases hb : b < N
  · simp [hb]
  · simp [hb, bit_ge i (not_lt.mp hb)]

lemma h_clean {N q : ℕ} (hq : q < N) (ψ : State N) (hψ : ∀ i, bit i q = true → ψ i = 0) :
    (Gate.h q).apply ψ = fun i =>
      ψ (clrIdx (fun b => decide (b = q)) i) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  funext i
  rw [h_at]
  cases hi : bit i q
  · have h1 : ψ (flip q i) = 0 := hψ _ (by rw [bit_flip_self hq, hi]; rfl)
    have h2 : clrIdx (fun b => decide (b = q)) i = i := ext_bit fun b _ => by
      rw [bit_clrIdx]
      by_cases hbq : b = q
      · subst hbq; simp [hi]
      · simp [hbq]
    rw [h1, h2]; simp
  · have h1 : ψ i = 0 := hψ _ hi
    have h2 : clrIdx (fun b => decide (b = q)) i = flip q i := ext_bit fun b _ => by
      rw [bit_clrIdx, bit_flip hq]
      by_cases hbq : b = q
      · subst hbq; simp [hi]
      · simp [hbq, Ne.symm hbq]
    rw [h1, h2]; simp

lemma run_h_clean {N : ℕ} (qs : List ℕ) (hq : ∀ q ∈ qs, q < N) (hnd : qs.Nodup) (ψ : State N)
    (hψ : ∀ i, (∃ q ∈ qs, bit i q = true) → ψ i = 0) :
    run (qs.map Gate.h) ψ = fun i =>
      ψ (clrIdx (fun b => decide (b ∈ qs)) i) / ((Real.sqrt 2 : ℝ) : ℂ) ^ qs.length := by
  induction qs generalizing ψ with
  | nil =>
    funext i
    have : clrIdx (fun b => decide (b ∈ ([] : List ℕ))) i = i :=
      ext_bit fun b _ => by rw [bit_clrIdx]; simp
    rw [List.map_nil, run_nil, this]
    simp
  | cons q qs ih =>
    have hq0 : q < N := hq q (by simp)
    have hnq : q ∉ qs := (List.nodup_cons.mp hnd).1
    rw [List.map_cons, run_cons, h_clean hq0 ψ (fun i hi => hψ i ⟨q, by simp, hi⟩),
      ih (fun q' h' => hq q' (List.mem_cons.mpr (Or.inr h'))) (List.nodup_cons.mp hnd).2]
    · funext i
      have e : clrIdx (fun b => decide (b = q)) (clrIdx (fun b => decide (b ∈ qs)) i) =
          clrIdx (fun b => decide (b ∈ q :: qs)) i := by
        apply ext_bit
        intro b _
        rw [bit_clrIdx, bit_clrIdx, bit_clrIdx]
        by_cases hbq : b = q
        · subst hbq; simp
        · simp [hbq]
      rw [e, List.length_cons, pow_succ', div_div]
    · intro i ⟨q', hq', hi⟩
      have hne : q' ≠ q := fun h => hnq (h ▸ hq')
      show ψ _ / _ = 0
      rw [hψ _ ⟨q', List.mem_cons.mpr (Or.inr hq'), by rw [bit_clrIdx]; simp [hi, hne]⟩, zero_div]

lemma blk_range {a b m p : ℕ} (hp : p < m) :
    (a * m ≤ b * m + p ∧ b * m + p < a * m + m) ↔ b = a := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := Nat.mul_le_mul_right m (show b + 1 ≤ a from h)
      rw [add_one_mul] at this
      omega
    · have := Nat.mul_le_mul_right m (show a + 1 ≤ b from h)
      rw [add_one_mul] at this
      omega
  · rintro rfl
    omega

namespace Lay
variable (L : Lay) (D : Table)

/-! ### The Hadamard layer of a block -/

/-- Qubits of block `k` prepared by Hadamards: its label bits, then its outcome bit. -/
def hqs (k : ℕ) : List ℕ := (List.range L.w).map (L.lab k) ++ [L.out k]

def blkMask (k : ℕ) (b : ℕ) : Bool := decide (b ∈ L.hqs k)

lemma mem_hqs {k b : ℕ} : b ∈ L.hqs k ↔
    (b = L.out k ∨ (L.r * L.n + k * L.w ≤ b ∧ b < L.r * L.n + k * L.w + L.w)) := by
  simp only [hqs, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton, lab]
  constructor
  · rintro (⟨p, hp, rfl⟩ | rfl)
    · right; omega
    · left; rfl
  · rintro (rfl | ⟨h1, h2⟩)
    · right; rfl
    · left; exact ⟨b - (L.r * L.n + k * L.w), by omega, by omega⟩

lemma blkMask_eq (k b : ℕ) : L.blkMask k b =
    decide (b = L.out k ∨ (L.r * L.n + k * L.w ≤ b ∧ b < L.r * L.n + k * L.w + L.w)) :=
  decide_eq_decide.mpr L.mem_hqs

lemma blkMask_lo (k : ℕ) {b : ℕ} (hb : b < L.r * L.n) : L.blkMask k b = false := by
  rw [blkMask_eq, decide_eq_false]
  simp only [out]
  omega

lemma blkMask_hi {k : ℕ} (hk : k < L.r) {b : ℕ} (hb : L.r * L.n + L.r * L.w + L.r ≤ b) :
    L.blkMask k b = false := by
  have h2 := L.blk_le hk L.w
  rw [blkMask_eq, decide_eq_false]
  simp only [out]
  omega

lemma blkMask_out (k : ℕ) : L.blkMask k (L.out k) = true := by
  rw [blkMask_eq, decide_eq_true]
  exact Or.inl rfl

lemma blkMask_out' {k k' : ℕ} (hk : k < L.r) (h : k' ≠ k) : L.blkMask k (L.out k') = false := by
  have h2 := L.blk_le hk L.w
  rw [blkMask_eq, decide_eq_false]
  simp only [out]
  omega

lemma blkMask_lab {k k' p : ℕ} (hk : k < L.r) (hk' : k' < L.r) (hp : p < L.w) :
    L.blkMask k (L.lab k' p) = decide (k' = k) := by
  rw [blkMask_eq]
  apply decide_eq_decide.mpr
  have h2 := L.blk_le hk' L.w
  have hb := @blk_range k k' L.w p hp
  simp only [out, lab]
  constructor
  · rintro (h | ⟨h3, h4⟩)
    · omega
    · exact hb.mp ⟨by omega, by omega⟩
  · rintro rfl
    right; omega

lemma hqs_length (k : ℕ) : (L.hqs k).length = L.w + 1 := by simp [hqs]

lemma hqs_lt {k : ℕ} (hk : k < L.r) : ∀ q ∈ L.hqs k, q < L.size := by
  intro q hq
  have h2 := L.blk_le hk L.w
  rw [mem_hqs] at hq
  simp only [size, res, out] at hq ⊢
  omega

lemma hqs_nodup {k : ℕ} (hk : k < L.r) : (L.hqs k).Nodup := by
  have h2 := L.blk_le hk L.w
  unfold hqs List.Nodup
  rw [List.pairwise_append, List.pairwise_map]
  refine ⟨(List.pairwise_lt_range ..).imp (fun h => by simp only [lab]; omega),
    List.pairwise_singleton .., ?_⟩
  intro a ha b hb
  simp only [List.mem_map, List.mem_range, List.mem_singleton] at ha hb
  obtain ⟨p, hp, rfl⟩ := ha
  subst hb
  simp only [lab, out]
  omega

/-- The state after the Hadamard layer of block `k`. -/
def hsOut (k : ℕ) (ψ : State L.size) : State L.size :=
  fun i => ψ (clrIdx (L.blkMask k) i) / ((Real.sqrt 2 : ℝ) : ℂ) ^ (L.w + 1)

lemma run_hs {k : ℕ} (hk : k < L.r) (ψ : State L.size)
    (hψ : ∀ i, (∃ b, L.blkMask k b = true ∧ bit i b = true) → ψ i = 0) :
    run ((L.hqs k).map Gate.h) ψ = L.hsOut k ψ := by
  rw [run_h_clean (L.hqs k) (L.hqs_lt hk) (L.hqs_nodup hk) ψ
    (fun i ⟨q, hq, hi⟩ => hψ i ⟨q, by simp [blkMask, hq], hi⟩), L.hqs_length]
  rfl

lemma block_eq (k : ℕ) : L.block D k =
    (L.hqs k).map Gate.h ++ (List.range (2 ^ L.w)).flatMap (L.gadget D k) ++ [Gate.h (L.out k)] ++
      L.increment k := by
  simp only [block, hqs, List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

/-! ### The counter increment -/

/-- Position map of the counter rotation. -/
def rotPos (C m b : ℕ) : ℕ := if C ≤ b ∧ b < C + m then b + 1 else if b = C + m then C else b

lemma rotPos_zero (C b : ℕ) : rotPos C 0 b = b := by
  simp only [rotPos]
  split_ifs <;> omega

lemma rotPos_succ (C m b : ℕ) : rotPos C (m + 1) b =
    if b = C + (m + 1) then rotPos C m (C + m)
    else if b = C + m then rotPos C m (C + (m + 1)) else rotPos C m b := by
  simp only [rotPos]
  split_ifs <;> omega

lemma rotPos_mid {C m b : ℕ} (h1 : C ≤ b) (h2 : b < C + m) : rotPos C m b = b + 1 := by
  unfold rotPos; rw [if_pos ⟨h1, h2⟩]

lemma rotPos_top (C m : ℕ) : rotPos C m (C + m) = C := by
  unfold rotPos; rw [if_neg (by omega), if_pos rfl]

lemma rotPos_out {C m b : ℕ} (h : b < C ∨ C + m < b) : rotPos C m b = b := by
  unfold rotPos; rw [if_neg (by omega), if_neg (by omega)]

lemma cnt_eq (p : ℕ) : L.cnt p = L.cnt 0 + p := by simp only [cnt]; omega

def rotAux (k : ℕ) : ℕ → Basis L.size → Basis L.size
  | 0, i => i
  | m + 1, i => cswapIdx (L.out k) (L.cnt (m + 1)) (L.cnt m) (rotAux k m i)

lemma rotAux_succ (k m : ℕ) (i : Basis L.size) :
    L.rotAux k (m + 1) i = cswapIdx (L.out k) (L.cnt (m + 1)) (L.cnt m) (L.rotAux k m i) := rfl

/-- Index map of the counter update of block `k`. -/
def incIdx (k : ℕ) (i : Basis L.size) : Basis L.size := L.rotAux k L.r i

lemma run_incAux {k : ℕ} (hk : k < L.r) (m : ℕ) (hm : m ≤ L.r) (ψ : State L.size) :
    run ((List.range m).reverse.flatMap fun p => gCSwap (L.out k) (L.cnt (p + 1)) (L.cnt p)) ψ =
      fun i => ψ (L.rotAux k m i) := by
  induction m generalizing ψ with
  | zero => funext i; rfl
  | succ m ih =>
    have hc1 : L.cnt (m + 1) < L.size := by simp only [cnt, size, res]; omega
    have hc0 : L.cnt m < L.size := by simp only [cnt, size, res]; omega
    have ho : L.out k < L.size := by simp only [out, size, res]; omega
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, run_append, ih (by omega),
      run_gCSwap ho hc1 hc0 (by simp only [out, cnt]; omega) (by simp only [out, cnt]; omega)
        (by simp only [cnt]; omega)]
    funext i
    rw [rotAux_succ]

lemma run_increment {k : ℕ} (hk : k < L.r) (ψ : State L.size) :
    run (L.increment k) ψ = fun i => ψ (L.incIdx k i) :=
  L.run_incAux hk L.r le_rfl ψ

lemma bit_cswapIdx {N c x y : ℕ} (hx : x < N) (hy : y < N) (hxy : x ≠ y) (i : Basis N) (b : ℕ) :
    bit (cswapIdx c x y i) b =
      if bit i c then (if b = x then bit i y else if b = y then bit i x else bit i b)
      else bit i b := by
  unfold cswapIdx
  by_cases hbx : b = x
  · subst hbx
    cases hc : bit i c <;> cases hX : bit i b <;> cases hY : bit i y <;>
      simp [hc, hX, hY, bit_flip hx, bit_flip hy, hxy, Ne.symm hxy]
  · by_cases hby : b = y
    · subst hby
      cases hc : bit i c <;> cases hX : bit i x <;> cases hY : bit i b <;>
        simp [hc, hX, hY, bit_flip hx, bit_flip hy, hxy, Ne.symm hxy, hbx]
    · cases hc : bit i c <;> cases hX : bit i x <;> cases hY : bit i y <;>
        simp [hc, hX, hY, bit_flip hx, bit_flip hy, hbx, hby, Ne.symm hbx, Ne.symm hby]

lemma bit_rotAux {k : ℕ} (hk : k < L.r) (i : Basis L.size) :
    ∀ m ≤ L.r, ∀ b, bit (L.rotAux k m i) b =
      if bit i (L.out k) then bit i (rotPos (L.cnt 0) m b) else bit i b := by
  intro m hm
  induction m with
  | zero =>
    intro b
    rw [rotPos_zero]
    cases bit i (L.out k) <;> rfl
  | succ m ih =>
    intro b
    have hc1 : L.cnt (m + 1) < L.size := by simp only [cnt, size, res]; omega
    have hc0 : L.cnt m < L.size := by simp only [cnt, size, res]; omega
    have hne : L.cnt (m + 1) ≠ L.cnt m := by simp only [cnt]; omega
    have hout : bit (L.rotAux k m i) (L.out k) = bit i (L.out k) := by
      rw [ih (by omega)]
      have : rotPos (L.cnt 0) m (L.out k) = L.out k :=
        rotPos_out (Or.inl (by simp only [out, cnt]; omega))
      rw [this]; cases bit i (L.out k) <;> rfl
    rw [rotAux_succ, bit_cswapIdx hc1 hc0 hne, hout]
    simp only [ih (by omega : m ≤ L.r)]
    rw [rotPos_succ]
    have e1 : L.cnt (m + 1) = L.cnt 0 + (m + 1) := by simp only [cnt]; omega
    have e0 : L.cnt m = L.cnt 0 + m := by simp only [cnt]; omega
    rw [e1, e0]
    by_cases hb : bit i (L.out k) = true
    · simp only [hb, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [hb, ↓reduceIte, Bool.false_eq_true]

lemma bit_inc {k : ℕ} (hk : k < L.r) (i : Basis L.size) (b : ℕ) :
    bit (L.incIdx k i) b = if bit i (L.out k) then bit i (rotPos (L.cnt 0) L.r b) else bit i b :=
  L.bit_rotAux hk i L.r le_rfl b

lemma inc_other {k : ℕ} (hk : k < L.r) (i : Basis L.size) {b : ℕ}
    (hb : b < L.cnt 0 ∨ L.cnt L.r < b) : bit (L.incIdx k i) b = bit i b := by
  rw [L.bit_inc hk]
  have : rotPos (L.cnt 0) L.r b = b := by
    rw [L.cnt_eq L.r] at hb
    exact rotPos_out hb
  rw [this]; cases bit i (L.out k) <;> rfl

lemma inc_cnt {k : ℕ} (hk : k < L.r) (i : Basis L.size) (ho : bit i (L.out k) = true) {p : ℕ}
    (hp : p < L.r) : bit (L.incIdx k i) (L.cnt p) = bit i (L.cnt (p + 1)) := by
  rw [L.bit_inc hk, if_pos ho]
  congr 1
  rw [rotPos_mid (by rw [L.cnt_eq p]; omega) (by rw [L.cnt_eq p]; omega), L.cnt_eq p,
    L.cnt_eq (p + 1)]
  omega

lemma inc_cnt_top {k : ℕ} (hk : k < L.r) (i : Basis L.size) (ho : bit i (L.out k) = true) :
    bit (L.incIdx k i) (L.cnt L.r) = bit i (L.cnt 0) := by
  rw [L.bit_inc hk, if_pos ho]
  congr 1
  rw [L.cnt_eq L.r, rotPos_top]

lemma inc_off {k : ℕ} (hk : k < L.r) (i : Basis L.size) (ho : bit i (L.out k) = false) :
    L.incIdx k i = i :=
  ext_bit fun b _ => by rw [L.bit_inc hk, ho]; rfl

/-! ### One block -/

/-- The state after the Hadamard test of block `k`, before the counter update. -/
def bOut (k : ℕ) (ψ : State L.size) (j : Basis L.size) : ℂ :=
  if L.scrZ j then
    (ψ (clrIdx (L.blkMask k) j) - (polarity (bit j (L.out k)) : ℂ) * L.gPhase D k (L.labVal k j) j *
      ψ (xorIdx (L.wMask k (D.word (L.labVal k j)) L.n) (clrIdx (L.blkMask k) j))) /
      (((Real.sqrt 2 : ℝ) : ℂ) ^ L.w * 2)
  else 0

lemma scrZ_congr {N : ℕ} {i j : Basis N} (h : ∀ p < L.w, bit i (L.scr p) = bit j (L.scr p)) :
    L.scrZ i = L.scrZ j := by
  simp only [scrZ]
  exact all_range_congr fun p hp => by rw [h p hp]

lemma labVal_congr {N : ℕ} (k : ℕ) {i j : Basis N}
    (h : ∀ p < L.w, bit i (L.lab k p) = bit j (L.lab k p)) : L.labVal k i = L.labVal k j := by
  simp only [labVal]
  exact sum_congr rfl fun p hp => by rw [h p (mem_range.mp hp)]

lemma gPhase_congr {N : ℕ} (k ℓ : ℕ) {i j : Basis N}
    (h : ∀ q < L.n, bit i (L.wit k q) = bit j (L.wit k q)) : L.gPhase D k ℓ i = L.gPhase D k ℓ j := by
  simp only [gPhase]
  rw [L.wPhase_congr k _ _ h]

lemma clr_xor {k : ℕ} (wd : ℕ → Fin 4) (hk : k < L.r) (y : Basis L.size) :
    clrIdx (L.blkMask k) (xorIdx (L.wMask k wd L.n) y) =
      xorIdx (L.wMask k wd L.n) (clrIdx (L.blkMask k) y) :=
  ext_bit fun b hb => by
    rw [bit_clrIdx, bit_xorIdx_lt _ _ hb, bit_xorIdx_lt _ _ hb, bit_clrIdx]
    by_cases h : b < L.r * L.n
    · rw [L.blkMask_lo k h]
      cases bit y b <;> cases L.wMask k wd L.n b <;> rfl
    · rw [L.wMask_off hk wd (not_lt.mp h)]
      cases bit y b <;> cases L.blkMask k b <;> rfl

lemma h_out_step {k : ℕ} (hk : k < L.r) (ψ : State L.size) :
    (Gate.h (L.out k)).apply (fun i => if L.scrZ i then
        (if bit i (L.out k) && decide (L.labVal k i < 2 ^ L.w) then
          L.gPhase D k (L.labVal k i) i * L.hsOut k ψ (xorIdx (L.wMask k (D.word (L.labVal k i)) L.n) i)
        else L.hsOut k ψ i)
      else 0) = L.bOut D k ψ := by
  have h1 := L.blk_le hk L.n
  have h2 := L.blk_le hk L.w
  have hout : L.out k < L.size := by simp only [out, size, res]; omega
  funext j
  rw [h_at]
  have hsf : L.scrZ (flip (L.out k) j) = L.scrZ j :=
    L.scrZ_congr fun p _ => bit_flip_ne hout (by simp only [out, scr, res]; omega) j
  have hlf : L.labVal k (flip (L.out k) j) = L.labVal k j :=
    L.labVal_congr k fun p hp => bit_flip_ne hout (by simp only [out, lab]; omega) j
  have hof : bit (flip (L.out k) j) (L.out k) = !bit j (L.out k) := bit_flip_self hout j
  have hgf : ∀ ℓ, L.gPhase D k ℓ (flip (L.out k) j) = L.gPhase D k ℓ j := fun ℓ =>
    L.gPhase_congr D k ℓ fun q hq => bit_flip_ne hout (by simp only [out, wit]; omega) j
  have hcf : clrIdx (L.blkMask k) (flip (L.out k) j) = clrIdx (L.blkMask k) j :=
    ext_bit fun b _ => by
      rw [bit_clrIdx, bit_clrIdx, bit_flip hout]
      by_cases hb : L.out k = b
      · subst hb; rw [L.blkMask_out]; simp
      · simp [hb]
  have hlt : decide (L.labVal k j < 2 ^ L.w) = true := decide_eq_true (L.labVal_lt k j)
  simp only [hsOut, bOut, hsf, hlf, hof, hgf, hlt, Bool.and_true, L.clr_xor _ hk, hcf]
  have e : ((Real.sqrt 2 : ℝ) : ℂ) ^ L.w * 2 =
      ((Real.sqrt 2 : ℝ) : ℂ) ^ (L.w + 1) * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, mul_assoc, sqrt2_mul']
  rw [e]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ (L.w + 1) ≠ 0 := pow_ne_zero _ sqrt2_ne'
  have hr := sqrt2_ne'
  generalize ((Real.sqrt 2 : ℝ) : ℂ) ^ (L.w + 1) = s at hs ⊢
  generalize ((Real.sqrt 2 : ℝ) : ℂ) = r at hr ⊢
  cases hz : L.scrZ j <;> cases hb : bit j (L.out k) <;> simp [polarity] <;>
    (try field_simp) <;> ring

theorem run_block {k : ℕ} (hk : k < L.r) (hw : 0 < L.w) (ψ : State L.size)
    (hψ : ∀ i, (L.scrZ i = false ∨ ∃ b, L.blkMask k b = true ∧ bit i b = true) → ψ i = 0) :
    run (L.block D k) ψ = fun i => L.bOut D k ψ (L.incIdx k i) := by
  have h1 := L.blk_le hk L.n
  have h2 := L.blk_le hk L.w
  have hA := L.run_hs hk ψ (fun i h => hψ i (Or.inr h))
  have hsupp : ∀ i, L.scrZ i = false → L.hsOut k ψ i = 0 := by
    intro i hi
    have : L.scrZ (clrIdx (L.blkMask k) i) = L.scrZ i :=
      L.scrZ_congr fun p _ => by
        rw [bit_clrIdx, L.blkMask_hi hk (by simp only [scr, res]; omega), Bool.not_false,
          Bool.and_true]
    simp only [hsOut]
    rw [hψ _ (Or.inl (this.trans hi)), zero_div]
  have hS := L.run_sweep D hk hw (2 ^ L.w) le_rfl (L.hsOut k ψ) hsupp
  rw [L.block_eq D k]
  simp only [run_append, hA, hS, run_cons, run_nil, L.run_increment hk, L.h_out_step D hk ψ]

end Lay


lemma lt_pow_iff {N m : ℕ} (j : Basis N) : j.val < 2 ^ m ↔ ∀ b, m ≤ b → b < N → bit j b = false := by
  constructor
  · intro h b hb _
    exact Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hb))
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro b hb
    by_cases hbN : b < N
    · exact h b hb hbN
    · exact bit_ge j (not_lt.mp hbN)

namespace Lay
variable (L : Lay) (D : Table)

/-! ### The clean form of the state after `k` blocks -/

/-- Number of accepted trials among the first `k` blocks. -/
def count {N : ℕ} (k : ℕ) (i : Basis N) : ℕ := ∑ k' ∈ range k, (bit i (L.out k')).toNat

/-- Registers in their expected state after `k` blocks. -/
def Good (k : ℕ) (i : Basis L.size) : Prop :=
  L.scrZ i = true ∧ bit i L.res = false ∧
  (∀ k', k ≤ k' → k' < L.r → bit i (L.out k') = false ∧ ∀ p < L.w, bit i (L.lab k' p) = false) ∧
  ∀ p ≤ L.r, bit i (L.cnt p) = decide (p = L.count k i)

noncomputable instance Good.dec (k : ℕ) (i : Basis L.size) : Decidable (L.Good k i) :=
  Classical.dec _

def witVal {N : ℕ} (k : ℕ) (i : Basis N) : ℕ := ∑ q ∈ range L.n, (bit i (L.wit k q)).toNat * 2 ^ q

def witB {N : ℕ} (k : ℕ) (i : Basis N) : Basis L.n := ⟨L.witVal k i, sum_bits_lt _ _⟩

def wordPhase (ℓ : ℕ) (v : Basis L.n) : ℂ := ∏ q ∈ range L.n, cpPhase (D.word ℓ q) (bit v q)

def wordFlip (ℓ q : ℕ) : Bool := cpFlips (D.word ℓ q)

def sgn (ℓ : ℕ) : ℂ := if D.neg ℓ then -1 else 1

/-- The one-trial kernel: outcome `b`, label `ℓ`, witness output `v`, witness input `u`. -/
def Kern (b : Bool) (ℓ : ℕ) (v u : Basis L.n) : ℂ :=
  ((if v = u then 1 else 0) - (polarity b : ℂ) * sgn D ℓ * L.wordPhase D ℓ v *
    (if xorIdx (wordFlip D ℓ) v = u then 1 else 0)) / (((Real.sqrt 2 : ℝ) : ℂ) ^ L.w * 2)

def E (k : ℕ) (i : Basis L.size) (k' : Fin L.r) (u : Basis L.n) : ℂ :=
  if k'.val < k then L.Kern D (bit i (L.out k')) (L.labVal k' i) (L.witB k' i) u
  else if L.witB k' i = u then 1 else 0

/-- Amplitude of the clean state after `k` blocks. -/
def F (w : Blocks L.n L.r) (k : ℕ) (i : Basis L.size) : ℂ :=
  ∑ t : Fin L.r → Basis L.n, (∏ k', L.E D k i k' (t k')) * w t

lemma count_congr {N : ℕ} (k : ℕ) {i j : Basis N}
    (h : ∀ k' < k, bit i (L.out k') = bit j (L.out k')) : L.count k i = L.count k j :=
  sum_congr rfl fun k' hk' => by rw [h k' (mem_range.mp hk')]

lemma count_le {N : ℕ} (k : ℕ) (i : Basis N) : L.count k i ≤ k := by
  unfold count
  calc ∑ k' ∈ range k, (bit i (L.out k')).toNat ≤ ∑ k' ∈ range k, 1 :=
        sum_le_sum fun k' _ => Bool.toNat_le _
    _ = k := by simp

lemma count_succ {N : ℕ} (k : ℕ) (i : Basis N) :
    L.count (k + 1) i = L.count k i + (bit i (L.out k)).toNat := sum_range_succ _ _

lemma bit_witB {N : ℕ} (k : ℕ) (i : Basis N) {q : ℕ} (hq : q < L.n) :
    bit (L.witB k i) q = bit i (L.wit k q) := by
  show (L.witVal k i).testBit q = _
  rw [witVal, testBit_sum_bits]
  simp [hq]

lemma witB_congr {N : ℕ} (k : ℕ) {i j : Basis N}
    (h : ∀ q < L.n, bit i (L.wit k q) = bit j (L.wit k q)) : L.witB k i = L.witB k j := by
  apply Fin.ext
  show L.witVal k i = L.witVal k j
  unfold witVal
  exact sum_congr rfl fun q hq => by rw [h q (mem_range.mp hq)]

lemma wMask_wit (k : ℕ) (wd : ℕ → Fin 4) {k' q : ℕ} (hq : q < L.n) :
    L.wMask k wd L.n (L.wit k' q) = (decide (k' = k) && cpFlips (wd q)) := by
  have hw : L.wit k' q = k' * L.n + q := rfl
  by_cases h : k' = k
  · subst h
    have h1 : k' * L.n ≤ L.wit k' q ∧ L.wit k' q < k' * L.n + L.n := by rw [hw]; omega
    have h2 : L.wit k' q - k' * L.n = q := by rw [hw]; omega
    simp only [wMask, decide_eq_true h1, h2, decide_eq_true (rfl : k' = k'), decide_true,
      Bool.true_and]
  · have h1 : ¬ (k * L.n ≤ L.wit k' q ∧ L.wit k' q < k * L.n + L.n) := by
      rw [hw]; exact fun h' => h ((blk_range hq).mp h')
    simp only [wMask, decide_eq_false h1, Bool.false_and, decide_eq_false h]

lemma witB_xor {k : ℕ} (hk : k < L.r) (wd : ℕ → Fin 4) (i : Basis L.size) :
    L.witB k (xorIdx (L.wMask k wd L.n) i) = xorIdx (fun q => cpFlips (wd q)) (L.witB k i) := by
  have h1 := L.blk_le hk L.n
  apply ext_bit
  intro q hq
  have hw : L.wit k q < L.size := by simp only [wit, size, res]; omega
  rw [L.bit_witB k _ hq, bit_xorIdx_lt _ _ hw, bit_xorIdx_lt _ _ hq, L.bit_witB k _ hq,
    L.wMask_wit k wd hq]
  simp

lemma witB_xor_ne {k k' : ℕ} (hk' : k' < L.r) (h : k' ≠ k) (wd : ℕ → Fin 4) (i : Basis L.size) :
    L.witB k' (xorIdx (L.wMask k wd L.n) i) = L.witB k' i := by
  have h1 := L.blk_le hk' L.n
  apply L.witB_congr k'
  intro q hq
  have hw : L.wit k' q < L.size := by simp only [wit, size, res]; omega
  rw [bit_xorIdx_lt _ _ hw, L.wMask_wit k wd hq]
  simp [h]

lemma gPhase_eq {N : ℕ} (k ℓ : ℕ) (i : Basis N) :
    L.gPhase D k ℓ i = sgn D ℓ * L.wordPhase D ℓ (L.witB k i) := by
  unfold gPhase sgn wordPhase wPhase
  congr 1
  apply prod_congr rfl
  intro q hq
  rw [L.bit_witB k i (mem_range.mp hq)]

theorem F_succ (w : Blocks L.n L.r) {k : ℕ} (hk : k < L.r) (i : Basis L.size) :
    L.F D w (k + 1) i =
      (L.F D w k i - (polarity (bit i (L.out k)) : ℂ) * L.gPhase D k (L.labVal k i) i *
        L.F D w k (xorIdx (L.wMask k (D.word (L.labVal k i)) L.n) i)) /
        (((Real.sqrt 2 : ℝ) : ℂ) ^ L.w * 2) := by
  obtain ⟨kF, hkF⟩ : ∃ kF : Fin L.r, kF.val = k := ⟨⟨k, hk⟩, rfl⟩
  have h1 := L.blk_le hk L.n
  generalize hℓ : L.labVal k i = ℓ
  generalize hi' : xorIdx (L.wMask k (D.word ℓ) L.n) i = i'
  have hE1 : ∀ k' ∈ univ.erase kF, ∀ u, L.E D (k + 1) i k' u = L.E D k i k' u := by
    intro k' hk' u
    have hne : k'.val ≠ k := fun h => (Finset.mem_erase.mp hk').1 (Fin.ext (h.trans hkF.symm))
    unfold E
    by_cases h : k'.val < k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have hE2 : ∀ k' ∈ univ.erase kF, ∀ u, L.E D k i' k' u = L.E D k i k' u := by
    intro k' hk' u
    have hne : k'.val ≠ k := fun h => (Finset.mem_erase.mp hk').1 (Fin.ext (h.trans hkF.symm))
    have hw : L.witB k' i' = L.witB k' i := by rw [← hi']; exact L.witB_xor_ne k'.2 hne _ i
    have ho : bit i' (L.out k') = bit i (L.out k') := by
      have h2 := L.blk_le hk L.w
      rw [← hi', bit_xorIdx_lt _ _ (by simp only [out, size, res]; omega),
        L.wMask_off hk _ (by simp only [out]; omega), Bool.xor_false]
    have hl : L.labVal k' i' = L.labVal k' i := by
      rw [← hi']
      exact L.labVal_xorIdx k' (fun p _ => L.wMask_off hk _ (by simp only [lab]; omega)) i
    unfold E
    rw [hw, ho, hl]
  have hK1 : ∀ u, L.E D (k + 1) i kF u = L.Kern D (bit i (L.out k)) ℓ (L.witB k i) u := by
    intro u
    unfold E
    rw [if_pos (by omega), hkF, hℓ]
  have hK2 : ∀ u, L.E D k i kF u = if L.witB k i = u then 1 else 0 := by
    intro u
    unfold E
    rw [if_neg (by omega), hkF]
  have hK3 : ∀ u, L.E D k i' kF u =
      if xorIdx (wordFlip D ℓ) (L.witB k i) = u then 1 else 0 := by
    intro u
    unfold E
    rw [if_neg (by omega), hkF, ← hi', L.witB_xor hk]
    rfl
  rw [L.gPhase_eq D]
  simp only [F]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e1 : ∏ k', L.E D (k + 1) i k' (t k') =
      L.Kern D (bit i (L.out k)) ℓ (L.witB k i) (t kF) *
        ∏ k' ∈ univ.erase kF, L.E D k i k' (t k') := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ kF)]
    simp only [hK1]
    congr 1
    exact Finset.prod_congr rfl fun k' hk' => hE1 k' hk' (t k')
  have e2 : ∏ k', L.E D k i k' (t k') =
      (if L.witB k i = t kF then 1 else 0) * ∏ k' ∈ univ.erase kF, L.E D k i k' (t k') := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ kF)]
    simp only [hK2]
  have e3 : ∏ k', L.E D k i' k' (t k') =
      (if xorIdx (wordFlip D ℓ) (L.witB k i) = t kF then 1 else 0) *
        ∏ k' ∈ univ.erase kF, L.E D k i k' (t k') := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ kF)]
    simp only [hK3]
    congr 1
    exact Finset.prod_congr rfl fun k' hk' => hE2 k' hk' (t k')
  rw [e1, e2, e3]
  simp only [Kern]
  ring

lemma F_congr (w : Blocks L.n L.r) (k : ℕ) {j j' : Basis L.size}
    (hw : ∀ b < L.r * L.n, bit j b = bit j' b)
    (hol : ∀ k' < k, bit j (L.out k') = bit j' (L.out k') ∧
      ∀ p < L.w, bit j (L.lab k' p) = bit j' (L.lab k' p)) :
    L.F D w k j = L.F D w k j' := by
  simp only [F]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  refine prod_congr rfl fun k' _ => ?_
  have hW : L.witB k' j = L.witB k' j' := L.witB_congr k' fun q hq => hw _ (by
    have := L.blk_le k'.2 L.n; simp only [wit]; omega)
  unfold E
  by_cases h : k'.val < k
  · obtain ⟨ho, hl⟩ := hol k' h
    rw [if_pos h, if_pos h, hW, ho, L.labVal_congr k' hl]
  · rw [if_neg h, if_neg h, hW]

lemma Good_of_agree (k : ℕ) {i j : Basis L.size} (h : ∀ b, L.r * L.n ≤ b → bit i b = bit j b)
    (hi : L.Good k i) : L.Good k j := by
  obtain ⟨h1, h2, h3, h4⟩ := hi
  have hc : L.count k i = L.count k j :=
    L.count_congr k fun k' _ => h _ (by simp only [out]; omega)
  have hs : L.scrZ i = L.scrZ j := L.scrZ_congr fun p _ => h _ (by simp only [scr, res]; omega)
  refine ⟨hs ▸ h1, (h L.res (by simp only [res]; omega)) ▸ h2, fun k' hk1 hk2 => ?_,
    fun p hp => ?_⟩
  · obtain ⟨h5, h6⟩ := h3 k' hk1 hk2
    refine ⟨by rw [← h _ (by simp only [out]; omega)]; exact h5, fun p hp => ?_⟩
    rw [← h _ (by simp only [lab]; omega)]; exact h6 p hp
  · rw [← h _ (by simp only [cnt]; omega), ← hc]; exact h4 p hp

lemma Good_congr (k : ℕ) {i j : Basis L.size} (h : ∀ b, L.r * L.n ≤ b → bit i b = bit j b) :
    L.Good k i ↔ L.Good k j :=
  ⟨L.Good_of_agree k h, L.Good_of_agree k fun b hb => (h b hb).symm⟩

lemma Good_step {k : ℕ} (hk : k < L.r) (i : Basis L.size) :
    L.Good k (clrIdx (L.blkMask k) (L.incIdx k i)) ↔ L.Good (k + 1) i := by
  have h1 := L.blk_le hk L.n
  have h2 := L.blk_le hk L.w
  have hcb : ∀ b, bit (clrIdx (L.blkMask k) (L.incIdx k i)) b =
      (bit (L.incIdx k i) b && !L.blkMask k b) := bit_clrIdx _ _
  have hlow : ∀ b, b < L.cnt 0 → L.blkMask k b = false →
      bit (clrIdx (L.blkMask k) (L.incIdx k i)) b = bit i b := by
    intro b hb hm
    rw [hcb, hm, L.inc_other hk i (Or.inl hb)]; simp
  have hhigh : ∀ b, L.cnt L.r < b → bit (clrIdx (L.blkMask k) (L.incIdx k i)) b = bit i b := by
    intro b hb
    rw [hcb, L.blkMask_hi hk (by simp only [cnt] at hb; omega), L.inc_other hk i (Or.inr hb)]
    simp
  have hcnt : ∀ p, bit (clrIdx (L.blkMask k) (L.incIdx k i)) (L.cnt p) =
      bit (L.incIdx k i) (L.cnt p) := by
    intro p
    rw [hcb, L.blkMask_hi hk (by simp only [cnt]; omega)]; simp
  have hcount : L.count k (clrIdx (L.blkMask k) (L.incIdx k i)) = L.count k i :=
    L.count_congr k fun k' hk' =>
      hlow _ (by simp only [out, cnt]; omega) (L.blkMask_out' hk (by omega))
  have hscr : L.scrZ (clrIdx (L.blkMask k) (L.incIdx k i)) = L.scrZ i :=
    L.scrZ_congr fun p _ => hhigh _ (by simp only [scr, res, cnt]; omega)
  have hres : bit (clrIdx (L.blkMask k) (L.incIdx k i)) L.res = bit i L.res :=
    hhigh _ (by simp only [res, cnt]; omega)
  have hle := L.count_le k i
  unfold Good
  rw [hscr, hres, hcount, L.count_succ]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr
  · constructor
    · intro h k' hk1 hk2
      have h3 := L.blk_le hk2 L.w
      obtain ⟨ho, hl⟩ := h k' (by omega) hk2
      refine ⟨?_, fun p hp => ?_⟩
      · rw [← hlow _ (by simp only [out, cnt]; omega) (L.blkMask_out' hk (by omega))]; exact ho
      · rw [← hlow _ (by simp only [lab, cnt]; omega)
          (by rw [L.blkMask_lab hk hk2 hp]; exact decide_eq_false (by omega))]
        exact hl p hp
    · intro h k' hk1 hk2
      have h3 := L.blk_le hk2 L.w
      by_cases hkk : k' = k
      · subst hkk
        refine ⟨?_, fun p hp => ?_⟩
        · rw [hcb, L.blkMask_out]; simp
        · rw [hcb, L.blkMask_lab hk hk2 hp]; simp
      · obtain ⟨ho, hl⟩ := h k' (by omega) hk2
        refine ⟨?_, fun p hp => ?_⟩
        · rw [hlow _ (by simp only [out, cnt]; omega) (L.blkMask_out' hk hkk)]; exact ho
        · rw [hlow _ (by simp only [lab, cnt]; omega)
            (by rw [L.blkMask_lab hk hk2 hp]; exact decide_eq_false hkk)]
          exact hl p hp
  · simp only [hcnt]
    cases ho : bit i (L.out k)
    · rw [L.inc_off hk i ho]; simp
    · simp only [Bool.toNat_true]
      constructor
      · intro h p hp
        rcases Nat.eq_zero_or_pos p with rfl | hp0
        · rw [← L.inc_cnt_top hk i ho, h L.r le_rfl, decide_eq_false (by omega),
            decide_eq_false (by omega)]
        · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
          rw [← L.inc_cnt hk i ho (by omega), h p' (by omega)]
          exact decide_eq_decide.mpr (by omega)
      · intro h p hp
        rcases Nat.lt_or_ge p L.r with hp' | hp'
        · rw [L.inc_cnt hk i ho hp', h (p + 1) (by omega)]
          exact decide_eq_decide.mpr (by omega)
        · have : p = L.r := by omega
          subst this
          rw [L.inc_cnt_top hk i ho, h 0 (by omega), decide_eq_false (by omega),
            decide_eq_false (by omega)]

lemma good_supp (w : Blocks L.n L.r) {k : ℕ} (hk : k < L.r) (i : Basis L.size)
    (h : L.scrZ i = false ∨ ∃ b, L.blkMask k b = true ∧ bit i b = true) :
    (if L.Good k i then L.F D w k i else 0) = 0 := by
  rw [if_neg]
  rintro ⟨h1, -, h3, -⟩
  rcases h with h | ⟨b, hb, hbi⟩
  · rw [h] at h1; exact absurd h1 (by decide)
  · have hb' := hb
    simp only [blkMask, decide_eq_true_eq, hqs, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hb'
    obtain ⟨ho, hl⟩ := h3 k le_rfl hk
    rcases hb' with ⟨p, hp, rfl⟩ | rfl
    · rw [hl p hp] at hbi; exact absurd hbi (by decide)
    · rw [ho] at hbi; exact absurd hbi (by decide)

lemma block_step (w : Blocks L.n L.r) {k : ℕ} (hk : k < L.r) (i : Basis L.size) :
    L.bOut D k (fun i => if L.Good k i then L.F D w k i else 0) (L.incIdx k i) =
      if L.Good (k + 1) i then L.F D w (k + 1) i else 0 := by
  have h1 := L.blk_le hk L.n
  have h2 := L.blk_le hk L.w
  have hinc : ∀ b, b < L.cnt 0 → bit (L.incIdx k i) b = bit i b :=
    fun b hb => L.inc_other hk i (Or.inl hb)
  have hs : L.scrZ (L.incIdx k i) = L.scrZ i :=
    L.scrZ_congr fun p _ => L.inc_other hk i (Or.inr (by simp only [scr, res, cnt]; omega))
  have ho : bit (L.incIdx k i) (L.out k) = bit i (L.out k) :=
    hinc _ (by simp only [out, cnt]; omega)
  have hl : L.labVal k (L.incIdx k i) = L.labVal k i :=
    L.labVal_congr k fun p hp => hinc _ (by simp only [lab, cnt]; omega)
  have hg : ∀ ℓ, L.gPhase D k ℓ (L.incIdx k i) = L.gPhase D k ℓ i := fun ℓ =>
    L.gPhase_congr D k ℓ fun q hq => hinc _ (by simp only [wit, cnt]; omega)
  have hag1 : ∀ b < L.r * L.n, bit (clrIdx (L.blkMask k) (L.incIdx k i)) b = bit i b := by
    intro b hb
    rw [bit_clrIdx, L.blkMask_lo k hb, hinc b (by simp only [cnt]; omega)]; simp
  have hag2 : ∀ k' < k, bit (clrIdx (L.blkMask k) (L.incIdx k i)) (L.out k') = bit i (L.out k') ∧
      ∀ p < L.w, bit (clrIdx (L.blkMask k) (L.incIdx k i)) (L.lab k' p) = bit i (L.lab k' p) := by
    intro k' hk'
    have h3 := L.blk_le (show k' < L.r by omega) L.w
    refine ⟨?_, fun p hp => ?_⟩
    · rw [bit_clrIdx, L.blkMask_out' hk (by omega), hinc _ (by simp only [out, cnt]; omega)]
      simp
    · rw [bit_clrIdx, L.blkMask_lab hk (by omega) hp, decide_eq_false (by omega),
        hinc _ (by simp only [lab, cnt]; omega)]
      simp
  generalize hℓ : L.labVal k i = ℓ
  have hF1 : L.F D w k (clrIdx (L.blkMask k) (L.incIdx k i)) = L.F D w k i :=
    L.F_congr D w k hag1 hag2
  have hoff : ∀ b, L.r * L.n ≤ b → ∀ j : Basis L.size,
      bit (xorIdx (L.wMask k (D.word ℓ) L.n) j) b = bit j b := fun b hb j => by
    by_cases hb' : b < L.size
    · rw [bit_xorIdx_lt _ _ hb', L.wMask_off hk _ hb, Bool.xor_false]
    · rw [bit_ge _ (not_lt.mp hb'), bit_ge _ (not_lt.mp hb')]
  have hF2 : L.F D w k (xorIdx (L.wMask k (D.word ℓ) L.n) (clrIdx (L.blkMask k) (L.incIdx k i))) =
      L.F D w k (xorIdx (L.wMask k (D.word ℓ) L.n) i) := by
    apply L.F_congr D w k
    · intro b hb
      have hb' : b < L.size := by simp only [size, res]; omega
      rw [bit_xorIdx_lt _ _ hb', bit_xorIdx_lt _ _ hb', hag1 b hb]
    · intro k' hk'
      obtain ⟨ho', hl'⟩ := hag2 k' hk'
      refine ⟨?_, fun p hp => ?_⟩
      · rw [hoff _ (by simp only [out]; omega), hoff _ (by simp only [out]; omega), ho']
      · rw [hoff _ (by simp only [lab]; omega), hoff _ (by simp only [lab]; omega), hl' p hp]
  have hG1 : L.Good k (clrIdx (L.blkMask k) (L.incIdx k i)) ↔ L.Good (k + 1) i := L.Good_step hk i
  have hG2 : L.Good k (xorIdx (L.wMask k (D.word ℓ) L.n) (clrIdx (L.blkMask k) (L.incIdx k i))) ↔
      L.Good (k + 1) i := by
    rw [← hG1]
    exact L.Good_congr k fun b hb => hoff b hb _
  unfold bOut
  rw [hs, ho, hl, hg, hℓ]
  simp only [hG1, hG2, hF1, hF2]
  rw [L.F_succ D w hk i, hℓ]
  by_cases hG : L.Good (k + 1) i
  · have hz : L.scrZ i = true := hG.1
    simp [hz, hG]
  · simp [hG]

lemma pos_cases {b : ℕ} (hb : b < L.size) :
    (∃ k < L.r, ∃ q < L.n, b = L.wit k q) ∨ (∃ k < L.r, ∃ p < L.w, b = L.lab k p) ∨
    (∃ k < L.r, b = L.out k) ∨ (∃ p ≤ L.r, b = L.cnt p) ∨ b = L.res ∨
    (∃ p < L.w, b = L.scr p) := by
  simp only [size, res] at hb
  by_cases h1 : b < L.r * L.n
  · left
    have hn : 0 < L.n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at h1; omega
    refine ⟨b / L.n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm L.n L.r]; exact h1), b % L.n,
      Nat.mod_lt _ hn, ?_⟩
    simp only [wit]
    exact (Nat.div_add_mod' b L.n).symm
  right
  by_cases h2 : b < L.r * L.n + L.r * L.w
  · left
    have hw : 0 < L.w := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at h2; omega
    refine ⟨(b - L.r * L.n) / L.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm L.w L.r]; omega),
      (b - L.r * L.n) % L.w, Nat.mod_lt _ hw, ?_⟩
    simp only [lab]
    have := Nat.div_add_mod' (b - L.r * L.n) L.w
    omega
  right
  by_cases h3 : b < L.r * L.n + L.r * L.w + L.r
  · left; exact ⟨b - (L.r * L.n + L.r * L.w), by omega, by simp only [out]; omega⟩
  right
  by_cases h4 : b < L.r * L.n + L.r * L.w + L.r + (L.r + 1)
  · left; exact ⟨b - (L.r * L.n + L.r * L.w + L.r), by omega, by simp only [cnt]; omega⟩
  right
  by_cases h5 : b = L.r * L.n + L.r * L.w + L.r + (L.r + 1)
  · left; simp only [res]; exact h5
  · right
    exact ⟨b - (L.r * L.n + L.r * L.w + L.r + (L.r + 1) + 1), by omega,
      by simp only [scr, res]; omega⟩

lemma good_zero_iff (i : Basis L.size) :
    (flip (L.cnt 0) i).val < (2 ^ L.n) ^ L.r ↔ L.Good 0 i := by
  have hc : L.cnt 0 < L.size := by simp only [cnt, size, res]; omega
  rw [← pow_mul, Nat.mul_comm, lt_pow_iff]
  have hb : ∀ b, bit (flip (L.cnt 0) i) b = (bit i b ^^ decide (L.cnt 0 = b)) := bit_flip hc i
  simp only [hb]
  constructor
  · intro h
    refine ⟨?_, ?_, fun k' _ hk' => ⟨?_, fun p hp => ?_⟩, fun p hp => ?_⟩
    · rw [scrZ_iff]; intro p hp
      have := h (L.scr p) (by simp only [scr, res]; omega) (by simp only [scr, size, res]; omega)
      rwa [decide_eq_false (by simp only [scr, cnt, res]; omega), Bool.xor_false] at this
    · have := h L.res (by simp only [res]; omega) (by simp only [size]; omega)
      rwa [decide_eq_false (by simp only [cnt, res]; omega), Bool.xor_false] at this
    · have := h (L.out k') (by simp only [out]; omega) (by simp only [out, size, res]; omega)
      rwa [decide_eq_false (by simp only [cnt, out]; omega), Bool.xor_false] at this
    · have h2 := L.blk_le hk' L.w
      have := h (L.lab k' p) (by simp only [lab]; omega) (by simp only [lab, size, res]; omega)
      rwa [decide_eq_false (by simp only [cnt, lab]; omega), Bool.xor_false] at this
    · have := h (L.cnt p) (by simp only [cnt]; omega) (by simp only [cnt, size, res]; omega)
      rw [show L.count 0 i = 0 by simp [count]]
      by_cases hp0 : p = 0
      · subst hp0; rw [decide_eq_true rfl] at this; simpa using this
      · rw [decide_eq_false (by simp only [cnt]; omega), Bool.xor_false] at this
        rw [this, decide_eq_false hp0]
  · rintro ⟨h1, h2, h3, h4⟩ b hb hbN
    rcases L.pos_cases hbN with ⟨k, hk, q, hq, rfl⟩ | ⟨k, hk, p, hp, rfl⟩ | ⟨k, hk, rfl⟩ |
      ⟨p, hp, rfl⟩ | rfl | ⟨p, hp, rfl⟩
    · exfalso; have := L.blk_le hk L.n; simp only [wit] at hb; omega
    · have := L.blk_le hk L.w
      rw [(h3 k (Nat.zero_le _) hk).2 p hp, decide_eq_false (by simp only [cnt, lab]; omega)]
      rfl
    · rw [(h3 k (Nat.zero_le _) hk).1, decide_eq_false (by simp only [cnt, out]; omega)]; rfl
    · rw [h4 p hp, show L.count 0 i = 0 by simp [count]]
      by_cases hp0 : p = 0
      · subst hp0; simp
      · rw [decide_eq_false hp0, decide_eq_false (by simp only [cnt]; omega)]; rfl
    · rw [h2, decide_eq_false (by simp only [cnt, res]; omega)]; rfl
    · rw [(L.scrZ_iff i).mp h1 p hp, decide_eq_false (by simp only [cnt, scr, res]; omega)]; rfl

lemma div_mod_witVal (i : Basis L.size) (k : Fin L.r) :
    (flip (L.cnt 0) i).val / (2 ^ L.n) ^ (k : ℕ) % 2 ^ L.n = L.witVal k i := by
  have h1 := L.blk_le k.2 L.n
  have hc : L.cnt 0 < L.size := by simp only [cnt, size, res]; omega
  apply Nat.eq_of_testBit_eq
  intro q
  rw [witVal, testBit_sum_bits, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hq : q < L.n
  · simp only [hq, decide_true, Bool.true_and]
    have e : q + L.n * ↑k = L.wit k q := by simp only [wit]; ring
    rw [e]
    exact bit_flip_ne hc (by simp only [cnt, wit]; omega) i
  · simp [hq]

lemma F_zero (w : Blocks L.n L.r) (i : Basis L.size) :
    L.F D w 0 i = w (fun k => L.witB k i) := by
  simp only [F, E, Nat.not_lt_zero, if_false]
  have : ∀ t : Fin L.r → Basis L.n, (∏ k' : Fin L.r, if L.witB k' i = t k' then (1 : ℂ) else 0) =
      if (fun k : Fin L.r => L.witB k i) = t then 1 else 0 := by
    intro t
    by_cases h : (fun k : Fin L.r => L.witB k i) = t
    · rw [if_pos h, Finset.prod_eq_one]
      intro k _
      rw [if_pos (congrFun h k)]
    · rw [if_neg h]
      obtain ⟨k, hk⟩ : ∃ k : Fin L.r, L.witB k i ≠ t k := by
        by_contra hc; push_neg at hc; exact h (funext hc)
      exact Finset.prod_eq_zero (mem_univ k) (if_neg hk)
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, if_true]

lemma state_zero (w : Blocks L.n L.r) :
    run (gX (L.cnt 0) ++ (List.range 0).flatMap (L.block D)) (embed L.n L.r L.size w) =
      fun i => if L.Good 0 i then L.F D w 0 i else 0 := by
  have hc : L.cnt 0 < L.size := by simp only [cnt, size, res]; omega
  rw [List.range_zero, List.flatMap_nil, List.append_nil, run_gX hc]
  funext i
  simp only [embed]
  by_cases hG : L.Good 0 i
  · rw [dif_pos ((L.good_zero_iff i).mpr hG), if_pos hG, L.F_zero D w i]
    congr 1
    funext k
    apply Fin.ext
    rw [finFunctionFinEquiv_symm_apply_val]
    exact L.div_mod_witVal i k
  · rw [dif_neg (fun h => hG ((L.good_zero_iff i).mp h)), if_neg hG]

theorem state_eq (w : Blocks L.n L.r) (hw : 0 < L.w) (k : ℕ) (hk : k ≤ L.r) :
    run (gX (L.cnt 0) ++ (List.range k).flatMap (L.block D)) (embed L.n L.r L.size w) =
      fun i => if L.Good k i then L.F D w k i else 0 := by
  induction k with
  | zero => exact L.state_zero D w
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ← List.append_assoc, run_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [L.run_block D (by omega) hw _ (fun i h => L.good_supp D w (by omega) i h)]
    funext i
    exact L.block_step D w (by omega) i

end Lay


/-- Index map of one CNOT. -/
def cxIdx {N : ℕ} (c t : ℕ) (j : Basis N) : Basis N := if bit j c then flip t j else j

lemma bit_cxIdx {N c t : ℕ} (ht : t < N) (j : Basis N) (b : ℕ) :
    bit (cxIdx c t j) b = (bit j b ^^ (bit j c && decide (t = b))) := by
  unfold cxIdx
  cases h : bit j c
  · simp
  · simp [bit_flip ht]

lemma sum_testBit (x m : ℕ) (hx : x < 2 ^ m) : ∑ p ∈ range m, (x.testBit p).toNat * 2 ^ p = x := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [testBit_sum_bits]
  by_cases hp : p < m
  · simp [hp]
  · simp only [hp, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num)
      (not_lt.mp hp)))).symm

namespace Lay
variable (L : Lay) (D : Table)

/-! ### Final readout -/

/-- Counter positions compared with the cut. -/
def fps (cut : ℚ) : List ℕ := (List.range (L.r + 1)).filter fun (p : ℕ) => decide (cut ≤ (p : ℚ))

/-- Parity of the counter bits at positions `ps`. -/
def par {N : ℕ} (i : Basis N) (ps : List ℕ) : Bool :=
  ps.foldr (fun p acc => bit i (L.cnt p) ^^ acc) false

lemma par_cons {N : ℕ} (i : Basis N) (p : ℕ) (ps : List ℕ) :
    L.par i (p :: ps) = (bit i (L.cnt p) ^^ L.par i ps) := rfl

def finIdx (ps : List ℕ) (i : Basis L.size) : Basis L.size := if L.par i ps then flip L.res i else i

lemma res_lt : L.res < L.size := by simp only [res, size]; omega

lemma par_flip_res (ps : List ℕ) (hps : ∀ p ∈ ps, p ≤ L.r) (i : Basis L.size) :
    L.par (flip L.res i) ps = L.par i ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [par_cons, par_cons, ih (fun q hq => hps q (List.mem_cons.mpr (Or.inr hq))),
      bit_flip_ne L.res_lt (by have := hps p (by simp); simp only [res, cnt]; omega)]

lemma run_cnots (ps : List ℕ) (hps : ∀ p ∈ ps, p ≤ L.r) (ψ : State L.size) :
    run (ps.map fun p => Gate.cnot (L.cnt p) L.res) ψ = fun i => ψ (L.finIdx ps i) := by
  induction ps generalizing ψ with
  | nil => funext i; rfl
  | cons p ps ih =>
    have hcp : L.cnt p ≠ L.res := by
      have := hps p (by simp); simp only [cnt, res]; omega
    rw [List.map_cons, run_cons, ih (fun q hq => hps q (List.mem_cons.mpr (Or.inr hq)))]
    funext i
    rw [cnot_at]
    congr 1
    have hb : bit (L.finIdx ps i) (L.cnt p) = bit i (L.cnt p) := by
      unfold finIdx; split_ifs
      · exact bit_flip_ne L.res_lt hcp.symm i
      · rfl
    rw [hb]
    unfold finIdx
    rw [par_cons]
    cases bit i (L.cnt p) <;> cases L.par i ps <;> simp [flip_flip' L.res_lt]

lemma finIdx_finIdx (ps : List ℕ) (hps : ∀ p ∈ ps, p ≤ L.r) (i : Basis L.size) :
    L.finIdx ps (L.finIdx ps i) = i := by
  unfold finIdx
  by_cases h : L.par i ps = true
  · rw [if_pos h, L.par_flip_res ps hps, if_pos h, flip_flip' L.res_lt]
  · rw [if_neg h, if_neg h]

lemma bit_finIdx_res (ps : List ℕ) (i : Basis L.size) :
    bit (L.finIdx ps i) L.res = (bit i L.res ^^ L.par i ps) := by
  unfold finIdx
  cases h : L.par i ps
  · simp
  · simp [bit_flip_self L.res_lt]

lemma par_onehot {N : ℕ} (i : Basis N) (s : ℕ) (ps : List ℕ) (hnd : ps.Nodup)
    (h : ∀ p ∈ ps, bit i (L.cnt p) = decide (p = s)) : L.par i ps = decide (s ∈ ps) := by
  induction ps with
  | nil => simp [par]
  | cons p ps ih =>
    rw [par_cons, h p (by simp), ih (List.nodup_cons.mp hnd).2
      (fun q hq => h q (List.mem_cons.mpr (Or.inr hq)))]
    have hnp := (List.nodup_cons.mp hnd).1
    by_cases hps : p = s
    · subst hps; simp [hnp]
    · by_cases hs : s ∈ ps
      · simp [hps, hs]
      · simp [hps, hs, Ne.symm hps]

def swapIdx (i : Basis L.size) : Basis L.size := cxIdx 0 L.res (cxIdx L.res 0 (cxIdx 0 L.res i))

lemma run_swap0 (Φ : State L.size) : run L.swap0 Φ = fun i => Φ (L.swapIdx i) := rfl

lemma bit_swapIdx (i : Basis L.size) (b : ℕ) :
    bit (L.swapIdx i) b = if b = 0 then bit i L.res else if b = L.res then bit i 0 else bit i b := by
  have h0 : 0 < L.size := by simp only [size]; omega
  have hne : (0 : ℕ) ≠ L.res := by simp only [res]; omega
  unfold swapIdx
  simp only [bit_cxIdx L.res_lt, bit_cxIdx h0]
  by_cases hb0 : b = 0
  · subst hb0
    cases bit i 0 <;> cases bit i L.res <;> simp [hne, hne.symm]
  · by_cases hbr : b = L.res
    · subst hbr
      cases bit i 0 <;> cases bit i L.res <;> simp [hne, hne.symm]
    · simp [hb0, hbr, Ne.symm hb0, Ne.symm hbr]

lemma swapIdx_swapIdx (i : Basis L.size) : L.swapIdx (L.swapIdx i) = i :=
  ext_bit fun b _ => by
    have hne : (0 : ℕ) ≠ L.res := by simp only [res]; omega
    simp only [L.bit_swapIdx]
    by_cases hb0 : b = 0
    · subst hb0; simp [hne, hne.symm]
    · by_cases hbr : b = L.res
      · subst hbr; simp [hne, hne.symm]
      · simp [hb0, hbr]

lemma fps_le (cut : ℚ) : ∀ p ∈ L.fps cut, p ≤ L.r := fun p hp => by
  simp only [fps, List.mem_filter, List.mem_range] at hp; omega

theorem accept_eq (w : Blocks L.n L.r) (hw : 0 < L.w) (cut : ℚ) :
    accept (L.circuit D cut) (embed L.n L.r L.size w) =
      ∑ i : Basis L.size,
        if L.Good L.r i ∧ cut ≤ (L.count L.r i : ℚ) then ‖L.F D w L.r i‖ ^ 2 else 0 := by
  have hfin : ∀ Ψ : State L.size, run (L.finals cut) Ψ = fun i => Ψ (L.finIdx (L.fps cut) i) :=
    fun Ψ => L.run_cnots _ (L.fps_le cut) Ψ
  have hrun : run (L.gates D cut) (embed L.n L.r L.size w) = fun i =>
      (if L.Good L.r (L.finIdx (L.fps cut) (L.swapIdx i)) then
        L.F D w L.r (L.finIdx (L.fps cut) (L.swapIdx i)) else 0) := by
    unfold gates
    rw [run_append, run_append, L.state_eq D w hw L.r le_rfl, hfin, L.run_swap0]
  show (∑ i : Basis L.size, if bit i 0 then
      ‖run (L.gates D cut) (embed L.n L.r L.size w) i‖ ^ 2 else 0) = _
  rw [hrun]
  have hinv1 : Function.Involutive L.swapIdx := L.swapIdx_swapIdx
  have hinv2 : Function.Involutive (L.finIdx (L.fps cut)) := L.finIdx_finIdx _ (L.fps_le cut)
  rw [Fintype.sum_bijective L.swapIdx hinv1.bijective _
    (fun j => if bit j L.res then
      ‖(if L.Good L.r (L.finIdx (L.fps cut) j) then L.F D w L.r (L.finIdx (L.fps cut) j) else 0)‖ ^ 2
      else 0) (fun i => by
        simp only [L.bit_swapIdx, if_true, show L.res ≠ 0 by simp only [res]; omega, if_false])]
  rw [Fintype.sum_bijective (L.finIdx (L.fps cut)) hinv2.bijective _
    (fun m => if bit (L.finIdx (L.fps cut) m) L.res then
      ‖(if L.Good L.r m then L.F D w L.r m else 0)‖ ^ 2 else 0) (fun j => by
        simp only [hinv2 j])]
  refine sum_congr rfl fun m _ => ?_
  by_cases hG : L.Good L.r m
  · obtain ⟨_, hres, _, hcnt⟩ := id hG
    have hpar : L.par m (L.fps cut) = decide (cut ≤ (L.count L.r m : ℚ)) := by
      have hnd : (L.fps cut).Nodup := (List.nodup_range ..).filter _
      rw [L.par_onehot m (L.count L.r m) (L.fps cut) hnd
        (fun p hp => hcnt p (L.fps_le cut p hp))]
      apply decide_eq_decide.mpr
      simp only [fps, List.mem_filter, List.mem_range, decide_eq_true_eq]
      have := L.count_le L.r m
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [L.bit_finIdx_res, hres, hpar]
    by_cases hc : cut ≤ (L.count L.r m : ℚ)
    · simp [hc, hG]
    · simp [hc, hG]
  · simp [hG]

/-! ### Reindexing the clean basis states -/

def labB {N : ℕ} (k : ℕ) (i : Basis N) : Basis L.w := ⟨L.labVal k i, L.labVal_lt k i⟩

def dec (i : Basis L.size) : Fin L.r → Bool × (Basis L.w × Basis L.n) :=
  fun k => (bit i (L.out k), (L.labB k i, L.witB k i))

def dN (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) (k : ℕ) : Bool × ℕ × ℕ :=
  if h : k < L.r then ((d ⟨k, h⟩).1, (d ⟨k, h⟩).2.1.val, (d ⟨k, h⟩).2.2.val) else (false, 0, 0)

lemma dN_fin (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) (k : Fin L.r) :
    L.dN d k = ((d k).1, (d k).2.1.val, (d k).2.2.val) := by
  simp [dN, k.2]

def encBit (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) (b : ℕ) : Bool :=
  if b < L.r * L.n then (L.dN d (b / L.n)).2.2.testBit (b % L.n)
  else if b < L.r * L.n + L.r * L.w then
    (L.dN d ((b - L.r * L.n) / L.w)).2.1.testBit ((b - L.r * L.n) % L.w)
  else if b < L.r * L.n + L.r * L.w + L.r then (L.dN d (b - (L.r * L.n + L.r * L.w))).1
  else if b < L.r * L.n + L.r * L.w + L.r + (L.r + 1) then
    decide (b - (L.r * L.n + L.r * L.w + L.r) = ∑ k, ((d k).1).toNat)
  else false

def enc (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) : Basis L.size := ofBits L.size (L.encBit d)

lemma encBit_wit (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) {k q : ℕ} (hk : k < L.r)
    (hq : q < L.n) : L.encBit d (L.wit k q) = (L.dN d k).2.2.testBit q := by
  have h1 := L.blk_le hk L.n
  have hw : L.wit k q = q + k * L.n := by simp only [wit]; omega
  have c1 : L.wit k q < L.r * L.n := by rw [hw]; omega
  have e1 : L.wit k q / L.n = k := by
    rw [hw, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, zero_add]
  have e2 : L.wit k q % L.n = q := by
    rw [hw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  unfold encBit
  rw [if_pos c1, e1, e2]

lemma encBit_lab (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) {k p : ℕ} (hk : k < L.r)
    (hp : p < L.w) : L.encBit d (L.lab k p) = (L.dN d k).2.1.testBit p := by
  have h2 := L.blk_le hk L.w
  have hl : L.lab k p - L.r * L.n = p + k * L.w := by simp only [lab]; omega
  have c1 : ¬ L.lab k p < L.r * L.n := by simp only [lab]; omega
  have c2 : L.lab k p < L.r * L.n + L.r * L.w := by simp only [lab]; omega
  have e1 : (L.lab k p - L.r * L.n) / L.w = k := by
    rw [hl, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, zero_add]
  have e2 : (L.lab k p - L.r * L.n) % L.w = p := by
    rw [hl, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  unfold encBit
  rw [if_neg c1, if_pos c2, e1, e2]

lemma encBit_out (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) {k : ℕ} (hk : k < L.r) :
    L.encBit d (L.out k) = (L.dN d k).1 := by
  have c1 : ¬ L.out k < L.r * L.n := by simp only [out]; omega
  have c2 : ¬ L.out k < L.r * L.n + L.r * L.w := by simp only [out]; omega
  have c3 : L.out k < L.r * L.n + L.r * L.w + L.r := by simp only [out]; omega
  have e : L.out k - (L.r * L.n + L.r * L.w) = k := by simp only [out]; omega
  unfold encBit
  rw [if_neg c1, if_neg c2, if_pos c3, e]

lemma encBit_cnt (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) {p : ℕ} (hp : p ≤ L.r) :
    L.encBit d (L.cnt p) = decide (p = ∑ k, ((d k).1).toNat) := by
  have c1 : ¬ L.cnt p < L.r * L.n := by simp only [cnt]; omega
  have c2 : ¬ L.cnt p < L.r * L.n + L.r * L.w := by simp only [cnt]; omega
  have c3 : ¬ L.cnt p < L.r * L.n + L.r * L.w + L.r := by simp only [cnt]; omega
  have c4 : L.cnt p < L.r * L.n + L.r * L.w + L.r + (L.r + 1) := by simp only [cnt]; omega
  have e : L.cnt p - (L.r * L.n + L.r * L.w + L.r) = p := by simp only [cnt]; omega
  unfold encBit
  rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4, e]

lemma encBit_hi (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) {b : ℕ} (hb : L.res ≤ b) :
    L.encBit d b = false := by
  have c1 : ¬ b < L.r * L.n := by simp only [res] at hb; omega
  have c2 : ¬ b < L.r * L.n + L.r * L.w := by simp only [res] at hb; omega
  have c3 : ¬ b < L.r * L.n + L.r * L.w + L.r := by simp only [res] at hb; omega
  have c4 : ¬ b < L.r * L.n + L.r * L.w + L.r + (L.r + 1) := by simp only [res] at hb; omega
  unfold encBit
  rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]

lemma bit_enc (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) {b : ℕ} (hb : b < L.size) :
    bit (L.enc d) b = L.encBit d b := by
  rw [enc, bit_ofBits]; simp [hb]

lemma count_enc (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) :
    L.count L.r (L.enc d) = ∑ k, ((d k).1).toNat := by
  unfold count
  rw [← Fin.sum_univ_eq_sum_range (fun k => (bit (L.enc d) (L.out k)).toNat) L.r]
  refine sum_congr rfl fun k _ => ?_
  rw [L.bit_enc d (by simp only [out, size, res]; omega), L.encBit_out d k.2, L.dN_fin]

lemma good_enc (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) : L.Good L.r (L.enc d) := by
  refine ⟨?_, ?_, fun k' hk1 hk2 => absurd hk2 (by omega), fun p hp => ?_⟩
  · rw [scrZ_iff]; intro p hp
    rw [L.bit_enc d (by simp only [scr, size]; omega), L.encBit_hi d (by simp only [scr]; omega)]
  · rw [L.bit_enc d (by simp only [size]; omega), L.encBit_hi d le_rfl]
  · rw [L.bit_enc d (by simp only [cnt, size, res]; omega), L.encBit_cnt d hp, L.count_enc]

lemma dec_enc (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) : L.dec (L.enc d) = d := by
  funext k
  have h1 := L.blk_le k.2 L.n
  have h2 := L.blk_le k.2 L.w
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show bit (L.enc d) (L.out k) = (d k).1
    rw [L.bit_enc d (by simp only [out, size, res]; omega), L.encBit_out d k.2, L.dN_fin]
  · apply Fin.ext
    show L.labVal k (L.enc d) = (d k).2.1.val
    unfold labVal
    rw [← sum_testBit (d k).2.1.val L.w (d k).2.1.isLt]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_range.mp hp
    rw [L.bit_enc d (by simp only [lab, size, res]; omega), L.encBit_lab d k.2 hp', L.dN_fin]
  · apply Fin.ext
    show L.witVal k (L.enc d) = (d k).2.2.val
    unfold witVal
    rw [← sum_testBit (d k).2.2.val L.n (d k).2.2.isLt]
    refine sum_congr rfl fun q hq => ?_
    have hq' := mem_range.mp hq
    rw [L.bit_enc d (by simp only [wit, size, res]; omega), L.encBit_wit d k.2 hq', L.dN_fin]

lemma enc_dec (i : Basis L.size) (hi : L.Good L.r i) : L.enc (L.dec i) = i := by
  obtain ⟨h1, h2, -, h4⟩ := hi
  apply ext_bit
  intro b hb
  rw [L.bit_enc _ hb]
  rcases L.pos_cases hb with ⟨k, hk, q, hq, rfl⟩ | ⟨k, hk, p, hp, rfl⟩ | ⟨k, hk, rfl⟩ |
    ⟨p, hp, rfl⟩ | rfl | ⟨p, hp, rfl⟩
  · rw [L.encBit_wit _ hk hq, L.dN_fin _ ⟨k, hk⟩]
    exact L.bit_witB k i hq
  · rw [L.encBit_lab _ hk hp, L.dN_fin _ ⟨k, hk⟩]
    show (L.labVal k i).testBit p = _
    rw [labVal, testBit_sum_bits]
    simp [hp]
  · rw [L.encBit_out _ hk, L.dN_fin _ ⟨k, hk⟩]
    rfl
  · rw [L.encBit_cnt _ hp, h4 p hp]
    congr 1
    unfold count
    rw [← Fin.sum_univ_eq_sum_range (fun k => (bit i (L.out k)).toNat) L.r]
    rfl
  · rw [L.encBit_hi _ le_rfl, h2]
  · rw [L.encBit_hi _ (by simp only [scr]; omega), (L.scrZ_iff i).mp h1 p hp]

/-- Amplitude of an outcome/label/witness tuple. -/
def Amp (w : Blocks L.n L.r) (d : Fin L.r → Bool × (Basis L.w × Basis L.n)) : ℂ :=
  ∑ t : Fin L.r → Basis L.n, (∏ k, L.Kern D (d k).1 (d k).2.1.val (d k).2.2 (t k)) * w t

lemma F_dec (w : Blocks L.n L.r) (i : Basis L.size) : L.F D w L.r i = L.Amp D w (L.dec i) := by
  unfold F Amp
  refine sum_congr rfl fun t _ => ?_
  congr 1
  refine prod_congr rfl fun k _ => ?_
  unfold E
  rw [if_pos k.2]
  rfl

theorem reindex (w : Blocks L.n L.r) (cut : ℚ) :
    (∑ i : Basis L.size,
        if L.Good L.r i ∧ cut ≤ (L.count L.r i : ℚ) then ‖L.F D w L.r i‖ ^ 2 else 0) =
      ∑ d : Fin L.r → Bool × (Basis L.w × Basis L.n),
        if cut ≤ ((∑ k, ((d k).1).toNat : ℕ) : ℚ) then ‖L.Amp D w d‖ ^ 2 else 0 := by
  simp only [ite_and]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' L.dec L.enc
  · intro a _; exact mem_univ _
  · intro d _; exact Finset.mem_filter.mpr ⟨mem_univ _, L.good_enc d⟩
  · intro a ha; exact L.enc_dec a (Finset.mem_filter.mp ha).2
  · intro d _; exact L.dec_enc d
  · intro a ha
    have hG := (Finset.mem_filter.mp ha).2
    have hc : L.count L.r a = ∑ k, ((L.dec a k).1).toNat := by
      unfold count
      rw [← Fin.sum_univ_eq_sum_range (fun k => (bit a (L.out k)).toNat) L.r]
      rfl
    rw [hc, L.F_dec D w a]

end Lay


/-! ### Closed form of `repeatMass` for a trial given by a kernel -/

namespace Trial
variable {n : ℕ} (T : Trial n)

theorem repeatMass_kernel (K : Bool → T.Y → Basis n → ℂ)
    (hK : ∀ x b y, T.run x b y = ∑ u, K b y u * x u) (cut : ℝ) :
    ∀ (r k : ℕ) (x : Blocks n r), T.repeatMass cut r k x =
      ∑ d : Fin r → Bool × T.Y,
        if cut ≤ ((k + ∑ j, ((d j).1).toNat : ℕ) : ℝ) then
          ‖∑ t : Fin r → Basis n, (∏ j, K (d j).1 (d j).2 (t j)) * x t‖ ^ 2 else 0
  | 0, k, x => by
    simp only [Trial.repeatMass, mass, Fintype.sum_unique, Fin.sum_univ_zero, Fin.prod_univ_zero,
      one_mul, add_zero]
  | r + 1, k, x => by
    rw [Trial.repeatMass]
    simp only [repeatMass_kernel K hK cut r]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Bool × T.Y))]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => sum_congr rfl fun d _ => ?_
    have hin : (∑ t : Fin r → Basis n, (∏ j, K (d j).1 (d j).2 (t j)) * T.branch x b y t) =
        ∑ t : Fin (r + 1) → Basis n,
          (∏ j, K ((Fin.consEquiv (fun _ : Fin (r + 1) => Bool × T.Y) ((b, y), d)) j).1
            ((Fin.consEquiv (fun _ : Fin (r + 1) => Bool × T.Y) ((b, y), d)) j).2 (t j)) * x t := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Basis n)), Fintype.sum_prod_type,
        Finset.sum_comm]
      refine sum_congr rfl fun t _ => ?_
      simp only [Trial.branch, hK, Finset.mul_sum, Fin.consEquiv_apply, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      refine sum_congr rfl fun u _ => ?_
      have hx : x ((Fin.consEquiv fun _ : Fin (r + 1) => Basis n) (u, t)) = x (Fin.cons u t) := rfl
      rw [hx]
      ring
    have hcnt : k + b.toNat + ∑ j, ((d j).1).toNat =
        k + ∑ j, (((Fin.consEquiv (fun _ : Fin (r + 1) => Bool × T.Y) ((b, y), d)) j).1).toNat := by
      simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hin, hcnt]

end Trial


/-! ### Pauli entries and the trial kernel -/

lemma sigma_entry (k : Fin 4) (x y : Bool) :
    σ k (if x then 1 else 0) (if y then 1 else 0) =
      cpPhase k x * (if y = (x ^^ cpFlips k) then 1 else 0) := by
  fin_cases k <;> cases x <;> cases y <;> simp [σ, cpPhase, cpFlips]

lemma pauli_entry (n : ℕ) (wd : Word) (v u : Basis n) :
    pauli n wd v u = (∏ q ∈ range n, cpPhase (wd q) (bit v q)) *
      (if xorIdx (fun q => cpFlips (wd q)) v = u then 1 else 0) := by
  have h1 : ∀ b : Fin n, σ (wd b) (bits v b) (bits u b) =
      cpPhase (wd b) (bit v b) * (if bit u b = (bit v b ^^ cpFlips (wd b)) then 1 else 0) :=
    fun b => sigma_entry (wd b) (bit v b) (bit u b)
  show (∏ b : Fin n, σ (wd b) (bits v b) (bits u b)) = _
  rw [Finset.prod_congr rfl (fun b _ => h1 b), Finset.prod_mul_distrib,
    Fin.prod_univ_eq_prod_range (fun q => cpPhase (wd q) (bit v q)) n]
  congr 1
  by_cases hx : xorIdx (fun q => cpFlips (wd q)) v = u
  · rw [if_pos hx]
    apply Finset.prod_eq_one
    intro b _
    rw [if_pos]
    rw [← hx, bit_xorIdx_lt _ _ b.2]
  · rw [if_neg hx]
    have hex : ∃ b : Fin n, bit u b ≠ (bit v b ^^ cpFlips (wd b)) := by
      by_contra hne
      apply hx
      apply ext_bit
      intro b hb
      rw [bit_xorIdx_lt _ _ hb]
      by_contra hb'
      exact hne ⟨⟨b, hb⟩, fun h => hb' h.symm⟩
    obtain ⟨b, hb⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)

lemma pauli_mulVec (n : ℕ) (wd : Word) (x : State n) (v : Basis n) :
    (pauli n wd *ᵥ x) v =
      (∏ q ∈ range n, cpPhase (wd q) (bit v q)) * x (xorIdx (fun q => cpFlips (wd q)) v) := by
  show ∑ u, pauli n wd v u * x u = _
  simp only [pauli_entry, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

lemma sqrt_two_pow (w : ℕ) : Real.sqrt (2 ^ w) = Real.sqrt 2 ^ w := by
  rw [show (2 : ℝ) ^ w = (Real.sqrt 2 ^ w) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)

namespace Lay
variable (L : Lay) (D : Table)

lemma Kern_sum (b : Bool) (ℓ : ℕ) (v : Basis L.n) (x : State L.n) :
    ∑ u, L.Kern D b ℓ v u * x u =
      (x v - (polarity b : ℂ) * sgn D ℓ * L.wordPhase D ℓ v * x (xorIdx (wordFlip D ℓ) v)) /
        (((Real.sqrt 2 : ℝ) : ℂ) ^ L.w * 2) := by
  have h : ∀ u, L.Kern D b ℓ v u * x u =
      ((if v = u then x u else 0) - (polarity b : ℂ) * sgn D ℓ * L.wordPhase D ℓ v *
        (if xorIdx (wordFlip D ℓ) v = u then x u else 0)) / (((Real.sqrt 2 : ℝ) : ℂ) ^ L.w * 2) := by
    intro u
    unfold Kern
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun u _ => h u, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]

end Lay

lemma labelSign_sgn (a : ℕ) (I : Instance) (ℓ : ℕ) :
    ((labelSign a I ℓ : ℝ) : ℂ) = Lay.sgn (table a I) ℓ := by
  have h : (table a I).neg ℓ = decide (labelSign a I ℓ < 0) := rfl
  have hs : labelSign a I ℓ = 1 ∨ labelSign a I ℓ = -1 := by
    unfold labelSign polarity
    split_ifs <;> simp
  rw [Lay.sgn, h]
  rcases hs with hs | hs <;> rw [hs] <;> norm_num

lemma Lay.Kern_proj (L : Lay) (D : Table) (b : Bool) (ℓ : ℕ) (s : ℝ) (wd : Word)
    (hs : ((s : ℝ) : ℂ) = Lay.sgn D ℓ) (hwd : ∀ q, D.word ℓ q = wd q) (v : Basis L.n)
    (x : State L.n) :
    ((Real.sqrt (2 ^ L.w) : ℝ) : ℂ)⁻¹ * proj s (pauli L.n wd) b x v =
      ∑ u, L.Kern D b ℓ v u * x u := by
  rw [L.Kern_sum D]
  unfold proj
  rw [pauli_mulVec, sqrt_two_pow, Complex.ofReal_mul, hs, Complex.ofReal_pow]
  have hP : (∏ q ∈ range L.n, cpPhase (wd q) (bit v q)) = L.wordPhase D ℓ v := by
    unfold Lay.wordPhase
    simp only [hwd]
  have hF : xorIdx (fun q => cpFlips (wd q)) v = xorIdx (Lay.wordFlip D ℓ) v := by
    unfold Lay.wordFlip
    simp only [hwd]
  rw [hP, hF]
  ring

theorem trial_kernel (a : ℕ) (δ : ℚ) (I : Instance) (x : State I.qubits) (b : Bool)
    (y : Label a I × Basis I.qubits) :
    (trial a I).run x b y = ∑ u, (layout a δ I).Kern (table a I) b y.1.val y.2 u * x u :=
  Lay.Kern_proj (layout a δ I) (table a I) b y.1.val (labelSign a I y.1.val) (labelWord I y.1.val)
    (labelSign_sgn a I y.1.val) (fun _ => rfl) y.2 x

/-! ### Assembly -/

theorem verifier_accept_main (a : ℕ) (δ : ℚ) (I : Instance) (hv : I.Valid 5)
    (w : Blocks I.qubits (reps a δ I)) :
    accept (verifier a δ I) (embed _ _ _ w) =
      (trial a I).repeatMass ((threshold I : ℝ) * reps a δ I) (reps a δ I) 0 w := by
  have hw : 0 < (layout a δ I).w := by
    show 0 < labelBits a I
    unfold labelBits
    omega
  have h1 := (layout a δ I).accept_eq (table a I) w hw (cutQ a δ I)
  have h2 := h1.trans ((layout a δ I).reindex (table a I) w (cutQ a δ I))
  have h3 := (trial a I).repeatMass_kernel
    (fun (b : Bool) (y : Label a I × Basis I.qubits) (u : Basis I.qubits) =>
      (layout a δ I).Kern (table a I) b y.1.val y.2 u)
    (fun x b y => trial_kernel a δ I x b y) ((threshold I : ℝ) * reps a δ I) (reps a δ I) 0 w
  rw [h3]
  refine h2.trans (Fintype.sum_congr _ _ fun d => ?_)
  have hc : (cutQ a δ I ≤ ((∑ k, ((d k).1).toNat : ℕ) : ℚ)) ↔
      ((threshold I : ℝ) * (reps a δ I : ℝ) ≤ ((0 + ∑ k, ((d k).1).toNat : ℕ) : ℝ)) := by
    rw [zero_add, cutQ, ← Rat.cast_le (K := ℝ)]
    push_cast
    exact Iff.rfl
  exact if_congr hc rfl rfl



/-- (b3) The circuit runs the repeated trial and compares the count with the cut. -/
theorem verifier_accept (a : ℕ) (δ : ℚ) (I : Instance) (hv : I.Valid 5)
    (w : Blocks I.qubits (reps a δ I)) :
    accept (verifier a δ I) (embed _ _ _ w) =
      (trial a I).repeatMass ((threshold I : ℝ) * reps a δ I) (reps a δ I) 0 w := by
  exact verifier_accept_main a δ I hv w

lemma compiler_terms_le (I : Instance) : I.terms.length ≤ I.encode.length := by
  have h (ts : List LocalTerm) : ts.length ≤ (ts.flatMap LocalTerm.encode).length := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht : 0 < t.encode.length := by
        simp only [LocalTerm.encode, encodeList, encodeNat, List.length_append,
          List.length_singleton]
        omega
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  have := h I.terms
  simp only [Instance.encode, encodeList, List.length_append]
  omega

lemma compiler_pow_size (n : ℕ) (hn : 0 < n) : 2 ^ n.size ≤ 2 * n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.size_pos.mpr hn))
  rw [hk, pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  exact Nat.lt_size.mp (by omega)

lemma compiler_slots_le (I : Instance) (hv : I.Valid 5) :
    slots I ≤ 2048 * (I.encode.length + 1) := by
  unfold slots
  rw [pow_add]
  have := compiler_pow_size _ hv.1
  have := compiler_terms_le I
  omega

lemma compiler_labels_le (a : ℕ) (I : Instance) (hv : I.Valid 5) :
    2 ^ labelBits a I ≤ 67108864 * (I.encode.length + 1) ^ (a + 2) := by
  have hs := compiler_slots_le I hv
  have hp := slots_pos I
  have hi := invGap_pos a I
  change 2 ^ (I.terms.length.size + 10 + roundBits a I) ≤ _
  rw [pow_add]
  change slots I * 2 ^ (8 * slots I * invGap a I).size ≤ _
  calc
    _ ≤ slots I * (2 * (8 * slots I * invGap a I)) :=
      Nat.mul_le_mul_left _ (compiler_pow_size _ (by positivity))
    _ ≤ (2048 * (I.encode.length + 1)) *
        (2 * (8 * (2048 * (I.encode.length + 1)) * invGap a I)) := by gcongr
    _ = _ := by unfold invGap; rw [pow_add]; ring

lemma compiler_reps_le (a : ℕ) (δ : ℚ) (I : Instance) (hv : I.Valid 5) :
    reps a δ I ≤ 16 * (16 + δ.den) * 2048 ^ 2 * (I.encode.length + 1) ^ ((1 + a) * 2) := by
  have hs := compiler_slots_le I hv
  unfold reps invGap
  calc
    _ ≤ 16 * (16 + δ.den) * (2048 * (I.encode.length + 1) *
        (I.encode.length + 1) ^ a) ^ 2 := by gcongr
    _ = _ := by rw [pow_mul, pow_add, pow_one]; ring

section CompilerProof
open OMA.TMArith
abbrev ValidInput := {I : Instance // I.Valid 5}
def inputBits (x : ValidInput) := x.val.encode

lemma trackTerms : Tracks inputBits (fun x => x.val.terms.length) := by
  refine ⟨_, PolyFn.fst.comp PolyFn.skipUnary.parseNat, fun x => ?_⟩
  simp only [inputBits, Instance.encode, encodeList, List.append_assoc,
    List.singleton_append, List.cons_append, List.nil_append, skipUnary_spec, parseNat_encodeNat]

lemma trackQubits : Tracks inputBits (fun x => x.val.qubits) := by
  refine ⟨_, PolyFn.id.length.sub (PolyFn.skipUnary.length.add (PolyFn.numeral 1)), fun x => ?_⟩
  simp only [inputBits, Instance.encode, List.append_assoc, List.singleton_append, List.cons_append,
    skipUnary_spec, List.length_append, List.length_replicate, List.length_cons]
  omega

lemma trackSlots : Tracks inputBits (fun x => slots x.val) := by
  obtain ⟨p,h,e⟩ := trackTerms
  refine ⟨_, h.twoSize.mul (PolyFn.numeral (2^10)), fun x => ?_⟩
  simp only [e, slots, pow_add]

lemma trackGap (a : ℕ) : Tracks inputBits (fun x => invGap a x.val) := by
  induction a with
  | zero => exact ⟨_, PolyFn.numeral 1, fun x => by simp [invGap]⟩
  | succ a ih =>
    obtain ⟨p,h,e⟩ := ih
    refine ⟨_, h.mul (PolyFn.id.length.add (PolyFn.numeral 1)), fun x => ?_⟩
    rw [e]
    simp only [invGap, pow_succ, inputBits]

lemma trackReps (a : ℕ) (δ : ℚ) : Tracks inputBits (fun x => reps a δ x.val) := by
  obtain ⟨p,h,e⟩ := trackSlots
  obtain ⟨q,k,d⟩ := trackGap a
  refine ⟨_, (PolyFn.numeral (16 * (16 + δ.den))).mul ((h.mul k).mul (h.mul k)), fun x => ?_⟩
  simp only [e,d,reps,pow_two]

lemma trackLabels (a : ℕ) : Tracks inputBits (fun x => 2 ^ labelBits a x.val) := by
  obtain ⟨p,h,e⟩ := trackSlots
  obtain ⟨q,k,d⟩ := trackGap a
  refine ⟨_, h.mul (((PolyFn.numeral 8).mul h).mul k).twoSize, fun x => ?_⟩
  simp only [e,d,labelBits,pow_add,slots,roundBits]

lemma labelClock (a : ℕ) :
    Tracks inputBits (fun x => List.replicate (2 ^ labelBits a x.val) true) :=
  (trackLabels a).unary ⟨67108864,a+2,fun x => compiler_labels_le a x.val x.property⟩

lemma repClock (a : ℕ) (δ : ℚ) :
    Tracks inputBits (fun x => List.replicate (reps a δ x.val) true) :=
  (trackReps a δ).unary ⟨_,(1+a)*2,fun x => compiler_reps_le a δ x.val x.property⟩


section GateCompiler
variable {X A : Type} [Dat A] {src : X → A}

def Emits (src : X → A) (gs : X → List Gate) : Prop :=
  ∀ count : Bool, Tracks src (fun x =>
    (gs x).flatMap (fun g => if count then [true] else g.encode))

namespace Emits

theorem append {f g : X → List Gate} (hf : Emits src f) (hg : Emits src g) :
    Emits src (fun x => f x ++ g x) := by
  intro count
  simp only [List.flatMap_append]
  exact (hf count).append (hg count)

theorem empty : Emits src (fun _ => []) :=
  fun _ => ⟨_,PolyFn.nil,fun _ => rfl⟩

theorem had {q : X → ℕ} (hq : Tracks src q) : Emits src (fun x => [.h (q x)]) := by
  obtain ⟨p,h,e⟩ := hq
  intro count
  cases count with
  | true => exact ⟨_,PolyFn.str [true],fun _ => rfl⟩
  | false => exact ⟨_,(PolyFn.str [false,false]).append h.encodeNat,
      fun x => by simp [Gate.encode,e]⟩

theorem phase {q : X → ℕ} (hq : Tracks src q) : Emits src (fun x => [.t (q x)]) := by
  obtain ⟨p,h,e⟩ := hq
  intro count
  cases count with
  | true => exact ⟨_,PolyFn.str [true],fun _ => rfl⟩
  | false => exact ⟨_,(PolyFn.str [false,true]).append h.encodeNat,
      fun x => by simp [Gate.encode,e]⟩

theorem cx {q r : X → ℕ} (hq : Tracks src q) (hr : Tracks src r) :
    Emits src (fun x => [.cnot (q x) (r x)]) := by
  obtain ⟨p,h,e⟩ := hq
  obtain ⟨z,k,d⟩ := hr
  intro count
  cases count with
  | true => exact ⟨_,PolyFn.str [true],fun _ => rfl⟩
  | false => exact ⟨_,((PolyFn.str [true,false]).append h.encodeNat).append k.encodeNat,
      fun x => by simp [Gate.encode,e,d]⟩

theorem phases (n : ℕ) {q : X → ℕ} (hq : Tracks src q) :
    Emits src (fun x => List.replicate n (.t (q x))) := by
  induction n with
  | zero => exact empty
  | succ n ih => exact (phase hq).append ih

theorem ccx {a b c : X → ℕ} (ha : Tracks src a) (hb : Tracks src b) (hc : Tracks src c) :
    Emits src (fun x => gCCX (a x) (b x) (c x)) := by
  have h₁ := (phase ha).append ((phase hb).append ((phase hc).append (cx ha hb)))
  have h₂ := (cx hb hc).append ((phase hc).append ((cx ha hb).append (cx hb hc)))
  have h₃ := (cx ha hc).append (cx hb hc)
  have hz := ((((((h₁.append (phases 7 hb)).append h₂).append (phases 7 hc)).append
    h₃).append (phases 7 hc)).append (cx hb hc))
  exact ((had hc).append hz).append (had hc)

theorem range {n : X → ℕ} {f : X → ℕ → List Gate}
    (hn : Tracks src (fun x => List.replicate (n x) true))
    (hf : Emits (fun p : X × ℕ => (src p.1,p.2)) (fun p => f p.1 p.2)) :
    Emits src (fun x => (List.range (n x)).flatMap (f x)) := by
  intro count
  simp only [List.flatMap_assoc]
  simpa only [List.length_replicate] using hn.flatRange
    (f := fun x i => (f x i).flatMap fun g => if count then [true] else g.encode) (hf count)

end Emits
end GateCompiler

theorem compileFromParts (v : Instance → Circuit)
    (hQ : Tracks inputBits (fun x => List.replicate (v x.val).qubits true))
    (hO : Tracks inputBits (fun x => (v x.val).outputBits))
    (hG : Emits inputBits (fun x => (v x.val).gates)) :
    Compiles v := by
  have hN : Tracks inputBits (fun x => (v x.val).gates.length) := by
    have h := (hG true).map PolyFn.id.length
    have e (l : List Gate) : (l.flatMap (fun _ => [true])).length = l.length := by
      induction l <;> simp_all
    simpa only [if_true,e] using h
  have hF : Tracks inputBits (fun x => [false]) :=
    ⟨_,PolyFn.str [false],fun _ => rfl⟩
  have hV : Tracks inputBits (fun x => (v x.val).encode) :=
    ((hQ.append hF).append (hO.map PolyFn.id.encodeNat)).append
      ((hN.map PolyFn.id.encodeNat).append (hG false))
  obtain ⟨p,hp,e⟩ := hV
  exact polyComputes_of_polyFn (P := fun I : Instance => I.Valid 5)
    (f := Instance.encode) (g := fun I => (v I).encode) hp (fun I h => e ⟨I,h⟩)

section Clocks
variable {X A : Type} [Dat A] {src : X → A}
def Clocked (src : X → A) (n : X → ℕ) := Tracks src (fun x => List.replicate (n x) true)
namespace Clocked
variable {m n : X → ℕ}

theorem num (h : Clocked src n) : Tracks src n := by
  simpa only [List.length_replicate] using
    (show Tracks src (fun x => List.replicate (n x) true) from h).map PolyFn.id.length

theorem const (n : ℕ) : Clocked src (fun _ => n) :=
  ⟨_,PolyFn.str (List.replicate n true),fun _ => rfl⟩

theorem add (h : Clocked src m) (k : Clocked src n) :
    Clocked src (fun x => m x + n x) := by
  unfold Clocked at *
  simpa only [List.replicate_add] using h.append k

theorem mul (h : Clocked src m) (k : Clocked src n) :
    Clocked src (fun x => m x * n x) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,d⟩ := k
  exact ⟨_,hp.clockMul hq,fun x => by simp only [e,d,List.length_replicate]⟩

theorem lift (h : Clocked src n) :
    Clocked (fun p : X × ℕ => (src p.1,p.2)) (fun p => n p.1) := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨_,hp.comp .fst,fun x => e x.1⟩

end Clocked
end Clocks

lemma widthClock (a : ℕ) : Clocked inputBits (fun x => labelBits a x.val) := by
  obtain ⟨p,h,e⟩ := trackLabels a
  have hw := h.bits.length.sub (PolyFn.numeral 1)
  have ht : Tracks inputBits (fun x => labelBits a x.val) :=
    ⟨_,hw,fun x => by simp only [e,Nat.size_eq_bits_len,Nat.size_pow,Nat.add_sub_cancel]⟩
  exact ht.unary ⟨67108864,a+2,fun x =>
    Nat.lt_two_pow_self.le.trans (compiler_labels_le a x.val x.property)⟩

lemma qubitClock : Clocked inputBits (fun x => x.val.qubits) := by
  refine trackQubits.unary ⟨1,1,fun x => ?_⟩
  simp only [inputBits, Instance.encode, List.length_append, List.length_replicate,
    pow_one, one_mul]
  omega

lemma layoutCompile (a : ℕ) (δ : ℚ) (D : Instance → Table) (cut : Instance → ℚ)
    (hg : Emits inputBits (fun x => (layout a δ x.val).gates (D x.val) (cut x.val))) :
    Compiles (fun I => (layout a δ I).circuit (D I) (cut I)) := by
  have r : Clocked inputBits (fun x => reps a δ x.val) := repClock a δ
  have w := widthClock a
  have o := r.mul qubitClock
  have res := ((o.add (r.mul w)).add r).add (r.add (.const 1))
  exact compileFromParts _ ((res.add (.const 1)).add w) o.num hg


section GateRules
variable {X A : Type} [Dat A] {src : X → A} {m n : X → ℕ}
abbrev nextSrc (src : X → A) (p : X × ℕ) := (src p.1,p.2)
lemma liftT {B : Type} [Dat B] {f : X → B} (h : Tracks src f) :
    Tracks (nextSrc src) (fun p => f p.1) := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨_,hp.comp .fst,fun x => e x.1⟩
lemma ixT : Tracks (nextSrc src) Prod.snd := ⟨_,.snd,fun _ => rfl⟩
lemma numT (k : ℕ) : Tracks src (fun _ => k) := ⟨_,.numeral k,fun _ => rfl⟩
lemma addT (h : Tracks src m) (k : Tracks src n) : Tracks src (fun x => m x + n x) :=
  (h.pair k).map (PolyFn.fst.add .snd)
lemma subT (h : Tracks src m) (k : Tracks src n) : Tracks src (fun x => m x - n x) :=
  (h.pair k).map (PolyFn.fst.sub .snd)
lemma mulT (h : Tracks src m) (k : Tracks src n) : Tracks src (fun x => m x * n x) :=
  (h.pair k).map (PolyFn.fst.mul .snd)

lemma Emits.branch {p : X → Bool} {f g : X → List Gate}
    (hp : Tracks src p) (hf : Emits src f) (hg : Emits src g) :
    Emits src (fun x => if p x then f x else g x) := by
  intro c
  obtain ⟨a,ha,e⟩ := hp
  obtain ⟨b,hb,d⟩ := hf c
  obtain ⟨z,hz,t⟩ := hg c
  exact ⟨_,ha.ite hb hz,fun x => by simp only [e,d,t]; split <;> rfl⟩

lemma Emits.xgate (h : Tracks src m) : Emits src (fun x => gX (m x)) :=
  (had h).append ((phases 4 h).append (had h))

lemma Emits.revRange {f : X → ℕ → List Gate} (hn : Clocked src n)
    (hf : Emits (nextSrc src) (fun p => f p.1 p.2)) :
    Emits src (fun x => (List.range (n x)).reverse.flatMap (f x)) := by
  have ht := subT (subT (liftT hn.num) (numT 1)) ixT
  obtain ⟨p,hp,e⟩ := ht
  have he : Emits (nextSrc src) (fun z => f z.1 (n z.1 - 1 - z.2)) := by
    intro c
    obtain ⟨q,hq,d⟩ := hf c
    refine ⟨_,hq.comp (PolyFn.fst.pair hp),fun z => ?_⟩
    rw [e]
    exact d (z.1,n z.1 - 1 - z.2)
  have er (k : ℕ) : (List.range k).reverse = (List.range k).map (k - 1 - ·) := by
    conv => lhs; rw [List.range_eq_range', List.reverse_range', Nat.zero_add]
  simp only [er,List.flatMap_map,Function.comp_def]
  exact Emits.range (f := fun x i => f x (n x - 1 - i)) hn he

lemma TracksBit (hm : Tracks src m) (hn : Tracks src n) :
    Tracks src (fun x => (m x).testBit (n x)) := by
  obtain ⟨p,hp,e⟩ := hm
  obtain ⟨q,hq,d⟩ := hn
  have hs := hp.bits.flatRange (f := fun z =>
    if decide (z.2 < q z.1) then [true] else [])
    ((PolyFn.snd.lt (hq.comp .fst)).ite (.str [true]) .nil)
  have h := PolyFn.foldl (f := fun _ (z : A × ℕ) => z.2.div2)
    hs hp (fun _ => PolyFn.snd.div2) (.const 0) (fun _ _ s => by simpa using size_div2_le s)
  have he (s : ℕ) (l : List Bool) :
      (l.foldl (fun t _ => Nat.div2 t) s).bodd = s.testBit l.length := by
    induction l generalizing s with
    | nil => rfl
    | cons b l ih => rw [List.foldl_cons, ih, List.length_cons, Nat.testBit_succ]; rfl
  refine ⟨_,h.bodd,fun x => ?_⟩
  simp only [he,e,d,decide_eq_true_eq,Nat.size_eq_bits_len]
  have key (k : ℕ) : ((List.range k).flatMap fun i =>
      if i < n x then [true] else []).length = min k (n x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih,List.flatMap_singleton]
      split <;> simp only [List.length_nil,List.length_singleton] <;> omega
  rw [key]
  by_cases hh : n x ≤ (m x).size
  · rw [min_eq_right hh]
  · rw [min_eq_left (by omega), Nat.testBit_lt_two_pow (Nat.lt_size_self _),
      Nat.testBit_lt_two_pow (Nat.size_le.mp (by omega))]

end GateRules

section Generate
variable {X A : Type} [Dat A] {src : X → A} {L : X → Lay}
structure LayoutReady (src : X → A) (L : X → Lay) : Prop where
  n : Clocked src (fun x => (L x).n)
  r : Clocked src (fun x => (L x).r)
  w : Clocked src (fun x => (L x).w)
  labels : Clocked src (fun x => 2 ^ (L x).w)

namespace LayoutReady
variable (h : LayoutReady src L)
include h

lemma lift : LayoutReady (nextSrc src) (fun p => L p.1) :=
  ⟨h.n.lift,h.r.lift,h.w.lift,h.labels.lift⟩
lemma base : Tracks src (fun x => (L x).r * (L x).n + (L x).r * (L x).w) :=
  addT (mulT h.r.num h.n.num) (mulT h.r.num h.w.num)
lemma res : Tracks src (fun x => (L x).res) :=
  addT (addT h.base h.r.num) (addT h.r.num (numT 1))
lemma out {k : X → ℕ} (hk : Tracks src k) : Tracks src (fun x => (L x).out (k x)) :=
  addT h.base hk
lemma cnt {p : X → ℕ} (hp : Tracks src p) : Tracks src (fun x => (L x).cnt (p x)) :=
  addT (addT h.base h.r.num) hp
lemma scr {p : X → ℕ} (hp : Tracks src p) : Tracks src (fun x => (L x).scr (p x)) :=
  addT (addT h.res (numT 1)) hp
lemma lab {k p : X → ℕ} (hk : Tracks src k) (hp : Tracks src p) :
    Tracks src (fun x => (L x).lab (k x) (p x)) :=
  addT (addT (mulT h.r.num h.n.num) (mulT hk h.w.num)) hp

lemma chainStep {k : X → ℕ} (hk : Tracks src k) :
    Emits (nextSrc src) (fun z => (L z.1).chainStep (k z.1) z.2) := by
  have h₀ := Emits.ccx (h.lift.out (liftT hk)) (h.lift.lab (liftT hk) (numT 0))
    (h.lift.scr (numT 0))
  have h₁ := Emits.ccx (h.lift.scr (subT ixT (numT 1))) (h.lift.lab (liftT hk) ixT)
    (h.lift.scr ixT)
  simpa only [Lay.chainStep,decide_eq_true_eq] using
    Emits.branch (ixT.map PolyFn.id.isZero) h₀ h₁

lemma flips {k l : X → ℕ} (hk : Tracks src k) (hl : Tracks src l) :
    Emits src (fun x => (L x).flips (k x) (l x)) :=
  Emits.range (f := fun x i => if (l x).testBit i then [] else gX ((L x).lab (k x) i))
    h.w (Emits.branch (TracksBit (liftT hl) ixT) .empty
      (Emits.xgate (h.lift.lab (liftT hk) ixT)))

lemma increment {k : X → ℕ} (hk : Tracks src k) :
    Emits src (fun x => (L x).increment (k x)) := by
  have hx := h.lift.cnt (addT ixT (numT 1))
  have hy := h.lift.cnt ixT
  have e := Emits.cx hy hx
  exact Emits.revRange (f := fun x i => gCSwap ((L x).out (k x))
    ((L x).cnt (i+1)) ((L x).cnt i)) h.r
    ((e.append (Emits.ccx (h.lift.out (liftT hk)) hx hy)).append e)

lemma gadget {D : X → Table} {k l : X → ℕ} (hk : Tracks src k) (hl : Tracks src l)
    (hn : Tracks src (fun x => (D x).neg (l x)))
    (hw : ∀ j : Fin 4, Tracks (nextSrc src)
      (fun z => decide ((D z.1).word (l z.1) z.2 = j))) :
    Emits src (fun x => (L x).gadget (D x) (k x) (l x)) := by
  have hc := h.scr (subT h.w.num (numT 1))
  have ht := addT (mulT (liftT hk) h.n.lift.num) ixT
  have hx := Emits.cx (liftT hc) ht
  have hy := ((Emits.phases 6 ht).append hx).append (Emits.phases 2 ht)
  have hz := ((Emits.had ht).append hx).append (Emits.had ht)
  have hb : Emits (nextSrc src) (fun z => gCP ((L z.1).scr ((L z.1).w - 1))
      ((L z.1).wit (k z.1) z.2) ((D z.1).word (l z.1) z.2)) := by
    simpa only [gCP,gCY,gCZ,gSdg,gS,Lay.wit,decide_eq_true_eq,List.cons_append,List.nil_append] using
      Emits.branch (hw 1) hx (Emits.branch (hw 2) hy (Emits.branch (hw 3) hz .empty))
  have body : Emits src (fun x => (L x).body (D x) (k x) (l x)) :=
    (Emits.range (f := fun x i => gCP ((L x).scr ((L x).w - 1))
      ((L x).wit (k x) i) ((D x).word (l x) i)) h.n hb).append
      (Emits.branch hn (Emits.phases 4 hc) .empty)
  have f := h.flips hk hl
  have ch := Emits.range (f := fun x => (L x).chainStep (k x)) h.w (h.chainStep hk)
  have un := Emits.revRange (f := fun x => (L x).chainStep (k x)) h.w (h.chainStep hk)
  exact (((f.append ch).append body).append un).append f

end LayoutReady
end Generate

set_option maxHeartbeats 1200000 in
theorem compileWithTable (a : ℕ) (δ : ℚ) (D : Instance → Table) (cut : Instance → ℚ)
    (hn : Tracks (nextSrc inputBits) (fun z => (D z.1.val).neg z.2))
    (hw : ∀ j : Fin 4, Tracks (nextSrc (nextSrc inputBits))
      (fun z => decide ((D z.1.1.val).word z.1.2 z.2 = j)))
    (hc : Tracks (nextSrc inputBits) (fun z => decide (cut z.1.val ≤ (z.2 : ℚ)))) :
    Compiles (fun I => (layout a δ I).circuit (D I) (cut I)) := by
  let L := fun x : ValidInput => layout a δ x.val
  have h : LayoutReady inputBits L := ⟨qubitClock,repClock a δ,widthClock a,labelClock a⟩
  apply layoutCompile
  have hneg : Tracks (nextSrc (nextSrc inputBits)) (fun z => (D z.1.1.val).neg z.2) := by
    obtain ⟨p,hp,e⟩ := hn
    exact ⟨_,hp.comp ((PolyFn.fst.comp .fst).pair .snd), fun z => e (z.1.1,z.2)⟩
  have hword (j : Fin 4) : Tracks (nextSrc (nextSrc (nextSrc inputBits)))
      (fun z => decide ((D z.1.1.1.val).word z.1.2 z.2 = j)) := by
    obtain ⟨p,hp,e⟩ := hw j
    exact ⟨_,hp.comp ((((PolyFn.fst.comp .fst).pair .snd).comp .fst).pair .snd),
      fun z => e ((z.1.1.1,z.1.2),z.2)⟩
  have hg := h.lift.lift.gadget (D := fun z => D z.1.1.val) (liftT ixT) ixT hneg hword
  have gadgets := Emits.range (f := fun (z : ValidInput × ℕ) i => (L z.1).gadget (D z.1.val) z.2 i)
    h.labels.lift hg
  have hh : Emits (nextSrc inputBits) (fun z =>
      (List.range (L z.1).w).map (fun i => Gate.h ((L z.1).lab z.2 i))) := by
    have he := Emits.range (f := fun (z : ValidInput × ℕ) i => [Gate.h ((L z.1).lab z.2 i)])
      h.w.lift (Emits.had (h.lift.lift.lab (liftT ixT) ixT))
    have e (l : List ℕ) (f : ℕ → Gate) : (l.flatMap fun i => [f i]) = l.map f := by
      induction l <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append]
    simpa only [e] using he
  have ho := Emits.had (h.lift.out ixT)
  have blocks := Emits.range (f := fun x i => (L x).block (D x.val) i) h.r
    ((((hh.append ho).append gadgets).append ho).append (h.lift.increment ixT))
  have finals : Emits inputBits (fun x => (L x).finals (cut x.val)) := by
    have he := Emits.range (f := fun x i => if decide (cut x.val ≤ (i : ℚ)) then
        [Gate.cnot ((L x).cnt i) (L x).res] else [])
      (h.r.add (.const 1)) (Emits.branch hc (Emits.cx (h.lift.cnt ixT) h.lift.res) .empty)
    have e (x : ValidInput) (l : List ℕ) :
        (l.flatMap fun (i : ℕ) => if decide (cut x.val ≤ (i : ℚ)) then
          [Gate.cnot ((L x).cnt i) (L x).res] else []) =
        (l.filter fun (i : ℕ) => decide (cut x.val ≤ (i : ℚ))).map
          (fun (i : ℕ) => Gate.cnot ((L x).cnt i) (L x).res) := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.flatMap_cons,ih,List.filter_cons]; split <;> simp
    simpa only [e,Lay.finals] using he
  have s := Emits.cx (numT 0) h.res
  exact (((Emits.xgate (h.cnt (numT 0))).append blocks).append finals).append
    (s.append ((Emits.cx h.res (numT 0)).append s))

section Decode
variable {X A B : Type} [Dat A] [Dat B] {src : X → A}

lemma trackRestrict {f : X → B} (h : Tracks src f) (P : X → Prop) :
    Tracks (fun x : Subtype P => src x.val) (fun x => f x.val) := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨_,hp,fun x => e x.val⟩

lemma trackSplit {f : X → B} {P : X → Prop} [DecidablePred P]
    (h : Tracks src (fun x => decide (P x)))
    (ht : Tracks (fun x : Subtype P => src x.val) (fun x => f x.val))
    (hf : Tracks (fun x : {x // ¬P x} => src x.val) (fun x => f x.val)) :
    Tracks src f := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,d⟩ := ht
  obtain ⟨r,hr,u⟩ := hf
  refine ⟨_,hp.ite hq hr,fun x => ?_⟩
  simp only [e,decide_eq_true_eq]
  split
  next hx => exact d ⟨x,hx⟩
  next hx => exact u ⟨x,hx⟩

lemma trackFinite {f : X → B} {k : X → ℕ} (hk : Tracks src k)
    (n : ℕ) (hn : ∀ x, k x ≤ n)
    (h : ∀ i, i ≤ n → Tracks (fun x : {x // k x = i} => src x.val) (fun x => f x.val)) :
    Tracks src f := by
  induction n generalizing X with
  | zero =>
    obtain ⟨p,hp,e⟩ := h 0 le_rfl
    exact ⟨_,hp,fun x => e ⟨x,Nat.eq_zero_of_le_zero (hn x)⟩⟩
  | succ n ih =>
    have he : Tracks src (fun x => decide (k x = n+1)) := by
      have h' := hk.map ((PolyFn.numeral (n+1)).le PolyFn.id)
      have eq : (fun x => decide (k x = n+1)) = (fun x => decide (n+1 ≤ k x)) := by
        funext x; apply decide_eq_decide.mpr; have := hn x; omega
      rw [eq]; exact h'
    apply trackSplit he (h _ le_rfl)
    refine ih (trackRestrict hk _) (fun x => ?_) (fun i hi => ?_)
    · have := hn x.val
      have := x.property
      omega
    · obtain ⟨p,hp,e⟩ := h i (by omega)
      exact ⟨_,hp,fun x => e ⟨x.val.val,x.property⟩⟩

lemma readNat {n : X → ℕ} {r : X → List Bool}
    (h : Tracks src (fun x => encodeNat (n x) ++ r x)) :
    Tracks src n ∧ Tracks src r := by
  have t := h.map PolyFn.id.parseNat
  simp only [parseNat_encodeNat] at t
  exact ⟨t.map .fst,t.map .snd⟩

lemma readRat {n : X → ℚ} {r : X → List Bool}
    (h : Tracks src (fun x => encodeRat (n x) ++ r x)) :
    Tracks src (fun x => ratPair (n x)) ∧ Tracks src r := by
  have t := h.map PolyFn.id.parseFrac
  simp only [parseFrac_encodeRat] at t
  exact ⟨t.map .fst,t.map .snd⟩

lemma skipFixed {Y : Type} (encY : Y → List Bool)
    (skip : ∀ (y : X → Y) (r : X → List Bool),
      Tracks src (fun x => encY (y x) ++ r x) → Tracks src r)
    (n : ℕ) (y : X → Fin n → Y) (r : X → List Bool)
    (h : Tracks src (fun x => ((List.ofFn fun i => encY (y x i)).flatten ++ r x))) :
    Tracks src r := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons,List.append_assoc] at h
    exact ih (fun x i => y x i.succ) (skip (fun x => y x 0) _ h)

end Decode

structure FixedTerm (k : ℕ) where
  sites : Fin k → ℕ
  entries : Basis k → Basis k → ℚ × ℚ

def fixTerm (T : LocalTerm) {k : ℕ} (h : T.sites.length = k) : FixedTerm k :=
  h ▸ (⟨T.sites.get,T.entries⟩ : FixedTerm T.sites.length)

def pairEnc (q : ℚ × ℚ) := encodeRat q.1 ++ encodeRat q.2
def rowEnc {k : ℕ} (y : Fin k → ℚ × ℚ) :=
  (List.ofFn fun i => pairEnc (y i)).flatten

def fixedEnc {k : ℕ} (t : FixedTerm k) :=
  (List.ofFn fun i => encodeNat (t.sites i)).flatten ++
    (List.ofFn fun i => rowEnc (t.entries i)).flatten

lemma fixedEnc_eq (T : LocalTerm) {k : ℕ} (h : T.sites.length = k) :
    T.encode = encodeNat k ++ fixedEnc (fixTerm T h) := by
  subst k
  simp only [LocalTerm.encode,encodeList,fixTerm,fixedEnc,rowEnc,pairEnc,List.append_assoc]
  rw [← Function.comp_def (f := encodeNat), ← List.map_ofFn,List.ofFn_get,List.flatMap_def]

section ReadTerm
variable {X A : Type} [Dat A] {src : X → A}

lemma skipPair (y : X → ℚ × ℚ) (r : X → List Bool)
    (h : Tracks src (fun x => pairEnc (y x) ++ r x)) : Tracks src r := by
  simp only [pairEnc,List.append_assoc] at h
  exact (readRat (readRat h).2).2

lemma skipRow {k : ℕ} (y : X → Fin k → ℚ × ℚ) (r : X → List Bool)
    (h : Tracks src (fun x => rowEnc (y x) ++ r x)) : Tracks src r :=
  skipFixed pairEnc skipPair k y r h

lemma skipTermFixed {k : ℕ} (y : X → FixedTerm k) (r : X → List Bool)
    (h : Tracks src (fun x => fixedEnc (y x) ++ r x)) : Tracks src r := by
  simp only [fixedEnc,List.append_assoc] at h
  have he := skipFixed encodeNat (fun _ _ t => (readNat t).2) k (fun x => (y x).sites) _ h
  exact skipFixed rowEnc skipRow (2^k) (fun x => (y x).entries) r he

lemma skipTerm (y : X → LocalTerm) (r : X → List Bool)
    (hy : ∀ x, (y x).sites.length ≤ 5)
    (h : Tracks src (fun x => (y x).encode ++ r x)) : Tracks src r := by
  have ht := h
  simp only [LocalTerm.encode,encodeList,List.append_assoc] at ht
  apply trackFinite (readNat ht).1 5 hy
  intro k _
  have he := trackRestrict h (fun x => (y x).sites.length = k)
  refine skipTermFixed (fun x => fixTerm (y x.val) x.property) _ ?_
  have eq (x : {x // (y x).sites.length = k}) :
      (y x.val).encode ++ r x.val =
      encodeNat k ++ (fixedEnc (fixTerm (y x.val) x.property) ++ r x.val) := by
    rw [fixedEnc_eq _ x.property,List.append_assoc]
  simp only [eq] at he
  exact (readNat he).2

end ReadTerm

lemma skipMany {X A : Type} [Dat A] {src : X → A} (ts : X → List LocalTerm)
    (r : X → List Bool) (ht : ∀ x, ∀ t ∈ ts x, t.sites.length ≤ 5)
    (hc : Clocked src (fun x => (ts x).length))
    (he : Tracks src (fun x => (ts x).flatMap LocalTerm.encode ++ r x)) :
    Tracks src r := by
  let Y := {t : LocalTerm // t.sites.length ≤ 5} × List Bool
  let inp := fun y : Y => y.1.val.encode ++ y.2
  have hi : Tracks inp inp := ⟨_,.id,fun _ => rfl⟩
  obtain ⟨p,hp,e⟩ := skipTerm (fun y : Y => y.1.val) Prod.snd (fun y => y.1.property) hi
  let step := fun s => if decide ((p s).length ≤ s.length) then p s else []
  have hs : PolyFn step := (hp.length.le PolyFn.id.length).ite hp .nil
  have eq (t : LocalTerm) (h : t.sites.length ≤ 5) (s : List Bool) :
      step (t.encode ++ s) = s := by
    have ee : p (t.encode ++ s) = s := e (⟨t,h⟩,s)
    simp [step,ee]
  obtain ⟨q,hq,d⟩ := hc
  obtain ⟨v,hv,u⟩ := he
  have fold := PolyFn.foldl (f := fun _ (z : A × List Bool) => step z.2)
    hq hv (fun _ => hs.comp .snd) (.const 0) (by
      intro b a s
      simp only [step,size_list,decide_eq_true_eq]
      split <;> simp_all only [List.length_nil,Nat.add_zero,Nat.zero_le])
  have key (l : List LocalTerm) (s : List Bool) (h : ∀ t ∈ l, t.sites.length ≤ 5) :
      (List.replicate l.length true).foldl (fun w _ => step w) (l.flatMap LocalTerm.encode ++ s)
        = s := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.length_cons,List.replicate_succ,List.foldl_cons,List.flatMap_cons,
        List.append_assoc,eq t (h t (by simp))]
      exact ih (fun t ht => h t (by simp [ht]))
  exact ⟨_,fold,fun x => by rw [d,u]; exact key _ _ (ht x)⟩

lemma termsData : Tracks inputBits (fun x =>
    x.val.terms.flatMap LocalTerm.encode ++ (encodeRat x.val.lower ++ encodeRat x.val.upper)) := by
  refine ⟨_,PolyFn.snd.comp PolyFn.skipUnary.parseNat,fun x => ?_⟩
  simp only [inputBits,Instance.encode,encodeList,List.append_assoc,List.singleton_append,
    List.cons_append,List.nil_append,skipUnary_spec,parseNat_encodeNat]

lemma boundsData : Tracks inputBits (fun x => encodeRat x.val.lower ++ encodeRat x.val.upper) :=
  skipMany (fun (x : ValidInput) => x.val.terms) _ (fun x t ht => (x.property.2.2 t ht).2.1)
    (trackTerms.unary ⟨1,1,fun x => by
      simp only [one_mul,pow_one]; exact (compiler_terms_le x.val).trans (Nat.le_succ _)⟩) termsData

section RealData
variable {X A : Type} [Dat A] {src : X → A} {f g : X → ℝ}
def RealData (src : X → A) (f : X → ℝ) : Prop :=
  ∃ p : X → ℤ × ℕ, Tracks src p ∧ (∀ x, 0 < (p x).2) ∧ ∀ x, (fracVal (p x) : ℝ) = f x

namespace RealData
lemma rat {q : X → ℚ} (h : Tracks src (fun x => ratPair (q x))) :
    RealData src (fun x => (q x : ℝ)) :=
  ⟨_,h,fun x => ratPair_den_pos _,fun x => by rw [fracVal_ratPair]⟩
lemma const (q : ℚ) : RealData src (fun _ => (q : ℝ)) := by
  apply rat (q := fun _ => q)
  exact ⟨_, ((PolyFn.bool (decide (q.num < 0))).ofSign (PolyFn.numeral q.num.natAbs)).pair
    (PolyFn.numeral q.den),fun _ => by rw [ofSign_eq]; rfl⟩
lemma nat {n : X → ℕ} (h : Tracks src n) : RealData src (fun x => (n x : ℝ)) :=
  ⟨_,(h.map PolyFn.id.intCast).pair (numT 1),fun x => by simp,fun x => by simp [fracVal]⟩
lemma invNat {n : X → ℕ} (h : Tracks src n) (hn : ∀ x, 0 < n x) :
    RealData src (fun x => (n x : ℝ)⁻¹) :=
  ⟨_,((numT 1).map PolyFn.id.intCast).pair h,hn,fun x => by simp [fracVal]⟩
lemma add (h : RealData src f) (k : RealData src g) : RealData src (fun x => f x + g x) := by
  obtain ⟨p,hp,u,e⟩ := h
  obtain ⟨q,hq,v,d⟩ := k
  exact ⟨_,(hp.pair hq).map (PolyFn.fst.fracAdd .snd),fun x => fracAdd_den_pos (u x) (v x),
    fun x => by simp only [fracVal_add (u x) (v x),Rat.cast_add,e,d]⟩
lemma mul (h : RealData src f) (k : RealData src g) : RealData src (fun x => f x * g x) := by
  obtain ⟨p,hp,u,e⟩ := h
  obtain ⟨q,hq,v,d⟩ := k
  exact ⟨_,(hp.pair hq).map (PolyFn.fst.fracMul .snd),fun x => fracMul_den_pos (u x) (v x),
    fun x => by simp only [fracVal_mul,Rat.cast_mul,e,d]⟩
lemma le (h : RealData src f) (k : RealData src g) :
    Tracks src (fun x => decide (f x ≤ g x)) := by
  obtain ⟨p,hp,u,e⟩ := h
  obtain ⟨q,hq,v,d⟩ := k
  obtain ⟨z,hz,t⟩ := (hp.pair hq).map (PolyFn.fst.fracLe .snd)
  exact ⟨_,hz,fun x => by rw [t]; simp only [fracLe_eq (u x) (v x),← e,← d,Rat.cast_le]⟩
end RealData
end RealData


lemma trackCut (a : ℕ) (δ : ℚ) : Tracks (nextSrc inputBits)
    (fun z => decide (cutQ a δ z.1.val ≤ (z.2 : ℚ))) := by
  have lo := RealData.rat (q := fun (x : ValidInput) => x.val.lower) (readRat boundsData).1
  have hu := (readRat boundsData).2
  have hu' : Tracks inputBits (fun x => encodeRat x.val.upper ++ []) := by simpa using hu
  have up := RealData.rat (q := fun (x : ValidInput) => x.val.upper) (readRat hu').1
  have inv := RealData.invNat trackSlots (fun x => slots_pos x.val)
  have hc := (((RealData.const 1).add (((lo.add up).mul inv).mul (.const (-1/2)))).mul
    (.const (1/2))).mul (RealData.nat (trackReps a δ))
  obtain ⟨p,hp,hpos,e⟩ := hc
  have hc' : RealData (nextSrc inputBits) (fun x => (cutQ a δ x.1.val : ℝ)) := by
    refine ⟨_,liftT hp,fun x => hpos x.1,fun x => ?_⟩
    rw [e]
    unfold cutQ threshold
    push_cast
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  obtain ⟨p,hp,e⟩ := hc'.le (RealData.nat ixT)
  refine ⟨_,hp,fun z => ?_⟩
  rw [e]; apply decide_eq_decide.mpr; norm_cast
section FixedData
variable {X A : Type} [Dat A] {src : X → A}

lemma readFixed {Y B : Type} [Dat B] (encY : Y → List Bool) (get : Y → B)
    (skip : ∀ (y : X → Y) (r : X → List Bool),
      Tracks src (fun x => encY (y x) ++ r x) → Tracks src r)
    (readY : ∀ (y : X → Y) (r : X → List Bool),
      Tracks src (fun x => encY (y x) ++ r x) → Tracks src (fun x => get (y x)))
    (n : ℕ) (y : X → Fin n → Y) (r : X → List Bool)
    (h : Tracks src (fun x => ((List.ofFn fun i => encY (y x i)).flatten ++ r x)))
    (i : Fin n) : Tracks src (fun x => get (y x i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons,List.append_assoc] at h
    cases i using Fin.cases with
    | zero => exact readY (fun x => y x 0) _ h
    | succ i => exact ih (fun x j => y x j.succ) (skip (fun x => y x 0) _ h) i

variable {k : ℕ} {y : X → FixedTerm k} {r : X → List Bool}
lemma getSite (h : Tracks src (fun x => fixedEnc (y x) ++ r x)) (i : Fin k) :
    Tracks src (fun x => (y x).sites i) := by
  simp only [fixedEnc,List.append_assoc] at h
  exact readFixed encodeNat id (fun _ _ t => (readNat t).2) (fun _ _ t => (readNat t).1)
    k (fun x => (y x).sites) _ h i

lemma getEntry (h : Tracks src (fun x => fixedEnc (y x) ++ r x)) (i j : Basis k) :
    Tracks src (fun x => (ratPair ((y x).entries i j).1,ratPair ((y x).entries i j).2)) := by
  simp only [fixedEnc,List.append_assoc] at h
  have he := skipFixed encodeNat (fun _ _ t => (readNat t).2) k (fun x => (y x).sites) _ h
  refine readFixed rowEnc (fun z => (ratPair (z j).1,ratPair (z j).2)) skipRow ?_
    (2^k) (fun x => (y x).entries) r he i
  intro z s t
  refine readFixed pairEnc (fun v => (ratPair v.1,ratPair v.2)) skipPair ?_ (2^k) z s t j
  intro b w u
  simp only [pairEnc,List.append_assoc] at u
  exact (readRat u).1.pair (readRat (readRat u).2).1

lemma RealData.sub {f g : X → ℝ} (h : RealData src f) (k : RealData src g) :
    RealData src (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (.const (-1)))

lemma RealData.sum {Y : Type} (s : Finset Y) (f : Y → X → ℝ)
    (h : ∀ i, RealData src (f i)) : RealData src (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (RealData.const (src := src) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma sigmaRat (a : Fin 4) (i j : Fin 2) :
    (∃ u : ℚ, (u : ℝ) = (σ a i j).re) ∧ (∃ u : ℚ, (u : ℝ) = (σ a i j).im) := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    constructor <;> simp [σ]
  all_goals first | (refine ⟨0,?_⟩; norm_num; done) | (refine ⟨1,?_⟩; norm_num; done) | (refine ⟨-1,?_⟩; norm_num; done)

lemma coeffRat (w : Fin k → Fin 4) (i j : Basis k) :
    (∃ u : ℚ, (u : ℝ) = (S w i j).re) ∧ (∃ u : ℚ, (u : ℝ) = (S w i j).im) := by
  unfold S
  suffices ∀ s : Finset (Fin k),
      (∃ u : ℚ, (u : ℝ) = (∏ b ∈ s, σ (w b) (bits i b) (bits j b)).re) ∧
      (∃ u : ℚ, (u : ℝ) = (∏ b ∈ s, σ (w b) (bits i b) (bits j b)).im) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨1,by simp⟩,⟨0,by simp⟩⟩
  | @insert b s hb ih =>
    obtain ⟨⟨a,ha⟩,⟨d,hd⟩⟩ := sigmaRat (w b) (bits i b) (bits j b)
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    rw [Finset.prod_insert hb,Complex.mul_re,Complex.mul_im]
    exact ⟨⟨a*u-d*v,by push_cast; rw [ha,hd,hu,hv]⟩,⟨a*v+d*u,by push_cast; rw [ha,hd,hu,hv]⟩⟩

end FixedData

def fixedMatrix {k : ℕ} (y : FixedTerm k) : Matrix (Basis k) (Basis k) ℂ :=
  fun i j => ⟨(y.entries i j).1,(y.entries i j).2⟩

def fixedRow {k : ℕ} (t : FixedTerm k) (j : ℕ) : Entry :=
  if h : j < 4 ^ k then
    let w := (numbering k).symm ⟨j,h⟩
    ((c (fixedMatrix t) w).re,fun q => ∑ b, if t.sites b.rev = q then w b else 0)
  else blank

lemma fixedRow_eq (t : LocalTerm) {k : ℕ} (h : t.sites.length = k) (j : ℕ) :
    row t j = fixedRow (fixTerm t h) j := by
  subst k
  unfold row fixedRow
  split
  · apply Prod.ext
    · rfl
    · funext q
      simp only [extendWord,site,fixTerm,List.get_eq_getElem,List.getElem_reverse,
        Fin.coe_cast,Fin.val_rev,Nat.sub_sub, Nat.add_comm 1]
      rfl
  · rfl

section Probe
variable {X A : Type} [Dat A] {src : X → A} {k : ℕ} {y : X → FixedTerm k}
    {r : X → List Bool}

lemma trackCoefficient (h : Tracks src (fun x => fixedEnc (y x) ++ r x)) (w : Fin k → Fin 4) :
    RealData src (fun x => (c (fixedMatrix (y x)) w).re) := by
  have ht (i j : Basis k) :
      RealData src (fun x => (S w i j * fixedMatrix (y x) j i).re) := by
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := coeffRat w i j
    have he := getEntry h j i
    have hr := RealData.rat (q := fun x => ((y x).entries j i).1) (he.map .fst)
    have hi := RealData.rat (q := fun x => ((y x).entries j i).2) (he.map .snd)
    simpa only [hu,hv,Complex.mul_re,fixedMatrix] using
      ((RealData.const u).mul hr).sub ((RealData.const v).mul hi)
  have hz := RealData.sum univ (fun i x => ∑ j, (S w i j * fixedMatrix (y x) j i).re)
    (fun i => RealData.sum univ (fun j x => (S w i j * fixedMatrix (y x) j i).re) (ht i))
  have hd := hz.mul (.const ((2^k : ℚ)⁻¹))
  have eq (z : ℂ) : (z / 2^k).re = z.re * ((2^k : ℚ)⁻¹ : ℚ) := by
    simpa [div_eq_mul_inv] using Complex.div_ofReal_re z (2^k)
  simpa only [c,eq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum] using hd

def probe (mode : Option (Fin 4)) (q d i : ℕ) (e : Entry) : Bool :=
  match mode with
  | some j => decide (e.2 q = j)
  | none => decide (polarity (plusAt d e.1 i) < 0)

lemma probeSign {d i : X → ℕ} {v : X → ℝ}
    (hd : Tracks src d) (hi : Tracks src i) (hv : RealData src v) :
    Tracks src (fun x => decide (polarity (plusAt (d x) (v x) (i x)) < 0)) := by
  have h := ((RealData.nat hi).add (.const 1)).le
    (((RealData.nat hd).mul ((RealData.const 1).add hv)).mul (.const (1/2)))
  obtain ⟨p,hp,e⟩ := h
  refine ⟨_,hp.bool1 Bool.not,fun x => ?_⟩
  rw [e]
  simp only [plusAt,polarity,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,div_eq_mul_inv,
    one_mul,decide_eq_true_eq]
  split <;> simp_all only [decide_true,decide_false,Bool.not_false,Bool.not_true] <;> norm_num <;> simp_all [one_div]

lemma trackSum4 {Y : Type} (s : Finset Y) (f : Y → X → Fin 4)
    (h : ∀ i, Tracks src (fun x => (f i x).val)) :
    Tracks src (fun x => (∑ i ∈ s, f i x).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (numT (src := src) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    apply trackFinite (h i) 3 (fun x => by have := (f i x).isLt; omega)
    intro a _
    apply trackFinite (trackRestrict ih _) 3 (fun x => by
      have := (∑ j ∈ s, f j x.val).isLt; omega)
    intro b _
    refine ⟨_,PolyFn.numeral ((a+b)%4),fun x => ?_⟩
    simp only [Fin.val_add,x.val.property,x.property]

lemma eqNatT {m n : X → ℕ} (hm : Tracks src m) (hn : Tracks src n) :
    Tracks src (fun x => decide (m x = n x)) := by
  obtain ⟨p,hp,e⟩ := hm
  obtain ⟨q,hq,d⟩ := hn
  refine ⟨_,(hp.le hq).bool2 Bool.and (hq.le hp),fun x => ?_⟩
  rw [e,d]; apply Bool.eq_iff_iff.mpr; simp [le_antisymm_iff]

end Probe

section ReadProbe
variable {X A : Type} [Dat A] {src : X → A} {q d i j : X → ℕ}
    {k : ℕ} {y : X → FixedTerm k} {r : X → List Bool}

lemma blankProbe (mode : Option (Fin 4)) (q : X → ℕ) (hd : Tracks src d) (hi : Tracks src i) :
    Tracks src (fun x => probe mode (q x) (d x) (i x) blank) := by
  cases mode with
  | some b => exact ⟨_,PolyFn.bool (decide ((0 : Fin 4) = b)),fun _ => rfl⟩
  | none => exact probeSign hd hi (by simpa [blank] using (RealData.const (src := src) 0))

lemma fixedProbe (mode : Option (Fin 4)) (hq : Tracks src q) (hd : Tracks src d)
    (hi : Tracks src i) (h : Tracks src (fun x => fixedEnc (y x) ++ r x)) (b : ℕ) :
    Tracks src (fun x => probe mode (q x) (d x) (i x) (fixedRow (y x) b)) := by
  unfold fixedRow
  by_cases hb : b < 4 ^ k
  · simp only [dif_pos hb]
    let w := (numbering k).symm ⟨b,hb⟩
    cases mode with
    | none => exact probeSign hd hi (trackCoefficient h w)
    | some v =>
      have he (t : Fin k) : Tracks src (fun x =>
          (if (y x).sites t.rev = q x then w t else (0 : Fin 4)).val) := by
        obtain ⟨p,hp,e⟩ := eqNatT (getSite h t.rev) hq
        exact ⟨_,hp.ite (PolyFn.numeral (w t).val) .zero,fun x => by
          simp only [e,decide_eq_true_eq]; split <;> rfl⟩
      have hv := trackSum4 univ (fun t x => if (y x).sites t.rev = q x then w t else 0) he
      simpa only [probe,Fin.val_inj,w] using eqNatT hv (numT v.val)
  · simp only [dif_neg hb]
    exact blankProbe mode q hd hi

lemma rowProbe (mode : Option (Fin 4)) (hq : Tracks src q) (hd : Tracks src d)
    (hi : Tracks src i) (hj : Tracks src j) (bj : ∀ x, j x ≤ 1024)
    (t : X → LocalTerm) (ht : ∀ x, (t x).sites.length ≤ 5)
    (h : Tracks src (fun x => (t x).encode ++ r x)) :
    Tracks src (fun x => probe mode (q x) (d x) (i x) (row (t x) (j x))) := by
  have ht' := h
  simp only [LocalTerm.encode,encodeList,List.append_assoc] at ht'
  apply trackFinite (readNat ht').1 5 ht
  intro m _
  let P := fun x => (t x).sites.length = m
  let z := fun x : Subtype P => fixTerm (t x.val) x.property
  have he := trackRestrict h P
  have eq (x : Subtype P) : (t x.val).encode ++ r x.val =
      encodeNat m ++ (fixedEnc (z x) ++ r x.val) := by
    rw [fixedEnc_eq _ x.property,List.append_assoc]
  simp only [eq] at he
  apply trackFinite (trackRestrict hj P) 1024 (fun x => bj x.val)
  intro b _
  let Q := fun x : Subtype P => j x.val = b
  have hu := fixedProbe mode (trackRestrict (trackRestrict hq P) Q)
    (trackRestrict (trackRestrict hd P) Q) (trackRestrict (trackRestrict hi P) Q)
    (trackRestrict (readNat he).2 Q) b
  obtain ⟨p,hp,e⟩ := hu
  refine ⟨_,hp,fun x => ?_⟩
  simp only [e]
  rw [fixedRow_eq _ x.val.property,x.property]

end ReadProbe

section Select
variable {X A : Type} [Dat A] {src : X → A} {n m : X → ℕ}

lemma shrT {w : X → List Bool} (hn : Tracks src n) (hw : Tracks src w) :
    Tracks src (fun x => n x / 2 ^ (w x).length) := by
  obtain ⟨p,hp,e⟩ := hn
  obtain ⟨q,hq,d⟩ := hw
  have h := PolyFn.foldl (f := fun _ (z : A × ℕ) => z.2.div2)
    hq hp (fun _ => PolyFn.snd.div2) (.const 0) (fun _ _ s => by simpa using size_div2_le s)
  have he (s : ℕ) (l : List Bool) :
      l.foldl (fun t _ => Nat.div2 t) s = s / 2 ^ l.length := by
    induction l generalizing s with
    | nil => simp
    | cons b l ih =>
      rw [List.foldl_cons,ih,Nat.div2_val,Nat.div_div_eq_div_mul,List.length_cons,pow_succ']
  exact ⟨_,h,fun x => by simp only [e,d,he]⟩

lemma modT (hn : Tracks src n) (hm : Tracks src m) (hq : Tracks src (fun x => n x / m x)) :
    Tracks src (fun x => n x % m x) := by
  simpa only [← Nat.mod_eq_sub_mul_div] using subT hn (mulT hm hq)

lemma termNo (hn : Tracks src n) (hm : Tracks src m) :
    Tracks src (fun x => n x % 2 ^ (m x).size) := by
  apply modT hn (hm.map PolyFn.id.twoSize)
  simpa only [Nat.size_eq_bits_len] using shrT hn (hm.map PolyFn.id.bits)

lemma colNo (hn : Tracks src n) (hm : Tracks src m) :
    Tracks src (fun x => n x / 2 ^ (m x).size % 2 ^ 10) := by
  have h : Tracks src (fun x => n x / 2 ^ (m x).size) := by
    simpa only [Nat.size_eq_bits_len] using shrT hn (hm.map PolyFn.id.bits)
  apply modT h (numT _)
  simpa only [List.length_replicate] using shrT h
    (show Tracks src (fun _ => List.replicate 10 true) from ⟨_,.str _,fun _ => rfl⟩)

lemma selectProbe (mode : Option (Fin 4)) (v : X → ValidInput)
    (hv : Tracks src (fun x => inputBits (v x)))
    {q d i l : X → ℕ} (hq : Tracks src q) (hd : Tracks src d)
    (hi : Tracks src i) (hl : Tracks src l) :
    Tracks src (fun x => probe mode (q x) (d x) (i x)
      (lookup (v x).val (labelSlot (v x).val (l x)))) := by
  obtain ⟨p,hp,e⟩ := hv
  have pull {B : Type} [Dat B] {f : ValidInput → B} (h : Tracks inputBits f) :
      Tracks src (fun x => f (v x)) := by
    obtain ⟨z,hz,u⟩ := h
    exact ⟨_,hz.comp hp,fun x => by rw [e,u]⟩
  let ts := fun x => (v x).val.terms
  let a := fun x => l x % 2 ^ (ts x).length.size
  let b := fun x => l x / 2 ^ (ts x).length.size % 2 ^ 10
  have ha : Tracks src a := termNo hl (pull trackTerms)
  have hb : Tracks src b := colNo hl (pull trackTerms)
  let P := fun x => a x < (ts x).length
  have hc : Tracks src (fun x => decide (P x)) :=
    (ha.pair (pull trackTerms)).map (PolyFn.fst.lt .snd)
  change Tracks src (fun x => probe mode (q x) (d x) (i x)
    (if h : a x < (ts x).length then row (ts x)[a x] (b x) else blank))
  apply trackSplit hc
  · let pre := fun x : Subtype P => (ts x.val).take (a x.val)
    let t := fun x : Subtype P => (ts x.val)[a x.val]'x.property
    let rest := fun x : Subtype P => ((ts x.val).drop (a x.val+1)).flatMap LocalTerm.encode ++
      (encodeRat (v x.val).val.lower ++ encodeRat (v x.val).val.upper)
    have ht (x : X) (z : LocalTerm) (hz : z ∈ ts x) := ((v x).property.2.2 z hz).2.1
    have hw : Tracks src (fun x => List.replicate (a x) true) := by
      obtain ⟨z,hz,u⟩ := ha
      have hpow : Tracks src (fun x => 2 ^ (ts x).length.size) :=
        (pull trackTerms).map PolyFn.id.twoSize
      have hclk : Tracks inputBits (fun x => List.replicate (2 ^ x.val.terms.length.size) true) :=
        (trackTerms.map PolyFn.id.twoSize).unary ⟨2048,1,fun x => by
          rw [pow_one]
          exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ 10)).trans
            (compiler_slots_le x.val x.property)⟩
      have he := pull hclk
      obtain ⟨w,hw,ew⟩ := he
      have hstep : PolyFn (fun s : A × ℕ => if decide (s.2 < z s.1) then [true] else []) :=
        (PolyFn.snd.lt (hz.comp .fst)).ite (.str [true]) .nil
      refine ⟨_,hw.flatRange hstep,fun x => ?_⟩
      simp only [ew,u,List.length_replicate,decide_eq_true_eq]
      have key (k : ℕ) : ((List.range k).flatMap fun j =>
          if j < a x then [true] else []) = List.replicate (min k (a x)) true := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ,List.flatMap_append,ih,List.flatMap_singleton]
          by_cases hk : k < a x
          · rw [if_pos hk,min_eq_left hk.le,min_eq_left hk,List.replicate_succ']
          · rw [if_neg hk,min_eq_right (by omega),min_eq_right (by omega),List.append_nil]
      rw [key,min_eq_right (Nat.mod_lt _ (by positivity : 0 < 2 ^ (ts x).length.size)).le]
    have hpre : Clocked (fun x : Subtype P => src x.val) (fun x => (pre x).length) := by
      have eq (x : Subtype P) : (pre x).length = a x.val :=
        List.length_take_of_le (Nat.le_of_lt x.property)
      unfold Clocked
      simp only [eq]
      exact trackRestrict hw P
    have he : Tracks (fun x : Subtype P => src x.val)
        (fun x => (pre x).flatMap LocalTerm.encode ++ ((t x).encode ++ rest x)) := by
      have eq (x : Subtype P) : (pre x).flatMap LocalTerm.encode ++ ((t x).encode ++ rest x) =
          (ts x.val).flatMap LocalTerm.encode ++
            (encodeRat (v x.val).val.lower ++ encodeRat (v x.val).val.upper) := by
        have hlist : pre x ++ t x :: (ts x.val).drop (a x.val+1) = ts x.val := by
          unfold pre t
          rw [← List.drop_eq_getElem_cons x.property,List.take_append_drop]
        conv => rhs; lhs; arg 2; rw [← hlist]
        simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc,rest]
      simp only [eq]
      exact trackRestrict (pull termsData) P
    have hrow := skipMany pre _ (fun x z hz => ht _ _ (List.mem_of_mem_take hz)) hpre he
    have hr := rowProbe mode (trackRestrict hq P) (trackRestrict hd P)
      (trackRestrict hi P) (trackRestrict hb P) (fun x =>
        (Nat.mod_lt _ (by decide : 0 < 2^10)).le) t
      (fun x => ht x.val _ (List.getElem_mem x.property)) hrow
    have hy (x : Subtype P) : a x.val < (ts x.val).length := x.property
    simpa only [dif_pos (hy _),t] using hr
  · have he (x : {x // ¬P x}) : ¬ a x.val < (ts x.val).length := x.property
    simp only [dif_neg (he _)]
    exact blankProbe mode _ (trackRestrict hd _) (trackRestrict hi _)

end Select

/-- (c) The uniform compiler. -/
theorem verifier_compiles (a : ℕ) (δ : ℚ) : Compiles (verifier a δ) := by
  apply compileWithTable a δ (table a) (cutQ a δ)
  · have hg : Tracks inputBits (fun x => grid a x.val) :=
      (mulT (mulT (numT 8) trackSlots) (trackGap a)).map PolyFn.id.twoSize
    have hw := (liftT trackTerms).map PolyFn.id.bits
    have hidx : Tracks (nextSrc inputBits) (fun x => labelIdx x.1.val x.2) := by
      have ht : Tracks (nextSrc inputBits) (fun _ => List.replicate 10 true) :=
        ⟨_,.str _,fun _ => rfl⟩
      simpa only [labelIdx,List.length_append,List.length_replicate,Nat.size_eq_bits_len]
        using shrT ixT (hw.append ht)
    exact selectProbe none (fun z : ValidInput × ℕ => z.1)
      ⟨_,.fst,fun _ => rfl⟩ (numT 0) (liftT hg) hidx ixT
  · intro j
    exact selectProbe (some j) (fun z : (ValidInput × ℕ) × ℕ => z.1.1)
      ⟨_,PolyFn.fst.comp .fst,fun _ => rfl⟩ ixT (numT 0) (numT 0) (liftT ixT)
  · exact trackCut a δ

end CompilerProof

theorem implementation (a : ℕ) (δ : ℚ) :
    ∃ V : Instance → Circuit, Compiles V ∧ ∀ I : Instance, I.Valid 5 →
      ∃ T : Trial I.qubits, accuracy a I T ∧
        Realizes (V I) T (reps a δ I) ((threshold I : ℝ) * reps a δ I) := by
  refine ⟨verifier a δ, verifier_compiles a δ, fun I hv =>
    ⟨trial a I, trial_accuracy a I hv, ?_⟩⟩
  obtain ⟨hV, hq⟩ := verifier_valid a δ I
  refine ⟨hV, hq, fun w => ⟨embed _ _ _ w, (embed_spec a δ I w).1, (embed_spec a δ I w).2,
    verifier_accept a δ I hv w⟩, fun x hx => ?_⟩
  obtain ⟨w, rfl⟩ := embed_surj a δ I x hx
  exact ⟨w, (embed_spec a δ I w).2, verifier_accept a δ I hv w⟩

end
end Verify

open Verify

theorem H1_assembled : OMA.R_wp_quantum_pcp_conjecture_R2.H1 := by
  intro a δ hδ
  obtain ⟨V, ⟨s, l, q, b, d, M, hb, emit⟩, spec⟩ := implementation a δ
  refine ⟨V, s, l, q, b, d, M, hb, fun I hv hg _ => ?_⟩
  obtain ⟨T, ha, hV, hn, prep, readback⟩ := spec I hv
  obtain ⟨hr, hη, he⟩ := parameters a δ hδ I
  obtain ⟨yes, no⟩ := separation ha hg
  obtain ⟨good, bad⟩ := amplification T (θ := threshold I) hr hη he
  refine ⟨hV, hn, ?_, ?_, emit I hv⟩
  · intro hy
    obtain ⟨w, hw, bound⟩ := good (yes hy)
    obtain ⟨x, hi, hm, hx⟩ := prep w
    exact ⟨x, hi, hm.trans hw, bound.trans_eq hx.symm⟩
  · intro hno x hi
    obtain ⟨w, hm, hx⟩ := readback x hi
    exact hx.trans_le ((bad (no hno) w).trans_eq (congrArg (· / 16) hm.symm))

end OMA.H1Work

theorem OMA.solution : OMA.R_wp_quantum_pcp_conjecture_R2.H1 := OMA.H1Work.H1_assembled
