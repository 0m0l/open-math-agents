import FormalConjectures.Paper.PudlakFiniteDomainConjectures

/-!
Under P = NP the NP-complete language L is decided by a polytime machine M; the retraction
r w = if L w then w else y (y a fixed element of L) is a p-optimal proof system, since it fixes L
pointwise and every proof system Q is simulated by h := Q. Polytime of r is shown by building a
machine N that copies its input to an auxiliary stack, restores it onto both its own stack and the
input stack of the lifted M, runs M, inspects the output bit and either halts or clears the stack
and writes y.

Reused from the incumbent proof: the whole argument and machine design (the reachability-in-time
relation RIn, adapted there from the credited construction in proofs/ComplexityTheory.P_subset_BPP.lean;
the copy/restore/inspect/clear phases; the statement lifting with halt redirected to inspection; the
put fallback writer; the stack layout mk with its update lemmas; the initList/haltList stack lemmas;
the iterate simulation lemma; the time bound 3n + 4 + t; the final retraction argument).
New here: per-step lemmas folded into the run inductions via RIn.head with a single generic step
equation, reverseAux accumulators to make the inductions definitional, configurations typed without
the machine parameters, a flexible bound in RIn.trans instead of RIn.mono, no load in the clear phase,
and a shorter final assembly.
-/
open Turing Computability ComplexityTheory

namespace OMA.R

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

section
variable {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m k j : ℕ}

lemma RIn.one (h : f a = some b) : RIn f a (some b) 1 := ⟨1, le_rfl, h⟩

lemma RIn.head (h : f a = some b) : RIn f b c m → RIn f a c (m + 1)
  | ⟨n, g, e⟩ => ⟨n + 1, by omega, by show (flip bind f)^[n] (f a) = _; rw [h, e]⟩

lemma RIn.trans : RIn f a (some b) m → RIn f b c k → m + k ≤ j → RIn f a c j
  | ⟨n, h, e⟩, ⟨n', h', e'⟩, _ => ⟨n' + n, by omega, by rw [Function.iterate_add_apply, e, e']⟩

end

inductive Ph | cp | rs | ins | clr
  deriving DecidableEq

instance : Fintype Ph := ⟨{.cp, .rs, .ins, .clr}, by intro x; cases x <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Bool ⊕ M.K → Type := fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

abbrev St := TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)

abbrev C := TM2.Cfg (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)

def lift : TM2.Stmt M.Γ M.Λ M.σ → St M
  | .push k f q => .push (.inr k) (f ·.1) (lift q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lift q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lift q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift q)
  | .branch f p q => .branch (f ·.1) (lift p) (lift q)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .goto fun _ => .inr .ins

def put : List Bool → St M → St M
  | [], q => q
  | b :: l, q => put l (.push (.inl false) (fun _ => b) q)

def prog (outE : M.Γ M.k₁ ≃ Bool) (y : List Bool) : M.Λ ⊕ Ph → St M
  | .inl l => lift M (M.m l)
  | .inr .cp => .pop (.inl false) (fun v o => (v.1, o)) <| .branch (·.2.isSome)
      (.push (.inl true) (·.2.getD false) <| .goto fun _ => .inr .cp) (.goto fun _ => .inr .rs)
  | .inr .rs => .pop (.inl true) (fun v o => (v.1, o)) <| .branch (·.2.isSome)
      (.push (.inl false) (·.2.getD false) <| .push (.inr M.k₀) (e.symm <| ·.2.getD false) <|
        .goto fun _ => .inr .rs) (.goto fun _ => .inl M.main)
  | .inr .ins => .pop (.inr M.k₁) (fun v o => (v.1, o.map outE)) <| .branch (·.2.getD false)
      (.load (fun _ => (M.initialState, none)) .halt) (.goto fun _ => .inr .clr)
  | .inr .clr => .pop (.inl false) (fun v o => (v.1, o)) <| .branch (·.2.isSome)
      (.goto fun _ => .inr .clr) (put M y .halt)

def N (outE : M.Γ M.k₁ ≃ Bool) (y : List Bool) : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Bool ⊕ M.K, k₀ := .inl false, k₁ := .inl false, Γ := G M, Λ := M.Λ ⊕ Ph, main := .inr .cp
    σ := M.σ × Option Bool, initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := prog M e outE y }

def mk (i a : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k, List (G M k)
  | .inl false => i
  | .inl true => a
  | .inr k => S k

def cf (l : Ph) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (M.Γ k)) : C M :=
  ⟨some (.inr l), (M.initialState, o), mk M i a S⟩

def lc (i : List Bool) (c : M.Cfg) : C M :=
  ⟨some (c.l.elim (.inr .ins) .inl), (c.var, none), mk M i [] c.stk⟩

variable {M e} {outE : M.Γ M.k₁ ≃ Bool} {y : List Bool}

lemma u0 (i a v : List Bool) (S) : Function.update (mk M i a S) (.inl false) v = mk M v a S := by
  funext k; rcases k with (_ | _) | k <;> simp [Function.update, mk]

lemma u1 (i a v : List Bool) (S) : Function.update (mk M i a S) (.inl true) v = mk M i v S := by
  funext k; rcases k with (_ | _) | k <;> simp [Function.update, mk]

lemma u2 (i a : List Bool) (S k v) :
    Function.update (mk M i a S) (.inr k) v = mk M i a (Function.update S k v) := by
  funext k'; rcases k' with (_ | _) | k' <;> simp [Function.update, mk]
  rcases eq_or_ne k' k with rfl | h <;> simp [*]

lemma I (tm : FinTM2) (s) : initList tm s = ⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ := by
  unfold initList; congr; funext k; rcases eq_or_ne k tm.k₀ with rfl | h <;> simp [*]

lemma H (tm : FinTM2) (s) : haltList tm s = ⟨none, tm.initialState, Function.update (fun _ => []) tm.k₁ s⟩ := by
  unfold haltList; congr; funext k; rcases eq_or_ne k tm.k₁ with rfl | h <;> simp [*]

lemma i0 (i : List Bool) : initList (N M e outE y) i = cf M .cp none i [] fun _ => [] := by
  unfold initList cf; congr; funext k; rcases k with (_ | _) | k <;> rfl

lemma h0 (i : List Bool) : haltList (N M e outE y) i = ⟨none, (M.initialState, none), mk M i [] fun _ => []⟩ := by
  unfold haltList; congr; funext k; rcases k with (_ | _) | k <;> rfl

lemma stp (l o i a S) : (N M e outE y).step (cf M l o i a S) =
    some (TM2.stepAux (prog M e outE y (.inr l)) (M.initialState, o) (mk M i a S)) := rfl

lemma lft (i : List Bool) (q) (v : M.σ) (S) :
    TM2.stepAux (lift M q) (v, none) (mk M i [] S) = lc M i (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | branch f p q h g => simp only [lift, TM2.stepAux, h, g]; cases f v <;> rfl
  | _ => simp [lift, TM2.stepAux, u2, *] <;> rfl

lemma sim (i : List Bool) (c d : M.Cfg) (n : ℕ) (h : (flip bind M.step)^[n] (some c) = some d) :
    (flip bind (N M e outE y).step)^[n] (some (lc M i c)) = some (lc M i d) := by
  induction n generalizing d with
  | zero => cases h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at *
    revert h; cases g : (flip bind M.step)^[n] (some c) with
    | none => rintro ⟨⟩
    | some u =>
      rw [ih u g]; revert u; rintro ⟨_ | l, v, S⟩ - ⟨⟩
      exact congrArg some (lft i _ v S)

lemma put_aux (l : List Bool) (q v i a S) :
    TM2.stepAux (put M l q) v (mk M i a S) = TM2.stepAux q v (mk M (l ++ i) a S) := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => rw [put, ih]; simp [TM2.stepAux, mk, u0]

lemma cpr (i a : List Bool) (o S) : RIn (N M e outE y).step (cf M .cp o i a S)
    (some (cf M .rs none [] (i.reverseAux a) S)) (i.length + 1) := by
  induction i generalizing a o with
  | nil => exact RIn.one (by rw [stp]; simp [prog, TM2.stepAux, mk, u0, cf] <;> rfl)
  | cons b i ih => exact RIn.head (by rw [stp]; simp [prog, TM2.stepAux, mk, u0, u1, cf] <;> rfl) (ih _ _)

lemma rsr (i a : List Bool) (o S) : RIn (N M e outE y).step (cf M .rs o i a S)
    (some (lc M (a.reverseAux i) ⟨some M.main, M.initialState,
      Function.update S M.k₀ ((a.map e.symm).reverseAux (S M.k₀))⟩)) (a.length + 1) := by
  induction a generalizing i o S with
  | nil => exact RIn.one (by rw [stp]; simp [prog, TM2.stepAux, mk, u1, lc] <;> rfl)
  | cons b a ih =>
    simpa using RIn.head (by rw [stp]; simp [prog, TM2.stepAux, mk, u0, u1, u2, cf] <;> rfl)
      (ih (b :: i) (some b) (Function.update S M.k₀ (e.symm b :: S M.k₀)))

lemma clr (i : List Bool) (o) : RIn (N M e outE y).step (cf M .clr o i [] fun _ => [])
    (some ⟨none, (M.initialState, none), mk M y [] fun _ => []⟩) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.one (by rw [stp]; simp [prog, TM2.stepAux, mk, u0, put_aux] <;> rfl)
  | cons b i ih => exact RIn.head (by rw [stp]; simp [prog, TM2.stepAux, mk, u0, cf] <;> rfl) (ih _)

lemma ins (b : Bool) (i : List Bool) : RIn (N M e outE y).step
    (cf M .ins none i [] (haltList M [outE.symm b]).stk)
    (some ⟨none, (M.initialState, none), mk M (if b then i else y) [] fun _ => []⟩) (i.length + 2) := by
  cases b
  · exact RIn.head (by rw [stp, H]; simp [prog, TM2.stepAux, mk, u2, cf] <;> rfl) (clr i _)
  · exact RIn.head (by rw [stp, H]; simp [prog, TM2.stepAux, mk, u2] <;> rfl) ⟨0, by omega, rfl⟩

lemma run (i : List Bool) (b t) (h : TM2OutputsInTime M (i.map e.symm) (some [outE.symm b]) t) :
    RIn (N M e outE y).step (initList _ i) (some (haltList (N M e outE y) (if b then i else y)))
      (3 * i.length + 4 + t) := by
  obtain ⟨⟨n, h⟩, g⟩ := h
  have d := rsr (M := M) (e := e) (outE := outE) (y := y) [] (i.reverseAux []) none fun _ => []
  simp [← I] at d
  rw [i0]
  exact (cpr i [] none _).trans (d.trans (RIn.trans ⟨n, g, sim i _ _ n h⟩
    ((ins b i).trans ⟨0, le_rfl, congrArg some (h0 _).symm⟩ le_rfl) le_rfl) le_rfl) (by omega)

lemma bp (L : DecisionProblem) (y : List Bool) (h : IsPolyTime L) :
    IsPolyTime fun w => if L w then w else y := by
  obtain ⟨D⟩ := h
  exact ⟨{ tm := N D.tm D.inputAlphabet D.outputAlphabet (BitstringEncoding.bitEncode y)
           inputAlphabet := .refl Bool
           outputAlphabet := .refl Bool
           time := 3 * .X + 4 + D.time
           outputsFun := fun w => Classical.choice <| by
             obtain ⟨n, h, g⟩ := run (y := BitstringEncoding.bitEncode y) _ (L w) _ (D.outputsFun w)
             refine ⟨⟨⟨n, ?_⟩, by simpa using h⟩⟩
             erw [List.map_id, List.map_id]
             revert g; cases L w <;> exact id }⟩

end OMA.R

theorem OMA.solution : type_of% @PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP := by
  intro h L c ⟨y, hy⟩
  refine ⟨fun w => if L w then w else y, ⟨OMA.R.bp L y (h ▸ c.1 : L ∈ P), fun z =>
    ⟨fun g => ⟨z, by simp [g]⟩, ?_⟩⟩, fun Q g => ⟨Q, g.1, fun w => by simp [(g.2 _).2 ⟨w, rfl⟩]⟩⟩
  rintro ⟨w, rfl⟩
  by_cases g : L w <;> simp [g, hy]
