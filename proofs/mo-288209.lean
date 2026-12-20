import OMAStatements.S_mo_288209
import Mathlib

-- Problem: mo-288209
-- Upstream: https://mathoverflow.net/questions/288209
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_288209
namespace OMA.Aux_mo_288209

deriving instance Countable for OracleExpr

theorem step (s r : ℕ) : s * (s+1) / 2 + (r + (s+1)) =
    (s+1) * (s+1+1) / 2 + r := by
  rw [show (s+1)*(s+1+1) = s*(s+1)+2*(s+1) by ring]
  omega

theorem aux (a b s : ℕ) (h : s ≤ a+b) :
    unpairAux s (pair a b - s*(s+1)/2) = (a,b) := by
  rw [unpairAux]
  unfold pair
  by_cases e : s = a+b
  · subst s
    simp
  · have t := step s 0
    have m : (s+1)*(s+1+1) ≤ (a+b)*(a+b+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [if_neg (by omega)]
    convert aux a b (s+1) (by omega) using 2
    unfold pair
    omega
termination_by a+b-s

theorem up (a b : ℕ) : unpairAux 0 (pair a b) = (a,b) := by
  simpa using aux a b 0 (by omega)

theorem left (a b : ℕ) : unpair1 (pair a b) = a := congrArg Prod.fst (up a b)
theorem right (a b : ℕ) : unpair2 (pair a b) = b := congrArg Prod.snd (up a b)

theorem det {e X x v u} (h : EvalUse e X x v u) :
    ∀ {w t}, EvalUse e X x w t → v = w := by
  induction h <;> intro w' t H <;> cases H <;> try rfl
  all_goals try omega
  case pair.pair a b _ _ _ _ c d => exact congrArg₂ pair (a c) (b d)
  case comp.comp a b _ _ _ c d => have := a c; subst_vars; exact b d
  case prec_zero.prec_zero a _ _ => exact a (by assumption)
  case prec_succ.prec_succ k _ _ _ _ h₁ _ _ a b j _ _ _ _ c d =>
    have : k = j := by omega
    subst j
    have := a c
    subst_vars
    exact b d
  case mu.mu v₁ _ _ _ _ _ _ _ _ a b _ _ _ c d _ _ =>
    rcases lt_trichotomy v₁ w' with h|h|h
    · have := b (c _ h); omega
    · exact h
    · have := a _ h d; omega

def plug (d : OracleExpr) : OracleExpr → OracleExpr
  | .oracle => d
  | .pair a b => .pair (plug d a) (plug d b)
  | .comp a b => .comp (plug d a) (plug d b)
  | .prec a b => .prec (plug d a) (plug d b)
  | .mu a => .mu (plug d a)
  | a => a

theorem sub {d X Y} (hd : Computes d X Y) {e x v u} (h : EvalUse e Y x v u) :
    ∃ t, EvalUse (plug d e) X x v t := by
  induction h with
  | zero => exact ⟨_, .zero⟩
  | succ => exact ⟨_, .succ⟩
  | id => exact ⟨_, .id⟩
  | fst => exact ⟨_, .fst⟩
  | snd => exact ⟨_, .snd⟩
  | oracle => exact hd _
  | pair _ _ a b => exact ⟨_, .pair (a hd).choose_spec (b hd).choose_spec⟩
  | comp _ _ a b => exact ⟨_, .comp (a hd).choose_spec (b hd).choose_spec⟩
  | prec_zero h _ a => exact ⟨_, .prec_zero h (a hd).choose_spec⟩
  | prec_succ h _ _ a b => exact ⟨_, .prec_succ h (a hd).choose_spec (b hd).choose_spec⟩
  | @mu e Y x v u₀ u r g _ _ _ _ a b =>
    choose! f hf using fun k hk => a k hk hd
    refine ⟨_, .mu (r := r) (u' := f) hf ?_ (b hd).choose_spec
      (le_max_right ((Finset.range v).sup f) _)⟩
    exact fun k hk => le_trans (Finset.le_sup (f := f) (Finset.mem_range.mpr hk))
      (le_max_left _ _)

theorem move {e X x v u} (h : EvalUse e X x v u) (Y : ℕ → ℕ) :
    (∀ i < u, X i = Y i) → EvalUse e Y x v u := by
  induction h <;> intro H
  case zero => exact .zero
  case succ => exact .succ
  case id => exact .id
  case fst => exact .fst
  case snd => exact .snd
  case oracle => rw [H _ (by omega)]; exact .oracle
  case pair a b => exact .pair (a fun i hi => H i (by omega)) (b fun i hi => H i (by omega))
  case comp a b => exact .comp (a fun i hi => H i (by omega)) (b fun i hi => H i (by omega))
  case prec_zero h _ a => exact .prec_zero h (a H)
  case prec_succ h _ _ a b =>
    exact .prec_succ h (a fun i hi => H i (by omega)) (b fun i hi => H i (by omega))
  case mu _ l _ m a b =>
    exact .mu (fun k hk => a k hk fun i hi => H i (lt_of_lt_of_le hi (l k hk))) l
      (b fun i hi => H i (lt_of_lt_of_le hi m)) m

def num : ℕ → OracleExpr
  | 0 => .zero
  | n+1 => .comp .succ (num n)

theorem numeral (X : ℕ → ℕ) (x n : ℕ) : EvalUse (num n) X x n 0 := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .comp ih .succ

theorem weak {A B} (h : MedModParams A B) : MuchnikStruct A B := by
  rintro X ⟨f,hf⟩
  obtain ⟨k,b,e,H⟩ := h
  obtain ⟨Y,hy,c⟩ := H X f hf
  let p := encodeTuple (fun i => f.toFun (b i))
  refine ⟨.comp e (.pair (num p) .id), Y, hy, fun n => ?_⟩
  exact ⟨_, .comp (.pair (numeral X n p) .id) (c n).choose_spec⟩

def mk (p : ℕ → ℕ → Bool) : CountableStruct :=
  ⟨ℕ,p,⟨id,id,fun _ => rfl,fun _ => rfl⟩⟩

def diag (p : ℕ → ℕ → Bool) (x : ℕ) : ℕ :=
  if p (unpair1 x) (unpair2 x) then 1 else 0

theorem copy (p : ℕ → ℕ → Bool) : Copies (mk p) (diag p) := by
  refine ⟨(mk p).enum, fun n x => ?_⟩
  unfold diag
  rw [left,right]
  rfl

def rows (F : ℕ → Finset ℕ) (S : ℕ → Bool) (n : ℕ) : ℕ → Bool
  | 0 => S n
  | j+1 => decide (n ∈ F (unpair1 j))

theorem approx (F : ℕ → Finset ℕ) (hf : Function.Surjective F)
    (S T : ℕ → Bool) (u : ℕ) :
    ∃ X, Copies (mk (rows F S)) X ∧ ∀ i < u, diag (rows F T) i = X i := by
  let R := Finset.range u
  obtain ⟨c,hc⟩ := hf ((R.image unpair1).filter (fun n => T n = true))
  let j := pair c (R.sup unpair2)
  let σ := Equiv.swap 0 (j+1)
  refine ⟨diag (fun n x => rows F S n (σ x)), ?_, ?_⟩
  · refine ⟨⟨σ, σ, fun x : ℕ => Equiv.swap_apply_self 0 (j+1) x, fun x : ℕ => Equiv.swap_apply_self 0 (j+1) x⟩, fun n x => ?_⟩
    unfold diag
    rw [left,right]
    rfl
  · intro i hi
    have mem : i ∈ R := Finset.mem_range.mpr hi
    have lim : unpair2 i ≤ R.sup unpair2 := Finset.le_sup mem
    have ne : unpair2 i ≠ j+1 := by unfold j pair; omega
    unfold diag
    apply congrArg (fun b : Bool => if b then (1 : ℕ) else 0)
    dsimp only
    by_cases h : unpair2 i = 0
    · have hmem : unpair1 i ∈ R.image unpair1 := Finset.mem_image_of_mem _ mem
      rw [h, show σ 0 = j+1 from Equiv.swap_apply_left _ _]
      simp [rows,j,left,hc,hmem]
    · rw [show σ (unpair2 i) = unpair2 i from Equiv.swap_apply_of_ne_of_ne h ne]
      cases he : unpair2 i with
      | zero => contradiction
      | succ k => rfl

theorem param (F : ℕ → Finset ℕ) (S : ℕ → Bool) :
    MedModParams (mk (fun n _ => S n)) (mk (rows F S)) := by
  refine ⟨1, fun _ => (0 : ℕ),
    .comp .oracle (.pair (.comp .fst .snd) (.comp .fst .fst)), ?_⟩
  intro X f hf
  refine ⟨_, copy (fun n _ => S n), fun i => ?_⟩
  let p := pair (f.toFun (0 : ℕ)) 0
  have H : X (pair (unpair1 i) (f.toFun (0 : ℕ))) = diag (fun n _ => S n) i := by
    rw [hf, f.left_inv (0 : ℕ)]
    rfl
  change ∃ u, EvalUse _ X (pair p i) _ u
  rw [← H]
  have a : EvalUse (.comp .fst .snd) X (pair p i) (unpair1 i) 0 := by
    have t : EvalUse .snd X (pair p i) i 0 := by
      simpa only [right] using (EvalUse.snd (X := X) (x := pair p i))
    exact .comp t .fst
  have b : EvalUse (.comp .fst .fst) X (pair p i) (f.toFun (0 : ℕ)) 0 := by
    have t : EvalUse .fst X (pair p i) p 0 := by
      simpa only [left] using (EvalUse.fst (X := X) (x := pair p i))
    have s : EvalUse .fst X p (f.toFun (0 : ℕ)) 0 := by
      simpa only [p,left] using (EvalUse.fst (X := X) (x := p))
    exact .comp t s
  exact ⟨_, .comp (.pair a b) .oracle⟩

theorem collapse (A B : CountableStruct)
    (h : ∃ X, Copies A X ∧ IsComputable X) : MedvedevStruct A B := by
  obtain ⟨X,hx,e,c⟩ := h
  refine ⟨plug .zero e, fun Y _ => ⟨X,hx,fun n => ?_⟩⟩
  exact sub (d := .zero) (X := Y) (Y := fun _ => 0) (fun _ => ⟨_, .zero⟩)
    (c n).choose_spec

theorem sep : ∃ A B, MedModParams A B ∧ ¬ MedvedevStruct A B ∧
    (∃ X, Copies A X) ∧ (∃ X, Copies B X) := by
  classical
  let : Nonempty OracleExpr := ⟨.zero⟩
  obtain ⟨E,he⟩ := exists_surjective_nat OracleExpr
  obtain ⟨F,hf⟩ := exists_surjective_nat (Finset ℕ)
  let P := fun n => ∃ T u, EvalUse (E n) (diag (rows F T)) (pair n 0) 1 u
  let S := fun n => decide (¬ P n)
  refine ⟨_, _, param F S, ?_, ⟨_, copy _⟩, ⟨_, copy _⟩⟩
  rintro ⟨e,H⟩
  obtain ⟨n,rfl⟩ := he e
  have K : ∀ X, Copies (mk (rows F S)) X →
      ∃ u, EvalUse (E n) X (pair n 0) (if S n then 1 else 0) u := by
    intro X hx
    obtain ⟨Y,⟨f,fy⟩,c⟩ := H X hx
    have t := c (pair n 0)
    rw [fy] at t
    exact t
  by_cases h : P n
  · obtain ⟨T,u,t⟩ := h
    obtain ⟨X,hx,eq⟩ := approx F hf S T u
    have d := det (move t X eq) (K X hx).choose_spec
    have hp : P n := ⟨T,u,t⟩
    simp [S,hp] at d
  · obtain ⟨u,t⟩ := K _ (copy (rows F S))
    exact h ⟨S,u,by simpa [S,h] using t⟩

theorem binary : ∃ S : ℕ → Bool, ¬ IsComputable (fun n => if S n then 1 else 0) := by
  classical
  let : Nonempty OracleExpr := ⟨.zero⟩
  obtain ⟨E,he⟩ := exists_surjective_nat OracleExpr
  let P := fun n => ∃ u, EvalUse (E n) (fun _ => 0) n 1 u
  refine ⟨fun n => decide (¬ P n), ?_⟩
  rintro ⟨e,c⟩
  obtain ⟨n,rfl⟩ := he e
  obtain ⟨u,t⟩ := c n
  by_cases h : P n
  · have := det h.choose_spec t
    simp [h] at this
  · exact h ⟨u,by simpa [h] using t⟩

end OMA.Aux_mo_288209

open OMA.Aux_mo_288209

theorem OMA.solution : type_of% @OMA.S_mo_288209.main := by
  obtain ⟨A,B,h,hne,ha,hb⟩ := sep
  refine ⟨⟨?_,?_,?_,?_,?_,fun _ _ => weak⟩, collapse, binary, ⟨A,B,h,hne⟩,
    ⟨Copies A,Copies B,ha,hb,weak h,hne⟩⟩
  · exact fun _ => ⟨.oracle, fun X hx => ⟨X,hx,fun _ => ⟨_, .oracle⟩⟩⟩
  · rintro _ _ _ ⟨e,H⟩ ⟨d,D⟩
    refine ⟨plug d e, fun X hx => ?_⟩
    obtain ⟨Y,hy,c⟩ := D X hx
    obtain ⟨Z,hz,t⟩ := H Y hy
    exact ⟨Z,hz,fun n => sub c (t n).choose_spec⟩
  · exact fun _ X hx => ⟨.oracle,X,hx,fun _ => ⟨_, .oracle⟩⟩
  · intro _ _ _ H D X hx
    obtain ⟨d,Y,hy,c⟩ := D X hx
    obtain ⟨e,Z,hz,t⟩ := H Y hy
    exact ⟨plug d e,Z,hz,fun n => sub c (t n).choose_spec⟩
  · rintro _ _ ⟨e,H⟩
    refine ⟨0,Fin.elim0,.comp e .snd,fun X f hf => ?_⟩
    obtain ⟨Y,hy,c⟩ := H X ⟨f,hf⟩
    refine ⟨Y,hy,fun n => ?_⟩
    have t : EvalUse .snd X (pair 0 n) n 0 := by
      simpa only [right] using (EvalUse.snd (X := X) (x := pair 0 n))
    exact ⟨_, .comp t (c n).choose_spec⟩
