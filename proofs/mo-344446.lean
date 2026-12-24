import OMAStatements.S_mo_344446
import Mathlib

-- Problem: mo-344446
-- Upstream: https://mathoverflow.net/questions/344446
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_344446
open OMA.S_mo_344446
open Term

theorem sound {τ} {t u : Term τ} (h : Step t u) : eval t = eval u := by
  induction h with
  | appL _ _ ih | appR _ _ ih => simp only [eval, ih]
  | _ => rfl

theorem num (n) : eval (numeral n) = n := by
  induction n <;> simp_all [numeral, eval]

theorem right {σ τ} (f : Term (.arr σ τ)) {x y : Term σ} (h : MultiStep x y) :
    MultiStep (app f x) (app f y) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.appR _ h) ih

def Good : {τ : Ty} → Term τ → Prop
  | .nat, t => MultiStep t (numeral (eval t))
  | .arr σ _, t => ∀ x : Term σ, Good x → Good (app t x)

theorem back {τ} {t u : Term τ} (h : Step t u) (hu : Good u) : Good t := by
  induction τ with
  | nat =>
    rw [Good, sound h]
    exact .step h hu
  | arr σ τ _ ih =>
    rw [Good] at hu ⊢
    exact fun x hx => ih (.appL x h) (hu x hx)

theorem numeralGood (n) : Good (numeral n) := by
  rw [Good, num]
  exact .refl _

theorem total {τ} (t : Term τ) : Good t := by
  induction t with
  | zero => exact MultiStep.refl _
  | succ =>
    rw [Good]
    intro x hx
    rw [Good, eval, eval, numeral]
    exact right _ hx
  | k =>
    simp only [Good]
    intro x hx y _
    exact back (.kRedex x y) hx
  | s =>
    simp only [Good]
    intro f hf g hg x hx
    exact back (.sRedex f g x) (hf x hx _ (hg x hx))
  | app f x hf hx =>
    rw [Good] at hf
    exact hf x hx
  | recT σ =>
    rw [Good]
    intro z hz
    rw [Good]
    intro st hs
    rw [Good]
    intro x hx
    let r := app (app (recT σ) z) st
    have hn (n) : Good (app r (numeral n)) := by
      induction n with
      | zero => exact back (.recZero z st) hz
      | succ n ih =>
        simp only [Good] at hs
        exact back (.recSucc z st _) (hs _ (numeralGood n) _ ih)
    rw [Good] at hx
    have lift {a b : Term .nat} (h : MultiStep a b) :
        Good (app r b) → Good (app r a) := by
      induction h with
      | refl => exact id
      | step h _ ih => exact fun hb => back (.appR r h) (ih hb)
    exact lift hx (hn _)

theorem groundNorm (t : Term .nat) : MultiStep t (numeral (eval t)) := total t

inductive Ctx where
  | nil
  | ext (Γ : Ctx) (σ : Ty)

abbrev Env : Ctx → Type
  | .nil => Unit
  | .ext Γ σ => Env Γ × InterpTy σ

def R (l : Nat) : (Γ : Ctx) → (τ : Ty) → (Env Γ → InterpTy τ) → Prop
  | .nil, τ, f => ∃ t : Term τ, t.recLevel ≤ l ∧ eval t = f ()
  | .ext Γ σ, τ, f => R l Γ (.arr σ τ) (fun e x => f (e,x))

variable {l : Nat} {Γ : Ctx} {σ τ : Ty}

theorem con (t : Term τ) (h : t.recLevel ≤ l) : R l Γ τ (fun _ => eval t) := by
  induction Γ generalizing τ with
  | nil => exact ⟨t,h,rfl⟩
  | ext Γ σ ih =>
    rw [R]
    exact ih (app (k (τ := σ)) t) (by simpa [recLevel] using h)

theorem ap {f : Env Γ → InterpTy (.arr σ τ)} {x : Env Γ → InterpTy σ}
    (hf : R l Γ (.arr σ τ) f) (hx : R l Γ σ x) :
    R l Γ τ (fun e => f e (x e)) := by
  induction Γ generalizing σ τ with
  | nil =>
    obtain ⟨a,ha,ea⟩ := hf
    obtain ⟨b,hb,eb⟩ := hx
    exact ⟨app a b, by simp [recLevel,ha,hb], by simp only [eval,ea,eb]⟩
  | ext Γ ρ ih =>
    rw [R] at hf hx ⊢
    exact ih (ih (con (s (ρ := ρ) (σ := σ) (τ := τ)) (by simp [recLevel])) hf) hx

theorem wk {x : Env Γ → InterpTy τ} (h : R l Γ τ x) :
    R l (.ext Γ σ) τ (fun e => x e.1) := by
  rw [R]
  exact ap (con (k (σ := τ) (τ := σ)) (by simp [recLevel])) h

theorem varR : R l (.ext Γ σ) σ (fun e => e.2) := by
  rw [R]
  exact ap (ap (con (s (ρ := σ) (σ := .arr σ σ) (τ := σ)) (by simp [recLevel]))
    (con k (by simp [recLevel]))) (con k (by simp [recLevel]))

theorem embed {a} {g} (h : PrimRec a g) :
    ∀ (Δ : Ctx) (v : Env Δ → Fin a → Nat), (∀ i, R 0 Δ .nat (fun e => v e i)) →
      R 0 Δ .nat (fun e => g (v e)) := by
  induction h with
  | zero => exact fun _ _ _ => con zero (by simp [recLevel])
  | succ => exact fun _ _ hv => ap (con succ (by simp [recLevel])) (hv 0)
  | proj i => exact fun _ _ hv => hv i
  | comp _ _ hg hf =>
    intro Δ v hv
    exact hg Δ (fun e j => _ ) (fun j => hf j Δ v hv)
  | @prec a b st _ _ hb hs =>
    intro Δ v hv
    have rb := hb Δ (fun e => finTail (v e)) (fun i => hv i.succ)
    have rs : R 0 Δ (.arr .nat (.arr .nat .nat))
        (fun e n y => st (finCons n (finCons y (finTail (v e))))) := by
      change R 0 ((Δ.ext .nat).ext .nat) .nat
        (fun e => st (finCons e.1.2 (finCons e.2 (finTail (v e.1.1)))))
      apply hs
      intro i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun p => ?_) j) i
      · exact wk varR
      · exact varR
      · exact wk (wk (hv p.succ))
    exact ap (ap (ap (con (recT .nat) (by simp [recLevel, Ty.level])) rb) rs) (hv 0)

abbrev N := Ty.arr .nat .nat
abbrev A := OMA.S_mo_344446.ack

def advance (_ : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (f 1) (fun _ y => f y) n

theorem ackTerm : ∃ t : Term (.arr .nat N), t.recLevel ≤ 1 ∧ eval t = A := by
  have hr : R 1 .nil (.arr .nat (.arr N N)) (fun _ => advance) := by
    let Δ := (Ctx.nil.ext .nat).ext N
    have hf : R 1 Δ N (fun e => e.2) := varR
    have hb := ap hf (con (app succ zero) (by simp [recLevel]))
    have hs : R 1 Δ (.arr .nat N) (fun e _ => e.2) := by
      exact wk (σ := .nat) hf
    exact ap (ap (con (recT .nat) (Γ := Δ) (by simp [recLevel, Ty.level])) hb) hs
  have h := ap (ap (con (recT N) (Γ := .nil) (l := 1)
    (by simp [recLevel, Ty.level])) (con succ (by simp [recLevel]))) hr
  obtain ⟨t,ht,et⟩ := h
  refine ⟨t, ht, et.trans ?_⟩
  change (fun m => Nat.rec (motive := fun _ => Nat → Nat) Nat.succ advance m) = A
  funext m
  induction m with
  | zero =>
    funext n
    simp [A, OMA.S_mo_344446.ack]
  | succ m ih =>
    funext n
    simp only [ih]
    induction n with
    | zero => rw [A, OMA.S_mo_344446.ack]; rfl
    | succ n hn =>
      change A m (advance m (A m) n) = _
      rw [hn]
      exact (OMA.S_mo_344446.ack.eq_3 _ _).symm

theorem diag (t : Term (.arr .nat N)) (ht : t.recLevel ≤ l) :
    IsSystemTUnaryAt l (fun n => eval t n n) := by
  have x : R l (.ext .nil .nat) .nat (fun e => e.2) := varR
  obtain ⟨u,hu,eu⟩ := ap (ap (con t ht) x) x
  exact ⟨u,hu,fun n => congrFun eu n⟩

theorem same (m n : Nat) : A m n = _root_.ack m n := by
  unfold A
  induction m generalizing n with
  | zero => rw [OMA.S_mo_344446.ack, ack_zero]
  | succ m ih =>
    induction n with
    | zero => rw [OMA.S_mo_344446.ack, ack_succ_zero, ih]
    | succ n hn => rw [OMA.S_mo_344446.ack, ack_succ_succ, ih, hn]

theorem bound {a} {g} (h : PrimRec a g) :
    ∃ c, ∀ n (v : Fin a → Nat), (∀ i, v i ≤ n) → g v < _root_.ack c n := by
  induction h with
  | zero => exact ⟨0,fun n _ _ => ack_pos _ n⟩
  | succ =>
    refine ⟨1,fun n v hv => ?_⟩
    rw [ack_one]
    exact Nat.succ_lt_succ (Nat.lt_succ_of_le (hv _))
  | proj i => exact ⟨0,fun n _ hv => lt_of_le_of_lt (hv i) (lt_ack_right _ n)⟩
  | @comp m a g fs _ _ hg hf =>
    obtain ⟨c,hc⟩ := hg
    choose d hd using hf
    let D := Finset.univ.sup d
    refine ⟨max c D + 2,fun n v hv => ?_⟩
    apply lt_trans _ (ack_ack_lt_ack_max_add_two c D n)
    apply hc
    intro i
    exact (hd i n v hv).le.trans (ack_mono_left n (Finset.le_sup (Finset.mem_univ i)))
  | @prec a b st _ _ hb hs =>
    obtain ⟨c,hc⟩ := hb
    obtain ⟨d,hd⟩ := hs
    let C := max c d
    refine ⟨max (C+1) 2 + 2,fun n v hv => ?_⟩
    let w := finTail v
    let F (i : Nat) : Nat := Nat.rec (b w) (fun j y => st (finCons j (finCons y w))) i
    have hw (i) : w i ≤ n := hv i.succ
    have hF (i : Nat) : F i < _root_.ack (C+1) (n+i) := by
      induction i with
      | zero =>
        exact lt_of_lt_of_le (hc n w hw) (ack_mono_left n (by unfold C; omega))
      | succ i ih =>
        rw [← Nat.add_assoc, ack_succ_succ]
        apply lt_of_lt_of_le _ (ack_mono_left _ (show d ≤ C from le_max_right _ _))
        change st (finCons i (finCons (F i) w)) < _
        apply hd
        have hn := lt_ack_right (C+1) (n+i)
        intro j
        refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun p => ?_) u) j
        · change i ≤ _
          omega
        · exact ih.le
        · exact (hw p).trans (by omega)
    apply lt_trans _ (ack_ack_lt_ack_max_add_two (C+1) 2 n)
    apply lt_of_lt_of_le (hF (v 0))
    apply ack_mono_right
    rw [ack_two]
    have := hv 0
    omega

theorem coord {a} (v : Fin a → Nat) (i : Fin a) : v i ≤ finSum v := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    rw [finSum]
    refine Fin.cases (Nat.le_add_right _ _) (fun j => ?_) i
    exact (ih (finTail v) j).trans (Nat.le_add_left _ _)

theorem dom (a) (g) (h : PrimRec a g) : ∃ c, ∀ v, g v < A c (finSum v) := by
  obtain ⟨c,hc⟩ := bound h
  refine ⟨c,fun v => ?_⟩
  rw [same]
  exact hc _ v (coord v)

theorem sep : ¬ IsPrimRecUnary (fun n => A n n) := by
  intro h
  obtain ⟨c,hc⟩ := dom _ _ h
  have hh := hc (fun _ => c)
  simp [finSum] at hh

theorem binaryNorm (t : Term (.arr .nat N)) (m n : Nat) :
    MultiStep (app (app t (numeral m)) (numeral n)) (numeral (eval t m n)) := by
  simpa only [eval, num] using groundNorm (app (app t (numeral m)) (numeral n))

theorem diagonalize (u : Term (.arr .nat N)) :
    IsSystemTUnary (fun n => Nat.succ (eval u n n)) := by
  have x : R u.recLevel (.ext .nil .nat) .nat (fun e => e.2) := varR
  obtain ⟨t,_,et⟩ := ap (con succ (by simp [recLevel])) (ap (ap (con u le_rfl) x) x)
  exact ⟨t, fun n => congrFun et n⟩

end OMA.Aux_mo_344446

open OMA.S_mo_344446 OMA.Aux_mo_344446

theorem OMA.solution : type_of% @OMA.S_mo_344446.main := by
  obtain ⟨t,ht,et⟩ := ackTerm
  have hd := diag t ht
  rw [et] at hd
  refine ⟨⟨fun h => sound h, groundNorm, ?_⟩, ?_, ⟨⟨t,ht,?_⟩,hd⟩,
    ⟨dom,sep,⟨_,hd,sep⟩⟩, ?_, ?_⟩
  · intro f n
    simpa only [eval, num] using groundNorm (.app f (numeral n))
  · intro f h
    obtain ⟨u,hu,eu⟩ := embed h (.ext .nil .nat) (fun e _ => e.2) (fun _ => varR)
    exact ⟨u,hu,fun n => congrFun eu n⟩
  · rw [et]
    exact fun _ _ => rfl
  · intro b st
    exact ⟨.app (.app (.recT N) b) st, fun _ => rfl, fun _ _ => rfl, binaryNorm _⟩
  · rintro ⟨u,hu⟩
    obtain ⟨e,he⟩ := hu _ (diagonalize u)
    exact Nat.ne_of_lt (Nat.lt_succ_self _) (he e)
