import OMAStatements.S_mo_344446
import Mathlib.Computability.Ackermann

namespace TProof
open OMA.S_mo_344446 hiding ack PrimRec
open Ty Term

private theorem num (n : Nat) : eval (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem sound {τ : Ty} {t u : Term τ} (h : Step t u) : eval t = eval u := by
  induction h with
  | appL x _ ih => exact congrFun ih (eval x)
  | appR f _ ih => exact congrArg (eval f) ih
  | _ => rfl

private theorem liftR {σ τ : Ty} (f : Term (arr σ τ)) {x y : Term σ}
    (h : MultiStep x y) : MultiStep (app f x) (app f y) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.appR f hs) ih

private def Red : {τ : Ty} → Term τ → Prop
  | .nat, t => MultiStep t (numeral (eval t))
  | .arr σ _, f => ∀ x : Term σ, Red x → Red (app f x)

private theorem back {τ : Ty} {t u : Term τ} (h : Step t u) (hu : Red u) : Red t := by
  induction τ with
  | nat =>
    change MultiStep t (numeral (eval t))
    rw [sound h]
    exact .step h hu
  | arr σ τ _ ih => exact fun x hx => ih (.appL x h) (hu x hx)

private theorem backwards {τ : Ty} {t u : Term τ} (h : MultiStep t u) : Red u → Red t := by
  induction h with
  | refl => exact id
  | step hs _ ih => exact fun hu => back hs (ih hu)

private theorem redNum (n : Nat) : Red (numeral n) := by
  change MultiStep (numeral n) (numeral (eval (numeral n)))
  rw [num]
  exact .refl _

private theorem total {τ : Ty} (t : Term τ) : Red t := by
  induction t with
  | zero => exact MultiStep.refl _
  | succ => exact fun x hx => liftR succ hx
  | k => exact fun x hx y _ => back (.kRedex x y) hx
  | s => exact fun f hf g hg x hx => back (.sRedex f g x) (hf x hx _ (hg x hx))
  | app f x hf hx => exact hf x hx
  | recT σ =>
    intro z hz st hst n hn
    have aux (i : Nat) : Red (app (app (app (recT σ) z) st) (numeral i)) := by
      induction i with
      | zero => exact back (.recZero z st) hz
      | succ i ih => exact back (.recSucc z st (numeral i)) (hst _ (redNum i) _ ih)
    exact backwards (liftR _ hn) (aux (eval n))

private theorem norm (t : Term nat) : MultiStep t (numeral (eval t)) := total t

private theorem normApp (f : Term (arr nat nat)) (n : Nat) :
    MultiStep (app f (numeral n)) (numeral (eval f n)) := by
  simpa only [eval, num] using norm (app f (numeral n))

private abbrev N := arr nat nat
private abbrev B := arr nat N

private def ident (σ : Ty) : Term (arr σ σ) := app (app s k) (k (τ := σ))

private def nextRow : Term (arr nat (arr N N)) :=
  app k (app (app s (app (app s (app k (recT nat)))
    (app (app s (ident N)) (app k (numeral 1))))) k)

private def rows : Term B := app (app (recT N) succ) nextRow

private def diag (u : Term B) : Term N := app (app s u) (ident nat)

private theorem rowsLevel : rows.recLevel ≤ 1 := Nat.le_refl 1

private theorem rowsEval (m n : Nat) : eval rows m n = ack m n := by
  induction m generalizing n with
  | zero => rw [ack_zero]; rfl
  | succ m ih =>
    induction n with
    | zero =>
      rw [ack_succ_zero]
      exact ih 1
    | succ n hn =>
      rw [ack_succ_succ, ← hn, ← ih]
      rfl

private theorem same : OMA.S_mo_344446.ack = ack := by
  funext m n
  induction m generalizing n with
  | zero => rw [OMA.S_mo_344446.ack, ack_zero]
  | succ m ih =>
    induction n with
    | zero => rw [OMA.S_mo_344446.ack, ack_succ_zero, ih]
    | succ n hn => rw [OMA.S_mo_344446.ack, ack_succ_succ, hn, ih]

private inductive D {I X : Type} (v : I → X → Nat) :
    (τ : Ty) → (X → InterpTy τ) → Prop where
  | var (i : I) : D v nat (v i)
  | con {τ : Ty} (t : Term τ) (h : t.recLevel ≤ 0) : D v τ (fun _ => eval t)
  | ap {σ τ : Ty} {f : X → InterpTy (arr σ τ)} {x : X → InterpTy σ} :
      D v (arr σ τ) f → D v σ x → D v τ (fun a => f a (x a))

variable {I X : Type} {v : I → X → Nat} {τ : Ty}

private def extend (v : I → X → Nat) : Option I → X × Nat → Nat
  | none => Prod.snd
  | some i => fun p => v i p.1

private theorem weaken {f : X → InterpTy τ} (h : D v τ f) :
    D (extend v) τ (fun p => f p.1) := by
  induction h with
  | var i => exact .var (some i)
  | con t ht => exact .con t ht
  | ap _ _ hf hx => exact .ap hf hx

private theorem abstractD {f : X × Nat → InterpTy τ} (h : D (extend v) τ f) :
    D v (arr nat τ) (fun a n => f (a, n)) := by
  induction h with
  | var i =>
    cases i with
    | none => exact .con (ident nat) (Nat.le_refl 0)
    | some i => exact .ap (.con k (by rfl)) (.var i)
  | con t ht => exact .ap (.con k (by rfl)) (.con t ht)
  | ap _ _ hf hx => exact .ap (.ap (.con s (by rfl)) hf) hx

private theorem close {v : Empty → X → Nat} {f : X → InterpTy τ} (h : D v τ f) :
    ∃ t : Term τ, t.recLevel ≤ 0 ∧ ∀ a, eval t = f a := by
  induction h with
  | var i => exact nomatch i
  | con t ht => exact ⟨t, ht, fun _ => rfl⟩
  | ap _ _ hf hx =>
    obtain ⟨t, ht, et⟩ := hf
    obtain ⟨u, hu, eu⟩ := hx
    refine ⟨app t u, max_le ht hu, fun a => ?_⟩
    rw [eval, et a, eu a]

private theorem consD {m : Nat} {w : X → Fin m → Nat} {a : X → Nat}
    (ha : D v nat a) (hw : ∀ i, D v nat (fun x => w x i)) :
    ∀ i, D v nat (fun x => finCons (a x) (w x) i) := by
  rintro ⟨_ | i, hi⟩
  · exact ha
  · exact hw ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private theorem embed {m : Nat} {g : (Fin m → Nat) → Nat}
    (h : OMA.S_mo_344446.PrimRec m g) :
    ∀ {I X : Type} {v : I → X → Nat} (w : X → Fin m → Nat),
      (∀ i, D v nat (fun x => w x i)) → D v nat (fun x => g (w x)) := by
  induction h with
  | zero => exact fun _ _ => .con zero (Nat.le_refl 0)
  | succ => exact fun _ hw => .ap (.con succ (Nat.le_refl 0)) (hw 0)
  | proj i => exact fun _ hw => hw i
  | @comp m k g fs _ _ ig ifs =>
    intro I X v w hw
    exact ig (fun x i => fs i (w x)) (fun i => ifs i w hw)
  | @prec k base step _ _ ib ist =>
    intro I X v w hw
    let u := fun x => finTail (w x)
    have hu (i : Fin k) : D v nat (fun x => u x i) := hw i.succ
    have hs : D v B (fun x n r => step (finCons n (finCons r (u x)))) := by
      have aux : D (extend (extend v)) nat
          (fun p => step (finCons p.1.2 (finCons p.2 (u p.1.1)))) := by
        apply ist (v := extend (extend v)) (fun p => finCons p.1.2 (finCons p.2 (u p.1.1)))
        exact consD (v := extend (extend v)) (w := fun p => finCons p.2 (u p.1.1)) (.var (some none))
          (consD (v := extend (extend v)) (w := fun p => u p.1.1) (.var none) (fun i => weaken (weaken (hu i))))
      exact abstractD (abstractD aux)
    exact .ap (.ap (.ap (.con (recT nat) (Nat.le_refl 0)) (ib u hu)) hs) (hw 0)

private theorem unary (f : Nat → Nat) (hf : IsPrimRecUnary f) : IsSystemTUnaryAt 0 f := by
  let v : Empty → Unit → Nat := fun i => nomatch i
  have h : D (extend v) nat (fun p => f p.2) :=
    embed hf (fun p : Unit × Nat => fun _ => p.2) (fun _ => .var none)
  obtain ⟨t, ht, et⟩ := close (abstractD h)
  exact ⟨t, ht, congrFun (et ())⟩

private theorem composeBound (a b n : Nat) :
    ack a (ack b n) ≤ ack (a + b + 2) n := by
  calc
    _ ≤ ack (a + b) (ack (a + b + 1) n) :=
      ack_le_ack (by omega) (ack_mono_left _ (by omega))
    _ = ack (a + b + 1) (n + 1) := (ack_succ_succ _ _).symm
    _ ≤ _ := ack_succ_right_le_ack_succ_left _ _

private theorem coord {m : Nat} (v : Fin m → Nat) (i : Fin m) : v i ≤ finSum v := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rcases i with ⟨_ | j, hj⟩
    · exact Nat.le_add_right _ _
    · exact le_trans (ih (finTail v) ⟨j, Nat.lt_of_succ_lt_succ hj⟩) (Nat.le_add_left _ _)

private theorem sumCons {m : Nat} (a : Nat) (w : Fin m → Nat) :
    finSum (finCons a w) = a + finSum w := by
  have h : finTail (finCons a w) = w := by funext i; rfl
  rw [finSum, h]
  rfl

private theorem sumBound {k m : Nat} (fs : Fin m → (Fin k → Nat) → Nat)
    (h : ∀ i, ∃ c, ∀ v, fs i v < ack c (finSum v)) :
    ∃ c, ∀ v, finSum (fun i => fs i v) < ack c (finSum v) := by
  induction m with
  | zero => exact ⟨0, fun v => by rw [finSum, ack_zero]; exact Nat.succ_pos _⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := ih (fun i => fs i.succ) (fun i => h i.succ)
    refine ⟨2 + (a + b) + 2, fun v => ?_⟩
    have h₁ : fs 0 v < ack (a + b) (finSum v) :=
      lt_of_lt_of_le (ha v) (ack_mono_left _ (Nat.le_add_right a b))
    have h₂ : finSum (finTail (fun i => fs i v)) < ack (a + b) (finSum v) :=
      lt_of_lt_of_le (hb v) (ack_mono_left _ (Nat.le_add_left b a))
    apply lt_of_lt_of_le _ (composeBound 2 (a + b) (finSum v))
    rw [ack_two, finSum]
    change fs 0 v + finSum (finTail (fun i => fs i v)) < _
    omega

private theorem dom {k : Nat} {g : (Fin k → Nat) → Nat}
    (h : OMA.S_mo_344446.PrimRec k g) : ∃ c, ∀ v, g v < ack c (finSum v) := by
  induction h with
  | zero => exact ⟨0, fun v => by rw [ack_zero]; exact Nat.succ_pos _⟩
  | succ =>
    refine ⟨1, fun v => ?_⟩
    rw [ack_one]
    exact Nat.succ_lt_succ (Nat.lt_succ_of_le (coord v _))
  | proj i => exact ⟨0, fun v => lt_of_le_of_lt (coord v i) (lt_ack_right _ _)⟩
  | @comp m k g fs _ _ ig ifs =>
    obtain ⟨a, ha⟩ := ig
    obtain ⟨b, hb⟩ := sumBound fs ifs
    refine ⟨a + b + 2, fun v => ?_⟩
    exact lt_of_lt_of_le (ha (fun i => fs i v))
      (le_trans (ack_mono_right a (hb v).le) (composeBound a b _))
  | @prec k base step _ _ ib ist =>
    obtain ⟨a, ha⟩ := ib
    obtain ⟨b, hb⟩ := ist
    let c := a + (b + 2 + 2)
    refine ⟨c + 1, fun v => ?_⟩
    let w := finTail v
    let r : Nat → Nat := Nat.rec (motive := fun _ => Nat) (base w)
      (fun i z => step (finCons i (finCons z w)))
    suffices ∀ n, r n < ack (c + 1) (n + finSum w) from this (v 0)
    intro n
    induction n with
    | zero =>
      rw [Nat.zero_add]
      exact lt_of_lt_of_le (ha w) (ack_mono_left _ (by unfold c; omega))
    | succ n ih =>
      rw [Nat.succ_add, ack_succ_succ]
      have hs := hb (finCons n (finCons (r n) w))
      rw [sumCons, sumCons] at hs
      let y := ack (c + 1) (n + finSum w)
      have hy : n + finSum w < y := lt_ack_right _ _
      have hsum : n + (r n + finSum w) ≤ ack 2 y := by
        rw [ack_two]
        omega
      exact lt_of_lt_of_le hs ((ack_mono_right b hsum).trans
        ((composeBound b 2 y).trans (ack_mono_left y (Nat.le_add_left _ a))))

private theorem separation : ¬ IsPrimRecUnary (fun n => ack n n) := by
  intro h
  obtain ⟨c, hc⟩ := dom h
  exact lt_irrefl (ack c c) (hc (fun _ => c))

private theorem diagonal : IsSystemTUnaryAt 1 (fun n => ack n n) :=
  ⟨diag rows, Nat.le_refl 1, fun n => rowsEval n n⟩

private theorem noEnum :
    ¬ ∃ u : Term B, ∀ f : Nat → Nat, IsSystemTUnary f →
      ∃ e : Nat, ∀ n : Nat, eval u e n = f n := by
  rintro ⟨u, hu⟩
  have hd : IsSystemTUnary (fun n => (eval u n n).succ) :=
    ⟨app (app s (app k succ)) (diag u), fun _ => rfl⟩
  obtain ⟨e, he⟩ := hu _ hd
  exact Nat.ne_of_lt (Nat.lt_succ_self (eval u e e)) (he e)

end TProof

open TProof
open OMA.S_mo_344446 hiding ack PrimRec
open OMA.S_mo_344446.Term

theorem OMA.solution : type_of% @OMA.S_mo_344446.main := by
  rw [same]
  refine ⟨⟨sound, norm, normApp⟩, unary, ⟨⟨rows, rowsLevel, rowsEval⟩, diagonal⟩,
    ⟨fun _ _ h => dom h, separation, ⟨_, diagonal, separation⟩⟩, ?_, noEnum⟩
  intro base step
  let it := app (app (recT N) base) step
  refine ⟨it, fun _ => rfl, fun _ _ => rfl, fun m n => ?_⟩
  simpa only [eval, num] using norm (app (app it (numeral m)) (numeral n))
