import OMAStatements.S_mo_315525
import Mathlib

-- Problem: mo-315525
-- Upstream: https://mathoverflow.net/questions/315525
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P315525
open OMA.S_mo_315525

instance instZ (α : Type) : Zero (F2Span α) := ⟨F2Span.zero⟩
instance instA (α : Type) : Add (F2Span α) := ⟨F2Span.add⟩
instance instN (α : Type) : Neg (F2Span α) := ⟨id⟩
instance instG (α : Type) : AddCommGroup (F2Span α) where
  add_assoc := (F2Span.toVec α).add_assoc
  zero_add := (F2Span.toVec α).zero_add
  add_zero := fun x => ((F2Span.toVec α).add_comm x _).trans ((F2Span.toVec α).zero_add x)
  add_comm := (F2Span.toVec α).add_comm
  neg_add_cancel := (F2Span.toVec α).add_self
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem add_def {α : Type} (x y : F2Span α) : F2Span.add x y = x + y := rfl
theorem zero_def {α : Type} : (F2Span.zero : F2Span α) = 0 := rfl
theorem self {α : Type} (x : F2Span α) : x + x = 0 := (F2Span.toVec α).add_self x

noncomputable instance instM (α : Type) : Module (ZMod 2) (F2Span α) :=
  AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact self x)

theorem to2 {α : Type} {x y : F2Span α} (h : (1 : ZMod 2) • x = (1 : ZMod 2) • y) : x = y := by
  simpa only [one_smul] using h

theorem eq_of {α : Type} {x y : F2Span α} (h : x + y = 0) : x = y := by
  have : x = (x + y) + y := by rw [add_assoc, self, add_zero]
  rw [this, h, zero_add]

theorem ind {α : Type} {P : F2Span α → Prop} (h0 : P 0) (h1 : ∀ a, P (F2Span.single a))
    (h2 : ∀ x y, P x → P y → P (x + y)) (x : F2Span α) : P x := by
  induction x using Quot.ind with | _ e =>
  induction e with
  | zero => exact h0
  | single a => exact h1 a
  | add a b iha ihb => exact h2 _ _ iha ihb

section
variable {α β γ δ : Type}

theorem bind_add (u v : F2Span α) (f : α → F2Span β) :
    F2Span.bind (u + v) f = F2Span.bind u f + F2Span.bind v f :=
  (F2Span.lift (F2Span.toVec β) f).map_add u v
theorem bind_zero (f : α → F2Span β) : F2Span.bind 0 f = 0 := rfl
theorem bind_single (a : α) (f : α → F2Span β) : F2Span.bind (F2Span.single a) f = f a := rfl
theorem bind_fadd (s : F2Span α) (f g : α → F2Span β) :
    F2Span.bind s (fun a => f a + g a) = F2Span.bind s f + F2Span.bind s g := by
  induction s using ind with
  | h0 => simp [bind_zero]
  | h1 a => rfl
  | h2 x y hx hy => rw [bind_add, bind_add, bind_add, hx, hy]; abel
theorem bind_fzero (s : F2Span α) : F2Span.bind s (fun _ => (0 : F2Span β)) = 0 := by
  induction s using ind with
  | h0 => rfl
  | h1 a => rfl
  | h2 x y hx hy => rw [bind_add, hx, hy, add_zero]
theorem bind_bind (s : F2Span α) (f : α → F2Span β) (g : β → F2Span γ) :
    F2Span.bind (F2Span.bind s f) g = F2Span.bind s (fun a => F2Span.bind (f a) g) := by
  induction s using ind with
  | h0 => rfl
  | h1 a => rfl
  | h2 x y hx hy => rw [bind_add, bind_add, bind_add, hx, hy]

theorem core :
    (∀ (α : Type) (x y : F2Span α), F2Span.add x y = x + y) ∧
    (∀ (α : Type), (F2Span.zero : F2Span α) = 0) ∧
    (∀ (α β : Type) (u v : F2Span α) (f : α → F2Span β),
      F2Span.bind (u + v) f = F2Span.bind u f + F2Span.bind v f) ∧
    (∀ (α β : Type) (f : α → F2Span β), F2Span.bind 0 f = 0) ∧
    (∀ (α β : Type) (a : α) (f : α → F2Span β), F2Span.bind (F2Span.single a) f = f a) ∧
    (∀ (α β : Type) (s : F2Span α) (f g : α → F2Span β),
      F2Span.bind s (fun a => f a + g a) = F2Span.bind s f + F2Span.bind s g) ∧
    (∀ (α β : Type) (s : F2Span α), F2Span.bind s (fun _ => (0 : F2Span β)) = 0) ∧
    (∀ (α β γ : Type) (s : F2Span α) (f : α → F2Span β) (g : β → F2Span γ),
      F2Span.bind (F2Span.bind s f) g = F2Span.bind s (fun a => F2Span.bind (f a) g)) ∧
    (∀ (α : Type) (x : F2Span α), x + 0 = x) ∧
    (∀ (α : Type) (x : F2Span α), 0 + x = x) :=
  ⟨fun _ => add_def, fun _ => zero_def, fun _ _ => bind_add, fun _ _ => bind_zero,
   fun _ _ => bind_single, fun _ _ => bind_fadd, fun _ _ => bind_fzero, fun _ _ _ => bind_bind,
   fun _ => add_zero, fun _ => zero_add⟩

theorem bind_comm (s : F2Span α) (t : F2Span β) (f : α → β → F2Span γ) :
    F2Span.bind s (fun a => F2Span.bind t (fun b => f a b)) =
    F2Span.bind t (fun b => F2Span.bind s (fun a => f a b)) := by
  induction s using ind with
  | h0 => simp only [bind_zero, bind_fzero]
  | h1 a => rfl
  | h2 x y hx hy => simp only [bind_add, bind_fadd, hx, hy]
theorem bind_pure (s : F2Span α) : F2Span.bind s F2Span.single = s := by
  induction s using ind with
  | h0 => rfl
  | h1 a => rfl
  | h2 x y hx hy => rw [bind_add, hx, hy]

/-- sum over splits -/
def sg (xs : List α) (g : List α → List α → F2Span β) : F2Span β :=
  F2Span.sumList ((listSplits xs).map fun p => g p.1 p.2)

theorem sg_nil (g : List α → List α → F2Span β) : sg [] g = g [] [] := add_zero (g [] [])
theorem sg_cons (a : α) (xs : List α) (g : List α → List α → F2Span β) :
    sg (a :: xs) g = g [] (a :: xs) + sg xs (fun u v => g (a :: u) v) := by
  simp only [sg, listSplits, List.map_cons, List.map_map, F2Span.sumList, List.foldr_cons]
  rfl
theorem sg_add (xs : List α) (g h : List α → List α → F2Span β) :
    sg xs (fun u v => g u v + h u v) = sg xs g + sg xs h := by
  induction xs generalizing g h with
  | nil => simp only [sg_nil]
  | cons a xs ih => simp only [sg_cons, ih]; abel
theorem sg_zero (xs : List α) : sg xs (fun _ _ => (0 : F2Span β)) = 0 := by
  induction xs with
  | nil => simp only [sg_nil]
  | cons a xs ih => simp only [sg_cons, ih, add_zero]
theorem bind_sg (xs : List α) (g : List α → List α → F2Span β) (h : β → F2Span γ) :
    F2Span.bind (sg xs g) h = sg xs (fun u v => F2Span.bind (g u v) h) := by
  induction xs generalizing g with
  | nil => simp only [sg_nil]
  | cons a xs ih => simp only [sg_cons, ih, bind_add]
theorem bind_fsg (s : F2Span δ) (xs : List α) (g : δ → List α → List α → F2Span β) :
    F2Span.bind s (fun a => sg xs (fun u v => g a u v)) =
      sg xs (fun u v => F2Span.bind s (fun a => g a u v)) := by
  induction xs generalizing g with
  | nil => simp only [sg_nil]
  | cons a xs ih => simp only [sg_cons, ih, bind_fadd]
theorem sg_comm (xs : List α) (ys : List δ) (g : List α → List α → List δ → List δ → F2Span β) :
    sg xs (fun u v => sg ys (fun s t => g u v s t)) =
      sg ys (fun s t => sg xs (fun u v => g u v s t)) := by
  induction xs generalizing g with
  | nil => simp only [sg_nil]
  | cons a xs ih => simp only [sg_cons, ih, sg_add]
theorem coassoc (xs : List α) (g : List α → List α → List α → F2Span β) :
    sg xs (fun w t => sg w (fun u s => g u s t)) =
      sg xs (fun u v => sg v (fun s t => g u s t)) := by
  induction xs generalizing g with
  | nil => simp only [sg_nil]
  | cons a xs ih => simp only [sg_cons, sg_nil, ih, sg_add]; abel
theorem sg_congr (xs : List α) (g h : List α → List α → F2Span β)
    (H : ∀ u v, u ++ v = xs → g u v = h u v) : sg xs g = sg xs h := by
  induction xs generalizing g h with
  | nil => simp only [sg_nil]; exact H _ _ rfl
  | cons a xs ih =>
    simp only [sg_cons]
    rw [H [] (a :: xs) rfl, ih _ _ (fun u v huv => H (a :: u) v (by simp [huv]))]
theorem sg_first (xs : List α) (g : List α → List α → F2Span β)
    (H : ∀ a u v, g (a :: u) v = 0) : sg xs g = g [] xs := by
  cases xs with
  | nil => exact sg_nil g
  | cons a xs => simp only [sg_cons, H, sg_zero, add_zero]
theorem sg_last (xs : List α) (g : List α → List α → F2Span β)
    (H : ∀ u a v, g u (a :: v) = 0) : sg xs g = g xs [] := by
  induction xs generalizing g with
  | nil => exact sg_nil g
  | cons a xs ih => rw [sg_cons, H, zero_add, ih]; intro u b v; exact H _ _ _

theorem sl_append (l k : List (F2Span α)) :
    F2Span.sumList (l ++ k) = F2Span.sumList l + F2Span.sumList k := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons a l ih =>
    change a + F2Span.sumList (l ++ k) = a + F2Span.sumList l + F2Span.sumList k
    rw [ih, add_assoc]
theorem sl_flat (l : List δ) (g : δ → List (F2Span α)) :
    F2Span.sumList (l.flatMap g) = F2Span.sumList (l.map fun x => F2Span.sumList (g x)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, sl_append, ih]; rfl
theorem bind_sl (l : List δ) (g : δ → F2Span α) (h : α → F2Span β) :
    F2Span.bind (F2Span.sumList (l.map g)) h =
      F2Span.sumList (l.map fun x => F2Span.bind (g x) h) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change F2Span.bind (g a + F2Span.sumList (l.map g)) h = F2Span.bind (g a) h + _
    rw [bind_add, ih]; rfl

theorem ne_sg (xs : List α) (g : List α → List α → F2Span β) (h1 : ∀ v, g [] v = 0)
    (h2 : ∀ u, g u [] = 0) :
    F2Span.sumList ((listNonEmptySplits xs).map fun p => g p.1 p.2) = sg xs g := by
  cases xs with
  | nil => rw [sg_nil, h1]; rfl
  | cons a xs =>
    rw [sg_cons, h1, zero_add]
    clear h1
    induction xs generalizing a g with
    | nil => rw [sg_nil, h2]; rfl
    | cons b xs ih =>
      rw [sg_cons, ← ih (a := b) (g := fun u v => g (a :: u) v) (h2 := fun u => h2 _)]
      simp only [listNonEmptySplits, List.map_cons, List.map_map, F2Span.sumList, List.foldr_cons]
      rfl

/-! bar differential -/
variable (A : DGAlg α)

theorem coder_d (xs : List α) (g : List α → List α → F2Span β) :
    F2Span.bind (A.dOnList xs) (fun ys => sg ys g) =
    sg xs (fun u v => F2Span.bind (A.dOnList u) (fun u' => g u' v) +
      F2Span.bind (A.dOnList v) (fun v' => g u v')) := by
  induction xs generalizing g with
  | nil => simp only [sg_nil, DGAlg.dOnList, core]
  | cons a xs ih =>
    simp only [sg_cons, DGAlg.dOnList, core, ih, bind_fsg, sg_add]
    abel
theorem coder_m (xs : List α) (g : List α → List α → F2Span β) :
    F2Span.bind (A.mulOnList xs) (fun ys => sg ys g) =
    sg xs (fun u v => F2Span.bind (A.mulOnList u) (fun u' => g u' v) +
      F2Span.bind (A.mulOnList v) (fun v' => g u v')) := by
  induction xs generalizing g with
  | nil => simp only [sg_nil, DGAlg.mulOnList, core]
  | cons a xs ih =>
    cases xs with
    | nil => simp only [sg_cons, sg_nil, DGAlg.mulOnList, core]
    | cons b xs =>
      have h := ih (fun u v => g (a :: u) v)
      simp only [sg_cons, sg_add, DGAlg.mulOnList, core] at h
      simp only [sg_cons, DGAlg.mulOnList, core, h, bind_fsg, sg_add]
      abel
theorem coder (xs : List α) (g : List α → List α → F2Span β) :
    F2Span.bind (A.barIntDiff xs) (fun ys => sg ys g) =
    sg xs (fun u v => F2Span.bind (A.barIntDiff u) (fun u' => g u' v)) +
      sg xs (fun u v => F2Span.bind (A.barIntDiff v) (fun v' => g u v')) := by
  simp only [DGAlg.barIntDiff, core, coder_d, coder_m, sg_add]
  abel

theorem bindD_congr (xs : List α) (h h' : List α → F2Span β)
    (H : ∀ a ys, h (a :: ys) = h' (a :: ys)) :
    F2Span.bind (A.barIntDiff xs) h = F2Span.bind (A.barIntDiff xs) h' := by
  match xs with
  | [] => rfl
  | [a] => simp only [DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core, H]
  | a :: b :: xs => simp only [DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core, H]

theorem d_len (xs : List α) (h : List α → F2Span β)
    (H : ∀ ys, xs.length ≤ ys.length + 1 → h ys = 0) : F2Span.bind (A.dOnList xs) h = 0 := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih =>
    simp only [DGAlg.dOnList, core]
    rw [ih (fun ys => h (a :: ys)) (fun ys hy => H _ (by simp; omega))]
    have h2 : ∀ a', h (a' :: xs) = 0 := fun a' => H _ (by simp)
    simp only [h2, core]
theorem m_len (xs : List α) (h : List α → F2Span β)
    (H : ∀ ys, xs.length ≤ ys.length + 1 → h ys = 0) : F2Span.bind (A.mulOnList xs) h = 0 := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [DGAlg.mulOnList, core]
      rw [ih (fun ys => h (a :: ys)) (fun ys hy => H _ (by simp at hy ⊢; omega))]
      have h2 : ∀ a', h (a' :: xs) = 0 := fun a' => H _ (by simp)
      simp only [h2, core]
theorem D_len (xs : List α) (h : List α → F2Span β)
    (H : ∀ ys, xs.length ≤ ys.length + 1 → h ys = 0) : F2Span.bind (A.barIntDiff xs) h = 0 := by
  simp only [DGAlg.barIntDiff, core, d_len A xs h H, m_len A xs h H]

theorem dd (xs : List α) : F2Span.bind (A.dOnList xs) A.dOnList = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h1 := congrArg (fun s => F2Span.bind s (fun a' => F2Span.single (a' :: xs))) (A.d_sq a)
    have h2 := congrArg (fun s => F2Span.bind s (fun x => F2Span.single (a :: x))) ih
    simp only [core] at h1 h2
    simp only [DGAlg.dOnList, core, h1, h2]
    rw [bind_comm, self]
theorem dm (xs : List α) : F2Span.bind (A.dOnList xs) A.mulOnList +
    F2Span.bind (A.mulOnList xs) A.dOnList = 0 := by
  induction xs with
  | nil => simp only [DGAlg.dOnList, DGAlg.mulOnList, core]
  | cons a xs ih =>
    cases xs with
    | nil => simp only [DGAlg.dOnList, DGAlg.mulOnList, core]
    | cons b xs =>
      have h1 := congrArg (fun s => F2Span.bind s (fun a' => F2Span.single (a' :: xs))) (A.leibniz a b)
      have h2 := congrArg (fun s => F2Span.bind s (fun x => F2Span.single (a :: x))) ih
      simp only [DGAlg.dOnList, DGAlg.mulOnList, core] at h1 h2
      simp only [DGAlg.dOnList, DGAlg.mulOnList, core, h1]
      rw [bind_comm (A.mul a b), bind_comm (A.d a) (A.mulOnList (b :: xs))]
      linear_combination (norm := (apply to2; match_scalars <;> decide)) h2
theorem mm (xs : List α) : F2Span.bind (A.mulOnList xs) A.mulOnList = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    match xs with
    | [] => rfl
    | [b] => simp only [DGAlg.mulOnList, core]
    | b :: c :: xs =>
      have h1 := congrArg (fun s => F2Span.bind s (fun a' => F2Span.single (a' :: xs))) (A.mul_assoc a b c)
      have h2 := congrArg (fun s => F2Span.bind s (fun x => F2Span.single (a :: x))) ih
      simp only [DGAlg.mulOnList, core] at h1 h2
      simp only [DGAlg.mulOnList, core, h1]
      rw [bind_comm (A.mul a b)]
      linear_combination (norm := (apply to2; match_scalars <;> decide)) h2
theorem DD (xs : List α) : F2Span.bind (A.barIntDiff xs) A.barIntDiff = 0 := by
  have h := dm A xs
  change F2Span.bind (A.dOnList xs + A.mulOnList xs) (fun x => A.dOnList x + A.mulOnList x) = 0
  rw [bind_add, bind_fadd, bind_fadd, dd, mm, zero_add, add_zero, h]
end

section
variable {α β μ ν : Type} {A : DGAlg α}

theorem L_ainf (N : LeftAInfMod A ν) (xs : List α) (y : ν) :
    sg xs (fun u v => F2Span.bind (N.act v y) (fun y' => N.act u y')) +
      F2Span.bind (A.barIntDiff xs) (fun xs' => N.act xs' y) = 0 := N.ainf_eq xs y

def BB (b : List α → μ → List α → F2Span μ) (zs : List α) (t : BarBasis α μ ν) :
    F2Span (BarBasis α μ ν) :=
  sg t.2.1 (fun u v => F2Span.bind (b zs t.1 u) (fun m' => F2Span.single (m', v, t.2.2)))
def EE (A : DGAlg α) (act : List α → ν → F2Span ν) (t : BarBasis α μ ν) :
    F2Span (BarBasis α μ ν) :=
  sg t.2.1 (fun u v => F2Span.bind (act v t.2.2) (fun y' => F2Span.single (t.1, u, y'))) +
    F2Span.bind (A.barIntDiff t.2.1) (fun xs' => F2Span.single (t.1, xs', t.2.2))

theorem EE_sq (N : LeftAInfMod A ν) (t : BarBasis α μ ν) :
    F2Span.bind (EE A N.act t) (fun t' => EE A N.act t') = 0 := by
  obtain ⟨m, xs, y⟩ := t
  have hD : F2Span.bind (A.barIntDiff xs) (fun ys => F2Span.bind (A.barIntDiff ys)
      (fun zs => (F2Span.single (m, zs, y) : F2Span (BarBasis α μ ν)))) = 0 := by
    rw [← bind_bind]
    exact congrArg (fun s => F2Span.bind s _) (DD A xs)
  have hc : sg xs (fun u v => F2Span.bind (N.act v y) (fun y' => F2Span.bind (A.barIntDiff u)
        (fun u' => (F2Span.single (m, u', y') : F2Span (BarBasis α μ ν))))) =
      sg xs (fun u v => F2Span.bind (A.barIntDiff u) (fun u' => F2Span.bind (N.act v y)
        (fun y' => F2Span.single (m, u', y')))) :=
    sg_congr _ _ _ fun u v _ => bind_comm _ _ _
  have h1 : sg xs (fun s r => sg r (fun t v => F2Span.bind (N.act v y) (fun y' =>
        F2Span.bind (N.act t y') (fun y'' =>
          (F2Span.single (m, s, y'') : F2Span (BarBasis α μ ν)))))) +
      sg xs (fun s r => F2Span.bind (A.barIntDiff r) (fun r' => F2Span.bind (N.act r' y)
        (fun y' => F2Span.single (m, s, y')))) = 0 := by
    rw [← sg_add, ← sg_zero xs]
    refine sg_congr _ _ _ fun s r _ => ?_
    have h := congrArg (fun q => F2Span.bind q (fun y' =>
      (F2Span.single (m, s, y') : F2Span (BarBasis α μ ν)))) (L_ainf N r y)
    simpa only [core, bind_sg] using h
  simp only [EE, core, bind_sg, bind_fsg, coder, sg_add]
  rw [coassoc, hc, hD]
  linear_combination (norm := (apply to2; match_scalars <;> decide)) h1

theorem BE (b : List α → μ → List α → F2Span μ) (N : LeftAInfMod A ν) (zs : List α)
    (m : μ) (xs : List α) (y : ν) :
    F2Span.bind (BB b zs (m, xs, y)) (fun t' => EE A N.act t') +
      F2Span.bind (EE A N.act (m, xs, y)) (fun t' => BB b zs t') =
    sg xs (fun w r => F2Span.bind (A.barIntDiff w) (fun w' => F2Span.bind (b zs m w')
      (fun m' => F2Span.single (m', r, y)))) := by
  have h1 : sg xs (fun u v => sg v (fun s t => F2Span.bind (b zs m u) (fun m' =>
        F2Span.bind (N.act t y) (fun y' =>
          (F2Span.single (m', s, y') : F2Span (BarBasis α μ ν)))))) =
      sg xs (fun w t => sg w (fun u s => F2Span.bind (N.act t y) (fun y' =>
        F2Span.bind (b zs m u) (fun m' => F2Span.single (m', s, y'))))) := by
    rw [coassoc]
    exact sg_congr _ _ _ fun u v _ => sg_congr _ _ _ fun s t _ => bind_comm _ _ _
  have h2 : sg xs (fun u v => F2Span.bind (b zs m u) (fun m' => F2Span.bind (A.barIntDiff v)
        (fun v' => (F2Span.single (m', v', y) : F2Span (BarBasis α μ ν))))) =
      sg xs (fun u v => F2Span.bind (A.barIntDiff v) (fun v' => F2Span.bind (b zs m u)
        (fun m' => F2Span.single (m', v', y)))) :=
    sg_congr _ _ _ fun u v _ => bind_comm _ _ _
  simp only [EE, BB, core, bind_sg, bind_fsg, coder, sg_add]
  rw [h1, h2]
  apply to2; match_scalars <;> decide

def QQ (e : F2Span β) : List α → F2Span β
  | [] => e
  | _ :: _ => 0

theorem bar_ainf (b : List α → μ → List α → F2Span μ)
    (hb : ∀ zs m w, sg zs (fun p q => sg w (fun u s =>
        F2Span.bind (b q m u) (fun m' => b p m' s))) +
      F2Span.bind (A.barIntDiff zs) (fun zs' => b zs' m w) +
      F2Span.bind (A.barIntDiff w) (fun w' => b zs m w') = 0)
    (N : LeftAInfMod A ν) (L : List α → BarBasis α μ ν → F2Span (BarBasis α μ ν))
    (h0 : ∀ t, L [] t = BB b [] t + EE A N.act t)
    (h1 : ∀ a zs t, L (a :: zs) t = BB b (a :: zs) t) (zs : List α) (t : BarBasis α μ ν) :
    sg zs (fun u v => F2Span.bind (L v t) (fun t' => L u t')) +
      F2Span.bind (A.barIntDiff zs) (fun zs' => L zs' t) = 0 := by
  have hL : ∀ u t, L u t = BB b u t + QQ (EE A N.act t) u := by
    intro u t
    cases u with
    | nil => exact h0 t
    | cons a u => rw [h1]; exact (add_zero _).symm
  have hd : F2Span.bind (A.barIntDiff zs) (fun zs' => L zs' t) =
      F2Span.bind (A.barIntDiff zs) (fun zs' => BB b zs' t) :=
    bindD_congr _ _ _ _ fun a ys => h1 a ys t
  have s1 : sg zs (fun u v => F2Span.bind (BB b v t) (fun t' => QQ (EE A N.act t') u)) =
      F2Span.bind (BB b zs t) (fun t' => EE A N.act t') :=
    sg_first _ _ fun a u v => bind_fzero _
  have s2 : sg zs (fun u v => F2Span.bind (QQ (EE A N.act t) v) (fun t' => BB b u t')) =
      F2Span.bind (EE A N.act t) (fun t' => BB b zs t') :=
    sg_last _ _ fun a u v => rfl
  have s3 : sg zs (fun u v => F2Span.bind (QQ (EE A N.act t) v)
      (fun t' => QQ (EE A N.act t') u)) = 0 := by
    rw [sg_last _ _ fun a u v => rfl]
    cases zs with
    | nil => exact EE_sq N t
    | cons a zs => exact bind_fzero _
  rw [hd]
  simp only [hL, core, sg_add]
  rw [s1, s2, s3]
  obtain ⟨m, xs, y⟩ := t
  have hBE := BE b N zs m xs y
  have hX : sg zs (fun p q => F2Span.bind (BB b q (m, xs, y))
        (fun t' => BB (ν := ν) b p t')) +
      F2Span.bind (A.barIntDiff zs) (fun zs' => BB b zs' (m, xs, y)) +
      sg xs (fun w r => F2Span.bind (A.barIntDiff w) (fun w' => F2Span.bind (b zs m w')
      (fun m' => F2Span.single (m', r, y)))) = 0 := by
    simp only [BB, core, bind_sg, bind_fsg]
    simp only [← coassoc]
    rw [sg_comm, ← sg_add, ← sg_add, ← sg_zero xs]
    refine sg_congr _ _ _ fun w r _ => ?_
    have h := congrArg (fun q => F2Span.bind q (fun m' =>
      (F2Span.single (m', r, y) : F2Span (BarBasis α μ ν)))) (hb zs m w)
    simpa only [core, bind_sg] using h
  linear_combination (norm := (apply to2; match_scalars <;> decide)) hX + hBE

theorem bimod_hb (B : AInfBimod A μ) : ∀ zs m w, sg zs (fun p q => sg w (fun u s =>
        F2Span.bind (B.b q m u) (fun m' => B.b p m' s))) +
      F2Span.bind (A.barIntDiff zs) (fun zs' => B.b zs' m w) +
      F2Span.bind (A.barIntDiff w) (fun w' => B.b zs m w') = 0 := by
  intro zs m w
  have h := B.ainf_eq zs m w
  rw [sl_flat] at h
  exact h

theorem part3a (B : AInfBimod A μ) (N : LeftAInfMod A ν) :
    ∃ L : LeftAInfMod A (BarBasis α μ ν), L.act = bimodBarAct B N :=
  ⟨⟨bimodBarAct B N, bar_ainf B.b (bimod_hb B) N (bimodBarAct B N)
    (fun t => add_assoc _ _ _) (fun _ _ _ => rfl)⟩, rfl⟩

theorem D_nil : A.barIntDiff [] = 0 := by
  simp only [DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core]

def bR (r: μ → List α → F2Span μ) : List α → μ → List α → F2Span μ
  | [], m, ys => r m ys
  | _ :: _, _, _ => 0

theorem part1b (r : μ → List α → F2Span μ) (hr : IsRightAInfMod A r) (N : LeftAInfMod A ν)
    (t : BarBasis α μ ν) :
    F2Span.bind (barDiff A r N.act t) (barDiff A r N.act) = 0 := by
  have h := bar_ainf (A := A) (bR r) (by
    intro zs m w
    cases zs with
    | nil =>
      have h := hr m w
      rw [D_nil, bind_zero, add_zero, sg_nil]
      exact h
    | cons a zs =>
      have h2 : F2Span.bind (A.barIntDiff (a :: zs)) (fun zs' => bR r zs' m w) = 0 :=
        (bindD_congr _ _ _ (fun _ => 0) fun a ys => rfl).trans (bind_fzero _)
      rw [h2]
      simp only [sg_cons, bR, core, sg_zero]) N
    (fun zs t => match zs with
      | [] => barDiff A r N.act t
      | a :: zs => BB (bR r) (a :: zs) t)
    (fun t => add_assoc _ _ _) (fun _ _ _ => rfl) [] t
  rw [D_nil, bind_zero, add_zero, sg_nil] at h
  exact h

/-! commutative bimodule -/
theorem cl_big (M : LeftAInfMod A μ) (u : List α) (m : μ) (v : List α)
    (h : 2 ≤ u.length + v.length) : commLeftBimodAct M u m v = 0 := by
  match u, v with
  | [], [] => simp at h
  | [a], [] => simp at h
  | [], [a] => simp at h
  | a :: b :: u, v => rfl
  | [a], b :: v => rfl
  | [], a :: b :: v => rfl

theorem cl_hb_big (M : LeftAInfMod A μ) (zs : List α) (m : μ) (w : List α)
    (h : 3 ≤ zs.length + w.length) : sg zs (fun p q => sg w (fun u s =>
        F2Span.bind (commLeftBimodAct M q m u) (fun m' => commLeftBimodAct M p m' s))) +
      F2Span.bind (A.barIntDiff zs) (fun zs' => commLeftBimodAct M zs' m w) +
      F2Span.bind (A.barIntDiff w) (fun w' => commLeftBimodAct M zs m w') = 0 := by
  rw [D_len A zs _ (fun ys hy => cl_big M _ _ _ (by omega)),
    D_len A w _ (fun ys hy => cl_big M _ _ _ (by omega)), add_zero, add_zero, ← sg_zero zs]
  refine sg_congr _ _ _ fun p q hpq => ?_
  rw [← sg_zero w]
  refine sg_congr _ _ _ fun u s hus => ?_
  have e1 := congrArg List.length hpq
  have e2 := congrArg List.length hus
  simp only [List.length_append] at e1 e2
  by_cases h2 : 2 ≤ q.length + u.length
  · rw [cl_big M _ _ _ h2]; rfl
  · have h3 : ∀ m', commLeftBimodAct M p m' s = 0 := fun m' => cl_big M _ _ _ (by omega)
    simp only [h3, core]

theorem cl_hb (hcomm : A.IsStrictlyCommutative) (M : LeftAInfMod A μ) (hs : M.IsStrictDG)
    (zs : List α) (m : μ) (w : List α) : sg zs (fun p q => sg w (fun u s =>
        F2Span.bind (commLeftBimodAct M q m u) (fun m' => commLeftBimodAct M p m' s))) +
      F2Span.bind (A.barIntDiff zs) (fun zs' => commLeftBimodAct M zs' m w) +
      F2Span.bind (A.barIntDiff w) (fun w' => commLeftBimodAct M zs m w') = 0 := by
  have hs' : ∀ a b xs m, M.act (a :: b :: xs) m = 0 := hs
  by_cases h : 3 ≤ zs.length + w.length
  · exact cl_hb_big M zs m w h
  match zs, w with
  | [], [] =>
    have h1 := L_ainf M [] m
    simp only [sg_cons, sg_nil, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core, hs',
      commLeftBimodAct] at h1 ⊢
    exact h1
  | [a], [] =>
    have h1 := L_ainf M [a] m
    simp only [sg_cons, sg_nil, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core, hs',
      commLeftBimodAct] at h1 ⊢
    exact h1
  | [], [a] =>
    have h1 := L_ainf M [a] m
    simp only [sg_cons, sg_nil, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core, hs',
      commLeftBimodAct] at h1 ⊢
    linear_combination (norm := (apply to2; match_scalars <;> decide)) h1
  | [a], [b] =>
    have h1 := L_ainf M [a, b] m
    have h2 := L_ainf M [b, a] m
    have hab := hcomm a b
    simp only [sg_cons, sg_nil, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core, hs',
      commLeftBimodAct] at h1 h2 ⊢
    rw [hab] at h1
    linear_combination (norm := (apply to2; match_scalars <;> decide)) h1 + h2
  | [a, b], [] =>
    have h1 := L_ainf M [a, b] m
    simp only [sg_cons, sg_nil, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core, hs',
      commLeftBimodAct] at h1 ⊢
    exact h1
  | [], [a, b] =>
    have h2 := L_ainf M [b, a] m
    have hab := hcomm a b
    simp only [sg_cons, sg_nil, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core, hs',
      commLeftBimodAct] at h2 ⊢
    rw [hab]
    exact h2
  | a :: b :: c :: zs, w => exact absurd (by simp; omega) h
  | a :: b :: zs, c :: w => exact absurd (by simp; omega) h
  | a :: zs, b :: c :: w => exact absurd (by simp; omega) h
  | [], a :: b :: c :: w => exact absurd (by simp) h

theorem part3b (hcomm : A.IsStrictlyCommutative) (M : LeftAInfMod A μ) (hs : M.IsStrictDG)
    (N : LeftAInfMod A ν) : ∃ B : AInfBimod A μ,
        B.b = commLeftBimodAct M ∧
        (∀ a t, bimodBarAct B N [a] t = naiveLeftAct M a t) ∧
        (∀ a b zs t, bimodBarAct B N (a :: b :: zs) t = F2Span.zero) := by
  refine ⟨⟨commLeftBimodAct M, ?_⟩, rfl, ?_, ?_⟩
  · intro zs m w
    rw [sl_flat]
    exact cl_hb hcomm M hs zs m w
  · rintro a ⟨m, xs, y⟩
    exact sg_first xs (fun u v => F2Span.bind (commLeftBimodAct M [a] m u)
      (fun m' => F2Span.single (m', v, y))) fun _ _ _ => rfl
  · rintro a b zs ⟨m, xs, y⟩
    exact sg_zero xs

/-! pullback -/
def part0 : List α → List (List (List α))
  | [] => [[]]
  | a :: xs => listNonEmptyPartitions (a :: xs)
def glue (a : α) : List (List α) → List (List α)
  | [] => [[a]]
  | h :: t => (a :: h) :: t

theorem parts_sum (G : List (List α) → F2Span β) (a : α) (xs : List α) :
    F2Span.sumList ((listNonEmptyPartitions (a :: xs)).map G) =
      sg xs (fun u v => F2Span.sumList ((part0 v).map fun t => G ((a :: u) :: t))) := by
  induction xs generalizing a G with
  | nil => rw [sg_nil]; rfl
  | cons b xs ih =>
    have h : F2Span.sumList ((listNonEmptyPartitions (a :: b :: xs)).map G) =
        F2Span.sumList ((listNonEmptyPartitions (b :: xs)).map (fun p => G ([a] :: p))) +
        F2Span.sumList ((listNonEmptyPartitions (b :: xs)).map (fun p => G (glue a p))) := by
      rw [show listNonEmptyPartitions (a :: b :: xs) =
        (listNonEmptyPartitions (b :: xs)).map (fun p => [a] :: p) ++
        (listNonEmptyPartitions (b :: xs)).map (glue a) from rfl,
        List.map_append, sl_append, List.map_map, List.map_map]
      rfl
    rw [h, sg_cons, ih (a := b) (G := fun p => G (glue a p))]
    rfl

theorem expand_snoc (l : List (F2Span α)) (s : F2Span α) :
    expandList (l ++ [s]) = F2Span.bind (expandList l) (fun w => F2Span.bind s
      (fun c => F2Span.single (w ++ [c]))) := by
  induction l with
  | nil => simp only [List.nil_append, expandList, core]
  | cons x l ih => simp only [List.cons_append, expandList, ih, core]

def Fm (f : List α → F2Span α) (xs : List α) : F2Span (List α) :=
  F2Span.sumList ((part0 xs).map fun p => expandList (p.reverse.map f))

theorem Fm_nil (f : List α → F2Span α) : Fm f [] = F2Span.single [] :=
  add_zero (F2Span.single [])
theorem Fm_cons (f : List α → F2Span α) (hf : f [] = 0) (a : α) (xs : List α) :
    Fm f (a :: xs) = sg (a :: xs) (fun u v => F2Span.bind (Fm f v) (fun w => F2Span.bind (f u)
      (fun c => F2Span.single (w ++ [c])))) := by
  rw [sg_cons, hf]
  simp only [core]
  refine (parts_sum (fun p => expandList (p.reverse.map f)) a xs).trans ?_
  refine sg_congr _ _ _ fun u v _ => ?_
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, expand_snoc]
  rw [Fm, bind_sl]

def JJ (A : DGAlg α) : List α → α → F2Span (List α)
  | [], _ => 0
  | [b], c => F2Span.bind (A.mul b c) (fun e => F2Span.single [e])
  | a :: b :: w, c => F2Span.bind (JJ A (b :: w) c) (fun r => F2Span.single (a :: r))

theorem JJ_snoc (w : List α) (b c : α) : JJ A (w ++ [b]) c =
    F2Span.bind (A.mul b c) (fun e => F2Span.single (w ++ [e])) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => simp only [List.cons_append, List.nil_append, JJ, core]
    | cons a' w =>
      simp only [List.cons_append] at ih ⊢
      simp only [JJ, ih, core]
theorem d_snoc (w : List α) (c : α) : A.dOnList (w ++ [c]) =
    F2Span.bind (A.dOnList w) (fun w' => F2Span.single (w' ++ [c])) +
      F2Span.bind (A.d c) (fun e => F2Span.single (w ++ [e])) := by
  induction w with
  | nil => simp only [List.nil_append, DGAlg.dOnList, core]
  | cons a w ih => simp only [List.cons_append, DGAlg.dOnList, ih, core]; abel
theorem m_snoc (w : List α) (c : α) : A.mulOnList (w ++ [c]) =
    F2Span.bind (A.mulOnList w) (fun w' => F2Span.single (w' ++ [c])) + JJ A w c := by
  induction w with
  | nil => simp only [List.nil_append, DGAlg.mulOnList, JJ, core]
  | cons a w ih =>
    cases w with
    | nil => simp only [List.cons_append, List.nil_append, DGAlg.mulOnList, JJ, core]
    | cons b w =>
      simp only [List.cons_append] at ih ⊢
      simp only [DGAlg.mulOnList, JJ, ih, core, List.cons_append]; abel
theorem D_snoc (w : List α) (c : α) : A.barIntDiff (w ++ [c]) =
    F2Span.bind (A.barIntDiff w) (fun w' => F2Span.single (w' ++ [c])) +
      F2Span.bind (A.d c) (fun e => F2Span.single (w ++ [e])) + JJ A w c := by
  simp only [DGAlg.barIntDiff, d_snoc, m_snoc, core]; abel

theorem JF (f : List α → F2Span α) (hf : f [] = 0) (v : List α) (c : α) :
    F2Span.bind (Fm f v) (fun w => JJ A w c) =
    sg v (fun s t => F2Span.bind (Fm f t) (fun w => F2Span.bind (f s) (fun b =>
      F2Span.bind (A.mul b c) (fun e => F2Span.single (w ++ [e]))))) := by
  cases v with
  | nil => simp only [Fm_nil, sg_nil, hf, core, JJ]
  | cons a v =>
    rw [Fm_cons f hf]
    simp only [bind_sg, core, JJ_snoc]

theorem hmor (f : AInfOpHom A) (u : List α) :
    A.dSpan (f.f u) + sg u (fun p q => A.mulSpan (f.f q) (f.f p)) =
      F2Span.bind (A.barIntDiff u) f.f := by
  have hf : f.f [] = 0 := f.f_nil
  cases u with
  | nil =>
    rw [sg_nil, hf]
    simp only [DGAlg.dSpan, DGAlg.mulSpan, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core]
  | cons a u =>
    have h := f.ainf_eq (a :: u) (by simp)
    rw [ne_sg (a :: u) (fun p q => A.mulSpan (f.f q) (f.f p))
      (fun v => by rw [hf]; exact bind_fzero _) (fun v => by rw [hf]; rfl)] at h
    apply eq_of
    simp only [add_def, zero_def] at h
    rw [← h]; abel

theorem FD (f : AInfOpHom A) (n : ℕ) : ∀ xs : List α, xs.length ≤ n →
    F2Span.bind (Fm f.f xs) (fun w => A.barIntDiff w) =
      F2Span.bind (A.barIntDiff xs) (fun ys => Fm f.f ys) := by
  have hf : f.f [] = 0 := f.f_nil
  induction n with
  | zero =>
    intro xs hx
    obtain rfl : xs = [] := by simpa using hx
    rw [Fm_nil]
    simp only [DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core]
  | succ n ih =>
    intro xs hx
    cases xs with
    | nil =>
      rw [Fm_nil]
      simp only [DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core]
    | cons a xs =>
      generalize hX : a :: xs = X at hx
      have hl : Fm f.f X = sg X (fun u v => F2Span.bind (Fm f.f v) (fun w => F2Span.bind (f.f u)
        (fun c => F2Span.single (w ++ [c])))) := by rw [← hX]; exact Fm_cons _ hf _ _
      rw [hl, bindD_congr A X (fun ys => Fm f.f ys)
        (fun ys => sg ys (fun u v => F2Span.bind (Fm f.f v) (fun w => F2Span.bind (f.f u)
        (fun c => F2Span.single (w ++ [c]))))) (fun a ys => Fm_cons _ hf a ys), coder]
      simp only [bind_sg, core, D_snoc, sg_add]
      have t1 : sg X (fun u v => F2Span.bind (Fm f.f v) (fun w => F2Span.bind (f.f u) (fun c =>
            F2Span.bind (A.barIntDiff w) (fun w' => F2Span.single (w' ++ [c]))))) =
          sg X (fun u v => F2Span.bind (A.barIntDiff v) (fun v' => F2Span.bind (Fm f.f v')
            (fun w => F2Span.bind (f.f u) (fun c => F2Span.single (w ++ [c]))))) := by
        refine sg_congr _ _ _ fun u v huv => ?_
        cases u with
        | nil => simp only [hf, core]
        | cons b u =>
          have hv : v.length ≤ n := by
            have := congrArg List.length huv
            simp at this; omega
          have h := congrArg (fun q => F2Span.bind q (fun w => F2Span.bind (f.f (b :: u))
            (fun c => F2Span.single (w ++ [c])))) (ih v hv)
          simp only [bind_bind] at h
          rw [← h]
          refine congrArg (F2Span.bind (Fm f.f v)) (funext fun w => bind_comm _ _ _)
      have t2 : sg X (fun u v => F2Span.bind (Fm f.f v) (fun w => F2Span.bind (f.f u) (fun c =>
            JJ A w c))) =
          sg X (fun u v => F2Span.bind (Fm f.f v) (fun w => F2Span.bind
            (sg u (fun p q => A.mulSpan (f.f q) (f.f p))) (fun e => F2Span.single (w ++ [e])))) := by
        have e1 : ∀ u v, F2Span.bind (Fm f.f v) (fun w => F2Span.bind (f.f u) (fun c =>
            JJ A w c)) = sg v (fun s t => F2Span.bind (Fm f.f t) (fun w => F2Span.bind
              (A.mulSpan (f.f s) (f.f u)) (fun e => F2Span.single (w ++ [e])))) := by
          intro u v
          rw [bind_comm]
          simp only [JF f.f hf, bind_fsg]
          refine sg_congr _ _ _ fun s t _ => ?_
          rw [bind_comm]
          refine congrArg (F2Span.bind (Fm f.f t)) (funext fun w => ?_)
          simp only [DGAlg.mulSpan, bind_bind]
          exact bind_comm _ _ _
        simp only [e1]
        rw [← coassoc]
        simp only [bind_sg, bind_fsg]
      rw [t1, t2]
      have t3 : sg X (fun u v => F2Span.bind (A.barIntDiff u) (fun u' => F2Span.bind (Fm f.f v)
            (fun w => F2Span.bind (f.f u') (fun c => F2Span.single (w ++ [c]))))) =
          sg X (fun u v => F2Span.bind (Fm f.f v) (fun w => F2Span.bind (f.f u) (fun c =>
            F2Span.bind (A.d c) (fun e => F2Span.single (w ++ [e]))))) +
          sg X (fun u v => F2Span.bind (Fm f.f v) (fun w => F2Span.bind
            (sg u (fun p q => A.mulSpan (f.f q) (f.f p)))
              (fun e => F2Span.single (w ++ [e])))) := by
        rw [← sg_add]
        refine sg_congr _ _ _ fun u v _ => ?_
        rw [bind_comm, ← bind_fadd]
        refine congrArg (F2Span.bind (Fm f.f v)) (funext fun w => ?_)
        have h := congrArg (fun q => F2Span.bind q (fun c => F2Span.single (w ++ [c]))) (hmor f u)
        simp only [bind_add, DGAlg.dSpan, bind_bind] at h
        exact h.symm
      rw [t3]; abel

theorem sg_snoc (w : List α) (c : α) (g : List α → List α → F2Span β) :
    sg (w ++ [c]) g = sg w (fun s t => g s (t ++ [c])) + g (w ++ [c]) [] := by
  induction w generalizing g with
  | nil => simp only [List.nil_append, sg_cons, sg_nil]
  | cons a w ih => simp only [List.cons_append, sg_cons, ih]; abel

theorem FC (f : List α → F2Span α) (hf : f [] = 0) (n : ℕ) : ∀ (xs : List α)
    (g : List α → List α → F2Span β), xs.length ≤ n →
    F2Span.bind (Fm f xs) (fun w => sg w g) =
      sg xs (fun u v => F2Span.bind (Fm f v) (fun s => F2Span.bind (Fm f u) (fun t => g s t))) := by
  induction n with
  | zero =>
    intro xs g hx
    obtain rfl : xs = [] := by simpa using hx
    simp only [Fm_nil, sg_nil, core]
  | succ n ih =>
    intro xs g hx
    cases xs with
    | nil => simp only [Fm_nil, sg_nil, core]
    | cons a xs =>
      have h1 : F2Span.bind (Fm f (a :: xs)) (fun w => sg w g) =
          sg (a :: xs) (fun u v => F2Span.bind (Fm f v) (fun w => F2Span.bind (f u) (fun c =>
            sg w (fun s t => g s (t ++ [c]))))) +
          F2Span.bind (Fm f (a :: xs)) (fun w => g w []) := by
        rw [Fm_cons f hf]
        simp only [bind_sg, core, sg_snoc, sg_add]
      have h2 : sg (a :: xs) (fun u v => F2Span.bind (Fm f v) (fun w => F2Span.bind (f u)
            (fun c => sg w (fun s t => g s (t ++ [c]))))) =
          sg (a :: xs) (fun u v => sg v (fun p q => F2Span.bind (Fm f q) (fun s =>
            F2Span.bind (Fm f p) (fun t => F2Span.bind (f u) (fun c => g s (t ++ [c])))))) := by
        refine sg_congr _ _ _ fun u v huv => ?_
        cases u with
        | nil => simp only [hf, core, sg_zero]
        | cons b u =>
          have hv : v.length ≤ n := by
            have := congrArg List.length huv
            simp at this hx; omega
          rw [← ih v _ hv]
          simp only [bind_fsg]
      rw [h1, h2, ← coassoc, sg_cons, sg_cons, sg_nil, hf]
      simp only [core, Fm_nil]
      rw [add_comm]
      congr 1
      refine sg_congr _ _ _ fun u v _ => ?_
      rw [Fm_cons f hf]
      simp only [bind_sg, bind_fsg, core]

theorem pb_eq (f : AInfOpHom A) (M : LeftAInfMod A μ) (m : μ) (xs : List α) :
    pullbackRact f M m xs = F2Span.bind (Fm f.f xs) (fun w => M.act w m) := by
  cases xs with
  | nil => rw [Fm_nil]; rfl
  | cons a xs => exact (bind_sl _ _ _).symm

theorem part1a (f : AInfOpHom A) (M : LeftAInfMod A μ) : IsRightAInfMod A (pullbackRact f M) := by
  intro m xs
  change sg xs (fun u v => F2Span.bind (pullbackRact f M m u) (fun m' => pullbackRact f M m' v)) +
    F2Span.bind (A.barIntDiff xs) (fun xs' => pullbackRact f M m xs') = 0
  simp only [pb_eq]
  have h1 : sg xs (fun u v => F2Span.bind (F2Span.bind (Fm f.f u) (fun w => M.act w m))
        (fun m' => F2Span.bind (Fm f.f v) (fun w => M.act w m'))) =
      sg xs (fun u v => F2Span.bind (Fm f.f v) (fun s => F2Span.bind (Fm f.f u) (fun t =>
        F2Span.bind (M.act t m) (fun m' => M.act s m')))) := by
    refine sg_congr _ _ _ fun u v _ => ?_
    rw [bind_comm]
    simp only [bind_bind]
  rw [h1, ← FC f.f f.f_nil _ xs (fun s t => F2Span.bind (M.act t m) (fun m' => M.act s m')) le_rfl,
    ← bind_bind, ← FD f _ xs le_rfl, bind_bind, ← bind_fadd]
  simp only [L_ainf, bind_fzero]

theorem part1s (f : AInfOpHom A) (M : LeftAInfMod A μ) (hs : M.IsStrictDG) (m : μ)
    (xs : List α) (hx : xs ≠ []) :
    pullbackRact f M m xs = F2Span.bind (f.f xs) (fun a => M.act [a] m) := by
  have hf : f.f [] = 0 := f.f_nil
  have h2 : ∀ (w : List α) c c', M.act (w ++ [c] ++ [c']) m = 0 := by
    intro w c c'
    rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> exact hs _ _ _ _
  cases xs with
  | nil => exact absurd rfl hx
  | cons a xs =>
    rw [pb_eq, Fm_cons _ hf, bind_sg, sg_last]
    · simp only [Fm_nil, core, List.nil_append]
    · intro u b v
      rw [Fm_cons _ hf]
      simp only [bind_sg, core, h2, sg_zero]
end

/-! coefficients -/
def zv : F2Vec (ZMod 2) := ⟨0, fun x y => x + y, add_assoc, add_comm, zero_add, by decide⟩
def cf {α : Type} (p : α → ZMod 2) (s : F2Span α) : ZMod 2 := (F2Span.lift zv p).toFun s
theorem cf_add {α : Type} (p : α → ZMod 2) (s t : F2Span α) : cf p (s + t) = cf p s + cf p t :=
  (F2Span.lift zv p).map_add s t
theorem cf_zero {α : Type} (p : α → ZMod 2) : cf p 0 = 0 := rfl
theorem cf_single {α : Type} (p : α → ZMod 2) (a : α) : cf p (F2Span.single a) = p a := rfl
theorem single_ne {α : Type} (a : α) : F2Span.single a ≠ 0 := fun h =>
  absurd (congrArg (cf fun _ => 1) h) (by rw [cf_single, cf_zero]; decide)

/-! Part 2 -/
def dA : DGAlg Delta1Basis where
  d := delta1Diff
  mul := delta1Mul
  d_sq := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  leibniz := by
    intro a b
    cases a <;> cases b <;> simp only [delta1Mul, delta1Diff, core, self]
theorem dA_d : dA.d = delta1Diff := rfl
theorem dA_mul : dA.mul = delta1Mul := rfl

theorem df_big (xs : List Delta1Basis) (h : 2 ≤ xs.length) : delta1OpHomFun xs = 0 := by
  match xs with
  | [] => simp at h
  | [a] => simp at h
  | a :: b :: xs => rfl

def dF : AInfOpHom dA where
  f := delta1OpHomFun
  f_nil := rfl
  ainf_eq := by
    intro xs hx
    rw [ne_sg xs (fun p q => dA.mulSpan (delta1OpHomFun q) (delta1OpHomFun p))
      (fun v => bind_fzero _) (fun v => rfl)]
    match xs with
    | [] => exact absurd rfl hx
    | [a] =>
      cases a <;> simp only [sg_cons, sg_nil, delta1OpHomFun, DGAlg.barIntDiff, DGAlg.dOnList,
        DGAlg.mulOnList, DGAlg.dSpan, DGAlg.mulSpan, core, dA_d, dA_mul, delta1Diff, delta1Tau,
        self]
    | [a, b] =>
      cases a <;> cases b <;> simp only [sg_cons, sg_nil, delta1OpHomFun, DGAlg.barIntDiff,
        DGAlg.dOnList, DGAlg.mulOnList, DGAlg.dSpan, DGAlg.mulSpan, core, dA_d, dA_mul,
        delta1Diff, delta1Mul, delta1Tau, self]
    | a :: b :: c :: xs =>
      rw [D_len dA _ _ (fun ys hy => df_big ys (by simp at hy; omega)), df_big _ (by simp)]
      simp only [core, DGAlg.dSpan]
      rw [← sg_zero (a :: b :: c :: xs)]
      refine sg_congr _ _ _ fun u v huv => ?_
      have e := congrArg List.length huv
      simp only [List.length_append, List.length_cons] at e
      by_cases h : 2 ≤ u.length
      · rw [df_big u h]; exact bind_fzero _
      · rw [df_big v (by omega)]; rfl

theorem rl_big {α : Type} (A : DGAlg α) (xs : List α) (m : α) (h : 2 ≤ xs.length) :
    regularLeftAct A xs m = 0 := by
  match xs with
  | [] => simp at h
  | [a] => simp at h
  | a :: b :: xs => rfl

def regM {α : Type} (A : DGAlg α) : LeftAInfMod A α where
  act := regularLeftAct A
  ainf_eq := by
    intro xs m
    change sg xs (fun u v => F2Span.bind (regularLeftAct A v m) (fun y' => regularLeftAct A u y'))
      + F2Span.bind (A.barIntDiff xs) (fun xs' => regularLeftAct A xs' m) = 0
    match xs with
    | [] =>
      rw [sg_nil, D_nil, bind_zero, add_zero]; exact A.d_sq m
    | [a] =>
      have h := A.leibniz a m
      simp only [sg_cons, sg_nil, regularLeftAct, DGAlg.barIntDiff, DGAlg.dOnList,
        DGAlg.mulOnList, core] at h ⊢
      rw [h]
      apply to2; match_scalars <;> decide
    | [a, b] =>
      have h := A.mul_assoc a b m
      simp only [sg_cons, sg_nil, regularLeftAct, DGAlg.barIntDiff, DGAlg.dOnList,
        DGAlg.mulOnList, core] at h ⊢
      rw [h, self]
    | a :: b :: c :: xs =>
      rw [D_len A _ _ (fun ys hy => rl_big A ys m (by simp at hy; omega)), add_zero,
        ← sg_zero (a :: b :: c :: xs)]
      refine sg_congr _ _ _ fun u v huv => ?_
      have e := congrArg List.length huv
      simp only [List.length_append, List.length_cons] at e
      by_cases h : 2 ≤ v.length
      · rw [rl_big A v m h]; rfl
      · have h3 : ∀ y, regularLeftAct A u y = 0 := fun y => rl_big A u y (by omega)
        simp only [h3, core]

theorem cup_id (a b : Delta1Basis) :
    F2Span.add (dA.mul a b) (dA.mul b a) =
        F2Span.add (dA.dSpan (delta1Cup1 a b))
          (F2Span.add
            (F2Span.bind (dA.d a) (fun a' => delta1Cup1 a' b))
            (F2Span.bind (dA.d b) (fun b' => delta1Cup1 a b'))) := by
  cases a <;> cases b <;> simp only [delta1Mul, delta1Diff, core, self, dA_d, dA_mul,
    delta1Cup1, DGAlg.dSpan]

theorem obstr : F2Span.bind (naiveLeftAct (ν := Delta1Basis) (regM dA) .v0 (.v1, [], .v0))
      (barDiff dA (pullbackRact dF (regM dA)) (regM dA).act) ≠
    F2Span.bind (barDiff dA (pullbackRact dF (regM dA)) (regM dA).act (.v1, [], .v0))
      (naiveLeftAct (regM dA) .v0) := by
  intro h
  have h2 := congrArg (cf fun _ => 1) h
  have h3 : (0 : ZMod 2) = 1 := h2
  exact absurd h3 (by decide)

/-! Part 4 -/
section
variable {α ν β : Type} {A : DGAlg α}

theorem p4a (f : AInfOpHom A) (h1 : ∀ a, f.f [a] = F2Span.single a)
    (x y : Homology A.toChain) : homMul A x y = homMul A y x := by
  induction x using Quot.ind with | _ cx =>
  induction y using Quot.ind with | _ cy =>
  obtain ⟨x, hx⟩ := cx
  obtain ⟨y, hy⟩ := cy
  replace hx : F2Span.bind x A.d = 0 := hx
  replace hy : F2Span.bind y A.d = 0 := hy
  refine Quot.sound ⟨F2Span.bind x (fun a => F2Span.bind y (fun b => f.f [a, b])), ?_⟩
  change F2Span.bind x (fun a => F2Span.bind y (fun b => A.mul a b)) +
    F2Span.bind y (fun b => F2Span.bind x (fun a => A.mul b a)) =
    F2Span.bind (F2Span.bind x (fun a => F2Span.bind y (fun b => f.f [a, b]))) (fun c => A.d c)
  have hf : f.f [] = 0 := f.f_nil
  have hab : ∀ a b, A.mul a b + A.mul b a = F2Span.bind (f.f [a, b]) (fun c => A.d c) +
      F2Span.bind (A.d a) (fun a' => f.f [a', b]) +
      F2Span.bind (A.d b) (fun b' => f.f [a, b']) := by
    intro a b
    have h := hmor f [a, b]
    simp only [sg_cons, sg_nil, hf, h1, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList,
      DGAlg.dSpan, DGAlg.mulSpan, core] at h
    have hp := bind_pure (A.mul a b)
    change F2Span.bind (A.mul a b) (fun c => F2Span.single c) = _ at hp
    rw [hp] at h
    change F2Span.bind (f.f [a, b]) (fun c => A.d c) + _ = _ at h
    linear_combination (norm := (apply to2; match_scalars <;> decide)) h
  rw [bind_comm y x, ← bind_fadd]
  simp only [← bind_fadd, hab]
  simp only [core]
  have z1 : F2Span.bind x (fun a => F2Span.bind y (fun b => F2Span.bind (A.d a)
      (fun a' => f.f [a', b]))) = 0 := by
    have : ∀ a, F2Span.bind y (fun b => F2Span.bind (A.d a) (fun a' => f.f [a', b])) =
      F2Span.bind (A.d a) (fun a' => F2Span.bind y (fun b => f.f [a', b])) :=
      fun a => bind_comm _ _ _
    simp only [this]
    rw [← bind_bind x, hx]; rfl
  have z2 : F2Span.bind x (fun a => F2Span.bind y (fun b => F2Span.bind (A.d b)
      (fun b' => f.f [a, b']))) = 0 := by
    have : ∀ a, F2Span.bind y (fun b => F2Span.bind (A.d b) (fun b' => f.f [a, b'])) = 0 := by
      intro a
      rw [← bind_bind y, hy]; rfl
    simp only [this, core]
  rw [z1, z2, add_zero, add_zero]

def op (L : LeftAInfMod A ν) (u : F2Span α) (z : F2Span ν) : F2Span ν :=
  F2Span.bind u (fun a => F2Span.bind z (L.act [a]))

theorem op_d (L : LeftAInfMod A ν) (u : F2Span α) (z : F2Span ν) :
    F2Span.bind (op L u z) (L.act []) =
      op L (F2Span.bind u A.d) z + op L u (F2Span.bind z (L.act [])) := by
  have h : ∀ a y, F2Span.bind (L.act [a] y) (L.act []) =
      F2Span.bind (A.d a) (fun a' => L.act [a'] y) + F2Span.bind (L.act [] y) (L.act [a]) := by
    intro a y
    have h := L_ainf L [a] y
    simp only [sg_cons, sg_nil, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core] at h
    change F2Span.bind (L.act [a] y) (L.act []) + F2Span.bind (L.act [] y) (L.act [a]) + _ = 0 at h
    linear_combination (norm := (apply to2; match_scalars <;> decide)) h
  simp only [op, bind_bind, h, bind_fadd]
  congr 1
  refine congrArg (F2Span.bind u) (funext fun a => bind_comm _ _ _)

theorem op_add_l (L : LeftAInfMod A ν) (u v : F2Span α) (z : F2Span ν) :
    op L (u + v) z = op L u z + op L v z := bind_add _ _ _
theorem op_add_r (L : LeftAInfMod A ν) (u : F2Span α) (z w : F2Span ν) :
    op L u (z + w) = op L u z + op L u w := by simp only [op, core]
theorem op_zero_r (L : LeftAInfMod A ν) (u : F2Span α) : op L u 0 = 0 := bind_fzero _

theorem op_cyc (L : LeftAInfMod A ν) (u : F2Span α) (z : F2Span ν)
    (hu : F2Span.bind u A.d = 0) (hz : F2Span.bind z (L.act []) = 0) :
    F2Span.bind (op L u z) (L.act []) = 0 := by
  rw [op_d, hu, hz, op_zero_r]; exact add_zero _

def actH (L : LeftAInfMod A ν) (x : Homology A.toChain) (z : Homology L.toChain) :
    Homology L.toChain :=
  Quot.lift (fun cx : Cycle A.toChain =>
    Quot.lift (fun cz : Cycle L.toChain =>
      homologyClass (C := L.toChain) ⟨op L cx.1 cz.1, op_cyc L cx.1 cz.1 cx.2 cz.2⟩)
      (fun c₁ c₂ ⟨b, hb⟩ => Quot.sound ⟨op L cx.1 b, by
        have hx : F2Span.bind cx.1 A.d = 0 := cx.2
        have hb' : c₁.1 + c₂.1 = F2Span.bind b (L.act []) := hb
        change op L cx.1 c₁.1 + op L cx.1 c₂.1 = F2Span.bind (op L cx.1 b) (L.act [])
        rw [← op_add_r, hb', op_d, hx]
        exact (zero_add _).symm⟩) z)
    (fun c₁ c₂ ⟨b, hb⟩ => by
      induction z using Quot.ind with | _ cz =>
      exact Quot.sound ⟨op L b cz.1, by
        have hz : F2Span.bind cz.1 (L.act []) = 0 := cz.2
        have hb' : c₁.1 + c₂.1 = F2Span.bind b A.d := hb
        change op L c₁.1 cz.1 + op L c₂.1 cz.1 = F2Span.bind (op L b cz.1) (L.act [])
        rw [← op_add_l, hb', op_d, hz, op_zero_r, add_zero]⟩) x

theorem actH_ind (L : LeftAInfMod A ν) : IsInducedHomologyLeftMod L (actH L) := by
  refine ⟨fun ca cz => ⟨op_cyc L ca.1 cz.1 ca.2 cz.2, rfl⟩, ?_, ?_, ?_⟩
  · intro x y z
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    induction z using Quot.ind with | _ z =>
    exact congrArg (homologyClass (C := L.toChain)) (Subtype.ext (op_add_l L x.1 y.1 z.1))
  · intro x y z
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    induction z using Quot.ind with | _ z =>
    exact congrArg (homologyClass (C := L.toChain)) (Subtype.ext (op_add_r L x.1 y.1 z.1))
  · intro x y z
    induction x using Quot.ind with | _ cx =>
    induction y using Quot.ind with | _ cy =>
    induction z using Quot.ind with | _ cz =>
    obtain ⟨x, hx⟩ := cx
    obtain ⟨y, hy⟩ := cy
    obtain ⟨z, hz⟩ := cz
    replace hx : F2Span.bind x A.d = 0 := hx
    replace hy : F2Span.bind y A.d = 0 := hy
    replace hz : F2Span.bind z (L.act []) = 0 := hz
    refine Quot.sound ⟨F2Span.bind x (fun a => F2Span.bind y (fun b => F2Span.bind z
      (fun v => L.act [a, b] v))), ?_⟩
    change F2Span.bind (F2Span.bind x (fun a => F2Span.bind y (fun b => A.mul a b)))
        (fun c => F2Span.bind z (fun v => L.act [c] v)) +
      F2Span.bind x (fun a => F2Span.bind (F2Span.bind y (fun b => F2Span.bind z
        (fun v => L.act [b] v))) (fun w => L.act [a] w)) =
      F2Span.bind (F2Span.bind x (fun a => F2Span.bind y (fun b => F2Span.bind z
        (fun v => L.act [a, b] v)))) (fun w => L.act [] w)
    have hW : ∀ a b v, F2Span.bind (A.mul a b) (fun c => L.act [c] v) +
        F2Span.bind (L.act [b] v) (fun w => L.act [a] w) =
        F2Span.bind (L.act [a, b] v) (fun w => L.act [] w) +
        F2Span.bind (L.act [] v) (fun w => L.act [a, b] w) +
        F2Span.bind (A.d a) (fun a' => L.act [a', b] v) +
        F2Span.bind (A.d b) (fun b' => L.act [a, b'] v) := by
      intro a b v
      have h := L_ainf L [a, b] v
      simp only [sg_cons, sg_nil, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, core] at h
      linear_combination (norm := (apply to2; match_scalars <;> decide)) h
    have c1 : ∀ a b, F2Span.bind (A.mul a b) (fun c => F2Span.bind z (fun v => L.act [c] v)) =
        F2Span.bind z (fun v => F2Span.bind (A.mul a b) (fun c => L.act [c] v)) :=
      fun a b => bind_comm _ _ _
    have z1 : ∀ a b, F2Span.bind z (fun v => F2Span.bind (L.act [] v)
        (fun w => L.act [a, b] w)) = 0 := by
      intro a b
      rw [← bind_bind z, hz]; rfl
    have z2 : F2Span.bind x (fun a => F2Span.bind y (fun b => F2Span.bind z (fun v =>
        F2Span.bind (A.d a) (fun a' => L.act [a', b] v)))) = 0 := by
      have e1 : ∀ a b, F2Span.bind z (fun v => F2Span.bind (A.d a) (fun a' => L.act [a', b] v)) =
        F2Span.bind (A.d a) (fun a' => F2Span.bind z (fun v => L.act [a', b] v)) :=
        fun a b => bind_comm _ _ _
      have e2 : ∀ a, F2Span.bind y (fun b => F2Span.bind (A.d a) (fun a' => F2Span.bind z
          (fun v => L.act [a', b] v))) = F2Span.bind (A.d a) (fun a' => F2Span.bind y
          (fun b => F2Span.bind z (fun v => L.act [a', b] v))) := fun a => bind_comm _ _ _
      simp only [e1, e2]
      rw [← bind_bind x, hx]; rfl
    have z3 : ∀ a, F2Span.bind y (fun b => F2Span.bind z (fun v =>
        F2Span.bind (A.d b) (fun b' => L.act [a, b'] v))) = 0 := by
      intro a
      have e1 : ∀ b, F2Span.bind z (fun v => F2Span.bind (A.d b) (fun b' => L.act [a, b'] v)) =
        F2Span.bind (A.d b) (fun b' => F2Span.bind z (fun v => L.act [a, b'] v)) :=
        fun b => bind_comm _ _ _
      simp only [e1]
      rw [← bind_bind y, hy]; rfl
    simp only [bind_bind, c1]
    simp only [← bind_fadd, hW]
    simp only [bind_fadd, z1, z2, z3, core]

/-! homology invariants -/
theorem inv {V : Type} (C : F2Chain V) (φ : V → ZMod 2)
    (ha : ∀ x y, φ (C.vec.add x y) = φ x + φ y) (hd : ∀ b, φ (C.d.toFun b) = 0)
    (x y : Cycle C) (h : homologyClass x = homologyClass y) : φ x.1 = φ y.1 := by
  have hl : ∀ a b : Cycle C, HomRel C a b → φ a.1 = φ b.1 := by
    rintro a b ⟨c, hc⟩
    have h := congrArg φ hc
    rw [ha, hd] at h
    exact (by decide : ∀ p q : ZMod 2, p + q = 0 → p = q) _ _ h
  exact congrArg (Quot.lift (fun c : Cycle C => φ c.1) hl) h

def mp (M1 M2 : LeftAInfMod A β) (h : M1.act [] = M2.act []) :
    Homology M1.toChain → Homology M2.toChain :=
  Quot.lift (fun c => homologyClass (C := M2.toChain) ⟨c.1, by
      have h2 : F2Span.bind c.1 (M1.act []) = 0 := c.2
      rw [h] at h2; exact h2⟩)
    (fun a b ⟨c, hc⟩ => Quot.sound ⟨c, by
      have h2 : a.1 + b.1 = F2Span.bind c (M1.act []) := hc
      rw [h] at h2; exact h2⟩)

def mpLin (M1 M2 : LeftAInfMod A β) (h : M1.act [] = M2.act []) :
    F2Lin (homologyVec M1.toChain) (homologyVec M2.toChain) where
  toFun := mp M1 M2 h
  map_zero := rfl
  map_add := by
    intro x y
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    rfl

def mpIso (M1 M2 : LeftAInfMod A β) (h : M1.act [] = M2.act []) :
    F2Iso (homologyVec M1.toChain) (homologyVec M2.toChain) where
  toLin := mpLin M1 M2 h
  invLin := mpLin M2 M1 h.symm
  left_inv := by
    intro x
    induction x using Quot.ind with | _ x => rfl
  right_inv := by
    intro x
    induction x using Quot.ind with | _ x => rfl

theorem mp_act (M1 M2 : LeftAInfMod A β) (h : M1.act [] = M2.act [])
    (h' : ∀ a, M1.act [a] = M2.act [a]) (x : Homology A.toChain) (z : Homology M1.toChain) :
    (mpIso M1 M2 h).toLin.toFun (actH M1 x z) =
      actH M2 x ((mpIso M1 M2 h).toLin.toFun z) := by
  induction x using Quot.ind with | _ x =>
  induction z using Quot.ind with | _ z =>
  exact congrArg (homologyClass (C := M2.toChain))
    (Subtype.ext (by change op M1 x.1 z.1 = op M2 x.1 z.1; simp only [op, h']))
end

/-! dual numbers -/
theorem D0 (xs : List Unit) : dualNumAlg.barIntDiff xs = 0 := by
  have hd : ∀ t : List Unit, dualNumAlg.dOnList t = 0 := by
    intro t
    induction t with
    | nil => rfl
    | cons a t ih => simp only [DGAlg.dOnList, ih, core]; rfl
  have hm : ∀ t : List Unit, dualNumAlg.mulOnList t = 0 := by
    intro t
    induction t with
    | nil => rfl
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b t => simp only [DGAlg.mulOnList, ih, core]; rfl
  simp only [DGAlg.barIntDiff, hd, hm, core]

theorem usnoc (xs : List Unit) : xs ++ [()] = () :: xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.cons_append, ih]

theorem FmU (xs : List Unit) : Fm dualNumIdOpHom.f xs = F2Span.single xs := by
  induction xs with
  | nil => exact Fm_nil _
  | cons a xs ih =>
    have hf : dualNumIdOpHom.f [] = 0 := rfl
    rw [Fm_cons _ hf, sg_cons, hf, sg_first]
    · rw [ih]
      simp only [core]
      exact congrArg F2Span.single (usnoc xs)
    · intro b u v
      exact bind_fzero _

theorem pbU {β : Type} (M : LeftAInfMod dualNumAlg β) (m : β) (xs : List Unit) :
    pullbackRact dualNumIdOpHom M m xs = M.act xs m := by
  rw [pb_eq, FmU]; rfl

theorem bdU {β : Type} (M : LeftAInfMod dualNumAlg β) (m : β) (xs : List Unit) (y : Unit) :
    barDiff dualNumAlg (pullbackRact dualNumIdOpHom M) dualNumTrivMod.act (m, xs, y) =
      sg xs (fun u v => F2Span.bind (M.act u m) (fun m' => F2Span.single (m', v, y))) := by
  change (sg xs (fun u v => F2Span.bind (pullbackRact dualNumIdOpHom M m u)
      (fun m' => F2Span.single (m', v, y))) + sg xs (fun _ _ => 0)) +
    F2Span.bind (dualNumAlg.barIntDiff xs) (fun xs' => F2Span.single (m, xs', y)) = _
  rw [D0, sg_zero]
  simp only [pbU, core]

theorem bd0 {β : Type} (M : LeftAInfMod dualNumAlg β) (h : ∀ u m, M.act u m = 0)
    (t : BarBasis Unit β Unit) :
    barDiff dualNumAlg (pullbackRact dualNumIdOpHom M) dualNumTrivMod.act t = 0 := by
  obtain ⟨m, xs, y⟩ := t
  rw [bdU]
  simp only [h, core, sg_zero]

theorem bd0' {β : Type} (M : LeftAInfMod dualNumAlg β) (h : ∀ u m, M.act u m = 0)
    (b : F2Span (BarBasis Unit β Unit)) : F2Span.bind b
    (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M) dualNumTrivMod.act) = 0 := by
  rw [show barDiff dualNumAlg (pullbackRact dualNumIdOpHom M) dualNumTrivMod.act =
    fun _ => 0 from funext (bd0 M h)]
  exact bind_fzero b

def M1 : LeftAInfMod dualNumAlg Bool where
  act := sepMod1Act
  ainf_eq := by
    intro xs y
    change sg xs (fun _ _ => 0) + _ = 0
    rw [D0, sg_zero, zero_add]; rfl

theorem s2t (u : List Unit) : sepMod2Act u true = 0 := by
  rcases u with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
theorem s2s (u v : List Unit) (y : Bool) :
    F2Span.bind (sepMod2Act v y) (fun y' => sepMod2Act u y') = 0 := by
  cases y with
  | true => rw [s2t]; rfl
  | false =>
    rcases v with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
    · rfl
    · rfl
    · exact s2t u
    · rfl

def M2 : LeftAInfMod dualNumAlg Bool where
  act := sepMod2Act
  ainf_eq := by
    intro xs y
    change sg xs (fun u v => F2Span.bind (sepMod2Act v y) (fun y' => sepMod2Act u y')) + _ = 0
    rw [D0]
    simp only [s2s, sg_zero, core]

abbrev BU := BarBasis Unit Bool Unit
def d2 : BU → F2Span BU :=
  barDiff dualNumAlg (pullbackRact dualNumIdOpHom M2) dualNumTrivMod.act

theorem d2t (xs : List Unit) (y : Unit) : d2 (true, xs, y) = 0 := by
  refine (bdU M2 true xs y).trans ?_
  change sg xs (fun u v => F2Span.bind (sepMod2Act u true) _) = 0
  simp only [s2t, core, sg_zero]
theorem d2f0 (y : Unit) : d2 (false, [], y) = 0 := by
  refine (bdU M2 false [] y).trans ?_
  rw [sg_nil]; rfl
theorem d2f1 (a y : Unit) : d2 (false, [a], y) = 0 := by
  refine (bdU M2 false [a] y).trans ?_
  rw [sg_cons, sg_nil]; exact add_zero (0 : F2Span BU)
theorem d2f2 (a b : Unit) (xs : List Unit) (y : Unit) :
    d2 (false, a :: b :: xs, y) = F2Span.single (true, xs, y) := by
  refine (bdU M2 false (a :: b :: xs) y).trans ?_
  rw [sg_cons, sg_cons, sg_first _ _ (fun _ _ _ => rfl)]
  change (0 : F2Span BU) + (0 + F2Span.single (true, xs, y)) = _
  rw [zero_add, zero_add]

def hh : BU → F2Span BU
  | (true, xs, y) => F2Span.single (false, () :: () :: xs, y)
  | (false, _, _) => 0
def pr : BU → F2Span BU
  | (false, [], _) => F2Span.single (false, [], ())
  | (false, [_], _) => F2Span.single (false, [()], ())
  | _ => 0

theorem htpy (t : BU) : F2Span.single t + pr t = F2Span.bind (d2 t) hh + F2Span.bind (hh t) d2 := by
  obtain ⟨m, xs, y⟩ := t
  cases m with
  | true =>
    rw [d2t]
    change F2Span.single (true, xs, y) + 0 = 0 + d2 (false, () :: () :: xs, y)
    rw [d2f2, add_comm]
  | false =>
    rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
    · rw [d2f0]
      exact (self (F2Span.single ((false, [], y) : BU))).trans (add_zero (0 : F2Span BU)).symm
    · rw [d2f1]
      exact (self (F2Span.single ((false, [a], y) : BU))).trans (add_zero (0 : F2Span BU)).symm
    · rw [d2f2]
      rfl

theorem htpy' (x : F2Span BU) : x + F2Span.bind x pr =
    F2Span.bind (F2Span.bind x d2) hh + F2Span.bind (F2Span.bind x hh) d2 := by
  rw [bind_bind, bind_bind, ← bind_fadd]
  simp only [← htpy]
  rw [bind_fadd]
  exact congrArg (· + F2Span.bind x pr) (bind_pure x).symm

noncomputable def sp (p : ZMod 2 × ZMod 2) : F2Span BU :=
  p.1 • F2Span.single (false, [], ()) + p.2 • F2Span.single (false, [()], ())

theorem pr_sp (x : F2Span BU) : ∃ p, F2Span.bind x pr = sp p := by
  induction x using ind with
  | h0 => exact ⟨(0, 0), by simp only [sp, zero_smul, add_zero]; rfl⟩
  | h1 t =>
    obtain ⟨m, xs, y⟩ := t
    cases m with
    | true => exact ⟨(0, 0), by simp only [sp, zero_smul, add_zero]; rfl⟩
    | false =>
      rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
      · exact ⟨(1, 0), by simp only [sp, zero_smul, one_smul, add_zero]; rfl⟩
      · exact ⟨(0, 1), by simp only [sp, zero_smul, one_smul, zero_add]; rfl⟩
      · exact ⟨(0, 0), by simp only [sp, zero_smul, add_zero]; rfl⟩
  | h2 x y hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    refine ⟨(p.1 + q.1, p.2 + q.2), ?_⟩
    rw [bind_add, hp, hq]
    simp only [sp, add_smul]
    abel

theorem bind_smul {α β : Type} (c : ZMod 2) (s : F2Span α) (f : α → F2Span β) :
    F2Span.bind (c • s) f = c • F2Span.bind s f := by
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
  · rw [zero_smul, zero_smul]; rfl
  · rw [one_smul, one_smul]

theorem sp_cyc (p : ZMod 2 × ZMod 2) : F2Span.bind (sp p) d2 = 0 := by
  rw [sp, bind_add, bind_smul, bind_smul, bind_single, bind_single, d2f0, d2f1, smul_zero,
    smul_zero, add_zero]

theorem p5 (hd1 : ∀ t, F2Span.bind
        (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M1) dualNumTrivMod.act t)
        (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M1) dualNumTrivMod.act) = F2Span.zero)
    (hd2 : ∀ t, F2Span.bind (d2 t) d2 = F2Span.zero) :
    ¬ Nonempty (F2Iso
      (homologyVec (spanChain
        (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M1) dualNumTrivMod.act) hd1))
      (homologyVec (spanChain d2 hd2))) := by
  rintro ⟨e⟩
  have h0 : ∀ u m, M1.act u m = 0 := fun _ _ => rfl
  let G : ZMod 2 × ZMod 2 → Homology (spanChain d2 hd2) := fun p =>
    homologyClass ⟨sp p, sp_cyc p⟩
  have hG : Function.Surjective G := by
    intro z
    induction z using Quot.ind with | _ z =>
    obtain ⟨x, hx⟩ := z
    replace hx : F2Span.bind x d2 = 0 := hx
    obtain ⟨p, hp⟩ := pr_sp x
    refine ⟨p, Quot.sound ⟨F2Span.bind x hh, ?_⟩⟩
    change sp p + x = F2Span.bind (F2Span.bind x hh) d2
    rw [← hp, add_comm, htpy', hx]
    exact zero_add _
  haveI : Finite (Homology (spanChain d2 hd2)) := Finite.of_surjective G hG
  let k : ℕ → Homology (spanChain
      (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M1) dualNumTrivMod.act) hd1) := fun n =>
    homologyClass ⟨F2Span.single (true, List.replicate n (), ()), bd0' M1 h0 _⟩
  have hk : Function.Injective k := by
    intro n n' h
    have h2 := inv _ (cf fun t : BU => if t.2.1.length = n then 1 else 0)
      (fun x y => cf_add _ x y) (fun b => (congrArg (cf _) (bd0' M1 h0 b)).trans (cf_zero _))
      _ _ h
    simp only [cf_single, List.length_replicate, if_true] at h2
    by_contra hne
    rw [if_neg (fun h => hne h.symm)] at h2
    exact absurd h2 (by decide)
  have he : Function.Injective e.toLin.toFun := fun a b h => by
    have := congrArg e.invLin.toFun h
    rwa [e.left_inv, e.left_inv] at this
  exact not_injective_infinite_finite (fun n => e.toLin.toFun (k n)) (he.comp hk)

theorem p4c (hd2 : ∀ t, F2Span.bind
        (barDiff dualNumAlg (pullbackRact dualNumIdOpHom dualNumTrivMod) dualNumTrivMod.act t)
        (barDiff dualNumAlg (pullbackRact dualNumIdOpHom dualNumTrivMod) dualNumTrivMod.act) =
        F2Span.zero) :
      let C : F2Chain (F2Span (BarBasis Unit Unit Unit)) :=
        spanChain (barDiff dualNumAlg (pullbackRact dualNumIdOpHom dualNumTrivMod) dualNumTrivMod.act) hd2
      ∀ n : Nat, ∃ (hc : C.d.toFun (F2Span.single ((), List.replicate n (), ())) = F2Span.zero),
        homologyClass (C := C) ⟨F2Span.single ((), List.replicate n (), ()), hc⟩ ≠
        homologyZero C := by
  intro C n
  have h0 : ∀ u m, dualNumTrivMod.act u m = 0 := fun _ _ => rfl
  refine ⟨bd0' dualNumTrivMod h0 _, fun h => ?_⟩
  have h2 := inv C (cf fun _ => 1) (fun x y => cf_add _ x y)
    (fun b => (congrArg (cf _) (bd0' dualNumTrivMod h0 b)).trans (cf_zero _)) _ _ h
  have h3 : (1 : ZMod 2) = 0 := h2
  exact absurd h3 (by decide)
end P315525

open OMA.S_mo_315525 P315525 in
theorem OMA.solution : type_of% @OMA.S_mo_315525.main := by
  refine ⟨fun α μ A f M => ⟨part1a f M, part1s f M⟩,
    fun α μ ν A R N t => part1b R.ract R.ainf_eq N t,
    ⟨dA, dF, regM dA, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl,
      fun h => single_ne _ (h .v0 .e), cup_id, .v0, (.v1, [], .v0), obstr⟩,
    fun α μ ν A B N => part3a B N,
    fun α μ ν A hc M hs N => part3b hc M hs N,
    fun α A f h x y => p4a f h x y,
    fun α ν A L => ⟨actH L, actH_ind L⟩,
    p4c, ?_⟩
  have e0 : M1.act [] = M2.act [] := funext fun _ => rfl
  have e1 : ∀ a, M1.act [a] = M2.act [a] := fun _ => funext fun _ => rfl
  exact ⟨M1, M2, part1b _ (part1a dualNumIdOpHom M1) dualNumTrivMod,
    part1b _ (part1a dualNumIdOpHom M2) dualNumTrivMod, rfl, rfl,
    ⟨mpIso M1 M2 e0, actH M1, actH M2, actH_ind M1, actH_ind M2, mp_act M1 M2 e0 e1⟩,
    p5 _ _⟩
