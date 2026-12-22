import OMAStatements.S_mo_355854
import Mathlib

namespace OMA.S_mo_355854

noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/erdos-132.R1.H2.R1.H1.lean#L252-L258 (via LTS Wiki)
private lemma dist_line_sq {ι : Type} [Fintype ι] (q0 v w : E ι) (t : ℝ) :
    dist w (q0 + t • v) ^ 2 = ‖w - q0‖ ^ 2 - 2 * t * inner ℝ (w - q0) v + t ^ 2 * ‖v‖ ^ 2 := by
  have h : w - (q0 + t • v) = (w - q0) - t • v := by
    abel
  rw [dist_eq_norm, h, norm_sub_sq_real]
  simp only [norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem steiner_ball {ι : Type} [Fintype ι] (v c : E ι) (hv : v ≠ 0) :
    steiner v (Metric.ball c 1) = Metric.ball (proj v c) 1 := by
  ext x
  let u := inner ℝ x v / ‖v‖ ^ 2
  let w := inner ℝ c v / ‖v‖ ^ 2
  let R := Real.sqrt ((1 - ‖c - x‖ ^ 2) / ‖v‖ ^ 2 + (u-w)^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
  have hdot : inner ℝ (c - x) v = (w-u) * ‖v‖^2 := by
    rw [inner_sub_left, sub_mul]
    dsimp [w, u]
    rw [div_mul_cancel₀ _ hv2.ne', div_mul_cancel₀ _ hv2.ne']
  have hline (t : ℝ) : x + t • v ∈ Metric.ball c 1 ↔ |t+u-w| < R := by
    rw [Metric.mem_ball, dist_comm, ← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1),
      dist_line_sq, hdot]
    dsimp [R]
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs, ← sub_lt_iff_lt_add,
      lt_div_iff₀ hv2]
    constructor <;> intro h <;> linarith only [h]
  have hsec : {t : ℝ | x + t • v ∈ Metric.ball c 1} =
      Set.Ioo (w-u-R) (w-u+R) := by
    ext t
    rw [Set.mem_ofPred_eq, hline, abs_lt, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  have hproj : x ∈ Metric.ball (proj v c) 1 ↔ x + w • v ∈ Metric.ball c 1 := by
    rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm]
    change ‖x - (c - w • v)‖ < 1 ↔ _
    rw [show x - (c - w • v) = x + w • v - c by abel]
  change 2 * |u| < MeasureTheory.volume.real {t : ℝ | x + t • v ∈ Metric.ball c 1} ↔ _
  rw [hsec, Real.volume_real_Ioo_of_le (by linarith only [hR]), hproj, hline,
    show w + u - w = u by ring]
  constructor <;> intro h <;> linarith only [h]

theorem centers_eq {ι : Type} [Fintype ι] {a b : E ι}
    (h : Metric.ball a 1 = Metric.ball b 1) : a = b := by
  by_contra hab
  have hr : 0 < ‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have h1 : ‖a-b‖ < 1 := by
    rw [← dist_eq_norm, ← Metric.mem_ball, ← h]
    exact Metric.mem_ball_self zero_lt_one
  let t := ‖a-b‖⁻¹
  have ht : 1 < t := one_lt_inv₀ hr |>.mpr h1
  have he : t * ‖a-b‖ = 1 := inv_mul_cancel₀ hr.ne'
  have hx : b + t • (a-b) ∈ Metric.ball a 1 := by
    rw [Metric.mem_ball, dist_eq_norm,
      show b + t • (a-b) - a = (t-1) • (a-b) by rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht), sub_mul, he]
    linarith only [hr]
  rw [h, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans ht), he] at hx
  exact lt_irrefl _ hx


theorem normal_ne {ι : Type} [Fintype ι] (a : Action ι) : normal a ≠ 0 := by
  classical
  cases a with
  | zero i => simp [normal, EuclideanSpace.single]
  | avg i j hij =>
    intro h
    have e := congrArg (fun z : E ι => z i) h
    simp [normal, EuclideanSpace.single, hij] at e

-- Generalized from Fin 2 to arbitrary finite index types.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/mo-269479.lean#L56-L58 (via LTS Wiki)
private theorem coord {ι : Type} [Fintype ι] [DecidableEq ι] (x : E ι) (i : ι) :
    inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i := by
  simp [EuclideanSpace.inner_single_right]

theorem project_act {ι : Type} [Fintype ι] (a : Action ι) (x : ι → ℝ) :
    steiner (normal a) (ballOf x) = ballOf (act a x) := by
  classical
  unfold ballOf
  rw [steiner_ball _ _ (normal_ne a)]
  apply congrArg (fun c : E ι => Metric.ball c 1)
  unfold proj
  rw [← real_inner_self_eq_norm_sq]
  ext k
  cases a with
  | zero i =>
    by_cases h : k = i <;> simp [normal, coord, act, h]
  | avg i j hij =>
    simp only [normal, inner_sub_right, coord]
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [act, hi, hj, hij, Ne.symm hij] <;> ring


theorem ball_inj {ι : Type} [Fintype ι] : Function.Injective (@ballOf ι _) := by
  intro x y h
  exact congrArg (fun z : E ι => z.ofLp) (centers_eq h)

theorem steinerStep_ball {ι : Type} [Fintype ι] (p : Policy ι) (x : ι → ℝ) :
    steinerStep p (ballOf x) = (advance p x).map ballOf := by
  have h : ∃ z, ballOf x = ballOf z := ⟨x, rfl⟩
  unfold steinerStep advance
  rw [dif_pos h, ← ball_inj h.choose_spec]
  cases p (see x) <;> simp [project_act]

theorem sim_ball {ι : Type} [Fintype ι] (p : Policy ι) :
    Sim (advance p) (steinerStep p) (fun x s => s = ballOf x) := by
  rintro x _ rfl
  constructor
  · intro h
    rw [steinerStep_ball, h]
    rfl
  · intro y h
    refine ⟨ballOf y, rfl, Relation.TransGen.single ?_⟩
    unfold arc
    rw [steinerStep_ball, h]
    rfl

private theorem sim_respects {α β : Type} {f : α → Option α} {g : β → Option β}
    {R : α → β → Prop} (h : Sim f g R) : StateTransition.Respects f g R := by
  intro x y hr
  cases e : f x with
  | none => exact (h x y hr).1 e
  | some x' => exact (h x y hr).2 x' e

theorem sim_finish {α β : Type} {f : α → Option α} {g : β → Option β}
    {R : α → β → Prop} (h : Sim f g R) (x : α) (y : β) (hr : R x y) :
    (∀ z, Finish f x z → ∃ w, Finish g y w ∧ R z w) ∧
    (∀ w, Finish g y w → ∃ z, Finish f x z ∧ R z w) := by
  have hs := sim_respects h
  constructor
  · intro z hz
    obtain ⟨w, hw, ew⟩ := StateTransition.tr_eval hs hr
      (StateTransition.mem_eval.mpr (show StateTransition.Reaches f x z ∧ f z = none from hz))
    exact ⟨w, StateTransition.mem_eval.mp ew, hw⟩
  · intro w hw
    obtain ⟨z, hz, ez⟩ := StateTransition.tr_eval_rev hs hr
      (StateTransition.mem_eval.mpr (show StateTransition.Reaches g y w ∧ g w = none from hw))
    exact ⟨z, StateTransition.mem_eval.mp ez, hz⟩

theorem sim_trans {α β γ : Type} {f : α → Option α} {g : β → Option β} {k : γ → Option γ}
    {R : α → β → Prop} {S : β → γ → Prop} (h : Sim f g R) (j : Sim g k S) :
    Sim f k (fun x z => ∃ y, R x y ∧ S y z) := by
  rintro x z ⟨y, hr, hs⟩
  refine ⟨fun e => (j y z hs).1 ((h x y hr).1 e), ?_⟩
  intro x' e
  obtain ⟨y', hr', a⟩ := (h x y hr).2 x' e
  obtain ⟨z', hs', b⟩ := StateTransition.tr_reaches₁ (sim_respects j) hs
    (show StateTransition.Reaches₁ g y y' from a)
  exact ⟨z', ⟨y', hr', hs'⟩, b⟩


theorem finite_obs (ι : Type) [Fintype ι] : Finite (Obs ι) := by
  classical
  unfold Obs
  infer_instance

theorem wire_bound (Q ι : Type) [Fintype Q] [Fintype ι] :
    Fintype.card (Wire Q ι) ≤ Fintype.card ι +
      (Fintype.card ι * Fintype.card ι + 2) * Fintype.card Q := by
  classical
  let code : Action ι → ι × ι
    | .zero i => (i, i)
    | .avg i j _ => (i, j)
  have hc : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> simp only [code, Prod.mk.injEq] <;> grind
  have h := Fintype.card_le_of_injective code hc
  rw [Fintype.card_prod] at h
  simp only [Wire, Fintype.card_sum, Fintype.card_prod]
  rw [add_mul]
  have := Nat.mul_le_mul_right (Fintype.card Q) h
  omega

def dataAct {Q ι : Type} : Action ι → Action (Wire Q ι)
  | .zero i => .zero (.inl i)
  | .avg i j h => .avg (.inl i) (.inl j) (fun e => h (Sum.inl.inj e))

def doneAct {ι : Type} (o : Obs ι) : Action ι → Prop
  | .zero i => o.1 i
  | .avg i j _ => o.2 i j

theorem doneAct_after {ι : Type} (a : Action ι) (x : ι → ℝ) : doneAct (see (act a x)) a := by
  cases a <;> simp [doneAct, see, act]

theorem doneAct_fixed {ι : Type} (a : Action ι) (x : ι → ℝ) (h : doneAct (see x) a) :
    act a x = x := by
  funext k
  cases a with
  | zero i =>
    change x i = 0 at h
    by_cases e : k = i <;> simp [act, e, h]
  | avg i j _ =>
    change x i = x j at h
    by_cases e : k = i <;> by_cases d : k = j <;> simp [act, e, d, h]

theorem act_data {Q ι : Type} (a : Action ι) (x : ι → ℝ) (u : Q → ℝ)
    (v : Action ι × Q → ℝ) (w : Q → ℝ) :
    act (dataAct a) (layout x u v w) = layout (act a x) u v w := by
  funext k
  cases k <;> cases a <;> simp [act, dataAct, layout] <;> split_ifs <;> grind

namespace Clock

open scoped Classical

variable {Q ι : Type}

def pick {α : Type} (f : α → Prop) : Option α :=
  if h : ∃ i, ¬ f i then some h.choose else none

theorem pick_pin {α : Type} (i : α) {r : ℝ} (hr : 0 < r) :
    pick (fun j => pin i r j = 0) = some i := by
  have h : ∃ j, ¬ pin i r j = 0 := ⟨i, by simp [pin,hr.ne']⟩
  rw [pick, dif_pos h]
  exact congrArg some (by
    by_contra hn
    exact h.choose_spec (if_neg hn))

theorem pick_off {α : Type} :
    pick (fun j => (0 : α → ℝ) j = 0) = none := by simp [pick]

/-- Three banks carry a positive marker forward. For each pair of consecutive
banks there is only one possible direction, so erasing the sender is unambiguous. -/
def router (p : Program Q ι) (o : Obs ι) :
    Option Q → Option (Action ι × Q) → Option Q → Option (Action (Wire Q ι))
  | some q, none, none =>
    (p q o).map fun a => .avg (.inr (.inl q)) (.inr (.inr (.inl a))) (by simp)
  | some q, some _, none => some (.zero (.inr (.inl q)))
  | none, some a, none =>
    if doneAct o a.1 then
      some (.avg (.inr (.inr (.inl a))) (.inr (.inr (.inr a.2))) (by simp))
    else some (dataAct a.1)
  | none, some a, some _ => some (.zero (.inr (.inr (.inl a))))
  | none, none, some q =>
    some (.avg (.inr (.inr (.inr q))) (.inr (.inl q)) (by simp))
  | some _, none, some q => some (.zero (.inr (.inr (.inr q))))
  | _, _, _ => none

def policy (p : Program Q ι) : Policy (Wire Q ι) := fun o =>
  router p (fun i => o.1 (.inl i), fun i j => o.2 (.inl i) (.inl j))
    (pick fun i => o.1 (.inr (.inl i)))
    (pick fun i => o.1 (.inr (.inr (.inl i))))
    (pick fun i => o.1 (.inr (.inr (.inr i))))

theorem fire (p : Program Q ι) (x : ι → ℝ) (u : Q → ℝ) (v : Action ι × Q → ℝ)
    (w : Q → ℝ) :
    advance (policy p) (layout x u v w) =
      (router p (see x) (pick fun i => u i = 0) (pick fun i => v i = 0)
        (pick fun i => w i = 0)).map fun a => act a (layout x u v w) := rfl

variable (p : Program Q ι) (x : ι → ℝ)

theorem send (q : Q) (a : Action ι × Q) (h : p q (see x) = some a) {r : ℝ}
    (hr : 0 < r) :
    Relation.TransGen (arc (advance (policy p)))
      (layout x (pin q r) 0 0) (layout x 0 (pin a (r/2)) 0) := by
  have hp : 0 < r/2 := by positivity
  apply Relation.TransGen.tail (b := layout x (pin q (r/2)) (pin a (r/2)) 0)
  · apply Relation.TransGen.single
    rw [arc, fire, pick_pin q hr, pick_off, pick_off, router, h, Option.map_some,
      Option.map_some]
    apply congrArg some
    funext i
    rcases i with i | q' | a' | v <;> simp [act,layout,pin]
    grind
  · rw [arc, fire, pick_pin q hp, pick_pin a hp, pick_off, router, Option.map_some]
    apply congrArg some
    funext i
    rcases i with i | q' | a' | v <;> simp [act,layout,pin]
    grind

theorem commit (a : Action ι × Q) (h : doneAct (see x) a.1) {r : ℝ} (hr : 0 < r) :
    Relation.TransGen (arc (advance (policy p)))
      (layout x 0 (pin a r) 0) (layout x 0 0 (pin a.2 (r/2))) := by
  have hp : 0 < r/2 := by positivity
  apply Relation.TransGen.tail (b := layout x 0 (pin a (r/2)) (pin a.2 (r/2)))
  · apply Relation.TransGen.single
    rw [arc, fire, pick_off, pick_pin a hr, router, if_pos h, Option.map_some]
    apply congrArg some
    funext i
    rcases i with i | q' | a' | v <;> simp [act,layout,pin]
    grind
  · rw [arc, fire, pick_off, pick_pin a hp, pick_pin a.2 hp, router, Option.map_some]
    apply congrArg some
    funext i
    rcases i with i | q' | a' | v <;> simp [act,layout,pin]
    grind

theorem back (q : Q) {r : ℝ} (hr : 0 < r) :
    Relation.TransGen (arc (advance (policy p)))
      (layout x 0 0 (pin q r)) (layout x (pin q (r/2)) 0 0) := by
  have hp : 0 < r/2 := by positivity
  apply Relation.TransGen.tail (b := layout x (pin q (r/2)) 0 (pin q (r/2)))
  · apply Relation.TransGen.single
    rw [arc, fire, pick_off, pick_off, pick_pin q hr, router, Option.map_some]
    apply congrArg some
    funext i
    rcases i with i | q' | a' | v <;> simp [act,layout,pin]
    grind
  · rw [arc, fire, pick_pin q hp, pick_off, router, Option.map_some]
    apply congrArg some
    funext i
    rcases i with i | q' | a' | v <;> simp [act,layout,pin]
    grind

end Clock

open Clock in
theorem prog_sim {Q ι : Type} (p : Program Q ι) :
    ∃ u : Policy (Wire Q ι), Sim (prog p) (advance u)
      (fun s x => ∃ r : ℝ, 0 < r ∧ x = display s r) := by
  classical
  refine ⟨policy p, ?_⟩
  rintro ⟨q,x⟩ _ ⟨r,hr,rfl⟩
  cases he : p q (see x) with
  | none =>
    constructor
    · intro _
      simp only [display,fire,pick_pin q hr,pick_off,router,he,Option.map_none]
    · intro s h
      simp [prog,he] at h
  | some a =>
    constructor
    · intro h
      simp [prog,he] at h
    · intro s h
      simp only [prog,he,Option.map_some, Option.some.injEq] at h
      subst s
      have hp : 0 < r/2 := by positivity
      have hp' : 0 < r/2/2 := by positivity
      refine ⟨_, ⟨r/2/2/2, by positivity, rfl⟩, ?_⟩
      have reach : Relation.TransGen (arc (advance (policy p))) (layout x (pin q r) 0 0)
          (layout (act a.1 x) 0 (pin a (r/2)) 0) := by
        by_cases ha : doneAct (see x) a.1
        · rw [doneAct_fixed a.1 x ha]
          exact send p x q a he hr
        · apply Relation.TransGen.tail (send p x q a he hr)
          rw [arc, fire, pick_off, pick_pin a hp, router, if_neg ha,
            Option.map_some, act_data]
      exact (reach.trans (commit p _ a (doneAct_after a.1 x) hp)).trans (back p _ a.2 hp')

theorem geom_sim {Q ι : Type} [Fintype Q] [Fintype ι] (p : Program Q ι) :
    ∃ u : Policy (Wire Q ι), Sim (prog p) (steinerStep u)
      (fun s X => ∃ r : ℝ, 0 < r ∧ X = ballOf (display s r)) := by
  obtain ⟨u,h⟩ := prog_sim p
  have ht := sim_trans h (sim_ball u)
  refine ⟨u, ?_⟩
  rintro s _ ⟨r,hr,rfl⟩
  obtain ⟨hh, hs⟩ := ht s (ballOf (display s r)) ⟨_,⟨r,hr,rfl⟩,rfl⟩
  refine ⟨hh, fun t he => ?_⟩
  obtain ⟨X,⟨_,⟨a,ha,rfl⟩,rfl⟩,hp⟩ := hs t he
  exact ⟨_,⟨a,ha,rfl⟩,hp⟩

theorem display_unique {Q ι : Type} {s t : Q × (ι → ℝ)} {r u : ℝ}
    (hr : 0 < r) (h : display s r = display t u) : s = t := by
  classical
  apply Prod.ext
  · by_contra hn
    have he : pin s.1 r s.1 = pin t.1 u s.1 := congrFun h (.inr (.inl s.1))
    simp [pin, hn, hr.ne'] at he
  · exact funext fun i => congrFun h (.inl i)

theorem realize_unique {Q : Type} {c d : Cfg Q} {s : Proc Q × (Reg → ℝ)}
    (hc : realize c s) (hd : realize d s) : c = d := by
  obtain ⟨r,hr,rfl⟩ := hc
  obtain ⟨t,_,h⟩ := hd
  have he : r = t := congrFun (congrArg Prod.snd h) Reg.base
  subst t
  have hi := (pow_right_strictAnti₀ (show (0:ℝ) < 1/2 by norm_num) (by norm_num)).injective
  refine Prod.ext (congrArg (fun s => s.1.2) h) (Prod.ext ?_ ?_)
  · exact hi (mul_left_cancel₀ hr.ne' (congrFun (congrArg Prod.snd h) Reg.left))
  · exact hi (mul_left_cancel₀ hr.ne' (congrFun (congrArg Prod.snd h) Reg.right))

/-- Halve the chosen register by averaging against zero and clearing the scratch
slot. For a positive decrement, halve the base and the other register instead. -/
private def micro {Q : Type} (m : Machine Q) : Program (Proc Q) Reg := by
  classical
  exact fun (p,q) o =>
    match p with
    | .ready =>
      match m q with
      | .stop => none
      | .incA i => some (.avg .left .tmp (by decide), .clear, i)
      | .incB i => some (.avg .right .tmp (by decide), .clear, i)
      | .decA i j => if o.2 .left .base then some (.zero .tmp, .ready, i)
                     else some (.avg .base .tmp (by decide), .beforeB, j)
      | .decB i j => if o.2 .right .base then some (.zero .tmp, .ready, i)
                     else some (.avg .base .tmp (by decide), .beforeA, j)
    | .clear => some (.zero .tmp, .ready, q)
    | .beforeA => some (.zero .tmp, .doA, q)
    | .beforeB => some (.zero .tmp, .doB, q)
    | .doA => some (.avg .left .tmp (by decide), .clear, q)
    | .doB => some (.avg .right .tmp (by decide), .clear, q)

private theorem small {r : ℝ} (hr : 0 < r) (a : ℕ) :
    r * (1 / 2) ^ (a + 1) ≠ r :=
  (mul_lt_of_lt_one_right hr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))).ne

private theorem micro_head {Q : Type} {m : Machine Q} {s z : Proc Q × (Reg → ℝ)}
    (a : Action Reg) (i : Proc Q) (h : micro m s.1 (see s.2) = some (a, i))
    (t : Relation.TransGen (arc (prog (micro m))) (i,act a s.2) z) :
    Relation.TransGen (arc (prog (micro m))) s z :=
  t.head (by simp [arc, prog, h])

theorem realize_sim {Q : Type} [Fintype Q] (m : Machine Q) :
    ∃ p : Program (Proc Q) Reg, Sim (step m) (prog p) (@realize Q) := by
  refine ⟨micro m, ?_⟩
  rintro ⟨q,a,b⟩ _ ⟨r,hr,rfl⟩
  constructor
  · cases e : m q <;> simp [step, e, prog, micro, encode]
  intro c h
  cases e : m q with
  | stop => simp [step,e] at h
  | incA i =>
    simp [step,e] at h
    subst c
    refine ⟨_, ⟨r,hr,rfl⟩, micro_head (.avg .left .tmp (by decide))
      (.clear,i) (by simp [micro, encode, e]) (.single ?_)⟩
    simp only [arc, prog, micro, encode, Option.map_some, Option.some.injEq]
    refine Prod.ext rfl ?_
    funext j
    cases j <;> simp [act, pow_succ]
    ring
  | incB i =>
    simp [step,e] at h
    subst c
    refine ⟨_, ⟨r,hr,rfl⟩, micro_head (.avg .right .tmp (by decide))
      (.clear,i) (by simp [micro, encode, e]) (.single ?_)⟩
    simp only [arc, prog, micro, encode, Option.map_some, Option.some.injEq]
    refine Prod.ext rfl ?_
    funext j
    cases j <;> simp [act, pow_succ]
    ring
  | decA i j =>
    cases a with
    | zero =>
      simp [step,e] at h
      subst c
      refine ⟨_, ⟨r,hr,rfl⟩, .single ?_⟩
      simp [arc, prog, micro, encode, see, e]
      funext k
      cases k <;> simp [act]
    | succ a =>
      simp [step,e] at h
      subst c
      refine ⟨_, ⟨r/2,by positivity,rfl⟩, micro_head (.avg .base .tmp (by decide))
        (.beforeB,j) (by
          simp only [micro, encode, see, e]
          exact if_neg (small hr _))
        (micro_head (.zero .tmp) (.doB,j) rfl
        (micro_head (.avg .right .tmp (by decide)) (.clear,j) rfl (.single ?_)))⟩
      simp only [arc, prog, micro, encode, Option.map_some, Option.some.injEq]
      refine Prod.ext rfl ?_
      funext k
      cases k <;> simp [act, pow_succ] <;> ring
  | decB i j =>
    cases b with
    | zero =>
      simp [step,e] at h
      subst c
      refine ⟨_, ⟨r,hr,rfl⟩, .single ?_⟩
      simp [arc, prog, micro, encode, see, e]
      funext k
      cases k <;> simp [act]
    | succ b =>
      simp [step,e] at h
      subst c
      refine ⟨_, ⟨r/2,by positivity,rfl⟩, micro_head (.avg .base .tmp (by decide))
        (.beforeA,j) (by
          simp only [micro, encode, see, e]
          exact if_neg (small hr _))
        (micro_head (.zero .tmp) (.doA,j) rfl
        (micro_head (.avg .left .tmp (by decide)) (.clear,j) rfl (.single ?_)))⟩
      simp only [arc, prog, micro, encode, Option.map_some, Option.some.injEq]
      refine Prod.ext rfl ?_
      funext k
      cases k <;> simp [act, pow_succ] <;> ring

theorem decode {Q : Type} [Fintype Q] (c d : Cfg Q) (X : Set (E (SpaceIndex Q)))
    (hc : represents c X) (hd : represents d X) : c = d := by
  obtain ⟨r,u,hr,hu,rfl⟩ := hc
  obtain ⟨t,v,ht,_,h⟩ := hd
  have he := display_unique hu (ball_inj h)
  exact realize_unique (s := encode c r) ⟨r,hr,rfl⟩ ⟨t,ht,he⟩

theorem machine_sim {Q : Type} [Fintype Q] (m : Machine Q) :
    ∃ u : Policy (SpaceIndex Q), Sim (step m) (steinerStep u) represents := by
  obtain ⟨p,hp⟩ := realize_sim m
  obtain ⟨u,hu⟩ := geom_sim p
  have ht := sim_trans hp hu
  refine ⟨u, ?_⟩
  rintro c _ ⟨r,t,hr,ht',rfl⟩
  obtain ⟨hh,hs⟩ := ht c (ballOf (display (encode c r) t))
    ⟨_,⟨r,hr,rfl⟩,⟨t,ht',rfl⟩⟩
  refine ⟨hh, fun d he => ?_⟩
  obtain ⟨X,⟨_,⟨a,ha,rfl⟩,⟨b,hb,h⟩⟩,hz⟩ := hs d he
  exact ⟨X,⟨a,b,ha,hb,h⟩,hz⟩

end

end OMA.S_mo_355854

open OMA.S_mo_355854

theorem OMA.solution : type_of% @OMA.S_mo_355854.main := by
  refine ⟨fun ι _ => ⟨finite_obs ι, fun a => ⟨normal_ne a,project_act a⟩⟩,
    fun Q ι _ _ => ⟨wire_bound Q ι,geom_sim⟩, ?_⟩
  intro Q _
  refine ⟨decode, fun m => ?_⟩
  obtain ⟨u,h⟩ := machine_sim m
  refine ⟨u,h,fun c => ?_⟩
  obtain ⟨hf,hb⟩ := sim_finish h c (start c) ⟨1,1,zero_lt_one,zero_lt_one,rfl⟩
  refine ⟨fun d => ⟨hf d, ?_⟩,hb⟩
  rintro ⟨X,hX,hd⟩
  obtain ⟨e,he,h'⟩ := hb X hX
  rwa [decode d e X hd h']

