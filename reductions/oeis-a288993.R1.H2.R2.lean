import OMAReductions.R_oeis_a288993_R1

-- Reduction oeis-a288993.R1.H2.R2 of step oeis-a288993.R1.H2
-- Credit: @Qwert-ly

/-!
We reduce the conjecture to two fourth-moment inequalities on finite binary cubes.
No hypothesis mentions the limiting word, its density or a guessed limit.
Read 00, 01, 10 as A, B, C. Round each odd cut up by one bit, borrowing the
leading zero of the next image. The emitted pairs in the two phases are

    0   A -> AC    B -> AC    C -> AA
    1   A -> BA    B -> B     C -> A

Only B and C toggle the phase. At depth k, each initial phase vector has
a final vector (a permutation), and a signed score #B - #C. Each two-letter
image produces a square-square and a cubic-linear interaction in the fourth
power of the score. We bound these separately with weights (5,2,2).
-/


namespace OMA.R_oeis_a288993_R1_H2_R2
open OMA.S_oeis_a288993 Filter

section
private def Phase : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) Unit (fun _ S => Bool × S)

private instance phaseFinite (k : ℕ) : Fintype (Phase k) :=
  Nat.rec (motive := fun j => Fintype (Phase j)) (inferInstanceAs (Fintype Unit))
    (fun i inst => @instFintypeProd Bool (Phase i) _ inst) k

private abbrev Gate (S : Type) := (S ≃ S) × (S → ℝ)
private abbrev Trio (S : Type) := Gate S × Gate S × Gate S

variable {S : Type}
private noncomputable def link (x y : Gate S) : Gate S :=
  (x.1.trans y.1, fun s => x.2 s + y.2 (x.1 s))

private def fork (flip : Bool) (x y : Gate S) : Gate (Bool × S) :=
  ( { toFun := fun z => (z.1 ^^ flip, (if z.1 then y else x).1 z.2)
      invFun := fun z => (z.1 ^^ flip, (if z.1 ^^ flip then y else x).1.symm z.2)
      left_inv := by rintro ⟨b,s⟩; cases b <;> cases flip <;> simp
      right_inv := by rintro ⟨b,s⟩; cases b <;> cases flip <;> simp },
    fun z => (if z.1 then y else x).2 z.2 )

private noncomputable def liftG (t : Trio S) : Trio (Bool × S) :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  (fork false (link a c) (link b a), fork true (link a c) b, fork true (link a a) a)

private noncomputable def table (k : ℕ) : Trio (Phase k) :=
  Nat.rec (motive := fun j => Trio (Phase j))
    ((Equiv.refl _, fun _ => 0), (Equiv.refl _, fun _ => 1), (Equiv.refl _, fun _ => -1))
    (fun _ t => liftG t) k

private noncomputable def fourth [Fintype S] (x : Gate S) := ∑ s, (x.2 s)^4
private noncomputable def power4 [Fintype S] (t : Trio S) :=
  5 * fourth t.1 + 2 * fourth t.2.1 + 2 * fourth t.2.2

private noncomputable def overlap4 [Fintype S] (f : ℝ → ℝ → ℝ) (x y : Gate S) :=
  ∑ s, f (x.2 s) (y.2 (x.1 s))
private noncomputable def mix [Fintype S] (f : ℝ → ℝ → ℝ) (t : Trio S) :=
  7 * overlap4 f t.1 t.2.2 + 5 * overlap4 f t.2.1 t.1 + 2 * overlap4 f t.1 t.1

private noncomputable def ev (x y : ℝ) := 6*x^2*y^2
private noncomputable def od (x y : ℝ) := 4*(x^3*y+x*y^3)
end

/-- Mixed square terms in the fourth moments of adjacent outputs. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, 10 * mix ev (table k) ≤ 33 * power4 (table k)

/-- Signed cubic-linear correlations of adjacent outputs. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop, 2 * mix od (table k) ≤ power4 (table k)

section
variable {S : Type}
private theorem forkFourth [Fintype S] (b : Bool) (x y : Gate S) :
    fourth (fork b x y) = fourth x + fourth y := by
  unfold fourth
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  exact add_comm _ _

private theorem linkFourth [Fintype S] (x y : Gate S) :
    fourth (link x y) = fourth x + fourth y + overlap4 ev x y + overlap4 od x y := by
  unfold fourth overlap4
  rw [← Equiv.sum_comp x.1 (fun z => (y.2 z)^4)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [link, ev, od]
  ring

private theorem identity4 [Fintype S] (t : Trio S) :
    power4 (liftG t) = 18 * fourth t.1 + 7 * fourth t.2.1 + 7 * fourth t.2.2 +
      mix ev t + mix od t := by
  simp only [power4, liftG, forkFourth, linkFourth, mix]
  ring

private theorem fourthNN [Fintype S] (x : Gate S) : 0 ≤ fourth x :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem scale (hu : H1) (hl : H2) :
    ∀ᶠ k : ℕ in atTop, power4 (table (k+1)) ≤ (37/5) * power4 (table k) := by
  filter_upwards [hu,hl] with k he ho
  change power4 (liftG (table k)) ≤ _
  rw [identity4]
  unfold power4 at *
  linarith [fourthNN (table k).2.1, fourthNN (table k).2.2]



private noncomputable def mass (k : ℕ) : ℝ :=
  power4 (table k) / ((5/3 : ℝ)^k)^4

private theorem depth (hu : H1) (hl : H2) {δ : ℝ} (hp : 0 < δ) :
    ∃ k : ℕ, power4 (table k) ≤ (δ * (5/3 : ℝ)^k)^4 := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (scale hu hl)
  let q : ℝ := (37/5) / (5/3)^4
  have q0 : 0 ≤ q := by norm_num [q]
  have q1 : q < 1 := by norm_num [q]
  have h (i : ℕ) : mass (K+i) ≤ mass K * q^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc (mass K)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih q0)
      unfold mass q
      rw [← Nat.add_assoc, pow_succ (5/3 : ℝ), mul_pow, div_mul_div_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_comm _ (37/5 : ℝ)]
      exact hK _ (by omega)
  have ht : Tendsto (fun i : ℕ => mass K * q^i) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul (mass K)
  obtain ⟨i,hi⟩ := (ht.eventually_lt_const (show 0 < δ^4 by positivity)).exists
  refine ⟨K+i, ?_⟩
  rw [mul_pow]
  exact (div_le_iff₀ (by positivity : 0 < ((5/3 : ℝ)^(K+i))^4)).mp ((h i).trans hi.le)

private def pick (t : Trio S) (l : ℕ) : Gate S :=
  if l = 0 then t.1 else if l = 1 then t.2.1 else t.2.2

private theorem scoreBound [Fintype S] (t : Trio S) (l : ℕ) (s : S) :
    |(pick t l).2 s|^4 ≤ power4 t := by
  rw [← abs_pow, abs_of_nonneg (by positivity)]
  have h : ((pick t l).2 s)^4 ≤ fourth (pick t l) :=
    Finset.single_le_sum (f := fun b => ((pick t l).2 b)^4)
      (fun _ _ => by positivity) (Finset.mem_univ s)
  refine h.trans ?_
  unfold power4 pick
  split_ifs <;> linarith [fourthNN t.1, fourthNN t.2.1, fourthNN t.2.2]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65f41693dceca0a4fa5641406703829813e09777/reductions/oeis-a288993.R1.H2.R1.lean
-- The prefix lemmas, six-stage bound and final passage to the limit are
-- from our earlier reduction (credit @Qwert-ly). The phase and moment
-- arguments replacing the two parity assumptions are new.
private def W (k : ℕ) := step^[k] [0, 0]
private def w : ℕ → List ℕ
  | 0 => []
  | n + 1 => w n ++ [A (n + 1)]

private theorem nextW (k : ℕ) : W (k+1) = step (W k) :=
  Function.iterate_succ_apply' _ _ _

private theorem len (n : ℕ) : (w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [w, ih]

private def block (x y : ℕ) := step [x,y]

private theorem pair (x y : ℕ) (t : List ℕ) :
    step (x :: y :: t) = block x y ++ step t := by
  simp [block, step]

private def fit : ℕ → List ℕ → Prop
  | _, [] => True
  | p, x :: t => p + x ≤ 1 ∧ fit x t

private theorem stepFit (l : List ℕ) (p : ℕ) (hp : p ≤ 1) : fit p (step l) := by
  match l with
  | [] => trivial
  | [_] => trivial
  | x :: y :: t =>
    have h := stepFit t 0 (by decide)
    have g := stepFit t 1 (by decide)
    have f := stepFit t p hp
    rw [pair]
    rcases x with _ | _ | x <;> rcases y with _ | _ | y <;>
      simp [block, step, fit, hp, h, g, f]
termination_by l

private theorem choices {x y : ℕ} (h : x + y ≤ 1) :
    (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by omega

private theorem growth (l : List ℕ) (p : ℕ) (h : fit p l) :
    3 * (l.length / 2) ≤ (step l).length := by
  match l with
  | [] => decide
  | [_] => simp [step]
  | x :: y :: t =>
    rw [fit, fit] at h
    have ih := growth t y h.2.2
    rw [pair, List.length_append, List.length_cons, List.length_cons]
    rcases choices h.2.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num [block, step] <;> omega
termination_by l

private theorem fitW (k : ℕ) : fit 0 (W k) := by
  cases k with
  | zero => exact ⟨by decide, by decide, trivial⟩
  | succ k => rw [nextW]; exact stepFit _ _ (by decide)

private theorem longW (k : ℕ) : k + 2 ≤ (W k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [nextW]
    have h := growth _ _ (fitW k)
    by_cases hk : k = 1
    · subst k; decide
    omega

private theorem extend (l r : List ℕ) : ∃ v, step (l ++ r) = step l ++ v := by
  match l with
  | [] => exact ⟨step r, rfl⟩
  | [x] => exact ⟨step (x :: r), rfl⟩
  | x :: y :: t =>
    obtain ⟨v,h⟩ := extend t r
    exact ⟨v, by simp only [List.cons_append, pair, h, List.append_assoc]⟩

private theorem nested (k : ℕ) : ∃ r, W (k+1) = W k ++ r := by
  induction k with
  | zero => exact ⟨[1,0], rfl⟩
  | succ k ih =>
    obtain ⟨r,h⟩ := ih
    obtain ⟨v,hv⟩ := extend (W k) r
    refine ⟨v, ?_⟩
    calc
      W (k+2) = step (W k ++ r) := by rw [nextW (k+1), h]
      _ = W (k+1) ++ v := by rw [hv, nextW k]

private theorem later {i k : ℕ} (h : i ≤ k) : ∃ r, W k = W i ++ r := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := nested k
    exact ⟨u ++ v, by rw [hv, hu, List.append_assoc]⟩

private theorem diag {n k : ℕ} (h : n+1 ≤ k) : (W k)[n]? = some (A (n+1)) := by
  obtain ⟨r,hr⟩ := later h
  have hn : n < (W (n+1)).length := by have := longW (n+1); omega
  change (W k)[n]? = some ((W (n+1)).getD (n+1-1) 0)
  rw [hr, List.getElem?_append_left hn, Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ hn, List.getElem?_eq_getElem hn]

private theorem front {n k : ℕ} (h : n ≤ k) : ∃ r, W k = w n ++ r := by
  induction n with
  | zero => exact ⟨W k, rfl⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih (by omega)
    have g := diag h
    rw [hr, List.getElem?_append_right (len n).le, len, Nat.sub_self] at g
    cases r with
    | nil => simp at g
    | cons x t =>
      simp at g
      subst x
      exact ⟨t, by simp [w, hr]⟩

private theorem same {u v r t : List ℕ} (h : u ++ r = v ++ t)
    (e : u.length = v.length) : u = v := by
  have g := congrArg (List.take u.length) h
  rw [List.take_left, e, List.take_left] at g
  exact g

private theorem fixed (n : ℕ) : w (step (w n)).length = step (w n) := by
  let k := n + (step (w n)).length
  obtain ⟨r,hr⟩ := front (n := n) (k := k) (by unfold k; omega)
  obtain ⟨v,hv⟩ := extend (w n) r
  obtain ⟨t,ht⟩ := front (n := (step (w n)).length) (k := k+1) (by unfold k; omega)
  rw [nextW, hr, hv] at ht
  exact same ht.symm (len _)

private theorem fitTail (l r : List ℕ) (p : ℕ) (h : fit p (l ++ r)) :
    ∃ q, fit q r := by
  induction l generalizing p with
  | nil => exact ⟨p,h⟩
  | cons x l ih =>
    rw [List.cons_append, fit] at h
    exact ih x h.2

private theorem adjacent (n : ℕ) : A (n+1) + A (n+2) ≤ 1 := by
  obtain ⟨r,hr⟩ := front (le_refl (n+2))
  have h := fitW (n+2)
  rw [hr, w, w, List.append_assoc, List.append_assoc] at h
  obtain ⟨q,hq⟩ := fitTail (w n) _ 0 h
  simp only [List.cons_append, List.nil_append, fit] at hq
  exact hq.2.1


-- A ternary digit represents an empty carry, a zero or a one, respectively.
private def carry (s : ℕ) : List ℕ := if s = 0 then [] else [s-1]

private def tailCode : List ℕ → ℕ
  | [] => 0
  | [x] => x+1
  | _ :: _ :: t => tailCode t

private def whole : List ℕ → List ℕ
  | [] | [_] => []
  | x :: y :: t => x :: y :: whole t

private theorem splitWord (l r : List ℕ) :
    l ++ r = whole l ++ (carry (tailCode l) ++ r) ∧
    step (l ++ r) = step l ++ step (carry (tailCode l) ++ r) := by
  match l with
  | [] => simp [whole, tailCode, carry, step]
  | [x] => simp [whole, tailCode, carry, step]
  | x :: y :: t =>
    obtain ⟨h,g⟩ := splitWord t r
    constructor
    · simp only [whole, tailCode, List.cons_append, h]
    · simp only [List.cons_append, pair, g, tailCode, List.append_assoc]

private theorem smallTail (l : List ℕ) (p : ℕ) (h : fit p l) : tailCode l < 3 := by
  match l with
  | [] => decide
  | [x] => simp [fit] at h; simp [tailCode]; omega
  | x :: y :: t =>
    rw [fit, fit] at h
    exact smallTail t y h.2.2
termination_by l

-- The top stage retains the final incomplete pair. All earlier stages pass
-- complete images to the next stage and retain their own odd tail.
private def stream : ℕ → ℕ → List ℕ → List ℕ
  | 0, s, l => carry s ++ l
  | n+1, s, l => stream n (s/3) (step (carry (s%3) ++ l))

private def feed : ℕ → ℕ → List ℕ → List ℕ × ℕ
  | 0, s, l => (whole (carry s ++ l), tailCode (carry s ++ l))
  | n+1, s, l =>
    let u := carry (s%3) ++ l
    let z := feed n (s/3) (step u)
    (z.1, tailCode u + 3*z.2)

private theorem feedSpec (n s : ℕ) (l r : List ℕ) (h : ∀ p ≤ 1, fit p l) :
    stream n s (l ++ r) =
      (feed n s l).1 ++ stream n (feed n s l).2 r := by
  induction n generalizing s l r with
  | zero =>
    simp only [stream, feed]
    rw [← List.append_assoc]
    exact (splitWord (carry s ++ l) r).1
  | succ n ih =>
    let u := carry (s%3) ++ l
    have hu : fit 0 u := by
      unfold u carry
      split
      · exact h 0 (by decide)
      · simp only [List.cons_append, List.nil_append, fit]
        exact ⟨by omega, h _ (by omega)⟩
    have ht := smallTail u 0 hu
    let z := feed n (s/3) (step u)
    have hm : (tailCode u + 3*z.2) % 3 = tailCode u := by omega
    have hd : (tailCode u + 3*z.2) / 3 = z.2 := by omega
    rw [stream, ← List.append_assoc, (splitWord u r).2,
      ih _ _ _ (stepFit u)]
    change z.1 ++ stream n z.2 (step (carry (tailCode u) ++ r)) =
      z.1 ++ stream (n+1) (tailCode u + 3*z.2) r
    rw [stream, hm, hd]

private theorem emptyStream (n s : ℕ) : (stream n s []).length ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [stream, carry]; split <;> simp
  | succ n ih =>
    rw [stream]
    have h : step (carry (s%3) ++ []) = [] := by
      unfold carry
      split <;> rfl
    rw [h]
    exact ih _

-- Each base-64 digit is D + 4, with zero reserved for unlisted states.
-- The first stage is the least significant ternary digit of the index.
private def packed : ℕ :=
  0x7df000b000200000208230238c00000000000000000000000000005960008c001b00000000000000000000000000001e78001e0005c000000000000000000000000000000000000000000001861e01e78000000001861c00000000075d94000000000000001964001900074000041040041000000000000000000000000000000000000000000000065964065900000000065970000000001c71c00000000000000069a00068001b00001b6db01b6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000065964065900000000065970000000001c71900000000000000065900070001a00001f7da01a68000000000000000000000000000071c0007c002c00001f7e602698000000002fbe901e78001b9a66400000000000000000000000000000000000000000000175d70175c00000000175da00000000071c7000000000000000186000180006400006db640659000000000000000924000c400230000238e8028a000000000000000000000000000004d300080002000001965901964000000001965c0238c002371c64000000000000001964001c00068000075d68069a00001d76102184000000000c31901c70001f8a2a0000075d9009240279c000dbef88071c69a65e784

private def credit (s : ℕ) := packed / 64^s % 64

private def scan : ℕ → ℕ → List ℕ → Bool
  | d, b, [] => decide (b ≤ d)
  | d, b, x :: t => decide (0 < d + 5*x) && scan (d + 5*x - 1) b t

private def edge (s : ℕ) (l : List ℕ) : Bool :=
  let z := feed 5 s l
  (decide (z.2 < 729) && decide (0 < credit z.2)) && scan (credit s) (credit z.2) z.1

private def check (s : ℕ) : Bool :=
  decide (credit s = 0) || ((edge s [0,0,1,0] && edge s [0,0,1]) && edge s [0,0,0])

-- Evaluate all six-stage transitions in the kernel in one finite check.
set_option maxHeartbeats 4000000 in
private theorem rows : ∀ i j : Fin 27, check (27*i.val+j.val) = true := by
  decide +kernel

private theorem checked (s : ℕ) (hs : s < 729) : check s = true := by
  have h := rows ⟨s/27, by omega⟩ ⟨s%27, by omega⟩
  change check (27*(s/27)+s%27) = true at h
  rwa [Nat.div_add_mod] at h

private def Safe (d : ℕ) (l : List ℕ) :=
  ∀ u v : List ℕ, l = u ++ v → u.length ≤ d + 5*u.sum

private theorem prependSafe {d b : ℕ} {l r : List ℕ} (h : scan d b l = true)
    (hr : Safe b r) : Safe d (l ++ r) := by
  induction l generalizing d with
  | nil =>
    simp [scan] at h
    intro u v e
    have := hr u v e
    omega
  | cons x t ih =>
    simp only [scan, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    intro u v e
    cases u with
    | nil => simp
    | cons y u =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      have := ih h.2 u v e
      rw [List.length_cons, List.sum_cons]
      omega

private theorem safeStream (l : List ℕ) (p s : ℕ) (hl : fit p l)
    (hs : s < 729) (hd : 0 < credit s) :
    Safe (credit s) (stream 5 s (step l)) := by
  match l with
  | [] | [_] =>
    intro u v e
    have h := emptyStream 5 s
    change stream 5 s [] = u ++ v at e
    rw [e, List.length_append] at h
    omega
  | x :: y :: t =>
    rw [fit, fit] at hl
    have c := checked s hs
    simp only [check, Bool.or_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq] at c
    have g := c.resolve_left (Nat.ne_of_gt hd)
    have b : edge s (block x y) = true := by
      rcases choices hl.2.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact g.1.1
      · exact g.1.2
      · exact g.2
    simp only [edge, Bool.and_eq_true_iff, decide_eq_true_eq] at b
    rw [pair, feedSpec 5 s (block x y) (step t) (stepFit [x,y])]
    exact prependSafe b.2 (safeStream t y _ hl.2.2 b.1.1 b.1.2)
termination_by l

private theorem bound (n : ℕ) : n ≤ 4 + 5*(w n).sum := by
  have h := safeStream (W n) 0 0 (fitW n) (by decide) (by decide)
  have e : stream 5 0 (step (W n)) = W (n+6) := by
    rw [nextW (n+5), nextW (n+4), nextW (n+3), nextW (n+2), nextW (n+1), nextW n]
    rfl
  rw [e] at h
  obtain ⟨r,hr⟩ := front (n := n) (k := n+6) (by omega)
  have g := h _ _ hr
  rw [len, show credit 0 = 4 by decide] at g
  exact g

private def hit (k : ℕ) := 0 < k ∧ A k = 1
private instance hitDec : DecidablePred hit := fun k => by unfold hit; infer_instance

private theorem countWord (n : ℕ) : Nat.count hit (n+1) = (w n).sum := by
  induction n with
  | zero => simp [Nat.count_one, hit, w]
  | succ n ih =>
    rw [Nat.count_succ, ih, w, List.sum_append]
    have h := adjacent n
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hA : A (n + 1) = 1
    · have hh : hit (n + 1) := ⟨Nat.succ_pos n, hA⟩
      rw [if_pos hh, hA]
    · have hh : ¬ hit (n + 1) := fun h1 => hA h1.2
      rw [if_neg hh]
      omega

private theorem infiniteHit : (Set.ofPred hit).Infinite := by
  intro hf
  let n := 5 * hf.toFinset.card + 5
  have h := Nat.count_le_card hf (n+1)
  rw [countWord] at h
  have g := bound n
  unfold n at g h
  omega

private theorem atOne {n : ℕ} (hn : 1 ≤ n) :
    (w (a n)).sum = n ∧ a n ≤ 5*n := by
  have h : hit (a n) := Nat.nth_mem_of_infinite infiniteHit (n-1)
  have c : Nat.count hit (a n) = n-1 := Nat.count_nth_of_infinite infiniteHit (n-1)
  constructor
  · rw [← countWord, Nat.count_succ, if_pos h, c]
    omega
  · have g := bound (a n - 1)
    rw [← countWord, Nat.sub_add_cancel h.1, c] at g
    omega

private noncomputable def N (n : ℕ) : ℝ := (w n).sum
private noncomputable def D (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if Even i then -(A (i+1) : ℝ) else (A (i+1) : ℝ)
private def T (j : ℕ) := (step (w (2*j))).length

private theorem addN (n : ℕ) : N (n+1) = N n + A (n+1) := by
  simp [N, w]

private theorem changeN {i k : ℕ} (h : i ≤ k) :
    N i ≤ N k ∧ N k ≤ N i + (k : ℝ) - i := by
  induction k, h using Nat.le_induction with
  | base => constructor <;> linarith
  | succ k _ ih =>
    have b : (A (k+1) : ℝ) ≤ 1 := by exact_mod_cast (show A (k+1) ≤ 1 by
      have := adjacent k
      omega)
    rw [addN, Nat.cast_succ]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A (k+1))]

private theorem addD (j : ℕ) :
    D (2*j+2) = D (2*j) - A (2*j+1) + A (2*j+2) := by
  unfold D
  rw [Finset.sum_range_succ, Finset.sum_range_succ,
    if_neg (show ¬ Even (2*j+1) by rw [Nat.even_iff]; omega), if_pos (even_two_mul j)]
  ring

private theorem complete (l r : List ℕ) (h : Even l.length) :
    step (l ++ r) = step l ++ step r := by
  match l with
  | [] => rfl
  | [_] => simp at h
  | x :: y :: t =>
    have ht : Even t.length := by
      rw [Nat.even_iff] at h ⊢
      simp only [List.length_cons] at h
      omega
    simp only [List.cons_append, pair, complete t r ht, List.append_assoc]

private theorem output (j : ℕ) :
    step (w (2*(j+1))) = step (w (2*j)) ++ block (A (2*j+1)) (A (2*j+2)) := by
  rw [Nat.mul_succ, w, w, List.append_assoc]
  exact complete (w (2*j)) [A (2*j+1), A (2*j+2)] (by rw [len]; exact even_two_mul _)

private theorem jump (j : ℕ) : T j + 3 ≤ T (j+1) ∧ T (j+1) ≤ T j + 4 := by
  unfold T
  rw [output, List.length_append]
  rcases choices (adjacent (2*j)) with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩ <;>
    rw [h,g] <;> norm_num [block, step]

private theorem identities (j : ℕ) :
    (T j : ℝ) = 2 * (↑(2*j : ℕ) : ℝ) - N (2*j) ∧
    2 * N (T j) = (↑(2*j : ℕ) : ℝ) - N (2*j) + D (2*j) := by
  have out (i : ℕ) : N (T i) = ((step (w (2*i))).sum : ℝ) := by
    unfold N T
    rw [fixed]
  induction j with
  | zero => norm_num [T, N, D, w, step]
  | succ j ih =>
    rw [out] at ih
    rw [out]
    unfold T at ih ⊢
    rw [output, List.length_append, List.sum_append, Nat.mul_succ, addD, addN, addN]
    rcases choices (adjacent (2*j)) with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩ <;>
      rw [h,g] <;> norm_num [block, step] at ih ⊢ <;> constructor <;> linarith [ih.1, ih.2]

private theorem cover (k : ℕ) : ∃ j, T j ≤ k ∧ k < T (j+1) := by
  induction k with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨j,h,g⟩ := ih
    by_cases e : k+1 < T (j+1)
    · exact ⟨j, by omega, e⟩
    · have := jump (j+1)
      exact ⟨j+1, by omega, by omega⟩

private theorem lowerT (j : ℕ) : 3*j ≤ T j := by
  induction j with
  | zero => simp
  | succ j ih => have := jump j; omega

private noncomputable def m : ℝ := (5 + Real.sqrt 17) / 2
private noncomputable def E (k : ℕ) := (k : ℝ) - m * N k

private theorem roots : 4.56 ≤ m ∧ m < 4.57 ∧ m^2 - 5*m + 2 = 0 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have g := Real.sqrt_nonneg 17
  unfold m
  refine ⟨?_, ?_, ?_⟩
  · by_contra! e
    nlinarith [mul_pos (show 0 < 4.12 - Real.sqrt 17 by linarith)
      (show 0 < 4.12 + Real.sqrt 17 by linarith)]
  · by_contra! e
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 17 - 4.14 by linarith)
      (show 0 ≤ Real.sqrt 17 + 4.14 by linarith)]
  · nlinarith

private theorem recurrence (j : ℕ) :
    E (T j) = (2-m/2)*E (2*j) - m/2*D (2*j) := by
  obtain ⟨h,g⟩ := identities j
  unfold E
  rw [h]
  linear_combination (-m/2) * g - (N (2*j)/2) * roots.2.2

private theorem localError {k j : ℕ} (h : T j ≤ k) (g : k < T (j+1)) :
    |E k| ≤ (1/3)*|E (2*j)| + 3*|D (2*j)| + 18 := by
  have gap : (k : ℝ) ≤ (T j : ℝ) + 3 := by
    exact_mod_cast (show k ≤ T j + 3 by have := jump j; omega)
  have le : (T j : ℝ) ≤ k := by exact_mod_cast h
  obtain ⟨lo,hi,_⟩ := roots
  obtain ⟨a₁,a₂⟩ := changeN h
  have t : |E k - E (T j)| ≤ 18 := by
    unfold E
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr a₁),
      mul_le_mul_of_nonneg_right hi.le (sub_nonneg.mpr a₁)]
  have c : |2-m/2| ≤ 1/3 := by rw [abs_le]; constructor <;> linarith
  have d : |m/2| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  calc
    _ ≤ |E k - E (T j)| + |E (T j)| := by
      simpa using abs_add_le (E k - E (T j)) (E (T j))
    _ ≤ 18 + (|2-m/2| * |E (2*j)| + |m/2| * |D (2*j)|) := by
      apply add_le_add t
      rw [recurrence, ← abs_mul, ← abs_mul]
      simpa [sub_eq_add_neg] using abs_add_le ((2-m/2)*E (2*j)) (-(m/2*D (2*j)))
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_right c (abs_nonneg (E (2*j))),
        mul_le_mul_of_nonneg_right d (abs_nonneg (D (2*j)))]


-- If a boundary cuts a pair in half, assign the first zero of the next
-- image to the left side. The next word then starts at pair F j.
private def F (j : ℕ) := (T j + 1) / 2
private def lane (j : ℕ) := decide (T j % 2 = 1)
private def tag (j : ℕ) := 2*A (2*j+1) + A (2*j+2)
private def tile (j : ℕ) := [A (2*j+1), A (2*j+2)]
private def pad (j : ℕ) : List ℕ := if lane j then [0] else []

private theorem raw (j : ℕ) :
    w (T (j+1)) = w (T j) ++ block (A (2*j+1)) (A (2*j+2)) := by
  unfold T
  rw [fixed, fixed, output]

private theorem afterZero (j : ℕ) : A (T j + 1) = 0 := by
  have e : (w (T (j+1)))[T j]? = some (A (T j+1)) := by
    obtain ⟨v,hv⟩ := front (n := T (j+1)) (k := T (j+1)) le_rfl
    have h := (jump j).1
    have g := diag (n := T j) (k := T (j+1)) (by omega)
    rwa [hv, List.getElem?_append_left (by rw [len]; omega)] at g
  rw [raw, List.getElem?_append_right (len _).le, len, Nat.sub_self] at e
  rcases choices (adjacent (2*j)) with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩ <;>
    simp [h,g,block,step] at e <;> exact e.symm

private theorem padded (j : ℕ) : w (2 * F j) = w (T j) ++ pad j := by
  unfold pad lane F
  by_cases h : T j % 2 = 1
  · rw [show 2*((T j+1)/2) = T j + 1 by omega, w, afterZero]
    simp [h]
  · rw [show 2*((T j+1)/2) = T j by omega]
    simp [h]

private theorem addTile (j : ℕ) : w (2*(j+1)) = w (2*j) ++ tile j := by
  rw [Nat.mul_succ, w, w, List.append_assoc]
  rfl

private theorem sizeF (j : ℕ) : F j + 1 ≤ F (j+1) ∧ F (j+1) ≤ F j + 2 := by
  have := jump j
  unfold F
  omega

private theorem spell (j : ℕ) :
    pad j ++ (tile (F j) ++ (if F (j+1) = F j + 1 then [] else tile (F j+1))) =
      block (A (2*j+1)) (A (2*j+2)) ++ pad (j+1) := by
  have h := padded (j+1)
  rw [raw, List.append_assoc] at h
  apply List.append_cancel_left (as := w (T j))
  rw [← List.append_assoc, ← padded, ← h]
  split
  next e => rw [e, addTile, List.append_nil]
  next e =>
    have g : F (j+1) = F j + 1 + 1 := by have := sizeF j; omega
    rw [g, addTile (F j+1), addTile, List.append_assoc]

-- In even phase the three images are AC, AC, AA. In odd phase
-- they are BA, B, A. Here A=00, B=01, C=10.
private theorem patternF (j : ℕ) :
    (tag j = 0 ∧ lane j = false ∧ lane (j+1) = false ∧ F (j+1) = F j+2 ∧
      tag (F j) = 0 ∧ tag (F j+1) = 2) ∨
    (tag j = 0 ∧ lane j = true ∧ lane (j+1) = true ∧ F (j+1) = F j+2 ∧
      tag (F j) = 1 ∧ tag (F j+1) = 0) ∨
    (tag j = 1 ∧ lane j = false ∧ lane (j+1) = true ∧ F (j+1) = F j+2 ∧
      tag (F j) = 0 ∧ tag (F j+1) = 2) ∨
    (tag j = 1 ∧ lane j = true ∧ lane (j+1) = false ∧ F (j+1) = F j+1 ∧
      tag (F j) = 1) ∨
    (tag j = 2 ∧ lane j = false ∧ lane (j+1) = true ∧ F (j+1) = F j+2 ∧
      tag (F j) = 0 ∧ tag (F j+1) = 0) ∨
    (tag j = 2 ∧ lane j = true ∧ lane (j+1) = false ∧ F (j+1) = F j+1 ∧
      tag (F j) = 0) := by
  have e := spell j
  have g : T (j+1) = T j + (block (A (2*j+1)) (A (2*j+2))).length := by
    unfold T
    rw [output, List.length_append]
  rcases choices (adjacent (2*j)) with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ <;>
    norm_num [x,y,block,step] at g <;>
    rcases (show T j % 2 = 0 ∨ T j % 2 = 1 by omega) with h | h
  all_goals
    first
    | have l : F (j+1) = F j + 2 := by unfold F; omega
    | have l : F (j+1) = F j + 1 := by unfold F; omega
    first
    | have z : T (j+1) % 2 = 0 := by omega
    | have z : T (j+1) % 2 = 1 := by omega
    simp [pad, lane, x, y, l, h, z, block, step, tile] at e
    simp [tag, lane, x, y, l, h, z]
    omega



private def Runs (g : Gate S) (s t : S) (x y : ℝ) : Prop :=
  g.1 s = t ∧ g.2 s = y - x

private theorem chain {u v : Gate S} {a b c : S} {x y z : ℝ}
    (h : Runs u a b x y) (g : Runs v b c y z) :
    Runs (link u v) a c x z := by
  simp only [Runs, link, Equiv.trans_apply, h.1, h.2, g.1, g.2, true_and]
  ring

private theorem push {t : Trio S} {p : ℕ → S} {v : ℕ → ℝ}
    (h : ∀ j, Runs (pick t (tag j)) (p j) (p (j+1)) (v j) (v (j+1))) (j : ℕ) :
    Runs (pick (liftG t) (tag j)) (lane j,p (F j)) (lane (j+1),p (F (j+1)))
      (v (F j)) (v (F (j+1))) := by
  have i := h (F j)
  have r := h (F j+1)
  rcases patternF j with
    ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e⟩ |
    ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e⟩
  all_goals
    rw [a,b,c,d]
    rw [e] at i
  · rw [f] at r
    exact ⟨Prod.ext rfl (chain i r).1, (chain i r).2⟩
  · rw [f] at r
    exact ⟨Prod.ext rfl (chain i r).1, (chain i r).2⟩
  · rw [f] at r
    exact ⟨Prod.ext rfl (chain i r).1, (chain i r).2⟩
  · exact ⟨Prod.ext rfl i.1, i.2⟩
  · rw [f] at r
    exact ⟨Prod.ext rfl (chain i r).1, (chain i r).2⟩
  · exact ⟨Prod.ext rfl i.1, i.2⟩

private def phase (k : ℕ) : ℕ → Phase k :=
  Nat.rec (motive := fun j => ℕ → Phase j) (fun _ => ())
    (fun _ p j => (lane j,p (F j))) k

private noncomputable def value (k j : ℕ) := D (2*(F^[k] j))

private theorem orbit (k j : ℕ) :
    Runs (pick (table k) (tag j)) (phase k j) (phase k (j+1)) (value k j) (value k (j+1)) := by
  induction k generalizing j with
  | zero =>
    refine ⟨rfl, ?_⟩
    change (pick (table 0) (tag j)).2 (phase 0 j) = D (2*(j+1)) - D (2*j)
    rw [Nat.mul_succ, addD]
    rcases choices (adjacent (2*j)) with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · rw [show tag j = 0 by simp [tag,a,b],a,b]
      change (0 : ℝ) = _
      simp
    · rw [show tag j = 1 by simp [tag,a,b],a,b]
      change (1 : ℝ) = _
      push_cast
      ring
    · rw [show tag j = 2 by simp [tag,a,b],a,b]
      change (-1 : ℝ) = _
      push_cast
      ring
  | succ k ih => exact push ih j

private theorem boundEdge (k j : ℕ) :
    |value k (j+1) - value k j|^4 ≤ power4 (table k) := by
  rw [← (orbit k j).2]
  exact scoreBound _ _ _



private theorem coverF (n : ℕ) : ∃ j, F j ≤ n ∧ n < F (j+1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨j,h,g⟩ := ih
    by_cases e : n+1 < F (j+1)
    · exact ⟨j, by omega, e⟩
    · have := sizeF (j+1)
      exact ⟨j+1, by omega, by omega⟩

private theorem thin (j : ℕ) : 3 * N (T j) ≤ T j := by
  suffices 3 * (step (w (2*j))).sum ≤ (step (w (2*j))).length by
    unfold N T
    rw [fixed]
    exact_mod_cast this
  induction j with
  | zero => decide
  | succ j ih =>
    rw [output, List.sum_append, List.length_append]
    rcases choices (adjacent (2*j)) with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
      rw [a,b] <;> norm_num [block,step] <;> omega

private theorem inflate (j : ℕ) : (5/3 : ℝ)*j ≤ (F j : ℝ)+1 := by
  obtain ⟨i,h,g⟩ := cover (2*j)
  have b : (T (i+1) : ℝ) ≤ (↑(2*j : ℕ) : ℝ)+4 := by
    exact_mod_cast (show T (i+1) ≤ 2*j+4 by have := jump i; omega)
  have t : (T j : ℝ) ≤ 2 * (F j : ℝ) := by
    exact_mod_cast (show T j ≤ 2 * F j by unfold F; omega)
  have r := (changeN g.le).1
  have s := (identities j).1
  push_cast at r s b
  linarith [thin (i+1)]

private theorem start (k : ℕ) : value k 0 = 0 := by
  have f : F^[k] 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  simp [value, f, D]

private theorem edgeCost (k j : ℕ) :
    |value k (j+1) - value k j| ≤ power4 (table k) + 1 := by
  have h := boundEdge k j
  set x := |value k (j+1) - value k j|
  nlinarith [sq_nonneg (x-1), sq_nonneg (x^2-1), show 0 ≤ x^4 by positivity]

-- A bound at one depth transfers to every prefix. At each of the k
-- backward steps there is at most one extra edge, a fixed additive cost.
private theorem descend {δ : ℝ} (hp : 0 < δ) (k : ℕ)
    (h : ∃ C : ℝ, ∀ j : ℕ, |value k j| ≤ δ*(5/3)^k*j + C) :
    ∃ C : ℝ, ∀ j : ℕ, |value 0 j| ≤ δ*j + C := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨C,hC⟩ := h
    apply ih
    refine ⟨C + δ*(5/3)^k + (power4 (table k) + 1), fun n => ?_⟩
    obtain ⟨j,hj,gj⟩ := coverF n
    have u := hC j
    change |value k (F j)| ≤ _ at u
    have g : |value k n| ≤ |value k (F j)| + (power4 (table k) + 1) := by
      have t := edgeCost k (F j)
      rcases (show n = F j ∨ n = F j+1 by have := sizeF j; omega) with rfl | rfl
      · linarith [abs_nonneg (value k (F j+1) - value k (F j))]
      · have e := abs_add_le (value k (F j)) (value k (F j+1) - value k (F j))
        rw [add_comm, sub_add_cancel] at e
        linarith
    have jn : (F j : ℝ) ≤ n := by exact_mod_cast hj
    have v : (5/3 : ℝ)*j ≤ n+1 := by linarith [inflate j]
    rw [pow_succ] at u
    linarith [mul_le_mul_of_nonneg_left v (show 0 ≤ δ*(5/3)^k by positivity)]

private theorem uniformD (hu : H1) (hl : H2) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |D n| ≤ δ*n + C := by
  obtain ⟨k,hk⟩ := depth hu hl hd
  have h (j : ℕ) : |value k j| ≤ δ*(5/3)^k*j + 0 := by
    induction j with
    | zero => simp [start]
    | succ j ih =>
      have e : |value k (j+1) - value k j| ≤ δ * (5/3)^k :=
        (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
          ((boundEdge k j).trans hk)
      have b := abs_add_le (value k (j+1) - value k j) (value k j)
      rw [sub_add_cancel] at b
      rw [Nat.cast_succ]
      linarith
  obtain ⟨C,hC⟩ := descend hd k ⟨0,h⟩
  have hc : 0 ≤ C := by simpa [start] using hC 0
  refine ⟨C+1, by linarith, fun n => ?_⟩
  let j := n/2
  have g : |D (2*j)| ≤ δ*j + C := hC j
  have t : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by unfold j; omega)
  have u := mul_le_mul_of_nonneg_left t hd.le
  rcases (show n = 2*j ∨ n = 2*j+1 by unfold j; omega) with a | a
  · rw [a] at u ⊢
    linarith
  · rw [a] at u ⊢
    have b : (A (2*j+1) : ℝ) ≤ 1 := by
      exact_mod_cast (show A (2*j+1) ≤ 1 by have := adjacent (2*j); omega)
    have e : D (2*j+1) = D (2*j) - A (2*j+1) := by
      simp only [D, Finset.sum_range_succ, if_pos (even_two_mul j), sub_eq_add_neg]
    rw [e, abs_le]
    rw [abs_le] at g
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A (2*j+1))]




private theorem uniformE (hu : H1) (hl : H2) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, ∀ k : ℕ, |E k| ≤ 5*δ*k + B := by
  obtain ⟨C,hc,h⟩ := uniformD hu hl hd
  refine ⟨5*C+30, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases z : k = 0
    · subst k
      norm_num [E, N, w]
      linarith
    obtain ⟨j,hj,g⟩ := cover k
    have lt : 2*j < k := by have := lowerT j; omega
    have l : (↑(2*j : ℕ) : ℝ) ≤ k := by exact_mod_cast lt.le
    linarith [localError hj g, ih _ lt, h (2*j), mul_le_mul_of_nonneg_left l hd.le,
      mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) k)]

private theorem limitRatio (hu : H1) (hl : H2) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds m) := by
  refine Metric.tendsto_atTop.2 fun ε he => ?_
  obtain ⟨B,hB⟩ := uniformE hu hl (show 0 < ε/50 by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*B/ε)
  refine ⟨k+1, fun n hn => ?_⟩
  have hn' : 1 ≤ n := by omega
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have big : 2*B < (n : ℝ)*ε := (div_lt_iff₀ he).mp
    (hk.trans_le (by exact_mod_cast (show k ≤ n by omega)))
  obtain ⟨hs,ha⟩ := atOne hn'
  have le : (a n : ℝ) ≤ 5*n := by exact_mod_cast ha
  have h := hB (a n)
  unfold E N at h
  rw [hs] at h
  rw [Real.dist_eq, div_sub' pos.ne', mul_comm (n : ℝ) m, abs_div, abs_of_pos pos, div_lt_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left le he.le]

end

theorem main : H1 → H2 → OMA.R_oeis_a288993_R1.H2 := by
  intro hu hl
  refine ⟨m, roots.1, roots.2.1, limitRatio hu hl, fun n hn => ?_⟩
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : (a n : ℝ) / n ≤ 5 := (div_le_iff₀ pos).mpr (by exact_mod_cast (atOne hn).2)
  linarith [roots.1]

end OMA.R_oeis_a288993_R1_H2_R2
