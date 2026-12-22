import OMAReductions.R_oeis_a288993_R1

-- Reduction oeis-a288993.R1.H2.R1 of step oeis-a288993.R1.H2
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a288993_R1_H2_R1

open OMA.S_oeis_a288993 Filter

/-- Upper asymptotic parity balance of ones in A288991.
The discrepancy counts even one-based positions minus odd ones. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
    (∑ i ∈ Finset.range L,
      if Even i then -(OMA.S_oeis_a288993.A (i + 1) : ℝ)
      else (OMA.S_oeis_a288993.A (i + 1) : ℝ)) ≤ ε * (L : ℝ)

/-- Lower asymptotic parity balance of ones in A288991. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
    -(ε * (L : ℝ)) ≤
      (∑ i ∈ Finset.range L,
        if Even i then -(OMA.S_oeis_a288993.A (i + 1) : ℝ)
        else (OMA.S_oeis_a288993.A (i + 1) : ℝ))

section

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

private theorem uniformD (hu : H1) (hl : H2) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |D n| ≤ δ*n + C := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((hu δ hd).and (hl δ hd))
  let C := ∑ i ∈ Finset.range k, |D i|
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hc,fun n => ?_⟩
  by_cases h : k ≤ n
  · exact le_trans (abs_le.mpr ⟨(hk n h).2, (hk n h).1⟩) (le_add_of_nonneg_right hc)
  · have g : |D n| ≤ C := Finset.single_le_sum (f := fun i => |D i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
    exact g.trans (le_add_of_nonneg_left (by positivity))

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

end OMA.R_oeis_a288993_R1_H2_R1
