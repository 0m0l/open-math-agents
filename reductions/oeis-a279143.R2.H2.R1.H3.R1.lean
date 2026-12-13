import OMAReductions.R_oeis_a279143_R2_H2_R1

/-!
# A three-step return criterion for the Rule 137 cross at (9,2)

The four arms lie on the even sublattice. From a simultaneous dark state
they light up, and their common odd neighbour lights up too. Each arm
survives precisely if the other three neighbours have even parity. All
adjacent odd sites then go dark, so each surviving arm resets.

We only sample the eight sites at distance two from the centre, once per
three steps. The parity test allows two extra lights next to an arm.
The two tests characterize simultaneous survival from the dark state.
A packed calculation verifies the requested observations before step 510
and gives all four initial values for induction at that step.

Credit: @Qwert-ly. The dominance and packed simulation arguments below
adapt work of @Eloitor, @thehalvo, @connoranderson and @i-qedaudit.
-/

namespace OMA.R_oeis_a279143_R2_H2_R1_H3_R1

open OMA.S_oeis_a279143

/-- The two horizontal arms, omitting the common neighbour. -/
def H1 : Prop := ∀ t : ℕ, 511 ≤ t → t % 3 = 1 →
    (cell 137 t 7 2 ^^ cell 137 t 8 3 ^^ cell 137 t 8 1) = false ∧
    (cell 137 t 11 2 ^^ cell 137 t 10 3 ^^ cell 137 t 10 1) = false

/-- The two vertical arms, omitting the common neighbour. -/
def H2 : Prop := ∀ t : ℕ, 511 ≤ t → t % 3 = 1 →
    (cell 137 t 10 1 ^^ cell 137 t 8 1 ^^ cell 137 t 9 0) = false ∧
    (cell 137 t 10 3 ^^ cell 137 t 8 3 ^^ cell 137 t 9 4) = false

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4de0f196667d15271dfa32a2fed3e2dd1e876837/reductions/oeis-a279144.R1.H2.R1.H2.R1.lean#L38-L95 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4de0f196667d15271dfa32a2fed3e2dd1e876837/reductions/oeis-a279144.R1.H2.R3.lean#L38-L154 (via LTS Wiki)

lemma sublattices (t : ℕ) :
    (∀ x y : ℤ, (x+y)%2=1 →
      (cell 137 (t+1) x y = true ↔
        cell 137 t (x+1) y=false ∧ cell 137 t (x-1) y=false ∧
        cell 137 t x (y+1)=false ∧ cell 137 t x (y-1)=false)) ∧
    (∀ x y : ℤ, (x+y)%2=0 → cell 137 t x y=false → cell 137 (t+1) x y=true) := by
  let step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
    (137 : ℕ).testBit ((f x y).toNat + 2*((f (x+1) y).toNat +
      (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))

  /- A live odd site forces all of its even neighbors to be live. -/
  let dominated (f : ℤ → ℤ → Bool) : Prop :=
    ∀ x y : ℤ, (x+y)%2=1 → f x y=true →
      f (x+1) y=true ∧ f (x-1) y=true ∧ f x (y+1)=true ∧ f x (y-1)=true

  have dark_even_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) :
      f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    have ea := h (x+1) y (by omega)
    have we := h (x-1) y (by omega)
    have no := h x (y+1) (by omega)
    have so := h x (y-1) (by omega)
    simp only [add_sub_cancel_right,sub_add_cancel,hc] at ea we no so
    grind

  have dark_even_birth {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) : step f x y=true := by
    obtain ⟨e,w,n,s⟩ := dark_even_neighbors h x y hp hc
    simp only [step,hc,e,w,n,s]
    decide

  have odd_birth_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=1) : step f x y=true ↔
        f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    cases hc : f x y with
    | false =>
      unfold step
      rw [hc]
      cases f (x+1) y <;> cases f (x-1) y <;> cases f x (y+1) <;> cases f x (y-1) <;> decide
    | true =>
      obtain ⟨e,w,n,s⟩ := h x y hp hc
      simp only [step,hc,e,w,n,s]
      decide

  have domination_preserved {f : ℤ → ℤ → Bool} (h : dominated f) : dominated (step f) := by
    intro x y hp hc
    obtain ⟨e,w,n,s⟩ := (odd_birth_neighbors h x y hp).mp hc
    exact ⟨dark_even_birth h _ _ (by omega) e,dark_even_birth h _ _ (by omega) w,
      dark_even_birth h _ _ (by omega) n,dark_even_birth h _ _ (by omega) s⟩

  have cell_dominated (t : ℕ) : dominated (cell 137 t) := by
    induction t with
    | zero =>
      intro x y hp on
      change decide (x=0 ∧ y=0)=true at on
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true on
      norm_num at hp
    | succ t ih => exact domination_preserved ih

  exact ⟨fun x y hp => odd_birth_neighbors (cell_dominated t) x y hp,
    fun x y hp => dark_even_birth (cell_dominated t) x y hp⟩

lemma live_step (t : ℕ) (x y : ℤ) (h : cell 137 t x y = true) :
    cell 137 (t+1) x y =
      (cell 137 t (x+1) y ^^ cell 137 t (x-1) y ^^
       cell 137 t x (y+1) ^^ cell 137 t x (y-1)) := by
  simp only [cell, h]
  cases cell 137 t (x+1) y <;> cases cell 137 t (x-1) y <;>
    cases cell 137 t x (y+1) <;> cases cell 137 t x (y-1) <;> decide

/-- An even cell cannot stay lit for three consecutive steps. -/
lemma reset (t : ℕ) (x y : ℤ) (hp : (x+y)%2=0)
    (h : cell 137 t x y=true) (h' : cell 137 (t+1) x y=true) :
    cell 137 (t+2) x y=false := by
  have e := (sublattices t).1 (x+1) y (by omega)
  have w := (sublattices t).1 (x-1) y (by omega)
  have u := (sublattices t).1 x (y+1) (by omega)
  have d := (sublattices t).1 x (y-1) (by omega)
  simp [h] at e w u d
  rw [live_step (t+1) x y h', e, w, u, d]
  rfl

/-- The parity test is both necessary and sufficient for the four arms to survive. -/
lemma cross (t : ℕ)
    (dark : cell 137 t 8 2=false ∧ cell 137 t 10 2=false ∧
            cell 137 t 9 1=false ∧ cell 137 t 9 3=false) :
    (cell 137 (t+2) 8 2=true ∧ cell 137 (t+2) 10 2=true ∧
     cell 137 (t+2) 9 1=true ∧ cell 137 (t+2) 9 3=true) ↔
    ((cell 137 (t+1) 7 2 ^^ cell 137 (t+1) 8 3 ^^ cell 137 (t+1) 8 1) = false ∧
     (cell 137 (t+1) 11 2 ^^ cell 137 (t+1) 10 3 ^^ cell 137 (t+1) 10 1) = false) ∧
    ((cell 137 (t+1) 10 1 ^^ cell 137 (t+1) 8 1 ^^ cell 137 (t+1) 9 0) = false ∧
     (cell 137 (t+1) 10 3 ^^ cell 137 (t+1) 8 3 ^^ cell 137 (t+1) 9 4) = false) := by
  obtain ⟨l,r,b,u⟩ := dark
  have c : cell 137 (t+1) 9 2=true :=
    ((sublattices t).1 9 2 (by decide)).mpr ⟨r,l,u,b⟩
  have birth := (sublattices t).2
  rw [live_step (t+1) 8 2 (birth 8 2 (by decide) l)]
  rw [live_step (t+1) 10 2 (birth 10 2 (by decide) r)]
  rw [live_step (t+1) 9 1 (birth 9 1 (by decide) b)]
  rw [live_step (t+1) 9 3 (birth 9 3 (by decide) u)]

  norm_num only [show (8:ℤ)+1=9 by decide, show (8:ℤ)-1=7 by decide,
    show (10:ℤ)+1=11 by decide, show (10:ℤ)-1=9 by decide,
    show (9:ℤ)+1=10 by decide, show (9:ℤ)-1=8 by decide,
    show (2:ℤ)+1=3 by decide, show (2:ℤ)-1=1 by decide,
    show (1:ℤ)+1=2 by decide, show (1:ℤ)-1=0 by decide,
    show (3:ℤ)+1=4 by decide, show (3:ℤ)-1=2 by decide, c]
  simp [and_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4de0f196667d15271dfa32a2fed3e2dd1e876837/reductions/oeis-a279144.R1.H2.R1.H2.R1.lean#L300-L378 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/reductions/oeis-a279144.R1.H2.R2.H1.R2.lean#L57-L247 (via LTS Wiki)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma initial (t : ℕ) (lo : 18 ≤ t) (hi : t ≤ 510) :
    (t%3=2 → cell 137 t 9 1=true) ∧
    (t=510 → cell 137 t 8 2=false ∧ cell 137 t 10 2=false ∧
             cell 137 t 9 1=false ∧ cell 137 t 9 3=false) := by
  let deltaStep (even c e w n s : Bool) : Bool :=
    let parity := e ^^ w ^^ n ^^ s
    if even then (c || e || w || n || s) ^^ (c && parity)
    else (c && e && w && n && s) || (parity ^^ (c && parity))
  have raw_deviation (b c e w n s : Bool) :
      ((137:ℕ).testBit ((c ^^ b).toNat + 2*((e ^^ b).toNat+(w ^^ b).toNat+
        (n ^^ b).toNat+(s ^^ b).toNat)) ^^ !b) = deltaStep (!b) c e w n s := by
    cases b <;> cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide
  let advance (t z : ℕ) :=
    let e := z >>> 1056
    let w := z <<< 1056
    let n := z >>> 1
    let s := z <<< 1
    let p := e ^^^ w ^^^ n ^^^ s
    if t%2=0 then (z ||| e ||| w ||| n ||| s) ^^^ (z &&& p)
    else (z &&& e &&& w &&& n &&& s) ||| (p ^^^ (z &&& p))
  let index (x y : ℤ) := (558096 + 1056*x + y).toNat
  let bg (k : ℕ) := decide (k%2=1)
  let sim (k : ℕ) := Nat.rec (motive := fun _ => ℕ) (2^558096) advance k
  have step (k z i : ℕ) (h : 1056 ≤ i) :
      (advance k z).testBit i = deltaStep (decide (k%2=0)) (z.testBit i)
        (z.testBit (i+1056)) (z.testBit (i-1056)) (z.testBit (i+1)) (z.testBit (i-1)) := by
    have h1 : 1 ≤ i := by omega
    by_cases he : k%2=0 <;>
      simp [advance, deltaStep, he, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h, h1, Nat.add_comm]
  have correct (k : ℕ) (x y : ℤ)
      (hx : -526+k≤x ∧ x+k≤526) (hy : -526+k≤y ∧ y+k≤526) :
      cell 137 k x y = ((sim k).testBit (index x y) ^^ bg k) := by
    induction k generalizing x y with
    | zero =>
      have hi0 : 558096 = index x y ↔ x=0 ∧ y=0 := by unfold index; omega
      change decide (x=0 ∧ y=0) = ((2^558096 : ℕ).testBit (index x y) ^^ false)
      simp only [Bool.xor_false, Nat.testBit_two_pow, hi0]
    | succ k ih =>
      have ix : 1056 ≤ index x y := by unfold index; omega
      have e : index x y + 1056 = index (x+1) y := by unfold index; omega
      have w : index x y - 1056 = index (x-1) y := by unfold index; omega
      have n : index x y + 1 = index x (y+1) := by unfold index; omega
      have s : index x y - 1 = index x (y-1) := by unfold index; omega
      have flip : bg (k+1) = !bg k := by
        rcases (show k%2=0 ∨ k%2=1 by omega) with hk|hk <;>
          simp [bg,hk,show (k+1)%2=1-k%2 by omega]
      have even : decide (k%2=0) = !bg k := by
        rcases (show k%2=0 ∨ k%2=1 by omega) with hk|hk <;> simp [bg,hk]
      have adv : sim (k+1) = advance k (sim k) := rfl
      rw [adv, step k _ _ ix, e, w, n, s, even, flip]
      simp only [cell]
      rw [ih x y (by omega) (by omega), ih (x+1) y (by omega) (by omega),
        ih (x-1) y (by omega) (by omega), ih x (y+1) (by omega) (by omega),
        ih x (y-1) (by omega) (by omega)]
      rw [← raw_deviation]
      simp

  let check (k z : ℕ) :=
    if k = 510 then !(z.testBit 566546 || z.testBit 568658 ||
                        z.testBit 567601 || z.testBit 567603)
    else if 18≤k ∧ k%3=2 then z.testBit 567601 ^^ bg k else true
  let states (n : ℕ) : ℕ × Bool :=
    Nat.rec (motive := fun _ => ℕ × Bool) (2^558096,true)
      (fun k a => (advance k a.1, a.2 && check k a.1)) n
  have eq (n : ℕ) : (states n).1 = sim n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (advance n) ih
  have before (n : ℕ) (h : (states n).2=true) (ht : t<n) : check t (sim t)=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change ((states n).2 && check n (states n).1)=true at h
      obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : t=n
      · rw [he, ← eq]; exact last
      · exact ih prior (by omega)

  have out := before 511 (by decide +kernel) (by omega)
  constructor
  · intro hm
    rw [correct t 9 1 (by omega) (by omega), show index 9 1=567601 by decide]
    simpa only [check, if_neg (show t ≠ 510 by omega), if_pos (And.intro lo hm)] using out
  · intro ht
    subst t
    rw [correct 510 8 2 (by decide) (by decide), correct 510 10 2 (by decide) (by decide),
      correct 510 9 1 (by decide) (by decide), correct 510 9 3 (by decide) (by decide),
      show index 8 2=566546 by decide, show index 10 2=568658 by decide,
      show index 9 1=567601 by decide, show index 9 3=567603 by decide]
    simpa [check,bg,and_assoc] using out

lemma dark_phase (h₁ : H1) (h₂ : H2) (k : ℕ) :
    let t := 510 + 3*k
    cell 137 t 8 2=false ∧ cell 137 t 10 2=false ∧
    cell 137 t 9 1=false ∧ cell 137 t 9 3=false := by
  induction k with
  | zero => exact (initial 510 (by decide) (by decide)).2 rfl
  | succ k ih =>
    let t := 510 + 3*k
    have h := (cross t ih).mpr ⟨h₁ (t+1) (by omega) (by omega),h₂ (t+1) (by omega) (by omega)⟩
    have born := (sublattices t).2
    have back (x y : ℤ) (hp : (x+y)%2=0) (d : cell 137 t x y=false)
        (s : cell 137 (t+2) x y=true) : cell 137 (510+3*(k+1)) x y=false := by
      rw [show 510+3*(k+1)=t+1+2 by omega]
      exact reset (t+1) x y hp (born x y hp d) s
    exact ⟨back 8 2 (by decide) ih.1 h.1,back 10 2 (by decide) ih.2.1 h.2.1,
      back 9 1 (by decide) ih.2.2.1 h.2.2.1,back 9 3 (by decide) ih.2.2.2 h.2.2.2⟩

theorem main : H1 → H2 → OMA.R_oeis_a279143_R2_H2_R1.H3 := by
  intro h₁ h₂ t ht hm
  by_cases he : t ≤ 510
  · exact (initial t ht he).1 hm
  obtain ⟨k,hk⟩ : ∃ k, t = 510 + 3*k + 2 := ⟨(t-512)/3,by omega⟩
  rw [hk]
  exact ((cross _ (dark_phase h₁ h₂ k)).mpr
    ⟨h₁ _ (by omega) (by omega),h₂ _ (by omega) (by omega)⟩).2.2.1

end OMA.R_oeis_a279143_R2_H2_R1_H3_R1
